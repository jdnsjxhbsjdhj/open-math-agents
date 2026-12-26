import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3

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

private def cellTable : Nat := 0x8441a0902803f9fafc7dbe9f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b556aa54aa14ea55228d44a14fa793a9c4da652e9549a49208f46a250e854220d027f3f1f4f67a3c9e0ee75399c8e26f371b4d86b349a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e87034190c0582812080381804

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
private theorem worker0 : ((((ClosedState 279 (0x40102100010000000000000000000000000000, 0x40000000000000000000000104024824904d0010400000000000000000000000000000) ∧
ClosedState 279 (0x40100100010000000000000000000000000000, 0x40000000000000000000000000004824904d2090400000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000c0100100002000000400000000000000000000, 0x40000000000000000000000000004004104d2090410010400000000000000000000000) ∧
ClosedState 279 (0xc0100100010000000000000000000000000000, 0x40000000000000004004100104005004104d0010400000000000000000000000000000))) ∧
((ClosedState 279 (0x2000040102100010000000000000000000000000000, 0x40000000000000000000004104004824904d0010400000000000000000000000000000) ∧
ClosedState 279 (0x400000040102100000000000400000000000000000000, 0x40000000000000000000000000004004104d0090610000000000000000000000000000)) ∧
(ClosedState 279 (0x100000000000c0100100010000000000000000000000000000, 0x40000000000000004004000104005004104d0010440000000000000000000000000000) ∧
ClosedState 279 (0x400000040100180000000000400000000000000000000, 0x40000000000000000000000000004004114d0010412000400000000000000000000000)))) ∧
(((ClosedState 279 (0x400000040100180000001400000000000000000000000, 0x40000000000000000000000000004004104d0010410000000000000000000000000000) ∧
ClosedState 279 (0x400002040100102000000000000000000000000000000, 0x40000000000000000000000000004804904d2090410000000000000000000000000000)) ∧
(ClosedState 279 (0x10000080044100100010000000000000000000000000000, 0x40000000000000000000100004004004904d0010400000000000000000000000000000) ∧
ClosedState 279 (0x2001040100180010000000000000000000000000000, 0x40000000000000000000000000004824944d2010400000000000000000000000000000))) ∧
((ClosedState 279 (0x400000040102100200000000400000000000000000000, 0x40000000000000000000000000004004104d0090410000000000000000000000000000) ∧
ClosedState 279 (0x1000c0100100010000000000000000000000000000, 0x40000000000000004004100104004004104d0010400000000000000000000000000000)) ∧
(ClosedState 279 (0x400001040100180000000400000000000000000000000, 0x40000000000000000000000000004004144d0010410001000000000000000000000000) ∧
ClosedState 279 (0x400000044100180000000400000000000000000000000, 0x40000000000000000000000000004004104d0010410001000000000000000000000000))))) :=
⟨⟨⟨⟨(b 175
(b 190
(b 156
(k 0xad69a160ef60cf61e234d74a42e566949aeb54cdfea1132e53d54703cc9d5a859ea969ae4d5870ad35d12699b651d1cb37f9be72a0427d0f28cdf394b95aa164b5293e5eabd)
(b 161
(b 174
(k 0x224bd13b5ea4ea5ac74556c17b67b1c6ce5)
(b 164
(k 0x1831d204fb2f430512599325ed1c8c97a16a7312542328f246ae4c9)
(k 0x8dae4c125ca9264ad2242e542e9394f52968d85cad542a3a263c9ea548a13d55a64932d3119bbac62a854ccd2946626729ba7a80e6958c952a5942b93a636bd)))
(b 164
(k 0x50b05bb0b36d1328cd30ad3858285916599a6c716a8c95a69a16399462261edf119448b5375427a8ca468f2b9)
(k 0x1379dc3c9294e8597a8e9de63a6e29e5cb0d734b5374749f0895c9468d93f1903da248f548fa408aa5aaf5be26ea32cd192e45aaf5cafb0ed5e91215a8163952236bd3757225b5372bd513))))
(b 202
(b 156
(b 82
(k 0xb584cb4f952c77a365aa3e849ead3236e9039d2e128f9091ad323a9ea4488f9ac893d4a95697af71de5191a489ea304a3147514b4db22d5f0c177946b52cd7b3d70613551bdcef37e96ff)
(b 109
(k 0x6141a9cdf104ad32469060ab50f1ccc2893940d339984d6449ca47a64359c2548d24c9124cdde6f8eabd)
(b 127
(k 0x93bdc23d1f425ef0f62d5346cff041bdd5299)
(k 0x48c9cf51457f95284a4e7a851a3cf92a5ee5e9273d7160ef7ba44a98dd043de3669a96879de7f97b1d0a37b93227d5126c8f37cc9224997f9d27a97b53))))
(b 161
(b 164
(k 0x44a04b9344a30da6b9129d902146a8d4e368d0ef60b7425dde70962689662f572204752f4612e546b5)
(b 174
(k 0x11ed1504a560c59cde6896a84d2c8496eb39121131942696f756ca4b3ead83ead59fa7a96132b52a6cf1b)
(k 0x2d4a096a8ca9ebd18cb762c1137f4664eb3b165ed2d530a35c9a646899ced4b5a9bb093a4ad0a3aab1674992bfab608151a9d6a8c86fa44a92055a2a4f746532a7859cfab52051d3754f5ec6cf5)))
(b 141
(b 164
(k 0x8da8c649020a39ecd4754887328d51309129b0e65b91e4488d1d48f225dea2902b5133c597287a9e9d8c32e44890230a6e8a1026127e3719)
(k 0x54a4e352f51b089c597aa7a4e8dc653d14b26e321ca815a840c64e123d5337))
(k 0x21e8ec7d3d3d4fb424ff03560841c64e926c1bd464497a1daa38c9ba4acec2463e7d9eb277bae4e13bc09b60d152743dde749da84b1c26f2d54df6e5))))
(b 214
(b 111
(b 114
(k 0x226f70f94190e4892b2954444df2dd4040fb1b254497c922a99e286ccc254a953d3799a127b8f98d81a94269254491d626fb)
(b 90
(k 0x235f6f912987a6693a36ad4dc2adf287a3676899beced46e329ba8c94a321566312477296737c962d326e7fa6687a12789ea8d9dac3236e906f61a3241936769d26e8d314c7720c4b8ee37a8df2f7)
(b 98
(b 159
(k 0x147294cd0f46cfb11b7ca32ada666ec9c3a5a68c9294648d2a53b1753d7c93713)
(k 0xa30494a95674a1e232b53a63656be48ca1a7c9ca3e8f2518eafb4248c96a3482608d3d92479899ba1cc3d1e4eaff))
(k 0x469ca9b8a3848fa11af729c58e6e8d9f49b194418fac37d95aa9))))
(b 146
(k 0x40b0cf12a4d74a52743cd14f476bd437c31e02548d2c3202bd9b89730cb312140502a323261aa44052a54af626047b0c6aa9324a12449b9925095286aa6a30589563254aa61f56abd99bed09)
(b 141
(k 0xe193ca476a1a80a4f333453d11999a3680c3d37026d82ef245518e899d161eff0bda596a4788cccd1b3e6727f81edfeef8e88f00f5374f40922c31dca7285253e4db2f5dafb)
(b 121
(k 0x36bbc8147a6c7b7fb04b12cc25d0259b0ce90ef469860f548bec8b4f52958b4c285361c8f24c88da6d0d3d4c14883d5aeef3b50149d02a3)
(b 101
(b 159
(k 0x4cd463abe4f14f4ada7a93c3d1314951a52285292f4a989aa27aab69d9ba99bb446d423eca18993278b5c2a5071d)
(k 0x24efb3a4d33c4bd2a4dd3d428cd78d92e7f9f62a4752c51d36cad69be40b361d151b3e5f66da62999527497a879eaed))
(b 156
(k 0x7924ea9a666887bc9d0943d46911eabd069c9e5299a268107bc3d926b9323fd273e53d42501344f54889ea5299ad57a6b)
(k 0x553fd3d4855b404973d4bd53d6343c3261e519ea5ea12b19ae93cec285824b94658d7a1a5af1310f3eda66b8ff43d823fd0f48824bed0f59d4621f012d57b33)))))))
(b 208
(b 94
(k 0x35d67234dd244bd2a5013d4811225e9bf1f23a899be779eb3702b5533528cf553c241637b8f9eae5)
(b 82
(b 194
(k 0x51ba444dae5e8e64b94659bdcd32027f9ea4b966c70ff4063a56b7c2cdf60a33591e58b0e026d9d2e5)
(b 186
(k 0x35e9efb56c91394155f614ed7244f73c4e52edcc1a6217690631d2230daf4b0a77b9ea7ca42779bead)
(k 0x99b5eeeff2a4f50df4cefea79125e8f71ae80bfced2f4a9899eafb394ad1fea5a6672c247d95a1137b9f6a74057a849cb1f)))
(b 70
(b 194
(k 0x9ac74fb31c80a7256b7cf50a7c84df44dfe549ea58d13404b153df684ae44d5860fa48b0cb580a266d95a749dee5)
(b 170
(k 0x5cbfcb1a2678bdce534cf5)
(b 182
(k 0x3fd13013dcb5324df2b4f52a440572549016faf4e5)
(b 176
(k 0x30eb54d501375292a54f0cbaa442619aec38b935dfea7bece5252394757da9e9e9ba17272bed52bd)
(k 0x2842469ec39e24497b3f3241af3f7f9ee5ebecf51f27b9ea244ff2f5e2cfa7e167568ba912d4bd374a93d6ee17aff3d4a9a7c6ce5)))))
(b 226
(b 114
(k 0x3abc4b90ff6fa24e50e46fa26859e2a9172dd0a35ca26434e57d9bb01044bee3e8d9def5)
(b 164
(k 0xd789a3e99a24c90b93c8891d4796ba85090f92e56a8093651872612968e9e2698b94d9ae9983e696b92ecdf808b96ea44f5)
(b 104
(k 0xa951bdc93be47531c89394df3bcf5)
(b 194
(k 0x8fae4e531cdf44cef)
(k 0x1f6a0c9d1b1737db4c0917ddce4e89bdd1f424e908dd45424886bc4c44c432993a662e7273bc2a64e4880ab44886aab9c9da6f930c1851a3c84a5a6f923d1261c4df61227daa53d376134b)))))
(k 0x7cae5f68928c611e49b87d984ad5c9e2729be44aa41ae3e7a9ca56839b94b99b9e224eb93d5011277dbe4f16987ca4eb93c5ee1f70137cf14ccad375fe9113b394df3c52254880ccd1344a12bd)))))
(b 82
(k 0x7fc75133b57b2a50135ce53c4f5101859fe6f9da7a9cb1f053cd5ee769ba7fa327ac248fa128cab61eb5549509466e60ed7bc7cf94a4d73bd25466972710b6faaa31dae898c33d5cb37)
(b 94
(k 0x46d3f59cff0df8f96eb3a44a93d421f293d6ee3d6368e841a9deebd09abdc9f5398f09129809f284b943de3a3bcf5639016f9493d5cb37)
(b 226
(b 114
(k 0x404b546c8092232a6e4aa36391be89a6e8faa44f546f5)
(b 164
(k 0xc9284404b91ca529ea6a6ea44f5)
(b 174
(k 0x77984948ca939126f9a5728612e4df9baa449ca928add1b1f27b94626ef78da8446d337c894d2602769ba1f2892e5ee91)
(k 0x1235103dcdb131754264922858b94f612809e34b47ca49468984f63eb97ba127785caa5eb37))))
(b 58
(b 109
(k 0x8fa54a143ca93242a5ee6fcdce542426ef75c9ae8499272a1e37d5212b131f4df5ee94b7)
(k 0xa49ee87cdcef3e4ff424f505cd9cbd7ba128d880b7cf59b9ca3dcdd404a93d4ff0df549ba4d9de7ac3c4a9ea54af74b410dd3d6ce84a4e3dd0149ca93d66f1d))
(k 0x4dcd724e9123cc9394425521f34947cc94dd2272c3cff10f64a6e47d0f4dcf559cdd4890f72843aa4912c48f255193d57b411093251a4a9ca4487ba548f5e96eb5)))))))))
(b 159
(b 202
(b 174
(k 0xa9749ea649227ca32d10a97897e4ca3248aec2a4fe489b67695e5d8eaef)
(k 0xbf2965da3693a4235856c9ddf0d344b946414bc5c35615553d54d128d96e7aa6eb3bec15f192fd12a896620d1968847afd195d9362f4f9225274eddeff))
(b 196
(b 186
(k 0xff3e50f42d192aa94bbd151de4d8f61ed7e8a9722e48f85a333d)
(b 194
(k 0x6b4552910f77cf4102d75f90623ca92bd1534e52a74644f63294a16b9)
(k 0x10f4f51f2e43fda2a12f48797254a3240c4cf51de85ac27a97aa1a32102d72fcbd2e5393bd194ce2757094ad54326c99899222675f2f5ff67)))
(b 214
(b 156
(k 0x20d6544ca8a1a77a02898efb3ccc2a51e7fa668da1e93ca44d83fc9d3777a72539733d)
(b 111
(k 0x1430f2cd29174952f40835aca51950c4c4a62686848d2e32fb)
(k 0x8da1f773ec1930f99a7e5fa7b130c199a529e92e3bd53272a2938bd2fc9125c8cb6cc199a86750af3a92e69a1a0f327879665e9521525fccd3d0db5096654a6e649024dca626a7)))
(b 86
(k 0x1a31f3fcef2f4a5932408c26486dad57a54c4ca5a3e9a952999369f9ea93ae6fb)
(b 111
(k 0x4a6268aa66a12f41f57a508ba59bed27)
(b 101
(k 0xb3bfd1f078bd5ff37103272ccbd0a126481a8a6e59c4c26edb409423c95e6993754966fb)
(k 0xc928439205272b4a92fc991d49ea66aba7e143572f626938244fa40942ff44cb309194906b3a16599ae6ef1)))))))
(b 155
(b 164
(b 141
(b 202
(k 0x47adc9922c6116a4495a4c8f630a32971564d91647b0455af426e8a8c88ca8a9b4795691)
(k 0x145afa6cb54bd0f46447982b0a8a3dc9cbb96a93c6c07993a3ebe5aa366d89797bec49d8216ac146d354665e9b83c52f1b2dd371e45096ac1af8bd4047f22c9b2d4c136ea733))
(b 121
(k 0x1fc80acd1b11e972dd0b132af097a85361221591240a6d1ec1)
(b 156
(k 0x47a024d9fc102ab7aa4280a2c3d65a9742c48a52a3a6e2f4afa8e913451eaf1275596a50acaa9a6e9eb6c4bd123594226c891374da4470a84d1478c20ea8107a30a848b5a82d65e894057ac1)
(k 0x7aa4f3d374ab2525e92e8d9b64648f5750f185692f582f9))))
(b 174
(k 0x1291457aa362eef59ba3c72823d22f59ba66993a42863686a669ba532f0ab999e226cdb3261a5b836e66f98d8bd52ced36cdf58cc73c51b44e535f0122f1b3cddea8d82d6427f435f347)
(b 162
(k 0x1528f435192bd0b31c99b1686ae64cea6979be0976d96664952e59b9f2b546c396be4ba5ea2952459b6908b13e48908b80982224b527c8b86b96668d82495250b947554c8122626bd)
(k 0x36cf52f51906fc66be09972a7cdf9b95393c05474bd1b3a48dc2cf904de1af15a886d7d7b13))))
(b 171
(b 190
(k 0xf56eaf45c9529ba36e93b50f0e1448fe2373d4a47f939727497a7d9e27a8af035d455e59942bf11ed1142b9305baff)
(b 196
(k 0x122f54dd014b54b464425ba74a32992043d67aa5a42bd080a063e5ea326e82035358b7ce13751e949d23751f3d4bd4256755d32ff)
(k 0xfb3a4f12b51b4b42ef0953cb91863680977404bb3763e176dd1778fc066e6dbfd27)))
(b 143
(b 164
(k 0x913cb4c8f34460972173273c92e489a28d12974a6c34cdb2e6524196268ad426f4989c05190a8a048f57cb549d6230632df)
(k 0x36e52048c9ebed3484c65fc343a4a989a5e84a4e297094bc9791a54a131369be52d46458a5a226a9aacb7305a60b18fb7c839b8c137e3301))
(b 135
(b 161
(k 0x11b2f48351cab2dd41051cf74946bfc22a8318cb95a6365fba4b121e11b7da0d4314cbf4690f424fb549620ab449424bafc45692832c64ed3086cbdfe3fd2f434b74fc2f5825babf3344df69da1f19)
(k 0x94ad4bf37c8c863454bf0b594a73131ca9b844c353799a271974bec26e6652450aa24dca4b97497e93bfcb1424464a77da365c9be5ba1e2dc5264e9496aa73a4b9465feed))
(b 127
(k 0x508f64c91e8cbfd0f1fe9b8ce050d7d72831dc6b26cbb2c56b0113935d15464b37d97278a1e0ff292e5fee9)
(k 0x7caf5010958094b3a513224ff7daac16af944cdd92841bee024db04df1fe544f94ccd33fcdf7d9370d07fa9d193ecb934ce976a1a3b4b92f54125c2c27f93b4c2adf6b4a7286a1f193a5f2bf)))))))),
(b 82
(b 99
(b 167
(b 208
(k 0x23684d8cff47d172bec3a2f3b23673c4c57e36a5a267aa5ef114b2a8c22b8ce1647d3d51f3e4a1248a5bc55f29773185092e81db4ce756c9c0d4617692f49de2909cee5)
(b 190
(k 0xa59fe24a5cd339cf13e4419928bc6d210561df2737ce54b8df698d70d1e2699be89a76b19cb29)
(k 0x5851b76c9d29525212967f99b94a422972786a1224f4b3fcad8dd1c93a5292a26998f149ce5869ce9092734d4944d3339cf1486375f10d998a0c9d0d44ce5a5932568939263717)))
(b 147
(b 146
(k 0x4bd1744ca9d0d4b48c125373bea660a5261c9c9da2e22f37425114a4506f2a5c9ea701)
(k 0x55234ff0ff3eaaa58976318939f42ede28dd1dba911fd0114124c8e41a928b811d863b1eee2909631b51b184f15dab41e28d9ba2e848a0cdd174243c65f216e87cca4ef4f5252bea9cdd094464ed7))
(b 155
(b 146
(k 0x26d394f55d3b47a983154a55122a22ef52d47b26ea2a0a22f10a0cdd279ea5301)
(b 186
(k 0x54c185828aa523da0d374344552e9ca8e3587649a445c712a9860bc50d979265dab416d820d6c1a982db06ba9a8c35461a5d8830ec7b30d2ed70c14ba8258a029884de25419e986ed)
(k 0xa7a2691b252f24689aaaafa36979e227af156a762a2f14cd136bcdc2c69791a964ed4f4bcf5998614ee36455512ed3952de3470553aa36a59f2568aaa44591d4ad78a2717)))
(b 119
(k 0x12108e88a7b011fd0b023ca602df25cf534c90a1aed)
(k 0x24eff1d4ad3b49b3e40ce7b6e9370b404e905ad551b58a1a749bf1134c9491e359f241936266fb3c44a5f6a8a767cc85d23c50b40480cc421dea869f280c85ba2629b2c5012eddacb)))))
(b 123
(b 104
(b 186
(b 78
(k 0x14ab11ac7314a83384a0a42739c28f)
(k 0x26c9e2e91e909ce5d9fc1ac9b47c571747a468825d90673136498ba610c21e876d2d7607a9320c8252cba9102ebc54747936499c20828952e2e092a1104891ce5e6d))
(b 156
(k 0x9b42407b6397a3684d1ca113d97a824755b4bea317)
(b 206
(k 0x8d9eb4713376a36a5c249ba8e8d9764cc932eea64d8e11d65efb)
(b 216
(k 0x112f93d47518449473185df372851f0ce978e6709223c97630bec7389a3f8e64986b3097709)
(k 0x97a2e6d23691873104311862ea9a24113332663acbcbb7d83d4de46afa360d67791e89384f92ec758be2d09)))))
(b 94
(b 90
(k 0x2c7334dd1f48cf546c424ba0e8b223b473d4bb45c9a3ecec26ee73589a368bb13)
(k 0x27acc51cda3091e3c94a5999c59a068b812a38321889e4b8e630a0c4c61244a7670a365093689bb4478d68b9061c8c278912d7))
(b 89
(k 0x338b6888f64dce497049b9c6b3be823d9364b8791b4b319e4239dc31d2024b86e07a6b25cbb4d9c23e9ce529113847b1ad66911422ccef358762cc3b908f64b8bad7)
(b 109
(k 0x891f4bb37cf93b4e1234b1129749da779c20ba6d1ac87124359fe06a11c211b2eb84ef819ae6097697)
(k 0x789ec57d262ea5ea148c7f244a52ec49075368f6249da27a0630a6c077032247d05d819c2834b9262f8d61ec490d4a11fc5729562d3)))))
(b 108
(b 119
(b 165
(k 0x26e41c4c1cf3789b5c894a5270e6ed33445dde739279482662ee74a51f3bea6e5)
(k 0x1ea3f9d27081dc7a5aa4ca72c5db450917a9d229e932249939453d267f769c321084bd5034f5da0e52c9fdde669c29711ee7))
(b 143
(k 0x6776ad47b2644f1cce7)
(k 0x3d9bb0b40ced1213b5324b91ebf2d40b7015891e609da8892e819035a8ed404f6ef3a449841bc501395322a8c6908108d688a0cb118d212fd1e3f802aa3dcb13a9a468bc04934bc633da06e7)))
(b 117
(k 0x10b3fc1ad3653942e92949723cd30499ad424b94a5a8f13941f5da9e942358e60e64725dcab5078b94ba48a3c3c4da398c2ad4dbbc74926818fe4b888a06835387b1ba3d91a834d47f5694ae7)
(b 129
(k 0x106469223fb9c358f24b94a50afc1be915692ec340402d9dd1a7a9050111a7aa026b4888d3d5371da2495a338fe2bc9c99404f2b12d4126ad25d2253848cf239ac497468a4c0d6ae1)
(b 132
(k 0x40d6a488fec33a41329323d013f8c34bbbcdd1376e91a5291e23cc34b8819865dab4fee7)
(k 0x1ce438e6ad23c7b3844852639893bfdc2809e247a069b0a9a930b11e0224ef13b60615d809fe5b7388fd2d233fc30e7691aa7273c51b908918f48d70ac404781ad52639a16479ce97)))))))
(b 109
(b 143
(k 0x16e47a849914247acc6114a4c8ed0fb56a06892648d5babc10d81a2483658c60937da3a41b2c0d68924c63658fb418f7033bced5b91e97)
(b 155
(b 117
(b 98
(k 0x1d48328c36996438ee518e5418af0318c25e06658ea51897184a31fce54195a6b03e95d2e25e752250144cf112e1e95b17369ca10f41c5ce548d272b4c29b)
(k 0x12f0324c4f4ea46a6c25ca8996a3c3cff48cad35a220c54f3948f4da24a3))
(k 0xe644b9461324a12dced0733581d67ab7324ed4d9caaf14258a224c88f265111ec3f906a1a883fa849907f3590658ade06cb0b2020a0cd673165034c8729651b508eaa3))
(b 123
(k 0x12507b24e823e91e4cba4f90f95ba1a47850a3cb72ccaf28c6174c84949631108bba5824c88dba47f5150d21d4212ef9031b7cfe4b906a15ba1303)
(k 0x1f415dda0ea9b2346124c29a1d82a10832ba6606a31da39b0cb7))))
(b 91
(b 110
(b 123
(k 0x879868e819f643c55184f61cee128b0343d2133ba422e5550a3c8b845e4efb1fced3091a2a893d7c175122c8fe2a8f74745c45c63128422a8726148ab40c3474de7a8b9f24794299)
(k 0x6b1cc7f2c4319321e86b1ece926c3db84b148abc790ef40c7b748790f47f26d1ec1))
(b 117
(b 98
(k 0x9b09ccc5d2a8a22cb0d674a2251b9cd3035a8d1a1ac5d23c836e8fe0ea8f4dbbc2ea1e13b6ed05534bd46299ff03)
(k 0x21e3d985968b9ba939ca699de32cef3949b47a24106e73d81bba51134cdd049d1b7351bbc83358e94d8ee91))
(b 89
(k 0x285ce3f9be90986b301b5ce8d1fcdd50a8ce122439cda4c9c22c8f206d7f8f4485d2f135d0f0d63c90e338fe70b9d42cb)
(b 98
k0
(b 75
(k 0x1ec3ec8d709de7a8c66eab4c32cce50469cea332cfa3b83b3bc6b07631a2e46b855a4d87abbcdf28c973849b61a443c4e57a9be73835cddba849f2669da709361c2ad26d9699)
(k 0x2067f9fc4fa8ce50c2618ce3696619c611b497325fe8ba242251b4dd964d9ea8b9ca99))))))
(b 100
(b 123
(b 94
(k 0x23dae8b9449491e18c248908947a842c8d64b81dcec1de9ecee826b3851e86a445b8fe9b9223c9123fd2345d0926ce661)
(b 90
(k 0x1c2578fe5d8b651ab4b120c28294b9cd64a4dd18c3b90a2208741d3c94c8c692251f45c7544dc28f)
(k 0xaf9d54745d367f21c831e411739ab4675790e4f9064d835acc3112174bec9b3851e894241a4751e489569a6439060693f8ea6b4448326ce147a84a3)))
(b 143
k0
(b 95
(k 0x3a41acc22e91e448faef37ca3)
(b 119
(k 0x37ce69122439437cd69135ced20c8939839b9418dbe23a44a347c0497039acd2211e916f9daf5)
(k 0x252b31fcb703be6e9137ced3995a0b7819fc91698d747ac41cf274493269873ab48f3f92ebf10141992248f2202ef434c123d22a3)))))
(b 181
(b 123
(b 89
(b 143
(k 0xe749d4547d374252125d17)
(k 0x246e28ba8eef404df3a41e2a13d9224dd44b8a166f9d27da8e1098093353739768b893d4c2a6e748cdca28a34745ddf4104dca4a1748c66f84da450926eb88cea16e96321))
(b 110
(k 0x28e6d4d9747f05d2c522077715152ed3097418a6338b63f86b469763c9363aab40c3714d92e2bc6b26cb13bcbb488f27b0af3592e1d9362e912184f64181ae83451ec7f2ec671752299)
(k 0xa2894dc1fe2e3da84fb1f4bb16241a8e309124d9f64b9941de833e47b37497097a85de9b568fac1)))
(b 143
(k 0x4bc9d6ed323cb3)
(b 147
(k 0x5b2fc8f404633049724232835c051e4b8234b7413e4dd60a0c5b91a3f9ba808a9c051e1f28329c8f375827b)
(k 0xa2adc991f52912f396aa9e8d605b2e9b51ec1023a4276abd32338f23f96647ac4579ba60857a64c126dde7ca06749a6bf))))
(b 190
(b 98
(b 64
(k 0xbf041b757e3a45ce1e4bbbd36c137c7b0c123c494d9ce10360894f16ea8ce134c1ee4e0f32712e3d8fa4490e76c6cae1e2e925c9b1f48921d8203d6ea527dab49f39c9d9e28d9f2a5a530f3851ecb)
(k 0x6d4db2cb134c46906a303aa5d96207271d52151c3404978a3475518739ad11145368f23f92eef385968f1ba738779ac7f4c51125c876581e26d77ab5361b47518c6b20c79519a6c1))
(b 122
(k 0x11eb310f3c8faa326caf)
(b 94
(k 0x21eb1a7c3c5de6e97ed7384cd0498d91e42cef39c4491ecb28e7a1bab340ea61ea3144cf188c5c129769cd464b9ce4781ce2aef39d66e5)
(k 0x8f4f9366196607356b2cbf3047b30c820af24c6cc123c9b2ce2e32c8f124af0fe65936479ae5d043462e11753140d296598261ab5f613674b04ad30dca89))))
(b 178
k0
(b 199
(b 64
(b 202
(k 0x9730ab64e6d0659b5f632c9b308a2893c4691f4e52ccc928c2891272a6411ea32ddba399c2619ea0c1939e23991eef30ce14d88902b8e4e98da1f4f28aa98acbbd258dc9d9691)
(b 214
(b 90
(k 0x26c570a3479063992e7a8f68d9baef48428d1e8db0c8db84182dd3d8ae11e7b3050f2dd3730e02e711b9ba52878ea59d379d847b5d03898c140cb74a53d1cc6e9de70a3e4ecb)
(k 0x8f2ccad3949b0b3729ba4d9968da64fb25c20d0125d823d91b3bd011cae7519c26990943c7553c4f51e8dc9c9707981c4d96a1))
(b 208
(k 0x1e4890d36591e709ce618e691084a455e478e63c9661cf01374cb2fcaf424734f94497032e6e8f48a12599126495a7d9ca6901973747a46269d8c27aa368f9ca244e53c61299)
(k 0x1454a4e5325092dc3b64f1b0919bb1e64a12729ea690bf4795e2ba8f304734f8b723c7337d365116e8d9ca1969127ccd394d79ba1299))))
(b 202
(b 94
(k 0x1951a6109bbc51a7a9ba91394b3065309225b9123e91ecb)
(k 0x57b4cad26c8f0329851aa32cc32e6e1aa1a6090e7489b3846b16c832ccbb4786fa6c8f2c4692ec875698637c8743477996419ce33b0441876339ce572ed4691))
(b 214
(b 90
(b 99
(k 0x72bc4779063ea1a4d9ccbb19c809be73a3c1acfa418ce479cac11ce5693646d064797657)
(k 0x2b4e726473384df19cd30608ae6b5793e4d893bfd1343cfb4251ecb0e74a4b746d3246cdf19cf5405a61de439becb47ac439e024d9a6c3))
(k 0x234ad2bcb130c8f394b332c6926c369a6578f146e1224966b3851c3d372bdca99))
(k 0x3ca7c162739ba96618df15cb34057352ce547a443c8468d44053e2a86a3ecdcff488eaa30a3184692c4e539d2244ab47f826a45633951f9b9ea998c28d88f1cced2bca334e1299))))
(b 94
(k 0x47943136591230a3e4dd9c30e029d9964da4212339789c230cdcf551c245ce809a6769c2518c3090bf3f9467a936e5)
(b 90
(b 119
(k 0x47d1eafb7cb32b49f)
(b 99
(k 0x60c0d0139cdd03e8e582478c139dcb5f1cc236efa7a0609b2bbbd0323e4f47)
(k 0x56a6c2167b478e62b976819c2e734c46e9e9da260afa3adc7d2849f20da660893a0c7b26c731854f2ed5a2434f4ec8312e73a4270c9d1342d1ecb)))
(k 0x8f2dc9b25cad1a435cfe4b89732cc2891a6539464792e73996792cc5f92e598f640546709a627cad40c7514596a1)))))))))))⟩,
⟨(b 184
(b 132
(b 161
(k 0x1aacd072b4c109741982870b76095a2ce4280a2a7299e5d10e3996e42a8c23d829094665a2a9504fb2c8b9684aafc936088aa5546c5)
(k 0x14b0e531d966d99a628b0cf62afd4651128a729e692a328ac1d2144c2ce7662a1a9399ea5a5621a6aacc7f304c52de2701))
(b 157
(b 120
(k 0x7caad451ca56ddd153341133351d3b5151360a0295a7266d8411960a7d2b4351289877a1ac17299b4b)
(b 108
(k 0x4044055aa3a564a99a0ef60ab4df154972547d33696891196f99acf25713)
(k 0x97017542158c36177a3e0ef30ccc734ad01a5b053d2ed2144c8337c4b94241a96cf1556fa525b82ec1cbb2553e8090166a26bd)))
(b 117
(b 146
(k 0x39be5155150d03d7ca0e3bcc2ad1337ca0e95011e7a8abbe0e5a533514972ad157ca12c5)
(b 104
(k 0x398ef2543bcfe39a0f4b1ea247511b7c832ddef9a5a3e809841de8b448c2808eac5)
(k 0x7d4ae028298a75070975120f4751f2555b8fa4694207599af52a59a261fc6b1cccb28e0210d77a24e330c9526d8a9f)))
(b 137
(k 0x4b546f925428d555ea7c2160e77a13394accd2b4aba8a8aa7277a565699a41cad3364289acc4a65a838b65999e86a12c5)
(b 177
(k 0xc54e4ad4146292ae53e43f4df9eac261a02869aa829f2176bd2ce3e9f080a557a62a564599e599f283)
(k 0x99a5a86bf5451336daa29692e5196671c1d2507f28d7a5999f01096b2ccf7c946415be9292b809b60df4f99abd404cf214a13940f9429fc61659b6ad99883af4ad4949728c4b57a95c063eb1))))))
(b 157
(b 204
(b 88
(k 0xc2c10224ba9f60a12669aec536ccf)
(b 196
(k 0x30495302aa8ce2c93e40e266692a0cd8fb8cd580af4d710747a1289a02395de47d035cd3d335c6b3)
(b 208
(k 0x2ea5ce3134cd0b1cda128199a8984ba24cf44cb2bd35c4b91262863a5cc57299e4f9267190ab318a809c626a426d90aad)
(k 0x119788c2c11824f956c544c8525ccf09f94906268c266a022de593362678af42548f5dcd64b926126df484976794eb3))))
(b 144
(b 83
(k 0x20659b7d074bd13142972548b)
(b 182
(k 0xdb455134ad2d4e4b7ccc2c5074f52fa2a733b4842c53d3368aaba2a97a663364353)
(b 72
(k 0x40e769d0959ad03b7a243a95b37081ced2b609b6095dbdde81b04ea569aea1)
(b 215
(k 0x30c970e663956668b7014e4bf1fc41e06256938691e0ce4b94c8f2c4869566b4e4569424b93e7377b043be1a89a0adb)
(k 0x10322695ac52507380b349729c1cac3a991e9da265892a9b95a287034ed134dd0d4cc8377)))))
(b 194
(b 83
(k 0xcf50a5c4248f6f9de97af513234ad254d7)
(k 0x266a3a3a7508fa1a7ad744d734ac4e51e6fa5a15a8fa2a664ba022031d2b5df7720e80a264a835a3d1509f99bbd821baef23c954b9776111ea3a5a8e9ca568b0a7ce55c62a66a7290a271f))
(b 189
(b 188
(k 0xa4b053d182c55651f20cdf)
(k 0xb1464f92769998aada0292a3f572b5732424192a8f93920e0e415be2cd3b54cbd89a3c315f292c54525820ada9b96ee9ca7627cad46d1356cda11ec35551d2ad3936ec2454dd37d06ef))
(b 169
(b 196
(k 0x2c31b5bc3045da1adea998abba3e4ee1c2669cb05de41a2b730a2c0d39465be6da028a99abd)
(k 0x46a5eafc6d051d497d6d1f44c2fdb6808bbce5deb68ef8aa43430c1b7abeb6a86a3afe86ccc485b6a88fe4ba0277982267558a82b6eeef20ccd40d3d4567353))
(k 0x5a6aaba95ac12133950d2b3c521))))))
(b 76
(b 144
(b 167
(b 177
(k 0x1554273eb0ccd4723e5098b3b4144f6fab08c3b0ce5416b343083d85826297b53)
(k 0xa3c1cdf1695860e92ce42235383a1b334141477d1be724fa8650d5392a670127a808b0c358a9d99a49d334e49750e0e2850547c84ccd250e18fcec62cadbf45))
(b 165
(k 0x395293351327aa9a5699a8a83a26c14ec20d61416de20d61a18b1a9c5444d42b09064ab5c589568399a1c29f5e95a2752b1f)
(k 0x1618ad0c6dccd0d12da9a6ea1a8a94a76958b0a7695a74bd314958abf51347c2768ea1a526f858d1d6f4be2aab92b05)))
(b 194
(b 182
(k 0x58b3cf12b4cb25d212153310782a0241cdf1ae2a66a7438506479823e99a8a9011aca358af44b57a454f16094695)
(b 215
(k 0x28e72dd2b2949de4ac04314f183877df55956e02c112e1014bb05de63a5e17b4731cfd51811ddec130c4aa5c833f58b15)
(k 0x6fa032b314ad41c41de28088ac16728eb0482a3a95b74a19e262942d72026f9466ba4a4a93e0c582cb5511055ea8ccf6e86faf4972548b16262a8e2a83)))
(b 189
(b 182
(k 0x2a6b12dc5d15b809e282ab5132b2aba0283ade7aa5eada66bd)
(b 215
(k 0x6bb16c9b36b797b132df3b45442a0e62a027889ec05073d5af534ac89a1a7c9de829eb3304ad7d8228c712dca12545d6ba563e4ef255015697b5b)
(b 83
(k 0xdd2dcd7314952deada528aa4a99af4ad)
(b 72
(k 0x60e5d5b334ec16ed7af97b13085999baa3cac175425b81bdde83b04305e2c52855a5e9eb5b)
(b 61
(b 237
(k 0x5d6b6f9494c73d5134150715b7aa4a8c9de95c4444d193e5ae77a2a95899b2d5a5ed645b92a83882af4ad7798a92a5747)
(k 0x15915599aa292d7d7f5255717b3b0d77e9ea838c15697b531076097a6e8a12545d6bd6c7ca0e7798a82a6747))
(k 0x18ac135c4a9464f9564b9c53305bd4d6f6ba52a3a5699a14999ba9593e4a8c5274f141d835f0e6429b63053aad))))))
(b 169
(b 117
(k 0x2b7030dc2b6a699bbcf9146aca928c856d4dde572f465cbd57e662f67661d5fa1877c9d3bad9b424f47a9ab651d27405455668628e373be776115aa9a8eada771f)
(b 208
(k 0x9f5ec7cdd4e4a8c0cef13e81c54d7127819ae67a2a6da3e56c444553a4299e2e9155e9068f95b47)
(k 0x9dce521207334149e9b70d4551f06bd0e728098a82863d0e2b61038c0cd79da0a32ccf36d59a1865d447f47c2c57acf36cd74566745)))
(b 179
(k 0x1b73d82b7417b29aaa4a6e899a0acfa2b7d0d3e4256c5a2a7a78a6677851737294ccbd4e60a28b4355d4756df2c1)
(k 0x11f8ab04cb37ccf13e4245758a1a669f2479ba4a83c5334ab0437a8cdb316c227c6ea8d0621ac1023b06b3155152137e3ebd))))))
(b 121
(b 104
(k 0x73438fed73bcbb13726d62c52341cd0140cd67797662b2c3153a47936438e682a969791ac1)
(b 132
(k 0x11638904e32ac1f69638a8c8f0d5439fa29d467ca748523421e0251a067c89ba0c8557c8f4560ea11e296a0e519fa7c90ac5)
(k 0x42c54dd1462a69da56b34ddba8338c47d3acd3041de896090a9b9c659b941df4b4b89d1fc20d6697214b11564bb040d6855092e62b2c31672a8a2a9993a42a8e0f03)))
(b 103
(b 167
(b 144
(k 0x60d551d37cc517d0d05f43a3a8699620dbf4533428b55475490e51f6d33960899a85095159641a3e7099b07)
(k 0x2032551414b7cd1583190c19c9466591b37c372cca3b68a4b051b28c6092ec6ce5df07))
(b 132
(k 0x4acda495453f69647c351d3751338c594e38998a29c6b1fe970111e619c23b9ba609c707)
(k 0x7f2f53b314952b49d0cd659bf290df8e99a839ca56c7c3bdea8ea0a0e38fb96026f80daada3bbd1f83877a251d19d07395f2c1078af48b4187a3c55a4292e9599add)))
(b 175
(b 204
(b 132
(k 0x80cacf53749549429d9649946b09c68cc1c5b596f9)
(b 167
(k 0xa2c35553e4a313d86a8a6182c67aaa8eee32aa9ebbd8307494dd119a2ae684a56df)
(k 0x4bb752b107376aa96a4a6f98a7c8112ef60c1d053d509a3a021e2c195a7c6582ebc4c50f4789f2614058242966ad)))
(b 208
(b 169
(k 0x22b2703be4e9bd1d828f90a9f374834cd390df5e9661c642d44c52ccef65830b2d462ab274f456ccc4f5c7454e5830309360996519c6509c241b5ce5)
(k 0x169a2a4a3bcdf3162b030a2c0dc6569ca609ae5dc04f13d46ba1a7aa2a569de729072d374f9))
(b 196
(k 0x4568b070ada3303a2a3696a028fe1c2c30760a2a959ca41dcc28b554f8b6a334581a2abd14583aa28fad28aa428d98b370e14f9ae7786fd15735551317fa2a3650c1d2531606e3)
(b 88
(k 0x19b83a6ec1ae662d1d773c513)
(b 64
(k 0x4b537454d747d2b49cf15145cd2b96a6e71d1c555e241a2a95a6e455ca20ef16ba075b)
(b 52
(k 0x20b372269ea066b90195d7d15056cac8262b174747c4ace52b65a9bd6d330e582a8eb99c69583e55b77315472f51599933415133966f83)
(k 0xad60a0b5b4853947d1338d2b0e386a325da2a2077751e0e7cccc396667784ea7ce582a56569eb37)))))))
(b 85
(b 202
(b 204
(k 0x16281af4952b4e50612c98a599ae0e86a2690a56d4cb70dd7aa0a84a527c92a8f893b7e062b4e531456bc4cf60974242dd3060e7e8aab04b328ce3546073b)
(k 0xad424fd05d5696211b2e8cf072b4e38187eadcf54ddae6d0c5819964b9466b907515ba030ac57a4b966df28e2a83286414e3114f1c19053c4cf2e903a993738e771f))
(b 211
(b 167
(k 0x464df99946a8a1b073e5251256ac0412ee3275be0614b8b7410e658b8d834511f41d7a6195ab988fd4d3350ce55cdc715)
(k 0x14586a0e8ab04dd20c41d966eb344058d47d3b4654b4a533266f9609b6928c18ab941ab019ea6e929c295a96669ba0d636b1b41135334ed4b20ce34560e05b6a8864b94641cb5f2d7))
(b 229
(b 167
(k 0x1ba8cb7cf9405254546f8aab7e2a929de89b8c0ff01a2a4a8699a6e9f34b)
(k 0x11f6f976a8c75252b499be53d047c7d3d1fe3a9694b7cb0426f1d2b563150c136e3a56b74296fd4561a80a42898a4b05f2d7))
(b 196
(k 0x1030da6098a8a9c51f22a20e3d544c581a368099abd35c23ebd316066bb8c9e9ca8f8c12cd1b13495316074b)
(k 0x28a8356ce547cd74ace31ae72d2ca29825692f4f52b47d337193350d4556d5f838bd104e52b4d71263395a8aa3ac19ae6d4cc40d968aa0c2b6b699c7e8245)))))
(b 202
(b 58
(b 120
(k 0x129435050dfa8c0d0938c619c71516e26c9d38abe9b9c6c1)
(k 0x39b04350736097461484514f135e0e90acc2074b414f93bc8f54d9e4dde2071d160f032ed213c676bd020c1d039d976a99ae908713bce3214bb09f9db7d21c1a747893a23ef12757a719ae4690a95))
(b 204
(b 88
(k 0x1830d3e4cf374df36d09)
(k 0x62b04df36c9728c6118a59b942dcaa599ae8198acf15af1051c0caa78a1242966569f353056bc582519be90a4a6b8df35dfa0ef96b05217ca121bf274e49cd14e532e065d0b78192a7c9af3b))
(b 144
(k 0x62c550941413ac130cc58aaba65a4a1629d20dbf03484cd)
(b 194
(k 0x45506f1434ef0df8aa428d9b6fd1ca228ba6f9bb05)
(k 0x82a127caf4ad09f484bb28d7a62914425035e98b530ef3c57a8a98a909748d37caea72b4a66869f237d0536e8a90c641b7157ea3e374ef4560a1cc13e971cd8241bbd25335f32d)))))
(b 132
(k 0x1acb7284e32148b314609b64597e39a742fce36099695)
(b 97
(b 64
(k 0xdb305395fd293952b1451cd8245a03031616097a71907150e31357a6796f1f)
(k 0x1053a1e8dac137d4b32c115e289aa64e92a203034cd1f45676bd2345e98a1644d3bcc51052ba98cf3151a4aa14455de8481ce1ac145606828cd39602e3))
(k 0x4063e71ac5154ac3bc9b275826d99645b942d8e64584eac48b26c836f877c1c5092ae32f54b2b62e70738e76a58f58303))))))))))),
(b 114
(b 176
(b 82
(b 194
(k 0x58c6ea0c4b94e751be609861bef3475629104dc04652a93d545e2cd)
(b 170
(k 0x79cc53904e66b6f5fd872a939788bfcd63659c1cb19e20d77f174a38daae59d04669e641e0613d47b0ddb4b)
(k 0x1670142c11ec92a9e2f71ba818f376a4b4b078e6e168e9da236cd4b51d4e60f4f03b52e54bdd03406ee83a963cc5a5e67bc6ca9485010ed96a834bcb880c75410175e6ed2abdeaf1f)))
(b 70
(b 102
(k 0x9b0d68b42c97304ab1ecc306b2593e768ae6f8fe5c96a8f04f9ad9a6d9b25c956618ca83)
(b 90
(k 0x11e9b27cb10b16f99a6093e391d4b90f35c8ae399ee4f83bcfe9b25c756092c1169b60972448e641879b04b9375565d)
(k 0x25c6500966168ea282652d4f72ac4a0b62516497394f72ea242fce73bd8247866bdc8f07f2ab0496224571fc8f20d6a04a592cc55394baa1)))
(b 226
(b 86
(k 0x4b5013cd0b032a7e06798734b066936362e872f7)
(k 0x1ac7b10150503555254dcf72ea847f08f288d61ac11ec1398e49a11e7f20cf70f75891e7b07b6091e7b9acaa142c106b508e69f25d253b4dd1426ebdcba91))
(k 0xb3404f11d4a7a967b8f33049f53d01a083aa3c7313e6b20e6e911e630b4aab8b22e966a787bd5d373a91b59c52e0278a166ecdcf748a3e51))))
(b 182
(b 82
(k 0x1123abdd2d42501030d8ddaac8ea81a8c4269e9bc84bba6e46d414ddfa88896ddd3358e0680b7c09765c1a0c9d73e59a3630626b83cb9528aecd9fb1c1c65c8730881b3e7ea0283e5d1251a6f4b)
(b 70
(k 0x3f5010e52e9fa80bdd3719772d2c394ba7ea9e84c8446c8fa0a96b1a6e8aa228683ea6c912248f52dfa80b7c0b554d8c9a26d4f3092233f333aa022e82473e2ee5d122c6bda96cd304b5175cb07)
(b 226
(k 0x1ee89034fd173011ca489ee2e8ca30a8c32a5a7ea1680ad248aaa06b7c51)
(k 0xa5a9e51d04a5b9563152bda36999672b491094652a6c6a58a2ded6352dcb0718f23c4da449f1954f83849b7c9127cea2e95251))))
(b 170
(b 82
(k 0x4f58362d4f3c478c8420d8b60e662eac278a6b070c283a229ba3ac590728de34b)
(k 0x244186367b8eaa30a33e923071940eb3dc7a0e32a42a58c2391740c31b39475a0a6e0919bacef1394ed53e422c6b546cf153d3717423d52728e54894e56d2e0e69))
(b 180
(k 0x7341c723e8a234a5a207073dcc23287bc953140de3674fc9eace1baef37e0620644952f5184fda0885a1aa37b90d28a9f973032a5313f6977722a88a161860f4f)
(k 0x81aba6f0d40c4551db39029bc1ce5)))))
(b 104
(b 170
(b 82
(b 204
(k 0xcb1cc0436c2d019e41923672986bba4ea9174136c183848916035d8ba46d1f5dd3349d4661)
(k 0x134f3370c21633c8c33d395ee90a9e938519366e3a8411e4351841e55230a3f4f49c7583ccc5d04f5524d7ba9e939762e87918428cf248996738c24d0b45d83a431b))
(b 70
(k 0xa9072619e45d039999523ca6ebb09a54830aecb939d33296ee2a5cb4b48431c9a50982a58ea7284153c4d184fd52ca5b955307)
(k 0x268c3774dd63395072841c828ec6397b899a4e8d8e44d8385db041c91e3f8c22e81adce391261c8ba5298576f7bba44750557b8f741c729b8c23aa9652c3904a1088da34871c94a2ebdeee79)))
(b 186
(b 82
(k 0x1526fc6d33404d73bc1e60214a79244a910666738ba28d7347d5b11f26aa48f9854f8d830974f56bc1d21292b99120e89a54880bdca31e4a942d1b04d548f230c1e3f4b)
(b 46
(k 0xd66146aa4b717475112309e40bba5c7c617b9be969f2819de1ada5404ab2949321c5d1e4e783a4291)
(k 0x3998483883985774b8208c3075dd525ca245d0bb7bb1e838925292609383e3cc2184ba911d420ef78e9de2ea16809f27a94a79)))
(b 182
(b 146
(k 0x30e960e6b23d2128cbb1460d288a02bb21dee0d2c125c7331cb123e0e90a5a910a3838bdcc4a90a935c1e96478ba3dca92451140e6681)
(b 82
(k 0x1855752ca9244176cb0aca9334df1cd2220ea330aaf6346c2466626f3330a0685ddd4f)
(k 0x176f72dc1276383820cc3072e47296963134f720ea79845d224d237cb91866e15281cb5373ccbb03ccf49a308970e485a36615d912f7bba4557)))
(k 0x39a6f073944566e448eaa7a0e72a0420e394a52d04da58c2839a4891de7998685a7a495ef771de7ba0e7ea854fb39031b))))
(b 194
(b 109
(b 82
(b 132
(k 0x52e1a88c9c28caa248548aa30d457d1a907124bb13)
(k 0x10944c5d3f425db6609841252e518a332caa750495530951a2696a3a8319649c1ac4d09548ba24b347ba0e2c3072c4cd4f6021971f4f4c125cf3899eae5))
(b 102
(k 0x80c4c4d1e21b9b6609723f9454b35c24b090851f446ee7d22a3f99a839066104957225b18b9899ea8f820eb27bc4c42404f547dca69)
(k 0xa2cb124693c423e4fe94eab71e2bb8691857709495eee83a028a95439b5e26a1)))
(b 119
(b 82
(k 0x84a8cc12a4425012aaf699884b9d4b0f31f4ab010eb332a6aa9107558ca98fa121965d2a626cd05580a26405073d5466595299b9420a66035a9ccac12441e54e5d1fc4928ca9898fad7)
(b 90
(b 70
(k 0x25154612c675174f5134f10b912976688bb090c12a4d1129e25289211eb925c6b2e8ea182549364b174832c4492acab13)
(b 226
(k 0x3ccf7039556f70135d3349c0d6e7809ee27c8f7998e6689ac04f70d647bccbb130c7929e65293d44e022ed3d3cd33108a5c04f33c4bb09)
(k 0x8ac1d0b0f394a6a8a9064d4f320e031320e89a4e52c5580c7c0a983a22f543501938a51d5638f901434f12acf78984d848fa51)))
(k 0x21a539e4df5c8c265b244242c68f859823f9447d35cf219b7720cc27285ca3ccd227091047d226668d63e9eae5348caa9)))
(b 159
(b 89
(b 82
(k 0x1d4cb2a4a30cd3045d8fb9417612f135c2a672bdac6789ae808bb13)
(b 90
(k 0xba6b898347d13428d825c9e632ca32e6ee391365d9a25295658996174a12a59a51163659727a826ae475848ba1a2b9788f3305512ee2669)
(k 0x1e6b924e0cd2eae6263aa84d739489996608fa50a123c88e972211fd7f2ecc135ca2a9)))
(b 99
(k 0x2ee7a6e9626ca44c94242ee023fa4a12691285bb770848d6bb488ea27abb728dd3d5ae81)
(b 82
(k 0x29cc13949390626a2672aecdd0c2838f23f8cb89b34d7)
(k 0x1a3014d444d2254b74c10e55484f63a6b18522bb1fc5594e648fa3c96250858a44a726c7966826a447933576510489aca72e4cd2c63e17355184753361229cbb334b93762669))))
(b 99
(k 0x49de28fa02309ce90a44a9424406127889b20c6b1dc8f1337aa262c5e355488b1c7dca1513ea66f544cdb395ae81)
(b 82
(k 0x25c2492e65b5c83334e5092668f272a3ec110b339be048b6658fe60aa41631f426c6938baa59ca6b86fc04a98985da6cab2c5e291)
(k 0x23e999828aa42910f16b8f21e5136955264826aa51f44ce74242a5a255906f1489ca5125c23ad133468b949f54942659924054f3d51f1d4e520273c4c609a258bc52269))))))
(b 204
(b 119
(b 170
(b 82
(k 0x245111340e662152a325ccb92d8cb32825060e858b32a5451858792b94406629c9da09180b0418602a92ce6b131033b4c259c9c2ce26145b7955ca26a4e5d)
(k 0x3918489892a3cc17297269144c91740a51cddd8286a4a5c9464795611f252acc13482373d47a8a88a7281a1a55a63773c5272ea3e91))
(b 186
(k 0xe53257714447c924f97276a06668b2891e42ea063c50712980c7c8398e4f963031c847c4d072acf7304a291020c6b078f99a6ba161ca66c7e0277876a0e6f8bb1f23ecd44e0681)
(b 192
k0
(b 182
(b 146
(k 0xa941c7d32413d121e673253014897254e942cd22659825c94444880b5ca52e497488fa2a90b3f5034055269060c4de62a497304a3839fa2cc1547f598c260a523532c47946659260281)
(k 0x1ef131844bc1d033f4811dab197244b24a9))
(k 0x7bd9c89124810d6449929f8c13247986a4b8aa7ba4b771e698a6a94a076748aae2529e9750313)))))
(b 159
(b 170
(b 82
(b 64
(k 0xb328d773b44d18447996519b648b9527)
(k 0xdb1e49111e93acc611139ea3e93a66739e22674141dcaa30519352776865bb4c2549660c3254d5334851f3c52748868a9cbb24e92ad4495e69aa4e8f1da929f283a8dca35))
(k 0xa308d6eae4a53949299a1e7254cd354c521729e293aa4268badaa4e1c86a5182abcd3d0d630a8c7d27a8f0d128e4a89a62938d423e7a7999a4da2293976ee91))
(b 182
(b 146
(k 0x8f02147a0e8917423d9a912ecc90f62c45d4896a0d65ab34cb2ecc1549a428e1a53a4a5886b2c53d5d9070d4b31744947859a3c9b2440d68f1aaa46125d9a81)
(k 0x2838566a622ca4b130698991241c66c4d113f51e51a442e6269eaaec9065e3a812c99254ac61bab11f476a3a83a3d2223a488859b27))
(b 192
k0
(b 176
(b 82
(k 0x27aed3748f4947691e92b5ca3252b19224a5cb27)
(k 0x2c972891e4ed0d20b3479da8388449449625db9411eb92a912598f2c90f9336ce0bb588845ccf6ee288c1375461a53f1242149c4d14439224a50f3bb9ca939751e91))
(k 0x3e5774348115186acf274c557324e5)))))
(b 169
(b 186
(b 82
(k 0x495ae8fd04728b26b892a5174c93bc2c5da244f9174352d4c920caaae698b16b0a4ac39660616f136b8b0c7d7972a8c92ae6b0aaab2a6620e3e8f)
(k 0x47a446132479224246ced291e8f9ca5a992848e4728a8aa5333951f4796e51))
(b 192
k0
(b 170
(k 0x4e51e6092269324a31e4304aa1cf131358b3954678966147254743b546cbb0f1324af12cc549825a91f519b6e51a85528d132457f134613c4ba81)
(k 0x58c23d52035688722ea3d22989cf132c61249106985aa4a30aa5a8c24889251a04c936dcb1f))))
(k 0x23aa94a4d72dcc93946947c17310c6e06799fa999ca097589ca51c0cfd8f9f281))))
(b 64
(b 182
k0
(b 186
(b 224
(k 0x28d77284c381cb50142d0d424409228ea2a5c9da72bdc6b9661c881bc5314896e2cc5947440d463096691394405de92a06a0a2a98b5d0307)
(k 0x40c0c245ea80a06c3113bba2a849da44c91409caf7047d55226b96e509093c57b46d5b02cad63678c0c2dc8f89912d7409cb07))
(b 176
(k 0x694d51b30484a043cce5349125b992518a2404b540cb450b4a09728e12552cd026b9cb07079ae5423a9122825ca2b676944c5e777489ca196ab9557b3c51b2cd02f7)
(k 0xd250a9ec3d9c81044942f7206e77708153e0e348c23ca7e4f5772453f7bc24e5))))
(k 0x309e2969ee44d9c2256a12a16aaace1a31b59dee0509f4651091a6b8c240d1d0e51548e3cb7324819ae72a04a583c9d3f))))))⟩⟩,
⟨⟨(b 202
(b 156
(b 127
(b 94
(k 0x84a0c244fe419ccd70912bcfe6f9ae8f091549066ba04e5)
(k 0x205ca44a629ed2c51b4a484a324697093d51b08f206120d522729924a8eb3708318509165526b95e599463a99226e8f20cc32ad394a4b128d3148c3c225826b95e519925991aff))
(b 82
(b 135
(k 0x2d44c8d63f9361ad299a8eb092be436a28daf6ff0d64486aaf844dcd9753c61569ff27)
(k 0x2b64f111275a92e6997a9ba364954b4ed3746d46ef4241134b93a369b97a4c8398fe608d4913349b264bd2b4b32fe12f7))
(b 109
(k 0xc31ca112ad395099499a9c962db324bd0a33e61e449ea106a92acc9264db30c9b84bdc18546609520c26b56851af4ea225caef)
(b 181
(k 0x4e447982549565e8f64bbbd210ff44932bf2c45691a549323fcad265365f962db)
(k 0xe6b13048f30c4a4dd489525eaac186c148932599526fa6c394c25691e4a8fa3a9925e8573d47d234dd2a4db48a8c8da4e5f9ea5886ec3ca90f748952f546c36dfe7ac9e82375333fd1b49ea66f)))))
(b 146
(k 0x4669652e52609eb1f2967ca425ec2537093952db34489496962f74b4848c9861034b6da4288aa66e0a96d9bcb55ebecef)
(b 141
(b 127
(k 0x3fe325bc74892a49943ca309bb851946df64c87aac61e91)
(k 0x152fb489da504ff49d1b04db047376ad5298ca1ec3031a8df261860bfd1b4746325e322dc992d43fd463393256a04bd58b6c455199b9f214593a36911d4ad4cdfee1))
(b 121
(k 0x30522ef2248f2652138448a42708f71d07f3092270a94c3121519863f9824b8971fea3264ad779c281)
(b 161
(b 86
(k 0x3ed6a8cccc156db7f9ee6896b27484f524e5fa22908a525cbf6d8c13bcdb2fda30f)
(b 76
(k 0x123332b45191928cdb99bfc2456e609470f0b5518fe8e9027da32bd)
(k 0x709ee54a5c7b9ae68a1e56a42a32cc4651d4a55698a422d50f2fd534748797f277b830ab5094ecff43c2b6325f9064a946a9c9db626533485270f7a49470f3fda27f)))
(k 0x2a4af2fcbd34c7f3b4b10615794664a1e289a659851bb4fb0f46d3dc7f2ccad408a9a3a68bdd5327))))))
(b 214
(b 146
(b 176
(k 0x13251bbc6d9da80a32304d7204a9514c977d446da2268cf41b74b878bda28a336ca9769be12ab523c990a4d44df40932a32f5e329)
(b 174
(b 187
(k 0xd156c326efa7a7aada9212250bbd3d2ea133b59d2760c4f5b668847a6d012d4ed141639525aa8c1f4912869e36e7a4c9da869fddf4b)
(k 0x121adb44345de55aa298a226dd1426dde519866bb0477aa30d))
(b 186
(b 82
(k 0x4f461a1259a1a0c3a295280c6696fb3bd5b0c1779625f95a2a2ad1247b1753d6d87797521434a594b176a7294f546f1)
(k 0x129124393ec41144590a0a8e529ea220b194bc5b630478d049ba127dd4ca56183e5e2a33bda29109a468ef369862c8caa9))
(k 0x58d25484d151488828d52e990d4c574f1619ae9e9a21199eb6cd149501a5a2290c24ef))))
(b 156
(b 82
(b 186
(k 0x25d1d2b47b85dbe50d4c6729e9a2a32cca915377b5ccd0d75d8ea588d64d93d26cb12fcd737d5a4199adb)
(k 0x272779eb97485113454b3fd3b36d8744c899a2146d746dde58a7256a6266a4215a6b6dcdc35e429ea228ea768d86ba8c9134cc12cc4db6ca92b65309))
(b 90
(b 127
(k 0x1ee64a370f1ee478589468f7ca63273d4a98ea35b168dc240d6ef93a428d877c9d29264493f9bf37)
(b 181
(k 0x3067a55bbc832c4136af94a6641962db)
(k 0x24ea33fd37424db4cd1b12993a36888d61376bc9d1b14f93a1255ca4bb532c449c6b30d46419b643d1b1ba9e9526dc9dde15eef36d6249d373dd0907363b0cdf36e5341)))
(k 0x7f549b64a936510832a6529e9af090952ce3a5183ca8c9726e1ec90957b9de588d25a9566195207f94a0d1d3e899bdd1343ceabd)))
(b 141
(k 0x89bb40a187b6d46474812f56226e7549d1d8cccc589867a9c32910294a329c9b608f93c65da8e9332c4e13abec102ff3ee3a508b2879464c952237193e5434053b3d522d1)
(b 121
(b 82
(k 0x14669afcb344c9b0978da667aa26202a325cd393bbc12739ace023f9363b50151b0ce1)
(k 0x1dea7a6290a44c92851338428d861372746d1377a4270830c9b2bd22ef0438aeef4891aa32fc993847341136488f6909c31d1465f848c052728c9b77a42849f6162479ea91619c2a5))
(b 101
(b 186
(k 0xaa3f92ea1144af0c9519e4b30c34b8f756ce1344bb51966811367690651a1e4e5a26b95aa9)
(k 0x17abf384d12a44250f7ba4256a8c4ecfb7b952709a71d3b4699da4b5a14c4d13742ff0b3d42435cfe579466991d204ed54ca5ef13))
(b 76
(k 0x16b337baacb10da4b9f648b4cd10d35596e5895a5eb6c509025694a244a1204a56d96a43c732947b254ab68b04252ff4e64e89831a45399986ea44a12de1ea3)
(k 0x304a312943e7689a4ef7465210f74095656a42bf08189a4e879de8ea4248b448ea1eb1a7a7fa120a16bc6d0f9d85ecce2615abb25cab2fc19d02a33464edb)))))))
(b 208
(b 94
(b 170
(k 0x38522c744d1d068a44fe8e8d688bc4ed36c2cd21809b69e9a2e5)
(b 194
(k 0x58c42e0230b1c4ee02df0a97b8ce66c4c10b614d62c6b0c45624da6266c04d136e3ee523a488d6859ee6d83ebbca12fcc336dae30dcaf1)
(k 0x7cc6cdd50c6b97b134cca9394f503863a89a9c67164915e8a2ac5211ea0b335a047f23d4580b0ca5b6cd172c7cf1)))
(b 82
(b 186
(b 104
(k 0x699e47f46cdf36c309a66da4436e3e8da8c698c2d70a77b9c2a9)
(b 64
(k 0x3aa9cc1474df52cdb34c592cc51a96ed18736d465d95659a442a2f1518e63092ea585959b9417e8f4b9220d6ef242779a2f92dcdb38546d7)
(b 204
(k 0x58d5563146e5224a1334d70cd449da2cc972a5ca489ae2cc55244ed35c6b519a621058c7d094894e5499a3bcdb6b9214a50b10b80a12c33bdca35)
(k 0x2ab9489164cd244a52342d46cb30b14894e669ae146f7344a936de2598a30c4612cca97283c5226736cd729cb30aa47b94789be72aa46a1e339474d729cdb3347d9624b91ee534c9337))))
(b 194
(b 156
(k 0x11d3dd29484ef1ee9142c85b343e9566897e4794254b5ce50b55192e4d92254a6adb)
(k 0xd739c2c4edeea94ccd30a330e026b92e779a670a26c71297d95a8ea169ca267ab7c2cc2a311c2a62a326c97304cd2a63e7a9290c3519664d95701474e91872125df6689dee5))
(k 0x36ddb13324f14cc913d44751b50e9efb52cad39476a96b199a2eb2e5682272f0b28cb136d3b5e828a98962a4b0d21809a26d96b4b72c7c272f9519665e9528089c9754b789b61b74b729eb09)))
(b 70
(b 194
(k 0x226a919c752b49123e569ea9ca26df08f5497a559826d8ea474d12a4db48bc430d227a82a602c33a4bd484977d9de899e2e5)
(b 170
(k 0x48b4d132f4a927260952f136c4063ee5)
(k 0x91b3bfc2a31d7895a6b9527d8bd244a92b69f1b394272892a57a2a2a13fca92a2549babdb3c4cf523a3aa9eb19928986f9fcb52a57a16301131809a26d96b4b4844052254af5cb1f)))
(b 46
(b 238
(k 0x53aa489174a5b241f696e53fd0902ed4515938859cb1f0f73bd1e7c9b6989c258c9e96848305cac33dcdb56a44212f148912bd)
(b 90
(k 0x1bb1b4ccf53ec1b6f142dfe6fcdce5073639626d8ab52c9b2c4db729c27bc7c554ba1a91f3958b5ce961ca8f62c4a6026b9ad33374cd384d33de6e1a6f53e4df3955b27)
(k 0x4dbb4b72b47901f67d9bb0dca56aa43aaf40ab2bc92e5a595a64855c4d7a89)))
(b 64
(k 0x17aa7424224a1b3922f137cfb055c057a50b9452d12569ca64966514a31acc32ec9b2b52327)
(k 0x8326ce12c4545b6589de7b097448c2bf0f1394fa1ac614688faf4ea3bcdb394bd38512b51f69394224edf48a1247d27728ead1))))))
(b 82
(b 194
(k 0x939b6b1bc4489065fa327b858b7cf12a6164a6426dc7429cf15997a6db342f75d8998e7a9e26da0290b5c94a3258a26779e2405eae5)
(b 186
(k 0x11976c7d1b35c3c4824f5ca7b87ad45154f477b94146c17aa122c96e44b5cbb7358c4d5f2849da72a4294a321bf1942cdb3dccd4863f4b18f6daaaadafe66861d151936ddaff)
(k 0x2f53989922669e27f9ea8e9cb4f02c5bec942dda8e8889be2e9b654b37451294063290d2dca7a9ef1f2527b9da51632396026e85fdf3335cd930a78a91b879a9334a5eb09)))
(b 94
(b 194
(k 0x10b1428ebc51b2cd1337cc71ee8eafe475beaa861a958e911eecd14a53a2678b5c8fa2243dde8a97e689e2909b6e5)
(k 0x1eed73c4b35ed1b234dd0edb2af51d184f5245291437ca267b9fe2d453c74df5e8ff46d23671013d632909de0b35ab0d2117f779eb0f3c51d34513949b6b3b9439586709a28d9b643cf129def09))
(b 58
(b 109
(k 0x2847f254751853729cb737caf0ef7284a5cb0f599fe6995e89127d2a6ea9095589b6bd)
(b 100
(k 0xb3a3cff3d5090d752f4a7b9ff2734ca901df3d93a3ca932509d2c3c23dca7a9826e9366995337)
(b 181
(k 0x2f6367fa4f6747cc93950943c8f9b67ba7a90cdc5ea2687a3e7f9ee7a8f72ac7b42cb126d1936cd3384a993a138f)
(b 199
(k 0x30d230f0f71e61f2742567061b95226fcdcff2a42ad224aaf4122c34d982579ea589526f049d2244ca4dd559420ef48bc4df2cd365d)
(k 0x3dabcc329cb11be9b38423d5e619225088912935a44671cc6d2ccdd324bd254a155848b95365d)))))
(b 46
(b 250
(b 146
(k 0x11f05d7aa44b528c61324a905d47d233744d09040556b336c9b2bd1251861a0cb523d520809ad8729252d14851136d230f0f58796abd)
(k 0xdf14e146b54049b64c3d632dccd35c55a36b3a3e7f9ea3d53d225254658b56d1f3fe4e146f736d0b4a41ad1e3ab44df2966e910a9a094e5a946252f546522bd))
(k 0x4a5731854b0df489122868fa461e54c9cff424b78ef1de54ca4db87b941231db38ea449cabd))
(k 0x3c4473d48946c31d4244a6c285367b9225e82464e49559631d2dca915237ca71ad421caef30cc92f4e14496eb512e50966518f25496e84843deb2747cb746d0948843d82892a5cad1)))))))),
(b 132
(b 119
(b 151
(k 0x2d29ca2aa3514c53cc3994662c2d1325c4a6562572d2ad4b42d8a4b535555651fd392d49c9e6b35e62701)
(b 146
(b 165
(k 0x95acc9d2b51942cb506b4896a3f90e4792e233371fd5342d5b59c1c13b0b38c7f558a29acc71fd6713137888275e66b858febb)
(k 0x464970ad7a82ac73a2b8cf585936f328c96a2a4a64285883ad51919c8b26c2660e439fe8afd))
(b 171
(k 0x41d353cd190ab28d3a538930b3a1a76a9a564aa74ad798fee304ebecbb79a8a83a96f515a5d89f18e83a324f835c4d079b8feab1112aec28caed3b01)
(k 0x12174aa6fb1c20bb35d863241c04a34ea13130a2bd529485e650d454ec90a8ae37ea4e3f54514b132b5274a602c7))))
(b 115
(b 161
(k 0x428e7274d54b4cd1b25c7f51407f27df66a7ea765983fab4b32764edb2d413bc6a8e1628c992b5b694c651504a64f1151a628d89d49e423ee32d3)
(b 163
(k 0xad0e398a7669b1cb510d7aa564dbc51908cc35b671a4221b0746546e5)
(k 0x3c50b464f502b662f1376c2c2a1266a7a88a428c9c30734c334dd4f52d22e161caf5699b614f1109099d9a989459ea570b71852b4c41d3a3fc2e32f3)))
(b 113
(b 135
(k 0x10b2d414631c9df2e94dc3f94a4283fbc5465a95659c1d190ad8c81ce6a7d9c50d42d1974a6e07d165467ea335f05aad0293fa328520c27b835ade2a190a714ee0e9d)
(k 0xd7014650b070fee922c8f28c1a6634e87aa75e23d58e85890ba53680a32fd))
(b 120
(k 0x24d1934c3c53624e75a16e131d1951ab44e8545fa51a12f1092a4ca369be5c28c828cfd86a0241a6f2d44d193e5d6b5041cd34ec04b528d093ec93709e625b0d7598eab)
(k 0x4ea65fa55a8d010994849580bac24e0e4c94e5686b28c3c60efd4ed3a75b6c20275b95562b820e6785aac1c5faa34e92e538feb30f33ed113ad017182152126cf17ea8cab4055ac734cb7)))))
(b 162
(b 114
(b 176
(b 188
(k 0x67e03534d4e346477a1674a3261d1942dc76b0e9a2a92aaaa2a9a964b54954d5552e0210b559d6336f)
(k 0x96bbd294454508caad774fa66a58e346533b5a222ff01a994121a85a0259632aad0c375d280d4d6f3ace4161bb9d666a9a431d10b61a324653357d537094b4cd5f464b554db6cd))
(b 96
(b 181
(k 0xab57d7351d0547c8f90a7ad4d1b)
(k 0x9cc055956d4723eaccac830eaa3ad6ada36232c30e33aa02e13bcab95b7ccd2324d59a0e319a3880d06567abe447d5b3a9e69a8a0a0f434f51947d2f9c97f0d58c9c76b1c7535be570b))
(b 86
(b 181
(k 0x354a714edb0f999ae695a028ca96ab)
(k 0x101959d5471c620d1f4f57399947a5ab6514b5404c3147194d4ef95b7c2034167e564faeef93349e8a09d686b7ae697a9638d4328d2f56d4b668539d4f328c27d5701316570b))
(b 76
(k 0xdb0cda194e9ea3282a3ead87194f4595c2c4f5ea8f90d4657747e6611fa2b850b46656adb7c46666bb99a38a0a8e9ea95be48faa699a8e47d054cd198e871d4d1f28b439c896c7ca35551950656d5)
(k 0x27d1d3e48e9c67aa9ca3)))))
(b 144
(b 108
(k 0x186e935402c9dc5a38aa70b445214651dcda740a9c055645c2d9a405aa939be51a24156cd859aa5faaa88a3b13)
(k 0x48482672d4db354a329ca50df9c8df4ac66a570b27c95c4d272d53a6ab0ca1474959aa52861c2d130c374a2670b34fd51d1d0c33a616709fb2b4eafc44d56c5))
(b 119
(k 0x10aa5c9d13224202ef93880a259a48acc9529cc5354334354e4dfafa16a3a569389581d0a52855a330b44d5551c0b546639be79aaa74cace29d)
(b 129
(k 0x106712c56e5fb1c6398aaabe4a71b71d)
(b 149
(k 0xab85d84c73f4e14842d5427c89f5d94e4891d5bb6c24ec785946909fab3)
(b 169
(k 0x4ebe5454e4db027527b0aad4552d9a48c2c215b690a16a5c74df)
(k 0x42c51dbe89aecd52c4b32fc2dec589821556bb1d616a59bf2b1517cb342ad116f9fa5f98a708ea6689d3e54547480b544eb7e32b5)))))))
(b 157
(b 114
(b 125
(k 0xb190c2c0e69585b0c23e165898690a32eb1d6539ea3f93a7c89edb)
(b 188
(k 0x2272d30c545867880728f338feab2b4972c5ab0138c0e277a036f52d5329e264e861c05196f9e2203133c5762329f38d8b0b)
(b 195
(k 0xb127a559630b4ed09464db083b6d3d3f4ef7aa028cb7c416b2a99de9798a2b69699a329db54107096f9de8c9aa1850146576eb)
(b 171
k0
(k 0xa9bbca74c43ab7c5d3e54b1d653bc42031f759fa8c9b73b0b11fdd68a9b67c9a6405e2ad44c1beb136e262c47322d1537d19759fa7ca7c77a428c9fa88aa2619b6266a5e25654ed192ddd6a99c747)))))
(b 119
(b 146
(b 108
(k 0x1190d623dc68c9be5dc2cfd09aa3e172141cafab62ef37a1a8a528fd514d59d810533374b4a4a5aa2a2307a980d7492fcdd69224604bf29216cb8ab9499b5308f5592e5db569701)
(k 0x58d4d33014649b38d22df0ab48aa699a365297e5d9c62968dc1d0138d5ad315310602a1a5e8da1689889c2c97454d337dc69d))
(b 188
(k 0x1150b3899de4895a5dc04d3166759de8ca5284b7c37e262af135149d244cd5995a5d89d2b58b0b)
(k 0x2ce270102d26b97b8d3a25e9d41d7f44d6613a7362c2c276a9bad196f99a8993e5698a4b9a66dd54276df2952259882b7cd34853b41d3a5698b47)))
(b 120
(k 0x1a6b72fc42d1352d2d51d553353269831d9a4fc2dc6ab2ec116d52ad454c4c73ae5a0fef93c5a67197716c8b54d5b41ccd38e16ad)
(b 108
(b 144
(k 0x445cab13ac26289a770723d5645885a3cb175844d1e83c2db6cd24c13b076685156247c2c8b1fdcabf)
(k 0x6aaec29353808445cac737562498485f27f3757f07090a4dde55ba43952e12172a5656afe165da026f9ab1936ceb))
(b 115
(k 0x5d50a76e54ac44c2a67320c1c7f85a2a4b90e4aa74fd14783b6c0ea7a98ea29fc4dbc55a41a327192125c9b22d11294e31518ca36718e690a75cad3)
(k 0x13a75b7d11485131adc6b1048ac4d65593a5296e6f9fa08dbd562e51fc933f4f92acf15db4cd525cdb))))))
(b 137
(b 99
(b 171
(k 0xef1d4eb3e405bbe9d5595ebc43c4ea5f98a6384157a7531d1627a8caf5352ccbb31dd739054d7a7578966809164c98acd)
(b 151
(k 0x8aaf446673052b52b3bcf53e50d0f15e8eaadafe13777bc59fa398e869eb2d)
(k 0x335190bd4895a11355af5599c9f2a3b54e913148451e6f397898e31418eab9ca62f183a567a8157395ebc602485f2ef)))
(b 114
(b 171
(k 0x48b54a73347792a4c873538cebf1013aa42839de5d8c6ac94e75a22b1)
(k 0x1fc9089cc0507545213e5e2ef444a704b68f057781cd2a43ac4ad23c8b25c1fceaaa906569128eaae02d5147555e222683484ad4649f4760a869f2eb))
(k 0x1e2b11fc8b2d415af185afcab334f93ac9708b5aa0e5f81e28b85cb5073e501569c6c5)))
(b 107
(b 177
(b 144
(k 0x1cb474dcdf4bcf51be42a66909aa8594530d33729a6fd09cb0dbe6aa566698e72a0f01)
(b 169
(k 0xb0b1e6e4e9be70c0458546a2a16275b699a22f5)
(b 194
(k 0xf126c1054ad1d7a09978ac3474450b4ace5519b6eb13d37dfab5a22f50d53ad7a518995acb56f98f01)
(k 0x54501072c15d68087abe4df698fd1f282a3a10f211e282a8cbba3bacdf15992c050b0994e8eaf55ed04789be4d93d3f4bd3c52b75a1219f3c6a699ab6fd7aa4f2d))))
(b 192
(b 165
(b 99
(k 0x9d23c0ea9faaa56bd444465aa6f9d631aed073e4b73349ba566a9f27a99a89a0ec7)
(k 0x30c0df4cb953b49cc7618b0c74f937d76d341c970df8e9450a46d3551f3d537a88f1474eb968c1a753b1ac3bd07c19d522bd0754eceb44d7ae3))
(b 169
(k 0xa8be53931d1d25c3c59a89a4e7ca8d192328e8f51acbf2d5e289b6ce311d7e9b6df)
(b 161
(k 0x484db3d417b456d946909231925c546325185d9b4a35a9bed3)
(b 163
(k 0x4b4339451b45b5d51b1d44fb8cf55e96e45b7cc724463872ad4eb4648f29c5555ac79688ca7cc76fa8c1eb2d788a8976b53d5be53a3648946639c6d3)
(k 0x1ca9f96ad4c777831ceb2d37dd69ca8a8ec14f5)))))
(b 182
(b 165
(b 114
(k 0x51a0e89a752144450d539ba269dbad4b0aaa753b5da96958ea89b5455986227374ed2b70a32909d6df)
(b 144
(k 0x89b0d451d4df0a5a8dca4e99aa1a56242e5a9b1cd5)
(k 0x4ee0eb313b519866fa752b414f144c54e5a8c9a678ab451810532a330d3b3351331d3a1e8aa0e583d0cd531c396a678a2688a763915567370d36181854ae5354f15192e03963a8a8ca526ab95674b)))
(k 0x51d454b4df475090bd7aa3271c2cd3444515ca6fc1c1e2f5485434657a83878af5374ed4b39507465461ea9d4ed43465a6fd))
(b 129
(k 0x80a3282b7ca8be5273c51104eb0e025a9e24da4eef)
(b 99
(k 0x2aaeb37c3f5c67a9dec7494829ea63bc4f90616973750dca929e282a568c9f301)
(k 0x4b50b2cce321c9507caf5de8c90f0109f82b6c242b3275fa0c772c050942d865b93e7c96a28aaaa32fd4052b4950944c5abe57adf))))))
(b 177
(b 92
(b 119
(k 0x4cd43759be8942c41462d0d5b759be859d450d5b51dd66fa16cdad69d2033b49ccd)
(k 0x7ca8cb314666936b542cd51113ad466aaec889f220c9ca6e9d8ea2ed0d414f91d68ea375a3a8589ec14fd1ac51be53b405aa66886a6aa338d434ecf9405c2bd10b939fa69a0e7a9c6bf))
(b 120
(k 0x26de26a986fd0fd96a0a84a16958a34050942d059b880cad0971bacf9)
(k 0x1d6873a4d32ccc72dcb5043bad86699e25996a5b87abe430e7a7c9e2eb42ce938d7a80a8c3f501709f263b7c2766e56875bf53b3c5013e4935ea16202a3619d2bb)))
(b 165
(k 0x119584166cd7197631632ab4442f62651976eb26c272df44d1d4650b5eb845a6964e9fa628fea28a2c4d2b0899cd2e1694a32c3)
(k 0x2165192e13d8ca26bd2ecdf8289694685af4bb78bace91465984ca8cb33156a5b9d2859a61d6a32cd190f4d35684cdb6df42c7abc41d686a5aa69d92d78bad7afd))))))))⟩,
⟨(b 94
(b 170
(b 159
(b 153
(k 0xb1984914cc2d63e0cab13d6668db2ca5aae9e8c6b2d933d666a32cc89a36c9b06b5aceab85dd9d0713559122bfc4e66a9)
(b 125
(k 0x23ecb4fd4b1fc8b55ce746c971297aacd3314b8fa361e749b4830aed16538feae8496ef4b5acf5574358fefd55d679e839a3c772ec8b04d3fa0d6aa9)
(k 0x16aa936ca14448b05ab44d6b31ba0748f15d110bf9847f409173924d7658a44cb01fd6a47b0ca7549967c89ec04e7455332cc8fb0e36b26aba668aaa576e5)))
(b 194
(k 0x2bab53f5015fc16ad1549971d10b32ec694aa24592e8d9b6cd0b1c2d1b5494680a2a91)
(b 180
(k 0x2a4d144d3d145769e74b0a9669b29ea8a8a852cc2a34f4a976c651d0658e71e3b57303b49a815491b6339f0ec5828b6d81a2b634cc914f4e7b381cbb4914d549149769fa8e9223ea7a9aaa6ff07)
(k 0x1253b5414543454b548a5aa5573d57363d87385029fc648ea3ec3a2a4888fa9699a6a8adfc2c71f54e1d03071b28c96a6d99729))))
(b 194
(b 180
(k 0xfd13d7b9e648c7417665c4dee1cea97e854bf60ecd28c3de166ca22a298e8a85aaa4e74860ed7)
(b 176
(k 0x51a3af73350b27a61a32911013dc81548c341ccb729be4fa3a4f4f746521489474b08c9530b79861e6ac32d418ea5488fe5adee02908575b29e9fd1548490b75eed7)
(b 165
(k 0xc3526aa912d44f586a49969aa42e51961fb073dd524596acd05a98491838fed7)
(k 0x3dd52519befd5454b514d74843657692a2a639ba799be4f86dbdc9722cd766c2c58d1552d520bb85aa4cb36c9713d7ec56f62c71d394db5fcd7a286bb364307))))
(b 180
(k 0x2069f8ed4fca17bae696a967addc4b9f20cb359cd1d4844556a68aca9783a6606bc4f37434cd3d7b94b1be2e9761cccd4998e2dc8f1f44d68c1c335a22e8fa589269ebdd2367)
(b 182
(b 146
(b 159
(k 0x3b60fa703f56ac329e0e898ed445015dd851507f5a9a2539466d8fd344db5d9973d464a5825d66818996a196812d602a2a3a0b5599cd0113c6d36d2125e0ecd)
(k 0x8c8526c647aa431d025aa926daccd783d14fd))
(k 0xdf81986b3a0e0d2bb3b47f4f44069276a7aa2a7ecd0b176a3a7e9ba0fd9edbc8b3b59a6ca2a88d9dee91))
(k 0x204a587696eb5aba7e7290166ca161c3e5aec386b3748f1dacd2dd236720428e9619aa1119bd942ed375ae54d5c5d9da166f33b52541d8766a2a2d53d48432e9654bb6aee57bc4cf1)))))
(b 194
(b 109
(b 82
(b 132
(k 0xbaf53dd1540441cdd7b8cb80a2b13)
(k 0x1fdbf1f44c2c52e3f9826720c11584d8c21339ea8da261eaa411f1f369163c51b3f43d11f809e2939ea898d5522eb3480a26202a5a8cc1249ea0a5c7c0707548624054b3d47ae5))
(b 70
(k 0x7b1b0b9a2a028ab368fa2672883c7513404cd39442a9124c9)
(k 0xf528513394b7325090d75b810e358fa3684984e513552391242483fb5d42196d75b9ea60a36848a586ab19765ca3423d9a399066d35d5251)))
(b 119
(b 82
(k 0x19701425453d4e7454a944c146c19b54b5ee3e28c6d8987a2ea2ae546c41e166fa4e84a268d9961b552cd0a97781064e2183a023047f23cc7335350a73591e54c0626d7)
(b 90
(b 70
(k 0xa9c2ccd454fd2c6a98d65899b0113d2e5711299a36c4c608422520f456c62e9e3091fb1b)
(b 226
(k 0x94a3f0b4951949cf13f44f66a07aa53f4d71b45d8f9e30111352c7293858e02608e52746e7b09)
(k 0x295b26f97666c2c93a36549e273c1c5246b8fa2aae9e2b1a4f0109ea6ac13663e8dac6ae99af73f442dea514f32aabfac701454f13f44a97666bde3e293013de263061251)))
(k 0x1e68f3c8c2b939420cfa208f204f904fa36a2777108258da8f1cc6126ca520cd72889f25c8f19b0944d1b348caa9)))
(b 99
(k 0x309ca83aa4c908fd54c1838aab755d404d958dee7ea449aa32495715561696a26889fa809ae72ddc365ee789ea3c51540612898369ef1f3d5ca8ca360dd9ea36f7464ef3c5ae81)
(b 159
(b 89
(b 82
(k 0x91232aaa3a7aae29a9cac146c5d9ca65906aa94e04f4da6b1fc6b4b46c3d66aa42f7212a626d7)
(b 90
(k 0xc1394b958c8f9ba6c854c7d76849fa898a5975725102ec7d768d91f425a254e27770a9c9ac678a3689890b34d144d7269)
(k 0xd71e466812e3acd1e4b95fca2688c99a46d729aea90cd3c8a26b8da2c709474d2a1)))
(b 82
(k 0x26c7f2c44b94e27acb42d795ccb1464f35dc7441d018fb9437626d7212899ba928f232e0ecd)
(k 0x3cb342bb1348942dd1fc16185c763e89a1272aec4aa0e609521425d6e8f210160a44a95d94426d8241956659ba58942538b1b74c15c8a9c7d9a69)))
(b 82
(k 0xcd32c1b59a9ab0483162a29827892e7394565a4272a445ce3aaaac6728a5c74e549cf144c6aa9202549e28da42d7)
(k 0x376aa72ac6911ae658f21771d694cd20cb1294fd4880d526cd20d1d32cd75499272944971824f99a6585263f55474f146d22649ca69))))))
(b 204
(b 170
(b 82
(b 64
(k 0x16a3b51b39ce561a26b336c07684f5e93acf0ebbafe8fbdc635698d9ce78a02bf9ca2aeed395eea3)
(b 44
(b 159
(k 0xa30c199afe8f86e976a31fc8faaa44b50a4b0e0e89879e1d77929f28ca6a41d3593b9441e3e494a941cb52369289893acc47a2693aa6a6aeb3427a663090e65818597334f57955d46ed)
(k 0x3b426d824b9b6768da39ccb4e5611229ab04ed478ed58448afe8fb4a76d4d47071fa1db1f0a376c9d134658292893a6689b0424ee560a163faa5252cea606181b04ed10393acc808d65daa68ac3))
(k 0x1e4912cc970c1358c25396624eb32451ef70cb3083a2691ab513d609da9a81f583033b4e5a98ed8c88f923535c5354f55d23698aaeaebb5eea3)))
(b 159
(k 0x1251941874a34ae41474acd0fa47aee32847a4ba534b94790d22ec69176a651b160ed46d46479e62113d3ce4a89a3693d4eee91)
(k 0x3b4c1152394c919628a44ed1e51f070e547a3264ad43c97744d3149d3347c5cc6d8b4881a68ae503047291bb8bbc4d2534d4d52c3)))
(b 186
(b 169
(b 82
(k 0xb2a06a99ca7ca329edcc3056558c2d68a6094680ac7617697969c1cb934bad280d84bd95280e16a71f)
(k 0x22454c61bdaff1f68d8b09120892649ca3048d1b48da247923cb3a3e4791291324438f1868f8489531f3e51e0e6599528935ce52dd6a51))
(k 0x1658d8448a31b2dc47dda81394c95ac0c0b2d258fc28a9d258fb08a2bb53d409c266c7e0254d2946ced0515db858f98e8181b0c9286cc742252a85a36ed394cd29266a7b018f9f2f7))
(b 182
(b 146
(b 169
(k 0xb31ee59a44b51195a922c795334b04db28cc90b5085ee18f3491ef7404a3a9a42a905268ac1244fd36ca31c8a99dac331cdb0b54ba8a47a02c113d7ba8ef690860b0c8f36d2128d5281)
(k 0x76c0c0d6ab224c91c860974d2548a3305452eced175030110e125548bacd304989229e99a44bb626304b14f454d522eb3602f7))
(k 0x41d825591ec33f4a3083da51d365113b4b1b08479a5113f67a06910aa45d66bdc0e69128c3b68b0161820522ed40cab474b783972c9))
(b 156
k0
(b 176
(b 146
(k 0x183076958f55d775bd292a4669129faee8caae9e88f54bdc81)
(k 0x2072d5752142ced28d190d79ea3aa9afe27a8cb5b7b76bdc12ef34ce0e1bab108fb4be45d0bacd7ba062034f28c26a7e1aa3266a7a2ebdeee40a4459a0e103195198623d0748972c9))
(k 0x14f023e7a818860e969fa40c4961d9c81))))))
(b 64
(b 234
(b 159
(k 0x23f2742447e4e849a546d22368f25b944d7394a1942848f244af66913d6b844e86b34651b28d215ee3eb99f2509e21e5270f4e564c6d3c61281)
(b 169
(k 0x54d1fa5236daa44790e5d2ade69324b714572a268d946a99e2848aeded73103a1d4d5b554f1939ae81)
(k 0x50c6c46ea678a04c9394fd21223e8dddc5142522728b349d1f109819fa96c6d02c31f28fa4e78a124f51f3c4c14fcb735e8a146a149d0914393a12b999a5ba268135e3719)))
(b 186
(b 82
(k 0x232f51be25a60947415a9df033e5010f18e9865a946d291b2ccc11e2a38194572afe2d425cc1595ea8f0f52dc26bfa8daf07059e7e728ea7a8a9caf7)
(k 0x8da32609ae61944a08819ac5183a0227af57ba44b7103224f78d83e5ef1b465226496f77))
(k 0x20e0e4305f26c9ba66976f740d2367464810bb28d228394309324e5)))
(k 0x344bb7b9871b40ca302d68707b3b4aa1204c93943e8a24a8df42d255551d3dcf94040cb4499d6a1c9da5b81ca3ca34899307c7903304e530cd73dc911828d9e2a311278a550327))))),
(b 119
(b 108
(b 186
(k 0x713ad07155839def535c639d2668b5c4d3b5cd530cda2a5652d2dbf03038dad3bc3ab666838c4ebe1135356cd54f6e640c7122452caccd54e961ab3d3352935e4701)
(b 176
(b 165
(k 0x75b049ea329591fa5b54cd2748913acba3e44a1353091b5c76958a9a96d72132bcba3e20d1229c3948c7f66d1418f3d4647f6b90627b975156595946aa833b7d45464f32759b37)
(k 0x79cad03424cd095b7df681a0e779b266c643ce1681a0eeb))
(b 96
(k 0x75c0d0150d7f424415d695a768c87249083244d73349c9059f25603370695af06828a2e0d9f31d0552880bad073cea6232fd41c28dd63fc0c22383cdae626ec766a063fc067671)
(b 86
(k 0x28a7ea321d74b80a0e63a1652dea490c67ac8c7f1194b946638d655891c2d3b05431d2e55914639563d669aa71)
(k 0x8f89747d097599a499be5d28291bd4214dc202d537c7f4b90e459469b9c4515ea3f9465a4e7314a37586aa454b254a31fe0239)))))
(b 96
(b 74
(b 113
(k 0x3042031373a7c7f164fb5550b04dd8f013cdce759fb2b182779fa84b942af2d42d21455e674892b1c7f42e02d7)
(k 0x3dbcc2da7c6718d0114c2d2fca31fcc71076f9b20e577c1d827486ccacfe1019599c7d40d8e30463c047f25cd94f93b0b55331d9aab))
(b 84
(k 0x9bc2cdf49c24855b346749c524f89a37d43146eb49cb220d4ce50eb859467d89f3ee02a5)
(b 194
(b 54
(k 0x72c1c7f42cd7335050bb489ca839ae6698eeb26689a7620cbb958898e50b294eb6b93531d9b01)
(k 0x2a697a32f30bb8285db9d33515e66398aeb216168a9aad113af0662885b5ccd28cc19d8bfced5f54e2701))
(b 54
(k 0x1ca75ccdaf4ec3946d531aa75a16a9c05070a9c0482979f72720695882898fd728b28483ac53013947f49d09a985944d053ed4b5f)
(k 0x177013f503425071fae537c73a8a6fa4e72dad1b0eb7995689a4e72a224dd4c519824d8c6729f6a5)))))
(b 100
(b 117
(k 0xf40f42266a839269638c0d050df406960c243d2c49415d631a449f089c047142d036aa4e2269bc050775b5c20ef518cc212ef36ba0a14b758d47ae5)
(k 0x5594e7592e8501a8e4eb29e022022487a31ac48f080b1c5f58a15056f92e910c72490a72a0a6b93e2b9126aa8c8b))
(k 0x124ab28c89))))
(b 149
(b 108
(b 156
(k 0x11913748a3a8cb75134452b3e52710751ee6958837cb2ccd2b69ea2277a528ca3e4a5374ed7354d1195c047ca3a8ca6e808465f3836691131d3b3e55751cf35be5671)
(b 186
(b 165
(k 0x91ca53b50d5344c6b4ac19d965b946a7274296c2a99de9da465da8ac7)
(k 0x4ac5d52cef21410b576fa424b93a28a42b2d4e2435f2953b5cd533058f0348c90890964891fca315696485191fe4631d452ad29145669af233889594acb13f2354d0af9))
(b 176
(b 165
(k 0x57cc152d2b1753b48c4adce52d87819762767277d4c3352a95a06206719daaa63d1431dce31ca720e723fa4277a3337)
(k 0x81c84e74e4a58ba77a4616f73b1c7f274819f34538a6f352969189da74e2428df514e74e52148cfe9bc6495b74909de514a74d4a590a17c87a2b1e069ba461570324294a56a29cf4b1296bc8df2cb))
(b 96
(k 0x1190496fa770150c52a0aad93da199f1fd1da98f94658b54d6f4dc56d3763c067671)
(k 0x11d50c514e21cc0c93464ef3cc52d43098a19fc3938a36f90df388214dca128d8e2e873012063da0251a768c9ba8e840d96a298faf3753b474923e45150154df26faac9525ce289)))))
(b 110
(b 84
(k 0x226cb0a3498554fecb6f98e7ec0cf118e53893a9c632acf16fa447d94e29c5d7c8e680873789fad7)
(b 90
(k 0x5dd831948d1272a91a1be6d9d8d4498a63091e7c9275552140ce73cd014ed4e5d)
(b 132
(k 0x28e4ef93ec3d22d3b184f1028df25d65a9d011e60aa717ca020aa9f789fa7f)
(b 99
(k 0x1741f39b448c23fa26539b493414f113e2230351c6148dbe267112ac9f13ec5d1d237c9e255)
(k 0x1197ca7c3506729c8f1c47a0ff13224aa78823cbaa72aca136a46cb0617c9420ba6d3ed133bd053c5014f844a7d274ec210d4610894f94e3097606c1)))))
(b 117
(b 100
(k 0xcb4041852280912939cb4b0ce6f94e14b488e527308594e8739fdca350a7488a3276066387cccd016b92428d8e3f8926f91227c4f25c7cc9c63c053a71)
(b 96
(k 0x6f55a8c6711220680a8d379da4aaf9be492ec9f066be6765f946444f92fd3e44a4a6f98e24b453c53b13b7ca26a2c053349d5671)
(k 0x898199af931c40d4e3889266a468098f2735c40e8a4f92e73a66aaa728099a6bc4c155f2818a2a665f9e66d254553881ebe50540c310afb9df24da0a6d11253954bae5)))
(b 141
k0
(b 113
(k 0x125376b9fc4058e72a441cd8e6d9ca8525c7ea0224a7612511414fd9b86d91a73404fd46446a7d0a19a6baea7e9fc31d35444f3739fb2d24e73a8aa9bec4d4e67cab288b6ce29d)
(k 0x3948b36c8914e971cc4ba949507cca5ca52a8c9f3c4851375390a4f8e2394f927d469d))))))
(b 99
(b 184
(b 161
(b 110
(k 0xc24fd1c91404c50b3ab98b2b12153b5c85)
(k 0x5d334a52c49151d2b354ab08d4494a4a8c2c135c66afe9589f2c4ab729aa339066bb14809ba0e53b4fa266f94e6b8394ec908fa8915cdf29c7f19cdb4051944d9ab3))
(k 0x1151196f98e53c1cd5494dd334e139d1142c2cca775a161193090ab76fbf437d195b858b7ca73543eb1e721aa62cec6e98e62c4cc19580e66e44acd9b01))
(b 169
(b 121
(k 0xc6cd0a57c91e4db0410649a9a365089d19c91334e59bac427dba1f267405374194e6b89bb753b54c54df2712159ab3)
(b 103
(k 0xf93bacc931fc8525c9d404e532c13a777cb045bce51fdf2c5)
(b 175
(k 0x236e514e7c9126c9ae499e24fadcc51036f883315f278b0537)
(b 193
(k 0x46c7c93ab32948f4dcc509f7c93b6fa168da6e939e20bb69404f12154eb708f4993a8182ea454e9b99ac1)
(k 0x23d2253adce514e7cb04cd2cc6087cc9c7f5b53137d8b2156e9b9ca629e24e849dbe9e9b2b7274e51cac13c4cd314c747)))))
(b 117
(k 0xe73d503404cd394f13ac0c2b7224a1316965593a1130335ccd394923548927c39394f10cd55a7457389013153b1854735ce53c4baf9)
(b 110
(k 0x19c9f12d1c5014f9226bbe50b3ac9318425afd75a022032b35df2d9214598aa1233b256f11fc6a13ef139c5538888c048f27d272e8872450adf)
(k 0xe2674ebe4b14dcd532cdf1f28098a156f937d0142c5d18d9a6aacc3e652bf)))))
(b 84
(b 110
(b 132
(k 0x126bb10142cfe24af9659e2a7)
(k 0x3c49351ca711333a4ec7033a9d96628484fe8db2dbe799b70307cb1cce2b8ee4d9767991e6c87ca3d253f4b33c54e0eea99264794e610f9a9bc4ab352b7abf1314756c61a9a4649a268cc9dbe91))
(b 108
(k 0x3e647452471b0b250d4cb790347ccda2942202913366f131566692a48a8e27ce2539ea2a69f2466ef1)
(b 113
(k 0x23cc2911649f29c1c5f2d7072359ae3f9cee507c9cdae26f134cd5b49d4a8d99a26e89bc4a29b69bd0c50dca9bc6d1a28e9bb6cc7444f347ea69d)
(b 115
(k 0x9d27ca140cc525ccd)
(k 0x89b1c1dc716693e3f92a4da748f0fe779364ba1666b94a89229394203fc4ccea5137309424fb7c12261bba2650a9d967892e72844d8e2693a9f1376fa2aa28ce4bb34247456f92e3fb958ab1)))))
(b 120
(k 0x1e6e73e50b32cdf334b125c9f2fcc1024d3e2133adc89)
(b 117
(k 0x894f9226d125419364f954d7093b9d45538fe44974639ca3fa84972544cd221f3276b9ca4481cabf1329610b9424a247a1d6a9a4ea2912272f54749288d2d374ccc2a5)
(k 0x17e65924e525cdb26e0c23d44c67659ca6d8658fe355da44a10175f289b5d393fa422d9064f9e26f9b60df30c8c6fcece744c07aa70989a8983f8f4e726cc25d3c522b7)))))))⟩⟩⟩,
⟨⟨⟨(b 109
(b 62
(b 196
(b 165
(k 0x19f44c38f3f1f2ef5b5cc55e725fc8fa728ce7d57a291d09759ce4e147d7528ec29f83bd66519c4e3a9e0c0e2350e7061288271dbd09)
(b 174
(k 0x11940cef1876bab6526a2b7a32f9)
(b 93
(k 0x4fd866da37034b4e3)
(k 0x25afd41cf34e5031c6b7a7e6da36614241f32d7e9de0e6e981a268ea3284d5c4b6568cab6838617ca3e89857c1d1936ce381a134507335d0751df28fa3a899c62dec3c1c735cce381a3321))))
(b 208
(k 0x51cf328a718af3965a9c946fd485113a513424df24257dbe8ea7e8a9c703051a14614755f5148b0ae5a4b467474773a48b1fcb3909bef90f9cfaee8992e6f8bb41ce38ea1301)
(b 88
(k 0x11d6dc1d0f1fd01104df28d291fa879f2519b631e032b1472092e97c6c83a029ca7e8194713)
(k 0x42bf4c728a8aa0696bad010fda1a0282c74d5090c1e8696be418f035ad7356cf94bce58292d43c96d149718f0136e562bf454e49748501025af83b572073f89a951b))))
(b 132
(b 161
(k 0x308da8f214e51ca7d2347720428d4e2048d3b8d23e9041ce42308cea8886368b614c6b18c7357a0222ac5404fe204532fd4671)
(b 165
(k 0xb11dcb719a8390201db5cdcb7288d26b0a5289f4474ee5892e40871cecfa28615354b322a969673b38c8d359048c8fe398a6748ee4ed1d6692d465aa71)
(k 0x11961bcca336c7729ccd2c4e124274a8a579b620eeb8ac0d0f06d8751e428da588ee3e81d214611f5ca46902116c3335532dcb123483a5a719dc820ff071c28ccb4a34550f3a4e2fd)))
(b 82
(b 125
(k 0x4a4eb4250341ce34dc0a841144497c8c2269c76b46cdb0809ae3a63a2619c511248b1fc4d185f3530675189e1a80a9cc8b12b519c68099c8211cc538cc26d86f1849b3b)
(k 0x14e5d94c628c236a247703985472710a3628927d042276772ec3a1f32b4654740c63a8f0738cbb46c2a4290402a515f8de3b8b6388338740ee67629b615208e69f0839fabb6d8e6529be718fae5))
(b 72
(k 0x28e89a7d0318450ce2ada663c4f950e1e958839c50f224ce9ba120535b944391cc77224211f53f830ce2893e8d08e268d684851adcbf40c7d1cc5190f2683a108c21aa029992ce33b)
(b 182
(k 0x4650738c466024dd0738489464b11f63a5151938e06670513481a9f14579a268081ddfadb22d012bc7d8e84ee02e35ac51235d6cd1e282ab65291aa9a66e5)
(b 192
(k 0x1c41ca25388c35323c851ca9daa628c8b1bc7343cc24790a528405467706b9ca0ea99fc9723ce21d)
(k 0x42884162df22cdb25cd272904350e41cea64591a510e57191646a1e23a67335099d9f2610e690a8a878c24b91a529373e6a622d1537c9728e7671)))))))
(b 144
(b 113
(b 182
(k 0x5a6a70b584db3549ca32ba92eaa8c9ced5754e3b013a509)
(b 62
(k 0xa9a8eef545254ed1343d0921ecb833b945a48bb0aa71da398e9dbf4e923a8592e82a5689bcc276abd8706a98eb1050944edf01)
(k 0xefcdc155343d0918b90a36a2890b96a6fd13b48895bf53b27b0138901849e61053cc5b9b235ca6d)))
(b 115
(k 0x1ca8f334e140ce9454ef1de479d228b033954e66c1c1cab18395e3599a3f88fcecfd1fae5538fd1cd3b1c51ef3)
(b 121
(k 0x20d3d2563b9d21cd6125d074196509252a2aa679a0acd13d778da38a8e8f873669ae538ee84abc51d2b495fa8f9de37c54c590ea3e732bde66ba1e12b33a048343c6d35e02b1)
(k 0x85cac1468a3ae0a6f88189e0c0e21d81dac858a2867694f6064f413ed29ed160245cec57a066f92e84a3a42d1f35e0353))))
(b 179
(b 113
(b 131
(k 0x1b61e90a1278abd0b3cc0db2b56c814cdf2e725c2472e8f9021bd3b56cb2b7a6701)
(b 201
(k 0x1133f4f13ac475b63399a8592e19b5b47e03690db7ea033d12b51df280a2d11)
(b 215
(k 0x1514cd210f39cb9c89a3b01057c3c837c92698a2636dd620351099bc4ce4bb6e3b690f17ea0219b3b475477c91a89a2d11)
(k 0x7129275a0a858e78996533404164fe38a7646aaccd10223b0144c8d3c6d275873ce51d9e885bcd0145a2337))))
(b 110
(b 97
(k 0x1b45907f1b41dc191a5119439d1a338fe0e9ae414cc0d72d3a5f28ea0e578368d78344d336f9b260c3f4cd1d809c4c5)
(k 0x101378d6d93a4bf24c80a1c8b1be2c97e7f2166f9228f06d234ce0368e676631c48d4886323487a3b3d1c41fdf28091a81b54b208e3fbe5073ccd923c368e26a9b280cedaeaf))
(b 115
(k 0x41a2c8f3649f21c3cd66971457c9e67f0f39e98a6a843b55f2af)
(b 120
(k 0x27cd7011c4f923435cfa0471689e31b5d6b234e24fabc89)
(k 0x6f2247b1fc6919425d6b4142a09e8122d455bc591353d9d9c44064a6c99a459625195639d3e2ccfe479070c63f8d70133471035a4602d557b0c8d)))))
(b 165
(b 119
(b 196
(b 74
(k 0x73b5c8b28c7f3553709e4b8feab4cc9f10f6aabc1650fc1ade40a66bb)
(k 0x4acb29147c19f95965229b9378fade6b1432c8c28fa6e36a5d0921333059d6a5658adeb99e6448fa5da128f8411f4bb1366e81))
(b 208
(k 0x256c7177668fea2a06df19a3fa7281a56848e30b0af6ba6684bc44b8e28f9453ccbb1ae7140a1313)
(b 100
(k 0x5150f35c60e8acf9772b272998e21c5ae81a3f13)
(b 220
(k 0x1613c4eb256d535d0b4a4216d74aeb65da7337137408b26b81d424891647195a0745)
(b 232
(b 40
(k 0x4b55b55d39103431e2949ab3343c42e1e82a2667d0f95895cb66745155409134f840b7d9a0ff4542dae75ab737)
(k 0x15fb7c4cf156d2937d3f42d4315ed50917593e66a666b8f3554d789cdc2056257835abdaf45))
(k 0x85aeb434ad130b238a5c2576f89aae82ab681))))))
(b 169
(k 0x56d3b11d5bcd747e7682ab678a27610cd6297674a122ecb19ed14474bbc18bb4089eade6662a3ead859a04a342d9a1c258adccd6bcdc204bb9ca16266ef8e8b331d394cd9a2dccd2c5af53)
(b 149
(k 0x1f29f22c28c894e502c75144fa6651adc9711f418a9be53d4dd1f09dcad5327e5b13739debb)
(k 0x25d1d4155f5bd3707c9af06b7cac3e68a9b9aa70d6c958da5fd39b79c28ea6e16e714ddae0e32b4dce1adcec4ec135b9625da7333))))
(b 151
(b 169
(b 120
(k 0x35cb7)
(b 197
(k 0x1627330c12f6153afc39d4e2c93eb733420b615151b25dce1dc8f27cf10dc976d99abb)
(k 0x5db9c9737cc32c4d73342ee6e59a265bab68d91a16ed747c58ccd5bbf92412f6159873a9d7e51cf340d1d5b89cb6cb746d0b5157769)))
(k 0x13f0537d094e4ef554fd494cd066bf5666f93e79cb503))
(b 88
(b 169
(b 200
(k 0x4dd451bea2a7a8792e5942c908da0e9be4ba7b4731442e2aa2c7c1f2a75f96263956d7)
(k 0x113137878b25cc6d4f6df3b35c3e6df1b3151f18389887d84bf424d747c5fe929e98b6f9d967164d78d9393958351d1f162d7316a751))
(k 0x23b7342c8dade959ae5fbe50337c515c26f9df430bb50df28198e6bba51f))
(b 81
(b 200
(b 169
(k 0x43cc5484315f22d78742d3b9ed153746c9090a388a2a29c2478d231cbf25cbb214b353)
(k 0x1fa7c97616ef931cc32eea6e9314389f2a38822c9d2778a2a4285be4df4770635d0342c35e8a6abe4ef9d98b0f))
(k 0x16f9585fe0e768d98a99be4c30bb7ca1e81ba43e57e5798e5d872aecc72bc72afcc3248a8bc473a1e43e176f46d339e93b2058b07))
(k 0x3ce6e66c2d030b7dcd4342cbf4ad3328df30f073d85f288a06e9147b0a8689a669b84f5e2a2d6cd74ced651d335298a1cf3735cbf37d0b2bcc528d3316e5d93e669ae8798a81dbe7707)))))))),
(b 82
(b 144
(b 155
(b 103
(k 0x15a629ad2b19c9d484970a5ca533728a9acd3b9c9434e447a574b55d334ee3b01095d253b5b51380a6282a22df09bce5628e854e029d276c5226570b)
(b 107
(k 0x2627385a746b262c11118da6e94a729db4cb8a6241a169cb7c3955ac50997293a5698b21)
(k 0x629d5364ba423dad4bf20cc327c4e5129097e619224f921405ca9dacc4da2a222869ada641a0290a164e986ad)))
(b 119
(k 0x73a9b341569d0ab22d9a95acccf246162630b44e424f444a534c4859a6b25c5565288a165a895a53015553151d66df)
(b 115
(k 0xd662b4d3b44c4c59a7d827557073ec8b27a7a2b58b0b25c1ec47e1707668d64798b21)
(k 0x2a67d9cd664890a45a261538f9cd8acd1071ace69d98a6ea2623e989f690b341572b42a0290b7c47c7556b1616b1))))
(b 119
(b 165
(b 108
(k 0xa2c1d3b484df14354dca96a464115383a5a54e5654e1666a22909de81c4cfb226295532265694aeecd82ee4a6323d210d72940c52aa694bbdcb4b)
(k 0x4a5bee52d49729cbb122ab9de47a564baac176d71296fd2d22819164b9f6a52a6ad0839052b73a2294a06909be779f69d))
(k 0x15a476992e9093cbb0ef8a8225670325c9d6f95ab539d0b0df5295a162df13c753bccf2ec41489f60bb96d4d732c4cd4e890cdd4548ce73ec819126799a72d2d66f5))
(b 109
(b 155
(k 0x35c54cf3144dd3b2755662a47010e54060e8aa429709caad2380a06df06ba898a3948331536abad28092e41c57e0f394a51140d1d3a556c112b888f641a421fc7b20e062b4e53149920d36d3)
(k 0x1ac2c539515be524156df9c8b690ac5114a5516992e80916419d3031515da267d9a625689c0515274973ecd388a06d5))
(b 129
(b 155
(k 0x11b8193e3fabe7aafc4daee9da02b727a27c9335a5650a024790610da89ac4d1852b23c75275367cab427686729ea679f29d9be485034a602b1)
(b 107
(k 0x9d1acc54a52112f4848d3582b4ff034c52162d0d1104e98e0673a227dbd48893952e0690a3a839f701)
(b 115
(k 0x1433d42db3b81abe7a9f24f045a8536468819fc6d21473569ac50a06358e23b91e57cab284894ec15b09285aa08f5581a43514d9f2c5)
(k 0x4dab4c680d241acdf4da03394a4314ad7c8fe7ab9d11098936ad7d81d52f52ea2ab25c9d3ec9f304405564f9435dc848eb513c49d4dab58a7a94ad5))))
(b 149
(k 0x304499764591a5f85da744855a3d8d64596e479fdce4dd0c1170b3bd66dd)
(b 169
(b 147
(k 0x18a8f4f4f93bc7b1aead20c2adde908d68a828a7f55b146b47d0c77a225d8d6b085dc251f15372ac29dc94b113b9cbbd5701)
(k 0x10147b35214c4f554418d0a58c0d110c5485babf22a85850d5b0b4553b629eab4a6618aad60885ce4b126d134ee02ef))
(k 0x10b2cc7f21521050f3e449fe1690a02739cac5244bb35c4da223ed5102dcad8a5dc05aa7aa42176f51565dc05cf2d)))))))
(b 94
(b 109
(b 155
(k 0xdf0699cd3661a423f956770cf398594eac44d9aa498e61566734c7322903469be20f034867628473354b125c9330cea6d)
(k 0x292d301ad62852bc8b4049713d57034a415983c859a22dbec32ec888fe5db54c5))
(b 144
(b 155
(k 0x485665926c2748f2ed266d3749f20e85afc34ea6578e69886d51d3ab114985823e3b6112b85a736f3688eaa70199a8eab)
(k 0x5698a8eb341270755a42949766fac488a0e4ea2694841daeab2ec8f31616bf))
(b 137
(k 0x55c0d013148387341d8a5d90a48962679af0b055c1dde9722cdf)
(b 165
(k 0x5d95a6b95ee726cd51be7791e5dac48b0a4b0d2520eef7399a6a9a681aac354ef69a5a6f20e1cac35889e6a9166995a8186b6ba944fd4b8195b1d)
(b 158
(k 0x15362b9c2ecef48566207096fb0cd716277a1662c1c20e064991e5796e23af97393d6a836c849d46d620b181ccd11485ded3)
(b 95
(k 0x107244d71517793e6ba5258abc8b077a44459998a25e751bc45369ae06d5596295c0cd515e56bbe865280c485a9ccc4522c5f86b5591e5b9b4a535ea2d3)
(k 0xd6bf1b91ed341d0b1d283a6669883a4cd336bbc1215fc0d0b979166b9aa0ab359aad38e8d54bc1ad0781afcad2ecefa8a34c3)))))))
(b 100
(b 144
(b 155
(k 0x7d23c6b2c4e5099c35724798641962590b960886ae56f304b2558a9a748f305137d8609576123d3d99a2409d5c93cbb2c8d69ba665591e555474ed334dd6291)
(k 0x6b4490674962b91be94aaa6b9cac32ecbf13d899be5d9630b))
(b 158
(k 0x24283a6eb52452d13396a0e3be966bab411eef226969ba4638842daebb37d073ec165de58d2d22c3)
(b 165
(k 0xab77ad4136c177b4d2d3ecbb0b10df1ad373498cbb06b6ba964f91e39488e548d12176d7224e2c304267256b9d0b55835d56e742d869093707)
(b 137
(k 0x2e5372b50b37d2d0ab9092f07242484ef3ec779770b5c916e9)
(k 0x12140c832c4d50b96785cc8cab609a6589f6ef055b9e0e4d8bf296ef354df3ecd71427d9be9b699766183bce6b9296d52bc8318cd722cc32ad6b51)))))
(b 88
(b 109
(k 0x1566b2b4c51cc9d2c413935962ab26da6499d25cc0c3ed82808e64b9aed50c12a9a67192e6a95e5b8e34e8a58c2cf46ce52dc9da398a2b4a133ce92dd13275f613655adc40e72909f6a1314daef)
(b 91
(k 0x8533cd71ce428c572a164899a6ba061256bb9caf56c1c0fb5bb7572039ab64255b9d033bc1f6ad85a06909aeb9a1ba41f673569725883be1abf2b4b915afb35d42d3055a46165882ca74fb7797ee3)
(b 181
(k 0xd50a897e57b9df206d899635f46d4b3160606d5fa849f2ac972449d2b5aad342cef4dc26dde27290a96dd2756d57d72699cee918a0626293ab926dde4597ee3)
(k 0x1deb93ec3edaa2e4b1779ce4a4d50fb5cbbcc539c7dac6a6d30ef42ccf5c962e33a442dc67485c964493551b568e32b59e6b873963072e46f1031be867d9ae206bf39cd5a8b4d432f))))
(b 110
(b 109
(k 0x10adf55a43033ecc509d5895126d074e503609561435f274ad369f6ef)
(k 0xd53bcb924d214dc49a1656a0673c1c73a3a27827c2ccf6e8dee91de3f90d484834d9567389b40c26ebeef3ecde27adf315013ee3ad3))
(b 98
(b 109
(k 0x37c0c7072155674c0d293ec8f0ab3695e5ca1a47891dbc9d4dc5466e6d2a256a4733609f6ef097358afbbcfb69a46d5)
(k 0x1f6b92bcc14b5234043ed72182ef354ab2c4df4d860bbcab35602d3069d45de26eef809ba0ef4db4d073a5f6ad))
(b 90
(k 0x3d562351eac31248f3ece9038bed725587783562e3)
(b 86
(k 0x1724b93e57b8d0729c1b5a67195e60972214e34ccf923c38d564b8c4a19c682ab6959b5de10b479d2b933caf304d32fce7355f62e4312fc6d3558aad)
(k 0x10780ac4f5314213ecef3a40830b5896a5f986e34dc7791e97a3a4f93a186975a821104fb49855a4c8f25cb909d20862ef2c8e71de9330cc2ad)))))))))⟩,
⟨(b 82
(b 102
(b 169
(k 0x186669765a9465516acf9d266a12d70df68986669294ddb676856b6cdf30e8b63156619465a9be07f7b8d4a34a54f515a22d5b74b)
(k 0x15abb37c871b6458fe56ad44794e6f8fe86818576748fe769be35c19ec5395a5a9a27b9d22ec216b99a8d25a1a31533509b1a1690828dbf1943509998e937d473e50d33485c7e9729))
(b 99
(k 0x61154cb52ced35c2a3074a5d276c849ea8674a964da1a22a557a9bee71962a853dd3193d65221acb3d57f33)
(b 123
(k 0xbb7b96a5505dafc91569864c8f630d8c0ee8d569327496a3da523a642d70495f9ce2a8c248a3e1beb4c66534b0478e6e22a856b7d0d4265333)
(k 0x68ad4c3184c7334e90ada197e46b9c552325aa529991a17743235196b9ea8b09b1ecab6d9a274a327a91a6394b1fd193d455235be91))))
(b 89
(b 102
(b 204
(b 70
(k 0x22db2bb2e41df7165972739866b10b6593655972df)
(k 0x1aa6420e332247216532378424d0de5562c2649a2c84d2e4422acd930ccb1c9f437ce9336521bf0b28d3e16da3b44c337ccd8383f8c43928db265))
(b 232
(k 0x74aef8b0a38e6667d2445143646a669b81aa384244934d71644ddbe9eaeac59768490b1fdae7683a4b948b2c76b7e6669)
(b 36
(b 70
(k 0x12da7a72a8ab66b51d3729c779beb92423fa0e77972d7151c5a7acfa3e9bab73306b5d97277835b2cab2e5bf63)
(k 0xf61c954252d14c9658b36454c51ec72941cd72289a8928e18bd9d1e666fa0e87b0e9baae1a2550e4a327c4cf4adf0ab07426c67d0331ec620381a4f8b1c1c9f1bca34cc720e6259ad3265))
(k 0x154b092d4f752a8d3d6b0ab5706b3bd965da0e0d7774250768d8c0bb349a3a5b1afeabccc4f4aa2c8ca1653227b6d50d095dc42c6b2aa673747cd39f))))
(b 90
(b 158
(k 0x5fc511a43d0d9a28e63d93e5c9ce1be2534d8c144f64f9b26893333)
(b 123
(k 0x37c6321c9934451056956ee7b01cae5532a89a28a6e2e9329f06b98f3db88e75d9be0e45512553a587a21edf39d455d533425214de5269)
(k 0x1cb4483a9694d0d33264d925283826aecd137cef15a2aa6737a88879543d4de869b0dfa29727ba12909215166f19)))
(b 114
(b 204
(k 0x1b2a1134950e4cb144ad2646f9b2659f4252cb4494e5c8fe3e92a51994498d2658ca519421968cca4d94a9ce55)
(b 192
(k 0x10d6f96c7f28d51464d90b1c365e288fa2547d134654cbd535)
(k 0x144fa37d4f4dd514bd474a8d255087b7d9683a32778cb3643d1a4ad1c8892fd071f4a37a88fcbca11296f97266a0e5f9b273a54ab63)))
(b 132
(k 0x74ae5de399a55341c8b21a8c8fe6c9a283897a6c212bd53126864bc4946a24248659ad1673886338e65a8ba4998e43d07165430d4fe46a64a3)
(b 60
(k 0x3fca4bf2344bc92688693fa1676ae4a3)
(b 48
(k 0x52e8e8fa5e893249506cd544b1dcbf44abc9795a1d2770736f90e90ca4af4492acb)
(k 0x264892346922c97897c1cbf25e8d4ca3264abc0e51234ae428b194ca865c94234929284336523d8d273a65974b28c22e5e365323a92a649423494733)))))))
(b 103
(b 102
(k 0x618b28924420e3912882a39290e66609f2f8e47ba59f428c251c8f66f8826691a6507f5d9727786b6f99a69)
(k 0xcb1d25c9ae6da0e51a84df2bc22dd27b99a5a8252e965924fe61a0e8910786844ca49f6f9e6bd07d4f8923a91a41ce927d3335c8d28894ba4e74ccf93ccd7235072ecd291))
(b 159
(b 169
(k 0xa1aec29d52264bb2c55e50922d12f4ed091264a3425764d98621ea3c349b30d6adb09187952a5932469aecd)
(b 113
(k 0x2967f324265963d89946a865aa66349843d15423536b895e51a44d701fc7645dc4d255c6560d1aa9)
(k 0xa79ea32db2c521495153cc29de6d139cc30a95a83fc949b252871dd965398657857cf57ee9172929522e4bd4848d2a5da4a47b254bf2641a5224c97e54d2c8d3f95ecd)))
(b 75
(b 187
(b 94
(k 0x1071526892a668828c898cd5196fd8cef0ef9a9ea8cccc5d4845857f87aaea18abd151f5de334b)
(b 109
(k 0xa1bfea43d35c112a554992208a25e94221eef21d0734d8c36dde509473303e8e4355497a5086daa4a13495b4b)
(k 0x172df29c4f9de83898ea5636fb06908df434f93650746696bd31cd10d9a198e6f9ea8c9daa3)))
(b 194
(k 0x27ca928c3d1b617715518925f8f65681ca54a91f57a22aaf36ca332ca9464cd4cd8c549ea48946364df28e3333)
(k 0x65a246936c910a76c97e658d93b8c2bd17e6c9ae839de6d8db2552f3bcdf9995136ccb2fe96990b97788abbd4511abb1af076dad4b1ada8aa9699a3228ea5b650739ea2a3)))
(b 68
(b 187
(k 0x14e4f8f6a932cb91740d6cd29d5224a643b4a7a59966c932549be2e4df1d4992a4ef41d3ebd0a7364e954a667a996153635448d26d433d5190f965a334b4c992a3)
(k 0x15289464cb10f2fc9265a663d4cb4582ee0edb22ccb54a640957ab657207254abdb6738cd4d996bd1b26491a1312f5eb3355d4b184cb35ce74c84fae4264ee5d8de4f8fed932d52a3))
(b 190
(k 0x4c97adb2fce717e3d97a46abc659ce99a2c58db2349428591ab92668a9cea3)
(k 0x1476352c28ec6659aeb9a64065a46c639d28e74cd5b4cdfc1bf6356e1e1eaaf36cbf2e6671f099a6d5e738b54cd515c996519b685cdc2bca332ce74cd3357)))))))),
(b 94
(b 178
(k 0x24a04b70cb2dc9240966398c2670351650230946831d2232af3a51e308822a2f94ec735bb5c0d5366392e2c43ba6c7f2ed028d9191ad1335cdd31d1e4687f119479263f91adf184bb31d6e91)
(b 170
(b 208
(k 0xe7204b340cf71cc5188e9fd1b1cd015481aa05666da0c25cbb40a02589365787f4791a91)
(k 0x73a454b3dd0f0bb7394e8196a9ac6c58e6e1ee9729e92c3b1e81840d7d379acec485ba5a85dc74972d502538831b491478bb2bc9325c7f5252129def47))
(b 194
(k 0x9540c7443c9a8f2c47d0599ac971e502659465b8e60a9a39acc28311d3a51e5a8204fae95398ed711e9ea8e6ea32b59ea3d51923d7f9d88f2a4dd2c48d3d6a691)
(k 0x8f46c51105334bcff11b599ea5492281))))
(b 90
(b 174
(b 178
(k 0x7cc9d353d4dd0f547d149ea771b08f6ea6abfa36a591b37)
(b 202
(k 0x9eca57359d31077c9ee694bd426d1e549ba469471b0dd47962778e93a9ee1eef539cef28e7b37)
(k 0x9edcdea64e950913d6ea6a3aaf6bfa4f372dc3754647898a6b4b1469ca6b1b4f6ce1497bc6cdd4d6123048f53d5b2dcf742513939eb5f)))
(b 194
(b 89
(k 0xf577abc3dd5e0e69d8d54754a2e249ac26d826eb1c1bb179c9cea9a5254a8edf1196f92e559ae45c39204a91f449ecea3a2e6f94473152691a88ba8e3535c972acba7f)
(k 0x4f4d6bb1dcc12c4dd334738fe8ca260feab2fe9ea6e2ee91829d8d2b5866bdcc137d192a6be37cc18ba8ec30c737ce9039ee0636fa5cc7588baa3))
(b 214
(b 64
(k 0x46d274ecb345d092bc2ae4e51a8e136c78ddcc479668d9569495e64a127f051be5139390137612669eaf7)
(b 54
(k 0x63a26a323c7f30cf74ccf508ca3c9b6f9b6599ee3e4c72c547270c14d9d26195651a3717)
(k 0x7749a8c8c9528f2dc40e4e899627ca3a182f924c7725cc7519be0ab6f9ef273d5868b9d21f2a2a331713d54a33274a4f71f27b9026ec2461aa27bb4a409bf13478d51b)))
(b 204
(k 0x51dee51c254f1099aace40d8b5cc40c259759d31a9881d4d5b62d3d4c68f2711947ac2a994644877b0cf93a5821bee928d6e849bb17)
(k 0x13b1029dc9d835ac54d1e8d94717047c9d09a990207f57a3e2e5187aa3d5b4ed1b28e8e2a71b07ad574a408af28d094c539a98f723cf92068f272c255a028d9d251c5ee65d)))))
(b 82
(b 164
(b 202
(k 0x835aa6ca723cd71357496a972c41fdd25aacc0f6315cd066b99a1834b1fd1ea90fe2c906a3)
(k 0x9ca0689a675f5bd4f1d4cd61cd74bc59982518c7e8c81dcccd61e766b8c12a4b328c90b5ccdafc9c37ca92ce3a4e59a51854d4d5f404c136cb528daf37))
(b 194
(k 0x8baa6e92d4b13dc54d1d6f8b157d2f519d29da8e609d4479465aad64b860cec5d32cdb8e8608d4972ccdb28e8e831d244ce9548e6588f25996acd0a73d96a2483faa449478749f546d7)
(b 64
(k 0x57d470975a94e59852ebef746c2377381d4d47090b50f45935c8f0b347b98c9425ad44d4faf851be50903f9dca7519124dc0d3153ea72728e5a99a4d94e478a76b94717)
(b 54
(k 0xb528c077085461edcd2f8191e3a99a6b828d6a3b95659936539830323ccd35ebf275bc4b99a599ae51c5d4f)
(b 44
(b 214
(k 0x16693304cd35c9b1524b8ea539ae3f966b50752a4da4b884d1d824e43d2a4fe8f053a4e67819523f9093a8b297a2e0f7a5c251749daea3)
(k 0xb251a8e60c9c5b9469ec5ca90c1a39966b9b624ef751c254f))
(k 0xf754d1228e5551c9c2d5820aaa7519b70953c225565394717))))))
(b 122
(k 0x1e51e578e434acc9728c7fa123aa6e93947530972c8599452a51857a4c33a8c579468f3c8474fe8f25c47abcdb3ad7c2261e2d4af7b8ea0b53eaccaf559461968928d1f47)
(b 102
(b 194
(k 0x1a4468e94851942d1e51104611f4f70539451a4b8c249b5c1a51e2096aaf8da3ca4e06b5aa34c30a7348f2368e68f289531d2399ee77d1cc2830f24686b1e46d478facd)
(k 0x671cd291eca352c94a370f0b2113470d6966b847945b76954728e9ac6dfe23cb751c6187c9c1ff533483051d7f99b530f746cc247c3e8e0d28f0f7a99fe411e6bf09))
(b 170
k0
(b 99
k0
(b 86
(k 0x60ad4f7bdae646c3c12eb58dbfcb9aa617449289fe8787215e60a3cb52cc419785aabc539366125cb31044d94e4bae65591effa3c9c3a4ab23cb7b984659ac11fe9627ae92acb715e18a3e1f17)
(k 0x15e0eb5d1e51ea9806b924fe8faf9d457a366e511853b09317)))))))))⟩⟩,
⟨⟨(b 104
(b 156
(b 169
(k 0x3e50b4c449e6216b473585d4d94b55a22ef26a939ea27af549c5d1d5de6ba16db)
(b 189
(k 0x2d6b682b854b3cd313d4dd4f419e1a82bacbb36d2f1c275a7a7a8756ec2c1d74726e1a959ea558556b67582882d1cf588a16ef)
(k 0x21aeb42d010ef80a1a8ea2a97ad684a1679cdcdb4444f5b62bef9405c28697e28e6b44456ceaa396af926d0528301779e6d3)))
(b 146
(b 165
(k 0xa32ed0b464a1a33071868c9aa43a82949462528728cbb3e5d74b26ea183faacc712dcda52a9bce9627d412248cb0e66ef)
(k 0xa9c6c1ee3261d2c9b38c799f28597616b1e8c2db2c4ab26cc383d148293e619e68489f545f33307aa32f96da72949464da0a618a5c9cf34e5254a5334644f6324dc153129682a66f977a12d3))
(b 96
(b 165
(k 0x3ace167d1928d0b1556a9f270a3285d6485c1cada3279a16ef)
(k 0x18733143858eaf30b55334cf560c759ea86a168e9a6ef13377a326dc1c838c22798a5a945414226d63accc618c8e1224db11c83113193d5a6f9))
(b 86
(b 161
(k 0x203410ef93a17074ac18b55a1ab695a4e1b4c50f46199c64356825de223d956146c575a161ddb74b)
(k 0x156ef01ee5a8cb14a33be02d536c23287829de3098a5190d4ae02eb119a19e618a80ce696ada0b0b))
(b 76
(k 0xf938c20ef9369d661893334f50b1469e9de249f269a0f0515931e023cd0575aee93893d55f2c5)
(k 0x41cada33010445aa4f316326387f69be4889e6267197c9c67aa0e3149b28d8e145a5a66f5424f9405d661))))))
(b 114
(b 181
(b 103
(k 0xeb1fcef0ef7ca167d9be759d4405de759f28c9c23a8e23b8fa20f1f9da7444dc277a0e384ef42e3289)
(k 0x6aa74ef24cdb1262893b593ac9f0eb829de4f9c26f9f69dd1c44dd680a165f8f170cd43bdc2759b65b9133bd3e45877ad5013ad6275))
(b 188
(k 0xdf70becf33bc868d580c4d11425314ec0eafb8c87527ca352e029d9bb0b10144a764ea666989d44c5b1ed314ed118cbe41c3351c6821470b6ea6eaf855bbce144602f1)
(b 195
(k 0x4acec972aca344c9f1fceb0ab7d8e142cef4fa0e809e68905acd9aa42ea6998808b6266fa361770141d139da747daa699a8a4aa0e98899a16ef75a764cdbe4cceb20a8cc050941e2675)
(b 171
k0
(b 202
(k 0x77a1adf1463a9de86922eb4246141d3b13582a36c58c2a59199d84656f334155b4eceaf90b5419de2970d3bc9175a0ef1)
(k 0x4ab54a33bd311fcf91f6759f21e9de69a74df0a3759c2779ea6f9663fbc428cdb7c8df3e5de618c3464999e2a31cdd69f))))))
(b 144
(b 165
(k 0x8caae269d294a32c4c70d7aca2695bac23287a5a262528728c9d14a58c4ca175a0ee5)
(k 0x9d44c751cc4f53aa3a974514af5284275c2a39ae95a3afb052dcaa56dc1cc528a4998e6f9ca3954b44cc5415d6f3))
(b 129
(b 161
(k 0x11d4e9127292b396be6b924509b655974146e12fcdbc6956142bf28ca52aec20eaa1274ab419c44597e6d96255a234b)
(k 0x88a0e7a9e65fa02c728e70a02869e65f895a7d4777bc44f60e80835cdc7126cc33cc2d67a80a841869682a95dee5))
(b 119
(b 96
(b 74
(k 0x42d453d50541c1e6e5779f67092a970eac50a34f9deaaa326a885bcc754d4a37290701)
(k 0x3ccf541ce51f689c052b26695906405ca79839627013ecf5af9242270126de662a0e828f53cce544cef41cc5176729de4ace589c049337))
(k 0x3ac4ecd540522898e26b91285830a574b1d50527c52de6d77591303980a128396a4bd2d051c5caa50d580a2638912515053bd070ef79a326a97694c05cab3))
(b 109
(b 194
(k 0x77a74df3d4614ed1d38513314395df0742477a1a7592af12b270a268ca2244daa1acd52c4eb2adcb01)
(b 169
(k 0xab8e9caef018de33d778ea6ba266fb6c20df311)
(b 179
(k 0x1333aa8aa59567aa22eb1befb3144f9f68e8d68693655a22ef06b6a95701035946a25f8b4afe2252dd654556f9)
(k 0x4453a80b851d394df36c2229f86a0a899562b30d80bac3ae1a0d69f39547414a228f053ecea1fd5611635a7e22ef))))
(b 99
(b 179
(k 0xeb294c34b2247535c9d13e3a9ae898fb5092a528920ea714e8c35739435cf9759ca3aa5c29656418ea9b93e6b9cb33139758338eaf99589d6ba8ec510b558d670ab26aa2301)
(k 0x10172c2c31d223a9ca55a02ef))
(k 0x1417cafd110e54da22ef0f93a9ca59926309e2db)))))))),
(b 82
(b 176
(b 210
(k 0xcd2cc36e7a5488f3751f59c750311e92b2e6d952d7)
(k 0x36c9a598b3973c4752a435e6b870f196a3e0c36925cf139e36a8a97773241acb14899a94aa27393d475b14a55161de20f2499b7972a5b127290a16949b63747f40507a8dedaf37))
(b 156
(k 0xd1b2f5753d1b1392ea96b8aaa98a66518ea9494b8e9530914b5198258892c1e721b70742d0d66886ca48f4052d1e428e4b076b860ca45d5e479123330b56d982abcf63b37)
(b 206
(k 0x5ec391847f3751d0485071ca53831e612968c14e4d78886faf4793046124507484a92ee3b332cc2a44e60e85a428ea52619e4b3246122e9426b97b1b)
(k 0x4d54b2f331466ba1648cdd872cdaf23e5e836e7b094dc59296bd13d01876a8d4b999cea29de91269ae22294d2d1d4251f0ad9b92251a1276ccd570ad28e1281a3a6bc6cc377))))
(b 226
(b 90
(b 46
(b 99
(k 0x24cad36cbb2948d0c17698e5d96e8d9844998235976479344191e499b6359765d0dd5c8ce969be809767b88dcfd1f4c5332ed09609567d)
(k 0x44b04b120c872ac1333f985764d9620ae793dd7255ab4334c737ced3989aa1cdf44ced425825db0c44e7a94a3e8da6627ab939c84ccee20bb1f46d4b3be8a474ef3e9454fd3339d768f))
(b 176
(k 0x23cd28edec5924c6129460a3a498b31ccf62e51d1451e5194a4d0930a8a251a3447cc31ac97d785d9ac832dc404e7d79e25ca3c3a2066b4f51d334bb16e970ed4d582c310b9aa3a92a528fbd9465d)
(b 56
(k 0x949ccc123c448d26191e1968f2b4f33d08f8eaaa81bbc25e369991e23d3346e3e73aeca3)
(b 66
(k 0x23ac14db7c8faec6fb0d333dc15cbb1291aad0a115cba46a8ca5)
(k 0x11d4fc23b3da2a029fc7c28cb234ccc4f682278e6348a2999cf1b0405456fc7cef4fd33bda254b2344dcfa2c8d24397651a663c93723d0960cbaf1)))))
(b 114
(k 0xb2309f5132cc4d2b43919447d3346cb92b67a46dde23b334fcb352c25e068e95a30c6dbe0169667a94a077b0e62689)
(b 66
(k 0x3b5464694a8e9b6c92b4973051b35c608b24699a8187b2d53344daea1)
(k 0x4fc8d91211eb903469114891443189946a147c8d2b5332dd374243c4b94cd033b4596491b094d7474894dc2e47b35cc136c6710c4d33509332861279))))
(b 70
(b 194
(k 0x1729139d011854f4741748f488750dd3998644d1d47a44bd12dec27a2548b174b2b465c913a85dac291a79b73317b2f5421e63a46a72172478851d5488eccc5d08f5ca162b8bb3d544c34a522f1)
(b 170
(k 0x2f42a5da8eb2699d3c612cd4b08f2d64283a36948ba68a3af1)
(b 218
(k 0x11f4f2f54b32435e72a0a6a94929a5c4c36c754b44d2a57a78835a3ca5077a3e3a839d4ad22462d1e4d2ed2230ccc2a5133c5424486f9b24d3c4c331cbb1848967d13235231b)
(k 0x1e57259cfcd73450740d6f054942252cf2e37d8b025c39b7139f9e2999138faf444ef68fa66cbb0ec9))))
(b 58
(b 194
(k 0xdd6f9825da66daa448f0f154a963f45d23d223cb343a94b123335e57f78c75390ea7896e5096a548f20ba912a626d7)
(k 0x46ca123a48952609663c8c2649426b82691e9128637671259ea6690a6296a169aa9757099d3f4a47a261e4b36496aab97b1f0f1548ea598f309))
(b 46
(b 170
(k 0x1da7d1969ea9)
(b 114
(k 0x27de21a9cc9321c652ce11bb3a264d226999946bd288a8919f53f4a9f9e2899d461)
(k 0xd728acf966a5a269a89ed3e3678851c6e664d44a6ab0b20d1f23c9ea534b21a47cccad9ba458f0ed59cb389b1e3aa66c59e2122f12e66ec9)))
(k 0x498d8b3c6d123a8b39e4b31248d89a851f1850906fc6c6147cfa0c224cccea2676755d294fd12bd))))))⟩,
⟨(b 132
(b 110
(k 0x13b8c9149f1fca743ce90839056a308fe7494e8522616a9605a9f56d2b3a4466970fc184f696f94dd153a6d64641fe327a94e74e0d4b4de766d)
(b 109
(k 0x151809e7373e453a523f9ea464e19ba041c5f2839b6639d65388cc1d2912d7ca32fd234fe8f03fb86027e9eaab1f29b91a36a328f8e27a946d5)
(k 0x1fa479e71943c732ad8aaf0c783ac41ea8f83a3279afc57a0e6c82570b35a5299abcd927cb129c97454eb80b0ce9)))
(b 174
(b 212
(b 52
(k 0x6ecdcaf464cb30c8f2c51b26eb7a8a24a366aad416af937d2d3a4e22ca326e912ab0c56f95e6588560cc56e9d2b7)
(k 0xcb0b3388922085d30a544d2dc912147a8e6464f55b8b22486fc646d98add25cbf2cc5a9b81eaaf099445d9c4892e83e6de8c9c45bbd6766d))
(b 202
(k 0x4f5f3974ed3113db9bd464ede2546d4b4db28c91214b335465b9b1737)
(b 222
(b 74
(k 0x254ab28cb718a559ba5d82bdf2dd36c7cb7ce94556e6d16e3f9564498e6a87cadcc7164d546676b3)
(k 0x12b429145d23465354c51242df2e4291a5932e9da6e610af234bf2c882276bf2ad121baaf32c8d3166e31))
(k 0x3759b1765d24559b9cdc4ddde7a9f29ea574b08f66ee6afa969555d3b1614eee6bfb167aa8a9487aced4b65d8b57d292761fcf537ce728cda48a0e4291ab74be7a1f29dd165783))))
(b 90
(b 119
(k 0x59c7d3b54c6d4cc1f5196a9466f91f5501b5aaaf28e028c9d72b166156df7a95f47)
(b 110
(k 0x1079d89b8354c09a0740a15331974ce0e8f99437d3f8c9d29bab64755b9da566d15e83abea0a5a6da6e959d28d)
(k 0x13759a04ab23c8d2bce91f21754536c8f2ac6d1951b8391a6a895b169baccaf234652ae32bb)))
(b 97
(b 108
(k 0x4dcd6411c44d0a99adde10ab6849f24f4f9425314ed5b2c8ab4de8f0720a63a567c96ae91134047f4a5022564719cdf059369fd6e1fcf94adab19)
(b 120
(k 0x3e65247a121df013f66e61ad4206a61b56e2050923e6f073542247f23d6a5595e0399588a26a04412356f19)
(k 0xe657b1cb51944d37ca72243e56e4292e16a83add1b2fcc30fd5ab555e0896e9026aadcc331d462d48f29d29224732ad966d)))
(b 83
(b 108
(k 0xada728fa3aa3a0e411372ae565ba3a329aaa39c47496a3f897404f96aa328d8c4950bb35a126e9d21766b5163220f5355d5f4245aa333747e3a16b974c53747cf54268e1d2451742d4648925e5681)
(k 0x124b10855b956a3b6d2b049589d28c847c1cb74644763e95924815ab2c42672659865ba8c51e0e5f96e1c245374ef4ad19254b70959244d96a3231d46813e56ac5))
(b 119
k0
(b 69
(b 188
(k 0x77aacf91717ec6c2ed66d509dcd4d58091540545475fa79cdc80ba50b28a31556b091e499121e6809b485235615143cea25991aa2be56e2b6b3374f93cdab19)
(k 0xb31965386f98b374656a06b83cdce93e5192c566812bc32caf8398a969d28f0ef9b85268eef425614c60e8f87cd863274aaca982cacd533144d234465f2a59b53fc1a365fc65216669b8a5c663eb7))
(k 0xbb0e936d0a45adc972fc0dab78ca3655a5aaf1192ae8a9487ca0f835ba36b3)))))))),
(b 109
(b 84
(b 82
(k 0x1b7052ac185b6fd3bcf340cf938c3e65a3fa2a6f9b632cf9999e3290ef82a067c9471b0e66d891b2dfa8c99a799f345)
(k 0x8aaf9aea28fc3bc59639126f9f3491293fccc266ef8da526b9b66b03f9fae93e551659469c9e6187732c4f96f9b6ab))
(b 66
(k 0xd722caf47ca30d49729425e366d9c6451653307cb5c454585d1fc73658779f2bf578eb3cd1146cef4ba3c32d2a1a89a1453fa1c3726c7328cf9334ba81096abdfa819e66f946d5)
(b 54
(b 93
(k 0x2074b1147ac6d0520e719562244b8d9466a9748da3533)
(k 0x2ade227b2c8104d2791a4aa2d3309e99abc0f92ea05e287a8c3e5966f946128c72be8a78a663f89db1dae0813fb2d1537ca32e83fb5d1a73))
(k 0x9731c812bce329cd501cb1cfaa336c459f2579566d8ce6a9460a563bf5033e43e5965d36ce625))))
(b 113
(b 123
(k 0x236f938cef54d37)
(k 0x23c1fe0e3286b25d1e719162488d22c8555b6cd50f943ca7468f50f93bce7369227f107359f277a3a09bcd4930754e1645984e324d1e1f2739ac0bf0730cda429fd560f58ec3daaaf))
(b 115
(b 72
(k 0x11ef33a5c68ca6e3f91a9722c14547a85d2cb0a77c9b2a33543e51a719de9b89d9fc29c8983a34cb38d1e3f5aaaf)
(b 66
(k 0xa522c23de68c91a669d29732c839f2669d2a335446a6e1ea46c1d1926a8cbe51e659aaaf)
(k 0x116a512a3c810f947974cd23429d5e4b994d508f35ccb22c732e8ca469623e473194e95187ca547a994734dcd92244d3555e49)))
(b 119
(k 0x204651f4851b4b1295190e973962d70479ae79aadea973ac454d975a0e559ce749aaa322c39d197a9de92a5a8aa067e9370da85aa699bd51b07d3991e9b79836c64c7455aaaf)
(k 0x9b0e6789f27a9be79c6d0351441df2819de73946ab096ccdc677a06d5036bd49b8391a6b8e33555e7593d3d50726ce3234d551828b3d71a3285a06df18e5391ef92bd964bac4e9)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x400002040100100002000000000000000000000000000, 0x40000000000000000000000000004004904d2092410000000000000000000000000000) ∧
ClosedState 279 (0x4000000c0100100000000400000000000000000000000, 0x40000000000000000000000000004004104d2090410010000000000000000000000000)) ∧
(ClosedState 279 (0x400080040100102000000000000000000000000000000, 0x40000000000000000000000000004004904d2090410000000000000000000000000000) ∧
ClosedState 279 (0x4000000c0100100010000000000000000000000000000, 0x40000000000000000000000100004004104d0010440000400000000000000000000000))) ∧
((ClosedState 279 (0x4000000000000c0100100010000000000000000000000000000, 0x40000000000000000000000104005004104d0010400000000000000000000000000000) ∧
ClosedState 279 (0x400000000000002040100100010000000000000000000000000000, 0x40000000000000000000004104004804904d0010400000000000000000000000000000)) ∧
(ClosedState 279 (0x400000080040100100010000000000000000000000000000, 0x40000000000000000000100104004004904d0010400000000000000000000000000000) ∧
ClosedState 279 (0x10000000040102100010000000000000000000000000000, 0x40000000000000000000000000004824904d0010400000000000000000000000000000)))) ∧
(((ClosedState 279 (0x400002040100100000000000000000000000000000000, 0x40000000000000000000000000004004904d2092412000000400000000000000000000) ∧
ClosedState 279 (0x400000040100180002000000400000000000000000000, 0x40000000000000000000000000004004114d0010410000400000000000000000000000)) ∧
(ClosedState 279 (0x400000040102100000000400000000000000000000000, 0x40000000000000000000000000004004104d0090410000000400000000000000000000) ∧
ClosedState 279 (0x400000002040100100010000000000000000000000000000, 0x40000000000000000000000104004804904d0010400000000000000000000000000000))) ∧
((ClosedState 279 (0x400000040102100000010000000000000000000000000, 0x40000000000000000000000000004004104d0090410000400400000000000000000000) ∧
ClosedState 279 (0x4000000c0100100050000000000000000000000000000, 0x40000000000000000000000100004004104d0010400000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000c1100100000010000000000000000000000000, 0x40000000000000000000000000004004104d2090410000000000000000000000000000) ∧
ClosedState 279 (0x400002000040102100010000000000000000000000000000, 0x40000000000000000000000104004824904d0010400000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 82
(b 135
(b 176
(b 125
(k 0x121049c0c5993b495a68a99b8c8f18c242e34ea9647a665096729)
(k 0x1592c4ef2929eac292aa2589df1d41d21246a5a6e96ab271a2290a0ed7093b0a7a52e0e6197a589554d52116f5093b4cd629ed15c703))
(b 141
(k 0x2132338ca5c753707eb3e7a589de9f30c90a66a2855666c146c4cd7a50b2e8fd15c703)
(b 156
(k 0x84a1aada5a7a8724a0feb9c35259ca7a58c1d57)
(b 181
(k 0x434fd40c50e068f85fc0cfd9ea6e870275c75f52d7381c845cd43679aa7ebbc2e73d74a9692a3e69bed09)
(b 131
(k 0x40e968714b4a5a69695a7ebbcd73ed151039790f3b0d79e95a26ed797a724f9f745)
(b 201
(k 0x2e9f73913d889423a60ed713a8fa1a4cb34fd0e957e422c34b4cd432c60f03)
(k 0xaabbd114dc286d7909de495439caa30709f83a4aaaa6e14374c1d3d6b8fb4559a46d9955c1e93a3a9324ba96ef2960759)))))))
(b 131
(b 117
(b 167
(k 0x1335649cbbd2b1554bd3599c651305b508ef4a9664991a16c871ad3534c9525d4b4b)
(b 175
(k 0xaac14fb37cf14550112b899de97d446fce45565e919f689d14494f94193e4694a29487174956b88951435bc55b4b)
(b 119
(k 0x5698545404405ae4f95a9ac6486a02ef)
(k 0x7cc4d594050d37d3945496a2a80bbd2f2260ba92208662e8d69cab297827a3cdf4e50d4bea27b3ec8c9f66fa2677895ca54523d5527d154d47dc670244ec2434954650937d2f11e4fc4ea29b))))
(b 129
(b 126
(k 0x4e8f6e508797a72ab27cfb09972c4457d055cd5b4ed396f850ccd3b77850974a52369703)
(k 0xa297e9cc0cab0ab5e8bb25cbd888ff2d03dafc821b8da0fd4e93e4692a5087a6b2ac7b3f96e2d855a649316c831f29526d7b510831d57afb))
(b 93
(k 0xaac0d453ec6fa6e5d899c659e919f70145467a3288a06919f73904d9c85dc05de9792a11e5ec755611380b5cef619360d75da9539454ef4ae232d)
(b 141
(k 0x4b4c3464fb27240435125032653a30a46a591140c9f4e4e6cf20605f9bad2e580a7296a32919e2b312943a024d842672ab16d1d26ea28cb0225683406224ce06bd)
(k 0xacd44c333cfb1511acab3f8e6619f6222831fc9d1cc778b63395ac32ad0359826e9d30ddee535d1948cfb142729de889068ec4d036784a9ec77aacfb23cbb26d7b01)))))
(b 141
(b 119
(k 0x2228ca0cef1d494a4aa2a1289a2a8ca0e233014b51b38e22e54841c67da29deb4abeb2a52aaa12588a4ccd4583a3303)
(b 155
(k 0x4749f444e511b95a72909627b3045e8ea609064b9ca4ea429b16eaaa52296c59584a5fa41d45ca8ea2c4de02a387ed4d3352e3a899f222d39606565553772aac237555891b4cd3d2ab292adc703)
(b 167
(k 0x5260eaaa4a9486eaba7252a565547d4ec6b44d294acdd71aac52d3361e328da8a16b8c9cc9dc052951452d3369ae7394959e197aace53d46d2129725094c056b2f9a632f5547d2b4f67292d15c6b1)
(k 0x1455556d9cac51d20c72be5568ca429e8aa98a9f20ce546536fd))))
(b 129
(b 155
(k 0x8306b3f916419430324c40c304869b20c7b544cf1624c9068bac858c0cfe4450d26c8b498808f51b4d55d3148db030d444d6e52221328911b4493a968fe90ab5163d860ccc6b1ed2d445caf9)
(b 115
(b 161
(k 0x18a7da7b7120c7b4a48da569999e7d9ca8ac4452d828da524aa7a67a0f030adab5037e99e668ba41835c6cad27545475122db1b1fe7721)
(b 146
(k 0x1370d13daca8a46e1a8cc4529145a894b8d99e608c11fcb1b688dc1d330fe35d2c9a92f3d7194b03)
(k 0x1515d98afd4845450e8d95f9098b0324258a32aaa7a5da1a888719ac4ce0e90d654b1322e9426284cc1ca135d14a547606cf0889ae1a8fa6e84a524e40d72ddb4d649ab3514ad8144632f1)))
(b 163
(k 0xbebbba99aab08cb1562a899a86bc52140d4523a8198a274fb1ad0331562cf2223348eb14952ecb6c852d06d62a972b29556f9)
(k 0x1f32b13262b94bb27c5151d608fe4e52f484833159e20ea5a43497c85149571b949d4751b4850709d4ee0e4c94a62b3d6303))))
(b 125
(k 0xa29ccfd4655926c7f22d394a5150f93f85157a7f474f14dd7e5598622afd22d03116c32ad9f21)
(k 0x40d2f21444f13e5294649b2ac7f3bc4e60e97a2661889afd391135fa0e9cd1569819f64e51322ab495661b95dec13f4226424b92612eef081a3aef45c84c56794e78b7501))))))
(b 94
(b 131
(b 129
(b 114
(k 0x89d46565d2540bb4b448779b4ee509624189d96d2b030559b5be2e92a75)
(k 0x3fc34a892e158e71135c4b2bea592f0316c43b6cab073444d62d9b63f8733741adde77274b1819561fc12d4244bbc6944cab2ec8736b3c9b))
(b 93
(k 0x61c053937c27dbe809ae3bcbb96a368ac446f9870310377a2291a5adb)
(k 0x1fc9f8e63f9ae2266b4f487679760e6771767f19c3fa5567011031b4e65daa21b51140d7a3f96661b7c3097a67a46a59ae598fe35cef37ce637de2db)))
(b 135
(b 141
(k 0x2c57a75073849de9f49438e3667c0cc3)
(k 0x3599a74a1a589de9d023dae93839fa779034dd4746cb11d49f33435c829d426b255a1a09bcbd4b35c35213f5090779c8e640d0d6b93e58c1e8a2670d8eb3c909fa84a1a0d786ce5254f5592c60ef1))
(b 141
(b 103
(k 0x2c4e53e51106d3a9f22c9caef30c0d739678fe9498659aa28d9395151b8386b28529515c703)
(k 0x16e6d4dd1b1247311923d364e8d6418e62a29f40c73394f945bbc809fa2751b2de06b1222419624a8da8d88dd2e06c3))
(b 129
(b 103
(k 0x6b0ea4e9ca1217c97421562448ba469ad1d3159f033c49306b2ecda419ae4a99afd)
(b 115
(b 96
(k 0x58c0cf921c89334bb07e9657658a2c27749819fa909761ae36a2c8e16e9d9ae8b1fd21224a20a26d22cb135d1a6b)
(k 0xfe8b47412b51459aee515122e32f110d3f4d621a6b3e6223f886b3c35be475819cd212260fd3fa2d03225f2b7))
(k 0x4e41391261a6b2751967a565b8949cd1115a9d28eb7485f29da2c3591140c082751b451679ad3a9492a5bac49b)))
(k 0x22d394541ce4294a06899cac33bcab023a8b55cb5de81a8a5f9e217e8f077be46b5591ecf2dca73c642dd11340c934655e7e9ca7c9365897e3fa728a88b4747f23c2ad5e5f91e3fb3e42cd)))))
(b 100
(b 126
(b 131
(k 0x15aef166828925690f2d35d1f46513105189ae89a664d4c28fcdc72906439ae89c8c12469174626b87d25cc134cb921c8d2c810ae4e544cef37cc34b)
(b 141
(k 0x7340c81b0cf923c819829bbbd193f43e4dd285569b96e61a0c216964f91e7190e4e4b7186819cc5b19c8b4193ab1)
(b 135
(k 0x41e1b4552c86a071320683a6e4f8d69c9df354743bc6b5b91ea2883d65034ed1339b74b128a908a2a590e47962779f6f5)
(k 0xe340cad20d1d11d25dbaab0779dc833982866e77a0673464466427d9deab6e90e119899ac449d2ef21d82b90819ad825c9de8a9f63bc7720da66ba42bf0ef60a8a81a7a90b0cb1))))
(b 110
(k 0xdb388ff130d341be44e92e1c4611748760b54df)
(b 86
(b 117
(k 0x1f6b94448cb0cab226699be559f3030df81a1a74a3adb12ba59d29da3a7c823a9615b4ce92ad72ef02b77a5e6fa3e0f44392a4d984b3a593ad5)
(k 0x24294abd0d2ac9d3548c91337ce347c3121cfb398df34c77a767c859c7632a2a26dd5586fb8ce94e830ccc24d2d1f61cdb4149d2cdaab9))
(k 0xbf728185df4b6fb0409735cd4819fc951848d60b54a7038ceb33164d7398f937ce544d563bcd337c950955f9de9cba58229797174751ae4a8ea729c461235aab9))))
(b 88
(b 110
(b 72
(k 0x3e47ca3a449be6ad0d3723af10cf419428185fa74f1388eb3b02e8de066a8e20e33f3edde9b91f13096b15be9b84ebe4f126c434824db548940cab699b72b)
(k 0x1c53a228ab471251321436d0a0715fd0d6f51d2b2153a91a768d964f117e6099f1f0df4ea2642850a151b6798afb))
(b 98
(b 111
(b 92
(k 0x3c4e352d1b21a6aa6e1078b60a766126e72a46a1a76898a5c65e249)
(k 0x44d8255484df0c1869566f9aa124cf4ec61a58e34e8174e381c4d2137ede590a9c75c68d8869d28cd2c8567824b8c85898e94ebec354fb35a4278a76d7))
(b 117
(k 0x7cc44b13bcdf2ac1cd9e588736f92a779d30335c958d23fa366b92a0fe4ad5cef819f6d50616f869a24616a8e61f6e30ea6d276266b9e2db)
(k 0x3c48f1cc2071336cf1369ae9d1fcdf354035a757ed33681be359b5a703559d20df36e0cfb52daa669ae1d2771cc516068ea6e6d0fd439aa7db5db6cf)))
(b 126
(b 96
(k 0x3a8f9446d1dc47976358a27196489)
(k 0x23cef2fcc137ccd19aab024bec55214c10b9c6d537d964424346d9deab3042a8d26d9e26b892269cc830fb6092e789ae5db546223277ae5033f4930d739b6c399828fb54c2ad))
(k 0x2bc3bd1b3c5aa3db04e5334ab0fb254c2729e246c52d2a77b053f36ce3394aa23b4b1151b3c492b905ca561a7d8da27d82c503bba572172c1124b21c4da8f99a9d))))
(b 110
(b 135
(k 0x21a7f1ad1d0ef67a272d3c4fb11349a427d94e9d91e78ba444dab23206589de92a7a8691e3bc93899036f9e307)
(b 131
(k 0x2acce6d07367b7d1503d9b53a55906d335c9b0a1779f63ecef46536b08f6818fec1)
(k 0x33d03304222cf60afcfd2c4c53c40869646d5fc4d3a7e95617f033753d4348b3bcad27d9e21a9095a41afcab2bdf2d310355a321175f48cbd4dc36aadde4e4ab10a3fa7f034b48b304fb26d62df)))
(b 114
(b 131
(k 0xef2246d23ca71dcb1135b79f6126d356cda4190ea1036c4d5b47c9e2ca5e56d0e1426d465356f9197da7417e3781a7223e6756e329ba461fd1923286cfcfb5ca5a95)
(b 135
(k 0x5591e9d93aacb3c4acef55a7a84a3e589831d112498b24f82ca4cb79b54221a874e963130a76e93a608852aca1588b14e4ef5251edf)
(b 103
(k 0x419bb033ed474ad393bd1d3f4b13044186ea84f97794e849fa47841bbd494a52140d1f58b7ce9)
(b 111
(k 0x48c971cca71dc833bd373a4df1be1f70d37e3237dde7ea3c19a2d892959f9f6718ee9d)
(k 0x1b4d33048b3a4dd474475de3d84e982df336066e91688ac488916908cd47a0620d0333d1d2c48f3bd82254c13bc3bcf94ab4d3abf)))))
(b 98
(b 117
(b 135
(k 0x1333ed0d4b4e948d3b41c96abe839f6999ae35e46172ef28a99c0cb113f49a670d71c4cf1)
(b 131
(k 0x25ead1de568da2ed7cfb25444506a4ac225a6a2dcb444e6a208da56c649ac8c849728692a2d93956cd74ce2337)
(k 0x9b175899f66f936b92c483a32869266993655963110bf899068392a2e49541dd25884da66e36fc0c4ccd37299e267036fa228e9f244c834fd393a5234ed3737d72ef)))
(b 131
(k 0x4ec4cfb0535687a3fa06559112ae6ecf2547135d23099bbce2209be4a8ba7d95ab9)
(b 96
(k 0x9507358926a89fa559363b9ae4a8719ad72d33ec4aa063997e7e962cd17233aeaad936df0afa864167a264386b3edc6779bedb)
(k 0x40e1a6eafccd37c74b6cd726c374d67d9d26d99a6fae41f7195c9fa7790d3c4af4ece31b5b66fa3c6d835ce6411b47f2bcfb3bc40dc69bb7d9e2326b3a513334fb34cdf15e952264ab5d72ab))))
(b 86
(k 0x11ecf6d83b92b0d5c98656ccd07db4df2a2ae4e53c4e330cdb558ab2e4cf565452fd1d3c4c336d822e477a5c6d255aaad15e4d8314a4cd399be6188c9f65fb746d4788b24c9b37cb930d82c5)
(b 96
(k 0x26e56ccd091b4fb0c371a66ad91941ce934d213bce31096450d0d2c830d19bad7d0d4dc34d56ad99869abe591dc2c5a677ab6b66ba7641082af91ead8926b8fa0df8fac4d71f5c651)
(k 0x2ada6e51b41aa6b4b8c4698e686892609aa4f904356b6a1aa6848ab20e2ea5c2518899aeb435ad6f48c3e5a75b54cd52096422e1a6a92690a0e628b93bd1e61)))))))))),
(b 109
(b 132
(b 169
(b 177
(k 0x2c2a313d4de8699a369db0cdd2dcdb)
(b 89
(k 0x14539b0c3f68a8da5a9ca6690b6ca88e678a66bca42c693e8096213da2da533485255253927b2c399e61e6bf36c9e6e96297)
(b 144
(k 0xcd559070101ce669dd151b81b2cbf36ce1)
(b 199
(k 0x1f4393e58b2c435e290a662ba36a316ea2a429c9b68da5d0118e519b69d28a80a6e9089f2c5b68d94673)
(k 0xa8cdc5380b0c832fca34652136ccb0b1485461b9330739d99e999e227d149ec6c9ba36376593b6d)))))
(b 165
(b 144
(k 0x1ce26cd4f42527f43b54b1484e1)
(b 194
(k 0x23c18b2b6391f5138515354317121b91e4acb465b3c355864790694ab262a2a7f)
(k 0x1133fa764b96672d2cc50629fd3d9d8ea1aab3436264859e5bc8c2ac218998a4a92525513a084ed96951aa65c4d1e276c55bd6752c589aa65c4e572d)))
(b 161
(k 0x1153146133d1346467a326aa7e51a372154444daa90848502cd314b723d168a8c544c9509ea557e8f46d2b6588146c9d09767b54b7315472d)
(b 163
(k 0x484a30774399b25254c54744f4db4cd0e45a367898a518db254a3133659b73d3165b0d0b5a8d8e4aa42629b715)
(k 0x8748d1518a2975128d339ba266da3225c1c68e5592aa344c8b36e5af138c297374f58e8a85ae7acb45427af1ad817546f1a5cb61af528a8a946b4aa29ca3303)))))
(b 137
(b 99
(k 0x16f2d41cd512d42502559aa1ab2d7ca0e3c50d3e4db37cd54fd1c10337455e21219ba327520e0a559472dd6f2ad3319c5920d1583ce41d4f9869b69ca2a77cac62a3283a6703)
(b 135
(k 0x874cd2f25cbb23af1484ef0bd94a3a51d1d8c99a0cf39ab66f050ab7796e9091e4ce1b07)
(b 93
(k 0x415150f937d1567d1c8cc0d3f27d2b0ef82ae295a1a5596283cb411f052066e5ba06838399d55640dab39)
(k 0xc591a0cad41d3b4ad031218298a559193e5153c4f52ae8a5ba06869192dccf314ef17a5bbe4f50bf78a330d96a2c6793e7882ad9f47829de7aa0e1e3091ce7241e3a0b340c6606df))))
(b 157
(b 135
(k 0x1094345941c21e1a4b897434bf83a42ad1629f145868a2ac53983b352b)
(b 141
(k 0x5151e40c24928ea9ea33393bc33e6e8d96e4b93a4e6329f04eac48f20d499ba331d14546e0e589de94811f40cef0b454f49d4a5c65ba3303)
(b 93
(k 0x102ab0e6454b172a362c9069591e4fa8e81b0cb7434bb10177962202ad2ccda8993ed5)
(k 0x102891fd67150fec538cbd27431d197ca2a969c65fa2c0ceef40cb1559064588b274ab20c8f05268b07719cd9a5d8a49de736187321c9544cbb16c4a8e63facdab01))))
(b 167
(b 144
(k 0x1451fe1a3790d13d4bc6c4cd3b40a36b5d160e92b2c20e8a8686f17cb125d456a93e94c048092a25d3351a8b15105aa956102978d8ab27c9d2541d666a58c2c7c836b58b4f4a19da068adf)
(b 169
(k 0x3bed255a725bb2cdf4549c8df9d91554666ada96111a8935412cd6b56d4365d14a292a308e640a6610297454950cbb9acea3cce771b)
(k 0x435452cd3b254cf05940b7c2670d658b333ca380828e4ab11bc2c50239a7cc36f8a346c4b8e6c34ccbf8a98f41139494089a397d029f93a59d15bf19)))
(b 107
(b 177
(k 0xdb1daa92edf36c8b018502e54ecf13558e4f97a5ba8c9b9aa41c7d728968e8ae479061aaa325cef41cea56b3c27dbe3a95a779ca959864ad8366d472346f9d4ad3966e2b51d3960e9d)
(b 192
(b 169
(k 0x38c0ea8f54596968924e9556d9c74528c33c8a4e946918cf32ca33acdd1b)
(k 0x43a0a66a26789de7acb4253554f9198eb7c0aa3a669c615acf474cd2293727c8f38d453aa76918a0a5acb274df48ce328eab0107325d9e5181ccd66d48ca346d96f9))
(b 187
(k 0x3bc1f2cf66a2c6d07396a023092a369e289b2c67a8e8e97a7893a80b7c485f280a8cdb)
(k 0x1b71d4b48ea8adf25ca309782ade25cdba2c1c1b97a4e8cd679467292d27cad3951e28e56073a2b34d54adc701))))
(b 97
(b 177
(k 0x4db7c276666fa12bb20c1cdfa629765fbbd2509767b0cf94343c546719b6598e6d5)
(k 0x1399ba3296bf5453344ea127ec74d54452505d66ef1515970d0cba289e3faa2b49464b9bf070cd26996398952f4b333c9d4788371a5701))
(k 0x5557a8308ec057a59b548b2fcc32b4e5)))))))
(b 121
(b 82
(b 184
(b 226
(k 0x1628f86a999ce2695a911229c9462c8e366a2620eb13cdca852528fa726e9ce56acc116721855a3eb1420313599466295ad7)
(k 0x4b5f2a325d0d42d1337cc53bd011013e5465698ae735c719466790a59865c1cdf2cc52e52a340562214a34151b52cb3176c537ccd7383fab4b328cc56bbf4f3))
(b 144
(k 0x276fd3bd29434ab41d094153347c1064f598ea3595a19a9daad8a6fbcc4ad15778d64590e4b59627b15518a3c7cfd424cd6f872c1cdf5fca34ae02b1)
(b 169
(b 196
(k 0x30f4546da50836f1330ed2d7f145819aec52e6b7a6ec39ae52d455bc75314d74df072f16f599761b4b33d74a1776f517065884e96671c7d04515664e9e262a7281a968dade999cf77)
(b 180
k0
(b 76
(k 0x22b4362d6f57c3bf3e5198b3335cad95a78a0a1473350d625bd051318357d5682a6e58545a19e24ceb66295b2f)
(b 190
(k 0x14b81d14d72866ba74f156c14b599ccc54dc9705ab60e6ad6b8b485)
(k 0x8ad0d3b614cc8fa0745101a1a6737143a2a665696e73ade56ce735e6e137275ce6f92e50d660b56c1855a59b5c5a10b433c50515a58cccb356c8b77)))))
(b 119
(k 0x7342c0fe875989f012ec40d66970b31ae264f54b415034389dc053d52cf35db9c599628292e7997641b7c13d9db9dfa7aa124b9de85a726fa1a6b8df436061cf3727cab1d53940e02a3)
(k 0xf159c843f5ce3f922871d41fce7789f279a0ac5)))))
(b 163
(b 132
(k 0x13d12d35986b14349d284c50d5808c23993a9189d62ab4ab038cad86588fa33a8c46d62569568099a8691f07)
(b 147
(k 0x1252744ecf47529c4f5465da0323334c508f908ab5193a66a5e62cb4df092a1e068fa7a479ca2131b494496db375156112d9b91f3d3168f07)
(b 107
(k 0x1cd2d28e9ea4a96a0232cdf99b8c9e93340dbe2373340d4565a1680c1cc32528aa5a0be9d1cc753c68e95a0672a02a3)
(k 0x515be246b328c2fd3a62b8cdf13a5198a39c1cc38a84559f0709d5d956968faa337e3e9f))))
(b 73
(k 0xb13141cab1a095a779be7998a6bc8d651b4858829e6b328c6d40dce25aa313d6228cf13cd0b6bb0c216bb434ef29cad79894c050b35d4532d62e3)
(b 190
(b 46
(b 132
(k 0x1870b40c2d761cfa96b7a1a8dc1ce3)
(k 0xad1d41d53e96ccce3374798c32153e6e96640cb338d6256c7c2c4c34b4ab4e8359cc1559a666595a5902ecb246c1d3e58a56147077298a568ad2aca3394ea6d))
(k 0x1bac53ccd7216869e681903739bec30f385b8c8f9ae9d9e2ad8dd35cf1314e79ba668686bdbe3707))
(b 55
(b 107
(k 0x46ccee79e8ee90c1c4f60e4394715334f913a51cb448a06df1ca5193a5d91f01)
(b 97
(k 0x15a6d1cc7d07156976518fa71a745993a3686d2cc734dcd52dc1ccb23e8bb38a7706628b42dcb332e0e719aa5191427b1bb798a9b98671cec315ea7ca0323)
(k 0x15a872dcbf2ec569767c9b4593552321a51b748b0972cd0e5f8bf5191e3a9165098ad7)))
(b 107
(k 0x1ce7a35a03070ce1af01399aa873bcbb0b71cc7583b2c4dd1b838e6df07333a0211dca5d9aaa3)
(k 0x3942eceead40ccd1d48348c28e0edd10143946d7202398bb2ccc5738ad659be0e75d8ea9d2cd469f)))))))
(b 115
(b 157
(b 82
(b 184
(k 0x7cc84ef3151325a859ae4ba360b566719b6394cd35d9e2870b89e2444d9a6d9ce4b98a4295a30883be5136b9cb77)
(b 196
(k 0x226bd25cb3315215544ba7285a431945490b8cdb2b6b7ae639cdbb29c6628e735cdb25ce3316ef07)
(b 76
(k 0x1214649d35ccf25cc515789a56adcb4db28ae306ddbd3751d7f99a0a629c67890b36c97a189736eb707)
(k 0x11352cc55543e64277a2695cb485a431938c449ae5e9c65992e0e63f92eb31b46122dca6d91923d1b41c42e3343414e32859e46507789374852d39e265d))))
(b 91
(k 0x17b231648b25c6d35c8a92ec310d85c6413ae57399a5b8b32ddaf07)
(b 184
k0
(b 181
(k 0x12b0b44c485f277a272d35c4851ee33149710d4b51719)
(b 190
(b 64
(k 0xdb39c2ce3e95d1496b555b2970d19e5e8db370e5adc6ca599a72a329ca0689a5671dbc44d194ad5641e1a20ee58d883a3d194ae6ed7)
(k 0xda9d3142768a9e97ab49ae3f98b3b21435d564ea342adae6d9555e98a30d3a7535441e1a2253a13b0735d1a27b1b355379d853a750d4652d354ea4b))
(k 0x85c649733ce74dcdb0ab2cd1e4299e2b69da96d751d3940d2e6698b072f4e3))))))
(b 137
(b 99
(k 0x10714ed7164ab19c3b9569f4ad0321c35de295a070d)
(b 114
(k 0x1d54151d033343f93e97a0633a82439066697418a9faa8c28996e8690e818b366a044b53773a2a5994546537435163070b454fe41db71d)
(k 0x8caec2ad0d8390e95a468507ca2e3208f3fbc5334552183b5c839266a84b51685ab61a8e822e5a8587ccb50d41cfead40b140fec51cc674489e9fcab3550d1e2db8c89eade0eb3)))
(b 125
(k 0xfd22c83a1aa2b2c4ea5c25e167ca42a2ac41028db2e0e3f916859868cc0c28b03859164b9f246cb32748527296a5e0ed709f3d61a9aa0a81a3aa289d48d417c976e7)
(b 161
(b 147
(k 0x40aeca723c93504bd47421d5a729ae47a3a4bcb41031b4ba8a96afe3aa8ea090e56848e1b455053b4cd3e538a4c6e0627aa4c6e3b07)
(k 0x1569f22c9712328d3f1514565c0c29d461b71b05d4bd160e2c4a728c7f22c5060e6a98a9f96a2ad7))
(k 0x10386b2cc528c9708165a2a35ac270b5d212c44f63aa3a36b0a1a275ca4f9ae4cd511968ac6e06e711d2c5093d48b3f5b64aa1a246fd0a0cf4fd72a8e4fada86c1dce39d2309d4fc1ce34762abb)))))
(b 113
(b 147
(k 0x1012b4405867994656cdc673945de027ca26729e72309fa7c91798ce7cc64244632048f9c8912b467b29397ea5e07f79a02cf275cb07)
(k 0x20edb37c36e0e6f8df17d11354f12148b4fc7c1b70778a468cb74c508cc2d163f820e123e8b2bd30dbef3))
(b 125
(b 120
(k 0xa2a968113ba2a670722d1910719d0245a32f327423283bcccb398ce4592ed7)
(b 108
(k 0x11309e61a329192e6f8799af4525e0e494844f8de0734fb8cf348cd64490147c6f09781d954722681cbd1d3f433cde728724eb5e0f6904ab8cde409be8b)
(k 0x3790210a39124c671c1c203074293e7992a4e880b5c99a1680c1cdf39883a02d740cdf4bb0c8b)))
(b 137
(k 0x739c84b4d73936c0eb379cb7cde37c5925d550f325e729f20d031e2ef2e883a455551c5940c8906b88a7c4e626788a3cb49728e0a75408838ba96b9cef1dedb1099bb7e3abd)
(b 141
(k 0x11f5527cb711d928a12f60694a3e77b2ce111d3a9c640c8e9c696942bd48d3e49a4a4bd1d13e47a3a8133c9383ac41bdce0813aa3c971fcb124c6f48a5e5154b2c606c3)
(b 157
(k 0x359fc672b4b722c5ba5d0123c205de5bb6ca72c429647a060211f654bc4d8be48a0e1ba7dce1ce1d0716291e83a0497aae35e5635d1e405de5d4b926c3)
(b 161
(k 0xe70e79684bc0e0e77b2d01384db)
(b 135
k0
(b 165
(k 0x92c1d621aeb7c1c9f43529539aa77a06cb1074088f08f9bc1cc54adae8fa524a9fa58a0617c9732cc51fc31656839628fa9651a0694a048f946a58a2cad8afd4f9dec3)
(k 0x63a4a5a9c91ee71ce8ea7246e060e6b16bb2ce1))))))))))))⟩,
⟨(b 82
(b 144
(b 107
(b 146
(k 0x11556b14cb21c4f5460c5a1a56a5ca53380996ef061ace02f341c418a2cf5494c53226ea4c05554c485598556532b4dd314f58adf)
(k 0x4cd153849d41d0128c9bab298bbc80bcc2369d778f5425374acd640546529772358ad3042904ea22d3927c851854a4689bb3ea54ed2295820a73372368aa8a94a7b2b3ecf54253a5998adf))
(b 132
(k 0x95ba53d08b96a2a809a6989e63953d264b3749ac1fd5a599966997e8741c1cb3d90a629590a999a6a3)
(b 162
(k 0x11d2a69cacd4b51d432869d24462cea224f518b3a9c3311d33da9a8e4ea0a131429d489a1a96ad0518a6fe0ab599147528cc54491a488559d53b2b)
(k 0xad62b54a337ce11a623a90926b330cd32fdde4d9169e880a42b34c49b6f83951e4d9125997e4fbbd8af3))))
(b 109
(b 132
(k 0xab96c04fe908e6d5051d7d434f642ae8fe236932147f1cc5b28c8b2ad960c3452ae02e93142ad4284a4a3b9067c946d3)
(b 167
(b 129
(k 0xd73921cef18a88a969c9de3148b4ed4410a5f3593a439df1b0fe4598a528c2fb0429ad6e4e9de4c94a41b3c4e90652a76a3)
(k 0x1d2ef043d15613bd1b3edd2cb545153142be374e461214cb74a2aa309d515368d88dd7e725cd4b57d331174546dd2df))
(b 162
(k 0x29683042b4d4ba2ab2b993b2b2a24dabe9ea431d06d1d485185a65993a62ab4cd)
(b 157
(k 0x80aaccd48cd53a52d095cbcd6d326cc322c16d9cac55688a7a479065d9164db7c0ad58aada67299a45936c5)
(b 99
(k 0x37e8e832b27893a9d9d4590854a532e53e4cd)
(b 120
(k 0x4ac124b79ba467525ae520ccd02f9b5a68aa5aad)
(k 0x2b4cf1fd074548b2744e8932aca1294993387a2472b2653d2561572b22d2167cdcea14b4c91650b3dca41b7c2aa7f22c676f839ab5154ad1f35906d3)))))))
(b 104
(b 123
(b 149
(k 0x131a2a366b12c5b3bd2928cab26d1f07598a1626d3130bec4da427783fdd4912ccd61cb2951a3703)
(k 0x1cd62478d65da02137314952b7dcb49e8f91ac23dca7caee5a8ea027d881cf52583b9c33bbcf128c4adaa7ca42588f940d0d3ecd5404d6788893e48f2c4f14058a21b31519ded3))
(b 165
(k 0x11d4ac8727a848c2909e64d9aa7d9e2d73bc2a69d169e63edaa779d2919e2b31e2d31cea4a7a86976359e619cab4ddaa91936669dec51ca74b3ec5ab29b9a6789de84a42a3)
(b 158
(k 0xbb4ea96918186a72d48d614f53751b9cef10d5190e4e9f233a8a799dea5922d3)
(b 200
(k 0x10b39cd346cfb1b4672743a61672a8cb322a0f3859cac52cd2128e464e83863a92ac2e78382edce9d04b31a8cef749313cce906b21cc74523c23d8a43c75a67f)
(k 0x72c849683fc558a8383c4cf2d5192f1848928da64ed44b3)))))
(b 129
(b 107
(k 0xc52741260e40d1f3bdbe799f662a349928c0eb2f3591d629f6309e2779461de9cd54554eaa2a77036fb2c27482a58489b49d28d3291bd4559de90a3a495374ad2362a0e7d94701)
(b 110
(k 0x81a9cbf20c8f22c7f3d49f3bcf3404819ea4fa028710155996df06d1d4e242bec1d5564ca024193ec5)
(k 0x1ade681a86a11fc22c755093e52b2cf521a206cb3590d30d46809e67d9be08f3390665a35430d778c047562aaca7)))
(b 149
(b 165
(k 0x4ec28aa9b953952d660a39ea86e52744e9379d9562ce8b2b52d766696ee709d5d966fb12b619164793e2ed564d942d7)
(b 123
(k 0x23b4b1c41d5425297648852d1e82a56a1a76e5598b09ad56e711e51a765db5c2766b2dd424394e52946225450f4e73944e4d63b8be439df212156703)
(k 0x28c0e2d75d873c2d2151a6e4c83591e66c8545214c342d665bd0cdf)))
(b 119
(k 0x87739de869367f0799ca66a2ab328c9d0e5529ae6693b2d739aa859def51469d93e276bb395074e54b739f6799ae669aa394f33344b5052a74b50dca859e6092bb41c4ddcb3d9db9cd53ed6701)
(b 169
(b 99
(k 0x545534d8d68dac298a42b121a6fc0cd71494f5ca7ca06e7)
(b 84
(k 0x243030472dd3609d81a6e66a6272b7d62539765f9df5135c0b18eb9d3a729af430df395625d9ae4d9df012cc8e93e157257395f46cf950cef819aecb)
(k 0xb337c35b2c9b3bce111d395566f966779c24db1409158b2e6626c4063e9993ab16f92524a9ec0cbb4e537404e5275ce709ae99)))
(k 0x2025997630a66df3e4e5314669f2989be929664ee0255b9cd7))))))))
(b 94
(b 132
(b 99
(k 0x730e29d194ab38d3d4349c996afa86389361f5c6e9)
(b 120
(k 0x3eb54bf08f1fcc2388daad03fa85aa959063d46732ca14793666aacb5)
(b 85
(k 0x4eabc7322c9b1968d93a4b4c37ab9c4793ad307338d5e1c71d909e216257984f1968af30d212b602142af2b5a6d5)
(b 169
(k 0x1cd3a35ac45f1dd0d30c1ad5680ba53d3e48f0e9495569e9f281b9ccd)
(k 0x27ae940cf94543c4e5cb9238ab551b0af74b35310cb878fe399ce798d54752d435a632ecb50dd22a6a1b95674ad3b3d4b14c4f334dc72f)))))
(b 147
(b 158
(k 0xa5a3437d3b87a9691a375b54cc5047b958691a7a8ec7c25a9da9ab68789ec3e769192d28c4de76b32dcc5a5d1c1f2af69996969229e9864ed534e9313e4cd4053d5198b33)
(b 165
(k 0x146b104f5cab19b9d26b314bb10f589d31105153b2b39576929628b072c1e9292a4611651aecdf74aac56d1e678277252cb950b4a54614595aec8741d3747d3ac3)
(b 123
(k 0xb6c1d2d3e52b13d749be83a4a7c9cc83a4ab0a62749037c8819b52d1d4a510ee92467a95adc242e941cf94253735a3e9598a92aac35a4243ac23164a88aa20bfa89ad1122e7a8f)
(k 0x2976d4ac4acb28193e489ca66dbc2dd0e359be55976283075191e41d8b470df6993b52e0f1f))))
(b 107
(b 144
(k 0x9eb7c3a882488b24e84195a1e2632972dbcd52429d9caa2996519494c52352d3b50d0946dbf470a2c25be9d8188c248d9e629581b556df355cb33)
(b 123
(k 0x21cdf34c5160e90a1e8d9ab03039d548f6fc7ca31be9690e1baea7784ee0eef4890737d9e8d94733)
(b 165
(k 0xef1de79dbc252e577d6ccd3546fa0ea5c7c3bd9e87a568e9ca669ab33)
(b 158
(k 0x10f78c54579468d9e24596a2670f40ccd4e966df3ccd5077ccd228d9464ecdf3bca33694747d3328d3ad3)
(k 0x1b49d164e547c37c9d8386f9446b6994672d448399e2442becf428e70723dbe41d469b0103afa15564eb3d1b1b5be07777a745b1ac1ad067322da620c6119c570ea9d164e533546b5)))))
(b 97
(b 182
(k 0xd6d33153d334e128c4890a9998a69d0c6998a6abd42258a839becb146669be6593701)
(b 177
(k 0x69afcc522c4ee1e67a6ca306d879be59946999a74330c30ddf010d55797e5197656966f509b7793b4bcef2edaa2bdc2e3)
(k 0xd528c26e1e5b98a51966df20ecb30c4751a6f9de6194621a6b7a8ad65b4c0fec52a2ef37d016993621a77aac9b71986f3)))
(b 157
(k 0x38e2aef2bc9b30d2d2ed0b09d5695e5ab4c55b7c16d8191e95b4d5616a9330cf5234e97782855656b4d8a5d9366f826d5eef147394d695aacbb719b41eac5234b5699be719368b)
(k 0xc537c9b32cb515e07fa5c74df5b94a559460d6e120d6ad330c90936484df5a9a61131b2dd96e9))))))
(b 100
(b 126
(b 144
(k 0xb99eac2ef27c1bf29288c2b78ab9986fa97292cac4869e6d7)
(b 109
(k 0xab1acfb1e67d96e8b274458e63a96e3e8c24394652c37d06ab3ed0a8f8594eac428b6d869e6d7)
(k 0x28c2adce519de116b71ccab275a7513a4748ce569ae7d946cb30c8398695925699e6919be2dcd774a1a9b9df010ab96a46799de839bef5)))
(b 86
(k 0x5cb8cd3545de459bef328d1f09d809ea2750d719969f32e4791a51895a8cad4ccdf80835b0cad7ab9c1c56a56865e5e967a82728ed2e1a92a638b1614c7163849f9ed4dc6fb)
(b 90
(b 196
(k 0xd747b2d3713aa5a3e41d2352dae9bc0430d232ca6ea5a3e6ba0ef50bbb082cd1d6259daee3)
(k 0x6b962ab23cfb1c4d50a9c1ce2262fb35dc674a1e9ba3e9d52c23e568395a87a3e469ea23e6bc069691847b5cb137d09415735ad6748d1571a6ee5))
(k 0x2026ab5c32d0a5c8b567cab6b9d4389aa47cecb31aea897259b947d82c50a6122d965ca16184b99d9663a50734cfb2d53ab728ce3))))
(b 88
(b 110
(b 162
(k 0xe9a196a95ebd7733c2e69d4ad2da8a027482e5d29d554b534e868514342ab439ca1679965c9234b)
(b 72
(k 0x73a74e2e9214914ad4b3c4cf314f304eb7d627995e67ad49ba5212ba8a0c9f245ce50d3b4ad4b81838b149121cef33a3e26ea4ced1f52ca24ed434acef4dde6d3)
(k 0x4178a1449314710d31c4b54e88a2a8df4899f472b491a56a1a76679e2058a75bed34b52341ce92b479a06a1a17063c4cfa596423a85209e2a595a678852b4f13a5231f)))
(b 98
(b 132
(k 0x2db54cb26c124a34eac48f0a3479a68dae409e9d1ada64794674aac4ea1a359f232cb92ac81a8dd27983fa1daab50a374956789a695a866a847c1cc2ad)
(b 162
(k 0xbfa56a1a14a595e5197262a24a58928da56297034ad56cf354a88e92d6a6a1a569d)
(b 72
(k 0x34c2ada64e9aa87946af23c52d3b4ad43699ca659d2bf03b34d074e956a590ab1077c3d3a798d64d99e57996b5)
(k 0x3cda6af28c8f2d421556b104921562459e2a5869bbc9d4b4e979946092b148ce73c42aea28aa06799625aa1428dce79d2ede59))))
(b 126
(k 0x4fa9c8528cb538c1c65947cfb2d4d7289229ba741cce7189228f8e7434b22482a8d22cd2c958431b215f630849556e7184cd435aead)
(b 90
(k 0xa495ee726cb91f65c8ce55b8ca72c43d46a5c8929b8e28f9aed3050e1ee75d9ae0db0f4dd628fa12a316218a3e7d8b2728bb9cc3915cd3124ab3c5aead)
(k 0xce7996a6d38c385c64797e51a86fb47c1472338d3e5ab1439c61a38731245527d1b39ca350c617da3ead)))))
(b 110
(b 162
(k 0x9d74d0d2b4cc47d6d4ad6a8084e5bf072d42e51e45ac2e9a1a14f5099b2e7a479a670901958b934d07274c550686ad)
(b 120
(k 0xb69b30892b15a9147123cad27c0d5164291e5693e6d)
(b 141
(k 0x8b13a4cc9d7495ee72d49b1c247a7c4cdea838a1c0d1f43d0a91865c0cf53bc99c04af6989d10a95916a3a06cf0ef50892429b56ab1)
(k 0x266d32d5030cb4848f2b5ce4f96287021606b16989d0b140c823595acb23d0173c1c5a93e0fe65ad43f996a896ad323d62ef))))
(b 98
(b 109
(k 0x515f6ab37d1540c5732ca335426eef679be3bc8543d2d16cfb10aa34e9aab123c28d3a0d6d328d56438879ac7f6a91ed7)
(k 0x5595a51c1cb923c5c962d3354274e957972479466ba6c2e5ce3bca343d621f6b947a1a1f6e934cd7484f33bca3559ab0109f35cd5869622c4ad3ecef095a6e6b73ba4df28d562e49f35d1ecb))
(b 90
(k 0x163073a441186368fe4d9eb370b1809467a8830f3ec28dae4d956459c408f6f9b4a3588a36b972514712bca323df6e3)
(b 86
(k 0xa65190a5fa7cb939c6329cb5095b8c49579b41c70d314cb4f851aacc573847b2ce32bca3314da6a865d4c809ea5aaa333215050cb3690a62d0c55a56a29aa2e49fa9b8df6ad)
(k 0x28c39c594f8c2731249b06d208627d93651892ab15a15a691dc8b5a986256b1719367a80b34758b8d5b4ccfb35d1f3a4a29d))))))))),
(b 104
(b 90
(b 156
(b 204
(k 0x374c72e4cd086b7632969e66cb6c41d9a63a1a51b5caaa328fa6e8488cc1d3d2ee3ac1)
(k 0x282c139d15040b060f4746483a7b3717624ec124e0e969467edac64ebe83ae6b39731b10d4098e7e99a6e9864997609a91d828120cfd24e0f33))
(b 204
(b 186
(k 0x21a94c0444c0d252dc4b8db304892e4972de32d6be5671962d2f960a5a859b61e85d2954536d2e90a0307)
(k 0x96a6ea297284840a547ca06c131cbb30ddc3985d2adaf22d826383063a618964991625a1a241f2a36c840c1ccb639725d82fc0d3d0a33be5af930cbb424296a677a8280a3a40c1d82e5))
(b 180
(k 0x13d2ed37153475f27ecb4c58b9d7d670e7b89265da8b43939fb07)
(b 192
(k 0x182bb3bd3d49c112dd2eeea1f3273951d609fb19182bb902c58c231c874848f59c3e582ef255cb2d18230852dcc81102c159d53939fb07)
(k 0x18224a244f519129ae0bac12ecc783b94485f24746d35c935ae0e40c9c2e8c20e6c739c6196a4e9b972077cb5016098ea2a425ca6ee549caa11e60b94c32ce30851b048f72927074ddaf53)))))
(b 82
(b 99
(b 66
(k 0x107adbc52754d1b01d8cb5e5ccb7939cb4b23543)
(k 0x20ea188cbd52741e669b81cdf280b94591351f4de962970d1af37505394a5e28d92420857e5ae556e669b8b75dc3e65a83a8693b969613d7accc8cd2d474dc2ea0e9b8835b78a366d))
(b 117
(b 66
(k 0xad94a44bbc8d107466b6a19378d81e9fe660e5248529b30e9695116bb)
(b 72
(k 0x72cf430c89aaa86a5bbd1b020ccd4b4490152dcb072ec113558c814d7cf5424a11060ef1)
(b 48
(k 0xa1c1d414647ca0e6da32339174b2bea18ba4aab62d48f1cc7ca2d435a696e5039cb67a56dde0e644c34efa589b29c8f2260ef1)
(k 0xf10957a91293a0e6b82ace6890e699b94e7a588ccf4ef42c2561b4b077e36b665c894de97072ede249))))
(k 0x495dc34614b4f90a9c1dce809e28c916908c2d704499e4261847bbd253e4955a86d9843d46cc7078a3c7324d6a6d0ef295455a91e7f838f11b4e746c8b40576cb)))
(b 86
(b 169
(k 0x398d6b53340c56a3f83146cb754d2e4041ce1a8d96eb524cda0e6b52dc93334c2cb0f125d6a7394a998b506950d6b4b46d332947a20241474114e65b86eb521cda0ba5a8e697294a71ecc2c1)
(b 204
(k 0x1f2ef5a98e6691ecb30d1910d249868d91eb90612e8e63d8d2469193e4e51b4c32950e0d2248dab509796974a514a7c92e61235dec1)
(k 0x10d10b3c5335c8953c40c2f999bbd0b60c64cb035ccd964392a7893d46d534cca53d5832d)))
(b 98
(b 169
(k 0x1ccda9708f3692e859b63fa3610d99a36b578b2c23d8ea307f1ccda348c22090e56c6d2def146c612e94ac1)
(k 0x3c65ac108f35c851b2e436e1a1cacb96a323c412a66368c28d9e32d50c266f186c6582ef02ebe6a68c899be4f1a0a6e4ddfa8d926a3))
(k 0x1540bb0720c8b21e4e538539ede2639b49311678996a99d41748b609ae6590649852ca554e0eadc9d2e3749720ebb3654661)))))
(b 119
(b 90
(b 204
(b 54
(b 167
(k 0x60d156940437e8a92a5cb91be7f236c7)
(k 0x78d2481aa99b0b5c53915d78a664094a4bc1c3c5465cbf48fae244a6e52a521a31f4dc8962ca52053b57e7247c99b1797224ab294cbc9d43aa88fa7a949745598e308fe26a054113dcbbf5cb01))
(b 64
(b 117
(k 0x42cef145449723fc0c0ff0d6ba8eaabc41ac4a78a3e9d8b293a062df3d4a4ef5247f1f4b91849b7281f92f974f56f50d1301)
(k 0x10d37d091263fa5c591ac405ca498fe44a4eab2ec37d263f8c2810df78a8a5ca127e8893cc4de2644cf4f149d2935c54e7a949e693b96028f))
(k 0x26ce6ef9714a14ac71fd1e43996519261036fa4d560779fd36d1080965ca30a9451606939e293608a544c4d0a51f4ec55602a28272709ebbd454ba66294ab28e0265b950235)))
(b 194
(b 156
(k 0xa312c69434b9304931d49f2ac11ed1b5afebba36afa2623cab1ac9f4550d426a6b9974fd)
(k 0x42d0118409752309af43134b4a5a1746d394b12960277a125ca7f131157ea0e85883bd5ae80cec7a9e69ec6c41d827797744ce550e027e9eb33))
(b 214
(k 0x10121a81a0f3310799ade86c4cf1113968102b380cb5ca9392d78a0753145a19e210772cb53949c86a0ef140ea620ef18d9744ce1a89943838a0c4e6a44d0140ce568a3649)
(b 224
(k 0x13d20255ceca3bc472a0e4ba1241d0d2ade3535bc8aa0696a0f1b083d0d3b59a6a819a240e361138b39666464f5434fd42de249)
(k 0x11310149d8247d19a2a133b51c41d8255d0c405829292542cf13f4f596a120c135b5cb320d092060f5310781a5a7aa131b)))))
(b 82
(b 204
(b 54
(k 0x59c9602890975896660825d6327224ab254b32cc0d1313743946d7073a8dfa6092e7799611e53acc3bd82a9a5c2c91e268d63ea8cd726e02e5)
(b 64
(k 0x10325d4720ca32cc5916a3093653853c04e71fc1951566e5080a3d3d72926268c29b946d7)
(k 0x58984b3034244d24ea1b5d1f51d1312e4a5451ac671fd6630839cef80a8a81a5c93609960c3530db015a546e5)))
(b 194
(k 0x24a76c10926d54ca344c30492518c33346c2769783a7a3fa2630946d7)
(b 214
(k 0x1461e8bac10e520a0e7aa12a3a4e6b8ba6d10154d2d44dca93acd1b20e8984cd13b0c050372a3649)
(k 0x107072d0d826d1471b54c89a4eadb5c23f3b09854e03074b54572a36b310140cda20f038daa615380ced1b5993349c20e7d44c0ca320e55aa699b949373))))
(b 204
(k 0x11ecb2e43956a3684a28a060d6e530b04838b26592e26c5925c8f2957216ab93044a956592ce0625255acc9732c2e9564d91e53b05ca49)
(k 0x42d032e49739507294ab0b94bb0e478da3c450e0e819b55346c80a063960e7adcd825d))))
(b 109
(b 194
(b 82
(k 0xc132d130da518c2830fe8e9969d87a78906519d445b346088095696518c199b944ee7a79a261ba831fcc104978a8d1532e0e1069712551304731fe02d7)
(k 0x101899016b8c128de2750a327c20e97a19e2a99d6724041b5e2808c2c136e3a6689208356c421ebc5131ba613443bde2495c892bc461434839a21b627016ba84e5))
(b 204
(b 82
(b 132
(k 0x789f2a32ac970a412e47c1d019389a591840c2218394644cf9184bab70a37ca06146c183a02e5)
(b 146
(k 0x1466dcb480a8a79a0694acc23d198684bcb5f22a84d984732cc771550123e0ec1)
(b 62
(k 0xc2a311960a026f9b60ba972ccfe929631d1be51996998c20f4731544ec428c9847f60aa280c0ccd)
(k 0xb320ca3184b7304cd09728e0e66967471b665a3a60a324192e5b88db2c20f9744b051f406063d))))
(b 86
(b 54
(k 0x3bd2e65965013f44b196cd055b068a0e6c14b8fe45a03030ce308872347b2c8bab91721df07156f923d01609fa6d996e5)
(k 0x22c823f96e46cb740ce54b8f409783b958261036e0e3d4b88393c1f92e7319d1b598730941ce4e4d984b92344b8ce6d27c3d6096e21))
(k 0x4760f27234f11446d)))
(b 214
(b 82
(k 0x2cd07a987399b946d1352727a86a126bbc496aa659a8678c4c2cea68d87a9081af0172a4ec987f59a375396a323d50d46509789744b58ba9a669389ec05214cd038986bc1ccd78a3649)
(k 0x22c351742e904212942075393a868cb16bb901139838a380a8b5321a24cccb9728f92a66bc05034a483ccd212e626a1))
(b 224
(b 54
(k 0xc2a132c0b2974ce0f033343063266bc4b90c183865c1d9a13346d2f07819728909390244c1d8230602306665ca1ae5)
(k 0x4f5e272a869da360832ad4d1b1856f11b8e872b050d2dd2f2783a844ee0e5992d2cd434ec3d72828d070778a0460a3612f1b434b950cb71e860c1c9f20cda89))
(b 82
(k 0x515673b1136bab6404fd2cea679cb4f146c3271b939ca898c146cb3101899cad7a9a423943d1b4d79d9e307)
(k 0x28ab92cc6d04f60e9772854d2f0781972c13c481c6c46d968c90341cf14058289075608fe518cb28d13144da1fdaeb7))))))
(b 99
(b 169
(b 82
(b 54
(k 0x7d30b04c72ec898c23a9e33908daa65950e4e89860d2e663ac0d37078d2cfa9b9423f94b4dc7d539b6d7137a1ac2b7a26af93d2ccd739ea6688aeb04bb54c4f50cf9484db34696e5)
(b 64
(k 0x753c4a39e23589a3aa45130add4e4ea1abe3aae7030cbc9cf1a9816626adc9e968da6e9db5c17655739a230f3b1555335d37184368c34b60966e5)
(b 44
(k 0x1539cb9454d22f1135270d799a4f131019d9e289a6737060984b244d273c4930bb5b984c748878964b74ddae01963a3d0d127368aa30b05cb4b)
(k 0x51c5560c6144ca1b944ecf151d229381de6193a26c150c83819273c5ae0977cb04bb36d0131d37485cb4b))))
(b 90
(b 64
(k 0x25dbaab2dcd123c25e8ebb39423976479e26e81f536611d4472ec8f4b83ea5c251d5131850109ed2d2e73a02e53c4d6c1)
(k 0x99894f12668682ca96a6559e25ba875f46c304c22a89a47a265b9e214a8f2ac49d2e39a02c12dcf11a830606d121c571acf13f4e524d2c49a36c58ea9daaa52a266b901305cb37))
(k 0x1740eb03396be7e9060da7520c50d5360b95373c4baa12954b)))
(b 82
(k 0x307273b3c53337c1cb337c9ba6f9e35f434729e3370bb7e9066b9ca81872b052d55503485f34b)
(k 0x72be4bac14dcfd434d71567c9be3f4f96c9761b29f23cdd2ee1a3e4491d5373c412f4b7ca8677a16435e2b7a6e7a974d160a44174ea30835e765d44d5f3c4485f27e9e34b4894ab7)))
(b 90
(b 64
(k 0x12e73b74419ae4b9becd38428b1944d36d10623f8809ca6b1ce789fc8910b098ea449ca974db042973d9394735ce7406768d8e789912cb)
(b 204
(k 0x1fcbb2c439566fd37c24a76939e272860997b34ecf135c6a81202939be60a76448d272a943c5be528f11cd820926fa6d2ed1)
(k 0xf160b45433f4892953310608372a263549d0236a6a99899c4c753954a0e56bd4d3312ef168a375f2861289a999fa529ca688b0d1521406768d809536d135de337)))
(b 108
(k 0x474e5609966697409e21a599a8911f669066ba4e4ec5d33483b988344c51686e546ebe44c890854720cd702ad4c497384bafd8266b969681)
(b 117
(b 98
(k 0x4d5cb434ecf124ea99e2ada777346cd74cc9ea2693a669a87a8dd7c474ea789af37)
(k 0x2e9d450cba0494db96964fa24339123a8a719c6d1d49326c6a404539ca3a912973c4ba136e516467334d73c49281))
(k 0x3454e81284c70559b4cd20c5b409be8da169722412e818e9ae4f836c74d75099acb))))))))⟩⟩,
⟨⟨(b 170
(b 114
(b 169
(b 99
(k 0xeadd24c8f0817891e4fd4cfd0e51d586a70a954d0230d26789ca8cb04205064c8e6369523a9335954b304fab5)
(b 143
(k 0x46d0247bb53348515)
(b 66
(k 0x10d14ea88da3f9b6f725d4b194ed0b599a9651583254edb1a046188326c9328278e5d9a8ac6c10f41475364b96a12a9b2a526c1)
(k 0x13e753954b3c4358ca52c4f268822e94b72891789333adac28aed4cd866e9e26d96a484db1cc90bdd9a0755fc746b2d4478fab58ea93608d51b))))
(b 204
(k 0x122f113b769f29f8c13b5ca1fd0d245e24dced46c54b04f930a1c305e276ad6aaa7e409ca1cc6520415cb5b1bb446682c130a54869ba819fa9ea6a60840d4d1b4ed21769f2a3)
(b 183
(k 0x1ef33394b314176b171b051d051b494b31fdb206b47d047f668831532d6e28da8af74742e5228d88151d05baf1)
(b 99
(k 0x86bdcf93f4ed1da3c4ed5a8ba7c9fb1b24a8ad4c45666282dd454f94cc456a6d925292ad5ef67047eae8a9e2f7a9a6e9ca768c8ed2e45d465694de373d)
(k 0xc13dcf103ad8c613c5357bd4d37030e06828c8aea2a7e9bc6c455ee609e292a1a94830d05194fcb5385298d945282789413dced30c6d835553f5ae7a95)))))
(b 94
(b 156
(k 0x92d2c1970d28d150db56c849f5acdc908929cc9123e6e59a221b6ad4761a0b554cdd5f31e3707020acc615a9b28891632cdb3655a13d40a8cd137522f7)
(b 196
(b 159
(k 0x494ed30b2c8b0ed25d57a59cea328a4ba36999b29106bb69b247a2a1cabb73acc22aa3c9a7a83acec1966aba664953537488b6696a9)
(k 0x76a6ec30db2a68a8d92e51a7273a2b1908f8ea3e9b98f2a59339e3699a2b07))
(b 204
(b 146
(k 0x1b61db195991663d146132ca3030aed465a99a6d8cd484ed2d5664852528d353e552f7)
(k 0x147193b425d221228754bdc3dd66399da65827acc81344391ce8a2cdce11b8389a6cbf50d54d8c4354624a8d9a2a925ced1ba76a8dee1257bb2d1b39d370fda2aa6c661))
(k 0x51883cdcb5b19dac58e4e5083bf66e769caa909ab45674f533308f72ec3ddb28ad64ed26f3d59cafa6e30c1ec71b))))
(b 104
(b 82
(b 204
(k 0x7a36b2c435e2a9a6a72a32c14848b1257ba3678a42a30839cd8266a427ea4a6c9863dce53c576a9)
(k 0xa324a8a9462eca32d43063a92c1ec690bc436e420e5b3244615d81b5766cbdd46152788e4b50f4751860f332660a98393428e0ef122c3d2081eb04cb4a8bb1b))
(b 90
(k 0x5bc83adea5d8d4f29661933a794b115494255d90e26bdc7b91e6392e60c1ec690d4c439b260a0e7c976096c1308ba63c6c20ec1364c7a0926f1)
(k 0x26c6cf12961c860c1de25d904e529620ac6789b43951b484d618239438f75d9a451860a348328c9315e0e6c82374146bdd7661)))
(b 204
(b 102
(k 0x6e9b266bdd1d07eb451e5599a60a322425cbf490a0ef13956a28cc16187ecf53b4e5351359d9cb194c4a98f66196a3e4dd2d54725485ee35)
(b 90
(k 0xcb09a30972588b9304f147bdc76a6690886c85e21f31b37521494db06a78aedee1baf705cc6eeec5bb632a30b91346a2e876974392e6760ed8cb0537174c2495e2c3)
(b 82
(b 99
(k 0x60abb072a61c825e0e6ebdd1930a0d0d125484f97ba326cb94495ca39aae9987226888b0c21434cb46c5d30a42ed)
(k 0x59b0453982478336428f4ed66f731c610c13b5111aa4a8698e65b0c4b897185824589759a42b5))
(k 0xb94a8e6b523c3d1b4db2cc3dd7730a762e9664a9e2a3))))
(b 194
(b 102
(k 0x6a563163a2ced212c6519ee53d635a987330dd2ed072091ecfa3a4951547441c85074356a61bc51b)
(k 0xa378984db1b4478cb3056a61a362663a8c23951a042e4c1175ee182f74ccf1618236bb73bdd6948454deabb8c23aa1b330bb7ba1a609b294a6a90bc54691))
(k 0x167210814792261886aeccd2d5ee8ebc4e54ed19047c1e8a28a812a5577b88ea04485522e92298bdcc37887b902a79da5ae4e375f))))))
(b 180
(b 114
(b 169
(b 143
(k 0x17ea717e2ba5c8f093768e64b91ecd1027791eb5)
(k 0x1194f45953cad2fca73e44d97e1417bc7d0649b3481861bb49729cb530481d0537b18eda79e225ddf970951372e8fa6eb3953a784a549659d83b5025ad8d4f16a83309fa908b520de2a3))
(b 163
(k 0x669da5aa55970f9495196ca8d293841fdb27cbbc1337f96a6e4f9da27e32df20637d2d4963ec5a6e869f34b)
(b 167
(k 0x1333d37cb29be8fc641da61bfb2e208ed564ef44a3e12a2f9848fbc4789723992e4fa25bf41182089a0bb4f9b49be779412a67696a449de6162d3ba286f8e7412d5734b)
(k 0x132cb4ddbeb4a5a45a42e116ab09c2478b2408faa322a6ea32035d067a8c91ea3335212253f86a4af752c59d3db1afe9093d44aee969de26aaca8d218c818489cbc6696f9))))
(b 94
(b 66
(b 169
(k 0x12e51e5d991db1fa596e6da2b633c4895fc245fa78a7a569ae668fd25cd7336c737)
(k 0x23f4b0c3a5c0d3d3e4ef1764891686a7a88cdc52dbe2d4df28ccd296ed7e94b7cc6428db2768ed66a4a6890d4d5254f4cd3b51d5d86ce6df2f7))
(b 90
(b 156
(k 0x86bdd075fc7ba0f37)
(k 0x83b1cf737c2ecfe889f26898e819be778b71f4d131c5184a5b8725d2360f3b14b54a6e9992e81883b5f1f3e50330c7ba0f3759e7647cfd59d37345030b76598e279530737ec64d))
(k 0xfd83ced0d3c4196c609bb2c734b0b56592e89369e21070e6771f3c40ee2da5a257f59841cd62067bcecf18f9042edfa869b266cdcf95fd5281)))
(b 104
(b 82
(b 169
(k 0x3991a910645d3c4950fd2248e909e26d0911c9123fa9e78a4e6d9ae3d24eb19e2a7aa4739226f9b61df5d435352ed824dc9553d4661)
(b 159
(k 0x28e7b0d48451a22dd146a5a42f913773a4e435e25b90d3e53d454c2bb)
(k 0xa320cdc4aa9644a7a90be4c30a5db5826598b4b51f52dbe549df031de6fa324a8ef28d2116adf9b830d8ca9334f922696fd)))
(b 90
(b 163
(k 0x24283b34a322ca2a32b8b7c7baecc3)
(k 0x1411536f9ba494dd31e83032ed111de8cbe51d4dc434d99e996589863fa4a6e9268c886974f947493494f15d99af7087519366590632cc18e9761852750d5353cba162df2ed2707))
(k 0x2343e4f646a06b716420e6dc9a249510d7b9e277a0612646906b5334bb839fa0c196c0cf93dc2d552608f63f9066d97f0744883b04a30f9a197677a5cfd16a60a256e61)))
(b 194
(b 169
(k 0x3843dd0661104932dc4ba96339ae4799ac5a9e788d72ea049508f778ef30d19384cd2f9627b8c71ecc3574a39ea2291)
(k 0x9126a35ca911e5d9e26192666a461a92a2af73bc456d25c8be6396e08f419764faa56a6f916fd))
(b 64
(b 90
(b 159
(k 0x2dabb4f51914357d1e5cbe525434cd0cbdde7a2a6978face32f0d3e5734b)
(k 0x5cc0d4f3f4c383eb04cd57cc781a9e5db0c6393b31d4f49489484e7384f1478c232e9d877a5e9e8fa4278e1c6157d4707))
(b 82
(k 0x3e44498625d466f9cf0323cef3c47cbdc07b3b49e8641aa678c1cd716ea79e35f1346111941d5b939073bd0d464c27e9f226881b04d741c83986479de7ca5d134b)
(k 0x20e619ee28897182619ee61a59ae47b3689)))
(b 159
(k 0x465253e53b23cb72b64f55b49d7f86a429da4a0c2972a5218fa04146bb869da7ea0e172a37ca4a66826adcb959d1e9120e9ea4a8c9f268893aa4e7344972e51e89)
(b 169
(k 0x8932c269129da5cb324e9d8c2a9484488b4c650249d52738196c7975fd6730a42a311254afeb396e929ce908c5a257f47d228f)
(k 0x16ef90915b9853b49d1f0612e45981a22349fa5b876c64f9434ef4857f47d02b5))))))))
(b 182
(b 169
(b 204
(b 183
(k 0x10d54cb14c5193f4244a92059a86bdd37)
(b 201
(k 0x153504e1324bd23cc10895e9264891d4c9625b88ca24b75a8bf11dc7c64cb0971a97ab14f502ed)
(b 102
(k 0x938b55048f07d6db96a69dbdc3085a91e44b34db7b9befd464e1)
(k 0x1fa659daf7304166810bb6596a617b97a93947690b547541091309cab4a4f537b9c233247afd3d5ecb14c486c64b0a7aa0da5da97))))
(b 208
(k 0x152f7484449022c6f7204c130ab4b3112242892cd4f061a096745c9a2a2a844d15694556b384a353c25cb176c86f61cd2d2a48109545b1af527)
(k 0x9e982b096f152c6b4cb53729f2149c27a2ebdcbd93345c384768aed3f4a9585215e88cd157f545114f66f3b)))
(b 159
(b 173
(b 204
(k 0x1650b52e91e649329537432c91478cb1fc3fd14ed669ba515558ca1c204b5b2a4a5e519769baa305d324912a64e1fb3d335e232d3d2cdca0b592b2c05d13d84fdc8a8cc2bb)
(k 0x2ec58d7678878aed02939caad163a2a42a1aa33713f55d45a992a54e420bb934e5a9cf546bd))
(b 175
(k 0x76ad56d0dda9a2b3d4742467a2eb0e4ed6d4f4e54c96356aec54e3aa2a4260858ac38d5b42776dbdc65db4b)
(k 0x6cd2d2d2d4146d9a597ab1976ed4d40ad539473d6c8519873d4656a5889928cdb2cc5d2b57715)))
(b 167
(b 204
(k 0x28dda60c64515da6e8a9a056349cf196972b519a60a52639560c293b34a386b0c305c26696a10e81305da6e860a1c44b7cdda99e2bd)
(k 0x37d334550ca35052d3c5530df4b59a8cab46092a28a814b4226f6b1d4dbebd))
(b 163
(k 0x464bd5442c6a19e2bd86cb5394849ea32bdaa29c837e325aaa33b2e42a56a5e902f154c5da3217a732a5699ed8e2b3705aa05da9b8a8cdcbfaeaabcb4db8696f4b)
(k 0x61d149b856cb4a096a6490296d2ca28b4c7521a5a2a96aa227a932b4c30c2c96969e946b5b1cdde30d3b519)))))
(b 114
k0
(b 186
(b 104
(k 0x41d6a8ea5aa0a24f554c0c18392681dcd4f789073c59f0c1449049520e86d2f1641ea6910ada970d62d0365d1d5054f125436e6cb9ea99a9f0778a04b7)
(b 204
(k 0x30c57582779022a6f792a7b070a962c82648c341c368c2b5448f72d5030d)
(k 0x40e5a051bc52244d4d3b839f2a1a325b9533c42261a90bdd414641ae9728d026654354ca348a42598ab304f7324891850d11251a05e307b9abe5d)))
(b 94
(k 0x4dd527ca3a32a06e5316c18622d48b28cda7692a811e22fa0ec59169d9da91)
(k 0x28d0d40c8b0f4d70a3869a28ea44e508f838549461ac1d02869151ba3a9866598307435224acdc891821770d40c8cbf55317663983074896a3a853d224d107659522328b519b4950f502ad))))))),
(b 176
(b 114
(b 91
(b 102
(k 0x30dda550a49909f6d9ce7684139d9a729be1eeed40ccd619b4b9)
(b 109
(k 0x3dc74e52e41737f509d4ed33437cdb819ee76a0499)
(k 0xaea7c91204ed1d416442a10ab334399a9ee5f8cd409fc991322a8a2479825c9da1a89a134c10d451174ed2e5220ed47a64db334c11ccda19adb1346d3b5029b)))
(b 111
(b 92
(k 0x3dd291cc328ea249e23dc74a59e2092dd1fe3639974124f6b5)
(k 0xe66f2d4ab0252596a1aa3c22c9622c69378f6779941fcaa2c9be3788299a362d49b2ea8426dee47956073d051f0126c96399193749b3783dd9a9b1fcdd2acba91))
(b 101
(k 0xdb29abb34ab094a42cd39b0c205524d8a63a92a102cd2546720c7527ce6db040bdd9a81a3ab11da4a8f73747f40942bf07b66a925598627d361348f54992e7)
(b 81
(k 0x25357174f166a6c6fa32809da909ba69ac464b6c8f364728ea4c91e368d2a9902bf054cb5216f9b24597e699b6ef)
(b 76
(k 0x11eb12ac8108373986047b7c73411bc8158c042adf25fb742c54241916b5)
(k 0xa1335192adce833647bac411e6525c8b1b5522eb0cbf109305ce8c98626e47b9d21065a98ed2ea824abdd9a9b04fa6dde06f54b94ed61a066d88f23a559ba8ca44a125411e9b489da8158b7cb5))))))
(b 94
(b 146
(b 159
(k 0x1b676e71cc932fcb5076a6d9a53922d70ed669163994e0d23695d865796a4984d0199fdce49a3da2a90bb4049b1fc8b1cc7b2c4af2fdce23ca92524851d505291ccae9b2fc9089a949fd9a4996ab3)
(b 102
(k 0x11f2d3bda307464cd0ae122e71b5291951e49832acc8092e6d409dac3)
(k 0x119058c1e6e912d48b073c1d1eaf11e809368c96ad74a50d1ce8c81cea68f035479de81618fe5f873ba4cd46424d1ec34d9293bd6ab3)))
(b 90
(k 0xe75d9ba5796269bc4ef334c3119739de61b7c46a02619025b8ef4d9bac70619cd3715cef1a8b22e96e1daaf2a4d330c9a93)
(b 98
(k 0xd72cc25da27b9de7f2349b)
(b 170
(k 0x1193dc410da3f882d30848125c39e36788fe76836b0d26a90ed4996a5f8fe6c99a639ceb3)
(k 0x5853d2c51920c809528d9a6cd0935a9525385fbdcef3fb5c909ee7399a6f9da549012a4830e7638fe6696a8c9de5f926d737e6e81)))))
(b 109
(b 82
(b 54
(k 0x1e2399dec136ca70a1399deb32c441d196f98e97)
(b 64
(k 0x498ea41942c111d609b41a5161fc934bb5c29c86098d63f9ca6fa32788e53b526b3)
(b 44
(k 0x25c31d82459be58956304db3f94e55097618d63a8fe6394e6f962779b455db6419da3f91e6f9de186fb1fced72aa4398d672906639de3f8ed19c7b1ac5f498b2b3)
(k 0x5560d2cdb0e54dd26a929c105262d8e62cacc75))))
(b 98
(b 111
(k 0xd418280a0cef1cc6a690e64797439839d2cef1093e2ea520d501125418ba948e74b349543d8fe46a522968d174e649)
(k 0x3fb7d110d730526f72cc3a9d2639a6ef0a7548e66f966092e531c7560b442a63a3999a3a9ae6f94e3f9dedb))
(k 0x1d40ab8c9248d5c8fe5b849598dac908dae4351fcfb9b8d172aae84a9613749884da2c81727f7d94e3501abed7266cdc60868bdcab3048c9de8f1ab94d2a9)))
(b 119
(b 102
(b 44
(k 0x478d2fb021478ee3992e3d9160e7a9a3c432acb90e4a73b4d2e504d4d2e50e4d60dac149972911577691e6f9223587bbb45f41c8f49841b048b25cef364a70ae738da7694e49a3dca81)
(k 0x6b36b94b91729129c7913d368f24789a9306d7292281))
(b 90
(k 0x729acdf18255a4c60ae42326b55847ac5be4f80d502b16388f2c573010cd499723c4811ecab4246f096b90ab19a0e931a8609be7531c811e206a429307323cd2b92e8479d4c73346f12937ae4929b)
(k 0x2027903549831d66970e5525ce58a9c95808ed29d211da6f92647b04db0849ca539744d6b9be8ca5d3681)))
(b 129
(b 90
(b 64
(k 0x6b55c648324c5592641b74b7073b25567f)
(b 54
(k 0x172a139d191cc192757891a6f972ab2026e8fe59cdf1beb395e3ab1)
(k 0x9e89a5892a46ae4ab0e48c942469627ba4cc70df12e822a6b1285723a98e14c8331ce737e3a142a914475083559544d2c52621)))
(k 0x6f47ae66e23c8d1b4cd16509498caa91d495174490b94688eae49258926368db2bcb1124f71fc973cb2412651bf82a496b90f75491a3a8e69337c42206df12c1fcd246ae4920cd95632b924cbaa1))
(b 149
(b 98
(b 111
(k 0xd4571ecf707f07a324684655246b44ef24c6a8f067468aa23936358ee3c92423d66488f28d8925d)
(k 0xc111e60916909ee9b08f4d9ae9092e931d4f936c8d1a2738ce3da52819ee909b2559fca70464fe53a3da2778d66d81ab44c149aa4c7))
(b 90
(b 111
(k 0x1a28f3bc8312a3f8491a5369e97493)
(k 0x4a466a32ab2ec136e58c966d13bcc736c359f223a7c9748f3f866a6cbb1764d9a255a3dca63b9c26d82909ce55860a6c812a4ab1a96e26d195152131caf334db374ba93))
(b 82
(k 0xab7ba426d94ed703fbc4ba4794ec11e426cba1a89253a5c0f75da4cab344cd3f9bab308f7294e3599a19b3707bb44cd3051ee51a9b6a9)
(k 0x23a539265c847c742a66968ae5f6a907b1086a0dee70217b8a9c948346521444ef34b44b947b945d))))
(b 159
(b 89
(b 111
(k 0x9107dca46f5485d26d222528c8de3c8fe5750b34c93b4398de2e9628c90649b7439e4a6ea761cf2546552d1)
(b 91
(k 0x183252ecaf3b4dd)
(b 146
(k 0x1522b902bb4651d284a72acbf059ca4bf4d94e55845b9d5257b3401a4ff2554922351744973850cfe325fb44b1)
(k 0x2a5ae8e8f23acdc20dba6097623aa9689629132414968aa59a579626c97e6ba026ea9ced))))
(b 111
(k 0x6f2bc7f3942cc8d669b276a8441aa4c90ab2c522dd)
(k 0xa09629126cc92a44da7a64a32589fc166578fe91669a264952e5284326a68e99a30497124732cc792a5027287f2a54258a9c5495e4d8fe7697635c916e94293)))
(k 0x305ca48bbc103376b93e54992508406a65d063c04ab59936812a46f24dcae73341dea9968495528cb9dae6f95e6499a07f77b04df26a8c936e748b44ed))))))))
(b 180
(b 156
(b 170
(k 0x1eebd2b4c30f7a9a32bb2d43f926a0a6a272dd2648d4d6a64a4db5a98f071ee123074fd194c972b3986d1)
(b 114
(k 0x2430d21d293e5194449359c58a528ca22df0fe49a325a9ef07)
(k 0x121145190db9c96b0737cd12e5672c2889f240cb78ca9e0b99c92658c0ece1ce5c9270d3466e912321193e92a4dc0c16b034a8f247936b92324d98658a4492c9)))
(b 196
(b 170
(k 0x6dc1cd339d1930cf70395e9a2548f250986b9)
(b 167
(k 0x1be2e4e930ece589ea8cb0e911f25c8df52cef2e6ee1d2b926c3fad48d2a4f71e6cea116a6985aae4df1fc812442d52a48b4c923cb245c92aac8baa092626a0e5fcdd26cf559d7317319285bebd)
(k 0x29cc334d67172f94c4df3a5190d350a6e90902649ce6f8509fca92d46daf481325f276c1cf7)))
(b 206
(b 161
(k 0xa5ae5a68c96a99c44689425a90264c1d09073a45f684854b9d021cab42732188a0e6d9debd)
(k 0xed464e998bed4b344ef484a7056c4439408925b84da12c33bc77c1cd13a52250b1c0ed61c64b91fc8d2d4d37d876c660edf))
(b 216
(b 46
(b 141
(k 0x6996aa9986769ea56933030bd5abed0722337)
(k 0xc92f5090c9426969b9de0928ea44a91e5f62551d55529464ef5eae507069cdcad77a0e8496a4c9a2c70a5d4e12689925aa32778b5124f57d8db2e4933bd7af9))
(k 0x3ed091094769615309474f523449324797dae5071119b99230e124cb1c77849c64e97d96a81a0e848b5265a2f916214181d758b3d4d18ca0e929119b932df))
(k 0xf739c1f57a3ca1204b7d8ee779a33148ae4435de7da12c70ad8c87daa4bb3bc99175a65a99224d7af9)))))
(b 170
(b 196
(b 187
(k 0xb511dd1872acc911e4aecb51dc997168d7f63d85254d91e549b1cf4405ca2ab535068a49a5a2d4809866d9a65797a3cd4ec70759d3f)
(b 179
(k 0x2daf74fcd9047b45ee9b89cb4ad1585379aa7ef13b426b4b7ba6eb9)
(k 0x2d4e54c4f92e454e0e5aa06589566d97215373b94b56182edcf53054ad5a273ae4b124d497bc94f11567391e5f873a3e7a5d9a31d)))
(b 204
(b 146
(k 0xe710383854b44c37b883a82c2a7e5cc05cf2543424e1a5f9a2619da6c849af4d12b4459dac32d58319)
(k 0x13f11b1a9e9298eb94b439cbd929a696be46996a49a3213d69a8b6353cc15c98f1d3dc40a728681fd565897e73b4e3a7b85aadf3562d610e67b97e7398261c3632f1))
(b 208
(k 0x252e53f17a5da7a689ee839f3632cc24af748b9441e729f90e409526196a5ea3a68a22f1)
(k 0x122b34cd8c7908ecb53f8ca5213f66c651d3c8ba9a29fc66e6282839a31936cf74b531080ddd3f9ea92868a0a654983ca6c737))))
(b 156
k0
(b 162
(b 192
(b 146
(k 0x3bc39d7a5c9ee5a9530d30c11e94b0d5230c9b2d57a869ef1102b9724950827dd2c12e4d9489be61830f2e5a902354dd3d2b55239c405b260d041d5cf1d1fc5cad44d582d2a6e9fa4d7b19)
(b 206
(k 0x1de83cdca924454e627c9363bd6b112aa948b0bd5351957214329205bf19)
(k 0xdf0b55e9031d04755229bf8ea40a4b7741d190bd86a0283a6e929ea1ef0d4dce9404f58e89b9eb1d10d7abe4810a0cfc819bb7e3363)))
(k 0x48b171941c4095292898ba4c3124ad2d4c98cb9453d2158d8e64d31169a7a631143563728df39cb958cdb34488b4cf73a47795a7b9d254b963b53))
(k 0x11926a6e8141d0d59c41d67639f29108ea55728382063b0341dbebd1de80a0661886bbcdf8c9a2e5))))))⟩,
⟨(b 146
(b 174
(b 200
(k 0x8d133d1b3e4cf06b1a96cdb1e2666e8f2b40fecb3e4d136c8b2d481b7ccd448b7b7d0733542ab)
(b 192
(k 0x32d550f965a923a632ab2645dd638caceadca4173aab6e6ab19462aadb28d7758e32ad96356c995ec5ab6d970d)
(k 0x1f2ab15b374649b996559f35b107819f25466ea2841d6b035bd3507f4c942e786a323b50356d492d50d4dc23cb5334d9aa847b2dda74c66534b)))
(b 156
(b 114
(k 0x232b129c9b2fce7334cb02e697194dd1f2cdbe61a5a6ca1645a3ca320eab)
(k 0x232b5232a10cb8ca8a55ab5372324641ad6a9ea333744546658d935cdb4649bb2d5a81059cde0e8c9194dcd722c6d0bb2d60eb34099654d191248b4dc2ee0e8c916a9acd1e99))
(b 158
(k 0x1ea86ad54d071741196f9b2ad2d666a9a0e9b9ce59a0442cd739996518da15f0d4a4a399966909ce9909e252df39956909727398b1cc8f1f696c35532ae66bd)
(b 162
(b 114
(k 0x112b34d4e90b583dec26cab448ea50af62a9665a52141ce75151547d0c32dd294845c348f2ae33331078f8bd9cd332ae32a2a3a7387d1b25cc64bf39d350894f9725fb2e1b4b)
(b 204
(k 0xb586a0e4905cba50724a3cad1cc1730d2491e5795a39c648e811e5ce5d96e986a8604965d5cdb4ccab11eb98ca843f9b620f25435469a966252e7658cb4cca33b63281)
(k 0x16f54ca986bd4d1944943464cb409248c88cb2d1e86899b2cdb2e54206d0f57ba1b5d3340ab45981ce492a9677b40972368d337)))
(b 114
(k 0xd9a199694c843d5ad6355cb94341fd519099686a327696a0cb194dcab435734b2a61b31932e1b33)
(k 0x1728f205294342cd53409968ccdc2d4ab24a0e618e62870b41cad252cb4781b34390a8cb54cc5191e56b2d034b21a8c97b52c2cccb47d4d1990845c666643458db26dc1d3332c3b69699c64e699))))))
(b 156
(b 82
(b 194
(b 104
(k 0x1876bcff36ccb46d4b0d38c9966db5ea8a175b0a38ab0e27b1d465b6a8a177b11651a3211a7922c7f4a4b51b5a620edb28cbb549294f59763)
(k 0x20e6c97a46ca3699b68342c176a9b5a36a58dbacc8334ef622b612f53d386c6658eb1d4642d6368c952839960fe9b1d4932a57acd))
(b 114
(k 0x83bd562a7a328f826e063d5ab7c4594e9682d526b12acb615a8b8d894c1c8b47d1b3fb4c47b348f8bf28d157a99ad9)
(b 164
(k 0x3645994669e5c1b5ae8d055b4cdf36e3a8cd5ca90b56d9ae369be1618e9ae1eb4cfe51837e06b55986dc746dc1d1f4a55347)
(k 0x41ea7474640d5195a847e07474642863a8f8d5a74b07969a0e2d5076ba648383d5a68b32d07a29468c88cb4c8ca0ecb3d4a99496351d7b56e36ad))))
(b 114
(b 89
(b 99
k0
(b 204
(k 0x9bc651f04c8fa5b6f9a66c9f35116a8ccb4252df8ea0e8f9fd0b)
(k 0xdf32d1922a5aa32949968fd8c455ea6ca526599b1b1a6b0a3e669064c9966cd450b0954a4b683a5a3aa166c8f4224757a96a349968b)))
(b 103
(k 0x3cc0fec34394e2848935b4ca3384ef0ea499360fe75164b93e87cca49f4c4e141d12df)
(k 0x1bf1532cbf41c3597e83b344c952d93843b9966f9c266ae21f2b96ca0f1b28c5c8fe658a124ccb2e4a36f9c24d9ce2e4a92247f43db329)))
(b 98
(b 89
(k 0x2e441d0f778cd365ff5134c469ae5995251cd446dde8799a69a4a9ba52cb06b2e48d1fcd76996a26ecb2e5bf19)
(b 103
(k 0xdf81ab483a8ca946440dbe6d9465cad4f3081ab4ff4dd1a206b94a5375aa4a20e8ec0d253e5962d4b919cf31fe32d3)
(k 0xb51fda65c9b71932cd941cff163b39fe8caaaa7a92c5a661e645ddd151be8ad8d333355b1b54c37e1e9e99a73a6a6c83d8a9e737)))
(k 0x20c7b30c58d8614f4b37cd20678e8d51a5c8da8f034cfa6b4f94e1868319c9f2ccc72fcd32bccb4789299))))
(b 86
(b 114
(b 180
(b 191
(k 0x4fd542fd96772a454b84549966fca4ed)
(b 87
(k 0x29e70ae50b3d51905aca5a6259b670952f9)
(k 0x3a596b93d42ad6a2ab334a5967abe44fa9a83a525aa1e1964b41ce1464a7aaa7aa3329d7b7d0b1734a5be0b981dcc466c74f62d471ca3e2da8c97277a1adf5251f53d0b206f9cb8f942d534b)))
(b 187
(b 204
(k 0xfb5463ab542c53e3e5ca167f9f2cb43ccb8cac5a6232d1f43ced15eb96f9f3192c69896347e16a29da7ca3b43)
(k 0x76a431d7fa3e8ca1e98dec6d216a7966a2a625c9f28ed0c549961d28fc2e865a9727ca3287d8c62d9922cff8e8f57ca1f33))
(b 173
(k 0x1b2b929cfb27c2e53e4db7c2669f6f8fb4654b3fd078e9f36b081549ea5fa6a0bf74ae4df6596a7704fc649b6f9f28596ae1)
(k 0xb51dce12fc26d3e5f9b283a162d5c21ff1d53d6322d1511fa5c2ea68f07f659a65396a4cccb2d477385f27991f3fd0b4450f10f3ba3e989c29f20670c1dbeab))))
(b 82
(b 164
(k 0x17e36d1cd70b51e9ae8b42c5ed455a9ae8c9eab31be6895661942aba16a9)
(k 0x31d968b50c659b4f535c74874dcd571ecf930d9608b35df77355da6492cc1174736816c6d66992a41ad8e459be07a5f9fccd1cc8b08f3f8dadf3e596296b542ca730d52ad))
(b 162
(b 104
(b 180
(k 0x4c51d0d35ed962491adf2320989250a9ea5ae4a9)
(k 0xb52e4a5b1d5342c2e5be63a0e85845d0d192d4f5235574cc930d10ba19521eadf54d635ed7317285917430b950cba34d2c261291eb2c8b0d246ae4628f10d41d9653a161a77b235432d4df50572ab))
(b 204
(k 0x19786a36b9748ab698f41d2cb46572d711d659ae8598621a7b30c8f235194746fad57249)
(k 0x1874308dae5965791a8eba5190af5ca3a8c850e62b955b4c8d9be1e98eb50e965b0e0b9558f6862e4989a65a91e61a0e8cdce365d)))
(b 158
k0
(b 122
(k 0x94a86559662d48f43519235318d8cb0f0df8c85cbe4df5a81b556f942cdf08eba47a36a666fa3d961b51aff)
(b 180
(k 0x1ae8f61cbf1728c95a6987f2cd6a09986a3c5d12597970fe11a6239874d2d6735d728d01ebfecea590b1cd5aa9)
(k 0x3d2a421b6fbb92942c1ebe4c74772f4b59c69a8a6f98e39a16a5a6286d0c0b98eb5cd34c5294687a9996607b6faac1ea3a6fa3d52ff)))))))
(b 76
(b 114
(b 192
(k 0x194a7116ab41c9f284931f63f94e8f20428c7f32c397fac659deaf9316df)
(k 0xdf0b922e3a989461e9bf7b5ad0b14e989be1befb2e4aa85d4c43e168e9ea5dd8b285be409f34308eb2d1f7da161bf5541dea4550d41d1f0e9859a68ca0ea2bec9bc3e8763))
(k 0xf30f54d3304fb2cf255bfc0e6df2e533568478e6551e4bbccc6d28e1e6b862d1acb172518fe39b5c08f65e2cfe3c947337fa84490b19266e1ea660f57dccd5a6b85fcccf52d463b5dfe81))
(b 206
(b 82
(b 56
(k 0x1a74b252a9a66bd0d37a846952fba58fe1bf293e4c7998daad35ca29514de96aba8e475534a66631daeff119569ae1eaad35d46334a329c9b5e866af5473b4d7365531b)
(k 0x69a37373b54728cd71ae9b952ad2666fa961eaa72d4949b2df41e36bd1268588eccd0b46ced539464cdbe639ae0f5464fe51cccd72cc0f5f26fc6e8eff))
(b 114
(b 180
(b 111
(k 0x1522aa3a5f832a3994a11f450b62a39a423d527a96a5096411f635491624934ad04f9fcca5686c9da651cd2a39)
(k 0x39a4254ca5154cc8599a8e92a3e942930a97caf6b69ea98a9c484ad478e64fa66df))
(b 103
(k 0x9f6faa4a71f41f62285ae4ad0f97f8ca39)
(k 0x14b85becf53fcf937c42d4b7d87f3e4df46452e32b9949cc739c20d694d2d433d553858cb3d5f21337f9f71d42c4a4ff8ea3f4b5c83d6c7531b4196523d2b53304faa4ad1f5f67fd2dbe8f)))
(b 98
(k 0x2e48c95aab2d432e9653a165ca868f1662671d1cd2954a32ff15a232552d4a36fa16538a7549ae0d2ff5cc5d2b41be8f2ac65731b)
(k 0x5ec5ee3aff52c23e3a216a98ca8f11d0d51e139b8691cc6d56bed1b0df65aa62eb2449))))
(b 98
k0
(b 216
(b 56
(b 82
(k 0x34e971f0f57d94e1ead361d576fa167cab4c90d38f82a6971f6fa62649f2bd0d38e8d331cb14f4e156a3337)
(k 0xdf06952e3e32a36a931cbf1cc23adf9b95a3988232bec3cb24492361cd514d48f2d4f528d4e16a7ac6df226c27c8f32aa4b528cf52b57227c7b0ee991f4930a97d854d2d7b8face8793d7aa3dbebd))
(b 114
(k 0x131328d23699247a1a40a331b3ed431644092a4751b43d315395a13e8e994bf155312b57223aa9264ad6fcdc6986f9cc8f4c9720eeb91cd2a1b2a737d02f5)
(b 122
(k 0xf31b04ac6c592a88f3c8da329470f20435)
(k 0x85a3cc32d51b37c21eaf34d8e5494e6f8e7152659a673a3e3a9923a14f0b4c4df9bbecad06fb4c59a5a8abba3685846d531d42cb332ca3153839b2df9b9f281))))
(k 0x52ca987cdc4ca665488f3e6960e699be53119636bd07fb6c385fea5b4ced53946236bd3d5f26b8d74cd4b2d58e81)))))))),
(b 161
(b 127
(b 99
(b 146
(k 0x39a6685d4c41d0b54a2b292d4f5464465063b8ca4a8eac1)
(b 111
(k 0x399568329c09a73548fa3b96291254077af8edee1dc7f1d556308de0ba3aa0c6360a8465)
(k 0x1843aaaa54a447f48448a4253952848fed740450982284911d4615b8c9284911863656d3d3d5350755092230d25ef0f)))
(b 94
(k 0x45cc25491e599fc8b3941ad6e91)
(b 109
(b 102
(k 0x6146d0937ca718c6f1ec8f22c236124483994542879fce53bcb3)
(k 0x184b322cc919c45ce68ca8e728c220d3f2cc18636599cd42b937c524e64a9068ea1e0c3297296e02f8ba555ca0c7f224b343cef1015a4a2779cd42c1))
(k 0x2e4672a48b2cc509d229491092b930429e12448b929e4e50aa5ee7b0e6508f2908559de7f42d52252859fc55234f54647910f3fa3a72aa5828f))))
(b 109
(b 155
(k 0x25c75224a90ab879da4f8d6399067f394106ab2557a93873385425b95272b04b313250a4e648ed3083eaf4ea305caa3)
(b 143
(k 0x17b2925c5cacd0120c5c9122e8d66f96e80b04b10ea5ea8e309924c96ea3)
(b 159
(k 0x60c1c952a4b30254a32717512093a54a26320c7350952b92ec1fc41265521d4832a49943d7a0c29950992a3)
(k 0xa394af49918497050c6d5651906284892268339841a551337d82147214a42864244a52ab37c0c295a59520e6a34bd42c18cae4b7))))
(b 99
(b 100
(k 0x12b771c95691424264c23c9fc1d56edd3942e4c24191e3287f15c59185ca5baa4f5)
(b 190
(k 0x1caa4f51043cb248d26449d729c95a2ea1e89a84254aa46932e5)
(b 199
(b 46
(k 0x37453e327aa1254af4792dcc916e12b6354cd752d2264a532710d426664697a8c9ba7a96e64ddc9908337d525e9ba6496e7a9334712754a4285932a19eae5)
(k 0x11923ca913380952a39bb0d49cf51baf71b6b71222a8ce234c25ba26328f28483ca340d374bd3d4b7172a9bb8ada453343d4b35ce58b88ca44b71116faa521a392c466520755e955ba729ae4c9ea5d))
(b 208
(b 64
(k 0x28672dd244d71fcc9394f5)
(k 0xb97bc25272dc7545c2e60254a4ea11154a64e549ea9132499952e506b9d527184e5509921de6da4246c9c7bbd499c0522173274f521244df156e507d6da7294d1d524b))
(b 217
(k 0x36d5277a631b464465b685a630d3840d6db3f8ea489c2b723c246becbb0e548c2406126485c8e64e1327f2a4b7a3bdc90a52a185b9551b1fe4e729ae49ce58c8b98085ca85191d4b71e4c9265ba5d)
(k 0x4c519565391526ea6680a32f73850b21a9396e8d8c6a8e638c9398091a7ac444662254a0252c655c933405ef29))))))
(b 111
(b 114
(k 0x42d412447f07f5fa324f84ab7616549230d47432a5e509ea54c6c56a2654bdc4490e94a166fa26ab)
(b 104
(k 0x8ca44e5285173dc1272ed2e526fa5e509baab4f4a9129255194f522309ca508129e65e465bec1)
(k 0xa146cab304254a221d52233214886e9cd3d50bdc285ee54ba4297293064e5588b21c8346552094c6556a39534b4f522588399fd214bca92ac89a5f1917542d3)))
(b 135
(b 102
(k 0x4f4f67f25c1ee1e6f9ca5eb048b1cc2ecfeab27c44dee39a1a5ba16a7)
(b 81
(k 0x5faf51551cd70ef9ea84792642730f569d24c97e5e93f3542c3bc7b489425597e1569118479324a13bda685c9c2acc12de8e8a830522a52849f4766719)
(k 0x15669a44792841d5825893e5596e0f74b9cb1d4bcc719264a70792455a8aa8ea5a364c9ae8d)))
(b 103
(b 192
(k 0x37d1b09652a5e7f044cbd7a939ca54b045888c9d5271ea939528ca25ee17b012a5de91)
(k 0xd3224bd324b32a4569663dc7f475015eb750b090a455a459d23987f4057a3dd52122630ba7f46d012a5a729))
(b 115
(k 0x4b9ec7922c0a27f939ea84b4cc92847b9ba8d897a54893dc993faf40613fab5125b92e468f223c5518c8d25c8b50b0413244af4fe93942b3)
(k 0x2b494a860c6892864e469cac1264bd0891cca722d1b3dd0b37e4e9a96615a3a8f65eb0602e14644452259a16244d32f4e122e52080b8522d35b85eb748d37cf546636b1))))))))
(b 159
(b 111
(b 176
(k 0x4aad566a59444f64e1fcb33b61251aa4b1af43fa5276a32609a26985f936ed16a399468c9fe7a61d2726d012cb193a62aa1)
(b 186
(b 197
(k 0x15e7b869444119a4a9468d8fe39a841ee326193651a440ff092cca33c882489a28d8caa9)
(k 0x84aa4a108cad4a528a8e8ea54232c128e662d4a36ea534b0b386a12b2a3294899c35194a509af82d5130da3c846e952448891ee3251922d1))
(b 196
(k 0x32d2c411e55f21c376128ca6e9a98421144295864d9d24649b2a4f59ea42669a29114627ab54a9224495290af4345522880d124dd4243510459146bea1)
(k 0x285093d50128e3ae2c4267a50d8c4368e8caae89050b74ed519120f587ca5392fc1861e3f9ba3c942a39eddc122958caae5ea6f1d2ee4aa96689130b))))
(b 101
(b 181
(k 0x1925ea0d3749c5da4f0b4f49b0513f97abf)
(b 186
(k 0x5095244ad43b5465da261470f33463224ad46d0d2fe7b771123c952a39da56d4c43e120f2a966a8ed1)
(k 0x284d142535294c92f46e8eaa1aa22847504b5a9a33d878a93755715309545da2f42896aa93759a265432a4792249b424dd6bc4d47)))
(k 0x25d27087ace86939fcd714b57a34689de6baa4dd)))
(b 165
(b 111
(b 187
(k 0xb54190e5697b193452137c484df224e63f97a4f96a54b0c41986359366e96257d429383f9a2dd26cc354a2e2ef2718593aef4b45d9160cd137e32a3)
(b 117
(k 0x89c956a3d95a88a0cc3177489a2a3050b754661c2c5a93b49d4614691286968982fa84a36898719)
(k 0x11942c34953131225e96b21146d12b212ab537d774c6328988faf4ad30cd785c341a689ce4a370a229099a689ba47d6528c9f17a51b7451b4632ab)))
(b 141
(b 90
(k 0x11d55c7cc92dc5b842d571d4e63ee13bc4354658823ec3391cd868cca4162b751855ce58694a32d1)
(k 0x70a7c612525b95268a17272cca313e4cc5c4cdc2689861849f51966c92b45456223c9f2b54659856ca47d2d51d2cd56bd))
(b 121
(k 0x64aed294844850d3990b3251e07352a449f1fc8b09152a8e52c32dcc10c258932618435aec326cc1489924a4a15dcc94dc9951a2eef)
(k 0x23ce117a8e99a7795aab03faac7223d524595a4b982c3024472ab61b44dd))))
(b 155
(b 146
(b 171
(k 0x26a54b5cc149d190fe9b8c25e8aa5498351)
(b 183
k0
(b 169
(k 0x2d4c2c128c27b379ca5a54c9b2d5193d582974a494a7293a968eaa29baa45467a608a32d54f36e52689570f06b952d147886a44972f4a96d9da2a72726d192a4d13d58345)
(k 0x58d5223a5aabca0a8d5199c348ea7a60956adaa26885acce530f))))
(b 141
(k 0x245451272f53f3312993a8ebb83accd7a4cc3c93b521234f49cc906146933478d83a95abd49cc93b666ff44d0b)
(k 0x15250a8ad743d5745c8d182dd324bd087a8d45488c12369aa4557185473d43063b277f992129a2c9c30536649227aa94579831d04db04d350cbe0e1cd0d2dc8f30616c7)))
(b 158
(k 0x39622147294f52f5cbb49990f1632a51e4bce53368a1a5c9da30449d5299b452913f244a32ee97d8d730d3b4ff46e32df)
(b 164
(b 186
(k 0x36cb28ba8e93397a5251d1d8a96ae1374d10af2cca37098e122db6fc1c46e329092146652ed12f8d9126496e48850c84b7245af0b)
(b 141
(k 0x88a6aafd642d4c6488fe46a6b49048a6d5f83ac50b0bd99a8a6496e091a3ddcb73263719)
(k 0x17e89ba50d41cdd3b446dc251986c7464892428c85ab84dd46c8d50912a3a125eae45c8fe8c87a5985ca84bd2cca3345bb0b)))
(k 0x88b04db2c4a742cbf284c711361a626da7b2703068b196188cb6e5298a42e512144c7f47a168d9b614b518f22ee6f3753351e3632adf1954d134850b5c98f09)))))))⟩⟩⟩,
⟨⟨⟨(b 100
(b 144
(k 0x4eb4cdb1acbb374a7060cc5729d860a4c9529cfb23e261824aba5caa108f85a8a4b903608c79cc8b1852a5c820c9e50c0d07103398fe183032aeea47b1e95699aecf)
(b 179
(b 129
(k 0x1849d0ea50a764ebe49db547daaa95a063f838cfdae4ac4c3fb9410b137d89218824ae4e51cb0d266a58e2d544d2a4ea2422c852247fa5a469981751b4b4cd2acf)
(k 0x216990feb91125999e4e827e1a5bc2c975c85cc2d574b5394cc2e4c24e9ca7160ba4c30614a9ba4f89e4b976d5))
(b 158
(k 0x48dce6108f909de4a976c33ec33c4cd6ef95649d4edb707)
(b 137
(k 0x14742e0e8544c8b038c2dd291942af3542970d44a6e9d96e89ae422461214b71cc5596e7f434d77c93d284ef3ed7212a7f1244f6a976d3)
(b 193
(k 0x50b046125c853549d17f4f60e6a88923ce54ad09699fc19f4b275d2103a5b3c9d699aa7295a6ba34c30f99da166a873b0c6135c95275ca30cdb09d73966e935435ede999f64ab4e2671)
(k 0x41c9b36cd530c2743a7d92a04ac0e96cf35c9d46b4cbb))))))
(b 94
(b 181
(b 129
(b 92
(k 0x8b8c9c7291c646c6c7f4dc9891e5093e3da070d26c0ea6b5787533ce34590aab151368b65e936d5)
(b 132
(k 0xf923cd5375193349b13f819fab4a5a2ae329b9c66b)
(b 72
(k 0x2971950c52e322e87eaecc5469374738d131d41ae324d90e71977332a26aa720bba8c352944d378c9b6908a8c4c89174874860783)
(b 182
(k 0x13350d5352d3f4ed13286cf36ce3)
(k 0x2a30d4850336cd513e9d38c1f29e9ad3a428ea2e99e188235fa9d8ba18a2d763549d62d1c1c53a4490a0b285316a63289d1967609ef927c7cb14b11650d3f4eb33)))))
(b 149
(k 0x10a9d2ccf14cd4507145a0655abc176e385a0697226e714235a7adb)
(k 0x135374999aa4daa246a6a6d9212f444c2cab354db6ecb43351e5399e72a6277a267e956e3062a66d52be5a3c4cd4ad4b314d525e1719)))
(b 163
(b 144
(k 0x16345559d2cf274931fca735cdb)
(k 0xc539c8d50cdb03bd5a897c8ea4e9ae9da623e54552d5f35c95a62f14699ed330c275867ca465e9aa121a1aaaa4a2a9da5e98be4ef69bd4e912f2edaa23d312ea969aef94ad6d2566b92a99bc5a719))
(b 91
(b 132
(k 0x15a7f1a6dd0e44705d56c64b330c9b1cae31ca4ea169da2671)
(b 72
(k 0xe52b42eda67f30ce940c11e672ea763aa6c34cea819b6dd10b4793ae3)
(k 0x459c4e33746d89598b0b6e8b137477718ff1f103578e23f8f54e81e32b85b75665e84293a59c2dc65911e3f95e6e9aa16d3933ccd38da695)))
(b 190
(b 64
(b 132
(k 0x1c70b23cf54acf146434cfe399664bb54a2a426a9a6569ce5392ee5)
(b 146
(k 0x55b8cf14847f39c2a36f46cda71b4c22cd525616738dab3)
(k 0x1164fbe4a733c67a3e9e8b28c91f6ace51307367a2a909ce698fe59b3427e16579b60fe6aaacad285a7031197c9aa8988c965e28d9c72b)))
(b 46
(b 76
(k 0x67214e7314d536c3d57a679c66d9ae730ab6998a7199e6d9ae7f08f72a064ccd740d2b55862af0839053eada3e369ae9d)
(k 0x1ca73354c533cf10891c4da9d1ba4e99a679e289a5672853a15af530fe9ca5634d2b4de327a9c61c66d7284a945af3b1832c8624a9ca628af314e736c9d368b69ad15464e34adae8d))
(b 55
(b 76
(k 0x11e9d25c6d1fcaf0f92792abd04aa10e35599e3fa1a38c7f42869ac4d729c7f4e9aa411c46ba5286a067c8f13e55634cc56a9c631)
(b 196
(k 0x1af0b3951b40cf90cf1aca71fe0e7c850c1cf93698aab0e385a06a19ea9d04fc6616d5)
(k 0x1cb0b34cc533cf13e4316164eb543d63e568ca38896a74b31fcb271871c2d076bd4c39c21125ca388321ae9d3c482268cf3c4d51888dc2d0d0bb2c9ae9d356b28d)))
(k 0x2b512729cccf0c54a966d51ea718e26ba743b93a858e37299e78a26274e5195af5309d2c9066695a0da9d38d1b72872a74f16ba348c907466067a9c638cb36682ada66d2cdca14f073d519355af3b))))
(b 64
(b 208
(k 0x59b940eb07a39f2a1a06313d4e3062ab52b334e385869b8d2172a271f0fe17af107f7cb4caf6e9ea729c6591ea859f2839e289869c4cf16e8e57199ed7)
(b 131
(k 0x629ae33c2c07e325da2cdb10b8ca5c4f63684a227899e899ae7c9b6d3)
(k 0x18a9ca06959af0b045c2dba2770346da6749ce66be44686dab50d42dba8dbc4156d381a323a8fe6bb3c515c6739ae3f91b1764b91e359f2ab6999ae5)))
(b 132
(k 0x1217cb4c484dd859f211ef96d9cf0730cd5)
(k 0xe571c1c779f22750b33ce783822c7f72b4cb35d874c51a67c99e85aa278a061f2ad29d314ecd53c4b36e9c63144c1fce3484e7728485bad37c9667886eaccaf25ce7859aa59)))))))
(b 88
(b 98
(b 162
(k 0x11e53a142e6966998a893e493071cadd29d11da5a86cf015526d39594b38c854663b13)
(b 92
(k 0x3041cd9e52d1b304715cba48b1ec23d7257982e33143947b1ae3a33dfa39a5e1fa59174e55c8ea0b930c8c711b45d38d26d3)
(b 72
(k 0x38e26789cee9484ef13e8195e4e9cb073f4c50cf394f1979fa3a9aa15173cad07498c54ac81c4cf138d3752e3a2272f3c4d53e52b12b86a4c78bf6ded3)
(k 0x14b1248541caf22c6133c9d1724ea3a7eb8c2e696458ba248b91acfd18475429c6126c14eb4c838a8a144997891c4d26718d37e889a144941caf38cbb6f))))
(b 110
(k 0x10a936dc1d191132a99e4287db9d3a789131318da26fb15572e904e964cf47ea6368820da9d3bcfb7e9e213abb44c551768990a448ba6d226fb33e3ad3)
(b 126
(k 0x4ea869ab948536ccd0954f95e2cba41b55e2c906668c28f9724f8474baab27d3723a6124d2a7db4c5593a5d9d24794e628c2e3)
(k 0xdad3314359a6838627152d23174950358c4952a95e08f2c9dc52c928d8c26aa54fb5c8fb3c4310d3172788c65e309f62e95582ad))))
(b 114
(b 144
(k 0x1651eb924c165267e8da2e855a9df6a12165caea8e81989a54414fb8ea169d92b3352f47521899fa9d)
(b 137
(b 181
(k 0xfb554e942d39113a8a17194dd211f6909de4a9572d)
(k 0x262fb29d07485132acf11337c92a85ade78ab689a6e11ec53ec9525a572f0f18694e5ba269088b2e47f5584df07054ed5b4ae5e285931133ed7285216f1316a65d))
(b 158
(k 0x56c4765a1ab2d7dd4ccd3e4951574acec77a764aab27da5e15543bf4937c86aa54fb334e74de3b33)
(b 179
(b 129
(k 0x44be56533cf13ecb92544e4b27d8e289a4c62d31999e29dbf454626a3a567d8bb9555f315612550d4de671d)
(k 0x175f2c12e47d92a7ca0e57c2c1f71d999e24a84aa2e169084e9c48b5cb34c33f4286264b92a3050b2e51ed5))
(k 0x89b4cb7255093e51d09590b344ed1d4e98a7d8ba9795540d2b3ed330db74c762671)))))
(b 110
(k 0x8cbecdb304126db4795a60c1c3ed264e91667919374515ba2793efb3e4875c9fae90ab7d9424e9361f69b2b49f284cf2e84748435d0a99c4d4713356aa6fb4de3a2671921ca1bedfad3)
(b 98
(b 144
(k 0xdd5ca0e2e99f531b4950d34e98282a662a6b97d93e2ec74375723992e232fb41ccd1b4ef25582930955c93afd)
(b 129
(k 0x2b65d24cfb2144b0972a8c28295e4a90a4e9c47d93e189623b90a4e877b049d36a6c1b68f7c8e6499e26a8dadd)
(k 0x8f36cc107dae5ba4e83697582ad02a8bac19a8da4293a13785ae46d09f388baadb06320fb8692ab93c5bae9)))
(k 0x1a6f54dc20a1421059289cae33ec57e3a9183f4b2d3719d22ea5408f6eb4d8a315352e4af1b434d729198a2168f96a0edd3041aa8b4a47320c8f2ada690a163748f5c899cbcc517583195693689))))))),
(b 96
(b 194
(b 165
(k 0x355672b3bd192c4a3051aca7c3c6b28e98e75a522a3592cc49304249fc956ab5c1cd8eac9d63fa6a79946cd)
(k 0xeb2950937d1112d6ba3a9ca0af3384e9334454f127e3a669393ad196b9be1e347272f328cdf3ad1172c1c629be177473ccc78e875a2a28d1d114f8928a2d94559a4153345545314df28dcafd))
(b 84
(b 208
(k 0xcd63a8d01504df36c37d257ea26789f6799de1fa51b34f34754727df28fcb423b9f37d1327efe509e707)
(b 100
(k 0x20e72e0d2f3ed5b12d3f9f72b25a809be6da0eb5c4ca3)
(k 0x1f37f37ca11f2399e2619facd47c7e8e67c9be51b948c9ca63986591ca16f83cbd5789a8eb986dc1cab3ecc728d29a187ecb4fb28ce9958a1c1e368d)))
(b 74
(b 169
(b 208
(k 0x475870e5cd9af4727d5f5cc729f3113349c9ca77bcc495469c92e809dec7)
(b 201
(k 0x39415295474cc6b89a529b21cb43c399a1ca7cd0d13cddac17e7f81a327ca3a4f99b3b)
(k 0x4da5d0113b639ca789e76f113cda8eb988aa7290e6d27a1866bc4c73ad27ad8f3484f14b5011394ba4280dce7761)))
(b 189
(b 208
(k 0x494cd1472b3ed130779fe569299b010a3669ae928fe7285598ecd3993ef9)
(k 0xc1289e29f222d7334c7101959ca7899a3347301d2b7ca1289dac3c4a666a8eb9a345d9ae9298e7c81cca3594f8fe72a9428afd3c4efc3895e7d6f80866aad593cdf33b))
(b 179
(k 0x20ad9474df3c4f93350107cc0c7a7299a1831d37cf33c5013e480b34a30adac3ccd25599a8d0c1899b64fa026f9f2518fea5103559e680a22202c128c3d314f1486e6206c137cf34870f3b)
(k 0x1013ed53384ef3049f0971ce06779e682a42153b49cdf278863da60237cdb28d0101e94e067cb04f11f2889e67ea0353af8a9a773949d153e4f10a37ca07210bf1ce067ed170ee9))))
(b 54
(b 214
(b 146
(k 0x7e9f333145819fa5d8f17ca0e62dac95a3437e22a2a5b53)
(k 0x849051341d7f0f33f50141e3a593e43d059829469ca42a9a0e99a366dc0ccda5694a4299ab628cf3a9a36cd2a67ca0262a5613cc140542849e2d7))
(k 0x13b3e5013c52711284a568daa6276c154cb274c7451a728aa0241d1b6fa4e267195bd5b54d270891ca4f3b609b7030f1b58e93e4c741cf3a991acd1330a8aa96a4e46a36e5))
(k 0x2ff5944547425073c40cb9440cce66a562c9f2788db1cdcb6b46c3b8ce669ca8d28a7ca4289a3a789f6838d7395078889599c595b5e684d4c1f26b3f50742501148ce182c344cbb25cb2a5)))))
(b 108
(b 86
(b 184
(k 0x3d1010c8e6296491e98a832547d12122c737ca0e7e9d6cd)
(b 74
(k 0x7f25c1cdf2ab52c7a52c0c1f273228da2a9468303e4e62791556cd)
(k 0xc720c0e703528f4cd1649d99a789113f6567a84ba033b54cc555e06101cb9ea1562d3b44ca50552c8425296f5aca51ec0d2b49e9649)))
(b 156
(k 0xa3a549714653cacd521283ab674a2628ca7426568ca3e18e9728c9551e6e83006974d6539aa29c6b88a7c8091655838b1d464aa32cd)
(b 176
(b 194
(k 0x18e419be3f94f014150727ccd)
(b 184
(k 0x28a3f9be60a56f93bc7985094ad529dae33a3e4f99b01)
(b 204
(k 0x1d12b4187a3f897295ae712551f29ccd0294ff03174d51e9ae9daa6a1029473596a88325ca32accd63953174fe59)
(k 0xff2b3346b29c6394e0ff195bd3b505070ab2865b5350ccd2e840e5745584ab54ceb1035594a6bb1c295aea0a06d538e1c79a12829d677a0e1aad74654533602514eb37cd529e075f))))
(b 186
(k 0x41ddec737ceb14e6a9d677a528cc042c93e4a8d6509aa5394b0354c8cad6a1a761c8fe2b7613551bb998aa9be4466021fc51a028ab3467314835fc5172e50a8690afed77c9df23)
(k 0x52c690841652a558f5539425197427dd64a90e4b956405be9b84b8fed76a840d2f83639467113e6a92a5394b29c9527e0251880a0c9528e6e39)))))
(b 120
(b 86
(k 0x8d27c971343d08cc0d2b3e58212e83334a319c54f2e51b96964903fa547a5189b2a8da469c47ca024da0e819ca47901305034b9f61f283395465d1364f9fa4a99a5184a52ae527df323)
(b 146
(k 0x479fd1528c41dd6799f32d10a48d154dcef3f92e5183bd15609853732c9728c515e694a6e252f941d5137cf3919fc9295)
(b 156
(k 0x157092dc9f0a5cb6128f974955cc3e50735cb7638fe1fe326f9c4809fa0e1849fac7469be4f8bb37)
(k 0x24b5cab28c9f0854f90e21d27a39e64b9460c29520ccd27e46eb0a349c391c47c9de95a071346b1c3e49525cce1374a9844d4187cadd3edf))))
(b 100
(b 84
(k 0x1f32d7598ed725abbaa26f9b67d984a327c5449f7ca32779be7a94681c9c27e5a4b9076d9f651896be4c740cfb28cdb6bc4c20e7ecddb63f92e6f946e5)
(b 132
(b 54
(k 0x1aa7cd2c9b92a99b0e1d6c7354f9a5a5f3b28c40dd67d9ea0cb98582459474b7cc9c79b0ea8a5a7d89c9fc8b80a426d94713)
(b 74
(k 0x1fc9728d270736094625ca3728644d)
(k 0x30bcccb25ca3031ce6c11e831cfa8391e235f2c13ecc2269474b1ca12ee5354394ed27609f65186244d2b48d514ccfd4ed370c4fe44d2349c404fd544fe232f940d011ea83a02eb60d2cdb3ecc235)))
(b 48
(k 0x1cc4ce2618e7ccb47f41e961fe6e91b2ce51038986a65d2b0616f8fe6a9f2248730327c7c87f1cc4f19e062ca564fa26969ba46047c1d2e0d68cc0c3bbe48fa2d2dcac1)
(k 0x123107395460a67d19c18e5b3e92e33c0c83a8a849f2e5609163fd2cdb1036092e95906518a32b2449d68998e55b04db20c65c97309171d4ac4d2c84bc74c14de0a0c2c128c8920e6649))))
(b 110
(b 84
(k 0xfe5094ecb134a3184f10fe7894641cf9495233cd4ed7)
(b 132
(k 0x48cf13f9c4a72762767f3c49b389565194e6d0a308f404fe51c9c26304a38987f3089a5d)
(k 0x27ce6c1184a32340ce7f658891fc9b1848d23ca16094727d2b40c632ac3093e89a572351954184a3418ce3c40d63f4f9423fb04cb2aca319ce21129f32c67184db1fc0328941a8cba6d)))
(b 146
(k 0x2ab043536c8d0aa15a8c5d5a42e8ae1e9be6a88644946468fe0ff2335c8d174a32a9cc1def38392a2e82aa247f81a5c0fd479fd1b3ad036582ab1d46779e68392e40db685)
(b 86
(k 0x2343d106228fa25ca332c7f47480b34aa49101418b24f99a5d)
(b 176
(k 0x1be249465d091b047328daa35c7325c2f0f49f3f94e55063a0ccb1e92e3f9b6518afb1cd552d376b9b45459666891c94df27cfe85)
(k 0xa363a86d71741ab0192a32759de214518fe399aa8cb5cdf7c8519fc9735cc13aca73551b36e0727)))))))))⟩,
⟨(b 132
(b 163
(b 96
(b 120
(k 0x45ab4512dc1f56a5b95e4116e579e22d4a330ea6958545c2b52fe7671)
(k 0x11f11d3956a759ea71cbd1927a5f95e872dc5a88f3e483334e12a65aac57e6387aac47f4f5191e2b561c1c1c6415896a5f96e1f223afcb5389d6a3))
(b 146
(k 0xb12fc8b26cad1fcb520e6698e05da2acd7e4392a58a3caf146639166d95a0eea322c45946b526d7f0d)
(k 0x162c75dcaf314c33acb72d41470d5f98657962136af6387f3156e750d67c9d62867a9b4933e4b53ae3607f51be56f3b0a36181c516b52c4af4781fd8663ab4a341c30c8b1cca362ad61af1)))
(b 161
(k 0x7f5194ee14a4c71d6b1334b34650b36c242dd5192150446d4690974c52951d8780ff0f98b6ca346ce1444dd51521839a634c458b6289672125c7f3856a111a2a67073151328b214a632bf)
(b 165
(b 110
k0
(b 119
(k 0xc7179ac3f34c9f2b49d3141fd1e7595a1493f922f14ec358fe4ba52e5559742ae76073a9c1d1921d29729d6156851c49722e264aa94628fe4e858bacb2c66264aa42b5)
(k 0x1ac4755666b851126cc705d4d98e568484e694b356aeb1071ad4a66a3a3796a4392ab1)))
(b 157
(k 0x2eb351955c2c3ae1669a324b94ec32dc20f11729263f94ea29e289827a73719eaa716941e5ecd24c2de0edd434c30adc1d3a5798a3fc6616bf)
(k 0x28ceb374c730cbf0c35597e5198e38c2cdb3a426ec36dc1c058cbd3af1619569ea1a66a325b9ba13b879e26da32bf13ac32ae160a5cb61ac514686a2ac32ddd6f5)))))
(b 137
(b 131
(b 120
(k 0x7ca8c505f30f26c932fd474747a9f280a0caf0adc2e1e7ca7c4ad0143d46639364b9268e93e5f880c75414251924d5e75030a2cf985a0242de2ad)
(b 114
(k 0x97889754706f519e2a9a8277ce52f2d44ed65808de97a820759b8e5e25acac232bb44d21809f22dc7414b7aa8c97a0a3a59a5e2b70b4bde299a030f)
(k 0x5d95b0b464e32dcf112b3d50f3bd767c9e2a325c25aef8789d9fcc7809e651897afca37892a89accb5)))
(b 151
(k 0x22b373996ec516a94833cdd2939a3a8683fce5565baf41cd4782a16589662d5567ca568698e5d841672bd2456ea3)
(b 171
(k 0x16e930959496eb13348b08f45859c4cbb28cef3155b47e56116bd668505e2af4848b8e8b7bc47548d3b05d86a6e5bd6e1ebf)
(k 0x31cf905596656a3af93ce42bf4649304bce51d5452163855c856131c7325cc554d514a5f29695e2f487a0e80cdc43e0a80ca443d394749115b3e9d57a63aade2ef))))
(b 157
(b 146
(b 108
(k 0x22c9b041d572f85b34a524c719d6c73541c74585a3211ee34664278936bf01dd2f35859be4d85d1646d80916c3)
(k 0x46d5eef2ac3d501445a6559c67e936bb354eb33423cba459fa3f87f3d4e32ac8b5790d445194843f936719b5a6bf14a558e6429164b888bd5194a49d405a6c3))
(b 125
(k 0x162bd2fd1930cfd2bc315d6a9956156359d6e330cc52bc7f9786b314952bd267ec2c13b2f75a0edb)
(b 188
(b 176
(k 0x36cb553515971aa8c9d617b012fc1d57ee327ceb30e176f2be969c733)
(k 0x1b5fa55b14eb0b3639a65797a1b47527d8a5ba24bb1016a8e9464e3316167ca748c9c68097aa29a627d195bce319d8b3b0355fac554e5a698de499d6979d2f1))
(b 195
(k 0x42c5593edf41c9510b7a9c6b109f6a8f13549d4ed534bc9f559fac51be5594e7893613a8b2b51975880a2cad465aabb1198398a789196aafc2ac9ba1a0218abf444df719aa4bdd6c7)
(b 202
(k 0x3bcd536ceb1be909de6d9f28c862c8d1930dd66aa4c3d5868c9c6a527c3fa62578ea6d98aa29aa3d4e326dbe13ac7464d59d9e2fd)
(k 0xbd2c4c72acb71743560275a3258aec759b6778f137dfa4b9aa9f2fc2fd16618c34b88cbe4f130da63c5b6ad))))))
(b 107
(b 192
(b 165
(b 96
(k 0x3d53f1515e9be491765b12d8e98387a0e9ca56569b4e520e3d5766188252a445da32aaa1e7ca567299aa3)
(k 0x7a9f23593775af42aafd4757adf334b70df3aa768ea26c726e4798655b944598e5196a2272b1bd394757ad5))
(b 151
(k 0x61274df3343a9fabba76309e289a12669eabd31c9730ce307ecdd15426aa8d9aa959f2a3)
(b 163
(k 0x15edf0af57d4363a6cd32742a2df5ea369d9e27286b519aab505b4c51d1ec1ae76728f75122c9b57a721618e9acef255a62751b17b5126c8b395be21edf4f4cd3e4e551bd41d5be63946309cae3)
(k 0x1294165a899e263a3aef078ad4c7778a9bc4df7ac1d154245055157ccd2f4b750db66a9de88854622d337d6a90be4e3))))
(b 182
(b 165
(k 0xdf554f14249f25d131ac355772b1d6cd2b43f46b3ad766fa0e89a74599566a96a186fd2d53a4bb9413b4344d7a08b6ad84ab3ad762333b3860f1d)
(k 0x28315515214b5295551d82bac8ca221538eb7d45859e2f542413aa3d7a864ecb546642276f569a162d4bd18cb5a96f526de2fd))
(b 187
(b 165
(k 0x18e6b13a63c74ad33430d665199aa592ae5)
(k 0x514e53bcf13e43bcf15e83e8e6fd30dbe3c546729b6b542ca38ea4e9a69092ae3096af51545a1678878af5be6d8415e3473e5094ace551bac97a96779ca8a9d66d90b246a5c3ce56f9f2f5))
(b 96
(k 0x72aecdf41cf9153519b671bd43adf2809ca475ea6d0e395a0a43df2788505f2bd80a6283883d1d5b4bd5738d0f46dea59)
(k 0x72d143f48a7596af12cd0b4ec6fa7626eeb3d55378a0f1b0eb4ed7a83adc5e9ea48e02122bd43de24ad093d5c6d5)))))
(b 97
(b 155
k0
(b 182
(b 163
(k 0x1e2bd2cc5990137cf15e98e8f0e55a9e2639cc147015eadcd50ad08536619465bb141bedb5e9860d6bd30d46404eb36d3b3c5761d58a9d)
(k 0x464f109da2a662328e93c972d4b727a7382870af4bb78bace905863a86a330b5584ea1a55b8d3730dd60de6fa3a4aaf5c301))
(b 131
(k 0x1f245aec276e31fceb4ccf57e9f2c5384c3)
(b 163
(k 0xa32bcc72cc28d7a638752d4f92cce5359cd1d2b4bb0f935a66c5912b70b55d9c20d67caf4cd3854662851bacb52b5869d)
(k 0x16ef91e2e1474b542c282952ed2f1757a5998e5698a8e862a8d6e06b51b14c320d6aeb)))))
(k 0x7c9be8ebf4c34ec2f4839ca3a56bac3d5475ea3a5996a3155af1176e510120d7a1ea80af63a598b33155a28dcad5)))))),
(b 114
(b 176
(b 179
(k 0x76dec4fa9276a242ad1249a167693f3b572594dc8ea06669729b9da7509bbc4f9ae9be5c8c34dc9b2e4ab9aa7f632169484bc2ce76097255a66e5)
(b 137
(k 0x19a5fc2cef5551d40c81a162bae4ed)
(b 102
(k 0x1046523c814dc8911d2e5f266a179b0b99e9062e51e669324dd0227c9b20c8f04cc33b4da27c57204331b425448ef30cb9364cd32d8ca1106498e61129f5591e08f699a57259)
(k 0x156ef2e4cd40c11e894f972173031730b39d9a7694205773972a130ccd254b172a6c16269aae067793e769827499a435b6b5))))
(b 156
(k 0x39ca93e461a92549367c97255a6a90c647f2d4dd0bf4d5194d8aa6c89ba529526cb16e9530b04d3057e6f81bedd948dd56a097303)
(b 180
(b 111
(b 86
(k 0x54b4ce94d4bf26c4a9de94b7427da694bd45553e9fa66d7a529d87d93f554a6c719)
(k 0x10b1ea8c81cbd47d2a529888465da9585d3c2784f0e441094d2438922c88c84a94becdd21d4d364fa194510f93ba32948e4b54ad8c40dbe508b1c2c9b2d5034a9533b))
(k 0xe912a9a92e7a9530b464ef1b64997e8ca0677850b6cbf3bcfe152db34cf52acef27cb533512f91de88a168e911464f55dc8942d5a1633b3b5212ac779368ca2606df))
(b 158
(k 0xeb1d42ce540c8926e86a063be0e1bf074de176324214155b7cd330606739722c6b9474e5888df2329ba0f634a4cd2e6173b02e6c6f937c173297d95660b953b8c8df81a0f33)
(b 162
(b 204
(k 0x37e3285a6a769734f13788a1a8f894d3d0d4de336313585a2237d292e4ad8ca2486861b7ccd3647f2fc892e4ab8c96ae5)
(k 0x751540fb374d8ea4489bcc51f23e895496b632cc26307434894db9458e3290a22465be8f8435731936cef8e84d95686c65112d5cb33))
(k 0x434a71538196261a32df05cc353b8ca6ae51636f8ba7292aada770b))))))
(b 146
(b 94
(k 0x217371b42268f83a328681a313a2a3d0d369e25aabc2333768986232d126cc32d6260ef57c1d03445197aa1ad70176e74dc4d298385f9fd298c8df5aa1a41d373bcbf4a50d39deab3)
(b 104
(k 0x232b92d48d2fcc315661972f518e232ef3c503609b2a110b30d192fd033c58281)
(b 109
(k 0x8ca3c6895694a050d025dda81619de285725d0ef4b9925ccdc8ca26839e239868c65292e50d444ef4491a464d72ccef23244dde78b050249)
(b 119
(k 0x2044663eb99929b8d289abe226c135c232fb4b8e66b925029b119558bda2c6d0d48aa76b34cd0252972f5)
(k 0xf10a173b04ed37caf484733d4164fe50892449eab3136559627788ca04a168a229711539cfe858ab5797e42d19234ab4dd720ab24a327f20e859128c85d44d4286a6d82e9)))))
(b 162
(b 86
(b 104
(k 0xe98590d8ca4283d0c232dfa1ad51b1195fa1677986f50e950dae3c86d924b94669634d198da348c9de20e41284136d8a5ca586a9)
(k 0x3a507234b508d50d335ca3b192e661aa683a867496a5d129a19a6838e946846ae50734cdf30e320b98c925075a9534b))
(b 76
(k 0x54c6996a648f2175435f0e96bac669cdc1552e1b67f40a165c8f2ad)
(b 206
(k 0x3b4b916a6988dba57242daea130c30dae6f8ba81085d4ec68e91d2e4c342c6a8daa446c73268da092b91b5424698e3047f54d3322285aa502ad)
(k 0x11b20ab41e5721a8f530d1907f699166dab4b5408b904fb0e1612961d4c355c96a40cdc9b97285ab4f954d8ca1))))
(b 122
(k 0x2e5bb0b41d030c7b1c6c2e4d3af9668c9639ba3713)
(b 98
(b 176
(k 0x206b505c974d7749520eb6535d6a8d877c0c5d69d7c1270734d192d5af37025d0383b44fe99)
(b 156
(k 0x1526ecdc464f974a5a9bab49934cb515a6ba32126db39cad5566f0704926507cbace4cd6b52d8341d5b504794a55b03)
(k 0x1731934ca92d440d6a6ba3254a6e3745d2d499464a94dc4b3b05ac0f5e0b5c3ebcba46ace32e7f235325488d464ef4a5072fd5a89)))
(b 82
(b 194
(b 156
(k 0x13654ba4ad1b62167f39cdb6b9be5698259c1cd3)
(k 0x699de4b9a29096673b1c56b7c2a5269c8ea11e4db0ca9464e96ba3a2321cc6c7556c2c2a61660860952739b707099549ba4d9868cc2dae6fa3b13))
(k 0x2971f4ed194347ac2caf96a4ca16f114930ce94660713))
(k 0x216f107949b0c1aef1859865ca228ea3cd30669d293478f63494e5a9a63537c4ef360df8594e63a7d1d4342529385b36c630d1b29c1866554a326e96b1307f83986f16ba6475)))))))⟩⟩,
⟨⟨(b 110
(b 132
(b 74
(k 0xbf7ca965ca32ad9d78b1b61b688d4c41cbb234ad197ca0275c9c10b519a690be4f35f8232f9519fd7275cec465722fcb934d217ca0228dd713)
(k 0x5cc9c9d1d210c4ca142bec1fcc183a26215137d942519d4eb01fe16f93f5213ed7e42c8529ce926cb544db67085d9f6391f27dc9cf55c9d661))
(b 162
(k 0x60c4c2e53ee91750734c49dd26ea3a9588358a143a4b321512249421ba8527ce2127a3ae4c34b)
(k 0x3fae4db2cca320a4790a6996ab1061518a5a8c8542d133a5055cb740e28f0853a22966508ba1e9128f90f114b90f5534ad1348cad47c3e572478b95696a8fa273330a96c1)))
(b 90
(b 117
(b 119
(b 151
(k 0xd7a2d2d35455233bc2c92a6bbcd050a5c7d766b9df011357a89caed4580a0b33)
(k 0x7e897d9cb4b4d53b35d0505db55e67792951d0f4d5be13ad749d0f4ee16f51195c8c29d8ea4493a8f91f4cd293bdaa52d2b272fb43c9535e1701))
(b 129
(k 0x1b64994658956a8be5113cce10a5aece15ca3a639de72c0535)
(b 99
(k 0x1df4b42cfb0f999b750f12737e3283898b1d0b7788cae4ef88bd50538452d72359c23a8166b7336a98e1660a465cb0104ceaaf51d632828aaccd3942d093bd0141646eb)
(k 0x3bcb35136ce142c88a16359dea0c1ceb172bb9d67787ca0277a550f415074482e5f29535d07404591f277a1e83cce4e23ebb3bc8c8779acb92c69695162d772ab4fb))))
(b 111
(b 162
(k 0x49cc33d4ab27449d7712696429564ec6449e1a21acba3a893d527a5aceafa3ea393a4a53d3d527a9a0ae3)
(b 92
(k 0x48c465469b90d569fb333a47111f809d66e9f2354e934cc33ade74b0e55195a38c143760282886a25e610dbabcd0572a4ee3)
(k 0x35cdd4b22cd309d1ce7a45b8cad3a5190e9399aa0b238a74651cd7638d150b29d3e4d5519be9f0df6190e0745911d461867375827506a5875ea2741d0e5949647571ac4435762ad46dd)))
(b 119
(b 132
(k 0xf579a9c41e02308eabb87555a5286a4ec710158885aed1e94852cd70155946e51e685a0e7d9ea10b71d4d3756d2b80a669d2024b8e679a7aeb)
(k 0x1ca73274939be448e295becd52027d95a8b3ac42d3a6d9aa9f2ac52dbe759aa951296fa167da3e10a59728ea25285b7dea216a33ec6b3cc951532ca8edf7184ccb2a3255d6b1))
(b 113
(k 0x13afb3541ccd55193a74a1e9f2ac35546dd1ca55839be49d6da2269a028c926d70613551e5593a146d52750b214e52acd71c84ea8c852b5ea405d66e82cb94eb2ac6ba3e7da75271018fb55c6b1)
(k 0x1aaaf35cab22c6991e239ea6e9d61ca39374eb195462669d9cafd1aea29cb01414f310b8fbedc6b1)))))
(b 86
(b 117
(b 144
(k 0x8fa7b453d53305cb953386a72f341d0f0aab54e54a89d8c54b465463851989a0f010e14f870c4cf34652747572fb)
(b 74
(k 0x1074050f184779665c8c4d32b4a312405cab47e61386969527412b30ae6968293a4f8eafb)
(b 104
(k 0x1010a58c4723d28cf51f21f2950b54793a1602591a54a37a9e661)
(b 174
(k 0xefa8a6a93a2283ad49b0adbbe530142c2ca66f5)
(k 0x3e52a2ea0b7341cf506b4fa562027a9f22ead52728cd35c85d72d2c3952a24828df280ae666828a5a5533202189f272a26838e440572f51e96723)))))
(b 111
(b 162
(k 0x13a8ca56711d24593e8c9ba850729396a254491c547869ea116e955d2c3ceaa7093aa98dd4746ea3b4b2728ea4f33868e9385555251937556e3)
(k 0x35448e668f9c6a58e2952ac9d1196a84ad2d863d9664e90a26d01699d2165331ac9f21a99892399569571bcc2d4a37c9e680a1612a51be4f342e327484ac046b48513415c6dd))
(k 0x30b74b32bc8b3ec22d66c32d49508b3aa3a798af28dba72830ab4d328d2a8793abf)))
(b 117
(k 0x72c1d013ac7535c3bcc23aab4953ec5c9c22327f7c87c8f4e577b4c1cb234783ed72713f9563e87ca54ef41cfb3083e43b333ec3ae02d73aad4898d552c255726ac4e029ea0e6f870a3313445f6e3)
(b 111
(k 0x71ac42e9c63595af3038e16f32ae26d72020e273699fa74a16226ab2c4fd133868c224956f3374d571a5455821556a58e31318455c9da6156491847544dd207a99c3480a5279aaa8c9d31354dc6fb)
(k 0x15657ab4b30b24a91631c757d9babf)))))),
(b 176
(b 181
(k 0x47e0284a0679d4d1912d7cca437cdb99a7f0d1759cad2a5a424067e969b737036e2e7ea8a76b5a869c92d788552445905a89286660ca950845592eb5abe9159e96c1)
(b 167
(k 0x4fd04ab2d529464aba968385ac1c4ccd69f24cf9a0a02c1)
(b 125
(k 0x9ec04f34dc3c54142d073ce1a42d0141cf31fc89609f2329753314186a0e7c9e6934a4266a1869129b92a94ad454d3747cf38082c6025947d37a589157d379995757d534dde281)
(b 195
(k 0x618812d51e9aa4aa0c04ef37519182409baa091e4cd6a49c1d29)
(k 0x4cd415c499a830d4a4dd42d253e519030d1e91a9a5213ef329cdd46454de280b04f92ea6632c89464db20c4492ab95a823e0278b7d333750355)))))
(b 156
(b 169
(b 125
(k 0x16b60974932d48142c8309f26c8f608e65992241a175510301)
(k 0x1fa4b9be4f91ec347454d56aa94656d5340a36dd32c23d3e6f8205468327dbab506b569123aaa65391e4996a2336b554a72c2858fe9b4063ac1))
(b 194
(b 92
(k 0x10b2b62a9848f2d4fd05a89696add5486ab72904923db26e9026093e4996aa335e8eb269da66ad90301)
(b 64
(k 0x971d461146aa99a9ca8e8ea969daa68127c56ad641a369daa6b9a444eefe4899aa5ab6b99f4a9adead95b2aa2ab9a84bf93ea392299)
(k 0x9d8ea9128499202908966f9fa6922a810d9518dd1aca38590e6fd9c0c156955222b5025a8c24c8fb4b)))
(b 179
(k 0x29729514cd42d5b57cf53cc23f4b4cd9a6e9465ac3409fb89761a10ead28c9faa96a2e647c89a5c363ac1)
(b 199
(b 173
(k 0x554cd0cba8a5a8da1628edd27d4649cf45a982ef17f5cd5b46cae9995756d934ce6a4ca3edf080b348756922182e14f884d1d474b)
(k 0x4852927cef28cdf3755305cb74b5476124f99a6fc6c4a67a92a02ad887254a384a3e8f27a8ea1677a02c1))
(k 0x21afd54d250fd3bdb26f9ba6698288a168ea62af86cbf4c12d51d335ea1035551d7f2d4255025ab361b2d)))))
(b 196
(b 158
(k 0x6d6fc753340c950c18ea6f6b46d2d0a9c1e669ca5a85aae5c92b5526660a6e8da5aa3)
(b 200
(k 0x1454dc4063a9bc1c4668a80a6e6d101609554059383acc2fe6181a6f1b)
(k 0x20e80d152d20337137809467ca1225103c9aceb7a6e6d1458ca06069098089651acc79a0e7099a555378088eb05f228b5528d0181d2c41e071b)))
(b 86
(b 200
(k 0x13d20493133868961830d3e497334c23f5033e6524d48f495293e603411be27ac137e064cdf28590b77a43190c5b056b99a4214b81b04c2a989ebbccd80a3707)
(k 0x40c4044a46e0f533e51959d6b0e7515fa1829f81921384974744b7c945434ef3e5394a51d40e034b2a61be83ab75512d2925666f5))
(b 76
(b 192
(b 246
(k 0x2cefd3d428d3ea99826ea12a2d0450dfa7aa03370b55592224d822b85a9b4c1244a34788fd0c593d55f408cb07)
(k 0x6d2557f20d3717f7e8fd484f340d3d405090fdb7aa707c19be9b8fd5050910955c1d034dece5510736a5ab0a32669bef5))
(b 208
(k 0x103404d7cb56957c80cdc56c1d0910750a12b3a6e3bd074de1611f0b4050d2172d0518161737139d9a3e85a42808a140483d4c1f3e55)
(k 0x272a106d05a82810947ea028fcdc6510b1f27ea0e255083d9b9ea1f2808aae7e0e39a84f5204db8b)))
(k 0x99a02869ea7ca062665959c809b26ecdcf5779034dd530f94b5194de66329025cc9559d378d840b7cc12b49559d37a59542054b46e067ea6e50602305197cd0cc377))))))⟩,
⟨(b 117
(b 82
(b 165
(b 204
(k 0x21e068fa249f35c2cc4d092c4a30f3189566ba7a6158f5cd3d25cc221d2947c9541d3d1ea6ae5)
(k 0x13777d4ca348c207734f6b20ff6148dde8f95627aef2c60f83133afade829cab9a5413ba8b96de82aaeafa6713))
(b 167
(b 204
(k 0xf413de6868fe6fd5455a4e439e64b9734f5093cd1999c1c07b7799cd4889562acb183a7a84a6a07a89184e54250f45)
(k 0xb0dfe0f454555711fa29e75357d7341455e0b1325483a225190e9a841eff3b1d4c25582cdcc3d57d1f4a9e641d35155b0a32f357e2733))
(k 0x8ed2d155151329679a728aa3e2970da289caaab9afe3d35c6199c1d09083b96969ba5e2271daba2b05)))
(b 98
(b 92
(k 0x9303cda6e1ec4ce513faaa72bb9ae72c8d2703ae2cb23e8d2388a2094510f5373087f4d49333)
(k 0xf360cdf0754b9270723c87080cee26c1ae7352064389ac0e260f469165de2c5350751d2b4495de0f3326a3cc27c049f23c6b8984cd62bba6a89a7303435194060ed7))
(b 86
(b 182
(k 0x52cf344d574cc5169651a2703081d8519a2c1d532ce91a765251d4ce2621c9528e96a9a0f01)
(b 192
(k 0x10d1c4614451315577a270114b2ca6abbac221c575dcf35845cd0e51a0f35144c303)
(k 0x1138c8c4ad0f38694581a269aa2a9e901839012e44f60281a0ee52b6de59040626311867e9790d1cb3d384ef0de4fa0ea2c0e9695)))
(b 66
(k 0x86bcf2eab965674dc59e0ed742480a6e6bace1e69a84d97164758188392b0384ccc3cd2a2970383aaf1f)
(k 0x839ad09086bce9691a5441d0172a06202a33bc95b09099a93b54e3e207452e4ef25d09a59653313d80a0682a122ce3d1d47f23d1d35e66267034f54b4bd0555e3e51)))))
(b 132
(k 0x13281a961570383a2a72ace9ba3e89ad41acc367a265893e5cc04406264b92a5c9b6f324a3950d9ea66979e60d59ea1cb1161244d62c8e24c93758c4e0214f1f4c5254360ec7)
(b 157
(k 0x1065fa04b32c4bb0b17284a2793e459766f93d37c405ca6b2b502c7254205668a84099ee544c9d40c9f2ec958089540c9d6f8206064f27c954bb0c30e5216487255134661a6f9624e97655942b9)
(b 167
(k 0x1464e94e5592ec341ccb0a2b2e1a356028a8a2c1d0128d394550528a4b9474b44d02b513e55933266a5932a9956815a93a868a5c945f2c4ab25586296954349d2ad72df)
(b 107
(k 0x22ac72ec10551c553363840a3ec732d3383882a45094cca1265076fd5426f058aa0ee52e48f8a313d94a7683ace77a96a4b1d132e5ca4aa666f97701)
(k 0xbb00e559e0e7a8143509639764dd0d42666205070a35c98e5996a67c063e9f)))))),
(b 146
(b 156
(b 82
(k 0x5ab6cdf16ab32b415b273d4ab77a16c105d5a9ae369ea4ca6e242d149c2632758d975bea690ca51524966a3)
(k 0x16a7aca546992f4893441fdae5997a51a3c0fed744aac1b72730cf526d12544db50a16c1))
(b 174
(k 0x304db3440d1b7d0d825596a9b8733052736d5b94a1aef)
(b 93
(k 0x88a3cf9121a2a6e5e824954b32f6a62bb1952539a5becef09255a8a569329b888d4d7af5)
(k 0x779fcaf2f42acfe5ab6d112865a95a5e8f4a5a8a1aad22ea6e1dec130ca598e3f8ba538ae59a6ea34094544d32232b4bed452d57a731292ce868c95e5ea4f21))))
(b 156
(b 114
(k 0xdd0474d690c2d316eafcc31565496a519020ab44bd4a32a55aef)
(b 98
(k 0x1465fc2d112d4c12aca91fc9b0a3305062ce9b1ec6b568544d6a36bbbc4b8d65a8e6559be1ae94bbce94f4fedb)
(k 0x4cb5ccd06dbbc512accd1cc8f43d390af7fca55344c9cb59aec3abe9ca9ea58aaafd4f4f4b14855a66856d12a79eaad036b04a3778896d9be59bfe8e0feef20cd106b779a2d73346ba7a66b6e6e81)))
(b 86
(b 114
(k 0x2a5da89b0ce13bc21e7f859ea53afcb52327da2654a1e6e96aab)
(b 162
(k 0xdb35d0b20c419da6ba16ff384cd)
(k 0x1beff35cb32a4f90ba1a2c126cdb4352987a965686bdedfea1166338ba6d9a6c91862ea2669a96182f943529878af19c833b4b35144a54e55b5dfe36c671e4412ac6d2bc972a55b27)))
(b 121
(k 0x64bbc7b485113849b1a4413ec136c13b4d377a428596270a8459946589a6076cce4ea3aa2a32ccad77876a4ea325cb3619c281)
(b 141
(k 0x93a04f543ca3264a92f4fb0812a49925d15618465871b5894253a5298bb4859b65891a519524d9c2ad)
(b 101
(k 0x1ea7dc2c106d37c8812f4a985d3d0f35c3b4bd2a616879af3b102669ae509a654a1f130519b542568f2648972a47f1117695a90a8cb340a1f27)
(k 0x1ec42d4264902ab0a185b45210819399215733509f6db)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x2040100100010000000000000000000000000000, 0x40000000000000004000004104004804904d0010400000000000000000000000000000) ∧
ClosedState 279 (0x400000040100102000000000000000000000000000000, 0x40000000000000000000000000004824904d2090410000000000000000000000000000)) ∧
(ClosedState 279 (0x40100180010000000000000000000000000000, 0x40000000000000000000000000024824904d2010400000000000000000000000000000) ∧
ClosedState 279 (0x10000000080040100100010000000000000000000000000000, 0x40000000000000000000000010004084904d0010404000000000000000000000000000))) ∧
((ClosedState 279 (0x4000000001000000c0100100010000000000000000000000000000, 0x40000000000000000004000104004004104d0010400000000000000000000000000000) ∧
ClosedState 279 (0x10000002040100100010000000000000000000000000000, 0x40000000000000000000000000004804904d0010400000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000000000000c0100100010000000000000000000000000000, 0x40000000000000000004000105004004104d0010400000000000000000000000000000) ∧
ClosedState 279 (0x400000040102100000000000000000000000000000000, 0x40000000000000000000000000004004104d0090410010400400000000000000000000)))) ∧
(((ClosedState 279 (0x400002040100100010000000000000000000000000000, 0x40000000000000000000000100004804904d0010400000000000000000000000000000) ∧
ClosedState 279 (0x80040100100010000000000000000000000000000, 0x40000000000000000004104104004004904d0010400000000000000000000000000000)) ∧
(ClosedState 279 (0x400000041100180000000000400000000000000000000, 0x40000000000000000000000000004004104d0010410000400000000000000000000000) ∧
ClosedState 279 (0x400000040102100010000000000000000000000000000, 0x40000000000000000000000100004824904d0010400000000000000000000000000000))) ∧
((ClosedState 279 (0x2000044100180010000000000000000000000000000, 0x40000000000000000000000000004824904d2010400000000000000000000000000000) ∧
ClosedState 279 (0x10001000080040100100010000000000000000000000000000, 0x40000000000000000000000000004084904d0010400000000000000000000000000000)) ∧
(ClosedState 279 (0x100000000000c0100100050000000000000000000000000000, 0x40000000000000004004000104005004104d0010400000000000000000000000000000) ∧
ClosedState 279 (0x10000000080040100100014000000000000000000000000000, 0x40000000000000000000000010004084904d0010400000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 196
(b 170
(b 94
(b 159
(k 0x5fd0b15154a16a74d5010748d2441a36355d7f52d839c9073453d34e06f10bba893657962b6a325a8b31fca892276aa46d6691a9a97e4d4af545a2e5)
(b 180
(k 0x2a30730ce734c24586839a73531c61bd43b52719)
(k 0x73c1cc342c39d7a9c9a685861aa4db544dd4b4f534cc740d15190e763a1688a322fcd136e3b371ceaca265a9b6698a9b95b14ccdb040587532d75a9b926b3d8e0f29)))
(b 114
(b 82
(k 0x29678952aca0e870f5539264d96a76a5454e365fc7f2a6963a96699aaf13)
(k 0x43ad423d7255a0e619cea91758f06d9728734926394b924d22328ea16a6116c831cc65030c6d723792639d04376825ae3d2a39))
(b 194
(b 82
(k 0x1195ac746091e54878aa56a69b3442dea83a2631d135a9a6d7)
(k 0x3f96a1d23c8d324391e4c33d41ecf10e8728385cb75196991a7a98e5749b52535464f561a44232cd4789aa4d866996a8e8698d4d146434ad47930d72a9))
(b 204
(b 82
(k 0x5ab04db2450139c5ab4cb30e74451936e0e4743969854b9d4542c9331d1961849c4c54a4aaba3ef13b57f1254653554b95ee351860e9a630f350756a5d)
(k 0x464e705cdddba2e552349e2639ce80b4c1cf01549922ea368cb0c8d0d160860c0d526da3664ad45aaee1ba1cae4f1395223c91a26b192e50b1945117272a228fd4d52f7))
(k 0x2849146ea63c8a28ce1c46dea0b35aebd1934d07c3a0439)))))
(b 176
(b 114
(b 228
(b 82
(k 0x49e1d574654f4dc819dadf3e475)
(b 94
(k 0x3951d29cb51fc9340cbf0a75496a3f926f7)
(k 0x498eab3a544d1942d4ea4893746c2e56a49bdc654752a512a4808a29b9525084272815ca2350e493135220fe91374b53addc7287bddce5548ba5985895c23e02b94885cc0491374ea69)))
(b 102
(k 0xe537b7cca8e89481141329ee49a3240ccc59c9b1b1b661936479061ce878e9027696a40ced335266d)
(k 0x2eaa29b20473c0481ad5191336d94b515214cd3658866bdcab4d56a3074f1333fdde3211f6736c73141b3ac49b206ab3dd376e89fb0c73aacf70e5479ee40ac60239)))
(b 194
(b 132
(b 94
(k 0xf73a4d34d4a92d58518ea10c354a024dcf431e02404a72a4b57b926cd37434d26358ff19)
(k 0x186910c33dc8f4896e3c90150ddc405226e96a2167b9fd421e5525106d126865485a26854ad48f50c6a2e8c32d42d3dc859ee8c93447a324d952126f75a8d44d96a8099a8c976f681))
(b 228
(k 0x2069ec36f8fe913a4d32d4f713d7bc75195c41a5523c8c263926084b340899488eacd122bb9ee5a9925490b244d32d4d28cae45dc818096a2cd19445214c9d2102cd124610739ad9a8caa5eee5)
(b 180
(k 0x90aab0b2d535465712ee6ea6a8c96ab9)
(b 204
(k 0x11d0a97ba16cd5851908166a3ab09328ce6c152f7289324687240a3b7f1ba80afeb3a4249a92b8a6a8ea32910f75455227af748602595498ca6ae5)
(k 0x66aae212648147519202839d2574937ba329104dbdc8f24cef2fcb155d194c81aaa4b5408a2e5)))))
(b 94
(k 0x1192343ddba5aa028c90254ddc6b96a4d9ee2870730cb7374f748d9c0ff0325d027b9013dcb5465ae54d5c39d074796a74a528c861aa5512ccbf2c5190b6a45525aa02404b559a32a8b35eee5)
(b 204
(b 82
(k 0x1ee5ab954f5dce9066aa5ee96a16618f730e023b63357)
(b 146
(k 0x8cb048f3bce7515074a434a02335522e9225bd578caa2f7)
(k 0x55b74e923d0b30cf718b60a367b986a9ddc1269e698ba28840dd335039c0ca240cd734ad4f7b385b5ee8c946ae2337b042b51fc7baa6eea10c38c836aada6838ed2e4d34751ec9)))
(k 0x6909b4788dddda68ca44a10da648a272ad42d51950bdc6196a36a3681)))))
(b 180
(b 194
(k 0x17ab941cdb4c4e74851d464f709f546baa1a6a54ae27aa323a4a92f42a526990a9b4a7a5ea04a1668e90e4a108d52d26248ba81136548fe8ca65ae3a63b0b)
(b 114
(k 0x40c5c9ea59cdd464f581a2a8742c16b03376f610b6ed9d7f53d191c85cd05ea9524a7ca9e94a168ca3f070b69b6b15a94142dba2e6321737742deadf)
(b 94
(k 0x10b4fca10b5a19a6469ee37cf923522549eb67)
(k 0x206839d3670397496a83b251920428777204b5c397b085ae6e644b74391fd6d4d6ce5d0b550952288c28f9025fd8720f4f545355bd3f5dd92284a90911c952dd42c7ccd45db3d2cf5))))
(b 182
(b 114
(k 0x40c3de42b920493474e542cf5177206025aa22859ea951ea2a6c324dca3f9ba5a903072222e58581a7a6d88f8583d683034dd622e4c33048126e32df)
(b 194
(b 171
(k 0x23dbe7bd54e9474405864898e5c91a748fe7b9bacd093a497319)
(k 0x242b908cd24f7514b099a8cc85ca699b7070f7395592e5069e86f906c3a48e53dc61ae4df4851d94859a22e5474b934440972f72d5621cb492e63301))
(b 94
(k 0x85a0e8c8a97ba442060211180b0d8752cbf34521839d28c82d59ab3344af465eee5)
(k 0x83b94b7514405ca85a32f7047ba4d36e986bd8204fb030b9a2c045c957196485ee0eb5485293a43de071911e0732a6a7293dd8681c05cb4b))))
(k 0x8cd5c37e3290a0ebd)))))
(b 176
(b 114
(b 82
(k 0x16a4db6cbf23ce939cb140481962dd04db74c348a06df3644d854b0c3989e2e97e44bdce71f68acdd4e30c5d535072fd26cd)
(b 94
(k 0x733091e379b23f97e094df1fcd235041a6dee4997e58861962df24cbf479340e67bb35366e96a5d0a96184a49ecd42cef37d366e96265)
(b 70
(b 102
(k 0x439164191ea71fcab1645393606a8f25c8b6196a55b94419ce1f74152e5285a6eb9)
(k 0xef36cbf05fa3c5d448df2e4cd48a6c7502ab94b9175423a861b9cb109b7395658894f12cd230108f8d842d62df174832252259b7440dbe5c90604b1b44966b5))
(b 226
(k 0x2d5011cc551847f17239cb94d82c5be571fe02162df1345d6ea443f87f42d2d7886eaaca12d4aa75194a5a020b99ee5dba157011ca24728a25c8f644842498c22c942a9)
(k 0x268fe809ba588b13aa4426cca619ee3a97e890b5bd87d832752e4aa59841a9c61549ba0b180b7ccd53c2e69edd4897e51)))))
(b 94
(b 194
(b 132
(k 0x1011fcd934cef26cbf2d4dd14e80936639ba5a8e73dcfe8f1a2a11ce0e6c3859223f97e11e83b95eecd)
(b 108
(k 0x1627ba451d2d4c310161b34194bb5499a1ee6541cc34d9620d69eb0cb18096ae5)
(k 0x19a61174790c51d27cdf3c41fd3ed3085a3c1ad6185b0dca3dc0e6e561c2c8166a12a90d126ccd839de3c5ee0d680a3c5d26d8691)))
(b 170
(k 0x1512cd0126273a53072bc1fe52d315298922b19e294892b95668d9a6f7)
(b 146
(k 0x41e169696b293a447ce954a022fca98396a8f4341ad365a8cd39cbf5792e4885db9d1f2d56613d4951ed13b4e91294789aabb3552f7)
(k 0x54b0cf72fcdd2d434cfe4d9ee1eed14049b2d5ae46a84699ee1ba54c1c8d26cc33dece91))))
(b 194
(b 82
(k 0x6bb9cbf344ef334544cd47a026e8baf7182be8ba13654d44dd6b81aaa4cd59ba419b296d9ca41a4268a226f96277ad439602548552cca92459a4a50126c8f2a5aec3)
(b 70
(b 90
(k 0x3757268bdcdf36cef2c4475ce778779622f4f44920d7266b4c55972134c71d536789661728f5494ac3)
(k 0x5aa34b30598aab925c751e442a130c6193e4748f0c347b354e6f87b94423dee61884d31ce85a53635caa430d9a25b715a5290d6749ef0b47992e5))
(b 226
(k 0x1d42d4422d5ae96a16a12cc6503dbdcca6996aa930c08f7b885523fa5a2ea0224d01619e46e8f680aa2202ef3dc7bca4e76983dc2c85957013dd8691)
(k 0x1e434dce589ee27d8691184e92d42d5ae6495e5c96634c8d3c893334c327cb9047a7cf246b9c23cf2329ef0b5482d4c2a12dc8b2bc4f9e4b30e73dd1ea8850bbce72ac932c5a61549b61a474a51))))
(b 204
(b 109
(k 0x61094becd246a12a92cc54966891744904a71e5d1086daa4b32e45fdf72928903394ef2e4d74a4d2a1066d25ee819b64995730e52589de81)
(b 119
(k 0x40a241732966a7a84a44728849a49f41d22308f20b38fb949135d030108f1c8a2308f68490913d4792e45b95292e4d24d51f55cfb4a502a9)
(b 129
(k 0x1551a2ea84793750911a5592658a5224cb12ac5d4a5ba9107ba4ece535297da12a9)
(b 149
(k 0x34a7ea1234fb2043ed121cec125c7dae50350cd439df27ba168f9313dd0b7daae94aa4dd)
(k 0x39e6a6ea5367424425526691a334732c4e7809722ee91204a96e8f12e283a526caa473c04b90214891240b751ef7)))))
(k 0xa7c04c91e4894241cee2b51fcdd2fc405223c912509b25fb4c5c8fe6e87b4953141a16739362e54942db24988126d7ef7042dba91284e52271e21250a4489324e535cd22cd0307)))))
(b 170
(b 169
(k 0x61b4ce72cc0d1a8c6cdd3d6c646e9e3abe4bd0db1764a9ca66948e7455294e5519b881aacbf30ce75e89b37468aa48d093549ba46a45014cbc4183017384caa4af304bd8fa22e5)
(b 159
(k 0xad9eddc8faa294b163aa6b0b24a3748746d033367a1b2915d89ac6da2f1152a8a9680a6ae5)
(k 0x235a31d1b278a6e36cb1ae4d9395f65f9babd2164dc932e4f15498e282fb7a9ca1ce94b953731cf18096ac306dbc66e8fa361f2db3c511a58152c398ae4e71cef97d976d3)))
(b 180
(b 114
(k 0x3ec4f6067787d2257753df6b9485070b977a430b0ef7d8b3c0cef2c4f5b1a1630827d29448c303bb8dd3d69edf1073760685a9ef1)
(b 162
(k 0x8116e5dcf54494248975631f2b98225730d0892a61b77bface8fd2c2a50211a812dc8959cf52631f65ec64c4893d4f9bb8a963d771b626a069ead)
(b 122
(k 0xdd4fc073033e48d1851fb1891186ef4b53d07)
(k 0x69569071ee83ab52d30cf51f2549ea99b1907a79e23e58726c991fca90ef37e0685ab6ee9111a569ba5a8a2548ba2b47f26d432d4a90a1c0ece5a986eed782ea7e7ba0f7378907174d32d69ea1))))
(b 156
k0
(b 182
(b 146
(b 114
(k 0x14b80b64c13dd0d40cbf080b0586589ee5ac1c1530b4a4f56182ac2d62df)
(b 94
(k 0xa5a0562910859ce0e81a02a5abd33040a52c3839be49852d1e6c8c212a52c33dcbb27e1686a06a922242cb5039ca50b83c053161a1a4d826d9b077ba065f8feb3)
(b 104
(k 0x10748902c32029e9625591e5cc2cbf40cf7)
(b 204
(k 0x8f03e16c33a50307bdb60eb5434123077b8252392e94a9110b47aa4b12525281256729154a96ca058701)
(k 0x5560966811a4612e4689ee216f5154f723d7720586910f78596a80880e948103bdef4a40c2d86a9)))))
(b 171
(k 0x2b5babbaf6a19ea80a9e913a42a4ad619d2a19ea7bbecc91be1282a67b7bbba9659891040b0d32a92347f25cb90ad48b744095a5cc06c7370892e963224f57daee2c6dd2ad932cd0152dbebd)
(k 0x6d9eefb405034a459d22449922eb3ebb8694c5291d5779ba9e22244bed215eae5071f6489864c966080b4ec7319bb1c4dd7249962689b61872927ced485113460e58c29729b088158a02bd32606df)))
(b 162
(b 194
(b 146
(b 82
(k 0x1113a454a22489824ba4259b0cad0c9c065286a96bda426b92f07)
(k 0x47ca4faa985b0cf73a43aa42bd234b5107444f53dd0d475226494a5a91a51047c450d474f72b522083619cf11023d8688e965290a3a68af70b4355269))
(b 206
(k 0x172f54750b41cad3a4b506bc45ea619d29a8c32f4ad35e1681)
(b 216
(k 0xc737c17256a0f31b0b0a7b97a5a9d31523d3d3350d054b0cad2f4b18a819a396191e56902a994a030b054a34f51de73a7cdf2ff6a37d0294a031d)
(k 0x1110b588c75074850d35c80982c9af66bc2c808ea669116f9024a57b3d50127cbf8e830d526135cad3d5012f6178b))))
(k 0x11123a98dfca14056741ce513153e2212954dfe1aad11d3961a5aace80a9e83af4f5))
(k 0x6faf50739477a3a73972869cb37)))))))),
(b 82
(b 147
(b 167
(b 208
(k 0x18ae5275132b4899ca9d95a1cb214f5393bd154ecff43264214ea59a26dd04f4ff453e4ea4f55147d39496ee609662a28589824d44b39db2c5471a8aa26a2b0ab68a730551b0a4b27)
(b 200
(k 0x85bba76939837d504e514256a96cd9ca9dc6d2f24e49cc1314ab238ad9096628e77610475094e74a7a599865887098d6d0e14f4c7774555b45)
(b 204
(k 0x156cf44c1133899ea14f6df354ec2858262b74bb9828d8b79da26314b162d792db3da2b2c1df3d46ac2584c128d4b27)
(k 0x2dea8abe93cbcafa5e93a7a4cc6cad28a2dcb7abf4546cc15cd965164f332364c9ba133515cd614d49d38a4f3b))))
(b 104
(b 146
(k 0x11b0c1a5a373511d3f9f3431438eaa727286b7a8a9eac29b8c528cc1072b3186a701)
(b 186
(k 0x61dc4e12ed2554cb8a82b0865e3641a9d0d45)
(k 0x1452ccc51018e9d47c8f94768692a6e80a8b8b2ec476029a9f29d10bb89961d89ec6d334e5263e60a5da8b772a29eb2eb0a4a1828db2e122a28d5ae6ef1)))
(b 146
(b 165
(k 0xef3d8d69eac288acc44566bb11154e7ab093d4dd4352682b10b19b81251ea0d4d66c3062cdf06b784ce0cc59d84949ca131696146b3294ef314713a6a6ab)
(k 0x7155962c52141ed515991b43264315563e47f5ad3b59cd4a51567ca269ea4a52d4b27))
(b 181
(b 103
(k 0x11f3c42e30189b757350ce915380aa325121a1a9292a4ef938454e72a1a3693a663073952d339ba76ef)
(k 0x9ec4d253e432d3e5f9264b93a529822149920c7b0ec971acf95b84796ca4b2cc158a8b410a4afdf3212b2122cba9a6ea2aa2e1))
(b 132
(k 0x13d9db0c7b084b0e2674aacf111a13754d3a52b0c6b44447a12ab80aecbf0a9c8576598f6f9)
(b 195
(b 155
(k 0x60c95614dc59962b09266b1624f9667b166c3033b3e02a6982ab)
(k 0xdd2ecc35853d29280ae260cf1b0a229e8f6585534f586a0c4ccba26a1ac29eba4fb0b7aae02a8926b08c3c06828294a2ad413ecf14f57725))
(k 0x13b0c57894a7ca92a1e6d4549c425e299a36a18a1a364ea2d043c50a629662a8e24693aa2a861c64f53)))))))
(b 155
(b 117
(b 104
(k 0x5191e5b2acb4a2aa89f28e851dc5e252d330a32db146193a166726c4dde2989c70524e06d27c9e66b79811ad11585412ade32f0d6699e262a063f96a23ca14d8c555a02e5)
(b 144
(k 0xd73927483314b309b529571d02da8c9b2ad4ae5)
(b 74
(k 0x2ad472dc9b13a9f4bca52cc4ccc534d2f93a2625d3331677034748191252966e5)
(b 54
(k 0x28c9da62a095693ce52f2671d0809ad42e51279da965998a49d5157e6703)
(k 0x72cf53351c4ce72788c2a3a768e9cb3740c5b94a14a6b26d1e55852c0c83245465980f60655a94c5142551b4b35ad2c51d6e7494a4796655899c0c97474e52cc59aac9d5a8a13949120d4635)))))
(b 167
(k 0xc555ad43153393c3443526559ba419366196e9ea5c628fe2dd3d4ba671527608586e5d3d938a18d886b3d755451b99b2c149b4aa2b58dac22771b54d4b3967a394a5ae6b0943274be1ad3)
(b 137
(k 0x19e7293a3acb2ed150ada09365ba8e8eac28abc4ab156859968aa5c4de7a8a91d8596a5192e0ce5b25e72c50b74d95a55a3b01)
(k 0x48b3c4dd9ebaaa2cb27444e6ea338d1b2225f9767193680a3a619c22c2a1c9d0b395394ed1d4c4446da9d9c298a3a80cdd6315))))
(b 143
(b 167
(b 123
(k 0x266ad21521315134ec56a4e9dc6c990b14296a5394a48836cbd434ed1b4c8a8ccc5fc6d112455b45)
(k 0x15a5f92e4cb151b4cd691332356293826e8a99d451b20d275ab7c25f514d85ab14ad418525375150d2714342b1562d3))
(k 0x33543295c66596e6999e6290b0738ab149126293b4c8da4e86b2d5afb))
(b 167
(b 141
(b 107
(k 0x4cc296668da426596649314210c25b94290a8a4896662d2c282cb369664e96a8da6415733afa42a9a3646889dbd1b1734ea2753a88a08c74556d2f46d962968d54d152964e85)
(b 123
(k 0x266c12cc54e8a2bf6f99a4293ab614589a42aae5e968da762a6b5306e6a10835a96709)
(k 0xb384ad426e1266933265451c4c521416d6a4c90b414994a2ccc518d065cc373745cd6a6e98ca520c20ee7279caac55966106c125cab2156aa3)))
(b 137
(k 0xc6ad4ab2648515acb2fd1513960b1407f8eaad963392e1f51b3e43b19d4721)
(k 0x5a551315632552490afc8725c30506a4a4255a8c5396a5192e98a7acb0a55f818583274d424e9d568b6ced275656b21518a9c9c23a4fbe8d63ea7b332cd3b0abb99f3211263f94e559374565ba515)))
(b 137
(b 123
(k 0x50444e830125cc53e454df7311acab0c57ca029cc449da6e56a5e8da127ca3a14784bc51f4c45fbe6a721)
(k 0x788ea338fe8e8e69398a88afd011f2789823058a5d8732ccdf484ad38c4dde290a8cc108360a6ec558c2c97))
(k 0x444b12ad49504c110b619e25a9667ca3e1317ca7acb051a155665a02a5a8a61c2df627285b2d453c4e344582e945432df61377ac8471a3e7aa030b49562df))))))
(b 100
(b 147
(b 110
(k 0x1034ea267152d5b21443d939d8c209374b0485998858991442a0a99a765993b09360843b059661206cf2ce964e871899651f1f28fa4a82846b3d6f0ad6591eb09627098696fb)
(b 117
(k 0x30b2c8d1c42b5966ea6a11eef3e6a27da3e6b1d277a4b111257790f2b5f28fa12ab1629a8d6113272849d46855ab5ba0ce891a4752447d6584ccd69152c5b25cb3274e303)
(b 103
(b 74
(k 0x2669118966631dd13085449149d0252450a5993a59)
(b 90
(k 0x1018491ed71963aabe3f9ba93a7646ac46510161a1e5698c89a4e0d685658ce4686b30ca32b4c659)
(k 0x34a3c851dc8d1094292e729263b91a59075188a2728fe35c756ea642f8ee9392728c9d3189e7c9966ea2431827c0cfb4050a6e91a699aea1)))
(k 0x6bb0d113ec65aa2469f64964e72884b2c6b166c3444a380d4c33d1a44932187532251180835ec33b49d333ece29d))))
(b 137
(b 183
(k 0x146f9030ac5eb3723ab740c20e06206852b48f1cc91659035192eab)
(b 192
(k 0x48aad0d2dc7365a7331404df28c5585251f534dd96a893751a2a0c2ad24582ef097659465f92226cbf24c3ea8c9760a2b03)
(k 0x1394dd9651bbd0d40cdf09cb7e0677aac60a161833949d152adde5b9ae157394559f81a5c042ac66ed7889de51a3b01)))
(b 117
(b 155
(b 192
(k 0x8f58926b71dc9b28ce32b4479c4f91f424e718a2599e9f238a24cb94b5c5675cd2f93abea1146498526983a91)
(k 0x505034552f08987a06728406a73d52d2f44cb36f49c34e4e4ba0208f1296482a968987d6c13b0f9d9c61cacf0e3244b3274ed1da5a0b47))
(k 0xf9444d337c22546658fe3b926389a65689b0614d512a30d7a29f2b981acc2891d47d053509fc9b99b2dd30342d01))
(b 132
(k 0x13b0128cab2843ee1acb23cf9)
(b 107
(k 0x853849d2dc7d89908369816d6a854c9eaab49c9990a659664cadca381a169bb7d010b76582ca74b78aa0208f488fea89c6cb454d3274af28e66ef)
(k 0x56b850b4e4bf0c3224a17797e7c9966f96e3ecdf4550b1f6cb38dc29f))))))
(b 94
(b 147
(b 91
(k 0xb71f4a11ace123cf91642a659b693d3e51e70a82cb11e5047f42c915b8da6ba222a6b32447535d56dd)
(b 181
(b 103
(k 0x3bcf93a477c048f091a9966dd28e137779f26d16525659334ddba84a3e47d33809ae39)
(k 0x162b72fce15148f1df011fc0cf4147b741d56265cb20f6b1384371acef504da8f846ddf4106da0a7a7b3851ecb))
(b 190
(k 0x55c0d0f35c40d1b3955f369ae8d16247a3636a6e2adaecb03ac3d5613a06dd)
(b 199
(b 46
(k 0x13735bc53346ca5a361f3533c53744d45a89768d0ab819d25d8e69e91ecb1e2559be33a2651b7489ab6a2ac227397396a701)
(k 0x99dbc92a128986bb953b9bc051b153a4b2e103a49ad565db2c5996237c914ec975598a51976dd))
(k 0x2db032668d956ef35c9ca06569ae23cef55946dd394525561573b44e7288ae2568ab23dcb01)))))
(b 137
(b 103
(k 0x12e276b537d47031fc733c5010f125d2f1dc7f4043924e728ebbc4751e978e6085b99ac7f25a127c8fa40d26cb)
(k 0x2d562ef2fd0b0fe77926589be4b8ad2c4505665fa235324d965aa3d03087a673165c3443d7e8ea42819226f92e0b30f2442cd051f51c6d40c81a4296a171d6596ab7))
(b 132
(k 0xa390c0d0b0ab81b2c8f38cd32fcb1)
(b 107
(b 155
(k 0x4e4d30b578ab298a7649c551d404808735a9364995e97a3a71836adcab4bd1b15639ad59733)
(k 0x70a825796a4d9468ac0cf523e788a8934b30a9a1682ab45428d6a8aa669d22aafa86999971b81a16df38d01))
(k 0xb8cbe7a98a8680a3aef5042bdde8a92eb4a8a9c9be156ef37d1b518e13bd9703)))))
(b 88
(b 109
(k 0xcb090aacdd509a66f81ad42a332c8360a2a5b8ab3049d3e5630303ac0d6ee10b18a850e1ea12768a93b819e3830369456e568c24e95678d1d82ef)
(b 91
(b 110
(k 0xcf5bca59ce4e81fc82e72c50a5910b1f3142a95a4893a38a4262840d1b10b9d0afb)
(k 0x184c51b4af2ac23cda4e9f66b8b20c2e7384ef56b3cb1058c44e1699765183c5ceab3ed5a8fa443149d3695a8684898ae73a46d3bcdf34cb1558a8ade819642a2ef39e1e819b44ebec74b5d82a1))
(b 181
(b 147
(k 0xd6a10a15f906589c29d01accf415691e77b04a386d23c51b890a358a8c0d410e4af48460ca27b314ce0bf9ec0d2117ee1a2adc1f64a7cada478b7314d7a1a268fa129b95eab)
(k 0x42adcab2fd0b3a42c5be16f2140cab6eb2c52d627cb8426dba5888f60956ef))
(b 190
(k 0x479b4389f69d38cab060954b2ad032d5afb44872cf2c4d70bf73851c0cef32d825884ec0cad7d90339daea1)
(k 0x50d4b54c9f2c4304593ecd7578a322556122e75d8e734d629d0ab739ae162ab4895e1ac3c68e6747cd751582ad14b7d9ba6085790ae72c606156e72c4852ed2213a7152d3e0e72ca455ab7)))))
(b 110
(b 109
(k 0x10332c8313d86a929c9069b77b040b68532ccf3060688865ccc49906c1779f6b1)
(b 91
(k 0x1033bccb07f6592262b7419ead214b2859228fb9c9ca062c84dbbce7478f6c11ce1beb14299670a3a82a6618acb1537c84eba503a1a3e92b9d5afb)
(b 181
(k 0x18373a068ad0d373c56b44d530a1c9ccea2d1d0547c3053698a06a8a427097e82a8a1519ed7d0f2e33747dcf3306ed4d5afb)
(b 199
(k 0x5792271274b112416339479a737047aadce244774048711d6282a1420dce659562dab432c8321c8f739ba4d8f5214dd32d6223cbf1ecb132d824b)
(k 0x1334dbbcfb0cb42a72b10cb338fe60922dd08f9c86fc0d0a9b95ae7)))))
(b 98
(b 117
(b 155
(k 0x10fc5d0d1304ec3e86a9a7678a0b8310f97a6e91abe3892654d3b48d6b6f49c2d66e4493e8e8506aabbab38b4dd6f87a7733)
(k 0xa0b2ca337cd32d4266df5a95a28333879a70323c518e256a3a12d1e06b38a8d37106a9a66ad23e82e7))
(b 103
(k 0xcb56b74af34ca313350d37a09de47a3a375033e4e93bc8f14725a9b9c32c9d7396293042a8cdf34e06889deb5)
(k 0xef085a997ee727d0d40caf2d4d72c421e4b0c68e95392a1ead7396a3bd031be77ccd0139cd73ed629d)))
(b 90
(k 0x1cec324c9b0d73eaaca709240441a09c24de3a4987db85c6b1)
(b 86
(k 0x2fc136b577b04cb39ce10cb28dba73823d9680b7432d26e7558ef4f51d23cb50cb8ea665abe582ad)
(k 0xb18fa14b551cd7083534153b1dee34cd370ef60956819ce479261def59993a1c3677d96b50d83415475bc2a84b530cdbee86a3a66b7aa6932c84bb049323cc2ad)))))))))⟩,
⟨(b 178
(b 94
(b 156
(k 0x40a0cc31df3746cb71016e9f2122f96f9ae122f935d1e11d80a44d75bc6435d6e51a365992235cb78091ae91ba26eaf478dd3bd6e8d848a368f224e511a288c2b77c9d30f)
(b 161
(b 180
(k 0x1971d48c206a3309ce1352165ba4f508f488c21433fdfcb55cc61234f59d8ada76492cd130f)
(b 110
(k 0x13b196a583aa1a8e819851320687912898ce6d21e91a8636b161fe260268cf26251b67646a44308899746d21e0ea86613f9ead7)
(k 0x121065ba4fe399222ecb55984655ee51fcb520c1fd5e53b5d1f4514b1948fbb8e60c2b532c6d4492d52d33244a31ce264cd2352cb51cdcb29)))
(b 165
(k 0xc2cb29c2531940c735169699b7cb30df59a3a87a664ba24d70912cce96384661eb73347340dbe539af3b066b7d666b833566df1ccd729e6e1be9135d6f13)
(k 0x87b1c3bd1d42ccd3754587843d2272c2d192cd156fbd4e944c0916fd2e324ed332cdd2374e906e994b5a5a66df31e52087a8a618cb7ce944cd75b8e90bfcee1e74abe65b7d158dc0d09))))
(b 149
(b 161
(b 90
(b 123
(k 0x94a36a32ccb6aac558c244a94b91ce87a425c9121ce7f44c4d2264a8f)
(k 0xc12eacc8f124a10f155a3423d461fcb928d560c68b28d6923cb94448d05c95506498f6478ff3560c642ac83204ba5ba522ad4701))
(b 86
(k 0x2d4db1353fa0246841c0d6a14b19234b520cbf87b041cea4e5d4324c8d2fd824788b2d556b900f4fe5d558a12ac2ea948f2e6961cb4b46cb39191b304b723e1ecb)
(b 98
(k 0x10f5a96f4b62d1b21e3f8c246ced5f040d7dae2e966103033351d2cc1b6bed7a5a671308b55aa69487f037b0836cfd3394a3d0f6594b12651b2cb91847f13394ad582e5)
(k 0x1973b2acdf1015394a78b043c4ba30a8e41a8c1662678acc32cfe28a7f32d3360865b7d154b52150d46e5030a8d02458da46adcb9))))
(b 165
(b 156
(k 0x13777b04d74e52913741aaa1193f975ae51a04b7)
(k 0xb9304b3244609429b841a84ab2357251cec4ba1e9d99a5984dd374b4a4ab50d225cb7c0ba2497d72638a5ae51220d6e9b8cb37cb329ca3305022acc11fc8931cb70c79caaa6bcdd2313))
(b 156
k0
(b 167
(b 174
(k 0x8dd144d05ca6745cb8dfa1a2450ac25596f3b2c22329ad2d7356d4360a76e5)
(b 204
(b 146
(k 0xdb3fd152928cc7184912e45358e5ca6a102b526cc72246f1fe8ac1)
(k 0x182182cb514972d4a16f94e5c984609be5ba329a94e5c9433b059a28fe5b98e0ff452e4c7489bb130b5608fe4b86ea5d29244c12866e997456f8c72ad7289))
(k 0x5a9569d8baa98a1a4465a3a1fd7263a263773133409724892e1666f8fe812dc912e68abb84d5833325c609226f9734572a375f)))
(k 0xb9adc4d05172e46c6525a5a868931d5f0d750a665cb0e232a12245c86fe5c898ca469713)))))
(b 109
(b 86
(b 174
(b 161
(k 0x2dc250b9544cb55a5a7896e49286b31846d0ef4759659c6c88996a1ae29aa3a297754cd438c8b723414e4e99ab6a19068d98692c1)
(k 0x728092a160d14af1fc6d25dbe6e9669dc0c172c193a768ea865bade78a36ef))
(b 184
(k 0xc19398e88bbc578e6418c23f8ce6587f09529652c172824a7e3d18553039ddca2b3106516928891199b045c6ee77ad288a42144495fd3b186931b5cbe4e1)
(k 0x3e450c7b1906fc66068081733b3056f248c25bc651b7cdcc092b980a220185824bd15298c8e6df2e60625278c6545484b903d6096633972210f140d458c99a0d6ab2357239925f34b)))
(b 82
(b 161
(k 0xe51ca65916599477335c35d16399be266e53c582908f151d7c306325999a45946284a36b832cff1922ca372d2c0ff276ba263092d28a39b05cb23)
(k 0x8e9c30129cdf39461c07a30d16334b5cd5346dbf03))
(b 98
(b 161
(b 174
(k 0x7f2aca346cb71840cb3fa8b2724ade1fc835bcc28db04b3)
(k 0x99b94fe51d7cb918465aa2b4a42808e66f9665187d2ac7f23d734b0fe39a6680a428d99a599460ab252aca32cc4a4fe9fa36599cd7323))
(k 0xc79ea3292b051337c514db6085cb7c182b92498f2714560b961e89c0ce1424fb))
(k 0x24f03234f935ca73c46d))))
(b 119
(b 90
(k 0x85bbcc7424fb07f63c05033844669618c9b20497466067388ab348f465ea7889b515290feab43e02df)
(k 0x1fe4e7ac0cfb39cd73841fccd539c228ab36f98251a17013bc28a31916cd1fc8f6f9c2639de1de9b1fce73c5013858289))
(b 99
(b 90
(k 0x20249b74c748ce113b4a50b23d154661e889ce91840c6537809e2df0f16f8a117cb923c836089dc6cb90ba7a91a2a996c10c22a9728db7d019188d32cb72acdd154134933197230c6e1ef9)
(k 0x37c1beab46d193060691a2a89a126382a8c37f06d60b952d40cd70ad985825fd778dade72c3df27da84f118e24ec71fd1951c94892a5a323099696a42e540df29b9e26ea0281))
(b 161
(k 0x6d0c1289561fd1b42d6f305452dc6d2355e89254690495ca366b8691cc6d11d779fd6f46c8d60a848ca1604ce522596738a2c85be639725bccb2dd1d4d4c76087acecb95dc32d5e8931e3691)
(k 0x919d846d5eada25376ea32939ca2328ea248ea767898e9173a22f504bc2e7aa69ca1e2912e4e52863a92a5aef)))))))
(b 196
(b 109
(b 82
(b 146
(k 0x51c0cef36c28e2aa99f29abdcf5)
(k 0x1de7b8a32cca93c4ff7ca7280a0c086a96098e1b87a2d8b24b8f93fcb1465094dcce3ac74a2a2a538a925dbe6594632df2106c125d4519ccb63c0c3e64e8498e9b9ead7))
(b 146
(k 0x15639be465972518a3474f954912f73d4ef)
(b 98
(k 0x3063a808a297cdd81a6e93b7cf735c89020dc2c1819be51a02c7039a246165887956399b461608d71d546f907d1744923c7510903234ef3e65e3088dc64b3a12f74dd011019bc3c59bfcd2b9)
(b 122
(k 0x25c6d206a320c3e556b307c91469558ae4691eb9)
(k 0x1372dc89175031242071bbb96e041bdd72a937e6e3e51b08d449fe6fb0415df2b74dc24ac15c9e21828959df25bbde8e610a70c11a572f930cdb2ecdd2648f40ce15498f09)))))
(b 94
(b 146
(k 0x87be4bb3a40979ac748d5d9d2f7)
(k 0x6faa4cb374c725c31cdf878c76bac68dcdc3a5f2539be9b98e811266391e7b94ea10a320df25992e43d8e81a3b090f75d9262dd193c4973e5be4787ac3d01204b723d8e91))
(b 89
(b 90
(k 0x1ad52f70694b9de85b74e731cdf0a96099618ecb374f50e4a918e6987be4e9)
(k 0xf17b87a54d1d0283324a137c305426f9929ba16152499428cb04bb7b9d31d0a96e9de7b824952a17c9e27ac3c0e51a34a6e24842448dd2a4df4641a55224be4e950ae4234cb7c9727a88eaed52e5))
(b 99
(b 121
(k 0x79404305f274a349b4dcf50ff469967aa0281)
(b 161
(k 0x50a3421e8d8d9520ef0f5b83ba4502df1275b91a508a391a37aa5013d4b77b819d1a37906f73fd02a71063096e25f0f2e5420ee1f2ac8d0ba834252214ed720d02c1)
(k 0xde3bae42a62a50a02a77bb0429cb99a9368cba4749fe8a9e25ca4a2848181b7ce5)))
(k 0x1bc9746cbb0c760a6c2452e879fe40b7440a6e94a3301081609568c9ba4da023c96e37cf13e5014899c49e06779d2102df809ca7b837c0d014d4e52eca7384ef549eac3)))))
(b 214
(b 146
(b 159
(k 0x12e571192e64a5da1e15189a3d495553754a6ae905496aa393a1e21e90a8e4648851ad4a943c731b46919c9924666f9)
(k 0x1dec70a291f194ddf691a1e78b7c48d6a4caa612794a432351be4549e287a06e9))
(b 141
(b 167
(k 0x1bae93fc519564c9364b8fab530c3c51374a327f932929878907325ca95a992879864c91c20626879226193295)
(k 0x11f19404c346c993a50f3c411f19245721934946c95047d6e92914861e40932f90b7324ea9ba8e8d850a3ca95ca1eff))
(b 121
(k 0x3063a879228f40ce139d01091879ce80a8d2d05cbbcb3374f9404a35088eb84f9404a335d0264ad4c31165196687a06789222e5033fd0f3c58273891cdd0f44e02e9)
(b 161
(b 111
(k 0x106a12445f21d82648dea319c0d2494a8513ed52182831247d1d41251a7350ad44a8d2468f284824ef7609547946c3491a4950854b05228f)
(k 0x4cad411d47a9cb57b9b6a9244248da6e9ee49b2c548a747493c3c732451e07aa12a56ac10a160922182812850f3a48f0be4391e913a8a3c84f149c3aa130f405033254ea3))
(k 0x3a4c140cdd081748f73050193a62116b52648f3063aa7064c756a479221acbb23c51b24a774a12f11de23ca9245ee7aa06142f72a48f244f53fdba808a9163479e2f737503405d2b9)))))
(b 187
(b 184
(b 161
(k 0xe565a3254a027ad3d3f09120553518b92056b2713f525461829fae56a749eb772647b854b04b3484cb5a9be489d2266df3d53f4854747)
(k 0x6e94e1631572926bba8a89982f73fc43dea74b1d0b37c3a58e9ba4f01))
(b 202
(k 0x7bbe53731cc34b4dd37d19232639e2749ba7b811eb98d9e2f73a5f34b0e97898e7a9bf0f0b560a62519721473314ea92cc18512b97c8a931c4556a519926391ee9060ad5065197265be5e2ff)
(b 190
(k 0x63bfcc343c3e5fe87a3ce526e729ea7ca6431dfe5ca6e879ca3fdf2789eab5)
(k 0x859f6f73a53f47cb3aee5492240c4cf108f245ef2706ec9dee639be729d33726e9ca0698a167c8a7ad4a35c9e2ff2ce9b9ca789ea8492299))))
(b 115
(k 0x132f7454b929ca319643ccb1ccff4648b47927304f5394cb46546f901cd12ff47b74c30b950936a899272a6e246f940cf18c9bae9)
(b 205
(b 202
(b 88
(k 0xa93c4b91823c4f937d52729968f2447c9be649ca63a6e3e4c737d223a52337cff40a8c309126083c5074b3fd025b87cc6cff2dc811fedf21287bc53739552b50657c91e7296e99)
(b 61
(k 0x1197bba4f949ccb3d46f9f23e4df549e2659ea63a8c5b94a4792a30841ae4f937ce55488b25cc13bc46df2cb4487bd2d3748cf93d48e9f26fbfd02b5)
(k 0x1d31b08f48c3cfb30c994dc2056a1e31b54932ff3d474a3a92a8a6e8a4c6d3f4cdf29b9caf7)))
(b 184
(k 0x87a4ef94853f3d4f74dd0915d7c9eae507b9f327325375a986729ea1f3274dd09394913d51e510f993a129b9ea48851be4f539d2172851c9d0916ae54dd1a810f772a1299)
(b 94
(k 0x226f73948142491)
(b 164
(k 0x44ca909baa626448ea6b9a5090b55c9666b94652d1a7addcf10b58e9f2859be3a966519e281)
(k 0x17307cc6d272ebdd2d1425de26999e27d8f793922409868fa121ee7dd9d1f424d34b0ef7d9d2849ea44cb9395ef37)))))
(b 232
(b 184
(k 0x1474dcf53e50916a639be74b947ba8e849ea55061a39de80a134b0bb7298e809f2d7)
(k 0x3c6134b47c205e29b9727c9beff145819f20ea6d23ad77fa26789ca4ccbc2e5133966e749e21e2f74c88935d4f25ef144dff53))
(k 0x46e1eff44a4e3aa26b1a3c64a6e40a8cf1264e51fe1530f8d9ce559ca5b9229ba321022ab041e2c153a4e6f9727daa4e547846636f93c440bfd37518f131cdf3953347)))))))),
(b 103
(b 114
(b 141
(k 0x136478caa91d48f9f24d87f1d562818b250a443fa3a9a93680a6e4dd110fea993648a231fbd87f2e552047c0563491333abe44ceaa94c0dea7d0fa196754794e23cf940dea5493681)
(b 169
(k 0x1cf0132cf9384b52bc7cb6cf1083788fe1fd4e70a02d3)
(k 0x32cf908fdae3a96b4c106b96991e7c9cf2136cf31ce7981fe42cb7496a40cf932cf52a5011fc0fa8f2d8ba349225390632ae5a6871965aa02a3)))
(b 90
(b 141
(k 0x9bba4d3234f50fa74892c38e923d0b474a32ec9b9bc7c47e02a39ea5fd4fa59672323e0d3615bdca3ab0e8ba8e50a3a23cd139d299bc3c90a3aa389b23cb12363eff)
(b 129
(k 0x247291ac8d3d50f2465191a879d44851e7f119475fe8fa0294a1e1768d3d5019bbc420295b7aa69b99a24687dd642b9)
(k 0x87c05cae7474949fe519b6f92e4f3186cd035a17615bc932059680a6e2033726ea2a031758d5148c58d96ba9670f4cdca080a3ede69080a3cd73727ca323572e9)))
(b 102
(k 0x103a5a66ff3c4a30df4beef0f18352d23a39128114b2e52d7ca1609a1f0921e669260ce6b204a16fa1208f129a48d19573370b5839861b6b528cdf918df2eccd06f9f469d2a6eb530e1ee5)
(b 82
(b 108
(k 0x186a711772872e928cff1d2619fe7f066b2df2809ca519b61caa723dbeb5)
(k 0xf934cdf0ce729126b99a3a8f13966e6d206729ae6f8ea8b1073bd6a07b17175d2619b6296f11d45d09235c0da61cabb3a5ae7f02d4d6f11fcda1b4b5405ca8590740c6d1d5bea3))
(b 98
(k 0xd23d3fb44f14cd6a669ae10f0c9fdd2cb0e93f9e21d24987a12919feb903aa191a6b8df22cda1ac6d234d721cfed30f934d6a0d6cb2e5d280887c0dbea3)
(b 170
k0
(b 122
(k 0x4cd12af34cf10a2ba61e8f8d2789feb928c3fd0f4491a519b4112cb345d24f94e7f844ae50124ca73956ab3)
(k 0x57972659e2490d3879b43d64687acc1cef93351e20eaf32cb91fc8b48d015a82a28f2db2c1259691a96618ba7f16f4a61eb374b94ff))))))))
(b 89
(b 194
(b 156
(b 181
(k 0x87a32df404b934ce70e1a2a2a9e8b0e4d7b90acc405c28ccb47ac2c101a5a171f4f6c237d3d5c848c3da2738d32f5c363)
(k 0x1c266a7b154850709ebd5325e943171be729731942c4b632b699a0af28f42d937cc79eac29ac3c8ba8eb1a168c8d9334df87d242cd32468f24b5ea85996bf23e48a16a3a2e8c851a2f077299681))
(b 111
(b 108
(k 0x4a8e424a844d0e96599a6f872911011c8fe7aa5e79)
(b 216
(k 0xdf404e93450b4bc0f301648495ea96524df475231f1d29e888b7cef3a6921e57e0b163a44a1464a98ec3c3ce7b09)
(k 0x32d5e4da44a12a454a162a4792851742cd642e128e88acf5493a51942d0918f1d488942a28a97a6b42e3e18e912f449524a342cbf87a3b7b07f42d522e92a3e9ca27ae95250b46439475094891b4b)))
(b 146
(b 102
(k 0x969670f0fcb1a3e369225987a22a46468caa59aca5a4681)
(b 82
(k 0xb30cb59c856352d150a332e3e0e44945d670139d23)
(b 90
(k 0x19661c049ea8a80a97174b511455230cb4853d749de6199a688d30f0e78b9212cd1152c8b3461f1d)
(k 0x59c3d2a490b1abc9b1fcd67391743cdf36a3a0e747e026b2543932d2f2fc41dbef50c72e92a26ccb05f66b9cd70f59a64a321eb3a9673a022fc4939d2a3a8fabd))))
(b 141
(b 181
(k 0xcb3cc3d1f52c7acb4e14650113d879cea5a021618f9530fbd9c30b08f9624d1ac93b08cb2a5a22a50f31d01455194d9ce70d8c7aaae549c28caf6045ac6c31f809ceb3)
(b 82
(k 0x12347c456028ba1668d540ea914d9663f9a61371f3fd52cd)
(k 0xe1335211d42a5325e84665a51878599961897a991a44f4daa9668ea13d8ba328fd1c455214db3522509ac19aa98aa023aa8aa58232912568f6342e1e59aa349)))
(b 121
(k 0x1ea65a12791fc81092a332426cd6408ef3d5a63f877c3d0134ce74259691067289421d2cb3bc5d30c634896a64902b3)
(k 0x1ced31fcd12cc43db2748932f47f07949a0e5d8fe68aa4a11d4b366a0265c2c91))))))
(b 187
(b 174
(b 170
(k 0xd941cd1)
(b 146
(k 0xa977d3d6156c101c2d45d276c7c32ca3748a36c972ba99a14b5c9a375475bf191be5e91659946469521756f9a2b0bd447d7265987014d4d65fe3a196e722cb928ced2357f3d)
(k 0x7ab1d4f5bd492e41bf758f9d277a667898f77474492b6bba845ca3e8c9ea091d2bd51f2a5be97af4749365aa02091bdb7e329791ac9)))
(b 164
(k 0xc951c3c68e5c942bbdbd09242a7a12549eb9359c64a8e54922b39477aa13330bd8cace8e94254afe8f8a94668f4b)
(b 184
(k 0x2060f6f2f4c95fd7742d1f395091018faaebf9195453d406136320e37cb98ca0251d097accc34d478ca3e80a16bfaaf4b)
(k 0x1570b38ca0e54a66e52854759c29d52599a7090cb10132e32749da909731f4cdcab3a8e50d2c1bef58ca428aa161e280a42d92e4e120e8ca02df3a4d38f8b1be5014cd0b2e612bd))))
(b 208
(b 164
(k 0x11f4251d284476ce84848d9e3f4b4543265e8fa42ab90954acc88a3a50992a8a2aabbc4173819aaaa769be7a98f33)
(b 114
(k 0x1558ba0ef552ce511d2e50f09384e913342ce5a0a0222edf404e5838c7b94a928cb942e971f)
(b 204
(k 0xb3b68d75093d4490248aa246c5c0b340b0d1780a166f97269952b3c7c34d9609161c96025a91a8e883b94b94755309)
(k 0x83a4449206e6c99af17167094cd1f072c063e7883d5e29132ce508b6392620ef93a4fe69b5c7ca7a72880ba68673a3eb38b85496699c1e1299))))
(b 170
(k 0x266d959c769ce8098f4b385510c37298e99c1c48df253a3a8c98e5ca1ed11235c9ce63a0e7c9e624687be5a26ca333d)
(b 178
(b 158
(k 0x1226b92448c8d0b1b41b49157c3cb92cc32e3aaa972bd)
(k 0x1961d2345c997252f4e540549172a886bba50f37d9672a021d2cb46cf487b16449cb19172728e543cda91883a64916b84c912e943d192056743))
(b 174
(b 146
(k 0x6bd0d33454a8a666fc642a5165c8809537f5de661977f8e87ab1cd12a48d404d6133434657f3d)
(k 0x1194f444ddcdf1257f61c65a3280a867aaf431f3d4c87ca651918ec7a5e769b26fcf70ebba847fa325a9d29a93663a868091ac9))
(k 0xbd7aa929ea872f464284f559afe489927293d3d4b34551d54476ac6599aea5c668f230abd463a88a324888ecbe662672f64a2a4f5154cd251be65a6a7ac74325bea5c668eff)))))))
(b 82
(b 194
(b 146
(b 99
(k 0x74c8437d52308da232d931e431f48ce73d452d8e8a89ea32df32cc308c9aec6599763fb663f010b5a8a3e27ad941e2a90a32f1)
(k 0x1770122cb54b461484e71fcf11b42d62e58986cb01eb6e2a6fa5a3f8da7a9e2a9058c04cd8388cb64c724cf52a586539d206b61a6493254f52a5453c56ab3))
(b 125
(k 0xa932c8a84a8f46d5e8f22d566485a6a71d45ab1c0e69932cd31fc95589015392650853c1cd35483fcda990f43fa0e8aaf536df0b57fa028aa324d99616a95244a926d7af1)
(b 181
(k 0x69a9e5a37e168aa3e3a4d34b4b51ee4c48a126d9fe8fd2c6597a2a56a638df424e14bd1969d8c176cb31cb56f94eb308ca44db2a53258d7a53996166672f4db32d6ab9961464db385a6f1)
(k 0xa331cb32a447db28589b4653d5544f63eaa9feb1aec20f7b80a46a39ea8cac5be61858b4ce92ccc325a6c9be74996a34058e91))))
(b 201
(b 164
(k 0x37d191b61bebd2ce8e84ad48d55c106db5396a61aa437e8eab9b2f5)
(b 184
(k 0xb584b94c30f4c71ea84b4c7a92abd0a972869bce134b0a97294e6f9ea8b98f331225e94e749865a906b3136548e52a56a2e91ad7)
(k 0x17b2d41e5ef50b335d6a11972acc83b5cdf34d333c437d666bbd5320e5659ae619a78ba5853a243e5be6cbd57b17186152e532cc718ed3a5892e1d1934c6d4cc16ae5659a6365534b4c88ea9d7b09)))
(b 164
(k 0x1330a5b4e3251a2a90be50931d930a39ca3a6da3248952f142cf5)
(b 184
(k 0x22af9a3a16abacd093942ff2d84a02abd8c838df8caa2809ea63ccc72a8e83a3e63a6abfa1680aaf4b)
(k 0x7abc5070b1dfe0f0935cef16a41d1923218e8c96ad93a4df32e02e58f94299aeeabd2c1076fcbdea1d28c99a53b7cf18f93384a96bd)))))
(b 75
(b 194
(b 170
(k 0x101519665ab1c9316a51ae4d3)
(b 115
(k 0x31d623fa329928cd32850b2e4a7)
(b 71
(b 94
(b 146
(k 0x11537d626d9ce68ac34903bb1e2aef4b428d8e122c72d4cb589666d8db53cf420f1f6ca7a799966dc6416b3d8aa0e80a82cd)
(k 0x9e9de8c9a6912d4a7115465be7091558d1978a7d0b13d6ca2a859195249127c9b6f8a3234b529c9b32cb363c3c26e0e9aa023fa8296907639a65996acd))
(b 114
(k 0x25472d934ccb39c27d62499225c880a7d36df384455264a8d23a96acd)
(k 0x2347904653e5d8e5b2739b663a44a105cc05924551911f5ca1eb152cbb4894ed3334a9072984fa50972468df19c832e5526399ab5)))
(b 203
(b 125
(k 0x1368baa294a330113d6da025c96a69c3c5460e80a6b0b0995491a80a325a9a715)
(k 0x6fac4bb5562a80a44365366d9be13699539a228cc72d5625db942d602a284db7ce134cef3462ab942c13301639b668883c7c859733d455b2133012d4a92ec952851926dbf0f))
(k 0x1bf1742c919feb946452e2ee5)))))
(b 114
(k 0x1454b50b3e50159c47d727894e859f34b11566c843d5b28fa2a87cbc27a6b42db67c94e659ce699c30721e1ea9932d192d47d2547f35b1643cf599942df)
(b 94
(b 170
(k 0x20e6d966e559c83946c724d0b29cd3)
(k 0xc735c7d674cc5fe467aa3e1bf1f87a334755c3c6aea106cc063e99a5a157a5c664655d615256d4f4f5076bbc65d1a7b7756c9ea928cdbc81a92539b220f316697e4b5494d5012fccb9edfe1ee5))
(b 109
(k 0x7c9fea943d1f14b9184655277e952f878bae559c28edf87a46729da5c966978d2c914b8c9e21cb2f87a847fa1f09)
(k 0x3e47286fa12393954b55c1b2a952a9747286461b2917fa5e27ad91e437e02c93b4c70b91adb263a452f2861ea3246449fe8f91964a5eabace48d0f50a12d3)))))
(b 114
(b 141
(k 0x1f54e2027aac4db28cee990d6872e4751fc1d6463b89f3f8f62c5ea95)
(k 0xd69f1fc3fbe4a32a48707f3b4e94d9b24587aa02d95195210f0f39d0141ca32a53ee50c3808ed36d3642dea39cdb28d52a70d629c9f52d0e548a95181cc3d2f3d52303987d2d2ab9))
(b 94
(k 0x152a737c52e3e87a321bf0f9b984f52cc2a50b539467ca6659c24769b6202a731c43e3291985333d50906b80a127a9b54629cdf1dd0909f35926cd5486c99b0f2a4f542566e5)
(k 0x2025c9970f72b0caf17479072b64b927d86425a66f86ca1220ae43661ea5a8e8393ee551aa430e0299a120f2d32ce1e7f8da46858e03230df4058f5fc730f51d2f424ff23546c9)))))))⟩⟩,
⟨⟨(b 114
(b 82
(b 153
(k 0x849b4335ef2141d4b109a59ba96a3625b1b8185fa9cb179a5c4a65a14e298d906a929701)
(b 167
(k 0x98d4d1d4652923283ccc37d3383c6c19d4e328d6cb83fac4b21fd932d)
(b 125
(k 0x90c25334b4e7236f91ce9ba6660c05291293589e7ca4a3f98278a0e1b5635ecb35fc592667a4652541e66f714e3f8b2328ea26c9339cba8092129d0d52cd926483278931fd2af3)
(k 0x242df3c44db053306fcdcdd788c123dee1633380886ccd0146d212a5f2182f18487ba9c4d94ec137de71d))))
(b 91
(b 76
(k 0x3dc1a6092136a84190e49bbc450ade7ba6f33)
(b 72
(k 0x39c509f2c132d2137c4d66683c0c3051e41922f713daba42ed)
(k 0x11b3dc7307f1cc720f6c108f398c6390a4aa5c9421730d3dca220c7f1ccf708f39b04b2951342c99a769ee728e681a6426ce67c9da269ee0729b1658241a44a9)))
(b 109
(b 76
(k 0x12441164514342ae4f1cdee9fa5a4b8da8080d4de66a1)
(b 92
(k 0x597b85ca3cf72492e609ec374ba478a24f8724c9066b0832e93223d0d289827f)
(k 0x399068f14e6d25c1fc6a41894a0c872e87f335033b50120cdaa122c2b88322dee1966d20d1e047bdcd63fb350337ce699)))
(b 181
(b 76
(k 0x39c23d564f9837b22ca720c0aea127c97bd90655156509b45892af1182869ee50a6f33)
(b 90
(k 0x2e4f708b39d2966a364b95c1cee566962259be8f0b16f97235aac1de7f4d92a166e5464ab25cd6c1)
(b 92
(k 0x39729945d164672e49722c39d4e2c97260873a9cc12e4927b0b98d9ee831078d8a247a1a508b27b9327f)
(k 0x26cc12ac55a0d1b08f5594e419b41ad1e3f87213c6b4199460ac699a361684b23cc11ec8b368609ac7b2e46d236832ea8420dee248f645841a9c7b22cca3f8439944d13d5f9626d1a51e99))))
(b 199
(b 76
(k 0x254a1146259428f3748b20c478ba78a7c97)
(k 0x10121a83827e02cd10625a3c9ab05ca5740c047c05ca39284f9609ba0871cb060616628a549b19c9705893e39399ce4792e9910147aa48b669ac21c5d4887b1452a45952418cab9))
(b 64
(k 0x1ca8b1cc7b29c539725192e459032e4fe60a5475156658fe6e9ee8d826dee5c9241fd36509cd9a1ace51fd82910b91ac3cce67f4d86ebdd063a97b41c7bacd0346d4353)
(k 0x32c04833b503164a10f361835a6c8f609be91047bdd4275)))))))
(b 94
(b 90
(b 159
(k 0x359869728c9b2c4295aedd13d3f84f6033b41dca24e3abb0e610268db58741cd6081659acda0734792eb32e8c63c81771d41cd6b34cc813449acd)
(k 0x4652d0b261c3424d9d8741d0919a20986bf88e9347323cd130ece41ced84c6c1be6d7f89a68adce5078b7d1b35dfe79878cb57b4cccb8389aa92aec1d33081729ae52b0e0337))
(b 146
(b 159
(k 0x1fc53892a33cd0722c3faba519969091e0fe8f25ca776b5c478a723c771ad8628d514cd760cced20d9aa903fad48f6193d4952147576505074951d4a44f5766b0ba409fd9ab3)
(k 0xed94cb45ed496194686c0521))
(b 98
(b 132
(k 0x25cda5ac6d010733696f07464242ff36cdc3e56a799da4394628db24d9621b59a3c94ef7)
(k 0x10325ced11b81a8c8b33424c5d659e424c675193e6684b4750727ccd3dc67659b44650717636475eeaba02b3))
(b 170
(k 0x11b1969b9b5292c67b81fdeecd8da0676aa440dda1db314a52120dee80a3ab3)
(k 0x1e425124406c6bf8fe8d9eea912d3f8a49fe028da6690952d71292dc5981a428086b832b7165ee02132cda3c9becd3c4a312483080952969fca31a8a3328ba11f0740440426cd3751936b5e6e81)))))
(b 109
(b 82
(b 54
(k 0x65bdd3725c4ce0e1427f2c65a8dc0c29d6650a6ecd0f7aba0290a36304a39987f29d5725e96ed10150839bde6e90b5c52dee938c1436661cd4b2c4a332e02e5)
(b 72
(k 0x24ca120d3325d570ffaba6e751be80a5a86c0c3dc428091624ca117596cd1ee50a0293a0e8489dd5d1b49d4b2e93b4a5feed25208f7ba4e5d5baeecb8f73fd21405421ef5d4066ed7)
(b 108
(k 0x9329c8f294ff1421dd297691e358a72859a142556b9062033d2848f20d291adca0834bb95212c8d49521250826334732c9ae2a73d494f75751d465514a527729e25d)
(b 102
(k 0x4dc2d0837f9ca4d1fced0740aea14a5da8ea12a58931fd9a9b8a123c5f1fc6b729e224c6b28c7f4ddae1dae5285094dd0635)
(b 60
(k 0x23a76a6e9720e81a6ea30c1508c13b4d71fd2e5594e41829dca731dcbb20cab1fd46351da658a380a36789b69089eb94833b52e16f274ddae5d)
(k 0xa3051a84ea278d4290e4691442d12e5392611e9772a365d))))))
(b 98
(b 72
(k 0x7fab9664f126a928c40d96769ee51982730229d44247a5c127331cd965198226e935484665b033dd214cced4b95c549666088f6594701)
(b 54
(k 0x1725d28c73023d668d8e65d164d73dd847f1724b91e2e4e60e6b9144fed1)
(b 60
(k 0x41c0b97ba03536890e20e6e692543999651aae0ea41a36214ba4220c7323c7746d725d)
(k 0x114fea915cc11cc609462027f41c6728c4a7546c9517421c7f20c6a4a4c123c8346c24b5341d1b109ccbab3))))
(k 0x7fb5cf11564e7503de52658ea3f925374a94a768b2518dac908458d099b8b209ace08f96d2d374a533729fe043034dd1d3b435424daa9)))
(b 119
(b 82
(b 153
(k 0x60aaf4b49d354b44f6a6659630146c72a06848e579aae12298a134b4b55749e7a970e57ba12939fea9028dcb3b7b9fe9a8928da1a8399333)
(b 165
(k 0x9eb7d0328ca92cc14ee754956588a732cb159b348329e3cca99b982d72969ba4e091479823f8d42e95428e964913d4c46b1fc6a938bab3a9a660b4a3d675332d3729e6ae5)
(k 0x12e999cf0703695327244d72cd9aff4243fa526faa68da1a25d8f031554798212ea49ceaeb960e6ca1a23c25d4e3fc95074359af7)))
(b 90
(b 64
(k 0xd67b9244d92e76859a6d9a7327cbb0d6799beab0e64a8fe5d8be2982ce02e527cd6c10b37baa2519966f9da3cd7220f530dd0d4d5ce2a6e53246d49d371e6739929bcd6028f)
(b 54
(k 0x26ab91ac751015c8720a8eb412ac4d51e35a96a51040fec1839eed1)
(b 44
(b 208
(k 0x49473145291a4ab13572896969763f896b9cd294b04134d6108a5288fe3a99225ae54d52939d09324d28f)
(k 0xf6498ea528bec12ac41cd63abdc3261a26b0141d0d609da2ecd12948f7be94172f749a12648d21eee54254b6f))
(k 0x3cd094d50708f25c0452bdc0da393a88252876b05534352923d373dc9aff))))
(k 0x105414dd53344a5938d28483dede478d5410e7478f64b8fe6508f968da998fe769a5caa90ed519264a8a234966528dac9)))
(b 99
(b 82
(b 164
(k 0x31c5760f032cc8326a90a524a636809524ed771b666ed1214d5ba929f2769511cd19609274cd51485b2d7)
(b 169
(k 0x26b270e754c73464a9939e3034cd3720c232c131ca74f64e9bb5c4f64e64a66ed15380a76769414f64e5050d4c454dee47cf519a5a6ee5)
(k 0x81bb4df4ccbb364d739537484ef424f109eb64dd305256b9017284c67ab2a326ea133b27a8c95272ca5daf7)))
(b 90
(b 46
(k 0xf91766e9da39bdc9f3c50331cdf4dd010dd306e28c9b65d873d558e498a5ca51b4cddaff093c6872b04bbb28da4185db94b11d483a9a6a1cb534d4f74353346d37a0860d75a307)
(k 0x374c13441758294a3668be4bb07723d82174931d4876ea1a80976f72aaa8a06b29351353320d4b1754a24a3be35262dcc123da307))
(k 0x498421074799519729a27faa45d1243dd2a41a06769662c94a36842c91ca3aa06258f208f29dee819b53749873bdc30526ed5451b1f283c0cbaa1)))
(b 89
(b 164
(b 90
(k 0xcb0c72e6a63a9822e5413049a4b1665598e5d98276a04305aea89ba41972167554846d3c4d746dce94974609be76a94bd89eddd29a5a028da6e1d4b932e671d)
(b 98
(k 0x474925d2a4ed0f33306595cba2cacc750ea689264f860ccd1b8e91d24dda9f9b43f88a3c83c9fcea5984b9ced14052124cdad7)
(k 0x13732c3cb24652cca51a42ccb21ce60cdd9a5ddda4182496ea726d252a4b36b99281)))
(b 159
(b 90
(b 127
(k 0x2ed4d25c7301b676398d552cd1214fcf95c97725)
(k 0x358eacb305192c40da87549564196239374b91824b0c14d9664181aaa449659628106b659baa507395d36558c63997641873a5c736588ca52cd20d725d))
(b 82
(k 0xcd15479124ed0e5248f22a8769b4bac11ca334e5304ed22c831aaa4336a62426d1fca91e67619aa732e4a26cab1fced2eb5c125ca1fc5f976e53b46a1ca571b48335ced3c4bab3)
(k 0x1b552658f25ca4e849665102ec4a69a98da609dae50b94a8f2c911d5c94a41926368cd32cc11d4ed20c24ae4ba06d124362eb34f9097348922e997251cda2a1)))
(b 90
(k 0x2a2cb0b1809967698239072992551349205758accc126cab1aa0426f0165a5a769be60a94545ca659da6f9825d07360996999bed1)
(k 0x1da5bb2c2139473a02669be999da4b4e7405331fd82a10d1304cb6b9ca6f9da12d9ba4ad7202e53b4df4b820dcb5346ced49d668102059b092846a9b85db9dcaa9))))
(b 164
(b 90
(k 0x136c12c4b92ec3598e6e98239d65504db4652e5c9765d19a609da7b9723996e93166368d64996237c9a81035999665d982a50f74f4b73269690a6e809374a636182bb2e4cb2c6671d)
(b 82
(k 0x7f22c4d182790db4d9da459b4369da1aaa42854e358fe49976bfacc127373696650952d7)
(k 0x9f1d4b93045d1945925c4935c692cca50972e4ba998ea0fe3c9d4496b87ba365d1656654897464cb24cdb2a4daa1)))
(b 90
(k 0x1adf22e92ac121d25464832acb934420d724d956dd2c45063a3189a4b8423c9720b328ae4c120da2284ab26c7f2eb34474d6789260cb9ec752e27952bb)
(b 82
(k 0x60a4cb31e4a935cdd3341b5763f9ae27a4a398e5598d62eca74748335d522c8d425d9a5b8aa49976658b73c85925d665d0e54a9364b8c139c971ccdb2c54e49)
(k 0x8484db04bb72aa45994e5cb24cd0b9928972e5f20baa776a0e1fcb32e4790da599759aa1)))))))))),
(b 146
(b 102
(b 127
(b 94
(k 0x40cdc5b1fc6542d530a99acca228fe408fa4691354d3342c9a8f27630a0e4994e09a8f3fa16f7)
(b 82
(k 0x2bee922610a16c3234b508f849ec1835f53c6a07faf8d5ae5a8821e8c1135739de8ca168f106c60be9c8d44d295195b4ef42e9707)
(k 0x1372d57757c6715ce91ec6507b4250761abe32b04848f68391323491afa16f7109bb89a44a264891a2c884ccd4b485371c80ce96650342b8fa26a448d086be8f)))
(b 119
(b 171
(k 0x14b53d21524ed4d5093dca1e2c60a3e94aae899946faba5da0e90cdc5b60eba9ae9086b58c34b34d789a9684d4c89a9ea69ae3da52a5a1281)
(k 0x25ae7102969da1ac6f23ced4652924def1337cef073a951e55a42609ee768c15a8c14986bcb515485450f46fa2a9688276d8c306a62dd2d0307))
(b 147
(k 0x21d2110222d113e45742d1ebb2e4df15789a0e439761e91341ce92b4bb206c64d5574350920e438f649a3a86d7e96c1)
(k 0x5cba4d94f4b541cbb176484216ab479325a9031316b072ed9a49bdcdf1566f982499025a972ef))))
(b 109
(k 0x9937da277a5cbd2bc4c92e3fa0e2655e5d97af72127b98649a520abb4c1d0d55dde5eb047b8fe768925598286824bdcc137d3743632304f94454b4e5deb9)
(b 158
(k 0xef0c11261aad444c301eab5828121a9905cbbc99869454e4734860e88a44444bf30e5e77a426f836623634860ebd)
(b 95
(b 114
(k 0x226f70654f91e2125f6192a8c877a847d4648f60b9c85a4297832d455f09576942558987383b3442d86df)
(b 117
(b 82
(k 0x4e43bd1e42d8745464f70859775223cadb18611ecc323e96e72bf33)
(k 0xa8c4d07107a5d0c249db191ce187133bcdf3461699894c4c7b7b9a958d4b24e0e911a20ab1342cd10e783a265d749ee107a8d2d5aa1))
(b 111
(k 0xefa8a16e9244c34241228f89bdcdf)
(k 0x514b1aa6a2a44ab22c0bf4cc4dee286c38585dbdd2e8684093250c4d2f3bcd13f85dc850b45d1544509434c7364ef34522d71d2739a2309921de8f3dd334c95aaf))))
(b 88
(k 0x8c95b2f1840e751688c2589be993242655e91204249226f954335565f81ad22ad31caf264cd7392f5c90726473244ab205a2d7)
(b 81
(b 179
(k 0x25d21334f715a4c99abf0f72ac7b60b9c479ee99a424cb44285825ea52479ee4f5a2b9)
(b 200
(k 0x11509f7491e669bf0b344991561396ba3da22ac2070ea5a3dce94a4307068b5d1e5ca162e95a64aae8a932f7)
(k 0x5e9730b434cd3a423d82559722c30d2edd266932e737c26ee754d4b4860ed114968a1a9e972609d2f7)))
(k 0x23c2e59a589eebd30c2e51e9134481030b0d5a3e92a5c9021ef133bc24dd2b941c7bb4542c1)))))))
(b 176
(b 132
(b 170
(k 0x2d55f464d11ee91194c308f948ca0d35d195ee55aa424c7b6d91e73a3285876aa5194d45a9529aa9cc74058681)
(b 98
(k 0xb90e747abe8c9d2172cd405577b9b6126f739da67f0b97ba6c2ee89478ae5b8d31a902a91721a2f724ce729cef26d013651e6d98e07f5cbbcf7699548c9ee6d8834a572b5)
(b 178
(k 0x48b450b4649b3750130cb50559fd1e4da325a94aaba04b9)
(b 194
(k 0x3c94408f499a6308d4a2a90f749986479ce668f22098e990aeb0e024649926d269108f809365a8619bab1c2d192d49ea3247bdd260bf3f892f73050136c47a02a7c2d4e81)
(k 0xa943499374b5465012027b9527ca5291)))))
(b 216
(b 114
(b 60
(k 0x8f85b7c8720c931d4589365c8fe912d44f94e4d885c650d4996a7b893434b53dd72951b6539ee8c9ba738ea859f23f90b6f9de81)
(k 0x53b6d192c4ab204f7066a249e3992a2482e52aa737cca309029b0816d9de5cad4399be408c24495636cea0b35f22572dd022d1e2534839dbe778779a55f5c894ca49902a9))
(b 90
(k 0x24d0b2e48d34c2666e24ebea94fc61a0e7ca17353dc53e161ce7bddcc334e7ea4a13190b13bd723d9327b9a21827b2949f31cd13dcab2058701)
(b 122
(k 0x162d33dcdb2bc125a64493661834d7d6a2d51ab9)
(k 0x152cd1eeb5265190df13e4c906478fe6f87323c655caa4f72882cd4ecd37ca940cdc36cc176a02186b92ac1e57218a3c619da81195520b3afa4c7f31cd139d3309))))
(b 108
(b 90
(k 0x7b986b92165c91e4c8afae5ee5e9fc07f7497572449be9b0ae8e98e358fe449827b87b08f25b0c4945d730111e5290930c6a269320a2b92666ea9)
(b 230
(k 0x2d4795c94454def090a9478ce2e9321deb95aa843dd26779ce9485d1959a8b97e810f766906589be7c926bd)
(b 62
(k 0x4ca248f2f4b50bd8097e7b99284c742f5627bbb423c7f5084a8d2a13256ab9)
(k 0xb92d4414240e53eaf912bd3b42aa326e8fe5aa045284dd26a1224c955e3a84820d0b80a9ca931d9a103577681e4aaa13257221))))
(b 204
(b 90
(k 0x36c8930cc734c1870b3beaa8cb7cf71528e982469027b8c376a2e930a9af51d424d20c1b8cfd3b3deee94877c051926d0d4a44a5528c9daf7af91a4051926cc32362eb9)
(b 230
(k 0x76bdc5a9a646a0255d520f22ed7d3540572a11829a9da374b97bc2453a4273912949de6f85f963114a5da2be9522572bd)
(b 62
(k 0x2f4a936c499526896a848f2409ee63b3437d091e4a9af8205b693ab8f72d4bd2a501bbc741b6bd3dd266fbb4188c2648f2153349d2551847b1e449119419de94ad45d5085519469285532257ab9)
(k 0x17780af41b6a75e8f21035754b340935ee5ebec5992202bd1e4a9bbc740f255234491754284992b905566aee64a3e0aa81174892557a153770aa8123479266139b))))
(b 252
(b 90
(k 0x54d728bc05213dd09172a8aba909ef3717a2029f466ee348509a5ee8b96f3f)
(b 114
(k 0x39a78e72e67e8e9daaba54a90ed4a69e9ba048ba9eb7902aba6e75)
(k 0x66c2d09053b059a7698e3f9be814fd172dc5aa3a479ee768cd3b5a609fa3dd22155d0145c9baaea8aee8bb4c45cea94ad572a1)))
(b 90
(k 0x17f61c4d519c3834ae60294aef4f45cbba2e5cd0c30e02499beb4a5a172bd34cd130e8b5f0aaddf36af9a2a1aa76f1ce4d9ee5e9be18658ae50b8087bae4c337e333f)
(b 98
(k 0x29c24d7a69952cd0f769bb4c719b8c936a1a021066f24c5d69885c655f4d5010697b9a33f3b51e1df174a56ab9)
(k 0xbfc24768203771867f9b57d2abd45c752dc496be5f824db745404a914e54c2d21669be10b84a32c32c5292fdda81))))))))
(b 171
(b 102
(b 170
(k 0x13561b44ad53cb9)
(b 194
(k 0xad77984bb2ccd7344c3334485d2779a2979bf4f11d4997266cec41d866091e5c8c3779b26ea3211f1968976244ad30dbf63)
(k 0x29eef068b0e9e5d9026fddd6329e83827ceda7b04ab6f99a5caf44484653edf5e9ee4ca7757)))
(b 137
(b 114
(k 0x90ac44a9128391ebf3dc9b3bc0a24b27d62df084c754f4852f1cd2a448ea50847cd57145ddeb9)
(k 0x264297094c99244abc8128441d02509ee84992b312f54d927790d14f90a968f4ed4211777a9ea1569ee68a12b9))
(b 165
(k 0x1378ca64ef11967e2e03db7d23639bab50903ad55be66972bd081a19de6f9a284837d23372f53f3b45cc24c91c840b7cb955d09344aac3)
(b 179
(b 111
(k 0xbd284ed1125ecbc569d247c84509ceef26ad1)
(k 0xd773a24753b45693e6096edf1ce29ed72cc4faf4b7498ad1624faf4b76f954448b1a4dce909beaba341a2d955d2e66a42126cd3047b2acd1739da7f))
(b 95
(b 200
(k 0x59ba4994dcb72c46b982ab92e8153c4ed1e9fadec399a1be8f336ee3a69e9118e68a84c9)
(k 0x1da77d3cc945cbba2f0d18e97a425d986839a26fcdc5dc242261a9896323ccd9b9429d866af48f2b69e4ee1335))
(b 119
k0
(b 88
(k 0x4c9847505cc5e368926e9dcd4df0a77395e5592645922688a145d4f425ae6f897cdd093457351)
(k 0x1debd1767797a6fddd073dd3b424a59768391e77d3cd113935e0eaba9ebb85db9cdb25d212ac48ae5d21df5162d4f06f8ba5e40a24df1d55b43))))))))
(b 161
(b 178
(b 196
(k 0x26a8d35d192422d2ef48637432dc46da2999cef5)
(k 0x36cd139cb94641b7553fa325a9772f4b515577a9668a85722d5ae613d4243a94fcaa19777d5577999ae752aa689ce469ea1eae73bd214648d0a9ab71b4cdde8cad57289))
(b 170
(k 0x102ad9ebd507444b90ad54a7ab69a646d3941c996e91adb2d4d1)
(b 114
(k 0x1be54ae4d93353520e86a6adb2c4bf121869de4351b02ea55733f2ce22dd39c1fd7e13f86a54df5c9ce6095690c644857e46d19484875c99a55a0e60a522e515739bef5)
(k 0x2e5531139d4336cd10d19d91211b6ea32b934507a786dd7c1e4a925cb36e9df1134460a1a73a7319bba84698224e6b52347f23ce95c9ce6da6a59b24f5))))
(b 141
(b 169
(k 0x29ecbb0d5a73af458dce88a629093f3745c49563393b44dcc3b1962689928b9db19)
(k 0x131b1ae4432c65211d5ec953d4c5ce909a216394cdd572d42ad7a2d5354866ea7c749c858b4d231777857592b92dd17172b196a5d936779b2c2a2e9098668cde3301))
(b 121
(b 155
(k 0x46da68ba4434ca89eb4539e6e4cd3b8b992a7c1d1d4845f926142ad4d9868e96a7ac3441d214ec999baeeab9924e62f01)
(k 0x34c2857e9da9f214f4bb4247a98659a02122792cd626e9824d87aa44a14bd725dc441fe867aa625d82e2799eb0e02e7060d151d9ca4258986989d213b59ce49ba1298b5caf3352153e0ed1))
(b 169
k0
(b 111
(b 196
(k 0xdd0bbaf4918dbd51952c1294aa2f19a58f29c9ce7b87b96a9bc664245ce72c5a2305df01131444edc585de32bfcd55d8d8ca8b894d1461a331b3b459a968dafeb1bdcb59e85aaa5a309)
(b 181
(k 0x6eaf4f73241ef19a5a42739df014542f526649b67baae17b3d73a6e9081e6eea107a9d52abd5f850ba4bd77c34162db2fe969c919689cf09)
(k 0x77b4e36bd07bcf65277c05573252145c3d4a19e992aba429b8a1324bd97c344d69e86aa67b839626be34cad30eee46cbd5143c99446e525e986769cc46ced39966f79ec24d1)))
(k 0x273012c52136cbf39c668a155dce7496a5d9930d1452d5b6889a2809da6097709)))))))))⟩,
⟨(b 170
(b 180
(b 169
(k 0x13978acc9125d033b454aa2e139c12e8123c79484e75995a50b1cbd0b8abb41818a9acf03544f19ca6e90a6aa3)
(b 127
(k 0xa36ebdc4d5ee79a44f940ca12a51d0cd6e894ad63a929425cbfc39de6b1a8a7c9e281a3a99)
(b 183
(k 0x48ae682f1139335ff29264ad3b4e7)
(k 0x2457281d041bab97b9daa0a325060678a1a73a8c9289ccede69aaed1d0f7204ff1e546549ce4c97a1db41304c7514f981a3a1ee8cced3965c5c9dcb517b3f31de74b))))
(b 204
(b 159
(b 146
(k 0x147254353146535484739468ca4e90acc83a320aebb334873464a90aa43b586669a2495e660a441870128e4a39e4299)
(k 0x9dc9521127408fe8c92a4cb349aa4292842b912e12ea33cd69515026497290bb44867a9da6219ad1374ed28e4a62d655464e91))
(b 173
(k 0x76d8c465db1d4d52113d8c9722f4bf30549464e74fe3a61bc4a8a0e08156a3b0730e7b2727aa0a325a946a89cee5)
(b 117
(k 0xc315a2a707404ad4896a54ccd3b476bfcad40c9cbd04d5033d7fa922996a569ce1cf035453d5ec741e781a49da0f8ed518f227a919f9c319)
(b 103
(k 0x599f43956a519fea92b423ae740e0e7f95a79a32810a36e9e6b7a44838e541e4a3764254e3abd)
(k 0x90ab51d494bd27a799da88b0d192327994949d1d465219e890a4f072453d2f5013cc2730183972549fe28d7a202813fcbd73c96a68f)))))
(b 196
(b 187
(k 0x15d2956359c9ab5eab9e2ae8599eaa49b660d15351ef5dc9823e8b4928cbd1ef5d616c73d11959b5ea9aae54d3f788aabfcc351454922f7c987bd4d3d266c6d1)
(b 197
(k 0x9bc041da81245fe203359bac7272f5192aa9ba0e88876a6eaa97a8f2d63a081aabb4c18cd142c749809da3b632a8a62346812a47959d4993a22f7)
(b 169
(k 0x18da9ace732547460a3b45149a2b26a9a02b1a63511395e6a628d55384ed576a228d450a3a0b060727)
(k 0x39d03254f354439d197ba4eb19e2a2a0288a3a476a2bb079a7eaba02f75153792aa22a7518ea6227ef38ca06d1))))
(b 208
(b 186
(k 0x4dc147676e9a23955533652f740cad0c32a8ba3c848ce6ca598a0b04f139d4581840aa49159c8f294a10a37899673975372b6a307)
(k 0xd13c4752cd63079a4294b9494bc44d1d53162dee4a4757fa443967abd12164e9ebbaa2aba7e4041556a7bc94ad2f53143511476c616380a728ecf50712241a6b21545e337))
(b 164
(k 0x6dc1e4e434f08ecf642f14fd732cc13d26e4d374885047a9be4cf22c8ba9a8ca68b5208eaa5299ea0e5a9ce68e4cc936851d050739ca2a1a6095351346e727)
(k 0x27cc92452147417522d28244ad05a04c9b9b17272f45492124d1d66cd13cd222ab3d4a51d3c893c1d514d479c76e615d5a93e8ccf51d2f4bb41ec737))))))
(b 164
(b 186
(b 82
(b 204
(k 0x73aff0d4851920c41e3290b5c46652bdaae99a1a9085bcf4a383a02ed202a0a8a92a762dd0d3255d5160e9ac0c546928cafea79619989098283ade7a0cd48b6ca92cca495a3db06531d)
(b 78
(b 192
(k 0x1068f25c136fe1b441568b250b0491081cd61a94a6ea3)
(k 0x59ca63a81e8c2dca3d1bc44a63a41e067399abfa6f930c19499a81836c35014d5213c60f5b0b1489529490d41d466088e8b491335677b1da8e90d3b5354a7271b))
(b 50
(b 99
(k 0x819d51b3b4a906396606b315b8ca0e9ba36c5ae66d13383a06769b240e3691)
(k 0x2b44915a50b040da7b2ddbe60a5c282df4cd5a9106d1356a3d8269dab51e9220d6538f51b3055aa9076a4d4241986488b2b3))
(k 0xa32b5e24917b48a366d9163d16e47503284ed3254fc98a3b99b490ab683afe23ca33c6e69ba36d712623c91324733c4832c94ebf942b3))))
(b 90
(b 181
(k 0x1e57265c34ab2dcc111b2df26609743de7a94a366fa6e9992121d072ecdf558df2ed3d6089eb04bb5b9ec156dd9099660a0e6f9761beb12e4cd0972e93e318ae43b2e7a0f2b92ee668f)
(k 0x90c651b2c23fa97071da9ea769a8a36f97677a422074b83a4c5860e94a1a40d0da5a6e29e249353799a943b6520bb7360a6626ac183a6e7b8e70ed3dabb034d5298da4341))
(b 98
(b 78
(k 0x9236884769723f9b68d8f44107a2eab4a3152659be24d463f9825689407b93479464766675)
(b 64
(k 0x1da732e45684a49304a308323d9660b46839165188f3051d22c97b99b447a527b9038d982b3)
(b 72
(k 0xdf3d8fe3a982208971d28c4851e209de6088f51a4c1968f83899d9d21778c11cd1b2ddbe51860d04ef1f48325c82b50c18e91e9ba527ba068d946d1)
(k 0x2d598f62488420eb3b2cb9104971e9d4ad28c59))))
(b 122
(k 0x2ccb2a508f4f94e6d9ee5b894c650d519e46d)
(b 102
(k 0x4f2ec0b273335265b9361da733451d2dd1e6d294344934789652986790f656a365196e1014b9ac0f56a5689a53a1c4755660a6e933691b3e8a728cca41)
(k 0x23e0ec132c28c8b369040fec1289e497294ad))))))
(b 196
(b 181
(b 122
(k 0x4cd22db2e41e46d658795ca3cb5078d451e55a52b3)
(b 90
(k 0x94a7b451ecf74049e9de40ccc62d1e949ee182774a44999933671934867b37)
(k 0x909b6eb3d1e21b697544a58a5a3cbb1e892549dec12feb3aba056701ecf68a9b8b0d4416e7f90cf6ae94ace3dcc15de66a1)))
(b 179
(k 0x13340d3d2454b53ca961cb71212cd391b70e94a7e13d76a0793ab8ab99a84515be5a9da949b2c9)
(k 0x9cb6cb399a9bc85452dcc140c514b9485390c1d2ccd42147032e4754ccb51b48164a6e40d6766c4a6cecda9481a9699ddd37296a2a7278a42a896153d3d23e675348c44ed)))
(b 194
(b 156
(k 0xb14c99a86a529a9a264c842464283c6ca99b6608c9d157554cc19ea36326811676cafa4f97691326671d)
(b 76
(k 0x28d33324c1434914a4a2aa2999726fa7260a7f114d448af6c9a521826d53e671d)
(k 0x4f49fa8a060e25237199a03111af1b16799a7b1d171998b6c1d0137e4229290e4d014e42892290903338e9074846fa42b2c76374f)))
(b 180
(k 0x4a5338e9466fa9aa2a0e475e29a87ca8d453b4f12ed351193be526bab2b3a7e9a876ca5355197623b532ec9aa3b67504815666673934dfbba449ca22839da1de47ccd7737e3aa09a2a1)
(b 192
(b 122
(k 0x122a3474a511e1e8f2751b4492048689240886d051d20522f1)
(k 0x1be3f8da3c92ebbc7426a491d69e7ba4a94aaebba84990a9d3e229288f3c4f73059f8ea5225319060934f9a99ba47863b5d025dc4423c9a409831d5beee91))
(k 0x13e5191e7906d88a84b7264bba32a587290ace4d521465e291))))))
(b 180
(b 169
(b 186
(k 0x568a2a9079569a281825d4703474ed2ea84495ce86a6e8c8a0dcd6128428cbb672dd7f81a445e61a9b9de6ba322a6f93b6b62e7195fc5d494a12dca2d6e0681)
(b 114
(k 0xa1a33634953b3169dc0ced025d273b29e06e14dcf3)
(k 0x8ea3c595532e9a299cec81bc4518b4c0cd70958b53c5964a26607674ce76cba84ad04d56922a79424fa7628aef174b56b99a8e88ce557f2d51d335e337)))
(b 167
(b 114
(k 0x60a8c2544da09de128a32e4392a4f3256976359cb38a359e965fc973d4a159d332e5bf3b11917c9f6f8feacacef1)
(k 0x52c9ab3ab5414eeee495674b50d31ced61a446fa5a77acea11beae848a55192855a5496e081b9d04ef59ca92e56a245454352559cc72a58727))
(k 0x1aef340a3b37252bd0bb8cbdca105caf48149e32b3942f93c41734b61946739f21e74b7b858d5af33dc993351d08ea6a6fa055a5c98651bc66e3e49a9baf1334ed4753f3cd7a2a48147537939430d)))
(b 186
(b 169
(b 82
(k 0x10d54c8696e5a91e2e9935b10d56a828c9ae5ba7a2d59247dcc4795b4f11968ac337)
(k 0x16ead549b4511243dc42792547d174125463c91e5bb244763281aa6a7a6e147034348f4f5653dcba1dca32b4b73dd2615d61b04b73dda291))
(k 0x37e3a8c840add6a3c99251987034dcf723a172b540d196495a3dd7f4dc9b9ef1d48856cdd3d4b4a34d50352d030d))
(b 169
(k 0x1464c99660a048ea6e4c94660a444c8ea5a893474b5b591d464c1aa92546546bd)
(k 0x72a331d1e499244c3504519e256b3e9b92221c4125437e3a779d44d28d29484232df8e9025aa42f15e877af4b5264cb3dd212edcb0d)))))),
(b 114
(b 162
(b 176
(b 199
(k 0x26ae1374f91f355405334644baa680a325dd679997e6ece41df3599aa6809ab1d1a180a8aa8a66719ba6aa332b)
(k 0xb909cad5c2948a8a72e1868a2a4e1688939aaa3ae354c42e56a196aa9aaa77abe8e849ae4b590ba442d562d5c294a3a90a232d286998b5177b296b439c8b516a55aa250dbd9f4ce565453f57e3b19))
(b 181
(k 0xc5cfc7e9f21b755504f557e1a3f63e0395bd1d6b47cf557e333309d35529b39c68c84668a859ab9f1252d2ded72b1aa859de808aabf572908ef524f5434e93751f5592b47d5157db753)
(b 171
(k 0x38e3e96871cf4dd3a5019cd4c2752966a829a85decb1941c46557419cd0c51632a9a5a404e3a08435c69314580d0415745525c696a8353cf9bb2b)
(b 161
(k 0x4866b5b252908b2a75778c8a3a429d5de83430f5a0a3216b473a716af943bbccc0b3658c90d515674a6826aadf2b)
(b 141
(k 0x80c7d393bd5b10d719de6da0e2730d34d415dd0770939516334309f869de9e8f538d079ca8e18bbbce54157d5b8cccc19f4568ae1718aaa7cb14b5437e9de2676b56d6f25e332b)
(k 0xa0ae52d4647ea0aa9ab6a0d547ecad151115a895ad602498aaae52b22dfa6e9e745))))))
(b 92
(b 181
(b 192
(k 0x2c56a9b97e7aa329d1fa7ca33293bc5062ad54343e5d6809dec1)
(k 0x8f982809eb3b27b134352938c24280e74a23e52683a1a6090b4063223f01a2d0ca3a8a16ab13ae52479bac58b12fd82282f93adab05))
(b 109
(k 0xda4b95e3fa3c571be6693e1fa5fa9cb1334f98aa74172f96e9ea869fa809628fb540e17cd1d0610125bae72c1)
(b 91
(k 0x35a7ca12246114e518e4759c6578fe51a3c1f31556a72d50fe718b62788e1e9ea30889b8d0b34c8f1fc5893e5c99a2b28cb22b6ad2c456bccf5273331ca749c8fe389c6c1)
(b 163
(k 0x9bbad0b514d510557f52abadec5862e52b171c8cf123e8c9eb3b09bc54b94fa1a8597e38e8a6aa33430b980abe1f2f35fd397a828ec286a7d45759aa26eb1355c733)
(b 199
(k 0x3757eb907ca2d82072911b4e35895e0c16ebe57f551f2ada46a1a0a4e9c7474e4709727c88fc14f94050b20dd6778518b69d23cdd4343acf651b042674580a0a7ca167a9cc729f)
(k 0x2269f1b42e6526ac155b4ec56f069dbc4405c230cb142dd6359166a888ac4bf356ee6f))))))
(b 137
(b 155
(k 0x9cc150144c15701a0a3a5abe447666a3a0a2a72d484f9096aac62c1adbc4ada564fa3b0b)
(b 151
(k 0x46557214e52d42c4b97285c4cc10b53c6667aa7213944ad60aa9a16a3)
(k 0x147215fa02a8be44062651889c65f274a1ab94741756e62837a3ca121e78a8d7e8ec2c284ab2e856c2d8a3796a28f4143d19243014ad3942d468ea26d5)))
(b 117
(b 155
(k 0x5acf4eb47485d0d1314387a0a899b4f115379a5678dbc5667a7ca866fa3298a1675d6c415f2cf9be8e9e34703e526558c8475f2ab80893475d628d133acdf18b87a56f94756b33)
(b 141
(k 0xeb4350f088c3d6a6d926f941d394750b)
(b 169
(k 0x11d8ca165abe4f1)
(b 176
(k 0x42cf95551d4e4f140423a9d809e279c7c3863a75aaa84a22869414ad557c9e733)
(k 0x1f34116a0e18a91e9ac150d75a1e8589f4e5255dd6d4ed0f4ad1942e0246459e6695a1ebaa7b4113370aa2949d68cad5f2a3474f3)))))
(b 157
(b 91
(k 0x13938d47464b756ccd4ac42dea719d63990b5b9aa451336fa1690a2669a325b93a74a0e41d13435c65908cc2e56a39aa7a9d66d)
(b 163
(k 0xc50e35893a5395e66a8e36a1c555ea808ba629de9f)
(k 0x47c6d12d85a329c9be83a4277aac2aae3465655c9aa759bd4710b9c98a8fa6621677cad5518a43b54cd8088fc2cb17189f2ad0b4e547335d753)))
(b 107
(b 182
(k 0x555c68aa8a70c14f512221c9f4cd43464af6f848a7d4685bf50704b4394637a3a83a261c635a74a325d6b01)
(b 192
(b 176
(k 0x8ebe41b53eeb282a2a3a6a9429bc04e3)
(b 218
(k 0x2a2f93bcf14b4a2b8d09414db1727ca0e77a3a6abd42ab3d515fa849f2eb091779be438516eadf3e4da2d4b93acd53e54701)
(k 0x4e8da6abf50913a9b9230111d36bd4909e2709557585aa8df2a2a3a1eaf94de0e23294be5433c4f54ddde3f52b425374b4eb28c4de027ca7e84a5b1936c96a3a8c9b6f538dbf83)))
(b 187
(k 0xda9d3e50b5bcf538c20a8748545405d6244a37888ca8c6d7ca3a8583f50b2ca025538cada56a3a747e96a49ab66d15ba0bc5bf8320a8c9c6b7a1713)
(k 0x1be809ea43a0f9f56c4ea0243a0e7a9c66ad9c3acaa369ea719e26a81b526df28d3b83))))
(b 155
k0
(b 182
(k 0x27a51a166fbace9445090c385a4a66851b8d0b44d1d2d5c22e51d8cc045c882ae50b4049bbc533518b962a328e8b75052d4dc80c65befd)
(k 0x6d2e4870e1399067cb7cc342c0aa831ac651c53a1f2551ad0b4ed335b912a3)))))))))
(b 110
(b 132
(b 99
(k 0x8ccc5fa7dae4a71faeb48d1321674a269dabe61d3b51d5f49d6b8c9a69987ed0d1936d214cca18788cc4d07485474c646f9)
(k 0x89c2c1c5262ebeca143c44d7e70a02559ea7eb4cc50fd3e58a89962559ea6dad4063858fe3896a8ea269d5f813d3a60afd26489425795707))
(b 162
(k 0x14689ce434d8262cac13eb92d47a62905314b95195e20ec14e88cb7cf93a4232b982e2c232b560a745ca32a198b13cd9c43f57258a269c8c783a568ea5a6e96a2e63285)
(b 117
(b 169
(k 0x10f51d335fbe43e54693ab6499368e93943d1d99bbc2b5f2db)
(k 0x4996a79c14464eb518ff011413156a569a62469343c5d2d54689be4267557ca72629e68685abe5a696a028ea1618b6fc153b5dd274c50b47493088be56a49a628ecce1eef))
(k 0x2468fa8c36a3ec544cef10b74a5a839b60dec72e4fd69a32f31fa6f837bbcfd2fda675a166da325c8fd5196ab10499158a11380c641bc9343d72f91b44148547c6db7ab662c2d46dd))))
(b 98
(b 117
(b 109
(b 155
(k 0x20255274f11f278a269d9b42abec21f19569b61aabe9b8f991a2333)
(k 0x44d090299aa8cd652a1c733546270143c6dc1cdf0a387a262ea461ae714a90f83be441db67086bae49d354db3892537d1d4adc6fb))
(b 144
(k 0x759726a9470141cdf24c2e52b6fa220ab86d051924e2636e3afb)
(b 104
(k 0x2a6ad9e25511937ab69d474778de43a3a20f1d21ca32accc5d15621f334acf142cf37789b31cab36e0e6d)
(k 0x1b61eef3ccf144c953ecaf05d7d9de83a6696a029b96f4ccd7919e21de319b49d4649b40449cccd787a8c3ccb92e926589363ccf9465b62acfb70838afdded3))))
(b 111
(b 162
(k 0x748f41a5ae9d174558899cda64e946266ab54dd28535455716a9ac2b39d2a4a7a0936fa170d3f4f3a1a4a216ab274f34a4d53f65610d5aa3aab3550b4656f24d293cc4a89e9295e37a7626e3)
(k 0x1217c962a327d13226718ba6fbcc1fae3399466a9e24e96a951138089e7ca167e89d09d5a9e6e34a8f1274c724cab4dd46d7))
(b 115
(k 0x3e4e369ac456e428595edd25cdb0da13b0744dc66dbcc1c5464e9533f4b54e51d4284ecad5350ccd355c6fb)
(k 0x42b6c95484b13acab2bc1f2fd2553a55a8c1851e379266993a579ae1366a8dea3214fb2ad62c7))))
(b 90
(b 111
(k 0x3f54687884493a4146df51d3ee31c4a089295119748920823dd0d2b0fc3b9c44949dc6fb)
(k 0x9b10f519de6f8827d8df47c9335c6fa8afb71a3ab128226efd43c931018f9fa6bb8d62c31c49509b50496478e257883b0d2637a3ac1))
(b 104
(b 117
(b 42
(k 0x78bbca32e41ad4623b147caa682a0e78a571d0c57ca0e0c69720dde759aab5)
(k 0x390c54a90e8f9e24938c45020a5dde83954073013588e719d628d1d2ac464c6b79ba75974459866f1f2809d683ad4826d))
(k 0x28d3e5aaa694c54ab1725592e5798e479aa2a63162bcc5f91e578356a6518c4933ac956299a7196a1f2a331572dd))
(b 117
(k 0x5d05cc65f6919c687a8c6f474ada1a369f283a3275a0299a3e3e5235bce34a87c9c5f6b5)
(k 0x51ad4af3cc71a5257a1e479aa9f0f95a9e64f9b428d725a83f53e65718e6950e25a94e6a97221670c34b53f51d2565cb548f71a0efb)))))))⟩⟩⟩,
⟨⟨⟨(b 114
(b 158
(k 0x1567d6f9721f71d67cef25adf30e66751be969de85a0e8ca242e519438c146d2a8389bc2ce7465bf3b)
(b 60
(b 176
(k 0x2c4ab36c2c4ea4d94e6db34b509b465ce6f9a690850bbdb71d1195f9be699df0307f9b96a8c8e63a956252d34dc8f04b19508cab9)
(k 0x172913ec8109524df26d93646dbe4dd1b62d1d2d5535c98442dba374a16f8466aabf96af929d3118b50a329bb7e667508c97e952ae16698c173a22809be11f1923686a529554cdf5c96af1))
(b 214
(k 0x1641731da9ab61e8da9b9d54b10336cfe142ef40c7523dbe6693340d4b39c7553840b6c7f335194989552ca11a45d195731346c1d49b3757e6183e92b5121286aa69146d72f1)
(b 32
(k 0x296b92b6d7aa62b4811fc99256966117275099269662e8ca5a9025392a3ac4c258ea2e4df2563a12a7f2ac26f196e936b939cc32e854d7e7f37ce74096af1)
(k 0xeab129cb93c444a7689a96788ef808df3c4b98caa67f1be5caee37d1223adf334b98991d205534451978a6c465036f94e6691b5c9e2b5)))))
(b 94
(b 108
(b 146
(k 0x102bf26c931cee937ccd3d4202b19bc6431c964dc6b50d294093750dea09a49a3d36c3080b7d86b5)
(k 0x3a4206df35e0e5a880c1cb546c35e6ef563ced1918e6e93680a5a619ea8ca24839366fa5a6e839b456a8cc4c1229b9c9a26da026196af1))
(b 90
(b 156
(k 0x9b9fc1194db7e0ed14450130cdb2a6689b68d)
(b 146
(k 0x1866b91cd108f689fc6886ba3c929982a408c22883a26a6c8d)
(k 0x6ebe43e4d13f9364690162d196f984499b68e9a6186f53749b6391a23669ac53730d196fcec4de0211edf1cd334d9ce11ed73f91b13)))
(b 132
(k 0x88b1c253e50336d1942c3458e85916611365a94f132028c9ba4dbc426d865788cbd5a25ab94263070b78cc4ce55f87cc1db64d8e91423989dbe56e8d9e23e4e547c1c78c65a27f)
(b 105
(k 0x336a6bb96a9ddc4d137d133c49f0a21d28ca25132496a68886a34b726cb530c74469d2b4abe5a8a1c6cb583a33030689860e14b24c1ce747a1a7496ae5)
(k 0x26cb51a28ca065aa363958641c8d3748ead5b6971125a8c26e846e06df224ad11af14592606156b9cdb0f156a2614356be4f130afcfed3)))))
(b 104
(b 156
(k 0x36c3f88cae56a49a5e892342350e2eada30632809ba5a9371ad72a106f42e322ec8d73a0e88936589b66188696f83454b949a441ae45d2dce5f922464ab39d821b2839fdb681)
(b 146
(k 0x2967f4055b50c73047d4dce61a324da44a12bc8910b74922b90a164dde6b82e90307464b54be862072f0818c9d25abbe6640cb91365c90b366327cbbcc309b4648750b9e96c1)
(b 86
(b 204
(k 0x156dd465af2d4c717269a022e5654bcc70ab1244b1d204fe2368e86230ae56b431825c92a249b68d)
(b 180
(k 0x8eba45ceaaf94c50742c778e73bc77ad48d7490b8398743)
(k 0x85c1c9fa42699f28096aa2ad28387dcfd2134cf92d5455a5071e83e5b65fa327f374b536d0c086dce331d3d572739b661a5a838b53a43fc652d375071cef57cccc8d)))
(b 76
(k 0x405431f285ab65b9548114234cb77ca3a6d0d331cfe5a926308735c830c756e124c736d0333)
(k 0x14b22c6d2dc3e632859865d93663a448ca167caa63e5265285ab049314b69a429ba16b950849a456e11aa1b5cdb3bc95408ef1193f9de6dbe474a326ec2c52e862a91b50a6e5aae6ee61)))))
(b 194
(b 90
(b 119
(k 0x2e458aa652b95452e215649295ca68bd4f124c42c9a3a9e20ba8f1cd724983a97481344df24dca9b)
(k 0x136e731cb12946f86bbc56d4ecfe639eaa29bad1072b9d39689de63a42869b61571926cdd8589dc2d192951144cd15cba411af1739de227114f475124ef3c53b3d572d3))
(b 82
(b 146
(k 0xd130d0b2fccd37cb501251f074d89b23d86529195ab042d54e7a92ab3)
(k 0x2d51d36cb31e2858e63f9166d9a6cd092739d28e861cec751fe1650d19375010feb5899a608f739824bc1c9b232b578b5cdf))
(k 0x15441d1e8e9d4a51666b91935cdb374739de8c8175e23ab761688ae5d207f86b9d1136cef37c1dec1308d23aae5a6474a737cf1055899de11f130f4ba308ef4ecf124ae56aa130ce5)))
(b 204
(b 90
(b 119
(k 0x1296fa32e53c4b923e5c9e24984923d7140ccd44a122a647975194a5ca9b)
(k 0x54cb12164da726ea32d14440fed1609f290a3a7898e8595e469ba1e335375b610b6ea331d24c0ab19609568d847c2dba5d5cba422556789de4998e0dda992ca50dd778ab4363281a3a8d97572d3))
(b 86
(b 109
(b 34
(k 0x55c0ce50ef4d92e3d8e64192646956c1334d30df81b6c14c731447a268fa2e8ce3091ab9)
(k 0x948d9721731b60a1a6d8c136d023d0ef1cd19819b61831950c8d4e44e686198e63d5c860c64d120260972a1bbdca49))
(b 129
(k 0x1036f972508f425dba8097221)
(k 0x1826b25cbf27ccd0ef5c8ba048b9124ab346864342123a3d42c09047ae47a59983434d86dabc1761aa1ae5ba0474f6af344b24b9251ae909208f60a324922cb972a06c3)))
(b 98
(b 129
(k 0x93608846137c7f35d3b1b65c91a889aef1)
(b 109
(k 0x344c2c135cdb1b6609be558e666c4c0ef4b8e6a2b44936095659b94f10ef608c2559260789259a3faac092d1348ba30b0632b9)
(k 0x89b44689368ca0255a42e533423ebe5591a6e9164ba3202ec3536e535d031848d60889a3423a7f9a91a4937461119729ba3097572e9)))
(b 146
(k 0x559a224a427f26c0baab22c93124fe276c14dba4949de3053681a32c30ef599ae11e7794ad12ac9330d82b5)
(k 0x1a7033c4b3334203458fb2e84858b4de23d1820db89ad4614b94a11f135996430eee4648d9d84bb0c7f1b6b5466266981fcb2ab36cd326de2d7)))))
(b 214
(b 90
(b 129
(k 0x39d0ce73bd1d2c4934cc4d08e894926bc4d1b08caadce6d986f1)
(k 0x49602e7a9b94f114372a669cb4439d3372a3a638c5cfc933bd33899b61b70d345e28d8493c53346d72e9153465ca3c4df083b04ea24b94c74d972c3))
(b 82
(b 146
(k 0x1864bcb4125ce7f37c44d1e3bd6a809e28ca664053361b0430c779ce8ca3e0e3bd6ab3)
(k 0x6996a6d9866f9d4242b3305d2999868381fdcf071b62e9cee909714b0daf1308ca3dae59a126d837e3aab2c5a6f1))
(k 0x3c41755e4784cddeaf5a88b699d474aee2e972182b52cd194cd2d1723bd3360ba5ca2fcd102e5ca5d1d536999ae1ce8f2e4fe46ba436d1960a5a908ef598c15cad45c91a2e8ea36b4e268da84c3)))
(b 224
(b 54
(b 146
(k 0x1035383a3c13719618f6689421e299b456ac12e50d0c19994240ab69d92f22686a991ae9)
(k 0x5ca846096e5cceccd0b2509725a96ef121a5a91e699ce42d0730cdb2d4d366885ba50734ca5818ab2d4af23d554d4d142d5346cc310b6e96a46a7612b1d174b5a1ba57289))
(b 86
(k 0xd32d4c32e44ff2e40a7620507436867a96e2d46e85fa16b95a4e7a1a7ee94b4c33d6363d11d9d9ea72842e3ae92d4c3396866d)
(k 0xd3204b7236409665ccec375d25a89ce5d0230bc42d6a6139a1a0278b046196a2aacd02e5)))
(b 129
(k 0x37c46e065cab6892dd1911ba18da8c9af3b172369af130ab8c902f1)
(k 0x814d9eac328661a762771356d4360c64b70a9c05ca789121223fc2d113bd2139d3937c516862cc9b3d6a6e547872accb7284c12251b3c56b07))))))))),
(b 180
(b 156
(k 0x123353d52db3dccbb828aa2912a46123535b3adeff2044a4ba20a42838b51f52524499912f51a4a94c535b3af499)
(b 206
(b 114
(k 0x28690c74a34c4fb0e998ae4f53bc94a868fa622527d224ad205333bd961291ca2491205eadf)
(k 0x28767102fb3d419655508d350cf530d223086140974122a3699be30a5a8384b52274ddd8f184a97d8bb484df41c2344d3d58efb40ab40d2a95083beeecb489ea6f8c23d502ff))
(b 226
(b 66
(k 0x262fb2128e9f29937c3dd46409de31cb72a4b97dab45cace77af4b3a8a59d299aa62ff0b99896a06caa6cf313e6a2948425f73142cdf3e66b4b)
(b 86
(k 0xcb28696689324a57a64d9c504b95e9223990296a9699b7c52d738e9ea8fa8621b4b50d292351f3d5be52cdf34ca727c8d2a4ad31ce130e62fb)
(k 0x2457a4cd9c813250915149503b3b2e7ca134b47c0bd69becc94254e13291204ad7c8811461f677b2da66c986912d4f53258e3241317db4e967f9466c986913d43e9de51af5724d)))
(b 216
(b 114
(k 0x27a127aa16a7065d2e620a2911a47d7dae42529aa62749eb7f7d819596d34cc553d47db3848e3c9952ca5a041f5a65ca263edf)
(b 122
k0
(b 94
(k 0x3e5a6478f926942309ee329536707cca54b32c395b60ea0a62859ef09)
(k 0xa29028f8f254dfca10b924847b4c4930cf74884950d9c5ac2432cd2859ea6387aa448d65c61225f67c95250834a446391a8142e12ad))))
(k 0x2e551b9cc6fea1bed1f3fcf9264174a1234612d4a9b3869175f67a9939f)))))
(b 182
(b 146
(b 204
(b 165
(b 82
(k 0x1967b37c23d8e669863f953071a42c566549312c50d4a59723d468499ad9)
(k 0x107185a5156619967b9b289039619567b9b29101297397448cb63cf7488d930cf71965c9868f549a42be0e7699641dbe51835b0d0d335312c5b299))
(b 102
(b 82
(k 0x36cd930cd137d2933436c9a308519f48f36c6b108ca16a7d334ab23cc31a95b07)
(k 0x479f441ea216af7194c32accbd28e4334738393e6c826b44cb478a73649f2ecca99107399965e95a618b5334a72e4c332ce97b8b6c1cdf32c199be689b25dc2d1e69))
(k 0x5b68294c1d2d3a4b90b34481adb70727d294c9722a87bdeced40ad4252e9449224f8912f4d219af74346f9cd214c874afd715348f4a502cb)))
(b 114
(b 169
(k 0x17b4dc84b558c555a4f51eec78d25591ea9025589d2618d22a9da28db301)
(k 0x40436e6696899a650151cf41fcd27686b4795f210cb869da74a026c9524487bded331547499aa908f749b30134bec2e52927e1a4d9627484fac4e95590142d214a4d94b51edf))
(b 194
(b 102
(k 0x20f7b1ce95772640d2fb67dd2839868f2166f996689b67bd84bdaee41c8f4c8ca618bde94a767cc3196cfa3cd22f6bfbed9f58cc340cf483aee1011aa3cc334883bdd3220e354091acd)
(b 90
(k 0x364cd90ac7075a52d197332e4618fb51a42578e64c5be55a7a669ee5c99701)
(k 0x6fb2c727d2343d4619982edf6a32aa0e06cc04723517566811075790158d7b4cd463f8365a580a862520283a437b0a36c8733330890974b096266c056699)))
(b 94
(k 0x24280a3ca34ccc31019ea1a4f5214ccd7344df47cb411f2d548b390af630c8f334b13a4df80c1c17e6d99bb79e854a2caf404a3244b35d866c2da22a4db2d4ed30c5495e90b360ef7)
(k 0xf70f74791aa0a0e39aa52d2ac4921a2edee5c956619b291092549960c8c281)))))
(b 141
(b 216
(b 194
(k 0x34b24a91e43644d6997a56a4417b8e934ad478e699066dec6a5681eda65497691268a33a8ca81)
(k 0x1a68f026e3e9644bed7755c56a968132474a529ea629a847ca4ab1cc752065a1633340d313849b36c23c8126aa60ebd))
(k 0x56e9499204ff0ad99a9624c651a4ab2a57a28d3320240a66bd2b4eb9f0448a28f152489a4ad2f699a057b4f17b5e9fe59a024c9011866e0c2598965a25aad3fcbd4066777))
(b 171
(b 216
(k 0x27af741c15280e3c897d93240a134b0e941ca354996bd0c25c9ea39a0e264932e4815483094e992060337)
(k 0x2057a6b8fb3fcbd44e7c4057a40d3c990f7bd946768a9598aa6b82b6ae612a5767da022aa51e4d7b77))
(b 181
(b 111
(k 0x9bbdcd13a4bd1234b0f7a5a6ad7b3e98aee7483ced59f9ba9efb)
(k 0xb1cdcfb08713e66bd52cb317b0112d3dda2708b53dcbd6daa40fedb5d82f5ef632ae0e040936eebd4dd4b0f55ea6e54d8df6d30fb4b4c280922a587dac54f24ce122c8f21da66b966c7))
(k 0x14b0e92f55701484ff1016cbdced07dd2d122deee2034b10780cdce94b6c61ff334552d4069ec7)))))
(b 170
(b 146
(k 0xdb32d410ed7b87299202bd1ce535011ef073664a86a6620f3532cf7406434b)
(b 204
(k 0xa8c76fe812e4f71a62e4c7234f9928d3184a92d63b77101989f28893d34d675dd972025ccde3b63)
(k 0x1212e5772cc2a9767da4259c2c34df6dbb26859671d094b1e024a50185aa2888698d2fb3453d2e50b8ed8c20329b1aee7f841d332923d8b18380aa2acb164ccdd773fd8e1777fb2d353d5f333)))
(b 194
(b 162
(b 146
(b 82
(k 0xe94d95acb41c2165596a422032183a8c1470708472b30bb9e91e3ea3a6685ab2c9329ca31fc5d99b071a95aa9)
(k 0x1d286a0ea92442a60f213dc8d4453320e4798e579864f9563a8fa5291a510f7489d25a95a1be6693e915e883b0c7b94e61cf4436528eb354f163d4a1a96a4232e3a5ca6688a3d5269))
(b 181
(k 0xbd1841d49232ac22c3352a50141d1f63099b2cb93a8699347f244bd0e92f472b9186c62f6f53a465a79a45e95269a025a8f614ed32d4bd1222a9369e22ca9244ad308659e4912f4ea81)
(b 171
(k 0x5eb1630a96552e5935ec334696a4aa12d3cb3023d9a26e95524898e3a8c2569723a602ab86faa4732e4f78aa2363)
(k 0x34d112e294a0e909152cd33a7b1c091cb8e6c696827ec73188a9e0adb0d8d3562e2adf))))
(b 164
(b 156
(k 0x1334a521544b90cda8a4a94a7b0d16aa893240922245392f4cd2a4d12bcb97aa6b151be96a525a966549c268a6a859b665848e653352d5742e7b1d)
(k 0x266cb488c2c713330899a5b7188a0e4f533909665ed331d62adf136659ea27aa7ab4b9205771d6f62a5661ce61a5c2c2f69912972aba5a3aaee4f58ba58a95981a5becb3d6671d))
(k 0x1630336c69996c354f4a441de2579726f9525ec543a83ca644120cd12bec65c869bc4752e54f489cb1d)))
(b 164
(k 0x7aa07171d4c41d502cbbc56f1421c912548c29a9ea0e46911d7aa45e24cd9c245ea509029ad3c2d57205da472f671e4b51857b8ea5292a1b77)
(b 158
(k 0x1031d41ce50f140a64b1adeb38df72972989f6a788153c37ccb672e4f1264e555e3abd)
(b 114
(k 0x177bf832e537f4061adf4854f0ea988cb2257765d35bfa9e80c748183912d9e99a3eddd7b86a9ee5)
(k 0x31e621d2698863a83dfc0d996c3577bfb2ed2aaeb3b94bba4288acecba9e2dc6920474d3cf78e854dddcaad))))))))⟩,
⟨(b 108
(b 96
(b 165
(b 196
(k 0x165430b51f2fe6baa281a7a8ce7c31cce8fa6e0b266e7d3d2c68a22632334c755cfb83)
(k 0xcd8b5375ac0b2c70c3285f76b4dc5b2b18e668d22a8208b250b5c63afe8e9439b16d0c9589f35ca227295a7ac7339435fd3d4259747e8a18641334b142de753))
(b 93
(k 0x85cad437de6ca54ed1144d4735ceb42505063bed0bcda76465ae89bcc8aa8a6f9aa85a269386196a24a0e66d150b48676454e9334f341ea703)
(b 183
(k 0x8ac0cf32fc226f337c9e75b341f5fa7da0a58898a26fb66a12c7)
(b 75
(k 0x7eb1ca32d5070f363c54db3641e6c78a99a83a066d9d345)
(k 0x35c821542c8582a551823398e8593e509ae206c127d0b1fca32ca122d18e6684198666bcceb464d53658220d034e4a72ac9f2d4c7335bf45)))))
(b 86
(b 125
(k 0x4bb768b0b37d19304a33a5293ac252ab6fa1618d2e399470310b4a556539824b8ce8c94701)
(b 167
(k 0x4f4f33752708a18745b5ae662cac0f6d655d0c514ab3cc7a0ee53d14d54a4ab49ca316d2c25ca7a296a44d0160cec37d0e12e59888a27995753)
(k 0x203613f507464ab3cca1a7614a7d33896a9880b048b25cb31d053d15fa0f428ae942f362d1f428c9741914c57d82d4ec55145558b2451f6032b)))
(b 176
(b 165
(k 0x1654d5becd058ce5be1c8ae3fd15613044e56241ac277982565392451d4acd79bb1ceb26a3796a4b9ba5195615648b0cfe0b133a449728d8ed5)
(b 167
(k 0x5555694b7cf32df3513955a42dd41c3a4ee799626194219af336d4e6a888d2d573cd2b03d20826389425898a83dadbf45)
(k 0x1ba889de8e942668959429331dd2fb3ad0715585b16b0a5a6fa425552b35d059b858d552b20e63b34a1a2bcd09)))
(b 186
(k 0x6fd150b355153a51114377a96a29bea9beceb0722ea56a181ae8adf1fca750ed61af45355735fcc59d86b84ea703)
(b 46
(k 0xd524c733056f0dfb59fa8393e206a7aa99a2feeb355af45314a311f4ddbe51ac27598228dab01)
(k 0x3598249bad370d65892e4994251b7c2ae066b9429ba4288a0e7e9461571f4de02a71036f9ba75a16779ea12b53b0ca180b5429683c7de619b4541d113bdea514737e98a091a2aa71f1c4f54de02c7))))))
(b 120
(b 103
(k 0x2928fa1295b7cc70a1799aa80883a028d3cdbf1312b2850341dbe37ca11fd0b799824a99ae5)
(b 109
(k 0x9bcec515034ac4c4d49c515d6339f67999a2565d3acf31f48d44d3b81a2447a8a848b5a969525e062549b224c723ccb7e946e5)
(k 0x3960683b04a32264991363a4e6a89ba071354d2b41d4742d3b3f4f36f84691e79843d16063ce0e63a2a85a6edf3bccd72ac489)))
(b 96
(b 109
(b 165
(k 0x2953757d0566d735ac31d6b27d1d0ad0cb5a3acfa2675cac6384119dd6bb8cd8e93e6fd4c818ce9c82cce4a14ddae3cd3919ca36693f3b)
(b 167
(k 0x8dda4973cc8db7d3b4153515760ce451daa8daa642b1b152268e9aa6fc848a9824f9fa9299a19a733951d6d82cb0dbf45)
(k 0xa5a3b951d113749c27791d3ce56fb147778e633a429ca8a9d93e6b99b0742431d4595a4a6a9be4f9cafd)))
(b 117
(k 0x8ea0af31be92a6b0342441e0661a4a669c27497e53d14ef0a749d39819de295f684a3661103528f67d9124fa0a2acf345586972726a829a7d258e9460b2a53cd198987794ca7354a313f193367701)
(b 115
(k 0x22b0327ca7364fd42c7f0fe4b99a3993f070a12799a1629729e0e276a71ccfef3)
(b 119
(k 0x25c1f8798fd2f1519a7f40480a7c19ce690889b352b80b1c42c4f799b23f9d251863bedbe27685a8aa9a7c7f37cd519a95a763eb1e02ab)
(k 0x10a67066c552d338f6299467328a30aae9090a66b7ca9a760ce4195a2701)))))
(b 100
(b 117
(b 146
(k 0x399e7453bcf542505083ce4e68a82ace64b8cea3b3f0323d2342505a28f451d5352dde12f454553581a1261)
(b 66
(k 0x2330119cfb0d5a5a4e9da2675b5ca2a2628b839d9aa254eb44c8929cf33566616983b7ceb1be448b3454d69703)
(k 0xabc0c44a8a39a7c8084499c59819249709dbae068090129e26d710140e961de674048b1cc1ab4b3f8cf03448ef405453cc29de6d70df3388cb7d39514fe6ac0e263d)))
(b 115
(k 0x1453acb541ce9364dd49c9f054e42f34b91651b94d5)
(b 109
(k 0x10331c7f29c07f94c0dbe63c9ceb00f606df65a24d50976fa3a639166d9469b87aa6e84b1dae610163456fc0cef65a026ac4c0ef4b9858e1e8fe4590ae5)
(k 0x1a984e519d010836fa02a3067638613ec49d0b03464fd4ddbe75b2c31c5398e5591edf3acd548848b7cab518a73952e45b0c89))))
(b 117
(b 146
(k 0x1de98a8af34250509aa9cda1242ae0e5d35c95154e628af34b94703)
(k 0x819f43cdd66d37c0aa0717607270a2a9cd524e06778a2c0d2b3353379851a9ceb80c4c25c3d7da022c8fa368169b4972347d28e0689))
(k 0x10a873fa4a83b7cdd0df9384a5bf033362608339b7c97449465545166a6f90a4fa3b03424eb494ef335ca6aad429d2e4299a3991651839b2c40cbaa9a8a97729aabf)))))),
(b 165
(b 146
(b 119
(b 82
(k 0xa5ca4464fe89a0ec142c9907f998fa4ca2a838c29ba8c246223f98294a16d70d63f94b4dd538f982ad83fbbc5737cc794a2ab3)
(k 0x94acc839dec12b43f92e28a8f0b53fca566992e4a30c1779be297292523fa82ab45477b04730fa5851eb999a84d4cba4653b54d4a91))
(k 0xbb0728c2051183a3255a52b12d41434b484df44e32b90b59690f2d4ab585826f88ca049bd055351823e5ac14dc991338ca6ea394a0eef))
(b 111
(b 114
(k 0x51c34b13e5210489ce6e0e70da0b842833986c2c30cfb2947462e9699a768ea2719)
(k 0x34ca3345132b42b69615a611764e2acc19d824982b589c6452da69495a8794b30d0f0c1248ba308fe59a1eb5242ad8ca24385a61bf374a5456187dc9d3b15b93a6e949569dd2d1d8c9a291))
(b 156
(b 127
(k 0x4dd667f2048907f48a64a3)
(k 0xdd5ec2cd32d49b266a882ad7a7d2ee725688f595332ee3aef1ae56848cdcc1254ab6994611e912d50d2ac9ba72a342cc15eb840fb394891229729554cd15383a964cb5cba2656ac3))
(b 141
(k 0x24f433bc9f2d4d128268c6521070a6661af4ea3f88f2dc9f26481519a2599414dd194ec44a5268a3f4b48ce412f072450b22dc294848b463269c745e986a59a2a1a7688a170f)
(k 0x2f51d344ad3350f3741dec12aca3486aa88a166882f4ea8ebbc35c895ab463228333276d149d434461ef926e85a3a9495a69a2245a42217374a49da7289afe56a4e66a050f22586c7)))))
(b 161
(b 179
(b 111
(k 0x12a399be6095a909a29103fd2e1aa1a26a28488ff334a4dd3447d558519744943cd31fcad60a8427e492ce5e6f9a27da5289824c9c651cc5698ca18c24bad69689)
(b 135
(k 0x284e90eaa334c991824c95a891473aa26146752b4bd99ae6ada9655122408be4482b6c31d204a527ca3939a24c8d1304205464b9a223a97ab55f2f5824fccd427f)
(k 0x34c224a125d82bf1fd212aa4895a2667587a526b860ccd0b485caa310f5152144cea72a76a5aa244a16ab16616930ad54543d826ba163053348546d1)))
(b 109
(k 0x34ca31063992944ae4df3944194645a2a6f972d11025e92e25283608ce17b295c9620ead32e5466fb84519be1e2e5474185170f25d8251cc11cca32dda6ef)
(b 137
(k 0x83b04a3344b942c42e3660956489325c9a211b90a84911d50d264b7345470f)
(b 158
(k 0x43c990ad6997a878bd5c9a311132519825592e5697a5cc2d29)
(b 81
(b 174
(k 0x46c9e851d0d2756d5f98aa246eb24cd432acc146e92db04be6adb28e7b0b13393bbc2dd32a19427291260a4ed1)
(k 0x155242a4a9628ea2db15193bbcd7242519315251b6d8b985ba44857e4c50b48417f3142d5b2716e5d98241957516d885d152128da307))
(k 0x13377b05b6ad42c122e5688ad35ce540a16a314688a42779a30f06ba8d1d408974497287955625113bcdb2e50f47522d3))))))
(b 155
(b 146
(b 169
(k 0x7f0b52ce6e23adb578a8cdd2725d0b5a50f51cf4ab16a39abe5694723cc326d0b4b89b2248f2b491285e2142b550e1ec1)
(k 0x1294ec969233350d1110f26c1ad4687a6e9c95eb53a5e215f2d36cdf43c5a932a399c343053549d5350e7b0b))
(b 156
(b 174
(k 0x6e9ea7d047d6dea9b9ba990f54a6b66e9569da2426f0b304ab6ea1a94a4e0bb5b4ed835ccd17aa441834b5ccab6ea1a93a52a1)
(b 169
(k 0x1d5366896a41b0426e352b502204db345225ed1c3a9b655912489a3390ad2d582858a5cf55f265b71d)
(k 0x305394dd7f51d1d26624f3d544b5ad9762b5b616a7d36cd35067224481504b5224bda387aaf63b0d)))
(k 0x21e8e9fcf527caf3742a2a34bcaf4750b83a420a151c2c4d946c187887bd50d4bcfb69b1c17b190758cce4c35fd477da1614b939a68cbed224c82ad7afb4363a11b7aced33225274a61edf)))
(b 158
(k 0x58a628ca66d14350f37511098afd417895a50572689be7298646c4c96251972dd87a330b)
(b 156
(b 171
(k 0x849631d4e4a35ea1e74828e1abd3a57243da2dd)
(b 169
(k 0x132dd0a340898b7d2257912d13044f4a1938ab489064b912609326890d0a39ba624ba4e812acc14d84cc34891d23593666962813056adb)
(k 0x28c4d9d25c8b557cdf49db65f8df26c89264bd0955e8bd5193244ad5c30d34521454dd)))
(b 114
(k 0x2328e9d50b13411edf5a97313)
(k 0x11911d42d121c30d1bf1942e4f7344c49c8186a328988cb7c2e61b1331d435f06fa450b308a18986fa451d2e50b2064e26ce9474d351c5c86fce51d4884269a8f1910d5cad5134b)))))))⟩⟩,
⟨⟨(b 102
(b 184
(b 159
(b 204
(k 0xc323c212db473347c94e309764899a991255aa7a7c94e47a4e813bc4793226925294911cd0227b2529ccd2bc733293d28cfb5f)
(k 0x127408a3a38a325ca71eccd2ec4092289a3ebe551064792e2447336d0b5d84098c8f539de0d74923d9ad7))
(k 0x1479cd8ca3041b05465a8e64c8b528d0b485021572128a94a42a9a451d47be44b976579564556a2447d1946115582ef))
(b 208
(b 94
(k 0xa71769e95e668e6f742d0337c3992e5794e6fc7cdb3a4f908f78849696b519ccd29def09)
(b 194
(k 0xf151c8d1946139ce924414ef73a41e788e94a50b47cf5479a47b9ea81)
(b 204
(b 34
(k 0x28e0647c9c1548f1644d39cdbafa4e30913130fa7d91e1f4cd0e692a3def1f)
(k 0x2126557cfb44c4b96a7da3e48894a3e9ea12f73e4fb479a5270a72aa06939e2b9afea3a7624af747527849d27d847bde3e81))
(k 0x129081618e729f295cd67595517c83ed9d0929e0698c9c6949543151585ce81a4e6d9274953d1cea4cb5ef13))))
(b 196
(b 94
(k 0x4b9be8f194db2050939cf9048a5d7623d094f4f92ec7d5a86b6683f9a4651b54ef7)
(b 174
(k 0x13530cb5524a311e48ade3dcda4688f32e3d2107791e6d1674a7b9421de518e4ca5291b5f3d4107a57b9563283fbbca737cf94851e69)
(k 0xf744d6f0fa47a3e51a26348f652509495194a43de26655bc7ba3e47a4e7787bc266a814846b4b3d429e927a83bdeaaf9054b4d56793a2737)))
(b 214
(b 176
(k 0x9adbcef50cab49ca49de47d14102b537ccd29c6523e97290694f48d49c6d78cdc2848fa59766694e93a6ef7)
(k 0x2c719081060693257ba328ed2d4f5ad631aa530956cd287d0844a66a811646da5ac6b591a9b946adc9c47a86329eebdae6c1a4ead8692ac651fc91514c127a479426f96a6694f29a591b0f))
(k 0x7ba3e949e27d8811ec8f0d52128e4f4b149b1a3e7a9e337)))))
(b 117
(b 98
(b 109
(k 0x24eef3ec614252f4ec4ba4e0979cc0e2e7da5e22eef3e50939d2c2971777a8b23049779367c9ef0f)
(k 0x44d1743c408c6a348cf71fc7784bbbd190737ccd4c6878973ed36494e7125351cc9b1de34c3cfe8f))
(b 90
(k 0x1171568c91e518ee4b9066307b57a1e399064b9de559867f1de5291e3d92e106f951bd487a76618465e2e98ba1293a46a9877a5cbb479469b)
(b 86
(b 109
(k 0xef97a2f0f47d431df2346425eaf779e218eef39a5249012e218bc9cdf3a4f73e547a59f68f8a1c5e1e0978bbbe4661)
(k 0x1eea714a21ea5479de619fd1921e619de91bd423f4b45d2343dd29392711c334d51e9b))
(b 54
(k 0x615aa545a98666a3247a5c465d23b97e3998653a8c5a4efa59ea9191ebd9ce8981f64eb51eca323c3e92e7489747a9251cbde29b)
(b 64
(k 0x8f5143d39cab091c64aaa31841e2952aa8a3995647ad449cda11f1754d232a88cad5233d47a9b)
(k 0x297270da1e88fa5a6cf107ca8cef30a6e1e877a0d2e47ad417e7f4794a8c9ea5592624f193d5461de39a0c4ba3cc31dc6b2ad6a35))))))
(b 99
(b 159
(k 0x1fcf525c0faf54c8aa3099248d2718c7f15393a3e89af6739e2a8a965540a9c0ff3d589f264942879321554eb5)
(b 82
(k 0x37c7f01251a78be49b3d51f532d4a580aab526d09afbc461a9a467aaba02abe54f5f48e43291cea99ea22e93b7c8bba5e337)
(k 0xfe469223bca4af29cb525c57284469f66482be397ab7ce93e5228f08f25d223f96aab)))
(b 105
(b 94
(k 0x12eef33442df24d5ce23a470d69777a3cb50a499cc23b848ec73550c913c51a0b191d8c251b5ea43d6af7)
(k 0x2240c7273d50f4d522a3824a256af75141252a368f7123a2bbce7465530bf7c84bd15de7b925120393bbbd1942c3b9be9b39ca8a168787777a324f5ce7f0ee6f9ce4b98d228f))
(b 93
(b 159
(k 0x2668644942a736d272725096207358a047f1ac89495b6b5)
(b 89
(k 0x26f153f8da48bbcfb4b5210aabd4fb9c9ce909d288a4a3ee32df)
(k 0xb523249d63244991b5be8591914b819d22e9125d8e6b51e2996da467788c9869b3d4d70926f9f63e9aeb59ba048c8ce0b17da056a64986ab)))
(b 90
(k 0x3a4c3264c71e27a8e6318aa8f0484fe87aadd2db0fe4c9264d84ca6c7f174671ec5b1bd23408ae0c6c35584e5e2b146439a728cbd485a329b39d1edf)
(k 0x749128f234a531cbb24cb12d410f24a46f74556a739d277a840e647906b53e5ee779d27398e99))))))),
(b 114
(b 141
(b 158
(k 0x244b926c43d32488e6408b93e50324dfca09464092294d4c81946b5)
(b 200
(k 0x1671cc411648f06d47a84b924418536bf8fe5096a95)
(k 0x4d470902b54c4143558199a7ca6e94b2c5be3e9ba8f1909581ae612acbb39022a295a78e19b853e2295204ed8c8e426d9aa88bfcc5671db1f445376589b3b4818c85c8b27d254a31856b7b)))
(b 111
(b 92
(k 0x16a5b19c733d4391746126c32d19bd876d1e86365ea3a47f27d1112f22aceed1c9c265)
(k 0x11ee93e5154a4559124794254c846108ca3d211744beaa4d9951225f2926cf5554a952cfa30a1c910db549225a9d2a3))
(k 0x83a6acd3a5513ccf53643b5368392f41d215a881549467aa9c5f8ee6591e5a95608b3fa54b541cab2a6aa11ecb2d4cd2fcd9948b570887b64ed3a4e132d46f914622b373d51f9799683a42f1)))
(b 94
(b 170
(k 0x21e83854a3ce734d2928cfef914646834c8fa8adb4b56567549eaa7146879365a91a309a6c7)
(b 194
(k 0x146b52cc1e26b288823c9523f94253a7c0fa7f234cb6392611f55465be910df589d23097e34ce912273b7cd93bcd1359428cc3c196dfbfad2549425ab343a48f73ac2669a23be8e70a2b1d)
(b 178
(b 158
(k 0x133aab4cd748c4887ccc54558555bfaef0f)
(k 0x1a7032ccd75cc3e51a3e5afb9d453159c8196e0a8ebdf355236fe50acecb0d740e0e8a986a09be74883c0d479095145463b0e3191a5ac0c20d1da65fc5fdbf0335d9351e1f43))
(b 202
(k 0x23e8f3e4511f45924c4d3c441465670f95a94b8fa4a9aace1a6b75a50f3be8647cf98c952612fe7c8f9a19d292a32209198f95281)
(k 0x79a19af0f5bc11ebab7e3e99942b9b165fa3a40a5f773d4196d783840d9743235a6999d2234df40c932a4e908d1fcd61f44d2358e30926d330d2367)))))
(b 174
(b 98
(k 0x9addc5ddf2749ae84d44c9193a7ca45b4d6b98dfa198e84c0d33)
(b 122
(k 0xa3234d937c9b30cd30ed6f9d27cc6439ad423dd28c9a634d1a4d8955a9444482513522478ca598614ad1c23cf32f)
(b 90
(k 0x3652d3b47a9368cb7c37d56579a26c98e5cba4cd0a3359726f81ad8eaf51c9f092b15b87f24c892e55684b4cc31ea1971751cd928df28fa6e3bce95ca121374dba4f53e4ef6388fb2d373d5be8f)
(k 0x34ca92d4b7152bba8f374bc690659eb735fc689d2a3b1ec3d0d13170a329c617c8a309))))
(b 194
(b 111
(k 0xb52cc32d2a4d924479e430aa479946699be7495668a846995674874b1cc328d1947a1291)
(k 0x50a7cd30a14f902c71fd0b37c3d5a649835b4c9b11ee9424c33d58e136e93d5196fa4461952309a65096acd26a6596ac699268a0e548cb22c40ad4a9a3a2b1d))
(b 184
(b 170
(k 0x812a5351850b16a519a6a711a69b1c16ad13991eb9)
(b 202
(k 0xb4dfc7cb165494674db551065be4df494e9488c240d3c748c2c59be64903190b55fcba469520e93e4ba8ca44c92a73616e109871743)
(k 0x11550c2a5a6688cb4654339c37da75148a67771778e97f1a4488f3774757240b24f50b9245ea65aa20b92473ed6b1f7361c79a2b7fa19af17)))
(b 204
(b 102
(k 0x1a65096b674648147c5fdf347)
(k 0x206fe2ed1ca142435d1aa38d384cd47c881244b910390a85d251a3e848a145cb742459c7284a45a661b2c206898bace30a8e8488bebd7334d7f1a62ec254f47d02b50dfa3879943095c91319))
(b 64
(k 0x5b68e50ebd094d56747ca3a131920644873c1cd31a68c9ad223c851d1ca742d034311d73a3250a2a81ade979ea40834ea2890e9739a611281286068ad0c96bd62e30cd341e1373)
(k 0xe9bf92a488e5871965c842508c7254c334c7d489ea46d9d2f204a18b27483a5f289819ea2074348841244f52857317))))))))⟩,
⟨(b 176
(b 82
(b 228
(k 0x3b632b34050746cf70b4bb63690a0279a66aaa971f1ee8ecdc75)
(k 0x1db6f55c2ae6561c6d0d6861cacd092fe1caef334dcc39eebba1683a06a9a12c582a70741aa5714d52d4dd33486ff1b1da9b88eddd3940ced1ca3eb78cd09a9ab37092256f47d3754aaf4b))
(b 46
(b 194
(k 0x3def6990733def6951a46d060b94cd80a366ea4475)
(b 226
(k 0xa5a370318b4f5828dbe4ed12d4cc6b60957010f3479f26e80e765b3ad59a9e9daf7)
(b 218
(k 0xa0be49942c3068255aa66ea368ac0ced048b069699ade4c969244a966e370711e419222c5da35a3a3a8ed20df21ba99ad54139d531d59af7)
(k 0x317415fc290cd799da80a24bdb9450582a9a374f04cda58b8db06b5b3ea9a9f09))))
(b 94
(k 0x59d0b3e509080dede73720e9f85ac0d4b3cece5fe129bc6c23c5d1ad9a499866e8fe6c94e3748d8833f8a9369660b26d174e6cd3656af7)
(b 70
(k 0x15373a728cb051b27ef7425370306037b489423683f9ac6d195524b11b509124ba9613e892ad012e4f729ca09eea14def65d1ee049663dc8325d1922d4b2cd014def60e68f20d52b5)
(k 0x4b4f705d7c8427b89a308ca52cf904b328baf744dec7b8448842936942308b21a8caa904adde861ee7546d372cc1f266bdece9b892950734f91e91bd8da1646526c8b1fc612855251)))))
(b 180
(b 169
(k 0x3963d4f1076750c595bd1f4dc2a6128fa6e5a89b2d43924cc125c9ba0756a1b344ce129ea3e23f197688159e069ba8c16b6781a3a9ea2a478bd9531f40dda0e7034f59ae1)
(b 99
(k 0x726d19499262929ba7ca333902ebdcfd6c96a6f9f2b90b9ac9528490b4667aa5a42ed1be5dcdd3b53da0925a59f29696552ecf03)
(b 141
(k 0x2328fa6efd3cd1123e8c9eaa1ae696a96186cf03)
(b 92
(k 0x505213cd1552d0315d849da81cf40bb4b1ccfc84a32ac9eeb3a5a5de9690ca427e067e9da7cb84286f7b3aee0b143bb47313d398fecd09b328e6b919a5aa0c7261)
(k 0x5fe9276aa62e696b3c24f53f45a612bbace7bab3293e53f04f42f02889f29fc84e1)))))
(b 170
(b 169
(b 82
(k 0x5158354c5fe0666b3f3361c475827ea6aae84d0e6a676d2c12ac12a4c2c3a6e3d511465153b6aa40d153b54670a3f63)
(k 0x2d4733dcab3058f1265aa3a2ea64456ce328b1d4d3734afe22ac14dd2a0831d71f53488476c73763d674cd3239))
(b 99
(k 0xc7ca682107a52a4917ba969b8e42aeed2d5ee9ba643dcda78a669c8a9a5a6e81)
(b 92
(k 0x3a9336352c465ee9498222a3d4ccb540842e9f9311960ccc205ee6966e94d8e7a103373b69639)
(k 0x115465631634ccdd332a672aba9aae2aa8ea489fa5c91f465daf7137a2956608ca3e8a2c651f405253b5034b))))
(b 182
(b 169
(b 82
(k 0x202609dab7870ded012a68b87163a2a96405635fd531d59a90cdd33)
(k 0xa5aa4496c587394611943e8ea48860b945d194611d6a6549456f4dc5bdee558ca608ba266a939501a9a6e690b1ad4e54866e76876a6ecd2d56324d1d7b8ca99))
(b 159
(k 0x92c84a34651506b8a9da58936479826e99a304cd3f6033d)
(k 0x202813f55344437652a29828a88117bb3aee40b0607410edbba22177a2a055952cab28e06909fb190818a82059aa92e4f185a8a90a221537708f7e96a9914b48a7abfa4251a060337)))
(k 0x2ab8f265a5465034a481))))),
(b 174
(b 178
(k 0x11ecb264d72246ba8a1ea6ea59fc3fa848d14e468ea638996f8d3509b4a3051b077f0ea32adae6099b0e4e86610df8c83a8e837cbab0e4e8680a660996f98e9989404dbe6d1d4f17a91a91)
(b 202
(b 90
(k 0xa19856152d4511abd95e36a66c70264c67ada44c8ba4f8ce51a6a74cf44a133375d6f646826cc3433d4da08f4d89b995d696df)
(k 0x6d324bd9be6d9265385adecd317b9ea327ca64fe03adec6b12a66df518a329c21d46df24d5261))
(b 94
(k 0x25124475be639e2147afa58da610c2abb0e789ae0feab894dabb91aa12f64686fa86350dfbd9348d1b4465731a8daf19ba4533)
(k 0x3cdeca136d45245870a8d2d7b1b58e6d8a8b4ce77888ca7b93695496fcdc11eaf3c8c254846b2cd328d42ab8659a6f9474e924d0136434d5ec70754789aca537bd8da46b7d2377))))
(b 164
(k 0xb0b25352d587235192a56f3d4a108ebd50263a1664a2b571e24f8cb34cdb1226dbc4a98ecdc36d023092d3e552638993e4d331d225187f28c65a44c5a3a6faa4f531e6747)
(b 184
(k 0xb6a334745c47519a3a2e63ccd5708c8fe54d1d177cb5d37)
(b 178
(b 204
(k 0x27a1ea44b527a6b8ca9940c49069c74c21199bb7d226b87434d228d)
(k 0x232a9d0f0e8e974f14ccd717f5cd47c981358e9199adec39073a52d4656f36817493128c2f96ba641eadf488c24552136d0b4063a27b0734de251aab37))
(k 0x4cd9c37d193a52240b0e64890cf55531d4b474f142e6f1f)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x400080040100100010000000000000000000000000000, 0x40000000000000000000100000004004904d0010400000000000000000000000000000) ∧
ClosedState 279 (0x400000040100180000000400000000000000000000000, 0x40000000000000000000000000004014144d0010410001000000000000000000000000)) ∧
(ClosedState 279 (0x4000000c0100100000000000400000000000000000000, 0x40000000000000000000000000004004104d2090412010400000000000000000000000) ∧
ClosedState 279 (0x4000000c0100100000010000000000000000000000000, 0x40000000000000000000000000004004114d2090410000000000000000000000000000))) ∧
((ClosedState 279 (0x4000000c0100100000000000000000000000000000000, 0x40000000000000000000000000004004104d2090410010400400000000000000000000) ∧
ClosedState 279 (0x10000080040100100010000000000000000000000000000, 0x40000000000000000000100004004004944d0010400000000000000000000000000000)) ∧
(ClosedState 279 (0x400000040100180000010000000000000000000000000, 0x40000000000000000000000000004004104d0010410000400400000000000000000000) ∧
ClosedState 279 (0x2000040100180010000000000000000000000000000, 0x40000000000000000000000000004834944d2010400000000000000000000000000000)))) ∧
(((ClosedState 279 (0x400000000080040100100010000000000000000000000000000, 0x40000000000000000000104104004004904d0010400000000000000000000000000000) ∧
ClosedState 279 (0x4000000001000c0100100010000000000000000000000000000, 0x40000000000000000000000104004004104d0010400000000000000000000000000000)) ∧
(ClosedState 279 (0x100000001000c0100100010000000000000000000000000000, 0x40000000000000004004000104004004104d0010400000000000000000000000000000) ∧
ClosedState 279 (0x400002040100100000000000400000000000000000000, 0x40000000000000000000000000004004904d2092412000000000000000000000000000))) ∧
((ClosedState 279 (0x400000040100100000000000000000000000000000000, 0x40000000000000000000000000004024904d2092410000000000000000000000000000) ∧
ClosedState 279 (0x400000040100180000000000000000000000000000000, 0x40000000000000000000000000004004104d0010410010400400000000000000000000)) ∧
(ClosedState 279 (0x10000000088040100100010000000000000000000000000000, 0x40000000000000000000000000004004904d0010400000000000000000000000000000) ∧
ClosedState 279 (0x4000000c0100100010000400000000000000000000000, 0x40000000000000000000000100004004104d0010440000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 156
(b 158
(b 114
(k 0x4dcdf484a32ace71023a9a6839236b26f1b07d39922099a0b7d2f41ca34795640d4c28cb93e91ea29961df0d46c9123cb3a54b92ada67388f1f481265be4351b2459b33)
(b 94
(b 90
(k 0xa386a8e1ac4106b699a29e9be259bdcc09b3320dac248da20835a3c812e96f5b0699ad466891e4d9625d98753)
(b 108
(k 0x9ba0eef464c355d47344e746d0f)
(b 54
(k 0x5ad5a6bb4ca8aae43ce5ada3635ea6cb086d6c99ab73761dca2c96e8daaea3)
(k 0x20e69a3d0d2dc8128c51ab64fb16b5a36998ef569ae15b879beaf116d346c4dee6ada668db2d1e35d6e196ad35d026d))))
(b 82
(k 0x2a7070bad3024a8eb648849245a73735c0d951dccda489ae05dd86e7334bd3746da6ad)
(b 90
(k 0x11b0ab69d4d6b1531265a9c8d399a8f730a3a4a7aa2986698d35ba8f0f05195649a8ad32e4af39ccd99ab411ed912a3659972579a266ad628dbe2c28dd9c9995f732675b47c955ada737)
(k 0xb997427a94a3c49adc3d3306d69a3672ab55321e4691220adca3)))))
(b 179
(b 204
(b 110
(k 0x11d32cb50d75d92244b6c9f38447666448c20c75136cfe46b4c2bc8b8e84772e9948946df)
(b 82
(k 0x554cb4a4f337cd12f57128c147296f9b6e51b655b342ef2e6591e799a266b5d37)
(b 89
(k 0x32dca6d2f4552b47d28c8d1a45e8da6b97251a84395965e9728791a8908ec7f1ebb9554f545d2894b7c922ef1d9b9ae91)
(k 0x83976db3cc5cb7c5c6669685cb4cdf36e5287869973719b9cc1aea16996a8799a7285ab951d23512ab))))
(b 212
(k 0x819bb34a35548f35ccba64b716e868a2b5d374a5a67985ccdd9aad0ef8692923d0d4ddbe7c99b0f)
(k 0xad9697b5765c3951d969e6b7cdd2110f9e86fc3d01544f34766e55dcd4516eb58b726e912e6e6b788ec35295157723d375bcd74c8b74dca35bd57050ab4df2e61a558ad5bdccab33)))
(b 165
(b 194
(b 212
(k 0x40b4c344fe539be5cd541554648932e5)
(k 0x64c1243a175af4885d3350272a6646dad8b30e3a93240976799ca3e8cb9ad073951d2f4554891b5302462baf1f4cd3951d204125c8bd2e49134caa79dcc17a3d50932728b9ce5af475872b5234b))
(k 0x86dcc5ea1a4cb2e8392d41e7b5347c4f4b796a52a2d6c4b597779865ea3e83ccc54d29778d74a64a26696b4e3e19b2d2e42e35165e6694b4ce535e1b4b))
(b 123
(b 194
(k 0x2a2ef21cbb17677c74545a6779770d151869de58a1e5eb7c1ad6a8eada5c93e929761ccbd205bf3d17a50adacb91acd)
(b 174
(k 0x27b5b3e4ab5152946c4f6b62a33d56e96a3a370d)
(k 0x544c321a1f3294ceaac3ae60ff2537ca3133a8946949af0d334efa5b4c5553199a4a2e75156c9f35e1a668a8ad54523caf13252d5a47adc9f3367b07)))
(b 207
(b 109
(k 0x2e68da7aa9a96204ad2e54b43eb6f90a5aada71f2e65ea5a4b5332f5a65ca3e102a322cbd102b996e8fb4e970d15a4c9422b6ad28d025997b37)
(k 0xc751b640a151c35b2739b666c3cf337c8688f204e5264a12dd4666c1c4dc9f6f9e683af4839b621b4b4dd46669be5ca1e51d5359d835ad1f1292df666bace77a6f4b43da68d))
(k 0x3bcb33447f30ccd35ce10ef385163fa3ea0b4c252a18da96b9061358925baea5597a296d739537409c2a3))))))
(b 146
(b 82
(b 204
(b 123
(k 0x147335a95461484e7404992b543334c30948c2a28bb5b0e8243975b50147a8a26ecd5b184aa568478feab2b4a324c614de86e9)
(k 0x1b707146242e94cc30dce6dd15373fd0cdf07f6d9d2515be66c64514d72cdb615473518c2b51d26195a5a85ab7ccd36431d325291253b0d662ec7f37cb527a839ce94b1d4701))
(b 192
(k 0x2b52d48c2d6a256b6d3737c5a97574a5a6f9b62ab2c56a3274ae62a82ab2cdf1f286bd515918f51566ea3)
(b 184
(k 0x2d5960df32ce994a6fa9519544f6a6b689ea1b9756d968c848d15151fca348686d7)
(k 0xe961c488f5124615694690b5d370aa6196a30e5d4de02a8acc15ae730ea62735317359b0f2174a321ae9961c30cad6bc1d19a283a55b659b4db03fb6532799d273ace6f43))))
(b 94
(b 89
(b 108
(k 0x6c9742d22459254650cba29ce11930cd7294251d80a4397090ba59612dc0a0e24a8a28a6e6b1944d47603533d432cd61fc52d8674a0e6b8097e878d92249331cbf2529b8bf2e9fe4343)
(b 90
(k 0x7a95e2b37d1904d35a6c22ce7579fca58da2e89aa98ad1f46d14666cb)
(k 0xd199bd543404b12fce7234a18d139c7fa5b2c3d4fe4da9646a32808b9a96df3a4ad39cc3659b4368492bce71cc6d50c968dacb3594b43d07057be519a29ced13f926d7)))
(b 75
(b 194
(k 0x515151b4d74332d230ef36848996568943a096874b06550d46489b665ccc465b26396ab3)
(k 0x969973335cb3465431f265a0237d458cd2ca8a4618eef32cdf36e6659837d471931cdb0d9519b6b507f7793e63b2e970d))
(k 0x9b1b448dea8c9f230a8c8d202998da91aa6469ea25a30a8b9348c137af6c99a5f9ce136df659b613680b64cd2fcdb39c43dbe779cecbcbd2c296af8c96a518979bed93bce77accc930d)))
(b 90
(b 89
(b 200
(k 0x5146d0f421f5ba595475074d15966f9743a56159e9687afec384f596e937d07a2924174ad83d4c3aa961e966998b928cdf2a8da1ceab31c7f2cc6a3655b37)
(b 204
(k 0x8eb64df1166f9469b973191467499a61a129995a8e97223e9eb7cb92ac040ba891a4590d4514dd53048df08b509365c9a23dba5532b4aacb)
(k 0xa2c3eb6551734de0265a4612dc9ab5237ad4d191375caa2918d98c9a2434f92de2aa6ea2ba51d54cd165896ab4c3464516deb3c3cc0cddeb33)))
(k 0x296b92bd072ec6f898ccd01465b26d9ce7499646a8c7aa3291a026faa6a191a18ecb56a8a7330c3e4bb405465682e43a4a6034b197332429ba66458eaa297343235d2ab))
(b 194
k0
(b 98
(b 89
(b 200
(k 0xb977a42a2c8c6d41cb31a30f)
(k 0x9ec3c5991a12191a02e941cb32b4ab534652f07f65946a9aceb9a03331b44d8fe4594627ae95c84db64c739cb53441cee9a28749dcc79e946a880d73dcbba51994b2cab4b))
(k 0x51ccd6f32c8cb5ad2a0218ecb4650712987a8a80a66b5cbd2c465b214b87c34f94052d3451541d4537d435a9cc2e56a5186bad4a339ccd37d0136d072b696998daab))
(b 108
(k 0x11f5343c2027b748cbba50118d0f4f47f4780f72e491cd435ad2cf5)
(b 204
(k 0x4d9d21b655924735a95aaf16acb84796a86e5c926d8c2b916a05d458251e61a7a15a55ba4daa98475368f1437499a80aacc72550d248c2cb)
(k 0x879968f30d296a41515c92646619d21b64930c5455e8f1b4e9878e91246d2bd2d36d5b33))))))))
(b 86
(b 200
(b 180
(b 161
(k 0x11ed1123cfa9631b4cbd41ce91a2749be6d97a11eab2e4a13bda67f12143da65686fa42ab23dd211ec78397a919decb090c0d336595e252cb698918f461494495ca2ab5)
(b 141
(k 0x81a64b927d2343c40d3287a84b53bc4ce1a266b94752951dd28f0bd2491e40da691a622e49b2add2cd)
(k 0x3a4d3069d2df6839a298ae68799ac729c32c5cc92b92650f749b65e85c91e66c850769c7473a4268a0f0b)))
(b 108
(k 0x242e941c2d44a2ad032e49124902329874b06561842248a2ae51e40c8c11ecb1688a328e69909b859965aa02136cd40cb56faf4a28ef21c652561b0f)
(b 204
(b 201
(k 0x124bd34c2f53e3f91e65a063d2070f0c72bc4a6c8f96dab42add2699b261936cfa448c8e61fd1e232d78e61fd1ec3956252481ea3cbd43ccab9)
(k 0x48a3c6505ebeccb1fc7a6d8930d2dd0f0e9b8aaa8fa7a83a1f0b266b0a528196ef90abc59964ccb943d512461a69856b2cdb245195b85ca166dc352934ccb1d))
(b 192
(k 0x4746d8c22495ea896e99244b928a538749fd72489b65dcdb125f25bab436c6586c3c21cef86a0e949f60657da3cdb1240cb75cf9f619519bbc35bebd)
(k 0x8e85b9bf8742ce9474ba618c395f0327d3214542d1d3e5d2cb36c474f990a0e7db4d195688e9ac20755a2a52f9464156cb8691e8eb7d7a56cb71bec1a5f0d5861e6d)))))
(b 158
(k 0xa2acc698465f78b2f50f8e922aca621026d43cb5264bd7c886dcd9f0f9a297386aa69499abd6fccd0b2b6a0ae6969865696756daf8785cd731d5144799aa9aeedf10fadacea9be5a71b)
(b 88
(k 0xb9126a6a3b1612f8e9f3731b5971b14743cad124c7514464ca9e96b1d42d5e23a56a166f99a87925960b58d91e49195734b)
(b 242
(b 123
(b 161
(k 0x1335317397a1e91c6cad129819294f63a4f92247a1e40d2956d2c23d2210932515774f55b33)
(k 0x1228f2b67a8dba48da66878e923cd32b6971d5651f09ed2d1b74c2d19081c1cc774a320d73d5a99a1566b6993e23b4b46d330da9943d1edf))
(b 109
(k 0x40cb308ddcd7259874ae54534e965bc7421ed13855e0ad77d447f699214655154d335cbe4559b63f81eadcab46d5e2367323c31185722331d48d66df)
(k 0x47456a96266d32bcdb7c93659a4615e9934cb948dbf1946d0b0e9a98d3476665690f51434e1a9ea324ca1edf2331d2b69701)))
(b 204
(k 0xb35458e69c750146423d9613ecb5e9a68781cc81b6c0d6a434b72d48ea8a8f20632df1a6578e68c8c60f547244ad3350f27d96f9)
(k 0x32c492d43172f54487d6d6a9887cd4d6f31d1d43d4710f35d6d971b2b519))))))
(b 76
(b 192
(b 114
(k 0x10d3d43a6868ca3e62c8f7aa6f1d2321b6bf9438ba1a1a335eaa8be426ea1bba3e0fe654dca12ae8621a9523deadf)
(k 0x23b9f4c55128c28cb71090224b7c83a62465777c85bb2d513d5bf23051a6e489556f19428d672a922b7bb9eaa1c3c638b928c36df251e2d372a832e869b9b4a3408c2196c75dc7aaeea1be56ead))
(b 200
(b 114
(k 0xca9b86fae4f942c1fe1651a8a489f28f1244a40e4c1570b50885a851e249027c9543a6166f847716a12451e398df9b8a7408926d)
(k 0x555caacdf42cd743c34cda85a1e6ba3cc38c7475779baa66ba4465124569ae51a3a35ca3859f2810a3308a32aa6ebb8c3be4fb4dd773687a2ef2364c3d1b5be6ba1eb7))
(k 0x1969b89250e2c23e165aaf44dd463f9375b89240922216f540465a167a9028fb7d7a5535c1bed4a175351c3e67a778ada453713d9ca1eb76fddc242f91d2dfd493785a8b8b2a840b1cf96bc8c6d)))
(b 66
(b 226
(b 110
(k 0x9b5dc2cd30a3698a59ae91aa67f65865ba4d328e86f91de0fb56ba4f92d4a1658a1a1da6c714b3390210a462e8da0b34b50d1b1fd3248c8c9d23394640da74b46d22df)
(b 82
(k 0x52da6a74c4a304c9fda646856d15965ea32f91434c8bb28e9677b067db1c91a968d97a46e6edf)
(k 0x29c9b1f48d9464da86809165e9ae99051ad51936d2d7c996538a36fa1615a63b4d0f28d0b37d221fd0b52c50b7d7a19685cc4545a696a6687a3265be42330fa5a3646666df35d3273)))
(b 110
(k 0xb54dca535c1f34b659066ba3237c651b4d752e869948c0fecb63850c4a7f05dd2cfe51b2df2ad)
(b 82
(k 0x264fe80a326ba46591437cb2e296d72cab509286bd08dc75a66594737)
(b 94
(k 0x10331c51a1a65be5334dd31474651336fc650b1b6399463689b329ae514f934c8d1942c89232b7e3743)
(k 0x65b1c3ed6a698f651a16b929cdf0b9a1a626f99a659ae859cc568a32a86fa6e85a54a58e6a1a1926bd)))))
(b 82
(k 0x14b45b4d0b35c9128c35e46999325e8b532c34ccb569467f29e96f90a36587a7aa026b86d244a356932c7)
(k 0x4647d3d4650e7598ca5ea648d18e196ad7ca025ea6e8587c9368ca02b928a879324d88ecdd234cd5380b1d1e9111a10f21d9645936c724d0b4650148946b7))))))),
(b 176
(b 132
(b 165
(k 0x3fad430dce408eb5b96232a1671a9c4096a41942538ca57866b0d5658b1cf94644acab2bd19619625396e25c6394a599fc672bd1938d6ad5)
(b 161
(k 0xb505fa94af2ccfe4996232d14c7059cb4fe499d263ca41fd7ed50af39e32151a2a9d333ae0e5a832e0e74d15335443148540a672d2cc3ce3274b9cfeb7)
(k 0xe71194d8fe539d671c2cb5059b2d21749e6156cb6395e759ab03)))
(b 167
(b 144
(k 0xdf19618a74962cb3368ab097e8129caf194042c56f9125aaac2be026f97ed5)
(b 108
(k 0x18f011436a8da30f455853fc192ad4a5216e6f9652b356df191395b8ab57cdd908e62147f2ac73a2851556818092ee908cadd535bdbe3f9465792e628e707)
(k 0x4fc656e40aa68f94a9128a3fa7e8c88ca453f1149fa32839b51f4cd6e94a16cb20227644adcd54ce3261e0eaf1454fd0b8ca0ec5027ebab7584df4a4958c99a6388c9f2b731cbf749332ae0ea3)))
(b 125
(b 165
(k 0x1452d431d4539d710ecf34656140acca72ecaf1696394e7085158671b7e722051f3cd6f85a32ab)
(k 0xb30ab578e32bc18aab71d15374655385bcc9728cdf096c8d6a242c50a2ad6528ca16b3408ca999be57828e532d5754542cdf24556f9))
(b 90
(b 110
(k 0x1452063299be41aa6f1fd338cc051f414102b116602b4a3aa29ce8fa6707)
(k 0x53c1c9f40ac4e923caf2666f946719561955e7483ad6280a04e93e4d559b1c4ad665594e4b9468295e99b0c32e0e73a8a479f25588f8b279a127caccaf1b4ef4cdaabb))
(b 188
(b 165
(k 0xdaa34f8b2c73acc5124a72de36a66b718e518fe1566d62879a8ac722566539c68106d57860e32cb99ce35998662a66d5)
(k 0x59bcd090ce2ac0c50a409aa3688ca04710c58b6f96a52196b539cafa28b7c6666f9))
(b 181
(k 0xa2a3257d45373a47c894be4eb659ce1f2b547d8a6fcb4156c580a52e3276bf95f52d3b54c3e65a71dfd028facc0fe82ca52139df2809be4b9c6252f92dd01514e301a65abb80b556659)
(k 0x12f0718a59aa64b8c52cdaa5bc041968106d96b14af1ccbfccdf20895bbe4eb29e0220ec528cb337d09053b2d452cd022ccc5558811b4a35bc04d59ca7cf3)))))))
(b 196
(b 131
(b 120
(b 174
(k 0x719b26f8df8cbf438ca342cb36ec0c6e85b99ce26bab650a86f90674485bcdab74dc9535ce250815e6b339564b9c6b701)
(k 0x206032b42d0951c8c4055e16e57c040e30357be547338f94b4e728d0942d034f838be4f36bc642bd8e80a3e59a228582ba6b80abc9f2acdf284bf29e06e3))
(b 108
(b 165
(k 0x43c2ff0f9ea4a8c8b9e1e56594dc95033c8e568ea062ee3281072419220b24b9c61e81d6c4e646a5a3ac3867246329bc7c4ad8630d2e71a321ca3ad7)
(b 174
(k 0x16f33cf5bb0b08cd6db2fd45412f4d6ec0ce7036707195b8ee6388ee0dea16e7151c19d6f6f2555b245ba1fcaf28d6af9)
(k 0x5abf4f912d639b279844cacf54249f40d6a7337d190bb8c9be7aa3ae71ba7aa320f5464b2c3819ae97)))
(b 132
(k 0x10f2bd6a79bf4973d40e2bf878a31cc7f4cd6a73be42326b5796e0313f9ac6d25d6a7196301)
(b 90
(k 0x2670125cab036c055e5194e3e94a6c9e6c30dd5195e809028d8a309b3d4dd09c3c734b42b3691ab70878e26d808fe6e91a3bc21f6f47d5f013adc6bb)
(b 99
(k 0x4ccc71193890224be497424e330c43d8e0cf0f369c701)
(k 0xb542cf540cdf10195a667aa060e38ec04f940d3346c175c699c3c924f8406322cc747ca7d0930c4058703089bfa6e1c9ea50804d6e63be4fd38503096109130138c3cdaaf))))))
(b 110
(b 132
(b 161
(k 0x39ad45792259a4c20546a295e6294a12a9c1646a09e710e449104812e98a04b0f404a1314e720e1ca9681369fc1195ae0d4b3f83fc1d0f0df1936896ad50f46d672968796af5464ba61)
(k 0xdb013cc934644b6028c9e68188f29c8094e7f28e0e59bace9))
(b 90
(b 72
(k 0x1eb33474eb42c8389e8ecf965b1d192e67491e7c8525f36f3d55b878438de47984f54850139e32df)
(b 192
(k 0xf9)
(k 0x47e3adf2def93ac8f9945bd1a26e1d2350fa3a023d503474fd3748d4863f4b065c1d43a39027aa1f1b1263f8e2639833a50137cb22483fa3e932041d3acba328466069093c4760ee743cf54049ab3)))
(b 108
(b 174
(k 0xc1874a1104fe22912f908a4dd471de2ce0c7cdbce2c7)
(k 0x3f97465134212244498e1f32b27d07369193e4c7224eb20e8e711d22324f315014acce31d0628a1cc650731d3e8109f839be1be7493e0623303474e72e638a8a95afea1d1df22a67f31e0259))
(b 120
(k 0x43ce2670a3c75fa81a167ca1e5d20e41a1e7c93e499d681a16519148d119878390879158e3f9125bd07464a34cdf27129cce1d66fc64a14f8c26d)
(b 72
(k 0x41d8e5799c6129ceb37ca3236c3a325160e37d074cd5e2d4df3a4a751c0c5a8f937d46509b69f1f2076c7134a737d5e3382dedd38be41c49adf29d470f)
(k 0x4cc519068e95e2c8a3a0d0f47cafa59478d851c0c8343e6661))))))
(b 103
(b 121
(b 36
(b 72
(k 0x203373d4a143c5915e62a06878b27118691)
(k 0x336de712949128c8935c19a69209f2249220e635d844af0e18d4c915bcb210687ade819146927c911451cd53c1ade5938acc1255e51922738e207cdfd2b339c51f4dd8a7d16f2ca6665))
(b 86
(k 0x23443c595792e659c66d294650811ac65418da07322863614acb215b38914311959ab3)
(b 72
(k 0x2ca564fa06879c471a036720e879c6f52847aa0687a56719d250d140970327ce2489436f10748a16809013be1e3d5af37)
(k 0x1643a24862208d207a44248ca998d2408e2e31e652b5c38c620ce711f4e322a066b892c5073588fe1864519431164e2b3))))
(b 141
(k 0xcf031649f424913341b47126c7f4052251b0caf080b34e735acc3390687a024f90f7ca1228b034059ac5)
(k 0xe6f366acccb1fcc52ec2a70b62996739b6a711643c672c4916599a5185925428e4280a32879146532c931fd661c5451748d1f4a72546d087dfcce469064f99b6f54d8af9)))
(b 180
(b 132
(k 0x103071ad6067abac7a95e5896681b1c3face5081c9cc614b50f5a9eaf9)
(b 202
(k 0x31d96ef0c792a86fd444df43c519be5796663c0c37dfa2cf4b4ddd673c242be0e59823d230765836a04615aa1ef9)
(k 0x4947c966cd25ccb27ce30cb545f271a6f0f0bf7599690a1f0317f36a3a75a1e488ef59d03285c643d033349154d673e5eb33)))
(b 89
(b 194
(k 0x2446f98e7596b4b36c18e915896a8795e6d0df5a9dec516ad7)
(b 201
(k 0x85afcb51d2629be6d95e2ed220da58b1daefd11d65a1663853ac4c7488c76bbd45a9b616a2527d33658612ed220b54fd558a2340c2cb3f8e6b53d4932c5aef9)
(k 0x9137d8f070c75ab14e90f383a167ab5c0975ac1d8e31d6f35e16e3)))
(b 82
(b 201
(b 108
(k 0x19a6bc8d2d38d1916a4fb7d0b05961a324a81c632cd7c8be509fc1bef5b5a4c7708faee028196219ac37aa12509c6c707c9156a85895a0c673d58e0b422e026392e85914391959a89)
(k 0x18e5da44bf2d47f0eb4897e5accc18e44a7ca740d9618edf489b415583ac5be5fa1663a02668fee31f20fef922cc725ca75ab5c41881c04833350746509758836f87f1bc6d16c837c942c5))
(k 0x83c8501101659be10765ac5226d3340eb65c056ad7041bf51d35ccd5ab1419a9f1adbe6b8c310b229c4b11958eb3))
(k 0xdf2d4d7314bf42ca32bcb324c5798a1c4913694a163016b8668f3404fd22a12779c4651b566c7)))))))
(b 86
(b 108
(b 125
(b 82
(k 0x1457ca172360d0154c54e027ca327aa568d9d60ff0322cf319d073e68a2d14580892219034052e4a52b4bd1b07161a327196b45279011e683c2d030a2a2be4e645)
(k 0x8b46c16af94c4c72c880a167cca48a7347c3128a23f013d48b38dbe4a871bcd033d51985851143169646918c71195530a9b749e24890b75163754550d0139915f2ab))
(b 62
(b 131
(k 0x2d52d48d193d4e347414b1c9c72b63a068cab70139c146f95aa024b9c67a9bb0f)
(k 0x46d034c4c742c654743994a0e6b531d1d22839b1c7f18e4b8fe5fd151b16a046f91d40d0f3bc40d01a2a172b63a3219639b1c7f2bc5f06b578be39ad5f2ab))
(b 83
(k 0x71c7d0f40d074c4e90a5a05bf1908128a7e9e6819144d63cac082c740a842b6399158e4a8278ca24a562d054b505b13c736391502f9)
(k 0x8cb7cd530cb542ce31016a9ba8e92b0f0e946474cac1956ef9408fd40c47dc68cc04f3246f92d5aa67))))
(b 120
(b 110
(k 0x96a05435dd1f4cd5320d234ad0f)
(k 0x15e5a8c43f4c73e50b18a3c9504d2026fa068e974951b4124a32e89a36be56a8102ea06959b49510f8090143d198ea6291a5a246317c99c11a6d188a22ea7d5ed5))
(b 110
(k 0x2bc465464595e4198440cd6a3a3a70a561c8267c8ce8527c4ce3228d1d42cf98790243c8d204ce95804716d2e1eaf205334053e6d)
(b 109
(b 131
(k 0x38c406562546d114678791b4fce381abc8321e81a8c9f)
(b 161
(k 0x45124e6cd1fc6d0918fe55c6d291250a479022ac8136b2c0c4732059a3697e998c2a3)
(k 0x1567eb1d018eb2caf1ccdb28c46d966da0247bac879ea39a7a8c91e4f84bc6c730a33e9c636aace146606df)))
(b 115
(k 0x11b47c2cf34c54540ceb024a3a8f2c9024fa5242840c6d46f90369fe1e819ead5)
(k 0x20263a8c40e0273a2a779fa839e6a390b2153346d3166a564f8854ad0f1946d14352e1e8da667194b214e31959a4f8475de7ca7c5936aac4063a08b01294e31661e4fb558eaf))))))
(b 66
(b 236
(b 131
(k 0x37c1bf038c9fa2970b4b61eaf1038c88a5296a6198ea321e1fd1b5a9c6d7)
(b 141
(k 0x11ef531c0da9131dea719466e819e0e94a6e8110648a3ca365ac412f451ccb24191ab507cd0cdd42d0708af54161e28ccb2d4e9146428ce3fc66062334b214811955348906b7)
(b 161
(k 0xaf31ca33751910f57aec29c914751e74b2c1fd1e39a3651ad44b4b26d8cb3a5198190648a460cb0e88a851b61e1ea369fc6546485115aeb7)
(k 0x1033f4af0b7879e65d99a3998618687afccb2ecb753c2c1cde64b838a94a129cb11cc36a0687add9620ef543ccb474b557946c7))))
(b 131
(k 0x6720c16eaf8ca44c33140b75192319a59c70306d3d4a325cdfa58adbd636489c62dca599c3c18eb54055e619d68192e719e6d7)
(b 110
(b 132
(k 0xa7053c8d4b75a628e9270743d033a41eb07a9a1e8d852a5b97a59d6267979188da16a8c1e86f9)
(k 0x40c8c6fa467cd2cdd46c41d8a2e9e64054354d1b4cd23393d431502b58da0da91166961b6f9246668dc7420f3346d4b7c9d646c6d3159b52c9103597697196fa170335e22a46638b28d9eb0f))
(b 89
(k 0x5ab2ca739cdb2bc9321e539226b99a63c2c2d5e68795e66b7c41d625a883bd5ae66bac87996419226f9b66293532d432c4c7314a13d5aef9)
(b 82
(k 0x1b65199a3d5aea714601d91aa6916f9f28e9b618edf3751d3e596b1216a2a3a99aa68d99abb31435d4e33a369ba72819062c818b239ca0cdb29448cb29bb5dd60ba8346dbeb5)
(k 0x162974a46397ea322cd718e4750f8dabc146c306d48996c73e5625098a37cc746d033e55e2068da6eeb05d418b2df3e56a73))))))
(b 131
(k 0x633325c2a63157b145915b87a3a36acc1667f87946719332bce31b4adace0291)
(b 82
(k 0x9f38cc525c5b87cadca32c4b248c7f4f87ca8cdb66a1414ecb8399a7388ca14e75b9467198691)
(k 0x2453346c451b457825d8ebb4898a36a3c8790a8ea0621418f0f4058bb7d2ca2c7ce71f33356d22628dab7)))))))⟩,
⟨(b 121
(b 104
(b 99
(b 189
(k 0x29d2f7c91e358c2113d501155495623594e479aa41cfd4067a6e895a754149d4b185774bdf267434a99ea83847cf5377e899c351b5bd474bc16d821b89a6bd4df2e5131609ba9ba3e316ad9d67b05)
(b 184
(k 0x1f2c12ecfd40426777308ea599ae13560be58a8099c3e6ee9ea03054341cd1b484d727c857c9fa82a4a8a852df2c14561ae5)
(b 169
(k 0x4f490a7a739e253a03372ac39d4eae88b1b03ad0cf92d95b3e5051148e4687898a9999d05bb858b165ec14344ea5e42976808c24544f606e742d3948411d82c5404ce236e731521405cb53)
(k 0x1fa92cf495a7a9b9630143409d9ec55fa14394a6e8fa96e5416026bb8cf9))))
(b 120
(b 184
(k 0x41d15773cc872cc67060be53f2728420e9b609ce96a2ae513e89)
(b 189
(k 0x115ada56a5e6c4ade2bb9127c8c222e0c1cb33afade9ba0a1825b2c4cb20eb6750e798a029ba1a85a5642de627c83394cb2adf353)
(k 0x80c54c1136f3424892a205b4ed455b52cb33c706718339c69f1fc9d3a823a6c771ecb11ccab60a163952132d273bd151e6e3142589567cb044d42ea707)))
(b 113
(k 0x2a69bd457542d1b0e754c7f1148583a4eb348c14f07405cecb)
(b 85
(k 0x17e58891274e7152a64f8c319c731fdae81c041cac3488a9b0d3aa595305ba9986e5224f14152359b9c788b30f4f11d46d5fa024d9620f4e6c1)
(b 71
(k 0x3e60ee7404728729cd2748e0207353485ce78acc96a5e14ebf4e4732c60e809de71b2c7c9c6979450f65a73a82809e216644b9d011b5331d52713d77bc4bbaa66109b729e23a912469ce0ec1)
(k 0x3fa02b332cc124e3f90b404e727d6678839f074346d5b1e6a291b7386e42d4d3a0cee749cd7404f1658e729d013c43c4fe39ac58307))))))
(b 144
(b 108
(b 157
(k 0x297134bc9d4ac35a229e9be7798b3b0839053a358cd4498a08383c0497315cb53)
(k 0x101434ef42cc541d0542513095c053a89a8e4b4a9a969588a9dc04c541dcab108f27e02c106b4848754e0283946d7))
(k 0x2032958b94bf304890ab799de29d46439be66819b07799cc85095d4e02839fa8da4282b7c4168e80a8d629d))
(b 119
(b 108
(b 184
(k 0xcd799af1333ca322527)
(b 204
(k 0x2079b35d1349c224a333d271692e493cc712d26aa028fa8b3b24485073a8c5a478e23292e11e5192e77b953b49c6a44d0b53)
(k 0x50d2b115130e783a275349c20e6b739e615372b9cf340ebe8992428e0627a80a5aa32adce79842e074135d2d3cd2e71081d062685)))
(k 0x25683a266ba06ab21c6b93e81a8cef1ce0839b99c736f81cdbe8091d46b11e65cd374f480cadce42aaabb))
(b 169
(b 84
(k 0x55b950319ccd1567290e4da7266a164b946147555fa84a7014d7ebb4f9424d840e2a4147d0b335629d2441e69120ab65db0682a968998ab70f3919ca8fa8e8193947cf351d2739d1524f03a9accd7)
(b 99
(b 108
(k 0x206ab35c50d03cdc6d0d1af2314b8191e419626e9de8aa3e4fa8e91881a5d2d4050d2ed153bce353)
(k 0x1f4b11c4832068909eb9dca11b4ba66bf819066ba6e58a849113381906206a72c48335c925d83ad1cbb4e4d79b9032ece29d))
(k 0xa59b5223f92eb70e52488a145a1b948956d131c4f1c18c3ade6ba8e710f5b4d2d7749e764054b1fc673c4971e6aa99a6b924728d67147ea61cf3b44d2125e46b3)))
(k 0xe560955334148535c5da7260a8e3a860be50d455ca6bb144fa7693a269c8f96ba0a44acc91)))))
(b 103
(b 144
(b 117
(b 169
(k 0x4e5de989ae58a329da26f30c57796266a13470cd89a6262d3b8cafeb9a13331779ca6254d8a4ba3a9a8a5ce4aacec6bd4d35a28891d55399c0ca985a4ef03464cda2a5a17739b36031f)
(b 165
(k 0x12350c394fe3a93ec528c31535358ff4b07299b499a93e9ca3b131494e54baaa52ef)
(k 0x11337d090df4cd4b316aa2ab333163a2534b5d495435590a637b7cc3a291323ac528e6b0314ba496981a629ca22829556f8b4d55de8c855666e54ec8d628c589bcd2d)))
(b 157
(k 0x41c9f5148f0ea89b6c47afd1925c227073991613a44aa635c2c2a74583a430159841ce70b62b3419b4523c9f31616135bbc4c4fbbd298095540dbec3)
(b 125
(k 0x20f3b44c894a4c54ccc34d44363e52cc5a28ce44d0125d0b5666a8c8515969c9053547e0f03)
(k 0x4cc40d35095b16069f4a4ef47c8f61c04e147425694bf501588871fc9f4a44cd4284a569ca8acb272aa98a37b0e06df36cbf))))
(b 169
(b 89
(b 147
(b 208
(k 0x16ed72f4bb2b54b42c8330c84a268f9cab3)
(k 0x30de76146482a266ba3656a4699d24c1a2697a6624ad7396be8e9274dee62f677510f96597a6d9ba61977430a35e92259859ced6f4715a225234ed7a4b9ae3f9ca1ca49445674b))
(k 0xcbaaaf4202df588202756fac596908fe4bc7ca336c2dd4e5f986d71be272a3788754b99a4e4cd4755390b745a60261858c05be96a429c96e6e9763f92e5f9ae1de912fc8335cad2c4b3335b6f3))
(b 155
(k 0x1e6bd28c97314bf30d0b32d0140c4e52e207691476292f3951a5a80a168e91325cf1555015e94b1b43d4049d3c41d4e6a5ccd5ac1)
(b 67
(b 117
(k 0x4047535ccd3149c98aa3474a123a58a3233a8e9c8c329cb13aaf41cb49464f9738369d489399777887a6281054ee70dcf10f53aad)
(k 0x1ce9d6197a1b89e3392ea723a739e65144cd4584b0e066d906df019d4e9d20dce58aec5e9464b9be39cdf25ca39c853af4df47642dd19e65889599b6489be4b98acd))
(b 221
(k 0x2c54ecb40c5f966cd35cdd2ec7399662ab46fa664b91347e021536ba74c544dcec30cb539e6213556f889b9dba5d9c2bd033aedce6f9ae81a8c5f9766e95a598dd519be6590932cbb3857a37)
(k 0x80aecdd35d03314e120c5f94e62976852064f976112733c533274c5609baad0a75d856aeca7609be29e06161c6b9cdf25d2d6e9c2bd)))))
(b 119
(b 157
(k 0x55e32a5a565d92d8989f77b04396965da5e89b9c23d06aaa06df226ab8bb52d55516566f895478c125c9f40ddf0b08f6f859a3cb2cad5789827eab2d4a52577903072a451e44accc1254ad3169701)
(b 165
(k 0x2569d0b130535554634eb14951659591e13e9aa748f9bc4cdf3bc6f98a949de6bc8d031661ca3e2570356d2993aee47d0335d2b898a9acdca40cad27d134b)
(k 0xad275ea62b05251035998a4aa26cd0e77a893c954581a6adf)))
(b 114
(b 167
(k 0x183353e5453cd0b)
(b 181
(k 0x39ccf013ccdd05dc05624a58352d13849c26328e799baef042ceab16f83ab7de66ea3c44cef809ba57d7352d8b5fd617c9ea8591352cdd8fcb47ca5e6a8ea9d9e6182f9898c14cd0b5d98b19)
(b 209
(k 0x47d3eb10df4cd63013d5053bcf912d7ca8a1f51347cbb809bec125a9090ea29826fb7436d2d43a02202d54b4dd2ec8389a162672d55d392730142dde07547c25016f98af3)
(k 0x48501304e111960a8cc52ec4f9ba60a6a84a4a129a5a5af186896b74c12ec226b74b7c877ca4bb314df79d1c29e02929aa51a52709de8c84a65b0528d136e88cadd094a5e739))))
(b 104
(b 189
(k 0xf9519dedd334b132d0110b668ea3f9e6c507ca1d12435e228c28d124ebe50baba02404f93cd5995880a246f27462a029f09d99a8ea5be4dd3c5dec1)
(b 184
(k 0xb36eafc6729cf335ccd32d0103fa1c6b28e963a92a5db041ca7f5dd825d99ac5)
(k 0x21adb28d0b314cd3cc226964a976979de092e51ac7f2443d276662970d5151d3bd2f7887ce0cf10f3a19f2752758ac1)))
(k 0x869f25f8eab72ec6721cc51de6e8abd0d334edf25da96c11013756e7398a1f2a127c91609af23))))))
(b 169
(b 117
(b 104
(b 66
(k 0x448b5234d4ef2b672a8c9531433f83a1a8eb7a46a99d41fcd69a9463b878cd51e8f8b65d)
(k 0x1fc79a8a3f8c699824cccea732744f4ba9186d3ab0699aa69393ae705b11d463f93e5893608ef926d3ac51199998aa3a2298a6e50a4e1fd1a0c75560ceaf1))
(b 89
(k 0x2675516a769ca3a09758c74a33aaf45d0ba3092e36adc8d135728ce78a6651879b951d36a84738d63f92e449e2b3)
(b 114
(k 0x16e0cc6f11d624d94f0327a539f22273d444d69f0f1539364b93a4fb3438cef3353e4e92e11c6b38c9718d4e24c9525d6275)
(k 0xef55443a66a5a3273c0d234e4a093ad718c508c64a93ae51e24a8f96292e1a903509d42c46b598ea4699a4f93a4d94e0f3cdd0d534ec4ee8a93a37033344ec7581ccd42e3))))
(b 157
(k 0x5253a6e97a09d5895a5eb34a7399763f98b0b454598278fe8f30dcac6afe6284f54ead2549d30dae5ea72e70b3869ba2c48f4f9424eb6c2dd0b4854551d1e42a2a81a725e9c697)
(b 137
(k 0x21d5a8510a7888919c7f47acc3aa1ac50a7858c5485473f88290eb743467739b6bd15a9ea5a538909e2ad4350e1e26f57447c850d314eaa3)
(b 125
(k 0xf115a5394259b2d2d2c52123e819ae97)
(b 101
(k 0x1379992f15133819aeb4b2cf142c27d3a2ed5a728ce4b91e147b09b57a8593d54523444d756546e7)
(k 0x474eab5b6d728a5161a8ea5ae705ba3cb36b90a58a065ea8a971336d92a15b0d19c9d25d3903f9dd6651aba4bb95cebb))))))
(b 157
(b 119
(k 0x2793e5da8a62c2c12d89a74852f53e47b9c4ae1647976a2862cae2a97)
(b 144
(k 0x2266736d0540c9f133aaa0ac145497)
(b 114
(k 0x96a54873bc1df2d4655a4fa078113d2eadd2f31427d824ea2a09f99b05de53a7a22a479dec14a98b5512daba6a8687ccb63a41885b052166a0713)
(k 0x8936cd7214b3167212ec1f34b60a2a85b143c53323cef60a431912a62a969ea426e85258ac177860cbcef4851f2d))))
(b 161
(b 114
(b 184
(k 0x51b74874cd151d4a720c970a2cf533609dea59ba62a7ccd44ce7)
(k 0xc14aa7cb723ca712d73a762274b4f4514ed833509f82a2605b60a7c832b7061ceb71851340d152e8c150503454a39da1d111338284d5830551428ec29a9b7334ee82908b7ced5b23aa3cce5a75))
(b 104
(b 189
(k 0x52d330c1448c251a0a6d81decbbe93ec172c8c28ea68284bcef72b06660b6a9b05575bd8a751ae515331d49d0892487a2eb1582428db395ce87)
(k 0x514a3a56828ef99b05211ae10a876da2a1fd666287729c87484614d45751852e828c9cce71cea33bc4cdca93a32c526662a969a9858323))
(k 0x13e9992e9ab045f5823790e18ac139d4b4cd3e9a9ba24eb744cc556c9518ae5465ae95c8d03)))
(b 137
(b 114
(k 0x1d52b1d0c59d60a7890e86ab4cd40c9f019d5aef3161643a2218a9f2b48748c3052a4fab67582a07550e74fa1a84a07130c53c55a233374250d40cea91a42a3)
(k 0x4650543503043d15053bd820eb354f616908f1414416b67554e5a49d053bd2d4851142e46ad))
(b 125
(k 0x81a7d5542d1348545166087aaa7ce75ea463049540ce756c3447ce75e9ea9e9ae46428a8760b8ce730e0690cd4bb)
(b 117
(b 177
(k 0x10510e3a8f18290591ab50940c4152a4bc873c6829ba461c30540d4651d2377af48481426799cf41d686c581a5ee3)
(k 0x42d050ea43a9684882cd62697af5374b41d52ea3955254a2b151346606e33bc27de291839a467393af518a43a823191e77bc47556a0610e78ab47540ca30baa3a263aa0691a7d7b0d))
(k 0x72dd5472347c48d5a47906aaa1295c54b14651d))))))))),
(b 169
(b 117
(b 192
(b 104
(k 0xe6712541f21a83a593992a1ea3e1c84250b3c811d40ff4b40892518e222a028fa2428c57a584a207779a8ea8f8754a97661)
(b 74
(k 0x1266a4fa72a5a04b9849cc35544d03226962ba4435922618c24ea6e50b5d1d)
(b 90
(k 0x1772ab23125730bb589aeb89b68ea734b00e99442162731dc6a2c48f224925da8c2075f9aa3e12624913030c293d5440ce696c3)
(b 82
(k 0x164b530d1f24863a8c0c2c32c46b2c896490c2618f6970327d3748c30c9291847924c30a47ca7af5a5afe52e6e50b5d1d)
(k 0x15f478fa6194475021d6ad7a5ae661254a30872c8a28e91e3a93e91a241d646248c2a1)))))
(b 204
(b 132
(k 0x8f11993a7a6b31c932c4a70bf479626109ea44819396e349694b4c29ca5c7c95a3892e488c28c8ad588b14653d618b13ccf947d1427ae56196301)
(b 82
(b 104
(k 0x73923270393590e2473d31cb5405ca3d23e798a349ce52ecc347c5a61)
(k 0x10130ca327c28e7b391ecb51c45a9463887a1123d30c49244671c68b030c71ac7a47966338f65189eb0cb51fc671ece728ccf0c449d4633f535bd863d9846a38b951d))
(b 90
(k 0x55586f35cc5172ec5a033d4242b5e651463404c79edbd271865594680a546dad230c6936e8a4ed3d809471f)
(k 0x2071f0f53947407c9c492954496e34ab493851ab4e70f49f448e24ba3a59825e724f91ea2a3e27a3a3113581aaa8fa3a616796423eb5308ca4a8d24f51f0c49518527448e2e5))))
(b 132
(k 0x4ecad15b93a1689abe56e46732622baba8aa3e9aa82a4a72974dc2b562479f227af53e6762c2f930e4745085b951f61891c7d1358ab701)
(b 168
(k 0x15b67d374e49eaaa89a3a9cc0448dca9cb9cad95b47e7a56df298a3345)
(k 0x12281ced5f5ad5307a5bd6c816a49d93e47d2744d2244a3a1425d15bb0a6a899c51f72acc2e69138abe93a5e54c1d8fab613b38a0251a169aa5e8fabe73e0c80abf1356d029d)))))
(b 132
(b 121
(b 99
(k 0x3eaac8f1c50d13d47a067ca1a81)
(b 71
(k 0x122b1a4c052139cdc48a6e5f996a2a3c405864790250858ccd4b4ec25b13bbd8532ab17f0d)
(k 0xe7452c4599623e94e7ca74133015890250a06ab4341cd1ea29ce4195a26423cc2912852d39c852cc7f5893a87)))
(b 119
(k 0x39d151523d0b07129cab21de6e727c122b1278b66585999e589cd6a4f8b31ac71204e533d1f011e6739ca08fa2a656607335bcd224053b2654b4e4ab39d2367a5ca3)
(b 115
(b 94
(k 0x6eb9d3319c4e5333fa16a74dd450fe5b91e599469b93ab502ed15f25394697)
(k 0x47bcc9d0f32cc9d4792ea595a1d50a51adcab3945694e4a8e2338ee4f84a9456a4192e1ce7f215351843332c9525d1e0976dbe54681))
(k 0x36c162ab54d333f5b679a46b53e50139ce1099a293e8084caacb30853089e408feb7434ad538a5adc5b94e7ca4a70a1b590c286a8a58a6f111457ca3e9bc8c21562ab2064ce1a58a269ba656acb))))
(b 192
(b 126
(k 0x11e55a06c7039a1ca363a06b14351d0a2c0d8ebf0e679873475624e9021968f4dd3e8682c5bf4543606b5)
(b 90
(k 0xb143a9c1df5551562c725cf33750d274db0479b6cb28d6273a1a5593abb)
(k 0x639bf0325c16b0340a5a2b4952c42066b2ed5a8e9324fa04fecb04ca1562739e66e92edb044aadba4f84fcdd3910d63c0d02a3)))
(b 82
(b 204
(k 0xcb27ca32d4cf36c31d2256a3add0b33599e28a67b95865f93e569766dbcc31d66569465d9b64b99e31ca327a61976b336d0d72b9c28ab39c9625f8fe5aaa231d46435390b363d159703)
(b 208
(k 0x2adcae72c4b547cf30e50e531dce714551fc1acd232b44557740f3e97a2618f1539cf32b8aaa6f9f44e160f3cde7d7744e3e85)
(k 0x2ee72cdd5f1519b9ceafc4c7287aaf88f9cb833cd13429672340d2720673a6e8f87a0e7b0a8b8344d1f59cec1cb0540f075b)))
(b 92
(k 0x5fa8c48a8a4ca6e82b2c4798658996cf)
(b 182
(k 0x244cf59d45145aac8cb713f5b28a9bb0e5bcec24456b3d1340cb74293a7296753080ced225195a8196e163553751d40d9e156e727cb12ecb536dcb4b)
(b 62
(k 0x2c49d2ecb71be4f997030a5b3d2e4f9624e5be6dbcc48840dbec75597e5d8974856e86b7459a469da265d8bb30d3a8696e82855b9503434b7a5843532b32b503276b6e7)
(k 0x56a2503264e505aacc97215e6519b65d996206c72c4bb2ddce18e6db9c9f40cad2dccbad9149d))))))))
(b 119
(b 117
(b 82
(b 204
(k 0x56986aaf537c1bd0e8895703395050e54ad5540cbe0c287554951c4de35ce5478ad5dbcc5d843dccab488626b87a184d749c89248e256c049f)
(k 0x26715489caf51358aa330335d131ca6fa7a96a6b05030ab52a6f93735e5e0bb4ea667189bcc2ed23c195a728f348d777789f0e59acdcbb48e2701))
(b 90
(b 204
(k 0x19f3349d0b37ca29bf03425051099fa6ea492e81a5694a5a9a90d40d091acbb4ae6621a6135e8af322611f732ecab4a4692c8620d39f8f9ae1cc7b1c4891ad2b01)
(b 182
(k 0x27787020b55ba8e60286cdc5dd059e9eabaaa6aca2723)
(k 0xaabcd335153d35d0320a8689197733809ae15591ccd2b44cd779d8459ade9192a44daf0b1e69da0680a5689847a7b016b97757d5944e6735)))
(k 0x4a8c420a9528d2318a026f90e4e96448cea3e9ae4e9444de66959ae9193523cdfa598419e6ac3a2a172453893e3bd0556872c15012ce461737a9251f144953941be069195a311c69689)))
(b 157
(b 111
(k 0x1330955de1a588b24ea442561acf)
(b 93
(k 0x1af0145533435375153f42c1c566779be439768127c95091b5e26779766f92a8ca6e91119cba06cf)
(b 141
(k 0x95a8a3993a9b90a8125452d6244c80d2cf55fd034ed0273a4533)
(k 0xb3408d64e88f6ba8a4a93e5dc2c47852d032b18e5da5ae540d664f92b0c755a7a2ad1f1333dae4ac042ce268ca9605da0602b3275ca5684b6569e8ba43c4c23e274b33d196b92ae7))))
(b 165
(b 132
(k 0x73a658e2f91e3892a2cc18e7353a4696871329a89aa44e52051e388713942c5569163c4c9f)
(b 97
(k 0x7299ea32e458a96948a340a4440a3eaf90a9d)
(b 147
(k 0x89c949514b4d65681b7c21287599721032b40dbe1564ea526acac6a956a0b94b940d46c70835993a5852352e56296b326491215ca56972bb)
(k 0xa35981f5463392243b1ca7a58be4ac0c5199e56922516065c9ca37d03274b344cb928c94b951f63ac4bb))))
(b 141
(k 0x10325454ef4350b4cd2b2967392a86945415534cc05f5ab3e8a1cea2acc852c49163d2d0303)
(k 0x13d2d4972552d29c65a065c976519cf0d086c55464884dd0ea32e5624b840a1aa381809927cb5fa81a8cb942dae14b92847a1d2b2449d96a725dbf4a5c0d13415cec7)))))
(b 109
(b 184
(b 132
(k 0x35452e1a8abf511255133742054bbb92a27aa11514f58e815d62667a3f01484202b31767a9099e102c143881518c11c4e52652af9)
(b 117
(k 0x2cae5a9089bb99e6fc14205392e49f4a8a112471185774e5de679bf3303d809ea599ca89c7c3d4c22899e4f96e389023e41de7f1847a1283d18a250947cb733d5a44e564b50d255cb4b)
(k 0x8095a95ac50d3e53939433dca4f9664ac54b91397a9f227d39678515f2895cb742258e4b90927d9e569b62cca133d724a9caf3)))
(b 194
(b 132
(k 0x52d0f454853314b86bcd1544c07f6ab1cc147ce132c83438c14a8544fec71e6c13862701)
(b 157
(k 0x80c4c954cc309cb4b60a04a120c992e447e0aa5831474a1999054bd02cf)
(k 0x4040996fccdfa15567ccca33960282ac44293a5193e6d92b152e45ca1222ca32e60a86b7486a667785cb7515828e50409d5de89a2255d841cb5940c7c72d2e02c1)))
(b 189
(b 157
(k 0x354d71fcb7274db077a2df26ba3e80b3c9507ca551313c5db0a3e22644c04a492ef9a5b04df)
(b 132
(k 0xa321d212653b4cc8689b1acb13558e5592a90bf5131462892aa5ad63050e106876388728c7f25532f916b9ea420e255b1ccb176261fd2b01)
(b 117
(k 0x56447e3a88c152b3bc1d5de5192a3098e43856a1cc739696f912b4a5f286a26095af9d4c728c879e8cfd2e3f01)
(k 0x11f2540f530a052947cb76593a20b292154b3d4f9063bf6568e9eb3367ac409795bbca34459e7aa1add))))
(b 117
(k 0x5863a75266f94348747c414ea88a7a43d14ab3cd391036f9f21bb55434226074511294be50e5150d10ea2be6221131d3e5560c27cccc9f2e4e51c45d61a7ca25e74b)
(k 0x41a7e8b032fd1f494b92ec9ca8a4a5395160a909de86b7452dbe6a8fe90bccf9)))))
(b 104
(b 184
(b 204
(b 117
(k 0xd7204e50f45d1a4b7012be5053ccb25b9ca24b3d012a279a1212aad8bb7d3bdf25da168098479a1613d466aaf586a56808a29e699e5c40b94e75c42487ab89cb5b4adf289)
(k 0x73afcf32e45c8ba16ef9519de85962dd21d0109143881225053947143491519de79b1c1ce6132cdb12502489e6bb))
(b 132
(k 0x26615bbfc9ce554e7aabbe49b90f0142cf30cf7c9e721)
(b 192
(k 0x60942389b640a42871ba5dd828092e659627e93eef0f96e867465051d582589024fa8c93aec21add5c9761f3271f2cf5dc4067a5cdf28927d8295)
(k 0xdd2fc47e7a40a42779e6c72dcc19cabb1739b89eb0577484ef2eeb705))))
(b 189
(b 117
(k 0x2033d4acef0f421ca33bd121f2254bc872559ebbccc04944c34f31849e8c3117a9de102e5184a380839ca4d725cf339d3308163985f34b0393950248818d6d332559e3889305)
(k 0x1326d86127d4653996bf33c244b143a5e65812962591149f35c39461a5a5e82a0546c7))
(b 117
(k 0x20b5b0ef678ea3590e9ea5e5d93e1f32f184ef44ccc05939c9d223483e4f321ce69127c8d122691fc4967831be42d3ccc214581c753523e77c3418666f326630a52a2b06adbe5134b)
(k 0x3e40957cd2d7251a0682b74870616d972bb))))
(b 99
(b 184
(b 132
(k 0x434205535f9620eb5b25ce533d8244d6e5cbe50b)
(b 117
(k 0x72bd53d4ad091caada56f947c3e47133d724082ee1a52df3554e5233307cc055f67912389cb05)
(k 0x869665f8d521ae51c4ab2e576e71ca658853950563a665cac4b7099aec73195225f96610665ac4bf2ec71409122cd6e9f0bb9ca563096e1f30d33cb741572dd)))
(k 0x27cb13e4d5434bf0975b99e5597e86b746f9cebb099c36aa3aa5a959ca6ba064cc7537d0d42d093d4d79a8adcfd3b0e2aaa5733061408aeb293e3195673873b55119ad2df2c1))
(k 0x598fe6db743cdbe3cd2b73aeccf))))))⟩⟩,
⟨⟨(b 88
(b 109
(b 110
(k 0x429d4ad27c2a93a40d83429642090a4e8cf0758aa5d1c6093a1547f274a31f0cf2ea6e41cea25c9f20cf1275370c19b9b6752084f97475314a23041cd829f224f120ce26d)
(b 98
(b 132
(k 0x3052fbb9068740cf907f30646369e271a547ca468a9c69ba066ea8c2a687a0a6e9da3691892a6e91b2cdb3051e13b65c0d2371a2b07)
(b 92
(k 0xe347475309e2c1071a3cc23a9e224ae4e5)
(b 72
(k 0x3041d4f34e5016090a9f2c4dd20c609c683c751b14660a026f9972b039c1ed2428a2b051b71a0303)
(k 0x2c4f30ea9595ac140c9184ee06c171946908ab3cd0a10760b8c854e84eac45cbcc3cdc65ca468db06de59))))
(b 126
(k 0x54c7d20c57075372ac2253655a6e6d394450b20b2e335ca244a6e9d0ba1822cbbcd74841cd12799ae9093e6b22c45aec6226e83b051f1f283b5cbb3090ead)
(k 0x2e4358c20827797239954628f8ba2490ec10918da311d4b960b140cec17193e9d06699649869562e44938d4b06b4b8c25cab58295))))
(b 104
(b 121
(b 132
(k 0xfd48a1d2f38c7e94297a8c489463888230a5f07)
(k 0xc71667d2cf124485091b888a5d8cf379ca979c678dbcfd122a585c9463946cf114583b04e5a09c6b2833e9651b9dfb470e57e8c278982979c71f))
(b 115
(k 0xb72e51b0a3188e65b9e228d427295437512611e68538c2492f20e146b91cc62509546f1751238837a5431284c271b04d7)
(k 0x37632439227794671ae507048a32e7679ca4a9babb2c41f32d448722971941ce335c958e8779a48912454cf11ba569397277a4471284bac1)))
(b 144
(k 0x912e4c12c4c51e6449426b8512248e92a6ba8471609fa4896263aac255824f820f8325583031356091ea9bcd426b9fabf)
(b 99
(k 0xfab91826798a07ca4e32c131d42ab2c4183234a89537428f1962b051217281b750729ce5454c7509aebf)
(k 0x474da8d9e2c136d421c53aa5a3ea392ebf0e78e98e2589d1b53e4192eb735c395760c76baac36892558e64eafd42488174bb48aaccb29cb131d6e85)))))
(b 109
(b 110
(b 132
(k 0xafb05212426287c9c67610acb89cb515055b2e02799eb370629fdf233e0251c8c13d1e3fa0208f36a9c8324d9623c93284b160a2a2b64149cf1135152854707)
(b 72
(b 114
(k 0x157a0e2d475ad1f101a0aae90d0cc51f2799ea81843a74a3316833b09f26a7281903a0a1b13077c15014f93b41e069098b5b)
(b 194
(k 0x21ac12c4fd3d44ebcc559824e9e64f9043c5824e945051be4e99651982a1)
(k 0x51c652b1449b23c60a8495882285134152b2e9e2ad92b3055b40c40d464e904935f18462a0e51a324752b50a1441e2a809de909b665a0aad)))
(b 182
(k 0x7a5d15449184a30415be5167947232b437e3a56a74105033cc7722d9e89996851be6e94681a0e4050744d05484873c4a35887316513415013c4e12253ebd)
(b 62
(k 0x9e931045ea0d4723c8b19e2ea264fd4756d7a908c3050df5ea0e40441609e69d04158a0651851905ba85)
(k 0x41e4ca31070517a9d2066ea142f51651a0642867ab4a348c58a14f120842b6c24cc262b04cb09f4990aa3b084550ab13cd0645)))))
(b 114
(b 182
(b 92
(k 0x246e33c4610f138c6d479828699aadcdc23c3a0c8e14b40d2e4e32880de8671864b29d0e381858b062a8699a5c84ce771d3c4b93351e49)
(b 96
(k 0x13e8f101609ac871f4a325a8381ac747d6f946b1)
(k 0x1a4e6a716443626438f33749f6f8d68f13b54dba11e5538ca358881d4ce3609f44590341d2d3c50544dba7186b15d534f84bb8cf3405051b4493750723c3d1be518c58289)))
(b 72
(b 167
(k 0x22716b3c152f0a0a249d2870686d0d470a1609564ea8e305413d6df3b27683d6c505aa55a0e11938716ada25672c50905971a858256d093d53b33)
(b 202
(k 0x232b3a13332750550d5b0955898337)
(b 195
(k 0x2ce9ba1239a768ce0c4f62b4344c41dde8c91950557849155866f33)
(k 0x41b7c572742fd1e70a0251b04c50b14291e419cc8083cd3ab14dcdd0c280b04abc1855a24f52327cace83a1a7ae2c80cde671d))))
(b 83
(k 0x2ad16dd4a51540c23dbe2481a51ac4d5042a3d62246df4b497414415aaa341d136e96438c250f4976f9965c916374f32487f40cdd3c4f3405aa95)
(b 215
(b 92
(k 0x8099a9d15c8f04bb8e06d532c0c92e0f45b14461126662b7054ed333e9e222b33404974e496c1)
(k 0x7323c2adde4b8895198a4fb74276026d89d5191eb110127503073a0c1489dbd0d56cb212e8941ca32748fa38e128cb12066b374f923e66c1))
(k 0xef09d669be51a2ab11056da2a969be4bb747c9423bcf94663ac128a9493ed1a2a6697295)))))
(b 98
(b 72
(b 144
(k 0x1032acbf354cb41cd7434868f3157394ed1d779ae95a12519be2569dc551355d3327b458194549d6f16b77a1286cce0ec1)
(b 194
(k 0x9d0dd9ca028ab3d1d27cbf1decb254a3047c1d5a808c1c148acce723be56c1021809e2d7)
(k 0x81adec13753933d150f395a0aa1ab6999ae1bec14ed7d8b0a1b5e1a948d755a14608ba0733f92ec136ccb505de0ddc5b3c31733778e6a0a4eafab647b060ead)))
(b 132
(k 0x83a8c5052e4e9b63fa2a47972419c43e5468ca2622a9d23e0e8509ec4e02869461829528d157c8cb4560f23089a3e028aa1a79cdc45582798732560243a42419fa12760c0d135bd234cd254360ee3)
(b 92
(k 0x2e4277231747a78b042b9729d1045c9014346140d823042e49740583434eb8c83)
(b 117
(b 215
(k 0x77b8d8748c734148399e4148988b234bd074dc5d2aa763093b6f10397a0a4ed6c3d3c49b9c61c4d638d4691830d555f0f5695051920b3718b60c4b23275df33)
(k 0x4cc4cdf21de9783ab43bd0383a02e31741074be36de37d07ad93a41c25e5a83b4671bbd1337ca39995d37))
(k 0x172db0cf40ccb39a7c9728d15274104cf3f9c66d90737d3756c59334db399aa4b9031cd46082cf1b6ab9be4b9653ab11b626e9723cab2e59e1236797227aad46dd)))))
(b 86
(b 92
(k 0x1964597251c341255a8c8ba83872b16464f447385c6c1)
(k 0x3752e428eecf2e477a2c9f32c11507358251640d6ab208c5de2e90e41c25d3356cf120bbc5d21cdac10e60ae9726c7328d82419c60ad6e9cc38e068ca0e7c84224b04dac5))
(b 96
(k 0xd718315d1f28dca591b41660e059c3c7d0a0e8da41cdf4246fa0f1f3bd211f5c662944ad4dc25c3a1089242916718a28f86b1a5ae3e820e1b42ac49713e58916ad286959fa908c32c5074bb8cb241)
(k 0x6e9ca35a5c9f21c062c127d2e4989208e58a5cda419044860a838424284a43899bbc930ab41cda7190a9727c82590da83982304368ba9720dde0da8b20d8a61))))))
(b 121
(b 104
(b 163
(k 0x4549d2847332cc5051a759e3090e62996b12dcb91dc51836b14a39698614eb728cab23e0ee7)
(b 190
(k 0x32f0556d3310a37485314e320ec11889f2ac83b04da891464b8fe659724e90aa1)
(b 199
(k 0x732749732c9f13ec52e4508b2369126ea1a4fa8c379127c942818897787350cc556cf1414974ce0ec1)
(k 0x6139a8c890a333d2d6e851be50773a3e819ca12e6b3bcc579825d3367c1cc521c9d47d820c1309decf2249d314df53))))
(b 144
(k 0x3f6566b9530a36bbf4ef48a2637ac52f1c4c5)
(k 0x3046f224fd244b10afa45531252f5884e946b123c0c64eac50afd50912628f323c21563411c429cb1a3bf49f3056f0702096562051ac4497ecdc7148a5ec3)))
(b 115
(b 114
(b 117
(b 92
(b 199
(k 0x20f0344c4ba7ca3374ef20ea889fc0cf156d3e9da743171547507999ce85ad286d0c51606b4a8e13f0547666f9)
(k 0x47a8a73d94f3434f140cf93bc4cde6779e28193323cef414f1839c72f1079dabe9fa2a9b9de7190739e861df195555f4dd0738e671d))
(b 169
(k 0x16116f9da46a9a86a3ab6585e2d496447a86ad88923dce6d20a4bad31f11e97a3e2c91224c8f224db33)
(k 0x9f40c930899f899be50343cbcf1036da67e9ca162af035a52d8f9e24b54124d6511e509131d99c4c2666ed06060979ad04937c91e78a8c99a1a858f93cd478ea06ef)))
(b 137
(k 0x12e1641a3c5d21c6f11eab09e2e90e97912a71075391e43a8473a1696aaa5b9de4398a9f089cde5ea0a3a44e1a9508f97aa65b95651d034be1aa3)
(b 157
(k 0x11541cdaa722c7f06d439de8f13347472499134dcb72e9de62a7c73a8a11e6125d3f44c7f27d559b8976a885c4d5b4561a95)
(k 0x54562e132d214e52d42c40cda9694685b9c739628ea1a439162ab15504b744d034753ef909783a268190758a4244d2d4fcf9738a2c0cf138d2d3e5072c52acd))))
(b 110
(k 0xf31e2c112d7c896be4f1415ba7ea06539cea307c99ee736ccb4786bb749d33ccb42939082d721d1547d035181fd5a41174710d79aa16174da8fa3d8307)
(b 98
(b 144
(k 0xcd04acd5454560696946778516069712f3383b044e85153383a4d1d60bccfd)
(k 0x6d33cadabe9b8a1974da91a66c108f6d92e4ea1414336913074cc876090a5cab423cab6e92a4ba06266f94146d40c1b5ca99a73076093aa3))
(k 0x10b074dc493e4c123ca312318546619e6051d0606c1415c69521a1890a4a828d3e4abe451a325c91edd3347c8ba788c54cce18c87ca8e0e918dec15698689))))
(b 114
(b 137
(k 0x25adf1b496a266f86d18e0e5d3bc8394696a3e90a2677a07531132b60e8c882cb507aa97281cbc44e5a77a6e2668347e0f1d)
(b 117
(k 0xa344d190d677c1c4360e6f9868c96243a266f40c41e063f9628ca4cf90839f29f516aa85a3e7895581cbc1631f4383721d1f17e266f880a9e0e3e50b51ddf1d)
(b 157
(k 0x11ee74bcef30cb13149f41c779f290a463bcb183b6cb911e4f847a4d62df)
(k 0x30dbf3921cd5435034b51d25cf946420f1d3e54e20f03087479de92c75beb122c65a5a8ea1a174cb39cb94a50380881b8ccb1015152d7eac4db3bdbe9f))))
(b 119
(k 0x4fc1cc109f80a06739e618a5ead37c7e862951c63047341ca3569be42a2418e0e71838e865d3f52a91)
(b 144
(k 0x6fa841bccd818a1799aeb93143cd07405034493a26677a031d06205339d94da6b9bca313339926cda3a2eaa7075098ac1)
(b 104
(k 0x12d404f327ce725c82cf1de91a4243a6e51ae44996ec510b8e8893e4f197a0a0f9978844ce3a508deef9698a0c431a84391a47183a46c1)
(k 0x1bab902fb754291b04fd494cb404df1ae23c36cf142a4291b749f0b173b2d6e4a93a274ef2258266c1cc5))))))))),
(b 206
(b 82
(b 141
(b 169
(k 0x202b332ce936ca926c59a36b18d4d851ba3a969109acdec674a166da36a5ab44dbb42c54794a66545634ce6ea5a36cd)
(k 0xad2d49b3b4a7334b32c54b0cbc6c89b8a027a952309da7b091a5a8e569478da342c4a3aa9d247858c654b28e8cc6ca9569b616b1932cdb2a5da80849af48f29c53aa4b32ad9b29))
(b 121
(b 99
(k 0x122d32fce70e94895b07404ed0e9839da9e9de80a9729)
(k 0x3a5229b084bf2948d284b5186108769fd018397eb3090c6ca3c1c8d7496a1218dba4bf41d5acb074c84ef21ca752d01065c6e4329348b1468a5907213bd7e0ce80ac487284b529e0ed3))
(b 161
(b 187
(k 0x5ab2ce139ca32fca73b42f642cd0b541a42a5996769d2d3)
(k 0x2c4cb224a724254aa62eca72d6367b2accd11b5485dab5ae3074769a968d28c9995a34ca332cdba399b070f5569da519ae598c24699a53873ab4753b4cd35cfebf))
(k 0x2ecf646b4ca903caa51a5eb6cd12cc3f97a54967072fc2428f749762fc93235071d59a1fc9b234a936d4f0b))))
(b 110
(k 0x48c75a561d574dc0aa79185424a4f91ecbb3449f3650b28c8d93e54a1e2325d6ca0246b7d2264ddc4cd2950cd31ec9f3648d2a519488489559f2d4df28ca90ffc1947332331b3099347)
(b 103
(b 141
(k 0x3f8b93e92621f2927d12bd1d279b068fa6ea3880c7e0e46d475250f2243fab50194a448d)
(b 161
(k 0xaa4a44965a166d9464684a44b7754a85471d28c96a5191ac92aa7093e51890ba52d3365246a4421db6779e694a0ebd)
(k 0x41d7ad32cc485d24a857b24bd83946689770b1e625ec1c75a65fa52519a27785fa852128c9121cef345d2b9)))
(b 89
(b 90
(b 121
(b 70
(k 0x26d5135c5534cf54d50727a6b9a6155be83a97012ec485d2a59457784d27d7684a0ecb)
(k 0x10904f934426cddcf50f5c18ba2cd1c32e666fa02358fa90a1279890b2ca31cce74060e1470126db20efbba6f0132d3e39))
(b 141
(k 0x491a5371fc512a455026aa6c62e87a349122ad1c46696d4aa632d198d8129a45144ddc5c85cc64b13d47f4065212974b2caf2c60e1631f2e53e136af385b239)
(k 0x61c1c41da24487f41d1d27d96f907b90b064fa7a688a5bce52b9)))
(b 114
(b 141
(k 0x26cb91ec2aa8e1ac731146541cd91fc723da542884a7d0fe549365c8fa6909f978659343d1ea652a4422bd2f0f5012288dae5430f4d20f42e65232d2d0b2bc7289)
(k 0x5151b29cd91dd01384808d70b07ac6ca969929659ce519c2f9))
(b 98
(k 0xd154a9ccb0d951874a247f65a6a5a9c268be43c9123f8d245966c7065894f23a812d5279034752523a956ee4683a9548d288cb1ec9f2247550c8d978779fc6b25412dd2929de3f894d2b9)
(k 0xb1c2cb32346546c475a23493d344695c927092248e8659e51d2bdbe5398e1632487adf28c8d42c1256a3c91b1b5c8b91e46fa52839b2448e566c9))))
(b 75
(b 194
(k 0x2f44bda6859b2b951c080ccd46391a5229796a248aa59b1c0f2c94f99a568c22c74942d22df)
(b 180
(k 0x16a56aa42b4c7bba8e5d99a839a2859be912ba8594e196d32a434572b528c8d7ca848c96a65b2479898a2b2f4a52116b4b7ca0e1367d244956fa16bd)
(k 0x1f217287d2d014896a28a1777051aa5f2639a7090639be39518b95aa16c9083be509548df6498e28cdf344b948d1c9090b2e6969e9de092952b48924483a028cd2dbebd)))
(b 114
(k 0xcb4f9c28909f6f94e7a86c9fcbf224611ed72951de51aa43f94e4d9465481fe9680936a3a55212a4ef5c8b127ca728c7f2cc7d2a5bf29)
(k 0x29d469b9474a4a3309866faa41473380837e530f65a3aa191ac9)))))))
(b 216
(b 141
(b 82
(b 169
(k 0x54b0f1f23e549f2586324c5eb4713165a028c9b6689c232ca934d9a5a919384b12685eccc9128ceb37)
(k 0x9bab4bd10d4dd83404d3269527b0a32b61a7aa36649128d1d428b19cb9521458ce5eaebf8ea64ade2a5014663e4e4cd2028c952ad2d4489d66f29))
(b 114
(b 89
(k 0x1371f23e5496b511d41123aa7e1a2a3078f9decb2524ca968fc64448eab0b4ac191f83ae2579b2f5)
(b 103
(k 0x4a50e4f9d4a926c4fa5289)
(k 0x29ca326c579524c962519360e1448e4a91547f1d53e2c47f316cbc6444aa6526512a268ea6c9eab8a0e28f975fc898d89127c9926c95464a33866e4d5312d4b13e4e126ecbc665273)))
(b 122
(k 0x518e427e3227d46338f66526c8d2d427e324891a2669f235462256a3d9cc3a5193a96a469331f29ba3ecb13d86aaaa2c05490b935a668ec64728f)
(b 210
k0
(b 90
(b 194
(k 0x94e94752028395aab1ec4d2651b09969a3234d19a48f6569cc1a5d2578f2202e93a9a2bb95a4c8a8b64cb27d2922b1920e8fa3a8a9e69ec04728f)
(k 0x13d4a535524253019a91f1f5451921a9ea32ad84f74bb37aae68fd1c49))
(k 0xcf1d334d31ec7d254692e475))))))
(b 161
(b 158
(k 0x91739a24493254d1c39d46579525c9a655c246ca7a83946bd)
(b 170
(k 0x252d32e4689b283a7a94aa4556669c8a2db50d5868e988d1948a2a3d0d5b67acb)
(k 0x28a559939746d2d52d3117a9999268a7b355b40cb64a7c725091a54cbc699725e94655868a255246d7362d0d28a9ea521478341e1b9765851cccb932545236b9a246166620e6d984d1a2e5e3347)))
(b 171
(k 0x146d92ecd1285091465d9a28397a26f2f2ec3a57697a12a341d1a4dcbb3450954d4455d978685db9ccd9bcd4325d294a0e68b2c8faae40a5228c8f5152984a0e1b2a341cd14a66f01)
(b 121
(b 82
(k 0x11a17eef1a5967aa52ad2d48b0bf3ca964391648a52d310d5fa02a32cc659467389498635cc5a6689c307)
(k 0x2b499a299651cdc32e129b88d649ea4499428c8d849964d9125a8b5649ea42477962d319c4de0284a8ca3a6e83ab522731429b89218966849321973d364f50b89a51d5c996ef20265c1cd1489468f))
(b 181
(b 111
(k 0x14b0bd6c9a61379ea552f24c34ef112649425f97aab344a39a292a62438492f5472be7aa5bdc4dcbd325099ea8e23e874dca13265e09bba666cb778c9284912fda28f)
(k 0x3936caf39c55234794d4f5092458c24495e4c942192f7204f2d312a5f9c2839b2bd109195a26d91b41d02a9))
(k 0xf34dd0d0799cd35404ab699862add29ea7cf70a1749e67aafced13d6961e4368e50aae9ba13290f55ea6e7b89248942d9))))))
(b 226
(b 141
(b 66
(k 0x5cb645497a4a933292348795a28cad3b54b42e52469cc912ae9b95a3491a8123287a6622852d22a32b4996cadc8c9514a416ad394a6719a3a1f1b)
(b 88
k0
(k 0x9b8a210147c7d4754d22ab9194095440880e5ca8cdd1f5eccc16b1b2047f1e966a19ea54870c6c859560cb338da029f1fd832ccd90736588cc6d723f8755596670ca57a252a3d2cb32dc56c6d2289)))
(b 161
(b 180
(k 0x1a3474a44bd7279ab694aa420571a3a52ad9922e34756c9f4c5334a512cb14b73ab694cd4345293668f190ef30d0cf5)
(b 204
(k 0x1230f2dd1d2d5352ad0b28b1950c1b7555b5965aa6a8ca870d135478db5b61a55c2529)
(k 0x54d11086b5e8e7aa3b2d3b4424b3a3a6aa19eb454650b16da3a8a5aa5e9a9eb0f28a3d97ea3aa6949092fd299a9b2306b7515294be3333)))
(b 171
(k 0xd9254e7334d71228f9928d9aebb4a430d9a5da3a1736d405b279b444d9522a91a6b996a1cbc2a5425eb2e4886139e134b)
(b 181
(b 111
(k 0xf7309a62fcd927d7a65284911423a97a48aac54512849929b9662673752d224cd4b51d5150e368f)
(k 0x1575150f4cce70408f65e30976d34049ea5e8da966caf4a89ce669a64f9b24f50d425b676aa43d89a6cacc122ad34c65afd028696e579664f9b21225f9de68b064fb2c8d365012cd1ec7))
(b 121
(b 201
(k 0x84dc432e6684cb42e542409fc30a12ed1021428143c993f9dad70cb408f250a131b03d40acc1decb5688d69a02749864f9b243d092ecd13651e91)
(k 0xc9212147294dd223a912649cc46996b7284738ef69a022368d4054659a04f5))
(k 0x28c8d91214e799fcd33b4ef28ca95e9667b8f284994a1244236ad3dd9a5187abcd594042257a50d2da6689cc25ed34f8ea9499aab))))))
(b 236
(b 202
(b 66
(b 180
(k 0x1515396b1d5b5190ad5a9da5c9452e632df2a436552409925b85ce5e32f9)
(k 0x484a92e51d4348123a869b65c9da474df585312a509a886dbe4a89dadf41e33331f286b12b696e21b1da8876be551476334b))
(k 0xa320af4b70bdcbaa298946639be5b9eb331966497a20e8d8f5a952d192a63a09f65c3499c648dd0cf51daa9235be89))
(b 194
(k 0x42c31d334c9022aab43d1655b63699c7450e36a8a8a85ae4206a29784a1eab2c3a8a8e85e94655859d4b3)
(k 0x46d8e3a865be4df15442f2e232df39e96a1a257a17a44a379764cbc2a77f2056f989337cab24ca3a1da813dd1da5a1709)))
(b 86
(b 202
(k 0x6b4c596c70bfcbb0624e8646c74a909b47a8a9996a20f6d54a3646e8646b7c345525b483ab65fa1ac1e5c9f6591a0c31b2cd8336686f9)
(k 0xa1d4dae8dcbc5161ea990b69696a1b0e03db594343553a5e5e5ebd08f5495131d3142d423090b2cca92350357))
(k 0x61d0924547065d1cbf409424250d194ab5ccc454d5751f2e509339b9ae84c7416f472b6a8cdd452a86123ebd1a4793d666df06fcdca332d974bd092a9af0b))))))⟩,
⟨(b 110
(b 99
(b 66
(k 0x3a60b9b06533843b7cb23fd2c3e71693a166a9ea9190a4ea0b0f26a3b9b258843c652351df2246676e8feb9)
(k 0x92891747c9d26f8b26ea1410e8312912224b94ae663fa0a08722c64f920c9f16566083165f327374b7a6641c4d0a24e16a2231b1643be4f53f50b3acb541cd56b84f91f113e441df64798d3a71))
(b 109
(b 96
(k 0x1078e8a287964215371ca1e612247f08f464f999aa6ada26233037da560ee4f214732c9074047f145153adae71)
(b 132
(k 0x101354f943cfe711135094e8522c1e68f1ed82459f66d927354eb48d3b44cf3151a9843ca291b2e8a0ee0265c3b49e5a8abe4fe61)
(k 0x6102c9d6712243d3990322c7f30b2c103399c4890f49201ea260675a034b4dd2310343a96458fe449ab0f3093ec10c27592d20c676394e448fe1f6bbb7c893adb685)))
(b 149
(b 162
(k 0xc5acc9d66d0556d3313381aa6938f9404dd267195ca8e6ba145d112c58e22e4c26b8b2a989226a8c884616555389916508318c3035548962c8cd1c2ea3238b5e4f4b)
(b 132
(k 0xb90737c93a5ca020a4e5e9691a32f93ccfd44cfe6113a30527464e732c49d969d9cea9a268a9fdf27ea0240d193f531474f3292429064ea2643be57271)
(k 0x2e4852cce209f3f91e419c53a1d224610cb7c899985821c566285333e5130f4855c91429661609b6428639c5661066d9c4c10f4615c830f3bc19c53a59)))
(b 169
(b 84
(k 0x4e8c267284fb0f436c9d38942830df30a4e18513639134e9640c69d5d8799fd4e58926559d6d7)
(k 0x7119749df2613ad136b9fcdf075b5ce21df0f62d2713b7ca4ed744cc244b042c860a1f3b4cd3754d27389f69d))
(k 0x1336391459274d704d2758b214e21eb3351d4b49d2330be489)))))
(b 86
(b 117
(b 144
(b 192
(k 0x4adfcc30343c1f6e9359428c8809fcf331cfb30ae49f063bed074f9e6404e946572878671c2c59453d5cc4d4d670a3279a0e61286063d)
(b 162
(k 0x62d2981a3adf3bd1f4952731c819724fd4c80a3246606798abbcd018e9c313)
(k 0x1ca59255de8ea3ea2c1c1657289a3e296594663b011ca9d889cd455e728ead69fa269a86144487504b39de0cb219f30a7f455bd0155d1354e3e55c517162c892185015147b4b49d2b03)))
(b 174
(b 192
(k 0x4044660207a4581ad4a13849f1eca319c9105a56ce919ca3248ca4e87a48be4c323d07)
(b 204
(k 0x12746418f495a9de8ea160935b234b57c99756d2747602515074f48f2b6f94d5257a96425293b7d074d6064f51980a4a8e8308936156df295)
(k 0x2df2b0f5c584a88a71b79f260d3a1e9673b063925010f676d48809acf95993b5b)))
(b 184
(k 0x73a8ae583a162e5751ad1f80a5624f5b0c42c8924887a4fa55f34b08a2c9d233a5638acc1c5f2519d24f8eb3e52333)
(b 204
(b 149
(k 0x26b1349e3283a4afb394266c727edac49078c85ad15339a8c5d1cab31c24cce4f0328ac18cbd15274a8a3c9d357d88192666f9206539f224aab3e5454d57301)
(b 119
(k 0x4645919c79a1675a0e81a669127ce508cbed33405224f9ca71)
(k 0x18606df12a7da66a3be4e70e57c832cc299a453939c18b949f47a030702c93c420851d042b905183b94c21eafb0f58ca025d1e87c9643d4ac234b22787a39a0299c0c2ad457cae492b5)))
(k 0x80c0cb907222ccd534ac44c7a248c274b525d274255879daa6095bedd2adae6b930c915992b2e52756d534e8491166671)))))
(b 111
(b 144
(b 131
(k 0x2567a99a4afd474ef0999f5ba8c90ea9a7a72c0c9e85148a339992a2c96701)
(k 0x27e32df0c780b74d90e99ea269fa762a7038fade1e6a99d3617da7481ae61f67f74a3e1459dc7cc5bed730e97da02062b528e07333e90314589bed313cd421f6e907f8ea0679b7632ab))
(b 149
(b 103
(k 0x514fecb3cc51566485453fa330300ff4918d868e24ea332cb5466664abe43fa3e233451f666a99670125693a662e93340495c9d1942880cac8cd14df4d4f9103a2a4a8cc9e96fb)
(k 0x44ce2a9bed0f47d33))
(b 109
(b 131
(k 0x1331ec8c404f9a5aa2889de7a9fa8783e5470f4fe667992438a962c87c8c6468facc9d)
(k 0x28ef943c2b70177822acc4904559d15530933343d517c9e67da06404dd5147f0fe145579ac6317c9251be632ab1f69d))
(k 0x4ce46f93750131d0f07743df28caac0fef96c9ba4fb549d))))
(b 109
(b 96
(k 0x38c5144d1f0391c626939f28e9c6fb43ce5)
(b 131
(k 0x103404395c67a8597c86b4760231e064fabc7ca8cdf)
(k 0xc73e4e50c743c9f659b63fa3c2be1e39946999c6196491fcfb36c8b1e906124713ece343d6672865947033e47c9468323a08318b1d666d946593950aab)))
(b 115
(k 0x1d2a31073e55e459f60c54627d0f3ed0a8f3cc3a5197da1e9d)
(b 119
(k 0x31a44e31cc749b24391ea306b489d22c8ce3b843e026b3acf538d3d19c7d6394eb310f358a5b7c2b3cdea4ea66256ab19c9f23ce5354e2206f33ed0f4cc87c05c6af)
(k 0x389464ec1cf54041661e999c27d9cae307f428e2398b09f251c1c256711652755946e93544063a879f6e363acc8f))))))
(b 90
(b 119
(b 151
(k 0x1456fa6680ac4bb09729d66d50593983b966023890e73a669d107288f6398e209d95c050e8192b25d330be5d91f4b0b32ca66714dde6c1)
(b 144
(k 0xc2733947998e93a268f4046fa76939d2729b249aac0d3091ac5980a4e729b2309fad50f33ece63ed0344cafa287ee0d133ee4254d1347d093ee0287a0a9d)
(b 74
(b 96
(k 0xd937c73bcd3306bced33799f73531c7dc9c6095e888c67993e4258f01)
(k 0x2ad130f356cd751582579ce51b95010f33051e599274049355a0adf0252ca26729469b9ae948ca47b1c42dea8a9b2608972ccf54cde60b31944c44daf0913d1d9ae02d5))
(b 158
(k 0x47d2cd74ccc71b2808a5ac5beb9c9c31de62ac95074b36fa02206df4050f6aa6653cec798515e683d2d5328ce725cb2232f36ba2ae5)
(k 0x182f331c23d27a2b7ce929c37cd653a129d9561ac596381ad8eab2269d3053b296af8bb2bcd64ab547301)))))
(b 144
(b 111
(k 0x1d313394f31be309ba6390389ca53b49c538e22f8ca2992a254bb8c94684aac25e826f9ea80976519b27e8f677b541ae767d83f28c0b194b282a129d)
(b 113
(k 0x6bb1c0c33d72a26938973bc656383a8f10b405aeab059406767d8733ed013bd09a9a74639de759232ac8731e02d5)
(k 0x308b2df47ac429cce5787dc4c612750f3954735c2928c3cd299087eb7cf3a2a1e42a026a96562c7)))
(b 149
(b 117
(b 74
(k 0x37e9661133465f263899ae6024b9e73b07dcd5191f9564b84263946126639ce671307c8fe6a79b94639ae7792a83863925f691891b5c88a32949474b274248c214ccdf327)
(k 0xa1a4be5190e77ca521f25f8ca728a9de829f612429939fc2ca4e50a341fe0621f4b44d33073a5a1e99985f2cb06b7c8f62ca76509464e98f01))
(k 0xe28332cf9284126559c48fb08739f7274648da2a6e0e69d1fca73e6026e996bb28c77a0a7e93a2ca4e329f27da3218c590c6469ba3f87d9264e5d0a67c8291d8427128d56b9))
(b 99
(k 0x106478c26a93a32ac4405196c83f17dbe2c58e10edf364777c9bab90731ddf23e51e70a320c28f3893ac1)
(b 111
k0
(b 89
(b 117
(k 0x4eb9ceb0dc7125c730e6c712e73a9c3e4e6779ce7598e3e45131d962849731984185350252ca6727464e57c88c8f4525f285a774b0a24accdea4ea0b0f)
(k 0x1be3e4185f293a269b9d6888a75158e55c1d967293ab123a7c86d8e23fb951d44ccb03765b1c9d839d6bb))
(k 0xc7093ac58e39576ab)))))))
(b 117
(b 144
(b 146
(k 0x39bcd050fe2c90e1e862b792a3e8bb034250f)
(b 66
(k 0x7d92b03405073cd153ac1dd6a439265923c4d6066aa3a928a779a2a8384d47f29a0f037591ed7)
(k 0x35492468e2d71a4591742ced781a0e77a1f272060fe49a0ed7254e24f840d72d71248f27c953491a26b033acd741d015bcb33ccb313)))
(b 109
(b 66
(k 0x5924e188129c4b2799cb4b114fb0248e27f879f7331f24687cb6f2787949919e675a6e0ff03404f912c572344541c8711979bac6338b5c3d)
(b 146
(k 0x950fa20e732069738a1ed7)
(k 0x43c266ef2ccfe0987f3e40e6f94047e43895ae711748d21e5c81f273249f41fe064a9f6839c48d165ae59c9d770f4166d73f90e4a8092736b9f60c9fc9723c953891b13)))
(b 149
(k 0x1ae69184e5172938e6498c2729740feb9128b935c5b31cb39392e24e266f8d71fcc71269aae4df44cc2185351fc97415ca71)
(k 0x613f8d6f929c8c8fee54e51d31c9f0c224e490d756e9699985f21ea0b0f))))
(b 89
(k 0x12e06b1fe4ef91d60f4fe53c4c1fdf275a1e61659b672ad4394b218872abccb309f642892bf)
(b 109
(b 131
(k 0x25b013f4fe2a2fd3e5035786925c7f59b1c7338c7c8921f471094619f91a0ab38924691446126ef33f8389fd2744d6607f89c04fd395053bdc6b9)
(k 0x1727cc9c6fc4c71b953707ca15962155e808e66f9c66d9ca0f424a0c1f27149cfb08b1335c927291a7f1f609a322c9de3cd033e5ca3e4631fc731dcd789a1572ab))
(k 0x3f8e52bd1336cdd37ca732d0a588baab2fcb34a4d51565f9354dcdd1b26fa023d9aed53a4f30df4ee060ff01899e672aad72e3))))))),
(b 141
(b 90
(b 89
(b 158
(k 0x4dc556727da3e94d4d190f49957d1704844b47514aa49ec72326e8ba8a9094793a7291937485295853958e1f3b)
(k 0x8dca52315e39c9c939967386a5491948452d52cb91933471526e85bc85970f024f558c8fe1cd7e36a9a3e23f534655f525430e54fa58a3ac71b1d5272a4152e1aad4e6efb))
(b 94
(k 0x1370d69b9ea7ccec8da6f1314b8ba522c43926c36c4c619ba368106f518fe1b4354d962468199fcb12349ab7)
(b 99
(b 174
(k 0x45e76a11dcb096e3ba36f930c9b0755bac537)
(k 0x47c39203233ed1b25d3701f6ab4b938b19b91b4de763e646812468991393809b2bc0f1a9739e375f2065596e6089a89a6e2de027c9cf171277c9529ba468d9622331b4b9cf47))
(b 119
(k 0x202b13d4a94a51b080844ee498199dd360b11e924fe3795254c9b4dcf51fca94ba041ad524db041ac9e31936252f53786b1f4feab)
(k 0xba970bac148c53124b71138ba769085d1263687a469b10f659ce3fa02ab)))))
(b 125
(b 94
(k 0x978d9851723c89a8e6d9668ba3681)
(b 89
(k 0x292c101b42d028ca2e42d423c8e69709bbfe9e1ff5f54e4e87a46509129da26a9)
(k 0x4944b0c149998e69b255863c942c119cb1236202e90fc490b1809ea49a32c3408ce97156156891377d9fe93149318de4b81ab05265591294a058650aa4af)))
(b 167
(b 186
(b 99
(k 0xafaa53343d1746cc925c0d4e67f929998ba174ab4b95281)
(k 0x1198d982c31cca12a5292acb719c12e73305424e52946c97448509fca72bcb126d6e6481cc7acb184b33fc7faa45167292ac28ca5d02b5))
(b 178
(k 0xa5aa6c12ac974849943c465824c867264ab4b95e39d144c902659424bd3343d3944abf1b)
(k 0x89a5e8da422373b1d61e4ec753fc99b3a8428d6e2052f164cfd7c3d8db2457e66a1a3e07a891d65e54bec16f0f3fc75308ff4645d43d7326512b1852e771f3ec5a8bb1b11999bfd0347)))
(b 174
(k 0x23d37184a13251716ea396a5193232d278b8af28d921968f1178da8cc125e754cd42f9)
(b 181
(k 0x8da5c7b264771274b9528f3a40b19b956973047f5a836bfc792bce71197da8a973051e7516e5896a559521c2748ee814b98226c89204225f697264793044dca2a93851e67)
(k 0x1270afd8d2799cdc5d4ed2f03fc9d02448c2a39932344c9b9821e9464b95f5bd5311e8c936cbb0666ff))))))
(b 121
(b 117
(b 149
(k 0x22e8929ca323c831e4515173e71618475a78a2d1e7689a04308ea91a268b88b9860616b33405ae07f34bbc8d4d50126d1787a8423ca36591a8083f91f355753691)
(b 155
(k 0x11730906891060c2834ba02810614d87a2c8ee11730ccc974550154506a10834b8831d42ab5d171962ca2e418eb0f508e60691e92e9b2948318d228f)
(k 0x8328cff0af5a8a0a0ca143d461cc9108332e4ae742d1ef926d01)))
(b 99
(k 0x20ce74a4c92843c9063099232932398fb1b1212f9920ae37488fa39a3c4a4e71cc0c2dd7fa4f3941820e36f94052224e39be4e96b89da5c9dc860681)
(b 123
(b 89
(k 0x249f67522433a64d725c3a9064c9ae811e46b8ea20c374b5453683d0a28f5ae3abbcfe0eaa2bbd2ea107a74a42968cea2833be4e98791d264a5738e60573ea768b91289a1e4cbbcfb39d2e91)
(k 0xb701b9ec6519d260f47b07b5ba36a28fe914dba4732bc9703fc85010feef2c461514e1508813bd2e7c8e657ad48490124c972d45935c9b4086d1fd0f20c1acce3f906915b8245626720c972d4e699))
(b 105
(k 0x2dd03164d7334671e491044b5d1a28e613992243d1d40d6e99)
(k 0xb1039d424c90248a3dde7f404099509fdde9729cb50fe7392e25c48ac612337899129939820e02992d47f24293224a129ce7093d14b5779ba9740accb7)))))
(b 161
(b 99
(b 76
(k 0x2b6c3a07273fc1ce4e7da120ceaf305235f4bc1064684890c8d33488b2309ff4705babcdd1dd2216a60d7d4284a5f0f)
(b 101
(k 0x1213dcc90f25b9530f11a090c8c727fe0d022ea063c93287a0c0fb3b50847c9d214081ba045f2dc6551d52d7)
(k 0x40a1e8f374770771cdae309520ee912a61ec10b75a899c24c92848145cb0b3a33aba969d3218188d9e4992dd1720d272a497a2e41a861e22ea1205ae7f)))
(b 94
(b 90
(k 0xaf0134ceb70668f57873d1c8f125535d9fccd)
(b 81
(k 0x2128eabca12cc8e91e59c5c810cb4251e196b7308db4099c2a56a59a0c1cdee539021132346c8fa388f185131ce2ed7)
(k 0xb52a4671850b35c19d1e819ae6e976cb36c2351211d5b8b266a24d78b819d52a71ce12af)))
(b 89
(b 132
(b 86
(k 0x89a77673ec25239c8d0b39d212a4a32707f578da54814646af488e6879f747)
(k 0xa703ca163753aa46d1ccaf244246a120626a3a2e205231245d1647943c43cd28ba86767d85da44a145d0b15273a064e7f113af902183274ed2350a121ceaf1cd2275))
(b 90
(b 81
(k 0x32c525294655e2331d65ccc5d0b132e3b2142c4f03714c3357b9c0a27b299069d8c689aa4292f745d21578b73bd27524f744d9627aaf73c3c73)
(k 0x91a1ef5304062af496467da26399434cd3b56d4719e1ecb119578c67383d28f2345c4919ce917416e6757c3d96399ba89))
(b 102
(k 0x73a9d232a27f32c733bca9853c9c7fa5a2620caf32dfe4492151d0991c74544a21fd2750a16779130f)
(k 0x7599a431d1422d4ab294693bc893f8f30f19c08392a863a3a8ce3983a87bc94fe3ca85474261ec101d6a3213ed1b64a2e236514cd473ed1204cd6e671b64e5142442ce73f8891d5965ab261eaf))))
(b 109
(b 117
(k 0x20c3bcfe469023ba849501ea96968e952319de0e74741835b2c1ae2eef5061e89)
(b 123
(k 0xa1409cc2052a494819cd21474495ef0f3bd427f2bca90ce0f7a5a3aa9418ea248fe46c5d0a98d9f6524e74b4ce062aca92cc6112335bde1e89)
(k 0x419ce9687a2441966878ef549624750f909fc5b92a28f29464ef3dd12af)))
(b 79
(b 117
(k 0x48912a0abc8120c43d1a3f9cea725448a4e73a1e23a128ba32319eaa5089938fa2394e0f21141976a9)
(k 0x5b9ba7f33409187952f73faec1b9663f8677ba5285a9c21eb77b9526b8cb2a47f234fb1dca74bd174499a0cb124d61d99c21ecb3a890d4cbb9395c7733522af))
(k 0xa9174122bb175ce8ca527f1262e9128b9024a8a6509765f906cb09187a328d9427d8a932d193eccec1))))))
(b 101
(b 186
(b 159
(k 0x112af054bd67a147392fe066715f57aa69ba461f481519d4409824b887a3c7d40c41405522e82ace5253247943cb751a0c609024b91e309420c68f4a5529095ecd)
(k 0x19a8f09ca0d0280a8cb30af479665896e2dd473ed0351a52a2a02e12acc10a92bd2520d397fa023f9828ea1ee7))
(b 176
(b 159
(k 0xaecdd090819b953233256b0a51d54264887b24a90fe54a8537a4d7c2666e15259c24d7408ea35cb30aa66aa5424499353)
(k 0xd79baa454daee757d33374409428b983031173f92e55a1258a1612e33a05665798251c04c9))
(k 0x2867630cdcfb1d439c999ba5e7db5d0f3251712e20497284fb0feb31327aabdee709ce102f5404e7609ba0ceff2dcc12d49b912f739c9d9d26e9c273a3d531d)))
(b 109
k0
(b 171
(b 86
(k 0x770aaa44ae708ce6b9927da3c99054a728eb2d1e4cb74c34042aaab939363d887aa4e7117879ae39a4e4b8de54902ef478ce7db04054a3e97537ba2ecd)
(k 0x47b053d25c753fc7b28c9919caf3743dc99578ce60a2f1d1ea22e50b05de12ef76ec3c25ee126552cd))
(b 159
(k 0x21ec1574dd206579766ed7d2724e84942579766e93353)
(k 0x74ce4811529c8c266aa299cdc66c9cc90bb454af3f8e66d840ba47b30d2e1ae40a3d0f30c9160bbc2655e4b8a2c5c99184a97480c3398bba58303))))))))⟩⟩⟩,
⟨⟨⟨(b 156
(b 180
(b 109
(k 0x2a45793245a6e1d94620cf72650f2b552612ac8f0891861e349fec911220932308aa2e88f4a99a3dcb93bccd3eaf441cba8f91f568e12cc6d0f4a3175fe106410f4e13366e81)
(b 123
(k 0x478fa4ab242555a812a4205be3b91e66a3e45a52bd)
(b 193
(k 0x2642eace56ab68fa44c92045fa0f37176779a27c9c2669be46bfcbd)
(k 0x91b1c3c612b48137c11ed9488c240bfc83af40ad69cdcf743c99488a24791240a341842143c992b57641d9a5e98629d37204612e5b2a9))))
(b 174
(b 194
(k 0xb186fab49539984b323c586c67bab652d9358ccd30aa40729b3eb24b994654b261163a96b89b1af41b26fbd4a92ec9f335074d4e637d0d2eccd558a923a4fa9a94bd54b4d51e91)
(k 0xb9cc48f2ad454844f54b8fac6b9a42f70b0d8f2e989ea8fa9f29131449314a57a558cb2d4ff649eb6f))
(b 182
(k 0xd98aa1a9abdd514a48683662aad2f5ee94ab6163a8adb0d0cd86a52b54f6960cd8ee0cd936ca3585297fa045b4df2062a86a7a90865b6e96a88d94f4df0f56cc551d2fec737)
(b 192
(k 0x146d9335074a440a1aaaa0e94a6eb51023f976a7acf3508f4c912cb11d436a26599a94a0e92a2aa9041cda813952d5683362aa905199a25839a2914866e06d5d9468120e86a3a77a45fef5)
(k 0x12d9e91e5d9be7099b0d0a96d96648a6a7a996a2c744c84104735a44c91be70aa4e620e912f551234c94788d54d8b1750315)))))
(b 146
(b 170
(b 204
(k 0x11ed917a869ce308465dabf535077ba64ab12159919519167387bafcad2d5968125a3d93e7c8b69465ab44b6956db464c383907465b2a9)
(k 0x1ee5505fbb5ee19b51839ce6caf57320421b195e902929f29a9db33))
(b 182
(b 204
(k 0x16adb7b9cd572e430a065cb2d211ee4c51d5b56176a0f191194a65abaa3a19b518383356a9e9870732ce94a5eea9)
(k 0x10758481174ad083ded698aa5a5ca4337054af60e1be83af4ad4de5a5c8bdc1c8f3de4353))
(b 162
(b 194
(b 102
(k 0x16a47c543650647c64ad58490a62bda522f7078eac75327a8e866dfd3d86ac20c2b4ea43067d1cad48b4f6334b08f435b217ce937e32b099b33)
(k 0x99b2c7f52c486a68ca962f74b4ccc2a314b1caa6b317b11974a96328e52a3e8d2bd))
(k 0x16abdae6c5c344095251ae61ac642a51e37d2922ca32fcaf27e3263ab51112986a226ca4aa187bba4d937cab1951122e32bd))
(k 0x16a51aa42a632ad2557322446552869466b9ee99))))
(b 141
(b 180
(b 86
(b 179
(k 0x16b0f2f4ff2b58b09f359024695a5cd2c7f93256a2d33)
(k 0x10720e74a968791e9b2e54d34cad4a41955e36a345e95a8f8f6699fe2adf24c93e869de0c6e9264cd4351f3bd1ecb0a7a05de749564d94e3bc99478d32e5c252cc92f4612e5f2b5))
(b 66
(b 236
(k 0xa3a5a049550d370a1ade067c8fe469fe9b99a15b294cd378ca64b9)
(k 0x4644669687ca5333fd3750cad122a5a6e8797a56b64a8a6e9991a4de862b5372055b3fd4b8cdc446a6e5e9335684a903192d4c74f))
(k 0x52d372ac8b4888cab4d32d51f40839c9a914c903445193b4b52054329676a228c96a4d5ed8c464b51a46d5e85d0e50246847d0c56c648d26cff4dc879968fa6ea89fe46845cdd298c98d234f)))
(b 174
(b 110
(k 0x5da18f413094552a4210c427d1250cea568aa8391a26a449985ab2e589134b94828e9699c65b283883d3e8661)
(b 103
(k 0xff1d427dfe9141c8d4a4b5)
(b 89
(k 0x36a2666c91a499266b188fa6f63a5af4d7aee2333d50c756956fb1a9e91)
(k 0x266896956332430a9648ab72915a288256633352d7a6483ad0d2337076a64a33fd4330ac61474364865ca4992a44652aa326d7a65))))
(b 182
(k 0x9b9d48953c53d7ac9966bbd4c53ea6ff17a748d99ba3283d8c153075ba1a11e94d4d194375e34ca9b1a6f4b)
(b 164
(k 0x23b2d53cb32447541c26716d48da59c540a34096eb5a88f96594d27d528aa6a839ea2aab52254f17acb185353d4a790230aa63a2a58b5ec7f5dcd928d353d61a0b986946d941c9f2a63333)
(b 162
(b 194
(k 0x1332aa86b72f46952c912a45ee2a20e40c6666b5d3c86a521948f1ed5256847c55194752220e5aa32392b50363)
(k 0x5ba0698aeeb3a1a2106140854c744a56a4fc64b92ad11448eaad119a7847c452918b94c6512bd))
(k 0x568ea812dc895cc99))))))
(b 161
(b 180
(b 86
(k 0x2e4e92550f3fc47b0e5f91a54932d1045ca56aaea1a8ea5aef0bf9fe91265964697a548648f56b0719668896b2d192d5de4a5354657224b0725abf27edb4b)
(b 66
(k 0x5fc3d074d4e952c2e5a66695e4c9b3193fc2055a8c97274a1e649fe8d03bd16b1699ae579a22054b51972b50d98788b5690e689324997241d537f841edb6336696a9)
(b 206
(k 0x1fcb9464d948ab4812d52d3241b283ccd214896a46a5b0f03bcfecb2a4b948bfc40a325a9520a994894fabd)
(k 0x2f4cbacf0f0cb48902469725ebfc32e8a54a1e8c9725ed2c0fe8f2b5220d32b47254a334b4084b6970922cbb4c9923b5af22c26d2d7b63))))
(b 174
(k 0x839a33352d211225497a244ea468c91dc8d44aac6110999b2ea18ea4893341cb54f4ff449ea64c34448b8d3cff5cc3669f33133bbd2d2229eff1833d94628db283ccd7317683b0651d0cc2b7)
(b 200
k0
(b 170
(k 0x1635cc9910765a529a9eb330cbd4952a2865c1d352a4bb99bfc2a65aa9956a2892c1d771859690a6b4b)
(k 0x915cc0d38ed45154b4ed5a85ba531d28c83c3596324892dc5dd3c1b681cb8615b9a38b41e3206d5be0c54e3b074454d27d1543552ff)))))
(b 121
(b 82
(k 0x28c51a9634c912b45ee9ea39bbec5d26434e971f35c34e6e32ca3a58ba4cc24b30cb28c423082d4426cd2d321a67f28c1368a44b2cd956c6c29f353f91659888ccc5d4c546ff)
(b 110
(k 0x3a4ad0ada7933434d4ff3d453c754d93246ad43edd2185fe1acbf1d4892361e2449b1646b15a8f2c49983b2c459223083fe6675589c223656becef1751f3fe9ed3)
(b 89
(k 0xa7a6664a24514dc9942432cce949b25d887a0e9e93e84b2cf5a283d5f7370ef7ac3ce911d779766ca0e84bfd1f50c1c81a536e94b5966cc6e9e91)
(k 0x3fc0ff8ea12af22cd330a64f5174fb30ca332446d1a3fd1b4c441d6286946d312930a6ead4891b3ec8da9ead3d46747d3144883a8a91135a2a864d8ef659465a9853273))))
(b 111
(b 181
(b 180
(k 0x3ea52bd11a91184bf364689fe949b2195291857a56aa43a57aa597e949fe89)
(k 0x43cff10f4a52a7d952bd0225f6d33bd7a64922ab05ed2e668faa6849222f4917fa3c5e9fe649525992208986d2cbd7dbdc3a9f64d89a30894bec8d2ccd9549b67f9ea64894a3cab27cd33652337))
(k 0x225db4b1ce1e99a127dca44cdd2849fe5f99a94aac1db3d424ffa6a325f854af4916cbdc2eae9a59464a9a617ad33dc893a5f70d))
(b 102
(k 0x11f43c204c27b27ca5a36749ee669fe11ee9689c34d23668a1e90a967f9c29e8d72908da04e76995e769ef071027b91e70936d9)
(k 0x8f9854b40ad4409126c91a4cd0946c8943cff2ecfed32647d85bd0c9b364634d4c21e992af11240acc27adba1a6a0755591230b4cd90a5bed02db4856abd)))))))),
(b 82
(b 204
(b 156
(b 173
(k 0x13737c912f50912944a6e84b04569226ba52db0913599214a062c95a49612a3)
(k 0x1536e98e66a226fa072549d1f0d17b87ed15536f9ae5842ed235d3648b5cd8f5ec54d4c976d9293bc97364bb4d5831d))
(b 186
(b 173
(k 0x1bf9923cc92c249ae69497f1d173449925bddc5dd22ab95abf992a3)
(k 0x169514182ddb096292c743bec3070b7489664ba5a7391b51889134595055760c642d33d8d9cea2a533547c609665d84d927452ddbe2677951a0eed))
(b 196
(k 0x1230937d074b5291a3a2a52c79ef1d11199a5a948c5d15613dc978ea6f5d5c4304f78ca6e182f75163a94cd51f1698ca669488ca1d1f425071197ea3a46e8e8aed)
(b 86
(k 0x15535c8caf6c13b46122c971bea9061a29531f2cc2ef455a48d39c60aa75f1b)
(k 0x36d225e877a44e71cca76086bcdd094b873cdc3e52588891869db335190d25c913b411a976fc6d09056ebe6e84a322c96ec1086b06665690681aa676876da6365ba8cc377)))))
(b 232
(b 192
(b 113
(k 0x11da79347d0f1289114950d26a448ea32cba9e2a4f1aa886c4546639b421a9188a0ea7853d82918c89ba9edb3063a61)
(k 0x3e48c91ec12a535494c711da7a1a36a3292c1c1f2db3de3a92a5ad10595e9165495a152571849a3a81cd3cc94dc892a4dadf21a14f83d4cf94d4d94362215e32a3))
(k 0x2ee84b1ba95a5575157b1771c8a2d5d1f2251d0e676b30b0d15578ea0e5d8a8ea529476121bf1d4e4f736ca34b63ef1))
(b 64
(b 156
(k 0xbbb2f1b2b4a36a52761d3b5bc3267a4797666deccb8c2519ae48d4c515098e860a24a39392373)
(k 0x1076b828ac183946d736cdf146b3b9c9c5150747992949473b060a268a598b70a30c9a2d72445191eb393a6f7b54c4baa66ba4e188da5983b5753453d4b91648983af29ed796e4cdecef35cc31b))
(b 99
(k 0x46c48aee5d848c25079dccca92cc57c6bd1a0eb990756d7b5ce1a8f8918dc9c3bd826c8a99f58e7088dcd553595ba21a9e9066b2b576f1)
(b 108
(k 0x4664edf24f07344bb4251b0894b926439164197624c8378ad419d1299)
(b 102
(k 0x5ce0e5d9be77ced1b1b66b8f6778da2e7073bd6162d0d99a37270b58399a569de2344d3bd76f1)
(k 0x15a36a36789aedb15a5586208956cccb55ccda78b0416edf5a838512b52dcda970c137e4e5d9e24ba4499)))))))
(b 90
(b 64
(b 180
(b 208
(k 0x5cebc25d5a47976182b925d4627ab9449be28cc32e4cd2ecc3771073be5a8ea52a29765ec15d727392f772ed099ed3c23d3e61863ddc8351976f1)
(k 0xc3184a2ade1829e88244934b742537bbabf4b53c0f6e1269e244a523096e13593aee4d185253c425519337b))
(b 208
(k 0x47d456bcd767cb353d090b9d792d514894a51dbbd2c11f2d86a4a83a3a5d886a8e12f1)
(b 110
(k 0x4bb7ced1ec831fce724c8727cab28cdb08f6fa0e4bb0677a76283275151d0479de139391297a5b0425c8f9387b20cc2bb)
(k 0xa0c7d255750d3dc558b9d058294889869ef274fc3f6969fa5296a1abddbd1d047c7511bd9ee9da5a23b353f4c7a58a5aecdf5454f4b4754ef0737))))
(b 181
(b 113
(k 0xd68f11e93aa47d06d93ccc9746c479ee60bc46593325ca93c5ee6f8789ed8252d3354d1b47934304b73d9328d8fa61)
(b 141
(k 0x11b1b0465727bc5b053707b4d9128d8ceab2dc990722ca4e44953268ea36a368f)
(k 0x5d4f711e60d15692dc49d9a479e2448c25b9ba1967b4648f60d2c23d966e92e4e4cb2ac9360c1cd908f5c9b25b83fd553b2f582ef)))
(b 163
(k 0x26f092acf74a44cdb25d99a55c64b7272969ef1f37c14733a5a0e6f9770d047b2d0e5c98614b39a8db28699a29ee75d82b6a67323dbf1b)
(b 91
(b 141
(k 0x13547d452acf141d0d2328696f274dc1848d56839ebc9a4c8db1b)
(k 0xa2ab4f730cc1196769866e86ec6d2747d110778da22f9464b760a8c2acc16ebbc399561de7f6093307026a6566309463e8da46d074654114c8ca827b3bd82bb))
(b 199
(b 46
(k 0x1074f866c12c4832e44107323e3e2b63693b7c60e3e9fa4e46666135330f63617260c650d4251b186968723e93a66bb23e6b8da86a12435097892d49e66184a9464639f4df52e36a3)
(k 0x2699e7b1b424db46460bbc2ddda27b1b639f27b9ba07da5c6d092a4f96091ea30258d8b18c9b6df024b1b4b98533bba4ebb))
(b 180
(k 0x2505da35465698418546f137c890cbd9de2d78f94a50d4d52561d4b24a9eaeeee4d)
(k 0x1e2a34a51f4b41f24da5860b1c0ce4da5b65466e9de304615d847cfdbf110b95483eaee6d8c34b519255d9bf0d)))))))
(b 114
(b 99
(k 0x26a6423d526c982a096a6d05aa0d3256984f11536e9b27ea1a6092676865304a9309f4788a9c450d4666612a3e75)
(b 141
(k 0x8f368e46104769f333686d47a1a8f9e2a925cb311bbb9e24ed1e9903923e6675092a3d19186aa183114651f2ac7370ad62590d4658b9f84775e5cb85331853f4663689)
(b 155
(k 0x267110cb99c75190aad75371863a8cb0412edd3e95a36982329321732927c9744860964ad2e4c31b)
(b 169
(k 0x6091e8906d9d8ea44dac2673b549e23a8d51b1524b9dae108725ce6618ca5894e1374124d8261)
(k 0x11f0ed8e88959d1478cb46d2a6c5cfc094fa44c6c104fa368724c8ca194a9309da5688cb056b12d1b10d5ccfc61076d05826c9727cca5134b)))))
(b 122
(k 0x32c7523423e1a30ae421b4b30a8c23d0e68956b3)
(b 66
(b 110
(k 0xc1224a91b4972ec20d2e3066d548ea6bad51b03063aef9397b6fa365dab407fbd894ed658da6ba369913256865a5a36a3)
(b 102
(b 117
(k 0x76a8d532b46f9965697677c74c308c99cb93db446e9467684f618fe7c99a930659f50e46903374f9474a5c34e13b512b5)
(b 68
(k 0x3b499344bb19c6e9be5d9ec7ca0676972a3)
(k 0xb523a8daed0d3b47c9da51832e0e6f946f1868bb2d4dd334872e4ef2a65db4636570a3769376f907669ba41da20d7073e4dd3b4a337cef5a851bb4d10dd41cedb6946a097277ad63673)))
(b 94
(k 0x9da6e789ccd74744b9766f9166b8ca51c343b5964b9b635da2788419b7254651d5d9194ccf151bdc5d9ae0e6b54cd9f4b8ca266ed3c5471b)
(k 0xed474d10f4d71fcc325cb90d160a527ba36a732c2328eb7d3d41cef60828b4b81a3ac10df399de5c9a235c6c834b94eb505cc6ce6235822e9eead))))
(b 102
(b 170
(k 0x20f334dc3de4acfa8aab8b53051d3469694a6f3b46c39976368d23e88dc75a24394620eb5334d1474b92ec2b51a5397249b0482f1)
(b 58
(k 0x2ab3306d1ec998ebc48e9e33b46c499070936f9df1d112d13d8335be5d9971d50436b451e1ccb72344146c475be5ba0e8da256b27)
(k 0x6f9df19595410898697677c74d11f2c4af6ada1b1b0b53695a5d9a251adc60893619ba6697665)))
(k 0x41d195a4b863272342ee8a94a6e5ba364592e5189483b3b46cf1599ae9908e9fc736b9be13c7359883b043d96b0d3dcef0efa293e689be83c6425d6a6badc399664bc6c8289)))))))⟩,
⟨(b 82
(b 108
(b 186
(k 0xdf40ccd40425dda54922399e280880d2d573bd7f81b044f63a669da90a02f709724dda488b13b4933bcbf4e4833351e20c931cc591ac5d5ad14476eead901bf9da51a4329)
(k 0x2fea7a96393d40358fa454b1c8a2c7e3a89ddd8713d0eb2654a3e07bafa5a5309082bf86a8184784c7a27a55a8b1d3b4bb31ca3485eb57))
(b 192
(b 186
(k 0x1da3a892c1186c7aa491083dce7276a8c769be1b44d1d5821dac1519227926a8eaeeb8b1ea4a42518b0dfd8f5dddb4b)
(k 0x44d7a76947770ed60976244ed51a530905db063af5083dfd533f511465254a6120bb7b9831d44c8ca26ed496aea9))
(b 156
(b 181
(k 0x153514f6e7274dc1bf27489325a8a5a3cbb6097b7701ebd4bb6097b57)
(k 0x49cc7365772f4a936c51aee77b045de4ec3a9e9baa6bb18f93a9eb79be48ce49ea0e27b2d51632a89a2859274de42296a92f4df8fb34bb8c120ea361e4e182dfabaa703))
(b 204
(b 90
(k 0x1dabb8e58710151952a28bfd255331ccd8fc24bd48423f0137529516aa908c9aef3d47d7f1826695658a53838ecdc2ba9b609b67698e589568199a3b5865cd4727)
(b 48
(k 0xed93a5cc10e5031371c9bebd1573756a6d976619824794f4dd1f4248fa129ba3d9aa9)
(k 0x207731adc1cdc3066d54983572f42132760ddc1099ca0d5260860c9e06226948ca7ea6aa96692728cbd76dfc59)))
(b 72
(b 240
(b 186
(k 0x305712445d484abaee6f9b690a531d28c28ab56f9de9aa0e4d547031826f94690a0eed)
(k 0x23dbe9139d014844dd21c1af429ee748a8c28adf5e92e40cbdaba4251bd42aef54dd1f425014a59a8191d2f50976922a9))
(k 0xbd8fae689dbc1523d1863a818b7c86263ad5d0931e23aabb04e728eee28b03246e727))
(k 0x3ca3ca2a4e8fa021e61624ef583854a3cbd90b3436e4eb9a9e1be8fbb97a0c17acf4ddabc7455d82a2a0e5ec0c6f8f2bf9ee2eade232f547d094050760a52ed))))))
(b 94
(b 194
(k 0x28aa5c7d294b51312185a0e94a5a5c4915fd2123465a5b345fd0b36d014b5214a55d55f262ff1f4f427adf47a46971d)
(b 170
(k 0x52ca94ccbd244b32ba99ace9fca427aedc9876c7c91a59ce68a520eeed335513466659bdcf1)
(b 114
(k 0x2cf3d5bd334fd1f089d2d33476ce8f9eb290877696a6c9ba167899acf547d9af7)
(k 0x7bd5c0f75da671f39c36adcf152d291c87c9ad33374d91668e8da6e8a99992e73a3c66a3a8f926739ba6cbdece91))))
(b 70
(b 194
(k 0xdf080a8b1f4a52dc989ea44b5a5d5454e1683aa217b075c54b90a5a94a26cd04f71691a5842cf79ea44a94a7271d)
(b 114
(k 0x52eced2ad454f0e8f86566ecea944c4a53f438d690a0e6f88264823c7a55a2443a44cd37ece54a1239)
(b 170
(k 0x12a3ea6914a4a125cdb2cc266bb7b95688a328fa8a8ea52a9)
(k 0x2a71f47a2699a96448e44ba52176a5558ae248909524b9734b3c4dd39d2911d669ba5d98f3347d9c13347956a94a6ce9faeea12ce03c52353b3ade39478da9f91a55966c9))))
(b 226
(b 90
(b 46
(k 0x1cc9f3049b13413e3f1ad827b956c33bcb72ec27d72769765b8bb1dc6b0f1a9972999f582a31be6c976282949ad9a1bf454a5da9987d47cdf445195c8bb32cdf2c437e6ef1197330fa3cae63a8f)
(k 0x37de251a348fb3e77a96304a323d330a2a50799e956779bf1dc589ec766e0bac137ca35bc9d13))
(b 114
(k 0x3c4476967a9da80836d2e26891446128ca1)
(k 0x182a5309de3c96621144ab23c13e7928adca34dc8d4240ff279496e36823d728e9da392dcf228d1a55b240fab3108b53bd031e4d128cda308d1334df11e9bc74b73b5031e91aa1)))
(b 58
(b 114
(k 0x2a59a508fa6b1d4f50919b94e5a926508ea3ec1c1fca1368fa3a89b8e5220e4b53d54f55d1f3251edf)
(b 90
(k 0xc154a5a90a6694957670f1a9a3a8099abfa433712624d4141d82949565bc9c206c1d2a6694a129bb0ca5ace24aa650b0e8f96e848f12a52139c839b849e7a99a3f553b483d2a528f)
(b 102
(k 0x5baec9f4dc1e64ec12ac182ed3364ec30c17694284a6e1f250b04bb425378e9371e46d2850966a528f093c75033b56744a6e848164e65bc9c8f3354f47d6723b37424dab5)
(k 0x3ca9cb505bc756a5d9da3c93e23b33235033b54266b2c8e94b18479294f11b64eb383be4e6d0f54284b0422472164ab515291e64e7ba12b3))))
(b 46
(b 250
(b 114
(k 0x37c651fc873b4750ed464b940d0e35a242328f439361d546358c14995691)
(k 0x2d45fd7276c250323489052bb4923094636b24b70ed8fa528190b49cf14853f127609727b9db4b0bb6095664ccd46129b3b3480a6693a166f9768ca7f55296a0a4e7b94a59e667ebb51e91))
(k 0xa930c8f28c794240f2b31d46d4796a5b8479e546c9075475334a6cebd))
(k 0xb38c223a8741cd111d3da0ec144a126491f270b38f666d2b0e468924cc411e52993a84ab8b3c752547d5294af4b7))))))),
(b 129
(b 146
(b 144
(k 0x46531334ef46d3d035ac6a6b5a5699a771130d291935ae8a9c921285514e6a650d3b8d94a4a857f66753153b54e6606b16ab4a505dcba869703)
(b 81
(k 0x1aaab1ad0326c9f2c49523cef107cc9f2909628c87cb15071456296283c0cbb0a997e0721b6835a251e2a30d16d2d485dead095a5976a5)
(b 158
(k 0xef609ae248e6ad33c4b6a61df538d99e9d)
(b 179
(k 0x55b152b02acdac5b691695d448f3bc7ccb452d32509de4793acf0359f34b62ab281a0e77b04a5)
(k 0xc14250746cef4b52113aafa8a2863612b50c34ef40ea29695a8d2943bd2b46eea40cc53bd0760a5a086bbd42479b4bb1849529415ac1238be36a76a29b)))))
(b 126
(b 144
(k 0x25662b12329f3344f4953156252c0d1d1219c83168b97062d172f431ad3155d3b81a6ea1)
(b 158
(k 0x13e8923cb10755e90a952ec8d1f24291e589074fadc214964692a9d)
(b 179
(k 0x1553f5723d391f29891e3fb34ef18ca5063aca7252a43032c2b9a86a8ad67da6652a769ba071d)
(k 0x9f40c8196e4f99a47d0cef2944d636a3aa613dcba86963366e8fa464e521455071430323cef3ee868d))))
(b 156
(b 179
(k 0x4bc2b58a315114ad8160d2d074e46bab25da5e95cb494a7699a5eada6e4cd3b4bd5b41eda5ceae25e62bf65751)
(k 0xa5c24142c555537a8a627ca351141c5d8a8a97092855547d1162a5e83a6cdb13162a5e6da0edd))
(b 161
(b 158
(k 0x112b723699334d752c95096a7a88a63778da4242a663aab42bf5399a422ee364aa2a9d)
(b 137
(k 0x1fcbaad29452d5a5298440e0aa9a56918db969d48dced21090d0d5b54c484ff1b1f688d2d5a5094a89)
(k 0x1b68da74a1184fb52cad0bb4e96e9da46a59121b733485873ed1b52c7ea4277a626d9f699a255a7f103baa76909434ad31485337d98b4ed614ae5b19)))
(b 131
(b 196
(k 0xa5c0c97a22849ba9acb4466064f91e9e9429590684862aac9d6bd44db)
(b 96
(k 0x28b5f464a1a5eacab611ac54be5677aa7511193d66695cb4db)
(b 86
(k 0x12b3348c5525aef1b44392a5e94b4b0a89fd5a4f982c52325691a629427aa86fb)
(k 0x151b5aa6ad2652329452d5a7d88ed2d23414fbbb9844cd2aa88822e9ae2a8da359514b5de42420a12ad48cbd1c58a464f550d2b285f675))))
(k 0x65c8790c0c465738196b54d5f55d5135ce34ecd682cbc5452d465fabb11b4ec92718fe82a542a3554d97658a5ac5))))))
(b 144
(b 146
(k 0x9d22cc120e2849523ca9a869ec1e1699a5c0ba339ccc323ca11fc0cf073591e3facc8b85b34c5)
(b 126
(k 0x9cb051506b9b9429f23c8b20e0a2aad21634e70730c8f859163fa2acd314ef)
(b 176
(k 0x13350b0450d1569484d727a14a6e6b90a4b8515430360a9cc510a3a68aa8986b4a4228a838ff0b3059a9d)
(k 0x9ebedb6a73353b454c13f41fdae4f98a509664b8484eadb0babd254974ed4e0d66da9c97484ef41c95097b0e2a9a93e908734bd534ee0e3fb353b0b))))
(b 149
(b 137
(k 0x16678c2c851077891253a26db)
(b 179
(k 0x11d0977ccb55d08b478ab9cc854f88b5d838a7d072ed2f0b22613e16989e2262973c60e1f697c2d1322245ad34b0a538ccdf2c1)
(k 0xc1274e50ad6092e429360e29f33c9b304db4e967430714e6060c17ca267133c971ec5097a4ea6cc3738274d678a34516071321db735)))
(b 119
(k 0x22644b9d1909742e326da2ad504baccc59ab946318a1ca5399a9d2f48b7386ab5d2e9b33c3553e8a9765399a909ce39dca047b9dae66cdd550e5479764f99b4b41e16f5)
(b 169
(b 135
(k 0x12ef91fc4d2c435a951510b9aa4258a1a9ca3c2b4fe4492652a26dd)
(k 0xa9bc5af0b4e454c6b23d453042a6cf2ceda47aac2350a268ce47c849b85b351140cc53bc972a29c95a1433fc3490be5096b9361213faac7b0479acfe4f93a6094f514445255a4ea6dcae7))
(b 114
(b 179
(k 0x2d3330953fc2c4f3ed391f2959f6a8a72216c53ed1347b54ef48478a423c4d531616dd)
(k 0x13e47d44cd11e3d8fe4d98298a4244db68190b66cd454e3a7c89dc75aa8199af52ae9085d5547b3bc8f3161644862a428b44cf104d9fd8a53aae9092a778cf0b36e5add))
(b 104
(b 179
(k 0x3c4dd4841fdaa5993a12f47976a1b558b0b0f9998a5a1c4d4c6c53ec11e968f16daa529dec1)
(b 189
(k 0xa893a9b4d4f90f1608c24e8e2077d7d36c1454fe7c91a5db54db1766d9666093a77bd43f966085c7d1e7f4c52b6290a399b6dd)
(k 0xc514373a2a909b6f90ef60a420893fddc75628cf0b06bc2cc14ccfe459de8da42e5)))
(k 0x314971fd2b35dab2d4841fde211378acdba27a427792e5d9132759b0b))))))))⟩⟩,
⟨⟨(b 94
(b 132
(b 129
(b 156
(k 0x11f0f95a9474b4bd0757d3105ad8b0d8f91d97a0f1926283a669794b4bd1996a2af5)
(k 0x4852f4c50d38d2b23d193149091a71a325aa1a3fa964b47f6290ed50fe9d98a83a42519211b47f0eea33a835cb48728d1b236ada868cc853af9))
(b 125
(k 0x1fdca7cb9d1d32d07)
(k 0x9d23ce7047b2dca8c9c212a629fcf56ac34a28c333cf14651d83a2a7092f10f484db358ff156aad441db68c99620edb35425ad546e1ea0bd43b91ecb23b195781ae42d528d1532d6af9)))
(b 147
(b 158
(k 0x87a5abb86962f14558140c9f2bd3d334a714b43e1b0b4ed3111b69a5b1d1ca69a068ea825e836e670d46e1e153a3ab50f46d1d56ccd4a65af9)
(b 123
(k 0x14b35a3ad308b5d95e66b949f33c07fb6c748f53c1c2630d699769094e9e91d2ed317493e4853d83853c84ab4c65af9)
(k 0x8f9254e85a7b0748c1e26b8691ed33343a5515da169ea8a8e85463aa7394a523e0e8aa6cf9)))
(b 167
(b 129
(k 0x5cea3074848b464e33142d60e94a328682060e62906b523495a2a62cf10d97899a975138c33917218e9ded523a658e95199a6d8255137521c77334fe678484d6811b487314a32556af9)
(k 0x13f0729ce12bc16b0f86a428eb54ef32c3955ee93345a99645946909196d99af9))
(b 107
(k 0x22aaf3343563e3548aa0ef124d3b46cf97a99e077a2ccdc64554546c25f1d45a42a2a74b71cc4eb552911545a4294be56ad342ce1)
(k 0x4b55124d454ec5a9a6d5384a742d1d38ccf33496a166d843632f11124e99f1d4ed076989ebe4ef3853b42ccf38c4b65e719a62d5de50ce362b54cd8a9969f)))))
(b 82
(b 129
(b 161
(k 0x4856a3f9d4cd444ab234909ea568e246a871507f569ea12156b2cea43b9c4394a4a98a1767f3153a0ea4ed6c9346546d703ac76424a98a51a220c54eb3ca35a85693a7f11956a8cdb2850f03)
(b 156
(k 0x5dcacb1334ef4c53716228a228f90eb5035aad1186a6277b2c739ae8ea2a839de1d50758bd423aad47cb141d568896a6690f19)
(b 126
(k 0x20683ad54d4b4cd3d51f464e91ea86a56669d271cc40a13aad60612358ad47f38e56989d216b95bed038cd142c57a5b90e4a94a7194205e669768d1fc2ed62f538d571d)
(b 131
(k 0x5ac0d2b48c3ecda98aef0d21c256ad7daee4ea76297194adaf2d09d9798a909b6a582858b0335dc638d195cd4b4adf71d)
(k 0x454e3484c5162628fe752ec2ab035a9ea71a328712d1b9ea90976369b68d9c6ab)))))
(b 149
(k 0x72a8d0b51428ab521cab81a16cb107515364f9f2166873e48f2ad96e7)
(b 125
(k 0x4550e7caf4c32ee98a7a9d9cb23385192d507)
(b 161
(k 0x969768ca465ea2a53b6c27e4643a82246bb7a97ae73840e75dc8ca7569465ea06cb1aab5)
(k 0x15f13d81b2e3a72b9c0757290e919e3073ed15081d1ce183881c1d0f1d6d890b8d23434875552d475aa77ad48c96a1458399e6aa168cb5c5295b1d455b67790b28c27a8f72a17074c4c3455cebb)))))
(b 76
(b 129
(b 126
(k 0x2549da66718b238d2b032840d69d5a9c6275de4aa5262ac4e71197aa0aad85aa1656fb)
(b 161
(k 0x5192b0305bcb56aa191a7aac450e424aa0e5198ae70a1a760ed7)
(k 0x95a5f0d12b7d9425b9ae06d5aac4e751cd736c7f38cc54ec748a962628fe7195f23a95c64f538df66bb5483a5212af58aa1aa3898cbdce41daef1)))
(b 149
(k 0x5ca8b0314667b9d2d38d0b0cb2e63a4f895b8e160e3578c4cfa296efb)
(b 125
(k 0x45428d7a67a6e4f93ae72c4d73ed07)
(b 161
(k 0xa31fcdae72f49535c5e8a32f4af739ae83bd46dc642632d73b2c4b5aab5)
(k 0x15e3f93e6bb54b70714b5f6619b66b885af5ce659de354cf3c4e55ac3421a57b6c952c59e72a165399632ce51fd0b2f4cf739df07)))))
(b 88
(b 126
(k 0xb75ab4ce902eadc8528862629429f0818c5a6719d29520e74a8a2853109255cada6fb0a728e0e284bb3d4cd698285968748dd2e705ab553a7c99ad7)
(b 132
k0
(b 86
(k 0xb90a12b4b27d93a1d2ab21cdae731428d5a628214e838a74c536a7c0fe4928d5a6599a1f6d546cf12ada695)
(k 0x1b5e2e724cb13553b40c738dae53ec74916589f643a743c4da6d90a5c9f61ded3444bb1164fa1c74bed3ab7))))
(k 0x13a28a7c77164b522cb13ec40e76a1394165ce6996a1ea593ed3e124b932c7cb4ca34aa2429e0e749c6206e32ada6888a2c34b7444f9355232c56acf))))),
(b 110
(b 149
(b 96
(k 0x6f8923897287e0c8511d38a6e80892818a1e0cf146e1e6d23b1f336b9ad68d85fae686fb)
(k 0x46c8999633916553c50f1e2288e29d942449b4819f626a4e78a147c89a1f6df29d231653b24e4e3e62660de250a44164fb2455649ca74293e5096f2852751caab9))
(b 109
(b 96
(k 0x3ec3ed073899d3747c7da7c248e290907429640e8da388a30f)
(k 0x39bed1b3c444d82459e25551d0f27660882958a29b9013e52b1fd4b4dcfb89a1e23aaf44871112af1fccb789b42acb226906788ce8500d671c1bc51336a3ea391229df6c5))
(b 169
(b 84
(k 0x3ece29d285133c42a6fb47d3a6594278a0c44e3a269e23cc8eabcbb43d3a5918e0df57d1cc7939e66e8d6539551b51f4762660de291)
(k 0x3ecaf035914e26595e6d051e3a6738b1431e76b7a6e10a22288c131451a39e68f9f69d))
(k 0x892742acda28bc4a11ce2149d314e228a36f9))))
(b 98
(b 109
(b 96
(b 132
(k 0x7f305110e67d9fa8091b7c945072ac74a068e9f684a0e80b1c74a326aa6e298e33990af3)
(k 0x43c638e943d032ad0944d0740479a1ec7b78350d60186a710b9798a243b8c3b8fe851199da8a959be81c3f0659089924e34ac852c895bccab4654346d72fb))
(b 132
(k 0x39a150f3547c847ba572759aa4948c7c8ae3cc63be4db3ad1947a6e08381a02b93ad1d123418d639a3638be5820f993b05373cdaa610a2a3d1b659e60e963bf51b4248c8e6f95c9aae5)
(b 146
(k 0x2bc719e67cae4ab28c1572b48cb28da1473)
(b 66
(k 0x182e343c7d8a2c0cc73bd01254f918f0f6090a8318e1e70331c63c3d1b48d825933491879b072346cb29ba1e11b87945111c47d1acbabcd2a38d4b46df6b9)
(b 86
(k 0x16403ce346d5e23b4b0ba8dae5137d9244503b1251b5c9822e9be6d9c67d946399542ad966093e2e9c680860aae1e6d)
(k 0x8504971ae4c7154950e32ca3a5799a3992a101609fc79ae4aa228491cd0162c9f4dcda0c72e4b2ab3ec7342c4d1b))))))
(b 144
(b 117
(k 0x89adf034048949c2754549e0680a1e4493e6d08dc0cf330a5440ce2d72fea5881b7d3149e5615624a0c2e91eb955e264f9aefb)
(b 111
(k 0xdf5bcfd2a647bcd29355093bcdd4047995e669ba80a544e9d28084ec0de68493e7e91ed70124e6df3cd1d449d2308af404f33a48f4e888d15013ce26fb)
(k 0xe503cedee55592a93b14cd184fb224592742750e539f68e93e6e99a6aafcd7)))
(b 149
(b 111
(k 0x2153b52d5315660a261232aa3d13215f28083bcd48f31d3a0e58dcd5133f50122dbc246c1309ca799569ba7689a54a2a068d9827995346c51a741c64ec17ca02d7047a25132490a1c48f31d3afb)
(k 0xa37290a8f0a34790a87a7406d5fa247148d5f35df2256fb40d0143cd7938a59f72b40c614062613b87afd0135d3ac1))
(b 99
(k 0x1ca58956f9404dd32c4394e66afcdf1fa7c9ba6f94eb913a7c9720e2cd55a1294a027da466ea6e479aac71ce6fa468792a838da6b9d6083cda471941c2c8db0f35df2c1)
(b 89
(k 0xc709a9b57e558116de77475720db35274c748d2735d82f908eb5cab1b4fb6284e9b49536c853eccb5f848cef5fc3d1d3347cb5d8307)
(k 0x35cfba1ae666a6eb7a268da744f94e1dee5274d7639ba658d666aacbf))))))
(b 90
(b 144
(k 0x3ccaf4046728ca72ac1af1d31ce941cfb7e8737982cdbd1f4dc148b28f9af3b57c1f71d95a4a9ba7a84d4e02bb0592ecaf1dc9f298e20686fac5130b238cadf6b9)
(k 0x3b956710d45312487a6e1cec727639bccab38a3ebb1ec7ca1e4d8e24f99a55a0e579623a4b11647124d8ea3))
(b 120
(b 109
(k 0x13afb0c4a338c951b4475de8c9c27c9463bd3e12aef1dd721248731d06c1)
(k 0x10f1ca87abd1926cfb27cb9079c7cce3349f3049525d015c9363683558e672e4f3394cd2555ee3274336524a8da7d97e4e891954f941d0f1f2bf25d82a3))
(b 144
(k 0x359056a5925ca329c404c208303144c73bc578de47bccb28dae4ab18295895c75035a9560a6b99648ecad72fb)
(k 0x1046d464b50e98dbec18d46639563a4465534af36b57d9c44ef067488202d3b46d6a0f951afcb5104ab36c3d1f))))))⟩,
⟨(b 146
(b 174
(b 125
(b 197
(k 0xaf1874a44a546d1f4690693f95e912341b51e348ca4891aa92841cd665794e54922196bb36d515d5152d4af358db1ec8f30cd12fcfe99)
(k 0x16547942e92d4233211996b154744a5360e86d5a55253834aa4bd2656a50c1c132b7d2e3e8a853c7e0eed))
(b 149
(k 0x2eec29ba86e74a51f23cd1047d2d965c97f1928430cfe5d95e5f8509464c9fc4c94248946872fc5992280946768fe8f1224cabd973d)
(k 0x11b3d27a5781253273abd4e4da6307404cb06dc76c24ce028a8f52a4b532c8d475011528e9ea6591a8a9ce10f3180a667abb11f466966d9868394e1767f119438875d986cb2367aed)))
(b 170
(b 125
(k 0x94a6e0f5155ce74ccb9266abc641b5324897b0104091e35a59865e86b2ec7f23ca74c972a9)
(k 0x152d136d2530ca88b52324caa48d689665ebcccb2669ea3261826697330878ccf55165bb4265769499701))
(b 182
(b 125
(k 0xbd9034b4dc4048f9ba965590224283a6cba91121c1a4616b0721e9676aa454a2a8092abd0bdd2ce699922659151fe421156d9aca71fcbb5482cd630732c7f4860299)
(k 0x8e9b6a9444b13cced3a4a59e68eaaa90c65010a95d94e5c94607f5aaecaf29db67999610f192a5da5ea0211ecb2d47f2bdd33d))
(k 0x2a60ed7b6a8619b3352e323b515ab93d3cce9335079b9eb23))))
(b 111
(b 114
(k 0x54a6c8f29c492bc7524454a8e465da99892152cd8d8579ad23212844674ab39ea9b9594f55759d1f3d4a21db1932cb52331ba3a543a4fe53a2a5aa02a3)
(b 90
(k 0x1191cc872bc15e3fcdc92e9090a0e3261962d30c6618ba378e615719404f53db34198d6268962c8a2378464d658b2cf52a4d13d869a1cf3345010a9438de689eacd3a4d28f)
(k 0xb53b42d61e11fa5a7b0f48cff7691f8d9c2890793f9a251a1659cdc2cd6a4790e859da405468dc248d847b44a3bb8fe7487492521289a634d672d4e94244250f3fa3674b44d2a1)))
(b 156
(b 194
(k 0x69a8e6ca029141d191d40675dd863eb99639e8eb1d122b0a328a9a658ae650a0f0f3841a681539225496543d1b13d54903153580e52abd2a4d1234792844a8ba813fa0ecd)
(k 0x5daa53d3fe3e3d4ffb3a448caaeb3a844551b8fab6b3ae64f4d93fd1b4894b0a966a2a69946ff46d0740d1c1eac36ca4a8ca7a23321544a932cf55547ac1d01669c2bd))
(b 171
(k 0x43e7acb36ce13cc2f61eb39feab9d27aa250911fa1aae17b3d87a1243dea03d66c7cff4250f3b552a7)
(k 0x40aa5773d50f47c2ed162dd5e599ea48cff54a37472025b94240a5a8d9ce202cd5991b36ce14f5533716a879528da027aa42bd))))),
(b 169
(b 180
(b 156
(k 0x1394cd5f475254ed5b0c25191b47)
(k 0xc7a1881ad55b207434cd2e66a8e3347751c5959a242d69684b5aa49479b8586069eebefe40d3d236e6b3848dfc51f0ebf92230da45ce068ab26c7afeb2a8eb3a5e873b))
(b 173
(k 0x1af37146a2aa35b4754367ce544c1668936e8a2b51d19651b5c9178d2c112db4b92240c613c49f335963c54733)
(b 110
(k 0xa1a441842531c4d4893e569b489061568daa3846ced8b48d2c0dacb204972445d296619d873cb50189b5c9e92e4193e5187f2d4cb6b89db7cbb31d22f1)
(b 194
(b 156
(k 0x1cd5acb27ca3a8c2d4733f98e2b88251926146491b502508c2d705f6fa7a5897691)
(k 0x30b2c1b501094e772a8c688c24794a269ca40a669104ba3e8630836a5c91184546026da167328e7673a6608161b0b014ce26d7))
(k 0xf12764b88cad4fed74cc8937c4ed4a78a446196aa19e228e7e9ace5474a59d92644acc6b816b8772accdb32d33a18c2b7a8e092891841873d5996a6db969606db95032470ec9d0d475bd7f52e7681)))))
(b 179
(b 108
(k 0x10d0f93968a85a0684d2d210df7e9eb3b1738ebc513)
(k 0x819b44edfa819eac5886d2d5f4dde2a1a45331fa4596a4f99a4b8f97291210248aecb578b6d1307f6696a4b87cade2678a1ad70d79d8c21841be6d9da26911b2d75b9ca78933134f11861aa3))
(b 119
(b 108
(k 0x25d034050d122f104d48a272d3944067284a1aa39ae225458190139ccd25dcb4b)
(b 99
(k 0xff01a5b95133c48082058f013d4bb729064f9e26bcdc7a89a309e31b13e819af0d)
(k 0x1135ac04fd4343cdce8a8fe10e7323d3b80852d2d1b13b36a26813c5be9111b81839cd19bc050346dae971256685dab49f86a5a47836ad49127e02cb)))
(b 189
(k 0x1974b3c4659743f92287254ef1fa4050d3d4ef030cf6969d86199be596899e26f899b95461fb3b46ce525ca33d50d1ea868fef121a80c4dae52d1b145a5be4ef44c4069678c3566b5)
(k 0x454d6fd42497125475e24193e7299a80b2c2034b729e23693ea30a37a86180a26d7)))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0xc0100100010000000000000000000000000000, 0x40000000000000000000000100004004104d0010400000000000000000000000000000) :=
(b 178
(b 114
worker1.2.2.1.2
(b 94
worker3.2.2.2.2
worker1.1.1.2.2))
(b 202
(b 164
worker3.2.1.1.2
worker1.1.2.1.1)
(b 214
(b 176
worker2.1.2.1.1
worker2.1.2.2.1)
(b 196
(b 164
worker3.2.1.2.1
(b 114
worker2.2.2.2.1
worker0.1.2.2.1))
(b 164
worker0.2.2.1.2
worker0.1.1.2.2)))))

private theorem closed1 : ClosedState 279 (0x40100100010000000000000000000000000000, 0x40000000000000000000000000004004904d0010400000000000000000000000000000) :=
(b 163
(b 196
(b 159
worker3.2.2.2.1
(b 180
worker2.2.2.1.2
(b 110
worker2.2.2.2.2
worker2.1.1.2.2)))
(b 178
worker3.1.1.1.1
(b 184
(b 146
worker0.2.1.2.1
worker3.1.2.1.2)
(b 190
worker1.1.2.2.1
(b 202
worker3.2.1.1.1
worker2.2.1.1.2)))))
(b 157
(b 184
worker2.1.2.1.2
(b 178
worker2.2.1.1.1
(b 190
worker1.2.1.2.2
(b 214
worker1.1.2.1.2
worker2.1.1.1.1))))
(b 133
(b 184
worker1.1.2.2.2
(b 178
worker2.2.1.2.2
(b 169
(b 190
worker1.2.2.2.2
worker0.1.2.1.1)
worker0.1.1.1.1)))
(b 127
(b 169
(b 146
worker2.2.2.1.1
(b 156
worker0.2.1.2.2
worker3.1.2.2.2))
worker2.1.1.2.1)
worker0.1.1.1.2))))

private theorem closed2 : ClosedState 279 (0x400000040100100000000000000000000000000000000, 0x40000000000000000000000000004004104d0010410000000000000000000000000000) :=
(b 127
(b 94
(b 96
worker0.2.1.1.1
(b 146
worker0.2.2.2.2
(b 156
worker0.2.2.2.1
worker3.1.1.1.2)))
(b 82
(b 144
worker2.2.1.2.1
(b 109
worker1.2.1.1.2
worker0.1.2.2.2))
(b 100
worker3.1.2.2.1
worker3.2.2.1.2)))
(b 133
(b 82
(b 117
worker0.2.2.1.1
worker0.1.2.1.2)
(b 94
worker1.2.1.2.1
(b 100
worker1.2.2.1.1
worker2.1.2.2.2)))
(b 151
(b 100
(b 144
worker1.2.2.2.1
worker3.1.1.2.2)
(b 94
worker1.1.1.1.2
(b 82
(b 109
worker0.1.1.2.1
worker3.1.1.2.1)
worker3.1.2.1.1)))
(b 121
(b 163
worker1.1.1.2.1
(b 157
worker0.2.1.1.2
worker2.1.1.1.2))
(b 157
(b 109
worker1.1.1.1.1
(b 82
worker3.2.1.2.2
worker1.2.1.1.1))
worker3.2.2.1.1)))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3.result
