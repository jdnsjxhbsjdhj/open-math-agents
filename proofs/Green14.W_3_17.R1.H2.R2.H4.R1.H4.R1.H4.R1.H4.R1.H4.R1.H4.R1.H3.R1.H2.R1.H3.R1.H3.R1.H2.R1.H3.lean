import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3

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

private def cellTable : Nat := 0x215057fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aab552a550a75329548a350a813e9e4ea7134994c255248f472351087432110682409f4f87b3d1e4f0773a9d0e672389c0de6e369b0d6693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190b858260f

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
private theorem worker0 : ((((ClosedState 279 (0x42040104800000000000000000000000000000, 0x40000000000000000000000000008000885a00c0000800000000000000000000000000) ∧
ClosedState 279 (0x42048100010000000000000000000000000000, 0x40000000000000000000000000008200889a00c0800800000000000000000000000000)) ∧
(ClosedState 279 (0x448040102000000000000000000000000000000, 0x40000000000000000000000001020000821a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x42040100200000000000000000000000000000, 0x40000000000000000000000000008880889a80c8880800000000000000000000000000))) ∧
((ClosedState 279 (0x20042040108000000000000000000000000000000, 0x40000000000000000000000000008020889a90c0a00800000000000000000000000000) ∧
ClosedState 279 (0x20000042040108000000000000000000000000000000, 0x40000000000000000000000008008200a89a80c0800800800000800000000000000000)) ∧
(ClosedState 279 (0x80042040100000000000000000000000000000000, 0x40000000000000000000000000008080889a80c8880800800000000000000000000000) ∧
ClosedState 279 (0x42c40100000000000000000000000000000000, 0x40000000000000000000000000008000881a00c4a10800000000000000000000000000)))) ∧
(((ClosedState 279 (0x42048100000000000000000000000000000000, 0x40000000000000000000000000008000889a00c0a10800000000000000000000000000) ∧
ClosedState 279 (0x8042040100000000000000000000000000000000, 0x40000000000000000000000000008000889a80c88a0800000000000000000000000000)) ∧
(ClosedState 279 (0x100048040102000000000000000000000000000000, 0x40000000000000000000000000020084a21a00d0800000000000000000000000000000) ∧
ClosedState 279 (0x22042040108000000000000000000000000000000, 0x40000000000000000000000000008000889a80c0a00800000000000000000000000000))) ∧
((ClosedState 279 (0x42840104000000000000000000000000000000, 0x40000000000000000000000000008000881a00c0a10800000000000000000000000000) ∧
ClosedState 279 (0x20000042040108000000000000800000000000000000, 0x40000000000000000000000008008200a89a80c0800800800000000000000000000000)) ∧
(ClosedState 279 (0x200000042040100810000000000000000000000000000, 0x40000000000000000000000800008000885a00c4000800000000000000000000000000) ∧
(ClosedState 279 (0x800000042040100280000000000000000000000000000, 0x40000000000000000000000000008000889a80c8810800000000000000000000000000) ∧
ClosedState 279 (0x42840102010000000000000000000000000000, 0x40000000000000000000000000008000881a00c0a00800000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 124
(b 141
(b 179
(b 165
(k 0x10f45903394b50d29c2dd1721)
(k 0x54c146f25d254a55d2d53f4b53344d0f42d0d0bf86a3aa7bdd27105a994eed4845190543d211134ba7251ac292907452297e428a2a429ca2caf2d93925c14d2e3d814d2f6545907454867afb))
(k 0x9bbf51944d0d3a441cf7468da9ba4a3e9c604153a9e36a5414f454698aa37d840cddfb0f20e253214ec53c1dfa518a129cbf25ca308d51a2def27))
(b 161
(b 187
(k 0x11f3ccaf2162a9e682a9e494af3f5078f9e429d1e50a0a569327cafc0a785a64f2568ee585394c519478fe23e4d2667e8fd8fa0e7997516a9)
(b 179
(k 0x102a92b4a32dcaf284f33f4175528f82eaa4794091a5bd3c1e4af479025b91abf)
(k 0x86bcd0f10f51a6670a4a85a5614657b863e8d3f417502469e65095e15a81284997e846c3d7f371424351d4c4a722d5211e8d2657ef9)))
(b 156
(b 169
(k 0x26517a9c1d1949413325205b33738c7908b8b95a9294685bd49291a4ed4d42d1f3664e5da8e9b851c94bf789e745)
(k 0x4748b08ec9dfaa2a328991a799693ed257c88bbd55d4e51d5152544d033b41c1e68d2a49987adc29e169ca2e8988bc75f218d5d41d258784ee17357a885c95414d4f34c53944cf54668b1f))
(b 146
(b 169
(k 0x5a95afd2fca90fd8f83dab48ba2e5a514b592bd449d7e74c64970a77985da2ef122d525a95f21)
(k 0x508f31743d0313194732fd0d2dc54a1a8fa527aa2ef33a48b82fd4e579ce427a9e2f90bb2851678a1a5b9175691f43d279488144deafd))
(k 0x37994a31fcb515ab720c1277a90d5a810408def58ba6e948f64c9d28f0272fd939f2a9255165787e9ea813ccf94b4b75691f3f5073ccfb1fa789f6b73e52e0f98c99546c5)))))
(b 112
(b 156
(b 160
(k 0x8f8649dc3c8ee8f22c9b9a96f0b3dd253fd131725953b44c42d75278c8aea164aa49054ec6558c852dd2703cbf55d0287e9e496574c68f9ac5c51e2eaa823e6ac922e4e89a4b11)
(b 202
(k 0x1e3130c9579e24c9164ac3c14ec98eaba78a4a45c2c14f1964a4a3991705)
(b 166
(k 0x464fe3ca65171178ca3e959faa9a6eb08c998a9d25)
(k 0x22dee9dc45193e43c5259bc151341c428fe45a2e78a0a28efd46513415254c66e0957ea2f1d71ce4a71378ba16989168994e14e4cc3c8baa69b917058c8c954c49e0aa9ac2a4a1ea744e0f5d))))
(b 108
(b 160
(k 0x6f11123e2e939e440b14b722e1174d9b44d174f9365024a9120433dbfc4b18cf747a8444d1740a22959b27991e8d)
(b 176
(k 0x1393fd0d235073dcf31d30505a748c6789e69091a1c674c5e0b130f19b9c727)
(k 0x28478b74f341c86a42ff3dce3040b8d5d86a4a908fd38c790e37e8f231c5c957f849dc674c14f943d0d788a13a60f39)))
(b 180
(b 141
(k 0x205054e48b435113c50b49c45893a14af1fc8f2048b53942f7)
(k 0xa71173a50a78a84f907ca550ac51177aa0a9393295850c5db211eaf0f239a64b7224a54348b64bdc46853c5c8d4299e3b98a192f723c86a76a288f5395f173a4f212b172bc74a2ea111f3ca64feff))
(b 196
(b 84
(k 0x3248dae8de5da64514e96e87e84678a23173e5057198a83a543f50d4dc9942a0a3c99e6c976839f2028a550b172edd2a1)
(k 0x142730574283e1fb0d398ce2049b5c9e2032a65c6fd1ee2e8f29b0dd829e295459bc33cda12b3118c7d3d50a374955c82ebdd160f58ba3e93c347d3a49922cf28f))
(b 92
(k 0x42932f737416e1a4cbfce922c535258683cd05fef521a82a4e4c9d24581e692a1584c922deb11)
(b 84
(k 0x494ff264829e27cb8c8b92a8291a93850bccf13dcff53864bdcfd3fd3311)
(k 0xfd22e6490aff314e347cdd3c51d495350797f9c6459ba78c8410d160b6219e53119c3353c443d50a469326487bb2531022e4ef388a1e85a0b214b5073a445d0286a4a2148b88bd4df49)))))))
(b 160
(b 121
(b 108
(k 0x42c2363e7988d26e4f1111aa29e6b73e45cca993ace95a9e9b9c20ba9b1b48d5763e81)
(k 0x8895c812144454a85902222789bced464951dd528b2dc1193298e3e9391a7d831c45214952d3fd392b9f2a3))
(b 91
(b 176
(k 0x15a42a32af22ccf2fcd90793252b0f6bf579160673d866418c63dd7eaf364cf22cde25c9c23d863c9364587695d463ccfb4352156837a664794e3da42af102579423d9735fa962f13)
(b 161
(k 0x578f293c7c19cc328c8f578c245b2424f2582a5e86afcd9)
(k 0x2fd4a70857d151985bb45688b28d192768bafc5fab60a47d174ecc389b8d0d3ec71a260af8f9e4ad8583cabc4ad4a23d7e5096ca32151911f57b862eff)))
(b 103
(b 177
(k 0x1fb294be3e7cb8c4a68e8faae50a6e97c44fb2ae719122fd063090211127afc8922d2b2bcca1fb1f2fc8106f7f8963d9031130cf22b48f11e889f67b12cc31398895a5f9863c9bd4317)
(b 176
k0
(b 207
(k 0xffa39da50c142a4de3c902f70f72fd2f379864085fc1506116e34aced204415daa99c6bf3282fcb70530d2b204e105d8298630dee7d9da40bf4f20de8b2b4c31b41bd1e96986bf2054317)
(k 0x1e4bf82b8d0d24a97a328f8f2f715e508f29589bbdca138d7f17))))
(b 97
(b 76
(k 0x12f86b845154eed4e4fb494a13c444d4e45b8c29d9214e7993916f71fa9ba264599207bb254e7922e4f11)
(k 0xa711f2e8967f9948b1ec24efd28cca08895dda7b9749e3d976146e12edfe830f73fc4b1ed9271a228984f3b44b2ecf729c7b939e41ed1623e7c98c8b2783c92d1e5d94ea1))
(b 109
(b 76
(k 0x22e6d21542548f27bab40fa79194a10f2f742a9c2fdee4099250845e9eff3dcf29b26a929fe86854c7d2b4dcbf0d653a1ac93e5ee8f)
(b 101
(k 0x1373cc90946448f24d842bfd1e40c5c3ce23273e422e5d204e33e55a7b)
(k 0xbf47c5ca32b44d91e29c9b1028f8b9e445c794089cd95234a50b7fa8aed041a8caee302bbfd4653881194834d8214ae83192a787e409e51ef7)))
(k 0x22ee311771916a725476a6cb703cbfd063f43b1ed165b94ea1))))))
(b 166
(b 76
(b 115
(k 0x797ea5c2a52e1fa973ca566cc148508bcacd612f394847f44c85445fa579944b828573398b94e72a16c3)
(b 97
(k 0x2fd4f1394a537869f72544497a22539da71a167ba0e94a9efd03861b31478fe4c4e1414fd5c87947c8f30d4ec9)
(b 109
(k 0x8fca5210c394c5cfb44411b176e94e4294a2b85162f296190d47d2c117869451e3f86b18d214355a7dce4326621b9da27a6e61864a6c8d3f83e94e7dc5d1f4848d384e93cd5b05)
(k 0x1634b62e729fb2923d213ed1110d47a4245e227dd2c9299289a3e888a91e4612841ad1e61afe2e03cdce52acc5c45e231341d0d7ece426ebf6492e56a8e7e8bf29ce32a4795162f05))))
(b 64
(b 97
(k 0x3f4a338cc908f3edf2a78fe519293ec97c451f485928307f9597e42a342531f46853c152964a2679)
(b 103
(k 0x2b51aa7ca4ed414fb15a538f271c4c83)
(b 109
(k 0x2534541d0f42ce94452115aa29d211a8f20c9b53e52519c66304794ea7c5e5276a2290a167c9c69b9d2751f688a42719d305074a8cfe76846ca4e31e4a31ad5a15b453a51f39)
(k 0x46c7cb72a411b1f9ca8c95))))
(b 70
(b 97
(k 0xa31e5727d97c195463c9864f11a6496e5093961902889fc284fe8f)
(k 0x8f20cf348447a94bb26cc51134689e1fd1e388f20bf46cdd4a5d98a7d0792bcfe4d946222a3629ba47ba420d4a3f8dd2bd594651113d3129546e3))
(b 97
(k 0x2fce4272c95c91a4b94e8f2727194229cbb3c9fcfb)
(k 0x23e409baad09717a7229d5a29cfd2fc6b3247e27a9430c1e47a421fcc313cad3ec8fc84ea15a3ca9ce94c4fb8281fdc6ad23c7d9cabc4650a4a94a50894adc3ed4e793652ebb)))))
(k 0x991615d8fe949865284c8f2bb11794a952e253272855b1107da355a839fa94b74295fa4dcf3569e27c85dbf4f143cf949d16c510529cf9378fe57a32e3))))),
(b 101
(b 179
(b 187
(b 160
(k 0x2930346d0d465435352f099d266a8cbb424d1ea48e64ea6b250ba9ce928c979535595d56d556720dec7187a491e8c9cc9b3aecb11)
(k 0x29c51e26869b676af2b0aa69094e8dbcd453ac88c0c76a76a1902564db5261a0b5c4daf3923d2d275c6f90b29cceb23cdb4862292a3a23b494ed0d4b5257ca16e9))
(b 177
(b 160
(k 0x14d55cad2729090ee318ea38e675c94ff47c243553acd7436b2568b2b0aaaaf2a39fe7311)
(k 0x273113acf340cf91fe8890e659333e4f335d1f9cc342af11057c45025cbfd0d40cb58c643be672a5b8c1e67f2e50d21caf11672659397c976e9))
(b 197
(b 163
(k 0x4eaeccb0aaa749f1cd6b9294ef510e398399bc4521d212053a5893ea9ce4c7)
(k 0x4e50d052637210e6439024a88a5d98f39749c66d9db073ad0b40c8da1676a7281aae5248f464292cfc38ff392b622f5))
(b 117
(k 0x2dd393e429d0a92bd48732cbb0f9a2b5d11)
(b 87
(k 0x1eb452052d3fced2dd11043c1e72759da858877c93e81cc420e2d749e6659da84a9685a071d)
(k 0x1d3398ebe5213b52d514c73ad0940cff3d42d739485f276a5a819ea7f89ca04f546cff4b4d71cc871f29d2ec6b4f))))))
(b 173
(b 187
(k 0x1daaf065659ca90c7ccf1357aa072d15e6da36409c64a97a72a5e928ed3d50d394cb491eb1114698a9281a4a5ea22d70a2d3d5d76a1a8d9a2b597a929d29d)
(b 163
(k 0xbb86cb49d32cf50cb929ea76cec44e12d7)
(k 0x7a994ef0c61c7217a9b44b5de2266d7ac249d9fe9ba0628f1146c457aa7477a9657a764e87fb94cf29c9d439ae4ed96276af43495444d77aa344e85636a1a999fe929da2097abb)))
(b 149
(k 0x1398fb6d4d35ca0a36475419ca5e17b274752188bcd193aced13777a365dc0c2232776a1a79a42a0a725e9ae8191d13932cb50335cbd485df090ef8da125062690a464e82f6723ecdcbb4c622ff)
(b 176
(b 159
(k 0x12f0e99cabe91adea5a37132ed2108d8d90ea897692856d5cbb9087d5048d2bc9d2ee733b0799d91e2686bba4a7978ca494af1bc2057a9dba4a7a3a1b27)
(k 0x19e8393b3b0af4ee92a9c9d2f2a67ac25033b4ff1397a9274ed474bcad75a6b13))
(b 170
(b 184
(k 0x8fba52f46cef4246bc9c2763697a3e938275c76b1cdf2639df3b)
(k 0x9cba4ef46cb9057be67297c34127b1902a7a3b397c9de84a268db5c1f33b48d279c8226e39ccecef3e422739a3c9d02f33fc3e44ed7a7cce5d2899fecf))
(k 0x3a57af93bd1b40c8e8de5ea4a75a0677a1a79c8cf5206057cee6b0327281a928f93b214943290e9c93b0d7ca36849da7f808d908fa818993a93a3b3b48cb746d093fde6e3))))))
(b 149
(b 166
(b 176
(k 0x10d04dcdcbd468fa5d8b2a1b392ee2f13)
(k 0xa2889cbc21dc7172f6728d843434b924caf9891b4ea435710b98a2e5eadc32a72a68de8c9da22679234ed4d8e35e89cc4e2f2d14d9897a8993144cbd4865e09eafd4f71ce4ed4655946e2f05))
(b 156
(b 168
(k 0x7913b8793aaf4251b13b4fe3e88a465151d32d5d4e636c928a8d99696af44e56598a66828e69fab275a229aa3b17)
(b 176
(k 0x137474bf264266a275a5a99a2f3b42c535094c9168d9c679a1727)
(k 0x4e676af16e9ca3e8ca4e4743295e518f2439a29b38d4514d179697b094c48ba32649764e96f0b17153662938a6c9cc92347d9d97a8b81966a538a671c9c46ecb172f48da2ea7a6e1948d87cee5b05)))
(b 168
(k 0x82cdd093bd1b09957b6c2eca523636bd45ce3)
(b 159
(b 176
(k 0x44c2b67aaaced2b5651d43c295318b97a8e88db254145d0d9dce4ad91e4a8689bd391e5366ba2e0918dd95513457b27)
(k 0xbca2e90ce4db42499a4e1933b49cd745c952dd139ca1212732a3c712a47d33c9127495294bb6dc34bd))
(k 0x14e64a93274c410d93d6513888a6c651b484d777c244b6120caaf127478f28d424a51f484a561adb38cbd)))))
(b 113
(b 116
(k 0x8151b5e73070e64584a8fea32a48b244277079ca2298a74af74c150927291a2e9b9c6459050e61033b46cfe57ce4d18ebccff)
(b 136
(k 0x41d4f173fce91174993a5784ea9f178e97e0fb1724cc9194952369d1c4992be7705)
(b 146
(k 0x31bcd05126af27ca735c25f3983a1e81a167fa0a1326d13f43d11519f48f2ec1f5e62e95e6491e9d9d94423b394351146de67a84953a3eced1d2ec958299509)
(k 0xa3325379dc15094742760b0b14e4ec9d8292a4897e5d90a579652753924deb17))))
(b 173
(b 95
(b 109
(k 0x1175fcbd27453cdbbfb2692a225e9fe869943d65b090ff38d72378ce5484462693994bd4ecfe8d)
(k 0x414f284a22a738c813fc22f4993a127fa22f5053c15b67193a24eed329ea2ff17274f23b547325272f65e7c89dbd52712720c146f32d1aa9))
(b 71
(b 109
(k 0x6d9fe9b9c51126a0719dad73576a8e88a267fbd424f357a8a7be50f4dd475752d424e2889fee303f91ee37a90d6d90e8c99682a2222f0f3d4a7a3f273e429f6b9391a9b9f305445daa7)
(b 99
(k 0x1c4f523eff4449388dd3cf94ed967f9ea95a2214f4f3e4713460aed)
(k 0x32d2b2050525a82a45171e41da795393667a225eaecff0e33fd264699e5e9da1178dbb596514f938cf53fe0a6b845dc73b3bc6f5ad2f46c4ed927c9755762eed53a22a9)))
(b 91
(k 0x7fa4e7aa748732ca334423d72658ed3fd3a88b243be6e8488f4450735d093fc76a22829fe839ae84876ee23f4d4b49d4151141cd72697a222f529ced2f45332c3b2c6be3a4f53fe8eaf)
(k 0x9d99248b6ced3e50935cbd1b481214cf11e769b67f84da3c6d3250951d1f35cf25eabc2f60a4994e6baec43dda719ea7f92738d0d3d5112f4e93fcf29d))))
(b 179
(b 95
(b 117
(k 0x82ced27204f976a9cff4342863cc9df27f8f982a0688b8c9d90232881ad72744c89c45c6849fef5)
(b 109
(b 146
(k 0x41cf907ca3c9f9f3059c9b696c74ff3d54509cb5cb65e9028895a32c4c1bd1e20b43444593f9724e95a488da0a4ed3a4a241d033e50544ccb27)
(k 0xf99da5aab99451414610c6bd44d454342d6939fdd2db3fd09))
(k 0x144651be9a1843a57a76a2286944f99d9fea90e3799da819ea849fe4ea44585da1fcc949d7b4ac9d719d26da7681)))
(b 117
(k 0x13b8dbb4d713b6da4c718f50b4514c52d2051d76a1289a8aa7)
(k 0xa1a054b1442ed22529742233127636a5a1454a565dc4c7997a719ea7c9da22276c6c22cf24f97a4e90e1e8ca612226da3671a05533b)))
(b 95
(b 185
(k 0x4e60adb2f49d105538fe4ea1a90c44d7109ab9e68893a4da3e5e89ca06f96b848abcbf5754f2760ae3)
(k 0x3cd0549d7b56c20a9983a3e6ba1288cac2e5ea84a0e6ba22bf3bc274172997c94edb2bc27e9982bb5258395b324f30c97983fc9ce982a34d7274db2f6233b))
(k 0x414993bd3b2f4cf24a71a22bf03ca94e248a8a28a769d)))))))⟩,
⟨(b 167
(b 116
(b 188
(b 99
(b 181
(k 0x8b041459d4851e447eba9eaaa95ae69688fd2d454ed4fc784db7c83a4924358ce2b9be1f86f97757585555a54b5bc67419574106ba4a767ea467d03f3a9324f99697)
(k 0x1528786fccd4b8692ee515da58b787a672b096cbe3a99a7e92b02fd083a2a9723))
(k 0x2671d179728d6ae89ea8663b3c6d0d44c11aad2a485a58caab9633945752cf34ac618dc7c9710a2566598d2e0534b95663264fe48814cc6972848d27d165684bb543f37cd6b7))
(b 168
(k 0x2742d53ab6a929dd058130c41a1a899418fa1e9b98658d142d64607eb789cd40cab5515164d8cf2d)
(b 164
(k 0x47c9d43d4930d451619583f30d2f89a46a4aae5463f3527e89a3f250fd4e84fd2d0f4cd3f5b83295cb11dc9727c4ae92a2af2b098d871d)
(k 0x8313f1d2c52526d1b4d407e838da5a25a4edac572dd3b3f52313a91cfe1a618972743f36d1f2de3b41))))
(b 186
(b 188
(b 99
(k 0x770f8fcd1524fd354299fc670578da469da667aa6c0d6498da1a68a66959fa9f32c21e5d9535772a468f942959fa97)
(k 0x9346d2b285330ae37a6c4f27ccb50c4fe9e5f8e695cec46f1ea79cb1f09f7292e7e887e0656b7))
(b 164
(k 0x1234cc3d9065892eb73e4132539f9ea919f299b0c576471f)
(b 192
(k 0x11554c0f29fb8ccd432ba65a9e9dc8c4b9265a8de4f89d65c6d13)
(b 160
(k 0x2ecd4c314d410de2987f1cc9d1bd6aa289e61d244eb5acb26c4d51f01d134988da753b30d369696ed506ba4a8a41827646d5b89369f)
(k 0x4ea6c771fc932ac6b13ccb0ab8e96235a7c9d936a4af2ac96a13b3d8d655a5c9b6a96341)))))
(b 165
(b 188
(b 113
(k 0x10f0978ed2d2d575331acab4fc22d4b4fd065694b14fa8aab1532c992ed2f4304593e56d0e2a8684e8fccb2b4572c48b27e3b61)
(b 99
(k 0xbb2b499a1e96a2a9f8f7610526a34b8ea1aaeab299cbc26d8f3389f2b69255a5a6052d3ea8203fb0e052f1b)
(k 0x52d0f50d3f1364f95a65c6d3303055a812852f6d9a6c490fb0a2aa1cec8d8d511b3a902adb093ec4856e049f6d87314c671ed2f2d)))
(b 164
(k 0x226b74ad6155d234254905bd0e969ea8e999434ceaf1d)
(b 168
(k 0x8ad65414351b0f28a97eb0a1e8dd249f0cb4b96a4d93f2d)
(k 0x23b1514cb526d2d04bcb63a95a7e97a468d89da5ccb8ad053d4d41cd23073a49971b4b66aac93e898b722c7f2d4b1126c32b4831265a95a4fa762af5))))
(b 130
(b 188
(k 0x9b16155a7ca1152972b4476c28995a4ba372d2969194395a76186371f04cc8db68ea1a25d33ab895cc533b0855a7c7726c7f2b42666265a568ea5e369d)
(k 0x27d1d32c9746d1f30d4106756ab2f513baca3e61a5a2ac8b4d4836589dc6d594b53f03))
(b 123
(b 181
(k 0xb0b0d4132d3b041d153ea0c0c8aa0696a3a398b54f5414b5154c49f13f1d40d2436e5a8f956b09065893f47cab2c49f13e379623fd24cb4b50329)
(k 0x1531f2dca12ed151298fa829b97698a5a13eb72a62b431869ea624bd6194851687298fa829696132cdb8e896cc52f5061b2b))
(b 193
(b 74
(k 0x12bb0cd541149565eab8c549712eb0a7afb4346da1a7dcc456a5a6da763997e9592e3948b2b52b5b89f2b4a94bd3b29)
(b 96
(k 0x8eb5444e6a8ebecad042adc9da589dadd2d8aaba4c8eb29)
(k 0x236a5304a0a74455417a9f64ee5213eb730d75436f23f13669a1a8d903baa8220d154c5034754134d0db084f9dcb126cad09b309264eca5b681)))
(k 0x47cb517cd503f41a6cc327672a56918e614ba1add235ac9d11fa5cac5d8e640c6e5297)))))))
(b 164
(b 165
(b 113
(k 0x66c84b794a9fb55034a497a7e6aa52529831314b948a5ca5334e65e66aae52c748e932c0a6a9d895a5c8b2b5aa7a9a70f)
(k 0x4753b51d2355d3f0a5cbd3394a068492b5252f4ee1eaba7e9d052bd6b2127256a8f68193d4fca58993587899a6472a8e3ddbe3ac3))
(b 177
(k 0x66b0cc109760a5e66a12b74ac619360c15bd5e122aca52ec812de57251379d8ae142994ad47384d510acd619060615da5c9133466a5697a64a5284319324f91a42a2d6ebd)
(b 175
(k 0x4c416f6598a7a61d350950d2f4ec58a5e6995629a995bb252328a2531f22c4a53b3d4253772a86355454ecb5841add1f4ca6e37916303996acd434d335ad3a29b455ba772995a3abd)
(k 0x1295ea6e99c7d230b79ca96a8a56139b2a3e9da8b234ae6672a3a2aee548d1f2ae95a76b704ce0539728f5266565097699a7666b0e4b09))))
(b 149
(b 165
(b 188
(b 113
(k 0x799cb55211ed3f143b78c0a5cad22e7f150a3b052e4c93e52c741ed3a9595a45a5f0f)
(k 0x2b422ac12ed020a68b54cec99284a50bb4da722a53e4b9429797b2d14a1398ecce9e92a4611da4d2d394b53397abe585252ec476cb4d4be1e9d))
(b 174
(k 0x48c526425ea4699a3a5695947672a0a744fa829594b27d33097b593f3997a1eb71594da832d1165485dc85365b9624992e2755a6a9030fd0f474d54f89724cbb194bd0caafa7e733b)
(b 132
(k 0x3dc9682b74ad234b42dd2e4fc750f14d3d9265a95a509124d92d2d4a12b44c98252adee721)
(k 0x15ab74950f25e32a731d2f421f3b486064ee2a56a4a2c4ad26d3b8ecdc4756e5695227515819362dc8eab642cd))))
(b 171
(k 0x132aba3f214ed2d16e9a9aa13ec347c2ee76b74b67265c950328a9aa4a8696e6aaf48f96a6193a0b73dc946317c3f13cbb32c733452e13ad511f44c352d40c8b30d7b41)
(b 168
(b 116
(k 0x139051517294e96b0f30c4ec8ca28ca3396a282b5515810a7a2ccf29525394ec6c0cb4d3c8ce27ca92dd161178163c6f25d6d2d53b1f)
(b 175
k0
(b 123
(k 0x277213bc94a9a27ca9505292cd022732f61c6cb7236252b72942ea524faa4f20a6a9484b502995d525bd351633a6f1f)
(k 0x47d4a5aa2cb11fcc32742de529ca3658a5c40a1aa7a4294a5e4ba7611b9ddcd534d5238f99b33))))
(b 163
(k 0x12101a34d3faee4215f64cee625e84bb568247d410bf4f93a5d95b3b4b413f2f4ea9296af6730d097a0b2aae93a13b4fa74b192c54c3)
(k 0x57e728d9953748d0f1295e9aaa895a90820e82bd2c49325cad476731f)))))
(b 143
(b 171
(k 0xad14165a429288da5c9f9c9ccbd1423ea4659890cd5412f5038d89cac4ad27deac3)
(k 0x2471b4a49d84adbe5ad24cb27cad879e68abd52d1133c9a244d39495159d97a257393d51561be423e9da2e2640a8261ac25fa9e64830d5723252a4a5a61a76c91264d93e61b4445a5a61af63703))
(b 165
(b 188
(k 0x12d25ca527cb11d4bd14b8da5687a764fa2a9d045a56630fd154b93a3d88b4f962b7)
(k 0x5e93e9bd2446d3e4bc8416e891cd2e4fa925eb549d9860ba44b551b2752e16f6b22c9d5e857cc645a253b2753f39))
(k 0x1df0f4ed1f48c25c8b1e4d14ee7295a4291a4b094cd15)))))),
(b 184
(b 113
(k 0x833ac9f0a74193e499c4d504f27dde8e9466a98c4e4f63b916b50931f93e358b9279a28d)
(b 149
(k 0xd53fcfd274eb4650313cfb053c75f6ac9d689a7294c449f11d4e4e20a3a9a0ce3355365aa0646c14ad093389424f8d63294e14e794d9c6c309b43a2a9489b9c84e6c68ab554575a0ad7)
(b 179
(k 0x1193549d07d4684d508ca6394ec320ca3a723d5aa94c44356727aa068ca527d94e56947454fb3d503419c61ab1521cf54a46510e7aa551146b5c5096a3ee068e95f254a13351b05)
(k 0xfb3744d185574b51119505082bed294aa0e96986454fb3d5af2f0fb889866ea52ab9c683a5a12af53ed056bc8c9d11a618eb88a5a8286b4e9463d4a321d153ad251adaecd))))
(b 74
(b 142
(b 176
(k 0x10d17aeb40c8d1c4a74a448e2ea98a8cdd6d7da1a4fe729293f5e820e2ea724d0f2f652f7)
(k 0xc39cc5d2f48c96bdcdd41c26dca0de53a744fb0cbd7bca47fa6a4eb0246a7217b3d565355344dce4ff235bafb))
(b 157
(k 0x94c5446a727f89cc5dd6b712b6db74047e04c7398ab5c4a61a53ccd4346f38cbd7290d504ed565194a62f2d)
(k 0x12d2ae2deeb255294e62e979ba6b82728f8bbacdd35d9a09cbad1ecd44440d3966c151530cd738dcb132dcf7)))
(b 195
(b 179
(b 113
(k 0x1393d5032f51d1266310ab5093274ba279728d)
(b 71
(k 0x31a3c83274a704ece506a3a5a9b0c28d05a90ed71d9722d54e638eaa12d699965a28b2bd5119693e515ab82863cb4c320cd74453f4be72f7)
(b 101
(k 0x9ac3444a702ece5d694a067d8a293cb521dea3ab5c5bdea7d8bfd1606639ee226d72e67305)
(b 83
(k 0x29c6326d394750346cb51ae759365ad1cdb07b6f94553a8e77a0af715e279156b98649a368d)
(k 0x266f537d1114e4797b2d18e5e9073928b050969beb2a394e2529f9be22590eb7ba227188f24c83469b65e93acd)))))
(b 161
(b 169
(k 0x5153f193ed034e413f5948d2fa2c9511)
(b 199
(k 0x6a832dc751eca724a7da5aac8dd564b74b6522f6224d14e8ea229ca526f9f43ee3a6394e96ab21beaf34652053bf5bf5923e2265)
(k 0x13908d6ea223a93943d334ebec3293a1bea718e94ad6aca22651c47d57c34375114a5be77aae6bd4c4ceb2969d64f93a28f25a2a5e77a3b2b)))
(k 0x272dd445572740eac37da1a087759eb7b6b826e8e92becfd38e0aa10a335cbd3891a31a22b708748cbd7588d28cd12f5f6cd)))
(b 206
(b 154
(b 176
(k 0x8ba9ced2b48f2f4f54e41f62e6f93282a7313)
(b 179
(k 0x20aa73b54140c7537c26e5a92a6a5b89f46d3f4cd06f50835e9864f8bd27c724585b1ec5322c9f4686f51c7b46d3739)
(k 0x41c756e6b986fb1ea81c8c40e6a4fced4e63aa0814cf64dbb65a6ba1a92b944fe3a7aa7286a4a24af54f91ef7)))
(b 112
(k 0x16e57c5c71254f54450d22eb9284435057b92a83a22508a2c149d1651137ca18b96ea72727f83f5da994e4b72765a29e2214f194e5354450d82b949c93916c7723c4b28dea82a8ad7)
(b 98
(k 0x6abb51106572a26d127c45e3272a4694a72869f6ff35c4462e7d87b1113dab31748cf76ba0a4ebd488a6a07f111bd354e9ba13f4a5ef113fd2d2754edf)
(b 91
(k 0x7aabd350f57b99afb4bd0d2dc4353e6890e88a5ae527243ae4d7)
(b 77
(k 0xfba2a96753952d25a872e4d70fb68a5a88a070526a8693a5c87b21c9f7d9af390a7a7dee51a0697bd41ed3353a6a5e946df)
(k 0x25ab929d391bcd708bd154e6bbd4107298b95a4fa0a43ae2df16e8992a82a5a8e9176f97a4e49f4b41d53e274af7aa5a6bd14252835395a438ee45b7dee39))))))
(b 217
(b 41
(b 179
(b 71
(k 0x8ae04df4450523276a2275cb41d6d54367e3550da783c9848bb7aff39)
(k 0x1112740ee3d26cc22e9064293ae51e48d1d64e4eb6ba225ca849ca5a30aae88a0a950da6a8f6284c2b70b2419424589e4a92d414f228af72d52d2854136c9b4a4daa7))
(b 149
(k 0x5dc2ba0b2f274af29cd72f41c53a354da458c6468c24149d4e4a74a4d722cbb4713f94a5e2ea82519164e89d35529434a7b5820dc65b57882cbd39494a34a48b25a92a1e94a769e65)
(k 0x10520e949f6b71c44168e6b94e94a0e4ec8c829726b8c23294e38a1b2f0af32a8e51ea69ca5e4b4a0a529295e654e52f9f853d838e995474be0af7)))
(b 52
(b 113
(k 0x25249a2e6b9f745354a7)
(b 149
(b 71
(k 0x46c34e329c228ae6b94e4108421d1a3b8f661272619ae21a8f21e5a591c48694e6a9f66ba72390b93193699)
(k 0x18c832341b5065e8ee6b8a74d87b469049d103619ae94a8e888a74e96421b394b6be2768e978af494bd829ae71))
(k 0x4ea227d863c34e34a4e26b86fa0c71414c70fb6fa8a8aa0aa735ccaf7)))
(b 149
(b 169
(k 0x72a1104912648d0875097a2091a4a98453e5a92a72979c43563a81a327fa4a869f665)
(k 0x45d254744a62ab729c1c53a3796e10e9d32d944c832a74619c96f5712543a52d710e47843a3d423d91a718319dc875e88f35c9b18cde1eca326ca71daa0a7263a1ccb2d))
(b 179
(k 0x53b7d0531d154e44b50e828c663a72a109cb5daa94a2a6f9c653a0a950c6b7)
(k 0x53becd73ac37df6ab91e969c682a549d132829f6b7096c65294e52f869d64c92d4bc410d48ea528aa729696e639967e38ca731e0af7)))))
(b 52
(k 0xd719afb38d072bca7434bf92666a725b93a538f537d3981c5c7faaa87894a4e069ca1a538a35a86fc15393fc9d29cef4d9aee5088b7c8f8693a252df7d9de0dedf22e82d152f06f4dcb54e4bdaef7)
(b 191
(k 0x25a874450d3ec96a1e82a4cf507aad62e82a8a8ea1ea71454e4f77a926d7)
(b 179
(k 0x25b6f52d4527ea2bd49f8c33920689a728ec146194e4989ca1c96a72f56b8874ea141d7393d6ae8da7e48e0aa5a7c5a91a75846907457a92635cc6b7)
(b 149
(k 0x3da6c772dcbd4e43514b4fda2a797a4d1457ba52539ae4289e5b9f4273438ea52273294d4b7a7a4a9684756b0521d2d2644953582a5288a5a9b9f9943feae6f9ae26a8edf4ff82a525ba5b47)
(k 0x2d4630eb9f93a32aee82b343ae227d94e5793e71a534741c6b9d629f05184af4d93a1af051849d214e25a93f23091abd47758eba98a7c8d5351e0a14f2944421d4e2793e9cc767ef7))))))))))⟩⟩,
⟨⟨(b 122
(b 112
(b 71
(b 195
(k 0x7a9c4e5414b713986a92989da888c629c911853b829ea8922e86a32829ea93882a1a314669eaf)
(b 52
(k 0x8ba373912d3fd5d53c649c9fe1734f8ca4af544447e3296aa29d88ca34791fd592467288c34f3)
(k 0x12b45d0949c3d6322be1a928aeaea923f9728d92d4ad1b395278bd3c0df393d4b98688ca1d4e3f8b74b5ca2e695a768982a4f2f222f3)))
(b 159
(k 0x58e0b31113110fcb7)
(b 103
(k 0x2bd0b4f3791646a3c79048a62a7a24af3791715cf305)
(b 87
(k 0xe6f5375314444f92247cdd4491a88c5cb70989bd1e7696ee5)
(k 0x1c572139869ea791b55e72837d151b3d4e30f5125b89ca330d10d4ad12388f54355e728d51746c7c9ca2e4355e9da4e4c8992dc4d14537a24b929e0b0f)))))
(b 100
(b 160
(k 0x11e588ca8930c3ca9d27052b0c75a7a4e2c71f49c6f32abcb7)
(b 196
(k 0x2a40deb186a762aa1e892147522cb72641d56e528de42932fb1120df1f53cff549226188b5b853cba6f5290ae508532853e0b0d524fb378619bd32af)
(k 0x53c15191fd253cc414b70d15c3a96e0caa720c8b82a7642a4e4cbec576765296e8290d414de12f7dcf532187311d49921442c654eff)))
(b 160
(b 109
(k 0x11708f82c7ced524fb4652b1698fa6642c9c1ed4a8f9fe0f6ff2946347847c5c29e1a92c14fb37893c151f1624390a93c5c3e54a7fcaccb4f)
(k 0x11f3fe9e93a0ab92a4828e2044b0cdf0d3ed05a7a94b7))
(b 166
(b 97
(k 0xaf94a631f4dca529c1fb3997a3eaca330d4448ca1e9ea2297c1453d866ea32958f28896efb)
(b 109
(k 0x57478a29cca4fb4ed114c44b4650511f1fd0f94a3263045c8b4f86ac21179ca3c7f71a1c08f8fca51152cea4ed0e26f318290f47d0545e726f)
(k 0x5395c61a1c831c68f18679a2e82a8aaca22539f66f)))
(k 0x6f0c337a32a5444a329c53e1ab4a921c70f194a729632af)))))
(b 112
(b 187
(b 71
(b 173
(k 0x24c8d20a9d2e4eb45c912147aabc4b62e4e898cbcaf829d695a9d11)
(b 195
(k 0x394dd47cc521475a443961281a0a78a22af)
(k 0x4ed3ceb3cd1124cdd32d0501ce5a82d3cf3539c6af0f3534fa7298a57ab238847abdc613b172bc713ac4ec15ea889414c51d41d1114d19ababaaa66da5688c654e3f)))
(b 87
(k 0x79076a32dd1f54e3fc5c8f24d532e44667253a929883cdbe22e5)
(k 0x4ac990659ce56759c422381a6b9457a562647d659265c9d688882d158f4ddca3508ca660a8b9c645aa61baa738c994e88c9d69d38857c14eb444a745cfd3ec3d2f1490fd638ea622937988a0ef3)))
(b 197
(b 159
(k 0x11120a8d952979e50f111cfa1e9d082cc54e7f846d844e51232a74b786d8c5195253a228da1a3e84793eacc35073fca714f113c853a23790b19c996acc353a3f)
(b 175
(k 0xa6c649d41d5309d76a92eb20ea4a62a78c7a34af274c58cc35110894dc6a97a8e26e8c984fa5393b05)
(b 183
(k 0x65a1a8cccc536074542d3720675857617495458186911435cb1b03f81a566582271e8d8fc9f58e1b3927229b392a29cab31986a169b9d6ff)
(k 0x53b2ed29cc7413b8f9c99685a930d139389e2539ca8548c4ace25396e0a99cc351b7292b2360a2168cb2c53e72ae8f265a56a2a5b0d3ad1b13798a73054489ca32a7c351b42ceb42cbd47))))
(b 192
(b 195
(k 0x29d0524c993ace5082995124295e4cd3c29f0d3ad120caa76592672a2c44a2e579ca8f93247d0f65832d3d0f2660b190e50d69e248e252d174288a4c9392bc712663e1052ed1c851c47d2661e9d)
(b 173
(k 0x5160af921428a6f8290b2f2749905d82aba4c9fe8dc7c2162f0f)
(b 206
(b 175
(k 0x21aaf2e48ba0aa71c41cc8a45b2c3e922ad839c35ba13238d7e369d)
(k 0x14f194349d57c850f94151ba795d4e4dd46d0b17264cb51ca5a7265a3611ba79960a4ccbc32c719595e72839a6505394cb539d614f053accb8d9171f))
(b 217
(k 0x41553052c760a8ca228f9fe45e1ea709d8b9e68fb8c8babea784ec8d057984ed7e1e232dd4165f0d)
(k 0x86d3d052ba5284ea942761aaf2dcdda7c5c9951c2260a8b9727fa324c9972f14f82a7a88891a0a733fd1145d3af30eb459725799682932214592dc711f49951d3b0f)))))
(b 196
(b 159
(k 0x53cff0d10dbba9e71a225bde48b044d649d1c52f2de1b63)
(k 0xa7c3d1f54c9b8b1bf5e25ba3717099a2a370522e84a3e173b79228553e6e8db948f88fc65092dec61c69e8da1e20a42cbd172750f48a0f0d))
(b 169
(k 0x12d53c644654ea512d53a8b1f265111451ac3ca4bcd2f)
(b 124
(k 0x96d3ccaf90225daaf96a6692aa31f46ca2bcc29c99398994dd4f4e9ba53c9929e330f)
(k 0xa78cb965a8696f6f4aceb11923c7e889ba2292f435493ac53a32a4c5d0b4b14586a3696a1e15b87c44b775a64f3)))))))
(b 102
(b 187
(b 109
(b 71
(k 0x133334f50a4bd4ba429b64f8974538c959c6c50675390a66b44a4a2214f4f8c8e329dda7d93e93)
(k 0x10f0d1829b639a9c5523c9d3d4e3314e52144690a4e91e419e6cd05d1ce3e4793a878aa429c43463e2a93a49945799ba14e659f6311c61e7d))
(k 0x14e9119a5391e8d38c6e93a992c43a91a4c84ec3c751c51b2a4696599abd032a2d527d9224293ac5))
(b 124
(k 0x468eabd2bc6510f388ba549e67d0ea0489657a9d3747187a5e990ca418e66d90e3891ea7)
(k 0xe27f29c5ca2a9ca9262a1cfb0fe46c997da2a13afb3cc7f314af9ca7c7995e1164ca36b7415f62329ca0d721328290efb4654ed109d5c829cfeaf2e62e23eaf43e0adb)))
(b 175
(b 154
(k 0x1bd4eb926c7322c9f13a5c8a727cfb3b56e88a0c8d93a88986bd)
(k 0x13b3951429d3ea4a625c84fabcbd2e673050c6a0c616897afb0dd4189a3893a0f6714149d1ba8293a835c93e4588b1c4615247b3f5055b952116b723c7554d0513748a62a4a757acb))
(b 103
(k 0x106eb3eca706f389364183ad866f20d12b9)
(b 191
(k 0x20dd65e82ea0c75658f6b730c4190aa71bca903ecaa8336da21c52b2248f30d053790ab9)
(k 0x93b2c9f2dcd109f5794e7d97309127659a27593e53a9249e0a5bd3c30dd69396e851967590d32ceb579295c8379732b30cb741539524f62aecb3ae62838eb1bc9b2e5151ec49e9a828de88b454f1f))))))),
(b 191
(b 113
(b 142
(k 0x234ff20d213f4dd314bd214cb0ea17a41c3cff4c98a4295227c9346bec2657aeb)
(k 0x2260a552147fa7e30a0a7590a2646d4142361a82954bb215133b3d418dfe5d846a653e5496ac708b75822dd682af47b4c882bfd3e8a9c62f56a629ead5))
(b 89
(b 112
(b 87
(k 0xc51bc3c98a379967338c71a3c7c932789da8d9eadd)
(b 63
(k 0x8f37437662ac97a47a64d52224ae0a848df6e9c7630df6e91e46d3c6e98e76a0a52d05265e22970d525214fe233b)
(k 0xdd4ec5d4643144d1e70e314dd414792e92146d053acf514e4c9c51a1db3111195a42aea0b3b8797635)))
(k 0x8d02acad866ea5ab909b3aaeca32c411aa761a76849ba9f0a9619323aca95d98ad50938893e8291e61827caadd41449234c35894f124791746f2f47136d52df))
(b 77
(b 79
(k 0x3fd86a949c28ca92b986df37430d32549bac7)
(b 87
(k 0x19ec52eceb19e888c2479bab5)
(k 0x2d4df08d5a9533b32d2708d26d6a5e92b0794791ab51cd32618cb59d2b33d0f548d4bb02ee569333c8f54865984eb59cb90b97f96a6d9ba5ecac3756a5ea527fb3d3255)))
(k 0x1f658aeca32e4a7))))
(b 175
(b 113
(b 97
(k 0x38cff495113b40fb6fe3dba8da0c4ac634158f1aaf55f11d9ba5620f2b2f4892746a3a8ebaf9de8d)
(k 0x11b314dd29c8b3548d18a6f9ba65a144156a1ba8b6f8c56ad8c3b63a46dbe3a98e9484eb15ab4f030d7e362d4cb6e902578af414c737d1a6a8275be8b3558b3b07532e36458af48529235c6ef))
(b 89
(b 142
(k 0x252b12f46154c7d96a7fa229951c445f71b)
(b 122
(k 0xed08dc0aba71a0aff484256ff4b53243a427d8ea5193e58a0add)
(k 0x3b636cb48413abd6595e90a221dab96ea650506e93acb769b696a2290a0a3b5050a6a9e3553ad691a6aa3b751b4466207ca6f8f188e23551c511c6c504c8a2a71aa22a3b741a8c64cc6e76b5)))
(b 203
(k 0x29c8add314751460c54e45a34811de909f667aa4779fe6da324791aaf16a46a366e8dd6f9fe6a8ea9d)
(b 215
(k 0x873fced29cb52bcdb1aa4590a4895ec505399e5288a361fe9946d3a45a344854e7d98e948fb4ca56dd)
(b 59
(k 0x16b15d32eaee32751136c20d32a79624ec6c57952a7b142658e4ea8a6f9f6dd)
(b 47
(k 0xa92645c94e75132639532b4ec374bd4c94e4898a54b3c2898a9591aaf0994e95e5e85ae8b27293375853d4ac3b4ffb9ced57468af2a58a29c9d49cdf0319da4ea2a65bb8f)
(k 0x11d49d3b314af0314c93a71a568d)))))))
(b 183
(b 47
(b 113
(b 91
(k 0x2653a65ced1d414af21457b1cf509f86a0a75b7c2bceaef)
(k 0x1eca262a746d0e22898a45374112dd425325485aaf4c54e95e5d0af42a0a958bd2d4714c8c52f53a66d5c3ae1240ceb8da42958a3629ba75))
(b 89
(b 91
(k 0x4141c72178a227fa0a0b4eb3b4cb41476a1d4eb53d458e224c99a8d9065eb7c4ad5e889be8293e439dac7)
(k 0xbd4c95e6287931473424bd5aac62f49096b090ff5a9966895e7910ac516e1c53d6a849325798a22cc527ca71e4b92a53a0f58ca0aa7ad5ba5d17a3ca12718a76e98a75))
(b 77
(b 109
(k 0x46e04235b688ca55531d0714e47a1a37ab2769aaff)
(k 0x18e5194e3aa52759965ea34399863a8fe499d6659460de3ca6c8d5c8b93ad7a99061228a22e8ea7599e24d8aa90cb5e8bd1e4ff4344353645a356a9d))
(k 0x53bbc7f9de76abcbd))))
(b 87
(b 59
(k 0x15757c0c36ddf1d46c84bac145ba196a5a24f24c96e6d8b6b5)
(b 215
(k 0xe29d3ac207213ad06719b666c241c54e67b742253a5193626ce2c50b57f936758a7274af389da790cf7795e16aeb434298f2a722c1dd6a9d38865a74af0756e8d)
(b 227
(k 0xb5234eb1d6236ed3fd093156a8912d8e9fe355d62ecaf234cf184ff0a2895a9c44351a659d69f86eb7ccb264bb315121c50916a8d3153a1d)
(k 0xb50ff5c93a769965ba34eb13ac5044bae8a9aaa62e4eb9f9969399b09))))
(b 79
(b 203
(k 0x20cbd3148d0eb5ebbc2bdde6ab34849fe6a9da62a2423c9d469b6628a926c51424779be8d274ae3bd1b484ff31c8941a4671)
(b 59
(k 0x2dcaf2a4c7474d5046cde3d388f2990a98da12ef)
(b 215
(k 0x4cbbd2b3741d7091e54f2493289274a90c5249de46932b714546cef4185399ca32f49d22d1a29cb76e9da2a48b28d8a71)
(k 0x8498c8d12ceb13a75af52b018a353224952891da759de7a85551b753ad290eba9c268a15f0941d1136e4214e6728c9d7f8eb54e3671))))
(b 77
(b 109
(k 0x949dedb1443d6567fa3426e8e46946c50fe769aa47a0e0ff214ae53091ea7f89b949daa293279)
(k 0x1cd8d034ac7a9fe2d48d265293564211a7fad656a707931552538a74683c9844d4cbac3b56a7797a5198a59c611e55754d2b31552cb057628f20f2b52f5320a6a726d294651acf))
(k 0x7909b7791e6a9464cabcb12f45389abbc995797a58a0a8d049aa4a3408e33153a0515a83d326e8a3a752b414c73bd1ab7)))))
(b 199
(b 87
(k 0x13257c24dd09d30d1d15facc454f84a76098b2df27aad5036ea240c4997796ab7)
(k 0x5ab75138f274b71349591d6eafeb5aae8d882668de2880e3c83cb349a992a54749c849ba0dd4cc249a77a8e604d5474c753ceb2656e75))
(b 207
(b 79
(k 0xe324e6193a82a3438c6cff0353898edd3144d2dc2e51a4c93a13f213eceb449216e857996ef2428ebacc7434fb3756f09)
(k 0x2349d374c50b56e8f28911aaf99a61a4a33dba8d9b662c9cb706ec74b52ed121865bc0ceb2355e3ad571c4b53745aadd3b09))
(b 79
(k 0x234c34b4dd0a731cdf6191e15f21889ba1de95a1a759aa7d97ac30df909ab111bedd388c54752131c90a5a94bbd6f090af71a366d94e6e8235e3110836197b09524ed36cc514653b74e327)
(k 0x3ccec9d21a53b748193a6e84593a8d31409bc5b3d5332d6a51b74e3273acb712d7aa521aa7140d450b777c748d90927515f665846b0cb74452d49dd709)))))))⟩,
⟨(b 103
(b 125
(b 117
(b 91
(k 0xfd0545c8f33ca321c9289e8c91e8b9aad725a319be43a0ae50711371e0fb1ca3a8acdebe22ae521d05a384d8e4610c62e9d)
(b 161
(k 0x119435ba8b91e9312d43a2e6f9b6a706f829fe6d90638b943d68ad70ed4190e4788b9acde4d89fc55173fd7a9d)
(k 0x41a8c2f5ca6324ca129c29e124990555d3a409ae29c933ecbd6e9c445dc65e90e1af13475ba76830a1d429b)))
(b 177
(k 0x7db5d054fc2b5c67d98a1ab1d0ad719f6a337d5e5e8d530cad2f62e6d1da58b3c569e261a3a62a8e7197add)
(b 157
(k 0x72b0c6111f8a9866fabc7fb3cbd)
(b 142
(k 0xbd7dc148f18453d1a7f89b9746f45cfb7b9b623a7bc7cfb1178c9ee839f72b5ea74cf1f65e8e26194edd)
(k 0x7b2c4bd084c555e6d9baa3344cf24697a9e174618ea5609b43b0ca328e38abc8baf53a2359ed5)))))
(b 117
(b 149
(b 99
(k 0x27c3d2f4e31aa71a344acaa4db141ece24d94f0924a91a6299a568b838c34a72669ef7)
(b 134
(k 0x476126f23d19494c543487020e8292c251790a1a8cb54bd)
(b 120
(k 0xc516d391bd1713943bdc26d3e478d6e3132bd)
(k 0x515314bd39494d52f4e314e4750371a32869aa5e95c7b9c67ea8a5e85ec546316d0d234a121e926a8514c69f10f98a2eff2f4d5ab8e305b4fbdc8d4bca12f60a8f))))
(b 161
(b 169
(k 0x1434bce33d50d4e54512f98a473751c23d5e5ead22575948ca73e8f33f14e127455a4a738c3b90635a749a4942bf259ba569794e78d149bcc51d092bd4a7a2d3ce29f15e43846abca7285ea6fa2ec7)
(b 134
(k 0x4ad375150d4fcfb4649322a8ba32f5)
(b 99
(k 0xbd0ff37e6e7abeca703595e4d9ba122be7e43a1e3ec345e9be8ea62a7a8e538811acfb2b0409be7ad3c9b17)
(k 0x379c4a713f5c838c54f521d5e1366f53d241f4f557853aae5b1f62e0b64994e43a7d3f3461a8f1ea49a1a3d54ec30ff5388cbd4a74dcff7d97287a7e8a823c45ac9348327c5153e959c61add))))
(b 101
(k 0xa3a4ca71d48f33c929c68397b050e331a0a4750e2738f91826e872ec765e7ab5c7a94e9692629d860bd89b8daf17)
(k 0xf48fa498620eb54ea5a26ee34260a14eed1aabd274a92fe14e8f35d6a5493ae336c3568689a560084a8d8b9ba7d))))
(b 121
(k 0x1ae619432f1ae77a5667c8c4351d8498e32986f72744b67243486aba8a90e61c7ccf7793a187214749d4b41871d9ca32112c34746547e427da1c448ca5ec55aae5)
(b 77
k0
(b 129
(k 0x86ad5baf135e5e8931c329da20aed1e49d2046f912db5a9731725e21a8941d4735d131af233d47aa3e479ae82c5d6aa116a4e91f23a8fa2e9cad50d6da5e63942479ae929aae5)
(k 0x7a9c7133bca790a5381956a53c35de51bdc7d))))))
(b 117
(b 175
(b 83
(k 0x5ace5315311b66297a83c8cdd0b5c766e92a2e919aa6f8af2f51748e62f713962a465ea2e515ba768af3c5ef3b)
(b 149
(k 0x23cc4db424c50a77ba1262d1c9c91a4f9fe6d97a7109957d1a8b884a6e8b3dc5797ad521e8e1b71731477117869aa9bbdcff9894e35)
(k 0x10d83a4698a8e5390d465393562e9b89bbed3151ca7354e2f7)))
(b 87
(b 179
(k 0x5fc6d9ba2aad6afafe289f54f1642cb16a28fa9f8591445ccba5790e7aa7229a7bdc468f6272a79da2f996b522cd12e80e56b6f29cdb438eaa1)
(k 0x873c48ea064da132353c7124e9ba9e4dafe9d8b54e503426bee507d5790ea7891c0d254546b4cc873c4579e243a7e84857a7c6b3c4879bc36bef7))
(b 79
(b 161
(k 0x9351d4545d3128b2309f92a1a8ecdc4f8d73312751533af84fc651524a8cb34a1a397b2862f4f3fc4397a8b88351ca745cb22bca329cbd45cfb3f)
(k 0x28f050d6126d9fe2c8fae54fcdd45c45d7a28a8e17a78a2f5f469ca95a46cd08d38c9329e8e8b88ba34cf485234cc818ba7e90e931474c5218bb46bea1))
(k 0x3d9448ea0e9da2ea2c8d3117a4c9463750e688f6cd1231aa8e8b86f20499668f64dd075acfa204991ad4f45c37d360b2189326f47abc9af7))))
(b 125
(b 142
(k 0x1e5ee6e9b64087bc7d1ab108d4fe128f853d0665154710ff38a9e41c7deeaf105329258babe7d89d9552b26cfb264a3bde7e728e24c4e541e3ebd)
(b 132
(k 0x38abc0caaf3f856a64af7b94e4dcfc2bcea7a90e498f70e33f91a4e5ee76abca72f4c532a2f4f1265897a7fa2e43829f153feb2f741d23475175794f1f)
(b 102
(k 0xf731421d5e6297a6d9a249871abcf73167e1da4b109258fe43abca736cb12f4c58e99438e5684a069c8a6ab29f8d424d5e62995ee0cb32abcc536d15514d18e9ff1f)
(k 0x3c441a1c0cacb47906af36ca72c40966565a0e8a902a29b6bd))))
(b 121
(b 112
(b 149
(k 0x652f45b22d4726c7b086ce5415248ec64773283bb55392f6623d9fe872429884e61b4f47c8fc64caa397b27)
(k 0x86bc5473d4cb196508cb214fa7aa4f2321a328652155e4087d19656f70cb98a1a459aa7a871c844c5c645b2cd546451d35a7bd4cb0b))
(k 0x719ca8e8d5471ca578a6309d27a9ee6522421f2b57857cfd1f53dee28ea92f4351650f2261623eaf2a4a30ca872f44ecd63da8249c55cad5))
(b 129
(b 112
(b 149
(k 0xa7938ca2731d8f97a81a1edb262ff)
(k 0x71285471316e8aa428f27f8769354226276cfc8d284bd3fd25262769ea9097a7fd3ccb0b098a9dba7697ab1a4e4095e3e85d0a76fa4a9c9fe7490e76996853d54317))
(k 0x474ca9985a2e3ea4e509cabd))
(k 0x9da1547078a9eb53290af71f50f)))))),
(b 121
(b 120
(b 159
(k 0x235130af74a2a9285295b357a8af294a12f653092725097652926a4823506af3455b0d)
(k 0x56c24a97b9d30d40c42c20d22958e21227f1c4859aa1b097a89c9ca852a51f7babcbd15e4995219303092bd5033fc25625d94225cf75e84964249c255aeb))
(b 176
(k 0x2570b2bbed929b0fb86886aece544d2743cf7499d2a928c26c9728d097d992549d2bd08f9e61695a4e3e97a66811a938fbd5d2192571f6a321cbd25c1d35b3fa325e9ce12af)
(b 183
(b 109
(k 0x850f50d4dc65334951d24b90a4a97428cfe4e5194d96265b248489ca5cad868859fd393ddea66a3228f07425351ea7fc2dd28d2127f9ee7d)
(k 0xc92f412b03425d641de6b132c0e3253951a4294621af33dcff40ab43d4eb859d2839ee4a5e64a50d3cdcaa9))
(k 0x3d48b28c0e2934b4e5549394ed5e7999673294b12f4ad15281a1e5e864c3d2740c49e56f748d073d4e915a83a468ea2a9382eab61af3a4a2619267ac4ad0c9418e2728faa92be7681))))
(b 115
(b 176
(b 165
(k 0x2729b242499364594e2bc794e49d3f932a104954936121369245d264fe819614853b4dd2b4f5f626495a6e97c34e545d139ca5c4ca668b95e729febd)
(b 166
(k 0x4e4e54fd2129cfb1133ca329ea8f17)
(k 0x47c4e6c7171398bc0d0b085a851f4994e8d936234eb29d2b26d398bbd4bd055d1b0b4d95e5092e548f2a18c9234934348b20ca74dca125e2e4cc9b29c932a626fb)))
(b 166
(b 99
(k 0x9cbccf93f429ea990a3692c2d472eea7a063c91b1709985936468e283a8f1f08ba0c719c83cc2c97549174d93945d4729ce546894a1a4fc2d1b2728cc5e073b)
(k 0x132c93cc7924ca70f253a32a93a441a1a7987154a8e25c795395b1f))
(b 116
(k 0x22f3944ca93cc1864ec74999cbf5293a4eb2728d80e2833ca8b1b4dc993e53a8ca16fb)
(k 0x6f7ca167ea752d03c9fd0649b0ccb0f2272fd6183f4e24d9753a206c329d1f42ce541cfb03ca0de6839328189c974997e9ca9d4b9931b))))
(b 109
(b 116
(b 99
(b 97
(k 0x3de6e8fce5ca75a6a6b10508d3154a127b9223f9d683)
(b 132
(k 0xf99cac4f73fc7112c8f08ea3c96888ae7321c4a6129ca2228e597f9026b)
(k 0x23e88bdcf30e30945c425e69d9f27ea0a8ba227d0712e9d6799fa859117fba44d9f29ba2a8fa1647dfe75817632653fc71445290e612cd)))
(b 153
(k 0x187111098ea8e988a3a052788c14f34a482bfcfd)
(b 171
(k 0x139154fd11e4b8920733fb552938888a5d32611116aa524d5117d9fe759e67912d444c3414fa3ed32529fe91)
(k 0x3fc2051742e6e82a44f903fe22d542d1a3e88cd0c7d1c4997caa43e9fe9b932fd11f7f9fa8e9f27da0a23cf93f51741494a2eff3edaaf3))))
(b 161
(b 120
(b 174
(k 0x2722ac249d266529f24e8ba3e9e41c51e4994e8d2129c94a4f93a972524fa625682ea74854ce7283)
(k 0x1111273e91a3cca44a60652a1242896a3c838895aa708d8aa0a94a4a5453988a66d5252929069c891a72eb20e22f5))
(k 0x8d7992e610a74691e9121a5392b4ed1f3ea52409e40e69f3882ea7c7d45505265069d))
(b 166
(b 123
(k 0x931fc23ea949a3c8744447d176684e62f1f415ea23c7f4649f13d2386a6c1f69f4ca2e908309fe5223c9f4c5094644f8699a830a7c2d477da128f8fe2530b23294a73174151e8d)
(k 0x46a13173a411e858b829d0b17469aaa3c7d050979c8ae41a064381da349b1c51e9d))
(b 171
(b 91
(b 120
(k 0x106ad2426acd52b42d271c48f40d1d1d69aa42869ab112b23fa1a888e220e6b3914390a72818391fca524c8f4adeb29)
(b 125
(k 0x828e274a8c829464789338a42c92645525c23e5a21b1193aee8ba9e8f932790479ac7b1fcba3990e3394b3892e95a743ad3942e22b5875a3c9da5a3e85)
(k 0x414fafb26a88926f50717aa22d52228f4a4147454352929cba1c92a4b5a2cb)))
(b 96
(k 0x47ce4cd3ec1fe424d8e281a741cb1d9ca8e9194e758e281b0c1fd4e6a99a7da7311)
(b 86
(k 0x23aeb47d034a4f53ed2159449df6569ea8ca8f050ba3eca36492694c444d8fe4c8e212118926259fccb0e52966a743d4e288a3a2ea421d3214744acfb293342e926f529cfe22e90bd606c3)
(k 0x12a65a752711e88a14991c47591e3f856bad3938a062728f27d294850329d0ac3))))
(b 176
(k 0x10712b8b93afd49c4f62efb3ac4edf685a4e429862c71749dd2272737ea84c9064bec50d9e95bd48547e2e3ae16838aba4ecf30c2b8ba41a1ac92660a45c938ba61ad6f5147b5a4f0542dd28d)
(k 0x99996f33d43d4fe9bbe50b08b9fd3b9cbf505))))))
(b 108
k0
(b 161
k0
(b 116
(b 125
(k 0x1398fa5692a6a94a3a8da129d44d1142ce905d4e9a2659f27fc144ad3a0ba9d30c6b84a92a0a5285bac23626122a528cc98287f28cc98888d265053e54f099ab9ca9c92a888e252c253afb)
(k 0x814a47d4193e9d2c49b2a43ae12275454a4811464e922888e31b7d8f3394a5a169da369d7fa3475846a1684a74fd04f902834e936318e31b4bdf608d4ecc47f26d1d46c8dbae0a99))
(b 166
k0
(b 105
k0
(b 124
k0
(b 110
(k 0xeb21e364c94a174a5214272eb9285d1392eb0c2ec151f44e2e8d2648784b34415124890e242a5a9e5d2144947c4e9e6c309ad95ea20d4f7dc151ac9)
(k 0x6b7aa36888f6a0a3489818e4235c5ca1849f2a525cc9)))))))))))⟩⟩⟩,
⟨⟨⟨(b 122
(b 124
(b 101
(k 0x10911d7ca128bc7cef0de78a6677a4a4a90e5194e8f2b47da16769ca06f929f6a98b88d45dee81)
(k 0x29ccf07d7d88c9024960a8fb949541c1748153a365dc2cf911b40a0a7ac5dda13b378ea77be44d12545cde4baae5d10f16d699d90f28d254ccba4ca35eea9))
(b 100
(b 113
(k 0x1218b9431b12545ca125df7093c413936c3de209daee428ebc51982a16848f37aa52e310f72a1a7983fca53153c717d8618bbfc05d4ca2efb46506325fe718e5414fb2647128e723edeaf7)
(b 169
(k 0x1928945c2431d4595a0798b91a893946554b8c44872b24651f5524c9463895a91bfc0e2ad52922989ea4c82e96c4ad25a2be5573fc8ca7232a6317131378ca29c6f3969e4ca76c954bdc95)
(k 0x2725d994b12b422e5b15d52a70f754b94cf0955087da848b9f27ab8cff0f5869f63d62e4cbdd528102da9d397b88d38ccf285ea15c6b47dfe8f)))
(b 166
(b 115
(k 0x8b843ce5ca959f68899442d0e8bc14b7)
(b 103
(k 0x106fb1057d9bc869e6252634e5ca4aa3c7b8469251f4448f449021adca50ab4871177ba72438aea568bbde3e7d8c9224712551782ae40d68f4192eb7)
(k 0x51b9404ae3e7147bdc9564942329cab92b43dd928492e72add11)))
(b 160
(k 0x95adc2271771942a529c8726c06554b8c9b4489b5096ebb0a2a24a149d1b3be5e3c6762565785a343246f5c9f69290e88837c14fb2dc8f494a7236172469c60a8b94247d3d113bd4af7)
(k 0xa12e4b738c224a15394a8b9325b936bb052c65ee32a368492e5d942888a12e48d89ca227f509c6bb90a1ced)))))
(b 157
(b 134
(k 0x216a0aeca30509e576083949ea53c2d39254a0a429ca1ae55794709037bd54a6595258bdc3e5099c811f2950c1d0b01d51f3919d4303515967890e145849bd0b4bd311f4f74e4a38aa5abd)
(b 92
(b 116
(k 0x27cb93cc514db8190e465a246d2d7fb9426adb3fe1672abc7d0f9509124aa127b922678fa6490b515470ca26c6ce91ee7d3e552cb)
(b 114
(k 0x1ca7fa3539224a94bc972651b09cc25ca7a9964a9e2a11291294e61aa1689467a90e0831bc1138aa63aa6592f7)
(k 0x2165d13b85a0683c9c4aa3f093e4769294353343cf54b53f6d9fe4a4ed3fd3972b24ad)))
(b 85
(k 0x42cbaa757b2c2773751ce557b6cf746cff1f25088d28e4692a64b6d1b85846a6e4cb6dca7886d23499026cde664ce8e94946a57bae41bd0b5c8c9254f76599e7991b4dd273245d28dcabd)
(b 183
(b 161
(k 0x1d5323cae4139574bd949c572a527c64aa4cb2b47d22473194a1)
(k 0x17a954bc25572192715491250921121849da5e9c42f6128933cff5d8235926525489284bd11a32a8eff28e9fa4286c255f0b14e11a65a9e128695a434994257258884a84c92a4a528d7ae5))
(k 0x2a4b1076c2d96af22499236bb2841c66a129379db0972a763fd0d5352f46c1c51a439420c984a9c769fe9b22ca926429d5e9732b9576788858cea12a4a52bd1d28d7a9195a7bcb4b9)))))
(b 102
(b 187
(b 101
(k 0x40d1d0745c7518c42d4746a72af2a4469f69c93a6891e849ae6dae422c74a059671a2a3aaf4b1)
(b 95
(k 0x216db42423a65b3e8a6d9c6bd2b4b1)
(k 0x5e93a6487ab2d6b495113b50957a5e1d2cb2e4c91da5c99684a5a98a424f9f674a4a88abcd12c4cb0b065becdb5e91d3241948d87992ed38d5e4e832bb532e5)))
(b 177
(b 116
(k 0x1e6a1445050892e99e46a7c514ba4a91a8db2c28f1b7f912a5)
(k 0x14746a2e849caaf2551b08bbd5fe216f5395b68d91721ca539499255c6394713ec8f2551a11b690719b4fe9ca047aa3cfb264cb35d42b9444b1))
(b 124
(k 0x27542f7424db11a4084ea24a1235162e92a1071b4dc5d48c7da1e1c5ee7694284d14f93eaf4a7046c2dda4caae8ba869ca4a50a12af)
(b 130
(k 0x8d54bdca11f69923ce925caf44410688c25f6859e61f70536c545f71145d397badc9d)
(b 136
(k 0x11717a8594e88a42f12c4992e5091375ba2e549629c9925ebdc1398fb8c995cbe4174f91f5524c9626495e21ef73a51b325094856f05)
(b 114
k0
(b 100
(k 0x9c9fc977ba1209d7bbed328aa42459d21e682994d74550b424f771adc8284e92238a370545cf93a5f68a81f5522f16e17b5c572c47b8fa9d0d75b99e4e9c672bd)
(k 0x76c45212727694a13a65264a14264296adc8d))))))))
(b 97
(b 182
(b 113
(k 0x2729713a74a1292a3650a0611b4ea0ca125dee9f3b52d45410f4fb25ee4b8929746506590a5ca52849584bac13f05435e264a4284b6c5c87da0ac92840fea77dc25060e2a72e4e56d93ad1)
(k 0x6536c95284195d691c24f93249b2c47894213f82bc509728f264aecf7032abe123e5b6649e27181c4eb37a2ac9504a536c37906328f66d92ed1205eeb9))
(k 0x15ebb55cf92542ec95958e22e4bb50cbc4799650c8c2be1212f46bfd0949ca53c5723e9621e3113fc3ad0e78c14d75da3ee5))
(b 109
(k 0x4e4f29bc5c8d48d074252925c45dfe49a0a94a0642d2940d3951deae322e85a4a468a11c54748db672b2d11272379fea28aeb6d2d1473890eff7189cc5cff42dd2bd)
(k 0x1ff172848d5499668a128d99eb903fdca4389b171967d0ff72a34f9255523ccff3448708d799d2cb509050637fb94d752af4a7)))))),
(b 125
(b 103
(b 157
(k 0x38d493150941d1d10958b5cbd3fceb0e3a3a3a1cb21849d67f97a3fc6f25cbd115949ea0fe979cc262ec3)
(b 132
(b 116
(k 0x493f8e22ba6a6f25c4bbfc8313aeb28c9b)
(k 0x84838d3dc6509ea7db0ca33fceb2c41bcfe75843a6c9738c633ad867fc5c1fc9326c6f21ca141517105444f649a12e39090542416b90c14fee33144e52bb5c462a14762a2f117a84ea22717f9d6af))
(k 0x21213a6525e2a31abcbd0655797a95a126288bc24b151c95ab4bd889ae12e84ce505088a6dfe3faf5153acf506b8487598d7a4bb0c8b0db9597a083718c67134517446725087ac5cbd75ab51f13)))
(b 99
(b 132
(b 109
(b 166
(k 0x58c3da562b89639946849268f9c4eb21d3b)
(k 0x6f838fe49c97888e20aa4b9ec6f24c21d05144f69b71a3b210bd19479284c5424b1c44fe1f36b24ce2223271c45d28e8b9bc3ea4d4f21def1514731622f50714a5ee86a3aeb))
(k 0x136793dcff28c06b439d7155e94649b14a7))
(k 0x11156b6c93314fb32c889c63d902143053ec7920d0936c1f6422e9029cc455e444af629627f2f41118fabdb6273074559644526f7050a2a7f3455e4e52522aed46c5d345093144e496bd485971d))
(b 102
(k 0x17d8399d7a56a5681344ff36c7195a88a4c9b196c5)
(b 132
(k 0x3fc1ad2e15a8bbfcc67a90e4982aa5c933f89cc45368e9d6af)
(k 0x3ca4cd129c4e64e749fe758fa7c8ab9ff173e4aa27297444eb21612af1965e89ca04d726ceb56883c9d1347c1428f47e724dc5c19d971d139a3c24eb57bbcc5)))))
(b 121
(b 95
(b 149
(k 0x2723789cb5c452756b0d10d485115a97a6b9de94a2c77835cfe90c75233c5413b5312731132d6a7fa2ae309b4e91a7c86337d7a84946042c35ae4ece44ec85313b42ac456ad5)
(b 185
(k 0x6aa3ef949cf522d090d55796a2bd5b93c44779627ca12428273272ac1d0943486bd56ad70de57883ce4cb4348b139839fe888f2d5222f522220553489ea458f257c9d6a9d)
(b 191
(k 0x839c5135ed5b11a7cbbce92844e56a4694263a2a2864e7ec443d5523a49156c7abf52b5a84e60eb53ad153d5ded7)
(k 0x7498e6a96a7ec441e8aa2e99e40c7d333e5091d28e8ce3d9aa123393d56ad71aa24f073f5115a9529d))))
(b 99
(b 149
(b 132
(k 0x1398694a7da2a872b46b22aa344424dee4d8caaf10f6fa728896abd)
(k 0xbd43c8b4451b14d1d045a24bd9ca96aea8a117111dd211370d939feb5084c9d7a1fea93ecbd8d8acaa4b53ec225064dab44d95b2986916df))
(b 161
(b 132
(k 0x4e6463593491514a1091454ba11b40a44839fe8ad3c838a32726af4af)
(k 0x8ab8d1d09a65a3ec0aa2a0a9243a2217cf10869dd0e5e936623c5074464eb52942f89495b5b4346551d065291b3f446d5a5d2d4870fb8da1e83a2abd26916df))
(k 0x1d651af495ac622c51204ba8d90ab51aa174f9214612456a2a9d6267070df83a226da8a8aa9e5d3c4fd17aada2a6a9be7d9fa94a8a78c9e8ea1)))
(b 91
(b 149
(k 0x12714551c3cf9434b524e778b9c753157d474a494bbe1e13f394a4d531e40ab52f86c7cff4246aa8298a5251b5c4dd1624f1b435315a94a16349d5f212f432c55ab11)
(b 161
(k 0x8b28d454ad1f4bd0951c57a22c7147a79394550951d0f61856c6d2b8f916df081569423590e0e31157b54b596a459c68d8196231b22ae351d460bd26e1daa63a5f27)
(k 0xb54451f31c458aa74a2b2737c83bbc18d46439e2578d561c4c58d1f38a366b9861157cb8dde03fa1d6a5e9ab1105593a626a9ded730d432f)))
(k 0x35d373e509061439dec331c1758651a26778ef30df263a132f084b5586a137c4e61a8aa8e7fa3e5198e88bdc8a87ca1249b0cd744438c55aa4252947dbe2530947d0d1f2d77798ee5))))
(b 95
(k 0xaba76ef08f659ea8fa0a889fe2227fa8eaf2851ac71e4196ef719ea74a4e7684762ecb479aeb922a13e8f19cdb3a4ff7788eba54606388bfdaabd)
(b 103
(k 0x28a8f8ba46475426fb1ce513948e22234db3b48f1fa8d9de7f9962e11f0d22f113fdca829ae53c6335d113d4df414839ae8bc4d42b5)
(b 101
(b 112
(k 0x88a4507107a3a2e8f9ae1b6226739493a36899ea24e8f35d1144e2e0f54e61b172c31141e76551394760a51d27889f27fa1a2730723d2713993c462ee9)
(k 0xbd0db5e9267f90e88a8c7b08f6590e4f9fec7354df))
(k 0x20676b50c777a263fd614e53d11e799dabc21a8dad4aa89164b91114f56a4597a51b9471))))))⟩,
⟨(b 160
(b 99
(b 165
(k 0x90a2c2462293a1a92a56a3a476314a86a4697a022ad0134e1e2aa931bc8737c9b88d444bdee69a4a55a425b890adcd387a029f)
(b 193
(k 0x16395adc84b355f51cd30655fa8e95a128fa2227d5f2951148bdc31e229199b01)
(k 0x8c851673094650d5d64688a424e57554545405194851161c30e651dd6e55abe91a030f95a4ef13dc4fac626ca324caba569f8496380a3e142f74ad0147df325)))
(b 89
(b 175
(k 0x2564f194872fd3b2442fe469d8ad2dcc72049195bc4dd13b5b888d6cb7959396ea8c6057347d112065648a665f8a2c8ce12ddbac915197845d44a35b9ba61ac6fd)
(b 163
(k 0x12544d212043251997a7690a2651b7419666aeaea147134acc99ca4b1f)
(b 193
(k 0x752cc97994a52ec59a26c311659adce1204426b6959771f)
(k 0x14754c4ae2292bdd434ec3c51a51b3216f3937511a8c4c9796e2dd0943513a8bf40fd22d1c6e916509935f3850a3c4b75cd3b30cf797846993394963f63))))
(b 79
(b 91
(k 0x1254cc4d956569466e942669ef2b)
(k 0x246dd47ca3146549625696663a471121e8f946a687eab4cd2c4b348cc788832ac49121c8b26cbb2a4889ee70a8ec65721e43d330ad809eefd88a4615b0128dba69))
(b 94
(b 189
(k 0x1110875d8652ed01359462956f332ac43dba409869c96e7b823d44f72ae22c9015eaa9eadb114a50da893efd0818096e66887d0cb744539329115548d3e51327d56f11f25b85dd8d3380a22489c325)
(b 69
(k 0x132d3214692acbb1195bb121fd0d43e723782ac8a475553312f78c4cbb28e235112f89a128799299a34156bf28c656ea46a397661be4325ba999fa359e21ad469f)
(b 209
(k 0xa32dc60666b5a467891128e2694d44202dd928ca619927ba669f055b25ba89946f9)
(k 0x1133f4c928c24aa51f6025191a24b1348d56dd09f80a5e8791a7badc5bb3280a1e4250f44d011fa86a7a78a6aaac46a230cdd44df24d))))
(b 189
(k 0x14ae1404b7129589565b8b74fa22c91118094a4fbf4226f9235862ad3f2510255852a7d6e4050f47d11328c6a3)
(b 69
(k 0x57889865d9569b0877c8666f83ebf48d05d45b24792bac44669a888f2848c6a32328096287a3e41a1245852add469f)
(k 0x1bb253dcc924513122529323e851add3efd044536fd1099ca8ea27c986424812dd3e22697a47511baf92dc425869fbd93426d923c90e92a262273949511518405cf25324a14cd3f53)))))))
(b 142
(b 193
(b 199
(b 113
(k 0x18cfd4ac444d6428f264a4d0121a7ea428fa029d)
(k 0x895d9229b1fc93202a9048e06caa347c17e994ddee66a265989eacafd4ae028f9943ab74336228482fcdb9b334a93f5ee8f82f622fd25d2b426029d))
(b 208
(k 0xafc35ee9d09d7b9a63f65e4252b70c4489966b70cd5ed53275163aa571f12b8f83ab3452acb2b8884dc453b01)
(b 217
(k 0xcab7499c2571b416ebb2b94a61059622a32ecae12b8795d6e52a2480a3e0a34495d0131e223d9d4dd1a67ba128f9fa6689ac46029d)
(k 0x44566f70fd4eadce1404a692e3d90287a5643c935b888bf53a8fdd4dd))))
(b 165
(k 0x2265f514ed632c64ad354ec9d8096e44c3d2710d97a6a2dc4f6224bb353790a4f3f)
(b 123
(k 0x44aea9f8a347cb1146811464cadca52ae56146afa76891f5bb0f)
(k 0x2228b44c1612bb4e5691a0229ab73d9661032b46c3c16edd4ed4d8792e939ee4ea035d050a57114ecfe4452b4ea461123eb75572351308d4e93252a02708fa224b71f48d1c501c3cae1ebd))))
(b 184
(k 0x4bd9a50a751322449a4a78b0c1e2814493a9999292cec4dd660c68b264c91e287558934cdc20f155a4d9add)
(b 196
(k 0x47c71284dd0996195a5f91621af131dba51a2454e56116a3434bd7b8f128c55a2e469d06bac90e4acf717d2344ca19290d48d921327112349556cd51857d5666c350f48de293)
(k 0x10e7f24a91b0cbf08cd75561e32f46525449c2dd10195a4a9988ca8cbd7ba1e576469d))))),
(b 183
(b 149
(b 195
(k 0x9c9970308d5a9264f96e65c653d)
(b 206
(k 0xead157a6c869d68d22ca32944356a96a1ccb40c0c532c35451ee7294a4e759969f)
(k 0x10315986ce4a73551d12d84a732914e9c9c694c6496aa27c8cb8194a758eb3449f868acabc8f4e5412c4a3294a0d549ca7e2a6b)))
(b 179
(b 109
(b 81
(k 0x2bb1921b393b5154c4c72b291a8e65adf292b2a792d4a539b194af5)
(b 71
(k 0x10d4dd0b096e2d2984a6f6309cbd5fe96a82b7a2a9884e67aff94dcc9cb1e9488cc34cb21e9b2b)
(b 79
(k 0x2c9ec8528cd504153adcc712b418c246a321aa73188ce8f)
(k 0xaba1c9a5b94a6d23c10f4d229f420cc22091e5286a212833d5190c4f12c98e5ba3461826bd48d1054e589ba3e9e29184698cf55b83dce50685))))
(k 0xf5334f2a71ea66a941ad15328eaa93ad3932c7d0f5499524693e0db42a9c932c4a32a4eab7))
(b 189
(b 206
(k 0x1394a44a54a5b81eefaff31cb756532b9046ad47521eba0617fa077757c7d4c93e93a9c355fe4fa52232614a5591ed3211ad52ba4fc358f5cd299ca4eaf152819460e6714ca52cb)
(b 74
(k 0x1c45674e3ca9409a611b4795ca64c51f4651153e8ca1391cd9c433a9feb715986a5a789aa8c98e949feaf1fe86a5a81886d6672a4849bfe538f)
(k 0x15e8d26479434a72dd291597aa7294a9440eb2a8a328ea72949d494aa28c84fa9ccb4a6b27ca7265)))
(b 154
(k 0x41b1ea3ca419e5298a7a4cbfc8b4550d4240e71d769fe0753c9949994a9c579324694e2172945952b7)
(b 174
(b 109
(k 0x5de72949c4b127c1e692a099694a734f354a0a72a6c247d0229e48d20c398f21cc793a94aa7bb850e9a71354fa6296f535395754f42d8355d330831c4c7309ba31c713cd8ccb19)
(k 0xa70b76d87319195091e42654e5893e528479149b1948532ca524c9f354c58c984212b94c952588cb56509524515595bc64d55054e75))
(k 0x479c70b03475151f4b7073ae94e3289f23d5f19))))))
(b 175
(b 179
(k 0x234a92628c93753d1957a3c42a5248b0c9ea32468a7bb4a729e9bc650d57b744c519b391d4b51546539b98ed464234f64790b2935539a783aabd3908acb27e6eb7)
(k 0x4ec2f53294a323a94e48d241d5168c932b70cb53caf98a6e9682dd16cb2e672849375850915f4f94830d34b74a453ced53316330d28e5391d4a56e26986eb))
(b 103
(b 179
(k 0x4890d29d0e3f94649abc5e9151197fcb55e8f12426eff4b6524b54926f297a9d60d6af38c8d1e49b1fcb12e4eb9c97ac3)
(k 0x6ec6432a9e61853bfd1530f1f2b48c2bcca61a2a759ca2530d3ad2b96c2547))
(b 87
(b 179
(b 113
(k 0x464a32d418d223a9b67a91eaf2526d8ea768ca931150c55ea59629c9ea8d)
(k 0x212b7a454f2e4a32c4196e6ab841c253d4c586a4a323c89cc353d4c5296e8a71cc539068f0a7524626511a4793e58a46419e453b769eaf))
(k 0xa7ced194ccdd15ea796eaf959969bb09076cb612eb0afcb5154655e938a8dbd4b57d1549e12e5))
(b 79
(b 207
(k 0x7953a8e9198eaf2f41ecc71cc8707931cff36c6f8b9ca8f28d5e629325ecb406553cac4d0a7ac98f1748d5e3897add14e848d54f9265894654932b7)
(k 0x1274dd2b15229c6f31c4252b8ba1a2e98e7fa3d5e6297b2d2128b895c250d1e26394f1748d5e5eb749ea56579aa459ea22f3752ca0cae12b7))
(b 109
(k 0x2733786a2b2b395330969e61a75c250b13e65a16a9a0e759cb2725629c25315d88c51a729062346a862939ca8f20d5210ea720cc727c949ea96a724564e8f3c96f17)
(k 0x29c14e49be6560f561a4c8d8b9d6a932cb7)))))))⟩⟩,
⟨⟨(b 109
(b 166
(b 92
(b 91
(k 0x4cbdc50cae31c5ce543d0b119a3a7699a1687831c65254362ec90b89ad635162e3f94e5c856ce5194455986c7c9ca1a82c242774794a8288a62f3)
(b 81
(k 0x276a91398f9ca859194c5453d54782b244dc249d896378fe4d8eb17)
(k 0x119549d23d10f7e944f33dcc91393b53747e2e649ca7b9f2829e6749950920a878c64e4fe21ac93cc917b88ca7c6b18c5754a0c7b9925c9315855248939849d26f)))
(b 169
(b 196
(k 0x14547c992a4fd1fcad4241e59256a128b9c76304fc64c9a199e7ecece905537946234e33fa123395a13ec941c992ece33c9d34f)
(k 0x1ad524d8ff2d4941e53e37a8e27aa96a8a3a355b210de87a8e74cc422e9f2b55229ef521c8327d9274a1319))
(b 176
(k 0x3cc850b47cf74dc2368ef33a51943c4e67650d5a94a6eb0a7a8ca1f17)
(b 183
(k 0x4e4a943cc50f58ba34f728a9087d3dd472542434756a350f948575732948d472529d9aaa2c5e72570a92e54729c8d43e5211964c35ee13ea9354ed1199da8a6ace62e65)
(k 0xf55491b1742cf93dd0f4dc3c936879ee4681be7694c35091393c95237a6e84c5ccb2d)))))
(b 161
(b 160
(k 0x125092c9d1a48a332b20b1f17492a56a7a32c94dc4968a958c248aa664c24fd2147ca9e123452154f30e129d892d3d2b28b1f2451a06f8fd148d4b5930d)
(k 0x21b395244c61b1908f20e3206564b55194c5074ad2938c23c656490a9b9028fc36729f05691f398693253a92273094ae2282a62df0f29591a82902799facb))
(b 156
(k 0x84a6f1f29c47d294ecc5556165152984a4a8c879554f324e31cad091ee22f5)
(b 146
(b 160
(k 0x11913e47885c9cfd3e509389232b20a929e64e54f9595a7c894b0d2b486128d0a7c860a2534f85a324ad192b428a4937d3e2ea9)
(k 0x2aea794a87ce5fa1053c8fef390a628ca1d45055e2e87902fd4ace946453cfd1e47f8e9f3059c845d058ea76f32a48190a7c8e9f20f942a531d7e9d256a1684a32cb))
(b 121
(k 0x7cc34e927c4e6127ca4694a16a4a760ad4d90e8cc9e22f5)
(b 171
(k 0x47986fd8ea3288ce52920a79a3e88c840859cd0ca338bd40a73dbce42658a79ac86a529accd0542c4a65623f394b52b8ba0a4ad399ad14244de0f6c31255a39a32659aa42c85ea8d)
(k 0x15ad504acdf694864e9da168f88fcccad24f2b295198b8ad2952b79bd50f)))))))
(b 121
(k 0x79569cb1f2a43fcf554b3d11152569fe5193ef30769127b8fb1f2453b4b55acb)
(b 115
(b 166
(k 0x1174b572868e28d9ca65054d1e424d9ea88a620f24ca1c9b152974ec9f276a99aa749fe7305)
(k 0x22e79a9c871fc46dbe9c93e749e64695292a5cf920ccb0fd3cd3e5c99653a3285a2223408d61c2d1146656a7294911fa4153e88a3239916a97ab8c88996ed))
(b 123
(k 0x37c15fe909c6769be06f86bdced041a1d3f1bd1e3dd1918c9b1fe0aff4857299204b11121530d10d2c67253c14997ba4279847d8c791941ad1e109333b7f9029f)
(k 0xe507d829e67ca7c9510d478f712f46a2eff1257ba2ef5829da88a94cb0ff3783fd0e8d4c92e4a91e659da3f44153e4cbfc954951125cdf3b4f909f38d4699a2276a4a6f92a8d54962cf))))),
(b 191
(b 112
(b 89
(k 0x86b7d4532d5d3d505095bfe6282aba7a905435bf771aa869ea6e9f3631313d63ea4895abb315156382d3c47d766fa0e719964ad217c895aeccb789da5fd374460b3b)
(k 0x2c70d2e4cb10d37479938c25b891314791850b3f029cf33b5daba6f9d67acac3fd4e5491a78a7e769f248b3c5391a2e73158d2b1853b54a4e2ff2758d2305))
(b 142
(k 0x897da768fa5a4faec2258a469464fac427e56b70fb416e67ea1a7f90533e9e2aea2a0ab19ea351fe629c656a9)
(k 0x2a4126f528d8a5393e5b821ce23fbfced15c3ad1242a7c8b025b9f7f9c527175265e8fe4f916a92c576d52348f)))
(b 183
(b 157
(b 109
(k 0x464790794791a5190e4d88cc35374f4cdab9eadb0eb949967abb429f2975ab29fa429ea8eff27e28aa7565479088d23c9f0e4879a8acd6d294d61b09)
(k 0x424cb0cb5496e152e33fd0986853a34b7236a9759d44994e6284ed6a9326ca728c8f54cfc3fcce5a9465894e2b6c524d7f18b1b234ff548f2cf))
(b 142
(k 0x13584a426e8b1aaf3588bd4cb20694a22eb2f5050b782a229495e16353d5f299586aabe424fd2b5161aff)
(b 132
(k 0x4dbd4fd414bd16a29e9d2a4a775bb4e316a5399e29eb582a1257a1a4ed454f52d75814ebb38a0cabd3e56ff)
(k 0x1526293a57a13271d620b1b3b53738c46e0a95bfe6286886c85455053152511464ed09fbb59686a32a482269f0351ebb1b9d9ea21b2b414794fc850713169e86a74769ea88abe4eb5))))
(b 199
(b 187
(b 105
(k 0xd546c5aa9277a5adb20aed18b11)
(k 0x29c853145a85eb7c1f229444ba53ad4cd3c8a251a748109f6f9465c94e1dad114d7a94e659dadd4acbd5aa44bfad66288f26ca3275c65fdda4b61256d2b2d622af))
(b 157
(k 0x4851921a25b3530c832dd5f0933ceb)
(b 87
(k 0xa726c314e3909fe8c9dab50b54e9365199a4895e112f98e96f09)
(k 0x82aaf1d424dd354b7095a9cf15aa3a549db3b044a8e3a0f31d2bd190596e91257a769d5a898a5a8cad4d55482d62275b54af4b4dd2440895ab7511c5b7e125d))))
(b 207
(b 187
(k 0x189523aa34bb1e4c52145a9c65ea36249da1f2b5389522d4793c58a9d07a9da8fa4a0ab598a4198611ac323e12af)
(b 163
(k 0x98aa4df495050a76a84238a7698cac4862a6fa0a659b71d15355d967f838e76cb354bb90a8a7a8a2c65212f5253b60ab5)
(k 0xeb3bc932148d23cdf3749b28cb555c0eb5baecb56a88d2ecb56fa74024e054e3cc85354a5de8e91e4e8ff486aeaf)))
(k 0x715d95e42b542c72b3aa5adf55cb546c4868ea9bbc2d53b54d0a21b311d5218e952f908d619522a4a38891e6e90a1d6d53348516a3a9c4c52a53a3b4e34450d08361a23094ad5f27)))))⟩,
⟨(b 160
(b 179
(b 176
(k 0x2042bd6b55dda654bc555397191e4d8a6bb54a790ad1e9025299e4589b5fa341b51e3c90a408964e4ed464ca2b35550539594a533cfea1)
(k 0x8123c2fcb611f4d26ca7194f25089b2b5faff3c4d70fd96a3e6b8ca81a82908b60b67f26c8b28cad1942868efd9cb8caba9aae96551d233f67229d5923cf947d6548e5aed))
(b 176
(k 0x11f51c2835779a5ea3cecbb4dc46d34f11faa0a4a459469b0a128d793fa32d7)
(k 0x2ba6cbfcd74e5253b52f1396ba5e7e9ba24af324b1f4bcfd4dc484e2b48719292d7e98af99db8c1c75f8fa9a6ba5ef1)))
(b 146
(b 196
(b 102
(k 0x11a710ec95264a103fc5dfe81b742868e7081e52b474d5377e9573e47b1fc4851a3f8af4718d3738c143da0e79a06d71fe4147fc5cf3484fe9a9af11)
(b 90
(k 0x14b172f455d4745e0a95095a383ca562e4ca6efd)
(k 0x8d0409f26335d420a18b8f2b90fd3cd078ba8e7c98d2a7f07fab51a484cb35c7915e3c9fd422142862e7f1b47932d2a7b264444bd3e4ed5f88392a571ed111e55a9b)))
(k 0x49c45210ed52eb25eabaa0a426316976a0690a227e9ae9909dda68a9a896a6aacab56951e22ae89dd5d7953d3751d1f45e42117355152d2fd07445db050f996a6212682b5cf190a0ecb))
(b 195
(b 156
(k 0x36b85171e32b2bc7d28c4ecfa82c65115cc444de78ab44b5fa7ca168b9ba8889abf51182a728b)
(b 176
(k 0x8f050c5cc65e94653851b65325dbfcf10fa142ad2f4c627b179c8ad5d94e4cbf422c7d29d3b3a42fcfa8d29456a862f05)
(k 0x272af374f11054b5e286a3a7ca628ca72db08b78a3a759fa9c835ceb5fd0d5d4e606bd0bd4ca825da4256a329ca0a465390de539766ed65235062eff)))
(b 153
(b 176
(k 0x146ff414bb3c4a5a0a469d65d93b90851984a1484af9cbcc0fea183a0a75a5a6ea4317)
(k 0x53e2f0551cf923c992ec236164a9767cb14050c5e0b398e851ec7395360e75a1678af412b3983a469da16ff051e7290c5e0add))
(b 174
(k 0x29a92a845662e72bfcad098bc5172b51edb04151f57799763fd332ee2e4ca3f110e5285e67c9fa3fcdd8b856bcc4793656c5c8b8898b39)
(b 202
(b 163
(k 0x22eff3c52548482a5a70a4a85bb4d7314519ae4c91739)
(k 0x1038f9e68d3c41b2ff1e4a136cbd7283b51a62c7cbd789af570f176a4a799fe9c9ba6b9c3470539e30b2863e6baec4e51929c7f2b46f7f9e317))
(k 0x2da3d2d1bd03284dd22e469fe8c976509331132c41e0a8ea327c9fe5da2247ce107d82c5e5aed))))))),
⟨(b 95
(b 91
(b 63
(k 0x1364fbfca13b4e33a549124571da718937499a9793e63c144adf292b5c0deff4d9d23d95a0df2b8826f17cd52b52711)
(k 0x249f56f0412b892e90ae24ade999d23a8d60d057908ea288521c89a1d2209ccd7308cf6720a74942288834f044cfa5788882248779f4f5105ae74874d1e0b09))
(b 98
(k 0xff1bcd724c9d2b49f10e3d92d3799e319fe4e926ed0f53793e7789f8e9fee3)
(b 154
(k 0x27e0b453546b4851115a4f906ff0aa8893a49bb41cefe6b819df6d74447327d2d848913a53a1aa9327caaa1)
(k 0x49c446542406f9093aabb8d3e1d241954f91ec8732cb929db66b9db1d13e284fd052418f26d9437f28b092c60a1bdae36cff29e220654f954513b49328b0905f90a840a6ae50a12489bd3b03))))
(b 101
(b 103
(k 0x9f75c149b16540c6f49936c30279ed364994ed7)
(b 79
(k 0x872c4a727c930735ed39468c6548da7c93a10ea9234413e4468cae9a7c84eb07db0c73444d7418834f820d872131cef3fd0e186533ac7335c8d40d2655)
(k 0x6f26c1cf064d91a93474cb2e432d0e459ca5c94e9984ea2c9b21ce929e9e65)))
(b 71
(b 83
(k 0xa501bd52ff174ef4294aa71548d1213fcfb21cef4191a08753cb5da1daa72bcff0946b37a6cb1)
(k 0x14ab931c1fae340cff184eb41a7ced1de272e34a5fe529da9b0819050a4e96f3fd52439d608776a6d4aa7))
(b 83
(k 0x11d4db8cb121c912a4127115695211aff3d4873b5372f01255a412bd1a53952750eb38d26768aa7fa728e815e427f926834d83cb8d526da1426c5735c311650654841baca93c9b6a5)
(b 125
(k 0x122550512a91a43a74792b4a70d753899c44413fc6b21ced4d829164514ea144d8eb38ced3fd06359b6a5)
(k 0x4a4428d61fe2ca146f295364eb8cdb13a1fe9b40d0935c9d429521c7052754a8328a579be137113e65e0514e8828326d0a8d)))))),
(b 134
(k 0x1bd0957a149326cbb2346d46c3e9d6913cc952a4a312b3de0e7cb8c1fd0928d259c9d6095a3ad63ece5114860e85ba423616748f32a41ca56679e6a324484a168ca4688abe4ef5)
(b 176
(k 0xf73ac9124ca928cff38cf53a52125410ee9a097a8da6e929ea64a621fd6b49495324bd3964ef3064a4e9b8d8fa24ef374851a85eacf1ee79a729395a8ca126f893c253b3cdea1f527215192b5d2af)
(b 85
(k 0x1d26d5192acb3dc87b94ff3e447cfa42a6e41dd27cabc3a60e7f88b3d5f2cf05d3e52783bcc71a1675a1e4ed0b4ae0646dfe8c9eac9)
(b 183
(b 64
(k 0x76b95251b47997a72a34bb2a47d1039d9fe76a32c909bbdce93eabc29a8b819c6749e695)
(k 0x1934f28c2bce59ca14952a46d0c985bd421695759e67aa2c284fe234712859e658c9448fa1930940dca085b24e2f510972a467d31d5e73))
(k 0x8db24a933c33d16f938cf512b7aa6f0b1357c9d7131358d916908fe499d6659ea7492743d0b4651d2a4e957854b948542d131ea468fa45b3ce99d9ccf3)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x42840100200000000000000000000000000000, 0x40000000000000000000000000008200881a00c0800800000000000000000000000000) ∧
ClosedState 279 (0x48040102000000000000000000000000000000, 0x40000000000000000000000000021084a21a00d0800000000000000000000000000000)) ∧
(ClosedState 279 (0x20000000000042040100810000000000000000000000000000, 0x40000000000000000000000802008000885a00c4000800000000000000000000000000) ∧
ClosedState 279 (0x800000042040108000000000000000000000000000000, 0x40000000000000000000000000008220889a80c0a00800008000000000000000000000))) ∧
((ClosedState 279 (0x80000000042040100810000000000000000000000000000, 0x40000000000000000000000000008000885a00c4000800000000000000000000000000) ∧
ClosedState 279 (0x42040100810000000000000000000000000000, 0x40000000000000000000200802008000885a00c4000800000000000000000000000000)) ∧
(ClosedState 279 (0x2000068040102000000000000000000000000000000, 0x40000000000000000000000000008000829a00c0800000000000000000000000000000) ∧
ClosedState 279 (0x62040108000000000000000000000000000000, 0x40000000000000000000000008008200889a80c0800800000000000000000000000000)))) ∧
(((ClosedState 279 (0x42040100800000000000000000000000000000, 0x40000000000000000000000000008000885a00c4210840000000000000000000000000) ∧
ClosedState 279 (0x8042040100020000000000000000000000000000, 0x40000000000000000000000000008000889a80c8880800000000000000000000000000)) ∧
(ClosedState 279 (0x20042040108200000000000000000000000000000, 0x40000000000000000000000000008000889a80c0800800000000000000000000000000) ∧
ClosedState 279 (0x800000042040108200000000000000000000000000000, 0x40000000000000000000000000008200889a80c0800800000000000000000000000000))) ∧
((ClosedState 279 (0x20042440100800000000000000000000000000000, 0x40000000000000000000000000008000881a00c0000800000000000000000000000000) ∧
ClosedState 279 (0x800002042040108000000000000000000000000000000, 0x40000000000000000000000000008200889a80c0a00800000000000000000000000000)) ∧
(ClosedState 279 (0x20000042040108000000800000000000000000000000, 0x40000000000000000000000008008200a89a80c0800800000000000000000000000000) ∧
(ClosedState 279 (0x48240112000000000000000000000000000000, 0x40000000000000000000000000020004821a00c0020000000000000000000000000000) ∧
ClosedState 279 (0x48040112020000000000000000000000000000, 0x40000000000000000000000000020004821a00c0000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 171
(b 134
(b 112
(k 0x3d4faaf0c57aa54a51948f274a33f48724e9c9d2889d68184ac5d2f445ea7ea8481a72bd)
(b 154
(k 0x1bd5f5932d3901274b15ab64265a73450f5a2a724388b65a4ea0a843ed39a2936c523c107455790e2371352916bd)
(k 0xaf30cb929c908f6629fb1507db1642871362066f515294e4d523d5e43bd4106fb40e428aa8a1f72b4a4d57aa4c147278188e4995a4e94ecb)))
(b 176
(b 154
(k 0x29caf2d414a919b8c666af4931cc09f814d91e0ba9d2bd7b1d0ed23d261075b23cb524c7357c9c4dd8a5390e0b46529d4a9393313)
(k 0xe548463087bed2b4e5be969da81a2a31a94f531413721435357aa1e7d9218e9aa256fb4e4bd475be81abc3d50676890bed2d5554741c8f4d92187a06931be95a6a1daa7729d27aa723a642b5))
(b 120
(b 154
(k 0x9f49c5d250af4994a509364fb148f0479ad4a4e93ebd)
(k 0x753e4fb294c526c40e2e52a9c1ad065e90e9d1fa7a98a3c9421e606931213e9d2868837a88e11749d06f54551d37d392f48f819f612142a7ca72948723c933950d1267abece2af))
(b 190
(b 99
(k 0x2d62eed32ceb485351d4ff4a5391261da9cc5d354856a3aa8432ce64d9d6439164c8d6bd)
(b 71
(k 0x3ad2b3d429e2e75ad4df02ea862e768ea81a1ecb2647f9967591e3a94e3b49b2f4fd37d4a1da99354a74856ae5094bb5ca3fced8b893bb66a86a42af)
(k 0x24d42e532c6396a51926af1c6a73ac5c95e658af2d4a11d4a529ccb8b87faf43787e35bb51d728acbb541475d68f)))
(b 99
(b 211
(k 0x4e5213d5354a49927c20675bd5261179cde4e34f97a13eeb43d964c87ac5d193b5215ad142556a1eaeb465067fa065e90f94b7c485969c932aa8bd3f4eb4fa531d)
(k 0x272eb3b4d53d4933fc499d6529465e932265393d56a11639af45b1bc28ce22d88e1f9ea53a0d3f451ac7d89aa3a9cbed29081c5dd695a529f418a2a36fb3fd295e96adf))
(k 0x436729f252931acb912945e8aff09f4a4c6cb09cbfcbd2568aeb))))))
(b 166
(b 176
(b 179
(k 0x14349d8c53ad4bb43c436721272981a7a6aa325ea1e5ab7c38d4e86a6e2329b21c9d5d853a856a1436aaa49b3ed1943d0349cec66a1a538f226d765a9c65548f2b559499ab13)
(k 0xaf3ace504de536b729925389bced314cca724df667c3d0d09337ca7728b54e642a393a15e81cee1afd28e7599e728869f69b40cb509350976e507d5ebae6f13))
(b 197
(b 99
(b 181
(k 0x47c5ceb51ccd4650f)
(b 179
(k 0x3d42d5eab79be9c9195d994cd119718fa4aa1a53976176833299b6b08f9c97a769aa66854d3cb58cd5c1ed2a5d8de43926a1)
(k 0x23cf948515465230bd949fabfa322076b252fd574a25ac2be5298a32e532c3ce9)))
(b 92
(k 0x6d0f9324c21c894bf55f0d2d43ebad530fa21b311f5377c9da94a3289992e52329c8852556a3e902192831e455204419f40e50695285261e4953d4c9272819eaa79943d4652a94e7d4dd5f17)
(b 85
(k 0x6d59d0d3e4418f27ca9c316268da1ecf32490a1e919faaf12a2329b28c9f2f47957a360f68da0d260f2fb3b5192d54f17)
(b 78
(k 0x2d5ca9b1064a9d67d8d613930c35ca94a329f28c419f24a9fa91a1e5196a5eabc4a53e4d89b286326a9c6930759e5f6818438be324c50f3ad1726d3e5a9aaa7)
(k 0x11343ceb2bc4de1e89b942bd364a97717)))))
(b 190
(k 0x11b4bd1343c1771397b949d3acf90f989aae869d6a3a9e4c4bd4e99323037abd1e4094e499764393975853c4ced2f4e35a89c994932ecc74da1f17)
(b 177
k0
(b 99
(k 0x2d7294cd232d66a94e72a9613749d154291c5cfd03ed070f2d68b1b09937e1e2ba9cc3d1b5b50338d635654f91a0e7e825353a2d9d733f440d194196adf48c419ca7ea3691d3e2f57)
(k 0x91b95194a4c93ad1b3f4aca727a8932d4a74650f40cb92c6aea46a5abe8b17))))))
(b 156
(b 99
(b 165
(k 0xb97aad51532c9908bad5c62d4cb8da531d)
(k 0x46ccb5d47b21d333ec8da767dbad1524d114b4ab9aa5a942f513b8aa3a9994216a7a92628aba65d5d1d1eaa18bbe4e5123a2a762c69d94f2bb5a52276a2caeae28acb21cb5264ca196fb4ae370f))
(b 176
(k 0x49872d5c4393687c5d474ad1d2edfa93cb472a1e13b81a4ca921ca58bc549592b2d53f17557554bb0ae5aa56931d4a533e2ef53ec939928da2623c4a527275b55944d312eca52d62eeb)
(b 92
(b 154
(k 0x4a61ea7a7e72a568da2703)
(k 0x87cfd1d44c295ca2766f5252957c5545045e76af7c9fa8dbd44ad039d871cac9b40e5aaba3687a8a1039da46f946d297aa0e93057c8df22760733c7aa9e2e49a0e728b929e26b5))
(b 85
(b 179
(k 0x29d6b491035391696b2cfb24ceb3d4237152d606879fa7ca5a66a721e4a746ccb2bcb5195eb3b)
(k 0x32d154ac7d55d0748d1b325271474a52335545a4a4e24d272bcfd55e770f25691a1e92a3289a3a26c9329d1d679f6f9))
(k 0x2530f09b1c653ad50f8ba3632c99294af2ee3a89bf527)))))
(b 121
(b 163
(k 0x6f24ccb43415f3781898a7e1a89cec49837cec989f507578da8104fc35ca21a831267d57b0c4394a15f2b4989ca1d362729b25507515195a9464ad3b4349b4bcfb455ead7)
(k 0x98c3c0fb135ea2264a37032ed271119ca36f53948ca228da3a759861b53f445372ed2707d75b0c1266da3a6e9399651b5e26649ca27327444a530caf0d75798643a227d09f52539444a340b261efb))
(b 146
(b 163
(b 184
(k 0x45d5e9f32d392a52d12653a2e4aa5a529328104ed0aaf26d3ec3284b92d440d264d94a4c9428e9960b63ba54a726c935ab5c91a768b84fabd17289429d)
(b 168
(k 0x9cc8c9f44c27e727acac1734929c93a2823cdeb5514b99cc5d0d057cad179d847abc45d1e9328e925e8a724c8f295af15)
(k 0x12b8a96a5ca2686cc48e9074ac7b4d4b54948ba3a8ac355e24b07455ae5c88303f4ab578ea3cad0f6b5455973924c40952515154b5252929aad57926c4d55e6bce62ef5)))
(b 165
(b 160
(k 0x1272b2bc9d4554f115a4a725798e5299694c5d1b)
(b 196
(k 0x57b0c292aba6b178ea1a9b852c5d3b67886d5d3a9f2e42931d8ba6a88ad447831a3c9d2f52f2e63a56a365aa0e8aa26cb)
(k 0xcb0e26a835d6ad55648f51d2b476232d5749f40c28ea99487b8e9494ed698199715)))
(k 0x2ae9f09d9089ccc4812748f4462e8dad4931494e536524b54e5559d94ab6893524b54d4c316b54e92a5a8612941abd874508f539464e88f5a94523d26232a748d354e53f3b8198ef5)))
(b 116
(b 163
(k 0x516730f08ba1a8b034944b55e5153e275966b84ecd4d74bccb5ac645784c53b5735d6a284996593f1d06f57932658a59793e4084794ad5264cb27e7315)
(b 165
(k 0x1d296c74a54a50319e19f3988a06445ae72ad44c845a74831b4952663aabb2c6593a96a4a8d93f3ece527622df0af37a3681a1e9281f586af2e49d32d3b9c843abe2315)
(b 164
(b 124
(k 0x4ca36811f487a369d9d28ca4a9d08da75d63883aa8e1ed7)
(k 0x9d3a443d3b1b49c8b265130a543e6ea29d24f84e9bca51d48727d118b889cdcc949d178dbac445d68d84e9947521c9f4ed2f50e1e93a26df))
(k 0x4de8a4f94a5aa23172640c68f2654a5a9964fc4c27506529325aa471b))))
(b 176
(k 0x51d2733126f528cb541d03155909d29c855526fb4e4ad2d48f75a5a8a80e74375a4c872a4a51269794a47ad5eb1714e4394a19e4329c8f5a84b4e690c5d3733c752948f4993afd)
(b 181
(k 0x14d4e5074741bc8f53a7213e65ced064ec0d130716b986093818e68329c650834f926c38b8499753afb0cb6f9863a86f4e91e6ba26fd)
(k 0xcf3a423d26839969089b29428aeb41a4ccb7dc5ce50bb26d265a91e65a3a4ebf411ef54999e8e9965a9454749b24dae3d46f56d193353af9))))))))),
(b 174
(b 99
(b 163
(b 167
(k 0x20dcc2babd45662a0ced6b4cc10f31969b6509258a93266bdcbb09fa7a66aea82096a1ebaab2ee32569ab2b)
(b 161
(k 0x2731b63a4a49a628aab2969b66b2d541045c65391fcd56390654a1c27e7243af44c56a0ab40a7c6f2a51b04b9d8cab5284cd57e7225e37ad44e43e9f20c8b5248fa36ad465eaf1)
(b 158
(k 0x7a9769ca7c872b2a28731bc9f9cad44ed6a56a843d5393765e60d4795849b544ac8b9ca8a5aa7c77344bd9daac56a727a90ecd)
(k 0x21e6aab256ae9b6968b57ea2b2f33413eab92815d43b1d57397ea826a99a5ecec277395589cc6cfd49d5da3819c84a14958e66c1d33))))
(b 160
(b 161
(b 158
(k 0x2328d4e6ea63ad48d8de93236ad20c8b2669594b97a4a8f8aec65514e6369f)
(k 0x46e9eb511b4f863d3d2f2ccb7244488b2cb63659ab6666b0a3996668daae52a228f846d8f9b48d470c78ccb539a7a82872be56860636ad27cc74ed59a794931d59157ac96a9f1d65efd))
(b 158
(k 0x13911b4bd23ba91a5b98eb5544570d58d8de9303b9ae36ad20c8b11ba3a3eafa1e237834ad532de5e29b2f43c6f5d4834951f2329cc6e7628b7962519495512ac5b526469f)
(b 176
(k 0x12f48ccd2ed2553c4d8b54e4fe998b55698efd47c4bd5a2ad23a786b9999a498a7b4d2f7e9a31b)
(k 0x12b5053353c27da692956a08ba2ad3b4bc9f3c896c8d2f20cc74d5335050f1b041a255a498e6638b74bd3efd))))
(b 142
(b 161
(k 0x2a66625e725bab2a4a5a3f9acb50d58d8fe872b424e06ac95a31cad20c6b1be72fd139c296e4052223f39595314a41fc9188a629b9694f4fd2f51c9fc4636bd)
(b 167
(k 0x35d2c9b5ea4a4bcb40d6bb5e95a6aa1f2b45413f4daf62256a1e8abf4083bc90ebd25c6f1fe225685ec44cda489b4ac6b2f65333)
(k 0x41d491bcbd5055f565353353b2dc4fd39978a7a932f4852d55d515655f1569ccfca53f896dbd574e583544a558d5f5ad3b25a5bcfd7b11)))
(b 136
(b 165
(k 0xcd071d4049724cb719c498b724cce6887ead08ea0d331af1a9389919e5a9caf48b0bd399ee5ba02b5)
(k 0x1ad3e0d69f067516965daf4b58795b010d68d9263f9164b96a2e95aa086b4bd4f2952d4e448e7e97d751f5ebdd09))
(k 0x97c6c4ee729184fa247704ee723f4f90eab284cd0ab9ce6229a2214c8b27e72bd8dbc5152ae25a7d27dba55a667e93124c5319d4140c7f2b5198aa2301)))))
(b 89
(b 113
(b 157
(k 0x15a8d2d4bb48c4fe42719b696a1e94a3a9194a41d3efd3dc22c995a8ae6d843d568b4f94abd145568992b4932356a6a84ee3ebb4fcfd2946396b0f48d3ef1)
(k 0xa540c2b62a5a8b54f92652bf4bd0553dd2e5a95a4592681a1edf3c425f0947de264888966ad2947f27c58e2246cbe662671147c78a5648bdcc913e56bf6de0ada6a929ca32f11fe1ef5))
(b 141
(b 100
(k 0x24277a368fbc50754d29294e711b789072ba7aa3210b739c97ef17c9ce8acbd0f042d8dea8ac8ce1)
(k 0x116932cc9b295291fc4e47f465ea8a91a6d9deb11114e65e73a468c88d9de7cc65e2b50df55a067884e5166daadde1e2b5214a57ca1ebd))
(b 85
(b 163
(k 0x23b493c459a5a9bacab9a2695a7e4e4ad8fbdc4e465789c69f88a55a1e59cecfd)
(b 175
(k 0x13955cede2f5)
(b 181
(k 0x272ad2fd0322232a7e91bf4c92cc47e72f117e56966b394739d232ccd33c44b51659837a849b568ff11a7a7613b8ca2c7bab63ef5)
(k 0x91d8c6544d3f47c2b64647d634cdbe599474cc96a5691d3d3b15a99c7deaf7))))
(b 78
(b 112
(k 0x17aef43d1f0aca6cc796bdce7272379426a877ce5193d46f3550f9dbc4db2724cc53d3f6aa725eabea4bf5be7885bdef2d4cd232351347c2f3639ca82b2a9a292f74ed4da7c6deb11)
(k 0x754643aa3e708f534536bb0f51bd3643acc24daa7a90e6389e68916ab09d9bd117aa1e77ac46f90a3a9f24e4d11d50f234f921d5658936bd))
(b 71
(b 176
(k 0x2bf9f37d6344d2f4853f14f36cdf9994afd47c4e55a43976116a16fb021769b2c53751ce147ca52cc26e5aad1e5eb1b)
(k 0x17681c6d3345446cf1185766694289abe8ea0e2b6714aca12d5eef937d0f056ce5e2ef04d547739a69dc6dea15b354edf287a52819de1acc72ccb5284a51fc931373f4a663ab5ef2d))
(k 0x2729092696bf4d10f74cb7cf11264d84b54a6b24c7f26d5af50b14596a4297a3d54a6a83ca148b3d53e0f99ca42f15052d43ca6a22d12f4b537d5b1f))))))
(b 113
(k 0x19c0ab3977a66739ee42a02929fcdf08fa5629ad7393d5e26d838ccaef43cbb3d5fa8a9bead262389b67a81f4659dbc4db3d52f48c773dd6a809ce9f)
(b 141
(k 0x9c935012a40fd88a4b3955a4670a92809fcf103c5de7c9cd01558fa5f962529c299878c04efb58f93c4ef3867f19202388fa788ca1c5010d69c9ea2ca7e3b8ca42916f154d569f)
(b 176
(k 0x9c95af7345210a99989faac6f564bb295337ea3294b7d273c45a9562a67bb5447c08aba66969534accaf748c25e85294927086f1fd2d2b4cb1bb584666aacb7cb509b5ab54e61ab734ac7eab626f5)
(b 85
(k 0xad51cd38dbd4fd1fb07070be6573b0b0b85eb23139464d52b67669bc5290a79d49a70a767882b6332b8fa525651b21d2d454d19fbdc4a5a28ca56878ad6d93f01)
(b 78
(k 0x71244a1384751f4405429499a838d678aec1c64269a0224a9b4e4e31ac7e7892e37aa48093650ad4355f27e9de69a0238cdf4049f3d59227da212b6ace44edf202f2b46e72879eaa4a7de2ab)
(b 71
(k 0x3bc156716490e68bdd3541c4adf301092dc5497a8ad90a7e818565df3f0ef9dab32b57e72f10e738ce2819fa778fd6984faacad4a53f13f56952d37b898be6032d)
(k 0x3257138c56a32a4a42f14d4bb385074a501)))))))))
(b 165
(b 125
(k 0x41d5f4447548c1bf3b2f8de6895b3f1f22f8de8d9a27a96e56a532f)
(b 188
(k 0x27e9d9eab715da7a7e68a2a93c8d0f01fadca16dab263cbc299b64f83dab49f688ded3)
(b 160
(k 0x11146ce74b4b72ea88ac642a9e969f273cec53d4aaca724fc8c525ce8898e15aa4b9e36aa85d6b2aea92f148d3f2f)
(k 0x3796f2f08ed25f32320d355651111d6f8d310583445492923f9a256a845d95a6f8dfa4851c756d9ca265e2ba9ccbd3f91c6d3b))))
(b 163
(b 185
(k 0x233412153f5e4a543c46d3ed127283a32f14cca1)
(b 125
(k 0x194dd2cd3b20d594d428dce9aa5e41c6cd14cc13f49996329da3ef1)
(k 0x107509ba59d1d3f47d0f06d0bb789c68943cc72865621c44bc4a3284d143e372f0838a9e28388738d474d51d3c5563c5433b57d33)))
(b 170
k0
(b 136
k0
(b 160
(k 0x96a4b2b39d33073233449288cadde294956a79a26e873d744ad5d4fbc64669c3c73a46a3a5e13f4d4b56d04fced5697c3ce7284cd78a829489ebc42b6831f06b24e7aa6a5b4f346231b)
(k 0x27207d4fcac95a728cc6e1e5099af1)))))))⟩,
⟨(b 163
(b 99
(b 165
(k 0x272e30bb3891265184bf204435b60e2bb205c676a16909e44d5ea8ea1a9094e6d9fe1033940cf53fd0d47dc6a1139ad8f26d9eac5)
(b 204
(k 0x1eb413153336c953b4265ee328f282a0e76b24508f2408bb6dc5c48d039ca8a8fa161d33936d452663a76af4d11423ca0a409d24ca1a388398f73983a1725)
(b 87
(k 0xbf393b417d1aa32e4bb32c8f3143d542950e3659da9c9025d932264f532ced8f9e4d1)
(b 217
(k 0x10d10d495966dcc545564415b60f2cb71c8445dc67bbd4ff12b8ba428f9ea28f1741d232553592850a545f3961b391257aa3a9ca0aed)
(k 0x142a722481314651024aafce50be5e8f2990e97fa1a6d9da2f479719c44e50f4d5458185ecc60e829ea13995b24d186a164c4ed21b393463a344ff10286ce5453d64b7d)))))
(b 81
(b 165
(k 0x476930d41d2521aff3a4c52f4ed29af51392b94e16338c7ca7328e5409aee3)
(b 121
(k 0xe24a9cb1f)
(b 77
(k 0xe348d033b4f53fc7f9c70d06bdadc67fc846ca570b09cc0d2158cff71a4b1f)
(k 0x4c9ea8f3952121a9ca426597a769ea2f92a12a637f89517c45dda1fa42a73ff2a5b20ab0a4a0c97bc0d393b5253cc958e9ea24ad9858f58f9d369))))
(b 117
(k 0x14e76a5e479fe152f44a9da7190a20adb4c9ea3d0539f4de5e932f711742a0a4992a8689545d0d47a42a10be1c65f2548a254e52d90541ccb0fcf538a2e8d)
(b 87
(k 0xe322c991167695a7f8ad50bccc5142719b692a2e7f9db1f0713291a929b64c9ee4e4991cca73d542d908b3282a5687a7f886b958a15af538c995094efd20e7f98ae9)
(b 123
(k 0x19495204af14e6c9168d3dc7b97a9ca4a7e9c67f9da3790299)
(b 135
(k 0x3d264810992e97a579942bd324aa161c6a322cb938a34f7031409462a8c247932264e6a1)
(k 0x1332f254a33fcad314a105f3295a478e64098a7292a1c4952651655032b8d123e97a3495e4092b2e4612043122d1a102ad50bcc17a899ca4a7f883a8c3d5098ae9)))))))
(b 179
(b 160
(b 101
(b 67
(k 0x76b3c611e4eb2fcb70ff5c8ceb08f228f355697efd3a49ca06aba9aa0aea929417fa1a9d061258f29997e11e3d74a3311)
(k 0x2defd4354f464e924b551fa3c9024283ca8c931ec6f8891c168be4ea241545ac5ae68c881678c2214f25b8a79fc2f1bc8f2b4cf4653a0952adbd372357eff))
(b 146
(k 0x919025f0ec17d3b352bc0ff7f3b60665a9c4bd7e4490246961525553c93b11)
(b 156
(k 0x17e9b29c9d1574d926214af1579aa32813fd4e4493a652568f9e667a3447a464e92d1a47d539355357947e2279)
(k 0x9aa8c6f22c8f0b2651499a9fc3f95a5fa225345f29d112e623c7fa7a22aaac3590b2d64b688c64f2ff))))
(b 166
(b 104
(k 0x7b26c3f17c9d2ec0ed3ab29fc4deb228bb447cf24e97e6ea0a9b942678795d90319)
(k 0xbf5095a4ed642355aa2888a35455f99e4e8f27d4e4146061592798cbb5363216e4ad36730d088a744ea22a326e72e3))
(b 156
(k 0x2dd110639683ecb55d82cdc9aa7231b0288a5a49aeae314b8e83f60a87c0eba9b9b61617e9b23c99f0596aeaa7)
(b 165
(k 0x137c697923d592f65b1140ceb5743a6926e916568accddb63cc8416f83af521749ba083a54b76ddbcdd86a6a2d67b1112fa8c9b22dc739)
(b 141
k0
(b 159
(k 0x14ee34950f2f44aa3a4d61a5ba43393ac479b6c0ac6abade0795e942e94d48b54c22edf0d9ca1f11)
(k 0x88c840ed7a4a9495355588ce45e9392f53117a46c44b746437836318e60c6888f49d33d4f2e912a174c145ec0cdb)))))))
(b 175
(b 123
(k 0x1b71150c3d3fd0712f41d114ca6e40af4133114755d41dda20aed7fa7279a3453b750d1119b96e2dd114dd0b4c9161b48d062378e699574ff53bdc19721799fa819fe8882f87e90a8c8126e72e3)
(b 99
(k 0xed37471a72889fe629ba20a8d42cdd5acc576a8c3fd1142ddad111d769fe888e39ca426dbf4205374e5161dacb145c60ca8b3dd073fd32bd)
(b 91
(k 0x71bb5214341b2a37191686ce4519e6869c6cb0af6c97f050ff3b5115f87e42a3e90a1667a643dd7e76839632f740d96222af1b54f124cf3fe0b37)
(k 0x38c194bd409124293119533373741b2e3579ba4a9fa7b97a6287698c3d4bcdd3166e6d03d365da5e9fea190aa3931485e68f9fa15aaf414d92fcff26451932bd9b98a7d))))
(b 159
(b 176
(b 196
(k 0x26ca35f4f55bc8b43474a1b4134447d6f5d992a3bf43a65e4be1a56ace90a6b79)
(b 169
(k 0x21ac92f42df0d64aae7a9c674976a3dac4bea290ab6a3bf42d337b7a7a90a93251d256a1a13afd2bc793a49537a8e648d9274a35382d174a3a34bb0e992a7a3ca3a5ed5cfb79)
(k 0x978fc1fcbda595a71bfc1c7492895a5083fc94e95e4ad5dc844bd467e9da0bb372ed5750851cbd1a24b572ed6f3fcf2f5)))
(b 174
(k 0x275314954b2ed2f414485c6db3fcf508f6d942718ad26c95469253248b344953fd3b39)
(b 170
(k 0x1967fcc4389d25b89d91a6aa992b3906554f495055d5a5392ddc67f95a6dac321)
(k 0x27593392427a813a79aeb8ce99c9da5dbfc9c8b791a5da72e33de4aa8a5ea4a6208d5195ee39080baa33f5c7394963b05))))
(b 183
(b 166
(b 115
(k 0x222fd4cd254e4bd1cd19)
(b 91
(k 0x86adca721a7ac2d3733d213850738c90a329ca22e9)
(b 67
(k 0x21a4e93339514ed4dd214641fb594ea6e76a32f50889fe425e89d9ca32e9)
(k 0x769d35d4e4f512a7aa74719d23e828a84c52053a2d10d444fd48d0738d3a1322d3f5936f1d23e851ce533494d12f4950b53a4c9933f))))
(b 165
(k 0x1b4813a5373ad332424ebd459e7264a66aea0ecba6f6f1355770e74a6690a6e759da223214cd5d4e5477a974536425097a7a9c6575113d52147672bb1117a9b66e98a575113d4ed49507719d33f)
(b 161
(k 0x494eb21ab785a434f54451b3313aa69928884eb951186ce40f281c3946858fb3f)
(k 0x24b4b092aed5d50d2f38ccb90a3276c1ce54fc08baed358950cbd445d70325e13390d255988a4670a3276a0671bd539))))
(b 143
(b 165
(k 0x139a39771d4dd3f3fd2109b9267d5f9464590a4e8bd1953282976243374149d2ed4311)
(k 0x13791c0ca73d5251ea3acf55266e46993113a42359e428ff3dc5d494513453a3fced445925dc2c5088b28d25132bbb651a689025d88ca4a51ba4d94acf73453a57888a1657bdd9305))
(b 135
(b 161
(k 0x2670d41c3e9023ccfd0b032622992de5a07d88a343257e9942c592745ea060a7a94337)
(k 0x4dce948ce33b53f394eb435030bd5dcc94696e4a855e0eed38cbd088b25da719e52f9f8abc44bd13ae34bc0ebcbc464a5799272a34db9b97705))
(k 0x4e61af7484eb3b5111362e9121696e4a849917113dced38cbd4cbf42366e868f21febf2354e3b51d42c1bdfa7f917114cc1519)))))))),
(b 187
(b 95
(k 0x3357adf3b4db1ec8f06593f455ea8ce31c6c70fd6d97a8589d288514ad111c676b94c73c827616e34452148846479b5bb44e972a4a563c91e63b8d02b5)
(b 71
(b 112
(k 0x24a3e9da444ed72aa432d7a8138cdd0ed85a5e79a22469c690a444e5113e89f9f4c753dc6469baaf)
(k 0xf2db0935d89338d212355ea293e5eb54dd204196a95e850dc73f4ad4f579a26ea8c3cd5e549cac7))
(b 83
(b 159
(k 0x2d5b676a433b37cc708d1e56a256e31e55e8f30c5e840b8cdb1e56a8d9be9d1215798e51a726d8af33c91275215a9d66890311)
(k 0xaf2351b054a8e861c6969869da0a7eabd1b2049d2acfc5d8f246d526199a6ecbc13abd38d0208db5af4ed489b629dba4aced38d2350cdb3755f0f))
(k 0x15e7eb8cf1414345465abb511149909fa94a4a8da1a5e8aace4d188bcc2bdc6235be4794e519b6cd3750f))))
(b 197
(b 112
(b 47
(b 89
(b 91
(k 0x19ca3112a479274769fe718e33550d79b94dd1aa950dd368fe3793a164f23d888944cea7)
(k 0x43c2a9da7c9c65dcbc9d055b7a0a878bb39a3e12a152ece32a51f4e94405af1444ffb78bd3fd767c87edbcf93c5c6769943cd4f1680abfce32bede8d9e4a2a5acf94529df2a5911254a787a36dd))
(b 95
(k 0xa2a722cbd1bcd507fdbca2a289cbfe1a459aa79)
(k 0x1214ea5e8f9e423c4979882288b257a34bb07957839a3c16a2c9f2ed521172f42caf33d1a6543c1ccf211179904fd2751f43c61548ed3fc8d23d0511e4ec3d5e7d)))
(b 57
(b 95
(k 0x1b67d4646154ced3741da792891a5da3265833a25ba8890ea72f43cd7a888f224cbd1e5fed5)
(b 71
(k 0x8cbfd07414a93f5573e479272a2a661271916e9d29caf1e5fe2edf31f0a91e5ca4489cbfd1a7cbcc3787fc852d3e4bb538b72248d8da7211251275c74f)
(k 0x16e8d1e42356e145127c8d255274204fa468b26e88d15451375130f0a71051a11aa92745119c5d9e4fa2ed1b0f40a8aa512de5d9e41e636308ce128aab9a3512f3)))
(b 95
(k 0x1e4653748f21cbb1053c9bb6f08b6da326ed14444f20f2f33fd7ad520418e321128b24d196d8de1397f9e4871bdbb0d)
(b 71
(b 99
(k 0xdb2ece33b4fd3e4145125bd3ccf374186e614f0b3ca1a55dfa4e5bb3f)
(k 0xed2ec7929ce33746933c9f9b671a9e2ae72d3d1f3ccf26eabcb787fce52d516569ea7e4e49b1b4f92ec9329cce21afd2f432d4e9cb8d161da85cfccf054f923ebb46cf289))
(k 0x3caa422ca9204aa22adcbb1b48d81e53a408c28d8542d79a24908a2204b72bc9d2a84ec6c4514450d5e2895255878615e45e9168114521139ab8a230a74bb073579764e9e5e67d)))))
(b 132
(b 91
(k 0xdef93b4fb3ac1ac3c951e67c9f69327c20d3a23e491f5524a99a0288d512bb3354e2a4a75b86b23cb71218f90ea7a9d5eff)
(k 0x1e6519c9528324c449d67194e4a93e4983fa7c932544e4f29d11232926a97faeced0656394e224ff1397f995da88a1e23c8926c9d08926e42f314f96a724e5fea2995c6af))
(b 122
(k 0x1950e6fabc7e8b72349529df67ca7c5d832abca92545854e86a8a8d7da8209f9955e872a6320e3448faa2abc9f9cbfced)
(b 142
(k 0x11a4abed110954f9261393993aff4d962bb0557d8f60faff4f9764099627db63fd1a75adc234f37f84f9f68cbfd11869190d53f66abc225f67fa6e28a9f3ccff26cbb3e92a1f31f254872059abd)
(k 0x1393b4cb1459c86909d3ea05966691abd38c414cb4e5e229dfa469f2db)))))
(b 207
(b 132
(b 37
(k 0x1765125416aa7394ca4f81fedf85a752a791caa904ad3aff24ca95d89d30d2b23d1f2a54a1e685a369d4141453a829956a890ff5d97a7691254adc157859e4ca528ea4e99a23d2d2d4ff7196eaf)
(b 109
(k 0x1390969e512ed5152143d5710531d2b44a8e91bfd43)
(k 0x8d4b5fe27c2a576152c331d1a311449d1f682a924ea4641a94b58da245d85dbfd528796a4aaaf0b044bb56a6fa424f952e503faf48d529464a94e3c926cd)))
(b 122
(b 113
k0
(b 89
(b 57
(k 0x7abb51b1450f42ce520c8113943d5e54afe8d84151a4fa9d399e842d1af546ca743bfc7a9fe5aa1687b8c5393e4a86543cf95a8aadd)
(k 0x969e40f594b0d215fd397f9da5b0619bd1b7f9db3d09c9bca757a127196a28a1cb107fa9d215787f9daa738d6a8d9bedd))
(k 0xd4f254bfd5e1e54a5d9da40b9416aa76e99e5490295)))
(b 142
(b 57
(k 0x275ca5ba36ff2f4dd058bcc75449766f2949507fa255e4a96240bd41f6a55e95e499bacd)
(k 0x26c8f5796a7a92aff1bccd46c0654dbd55e4e92adb2c4b70a546d3a9492a7296ebd0b745b740cab52c4f216aff2f4f509d2d4df1b22cdd2c5121f6a5424bb36c793759a0ca6dc34cd3755e35))
(b 112
(k 0x29e5b1938c38d96a4c84eb10996a1e8dbb42bd6e274812bcdd44a0b390813792a458f15e96e4695e13b371534496e4ea36a7255da1caf946caf4b50b718539bc651f282a1e8da24812bcb76ecc4f5)
(k 0x65af4d12dc7b21c9f294e30db669c6af)))))
(b 217
(b 47
(b 142
(k 0x1ea792bd2b07994a8348b947f888cad1930cbb0a5a5c261a2228d36dea45a24046bfe231f2955e5d96213aff3ed0547c952ed7acd)
(k 0x1c6af2f438d4a57a3a85a8a1c6914a879d251f4250517376a56458f25e87ca751f445c731449fe7aad42268a8889cad4af444873f5c60a56196d057f9dac7))
(b 132
(b 171
(k 0x16b0b3940eb5ea94932d5fa234b572a168915f469e65b9ca71a3e0a5b2bb48d434caaf)
(k 0xff4aad4af1ca57a34a508d5796a0f4652354a4a866cbcfd295372aa1f610ff5e95e71c64254a2394af329062dd1a8794a9d16a57a96a187fabd9a79))
(b 142
(k 0xcd8f92aff2eca52dcbd05bc7d297f92a66a6e5ea74255ea2feaf234bd7fc6447e1615f1f294613cc953f51272a6f09)
(k 0xdb334e32f44e5c65e9da47c9cc252f3cd0f415125b843de76b5cd190dee542e627aad408fb0ad519719ea7f96e88847ca546a24b725612c7))))
(b 132
(k 0x21c9f484eb3fc9524c9b2728fa22848ca7fabc0a2f34493a3c92242d2a1e55eb5296578f24c5098d90626ceb20d9a4aa9414f3357c61061c26be97c6d12a18fa489097292a8d)
(k 0x1e6af234cb294bd27c415ca5292a859ba8da5e42ca53cc25a8976a32908f99ca6c3294a71abe3ab507f4f94aaaa6211b1f294955a936549211c7393b63ac7))))))⟩⟩,
⟨⟨(b 146
(b 85
(b 90
(k 0x64a6d3329d13079539ca388c6fd09d65a06bd0ed53a725697af1)
(b 98
(k 0x20b21a4a22819bc49526538fd5c8b631bb4495da888f6a08f2ae89ead272bd)
(b 94
(k 0xa2abb034950d4445b2d290a2213b19c0d25446927f0fc45deacb3c44ed0382a629a8576c3353c62e89892cee224c60eed08297dea788f223a0ead)
(b 82
(k 0x659e4f12347e996648f281a0e16b6cc5cfe3ba541e2431e50342a84a48be414fd3c5960465d14cfe9d142789ea88a92ad)
(k 0x254254ad3b8f233a722d8661390da848d264531e4ad29c7e9323c95a4a8ccfeb907e8f2a13f8de5e95e1b22a9fcc92fd072f46f1e52a63)))))
(b 99
(b 165
(k 0x2730707b9cc7535435413d44751f5098a3e9ef3706f22c7b526727a87726c8b76d3424d426da068b88fb156b78a0e55)
(b 81
(k 0x4ad6344517284dd3950d40c0b2a32f87cd24513f93721)
(k 0x9d9447145c45d4238a5662a54e5375033dc3b61eada22838bf1c4ad17c7f1492ea841fcda5182a8c2e4e2289ee729bac914581a0e26e4d8feed829b6bd07b14e9a498fe7b9161fd7af1)))
(b 141
(k 0x6d24c4d95a2aa84c91dc7122c475fa89a2286a2e3dd1778a4285020bc626a3ad69da1e8b88fc15ee8d)
(b 134
(k 0x2343cd424c9fc7b26c7d2bcad06f1fd4240dfa56a149ca0a519ee83921525034e4ad28cbd7c9fabf)
(b 169
(b 117
(k 0xf2349742d154af1c46d28e168f27ca54a10ae348923285a90a8e56cf92e838d3d5d4952189a343192a45b2e4d889d34da4984d95c6524caa1948d3de6e7d)
(b 81
(k 0x4691c498bafd364af1ca7e8e257c4c155264d916651255350776889a54714ece52be72888995264257)
(k 0x254af1422bc99285fa5c95426d5e4dd4245a3e3e8d26d099958ad2546d1955e4597a349cad9)))
(b 176
(k 0x4ae26654350f15d0740c18c491955e2b53b384e245942234a322c95194a126cf2f3)
(k 0x1f313434428a4c7517769132847f9cbf4255fa7290f215133f4e22731d40d213c853bf4bb2349b1fa3ca640cb2e9e6427ea84cb1f)))))))
(b 160
(b 176
(b 90
(k 0x1949b09b3cccd3b3dc329ba3c91e40b24899eef1226959494ad134099f17)
(b 102
(k 0x931e5da5699c851ec5251a3e90a3da6a4d5265f02cabd1a628f27ba2e0ca3150a267f)
(b 98
(k 0x15e6f08d1955ebf2647d2548ba149d2d2479ee6ea32c925682a168f9e689a2e15a768fe6a79)
(k 0x8ba3cf11f4792649535c4e84a8fe233c47135d1a5349d35d173c47f509ec3deca3254945cad15e64a4aed9a9e293))))
(b 161
(k 0x4b42bcc9acc651f45cfd494a6a2e23e066e92b8ca16f10a6c5d195e65a819e2a0a7aa7)
(b 141
(k 0x1ae7ea26a6a32f11354e8f25191a4d992538a37684f0a742a2c8123c9ba69e30b)
(k 0x9aa93174650d44c0654ec2e9a78a7292b140caa30758ed3670a7735536161a14da9e67af289cb53910382a763f65a51e93358ba4aed))))
(b 174
(b 136
(k 0x1e317415112b4f33f4a6afa398bfced1d72a6a535358ba4681a2349078a64be13b0744517254fe5688bbcc45da245bc431c1d1f39)
(k 0x32a3c8b4e47f2b54d0729bde647a069b35d072428387378a6a26cf345d07272f188a85190fd26cde788f24a89b255161fb393c53140d194453ac51598581169d8bce49329d1978936dd))
(b 104
(b 156
(b 202
(k 0xc9709ee8c9ca98df43dd2d82d343861735103519ca277795256b85c7445a5a9aa3a8184ec15035e4e6f1)
(b 190
(k 0x22c811e537053e5133845e60ad6c44731058b9c335137205177b873584814ddfb1d0668794689a2223ca322c9b47e0a1e4f745dfb4d073b187347e9a1029d4652b2fc8ba984c90a7324c8b57e6ef1)
(b 214
(k 0x5cd3b8bd84f138482a062aef13989e478b687cc4535ee78c65494f44584ee7a8b28e0a2337d4ed573991ec0a3f07)
(k 0x82da5755f4bacc5555653540d494751111db0a0aaaa9a98839b644d526792748b88a7aeb))))
(b 136
(k 0x10e6249916f107f83a0a3ccf722c7988da521117444fe47d656120a174f91cc7f04f398f647bdc9b8e9e645cf788d241164f1e47f275ee8387f19)
(b 176
(k 0x346c2f323cf10bf759e2a13751909db497ea4969524f2458791747317947cb632f7)
(k 0x96a920730cd971d41ec2acc0c20a473ca3e4e94207c9d284bf16c5be0a8f9e69b190da47445e9abac65ee535e2dd))))
(b 97
(b 156
(b 170
(k 0x49a55231cc2bb7f828ae95aab3544482a3e8599353)
(b 71
(k 0x47eb287a26e522642a6ea9839cad3a5cbc4e10a6b660a42a3e89c447e83ce0d3a88a270b)
(k 0x1dce5384f1119788f285bdc4163287a2685a0610ba4c0d139a847c2d033f51f26a7e9ce3a0fb53234a11e6224f06723d7a398a63b9c23249d1e4f1446160fabf3247942d117bcc42757a789fabb)))
(b 161
(k 0x574fd0e66da223797ac941c32a16409fa9d0bd9196b43d053e5318c8de8e824e627d3256788a0ebf12b8ca3e78a3a262c9859fa83a2279)
(k 0xa4be50541c5251a78c4442e929c8fe88832a3c7f7893683a32db1923f8f27e93a0bf3ebc5073f4795191343cf94650b1e289a17034c5073f516bd)))
(b 90
(b 195
(k 0xbd0c57e9c206538a7616ed4e4db37417f235e946429926e9faf7071769b65ebc42760a5198a798e21d6812fcf728c591c57a275e311)
(b 165
k0
(b 209
(k 0x124314e9bac51057693a1f5ee6eafc2748e5e8e685895629ba710d1769ba4e83cdee9b3746523d7a56926629e281)
(k 0x45db6f942c17ef142d2abd204dd10578a064084e9c46533c6923a79204dd85bb43253a85902f7))))
(b 83
(b 195
(k 0xe5214db32abc9d1925f95e51af441622679e68d1fac511e3393a409e6369fa56892429460625b20688a6c8528c9d24d7ef7)
(k 0x4ea62bd44c1e4bd8ca2667be4eb01cd3af15e98b033cc465ca8e8a32f5031fc8f24de2ed16b28d5e8195a40878a04794e926f7))
(b 99
(k 0x38b464aed0fd76a731d48d210f634882bdd03508e2f117a8f9a2858f764a6617aa11ede311)
(k 0x1ee85234ad0c92fe228ea1636885bacf340cf7409729b3f4f11c45263a78a26909253c60a2fe0620aeb3ccf11fcd988976a1))))))))),
(b 182
(b 97
(b 163
(b 116
(k 0x2a2749fc9b077678f27497e3f8714ea8c1ee813f97e7e8e24b66a11ebf204fd1c6928b)
(k 0x23f391698c92d40cde92a8a06f9bcc672f73f44ad054be420ff494c43f47c5f9c996e312b4e53a524c94ad2547e8a7e8f13f5354ae5aed029c66c93f4f13989b3f4f1214c6db))
(b 175
(k 0x4e5e264a4a858bf3253d53cd93f54929cdef7064bdcfd9cb8c9c9ee5f9d2275fa75a0ebd2a69b8324fd53bdc9d5cd319687294d5352439a9cb9a2839b24fd2f5d6ed)
(k 0x28db264bdce93f4193057b83797cbd38dfa749772f064a067ecb5454fd397b97a919d285cdca4a0a5e9768ca0e98a5e929d660438dfb2d41d574fdda88832c145dbf4ed4c6731f)))
(b 196
(b 153
(b 101
(k 0x16f1748d113c51f0b78ba3e5dbf45c8da398fe4e977050f351dae9692f82a3ef9)
(k 0xf3105519fa13afd414713795e15ef92349d3fb8c1fd464eb148f17e57a3e789fa8888bafc7933c8917e9d2ee0a79af451c27a5d2fd2a46c5c718293add))
(b 174
(b 159
(k 0x275ca57bdc3f53a529ca395363895ee307f4ab1419d0aa791e5c936a1)
(k 0x15f0b9b76a7170d14d9929894245a2e26ef14cd1f4ebdcbb22e64976fd41c3dd0238942a998a679fa62ce33f4db3dc1c496729fb634e87bdcd7ef9))
(b 146
(b 165
(k 0x8523e8b43c4dd0aa3a9e5da2f6b2fc4d8851bc952949b17ca33d8254866f45845a74953f97447d928b93a22c9d9b8afc7d1727b37c5879c7d4911f42c5c9bb19172ecb747e9e89)
(k 0xf74ea9e839bb0f1ca839126ba3e2bc9b88a2ef32fc45d3a5f9ae9ba3ef90dd519166c95e4d8f356d4f3753a3e57f05))
(b 90
(k 0xed3cd11414dd45d072a662be44fd7e9ba2e72936f717a978de7b9ba374c51bcbd32e6e4a8f2fd)
(k 0x2fc7993a428a49ed7f0f0e25f91b050f356ce5374bf87942444a52849b28c7b7b9760e38b2fdf21b68508f4297e32cbb3cd494e9bdfb37)))))
(b 169
(b 146
(k 0x13b592f413a3fbe5b6a2a5b4932c29f69799d26597e8b8b5c5caf28e9321)
(b 116
(k 0xbf0e24e9026e89da29d68b27a92ad2979a275a62e9)
(k 0x10d0795391611ac91f50d274a322e9a9289d23d03525455652537bdd2108bc64fd3a69a90890c5d9d37a4add0c9538f21d27f1bc8b434bf469ba50a33111fa8c87f1cc7b8e627d249b0ba7cc654edb)))
(b 124
(b 146
(k 0x2547b3e4fd25a5392a9fa428b)
(k 0x21e81bdc1e54e5098a6ed352113a6e82ea74af224a122dee979bc7ca3325081cdd3a579424aa8abd038c3cf93f4a3234e6449423192a26efd3ad4510b4e9fa53a2e5b90b4ac3d16ed))
(b 115
(k 0x3b5114350740c224718f90a6b879284e32f4ed4ebe4243496da227681bd16428f2ed444db2f65afd)
(k 0x85aba1edb1b671a235112b88a2e859d27ccb5450a4bf66e6da8a519424abb427f117ba0678a0e74876b8549274eb485fa053d65dafd465453ad218b83c98cf736c3b50a9d2fcd729ca138df34b))))))
(b 192
(b 97
(b 163
(k 0x1ee91a167fb24465fe83a1671d0423e0e416167b8df2506f47a4a4692354d0b7694271bc44e88386d35458f231a8a969febd)
(b 175
(k 0x25e83a1671992ed25e889c61234457ec97ba6a839bc92a6a979c6839fe8882fdee4f344ff39a340eeed41d3a678c6649febd)
(k 0x1d7114353f4bce941d2b13a709920def72366e5e9d2325252ed373a65f050c97f8ff9b9db0b05eb95e297a0e7481e5da97c161610285a74851e4eb7b9c6888acbdd0709d1e5db0b38d112f5ff1f)))
(b 169
(b 90
(k 0xbf37946f709547a2edb29a859ee0f31f78a22838bf8bbb41c52a44a164799e4088bafce542c7ba053abd)
(b 153
(k 0x1c53a5fa3445e4a7fa5e5fa8405d4a93a46afe2e85b741c60e11aa378aba7fa22bd)
(b 104
(k 0x234b923c7d1cc8136471071444ff46942a305f46a2e3792a788e6649a29d1ca839fe979ba88897a349d205ee29edd285452be2e790c97ba0e7889d24c958b9febf)
(k 0x2764af736ca1344f1142869923c8e6448f7434f1344bd4e9bc9528c235464e8f21e4bd388f7365473e517057bdeae919b649cdd7e7d))))
(b 124
(b 161
(k 0x44a8c812842048f5391a50afc436d6458735e9465b94e11e2fc350341d1947d5942c3c902a72dcba9d)
(k 0xb7315d30748d0f394eb42d030e94651681af44e8f347c0e2931e53af943cb783b8c29e2e7990f838c9274f985bb4dd))
(b 115
(k 0x11f4ea22f3079388e6f914e449422e8e6b5c5ce5214789fe5e9db0b)
(b 196
(b 90
(k 0xf717c0d1918c79c4507078afe2e978c67cc3521)
(k 0x1c637c0cff41d1110cd706f869f25e85e9f43f1bd07037bc62e83a230d4e9cca52e42f60e219fe889720e631bc45b254e55f5074461a8f087bddc697a2e7c9e283a2222f2141dd2a3))
(b 70
(k 0xa4c5d0b4b4e32f52143d1141c85bb41db1f42d0a5e97ea58ed36d1ef91d286a22839c6ff)
(b 90
k0
(b 205
(k 0x398de7697a9d14e7697aa320e7b9da930af7ba226d97a749ba14ef947d0b3a5113ca3c2f2ff799e283a4276a321930d445ee818709eea751e1651)
(k 0xff3b616a748ce33a50d3cc25e8d53a465e8ed719d29ac3c16e5397249c35ee7890f769c65e9d317)))))))))
(b 179
(b 166
(k 0x8f1ec3b1bd5924c23dea3d9c637a543eadc23e32a7)
(k 0x2cb193c52d494e94841ae7b9cbe4284e39097aa4a327bc14eb09ac157a4292a50a925b9ba5383dce5c70313a328f2468b68ca72495037191ef5))
(k 0x3b66b19035eb29194ef93fe323e52f534d75961af7484e33c4495ee23292c8d0d51d217c87cc950d4855197c14e91397fa6a0bda9cb525485e26b9ba246ed03ed4ed67f94f194bdef0f))))⟩,
⟨(b 111
(b 123
(b 100
(k 0xaae763c28eb773a464d8d69d9e43522ca5079419169d89d8bd0d475029b994f723413e9e9b8aa3ca4646835ce51b4967e3d9167d)
(k 0xca8b2c48d20c242654590e619aa1fa947b0895cd23204aa0ca8724689234818ca8c2d4aaac9d639d256aa224cd2121d47495237d85a8f7210aedf4b6329b))
(b 102
(b 203
(k 0x32e370339d1536c61e6ea1854cee9e738ea84c8422c631ac5f22483b08ea1ee332d475a69236d9c719)
(k 0x13b4951b48d43424abade87ad6ad844c3d6e3de6692a364d044d3c9e9988c95525ae96e1339bbdcfb494f75f0a7aa50f819f64ed3343e42888a6c3cf957ca94ee321d4a99287c9c4891d66e65))
(b 186
(b 88
(k 0x19783454812a43d9334fbecc7a6e5164654a2af9)
(k 0x1126f75ac4424d67589e7d83dd7d3a970f61bd313544f15c7b75a5a9b15f7b9f2b2a3a4d89dbe55f3c8fa1f73b0f7a5a2b591f691afb31594d69f))
(b 193
(b 74
(k 0x1f69b0bf9bbdc350ad88a327b9953b14d7da5a8a89cbdc9b8cd1c6064296a2275ada86a2b5f)
(k 0x91d3e9a409f3a714d4f9124da5a8aa3229a9f3ec9b90d1c27b217dd7c475123285fc651d7ba76afa2228b19475392c2afc851125df687))
(k 0x39d391767b9ce4bc753525b111ee4486ab794aaf896b9ccb38e8e0933748cf704354a04fb1928e0e2bb1f676afa463129dc6d434e49773a2321)))))
(b 103
(b 184
(b 100
(k 0x2369cb9c9b3eca7a36519a27ec7525035b9e1aa29468dd34e3)
(k 0x2bef94b47b3f4e746c5365a3d9f28da3e1cf9746cf9a3848d32f94b48b2347baf97439d0e51a4a7eb1c99845c3cf948e9e8fa3646d23a384c9aaad30c611bd0d38ebe89))
(b 206
(b 100
(k 0x39e3633284c90c92e98e35abaa89a29cc34fb0219ee3a8c9f663832c65468b)
(k 0x3a8d63fcfc7b013bee7e8b0fc6f2347d08b8c9ced138d0d28a2789946d0d22cfe142c33248b25cde568a29d51b1bd0d5ebacc71463ed191aca3345169292ecb))
(b 96
(k 0x611f48b2347b46c0b31b1d96e2ddaa3f4fa3ccfc65b1c435ee4d9ce5e8bd46ce7a3888c36be5d10d739ee459f69f)
(b 74
(k 0x3dd3139c273477b95a9197a689bf0d139739168d9c6afa8e25b7748d3922aa8a5b4757def193ac3ae4a8fa468cade4f8fafb13375a5a9c97a8d875d3d5f4e51b448df22ceb4556f1f4e346e7f11)
(b 63
(b 239
(k 0x1aafd8ece4e349d4347d1b4c464bec7ba86a79d71111d9c8eb7d9ef25)
(k 0x495113dda70bb9f9fa879952311192a2a8fa5a86d7c34516869fa71d1ca7aa6a1aee8db4e939ce919eeb788ca8d391bce33f4272fda7c368e444a33f443482a9c96bf79))
(k 0x13e8326cc90535e93e649fcc72b41dc663d93ea31197ba629c9128893687a468b0bd419264da72232f7689ce4c503495191f53e21af73ec7dc953d0e7a2a731d27b1127a56c571e3f))))))
(b 79
(b 199
(b 83
(k 0x15a889a29926c9721d25184c90ca1acfda690e4b9eea9)
(b 203
(k 0x236c92f533464fd)
(b 71
(k 0x22c22d7aa324c7f1e4bf1337da228eab42f5927bab6a9)
(k 0x5c55339d5b2f4c946c2657e5d862649023ce0c495325e9765491d3ec411a9938f051934aa2068caf48ed3c794963e7e8569c6892c53125c2b6ea318f6b992e989ee992ee661129b28d9377))))
(b 207
(b 154
(k 0x11f5ecd50d21a9b95a3ea37113553951d1d)
(b 136
(k 0x23a553dd230b58f0d4650a91a8cb1f1197b9ce44b034732e39912c0a4a7d)
(k 0x11948444c451d39c465ee8ea226a9ec1adee73942518e726c7b5a9766a8a3bdc6b4454d25d7b2d16f88a8ea6afa054c868e8773a3b1b)))
(k 0x14b7e9542666e869aa8eaa75b0ad9b9a2a9a4a7d0ad95c734c9aa718ca9baa73329a8e9d699a4692a8e14737495f6206b54e5253ecd12b5ee465353ad234e497495310eb6abed7b1f)))
(b 71
(b 199
(b 105
(k 0x2f445be55346c8151c4f9165aa4a7d13b8d89b0fc8127daa5a97ec9)
(k 0x2328d204791f41166aadd925e91a1928d5fa7c4997646ab4236bd2b4552fd1a5b8f2a3088bf4bf15576345112f55a929aa3c94699))
(b 207
(b 99
(b 184
(k 0x10d0875d95af91ece746c4348a4c91671a7cd5)
(b 206
(k 0x434a322ceb236889c686af4c713388a36548ee98a32b5086bf63a87a368fa62928fa9f)
(k 0x51c753b04e6772d46e1a4d53b8c87ece51b1bce38e90d3ad1b1f623794944d61a71a7698a36929393ad1b889aa6b)))
(b 115
(k 0x9b204c92d4459929f2dc7c93e49a84509265690232636718c94848145aa42223d7e8aa569335f95299)
(k 0x2e96a8928c9326ca12fc1bd36519062292145840b546b1153ea90ef4f9425f844d6cef4dd112855a13ec922ccb2b4b5285527d)))
(b 183
(k 0x64a42a92dcad11686a3235af44f95a51c7533494324a39babe569a2232c954a4af71535497a15a8d9ba4afb)
(k 0x276abbf4d149ca357d53131346765685353b3b2a5fa51d6d2504ecee1a1050d515534c9c640a6f33))))
(b 175
(b 83
(k 0x9fa6aa48713d2504d93d839a8f67d84fadcb5274a99da3afd)
(b 99
(k 0x18356d5d1ed5317a39c1b0d626a2415155531ec731dd322f5aa71ddc51976759fa38cb7224f75f)
(k 0xc29f2045526c226662a9d65e93e991c4a90825dd3b3ed115e89a5b835afc3525cad28e662aa4a8d)))
(b 183
(k 0x1264596e50a3635056cdcda2a8c963d1d28cfb1aa4a11951d74fb496be8d119af9f68690da39c68d851bdd252f4fb1aa429d16243952229212a4f7688a6aa4b524ca126d927d)
(k 0x51a2cbf26c265365ba7636a8ebb57c1063226ebf929376496e8d232889629293e5b96a2249326cbf648a6c8d252771139dfa7d))))))),
(b 171
(b 157
(b 183
(k 0x1d6a3a7321464ed40c1daa7a69c666a731d0e390a0696a1b0b0a75b92a7199a5e8afa42329c47952853d34cd4850d4e55f410b74f94e5c87d24d4729ccb27d5f29)
(b 113
(k 0xfaaf32c9327c27c8b28d06752d4c50eb24d0665a725a9c662a14bd1aa7197a66a1694a54256754b521af894abd39a3a36aba968d)
(b 120
(k 0x94aec9f08390a7237c7b29c41a7c9394abc90a3a075c0bfd212ec5eb7e52a5)
(b 190
(k 0xc53aabcb5234a32f453a54136795794a5a92a1c6a0a735f468a0a957a8f05da9ca32f44e68286a56a50d551d3746a1676a4eafaf8df4e4bd9f85da5494a95471297f92643abe9e65)
(k 0x1db1d3fc1e4551c55e4692b29)))))
(b 142
(b 116
(k 0x24e82a329cbed254552d0eb6696b11095a75feb1a4f29)
(b 91
(k 0x894a68aab8f251d4a8c91e66a742d6732d2c452a5ea3c149cc7c3ed9a86ac68196a9c9126aa5311)
(b 121
(k 0x4dce457042aec6f255033553694947112944a54ac31d63ba52444fb464d54a4ff4d9469d)
(k 0x97ad4af0a3a754a206935899647a3e9ca5261849bacb1294c30e24499a4d8c29d32c9f5d89cc352940c9b07f23d4acd47d5e83))))
(b 132
(b 112
(k 0x2731d4b4fd414eb1d6273234751f5365a5bbb42f63e96c645363e9c96e71a0b2113979a0a32a7e42a4f11)
(b 154
(k 0xca90a9ab72f48b21c9b24ca71218f94e4990a4fabcc312d4ea3e2b8752f58623b7982a2aa5)
(k 0x8ebb5151ec6f4ad4527c2950630e3a3148747d2d4da0a474fb3cd054696f210af4396e112b72fc6526c8d4f9627697b39)))
(b 182
(b 112
(k 0x1bced545715353917176a42a8a72654151116e889c63793a3e63e479713f67282a240a796d3ddab4af2a8a0690a3213ac59ca0a9b)
(b 117
(k 0x27d4aeb0cacb34429d3e7691a949966898a71d8c21d0a4f996628eb37049d1afb68a5a2359614a6f4e4732dccb20a9f75d349c90e4f96e5399696a5321)
(k 0x1395ba7c872952d1057da32528f6439c68a9da6584850eaf4688b62a8ceb)))
(b 187
(k 0x61c844a65a9c89b3ee2290aae82882bed2d444cd75afcbd11aaa99a7198a5e9daa326a8691f90acaa0a325e886bae22b5)
(k 0x273234a52b455213ac27cea5a91a4292ab720676a525e99675cb44856a75a07051da0de9b29cb57f96e969c623ca329d211394a4b69f3b49c9da5bad68ac7))))))
(b 159
(b 176
(k 0xaac9d1a9c86f24e2ad547487344ff23c7fa42b18bd475319c88dc34d13fc4d9c645a1a78ce6762344e51a6a92b3b23ced3149caf64eb5)
(b 166
(k 0xa3c54c74c5254847da5263861adeb9abf297796b1b48c27cb59c91e639f68d9da95a533b)
(b 174
(k 0x4e4297219da5e8ea820ada2d3b3b4bd5f2dd1f9cad5294546a893a74c3295be499624f96e505614bc275368fce56ac5)
(k 0x4e9db3b31672b53452137c9584e93ebd28cbb2c4b76f98f1b49423eef5ea3a4ea4e6f96f15))))
(b 183
(b 156
(k 0x1398edcc0e74d4b56a14f9fcd5aa63c14ef44424c29dd6793153932c29e534f77871ce51b4c537474ef53d6b0346415e9ebacd1778ef53d1b575275a98f0b)
(b 121
(b 157
(b 174
(k 0x27d2905a995360d54d995524993f4f16a6a8e64f86faa6532b13e5b95e5292a49a5319)
(k 0x51d1ba7c851d08b46dd7291c7193e5154e45353745a724f852a6c8b32c9327e521164daa49f30c932c4b72963703))
(b 168
(k 0xbd4e5e28e9962bb4319645d351118531aba3dce6768cad44e4fe6593a94926529fadf)
(k 0xacc861a7197a65ad407f9dce51d5a8a0cad155552d4c5254740f7779ca2aaea4f196abe4df444eb0719ab1d37e7292a2a51a4e90bf529)))
(k 0x3c61b3b56531474d549c1aa87528959e2a79df0d32d4944455e3afd1399da43035aa2ae34146fa2a6593e859d67886f27ca3819fa88a0a222fd4c51b4144e6767785291aef8dc0d6abd)))
(b 191
(b 169
(k 0x21b3b334bf1634ed1aa7a1a668869bca7514cd21b395fbfcd51aa4c51149d3b5a88d26cb55f99aed0a56a93e7fa72758859956abd)
(b 165
(k 0x5ac4417f0d62b7cc70b59c90622cbf05545a56b5629392c4a929ca3354a4a424994e4aad6233b05fce58a71c9c137395a9d66f93e6894a94a424189cc348527ca31395a93e93b55292fd8b1d)
(b 163
(k 0x28a7f9f66a9c70d21ab88e67faaa8ecb42fcb58697a858bd8ca3a8f04db161ac3)
(k 0x11d08ec44a953dbe63bece34aced13b3b5214456a2a5774ed4f6fbfc37e22222b576986969d653c27d865a96edf4dce329ca37fc2cbf))))
(b 163
(b 146
(k 0x53d6b21032abe724989392a9d2429392d4ec9b9c9956b0d48c4ed53152949084edbd5723d6a9f94a8a88f65c74a4a768e93b48d215a98703)
(b 121
(k 0x53c8c853e3285a76650d55f2556a8aa2cbf1525f93e8e95f2544653a9694909537cee72655a9870d29416b3b86a5a48e327da3a13f1d2328693a91ad4a52f4c39c89dc962ad5)
(k 0x1031396fa7e829964fc643366a6aa771542c27295c36829197a8c9f614f1520609d32d3c8d9c9f70d3353f9dbfd1d)))
(b 169
(k 0x5ad367ea78a32d49553cca46a36ed0a39f8ea5f9aa4aaf4cd)
(b 165
(k 0x16a8f2fc9d2f44ea5a8a99649a7ee313931abe9fab613b5b4a9e2c5)
(k 0x4e44e65a6193e8e96a12ab526c9371bbd25444eb077cc58a9497a8889529e5a91f4916b1176c2c6f9da62a7615f62a16df3449588986fb))))))))⟩⟩⟩,
⟨⟨⟨(b 97
(b 177
(b 163
(b 116
(k 0xa29e4a94b4ff3ed1932ce9)
(k 0x364ed48d0b4e4e13f442c713f5413ca4670bfc55cfd9da3e9aa0a91b6ca0a4278a6a12efd494f126cc314e4d9266b9fc8bac83d6769322dda0f2a7658b9574674c47b22e72e3))
(b 187
(b 81
(k 0x94dbdfa7acb4c30f555db676c2ce141cfb0659da5ed35e2708b5af5f63ed393d4fd97a0f05141789da719ea838a6bb57f496171f07b26dea6d9d612985a3eaf50526564f13b4fb6897b11)
(b 101
(k 0x47c2057a3f8aa6bb3c731e2d9444c30b929cca6190285)
(k 0x222f11faed14e7e97271a0c3b54e88aae5ca5caf023cab2f54af42a81052eaf3b47eae50a479864597a252e53c49723245bb43ad16379b621af552650675e84babcb96c84142d0a619168d)))
(b 195
(k 0x25dc247bfc4bbc4a52eced0ff5391e5081fee988b652e619daaf0b97692e889b62ec8b38542fd0ff8f91647ceb2ed9ebd)
(b 115
(k 0xabc44ff0bd54a223fd2f414d7444f26cb84c31c2839fe7e876bad57484acbfe161965eb6ced78856642f54e4eb3fe231f)
(k 0x11f1d241d0f2f552678972a4796c90b573f4e10d13fdb2a7942416ae57ace12eaf2f48f879861d2c322c769a25e9fe75a221eadb4e4ed3fd5f7712e6c972339427299e459d25ed5e3e8d)))))
(b 130
(b 161
(b 104
(k 0x111468fad93f54f4aca91e40f34d8f91a2e8fa2331f42a6f270939e4a63d94923d11378fe3eceb24f0518506c9)
(k 0x6191e5ba22c936449dfa8f87a3e91a2e847ae5b23c9943263e87a3295a4e3f92e458f29f9b27b))
(k 0x3f44edf65092e7ec4409da4c9dfa85a1a649b281b6c8f9fa9b9d23eaae9891a2630542cfd0fd87a3e859953abd))
(b 136
(b 163
(k 0xb4c7c8f137251218291e52bc41e63ebd0fe54936528790de733b51953b244171a5291e3984bd853790bf40e6c9539fa1e2a73da4a5c97a9d)
(k 0xf2f1324a933d2b9390290c2c9094e3d91e5e9030541c2be4e13a732bd4f0f24ec9d37539365c97a1ec49e0a5c8f6a726cbd29592f71769ca5e82a6e908a4cb473253214348f4164efd))
(b 124
(b 116
(k 0x3f5771f3e50f4c4af1027e8f29b9f264842ccaed3f491ad6f741d3a8b)
(b 90
(k 0x216f70f92dcca5d942fd)
(b 96
(k 0x1e4733dc7b10f769eeaf21e13af7399f29089d3dbc48793a3c9c6979f290976fd)
(k 0xa904c5927e9ccde4081cc9e87b24fd4187cb24f13f5c621e2ea744ee8a8ca0649dfa7c87bb24fd3c61e669cddaa71fca1))))
(b 154
(b 116
(k 0x49cfb324bb3a433e4e4ea1e50d928fc149ba4e5dbf4f7)
(k 0x4ddf70f284fd13149cf29b95e0a79bc3ca57e841a9c5f13153986889bd3929592f7064abcb9879163c93a5da2a053da6831f33d374961621ea714ec6c9cb75cca54bcc92edfaed))
(k 0x3254ef72e42e662bd05d9fd7a53a52768792f57290bf429dc624efd14ec97b86ca82f93f49d3264278a4a7b))))))
(b 124
(b 101
(k 0x45c49d265785a4590d3c4f519cbadb234f93a4d1086aa62e369f29391a3dc9418d2e3f4f31a5167c91abd)
(k 0x3f516db1bcf13444690a3c99a5ea4a7a9f23e9d26eabc934bc9507d798de81a8a789f20f578a4c8b2f4af11786a52ab9f27a9e5b6a9))
(b 109
(b 160
(k 0x24f0b494ff51cdd0a3a35e69f846ab66e0f29b24d293364f113e49ca4a0f293295daa2853994c32b44194e79235fe0c6a12954d1ec811ac24d0a8d0d63d9e62317)
(b 70
(b 141
(k 0xff1bd29434e9)
(k 0x4e511214ed1f42162e3e9d2ff066ab50adb054c9cde9b90a2999a3e888bfdd26503fe1a558b9f22227fc5cf930a4e1b67fc5c6f3e50aa108537875c44ff42ced514c23e885bfd177499a8d))
(b 52
(k 0x4a62eeb12e174bd3a47d4dc4b90a6c95a8d75c440a937bae5266bb4dd07a2e8c24690a1ad5a3e849cfb29334d12354729cf2db)
(k 0x3b5371f4dd2347fa6e6d9da668793a4d9156228c82ac5d270fa793743ca9e9b9b28d3e4130503a5e64b8894281a2a4e47b1f45729dfe7689cc5c8d284fd3e4ff3b5a222f0d334435b3271f5b62d))))
(b 103
(b 160
(k 0x2ae50a5e46c44d73e4928ca37897b34813f5b62b51a184fd1fcc333d4317)
(b 70
(k 0x1e6eb9ca6f114b5155143f5d668bb4dd15a709ca83a6288a32ff)
(k 0x234ff34419b11799fb47035ca4fdb5a5622d420f6ad22cd166c5c45dfe969fa6887f9acd13f6723f374839fe7e9ba7ca6f1528a869422a99e549166e88b9fe929a26d33cdd234f966850c5e6f05)))
(b 94
(b 101
(k 0x11118ced36c2ea5288a329b9da92bd5153e48d)
(b 105
(k 0xf5a09e4f912729cde0f3410f24192a2ec5deaed0de136794ed254bcf17a9f2db)
(k 0x1eaff1ea7f9066e87fbd4dd3b4f2a7494db0dd2550607a9b62e811c440a551a1ff113b4db0ed409fe28f2550517889ba78bd4f2ad)))
(b 91
(k 0x45c792b8fe788f186ab41ad2b2b45d07f9ac7e79454d16da9cb93a4eb)
(k 0xfd948f27aaa483a2e82a2221b111847d31822c5c831474462e793c4dd7aab48ba628a8f23647fa2296c5cf17aa9c5086da2c07f274b9b68aa9cb93b49b06d458aa04b54a2c5a6c90d31a8502d1))))))),
(b 91
(b 157
(b 179
(b 166
(k 0xab94f2946ceb5150d0569161a94ce44792a358cef5031abe4215d319beb89d6af94a760c66f9acbd1cc7b30cb527cad20e72d5)
(k 0x1d72946c3a60f392d50d27cd15152f484f5094c84ed5062a4f96a68890d1deaab845ad49f4f4b13ad1b06a9555e4f86224dce7309))
(b 170
(k 0x4e5334548a8569ff152d4e910fa7a67394a9be126e30d54b95aff06323e133957874a7c7f2b4b922cb55ed1c27cb59c9bf2f)
(k 0xbd28a87a7697a3e8da728685ec7d094ecaf7fa3a4251d01af0309949ae5ed1d2f8ab8cd108aa730f57a668d91b7fa5e9597a07b8aa3aaf34612e5)))
(b 142
(b 179
(k 0x4ebfcbd46c274bd57a9e45820a2e36493a4911aa5087fcf423d4557b549d7b9167a9d20d6973463685)
(k 0x97c351b0bd7f93b8d90a9095efb414ad94f2f6569c92b97a0a42857aaeff4e5679dc1c53e362741a8e24895ad54547d5e8924289c93e8b4ad25454ad3fda20ffae94f1f13732a0b0d1f55ef7))
(b 132
(b 109
(b 197
(k 0x43d114e4444f6b50f69c81890a56d7517318a25abfc889f6f5)
(k 0x41d1509098e0e7dbfcf52d4272977fa427a96b173940638ad1dfe7596b4f0368c747849d65a9ea711d61fe8f194c67a8139358c44931a5c7529c573d4b18b96a85))
(k 0x354ea7c633d53b0f5528d7170ff9d90272a2e950c67fac653d6a35a76bd))
(b 122
(k 0x9dbc5c7211ec2560ab52bc252e3578e242bfc92a6694a1a8d894abcf145c8d9c73b878414aae346cfb41d174248b90b2c4ee2e8890af5)
(b 197
(k 0x76c3d072f5253fd17444445e24aa8e248e242a2e45c3d4e95f3915e71bd43b5164e97a3895a27a4a4a95f05)
(k 0x10a7b4148b44422ed624891389ca8b95e2bd0b3920a458926593a20af1124afa790522ce242cc4f5))))))
(b 99
(b 142
(b 161
(k 0x25ca50a594a4a8ba366a98a6b2d446df683a2a92a8c4a5062728f86a2e82abc4e4e20d69f296522d5aabd)
(k 0x9ca371741d293ec7108dc3df6949422bca18393925cb58bbfc16a73839ca8e9f63ac719485ac5e36bd1aa2a9ca94a1a7ea36759f6c5))
(b 132
(b 112
(k 0x10944107829b4f6af12141d17444a2116511dced3de0a1f9ea52a8c414e244516528eebd)
(b 100
(k 0xf725cc53950946ce31c40e35d71a622eea7a765120c48b16727aa8c1ee123892128c389cc43ca27b9adc60f6651cd8aaf)
(k 0x5192a959ee759ecbd0329c546a545c17a75bfc3f358e67a828465369fc8f2b41b62a38907484e545e72959d67ba5cf6af)))
(b 112
(b 197
(k 0x236f12370529cf51fa4589c93e3694546479967a82d9ed5ee3051518348a27f32c8fab847bd48aa107322d0f9ca362233722e0abd)
(k 0x28b8cc54951b424f7285112f42d657944fd3ddc68d8cb5094f1ecaf2158a16c735ece4d11fe8b883d24d74343f486722bd0d3dd176583de6e712860a42cc4f5))
(k 0x8b629fc5f3ec3fb44bd41431516087d3cab39415c63e97a9f))))
(b 103
(b 157
(b 171
(k 0x2576f94bfceb3b45cceb90a1e95a3a5e815ee687d1c5ecad554748594c5424a56f52d4a7aa695a6697a3a28eaf7284dcfe8dac65a924c0aab2b0ca2690a3edce2f39)
(b 179
(k 0x8aa1e5ec6d2f41d212850d3d45cdd649b021f9524e5ea5abb4272433f96a09c9fdaafd5ccf52a93d548a0c6cf54e656ff)
(k 0x475fa87b8c7e9ae18b0f0fd719db073d41fe2aff4ae8e6d46c1fb2fa3a365097a7d)))
(b 87
(k 0x25f0d3fd1147d0f0f77e9425a8df2d4c526cdc7b9c637d2e18d427d2724b93937dfe68a8a98a4288a36769d6639ea5a82aabc4f3ac8b50c5c3fdaa639ea5096b09)
(b 77
(k 0x17ad50f6618fe4798e6d2e4a92d4a32ae338df19d2e2d886189427d027e2a9cc754625cbd0619ca8d6b1546d4154f3d5ab09)
(k 0x1fb173f95e3ab541361adf2a427d17424b5518fa4784f98d8e7a85ec251b3344b99a5e8978dc5c19d2e1fd634cd2b5ad2322612af3f5aa0974594efd58dbe49))))
(b 171
(b 157
(k 0x24294b2c3552933672869eb5703dc768268a5e65a56719eb3f1478a9968e8fa489d295c3c45cfe87a3aa69225ce4275)
(k 0xcb53c1d3395a8ea829d68a9a31d334f515e10f8aa5cf62b9ea349d63a8396736353d3e58cf54856ad5))
(b 179
(k 0x9f9c9aaef055daab53292665bb4df4951101955e289bed57fa5c0ff3fb555e0d53fce56a5193ebd085578d2408f64f9263a9571d4f53a5dea1)
(b 83
(k 0xb543c4fe768794212197c1cfd4550f77d1c8e96a6f8bd37cb50cb8e96aa19d895c1cff435df57)
(k 0x314df43cb54ec23b3f43dc60f64f96b073fcfd1d58a50bbc578a2474ed31d9675a0a7a9be6881ed169728d2b31c45b7cf562888b550d0fd2ab8d053d56b57)))))))⟩,
⟨(b 175
(b 83
(b 169
(k 0x53426e4539d4d232a71d4bd5b355473fc1eca7ad853c666e83aba97cec2756a2447b20d963a92653d141cd692f6f2458aa3592628ecb2bc9329e6f31)
(b 99
(k 0x4349321d1d2644cbad1549c579265ac5c29cb5399263d90645a3acb)
(k 0x196a329ceb54c1baa3659f6196a2bed0d53537474db5ba22750a76591a5b8dd2dc554dd454996b1706da9d113c48339a4613186d5d7329d1120d3b47847c8c65a9d115a5baaf)))
(b 113
(b 79
(k 0x46e626b58d37123a2a3b8f04fc366288a735f145658a6829164c9ab2f236a7916779ab4709f8d91665877a0c93539ab17)
(k 0x414a9214131419268b8f661216ce48a7441506afa5e2893a991d6499964f9aa51d1b265370ab174ed3a8d))
(b 169
k0
(b 77
(k 0x10a52984753ec63e7653b2d113ac2348539a22af0b59cabaa3a4e8a8a39bc5957ca906a8b29d969d)
(b 99
(k 0x8521c8314591a76ae9063514e96aa691a9278a235f1d628afb29d96a99ab4713e4596a5794aa784797c831d4a2c8d1129ca5379ab17)
(k 0x2645390d294de5ea3d3b20c8515e75c4414e758b91e4d83abed32dd))))))
(b 191
(b 169
(k 0x2e45496e9321cb10d5469329f31c5a90e639fe3c9364f952434cb469943ed266a98e24b370de4c9aa4d3d45399420df649add3e7508365c9f23e62539da7a827df67aa72651358ea5)
(b 113
(k 0x16a65264cb27c27dca1c90a5ca342659668841bed17434e529cd54f9150fb84a2a86d152675)
(b 141
(k 0x3accc994e4f549d1527ccb)
(k 0x4358ea52a4a3146cb2d44a5caa4a1a2a52b0854f94e49a4e8e996e59d9327322e528ea95819472851d54e1d4995ca7609f46d253b265962141953e499464d89f42a341bd3e7510da2a3a8aa95ca8f))))
(b 103
(b 179
(b 169
(k 0x1853e6f31cbd3942373da7a4a9889c9bd319b994cd)
(k 0xde9b21d19494ed1dc8b272bfc449f129a4a720de85184591d4f51577f93e65579494986dd246f53a228f13e4d8ee3a90635852a784fc548b1d4f532853b6c989bcf5194833fcb29d))
(k 0xa7c351d50c4752d86a47370a2e3e3291a0e8ea2b2b04dd3f8f26c144ea5694a2a51ceb4352b23e5a1eafb435ba4e62223a9f13e9ba8f4f1ae0b09))
(b 207
(b 71
(b 179
(k 0x16a9d0f24f916689965b8f6438b41de8f4b487b7853d164e4193a24e8f21d05276aeaf031a3d5e549a27509f4e95e659724d89ebfd8e7896e8d)
(k 0x266dd3952d3ac1f73739553a2a741169f8ca5a8ec1465881cad4957972759ca7d8335d7094552b5244fbed3a235835155351c29e3ab298e468afaca8e6f0514e91ab53460b27))
(b 79
(b 179
(k 0x4144295249934dd0a74190a59234cd28a1a99a9d14e358aa259de7f9a2b7)
(k 0x8ccac9d4b5154755f0fb5b94e6eaa68685bd160b0946c550b951ccd4ea567288282c9c265ba81a1a07186d7c354e9fe8d84d828fb4156f37))
(k 0x86abd1ef93ad272dc314b2388524c866bae4e28a74dd0414784e9440c65b1bd1e4eabc9a668b24696f17)))
(b 169
k0
(b 87
(b 215
(b 179
(k 0x53a7c6321c6f1ace524cb709aab93a6e8dd55ccaaf13e2929f2d48b26cd12688211eaf2ae9f3299a5b8b424d4e4f93a5b9a2750414793a2bc9d0e49f329ba6696e8d)
(k 0x4546ea669693a4b66f0d0eb8e9ca516468aaa70946c4ed117d97242511729bb27))
(b 179
(k 0x5aa22a726cb127c0e6b553936468ea5c85ccde9b9064d1e4273734f9947d57a3c207275391a7d9624d8d63a926dd14eb7)
(k 0xcaafab9f688972a99d65b853cb5cb094ec3ecfa4785a93e88b94ca6e8eb27)))
(b 195
(k 0x8babc3ee4e46d0d989ea6a927a4a74a2a12b714586a628eb742be2e81a3a63cb41b72b3ae4f11)
(b 187
(k 0x8bc0d1b41cfb1f675927114548dae696a226ea565512d8ba1292a2a728acc5517a492b8899a759f66b)
(k 0x4252d455114751b4ac5526696a2a6896e499f68888aabcdd2748dadd114b4aa3029332cdb5752d2e66e96eef344d717))))))))),
(b 95
(b 141
(k 0x65a8c4993e3da751137cb119686aba7fa726f9029483a9448132e8b0f126819968e8f643972169546593e630df49a6cae99645849a04cb1be1a828873fd0527c6f53ad42c4e3335263a9968d)
(b 91
(k 0x76a4ccb1261699692a1e8f0eb7fa4a879da1d69b84cb440cff728ea7d817dbf430f5a1a57271fe7ad8d27110f5499de7297265adc668e6a293e7fa5e8798f051197f9f66a93e5e9da5c9973b)
(b 171
(b 184
(k 0x1d64da0d2d38d11)
(b 74
(k 0xeb37d03)
(b 79
k0
(b 41
(k 0xa7c14a9a46a3a576f3bc3f65a4e81ce2e0a88cfc2ec3d4e94e6585151ca532c116655a8c6758e63c8e6f35706f7f9964f9262749f29c4da4ccb9f90e445055289d4157763)
(k 0x4e52d2ed11414df1365aa06539d763)))))
(b 146
(k 0x6f53972bb23cdb204136514e89204131aa51e40a4c1269d54b2c3bcfd3d5274b5026a8fd5551e7f8f58889cbf4f93d4ff1bd3ab5)
(b 136
(k 0x434e66f204b727c0f537a3c725296a2d5021856e83a7693414cd2e41bc8b4a4552a49f288ca07255184811f4cd3d6ae9d1053da62a28378e475548f23289f17c8f1bd6aa7)
(b 116
(k 0x4fbfc22d3ab53ec871d4b91469482d4de29458aacb)
(b 156
(k 0x272d124c4ed4e669aa479e48732c16d0e358b56aa529c8aa4082d453277a9a26509fa6e0a2a8d6659262aeb54e840e6a93478b54098e6f)
(k 0x47d5d054453b1f44f926d514e379766a9734f91e232a73d5113556a79))))))))
(b 71
(b 149
(b 166
(k 0x1bd3b5fca738c21a8d2ee7694a8b2f3bc26e527194e9dcfc275c62751e5193e439293b5192d54f4f)
(k 0x9bc15110b1a75d682a5a11b2d77c252f3c427eb57eb8c29d5796882cb56a9399677a668a87ecb51532dc668a52ed))
(b 103
k0
(b 113
(k 0xb522c429963d9a29d0b46320c752a48124411641cfd3a4086fc0ca93aa5e48a7c4ed52116b52c49f4e9728d)
(b 199
(k 0x408c6a32c4a70ed3fd5e68a6ceb0ed23d5e0a4511645551d3a0d2288ae290fd4eb501f8ae7f8968f578d24e8ea68976a9)
(k 0x184512746932c4edfaa9abc1a64e4d857a34632a4ea68d7c5385da9d6a689feab9372f)))))
(b 113
(b 79
(k 0x24d0927c6344420c8b18c374faf413f4537d264291e4e853a7c989be31a4e3684b6c0a765c3cdf7da3a769fe7794631b740e59a549165893e8d)
(k 0x1163ea74811aa3ea3405a832d53a409963e8530fadd4bcf53b526126a927c9d469541ed4e47916588524188349822cd21ca751a3190285))
(b 83
(b 175
(b 141
(k 0x13afb24c94a8a77abc5790e49936a7)
(k 0xa701ed5d5e5a8a720ca2ed46ccb2040d29d5a8ea548ae4890e4d91ebd11e2ae8f57a467ea2246d3b0f5234ea0a13a8291ca953b6c96a228d9968285199657ebc690c6768d))
(b 79
(k 0x3acaf28c6311b5193aaf9ba554bc40a36a90fb519528d)
(k 0x7f926bb28ccb2c48f2a418c6f1e48121d5e4180de8f71abceb2053607331abcbb2048349828dcd574ecfcdd0a739a0675996479ba16a8f374a73ad5e58811cd2b526c1d1553a85)))
(b 175
k0
(b 125
(b 103
(k 0x26ce3136828aa3190247a0c26d0e3a906222831add6bd36c21d11479d63590207635984831dd3a8d)
(k 0x2e51a9b20424d765e9026e91e7529c09346c45765c9620934194420dfeaf8a22fa353a6d91e409ba85))
(b 103
(k 0x836ac14165065397a46a743fcb6769fa82a128887f98d063557a1a441445053fd1a8f)
(k 0x4bc69047abe7e792f486a2282a349d0795495e4793a13a47abcb2208a2a74414b56f4151a750ff4d96a4f9da234af27ca7478e33fd7f0a28d1353a85))))))))⟩⟩,
⟨⟨(b 99
(b 116
(k 0x834450222f39525590bf40c44df370e515d3626d594448f379963b8fa0a295c2740dcc65a3e8b87243d1579a166f1f50729065cc50672a22125318fa0ecd015b2cde5a946aea0e99)
(b 102
(k 0x5ae22a9a8a8b20c4adf68f8fe9907946a224ca9c7fa72a4a4a23d49889f6f5216aba664c9fe49a226294a0be8d32d3324ca53fe3ecd)
(b 81
(k 0x42ce153c29d8799bcd114941ed4e5a8fa66c9c56a824c94a5aa662670d728a09750b4a473574ff3954e66c7c8888d3fc5d1ccb5539064994b17)
(b 74
(k 0x37c44a945c17f31524a937a4cc317cb706f5496e8f07fcceb217e8305fccc92309bc7f23cdd5288546932a7)
(k 0x934dc14d26658fe56c34993d4cd0ad8f91e669e6831115656a4187b24d6e5299a14abf204f347d4f17)))))
(b 117
(b 179
(b 104
(k 0xd64d911418f6af2d46f082618ba7c96e9320a0cb378896e4595a61a941bd4a15e83194331bc888de6b168b3a6e83144651bcfa1b7112e9f23e4f281)
(b 103
(k 0x45a0ac72dc9320cad30cbd0832aa5686a5223427a0c9322c2049e2e89261a7e499be6f11)
(k 0x20cb7469ea9198ead0795784466e9ca92af3e9264291a7ca6c20d111ac933e96ea32469ba225b9ea63916a1)))
(b 163
(k 0x435393fcfb43d1d2f52541c569f65ea5a1bcbd17c40e66a7a4a045395a5eb0c81a4a9b9ea8694f05)
(b 187
(k 0x2bc8324c7522c24d42419166d1544454e5a9a26ea140da709e42d539525697a2aa048d053b75115792b5197a92888a8ca7475252b66e7d)
(k 0x88c8c6d0bd28cfa16e994a51a53c3d3308386853abca32f44cd065ea962228c811b44a4d65197aa52148894668a52539f49ca927da525ba361f37))))
(b 105
(b 187
(k 0x3797a3f95a4990729047c2d1132bd4a31296890651a2263a2c23c42cbaa0a4cf2445291b44ae22818866f285a26d8419b48517424c9a26c732e8fa791fd5ea7)
(k 0x56ccc2b54f1f444f54ad0f10f798794ac812b63e6e9f44ce1a9282154e9d932798f8a714ea9a64c712656f9))
(b 141
(b 187
(k 0x88a346b085a153332d4e3e9e45d494498cba9d3920d1f1f51aa32f44790a2095a2a888bd4a74a4faaf)
(k 0x519f455cba4289eabcad28d1146c7d3f0ba5e95e51cdc26ead28ccd434ba1397da2ca1334a354cafa7886a3ca1252ad334a306b94aa617a5a14d999e62287a9d0b17))
(b 159
(b 188
(k 0x1170b5c5d02a726d1f4ecbd0f28fa7629e9d974853952740986ad2dc4ee1a5ba0e8aa4e22a5d49d862843fe6e46a3d2722a7fa9d0aaf)
(k 0x11f9c9f67d4951d41d150fb8ba3a83a2c0d7498a9f68ea0ea70815094e6191a528a4c5d3945892a2f393ed5b0d))
(b 183
(b 81
(b 104
(k 0x102e14452b4144093212485468a0c2ce52ed5c2154117be4505066d9ea94a9a2836f4a62327252a7ac66693d85a5717)
(k 0x10d264498175eb173e5271f51e4dabc72a947aa222b9265e9964ca8c4a5fe8b9d68a8e186a0ead))
(k 0x27ad153d9a85a9c2aa8c4a62ead03f10e529ea929c817526a799d1e2a830d07730ff41a9c7b41d5aaf))
k0)))))),
(b 141
(b 95
(k 0x10f2e4cb11aa7196908fe4991646487574ff53898972635349fb2c488ff3937e1ab5)
(k 0x156724d886cad098fa4ea391a0c79ca42fd4652b87abcbd075878aa4296a46a1a10a8f1d44ae3e46847c361e7d5784850ab552d1d1fc9ea1e3f9d54eb7))
(b 113
(b 91
(b 171
(k 0x1d49f30d3924493254b1115485194a54e853d410abb5391e7aa72af)
(k 0xa4c35193b4cd4a4b127cf5355392f51b08fabcce1aaafa7a1a27ca79e9520a78fad4858c823d5f2927c954ed1937cf595bfc8b))
(b 136
(k 0x55478ca42abcb92a4950a93a8fa3295e4a90a05198c347587a4c3a90a848caa7)
(k 0x27c548aa2966fd5e5633ca41fd3e54ce454c6418e527592a68926429960aa9f18ccb9ca330943c29dd67f9963d4913ac42a4c953291e54bb44595240922518155968b4f9d6bd)))
(b 71
(b 171
(k 0x1ea96a72b50a77592696aecc31d672986a513955d6a4f9629123432e7e9c8b1ca53961a6e9985cdd69fb956b42d7f294b1d3e5a958b7a53732c6a39ab0b8faa6af)
(b 166
(b 109
(k 0x52cdc7913f96cf51911e909da85a6e8c9ea6ad3cfd4ac60e7290ab276a331f)
(k 0x8cc7c9f2f475936a523e6199ea7244a30e34a99e8c94a23267488a71c653a5539294f2b506ac7c863ca568c9ca27d861da8c98d392ee76a9))
(b 156
(k 0x8f91a52a3248a5ab52c40aab59da32a92ec23f0b9fa2a7c9ea7e9d69ca5aaf)
(b 146
(k 0x48536bb127a49963953f31e727aad4c308f24d6ac9936619466a98ea910b989e686a6e2628f3969e53e3263a56af)
(k 0x6aa550746d0b086ced524f9be429365194e47c2ff0d47a5a475635fe3f0b41d5e52b6cc3)))))
(b 95
(b 171
(k 0x1ea2f3ca5ab51762eca529cb10b2b526cf31f)
(b 81
(k 0x23d6adb0cb47d6a478e663a7a6ab8c24e2a659ea1eb0b5a9d6ed053dea8f5a8e66a9d69e8172f540ad4a72a4bd2ee3eff)
(k 0x7ea0410a518cf6b40952511cc5e99e3981bd6a5eaa49127c69478b91399ea567fa1a7aad49f2c5035723239916a78d2959520c2a94784d8ceb927c256e32a8ceb52c5028d)))
(b 125
(b 91
(k 0x1368f29c53c935794e8528c811ca408a76199ea51198597a76890a72ab9ea8aa53734cd4b29e121594655e83252b1a9dff1f)
(k 0x2149b1464994e4d8da3e8ea08f71a127f8ea232ff4263e9b3ac853cabcb12f430e12409d6a5))
(b 83
(b 183
(k 0x2a5ff572ece32f48114412b41abca71e5597f9528d02bdcd5f09)
(k 0x212af2f479234468a4b6c4d95339484ed79a7e8c90b3b01e9daaf2f61e067ababca92f5e63aa040ed79aa4ff424855a8798f4674ad6b2e6798ce8d4641ff3b799e428f579fc255e3a97a8f))
(k 0x11f2f4f94342bcf2959524b53f53d1f8582728f43cb4b586b8c21d3b9ca32539573b5294651e20ca72a49f2f586ff0469655eab92252846ae6af52c612952b8f976252ff4e4bb2f58709)))))))⟩,
⟨(b 187
(b 116
(k 0xcb45bbcb513ad5335052e49f1b665a0a759024f96a99)
(b 121
(k 0x24cd527c9d3eccb2c445a8ca992610321514794ea7696a22b5)
(b 146
(k 0x94a5a47996b931c9d0b94785c8e52b3b93f328144e2654e93683ad511)
(k 0x18f0d26529176419325a93b093540e48d1e49d1bd055a8e663a526a99e0aab91bca923532ed3342e4458f28293676a0ea75a9ea6599e66a52db))))
(b 171
(b 157
(k 0x16acb434eb0a72e67f2d10375a5a9496351c4d17b58e9ea39d64216ecb2e4a72667f1f)
(k 0x1212e4fb2d432df2969d6455454b53f29cbb4cc744ca8e8e94e4993643487264f55a87aad4bd264a775b543153a46a6a869d64f9965197a4c8485ea9d2644feb28ca9e83c356adf))
(b 191
(b 142
(k 0x3eccf3ad3f414d505ad851953e1a3f4ff6aa0a21ac5375051055ad3dea2916a6d97a2227146984cd06ec349332d6a7d9d65d815c6fb0beccb5e99e99)
(b 132
(k 0x75adc8731416eff95827d6e96bfdd6bb14e75c542d58af5)
(k 0xdd32d0d0edb0c147694e6588cb6ccb57505869ff3b20a7f93276997453d47f93e2435d414f55a82ba43294b54527cf51bc53912b54cb1ccd)))
(b 183
(b 211
(k 0xff514f53b4196ed879d682c740e2ff3ad764c9ead50cf7a90d4a5fe8c9b66597adf1c6869d67f98a1b6b92a4ed3acff314949b65e98a799f8f536c81bfc94a327ab159eef)
(b 141
(k 0x4a5feb937cb129c5c9c6485054652b53916869eab5)
(b 121
(k 0x7f9156b0d4a44919c7b4c51d38ca30cb719d6869fe7abbc7fa9e7a8adbfd3a76a32d5)
(b 91
(k 0x485c67fa0a7aad47fb7c7aa9a929d68883fb1dfe9912d48519718eb33c677f9daef)
(k 0x1c72d3fd054fceb4ac28eff77a8a989be1c7453b4f55a9e50f071cb4eaa9aba5aa56c3854bbc859fa0a1dab5354ff3bcf5434a20b577b8cdf2f4f37f)))))
(b 175
(b 141
(k 0x145129dad48b076b2d6ae34a45bb7c1d4cb5b93b4a5454c572538768356a99)
(k 0x82d4d32bd29cef36c102995e9c61c71d37cd53bc7192b888bd82a64a36b2524c8ef32dc66a9be23a994a4df3557b57082a9d6a6f888ced4f4c99e33dde8d1be71a62949de16a9d2ddaac5))
(b 207
(k 0x95c140996d9c7498edacff09d8853ac50b54ea0a32d054863a31cd595d5c2663a4c454d964cc854537cff4956a669eadd)
(k 0x1bb0d4c4586620cb6ead51d909db3b3ed2308ed5d674ca5a9d98a7e93a2641333190a3ab56e879374bd4ecdb316573f))))))),
⟨(b 167
(b 160
(k 0xb33f446d459aab4c927d2509364a9260ad44552d4d57538a4a1159aa8a7de3d7554d2b49506a3)
(b 175
(b 116
(k 0x2645195285154970654190a3592e2d63944d1b0ef2b394e2a50417c9229d12e22d3a9da56489321c53e7d)
(k 0x12b929fa65324a3031e4b194750e7d8b5649a27740c1953a548e24292264854c64fb3b0a35fb840fa9727c5b1eda263a4a418d627d9224a712a54729))
(b 163
(k 0x46e3a86af52b143116328fa1a9d8fa4ea3b5f119a1a4a95a36591254f95a518fa5e838af53f174611f54b3711b4e94656b34afac68d835c651d47d255e99a46d31455253ee76a9)
(b 164
k0
(b 178
(k 0x1711dcc93f4a314c2b4a36da064b9825a9533b4c43593a5198256b344f95a6f835ab47f27c836888336c9751a4b29)
(k 0x26a319fd7a45c651d36d4140cad25ca3025e7ed128e522f4d1595413852d474df33606359fa9aa4a4ecbf2a4a52b4b51524e9324596a4faf6331b))))))
(b 164
(b 175
(k 0xa89f2a327c2ba575193e15d923dc8c7d045a0d7a5692b20d6b4e42671e4b8c73551b841ad3e7e9265288b4dcfd4252b47d46548519d48528a8b5e8fae5)
(k 0xfd146669cb33051b04a584bd4b327c3957a598fa26ebf2cc8b2b44de26a3708a32b4bd66992f9))
(b 149
(b 163
(k 0x13b51c3ccd2d4fd0e390a629a99a7e859d64b528e831505eaa6367091a3e94a599927e99b0305eaa53266966458bd2256a63c6425cf25291946d6b53d33568a52cccd51a4a649fb1d)
(k 0xcd56c850343d1d22a117151ed1d5697a4fca4e3))
(b 143
(k 0xbf43c37a36a0a6641a32ad2cc49494a569aa0c6b848e24a444cd53b87a8c232ad27cbd2d4a34fd2b97859a5cbf28cbd8e84bacc25d7a49916a531c8d2d40da897a99a59a8e6af9)
(k 0x9f2250f18289a1ef53341169d5a99a8e906a397a388faf9))))),
(b 175
(b 158
(b 100
(k 0x419c4bd4e44715c7712c319065ec749316c6b0913592e3bb1c25d3264877d5d393256649602232b32b5c67b)
(b 82
(k 0x7ea74832cc534b31984ac4b3971a02ad0484a74d2ad320ef5759a0297)
(k 0x574e8667a90a469cc2b93a832cc811ac63046d150635932ad294495390cc8d3395a96871c842048b395aa4c86a5aa2a562574514e4223a455167297)))
(b 165
(k 0x272990999f8f6fb2949d2ac9c84c94a97215ca4993e55ca55f3d497a76559263d9ea4f8a8c353f27d5d4b5151ee52e30a8a2d4a4f9025595a4889715d2d36c7b2b50a4752d4a42daa32f4953b01)
(b 116
(k 0x79a2ce50155332b24506132831c47d2352e4289f4746323516fb27614a772749f6ea66a9897729313ed294965701)
(k 0x95bd44b95a9586fca5394c51680bed1912b80c94ef53c499c67796a4fa3a8185593f4b4ec5855694a4b2b809e6c9))))
(b 157
(k 0x4ba940fb0d4b90a52af46b45495a46c90ad8aa7e55a564fa5e2649f2963a89bf40f6993d6127ea424fc9f3d4cd2ce0614b234252b47c8f98e9f0634b93e4992b3287d48cfe1af1)
(b 160
(b 165
(k 0x2b480a5a8b214ab4949287bb052596a4ca520c86b6c2476d8094a9f)
(k 0x919b68aa263c92b3dd191e5c6a6ccc3593e4198e5ac944acf78ca2a819c67d91679b244ace641a263592f47c464e7011231349859c4cf747c48b1d3ef1))
(b 158
k0
(b 142
(k 0x121474a5494f327e21afd47cc13349d2ce6664bec40d154cd2e5a92612f2d1ad165995af7156459b664a4a156c927e6dbf4ad8a97a2065ea5cad24c91204c94a46b4966701)
(k 0xa795a7b92e89a126b20d2107b4e9224294a13f94c04f74ed374ad2e03dca5329790a1afd24cbd))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x68040102000000000000000000000000000000, 0x40000000000000000000000000020804821a00d0000000000000000000000000000000) ∧
ClosedState 279 (0x48040112000000000000000000000000000000, 0x40000000000000000000000000020004823a00c0020000000000000000000000000000)) ∧
(ClosedState 279 (0x42840100010000000000000000000000000000, 0x40000000000000000000000000008000881a00c2a00820000000000000000000000000) ∧
ClosedState 279 (0x2800048040102000000000000000000000000000000, 0x40000000000000000000000000000000821a00c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x8000000042040100080000000000000000000000000000, 0x40000000000000000000000008008000889a80c8800800000000000000000000000000) ∧
ClosedState 279 (0x42048100200000000000000000000000000000, 0x40000000000000000000000000008000889a00c0810800000000000000000000000000)) ∧
(ClosedState 279 (0x80068040102000000000000000000000000000000, 0x40000000000000000000000000020004821a00d0000000000000000000000000000000) ∧
ClosedState 279 (0x80042040100000000800000000000000000000000, 0x40000000000000000000000000008080889a80c8880800000000000000000000000000)))) ∧
(((ClosedState 279 (0x20042840100200000000000000000000000000000, 0x40000000000000000000000000008000881a00c0800800000000000000000000000000) ∧
ClosedState 279 (0x800000042040100a00000000000000000000000000000, 0x40000000000000000000000800008000885a00c4010800000000000000000000000000)) ∧
(ClosedState 279 (0x42040108020000000000000000000000000000, 0x40000000000000000000000008208200a89a80e0800800000000000000000000000000) ∧
ClosedState 279 (0x2000048840102000000000000000000000000000000, 0x40000000000000000000000000008000821a00c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x80000000042040100a00000000000000000000000000000, 0x40000000000000000000000000008000885a00c4010800000000000000000000000000) ∧
ClosedState 279 (0x42040100000000000000000000000000000000, 0x40000000000000000000000000008880889a80c8a80800000000000000000000000000)) ∧
(ClosedState 279 (0x100000448040102000000000000000000000000000000, 0x40000000000000000000000000020000821a00c0000000000000000000000000000000) ∧
(ClosedState 279 (0x800000042040108000000008000000000000000000000, 0x40000000000000000000000000008220889a80c0a00800000000000000000000000000) ∧
ClosedState 279 (0x42040128000000000000000000000000000000, 0x40000000000000000000000008208200a89a80c0800800000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 157
(b 174
(b 113
(k 0x4e47925c7f1ac2355a5296abd3244e5920a6c3e5690a3b394c51f78a2a9f)
(b 183
(b 71
(k 0x2949f099a6a42b9a6ea0942b50fe4993e13ebd26c933c890c0c6b458b9c855f16a35dac938caa436e526fa2a4fa421269f1acbd0936d91a4fb4672ad)
(k 0x112b52c45aa7c9336c9925c2f4f24f8d63fa920d67d8caa45e83ead4c94f92627d4a1295e9e4afc64d51ad4954868ca46b48446de25ece55a57))
(k 0xb52a51a5dc3c5a93649a828532446d924392e6dacc2868e0bd91aa4a1a78bd8793e3256617aa3a36a52cc5a97a94a8e3264e4fa76504bd8dd3c9ac3ccb2d)))
(b 168
(b 116
(k 0x14d8da76116651fc9996ad5452dc429163f9464c94a5bb6cc3)
(b 123
(k 0x1bcf2c34dcb71295493e8c848652a98d832ad66f1f)
(k 0x2d4970ea4282656b193994a5993e36c4f0fc5f2d4931fc9f454ca4652136c9f1fd6ea330c549425296e599625192e61a92264b730d3b524b311f90ce53ef1)))
(b 171
(k 0x126d59aa3aa0bc5290b53e97a1e2b58fa8215cdb1ecb32ec935b9a3194545b85192e6d96ab714ac3a097721)
(k 0x3596f1f575295042571f51849ad4bd27c9711f9ca9ab0a5a6189fa4c85514744e53e5481ad8ea52d65aa491b16b4d8f8909268b28cb35bc65e30f))))
(b 142
(b 165
(b 184
(k 0x1511bc891122ba3aad4b4284adb89463e888d2537374ec968de56aa2a4a3a9ca830d0a99790a9f94625efb5bb342849b888ca5495a528f60f69722cb5284a52b56ed5)
(b 176
(b 199
(k 0x1bd36a6abe2ec654dd7a3fa647d0935b94654b345d90a3a8bb5496e2ecb728c96a94a95ec042dd46529525a936d5)
(b 175
(k 0x13b494f49907db5cdd39065baa9a3db5489)
(k 0x16f4053710184a769b8b7296ae0fea1c052f4dd4d4ec9da5e9ba730db7cb46a90a21abd28d37328934bc755bc854dd763d844c354a1d4a51ec2b25d29aed655260333)))
(b 174
(k 0x9d3ed49375252dd03475155654113a5ba2a9da4f5101ce929d5e942529164992e81b6c25d354bcc79ca06459372d)
(k 0x2c33d40d3948c545f687a726aa929383fc0d3996c7509056add2d4ee728089bb6cb52c4891ae9315))))
(b 164
(b 193
(b 199
(k 0x9958946b2851c04f724ccb114ec52a3edd2b497042c3c6d51901498a6c451947521459114852eb7)
(k 0x11151d353d4e487a024095a3da3f75042adc572061e8082ba14992948988894a5e45a223d90f0f4053b6302757af78686acad0d55e3e6496604dc34a32b92e3dc460351))
(b 123
(k 0x94c855258a731f)
(b 116
(k 0x275194246aa7f110414e9125b90a1bb01274894acd20a38fa64a92dc859f8abd6d371953b434b70a6ca63e8896f2b4051b0f)
(k 0x355195744fd6e8889d1951f4ad1a0c0bce528cd3511525612b894ac28c95c97aec3c5361f21))))
(b 167
(b 181
(b 180
(k 0x14f4dc452d5854550494ac6a797a43a8292d2428cbd94a3ea0d743746b4b6c25bd3b44451cb6f2a4842dbd8710475234b31293991ac9b1a3f35)
(k 0x4d9e607491360ba3fcf46048d9e92e4ea3e95cd57a1629926cc9234a12d69aaf4b9a564ea8e9249c45252b4222c92cd36499420c988a4c8b1fd52929115185b53dcc9ad495e8814755b29))
(b 190
(b 116
(k 0x1e49d42549077bab5a31843cd4d610b4b1cc631e4874dc6525504970398edb33f92e12e509fc8728e6a214972ec9d14d7921cd60d6468eb7315c871fc15cfe4baed3711)
(k 0x28c86821d364bd3c4da8d251254cf5b593fa6b111374950409b9aa8e2292b544cc6f86a86238fe1fd4684b12639866dca41a2438ff114d888cd46b4a57136d4663a4b19))
(b 178
(k 0x4652910749222949bac913f6ea22d1276a496a6a92e56a53411623f89dca52686ae24bc9488a7e94929525b733)
(b 193
(k 0x4eaf4936d8fe459366a92f0d11d3cc0c9497a278c2acb51294a321c1ad4a499323ccfee64b8b73d89e9fd35434974ad491635eaca94a757711)
(k 0x9ec954f36c1babdb7a4a29f3588c651d40c4d8a92757a5996e6191656859623995754729)))))
(b 180
k0
(b 161
(b 176
(k 0x292a312951a1a0ff370979ba470d5ecb52502bb554698a92549263d94b270fe278f69ca926a97a17e4ed253f57cb34b66333037a1c95a8ce1a4926869a29ca5212e75384a90aa852757b1b)
(k 0xff2d2750901dea2bd2d53a429165f9665682c66d4eaf5b6292bd594b32b423e9d5e95b4140e361a29b25c215365490e4c94a4b96ebd96c3527282359269483fca4d55195a2b5a315))
(k 0x242a315b1d2dc908d7292f44d82f4aead2d4a58f939505291aa9ca533321c9aa7206141b6e664cd1f4be36bd4e8a8ccd6f0d))))))
(b 164
k0
(b 136
(b 165
(b 184
(b 188
(k 0x264635ba5a972a48322c9309d1ed6e5fa5a429169f16e27a8c4753273888d64a6518ae49824e7d6e8d53b474aaa8c9c932b73dabaad)
(k 0x51c749b4fd5f48c1368b5a92e5b9462ab11474a356cdca6a728e88eced494b4b72d53f0d))
(b 178
(b 188
(k 0x5f96e45a7c4356e96ae29720c524f61f5391d4a53590686916ad)
(k 0x4dd6e9dd0422d413f8be3792f5940d0d27cac8d688a76282b586a3b390995a9464e89d404992950d4dc6b2fd3e0f6e32950d4055b49))
(b 175
(k 0x96d253940c9ca6ecc97aa48a4aec7580c44476769689d27cb5a4a9a8185acee730d08e9ed5a5e93e4b91613aad2a4a52f48b27e1a16ead28d2729)
(k 0x18509b379323f8fa9bd250909f9daca6ea5a2f49f2b69212edd22cad16d3592645a76530d))))
(b 167
(b 178
(k 0x11f9da96ad2c42cc97358ff2521cac82dd5b2947d114c4d643a6ea4ccc14a6b2755a4b976d115d8ca521549d2069230b195255d5644a6929f0823a93a32ab4d62049d2dcfea3)
(b 175
(k 0x94a66bb1254f8a2a2d258ca1cad0ad8c9764db44b716f8ca3a88a4aa30ca4f9465b8ea252dd4454a4b5354941cd763a8ef0d4a53abd)
(k 0x3aab4b2ae8e232942529663edcc3a96a5890e3e93a59810a51d95ce4dc66ba8113a3a8fa52a5a5bd5d4b5352cc7d2ca6ea96328fd2c4b536a49424f95a283194953340d29284834e92ebb)))
(b 161
(b 178
(k 0x1622649f2c51947d4922cbf35ccc0d68156b449488ca74b747cd623e853fae23cc9d294b747e92a3)
(k 0x11694a66b784ce14a19ba923e95311149548fe4e47f5ea6609f2c69e873444294f4bd474e51f4eaf61a94a3a5244dd0a4e952bd4b49316fa8a3aa6a5aaaa8e231b))
(b 168
k0
(b 176
(k 0x93c953924e8dab4b5455290a4c55215693693893ab652a3142879524e94652a7e2149d22ca30594e9425494a3ca6b6f43636bd)
(k 0x147294851f344bd133569ce3993e9497a0cead27d492d4a0a5e91a1e94a728faf53b0d))))))
(b 175
(b 167
(k 0x9f86cc45ea765d8b7a6d3a3ec64a32b51d3029689b2b4bd25dba518831f51b2ed0d176972f53b2904ddd632378c0d955a6057b11)
(b 158
(k 0x86a748b4454930c9711973a1a5ea923da7c14d8f8f645d151d9091b88a32ad)
(k 0x2f52d4749f0a35690a3ecdc9cc345f8a62b49f4b48b8e89b27c8ea22ad3d84ea65472914a37a3e5691d4e48b4e88daf44e636ad88946f3)))
(b 181
(b 167
(k 0xb4cc4e715c7f2b51527c127312b62a61946a5aba07f351ad5d5d97b291363f8d651a5a5697a03fba932a922296aecad4566a1369d2b4814b4a347ebb19)
(k 0x2251156a325bd3947d115ec348f89f2b69226c4e84ecd5391ae62bd24d1d28c2de898ea8651a2aad88bcd2911d9ca5223a86926ad28e2261bdce7))
(b 167
(k 0x9d2a47f06f4e9021fca42755252a5c498fea30329a49d94a768fa8246a32ad041ca5ba96a3a92a3e9f)
(k 0x11144ab4a925ca327c4ee725193e8ea5aa4854512ad28e2214d2d28d5f0ca9f1465694a4fcfe52fd39c0d71127cca0faad22c9728d02f7)))))))),
(b 99
(b 161
(b 163
(b 125
(k 0x202932b4c12a4b317414d0e4b93246506bd05f92895b04b2309f6a3)
(k 0x918daab164a9304435e25196680a6261055c35e260a025ecac78882918b3404b21cc8754a571b02f4a322a265e51c552c8fa55a36059a4c8d665485e9dcab1565196602bf))
(b 160
(k 0xa6569164f896ad48b6394a2363341bf41de369688daac81498de5690618e5b4fbc4157194b60695a128f9f647d1b92a2a22aa3a4a48d251f3ed06a3)
(b 158
k0
(b 142
(k 0x41a3a6d9f68709ca9299a831541a3e559f692a8c1b68da0d2d4061a849f651af42668331e1a25f03474f38da02fd)
(k 0x20c8b1f519041c35014757a549563d923518abc752d7ec6c28cad41916609524b95715)))))
(b 167
(b 181
(b 107
(k 0x78a4a9331cad27c972f47f1ec1ec7331e32870597c8ea208d211d0294a8266a8c11d262a8a65690a3e8e64389491c7b21cb65e83dc0d2ed1)
(k 0x7ebd5494551d4c4d114941a3263a62819033448121d253ecec638b22992e2ca7d4ad3525da231d47290594b95256946cd049418bade5034c51d4b535525292069dd04ca4b89d9147727d23524fabd))
(b 165
(k 0xf54951d4b420db692aaf152c20fc91082c1a7655329570f)
(k 0x12f25434bd23e47d577a97a3a8ba528fa9fa6648898a4a7d29533879254c42eb34972f5f3230a3559a26fa6617a512aca4b352d7c9021e3194c5294cca33461f2b)))
(b 158
(b 181
(b 125
(k 0x107034268a569fa8e8f6d128c4351d506faf9)
(k 0x21ef540cbd4640fb3b87a9e52a7e2ed1940d233f42d6770f97a242c9027e84fc0cf93d4a9183b28830f9783ac34853cd3f43cf99189327c7721c7b2043d88240aae5fc3e76ab))
(b 175
(k 0x1534e6565acec5f85ad15224b8f640895ab448ad49727cbd3ec8cc18652d4872047b9da961ec7d47cf53e646ab)
(k 0x7d334ab2a24fa5afd0305770d4647d21aab48e5606660c350901cd6b39869eaab48dfa23f090ab8c95b2b25c3050d9cbf59af9)))
(b 164
(k 0x12b0794ae665ea76f93d4ab43c156a387aae93a4224b3b55d2b22cbd7cc8c2ae1e9caca41a8e91982fd)
(k 0x21a3c97a17b2f51e366092191be4f502f59b39495f27aa2a91902041cee1a6dbe4f509da2caa3dc548160843a1f0d24c7b45556fd)))))
(b 85
(b 167
(b 181
(b 204
(k 0x94956fd048c8e3b8beab4993e35906c90beb7e3287129c499a232db2b5154d51d14d2510556638752fd06a3)
(k 0x3455d454f3594f140d3149428ce58cb12c79e28ea0698a82594f55053195cb53f2322cd672a5292b58f4d55d495ca788aea8d41454a2c65353c5259f9eb3b))
(b 175
(k 0xc94cd434ac949fa72a5725055b6e467e9cb2d0c9559465995a28ce3729533b)
(b 160
(k 0x8d4b52522c4b5fa9291ab531cdb20c0d6f1719066dab448e9295a7c91a3e7b94992a76a3)
(k 0x28e332d3dd0d494157416d92936c4b9525193ee51565694668cfe769888b28c6b05345b6ce34965a2b4559927e8a6db38d254ce9315))))
(b 161
(b 178
(k 0x1c32b30428c773f1c4e51392ada24e546aca4b1f060aa4b5458d6559663954692cb46f93e156db49413d7e835196b49)
(k 0x1a243c351d3f5270ab3f61a36d468fa32928d678851afcad154e1282a4acce53cda31b3ec16a51c0e9292856bf4b355cf186a2615af128e3ef5))
(b 165
(k 0x13b56952e512d8ab0487aad1b)
(b 164
(k 0xa33cd2314691895aace1146e59dc3d25)
(k 0x21f2309aa8d03485194cd15434ad27d2d4edc26698279bd48f8ab44c59a3e7ac3636959e6728894acc904ee42ad2a4fa599254e47b46d57231948d96a2327d5490a5d946233331f566e587982f1)))))
(b 183
(b 71
(b 149
(b 105
(k 0xa7c0cad3ec8b4644f8863f862469f61f6bd5051d4b4d146d1656d341538dc3de2799f61c67922ca32b5f321)
(k 0x40d165a94abd09987a068da0213781af4fb485163ca8c4dcf7406328ea7294a42788f97d9534d53b474fb4a61ead))
(b 181
(k 0x334f33be1ae34a50302b5770d978ab3e59a87bc4335562324322d52f72560c3534acab5d99a519e62a7193cd315254f2b55301)
(k 0x146c10c12ad3f9d95a132ad21c8b2359af750c8a83c55b0d1e2cd455f26f9e63e4ad28cab80cad0f10d4ae76b5a3a15271cfd9a79a5244a5e27e95aac4fe1aa9225eeef)))
(b 78
(b 107
(b 157
(k 0x86bdcbd25ca31e509085448ea0799ddcd0f424979f90f25e56f1)
(k 0x12b37d03484435e30f44c9585a219e220251334611e5099d9c687a4a42be4818549c5ee9aa12176611d6023c9e643c611d4f34ade31b))
(k 0x4fa2ce13347d3049325c335f260912779ee36a1e7aa8cbb1823e838bc47d3dd018c87d3e513434c13c92e203194752140c1ae3281b9516a9))
(k 0x23a9f31a146d1fc992ec8b304b50e3464d67d93e4694d6883d8d739464f578ab41acfa608e24c8fe66835d351643aa44297a0828d214d6215061ee99404cd3d4a938887c647ca1efb3d52540d12a3)))
(b 190
(b 71
(b 167
(b 181
(k 0x37ceb574cd6b51d4f4944a4522cad666ae6b1acb674ec5196a2f54aa186b28cbd54b9459632a3ad6a0cac30f6515632b1976818a324ca5324872fd5753)
(k 0x54df25f90d4967ef750c43e869fa1a6da4a8ebf443e62818a527ca928e2a5ea4a27f4358d252f50f36ce38cb940ab7bbe6321e2b2c661f2b))
(b 161
(k 0xa94753b3c53749cfd3d5254ac0b372a3753575494942ae9f2b7cc653f2b22fa3a71a5638835a94a928dcb151b638b66d69c627c9322eb221d8f0d)
(b 165
(k 0x44cbccd18255cec43d5666bc4485f23352938d378a899294bd4ee1ee5)
(k 0x1191334c94a71b94ab344f543406128c85a9b84ab3c636434f143d1d9591d4e52115264817a8bb09548da1e548f34d51c0d254ac17b5997a3a8d83e98e5a932332f69a92c65caf9))))
(b 167
(k 0x25ce28b2d4932fcbb2f4475665e8fa9890a5d8d69f1d45e90f2fc9130485388eaa311b988865fa527a8d6494e358c5e9ee719ae32a911b8c851cad495049f21d31929be2367ca34875e87cc0d2eab)
(b 161
(k 0x8d0757a96a5e982a31f4df0fa3aa1a8c9827caa44369e5fa12959827099217f0d4ad094651b7caac22e0617f3722c45aa49748ccd7c9eab3)
(b 158
(k 0xa6ad492a8ca927cd10ab8984bb34f584897c6ccd4ae32f91219197a9d8a32d484a32b3515ca7193b46d234ad570f)
(k 0x212a327cb51978997e95891a7c934acb511b81a3295a8dc246d1d17a505464f96b0349428e9a9297b1938dcaf9093558d63b912fd)))))
(b 107
(b 163
(k 0x7ba029ac0d2513f54e731d044bc52e49a024396b0d10d78a9f2103c672972349f869ea84a3b2b)
(k 0x309e21851937d25809131b04363295bc67e7e90d46d2984bbc11aa33084a429125abd41f67ea992e46939324e34488cbc4e33d6570f))
(b 105
(k 0x2327d3041961aa797e60bdcfd43c1e52353d1d484fd2fd191f606262f91f61ee5236459eaa7a4a03ed4d3fbcc6e326092f01)
(b 102
(k 0x23666a348511943ce22c8ca428f73e51343d12b33041861e489827ca4a7a90b01)
(k 0x225e30940d0107181a2c6b17e808bd1035ea15ca3d9227b82fe028d214f13bcf50f9728f5466023cacce20c2711ece53bd2b3ea7cb5))))))))⟩,
⟨(b 116
(b 129
(b 97
(k 0x75a3c8ca3a8da5e75c151309d8d8ca36bf4216659aa5eb5a4672be446d3a4d8c68cc0c1fd924e936ff)
(k 0x9f28c8122cfd1c47491e489b23f8e9468caaf1b40e2f93fcfaa9846be4ff6aaa4889f2828de7f9114c51d74838ce488bfced575aa2470b13b88a47054d4e53f6369d))
(b 109
(b 99
(k 0x38b448ea6e6a9fc672049f21ce30436a8faae9d6719fe9b07ba12596a8fa07e289f4cb414d5389cc99)
(k 0x4745b38cc6952349903f995c6469d29389516c713ea2239aa42345316cde3f9624389a0ae5d1948135cb114c993e874c9cd9234d5194e691))
(b 123
(b 99
(k 0x1cb3742d631252338c8b1f4a94ed4f1a445dfe79a72222f348e0a7ea0432dee7e9e67f9d67110b32dee7fa7e9a9d699)
(k 0x1b6229b047c9cae76a0645a327fb94205e681a22399fe759fc4892a40a32414814c91ecb))
(k 0x46d027f1e6469f28ba4ea922ce511b79a067c846e731d4c511829fe9d32c194a9459ae3981cdca9b1fc445e6d722ccb489053fcfd42ca922258a64516068891182a327f9c53abb))))
(b 91
(b 109
(b 176
(b 132
(k 0x12af31177aa1242934993fc79a12a51ea399267fc64378fe498f67f8e624ef351ce94095305)
(b 160
(k 0x22e95a3d1907f9a83fbcd5a429333b0398cd32478fe3d92633824a6c8f1c55b27)
(k 0xdeb7a332721d0515a539da3f91e8fa64df4e4415392b48f79b8c23de626a32475312641cc832703d568e6712560a449fee9)))
(b 146
(k 0x4751742c1f3216ca2e812b4e93cc4ad024da74879f284a06d7127838f585a06254c78b9fe8f0d993a768ba5649d177a9fe4ae068484a98e7f32cd52764305)
(b 166
(k 0x10f42c29f47909ee96a4a85c1428f216a9eea2ab27a94585c7c242df4e5ea255aab0c5c539da9c95a0ce56c5dea4e9ab3b)
(b 156
(k 0x43d0921e8598e849ca9945c9da4e8b93545e5aa741c26b098ea0ed513584893a3f35859e692881ced274b62ef5)
(b 171
(k 0x9ac9d19485392064789e56a4a1f4a78cd14a392a38ba40e7218ea3283a6a5392ad5127ac9ae75a5612da7a72df8b94d47cd7858871bc7f24c5b0ec732149d35e6af5)
(k 0x194734f4232a78291ec942cad2747a94e429aa4ec7c3d4a793882a9d0b648c24ecacf3))))))
(b 123
(b 169
(b 97
(k 0x11b3ac9898e09f4d53bdc3f94e5c9364abfc1fea35399e4e9127591711)
(k 0x72bdd3b22c49dee9d8de1226d88a5e90a12a723279ac6a7a76276a77fa4ad520462d2240a56a7a160a788d952b2050b93bd4111b2b7d392ea3a20829e22858829193853a269e206771b))
(b 176
(k 0x33ceb24e9dbcce5091799cad513b49d397991276a12959d67a9332f24e6a9ea95a364ca6b190ff539ea9c9328f)
(b 166
(k 0x2372d3952f4c50f42c83a1675a2f1f2368b9ca53a4214f178c890c2d173953b3b)
(b 171
(k 0x1ca44a569c8e6479332d07172a428ba571f3cc4f9224c91e264d53894e9d)
(k 0x7149cf545c8da2e8788f83a4a9aa5e8c8993ace329d1913a5399e63a6a72d1616969eaed1191cce24491d7588ca067aa72714b53b9591f729e6f7)))))
(b 129
(k 0x1112227294a488f53a49346ca5929742761689823ce6f53ce2214f19355117fa1c1c5d24ec714451720a4ea9dfe799f2a3)
(k 0xfc87051c6ce3053d4485c68883fa9d467fa4a11179a9da21171142cff4aaa44d9122e4a935c7329e1a9529d9329d2450e3a52abb))))
(b 146
(b 109
(b 71
(b 99
(k 0xb69f1fc7b21c4d0ec12d0e2b8b6378fe95)
(b 171
(k 0x95414c723c4d5ea76c9cd52cb11)
(b 135
(k 0x49e07174c5254b51d4cd2129f0543d0b24e9aa0e117aba54718e8829c4a74867685be4ff)
(k 0x11efd0f942cec99415270c94d90a10d273f8f64ccf411e858ba16829e615742bf50b2aa4e18d3c49d227c8fa51952444f73f5932b))))
(b 76
(b 99
(k 0xfe478ec4d2a49f2047d0fe2da544860a9b)
(k 0x1fce252b643d134890e94147a3095a54a542a4aa11e82c9d227b9f493a2e318a2448fa29263c5cd72e51e7ba14799fe81a1e859fa7bb24484fe249924289f474d52b5ae4797309))
(b 61
(k 0xe28f1723d8ba49c1560b09174fe30a54a907f1d94e448e222e631c51e9da1479893c14f34ad227ea7650cfd4ecf3429f40fe953d8ae479ee849722990e308b24da74c9)
(k 0x6b90224214a13271b247974fe30a54c926ca72a408f93c15725494a4f9c411e3d3dd22549027d13e4a9ae538fa31cff47911849ee8507f3d8fa4d93947531479969d))))
(b 123
(b 99
(k 0x172ed1fc8f3fc3f4f78ea6285a8a81a42485fe6f0fd65a16653d456e9e9d9329c87153d2b42c992693924e8a4c57251)
(k 0x49c7179c444bc5788a24a9264b932c254e279893a9d229c99629f0b4acfd32cf3445126505b22d4e245729c926659328f24e49d1148d173f4ff4ede68d93281))
(b 115
(k 0x82a748942c415224ec5c65038ce60a1953a88922870145e6719588b9449d42d2295088cb516489ae569724e843ae4cb35c3892a9d8e89f1f4990f69d21cb926e76fd)
(k 0x711bcb92748107d3f91e3893a06f168a32b42d2aa9))))
(b 156
(b 71
(b 109
(b 97
(k 0x49cf73f50b11d7ebe407e73549629d25a75a3ea993b09)
(b 160
(k 0x9ac250b5256549426b1f6a97f5954f3e49d9dc5d11)
(k 0xc721d3532d272742a6858eaee43e76939f487a0e859fea2a127c9354251941e4ea744421d0f425278e90f839fe26a4a8c7394b4a549e2e85a22d5)))
(b 123
(k 0x4b5033dcff46507444f5139425aafd42c1063a98a1640c6c42e924e9768b9ea4ad3c8b902799ca88c9c4e53a4a9033b)
(k 0x1eb17274e5264264da5491b42cfd4e9b2bb24483a1646d1d43d1343a22226a508b3e4da3ea648ea75fa08b439eaa521443a727aa762ecf)))
(b 109
(k 0x2248525414e852694a2bc442e8a2a9d0a548aa25b09585315153b4acfa73093a9d0a244fa8b9928110a75a12a2992548ae1cc5b539728f0f69b9964c91e5c9ea26a732568a9d)
(b 123
(k 0x8915e229b176488a7225326c9527325455d2a54a364ca04b913253a128f11b98b3a47a764c839b2ca74d68a4c5729d)
(k 0x29c9927432dfa799725391b3f53a4aaec29e734c902479224451723d1352846e4a7e9753acf))))
(b 123
(k 0x105091a499627d3b1d2a499494196993fe0a928ff75cc4a71275352582a167f93af512b4ea8aa994e4491d4e5ca2251d4ec2e66299244a2c9e0b030eb4d95e4794e93932292d529c53a628da660b11)
(k 0x75c94d1256528e541523294f34ad225c9fa268c2088cf4fb37134a723cf90d79ca2247c250a2633740cf528ab13549b133111024f9c53aaf)))))),
(b 186
(b 180
(b 195
(k 0xa8a8c499465a9f2732fc26c9928c9143cfc5094a51b1c2fd464d96ab30bf28d26599f6071488aca365a0e14af731c7d41cfe9f)
(b 85
(b 197
(k 0x14555d754fc55e368727ca12aeacae250a7f1516e3e93a5098248dbc5a56a4f94653ca3969a365)
(k 0x2eb2351461e932b44c2d7239eaca96a0eb8a6b4f096d94bb54477b895183adf4311532aba83aa2146e148c412a49b41d0f3f))
(b 74
(k 0x171d2dbcdb29315565791be4fd7431d3e338fe5e9be3d93643cb432d7171a0eacacb51)
(k 0x2ca8c9b27c0eeb539942548f62d47b4d82cced434fca932d462267720e3ba765a9363f4fd2632d3d514f705dd9596a2ae33b41d3f79))))
(b 164
(b 154
(k 0x6b65c970a99d9225daa7614c5434dc3d922509864f97a13e839dcf45256129ab32b04194e7e998c91ad334fadebf)
(k 0xf9b89943f93a772f49baea2d29f2a676708ee4b97a25c41a7c932a4a3a2b2d5d175aba92a289da74a32fc937c83bd153ef5))
(b 192
(b 117
(k 0x3ac5a84dde4933789f49152bd4dc3e97acb31c2cce2269264697a3c8e53acd64093a4ed6554c434d640ccc9132a0e9f)
(b 99
(k 0x3ca0429e813753e65dc51b0795a8d61fa6c8da4635bdc20692969964fa460ba6f27c872d4cb54ced0710e4b93e6d89f35996bd)
(k 0x49cb43ad36498d6d50d6bd0b54896654b2c9fa6ea9a768397161cbd2ed0748cf29f04fd64c17592e3a84dacc972a49f72a36509ba13b5497691a0e7919d263945525d3b24cdd19d974f)))
(b 160
(b 204
(k 0x1cca327c244554384d9567a5183bc8d7e54de491a3657676a79ba639ad2b16b99a565c5335ed6755e4650d4fb28549749d2ecb331ca327e7681)
(k 0x4ad3b13db29428126ca34dc28d2663936c49d69f1ac127659ea6ea1a9e9597b46e6a4f57b2854f2be4fcaee206b54a7c9b28cc131cb39db541dd6a4f98e304711ad46cb))
(b 176
(b 204
(k 0x1d649954db2f49b1ecb52a2759b65fde52b1516fa2a1bdd6439b681)
(k 0x1ac930e4a130cb525c5ad0da782069eebb4aca9ba7a7f05dd7d26419363da2ad513f549b643ad25aa5a688bc994912eca175a7abd))
(k 0x9b1acb132c4f2f5790774f936811fca3))))))
(b 116
(b 195
(b 176
(k 0x41cfe3a8d6438a52848d245bf5156569344eb0ac9aea2a7a7aa9a8e9dabf2d)
(k 0x13141c4c57e4595aacc352b5853d0df3f8ae4891a09139bdd6a174a36583fa6cad284752fca34d5b60c28d294a31f53f19))
(b 96
(k 0x8ec4d2b113bcac24d6a2baa6643875da579544871ae5b115649f39c4d6224f8d2a5a87c759683a8aae9f731)
(b 74
(b 190
(k 0x27d3ae75644f9469a9ce4389b21dbf193ac9e803f794daa5be256ebac94711)
(k 0xa4b6d3532c1531b88a0e09d8dc466ab89b6aca1adf27c5e5f6a4a1aeb1319a99611b54c451947d2b48dbe445d64fd445ae628384fcc4d121cdf8ca7a7d9d75d))
(b 228
(b 52
(k 0x226df9ac44759f71d5755941ce748d4508327c9b86a0e8e9f731)
(k 0x9e89ac4d2d4f57687c44e73ec1d516489964f88eb2cd12d51127d074ecc42750e6f8ee418e65181953a3aa2c635a8accb55d176a5cd5236d8831dc631cca36588dd150d5d55d4b53f19))
(k 0x13d4751350d4f56545575074345d545869f6aecc51f)))))
(b 130
(b 180
(b 98
(k 0x9f0ae43a62ac93f751ecbca7ab293e8ea0c46d759aa7a4d4931ae5aacc4455d7696aba51966db)
(k 0xcaa52a44fd4a20c814ed52931ecdb132498f688ab4174e24e9263f982a302a4d67db0a76508b65d545475069f))
(k 0x4f9b75946c5a63656a46acbd50d47423697659361947739c9b143274cbb0c753f31075a6d524b96650896a74934f46b12675d655b11))
(b 123
(b 176
(b 94
(k 0x9106a99536a9264a51547d2dca10bb39a7f370414d9425b8328bf4f14d0d9d9aa81)
(k 0x11b3ad2d1364388da6dbe3da2a1368122d37759842626f30cb175a5a8c9463d9aa7a9b68a9ac235464d94a4ed3d455334b55250837e0eb14fce1022b7ceb54a6d0209bace066e7f))
(b 136
(k 0x149284b72cccb28c8a85fa4ccb98a5a7aa3a9f0911fd3e4097e5d96645942518f71ee4f922b74993719)
(b 216
(k 0x5196241937190fb9884fa048321d3726e324751b759842b3154f9d67d9be6b3d4455ee7a9f60814d8d65b942471f53720c3c866358fa409069f8ca4c2dca54586b548989acbf4748b16c7b4f946cb)
(b 226
(k 0x41b2ce71593f92665c54eb46c0fedd9abd5072628fa46fb07f519367ba361f596102a12c49b1f4f7499451fca2a4c1031b5997e4894a5db2d0719)
(k 0x4fcc4fb4ad3541cf546c131acc54f546f124d9437da3a6f464988bcbad314dd2b47d69a1a1a7ba362d31537d1b59446d96209ee8f8fe54d163283)))))
(b 102
(b 180
(b 214
(k 0x27d371077ba6a13a811acc14dc8f6107f4ddce35abe1fd36db)
(b 221
(k 0xe3a895cfb43ccb0834e9642a5659d8889665a8ea0f790b2c465a8a90671a0e6b061e8e658e33b598ca208fe1053a48a3e8392681)
(k 0x276e346cdb32c832844465a8da7636e6a83de436d2db2a2ab8ab2bea6a839ac5fa0ea39425bcdc65a868d89a9a8d63a8fe4989acb56524e222cb3b4d4f726db681)))
(k 0x565610dba19c6a4ac28dcd50714facad2b0a6e968b3a4997155e51d12e6ebec9596a8d9b683a2a8e856cae6a1ab351ad37564206d295a6eaca267f9692b2a3373d69311))
(b 193
(b 74
(b 176
(k 0x9eb5263b02fb1ed0d5b4db455994b53109337e7a969b6262d49bdd7590938aaa20b331a6dd6438f6639b7491497a9d69aa2a968f6ad)
(k 0x56a7ae33dd6102de63796d9be6ac3452d31ac996a4c5425e6afb))
(b 88
(k 0x275110fcf5474fb2fca4a2a889f73707f5d93e7d9361653a8107165a224e9ce97)
(k 0x919ea63114750d1354768686a927aa62292ad4551d26db624c3a9529b2c4b788a044551a609525da5a226534c622869b697)))
(b 180
(k 0x59a2cbf2352d16446dbe96aa40cacb599763a9265f8fe812840d6bb4584fd85114e9b67186b4b50d4d5234ec710d6cb598771f43f26c6b20ce354de4132cb598ea4694a3f9c737)
(k 0x4542051d25d15658d66a9273141c7f3d46d9ea8aa0e8eac34906fde69249a2b11))))))))⟩⟩,
⟨⟨(b 173
(b 95
(b 99
(k 0x84bacf5094c0e42ff2f471084995d67194262a3a96b5453cca5b97a4487b2b4f28687fd3d0d50871d3c590430d1e58ab5)
(b 87
(k 0x29c1df2115dc6889fe5b9dab52bccf1be769fea7a130312d5c99e629de86c746a8a6a82d584a92819ea3bd452ddfe14f8ea534549d3f76a22eb)
(b 81
(k 0x7599d1d194730cf15d4e7b08d539d656b7d050cb39b1c5ca069f9d65e8ca499fe95a0a990e33b5167497253cb9264e33297ab5)
(b 129
(k 0xf6eb1d66740d1d1746d98a7fb7c719fe62b5438ce63fa4a6d97a99)
(k 0x485aa7f22c8d264ad2e50531d2b15a4c9421093fb54b924cb574a0a551c41feeb6a98e5aa3a6f82e72699174b574875b54df07f6aa3a993fc32bbe1261)))))
(b 71
(b 97
(b 112
(k 0x43912fd22c9d174a933c415da4fa32f1088b3c9d41516bd0cb3b4e25e93e38ced5054e79)
(b 154
(k 0x5ba5e12d532d494a43be52bd1455363a94a4a89bb5110b8d3d7d6aa22ff)
(k 0x356ae5eaa4ed3bc8d0af779fe929fa6ad5453daa96aba7aa82a29da98a4f2b3c413eff57a227697a77a3684c0c768eda290996a7e829bf1d)))
(b 157
(k 0xf143415279a7aba43a1a789d410975e450da0921435e210f092a43ad475250d3cc6c853b4ffa7a2421e36718a95e9fecf0f27f80f37390d3e125e99e54a1aaf)
(b 112
(b 207
(k 0xfd0459bd2538a36a926c5521c8d1125b9423887fadca11e31b1c4a755d093b4429d1317888243a1428442228e21b9164f843a749f7188da85574bcdb3fd4e79)
(k 0x6f22cd521d5d494bd1ea819fe98a322e90ea0a4a127829e5532751978e441c665c8511465e30d))
(b 158
k0
(b 132
(k 0x18c7aa42968c27f2564e95e8e9c4850ff7e95e5eaa444849642a0a0ced2583fdfa832f4c2508a796827d07253f4176127682ea5ca727dfe62d3d6eeb)
(k 0x3acff1297a92927dfe4b9968ca22af1596794e6d9d64f996fd1d6bd))))))
(b 87
(b 191
(k 0xa7434eb3f4792aa75b3ccd35c7e8c2b71e2769de7f9413fc973b5d689)
(b 215
(k 0xad44a0d113b4f3413fcb70e20846b5bab2468823ca22639b666c947f99a5b9b6889da44abc71a226da3676a3af1)
(k 0x928e2c553d1133444c6cfd29e44a8aa0aa69f99a5bc24a6b263fc1d336ae888eb62a3777)))
(b 63
(b 77
(b 191
(k 0xb90309cd52cb26c284bd309daeb0c7909fe6acac22d524f936cf18f05)
(b 203
(k 0xa64d9aef50795ab8cbd2745e95e43a0a7e98ad54dc0f2617793a6a9bf1b)
(k 0x3cb14fd28aa9c254f46cef1c63c8fd2bc79265426d9345ea12578872bd426d9e262849c351b27cdf31c14186d5ef68295e9922cf35f)))
(k 0x4babc789de7fa5e991be7491a3696a30a767e83fc248d4bc26bf4af4c952b715e2bc7f20ca39268727cbd6a8f21967f2e58e1cc2ea744d1e4b95a8794152f59cfd095532bc1e55e929e27e93532a1))
(b 79
(b 157
(k 0xe2bd28e549d28489abaca951ccd284f25bd3c4b97a768973ae12a68a91e65e5bd0446e42978e2f1)
(k 0x474891c4cb3fcb70fd3897a578f293b7c5ba4e54875a24a9284ba11643aa4a124c5ea74c533ce2d5))
(b 77
(b 81
(k 0x2b4fd2f4c722ca125e5eb1e2682f72ea92b5122b55e67bbc1cd967594e224ad6b99eb505395c826b97a658bd678bd57a0a99)
(k 0x509fe56a12fd25e309fa509ae2694757a0a959b4234e65e98acf1fa45a9e9284d415426d8a3bc48b21ceb4163633d8a1e29321c7322c49cac77b3c3bd7a909fe37a24a7c165ea9))
(b 89
(b 97
(k 0x19f2f274b52846d0e63095a3693a8d)
(k 0x62d04fd424bd05b9754f51dd6958c628552d5097a391a54b1c17a214e8c2289520f69d5091a13b3b44c4d13a39a9cc73cad44b95e7899e25ebd5045d2bca1548c715cd72f5095dcc32bcf2ef))
(k 0x2aeaf1ec9d3543c93a993c43691a16af12f48d2bc6b4e9deb72a40fed5369321fc6731cd52a45d1ec8b3096a13263b0d053c93b3554f47527434ff20d3aa1))))))))
(b 125
(k 0x4963af13b52f38d113d5093fc51e128e862a14e37895e7f97aef17a43887235252bcbd13b95bfe0e7a9266b8e93cd393fe222f63ad509b999fe424ff2767f97aa3ba60e77a06df)
(b 113
(b 157
(k 0x2f44cde65e95232d293cc273297994e7a9af2f7eb8c548b59c9fa7aa065ebc4af)
(b 197
(k 0x289430d5abc492c1ceb3fcbd1fe63a22222f1254a15a9bef340c486226d96a718992d49d35542256ff35d1d4e4eb978889c6b53558afd)
(b 182
(k 0x82c94425d679af49cbc5330e94cabc4be7238e5a6d9be8a9d6fd)
(k 0xe3053cc952141e2a982894bf4e9425967a9e67fa2257b1c3fcfd97a4286a8e17af316a90bf62224ae9454fd0f698a56ff24298ac6b5839d6d514d7e8fd25c8d40d2f58e0edf))))
(b 191
(b 101
(k 0xfd3c4893ac12683955523fa3a88ad42a6cb4350532a22798cb29b053cde2c70f388a0aa7a12d50bd3c5aeef)
(b 89
(b 157
(k 0xbd14f7f97a799ea99a828c85ac852b84894bfd1d4d52d7eb8c485faf1)
(b 165
(k 0x243110ff71a429da22c712b88a9e9ca5ad53ac4bb7c94a229cc4c29ee39ca526f9d71d)
(b 181
(k 0x16b39215774154f1e2a39d69cc4cdf)
(k 0x31de684a3a7c879ad4d53fd09264df33c85444e34b0653c9e283a3a899ea1119cad4bd3fde675cec1e6aeb557a639be9d9320795ab8e8220e794169e4853131d45474f5265e32b))))
(k 0xb554c7999f3b31c8511d71a7694aa627690984eb414cf4cbf49483d96a149e49b215c678a76ef111799fe1e4c73551d424cf958c738cd537d217e89b29d2132cf33c5de71)))
(b 197
(b 95
(k 0x2f4496427990d6da067e846cacb57fc1cef0c74958a6d85ac34e91ec9931e72f102861af35aa6675a067f8893cca1274eb3fccf08d4c985d22d4e9185293556f40dfb11)
(b 71
(k 0x1fb8f2bcb927478a264c9df0d0a977a22a995e4ea0f21354eb)
(k 0x4395e8929cb924ceb079779fa6aa22d705d3d9125e8fe3c9aa9d07938d6a9c8fa83a3a7898e4bbcc3bd2657a8e28eb51f467264d5445ae3f4f13553a55)))
(k 0x8dc4d073a4e34744164eb1a6e90a751120a78a0e909ea899fe88b1c4860e4e9d66b9117eb5440e3671a128ea52ef)))))),
(b 161
(b 124
(b 85
(k 0xa79ba44554cc35164710a31351a53a1f4714e329463693f171065497a4792610f9dbc54e4c93751c8355c41c5d467d)
(b 169
(k 0x53be4650a2b254e56a44424ca99078c3ce54f89a4995a518a338a34235524993213787ced2553559127454754621c6f24d4e7d)
(b 134
(k 0x10f47a348b11603f5e9d4933e93243a8c6f1324990e37a9c468de4992543519475172388d21c6f11b45caa931eeaaa1)
(b 92
(b 197
(k 0x1f2a92646528c9f1b4a111940d1b43471308fa8d)
(k 0x1f61ea928d0945ca72843ea6e285f28b91a0fb3f51d3745cde13251a346f36d1729e1f4907db38a24c8ca468549f4a131c71264de0faa91c48d2661f57))
(k 0xe2c91b440dca8d146499f4489464c91a43854e1ea31bca945c43d0e4ca128ba9ccb2d)))))
(b 94
(b 192
(k 0x10f4bc9bc5d5d61cf155c7158d4f3e445df6d70c9ae9323c91a8b8fa1423e8c50e27cff494f182a3c45cd6518a74150d1f4e3264ba08e2a9d4711f48526592b7105548b25b932388daa391a28cfa81)
(b 202
(b 85
(k 0x468ba7114e9fa8e4d059538ee47c5c495c6419a27d)
(b 195
(k 0x3aa3c464fb45d033aadcd716e519e2f513e8c9467aa0627c6f649e305)
(k 0x8364a2e4d4b473232d74a4648b6b711b55cfa1ca82cbd8f649e2134397c9674652b4568e24af51f51b40d294ae2e55083489424794e1f3054547515547324e217485264551c47551d6f63)))
(k 0x53aae7fa3d193d423e5276a32ac9e32d454d71154ad253edf299992192992056e508a341c8aa4a8ca1a94a0e6b11b5694e8123286a527da07373eced17)))
(b 134
(k 0x87235571bc439ea78cdc7abe4aaa8a3da7e22f1d758831bdeaa5)
(b 104
(b 100
(k 0x1315148b91e7cd251d1f33b325151e264a2a1457da0e2eb7131789374bd5743ca56481f6b741d15152062f05)
(b 136
(k 0x855b9d43994a778d6548de990ed87a321c94a3787e05d3ec15114dc8f98a1c3e49a32a2a518fa1f537828a9c55113d50521e2e81)
(k 0xa14546f109778de9ba22f50414de7d64bac4150640a5a1fa2a35942455053791e4450523d0ea5)))
(b 114
(k 0x4a4ad2a51e40b450528cf526c87097bd51a0de8d26d174090a2c94241836a0d6ea503c60a652851a3694a6486d3256e409f299)
(b 149
(b 97
(k 0x11a9d95d2b53c434fc82a1e77a9e6b1d43468a3290e2ba82518d7090ea3285a5b8aa488fa21ca32b84fa34ff2dc7d1bcd737)
(b 100
(k 0x610aecc61a81a7692a3a8c86491a6110d0945c4d1d6728f454295420c2833a8ba48adc4c65e84a4a8b822ee3a29d45d1c4496628ca366f05)
(k 0x2bac48728c6b08f568de54946458524fb4522cea8690ed109b8696e458d62626336cd1435053ac8747a22a5)))
(b 154
(k 0x52cdc871ac4c54592ac54732517061479428b8ba35ab428e8ba3cc2269254ed1d45d313260a22c1313ac5d09324c2833d56e9f)
(k 0x146ff2dc5e819663391173297a64d152382805d9298437a2a9e835ba7c87444146838288b2f63a9495aa3a46d1))))))))
(b 113
(b 179
(k 0x5197a459d429d064597a47a944961214f093d4ff2f5f69da1e9f0ff3aa768aa627a83aa54a51f542930f1549da7f8c6819720f581d14634150f1f526db)
(k 0x64a7e5ea06272710db78c0e6e75a3b050da3e9923283ebc4651d52941cb96d89f5ec3ca11033adca6b8713ac9924cbd7d81d6834f94afb3b4db2f63b09))
(b 149
(b 169
(b 91
(k 0x10d44d4b50c86a1e90916b7a8a5e92171c9c495da5e89f44de264cbc4e4af2f5f67fa62ae8fa9da6a979113fd9251843d3edb2f5e337)
(b 146
(k 0x1279c9529f3fc9b4451924c295118bc0ced)
(b 116
(k 0x13e91)
(b 136
(k 0x93d361ef12651d2ed094dd033fd17)
(k 0x1798ece49ca3a9aa7aa8a264968afb4351545d1940c9ba9a3c89b1e65e889378bbfc3283ea0c651e5094ca2e4c4cb11737cb51940d1553843cfb57194bb3250922e8aed)))))
(b 171
(b 134
(k 0x16b28a57a82eb38cbd)
(b 176
(k 0x43d1d7db442d6af4d9628b95aaca26eb454db29503)
(k 0x9cc751726d274353549413e9b77a8a9392665ca425327778ff4a471475033ad1e53a2e1da8d43c9b47503086abd365194eef09b9b94e50a2eeb32cb4fb)))
(b 166
(k 0xe34350f4945ea4686ca415f39a290f1709b97a1e5ea521373d8bcb42668d2ed6f55d3f4bd365ea6311)
(k 0x87a728f09ccee2e8882654646cb43ea6e3b91aa6a1a10ea727d39444cadb8797af13ac09b4697ad13ae22fb35c87a5a7697a7193745ce30af89a1e8b97adb479ae08f46bae2303))))
(b 101
(b 134
(k 0x23681d1d2f3d52706f6590e498a2c95d67ac2424e426590e21b679d97a67be421dea37844e12eb659e27c83da6cad2f48f21d4a10937bac9b32cf13e52717)
(b 92
(k 0x24d2f86a366151d0929ceb1f27514778b3d53037b2dea5c94a5390e3a9264d884d5c931d4ff4cc21cc23aa95d717)
(k 0x10f1142475344ef1f28699e8da5a88a4e3aa127582a54e9f21c7517696a4e2e779cccb)))
(b 95
(b 179
(b 146
(k 0xc637a943d4de4797a56abc2bcc6829367ca7c08fabad72781a562d95293)
(k 0x14a8f758a47a8f282bfd3b44424d4e68893454de20aeb659fe43a72102cb24c9b295eaed1965790e4faf4a4893bd4a52c60696a2282a3a538932bd2d4144790e49a0b3b44552db))
(b 197
(k 0x5151121a145bfaaf3f1748d769ea093175e3276d97b05065c34b94e50345523475b6f9)
(k 0x1ea9371a23130fb46a230916364a12b78ba3e85ea9509326563ee3a2239b38c7d5bd1d1c51b051033e5094b4eb47875c26221d7096b95b324ff4fd671f4f92067c9d67fd5c47545bcc260b23)))
(b 83
(b 91
k0
(b 179
(k 0x1458796293076c3c5520d96679ae88a8cbb10f24dda3c85628acb6da225d9c6a70a2a0dd68ea94081438badb5388123c8746c791bc78af5966b94aa91d6379c62d9fe5e8ca3ca3a9b)
(k 0x23ceb33ccb053b6eae978f2719fe84c14bd)))
k0))))))⟩,
⟨(b 178
(b 99
(b 165
(k 0x91d255f50413ee3a4d1d0f0b59c93e56a933b)
(k 0x239c6892068c89db6e936b0f6292b51ec3f17c6b20d46292a325d0f410f63f9b64390628ea549871a1c2a68e9ca926b28d3f251314fa828ca9214d5ad1))
(b 141
(k 0x17140547344e128c51c74cd3f42b5a25199a64cd46d96a5194a4b88956d0410b215192e7e83e9e4852fd52598a0c85393f55b3b)
(b 85
(k 0xa0a8cd1304c9494459424b9664f8d64d5472d1624fac250a563455a06bacc64792b5474906f24d625a86ab8d4951982598329161f4c52b4f8fd28d5b3b)
(k 0x2d42e6e3a0abab5a8c38e8268ab52514a4f8f63f90e45a3a51a6a5aa832d))))
(b 184
(b 88
(b 180
(k 0x4d45b20d61575250f14f96aa0b749b286a9a5ea79cea3a4b2d)
(b 171
(k 0x4753e9ca74476726a936bab2a92b0d3547cfb)
(k 0x4dd1b0b32aa76ab96a276bb95a6a92897b0d255f88eda5393c5353ed16515314755360d353ed231c66a9668dced3b0f28a2775f4767271a3ea08b0c7692968b31e459a752b295ab0d)))
(b 115
(k 0xdb1bc7320cb527c1cd365a92e5989b4f95a21a9f46c6f334b338d25105034ecec3c56a45a321bd266392e153a6ac26525d254f9c72d132498f6649a2c3)
(b 97
(b 102
(k 0xe63db049f224dd134b32046d2945356a8d8f69d1f68e8db4965e718569ec276b69fa6a8265)
(k 0x29b192b48c9824e97e5295b3330c931634993e99a568dc941758cad4e64595a3d92e7da922b4b30a2c7e9a41a4a8da5a71994e74f986f105aa16e68789d2b4caae9868e982528f6fd))
(b 187
(k 0x27c6f2d427e9aafa3b3b22ce3054cbe1a709c66694656b7429af186a826aa6e7199b1f424c3)
(b 196
(b 100
(k 0x92a9a719e4c718d1d0b341b2418e1a1263199489459c62d906398f65f96673bc4436767da9a3d9c6599aa709ce6b)
(k 0x35a5c1ed3a46ab4a9284116f10fd1256952508f631ad4c90ad449fa554ad3590d4649d4fde293))
(b 70
(k 0x26e3e408fa50ad4c108da15ba50982ad30c1e50a608ba51a9ea09fa64aa4225927895a4b9864dacc46526529aa5091935546276653ecf1224e139d3e0a38f91cdd2ccc730d5b5d)
(k 0x45acca125cc323e87a1a51ab4514d528d5a718399c5669f)))))))
(b 196
(b 94
(b 158
(k 0x13b424733751f46c1ae5a6e99a6aa3f1912f448e62e6b5d663e16b1f2b4a91ccbb276770d)
(k 0x16b0d16a266dd4b61a98a128fa368c93b929e4fb04fbf6769a9f673a326b0b5b59ce9d9aa9f9f68711681a7671a4a7d8894ec9f869aac9))
(b 100
(b 74
(k 0x13199a128fbed1b25a2cb3131c8b5f48fb5523aea4a3db0aa4c644bdba63a3e1bb3147cd5a685eb74f7ac8acb1d890b324a565f9924b17d98b4ab69aac29c75d2ec639da5b0d)
(b 116
(k 0x4348b324bf25d2d0b54646e57134c31323984b61a78cc4fb459c69d)
(b 158
(k 0x274574b4e3514355652a72d1ecdd8cd740f69d32913490cafb0ae38942588c60ae8b204871cc633282db7412d6a8b20d4918d130d)
(b 88
(k 0x13151525112be98e708cb0d39c7b4b4e30ae969ce4e8f6619c20f6c32751207c631fc7322ccb1d)
(k 0x25a81a24e723a86c94fb47d1b4642772f86a128fa3696aba81a46709ce8c9f6194832c489929e42b9627388b4351b35512c9)))))
(b 164
k0
(b 112
(b 174
(k 0xa12744c93a872b417a894e8ae29902549623e95a8b0f14e8f264a824386f508b8a1cfd32479285120872c97696a757a73)
(k 0x45cd4275fa9a844a2c635e9930321c1ec8b21ee2515855352d5c4fe16287a48a49cc634b4bd09d5ea2e6b19))
(k 0x5f2ccc3284a5354992a42f9765095252a5c4c4e635a32bd162928d67e9162770d3f55a8184d51703073299130d4957adb)))))
(b 190
(b 180
(b 116
(k 0x8b11631844a2c631fd3293ad55d1ac8691678a02a6a7c459e29a8d687)
(k 0xa309b9b8f2b8926870a33c46b4995f5c4f1474639466a91c6b439a20ca97d9559475715753f61035a64bb498a92ed3e2bae75c50f250a34c9a23c55d4dc495ee99514d52cd3f4d))
(k 0x29287c052b5855924e4ae72926aa631d0c609d2aaf44d865d169d26d7a9289e37a92873449324a5eb12a7a369f98c350911b5d932a6946b49655c428d325ed347f25d0d4f92703))
(b 136
(b 180
(b 141
(k 0x20d7a9921cb12246b26c934d410abd8092645a823dd751d)
(b 183
(k 0x11b1f59329a3ea83274d5010a6dd546a297a35a66990a37b850cdc995e8fa2648b3047d405375d)
(k 0x5edbc9328a49c9c9b1ac4d57a68aec22d7a359361f9662cd475d24693923186c649d5da691b21c202b351d74b52ed0349)))
(b 174
(k 0x9da1e6379545891459789d57682023a1d163787e4c9069d98a4ebd0732748714d7a5989e3f835a75451fb1d58d372055d2d54d4f835c7d5b49)
(k 0x46e129d07eab559a08fd1fcbb3447e8f268ab6931d28a9a8aeced0f47d3548d7a8e9fb03)))
(b 130
(k 0x43d492362ec17529a1c6f4eaf5810bfaea4e9f86a3e61cc4ad07f808cd5ea9aa288b4f94623b0d28e9209fa699a5ec9c22d7a51d74878f88b2a46324c93ab5bb19)
(b 112
(k 0x3554552424f454eaf61b3121e2f63e9da370339c5e9e212687264bdb29761ba99a6886a6aa4dbd4d1266ea93272ee8b19)
(k 0x6ecbd0f205615252586cc50947417a4ecbd3349d372061a8484ec364a91bed1f0635197608386a74fb5ec0c22d7a43927a4ade92889405ba64989534bd8f97719)))))))),
(b 117
(b 179
(b 141
(b 99
(k 0x82c75454c45ae7f3353c4549b2b13f2c95e4282a0a96dcfcba2a4af1ec9b4e4cb27ca33b)
(k 0x242934749b27ca713e8c9b6769f69094f0f28a6fad42bd6a4d93f3906398662aea7228f1941d1d4b4fb2d7397499a4c4a94749b05b16ad4db37d4e870df53a728aa4245827ca32137dd2b1))
(b 99
(b 101
(k 0x4746f0ba1ca4d391d47b07b2e82e9ecde7490e308fab5)
(k 0x559c8fa40af449d6a65b8c9da3ab7a5638d3623aa2b6cff3b61e511ea71ace2069e30a561dab53fd0f27ccb16a6590e4faf486a5687ae6b3881a7b6c521eaed2f4989964fb8ca357))
(b 134
(k 0x16d7ab532d213d411eb59c855642b540c293213da0e81ce4bd2b64e24c3d8c6a0ad5aae3)
(b 169
(k 0x1fb6f4bcafd0c5094344dc63c91a308fa669542d83d6775751d637e90e46b166d0a1b7a7271a4eabd9c7a9da979d25e9437199a3d4e34682aad4a9234511d539485434f)
(b 85
(k 0x2d4550db7a972718e336d4e57dacbd0a76d9fe5e9c7431ea7f9da5c8db5395e9c8de0a5397199a5ed5c0b6afb7a9e669628d)
(b 92
(b 63
(k 0x272e3354612e405bb5b8e7276887469eaaf2846daba319da4395d1edea8a9aa7fa4c7a81be3b572d5274c5c61790e3e99acb)
(b 91
(k 0x612e49332c18d262b8c25c996368a4749c66a99a6b)
(k 0x3d5270a1a4ca1b195e76a5e36ce33598d4d10a36832c7216d5cde0deff36cf50b4cb1e97a24cf215e43d5c7fa4cdb2881850e2950aa410ea7284261162d8b4632e4932bc52b5)))
(k 0x196e32f411a9f29c4754ecb6d9fe6aa725e95f3b)))))))
(b 149
(b 184
(k 0x21a39314d553d254b4e312f8e9b6a1a7698c14a11aa6d9c650a129d0b5539aa92843e2d8a0cb3dc2539524d54350371b5cff)
(b 63
(k 0x3fd7a96a649d35c4be3292b550511e5e9fe91b344bd3b6d91a6293b314d71c942139a1ced2b284c598c3497a468292f4c63ae3)
(b 74
(k 0x95bfd2f43d4d425194953926cd7314d527298a06e3)
(k 0x10d1397fa0687cecfb48d1d10faba7519424335b65e9c7051395a99653b5c4399621a873fc9932e7614f8ea32db4e48d4bca114f09828c52d4a71eca14253a2129cad5af4d))))
(b 185
(b 134
(k 0x12120d254bc791bc41d6abd22a499964e91340d075a8e2e306f90827281a3ad47b455aa459964adeac5)
(k 0x18aaf4b4cb065cace2578aa6aa3c538f2a198a38c3560ec53fced57887bfd3950df6814248394262862c3eb641c71b15319590784a74abab64eace988f24961305))
(b 197
(b 170
(k 0x2be42dd2f4fd49c10edd90a9d2522c9d0dd959429f9fe81b3428663579aed510592a426291ae904ead672509964e50f57490a1e9cb2dba09d98b2d392e521474ad2d5b70d)
(b 164
(k 0xed40d2b0a2cad036e97a7f88d2a64a5167313274206cb37dba7aa725084ccad397fc34585969297a6fa5e539db1d098c35ba7697a9093a9c8186badd4ac9da29ab0f)
(k 0x17aa3ad4cb3747b29cb7a3a87a726b93a14edb2352f4e4bd3b60a27331284475969cb6d0f3161af1)))
(b 191
(b 134
(k 0x2431d43c84942d1d54659eb6b0e39086ac85454e6d67acac0c67b90a2a7a9964e51d46509374bd5acfd05)
(k 0xa497255c4d86871b2d1d29e7e20ecb334b9958ea8f0a78e8174e3332d4c22aaa94e50f3a90f4351d29e7e434fb474bd3349b12171c1e56dd20e8e92b41ce309b53a631d4e53e41d8f05))
(b 125
(k 0x32d394ac236569ca4af12749b40d3f2324fd3989909938ac8f698b74bd3fe56fb093d1cbbcad09a79574267f0726684ade95a260eb3312183a8ebbcad091ba84a2692aae9cc169e2e4a72767f1d)
(k 0x196e33ec5264e90a742731d4b52171893b8e0f0501be3b21495c6a29d28c9f6d7)))))))
(b 121
(b 112
(b 99
(k 0xe50e598a461172d12e3a8751485bd438e16cb1e22b6d53c50ea29962570b7a9d33b20e4ad3b859ae11d7190e6572a4727)
(b 134
(k 0x637eb541e5aa898f73921ccb3d4dd27248539465ca7892f71a0e659ea919d285)
(k 0x2630b1ba4590e7a9028941c4367685abc20672959275490e84836d0aa6dbd2121ca9085329523c85545ce63ee50475ca65719ea8581dd52338fe3c916e33d5bacb)))
(b 132
(k 0x85a4cbd294fb27c4251f3693649a323390f475094289354a567484b50e37a6c9727c731fce3474a94eabca3)
(k 0x859cc34e92f42126f8692e3d8ce6e9d2af29432d2621aa2c7dca74aa415c6541c976593e528872a55e74b1c9d0cb3d4fb549ae1aebd749127193a0dd31b2d9aa3)))
(b 125
(b 108
(k 0x3cc7c23d264094a9c95e689968fc4c0cf398f91eef2743fe56d5)
(b 114
(k 0x22a3db74242dd65a4e4c93a49a8cff3a43eda29c92609a551b4bd424a11e4ff24d322570b45d03475392bd1f130659e63e9c902749aeef)
(k 0x23c32dba3f90274a8c551e42b8175bb1741cfb6fa069591e38a74e53bcd51c65e8ef09238a3ea78f64751f77a4f0907b909be9cba52e0f6971c4ff2f42f672818aa4d8e27fb7d3aaf)))
(b 179
(b 112
(k 0x819c96c87087749846d06fa790ea919c1faa1a2698955c68c8ce21c3dce4b1485d28514f3da62869d29da74ad)
(k 0x1840aa85435961edd2568ceef1f4a71d2df0de5c95a4f9be43a423f4a94748713e439d33942b1c9d))
(k 0x3ed074749d032ad6720cf0f37df6569ae53890b1c2b642989be998394f434671f4a72763b3b)))))⟩⟩⟩,
⟨⟨⟨(b 99
(b 116
(b 124
(k 0x8ea651546421f3b47aae4f9172922a84898a0d4748e1f450a23a8e2ab9164ca46a7c6c20d1b7d9faa4a46849574760655cb51750f8ccdc4188797d2b4dcfba2a461578dc0d15269234dd0f55e3281)
(b 97
(k 0x9bc3d1910fa9828e3b393fd0f9baae910d787a229f9f66fa2b312469fa2220dd6ab9731b)
(k 0x4551e3e89a6f15c4c4de3e87ea557428b1b7d9d6ae9fe8ca2a719169f0a247aba959ca75ad446e3a459aa871293796a57a2a888419bd4adf)))
(b 76
(b 109
(k 0x1394544d2d49f4b4a51d4873d4cb09f93552728763881ae1b390d7151d4f54f8968c52927cf53fca51d4a3a4688cfcb28f0ff4fc515251e5492620c752653e8a9022478540d6345)
(b 123
(k 0x4e4b53d51521c9332c22b314f9ca65a3c2630f2cae410d41ce53e5a841bec4d48ca74c88b65a2b45)
(k 0x29422294a95256fa626b3d545264b52e4cb14f7aa72989962730d4551d5c8a7c754a870654ca3a269be658ba292acc34fb2ae9bc754afd)))
(b 86
(b 124
(k 0x4350f3acc937c1fa9f206ae87a671d45525086ccd1e2635b879022ea4a2678755d0f8ccec21a9fbca66989f681a2aa7a4a2330f4553f40d574254745)
(b 100
(k 0x61949aa9894ee5098c3e52eb46d3f3d48ea6245a76266f58c986fb0af3f4ca539928da6629e8a096c940caf566630d)
(k 0x3fc7da4a7ea64c93ac515ea759beaf0af176764c9be359aa9311e51a62529be8e9aa87)))
(k 0x9f9ca2aaf3d4fd1ac1fe8f2d4931ed09579927e944a728c1165d5a93e4389f1ec871f50d578fd4c8b53d48738d4a65032e4a939b8f65a893439faa1))))
(b 134
(b 67
(b 195
(k 0xbd574232a3659625394a439d4f50998894e9194a8eab27ecfc1467d5a92607d51c651d65a1ae50a49f56aae927465ea519323a841a4596af)
(k 0x9da7e43519ad886ced19a7be51b3f44668a7ea9f4749c3ee4e9c8a529ca322cb524e8b09))
(b 83
(b 195
(k 0x294b550465906a316afd1024c90e529d6bd25a87a1a98849b1483566321ee3a25a5a98c9329622af)
(b 187
(k 0x8728c59d325aaf45ae3287a0e7294e88840c550f41d11b38b5d946b4ae12af)
(k 0xababe1f452cf2f3f4f946c28aafa6a3a84cac8ca2286ace43d0d7ca373b13b8aaae8ea228da4a988515031541d1143ecf3f)))
(b 75
(k 0x455032343c5163281a1a83a1e8ebe41eaa3a2c24fd12596a729fa8a16a99514a55e9fa2d6a532c9987cdc24d8a9296a2d6992d57b27)
(b 163
(k 0x15ecb21c8127e931ea6296a1ca8f20c4668aa72655e8506f7aa72a5)
(k 0x42a3a52abcbd088d9d5e49902b98af3ed0f4466e1ca8714e1cd1e5c88f454a74449aaf42c9c4988cbd52d21d154e55e6c92731418d1e48abcea3d54b09)))))
(b 176
(b 154
(k 0xa523c215265082126f35b7d4b3305d9ba1293c94438ea4ca1293af429eb6c900df29a1a3e4e64a8e5293224ef584a1a106a52649329cad0fa428ea32a3e6eaf)
(b 149
(k 0x13b43d6748d2b1b44b68709325330939496a9c9be95c9c18cde628f64985ea62997f83eabca728dbf37)
(k 0x49bd53937d291ad1503acb55e528849e5be8aa9c295be43823dff3732533424df5786f9eb37424c946d2d49c34133939e55e265fe13f3cbd526528adccca32f4266659ba95befb)))
(b 120
(b 109
(k 0x1d70943c246727c847ce49321e6f0d45411f0d9ba127a94ea511d3ee1298a5226ef54e4874c61a81898a776749e2a7d)
(k 0x266854fa5b0d09f86bad03454fb3d48a8d6529faa71594a54186a067d820dbf0d3964a93))
(b 92
(b 149
(b 195
(k 0x55d394b499a1ecb24cb510d948bca93394c63a929bc4ee52a0a32ff)
(k 0xde85284992944a6067fa32324af21e1a8a8fc1278aca4de87aae7f887abc93868579f5274c954505329881966f64abc9326652529aa6b))
(b 124
(k 0xaa32a649d94e3c8269bcbd4c9b4519f4a117a37a5aa2a1e929066394e7524e7ca12878711e475195924081be6e40c8ca73e906af)
(b 154
(k 0x1274dd1b1415664f1547426337578db0d27309)
(b 174
(k 0x37b24871924c8de3a90252898a7d0ea70d664a8aa0a4a43a4c31e7231aeaae9c649a5a2526f27e2a5653b20dea59c0cb3348eaec913453e76f927627c63ac94e91cddfeaf)
(k 0x28a6f4ed151ea91a5a84a3a8387d8aabc055579d4b51967eb9)))))
(b 85
(b 204
(k 0x4f9c49348c92a2a86a628d96a8ebacc70bd3a95a5a8368fabd31c7951b2c0d64d4f94643926529361ea6fa4e9b21c9328cfaaf24e718959b5273ca1a09af91b4fd1f4dea7)
(k 0x1194546b0a38795e4c9fa56b2c9321eeb063abca79bc349bace93a5659cad1c47d24c99175967c83c9fa439b45d1fa7d53837be486a5651926b3919539fa7d1e55f3b))
(b 190
(b 71
(k 0x21ac94dabc2950e5a8f64295250932b917c8b28c4e4de50972519da29f094341733937cdd3294b943b61ea7a368aa5286875c25374fd0d4ca9c519165346b1bce35398e2d50f3f4c72bd32cb)
(k 0x24cb52847528c1bd32a72f44a4de5eabc1bd4e438ea5197a45926cb))
(k 0xf2a73ac21d4e658ba132a732d1b4e592612143906d4f90e4996a24cfa6588ebf5251e532e5038ccd4586a4e8ea1e20c7121aa7194e342881a329b28ccb434418dea724cfaaf)))))))),
(b 124
(b 104
(b 141
(k 0x5d50743ced40c16c9d998811bc09d063d8de4996df7454b4083a296df682a0721)
(b 136
(k 0x242fd02ea4c7b9d95f055143d50a2d9fab711d7ba2a578d682a0e789ea8f0da3990a3e8b6418d245a74174f64e8e6458d63c9fa81)
(k 0xaba0c930949cd1e4e9bc2dd06810de49841cc46f1951d40a26ed0958290a12a7b4e9263d4fd3dd02e3)))
(b 102
(k 0x174f6a11ac691d4731948f1f47907dd153aa98ea879fabd13aed03da748b3a5f6a99dadd)
(b 108
(k 0x204953b4dd10541a848b2341e5265091a6b9216ec4c0833ecf5ba6d9c60f6812ddef45)
(b 94
(k 0x1357a9e2769454c5c63a5ba5baa4831f48d3dc1d30541d032e833a545320c7711cf73c5ae11b13478e922d6e06f4a8aa511a42dcee37898834be2a9753aa1)
(b 92
(k 0x1cce46922cf70205166f6d97a949d2a91ec75234b737406265144fa3a90228af16d8f246832907457b9baaf01ef295e8b4f9378d2468eaa1)
(b 109
k0
(k 0x6f515314a4e91f44c4729b91a1312f99c531f5023496e23a291ac7714c376428e931409ee5f2dd523d837964631b405add899a4652dc1949e29a3435e464a9062f8763286907b1497cf74e975428b)))))))
(b 94
(b 192
(k 0x18175a8a6da5a909d4374e3908f14645f3b5b75d1061f9d61119489c3f769ba819f22f82765261bdd0738cdd37a431508376a4a6e8b0bed2590887a322fa9db6374f73ac565d696c44db3b4df05)
(b 202
(b 104
(k 0xfb1e45b2846f08ca3ccf3c9ba40829ab43f16d06ff1197f9e223deadb4d419d02398dee3)
(b 82
(k 0x5097cd7125909b68188ef11bcff24a94a2a81a323a9b64a4ff36dea830ad2fa524a9e2e3)
(k 0xff38d353dcf136c2ddfe4a9ae9a9e22f86f2b45f718b77bbd41ba7d479e2568be6ba6a2b5c75d1f6929b671a520a28358cb77fa2b47)))
(b 177
(k 0x86bfce34a43fe22ac91e8ca0e9498ced0ff8ca4a968afcdd6558d573a6222b31138e430507ccec8d40a5eab9ae6187920d2536cf14788f4ed3f4cc0f3552ba9d412045e6aab69ee22f5)
(b 160
(k 0x38c79234b59423c91a23d2a0baa12356e5e5335be2239159419b67196156549556228c9ec8cab2aea2276a6a204ed525c60f23d175b6a7)
(b 178
(k 0x16f38d4918171aa6acbb50d)
(k 0xf246bfce33b440eb2a4a327d840d9aff909da14edb3ec7f9d271c86ba511597fa428c9f2839da631da7fa067da9292a3271949445191da7fd65b626e74a8451eb2ff38e4305))))))
(b 130
(b 116
(k 0x6f2891141453528ea579524a9d28328420e3a9c8de7487e9b06f3a9520ff3de6e7d3a4fd3e48d57836c4d454a4615293a8f0534093a8b)
(k 0x14246a0c7b2a4a52542730d2e5427b9b654a3caf22c4191146a3a2882760a7b18ced509ee9b07b50a22769167e9eea3))
(b 103
(b 160
(b 177
(k 0x8382bfd572344a90653b8ceb041d5d1e32bb4db0ca518f2569864094e458653ac5729d1e2db37273554fd4116f32a534d4bcf711)
(k 0x952b48b23c2b60a47a0cf12dcc303cbfc6f3d90523c6f41916a7))
(b 136
(k 0x53a0d4b4546f4b5392f51122cad1538a9fe4ea229c9fa8f)
(b 166
(k 0x47a97114343d82ba3c811ac83668f23e83dc45c632a1b3929c9eade41a8e53847c44839bc14478a3cdca748e0a31a5a6196f45)
(k 0x38c568a72f41032953bdc98bb453c44df15089c1542949fa40c2862705474fd5e866c15154e5da60505445150a798a526f0f698ce5eeeb))))
(b 109
(b 92
(k 0x31bdced094c0d7a769317bbac4dcfa379faaba1a99a8adb10676a226dbd4418a60af451ecfa4352937a221ed1120dea2328336c7b2526f1d54eff)
(b 98
(k 0x20abd3b52120a2b85651882ab5391bcf6ff08ca9dc6889da2233b469eef5)
(k 0x291ec75846d143f1ed11569868315c6514ca916c6b1cc1eb1112d15418c6a306f3d9b61f67b3fd153d46da2a7a9bced429462227b3acdb1bd06a7)))
(k 0x1ee8a45a7418d1e1f8f635ab51d00fc0b3135866a28e68e906119428bc6f41c3f3d8989ac951e51ea705e8de8322d3a1ed3d5146f22d5a2d92a8d))))))⟩,
⟨(b 175
(b 197
(b 121
(k 0x24d0d27c4fb2cd53ac27daa49a323399646abc0a2f138d6a1f9aa8a849bedbe9d)
(b 91
(b 159
(k 0x88e9ca2cfad48f31c713bcdf)
(k 0x1f6dd19c132fb444e31dea70384cbeccb1c4a73ae5e2ccac41cbfc7a74479e2659da889f61e27b3fc8f2d4594cabc8c8a2146862a93a45a1aa7a6e4095213983bfcf1256563fd074457f05))
(b 141
(k 0x4ad112745aa22ff40c1ecb67fc1ced13e0bacb0fa2d90623a4dbe5390a6395e27cbd28ca71dc931fd32fb)
(b 116
(k 0xcb1125493a4a8839f49d2559675ad4df11b474bf7d9de5aa7c0ff57828b92247f2744e8fe7d2884e9f6364accb1ac7f1f6eb2e65e99)
(k 0xcb24d1b3cd394547da528da1a53a5e6abfc319aa3d9268a93a07f4e95e539265118ced5a84e9449920c8523c8d8a2ef65b8c196a94993e415464492a4e90d18c1f54f055a9bedb)))))
(b 157
(b 170
(k 0x485394ad31264930a7658a2dd27c4994e98a722892a4fb6c5c8a9a649ca2d3165af4266429c96a6d9be10994c54df4e51ba3a3412aa312a9f24de627c7d24d5e11657ad596c5)
(k 0xa7a6b6c9caf5190cb8e853b2e428aa8e76a3208b4cb2d7a49865c248d2429322cbd314a936e52e3))
(b 182
(b 97
(k 0x4252a112fb97a0a91abe78a0c244eaafa35072a6117731f53146d5b41d96828c65a90946d2f445d6bd)
(k 0x5eb7cdd4bd15424419b6769ba658b128caf6291a83a143ecbd424e33b5222135f4a55e6ed8c57e364f94e4e8e357d5e8292a6ed3c32c8d374df7d9b68386593efb36c632d4b93ad7abf))
(b 207
(k 0x2644d3c4e30df354bfd39325e8bf3752b2317a9498a91a1256d2b36cbd50d092fd1b839bb5f056de682b54c783a366e97e1ba8b7d9bf47)
(b 192
(k 0xdd4a56b41d2b38d230f3416229189591a6eb7df65ed8c8889ebed073b4eb97a64126dd7d827d7a6e926fba383753e7f9a249bee5e6dabebf)
(k 0x13f292665ea991afb2227992f234c52bdf6d53c44a5fe1064eaf50d24d2129cc7789bea389498e990a31c58a4f93246820e5e992757adf0dd42506a6875234ed3b86593e46a0ca322d7abf7dd1507))))))
(b 159
(b 157
(k 0x2771d48d1b455293d49ca5694bfc2528f4755f091c61215a926e32f666065d1dc7212f6569181474790a732b62823642af27d5109f62ce553474cb2d61307)
(b 197
(k 0x20e88ad4df0df4f91d4448b5aaf42edaa25e5494e4993a47c1c32d524e91f0d08b3f9771104ece5464991eff5ab8c46dbe116e32428da7245c456a13e5ac1d050b582c44fb4750d46ceb37daa8d)
(b 77
(k 0x2468884e60ee346d0d8ead509454f53fd450e35ab1c3fd5e7aa5e408c675883ce48d5ab542f60e459067ea1a91a3adf)
(k 0x84b1cd54551f3f42754d4863b1b1c62bf115a85ab8cf56397a12388abdab6337c918e342462c8cfb57a5e828355fe71c1d05958b53c4fb206374f))))
(b 171
(b 182
(k 0x2e4b54e51540d353b49f0fd4c899214950992acfd1f77a06cb3446d80cb5f65b8d39779aa4fa9e97a07214142f532eb13217e30a0c994f95e0835fd15962642667e3aa5e32a0c8d6898afb)
(b 157
(k 0x2be8e9599451d5e9f92a65ca411aafa381d6674f4e4af256a6273214652940e7e32d3f091579324692b5f95c1ceb)
(k 0x94cad2140d4f09f2648d0754f9324991abfa2bed1141c05ecbdfe999595e9c853cbcf51ed1a10721758af4350529ceb5a93ed5)))
(b 183
(k 0x4cb6c959328ec1d1b0db83871ad499374c54de3a63890ad51d4e4d53ae76fd1b67ea362769c98b2b53c8b8697a276ff455212a41273b95a52a7c35c6ef)
(b 169
(k 0x2f657630d5958baa5d3cfd0b524cca5185ea7c93175524588b4a8539448b46cec2225537db6768b55e9d62225522d1b2451a99083ad51d29db6888b55e84fbec934451abf)
(k 0x88952bbb7c13f392fe1a889327d84e5c70d2f4c595ceceb18a8692d0bd4c90a9bce4754cd965ca5675851b14cb27cbf29e431d)))))),
(b 116
(b 74
(k 0x232df495394c5f696896bae2291a64969d66fa7298c6ce709f989d673c34e3)
(b 96
(k 0x7591665d1440c49475d66593e9944417d8e92503759964f9cf1b1398ea627390e6f93f0d)
(b 206
(k 0x7f37c91234b528c8b07da6546cb07f468a52a415d529941942152338df1140cb54d8889bc7540ccb2d516eb08b7da1a3247d1e491658e69f)
(k 0x9b8d9fc730eb4193e39a442356a4fa8c46cc6ad12d5aa1a8c946989f6439964fa2c308fa7d93e1f6eb32d314c8eb27d392b61a739c60cb41a447308375a1aa90f2a32b6f23f))))
(b 102
(b 160
(b 194
(k 0x4481569564fb39cad234226928c82bdad1b2847363d273f9f665d342732b2b88a7ca4a96a36658638ca926b0f97d836a247556838852969b458a34fe65856d24cb4e52508dbbc663681)
(k 0x123aece4565ee419c6ba841b2c6b1fc5d4fe7325691aea9da3657a6c6465aea9c98e0fe8115c9f32e9b2d015e9b194ac8132dee0d74d5f6465f5f7252922246b544fba698249ada2338524e5b11))
(b 111
(k 0x38a246b3ec4ee5a81a3a7d9be9aa228aa4ae5374418f2358ca0aa3ca0cc2465153ed25389bacb1258c8d644a727d9393ed9681)
(b 146
(k 0x1acae1fb05273921c1f3153fa0ea495a9288188ad424672a2a7635a3a9f)
(b 181
(k 0x26b4b4e5034ed1d115110758ca9e81c8d2513b1d6329c99292a2281)
(k 0x11d29a4f90640afb1941d354546b44425af78ca6a7d92e20c6137672197194749f5244e6268ca4afba2a2239cad0937bc65030ae9f182cb1964fbeec299)))))
(b 123
(b 100
(k 0x2ba343764689123869ea810c2bb22c488d630a76a389a7588ca054f48c2b9e5cab30eb39519599eca12a44095226976990b1919363ea76839160aa7d22dcab5)
(b 110
(k 0x1fe6a91bd53f455392d4053357a9ca4996a8d0a4cd5ea8e8b58ca6281c6c16b497aa768e8a124e7222d1f495f6eb)
(k 0x2a8a690a4c3ad32458ac9f66714ce77aa6ccb05775932448f640986b3075bec7f465360a64349916a91164991922c934442b6eb40a25322251924c813ad36b5)))
(b 130
(b 108
(k 0x12e3d9131d04fd651d1ed397bc653523622c7b14ce54d53b7c9332106f8cf619aa3290a72f508ec35d6298f647636599eb11)
(b 111
(k 0x758d644986459bd1913548d3208125c75234b90e8ca76cb0718c838bcc7b3ac9991822d02cb8e9ce9f)
(k 0x24c3d6b237a6d11464cb25c9907f47535536364891932d2127d1632c9922c9f4ba22a51ea3790d1e4f5465266192e12759465160f30d2653ea9)))
(b 186
(b 111
(k 0x37bacc306b60dd69b4545f32c32d4f204aa27a5d192d484a927da3225d9687)
(k 0xbb43a84fb0931acde4d86fbd4fea50f521cb54657612675ce4fb08d3fa467dbd56265a441d6a59cab2659f61612ea2a4990f3958a5c1fcf53ed6143a7a1574094ce524c713c98ea9))
(b 193
(b 74
(b 111
(k 0x9ac850d5253145427e2a86ce4205ef1922698a32fb0fb4d92e568f711)
(k 0x116b138cf51fcc130c465ca61a2271a724ba1aa50713ae1a222fb48d3539d32458b5a644b50289294eb0e29f31deaad26a6f8a69198e9d888d452d27cf31ea79b8ce2a9))
(b 81
(k 0x88acca924cbb2643d53644952434b34f93245d3420d52569121bb4748d3e63936729321ed67210ad869324f9525da5c15a9b609325d90d3d5627293e32cc15998e81)
(k 0x1848914acc8caa438d524c8fb2256688c841d55213f1959936811165496697)))
(k 0x35ce4b125c9f2048b2d4409867191932d16bb03d6867120576264e33687f3e91aa911d4f9124c9024b93b3dd2365952b3)))))))⟩⟩,
⟨⟨(b 94
(b 161
(b 104
(k 0xf2991d4734dc1e586478e6288b26ea14a11111ccdd1ae662bc73648f26d1112c8d6c1a06459f43e9067c9c232ce13e4f281)
(b 170
(k 0x32d11)
(b 192
(k 0xaf1aca31598aa2e82be4f14444c93a54b241b4de7d)
(k 0xa340c8f4a48b085578f22f942788ba5193a6487ab86237306fb0a2eb4a92a0a52879c678841c552938cf1819b65645b38c734a4db20c8f8c82055e7d3846d3253322e227b))))
(b 156
(b 170
(k 0x22edd2051123d0f44d29)
(b 104
(k 0xcf054c4a307d8bb7529384cf14c3247d8b9c2789ea8f0f94ece13c8ce719ba81)
(k 0x13a834d5eb173e5053ecf108bab502828a34eb8c38e767d9c28ba52479e35d07e91e6f94a0a6e90220aad274a371d1c223298ba1e6ea0b31)))
(b 146
(k 0x4654f17889ba6ba064ebd414581bd4f653a4305575474350711545dea8184edad434be52fd4c44c5594e95a0a190a629791a5f22ea394e989bc812b692f9)
(b 136
(k 0x4843353a829351eca77ac5c4d62f113744455a399ba13153c5c993d51e4ebc44c51e4e8de56a228ca5307)
(k 0x8ba74730ce7a8e62fbed071057da2e7e9ea839bc7a9e283a3c22eeb829ea3d51e519e24e83dbad174a43262e3dbd4f151d1a83c444955a1136694f117aa2a65a1a87a0edd)))))
(b 130
(b 161
(k 0xcb1bd1106545aa4cd1ecb9094b2d1e3d916a1047ca4fb4654957942ae87b669169b032cdcfa458ae47a8c4d8f62e8820ca9b28d5d2f47b3e888a6c8f2e59299)
(k 0x1ed36fb051a34791bc837da0b113c4f936c3ee5247841c149b1dc8f4c846a8c6b20516ed09d7d9d688a0a7c87ca759a4dc9b2a4952349d3e83eca68123cf92848d254169029d26d164147d3f532bd))
(b 124
(b 102
(b 141
(k 0x8ea1e83a2af7)
(k 0xf70523c99133468f24794e4c8fa8789cc3d75119bea074545506f707da291a8791e3c9451a5332759aab820df67b9755727532bd145459063c853c3c5e4fa459ef4541cf582bb521))
(b 104
(k 0x87a2d451bc8516c9d28443de2869da83933485fa242789ee0adb1fa89890c5cfd82b8c1bd1e358f60ba99418b63c94245820e2e7d1e502f7117465077ba0a579eadd)
(b 108
(k 0x38c8b07b1d9166e8ea3c90a4aa8481029c15067ba0e45892a27054a4f68d)
(b 92
(k 0x649bc793dc814941bdfa9f9328993a39aaebd20c8d37418e1a5e8de4ca527a9026e83e8c473264831e5eeaf0259e69a5ea6e2a840dd6bd254f9494dea1)
(k 0x102f70e547194af1f441dda7d8f917c7d7b9fa192291ac81374514521f6533dd0283af5523d83de5282af5333f46ec843ecf95ea669b9ee7e8e390975428b)))))
(b 136
(k 0x1bcbd22c8f06f43cc609e573d91690ab46b088bdc834cc95538c65e90f1bc378e6a7434f547abc2f8ce35aae41a8a5c8a4c45073e4fd3d4ed40cde0e6f92e64299)
(b 97
(b 76
(k 0x3acc323ca92843dae426d5e719f27e864bb4f54453140dee50a9c4b5ee7ea0a83a22bd)
(k 0xf9719f72107e106b9444a12791e0f72ea42a32e4f13f48f32841b8d114854e09ee33dcf6f543cbd1135e902455ee86a067ea2223419cca27916bd4c47b29d2587a42eb))
(b 160
(k 0xf728ee6830379e45b20eb233a6cc32540c711469da3c91137a3c514eb41833a6cdd378b6a722e14e79234a371a4a26ca76e91e22299a6cc3514a323dee7b)
(k 0x1ee8f29d113b4dd11e102854854e4aa727b26c41536136a77686523c4453647a0a6f5e9292148f1f48d445eeeb))))))),
(b 113
(b 157
(b 87
(k 0x20efd25ee53ad29474f7252b5831c1ea63dcfa7a9154a51f4fd393d6beaf03b63b153d8ed759fe6d96a235ea46c7f18c9741c0fe534b9467b2d67317)
(b 75
(k 0x20eb94ac75254a3075a7b5c35546e53ac2727b27d2e5184e60f47394f73f8faaf11a4b96a218fe12eeb3d48d284db2d6ce0eb6aa5c8328d5e1396a9ec9f3d58717)
(k 0x27271d4c0fe976a926519ea24d17172643f572539ee5a9268c91e4f92a5e8f74854645b74e5)))
(b 132
(b 154
(k 0x14d194a135c8ba2cc518c4e94e8304ca7506308b6bd27214f299ec494162e7da3a4848b90a8e9fa5e89232ce5511c4fb3193297)
(b 112
(k 0x1177f947392f48b045cb5db0518c2bd1af5)
(k 0x839fcfd10f7d9065391b2108b9fc6d62e729f03fa57075789d4ac0a6972355e50906959fe2e8784152e7f2348329df6ff1f67687f51506509172bd1af5)))
(b 182
(b 97
(k 0xca7b2544a5214e4fb4b8ca968e51550d6d96afd494bd05cca49e3f97a20c6522c7b29df6d107ea5df64491e7692a2369d25d7aeb)
(k 0x8b20ac28db4552b4e5053f8ed5ca6a1fe426b830a5c7b22ccd23632b45f6a3086a16728291690ad4eb))
(k 0x106f530c7723cb522c9f2427f90a5ad3c97))))
(b 125
(b 157
(b 134
(k 0x4844a48f579aa3f90e589471507f7ba526a946f52b40e26f30c6b2552e479465895b39)
(k 0xeb1942162e72abcc50a0abc612f5ca046a16e699abcad8bc7c5783dabd47195ca9994e06b2ca274707b46a9ca124272a72439ea858b97ac3))
(b 142
(b 120
(k 0x92a34bd21dd69ca071112935926998855790e0d7395e94ef70ba4882ea751a1d66b5e9424b8931ac9189959235394445b25cff2850b17)
(b 116
(k 0x4eb95053dc414ba949fd3508995622968d6eb1228894626f394a53f4d545225ba0ff294453afb)
(k 0x8ba0d0a4919407135ccdf6dd47c889463d5293ecd69d31428d1a41a3e3891e07182bed2e1ea9c9d68f3ec974b50a07f20c8f2e9ac7d21c97115af9c43d90638a153aaf)))
(b 177
(b 92
(k 0x20aff05ece55a9293243a2a42a06eb29c9335cf504e54317759ae539cac325c7f9ea9ca8e758f540d235dd1d4e5071f50aaf)
(k 0xe548af4b1374930fe5eb0ca7272629625e95a6b9d6484ff4b4d70a16195a5ebad1536b543ecfe729174154720c36b5c7d0a3c54da655797aa3))
(k 0xff154e4fb2c5212f4275055e9f6909ca53a6445cff57a1a7294e6b926908af28ea7c5d2b7a9f62bcad17a9d4848535cc5053a14714697a72b0dd6d5))))
(b 179
k0
(b 121
(b 149
(k 0x86a52c33f52d444972f46122ca331c1371d58cfb61835e9e92ce541274df2f515759dad5242a084e53e3d9468aabcbd6b86a95f4137c6b1bc872f586ef)
(k 0x6b9b41ba896f844b0daa77cbcc71266f9122b94663a5a8f8fb28dba4e4f528dae4ec8c256715797a21af54a44921a3092257a75be5198ef7))
(k 0x242ef37c2256a6f9ff233ec1350a8ea9ea394e13f94a1a4d29dde518faf7)))))⟩,
⟨(b 116
(b 181
(b 168
(k 0x1846f27459652670fc0fe9a968c6aaadb81141458deb5)
(b 159
(k 0xae613345565e0ea9720c792448b7099abb23ab28a73914a809a61d5564e92210a635096a448852759b6f)
(k 0x2aca928456a3e959d5492d4948669d4ab1ac4d2747d286de9909b5490a489424192e4eb7c556e6a7a925b52d556560fc9726c8b28686bb)))
(b 167
(b 193
(k 0x6b1d4cd51c910e55e46bb9a569b89bb94cd328534892e990e524497274a6df)
(k 0x1365493a459324bcb5371436fa4b3f1164ba1e9b83299e7ebb47c489764ba76116bb2467e56c4c29835aeca12447d1d48bb79514a555878b7d854960d555640f38f4d8fe5592f514a67f2b))
(b 159
(k 0x8b5da522859b3913b2347d3743c5da1eb78de31858d648b9c96b2b)
(b 171
(k 0x1771327eb9aa6898afa953f95a8648a647d4cc546569ca670d48c12f9cc4d33b7982106b72c48b2767ecd)
(k 0x44a9a9922d5595c3d39335231375bd339c89ca2ca126d9b1301956b0f4ca725d99a918bb5cc5aa72b6a2e2703)))))
(b 130
(k 0x54a927a9426f1065091b132279769593b011d4f54d8ae05dc6ed227b3237cc52f290973791661ce4394f66693a3592b46d1d48c8b1d5e60959aeb28dd96025092b605eaad)
(b 123
(b 181
(b 196
(k 0x2ecab156a91aca530c3f8de7a9567987eb1)
(k 0x50cf3454a0c0c90a6a95bd437cb540962418206029b284932249937986153032ecb53d4890bb7996a55cacff49152509025581faa4bb12f5dd952d4d85bcfadf3cd6329))
(k 0x45a6f0305da6e7e45a66589428ac042656e559ca0f55bac4c326c22dea40aaca52d5e6868949ea9d956b113f5d956379ea9b2842ad164097687a6694a66032b))
(b 186
(b 164
(k 0x44c2d30195cfd1f48d570f698adf330cef5)
(k 0x1632b266a4a2a84a4689a1e799ea6f25c12b188d62e94ca180a3e87a46898e5334bb4ac6d2846b849fc162f5958359363f4c48319c5d13c8aa565da5cb144e0329))
(b 193
(b 74
(k 0xdf95a630f15a8d8a691a3e8793a33ab295bd448c9e9d82ceb323489c23dc247da920b3319bcfb4d92e5955a2b2ad2a48b2c4974c65301)
(k 0x66bd6aec14bd3f3855f394a6a72979ea949c256c6d2b17e9d9c259860ab4b166c244d95a136a92caad1fa625a96209166ac4c106f5895a9b409292c46f204ad2a52f01))
(k 0x272b116279a925ac6c4f09fc05ca1013acfc89265393d6562acc326cf52c6367f)))))),
⟨(b 112
(b 141
(b 89
(k 0x76b2d3922cdf071ce5fa76a428da8a7f94e2a6a721b3937d457c9943e4a7169168d9e446dbe65898c349f2454b1695e539bc1117ececffb79113f53513981a1af19f93b3f61e51)
(k 0xed234ff3e47c9c6768fe1c6fd659fe08251244ff42c7953a54af09d86996539dab7))
(b 81
(b 149
(k 0x9c9e247996e311d84bb410ea74e4e346e76ff)
(k 0x47c9d2bcff0a73093a3993b27c9d23d5e7d2040d529dfe519da463e4f542453bfe16950f5278c63093a15d0d3e54f85853ca29d446361db0341c12a9d1cca2274735d8c6ff3e67689))
(b 91
(k 0x13529c911da8484ecedfe7cb941ed4e4088245922b7)
(b 136
(k 0x2228914eb74245b2744e88e5b8b6849840e64e8a4faaf2042ecc240a167f9be7c82bcc76f29c459764ecec8da1adf7ea4e6503290d4e499364f92a14e4f92a2c916892bd3a8f90251)
(b 146
(k 0x952bc4593a579026f245091ca88a3e84a9e2768917c9b1647d4e9449392253a1245a9e8da764e91b3953947c2ecc33b23d110519dbf49144829e294798d092755e65)
(k 0x244a72742ed3a9791e84a24952045be6e84976a79fe7caae4f54f4c636938bb5c5392bd2718daa58d2753dea65))))))
(b 142
(b 141
(k 0x6fa2a7246bec20cfd4e91ab7434c33fc2070d3eabcf9)
(k 0x112eb0fd3eabc9b28ca5039bad9a3d4275d6b5ac6cd889f28d09cb0d3e8894a1e47d3348d57a1e518932748328d6eff10323d5e7e9764d93e8ea1e7c94adb))
(b 132
(k 0x484ed43c747b3d49b24c2750657bac9f43c2bd0f9c8274f24f986bb2ddd6ff088bd4fb29d070c33ad4e41bfd9a3283b4f6a72c49d3d56e8d)
(k 0x9cb8ced26d0f1c68d20cdd1c6529964193e68832abca7465b71d22c909e27c9f61395791add4f9da21e489464f94e46abc9b295fe7ab1ceb)))),
(b 157
(k 0x36c1b7099a84797adb2dde690a9307434137296199e13f4cbfd1941d0928cf55c96e0ab074343cd1e4c926792351914796a3a619370957b8ceb)
(b 159
(k 0x28e8e8a29c90604ed1d2b3fc45b6989f67f9daaf1fe09d21e42379fee3579ea23ae30febd4ac9b20d4a2225d9fee349b54eb)
(b 171
(b 182
(k 0x4e84ea0ab15292a4c976fb3b47b4b45c94e7cb442ed364e8963d94e3792a4395e1fcfb0bf26622bd354ed529a2eb36c3f90a7c97e51a526a8a7105a7a5e6196e53a35f721)
(b 142
(k 0xaf13a57a8e4989fac410ab1aca952f024a0d4abd75c448894a3892a3c84694b35415115e895a9440d4a46a5643ac5bafb)
(k 0x2e4932dce34bd2329c7d9d632a0a5387dc0d3936cbd5191f27049d1452a4e14f4f90a5eeb7da22a3a72d5)))
(b 163
(k 0x57b8c9d97a12b38abdc676b5426abd839ba86a066db7cf10e386a463fd554e49b36cbd40e0e14f8ca6e9da7e97b74bd7dafc15e7f909be0a558bed1523c7b28dba13aa36d94e689db1d)
(k 0x13f09975af4dd09978c7cd529417aa57d96e75a4e02aa66568d3b49b3ac936a852af4eb8e89b1d4b929d394757f2f)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x42440100800000000000000000000000000000, 0x40000000000000000000000000008200881a00c0000800000000000000000000000000) ∧
ClosedState 279 (0x800000042040100080000000000000000000000000000, 0x40000000000000000000000000008000889a80c8a10800000000000000000000000000)) ∧
(ClosedState 279 (0x42840100000000000000000000000000000000, 0x40000000000000000000000000008000885a00c4a10800000000000000000000000000) ∧
ClosedState 279 (0x2000048040102000000000000000000000000000000, 0x40000000000000000000000000008000a29a00c0800000000000000000000000000000))) ∧
((ClosedState 279 (0x42040100080000000000000000000000000000, 0x40000000000000000000000088008080889a80c8800800000000000000000000000000) ∧
ClosedState 279 (0x42040108000000000000000000000000000000, 0x40000000000000000000000008208200a89a80e0820800000000000000000000000000)) ∧
(ClosedState 279 (0x42040100800040000000000000000000000000, 0x40000000000000000000000000008000885a00c4210800000000000000000000000000) ∧
ClosedState 279 (0x8048040102000000000000000000000000000000, 0x40000000000000000000000000020004a21a00d0800000000000000000000000000000)))) ∧
(((ClosedState 279 (0x42040100a00000000000000000000000000000, 0x40000000000000000000000808008000885a00c4010800000000000000000000000000) ∧
ClosedState 279 (0x48040102800000000000000000000000000000, 0x40000000000000000000000000020004a21a00d0000000000000000000000000000000)) ∧
(ClosedState 279 (0x20042048100010000000000000000000000000000, 0x40000000000000000000000000008000889a00c0800800000000000000000000000000) ∧
ClosedState 279 (0x2000048040102800000000000000000000000000000, 0x40000000000000000000000000008000829a00c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x800000042040100090000000000000000000000000000, 0x40000000000000000000000000008000889a80c8800800000000000000000000000000) ∧
ClosedState 279 (0x20042041108000000000000000000000000000000, 0x40000000000000000000000000008020889a80c0a00800000000000000000000000000)) ∧
(ClosedState 279 (0x42840100010020000000000000000000000000, 0x40000000000000000000000000008000881a00c2a00800000000000000000000000000) ∧
ClosedState 279 (0x8042040100080000000000000000000000000000, 0x40000000000000000000000088008000889a80c8800800000000000000000000000000))))) :=
⟨⟨⟨⟨(b 166
(b 179
(b 104
(b 188
(k 0x3767aad33c732c6a79e41e60656a7a8516e2899a328de6d94247d2b53cf26ea741ad4a3d8f2578e64d836c4526bf)
(k 0x13d6240fd062b8be4d8f64e8f3415141acf247a9ec88889e48f2786e2f9469e84ecf2509ba86a754f4f4fe1baa9c855b590f24e93790aaa6447f4867afb))
(b 108
(b 160
(k 0x20d026196ef32145bafd0547c2cb3b89a5661a3e790a1518f29d)
(k 0x20c8124c5b9022b319505391bdba4293a50cdc3028331e72bc9b68c84ea0c9ba097f0d0858f96e05d798f2834ea561bd7e27aaf275bb29))
(b 99
(b 125
(k 0x284a523c0ae8d8ca727d90652a8c359025daf4c3)
(k 0x13b2fc0cb115f9ba5096f3704da94de2991e4a8fa5bca417eb74996a518a6cac9526c833c88f1fd1953d42f51760eeb71bcbf1fd262329b14d6b0d))
(b 117
(k 0xa52d42366e66a1a9ca520aeaf6e97a0de57a43294e51915c4f4af27bec37c36229b10613d19889baa32dcc30952dd118c8de9498693)
(b 102
(k 0xaf4ecdd11e959f611a8f1ed1f564a5444938c9bacd53c2363e229f650815e9b1947c7f8896ef5)
(b 81
(k 0x12924c8331c8530c2337f6490612d8e21ac988a3c10d1e3fa8a1114dc646f4e47f24c735961ab52ecbd0819589282986a5)
(k 0x5a89e3792a4991e5b94a5eb242526147926c30dd4a84650688b243eb755e9e97a33d427f15e9e93623cb526c8d16aa13363285)))))))
(b 143
(b 99
(k 0x129abc34f9465111572f66eb3c3c8d3a44edd2a7a7e92c1488a529d97b1f125ab99e649465ea6605ea66aea9a785ec466e234ad2f42b64a5194e5ed663f0b)
(b 169
(k 0x74a8547471e4f333c23298a8caf74874ab4f28d09341a3272885a467950cfb5799a265465a97ac9)
(b 183
(k 0x949e4850f2a74e4b5464cf2ecbd04cc2cf2749295e94e8caa4576728c8f266a8c579023c879ca50b46976ad)
(k 0xf394c35034650f090a65f63f92624e524693744d233a63226e6d3cc793250f15a8d4084a55246c35033a5132271947cec4dd7e8599e3ca429193774a1a232a32f47d234bb51e2711))))
(b 173
(b 183
(b 188
(k 0x95aa53d2f4275364ed4e4cb44ad494276065797a56897a36c75d126579325393a628af2750d469774f)
(k 0x51cfea6a4a88da4bd4f53110d5494e4351e5189b09d9da9ea3aa7214dd45444fe1d3255697b59))
(k 0x1265a9e49b2f4b7234a30a35e94e14f31515f6568b72b53729c24e8a9da9e539ba62a76530f09d7daae56986f9))
(b 176
(k 0x26e7b3750d314340fe99cad2174c7ca719217a51d35634ed3124e6e095a757b990de93948535472b7484ada32928d4f0f)
(b 164
(k 0x4cd074849d44c4ac9d86a32f9375050c9829525395a5b98a08d94a8b2b4dd47465333142f51a62ced3a2529b2b53328dbb0f)
(b 170
(k 0xa7d1cff695e5d32109dc4cb748cf943cdd74ce53112baea7682aa6648a9c7df2a7a271928e4aa4a14f64cae1e28ea10bd234e32b48c11aad95a8e4ecede729)
(k 0x61cbd159c97e98a468cbe443537276729890d4be32538b753d370bd95a9e9996e4aa74ad94c3c9d89dab49b9c93a9897a1574ee1b334bd234ae52f3)))))))
(b 141
(b 164
(b 179
(k 0x45ca4b74dccd1ec832f466a8d0d0814593a41a9c27294cf55a4193a4d8889f546107453346f1e54e86a3426f393e91153a1aaf15a238b69089d418b2a9e22ae94693)
(k 0x8b5f912a542c0828d458fa8693a498710cc9d4446f5384851a538fb454cd4f4c5112740e28d3e93a538ea41cdd462b41f5069d2a4a35e86f234b7254934349b09496d36419465e8e2a564c3caf))
(b 160
(k 0x28f4132429b1957a92928a6a3d1989a3e53c9d29044a6d6a0deb529cad28d118f93a9b826eb279106a33254d26aad4a64f0b)
(b 170
(k 0x56c96af211bd112f53324a51a229097aa7838a8d1b0f222a6a0a8788555c9d1bc8d43e7229c9d2dc5694e8d254af292934464317)
(k 0x51d112f4af4dd2f4742748d284af24e3288892a8c9329e17aa6ad29d112764317))))
(b 136
(b 159
(b 170
(k 0x8f4a88b56c354748ca0ad24ea4256a9cbd038a74a1204afab856c863e918952b54722c9d484a0a66a748e7729)
(k 0x4a45395a4e8ee2049329e530d2f429ed68f82753692d253944d297a95e14f53a6a57d25294e4509ea94a72b5a3ead0a740a9650a761a90c5d05))
(b 163
(b 99
(k 0x99a7679232bd40c9515795a1aa9a3e12b3c9c495286770714e64a76284b52f57e0f33b29e3e4ed595ad272fca4a9e5717)
(k 0xcf10d4ccf31f4dd2b2fc56c94bd2567aa6282a4a9ba3267c2c1929947a0a8c97a5690a6797e6694e1924ad4ccd8fc1c8f90a03ca0692a72859e9d9924157f17))
(k 0x9b57a67272566789b4463e97a6e23e9495e93264b764c2c11199abd924e842abd192746f17c7f49976256cf2fc9d5e44093a8f90a9597f4953814f132fc5f7f49c3ca755b17)))
(b 116
(b 164
(k 0x9ca34af4dc4a6726693289a0428d9a548fa898bf9bc141bd9217ea314ac92ed0b66843d32a344c73204af2866f110b5a948d3153b2661e4de2e8ca0a8599a257172650f0992361e8bcde229d)
(b 159
(k 0x1290e2659765a98a5095e12b33275274ec1ac73479c52394c1ceb45537384e5)
(b 163
(k 0x196a3135419d32550c09d83cad9a54a1e98a3a27725475314ad2343dd2a1a3e89a6f3913a28c55d4a2b9769d414cb6695210751a74a94bd3289a868f90509d5095e5fc5d2f47c9948dd319)
(k 0x2742af354e83faeca388a47392bc2233b4ec7c0e28d266565fc3c11abf9b9323c9528986b2d51d046a764a5aa3aa3a0e8fa6f1906d70a2e379325f95257c45d305))))
(b 121
(b 159
(k 0xa6a8df694a2d150af2768e4596e4ccaf4965293c1c9ca528ea0e7da46978ad5b84cd36e54953b0d3d513)
(k 0xbb88857a54ad28c5a4ff112de431f09d51c3c1171f4ac0d3749c26651c7d2b888a312b93a6e8fc46169196e4e95af513788902978032904dacd93a8ca9206269196e11651a761efb))
(b 176
(b 91
(b 164
(k 0x3850b2bcd14dd130f55794e2d2c942d21344f515b9cadb1351c9c26d3b29e6f0f051d349329d9a9ea4213989a774d7a9494e61a2ca9ed2d0f53451ce66f17)
(b 160
(b 179
(k 0xbfaba9aa3a0b6b129aba8f6349d1f052c659e8fa429b894cdd195fd2c4651f6797e565394854974ceca391e8c89b28cb54867313296b1a4ea6a5a948949e5132feaf2b)
(k 0x9588cad50597a52c92fd3b3a5254dd13085a6ccd6497e23d3926d4189a524ec9c26ab55061651a271f))
(k 0x2531f44c4e6265f93b1743c17ec93791f050b2ad62e2c71790926a8a9645e1e15751a1f6b1599d85ad257e57a271782a16e9)))
(b 179
(k 0x23d0509ba9516499464293afb4a50708ca4cba0a5a4d7ea3a765d9b8b7ce5291f647d35195054789bd424e9211e3fad6720feb52ec5f1d47b1bc58e92b6a8290a4dea292934846f2fe0ae9)
(k 0x1373a52f09bb45f71326e67a160bf4995efb23d294662727)))
(b 163
(k 0x37a74e920ca313b7484ed5a8341e1a89a6f3920a08179ab45691ee98bbd44ea5a7a89d3d6929b9133a5434de0b19)
(b 159
(k 0x56a044ee4294c1d1d415274dd151065a93a6587ac5d291bd2131d5a45d074a5270d)
(k 0x4ec1cca32b47f2be424198f053ad0d23e2ee91d228cbf29e9da1ae951cc703da3c81b8aca498caa3987138ba52f5))))))))),
(b 122
(b 105
(b 166
(k 0x3fb0c4b0bab08f2252ef9589ca247912505a790a6f2dc15f1f3f4794acca1ad4f5b84f6e3210f22eca453c863fce5869f)
(k 0xb7194484ca79a848323430e1a948f1909e68cb8c53a161e4ed1948d20d124d85b1bc655096e25bd43787e9e5051de4293e65718fe5b832a7c8b1bd421a47947c551d45d0922e9952ecb))
(b 91
(k 0x2869e6523e579420caef30a22828ab09037b0c75538fa124ef4a95e792dc44e0a249865ba448f8e6142f527d86489fe0929722c915bbcc1ad6e85)
(b 98
(k 0x1ea82a3688a24af0de7fbb42732f6f90e48a5c21e723d9ea399be4f9e63fc3fcc23fa7d86a1)
(b 84
(b 101
(k 0x8fca4ed4b487444df0ef8fa9f2124a659be96a431d0ca3a92297889c852aa7882cbc47c4265254f21decb12cff095329bc909fe77a1cab39)
(k 0x892dcef21491254065a3b0d3e4892aff3b41953e3690e11f4f994f28890a4893932c3bc5d84a7d6e97))
(k 0xcb15e32b8cdf13e65916969be57972a13b42950e7f83cb0d2b15e9092265a56e32dd3e7684e5214f9f6c30cb32a2ced2e54263)))))
(b 132
(b 154
(b 166
(b 196
(k 0x2255928425e3e4ea541ad7a13a9490b4f535454ec31d94a54badc528ca4f8e62763f174a7a156e83)
(b 184
(k 0x4253d4ec9d5649316ead0a785a3e46ab2a3829709b8a52a19fa971fca927d6f4f13d8f8aa896970fca727d6e83)
(k 0xb7061d3d3bc08879ea26fb47c9f4352d0a7994a18fab29693d515434acbd5642a53e25d0a4ed3d6f29)))
(b 116
(k 0x1faa90fd9cadccd24484a54a13cc928ae2d8c694917451359c93915cf394bbc16e449fcc616efd3bd06a5)
(b 156
(k 0x96bbc4e4ba1fadd055945ba0a9689695ddea714a539423992a4e89ec150693)
(b 171
(b 86
(k 0x2166b455644ebed3d474c09265394b4144c2853e13e509768a2748552a27393bc13b0b285ae25c6d0c49d184c094e9e95a855b8a7d353d5163f21)
(k 0x46e9eb744c9514d27e4256a82ef06d909ea899f692a1a22e72a109353889286429c94a4754125b213ed652952a1134f22c731ecef1acfb0b9c75819c86d1749d1fa108825791285a7c856e97))
(k 0x1267790a79a243bcf33594a2e82abf4f34293ab70c37e9d22dde69d93a1070530c9f0676ba0a32a4e4aa1)))))
(b 105
(b 101
(k 0x3fc3541a1c8b1946f1253fd1f29a6a0aa756b93a2f85d104ca93)
(b 113
(k 0xfe4190aff)
(b 89
(k 0x23e51234850938895ca520c1d69e53c750c68544c5d3c9d28f94ac307942a740794b986637f8834f8ae4594e7a89aa224192d2665)
(k 0x49b8c3029341bfc6f3d4779fa5e8de76a227a84f994c329dfe7d))))
(b 91
(b 166
(k 0x29c9727ca11424b99e732b479083508f2c32448894e3e95a4892419b1f9da74850124fe358da48bcc9d4b9065382bcc6668824ea5ca74293eb7)
(b 157
(k 0x4aabca74ecf30a784a1ac30f33e99a50922d71da12e36a24a1336124299f1f02be727b8493eb7)
(b 94
(k 0x112f31ad3b2bd1f23ecd284650aa448f26799a50a5485)
(b 184
(k 0x47d0511157a76f546c58e1288bed2f3e4226765095e2c7115b92af3)
(k 0x2750ea12dc12df67a824c253e138c63dd14851423a96e4f93b2dde64a90b3310d79a2a769f688850b0caf27dea284354a90a6f)))))
(b 84
(b 196
(b 101
(k 0x274f508b2546a909864b9bc39a1c39a7c13b592dc954b9ae7b)
(k 0x1df454f9be7f986833b4af0ff4e8c65790e0b18a9bcff18c734a96ebd0c6268764e8e627d063d818e22af19a3da752a3cc5d1b453244e92743f2142e8fd41d0a749de4894a4a9ed6e97))
(b 189
(k 0x22b114b49327cf51ea96a3e7796eed0b7254c3949f689a7644e22ff)
(b 203
(b 166
(k 0x793f51f0c22e8f289c245ba769d032abd3a3a94a7e84b5fa6d5092a4849d4b4f34f)
(k 0x83ba4fd508f32504bba69e4ec6c25dbe96a2a126837ac445251147cef8a8328f2937abb43f62a7aa8a8995e9099a50915514f50fb4bc869e485414b4ed3d5df09))
(k 0x1214bc6c6f4552d21c6faf48abb525))))
(k 0x2c4275064a94a37916df12d4ba2a870f25096e275069f06ba54654253e1125bc852e768ff27c8b2f4ad0794f97a7f8ca952dc2f511579266687f9ad6e52a5e5663)))))
(b 142
(b 176
(b 87
(k 0xac9f6a4a3303424f53a4126cd46bac3f89d1fd2e3791a5798739)
(b 177
(k 0x891e491284245f674a329526e94a1aa547c47d2e9f92217a9125c794a87f25cc31e54b39)
(k 0x12750ce93ad3747d093f4494ac40d9eb7a8613733485d29b9d697886bfcf53ae3e95cec1e5fa9ba566791f74874a564e52874a84910bd529429d33c6a099bed12973a4b7244a5335292f49363)))
(b 113
(k 0x3ccbd0bd7e9b61df0d484fb4b94e45c74a784fbfd1b4ea86489428ca5645c0c154857ea564e942928fb5ebac25d451b49d7987fbcc9248856922ff3a5de15aff3a50a8d)
(b 99
(b 166
(k 0x27c931aca713b35a34ad2f417506328f25e8418d6893794227290a3294a0cbd298959e4831ad4e7f1e68f8921ad0a4acaf2869e242db466769b)
(b 171
(k 0x892553347d19294cd06baca6c529223c97a579436311f41844c7ccd294fe3494247ca512536124af284e53f4ab4f2341fc794a9ca107451e4a53946f4491a206832347925d9a85)
(k 0x3fa5c931741fd422e9362a99b1b23426dd27da528da16759fa52af446833672512848d7c8ba26ca555ca1155fa1fa892555746ca139606db)))
(b 120
(k 0x27e127d085244792f50646abc0f3038491aa72947e89329c8d2b5fe7483f93e758df39485292b49340c41a0675a9e1252a243c8ce0ff20e729094cfe4f926089849071d40c9329cbaa1)
(b 183
(b 71
(k 0x1f5fe9b2c4a512e13685126129da569291a890ef7594e6da567f9269d9e4bd0a73fc93428f229d394b97aaf)
(k 0x254ad214f540d1907ea559e56b6d2512abd0cf20d3e4d91245a8e669269a9293fcdb5397a73))
(k 0x7f53a2c21aef9ca42972f436d364752e5e9f227c5794e971f645a84bd0fb3394e4589f74a325ea567673))))))
(b 87
(b 156
(k 0x1fa9b1cd7f53c29c7320d12859394aab226e8942ccb1f23a11653bf44bd4f092b4cd7591a7a952b7)
(b 146
(k 0x3fe5290a3296a6c32cf24f8fa14ecb1bcfd27cca8c95a43aa4396524389cb5c654a51f4653e2331f2bca929d971d)
(b 166
(k 0x5bd64ad50447e8a5bac29eab29bae3291363987f6195aac8c325c8d5bce519)
(k 0xeb7e9d22e92646adc11ab747dd62d92e4da3a658de7a88fc85630b74ba3eab93f1d4b6528c827d06ac99b1f0ad41b5cc302eb2c7b0fd2e56962469eab79cc24a9))))
(b 105
k0
(b 82
(b 171
(k 0x94a729726c252af4b95a194ed4654153879acc7c272e55090653936d701fd4e794e512c31160aaa5254652452e5689ca5ca72b51ab7)
(k 0xe9285374ac8d3cc11b21a4a5665835d169f26e727aa3256b8c26dfa39894ab473194a18f84bbf56eed11f0c4794ed2b4ba322a850c7c9b399724895a2bcad3f56e252892dd4107944ce586ff))
(b 196
(k 0x9b1ad2e4594a3f95a5ccb4cb15c5cd424494a7a95a1d7091bccb1d6793d4ff17acf4aab31f0894d821e3a7f26d4256b0c1f52e459fe7a91ab7)
(k 0x5ea1ccb3fc1bc8d3feb24da32f53ac0a130cfe6f8aa5a46a1a4d884a6dea7585b9fc9108d5b8df2b3adff291d68a84752e732b421cca9b969967a8cb24d6eed))))))))⟩,
⟨(b 132
(b 115
(b 166
(b 105
(k 0x24c44e2e96a3e6553d0d038a4c87858a7a4e2e9d043a9cd63189327c7121d17418832f4ad21e721073b0875ea9e712868f05)
(k 0x9d14f4ebcc29e768993e569071722e4ea3e14f13274c982839c5cfb14f90a7a9da5b0523e9d3fd1c222792552e46912358e241882a0caf4f95a1ac9710638a7c872f53b39))
(b 160
(k 0x7112a448e2932648b125469254e449c450b27cfe4151154a844d62e85962ed)
(b 94
(k 0x29ea3bed2b2344853a74a328ba2a7ea5279b8c4b552749e6469f64949eaaaacac2b6a6a9bbecc91c411aaf95bcc95942fd90c442a62e799f2859f6ed)
(b 100
(k 0x5163a8329c8d23a10613b0d454e2f32a4e90579e4e239a76fd9c8f941d1f20a6193a4abccd790a32e3)
(b 88
(k 0x17a53bf5051bc4b8f33f57a929428d94e29ddb153ec20d2e9285494f0508d61bcc631c5c721)
(k 0x2226b2a4c3284d73b43e51b4e9fa6bac4444a73f98614ea14ac7111129e0a25689c45f68f99225693a269dc45e67ca36427b))))))
(b 109
(b 166
(b 116
(k 0xaf394c5293ed111c4275324891a13a37ce5194a5314792e0b291a748d439ac0d68f5690e3c9114e52e3983cd1b113a54f4249948cfe63)
(k 0x15b233e53b47d0914382a2e539f284a344e93e4490e48c3dcc67143d260f2f7445171fd0f0e28d47815d527943c7f08fa4294a226b2b9268d1ed4ec9))
(b 160
(b 161
(k 0x4ad7d3ed2548ca7ab30d09119527498f71129e7d849d65238694782a4e43622c9)
(k 0x11709d4d92745c8f30cf328674a0a8f9e695a4d1a56c44379473eca293649a573558c58e6649c449546c2445e569aa1626cc924e22ed))
(b 178
(b 161
(k 0x439fcb135c9125c630a0c250a2ea4e079539ec7111135a4c874689f1bc4b11e934151121cb14eb0c11e7929e6682a8a10d9cdf48f564de87a2238c9d414c344526c9)
(b 156
(k 0x4ee5635a5c408f684a8cc91393fac49343cbd)
(k 0x1232f53a46a870512b94a828ea0b0947c1398ba5cf64991a5ea3a93c4445d4f25e723ca226484e52e42a9e8eb0e1250bf40714ecad3750d093f4852a5c65884ed62a4a626f35d7af9)))
(b 184
(b 146
(k 0x9a99aa7c149da3a8ba0e0f69b888a7d1d394748d82bcd0b095a5d091e4c36694e42952f9)
(k 0x3ec7d9266181c53a49a5de711324fd3e410ec39c8474e23fb0c551844b24d0f26d2e6481c68ec321c85265394451b09))
(k 0x434212738e9f26483fb24d746453e3abeab30d2c5ef3941c9311d3f57a74a8685a124694286a4a49884a1ebd29c9376cb511)))))
(b 123
(k 0xa90797ba4261ac51120c538455ca9d1cc85244a929dee7ea7ce31ec8121cff28c991f610f4ebec7f4bd2347c988c651a470546dfe849fabd)
(k 0xf91bc15c8d3e5523f895275464e4fb444c6ff043c249d24ca1528f209d7ac247925d6251871a4d5a769fe10e7fa74ed3ccfb5eb349f))))
(b 102
(b 187
(b 121
(b 160
(k 0xeb1112b1d49388bcd3b4b51f216cf095994f354a1248b5ccb0837ba462566547d034e4f94566a799f60e25698d191e4cd20e22af)
(k 0x79b2cfb04faa4ca1f6e51d4cf3cd021e6cb6ba228b2bc2231557b8c445e65791acd08dce52b474d1445f6e9))
(b 109
(b 91
(k 0x68a9cfb4e4992e487212cd3a4888a295d6b20c72319054d5393dcd745cf33ecba1c6c9408479c4a749bd4749ea106f53a4aaa06a7334e58492e1054194ec94ac7947cf37b87d20c8ca9ddacb)
(b 71
(k 0x71444659424b9ca889264fc24c90a73c97264bdc64a2a9c93ee3038b2d4e1069ab2dea9c9c64c926ed)
(k 0x38b2c55d967aa220ba991f48540c913d471848188e64793ec9204a9215ee8311e4299a889c628af7334fa409e4205ea4e4813e90a889ae6c8e6a1)))
(b 123
(k 0xcb38c991163ed1b22c8790299659e6bd2a4b1)
(k 0x8d56d1d1d264932a49f2c4479621d3390992568a8dbec255f6cb4b5155ea22cf344133038488f50847a0b0946868a855a2727cb3c9140d093cd7a88962cd))))
(b 160
k0
(b 177
(b 121
(k 0xb3bfc8904c5d3117fbcc7da8ad74ad1533d093e52d08d2b5da7da127c9aecb)
(k 0x465fe99344fb24ccb2b47f92a4c94a9694565af4ed4441394cc260a47926719da284d124cff56a22528e5040bb5054692a7c932cb294f35eb34b1))
(b 124
(b 109
(k 0x3ec8f99279a129bbdc40906428c63cbb4425423889d1cdda28a9d24479494ed20aa2c2506993147c9e64b6127da0acd)
(k 0x10650bdced072469a2418ba4ba0acd33c1c4cf8d92a1c48d0ba91254236fb3ea05920e245a3495628408b238a74258bacf4fd323cd05235093e43cd027ca759abd))
(k 0x57bb4c53e4fd4445c94a1f284a22cd264f757876abcd762c54bd2720994eb24d715c4bdf629f053cc4ebf4f99cb3d7a0af719f73962a7c272cd1058498afb25c8f5255e1063fa3247c24f725d72d1)))))
(b 121
k0
(b 97
(b 182
(b 116
(b 154
(k 0x9d47ed25d23c811764e99274a4efb13746d3af729e6493a8991f3257949c8d9769fa274f3467250cc944e230508da74ba4f865274415112ea455e52a2709)
(b 124
(k 0x328fe096af479a2b9025cd55948c5f4e92a414fd5da2c2360a8f99a5d9924150f157a9a7e8292ccd21e7bc548111b76a0b453453a83)
(k 0x7eb3caf4fcd7274f70af378f96790f334c933c635c9af153ed450574d55e1fa57679026488da729d205f61f7396ba7c4e8275f68327c9723c7f579eed1)))
(b 115
(k 0x43bb49d395052551129e76a3e88a42aba86af082bac734452f2532482a2a76a5a5092e107572848b09d3892e6f658276ae4dc4642fd)
(b 109
(b 171
(k 0x68c45d643a42c92748f0e69f2c4278de2b841b448982a5220d3a068bacbb392252947ae40ca955c8919ca7b1cc954787f09d159223f92e90c1506cb)
(k 0x196fd4953732543235110a7a74fb759fa7caae13a6565bb423e8d5c841cdc8727c7b2c53a13e6f1c43338c5123427d3a23c9f1ce0a8344592f7))
(k 0x49412d76a1ceb485056694a549b210eed284973dce3a08ed7e9093349d6887123443ceb275ee7ea428325a7eb8ced64ae49f))))
(b 115
(k 0x3b53b4948d1ac951e43adda819fa909431f2f41d6fb5eb5c5ea423da5a539266ba063fd2575c441f71b4452e4d952818fb21ca9254fd40dfe454ff0fba2a2281ab2eb32d7b05)
(b 125
(k 0x8d087768de1fe9d9b51e1fe6d82a3eb92943ac89509c64bab41ad3f7f9f63ed032460a32cff67822ccb2d1397d99e81c15111e5d6bd)
(k 0x7fbe50946ccb12e4a9da7e84f5d69ca1efb3f5033e4b3a6eff5e962cf))))
(k 0x3fc9338c8732cad14a7994265a061529f2359e75922bd29cc3040d7a42b2d424449524d5a6185cbaccb2f4cf25c9b4690e09135af4a71fc8b25c5e9e6359f249b0c8533d4acd))))),
(b 161
(b 111
(b 124
(b 186
(k 0x1029f28c43a749125c9c9230915f1f4834f90e5a90319041cdd23135154f96abf)
(b 123
(k 0x4dd1b18452d234f8b29d95319)
(k 0x194812468c9c4890718ca3a40a5a8a9154c4fb35ccc17f471948181a1217f471349d99632a3038a7e1a13e8325c48e72968faa3a2e0613b3290635a2c7d125158c9ead1)))
(b 74
(k 0x2dcf3324465f686a228d90e64a4e2367592bd42a311998f592a1adf2368c9e6d11337a9a24fa4a10ec739c7b5663264cb451a669295a1ee3221cb125c7b28cad9c8a5abf392b33139d3f15)
(k 0xcb3303a2ea362c97e0832c8ca615192e40a74c93449b8be5a89d409f68a92e0a6c6511494aef5040c6666b537c7c9befb455464883164817e32a330c8b4e40ae751be928a902ad25da289)))
(b 103
(b 100
(k 0x5d065afcca832447d2841752b30942b7096bd50d53cd69294243b1c43946499524b8a3344fe154a32b4a9245152fc4c61a96a2a3ea367a924d671)
(b 122
(k 0x12b44a4a37bd48712d4592e43a4acb)
(b 89
(k 0x30cac915cc2dcc24595a649233729ead9de958e217ac33248b308b148c8ca1)
(b 67
(k 0x46c7523623757454e27f274b71233e87cd5ce26496e92b2ca1)
(k 0xfb231b4f92346524422aa98d9f246926711ecb713a1d91620906289de21cbd144ef1234997abf3e9223ecad2fccb328bd52c8b3bd6f3f)))))
(b 79
(b 199
(k 0x5fac4a948c2226fa48fe6a9f72551c4ae2254936d109bc455a8da8e9285f1549151e72257116a8bf7da8c2fd128fa8e2c5224b9524e89ba44612fca925cfabd)
(b 207
(b 122
(k 0x4b55af52d4a9)
(b 89
(k 0xa35249351d2b1c4ef28481091cacae328aa2c8da8dab4970b128cad9b8a34085195cad4ce46bf)
(k 0x28e32a744e9425f9021df476b4a11f552589cc8da9aaca5a92a2a8386ac54f51031c55240c6e8e20486a84a92fc51992a3c6e2381)))
(k 0x1154752546c326ceada67231498d8d19ba4b111156da1b4731ca6aa657587aca66113374ce4630e892a4c9a38a92d58f1f)))
(b 159
(k 0x2d4a327d4b4acb728451a0e86a3692822d3f392f52b8e851c550d4dd2588a342d64a3595a5b838ea3154751b495462470d475114ac972857a9d)
(b 183
(k 0x10665224a129a236b12dc6a54a6e059a7a8cc92dd250a96494656dacca14238a8cbd496be8d09badc9777a36388c25a942408aa2255a10265549f42f636518a217a97508438d5029d)
(b 71
(b 207
(k 0x3fbe455518d68d0cb998fabf2dc5191a588fa4d9265b89f24d42c916eaf86220ae6438b28d9429d08b99946499a2a387a9accb648faa9)
(k 0x4fa748713281a36aea66a34dc7d17ed10914e97e3e9028da2a146afce65725))
(k 0x27c8704acc25744a8c27c95922a35ba36a78baa390e9d34424cb127cbf9288127da27d)))))))
(b 113
(b 164
(b 111
(k 0x13e40d1c196ae459ac1ad967a9d7251164e93ea309165946c9)
(k 0x1462a9fa8b0faa9a64d50a192946999924e6d695c7c195467a976468fa9584ea64632357a28d37355fa28c9f64c3c1997a519160d76b95942139c7c8dfaa5))
(b 152
(b 94
(k 0xe31216d9764ea7252bf44f93aa3)
(b 84
(k 0x7d28c4356afd020592d54f91a6d8309fb3b204919f994f512b518fa53d9246c3c256c94f91af30c60c2a34ad3e509626197aa5)
(k 0x3f49da8c8d2949704acaa86cfd925d86d28e1e5292b4752148ca57ea7c4f8484be9f454b536d462e89f28c835e92e50883a3ae34352d485fa9d)))
(b 170
(b 165
(k 0x1fd15a88ad6d94a6a9bf1109da7a46b79e7211263e93a14645a7d4a51de61473b13ed54dd0d51e7f39)
(k 0x4f946358f73937d2138cdb03ec3ca39ca4cb306ac85465aaa25691a28ea30d6a3af2aea9e92ce53e5e9bef3))
(b 176
(b 116
(k 0x13a653cc12e6386a1eeb)
(b 197
(k 0x7ea74a1065569d66492eb0aa73f354a33d56f0499f55a9c9aa9991a4b99251c3cb3)
(k 0xfd52b0e59d1d394fd5343c15e8e6d96a6f8f610d3fac48b25cad75d3428e561e72b92a9e5089fce41ed6a499ea45a74d51393da95fb5f)))
(b 197
(k 0x4ec567292850c353f09d9cc5513494cafd3d4113397e85ac35033d53b0f19677acc8d)
(k 0x1157e994a30a37a9de7ed7cbd04ece5fa9284ed7d46116cb5ec74295fa498fa5993e13efd2ccf32452143d122957b23))))))
(b 185
(b 83
(b 111
(k 0x1029d3ec9f1d4eb1744d95a4fb4444b24cb)
(b 103
(k 0x53d3e9fb9d4d5ac3acea6f9965093ebd31c514cb7da2aa6a0f2511229b27b3ae6ad83c8c25da38b6ce54d4b5034855920c3bbf8890f69f3aebe63873c6d071ed5d2429f3acc7a78fb4450739e7efd)
(b 175
(k 0x27c2a49f73ad688b249d34427df64e96a6d9d6bd2b525)
(b 183
(k 0xfb2f507)
(b 79
(k 0x20e5ea74509525f9cc7b3ac5d08b5a82a8ae3dbf55a64a242d5224e90e649f6569a29282d623070b5a8a5a9cb9cfb7ecfcc7)
(k 0x73ce5264f8fe75ac42771141ce77eab42259210748936573ac43a4c1c6ad20a75fab5))))))
(b 89
(b 103
(b 203
(k 0x1d66664ab64ea44575cf1b08b51af268b74a13bd2b14638a5627dba7594277d3c445ea6a94f41e368698efd)
(b 215
(k 0x7acac9122c9d104ef0f595916dd11195a424e5168abf4a1)
(k 0x9f61d3d0f47c354e3619664599612b928f2c32b461bf43b8f274245463f8c23c9164e88a2743a1a8aa908b5984ad27455374671e41e6f29b8aa309c58777)))
(b 111
(k 0x519a24d57cafa450f0b55b0f2232a325c912b5a26e815c7551b9e9f4709dc8546f91d6388ea2da5748a7e9d9f240ccc2ba3640922c9)
(b 79
(b 108
(k 0x15b7e9a287a9e99a3f7707ad3d1bad8aa48a1a719344ddfa7aa42aea7299a3e9fa8a53e3747)
(k 0x1ea7da72a3a8c3d5f66d85e278792fc97324deb104cce4ae136c9379168cad436d4645a1a719d65092ebd))
(k 0x95a64bf2c4a346cd505fc35cf0f10d5aa36f347c1aaa351c8746cd147caa5ea9e0a34f8f6e34ccd112171a4a9f91640ad51b2365a88abd798f538c6b21cd12f61e9d))))
(k 0x2747c8ba929466a90e6497af327c5add64f926a509297a737994a0ba5546ca57e9a2638e365d2d0e71b3d4c71ec991769e75)))
(b 203
(b 164
(k 0x26ebd528ea88bac9321cf91eca3)
(k 0x1265528ccb4f47ca50753faf49f089194bd3ce9e3cd924ea3e518ea1e66d93e8d94b397ec1cd10935d9fa2e93a21a9bb6cf528d2d3a97a3dabe324fd24d2d344f55289d3aca51ede711))
(k 0x7c9b4551f23ea74c908d5d96a2d4c6288de408f6388a36393e7f071be5763e99293)))))⟩⟩,
⟨⟨(b 171
(b 191
(b 169
(b 117
(k 0x26d2535d42871e47d1218ebf426e3a63a8aa396a6ba54cd)
(k 0x4e57afb4443ae4aa7af288a729086f194a52f4897ec743f63aa78f25ead43c88ece5277e922a2b1c142fb9299a16efb5ea222228ea24a149dfad5))
(b 134
(b 157
(k 0x46a57153d49b2d52d3ad1d0a76a9ca5684ab8d67284832dcc326d1d3973a06f5fa54c52dca1244fd0ca4aac23e99a509e71f21)
(k 0x72be4f50eb8599a46a56242832d52b2f48d448a0bad392d4fd50b541d542729fa3294e5296a1ed454e4d54ac63474fd27e7aad52abf))
(b 176
(k 0x15910d4e4bf6f92d8ebf5273b51324e90a3a9c93d2f51d6fbec1534caf63a4e62693a82eb)
(b 120
(k 0x11a71264b728416f0b474ea4c97efb38c29ed5909ea4c9c63ace377a268e8857da2431d0e7d81fd8f3909cbad326fa5a94c75fa7797ae5)
(k 0x1fb3f334893bc732c639a4e8998e7796b0b03bd36873285ace6822d57a127768e69b5c44863b292f5fa92b943969e5a84a53972bf4fb4963a24a42bac42dd6fb474e35952d6a85ed94eb4addeb7)))))
(b 149
(b 95
(b 142
(k 0x11d90a725ea532d3ec4e5fa89a4f11)
(k 0xc289cb45150a3da1695a3aef414b72749c92d94a8a464cb4d4eb3ed254a5113fe9a35c9d4151135829e82d74149b4445054fbfa7f1d90afc35d353be428589d3f5414e53f8e97a88a26b5))
(b 207
(b 71
(b 117
(k 0x90a856f7e9d67f9a4af0b44854e0cd1c4b50e2d93e279163593aa5)
(k 0x11d4b5272d4df12e639fa439264594a3885556cfd2dd0b4c9b4486066b9d64d96a26cf9968759deaf5ba1427290bf4eb8e8fb42c5d3f5be3590e9d))
(k 0x6397e16f1d4a50b35d0a77e3c2957e75a06248aa4b4d72bc9d4296a5bd7c20a715f98e6b96e77861a84bf1c4ef31c892dceb47))
(b 103
(k 0xd73b5132b2a2a8e4d98e3ae3b2503ad329d6f96a77af42736f8883eafc658e98ea3a52fd)
(b 199
(k 0x1869f26c3f52232b7c48ad43e876399860da9b3ad1d2d4ca5ba64136ed578ea929fabf222579fa0faaf3f5866b8ff3e487494fd26cca5a96e85)
(k 0x5e922df0f992afc50522ef1de106779f45168685ac696926899955e16b1d49d297e913515410c32dc821295bbbd2742d13328e2af2d6be85)))))
(b 173
(b 95
(b 99
(k 0x29ea2d5d2d2664281cd5d3f9385aa8479a78e2df13f8e9d695875af64e2d4eba7a52d5)
(k 0x49d1d26513354ef3ac8684db7cb59fa566527e6aa3a6396a4c89fbd4eb89842abceb57d2b0f33f93c454f23a1d69f6a95a338f65a875b550a48875d3ddeb7))
(b 71
(b 207
(k 0xaf264242eb4b93e8eb547514e869f61d7213ed125c86fbac99235031c40f27f4a642ef57b0cb51427790a9091a4d8895ab5c0f321495d69a9be9398f55cdf8e93646a06242fd1e56a9d)
(b 199
(k 0x2bc5d2f43ca74a093a10f1d57b5489ad4b7133889ae9696e89a145ba5a88874c749b578eb2d52d49dfa99)
(k 0x2af254ccef1fb531576f9de89aa699abc514f2b1a56388c230dde24e9d4dd5309975a1aa9abd0b5f)))
(b 87
(k 0x9fbf49d13f7e99a9295e2c8e25b82bdde7131479274cd55c2eadc59a7e3c2086b9e51110688abd121a8b225a6b9e5110d7779d6af3ece21d6d52bcef53d6f5f)
(k 0x264af3354f3f4911e45923a639be9381e5138f1c41c4efa3b5c28e7f6aade9e186a12428e8712ddd695a4ed512150a9e5bb1c30c71b9a9e5bbbebe75))))
(b 125
(b 95
(k 0x10720ed5514df2566f97efb41513075b7e4e999324acaf415394fe27111576fa5a4c97ea796e6ba0a355532bd4757d41909df1d)
(b 87
(k 0x16e6b93b1d20e888df53d8f3bc7d57d4c475ae5796e126af44d4121e235f)
(k 0x11db596e9953c4b9be4e97e1f76b3acbf4c87da749749ce91e47dafc9344cdfa7994ef0bd4e84ebedaa35a8e222fb6f96e6b843a6c6b5f9dea5)))
(b 113
(b 157
(k 0x752548512b1d2944566a4a51d09565ce4b5a9851f034f9089157e568c94b07)
(k 0x3fa552ba2beccb2d55f38d110b53ad3224aeb428e21d721a78b538d07af87595e5d1c4fd0ba389d68d9fb4fa3b54428265fb4f2153f329632152a0ba5abacfd1fb4f2be8e0bd30baebf1d))
(k 0x3cb55251c4bf094afd3a969de2fcef4a4fb6ba5513414226fb618fb474ef2f5ae82a940877ab1ce34758617f214651338e0a6f96a969de83890c1d1d2d47da0a7eafdaf4f))))))
(b 191
(b 117
(k 0xcb6dcec10a9f26c932d5ca509961429b1f4e32358696c3515465070e34a9063c91a13f25508fa4d9da66c1441c854951d53d2a8aa325ad42d7)
(b 165
(k 0x1076aab30d37c7a9410e35a9fe5092a6fce4f586a4a354959b67fad4a190cec436729da5a61a166bc9cef0ed5a92d0c59db95352e41128b5a98e6ac14cf3be726b86aa24db25ca1909bf1d)
(k 0x72831c89829c4e530e567790aad8958e73b414b5264ef4b4435c67f97ae5a7aa45ce166fa3a668b582b3c95)))
(b 173
(b 207
(k 0xa97193a769949504eced1332a0aa135c4a8d53b4db3fccb6b04a884cb30d274e90a728e2899de242b538d256b98ec5)
(k 0xb53f513076bf4ca4aa14a91d444dfe3a9b671952769424ad7c38e56b59b6768b536d133b4f2155632153b44ca931d8b3f))
(b 149
(b 117
(k 0x1433fc9d414a14b4c335c16b3b86a82818a7ced413c6424fd4f5fe3ae315f9d93aa7835cdf0d38d2a9fa6ec5)
(b 99
(k 0x37bf410af186871c74857e94a8c88ea2527485193fca14aad5252f4475fa929425e92adf)
(k 0x63d3d274540c545d3e731d17acf0c73a9274ad3b0fd8e9fe62a4a6f9de9397a8cd3ccaa90a79fa6536e766ba0625afd36e3a8aa3285)))
(b 125
(k 0x9ca3a6ac14df35c285c6769b67fa7e52afc5ae5607171cacfb3fdaa17b2b3edbe234ed3fca121d7e9d)
(b 197
(k 0x23a44a64af3bcb52a492a426fa7436e1a89886bfcc5485f681a2a0db90a75431216dafcd52f4ff21ae90c54ea866aa4a7f9d24692e5ecae0e13b0d2f4e90bf3a673250b586b6e3a95)
(k 0xbf30d134b4242e35fb5c254bfa794a63a2705))))))),
(b 185
(b 95
(b 141
(k 0xb1cc4c74743d56a8698a3899f1f0a3a0e5eb7cc77d96b0904f997314ed1d21ca314a58b7df66396a2572938ddf0f)
(b 117
(k 0x11e409c6628c541d3af94b5111117d84e997571d4814a5116d828d024eb2d7a09f78a74731d52d4458b0f21a7d87dc9cf51d53a65c243b64e7f8f22ce992f65e53e1305)
(b 157
(k 0x5ec7ca771cac492456b08391eb5294a726dc6419da0816dae42060ecb1cd7b43079d249b29dc64f94a768b95e962790e6c5)
(b 85
(k 0xdb8ea64b114643c551e532378e247a52719e641cf36aaf45ea8a24e9d7198a3c9aa7aa1a1398ec1d1149c86cecf5415e6b5)
(k 0x1e6b52f489354262b54c9430f35a932799d984cf3142d57a63a128e9b6628a72f499111799e467b16767116a4c51d09d78c9d05878f26f849e22b5414df23cbd7988893b2723d0531e1291)))))
(b 89
(b 112
(b 159
(k 0x4eb16730747ced36d2f1e4ff46c5ea0f054244867298a96415393d4315ea82b5481b1c447185dcba618d8aa1c6f903ba74c282974f33b)
(k 0x1baa7a565ecbd3711f7aa0b0914a4cac62a90a18b1f9d902f908db8cde9da9e8497a13b3b4c54944481629bb0f))
(b 142
(k 0x814c93e52becf30c5087a95167aa7e8db75f679ac4c30529f71153d1f849e6af)
(b 132
(k 0x4458b213fd39425e68fabcbd2652f2c49f18627458e2a7ac451b53de696a3e25f1153e0a2431141612a5)
(k 0x7d996bd34487444ed36ce321271b14419da6d91b4257a9921e789067193252a2276a5a14e52b0c4267282a22af7f9eac7))))
(b 175
(b 117
(k 0x53b74ed444bd274196a7275b62729d628a2a8d055ebc4ff17aa4a224d849a049d9da0a29d3b09d65d15051549b37dbafb)
(b 109
(k 0x83a8b8b0fb41f171d0ddb098a8faaeef212949b6838ef628ef6ec9c38e56ab92b3fced36e861fec7485796e8ff2d4ef3c58b3b)
(k 0x51af4b131427d7a5a9bb2721432d7a990bd4c8245e6bd938c29598a079ad47a81256c59d9ba9d)))
(b 159
(k 0x93b3e2247902b530c938491e4911c5075a8ea84a74ef28641888cac9d719b64443fdaa4fced1d37d1f3bc3bd2783a228f274f22431141612af)
(k 0x578ea86b7481cfd05444fb5fc28a9d7d9be7fa5a17efb32c7d96a8eabc17e9d7da1a6edbd0a82c243ee226e85f9d60a5ecbc4253a7798b1f)))))
(b 191
(b 89
(b 182
(b 169
(k 0x1869958c9153d1b4ec3f5595256adb07da64d51faf417af15a843ae417de2b54c996dd)
(b 165
(k 0x2d4cb37cdb1bb2112188a72a4a7a196b56e91e61a1417721889866e9d696ddc3ee72659be86a56176c590a5a75cec4456a5ca1a7d9862e5074ec7b2ecc39ca5622309909d699)
(b 159
(k 0x4e56b114551f23d4f37c444bb5a93e689bf3b)
(k 0x29286a433b30c61bec9141c659be76b74a8ab6515ba4891eb2a5aa59db0947c196e3a598690a5a0cb5a9465ca56e32f4c53b4fb9d90d29c9b2942f5963d9b696a8a992c51537dbaf9))))
(b 142
(k 0xff525053f421adb5a97b3b46cdd17a28c8d852ca61eb16e8e65d952fb30c21b637aa4214a7175a1e7fa360fedd4ec3d6c72b2f60a126b52c49b51ca92f50f4e5fb11)
(b 132
(b 176
(k 0x3dc84c5095d8d4a54bfc12179cace22aa7629d3658d529321a242714ec4ad3bb1ce53f46de64c842697634acfd2660ab5)
(k 0x3fcf33b49f525154e42d6770523c61a42236ff3ad3b829ea62a92fb015d7fa1b2b8fc852d4e5157c9da4e5fa8d99e16a95c7cc3455e6e3))
(b 122
(k 0x718f65397652c8495bd40df393eca72958654a223ec9b53ce32a576ff06ec153b7d9e67aa367e9e29f04ccc4ed82a0e8d9fe1e686a628d889fa849393fd093cd1b43cfd1e698c45c6b5)
(b 171
k0
(b 197
(b 176
(k 0xb7cb50f4e4ed3fceb1212b90ea594943672f31619ba56a4a1a3ca7b05)
(k 0x159047a4271525f222dfa7fc351b3b48687143e7267a427f9da38d4e8dc1c1fa39ce4f3869da18a7387a3613945bf53d2f44f61eed2347982bc519))
(k 0x2570d495213cd1b43c4e6c687c44436c64ca361ba95a662305)))))))
(b 197
(b 169
(k 0x28ad4538827933ca2a568698412b9fad5b6639077f8cf5ea647d9fe868e64f91a63976bf)
(b 159
(k 0x1ff071395a92643c44bd)
(b 165
(k 0x2d50d484c52e4bf21a8894e29d7f3f3ac485b688a727fcac5e9465897253976cf)
(k 0x32ca73b4ff132399be9f98e889aaa998afb3ac6e9fe839da78b3c1babf7d86ec353f3b4ff54cc26a84854ebf2d42e4b56e9fe9935656f9))))
(b 117
(k 0x14547a22f10cb9f8ea888e6fb145879ea252938891e969dab29ff09083b2cb94790f1c4a72d49b6ebe44b596889f690bf414f4d3d5f683886c1f065e89b41d1d31ea705)
(b 141
(k 0x10ebd26d72992c41c5f6df27ca731c4fe1ea9a568ca224760a849eab5)
(b 165
(k 0x1be4cc44e323cc7096aed3938837aecb51c4512f53262c7416a5547876c1e0a62a1327)
(k 0x5a85abcd6354e22bda5a16b2782a4420b4f2090723cbd4445e96a6aa1e414c83fd6a4798ee343cf13ed1d424272f36ac44e32b))))))
(b 176
(k 0x13286dfc53926bf20490c7cff0d5265525f93a5896a75a52234b53fcdb3754f0f11a1053ca730d54cd55a946f3)
(b 170
(b 175
(k 0x5abfcbf129659be4393ebd0b5869965e97294b6c4c8c24f9124e99e6d9965eb7432e52779be4499e519aac5)
(k 0x45a74ed33cbd132959b65398a86bbc3b5b7051db1f374ff08b6dac27f85ab6d4e469392d52504fc0d395f96a5cb6e1a5e862a74bd6abe4408d52d5fe45a4a86853ad5b6f3))
(b 164
(k 0x3e4dd43525314fd3b4ff354f31465493a4f8de539620ff51a047d4a47322c9d3557a09f5fa74a36289909f29d9643932bf31c630995eb7dbb0f)
(k 0x53bf41b6997c9db0531519132a1828afd396d91a27e53ad4c72fdda8c8b562c3cdd0539babf7c98a87845b6d591b73932d195a98f0d))))))⟩,
⟨(b 187
(b 94
(b 146
(b 184
(k 0x9d40c9dc14853742aaf388abe8aa0e9da2e87a067c9474551f40c3c64b05a49fc4ee0b19)
(b 160
(k 0x2ab1140ca1374fd415351818aa220c65d24a3305c45e229aa4a47a49fd130fc328dd8aa268b832c951788bb4275f2828f388aaa89ab4a8a9222e9dc168b19)
(k 0x9d1fd81565110fcdd2b4606769fab65095e729fab589abf4f76ea26ed)))
(b 156
(b 160
(k 0x4ed4940d194b54149492a2e7b8ca05c443ce223ba2f35)
(k 0x9a9e4dd3c5071053153a19c5f11cca3c8ae3ec77384f7374f1a2a2c0ee9d17c6ca3e7ea165d44cca50a0e990ae478a601f5944443c1eb488ef196883a6a96c148525a23b745492e6e9cd96a7))
(b 176
(k 0x3c65a8b5f499585151423c95a78a324b9baa707f799ee8ca06838574856d545f647b3408f46d25192b4d619b255251778942047a49fd196b895da5492d6a495af345e6af5)
(k 0x8c996f71ae25b6535ca77ba6a13585bd5ba47a0f6100e6a765c0dee97032be5423e82fc2d072b531464f709d50bec8f66845e6aa13dc89a0a6ebc5eb25))))
(b 130
(b 156
(k 0x19cca3cabc3282bd151a8b15d7d9ca7ba224ea621ca7d42c9d444ca99)
(k 0x27a64671e45f2848b20d3988bec19a9d7c842b349d7da06c525cfd14581ac2a8a829694e2ba4a8aa9214ea91cdf6478852a42a60a8fa0ca111fa690aa78c8215f6cd1f4990f247a928ca9e22f7))
(b 124
(b 121
(k 0x2548d214f31e49d10b4e9ba7e9e629e9bc2cf73f4f32e8f289a2c1948d8f913428ba41d0b3dd3a6e8d2cd)
(b 141
(k 0x11d29d1704bd160685a1ef741cfd4848a8a11e4cd2a49d85a4a7ea26f5)
(b 161
(k 0x324a91e49d0735399a1753b33041abd925492e508a6c7c7d3350b4acf20393d8bacd4ed1420c6d579530f)
(b 156
(k 0x20b0b217373851f20af541c1753246a264293a3cd5c194a95391611ac93c5074c93b0f0d93cd2b2a56b2761e89878d34534f2e52bd3548d3b82854c7cf522ca10a145a761745)
(k 0x2ea75e682a26cd08f8b9f64ebd44e4f94585d1a59a878a9274f944d32799fabd)))))
(b 160
(b 121
(k 0x1492b4d73ed1311a6ea264e9fc4d50b52622789c69ca427b9f27ea32899f6630ed85a724ea327b9f635cfb899e64ad131e46d47c853dc4ad1af32762257)
(k 0x6528438cf6278a2418ca50c84ed10bb99da4ed2f44557334f72b8c65d08f769ba0f2f73748f9994215b1137642214248da1890a64a352d3dd1f35ca123c444c6479e4569eedd20cbaaf))
(k 0x223492bc3f46457374992b411afb284f3888f92bd19719ba14971be5073c4fb0798f9e6568f942cfb4eb34dd3f58b21)))))
(b 177
(b 91
(b 176
(k 0x139749269bc84d12643ee72a58c23e94e82856ce51936521718285e7475dd574dd1f74bfc4ee6e57d3b8f926a685099432a72b6d1d677999a53458dfeaa94aa6a42af2862ef5)
(b 141
(k 0xcb41ce907ace58a7895a769971f0e9659ff17)
(b 169
(k 0xa75799a4107943cf33a55e7ca5e6c91466b84e5145aba1e499c67ca6e3d8f17aa4225ee351ce147d37395fe71)
(k 0x1fefb0fcbd3b4cb051d97457d9e668a2f390f1629da7f9ea3d62e72cb507031bfd2665a721ff177a9a28f0f585872bb4e34e4f5484ff388819ff457084e5fe8ab8ccd3c50b276f562a2f1f))))
(b 163
(b 121
(k 0x90b8c6722cad32d2b464e93ecf5032e7279669d232d3938dead7)
(k 0xf6e350cd132c24dda6ca86972f438cf525d254994a4c9173edfe6897a6528a659ea528a52bc631da90a4dc60fb4c9cdfe6891e5e9e47a9054ca3e479ae68835dd325659053ed1923ccb35d26a1))
(b 179
(b 124
(k 0x9cc1521749daa109ca0ae91f50740cedbf9fadd3d4bd)
(b 94
(k 0xc6ff4855d514ed38c486227fa32719db050ca509c66ba4a25aaa9e622f5)
(k 0xa10e96ea227182bc448329c7d7f8509fc284797fc448f3b5eaaf1a4222bd20c657f83cbf415c7f3c9f71135c8f7a9a2a5)))
(b 83
(k 0x1e46e8c6a504b8fd326e95a7b222329c67aa3e6b91e15179bfcf5484f2242ad43ced3edba932f43edba4b97acb)
(b 75
(b 211
(k 0x62bcca54145094a1fa0aff4b4769f6d1071994a1335fe929ba7698a931424b99a4197a20ee962b2c296228f91147d8a859ba6c996f5)
(b 195
(k 0xa132c7b0c650996879eac511143dd2af1c2979baa5)
(k 0xff1c63fcf538cf2669ba1948f1cd4293222329c6b59054451f50a1e6eabc19b2f1e60a8f8c2459ba15ae37aa944e5e63fd218f9ba6b996222ff35d0f4ecdd7491147deac5)))
(b 195
(k 0x30b143299662a24d118a49996a11a4d90ed8f9c6629baaf0dd7ea94464fb285fe47dda6597a99)
(k 0x415268b1113fde6cd0f262a421e4ad49a32e327290a0a6e9a2414dd4452623ec537596e90aac862247a4a3fce3495393b49c9dac58f996f5)))))))
(b 124
(b 97
(k 0x274c93f413af947cbaa2832cecc93f49d87bb4a1484d10d9829f254a568f8f27e820cc30f3353af7)
(b 125
(k 0x6ec5cf7274e118a3893a9bbe50517a7698a4ea42f3)
(b 104
(k 0x792ea5c831f48d2743ee1e96a8add0514e6af8789bcb515274792ea7eed)
(k 0x1b28bbec47d064692e3dbdc3755f373e49d3cc85106485456e8f21f27d90b373cd8a20a7bd14f93cd0b3f57a43d534549d1ba4ed15da8b))))
(b 130
(k 0x139495053e4575348f25ca6841c15f6a8a929292e479533f4b79cbdc9d159465497ba6a9ca4213746c3d39335f711)
(k 0x17623690fd6120c97132174c543d373e5173fa7e4bce42730f6e9064ad373f49cbce221f3390414baaf275e6525f281a2e7f71c8519))))),
(b 99
(b 181
(b 167
(b 160
(k 0x5049ea66518fe4cdaa68cd579494a0a2a0a3bad04fd9a855a4c9b31ca392d249f29eb7a4a998f2a098e559335cd4155d4b358aeab54729)
(k 0xfd494d12ed2911f55906689cf153c51d0a394a3a5ea4adf))
(b 161
(k 0x293152f5394a451c448e8b2cc5398698e9294694b7cf1)
(b 131
(k 0x1a31d3c49c9ce919e30d38ca34a5150b7c75a22b54f55d6f7aa2a6fbf44995a439b65ea72519392f5a311)
(b 125
(k 0x1492f6236f434126e77e94668a2a86bd44d62a7aaa6919e2f9)
(k 0x10f10e5e9471127d2937cd1474f910d71a220b57abf51522286a42469e268aecdf448485f2fd3c5432f1119ca2a0a371ab4b57a856dfaf521cbd454f950851d25114555723)))))
(b 165
(k 0x106ad7b9a7498aa1a90a5e9994980a1edb04fd6e97ce5214061adf3344e6468aa1a9092147525247154359af91335ba8e7da5e9088aac7499199a27e025456f36d0f2accd48c2d4ab91d8e22f5)
(b 189
(b 175
(k 0x71ad430a467a9c6aea4aab13e308d66fadc4a546488d65ba669290ed33c4d1)
(k 0x90b5455a5e5aaa66dbe4b74a5013d4d105a956871ac930575b9025692666a8cd17ac4488a4a7b8f24454f4bd5d49494bdcd32dccd5191168a6715))
(k 0x5e8d65496f0d49c9990e4896f15444a13344e527285216d855a0e50ce5f280871abaa0d24f9334872227cc954f222d12dd338a9014354f43c8aa8c48c94d10cda7a4a68c45eb23))))
(b 176
(b 160
(b 181
(b 102
(k 0x4ad2913c8b156d515666a2aa6a9e709fc18c573466a8a99a90926ad)
(k 0x2a426d6a0d6ab2255a63d043032958936214533355a6396a1aa5690f8329556fd01fd576d588d54d9c20b11f957294e4b5156d549b24d1))
(b 165
(k 0x16f374bd230912aca96999a95946a3a0363044b549b569561aa89334b71aaab28526438af912b7284ab33547511424da5e44a46db)
(b 189
(k 0x5048b2c46b26cb524c6396a61c942aeb2d11c24496e58ac66a90f5596ac916e0dab71d453cb236902ab34844adce11d4ae404ad285b610256b851aa3)
(k 0x56b4529485274945364e1469134cb7146598eacd2aec723))))
(b 136
(b 181
(k 0x1fc4e5624dbf4205564d976c9344559425295248848b4ca929501224a1b7af45bd12329264094268ab41e69245a4249855cad1519c7953d4d3f83190349157352854d4855aa3)
(k 0x4a428d5a5a943392ec28c2b5465ea632b2a5a6b5a8691c3d013dc1fa6b588fe19c7f4e54951889205231fcf756c5422d4327))
(k 0x4ac2b59a8096651c54bd49c2ecbd449461465f9ca2a13932a24631bc5719c7b1ad5b1b)))
(b 113
(b 160
(k 0x133139649c692abe778a338d391ad33496470f0e395c04718e34bd399986b4ae4a43d633ed51495471325e44a46226fb24d2538ea229b13485152ad3efd)
(b 142
(k 0x4352f1d1216a95a5e8972b48b15c7b9cc1c2d713518d57e97afb1514a5018a81e52ed52f422a7917d2e5897b39838a53f48124486a4287a2c7b235f66b10d569ee80864c3d133f5017da4a93)
(b 170
(k 0xb7cadc6a6a5f2112f4f89bca5414bd3171c54bd1460977e9fc893d9925e91a11644a8c1858abf48d6a9acb32f53e2d4c90c64f87f07d374599a4ba8d0d4c52739)
(k 0x48d470f44cfd27c48dfa13e49bf4c91fe52a0c541c6fd4fc752f))))
(b 120
(b 108
(k 0x4cd3948515035a7e2a908ea499be0e3535cf1b485157abf54111d9cb44f1)
(b 189
(k 0x8d2ec83a7cdf1d4972f4405ea909be5e93ea1344919ea6a9f6789ee24af580a9421dea3d9a209f7c98cf52c47b449f61396aa5cf51ec9b092bd4c26aa7cd61257aa7cdf1f690a72719de872f4feab)
(b 72
(k 0x3ecbb2ad151c27b91b809e27d9dea52027c839dfb1b44d257a9e25e9f6a1)
(k 0x21eab284cd404f70d180a1e7897b1b0894054a5889f1ec871d4f526d56fd21e83891c1e42809ea0f79ca94ab139439264faa62a14aef43cf70f580a1e90c6c4054a5d8df3d52155bf4ab4f))))
(b 183
(b 189
(k 0x234f54a51d285212247aa0e8a9f27d8ab8799417652bd602839ee909074499a570ad8da2a689e28ea0e909f27da1e81)
(b 108
(k 0xcd559431325e31d1580a9a94a4278c6cf71018d9465e912918f577a42689ee3d59a7895c8d8f546d333460278836d397aa8cf9344f191868ce5ee81)
(b 198
(k 0x1153d4ab2847a8ae80d2c7ab340b5a49aa94c05ea7bc6cef)
(b 90
(k 0x5ae4699a04cd156409c27b9123e54266c4c7ba2a7aa6290a531b3bc558ca3ed294e451bdd33408db508f966a4235521434bd147298d8ab77dcc48cf79ca521bf397d97a2adde66a4385)
(k 0x5662b013dc17ae39cc34f147428deb291eafb1569189095d23206967c8f53e59a2adde2529abd50d3c63679)))))
(b 108
(k 0x8abf51b33446d4668bdcf143c01ed6d12b3518ba369424288abe4db559a270c8c4a666a088da8cf74ce2a959e27da0e86a3b01)
(b 189
(k 0x122df455625094c3512480ad47b27cd51156a9ea8da02ab0d5839ea8d8f5809a6879f6a3)
(b 81
(k 0x2ac4a5c22cadef5474cd80c6cd30db5893e598e1519f227cf94553f1d4875596b23)
(k 0x125a7c6e02f53dcdb49d213ed0743c7a9ee9982a49b80bd5153dd1d8da1e5993e0ab91b2434dfa7b96a4fa02a9a790c202a79fc6f50cf7589764f954a3)))))))))⟩⟩⟩,
⟨⟨⟨(b 163
(b 197
(b 136
(k 0x15a8d3f5252429334426290a9d965e9cc5e9323f54e4aa048397a56902126793f4952054e46a3c1eea76492a688e343d25475075e9fa9d)
(b 124
(k 0x1c51a4ea8caf2a4953b4a71e45494e4e97ae306f478a74c91628d1a20ca74148f4ebdc24a83255ae46a1a45a3a0aa31478f642a4211e4b234691ec554853aa1)
(b 94
(k 0x29d257bbd53141c4c55947883d75257d95aff105909fa98a1a2931540d794c4de1f91356a0ee30aec552d7194e47a46989f6ed)
(k 0xe327253a1aff3b4bd4dd210f74d9467691ef51c62f4fd484de319f6768435c2f71725194e3db8dea106fb2e437af4a32ba9894e37a1a8f3b5fe99082af5f67b9dad1))))
(b 182
(k 0x1494e5c697a4a7b9bc8c9423dd7a4eb44ed0f62bca320c8b06f3c906a77b9da0e6a771871a7473096bdd474e95e50cdd7a90b2c0ef4943572524cb4351e27505255333f54edb)
(b 177
(k 0x12665b8cbd36c3b65a6da8e409866bbc461a0a5e9da7fbec769867f942ab832e428ab8c996b9b723)
(b 192
(b 169
(k 0x4ddca6dc94f13b48aa5e7d8d1919e2bd2869fa5e0afabb2e6e78a8af7)
(b 99
(k 0xbda0b94a138cf141c495968aa1f470e3839fe1fe9938c5132ca1346ae96c8c246ff4ca328792543d0d65a2af7)
(k 0x29ce336c6f1cccb2348322ca3284bd08ab967e508e56d9da24c8ca1acb515157b8acc35074b5237fa3c246ff7b9c65e9a2c3)))
(b 161
(k 0x27e87c940dea795a5f0d1574ea5a87a86999ae82c6497c54465ea82a5a7f88ca4cbd29d3b23)
(k 0x2569aa2ae538d2143d0535c90a1af1050c164a7fbec90a1a7f9da7d87ac952182cbc5e9da0e37a9db0546521bf9fe454ff709b6284e33b4bd36d3b23))))))
(b 175
(b 91
(b 202
(k 0x12656bfc9d414a34d51d139518de276a324dda97829ab4c928dfe688265fe8322c1f546cb5ebec1f5466891e6d95a3d926f11374785e9f47593ac934533419165691d788be24cad5b946f7)
(b 182
(k 0x1365eb447b3c50d414e93ad073b46494a4e9164d9464081ed32d15a4db1d66ef7)
(b 192
(k 0xbd9dbfc5ec44a33a4d71267f997070d15c95e4994a1fe88cdd46fb1295794a729165ea22518444faaf274b72966ef7)
(k 0x1ba78cdd074a43fe6ee50e54d9724e96e56894a1af712965a72fb0ed65653073384ca6cb92b4f63dd194e4ed41c395ee9c89bb950d53dfe65ca51e3ecf7445473b))))
(b 136
(b 99
(k 0x294a71ec9332c2f62a1926f65926f7)
(k 0xa522c4995e5692a459b44c61a5e972c9040ceccb475314351e528f620f134c5267d16e8aa0a32d332bd57254da09bced5e8ea3d311ac7b3e9053c424cfa5794a42bdd92a7))
(b 141
(k 0x3794e89a8a51bfd2114e8a823ebaa74449b28dfeaf0f77fa8a768829f5377da4c17a9d23e62829da0a33ea553724c28a7553916c91291bd7a499463da75f6126a72a4a317a64a75eecb)
(b 116
(b 124
(k 0xa2bc51e7d324f71b41ef374c92a47a8c5ae72ab841a65294dc7d7b9d29d)
(k 0x4ddd64a9367d14575a62262fb3aca2a631537a94a33a48b17220ca30fb41a75fe45832a0c8b75a6413152cdc9b3e92a748654c91620c20eb63b8fa991453ad1))
(b 161
(b 76
(k 0x14e994e4cb2e9a33708ecdd6757a4a137a1996af989f44c4d69d1234793a88896bad112bca523c9313a47b2d4ec9)
(b 86
(k 0x29d3732c9d205391299b8611ec8f4e59299065cdcfa4c94e4093a8ac7428d967d859cfaaf3463276a5211eaf2dc75294936487b32c8124d3b451d6528af26ec9499469c864a64a31469d24d9731)
(k 0x116cb)))
(b 156
(k 0x5ca648b1f44cb2c93192499d65788165a9c23d2a2e94529d1d4c4fa29c8f5151d64893344cb4e9bca394e4c851b2c9b3e8a7a653a65)
(k 0x99277392b4192999db842653a1325d294d12bdcb29064a654e4993711105a294e94a760a31fdac4f19532fb)))))))
(b 143
(b 161
(b 195
(k 0xff26cf528ca708f4c5fe7aa941070d445ea930de88a6281a32223032f5197fa3a9911d818af2649d2861acb)
(k 0x111204cb9f9273b081c3845a04a52667e7e9269d0f26592f4c93a4554549a22c90f549823e1aff4c94a8e8869f5076590357))
(b 165
(k 0x3291e51bfc812f47b2747928423e2acb08338e2a908f292a5e4bd371ec7988a4c4556749815a6388bfcbd32e6f13032d7a6fa3a5e3da431d)
(k 0x13141c51d7a889c61375ea5aa524ca1204797fc4d2b3b4f5)))
(b 153
k0
(b 135
(b 177
(k 0x7accc23d117f8789f53f7aa525ea0f5707d4095e4c9421468895a691fe7accc7d4ed1b3708d7d9ff47)
(b 203
k0
(b 169
(k 0x3c44086d94668cfcff3e97a3fd1a57d5c24dee4ca225e883a4688bb67e469fec9051a4cad3e90223d5e4d837bdd32126a32bc24cfa57ced1b37)
(k 0x7d0c986a2a3253243515469ff2f4448114e4790a40936518a128d1a21a454451d3ad3337))))
(k 0x1fe935148d2952d2649491e969bb15086bfe2265a729084cc85333463afd3d4498f2479363a91a277113dd324c54a4953b4c5114767e24b454353753c1bd4a5191a4ca2286cc5ff05)))))),
(b 163
(b 99
(b 165
(k 0x12183a3a8ab349dc34db3d44750d6d907434db1ed254ad1d9ca5a7a895a7f3b14649d262ae3)
(b 189
(k 0x934ccad1ea2899a2b4935d9e4378bb4b521204f522d262ec815abc5151152c9260ff39484793d59a3da8c5aaf44be027a8ded1)
(k 0x92a4cf14351d4042a6765099a06549b354613986a4cf578bdcd12f483a028a89cc94f545502789a25e8a322c931bcbd34542242a33d46f3c415cf293232d12f59b23)))
(b 85
(k 0xdea93447f264ab119548f6a48de7d9aa9b0d122cfd5592e3f8f217d191e552931563c90a7ea929d966928794d942b50b53d43e5087ac7d1350de28a84ee2a83a3b3939d213d5faad)
(b 183
(b 189
(k 0x731a29ca2a7ac8c4919424d563ecf51ed46379364b9a25eb342b4b57892e5e9a2bb)
(k 0x2a42a5ea49a2a5aa4a5e9a33b294992ec7ba3291af68495aadad69d976a1057518f66897a0a932a8c519e4a11f4ab1252534526cd))
(b 190
(k 0x37a6c7b0de974e49928c49632789aa718de93256509fab508ca4d9a27335504a119af14651d3de262c3355ad474bd1d7e88ab8cf724a8c9ee8aa8cbd142f14765665)
(k 0x36c4ad430d44d1d494564c65d917211265097a19a935195339)))))
(b 160
(b 136
(k 0x675654944519125809fa84a267f1222f9523f889a1a7f445297ea4c96a6a8aa1286848d8c810e7959ac5d376667b92b65486b9dfaad)
(b 190
(b 102
(k 0x1113545f4e51904f17e2321575490d227856c441f194c66b0f148d013dd132fa4c7ba729aa02239994849b1fb35889fc53656a4a02928f78ca5290899c85013dd1354c2b6726acae2257)
(b 94
(k 0x44d334841bdee88a4a6b575351ee354ad4246f95a6a90bc44e9522f83e4585e5a833b8cb539d253f8e738d1156855c45aafd)
(b 98
(k 0x109404de88ccc37c940cad5318acc35014d511379c6fd)
(k 0x244c700e79abf5226f319124e83f57637a74a918c81266318662ba44d6ad06f4a58e4450940535434f22e819b1c6f484b54d5e21ab114a4674e5593dcab14d0d272b8aba86a42b57ea2d25))))
(b 208
(b 102
(b 64
(k 0x26ab75cd3b3ed2747c2de9b1338c38d253ee93190c6458fe0767898c8b1fd4d4d4ca3f4473c4c753423448895b44b11695a4cdf3593711)
(k 0x1ee9313249a2ab71fcfd09a98e12dd07ecd4c618cd62b52612c6324cff112120ff153ed195b83fc54fb6e84593c798ca7f3ee2269))
(b 94
(k 0x3546f2b4f33447f1017ea46409ee329e271a263c4ab2b5ba1faad564471ac3597652956929a27899e2238d113c5255b91444e4a7da127ea6a7185bbf46b2b4df1ee44b54d15b62257)
(k 0x15cf11bc1112bd051631888a74911dd6f2dce335815d1633c445339ce37eab4d11a23787ed94d188a3e6e8ee71a4a223293ed25464ae9b)))
(b 217
(b 64
(b 102
(k 0x48c652b374fd04a6ab33495f70908cb8e427da9a92c4c44a9a419363f9e60c6892646b22c831d43e534fd4ed254d47228efb214dd4ec0c62d1d5121fb3532a44db11)
(k 0x3f49d0bb4253a8c9a2899aa78a4cb3113549fa37e2271a6c2228949913404e3504d62248518c8b14de22e91112c7738dfa63936ad))
(k 0x111405093dcdd44cb71745496b2514d889ee808b28487ef12224e926d10b2143133dd095b889bed29455014d5496e895cd5214a5494ecf73ec7f4ce22a3))
(k 0x80a226ea6cf12b42de028481feae32cae226ea42a3)))))
(b 142
(b 161
(b 190
(k 0x1be529b03fce622a4a8c28e560de4d9cc6386a3aa4af4ad)
(b 193
(k 0x9da74b7474fb455030bd1ed3acd06b28d3a819f69112656a0417b31369324096654841af4930fb9b926a4a8d2311)
(k 0x4eaf51f050b557a668355232b3ec504ae7da92cd4a54659c44810de27f1120c3b2dd25504f30ff4951902569a315)))
(b 167
(b 193
(k 0x2a54b2dc9d0bbb1a6e38cac398d65b95a5e93a910734d848c454659815d36bb1bc7b4eb342a526568569e53681)
(k 0x37437646a4a8cad36cd1256a096a9283fc4457525251ad295195a13263048cad424e9527306f48932519ac2452b88a3a9482baa5ba91a6d7b2d))
(k 0x58d3f2f5090bd8893a334dd1ed3f5191158d3f4acdd3344daf4b1a3e6ea569fa8e27332a286851c851348cbd83bcd2d)))
(b 164
k0
(b 158
k0
(b 136
(b 165
(b 184
(k 0x16a4d92e4588ac453b22d5b371075a9ce91c341cc7e4da22419164985b9ed1122c8348d5b29)
(k 0x4dc75071cc8b27696ca5373742b5395253a9696a6ec3494a5a9ca22a496e2f888a923e9ec6714c971bc634a50d0a68b1394e896b8d01528c640a1a459ad5b15))
(k 0x5ea1b27050c4d7a90a4a8ac453309d25c2ae46358a699ab4f2929a30140c68a224ac0d61d4ea44a95ea1a5b902f7))
(k 0x1a5111497e9ef3f1117e9ef2d2227ea5a739e67ba5c969fa4ea02a3)))))))⟩,
⟨(b 99
(b 197
(b 123
(k 0x512e9943963e3ea22149f285a0a79035288bab70fa9905d7ca3687a721f33922ca743c5a2731f43ca21cc311e53271)
(k 0xcab728443d052894238a167a91aa320428636828b222d6e0a2b73eaf42167128547c3aae3e8869c47d51d237ca7e79))
(b 192
(b 97
(k 0x24d4121ca311b4ace23eb2481)
(b 67
(k 0x2166510d729e5371a4a71644789a3294e910e33dadc46e7285996a58bbd2d059b9c481)
(k 0xa153c811ca408a2b19e4bd22c7d2dc439023c9222896e8783796ec91e6c60a2b7134592069e49086ce51b144f242ca14dc8143a147c946829055744335ccb5e90d3e4ff5745108b86b2d9271)))
(k 0x14f191bcbd1448ca2e5ea7e38a2251a4b053b429c6f22d928b9469297a3e942cb1c686a1e8d82eb94b78b879af4c9395179ba7e395172dd372053f2869f391468d8ca9b8712454b46d9299)))
(b 113
(b 116
(k 0x3ea44519fc8f3948b)
(k 0x4ec65284997283eb6cfe4585b2854e79b44e31096d89da9d094acf3394ca429421cadb284933ea8c46e6286a8a5087f18d4b29d0a7ac5c122653f83f91edb22c9f5387d265267590ac9))
(b 101
(b 85
(k 0xf913453c9b0d3ac44636f311ae51e453d8e8ec5c99)
(b 134
(k 0x42d091115189b370879cb029897a7a91c3d4f25e91a4c90e7322e9f)
(k 0x1532a70d444eb03f947374cd4f96b9421d1101a17173cc469728b9e63f9d64999653843a147f2e4cb63a3c47dca8ba3a3f92675a229d9e673)))
(b 117
(b 85
(k 0x5d8294ef923436a6e6520a9fa6ea39347c8bea3a7e30a222694e7d0ebaca8e40d1d434f953a2317)
(b 195
(k 0xdf052e8b21ca539bcca88a446102eb5cde47a948ba724c90e850a737946438c25e996499327d0e2658611f44d6b9262765e9c51182886ce53b40d11474cb265ca8d)
(b 206
(b 134
(k 0x117379749928c36853944fa7c94a20a913d48732cba4c9e428ce243a22a389a8d)
(k 0x11b3b2a5172b49f2949908d4794a4cae4135523b8e24392251b2c1bcfa4f84f9967926487398399bc5121d1e22ef54149128c87264caa7))
(b 217
(k 0x649849914e52932a490a9d9648d08d30a5e84884a94914be0a7112d84a5ea3a2e65)
(b 228
(b 41
(k 0x1f4a72e4eb19423d9717444193531ce724c8cb2665a88b944d94e4791a5e9464cb5c979f28b8da539321ca9b35c9932ca34c445d3651a9cfb05)
(k 0x1968f10d9db94e345ca71724c94e4d9c70514f11119495113c90e5ea2ed7))
(k 0xaccb440d252360a8ca5b450656490a1f27151d1b3b14f11))))))
(b 105
(b 83
(k 0x1174450510fa9a7e8b88be2e371d12f479aeef21a758a3c6d960731fc6dca6b8990fd0521d4f3b0469cc8735cc21cc5f16c4d1bc716582e8de7316c872c48b53d342f5ae21e713953f51d9653a2e81)
(b 71
(k 0x615dd4713b8294e95be4959e672846b94539968f3ac9f232869fe889fc7e4992b4bd5351cf585b2428848b950b24c8b2e90227331429eb17)
(b 59
(k 0x389e4478e2489024690a1d65d8ba371d14e388659bc511e48d4951e5e853c5c712f503310539e60a6b90b234f951ce53251e5e8326168f4154738879234bd51d034f08746853c7d2d649ea6b97aef)
(k 0x5d23d1f11ec90a4bd29c8290a4ca3687a35471965394a1ca8f0f3399ca888fd2b0e539d3414e4530c2d924090a71))))
(b 103
(b 85
(k 0xbd16410a6f439347d39479053a16628eac65e8fb17)
(k 0x10503e97457415ca779e44931c4d23c29c8f1f82ba2f050bad73bcb25e86b96c9a9103fd92e54ad1e799d63c9722127921c5b1bdae11aa34c54f3e53731e0a71))
(b 97
(k 0x63cf22b9c61a39aa675a226111a398fb2b2229589da9d373e98f05)
(b 93
(k 0x26ceb4352b45cc70de72886269e62b8fe65a3c86a3b110594686a053c8e3a978fd0b1ca5398f3746cbb05)
(k 0x10528e8fa7697b950b444f3272729464991b65a227a9d632c8f52cf5065e04cb2b3cd4e71))))))))),
(b 102
(b 82
(b 146
(k 0x48e0f395151d4652503fa23850ee724ed37a4aba92a33151aa4da76a8a7292a3321)
(k 0x1074e47dd340ff517e9f6a9c451d0f79c9fa3f5f6a9ad6659ca73a6429b21145257d83c964fb495ca889bab31257d9ce4ba723593925d258391541d751ac9b4e52d88906d5))
(b 163
(k 0x45a941fcb22e8a29d2cc395167a96a2f966794ac831fa3f5268a9966896a890634495259916689c40fe633293a259a25a8baa1091bd656658ca548f541dfa32d15484fb495ca99)
(b 190
(k 0x4dd6b1148c1236b8ca222226b4554d458a6f7474e72cc123254e47f16e2b8eb4d7ba6a0aea6ab4f713c2869a7f26e22f5)
(b 199
(k 0x10745519494d137ccb1664c92249bec09196672fd24519494fb49895c45be6e88b659149a92340d114d6726aa3a8ca4a7da8a0834cbed96293114d54d495076f9a257)
(b 64
(k 0x8ca22b537d450a521114445be5aa3292a3ad514cb332c9c8448d69388a3a8c9968b1239a9ee359fa928655348b1ac9b889cef5)
(k 0x119445251117da0e5ea4a8cb7c91b2d15035c56727aa4a909f606b7eab47f8892e93))))))
(b 116
(b 90
(k 0x2226f1f27d8ba37b2c7518c1c63a8f9ca918a1888d6eb0d60d711435193dcce838e229b6c0ba9d1e5ca838fd4dc9153622b5)
(b 96
(k 0x993447d39c5354545354630d518df6eb)
(b 97
(k 0x244489ee72a0c274d1359be318ae65a6e7f284b5)
(k 0x445d6ad2243c88a689f22ba5a6da6cb50b520c7296a4da5a509bc77868b51cdc66a8395bf0d35a744d96a659be689aa2294a758a69cd374b4eb26c6b344de91))))
(b 165
(b 108
(b 146
(k 0x39d0d2d5234d50745445676af8a66396a918f60f7798ea9a24e7b24e0f39272f52be5a8894ed2d499062d53663a0e20f49475394b4f711)
(k 0xc7839f72144d355352d454a6b2a33ab22b29126d6a63c44a4a728ea0e90a9a2d52d88a470d07b90a3a8a96aa8a5a2733f07b44d45591272d26d6588b5436e1a9184d6772d88a42f5))
(b 112
(k 0xe348c9b3543f9371151d3b39d072845353b71a429aa0e92a72063719aaa188a448893286916909ce839ea11140a5a92b8d07534e7484f53f9969d)
(b 96
(k 0xdf591748932c919ca839ce1bcfb959113ed1737159729970d04ee0e7b90a5a499f649539759ced5)
(b 98
(k 0x7b564a52a47919c8b0db96926909a23d9fc445ea90bec445ea549d6d5)
(k 0x8ea253b3d5c6cb1094c98efb41d11284d522283853509ce394532447b41ce75287da64e741c889cf0d222bc90235b8d3a2643f444e31ac8b485523eca5444f52eca14b52139daa93)))))
(b 130
(k 0x25a52bdc1fd4a1ee8b444f539d5293262888b3445ee4e5034752173a5c4c4b388976739421eaa93f899294a12ce329b)
(b 186
(k 0x14ca926481274b711515d52338be5b9ac5983cbac7b244f5ab872bacdb1ecea95a6ca131c1369da46811ed5f3753a1d69d3e4f2b51593962a75a3a6d8f288a428383adaa7932df697)
(b 74
(k 0x1350ad969664c94a4dbd5152468695a8cb944e94a4b86dc352d465151ed5ae7048ab61a5262a3da624b47b26cdb8cbdc1beb2152eb465369c8fe3d9aa638acbad2d5349b3dc7b5692f11)
(b 96
(k 0xf6e74443ae8a6abecdb)
(b 85
(k 0x22c4ecca3bab4e72a44196e930ad268ba639ca9b)
(k 0x11139cb51ea73a22932cc991b6759529b0f65a96654932294c72d4b74581facc88ad4a91ed374d2760a69326dce639ba8e848acdf6136b3264a572a2321)))))))))⟩⟩,
⟨⟨(b 101
(b 99
(k 0x21298de55032728b210c2cb73e479065438f20683c96e453f439954e92ec7c3d8f29090e11a43a9e352aa6e26e914ccbaf30fe17c7f499fe5c84b5da6a9ea71d3d393fd033a4f695)
(b 117
(k 0x951543d4de9c8da3c926a7890c253b59d254ab5c6b9cc32d0e3e8f639820a1ca59b8da14e871cc9ba79949f)
(b 93
(k 0x1fca52123c4ef3d5272a837c254a33886c4d2a8c889ce5274dde6d73a4979d22eadc73)
(b 105
(k 0x4444521c7f2dc350ef3c87f1e4632345d1be9e650791cd261aad7438de55)
(k 0x849ec613cce919c4e61292a222227349626769fe5522614f7e9951f35cda4a9e674ae484879c45258988e5c8e63bcfd14e2236f295aa85c4d432771f329d279)))))
(b 71
(b 117
(k 0x3c4ed53a14a521c8d0ae52896bb4ff435371b473539526b996469f414f4f294f64590e20a66428275c67b1e49f21caa95)
(b 81
(b 173
(k 0x214e9de8922c9314f719aa86a5413ae310a2676a123f5093b4ff429bea7)
(k 0x214932249d256766146d0953d6b29e10a26928ba93a3e2091147c6125a8f9050a1f30d29e9ca1aff0a73eb8cbd9dbf4049d95aaff3b65a224f54e5093b63e5e9aeef))
(b 105
(k 0x11a3f9cc3997a04adb21a322ea2421a4c174e6498de9d073208fd4e9da8ca141fd4e3791a1fa6f354cb71820bc46f175da0a2fd1850b1bcf93bd7a8b)
(b 129
(k 0x25aed444ff434930896d8fa20a221fa88bb50a8fa9c4d9127fa94449da8591a2768b5e9fe9d)
(k 0x26ec68b84a6e9d88f94e4dbf4da891542de8b7ea667ca6e85a2622cef3b484a9e9cbf63e057458824a926ed5ba1442e3e728c2529f229f094edfa2122139472cac125b642bf56e9d)))))
(b 95
(b 81
(k 0x9d9d2fd0937e95a208fe9592311053e72e37e83b63ae33a50b485458f9aa8997e9d8749b73b354e38897a5713e90a165c853884e3354e90a4913d9269d077a7dc65ea22d7)
(b 91
(k 0xc27f15415cfa378f5555ae74afc69)
(b 116
(k 0x631a46f028a75128b21c7d1d22751684a1691)
(k 0x1eb051214457e0ef6ba443d5036b8c288afcde4e85f9fad747cf32b54f07b2a9223791285a74a2e32dc1d29d22c612896e2d8de0f6a72e43a48b28a757edb))))
(b 113
(k 0x104f6851fc549de48872a9d0a4ea34a511a3f9523e9224f8554594abd)
(b 89
(b 99
(k 0x4ecf25142c5d3f41e5228d9fa72a428885e944611e4fd9da9ef30de3c9fa72a9ea51b61eca239a16309fe76a120ae28a222f9ec859ccf285)
(b 78
(k 0x5e8a25491a3ca1211aa92f63e450a246d7a4891a276a93ca12f3119278de8484b5fa9da9c9347cf285)
(k 0x53d092f435037a2cad1e4912293b4e4917989cbcd1b424bd52845b6c6f294913a50942c443b41e672909aa56b8e3e8d9b65e8851397991b3b58d1f38cd5244a53b4df2f62257)))
(b 83
(b 81
(k 0x1051682a9c14d5a20a0a932449f126539625288b24ceb37e226395c498fd3fd11114f33b54e489cc1e6e39d9de8497e24d0a8994ad7)
(k 0x444a929426d7e0babf2b4a96bb8d1f088944bf5393e54b6c33e5e7e9de30a768f95252af43c427afcf93bcaa84877aa63e0c2a9222911a4513bde68d))
(k 0x61274a92f49797a269622ca44154f34d86a538b28d0e34d82d9648d1bc290e35f9054e85))))))),
(b 112
(b 71
(b 173
(k 0xabd654586bd475c9c53e8aaba2e939f305)
(b 52
(k 0x1cb3946d2729ceb3fc45e72b73d43fde68693a8ca2e49ce3538a6c352772c7c9ca2e79c447fa72889da8c9ea928ae94e474969f05)
(k 0x51d172dd1b4ec49d058ea365b9127fbcc4151a428ba7a9527ca4f2f10d5b9d6959ca9d8c6062af2460a93a2337)))
(b 159
(k 0x88a6c88a74ff23a4750d27672a093988a4e3f15e21b393fc7fc451f448f247c9d444e363)
(b 87
(k 0x4451729c8ca722ba22e53ac2bd1ab7119729d693a1e858c257a2e4351749cf29d)
(b 175
(k 0x1cd1f5251723a8ba1a8ca729d4443f93a3e88d579265389b05)
(k 0x71468fa0e74d2de569ba1626888e05ca8b88d2650b2a4465ca1fa6e26a0a388591c6169d24c436728ca222ba86ce4993ac87a6a0a2b68dddd8b1bd3b9b90585a246b1f)))))
(b 109
(b 175
(k 0x4e41f60a47888c250d3889a8b96e4fc545ba72868e28c9398ba221275d21df614e591bc4d48e0aff0c33896eeb)
(b 183
(b 76
(k 0x12bacc353d3b424eb3315351d0b11ad3e3898e3ad361ad4d47ce4499ff11)
(k 0x93454f921d3955c2ea8a3190e26dd61db154452612b47b1c930aec647b3590e518b649a0aa77fa349f0e24d8c3195265b90a4e8465ca891f52b2753ec5))
(b 159
(k 0x12986a7d3b48d114152724c4ea2e9ca7a38a564ed634e622ff18f2de9e93a2229c9327d3111e5ba0a91d3c47c9cd61e49d30d054e449c44b708f999c6c715)
(b 207
(k 0xdef518ea29fe46c149d1c4a72dc498792c47129cff6187c934713948d4796e8520a85a3a8a8499c4ff29e564e4f520b154a6120df454544158e53bfcb78b8935153923cf54564e65)
(k 0x8bd24b7444c53fc8a9d62ae5b8cb0d3eceb8484cdeac355ceb2dd458b90d49ceb1e428b3792a2a93c24ff05bbfc934682ba4cff3c831a3d1137c5ebe85)))))
(b 100
(b 113
(b 159
(k 0x53d3143505475151fe4e9223e87fced1a87ce475)
(k 0x3fc4ad1a4c8baeb18a46b94275d6aea9295a0ab7a1aab92b46c7d1709cbfd155155775a6e2ea125394f455ca1748d4ee0a8b99423e979fe5d4ad174cd067509975a765393b82a2f0f))
(k 0x72a7447d3a53c575ed6924e0a42a24910379d60a3f90547c75729267593a25f3b124f91751749c4345d9ca3293a2ae532a1ea911561a0a8fa1e798eaa4a32a7))
(b 94
(k 0x41bfd1510b43d861eb0d4551722f273e505174caa928249c5748e228288f9c48fc45ea41ac4a3)
(k 0x45bac8730c9b0c375aa47b3d41fef33d56e72a8c1598fbfd7a0a34ec3df63d9ea86820d7a3d91e86bfd6e23e7da56438f6ff53820d3a8faf41fe8a539fe61916b775a64b1)))))⟩,
⟨(b 129
(b 176
(b 97
(k 0x1190673190a1d263399f4a536423dd28d0ba6d)
(k 0x79a1c3ec14f516382a368b9058990a4392f4648f93d949d8ba25b3b3fd214ce2e9797a3a64e899b49b9fe6a9fa4e8a09cd173f50728c8f1273e8db053fdd228d05127b5acab6ab2b1c5cfd23deb39))
(b 99
(k 0x10b4e4f9414839fa276f582a172506aaab0ba78da7ea727c9caff051a790a20a2b4e4f54d4a72e9fb1b)
(b 169
(k 0x5d0be4e62e9a8e297851bd4e92664a132615e8712f4ff57a349a9353e5674c88ccd57745d679d84d673252f64e899f429cbd8b9f2938f553ce992a8e6d)
(b 134
(k 0x1ea7ea8f1b1c4465f27ec94e5)
(b 92
(k 0x8ebf65aed41d03464839f27ac94bd)
(b 85
(k 0x22e89a4eed3cd253a50747cf51fa83c6c29e76ff)
(k 0xa7bf50b55c8d1ea7fa731751c3d4e253be445dfea7a0e8c9fb1f1177f9ea8191345dda11b4f3647d8f829f3576c2c0bb4f76bf4f33a453bfe7673)))))))
(b 135
(b 177
(k 0x26ee532cd73a5033ac242d7719ca53a224e5d3171d208146cff393aca7486228ea6292a8af3)
(b 187
(k 0x425ae5c9d683d4c7ca167683d63e42cd51123e1283abc88b947c839c452540dea83c5c40a0e07a9ccc67f2b622f3)
(b 197
(k 0x1b47f8bbd4ad3b42ee5e8bbccd1264af0e7030f54ea6e8ba365dc2c96a421eaa9495434862ef9)
(k 0x22eed3fcf73ccf91728ba3c4e60e819e6d71257ca3e799ee81a368888db95217fa743e6727ba1674a365d88d91d967288fabd331d))))
(b 109
(b 99
(k 0x3286a2c9ca71d3cfd1f461081799fa718c2416224acec354e64a8b67e8c2853a437e12859f279a0a1c68f7e905749c43d8e2748c2338e61059ca04956a882ac4de5d)
(b 87
(b 171
(k 0x50d174d5335ad5342ca72731126a72a7238927889cc1fcc653a3c485414664e9ca0e88a3ad7)
(k 0x4ed031724f11137819117a9aa3e9e68388ba9d117fc7c2b54f4766e4d539394a74462e14f1742d25485f2fd117839fe1179c98e22e9))
(k 0x2b5434ec416764abf4b90f33e91a90a167c9329b88e9c49923c738498449d721fd273e83d23c811c50b1cd1ae9)))
(b 99
(k 0x9c9ec388f6288de951a491234891cc2891a389368caf415b328b34f10882d3cfd3e511466768711779a3688a6e8193753d633a6163cd1f45d4f8284ee0b39524cb3b5fa5d)
(k 0xff3974a44fd1b4a901b69eb9155fa651e64dcf34e4f548a9e21d525ca32d71d2909e68880ff0574c44d7489ca184a72f55273))))),
(b 149
(b 112
(k 0x7ec753b35d1318a4eabe4d8511bc8d2de7653c953c5316bc344e51d7ea268dabe6ba629389dab52746c2367739284ed78837a453b26c9522559185634c5133fd7b11)
(b 176
k0
(b 142
(k 0x13f3946cbd266929fe549b695a768d91a213295ea744ed253161a8da121430d949295eb0c9ca2a8ea36b7)
(k 0x2132124ccb3b4bd35d130bd35e131512f9ca569d9394a5864dbfc38d0990a5221ca97f8e61fb1d3fd095bb1c9d))))
(b 113
(b 157
(k 0x4bcfd94cad214d4a92d53b2530d09da7dc66292e76a1a8495f1d06baf9fe7697a7eaae84884c553b34e62a135f55e561fae325c8e8fe5aa54252cb8eaf65f07)
(b 112
(k 0x88a84c5214ed46d2108583890a45c6849da4694228676950ed8ea0e889391fcad9dbc445a0a98a4a22d2583a1213b3fce5373ad1b889febd)
(b 142
(k 0x835e8d71b0bd9598a7ea7612efd2f65f07)
(b 132
(k 0x83ccc27e1a266af3f44b9c73b83a365e89dabcbd88ce412f07444953d4f618b074253e5e897d3cfb44423511579fb3b7fcac579fb1d17aeb)
(k 0x11b4faa4f53fc2770571a0e889eb2b0f11ec7f908973151b515971d)))))
(b 125
(k 0x35c274ff5e92e4392a6b84157a7fc1cfb35c24e825e8e311959112c49721e3ad526ceb)
(b 191
(b 101
(k 0xf13542d6222aa8a6fa9e898c7354b51547f23676730877db0cef07ec753b44caa9b8ba3d878a226a955375aa9ad7)
(b 89
(b 157
(k 0x22a8ea438f4ed07046c560e8e96a759ead7)
(b 112
(k 0x4344ed2115dc60f99dc85313b5e25ea4b0544c8e98a5ea12929ea78b5c1fb778eab69889ca452152ec6272d546e26568fd56c46bc5831a487494952f67711)
(k 0x54c1642e31ccff14aa89ff111f6df35c2b49f38888af47330cd79588aa1cbd3f54537e3a0fa7ca673b44c71469d6d5)))
(k 0x6abfc1e4918398f0502bb5656469d64da3a3d90a2f4852b4915ac44ef0e348849dc637a44fd1856a20ed52149b3acb53d51377a76d7)))
(b 95
(k 0x435b6f105ab6e7294a4a639aa77c1cfb011ad539c860eff0933fdaa429d256cbd234550e94e8c22a8826b9e56b11)
(b 99
(k 0x1e60edf4451d1740bf0d71839c35e25e8e3839fe17b7715622b5)
(k 0x3a56b21154970c7039aa5a91a3685ac846a1213cbf4af2f4b53c4fa0faaf2d47f2a9cc3561a8891b2f56a92a6ed70aa63a3a6f9d2c3)))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x42040100000000000000000000000000000000, 0x40000000000000000000000000008000881a00c0000800000000000000000000000000) :=
(b 119
(b 142
(b 161
worker1.2.2.1.1
worker3.1.1.1.1)
(b 122
worker0.1.1.1.1
(b 112
(b 187
worker1.1.2.1.1
(b 177
worker0.2.2.2.1
(b 197
worker1.1.1.2.1
worker1.1.2.1.2)))
(b 117
(b 187
worker2.2.2.1.1
(b 179
worker2.2.1.1.2
worker3.2.1.1.1))
(b 102
worker3.1.2.2.1
worker1.2.1.1.1)))))
(b 143
(b 117
(b 161
worker2.2.1.1.1
worker1.1.1.1.1)
(b 112
(b 121
worker0.2.2.2.2.2
(b 101
worker3.2.2.2.1
worker2.1.1.2.1))
(b 122
worker0.2.2.1.1
(b 142
worker0.1.2.2.2
worker3.1.1.2.1))))
(b 135
(b 112
(b 161
worker3.2.1.2.1
worker0.1.1.1.2)
(b 117
worker2.1.2.1.2
worker0.2.1.1.1))
(b 123
(b 161
(b 117
worker1.2.1.2.1
(b 157
worker0.2.1.2.2
(b 132
worker3.2.2.1.2
worker0.1.2.1.1)))
(b 179
(b 117
worker1.2.1.2.2
(b 157
worker1.2.2.1.2
(b 87
worker2.2.2.2.2.1
worker1.1.1.2.2)))
(b 149
worker1.1.2.2.2
(b 173
(b 95
worker1.2.2.2.1
(b 71
worker0.2.2.1.2
worker0.1.2.1.2))
(b 125
worker2.2.2.2.2.2
(b 113
worker2.2.1.2.1
worker3.1.2.1.2))))))
(b 115
(b 179
(b 112
worker3.2.2.1.1
(b 117
worker0.2.2.2.2.1
worker3.1.1.1.2))
(b 183
worker2.1.2.1.1
(b 159
worker3.2.2.2.2
worker3.1.2.1.1)))
(b 159
(b 113
worker1.2.1.1.2
worker0.2.1.1.2)
(b 163
(b 95
worker2.1.2.2.2
worker0.1.2.2.1)
(b 117
worker0.1.1.2.2
worker2.2.2.1.2))))))))

private theorem closed1 : ClosedState 279 (0x48040102000000000000000000000000000000, 0x40000000000000000000000000000000821a00c0000000000000000000000000000000) :=
(b 169
(b 167
worker2.1.1.2.2
(b 143
worker2.2.1.2.2
(b 119
worker3.2.1.2.2
(b 149
worker1.1.2.2.1
worker3.1.1.2.2))))
(b 154
(b 176
worker2.2.2.2.1
worker0.1.1.2.1)
(b 124
(b 113
worker1.2.2.2.2.2
(b 141
worker1.2.2.2.2.1
worker2.1.1.1.2))
(b 149
(b 163
worker2.1.2.2.1
worker2.1.1.1.1)
(b 119
worker3.2.1.1.2
(b 159
worker3.1.2.2.2
(b 164
worker0.2.1.2.1
worker1.1.1.1.2)))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3.result
