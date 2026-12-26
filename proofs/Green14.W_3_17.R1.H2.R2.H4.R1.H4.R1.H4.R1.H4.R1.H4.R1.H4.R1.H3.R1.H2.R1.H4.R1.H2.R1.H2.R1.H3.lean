import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3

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

private def cellTable : Nat := 0x8842a11068240a00fe7ebf1f6fa7c3d9eaf479bc9e2f0773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b556aa54a9d4aa451a853e9e4ea6d329749a491e8d44a210e8541a04fe7e3e9f0f67a3c9e0ee763a9cce471381bcdc6d361acd26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984823110803c1c0d0602c14090401c0c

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
private theorem worker0 : ((((ClosedState 279 (0x40050100110000000000000000000000000000000, 0x40000000000000000000000000004004004c0000000001000000000000000000000000) ∧
ClosedState 279 (0x50100100000004000000000000000000000000, 0x40000000000000000004040404444404004c0004040000000000000000000000000000)) ∧
(ClosedState 279 (0x400000000000050100100000000000000000000000000000000, 0x40000000000000000000040404044404004c0004040000040400000000000000000000) ∧
ClosedState 279 (0x100050100104000000000000000000000000000000, 0x40000000000000000000000405044404004c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x40050100300000000000000000000000000000000, 0x40000000000000000000000000005004004c0010040100000000000000000000000000) ∧
ClosedState 279 (0x4000000000050100100000000000400000000000000000000, 0x40000000000000000000000404045404004c0004040000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000000000000050100100000000040000000000000000000000, 0x40000000000000000004040404044404004c0004040004000000000000000000000000) ∧
ClosedState 279 (0x400000000000050100100000000040000000000000000000000, 0x40000000000000000000040404044404004c0004040000000000000000000000000000)))) ∧
(((ClosedState 279 (0x10000004000050100100000000000000000000000000000000, 0x40000000000000000000000401004404004d0000000041000000000000000000000000) ∧
ClosedState 279 (0x40004000050100100000000000000000000000000000000, 0x40000000000000000000000001004404004d0000000001000000000000000000000000)) ∧
(ClosedState 279 (0x40000020050100100000000000000000000000000000000, 0x40000000000000000000000004047484004c0000000000000000000000000000000000) ∧
ClosedState 279 (0x4000050110100000000000000000000000000000000, 0x40000000000000000000000000004404004c0000000001000000000000000000000000))) ∧
((ClosedState 279 (0x104000050100100000000000000000000000000000000, 0x40000000000000000000000000004404004d0000000001000000000000000000000000) ∧
ClosedState 279 (0x100000050100100040040000000000000000000000000, 0x40000000000000000000000404044404004c0004010000000400000000000000000000)) ∧
(ClosedState 279 (0x1010000000050100100040000000000000000000000000000, 0x40000000000000000000000415444404004c0004000000000000000000000000000000) ∧
(ClosedState 279 (0x1000000000004000050100100000000000010000000000000000000, 0x40000000000000000000100401004404004d0000000001000000000000000000000000) ∧
ClosedState 279 (0x100000000050100100040000000000000000000000000000, 0x40000000000000000000000515444404004c0004000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 186
(b 90
(b 111
(b 46
(b 181
(k 0x3550c8f26c7122446eaeb7c1c3b59e6f9533f5d67d8a9a8c894ec9f1455b67d7b43e1367)
(b 199
(k 0x4250537c43e02d93ec0e2975891ef31be6c8d67586b225a2ed)
(k 0xed3ccd1494bf0fd4f9f675a12631bc1c5da3591e6c86b3f60283a1c6fa4a829e67d9a275866a7cb11ac8326cd11a603431b2798d9849f2419254f505424f30775b9a25890635c049dc1ddacb)))
(b 181
(k 0xabc8d53127a9ab6a0a72969dac0af6a1e44f919e7d9be799964e9455ed5743c8a614af32c9d3044543e13670c2cedda8dadf070d337)
(b 127
(k 0x364f331c6c9e70920cf90406774559cf94c5096442e1f36722834aa70142d09a78399c4792056f83a6eed)
(b 199
(k 0x96bace33cc8346cf90d1719b222a0eb3c2440982579a2358591153a4490121cbf2bbb537)
(b 91
(k 0x63a120356cc05093e5da96d3c425da6fc1d37)
(b 202
k0
(b 208
(k 0x1da7c85e8b7f1454850f3e6fe228d30103f676879f37f8c98c7cb0a79a967e98287a4a8da4e51)
(k 0x1f4f41d5b46c405da7ea12478e73b1a2b3b0ab78df3ee4a758a9e154f41d6f49ca33ecf943e3263))))))))
(b 121
(k 0x7b9f676b0ca3444889427e9f6cf1624f8ee969ee518be9098e29e9ba86a1115989eea2aa2a30ae60a7c932c5dadf)
(b 131
(k 0x1b275cc437e62a185a65c04e34dc24c8a83a6e658ea1693f0d)
(b 141
(b 127
(k 0xed3ed0d22a1549d4c4df76adcc709d9c5da8aa4e11f5384a1eaf)
(b 123
(k 0x1012ca74a127d0d4c4df04f97c6a47a122124b41a862aabd1b21a21e02b1)
(k 0x76cc4f920d1b1ee86a625091e4f886a3d313dd154856e80817d3f3124d0742562df08c95d8e4e8d64ecfd4353541441a4263bdd314056ed3)))
(b 101
(k 0xc186a363a843ac5a26392eeb05780962c310ed320a28af3154c1274b17698e699a2cb)
(k 0xaf2c4fd086a329f2859a4b9f649a027198e27d0d0f74c50e8690d4c4874fadcc70a3988e6b16f893075abd01ae8da8da1c6f1a49f618262714f93ab70ca5890635884c8c691447939a8d96ed))))))
(b 102
(b 111
(b 66
(k 0x1da871a27da0a85cc43b553013f51b50c4564484a76cf83521a60c24e942f0aa1af6a5aae7cd9c436126f9d6719b337)
(b 68
(k 0x3663e2cf0d1694f59edfa33c5432de86a5a9f9e287838e3f854fd3784c8c0e86b224849da871a9a20e6451b4768da870786ca4301414fb434f10836c88968c245b53)
(b 78
(k 0x83578c4790a414e1a79884d4d0e3c8c60ce8328cd11ad02578b493)
(k 0x5b53869bc212eda9ab6919e6a946406bd1cec5a3b4e955d3fa9a6e8da049318c2329b2980a0630c5360f2248a2ff1b23c832ec9b0c45a79))))
(b 141
(b 119
(k 0x1ef0950cf946cfd4dc18cca3aa3636a84f315b2a5315047f849fa90a4a7c9092a4873e602e3)
(k 0x23c0aa8750926c33449b27ccb3043b60247a1a4fa62404f74349f4c51b6f886c54a124da61da7765adccf1da0eec317e124b93e8da5a1da84a2b0167936a9))
(b 131
(k 0x3f50555d15868359870d46c40586a176aa4df24cbb06f3ac81869a220cf95d926e3)
(b 101
(k 0x4661acb3dc3a66e32ca534cc3869a2eb3ccbb24c14ac33e602908f14650169843c44eb4dd1f2427cc0576e3)
(k 0x41a4ea6b7057b2cee669c65092610d6f9dd1b284e30ee548a6359065bb0c6724cd143bb4bb)))))
(b 82
(b 104
(b 123
(k 0x5ad0b46cf31552759d430d91b4824d90e5f87a4fd273e4ab3b076c04d9339be30a1a1e97e0f7bfb649b799f753)
(k 0x2a4364f35d8d9079cc47b30afd4331dbe69a5c368209b43d6f9c67993675adc3117e4392e8091e529a6cd))
(k 0xc371a6c348619b4731892e1e8f2a510b2a8623caa41da9b3b83e6021aa329b424eb30cbf7191e1a68ca6ced2fc8737d8eaf))
(k 0xed5fc551da439260d9438b51f0c55a6d0e33645a36443a626c909548b50d47d5a891e45b99a719366c8cd364932fd0d47ce332c00916d4d2e4d9555a81))))
(b 76
(b 216
(b 90
(b 188
(k 0x365468f035d155a55bccc30d998ae697a4f0913179a122e99481)
(b 194
(k 0x1213bc3bdfa8aa0a65b6461b3c32ca32cc976c877b3c4951ed932d5b09)
(k 0x10992b64fb33cbf14f80a2a6199e09376aa20a316d0567968cb6f0ed789ea7998f57131969faa2e161a182ed0ab616ce9ba9ead1961323)))
(b 110
(k 0x8ab64e3494bf59c33e127ea0ac88ea7981d61280b0db3273b4262b330cf34f47516a1b1b24a7a9e61b37f24ccf80854b4ca333cdf3cc1553643946419dac3868a32b4ed0972b946d90f61323)
(b 114
(k 0x3bd5a61c34e33acf537c4047537cc3919091d63e459d29bbb4619524d880b0d0914f16c9d3744b64fb)
(k 0x47d4acd2b46c90949d19484ed3ad05434e73d4e34fcdf4bd5a6896a8f8a526d27364cf3a4973a9f632a251b06cb0e4ea1))))
(b 192
(b 206
(k 0x42410144aa4c3769a66f9de90acc8f1b4cf056c25c67b8c34050976aacbf)
(b 226
(b 110
(k 0x7ac3ced1da7ac1c969de6794a6f8df7992d294ed20d870d0d138d9e0aa16a8c976c9db09)
(k 0x2b50d0ef569b430b0937cef30db2424f54b4c322dda55cf330c750ad549872d22e1ab32fccf1da146c327e1a7ea1e47a1267898c34f30e7879e660c255a85))
(k 0x2ab642b51212744c24a930d2146db2b32fccf038a6e1a0e73cea3214d45458684c34cb56a14305b27baae2a28da4f4352d47424ea2370d4266eab)))
(b 188
(k 0x1e60dd7d4741d374fc0a90a609029f879b6566611431698242966909f69f83ecd9b999ecde3612929e679)
(b 208
(k 0x4fe5e93aac7c8ad9396e4fb0a3295621ac36361ec0a144290d21b0f4dd567c9251f0ad43d1e18eef34cdf3cc7cb64f5599f66787ba8a56c3d213d5374bd3f559e4ed)
(k 0x679b32702ae1ebde8e5e0d980e464ea79436b4dd1f0ab2b57f296629298e979552cc752ae0e9fa6e93a3e14566e1eab2cd1f3ed072fced4fc9250861a84893a5814dd2f49d3f1b4c130d2c79)))))
(b 206
(b 102
(b 66
(b 188
(k 0x15342c549767d9da18154a859e2a55b09)
(k 0x5ac202d99495a33cad2861b3b3c4e3076dfe02177373b4cf0d977ab483849360754d906c332c366cead0eacf86c8c39cef569968e9465b9768a9a26f9ee71854c050d4dcdf1d456b2ddb0b))
(b 46
(b 111
(k 0x8718c248f11420ce33eea611f6cc25214650d91a22789f2879650b0e3a98689b254c26467c8671b44517616890fb4ee3e7c9e28d8451752d19e168110b47e022e73b7ca361c6632a4a320e1279)
(b 153
(k 0x969da9b424d134cbb0a0d4d1b2a523849ee4db6485a125db3cf9)
(k 0x39d52cf13b879f224abb84b64366120d198e6d5350df71b087334c31d5da739a67d9be778832a45b23c771ac9b2acd128d9e106cf1acab2dca3187968ee8f46db30d)))
(b 70
(k 0x6ca0cb71367d9ce7797621d0d46db2679dc1766b6c99e3990143536e310d3e50f14877a6c3f3c83661276d4d0f1da84c8cb2ad)
(b 68
(k 0xfe4792645101679b29b937869db2343c135da1264d20c776c909435c71f)
(b 72
(k 0x4d30c733ec7b9f6769c69b1524988a3ba1a7190ecf02ed423bc24fb136a67cae69ba1e78880aec771349323e4602f7f3ee36d9)
(k 0x15aaf43ca121d0d0ed5099f0b056abc4921c1e2699e148731f46c479063b86219e4985c872b49a4d89b33c26cde35ab48a79))))))
(b 82
(b 66
(k 0x3b4f949d230e34d9b263a12af1091dd2e2032338d8685aad1b1b2929025f8bf7499e548366772738c9b3dcbf3b438e2a86a86f93ed86a1)
(b 46
(k 0x23ca09527d9b28733cbf2ac618759de61c35667d96e8da6c718448cf236c97e8899a3c9be679f697)
(k 0x34430c8750926559a24596e65bb48f1a661892558c33b4fb599023ca6c6f88a9c676a85865591e5d9f6bf1420cd50a3c9b2048b2ee4a858df2aca133612126b3276188c2a125c8b618f2d9)))
(b 114
(k 0x38d0d2466f91ed93ec43646768a277a227c81be12d9434ed859f6ad2128f82e1b2569370b2286ca3cba0b571bb4c734cdf23c4d91e4f9bed911e52a12268ae44ab45a79)
(k 0xad24e126d174550d9054c25b2769c6ad16a247915a22836612ad368ba2493608f42d5a6d124b7168cb54d1b424aa81045836c30b8549544d46d251cc8f0ad84952519c62d3c87195a608b502ab))))
(b 216
(b 66
(b 102
(k 0x34cb3a169da129ba36ad19691a6e619e254a028d99aed0bb4de128ca2a789de7aaae80859d5217175378597f8db3cfb)
(b 90
(k 0x61c8c46cc36f92e639a265936ed4bd270f3454f749d0b6fafc49c9758a362126551936cf142939120d629168b224ea11645f26d02ad)
(k 0xad16952891368da5e9389b4bd1b56a0425e46067ac59a5b92e69c9ced5095e750879b8cf49cc32fced42d1b3a95aab)))
(b 46
(b 90
(b 141
(k 0x415090f5618495db6fa7856d3e130b0b198ab2b7a12262f35149d56509308ea18a871b051b7dfa4f95a69996619ee2b52d80856946af25c492ae1327)
(k 0x48d3e658812750e4bbb49298677a3697a4e798f37da6c61842deaa36fa427d93647afcaba4e189da9da1636a5e0de76a5b2321b2715d128d885cb486c9cfb0f44d4bd02ad))
(b 102
(b 190
(k 0xcd80bb4e33bcbb3ec20ec63b902d90ed669be7d9a2236bb2b44b55a8123db2c1)
(b 188
(k 0x4343ecc285a1a26dbd09)
(k 0x25a84c35013d421e122af0d6190d659eaed043cb48386a2aa78a19bc21cb2228c33adbc892c6c2d3e02304832a4ab23e12d90cd26e427aa12a7843c34cb282b7aaead76c2cfb)))
(b 92
(k 0x12326c7547c9728d2f49cc11b42a50911e548ee4ba9eb391847ace4e36b642a48a2cf0d16726c252721b1f0735487b0b5990210e93b650d47cda2eab4fb)
(k 0x79a0c1f6875997e0494391e749f6b31cd362cc09323599e657b651f2fcfb4b9d4651b26099a1e8c2368fb1b4d94b871a5cab5694681))))
(b 82
(k 0xc792b6430c92ed2fc650509376fa1ba5374244269637c9b7494b1f3c4cf11e1f76f334875099e458655592e4da131b1215f95659861a4cab11e39909618caa16c88b2849730d9f27)
(k 0x56bcc294ad23cda97a3e8128c9b19449cc32b66eb3a5e2c8daab46cb3))))
(b 66
(b 188
k0
(b 226
(b 180
(k 0x2142b50a4d95690943254dcf50f560a867ca6eabaa4cf0ad40a462b4cf48c8b42912508ea2166f091ea56a1ae915a1ee8732cad769c6849de69976434ad48cef2acbb55d434dd9e9d)
(b 178
(k 0x25c26e46249028499e4ec8156942852a4af22442828586752167619e16a1646ab)
(b 192
(k 0x7abf5213cc6f8e60af16a1475225860f2ab548fd3d4c2956cf3bc834ec340cf1d92f85428ea26e8b28cad558a93b52915b5d99e439dae308b6cc34a32153710e448f641a6ea5ab53b09)
(k 0x4c53b4342425dda67982849b2869165195a136cb33cfd102142b12b5865789239c346195a57c250a0d95d95a679de7ac242edee768f567936779f7150ad41936769ea20cad679a30d4ecec42cbd4b))))
(k 0x10a1d537424308d99b99e3aa7676ad9e23c912f910a9a8509527567812161ced42429d5376c850a6f6b0ad8495226c1d612a132cad61cee1b270a13a8c21864b9d4792b4212a365a14af9dab707)))
(b 110
(k 0x10d1246d3d4f752cbf03c9da3133ca120677074dca083b64acd9e4759dad6368769d42b51e769e6870b)
(k 0x42413616813cca323cfb26c1c6975f83d64af93a50f4d89d97e8599c2fe166d25c3a41d9da9661508f27505a76a8610d75dbced859e620f3b50cea9ba5eb3))))))),
(b 164
(b 190
(b 192
(b 226
(k 0xa97a9a50d1d440dea5ae1a9f0529d61b3511d7a9c62a4e586adc385ae64a1a5c86ca3cd72dcb515a5c96ee17a95efd)
(k 0x5fcac544d30d3b5134fc386bec2a82a7c0c0975b9be5ab84d28685bb8606b1bf49586bab4d23b5720d2651256b2747d0b734a461a0a930e3d5931eb737caf5d49d81d5d09))
(b 112
(k 0x39beced1ecfc376b2752b40c40c9a61)
(b 102
(k 0x91070a461a7ea02102917a9f671adc7d1fa2e9025b854924fb175229dab4a12eeb9)
(b 222
(k 0x1f6e17ea32b71f684a22cb05bbf5c27d8b984b7c0ea917ea562446124cb97d97ad70916c9c695a121231d5152d4d448b8e068c85aa454f2a4c915a7192e5496e8eb85faf5)
(k 0x2f70316e21b4748a76819725e9923f5be2dc51d52912f53b59c4f9635ad3b5496ec97a9d4a387dd1d6e9da122d6fb3d43d592385ae5e952b5d1dfaa1d2d19)))))
(b 192
(b 210
(b 181
(k 0x48aa450cd24890e70870adc933a9246f2345f8d324ccb5497a709ae3d56e652bc2dd96bf95a5782dd539583cea9d)
(k 0x12b2fcf332cd72d53d4943264a6baba1d4652ad5f3ae5690c14e10df494d277a62a7a4216ec92a4552b4af245677093afd1220f55b984cb194d25793a152f531c9d1ea7eaa74f5066303))
(b 218
(b 181
(k 0x126ad2a49d2bc2b47a428c25e94a57869ae53a64a7c295365693a57bac11492428ca4c95e4e871256650f572b7069568229856e5293a91)
(b 176
(k 0x48a1d31264cb274274bab3932ad10aaf0c23287a24a6a4393ab71229a83085d6e7595e4eabea915a698d25b9325793ab9)
(b 175
(k 0x5bd4c85274d92a4af0e125d6e79a32f50d20b892bf885244c9a786ba149d2eab42a6d72ddda0cab720c9970870add92b9)
(k 0x37d7e8ca7c911eab71317695246a4a5c8a96493a2a4bf32cb5172569229d2365705))))
(b 214
(b 176
(k 0x15242adceb2e4af0992687224aac3d57e54996229c691)
(k 0x8a96e709ea489ae6fbdc242b734a2a7a922fd184af121a9992479c2548923095e48825d5ad9324d37ac0415ae136436558d91b4853d46134854bd4df648c91152309))
(k 0x2e6d7015f4e34851d31c2ae924f8ea6fa3a57c24a09a66ba6a75849244379d4eb528a95b95f0d))))
(b 196
(b 210
(k 0x21a5b8ea8890281984711a422303a7a2682d7c5e96e3a9223498f4b036af17a1261c9d4712049115354bd56e6044d5795a9d)
(b 218
(k 0x5bd4ccabd0955f02a51a5be46a6409854f29e30abc2dca9a98d71855e6585b8e4d754d729d)
(k 0x38af53ab9244611a444522af96e1723086c914ea060c309404b92b50357d3d052e657cb735c1866aaf4ee9ea98eb67)))
(b 204
k0
(b 184
(k 0x17b5dc5e816bbd7d530b92dccb2497a7515a5c96e9d46496872a593a1e7031bec9a0a320933cd7c9d9aa2294d3c16e4509492af81620a792f4c92682a4d24989364924ea04965c0d3b47)
(k 0x1455f1e4a78929d4644d1d49123a4a42dd265695f256fa228695359ceb96abe16f294d541476333f0a9658bf7a93a5b95e56834cea52aa43d552b72b4f32d6af0b70b93e57a761b47))))))
(b 184
(b 210
(b 173
(b 126
(k 0x5ab34a9384923cc152305ab35d6709de79b7c549c218f25386be1523ad7d739993644a46e7)
(k 0x892746b95a4e9be50d9c5b9ae4eae41cecd25c751d6af8ea54adc920cd73d7cf209b5babe8e92477b1a70e1646449a40b56fd45673ed1924c922be3ab9c9d2e493464f303))
(b 171
(k 0x1b76d2d5f1e46aa7475119769a22e4a5345e67193a13e9596aed3954136ce3344e15b82ac7234d9d1f234729d5ae9739c4cd5a5aa825e9c65c94a13356b3cbd7384564acb34465d04e75b9c2eb)
(b 165
(k 0x76a37534cc76a2a72b5424d8e70b252b064adc892b72a154d54e82de2a4eaa52191a670d0794ea6a13acb344db4d4b7828e13adce25dbf03)
(b 176
(k 0x3a99a20ae1549be4923a17754cce0a9aa327911209a4eaa74f04eb2d6e639d4921da7193b190ea4493a5cc145a95a5cb9cf2eb)
(k 0x1333544cd731531cc90e1348ea63a564e9ab1b19654911474cb6b96e4d99216e69234c91d4d5708499e52b154d52249d1a666ed)))))
(b 226
(b 192
(b 214
(b 173
(k 0x132ad2e4850394496f3cb24490df9690a5ba8254b321cead3acdf3bd412169669)
(k 0x135baa52ed38d150da809ca96a2a584e384bbc0699590aad3b6124d9c25f9925bbcc3b4b7214d270842616791b5aa0b790a94df42592f7))
(k 0x24b9c12696ed454e50ad5492e669727390938c79335251a5de0e554a9237c3437c25e62dcb931c9738c9d354e1325ef3f))
(b 157
(b 180
(k 0x2a4756153306495a4d3c8f7248e2429422a856a9e79124735f03f69ed511493568b92aa563e9569d)
(b 204
(k 0x1442867e424fd284fb3cc99af934490791267e750356a88a248aa9d)
(k 0xc9274ad1da81b2a4e8eacd2e42dd6a4e9c256992a91ee75a1a5c93a23a555091a3a83aa851f7daf41f6753ad09caa3e0fd6aa769e15aa0bf5094a48534d1d0ada0c0c2e5428fbeebe79)))
(b 147
(k 0xc72fce514f4096e2b97a248e6a993a70a1a81a129484ebbce185bb43b4fda793a70bac3f5269f97a3a9726b9d64e84993eed5bbdc2b5967b96e05fc855b4f4b91af3)
(k 0x14f40ce508766a0272883709a6f70e5669c2f322a7789ac252d76a16728eb274b752c8d103a0a5de6cb055274bd405ca2029aced2925d1d54cafc2c4ba7eaf9eefb76856c24fb2dcfd405e6d7))))
(b 206
(k 0xb70e54f174b9a59242dc92ca879ae4f28942c18ecb39ce33dc932e4cd249be508659a4bf3c852b257a750fb38c935b996559420f33ca168f8e43c902451ce5d5682e86d729d)
(b 214
(k 0xfd3c9a51b2dccb0e73caa66fc0c17ae764a566ad2cd705badf03249aa3490a949722e4f285a2439cf25597275a5676a027ba36a98a939ceb38e069d)
(k 0x69225533bc3e9f672a06a98a987964c14e74cdde40d0937d1b0753c9f65ea773335ddb5f1426a9724b9c25b8ed8197a9d)))))
(b 176
(b 214
(b 159
(b 192
(b 218
(k 0x8a9c701485454d41e5aa658ca1e8655cc645a95e5b93a4295d5c9bef709d5c95e549564398e2a522568912b47b31)
(k 0xcf22a7196e8e9daa0c64b52a45ca825b95aa9cc40b9afadf9f63cc25693a48cac2dca9234cd2e4c24295a4c93a4889215b3138c2688a39c728aae4f367))
(b 112
(k 0x1ea5ccd2dd1507b532144d95aa3a32a0a2a439249d2ee0e6e3455210e6c7a39841cead3347a1c6e12dca9334a30b)
(b 102
(k 0x1ea392ac79354850e785952ad21ce30e133cc28c9b66596e2e912b9)
(b 92
(k 0x1313dd2b21439d525ba32c70e788a3285ab45baae858f2b9)
(b 72
(k 0x25e6252a12c70e7af98e6a95265854d1cdf7aad4296be8c8f365ae433502659e63cd5243972232f54b51b4ad214568eb7)
(k 0x232b39e4491452b073cc4f50e656c668e23b0b4ac2b5193ca5624d1ebe4d))))))
(b 169
(b 192
(k 0x34d5ee32d4b72a470b1c2ad2e989525bbd41cc8f8ca164e96e70ae413eb97a96a5585cc2d4a6f87aaa56e4e92367)
(k 0x699e6e7425154842d4e57385b98553274549565a9e4917ac751909d71857ae49d1e4c7614cd738afd15be395194d53112eaf93ab3cadeb0b))
(b 129
(k 0x52aa499c65114249d212f3216918e67697e42946718815793a529e6274691344920433c937e8e4205fabb95eab8f484a6a859455ae7)
(b 179
(k 0x42ccb216df4d523048cad966f9cef338d190736c9c66396a5dccf31d1a244cf42d3111da899e9a856bb61671ddd52f5)
(k 0xe53cd2d444d33f4db4042ddc279b9cc738c1e59e33870a5c67394d33249d07390e8e888f26993acf1f867a8cc9468970674f68ecf5757919ee5264e6f5)))))
(b 234
(b 169
(k 0x114214655b97479054c1666a19be8d0e139d6e5799a3c8b76f93b3f)
(b 159
(k 0x15e5173d0c6396a4496e2dd473a8b74e95a57cc4246e63a8b74e95a42d5f2b)
(k 0x32ce1274274eef30eae731ce313150d1a95ace3a88b234792763ef511f829e61fb45475ce92b3439ced1d5526f88296af52b4e742c9d2be3f09)))
(b 94
(k 0xf58e9e4af37d233340d933dea659e673c755210b7aa33331ea70c8cdf7b8e12e52318e7a99273aa4df2ac45a46af75d5c1c331335522a4f3384e775a3347)
(k 0xeda0b2cf70b98ea16e723a769be73c7c7396e7984eae4897a91f274f3668858c2b9ccc9d50dee05c892e45688a9d7595f57))))
(b 218
(b 169
(b 167
(k 0x96abe61224b9244c953c2a89715553458fa429be5babc05d523c80bb54af2dca3214b93943cb269e152d931ce146c8c4ad6e69a1a579da9d)
(b 155
(k 0xb905bd9d4fc29852b2441e491b19aa46c8c35572a7ace9f9563e9229d05fa16560a2b72a99a3e93a284971448d6aabcc9)
(k 0x2e5a6e722469abccd36c9d2dcd734457832add0d0a2af3b91a48cb7275262bc9f28ccd36ca5428e163832adcdf35c9d5cbb505)))
(b 159
(b 102
(k 0x2f2b244cb1e4d52841aa393c892148aa2e873bbe9e95ab450a2a7a9da95a9eaf0fb9fa5619ee76aa0ab9)
(b 112
(k 0xa15691b0d3ec76b844cd5a709f42b6c6709da9dcad4f1525699ad5)
(k 0x15a5c91a551f4d53247916e5c9ea738a966a9e6f9849995a54a565ca2454972b39aa708ca958b51f4e13551a22b3f4ac91404eda796f23)))
(b 171
k0
(b 129
(k 0xa95694a1533b5796b01234bf36cdf0614cd0246ca54155292833e42e746ced48d054e8469cd252755eef)
(k 0x127054049d4b48935cb738ca12bcb393a8f922a78b3c35232449d4f44893b1f3246a9934f11691a9e4ecad52f5)))))
(b 226
(b 214
(b 167
(k 0x91324e52844b9923c95a488aec8cad4cd5250c2438e56909928a9daeb098d7d924e9228a82a491b1a667991a56f7)
(b 169
(k 0x354396be9fa12e705cb26be4ea12df4541ae8aa12796a84a5ce796492323)
(k 0x42448d5eed48475831c9a5c9e45113a611b42a49a44a46c973bf49121204dbdd7d85185ce448cd6f8213616a9e4712a49191942ef)))
(b 206
(k 0x5ace51ae66942ed1a273a02eb37d2347413aad4859a6f9d6918ed48c5a93a56a5691b9e12ef0e59d9421c35f4549d73a121c2b7274d3335ae0f2b928585275be4ce46f7)
(k 0x1df857eb35414052d4c404d3ee149d63ce554bd4fb48415b859dac650846e155e5c825ca12b4fa64e15eb09)))
(b 206
(k 0x262fb37ccd4b55f19a27456a36cd4545699a8ea3e95c25ceef0ea5caaa23aed6f9c663a2a07772ca4e331d15738b9274df334c738e5af7)
(b 214
(k 0x57a15cef73bc1e884a5d5e7595a4ebd42853a7b9dec2a447b84e95ef73adbe65856a84f72bc61252b7a668db0afd7391d0989ee514b8c256abd1b076c6d7256a75ead5)
(k 0x142579f553274d54acae8d776aa657a5696b340813ead6be2a67d569726a846942b1becf56155f09))))))))⟩,
⟨(b 74
(b 174
(b 136
(b 167
(k 0x63c2c91424bb0d3509124fae4992dc33d0b5485767aa9aa496c65254ad6e9d0a8c156e719b25f9ae2a612ab)
(k 0x34ccb37d625f89d6698eef2dcd1454e3041aad966399a619be1faa1264914843f61a959863447b90a74c75bbacd7))
(b 131
(b 102
(b 196
(k 0xb727cef32cf50d97a9d66d9dea90465c77b0d9ca8585903dd2b9)
(k 0x49aec992a4d1172659a2869e277872549542c5965ba7a929520a97aaf6b732ca4bbd26869a29121a54926659b616e9924e322450d7485ba6492aa45d27dea1fabb2c4a9779a353))
(b 110
(k 0x1eb231f4df0a97aa1a719de74a137b35c931425e9d2758db37ccb099379a26f996eb09992bd50935ce92ad4c28cbd34cac1bca97896a7487ab6c2a18592bd4a9269de91)
(k 0x7aadd42449337b0a95b9135324d2b06bafd424c9224f8449aea32456a131bdbd499245527d)))
(b 141
(b 167
(k 0x2847d264b72a49f24417719bd9522a4bb48a74488be95895aa65aa993e11d95ded193dcf16d92b5eca34c51954e12ab)
(k 0xb92ecc332c25d7224cbf32d564fb7c212935596e4f9a661a1af138c4ad624997221241aad96448cb54d2b2a53aef))
(k 0x75b2cb11d66d9ca6f9eeb73bcc71fa489068593e5b932434e93bc3c56e48a5637a1654b94e31caa88bd6d8f248bd556bf))))
(b 164
(b 102
(b 196
(k 0x61bb5130d9549963b5730902cae4d96595218a59678a94897b0502dc1ecf1cce2a995662867a76b9314ab047a0d6e679566dd4c7d2f4b230c450f6a991e51b14b15ecc216e62bd4594746f175230d)
(k 0x32d135ec06f4cc8cef2a465b16a6cf3dc54a265bb84d9036cc2558b323629325e9f42ddfa2dd8d869da8a97a8c8434de65adcb10ab2f9b676a12a9072c35155ba0a67a12c50b2589ee991764691))
(b 110
(b 196
(k 0x498aa4b9be1861c8c447adc97919a4bd069848cb2a4bf82a32146cb2de1a91)
(b 96
(k 0x197254243f5da2a60a6587f84849b2cb786c8ce1)
(k 0x425eed933c49c35213b4425971338484a2686dec1fd464b8ed2fdbe6197a2466cc24f503191c34bd6583650676c8c4d0b4869da7e9ee709556f53)))
(k 0x634a3349e4bd1be9792328cbf4c8925e9c3534ac142f5629866f93237c913d4e12656a17e972a57a7d)))
(b 180
(b 167
(b 102
(k 0xa9043b6cab6196e4fbb4d335cb92ec21cbb629726b9860bec55bd8546d7b24552e10bb315264ac451855fd05769fa98b15525cb3c5b9ce8e986719da499ae55a12d5)
(b 110
(k 0xe4fa6aa849106b5f9ae5b92249bdc2056e51bac16ef72047f1e6a21b27f2dcee324f71e49153d2b51888a04551e676a90c33e946c5)
(b 104
(k 0x354d33651b28c30d529d9165d876ad4932fd4662831586bf2ecd90abcd6a6bdaa4c27d2dc91)
(k 0x1532ecb525c552dc4256a5197e5b98a2ae62adebb9857b3258f54a453b0a96499e2a9ae7697e6c912958e25b946b9))))
(b 161
(b 102
(k 0x19e933146a98a759eeb73bcc312b7592e4f837addc288a12779b661aa42aadeaba36b9)
(k 0x5ac14335623255251aee913acc50cd25d7e334df25c915a9866ba844ba0a5b93e519055ed6f50a36b91ce4b9ee75893204913dc8725d6e629860b76aa849f24cb520c4b50e77a865cbdc51b15beab))
(b 163
(k 0x172a1226509ee668ab244c984a4c3559a5c8fd2a51564a36559b2e71628a9b6162912ae3663b7c589c20e4b12e4e33f4d567a1a6d9869d)
(b 169
(k 0x16f0d245cabf05dc25ced92742dcaa39cfa49a56448931f5221855bb95094eb8449858b9d1296956c9)
(k 0x92aad7b1f4c91155bc342dd567196263972e117e13b094ccab6786153b8d2dd7b2fdc25c85456eab0de5b9729d2edaa2c48928cb92ad92e7)))))
(b 184
(b 169
(k 0x37db25b97b7b0d950d4d2b1a61dac334c976b81c2bfa99552b48d6eab0df509264594673953448bf5e9f40ab70d4d526893e4c9722a70d2f4ef2e53b95a745c9265496e2dd56c9)
(b 173
(b 126
(k 0xdf4bae4a31464ba24a9126ab)
(k 0x1b234876b7ce73cdec156f64cd4c9322416f3b50b545b8e924c0c54275a76b7a98f2ab27645876ad54635d7a7d172a99da689c25d9b20e373aecfa4ecb92c4ab3adaa9d))
(k 0x156d939c38dd69d25cc91324e962649722f4e72752324d5602aaa6a6b7093559093ca66a3172a982ab2d565ba5699af69712644b242a5aa0a955b2cb11fcb9a99d63ca75db05)))
(b 192
(k 0x5ca247ea126f96e911ea84aad3b1f4992750d4142e4d54e9321fa7bc24eb55875d15091d6f70ab2ed26fd0b75497675bd52363)
(k 0x4ea125098a5cc145ddaa286a69d97609154a76122a6912fd8af52865e922b5a962742a53ad5314b79da8e2f489244474d69d206a6fd))))))
(b 164
(b 102
(b 181
(b 124
(k 0x5ba279524430d057f99636ce53b4c33856f532ae55c9b20caba99222bca9184d33e86d99f5d2b4833967f23)
(b 109
(k 0x75caccf38438506a9d0cf73f48115a95a7a3e9fa67dec3de7ebdaa670a56ab27a959c66999e779ee70a1e91)
(b 104
k0
(b 79
(k 0x1ae71972419d6ad30cab17b75956af19e76956505d6489a66cb2c4c4ad20dd67a8ed2c483708ab5ed5e48d2b3857219f2338cd734cd93d4db30d32b7)
(k 0x464812dc7b30c439726d9c223a7b264810ab1688a5c93243add9683)))))
(b 151
(k 0x8abd51915a5c875a6b2b5496255c24b7123629ef131564895a5b9970f)
(b 161
(k 0x32e46569bf093f4b70153533ba82cb95a62b59df051092a4aba9a569f9ef13)
(b 141
(k 0x20b55495094c499156ef1ee7aa5a67a7e6da26122f74ac811317ab1612a9095bd5fe9183bb14832ae0a8aa26cb)
(k 0x3350eff3bccb1726595266a7687cad13099719066698a38d09454fd3150e0ad6697319415de1ead7659053bd15525134d48143d3f54b3cf7)))))
(b 110
(b 112
(k 0xc31443126523)
(b 127
(k 0x62aa45107f7691e549a62686cc1491bb4f543ce14b96e690d943d1e43875c34ed385361dad13652e790a9269d2991fe34cb186a0a768344de26d4ca948e1291)
(k 0x62b64cf38cd3264e10b1929ee70841ba51530cf73857edf344153231cad670810e6926aa4bf48861a0c9121c734c9d2b7)))
(b 86
(k 0x619be5ea84cb314992ec911022324d205ae1c8fe6282652e4d65ab43d5321c8c287840a64bd31596a915a38c67464d312ca11360db152fb58c2af)
(k 0x9fc8c3f9462ea84e91099f8919bdae48dd29915a6b97e709be7e9d22fcd72a5053d4cb679e52b))))
(b 174
(b 102
(b 136
(k 0x98adcfd30cd333d528cbd415afd6999e7192e61996232ad30caf66bbcd11c6618748f66f21d6e6585f33cf5257095480de8f96a42b72bc85c25a2eb)
(b 131
(k 0x12e99314d12a42eda25c99662a0ae50276995b9be1a1255b9bd526284cc84a943ccb4d489a4b3f4150968bac62a3265862bf5525cbd428d765c8de5890e4fd0554996ef)
(b 141
(k 0x34cb937d0d38cc52a4db32c2f6c58c9ee5d94b63d2358d7b54bd44184babd567e922ef)
(b 181
(k 0x41b7d6e66ab4d736cf7344c334ce31966895269a4671a1621f2b2f695ad69fadd1348ce32d70b4255a42c91a5674adcab2c522eb)
(k 0x12d8ca4aeb3d4cb3bc10e54c3caf2e53d4650532dd61c6a932dea27e87b8ddf2b)))))
(b 110
(b 158
(k 0x20d7edf25cd30511a542548f24892ed71463e8f2cb264b7)
(k 0x464a9659627197e57bbc2c5be25cb12a5963f9c66190d4850f1a4915bbacd70d95491e618a12a4d93552b9686cb0cb7495b6152d70a962a56d922e12f5))
(b 118
(k 0x1571e4d71c4af074991097796e6bcfc19edf4b91e418d935d425b98a38932e9)
(b 112
(k 0x3f4ef4d44b57c3bdb27295b0b164615eac525a38ca931d0b568a36150b1cc8b345aaeb)
(k 0x315d26b9ea5d99ea10df4c9222fdea719864d8d56b996b5102659ca0835fb7dd2679c66b8d92fd2b32cd77aab418aeb6798e264e565a2a6d9b2719ee879ae15344b3cbf3552b0972691230a45eaa9)))))
(b 184
(b 169
(k 0x74a642fcbd5098a619467d0b7749ae47952b90d33c9466193220ceb3856e4baac2dcc3768b72e4919c6bb2f5b21438509672a763ba0aa92f4ab2c5c29d)
(b 173
(b 102
(k 0xbb2b4679413b4ef15a76ba6765eded0f0cf549a615a7d2dd8a6f976284ed689b210b9ae150f2adc2779736710926dce719ca0bb56e15c218a54ab4b72e5db530ad54906709625c942d5)
(b 110
(k 0x167699e47d54cbd28cc9152b725c991c24b8739e5426a932d7)
(k 0x77a1ae92a4e1035dbe792689da84519ce679b26b9e553315d238ae42a53225c812a48942d333155a2049999a4bad4bb2fc4097ed72f5427d)))
(b 163
(k 0x16a8905a9fd42142b5449f4cb1094b91e54942b910b50834aa4415b29765aac3b4d9659c62a5232f4b92ae0a27e58aa4b92ecab85a1e9d)
(k 0xe9264a1109384cb456a695a469d15342d425f8992849d3155a12c7f384cb25c99325527d07f5696e4b83ca5c99658438fac52653aab))))
(b 180
(b 124
(b 102
(b 161
(k 0x9732cb90ee3790e9fadc7d33ca2a768da669fa12ad2ac1f5d6849ea384f7414cb394b615b8536dfaa9)
(k 0x6159ee726c874d456a36e12ac172e536c9b70bdc39d0d5688aa0aa938d9e1530538d572aeb7455c2f5))
(b 110
(k 0x3d6668b3b4cb26c970b928c876f8fe22dea5499679)
(k 0xf33f3d4711ea2fc8939c81508fe6584cdcefd32c32eaaf54ed5a3349b1fc999daad57857bb4e31ace51fc3f5123fb9ccb0425178557922659124b86c9a689089a8ab6668dbd5527d)))
(b 104
(b 102
(k 0x1cea93842056e6a95e5c9466bbd45897257a1a5d9c2ef3440a95dabcb7709a25cbdc355024383bc6b853f53f548fa55972ed)
(k 0x102df354738fe408f54edaeb508b7a9de75abc709ee6a9ae146f757856b5d021caa4244d50e56a5b90e2895eab06ba13333ca364ece5384ebab96e1c277b9ced3ae7eb9))
(b 204
(k 0x66a04b90b97b9ae848faab16e5795a689967a9ee2b4e13550f55c579f4ab548f521cbb1d68dae4cd1ea309fac29de76aa4529d)
(k 0x21289152659ee1aeb532ca2ab2ec1eb094b9526ba0a7e8709acd77bae481))))
(b 124
k0
(b 182
(b 204
(k 0x354c909d39cfa132e72ace164bf42a5d650a12958b73553a1f4793aca155bd42be564b9c64c96e5582ddc69920592f7)
(k 0x2d47d1ea32dd6134d77b932ab2240d399b9e860de913553a8e82d5af093f4ef15e5a96e68bac3854b1695e7493a17e7999bdd56a1))
(k 0x67c74593acf72f4992ac5d9aa12eb97e9da959ee3ecec91)))))))),
(b 196
(b 72
(b 90
(k 0x26e75528b481086c9c5aaf29ebf2747691e4e9f6519a223d7e4d8973b4b123cd12ccaf2fdc2c5084bb4c93ccbfa79023a8e12c4ed30c8316ed11dad7424435da84b345a9f)
(b 153
(k 0x2bd2f192954f2a4b7194bf3142956e5a9862dcc54252e8115f6c884aecb72958a3ea329d)
(b 167
(k 0x70aa4b532cbf1c25f85fa5dae9f03ba748f26db25197ec514a2a4bf27d0221ca91ec8127d3a2052ab7)
(k 0x3154a4fa04b31d47ba127d992212c56c84253a82b64bf9b9dc0e1438fa6191e2d5992a14a4d2dc9f3346914a4d93e659166c9875340830c9f70add1932c3866e6cb153b0d))))
(b 120
(b 88
(k 0x2dcd923c973b4873ec9b16ae30cb41952ad041ab4978c8ea559527d08f549362c8ea55)
(k 0xad28d3cab026c5b195a926559f4a90ba1ccd9154cb0b749a1c723e85a9d07aaa45a3b8a2209c6164410552675))
(b 192
(b 76
(k 0x8327c75254b713753d461b5b26896e5498614ad964966ab06b99b574f9a23a956628c33297e2dc9f3d4669da6bc044f9865594b093469e85)
(b 68
(k 0x109c7d3d6f2ac4b8da75154c919404bab5ae68acc5a7d056816c51769e8504c55ad732c5a229b271876bbccb3ccbb2dce3086a0d6ee126e439268f8bad9629192dcd73dcf53bcf325cbb38d729d)
(k 0x27c5a20a146d10a751547d2acc5)))
(b 204
(b 88
(k 0x4b9552724e4ea0c42a7ca913a208afaa4aab71d4ab)
(b 68
(k 0x10d4dd362d1d44dcaf59a5c7f294a322c8724c6d2e54f09f2b45d2e4bfa78ca8507d20c5d4f8e1175264287da0cdf3cd729d)
(k 0x70a5cad4287a399362d27c49c5a412546d054579722a8ba4f9563a8fa32a6e12e8319d11394a321cc30bf7a906f3425353344185aad0e15f96e56a126899a9f429449d)))
(b 216
(b 88
(k 0x274aba4eb3b14fb0c55493a65a4e26e86a12c549d5a55)
(b 76
(k 0xb44de1a76a0a729be53ca934612ab3ec950fb5c94a4f986599be0d947ab49327cd13ed8a15a873bca32959a85)
(k 0x9f2ac5a3697210f4f2e40d8ca5d1d50a2333753ccb1741e686ab45a2ea3a7da7c16e87434cb24c36c509720cd7769c66f96e232fb53d3770ae53a59)))
(k 0x4450b4f04ad14f5a7aceb7abe5c82b61297856b149f8896f4f59d0a329565151c7d2742751138cf5068c250662a14b72ae9e878fa5908499aa0a5e853ce9e59a1e69))))))
(b 126
(b 100
(b 192
(b 214
(k 0x9a2ea4c770ab84a32e30d980a228ca12f509730d6e5f94666a1285)
(k 0x2a6b3c9d1f1e65d1350910a26afe0c341a12a52d4ba2a852b64df334bb424ea10d5b8ba312563f85061b8d065a97e21a37b849747d6e4259a1c6553d477135522d))
(k 0x109969bf53030e035342854e33852e9563e8ab2f51c11ecd30cf325ae1a9c9d0f47c86a5e84a1e8f8f5434e537ced3dd8626b27444df47dc33b17393a3e9d87a8489a2ad451dc85212e33d69e79))
(b 109
(b 98
(k 0x1e62630d3d474ec1d60271a1a82c9c202cd3d42e1decd3d4bf3f4d31f)
(k 0x49c2470d70a0a889da849d6729c6899d52f09f8f8ea7d43c43c21ee1499ead93ace52fcea61a5e38c753d4513ca46126b748c24e46a1a2693b652f30cd2ab))
(b 97
(k 0x19423283618ea849de87b8cab10141956849ea7e96ed9052a5e4944d0f48c41428fa8f92a25ec32ad272fd0f47cd25e9761b2a52ec51147599625d924bd3a861abea2a0d191627519d2f43cf2e1)
(b 115
(k 0x16ee12b4eb394ed30c23cf24ab8d09)
(k 0x76a1a853d49505bd15094292a569dadf1f41dab742b0cbb252868ea4790d799ee6fb3423cad9292a8fa1a25ef543486c9cbb44de620c3b4834fa5a020daceb0f4651352a151f11f7e96e93a55c2bf)))))
(b 86
(b 190
(b 161
(k 0x1234fc24fb1a435df64ba5e96a829ba46ad4642ceb57eb8c2b5c68ca3b0d)
(b 171
(k 0xd92fcad0fd569ea8ca86d7096ad5fa16ad7464d150d065fa12b198ae3)
(k 0x1c65fc840ad59c2501628f52b5fad903d63a9f4d5ae166c52b5b25f825cf59bc74ad445fa16a8ea5a9aa46fd4651143dc6e106cc7566659165f9466698656861a133b48d2d55d632fdc70d)))
(b 202
(b 161
(k 0x131264a932ea7090729c3433ae1a7ea3282849ab4972a48b30ca32d4cb84c8c2aca38485a569524e902708f313)
(k 0x1faad1de7b9ea879fad9135879ea26b7b7eac6e10384af23a895396870c54eb4b4d732d070d0ef669c625d1d4bc91b8dc22bcad2a42a5665793a5db14a315a919a26194689aadb309))
(b 198
(k 0xfb3b45b52cc515b093857705693f5321f22bb98a849748789aa4acfdad634f61276a8680a2767)
(b 182
(k 0xe32469aa1a7dbd49ab5c71a1a1c675c34fb3851e549ae5dcb44b9b2569352b52d7d97e94838e76c6e455b48c3ed0a719d68ed9e1a831b2156d9a5ab6bb9f61c69ab64fb3ad1d56ecf09)
(k 0x3b51502ed0ea6b39c29ac04eb2fd19042d0f22bf90e4e88a6283aec29a8b3628b6cf0d)))))
(b 76
(b 216
(b 192
(b 179
(k 0x334b3842a8cada792aed049d3d56d92cd0d38419a8530c8b2b4b376859946ab6c9c337)
(b 181
(k 0xe5314eb32cef30c8726430dca759b27785ba14b370c9c5b87a294ad2fcc528cb7429720b32492d2b57055265465b85bb8566458c216ee130d0b37)
(k 0x495be6c9de08356a149970bf42b5e66b952659de90c14106852556e61966908a9254b31bdb216e932b4315c266a148b2cddb01)))
(b 184
(b 88
k0
(b 48
(k 0x186ed3acdf146d938480a1ab73ecb3109769e67d98610649adccb70859b84cb30cfb6caac336126897e86821d1ead30ca56c892adcad2fca5709f685)
(k 0x14f5b9666c94a6190920c9f2e4932cd5a2b4ef4359a85)))
(b 194
(k 0xe14652d092cd55b050f34995a106936ca5a5cc043866e4ab0a8289b35d37386a23ace130d4a4d4e13ac4d95a61ace5b0d)
(k 0x10ab9204994c51d0ad9b9724c90254c146c95a5c9a25499a2969f7696701049b2dda669c210ead32ca9265b309))))
(b 192
(b 226
(k 0x1ea7eafd091267e9c61d4f73f4c57a89b9c6ab264fd4be12d90853f55a718ad38cab849eeed0eb669b2659de719ae10abf2ccb772862ab4ab8489927c932dd870d)
(k 0x1aebf26c759ca7789361c350923a3396ea79fa848ad3f4b74a98a29f915454742443509479873755b6423a83424f25b8a51754f2e4ad43d094291d1ea7eadc6f1e4e32152ae1))
(b 84
(b 236
(k 0x444e140521051b8cc3b5c3505076c04fba1cbc5c8506eefd4a69e8e85042aa7d7e6e7d879bee5e86c4c2b5c2434fb38d063aa831f)
(k 0x9b9fb1f2ad4753c869113f51d0eb87c3541b9a0282a3e434d750505484436528e90ae1a1c9c4750d93855c3d0947cfdb586fb64b5c3cd73b686085569db35475473aca3bed0d4be2767))
(b 184
k0
(b 228
(k 0x21ad9b386c9266eab0d9499a25f9c285042c45ee82af6b3870986ab205514b4a89de72a5a852561b27056b147da54a930ccd4a5112e4b324af63a8631f07daaced84af72f)
(k 0x156d926ca91858126547204385292b4b94371a59cc69c6b394786dccc218c9c3856e7d902b38c31f4dd2f))))))
(b 216
(b 184
(b 56
(k 0x23c0f4ba3a96e7689a329721290d2a9f6990b32e8ed295091dac30769bd6ee14ca14ad1b481)
(b 66
(k 0x86cdd3a3a964a92fc950cb4bc8576a1a618b7709767da643850a4d97e5e8e1549961df272a5412dc5d2f55a81)
(k 0x20c771d41c2773996e4b82ec9d5f4dd671be689865f8c50a991b4bd086a766e938da5e89d4dccb1b56749cbd56a04fb)))
(b 194
(k 0x96a163a4ab84ad14177a428c9970502e5e683254934b45cab5c26cc043862a6b95a9c8a93cce13954a4a8ef2b4cb30d1936461b5c2548591a32e1a88ef394eb32c5496e528996193675b865b0d)
(b 198
(k 0x6f3144117432859d6f014250a2e82dd0e5f9944056ee13d4aa991846d04b95331249672b4a915b37464aa81)
(b 56
(k 0x21ad151c0b56e4997e212d12fcea850ed8097e7aa2a6c8495beed385fa117370f485868214b2ed84a646d)
(b 46
(b 100
(k 0xf4f52140b2e34e90a0dee15bc343b602849b21ed3c429fa4ea12275b337)
(k 0x384ab25c6d17f27cb265ae68c8ef0616cc2515a7865964d99ba74569be619ae68876a7cfd35cb14550970877c357e4344b93e62b8452afcc285))
(k 0x9d59c75414bf076ae4a970a0a274b93145d86d5d5f02fcea4942a1a548ba328c231445174874ecdc0b2c386a8e3b4bf9babeb386299))))))
(b 66
(b 226
(b 181
(k 0x1c2b5aac8126430dc27595a439ca779e64ac9d130d7364de689ca5b98a12ad9214b7265c208537a658723)
(b 151
(k 0x4546291f0950c9905cbf63a569c72700de995bae4af808ea9b9c610a9784c8c102a95690a91c4c4ba5a41a12156832650a4255b0f)
(k 0x1092fc5ca128a99671bb4f543c132df515ee77a0218b0943d5a0f791c25c61097b98b234bdead9035d726f2065e719ee689eafb)))
(k 0x1212b4ed1192fd724098a6890e548a93d66f2f51c1c6754ddb25c8ad30cd93be1b27))
(b 161
(k 0x23e5c9b499091ace1a4ba1289972750ad4de3e4ba5e8105bc065e9b838572b74250d24c4b9d64685)
(b 151
(k 0x24c4990e579c64d9d4ad2e42e55a529367904d4ecc35ccad24884a5cf28113b5ba6426d6e2dcad26e5a1237ba1ab73ad3552a1285)
(k 0x3d4fd26d0938ceb1d425aeb2b4f34059a659ae72a1261c3430c8187a76848d74263efb)))))))))⟩⟩,
⟨⟨(b 194
(b 126
(b 100
(k 0x568af25414f7404db0ef404e33dd0d9d8550a43da9a047b9fa56a0a86a3c528e24792a1e8eea90436a2ef529b653d5a51bcc43646498ea4ee36a7a6e2ec2d3041755a5a9eea5204a91fc931d6a709)
(b 98
(k 0x54c19616ce836a4cada98e406c3502cf2690655a96e5687ec6d52379aa15a7954c3bcf280aa4d21b6b738c84c6ca9434ad236719523d40c7c31ca55e96e4983ae365b31cf724c691dd5275)
(k 0x109084cdccb1b38c9b4cc930778da93569be4b96254b0456946528436123b95c83304690f32eab53e1ce778baad23e778ba2ab1d6a07ea5d6a650d4b70da3296a3c974a51d52689)))
(b 98
(b 136
(k 0x15e610f47938c9f28c38cf277926b5099204292a8449145d05d778ce8fa047a388d2152fd4248147cf2ad)
(b 186
(k 0xa98f4852bcbd0938ca025a9ef4307ea4d0e6897ea196a50e027b849ab4bf868495c6ad36ceb33d53910ad4c61228d252a5fa85850cf2ad809ef4f1525f95e75)
(k 0x9947caf1535689267974678a92b49921caf26d093cea66ca7e1de5fad4858868724483429a9ab4d92e9547505b95b532e9028f8ea518c2548ca5a854d0c56a66a19b254d3c426668da1b1f1d4f269)))
(b 131
k0
(b 90
(b 136
(k 0x3d44936ad05984886c24f7365865ba94650e97795a699be3ba42808435def9414d90c363bdce75284fa0c5f1dc9724c77926439a27ba9612af)
(b 186
(k 0x14a8697e43842632ad3dcb72fcd34c9142955e5897e75080d0cbf5780b4e218882af24c875693638c466127cab4bf3dd334f)
(b 216
(b 141
(k 0x14669019d4b095697e399464f9b63e5093dd01618ca99186809be439de3a877a948727cdb28c3bd4af73445aaf)
(k 0x204205ce3cce78c90e92a9e53c17498af132ef1d234a4e1aad3dcd124a619be1e68aa94fd36ddebf))
(k 0x4255a99344bf10d6096e518795ed5a69))))
(b 82
(k 0xa4b13bca92ec1ee1ea950161962d91e430c3d528f28b8aabf10d3bc97588ee5b9265f976d51ee0c34cb5452a6c9f21e1a0f48b1cc872a45563abcbd)
(k 0xbaa52042d1b45523c9f37c206a634a1a6fafd1711736a1a448ee349528db6402d33907530f4da2a8ba05d4f9522d448d23c8a9c847945d02ad))))))
(b 204
(b 102
(b 111
(b 84
(k 0x134451644f8b22d045689264ca02679f44f9022c9193ad012a48a2a49ea329f204590964fb445b170259df09739b2759d2969e619e930e2ef255fad5)
(b 44
(k 0x484133217ca17530466fe2d2ca3f3f099809023d83ac8a8154840bac4090e5947d3768c5c4850973838c2dde6c8739de812bcd12a4877e9e6d5)
(b 80
(k 0x23e2d43c4263ed51553f11924dfa3d8de549d60769f2a4d52049380c5c6a9523e90268a1a39d262bad54d53f435df0b)
(k 0x1aa6d42c5d10975a3e2ea1e4fa641fa4d4051f0084182445084351742a412779561681))))
(b 181
(b 112
(k 0xde9b0d56f9d677214d9075bb586909fa84a1e699b25893617)
(k 0x14aeb09f03a8a532d526d4a08177b3c2062a84bac9354b0c27a99205de6982bc049f07794d0f0ba059e7b9d668ac41bf15295aa4393649840aa59eb7))
(k 0x84bad0b36d21365193bcf933c3bdb29b90e5b93667825a6e5b94a176aa14768ea2a8fa678cf9f9318bc6c11efd2bdaa6c9de549866097693)))
(b 98
(b 186
(k 0xad80a127c9ee5123615a7912485a7ab657875aa51b294bf0877ea12405093c9f2ad2bf22450569e4492648126c7c1bf1b5b95209f42944815698e5a95f071312dc9346d925797e75)
(b 136
(k 0x77afcc71d62131f6251971a42b7aa683ad48506b914517e9e696a0e23e512647184ab4af)
(b 126
(k 0x1fa7553d0916a3a952848549e553a7aff0b0a93bcea84c6c1031b24dfa3a93228a02126ad236b533ca51d6131f0ad28932213858685ab7e3707)
(k 0xb52e9270b214c72b57b53c7541d1b041d5a5f99e2e95f9b1d4a27d))))
(b 100
(b 126
(k 0x15aed3dceb37cef36c6dc1c1d62e549de56a0f0f46c1cd2671a360fb1743d1b1d4c1408ad43d1e07d5abacef54bf40fae35aa364fa1a518a51d471154fd5484d294591f55b09)
(b 90
(k 0xad809fa75a0f674241963686a3280a135311b41d5a6195e7d186848cad543c2963210e84ab48115e027b94307bd5dda84c6586328ad698814353d3451908786a0268c240cb7b76bddd717)
(b 86
(k 0xeb2bca9084c5dfa86a1e83ab4831d49f17e2aa365684255a86aaeb7a37a31894436994212e35a95260a1a484eb27d090b55a79)
(k 0x86a6d171942d08720c8f8697e6c9545297e129da2a82a83daa2089a6c8bf0c4d926c2fdc69f9541c70f18b54522944d38cbb24cf2329d4ad))))
(b 112
(b 90
(b 186
(k 0x9f61b643e85a1866f38ab481124bf1d4abb543ad8607d6190eed424774f9264b9a609f2bab5434ddb6510ad419fa758ea29)
(k 0x2129090e5f8aa408e66cd9c0b5098585353083499da2b9fa399e67d119454ef484eb6184f9f4a514612d5))
(b 86
(k 0x22f6f155370e645986419173cd0143cfd4b4a9498c408340c34a951815e0277ab4df34d361b6c31b52630d3e17)
(k 0x2a85c21e2e6d08b16c9f144558688794a45b54552fc22f01529fa769767ca6dc622c7321ca91558e75)))
(k 0x90ab526232ad3dd3f1709fa997408ca86ad8b94449185534f94a2d21a4d9266483242f0d4f97e1fa9327d012128095214c2d5a81)))))
(b 214
(b 90
(b 186
(b 170
(k 0x2655a85c6531135a29fa988ad38caf80a4a79d0cf7)
(k 0x16ead3ac8727d5342c80c552d2fccf4450713285850d5a9f4c487266027bbb4a190e0ad75d2d326a95e1da993540f532ad2fcafb7bf415b01a595f09))
(k 0x991a4cf41d7b3e50b0ad8c9ee77a02304411961667d4c9b825612ad3b5152dcf33bcf730cbf918af2b60e0814a881849f2ad2948c87a569d67ea42af2de16d5))
(b 98
(b 111
(k 0x85b2422e81a99aa0d8d52bd011c64699a0e1ae512bc3f4fe769aa9fa06167c8f49d1a44cd2334a028b9e6848969a60e1aafd4243d144ed45d3f859f279)
(b 125
(k 0x23e6564ad4bd294ef0259b61275b54733649b2bca9)
(k 0x1be67bf5013bd090ca52a1254b24d517b8f9f284a1753054d9f095aa022a6b5525213b4bf2bc694fe460cf84ad4a52fcaf8b821e12b52bcbf859f2e3)))
(b 102
(k 0x15b0b3b4c1364f954c718ca769b29b8a1be4ed3ad0956c5c848ee42cef1de8fbf52d3cd17569ee153093f4cad5)
(b 122
(k 0x364ef54c36ccac90c95b9025797ee3117054c8d0b3bc5a891b4bf1e84d224f2ad)
(k 0x4f8f42885124c735696e5894a4d55c27c7a4987ec8d1f45d0b568d48c9de5b9fa51841a7ca32dd266509a9fa0e2af194fcfd91a6e8fa64bd)))))
(b 84
(b 188
(b 126
(k 0x3aa7cc12b4b51f40cf54bbced8fa325f93e839be7594a0a577aa4ea9511979a1e75875ad64a8b8496bebbe8e1299)
(k 0x21499a8695194549d44f5de9b9a25a8ef4de662a60e34685abf1f41c994de1215b3327543304990b7367d2ee2171f1627584a8679cfccdaee3a884dde0e9ba8717))
(b 180
(b 102
(k 0x58c5cbb1767d0b5371529ba1ad5024c8a9bb3c63434fa2590e8c9894fc5a2e9a24cc450b62e4090938ca1a66ef55ceb4ddaaad)
(k 0x112931f50d4dc5527cbf45cd51d4850a1a0e45b78a25aafe408569f4d58f8ea95))
(b 208
(k 0x12b334968afd4fc2026fd15fb17465214bd233dc4453a8bbe4354eb569267b9c6638ea6090b0f)
(b 192
(k 0x2036747c45dd6878b3ad5194fe12e341c879fa8ba7f450275ab5b7ea0e1926ad6e1234a7f0d09fac61a719928398e8c9d456a7e1684f8b4bd649824a90a3a909255071d537215ab63)
(k 0x38d9275212989de7bd9d174dc678ed2b4b5c64d938c7501a81ead4e9c64ab3e129a8a2a4cc7224c12743e92a6498298ab5fb1f09f269263a87ea12bd9aaad4a97b07)))))
(b 74
(b 224
(k 0x17a750e53a5a9f4854dd7b1544350291a1644a662266e12654bf4609122256b098fb244a8fd31d0d1de3ea1926429f29bb5507)
(b 244
(k 0x11b4a97abf5ec3b57ab5a0e3f5098da5e7d12f4c9192fcd94c50133e3f5316a8c93e77a4288a0a54a025e9da86a862d4811d5050eb0943636c935464a866aa66ab9091f475204859ba370b)
(k 0x13707ed14e33b4d599a1613f093bce342ced455013a531a9c7cf941c3aa8692afe07eccd275342e3e0f73ba766e8397b170a9bf4fa9aa0e2fd254262e7593747d313bd931b)))
(b 102
k0
(b 64
(b 224
(k 0x16a57c2c1d57a83820b1b4371abd8f93e5695eb3a7e1af1f41c85042c768683a7e3a5090f63e90abe1697a6e7d1098f9124088fa4c54a12953a61686b24d5)
(b 188
(k 0x838d29f9b256a5441e16498c23a98233d1741d7a7d)
(b 180
(k 0x6ab8c28aed639c6498ef5f9b64255a7d174998d5125335be7e47e2e95)
(k 0xbd38cad4dcb38ea9ba0e5e9ef174fcd50bd47cfa4ad0c3a9026095e838ad3cd0541c33d7a4f95b093dceb3e9091f46941ced4fcd545cad5bd2b33))))
(b 136
(k 0x10a6492e568da5494723204212e3a98a9919f295)
(k 0x2b4af15e2aa14cf1532ea54811d42bd1b228eaafa669fa5e1dab52b415a39a9862af8f8af5ee0e7d08fc2512868fa0ea5e925525f856c7c1dd5283a1a51c6d02c9))))))))),
(b 176
(b 159
(b 119
(k 0x70bccfd3dcb939c1528d649aa399c2186f71cd5e4b922c70e7918265eea554a129690e5c9a2e3)
(b 196
(k 0x5892aa52e56b020b5f45d87362bd0d414e32e6d66fc2c8287a46962329a2429c691)
(b 207
(k 0xf6e361a0a79a94e72bc415a6122c730ce336deea934414ae1378e659ce721cc77b9be79a0ab713e5499631dce414f339dc218ea52dd2d30c9b21cdf7b9a2b1)
(k 0x34410ae10c5564f9e6b709737d2d70992b10495b92e618f26498ea90a6b8caf619565ca0a7399668879c04e7344f75887ba94e74b4c933cd132d5267))))
(b 169
(b 165
(k 0x30d76589c25792e5b9a272c8cdb0e1589b684c1472a12d70b97084cb8d7663b9c26d862957e589224b96e5d8b5a44c350c952fcab2dd26df)
(b 153
(b 107
(k 0x20ad3424e5465012ed2930c4e61f35061a3501b5a7ea48e54250143ce1033a7b6161a36e620290b0ce51866cc26b6395014e430e7296b841e5a66cc26cf23)
(k 0x16305424d9344c72fc9b2ace530c549caa08b3c8dc2b7))
(k 0xd382986459e4b70c33f52684977234d42356257a1a5b976df0a9a2cb748dc2638792ecafa6a8ea46b92bda614a58a4c9f2bdbee7)))
(b 165
(k 0x16b49b64914acd10cb899be959a2972dce10a54ba02619ca8498e6d824ea6a0b64c76596e272e173aa425d5e5b9261cc9724cb72c5960918dc94af44d316f864a4c37d266393691364af2e5cebb)
(k 0x70adcbb46cc737c8d))))
(b 158
(b 169
(b 192
(b 126
(k 0x13e69b9cb743cc32ace52248690a9d97230a1ea5)
(b 136
(k 0x2ecc32dceb394d3424ab1a65bcb4690f28699a5bab64b90d4b513a9a521a77d415414852915e469235343e86a5)
(k 0x30c9715e4bcfc8534cb71546c8e5384d957936448aa3485cb64c32145546d4c7396e8685f8f54a91)))
(b 182
(k 0x6ad7d6b2441873542a7688d1464ad695a773719a9ac346191ab38aa5ba56428c6d0d735ad2b4452257992c7)
(k 0x15f635672dd3f3543105cd7d3750d6359db22c4a56a8295ce54d7d7b59cc7649e410ad33966a6b83965a80cd56e4b98675875b54d33649ab860b53)))
(b 175
(b 216
(k 0xe737cc316ed54844b99a549ce5bb3cd13cc35ce7699510a554977354ed255ad6e2849726ca524cb930cd76fb841beb739e26c9)
(k 0xd373d9e165cb84c913b958aa9f8d248837d0666a4d9345354a5a6a90a7e489aa344e758d092ecd770ca42de1e89b2ab1a3a14266d9d6b3bd2b0b748a576385ab70d))
(b 173
(b 125
(k 0x26abb73b5437cde49a32d93aca92fc2a5a66f9760dfa9a84eb5b95ee1)
(b 179
(k 0x152cf2ecaf334d54343855e16870a4d222a9ce1be9339d926aa1ab1)
(b 197
(k 0x5baa4af214b9284ca870a86169dd9c1c2b734d52759be57867334df3654353)
(k 0x70a84c94a493434d548c3152650a4424d52589724295e710a16aa1a649be3bcbb6c84bac4af2e4a910b48f26b72edc283))))
(b 165
(k 0x9789b641525097294b64c789a3248c25111865b992324c3424cb394df3ae4668a3262c352b)
(b 177
(k 0x2fd2e690a1699966697e63b550d33c529372850d5898e910b14b8137356998e66a4d525fb242959a6398a5c9a648992143133accd31562364973255353)
(k 0x1b3233ad1125cd30939194257b344351324e461c36b8788694262afc50b64285c2c76f87f434cb31cbb2a4d30a94895652b25cf0b))))))
(b 180
(b 163
(b 126
(k 0x37cab12339d266685da4d3f214c331d1b6fac482861a4cb931dee759767399aa52be87a464aa369b9565c869a4c951dcb91bdcea9)
(b 96
(k 0x17e73a1e82a843857ea532c1ced584a4a659be8697e0afc6ca6df294cb70ac44161a958cb70839e36b136db2a9)
(b 136
(k 0x15ea12ecc7214bf16b91a1e5d97e5788eafcd96f996970b143d426390a4255e4ab343dd0f529429b842c8cc757996c3)
(b 141
(k 0x851945f862a14cd4255e54d522d0a9286a654c854ad5e559045594237d6b4b99a1627f36d5255)
(k 0x66a94e7414df1fa0b12ac150d699b6529767198e24ce331d86e109babdc29594a729c663926658a9a84e34ad8621a4db7d05154e727c932559abf)))))
(b 169
(b 151
(b 147
(k 0x5badea10a696cdc84ae52943495)
(k 0x71c3c5857271a52e735c0a98ab65413ace37392e2960a19d6e61dac59d37729678795f3502962ad373c44469ceb595eb1a0a5babeb7a1e0b7a9d856b30c9761d4d10d72ad671a96cf23))
(b 126
(k 0x2cf233ac4f9d686b7d0931d0f24c4d93e699ca52a12639761225c9cad324d52e7)
(k 0x186eb02ad0437e1ac3244d74cd252732b72a22bf0e754854aee126b9b661b6418709529d6578a52ed013adce82933495092c4c36f9ae0e750e149748cd72e4ab30c35d2e61abdcad5)))
(b 141
k0
(b 159
(k 0x2de4a8497255902d5434a906fb2562549764ba0a68925154bb22d2325d6ee10af2dcc36aa1a9586996efd434d12ec73b8d2b415c301)
(k 0x58b7c57942bb204ab434a926cbf0bb6fb24192ab549625d872aa471aecab5b97ee1)))))
(b 182
(b 163
(b 126
(b 109
(k 0x1bc4450d7ba0a19c9157c9b1bcc32f4992adc694a94812d69197a3086998e174886985d32249095590293)
(k 0x4246f98e2136b124812ed26b112eab26417ee17b8516466fa22f76199a0c349b8ccd4de12a5))
(b 136
(k 0xb1091c24f731d62d30385b30531d235895e5da5c276815093249a4a5d95ecd11a09791bdd095297e4093e4497648d5e2133b47542c3)
(b 96
(k 0xd952a4a8f434810d950a1b0918a50d2338d413ad474a5628e976e11456cace67a929497e6392338d1d86828a31bac1656a9)
(k 0x1c65ec3462a12295862f52354ad6d94cc28b23619525d94263b8450d338e870a3b0d36410526e33349791a536715e30866abce39d871a357b2b))))
(b 169
(b 153
(b 107
(k 0x30c247214d5869989abad0142552c910961a0282a6a40a6688b54bf0a2c4d5f5ad4b9aa5648916828bf888c2b556b2d6a1b249152d5f2869ea829cd9e46e1)
(k 0x26d92bb13941a5aa898ee10a96c9a64b9570946448e5a49a4263a12c3))
(k 0x3254ad3404bb4ad210c934cb7a2a769b98e918c988a3ae1424488c359cb5cac9148cdf7083853552b1cdf434b726592eb))
(k 0x2a4d32dcbb2fc38e4616ebb9aa1282a22e11a28698e284af2a4ab2c4bb708c324468a1a54a56cf21a54b244eca1a2a520b79dcad2386848a25c6e180bacd9)))
(b 165
(b 126
(b 192
(k 0x4cb0d4352d195bd5f052d9cb74cade4b91214ac3468b4b90bb4f91a6195265)
(k 0x2a6938496f1936c3852e5f9521ded92a48d3354b051d654a027096e5f8a9c255f124b95db9c1249b5c976468971e4bf2356210684d9d5146c5ea34774353edf))
(b 141
(b 216
(k 0x1fc264a11fc6236996468a15e93c142bd3485a73124208da448b291892970975c98a50873afcdf27ccb1691a85)
(k 0x2943d34af48499a0d28d2857a7330c37ece95a146f8b3b7cd73c834a964682a5697))
(b 151
(k 0x2c44f38d2d464cb0a158a325d99691a5271a5c349be528aabd39c2a8d25ea4665aea20a42d4e36639c67e84cacefd4364ab7)
(k 0x37ea69198ab71cc59dc68ca0a5b9ce6b84961d0d414bd46cfd445251e5ca2f497314bb6f996bf))))
(b 169
(b 192
(k 0x364b726cbf4a4c90e55757ea906cb554a549ce6fa1b090ee10ae526c4cb648d016a1532d51c6c9529bec312e42992294972fc79324a92ed322c44ba948531d1a4a97ae1)
(b 216
(k 0x5bb54bd0d790858b7cb7709ab290a584854af5c24dc141caa8b856e929925ea0a6d952848b12fcb726dbf35)
(k 0x366ce9a93638e7e17311415352a5926a9246f9ce4da1a82859e52e7415b237cb930aafa94c335daa26a75b7c2c5c25d94a9ab9c57ddf05649e4142b72a84d5ca6dafc49b8497234d2266a541592bd)))
(b 163
(b 177
(k 0x2fcbd7090a67a6a669a449cad0d34c25cbf3cb5469824ac4bf1552e1b239902b1294cd1250a2a57b53052b652e669360b49326d53204c74ad52c9)
(k 0x10968c3348534dfa719b29492f5330c6c9be2e6fd9a9c686a8e94a327913584af44da0271996739520e367a94d932ac919a6c99673d4e1323))
(k 0x3864767246d52fc4956e6799a5f91b530e154870cd576c905baa4c339d9e0a166b0daa30d0964858c14e72ddc20a964b9d232ec58b7c15270d4e82b72f5faeb))))))))⟩,
⟨(b 182
(b 94
(b 112
(k 0x40c7886997ca531dd6e13fc83314cd07ab14cd3dd192ad0b959fed9)
(b 113
(k 0x3a522959c2ef39cfb0d74f9069698e688809df856798a33c9337cd7274c770bc430d26529ae4e852c8c911549d70bdc3a6564ea0648896caca540cc746c4170992eb)
(k 0x3bc779c6106e34ad1986bc4cd21aeb01f9a53e50d924c9c275a1620bdc1658a529d27da067f9aeab244a1)))
(b 226
(b 164
(k 0x2a8f22d15a2297e409c2294384714ad355ba7d251ec7b9f69a84bc8dc2bf2045a91048d4a4896e2da190299091b872286a56123708b686af05bb0cd27088a3e89590d70adcbf0e191abc5ac5)
(b 174
(k 0x75ad6c35053503153a6195f0d405d62830d77862b0c9d7bc8cd7)
(k 0x82af346867a83c8a2a5afdee4c902a104ed168621ab74ace731c48dc2519864d4db31d414bd7e4ecc5ea1864ed0d23091a1b85eec5)))
(b 70
(b 124
(k 0x116e101b579867a9f4b12842ddd6779ee5f9fe78a449d0f75b9867a845b849f57848e5aef39cf53c55a2dcad3d53b2b)
(k 0xeb4e8ef275ee4c9d27acec79122819ea749deff1265f9324e8832649d569860eb20e56819339157bc42fd1b48a16a18aaa1))
(b 58
(b 124
(k 0xc311e4e828b0577e44f539d5a7d0adc89d65890291091c35057582b61a7131dea988e12fcd924a96ab4c7779e32b)
(k 0x12b5799b3b5dd1d01c32b41abcc99dbdd033d4186ef274fa7a9d281bfc4999a518de0debf5285fa0ccd40d5e4c93af1))
(b 238
(b 46
(k 0x4b65650bad053d42872b9dbdd03090ab676c68e948d1b48a163ae06ff13561b1a7592204ed74fad9779ce366563dc2ddea48def2b635c2c5)
(k 0x9152c7087babd3a6b9d33b46cfb1a475c0c6290285a46669d32b))
k0)))))
(b 174
(b 192
(b 226
(b 169
(k 0xc32fcab314891d67a9ca6198ab70b76aa74d7)
(k 0x315bef33acd1394cf38cf10e38199e969b675c941aef1679e701090a4cc571862ac4e579a4aef04eabd2575891799de6b8506a2f1485032ac9d498eb688c33ccdb274ef3c58b0d))
(b 214
(k 0x1353bcf308cab4e990a6a75a0292a44f708da5aebae9e66f9c6778c74c53513552bdcef7a8f3464eb1e6ef344e94b46196e63bde42d51354c5ea4d5e6659d68a863d14834d58536def03)
(b 238
(b 181
(k 0x3dc15ed5619b668bace5614d7115759ca90a32f3122799ee728b7274af75a32e9)
(k 0xf31d662a6a67c04d13a5032826b85fc8503315e674cc421cb98182e65aeb42d3505d235866b9d2a56a98af70ad4d5e67a861bde06679d319))
(b 250
(b 181
(k 0x75a74655acdf36ce56152535d0309d729b675bc42ddca52a2a6fa324e98a18b4590bcc245ca90a32a08916f85bb54912e5d6e9)
(k 0x1725f9de749e67bd4d8d0f377a021ae79d4e32aac84b09e67a8f53a44d636f38c863c84f50c33a6427aa94837bb542dde2759e630cf32e5257b99703))
(k 0x7597e1d6f1454df3943a6a32d36e1a809eb530a517255c54d1759e677846aad534d4c7245ead501ebace5869ea0f375974f533ce598875a34f535ce58c88d2e4910f4db7b95703)))))
(b 92
k0
(b 188
(b 102
(k 0xc5262b98aa4d8186fed9779ca679ea3ed4ceb1ea65a7a98c0c407225c86fc55d66594a6795671850e44b9234ab7a82855ad9335ded5)
(k 0x2fe9e5098a1c6919291a3d5ae5c898ac4b93150146405a52dfe62c8a9e819965cafc5cb55e661))
(b 204
(b 112
(b 136
(k 0x18eeb32d1514f75a2b2d35c8c96e63a6a9693e929d655bd483)
(k 0x436fe8cb94d90d98ca4af5086b955a5f9b27886bcc50b455257ad9c1ead98a823d8b2d31cd79088598b2d868c754d35434833ee327d))
(b 102
(k 0x62cb50b4341a9424193662c648a8d135cd980a163ecf5929de7b872b5e1a1e72d3ecdb4346d99e68d4e32550388b44559d5a7d0eb3cd158c9ae7499e6588cb64d73cd254b4cf7a906d5)
(k 0x3d43ce329096292a1a3e9aa6284c6a6bf42d0133d154950d3556e61)))
(k 0xf52067a9de9d3940e2f58ca0672abce9)))))
(b 164
(b 192
(b 181
(b 112
(k 0x2ce83234872fc551f40b770ba656468ab4311a3e91ec5)
(b 102
(k 0x172c51845926503234385723098a0cf46ae45d314b256cac7d)
(k 0x3155a4fa4cc3184b10cf588169bc2556b5c27c5a59c1869bb38b58a419d2329321c29f24c9923d72b703783c5d168835c88a082c3184eb0f4592451aa5)))
(b 176
(k 0xaf59cf724c451749d2345b8af2de4a6b9263b5ee5293a09b2df1f4f8ca64385322ea327b891a7a573112534b22809ee208b295a9e0355babc65165c231e959653ab9)
(b 175
(k 0x1c29330cf5274c51674998a76adc70abc132b7799a267a0a15f2b265ae3154f2653159ddaad0ed02bbb6a296a3a929ee20b84d35b84ebb59e2dc1c4dead16ecf26daeb9)
(k 0x76a7d41314d314a6295ee118a6485cd4cf73bc4d59e56c97222329293b533bcd1634f7a18ad35cf32fe5705))))
(b 196
(k 0x6510412686ac4a327cbf4655fa99194354a614ec33d722e446435155724fd4c5d2c8624090d24cb7314c29d01077b4d61b2d27ca1a1a75bd55f0ada19da6899a5f89abecad4373663c667682a06af)
(k 0x615065295a229325b893532be5c9e4af1015c91a989a262858c946f96e4fc045fc64a53081f655bdd9c928c303315054655f2f)))
(b 176
(b 159
(b 112
(k 0xe11438e8c237cad39e161da3d38e4666d3c0830b082871cc296190212371b0dc28d)
(b 102
(k 0x4f92429e5d248b26521c812464f9621f6b120c9b65832d634348ce336d72791862c8c214902668e1165628d)
(k 0x1bec2a32829ea73abe8d2dc32ae45b8c23c86195651b2cf52e41aa0f094b161a94e746c8c4f95a076b846591d3d729998689)))
(b 169
(b 192
(k 0x20e8a15679529b66387936d734f0915884d5062ca94b127cab619720af71b0d8e8d)
(k 0xcab94ad0b05cd3e668950c264b1a1a1613f4353c6536d0b5c8b90a4995ba74ab06f87a4bc2d353369e0c20f0f4ab08f20c1e08361b548720c2d1aaf))
(k 0x48cc336c202a54c51a44aee9188dc04df45415ee35ee6a4ec669eed)))
(b 180
(b 169
(b 167
(k 0x354bf2e4892dc6284da94c52fd86709726bc8c5085091b0d6441689343a9af6a781ea94b72fc235de438a24bb0cd79586ca94bf31cb76aabc146af769366b92b5b9729d)
(b 161
(b 102
(k 0x2bcb7384d71c23eb0cdb2e46296e58972df)
(k 0x12d6145b9728935c2de9e5c870b7ceb469ae808619c2b72acb962c8c1870d1ea86439aa4b972a7830e566fa0ccd25ca225686a5ac33858a0d575b0c81404db1551aaf))
(k 0x57b0daaeb36cfb36414aaf6fa5a4eb84d135c4b57e6a830e1ac53248d356465c8b921c51b54ab2c47d4e83161a28972bf0a15b92ee153c8d0a34191a66aa252b555ee5)))
(b 159
(b 112
(k 0x629de809f682a4aad2c4cd34458a428ab844652540487a99c218a9d384aa0de17314faa787490363234e1274df53c709967a9bec595bb4274fb76a428a98e7a863c54f550a9ed5)
(b 102
(k 0xe71ea7691a709a36702d629f4708cab1a9e678969dab130d1a56882adcad334d162cac1c68d2e54a3355a32942559a212d3d676172856ed5)
(k 0x12d6ab0cc557c2458ab74acb90b75ca9e6a8f2354b92c4d12ace12451a1015b95a2d1542ddc256a447d62c8c1cec94f87aadd335fd4f6282dc5ae13a57289)))
(b 171
k0
(b 129
(b 163
(k 0x35632c3529ce61225052b446d2337daa62a5658a749d8585db3b50d250f48d3a6a6266dfb393b235aa232c34ec814cc3d3a656af)
(k 0x43a74af1b6119a0a9e9d35d2303eb0e76a788274abe026f97eed))
(b 124
(b 167
(k 0x17f57cec15a4ec65914367615aa2a3a49a1d4c4348123cc35151d5782b5db3b4753a44a47672454f02b61ac3918b1b84516ba7295ac331d5e2dca2bb50538d3b2b)
(k 0x56a8a82887414cf4e9be3e913531054ea326fabe44a472b53c9159c1beb12b646829ce1dab1448ad0df6c95b210c38e8aa708faed5782acb6ed38d3aef))
(k 0x86d9d4f5793af50bf5793aef))))))
(k 0x61bcd1a5699a689625b95eeb068d4dd68ec153b53c729ea2dcc9485a64f9da294ed759c23860a1e430d5e4e9624f99a559228d2de1af7)))))),
(b 164
(b 196
(b 96
(k 0x37cad2fcb74143d5fe8a858c3cab848c54242d82a1c82a1e750bf7fa1255a0aef075b34ff5b98ab1956568bf2b4ab316470d)
(b 192
(k 0x70adcad069748ca1d2835bcb284882b91fe84882a12ad386be8689d3aabc2dcd26897e57aac8485fa8cb7329365795a479c23b4baaaeb9c35054253ac5)
(b 216
(k 0x591d481102ab0d74eae4bf0653d61a828fa2695a559722dced42555204b94e8eac5)
(k 0x3bd3a92bfcf7454b906cb855e6795a68973090baa7caf4e882408ca20d5609d41e457bb1aae668ab0b94195e9d204412fccd2b71f0d))))
(b 216
(b 174
(b 181
(k 0x74a94fd314eb0e9759b66293a61add09142489fad7)
(k 0x20b1931d3d345313bc0994ba4cc5928b72e6324c5a2415decf03f55a932ad3192a2a7a92577b640a16d95b25829ca242a1494ab315197a849a9e91465debf))
(b 184
(k 0xb92fca1314cd30ce11566180da85d2768f7315c2b70fd8c9b2829ee5f9c2df1de748fa415b2559c29d)
(b 192
(b 181
(k 0xb92dcbf2b459334e91d455d6e58a12911065b8c23a8b29d0de499a2ab05bbd6ae498fa84956c5)
(k 0x9f619c2ed0cf5b9beb29de13aed2e4b72accf2fd618ca2afd19e629a218a9ac957e7b9de90c1435e4a8c9a290849e14ab344a522dda7b8c52e5c309))
(k 0x344d719e569ea2c4ad2adbe75c943444ca4c9f3855a5c95709))))
(b 96
(b 192
(k 0x93569a2cf314106e99aafcf70ad8496eed049ab6125bb845296e6b8629c2b72c4bf296ce559d30d)
(k 0x2852f2643161ab1a4a97ab4ab184752326ca1a70a6a24b2138470cd50db588aa5ee108a95dc222a0a4c9278d3a6870f))
(b 226
(b 192
(k 0x3de2ac335c3d64a1566f15ec5618e56bc345698a7695e2bda27bc242be1a89a2a848fa4f94ae1)
(k 0x454ef4243f5be719de759eb2535c1cb6b5ba124994a6bc352f0f73cc4c2fd35204eb4bcf2249fe384315ea22aa1315c3353bcf73fed70f))
(b 236
(k 0x50c232999d9b2308d25cbfc2769d5ad6e3e926529ae34c34ed3dce1013532df274f313)
(k 0x1c2a18f24cc3cab957a88ca4354621b5155c8c610c24349d35cd1385135694608a9d0b451558b5a0d9157ceb2acff3155e7d))))))
(b 174
(b 158
(b 136
(k 0x1192326b9425f9a6f5334cf0912ac2571996a12a99fa836c8af6699eef04ec356e82a32435192bccb63833ecb2d20c84a5aaf31da2eb)
(b 196
(k 0xab849eed92b4910e53bd22cd1198689696f0d44509475ca689ee69896956d93dccd31c9b1a49177a0c25ad131d5a7bbac779965f99a6f9ea7592e559a2cf)
(k 0x77b3c4ee6a13250907193dc696ca1a1a3053f51d4359f7b0f737cef5f9560fd6fc94f73d4cb096d45fa48bbdb27582dd7ee54850932c7eb7c5893648bae1a17e5d27484906b93acd12ad9f53)))
(b 167
(b 121
(k 0x2ac23b2d3dd86a0a4a30d9e489aea14ac1c65f1c56e6b88f35d2235d9e9711e928871538acc586c5)
(b 141
(k 0x12d6a9ee4c8d74fa84126b7ae8ae1267badcab6191e2c3516b90f33c18e3249aac9184a5c22b3161a9e4091e232ab2b58524d0f849eec5)
(k 0x38d2535c929c72b10e5b8e34993e658cb6b9decf12538d6e5295a4d9963ad8e7e8a12bcab6bb54f7)))
(b 159
(b 136
(k 0xe333cdf34cc74145b95ed121a71a5a67a4a6598f156143455e1a325434835b98efd1192bf0a6f996bd95625aaf2b5a309)
(b 131
(k 0x2a6990b737c34ef43d2b16e4ea12cb0b73282c532554e91ed1)
(k 0x10f344872e4cb53cab39425acd8c9de4f895a74af425a32161443ece4d87e91eb72951527682242b74550f32e4a2f6993158615f534ad0f5ece3246130d)))
(b 163
(b 182
(k 0x2ced91b30b4353b0e325cbf8c99a426162959f2b)
(k 0x14b1c6969226788cd5d9a63c850b6142ae4a13aad31cb14b70a5f99ea5bf4335aa67866abcad19acf2c4abc2a16a582e60a96a768595f854ad4b14b6595e85aadb309))
(k 0x1210c52de1ac325ad75fb950f)))))
(b 184
(b 169
(b 126
(k 0x1a6b12fcc31c2b70ea5c9d64b9328783ae1ee331cd9384f266a94df)
(b 121
(k 0xe923d415ba6a82b942856ee1444db0a120a463c99a1567534a1e88a56a50eaa0a6670a1edf)
(k 0x5bb34db37c6f96e7498e3484cadca524d866dbb420dd2769de848a12e4ab1e54a6db643492662872aa6958d287b14935bb847d)))
(b 173
(b 117
(k 0x4cc49942e1504c528c3852ebda766499e519aae943c67870ceca325cdf3350f32682eb)
(b 102
(k 0x927d1a2a9ac4cd35439cd119cd92a9de1de933ac9728433dce6f9ca43b14fa0d6e7515192ac83285aaad)
(k 0x18a779c20ad779c29749c143bceb5c98a3a4eb384c556b7c54ca366956649720ab849c2eb10d3e926c53a4384fa6f91267a12858fe40a855ae7)))
(b 163
(k 0x1b3194bba4e1274a148c49a8270d4d2b10f2e54a51886bad353256209d9dd2d5f4cd5a3647939d2355c244f9ca76ade5f90249a5670a2a63d8d59ce118f55cae670b)
(k 0x3ae56cb3949318a4093a09765a74c520617331ce2329924d5a758a8ab5a22e4972945192e3faacb165c241d7536899a6f97e498a9a5c9d2dd96e910b4e84393aab4b97e54cd55084eaac7d62992e1))))
(b 180
(b 169
(b 126
(k 0x6faacb92dca51564f96e5f9734f4b42e54a4f9273b)
(b 151
(k 0xb995a9e5127589083a98fabda1f3b244245626b98e6193a650fa79096adcc721ea64f92252896cc56f43c104ea2e8a3435fa8412eb16f98e4f86faad864e8fd394ed2572d43d6ec5)
(b 161
(k 0x15e4fb7cdb314b90af66a127792e0bf62abcab2c52d2e4a56f84b54262d4d7b59c12da9a8451579f5875d16ed10c3b7a66097a0afcc32983eb0d33a1857b0cb72965ae5)
(k 0xf518a9a8aa99af61427ab0d33a9922879c637d3b53e56bf1ea15edb2994aa99ce14262bd68630dc6d9))))
(b 159
(b 161
(k 0x1030d27d19424c31bc1aaa11bc7521d6e4f972e10f282b2c09d8cc15429da9e65b442b64a658ad709a24e82760a56d5e568dade0ad26e151b5bd222aaad32cfac5)
(b 173
(k 0xc668b9cef21cb9324204cf5696e5598e16e9d2bda2d527a6889d2455362c3418adf589565793a679720a2a11954f4ec873148dd056ee1)
(k 0x15ad53846199e649c3150e738daa959c30904eb3dce8c93e61946828c539cc730e1a64bd4d1)))
(b 124
(b 167
(k 0x1da9d2fd090975b97e4d95656b840bf98a2ce361a126391e659264d92e4e899a13495153b2755a7d0e198a1265a44435869d870a74bf2b5455aeae63a9e1db1d2b55131e6687856cce132b)
(k 0x6fb842632d4255acf15a25ccf3949d21f0a425228dade2bd09384fa12da9b2d45244ad12b65a3648c260aed))
(b 129
(k 0x16e8127d0d324b12fc4f53e8c9a25fa9eed04097ea16a8fa48a56589266483eddd3b4ad0943d5eef)
(b 179
(k 0xad38c4ed5ad928cb9049ab5b2ef31ce53f44e972578cb22d1b5ec79558faed34404d3d5ced55694a82986365de72946589a2156c2d4c9159c7d3bc0633357b55daa1)
(k 0x5ba0ae126a50caf3552d59c9f70a7a8ca1af5394e71c26198e589aa67bbcd1))))))
(b 182
(b 124
(k 0x19f31070a4533c6bacbf364708faf74ed2b16ba1870ad74315b33c689d124a12bc425673cad65fa76ad3e856b84815ad22129849ee82dad3327656f5)
(k 0xf755ad73319255844666ab265ee792441c291758af7797e50c917b9d27aa846482b5d63e99309779d22a275c2479285437a838542af0af75a1a4d90e6897f2b26413279529625bb25ef3b))
(k 0xbf0fd6a891a7a3268a56eb4ec3c996499623b676739a24199a3f49328d0d32cc7334af346c7090b99daa6488f22653b2e50d1e4a6a18d2f7))))))⟩⟩⟩,
⟨⟨⟨(b 112
(b 180
(b 111
(k 0x8176b1527224951b4b9144310e37f8145cf093b59a146739c62d06c8f62a14478738fcd119c5121cef2089b96f19d6312ce72889a418422623dd4cb22d4492ab3)
(b 151
(k 0xe302d20cea28a9ef7255270ea2aaa4bb0f7618aa0f77ad64df4152e42a3430916189a661a6a46816a5d0ac50e3a78ed26cf70be8b38c1d4b246956b24bca51d49f24c859a92ab3)
(k 0x96b8ce735c409527d9fe2cdae6f99a37cfb74a9e9b061a349736dee2a8c34756610acb30d8a0856bb7d1936d9aed0e33dd2e1558a1bee9669765492abf)))
(b 204
(b 124
(k 0x812aa5cb30b78b4c22a9fe8d2fc311811682a20830acede9b89a16e47b84a530c627507ab0dda4780e2a323c1a188b41b5685b91e419622d0c45522dc285)
(b 117
(k 0x970e32ec171699a368621c6e121c973b4f337de275254ff070bdd2e7995a379fe66a1443838536478b4eaa792ab3)
(b 194
(k 0x2aaf3505014248739c212f339c5aad10d7390d79a6ea092ee1)
(k 0x3ecd739cdf43c059964c22d4697e569024a879ab4bf428d330c46b84812fceb35026dae07accc325cea21c2b686798f3668b4814292a9f))))
(b 216
(b 194
(k 0x3fdbee93cc53d0a4a9023aafc3ccda08384bcd05429024aab459a2a829ee7995a4b9768ca12e1)
(k 0x869ee8d2a4bb4747558c4651ac8bfd092b41684120d0a2a96e4a9121ce7090684a865b8e62d3a4b24f85fdc22d09f70cd4fb08f26c5a31474eab3))
(b 194
k0
(b 72
(b 151
(k 0x17714f8c838e13819aa8eb30b321702a7bc425c71169020b51a26a2d1550ac5)
(k 0x1e22d1aeff2cce939c2cc8d15702bb93e3a8c0a34752158aed29e46427f1d51e1a752554f59aee034d9a7586e054f7888ca35fe0cb749c679a3416e2d3a61abba8e9b9d4c153d8a9b))
(b 36
(k 0x97164cd2542ca34ff2cc3c55a388591b4df3351a4a81cf4f8caf6ad2fd053dd094750a7fa0c1e66d0d44d11455255e2215667fadc2a839d1ead2fc4151ee142936188b2c5)
(k 0xad23ca22d2e4b717442438d8647b14df474f73c4cd16a145910e5d936458e6668aa5f9d4ff)))))))
(b 122
(b 88
(b 124
(k 0x2a42769ba16f52c51b2d4aa42a5c9f2943841a3cced36c873649b30a163ecb52a47196a7a9b6972aadc59d8106a163483853671ced8136c2cef5549ce71c2caaad)
(b 109
(k 0x9d9d4d909f26af42522cad42c13777ab616709ea3a986289e20e34bb84ad42cdb2de4e55)
(k 0x13eb749c1856e5e93b5693e8342c78a163a85eb44b716ead26cd938d0b1690b2d5272fc89adcb11d4aa97)))
(b 90
(b 46
(k 0x599724db84df30ca3334ad32d0b06f9f6615992e25d5a2cc6154de6184f3224511a59a9f04bbccb1659a24f89709730a769aadccb70a166686908906a4e668cd849c76b09f23ce33b0d984c2d5ac5)
(b 228
(k 0x5ca0c6915a4fb34412dc7506949acd0b02e0d9965c8e6478ea2e87da6c93344bf32ca32cccd34912c5)
(k 0xc2b11049f0d99daa685ae41c2c5056b14cd2fe6a6f86f02949e605fbc4b21b104612cea626a5150cb70ad0db14419d8bf316174f)))
(b 92
(b 180
(k 0x314b31526299a2d53c932e40a953c8a5c8f4b31645a2e8daad)
(k 0x3dd272e49f15ab787a2e972c515a15a4b93e2d1e99a3a8a949c3959d4c6902e5c23da785cd4e4e24e9a8b5666682de9e690ce5192e2d22c553358a61))
(b 98
(k 0x568a23d2cc39134451b45d1542a50659a16668aa610f7a7a1266a3a28a26789a475)
(k 0x975e97c8f21c9b184346de5489a4113e309a42a84db148f21c36cc36c9c2932083d34dac549c27997a4391e0e1438ee611653e1040fd3e3b9c668985362d)))))
(b 92
(b 180
(b 66
(k 0x1368d4dc26e6e629ea4791ab302d4398aad0d3384db2b4f5599968291aa943c95)
(b 46
(k 0x63a8c971d4311524bae426d8a851b4549c22d4d14c4ce152d97f8a926d9ab30f539d8a2286a9b871bd4593bc2a4a2e741566878daad)
(k 0x11a59a94a916b5988d25ca3258b3549bed90b32e5b2234b97187aacd52730ff598da8726ea788a2e91a369529b)))
(b 216
(k 0x1a5371ee0b475599feb72b416a3a8b56689cd41ea6e32a265c9e67f95aa7c64779e61bef3405373bd196c9ce12ef32cd37708068b55b27)
(b 72
(b 240
(k 0x3fcb92a4552149507ab74d4384989a254a6a2d5b8932e4873fcfb4c4e18cacc1fe8d2e5363eccb415da7aa6e428852dd3711ef5465056c884bed2f15335415c2c5)
(k 0x708b59b5dca0aeea3c9d4f10d73a5a8ca1e4bc14b0d3a566bb869a3a345d1941e6d94bc5a850e1365e645a8eb9b9b1535))
(b 232
k0
(b 184
k0
(b 228
(k 0x9f1665cc64465fe9badc1fe853cd154245a468ba9b88d4dcaa82b150f49c0a34187a2d1d5664f82cd46568b42145ab91950543c3861e84ac67562a4e31)
(k 0x17243a6e2d4b921c758c926b327c4285999cb92b4f316a6e2ab1465)))))))
(b 182
(b 94
(b 228
(k 0x36438d4585aee3497a3ac247aa0a9abdc0eabd6c9f67099f3b1eac50859b5de1e98aff)
(b 120
(k 0xa0a7c5a40a32d926c27d431d45acf)
(k 0x5926a26b811690238dfe6150c50d3516861a6aa18b4c56c8b7cd48522dc20c30b984511be812159e2acec212e367884cec2a5eaff314cd6c9675bc8537dc30b)))
(k 0x871ea0ff6193ef516b22d364bb84a35b836526ef385621c432dc27fa1240dac934ed5a851546d))
(b 202
(b 90
(k 0xa53849da4e7fa5d132b4f102c9444124e694990b144694f8d93d4ad34cb737d721c268984eab3040c65da8489b33cad739ee0816cadcbf2b5ea1595ad6e56a6c8f2cc9f4d5c2c5)
(b 82
(k 0x78aa45549cbf33c155a66d9866f8f537c31482c376a12216931a40c2a94f91e4ba16688b4194d2232bd3149742c836b6c8612a4971a49f0aa10985a778f49c836b04d6a6b9b035937cc25e8b5c2b3)
k0))
(b 72
(b 94
(b 131
(k 0x2a4cb35d0939c425ce719d21d33b54d311a5477aa2c38de216a4e7aaf40e62d3a4a9739c6cd1057185ab5dea549b6ff058b9d3e5d9ea7f86bbfd72df)
(b 124
(k 0xed3cd4b19079a95da6c90a4598658b2ce30b34d9b2e71b259946439da2ab3abb9fef5)
(k 0x3c53b51c9b3fc7da767fa128e8b4869f6709e6849ce691314247a4399a4d9e20f5fea39532ecbd2e5473ac6430e326d9a61e6cb39c4753e86a0282a82df465b2233534154738dc327)))
(b 114
(k 0xb90e137d73274646c9e670b1493a541f6875ba32152b9043b7d1916a7cc518a748d28ca4db21264fc35093152741424ea7197084643ae91a437e3a79904291544356e8ca3a939522d4153675)
(k 0x2129726ce19399e0d35ba6c30d6e79b6417216add36e133d8a66a14a924e7f9e266876b34e13c56e20e8e9feb72e4f51d55295)))
(b 82
(k 0x428b43849b24d6642904150842937c8154c4f91a1ea9f1697e2a89f21c554099e38884a4cf5294b92dc822cca93d5093ece32dd1d294d2bd)
(k 0x69b5926589528d25459903530812a49f4696e5c92a59cec33c3487a9f104a950d1a5b966bd)))))))),
(b 82
(b 164
(b 216
(b 187
(k 0xbd2ecb9114b70b950b4d091722e4936456e7b9da9d)
(k 0x26294b85093ec176c15b97a33cb73f53a66d047d87dadcf72752b525c298a132d13d5b9267ba570517e76a5a7e849bf52d32dc2276561c2b72f49d988932e4bf2f4136b15097294addeedf))
(b 204
(k 0x10acdb84cf3ec435677099e7d9fa669c7410fb69a4a989ee1364c94b672bca14ac9d70cb41c75b16ee18698e90a22a4a6216e95b85ef0f1c2b09424982df22b3a85314adeedf)
(b 220
(k 0x24d3a6f97ea112637cd357982459722eccf38cd94ee0434cdb31d19215365bc856c9da6f99e4990f33caf16f1924c3dd36df50984274b9679762fd4531cb96f98279)
(k 0x28e9d68c17edf2e49dcaa8e792f44e6ce82a4aaaa927ba336b6046691959d355fd7751c2bd0ab79bea392a5bd3a67e04c213f6f5e9732b))))
(b 153
(b 182
(k 0x14af7a1a851d425774acad87bd0d322029b3dcb7a86e15781c2b72a94b435099f3b)
(b 177
(k 0x10b54dc2f7475093eccf0619582a2494b9f63b94ae133e86c5)
(k 0x28a4bb84cd03cb0c93aa5092fd828995e4ed04a131424b3b619a695a2684830d6ef74ec4ee5698a3689b1479425c26789d3dc9330531344cf2e48707dcecc3275c2af2fd772d)))
(b 161
(b 184
(k 0x970b74f92e639722f49d5092b24ca8bdccbaab7c0df5bc34cf32e769f9729486ca84a932ea72d0cd858f25e84d68a5c97b855ee8617249284bda38a11429d32ea719)
(b 124
(k 0x9d2be8b2b68c869f6a0a2298a026792e60cec21602a0a6209d42d14798ca7743)
(k 0xb72a5254652b0df98a028c88ccc5015084f4dedf40676cd042d872d25dc288a026d89d1e63216794a62bbd4c2ef5594a83430a8d6d4298a873b4adbef7)))
(b 165
(b 151
(k 0x20a98cad434655306fa85552de8696a56f710d82a560bb57b7cc112f05a99968ca3662c9c455ee15f2b4953196cec5b9422eab732ca92965a7d9538c92f13)
(k 0x2ee26508de3ca764fa1adf0485431343454e625dbdd2b6fafcc5334d114a96976619f66b90d1519393ef732dbe30c9d4acc50b94b90a5e84f97761a9c4e32d9))
(k 0x95a86f78ca5ad933c14ad37bb5cc532caf0af49e565082860b313de8614282c9ea6172d7286762768332d41464d725e26e10bf2755389a4e5799a0b74cc4d192e50d30cc72bc8733489afd42df)))))
(b 118
(b 112
(b 164
(k 0x28632959b4274b24286d950d75687eab44b5f6b727c97709b61eeb73f5bf3b)
(k 0x1430e14b9c685a134f2a47b85d9b4853a6a685c9c4acdf799ee699c6ff08cd4d0b3692aa1070a0cf79685fa84ad6fa833b))
(b 122
(b 164
(k 0x2b5063cc64bf2dce32d4bb3dc35c855049f569364c92a4b895a74c50f43910495264695bb8421c6d4e8a992459428d24a97615b193ca56df)
(b 124
(k 0x1c26ca24e328c1c2bb32c87074c2248f29d1a415a4eaddc26d93e499465887d90e4993e4bbb505274b136d9685)
(k 0x9da9964796f9b71338c07a95938f29da264e9da6daa4568da4c93a3caec25cf344cd935ce3a7a7e938e137e8637e76f7)))
(b 102
(b 187
(k 0xbba794295a86f31e413745a1a56c5024d6e97768beaa7855bd476c9ee699af1308a9583cdee9ec2aae0ad03dae79ad8c899437d855b9b6698ed6159e56966a6f1)
(b 177
(k 0x15b24d2b384f750c1ee59a1a56c52850b)
(b 147
(k 0x89bb5014c52b424bb38421e62959c2f11b21b29f4c90eaea624da16f7)
(k 0x12b309e2ed0d37ba1267a8213170b3cfd3ed254ac9f3dde2d73cc7d81cde27ba62a4942b72a509709b20ed30b14ff44d0b658ed679772d))))
(b 92
(k 0x18aed384ad4253149c8c96e8582290b8162a4f2b07bbcca993a3abb97625cb7465423ccb738cfd15b197fd4ca7b0a37d3f3cd2732d6751ce335c2b5be6b9e72a0f34bb7cd742c56c66a713)
(k 0x65414df079966a662a1519)))))
(b 102
(b 214
(b 187
(k 0x386aafd3dc26ea67f9434c4cb0bb57d4c9956bcc5b8af31531429326592e2dc97315260afa190e355080b449428b2c5284f15bd532655aed)
(b 197
(k 0xe395b842bdc26fbf4cb1966f84cb8ca94a51b214a170adccf085659c616ead21d292851b70a126999ec5)
(k 0x43bb49928698bdd010f176b2c4a5c28499e2642d4b9e62b4933849b2bc874042868570936f76fd54c50a97e9ee1c2c535ccf719961e4f1334cf1297baa4cb256a1a36c5285db41)))
(b 226
(b 124
(k 0xad9d88aed09dab4313fdd2056cecc370bb4d93ed5b3dc1c26195b8c5b2d50d0f)
(b 174
(k 0x1ee799bf3b38d6b33c19e71c365aa0a027bd4d0f21e4f8d738cf35b99f2b)
(k 0x15edf405dacd384972ec56a127b9825d9527938c4ba56549ee196ed24d556f893a0876aa50d214e324e5b1343c579daa1)))
(b 58
(b 250
(k 0x1531ee79cec21aed96a32a1a8271c4c54aaa4c9968c8ad9356b5bd5386bc51b0b79dad667886cb4cb464cfa9bfc416b69da86c5)
(k 0x555770e17899e24e325da16414cf42d523031938d055ac466deb5a770d2a58b2b46c08386b84cf4c519788829853b6295a3ca375b0523c9ee6f976548ca8ca2743))
k0)))
(b 122
(b 214
(b 153
(k 0x989527b98ae144501143939fa7b98b41)
(b 161
(k 0x11d0b770a0230c978ca4c2d0f43695e448f24a87aad46cc51be619b2288f26d95a438df0b5134652e27b412fd314b44f93243c64d1669961b6ad2c4a34b42fb1956b2d8a85)
(k 0x3650af712a5689f132b72bcc5464ad42b8416e56d55be176e14c4f72a4c532e5a3655332cc526e32f3)))
(b 226
(b 153
(k 0x1535ba56f107bade5a85ced431ee84aaa80854d4e8327282c5)
(b 164
(k 0x1e46d02fdeedf05bafd2e629b2e14268a850b737de6849f6205fa62ab45682dcaa992b4a927c952f4c51e5c2669970d)
(k 0x1eedf0a97098a65cb50d042c34939da628ea5256842bdca925c93898a2a5aad24d0d4a58aed)))
(k 0x42d0c1e666c64a9a9c4cbb38c7916b46ce3429e6448f289b140554cadd19a995e1a52a3c98af1)))
(b 90
(b 112
(b 124
(k 0x15b2d5fd4318421cc2248aa9d82c2b5464509db2c9f7682aa5c8321c8f27dc225624bb4a7c2cf30ed96ced5a2d)
(b 214
(k 0x92df1e23990e232c321c9f404db6692eed34ce30f1988cd3b4f18ca02ad32c3de76d1a8685a4ee1)
(k 0x9dd0cb724ef13fc2168cd0d2f55c5a84ab6bb9ff7f2127f9e64b9427d97e37dda70849c8330b852b27c21b7b3f52796aaa4fcede367)))
(k 0x1c265afe05b155329444d5a2ce229c3534c99615a5ba162d115134158a89095b16cea1a770f))
(k 0x3d59d5353c19b3b0da4e4b9537f8aa05be04c21b78942af))))))⟩,
⟨(b 124
(b 122
(b 180
(k 0x3353a162854f94adf4044f94a5c9528da1adb2d424d3a8da1a274a342b2ca0a0a8ca028490137d1937996102fb1e53629e6d1555e2034f55d674ed094dd0aad)
(b 90
(k 0x13a58b84fb364cd34424d4658b2cdb13b7ea021b3013ecdf4dea6164314dcb91e567bda9e59c89a5818bec250f42d406dead)
(k 0x5bc34972741120da982e108521c86a20936348e21884a25cfa1e8f2202972dcfb0c4794eab43c9be4e9b613a9728db2b9)))
(b 102
(b 127
(k 0x212a92dc4da4c434e62792ead1941364974912abae51b30a3ea6eab8ca8503aae53661885a6c4da5c832dd5a8d91326caf2e50b0116e4982a90a52b44b7167228aa40a6d5a8d89b1248528d72fb)
(b 177
(k 0xa8a8a84b8513334874c4fb37c10189b446a98aaea528c2a9f684a628995744d0a09384d550d4053113789a1c3baa46a3d946ad)
(b 147
(k 0x869bc8733c47d264387b86ab4cd03ba4a934c56e6794a9ebece116e509264f9465c94af7)
(k 0xc36dc2cb7c8d5552cd94dc9ba1a9082acfd8580a626d9f6b733c27db26698638c351ed4a145708ee43c04fb27cdb4c51f434b95b94601ac4efe5cc050947c1312adfda2fb4355b19))))
(b 82
(b 107
(k 0x266f703c22586489263c91635126899f665a2b3f2223c9be669865b93148a76e9)
(k 0x8361a0a429f648b7cb932c2143f5c27ba5cc36f92665ac465aa448d12499226586d8d53f3dce930d36067829b6971dcfb05580b0c1f9fa7bb7d42b70618ce70c2d42459c6142df4b98e6590aaf))
(b 90
(b 112
(k 0x3dc7d30d012b537434e132c37dee56dbd4f19a7ba0b57)
(k 0x3eab5bf130df7ea96b732c2b526658655b9724fc8c086ccdbe9bd9f0a5ca3282996611312b5be5c870aaa5cc2d6e61859f0aa7a6e3ea671355d9689))
(k 0x568c33724c910978284ce0a91c7d37216550fb1cd9645568ca890df0f4551cc6d85807e9322ace8fa6e39c2d5aaf074954930e92a92619596791c66ea5a4652899c148b2dc6125d12b9)))))
(b 184
(b 104
(b 82
(b 120
(k 0x9305ba7dee6ba5a2331d3860a80e141271d709f64f9b661a034b)
(k 0xf79bac5be971f63c92666afca919e58a744f9be7d9265893a54a02c31c2b6a8e6693a6f9b280a324f926384df3ec9f4049d24e761c2f736cdf3ed0146616b7))
(b 102
(k 0x2dc9342c631bc2dcaa3c8caa9294df2f48730c24c95678aab9)
(k 0x7eb7d191f505037ccab90b485a982dd2a42a66762dc32a3e2aa54350b46d1f57b4b1be37d430b582c2cfa5296e294991448905a9da1628add0b37)))
(b 109
(b 177
(k 0xe533ccb52c276869baa6e12a298c74b9139659c27ea6c4dd1156a6226e9d1d5961d5c333)
(k 0x15a9d26cc11d42f5c284a222de022dd974b13aa9a165c9ee86a532d0b74ea1242d51444fd2dd8265cdc3dd29a1a6a8499e5ba1a5d4b726dfb23))
(b 99
(b 118
(b 187
(k 0x7944994545bec1254750993997b4b0ad6c9c7090de498d6258f62a2fd1b587405b2719369d)
(k 0x1fa7bb7cc104fad4c71bccf1d4b76f85abed9680db4415967bb64275516faa691a965ecac0b29d52c513050a369121966fba49d3a82de424fa127bb7d0520acb404ca93))
(b 82
(k 0x65b048ca4ce333cc72f470a46829c69498e80ac485a4665a02958ee405c69498e04c85094494997ab7)
(b 202
(k 0x16e2abf47e95a648aac1056c14545fab7294c34c87badd0913e7097e68bf4cb10e65c2d4b60a14319ee438c1499862b4b73dcc130d322dd969d)
(b 122
(k 0x2ddbe8ca64cb204514a41f57a94a4642ace1948510489206a685a4c465022a6891447926d6a23259215260714e8b4811f43d1453e27d96ad)
(k 0x65056c7c925e826ab4e328a5493052d2b1fa990a4c8f28905a9bc9f21ccb4a9324985a16e58986748fa9942c8c4286c9c6992049f21c2fa4d6e08540b446f05540b2ca990a99164935697a9d)))))
(b 129
(b 100
(k 0xdf30d8285088bdd013450a86a94e3101b693e6fadc405c6b51ae5b844a553713e9d2de32ad)
(k 0x4eab4b7042a9582bf4041ae894cd1d4aad435d2a3a97a9b8fa404c32c4bd2dd3a54c2d1a4511d4812f4286ad30e326face3aa1a216df9ba15829f))
(k 0x6090a4ea94b528c305865f9625ab7c25325708ee9ba1ab70b76bae4187233ec13ec38cb654a5a94628cd907552932c360842d150d274b11374c93a9f16a6cae5be79)))))
(b 169
(b 104
(b 212
k0
(b 202
(k 0xa1a64e12d441a3261a8294a126885796e32e144b4b7c29d496ade7d2e5cb0b)
(k 0x1214fd3330d0903ab0dc26dcb54f0ea1439a90f0b5797a5a96ea79721870b4ec642fc5a0faa78b55e5896a27d724fcfb232a0aaaa8dfc2fd3bc2d9c2bcbf2c70b432e4eadf)))
(b 204
(k 0x2bcb72fc5b9826b9be57a4c4e95e3b9d24c8a1b0ce542cdc709ca8c99a19aaf24cb76fc34c7)
(b 214
(k 0xa0c8d2d37c30cb716e57aa2dfa2a14c71198ea469a9b2b91825c95eaa849a74af1414bade9fae5be12eb950d3f4a6322e56f4fc9d9bc2d4b)
(k 0x10ab3a16c293a578af59e5aa0aa6a586fa0d534a48a0db96a4c2a6974990adf52cea63870994790da60b7d415c8194b94fc2c4bb84c350531444db3066f77))))
(b 129
(b 175
(k 0x10b0d42b60aa0a13774c423e84c650559e16a152d230960548f582ad294b7a084e9a2ad2d442d5a43abc998c94d2b51b91a974f15a0ada0a7d82508286aaa1c656f4355e5a9d33b)
(k 0x13d0db9dc349921ca92d4d146436c79436169885fc2cb526ea1c65430553c3067aa796a329675446511b6095e91d3e6228b1f182578ee4e8c12bc8521c9d5696a63d3e3303))
(b 179
(b 104
(k 0x2b6aaa7b5c097bdc14ad70cdce94c50d11f56a6e3a97274c654b)
(b 109
(k 0x4ec30602aaa629ed0467a63054352b06582cdd4b48c13b0b056c0e16c1a084ab3e46489faa5a6f4f)
(k 0x59c2a69d1d4af4de3e8098298ddd2b46423f0185ab6b3a6e70a5698cec1234ab2cc137e0613a60c0caf2b4c78ca969b9fb4f)))
(k 0x659c2304dba799e47e5b034dc0b98fa6f7770c150d4ecb39f68fa6e1c33709d464ea9b96b4352d5b82a9ea1)))))),
(b 114
(b 82
(b 165
(k 0x9fadd5f119093caa334758c923cc4cf5232232e74c4d1496be18873cc4c337cc31b5ac464ca578632b1137d82ed6e932c45ba7c6fa5c24d7698962fb249eb43)
(b 157
(b 151
(k 0x16f373dc8a94550d3782a8e95a8294c9d093ec54d4a37d62162fb5b9764dc4c2ecf245a2693a6a2aa62284a52c49b34eb30b)
(k 0x3b9769311d49a52859ee24d254759a8f2945d90b4dcbb66a0a7dc2424df6d7))
(b 167
(k 0x3b43866269a4a47add090859055315d8670a3a82a8e8db6425cb64fa12d7)
(k 0xbe329f404fb4945ba265892e859eee11264fa369ba1a5890e8082a75f9ac4cf72a6878cb0c6695e3849a9da7ba3a0d65b49962c325cd33edbe92bbd09))))
(b 112
(b 94
(k 0x134286c334d27384d10d964413f43842d95806ea697a4cb956c853fd038cabe20cef939fa6119a769ce709ea5d9a30b)
(b 68
k0
(b 90
(k 0x14f95a6e50a164d0a7b9cc385945431ae56986669de189046baa6939c29b9a66882d49e561ead7336166116e9ba0635d5330cd185ac6808d739ce12b4d3344cd2968649)
(k 0x20d6ee142473334c3015ae7a794616216769eb4f308aa953cc49))))
(b 202
(b 84
(k 0x465daa09a713232a288cd7e2682a3a2c9fa93a12e73d4989da779c268a0a6994f424d72a48c95a84ad6a7a4e98b85cf0b)
(k 0x5570a0c50c361882ed6e4fb9cf58599429612709a6619a20d73b924511fc694f84fb84b7144d721c9326823ca584b9cb713e779eac305bb9ea6e1344c285))
(b 72
(b 94
(k 0x8da4eaf9eb7342d2f56c39d1b8c8385bf2f4a64e7f9ea0bb8da4ee73dd0b3fcf5af8b41e6df3b4f58da127ba1693e141bf2f57d03739de79ab67f9ea0cd8cb9ced35cf58d86cbd4cd85a574f)
(k 0x127a7b9d8557cf51263285a7f9730b1ce8192f3be4e2cabe0d77a9cf4f85a0e0878cd3d0742d271196b9de73d7e36854ac4663693abe2167ab9cf33bce137d53a7a5695))
(b 62
(b 222
(k 0xa5709e66b96e049a1c4d2f46d25499742dc623483f5ce6b93f131524989692c2cf220ca5284874947727d0a216e735d1b3d52b4f1c281a36859eb07232a1894b84a93ce267a8e130e167fa368d)
(k 0x7d93e8eb9cf5143508f319286b7))
(k 0x1069291e7992a5d09f169fe499ea79))))))
(b 94
(b 112
(b 180
(k 0x7fa4ad3424f52a4ed066c64b17787abdddac33447ba4ee10ed619ce5d9966899b4f)
(k 0x61a0c55214ff3f40d8ea2852b2122a964831d4853fe327e863c64e72a4d73848593d4c2ca06a3874bdce153d03939fe8786fd3c3cce92c83cd8630ccd2c92a17a7c6439dd3271d65661))
(b 72
(b 113
(k 0x70c152f39ccd12773c0cdf0df3fee693cad0f0df799fa679ce93c6c43dbe769ceafa0b0b)
(k 0xa79df194252b4c5270f585bdd0f24e5193e4b92b69a1667ae41ee77b0ce9528f33d4e74f8232ff79b7ccb3a4236f316a9e74b9d46bb10b3a5a6529964b99e61867c6d534adeaa9))
(b 182
(k 0x2a5cf431099797795ace28531334a9a1c2d13)
(b 82
(k 0x294291b4592147394a588e2288b25cc2c1ea2cb0ce952962a385cb9e4e79)
(k 0xcd50c1cecf66cbcff34d2b2140ef66a158639d767fa261325558d7c1472b49c7a37cbb2a4c31466d19c9f25c39d7661a6a939527e8f6a644d272e4b13f4f289)))))
(b 118
(b 112
(k 0x4b9530b0a42a5a6309de6fc9cd70ad2a5aeff0b785946b9ac6ada86a1)
(b 92
(k 0x1ea0ca91e42eea63cab429632589da7a98e970a173a0a549fa779be7ab4c068ca899e624893b84f55481e83542b7)
(b 82
(k 0x6c9065da9423ae73dda6709be799eaa10415d2d9529365897e769e63ccbf6f99e5ba5cd7)
(k 0x25e791275488dbfcf74297633d8549cf295a16612a624c4542c2d02a5ced337e166b994f21a884b64e120d0b37))))
(b 98
(k 0x19ea13d44d033b4ce13d58ea91be6b94618ed76691669ad4419ce549ea85942b9a4ead035d2f4f85a06a1aa68ba4e14f6bc2cef3cd9aaf)
(b 109
k0
(b 90
(b 112
(k 0x25d4f2dd1750d0958c13eed85815b09a99bee730e4e8b9e6b1b34232831bf274aea6256d785bfca787550c2e9d3273cd17386a60a7a32cd76b0d2523c5bb84d145e16a1)
(b 72
k0
(b 104
(b 117
(k 0xc489a868590244c992066e4d03d4c8ba89a247083cd3516d4d3734d6b3a55b188b64490275)
(k 0xea3793f19384f7052a264199ee7269ea6f89383512ad0df619ce4dce73d49a30c50de640b7d173d4eabf))
(k 0xea0967f92f533dc3a9e586a509bb9d9aad08920cf7a99ceb7))))
(b 104
(b 84
(k 0xdf2fca534c42d1d3edce799eabb085bbd4a1ef0b475be216f77a9e6c3)
(b 48
(k 0x1a2bb0ef1fe162bc6d1ccdfa9b340ed9bb7cf5858934647326ef53ccfba9b0c0e173cdd3f858c3404df464fb3446f9f6f324e126fb4b53789b86a6b7)
(k 0x1be9789bcd17424f50f76fa32c320425d625f869ba481384f33ed175b95444d6e619a6579b437d867a9ce2bcbf0d3929c2b72a8ed17e39d135b8bf61d0d53424db0b)))
(k 0x3dcb73ce264ba1216e14c4d7753097529e46521612f5342c77b364e7aabc81))))))))⟩⟩,
⟨⟨(b 157
(b 114
(b 82
(b 151
(k 0x1137dcfd6b57d5351c1255bbcc927d9254c55985d0cac8b5a9493829a6af9bea0a8e50d895bcc4d7c296a292dade727)
(k 0x294295a64f9ea479bed9424a914a5d91e93893b5ca969a3a23b1b23caf24d6b275be9b16e4795293a6226a89a62d3929a242e1287))
(b 94
(k 0xd93841e95e2693a37d313099c3ecdf424e1a9879b850905adf274fb30ad68308da8697934f210d6fabf273ed35275474c4c29f03cdadc2548e64e99b0b)
(b 118
(b 102
(k 0x43b4ca5174bb26cad2bc1773185a8e6114742cd9569c2106ad6996e59)
(k 0x13e4a8384f32727d4730dcc30abcad42c51e269fa5e10ed32ec419e6a0aa6e12d64e12752b848f2d56e1c32753cad4c61689))
(b 70
(k 0xb52941252a3ca4c1f755af8d29f13e288d243841a4c9b3cb0429e934390a2622d4353e6110b42abc216ad26d5e0b226d0d26262ad4fa361eb4f42d311e46146d0e9d)
(k 0x4bd0e09faf952438b4c24a8b52a5122155f072862864d25437d0a614f9124ea6249842c2c7326c591855e04d4195a793049d2bc89548a9c9d353d4e32743d55e3c8a24a8ca42c2d0f4f)))))
(b 129
(k 0x2ecad02be4e85ab6126fa14a933c6508f5694a5a90940552329e6952324393e176265b8ca5484fab4872dccf2a42da795e9d0e337d0e16a3093b1b38c932a59e8d)
(b 119
(b 102
(k 0xb9859846d10e8d8ea95a8ea1932652b41d5318d9c6a195a4394742d435c9e453e3a95a8646ce385a340757db8cad224b926c39a98a79945d57c75248c2a8f1b5149b0a3bed9ee32b4f313)
(k 0x1c6b72b4af071a656e3c9d4651b22a4d928d1d3c9364c95eb90a92e5b28d))
(b 109
(k 0x109709ea51b64225721e4ea2a99ed32265c88ebd5313845544d2ab70c1939121e8f25cab4659ee89a125688d9265cc759e9d)
(k 0x275b2b921642c611e4df679c2b12d44c56e9ca3284a025a8a569a3a518d937d1a7a812782b854a63ae4bf2c4a337cb53cbdcad)))))
(b 167
(b 114
(b 82
(k 0x43addc33124d5f15985ad64d57724a94a0b6b0d990d4ce10d994b0a96c2e8683bdd09)
(b 103
(k 0x1daf33dc79a1adf1eee123a9a93a56a12d7129a1a3697a56d9)
(k 0x1b2ff4753111da7a865911d8c9c2257057ba621124ea6d3108d63b84d92cc2c4aa62448d25a8692549d548185b270a75720c2b91744e8bb312634f41d0eb7)))
(b 174
(k 0x9d4f5314842e48d92a6229f314653b1b061a349d8c97654d1c2355eb592a1c70b5ad1933d3b2b)
(b 169
(k 0x1834f135329324289d468614eabbcd4f3430c34690a3c8792353a15757ad66ca365660854a33354f531061578a92ec8d4e97e6ccae9f0b)
(k 0x5fa7a80a6213b5751d2f4ac6092a67a163c8d95f4734ed3c1859e4ea5653e16afa35528cc74b9a56b3ab6afaa609d366568ea630b27e9f09))))
(b 153
(b 177
(k 0x21a5a8296a29591a9ea4a5aacdc267c9c69bfc29a9cc9d2b92aaaa4aa70921212d85d0d2545c3c91727425c2f7)
(b 137
(k 0x18721059c9d135ac449abec14fafab64a49e1a68c24b71272a4ea6690e84907010ea848a914a3bacc992d4c119cb72b49793b842c61a4192e6696acf)
(k 0x939ee70b0c670a95dadcbf2d4cd10d6196a494f718699275766685d9073504ebfe56a1c2d4f57895bec799061d566579727db84ad2d4cd5bcb4cf)))
(b 161
(b 184
(b 216
(k 0x30d6e67cb55f3ec16ef794a5a9a99698b7c3062eb08aface6a708b31d499334cb234ad1174bae53b19)
(k 0x2dcea5290244a5a6b9965490a126b72cca953ccb2b53a4904a5c35f6b894d0d354c4cf6f9f62527da1d1d4d438566a18eb5f166568cf5ca763279))
(b 169
(k 0x12b45d4125d01334c14753536c365b609f94b652d474c7435871902de631724e8a2361a126b32c4bf2d4af26461a3652df)
(k 0x2a5352b4e15441a2e14ea6b190cf2349d1e50ba0a0a1af31434c3494a959c7437e1a9e8b74d6021bec1274a92bcad2d48d14f4eb3e62304af254652cc23662a795a68a7632cd)))
(b 117
(k 0x13535c21ab332d3698976df3443dd414152d2e56254976166f74b4a92ed3ae1)
(b 103
(k 0x1b6972cd09334a52bc183278496688b5cfb1294c62693a1a0734eca50d4c5ee8ea6a849434353557cad4c566df)
(b 194
(b 82
(k 0x7bb7ccb0b36da12589525d85498596d90c32ceee14ab330cdf2bc249be972d830acc929be971cc8d32d62e1)
(k 0x3065a529ee49b84709ee98c14b1424d717edf1524b95acb1666c852accdb2b60a849ae162e1182bf425be83))
(k 0x70a26b12ed325991a57b7cd73ec14b056c986569522a596579ae6897f35)))))))),
(b 118
(b 68
(b 151
(k 0x41c75415bd534c54313e91a32232fb475235bcfc1096bc2cf3a782dc1f4f919d608331adcbb27c939fd9c262d7529365d91942c50df71d4a4a1c14f31da789d72341d5c20dce799da4685ba0dd747)
(k 0x9338cd73b439da655ce727d096b9b61ff854253f55cbb49ab4f704fbb5067e87aadd261857ad1c76d5d3f8c852abb570bb73a4683415eed9))
(b 72
(b 117
(k 0x4c54af535c7f9ee7ea62d326c399d6db39455dee9888289d154b5d692a02769c6870ce39a3ea38a53ad06e1)
(k 0x10e85b4c709b26b99cdb1ce5d9ca2aef7699b6830d7399a6262f53dc953cdb29f083519053d552589b65d936eb))
(b 66
k0
(b 84
(k 0x73aec38d0670926589f63393e7e87ea0ca3474ad739ead30e13f94a7d91e519a603a6713e5d56b5c46473474d3419fa7a87b9ccfb384f33b53ed9)
(k 0x1b20d0c4a942c20da66c84b569b65883869e87365475b93438557858627ea8e45)))))
(b 94
(b 62
(k 0x12342cff0a543224591ea7f9be669a29147c5289f53cf214962759062c88fa7c934891229e7921d0b236439528fa4489165ff8504fb6487294f21c2a919cc2384b2162df384a9394db3d52347)
(b 218
(k 0xfc028361682a136db294e30db8fa16ff14a4d99a61c6c6a79224831541685211971a0c673ac9f2441e6100fc1e9f295b21623393e2d24c3f4893659)
(k 0x47c1b091a384dbd47738c2454a499371b2ec6197652936ffc29e4552ee126bb26cc32970a592256f)))
(b 70
(b 97
(b 218
(k 0x7692c830caafa3e7893e12c5f2b4d521e86490c410e950d56e2593e6106fbccdb394ed3d487328439ac6a910836f9b23995aa18be59)
(b 242
(k 0x1ea3ccf5318849e4e53d5aa4888cccce744d1b4b52343d3ca1826d0c926a842188c24886fd0d093ecb33f0a7c2d5f2486a18843994830d4f21ea3539ce53b53f4885dbf4654253350d3f134b31f)
(k 0x21c255da7a9ce10c7c311e4d516424495a18b33f)))
(b 103
(b 218
(k 0x49a19dce107e730737a9e6589a2669da6ba44a88ee7dab4689da75a36569ce0fbaab65ea87)
(k 0x872b4df4a4d71c2a7bd439e1a0ee76c6c1cc7e43bd69e1f71b3c4f54763e1e73144cfb47cf53ddff85))
(k 0xad3b98c1889a1a875bfc4d2482dc6a26a949b37c8f30b5491041a6da61d68cb8d9a6f9ea1d6e33d55f4fcff5b8122e78d9c71f0eb568eb718c34f14f75bfc3dd2a7d9ce3fdd75768a1c59)))
(b 58
(b 97
(b 96
(k 0x1db2b0a1cae3b4736d2d5dcff0f7a195284a334f08498dce869ca9195243855c25eb672ae7a9da26a7f1f)
(k 0x17c30d0655a16871ce5490e8c831ab49b2a4873384d39c9b419e4858674387e54861a1c9b419844d8e6568ab2167dab47e7e85f26cbb30cf510973a327aab4c659))
(b 68
k0
(b 109
(k 0x3b9ea8720c4b15491af69a84b3ae1689246829ea29eeb3fd3f47c4b859e439e167e8ce7a95751d4f3d52b4fdd661030c354a7595a699c61c6a52b5ce2cedb07c611eed347d2535dea91)
(k 0x84ab4a526c859d67f9866f8ce569fa55b54f508cb8cf53fcf21d6e33fcf53082172352bb4fb23671b9c4b4f2448c2b394f26cbb71bada287))))
(b 46
(b 109
(b 226
(k 0x728ee869da3fdd67ec8c72b5c719d63bb9c7ba1670a3a5b9d67e9ca1847d2451d42e62f5)
(k 0x3d4c2e13451b3fc19c4948848bd46738c8312cf248c07bd48330d3c769eaa78475ea71d3c4b3c8e334ce13ac95bd4db20c7730d5c55))
(b 103
(b 226
(k 0xd935c5b9e66b9da3e8b09847d1e5cf0d0f33dd226bbfc2ddee399466b8faf5)
(k 0x7a934f74043d6b243a02611643c61a7f8d91347d7ac7c7f86cc6501434e7344f73c870bc4ed344e753cb21b2f53fcf74043fde21e2d935dea669a273c7cc357))
(k 0xf547cd11f42dce347d1b5bd3f6aace6115489244465ee829cea1a5a0c319026d3dd6e74145b71a1c59)))
(b 34
(k 0x4189606a8599cfd04b24a0d261da932b4fb3fcf54f9e47a8964196e07fd5ef71f4fd470f37fd3d3e515093fcf551c134ce378ee5b8df34ce141d3d2661)
(k 0x50c3d4ee1b89637d3c769ea7d13e0ca772969e2692a418fa9f826ded0b3f50d38cff8f98455)))))))⟩,
⟨(b 161
(b 202
(k 0xe195adc574db61a226ba4227d352ddc2f70e15b98aa8a2a9c8ea55c1425dae4e81a70b533545512e7d70992fd0fa9f9aa34a5e3f4f15c5194bcab2733f04bbf52fa895a989d785a98fd4fd9309)
(b 226
(k 0x1e6a535c35e5e6496e4298f6f2742ddae619ee1c36f0abb7cb54b4c5397e82aec72f84d4c80ca434ac6979e2c28f33acc53bcc94be7f0d)
(b 242
(b 216
(k 0x56cc4c553c750f76fa02b9214d54342a3477ea7e82a5e25f518492f80a4c3dd5f1d66a8ca8e28b4f1d49d7e8e12747515465234851f58aef)
(k 0x12f1f2c69797286a76a3abea5b541e7454ba5e8e96e2b2b7314ef3ae1b3f))
(b 210
(k 0xc53ad2b16fa893a55a33053bd4f03852675224d753c8d276a6fd)
(k 0x1d4ad4bd1f53c3a94f4fdde5ba5e3f63e0fd2ddc29327dab450937e84668a7ba436f4269e80a0a3dd0131cad4967e97837d4b3ebf5494053f8fd4c0fafdb1861aaceb1e6809be72ade7f0d)))))
(b 136
(b 165
(k 0x254ad59d2951c42a8f6f4bc516125ca1b85095516125c93a3a82defe496161b3f)
(b 163
(k 0x832b4e7a793afd51c7e9c26ca0a73c9d3f1ce0d2a56c9864e9a709)
(b 169
(k 0x3965ab79c290a4cb93ad2901d70b53435cb3f121b7b0a70870d1696848708ba932e43923424e12709a49535ea727)
(k 0x1caad494a9344b724adf2ec2b5a64296e2ab8424cd142c242dd8559e4eb7a7e434ad7ebacd7))))
(b 126
(b 158
(k 0x1260588a79214891214fd09464ef499d41c9124999152d5f21b7358ceb27)
(b 165
(k 0x1de54d3c1576fa7a129fd9c36e1aa7d1c0b6de2dce72a4778ca93424c73491229e34e557336d7327)
(k 0x49d0909370952fd41439e1224d4f5bce17e884a94295ee7ed3d734164eef127529250b5be16e6570a12f1)))
(b 151
(b 76
(b 206
(k 0x21a5bbc45bbcce74941533724cee7992e5ba4af7)
(b 216
(k 0x3c5913a4f752d1f3bd37135435e224d377ba021ce8d224853bce9255fb852027b9ce7ea0a14a41bdd013f5054696f27)
(k 0x2df3753ce929ea38499cc97294852de8a86ade1e284e166e9381d5d2f71356bbc4f33ac4bc9cee07ec7f0a74ade52d15474351b8d)))
(b 86
(k 0x3c68b1f4ac3de8a6b98f3f5bc8a9fa84a0b372143ddce979fa4b9e767)
(b 206
(k 0xb71dcad24c1549a2e8439dcc723c09a7386a7c5a792540ab0d7b9e649a240e6a52dc55868823dd8e0b7789de799052675)
(b 196
(k 0x2256f3c475112652747bba495)
(k 0x799ce79214499d4d72dc225524693a552541ce9f2dd0a5e83ab149d2c8ca1de7bb148d1677b9faa94489d18a54a24752dcaa49824d6f3a492c29d424e1549a348353)))))
(b 141
(b 163
(k 0x3a41d4b94b93e74b7cc339d092a43f5069fa129d127a0aca4f893c24a927ea6a5013d3f2949239a56752348244ace3f50959d3f4b5213e8db14527c24d33f547484d293)
(b 165
(k 0x9f062b7ece4f87a52a332f1cc24e569f88ccfd7224eb92a49f314d297)
(k 0x3449304252769aa6b930d0d4a5d26fbdcdb4041af0d4f9fa82a124686bc0509549a21eedf4350534c20dae619b7011677ea5e55c2526f1)))
(b 111
(k 0x55d9dce77bf449d6f348fa9fbcce913fa09fa749e27584fbccfd3e9a208534bcce93f526484db4b4e9424fd77c347384fe5f6779a0a1f5e23cdd32b)
(k 0x24ef335c9ab7cd134ce70752de7eb793ac29d2939beeb3f43cd05669be8e9056993aef))))))),
⟨(b 202
(b 114
(b 151
(k 0x1092246f9ae7a9ce5b82ddda8734e33293f498a4e49a127ea2a8cc1478889b05056d8aa14ad32dcad284bb2129f8ca4f35)
(k 0x7ab6cd309f6f95a1d49f3dda65ab5d4f0598c849bbc83284a33f497344a96c93f09))
(k 0x2a4612f51316e9916e752ec97194b91ce0b4a9105849ea212f5415c2bd3a4eaa13fc890e1608a5304ad4249928c6cbfd060cae93b4994b856b059a85))
(b 122
(b 114
(k 0xdf2d5093bc871d43b4eaa94bcfb10a4f827e6a499d64e4aa5ee1)
(b 164
(k 0x11942d3c5b8d92dd0a5d9ae51973132a4952054750c6c9de16e837097727)
(k 0x996c95a548f42b4465b24fbcc9b35d9a70870a54d91d48954c9c38489189da6c9461e90a1196c97ef337c7335ced2a59b13)))
(b 82
(b 184
(k 0x1e670adcb91c25293e7d96e4dacc02697789e66690a1b29f2a49b069cd5b293126e109370bed664907d8b48d79a12549ae3ccfb125260b4b32a48d70996bd)
(k 0x1c28ea848d46498acc5f9be68a3216ecd2a4bd67880accbd3ccd1424424f36f9b65e9def70bb79c65b212e5d984a912e5d942b7142bd1ae86a6a28aa52a49782a128cacdc327))
(b 92
(k 0x1191094685cb84a9598cb2f3f41fb4f464e159c4c5988caccef0f75c862df32db2016aa2675c9523baccf309b6f92e8d32dc327)
(b 72
(b 194
(k 0x9f36ccb2dc2cd0a548f73bce74657265849c34e71be6bbdc2ede71946b6435d7a5c92a42b3c2e4a1615665d96a5492aaf9965e886cd50557d1939c37d29415665e9e665dcd1ae1)
(k 0x2e410998a3a54b3d35434a79da709e319468a527cf537ca9434b759cbc254a9286be5eb22263195990a5c9c31b))
(k 0x5b932b92554312e59870a7cfd33d095ea343849a438b72a4a790654a4e4b9252a1282a49a6facca319cff33cf3073b653e4995276870a7c97424cf2849a93af51a4cd7c85)))))),
k0⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x1000000000004000050100100000000000000000000000000000000, 0x40000000000000000000100401004404004d0000000001000010000000000000000000) ∧
ClosedState 279 (0x40000100050100100000000000000000000000000000000, 0x40000000000000000000000004044404004c0000400000000400000000000000000000)) ∧
(ClosedState 279 (0x140050100100000000000000000000000000000000, 0x40000000000000000000000000004004004c0010000000000000000000000000000000) ∧
ClosedState 279 (0x400800050100100000000000000000000000000000000, 0x40000000000000000000000000044404004c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x10000000050100100040000000000000000000000000000, 0x40000000000000000000010415444404004c0004000000000000000000000000000000) ∧
ClosedState 279 (0x50100100000000000000000000000000000000, 0x40000000000000000004040404044404004c0004040004040000000000000000000000)) ∧
(ClosedState 279 (0x4000050100100000001000000000000000000000000, 0x40000000000000000000000000004404004c0000000000000400000000000000000000) ∧
ClosedState 279 (0x50100100000000040000000000000000000000, 0x40000000000000040004040404044404004c0004040004000000000000000000000000)))) ∧
(((ClosedState 279 (0x4000050100100000000000000000000000000000000, 0x40000000000000010040100401004404004d0000000001000000000000000000000000) ∧
ClosedState 279 (0x40000050100100040000000000000000000000000000, 0x40000000000000000000000405044404004c0004000000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000004000050100100000000000000000000000000000000, 0x40000000000000010000100401004404004d0000000001000000000000000000000000) ∧
ClosedState 279 (0x1002040040110100000000000000000000000000000000, 0x40000000000000000000000000004004104c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x40000050100100000004000000000000000000000000, 0x40000000000000000004040404044404004c0004040000000000000000000000000000) ∧
ClosedState 279 (0x40050110100040000000000000000000000000000, 0x40000000000000000000000000005004004c0010000000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000100050100100000000000400000000000000000000, 0x40000000000000000000000404044404004c0004040000000000000000000000000000) ∧
ClosedState 279 (0x50100100040000000000000000000000000000, 0x40000000000000000000001515445404004c0004000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 66
(b 82
(b 151
(b 104
(b 117
(k 0xf7089b3e7625a32308b14b91e7ddb449e16899328da3269a6a671625792e5f867548c34111e54932bb)
(k 0xf33bafd052cd192ece734cc73d4bd1ea79a0a69986a90a95da127e8150c6168c854b0cb325e4eaf))
(b 114
(k 0x26e4eb8cc74650d08f5b8ee6393626f0b4550d9da4eaf44c25313719ea9688ab8cf54b6168284bb5d412bcb74164ea9)
(b 109
(k 0x4ebc430e6a86a124ba165ba373b4147196e609025e91a44c4c1c6976097a6591a6395e7391327)
(k 0x71a75324dbc4f72fcbd2bc2c60a78a6e8d8df89a325ea12971326192e46846b8caf184493c53a4497abb))))
(b 121
(k 0x2d9627899a990ef54abcbb2f4102df5b97a779b65d82c5e6df4b81bde67b9eadf36ce33bd86a1)
(b 131
(k 0x1ce5ba644356e6197a5d9ce438bb4690268a7439d0268a84142ed5ba0a739326891aa9)
(k 0x142d38e99aaf2a4c332c3355e61966ef0e74c9966890e719aefb01ee9b25e76af6f9b62bd8625d966885bb6c44e6ac328552ed))))
(b 94
(b 131
(k 0x17a54934cb16a739425d9526130cdf03790a829be992056230a167f9a25097a8c9869d)
(b 151
(k 0x275073b4642c5be1ce5ab8cdf7e9962ee33132bc4ea12899be699ee59c2d2f16682854acc976ba325d97a659be0ceb35798727)
(k 0x85abca932c8330c5a9ce71a1639da20b56fbf4cb35c834dbec5a9066d986226b52bc9d8c996274a932e16ed)))
(b 202
(b 102
(b 131
(k 0x2dcb2f134497334a100540313409fa829ea0d9fe1482222aa47395a0df0d78a12779c65d9ea3f4f538dfe99)
(k 0x2cca90cd8c8ff2a4f12cca120e1aad0b7599420c36ba1cad4c8db548f1659a2ed22a5d99678942408b342cbb4ed154650957889bf52916650a2640c2d52e1))
(b 90
(k 0x5b9026096251afc5095a4094684a64cb07099d427f99aaf)
(k 0x2b5e21da70c4c19cb770c9d52813342a4b786a64bb2bc106e15a898b84393449a95a768728743442cb7709ea4d95aa90ad2c89613133c2cb749dc2af44acccf)))
(b 226
(b 194
(k 0x434df484d139cb53dc2debe4284bbcce3435825d95e73b84cf)
(b 184
(k 0x2c5e64492a1cd7c0995bb845a2a53542d02c1070aeccf6890256819cad70aec973b532204106ad1de6a94a16e1102cf549429d)
(k 0x10b1ea73996308834a82de1a8ea129912e812ec95608da678cd21d0d2648120ca12a4f710e7b95250bb4286168696ee133d3b3b)))
(b 238
(k 0xc2b31135490e85932508ba7fa24bf20478a360972dd32568b22d0ad549f68690a8189b0438438cf744a130b50cff59abccf)
(b 70
(k 0x5a95a950ad4a9deaf2fc60a64cb204143439da327b9de869328d877abccf7f9967881f671aeebe8ca650d286269d)
(k 0x2dc569125baa4bb334a316e9fa64af212226c12bd527a9e2953fc6d24278866906679533f7f88cbcd3538e2685a369d)))))))
(b 56
(b 82
(b 114
(b 151
(k 0x48513464d3415093ec24c7e4ba3289c2cbd09b4597a17a77549424695e6f8bd4148b39cdf4652727052b46325491621293cdd130bab9e2684c652735)
(b 141
(k 0x73a94d12348725c478676992e8ca026d9de20287434d33d41f62f77c658649cef515131df1936c9742e129311e4b9ea22db6a9)
(k 0x30c1b735499ea8c874cd5be4591939df668a6c10edf2bca9619ae6892e73bb509)))
(b 104
(b 120
(k 0x17ec33cccf385771269b8fe8ccd430dbe7aa1c22abb9da6e8eb9c1736cced19499a309)
(b 117
(k 0x294db404cf2a4bb0ce3d9065db843ddc27a99e6fb4ccd1a64d8fe809ea4794a7d97622681678bb2144e4e6df1fc90a261e952988da5d99dc2e7)
(k 0x1c2a523cd32ec0df6c985725797e970853cd7e57a12cd2a45f884a6aef2be32548932a51b51cbf3cdea062bf24d0921c3d185bec3)))
(b 112
(k 0x70a2d526fbdd351c2bb1860bb350910d4d879a5dc25dc9c4b8c24299a8d)
(k 0x3cc39c385cebb18a64652048d1094b87a3790620c232c32fcb718b34974c97610ab906d18526c346902a52f4205164b8ce1291a309273657a67972a9))))
(b 94
(b 112
(k 0x669be7d9a64ba6d214647319a8c8a985a86ed21443527165664b90a1673537e168c9e6e1)
(b 72
(k 0x1277385dae5be5485abd4e737e164b14a5aabe3651957ce1599646b9be2d4c376952126b330dc24653b42cdf1ae739966f9de8cc9db28303bd46935e94a1fca322d6a1ea73a2d52cf)
(k 0x5e87a294b31cd064385097aaf8f59e8593459)))
(b 90
(b 112
(k 0x93ab53725cff0a16195a6592e6fa4e7fc2c24e424b9c2379fe1aead3b487598f7334e15099c3ddc266861b7ce11cd373a4fb2b542b718639886b7d0939d5a809b665886bdd0546515425c283)
(b 122
(k 0x2d43adc0b55a3cd094c879c4d72971741b2a54c95a5fb345690eb3)
(b 72
(k 0x19cd12dc170a526ce1939ae328b73a50935d66b933ca1)
(k 0x5b9a2a124c6b83b506a52dd8665877a961273a6406f9ec5abf21c8150861942378b61e92e66a942866e66ab44dd427892e668cab74c9964d))))
(b 114
(k 0xe1339db3705a9c28323c6f169263382e21c835c87a6105a96f37709866886710ba796e6150d261cc33906e13bcc33b55e5d)
(k 0x10e73cdc93328e73f4e121c73b3c679c2b720c9b30a841aeff49cda4cabc5912e24eb73c4590cd2c97e708f4254c8c240952c1)))))
(b 46
(b 82
(b 121
(b 104
(k 0xa542b84fb2ecef36ce31cc2165ac325c1c2772dc811ccc31e81ea167b8a49b04430e26310ad0adf1de6fa3216ce7189a21cb340fd479cc624ba32bd)
(k 0x102970856692eaf2ec650f43144c2a52e7886230cdb2159a5da64226e3549e2bd))
(b 141
(b 109
(k 0xcec3334891246d8ceb309f40af41de528aa861dc8189a369d16e5ea128da0a85a4ea1)
(b 114
(k 0x9bcd4475be73a327a8ac24e613b9ea8595c1c313435196f9ce5e93a830f5619af1b09d709f6809b64d93e4b9d2d1)
(b 104
(k 0x40a15be9f414bb11927d4ac33449d02c5c2df4ca327b9a24eadc2366116d3e8c90ebd)
(k 0x1e285224cb2f4812dc3348d6192e4f86fa5ccd0c4c35883c50adf4d56e9908d58a6e16f3b32de28c976070bc5629925ccb2ee265ea369d))))
(b 151
(b 184
(k 0xc342ac4bb2a41352da7d6d1b4bb509065492e6590eb70b79a952b30997891a6182da055238c495d96650a740ca815491a39d42bd)
(b 194
(k 0x20a8538cc316e5497659cd45093e52962469964d92edf1764b8e6f3)
(b 204
(k 0x1314355f11b7edcd8531e21b2942c972f51b3cede8ab0b431ee84a027e8b13dcb73c64213b434d4852f62b6713a869425ea6a4b84ba75358aa4337)
(k 0x28636bb4fc8aa5af7515093c442d054c5092f54225a98c2d354644fa6b095982dcc29f16f3538de337))))
(b 101
(k 0x11d4fb7cdb3d43c66f1932d1b40426a9f6199679c4c285866f89bc75134e8d3274c3598db464d337c5798254bbcd166c342dcd18e850bce268592e8d986fb)
(k 0x166e73c44f9de549ce6583bd3ecd32e7a3c63268850b7cdb3d5ee1869f36ccb2a6262751b2a466cecc342c5065230e164bbdc6b986659531343bb4bb)))))
(b 102
(b 151
(b 184
(k 0x2ed0b32c8d2a5190ad8c9665499c4d45d3452d294d746532409865988d549968595a50a0c2c502429125d85da64ba162852cc929f167a08f1428da2e9665084cb8d76b709f32de24696659)
(b 180
(k 0x52a92ec5b952a12b45cb129891a16ef54669e448614c497165852a4db4666eb3)
(k 0x2ed294149a96e8c84198c771bcb24facc20d35869b254a12719fa90bc51b21213ef14c494a6eb3952b7869fa5d82cd0cfd59c4a5ce9694242a0c9b8aa373b)))
(b 141
(b 208
(k 0x909ee0b2f78a9a250ced054651b0b74293e4185de14ba508720834650a9f1b49220c2b5669f21c6157319344b313)
(b 68
(k 0x235665b9fa05759a7dee68ced190fd41a324f88cbbd67370974c996172b34f91a778f73bcd17e8ff077acc8dc2ae63313)
(b 222
(k 0x1377fc750946c778525096646c64419124091a548a92f53e1769927cbb13)
(k 0x29eb98cbfcc28fd4551d426ce2e8615a52d3d4e7a7cecb98b737ce73cc9fb3a32474809dea8a6b2d4f4429724f8ba4c91a36c670b13))))
(b 111
(b 187
(k 0x1662ecfc5c9feb7c4d5f2843c5ae66a12899fe5d9433719a509665d9ff4f)
(k 0x1bdfa9493e98a865bc342873d2e45d1017ed3d5f9d8ff53cd19bc84a7c6c2bcd159942435fe5d9530b0e74f4d738e4227d0d3bca939c9932cde164891ec87264ba19da23c4a93bce72850313))
(b 161
(k 0x3bc44d3e5b9e25c942df16edb2a4f534478952cb12e5c8de4091a5485ba5d9668a6c2bd9a5488cb35665b88cca53b789424055d30cd732e2687)
(k 0xb33c4ff3bcbb38c3bdfa85a868086bae48d8c85d2a46f464cd86a9e7b9a29b)))))
(b 94
(b 141
(k 0x9f2f6be599352732c4770a2331d5cc3d57e5e7f9fa57e163dcdf464ef4055f39c7b9ce8c880a1a9f6fdce4e6106141abe2c87a2ce161726d06facd72509864e89)
(b 151
(k 0x3d6166fb0d09414f34651b44c6b85ca36616fa329708933a4e14b3535ce709b93a32df30a26b312f30872bd)
(k 0x1aeff39cbd27cdf164890d3224fb2c9022289f464fd42c2bcdf9d8df34cef30e4f0d30a6c66837d3f1d46c66c2cf330a2646535334892bd0b085b0cc24495edf39885abc891fa85a327b9850eed)))
(b 90
(b 112
(k 0x93a5d0d3eced127739de3a57e4382976b344382eb9ced404ef49d5a3086717cb721c7370acc73a12769be77841b7cef12d7e438c27d8b737d4342cf32b5c2a1)
(b 92
(k 0x569065b870add423292e992cccb1367f95a1ee0d4ba16328e126c972b43d59ae46c9064b9fe4d99a23283135131255a9f)
(b 122
(k 0x5fb7c265b256a0c610496f9e66890e4c8ce3c4c2970ad249a2b31b22495a6890e5f8c2cd)
(b 72
(k 0x16e870b76c9be43837dc26cbc4f539cd7404fb59a7c37ce193877c9d2e4187b9c3274dae4cb)
(k 0xbf1756ea125cad2cc490ed37cad3ed3e1bec335ce106b14ab444de678add32659021ce52afcfd42ca194a9f056c4d37708e640873c4cf53ecdb30d7eb750934b9)))))
(b 114
(b 92
(b 91
(k 0x19552398ce0d0c441a32978ce0a95699a4b19cfb8587bb64d1464e19392415270cd66e979be6686fb84b52a64e61)
(k 0x2b43447b19d5a77936af184631bc85a42308c67dad40dea525db21ce4d99dc276833b5c7b2d46f56ae41ce6f568c2669fa7696ea9))
(k 0xb703943936568e62b49b579743d0365ee8f4fa62689720df4fb64e1418cd294e72f4ff3d4df0d97399a589da579ea68a7d0e61))
(b 122
(k 0xee3133b0c0f5063d90e128de1cd2e5928caf1246110956870a5ca933438d76869ce66ab64e2e4bb334a989a244f97a0ad9392552898da11956bc46d44cfb42d2e81)
(k 0x70a5c1b21298506329bea121c284da9923c6c9365490e1e66fb648726ced4b889bfd192a43549c4542d5a89)))))))
(b 102
(b 70
(k 0x34293c46f0b9789321495e8315e2c9a24386fa4cd12e4874185cb64e121d6e20cb721c20c59739da9334632b3)
(k 0x42c992bc4dc72119c8bc4a9228ff2cd7261041bb66e106af32c932292e16e9724cf708cbfc8a830e15bacd7259))
(k 0x1dcbb2e415b4f579826d2cc608da26c152e393dcd1957cc24c8799da709243cd5b4f57a5459))))),
(b 202
(b 90
(b 124
(k 0xad0a34c47d196a6b7b7c98a750d0d337cf736c634c6a67090db7adc3eabc21a68d4dd63b5be6c9c67b97e21353435c228b050f)
(b 96
(k 0x20aa53dcfd43d0d26421e9f169264cac406f68b5c5a0b8d2435261264d4cab4878cd114931a61a1bc4d1944543a6230a6fbfc4394a6da62d13dce1135869ee8aa1e9f168329041d43d32b7)
(b 236
(b 100
(k 0x154410c45684a4e982790dfc280cd86b5c62ad082b73ac9a4358353)
(k 0x1be3098d7e4393a10d5b934651f4311e49d2b4714f9022d1146924c394e1438e13ae1a989eec10618c841ab41b13a61334eb86902af))
(b 68
(k 0x15acd28a4c972943ae1a709029f2743ad6f868d163d192b4a553d673dd0991862322ed2127e9be418cb8f0eb608cb853dea699)
(k 0x36578de4e82e228d2409266897f8f44d535542330dadadea58629189d037dfa829d63156936a699)))))
(b 102
(b 124
(k 0xed6161a7b9b684a9e9f87ba1a591f481154cb89af6a5ab7955ac3ddb298a12569da8287ec64f7195053050e1a6e33f4ed36d5211949bb5153fd9610eb730d090655bb6ccf2961b53)
(b 96
(b 58
(k 0xca37946cb294bd2ec2526f9a66da0d6e1b6fd5d946930cb589c26d89a529a65d9c6a9)
(k 0x36e1ea91dc7d1c4589265b9961255354a04bb16e379c6988c68c9ee4397a5d856d4cd33dccb2c4bb4c95465))
(b 68
(b 97
(k 0xdf38420d6e4095e106b722a1c0d4af1171f1f08a990cf2b4de6c85b914c1195c23c99a2ddb70d)
(k 0xb78695b3b055c2a7eb7c8c6790216ead2c465304d9379ee5da640cae18687eab430dda679ca6dc34f71a9329f))
(b 236
(b 181
(k 0xeb2bd1920c993649336ccb0796b8ca60a7c3c8fa328e24097a30b3c6197a153751daa99266f26c55308a98e4614095e4c8e2b7)
(k 0x4641ee326595275a3a1c6992a59f09364b705bc7596439527595e98c142a55a0875ba4cad8c854914c12b4af70aaafd))
(k 0xa990eb71629932c7d384bd16e16e7b2bc16e83079b29338c54c1ea9308e33c932132bb2bcfa450cfa988a5785bc35610378c55b193acf74c95481)))))
(b 122
(b 86
(k 0x51c649f3acad2f415b2d8c9c22f93e28caf27c99a8891abcad768af28c9f2661259092c5)
(k 0x43892ad184652f4268c209a130e417074353cdec2131415ac53f52e2a4c54d91e552bc3649a1eec337c972ec3ae1b7b1e4aa99))
(b 112
(k 0x15b193f51d9d9a6551149f20c42455b5a7eb3adf23)
(b 127
(k 0x1e55a5530d230a32792ebd1849f082ab49a519266b9da30a44c5)
(k 0x912f4d32b4db43c5a93e568416a6bf2b4252f49150856954914cb7c186cfa986196ac8c4cf210d37ab4b54c8519157a2a50f26522d7))))))
(b 190
(b 122
(b 153
(k 0xfb2460fb4996b2d48dc290bf5410c29dab6ab8afb595b2ca422bc99484972dccd276f71913ac5)
(b 181
(k 0x1cccd394cb314d1364fd15a9a98a7e82f72d40934992556ee1)
(k 0x2066296eed494d94b41f5be7093a6c92afd2762ca06419be5b98a09370ab49f2fccd344d97ed14476a28c96e888a5c74ed7d824daeed365fb29)))
(b 102
(b 181
(k 0xe156c48a569d93f4144cc55ac48872ad7752bd6e62a272d2fe385a3aba7eb598b231866999a1af3b334911e49520d5a329425297a56d3b0d7269b6a29c6769bd3f334a15b98b19)
(b 153
(k 0x1234d54b5c993145b9fa62c8ccf0cf2b521314c34993229ac32b4955794b19)
(b 174
(k 0x32e9696ad6d95b9ae8cbeccd0a92bdae96b944edbe36cad53e3257952fd)
(k 0x23281a96ed4b4cd36424c6f5b9a6548af4abf41f6af8c95262a845edda48832dda6ca4c6992aad848b70a8b7d6e6d99a93364a97ed1491a127098a8c919365f646452e4aad9f6932a5fb29))))
(b 98
(b 112
(k 0x4ed7b2dc2dd020d8fa232bf37c7d0689f4818c8a2a5ab6761c6463d0e33fd2e394e3434fb2856e61)
(b 192
(k 0x32c9f35d353fcdf21a659ae7f89135dc66fc6438cde6fbf41ff19729fa4d9c2b7)
(k 0xa3ab7034ec3fdbe1aeff384cd31c5ab8e32048bfe3a7192e4dbed6e276ad2d41b6932b6328e96ab72440c26f474911456a5b932df2a5fb4b)))
(k 0x2334d27d426f9964c98a7d2ce489921a9965298a5ec8cb72462d4670e3519268323ca918897bb4673ece34d469a766fa46fd0c2c51aabd85))))
(b 214
(b 122
(b 169
(k 0x9d5bb84e50975b9ae689b22645ba7cb16fa145453e8c9527e9b213e852656f29041cb5c272aa27ea1226632e3)
(b 179
(k 0x94a7c56bf4d938ceb2623693a2c8ca40996898d2c50b5719265690f19)
(k 0x3b632799c29ea4aad0a9799d68c8df4645b93ee13ad0a49d1426632e30264935bb868a5490e5a9d6949760e14292b67569c6fd)))
(b 102
(b 127
(k 0x3b4f33646540cb7131799d692a32ff)
(b 109
(k 0x426627eb5d253dc3dc6a628cb23)
(b 100
(k 0x65709865d9151912238cff3282e168de1650ab72bcad)
(k 0x1771949a6c9f2442dd26e10ad3b4d94f9c2719ef3113184a4a7e9ae25ab76449f245ee1eeb73fc7b26cc51265797656bf42bef26294a56b8e3287))))
(b 112
(b 90
(k 0xfd027deedf6c8df5f892dad3b70d5426a469292a93a64255fa62a0692a4e9589549dee7fa1c3de32819193dcdf4551140d2dbd83ddb36b939d66280b6d6b78f64731)
(k 0x2b4a1989326592e39a463d129284ff5b92e61))
(b 192
(b 90
(k 0x27ca32b4b107b962688b4a32b5233116e0eb5ba7c932944548a1c589193fc634c56e84b140fd37926ad2fc161a309529ee1066549c95029418de3292a089356e99)
(k 0xa5194a94c4232e337cb726a644f90e5a9326595a444e542552122a932cdf2b4d724c99464eba48fd4645a95a4cb7c75922a51d6489fecb3785a90e65952612653695))
(k 0x37c990916b89f2d4ad6f96e4d9fe0ad7592309659329505a5f8512656e16f193dcc285)))))
(b 226
(b 122
(b 181
(k 0x1b2fd314c33ecb7294d132c568579b256a14733ecc92a50610ac34f97a62848caa99314a52a49f2556ee13944c99a5495e07370a6481618b7689961db414555543d3eeb)
(b 153
(k 0x18b2d4ad2543d033f4a884b646e1394fb5b98af7)
(k 0x7dafcc53441beaf419d6689fa6b936162995b8f2e105f9bdbe708a26299a9f2127d9fa0b2990b15ba6a3c9fb457098a93070b7de616e873ccd77da1e10ad93cd3535ceb8486fc94b5424952a5faad)))
(b 90
(b 112
(b 181
(k 0x55d5543c9f075a0cfd96a825b93f7b1d625b6b4edc2799b672c9c3850fab8c295b144f55a709a6668d320cdb334eb9386db0c873858b23)
(k 0x2b6127d98c873843ed5aa8a6a1b67083d3b7e8df759033ace193891b7cfb62a1f2515ba89d687887d6d237086fa06b7426f61bef393884b84eb3cc79c8ce33b58b31))
(b 182
(k 0x7bdac5b27070c34f716962568d73eceb1a4f76888a0fb7bcc4db434e35f83856e5682d269102de8a56a4479ada96083709d70d16ef737e4699145708f76f99e569b6849d6a5a56c5)
(b 192
(k 0x5b8b437cf748a1a6d9fa679c2bf10d489ee52a7c868d24a90e93084b5c933f55a1c275c35093dd4a022a0c521c28324cb20b294951056e991b6709866f94612926c5)
(k 0x18aa117e4f9c228b5c930a8bdea649a127eaf681b7c12afb44cd75ba5605698d2643c949f0995b97e62bddbf4b))))
(b 98
(b 112
(k 0xda1a17072553fc45054c34ff5b8de5092e61)
(b 192
(k 0x4250d3acb53dc489ae569be659264b9d7493f43acd27b9266b9be9b0a586926569c67f9ee424df7e871bdc489d70d3f64e6f1fe7ba1ab7)
(k 0xa9b7d454250d1535b9966f9fe86cb5354ec7b91d3ec9b5b93e489d606f44d6afd27c5bbdd3d264bf6f9fe1d7093fd974b)))
(b 86
(k 0x3f4df24cf727d2d314cb244ff10d2a9965ec8c6b9265093e7585a8b454914e34898b0f0ad7d8ad38dd62c8c248d8a34cff28cad98879c8e5612d30d6d2b50475cec30d8a7e952669064fc8e1aaf)
(k 0xa91e671a9638c9333cbf2dcdb3acdf879145b886d6e1e749be99)))))
(b 58
(b 250
(b 102
(b 181
(k 0x41c3dc237ac4c541430d53308c371867c3d23245a6a92f5190eb5490e4998a328ee2c8934d8c526459205864286da4c969f621e3275a0d4d4e487d1cdeb7)
(b 127
(k 0xf35bc95050fba3a32ff)
(k 0xc50f790a122ddc2a485ba0e3248a4c7b125465c6b0854d065dc655b36d2642a1c1e6bb498276fb41adcbb8c96207d42a0c917ba64709b6256cf7faa61ee70cad25415c6a9)))
(b 112
(k 0x4ac8ca564b519556769fb8c77254611349331c4991e3e94a1c3454c89dc64f71bd0e85)
(b 90
(k 0x2c4c535c87ad662ab6a989aa592a4384d0e161a968325532b71275f92a16ea593456dc286a46a5c3d32a5)
(b 98
(k 0xb7aaad4a5264cb2a46f1fa5b87bad4b7718732de1b23)
(k 0x8738cb70b791c3470a468299e758fe5baa4268869eea5186b737e465d8f223249b8cb748cdf87a641239faa6a5ad5325e90f35ccb549f481)))))
(b 102
(k 0xc51ee9599ea49965e632628b72a4c52468a9324a54a62ff0eb579628c98a529761232354b8c2dea3c8d3b5052d5b85b9cd136584ed5b2cadd233f55e2577b48ceb4b5522dea9952adcaccb4b58b0d)
(b 112
(k 0xc0cad6f31cff0709064e6286f49ccd24c91b14a521e5685)
(k 0x12b2dd234654b0f787a4cdf09a89a64265267d20421eb1489364c89b21ec521c995b85fa45234c54a850eb5b932549ae6f88cafd1324cb59199695))))
(b 238
(b 34
(b 122
(k 0x12b3126479274cb17a4e892648f2930812a93a1e88c98a7d276625b9fa3c952ad0c53aeaa54a7a958c3314af3ae62e30e3569fa5b84093ab7709ca27699345d665856a747d0f4cd3253f0d)
(b 102
(b 181
(b 96
(k 0xad37b2c990c41f4712046a9f24cf7)
(k 0x38a4c991b4568329bd9e4d9ec27cca4c95e83276a98c25e9f47915391a7e3eab6958568c4654c903910de57a0a95926aa8b72bc9327c8319479294bd8ca5b7b))
(b 127
(k 0x384ed3eceb455055243cd6e75a5287a2a848a93160a32cac0def3568ee8290520d6f19)
(k 0xe126c910b7384aa994acaf27c0aab7264910b463709027b870abca52b47b28d8a3ecd72dd153b4f74fcc41d749829c28787fcb50f416627e8949235138cfd26deea9)))
(b 112
(k 0x2b53f313152b32c930a11e8c30d26269a127e9ee0d74cab4bf30cbb23ccb8c89b6295407d9d94471264cb2047a15295adcc295)
(k 0x1538ca1a9da543e86bab4bf26c913aca52a44dadd2a62c8c550df509224998b0f))))
(b 122
(k 0x9dab4e31843d154bd0629b6de13e2cc34c508c956f6ada9a04434e62770d5b9924ba643658a27c16532b71de1a8c8434b29f32d5a0bb7bb147b265c69d)
(b 102
(b 66
(k 0x8ca1ead1dce31224790e3990657c342ddda5892e9f8b74fd7b41976cb284f71da6790d3dce3489fa75aa44b531a9882d44cbab906262f72a67ec5)
(k 0x869ed199d90e9599662bfc2a4c54ecc23c902a104db2cc24f8fa668b25d942131c2adca94158b53))
(k 0xa12bc611e4bd194c961455))))
k0))))))⟩,
⟨(b 186
(b 181
(b 159
(b 133
(k 0xa92c48531ca3254af12aad33c15b675797a5490e478ea6099e7d)
(k 0x6395557545154fc4eefeb3d146799a7698f5b0cba9ad64fa4e9ba7eab861a6cad245914dc7dad99e811094f9a65b8912b58e6784fbb4c765cf44dd865b8ed2bd2d4dc4f5da9f6684f9d58f19))
(b 131
(k 0x15a5f9b2659a24fbec4655a509a25fb8c26ead2dca34885497e7d5088ca0c6f32ca91868c95a94a4d3aed)
(b 135
(k 0xb59ae5093efb34519152489fa579263f4a58c9a2e325257952649fa849868c962f7)
(b 127
(k 0x123090a32b46f30e325bbb5273ecd9)
(k 0x1414fabd9a63bb42cef3a8b5d35119669a2e3137264af345fad916252837ab5ae2a29f3f5a28cbed111da5b9267b842a7c1bd5a51b8cb72fca13dcc78ca4ec3)))))
(b 169
(b 82
(b 119
(k 0x9d36d370b3b7ea69fa969b93298a852934c48b1cd109dada12e3)
(k 0x2dcd7047a6d62244a12bc935b9925e856d53a8cc5352c46f4457edf2a4d138cc715359d4b27d422b7274dd5e49863cd552db1295494a5089ba855eb392263962d3))
(b 202
(k 0x6faab9736d1959ca94c463ea290a12152db2ed0934dfa8ca627d)
(b 226
(k 0x489c6c92f4b7304a927c6d9be69986a1098d4ea258a6a90a126d9a661a14c7)
(b 214
(k 0x59244b74a4d130437d6e5a9465d95e50a535524e849a65da22949da489534a551285be9924e6da5284aa4508b248a46a9a6a10b5348e4f31)
(k 0x96aaa9392549d3217e8338e6254869976932d45109d9da9693a1c3eaa64ea8a42a6488aa722450a90b53a6492b7f)))))
(b 187
(b 153
(k 0xad8296ad32dcc730ccf24cbf43c3356a2bc993cc42b44c75699f09)
(b 161
(b 202
(k 0x132df07d56f1f051535acfb09)
(b 190
(k 0x7ea8a63ceca2d6d294fd23)
(k 0x2dc450935b88b532b52f07563a124390a4ca629495b5b55c4093a48932949263292a639420935bd4d3b3adfc555be6798e568cb5ec2653aa0a63537c856b34d124cc331e134f)))
(b 165
(k 0x1fa9332cc7424a7b4529)
(k 0x4d90e5f9a25184ed42b728eaa56856a8b3b5ad2353e3efd32249afe569422a6cd5be6eabc1426cad2d4cd31c5569e93ab63aa6e26f3b5ae3e937e97edf15b4dccb31e0aeb))))
(b 199
(b 216
(k 0x1d5e751151b396a68bed0538c28485769c682b3c82bad27)
(k 0x15af33eceb09f33e7a759025aade68a3ea7a4f6b48c84a4667b8d290df4a50a799d627a84a535133cd94b52549d35444eb4155a3ad0933d4d71d6d37))
(b 190
(b 173
(b 133
(k 0x2969dd84fa48a6ead)
(k 0x91ab52553c5869288a52a9056a05b667afc0dea2ab48f27dbe6797e5da1216b928b3614dc285379dad7496da4c5698e94926648db3b4cf334d337c6fcdcfa609394253b56dc6b5))
(k 0x9e9a2ed1224e9426f9c6cf36c2a2ad76a2a8e9ae13eed3665268bed35))
(b 159
(k 0x5853d53cb11dacb2ecc337c0df56a6e7d7ead459d3756b44e3)
(k 0xb5996f91059396e9ba6a76b6d2937c6f9965dbec0de8531c5455a6698e478ea58a4cbb0995698eada6eb56f9a209d59d26b72bcad2ceb53443352637d6a5d8de68a1d29126a0aa5b6fd)))))))
(b 190
(b 96
(b 167
(k 0x54bf424afb5b96adf0a56499e84b8ccb0b57e99e4f8ca5096e5497e9a96617e932052356e1ad72025fa7a8699654a124250d50d4f3f4a7afcde2a55b2b567408712a4b331ca515b094bcfd2fd26d9)
(b 153
(k 0x4e4fd2d4cf43d214642b61a126ad68952222ed33cad5ac24bf)
(b 161
(k 0xb56bb7c4c5aefb2a54114567952132ad2d52f6b9a30132d19454c2a46adac627e9d58ca967a8f0d09f67962639526883eaf596127295a8a5926adca565505234bd5f2555b09)
(b 147
(k 0x1b280ab5354851d056c05264fbf4b546511454fb2fcc7)
(k 0x17f612d4cb344b30ad20eb6b19670d0ad34d3e6885bc3499205f65f9525d99619e5996e932a54f344cb2ec24d3a4092a2066a59a5ead80b64c7)))))
(b 126
(b 100
(k 0x692b50d3d4e30c43d61a7e9da84a321a69f23)
(k 0xcf2a4378ea9e9fa3d90e1f56a8c86d8936b0ca3e82e229e4610ca3e9527549accbf020d26752d492108de1c8c249454a128c8de86dac4368723184d295))
(b 86
(b 173
(b 236
(k 0xd16cba4a936c6d9b2869f7090b1bd50d7d99e4f9526c8bd25d7ed7)
(b 226
(k 0xaf30952cd2d4a325c491e5231266ca1ab30e93c8688b6766b902ad)
(k 0x58d354854d2534b4f52550d0d0bf436c6a5a9b6b0d7af9c6679ea908cf869a28ccecb182b5ae9f2a6c233cdb37d094a4fb498445ae94bb458deafb4856a1f6ad4dda38d)))
(b 131
(k 0x2fdae548eb6b0869da6f56a74d1204284cb2fdae15b0d404df21a509f6ed49884b8da2bd)
(k 0x2528343435d0d34506fb37cf538d091353ec83515b26d99a5fa2215a61bd4d33ee1a68a12052e76d756987010d15699a6196b093edda9f030ddb6b869b66f97e7a9f719)))
(b 76
(k 0x2841b2b32fcc1494f3430f20fd434f2ad2fcfb3d4492dd2a328ea188ed4051146424e7a8cc35676b02dc92d94fd2a434ed5999f23)
(k 0xa17da1a5e9da599d4c1424ad33c7699e15a94bb4274ad24e524a942d926cd18098e5f9c613b61204127194e8ea40b8c951414f98667a86ed868a1d8467a870d465f73f)))))
(b 182
(b 181
(b 159
(k 0xc719a679922c51533d09b998e489bc7d0b9d9e8eada4e9da044fd9a63c649695248d3b8498ed1)
(b 153
(k 0x13b27e90ace5ba4ec31d4910ad2a52257a128c86f2a4a555986d30c34648335c1d4ab9fc2526cf)
(b 141
(k 0x4d52351d272457f1567db12ad9ee9acfc2d751a3ada9a9eeab922212ab5b55130ccf91d9c809a66795265a7a68a7215a912849d30ca97a8a5474d71a32d505f743)
(k 0x425eea9464fb274c334406f5696e509875131d097a85b9d53b1f49105d56a3a96d0df693b5ccd))))
(b 126
(k 0x4968a6da628c96aad87bbd532451096ca428e9b66fa2a5a8d9809f675a8615723244c71c7437bd9c17ee97a96263a1224a4950d012f48f265260ab7ab6484b8ccd31ccf3ad5275)
(b 226
(b 169
(k 0x99585ae49bed3538cf548d211433a85fbd4df48a4660848d4af5284e35598ed9)
(k 0xb56ba850938d1505acd5ae8a874a133d2fc816c9c6f507ad2d22a1957253ac0ad49cd4f56b9a215e852aca1205b301))
(b 206
(k 0x7bd7d4338c7b9c6364f738d3b7f0d9849f668a32638366e6a131dee75867c25c675)
(b 96
(k 0x55c88a6a929094855d0f59ac94fbc8898b653d4a4fbbfd2d472927d9a27193a54a327ba4b5b0a0c85ea56a4a8883abd4f79a89d1d5f615d7bb64cf4d71b43)
(k 0xc8a14378f2569c694aad35114364cf22861a84af1b28ca7a92ab4bd2e8ab33cbf2f4ea7d))))))
(b 192
(b 181
(b 226
(b 179
(k 0x49b64eb1d6489e65293ed133cf70a924da66599e2b456a6a574b5a2ab)
(k 0xf5a8b5d153b5213ac2a5a680996689d6871ee7591e4989abd5e66b9a2a527e4891e6bb3c54532429667b8f7559ea7599ec3))
(b 202
(b 206
(k 0x8cb0c7534c465da679b27ba7476a12ab2cc4e8fa5995294a7aeb)
(k 0x2a2d7babd52634dee689da758ab84e3442932529525f99e61a32848f530d09465663d5193b5094e8a8bacf53643ae2aed20c2b9a265c255753))
(b 238
(b 206
(k 0x1af0134d090a980926cf3dc849ee3a99632de7191194e8ea5594168952eb)
(k 0x143032d05a6679e62658674b24cb3ac27475ba8599562d0c3769946d1e674a8275b792a969013d4c31eb1933cebabd4d09))
(b 250
(k 0x64a86691a68c9d7530915993a4c9823a5922a4fa404d33ac7d464cf3adbc244de88a42758d347186678274ded97a9a61535375861b65193d461bacd32ed5d09)
(b 232
(k 0x2768693d4c35e0241a32659ea7e9d65d424cf2ac296de939a66793a0e952dbd92848fa232ed424eb0a955b3e7e75)
(k 0xf749d8f2336f5ad810799878d5658f464c9d0a7eb59d6c0975470f340581b5852dd55134c67b24cf99ec09d73fb7a4e75))))))
(b 175
(b 111
(b 226
(k 0x16a4987e439a4af32c0ba64a91f4364fa42966558d75a8ed1b4852cda22d)
(k 0x9fcf5b21a22a8da388b46976a5a7e9937f2fe43a622af5324b3f344c9a19965d1610baa61a82e8f2694a95e1db5342982265934f))
(b 167
(k 0xa96bb3d213dca188ac8a7a2e8ea97a2a9a85ba469e13ed7264b72acc332cc12bc5498655a1267a4eced9)
(b 195
(k 0x6c850db33f326e6c7ac6756355709d679fa7b9ae27f431a5b265dfc2a53a348f3524c32a5926595f4f)
(k 0x424f330c9a996799a26bbb436d66549564b93a4d9861213ba4b433f55137b642adb26d9be6ba9e42986cf))))
(b 179
(b 202
(k 0xe3345211229f88c96b535ccfab38d155bb4f71677e956989ee9f996d9)
(k 0x1da97b22b999f193dcd9324215218cb1a08576cc5229fa4a67854cc43ce3254a4a9964d3c7eac2639c67a9d65b4fd4d4cf3d6620ab71cd4fd3b5ef67))
(k 0x14363cfced455530ed8ac64db4dd674d4d93d498874b25374c6426896a5499e92833d3a69c66a69a8f53dd25456cefd))))
(b 194
(b 181
(k 0x24e76c35ad2519ee3414a5344fd464f71c6619ee48820b64550f76c926916bb4d1132c09aab5ae5d80a523a838b659688a32f31524894a619922899e3a97326cc34ed7b4649133e2aeb)
(b 175
(k 0x2dcdf53cc34995a69b24cb2a4d10e95b9a254b3cd70b0a455b5cd6b3a90ab795aa7893504f335c6f30c2d53ea6d9)
(k 0x914648aa229086fb24cf38cf32fe32fd3ac679b23cd259099609390a62db32ccf08792c66a70513f88a32619be4c4d3484bb31ca9c15354fd1d3f5b2464bb14954926d32d4c337d92f7)))
(b 126
k0
(b 198
(b 187
(k 0x4241c6ad9085d7d865d850976a6b7b2ff3f4dc3ede665a6a92a0a175254050553d0e679a61da9328ccd21cc733e1353)
(b 175
(b 226
(k 0x67bd5252b4fb3b4544a16c956689db150ed1bf066c840b64ed33d265aa9f21)
(k 0x12156d4b4d41682453257d84b532cba9e9a2548991a69f7b0ab908ba508da3ecfc0a98a9e6abbf867b5ccd3acf32124fb64d12e83664267a169f53))
(k 0x1e6bfa9c55114fd67054b3e5290a6a8a8cb6c9c668c241d7213eea68aa2205abb6a2910cb56a6a719a27da7eab53c1973776bae1325)))
(b 202
(k 0x141415250c3769fa9a97e2a59f151229299e4295b091fa56a0a5f9ee0b730ea6b5a74651d4b3495db1902752671bf61265837a44a12f4bf2a59e27cfd26cc32bcad2dccf465a70d)
(k 0x242f706cc96cf094fccf29e84a2ab3a4a8ea8a0a7a65b32156c0419eadcfc41155473ab2206bbed32b73f49f1d4cb34ca133ecf0d))))))))),
(b 169
(b 180
(b 200
(b 136
(k 0x61a865a75254a912e2a9563e9524a84aa5d66af)
(b 126
(k 0x4a9e4b19d43c96a894ec8d)
(k 0x1beed3640d926aa6464a97f670a94365a9a9664b9a612b23444df415b215ec337c97091d9ca96195dda7d089598fa4292a46846d6535555370769f5524292b771555708d428ea3ed8d5f2b)))
(b 196
(b 224
(k 0x3fd2a812345a98a365526ba241528d4885a62986648fa42c8c28cfaaf)
(k 0x70acc8d194d70af3e91a558ca9baa41f5523a90a32825cea42d043e90ac3629c230d0d364e1468db111a0986d9135a8b84d559dbc236464498a4095e6b9bf57))
(b 192
(k 0x2548d060682a9c6a9ebca442a69e5991ac9030ec2b353eaed51b29a8a095d0d5754d186c7cd6ae9e82cd86db37ce523459b865b67)
(k 0x1db2d355310619f65a989aa610729925b9a78596a527504c5b39b186e13b4fa575854c5aaaf262b3a2a70a7288a6b4f096b7d35bdb1a4b59337))))
(b 192
(b 117
(k 0x264c90d51ea14ff2ac6ba544ecea48aec1a5561c5633a9127f834d3cff4aaa454a0676a566509172b14b7952868d93860ab3852b84c34b4c735e6214ae1435cab3)
(b 124
(k 0x1f52654936c331c0ed51a15864bafc4ba824f95e4894654b64d3)
(b 173
(k 0x6da8cd709aa6d6adf059d9cc94f946d90a7c0d525195e909aa6ca1ad3)
(b 201
(b 135
(k 0x11a7513386accb50d24991a24a9353c8d489322648d244b340ceaa9)
(k 0xa331cbf0bb6f9b284846a94db2ad8663d94a903da94df1524f956c32ecb5599465f98e7fd040996c9d55206754a94b50eac32ecc73c9460c334aa4a337cb546814d4a33b64df2ecdb2d4a331d66c9))
(k 0xfac3b2a53670c3b39d284b2435d6a5f9ce2ccbf30c9727db2126a56980d2c340db365354366765983ab655249b2429ec954834aa5b246a426ab4ebeab)))))
(b 204
(b 201
(k 0xeabd28cd90d9619c2529aa852a43866295a5a4aadc4ae122dcab265aa39b4c5592a5d91a186a5234d32ecea5b8b743ce731cd31d287b0a6384cd4b73699d552c9)
(b 117
(k 0x3547088b264df2f59257870d64ab4b5ab292550f4942af31396532b3b50d)
(k 0x192e136567109aaacf2b4c50d08b549925f8e13b5865191169884ca56d4cd154c5b2ab0bb6c9fefd10a157094cd5d6c936869dac5)))
(b 196
(b 96
(k 0x152b196f5f195373142f56e6fc14316aa314d331d05549ab111be6c8e6429925b9a60b732b84425a66daa469ba567350d52a57eff)
(k 0x1d4aeb15052dc5998aff18a558ca24b6f1f4618ea5b9a6ab3a5667fcd41b28d948a9234651b24f9b66996eb39a9fe17edf36c59b64d36298459a5264a0a5b8999d4654c4558ea39accb79a9febd))
(b 200
(b 201
(k 0x6113e3a9e4b70eabd1da709b26a9935d166c295e879652f4b3324a336464b4f0221f671b269aa4d5bb95c2df1a69824da675649ab05)
(k 0xb73157b02fdfa79b9a420615b97e5ed44c770830abdb26aca454854bb50d629ab11))
(k 0x9137cd92f4366ce48a2aff5342ae42a8c444c57b2df0230ce1366ce1beb736ca936522698b72ecd330ca96acd503))))))
(b 179
(b 141
(b 124
(b 109
(k 0x489d4558ea9711b55b4c614bc52e6a297154d5239793524da676929454ed48d2e7d)
(k 0x10d4c4cb214cf0cb4b8b3a14cb4991eab244c70c66595616734a14998920930d21e76659027d49ab4bb12b8791a578aa0d2572055632966a3))
(b 110
(b 109
(k 0x4452f3fd23094dd6467fab2a6a236d35c94a566b9da8195b5d6468dd7c59a82529963b8fe22c7f24c498ea7743ca36494919c7f32da735)
(k 0x13b8ca64930ff3d95e498ea91b2c21a4d48c753ed3b14526b304d40d2b52d965797a9989959ccb57e468d))
(b 131
(k 0x1eca52b4912544a87a30902449223285753130b0c914688aa547d24c9109345a229aa34a364aa4bd)
(k 0x122b32ec9928cad0a5648ca4696652d234ac1d2999d91a59b244ae024cb4ceaa909dbcd5a469469197a294a35d84ed0aaf1647548c9157d6719))))
(b 137
(b 110
(k 0x4590e67b0cfb0e6bd34c1cc85569a6519165ea844349f56a463d91a5a8b527daa3aacc24d168aa7a959aa1314fbb4fb355e697076c454d4ba6a459a6a9)
(b 131
(k 0x7b22d1a438de328eabd34c852649f25c0fb3b354b550ab410297ab4fa4b916448eaa9)
(k 0x2cc5992e61a5e69c64b52a425d522544d5e6d517d0338428331435e64ba5e70a067d5981eccca925c693552b10a4ba569540c4a851ccca952c493e8d250916b356a7cfb)))
(b 125
(k 0xad65bb4d34349337ce10ad445da439aa64a2a869c29f125919da79c6448cad37e1a15a85504a976b1481827e1adb569962a5da10aad709aa0eab36482a61a56a447b15da735)
(b 135
k0
(b 157
(k 0x7da4462ab4bd1cce10284ea934a57a18a93284ed5055acf)
(b 161
(b 131
(k 0x2ac4357aa3314a13ed112d4ad13e568c34b9925a98a0ad49cf4b57da228b1165183d568aa338ea4b865a8cc9545415556d2b622a9)
(k 0x45a7c2acad4b9f69a9861f491315464bd1130c2b53e97cd5593149154b2ce1))
(k 0x4c4c34344f9520a6c513ea9254ab4c55a64b6cd5)))))))
(b 174
(b 141
(b 109
(b 180
(k 0xaa952baa2a3e9ba9e8a9451b0fa4aa5627b63454a5aea369f29e5692a8aa5a8d84fca52d4d455922a511a3eb3ebb75)
(k 0x62a3e91a368a82be772948d569712b52a5a8d99e62b4c224c23b8ca0db1deea6920426a3691558e22cf234556346c309232b4ed2ab7))
(b 158
(k 0x48ec698a569f1266ac6448afd2d055cae5a5d92ecb)
(b 137
(k 0x5ba3298accab09f4a8fa7e91a6595667a3297)
(k 0x5fa14b3254b18cb24e8a91a3696a029889f4650b32e2a236852342364657a9f0b9a821556c55fb0c2ac61bd8cb0b3bd92f19a585f93e973149332d358dac6098bee971b95898a3265a5d3535646f3))))
(b 136
(k 0x24a11b4badde661a1682b7c194855b8fd524b34ad52d30af85a365f8fa142b7559514ad0b2a42aebe30c6d66d7)
(b 196
(k 0x955b9a6a91228297f2530ce919613edb2dccb5695616eab37c8532d7ef317a569365590e5b9f65f830adcab4ecbd42c4c67acf4b867abe85a54ab23552d7)
(b 171
(k 0x615413a6cf3b51d4b16e9282febf3132e368cbcd1f058d6b6724d1f4667623f67a599657e36d7)
(k 0x35cc7494296694a8c542cfabd9564885b8faa921454b5cbb2552332e6abf16730ce6329d28289546d054dd63154894ed0b19523056bf6927d235522ce9505ba548d98834a548d54997356bb3cf3)))))
(b 124
(b 199
(b 141
(b 109
(k 0x112972dcc322c4b91eb30973aaac3b5e697a469a8bf4d515859f4a3)
(k 0xa32b4ab15a55947330af1d57e59a0a8f12e27c63568fe27d56328ea4691e5d96611257a14ab51bcc2ac538a82f91eab25c9f5f966c3))
(b 161
(k 0x1be929d2a324a8b31d23025d427d28caf2ac752948b5f996f30658ea5f98ef34baa42cd52509023283797e6dbcccb21d0ab7)
(b 121
(k 0x10af348ca5194a32ac7d1e410b0d618a95b956db31ccf1e64b9425b986458811e5563284f9d291204c32bd2d2acfa11651b0d2d41525244244a69598ef325d0adf)
(k 0x2dcdf31ca332d230d081869b654ab4cf))))
(b 204
(b 86
(b 109
(k 0xc322cb334c9702b55f0b6dbb445b1226a5e4b95a9b8618db64cf)
(k 0x125669337ddac325ccb34cbb33c575865582db0c8f57a365db642849311c851fc8f2d49b27d864bafc32d0a1e642a4ca12049a12d79ccc26caa12a055ead))
(b 196
(k 0x6cc3d5e365665b90275087b658674a34652b415ec3ab8ca56a1e85)
(k 0x1da6797e752ccad17e455333cc756c861c6533768bf3ccad4ce1a4bd521b2569424d99e853a4b30ed4d9b28d0c37697e74aac55aa6ce55)))
(b 196
(k 0x5bc2c74154a44ed137ab9594d442ab6deb38619f48f2fc75b1c2cf34bc7685aa0a4a16ecb195e60db489d44b9f4ad2ad5323)
(b 192
(k 0x21adb0a976986729ce5f90a699f4cf03ae34f354a82a7a4a91)
(k 0x495f767d1924444f33ea5e9aace611f667a6a6c9e676911505354bd5291111c68929785a2a832dda7d294db2fcf333048aa6c62df2d04d2a9db676366674aaea7a6f0b)))))
(b 119
(b 204
(b 86
(k 0xb379a4c99185679faa91852697a579c4265b279849b84a93ecbf7e854b647dbccbf9ac6c2855e4993e5192e3f9925e9525697ec7)
(k 0x1cd865b8c40e96cadc976a8f26999e32a643ccc725cbf6a8aaa12f43a94a9698e95acc42c55269fa67a368d0ea468b238887894739d4e912530d6e15479549d20eae15f9264d4c97ac9))
(k 0x19e714b5254d4504b770b1cfb0994d4a970a2a0ea9f3f4af5f946f308d5495e4c861abc235869f26445a16a98a846b24992ccc60549e4ea879d2a7a44af5f874a3465264bf2a546d9))
(b 137
(b 103
(k 0xbeb725c8b07d91a6a54916ed4850d03ec65da4a94646d3534b640a2a33e8922e8f2268d2ad)
(k 0xb74791651abc972343584b9f4952ad037e9463d98e76834a84951ed6eb52469a9352b61676a5e0d3233b5353556ea9))
(b 141
(k 0xc2e110e7e946294a38588f5babc454f3528ae328c6479869f05bc8dda82946053a0a1cc30ea468f233a966a14a8d1e5230a5a2cd4ad28e16a9)
(b 125
(k 0xa905ba54af9291a54a2a85b8426ab5465c2ed414a3)
(k 0x9f28c12e55bccfd42db672aa505079a5dda31a1a5796a07b435daf321cc36f91e2d4634d4a521c0c67f5a8c26a87d97d0e9295e3dc14458f65292226a7b1fd6a076892950eed709cab7)))))))))⟩⟩,
⟨⟨(b 202
(b 169
(b 204
(k 0x212e74344470aaea1254bb4c294216eab25c2d3a8f24e8e32ab8437c79b7a12558a2c90e16fa12222ed6b89f5bcc53453a649c67d)
(b 216
(k 0x61bacdb2526ba727ea2a1df052ae126db642135193946c90e537cc34f9b675bb482a4e5443fc29294152e6d824c77249d4a12142a8ce692f556e1)
(b 84
(k 0xdf1ae6f94637ce735ef639ece485119fb646b8c337e3a75bb461545738aa6b86ba7d5682b844994a73a0a54956c9)
(k 0x6c9567706fb86526bd9c8927470a868ca833f10593b24529ce6fa1a6b89f24cab7092ebd))))
(b 173
(b 204
(k 0xdf0b7adc9770a328484bb84d1464354f2b56b9b6ed1854e8b7465c26ba8264a12e7)
(b 216
(b 105
(k 0xcb0935c849ae7d1ae54a241da59c29569d)
(k 0x2329d35cab39c1ceab70a32a79d6a0a124b36c6b873aad8527489708d23ea136709d1acd736ce1075709aeab2166a049ab63255c248f2a4d70895696e4e94254b860b51))
(b 84
(k 0x35cdf051b9f1aa39bf850d1729be6b96a6b32415b0934ce1829ca23a64a4cb527ced6f947450e17393a64aac475da699c66c946a4a4288a8f19)
(k 0xed0e12a60a73b2521434354741c2932160a12e3ad51568e9c3670931a5c2c6a1a6caf4a3))))
(b 164
(k 0x4bd194852b37c4d519979c675a52ed0a99ab649a8385d66193a949cb535b8fa5ec341ded336e1a232d724c9d76884a4cc5344df36db305)
(b 163
(k 0xed88b9cd913a8c9aa99a564256a0fa9d49c366a6a8a6a6dc24ab4986c956932d5522a2a934ce32b51526ce53b4db2d5c305)
(k 0x345d70935c2acea3eb1aa5b842f6e3849be6a8d175992315192adc2791be75856c6454bac68aac93849b618a3ad2ca1274850ca428d23aaadc353)))))
(b 102
(b 136
(b 84
(k 0x13e75b9d05082bbd067dd14fd0df7e9de7b9c675a7e3a9ac9fa3a71a8e7dbcc6569ea1a66b78b7bee8f19)
(k 0x2de773f2ac627529e652542d0d44d1545d0fda794357e7e322a1e14ab0b97dd1cca2a861dbcab414a50f33dc2a80886bdd011e6a9b8c1f3f3a86b9c6751fb1f59cfa49))
(b 86
(b 190
(k 0x9aa0a7da4c38552fd1fa6f8e77d9c24ba7c569bec5)
(k 0xfb569c69682ec89be6baef7f57c2b4c51686f9e5263d90e54d9c0735305ec64d79f8c4cd499524fc3653e00f419c68d9ca798273f6199a932a49275))
(b 66
(k 0x709a2569523657250d9c3b6a67d8d737c873461a0b35356a365082dd36df1766f96ed935d733f185436a69f9e21dab9384d121c95235f747)
(b 206
(b 46
(k 0x5938cad2e4bd21ca12243b63a38de6af873ae4d77d9e43eea62486c83ca13a8ba5e8ed434e708ca0db2b9344b21b2f13cce346471bb42e5b24398a689c66bbecf385)
(k 0x10e62934950ad13487c8a4cb92491909a689522e9728357c2f89a2b4af90e4d2ea7c1347e6fa32c53c856b9c73a1a9f34519232a18f3135192dcba8fa4c20e32399365b8bab92c9421b))
(k 0x1124d0ed448b3852ad1f126147b7d4d5f2acb24395a44cac79)))))
(b 92
(b 216
(b 60
(k 0xb724d052b4551f4a903bb864e9f914fb10e568832dcd93bd527d8b41d29b6f86f569521d3011d273bf4ed3dd92b91de7b9fa769d23e8739d3350df93c15471f4e5499f675)
(b 48
(b 171
(k 0x51c3b45a3a9267ee147d)
(b 177
(k 0x30b4749509384365de759362ac9c54a4e648aa9788a5ca3ee9)
(k 0x1c277b0a0b7a7a3275e154b7684be4e62b9c9ab5cd13b470adceb74c0430b1dac9ae6fa3293927394d13a424e4e752e4a99abdc3a4e19a9ae8e9b60db49993351f42d154e16fa32fd)))
(k 0x9392a1c92695994550772a9928d3ecc5037ab4871cc6caa44399455c2856b84a91cc2b5d2553ed056287a38cad1964e2d)))
(b 84
(k 0x5690f952a47525ec557c1aeb9c2bec49ece3a89a62a66afa8e509541f75f8fa7e23f05629f449ace28a3e4680c5be830a593a8f053a8748c41d1944d0829d5267595a495c85ac9)
(b 60
(b 126
(k 0x73d3c9381624f9557d3f3ec7dd1cfd15f93a8f053aa4c2d0df748f33b68e979d61e73534ce339cd9938495fa76d1d093a43ce127e9ee82c9f2ab9)
(k 0x70a0cfd3ec7543486a027b9f6438aa5acfc931671d63ecaa7e7d))
k0)))
(b 82
(b 157
(b 222
(b 171
(k 0x11eca81c2b720a4ca527c2d9dcfc284b946e7e7908da6de670a1220dae6995649)
(k 0x4692647936959aaef384385ca1c2e54464e106d3424e50e549a528494a63b84ed74bdc37e6a909da6389338cbb31dc2fd1213647384a6a959366a9c2f3))
(b 242
(k 0x3bc69a0a798f384b64e5404fd0df9aa3aed042c24f3669765b9a66ba8ed513f3de3a82a1276a228f97aa389db8c8531dfa79b844f9fa4da726b94a27ebb2c51f35e3676a12fb)
(b 252
(k 0x70bdc794053b3b4c53f411b6c925561b2ab324c732d1c8e852c04e139519799da84835e369321cc527c2d3b5097dcfc04984bcd0d54d056481254af33dcbb34db220a79a0ca531d4151dc327)
(k 0x1013ec24e0a7db247d070c9d677b8e13adfa21270c9d7747ce959e0251cd77d8fd364ed08ecd526e151c4d5264fbec93531c2232f73ec7d9c2f39f9fa8f8499268f3b09f6ca3ea39dabd))))
(b 137
(b 171
(k 0x9b18586a328f81a556a530c7d1e669c667e93)
(k 0x1bef33dc3c9fa6fa0a809c68498613e9779b64e50ca9867192f3f79b54405265b9524b839c250151d3eed1267ea1a828b74149776a1272886927454649778845ba53f444d5415eee1))
(b 147
(b 97
(b 158
(k 0x2a6fd42480dcc4d5fa86a1294a0ce50c9589a705)
(k 0xf71f678a3e47a7e939ef254cce51db091dec31453dde28aa126394776a0ae11aa3280f134316486906d854b620a3684b24bd93a563e82c5f73b173649e50925c3572a0fb58a1395648fa492f67ef3))
(k 0xc70f721c923cb24a10f75290e58942d903264e497990574a6c10e493ed2ec5384779ee849fa7d9da12f9579b54749e27da12424e17693330d097b89abdd0d354fb424ed12716ac4b71f5e69f))
(b 177
(b 97
(k 0x36c34dd280a12424f36d9f6d9049cf2ef699c679a027d87723d25424654cdb6c91f4d5394ed14749c921a73510c8b36ea614ac93c97ae1)
(k 0x699c353354fb0a91a4e1354920e154aa269354f27d876aa4d935445b848d3eea695a94bd))
(b 117
(k 0x4fd26809da7ea1a6a9243866a09374cd602052925c335334c37ba4b53021e6a93709e73b074aa735385951c6f33367e4a64e0db76bee8f19)
(k 0x3349b31cd9186fb0e349bcce90c979aa67197a88c9c6c9e747))))))
(b 62
(b 222
(b 137
(b 171
(k 0x5d1a5065594ab522c4fcf234a3e3ea4c970b45a8f28d)
(k 0x74bdd0905cbce12ad2d4e50e57bb54236ce0b48d7e8ba8f9aa82b844b94a5c95a0a234a54791f4975a825dc2fd4984d5befd25e3c8d24bc253e1117ead4ab0695e8f2e11fa34a7d1aed))
(b 147
(k 0x73bec5731cd90932e5fae9234f711a162791a47d4f98e6296e7b856992909da6c9e4b72147d23526f312a50879bf5094f98e3dc214ada7a3efd51d054987e9069331d1ae1)
(b 157
(k 0xe152ce914a729da157213a5c2f73ad1b3bc3ce369f94a70bec549aa76849a1c9f2d48d709f6fd13e5d98e708fb3b52b3254a6c856b64c92e4fb47d2709)
(k 0x12f76c2484bccc9355473a447cf24a90a468ed1743b5fb1f51cb93cd2674c147287ea14693edc278870c65e6549d2b7))))
(b 212
(k 0x24b84f34a974b909db22df7e9e27d8a9e45ce5bc7d6f0e139d7a0f7145ab919dd3c34929475534249dbf446bcc85739f624c84a54f71d270a34fb284856fd9c5ca6647dc2549e61a51b47)
(b 137
(k 0x9f4ac80b647bace78b85470975495a9aa325c8695b88eb9d354fbb415ab924d06fb)
(k 0x3cd4f51c3b70ab797a24a6674c153f59c709e279a32829f6b7135384c9a7a56c88f20bb9109fc898ac69e4ab2567e08d74a130121270bcc70a12fb9788abce8ee7))))
(b 212
(b 52
(b 216
(k 0x6aa853f5fc450b56747cab02d9383a5b2549c2830a57396e8755a3e384a935d673ed1f4a9a4169ae18a498f9f435d09414fd3dc933ecd28d)
(k 0x13e294b7438fb0877d9da690875b9ce6fb252a1aefb654df4fce331ca93e9240aab524d2a46876ad4fb24c8d2a43ed26ab34af4d5))
(b 76
(k 0x2be0e764c7d2a1f71f3e83cd5a852e5194147dca92439ce935ced80837dd26bcd4b74751f7e8d559c8d2e5ee3849557d1f1f4e92160a1cf1f30c25e3ed77dd4c1fd6a469ce4983f5271f59cfabd)
(k 0x2ce558823ececbd1145d1943107d8f85a3547d2f4baa12142dd727093e429262e8ca0d76153e2d3147d98a933e94a49)))
(b 147
(k 0x3493e9524cfb47c2d3541a53e12afb5682d59cb55098e59c5d47d26790ed59c9216942639d27d1273485a3ea368d)
(b 157
(k 0x9f1686a6910451124550aa5ea54590497d9fa849f47e9da63a368d0fb5687ea54e92ac31e426c9c3273ed3f34849bdcfd27efb50879cfe3679)
(k 0xd42d3ec5d06a7d9e4590d28d01a9e43ca34fb3a4d2248b24a8ed1da7d49c385065d2ac54db23e9928d3cce949c14285c27d83ecba494a9e6b7))))))))),
(b 210
(b 82
(b 164
(b 176
(b 102
(k 0xf3384d73b4872a43663e829c26bbd43852b5495ee316e23eb73b4308632b65838cbeb72c4ed2adc2930d93b4af659ae67867bace134d2d29562294650db3b4a5709ae799bc7720d6f0d)
(b 151
(k 0x87aacdf2948d2ecf52bc4a50e48d31195323090257adcc714a1eab72c4a58f837926b786a5691)
(b 109
(k 0x3d5a6312356b15461124810315b9264b5317a9c6ab4ac8e9a2379269586f24cc714b1f1952b7aa44af)
(k 0x2dc9125c93234a531cbb2bc2c6624ca1a5b865b64b75595ef30975f91a4f96e2055e68a56d7))))
(b 196
(b 181
(k 0x2955266ba48d2f4b106274aac3840f5babcd72040c4e9d2956302319f874956cb5ccaa57af6b781b75363d6f232c4a53d5229d)
(k 0x735493e6bb641959240afce304b4914ec55262ecaf2acbd7abec244654998e4b9ea5f9364084ea4abd1a5565295f05))
(b 182
(b 126
(k 0x2fc8f4941b2f59e9c6a9156162ef749c64151d4b51538d35495529309aa950d7a9620a971bd51a2fd32364e316e49c3556e1)
(b 96
(k 0x68a84934152531c152933bd316c849ba4812957e24a8ed9cdb2952370bd53f2ce282eb384ef14596a62fb4fed6282ebad8e93ecd3476870d)
(b 206
(k 0x2de8ae1585292049d0bd7d9de4e9966d82a59e557582a53ab12bcb9a7691addc30d)
(k 0x5eafc3ad6e679a65ec34062af5b8f263b847da1a6297e691c217e92a6b517a9c6969b6639d6778b12bcab11e709364095e4cade1a55))))
(b 184
(k 0x411252304d1b70a3492e2480c60a935591a4097a4e816f2386aacbf35c812ad4c0c49d35d42718a95545593b23204c52f61b3f0499260ac9)
(b 190
(k 0x15e0816ca4622499c2f5070b7d2d48c5f87d92eb72f5c26999e5dbd5220ca4fbd4b76495efd4fc0b79aa8291c2b4a2a52d64a7e0ef9f9c29159e470d)
(b 181
(k 0xc70cf2dd9232962992fd672f4679926c9165e9a63caacc51ea6993e58867d84c5385293956e3a4f55049b314e152a442aca9a998a24c1279137adcc548a74af)
(k 0x4956e50d310a97a9b6989decf3b60a90a2b534442de4a988a1a7a93584bf4c60ac94fd67)))))))
(b 184
(b 165
(b 126
(k 0x5d93240957531364f90255952492344154a5d956791fb23)
(b 176
(k 0x5de14654c97255d4c07696d2ecb55962619764f97e40912492344ba82709ce6b98679)
(b 136
(k 0x1bea12fcb946450aeceb4fccd0654e89db7ceb3854265976b70499252e8a9caab)
(b 76
(k 0x76c8c6546cc34fc32d2e629253327e79)
(k 0x2ac92142fd30c9b48c142b77e9f6469874b0627e8938518ac287a136a122cc3188932e4931ba98f22dcab08cb0df6a19f9049d05fa84993649a152b725cc35589b2849938c2de466fc367e55)))))
(b 171
(b 120
(k 0x6f9965f9ae71a5ca50ed499c22a9aea139c9d)
(b 84
(k 0xd9071a6d4b192ecb10d54e97e6cc146197e589b2559d6699924ec3c50b5c2958a6c838636bb4e9aa5f992e7)
(b 60
(k 0xb118a2dced38d2e739aeab2ec2ed262a97230cb73adaa9d)
(b 204
(k 0x14b0df509566bcfc142999f956552e46150f509566bb552b1c240b245b9aa5c942589266ba569d)
(k 0x16e1424135cda6f862a04d730cab2a8ca39c89264768fe6a9862aa8462264290e4311865896e2aa84813153b53)))))
(b 173
(b 126
(k 0x27d7a812e477a4cab10f40aa42c52e11ae754849b9d56e1)
(k 0x7912428462408921c275add5646d4c152b7269727184693250934709d6aba995433dce6c84bc956776825d564c937531e4c7285c26920a70a326f9ae4689d39cd73ca1f03))
(b 163
(k 0x1c2bd364cf31c2f63676852a5dc35311b55a2a18a472b2742e4b14ea6670b5433d1b549b6639dac9)
(b 161
(k 0xc354d5d0c4b94cce735c27492a9234619ae739e424d9e5f96e548a975834ccd0354cd7659b664849ac44eaa4e3314a12fc558aa64af4659d66293a50addc305)
(k 0x16e1cf1b559767194a4f9024498e490c2adce74c8e75491a5c98f530cb415628c870c3d057185ca75ce79))))))
(b 176
(b 159
(k 0x8dcf4474f554963313444e9968a9ce878cb135232e4c7589a255c345597663c64456626891b1465663ddc2a67a4889170a320f230c34f538c3cc652b619a20078e4c2489950f0d53a8d)
(k 0xe73f446bccaf30c63a6a96bd424686288ed5253154a56236e73d447deaa4a7a98a1a68aa4f20cae73d4e343c32ce176847d8679274617a992959227eaa51b1d))
(b 182
(b 167
(b 159
(k 0xcf2448146473952c91a4e3)
(k 0x13d64cd49157430d1a67c3448d1a9da36a1922e1048cc5c286a32244d58d9a6464e11a4912fcbd63a8418ee19a9f60d55093e5f99254a42c727b1b8e870b9ca14549e93277a628c97ac927676bb))
(b 171
(k 0x545671a52d46d3f2443be3a949a29889d4edc6bb0a16c9d27383caaca13496e4e91d39d1b48b145096e8c9194a48cc6da2648e7465c616ec532cc3294e3344bd2bc4ece12a99248ac61aeb)
(b 163
(k 0x19e7e99b1d11aeb2ed31099d9c917e91d6aa7ea11273b1458688211d70c6ca131ca2c352290a7ec5)
(k 0x18f6770c75314eccf3250d2767093b5db9c8d99216e92a84e331dc21be9b0b7a0a44c94ee1aeb))))
(b 192
(k 0x4ae3aa92ecbf11a7999a2a6c358cb72c479759930d048992a98e96e8c876aa4d1385d7050b7b197634870aa5633350da9a7647592fd)
(k 0x17b54c7697052a62534b2ed225c94257bf52b4ec48848a85532be3a95a76fb))))))
(b 176
(b 102
(b 118
(k 0x41b9c33dce1cf4f20cb73f5531d0e77d9ca79c4c36ef679bfc4656e51a1a659625d9b616e73cc50d44d2b6783cb2cbb22ca92ddc2eb)
(b 94
(k 0x611ce75852918295ecc21c8e324ce13fcb21d6d13851b24d22b11d63b9ea49a3624ce73d522bb)
(b 58
(k 0x126f11267f837b2dd66aac4cd0e74c9ea968246a31d49aec709ca67a526d9a65d9c67f9fa46d0d38d4f7598633c911cdeaa9)
(b 190
(k 0x3fcf10ff1c99a24a4648adca19c6739ca33dea7f9fa48aa446dcebb)
(b 214
(k 0xeb71adcf53fc4984261224790ff6a9565d87abacff2ed961cf134c523454fd1cd5216eeb3b43ad6ee30b775976f5438e4910ff8c9e671854c75192edea99)
(k 0x24c97334ff3acbb0f2418eea90eb86a468ca2699))))))
(b 92
(k 0xb5043bac933fd6a24cff58830b0cff3cccd39d2354a34990f37f9d606167adc79364f335ce754ae491)
(b 192
(k 0xeb3d4a935c933cae4cd3c43ace746c93a78f532d312634f265e28caac1c6b5669767a8b528cb130ca9788df2ac912c4b92a5d68d)
(k 0x2a5ea8c9ce759934f0eb89ae4152cb4b99a61a345486baa4eb39d72788bb28cb935cc3334911fe499ae6f9ceb10c3659ae73819dda6ddedeaa94696e61))))
(b 174
(b 102
(b 136
(k 0x909bdbef3096c55134ad6eeb38cef0de779725898654c6c47d195b956a9854a32b78da56f5)
(k 0xd95cc650d3455312da5838d2db26d830a34f536d2108db7cb59e8dcac2de3e232fb3650d2c479962789ea55a4c296cf95aa48a19e932f4d128ca936d1b08cbce367aaed1a91))
(k 0x9107aaf65674a2a7ea354f033daefb16ab9a1a54a443ad5258b551a5f96e61119b9a3e23e8d33ea603946af4312fc511c46195837de6679ae8d48d2c7e8d26aa56bd92289))
(b 184
(b 102
(k 0x176fd7098a8d2e5210a946972ed0932291a719728dcac70972559de2c4b72e4d7484e5799860cf5ca3275924711e4ab2848d30df6d5)
(b 92
(k 0x48c3b4fd2a9726c9e75312412efb2491ad5079ae5534b9ce9194646b2479)
(b 192
(k 0xa93850d46bb4ef3252117a11a49c35565f96e4c9c264bc44684cbb4384aa8da988d6498efd)
(k 0x1faaba9a66b90695ea3455b2435cc5266a66487eb84cf364ef4acf3324d535d560fb739da619553b0fd34a56bd3ccd53251b4b))))
(b 188
k0
(b 164
(b 192
(b 181
(k 0x54bd432cdebf8913241734d26ab27cc547c990106935b97a5898a91228724cafe2aa742a95255861ac4ab958d2196b134cab489928d)
(k 0xd92fccb2649d15392afe6286ca4cb53b51a1eaa9314a195255a34eb95c14e116a54956779324e8a188b1da9a42fd))
(k 0x26261325154457f09164511a5afe0d786a0a6398a612ac4b55654cf582d2d1a40843915110b1499ea43c145bd2262afe19eb130cf546c353b2b3f54f07dd2cc224d453d5154453a52d9234a571f))
(b 192
(k 0x46bac55a56a19228a81868d8696aed75a32f5048bd51a2d59a2e48d434e175a3264c14bb070b1cf548a4286849a449d2e4eb434892aea60b9a9c7592fd)
(k 0xc5488d26ac141deed469b2709f67abf53b))))))))
k0)⟩,
⟨(b 102
(b 94
(b 196
(b 114
(k 0x1ad263084427dfe591dc4f94a1521b699b65d93455)
(k 0xb65d1844d0711953e658da22af455109709f677882bc4e73fd316794a3ccf13fd961e29306aff1542d46dbeb10d97fa3606aef32d262aa623dd317a8ef5052d43c70cc5c6bb))
(b 188
(k 0x1ab3404554b3ccb8e99ab1294550a33346ac513e2e83bc2a9f269522aacce10e32a879c64e324df6a78b9b9e0639dc2bb)
(k 0x1eb1d3fc4c6a68c9ea769be65c2d0d3c55b43c3ede27b98a1c6bb8596619ab31c649aee0743)))
(b 124
(b 58
(b 109
(k 0x14543c5dade8699e849e68ea0b2b45c1b6d995bfc2ecce679de7a85b1354a6d8cb1b0d97a94a14b0d69867295c234ced3d59e14af5475b737)
(b 111
(k 0x1064da044d9ec1e5364789a3b98c16e3f709a66c99a1f6b7424ff868ff77873b4cc614573c2d966f)
(k 0x739bcf516cf336c3edce7a8e638d26bb046dce8c8fc77379260eed3384c626c8f077788de7d9e6db38437a961a21afb3d52915c46dda78a2e773fd96b7)))
(b 70
(k 0x86b34d33d51b284d932c6ca36418e13d48771aec9fa9e10ef54dd2914ae315cff9587a934a1a18ed38c8718ccb474ff8dadc263433c66ea79fe262152ce3687a560e137adca510d719029b1ec6aad)
(b 46
(k 0x3ec50caa2de630b4251d56cff0549ac73268ae3788eb9c9b3fc9893651bd4ab2b45c3649a699c212b358e63b934791bd4328437952408f31b45c6b4f)
(b 202
(b 66
(k 0xdb2eccb10d69996709317190ead143739ea18dc25d9433c596262f5454fd3b50eb721a71a36859028ea121a6832eccb3d4db33c42a9)
(k 0xd336d0b07411124358c2529b65d95a658ce3ba623784354ab726ce3364cf21a3595a25936a9408223506d8d6568da861b65b9772b32c4265))
(k 0x256409ac54a56611247945cb31ea95a3a67a2e65)))))
(b 70
(b 114
(k 0x7aadcdf2c4e734ccd35c3ed62ad08cab5433849f36cc65d9092dccd438ad34d3f37c9f21d1b868572ec719f6ad46dde93)
(k 0x32d263cbc4cd0ef6692665bfd1b2844c94237c997f9c29893e65adc499060cb9b8d53f50d0f78942ad01adeae339d4337c359fa8e8ca739e68dbbd269883ee36653c4554c895bcce73c596bb))
(b 58
(b 109
(k 0xbb514e11bca7c0cf336c33d035dbd4699767aa6e2255a7904d86a5271a1e434e3384db4166ef11ea569ae5299a659de678b76d9e6ff)
(b 164
(k 0x204bb3840df293fd6e5886f5db2d2b28e668e134c86b6c6da4acb41865965623c9465e84ddfb1938cdb3cd7693)
(k 0xde4cb34b11328d90e11d9ba874f46d268baecbd049c6c8738576318f6568de40a1652a6e790de4199a3d9ee19aef2b4e32dcdb3d4cb49902ff)))
(b 46
(b 114
(k 0xe73fcf52b47a9da6c9de773848da1a5687bb651d2dced3bcdcfb14a699ea709123c813bd44b3849a256d3294ef36c2a8c226b866ea9)
(b 104
(k 0x5b9bc6315c4b)
(k 0x2ed3746c589325b8f64395a40a9e0def36582da1a6d95b2b40d170bb4ddc6779965533d52ff1767f85bc5d5a7185895cad32c35a0a568e2a906f5b976176e32b41541471549566ef1)))
(k 0xd5fe30aa42ee3a548bb5ba64569fe31ea98def13fcbd3dccb2dc6a15a5d9c6f120cb12a417753268220d842651e53337284b3))))))
(b 92
(b 114
(b 46
(k 0xa7a94ad0b77095ab98635cdce82cac38dc2569da39cad779ae2dce3335031ee62b50bf955a60619591e4b955c279a227f9de6d90d40d355cd252a29aa632b7a8378d3514950712d5aa9)
(k 0x34c65109a9a0e4d21484937135c2749aeb50f40d49a81a4e1083d0d54f08656a90f59587093465021328d2a942e6ec5))
(k 0x1959ab53fccb25ca783d5ff2b40ccb42c8aa91e4109419267b56837cb734cd731e622d05d66ab53e65866b9c4c5c21da79b2c4fb8656b715c4c5c21743f3bccb0de2b9e67791e2d95ab58a85))
(b 72
(b 114
(b 202
(k 0x434c50d9529bf0949411d6f9770934dce7ab54e33b4b5086b4dce6d81bc5ad9154657aaa442dce71a0aa39e21558f3c42ddb697a128cd4e6a20a932d49f6fa22e1)
(b 232
(b 196
(k 0xdf21d070e70f4df06d1ae9354651c66b91e3b9ea39cd7338a535d193bd0566852b14a9414f535cd5798ef35ce33d5fe1aeb5069298d6328ee9f21dbe2d)
(b 188
(k 0x405b2819c6929f68698a8f0f56c9cea91c66c9aa739f676a1a6fb5c162df989de629522626fd5e1af3)
(k 0x4644663a86a132f37c3869e21a2d3a4933dd1a719df2720e37d274bc7b2d493a1cba21d2f49d0d16816c9d3146853dc649c9d512dd073d55303)))
(b 196
k0
(b 222
(k 0x8ce3d071da739ea7fd3c1ea43d569e8391a11b4f56d53033c40e781d3cd53845a10f094c4ef384ba425193fd1b530fb98a4ac887aaa60e0d373b54f540e9f1b)
(k 0x26afb51f371b105174ef4664e7a8ca2682e1316bc6eff5306bc76a6a38d54c4c50a537c2a8d8dd6c3b63207ac9552d737d19819aa778df3d4d7525031316bbb6374f)))))
(b 94
(b 109
(k 0xc734c505e676a0acb57c70a4e959eed711d334f357e4e83a8e34e369a91d33e5685b9c7fa5e8d9ceafa8e85c3c53e16adae698a065ce56f5)
(b 113
(k 0xd933ce104ad9b092eee685a36e734c8690a499c28db5c3ccb669b2c10ae74c6a6ada8e1d2ff95a0e879e28584c5fef338636df)
(k 0x79b2ce1114cd14a0c751b2cef39ce33d5e6508e7749260936fa95c239863a8ca132aecd721220c9b31dc23993121dae508e735cef32ccab5)))
(b 119
k0
(b 90
(k 0x98b7c5a879ae7892682906229961e6e7414e162ac44180b542df0a11682eff0e986b351b4f82d334f720c656a99609b2aa0421d629ab854f3fc8f1738dbcd173358ab7)
(k 0x970d740abe4199ab532c40839d9b1b4ac41dcf271eaffb9aa4f1)))))
(b 62
(b 94
(b 182
(k 0x6c98ae1204d71aeada5ea3ad543038dff6737d2f5be56b9a8eada86b11436c9c2b39aa86871bfd2f5ae56a9)
(b 222
(k 0x2a43bccb849be4084154873b3ca998c2cd73c55b0e781a3241d0b54e1278866b9ccb3b4d798cbc3d6168ca42989e743093205be66898a7cb56b99639d31354cf549c31b)
(b 196
(k 0xf3162548f38e94b67415072cc2f59e3cd8a6b8e90b4d7599532f0cb8ed1c3d5b2464f533dae6da0aff)
(k 0x2ce8ea7a33030f5a98e73b503a79c31b05ab5ca9669764c50d40e121f6d73368614b090d74faccb58c98b2f))))
(b 114
(b 202
(b 109
(k 0x52b4cb736cd73d414ae7699de6d9c27a8b441d31529b67aa4a69)
(k 0x5da4cc50e76a88c974a9c346fb5527090b4b521a6f9ea3d96a13ef52d5aad72124386bc2d05424e75a9e235cd939cb74f8872947f3d58a4257d435431e2a1d45253549aa127e9a526e1))
(b 222
(b 70
(k 0x4396b4f093709ae9fa3751176849de131becbdc2465316b92ca1a62849aefb16a2870b3d53f46d267798b25)
(k 0x1e69f3bc7b2d4a90cd85a3656a12e707b27e167fa36d737c24ca90b60662a626ac1d91))
(k 0x3bca9355430e78c898a7ca96b9c23fd6e2d31591056c25ce7a90d50cd527cc5798ad2949f6b97473866a62695b93e6aa3307)))
(b 90
(b 124
(k 0x3cdc27799e87ac453e3695a129b8319ce658b420e6e97975c2236b143d370bf0f9ad0249ab4a1)
(k 0x2652e2eac43d294ad097958cd5ccb725e9e17e8324c9f204999bbfc9b81ae1b419748726e995688a4093e27c81264455bbc406356afc9f2c4871694aa1))
(k 0xb58ec6d074ad090f59596a77a7e2ebfc0a18d9a42b4a985a069e29ea12ed7cf1))))
(b 98
k0
(b 182
(b 94
(k 0x2cad72b1054302c8b5e22a882d746c1aaa458882812124f942709ae1c6cf35d6aa18cb37cf138c1f74378b5c18edf156568db85621ac2d1043d1148da567f9e2a19555215)
(k 0x70afc2948a4fbc45b86a358ae40b1499))
(k 0x3840b551869de70a7c3847eb54943b806628f539c6537c7335cba92a4c1ce3d95c5a3f94a5a8210d526d50211a6a21a82aa3c6b2945aa9))))))),
(b 182
(b 164
(b 192
(b 151
(k 0x10d30c9b35cd131c9f2fcf5122ad31427c5a294834c90d6298eb7086aded64b91a62841c34c52dc71a5c5aaf)
(k 0x15e62c34d1404f705bbd5b6719d6678f56fc9481a568098a0af759de6f3d4db4acc586826abf16a9493315eec3049b8cc7569ea7b8a52acc52be1a6fc24406068691a5fa56579eed7))
(b 198
(b 151
(k 0x5b99ca53449f2647918a4cb7c9a97e8a94a6bbd44c5068494ae3092488f262a5a92ab423522a198ac7)
(k 0x9eab5ae629f6689c73144c2bdc70924ceb084b8d265796e9598a689b675c946199a6ca12928ad68856a7daf01))
(b 196
(k 0xfb57c25d5e15a46abe6a669be7fe040e29f3156e558fb27d4a910a0bac84cd43513441c7abe81)
(b 208
(b 228
(k 0x515c2d935cd1484e31c27ba1b2d45421ac561a02688b7294af122208eaa11e5c335)
(k 0xdf558b48d13570abca524cd706bb7e3a9a8451d5c25688eafc8f4953513e9a932e13145a910a59aa826ba7a92852a649f474d7709e45053557d3e4d52637d8a49))
(k 0x24ddf3d1ae7f9c668cc5153ac546629ec75250d1989ee9287ac950135ed735)))))
(b 159
(b 151
(k 0x12371b0ccb22cc53f4cf2b42bdfa80942d111697a82859be9a840d327942c511bec5a184eddc9144e5644d094b4ef40cf731646b10fd50a26919ee41a563f58ab70a1bf55e5b9ee52a06c7)
(b 124
(k 0x10f2d30d0915661962fb36c95962cf31c67a56344ef849862129996f2350d354be1a09d91bfc6fbf64aad)
(b 133
(k 0xff030a349b4e922b14cca1050cb4834cd9eb731caf095a76129290d4ad454d51352dfead)
(k 0x7db9d01505493bcc94252548481855ab49150646a2941a1ab632e670d10d81a66859fa719fe77a4aada043bc9f32d257fa26122cb334c746cac5b84354a5ba6d86929026393af7))))
(b 169
(b 124
(k 0x7a8d2d91ea6f986bf2c49595658a46e1)
(k 0x1232869aa34a13fc3651a9f1be7189f48d0b70a6a7fac40ff6ca953e4e9c66d9ae68aac30c93419fe509a2b70ef7f8e33d54348c993c92d52ce344c1d5be719de619ea4cd0d42bf))
(b 163
(b 124
(b 111
(k 0x85b64fd3347da4695a528313a6ca66db125859fec71437d9ff2d1fa739b29ea9a63a9709)
(k 0x84a9699a16a1a3ad911d4d946041cb68afb3fd0942db2ab48c42c91425b27da66919c2b107fcad336c99a739c2122b128dbebf))
(k 0x286e10c3469428eb35230cb294af2ad1a568f250c24425267099640a565fc4c27cab2467a0ab46c34bf2be4640867b34246a267b64e331c718a2c258f20d55535b25fa824ec2e56ff))
(b 167
(b 124
(k 0x15a61a4a7133c50e1a70c75593fc92b6cc7086c94a35690d4d54b6cc24245c221cb727cad6c916679ce0cf8493ad95184bb84c31a4e7186db33d7f31)
(k 0x286bf31d254342bcadbb8f263a1a739c60d985cf4e150c241ae6f98a468191a364e3234cf294c72fe56ff))
(k 0x2470d4a4e126670c244cd061973333d4b13356a85131e6120ad9693aaca3a9897e58ccca2a5aac9fa8ea26e11965885150649b3cb1569470962bed03))))))
(b 174
(b 192
(b 110
(k 0x104d51264519e2c9aa48a34c50659b65779879b7cd12fcf7478cb2fc833dd860aef36b9a449841afcd7349ee126832294a1e5722fd8a490f55f83cf0a4138cf56aa1a77abc0eb68b54c5248f29d)
(b 86
(k 0x798f519686bccf13f49d4958a4cab43adaa2285a05a7162abcf7)
(b 230
(b 62
(k 0x4cb0caf081b8d865b9fad53cc25aeb57932ad2fc0b55a4693e4ca44090a7de692ab4bf1699ec5)
(k 0x1d65692e4b2dc9f1de4bb54bf26459096b55d67b9a22ca74729ea758e616e6f3ddae0b4bf34493354cb79a44798ef3acf1394f53f525569b6184af5f99e2b53ac5))
(b 242
(k 0x1a42d34415b0d4899e529622dd5f5c9bcf71e452a066a9228d0df849fa4e8f567b145292258925096b15091bc5a4cc355a1cb0d3d4f7314ef5f843586993159e3cd093bcf53ddaa4d)
(k 0xcd274791a4d53143ccf53f5095689d3f5aa162eb2dd9e7b879a457e0ad628fe48c847a9decf404f7a58f354509434eb1c6f78183dd33033544921285abc9d317324d)))))
(b 196
(b 167
(k 0x2bcab1024889d55986528366c70b3cd255797e63a5cb9057aadb26b98ea58c24ea346197e7999615ad984a167ba4ac5)
(b 197
(k 0x1129152c234c526a743cc2d62abc216833155e6b97e7d3c45791a819eea59e2ab)
(b 137
(k 0x2969740ca8abea5c24f7206cc8fab795657a96e50c257bc50b)
(k 0xf30b152de66c99e41c250331c86a0685a3a92a9614179d450b4950d33cb731ceb3364252caf7883149126ad6245563ebcccd49612df))))
(b 204
(b 197
(b 112
(k 0x21e1ac524c6f404bf3542dd0b316436f08384a1a9aabe8594261525274f352d8a7d041905f6909de155b2758eb615aaab)
(k 0xb95bd4b2acf532cd51f41868d5598a4c816a84995b886e154a4d0f5628c52acf5344aa7b837adcf33bdaa15ac505c2d264fa9d))
(k 0x6da12f314b79c55250a5c866278a4a7bb5c3dc365b68498e6acc5638a9de3bcbf4f5631b30113af735e42274f1614ab5be4af5))
(k 0x495d690b7c90adeb1b0a81a6af513aa7818af3a9912b71d69d3be5a18a39934691248125a72a4281a7426a4275a065fa027ba2a72d3dbf133c44e9f604d56c84fb344ab799ef4b))))
(b 184
(b 82
k0
(b 192
(b 214
(k 0x8d07badd324693a4d2fcc52e43b58a4e877883533549b8525a269e22744d3cd0b234b99098a928b12249d2e5fb6f1aa2fccb3489a3c882ab)
(k 0x1c33976a94b7454e70c5b1a92a1aa280a5ab7bcc849be7096ef1))
(b 102
(k 0x70bdd03056c25e676b2c3b6de22a063c8366de8183cd8a2d5699f533549adf02498a849562da982485c312ac4d6a88d3ae06e7)
(b 92
(k 0xf34c94215a6f96e348b58b530b97da9e790e716a5e6588a5cc2c49)
(k 0xf74c94280a5e364eb3ec315b25ba96f33b596156508b4212eb1691a50cbd4b0e17b91a6293215b09798935f7383dd4279adc28b85a7a0640ac5330fb84a06769faad52dbe4d)))))
(b 180
(b 214
(b 167
(k 0x15ed52fc2bd2e50b0a739465c8a3364d739d57095bc31e2a519fa719daeb08d3096e4493a5c82dc9b5f5597ef72de5697e224bf489564e857934b731cbf038cc4bf57dbe56c5)
(b 169
(k 0x4a5011d67294a4ea12e74544ccb12749a30912275728197edf0619351a5596e5f97323)
(b 163
(k 0xfd26b0adf2aca54550918a58a66509565298e309725fb9c5bcb146972558615ce2d6297f23)
(k 0xcfc2b34c5384bf40cab09195f25274356a2c298ee7325fa958af32c90a46848515799e8ab0ae781bac37e4a1cf214ad9a50a3a2470132c48e026f996af0df929ce91aacb98498aed))))
(b 159
(k 0x50934df3d4c50e181a12b1c8c2b5ea7d9a2629aa708c35de06af)
(k 0x39e8ae50c295b2538d2b73c24d70ad6ba0627adf40446b9e1270bb52304b5793e498ab4697230d3b384e742458d0d619c663a1238f0a8acc58af5)))
(b 176
(b 214
(b 192
(k 0x3b4cd04d5f82dd224d4c91a1355e5cabef139c3f5721265cbc56e46bdc1c2b9808668d662172357ba2a9584ca94b72b52b26bac6b9d63c8af2fc93788bf235eeab)
(k 0x6fbdcaf92a42999d68495f95bcc04957aae1296a2a739d6b98c244b0a66cbc162e77586ac29ea7b97e5c89114479275571d))
(k 0x3acdf3d4e748c588ab184af849ea918f312c21aa561b852b205d68d2be17ef52e455a4d2b918929bc558c241b849348d2b2055ef1))
(b 181
k0
(b 192
(k 0x2ac9af709aab53249876e155e58956468ab5c80dead26a649f2c48d1dab09eaaf0415bae424d5aaba7c044c95e6886bb466262a565c8294c34ce14c52bc56aacef2e69f09)
(k 0x1575f26c25150fa1b2f51f5852c4ad2e602af8ab18455a62958ad3e882af84cbcfd))))))))⟩⟩⟩,
⟨⟨⟨(b 76
(b 208
(b 226
(k 0x3664e76ca53512954a8279c35013ec1cd3735c9738cfb0c5739d485282c13c86ba35373057b131b2899f6628362497b0f)
(k 0xe14990e4f92e7d91abd0e1598d70854693670c9cf53ecea119789ee93a26889eab91a6908ca1319ac654544498cbdc2b39b888b8d132152f3ec59a4e9797a42a267db858279))
(b 198
k0
(b 184
(b 120
(k 0x26d7c59abe75075a3a6e879825bd9c06a26a3a71d7d1a5c982938ea0ca5c9be3a982792066e5b9f77b)
(b 84
(b 236
(b 171
k0
(k 0x6c9675f214d738cc1070b7d664a99e5f8bf3bcdf234252e1476beb326932429724d47315f56a53413b494c75834f10a37c252944d1d43dda656b5d7270abe16ad737c296bee126ced5991d3858337))
(k 0x3f41ce770e69e7d8fb3a90b5f49c35d663a8c7cd47528dcf371430f0cf04d55b8f0e69e953ec2d03d3709455216be87862b9d272fcd751cea2bf4f2bf3551d1d3ed8367))
(k 0xb759d7315a54d7d272e4854dc3ecdf3bc95a3a4e39e6ea7acd0f)))
(b 188
(k 0x23a93b02751f6779c2214e15fd072ce635f1de13573b1527a08f56b9812ed2770cdc42894b9cd732cf54ddb218a7970a434f)
(k 0x11170d7d7751d0d31a609be8eace7fa3286a0abb9e43b6be869c2434e130505c6cdcfb43c3bd19385734350f6081a71959b1a4f99e3a9e56708cded2941475c7a14a19bdad81)))))
(b 66
(b 188
k0
(b 226
(b 204
(b 102
(b 124
(k 0x434c30ed42cfd5bb85092ecfb364ef0ad798869dc851d4834c5dacb33c4d9c25d942549de9490d67833c4e8556b9c2b5da3cd0b2ed093ddc2216a96787bc550d475b2f5)
(b 151
(k 0x1eb1525d0b2dd0d3dc4a6129695a1324d89aa48510b869ea42a34345ce226a95b9bea1)
(k 0xe74349b3bc2b50d6f9ae68becf53dc2029912c8d66a2640942688b77bbb44c8de7b9a2152f744cd1434ff2856ed911d5484c9527a976292b4ff21a8d379421eaa14083aaeca92350d3fda2cf)))
(b 122
(b 90
(k 0xde4195ec32fcdb3442dc974c9365795ae132c79996519ea849b6c5)
(k 0x2b48f0b487062b8d2e751b4145ee951e40c354adca33361a4b870b0d01334fb25cf52d5c6991be618ee4ba6e0975b9361703bc552ec57a82ddea9716ec323cbf2d5c63c484a16a90f54bb155a81))
(b 82
(b 104
(k 0x8083fa6e5b2c541315c27d91e5dadd093bc778849cca9679d211e33a52b770b9c5d8d933cc52fd864b9f685862b850d39cfb2fccf5bbd45898677a028697a7b99a639ce47a12df)
(k 0x89b84cb0b5154dadc8d10d67986658cf25cf509a709e2bb3356e6fa64bd19e4091a1c299718ee2dc8d25cc52f5eaa91f66f9866684bb14df7688a96ec530c8d2a527435093c5c2af))
(b 112
(k 0x143093c4ff25ccd12e7099a37861a84cd3856e30ccb31ccd424f3344db10d7aa2ae139d8a851b4434814d90b314c3768c530dc28d)
(b 94
(k 0x25dc267ad425dae65ac46b9eaa918e1feb531dae28dea6290a508a928cb52f5ce20dbe61)
(k 0x15a5f92e2d204870ad73850b0ce15b9ea409969904d92eb76298433d6a658a90a95b9be41a04cb26a546d))))))
(b 180
(b 202
(k 0xe15b9ea6fa84af18a4258144d0257b04ff1b66f9de849a20975095ac52bdc267a14709a2384ed32cef8995e7f898a26e133d8a9d)
(b 194
(k 0x57cc5234c137ca12bc54a1a9097e18ac12855a0af5be249a9bea15acad7099ee7)
(k 0x21acd46842abc8d0ada2a758a1828510a9d37e2618a8537c699ea6f95937cf52a5c27507570abc344c5739ee7a8a92bdc26fa754343)))
(b 184
(b 202
(k 0x4d4b75fa84c12b4e32241bea13ca14c50b76295238d7a77a74ff)
(b 210
(k 0x5ea55ae8798281284e70a97f8625e91a5098a9d)
(k 0x38d352b4892842f4a1af88d05c8507573a84adcaca4a08ea96a1e6f84eb9d2d234cb136520859ad14f3504bd13ae3075275ce4c91a65ca6be60d0cff)))
(k 0x2e6750d737ccf8eab6b5a1b272bc475825793230cd7304df2bd0a70cdc738992849d4d4f19b95e0a36294254cdcdf51d413c61a809f605db8cf550a1a7de8c7d892b5bc61e79d0d07))))
(b 202
(b 102
(b 161
(k 0x1a232cec2b4cb9d9a259c4c1be7677ad68cbc432ccf444c39dad6c5)
(k 0xf14ec6d98a7a9be719a30d42c2a4de7f9a271a0a4ba32408a97886162b3c1df132a676a185bc35e2598e34ece744c6162a32d9))
(b 114
(k 0x3148b23c9b05baa4c589a24af0d925cd35491e75)
(b 90
(k 0x204d725ce906bb0cdf32d32b123c0b582a31fe62a1278ab430d8a78a12af)
(k 0x619eb3b2b4af3c4c51324ba265698a21aad0f562b64b730d528102dd86e34c98a25cc55797a0c34c92e849df3b44d0b2f4cf549d465))))
(b 204
(b 82
(k 0xe76799657a14a9196c72ecef0315d986579aee337c1daaf8385bc1d0b455524ebd416ecf4c93a599de10765b9cf554a830d)
(b 178
(k 0x54a34ad2142dd0a9921a4a90a610ed4291aaf)
(k 0x86b0557086bcd825993221aff4e97415a18a43273d5821deff3d53a26e45130a9b9838d62cf6b9be3d501434d13dcef36433ee6e737cc221a4d3fc59344c54e8c526d5e8d)))
(k 0x86dcd2f6457f08d41ec63bd5f38d0d939d24ead6abc2cff32a60836652772b6bf130bd938549e5825793b43)))))
(b 90
(b 180
(k 0xe1344c125ca307acd4ea73982bf32cad04bbfced9d8e33bd9a469c2af)
(b 204
(k 0x234ea4b99a172d767a94a32841cf374c906ad04d2e5e21d52e30899204709d54266adc4b95a19a875ba1251b042fde27f91a4192e6688492e50bf466adc0b61a835684b66b0d425273cdc2af)
(k 0x26f354755b57d4f3fd0f05f9cf372e50f102c13c8925bc4caf087a52a13eccdb59e689861a6f1335c4cc3c9ab04f343)))
(b 94
(b 131
(k 0xb90f52e4eaaf9fe44e1e859e49daf4858b5284b932cff1a65197a5d9fef517adf9da1e61)
(k 0x42caf28d0f0cd30e76612f43a8c218a7495e4b8ea61ced134d97afb2860c54d984752a4972f67615e6139ccb85bb4a3869a2c7937cbd052b4cf26f95e798a95e9d676294af37c9785a1ee1))
(b 82
(b 104
(b 204
(k 0x9318ade6a3f8f32d2f42fe6a6792e5b98a33da6f53342fcce698f233cbf5e85fb3d9ae71353a57e409f66785fb0c89adc9770a12df)
(k 0x16f373ec34e6e18c4c1870f9a92e5e96e7dd0c30f1e5b99a1c3351cc871fc9734e870b))
(k 0x2fcb726cc32767944c6d0e669952479163d52eb91767894a18654b8cf27d8e64ba6409ac5859e21885b9f69b25c30d9a6292eed0e34b98636afc2dc8b6297611562bd4b94bb8676af))
(k 0x4ec4909dbc50b7e9b43c89a992dc2b46d24856b14c32952726cf28104b9066b97e869b4a90c25b89a5ea86769ba264c8c533d1d44c610ad39c8a62a3a7a9be4bcdd271b66b9465fb04f2b9)))))),
(b 136
(b 167
(b 137
(b 188
(k 0x2dc988a7a148d1ce3295a7ca92d40e646c653e5488d498ba4656a9115f2769eab)
(k 0xfd49416cb71ad6a232932dc8b4f9ee54845c8c8ccacf74750b3ec4f53e49a325b96b1f2fd444f96a929269ea3309))
(b 141
(k 0xf7074652ac1ad224c56e809014fa74f31ee8ca5a8d90e236694fb0c4f96e559ee2ac911e50b27d4aa91568c855cad3b48d1b47d2709)
(k 0x3f40d29392a62809237badd054244e8ce529fa4d824d432503ba1cc29d23d6e84b4c5593a2ca4a8c824e6f0b3ac9d619fa126855b922e3)))
(b 165
(b 188
(k 0x42b0cb73ec613ad053bc4653fc289a53d912de46589f624d8b2c6be95b7c7e9d65b93e09fc8962df344ef57cc25589f3acef2b4fb235229d)
(b 192
(k 0x465771535d2d0b76b9626c99a4e92668c844e9ae0856b95ead30cdfc297709)
(k 0x3ca7e9d2dc0fb3f4b55e5b85bb0d2d3edae4649f25cab080c84834eaddbf3b1be5785ba45194fc9f4ea0a1be30a76132b)))
(b 137
k0
(b 159
(b 102
(k 0x2dcdf3dcfd2a421e3254a467b9fa1fa871ed215bb4c4fe326fa0a41a12b19fa42d153f646898a7984912342ae4543c652b8db344192384a7ed1)
(k 0x856190e54b34b53dc48d864b4a97ea4247a5625ad14654f4aca9414e384abc21dfa90a365498646cfd1a4652aca969adc4b50e92946b084ad0b0d3f612df))
(b 133
k0
(b 163
(b 147
(k 0x27d2130ea293b651d434f7236a7a6e3293b46ccd4dc834ea4efd)
(k 0x12709828d647a4657936d32eca5041c6493416124d8d68d884c64913f53acd050abe121fb192ad3a4fa4247923274871a47b27c7323d4ad9))
(k 0x9d)))))))
(b 141
(b 167
(b 109
(b 196
(k 0x2de5ba168919c950954e8d29f0896d92e5293e46a4453cd2208ca4893aab)
(k 0x85b5ca52dc8aa1625d3e262895b9bc23691bbd568fa165ba4c9ba2291a3a26f5129616f712255d3742d1255891a377f27677d9cf730a59d3a9195f1f13b6db0a84cdcfac5))
(b 103
(b 196
(k 0x30c691cc6523cf336d1b25410eb7a894a8d92a9d08ca625f47ea24c52a7ba36d7)
(k 0xef194e9845d1950b3148d1640635bc54933dd3a23e5d6b9d2913cc35e024aa360959ea32d746e3e6d9ee9b9f48d9e69196e308a9c6c232974ac7cf76b9d269))
(b 97
(k 0x42d2108fb14fa5b8ab47e5648a365cc041f6768da6e2f67d46d4b104918f97213b4747c4195c642b53a1572342dd28d91f48c62a6b3b244559233718a489572b8486b4ac6731c6959d86ef)
(k 0x12bc8c641af538c9ee4ac2c77a327ba564e9fa590f67badc13a74cac598c9fa7b9ae12ad73a4875bae4ab24425aef404b71ed3a146ef849ee1317b98c275ee969c6aaa36871ed86639e6c5))))
(b 163
(b 147
(k 0xfd194f323ca52c4c3274ab244242b155880ac64e4e98663a322b4db3cc9d23dfa930c38d9d258a7c4851b4b93a78a5a2451b4acdb4fc7d4051e2c586c5)
(b 112
(k 0x1277ed4c3f4c549d1a2ea7e2a9124a862c24fd3ec8c3a58e7e93f1f52b8493f191267e8a523d2b24cce4d824cfa42a568f224a926d8a4ecc3294f3464185d279cad072d)
(b 107
(k 0x257094d4e92ac46a6a1cc9d4f84f2a497489562a6172306f849d29f9c62bb0916584987214fcdb498f32753f19)
(k 0x93a569bc24fd084cace92c5a67e884b14fd47884b1cad34db693011f2355c5b534ad8a559223f49327d21426329d))))
(b 165
(b 171
(k 0x13f313dd254352d35c27e2a7ea5a95a4319)
(b 99
(k 0x1314149d294af0936da025793f231214993e45501989eedf09fb7d3e5784faed7249a0319)
(k 0x262a546446d3e7ea3262b7c262a582861c05ae4f84995ead27e322ce89acb4b46c24f09b593ea5cadbe851cca9)))
(b 158
(k 0x119344af59c9343415f312e4c38ca2227ca941490c8c2e67e95c65a6f7216579a24fa9627f3b09396cae32fb0fd425269ea620deaf3f49f2ae1a2630927d0d4b45ba1e32df)
(b 187
k0
(b 169
k0
(b 137
(k 0x95c9c84a02934f484aa427a3f4ae029f)
(k 0x34c973f421d7611ec5619532d0937d93e548c3494c547d2b809a2b72945496e12543b6d265794b05031612872bc9f80884aaa8fa4c212932c4c24b96e7da1e4adf))))))))
(b 171
(b 137
(b 115
(k 0x1253dc9da568d967a5a1227e7d52d1b4aca3550898c9ee92ae44190b3f4fa5596e3485b52d228dcc5130a5bf4faa9a165b9ca0b5231f)
(k 0x2cf0b2dd1f3dc958fd26cde295eeb92448c94a86a3e4b9cad111941a165588c9a52b2744ec351f2255a435354653b3f4465e31f52cab3e8ad59d0b51d4b46d1f25d2293))
(b 147
(k 0x275de86a7a49862926ef5896afd12d26e7689a628fa1a958d27badc2e5de579ee4691b464b109158a132b4f84fcfc30cad1909d95a447d43526f3)
(b 167
(k 0x43adcd34ac7e927194f426cbb425c6b527d31)
(k 0x859d6629465a94a4db8cd30eb3a4fad1049c05b67b9a23dc4c5cad147d2b2acc34396ab70b77b85bbc5b67989326d4548443c55c62ed3f454db2428a9b69fa74fd47da319))))
(b 181
(b 96
(b 192
(k 0x13a9f2a4ef424ad344d715d3cd6e1455ba7dae56b9418af14e852bacef54830d950530a4ea6ab09263badde692a12db0c235c8d3150a8e88f5ba4adf)
(b 202
(k 0x152cd1524ebace3424d7049c15b675ac672a12395aef1)
(k 0x12b0469262ec9d1935ea60936f9aee94fce536d191be32849b7dd32bb9984749526ba1618adf36e568fa243bea68fac6b3a8e36d1935c62b7e569d)))
(b 111
(b 112
(k 0x9f9f48c9e2799be72cece90c54fdde6b9be74c8ceb1e2629e6759d22d68593cac165fa6393e419d218f093451937cc338dd66b9cb53074b35d70b)
(k 0x62a0aa53948c89a4fb5ceb37c215de829ca13ef33a5ae7e84993e62a15be75c8c7e9e6758f643891bccc33a58a54a241659a829a6718fd28ceb186e33a4e5344f38c827e32f13a4fd6b9be9d))
(b 147
(k 0xb0bcd273bcfd08395a7e89a468ca5a63ba4d3)
(k 0x18a8cb4de2e327c4b5a68c986ef3445b94a256f18298613acd2dcd330d538c9a215ecd294a930c9d34646eb13579a0a9b9127784ae0a8cbc4f33f53adb))))
(b 196
(b 165
(k 0x11931cd7344db3d43e9266892a4e9125495e5ca5c24ed7579de49972a59121ae9f31531344b991a1435d064e9227a952e3)
(b 153
(k 0x629e2af2948935d2742c910424fb2d5794a82bac5aa324293a09db39f56f1a485628a94892af5)
(k 0xb3c04db059d9a63cb55e112c78290a529beeb0af494896396213b054659a6dbbc12e9151525464ab6b9b696a0af5)))
(b 137
(k 0x1010b592a625ca32f53449f38c59e0268a32f3)
(k 0x7ac94b13acef26c93057a1e5a829d2495decd048d0a934ecc72c5de9893e5cbcc4652643a4a79877cb454e4a9dc644b57a0a5cb8c579d6aaa6e8faced1)))))))⟩,
⟨(b 180
(b 102
(b 66
(k 0xed50c8711431686e33fc385cf0d3bccb2a438ce1899de7b95e1ceaf2a48150871b84ad3b4db33cef62d9c38d6618854976e13bcdb3b4df509d42bdc266a3a8499e1c2e73be263b4cf2ed09629ff37)
(b 46
(b 161
(k 0x6dc3513282b938ca10ef89cdc32ca94099a3c9424b9666d96d1922650b7c8c9c26b9c66899675)
(k 0x1193dc166d32ddc26b9522e59e66a8a092b3314af3848156b9c39d667da1a9b8f7315132a49735d097099ee3))
(b 118
(k 0x595990e4db9cef37c9736cf716eed1da73a6ecf1264196e6d92e8ca1a54936e1)
(k 0x10e6fbb41e66ee13eccf2b43c952679c2579312b49b23d8a45077b85661a2b386a621ce498b257acd5a1ce71acd0e679965d))))
(b 122
(k 0xcd2b42058a5996266a125c9354351d24cb943d52d937c19aef6c9be1de8f35c1252a3691240c255ae70f76195a66972282db24ccb252ad2e552ed0c39ba9e6b9f64de12e3)
(b 114
(b 202
(k 0x232e7069b5cef23dced936c1d6326895a6bbb44d926528c2448aa5b9114b95e26b133bced8c9b6e1)
(b 112
(k 0x4b4c20e37dcc4b905573b84f73bced1db4f44a862d15a288c25b8aa95030e330d169ae464467125536c8b25dc275)
(k 0x7695a709ae4c4b919d6b53ccd096549722c892ad738b435e32989ee778aa0d9509e42aa32e127c9322ccd739d4508e13a4ed3dca13bc0ab59709b266b9ceb5f)))
(b 98
(k 0x568e32dcad2ad7c451754f2e415acd2a492a79c2509672aabc75)
(b 118
(k 0x4b8945a79054ab48a8905c2ecda2dd42939fe22abc75)
(b 104
(k 0x6cb9cfb3b4bf05fa5dbe699f6e90af74ad67185fb7ced2bca938cb716b0c155524dce34b85fb7d374658621a5537cf738c675ad6ee1)
(k 0xa9899547ba4e6692e334c338c8b25c7092e55628a2af24c79)))))))
(b 204
(b 82
(b 66
(b 104
(k 0x102af57c9d23cbb33c0c39aa02e35bc3c21a89adcbd708b76797e669dee7043dc2b74c8379c28325d7e4e90edf)
(k 0xb754e24972cc2cd364bb1c9909b73870add326f90e478598c4cf3153b0d1364092e1c29726c8f5799ee3))
(b 46
(b 104
(k 0x30cd338c5298647adccf1c65796e4ec3c275a65d99a2059e7997e1e46266a86a269d2f5c2e709b4f8de5f83cdb29f21ebf7b96758ccac4d3111593a1b7325dc2df)
(k 0x315895cd5f25d0f09b669524098a3c852a1c37cb679a6d665e95b4d4cf5cd890e173adcf30d70c682879dd3b0d1ce4790e4097a4b93525d5ee3))
(b 232
(k 0xe136572f7474e30e396c35010af2ce5ac50992cc9a6697a799726f942b7)
(k 0x9aae438e0286d6d0f0e198888cb4e132c9739e4a1434538cd980a1e2e4a13141c231969beada82af5ad0f86e6c1c335499024c8b0a1f3563c81655425c84d942e732cc143d8b13))))
(b 118
(k 0xa119e792542cdc284a5a16ea16f9966b92a37c2d6798439d8a4c92e4a96ec10b7568df5f9f616e4c8e22d125c2af0b34d53e1270d384f73656e3648e936e736d8a39d732559e9d)
(b 102
(b 46
(k 0x19f4f1132c99eb39529ac355f1134d50d4f881679a21e7135bab42055a778baa799eff28444d0d3be5a3ed3123c791754f73a1e7f942c5)
(k 0x59cad4354f29e0ffc8a0cbb2b4a92285ce1ab32eadc4cb3c1c3453b4b3a8aad3fcdb22856b9cbac5284434ff5ba820ff689027b9c2b733c73b16ce435350ad73b14df1ce7fadcba55))
(k 0x2ea7d5f10293913176bea7a546d05b924552054f4aabd0f1b270870c4d0149881405314243161289b9d5a0b76687a992bc811e440b14b3868b3c9d0d1753153c26dce3cb15c6c1))))
(b 184
(b 84
(b 122
(k 0xf325c1df35568ea9bd050d26e8ca1b1d13a86972fb)
(b 102
(b 46
(k 0x7994367434e3634ff4642caceb9172c695a719527f8e74658a4508ea7cb94190e2e58a172fb57cff8cacc1629f2a61a75)
(k 0x2b4992e4569a243932a3abf192a4115724c90e9b9521c8bacf17226c7fc64a92292ec5))
(b 82
(k 0x19579a3a86b7c86972d70cf8eb9c73b8c499ae549c65c8b96f92c19f1d739c64bc942a5c639ce38ec3c1e62d43d1950a1a7180b57aa12ecb9738932e5aefb)
(k 0xaf9a44669e24ebe1c2d7474df38d113fcc59bacc08cb7db27da24cfca86cc64e73b4bf33e6eb91b50f))))
(b 120
(k 0x2d60d9d372e4451b50f0835c8e259d371b2c6ae467bfd5f2845a26e9732ca92aa742dd424b996384a13ed1d348a525d8d6547992e7090e54841cd4f338c97afa845a75)
(b 102
(k 0xd959a7c932e4751727995aa1abe9b9c6b70a92a8ba3a972cf0ad3fc875988a1b2b35c8aa3ac645c85a1b2e7384ad0d95c96e4538cb2268d93a9373fcaac5)
(k 0x434b92a49f093939c25ba3292bcc4f86709c69499624bbec0ad33acc9f5c8ea2aa24711b416e753495a95))))
(b 208
(b 84
(k 0x9bb9ced33e5296ab24e9e7154d4949c63065e79c34fb57c6f870b8cd79ba5ea7abe4ec4434dee78a22938c1979e7190f15acfb508675e22d4e98a60a5f0f)
(k 0x1d40ef27314ea369194aca49d38c4bc443153a98e050f3ed2f04d599821c29727c933cd3526cea388da8782a8773c4c5455112491938933373ed3a4adac384a125cea2cd3a7da5e8792abd))
(b 232
(b 187
(k 0x1111c27697e2549d2656e57ca43a83acdd9e1d57e7dc743ae043b4fb3a9c28892b5f3cc61e52a09da79dac0b3c892ad7345f67797eff)
(k 0xcf1de7d8274492f56b5bcde52a3c34f337c0ead932cb92be4e4e99f110d74364e5b99e35cff4266f1d07fb1455c8888cc52510d4f9265f98a4c95eafca43ed6e1769d2f59e5fc74eb0f))
(k 0x56d9a70b12308f25ea849949c43455b5b02c89fe9d2cc952e5375ec4353a48413adb94c347919586c766f63)))))),
(b 121
(b 104
(b 147
(k 0x3d6be7cd0d0f21e1177ca7e770aedbd2e61aa70fa19d41712d2fa023e9767a87ca1f434950145ceb6722a76a4a6b976133c39d5574edeb4f030e5a351dca5255eb07)
(k 0xeb2530c7696a719771100df23a9b0dae719b25dc041d4c37e9c666976ef07561a5a30c7522cbb23cfd6c96e638999d54f3bcb51dc8725ac30573aa95c622245d2cb521daef5))
(b 98
(k 0x52bbd0119ac32a4d71da4b906cb0753c88ab0cb541b7c3ab120eacd2bca79d9224ccb525ca947cf22a4b50df4b99a618539d51648cc45a9b45295222cdf4452e6195e9ef5)
(b 90
(k 0x1be5db14b71769d9ea7687a93abc1957665986a72227a8f2969da7ca4ea5)
(b 96
(k 0x176418fadf2a4a523c7738ccb31411eb51dcb137d2e3d5760ae793154a75)
(k 0x30c23ca2619d455174a949c9d9ba1ead720cfaa7a4e25c879ba7920d2714a7a9be41b5cc33a81d5ea9737c8324cef30ccaa731481)))))
(b 112
(b 104
(b 82
(k 0x15c7a129cc6d0c4851545992e2aa3c479064392ec314f1a96f4ed3f5ad4f49c8211ec730c629d)
(k 0x7b4f0f514497082dfa78df83a151f125399526193a7d03b92e9d2ee9e107196196a758e66d1093b99a5d91e779c6759625496a1093da749522c4b1f5a623c7720c0b10a3b8e641c648b1b5865d))
(b 114
(k 0x23cd6f504ea5da26199a7703e92da67a9de5d99a2ca4c53e127a8d67eb8c424ce6698685)
(b 194
(k 0x8f2746b25c18eeb37e8a854251f)
(b 204
(k 0x12f0f22c8f4fc519166f986669f42a5166198e9a99a2aa54646ae8798e3a8fa11541a127ac64769ea97a7a74515064b9ea5da6a848ed3aca52ed9a85)
(k 0x4cc9547c1dd2e5d9061e835bac6d1ea9733412e5730dea3d4a8bb02c20d865d8e71923c6fa2e6191e971ad0b4f1549d)))))
(b 157
(b 119
(k 0x1be43a84a70f94b6923e52d8ca028f29424c7d6994ea90875090a539464995309)
(k 0x1524396eeb4a50907ebac4e8098a1428123cc521d62df01dd02a131c9328c8f2956e24ca5599c64a88aa94fd09d94a32c754b4c49c6f1e4c54e9365194a5384eb1d52cb))
(b 175
(b 104
(b 82
(k 0x25a12da9b7ce3364a548d4bbfc3d070ed5b9624d9b2529762dcc32ecd935ceda1a0f6f0f5426966ea8a2decd96854e5adf38cd33652387d9c36612969da6b86bc3e865dcfd27)
(b 226
(k 0x2ecc32742c47e3592e5d9ec4256e2aad45b9ae528d6289223caa4186b14e96a4b50f544fd42484cfcd955d6e81)
(k 0x10fc894a6ea7e6b9fa7692d4fd3148d250874e8d6408ab0fbfa4e5d0d737cb77aadf07052a759a6c884adcbb2c4b530c4ea95a62a6b5515af1f)))
(b 167
(k 0x2d4cd30c9b0c58badccb364d729cbb0aea75a6769ae6c94eb3aa41fa5738d526c9365b9da2d5aeb3)
(k 0x1a34130c59d669da7ec4c243b53a5997652a150f49c152d37e94a9382a5a69d2d49529cd984b8c669226293a5295234ca54248f25cb55994e5da4edd)))
(b 193
(b 119
(k 0xb892e8ca4c771ecef32ceb364c734437dba63a9c1e526b31b24b9466f9268511935a12639de0573e8e62e8da3ca4c438f64b8e6499d5a609336adc849ec6b22cd92d5bea1)
(b 127
(k 0x13b2929c951e426e8a53a143b5624293a5492add1114b9a64198a459b25b90ac7)
(b 135
(b 104
(k 0x9696ab72a51f30d0721c42446768ed45843cc54996a0e9316a198f68398e619d430efe9aabaa4a126395d3f5095269e25ab13f4b7454f90eac7b3a3e838b7ac4371452d505da57)
(k 0xf23aac4a90937695295314195ba6298e9392320cfd17d521e54f30d629d043a75ba718ea4b89aac459ea6a2a9f093b526b3))
(k 0x141509d49358b7cd731ca29ae6399a689ba54c44e315d719de16e5abf5092552d6f9a28f0974a56e539365199a549865a83b5beb721ca92d54214e4391eb71665b96acd6e9c6eb))))
(b 127
k0
(b 85
(b 211
(b 99
(k 0x48d434ed276243d4eb4e966308b2488aa3cd9c5099236ade1dd2a1eab72ed0b4f085255eb0709d6e9667184aad4c52cdea3d4b52eca749cd3638f52ed0938cef3ad1134c651dd4275)
(b 209
(k 0x1d6c3424ef3443d5b2bb0775b98e1dea15d833a749552a0ed3)
(k 0x152f5444e33bcdf1d6d70f5699de6fa745292a6498642a043b52d31da66f94e6b8d73d52d31ce35a896c34c7619a20a16fc5cc32a50924d7771)))
(b 238
(b 199
(k 0x8bb7cd343ce314a5a99a689767598671cb4d70b328485a98d330dc66fc24142df5b9523654a4a96a5d84292ad93e52ef5)
(b 167
(k 0x13ad337cb5135878a59c9ba84c7c13aa52ba9e3690a8492b2345413aa96996a719be18a9d6196f2d)
(k 0x5065a49a1a6eb7d150a1919769690a719bb09071cb4dd53d3d4d61277a1ad313f8aa7228343564e34356130e5aeb)))
(b 167
(k 0x1ddbe43a0ab730c36542bb057699765b9866ca0aa504b9d5424a94a53ad430db2829aeb3)
(k 0xd9162a09174b57641b7cc7344e335c999be7e9868ba5a778a359ca99c71f4d52d84b4c4ccea619ae8b838ed32d476ce434f93b69eeb))))
(b 67
(b 115
(k 0x3aa5c8b1e4933148116e869ae7a9a271a449ca1e69a0e889fa51a8425dae519a2639c6458ee95)
(b 109
(k 0x1da639aeeb30ca5365092ec09396acca15292d7a8fa38e125d833a758ed3)
(k 0x757a9de61a758a6ca94689ea61852b64d1425a6759aeb307ea8c7731dd6478c5454c72cda671a12b7042a8d4268936488de1a6f53452d31d0e3f4d333526bb)))
(k 0x61a1ca707aa74a37596661adcc71a243902a50914d94e359023e8d131ca34aad419af53596e4e94a8498612ad11ad3123da6a9)))))))))⟩⟩,
⟨⟨(b 226
(b 167
(b 196
(k 0xeb2450b1ae4899e09126d3ebe5793a75871abcd727616970d9819568d0e3859460c3035b9a6459d66795a2b50b4e826afc812b47d1c489274550e55b9ae4e91522a9)
(b 176
(k 0x11d0bf3de62a4a7a7993a244ab2dd49544cf2364b23425471b24f84ba3dfa6796e4e86ca7ccf2dc9149442c96e3265531f)
(b 180
(k 0xa94c45f95a5793b1f3dc6b9de989ee5553ca795291)
(b 192
(k 0x1e6bf4d40aad74696e5f93a35cb71f49154b3cf70efa786f8097e4b86f25d1d38cb7236622dc9f2acf32467a172d72a5eed9)
(k 0x6795680a9e7bc549e8fa929eeaf93b2106cbf6969a93a124696796e33c27dae5493b4b2debe2fd851b226d2c452249d58d231f)))))
(b 137
(k 0x2be8684b6768347c16a57a0cfb0b23491040a75552bd06afcadf691b94488959b2ab246125b97e12b65a5cf74344badd5f2e535909faf32128097e23efd7da7e6161a958b51852b11522f1)
(b 147
(k 0xb7081ade4a15b012bcb76cbc4cf334bf4342049d6c99a5fbbc4d93a56a129299eeb123396066c97ef705ba5d96578de6392624b034846f4355a7b8485ca8a93e972ac8a9eeb0a0d7ef3)
(b 192
(b 165
(k 0x27ce53ac2b5565f84548a942a4916d827c97b0afdca80936b715f6c97e9a96e0d2a948884cadd6cb)
(k 0x84b2cfd38cf705bafdee86a124e95ae533c10654c24a56c97e7b99a569fa57a4a2a4fd33d3aef109679220f78190d25434855b93615b0d4ad255792b07239aa49f32c2448ad13dd3aeb))
(b 127
(k 0x1b27da4a869caf104ed5648a3e85c25b2ef4544556e63a12a5a4aeb2064da428495a11ad93ae5a12eab2451d44d15a597ef3)
(k 0x18502cd4949d10ebaabe4c9724dbac5fbcc7b8cf5250b57dd66ca028e9e6a90e33ece53cde220dde85895c0c84a4a86ab5d6af))))))
(b 210
(b 96
(k 0x7995261206b9840bacf33bcc22dd3b4f2568da067287ac6cf13087aadd3aa5c7c89256b9a9e1df4f494d7449e616eeb1d66595a7aaa53a45)
(b 176
(k 0x11f96a0a95bc42572d575528c8a913ab9a08479371932cdf3f4a9a7baca0a568c86cd3d3a468614c4d93463f6d63cc7ce354bd44c57e4e952499a29ea1a27cb74148927656f3)
(b 196
(k 0x15f23215ecb2b5e65fa0a7196e6795f2bdd7211e69f9ae15afb2fca963caf96a0a8db944855e5e8c2408558e4af4ebc411aa58f5730d97a2053a4499e308b9236bef5)
(k 0x8cdfc6908f926962693a4495f5324a759526b8bf44de73f))))
(b 218
(b 190
(k 0x1eabf30d7d235ec33d21394afa996b78a4613ed92b42493acf7a9f47a8a53ece52a4509526bbd4c2196f12a53a44a442324eb94fb7882fe3b4f4145bc941cdb21ce0a44a4a63aa5eb03)
(b 214
(b 176
(k 0x1e7253acf72bc13af585ae68daf678913190f579a328e86fbcce392a2a26af537cd3395214c5ef23)
(k 0x26a559ee7599f2303cb6472308ab2e53a578d25fcfc23279afceb1529d8da161b2ef3ccf14d427db2f50f35697e65c864691))
(b 238
(b 192
(k 0x4957c7d242779b23293a7b92d0f61b5316e196b72fcba5a9529110d2a531759ca7a832e1b352755f7991b03)
(k 0x5c8f31753a579ea03d5785cfb3b05b956a6152ef35c2457ef330a061d6d105ca92e53b1b))
(b 232
(k 0xe53ed033ac05d7dc65ae8ea4af13bc7591a5c86b972617a93a77c6c1551a869ca778f19f9224e827572eb0db92bd4df3960723)
(k 0x464f140c893ad0b46d3b2bc33e7681a3467af63484653a5535cf79f84ec6606b9)))))
(b 196
(b 167
(k 0x2de96a9184eb2240c2a9a5b3c2bca234aac9d13a5e91a19f4f2e48d40cc35f0185b34f5493a75a4454a126b91a06154b64bf35d5f0b)
(b 137
(k 0x837dcd5012ac9142ccf3dc2be9d7d97e0176c61b41bed5e4895246912e5)
(k 0x1b2ab46ddf4b3c4fb394bf494309d67993a4891224aeb394f73ed6e85856907092dcab40c72c2d5f2d0b7274362bcab57ea61d75f54cc2204892752305)))
(b 176
(k 0x152899ee9293b5342c7ba4a96cfcaf08abad96929ee24af7275136fa1612554c6caf7ad3c57dfa72854d849d0b52a4c25693b5f057afd254b86cabd5f27489245534f7a9a31f)
(b 206
(k 0x5bd7c913ad0b2bc719ae799b27bae48d9b25697e4495e23aef3de9689a174f)
(k 0x9aa9f1b5ec1e285d7d6b8f9f477a167da969a8346c69d2263ea4a447a8494eb3091a9adcc9d07a9ae6cdccc24693b312e41decf48abe4ed3e3619f4b898df3949a872f50912055a5ca74892be3f53))))))),
(b 194
(b 179
(b 202
(k 0x1b2ef2d4292a50d14ad10a2308ca4cc2d1bcd13c856b9cd11bc9348d6c779c69703a92573c8ab699a76276adbd86ca8c75414e3336d719)
(b 216
(k 0x23285056ad7914a97459194a10b437d226b9526696a689cf1f0694982ea4c2eab4d148856b64351dd255095e51873a4d0b4f093529864f8524ba4a8c99a509c675)
(b 153
(k 0x51b5ca130c8521c8f25c379a2869eeada32a50b248a4c2950e4992e75)
(k 0x34ccc910b4512bc59093aea149dae6a7a668fa8456dee8f92673ca44bf223223aa149f614a19da3e1269f0ea49a1495246b70d))))
(b 137
(k 0x16149c34b54751530d110c38696af738ce742d05067529523e56a4f87ba94eb01)
(b 123
(k 0x1259090658bbd153ace30f93a8439d5423495a71c042bc855094a498a22c8ca308d21be8324c37ea6f91bf2d3a9c6f7)
(b 109
(k 0x1a2eb09571926d3)
(k 0x1197e9eed32ed110ad39ceb66a0a889b28087ca8495434908e6932b5a612afd6f9c725073b7cd97ca2237d0b445217ba3a759c686a02143413bcf72ec5b05d3dab50d2d4e3083255be5da4dfa8f)))))
(b 180
(b 179
(b 202
(k 0x3bcd163ced46425dde39ce38c95268dec335ce549ae68be42edce77850926cd34425b8e333f)
(b 214
(k 0x2b523590f4a91fcf50ee56a323fa52790baac87a328fea10e7569262b5b268a142b42f6e756d159a7a8515cead3d4976c826ab48568a542b52a2324d216f6464519f919495354c4ef0ad92a170ae3)
(k 0xc250861a76a6b5dec0eaf7284972627ba7a7d3bcad99a3e48c0b2851f12549a467a9c68f9370b6707561497166a627a6895b454a4e325ececda321cf292b45699ae38fcfcf9)))
(b 167
(k 0x48a5a575496e61bdcbb3b411ea57b9236193e9a898a44795495ad90b530dee9895a4e93e9aa3ed7)
(b 161
(k 0x2d43b99a4396aeb24ce3364043a850719669d68893ac3)
(b 170
(k 0xf792a6282a1a7eb4cad444d1364a930c24b454659a6c95a47bbcd7)
(k 0x21c93254a969bdc126d32959a5dbbcd721a719867b9ce5d96e54bac0a561b35de232cd405c6829016bc8421d4256869bbceb27cd12ed2da296a16aeb34c13a8366bbce3359aefd)))))
(b 192
(b 179
(b 206
(k 0x1d5371a26c9626ba4486a8a9bcd456a1aeb075c0a9e21a7524ee6c2a3f19)
(b 242
(k 0x1d68cd74165fa73aa22334f489d75347c244851a495a788c9de572ed2d4bc76c7d2654d14465b26bbd434dfa979d70d)
(b 200
(k 0x1674f8ca750691d68b9913e498ea68a321e9f495)
(k 0x869e4854f9349d1373a8b275995350eb24926839fa578499a29f25ca32c9f4950fd6c96224dae699525a856934eb255a2911267e8950847d348821e86bd3c9341cf729ed1489d63ad2d19))))
(b 173
(k 0x12a79bd5454a4c0ace83a3ea792b330d77aa529b90a8692637cefa2877cc5e763069a16328f8f77a9d686e1410756c06627b9d6a28ef37e1a498aea1acd36493344bb3b6336f)
(k 0x56c0479afe75b228ca5e9bac683c353f4447588353d1912675cfd677ba6f15086cc5be758eb8096a49bb42de2a79a1a3ada69aa324c5074d515545b21354050d4fcc4b53ddaef5)))
(b 159
k0
(b 178
(b 204
(k 0x8693e4ab7d010f350a1a56a32fd10d4d5e63ce326c8f335cdf465fb0909f8c88ca850d55c956f9b268a8a7da02ed0755b9fa69884c64b727db25483cd3f311d5aef5)
(k 0x1317a92113eed3d4f7425438105d9a7459a984365ea84a22569da798f724c9f2d4ad6fa44a699a888fd466123f5190d77e8f3689526ca33093c9ef33))
(b 169
k0
(b 190
(b 179
(k 0x56a4cdf2c4475ce69856b9da27aa7ce327614aa63e856ac4bb27cd3a2bf43f4d9bd9a221b8556c38dfa7388321db268dee766658f245910df6c9da7393e7e8ad68deea719)
(k 0xb576a330113176bec262d98ea0a699c6f50ad6153a7a9be5a91e49976349422d4a1614bb0df8ea4cca19ad7464df27cbb3e83599ad33ecf537c933452afd))
(k 0x436fe850498bb1942923093ec39cc38ca0a868739b35109f24d9a50923193461337222a790d4dd1998a0a48d0d1d))))))))⟩,
⟨(b 126
(b 147
(k 0x58a14bb334b70f738652bf1e6c7494514fd49682162f73f4c7709d2828bb1c42154a63ac4db79a4c3dd62748932fc9f26cb731cbb79a4ab9)
(b 117
(k 0x24a54b3cf32ec54b94b931c9f1e65c97e4fb6c8c85cc8e029498ea888748ca986a4a26a994049dc352951d1d31e1ee1)
(b 107
(k 0x63ae4b13343dd6b91a0a43541415de679ca75a02a90cd434cf31dde5ca32809ca75ba45ce6a26b0f45511919721e5234461a75a3280b84385ee759b65d90d8ca02f3)
(k 0x18e6c99aef38c25c915897655b84cf00f29b77aa5a66799a71c14f336d19))))
(b 96
(b 107
(b 181
(k 0xd96bd6d4321e4d9ae37a325bdad370e93ce0a65a5a37a325ed4c2eaf3a9ad6719a6b790a70c8d2b)
(k 0xa9bcdc2246e187abe94923484e188a3295bdc2166a91a5279c04485d26b9521535fbddb2798853ce57050f7415522027bca5116b82cee37bc8dc22cf234ade703))
(b 117
(b 181
(k 0x6f94b84cf4151d454e50a9678ee8c9ca933cceb2a72b)
(k 0x495be94a3287c751538ce53acf31b624cdb6798f050df8ea469a90a4da420bd50c753548d2970a570127e6d80eaed264d90a4a89763a5703))
(b 109
(k 0x1de82b4cdb2ece50f7949ca82a2280b5ccf0ef698d279894c34f34152623a5ea530d40d8ecb)
(k 0xdf1be0e16cb5c9343cdb5fa849926c24dfa81a1ebb32c405056fa1a202934367e384d724d0d32e5a10562b7cef32d8eb1))))
(b 176
(b 117
(k 0x1475ad352e48535cf337c8125470a8e6fa4a86a6a7998e42924af0e137e3a75a8271a4a82a6a79984b59e64050d58539b3a329882150f413cc869c64998e5cb86e723)
(k 0x132b12a4ab2bc26d6257821a9991ac4e335d1137dc25d8a52e4af31d52d30af949c64997263ad6504cb2e51937cd73c953405911c269926639b66fbdd199189297))
(b 151
(b 117
(b 181
(k 0x49cd4bd0b436676a3954f31a457c8c50a5a6c9ae8ca475315e3097a79a8f2b)
(b 175
(k 0x85b3ae42d1552b1a49302aa84859dad634d15292329a88eb7c672f53550a52918a535d2536cb3cb50b53)
(k 0xa53cea287a7290a528ebdc1bf1db2a76b7a8ebc8c2bd8bccd5411856b4ed2331d6f4f4f3b3a3efd)))
(b 120
(k 0x71a94df25d1d2352b32c21d8e5492e55)
(b 99
(k 0x1bef343c16315405be579ae88a528ea1ef738c2c5befd)
(k 0x46984af38c1fab16f89d9555e26b0d52a228532c14b531e45a162d726ca137c21562af14538dee2468b1e61a8ca22a52095608d5caa49926cab13f91b3695abcaad3))))
(b 141
(b 196
(k 0x57a033b030ac51a6dd4c95054d4d1abd)
(b 216
(k 0x14adf2dcd71be6d9defd1e66bc34cb062b7cbd8ea46549e701152428cf294d33142de4adb5099612eab284a934825dbebf2a4d132c5b05)
(k 0x20adb32cf33a45498ed706bafcf2691fa80a467986fbdd0148cf32a9c7672026fa4a8e9de7986bc04f3869c73f)))
(b 131
(k 0x2a680a32b732d152951143c256eb48d6e5ec34e315224c5f9564dc94e92c4a91d2a5a985a2f657051515b9a6829be2f4b7809fad7)
(k 0x398fe43b4cb7294f338cd70a57496e8c9fa71976659ae798b74543cd235bc34e33343a64265c1511729254ad354fce935d1143dbebf))))))),
(b 192
(b 181
(b 194
(k 0xa9a86adaa2b1820a153f1de549a291c8914be96e42aa210552bbce537d923bce1414df344fda99d437db270ae40e142a3b8d348b09ee63bbc56dee82ae6e1346a68d)
(b 218
(k 0xdf7a986a19ca77a3f1d0295b32b7a9be769c331087689727abac0fb3515e5b96275946688b6fe4e87298670a4ca928ceb2284fb65720836cb0c913bce53851af7)
(k 0x4241c2f750c91bf90937ce1394eb344ea8fcfc425e6488524758496e61bccb90b77598672bde7e8fe44fd0f56c9da828d97e99a77ac6075a8bd4df3bc90d0d1f8e848914b121d2b1a5d747)))
(b 173
(b 126
(k 0x384930935fceb4727cf72d5272be49d724f96a549eb9115a0d2df499ea27c8919461215271a572989534f)
(b 216
(k 0x4953184a8e8fbb44751f4993e425ee68b6498b22a3a868e9eeb7a4e4257d21291212989de8da78c6c763ee1)
(k 0x644364e1a29eb1f21424dde90837d074525cd73d5c2690ef49805a83a78eaa1d154749dc22628fd152976a4291)))
(b 177
(b 126
(k 0x91529c2a92dd43465270a57b82e10977b4ccd37ce150d471ef273aa329314a41a326fa8eab96e1b3314655b50e4eb9)
(b 216
(k 0x3d54a84bdc34e8698aa27abbcd137cad075cc56a7792668bb428af7419434c52246a3e8e896bdd6e1deb97582c5df3150e4ee1)
(k 0x1311d5432351f0d37b9de56927709d68f9a40d37b9ea8fa4db2131c6ad4d1465da1265491b453dc54bd5c291)))
(b 179
(b 194
(k 0x2c4876c95a70bbc54cb96c9ce0b928e9ea56495ef7)
(b 250
(k 0x364850a976b1cd10c9639b2b92b42e5925490e7095b4f0c777a32364f35ccfd2f47c6c9de769ee1b34f3cce73de5692a3ef5)
(k 0xf7649d42b6f7a985c926f73bd937f0b977cfd2f1b21d6e1a9a7e1b2f52a522232b9244a93bcab225934f2331f)))
(k 0x29e5cc74eb119324e19f9da0b99fc64ef3aca913f949c29698e429eb43ab8e134d533ace53bd2193895a0cc9485851918ccfc106d95ca9290c9e22f72b51f)))))
(b 171
(b 204
(k 0xfa7ad9c6bacf85)
(b 179
(k 0x1cf5337cd93d4c5)
(k 0xa397a691f4d14bc914ad3312d7ea6aa5a8eabd4c4b52299b1ab3a7e95823293cda56b3ac347634b9a58f551c1d5c28b0fda593edf4d4bd1a24f91a3a848dc5267e97262a76a71d)))
(b 167
(k 0x5bc74024697852fc75ae2a31d4ed6e5298e84b85210a9465224f91d3858a9da6a1231d5bbb47e93e98a6a8ca226167695849aa612d9)
(b 173
(k 0x34c21293a593a7795e68b64122b52b5674069699bb48ea76a581f526df274e72268ae14341cf35569ae9da3a70870d14d931cad2bd35435be4252134c12727a5b860b53)
(b 175
(k 0xa2a1262b7c54dca95897a6b5334dcead4ec4b4898eb0a93835f0b1d9da120d78ec9c15a891a64f054bd19a5b8454d5a62a9661a768c96eed)
(k 0x119145a1a6a56a1a63856a52914cc3166277a6a84d4ddb05))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x400020050100100000000000000000000000000000000, 0x4000000000000000000000000004c404004c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40050100100000100000000000000000000000000, 0x40000000000000000000000000005004004c0010040000000000000000000000000000)) ∧
(ClosedState 279 (0x1000000050100100040000000000000000000000000000, 0x40000000000000000000000405444404004c0004000000000000000000000000000000) ∧
ClosedState 279 (0x40050100100040000000000000000000000000000, 0x40000000000000000000000000005004004d0010000000000000000000000000000000))) ∧
((ClosedState 279 (0x40000100050100100000000000400000000000000000000, 0x40000000000000000000000004044404004c0000000000000000000000000000000000) ∧
ClosedState 279 (0x2040040110100000000000000000000000000000000, 0x40000000000000000010010010004004104c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x400200050100100000000000000000000000000000000, 0x4000000000000000000000000004c604004c0000000000000000000000000000000000) ∧
ClosedState 279 (0x400000000000050100100000000000400000000000000000000, 0x40000000000000000000040404044404004c0004040000040000000000000000000000)))) ∧
(((ClosedState 279 (0x50100104000000000000000000000000000000, 0x40000000000000000000000505045404004c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40000000050100100000000000000000000000000000000, 0x40000000000000000000000004047684004c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x400000050100100000000000000000000000000000000, 0x4000000000000000000000000004e604004c0000000000000000000000000000000000) ∧
ClosedState 279 (0x4000050100100000001000400000000000000000000, 0x40000000000000000000000000004404004c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x48050100100000000000000000000000000000000, 0x40000000000000000000000000005004004c0210040100000000000000000000000000) ∧
ClosedState 279 (0x4000000000050100100000004000000000000000000000000, 0x40000000000000000000000404044404004c0004040000040400000000000000000000)) ∧
(ClosedState 279 (0x40000100050100100400000000000000000000000000000, 0x40000000000000000000000004044404004c0000000000000400000000000000000000) ∧
ClosedState 279 (0x100000050100100040000100000000000000000000000, 0x40000000000000000000000404044404004c0004010040000400000000000000000000))))) :=
⟨⟨⟨⟨(b 202
(b 114
(b 109
(b 86
(k 0x25daf111fd414c49f07ea5d0b6bb84af30cdb)
(k 0xe12168ed5d09444498ea4b986848c27395e5b9b61112aded12262b741511425224d10b6b912628ea5b9b61cab7489941b69344465268ee3c92b5ed1b4ccd2ab))
(b 151
(k 0x2ac69bcc4d092227b96a43d551d2468ea8a9da130d12e5a95a5594a57cc48295e589265aa3a4749329484a5c8522dae6183aa4c2ae5a9d8ca851fc919a4911856ed5)
(b 123
(k 0x6f96eb51d47ba12bca7d190b75aa32870df6296e439568cc341267521c838c96e28a89a771947521395094fa22d5)
(k 0x23a6ab7d11394aaa1a8c9aa569cc1f5ce558ca12e652c4d52acad6fc245a8794acd210d4c53edf2d4e53e8931234754b4d5be9f3444ed4284a22b542daad7))))
(b 110
(b 124
(k 0x44666791041b21442caa40cac4948c7d)
(b 104
(k 0x1130a98586f8b4b79d95e5524c709bec0a1651b547d16e91)
(k 0x96cec9148d131be48992790df428854acc91f465154991a4798983acec7932449244a7a7689c8e129712b348923e89d9d4692a9134ed234445564845add2232cf2a9)))
(b 126
(k 0x16e9937c1e5126f8aa3ea12970ad27ca52449a16a893eaae74b3439e125b922a9)
(b 90
(b 124
(k 0x6053b6342bd867d24465a6640cac1310eadc876da228499e21b5b13398a263e95b6f52dbe28d6f2dead1cc9726c7d2bd9717)
(b 104
(k 0x1872f4750b3a42be167d1049102dc9b859d93b5550d0678ee769921c16e999d99d15bd8619d289cecea21d554361648c5c13e88b0d9a89a0a9a8e13356e48a3ad5)
(k 0x992bcd730ca32942c4b752e2e84987130df5888b9450b57837d22971bd215bbdc5882696e07c5cd555c652447d4c9120fb855bce956d234cd2b5ed630a55ecd)))
(b 86
(b 124
(k 0x61a165a984256f9cea10e561a224592e82aa4308932a45561996af097449220ab4585892ad)
(k 0x1132aab4a3194c31d425d6a56a450b1862888bced9a3f906848e656ac6af0621d35f1d4af06c6b8ea578c6762271757cf23091d2a5224ecf70a35a987132b4af47616a1))
(b 96
(k 0x153631636f872aa5775b97e639966523a6d9c2849bea12828b8ca508db32c9741511549d2c5)
(k 0xb72a8e66198a4bcec8912e629e50b184398c325c385d2b7504aa1862ab551725e162dcc23342f635475bec32a4f2a1)))))))
(b 188
(b 192
(b 124
(k 0x32d6e989be84c5cb32344c50a39a1a6595214a1aa6265e154757d6f3a8f32a5173e84fb7cdb4c45bb2ca332a44ab)
(b 114
(k 0x404d527cdf484db1f49113e869531d0df4f9525a9ae72a3243cc46fa6a8c9561bed522e9e22ebf09)
(b 129
(k 0x1e49928c614ec65091a7a76851327d15f8485ab7ca935e9e5b8649d4d59da548096a6b9be618fa8d)
(k 0x2dccb234cf4d4ab39c27dae648ca3e8ea37d5657cab65856a54ab53cc9245522f4df2ad4130c61b251b09))))
(b 82
(b 204
(k 0xbd2cc59b7d192ac1aecd3170abbc5c37c61626b72154252a024aa124c4c3464cd345012956665b5427a9f2fcab2cdbe70a32c9)
(b 222
(k 0x1bea2accc532ca12a41c2d7549425f98a7385ea3479315971d0971ae3eacccd24864cd53132cf295852d532b4c4cb5ec4c4fa3273870cd5314adbe54895af4911e4b13159709)
(b 180
k0
(b 212
(k 0x5bc4c3118a598fa4a91a6111762a6a8c99615265c7419747a2b14e15ba442a4919a9424762e599fa64a32bd)
(k 0x51505506eeb1993330c545d225e89145e1228254a44cb45cbd8ed6c1672b5e9223c9961971d58d3344d31bbdcd95070b5ce737ccb8ea327da2f47)))))
(b 72
(b 124
(k 0x131262a3952bb90a914ed172842dc91134550b4cb30d0a3494b8557c276a16f952739967d)
(b 114
(k 0x424d73f4b716a529ae689ce5b9527e8f44c66a1bf314d51da5a9ea3a4498a128c9866dd7d0b)
(k 0xd70e15b9ce19cbd24596a9065cd696162fd4d5be7384aa34e7afa33091095a9924289f2a5013ccb5424d74a90935ca530ca942d1acd)))
(b 212
(b 96
(k 0x8eaa47745cfb494cb15f8496a8d04fbcdbe73a32b311a428e632952c5)
(k 0x19a4d2f42a47d45f465a996c0828ab4b79d97a9522e8e851354150842d176765ea842f4cf95a768d0872d5be5494a6b84c5e68eb7ce74f8d55baccc5))
(b 222
(b 62
(k 0x91154a14ec251e41bec3819228d0e75898656a26668d5508cb4ad8a851133355a5b865c4d3b5491a50a542dc9261827e62f36f952828851a4792548d4adaeb3)
(k 0xa9324550aaab2dc25e2665b0232ca93c91a50a16953144f9266191a439a2549ceb3))
(k 0x18d06c491967da0a9aa4439f1a5b9933b))))))
(b 181
(b 192
(b 124
(k 0x3955284851b7d86504df4750934d9c5061291061dbc5a32a4a6f8ab849e72b15b488a08b5990b732dbc8c9bf5742c5c6f8933949f619220cb849be61a1461c2c54a12739266fd055a7d)
(b 114
(k 0xa5334b7464d710b6b96e99b94ad15e8c96ec31198e9fadf1d26b9ca70986465636f94b09)
(k 0xdf30cb70b18f4ab84922859927b96ea90a556832b3cdf2dcdb2bec66183eabc791949532430d32859db3427d8667a62549ca709961413ab0cbd0f4913252f1933b17a559221572b4289a64d8e128d)))
(b 204
(b 112
(k 0x84d04cd39ce52dc3861672a232d084bcd5a5b9868e842af6c313e6d9f4953559a88c64469165b81718473134952dc8d6695a1f4955982a9d4b32544ac5c3162e26767859567e9f542df)
(k 0x1572f294e732473add2d32c27d6618662a848d2a4c9c29842e7396fa3265a1273a5a9991d334b722cf30a166a3a64a12df4470a75))
(b 180
(k 0x12b72ab51944499ac6ab99eb3b348cac71d37c6d93d062abe83334e5bef7)
(b 200
(k 0x46445f0ac52f4af16e88a5aa685bb15473260a302cf4640df4299f8130b168331051b15be88bdd2f28257ae630992a69199797b09)
(k 0x225671d4b51f2e65999b2f3dc97ac64495e7b8619beb72bd6623a8b913814149151d8b2b)))))
(b 125
(b 147
(b 124
(k 0x4bcec6f22f2158509212b7c4422f3b509664891291a3ead07d5696a469265196e57b2c4894a51808759a447da593533227129183cd234b4ad1709792c8edf31)
(k 0x1fc10e955aa5ca3294ad2fcaf085c4cce5b84757a933a922a10878ca6a1c2fd2dcb58e9229195e070ded4b20a4c8784824a955ba32b51d48d98acc2233b4c50e095859fd1d444910955bcc56acd))
(b 127
(b 124
(k 0x22246a5cad10b25d12469264d9b24f95e7d194b72125b8f3425595684fc640af4184a3240ab4b125e2e85)
(k 0x2f44ac7d134754a848c2e9121612970fa12a972b4bd4f84aa5e1652c52ceb0942d2348aa4b7))
(b 151
(k 0x2350b2bd1d424932123a93e85b5c2a55ae708598a128ec649d88747531599eeb7)
(b 123
(k 0x8d0aaab53e7bb5c932dc2125aa855e4994a0853e8eacd474972353e5bc64a9)
(k 0x20a8cb342a626489927bb9c4f92e56b5c1ce9f97a6a39e2257a3a12a18d234295297abc2769f25cd121cbd164fa06342a7cb52a52a59b5c910c94a90a48a32599fa62b9d5b091d4b7)))))
(b 209
(b 111
(b 114
(k 0x5a8c55487e89464e11bc62a94631ce9327c0d7314f9a249a3e919128581ca7d52d7089818aa133cdc2c3148cfaaf)
(b 124
(k 0x1530585a241caa985a46af25cfb02ac2d1248b2c24e0a919ce2ce989446da2e68986635792313448e1261a96249f4912dc1cd122886216892a5c5c8165a14ab)
(b 129
(k 0x4fa2481073ced4291885a8499448518f4a1579f44f83462f234c8c65f8988f459e76859455e850b7225023989d9247357884a7c992d4b76b81eabc1ea25112441dd12b71cd5295)
(b 179
(k 0x954f932d70cf4292a8cb2c579aea09ce5047339d234a992a9045d3e4cceca92adaea1)
(k 0x7d2559b065a7c694a93242d2cab03eb5c9a4294a44a842dc9a5091214b4bb2c8939cc910524c9285add2aa9)))))
(b 104
(b 212
(b 96
(k 0x2951939c22edb384ea4a9e6b7)
(b 120
(k 0x9f4b926752cc8d0ea73a3249a2e7d)
(k 0x9ad9c99ace4694f4a9a4650b48498a8f953170a99a9268ca0a739f459d5e5b92a32857a64950b76b9d54124e2e5990126ad724ce133c3aaddaa13f1940541384db33c9739cfb3b)))
(b 204
(k 0x614a512e6196e4fa6a8fa2ed739c217675ed1747dae739843856e09380b0cb725c5bb849f6b9ce751851565a8c830ce64d8b8c311199b5ce16a851ad418b2dc2a668cb0ce13e9ceaf)
(k 0x7dafb5ce71d4bd15218648d8e3e899aa35e9e8bc2d5b1175bae644862a6317444e1829aa3e83aaf53527d1942dae1b72d44541464d5579cf33)))
(b 97
(b 124
(k 0x186e533c8fa7c82a2e3e95279852a44ab2147d91b6c9590a8b86721523294451948d1f522cb)
(b 114
(k 0x27d013648088eb5e32859ca5bb0ca934447519395054ecf30d2549ab235b9a23b94a6bb841d56e7b952db)
(k 0x2dc752f4ab17a4f9226495e5a865a46ab30cb51952f090fb6b96e9a89aa12a5384b791bdc2f4e5244b7658cb8089ab0c971563a8ca4aadd097092d3ddb6a9)))
(b 127
(k 0x15ed9057a46ab84a96972fc0a641b655e45c550f33aa6c675b8fac5)
(b 112
(k 0x3ddaa6ca94b72125f99a809b69731496a028c9c2c30c322c736ba467b92e5b9b2629ce9f)
(k 0x308ea9f385665fb5c55a1217ec3668d1246d5234345aa559d566a5224c5070c8d2e6193e6d84fb84e536cc35986da649f354976684fb6d8ab7))))))
(b 111
(b 230
(b 184
(k 0x45c3d2f52b57ce906ba5cbd24ccb316967d1e4ab0a5e552aaf95697862166d757cf24d42c16e9534b1a9598a1ea2e3884a4c92b45c9932d0a0874bb7ca910b5493243b5c31672a5b2cfb23)
(k 0x91a5a54af14b8b8c5266468509f4a95e629232bc2469605a2bb7ccb91902c52850a5581adbe3fa7ca521ca94941ae1b1250aaf3ed6731))
(b 114
(k 0x152d737c874c4a5126989ae8fa5a82ae65295273934465f64998a4895285a24277333e8aa85a5e8ca06af)
(b 124
(k 0x9142d3b0949303987aa19dabcab03da26624983ba1cdf4ad5e829ce244252bc618e68926d9685)
(b 129
(k 0x276d742d427d3248509dd2c872a52ab7244a51922a92a48a1642a2410f1742a56859022e8a5c240e6318bcecfaaf)
(k 0x952967d2f4ab42c890579552a1fa7da82afa5ed73e92255c2457c7aa08e64d5414a99282a16a9)))))
(b 212
(b 96
(k 0x11d45ce13cd050bf7990e709263ea2edf)
(b 120
(k 0x5b9a43b171043d0b45d2cc8d1548b9263aa0a2b8fe739527d)
(b 204
(k 0xa997ace55026b3632328ea678655bb54255ae579864994a6fc5c19b196b9ca709b627d19315be679ce7d)
(k 0x57a147d09f8b92a468facd049c65aab31314292ab71ae2e8af1546b9865f99ed54291219ad72a4bf232c30c384a62af3e8c425ed798952829e68f8ea476ce4753159cfa464753dcc537e2e61))))
(b 204
(k 0xe72dd2d4641f51a611ae23ac32fcb76fa8288a32750df3e83a4ab39bda135f45ccc90220956254852adaa0e71937d2d8b8c30cd888fe5f88b4b586549c33336cfaaf)
(b 200
(k 0x3ee05192dd0b084985414c5ae739312243361684a62752adbe1318bbdd135be14444fa9a96ea3a5f73085849562a88528c7330ca92dcd52cc360fb3145cc32dcc23de16af)
(k 0x66b567273d3d2f0d5afa168b96e3a97b1351d5b)))))))))),
(b 82
(b 136
(b 180
(b 119
(k 0x109405254c410eef669a64996e5f89fc25cf1941c5f9b23996e7391723c73698971cc554259a33586f7)
(b 123
(k 0xf70f45744410a41afcb64990e7588cb6612df06243a1298826128ae2d962097012fc9f1eb343dd6e259de439269d)
(b 121
(k 0xf52940eef7408e67a8ca2c5ae92b7c8f)
(k 0x9b0575293acd27c8f0d94ba0209b66a04934c417d3af727d076f83dce68120c7f27c932449769ac41178abdc7b24da64f9da719b26b9ea434e724c2ba2eb0a86b591e6ba5af727c2fc95beb7))))
(b 204
(b 178
(k 0x1be973ccbb099a1e5b6f9e6b731c851e42ddee63a12d31a612d4261f611e5be47519405da749e6cd)
(b 182
(b 169
(k 0xf2972128b9d247b348135c3791e7a94a5d9a6b71738ca8618e5566afec31435885f0d4312956e9d)
(k 0x50ce70df8e9b2739c666cc44e986409be69c345d9865bc0425d024e9865b95e6397f3d074b4d768b93a61866abe1319))
(b 186
(k 0x936f9d6fd45531040b36a29fc046460249a3309061a94fd4b6de4aa2a1215b9fb6f666ce93a7e849be485353f509bfa86f7)
(k 0xef464bf484973acbb434c30cd74902679ce719b26b8cd155870119a5d8fe5789eac52e428b9c65254353d2046f24d8709))))
(b 216
(b 194
(k 0x40b0ceb2ed1908f1dd6e55424350df5f8d2912143bd2680a4a404c8b0cdf7b8bb334b720284b0e3231)
(k 0x8c8c5311014097633d192ee1249a4a7d93d465d617e6d0588f4527cadc350e42dca514a74851be91176c89fa8c8c5ef17))
(b 200
(k 0x119a89f7894fd0945c7bc1ceb24e7ba329ba136b09f669ee839f643d7e638cd3dd193acdf1ccfb45d0725cf35d93a79)
(k 0x84cf5273dd3f24eb3c5d3719b073cc3dd0f92a12838f78b9e64ea443a5175898e24ee91ef173cd764e82ee1e7c962f747451dd26fc9ceb4898743)))))
(b 121
(b 169
(b 186
(k 0x1436cbed1111949cbd90a22c3133b0a7e7ca6e58531454b1a9a4e9a8a8bb53f2ed3349e86df26e3348730cbda99faa5a4e9a83eaf491414851e686db)
(b 96
(k 0x1d2939f3434dd3f2870b52d07)
(b 216
(k 0xab374fd190c38a9be5e8d26da0a186db2ecdf2a8c3271f53303e8c5862a90a93a4a9a96f0b)
(k 0x77b5c9ce90f2a586141c7943e666913385a768797a7d081105437ca1e5e8d23ea0e74a963ed0f4d50b99d9c465439385cd873b2dcbd52cfb4453550e1e6d82aa5c834c4411b4792de173f))))
(b 129
(b 163
(k 0x11506734ac2fd4450543d0b154a98fa2a8a679a044fd02619e719)
(k 0x4660eed2ece71194f51f7ea0a54986839da8ba22cf08acc52186a2273b7c989f20fa8113398a0e9ba4f17829be262cf19c43a3f194f5fadb))
(b 189
(b 96
(k 0x83b7c19e658fa2e83d2cef4641d2f58f9b685a7e7da1f431ea6d9f624c6f6f99e738df839df1b)
(b 120
(k 0x8bc9c30d0647a624b93e7a9df4b4fc63686b9a7f1b58c3ecd28c86f4648f2a849b3d191bcfb33)
(k 0x11708136caa8f9ce7991e4fadc691f4611e483883b7ccf9da8677a328f8a1b7d1f4ccf21bf674fd1785a5c8da6683a2e8c962a190719cdf45c9fbccf51f6760ce5b85a3ec3)))
(k 0x2327a9e68ba227da0e20f3133d2e71aecc3))))
(b 96
(b 109
(k 0xde5569c344c576d93b5071b6cf)
(k 0x3cc3ce3a7b9d26cadd091be9ea2e7bac4d71457398e799ae0fe4fa02df33cf709fa292e83c25626d9a60f38db7cf734ccf36d275b82763afb1e67bc5d273a57693))
(b 141
(b 186
(b 169
(k 0xa94dc5d96e6f93a63ace5496b465375ed7f4c56761cec214975796e4e9a654849d9b615fcd321d094c53759c9d61d4c6190a2a9524e8f343)
(k 0x1012a5274c4f327c84a16a9a364fa0430e0224f0154cf4405625ba4e66a4c21d2725d5e4fa3a529265b9014248731ca524e7719))
(b 66
(k 0x779f27b902212c32ec991f5672055f3b1030b52d1b23630884a0287b0cbb46e763c83cb4e16a9)
(k 0x5d9e4c31b4612d70b0f793a7647d094dd3b173849e609736dadef2757884b0c6d49d4c2a5866927567039aed9a20c9f4ec9924d1b184a93cd862acaf2ed3a7d)))
(b 131
(b 109
(k 0x810c32dcde13b5b80479408ed8395469)
(k 0x13d1ecef434fd5e976cd26cb135c2f51e21acd618ca3c92e409ae4e88baecb712e4ea369fa322090d8baf63a0facd25ca51e4ab2a677a1a8ca0a73ae6b191939e660e79fccd5345e36bd84a4c55))
(b 161
(b 123
(k 0x8ca1d452a483a1a49a324fc7486a028cbac1f53e439268590b54c241f6761527d858d20aea921c8342c934649f2de2ef7)
(k 0x1072c4af26c9338c9d294d712ec703dcde9b27dbe6d952b7075a1ce74250125ca557887295520f741d7a691cd3b4fc9b1f53ecd))
(b 171
(k 0x13658aecd730cdb10139cf727e76b7)
(k 0x11eb72c4c71523998e7c91e4eb4cd727c155534c9524e8c285b0c6984fb34a96d9ae21a83a4eaf24cbb6f93d40519758993ace335cc725cdb21c9f2a44f90e5893a6db0def17))))))))
(b 86
(b 178
(b 204
(b 131
(k 0xa999945aead474bf24cbb0213f9be73902549b6cd)
(k 0x7ec5ca24cab4d584b5c2fe6a7d95adb26a7ea2e8695ad30b3b0dda568bb2fcaf2b4c721e2e13ead2fe1a186af2edaadf1356f9366da1a5697e7386fe453557d0b30c57b6d01465dacd))
(b 200
(k 0xcf68d4542ddacd08bbb5354f9f66a8ed2d4fb37cbb34dfa3b5568c8d72a4e716a611ae49af59f090fd6f9567da6a69859dbeed4d51734e16f7)
(b 212
(k 0x187313542f5da6aaa41aecf4d61233d6727c84a45da6ae147d9da559220bd6bc24ed67a6a650679525694487c0a8a5f9ee04254bf57a4c92317)
(k 0x3b5573dd5f59ce94c4c0cdc262f3334cf2a4e7abade84931af884a4cc337cfb3cc81b1c6d2f))))
(b 190
(b 179
(b 187
(k 0xbd0a8bb62f6b3553f42c619763c93a5a8639b2afabd5b3b46c0ced936ce73b55e5a99e5e818666b524c9d2f415b331e8da30abd9b53)
(b 115
(k 0x73bb433481769ab0b244fb0cd40a3a639ce6995efd20a73a3a7e82b5cf53244bd4ee5e2166d40b3cdb)
(k 0x13b408dead34c39c3d569526d9a6308f29f2ec1daaf19c8327d866d86f2043d05c5d569770b2f442c9f1bd3b39c5d5690e6a9765e8ef30c1447ebd42cdb25c8149b3c91)))
(b 189
(k 0x3f49f464973ecbd04eaf52654b3c8c8e64e952bb0932f5ea7d8c24fa76c32224b9ae7d98619e76bf59a2c2fb36cf50fecf5e922b5)
(k 0x3f4e738c365fa7d9c67395a6793b3b1538d8a2d4d3158e42232ad2fcb5828a9a054324ca952c30e325a95240ced31808bb2bce9274812a4ad2325a903310ef499028c89320519579335acedfacd)))
(b 202
(b 180
(b 179
(k 0x16b3330caf1315490249b64465765aa624093120552cf2320aa511e43999a7e4e92e40b5517)
(k 0x5fa36cd2f68ba6299bf52d414f53b43beee9a96a7693a739ae8b9031d16a32a2e4393a40867bf4cd31cdb3b55261bac2fe1a50ca96ca5a4562e36c832d4c37693af7))
(k 0x1052753f0d957e67091853b43491204277197e976136b5415d609db36f71984a3a98837dfa75cec545b26d9d77b0d32a93a5ea77437b92317))
(b 70
(k 0x4c51d3ad432442d527092040959152ebe8d97a488912f4bb2b4c3a19030f2ae99aa62ecb52b4c3a1a7f0b)
(b 180
(b 169
(k 0x126c3205092ec9d19a699862ed3aa9)
(b 115
(k 0x1613bce7202779cf1d1fa6bcc4495aa56a4298a2f09)
(k 0x2b4435864eabc63354bb0555784eb0c9f33cd34c44ce1237ab67aa92fc09d75ab552779aa4f84a3697e8119a5d9866f9a64e892b54e74061293)))
(k 0x1af6b1ae849ee10ccca92752f0b52a4f25ed0c8124435e620df75ad50d7e926161a1a96cd4742d5db3b80886ced312d44fccc9352e124d4bd2a4bb34cc33ac9d245ef17))))))
(b 102
(b 136
(b 180
(b 70
(k 0xc30d37b99e77a42808deb13ac809ee3daae75926b721c3be1e0e73db3e126f9ea6ba5aab9d6ad)
(k 0x1ea932b46f2c4c304d4887a9b4699e4cd4990a1721c550353d9266190e4a8aa390930b8aa42872af0879b437986569342e4a85696e170e35696eabd3d1f4dc6a81))
(k 0x934dc872a481034d22b749896428f231902172bc2dcba9d8aa5495e40a670f04ee330124d9a7d9ea488465b240ab42a5ce438ba49902cf246131f))
(b 112
(k 0x15a83078c4858eb05c838b984811742a62e2ea6e13740ab51921cf71761655)
(k 0x86a7ecf3647917421ebd679ee58a44810ad8589a4a8ad0c33661275b3c49b6cf306a813de2e16798c2d1b45cad21cf70cf6462e2b41a82ecf85a36812a922a9)))
(b 90
(b 136
(b 121
(k 0xf53bccf41c4cd022ea0edf0a577a1a79a228282430b61bb60e7eb34529f288a2e49d0b61a0e7d8495da969eb0b45c9149dbef7)
(b 112
(k 0x50cb5a9f274dd3341c55c2e83a4f3b109a79ee39a0e2e84fd84873dca7c25870b)
(b 117
(k 0x10713b83a4ea9a86f73e4e70977b9a67594a679ec4c4a29da4e75a7c3dc09a993549e76769f27386f8a24d105573e43549e1681)
(k 0x37bdc9f0993e51742c176682ec9c739d70b3e50237a0e2764cc1d0b4dd2707b93a165d05c30a4d85ac6749f293a0612ad))))
(b 100
(k 0x30d7b2b4fd464eb9d9550f46c66a122aa367586dd3e4f5309ba3ab76c99a5890e759a64d826e4d7ec25270ed26a7d432dceb5684fbdd072b5113ed7f17)
(b 112
(k 0x5fd3c0ad2eb350921e1697a6e17ea7b343bcbad915c8121e4f5341c858b3a1cbf4de6640a4e2e9541ee6f1091e93e37ab4550dba787e86afc2e1ef331db3b424d383a6f17)
(b 121
(k 0x2166f085d9d3552c2e9ba87170a7bde1693828adcaa8da0e18c55144878ba04910df121529be7a904fb46ea68e8a5494d723cf32b5225d)
(k 0xf44ed0742c1756944791841b3dc870ad79862528c22ba3691)))))
(b 98
(b 178
(b 96
(k 0x1090bf8ea12438bf6a9534b58d0b)
(b 136
(k 0x16a7f2b43f4b5849ea529525797e639a73b05a8f59a6995b0b1a699a166397e79)
(k 0x3b50d21c9907bccd7e5685fdecf25b9a4bd42c30aae8db36b7b1e19f095bd0b5ecf721d579985ab3d1f21cbf264a93de960b728bb4bf264216cd2aab67717)))
(b 190
(b 96
(k 0x16a8ea12268ca691b25d)
(b 136
(k 0x66946b507f848ba07eccdaf0934cfb364f540ab4af038d5b095a95e5f9b427e665f952049cce12e35a9ea79)
(k 0x10b364216d728ab4871cc613ec206a63c97a85a765786daf53b4050b8e85eb3cd90b536ab48184c5c266bf334a930ad65689f2d4cf2a4ad3c96e69)))
(b 186
k0
(b 70
(k 0x8b16e768a27795e6c9164393221a8342d3f33cf946d7e5510935c8156857902ad859f236b545fa36929e67ca122b4d51ae79afe4e91)
(k 0xc206d54dfabf2dcad3487a06a54a860b48846666794256b54dab270a92892233cdf2a434d261e8da6b9be48ad4a5212778a27a8daad6a95f0b)))))
(b 178
(k 0x84af43d999a41335ebdcd21365f95a6dced322895e5533c84a3691)
(k 0x424da40cfc6924436a869fa961285fcccaa2090216a8f1e47b21c9f2a4932a6812be1648a5f6749c21232c9cd2858621bf5346d223dd0b0f785aa51b42433e3a849dab5109b5a36992bcab37)))))))⟩,
⟨(b 167
(b 202
(b 136
(k 0x54a0aeb30c4c56ee1395091266994a8c9c25696a5bb8c8d9359895a4981e6d6a523d1125cbb2b612d916a2f8a92b49327e128d9168e9dad7)
(b 126
(k 0x976cb849b0e19da7d0928c2258e4596e51ad41d58e2b946739234d48b2dca3476ba4260a8d95a93026291528d64d154510f8ee328fa1ef2d4c47ba2a75d4426a4dc7cec773a946a9)
(b 151
(b 204
(k 0xb796952b3a56bda74411e56f1f463e56574552b6a759024eaf1936ea695956b786150cfb35)
(b 226
(k 0x22b874b4e525d2904e9feba72c74ad11dc38fabda6655c241f666558a8cd70a969234d6df31)
(k 0x20b8f69432a3a9991d4c5054d70b531314edec36d357ba0aa786cd761256a627713a95a12bd9535ee6351)))
(b 141
(k 0xa5c3abaf74753b1eed713b57926bdace09347abc9f3eb0c24ece989de558ca5cc24449534ad7b194ea568a8bdd6b53d1d4252228a9db157b4f51d0dbb5a46f746cfaa9)
(k 0x47b8d3b274d74143dd524d83dd4a4daa4b75ed1b699ca99946568529364395aa9638f7619af0d0398ac41244c72d552849ae116410c5a9a665a9f49f6192b8288b2a4c33152d56a36ed)))))
(b 218
(b 102
(k 0xdb15ce52b4136c516818552f74754370a3e7d95b535ec6d85a5787b82edb5493e5d9ae3b63e7d0ad6d9766b9a646a448692a52830c2e5b7687db4e0a2b8c556cac1c6eb549ae6193e76a365696ed5)
(b 192
(b 169
(k 0xdb489daa9152e128c9b35c11a9b364792ac5a2a4ab235224a8b39da2d0c716a34fa1a68d21445255ab6f061a99da4997263946651264f90e429525c946c9)
(k 0x1867d24418b534ae1aeb354c935ce10e1a9a326aa1a414d5366860cb5d9586d904e535ecf1d))
(b 112
(k 0xa94d43dd8e9ab84b9284d70557b8411f5b2b3a420d92bbddaa7d9da670e12a9aa2e942428c321482248b244a3e59d0d4ac5d36c999868d47cfa8b2764490a5d873a1ac7759ae2c9aaad)
(k 0x2568d254ad2851f1e41e61a7ba32a7abe6a8f74757f53e6a8fa56610aa45845a1a64bdcae3dd1f82873a1aeb56a6a89))))
(b 226
(b 111
(k 0x4e9f4225524e9de86d14bb21aeb48c4066a719de96a7a4ad01225494f5b21131f4b42c67d57cbc9d48dcf0901f66aaf225b2869fa708c2cbc89275c612e6f2a4634bcb904d95a7cab255af31)
(b 199
(k 0x22d6e618a68ab84709eec73ec12f5ba2c79275c26ab8c25c8ba782fadcab254c770986869f6d728c2262a7b8f2308ea2a82ccad5f29489244749d4554586193e2aabca59a8c2cd4d74ce46d9)
(b 155
(k 0x95325ee86b4cd705bd44954b63a5d986e1)
(b 221
(k 0x11d9ae155f047dd297cef0a23aef47cf7af9e43663e639ae8687547cdb2ac554d52f225c27ba2c739da6b8549b6ed35cb7709ee9d1b28e9eeb79d723)
(k 0x186e128c475c29338cd71414d49a96a1a8aadea93dc39eca96a8a8a9ae9a8a7cd53d4b523515b24a5237ba1a57)))))
(b 214
(b 242
(k 0x3bc872b41853a2091a9ab84508c2d91318ea6a0baad48c614d5b247cef2a48d76a443849a468a90e45d24c851646ca3646c90aec8e129da7299884b64e335cb78c8d7364ad98852d15114266ad5)
(k 0x90a2d5f48c15ee1ae93610e852092a2744156cad1b1236ca3656a444491ac911a4e92a9189d8db54448826c8e12b55f95a362628da556f2adab77))
(b 190
(b 242
(k 0x50dc276c740a2977096a8ca1b3b13170ac6569f65a93e86decc5262c7870cc6c6a2a1a9aa4697ad61368691054ced095aceac911b6ba12b5a86d5)
(k 0x1534ecbb282b5a729ea8a97a76af8ad1f4ed54ce13ec9d39d05244c9b1c251b12b4e9d2209aa9d92aaf8ed212b595a365d2af4ed5f3851b039a99d20c376d4ec68da74fb77))
(k 0x14314373a626b9da751db2b043676afbfb2248d925caee4896f5de56a1cbcd5))))))
(b 157
(b 171
(b 102
(k 0x12b0a12aa564993657d9cb926284a5a74a363570a8cc7c25b3b5da375709334dca56a8a4da36909da849c615ead294756b96224ca154caf26ca1c6c96a4276a12ad38da33f)
(b 112
(k 0x27ee135cfd3b423f8597a7e94a8aa9a5709106a2a12e9)
(b 222
(k 0xe13a4589765ac244a4fe5ca8a2433f3f6868d9e424e12699d2a29456bd643a9726b9098d9d3110e93ca123e8e147d672e4e90b48f97298b5c9aad)
(k 0x12d4265ea9aee890b9168d73a509344eb3f46d1f0872365ea9a3e4ec1ae935f4de4da3688cfc853ae1557))))
(b 163
(b 141
(k 0xad27e8a52ac43a562718e69299b210775494aed0673787e126a947a0212a47a4ca928a3e94aaf56c24d3)
(b 129
(b 161
(k 0x3ba7c1dd3ead30a91a568d84eab51b9f8a8a7e6f090915a93a528ea4693ee90a2a255a529224393ea9)
(k 0xc72941671ca6f09a2a4e869fa15f093a52309f24c7ba2a329d90ab4256754fca574a4226e77155196161272b242ed2606b5692c832c4a527ca7bf53a292b3d14464fe9fcdd2b49e12d5))
(k 0x3a5268d9fa11b51a3c9b115419fa9d6a88f46c41bf4e956b4cb12d43ad1e76a4222a93444eb28d0564835a3cc512b44aa4a515c873a4496429f9da215d2af4dd5ac7)))
(b 173
(b 151
(k 0x92d3d1f324d5044ab6ce08744ab4b526e6ecc843d4d496255f38d0908956a124a8ea869c7859395453d5aaf8ea93a1a7192d20ced15b092d66eab)
(k 0x213232244db395eaf8fa86ab4e50a96698e6ba6e43854ab466c25215a86f345caed1096395249b2453cce8081ae9e872a5a65d8830935691e37952cd3dc49b45ca6b82ae6e68a4ead3ac9baee12d5))
(b 169
(b 161
(k 0x6bc046f27c66b944fe22e1)
(b 179
(k 0x9fb34c9202d927d2b2d55f4dc24d525896a5d98e11f11116bb2c4a52d559274ab71a0ae1)
(k 0x52992929b26bb4c34d0e3b98e52b845c827e93a9b3449e4a4e84eae67e9ab4daa9b84aadcd345433926458ef3f295c2e5)))
(b 175
(b 161
(k 0x30ae1091cd55ad7364c51854bc2bda3674ed3f56c255706ab5d4a4393a548a92549120d3b21c0b63f2390e9d2955acd)
(k 0x24ead2c51b26cc943424da605572adcd7444d34a422daf2d2ed097081c9f4590938f90e54a24b907d20dae52a12af56ba4d9))
(k 0x3ec7ebe91aa6959c219a7f9bc2557))))))
(b 161
(b 137
(b 179
(b 202
(k 0x8292cab0ad54ace4993e5a8e16a9238520a7295b7b46d3f)
(k 0x1771557b9525c95a70a329ecfc15580e16a69faf65ca568cd3c3eb0a97a8a8ca8295a7e91c7c3850141894bddca718fb6884fbf445c055b67))
(b 169
(k 0x8ca94809c28897377072d054a91a6e4a5c25b13e529c24b9f6252a927d0d2e5ca9d)
(k 0x20cc654a9e514ad4f8f6728ad5ac0426f0547dc31d3ec16b1f1d5f60faa935493434757093e30b1f14996a8b67354aab2a24cea8683cdbe465ccfe0313)))
(b 177
(b 202
(k 0xd546666eb394b53bc5e5a2a49de5a9caa91520adc2aa465669c6498b52b4a5689b30915999a3a5a9b62a2d12b4a52d477898d54cd8584aaee1)
(k 0x752c289aee57a8a74a125ccbc9d101a286ccf5414bd2b849632ddc26dc7c15a9d669b68e9c22670d274e10a968a1b2b2e5d757))
(b 187
(b 102
(k 0x8371936c3394ad0de43a1a3d93e2770d56a5acd05d9fa9e15afbab87da84ea49a6ed1)
(b 112
(k 0x15b3f13f669ee759cc63b852d3ece91263349320833b64e31d50d41a6e1ac932255ac3)
(k 0x2b421acd36cc72b5de7d9ccd11a2e9212e10ab984934698a4f819d273f3a9129b98e56b0c187019a9c28fad6afa6e9199ab7)))
(b 192
(b 117
(k 0x1253ac4de3ae102a4eed130dd655d2d4fdc2f72ae5c886cfe268d91b2e69f01)
(b 107
(k 0x515528993acd153093a4e11526895a759c26d90d2b58701072c35866890a9498e21adb3acc7404e1ab9721cac3344728823c9228891664aa66ef7)
(k 0x417bd254f6155f3a51f10dc28feabcdc86adeaa9de8f95aa7a033f186a79c284a3e9bb54a2a7e84b32b19d209d6d9c2f72b4ebabcac13aeb7e9de3461367)))
(b 197
(k 0xa5394a919cfb1fcb50e654b6c80b0c2753556626275d68e83a90ee5155eee110e6896a7b9b215aa96d94a1eee57081bece9590acd24cfb28af74dd86af)
(k 0x3b9b6d10933dd52e52d52530c9985052f855bc8eaadfae1))))))
(b 163
(b 177
(b 194
(k 0x54c34db049e166a63b24af212d515136c8f5295a3dd2b5798a15154ac4a512adb23d0149b64225524d815a97a9c25b24d4ad6d96ae1)
(k 0x6cc8ce10d9385fa8d86ccad5336cc93858584c7d3304ec6d3386a6a7d9b270a5757093395aa54a6a7e96a6d9b222ad370a56135c2b34db38cc7384d9049ded536c99255aa61337))
(b 187
(k 0xe521a8a9365794a9095a84b8cb52ecdb13a30caf23a8aa75aa2a2c313652a429d8699284b3420e121871b3a412d2a71c254ad90d9a2a2a7b9c656874a12d938d334dd0d4555ec7)
(k 0x1c2a907e9ad096a9b6cd4842b927708d649a42c706dc9ede90a12d91456a8245b70d2b4c93dc6b669c228aa7c6d394cce909356c842568a49c25b2a5)))
(b 169
(b 155
(b 136
(k 0x58496854926d391916709a2a5046d3cb9334938c98682a7413b2d69a465486b669c25a97661a0aaf0936199a1c2a9949f630e1a5c86f2a50d2e53ad7)
(b 126
(k 0xa92dcb94650533489)
(k 0x9bd7424e7ed736d27087579aea0a0afb0d391a0a5884baa47b2bc552d4b91525ca2d2d6b8499d449cce918a12ac939692b531231fa444b5264a9133f26e137479d4955c9556ee1)))
(k 0x4659ad536cfd14a96b84fb324489c263a4e669a2b74149f9fa4dd2d2ddc28693a7db8cd7))
(b 171
(k 0x93344ad26ca330cd336cfd03861b592e5d61d4872e4634ac6f4e96a498ce9aadc3452136d1575c64d90d13a52f759ca89a128fc143464a4b4d12be62a197289a0286825da25cb841f51248ad5d2d7)
(b 159
(k 0x2b55ecd38c9b2dc96c34c9384b12a6868868d6d53849736e6e74a9e90821dab3753cb526d213242cf272a92ee15bbf4495aa8092d86a420979b96efd70a5705)
(k 0x12d66ab40e59a93ab79694a57856c34932e4155731d4a4af6ba128cb84499a272850aad232e424ca1216a65cc14c72bc10a2d1d4b9a998e86b5dc2fd)))))))),
(b 126
(b 109
(b 135
(b 82
(k 0x4150b2168290683c54e33f442d8e75bd44792e829063d50520d2709)
(k 0x23e5141cd6951fc8324cab0957e849bdd56759a47b8ce8d8621fa7abdd0991a4a910937b9de71a1a8d9ea7581abdd567e822a2d7ba94b53f43f66a869ea8dbbcd679))
(b 141
(k 0x11e74d141270b4792f093b51509384c050727c4c60e8f80eb4583a966a1d45122c06af7529e616f5)
(k 0x829c6b53bc424ce85a225690d8dbad070ad8493e3a89f2546b24ca5236757786b1d50b1f49575b34c3)))
(b 97
(b 179
(b 82
(b 188
(k 0x4913507465272ac71a1a8cafe65)
(k 0x49194f548ca541c93b0c49c7f219ea839868585d986390b88f2c44b8ee478cac72942264ec315d753301e1084a246e930901185331a4e31888fc9d0759d4b42c928319a8fa66ada9705))
(b 190
(k 0x8ac1174938d26514432896349068919a418d2202cd3b53e719f4a988a248a22333346d6b48cd295032b7cd32e88a91)
(k 0x52d3349d0b06720d8e8592245a5a24b076ca02739c655a1c46e6e1764e56986b3c344049549d534de1648859e167949c892ac91918b1cde36ef)))
(b 194
(b 82
(k 0x6694a63a0aef0cd82a1a80b4c296027eb7c23dfa8290579a02db0f78a8a2b6e0271a36c3)
(k 0x4052a692250b0697ea92858a26506d9a64a12cdd914343494f1a50508533328a31f062098921c86a0e832c051b42c734150d48974c3))
(b 169
(k 0x7aca5154853756c2ece6779867a91f0b435430ca4a8fa50d4f4ccf33a4f2449861b67350cef434c33481299473187333cc9fba4eb23)
(k 0x83a4ae73f4db38c23690c950d77a0a1d279c860208fa2b7cef05263e65929de3ab6cf37eb34c30e946cc7779ea23e8f1950d50c77a1b1b6f88cb7d0142d871d))))
(b 115
(k 0x7a93651bf50534ceb1dcad18675a1298bb4e714a8d95a4a91ecd0495fb1d6d9da739d677861b6dee3f4e720c913b4ef3ae12c7048c7ceb84a02559fae3)
(b 188
(k 0x3ee66d93f50d3b407da2b367a8c9470902c4defb9899a8481b35f7da1a9acc60ef3)
(k 0x454f739cfd424ed1e68a9da73a6e176e7849dc1d56e246f73b4954051d6c9468fbd47a962246e94650941d9a5b9a60f3419da7561c340a2cd8495605ae93c92aad)))))
(b 141
(b 109
(b 96
(k 0xf9082d164eef3b4f324f01475072627ba02db06f30a3a16f91c2d0752deef5033cd5ea4784b19c9d3d507698939a4f56d8258de8923c7d41d5b09)
(b 76
(k 0x405ef2323a99a47074544c60f1b3e4126db80a1b27236a988936c9730ca593ace12369a4ca325d5709)
(b 86
(k 0x46d3ef50f57bc051503ab6e6a5598669c1c6988392479558de6191e568ce8fc244f51d3ddea6989323c972b6120eaf7424391e427e174de12932b5b70b)
(k 0x453c9e695274ab2165693a27cab57d430ad6b94a6dc2cf21eef934cdb46c1dd2e699b647c24ea0620eef749c5320c4d1bc9224e773d50b309d44056e859ea892b6a62d))))
(b 97
(b 76
(b 179
(k 0x12547d274dd1b3bd2f5acb39de495198fccd0d0ef4dd1f4371a15afd435511d6ce8cc8c77a5e1fb6721cab1d50d918a7bbc971d4c32ae4e8d8a8d157b57d2717b93b3299c663f53)
(k 0x36e3efd3e447dfa8c9866fd1461a027c9fa77a32999f64bc7459e421eb07484fd919f2f709f869ee3cd533f4ad48d1b4cdde15332c95b6618d730e0327))
(b 96
(b 179
(k 0x48d1b23285cfc569de6dc9c3a47e8ca4e32c7c3bc87588533bd4a6d9740cadb138139254a589c668a0275)
(k 0x2749727c52e0e6ba16f73cc295de6fa023bdb6438df4052534cdb2e87cb4ca537d0136ceb27))
(b 86
(b 179
(k 0x7ea6e3bd0149617674bc5d4651b10e41abe8cc1c0737b42c5d05c512ca0225cdb7e99a0de39174ad41c7c0cadb23c4e6684b6331f619a275)
(k 0x21ac3464db41d2d2a7010c76f9ea8592e7dc7436e167ea423b4fd4860ef7))
(b 56
(b 216
(k 0x6718418d063b8ca458e65d0ef50cba57a5e21c533dcdb53d434064e8da14ab10d619b68087cb0d253a5ee3a4db30cdf4646b98701939191df2730ce92ad0b46c37a7e74c7e1275)
(k 0x10b1842174f20c8a79164ab0c3859e66f9b61f2c335e028d9f6119bfc8d1b42cb5c7e1275))
(k 0x1092b4f31cca110630a74a1a4e2c84792c7316519859e4ab)))))
(b 103
(b 76
(k 0x3d5274551f203435ad2f3e5370435bed793d4c98a5293a3a8ca3e7dccc1aefd54521514a34666293883294d7868fd485673d4ed36def230f3869fa939f28ca3a619f71b)
(b 96
(k 0x6f43501474d1162318fa3291e1bdaf310aec39ae9894a799a2f70f59191e8d9574fd5f48d2750cf779842c9cf53ddae5d10798a468ca3a93a028d9a2262869f71b50d013dde675)
(b 86
(k 0x10b3f4db2ecfb41c7e9f686a031d3d4465fa85a42779b64a9da8a87acf6027d851ab4e930c3d47a80b5e0f310869de4612a853d60e80942f7)
(k 0x6b9e65d05d479e66b9e49d0772c843c351b135013a95a286fb121799af0d45435e1b013c8419645d47d1b11b9e90d42d277ba32689d42024b345193dc9237cc2852b6a62d))))
(b 112
(b 86
(k 0x41d4310956ac2439ee4ee0e77bf4c309d4393683a4634d462124e9471f1750756c643dd1e7499a10ecd618849bc5723d5b0b)
(b 206
(k 0xb31950cb72848f9132715a258c24ac2c3de1650a3e1ee8f869f6808b6719a275)
(k 0x24f0b2e8a523d0920ce921d4f4bd0a2c8285d32748d1f3a819deec72b4d1274610a56695a47852c650108f33bdcd193a149187bc249723e4e4d93a68a3e751692b53)))
(k 0x232fd2ed01153529a70908dbcc8b34c9d38d193ed014b96e4d8f3274e326c915d9314650934c6949ce9529d415ae938c9d6984e9dcad6d8f77da1a1c6bb1127192a3e8d2ad4361287)))))
(b 161
(b 96
(b 133
(k 0x10124a80aa252a325aa222d44e94a5ac6df7310f35291f38c7d5a87b2a4871a4632942948a31a4d5b0926e96a4a3f484c3531406462f29d2a5318da5eeb)
(k 0x3ecb76fcc4e72b446d3184b5d193dc4355a2367524a83a468ca1b093ddbe6da4ceb0694b9266ba127598e56aa42aa8fc258e989526d9260ad4ba47094bcf70c63e9525bcc5aeb5))
(b 86
(b 190
(b 179
(k 0xadad4c721c9316a6b9266199b0b1d4df1be22d0b20c41dce54ab4fd6b90d2b59a8d82a6bead68a7c9fab609f99b34d1a9b0b19)
(k 0x61c04b537d191ea6f9264f9868cc74d11256d815afb6b9b6fd5a8ea7a9be404df334db4fa3331))
(b 178
(b 226
(k 0x2d6baad0b4d52f1be84986439b72305a15a2d4f98624d2c26ab527dae66986639a333)
(k 0x15284d7cdf30c425fa7496a4398654c8c3f61298ccc52e6284a22b1a3a262db37e3686a32859094752d262abc6d19436779b))
(b 180
(k 0xc355da113f6193e6d9d41b6a920dee4f96a569af370ad84893495b68084590ef72b4af27d0d6187922ccd2b56b67)
(k 0x619a29f98e7542531043b6cc37b9a24fc932a6125aa3337075c55ee6896a9889d36ccd35cc3808eb25c8b24cab1d4c32a6136709f4c4ba2d4eb4fe6e30ca924d3709722c9b275d6d131ceb1b))))
(b 76
(b 216
(k 0x54a8a2337f1d6121ae84dfd2598c6d374cc22aa97b827daf3130e0249a32464d730c872a44651252b44b52ae13231318088d98256a7e127d9b71f)
(b 192
(k 0xf7405371264fa6f0d53d1f1fa156d7434fd989862a4c37b8454eaa9758344ea4d305852ae1367)
(k 0x26b313f44fb371f345374bcb73ad3f19ab3a12549a2a2a624c509464f53ecfd24d058f9d7333e498a1a0ab5edcd8184a3f1b)))
(b 56
(k 0x8530cd1026ce6633c8cab50b584868a1475748ca075a9a85868710e398c22e9862c885d9d0a5b8ca5584b987094750136cea93)
(b 46
(b 216
(k 0xb2ad2a41d6a94d9864e9d41853e57a14b507357a623a8eb4050954a24344c22596e148721d8ce558ba3287bb34c31bcd10ecea0eb549dce331cad19d1287)
(k 0x21e16612b42b5361529d439be15aa937cfb4053e79075aa5361250d38d1b4398e75068cdcee8698e3ad0b56a6289))
(k 0x9f08324cb21750e3d9529d056c2cba42c611463e75a54ab05d418b255828c2d3e6f92679))))))
(b 171
(b 133
(b 188
(k 0xeb2749b2b48f8ea30cfc4264a693cc8fa768ea0e989d610979a7c79a5cbd26cea7d35c9f9d686a3e6b80b5e6b135c631a66215f73cc50d41c4ac7e1291)
(k 0x1554ee12989f4872456f3e50d07d7e97627d29054db67d7eab47784a3a86c7d43))
(b 97
(k 0x47d1d23a92c6d2f4cd0745492a3f09434f71192dcf75da12d330c46de65b9eedb155838918f9ce46e1aa1a023a9eed7)
(k 0x5bd4c7d098bcc8dac4a3435be7b9093dce769a7cc335c6f9ce213072528495aa9a369dc7c23e6b2ad1b1e5fa8e88dbf5225bcc5ae759eeb5)))
(b 181
(b 96
(b 133
(k 0x12671a0269c24f73f44de12859d23eaae97a4eeb)
(k 0x1312129e9eab0a3a1be6b7bb5cef3ac3ad8e1bd27424f541c295ea7ca7e93a12f769aa43cd5a24ef346d252b40ef1b6395b096f9ee7192d4553f48414a416bc9cad46c48cdf2b6a68dc25a693))
(b 111
(b 86
(k 0x1674c53746d1f41cf51fa68bac0e4d1b3a3646e6e0932c93f198f84fc8e0f09)
(b 76
(k 0xab079939268da3e5e9a275d0d671094f9527e9568c9a275d4d0709fc253e939d6439a23a4fd2ad2723)
(k 0x1091bc873446888911441109739746f579563d9275327c344455789a2892a3bc414243bd3e2d37ceb3c8499643c8369f344a149ceb104bb3f)))
(b 159
(k 0xc727c871eea91d2d137cc3)
(k 0xf34f9527ba167e90e8c98eef2428c90e6b9ee54879c85012a5c6c33443be4e9ea0e8c9a2d33d4a993a798d749d3b30cf723cf34f91d46cf7101be8ee639a647c9c3c8fa4eced26df))))
(b 97
(k 0x2161a49149603271aefd41d0536c202599f8d27e8fa1d30b4049d1f5de43b340c6d77390e8299a349fa6d9e6236f338ddf09)
(k 0x7b2c8ba2d1444104b4292a4eb3419b1f26ce38c9d6839f429e79c25ae778f645a0e8c8d64d9867a9d6699b69f10973a4a1127323d9a4593648898bf5272ad09245aeb5)))))))⟩⟩,
⟨⟨(b 112
(b 192
(b 151
(k 0x10d0e35da74df1fc7731c8514a1630d3f519379ee212e33f4f754b4c21555495677ea6237dee959ca94a1e15135a1c57155193961ab713742a56b387e96e7b90572c08f73f5c697)
(k 0x1becd32c16e9d31c97769c654a1c7d0434eeb76592e6f9ee6899a152c76988cb4cd125cf771a6c9599a0528538d2e65862bf1c63dd0d31da64f94a5b9966f92ed9))
(b 72
(b 240
(b 181
(k 0x34d671fc8522c26b0fb393ab78fb2b51c6d8d92547d69996529cb5b)
(k 0x23d8a2d1798c87da5a62a3a7e1317be150f1f46f936929a28c8fb45adadeb3a846f9a61ee87424df6c97ec70fa4eafe23297274d3ada8eb38d92dc97464bf1f656e3))
(b 220
(k 0x11f8ca7aa14a4c738d354ac16ea1bcbdc1556e4587d3653b0d0b798a3242c0c2ed369498e7685f99cbb7190a868fa4c5290f76fa4e96a1e88a85094d4829eec71b684a5b0d38db3a3)
(k 0x38d3559c855dd470b4adefeb3896d9d0f5bd198690d5bce34d48547c276feb798f1937c3e8d94e9c64ba8e6fcdf1f3b2de429c62863e13a7d9ba56b3d2d03)))
(b 99
k0
(b 48
(b 240
(k 0x385624794a8538c27db2708fe4d8fad346431db28c9c6698a0b6e1acd07bd6d19508ee1c34b7197242a569d)
(b 228
(k 0x62b8cf737ccd0df384fb6ca15374647da3e1fc58cb4a532cd7334c51a30586826a8b87b65ee20a9b8ca6ed3)
(k 0x135214fb09b4593e8c87f509be9a97654b4c13719759fa7b8a9699becd0a9699965d99a769b2b7a6e5c90a9d)))
(k 0x1c636b343d0105c27ba6cda4353f43caa9badc1d670adcd3869429d0a17094a438a24fa6e85)))))
(b 101
(b 118
(k 0x4195553164c900badcb23892b230fd4b924310e1a98e21766d249421c25920a493ddd2b792a9d)
(b 181
(b 117
(k 0x12b34c4e9064999e4c9e650b842750e4c9964f99eeb18a759a6b5a6a798934e8db27ccf34d9b191412aa7a9dad68a92695916126db4accb4e9e6fb)
(k 0x33cd336cfb464c10828829122ccd6292a6090a3ca94bf))
(b 202
(k 0x142db3acd134ca9304df09d5296ecb1be6087098a9d5bc9f304992fd6e68952fd1595b88aadca9d45be54a32f7)
(b 153
(k 0x1f6bf16e75c94d308fbf56e6ba1ee1090b854a1c2b77da0af7079addc26898e6699e5093a759a719)
(b 125
(k 0x1d6972ecc9214a137c1be43bf6324f996879eeb7)
(b 104
(k 0x1525da747b8f75fa76b3a1e4cb7c52cfb70a0a8793e2649f2ed21465ee89a3eb7)
(k 0x106e136cb127cd118a0fb65a748f34c673dcf33341b49937b7d6e242b70de5db7ccb34c12b65a74f737d6e58982fb079a7576669324a97e6098a6994b19a9a4ca9)))))))
(b 90
(b 107
(b 121
(k 0xe9846f9c288a568696e7da328324450982188e26f19c56cc29d9f687a6e7906148a4e2499e262b749d113cd054ddbe3ca5c48505729b6cd)
(k 0x21a6ca64f72052b24467a4cc921c70a4e67b4448d3b709f6052249bd3e678f6958673cccd6890eb70f76696e3353e4392626ee121da2c10f216f0d3cd053ddd248c491a4290c47993982b9))
(b 113
(b 147
(k 0x76a04992e46313162afc7b12c4952e41a929307ec9ece113a2a0cc521331a98c143e6ee109fa2a5295a463866e0d527a9972f7)
(k 0x439cab73ecd736427d3ad3324bf1ae688833b5094993ecf13790a8a939ae9684856eed4b58225cfb614714b44ded70931e1ee1))
(k 0x12efb083308629b922df52cb9274c1106439da315c225c384fe758de69a0d326d9220be9736c125227123cc74f89105a5f98a314bf6f9e64e98542b7)))
(b 189
(b 102
(b 118
(k 0x715ba06398aae1030b8f9d9963e89a56c0a062a84661b5340d819fa0acf)
(b 109
(k 0xa5d152b4353f38c86a526c9c75b20a959ee709fb530709de1a849fa126611e4770c59f37)
(k 0x7e6693e930df499c287aece332c32e1a1bf3d4d526509c67e9d67bac467895a7d373b9c20ab53509320ed3f5c2ad9ca8197c4f519079c2cf0091141d2f8e224a4526b7)))
(b 104
(b 117
(b 96
(k 0x9bb85194c50d66d8147c3456d2edf68697e548e537d275b)
(k 0x137679c255055709264c8729b97f53055a3a6e3de6a8f9262ce932fd376f9e6611f627d7e86a1e9b89bb451924d9e1377ed2d7754c55605c2bd))
(k 0x97244bd09170858612971fce52a48f5e962d73341c2cf5e8e13dd763dd621ee8cd6d352c5373157edf))
(b 109
(k 0x49b24629930ab3893a5967305372e6a649086adc974a9843ace160996679727916e638e534ce1499c675a44137849cae149a1a879b63b972bd)
(k 0x13526914ec3c926409725e99265865b150d4acd115b4adbe6b9ca909a69338d22b1254a598200862308f21375db7ccb08cb1d0dada564366eb74895331d4b1d70f18f48cdcc15e8aeb7cb7305729f))))
(b 211
(b 109
(k 0x1b70d0dba9a6a6998af733c7ba12889ca7599ac112938dc226b093dda6d7127799d6cb02466af76992e66a528890d75c3c26e0ca45a66785ca75d705)
(b 107
(b 79
(k 0xe535cc7344df1295fa328699a63bcc50b64cf1277ba32869f6e3)
(b 124
(k 0x492847b9e663a1a18f313450538c674ac5a912e49d)
(k 0x17e6c85a7daf4c734c7f27437d620d6bd37d7e1eebf718e1639272fccf6c9e4d10996c926639a2bb13221a731657e49b343ccd133ea2123699beb0a22f793a0a2fcf331e3297)))
(b 113
(k 0x48a4c9925d3738cb9103939d73f3f417edf50972499972d1ae9ba1a719827597265c2418b053f5bec7)
(k 0x1c6bb05db7d264e9825c9ae9f31c35d265d93a4f97209762c14fb23cbb33ce538cdb3357ea1))))
(b 79
(b 233
(b 117
(b 96
(k 0xa50a5709d667b8c4353e7ba6e7721ac71fa3b8ca02e49104f738a4c1681223ed1435310a8551b49310849b84a934482a1)
(k 0xe106d7097ebd37c37c1d4992e16906612044922c70a461ea64c921c3ecf7434be3982fa4cb920dc2249320be932640eb9ba0c1e4cc359e1dc3bc34fd3dc9301f9241e14a0d0e9d))
(b 102
(k 0xd9294bd24c86ac4719ae6594249aa41af1970843526d72c4a93f59eb9)
(b 107
(k 0x1e673364cf3ac5b334e31fc5f97aa89d662a3263892971195f98e54932c91da549e6868bf7199a3acdf639a291)
(k 0xbd3bb7c3ed7e10edf3450f5e9a6a1264c10fb6b9d6b132c2530d49a226ba127e9ca679d6a9))))
(b 266
(b 202
(k 0x4644a5193aea687865d64eb5968a699cb0d485151da6c8d7699ee275c7090cfac9216f9c6698639b6b734e32948d737e12fd)
(b 187
(k 0x5fbcced35cfd38c25d7ea11e6719a64b9fab91225092e4fb1c3b6da62848a7cee08741a752620c495c98e2b69d43d3d3f52149d3b47c7e97a79d2d42b7)
(b 212
(k 0x2c309445133cc95bdcfd04ebed96879eeb5a227ecf42edf67e9d725)
(k 0xb744d1f4ad3d3dcfd4c49293298a846b97e5bae4c7159c089ebf581a3886b3cfdb7ad62630904eadd9e7ea4f0d3dea7232da95a528aa4a3dd099e84ecad472b36b0a2b3dd693d6e1b0f))))
(b 97
(k 0x68b3cf30bf9e9e668a5afb4945052937d6193a6ef719e7da525f9e66d9cb0d1f66fbf46f94a649a66693b19)
(b 118
(k 0xf2a53ece32c4a922cc132cd3069b85ae719529d)
(k 0x17ed9334ed495372a4d10d95493e6697e649a70d0a54e97e48d526892262a32e31525e93e6b9be58b1c0f2d74b9766c86f9f6d727cd15e9526993aa1)))))
(b 233
(b 68
(k 0xb1204bf2dc930c9204f29f22c7d0fe1fd0d48d6e3b9264f92e9901fa1d6e4c9622dd3e5e81063f43adcb11cd72025dc26d9a672adcbe0f16e819625db3c731f5269d)
(b 57
(b 103
(k 0x7da4cf33f5373442dd265c9f663a1ee11c284a062e5f687cf42e5da7998e6884b99a5dd74e55bc645ba8a4caaa94952638df2dc9d34d72f713a698245caa13ad6e649830d)
(b 109
(k 0x434f71b67292e67de467976889d66da1c11ccf86b2c3dd266b9c68784ec3e1a2dcbd304b99b98ee1)
(b 104
(k 0xfe4a932ec21b375bb4449a1e6bafc5897e68a1c67833addb6889d63f8bf5d9a719)
(k 0x1269133c833acd332d0d0e14c926424fb414eb3450d0ed62b2d22b1254b921a588f75d92e5e870a0cb1070addf6bb0c5260835e8e4792ed729d))))
(b 104
(k 0xc535cbf27d1909f5897a2a6974dd7e6998edf3441eedf488f24e89f3ed7a68843d7e3f2652ea50e14b97e3b9523d93a4f85d9ac631dc7b2fca90fb268d230a7d2240932b7)
(b 102
(k 0x36d6e3bc34cd25cc52ec7d16e1c2a52ed5267a32e3)
(b 100
(k 0x12eb13044ba1a24e97465c6a52fe868b619f23385c6b7)
(k 0x494b8b725d7a7198a810cb4dcc74fa1a6898a6b9c61acb721cd738cbb19d523dc95c351f38d370a9868ee65b944355305123699be3392e9bcc44b8ce66b454a91))))))
(k 0xf724c9f344d322c99334c735c325325e8fb384935c98aa509f3b97a629761c2bb435261194983c5521d729d)))))))),
(b 200
(b 194
(b 82
(b 220
(k 0x45d8eaf25431d174255e4992e4a9024493b5314a8498e4257691166849ba8b97e5d87da74b52ed8e792126e8416d67ec5c954454363917294c3425c6a7)
(b 208
(k 0x17f2938d6b18d879ba8314e952426e942284dd53887d24cb3ece73ca940ca974895e50890a5ca11bccb2ed4e66888afd1941549494f2c7)
(k 0x95a9d35194753516338eba63a4aa4c441f7054453592888b8cdf4d495142fb5fa125783454b1143d09a4dcd17)))
(b 190
(k 0x286b0b1d1151553212e337c38eb684aa66f8df35cd257acc284fb69a6a71815da7093eea66fa429d1f620b215758e6fa6a485c6a282d5c66fc25153f6a695)
(b 214
(k 0x2a715484364d3a99c6a4a52909bf094642a58e3c992349c6599ba58c6938cc7428fd4852b11)
(k 0x71a22599ba7937c88b1a6fa2e8554ca4ab642a42a99f68ba744960a29549889be8492a8e8c7255f694a6a30319415214a56b2424a8f248c4686a9875c14fb43d1d525094a44e92b534d6b65d))))
(b 178
(b 96
(k 0x2dcd916a5bb4cb1344c70bba29a20aea928ca52049731da65a8b76f9e74932c37eee7ea6b250ef639967a9da5082a2a12bbd5bebf)
(k 0x50c3c5f942419a64295e59cd4565f6949e66fa2e9a8b3284bf0f56fa868ba154eb702556af56697668850abda61e5befd))
(b 190
(b 96
(k 0xd2cb54d3c83274bb0d35492e5d93a6f9ba651b2589a66f9765a863aa4bf2ecb50df2a6b65d94af5bb9e4232d373a4a5a8b52ecfb5fa845aa4a3d9be464df3eced3f4bb446b6b3)
(b 84
(k 0xd30e3599ce5fc64cb3d4275a66fa4a7397efd)
(b 108
(k 0x1069516a6f976658b2650656e9ae71acc2fd6e419cea1)
(k 0x951ba8c95eadacc6d225632049d057b64e720e32186812fcbb7e87ac15173ed6ea101ea55fa5b8c34d48b0f52ecd33eadd422c8afc94a14d46fbf5195993b53))))
(b 214
k0
(b 186
(k 0x910fd3a4511971a9f9ba26a792dceb3f41eba5269baa743c9d2beee75065284dd4fec62429529eee57b02d0d0d990ea0eae93f57738c69214bf3c85fb8cd337c9d1e49150d4367)
(b 114
(b 82
(k 0x1bf533d4ef5142b6b749b4cf3344779a6ae9ea88a6ae3)
(k 0x56c24ce3a895f8ca227a9fa1bf453749138cf5a197535059a994226b453d4e33c93a1be5d934d338c5906fad49a699a4495be689c65d0b76f9a67a9152367))
(b 104
(k 0x282c2a7ec6aa65d57c5fa92424c738cd348a6a232bf39d35496ce0f35f674252468675)
(k 0xb722413a5d1524e9ba64d9d22af8b52c4e33f5353a967071e84fba8a7e9a89aaa4b1294b5b3a440df6eac439e2271a952239ce3539d71279664af))))))))
(b 208
(b 194
(b 82
(b 84
(k 0x45d768534d112c4cb1a49097635df64d962215972917e6b9965393a589a70d16a58a7e418b7c3c3552b8c5296a1d2e75da4a162975fa847d9425a9d6659a6929623ed171954e2c53ac7)
(b 108
(k 0x1d6d732c4330cbb634214a16b9ce71c4487a1a6eb7c25c65248eb25ca531c52658729d)
(b 96
(k 0x2eca52cc3154a659629d05ab5cd12ed2e5893a50967110bbae962c494a6ba62df)
(b 60
(k 0x73a0245a4ab31b212f196f9666998e66abc12180a94c737f120e752907892c5012bda677a7424d0d4056622c970f49b20d0d1dccd2cd5e408d3194c31baaf314b310190a953b6b)
(k 0x95264ce284df4b8992bd163d052b353255132579428505a0a95e40ad6388729d)))))
(b 102
(b 70
(k 0x57bac3759adf2a44158e59a4257850abc8358b4c2c6a63c936b59ae9094ecb086bf6d60fdbaa437da98eb53b0c56e227da528ea0a44505738773749112124ad6a11e48529e02a5)
(b 58
(k 0xcd081619d6539223c96277b8cdf32d2935cb58925398a3ca143bcf675996439865395ec7)
(k 0xb71045520c910a90b90a79075dad5ea4922808f2711fab6a3a86875bf4d9444cb37d5e3c9cf4f1c624ea68698e50861d4d213295f1f)))
(b 90
(b 70
(k 0x19a6fa84932fcc335c1be49509260d8fb4c922b732c4798623dbe8899aaf11e6f996a71d2a9ad6a6a820bfb5ba4818288f35c9120622a5)
(b 214
(k 0x17f194756d485250bb90a6265a52758bf2bdbf1739c2957e5d9860838157a4b11)
(k 0x1769923c9b0df2fa8c771c43b91e4192eaf04e6d721338f288a9432d4e62986599ae4c88ba0ccd5b847aeccd20d5e1e5413a4c335c57932cd37d4a45)))
(b 98
(k 0x2e86d1f19c55114174ce3888a518d2458ab53067508caa71ae65916529be911ae6f9a66594a8f92679)
(b 114
(k 0x876fa9cb598657a4a4902d419f26511430e3e6f9a459035b8ed66f882dad4fa99c4495be6b926529529111f50952a7a4a79)
(k 0x24d1f35cdf154245525896e6b98631d4e66aa6408a923ceb3ecd730cb7049338f2a5509be5d))))))
(b 182
(b 114
(b 102
(k 0xf569922a98285a6791c6ce1714a452bcc301dc76b7248ce4882c72a4924506268e23c85092c91529ea5d0a166aa62def54b48324c7d248823892275)
(b 60
(k 0x24d5248b4cb73bce725cbb344df08f285a6779ea8892e1d5bf250df499ea52a224592e41a8a699c6c30df86a62a28f97aa4280a22d712161a5a6b849b7d76f3)
(k 0x26854f354c23dbe6995237dae529a2911647d1e4174363e94e134f385)))
(b 104
(b 82
(k 0xa51734c3927434e2e7993a6fa44639be61a2ea71ea529626393a6997679)
(k 0x43a0e1730c409325501b0b96a348f64c97e409ae579866d47c09491c482e3c8d320e0e8f9f4c5185092a4a024894a738f3672bc2e2c4c331c9121cc51e4908f6a529cba9d))
(k 0x1533102694e4c8b72283b251d4945d0a52057e9294e799d25d9d4435629d22e408cd2dc1cf1d5897e5a9a67a9b29130c9b31cea12569b1c9326c4d2a4831e41cf216390226a1aa54eb14af)))
(b 186
(b 191
(b 104
(k 0x1aea5364eb10a3790e498d25fb0caf2d4bb0a540932439264892a578d213b251a47b2bcdad316b9fb1e4fd22a7acea5ac60aec7538fb2ecf275)
(k 0x9fa5c951769f9ba4e92a176912bc66a547b4f0b54c962539765f84eb34a72eeee1d67b244bfb19942957e5a962659c679080a953a7c83e536b732cbf2750a5a9bac5))
(b 167
(b 224
(k 0x15d4a6f997872d4285f25794e6d0d37cc151f0ea4d9b22dcbf29cda57ca457ad63153a328f23a92a5386bafccb38d2331)
(k 0x1d4792755702456a53d2d2a19495ab95e2dc9529c489a666c94af7cd3d8510aa89f263a0e8f85fa452a2fc7929d6b24b4b3aa840ecbf3a4b5296a218e91a5a8a099b3a76ae21499195f2c5))
(b 173
(k 0x30d292d4d74441ad6a4397661bac276525aa327c92a579254a5192bd42d32c6c290a7c92a3c95e0d52550976df)
(b 170
(k 0xeb1966f9d6d7374c528415eeb63d74928a7294b19495e86d44196d194a22808a72bcb7295d614b352a4b12bda6244a32c4af17e58a85bf45)
(k 0x759d5634a577315190d34e98a758d3508f210b632857745)))))
(b 170
k0
(b 190
(b 84
(k 0x445011be5dbf4fb24a4ec84639765a9965f94a2452af50a15496252976e9)
(b 96
(k 0x1772849d4942d5ae659beb193a9514f92a8262ac640b744164288cfc3293ae9)
(b 108
(k 0x7a9f54f0dd7ea42bb9dab199430d6e6b906a1)
(k 0x1ea209329f9026e92a388d2648fa57882bd5114649552d214fd661db01414fd444bb119829f661a23211a65b8ee8cbd5436b02058a9d749661515b9f4953f6f61430153cb39f9bf53))))
(k 0x6fcb5354c4fb2eccb34d453d51140407996b4dd2a09be61aa29c9e66b94e30cd337d517eca43d4cda08a76187694aa4b4caf365d2639af21))))))
(b 194
(b 214
(k 0x1be5a9a7190d3be99a7793a17e956fc54699ba71aca6c98ea09be94c25354741ae6939e522a58e345bb11)
(b 190
(k 0xe31524ea323c97e4cdacb35152958c38e428ca02202e34e9bf53)
(b 82
(k 0x1766f9a652d146ba13290b16993add0b7849de6994a5897ee3)
(k 0x404711e4a7264e731cbf1a49132453966549324a8809b2c33bcdf32d3a5a9ae329142650a54a226f99a628f253847b8c4e4a571a526ec053a1c6a92cd2a5d))))
(b 190
(b 216
(k 0x4ad8d2153d3f3a49d13f61b150f264619a63f53f43dbe71a02b3)
(k 0x9528212afd2fe9f7b3152143ce927420d2a599c674daca2894b7d012ecd37ea5a9f98a4e81a61ab33161e74d6c4e85bb0cd332cbf2ec9b63))
(k 0xb74d42449d5dcf21bf532949d55cc76288ea97514d55712d3a8b2349229aa435359c3d29)))))⟩,
⟨(b 192
(b 181
(b 179
(k 0x5d49aa669da324889193dccc554462922cca3a4690a938a564a5f5b15129522568fa6ca5e559ab63262b69b29995636cd963e6a648126b33150aada886dd95314bca6b651d5446fb264f67)
(b 194
(k 0x729b6b792909ea4dcb635bd7348e34709ee6f9b6669526cc0c15242d24714a5b612aa9122851d470acc8d72d9c2ddca6d9bec9)
(k 0x16ee53346f9ca6685bb6ce52c6629dacd193dc161729bf8d8db14ff)))
(b 136
(b 179
(k 0x15a7fb44c313e12a8508559aad5a729eed713e8d9fe49a329aa527bb7c2b4ab4ba6acb)
(k 0x1c26facc13eff6f9a270a8a63bf4e932c214976f85b9d5768ca6a66852cb14fa069ab7d671b0cd57a768ea26549563f4ad4651b599eee5))
(b 127
(k 0x46d419a8a4ace975048d93a5e8cb644a53147522e121456855a5cd984cac44ea210a9f8483eab58b171094692e5ba6a11b1b31d092b4979390b03)
(b 109
(k 0x14b03444688bb2951b6c9fe63c24b70b76487fa54c946d7e5d8fa499171f4b33255ae5206599364894a26b272bdb23eb6c5b92259a267ba6a18e911675bca4c946e4ee1)
(b 100
(b 174
(k 0x3956e8c92b1724549424ab49d35)
(k 0xd73ea5cbb4e4e94b503103849b66c8b7214b12b5c345127b39c25ba6a8b85bc9e062ecb758c8d64ca4739b28b9925ba6a7091a16e819d47d2fd170939d54a46b25771b))
(b 199
(b 121
(k 0x14a7f9ae57b94bb314c71fe72a36629564aa06df)
(k 0x58b24cd35cd131cc52bc7d1765798e35c4e5666bc6d453f53ed92066284babcb7215a210adb2dc2cd626db7c4b8e2448f25590ad74f992ad042c9da27ea36e1))
(b 82
(b 226
(k 0x24ee13dd4942484a06364932fc58b84af39e4f29)
(k 0x1624db7d171276f99a6391a73b24e5344639766da8a84b6449e8a8d9627ba76e10d1429865d859adca530d266697e62a1224f0345ce1234c52fe3639cd12fc9f24e469eee14258f55))
(k 0x3fce540c8dc04c71665793e81b6c59b850922e66a123e8cd425131e50a559921b69339caf4256645d2b62ab44064e63afa8486cc24e57f88197f8736ce11275792a55966b72346db265367))))))))
(b 212
(b 188
(b 186
(k 0x9f2fd09334bb09150b5427648b7cb7d1a6440542849d4a912a5db2c48996c5)
(b 196
(k 0x1551d4a932cb705aab08d9aa4e558a957cb349cea7f96ebd314197312a4b7c08659d42d1f465628cb1841557ca97fa4e91)
(b 136
(k 0x2624ae547d9be65a44ab4d49a824ebab32fdbe70996558384eaa11c4851856f3b)
(k 0x364e12a46f9274d4a95c5b27396e568989d497235c20b12fdbe68cc47524ce718a7fa32afb2c997da44414bb25c8d709f60b14fcc5bec9))))
(b 174
(b 171
(k 0x25adf096c65ae5293e5d9b672d550912d465be6d9a29925a7ea133107d4d4c545e125ba32cb)
(k 0x911697e748c32b0ad8c98a48856b7d2a809b6329ca5b8425aead264e532cdb42c5c455b6969d282a728ba569aa0212780abc2158a9ab2e127e896a6509294bb4c632d9))
(b 125
(k 0xd95db2d1130cc94ac31596db45cfd0935998a9a9968bb7c13ed76aa6a489926f8e60ad62b2db3090915166a2ccaf2dd197e9ee1d48d3264ee1)
(b 209
(k 0x364e13543ece19dab4499ca156e5294fb70a62669aab70d16d95a7299a80c14126e172a127db9c40509619ca13f0956a4ed71563e98a4d9aa1b727315222455a4a8849b68bb150acb)
(b 194
k0
(b 111
(k 0xfd15e66cc4a1314bb1fa8b8e24c9564acec45e765e837ece549241f5bf3b2f5fb132029898a579ca6d99a1174a8fa9f2adae739523159709)
(k 0x12d245151c26f9b7174244edfa27cc32ddae5497e489c25d99ad5)))))))
(b 112
(b 204
(b 194
(k 0x10ae10db3fece9a885708b735ce72b519869545ce1a569737fcaca1)
(b 86
(b 200
(k 0x21ac54d47d9befd0fd466c262a1ae5097ab61a6a9fabbace9a856b5df709)
(k 0x1428145c285028cc55451198ba1a40c24549aa42a624095a7d850bf4c58ba5f2d23a849f642d8cff145729766d98e508621657fc5cd52328bc361385))
(b 136
(k 0x1164d2ccbd9968c86a1194186b09c2a142152e549feab003d28a15af0956856c65ca2b5be6399695)
(k 0x3f4ab4b47ea6a7095a868969b329514c72327292b0dbd954134ea42a824aa5b2b08596a326fa1a1aead434df4a9ff17))))
(b 196
(k 0x1634cc8a8b3316130d5bc37dd2ff0e942566af86fe058a37d6f7f98527)
(b 174
k0
(b 176
(k 0x17742ae7a30ea0adcaacd3325d0a4ac9c42a5246a1a12d94ccd6611a9326270a1a5fa164e61)
(k 0x435671847b8b3c261abbade424fb394bb32ce1309f449031586613e89a2a8924ac5c233091f4ab50b5527)))))
(b 82
(b 188
(b 222
(b 196
(k 0xfabd254ab42527314939665d99a988df6296e91)
(k 0x73beccb244122df5da2682b849a96e04d5da7cb32fdbe82952c9050afdbe8c9c2264b72457666996d50e759996282cb2cce793897124e72ce26344cb4d61303))
(b 232
(k 0x59b7ccb335093033344d6341437cca9aade5596ebba272b12b82a6a988c91965ecad3540e82a2c9d191760b3a8b7d19335aa5497e529973b)
(k 0xaab850d51cfb40ce746437dfb3b45c64a6682ade6296e9a9ce22f45504c940d270c0b7e3a84cd6b68c896cd4d75b54139d199de152b)))
(b 204
(b 136
(k 0x13e6faccb725d2d464cb2ec6196e30cb76f9a2669c25da84c7)
(k 0x93afc9b14286ace63936739964348531db239cb77095474a4eaf9ce96caca29431707db0d665e97e5d92e37d8e3ec9745ce7385427d))
(b 200
(k 0x819aa649e4b712416ee1354c972a1217afd63a064252786e152909f2ecb12dcc92fca9424c21bed540cbf435093ed193c99649cbf1f4a115449b24fb4257b73)
(b 104
k0
(b 196
(k 0x24f6f4a54551d7757c49edeafaf431314426c64c4e742566a2a5a2bf6362a0a1be82dcc6fd7e4e91)
(b 184
(k 0xdfb397ab7ac6d9129b3b84658927396e1886598e79126bf030a531dbe829cea2824ea2df36d45386bec9065e5606b19926ad1d17)
(k 0x37d2d2ec4b541b98df475591496fca50925ac4a1341ca832e5a73e56b62dc5fa5a65a126bca4345664695248996c7afc9d17)))))))
(b 92
(b 96
(k 0x166a937c79194d14b45db2c4993e659525d832952933456610d59b7ccb4250562cacd5)
(b 84
(k 0x8ab252d2a5173f4c51be2ac9d4707d3253e49966469fa549962c824d5a549f58a93ccc2b5266b9ce469a249d966a95303)
(k 0x2b533284ff435314ac56b14cb264a915a4f9b27da1a688fa8ba626a996549244c5c20b7939a61a4359265a2e62893967732a4ff57c6cb16566a8df294b72c4d52eccb2a60661)))
(b 72
(b 188
(b 222
(k 0x2dd2ae13ecdb4653135c255aed512a849766a98acb)
(k 0xa18bd54a932d193543fd6e5dab64699654a4448993271175b9963e91ac50a7a4662869966a9526485d9f52b0df58a44c94682c53598b7cd739cd10df98a1293a770d1cea913b4f922a7b556773))
(b 176
(k 0xdf2550d1be24596c2abe6ba34499ae5babe689ce5486196edf2461ab3)
(b 200
(k 0x4facca9285313f5192dc1bf275991a6695284c34cb1175098a46862b94958699385)
(k 0x1fe20967672849505b1710959a2a969fa5d98a659527d0df3eabe4ab5442484a7d667fa5a5b8a8e64ff425221669dc34ff2fcc95de4e39527af92b2b))))
(b 222
(b 62
(b 188
(k 0x9f4acb7324bf3843c9c248a65190bf7da565b9c296a326bcc45ba0aa90a12ddf6729761aeb3284bf2c5bed510981a5612e85489aacb)
(b 176
(k 0x1aa669531d0ab6591a59c24f715a4a862264cb4a4df3cc4d2b)
(k 0x1bea3bf435df6a7c24e9025abf4292a54decaa7089f2fc3f57e8498aad384cb2a4fa30c7d2ccab255ab3b244969fe65865a1495234a90cb6291a5995291326132b)))
(k 0x1577b3a4fd2ce2cc8d649424a997270ab8496693cad5b0569e52a46c0c3253e5f9c29585bb852b5482b60695659ab1b))
(b 96
(k 0xa559cad4f4bd35414212ff95b2d19)
(k 0x54a4c8d1f4d532cc91c485204992844be2a4bccb81ac6ad9fa1aeab464d532e668d9e404ca155aa113eb36b97658952469196594a354b35b82b532d732ce14ad573b))))))))),
(b 164
(b 96
(b 182
(k 0x4761b5b51d3519e1a32175a321c252bd50936c3461a70b4e6b6b21294854824412760b2b070e3e8e689eecea7f43)
(b 192
(b 179
(k 0x13ac527c365eaa29b6a914a65abeb1)
(k 0x70a945f9be4e8385766ca33853b5215bce95bbf42957e928ca4e98a958f52fd2b31d5276c153f0a55e84ecfc3513437994e93356e5f8e53f45b9fadb3bca52fd151d3452526d9d677cfd530d))
(b 196
(k 0x32d620f5aed4d526894abbc243ad6e075ba56f8fa3a3b0d46425aa9424a5a9adf05)
(k 0x5742bb63709da98a9268c756b070adec65f9ae71a62699a277cd41f577b1ad7094fd19070d1d6e949c6a0a3b0d))))
(b 196
(b 120
(k 0x2124fb84b129409ed97a96e408e6419264baac0ab2fa26b7078fa38d0d1942d2ac7d67a1e0db3d5530d4550f15709415b29d)
(b 102
(b 192
(k 0xa9769b3093d4425563ea4b0503ee3ea60fb8fb7a7e0295bcfc6563caf5bcab1f6e619f25394db334d934ec70d)
(k 0xb72ac933142ddd282984b92043b4932ae125c96e43c16adce534c55059c7aac7d86cece3))
(k 0x123136247094b9165faac0ca692bc9b2e56e458c47d33481097168668b48b86a0a61)))
(b 216
(b 184
(k 0x284cd22c0f89634972545563b996b71f4829968697e45972490bf4b8992ad413856e5513e5092e156bf2a8a13eaf42133f6c88ecfdc24d886cfc773a45bb84aa1dacb2ecfa9d)
(k 0x67a7e2ae15091f43f5da0ab25828492dcd322e1a2f49722e12ab3842adb24d9c216eab2e4d32eca93a4aa21ac50d924aa4cd2ecfa9d))
(b 206
(k 0x1eebbb2a5b8d7505095ec4c0f25ec35410ade1ee71dcaa6a1de84ca6d6a1c3ca09c20d14bbb4e331c54682d9848bd2ac36462af1326c9c249adc5896e718b7364b1264aa72866abcfa49a761b23)
(b 226
(b 192
(k 0x384929725797e25dc2fd0b7558e62a2ab0b4411f4bd5485babdc30d0a52bc35c297a22a9722ced5599b09)
(k 0xf25ea270d03861e4c97255b4cf21567d5e8623096f350a12a4bf2e4ab3c8fa6696e1885f9b30f5ec753b))
(k 0x5ac1aea15e8c27d142bb9562a996188385267d32d7b13))))))
(b 184
(b 169
(b 126
(k 0x6549ac4a52a4425333cae47d2de9fa644254a5b986759b6ab049aaea60a573b4cbb30c4b31cf2668b9266462e676e9026abf3cb8d4a5b93e63926425335e9130f)
(b 151
(k 0x5bc347909dadcaa0aab130cf2a112408718aa56e126491f455458c33ca22ab0b75592e49a7e40854b9cfabd0e32847727c5a142c52ac7743caa49820dc6bb30cfa9d)
(b 121
(k 0x5051eb737c284cd728c449085b9462719b6889be91892c313f669ae6f8d743d867906fa7dde16f214fd5127dca889b6bd)
(k 0x30d6eeb3bcdb37c668509ccb12aca96198e5c861bace55bbb4bd17a2baed4550f6198a5c976549b63bce334cbb848a52e4a9444b70bde54d2a9a462a8924eb4dd2d9))))
(b 173
(b 126
(k 0x49a2473972709d29f26c99126ab1c249a12699dea9)
(b 136
(k 0x119668fea10e9509d670a1e24adc8b06f50a32709d69d)
(b 216
(k 0x142810c4651c232af4491524e9ae7d0b773a9675aac5d98a5c854add563857a1f53b85142699b26692e6f870a853ae9)
(k 0x39d0f2f433d3a5e9565f9f4ed034d424b25c353c8623e8e71f49d3b4ef9da177b0e95b93e7797e738b71e49d49867b9cb7364bf628275cee30b742c624b8f2a148cc724dc367))))
(b 163
(b 180
(k 0x157090c955aa5332fcbb334c31c276a1261a84142b16a952152cb768fa9d)
(k 0x13aeb3b49721a73b34464ab4d646d919e55a1e8cb8c1b29755aa64c86266942162a148ca94e97b154d5274e943c2ad525cb24f20e17197ea93accd25c38552c933d7b05))
(k 0x12ea1274e5049a5ea2cf2a44ad52eb36c4e849d449d5b8f25fb8424d522a47d2e4934e8fe3c81a492ab2e4551e52ecb))))
(b 180
(b 124
(b 161
(k 0x4ecfc19cb722ea63d4614b8f2410a15b9561c29736cdf2ad093d4cbc29168d8df3849d36e7e550a94b8af125868d99682830bd481334e32853a7d14a40a4a70a128d897294e546d3f32d5291)
(b 167
(k 0x2a4c32dc34d526598e9116e0c2a14ad8671a664bafc2df41a49868da12c2b645b92e45a562dcaa4e85098454a74c73e8a12a51b38c2fe6a71a950945522e1)
(k 0x37c122b72ecc72c47d1c68da5dd672b85352fcd9025d5e48b957e2edb24d9d60b726954a530c9d22a7296f3f5bd0f13a619c6639f443d4252a45c2f7)))
(b 104
(b 161
(k 0x7335ca927437d6e4eb843eb0d3f0e15b98e54986eb1c248a4a998f2548611f53f61854b0cb73453af706fa45624658668c243bdaa13e7d1553f5782aabd525f89f394ef35586cd)
(b 169
(k 0xdb2441ca616196e489ce4bafc575526ba4a618bdbd612d90c2168fa4b843d869f904f221ea94e821e9d54b4cbb25cbf2a863c3d094b522e1)
(b 167
(k 0x61afc9112d2a49384a3ad92126196e75a0a989ae5fb544d53b4b5594257646d595ec9d186b3cb63ae1)
(k 0x1beb7759ca5db54274b725c9175b85352fcd919a12ec737c9d30c739626193a57b35aa465612ed1d5f95223254c24fd46db212ebf3acb1364a909d58c25c2ef))))
(b 204
(b 102
(k 0xf521e3e9d68485514b84650551f429a9af6b78caed46c1959a7e9ea8db5479)
(k 0xf53557b46c479861f455355161350f4b8b3e14a2af1aa26af53bd3d3452b549060555bbf4ed325d6116412dc971f57b08b6c954081c7aa5eac902a71ef5649e5eeab))
(b 234
(k 0x16b1843d516668fe5d92e7d2e4410ab5ba125d99ad507ab647d55a565c8eb2acb96a8b13b4bf3d424dc276a1263aa51b489947b9aa23aef2fc2fe1ef73d41ead53849220aec314897279)
(b 84
(k 0x54b3522e72ac5499a75956ed0a9849726a9d64e956f54fc2ad722acf531ca54fd094950f64887ac53f4246998e849eaa94893af7)
(k 0x549da82a44b92ac9d2121231d325525c9aaf507ab25560f5c7aa4bb274b148972f7))))))
(b 182
(b 169
(b 204
(k 0x27451284c32f4e34244b88b184970c266916188a451578a95e98a21ae14ecac7582a54af50a29355a124d4e72dccd37cbb42532c9)
(k 0xbd4cc55952c9088aad925fa0a294b1264ab14a4c956c9276867923aa5a226ca6aa189fb85674d4d93c8d3444eb56d41475225ea84276869598d5ac7aa822a60a88cacc6a828e9d34348a66c5))
(b 167
(b 124
(k 0x4b9a47d4ed2b2dc296825fa3a4d93a37c9d5b884a8275e34829d684a536b4755291)
(b 104
(k 0x4edaa84aecbd59cbf17a122bf4d4e735cb7122d58dace3553b1e4a92fcbd63c74eb)
(k 0xcf5ec24bb354af0385231b5daeeb38605531b5ad5b3ad926a9e435ce33ae123c85ecac9ea5670ae6c92755216e294acbd275773b)))
(b 163
(k 0xbd13f84a6679354eb070dde12152e1759334fe3a5ea85434ac335aa6ca1a33d2b3643363ad52f449b26133b)
(k 0x9daed09314286125d89162850976d5384c99db9cc6ace64848b14b734cc94ee1a0a14e9f4b71a4790b14358a5098e91325c2eb))))
(b 192
(k 0x75a569d324425267a9ee4c97e16e1131c3154a44829fa7a9ee9f8f5424933dd9265956790a93de228c9aa354b92ac991f4679568cb261215255b25fb3b)
(k 0x20b434242a4bb2fd2212e84a4542868e10cf769c3052dccd2fd0d62d4c67a2216f53275fb3b))))))⟩⟩⟩,
⟨⟨⟨(b 165
k0
(b 180
(b 161
(b 124
(b 206
(k 0x25c12676ad1845510d6da02569960ae9728cad77aa4df282658fa779412a4b668926718ad6fa74364a9569be499c709)
(b 196
(k 0x9d0e24093b4f1541b5dc0d840aa4854969e3a8fb6f16b224ad53d523d4614090a6f8e6196448c35d4954f37d3b57)
(b 86
(k 0x276ad0b4126f75495a92d9c5d1415699a8495f04dc6d8d571c67a95a84d4d1b54c7c2769d56a1208b86926db2b4bf2d50932d5337)
(b 216
(k 0x202854dc552251f55c7a95aa9116b785a5bc2d1b55a6f99a128c2ab90a25aa92aa040ad7ee14dfa7856d16ae15b5737c8759caa9d)
(k 0x3ccdd4353c611c46d0adc7a05090f52049d7b85664a54bf42d4f57bd5e6e77a1255)))))
(b 114
(b 109
(k 0x5a5b4e8aa610b68924cad3244119429e41b3a3e9b93f154c9229e430dee7195ac892b36e3e5a92638cad24c5b9b9f459dea9ea4a8f89668a5625dc608b4b9b649498c275)
(k 0x831cd5a529623a9a243c24db02d21d9a3d9269d2d42024fc255a7292e8c8ad4756a689ee86b5c318ea438869f4871d4c92b45b4f845214890828f8b6b39f49d1167ba4a9da3a753ed26c3))
(b 129
(k 0x2562d10a688815497e979953f59c13a45205371d5527914a05d56c0447e02814f9861870d5797e08156c053747d094ace354cec1021ec055a2a4f24490e32820d0c873bd0b4f)
(b 159
(k 0x40a4b670c39da864e95207d9d8bb5327479327225c8a9405251025c9e52337ecf5709d345ee569965ccfc618c0d9d7b325539da12bbcdc2b56a439525c9a265a7f4f)
(b 169
(b 84
(k 0x1ea4510e49d3c5d2147503ab65524996b372e425aa96d9ae6897e6f96b3f)
(k 0x5ccad3f0a1cdd2e8693a275111168893a3abd5533b0ba126c94ad7b9baee5c99415e852744eae6569f9924985b2e49d24d534f))
(b 179
(k 0x5c9e52f07aceecebbaa6b18cb1f16a3ca7ebba77374ac39856ae4cb1e5b26f9a264d3c4072297a76c2aee07dc2cecc94fc5067e619e52b8f8796253b9b9a215a2dcfc8119c8b274fd1069ea9)
(k 0x5868291a569bbbc19656187751e49f5063e86bd42fce24093a3c9934f)))))))
(b 171
(b 124
(k 0xa1a3ea99f41df9d5be1f2b15473a5e40a1a7ba4a718e68f93a1ce68cb4e336613670ef479d67b8754348138c2248f729c639503672e6661214db9cf736ce34e856b9e133f)
(b 114
(k 0x21391093719de98a1a6889d1e50e4f9746193a4f9ea6b92684d9c849866b9d44c5ce5a93e2d4e7364873451b27e131f)
(k 0x35c195125793a13ab91947959c7d1d676bb0ea1d4832e4bb9d8ca17f0f4348727e7527eb93cbdc212e76596a5d96e6887d3284096aad274c31d4b93c992eb)))
(b 167
(b 126
(k 0x11eab2d4972dc4fbaca330c93475092126d93e519ce4396ab30f2619351c42a2f7559268688a8f9e442516a0a229aa1a33a05b275aa4bb)
(b 141
(b 124
(b 109
(k 0xe240d5d312255323c7510425c553881ea3c75155125594140cac2ceb3185b6338f222c7919c3d1255a3f91f4dc48dee8fa3a8ad9d2e7d)
(k 0x9726ca2a3e20843676a2ab4fa17f45474f74b6568f12e11e9338d0156898cad4709))
(b 114
(k 0x176752b47d254a307d2c9123ca4c499ee86a561676d92e7d1552b294eaa9)
(k 0x8c8f4931e44794a579ae5b98632bdc1c4a505d5ebb084cdd1f3e87a9581f43d1d6eaaf0972aa82812550d9d84ad123d2ac9519441a7805c81114963ad9cf2a9)))
(b 121
(k 0x2069e972ec7d07d3896e4089d984554b95a3caa428b0d5683eab4974ac55408ca1c69722cb728d52c5)
(k 0x1af1d1d6152cb4858a59a126b838d52c553cc337cb7434db25cb304face624bb5d0595ab4f7))))
(b 163
(b 141
(b 179
(b 109
(k 0x2c70503ac16a65cc9d854cd2343c1c7495153dc8b1248d418fcfc1e572878db23d4520d5b67246448e24a9021e489314b9204aba0d3c15a49acd1e9e9465590204b3ba3c67a48811e54b37)
(k 0x795c8ce974049530cb333411e41acd5e5c9024fc8f4056762ab42081f49247ab58a648ca2470110a3eab53759841ab4b1294f293))
(b 109
(k 0x93ac432475588e29c98a3e9031b2b412745a0a9e2bc712542ce5524e827993856b14f749e1edb)
(k 0xa52bcf720c9730d0f46c653f4810794990232946cd053c5aad1552e3288528c415259890621e811768a1eab51ec5)))
(b 121
(k 0x564e34090a4bb14653246d92e4a93e5293632b34bb0b91e4e35198a3f9921154b9b67738d9a314255ca811f55aa9)
(b 126
(k 0x3a83b90a9f1fc952961216c85424ad24d020393c8ea4b926950ad3c8ce8154b34c3)
(k 0x121618c5408aacd37ccb0832a5ce619be6d9fa7583161290926bb435c628a93b6c39c9d2493e6189fe45671e54f40c8421e9d628559396639c812748543d3784cad9aad))))
(b 169
(b 126
(k 0x1d5cabf30cdb3ac759525f9b70d2d493)
(k 0x2327737cfd0b96f8b395411671cdd522a57249a1a23c811950b2b1e40555baa652499461534f718f216e555ca1b3f72afc2962a1375494a87b8d767e92e619b6d9))
(k 0xcd6b9525da126fab4212ad66b2429ec946d377e83155a93bf61a6197282996719a2eb4acd9))))))
(b 159
(b 126
(k 0xb136c46dfa7bb342ed06e130c2ecf228e6fadc9b3347739c8528e76990385fab726d066d946589ceb50f27b9ce09bbf67681668fd3dd0d4ddc2a9)
(b 151
(k 0x152f72b455a66a1a3691adc39ce3419a262871a74ad549f484897264918aa852064e1eec33c98a4ed9c4ee1aa1a2a7189dadc794354348e029b9de26c9d2dcc525def3f)
(k 0x24f23b38fa9f8834fd419d83eb358a062d9cfa854bcb738d5b0d13365a363a902439eebba9607d86ccd1b50d8a5047d4cd0930e76fb)))
(b 167
(b 124
(b 141
(k 0x26e851d4a9097558a2a3c932752f56936024a771a97549f4133569a5b68e8a29ef33848e36710a5482750b3b48ea25ad3b6d9020a951927412152f84a372b)
(k 0x504818696ead37ca3274a939c9b4240977eab57e4e93614a98a767bcad2346d6ee1))
(b 204
(k 0xd74641d54a4bbdc9f3f4b747425c79c69fa4f8ea1c31d2dd49434424792055638b64fd39d9226a559b6f795aa41c27546c7d4c95e6ca129593abb)
(k 0x84b65526d977332125596f2b064aacbb8e92e1376caae128c8690db55b247d4252350dee79)))
(b 163
(b 124
(k 0x2a49d38485069478a94ba361529728d3a26695a3c9d4252946c7d42b642138d6ca1a9fa561b3094152e12bb5c156736d233350a2c4e14c5f6ad)
(k 0x4bb64e12b4cd32442592fd23a7e992156d98488ed0cfb464fd325237b9e52b0d97ba125d933384385c65f9b3234a6ce282889c76b958719b25da12f714a4ca12958e2a936ccd2059327))
(b 169
(b 143
k0
(b 153
(k 0x4244d4529e521648a96c89d9e5f6c32fc153099a884aa4a56ca422ddf64e97ebb0b74ba6a529760c34ca0c97426468884d50aa52d450d4a5a926c33c93ae1)
(k 0x384fb5298a4fa14b52ec5d83654a5ba14a970a328496b37)))
(k 0x2130d2ec1273593a7684b848da122369d3256f38e76958b3a6213abb2c68a52a7733058cad0a4f94a1317ea3c9b27cb156b844a59698a1b09629aefb))))))),
(b 158
(b 169
(b 137
(b 118
(k 0x1d4853ec3ee324fa74bd2d4e509b8096a729529089da0ca521dc24fadc7f89d2a4a1154fd48dc213b194a4853ec772949331db2d3)
(b 82
(k 0x1e49d244bf0999dadc88abcc71ca0ce9770a024790e3c93e8899a13f8c8bcb12752d2dd866384cadda6a1)
(k 0x106a12444527caf043adc8a619324993e579429d030e6e30a857e4e84ca449f5898e3549f0d39ba469921d6e30cfb3849718616a84cd0b722c9d5e85)))
(b 135
(b 117
(k 0x676a8aa48a849916724d06948ea9b952629221aa75365371cc9150a74509a24e83aa64811bcc76a9264f99a4890e85075508aa4293205f7ec64a51ccb521c8cbed0139482ab2529f691b8506b9)
(k 0x122b10a250a0a5c8759199a7fa4cfd27cc5464366326a986549fa037d45096cc65724f92262a744e822ae4994199a549024f9424898a2e5270f4c70624ea84cd24448b14eaa5))
(b 151
(b 117
(b 118
(k 0x89284411d48511e50936588e22854b05265230a14ed05ac89dbec6196a529aa4683)
(k 0x4c9150d020e26454998a9d31c2f9124c9228698a6393b4b4614d4c729491509d407157d0c9d354a54ba5a4ca4639499295230997294b2d4198e85))
(k 0x9d8a52e64e7ec8cc50a1a850d31d866c8fa0d993abc934299248841b0ca53153b0f0a1b654a4d98a5496b05))
(b 155
(k 0xc921519066afd0a3e946af2e49d3ec2fd9a5796a51953051420aaa124cff21ca9434c90755090ab95f976b7)
(k 0x2850f15e10b275293a4856e14aa127cbd2249b274b78cb0c4e9425c96e0c925c793aa94b71fe0aa9920d72949a2579429d8caed05)))))
(b 171
(b 124
(k 0x106af2b53ad109d968e22fa0a5897652adc49a0a5fa3a8688343515086b85427515ab92956edf)
(b 174
(k 0x2e436632b39a24088a9d125c8a7a869514f5252865a98d4d0f52c87887915672324888c9153b2d41a125da962328352d732b)
(k 0x172d93445c85ca329d52d0f9da1268aecd7434516320b799a76753f51913a5450f4649d3a95e9fd0e3a42e12a1)))
(b 173
(b 147
(b 124
(k 0x1065cadcb1508fa4eb8424a9da0ca30d5094e8faad)
(b 118
(k 0x364c7425012d4e1232708aa4393684a842c5c29ea3284946bb)
(k 0x50a6f13424ff24abb4345897638a12418bb3a99a8fa1a9f31c1c3278e9377f99aaf0ea6682b56f19405065081c2754bc4cad0752faeccda88852ed8e4dd014650d84a4c4dd42669feb5)))
(b 151
(b 179
(k 0x2b53b3b44d531fc8948c6cabc2c52e23b3754d525a95f05)
(b 184
(k 0x3aa84851375095a4ca465e98eb70932a56e629425d854906ad2ec8c84999549154859ba96b748ea215aa93165a9d)
(k 0x5cadc9d09d20d765c98e549af3b1065c98e5dc9c143193a972b0aa682a5a1429d52e3e09d54ddc5ee7699a866f1d)))
(k 0x19e931a68796e5797667b449f2fc13e5b942ff31c97425a64997a5f95e13b5131d7667c64153134f519142bf4260a689273455e5d9412a467a1aff08589b351d2ed6ee5)))
(b 175
(b 147
(k 0x754ba4f133148aadc2dcea57972d742420e3a4d93e52962579426296acd)
(k 0x6b9aa9d2b50d32c1fe932d59e508af2d49366997050bb8ea1e52a128aa1a1275ca2aa92c4a1a97138289f9d42856ea29a69da26a9294852b5aee1))
(b 155
(k 0x26254b5ccd27a5fc1515344a982159e832466e579be2b4bf2a6462b4a899640a0d6f0d13a05bab57286a0dae48897435a20b742a0cbb2857f19)
(k 0x1458cb64316625c9969386ca269747633054542fd0a13a832846d1951348d6e93845629730d))))))
(b 169
(b 155
(b 174
(b 121
(k 0x13532a51f4952e49f1429392a5cb7cfd1234a89ba7d2323c872e50a61adc93820eae81a960f1732742a7e0970b972b74a8faaf)
(k 0x1534ea7e9a95e938bad3d67919f696a969ba1c25a9da9a6e5fd67434a94de46a5a5691))
(b 184
(b 121
(k 0x2149352ca11f4b9414d70b95ba3285a867ea7f370978298622cbd6ba321874127d0d545be38c93214b92f430c9fb6a82a15b9d44c96e14a7526479429520fd3ca8c8b37cb75ca1ac1)
(k 0xb74e9825c9f68743425d8269a0a4e82ea5f4e92a9317a4a93aa113e96a46855bb841627916261a848b224853a9725192a27e7eac4a930d3ad5))
(b 180
(b 202
(k 0x3ea14c106560ae442d3c89274c9057af72d5f9c2c793a15f2d3270b3b24413ab74270a9996f0c3969f4b95f922a1)
(b 197
(b 104
(k 0x619d6776f085519124e8ea328155aa3eabcb72e5199ddfd2716e1bf853a8fa5c89dadd3b67)
(k 0x31ed0ced270bb4e9522289db8d5f9102561a83579523cdfc13b3b5b9825dd9c34d3a0aaaf275525a94a379763c992b9))
(b 177
(k 0x14328aa48f20756adfd433328327)
(b 187
(k 0x3ab34b92747905bd857ea117e5c96e6493b4f)
(k 0x5ba7d2912b3aace28a869308b579f65f96ea10a16196f0d0c921d625fae4a7a8a9d952474fd35ca92dcc149899b7d274254228cdf274d335cb72a57341)))))
(k 0x286505434a4854fceab3ddc4982a52b67324c191a328295e645674a4e356d190b3d85c694a8a9fc8cea585414657327126a09725b93a6b82157e5cabc79276320bf42d143563293b8e474f))))
(b 107
(b 182
(b 82
(b 104
(k 0x61cd50b0e1b3ccd3f1193ca2266cec1aa79446775b19a4893a242c32ecf343)
(k 0x8508b419a60a59a5dabcc92866686288a645f850dc280977234c902449010f46f4248548c9c9d0855f9324e962668932028ca4284a64bb2249d6198e79))
(k 0x1073b05ba32ff22a74af49c93b04a10875f820dc288a13273ec3d16491465374c95e85))
(b 191
(k 0xf367555354ed43334eaa79ff23415510a169a5a4d9a26698f19099619f65d98266adc574eac5)
(k 0x80c9cfb4a420dc32d20269a5aa898e66c6434e0aa0922628584bb505532e54f81c9cd93853b31646172d9244c921d0d8cc2511)))
(b 119
(k 0x509d424ca1344ea7f9064ca74b509d858479421252e6693b0f3aa9e7f98aaf10343dc264a027d83ee072d0979d9424e90f0f3aadcb9127499525784b9d5325c93a858fd40d0b8498ac1)
(b 123
(k 0x202b731e1f4513140dc2639362dc20d3a3c99b193051e62cb44b54225a8f5b98a63c846095e50a6ea0836506af8c98b09)
(k 0x832fd0f24c9d31c13afb4185093b0f48c954b98eb71824995e033d45417eb856e8899ab5084ae64e4250f2d526629fa8c88ca0d0f4b4c54e85ad3587c2519484465424b90efd3155ed3)))))
(b 174
(k 0x4ae1adf2bcfd1a295aa25f898d4d3d2851f4acbb5b9fb2d16768a5696868cb4bf8f9fb4b)
(k 0x95cb53137d766b92e86a0b0b05dc94c12fcb73850d345fa143256b9c6658b747c9d2e4b51fa5f85bccdc2974260b13))))⟩,
⟨(b 157
(b 169
(b 125
(k 0x13554b4d03091aa482948ae4193e12a871d5214a56e5eb84bf)
(b 195
(k 0x54a42e516e549060911d49974b4cbf52962c94242cdd24191e80a726ba1254b64266e9425165ebec28ab359d3e5796a5f9321cad345477425525156317d394856ee1)
(b 202
(k 0x1096fb65211be4997672a1254b2459922648a1394b5aa97e22d0548cbd4d45ba85111dd52e1)
(k 0x17efb05bcec9142d333a9164cb8491891926a52d4a14ed411ddc25d891c84126a59a8395529391a76e169a1218d5942cbd4d42f66692a4227e5675276997dd1487))))
(b 171
(b 179
(b 111
(k 0xb5205fa55b5cd127c912ec931564f9a24495eb332c2452b4ed0a14b41d5545344933e966c5)
(k 0x3e93ea167af4bb364c5344b532c1270f5e962649b265ca4a309daf59e6b99651c3427d66123390cf58947414cdbe9d83ee357b1b))
(b 184
(k 0x21f3b2643164a709aea88c587ab490a6652ca4bb40c5689f176479af6731870accbb33cbf3248b13b50af4ea2853221597450a0a8e75c68e140ebea5a571b)
(b 189
(k 0x40cd752d2d484106b3285632ee8a95a1ae905453ebb394b52adc262996599af1b)
(k 0x8dab44b6cea3a572543c20e96e907d5699e859b25bccc4b455b38b313357ab4fa95a1e8d83aa3ce94acc943c655dcecd7))))
(b 173
(b 179
(k 0x50459d8759473569bf0d3842b61a5d952c90cd86859e830d3255a5a91729)
(b 129
(b 131
(k 0x1d4244995a9763a96264a1a4284ca153b3255b2d28290a0642a1a4cc6c184a1438ca3993e5ea1a4c9ae0e69326541568a0b950d46c26767a4ca55295)
(k 0x12b292d519908faad2fc18e8769a020c75050f4f2a454d155991a1b0316a4fa022a5a672894b955a5da1ac9))
(b 119
(k 0x16ee1325210a0ab4df46cc722dc269a4323202749be328931bead22dc335)
(b 124
(k 0x3eb9440a4e90b7d19404b50ad48856cb50a32956468eacf)
(k 0x21ad340cb3a6a9da1681b851b10d4a535679ae2469aadd3b46dc2639014a50d395234e4a0c0da6a91be909666487d10eb32f53b48c8d265c2818ad0b3d055a5b8b72b4cf9aa72e140d5313)))))
(k 0x16f0b041b4cb73352650a0a85d1496a76b1a572910b93a22a0a3e94a1e84927606561350f4ae76ad))))
(b 158
(b 169
(b 137
(k 0x1a5c295d7d1721a266bd9a5c21e4af48daa69a5727059b65c2fd3ec45e7695a463a8e1599526697ab70793865235622509f65e8d93edfe86a46ab)
(b 117
(k 0x156142ab244ff07da0e5a85485aa59b4c10b1748d7e2467fafd225990d64b94c709dca65a14317415294dd0dac98e5992220cbb31ca54dc919a859a44c72bc891294e5061ea2e859197ae1)
(b 107
(k 0x34d8e9da5648a1a7dc3ce534434e6670ab6a5a2e48c1417e696193e9a8c770956688910c759b248d26455b54e145da723)
(k 0x13530c8b708fb0b12a4aba2cd5a65e99a26ab12fcfb334d931e0a931aa879b2829a266a2e364e12cc8545e46af))))
(b 171
(b 174
(k 0x8c9965b885d9d2946517354ab6bcec08d6cabe5a679cab9aa284a8a68a820b1a14b39692eaf2353b6bcac9e9a25fa628c99617edf25b191568ca5acb6c820ece7d2acbdace8d4adaf4b)
(k 0x1f5fab53455a3a91ad7394df2c4d927ca29b2bb12b869a2c50d78783ab5e520a1afb5d0fa28b3a5a5686c7436676579bea59fb09))
(b 173
(b 147
(b 181
(k 0xff2ccc94cd0b)
(k 0xcf59cff1a49f464b531c7d26c5695e8c9324fb6452dfe4b942265134299a628ca284eb17043ace529b98e5aaaa4cb2416e9921c731ec9b2c4935097684ade1133ade66e284af23ab32b58ee1))
(b 151
(k 0x2b41533748d2e56a4cb3434c71235992eaf23a5992e4597a4c54149cab5690a86b5c2168a324ad5489a9d513215428698e26aa13257610648d150d15566b7)
(k 0x33daeff2ec2b61f09057b559a5057e5d9a2699928ca1a21a852acb33256ee5)))
(b 175
(k 0x3fe2f052ac7532cd5090a2f4b82a4a95ab4c9096bfd5a8e89f26d9a6496e8ab7c1432d2b56e52893c4e0a8a84ed6ea12b424e8a56acc856ba12e1)
(b 155
(k 0x1531d6bb3c912dcad242918a590acf8ba4eb1c150945410abf2dc9195aae0855f96e832ac48a34b391a8f0d)
(k 0x9ea4a95b651d12148d7e4996a62996b1a266c95693c151508385912b9a4eaba8e9ba1255d2d426470d))))))
(b 169
(b 147
(k 0x16e489924cca4a13fc45dfefb142439fe4f98a55b1245d329b8545427fa47174ad2740e62bf2167ea66938b12cca52acd72fcc394b548498613b5598ac328cd75f899b368327cc534d6f0d)
(b 137
(b 117
(k 0x2541a55614195a428bbfd234a9320554a8eb6150afc958d2509528697ae12cd03)
(k 0x1e48b30d1d094a2d2370a1a8188b48d1d6ac9cff3ec24cbf45a561ff4b4adf66a8d591a06ab0c357a463c97d355233fcfb4b86acb4fb5999b0b))
(b 117
(b 151
(k 0x34cdca1255033244cd42b190a4ba965508ba846924e5a95842c5c692466ea5a2c49942bd0b349a4eb3a76276832cc9f21d0b23)
(k 0x1fe91504c321a61a9e8195295a0a2632d13789a767548c1fe50a3e5a958b9670955490b17244fb4c43bace9898b2b40e82bf066afd0a8695259976c9))
(b 177
(k 0x153233fcaf192cd2acc52d4db0a9439c26aa1abf)
(k 0x86c2d292454138421cbf94aba90a6e7f9c2166d34a61b27314339860d37097f0b474fb4588bafdfe1ab0b4ad9a2530334d2b21a0a93bca64e55b5646af)))))
(b 137
(k 0x22d0512646cd552c7d50c750d28a96a1b0942c24e5a8e9a28696eb316a86a165596ea2850cc4ad07d9da570b0872fd0642adca591a8da16ab2ce5aff)
(k 0x15afd2ccc507faae5a5fb2c384b33141ce2e62966ff2ee5ab72c444d1b2130d0ad4990e5896b257ea3a5fb7c3863a5f9664f4a32c52b45ce10e199a2eb732e2705))))),
(b 164
(b 202
(b 177
(k 0x1b7252a4cb06d9ded665a8e6c9be84abf7b1b72b069a75265499753)
(b 189
(k 0xa39de731fa6f9deafd8d194ac1eefda0a322fccf34ccb6ba1353)
(k 0x18f4255f10d5b99684dad0f4652b070c356e6f89d499325f952848d9435975321a87abe1b70d21e5f9765494a5bb84ef2bb19b583857f15645096145b9665dc66a735)))
(b 196
(k 0x20b8154ce34fc315dc4d59b3eede20a2d1bc85c0ab638d8f56cf737d9f6459b6657718e719ee5d9b6669be82dbe2f0f47547)
(b 182
(k 0x9aa7e8bc351957c0afbbe3a88e6cf751e7e176e33dcdf2c4c73162f5b2829a9528290a153115048695271cd4b0c16d6222e33ed4146505afa8f43)
(b 186
(k 0x96d9cb3aaa49a926fa7ac882c6aadf275ee828bb654bf276335328218a49c34a982a5a5d9be126df2ec9d7b9312947d9be42a1a63996b706d50aee335b)
(k 0xdf125829ee79a32779bf5b10d88d0c35e021bf5b57dee778f38c88cbcdc353)))))
(b 124
(b 188
(b 151
(k 0x4b94acb2fcb138c45e86afa6eb71c64b99663962293855cd634dc79d7d6f310b7b9abf27)
(k 0x2dc32dda73aa4fb38c8e9de7a91e668cd23ccb2edce718a53d4e73bce34ed0465a3a829f67185bb2cbb3edce15b8edddeb250b765c5c1193ee8ec6d6f0a95a86b99ea4658dafa2ef3))
(b 196
(b 102
(k 0x110740b56e5d854930240883a2dca91846a0a99e5dcdc31)
(b 107
(k 0x28ae37098e7499d090f5549c28b20ecd0f5b999671bcd17)
(b 109
(k 0x79b2d0f107949e68eb9ce311e6999f050974a4ce56616b7aee8e8a2dad636356f5de6a425e6f5)
(k 0x1477d8ba16dcc9715c311044dd8e1c279dcd6e66acd0f1375ba12809f65da1e669e61e6e7659deb1))))
(b 208
(b 199
(k 0x5ba747083287d7cb11ce0ca1f490e35b98e7697e669e66f32c25d6e8509aadd0d859f65f9e6f5)
(k 0x385114949738d293ec549ce7a91e7493b0b052dad0f709530511976c5cf31ea70870c95294fe163860a889e6243058bbdd4716e23286e55e64662e71a6e25cd345cdb32ca582a2327))
(k 0x4356b0fb2edce8c9973f3d5050a97aa3a71a0a1ead9296123853159d0d4fd05c0cdd17))))
(b 114
(b 97
(b 188
(k 0xbb8e8cadf404f5494fb09bbd53ed72a4db)
(b 177
(k 0x1c2a581bdc233096ca8a66a3b3741cdb109709b66993a66a3b2b0e969a020be4dd447741d25235c2639b727)
(k 0xb5cad4d104425ea8c870a1d0934c83290d36b9bf1d0d78599aac9e66fa5207aa95b269cde1216e20b84db37cd31264e13ad3256df8ed74fb0f39588cba4e7274ef2a4f34963a70a8747)))
(b 109
(k 0x1c66ca1a379ded33b4db0d97bae68da0ea391d31cd734d0906113b6656f525a22a975166e83909184449a421104c7958c71a434c14b71064ee1)
(b 103
(b 137
(k 0x16234b7ce14dd0d34c3091af54247ba6286a56698ca3790949dc277)
(k 0x1b25b9a64ec644add27ba1a8d82370358cc51949d0d79a12df1b20b879c9d2b42d092ba3a4a4e1a39f64dd2b9884c51d6fbcd5d8db9c4ae3a5d8bb6ca12f5))
(k 0x1770934cf53cc3ccf6df0df5893652a56e11ced7))))
(b 104
(b 121
(b 169
(k 0x16b58d3f45c6fa0a9fa328585baa5053a66f5343c25e0a87a32779b64d5ea8890b3cc58c5c7343dbf43)
(k 0x37dd25b079d4cfb25ccd6f91e8b96f312a41e6e141dbe71a32385194150b3bdce92c9c4b857e0e748b4651cd176f9b65499e8c91f1d))
(b 109
(k 0x7abdda70d1767a9b684b650733c719ee87a6e84858c164ee1)
(b 119
(k 0x1be799ecd933442cf33db9c870e73cdbe6c9ee1cf1b2dd4770a2e9f21620a8e8b9e623273b85178d9f693)
(k 0xc733c9f0e74fa0ecd38cdb3841ee7b6f9a61da73bdd1d3ece945d0f4f870c140fe9d3cd016f99e69c7526b10ee8a8e93cd153d4fb36cd34f93a6c81be368c9eedf404fb33ccd36ce125d26b7))))
(b 94
(b 119
(k 0x49c9d0b0e381a4e8c92620d0c4d0f5b598ebba8e7193b2b00aa765696a428ea32a38e324ccb4664f531c27195216249b7c9d7999b1b)
(k 0x1091437a9c293850da70d3b52b40d8ea90e7709a677a6265839d3e25cad076680b657531c41543c4d41e1234ce143c2567794b7deeb1))
(b 194
(b 109
(k 0x10539ccb4dcef17677abe9b9b6829af1b1de7382956ee71cc97185c26b9a439dc2679a6778f3659ae6da4c0e198b9da67992e82b1c256d76989bd241bea2e726d0557dc2929dee3)
(b 119
(k 0xe18ca5a639c6f34dcef2160eebf2dc9b2c5e647a128b9aa74805d474f936f349b7c46e3a27cb738dc24da4a748a9a4caf96f1b38de6e7)
(k 0x163431be5e8df58a3237d6e63a5ce709f2fdce829325e9264d9ae638a0b9ce33cc935bb34cb)))
(b 84
(k 0xa1ac66392ea542485a1266a36b10f547606878ef3d54358e3684a6ea9216bbab639cf538d17a1ac61f6f3494a9385178da6ebb)
(b 74
(b 109
(k 0x3d6074354d1b2b695c74cd4251710546d2683a8ea1a16a988ed4c2131e6e105a9a3b3742d1b51deb63)
(k 0x8eac50908a9dd3e23adf5898e5eb34cb3d4a1a16262e73d63684a2e11b79b7cb707dc7636e731c8da8685bd6c6bb))
(k 0x1aa4f9ae4cb34c732cf50709263695aec1da679c25b8da562571d7aaa509)))))))))⟩⟩,
⟨⟨(b 194
(b 126
(b 109
(k 0xf7638f23b93240a5256d3c2061a8498e30a167bcdc424cf408de619ee3493d3dd8e5d8ee75)
(k 0x16e56a242b5fa869ee3f4f711e952b58e9f01ee12c3718ad5b9ce9929e232929df0971a16829ee3dc5d464792558e8d81dee344c2511264ab42c3298f053de6eb5))
(b 136
(k 0x21ab70c33dd8e459a24babce31464c9ee4d9ce6898e65847bf4ad32cc329456a2e7ea1682b1d5e852a41dca96995e428e73450d4947ed3c5d37ccb568ea95)
(b 131
(k 0x434e70e32adfa84a02b51055a9225b97a8694626ee9425565db441375b9a48124556112ad4352aa9)
(k 0x114f7054b1dee8c9d4cb0d18b98e698bd5491561840ac4c72dca503abbda6a937d230d03cb44ce1a254e4d2a60aae909de2ea7e156b131cd12a45186976ad))))
(b 214
(b 186
(b 169
(k 0xe33049531c31daa4dc853f063a15aa4dc54db1295b962579296890e5a9b65482ba558eed)
(k 0x16e9482a6decb0795153a28952d130d5a25cc32d4a971bb412ad156a6a465c68ea2a9bc252d4849b8d212aa94040f29d406ded133d5a7198efd))
(b 180
(b 126
(k 0x6395a89204d518e7b9ce76ad456922a9)
(k 0x2dd224e95242b3cc11042148121c792a582253014e8ca4a8a92b4852752228bb47187a4887bbd4af214793444fdce7ea42ad4e8af2d4fd1de929c67aab5213b52ad5))
(k 0x77c25011094050a9f93a548f23292a2ce84b04d21c7013f4f748bb41868531d117b85ba149d7e868abca3274cb20ca530cb52ec652a612d5)))
(b 204
(b 186
(b 169
(k 0x1324dcdcd53242dcd38a96227ca5345da549fb0d0ea909825792a7eb8c0f2c94a8fac7)
(b 133
(k 0x67ac47d4e96f0d212e320251a123b55e9ba14c7017b3884aa55e9b8e91f5092bd0a0a4514a814a146d1f4312ec5d9653705a188b210176a136722a369b9e53aad)
(b 115
(k 0xdb255017ea12ad212e34dcc7)
(k 0x3b44c9964f9525898e4a93b0d4c45bac28d9c698842d62cb2a4e3197610b184a379133e1a814dc1bd464f9fa22b0d5b876c05522bd8e71cf416ead38dda869be699b65d8af63a6f19))))
(b 126
(k 0x2d45593e1e8ca81164611b45143c45174711f4752540f2f78699e5b96a618a215d1b4a98256aa4d50e3619527a95a73884b4cc33b63699)
(b 136
(k 0x41952848da171013f6dec2a7e9910db7a547aa02849fa56876c050968a74568c3255091f55e5d8ca548f240812ed130ddaaf24a869ea32a6eb71e47ea1aad4ec2d2f)
(b 86
(k 0x2a53661c34bb2d47b9a20a951c250d2bd01659167199e25d6a6f84eb2cb52bc7ba1aa940586ed31c1970146d314dd19769ce7da1e638ed30ccf4dd19174c7869094fd0f46d373eda2ad)
(b 206
(k 0xd143a131b42cf738c9b1363a902264d1204795599e08165ac4c32dc7326d3a4ac34c71092ea163450f808156fe9d1b4c12561aad)
(b 182
k0
(b 216
(k 0x37c21dbe6095e54932ed102cf254fb4d42bd0a1e8ba36a364c92aad)
(k 0x4ee455f4dc5595a3f5091c70176842b043470a9d1b4a91d47918527417378f2ab869212bc2061a9d1d4c1081608d143556548ea7b8b72b4af32d3aed85d9d2f3ed1b))))))))
(b 84
(b 224
(b 188
(k 0x4eb1a450b52759e7da122c4a9574754261a910b582a124f9f6c9)
(k 0x43531325294840e756d26cf330e7779da7b8a93a61a71cfc80a929f9674053132d37768ea908b127c7d1094395a3ab442aece2aa7e3a8a0b4522a98688495291254f72edab23))
(b 244
(b 188
(b 126
(k 0x9eaa4b54cd0946525)
(k 0xe756ccca94244e85a2766e0b9322eabe7d0ea678d28595a1d49d7d8fb3f065ac4a9409a25da325a8a9162cdc35213ecb54fe820ab9bc35194bd5b848ad2c4ab2eca92d64a91))
(k 0x13a914fca91524cb2416afdb39ee63ccc1ab31486de3b455324454845d1d4d599abe3f515425332124e962ed9b81d522c738ced22a74c344de12869daad9fc2d2f))
(b 188
(k 0x1313249fc34fb263172b6454cc5ea8eaf9f692a662a5925da2e75)
(k 0x13145c4c52543cfbb38ea8bccd19435474bc3f62e0d156c25aa8a9ea32c754f5312d438e02848ea98d9dda4f4c71d4b113f849fad14661b23))))
(b 74
(b 224
(k 0x9163421a6f3dcb5488b52a5ab233ecc94cd2f0bd768435a25ad04a94252227cb564c6c43556236fd4250d3dd2337)
(k 0x1da9d54c91048bf531768d10ad9152325325f71b31c71a62bfa027b8e346d3331c4cddaf73a87d41463bf51542d1b4266f17))
(b 64
(b 224
(k 0x76a667d32521224950fabf92a3a99244cfc2f4ba548eacd95651c6cd54dd2f)
(k 0x59cc90fb7b95b334fd25030dee56bb4fa3b5ab0b092bb4fa24afb4de7f1b0bd0bd56914f746cfa2b52a60afe266af3a87e9ee7d1d66f17))
(k 0x24291324434adbf95265cfc44a7e2e99e3a8a96449f1145d2d43461ae948842ba4a96ac8c21a495fea6174756481f48aa94245d1d5231b))))))),
(b 164
(b 112
(k 0x8687a7bdac613fc708ba3990236a4631c8153cc3034ac25d722e50d34cd92845cab443523b3b86d63090255)
(b 72
(k 0x192a532d0d35c295c27f9968690d6b9fa82afc819029297e82936718df708916b996b520a869925f9b2499c21c2c76baa42031d40cff0ba1a918bf4349b22abe40ce18f81a64679c0d014569eb7)
(b 192
(b 52
(k 0xd756c050d0e15b954650569254f5f8ad2a4b76c8de25cb7709a45b91e24d5298a1a6597279c0c5b834bdcfd2de9ec9)
(k 0x41ab4712dc7924c990d9385be0ca5493d9629ead2e4a36b8e12a4654756e6911a0ad6bd9cd26493225))
(b 96
k0
(b 52
(k 0x35c553845cb25954fc256d93843617eb92a8b741592bd0349545d0386faf4cb328a4d9cb9474c9414935307bb24e32fcd94795265a0a4151940d2b36481b2de644cf74651132dc35f)
(k 0xc94996a5495a5106fd9c92a99c2469a499))))))
(b 174
(b 165
(b 196
(k 0xc34b2fcb7204892456b2d6a98c24da0603d66d4c9732c6d59d5aaf)
(k 0x54db34b057b3469246a6a5974185ee2aae48d068abd254f60b0315330816f3d9d9555e489120d977cf4f7a584c55a80922d13bc489b25fad73d0915296e81bde4767))
(b 163
(k 0x54926cf364bf26c91212488d24093654a944895aa0b7c073a592e54c24912b5b25f93640b2c0cb549555a05556c25b2af)
(k 0xa966848d536757cb908f5cabd7ee534c9b3642a51a21b67175229297224ab732d2356854e0a65c950d4ac6f678cb20525435360cd494a92dcaaad0cd439a27b96f0357bad1f)))
(b 176
(b 159
(b 112
(k 0x5bae4c712b86b34970510b88a2e865a0c733347a0e728a0d0533492ad)
(b 92
(k 0x82946d51cc911ce9498eb537c5d3241a4bab7045146ae2e8ce95ab452952458e15b95a65936b9)
(b 192
(k 0x7bad5312b454b2cdf18e70b225b97279856b9cb72e4f3b387bccd454d51da7d5c10ecd28cdf5a9961524cd3c5d5b8a52dc9732d7341)
(k 0x1e4a9144b955c494ac1ce8d63a9e4c59637caab9ccb5a865a04a9144691752b5b82ddc2e729585414653cccb4ad7261))))
(b 165
(k 0x46dce6f9e439ebe31d96849be610942dcb95491a4b9be891ce7b97265870b9cdb395524692e6f8ad34493434f784c8c2a5b67092e1445525c0baa6398eeb38aacd569beaf)
(b 169
(b 112
(k 0x152e51b47323497)
(k 0x935c9e4df12413352b960a23a8b4d4cd738b56f98473854b9da64b9466c832974b95b9be89054ad5ce0a95a97ee3529566f805cc3672ce6934c652645d5b80e1309e5a6e72dd7323))
(k 0x1851eb528c4950247ab42b64aaf0d382a4680a22708cf34cb5384c2a9))))
(b 180
(b 163
(b 112
(k 0x126d53849b434c72fc6a89215267335672a8daad)
(k 0x17edf2a454d2b2e60a172c92fcd52cea7a56ad245ce2d4b92b5bf5f16756a5619f052e4df6492289042693534ff22afade64a661ef532a53339d09b38296123cb54a921254a442e54a38b269f23))
(b 169
(k 0x9337d3f54cb73652b16e6b99a869b26f9842dd9295a1a6c922890a4d4c913272214ad53869e17f53354c7326ce2ced32fcc936573230a9955c26c84bb94cd24cc76aa1aaf)
(k 0x2e43855250a1b6744c9148c4091a54972c90cd1c8c26fa12c2a46d520a57a56869c637c17255a0adcad3542b5c264972185aae7434869aa56abdfaeb)))
(b 192
(k 0x1bd9a5b9a4c93842b5fa70a1a82bace515238d0d354ad8497e2a5c24dbbc869c24b9464685f9e4b96a854b9c6537cb764bdc1145d1555a5f97212e5bafc1bd9a4b8aa12ab4d20a56696e6fd3d92f3)
(b 92
(k 0xfd3bca3294f31d6ad2e45aa7eb3879a5cf76492438d6a648732a4d75c9e679)
(b 52
(k 0x1fb672cec93dd3f1c29f8f36499e7eaf47b9be648de659ae2fce132c8d325e753354234a9829ce32424c49349aae72dcbd7e8e737cd52a472addee1debf325672a48d32de75f)
(k 0x114eb2a4bd3dc8d0d2249526bd4cd5))))))))⟩,
⟨(b 122
(b 151
(b 117
(k 0x6724d8148c5305541aa6798ce6f92e91a6451254691244c8d2818a2249e625a6f25d377b8c0a46ed4b48ccedfa25b2b4ed7b4bd575adf685)
(k 0x597e91e419e4af26c69079588a22c98a850794190a4d92a5496284a5c2c4f20fd41b5c935449726ceb27ca52c9526598a9d))
(b 147
(k 0x37adc3f56a5893e6287b8de851b48b29497264b52556e65bb4214957ea12589e682ab44e8da4a90a9b1ee4c96e5292abf)
(k 0x2152f197292a4f976bf3ac4749b27c07939cf519195464ea6eeb24dda9397e62b2c3993a4f9ca4296e464852549f126428d24a8a25aa0ca92121265912c3d8ca4e79569eed7)))
(b 112
(b 90
(k 0x12a1b1b6410952a8da22893954e2188eb49c2c48f48dc256adc826f10d2fd5a849f6759b62b6e900fb5a771929eb3c8d377092a83)
(b 98
(k 0x6c7127419d5a6397e32319284a9276f72772b56d6e55)
(k 0x24ea324c7123c991fcd30d3918da9d0bb4c8ee54838a1d192a4bb25eae5095b3dd374357b1a6389764b8da4e943194d67e246711b55b284974ae4e55)))
(b 102
(b 68
(b 66
(k 0x2ae975b9ae5db84569be3ac3ee5ae136cdf5b820d9e56adc733b49726cbb28e326f0abb5ccf419363852d194ed1eeada57570de869c73f5b97687)
(k 0x36d269b039c65264d96ecf34c19ee32ef3a698835bb841c2b728d062d9263c9365da1c35dd28513e1f651a0c9f36d0e58892ac43856e8336c1d9066da4d9e65))
(b 124
(k 0xb70cf769c26532c9b)
(b 236
(b 187
(k 0x4c9540decf5090e418624c9949b2142dc556790a569464992a4d976711962140964549b8d0d679e65d95a79)
(k 0xcacf4c4a92dc12737679f6759b696c349b1154359e568f20cf8e9945520d2b769e64db2c2dc6d20c99328d74ad37254e215b86b5cf2e1))
(b 250
(b 66
(k 0xa914b7da1a6f26c3f66e5bb843956ef710e3fc71379424ba92429365dc652b)
(k 0x1c6455ad3b079e4132e127d490788343883434e10e34921c3edae464e386a2a7e9bd9e6506f1945f2b42b5d232924872649507a149b))
(b 218
(k 0x418c4386b64c994a11243b596829e4f707dc3676a5a0a7b9c485)
(k 0x434195fa1561a79a2b7f3dc2323932892898db53635815dc8507e9bc920621c892658f841a2638937858c9ef4b0cf1c84ab5cf2828da428ab5b))))))
(b 192
(b 90
(b 42
(k 0x6fab4f72fc679d67ba9433c921194be15672ca4cc5)
(k 0x92ad0a38c8de629c27b84f9e45931526df0ad0792a328b23cb5c1574d83c953489f1bd5724cf7384e224ec51955724893a4d6f63c4bd9d3b6052b0e1b3d5cb2b7))
(b 98
(k 0x37c17414992b47192e549d74920c106550797a3288a26836388ad2647a649bc2dc25348929b)
(k 0xa541b24b70b16b97665936418436c2269ee6f3856e55055769a6106cf3b46d5b994162656f9c65295a6481552eed2fce30df32b24eb2b6ea2b4973249f3ae9279)))
(b 202
(k 0x37b5ea699314593a45f9ae3f9265185e9bd6e8293265994491147106bab6f66585fb7ccb33d053288a790b736d7e6f99e4d88326dc20ca512b4490ad4b9c2594998a85)
(b 90
(k 0x1be6f05192a4ceb14a4b8cb190d35bbdcc5)
(k 0x4d1b49284a4ba323f89a0dee1394cf5ba0a6526c17e4d35ccb2aa647111435ca24c8d2249d620c6926c995b87eb7ccb23a288d224adc9a146a996e1b1525ba3a490835f9da1bdae70af47295))))))),
(b 118
(b 117
(k 0x54b6cd335c3de0a989aef538ceb3948f0936dbcc4c5ce82a4e0a3272c51f4753145849d4ae77984d9bc731d67ba624b10698a4e8714f73a7e106eb3cced22eae39e4e8f9a646e1)
(b 137
(k 0x1daa52d4a9127709265aa0c6716a7b91e9b3f48ca6284909858ed7ea4ead)
(b 157
(k 0x735a91e5d90ec724c5db64e52b44391ed30aba46c72b5d648d4f26d312b6167ea3e0676ca949b2b4fd2c4798e6699c688b1e4ee1)
(k 0x10909b54bad0134c719ee76c64e507fb4dc679884ad50d464d33dcdb758833acfd3b4b536d1f70c1431c67aba8e18f572b4674c6161c269d3d1f7e95213643aa50934dd6f5))))
(b 94
(b 180
(k 0x1193dceb1ca759c3051c2499093ad8e98a3e86b9cff0c32d4b2339b2829ca54a62f5)
(b 159
(k 0xc3344e718d313850d01cd6ac721e0a1ea5a7083d739eaa9)
(k 0x12380d5c529349537c47d91769fe126ed3d4ff4c6ae13176b5cc3a3c6438dce0c29379c9ca99851e5538fad6b79fe1eaa93ccd7a386fbcd5393870ad4bb2cef539646fd)))
(b 109
(b 58
(k 0x3b4d772a0b0b3cce71cefd3d470a0a769ae569a67192553d6747d4716a7095a69c9dce123abc2cff51d3547cfd7aa44868ee384b51dc6f7389ec9d4744d2b8287bc8cff4c43dd22989da56d3deaeb)
(b 46
(k 0xc74c4b791bacd70eb709067eb9c0eb9899646f5344e513176b0a739fa93c7c7f9ae769c67e9e634c832dc772d509395ce079b856f3115ce53f5eb67)
(b 76
(k 0x1ce7aa44262ed1a9ee7392a93adc4956e6b9ce2892a1d630872c8cff5b95a0b1a848bd4eb2b41322c9a3acad3d4b716cfd1ed3c988ed3d5221e9c2258e53d5fa41a4f1f)
(k 0xe53f4eb3d421e3e799fe2a9b2b7))))
(b 97
(b 58
(b 96
(k 0x49ce134cdf51c6f9e67aaab4f0db3854a569ea6f9a70d194849ea7fa1c769eb1f)
(k 0x729faf73b5270ed3d4fdaaa4e2475751d27868fb3b63e593cc2b5da4d8fb38cf330c8534cc60df99b846530d0e83))
(k 0xb7244870d27ea4e8590a5112424435194130c485058d13b4f515ce52b4a34f08e8c5da7aa120b786e149a7f92a06a188ca7ed4d6b0b7769fa73c8c769ea9134a4f1f))
(b 115
(b 190
(k 0xe305189a3a9885a94aa69191d4c4b734bb41155a71b9c3e83ebfc512c89a34a124a82d38d220b531144490944d2556ef5)
(b 58
(k 0x1ea289fa7595a51d544b20c7695a51cc426dce769ea1c709344734889b38cd1415d687)
(k 0x4dadc9139c106e135c65058b725465074ff134a34f1ee739da98898a1dea1beed131439faf549c4db9ece2d)))
(k 0x384ad0b7425da729d61d6450b49b31dce873ccd7))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x40050100100000000000000000000000000000000, 0x40000000000000000000000000005084004c0210040100000000000000000000000000) ∧
ClosedState 279 (0x100000050100100040000000000000000000000000000, 0x40000000000000000000000404044404004c0004010040100400000000000000000000)) ∧
(ClosedState 279 (0x40000008050100100000000000000000000000000000000, 0x40000000000000000000000004045404004c0000000000000400000000000000000000) ∧
ClosedState 279 (0x100000050100104000000000000000000000000000000, 0x40000000000000000000000404044404004c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x100050100100040000000000000000000000000000, 0x40000000000000000000001515444404004c0004000000000000000000000000000000) ∧
ClosedState 279 (0x4000000000050100100000000000000000000000000000000, 0x40000000000000000000000404044404004c0004040004040400000000000000000000)) ∧
(ClosedState 279 (0x4000000000050100100000000040000000000000000000000, 0x40000000000000000000000404044404004c0004040000000400000000000000000000) ∧
ClosedState 279 (0x1000002040040110100000000000000000000000000000000, 0x40000000000000000000000010004004104c0000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x10000000050100104000000000000000000000000000000, 0x40000000000000000000000405045404004c0000000000000000000000000000000000) ∧
ClosedState 279 (0x100000050100100050000000000000000000000000000, 0x40000000000000000000000404044404004c0004000000000000000000000000000000)) ∧
(ClosedState 279 (0x1000000002040040110100000000000000000000000000000000, 0x40000000000000000000010010004004104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x10000004000050100100000040000000000000000000000000, 0x40000000000000000000000401004404004d0000000001000000000000000000000000))) ∧
((ClosedState 279 (0x40000200050100100000000000000000000000000000000, 0x40000000000000000000000004045484004c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40050100110000001000000000000000000000000, 0x40000000000000000000000000004004004c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x100000050100100040000000400000000000000000000, 0x40000000000000000000000404044404004c0004010000000000000000000000000000) ∧
ClosedState 279 (0x40000008050100100000000000400000000000000000000, 0x40000000000000000000000004045404004c0000000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 119
(b 102
(b 84
(b 186
(k 0xf7264d92a49f32ccf46c24db64ca363a9eed106f3449384a4a1d5eee3)
(b 96
(k 0x39cfd1d526cf0266127b9fb4f4647591a1ed93ec28cde4f8ba33d2671884b8c14e62fb689531b)
(k 0x593642d46ce31d49f42c345267191b38c5a3ab3c688de4fa6e569c6548525facf3ecd1264f3499ee7d)))
(b 74
(k 0x11677537dc7d234052142cf34dcf538c4063e7eb64f71540e7a9c7d0b49884b8cfd1fb1b3dcf9465b20d18ea331b54df6910ea2d9c69da9e67a321d53b47ccf53d2717)
(k 0xde9b9ea56a16232d9154cf15ad142cf7a9a9e0d16ca367742cf753c1ceaf2cab4e39f8d93dcaf26c6ca76a933c7502cbcd5aa7936678ead132e2e29)))
(b 86
(b 204
(k 0x549068b24c8ba0e2aab46d27c20e8b6c907568f4195461887aa8ce31d48327c7a24d1911771a36fd0c49f3c8344fe3d56a64cf)
(b 84
(k 0xe35ab2419ead475267b9a26590e20d52bd21224c46cfe49a0e8baa4f72289b24cad2e8e3355630f34f9526896b1b50cf716a4456a867a9c69b9073cca9117489fb3113545eb69babf094663699)
(b 74
(k 0x47d463a97ac911f848de4b91b24cd131d3e1ea49cd4f745d433f4cf54a445187dc6ce324d1748a4699)
(k 0x1527ba12912bc5a9465793f1f2460ea9f2b4a948c1c41e2e92a528ea624fa6e3a8fda191f2bd313dd071095696a639eebd998b52a4998d845b64ad8582b5b264c2c8f96a54af49f306c651))))
(b 82
(b 96
(b 194
(k 0x24a6f3cc3ce3280a4a14ad94ddee7726c2fe3277a4a7b9a254b1c22e849e6f746d615497e2e856d52d968b8c4d8f20384119254a121752492399d239cd338cf337cca93)
(b 74
(k 0x931a284a1637ce783a2e7b9f271ac44c5d28d90745de62368fbee1263a7c1eef56ca2e5f99ea9)
(k 0x84a3e8d925071523b9a263ba44ff1eb18f54fcf93a686ad81260fb1a7e4991a2e0d1589244d85a26ac67d83d171041d0d1589ea5498e718563679)))
(b 120
k0
(b 100
(k 0x1543d16c77354932fc24de621ea571a36c91947183e5c6550aa22e2e7a8f4e96c8ca2dd0f23cf34251749c656a83a5ead93dc4056ee339d9249cec25dc66a9ea2a487b8ce924d9279)
(k 0x1b27ba7c1e506288da9313b71838e1e43d0931e7f3b58c3dc5b276c821f3b6c97ef534434dee619a2799de73b1daaaf))))
(b 126
(b 100
(b 194
(k 0x4069ef33dcd9084bde9e4484a9b9092a880b0cf33f4bae3)
(b 204
(k 0xe93f4f71077391edf46d0930cdb0e946e0e7ba127eb64121a8ade023dd1723dfae3)
(k 0x109a9a0e3f4ad464771fa7a9d2849523d918a28fd3d0f46c6c9ee719522a5fa3dd0fa193e212e33cc9f4663679)))
(b 96
(b 74
(k 0x16ab10f33b98e9f07bbf5c67aa168daa41f842639e628ca947c8a8d84327cba93)
(k 0x2d15c5d35498a7c7b0e37baa424cae368a950c5a71a361d23550d0b2631b494ba17ea514352a3e8da4c4266aa19eea9229e447dc610971ad438e128f9fa92a8643a4cba6a95327))
(k 0x56bbc871ee71a12738ee7aad4799ee739ea9f10939cdf3ccba1c65d3c856c9d0b288ef4dc514cc5d21cd545c39ce393c7cca93)))
(k 0x13fb78f40b5b249986439164d9b455015b4f548b45d464876c9267da24651e42a9c64387704bc8e02458f2e3464f516771955b299)))))
(b 109
(b 194
(b 82
(b 126
(k 0x4349649a949b2c5ded940440526409facf2fcc74444e5368494a1030926d494fca5718f74250563841c05094147926526d3)
(k 0x1e5ded30f76dafc7792acf24c1dd2e7181e1c6991dcaa3c926212f734493184892547934b641ee2d9c649b4e1a6d83bd4a5b24db2126e73bd9e91))
(b 98
(b 190
(k 0x84d4c1b36446c8a911e4126cf365de2127eb4dc663b24db13384a3633dfa8688b406a669)
(b 214
(k 0x19e931847928c3d31c989eed508a638d294a447b9ce679b23f5c6c907e9df0b405171e911425013caa6ad)
(k 0x1b6d933cd30d36cadc699de6d99e6ca442bea685840b556b4cc1b2027e9b7174fc7a0d3914ccf222522ad)))
(k 0x6bab5170618c4d22a95e568c23c816a0c5544b643645534cef4c8a48ded31a522c9069c247933cd92643dd0938e1a3b954db0a546ce316a444459e849966d9a66eab)))
(b 179
(b 131
(b 102
(k 0xad0553a8fa06f569ea1746cd1388ad038ab6163a9561740cec1a693589ea0fa931bc91a668ba7e394ec4b35481569e43a9aaa7a2e65)
(b 110
(k 0x1160b8ca75049c1d928da7e5128c4ed92810ca910ca69065cf5ea0b4758d91b28e6e79)
(k 0x23e2d56a9e1bc0b55a8d9f469204551d4f228c6132cca911ea69876a36751a4613bd0539d0d28c22db293648408f2258d2289931f1aa6492234d3d071023e8aa38ced5a95)))
(b 180
(b 141
(k 0x4aa9e9a99c91095a7c8c3e87a328af3aa6e2cef5324a2a79228b14a5898224cc14a9c69b8fa4487aa6f3d4fd56790409f55e3c9221223cc7c6a9234f1552aad)
(k 0x53dae952744886995b4f1e4f54a83cab4c3344e34eb54c11d4ab083294f57ba0a7e9ce56986c903ea5dae0714e92ad70559db455a3a9566494a2b49d618609e4c307d3b9269d1541f53ead65bb4db))
(b 173
(k 0x519aad7099bdd317192248e1a8db4c9f3bcdb03c90644b5d3a22e3d1a455494914a9b6344b1b5cd336d0f1293443d31dda739c6699b73b3e992ad)
(b 201
(b 141
(k 0xab245eac90eedb4047f0793a83a8f522448fa578838fb3b46d3758d56d303c95ca355916cb126408fa4aa0e1e522ad)
(k 0x354d707abcc83a8d965a98eed38c083a553e4eb2c6731c91769c63b441d3e95123769f5aead3bcc909d3d5aa868ea5585aa9ee31233a90652bdcef64b4cdb))
(k 0x1f55f1f244752f4c3304c914930d9213f659871b76af60799bc6c41ecf2354d2f43c2cf2983a968dac697a66a9a6f5f5edb2ab45cd5)))))
(b 169
(b 167
(b 141
(k 0x4d44ed35aba0f2354d4b4dd331356da470f4151d3e5150ed4c6669b93353e52489299aa3a12363306470b)
(k 0x7797adb0b1bbd4943d330b9c1e664c9632664687cd5a6c92dcc326cd70d74896e24632a44af2649d2dda6d511191a6a304bf09d55b0d294d4b731e16ed))
(k 0x48b5c5285aa166bca5da96c05151f2ef3f487a2a7e93a3e8859fa9543d152ddaa13b52c3d174cd0b4541ae5263bf592d3085aad3576830c970b2ad264f98e7e922db))
(b 131
(k 0x20a9d1a49341c74a5301444db3f4859fa76a76829ce1573183c6c77a0a2c7074edda80c34498d2408c93c88fb253b3552a5aa9e448559923a9e54f1265aa9e65488750a46524c7953d3af5)
(b 143
(k 0xf5080a17677ab653741cfd45cf30ee559f2889fa94a162171f7abb4c7)
(k 0xc75aa1a3b9868dbb4e74a4d940413eb14b5b26598eef09d6a84962286b5cc316eac96a8589ec3586cb769de648b09dd3d53c47bbc0f323b393a970555ba16c36cbd4d1))))))
(b 169
(b 84
(b 115
(k 0xd31ae6f926699f63bca4db051d066a4b49b524d53b49322ca36fa1226dae909a6f512e48b1c425925f90247a2ee3)
(b 121
(b 147
(k 0x13324c4fc5d2535d112c42acef370915290e499169693258ca4489564f9da519e70d1351cd5648946929aef5)
(k 0x27c814ccfb45db28c9da889a2739e6a535c97087aad1e999224ba1627ca0a4287a94fd25db2ef0ab429323a852b6491a66a37a98edb))
(k 0xc90f52651724db26898ea5354d3027d0aed40491354fb6f9a218986a444c926103334ea0ed5215a6b1)))
(b 99
(b 194
(k 0x1be93329827187a1aab52fcc94a848b6450d5e489364cc5c37d7e57b550b4f06faf6af1a4656c89364a225ea7f370e3699be6b98e1aedf45cc75f9a26d86fafcab27c14ac3459e684abdb275)
(b 204
(b 186
(k 0x9d6f982932bc4868a6b93e5897e689a66da1448d4a909e67eb8cc7)
(k 0x87c84df085618aa2dc771f4936f93a6898eed3ec2ae7e4293a055c8dea992bcaa4a8993eb64134df4c96a6d9a6144992052663b245790638c95276168396a13a3890af524ce35b98ed5))
(b 214
(b 186
(k 0x1293046aa74af2646d1453731c3d16a9528a6da2aa5986808a5909a6848a52c4bf2bdf285)
(k 0x445333247696e8aa428486aa743d194c7214bf486320d35359d217ec8cf912a31c933b592b3a7e5793a05c95244af16e57a15ab0b))
(b 74
(k 0xd5c4c2d2155d773e45baff171217aa4685a2e0d29599c1c21d4936577859f290ac64e86fa462e9197b37)
(k 0x27f0b4cc246626ac1cfb0fa3aa0e9b8ab07d5ec1cd550d379987db18d5254ab2153745e1651)))))
(b 194
(b 181
(k 0x48e12d935c5854a4d9ae4896e51b7cd1)
(k 0x30c61a2e4292648a6abf31ce334c14ad35a879b6cdf4d526c93bc2dd0a4998e589465a92a77852a1448ac4c728c9569b54186993054a252bf264e324d565198e30c45d4a619de6fa14a34055ed9))
(b 204
(b 102
(k 0x37c854349311e8094a6d93ed934c11549adda6869de8095e4c52924cd321586d5)
(b 90
(k 0x14a6d97e55982d92dd01109579f66a97e76936589465593ec3052b5532d3)
(k 0x80843cc48f6fadca3424ef156d327cdb03ea3c9f36c3d1b55e1ccc11f4554c898c3556c30d96188b91e84b7cc3499a614a997198ec9)))
(b 214
(b 186
(k 0x126c9204911b4a30d32de524f946952bc6a8ca49a7436d5e4c97e2bca528c9f26c936f9a62a6f9425aa85)
(k 0x1875342bb4912742654a57b644993e4c9c6c93bc77842e62856fa0e5a81e92b23275a6d5))
(b 74
(k 0x3553a5593e51c2c354ef230d59aa1b0706dafd565193e5a858b7cb52ddda42d93373ec6f9626193e41d375a9b66394717)
(k 0x4cdb264a1b0b0d53ba1a64c8cfb1294de2e8785ba4c9f20eab28d37998af30ca3858156c39f97e64c2cfb4dec651)))))))
(b 141
(b 112
(k 0x1192547a4ed3c511d4ab13f3a93a569264a9673551743d0a9bcec1de6acdd1724d0a4a8ab27)
(b 110
(k 0x4ed3d49c8749501233070398595a4c8d293a6e2c3535ed3f8c8af9f57b2460ecb14a438ea20eed3cc9507948e62694059671b4405c92488d20927d324a293)
(k 0x1190f353d271e63285a94fd33c9131c3a90243a024e84d3048526527065489d49d49ac40c6fd4e9223bcd149c29c64914c98219e9d42c590f5272644292a916584293a3e9e52724526ad)))
(b 133
(b 161
(b 111
(k 0x23e7d53c292749502c9553a1643d3e8825792b3b0ab838d2428854c84f9f4ab18d4f169e427d2a67a329fa1642d5651)
(k 0x58c7d314449d404c7294c10d2558fa60ad4af03ac6d075592a4e9825796a9b98ecb))
(k 0xfd28a6293a32f34144e8f248a4ee315a0ce952bc9d1d5c658b54ab2ce56a326d93a4f9466594a58b3c13b8fbf5255683f5aead4949dc7e524c5253f47d33c7ec7e36fb))
(b 125
(k 0x48b2c7508cbb55a9f125648145af1f41d2a659deb5)
(b 153
(k 0x2623da2eb524cc34844761693a32d515acf)
(b 163
k0
(b 137
(k 0x4591722c699ea92aa902ad354873ec7b1e6262ab27d372b5da6a9f6cb0ed65845ab64a8b9aa79a4c246367689da4a83bed5a9ba7a8e9ea6a8f6b5)
(k 0x2b4fd18c1d59e932bcd521dbe929a6b136cc3474b532d154148da6228cad17a558ca933559e9296a1567a96c694dd193043ce3257902a7a146093a858ea32891ba55648a4d96ed)))))))))),
(b 192
(b 94
(b 72
(b 194
(k 0x549e27598e848d9385e6a51ee849c279a1a49b7c799be709ca84b5c868eb37cb5b99b25d51b31d111d6709be84d4e9ee7)
(b 218
(k 0x619c26c89f79a94202f39a9eed70f342aa276a327f98edf13e76a3a7bb9c339866ba6a35d224a9521e852b64e73b4d74fbd42a58e739c268962eb)
(b 242
(k 0xe10f34049a8c9ee1c2c775a3ea50e53b66a7b9fad70c79890e51e1a8fb7cb99fe6b9c28c9eeafa8e1c26c9369e134d98f90ef5)
(k 0x6f9d6729c2639fa43854b34df36487738e57a934669d67aa5439cf53acdf0c385898aa5d6a5268e74ccfa01f4f4ad9c0ed989c27a8e775d3c9a1ce75d3d2b47))))
(b 68
(k 0x49d3c0f0ed498ae359ce3f9721c2f13ccff39c2e6c29abdceb52d5cb39ce86b2249ab66ac9c738a50f48525de65a8d53d4f7618c72950939cb13ad293ddc213f354a42d6bafd4644669e7ebddae4d)
(b 76
(b 137
(k 0x84bdc8ec7c26291a7847c4a9fabcd4294ae26a121ea3ea3c644763ea792efd0ed4253e5a94a4baac799be709ca8486cbddcf27)
(k 0x930b531cfe3590e5db9cd930cab9c2848d53864eb3a3e4b82a48956548c325c3d3849aa50e73cd766396a2682a1690e03c7b92641c9c7d0544d47c872ad86df))
(b 84
(b 62
(k 0x3d55f42d6f3fd5b09197a828e90a85d3c39dd6b7abe7bab68f86193d2f21473a7e44709ea619ae558912adbe3d4a575d9c27e3a9890e559d747)
(k 0x1267f852351be499ae55904952145290a398428d4ce4f95625054a44560a915a44ab208ba2a89339a3e394df39d1f6497215))
(k 0x2b87f152b521c18c1a7a85aa537c9a429045287e2a952638ee2289335c2d38419d4a7b9d6739eaa937c9a15)))))
(b 118
(b 84
(k 0xd934c7f414f33b4eb0eb549da798a93cdb2162eb27d2770a9427ca5465b2639d65696a0a57baa48f1265298ee169b9c5a841a12ad499ee4585942d27528ed3d4e73dcd34f91ed7)
(b 98
(k 0x1342539c10615709e6428cab71ea5290e8496a739d61525bbd5a631ca524d053d406b4f348ca42addc261)
(k 0x6b8175753d2736c59194126db79825c875ba6c16a4e41962a527c93195c23ccf534dae61)))
(b 76
(b 190
(b 167
(k 0x64479254a92dc0cab7709ae06a7f54a444c5da6c96e4a9469f)
(k 0x35c4fdae5ba7c2de027eaa41fb5f55c92cf8df2dd5f3f6d69339c2dde28ea1298a32515535b54f475314f95f5ad0959d5353c51f1ec2c7526ed))
(b 226
(b 157
(k 0x6ba129f21cf7045938e66b9ea6aa4cb51fa759ee728f74c5eaa9)
(b 97
(k 0x12754a56929fa156a586bc449e1ab0bcc3f64a849da6b8f186bd41560baf87282d610964e21dfaf7)
(k 0x39612b0a02699ea5a8ab49ceb2bed3214f37ba943ce626a96a0874db0dee92b7cfd1e61d69129495404db3647bbd4f33b55242986b71ee1a6f13953e6a96a7a9dad7)))
(b 214
(b 109
(k 0x7bbaced212d734cfd1d672adc26ca5489064f96e699fa559cae703f8d525195221fad336556f5)
(b 136
(k 0xb73aced1a67fbdc35e327b96ef50a5429564aa4a518569c25dd14f534d26e7)
(k 0x10939cf7344b512a689164b9565186f85af3194f530c3d52276b5d3f310932790a5ba4a1eb092dceb30d273091939c9f4c4d13f5252aceb2dc9a87)))
(b 250
(b 70
(k 0x13f55d274896e7b9fa9313f55c229f0f741a4e7596ed50af98492b58ca57cf749dc20b732a464a87)
(k 0xdb66ad6aa90a6998632a4cb512a51b54254c232986870ab7aa7e3087a41a8e759fa282e71864ea9))
(k 0x87114156a986a321ceeb46493ab87a3ce4e7f83cd226bd5d3f57cd52d4871e673c9cbb73)))))
(b 70
(b 97
(b 190
(k 0x1e27a9f4e73f4410597a9e2790e142465c28f13d6d6adaa69f870bc6ae91)
(k 0x36f22f1109c8bcc4a8f21eb4f4fd5748a4e0e158a453330a1c5907b9e6ae9f92a25a4d2569e93b541e27ba13919f8f72146114a729da7a9ee91256ae1e76b1dc611e75b080a15e678dce4f0d))
(b 103
(b 72
(k 0x1ea7d13555254851fe7a9ce8718c2a6911f52fc8ab63cce71f4f537cd7aba670d)
(k 0x35cc6251ae4909a24a14a504d1dd27435be02a77529ea4c5ae792dc95079adc79a9431b5efa16ef33b4633d6a291))
(k 0x1850a4ab54910a5309a24896e8703ba0c59528fa1c2614a9ae5b8639cf09494f50b7a8cc4d724a3b5ea73c7d22b5)))
(b 58
(b 97
(b 96
(k 0x49294e734cf51944b61293a1c15069936ce938056ae9fa139151c529a66f9eb67248cb0d065789ea7ec7c1a7277b9e6709da6d830a94657a9faa9)
(k 0x87254255fa41a669389232a1a8f9845908498f2210e571650d8ca8eb3843e45fa548b3bb4f58584d98ca953c732b473a1e4e79))
(k 0x136689843c8c268922870f54d95a478df39d2a558ff39cf50d3318e630b5d22b51ea26ce70cea52b4f53c8925587ab4ce13fcad49ceb36c248f23dcf551c9a75a9522a9))
(b 46
(b 226
(b 96
(k 0xa5058c24c27a83b9fe7a9854a2c2f3424e73d49a9f4b4c71ec35dea75a1273ad41aee57f9e67381bd4a6135d8e12569dbdeaa9)
(k 0x15dae9f0f7859ce7590e610b7709ca799da7a89a739ae8534410ef55a873c9ceb3d4ab548eb3dcf54c4d13cced39d3e79))
(b 190
(k 0xf55ac769ea82ad6911f4e70f1869fe13e7d1941bd6e4fa45eb85)
(b 90
(k 0x28ce1134529ce4896e7a87a6b8c335c39daa5726ced384c29f)
(k 0x1ead52629f18e7a94a26a4ea91ea52a3673a5a63a4e870773d4b535c4d34662638e73d50e39c613cceb3fc4d2dc650caab94a26bd55291))))
(k 0x15b30ad67f92b1f041a4e9e3e8b214f3095c7fb22208b284a4d0a1365920c4b14f6f9ea52a7c39e16c883df23453d459a7a4cf217)))))))
(b 72
(b 222
(b 157
(b 214
(k 0x5c90a5290e1c29f364b52a487468e121cb5489343cdc2699ca52a128d9d61e875b8c2a5d6c735cd922279b84e546879b84eb42c9c75a4a1e54770a124782a5d6c788831e4ee17988f46cf32a59a95)
(b 46
(k 0x2a5593351f1e495a3b3f0eb9789f236568fd5c31d523dca321c9b5ca36152eb3cc3cd72e13951b27)
(k 0x2351f31cf52141c28593ae413e5d5ca3e34c9f2d4a90837098e5a8f284ae52a48884c7ceb3dc3aca5cda3272a12a9a37274685421d1f24d272eb1228ace549aa49)))
(b 137
(k 0x34411afb3f5093863ef1354b9494233354f9f68895292888cad1f70bb42d636a4a9e9ea1226b1b426320ff48b1d098fbd4f3079d3eaa7fa4e49daa3e83ed9d5249cf33fd1a1caa527d72f7)
(b 167
(k 0x234eb23cb727c9305ba3e3ae10b77fc9484a6661a8e479c31913559e664ccff53e56f7070a8f1d338621fa9327ca93c848b8ca9365ff1f)
(k 0x1a68747cdb3ece536449a12ed2e4e13441eea9468ba689e6709aa1c2eb3b4f35c86dbdce534d2b49a3f050e14aa4a5492134ce17ba3e1732b2a52547e0a11ecd1c2b93fc85354c34d632b7))))
(b 242
(b 167
(b 190
(k 0x3f56742d353fc4d616789be9896e35ca9495ff5709f42cf29792228e6a122e32a4b735dff4f0d7489fa32a365bb1f47)
(k 0x1311354cd0b46b23572e56723a1d66f8696a70a4a1ae9f384b598cbc8e91a86b23470f78591b9293e75a22354b9234ff34c95244b71fe9aa8e878c870c751942ca337ceb4d6634f))
(b 147
(k 0xeb464e13dcff0a7bcced47e367b8eb4653349c3ce4ef747d4786a7cc71fa8c9f68d9ca759eeb51e279a3a809ee1099abcce586870bb63e93)
(b 137
(k 0x127350e53864e7da6a80a3226a7fa463ea3bc4b926a8fa324651f8e91947e122949f2d4b725e62ed04fcd61a5c9a27da22f3079ae666939fef7)
(b 177
(k 0x70c351b474bc3dd6a5c9e670c9c28ee15c96a54add1f10d799da7d9ca69a3e93)
(k 0xe13cc2d0a948d9c3ce4b4f1d679ae51f1b671936639a26c9c25ca8e7d9e28f88490f4f2e51f7687fa1c2d4d4b93854747d6f19)))))
(b 194
(b 157
(b 94
(k 0x3863b9551d112367197263884baea6a3d3c4793e4d85caecdf4184bdb2f354c675285abad8e2d)
(k 0x3cd4f09abdd524d9e63c90a4535446d3e4997410eeb34837a94831dc872d5224bd4f428b426d8e7b96a6c9764990eb9))
(k 0x2dd3e9697254bacf124cf302e5cad37b9b67085cb85e60cd4696ea923d09385d7050e1169ca405e67196a6a972d70425aacd75926729534a50d354ff7b98e4c50d26c11b2f86a4d25385e6df))
(b 159
(b 147
(k 0xc309f9a45a0a507d5d0a9f194950d2b50b107a34c7)
(k 0x54c352b0e3336aea3a9e63973190e35aa1a2346f53d527bbd45c92a7fa8e05aa93cd22b709aa451155f22b3a56a7852936f32d48f21d091965e384652628ad3e8ee7))
(b 187
(k 0xff4d51b1316b9f6768b9999e273d5d9d4ad4f08ea354f768b94c4d77a9ff47)
(b 117
(k 0x1314aef75753c28ee13dd722ea54ff03cc939159e7e4c65e8d91b37cf5a7a8e91)
(k 0x1eb1b4fd471578da56e7031cc5e682854bfd4f7a89351d4f46dce910fbaba7e96a8e21a936f9eea7898bcc872d4a97387ab5cf11e6e7424f725ea7a8edf4f8988b4f54ad3f39d471ce7ad3d2335)))))))
(b 222
(b 94
(b 96
(k 0x18c9f4251f1cc2d344b521c294c61690ee1109709ea07abc70b918f9eed71ca739e67b9b616aab1adeaa9)
(b 84
(k 0x1eec3152e12d4b1334eb394d13cc7313e6698e54b9c619627999a63b7c5a9525291d46c851cd3ed7)
(k 0x428b2df21c730a5138a2498b67e8822c8f139cfd3d4f3384f7105ae0fa933548710447dae639a5be1b057144a97aa0a20828b84a9105cf0b)))
(b 118
(k 0xa91a473384a511939ceb3dd4a414e73ec73b4ce51ee92a32e1498ad42c733f48b0ed899ee7ea7dae79)
(b 190
(b 98
(k 0x6984a4c791442dc922b49f3c922e120aa9)
(k 0x39d5a7aa7c789ce27dea7ea4ca906bbecf52a5e2a789339cf527cdf2a6128ea440d29722dae439ce37cf139cf5474ff3ecd14f882dacf50fb6b9be349ce66925267d))
(b 70
(k 0x245cee135c7b1ce6b9ee5b88db5cf5a1a7c92a2624b1b4ad2fc887de45254652136c1e713c8a3ae13d6869307db5ce11a4f71f5264ab5416e95928465227aa4c9f232df84849a0ceb27cb7245c287)
(b 46
(k 0x53428d29f344b54949710e5a952910d74b8854ac7d44ce74f87ab5d250e15493ee737d2367)
(k 0x8724cab16e5696a439529508443892a392a34ceb474ff3d4f2152438327a8ef91475226909327c4993e37a144f95a5a95243a54a20f29327d2b49454a1291254d367))))))
(b 96
(b 167
(k 0x932a51b5bd9121c235526ba4a989c32f11d70a5643a3347)
(k 0x2132f3ad190f3b38bab723a8490179ace7f9ca7d9eed7022e45674767e42a5613e8559c31dd68e90a8d1854f96a2d97875c354f4c68ee7))
(b 84
(k 0x28e93016a1ce752838632434ccfb214c349a0cf523439d528c9727abac0eda3ded437a8a1cbd472a5ce2631d645192147334dae9f0a9a39aec8838553474bd1aab)
(k 0xf520c35e3273a7c32adc7396e6b82621ad335e8eab0a91cd6e499066b94a10da39142d53c8d35557650235aeaba39d6418fa4a9475bcc42950e4992f428ca4a8fa13e85254ba49))))))⟩,
⟨(b 118
(b 122
(k 0xf744d62ed4050d07ba6cc519616b73ccbb1ee5b876c0cfd1a4ad2dd527da1a79b6c315053cd6223244e7a62a8c80a269b434f376b2ce312e24661264895b93a3c996e1)
(b 112
(k 0xff0782e4493a16e9dc2c8a87aff42d5c31dfee92842256e519524c85b9bc6d25ca1384992a8df40cad0833f4c75bb850b2713440d526386142d3b285273fd6e95)
(b 102
(b 117
(b 74
(k 0x27cd520c8f0852f90695b84e536c20b49549963d886bfd1540d0137b3c415fe7b9fa8d9da40e2a87)
(k 0x21455ce92a84a228fd3dc2e4aced030de369064c9124a8e295c4c184aa3690a388b2055079c4450a4392648910e22964deff070984aaa10c2438591850a3d8dac5))
(k 0x4adab05384b10399c28ea564d86562aa60a71b3cdb2ec106d569c64136e1589fe799eedf095bfcf358a2a8298a8183cc0c25c4cc50856291238a6ddacb))
(b 92
(b 117
(k 0x54c5694a4c8f4130943a4a97f9844942c708e624a547092e2d8a224856a946d20c993795762a14a112f25d03459e66490e2a6fd3cd1552dbe14f818ee4612337b3c0decf5496a61215fe65)
(k 0x11364b1cad1149b12e769c658a56429366d85ac4d8e628b52c4a969c144b936568b53852521cf758b7c6290a3c92a459066992e638cacb))
(b 117
(b 90
(k 0xff52ce915c493ccad314cb0594b8e2379322498b23384a58653a6466f9e66292733c9b21c4f99495315fe61)
(k 0x9d9544b464f7071679364382a2688a36c8ce119e9b9c21c2a59844d0fd5a9c27bcdc8f2aa843fe06415013dc6126e96137032f499124711a64695))
(b 127
(k 0x48e2662bb40caed51895894653150a70ac48998a4f9c2c704b9852a0c2e9314f3428e29b)
(k 0x309bc7991a96950919bd8e7099e850c74a9424295a1c2971949f1c422d0e853cc7b3dc9b265621fab54650d3dd46df)))))))
(b 202
(b 174
(b 90
(k 0x10d4eb2c9f21cc3354c73142cb3b48d3a529be314d131d96ad2a2a58910d14c98a7bbf70a8a843d4c995dd4b7484cceccb3161eb7276a998aa59aaaf)
(b 102
(b 212
(k 0x10544d1927caf264f7)
(k 0x10d84a5b7b2cea2ad6aea5aa8c3c6535426d6ebdaa290a128a855165153f4f7879aa21f0d32d153dcd5c7ced3f16e9c8a8addfa9fa427b9c71300d56efd3a465c281a2555be056b38e7f23))
(k 0x1529126cdf264bb30cbd09b5e95a8ab2c3150f52caaaf)))
(b 169
(b 122
(k 0x2150652a5a6d93a85b0abd9db3b10a85b154f07eb361a264b74b4a54296a689b65d8ef13)
(b 102
(k 0x1fa7196254a2a5db84d12645755e41a624c9a221ad12a5312656eed0a56295e3461a2a30f5490a9b)
(k 0xb771a646522426536828c328c6134cc5578ca7d21e5898a449a2132cd37c43dc276b15235b818f4387b847d52d7b3156f3a55e85)))
(b 173
(b 122
(k 0x11311385ac2a915a3b4db37e1a21cdb2749738d525db154f08156ad444d0ad10c55b9526896ae1)
(b 102
(k 0xbbc942de1b3d0af8699e0facd33c45195525db154f21e328f26aa36a7a7607d9dc3e1a216ad25cb789b4418a82ab5a2579aa354875b856e1f0925ccf2dd52e1)
(k 0x244992242d6266898e0a350ad5be5d97a154c5284cd28d5e7d10f49562449a213ee121c9db451553c46dc2869a256b156e2df0b15ac53a4d553d5e85)))
(b 124
(k 0x61426d52568772dcad7494621cb73290a9d2bc5894654b04b508532d215695e09d25c3333549367d)
(k 0xe18595ea114479264b5324c132c0cb3ca14c91953219668a14a9609421ec990818592ecb0bdb44f2a950d4b2dd3b13)))))
(b 214
(b 122
(k 0x46c3dd3e68996899e6853847702de32ed80a5a2d4a942dfaad38c2ddc20d2b74f828c65964096257854a634148d2d8d84d8a2ed2c4b73f4cd2a55a2a5234b4af3442656a4dc65c703)
(b 102
(b 174
(k 0x9dc95132bd2b18681936f706f2449f5b98a5d95e5895a4db7c5b832add524f9fa0cab726dee4a885264912bc9568c8c2656e38d253cd3f2555a16f036a9371925a8aa4a549365890926d03355e6cb)
(k 0x4642de069498a5895e85016f418acc53d81a4a799faa5a5a91c6c4ba0679a46969fa42d035b876a270140cdf4b4fd42ab40875bc8dee1aa5793232c0cc58c952e3))
(b 98
(b 112
(k 0x335ab0317c7321cff06d8588cc0d4b24a463450132ca9494fd42c7aad)
(k 0x89ab4f72a41eeff5a96f034ad0b1195b94a808f3659ee54d2c1c6cd25d6a6990a1dacb1cce35697a214391a51544cfd26ca49324390a4dbfd6f23))
(b 90
(b 112
(k 0x32c873dc3517cff49c207577fa16799fa84a4e96b54233037698e689e67ea5aad)
(k 0x2646109a4f95a62903658c230c915284f98a438caff49c4d07bcb6de9094a76a368aa4e995bc8c37d626a85bbfcad464a549d326898a3b4c5424d149d9689))
(k 0x4fb1c6552c99)))))
(b 226
(b 122
(b 181
(k 0x66d04af1e4d143c0f285a1a6685c9c99a1210e54bf65a93c4c28d0e4f9b68491e5287dc3ced4253ac5)
(k 0x27cb7334812bcc532cd10215ef2714606649da62834642f73cd2d10aed89ca4385e680a4a6698a0b585c94e116f017ea7aad2161ee99344a99395e9d98ae3))
(b 102
(b 174
(b 192
(k 0x38d15494fd21f2b4849f22a7ea424fcf43790e5493e65a62c50bcb6e1e7292a4f9aa81a424a4af484d596b4431536699863549126d6ef7)
(k 0x16f153ccf744c17b40adcc53ddbe5bccb4f4315bf0d5ec6aa4274b4430daaf796cec2bf1ea29ca84a72425394b426e8aa89ef81879ab2b21e6598a89a574b))
(b 104
(k 0x1333ecf755ce944c1aab70b4877eb7d0110b5798a2170168902244c5295ef0f)
(b 124
(k 0x313448a3e8aa122a526c551f42f0d0d17d96e7992e85ab4e309b3b56e3f50b43d5a85)
(k 0x25a85ab437dfb0d3dc86886b861e9d9434ed5a5d9ee919e45ba464294b48d354955a969fa48cfd4ce1a0934b295c713))))
(b 112
(b 90
(k 0x85ccd4b1973b0a4809a26399a819e727037dc287bf4fb85a8486a76a0837c364680a1ea5891ab50943d4b6892795a06ff1c21fb0f569e676876a7cfac5)
(k 0xe315a1acec610945531c30b14435be7da0216a8449536669324795223ca93349b2a98e30bfc31d2d9d942a099a81a462dd2d37cd140d4b4adfe95))
(b 182
(k 0xb57b9965e8fe629f44b5ee6f93e56a564098e659a20ae9927ce132c811440b53e4ca852b5b90d37c919fe9586fcb4c77badd8a85)
(b 192
(k 0x48932170871bd6e52a063b4b137c4f5fea5041bfc16b71f53228ccb184b162a143fca538d6a548429da39ab4a965839264452a42a48642936ff4ed6e95)
(k 0x32c9549c792f4a12945090a4aa069d98adf3243ddfe429422d47d2848507fcee269935491315be2029531c99214c5245974b))))))
(b 58
(b 250
(b 112
(k 0x36a7403171c3e76a1aa6638b7c2d8a7d135272860b770c3e7663a96a988cb54ad3449932c879387d62a1454ade5bc6595a7d9f6767490a939aabba0607d8ca4aad3549ba9a8eff)
(b 102
(b 174
(k 0x32d3f5bc21a612256f63d6eb09c7235ed6b054a461e74a36bd9aaa3cac21df6bdade5482a5a30f4d85bcfdab3b)
(k 0x8556a374319432d5a8d9526a9ee0f754c3c87204851947d86cece31199da1a95a8ea584cd2d3f719031303e9ed4318d5a8d82042e42adc859f65bab51b869c643ce95bce346d52c5))
(b 92
(k 0x26dfeb52ecc3085b160aad01eab4c732c6f26ca31e626950e133532688f23783eab58a85)
(k 0x2dd326f8fa6597a42c4c2a4e340d2a7f98a5e92215b3c96e992546f3150b2309dbde1a3e9fe4881ef2752996993fc9da86adb150b0f))))
(b 102
(k 0x56d0dd285134655bce346d772963452b46425666a3a56adb7a87130a1bb4f33f55a1fb6f719ee13395aaeed295154261a8db1452d2db79094b50512d5baa4d52be56ff)
(b 112
(k 0x13b50c5531c54b149582ddc30f9d98e688e12b4cd21e4e7f90f62a1495)
(k 0x71ad4992a4cb4ac4c91010aadb7a5527899223e97b233146492216e93a6421a9b28d6ec5429ff0f15a10f55d6e65b14994294a548ca0b72490a3cc4d2a89))))
(b 238
(b 34
(b 122
(k 0x569ee3ca028ca870302dd32e14293a21a9b38cad3e8f240cec215c256b14799da0951f53f554c52d4141368576b2d5a2469f504d132e1b13)
(b 102
(b 127
(k 0x11b82c05034a4f344ced02aba5e67d855215daad079858fa2a8ca4ac7d89c343465a8aa0a799621a2852dd5a1d32b4650d45536ff)
(b 109
(k 0x1555e74a84ad0c57fc8c2c2d3859fe0aae3568ad3148167c143147d309ee4893b38cf2a1820602a1276ff38cab0f)
(b 100
(k 0x3a50f1f5199d97655123384915b99479)
(b 181
(k 0x464cf43c911f47f8f23ea7cc30e11f4ed26cdf9d83e8ab0b50abc65)
(k 0x11940ab4e1024a155a70b148d87211971a368798d8a378912b47d4f8a157d0c709620553b8d6811bd5a5e8fa48876ab47d4f9860db689daad62856bfca13b55f31)))))
(b 126
k0
(b 112
(b 86
(k 0x38d528b1b49b3fc232ed3fe76a32543161618a76868ff314fb2aab430d424191e6587fb0ca15180c4f6ad27d9a85)
(k 0x4ec1b5fead284e121e1eec3509064b93265aee62817ceca11197fa5665c243b8d665b155a85))
(k 0xb527d191f4c52a4a518a4a9da86b2c2d4b716e99344a909bb0a12cb4ed2a628ff026d3e617f932b72950b230d1658434de4fa94c5070a033b4c9227b8ad50d8ab70b182a1a4194a63b2d0b0f)))))
(b 122
(k 0x3d0fb3de86851f48105bb850a56b15030f39fa8648d434ce1aa0a52113013f52d2650540c27d5a5b94668a16a713)
(b 90
(b 112
(k 0x4ed06ff42c871f4e15ed430f454dfe70a1e2aeff8c86aa670b50d0f21deea14ac2b5571a9fe3e868bee1ec5)
(b 102
(k 0x13b1e5a266ab49f28ca10cb7fa76a1932b11fe2a89289942b70877693625ad13ccabbb4fd56a36c5)
(k 0x16243932ff30a62984a1294202a19d9be529227b9961eeb7414fd31d4362c3c2b532658995b9ee6884cc4cff4ad621632d32ced26d8a89)))
(b 74
(k 0x7fa8cc75aa24bb2f4c9)
(b 126
k0
(b 66
(k 0x872cb452b2461e62af681a364ecaf40ca93157b1531babbfd3f44c99aae9f8548433b4cd5b2be1e89a86a1)
(k 0x1223ca249f142af2f4548f2569c658b3a43c344c5308b23cc8d3d4656b05bab5a2669363dd526acedfe898578f66d50ca08fb3346d5b0c35713b80a8617dee8cc3d429d)))))))
k0)))))),
(b 159
(b 214
(b 111
(k 0x3cc792d4df054bce467ea5b3138c979be659312e4a932e4701031a6ddb191094f96a4396e549c65d97223684cbd5342d96e7)
(b 153
(k 0x7980a64ed1a4549ce5a92326521204b9145ee16ac38ca6c5b96a619a25783cb0c9d4ca32e1)
(b 118
(k 0x13af743aa4f322ce72c49b2ecb711d739964b87b963232756ee1)
(b 167
(k 0xb54649b2dc2649b619235b91d54976f73cce7)
(b 188
(k 0x1ce988d29f2628c884dd5212c51573a4696a1c6190e708ee399366493a544a326cf299262146fd454eda0abe4c45b968cd73aa42c53a3490e5188ca8ca92745b25ddacb)
(k 0x52b8476936708e641946849629f09b76b2caf))))))
(b 118
(k 0x24ef74395aa91da0deed4e92e459e6cb2ece326cb709b5d89d5890a548ca5a8f10655891e52907272756ee1)
(b 82
(b 133
(k 0x38dc3271948b3c479041984774f92e119a3b8d36b3)
(k 0x42932b12bc26e1a4f9da4595e9390e7a89b2bdc6c336c24727709ce329e61da9998679b7c8690ae14fadc4b5627992ecb1666581e68287a4f0d3dcf5619765b88aa467b9da96b0c972cdc2a9))
(b 226
(b 181
(b 84
(k 0x9d5895a73916519a2cb1627193a6694699085a750e569c271828e3b4148d274bd0b4b586a9)
(k 0x20416e811b461a38c338646f10a9214af2ac81ab933272741bc511850a4e8fa0614eb34c3144e15487d5781a50f41275a2b3))
(b 111
(k 0x40491a26ed27a70bcc2d60298a7a90b9ce3)
(k 0x26562e132ced3342159a5a8549dacd7ba7a19a599563c9a49d6899620c852ddc3290a9769ce7b936f50797b9022472739c9d4c95e13741274ed4252950d3d39d52e3)))
(b 70
(b 127
(k 0x2ae7914a768e127562459e6ad)
(b 133
(k 0xfb0d5996e9f2648b23c9b38c16f0d3b9c69d)
(k 0x39d5acd3841dc876697670870c9d235ba6415ae73dcbb58859b849d194bb36d6e1ce9fdf4f743c13b7d59a5e93a1f0d66a7c15ae15b936649166d9da58a12b5)))
(b 58
(b 250
(k 0x6244351b59d5cf144d7715a23753899c625aa921d6691cfc34566898c321c9938c81324ad32e1b471a24d99a869c26187bb0cd12d4a3718a942d0d38d5b27)
(k 0xd13d4e399a6256a1e5de37571197a9c62ce1a68a4289a374715251a1a70986385c62a50b38d5b27))
(k 0x226bb85a15a51264812742d04c8b6a7139f8ca7893144c492bc89a050d1842062628a142055a6196a7199a689e65e91879a6777097659e49d54ce148c918b6aeafa8f7f)))))))
(b 164
(b 89
(b 147
(k 0x2c5323a95ee14443dd8679aa284a7c8f1bc265c24396a1dc855fca4cb05f92479a182eafc6f1ecb5989022bc5d4387da5eed6583ead6ed3f479495232be3ead)
(b 151
(b 192
(k 0x55d5359d4753c9f145a7bf494a3e5163284d7c25e3a619b2718755bd44437229e9c65ca5e17301436cf27)
(b 197
(k 0x147474fb4bc53d0aa9a5e4e974b714761a222653a7997223efb44529569cc94bdc4964e7da5e3095eb3)
(k 0x13afb444d925c9ca5288d7d0928a97a2211da2a7a94bed0d44515ba92f2b529a8c3c7d9c68e9a25bc64f3)))
(b 153
(k 0x12523d29294ad30d090ad2d49923d8688a4a93a9e84c64a9)
(k 0x9f86856c44fb4650d65a525f9a2ed077808cb4450124a8ca62ad4a5da7b85aae4c32144965e8fa8e95a62ad7db5c24df6568a910da8a9eaaa1ec3424fb25cbb80894c0596d9))))
(b 161
(b 103
(k 0x47d29554852528fa6a8e9ee95b7cfb2e50d32c5697286a5215329434618fd042831f47535aba9f192d6b387d0f535276ae10a6926461a788f9a4992768f23)
(b 110
(k 0xa6c8d35504df14f2e69a6fa6254cbcf72cd2b0cb86a6216f0d7095aa79bf47)
(k 0x4b99a24d8651c654737cad16a23ad770a527d8ad6fbf52f0ad30e021870d214932b5ca5a8ad6f9720df92cbd414351f0618fa8692ca5190755991f4c93b2370adccb)))
(b 179
(k 0x75070d7dae7b9a29f334e33641e5b2898b385ce3344b997a56ab)
(b 107
(b 151
(k 0x71bcd19097799c68c9d459a7c9d0d23792e3ed2f38cf2ab0f33d68a5c962569452c4f386896becf74349d465c6b7)
(k 0x4d54f38d52f508cb8e9ee53350132cfb37c21dee669a207baa53155bd4fb32db3410f77aa1a729be8095e8c9964993ec30a7cd52f55a562fd6e4f894bdce32e4932a50d404cb939a2f3))
(b 98
(k 0x385191d42a59ae537cf50d1919ea569966f99a9f0a925cd95f9be669a2fd048d52bf729f62b5be4d9b268848cd31f16c7525cb953dc2b7)
(b 197
(b 110
(k 0x152c32d4fb21cf32b4b134430cbe398935995a21cb13cb8417f4f7a95adf)
(b 117
(k 0x1c6992b4cd35cd11264e84350f233cd293ed3240b84b5091bd532df)
(k 0x47aece107db867271a325a9a22b5be4b0e13ecdf8fa26928fb53cbb474cd54e324a4e3166429c6e137e4e6705da4d666499675)))
(b 71
(b 101
(k 0x10d3ccd91c27d9ee30e32e337c6c9be7b8ea1eee137d6e8c93ef5)
(k 0xcb384d1054cae46a0b94df0976c9be7197e3a93e7bbd4cd0933a93e7ba3224b5338d193dd052e5ca869be47879a7c465c68ea0a7ba4ab77a8ec2ddc26199a689be1e741434e34649d415ca6b))
(k 0x2a4932dc8b1f45b97e49a8e3e8ea21cbf5599a3b16e6f898bcd0d91a0a8c86ca5cc337c8b38c979524eaddea37ce12a4cb8a9dcfd1b26f99a689c613f2f4d51f38c93275ca6b))))))))
(b 169
(b 194
(b 153
(k 0x246a0afd012d4549266ca42247014db0c1373f264a58084cc8e129697ebb28214ac32e425ece52ade465aa12e1)
(k 0x1e6e1364c3079b654a4ba164fa4661a6a852ca9aa3a30cdb13edf2dde685c343b899a15412ec935aca8ad6ad9dceaa18e535cdf0b791b852db3ca4709b2529466b9b6b9))
(b 214
(b 153
(k 0x3d5213cd2d2a241c75090977aa025da4b0b0e14e8d25f96a0f2bb5c95e42870a0ca54253323)
(b 167
(k 0x1b2ab2dc25efa6f93e4e96e30c756b0a37e9866ca321e4692a52d558b32a5352e56f230a92fdb66b96e2dc796f854c8c8b254df6c9770b)
(k 0x70c8cd94d4619c26c889bccaf2fc9948dbe850a09e54670891b856e5d86dc2db2b9)))
(b 206
(b 114
(k 0x61914fb10e5492729123c8a1648d0bb3c342aece9aa168cb8c4f9e643891b8448dcac336d266f95e6888cb0ca9384af345c675)
(k 0xb74a49737ccd50d13055ca51d1a6ce38c311a4ea2e871c2d2957c30e52ab4d46195645976589be4b9d7128984eb64db384975c9e523))
(b 184
k0
(b 218
(k 0x1435fc5ca8655a56172a1e2616651ea5c88e9729aa0abba5343418546cf335dd567948c20c89254d12bcb521c8a10b4320d2b48c9188b0bb3841a4cb5254870874aadc98a46384df86a864ea7cbab3)
(k 0x1d5b6739c61c6a5a1a5a794ad23))))))
(b 167
(b 114
(b 199
(k 0x18ced35c8b39c87384a3055b85da51ad40deb76c96a6191f1d4ab3f5c2a9)
(k 0x145c23aadcd72bc768b3c351f2756e0d2ed6ba7ca32ec769c26bad42d65e6c87357d4347cfd1d5c249aa4288ba2ce9f3646ca1c1a556a9a7a1a3a824db26b96b0b07d6ba7e3f09))
(b 119
(k 0x8cace97c742649da793e3a8fabbc6c4ca94519c63a93f09)
(b 109
(k 0xce9f42ce526abb95613e6920535a7a863ccbc7507970a4a65a7a6c9ce86a5606761bb4db364e7a79ca7306cd9d7719c9f8f95607365bb4a68e6d938c1e5ae26281254894f5416cc2ce136e9f09)
(k 0x17728cf338cd703d6b9e67190146412d9649c2db34f))))
(b 161
(b 114
(b 199
(k 0x2decf0d21cb513e8691637a365292a55946692bc35e9e57a146b95e5a952ad)
(b 179
(k 0xd21715a4990e4f8ba6fa1a8c86b9869337ce343519384873acfcaa8e7859c6a8a6a91941439be8cd3c3495a8daa28c84058656a4ce32d49f46e171f)
(b 184
(k 0x30d261681a093708c437d869f344750756d9c20daa4d35311faf9f68c956b38ad46e9e42a5e79)
(k 0x11961a7ce534430d2d809ca6f9ce6890e8cd3c07570a1ac34983aa4c2ddc261c349d2154f4f849c7d6a394c3444932d4499567eb85531d))))
(b 129
(k 0x23e5492e51aee4e932a39941528185a32792b42dc9f214ad346a68cc4c0d2df4f97e1be9f405434650b8d8a5718848f48912aa92fc87274811e55b4f)
(b 109
(b 184
(k 0x31349024e93e568ea07a2aadcfd44d4c26acb3991279)
(k 0xe1c492447dc2c4a5e659b6651ca619c2172db8fa5e7911b4ba22619c665839a4dcb4f059ccb8fc2cf227d0b4bd1fbb834aacad224790ad2d97271c2e9f09))
(k 0x4bc9f42d1957c1c65cc2cf31f10155aa28c9c6214ad38cb985d3c0b8ea5c9560ea93214ad2e6a713))))
(b 165
(b 194
(b 109
(k 0x3652701444813442a6d91ca5268a1a71c244ace75694a86a12e515a9492686972db073c594a6185691567bb9b62369730d625b852addcee1)
(b 119
(k 0x126af27c1c239acd269895e752fccb097708ea529ce518bf384f24fae42fd722e926739a21c6b71e5c299)
(b 114
(k 0x3868a85056d569e70858b861a9f4a470b44e3022b0d29319ca849b6384e536d091161a18652b84db25ce5424ea93)
(k 0x4c8f2b12b4932e40d755b2db30938c10942a4caf56839d3e5fab6626890939cdb868a536d0127d32cd))))
(b 184
(k 0xa93aa5e5ca9e17254ab51b7e88daa4ad2e5567916e4b885334934ca1a659723a84f96e3aa64b95d95607770926991fa5ba24951f47515f4ea055353)
(b 214
(k 0x2e56ee10ad4753e6d95e689c6b332c26636988e14c57256a6a71aec5b9faafa5a719cecd0cd4d55a6c84052e65a62d955abf09)
(k 0x3aaef131d4ac97a570931234a363a90b3112f5daee55a4684a56a399484a6a5da8eaf99a7e9e44f83aa7c933445553e549fa5db84db8e8b3aad3557cd1848e12bc1755a9f0ead146e62b3))))
(b 157
(k 0x88ad48746531394df08fb94874655a8d93e41b3449972719c2bb13a8da3a51aa64982653b1b2b4b94ce26849c62a6ad06b9e6271b1c25793e5ad14e311f4995a5aa5e43c2566fb)
(k 0x7920a7e976188f3134c46888eadd2656a62b32e4e3))))))))⟩⟩,
⟨⟨(b 192
(b 181
(b 226
(b 117
(k 0x93c289a75255c275a1c489523aa824790a6b84d9d49170a9424d22708aa43b9436d2695956c3)
(b 137
(k 0x30cd338434d524fb94f5424fd)
(b 107
(k 0xdb48b4cc9544ab3ac2adb27581e491168d2a96dd043147f0911a9590a4998ac30c23a9223990a759a6e10e19396226ac3114b1649d68498aa0a8ef3)
(k 0xf734c9b1fcc730c34cea619e64f9fa55a12930551684d90ec7344cd22c9f364ea2b50a4a88f34cc32b4855acfaaf))))
(b 206
(b 117
(k 0x3d9847721c553949506d9cb9122929464873945a910e5549ae759a670986690f36d9a68090e6c9ca21c8f26ca570a4a75)
(b 137
(k 0x404e534d190d33491ebf8ba9f2e4f3)
(b 107
(k 0xc51840f05a559065c8b279254559e661946309a4af10434d51a4936378e93ccee3a4db3ccc2910ef4d9b6799a2729d6639c2222a0bbce16c857936a9385a675)
(k 0x11f0836c95234d36459d4174e13958a3aa32568d9465a69d2ac951e46932491))))
(b 218
(b 96
(k 0x709854a6b93a13a6b9751fa8a7c0d2e55b9ae5286dbd479a94d722aa40eeb722a6e1854a8fb1432a3e13adb464a522afe3cc614949d2ea4c27dae4e83d5b26134d4a8d)
(b 126
(k 0x11a2d1753e42972a510ab7)
(b 196
(k 0x8ca6c8f294529ae8c8e62a8d679a342dd2a6508cabdc24f9ea5b9d6e909f0db3b94a7ab15193acc2a184f906d9106529e6e13aced464b29d)
(k 0x709a6a53acc517242adcbf862abe6e469ae7d0d72dcd23083156e2d0e15b94a749ae5c9a50a18a9327cfa18a349a668a9434d3ed74682ca7d192dc365ea7687d6d94a72b153b53))))
(b 202
(b 216
(k 0xa916436d268c9a27d314699b624d63a8a12ab1b6619c26baa3271193bdfa1a4ef504b7314ab366a385)
(k 0x10955a4e6b96e5ad6f49c49a87511852228aa8dbd6b3b4d7424fb8d0652af4abf987494e134c9db7816f253a9562d2ea915fec72b))
(b 86
k0
(b 194
(b 216
(k 0x384eb6b684d708d529af8d0e12345d529ae5ce146c830a35c2759ca77872b24e136ceb730e570986186ef3ace536c6190a3ab854a828e1395af91)
(k 0x2a2b7a8616e529c245234d7349722ae340ea692ded612634a968607534a94b7b9972c9))
(b 210
(b 126
(k 0x52a44ab0b73aa7c3bcdb3a88a7998669956933f48d)
(b 96
(k 0xc2c7cc50496a7915bd5268855e456f499141944dc283d5b3915fdd2302f527599959d40fd4a6b8a9699568d)
(k 0x2351f34cab314b715622afe208aa3293a62870a7cb7394eb36cd31549d3ad4c2a2e1194ed3a9866d9a6629d6664755bd3b2b)))
(k 0x49adcd277e1413522c8a57636653b))))))))
(b 126
(b 97
(b 177
(k 0x36cf34bd4723d092a4d349c292912adde84a4292a32e9)
(k 0x384d35fd6713592832c7d4359dc254bf4f31272e8ea2dca93d4ab1d4d21fae130cad3d42147f0a1b64549d1f329730123257cdf4bcf5c889fb7e3e778df3d6cf09))
(b 167
(k 0xe1494f326ca3364f759c752341c3015b9013ddb2849469f03acacb73ddb2729c2639faa9)
(k 0x1530940411b272d58eabace428939d2d35cbdc1d4fd5c9b272a2a7b90e5aa0a54adc47dfa88a0a8495a8081d5ee829fab111f7eb1c8b1153aadd72df)))
(b 151
(b 173
(k 0xb2af2bfb0aa3adf37030b7cb71f63e36d859badf8d49c8ca8e21412719ae9deb4e15279bd4c49d2e2681d134db488f27992a2dcc74dcad3d4aa1ae8fa5cfb67)
(b 179
(k 0xa2b4656aa9de5ce443b71a8cc7c494b9c8a3295a3e63cfc1238597a7e4a8fa7ad9c4f95225f355e51d5151fc284ed4d1d9f84fb5cd3344fb37)
(b 175
(b 226
(k 0x152916b8b493234b721475082468f22a96e1274d904553a92ab90a9488fa4392a8f8eaf5)
(k 0x2448dc89735347d8d0ada1a3eb7879964951a4795ccfd2925213b53214af2de8646aaa8f8872a4f335c8d47dea10642964652548d1066b8fe529a4415cd5c9fa5211a37a4c6bae6a727))
(k 0x24f3f04ba9686153a298ea54b64f152dcf5))))
(b 141
(b 175
(k 0x4fc69286212df2a4c3274ef1d52ba9a4d1f2bc8490e4fa0a23e6f1748fa4dae47d3a2ce7d57ab45489f314910ca4ecaeaec2a3e4d4d73ccf7b3a12f5)
(b 179
(k 0x4967e979eb910c5c6c7c496c298a56689ef6718a3aa62579de1fa92de551498a5689ef37)
(k 0x2ae88bdd1f4c5253b4ef474af314930df49a6224dde5690e8fbf4d13cc2a6db499a698852bdcd354824dd291097514a949a4a62d4d2b779a305)))
(b 161
(b 179
(k 0x1414bc8f8d79fd1498a32afa57534a43d93e689262e35325d413ac4615b253dd314595737)
(k 0xa9c94d79b8fafd0d795a8e9b93a77c14c303eaa4b92dc9d30ede22cb79484eab4db2a4d159cc3336a701))
(k 0xa1c65672e4ef020cfad72949d808579ae9b8b6121ae79a6e548b60b2b))))))
(b 196
(b 102
(b 96
(k 0x1ea7dadea9a1a82e4454e2a0baafa4e3254a3e3d61a1256291a54d4d5f82d5c1b69382a2256862d4c7586d1c2aea67b824c8ad917475828646c6bfd4e1b37)
(b 72
(b 181
(k 0x96e458d1916958a46b32bf93e3aadf536046d9de7685bcb5c24f9867a8bdcb4f536d0f47)
(k 0x414e110554b649b3ec465f682b8ca9abe8fa6ea3bd43666e80a2a8fa8e27cb72a7193155f7d8abb660a93))
(k 0x24c733b4873ecb90ba3a862af3147d0b9aba8e9b86224d375ea0a07d86cdcfb2355f1d5474141f6ab9146ca3509174ed2b4363e8ea93056d5dae041bee328ad5dc26dae6a659)))
(b 112
(k 0x26cea3eba4188823e87549d370d793aae56893a94ad20a14aba6e2b4314f90a7d16cec6067eaba4e1af2755d0a1eb814dd0d3e86bbd4d94447d0f551f030d7498495)
(b 72
(b 158
(k 0x1272d4450952c4254b49a5263b7d1957c1d6be98aaea384fa34c521a84abe889e6b790da39d6e6f5)
(k 0xfa7ad7cdf0f53ed052a47da9abe1c2850f55fb9d5c09f86adc86b5cdfb9c9c1c30d5ba3247986849bf370b71352ab7a4e16afe10564c9cea97824e12df3d4a92dc0e19aadea70d9ba3e65))
(b 82
(b 96
(k 0x88acf5f49d774dc6541547032c9ce9a98989a3093ed05afa8e311091f52759cfb3a6a620a7de6ebe86a8e41)
(k 0x2acb3abe4d515424df4666ea38549de0a7dd4c011a24f9273b0ab6c8aa7d8ca49c65208b2bd))
(b 202
(k 0x2a54a694ecbd2141b2ab384d216eab86a765e994929ae8a82db5c65849be91)
(k 0x6906ba44df1684145a691cd7c650721942d3a5091d24aa4e2cf0141509558e4a3936a6208395e88fba482d1c5d0b43cd0174d9d234b))))))
(b 190
(b 171
(k 0x1c69114b71a5ea1c64af4ec2dd72df0936da2a519a65a870aedc63850d2bcc56cbd41a4c29f95e8c93a5e89da97a32f543274753e83ab8cf5235292b50d27522d7)
(b 181
(k 0x316b8f37b5ad190c98ccec611267a96ea0a5a9fa323ea769d0759fa3288a822833f9d9ea30abc3e91d5ad631e4610d36bceef62dd639facf37)
(b 173
(k 0x37c6f93a16b1d44501465aeed3d43bd3a74a12579ae68b641d6763c96b3493a2dd1146437d8e308ea7a8f54dd2e4ea331d4884de3aadb5d193eb8437cf230a768cad684952c9)
(b 179
(k 0xa5c752f5049d4dcdf0395518ea5e7d4fcad504695b5ae9f122c69dab3a7ec50ed8ea5e9f99319)
(k 0xaed067ad9494d72b5211197693a6c8a5ca5be2dcd92b44a535c6a7ee14652f6b8b736535455212b4c97ac0537)))))
(b 102
k0
(b 194
(b 181
(b 112
(k 0x1ae851746b9b2529d4952345aca13a92a55)
(b 202
(k 0x2a46186ccd49370add1911d7095a94a32126752449f69986d7)
(k 0x5b9af531268ca0a6c854a0dae62dcc24dc2729b6779b20c949ad669af6b9e554750c1caa94994b538280aae39da6ae110554a324db4d1127dae75)))
(b 177
(k 0x24acd834d2675b98494ea932d48d2a6a6a1b24af4dc49591499520ef30a4cdf4683bd2654d4e6e125ae9a6934c5012a434dee809be24db7533a95ed9)
(b 175
(b 112
(k 0x2a9726c9d4952348521cad)
(k 0x6fa4c1be938ea2294dcd1911524d212b494b64b96fa3206146d4c9136529214ad6bd2cc4ae6b5a76a18dfb3820daf1da98a9b7d15445b29084994a66b7cdb34cd92a59275))
(k 0xe10439b37394acedf465372bc4d9ae578a098ed770a6b112dd21092b6535484f32b5be6b84d66f1d16a8c9723a92ed736c49a867792a28a936390e9695a5cb7c2aabdc2fd))))
(b 202
(k 0x24db353049924af3eb0a558ca12670a32873b4709da6ccc470aa4b9a9c2543)
(b 187
(k 0x930e3a99a2fb314af4147daaeadaff3109fd2c3ee9785314af2e91b434242354a14a639749a1c6a531cc27a96e57a1c35dc276992234d7a595eb9)
(k 0xc2c24f530b0518a234913260a54a2a5c9d688a865b81f6127ad9d5f251be7aa0a9d8246867ab244960a6b96f534fc2dea6b9a5850cfa30d9d5f01)))))))),
(b 74
(b 92
(b 126
(k 0x20ca32dc639aa3a53739d1f23526b1084bbcdf38d26819d63dd0547d8eb503dd069739cf33ac8d40d620f341b9cb731d3eb9)
(b 96
k0
(b 118
(k 0xb71be5ba16d944d0d1b44f9c267cac0c56e69097779ee00d25b4cf222c972d4bb33c30adcd774877a5cb73accf464d737dfed5152739d65d99e6b9b279996106a925ce53cd6f03)
(k 0x12b40c0a382d4dc62d4a97f839d9f0b30d426395439cff0b4e9a98976a8a338ca930e0661))))
(b 72
(b 94
(b 157
(k 0xa32c6a723191a9c2cb53251b0b571ae65d8d95cc0ca1)
(b 147
(k 0xf3a9ae5b2a324d03206b530cf12f4364cf355fe709ee07120b6503324d533d261feef21cc963ac43852285a428699ea1)
(k 0xcf4bac4b5334c928c48a06679aa172ef6c82e546d9385e6cb2841caff38501748b5364c7245e284a36819e6d7)))
(k 0x1524f9be2d24cbd15b64a167f92e518d328c415ee9332c978181bdb20936f9048716ecfa9bfce139d42b9))
(b 192
(b 94
(b 96
(k 0x162574fb7ca32d4c71fecb2a43fd6a58a128db5c0b2df589565496a1092c886b12d48237a4c42576559521fecb1fcbb37c9341870996a92d58e15)
(k 0x33c3bd96d938ce71062099e368aa25cbd1fcdf709cf53071ad5ae5c8419a597031524bb54930e74f8fe2a526c9))
(b 110
(b 176
(k 0x3ace756ccb3ccd71d6549866b8d342573911ce5c9c6789ee39cf7499af4f)
(b 136
(k 0x3a4eb46d0925d3715274bfcb9)
(b 126
(k 0x5b9a4e71fc6d87293)
(k 0x8336c5196ecf4849708325926628cb3dd2ed90a330cdb348549a4e924ce76785a18678a0a7e9fe739d27b9a5b3530de5a86fa0cdb5f8419fd21404d336d0949878c35373642d53d9691))))
(k 0x5ba7c1753e930e734aa425d266b952519ce1ced332c973ae06072a91acdf1fcf164881a8ce735c155e2759d27b8dab724d32b9)))
(b 176
k0
(b 202
(b 126
(k 0x9344ce90935c90274bbc49a165c922f7)
(b 110
(k 0x709e4bd3f41c3357ba0b534acd506fd4d42499226bc2c6c870954cb37ea6959221be6db64cf1b69182bc51b12b34ac61d65fadc812648738d0524ccb0d2d9a9865a0d0935d2224a129be65badaaff)
(k 0x1af0b0c4bd0547f092b3cd57f9ca709eeb724ce726428e26789aa7f9e52b)))
(k 0x32d1334af419ea324c9734d4c89b241febf5ca84d51c4250f1709b2739266a9921aea11b42a9b234a567f8ff6792ebd324728d26491))))))
(b 66
(b 94
(b 112
(b 174
(k 0x4b59a4d9e7033bc8499a61834dfaa330c23d46619ee66b1c8b7592e6fb54d72ca78a02638a5c253b48cf32a5de7bb64e5)
(k 0x70bf4d54ecf748c425fa5c98e86a5618e4bbf5c26c850a8c971dc9b434db3346ab1ddf0b030ed6d950972399464d92e95bc4f321aa99b61b6d95c8a0bacc3384cd3658f03))
(b 92
(k 0x3be5ab12d43256a4b9764d883549866bb8c3bd0333d467199a619b24d9e66b85ab3c8354bfc99ad637ccf39ce9386a66c8b5434d9384df85a847b9de86a166496a7981ee9775aa4b12d6066c9c2c7)
(b 127
(b 174
(k 0x434df3944260a86a4aeb146e930c10651c24a977884cadd25db64d714b48d034ba1aa9962f3)
(k 0x1e6775491e739066baacbb122b12d43bcf13cd560d2d1548d358836e3af13bd093a61e30c3428cd940e464bae44b9461c30b779d2162917982c606912f497365e2c7))
(b 137
(k 0x16acd3cce510d91a1ef73fc5aa5a868be5c9e62e4c32d5fe434e163ba40bd48b1cb1709b267986f1)
(b 147
(k 0x4245c91e2c5c2848e48130cf33a41fed5435465a9c21722d58c8c9296a7398e61a12869d30f0d57f98e709864d83a5b2ff5ca1a16a61b84cf4354261)
(b 72
(k 0x10940cb526c8f42d1b5499ee343416ac9819a6b90e187a840b57e9a6419c2c9245521093a5aa64aec8751942c7)
(k 0x89a06a58e4152b96997628d8e8dc8c3bd92949a686c3c8586aaeca92d4992acb191a9650863aa4bb19e48a84692ae1e7f)))))))
(b 118
(b 112
(k 0x1ee970fe3acf726cef5490e7111e43916a10b7759b26b9ce54c0c395424793223d092a5d62dc97365e66bbfc548da459a64c9424b8b71b4a12644ca5dc2f1)
(b 72
(k 0x3dc314f76c9aaa32d41b2ff6fa069707bccdce424b72a4d77f8df42dd2a1)
(b 52
(k 0x23cd2f128d0342ce939cd722c5595a73a4a3586f9aead3fd033251e65865bbce9384f73c5034b899c2cf33acf735cf1519e40a32bb7c78b5ce93caa65e870bc45d42d6ea1)
(b 192
(k 0x4d8dadb20c23d465496a679564382bac48f0e96c9aaa36f851bc4f76b83cdb29722d0335c8f385967917e738d6799ae7b8388b47bba48735d6e99)
(k 0xf12845d073d9dfa7b9e27fa0a2a48f28dae12eef6599279)))))
(b 110
(b 202
(b 164
(k 0x474c52dca92640d9829a42a21c692649186b2caf)
(k 0x2dc18aad3c946349925ba36e726459d426f96ee9079424a9738489dd0b2b49965bbc385ce142e96b9321c2695bbdcaf0a91e4992bdde15e658d36b1e491759ae097a99221c9a4b7749c6ff))
(b 226
(b 112
(k 0xeb3c4ff3bcf3)
(b 182
(b 104
(k 0x2fcdf21cd726439dd27b9d6779be834247f)
(k 0x3bc22ad6264311de4697c3416eeb25d090bab47e8d6a8a5a848fe6bb8c759b6789ee8492e71886bacf13dcef1aee3419a4345d67792e719ee0a975855223c9326b8a5a0d094add2ff))
(b 192
(k 0x83244f125c659e4a93142a4d7488cb3c98aff1066b86d906b735d093fd1e3ace735cf325d0932cef0c3869ee6fbc4c50db549e66f8fe434ef18af3659aeff0a9a499)
(k 0x4cbfc3fd1e4b9ce6babe3c94239))))
(k 0x16b0f41996628b7051aa42a0a9519c681855072306194683424db2b42b0f3495e094af4c8549ae65a0cdb4241c2b74186dbfd5274a126bc3d2245)))
(k 0x43c41856976fd87a060eb9ba466dc3c1072316bc51b3cd033a56e9937c6126e4792e0bb16c4ce928c39e26879c2ad4c8ad59c771a4b3b1ce912e739ee3ccdd6a89))))
(b 94
(b 96
(b 72
(k 0x6596abb39cd71c47393638aa439e0678a1e749fe6b8df79902b101fba4f32a5fe35ca9384813cdc6176e135ce9204a94983f8eca9384549c4811658ea5)
(k 0xe32ac699c66b9d279a94a91c6639265d82b902e35295274840a8cd7294e32a5ff0f))
(b 136
(b 72
(k 0x2956257b34bb1de71871c0dee589d2c32e41bd19759026f9ca7188ca56ff2ecb930c817790d2e4af206879d273b1deea3)
(k 0x2a4bb2c47310f264a93396244b0cab06bae42a4098e12ae6a5885964749d6ff578e206f9aea6ff44a8cb582e0cd3ddc6a52a4e72ee1e1c654b0cb13a4bb4497279))
(b 176
(b 105
(k 0x7326d0b579126d07fabcb936c8c3fcb61fa1a8d92663972790b9759e22e5b271854bfcc738d0e6792661)
(k 0xc2b531cbb3649b0936c8e663abc294f20a912639e63855e31c931cc0cef149a6c8733cc2c3))
(b 196
(k 0xef85bfd5e44b6444b3c42c8952a965c8df0c3779e65d9b678b64e1579b42bca52d4a9669c210f85bbd0138ca9bc4f36197212d37dde799b6d939ce33ac85b3cf151984208c2bd)
(b 216
(k 0x3bcc2a330d1939cdf2f409391984892bd865eb841d266a4ce730b3c448da4c84a18a749ee739c6a330cf130820d5e6d0df169e252a1621241a4cb97498482d9)
(k 0x43dc6c32bcdf10bb7b84b92f43c61e8597a1850b52cbd7f972cf))))))
(b 110
(b 96
(b 182
(k 0x37de325384d74243c5be75a126c9c616e693ace32b5c26ba0c16b7882a6dadc7f348cea9)
(k 0x7fa0ca9414e3424eb42ce735c7b9e6869c6739268485bbcc86ba4a332d09419ae196f11bc868b3addfe719d21540d5323))
(b 76
(b 192
(k 0x61a3ca31461e6ad39aa671b14bd0f43f986398478c5461feeb3cd013dcdb5baa430db20fed92b4e61e86cbc4eb3cd6e83)
(k 0x113548c44395a491267faf4e922678ad620cc3248a944d7b371d6789fe749de7187aca878952b7314930f))
(k 0x43daa1e8e6578fe5197a81126a5a0628828d36833155e4c8b728cad2d6a59021dea324d5e830ad4ae1e1c98657b14826d)))
(b 92
(b 111
(k 0x153548f42a6a60d236b15de3c9d614a36d4c3d1247979c4c62a570b1b2548f26b9c654de695bfc849e67e9af03)
(k 0xff2a4355d27091e4983adaa73a94d723cfd12ccf819e474891ba4df7b9e61b2e938ce53cdfeb7))
(b 84
(k 0xa52b48324ca3093208d26aa064c839cd61ca3c9340d5a2b4739d67bc0cd535ce951c8c2c8825e8d25f9aa5887bc0c692fcd53a54661)
(k 0x3fceb1247b9fe309d2a92ecf11361c2b72942b5e6a32fc93419b40695ba06831b6461ccbb57a64bd)))))))⟩,
⟨(b 112
(b 176
(b 159
(k 0x10d39c732dc28e5a5bb0ccb095c359a7e9ce7b972a7a1cf3031a3d065190261a6a7ea0a204494640975333d3d9aad0e72dd06699864b91a82886c8d054b4f337d62e1)
(b 164
(b 72
(k 0x1864b93e438b42949716b8481)
(b 88
k0
(b 192
(k 0xe1b38baa78a49eb221eebf21cdfb98d73de9e1739159d0d235c241)
(k 0x106d91143d1548716e30cad365066690e410b1968c335c8f1cce12c5066392a510b0a0dae6d9e66399a698495fedf36d0e21a6f53d3d08356c0494bddb24b4f73f50d25af32ddc21b))))
(k 0x31ce5101849264f9ca6d996262df4252e7390112b72a1286ab4db27d9af3384414df6c8e67294653cb94b90e10ee566836e0a73b64a32c4cd1cc87469a6f7)))
(b 136
(b 174
(k 0x18e11aab276a9a0ca142db21193f8a7093a59aef3dd0137c30d6e2a6e923309669964948f4646b25c7768a564648f3dce94ad8eeb)
(k 0x1cecd1bce125c30d064692e7087af70494e670bace57e98624d0932cd937c8f284e125cbf779ae212df3849730c5f9464bb95ef0b))
(b 196
(b 180
(k 0x10d404d7414bf364e139c2e4e172bdc39d9a62866a0c975f9c20a590e6c9558c830c587b1c3ff36a9c25b2ef)
(b 174
(b 141
(k 0x5e5514961e30aa65cd536456758c9ea0a96dac615de12ef0406eacdc245a4652d48505b5996f33dc909de84a228c841c2521a99eee9)
(k 0x34cd708333436f3344595d66b9df3b052b35d6778418b46b9be96996290ef6692e4179d4c37d86335de65a763cc3cd06829ee62dadca78902bf))
(k 0x3dc11e84b64bf336d6ef10d4697221ad92b4f316902f13a553)))
(b 216
(b 174
(k 0x1a2f33f4b735cc73146f9de7999a102cd345197598b0d0c59090d2552d729fa08386b94df77996bf0de7e898b7ca5c652159de67b87ec652d4045d2129694a46905ded9)
(k 0xef66c348d484f3455090e77ea1a5f9ee3f4f739ce92b4c5235c26c83159abf28cc31bc933dc3157ee1167629ee20a129bb65df0b))
(b 158
k0
(b 226
(b 164
(k 0x27af33f5010ff809ded91234063a96a4287a2a639e6e10ad729de7589696f6b13596cedc2798e516ee13acef919030d)
(k 0xef123405d6e1484bf36412e56bacbf364e57e8c52c4a3104cd39ddf0b3cc42521759be72901799ae434df5f89dbcdb2ff))
(k 0x10d2fcd7137b5b64811850b39ceb)))))))
(b 92
(b 118
(b 176
(k 0xf341b854a639ca6bbdcff073bcd926999e5699608b69962a526cc72b5c2eb)
(b 174
(k 0x3bd067bb6415352985b2693ac1e6d9529361060d56cac779d26b9eed5)
(k 0x1eec92b50d354cf1a415acac147948dde1cecf31d1932cb74add609769a94b126dee4ac9b097168d2d91247918e7b92e6cb25e71312e569d61eed92b6560f76fbacd939d930b)))
(b 111
(b 124
(k 0x115964345a1a442523348b47989bcd0b1450f08a1fb4f43cd2288aa212919a4a9bfc73c2c48cd30f4145aef)
(b 100
(k 0x1c3057782959a508b5e602d75835fe81d4c54cff799fa87a06739ae709d323)
(k 0x5a2ab54590f4491e469114511d679b2c2274f28858baccd32cba226f3424ef2850f3fcd716a7c21eef1159a4b8a293)))
(b 117
(k 0x20250ba49925d03061c0ce14f996229a21016ab0ce140d32eb31430cc686869435314f9a2295aa1872354ce510f91aa6e14cbdc91992499322cefd7099619a9f3849732e06f3)
(b 113
(k 0x1921bec9364cf384ba6b833592e7364e133c20d92df35c5a9f1be4b92293114cb087a0a2abbdb2679961fe7098d0d394cf32d22c5081d4d9e6c9fe5293699)
(k 0x4f8b4869e66c9c274a1e81828dab230c50f7ba64a1)))))
(b 72
(b 118
(b 158
(k 0x4141a72d5296e6bbdc9b33d0b075b56e6294df2dc5d12e933ad011b2f7a989b9ae6fd4c36612759ae799ee5fdce56ff)
(k 0xa349437dd677b84d702de4679b852d31d0936cd77b873bcc12ea7d5e4665a5a3292a6393ee175c0c32c656c9ee758926b8df2561bc934b4d732d19316a681b65232dde6ff))
(b 117
(b 124
(k 0x47b950b38ce721c9b3850f3646da029084db0e1a09b868fc594bd2b43dc2f1)
(b 104
(k 0x2461a708b43c61a829fa739e670afc51)
(k 0x1ab2328285a46749e6eb43c282e73a53e499e6cd0335aa81759ca419ae3284fbad0133dd2ff21a439261bc8722852a7ce11ec8121c5af10818199617ef37f9c2499312048724de295)))
(b 113
(b 94
(k 0xe9041879b2ef394f30e14f9b28299ea50cf4fb5c870e9679b270a06e70708b4f740ce93183cdb29f384f7988fd39cf73150e24616a44411552b4848726cc977b7c679fe12b48bae06cb)
(k 0xdfa98b4e11ec8714437ca12e92e40873b34819d26ba36738b4f14f88a17497498eb65a44122e7778f31de82a1e85a128093e73b64cf12387a16e16f996c5))
(b 107
(b 127
k0
(b 121
(k 0x205053cc1ca77b34a17484c5be95a45e671bfd0315377a568ca22435e661a9e70bc40d97899a79a44ff1692a348df30e1a3950e20c3a59a4b9e691325de3a5aaf7)
(k 0x19a6cc349333cc90d9959ee70992ef10404171a5af7819de74b54a1)))
(k 0x11ee533cdb0f14a98a3fde674b7cc30f7618f13ccff144a99d279854db28327de2678b5be26f0b73a84cb)))))
(b 182
(b 163
(b 107
(k 0x28655a34ad2fc1eec33490270d9ca133442c41619565fcac659b26399a25ccd5f91a910934697e4b99ac9)
(b 97
(k 0x314958166292e23592b118a4184a46aaccd109b3a56425222e99a20992ad)
(k 0x67b149f34cc931c1c2915693e5584b557670fe9136d7e64b7c2127fcac691e5b2435626798e5f8df3ac73a0cbf25d5acb)))
(b 159
(k 0x212b13449918e5899a03db85c658b0ccd2b4e939d32a512d43891d9ce94ca568193e50992b70d15195a58895bfe1a529c216e58b85338198ecb)
(b 164
(b 151
(k 0xd95595c7f31c1be83589b6639865fa4c436ce4ba6e1230d628b5a470d38d374ed2f4a50663942b725e888a2a653b445ee6c98e9ba328a859ed646cd53b4ae1aa5)
(k 0x9364b4c30d267b94ad92fcd133c6b9a621b293dc81c65254ad3161a22e30c924d864154130d6e56b6c1269192849b64cd35ca580891d153521deedf))
(k 0x129569a70d18ae12fc2e6ff959fa70992e940c24d62618b16f98e242e31326292e9694263b856e6d89b9bc7b1145d1a4813449323469c3470a1c4858606791a22e3709ae74a654af7))))
(b 42
(b 202
(b 164
(k 0x13b5ba648696e694143156e569265594a10d6dadc9315ad74cd4d2b)
(k 0x4098ae70eb85adc9935c932564c85f903135092666992ef04fb0c932dcdf384c58985f8b4a131616f70ef32d32558759052b56861a64d73a57e1dec332ce924cbf37cd76a98aff))
(b 192
(b 94
(k 0x824c8e264ac43c879a7c869c6cf40c71b24435d671b543c5c6e10413c9921484f95c2920c41348e2f761956a5)
(k 0xa3314d23dc958195630daa451ce6293640c293241d1654a5d0f75f9a20d76697e69499c24f87ba4d133fcf11c2c29d61e30d40d1379a127382fe1a819aac3325eea54c828dbe5f9a58b67))
(k 0x335cf670c4285ce7b97e4682b58a690ad6ca64a179d4ce917e3486fb149935c20d3234afea611a82a4d9295bc4314d24683bcd2df424f7b3a56ff)))
(b 117
(b 164
(k 0x26280bcccf4d4d73dc9885a4c97279c0c315ca6b99e32967315870d041ae6027ba267ea768698ae1)
(k 0x1eecd384c5454930e5454c97b8b3b850d132c979c4c2659a7b9aa5f9965c927030eb4c9aa48abab59ae038dad8b0d40c1c61a9ad9de6ff))
(b 97
(k 0x58bdccd3143cd5a6a9ee619c264c4c2b521234b9799aaff109798b12e4c37b893030692c5ae5198a6199255972f1)
(b 127
(k 0x2c606eb1c2859aaef0ad799866bbfcbf)
(k 0xc5384f310956972629c25f9fc18ae1589366399a0ff48bccc35f856b84ab30c61afcd618aa331c7f9ee629c2bf334aedf17e21a5c932a09fe43ab4b1789ce7ba16468b9334ff23509172f7819aad7))))))))),
(b 104
(b 82
(b 123
(b 121
(k 0x8f1dc832147e98a6c8c4b11fa62ac22d9626d)
(k 0x2dcb31545a96e8798f492ec1a90e5b906589191057350c2141c351551749e7622eb7334ee2a6fd50e1eaf0876696e4b906232636cc045ba861b3193f57675841b4ccd26c69b1caf25))
(b 135
(b 193
(k 0x2d4b11762127b1dd6e4996a58dc423c571dd6f4513f4790e41adf1918e97)
(k 0x25c25d5e5ba5a5d962419cd0139c43dce348855792e8f0775b94a419624992e3bca521c9796a740ee7b5b98e5a962e911e5292e718bb29497639063b84babd623f4352c44b109839dd6e57))
(b 147
(k 0x2ec572d4b1194f30578485f8f4ca4251e770bba1a6684a0eb3c3c54e661cc8f9f8fdb79eb25)
(b 129
(k 0x88a3284a02970ae75a024793aa5084c65c6758ee7491e2feb3bd64a87ad4398f692a022b86b759e63a46523dcebb)
(k 0x8b9ecaf08bbd52e4eb8d091ccb13b4e73cc1ea915f95e59a0212ee923d251cc244973d8e7095d93ad9)))))
(b 178
(b 135
(k 0x149292358d335405252bc28d0a6f8d64396a54bf4c5067a2830e42573a50942899514af1a47b1acfab7)
(k 0x7a87ac2501295ae47adcc72ecef20c914d4c526a629da2fc3e932b743d437a92ab78358ab3b5bd0f28dfadf))
(b 190
(b 135
(k 0xed3d54543d11455091257ab140faa94e95e0f69d2dd3139cf5a296a3d4d6fd25c2bdfa80a2a9f9d319)
(k 0xe335cd944436632364b538c8f2956e7e98af539c8c98e669fa7aaec06d4b97ef55b86ca554538ced7e98a1c6af2fc1f55e5fb6632c3))
(b 214
(b 173
(k 0x34cbb31cb72a4b530c28d0a2e92aaf17669a1257a2a5a9867ac9421586bf)
(b 187
(k 0x34d53492ccef2d4df085275866f9a6af2ec8a9ea6fa6a43afc849a6e70b77a8cacce12419db25)
(k 0x1eb0d4851720c216127acd515171849de255093b9be41884a0d4727121a19be28757455ea5da4a1776d38ce949612b7)))
(b 226
(b 70
(b 187
(k 0x3d6127d55cb5be4429c692cfc61aba187392dd4921612aba7f851fb3313f92a029d)
(k 0x495870d654bad7b3f51d0d3419227a98b0f0bde1491314ab09054955fa529ae3586b7582746ea9264855bc04405865d9de6fa1ebf))
(b 34
(k 0x1ada6a92ecc30c34196e5503ca4c9ab30bf479ae73a126d0d75ba665f869adceb28c8b24552212b73acfd2fd867d0c5a4866809ce3793216ec335c495fa144394a5b98a1d6e7404c3548da9d)
(k 0x2dc831e4910aa9d0d26d26430d6e85)))
(b 70
(b 238
(k 0x773d4eb494e9272a0a8aa4a7715077494c35ee2a869d290842ade133f3f434e12a19d66185ba15433b90192be47a94a2a82ad0d867795e0df41d0c91598db0f)
(b 208
(k 0x153685015cd81674776140ef214ee0288a1b57635251453ba4279b0a7496b3be4b3f191619de3e9669fb1b0f)
(k 0x7cc55393a533645350f9435d680a122134d22b25444f95ae333f3f413f619a6529df7d25a9230b09646761ac9c3153b0f)))
k0))))))
(b 114
(b 167
(b 67
(k 0x25491a19fa929aea937c50df28ca1a969facd06b4898a619fad9)
(k 0x425a69326cd71451a56e629224a9d6244753b5f2232ed365434d4eb35c837324a0b8d6769362a47b2bc9309369c659a3adae5b5434d4fd465b35d052cd5b26f9864ba326b9d731))
(b 181
(k 0xef23cd135c14ad73d8d23b95e519e6df1094c511484eb3d92a1d67720c8f578932549b20ceb34b0c358ee768a92754a3f52d479275fd1f2da57d3d0712a96af687d6e12d3)
(b 195
(b 133
(k 0xa525c9b214bb3ac425da7ca0e8ca2a77)
(k 0x1a6572c4972eceb39c315198aa026ba4e3653549e1275dcc7686ccd61293cc4ada7657a02202699a4e73086cc24e735ced465073b843b4cd74d4f93b64a83))
(b 175
k0
(b 209
(k 0x25cdf23c5194a6192e47b4c6c8b7aeca5455be76a4214b194c53520d2d41c61c84ed0ae41a321072d1a56f09699ae93)
(k 0x455213f45da42739b276c64131969ecef699fa6b9be16e11b4ca34b4bb929cf09))))))
(b 124
(b 102
(b 107
(k 0x525a6c74050d30c15d09a4a0268b8c1ec8a0c730986e30f23ab350f2b996f5)
(k 0x101424f53ac7ea927a85784a02d3084b8cee4c9da2b9369692540506c31d669a0284884b8c9b3b58630cd302fa1c6b69986574c49932deaa9))
(b 109
k0
(b 90
(k 0x759965720e8b8bb8490e4bace7988317c3b26d869923c1de2e4790e4b9e65f8494c6d339cbf1ed7613234912b718586a3)
(k 0x1c65b9629708ba5cae61a9431c9b5a8cb37d62057699a445404e72fc73528ca91084b8ced6192e2de6549d0f4fd095a9f21eac31948f3cce31065d91f095b818adc55164971e43d1354a99))))
(b 194
(b 214
(b 90
(k 0x16d1d64e93265a42b709951aec4852ebf25411ec775a12334970f5a6af)
(k 0x32a44611a47926412eb11dc9b2dcbb488425635b2fcb52ed3222cbb3343d25d5e7528c2a6921c7093bceb3d99618ecb73863b4c8357a7432dce52834d6d494856a32ca32d4df5f8309d40d0f55e95))
(b 220
(b 82
(k 0x186fd10dc09df2d58c953e4202e387a948b92694aec3a4c3579222bc794eb1c25ca5335326384192ee324cc75a84cb8c93588d9334975797709)
(b 70
(k 0x109254af18469224792442ed6e669ae4892a4da145b8a92bda6809d60528317c9531c8961830d06991e54a9d)
(k 0x212e34c922448f257954212b74c95e851860832aa64794e95e349220d34cb0ccd2fc51aeccb42a5245)))
(b 208
(k 0x349223c95e5d2928095e639223ca740bac34c93a5da2e176419751757a02850792ec3cba465488bb2d4cb39cb14040a4aac34c88b25c550f44c8921ea155e09214abcb1294e74053a75)
(b 82
(k 0x38dd284a450130c8516e5a9625da0212f532ee129916280a7486a124e89d5ad8eaf)
(k 0x264425c65798e2c48498e52aa4cb2bcba9d03095f532e8f2950699156e4884cafd495292a4e83d1749557a0285)))))
(b 214
(b 98
(k 0xf31928cfd30c7a82bb4cf52fe3230dfa525d6a907a9e52241834c25218c888a4af57581fc946128c9297e2b9e4d13adfab50312e8e62d92e34884a0c31d3a4ba2aeb4d4c212ef531c7a3690aaf)
(b 90
(k 0x14abf4c9963d30c9d1ce1e8de5297632832d0615d763d27665884d14ed92994bf29532b71d68a9da7ea123ad0612e8331c6b1a6518e6a51eabc79)
(b 102
(k 0x6185c4273996a91d430dfa65ac47a8a91d46f1499673912286d33d4c33accab7077184831493f3a8daaf)
(b 82
(k 0x29479194464b74b9768484b8a46939ceb52832ede792ec6558a4430c653b4b1484a5b7a1214b194d4eb1764baddd20f2bf1a43d4967e992de3a4831cc38cc29716c523684bba47aaf)
(k 0xb50b7078ba3482fd0617052b726a64650df2ecda34834d4aa90c73caecb137c9a464b52c4ca91)))))
(b 204
(b 90
(k 0x2fd4a9909fc54eaab8ca294759a661a0c1d8627d106b794a9f8f46999532b70cd3e91e528ea9fa0e4fcb73ad2e424eb30d06146831a6971eabc79)
(b 102
(k 0x3ac8698e7e9ea265d644aa4651e434dfa65a02b103b98f6f3a87507da18f531ceb6f4fc2eaf252b7837b4ccb869213accb639430a441194528fa268ca99225eab7)
(b 98
(k 0x790613a9121e9464b8b7914753cad461862838fd3acc3228baa903ab0c62af)
(b 100
(b 82
(k 0xc54b5ed3f1e4f53a4650d37e88ba86b537cbb25d6796887c5d4a9f9da29431232759fa7a8a4bb195876f)
(k 0xab9159c3d14a186e3419764d0a93392e41875ad4f228c7a07a4d02aaa5ea418c4935b9f465))
(k 0x52dbd1928cfd2dc971521e88209ae7c930f22c350f47d41d174fcea30912af)))))
(b 224
(b 159
(k 0x86dbc578ea4ed6c5d0af2562e3c9523293a80dfd67)
(k 0x85212419d28b87b5d8ca54a44c92743a9925790a5192a54a3e20c952eccab388915b5a9965f9629128c85274f3350914993654946032d6cc2b54a90a254a35793afd))
k0)))))))⟩⟩⟩,
⟨⟨⟨(b 161
(b 216
(b 76
(b 109
(k 0x4fa3e97a9eb3891cfd4f59c051d1cd3723a6695a5b9e6fd0e12d435a8946258e52f59705)
(b 114
(k 0x33b6d265293e5ab85093ecdf364cd1014f9a25ab5c23e9f21c753ee02c3)
(k 0x86b0c215e64db2ce1344849a214f42c24fd1ccd74f97e40b3424ce6063092dce126d12668ea3e84255a51d3ce142902c5)))
(b 88
(b 90
(k 0x13713e9b85a65a5c13e2d068b21a85220b342b5de658aac5)
(k 0x5b99a9d22cbd3242a5fa7d9965593e1967330cb78696c2c46d4b9524e97a93035668de0aab532c2d27d2e09ab727c671f435105522020d1b509494f3164fb0958aad))
(b 100
(k 0x8530cb71bcd1384c90e11bcc32daa493084954f35c8ea3e926424e14656730c9d2133742a5c2dd3b2dacea8946213374050acd)
(b 92
(k 0x72a93149f30c0b53e8525cb50756498a4b952930452a93e08aa927c5a2e89b9541974f4e9528f9c22d3cd8a49ab44e865a74732c4a92dc9f169aeb9)
(k 0xc3134ad24c12eab4995a41214499563695a04b9d4db59a4c0b56662ab4f33e9721cc870fb25c731f58a598c63fab447c72228ba93087628de3fae53a53c8493a7598ab930ce1185669757b1d50a59)))))
(b 206
(b 181
(k 0x1ae79cbd111cd474742ddee75a5ea898a84993233bc619ee6d9d6809966f9af0b)
(b 118
(k 0x3cd2e84c8c2751254c2c6ca4a6f996848df4e97e799ae79)
(b 111
(k 0x57c5954d3ad350f9236588127c66952b7316770128c65832e476555519b7a12c4ac2485094dca3465df0b4948c96a5f92616eb524cb36b9ce5d58afb)
(k 0x6fbcc688d26297afb40430e6a6ca129790179a3a36c1d566368bac335c9d858c3166d73cc9d315f693))))
(b 126
(b 109
(k 0x8d95a4092ecd1119bb0cb5025dfa935b849bdd86e1)
(k 0x12e66a150d1e43850a79afc569c2b50f76192e66a6e739b62fcb7435c29f01d642b361861bcd1f25d373ddb65f902738c348c8325c8c9fa792f5c293))
(b 196
(b 180
(k 0xad73972bd9beb0d3c15b654a68a97dbd0d63d7757c3bd114e866bbc85bda1337)
(k 0x2ee8dd3cad4356f51c42a02d39e684b36b9b32c7aee7da8eafcec3dd2959d91a79354266ea3a1a0cda7a149751d5f26eb74bedf23))
(b 188
k0
(b 226
(b 76
(k 0x7b85a40af44a6f6afa3e9ba8e7d8f3979e54b0a9a7a02619e684a5f23)
(b 86
(k 0x155859271f4352d52d23214385fa8484ca150d4253a40a5e186f74261737)
(k 0x4b4ab2cd370341b48c710c4992e4778e69790b49a3a7d9324b8569ccd75c9e45b9725f996689265999a85042d2e81569325ca8e38456bf4d725f090efaec2e6e55)))
(k 0x24b0b4ed3550d4b4a57721a216a930d3b9b972094bdeef4f4142cca31cc8557cf33752cb705eb860aa7cbcfb34ded47)))))))
(b 165
(b 216
(b 124
(b 90
(k 0x14f2242d0c4750b7ab49b16a047d1096c9367d9c26d851936418b4db4bc20dde65d3d5a69)
(k 0x1e8daad0b46522c971d4146696c842462690579387a4f8baaf8b55a890a51545a86936498d28115aa393670a747d))
(b 109
(k 0x2d869549919493134412544196e1c273424e536cc35581ea0d124f9fa4a9a47d14f8d9ca0e6ab849b64f9fa81034c6cbd70902499d4b9)
(b 119
(k 0x3ea4c7b344cb27cbf1d42ddc24e8fa2a97e0d2fd24d9299)
(b 99
(k 0x215129f24c170bf3189f465de27d96810856c8a7a15c2398fa5f820d3d269909f939967d97e10526751b210a4eb64bf2c912b9)
(k 0x4fb0cd10ef52841ab50d2dc991d5265f8242891692a4e902ad02ed242d1d612909fac91f4bf4f9a2cd32cb9)))))
(b 126
(b 97
(k 0x1094f91e4b97eef25ac33ecad2ecfd0b13c9fa8d9521d4fd46d76e10778ce3aacca520cf22beef1d56743646db)
(k 0x1e4ea70c9ceb2aca32dcbb0fd4b9f66f976bf2f42c5023a86224f292b50d919ce9f212669d696a2a7e96e5f88d9e5c25d986a9))
(b 206
(b 181
(k 0x15697b5d1d654b70a99d8f275b9c3af2a2daab3ae762a4eb3cd04212a9399364199a6193a454e55ba3b23)
(b 111
(k 0x2ab1b2e4bf32ca906ba7e828ca5e7d9026595309)
(k 0x84aacfb1ca4ba4e61b84b726c32d5680a32141a29ddc2908b32649f0b4812f4cb1a5f71b2fc12ebf9d8f23dc9d08cc24b13c932169124ea5db2758d2b9)))
(b 196
(k 0x2ef273852f51427e9ead3ed0d22b3b0a2bbca94856f4b55a5f9c297c8d47)
(b 226
(b 181
(k 0x29666b1c540d2ad629d7092dd51484066a16922d4be46709cf27)
(k 0x314cd1cd412dd5a4b8fb210db42a024b98a1732f215294d410b29caa4697c9e120efa092ead344bb7eb6462a663ca8e909fafb085938629da4649a5a7e8968aa91bf55a5e8fae1))
(k 0x26a797e90d141869c25cc554f4b65e9086cae50d0c4bd0ad4357a17242b64e14bd0d3c9a64f7b))))))
(b 163
(b 141
(b 180
(k 0x2142151e4d94a25cc33352721062ab51e9bbf4a92e424f5359d3f5697251a8a9b847d150548d270f2b90a29dd1e52cdd5309)
(b 216
(k 0xb3127829662158b1b18b211519398a24e894647d274999187b19cad404a336e6b0903ed0a9723d621129723ca32055afd)
(b 192
(k 0xa29eeb3a4e80a1a87d04fd1fa8497209a932e67e971624c97e43d52c9)
(k 0xfd25ef642a3a7da8e266693f53549d2d426ce1d4c525d1d1478dbecad9f849a5ca52ac4d6129694aa9649e4475662125893649aacdb19d1d549f67e906bd))))
(b 121
(k 0x36deea9314c93ec8537c1fa81859c21030b549927d976ad24a729fa0854dc151d3ec42bf5c2970958594a4d93e204e536cfd548aecd)
(b 151
(k 0x24e3a4749782992a9214fb43413549b0dee13e857e87ea5e0ab1)
(b 126
(k 0x42427e1a7e81dd6285a7c9b265020d69529e79154971f41dd3e568f28154b348f2d4c3)
(k 0x37c9d32c3dd0ac323c13abb485ce7e9b661beca90e52c4df30e1a7d885b14df3ecfd425212edce10991a14a925c49e0a869fb53242242c54fca973a6e82a1a7ec2d9aad)))))
(b 159
(b 171
(k 0xcb414b713f2ed396596e5897290b9cfd36cf721e13a2eafe98cfe3614658937418690ad1)
(b 126
(k 0x43a15fa61adc79424a310d66a02849c20834091ecd2ece17e9869f41428cad385fab510280a125b9767b986a9)
(k 0x3342dcd123d012a50e335be6592d618c55b55b0d10d4b51558a0a2a50d2c4972152921ab77b8b1236b72a4bb2b47d2d5fae1)))
(b 169
(k 0x424bf3249f4a5012d487bec14a54cddb27d97a5b854c24b794b845b8fa4dd3b485230b9ac99b3f3ed0d4d57e48d050939ba5d592149d4d4fb126257379d886cfe467daddc2e5)
(b 157
(b 171
(b 119
(k 0x1455b96cbd70a4c2ccbd3ec6cb912b498eea285a2a8875c95a9d)
(k 0x13ee10de708fa4d8d2418ead7084b950e8d94ad136456946729264093e5281729b9fb2d3a09f72adcb12cc853f5c213f56b2e12c5))
(k 0x3361684ab4bb37c5db249b1534d56e649be5d9532ecc94455ae1))
(k 0x49a3e58bf418b1f4a682d143482a1a7ea7e5dafc2ac974996ed7))))))),
(b 72
(b 86
(b 190
(k 0x3349f514e73ed311be4ea3af53c427deac8b0aff)
(k 0x2d4ac1d789c2cbc9d56c750719ee63e14eb3f031dd73342d2b4693ec882c8ce41a349f3fc5a4ed5c246e13f45a99a563aabe3d49d334ff85831e6273cbcd13fc9d1ce91cadd767))
(b 98
(b 91
(k 0xb947c3ad1a84a3e939ee5cccc493fc3348a5c870ae56e9d172769be7f90b2ddea2ddd74f)
(k 0x2a4b72e4550a517d0a41952d90934e952419b27191e7a9be5ab547085e4f9be5b8b6468fe172e136cb516cdf41a6c335ca6c9ea719724798e21aeb3d4e72a4f7698b72a54f3545bae5c273))
(b 102
(b 218
(k 0x1ac8f1dc21c6adb16e4d8b235926ed07ba4cff0797283)
(k 0x1ddaa2dd1f51ceb438d485aeea39d66d8eb6f20c3d90ea384b93f4f21ca930c22d1d064d1722c91e23e329a8268b506438ed1cf678583b9ec1d23c0f20ceb3f))
(b 82
(k 0x742dd1e4190e3b93e5ccfd1f14a0a579b6487429524d879905335c8385e6d920ca91e69b154e721d8f27)
(b 94
(b 194
(k 0x42a94d716cb936c9326c26e1a7092659079a15b26a9fe36cbb5c90e830873c5fa829ee3dce11cc9b798e11cdd6c7)
(k 0x1c27b2c91e04b7b9fe0f858618cef737cfb3fcf1418479060f2a49b75d5c43870c64672a4873ad4aa39fa39830daa70a94eb36cdf51c732d5064d))
(k 0xd724c832dc4b93e02d79c9c1d4797212c93ae43f27d4ad92aeb3abe7fab69588f2964e1872d1dc9f02d07a0c4d09f769d673a969ed502d074d924c454794a87))))))
(b 60
(b 82
(k 0x1474392e4d08cb8e1243531799f61e6c7134a1a32e37bcfc759b23990e2d9360f316a6c7321d8f27)
(b 90
(b 214
(k 0x709cc37d6e4193e52b64738a21ce833ac9f31ab42dd1e24ec339d063dce738d4ad51d64f88f5b98e9392a87)
(k 0x50c9b2f2546aa5e1ee79a4b551de4e10e56b9cf53ecf34be879113e73a4e75841a7cff3f5273acb7378e64392727cf53f4b74996f1d7572547310d79c9dc367))
(b 92
(b 190
(k 0x15a41a3298bb4f52dcfd49cff)
(k 0x42d573fceb1df229982b722e71dce1394f393a8e450ed3f6622622d424ff858a99e686926e73fe4f67106058967f9ea26856826350744d438ee1dc43a62549a241b1c5b4f))
(k 0x50c4d0776a8524189b3f3fd1f0773180b6af533fd6f13506459648705692eae7fa7ea38a2a7a3e0eba19cc8319d273fc7b4c42b6123b936479e663144ba95))))
(b 180
(b 92
(b 214
(k 0x3864656bacd704572a8a5c98e0b7090f45156bb4398a233863a1c9a3b90a2c87a3f4a9424d756b9c4d90e728eb56a62f5)
(b 226
(k 0x1cb232b4e13ec2b61293a6254856c9d097091ee73fc8ea62f5)
(k 0x13f5dc08af74366673d5cff0f7439c22a95b272ae55d272e6d6cdcac4948aaba7e3aa469592f2e4751142b5d67287a288ab27b5e445ad577ab0a19a56c25db1f)))
(b 68
(b 102
(k 0x3d53f53c4c4ada7a1a7f8f58fe14b91d66ba5a3b4e17a84d20d3f73d9c385da758fa2f9ca8f9eb57)
(k 0x116f726ca527c9747c4d01edeac36c9360f791ab3571347bc9dc28d2b4a1850dc2eb3dd093fd3f1d450deb1fc28e127c672348f28c30d1a8fd5c3b56a739c3671683dd1b571d6667d))
(b 102
k0
(b 64
(b 98
(k 0xeb569b28f056dbdce6daaa72a0a25aa4d119195a8656ace15ae7939ea222e722e9ee1)
(k 0x73c9cc717c7726d1f0d92b41e850d44d29eb3b0a7086abbaae079764d91e25aeb93a344bf0a9588d47cff4fed699846bacd739d1f3feae35c8f9fef533475ab256b9ece7d))
(b 82
(k 0x1ee3b98f3f134851cf27)
(b 86
(k 0x17750cc348d533fc5d16b7b8ba7fa1243e453f0a94b5d66b9c2728677a9263ace1425cf670a9a991e499ff1f)
(k 0xe15290e0fd864b96a4d55d272d62e843d5cff4bd43c88438b4e72b49349ece38416ef57b8a573b54294965ba1e9e85)))))))
(b 192
(b 68
(b 102
(k 0x5cd3c754351f0834c69e8f9da7a9feb7e147d1ce7285cd3dda7ad5c709ea7f8e153cff7e8ed2b5d767)
(k 0x3b63f3304c1d0f415a3d5c8c74f15426ce15ca1a16ee749ece8f8b41da7be167e2ce2d939d412ed730daa9391925d270f5b23ad270f49770a341eb858fb223a9330b4739a6eb24ece7d))
(b 56
(b 82
(k 0x1356451f9fe15670b75c9a24d9b286c9d47)
(k 0xf5d64d08fe16be33847c7ca92349321c01c888d1e9f4552dd271ee97873b848715cc3ab8708b6ce1aeb928c871e616d9c8d93820d266d96eb9093619c27394ad518633a1e9e85))
(b 44
(k 0xaf92a1eb2293974871361d6731dcff2aade4183d26a344c55a39a1ab384543a14154873664e9f89a6a9da4d9ea75)
(k 0x26c7312cad16c831d62b4873396e0be43d7c2d23e1699c4685a079cc1a1bc2b572671dc5b1fa699c27aa32759cc424d21449ee6b3b22551f42b48a8f8fa5c8f44ff0a9387a75))))
(b 82
k0
(b 216
(b 36
(b 68
(k 0x52b5cc3385273ac46a662b63ec89f54f0e65ca62b3a1a20cfd3d54f29ef7a18fa464d138ce5262ed3f63e9d)
(k 0xad1ccff2e93a43952951341e89a0c79387a5550dd61cc3d115068d1da4392f49d5a7fa141cc9a136557594f2b4e14bd0a2868d47cfa41))
(b 92
(k 0x6454759c8d0b44395b1f03865eeb4696e55)
(k 0x439c2b91cc7b0eb93a9e8f83d6af434e9744d0677a9ee76a4e24ee121dd68d10e26856b9c9619c45708a1b64ad2ea1429497268aa93887384294ce669d74324cad0b74392656c9d0a41)))
(b 36
(b 86
(k 0x2865d4d51f464f712fc8ace96a66eb0f4fd)
(b 90
(k 0xabcd49f57c3cedf434cc3228326cbcff0ad365e2288ad7381755a70a0cb727de727)
(k 0x5cb84732e90e2287a2685f1ac6f21ca91b24395a8f0a923dd67728a5449ca22687a1c6cd28cd1384c70772a92e9b24e269cdd6134e31cd068d)))
(b 92
(k 0x12739c0e6e793bf4ed0ff49c731692a1eadc4d90e5c95aeb1b233a7ea38e68f95a2e52f51dd67e93443ace989fa55)
(b 90
(k 0x13f2f0e121cce3191408352b64963b812de727569742b52aa18ee9789a512621dab739d093ce5670883a19fa1c2f7364fd0e122a1286bcc5295a3bb9e4e41)
(k 0x1431cc10ef75c8b92e9061eace39a9e0cf2517cad0ce7721ca28f89a951045c90e2e8d91cc9a14a3992e4d20839e4e670f41de4e2692a1ebaca28d))))))))))⟩,
⟨(b 178
(b 124
(k 0x24a44bd48799a69a85170791c5eab34a50d31c3d64aa097684a2e101849ea9699ab7c29e685)
(b 117
(b 90
(k 0x32d092ec6b9db013346cbd422d252b966579174952d42532d3)
(b 104
(k 0x4056acd3cc8f2ec1d2313a8ca05712a12810c4fad312d928de3da021e65d59a2e43d3345d2d424ea177353b50d34cfadf)
(k 0x75134657aa64a724cc72bc19a26bd5454a4934c912539f443cea358fa4b9e6b3)))
(k 0x1b25dc252d334df22e5996a659a69698ef53b41bea187a8a9c90a94887b64d33a4ed31e6a8305abbd9a5191694a6a809762c4952cc2168a3eabda60b35a97657bd48695e80a5292a85befd)))
(b 190
(b 124
(k 0x1c6f50f5548e2848cab330c812247a8d31da52bd4f66899650849b4ccb31cf5928cd4a421da66fbd4cb5149b346029d)
(b 117
(b 102
(k 0x49c45d069396632a4c6f9a665c3469b1c287010bbd414a5d6c841aa4af1ac6569902a1)
(b 114
(k 0xf6a122c872a4af0a11e9527a8a142602a19f4439524792e6e9c4e3)
(k 0x8a99194dd1923d906449164c902a10c44d2bca7152579125d9be6692e1c6310f4bb33497195320e37ab34fb30c430c53522cbb39c232e7749019298684b4d427d)))
(b 89
(k 0x71ad49d119849ae23280b653a76916c34d4bb15e949bacb1523690244884ad4c34a9193f50959a022c4c724a3d902a14eb4c436327ea2ea190950cfd6ea02df)
(b 173
(k 0x7ab34bb3648f057926956ca127195263976768f524cc7434e366b0c2a4d65d9464598e58986050b0d2a671b51957850abcb32c53ad30b57a91e6994658976df)
(k 0xe3a9c24df3ed29404425a67da86329c630ce7364e380a84dd05aa54ae53942599be4e94d31ce305d4a93a36a855e284e35f850aecd338dcf19)))))
(b 186
(b 82
(b 208
(k 0x13a9929c52ba4950f55dd9190a8ab39d36302ed8114b75322a2a1bf98ea9b430f15150aee2eb5b484c72bd01c8ac727)
(b 238
(b 173
(k 0x8731429224b12d4952bc852ec1bcd35b9765a97e668f2a1)
(k 0x2852d424f52bc1554a214a54e9621a7514b50937d42c50d3749366f95e0a5c3b4d6337deb3522a7a93626af5485c6b189d284a729531749a2eb))
(b 220
(b 173
(k 0x335ea75ad4d927429dd6809ea5db0c31d3a5a9624ab4c57906589764a926df)
(b 158
(k 0x2748caea98b0280a133f3d4aeac699d9c529923c90a2dceb34d352ecd94c98e18ab72c53b6f)
(k 0x96c652726a8ca4f0935c9a98a96aa2f5069cb4b135eeb2531c34e1e0a5ba96b6f43caf29d337aa7e93825ed6b530cb129caf4d612e3)))
(b 226
(k 0x9998f492fd15494264a57a90a5093a1be61a849326c9d2c5fb6f01e54af54c92e638412c4a54e94e5b4cd3ad25404d31d669a7542e9)
(k 0xb5c8415f19b7a6af515f091098cd3462d2d8c8babadea6fa6a8ac9463ea217719232d30af96b7cebb7a12fd)))))
(b 214
(k 0x14a90a7e849ba41a5a5fc642bc2e6487ad5d3f36902848ca2aef534d5152d3f4550942adc15ee39096f5d4952a4a5544c76654b7aa7e8abac5469630d19524bf2d4df2bc95b7a12fd)
(b 226
(k 0xda4c9021729c890d4292d337d093ac2e464c5454fd425216383a552c550cfd28414b6f2284d204710b942b77aa741576653ab72fca720c2e5d830dfb6f55d15424bf0a375aed8a85)
(b 238
(k 0x2dcf6408816295e498f29d2241029d2ed8a3ad910f55e5394a8532465041bf430dea57bacdd4a8294f6c51bc8720d0d204792c4af4e94e07aaf16e4eb14a742914a1)
(b 250
(k 0x10af543d27254368ce419ba62a4e15ef549d0a4ad340aa991853a538f234d1942841b0cdf4a976fd13a7ea422286d134792861e4a818652a14554e8f22d2564f43)
(k 0x3f49d55d271277eaae851b4abd0cc9))))))
(b 214
k0
(b 226
k0
(b 182
(b 82
(b 208
(b 230
(k 0xa54a579e64b9242d3a48102acb59a648cd3c87a9aa6430c7940a844c892ba95e508e21a6dd1265a186b7638f23650d16cdd31c792854a9d)
(k 0x302cd2842ede66195e248c35398a3c94239cdd2bca14052d4ee440f53266902628f219c795096653d7c25ab74e87a57966538f29a9e77f))
(b 238
(k 0x86bf5513ed3f38c31d09c3c843f509699de7d90d6f9c72d3cc3d66335)
(b 220
(k 0x294b3274b73f5094cce34043cdba639093bcdf7e9c72d069a75dea8a72749c634ce384a032712e3c821a2d84a65336698e4d9be212df539661baa738cb3799095bca53a4fb4053f4b53b19)
(k 0xa56296a5d94e599097a8fd1ecd350869a858f4907a539c67a98a3c86fcccc33a4a8b8d42bf1e66198e99a1221279c65c6af2a284a7e26b0930dc701))))
(b 238
(k 0x494b479484d73cd351b4892042d15434cc396a4233a6a1ec81114b328434e5a90942809756e1433124cc74b58a9d)
(b 70
(k 0x7d16e369a6a1294c320489314af29caf98a93ab60f350e8686b3054c64c5c8a4e086add06618f39121ac5ad9ea8094221a83284c50dd4196e3c98a3d4af524e750e46869d)
(b 58
(k 0xe307959933433152731c33479055320b74caa4a320ca73e98e152629a6379963cc34525a67a95e61b1d3b91)
(k 0x1c679268e2990938c9926d2bc0c532519063c92e6e912539f4c50c32deb673996a49ea3755e62a029d)))))
(b 194
(b 82
(b 208
(k 0x282fd4044864b1935c6fa32748aed456390e842fd868ca8280e4577)
(b 220
(k 0x1ba9d334e331d6b47469c346c9966199a5d96b2554d24d25699be80869ad4c32c4b329dc709)
(k 0x3bd1d43549505394a4fb5bce319a4e94a9faa2999d2b59c7190d992a929a99a34dc66fc243f4e9515420b7529870971a5301)))
(b 70
(b 232
(k 0x37d497ea8b1938cdd075b0dfb0d116d09753ad295499a6f8ef3ad254a92580c54599c64a9865b8b728495669be53849552d330ccd2dcdf39c94c053b09)
(k 0x275a675bf4fb4750113542966254992ed9a6f82a5b269a0c672dd014e94f090286430138cc7d0b22c2ad66f83ad86fd4861b43))
(b 58
(k 0xdd1c4e3185a10d363986d099a75a542ed462ed4a579d65b98628cb72bd9a850a5808c334ceb37ccb2a61a30caf21c793148aa12a963a529d)
(k 0x2a50915424e123da428aa029d224106c38ca1a1a671d6d012be125f9ae85))))
k0))))))),
(b 180
(b 111
(k 0x3892e6689ba04553345925e262d2e45d2ec892bc778b92bc817188aff04207e5d0b4ef4dc71ae49f36cd1154b214acc25ecea78ba57871b84d139c5d2ce42935020ed3b936419c6810a4312a836c5)
(b 131
(k 0x27ccd2a4b920497164719de7a952ff0bbb8972549b68c92e1c9028d0e37092e40a0ac5)
(b 151
(b 124
(k 0xe72142de76989a30d2e50509b61a0a0d6f75b976f50aa578f755d4f30898add02e3)
(b 114
(k 0x16b448d174551947505bbd69eaba5a869c69f838def5353d7b2a66e6116e5793e68a6259)
(k 0x2e54f4243aa9ea91ee5d9522a994812bd770a9c25ce71972152f54b4e743c55415ee8d1374b9764991b13)))
(b 101
(k 0x3d4b92158acb35cd13341ea5362b6c46b7c3d4e762966689c6345fefb0df66906549b6618db2bc7534c292e489598f536cef30d8b0d)
(k 0x3fcb739cd1098cb586e315265a824f9de718fe9092e7d9ea335be186f738cb735cd132cdf18665c4d0eed)))))
(b 124
(b 72
(b 240
(b 131
(k 0x14f73a6e8ccd49b9ea5cc744266f05)
(k 0x1053cce339cd13bc6da3a61a0282a6271bb43cd72429ea8d9472a60a22abb3cd052dc9b71b847fa12a0a1a8da6e1c315424ef7388a95d1b7a94f5be3215341425595de0ad9))
(b 204
(k 0x3bce73d4870f3869eaed22a86a5a5c9fe9ba1e21e75305ead926e5c90a5b854b9d2d3d53786b844dd525c9eacf)
(k 0x94b9d6f38cf33d55746c2b6f586cd54f10d7ba12ada9e9894f8dd04abc14a29ea829e6b79724a5414d63777078a637386a426798f8ca3747)))
(b 204
(b 68
(k 0x364ed1de76a1a79cb45bcdc6cc3c3ed6e949da9b94a4a4fb43d014255a67b9c21d826c93647926519a66783ee1ab73b4d9568eaf5)
(k 0x428b416e7730ca512db3ab48a16e7ad9c9a2e825cee4daa46d9064dadc20e5a739ea80a12ad2aa046503c1b))
(b 82
k0
(b 228
(k 0x5b0b46a4283fc5a872a48d2a834fb0fb268e37fa0ab79052144d424ff0b69ba12ad2aa048f1941b)
(k 0x22ab456936419748f21c4384e678a0c6509569c2196419b6d9384a50f390a3270a6ccf23279ab505b2838dffa1988ef3d505384e73cd1e590ad429fe79a828e88a2ea0a2c8c481)))))
(b 131
(b 72
(k 0x464b90a57702ec5a548a4eb3b0ea8690d30d0a7a9c65ca3408ab7234ef32d261695254c2d4dd19414bb38ca93abc43d90e5491a778d938d726f8bb32c8d59d31434ef2a41e3c4e31645aff)
(b 68
(k 0x2e4e3071c4c1b5c85a970654985a3ab3432cea2e95a0758cadcad25d264093125d3726e835cbc41b2ff5c9c661a1e8d)
(b 88
(k 0x5ea3475)
(b 80
(k 0x8cbfc11ab97f9765492ea1846ae4a9336d61b0c4750f15c85a3fc2538c97468bbbc42d3aa86bd0f11aee2869fe148ea7a9523c4a96d87aa352f3b)
(k 0x23b817885a753fc452551301bd6ef15c9c67a994cd)))))
(b 117
(b 82
(b 164
(k 0xc30d21c3ecc29da026d97aed38c7ba0265a4a2ab647da264dd6f54d47604a586a32e1)
(k 0x22a86bdcbb43ccd1c2a3aee6512e328e22a8631302918826c62af344932c8cab58724dc3127c872a4931940927ebb83cb946cc2b3))
(b 208
(k 0x8a268da1c90af11945d2cc3dd5e78d4c55172bd5ac1161a21ab9389ea598ca10a1e3c43c6aeb39670d25cf543cb33b)
(b 68
(b 114
(k 0x15e70aab37083808e67091e7bae4d14c49f)
(k 0xb9a9bb4e321a898ca5cbdc21dda49b346ba327187ab652e6d9e666bfc13737a4c9f8685a40870ca4f7414e33ed0e988709db371959620d4d385570d4bd4ed72f1))
(b 236
(k 0x76a62b33348cbc50513789816973754dde266af47da02172f353481899ea070cdde27a9e6669841c2b9789c48186ced6b0ad789d271ad67a880b8cf5465b2ff)
(k 0x10d2e5b265984712bca906530a1c3288a5c952768ba1eb0d2e4ff3995e174891c5360ff329844d2e46d2bc5d4383cad1fe689969ba1a40871b84ad3d4ff548ba55)))))
(b 187
(b 216
(k 0xa78e4453fc5d234af3ecad1543dd065ed0c811377fade5c85cb23373cccd788ca131568e647abc9ba4cd90d956ae5661a69b469645bcf116b32a38ca8991a75)
(k 0x8dbd89b3654f7f8eabd0f73351da783de6e3aa1298cd4b9535470756c9731d59a0a26d45434d30d7a7a0a18ab475475e20f35699a689645beca8eb65ff810ad7f976188425e9023a9676b))
(b 103
(b 46
(b 208
(k 0x57d4cb3a2a7aa1e21a733d4ad43ce33b)
(k 0x152e13ec7f8eab9aba68a3642b6425c832c90a2e8e280952ad4743866e7d8f18690a7a8a92cd5a7f81bf3739d6683234b210f3b44cf52cc7a9e276cdceb35))
(k 0x4d4f3434152a19da710e41a188c25e9cc9a9da7da1c5e97659952a1826cecbd21413566611cd1a236df35cf55c86126e499725f46cf51ccead9))
(b 201
(b 82
(k 0x13618abc710a914aee2ede259984bd02ed5e46986a62a53b2ed6344cf19b8620b37bc34f143cbb44cbdb78b4234a99d8a959a265ea1e78a8e55)
(k 0x424425c6869de659da3590279cb48a996949b73715438db2569f70f1866d9de5c8bb30dc23fd965b08d73a0a87cc443a1a4da3a42996df))
(k 0x17782e047ba0a78d4d1b43d6b0af739f680a1f3b))))))))⟩⟩,
⟨⟨(b 187
(b 174
(b 118
(k 0x1531e4a1254a7825e12d92dea68912e2b561a99d2bfa56af27e12e7db64cb2de7612aad2eea66aa569d0e96ca7e5b9ae939c723)
(b 214
(k 0x84aaead1956f4fc9b39418abdab56f52e428495e85099569b26f9226593695)
(b 238
(k 0x197214249909584909254fd5be7690a8e959d2af121ab8ad3ecb74349932e7625a65c853917656c24e5a99369d)
(k 0x2a6a5a8e938ad264a32dca5434d52eccb072c8e7e95a8e19b0930c651bccb2eea69dc898a45))))
(b 184
(b 118
(k 0x3947698a6b98e5f9eedf294e34244255a4f936419f652b6427dda153c2adeed62b2c36512519263a9ca6593abb)
(b 82
(k 0x4e97b5313a24976b0a529d849a5cbb314c7a997ab70bf315c66c99663a125da942ecbf3c82df615bd2d7f615092767618549d857a0ed33ac25dadc2f614bd29461c2430d265da76a6a1)
(b 214
(k 0x4ad0c63e4699354cb2ecc52842b6a6b79968928696a7e65a125d9329d109a9a52c1)
(k 0x448895697a5d94a0b74cb34c5a589faa65bb34bd294cb2ed3a45056cfd2a42931424932652960976508c52dc9f264cb0319977d2958a688de4cab4bb0d150860d4d331836f4fc99568b53b7f))))
(k 0x18ebb2121b2f72fcad2de76a1ae5294345ca8618743474bb4d5093aa84569a294a1a6399637d7257a96c5)))
(b 192
(b 124
(b 184
(k 0x1852aa5c24d67c297256b22c6b32a3a9e1fab949ede3e9671f471996619d69689071c05da969fa2b54b84a743f54b56b0a70837d275152d214a4c37682b5b693938b3a4e60ab61285)
(k 0x26d2142490a12ad084d9d966f95e7d49c6cae44955a80a126197e719a20b184ab59685))
(b 174
(b 117
(k 0x2bc9b2442a55a4d91424cf76fa026d849b6c9966986658d5264712c54b2624ca4e689962d4ba1436ce5569964d9aa61a741b64dd852eb9)
(k 0x1ea5d534ad911f429ed75697e5ca14a797e6597a589764c9529138c548c3394db4197665cd4868552026d9be65a549ea625f86fafcb97b99685b3c9c25dbefd))
(b 184
(b 117
(k 0x1212027b8ea94ac2672e496cac669ca6181353285524b936d2e930e3809fa72a52bb)
(b 173
(k 0x37c24dc2809a297394bf1bca9)
(b 194
(k 0x1672640d3530ba544538c0cd33a654a2652665a142fcbb365ee1334370996212a9d34853858d6156f499d44987bc26ce65adeb9)
(k 0x1db3f14a5d952a587bc24e541cd44b9d2728a1bdc97908c94d5852e57f59e129f))))
(k 0xb966480864c24b7a886d9ca6fbdd099ad3cfd14f5253d13d58d9c1c367a99091d52e4896e6490b31818d18682edb2809ca6f9b6b79d454e9286e44b92134f4eca31325ca136750def27))))
(b 177
(b 124
(k 0xd11f6a29298242972ad3842e52e528eadb28c215625297249a9644982172895693a57946df025ea313769b6a4a4215376c4d4a085a9c4e12cb)
(b 184
(k 0xa9a5ab4e12949749cc92fcbd32cc104524ea25ea62809b665adc24db66f9967ba56a1ae417327ca93aa586205ca5d6263d0d6f2a4cb3c8e11cccb3257a17ee125ca94c509404db32ea675)
(k 0x3868b7781942f7424287217ba1a98a0268825d73512a5c265c9d2b236c89272bd7f4c4cb2e53d3f6a62dcaf95a96ff)))
(b 197
(b 169
(k 0x5db049105251e98b957e6d9c3271bec52066b9316f9726399a16147afdca0852e5628327521395c2b7)
(b 184
(k 0xdb8497661aa42fcff72adcd737c265763a94262b842de4e7f8a33fd8acb)
(k 0x5cb957e0fac549d96ff065bec6297edf4adfe183033f4db2a5113964f250835faf65486190b030bf9595a70abc759385193acb3a58b31)))
(b 147
(b 212
(k 0x809aa274972852665856a14bb2853e5fc4c22a9e899fa93bfc5553ea19225bbdc15a939280ed428c513132bc91658a27ba86c5)
(b 217
(b 124
(k 0x12742ab4651b4611d47d2fc84abc292ff489b276841bf4ed4255a9d1dac1)
(b 119
(k 0x4f4cb304af1d5252fc93b84fd081d464a94a6a8a95e93a12931293fe06f7)
(k 0x30c2de024f9614ad5e0935796f037b9465fa0cb912749a123f5274255a424fd5c98e8d84c606b715f272fd093f5fe972265f816ceb1342526709eea1)))
(b 124
(k 0xed28c7b36d010852e55aa1a4caf384c1049bb6263e9225783ec4d3a8db2cf72fc8697e16ea1276268d97275)
(k 0x1feb7659131941655a9d162849d4af4997e974344e8f6579c20c32dcbd3ac4d265fa8426343709969aa4e7da129e9fe5caeca185bca4914d42ed3a48a6a933fe065ca12286899d5312e64ef7))))
(b 212
(b 151
k0
(b 127
(k 0x109042ab4b74ba6a93c4d1d244a8a4e89bfc0eb5389876a0284ab4ff1853a6382b6a624bb4b131cff36d0a57922c5)
(k 0x4242fc937d9094fc4ccd07e9fead4994257842ab53e689ab011276193e8a8284eabf72a12f7)))
(k 0x59d0a9f56c24f71ee4997e50bec19aad498f63a96e6a8a7a14a5304b73dd3e5c9f701226cb))))))),
(b 102
(b 141
(b 188
(k 0xcb3bd414951f434a91def30bb3ac74f516f7eaba7da4a799da41cc45d86568c0d44dccd4d858f84d2a55b9b8a12a48323e7f09)
(b 192
(k 0x43421d3120d5a7195249a1b013bc083989bd5a5dbf4a8a1aa2a327ba2a879daf50a915243a7e3b906e313576598adc3c774fc8f20d5b09)
(b 182
(k 0x47c3d6a22b4bb4a6134b09a869eb43)
(k 0x56c0bb4352d9954c6a2a7019f9060bf4b54ced328a5c14f145492ac6a1bf4fb435192047ed4c9a6153f0770b86a36862248ea2b6a2aeccb4b0bb0eaea20c8f1de8aada3240d4e131f))))
(b 131
(b 109
(k 0x53345313f5012365092686a3aef45486882bae367ca4656926e71428695a5254649996ed0a38d884c7d1b4de0a22c9f445daf5)
(k 0xd11dee322ca128cf51261de9320dce4f90e65a3e80a327a946bb0434dee33d8e3498ba4193e829961bc930ba9b0b5ce06b37bb4e738da2ad))
(b 133
(k 0xe3368ab094b49b3dc425ee799d70d3f4196364d906869268fbec1dd4a06f4494c4d1ac7da6d1f56a2a4993eed)
(b 135
(k 0x4142134956b8cef3f4f73d445d6e4d926849f2262e78d9ea8fbec152f75291e0c9c67ea123f509379261475d1531f43cf946d097a91b3c4eb2a4a545d370d)
(k 0x8fa4a3a90e499ef173bc24dce7995a3f4ed2868fa6224e36fb42d013dc1be368b9268e9070d5bb7c4556e2ed21134ad42477739ea1197ca1a774045f2b483425413cc9f19ca32a4339528aa95dacb)))))
(b 82
(b 109
(b 131
(k 0xe2ed142868a1c3d1182b4c8b1ea4ba022a84f0c4810a6551ce820ce45d14550c612d9)
(k 0x658aebd5291f2879eaef1153d51135916a52462ac25a679c349712e63826a4d110ec9b2dd9643bb4bb2fc7c91e77a3626b1b48d153cc5f4b5ea589da1ea8f2840cb451889a509e6bb2c612d9))
(b 107
(k 0x49b7c8f1a28698e379ea399170938c1c6d3169be2fcd138cde758d33ad3683c5c739da63a1a5f887d0cf149d076fba4b7a0e2bf318dacea19d23dd310d4e98b886b7e4e7c996f3)
(b 113
(b 147
(k 0x2130b49d0f3a51741c3a64e8ba0ea108e9049a83a12931099b91e79a1477a0ec70a2c95317da167ea4e27ae749531849d71b)
(k 0x10179a5d0921c91bace738c7181ddcf093cdb2749ee759de8baec3ee2a79b2c1fc3f346128092e758e68b9d2cf))
(k 0x3b50279b2cd323cbb38ce9076ba4736f92e7991e24cd326c328e67bb65767199e0f347b64f533c46de62b8ca3b9ea18e871dcbb74b7d7ea10d34d9da6f848d2ed91948db7ceb3a58eb3))))
(b 90
(b 111
(b 88
(k 0x1749b23c7787a6b24c1ac1a87a4e9ba12499363524aa98afc1e3697a6e4d)
(k 0x3bd26711dcd1035058da0d6691c45a1e88a98c5c1de6b6c9214351b45d076f9a27d893d3d0726d172b8449bc631349b09a8319c0bb2741db286a2e689ac5af3035b445a4186b4383669e6b3197e8f))
(b 113
(k 0xc6d927d173ec6725c8f1de769f6cb11b7d99684a2e4ba02f30f78b9de92a1226eed42d0141cf33ed0f9892541cf307dbceff3150d3711598a4a9bc5e36df)
(k 0x6b1dcc751b7c8ba7c4d24c7f20c9b25c8f0195be9323d8e4f9a2b332c155a6659f647810732d350b3ed472521a759ee4fa6241943176f83193e2f906df32cc726c7f23de6b7)))
(b 141
(k 0x929749b1cc652c49727c27e3647826c050d236ef56bcc1dcb125d2647821cae8924d5b091a68492e47830a25eaa9)
(b 171
(k 0xe72dd0716ed34bcf30a58da3ed1)
(k 0x31b1ce31d620ead42d194449f3ac8746da27a96e494e93cdbeed1ce848fe889e614b09405a27a9c65b806a87b39de30a4aa90ad4494b09698f311b849e683b1dbf0d))))))⟩,
⟨(b 194
(b 157
(b 151
(k 0x2326f8ee728ec71c244753e4285da6dc6869233cd26830a899cebb59673ae46a38b9434e379a22a52a2468ee4790e0ce3bbacf354892bcd26c7)
(k 0x1c65cd04f335c37de684a7c14af769aa438de663b4420da652a126c98e1365da42f3425be93))
(b 165
(k 0x7b9a21a291589314356f231ee68818572a52dcd170a1272c14505a2809365cb5c2c6528da1a5e5431b32512d674ac9b524294b684c345894a2db8526df)
(b 159
(k 0x13d46431d528490f0530c38e8e829a65885c98ef72ee46b7162df)
(b 164
(k 0x1b29331ce3a0a3c1b723529caa91297ba4adf1be3647ba1ab7344c7474df91a4a94a3271a22e104da4e7e1269152a5a63972688934a553504df5ac506d6afc45c2d7)
(k 0x20a8b464b74d41868d5354b2313edf0b122e0ae336cc7)))))
(b 210
(b 159
(b 133
(k 0x435c28722421e323b89248a74c7043a75c6e7)
(k 0xa90f5549be739bc2dd3a5d962639861949148d532b04da2ac339c9f43a1a3d91a5c9da63c64275c65482765ae31a56e5d962074b11944d295724fd8ee1))
(b 164
(k 0x1231b67aa56a931c3d5b672879b64d338c9d394d7869f6930e586b44df11d37ebe7e94a96a460938e9e67dcfc651356e5588fa1a93514d738deae1)
(b 199
(k 0xe139437e1a5c9a263858adcc770bcd1916e689ae548a52dc97709f663bb4384634156e55a6a8c8916b9766198ef5)
(b 184
(k 0x2dc126c335e32829b65482ddbe491e51970bb412686b7ca9248f2f305dcfe82126fb6b85d9be93444e57995224c4d294ed31dc2e7)
(b 157
(k 0xe568a56f33d4a1b5ca934d1912b9f8ca55883a18eee1)
(k 0xf52a54909f3b5be6d861d446f35cc72a5eb0d3ec21aed6198e4b9a6479767e9b6719cb1908fadc772aca931dda7d847d6e549944d7ab84d1))))))
(b 206
(b 157
(b 242
(k 0x929d0314e9d64785dbad36b94244c5c269aa51d10d589767b9a6849ae9f1093ba3a639d63dd1d424a571b444d5f68c9a61f71937ce57b9c285a463ed0b848e161ce53ecd146e3a93)
(b 192
(k 0x1d6c76450d4954547509)
(k 0x31e5b414951916b96c2c3463617d5cb84e3346ce8c9bf1d1c2092aec92937d9a688895bed1b84869b4424afb41a6a9327cb97b84db44c72e51b7583eece9354ce32a63b5f)))
(b 137
(k 0x80a4ce5444d157d1915f8ea32e125288a268e92e98929475c26f894d853eed2be94a866f93e8c845ac49d5ae16f7126beaceaf86157d134fbcc4254a5c9c24e936294f757ce142d251a71934526fb)
(b 147
(k 0x1ee9b21c2c5e66c9da0ebb3ade1a4da7cc724a47519584fb4a5da809ca187354a4b747430d6e8eb95ee8685dbdce14050d5852b48d1b15fa1c4de693)
(b 187
(k 0x70bc436586ed0c2984f288b8c10eeb91a6a719ca7dadc44db2689ca5c9a6394c33b513364fb719769d)
(b 192
(k 0x799a2f13844addaeb3642e5d63acc3366ce639a29a936f747c0e149bb52934ce53cde2959a2139b3ac272b84d3345eea2886b4cb0a525c98f67275d6b7)
(k 0x21a7ba630b4d4f1475291c2f34944e926929a29a9e6fb))))))
(b 86
(k 0x1c26fddcfb09aa7d0b5adae6d98e918b3a7dbeed11b7d95263b9c6b8db364d338d054d5522135f54d1d4cd454d4e54151b50d26f5)
(k 0x5ae47911093ecf285ad698a4614b5f789312a5ea1da7ad7c506f6b5ab691a670950c122d7386bef149e141231d0c53a3ecf54c50942d6bc2a46c89e265))))),
(b 184
(b 117
(b 196
(k 0x21ae91950b2f4954cd27)
(b 119
(k 0x38532e312d4ca164ea84492f4c7)
(k 0x132f73cd0542ce5173032f523266a1a9652d7a434519d96f3a53fa9a6e9184bb844eb2ca927d011dbb482a061c2c54f4e34047b27ca936dfa6392148cdf3344b5516f92efd2f4e531def41)))
(b 127
(k 0x79c344ac9d5ca1a3e8f26197aed)
(b 109
(k 0x434212cd36e1ac1284b931c9d1425caa65e99263c14e3)
(k 0x5d982cd2e49d38cc710e4f9c24e89f2e45454272a52f73ccc76fac42029b415c658a5a638b9798ed3cd4186895bb4c921cc73540f299315865da6deea5))))
(b 124
(b 182
(b 169
(k 0x9b4dcdb2eca92941beb72c5c26899aa111e4d9866d8b7529630d09b5b95ec7)
(k 0xbcc6c679432531c33d3a579630d1a209d969628aade1a8cbeca511b9299a5296e1631b82a2a28aa55bd1b4fc5899e52d6e1b01))
(b 158
(k 0x48adcaf2942be0a4d922589be529dc690415969b4e952b908cb453a529be0ed14d2d2ab847b23c54e5a76a7e9ba456ea107bb856e4b8869eeb748996c7)
(b 101
(k 0x8db2cc13dd334ad3f0c17ecdca2a669fa431909be16a613b85306865ca5705)
(k 0x11e52942b72c4c12bca91f42c48d8aa4eaddfa9fa428a98ee110a3b90e5c95e12f0530caf32d623e9824149730cc132d5225af7465374ad4aed))))
(b 104
(b 182
(b 169
(k 0x25ab1619c64b9765b9bee1334d1068a75765b98641a6c1555e4d92ec7)
(k 0x10137d84fb27d190b15794a829f6264df2756e63b84162977099e5e97613aaf2c4bd7d84d976488fa67a74cd2f4275c2b78098ed1))
(b 212
k0
(b 177
(k 0x1a34385ac4a556d331534d8d1a190e70b1ea3a4e9bab6af0cd68a669b8f6a3952ad9e670adcbd)
(b 187
(k 0x4dc2cc70fb33616af0d3749dab7)
(k 0x1da7ea7547334bd16e7d83350f0b8694aada629b8bfb0ab7a4f0b56c708aaa999a5eaddee79cb5010e14b9364f99a162fd456020b74e962af21cb930dee7998edf)))))
(b 194
(b 196
(k 0xf78698f0f32d194b5052f4b93cd4b)
(b 169
(b 208
(k 0x42a95330f18e5b9766f90a91254bd246a990e4dabc4b95e4d9beb9)
(k 0x15f45aaa7aa8dac57a1f4b43445541b0a9257a4b53091c0d4a85a5a9da96a99724cd2354cc72e54b5b8429729f6fd9c26d4a578a26a80ba94775da1b5b))
(k 0x2828d96737e1a5dab69ebf5190a52de32b39769ec0c8784354a6f30505b095e38e7a5c8e38c9761c70342d3b0b742a1a71d0d4b46dc2162b72bc9b2ed0946da301)))
(b 204
(b 169
(k 0x232e90855bcdcc137d531459b8e52a4a596a2a8cc3413ae95bae496b1ce305babdc23b8b127cd32a46999aa58697668861a941768b70abcd3334d12a5c627d8f0f)
(b 165
k0
(b 175
(k 0x2dd069d304a521f1b2a4af1fa14acd2a446dc268a56b1879db0d16eb9052a64c12dcd12a61ee3)
(k 0x49416ee1879a70d4f519086ade1ee321a71b440cf42cddc22dd2546da25d9527198e10eaf33cdf1c26f9ca67a2ab731e1afd))))
(b 234
(k 0x54a065bb050b27eb90a5c3dc681ab6a1a6e5cabcbd0275eeb781898d05058d98e16ee19ba969597265)
(k 0x4653f46c38d67709a32342c435629e9528cccc3b4e3434f35293a6898e5e865c34df4a50538cd131d6343)))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x50100100000000000000000000000000000000, 0x40000000000000000000000000004004004c0000000000000000000000000000000000) :=
(b 162
(b 124
(b 96
worker3.2.2.1.2
worker0.1.1.1.1)
(b 164
worker1.1.1.2.1
(b 114
(b 136
worker1.2.2.1.2
worker2.1.1.2.2)
(b 104
worker2.1.1.1.2
(b 129
worker0.1.2.1.1
(b 159
worker2.2.2.1.1
worker3.1.1.1.1))))))
(b 170
(b 96
(b 82
worker2.2.1.2.2
worker1.1.2.2.1)
(b 136
worker0.2.1.2.2
(b 176
worker0.2.2.1.1
(b 186
worker0.2.1.1.2
(b 196
(b 102
worker3.2.1.2.2
worker0.2.1.1.1)
(b 216
(b 76
worker0.2.2.2.2.1
worker1.1.1.1.1)
(b 206
worker1.2.1.2.1
worker1.2.1.1.1)))))))
(b 178
(b 167
worker1.1.1.2.2
(b 161
worker2.1.1.1.1
(b 165
worker2.1.2.2.1
worker2.2.1.2.1)))
(b 186
(b 164
(b 82
worker2.1.2.1.1
(b 118
worker2.2.2.2.1
worker1.1.1.1.2))
(b 159
(b 82
worker3.2.2.2.2
worker3.1.1.2.1)
(b 165
worker3.2.2.1.1
(b 161
worker0.2.1.2.1
worker2.2.1.1.2))))
(b 122
(b 176
worker3.1.1.2.2
(b 164
worker0.1.1.2.2
(b 184
worker3.2.1.1.1
worker2.2.1.1.1)))
(b 114
(b 176
(b 112
worker3.2.1.1.2
(b 82
worker3.2.2.2.1
(b 102
worker0.2.2.1.2
(b 92
worker2.2.2.2.2
worker3.1.1.1.2))))
(b 174
worker1.2.1.1.2
(b 180
worker2.1.1.2.1
(b 184
(b 192
worker0.2.2.2.1
worker1.1.2.1.1)
(b 188
worker0.2.2.2.2.2
(b 164
worker3.1.2.1.1
worker1.2.2.2.2))))))
(b 194
(b 82
(b 164
worker1.2.2.2.1
worker0.1.2.1.2)
(b 90
worker3.1.2.2.1
(b 98
worker2.2.2.1.2
worker3.1.2.1.2)))
(b 202
(b 90
worker0.1.2.2.2
(b 82
worker2.1.2.2.2
worker0.1.1.2.1))
(b 98
(b 174
worker1.2.2.1.1
worker0.1.1.1.2)
(b 90
(b 218
worker0.1.2.2.1
worker1.1.2.2.2)
worker1.1.2.1.2))))))))))

private theorem closed1 : ClosedState 279 (0x2040040110100000000000000000000000000000000, 0x40000000000000000000000000004004104c0000000000000000000000000000000000) :=
(b 180
worker1.2.1.2.2
(b 192
worker3.1.2.2.2
(b 204
worker3.2.1.2.1
worker2.1.2.1.2)))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3.result
