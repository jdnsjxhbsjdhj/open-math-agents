import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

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

private def cellTable : Nat := 0x10a80bfdfcfc7d3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad55aa952a853a994aa451a85409f4f271369a4ca612a934923d1c8d4421d0c8441a09027d3e1ecf4783b9d4e872389c0de6e361acd26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f874381b0c8602c0e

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
private theorem worker0 : ((((ClosedState 279 (0x2040058100000000000000000000000000000000, 0x40000000000000000000000000000008821a08ca082000000000000000000000000000) ∧
ClosedState 279 (0x2040050108000000000000000000000000000000, 0x40000000000000000000000000020000821a02c20a2000000000000000000000000000)) ∧
(ClosedState 279 (0x440040100002000000000000000000000000000, 0x40000000000000000000000000000120825a10c2290000000000000000000000000000) ∧
ClosedState 279 (0x40040100002000000000000000000000000000, 0x40000000000000000000000000000124827b0ed2080000000000000000000000000000))) ∧
((ClosedState 279 (0x80040250100000000000000000000000000000000, 0x40000000000000000000000000020020821a00c2082800000000000000000000000000) ∧
ClosedState 279 (0x2040050108020000000000000000000000000000, 0x40000000000000000000000000000000821a00c2082000000000000000000000000000)) ∧
(ClosedState 279 (0x40050100002000000000000000000000000000, 0x40000000000000000000000802000125825a00c2080000000000000000000000000000) ∧
ClosedState 279 (0x8000080040050100000000000000000000000000000000, 0x40000000000000000000000000020028823a00c2082000000000000000000000000000)))) ∧
(((ClosedState 279 (0x40040110002000000000000000000000000000, 0x40000000000000000000000000804924825b0cc2080000000000000000000000000000) ∧
ClosedState 279 (0x40040500012000000000000000000000000000, 0x40000000000000000000000000000125825b00c2280000000000000000000000000000)) ∧
(ClosedState 279 (0x80840050100000000000000000000000000000000, 0x40000000000000000000000000020020823a00c2082000000000000000000000000000) ∧
ClosedState 279 (0x10040048100002000000000000000000000000000, 0x4000000000000000000000000000002082fa00c2080000000000000000000000000000))) ∧
((ClosedState 279 (0x80000040050100000080000000000000000000000000, 0x40000000000000000000000000020820821a00c2082000002002000000000000000000) ∧
ClosedState 279 (0x2040050120000000000000000000000000000000, 0x40000000000000000000000000000000821a8aca082000000000000000000000000000)) ∧
(ClosedState 279 (0x4000080040040110002000000000000000000000000000, 0x40000000000000000000000000004124825b0cc2080000000000000000000000000000) ∧
ClosedState 279 (0x2002040050108000000000000000000000000000000, 0x40000000000000000000000000000000821a00c20a2000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 169
(b 111
(b 149
(b 147
(k 0x2b5671908f2063280a5f0342498a8a1275594c5c06fb9a064e568959bd3a47c3c3a93b13)
(b 171
(k 0x87a2d13048c4e5e91b9d17)
(k 0x15c8aa0ae744c82a4a8aa268724c44e2a8ca4a82860ca50e4588ac0d094149d25e4ec4cee59d342cc8e478ee379064e9053d894b852656824cd28f1f2e72753122d0f2d)))
(b 167
(k 0x11d1168ec14574b55921c479ea7298295b8473867a698a94a3b13)
(b 173
(k 0x5c47274c116a4190e4acb4ad12535a26aa95a5cd1328cad479831d0bf1be8a4586322c7b5846f2f88eafc954786293b0f44d2345d614a48f55506d9)
(k 0x96a0ca13646b25a6ca2692861cbcad8ea3c1a51e5193a5090e328de618ff44c8f4650614d478f71321ca33e582e7))))
(b 117
(b 167
(k 0x7697c67385130a3a3d5a89c750528e8cace70a2692889b9d2b49e0a770ed87a0289a0a87)
(b 161
(k 0x4a6aa818a189a4622e3280b64a7bfd2508324d4f87a32828a124a8ca9e4ea1e83093c6652930694c88e2f8fa48d424ea2caf2d226a7a0a73a1c13b2d4161e73a4a26ac589814265a2a04e74ce3277)
(b 173
(k 0x1053e5250838295b2d4e42168a3131d514be82847a8672d930411f5581a8a75a0a7398287)
(k 0x39e0a478ef2544ca69ce41a5a60c64871178288ec0cff6247f90f0595824eea3b9cc51e0693d355d416324b47728c870a173c164a14e94c0ca130626db))))
(b 105
(b 147
(k 0x11e58a84a92fcb3143598be899fa2ab1d4c48ca5295a6345506023bc0ceb)
(k 0x98c0cc1574fd2cc315268a8ae409660f6ad204b3a6bb4e7080ab51e4e9822068959a1c40e622ccdf28440d5a5f3ae0210159ab4a16d9ce0aee723d0121d831d))
(k 0x2271d7b9528090e8f043c3d2f23483385132cd524797e3c91347495194e1089978ff89a3d4ec122cad))))
(b 92
(b 116
(b 124
(b 204
(k 0x779ef1313b2289a1e8fa329050751156d132ebe44ec6a23ae74acba898fb03)
(k 0x4c5133f4176067ecbd4f14a819eaabc7c14a4d976063d8ae7b89b294a3081a8cba55bf4dba693a8ac9c07f31534775191e3d98231a427b8f7528de14b4d4dbe49f))
(b 129
(k 0x568f67bc4c6f037aac774c94af954c810ae558ab23c774c8de56831902a9a5e5d52c0cfd0f9359fa2e90228ca5818f287)
(b 149
(b 174
(k 0x29b2710f3b4dcf547d2305d519362a8ca4fd4c49e9aa99ba95a46136d921ca30967e81252b99ce8aa3e95cbc2649b379824f9471d)
(k 0xab3dd374acff4bd1f2a6259063c89b28c7b21cba26cab3fc8727cdef9))
(k 0x144550e4811b49093691aa68f89ea6ca5465539f9742035381936609ee379eae9))))
(b 111
(b 149
(k 0x3e5454651142501365051ea9d44cff206c4a027aaba91849bfcd93de6337113a6a2a80a062395a0caf940432c0d0e2a6654049fa6303425b3291137f8652fc837c94617ef94be0ae7)
(b 129
(k 0x1271d39d1540cdd424ef06b4c8963789d39c8f54d0e569030153473873afe264a9154a5c24086b82856cdc934a63af7)
(k 0x56a14811951f20c94a4e9b9f2a4913364f915c7b1bc819f289cfe023e5ee03a9b45d9fc4ceb4bcfd09398a7e379ee4dbe5cebf02d8de8e9ce6e47a52e1)))
(b 117
(b 204
(b 174
(k 0x39d2918a47837c05b2529ce82d244f473465da23dee52b848f870c7d3d6da267b982a194a1334d50dcf1d076a84991286a2e841bb4db2947a4d9ee0d4da81)
(k 0x3b5cf133851d2b4870e147a268ea22f91136290236ca520c8773c140de991a5b6469d64094a50837c74d92957f01))
(b 190
(k 0x899f28095ac33fc4bd028fc0d0515a8e840ccf3d36487474e53e71225f0344eba206c539e0adb11172a06979f282a3ee1)
(b 149
(k 0x47d133fc87474f50813b8ce43a3f0912f4ca128e8d2234c521e3f030438df1f629cf05)
(k 0x464ed3051f1dc34a3c1be3e909ca759ce89a56a11ea8f84c9bc81285da47b8426cc63991e4994660840c3d93a04651cc9d76afc3dd1e529cec3))))
(b 112
(k 0x46a8cc34a49b06d81a52931bc374fd818ba7a9c23a90a8f03cbdd014d9d250876cbd274c4932954309a7692652cfe06c5)
(k 0x262e14be068a9fe80a3ced44c9d089a75ee399021db0344c9d3d4899fa819e4e19b88aa06eb3f51308ecc6072f27a7ba0a76a433f1032c9367ba3a1277590be5cebf)))))
(b 85
(b 197
(b 107
(k 0x13d5897e40a6e56943031212fd6650bf4e90a14e8765985faa6b381850cd45b524e962c042c58a4ea425991174bdc45503484fd3dd055f966e7)
(b 111
(k 0x6b45c978ae438ee6ca6ab12fc7bb0c4bd0e7ba9a829b2db)
(k 0x38526ef3b4d921ca309d3b90e4991e7b88747c7720d36b109d3b8d61eee1284e94d986ad077a0d36749ee479823b57e9a8ae20677619b6b3)))
(b 183
(b 149
(k 0x3b48f9464793e2b9f2b10774d8e64f91e4993aad3042a66b43acc23e774269a7c90e0eee782a02ab)
(k 0x26cb32066ea5689b04ad2c48f47c569626095626f034d54b01059bbd854daba0c549d7539528384e2ab284b3254ad61982f706b599c25294e6084da9cb32757e10e3ba8c47e429b161aea9562ed))
(b 190
(b 167
(k 0x1e4b138503284a72cc24db670aac3b9c247ad4c1076ad4ee5995a90a529e8ce82b0c52562445c28293d37e42a5)
(k 0x55c16569ea229b9827ab6ca544c166db2865a9e9c2166cdab73d47e062cce782bb4206ba2065d969d6379b22046f3b4df3ac83304b39ea0b01))
(b 173
(k 0xd9284a72cce9057589669a9d26da8cbf304a9a06409035090e7584e97d3d23d7eb507328d426d8d93bd05419beab2829a9428ba0a408ad748f74f5054d57ea5)
(b 167
(k 0x88acd374a52b04d3763f0339c15b40bb5593bcdf2b65a888ef296430f2c29b9ce0a596b9cb35f9c313)
(k 0x1cf050ad6c9d27ca1e1ce59a8e0adb304ef1135995a0ef2d285298794a1672704d62a272d39d1f02fa7a4d5a94e4d8a156ca60611f5aa75272941be7a8994ab32b60aed))))))
(b 183
(b 71
(b 129
(k 0x43accad049c4cad254817ba02ab1ce12f48902e7404791cc8f5f90e206875995aa5)
(k 0x4044792655c0c26cde76b85212cc204c15294e29d263b8de55a524784ed1a4eb9c8f518e6bf0ad81926609da11f03081a65b2b31dce727487305460f91f9c2408d69328d56db))
(b 107
k0
(b 78
(b 111
(k 0x1acbf304a145d011138091e7ca4a24c75204ad255eec30953993635aba969027f9460d6873e4e72041ae6eff49a0adb)
(k 0x87986a92b503384a1070ab4f254a6cbf015e22db5993a1b67726cdd44d194046b56942a3))
(b 105
(k 0xed21c4f1dcc123c569bb1739c274577691e899cec35643790247a7a36d3d2cca13050f01)
(k 0x2b6069f23c438ee35952599032ccf53dcbf47b0c54cdb5994e3797e1096d9866b1d556c11133b49f5395a39896bb443eb689a3ec3588c323c23d0e7c9fedb495193755693)))))
(b 190
(b 114
k0
(b 71
(b 149
(b 112
(k 0x26c872aca323c82a072f3fc949ee3b9fe93080c0d46a4a871d)
(k 0x811028e9429d1646928c850ae438de82a5e8e93a990953650540884b652d22d2680aac8e84756a6f4c95620281a6d0519495409fe4eacc8d))
(k 0xf7099a495a8e9030304cb14815a94a126b52951d30529485eee145ce72cc4a96a508d23790e4046f3dd66275015691ac3))
(b 112
(k 0x49936f72851740c4e8d60dec5475363152a23a81a6cab59942db)
(k 0x4791adb1950320ce1113479ce4093aa112a4e9ce408de8b9065089d38499524415ca87a05b681aac21c8191655a054f206992549d6d835a3a873dc8140d86b3))))
(b 111
(k 0x2841b283808ae3b91e499eebf2b4870a9c04d696835c0505438eec302ba64931d4772b5f2232d921c93818f940d1339dfedb)
(k 0x1033b9c29321c4c8bf36c5f23c7721d464a9064e936b31ee126772cc4b21d4624d36ad))))))),
(b 114
(b 141
(b 161
(k 0x9f4fd1f455050937ba0a4f891bdd055a86b414475246f87c0c0a69321c9b8a8b9bd5031a53ea293f26c8743d1f27c49a1e8f93ea57bc8427e87a3e870fdee3794b0d)
(b 167
(b 97
(k 0x72acf2b14195a3aaea3e5848f14e6a79c4c54d3587966819fa7aa3f21)
(k 0x21f0311f21474434d4b5524206429a88127ceba4a1a8e9cc21e5d56a964f887afd1d8988fcfd035160a29447eca82a6a7b27e4319))
(k 0x243033cc478ff4753114c772ac9ba4a529ebf505037a3dfa4593652c64399160dea14851e142734f9563fc175fa7fc84d9444f349a0ae30a526e329490e0a703284bf205052551f0d)))
(b 85
(b 97
(b 167
(k 0x44c359fa7092b5d4a531052c4456879c68c9fa81d251f1317cb16899022231f44dc279cd4479368f84fb8c4f3d470c7e7223ee34fe2321)
(k 0x11377a724d94a6b8ef311e67a9f2819fb1926a7c9de89a926cc040fb1f445c2a49de7991f7e895879174e50f4646b4ac1ce8a26a394b61e5599b497c88ca3ef526a8a91e66be4a9a2efd44642e3))
(b 185
(k 0x102771bd6a9d38c71a7cab0737b9567496a379023ca94638de56a628292a3097e40a3c6b1b24a8f513ce915c19aacba3c9213a4331e57e9b)
(k 0x4163ea526c1ef5d4da921d29ac04f33f4e34144d8b6a49d29a902f729ce50d04f94d6a4a8d60e31f1d46905d989844d15d36559c7291ee8098e7496a1aead2ad1e8a81fc232eb5c691d4ab1353673)))
(b 101
k0
(b 117
k0
(b 73
k0
(b 97
(b 155
(b 180
(k 0x26a791ac2332d1fa5645d3514c6b4c52948d3b23e92f9292ed0533e91e0e65d1bc6713c53c49ee1d479204533b429a8e4a9ee6b286a721)
(k 0x4842873b4ae2a4ae3276be4ff375113f40e4bf5252b7c85d3e4ed4651190888bdced3ccf912a3e91e50a670170c7c0fa693cc8f3fca18f97e6e94a7e92a2c839be425bf4f33fcdd254f317))
(k 0x8cb7447dc27ca7e87c049fa1e908e14863ef711f81a4233a32ed))
(k 0x7317443464ed0a2219bc810f73e6a6379db0f)))))))
(b 104
(b 141
(b 161
(k 0x23eff44d3f414466ae568931bd151ae1e829fe14996a32f71bd055ac0c13d852b5ee16a994fa2a099398d64b454719bc5f099399269f52c841bd321fc852656a1f8c6439370d)
(b 179
(k 0xde5595a1f94b190de12a40d254a1fa527321c9b)
(k 0x11f90d24e689a9437a3a829cf191fe0a49bc4b39a943795a93909e655a0a5fb8c9b03924d5a5a97e8f92a1cc9304fd24e629a72a52d49b46642f7)))
(b 155
(b 97
(k 0x1b55a4ac5cbf4fd1f364a322e1322c8f22489a73444ff2254a669db21)
(k 0x3b61e55c348fa1e8c83fe827eab62e8b2fc0672ad030f4fd1f1a499258829ac771cc892ac855f88fa94e12b53f1fa4e8da3e92b170254693a56c3cdea3))
(b 92
(b 204
(k 0x434e514376a56558d66ca669190e3cbac1026d1556a027afc7ab53aa4662c4cad0a35697e379024d9827692646886b641b47ea31bc46ab44157e4993e37a468fbb56b03)
(b 188
(k 0x49b6505082a65235a926ed2ac1a48d5f926a31ac87)
(k 0x5fd5d133f56f455232764ae465f9eaa9aff0315f24bac4354656a2676926e515a90a1a28cb55fcf53f4e544d0209986a467aad501454de3d5031b535498b53650544d7f27)))
(b 78
(k 0x11d808de8cab51523c1a499989014c4774646b56a8cc106f1a55a2265f1d68ebb48f2b532b50ee5a8e547d03455c21daf72b6425fa2e93)
(k 0x6f18d0d44cad08155ca42056a7fa3a40e4286bb409b03234f3869da7599aa321e55a1a8b9828f86f26c3c9321c97e2b88d254851e4de3e8d243a8cbf15)))))
(b 124
(b 107
(b 92
(b 105
(k 0x9aeb16c3d8ce3187b0fcbe8d2ac8f9f290957819ae7582d8664e3c889c450347cab9f9742d4ce2c303444f6558ee3195473)
(k 0x2da6ca65d3644f1e43e5ee989c6869fe279b23c98c0b73114d3633a2a82866154f7458deed2ac558ca7307a3381ce2a3d26cab3a8f92cced2acca93))
(b 155
(k 0x55a04790b6359ae4799a8d0e11ec3d4c876d1c4b28c6b4686a93)
(k 0x7956d2b35d4633a34771fc752748f204730aa3c80e8828a9d53128c554c849a2a81a7a9abdcfd4050d36505020cfc5f334e926a8d1a0ba35a623ca0af728d014553a7b)))
(b 111
(b 105
(k 0xfd3dc646d274103153592613c851cc2f9ec93448df010f60fc5f49c334cc9f44c3443c814e912869fa1f35d3bcfd4350ae3)
(k 0x3ddf24fb44224d11ae328f4050d274344891d6264e90a0e689525f270a6c465f28789e3853689870a1471274651d5313f51e07a36a24e3262719c27ba14d693))
(b 105
(b 155
(k 0x40c3cf93850d39cfd)
(k 0x4146b0ee86cc4ed23c10a6b1ec9380936869db1510398a2a214732d47496a9b8c89f8b703485da2065b4c4e9066c54b674a6a49cfe0207f2709f9747e5ac0d1f3d4eb27e1a89))
(b 117
(b 141
(k 0x3da7231bdc86a6cd924c9f06714e5a2f93e2393a398de3ba3286a0aed)
(k 0x116263aa3c3e5ee82a748d24c9f1c419aed23d324ea0a4989cbdd19434d91ee9f24c0bb1f7ba7a86a6c3687b8fc93415328fbb67e89))
(b 101
(k 0x3c8c281031c7c5730a2412131bdcf69d24c991122e8d68a8f63dcd11ec99455f23c9c285)
(k 0xda45b447b2140f731a247b45a746b07698c8f688a639a7c2327971847dc2e33b4793e889428d63dc2324987a2a8fa4e889eee31ace744d3a93))))))
(b 154
(b 155
(k 0x11f2941cd5652837c5cf74455a8b0f7399da2c9fe3792708e388b65291e9914449204855591a4f8389f2852548d568f914537a2a888c31f4bcff59a4c55a1a8a96645e22828a7ace3ea3)
(b 85
(b 167
(k 0x39a9444d325995a4451369cfc4294a4a95a46c8d1513588859c4d21234ad40e7e40d1f2b495079b0c4c8d484396b69ba3f119187ac84e547e2a93)
(k 0x4143a54a4d95614b1514ae9414ab518ab4fc8f36569515310de9ac55270104c91eb591840e62a5519570d))
(k 0x7ba4c14a654c9364a95a46822d1a4ca946f7698247d0344ced5188fa1a4da6449a2686aaced1ca89a025a94686ab4db2305b1cd4a13f7bab4b327c9926ca549837a945692a46c047d1b54715)))
(b 159
(b 105
(k 0x4154b0d13917c8e3e93647c7935c041ae819ecf272a3f310909be1a8ca666e917234851e60281c546ba067a9d62026ba946b3051a89)
(k 0x264ca609b49b0ab22d2a4793a4690e5693e31936890da378ca4692a4e93e0794a9cc63484fd414909faada06998de46a2b195288ca948f5355a7b))
(b 179
(k 0x3dc0de7b18e322f82f8cef7464c118dda71a944307310d32569da1051554a4d98c7321c4c93eed4489b2948f68ad4818e24790a0cf05454444de7b23c40e2a9a8858e9d65f5296a34982a3)
(b 112
(k 0x1ef3f164ed0a5ada561b5fb0f1ce2f9fa9924e49a5e6b9fa768b53b4931b67e89)
(k 0x4cbdd36d10ed3793e0da3349cfd4d93d3b546891593c93231a920cd9f9e4485eed349cf610f3c9349934da216a1987a6713c9f9e47f0333b56a5517c3d8be19a7b3b45f2a84a3ca8d12a5))))))))⟩,
⟨(b 107
(b 187
(b 153
(b 125
(k 0x7699b070839edd278a2e4697e9b21c3c4fe7497eff)
(k 0xdabf224f109b588e64399ecd2e4ef434ff087444ed5c9123da0a818892e47383a360f64d922bf7a8f14047b05744c1d0302ea1e0ef541566d5))
(b 125
(k 0x3bc334f9839ea7992ee33fc0e6f58c9c62334f47c26d2e3999a90986894fe0ee90e64b883ba49f3c97207f7a9ccc34497eed)
(b 129
(k 0x893c4ef2fcf33a4cd06d5fa0e175124c9e703107749de4b9e6276732cdc6771073be0266839bd48f12c19acdc6639e693)
(k 0x40cef0795e942498e645bb4e30459b526508fe38cff24ce69082b285212f49310e499fe3b9428b083ba47b889425c97a7f9267376b5509088ac5c6cd))))
(b 177
(b 135
(k 0x46d11044d360e5fbd4cf4341acaf3059e50848a9b074bde281b8c10e4dd060ee90b2abd4d3048771bfd05)
(k 0x2245f841e9a8947cf12ea0a91284535e23a87ac1d1282942b925e2fa825b85090e7f719e61cdde889ea4d839c1d111e51747c9f3bdd2c139420a89769967495e8a840e8aed4848f71a0ec3))
(b 182
(b 153
(k 0x2cdaa8bbfccd1fe8bbbc7b01e60e44932b9041ebe5d2bacdaa6695f1133c889da6796705)
(b 161
(k 0xaf13e8a90747e0a60b0d0d3fcb728235ae65ca0a4452f8c85cc45052cc7b83b54a102d3153ce5f032869a85a824989692ed527cf305b3dba6221bcb1264a1204e542c93142498b630af60ac7)
(k 0x1118ca02c3082b0dca0933be0278b0cff88a423ba06d52bcc133482861c1cc12fccd12244a3e729425f9664cabe22e91d211157a44444de111579365e79082d063e419ca891b499216a12058ef3)))
(b 161
(b 175
(k 0xb6b4a5aa2926c72fc44a3e57932c305d5b98657932df)
(k 0x1be96ba4d5484bd42c5e85fc65071ed314b5aa63850ade1a1be8cbd4c78a9834d145509aa969866fa3260bbc2bcbd74a2a3a4af2f58e779be20e58a24f12644c91250afdab11))
(k 0x7ad0505909aa63b0ce93bc29a67a0e82b8ce53bc9b31d8719434232bf6a839bd5c68695b057b051240a5f07354e3264bf74c444160e13686c44b7789de112bf41cf13bd05304b92bc997a99edf)))))
(b 97
(b 182
(b 143
(b 171
(b 176
(k 0x8a34d7d1d465590a780a323cc5cfb048d5cab4bdf680a32c50b12ceaf05)
(b 169
(k 0x2de999f53102edbf1e5e936a0cac8f18588a82b7834dbcbd116768c845922571d4a70913ea3235aac790fa9962cbd4f)
(k 0x25f11265154142467691abe88a0a8b9b43e9625998254a5c446ee1b741444cd23d1937cc11be15b149997a0a89)))
(b 169
(b 176
(k 0x1beaf95687315050cd2acc52b8da82c7497)
(k 0x16643ce4ef2f4184912b8da55865c74bd57cef34c6d0515746e8aafa2262a0b271117784cc756d335394555d25cbd9d85ebb415dde8e8eaab25e521be55c74cd2f58b2f))
(b 163
(k 0x12d2accb119619da974c4cd123a28fe398c32652e1f59b11)
(b 161
(k 0x1074e4139be5e94607d938ad2e2fd14c51471505b88a0e91ab28e98a12ecb48cdf456532d22a6f8da5e84caccbd4b99705)
(k 0x2531d4b5bf07083b6c9796a3b112f4c70892492e4584e4af2d2f62220eab4543315e3a039aae8b074c6524b4bd4cc88a5cc782c0503)))))
(b 135
(b 163
(k 0x65c5e328daac4c5f6ff18311262e5112c7)
(k 0x2ae0a4b98e3962a57a36db4248eaa244a82989058a8572451157bfd2915643816f6194c1d3f3c4918ea225e9434c4832bcbd23d5516e98c1cc133c315b69dcbdfefb))
(b 131
(k 0x778917f8c2db2cc972bc0a344c74ef5b92e0d31d3bc97558369cc5f3fc978a95e166ff2ac7faf4a305b264fa3aa5e0aed)
(k 0x17d05304439e6146ed3ec892e5073948b8ea12558ab77836a843960a8b98a91304957f8449e7053c4b33ec0d2912ce5eef1058391e62a2e5ca6eff6fadcbd))))
(b 135
(b 155
(k 0xfb282b2a524ed1977cbc0d6f15595e98a3f11034c54874a47321834bec732c4c1b1a430723ab2853db77994a422cb074bd1b7d95e88a16cf1115788690a162870759d2f3050b4c652ff)
(k 0x11b077a371965a227a9fe245f6f12243063a969be8cc1caf47c444f5155889ea97a1e5a16383bd51133c9b8e82c6f195bed2f2bd317f996db))
(b 155
(k 0x2fa3ccf41c2cd1d3b4875643fe1729444fec1414ab0be202cf46d07244ed3990e5588b7f996b7)
(k 0x122ed0f46126caaa320723485ce5519827322c878e896bec731b47f41caf224c12adfe1618cbbd2745cdb4ad014151f46d0712d555e244a5297a3282bfdbeb7))))
(b 135
(b 176
(b 169
(k 0x73a093ee32530d4753110e5b85bca49f5590c43c842be958da6289ab68686b03b949beb72bd0d19e2f90ec1a186da5531434df2be5f4d)
(k 0x282ab5e44bd56349b74d4849b1744bd1d6fbd48114394855d04812844b1769a909368ebfd1108fc35315cce34465e3fc5721e8227ac1434b758d2126e3ae9))
(b 188
(k 0x38d3d03595e5b36d0da6b3d213a53926d114151b)
(b 196
(k 0x4fc65deab0ab445fe8ea5adb3a439a366781cdfe4dd34ef60922969be2524fbecdf04f479222f8ae1c8f6ef3fd570d08d3fdf2889674650d0f93e8eab1d0d2b08f3493e3d8d62eb2d56e3)
(k 0x33c38d96869d22ace377abf1b3d486850d57274ad3b71a063bdea6585be532b36c94c35197fa22f9))))
(b 119
(b 153
(k 0x7dc34a6a82ed1224da371f3fc21c48f1eff3b68203f94bfd4d49d2d7d9eb0703069b0774a5a534db3b5fe949960ed51d340fb4db4b052b2bc8fc648f4b61a4650d46ddf2f)
(b 149
(k 0x1dc874a43f957050739799e55a169994e8da4ee320e8f90b769ca41d1f394e31dcc13990f1d0a6aae5e72a4641e3a85a0aff)
(b 155
(k 0xcf053bb69b1f46d270539ad565c856369463f8352fc7b398c32f0731c9f60f6ab28c731fe9b07)
(k 0x14e7da6936399db2f11d3ea631f42cfb4049e9fe7d850e1a7fcbc7346cfba68538e49b1ce3a80c1d27))))
(b 125
(b 159
(b 176
(k 0xfe4fa5e718ef5f5657d3d50d00baa78fa4eaba0a629092738c9f13c8f3fc50ecb0d97d351107ab7d561fcee7faca4f9871d)
(k 0x4fc34e30774f69a2867d44d2b56d652bc1ec8f2be9a9f86855a174f50d2b2bdc72f4042ae820731cb8c6b284af23c37d0186aae9b1f))
(b 155
(k 0x242873fc730f997a0e14e85c7d2776a368884a5f2a6d15fe7f216a2a6653853cf52b216a693eff50e5e1e897bfc4a5234bdff4d4749f83a3eab)
(k 0xfb729be939f20b7cbd5f0b93707097c1d2da69ea4f8ca85a22db7fa3e61a028e9daab22647a4e6193eef)))
(k 0x8f9564fa0aed4048f4843488f9850e67874d14cf41cee5353349d56e3)))))),
(b 135
(b 173
(b 146
(b 184
(k 0x13f7da5484a62508469ac9726e9e2c26b26e7e7909fc745f3a93a2a8cb2e92a0f223284ab1cc9523df699)
(k 0x11d1750b234811e47da5612bafcc4434ea2ecfe16e53f5033d438d3b72a460ea34c2e7e14f81c8d7757d3f4ed1327))
(b 111
(k 0x449b4952048f08993a56509ca250fb4ee362e9fe859ca7ad9c1f66b5aada859ba27ee58ea13190898792a08a2e7284cc5d0b204e55087da250b02fa549281174d673)
(k 0x2ce4e8791e7fc0c45dba93a62959ca8e9f71108993a1e7f84c5f686c2d0f44dcaa1)))
(b 185
(b 101
(k 0x32e268ea1b2f45d1148c933d45251797a46a09027aa3a49c250b)
(b 111
(k 0x38cba3a8a61d5aa9512e498de0238e9bc735b9ea892125ba564092f44d1d4ed0f4fd2d49df643c992553729e2e6b02e98d02228a22a8d2435170524496b2f42c15c565abecea8f)
(b 116
(k 0xf2691cc6b23c7f044ad4bad713f3f92e8e8d6df)
(k 0x4442856aa1a5ae53fc3c9f6379ca4b8ea5092a4099602347cbd120977d9d481081849f62892e8f1f2b7a4e58a24d2097a2453752051d25eb7085b2d31475c66b25ce6d7))))
(b 169
(b 155
(b 146
(k 0x2771b4341aca142e12f940cfd07b8eac2a7a622df31474fd4b4d72f1438e83cc26560f343a78994ad2f1d66317)
(k 0x22f4353d2b4c5110673aa562f845ec343206b7a368bcc5114b4d72f0fd34a36a7acc4c6368e8d286a222173143542e5))
(b 179
(k 0x14209893e5e7545d3b1ed1eab1cc5083cce4232acfd48d0b3951e98b5d11)
(k 0x2051b2cccb01d65e6b55855acdfa509ca234538f24ec4c469424acc4fd6badc598448eb130da40cad5650848e2e859433146c1e62e3a91245d3135c4daed5)))
(b 177
(b 155
(b 146
(k 0x16f42cdd57c5267a1567b17d1e9886a14f2b524794b54335cbc1fc8f17ca1255324085097c584e6989acf317)
(k 0x85c5e366b2dc3b14ca72248f0551d51e286734b5671ec2567a95a871735cbc4b4474f65eb3))
(k 0x4bcdd035e2e7ca1e5d474816591145ccb0f65b45f224d6d723e629b0ab978224d6ab6e9ea0f2469ec69274956b942b721e8b9ea0be9eb5cb7017e3acb6b95640a3e5f0d))
(k 0x13d3552b4353132c9322e25f114a6269da3a918599568acbcd75b8a4a3a8b8de40a468f03da7a4bcbe2629f2f52d178e90250a6e1a7a888c74b753c4761e6ba0686a3ca123a6b917889adc6df)))))
(b 143
(b 111
(b 169
(b 207
(b 184
(k 0x5f38c5327297a3c20e5ea3)
(k 0x42c8f4054328c7b46cfd11b6053f50cb1068a1a6a56b3c3c09f850b9c6a1886b6d3d50d4f2ed2b2981aece891dc835181ea0413d127520c694781b42a2acfc27b2c433032b21e918f4f72f))
(b 171
(k 0x11908ca657d97c4d4f51d1b12fb7a5694a3691c3d0b11d44d3d478a717)
(k 0x8fb0cbc8cb0274a2e15193cbe6249a5c13f89cbe369c9baa70a6cee5e8893b07b89a332fc08586869e9fb2f8e859e4e9311e498d7810ed06c76730f)))
(b 161
(k 0x10f7fd9d3514587cfd1d2850b2c41696dbfe5e7ca7e9ca36858b3cbd3b474448ea3dc661ecb)
(b 149
(k 0x838ba1e5d2047b4a445dfe87a4ca308bc9d2687bd49b9670b11e949063da1aa4a7232c934c54919698ce4a628b3151847a24369123a94c86a6e5d28cb49ee332f)
(b 173
(k 0x7b23c532468ba1e418a72925a47ce449cba478f64fe3a4bc641e8d698a2e8ea8c95a2e2f91e5892e4499693)
(k 0xd74d13928a6a3d84bcbb0d42c7b9f9260ba96b8c811ee560899dc3c449063d91e7ecbd960ea5324c4a90647974811ee2f19)))))
(b 146
(b 117
(k 0x9911e3f92e4c81bc64ed3d8889db2f448de5524c2e9123f9424c91e419463792e4996269)
(b 99
(k 0x14686bcce94b4375852121c9b3fd11089a6a031903dc2c9990bb49fa427ea56919315144f53126e268ca16f34865e4353b42df21334546cff3262efb)
(b 105
(k 0x2630d9797d3946d0b05f27c051721d193b4225e671a632101e9ad319094e1dc870ee3c9063597d013b68afb)
(k 0x1170f622e7929c7b46d0b7dba42632f909627f827c8c13e5e1f627cbcbf133d54ef33b42474532ca73fde63d9da7f))))
(b 116
(k 0x464a67da7685a5c7f814d123dcfc8f5a9f6748f2232f908ccbe2698a7693c452e6928c8c8fe223194e56a7d8f2479d23ed467705d3f8c23c92e931132552e3f8ba5188f3c82273f97a4697369eac9)
(b 101
(k 0xac5323c7b4b47da5a29cfb4452650bcc32dda32de688912478f67f111948ee0d27b7d91e97)
(b 91
(k 0x4bbeca63f91eff3a47b20221ea11fdda3c8daa3)
(b 76
(k 0x202e94447192e80cacb128ca1098d35e612f114ecb12856a969fe74c643d8fe969ca7c962284cb1197c9fb3f42d6a0cb89cbd2712d97a7685cfcb14bbb517)
(k 0x90a8c97444e90a49fd262da025099286946f3)))))))
(b 123
(b 149
(b 146
(k 0x469c65f25451a5c4912e399ec17662a28a28e72342cb525e4e3e5133cd1d4450b0bab525e5e89)
(b 111
(k 0x4e64e35a24769ea20629a2464a0c6b97d1464a5e44932ff09529a5e408d6518f60eb2f3d48142cdd449cc4aada408fe3d91212f8a8e4d70f)
(k 0x98a84831cca921a98a2223b4f21d4296bd42f86d21c5f5092e9688797cb71fd0b6491207388c9cc94ec50e5e91c0cf51f281a265ba2b2d42cd2ed)))
(b 111
(k 0x202e545c24e02408d70f23228a98c054273849c04d673)
(k 0x2840e701509265a90d889e6e540c1ac4850d93a6291a84e640cf92850b0735096327374d2ed24e8886f375051fce580893a1b452dd2d25c44a161e56f21769e6d7)))
(b 156
k0
(b 149
(b 117
(b 111
(k 0x757d9ac155f64090644a1649a3c6f015616893a8da4b93a4a9265321e27253464fb23cf5279c63d53743e023ed0b44c898eb2f0894bece8ca5671c9e5a12a98cbcc912a47b2e2e5d)
(k 0x1c64392696bd4df32497037aa45327d2e5b8e6ed13b9fa4e919f24b616959ea0fe6d2dc9521ca923c4b9121da9736c9e06b30e64b8771fc2aa253e4396e075979543ecaa2e9a51ed7))
(k 0x1f6a73a4df2168996674a2a12b1d1b531175fe7a9be731ae768e647859a6cf535ce3224ba7f043d0e533a8e63f8da4487d8eb0f4c4733d926112ed2cc9545c1b489b392b271173994e44cc4baab))
(k 0x1d556891e4933d4d712f225495594e308f2fb2cc6f059bb61e93a4634a2e22ecb6b82adc7277a845d5639b8c93bb4c916681a2f0d3ccdd3f4465da7f94e4e8e6225566bc4e5e5d))))))⟩⟩,
⟨⟨(b 111
(b 149
(b 97
(b 182
(k 0x10f54a045d2547512a9d13a5392a5897e8f)
(k 0x2b45689bc052b495b251a5e10aad59c2ce70975993f2cdb250cb34c65e51c0c2d51e4ea2228285c951544566f92543651e4a95a7ba52065a7b64f910aad1c5670f))
(b 142
(b 180
(k 0x4350b4315392a5513113408ca4783db7e1b8120d2907b20566619418691e0cab3948fc81a5659)
(k 0x20e726195a969470b414df4a51511b5fa5e9ba521073f49d2f86c4c37e1a56946419221965e15adf20c8128d670309744e524e906a2946f9))
(b 147
(k 0x1670f22e8da26878f72942c85a368ba2687847cdcb31fa0d4901be02b32561e4793aa3)
(b 117
(k 0x2b49797e218ea408814393e56ca445d0e86886c9d2f45e0a1bc8189b7c4355a4e88f2750e83)
(k 0x2fc2b906a092e3590f39c752549d37a160a73f92f0d23e2620e62ad044e4e8154c7b505be7c93a5697e8585fc4c3da0b0d4dcad0898295ab327586f7)))))
(b 179
(b 112
(k 0x4d9ec85254b121c5116c6f08ebdd4928cde69a848f13623c9b4fdbea098685a9297088dd4975268ab696a98a1283)
(b 117
(k 0x26c8723c3190e94a5c7b1bc1bca689866a107b508de1650e7c8ba83)
(k 0xbf284284c6619f24b92a24e9da7f1325487414eaf728c439be419465898610f133e52e9d08f7c92e4a8ca828f620abf4190f21c852550561889cfd37254f553d42d3)))
(b 129
(k 0xaec144ce72b4126a293d134753f56a1e8490b012744ac9ea4a3a204b339c9d8492ee307b56a0a216ad445134744c8ea3d95a49d149e254ad429f2216ad444f94152e2044992ab33061ef7)
(b 124
(k 0x1f294a2682ad549182478479aca3a4b4c28d4912b82a0db294a122249327449a928f89c0420d3a8e882cfcfd4a4f5699f2e32bea693e89a9229af927c71499be7a86f9ae0af7)
(k 0x73b8c1066f809faa14249344c5a95a6fa1e26c24d669f90e939f2f74b869c9424d66448932148f56c042632f56a269fa12e741c0c2ccfd4995a879c68492b2b4e57b93ab1)))))
(b 117
(b 149
(b 95
(b 97
(k 0xaf0f45d1307156946afa5e7ca2690a523f10f6ca5e89a0423506a9)
(k 0x143034947690e8ea9c9422183790dbe298e60ddc420b434bd394c5bec4a423992d0104686d039382b96487418d6258b65088621e8121d051bdbf59093c15be8193e438e66094329))
(b 103
(k 0x167031cc38a4d595a5050712ce063ba8ca12521fa428eaaa7f8f7829461a7254852941606ed12143d467a9ee2430b43dda7f9f2c1)
(b 99
(b 167
(k 0x10543cad46cf544c9310f4149689a16ed)
(k 0x1470d4b4ff48449a3a949f276a1a21b314f5467f0a34cae2a09061fa5225856946df4a4c61664f2b4a349c94509062cc834a46343606968ee21b274bdda2270f4345998a8da532745dbf05))
(k 0x216f724d0508ba768622ea140c3f1dc93419ee49503415013dd66207653dcff3e50b47513769bd29))))
(b 179
(b 95
(k 0x30496a30a13dee23d9a73913b8188dc15393daa68ba5edf087a992e698f65f94329)
(b 99
(b 161
(k 0x414f71bca115527a0a429421bdee330ff290c19a927829cea293b7b92c93a6a89942a7a8a0b32ac9dee7b)
(k 0x2bcc60705098b049e888ee3da8cf708382a7a9b9619792f4fe2ea785945c7b8987bc151387b7d29))
(k 0x2360a7695a8321c7b274f73049b)))
(b 167
(b 124
(k 0x46a4d213d51341490a5689c24df03ea7d6696936499b24393a328ee4952d4851d14d7aed)
(k 0x3ac4cfd1ec8f0894f932478bd4fd1b44d474dd0f5095a8e95259843ce2df4c52121e2a69342d664cbb52f030939fa563b8de13eed90a6a0f72143c6324d2e24d1eb1))
(b 161
(b 174
(k 0x1bc379264d8d6bd4d41033d5f858e152535935194bd509ce9f2a4aaa0a24f054d44157f3d3e5662cc7f4d4652865273854c33564ae37896b328427cd72924c4cb9e4a97)
(k 0x2169714f44e1e7ca1642c113279f4a160a7d054a66abf1069a90151497378f61faa1aaebf4eceb22687cb47b4fc847f))
(b 173
(k 0x142285174ed0629936819266f014d426f24c7b41936bd3040a137a8eb23d962146bf28652153031bca106f509ec3f41820d52d944cb1204286273517e5091a7e95256c85268f)
(k 0x9341c9c9b049a3c3f235072527cc13fd09040d0649a433147850a4ca32fc97049cc62e88a5625f05234934e54181a0e4a25ca1146438a34a51347afd82fd))))))
(b 123
(b 112
(b 167
(k 0x18cb123c76a1669a5c8d087a56429a8e24b96695a4c2546b69859a72909ac71499dac3)
(k 0x12f9294303444c30a1379868e82ca0c8d2c4a11428f45d263dc041bd4212ac3234974c526429a6e304756550c3e427c9ce85837a84e74bc9f81bb44b893bb542a4a2212e7f4c5070d))
(b 114
(k 0x27dda9291e4ea4c20e2e7e91e818c25850b285dad9434e304f9d5da3d843e42754d92a47876a6c951747b08d3d53b339ac9aa428f25d26f7)
(k 0x27c3de1a7692642a5c9d09b204997b81ee42f7404e349906c3049c05a67691e829b24f835a4c9b2147f30c8f415eebf)))
(b 147
k0
(b 125
(b 108
(k 0x6da269308dc85ee8b83ca7493899469f434126db3b53a7ea62869124846f06527642932fdee97)
(b 116
(k 0x27c9d13a4f9eebf43503214c304d496ed3149f275ee10325bb47320c954a46b20641a7c2b9ee359eca369881c851d125819f298a5688a36f739cfd015bdcfb1349a5d09)
(k 0x29e971b624c9f3dc874347b4bb4ce54249d)))
(b 112
(b 99
(k 0x24c2ce069b9cea29428992717d26db05f49942e310f42942ed2062ba8a42a1620650a227f8ec344dd0f389da0e23f2850b17c9b8692a7392742d0f484f9434e746d1344566f7)
(k 0x284358be1524a91c5f274f33fa4c89889bcd2915ce7275b605f9b9cc9d7ba7d0d))
(k 0x1053f97e428c22b93a40857498768fc6b24cf6977ba12b304ac3d265fa7cd328c87))))))),
(b 94
(b 175
(b 188
(k 0x1d6a11849d34c06f51c4482388c20828b1b471184967fafc2e8f63ea24870d3368ca1dd3a448ea3e85f8df2734c651d4aa99)
(b 170
(k 0x88b941f681a647ebfa4212d7e35a66309cb270ee1324495465524771346b1e606515af2f)
(b 179
(k 0x2b72d4ac5fc5c793ad2148c13311819d72f0554493290a5e8bc9c614cce51ee3b9423e90e99a570f)
(k 0x10f48dee8ba0671284d74042fdee6b89a21ef735d8650890bdd037dcc421ef7889ae16a32819ce7f888be4909ff034ccaa4c42fe42f74f50125a949384cc9e06a5a76379ce919c2999ca75a5eed))))
(b 167
(b 180
(k 0x4adf34921cfb1f628ec343541282fb1fbb409e7b23eeaa490e0c64f1ec54cc2458da6b17c730ad9c54aa4d94871fa6b21)
(b 188
(k 0xfcc33e4874d4699cae12fcff0f6799c2358948f4c734c385a6b9aa71151c7e9a90f21)
(k 0x3cdd67ca067915749e4695ade7ea067c8eb3e44d6af034467e893843b64e5690e709f23e5a621b2375a64435da09d3554d3b4ad4f51ceb4fe42277214d5f2bf01fd26227da2a49d234ae1ae5)))
(b 183
(b 87
(k 0x2e9842b1ec3d97cff24c7d1cc87)
(b 142
(k 0x1038fa5670a67010733b90f0d)
(b 197
(k 0x6bb0cba5f23c931112ea5e206a3184735f9263f)
(k 0xde55184931dc571550bca547cae4987348495d4d4b5141ad0f5186b30d747e13f73c8d1743d8b2033712326c7c70cacde3d4cc47dfe8c887c0cfb385333fc6176a5747))))
(b 199
(b 179
(k 0x2b44447e5090e9da5a8f9d64f1847931c398c23c9465f103568f2519bc1ed5a3c90e7f)
(k 0x1eb2135d0f40d2b464f939c45dc673a3eff3ec0f33343cf97188bcf4e17fc043fc891865e7c87ca263e8ca4e8b8e34cd3162e1efd))
(b 207
(k 0x5f484879da809c6fb4651131c7f3fcc30e14784e3f8f6146a11fc8f09956c0d1f1f9830d099818fd3eced384f97188ba3c997fa2207ea11343d13ad331e1a6f)
(b 95
(k 0x225011fc0cd7232e30aa9bd21a3a62ff2ca0d32b489988fe060e6a3608de8f9d70d)
(k 0x206ed3f443d015f9e68fa5e709f2e31263898a79890b9d32ff077798c6399421d89a09e99274611f9824458951c3407ea524cba608f62ca2b1823f1f45f1cc871ee1a7f)))))))
(b 104
(b 79
(b 175
(k 0x23e439a27f10e448fa6728c9d0fa448327f87f87916c50764595a3c9123284349f3f3a94a99)
(b 171
(k 0xf287cb43a8da2aa642b2a7c362aa4a3e38513524e543d1f0794c90f0d0799ba3f21aa844cdd0d3acbf3f51f43e6a53)
(k 0x132ed44d35384f30e6889fa799da909f61fb214061ee30daae8a6808fe1c281a427d94ced399e71504f4c839a1c891f4b5274a60b53ea64876381f58a4393c569cc672d4ff0d)))
(b 97
(k 0x384908da569c31531cd921c6c90e7f9da7f2628986670a6a7f8f2798d6a495a1946729419c7e798d65293e42f7)
(b 91
(k 0x3dd0d515351ee3a8f255a6a1ef21434ff4cc9907586a2e35a430f1cd0421e6b225033fcca3a8f2eb091a24ca0a6791123c99ceafb)
(k 0x1c27f079258c63fab4eb1121c95a104571cc6326c6b5f89675079224ca12cb515c5f3ac3d57e891e463368f70fc7d95c5f3e812c4f9f84b369c2759fe771e4226fb9fa2e93872759ccea99))))
(b 114
(b 97
(b 84
(k 0x3dc0923c7f0fe7b9e690984909b2aaa8a969ee4f0f72e892138fe1e7355246f404a6ff)
(k 0x248de3f9fe5d1ac7b89e358de613b41749e289167297e13cb24781fcd47f23cc209f1345c6f26a7b9c237c7c927d03fc971f43d2f21ca289a7e7684fd571349d170d97ea027b9db1f2488793cb275))
(b 102
(k 0x8b1f45d1e420a490e61e6c8f7414d93096a1dc288c23dcfb388fc6b1ee388a49e2ac4925690c3d134bc44cee559ae7aaccba21aeb3dc175af0f514f27b)
(b 101
(k 0x6105d308fa269ecfb12c268fe3c8c23ea1c570105ee18cfc575f87bcfd1f485173ac922c8f275)
(k 0x156391341047e2589a1c8b2751e41ed563ac43c5227850ca30f1ccff0a2fd5faacea378f28f1f487))))
(b 124
(b 100
(b 82
(k 0x7b23c6f1164ecfd43c3b4cf137b8fc0663f22c891e8da7707b99c6d25a4c7301ec05b27e886c3d333fe26738334cc458da448f4258de3d93e0aab)
(b 78
(k 0x8284a1c8fc436063b9ea5ab4ceb14344d1f3d5214bc7e739d68904f76a6a37a92389e693)
(k 0x8b1cc791fa19cfd124793fc73529dc154ce3b83793c711dd56890e62ac73698aa128ae4583fe0aab448f221e6713c794996a65072399127b96a7d)))
(k 0x2989abfcd93b5211ac4f1bcfa931746d09a478ae09a7f1dc4f23cf63785526c7523c8b1b47328c7e1572a81fa3d0c9ee665d1ac731bcf91946d3fd561f44f1e41b9b413d56753b52689))
(b 129
(b 100
(b 111
(k 0x44a4e4f2747ea26478e6439744149e43994e1027cfe0a8987a47dc275)
(k 0x3dbdc731f48b4550323c870ca478f63e8ea8891613a7b22c368523a8ca737b8fc4351e37a8a7d876bd503385333ce2a1f6ed48d454d428a3f69c45ee77))
(k 0x4b21c891ec7d23c0fdee3f88922aaba0a95a266151423e5f7ba0a75a5f212ac2ace3829ba639ae2223f7bc3cf69d))
(b 154
(k 0x1132ebfd1138cf28f9163dcff1bd5a9328c9b1d4455267b87b8eed353d271d4fb20a81a027faac4049e7f9da1db274fcff7ba4cca22aed1fe82a8a7da2a39a42e30458f527010d32d6063ac34de99)
(k 0x4e9ec8b26ca49ee9321c734cc2b9d61bc4f498e67b8ea99)))))))⟩,
⟨(b 182
(b 169
(b 135
(k 0xff49d0d35ca113f2aca149e1a439feb531443897cc4c17f92e5e9068ba4c5b60a9aa8a4498f02bcfd12398975781e672572ad1ead86926df)
(k 0x3fcad29d17284816dad47fa7a5691e4da2a20c8f30c9d56422edb2e9421ec8f56ad4c186b7c93036ab5fe9ea6a8a9a25598286adc4150376956609e65a926bd))
(b 175
(b 161
(b 107
(k 0x434bd25cdf079224ba4c8ce35902839424bb0cb7)
(k 0xd15682fceeb5449424a922b72749730c4b56a226064fcad2858635af43b8f64b95e5e86f2f5424fce51752f2f50327e818f69a986809232251117c8bb29bc2247b50a4e458ef0b5ab1cdf))
(k 0xb51ecff48d1525cb72bc06b5fb3556112834c54d5a95a5b95ee712f8694a5995adf2f4d11064e9b615f0d0539747957c5ce536c20c779f8549a62e1bd4d819862169d1b52350ad58e6fbccfd))
(b 171
(k 0x536628695e79b6ca093e0a14e94b356397a60bb42dda317117305314e87f24d9a4b96a5297a052cd65ee768c44df)
(b 161
(k 0x2764f8be8ac34b73445e94d4b4a5a2926186a525d4515db290297ad66a0bf45294579264b844c04284be7b1dc975acd4224a550c5616c7)
(k 0x12d66c4486a9a7395e919f301465152dd07344df40cfd2220af11565414a485a825346f96a7a0dea4aab0d88ad51563926f3)))))
(b 117
(b 135
(k 0xa6a027fc14f91fe17eab4364640e0e6b926f505bc64e721e5a044d0df28295a73cb60211e4490634a22e58690d404bd21c21cff73a1a832b443542b70ad8690e8f1ae62fb)
(b 131
(b 161
(b 175
(k 0x2052f2f4449424ec2c4fdca40a1e29b039789fd9e173b080cd4de9fa0629b03978a140e1727)
(k 0xa2a5a5bd3507565313fc25c891ecde9ea62b2c444fdf298a0e10151a5a931bc817a9ca97848e02a297c9728c2dcf73b1dc44881c04b73d9fe5292e458ee8ccc61735))
(k 0x10126a9da8a7fa628c8a2a8e1af545ce724e98a32949ce2768949ca172c140fe8247827f0b50a244be1b031dd171ca2688a979f29193b1f82bcd11))
(b 175
(b 149
(k 0x4643b8fa9387d9dd1a4b4ff21d121fc7d3ec8d22542b737c970e544a524187f8ee5d5693f3d49d394f91567623e98a32f50eea1a62598a13948986bee4eab)
(k 0x224a111f3f56e72809e55a0e62f52dca33f5293ee1a24e77465073fc86a065b906103033ed4283af5dad1404e71127a9f69d9a256b7cf3))
(b 129
k0
(k 0x671f25baaca321c974452d2f43ed425ebb53102991f3121dea23c7721df6db40447b7c9f294f32160935b90e2f91ef59892e4f9da4653542e46978ad2dc8f394977da0e6f8142bf5bbd5a288a2eff)))))
(b 112
(b 197
(b 135
(b 169
(b 155
(k 0x1ec7321db6950e66b89a34a24a906bc5d0f445b64997c1172d34a3c4a8da448aa3c90e4788ba02731ec790522a96e90a2c872fa841ae5721e026b)
(k 0x2bc8f3f535414ff4649724c48cda5091e3d90e858e6db0a13d956518ab4792f0d1ac2857a479fe4ba568c8d688ba4d7))
(k 0x35e2e83a1a8c85f25d012949b1ae22e93e50b3f424d323ca16349ae7f9d27e92b284359430b30c8f80b8caf))
(b 141
(k 0x5d7a9e70d03fcbe225bbfc509da558ed5b8be479b64bc14509ca2ea1e769e6829fe979f20ff170798aa3cbd25d112ad26e3)
(b 129
(k 0x57c457a5d3ec207173d5072ea0a41d4a4383b9dabd21df6e942c933cc9722a968be0ee9721c7f499d28282fbed0f42d4209535926731fc9d21c8906b36a5d56e3)
(b 149
(k 0x3ed5679c147322c0db0f4b5f67c8fe82a2a74b8c23d5620e87bed16398fe08b3c97616ff)
(k 0x7fca4509cd0528c5b94293142f34bce746485bb4878e676c444b8be969261b4992550f55820e2f45484ff43d42fb)))))
(b 135
(b 169
(b 179
(k 0x1747b7191e952a44d1849d1428d1566f94289)
(k 0x2dd072bc157199690edb0d6b6a060d2a15e83497c8f224ab96c040731ae8a95559162489a4e8c24686b2248d4984c9fa555084d3f4465079f9628ba54d2e3))
(k 0xdb3e50d0897a9f30141c10d88b6d0181a167a840cba8942d2f83ba4fd14d455f26fa4287a1a7ea1674a0e0ab4a91341069a0c5d0b28602044c66a646bd5074be22e3))
(b 155
(b 141
(k 0x484ed37d11069a79ca8794f43d4250d0749bd4e7)
(b 129
(k 0x777d90e3fcb43ecbe8a8d69490e3fa32934141fcda9091a44a1ea1034a5dea839f6df1664e8d2508299cc5d4a836bed12ab)
(k 0x24c1cd2aab049c851101b542998ba227380858c2d0543c85c85da11b0f09555891a54892354273184970d239956937daf4df)))
(k 0x1f68288ac44fb1125093e4bc15dac325a768e6db22a83a067c9be7385b87b2246d20d56fb3e4ed8692652b443b97a3ec9b27a5ec0421e8a448fe35bb444a0f0d112a56192ee9))))
(b 161
(b 175
(k 0xe912f8189d2449737a1a15f0385942c339417e9d234a1719321545d44af4b7)
(k 0xc730ce325cb7344bd43515090d15357198e8ad3420ea2d36422f62aaca06465d2186af304d12de6af504b9c69d434c32447f608235831509d60ba52d5e935454e9639bf11))
(b 153
(k 0xaf9092a889d2f517e74c14d1434e7)
(b 155
(k 0x9561c55173f50b4347ea2e9aa0e74a461274d28424d5e50b44cd2dc275428395ec17ac841ce2e09390bd50b284951eab79ac045348761c146692a749a297a0b11)
(k 0x10745d111119c96e9792e223078cb0417a8982a167ab0cd1))))))),
(b 129
(b 167
(b 85
(b 116
(k 0xbf134452739cfd13bb8a728dac276a4288d94f525a93a7e88a9e95a7263a3612f275bc2c1b52e4a8f2429564c893a14954490f3e53b53)
(b 111
(k 0xa7a1ea11ba939fa87ab44fd1287c4c66a1e4ebe4e1)
(k 0x13f2f4274de1ea4c9cd3e3b8ae0ed85a74284a64d8763892a734b89f5e9cead13789a5693a362a6790f2a12369e2424bc34bd0d3868d2949127339d1b9f9614de1eb7)))
(b 97
(k 0x1fda49702f15d565896e4b8becd0df1582fca4ad1dcb766a1e1fa6c076975d559aaa9626c95669f287c448787e4f96e8db6ca5932b09ea2fcad66c841f2971b4a55497a4f81ccdaa12cd6e849eac1)
(b 103
(k 0x10f16d3f4849912c9b2243992eb49569ca425e96e532fd2d4641e54a289125b84aaad2ec1)
(b 61
(k 0x35b343f4b9823facc11b0f60a3290912a513b8c9824a9ea6d9f288aacb7)
(b 79
(k 0x56c84c116c7f36c19aacb713a8c8362a6ed486b28da720daad2ad5315cb70e746d5a5f8ad59a5ee29b0892cd2b56982879325f9621669bb35560b64dd54c143d214ad4b11)
(k 0x265194a5566d9acb7294076975697a66957110b34b97e5e8a60adb0a5d0f9696e2165fa5e329b))))))
(b 107
(b 92
(k 0x12699a4a0675c84ab37c5b4246e9da73c443b51a6ea269d94255a12c1)
(k 0x6097a9bbb49b434e724c4f8a65190e82927212c26ea567e9665f9cf11055dc63235942499beb0a821bd03284753acdf24e420962ca349360895bf4ed39e2297))
(b 152
(b 119
(k 0x9b4296287234a33acab4242125f42a1e4b8e69f07edb50a559d63587ea5673a14eb2aeb2217493ae127b26e87a1294a265ea3673a42799fa93)
(b 111
(k 0x95c2525434ad1ace7087d65363b982849262b53b35c645850d85a368993b2c286a8b2f2749587a22db)
(b 112
(k 0x276ed37cf321c931266fa6d1112e868572748724e1e599cedb)
(k 0x9f28c28c7b3ad3f3c82ba7c9328e1eb12249925c2b9326697a3b8d63f98e6089737d2d1124eb050e2bf0f4ed133f4a4a7688c2cf60db85a5c444ba9db1d26b3))))
(b 112
(b 149
(k 0x2bdb48742cb71bc9f0a985a52819e67385066e949cc9d3ce267f27681a224d84368313415574510f9ba4e59a8a79817de74343c95899ce9307389a168896695a071d)
(k 0x1ee5279adc599cf19028642d31dd093d8559753679c351104da8616699ce97ac226ea1514b310b9ba5f6125ee73da3a27e22ed))
(b 142
(k 0x24c9f2323ba820f72960a4a2fa22358a292b133e49790e7cc35b6ab3b4236523990a44a1a559214a5372155f46d42b7)
(b 177
(k 0x2ac852dcb3185193b4259363d83e52751acc2061aab3ad122beb744d26cd)
(k 0x2ccc74ac3d9366097a4b93e1bec710f9dabe5fa16db558908f6b0936a0b1c1674963c64df3cc4fb041434f4bd0f5b90f26489255565fb6d2713)))))))
(b 125
(b 97
(k 0x46d84f590bdd0904bca4692346b4754284add17374a5a2659851aa53e3689f3cd6e438b32748d1e4a70a93993a5bd2c349b4a34bb6ca5)
(b 107
(k 0x88a35466f1ecb72549f02ad4e7b5ba5f0910d4690e25e89a9cab3d9eadf)
(b 142
(k 0x7b2a50e5f93a4f94251a5c4a4b34badc25e1a3e53b4a422626979f27b28db64faacbd)
(b 102
(k 0xdb40aac598b328db68ba12873a48d0ab8c99a5f835a8ced6d9ee9f0ed44ca12ae1a849528b91a0ab85c4ca92cdb67b)
(b 152
(k 0xa3051ace16539be84ba4ed21c769524f9461ad4e4bd563a91adb25211b848e6a73d8de29cdb4f946b7)
(k 0xe73f36c3da9cdf2f45b9b6ab27c1a49b7694e479be508f640cb736d564f84fa9ca128c870a73dade1289))))))
(b 149
(b 119
(b 97
(b 165
(k 0x252afc4d17474dd)
(b 99
(k 0x878d27314c710b246c6c8939c8502b94c7b428fab3)
(k 0x2ccb13fc912d22f8868e82643cf67f1b439dfe59894bdcdd39d0aab21e59a428d9cea30ad5582cdc25147a3a2b8b4a62571b51751855806879f34915c505ee98a92e11b4f673)))
(b 85
(b 167
(k 0x1414e48796693a52ed46c54d661493ac2d0f57d3b535535066e95a4e1f2d394a3673)
(k 0x1db3749d2939cb3073858ba949e73107fa494673a36c0a5a949e6dd139479da29cab284e651853aad66d30a12b91e285036282b9db0394a36d9))
(k 0x36b64f705794896972acf3216a48ab21c9f6982ba844ba7db22063939d293ccf942c19a5317568875046f2acad15c9f7b9cc43d8a5991a6997e449baa3)))
(k 0x2cb0f4741ee1edd0513d93a4f84e94526b32264c93e0b6dd27469265464d8b2c3c51a26dd2067ca268c832d0e1ed33d81226b2dc4cf9194e125526ab))
(b 153
(k 0x1c2f711376a1aa3444206ad769ba2430f44d1b2cc59afdee8b8b11bcf725ead54cbf86a6c21e898be3594ab11b48951826e267aac4e9284a922686aaceb3d926c7)
(b 111
k0
(b 161
(b 131
(k 0x10eb1234b713b589d681a227b03da8d1d3849f2cd6e93)
(b 135
(b 101
(k 0xb12fc912dc1eeb79f9c290a1c3656e6f27cad1625b97a9316286a9e4093a7394e598af8e64bbdd094c4d924d6e7b)
(k 0x2dc5b1ad212b4c2c4491137568d65ba9e599ce7b090a06bd568a8a42b0a626b17d620e1989cd2101796d2ebd39d6e93))
(k 0x4ee332126ca30509ee622f5211ec974dac2b7)))
(k 0x2dc8ba26a33acd3)))))))⟩⟩⟩,
⟨⟨⟨(b 112
(b 143
(b 146
(k 0x22c23de61d4531ed2e558bb1342c1e41e5628f4c5d317)
(b 111
(b 196
(k 0x22422cda7190e1176f3a93a5324c8320445ab6449f295a265d0973a9c68f2928ca76a7ab298a1695a1a0ba892747523c5638cbe5e9b67b)
(k 0x4ecda8da3aed33498a3a719ec8f174df091a325376a568ebe4516fe68a868dc5cab9a2668a6168a2bb6862e84b9b5661be7b8d91f27))
(k 0xc33b92e13aa11a4973d97aed3345d23cdf0f67992e6fa6c5d9426fb4405d44c44dab3)))
(b 135
(b 156
(k 0x1265997c21e5a5b9b617c93719ad0d050e1a75559fa2d9268f07b404be1025f369fa2a8353f48f19d19434eaa1)
(k 0xe31175fc6911f433f42528f3a9024a4fd4493a4fcbdc6ab097b6cb74492e458d647acd1b))
(b 155
(k 0x20c8f55974a31cc870674396674887a249d25ce51ac870772a9024e8e63a92e2990f2f24d56c32bc4b4a17292e749124993e0a198a047521e8927c7b3fc9355af42ad124990e6b91eb7)
(b 159
(k 0x394ab1139395681a3a8dbb4b337cd74048f)
(b 123
(k 0x284434a127cb7455ca4c4835155668b6caf404fd30c1431d5ba2a499466193e0e70d454834b4673fd56ed)
(b 119
(k 0x3fdda8b3cd1523cb52cc4b42ae1ea1a266bc74b576a569e8bb2849d21c8923e1ad10579426786a02df)
(k 0x34433829a5c812771d76847a2e96975b68a85a97c1d51e31d148337d1711f0908b8cc75a2ab)))))))
(b 122
(b 143
(b 184
(k 0x933ebfc53aac992851b48443d024c8e390942d7)
(b 168
(k 0x1034b92650bb43db4427d123da9aab)
(b 180
(k 0x2626b37c4ed0eff03cb0e5e4b9fe6fb5d1b444d114571c851308725e420f69715d032869a49956ed)
(k 0x13b81bb429d1e0f6794b926889da559fa719fe6fa429d8485da47a7d4d14d76a64790d7719da909ee072f))))
(b 119
(k 0x4754d4541ed4296956e526c22cba4d9264fbfc38d56519aedf02fa9de27e8f62b9ae899da3f40ea9b2854e44bb47728c9d8e828dbf4d4a52d48c879133b45c39469b5a468ba849d86b44e9)
(k 0x434e3559ca5d13b3a5da8d8ee88a5e799ca4792e8e8479ca5f3b406ba6a24819790e769caab3a5c68ab0cdf017a28f9a6a5284a269184dbb51321e761068728e2ed1)))
(b 117
(b 135
(b 156
(k 0x10eab06b24cfa41a747520439c657c93a3ea1a1ed6ea1)
(k 0x3c434adcf94450d039e5f03718d647acca125e788f96da92359060ba8f8687b4ed2745c87445c68092f2cc6924ca10573e9069d0f671a256eab))
(b 155
(k 0x19c7b1dca325c1dd666b8d651a3d1702fa74db97817eeb3136cff1a4e57c83d9ddda6faac35cba5e9da51a7c1fedf4e942479663fced448f6b7)
(k 0x1ec89a7643a9a94b44769f29da2edb0ee0f9739748706776a7db68b92eff028d42db2faf4f337c3b516479124396622c9f1748923dfe0ceff21cd76f84191f3b07b4490e47c344490e3dc75a2b7)))
(b 102
(b 187
(b 111
(b 161
(k 0x30c4ecfa8c8f6d54a4b738cbd344e5)
(k 0xd613d87b8ce925d832f3fce526cb70a6b9cd651a320cba89ad1171a6272a1a8081f47573cbce521d6ecd2f41f6268d822adc35a7d31035b345d789fa5714e6f89e399ed1997b54d1))
(b 156
(k 0x4ed4222adce301cebe575ba523da22cd3a49f)
(k 0x1fae937cbd097bc59a4d88a5e9d24bd3e7cc44097cee9ed536de2749be7cbfca69d24b9c66184db0ca122c936a89d9f49b17d2927d7aed044e76f976a2ed1)))
(b 182
(b 143
(k 0x3ebc52f3a51910e5353b3e9369327c9103e95dfec10f63e8ee498d64886b4fc449793e358752245d3343a4a68c8562499a7d304ae3b50d534872f4f6ab)
(k 0xb743415dda8aaac9f444c10575e93e2dc9f6892eff0c214d76a7a7fcbc916097ae914d3fd564392635a22cd))
(k 0x7d21d3ee31b686829e2f2f3fdc68a9d2ab30c13eab71946909ce6da1acd26cd1022c5dc68da1a73a726d88bb7ce736d4927dfe38dca2b2f13cda2b7)))
(b 97
(b 182
(k 0x2ac8e82dde2912c48923c5b9f5fe88b34973cced30cd12f4359627697a7f9e6478db1146b45d193cc8f3a820d62369566945c9904ca5dda5e9147997a8584922e766695cfad5)
(k 0x2ac8737cc1454ff09178906479827e8ff50c7d2dd1171b34d1))
(k 0x4f4aefd4c65ee936c2ae1e609d24fa2293a427f9f2e323613d7eb7cdb3fd0d97adc2850f7fa367ea260ab7c9fa95a22a7b8cdb97b34d1)))))),
(b 141
(b 143
(b 182
(k 0x932229797ea4bcd0d4d4ab475173e44a9264184353d43cae93a2e8f475befb0479d556ef)
(b 187
(k 0x9509bb7d276d92a4dbd50d38d1b3bd0b232f90ab76c1ca545d2b07dc3dda8b9c63b5f222f4f0aa308ea4ac3c6941deaa1)
(k 0x5fb6e228a90545e32f511141d7a6fbed2b43423e1a34a223f82a9fcfb5094aef03fa4de67f9da45ca177a1e21f2d525351e50d4bc1e54317295eb31)))
(b 155
(b 187
(k 0x930499bd2e6f9433f9da8927cab089439be3993e9545c1ccfe4f956a109381942a5)
(b 192
(k 0x4be9282c0d0d484df4a52342d093951708fa48fe4b95685a121fd176f94aef41c1b4954c881a5c8753d12728a1a743697a2f8d21a8ba588fe8923d7ef5)
(k 0xd30b445050be859ea55a0b2f2843d5424b8e673956f90755090e5591e4b94f1720695a2282a869ba0e11f434ace741ca52ae2f09)))
(b 163
(k 0x175373d014e3aa089e9b5594a8890e6f92e0aa6fc9d031a4a1293094c47f42ca547c345584fc74a51fd4272bb450d0f1ce3a889be34a6220630af41a6069743c8f1fc3fb7e4edb)
(b 175
(k 0x2842adea799f26fc349f36c0a187c4d7a0eaa14bc86c1d56ed)
(k 0x4740eae544d1e10f3aa3c83848de22c9b8ebed1142c1437dbd4e76d8285eadb40caf39cf92ae1a1568aa8afb4850b40d0d76af4475b6768a14f93612f98a1b115291eff)))))
(b 143
(b 111
(b 169
(b 82
(k 0xa7d4d2f29cf92fd1b1ea9784929e8717236b3a8697a770f12f34c1c12f2f5fa1e8b932a1a0f13)
(k 0x15e5e4c91e7b20c11728a9c493ba54a109e4b89541ca103550c9d161544d3d9066912e45a1e3b829a2c4728c5f1ec6b26e3a499061c74f4f427a1f1921f2b41e4e6d))
(k 0x22f153fc2fd177aa3a858d29ba7e8991d445f23a60e87c048e88eba60e719fe7c9deed))
(b 116
(k 0x20e692aa24871ec0a27744849d1255348de498c21ea2c4c9fc5d28c49dea3b85fcc51d54c7f36d3b4ae225184664ef54fdbe6d12b7c926112df24d2346d0b3e46b23d2b8e835a22fb43cf924e2679)
(b 101
(k 0x3fcf524c7f3e4ed41c83853cbc891e51788a6250bcc36dea25f1325df6df)
(k 0x8b4c422df6588b144c4c951138cbe4a103ba9d162d8fe51889184a31fd430710d7aa02284ef4152f44c9341cf57682fdeb2920c4857a3fbb62208bb8e4e76a1ef544dbe87))))
(b 135
(b 169
(b 116
(k 0xab17c10129c0d314ad3b2bc47459b45d1ac1ce068884fe0f034c51116cdf458839b5191ac8f55a542d8d26f80e6e3458d22ec9d2f81a26890df899ca7ca0679)
(b 111
(k 0x2f926b70e541cbe868839d41ce3283c750971a547b11d3bcea3d8404be989d5c64996e6b10d22d324a88dc051743d1941c5544c3486250c5228a0e2ac34ea8f)
(k 0x1c62fa246b0b781a2e35a54af26212f312251120e88a54d23981b52a349125f49b94a1)))
(b 149
(k 0x2264f034750b88accff12a85b951726ca137c37dc69aa9a498e350e2282a0e20e873fc9584a1a166df24c5f255014351740c0e70324cdf93a5ee314381c1e3af5)
(b 173
(k 0x81a0eb338c8181ce629fa1eab8d80be7355c9e227fbbcf937c20e8b9be9bb8e3a264691d4bf069444e66fa264ef526288a56a4a768e84a90e4591ee35595ee5)
(k 0x59a131137c45d36ef3e4ff0ff859be22eff2ce2211327455112bdea83b8ce5))))
(b 123
(b 149
(b 156
(k 0x1f6892550b1317da3a4aa0e76a1a77098cb4be7682fa248b1fc833b495a54d311)
(k 0xe93fc83a1e07db8e9f2721d0d3fd0f08cd3d0f39c76060735fc9d071a62296bd47da228ea5a2844fe227d9a60e22a8ebecef4b4f540e1eed))
(k 0x10328412e4a9a5457d9e6499dae5020df69892a90c0c57c464e72a767f845542f9445da7312f7da4e12b450954c9ca83926fb3b46b2fce6ab))
(b 153
(k 0x7f425172ace349c8da26ef06d1a64e4d88f404e339d56fb0890695592a44966e3939da3ca1ef5)
(k 0x3ca843fc3fe62f538cef2f8935982fc14ff454ef769fc1073b50f2d828fb425c625ae521ce94e50743c4b50eed8e887c153b2850344d0716672bec7d92650a071d45dfe8b))))))⟩,
⟨(b 129
(b 167
(b 97
(b 189
(k 0x2fcb39b9cf0115393be44a66efd1457ab06af9669d93a163372045f0f6b331ca9276a70f14f54897569425e93b1b)
(k 0x10f156879f3193f48496ec137c4de5a8a859d661e95a3a94a36db12785a368789cc9cf54a52b46d6e8e8abc6dc301))
(b 107
(k 0xa989719455254e51d4151b10b9389fd15538d90587c04c137c20539358ad3983d57e408e7532b53b26f1d414c608d3392a4caf4971bc91214734749721)
(k 0x1533da5491216548b0a327b3052122566121399bd0b5697e972025f8d64e84167ee13950b43d020d7052fcc13195a254b3274df2b44fe3693a768eaa69ba5701304de13353374ad2cc81274f6ab)))
(b 152
(b 178
(k 0x60c947b07b4eaa70946d2d0f6a0927194352b45c8ba76968a9aae7a76a4f0117a59a5a6093a15a9d2cd2721)
(b 180
(k 0x16e85a49bf2f54c2de52a8aca768ee595534e5566f9ec2aea676c0416f4937e5e46902a989d2b4b32f525234a912a5991ab749c84126854b9520fab34e8ea5291ac1)
(k 0x12f60c25213cc27e69559269091b010ab4ea1a24293596026fc5c56a4e8da2e95849ab5174a4ab9798efd)))
(b 177
(b 111
(k 0x95b95172149d3e5270b339d128da1656a2ecd102498ea56860cad4f5cd434053b0f)
(k 0x90a853a598fe449e660a8c85adc2d8ae50882a849631a948ba368a853d5b4543cfe639824a52143c9b8f6b315cf35b86b4a460c6c8139d9a93))
(b 187
(b 112
(k 0xa12dca537c7706f6d9e650a5c43d6650a02529fa86a1c18e02ab07e8d6739094f21e028c885a1e736d85b9cde693)
(k 0xaf0f42c3f90e58bd51711760aac8d01ce6e59a4ca190a325585ba4ced2ae025854f1cc90cac9d0735ba8582a5))
(b 107
(b 173
(k 0x439bc28a93aba9296aca5f1cc7f0aeed0934290eb708ba4d41569eaab0a2af6569aa4286a3305)
(k 0x2328aa826b21e6fa1a95a82c139d3941428e935e9be59a0a8685e97e4696e4b24d427389d4dce74358321))
(k 0x5086d5651c048693a379ce59b6c5e92e505423b9be09d6d9bd0b174a1559ec1a57a558e6949ce6f9ac35a828c90f275b685a36738ba97c55ce59159439a1c9d8096693))))))
(b 125
(b 107
(b 177
(k 0x13ea7454ab117455424fc344362e499ce8d9462b93e4698ab7)
(b 153
(k 0x4861ebf0a193a7697a370d)
(k 0x519572745d1b3844ba1a70c452d21a5b92e1375ba862a70a5aed0635092e2dd265f8f643849a844509c810ccbf444f706f2dcf74b9ec633987397c871425ea1a739bd4721)))
(b 111
(k 0xbf049e36e184a7e6fa24db43d0d45c43a3a4b9424a9f27b9b69d22286a2a6fa1228c9d254b787b4cdd)
(b 119
(b 177
(k 0x45ce69350a44872149520cb327c15d1a166855342c8ae19856279495348e73499daa3)
(k 0x2247e9b694a4d0b404a727c3dd0b4b83db354e7988da3546dd2423f51b43c0933ec861e76a1686acd2e4290b454bd12990c3c5746d46d3))
(b 108
(k 0x4497f091bcdd1ee37a5e0e6f74992a76a5ce120ca3)
(b 152
k0
(b 110
(k 0x4fb6d0d244a1234fd07b4b93e9d33436e2a4f99a2430b3f4f943d174b9e693)
(k 0x36d0e84a8c5181eb1d87a1d0b5f9f23d9069d2541270f7ba2285a1a70896a4293c2cf5454f713d6fa52519270f3f5a697)))))))
(b 149
(b 119
(k 0x973cc4566280a1e90a4c6312693a427aa1e9c849c563a809cc7a896ace1682828d27211fd390b38aaad2d87b4c8d90f4552946d2631a4243d5148442ec294a3693c54e6f7)
(k 0x2c49f42d171461464ac3d1142d56909e6d3))
(b 153
(k 0x5fa4d0d013b5390ac4bf878dd485314351d2fe2ea33dc2423dc3cab58b1ca5)
(b 105
(k 0x1010486134949942b73ccd7444ab384126b1909214355a5f87937415d42ad224b32dcbf80b34a501424b90a22a53864e285e669842a848d2247b036a4d6ed32b4e137602bd)
(k 0xad31c8090b2b5013741aca193c3cf9909c288af48ba2a8da16889a6f3424ab)))))),
(b 152
(b 153
(k 0x88bbc27aef84a3a82a224760223a952b5054461aab2bc475825793d84881ac61a2473d475218093f256bc8de908d64babcab4060acf)
(b 163
(b 131
(k 0x11558b0c53a464bd12a196a588db09)
(k 0x6b84c6d2952539404435314f54384835cf53143622ab292099a1c5d2f4a52b65817e4294b04b723d0198bfc88822e7926cb7989accb23d0d84a7e13f9ea9f170a7ab6429ec8e02d7))
(k 0x5ea23011095b9fe60a1a8892930d8e82a3b3125c1ac9b7f880ab5212dc6b4c49723e9ea63056ba1a13135a3499224b730d8eaf)))
(b 177
(b 176
(b 169
(k 0xfa47bfc1136194aca74a6ac10b0ca52132d2f3063a96a929883aa849d314ad7fadc113295b856a9e4687a368b81d6c6adca65f0d)
(b 159
(k 0x9b33c753c92a40ac4a123a9794e90a228f826e828ea1b4b50cf243a7443a3697a3e8895114aafcf57947d378ea2444a62478be11da7a5e9b86a028895ead)
(k 0x94cb56d0b74e94a294af888ad306533d089a1a5ea7c345693d0a186ab5364381e67b1748490a24e16093d1cc3a8be4a9129b2851133d4b1d)))
(b 179
(b 169
(k 0x7fc3d5353c7d4e5170895b9f2f533ca791e57805d568f2bd132f46c25e7b45d393fd431d51b4795ead)
(k 0x12f32d35454af4a5613a4f531c5693a11ead2469da7aa9a72a1a249d5592f2d4893e56f274796b84be468da1e8963bbcff))
(b 173
(k 0x53e4690912859d28f95ed733d1547491a3af50d78b912afa9e9ea6e85a627495eff)
(b 164
(k 0x11b5596e3ebbd2d37d3d2bca511d7d95e9ebd4e912150d6e55596ad91e578af98a929e94a4dbfcc7)
(b 158
(k 0x46c48daeef4e505224cf4b49b31d152bcdf4f446e4298a7aa495eff32ca5)
(k 0x4f42beda14b41415359e91f6389d4b4c113a44a5aaf45d2f7d879224b729c834bc57e4297a468583ca6d2f8b9ac44b1ddf31))))))
(b 187
(b 169
(b 179
(k 0x8d284950e54aa024c9125f4e4729ae1312b894895591a8f0be0bee51518daacf55ba729d09595695224751e4f52356e0ab434ac04657729f2d73d417c69c08ce4a902ab47ab511)
(b 173
(k 0x870874a91ab72851123c3e5ae958ab728954853f83a2229f435cdea5f143959ca559ae9da2e7aa4641c7d2ac735ba7405f4a91c8fa7ae69da224fe0e50a56255332353b3d5ca4cd174fd074adaead)
(b 125
(k 0x1212ad1b1f42de56d73d4aa8be5b9eb07)
(k 0x3fc8746ce51ca55ab4cf05d4e846d4295a743ca56ad9888d27493585e21fe55d5561739ea4c4a1224f52ac174be6587a85cab4fd2aad065439163c8e6448fa2b517554c54b53f524be7aa760eb7))))
(b 153
(b 107
(k 0x2031150d2f46c9ebd4cb09d25481224873d8ae4f5ea828491622482ed2d129b43d5b07)
(k 0x83c550d13d2562aaaa1a65a6c7a93d4a44dc5cf515ce94860ec110f6589a1ac39c1ca123ccb8090723681a9e06d9c9a4a71e50f83a6d0186ab493))
(k 0x78b04222ad6196b0d03ca94954f4a38382967b073058694ba50511227f213953a9181ca8d35e7f2b45d0348d5b01)))
(b 153
k0
(b 125
k0
(b 197
(b 112
(b 173
(k 0x6b7fa56ef12d7dc1cb72948f2bc0ea9dc3df699a163bd4b05f889de5721a1df295f5532f95e6d4d4ab9594ae51de08177a85072f86a3a4fb29c673fd53358675794ad7)
(k 0x8d57aeea98da348e69a89a9de40a3d560e6af4d4ab1170d5952d3a60e88beca50274be1e54246adc4b8ea338baaf225f652b5c9b))
(k 0x82c055d20e6b8ae88cb420e8b5b9ceff0953991633a0a20ae515d06156e541cff47c348d9ca9c84396f21435ae7fa2220a88ce4e524c8363bbca5))
(k 0x65ce465b5ce530c485de2432d2acf54397a5b9e27fa923fc1a51e469123e906d7204e10895b90640a02ab86beca5)))))))⟩⟩,
⟨⟨(b 141
(b 167
(b 129
(k 0x25c25cca4a93a569531b23d2d4742b6468da4a4b4978fa3af305b12d6ebd)
(b 113
(b 99
(k 0x234652849d1453e8ee3cacca9089819b6389d62fb144f63685a2691a8a96af244c508eb1fa0a22f3)
(k 0x4d56aa29e6b10895a83f995667991ea2afc79adc21c7d5a87f628ea5491a588f24891e4e89aa7a6179825b668adb18a8da8b21))
(k 0x27eb72d44b91621c0c5ec85454d416adb1481ad66b5819223ba4221c2417a852cd6e3593f25c6f4d43167a9aa3aa2b6d6aed)))
(b 161
(k 0xfa5099d292cd6a6e9a6b730c34cb58fa8a8490a75cd4216ff2d54d2163e50b6c2f5ba0ca5e99c992156a62a1303)
(b 149
(k 0xb347ce54a4852851140c28aab8ca0e0b557c6c9d8fa3af5374364a140d5e51986f3)
(k 0x833743cd46849ca8395a7e96ab70f3aa9fa3ccb7394fd6ea4aaf23a6e96a7a9fa579f272c642131f5ba2e2b26caf5060bf94c7d11284ab57946e3))))
(b 129
(b 149
(b 92
(k 0x868ce11a8af70a133adce52151d28c2070d42ab414d574a5451024bc35eeab39c8fa524090b2dd1d7993a479ce09ef72b4338690eb5)
(k 0x23af74553b4242b5ee21af75aa1243a2a6397c21af7569564e838932f7214ab5a9069707d339a6378f23f95a27af32747f4a412e9943da63cc348f7b90eaf))
(b 165
(k 0x11356bb4d32d4e741caf04e9bd5e5b892a173f41c12e42d9e7eada8e83c8c48e7aa58ea225251d67e9ac7ddaf7)
(b 189
k0
(b 161
(b 117
(k 0x48c9d39caf15c97067509d61d7514e5ee9783de6a33a242f96e971ef072bc9606750a247d1a48525d07ac848dca532be230d)
(k 0x579a683c34bd14a4b9ce8b0ed455c444ce74e9ee40857a94ad86837ab57b11))
(k 0x11541ccd)))))
(b 149
(b 113
(b 147
(k 0x43616f947ca140c42e3e89a9af32a2236bf9aa8e87a7e90a92a2a0ea085450e651fc755591b2d5453ce9af7)
(b 117
(b 167
(k 0x2fcfa39234750f376aba43a129093c0ab44cf4544674d4a4ce0964f3b52e468ee04b33d4521505292350e65)
(k 0x46c342ccfe44c0c7517c9721c0e512468ca4e9dc435da3b9fe2f9e6a11321ce4f21d123f8eeab))
(k 0x1fe938ea44b344451f40dda5b87f7fb75213ccab05baca2225c244bbdcd3)))
(b 117
(b 99
(k 0x46ce74346c9ee9ea3abaca459a8c258ca40942428ea7393a86951948b6ed)
(b 92
(k 0x1597f87b95665948ee5313b43a3e8e91f3dcdd39c42ece8fa5e8e8ce9b0906e3b90e2fa8c40e4e9fa1697a3a7f8ee7aa0e05bacccf4d13d91a0eadbfd290f37b8b611ab30d1de3eed)
(k 0x11d429023bc24f71024293a86a52ed28c3cdb228af73fdda59a325594707)))
(b 105
(k 0x71c2d1d156dd44cd325cd91ba588a91ac77569567393a6cb34bf0854b8d6699211dc85449c6b7)
(k 0x364d3474ed0655355691963091ba4495a89a0e6cb344a4a66e912359ee23a5f033328ea2690a8984adc4b9666e99a899a6849c65490b3754544c7cb647f34d565f95a83))))
(b 117
(b 119
k0
(b 147
(k 0x46a261b1129ce417ef7199feaf374a33f47582961aeb0bf10e7e70bdcff3f51206510e1af750cdd3fcfd2cd2e17e25bdceb3fd5f19)
(k 0x10d0a1409494fd355f9ce1d68d2fe1a83a242491a509c22227716d034b52f1430b3ae1aaf)))
(b 113
(b 147
(k 0x48682ff3acf722644d17485070791d4b62bc358e5f90d10d9aa26a6a5a9092d7ba8b8904bd5dee83ca4bef3)
(k 0x3741ee97a0a12ed1a604f194554c9661bc398f8f297245ee51a12f3294ab0a5446060ae52c461a5095a4e9c2cd))
(k 0x4b962849e65497a1127534d6e4eb1ce901ad2f2756b34bf012e8d5bb74b141d09274d3638892b4bd4347f2750722c81a124eb1cd3769c6a3)))))),
(b 111
(b 124
(b 105
(k 0x1cc57869fc24ef543d13369f6810e6a29be749c61fa95a5e89a7e8123cba4fa241adc6698ae449f2850857193e44889c34fb3a52b39d029d)
(b 154
(k 0xae7d9c63aa849b2cc7da1423f0d4760696a127d9de7fa6695a5e89837e0657c34fb1948f939c623df289)
(b 168
(k 0x23c47a14fb38c7339c2147371a2a779fe9d)
(k 0x245fae340c8f3ec9d39c16b0d509223581df313ed023d93d3a113373ec7d95e98a2b0d3dc8a9acea3fc7f94a40a6635a447320c8a9fe3fdf69d09fad4af86a3a8a9de7fa24bb13))))
(b 154
(b 92
(k 0x4dcef2527cb8d1323d193a45992943a3a7d91e3a93e5bd273953f40bdc57a267aa5e1a624a849f254329be4fa9e3e1ff23204af3edca40cdf3bc953ee4f0d)
(k 0x8107ba6a5a8e9277d94a7fbdce93bc00e69e653da864610e36a855e3a92b0d032a1d42418f6249524f90a04abd4eb1f5389559902e3))
(b 104
(k 0x1be1a53b8d1f394571a411572ace819b4fb38c2745786c3d02a310f7da7e6da3e8ba0657ace44a1c9f1ec205de4e9fe7398a0514ea1c7d95e449d46d013cda899fa6e3ee1e3da061b13)
(b 149
(b 91
(k 0x274e722aef44cf540c274e6f712a51a12455f657c344be123a90621b2f7d95eff)
(k 0x9d869df13043e62e34b53af90ff71a1286a26578869bd469f044c0d0f519f67f8d60ff599ac95979ca3dcfb4bcff245033962681))
(k 0xa2cc4ff2bd354b410f2f255c689bed2522637a065784eb950343a965193f0d1be409063784bdfa894a98a4f86f27d46e9)))))
(b 107
(b 159
(k 0x202a310d3f84bd3a7f16ce13154e086cc67a70a9c4fc3953a54e67b08d75a3e7a97e0968d519fa89)
(b 179
(k 0x2856af71e4e142446a126f8df4fd6a518b528cdf1fd7e89109979da70915518dee3073489c237821cfeff1ec6f1e5426f82d5ee7f43cdf244a71e51a4e946af)
(k 0x454af2244d5daff28c3dd1576a2e89946a138c18a893bd6a224c57f9468490971b8413af71ec8f39caf5a8af39c7f4c49d7f87697c732bcdf1fca38a89d3fced42433524f71bdc6bf)))
(b 103
(b 155
(k 0x1daa70af6d97e2d9c2ff2cc1071145d4e8690af31f286966538790752a4af2ce3ee112c953e5e60f2bf3dc9b9c2b32a4a13b4857f9fc425b653911869faa3)
(b 113
(k 0x1c24f2447921c2fcb53389336d2f3848d3ac234f270afcfeff274a3)
(k 0x1133bc818f61da67434871c27b7bad4436063d966e9019512b570a1a1c25996a65274857f92a51c8ca907f2fca33a5664291a5083fbb46b24cf33bd093a42fa8d4f15)))
(b 155
(b 87
(b 113
(k 0x25e439da50c3424df2878de7a9ee51b6c3ce1a8b90e24dfe59946e112235909709f20799bce68d444892cd46bf)
(k 0x852c9c26da8c25edb43887a85463592a7690623f4f4bc6149cff70aa41cc6f468e13d4fd3dd013b526a7))
(k 0x4545b19caf13c951e49d2cc515668a93aa3))
(k 0xe1449b6879364e9fe6f897c0c3792651913151ed4e17e81cfd0d5a8205127d8dea31ba8a98a4a9c23f97e4e81473581a3e21b033f65e7d9ea8d4491f40d2f3f5173ecf6a77495e8f)))))⟩,
⟨(b 141
(b 95
(b 97
(k 0xd27536c6d0b1408f23094e36b547d)
(k 0x224aea48fa53a0a409421ae4f348692047d1b4798baec20b03989b66ba5a6aad41e5ae1e8c244835c92811e5032e94208493d574908d731a52d1092796ad725ceaad))
(b 143
(k 0x156db2eca7394b32d49d2447d0fa0fa97449663b906399364a4774e9222749111d174ac25d023c8d244aec49dda43a168b9f52653)
(b 149
(k 0x2765a2e8cebd28c1d489af8fe5193a3e9224993124c7fa495743ca340aacf3)
(k 0x212ab067558ff3d24c2855a4ba0a3f8a2d2467414a72d51d25d570d042d26971d4673e93e518ba35c89174a321c6919d76156ad414672d49327d42ed))))
(b 143
(b 190
(b 146
(k 0x1453fc731fc4994e2328f3952e7f8e6f304a4a72744932b5)
(k 0xa2bed2d07da336f55982ff096b6d5634a32ed05d978dab312d799562e88ca747560b9455d564c8824d87fa7e5e24cbb34849f1e9fc65661b49d1adcb11))
(b 169
(b 97
(k 0x11b3cd1113c730d61b47d1d4a62d24f5451eab22e1131b0758d8d23ecbd0b45d56cd2be95a2e17c572b46944517053349d65eff)
(k 0x12f539128daacd73cd2126407d2bbfd8225f1b27c7fa361f453978ba5755a744790e236751a45d2041747597a3cd755966ad))
(b 134
(k 0x2765e569b46123c691348942c22499559e66691e6b9ca75055b6d11979ca489ae5d)
(b 99
(b 82
(k 0x119a6b040b6ed3e9226ba646ba628f)
(b 178
(k 0x1db2f080d15265a9f51923cb1)
(k 0x10e9d264911a420a8bc64bb3686a6091e2d4bb0b576a64cd23cc10ed4c9e688982933e8b449855a75112ccd7298d266a2e4c91e1fe93464afc44ed9886b0f33b4fa6b912992ec0ce328f3369a45)))
(k 0x24d172d4ff3b41fe9179956399da2648f5acbcad0ed938ea2e83ecfe22157316b9fe9b84cc452735e1616aed3cc91304c316a619db3f13b0b14d5596a619227518281956349226b9765e89)))))
(b 135
(b 181
(k 0x24c5f12e56912849269b1b4b31f449a6222ead80a129ea326b)
(b 156
(k 0x57c9717d8235a74ad2d4c3)
(b 171
(k 0x29301465310a1a49130905f5b9068b893608fafb)
(k 0xad03a8d6bab2c7d84a6215b490ac5f24c7d475f64b841a74ad24d1d1f48f25e32ab01ad3a4495a6d559361019faacfa1317da1286a32ab4b4eb1b))))
(b 129
(b 161
(k 0x284bb13e9d244408da8a8ba4ca947d2d4284a62e8ee60882c3cb51cd56890889f4a635a06528ea29a9d6097697)
(k 0x778c8ea3e8be3ec9722582ab2941d65e5990126d3d4655612e44aaca527d831b48c122a5304be13e9b305f63e966247271cf2f4483b9b49b1f52f110284bf0d919762e8fae5))
(k 0x9f488fa729194ba748f2944e9ae23c891f556489e613e8b8aeab3cce924cd76083fd3aa1444418d63f912978faab112d75e85bbb4ab9fe97a3625aed46d12ab04f2ac8f449968bb5d6adb))))),
(b 111
(b 125
(k 0x8789a84438de953fc854bcb31ece93e4e1)
(b 101
(k 0xb275899ece126481474e90816ca263a9c2a1089c35154b4fd3dcba7c9c2bf)
(b 95
(b 97
(k 0x7180a8e27464d31a4194e14c8a234a54588e6278b65f8cb31)
(k 0x63464a116c36a8cff214730ad8090a448589d4ad216327f843d627522414475588ca5f9ccff98a2c9d08698ef2416024a8631ed332147304f8292a439d662c3))
(k 0x9528c8118c256028c966932248b131435c64b47b30c15aa142847606bf4492aa38097c98a0a8ba5a91889b0c7b16598942a3384734b54986870ab5051edee4cca109937902a309d28d7e7b1ce3277))))
(b 112
(b 95
(b 97
(k 0x25e8d2c5fb1d08ed15fb193844c6ae6cac29ca9a8ac0440dc289a1e4c9eaf707ec3cf2589c2e3)
(k 0x1c67942a2c7b55cb123410a8b3c91a2d4b343e03030794583d4f2d15d4e13d90e8e8c6f705518e1a1548551a1e7e82fc056a4a83ca1455254991a516a1))
(b 83
(k 0x52517414a34348720a91a3a1428b24e86284b524d1596986ed11d2d4de39a2a279d23dc64878963d96a508c6618e6b0893c4ced1db1d23526f7)
(b 167
(k 0xa1076c148e1b4951a4991c479299123d896c745d6930f44cbe8b21e76827a847129a4cb5)
(k 0x13f81a84438de19b3f43e06a3524b5132599124a8202a34b4732d4de47145519165f5086f49bb42fa1eab820a6fa4a142f14c6917d0f458398ec4f5942f33526e3))))
(b 114
(b 101
(k 0x308ea498af154647b13c1271d7e8eb868e26ea3c43e3a81a7e91a56898ea0d29544cae384f6f7)
(b 95
(k 0x2d4434826e89659a269890e9d25487a027b87b94dfa1c7216e828c651320465404e54a890bf4cd3dc7cb8d2d3fe6293)
(k 0xa122c571bc7b38c2b8464ed82ad5134e9c67704561e93bd561768cd09566a4212796942cd76c3d17718fd11d87a7eed394dd2cce3485ee93)))
(b 116
(b 97
(k 0x809bced26ce117e4e8a24a8de21ee340d133f4f270a3c44d3a61a4e329c2f7)
(k 0x3d91ebf1947930417d827ba1c6f03f768be3790e479c223ce15aa644fd0f49e028c9da2027930d82a3036a1c3f10fb0902f73a4f53c9320e969c0c44d033f52b2ebdd7e9b))
(b 104
(k 0x28b011dccd39c9b3dc828c6379c30d08d51b0450d464989e40d2343dee4650f3fd9a898fd43d2344e0aed)
(k 0x17d193050d3b43f47690ef715d1a9b414449da4d876d0cf539d1744c935fa742145b2f817c8d13d36ed385ee86a6a828ca378829d7191a43460af724d1e99))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x2040050900000000000000000000000000000000, 0x40000000000000000000000000000000821a00ca082000000000000000000000000000) ∧
ClosedState 279 (0x80000010040840100002000000000000000000000000000, 0x40000000000000000000000000000020825a00c2080000000000000000000000000000)) ∧
(ClosedState 279 (0x80000040050100000000002000000000000000000000, 0x40000000000000000000000000020820821a00c2082000000000000000000000000000) ∧
ClosedState 279 (0x10040840100002000000000000000000000000000, 0x40000000000000000000000800000021825a10c2080000000000000000000000000000))) ∧
((ClosedState 279 (0x2000040050100800000000000000000000000000000, 0x400000000000000000000000000000208a1a80ca082000000000000000000000000000) ∧
ClosedState 279 (0x80000040040110002000000000000000000000000000, 0x40000000000000000000000000004924825b0cc2080000000000000000000000000000)) ∧
(ClosedState 279 (0x80040040110002000000000000000000000000000, 0x40000000000000000000000040004124825b0cc2080000000000000000000000000000) ∧
ClosedState 279 (0x80000000040050100002000000000000000000000000000, 0x4000000000000000000000000000012c825a00c2080000000000000000000000000000)))) ∧
(((ClosedState 279 (0x400040040114002000000000000000000000000000, 0x40000000000000000000000000000124825b0cc2080000000000000000000000000000) ∧
ClosedState 279 (0x440041100002000000000000000000000000000, 0x40000000000000000000000000000120825a00c2080000000000000000000000000000)) ∧
(ClosedState 279 (0x80040050100000000000000000000000000000000, 0x40000000000000000000000080020028823a00c2082008100000000000000000000000) ∧
ClosedState 279 (0x440040100012000000000000000000000000000, 0x40000000000000000000000000000120825a10c2280000000000000000000000000000))) ∧
((ClosedState 279 (0x140040500002000000000000000000000000000, 0x40000000000000000000000000000124825b00c2080000000000000000000000000000) ∧
ClosedState 279 (0x2040050308000000000000000000000000000000, 0x40000000000000000000000000020000821a00c20a2000000000000000000000000000)) ∧
(ClosedState 279 (0x80000000840050100002000000000000000000000000000, 0x40000000000000000000000000000124825a00c2080000000000000000000000000000) ∧
(ClosedState 279 (0x2840058100000000000000000000000000000000, 0x40000000000000000000000000000000821a08ca082000000000000000000000000000) ∧
ClosedState 279 (0x40040900002000000000000000000000000000, 0x40000000000000000000000000000124825b04c2080000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 113
(b 129
(b 100
(b 179
(k 0xa10675090ed30e52f20aeb2745d1e4df12143da63c93ef70eb44cf6ab)
(k 0xae32bdc9f2027c9ee9d4142acee819ee112ab2d47337acceb12527a422ba8a4f9d68288fbdd034b53d38cdd3acfd45cdef3))
(b 103
(k 0x7f0eb21e1ab12ac3ea8439a343dcf676a744e95689244868de4e892a9a829794279)
(b 94
(k 0x13a790fc8713c76a1e3c9ca7f13a799bc4861e44a3e729e6359c2f710d879d69787e8f9cb05)
(k 0x2e97cab3dc732a434cfe3c8ca798f382a84b321a7c8d72ae0a10f7ac852d4fd274ad23415137ba7420aa14ce1a94a4a7396687))))
(b 154
(b 179
(b 111
(k 0x509127b044c0cde97a6491)
(k 0x3d9fc1227b2265e598f303264398aba4e991356a448f2489fef7072a3e6f3f89669813da6991fc449320927d1546d1d63e7fa2e6f5aa84222991127f1cd172c479378672447f1ee5edf))
(b 165
(k 0x1fe3f111254c9623c8fe4893f130d33da3e14182c7d252cd193793ef7)
(b 116
(k 0x1031e49f2ac2d4de45a423887f934f29308b7c8e690a5e898fa2a90699)
(k 0x80ad481a2e97bfd190df4a4d9819f24ddfe206a14a48d264ff7b9cc036c0d6a399f26f4bc7922d323f9625084d6031f44d25445be20645a65052c6423e52f44dfec5))))
(b 114
(b 79
(k 0x7c95682a02969be3c9fe9d0ff899d67c887a34a1274ab3e66a29cff8185256af728642c508d5a8fe439d61f83ca6c8d21dbe415570d10d485053d94e459234fd2f47d17468ea5093ef3)
(b 103
(k 0x1574136479484f31663c8961ccbc3fcf33661aeb)
(b 91
(k 0x26aeb40d214a4f71eeb30eb3f9ee2a95282a670d)
(k 0x23e5d4bcf93ac1fe1a798d6258e25493a399ee106b51cc7f3647e8d10d1f9169a859a2cf304e99e83217b89a974593ac9b284d93f83dc6686a74a1245567b))))
(b 104
(b 179
(b 79
(k 0x799d46d2745509e55827bcc494cca91556b050369ed331544948d6a53bb4908fe6f9fe399e487)
(k 0x4ebb413f138f8f2539324384e9ec87878b52ac9741156768fe1fc8d1d5b2538f243bac3f9565a91a4f819e0a55ad532538a74cd212450ed3))
(k 0x799ed05099899bd5334c9321c3b526292d31bcf7398f28287fbb5136291379c0c2749e469324398a10e5f499e611681cdcc52aa3cbccfd3fcde8293f21))
(b 94
(b 179
(k 0x269224e9d66c93c27b7c09a6f3dc7b27cf2439b27307b3ac9e515214453d4bced09d1ccba548aa4d21cde6fad415c6f298564387e548f6729ee2a42b1ec3f769b27f)
(k 0x879fca72d41da793666a1be42979cd0525a90a2e0537fa9d2d2265e9fa4ee7026c151662d055a9be4bcfec504cc14de3ca7e448fe6c829eee4d979a6f3))
(k 0x12293225052ac6f06b32a9cf30aa9a8e63c94e4582aa2d351cca74354537a649f))))))
(b 117
(b 190
(b 85
(b 104
(k 0x89c352108f934de4990269a2e82a26e113594a264e8f75161aed)
(k 0x15644902e10f9328374da650f48561a2e41a647b8ed44d1f3dca26ea2e9d0f71661a818278df0d3ad3249a34194511e6714e902b1))
(b 114
k0
(b 92
(b 154
(k 0x1354a39a346d204b30f449214ab11a36a5642a8627f0332a2699)
(k 0x652cc4e827cac831033e46fa4a4e6b994814c936db1444e8476066520449274854cb0ca713a49a0a89a8440c6647db2939422526556c81274e7768268cd330fd0e8d))
(b 78
(k 0x9f9861ca74b3087ada86738ba7c9da6ea260caf940cdd44d8611e6f195c29909989886a64697689970882a1)
(k 0x4d204a502cccb49205263790e0b37c90e5d2058686a74a7113708e1429e6738e24098a4e880b6d0d2149d374e737cd73dcca9901fc66933289e8990aa1)))))
(b 92
(b 204
(b 174
(k 0x5525a64651bc7b21c4190a368aac50476027b9947d214554cb843d94e49823a4f61acc47516654c9365d14e3687a2a82caf3869bdb20cb4939dda295c28d)
(k 0xde1be267290e73c344062673a1a77839cde997cb6c75a3e1569924df25082e9567b264932847589b0c0dea58f91a036b14de7cc04f73cc6549c79c4c814c936e1))
(b 154
(k 0x2cce549c59942559371f4bd133e449cca2e885514c549d130b2c0e4e97c34f33790299)
(b 129
(k 0x13a872acf924c4adf221b2f3cceb47d2781a64a1)
(k 0x39c7d2711d4394a4d91f0324c44d03769ca6c9d6a13e422d32478e6199564150323d0d2ad133783f2349b23c9d438909f276c0c8744c8f0f96cc0526db))))
(b 104
(k 0x41bbcf71061e6835251986c15011198b9d681b6443e1a75a0610269c3626ed)
(k 0xba3a90246a940df111dcf70ee81588144ba24c4c205de54def0f47d868ba74690e746a268b8ca09f0d3dc7113a86bb5861d51334dc299))))
(b 111
(b 155
(b 129
(k 0x4cbf49d04993aef879fa9540423c6f8f9eee10cd4993a05d49a761e73be48b9027396705)
(b 149
(b 97
(k 0xd94f9c2ff28a5952951494c5d37385b2b38d6a6aeb0139cb2837d1519536024f99a1cc1ce3284a1e6594be4ef)
(k 0xe180a1e889ea7b0ccef3fd094142329d27df2889fe848275ff0f40a0c384f614940c3dfe93a12739de7a894a74994bd1727cff425f273))
(k 0x3e506b11cc93037c7e028b899c04f98ca0a13317465273dc8c96d1147c516027aa2e7fa226f49824e3282be5114dd06e1)))
(b 85
(b 154
(k 0x652cd0d1751308fce4b380a0623edf2ccc346529515ee8281be5a69c7d274bce586c8c465666da2277a26224b12660240a0b3f)
(b 175
(k 0xb2d148684f2cc74a766273850c34892cd4944ce74e67e831134c9124e8b34fdce0ba8543c49eea40a829993e1ac3)
(k 0x98c0c3bd01589b66181ae6e94b0dee106df20677b0ca186c4c8c906514734052909d8ca532d335b67b84a60687bdd86f913a069a85b641ca606759627e849a5a1ce9adb3a51780854a02db20e1ad9)))
(b 92
(b 97
(k 0x2eb9c4a47e478d6899ce7792a7a807e9532a14731ac8f3fc517cb6c25267899f24790ac3206898812cdee8f8b33e6022cd03444214d23a8ba3689301205139f91ee1)
(k 0x37b845b0db0cca11bce74ca2c384654bc950cd133e5321016d8e1869ce89a64de7327c20495175b6509d2818ea830de4ea528686610d82c0d133e49647825a0b13394eb40821a852593d3ec3))
(b 78
(b 197
(k 0x414a126d0324c195324590611fb3bfd114a51949a0adb22640c81a0a6b4c9f22067cc74f740526c3)
(k 0xb34fca1384c525470942868d638513414f940d86992267c8254caf9204ff6d81cdee952451370a0693))
(k 0x96a4e02949be89b841ce52087996032d4d48f514195324890a4ebfccd49a0adb4344d5b686a0a3793a4fa0c059c3e5a952452644c87c14dd4bd02c3)))))
(b 114
(b 85
(b 103
(k 0xca3944cf3079799664d2227ba74102dd3f8d634841bccb3268829e64b2053a3acfc94a42798e6e3)
(k 0x44cf53e4fd415033ac9a906829ee748e611f0308159bdceb3bc6f6fa941ee37bcce66c89e07f869748f9bceb3d5be41827a0cdf0fd8f9ca97a065d25eeb748f723d29274833d59a9b))
(k 0x5091b1d1748107159a5239834d4c812cca6479b61bc532cc432050f3352923d069f))
(b 97
(b 129
(k 0x2153b2d07b8ace6891e47f07ca75039a89fc4d0f485ee7b08fbe602848438f297a761ee3)
(k 0x1fc25a5f459fe3987e478fe28a7ac3cff1ccef424e709d6c8e63c916f9718f6db37c1be023f9be3c8ff081c8cca42a25130f73293e379ec512027fb8d16e1))
(k 0x6f89c7b174a9025f130ac0cda3d916378e64ea642165e4581bd0a991cc792045b22d120fef720c215c241ba46f3da941e64610332a2dc28694e4e8134de891fce33fd091cdb69f)))))),
(b 161
(b 122
(b 204
(k 0x2b95a3da46f91459da865cd4356e36fb4a45ae370509553cad154511b49d05481b581ccd253a1c932745a5a48b52cbb07)
(k 0x398f6c317d312e48a92f47df2379ca88837dbce583a373521e0873d995292f4b12960e7cc84b7a9ea38a2d3d6f4e64614739515213e515978bf8d861ab5153fca3276a1c84232f5414ca50af61efb))
(b 112
(b 176
(k 0x24a2479a7aaeb78da53b850f29e98a5e9e9561475d23672fb07b2d68a449468a94f350368fe862c34f85c844e8f24590e18b43368aa1a46d2247b11685975573f)
(b 104
(k 0x1f7434ecf94cc8917e44cdc44a62a1a664f9a2659fe3e5f74f1458da161ecd122e420f64d5a9bf3f0fb8d9ea1ea7ba7996272a2abafb524bf48c4e8db3f486870f)
(b 185
(k 0x1234d4d121687a5ecb1337aa8a6ba76a18a2d0d2f87bec318de6b90b348da43d0b1ed573f)
(b 77
(k 0x2627b4dc8950cd756ca7a7a988be889321ecfc21e53559be3f9327f946cb10f55a66909fefb)
(k 0x124991fc8727493234a329443912688f68b08b3d9563f943519fe5f1124d8de2f94a11253295163f868ccca53d845aacdf1563f9160fed13da2468a948f3d)))))
(b 102
(b 176
(k 0xbd4a4751cc1ccab28a7c79073289f6f516e8d078bd49f2885a1c8f20ca4146a8c32d56528e63a91a7b121cd9eaa5ac68592142e7e789741767e97a3e4687fd0c61484737894ec5)
(b 86
(k 0x242bf2c4f118a909e23dc543d63e073a7afd1f85a0aa1b444c9eaa189b4861e50cbf8dbec1d42bafb55cee1e7ca96cb14f85a0a10224dcd1f2651953e76144734846d1e58b3f)
(b 104
(k 0x87aacfb3da0a689ff4324685a1ee513f7da1e2aafb455e244a6f1b14f5f9f6788fb87bd4d7)
(b 185
(k 0x10b9f9a27332cfb0ca448e63d8d642d111ee7eab)
(k 0x4968996771ec234abb4a24235125f10f6b93f3c6363ecf17a839aac6f1fc7b2948f3d11a65932988f6ae9562ad1b7895746d734454335d059f9ea0a6ab484ff28df66b)))))
(b 132
(k 0x46c2c951e29788f3d3d43d61e65c644fd3278b1c448ea3c4751752a658f27a844ad4873d4bd28d1b07)
(b 169
k0
(b 117
(b 92
(k 0x48450e1e7aa168f9f53707ce2e3e9f9ae9ba848fa167aa6aad9f2c709f926b63e4f59ba87190663d8d24edf29fa529b8b4832269ec692c48d859eb4f11b515294ddc29a962619ea9091b07)
(b 82
(k 0x4ac8d0732c46a0e588be21e8d6594c4c942468fab911f4693e4ed0f509327897e7b)
(b 202
(k 0x99234cb2a4132bf689164690f659f41f291a7e0c934f64c996a1)
(b 212
(k 0xd265a547f22c7b2fc5fa84b90fa369ea990e5308d20e6a31ed428d)
(k 0xa132d231ed0711b78a7e249213c4bd42ccb3497e1f283a3e6929cf12fcf51eec68793413e532e67291845c1cb92a47b4697e23eb943d4261)))))
(k 0x46c8c731ec20e5d1d5628c98a3d9524c942d11214fa0a5098a4cae4bf145838fe7f9be6197a45862ac48b2f4bf2a826a32c50ca7b264a13d4e689)))))))
(b 169
(b 112
(b 111
(b 185
(k 0x4ac4a8d63b9133341ca7045d5e4683a2e9da56ff0abcf5eaa1c3c14d163a8d649902479125bdff2f)
(k 0x75089839422f9074acd6cd1dc508ee35a0240a8c20e771ad810690e12a66958ba6b8d74f531434ea5304f448ee4c83d155013490141d0f374ea8f024a252f3a8d741cba23cbb1ad2b2a8da7b))
(b 141
(k 0x14c14cf24588dda49b3dcaca328aa1a5e9eac2509469fc1c07b448dc574f8a6278bd3e4ff224df19)
(b 146
(k 0x11e748863d93a53d851b4e545069a7a5e9f8aa9593a11f074ac95a0e5f21d43284f2cd)
(k 0x12b50d0d284dd4f5114c45149e368c27f83a9e45530c611b51729ca3c083dcbd3f28c8f4add20799794e7b14d1b0713f8391a998a67fa6d19))))
(b 122
(b 111
(k 0x29deab73e421cd253cbca3073348ea25e9fc1d193fd0f3e45d4493a50902bd)
(k 0x619a46f05339a1ebd4142f4d264a528294f2112f8ba0a3e839cbe56a4a628cbfc20e6129d0e6f9d28c9fe254b73e47b28c29ef9a2a76a188ca249997a7abd39bd41f363398459a47b274a71ce42d7))
(b 132
(k 0x11b114dcac232951ec8926d0d97a36ab0658cbd40e6b71e49d2e5360733051abd30c8b3a50529cb9439460ba891a49b29d5707)
(b 102
(b 166
(k 0x4f46865ef1404bdc1d1948c4bcf27897e4cab34f1fe4bd3d8794343)
(b 176
(k 0x97b5cd12f41e51a628f69b3064f8ea3d8a346a46870c5a18f65bab24ae5eab)
(k 0xfa7fa0a559f32b13b7fa1e82d0c4661e908f68294e4cb5ca7ae678a4621eaba18486c24d9e4993fc28932ab95cbc285ae136b756521235e28289b234f11372f2ae571b)))
(k 0x2549b09b4aeaea1956ff28cbd044d5c879e8de4da42d11614d83cd3d3d68a1a0ea99254bd225572f061cf61e689d2aca727f96e45d2b90a0ad7)))))
(b 153
(b 176
(b 112
(k 0x791d8db512c46b08d1d8aa36a250f112d13fc5d10e14a749e4a74850d32cba6491e0ba791fcb13d51287a6d19023cfd192c4d297836b845d4bca744a1eab)
(k 0x811d4b92248d07d70a9651a0a68ad4c1044a1c9560b2415d367f9a21d2f5234398ae3d8fa979eac14150e2552b3c49b32ca355a742255682a42bb))
(k 0x95ae4ad46d0323670a722e65e4e95aab4149b9e295a4670a0a29e95cbd054650348ce15c95a26cb51fcab32505274ad65bfc25e9d78a9280a468cbd495a0a7aa7a8191f4bc7f4f4ab1dca540e32d1))
(b 173
(b 176
(b 189
(k 0x872f4a32ec8b09d3794a5d90e73)
(k 0x283695755128c5a57a538531cca3a28b4cae2a29f033c5ff5930c96c141feb5a7a5a55a4643a7e3953f5452b29d2356b842ace54fed2274e53fce65a88fd154666a5a394731f4b49ea46d15874b))
(b 171
(k 0x385314dc891039193148ce67aa2f5932c3e4fe1f5967a9726ba2a1697cc54b93852139d245a4d75c9c22432b2d5972911f7c9727092b3864719)
(b 166
(k 0x1514b44ddf281c8d451639a9e22c2f9a7ae715)
(b 156
(k 0x26ef95452d2560bb2793a5aced514445093a909ccf611b1f3e57350d3744cfc4153b5a9f211b632753b95b2c5db12b18b4d64a33852195a6715)
(k 0x91cb44fcf6a8a5a29e6991d5d454549995aa5a863e98e4388caacb57091f7cc452108952d5a1873b55df2828874a54327eb49cc91d8642d7)))))
(b 141
(b 175
(k 0x47d292425198649a2f070dd2b6d2aca4261cac94a2e859ca61a0690cc41435d568ea449ba4ea060892bab4dd2767f19)
(k 0x56cf51135ca5ab24bccb4852d40e528b88bbe55912b286aa734a414b699598e534b692196b73e445cac7ca5f1740e32ff))
(b 129
(b 175
(k 0xa18fb07262d756c1ae0e3d50798a1c4e49e9699a5ea2ac7)
(k 0x4bdeb31444e12b50b46489052ca6874ea7a35a32519c26497619b2f4c51956c1c4a4dd4da326382b6230d39543448abbe52146c95a6e449baa1c46460ad8caac2b61a8cc4596ef))
(b 181
(k 0x13937549485593248725677a4c7b0654698aa1ab23d9ea730e62b8b9469264493e568f93bce1156ad2e49f8c9ea838f6b5)
(k 0x9c9caf943c41e7281a66aec14a1a565ca6281a2e137559cae140e0e1f46f23c6b1b47f2843a916ab65bfcf5039c1cf574873256c1a9641e428b9c244ca4435244bd3b197f946c1))))))))⟩,
⟨(b 141
(b 119
(b 167
(k 0x142c31198f94e4695a4ac6ced09eab646424978fa36f30718c92a6191abd047ab4a129cf39c825e4f515941123f50c7dda27ead8cc342f48b1e53e41d4e3f91e5895661847e1691a4e5fbb52eb3)
(b 152
(k 0x1615151b2f4e53f50d21aed36c8ba3e75a068692ef3)
(k 0xf32aca10eda290a81a765594284ab4eb0bd49dea7e824e973eacc6541ca176a127c9d6b508fca542434ab285217a9f28197a23ea1405d65989fa52a108fa5cfa83acd3329ddad3)))
(b 123
(k 0x832c53d34d0744cdd25d0311e132b5419e6948fe4bc34c30eb2adba69903569664b85fbd4dd5aa271921a4693f484b551423eb147c35351665a93a5f8ea5693e978c89d2ac531acad254b127d86f7)
(b 111
(b 179
(k 0x47d0769942f5394fd1195f9fad944cdf3741425f94c8f9c811d34536f84eea2533e52737c42e7e729f2939de322f9b6f7)
(k 0x10658a2f0140ca125c2757ee330c1ad665093f25c9d4d48f5157e2365725c9d61bdc8ca3e9495a7c89d6c9ca89a12599ba27ac3274b329a8f966df505eedb))
(k 0x1664f9191a4851acbf2852ef706b364a1514b30a894e327693aa2a5c40850632534b89e338fe43951478bf0d7bad4a3))))
(b 129
(b 167
(b 111
(b 197
(k 0x25c4bc34a2a1e9fa5685b8cb531c42d3a7597e27481224972fe1acd)
(k 0xd6973341fb4994a3e86a7213f69c7d1343d0709f95da70d38dbf510a657c442751bb38699124ec6e3e2248f274975988fd3523097859a73f41d110d7c6ca61adb))
(b 131
(k 0xa12c49d2f4b325c6b34ca913f4e88fb34752261687a424fda675abc04f76a04655092e59881434f34c9652249943d1f4653ab5)
(b 161
(k 0xa8c34b51239e902238f32d5512a4ad869ce9f046d461a4892a59adc2330d1ad6a246f339d5a8f8eb5ba4e13f86a4f0b2fd6697)
(k 0x23c096ad5997e5aa5cb12bc9f2f4b709d4796e66a1a6f96a4fce44e96657a1a33952569165a8ad4f97c13a5725d9b11))))
(b 142
(k 0x21aaf12f44d6a8191e51a0ef327d193d4bd2dcfd05096e852b49f869463591e54ba416f1f98a0e05786a628f93aab514a9749f2709e6db05aa5ef36381429927ad49f3a416b1f50adc7f25e1aed)
(b 117
(k 0x23e32e70eb2861a4e881a845d899cec73f48727cb7334279325793a4393e5b92e798286276522caf49c4c90a2691289acceb39c9390a85a3e50a758eed)
(b 112
(k 0xbd2de62238be35ba4435d21d2b339c5d5596edb2bcf304bcc51328497c350966859a5d6e4f9ceed08dc2d42a497a6f94549c9d4250f37c9728556e3)
(k 0x42adca127ceb2fc739d2ab15e7399a8693f335da8792e6f887aaccd27caf84a74bd)))))
(b 149
(b 119
(b 142
(k 0x76d5d424691e53ca412ee950c6ca310e4a95a4fa423b54605b8fbb4a33dd2e29d56b3)
(b 152
(k 0x42c76a167ba128dacce52ac10f41539464b956e723c1db1353a5e9e92ef3)
(k 0x42d1b534bf21cab29a42956b31091c4958d896aad2142652799660759692ef33350f49d0976bdce709fcb52f7691e71a1225dce4388b25c852ad66ad)))
(b 131
(k 0x21651a74571d428de640b642b90a7993a479168593e09781ba54523c9d22cf327da6b30e537531515294653a1d28315cf94a52d454b31ada623ce91948146c9d28db2ab)
(b 135
(b 111
(k 0x5fb9c40a5e80b756d49d31424f92b4f536412eb32750d6f886c2c9d57a624353f47c232cc5f2be52f7)
(k 0x3b566dd44c1dd3a56c2405740a170359a123ba264f49d0e259c34775697ea3364f710d15dda338ee72a121fc8d2cd5a0dee73b50b4e84e99c574b5290fea0c35ee2525f3e5b2af))
(k 0x2750d0439575794a9a22d218d885a836941e1af7047d4f0b4fd454cd215341deee5689a89cbcbef3))))
(b 153
(k 0x1ba56bb42cdbb0d049d7f515051f7baac485ee6e82bbacf78695a70abc5167a80a365f84ad2eb3043dc5215fc6dee898e92fd2173846abd273dce741d2f44e1aa5)
(b 117
(b 147
(b 185
(k 0x287030dd4097a4e8adcad1f4bd0746c469426e8ea4ea765492f3f86bad013f43e5274c84d6634142e3e12f0b2046f0a17592eadc367e49d1f485035151b09a2f481435128993b3f5357ef7)
(b 170
k0
(b 167
(k 0x9ac2cbef3242868c69a9ba589c33909788a022f91e3595f29)
(k 0x4c4988516caa8a525ea0d3175c351312989ac220d21988284eeac98e5ea0c8f4c4a32823ba72af86bcc47a1a27ea117de657956539bb01))))
(b 135
(b 161
(b 179
(k 0x10342c40e4685b750743d331d68fa46738af97a173b09fafed2889c299a164ccbf50c4c125424ea5e469028187b9424cd9d1f41e1606a813857f27)
(b 174
(k 0x1427739c87534c729498932379165695e5393e5b851ac69a594b72fd4ab3)
(k 0x7737a16b34a41dca322d6694942b72345993a7ba7aaea5273893a05133dc1dd429e9eea494a9d07789b9e7ebf0a14a502e1)))
(k 0x2470d4042956e86ce53117a2648d2761a59a025babcbf0a65796f2929257a9a508a6acce75b9c309))
(b 161
(b 179
(k 0x214de992a49d0f74e902b10de2d90a7b9d669a34b725a94aa29710f80a9a217013acd39fa0e049339bc9d57869cb4266498face565195867e83d149ea1)
(k 0x14572a7442d3a4bacceb11350a6a51adc42e4e89a7696a0e69a3e0df133dd0b2156675b84e70571953258942448529bce12c4939a6972dd6703))
(k 0x23e98c84dd44c8f9424cc5c8fa265b9066992ee11316ea46a1a5e69a3e2649728627031455253115a722854925cc651899274758de69a855f0d))))
(b 113
(b 147
(k 0x11b055afca1718e1237212c5297bc04eb2743ae1a14e90ce5ee6ba068f89aa433126a90bdc40ca1859ee758b0ddd794c65f0d2f88bc7ce13dc25e9127a1675a7e99c340725b8f9ae7bc858ef3)
(b 135
(k 0x11265275212cca52f50d1c29493a5997a23f412347f2759762413b4b8f870a26564cbae1b111074e96e166dd4a60670885c4d1f16d03444eb09d5891add0a0d463ea5a7694a469ca4ef74be1aed)
(k 0xa52acdd274242bf7bc4416eab7b859c0c8b4d515385da226b140c9d2850b3ac266065197a5993ad308fb853f2796e20f4134d3f9097af779b1d09)))
(b 161
(b 135
(k 0x1d285598b63c91a509c2a52b48987ba5ca559942b716624e8990ab339d4a2c4217274ed238196e89acc8d6e874a1ab14e881cf4a1425074c55aa3)
(k 0x2952e7bacd294e4f3097599ce79adc16657294b16e84b93cb76993aa3))
(k 0x56c2cbf11f74b4c262d34ec897493ac71ba56a0e63b3513088ba4ab5e9625f99ad939c0972ccd6dd34ca92249d63bcd09)))))))),
(b 122
(b 197
(b 156
(k 0x4440ea2ecd60e7ca1f5f3fcef079cd6563be3687aa641e22ad107959e64baa6779db2904866b1f80a1f3b0e6a0a02949867fa2274bd447de60c387d0d4b86a76484f5a99ff05)
(b 112
(k 0xa73b8fe4b9462e85d1dc9744902d70977f912348da1b5463f84d1847553a1c4052e74a1a889de4adfe87829e37454bc6905f86a72aec3ce916f91a868da5697bfdf6ab)
(b 189
(k 0x574d27fbed050a2a1c977d851bedde9694a869e67f83bbcc9721e0ad72027d9fe2f87b77ae2ed)
(b 200
(k 0x1f2bf1d4954bc7a9e62e8e68ca22a72041ff291ce027984d557013cdea89)
(b 222
(b 161
(k 0x23ef548d0711934c0d1108753828e8a87349027f97e2fd2e2d)
(k 0x12efb4343ee0e80a227cb5c809127ca22539023a8ba97b1c7c81cdf33531de67487ca5d0d4e5177da22f51f65b9ea7ca22ff02ea9c811a6024347330c973a497a76ff1edf687))
(k 0x7da0a772949744477a5e5192eab05392ef351a02878adc3ca782b1c4154e87a52779d21d2a743df688a1c1572f779ea82894bcc30d130525d116394a3989cc04e9454ef4150e43))))))
(b 207
(b 169
(b 161
(k 0x2027fa329eaaca31216194e279fe56946870ad889123a932499462fa5c2248724dea568398fd192b81ce47694649328cd2bd)
(b 111
(b 112
(k 0x23d075855550ca31ed3d11e3d9070d1af010ee418f64790246c9da7b0f3e51319)
(k 0x8f1ed1903a8bb07979f28cd8d0128c22f2b9eac277a828da223d93d8c9460f7415a49f16f1928e1a8090c4bca68c8f6518f540487c6512bd))
(b 146
(k 0x7321cc34bc8bc84f92b42655a43a4297121348da3e9323992ea3)
(k 0x4a58f45c979463e4b71dcff5e4298f697946bd39bd5212b42f61a4350f7f94690a368893f43cad484a325e94a4256a7e89034cf6c690a9e0e87))))
(b 161
(k 0x29296c453b4bd1b4551f4a507101394f98fa5e88a36294ad25c7383cd448cb934834a8c7b264ef25c5a0ae991a5115ec0c146879493e0e69f4ba2a529de2947d21ca117c693bcf721)
(b 173
(k 0x732ad4121d2931c1edf3110439a4f96b95688ae4f504edeaf99aa22a5a427fc5448529a1a827a8f545d1f4aeb288845e73354ae9707)
(b 91
k0
(b 181
(k 0x1ac47e465ca1a9f912f941c3961a819568ba425ea5486956ad)
(k 0x1bea0bfce94d50d3e5213bc436465d5196b87ac55ca147194358e9c88ba57297f9592b51947d3d4bd2145c168ba5192a72a4256ca60ef3))))))
(b 169
(k 0x10d1de95843d661a5ecbc934044665e81a3687bd52109780a1e8ca1a8db5c7c91e5690f2b53d4152f95a4235855d64b71ac6f485052f632ff22a8d97a8ca7a21f29565154bd1b7f8ef3fe42ed)
(b 161
(k 0x17e978dcfc53e33033e5013fd2109ccd52180a7a8da327fc8c4167e9aa027f97a52a4315)
(k 0x9c9cb3f3bd23484ff2e5153a426b157aa0686a0adf1153e66a20a7cae50f25d2320a86a5a7794a4bc85ae1379ac552b728b528d4b454e512f05639593e521454486527cae5ff01)))))
(b 117
(b 197
(b 163
(b 161
(k 0xff8cc8d111ecf10a13da6e8d9219da53034141ad051a49e3e94a1cb5d1a44d264f70b)
(b 185
(k 0xee44be4b74843e6c288b950512b659ae39bfc27aba7fa0ac71fe97886ce55345df2ab)
(k 0x1fe809ca528ae47ce44e55aab089808f6c70a340e2e85a424a60ad10e1949f256a0a448d625f2b2250531e7311)))
(b 175
(k 0x272d13d41f5da88a5abea5647a329712f41d1172c34689ca90a5ab78769dc9723ce542d2d273213ebfca523e87a7e9c91f3e50d43d397299ac7)
(b 171
(k 0x1f270a565b8d61f94b195250121a70a5656856c34e18ca93113b4142cd0d62fe544e12aab2247f1f85f1ac532bca48f)
(b 179
(k 0x73405ea94dd56102fcd546ac9e6c74e43ea5663c4519)
(b 161
(k 0x85a06c714cb295b2d5655d0ad85ade7aa3e1130720e85a32889f4751ed2e2b81ed42735289bc0ce541d1146d8f35)
(k 0x2333541d2d252be91152a722b541968089ae97d46668f64acd4e14452d63c0521))))))
(b 161
(b 175
(k 0x47c52636949f52d29296a72c71694b9fe9c99719)
(k 0x10f96a855d31cd125c50bfc1e30f94832cfb0f96a16344a3175a7a867b25d37909394fd534b55b8cbbc48e06639f232d3f85a3e4b53f53d0b3be3335))
(b 173
(k 0x26a779cc7d2ac5f294973d43be722472d25d5a285417c9453bca525d0d17e42d7056cad565ca42112ab16e7d17ca165bfc3d840a3e7d35d120daa323489918eac7)
(b 185
(k 0x2c3213950f21a97aacc73d495996978659d56e2de72c8c7d2e5c290bfd0316f56dfe9c88956d8e5c9ea47cc74a4571dd6f54c50932448a6bd25da305)
(k 0x68a5a7f9be9acad2909cc5ca0a429498f1f2429ca52106ef2f4c717c77b0cada2a4987051bf0d)))))
(b 91
(b 169
(k 0x1a479224a653c1c771b4ab28a909165583495489184791d4a627e89668d4a928c4e8a3334f22b8aa249567f8c2a128a4b8f6909fe82829c92d725c6d1feab669ac3fd62518551d5568f)
(k 0x94bfc4aca68b9420d2a151c14889563bcab14c2d25395a1aff574e994894bfc974987a9e4691b54701083ca4f524e0288a1a74b0c42d0730c6a11a1e7f84b94cd651a424fc19484ff18542ed))
(b 111
(b 163
(k 0x2569328cd13b4f94bd1b45c514d68b9f295a46889d27fbec3a5f719)
(b 171
(k 0x8194caced126078ee14d1950d1b41ccd4ac3aa3caefb)
(k 0x88c04879d20d71945d0f17c6d14599a1e7b7dcf441d191adf677055405123a8f6479d228b1923d074ace97da5c6187725d1b17ca8a36a9a8a574e5f70d)))
(b 141
(k 0x20a7f4b5153b48ca6aa54442473579a568da428b9f287a224f49546483a2431a3c7582a5c1e47f95a425291eff07f42e568da22ef)
(b 101
(k 0x3fbfc7725d3d3350d3a420f01a29d28a8ee4be1ac320e80a1a03f3f99a4bc05ff2913d434776199a7f92f1109e7f895a0e8ba36f330d213a5114bbec3fd2676a424ba528ba22669d21e6973fdf6ef)
(b 146
(k 0xd6892ba02cd1ec3b516a50ff359427f28c112ff459d2889da3f946771023a87d9ac7b1dca32a820a8b5894c9928cd29707725de6769426683cb34f329c7b28c95a0e974f5f65f)
(k 0xc27fa2cb7142449fca31ac2c4951aca64c9529707fa24fe2326d1ecee4780d5da894b89744483c15294ace91015091e79c3423e52ff111809daef2fb94a5))))))))⟩⟩,
⟨⟨(b 141
(b 112
(b 167
(b 179
(k 0x29a6c6f13cb512c8f21c93a3a95a829c8a9d465a6315387a4e85895a4a3627f3d5460e18d2b49d654f52e7b)
(k 0x25c7110f48d2b6e90eb3a36236e541d0f4aa3d1d3b4455bae7039a54ce429562b82ba151e0c68522c8f1c52eb3))
(b 111
(k 0x47a7a8a8f6a990edd08596b9c215ce4590f1d01ed365721c83a29a60f69723d6a4a83d95c8784814d0e6326e3b0d)
(b 104
(k 0x4b9da298931d414ff3cc8f033c750e5a90a8484bc9cb5424f70d)
(k 0x1b4791ecb12d48920c0e2632b8f6970b52ea3c45a2a4b8f64391f03015d2e439060ae83479172d13d479e673c0dba21b2d84831acc8b21e3a85))))
(b 167
(b 85
(b 179
(k 0xdd49c2ae9a919a69ca5775154b523693a16139a687a47490a193a5691c1c938c21c8ae6988dc3c0daa1bcc9cea97)
(b 116
(k 0x2ba9c671dc8522c4b54e950d34b61e9f830d26468ca268da4e97)
(k 0x14edd4652348527184b5224a6a0a4a9a620b7915e7a14f0b43d0541e5a0bf93a26879d4612d4d34bd1448d4e50a064ba26e7075304871349750875538e21cd2b1b)))
(k 0x26e1aab12e428ae5398c8b0635a8ee434574b85099c0dcd6a72d497479168d1219ea2a9692a0d7051cc9b30495a2896a9ca144dce0eaa129e3625cab2d4a70a129cc64bcb49b2461a87))
(b 117
(k 0x435371d25c8f12e50834a9c3964ea12c61a429467b06ea14753ad4e449624ba1c3751e2b8ca404fd8daa626cfd304ff7388394e691dc8f25ca320a69a861a8d)
(b 142
(k 0xbf7a92ea115c7e9d71b2ac4b54e50875a9ca18aa4a7fa3c0f7454251d5254e4b91a0f67ad15430d1033b4f6b3)
(b 152
(k 0x6b42aac9523a86a52758e6828d6a7069739e659912518eb4a8ab0ab40cae35accf382884a0aa71a4a32549723e1a7b039caf1d519fe82a1a21a30cb4fd0699689aa4c5ceb43d4e8d)
(k 0x21c53a2a55a7a4a9ec8b1cc632cd05))))))
(b 149
(b 97
(b 171
(k 0xa123cad07694d5a609bae73d4b114229f1d4d55a589c67abcc257312555a6e87992f3157a2638b14215565aa127a82b4f2530d2851c516b3)
(b 195
(k 0x39e3aad194ed374c54c4d3494f746cf323a2ba365796271871a148b1f56679a5c9b112a291e87a364b8b992a8522d66ab17e879a68d836a3cf334834a3d093d51255815dde988be31a14b11f566b5)
(b 183
(k 0x1ee6a79bbc4ce3a8790aa321c49d0a87a5243aac428e71cd1b0bec5369623a8ca559660a136c4cf749cae97)
(b 165
(k 0x22d5a7324a6e836c95294be268dbbd35050d5d1b216ea22673a293622e89d5d034bcd727845c947317c7546d2f1d)
(b 177
(k 0xaea321c13e9aa296513d1d39a52439555151b2cd56e34d477)
(k 0x1293691e8dbbc973dc11e574651704a9ce268ca1f2977aac4b82cced304ae7a859c64d2b52551b8eada5587309534e4eab2451b4c4f74749771d148b))))))
(b 112
(b 111
(k 0x531ec9715c4c50eef0dd3d90e448bae70b13d81568a7b1cce24292a8f11e43815c7a9523ce64588aa5cf6b3)
(b 99
(k 0x25a851cc4b0ee3892d2d50a6b9422991e3998cf30a13990a475156b9ee1c4b52145318caf9695c1b56679850bb5031dc8535e2a989c67b)
(b 93
(k 0x6b9e6e3087849e71d3dc1edc64782cd0a471dcde3dd1d439e72d25a379e6399664391eff)
(k 0x37a9c1de853dcf643a3a1bc7b15c54d4e50a1e2a21dfe7318a4690a438f70aa34cb44b13cff057198e6852851eb5))))
(b 117
(k 0x599129b23c4291ea128cc51bc46ce7194974b44db14c647857a9c6d284de08f50cc49b3b4dd304e52ba344686739d2d46d4e329624b81a65a8526c89304ab23c41cd244a9d6687)
(b 142
(k 0x1564ba844b8449ed568e9cc25c4592e65124a31e46d5094e1465746c6c5097e8a92e968539ed56439167fa3c455825594e4d841ddaa2a2a974249b1eeab3d97eb3)
(b 152
(k 0x15ceeaf2cc95053612673d9164252d43a9c25ab3438961b4f679885a2ab32ba5c378ae819123ba8c1ad660d29129c89082c0d0ab33d92aab)
(k 0x51a84ab18c4167a2530b48d2b41d1b719ec39a1cff14e8a9662cd2e0e6870a759a367b2546f55829c7323e8f074551312a55c9ca9c3c2555645a5aa295e4d92212b2d4bc6ceaf7))))))
(b 129
(b 112
(b 165
(k 0x577192ea140c4b1dc6f0b29cdc693)
(b 116
(k 0x9a7b7b9129b2ac7722c8724c71156338f63b83799c6d174ab1dc977b926951077185318c4538d2e2b8d62066b25d1d1c487499d285)
(b 158
(k 0x7b93a5c2864e7b9d49320e5d033c9c5350a0649a341126b1a64e6ea068ba6697a0e85)
(b 179
(k 0x50c043dcae9b1dc8513115d42429da1d887a5c89395077b8ee968927b)
(k 0x26cef25ce324cb509b2b8f64048c83da55ee50c6cdd7785d0954763687a848512635a368e92aab3749f81a52a4b9ec7124e36f7719cced)))))
(b 97
(b 155
(k 0x252c12ac3dacc8b3cc2ce6280a56559e6dd03b4a562509392ae36738dd41c405572746cfd22d66f7)
(k 0x25efd44c182f75092b1b142e7374f312a55a121ba853dd012ba363dcdd348dd2a2b0a72f746cf6b3))
(b 85
(b 167
(k 0x77a6caf25c950ea1d4971ae7e5a91b434b587a0e72a8446c291ad073b5424aa243392e3696a3e962459564792ab3)
(k 0xab2852d21d0d2bc9b3ccef0ca308d64491a5891e48877acd0d5595e4ab7429e9fa670d3a542d303b50d93a84b377a0ab5))
(k 0x20e4d90a3b8d64795c73184b125caf0359ce5723d4638d5edd039c6d4247b4c0693046d2ba6ddeb508f034a6c6b42912b32bc8d6e877c35a60854bbbc8d4348f2bcb12ad6a87))))
(b 117
k0
(b 159
(k 0x20e7b23662824636752cc8b3d91af728c859ce4592247912628539ce573ccc526d1add)
(k 0x1ec79815e723751546933fc7521ca72ac24d2e3148955bdc29de64b9566281ee169728d66dd14612e6522d21424ff28d424a887a167d2aca325566d3)))))),
(b 141
(b 122
(b 155
(b 170
(k 0x93d0ce529caf224df081819be538ea88cbca1)
(k 0x287273fca2a6223b3f515294c5db0f23284c5ce5142284b525d5650e064c45f43529286766abe443d5699a5eaca2281a1208f72aac931fcab9dc9740e620faab24c1062e771a4a12be76f1))
(b 143
(k 0x9944d03564fb4ed0f4753145cff47c46e2687a7698a3a2372721cff2a71d37bb4f9113769fa869aee5)
(b 119
(k 0x1426f8f23abf41b475508fa4ebc4ad2240892ac25165a9465393a22a8723e87a2c7d8ebb4459ae539fef3)
(k 0x773ecab85a37a5e538eea68fa47a3243d452d4a78692ef1131789fa588fa4ea328e92ee52b414e12475452d493379064092e1123a90233a3b0f25d5a11d27a2c7b24c8325dcaed))))
(b 112
(b 161
(k 0x13b4b4d742c2d5424592e499ae97a16e54f4af40c2f84bcf512419be57830b946915543270890aa40b6d4355a06579262863396e6a9b47b21d430f)
(k 0x20c1ab2b35e62049a3dab2f36caf89bcd1923223cab2861a57b94889be50a168188c9062336c931caa12bc8f7c9aee3))
(b 117
(b 161
(b 104
(k 0xe51dcd52dc33a7c15499378ee3e872ced1349ccebd)
(b 86
(k 0xea89c3ce540c40cba5590e4b97b2723eac8f63b92681c2c43c92af8c22d887408ce27c872a85e94c774b837894e50373dd35ab3b)
(k 0xee8921c5e9564f92e1023da748928cef190893b9063390e4f96edb)))
(b 155
(k 0x932848f36c4b8fea2a76a30ab1d97a5194288927591429da2ea2b7d1d1061d85d3b9423f5bf0909d4191293a3a5193e8482f62e72904a39d9bf19)
(b 164
(k 0xdb2848f07d4e8b147a32509322d12744daa8c96e450a11964e848c35311e50a129ea628c9d4464ee4196e17a8c9b5421d51e4cc5521c9709920b54fb3b)
(k 0x8d570d4649727cbd0d58cbe48f1aa8ca1272bf51f3fd13))))
(b 102
(k 0x156ed0533b926509566fb8c3f6be508fa79adc7188cbe4e536cee4496e3f4e33b5426fc746d96e2127720d1936c9328497789564ecdb285ca0f13b9f4db3fd2724c2f4c2a14bddb13)
(k 0x3bc3d567fbb4f33e415f2f57d2742cab7ea764ae1e23e912adf2e308323de20af4399c3ca3c892adc6768474c5552acdb19c8f0972f573769b64789e53922958dad528e2693)))))
(b 143
(b 161
(b 192
(k 0x8943ca513a528c2c3244226265694abd454246064eb7c358fa0fabd1acad2eca6123132ed3297044c649f36c973486b2646527c9322cdb1dd665d94205da69dc570d6bd2ba4ca5cfab5)
(b 182
(k 0x1fe8b3946b25c89294992449d12d2d4ee79b6c21e895ea5a8a9e61ac299fe8aa5a931ed194b98604594d2f5d5a9f435d2e619fe5290ebb)
(b 187
(k 0xa1c3d1f48cfd42ce546d3f45450b0c22e92a9a86df09fa2cd24c942448508ef0f42cfab5)
(k 0x2951661c3c225039e80bf49a6a530f40d2d46cfa50a326d8934645d1edcab51399187d8f9767886552e3b9f4ad36ca52eca135e1f31))))
(b 156
(k 0x50c04534e4f344cdb2028893a529ae5da0c2856a7f92e6bc6416a5f1b5426b8fa4c5768992ec310129a3a6d87fb6c5aa3c7d2ee621e65348d1532e2693)
(k 0x79c4c44d266f84ebed1d454cb25c7f224b538d192ecdf3ebfc244b525c7f7895a499be7d9e64442965e25d26f346626b309749cad45ce36fa627fa2604ca5e9a9cc4d1f79a3ad7)))
(b 135
(b 156
(k 0x8b50a3256adc6b3a405f50ab4b542df689c042868cc7421df6ad20d0d07d7d906b5508ff21d274342f906b555a220ca8732c831ac2631d4e891b9e265f49b6ca5)
(k 0x9d3c46b97884add0d6fa2211342636e74c527444ad3e5b6ab2942b41764e749cea54ed016f9f66d96a7c9e2b3041bc48b19d6e74849c753102fa85f6418de44c4d0b32ca6c24ad6d94aff))
(b 129
(b 161
(b 107
(k 0x12f438f25f24422dca4890e6d2644c922af1220675da04792cd27245ae26a5c2988e3790f579ce6fa325093289)
(b 123
(k 0xa121c7d0fa892bc97)
(b 111
(k 0x97097378beb538c47424ad21c17d023e92ebb03b3d92e1770f4651339cde43d190b547497298bf3d85a244c61e27849e8ae34b51d80887ab51d6f89d5e49743c43d275ac2c43d124e90e4bab67a6b)
(k 0x5150f2b44f37caf23a9f424b51035d95a97))))
(b 155
(k 0x56c0cdf01dd356a0f6b51f45f4e836da4753f55a05f98a04ad1d44c5ce7ea247d43576ab0974852f5d9093ed4d21e1e939fa8fb5c9d96a569762774d2bcbd50835942ad23c7d42556e5)
(k 0x12725caf08f808be8ca1a224672f55e6f85f2cc2256711454df1114c4915790e6fb5d4ae9)))
(b 149
(b 117
(b 111
(b 155
(k 0x11f48d333c52b276a2a8699c5d0b11e4c93e4486550e132f40448d3a4fa020ca531764ee5)
(k 0x32d1325f31424438be3ba1ae537c91a5e44a368fa4e859ca13b3e9130f21d0b44c154fa44c9d96ed3c44351e4091249906358728d65d438535ce72974ee22edf13c9f1dccefb))
(k 0x112ed47c3945f46df659845c8c8719cfb76adc21c93285311a5452cdfe17c10f439d942a49ddcae3))
(b 171
(k 0xed22c892b45d90caf1fcdf116449c6578433f89d33c2493)
(k 0x12d43a2c93424a30e94395ad7244b337c1d46d22493568a3395310867d916a724d766f8a124c9d2b4b3224df47e12ab07719e5a79a8a6f92d19c8737e1207b968ce8b28e3aed)))
(b 165
k0
(b 153
(k 0x21b2f559665da3e39dda6b9233b0e38b96643a3e035bf48371cbce735d5622e43b8ce709d21c837199dfe5250f48cad32ddb09035bf4b34365e8da32808fd6b8448ce489555f28ddb27)
(k 0x3fced03e94dfe888ff1a51948ddab5294d707d729560ad2256a691f49d295db27))))))))⟩,
⟨(b 177
(b 141
(b 95
(k 0xba8126c4b506909969e8520ad3da4b8cf307545ca15690e7ca428196b0d)
(k 0x10e4dc342b61e2e8891130f29ca64c8449f4a14fbb407e0a338a60ba77264632b49322e835581f48eb5275492b4a120d3e2847921cad0b0b7c8323974fee3))
(b 135
(b 116
(k 0x20cad1ac8f54c7f04543d03978f991a2273a250b)
(k 0x8b93711404e71f4369967391280bfd0d0b74e9128ca1a359c69391b56a0a7c8552241362e6b04eadcd63e91ef1089479063ec3423d9626906112f93e81d68665c5c91224c135b8e5eab))
(b 129
(k 0x40487a02789ce5aa32ab395110a6cbd0f16d3e0d66555a2a36bb42d4fe3b43d1ac14c6b97ad55660a42e3)
(k 0x76a44ff0ed44922659372f1567692244a8c0452956e917188708b8e60f29e5eab2951b26cff3b43e95674a7d3a47871a4f0313f0f3fd1b3e512c1))))
(b 187
(b 112
(b 70
(k 0x4d88cbe566aba0672cb4d109f599a23994a4dc444db7c2d70fada568b8e6819ce7eaac688ea3c912d7)
(b 82
(k 0x669ca76986691ccd11dc19d0e729a247a84df01cd2ec317cce44856112fd464a6248fb479ceab2a27d912739fad7)
(b 190
(k 0x3caec89464a11424d8e66895672a748f2941cacd50dc630dda809b6529aa739b4d7)
(b 178
(k 0x72a74891a4d7)
(k 0x3ba744e9a27935c8f15487a067ea366ba2468a3636cab37e1e7c8e3819426d0ce539423c946156e317c61344794e91e344cd23d121a28bb8ca5404d536ced19c285a26dc3ce7369af6b)))))
(b 184
(k 0x37ca5860bece32d4d53f65e7c976ab2567e96a809aa8c976ff2942d5aa5bb5c2ad36274a1719aa6b829894db434d726d76d1)
(b 103
(k 0xbb274090e4c855c65111a2ed40cd742cdb30cfa2acf913cb721c349566b974a344ad4c11223b87fa44e315d82399ca6886b1dca3344e30253e8ee398d6ed39d569d0d2559366a9c6729ae5b9b6bb)
(b 193
(b 122
(k 0x7eb024bb44b70ed299868c96e6aaac8f3a4d7)
(k 0x142d52dc8f33466c0cd70895b8d647aacdf19a359365b8e53b4d1508b73fd826f85bc3d274bd2b1acf925e5b9da7339c7ea1e7f9da729f3193a5569d))
(k 0x3edcaa112f7d9a27ca4c2dcd57daac7fb04a535c78b7c1f53250976448df52982ed06abe5124399a5b91e51829a4ca325c7da3c49dfa89af868b952f2dd7669)))))
(b 192
(b 112
(b 141
(k 0x4345d9424193e44a16ed1fd2b06d4190216b819b45d42d121b47f1d542e30bb4b9ae2ea5650b548b9463f8ba5cd43879ae22616db06bac5023494214986aad2d25cea8f)
(b 92
(k 0x50d0d2065e81a168d9faab12328cda3a89faac6d2ea3685bb491861bf4e32d4d536ced4446d2ea16b30bad7)
(b 78
(k 0xab869aac320cdf36c7321c14d2eb30ee409aa499064396eed)
(b 82
(k 0xab3b51503561a8f30c83559366d9da88becdf35c2aca1729ae2a8d288b8c1f68f55a22769ae97)
(k 0x4393655a74619da7d9ca06b2ebecbb23d154c4db25d56599ae06a2eaacb335c7f2844d2ec5542dc681)))))
(b 117
(b 141
(k 0x4351e8714c97484f928cd70a347a0a7ca424fb8c438ba7c946db04993e0a88a4294b5414e523489ea69034b53e20c7d2ec871dd3d36e0aed)
(b 92
(k 0x46d0529a86a0a94a626d8de85cbc36df211997aacd64396e518ab404e336cdf3f4bab303e96daa27861a7d0536cbd2990e5b94637d032ac819a4baed01753eed6a946d7)
(k 0x2cc3590e3b90647aac9f3b43ecc3434df2dc8f559ae13247aac7d2ccd76a9b4264c319cfa528ee43946479be97035a6556819be4ea2224ca14448728dca28dae3549f2dc932ac7721ddae3)))
(b 135
k0
(b 107
(k 0xa1304e9354b70aedf41424487889c615d0538d662245757c9f284971024392f05305dac3)
(b 141
(k 0xcaa32749310f21d4221a774148314d124d902284812250f76aac990ab82946348fe8f1da33932518ee4da1a3f91e9704b93e0a90a2e8789723d0e0ff1135cbad5)
(k 0x3b45d44b7c06947cbd5688a42749ae3fb549b3941fa894451b5592e3edca06f44902ab25ddac3))))))
(b 125
k0
(b 197
(b 112
(b 141
(k 0x256e33551b42c2ae5e509aa95a16f910e50855b6d064d9aa4bc5c0d25d8b9f2859420e5859f2ab46cea8f)
(k 0x394ab24cd745c7f444075978aaf92055659a226bb6c973a47984365eab21c9b394ed7c8ab23ce5859ae8d83a8baab8bb5424daa040bf65e7c912ab284ff445f64d8284fe3a91247c6e02cd))
(b 117
(b 184
(k 0xab3551121c1fdc63b91e6a9f24b8e6d1)
(b 175
(k 0x4e5113c481a22949da8ccbc48e2250a16e5)
(k 0x1f71b3e5010a32b88595cfd40cd1979da04cb5557192850d1db03445f34d0e6af9ca91a9a9f9fa85888a175f1d48940e5e355034351142d5f7c9a44799a6a96f29)))
(k 0x10335cdb3fced4849b39429b0397a3676a429b9ca14d44cbdf22bef940d2d35ce582840aacd51fc7908f3c94643a9c29a5e2ed1)))
(b 141
(b 184
(k 0x12d25290817e1e93a4b8d1135c52556798ee6b92e88c342b52e2e83aab4772846947a42d5)
(k 0x3c50d4151111197bf43b5566ac6d2307694d2e479fa3b8ad508868f54d414ed4a42b4a65195d5688c3cd7))
(k 0x1172eaac43d5686a0225dca1570f46d152949748ddac335c88840d0d97a468dbed1140556909ca1f62ec3d212651b395dad5))))))),
(b 141
(b 119
(b 104
(k 0x234a533bb4a340cff41d1339cfd3ec06734a55da738923f8f2ad3cc89)
(k 0x45ab4892d47f1f49112a819ba53922328fa5a85ec9c8b47ca34491a692944b51a5292a25676a928197512770fb28d12439163f922ab))
(b 107
(k 0x21b1f4549f24c40dce4d5daff)
(k 0xccef195245097e9aa42ed0fb6e8375057d9ca739f2849dcad1fe1aab0465ea7dc149b3fce73cc7f3b9262f88909d4ed4f86a5aa49867d9dc3ba4cad0412754f224a66189e49a8a30cfe4fa85dabd)))
(b 135
(b 169
(b 112
(b 149
(k 0x10144441d2a933952b285054bd1335c44c8e479662a48fa1aaa1126f23e1adf)
(k 0x143234ae4a8475595543a6202372f1b4ad427ab94f941d0335cbf0102eaad1245a0e438f22552646846bf50d3a5426badc35cfd2ae32a48c8b7e1a988ab2247940ce52848d586028f))
(b 102
(k 0x829ca909053953f484be89c040bea1828de2e8f24392a89b6d2f03cb9e5e89a2e0f3174690e45deac1)
(b 117
(k 0xabaa8f92847d28ce5204872fc042260a899ae939ea72b6c4c50d7cab250a426b84c9425789a3c1f54e3495649966114ab284c53948d1a4839faf543512b7)
(k 0x12284a8659b9cfd050c4cd2469127a9fa35b0417d09499ea72b6d194c48f4050d))))
(b 168
k0
(b 159
(b 176
(k 0xb74f50d14f2cc953c8f54490254942a54c4db052a1adf444f25e8449ac4f5172948a2b8be79254f5609429d0d26ba224c4a34250d5e5b62551911e4ab6c4d1123ca94ad89f9a489a5c35bead)
(k 0xb9ab5b7033f415ab329d1f4be066094a0ad6da3260b749d294f56f9fa97424819ea23e738d7091fa9ea1a7ab04436068f9ea9bb6c8fa684355a8cc0d1f9f8c136d2f47d2943519444ff4166289))
(b 170
k0
(b 153
(k 0x9fa5ca508952c151342491a4e8b8a59fa270113a52c1c29f3d80a32568952253d17d5b47db60f2a53048936c5991290a2e4794a4aab60ef5)
(k 0x2631317d154050d445050a17fa0e82a1a349ae599ba6084bacc5352741d6a8981b9c43416f1f8ca6e8924d09a6856cdd0543d2753c5acf54b9182ccda4aa96ad274894160ef5))))))
(b 149
(b 119
(b 92
(b 105
(k 0x7a942498eec70ae318eeed3a48192629d4f3ed0748e12064bf5a9d25f04f859f67aa0273)
(k 0x24c73284e929c8f3043cc6908cba39942424ed6091e7f049974ee8487e478aba072347cbf23dfe8b09a398467f9da438f51a4873b47e2491e08b59b152641c4f4c51f415033148f3b942b5))
(b 117
(k 0x92599b48f194bf0ba47a9c39662838da8d0be468fa22c7f23c8d2b4daa1)
(b 112
(k 0x1da8d2e9fc8f2541e4ee508d229c791a4490d73c94e5d2f8ff1dcb33691e8b)
(k 0x194e6911f4bf2cc95234790134e66d3ed421cc7d2448d2fa8c3d4fb41e1241c6d7fa2c207092cc9514e818e64992b153fcbe1ca8d43cff40cb336881a4479234ff1b49522df6dd))))
(b 112
k0
(b 169
k0
(b 131
(k 0x81a8c9a892c482a127f926dd02b25cee9d08fd6546729ce0895197ca1799fe12f1f41ce74b5093fc84bcc28512e5828a69dd35044a64d29e889509bc4d4ee53883cd5235097ddab5)
(k 0x3b4142ed44a0e1990eb5375150a34e9ba464a79ce839eaed4bd2ee923c93)))))
(b 153
(k 0x404ed41c8f3d42325d274871ac8f3b60e6e9f6e93cc21df64494a769ba478738ed2acf52347f83a3e9d1f681b750d0f244833a345d254f583a95d2c1)
(b 159
(b 125
(b 102
(k 0x12efb3d44bc3425cf27f946e747cad829e65a6a5ca785a12979fe7d9ceed046cbd212545d448ed234951754e5191715c5f3fc731dc19c8a39a328ba5c7f29c15d2e4494a3b8d62128d2fa7cf307)
(b 152
(k 0x14e51c552f484ff4fc29d1e46946fb3b445c73464f215d4647dda9713d81897914979463ca35fa8ca3e859da89)
(k 0x8689bcf5fa6b835bf4ed8fd34399567a93f0729e2fa3e5f8469e52e41d1130d21424838fe39942ed44a94fb)))
(k 0x7ebec285fa6ba0e39cc43f48941cee4f9075291f190ab3693a4794a13e5328d052ac8f44c340fb3f394fd17512369ea7d88fd160eed))
(b 111
k0
(b 161
(b 131
(b 97
(k 0x20237ad4aac55292348b0f25a8a1174532345145a2a22c7d1e41b5423ca249123546b7)
(b 104
(k 0x458deb528d3115ca51351bd055a93e0eeb53156e8930d15)
(k 0xbd1444f8de891b51523e1165f23417cfa975a8d608d86c7c654850723e5b8be459bb3f44a2a69044a9d6a4a91a5892e4e837ad5152c48d27d8677)))
(k 0x1320d7153ec770a127a0e6d03c9fd824ca5d3a28507444fb25d5a2354a414691747728c27d3ac126452a8512bd))
(k 0x146b725cc34451545c2849947cda0fa992052e46ad5090a191a2a9d11f44e7e4e93130dae84a226e82363e88ad49f2dc0bea35aa861a3b89edbcf944d2f4244f5055aa2697c7e0689))))))))⟩⟩⟩,
⟨⟨⟨(b 143
(b 197
(b 112
(k 0x10e479426925e879562e8fe30a044b9ae4991e7901ec9d0f558fe4b813e4e878baab1fc972a8f289)
(b 156
(k 0xfb051e5112763b9269d10f3e4caa1)
(b 200
(k 0x79c0cef4650d43c3994e5090eb7051558c23c92e479621748723a731ed12f9)
(b 211
(k 0x13a771ac7f1f4e32042d4d63f8ee8929425da2358fe0b635a5d0f29cb53e879a5cbe1f277294ed3cce6990462f9da284e63490e10d2f30c87559ec9790e55a3e1f6499f4a121df28f)
(k 0x1433bbe4b729413ca6308e68707b7191e5290d30d45454e94390c4763e7d8f221aff21b0349d1747d1597a220973ea6479174870e6a12ac2a88a2ea25f363)))))
(b 192
(b 92
(b 70
(k 0x691fc5b35c3b8d26bad4872748aa227d9da1f67b5bd2d8c8e34de02ab)
(k 0x25dda7d23c4f2b48b414871013ed567496a3bd054a511464fb6894cb7069185a20b67d0dc775a93a0d2b73990e1f4350ad718ae359f243954ed1c67d8d6768f5567b))
(k 0x1fc772e8fa1945f1f4c29d1a43ec87328e62a8d2a125cad10e7ea029b88b2acdf25c4d568c32d45d344ab1c66892f7f12d3d92e8b76a044b8fab18399964699))
(b 187
(b 141
(b 100
(k 0x1fd053b4050b45f03776a3e278ba44a0a869bd17)
(k 0x1a4870e643a750f2b4811f48ca3e9ba25170de3b9029b90e72839916b727487204695095a0f4b51fc9d1cc614dc79449ec9306924d4e3295a4092f47d374e8278e66f4dd1253))
(k 0x3d9f44f1fc871ccab23c25aed5a9866fa066da1a7fc8c0e69d3d9563f92647913151561cd2d404ed5aaa22332f3e53745cad61a222932f3b5be74b8c3b61e97a2a7f87ca5e2d0ba34ab556749befb))
(b 207
(b 112
(k 0x12eb12ac5d1fc612840bb0f0f47f558d25892e8905d6b8d24990e79)
(b 168
(k 0x1741ed568f91f4dd2388a743b92e990f3434be50d1f4de229ea241ccca4790e4c8aaa1)
(k 0x1174dc7da1cdf1ac1cd423e8f2174e543d3a13a3f8f25d44adc225638fa8681a7691a228dbb48a9fe23ef37ea7a6d879a0cc3868a6c0d157683c90d0346d1545df72f)))
(b 168
(k 0x14499284610459b8a23093a1feab2ea243fe3e869c67da2a7d)
(k 0xe30898c9b68890e0ba56b44fb9e8bcb44e3828a9c65294b4ad455db0f59c3fd6eb38ff59e0a4b9da8ac7c4a5c68d8db2252d25e328fa068a81751e4e932d18689edbd1b2b221c35f72f))))))
(b 141
(b 119
(b 92
(k 0x1745263a6fa0afd4c42ae3a43bb47ea2a7ca6e8c86f8ec6387b8c4dd42558ba96a66a782a9ec7740ca1878a14ed1d8f8d30d)
(b 102
(k 0x1e4df144509b67da1a651be7fa92869c679a3a5d)
(k 0x4344391e6f88a4bc4547c3d91643a2e3b91e5d13483348f147d1d0f62ec34e33e843daf0d3b4e347d1d32a9c398aa78a2e8f84c51e3dc34db38c873b51f1372f831868768f9fccaa1)))
(b 155
(b 95
(k 0x1132721e8aa0a5f115a4bf44d63277a0a94c3434942448fa3b90e3c90f415159d8a32b47981a5b31)
(b 87
(k 0x274a15242908c7d225194c443d126fa223e8ecfd11d155462e8f2829dc475b6b0a8a8a9e62f2432b51d4dd3b9489ad15114340f55b1da48ac974ad30c4f6228ea0a8a9dea39897caf)
(b 111
(k 0x8114253a1cad24ca3206a7a6e4c61e7c8b689)
(k 0x28a793b48911d3786337c931f66a3b97c0ef21224f949c7da19863d9cb050a2c5c9a7687691c3b8aa1a98893934f14f4fd435318284ba3aef44476927151dc8ba1e999fe3094e4bca4be87))))
(b 111
(b 179
(k 0x879748f284a70ba348cead14544a3a4e8d2a30fba296ab6a3a266e513cc34b663050312b8ca45a12ed)
(k 0x47cc4448d2338fa8e902ed032bc51e145a6c7d555645f4b5091062f8ce3bcc5b60ca9d1a4a12248110287ab5db05))
(k 0x205265f4349b12d78a925261a6ba3cdb))))
(b 129
(b 155
(b 111
(k 0x2625f3b542249947d2c4692b4478ba8690e49dda81)
(k 0xff2f1a43e505a69f4973b4414fe408f23e93a4b97c3f9429095a1dc994b92673030a74ee3ea065682f9dd01454e9408d221e651fc734554287))
(k 0xf68a94a4bbb425e1a4549749dda7ea02ef10e8a9da569f6e9))
(b 99
k0
(b 149
(b 119
(k 0x19516fb1271e871a8c7b47c8732a8417dc6438ee9d2bc3b9363f946439264e9e4578f64e826a75c6289f4768f684a368ca0251a6e7c85360a7f9763e89)
(k 0xfb1f6408869de939da5d44aaca3262142e53f9264c90228d0ee3))
(k 0xf29b8aa748b2b4af194a11f49d94249b8c4dd5690a028f85bdfa80a6f271e480c7cba89)))))),
(b 131
(b 161
(b 92
(b 196
(k 0x14d1bd552bc534ba7aa16e925a86a167fadc85aac1ed224b94655a1715)
(k 0x5d4ac4c0df033d56a57a2a9083499617270ea46885a45032ac55394ba216b340cdc4685ba44b5242f53950b2acba05580a167a9748daf837bd4552ad331f))
(b 113
(k 0x1051d4858f68292f42cff3c45350574a2b1f484ba49a4447d1342dd20db3b8a9fe17a6d1760a99)
(b 99
(k 0x994ecb52acb32443a56646a9a73)
(k 0x3fca12548d264a34841fe9119d6e06989a55273d4a15ea425a45324467265218a9b4b304ab960a37839a55d20ba8b1cd454fc8e91a9fad56e5583a522b32ae2a7b))))
(b 165
(b 113
(k 0x4bc6559a242224fa28f645d0147cf10a2c449e39a9b132ea445154a8f839d161a8c89120ca51b62699)
(b 92
(k 0x11397a9a729fe7a9748122c691cc51a5e459fe39adc81a9a8ca3694836cbe267aa028285b8bb230e591c163eb5)
(b 85
(k 0x28b1d42d050738e91e47e0aa685fa2c04e94540d2b79191ea693e829d29fa2a3c9424cc4cf1)
(k 0x28a8316a2268fa44992e84fa0d452d48e9cd2a1cd1b231065351f414f598a7e4bd052f4072734891e4191a50ade466d))))
(b 149
(b 171
(k 0x6d1379c97b1545c9319c971cc12aab4986dac93e8291a11b372651723e722dee54de3323)
(k 0x11523e78a7f014c53948d1142d0d40c5589e1568a8f745518863683dd14ab2250b398c244d23097c0cca80a256aef))
(b 163
(k 0x226269bc45153c5214c412f5ba2682a256b19039aac6d9184ac75314e50b0b55bc8cf61452bc6ce93fd214c4f52651301)
(k 0x20a5d1134151f25d5f11504f54850b27e2cce585a76bba8281a2a98853616af4a53129a98d063e1cc972440e6912e942af2362f01)))))
(b 149
(b 123
(b 171
(k 0x1b448d173a91736972a11a46525c5d141898fb2b48191a068d8298da693065e14565aae2e951062e9ca9b9e24bd828ba340e695174554447527c2273976ab29897caf1965e99)
(b 161
(k 0x515317da231b1324ac4c98c2ca2a2285c751f097ae4cb3f89bc0cfba2a3f0d07daae8a96a768e83491d2f15)
(k 0x1153c440932509e221a50933457daacf30be8a9e2434a12360212b8ea54a11694f9570d4c5f6e5)))
(b 119
(b 171
(b 78
(k 0x4aa9af153c2368f2340d3b11b3712246cbc23a732f92a4d91a50c5cad)
(k 0x1170b9468fb1752226e5d4495e22e652849520ddc23afb78a2a91a2e57a165a92644d8445d7257895a36f14bdf70906b489263991e3f90e1372ecbc7541512ab))
(b 163
(k 0x21659ce52d454871b4912a21f6b596a4642cfb9ca2aab3ccdf)
(b 187
(k 0x3cc3c5f68fa06b340444e729fa9a829e29884ac6c4692b2b7da2ae5216a6a1242572ada62236b57d87f28e2aed)
(k 0x534e53c4f32724d966729dafb0872d5237288b1dc89534672bc37cfe8496a93a1ddb05))))
(b 183
k0
(b 111
(b 171
(b 125
(k 0x97a2319515493b5394250b246509124b902438ff410e635a8a4bc8984a174d05167a899790e4bd3efb)
(k 0x41c5cef11284d350b41446e5e8582ea54a11d62e82b2c5c9322e91259839d35171b52b2310d9e93e729e2fb))
(k 0x255caa6a525154d4f5299795a9dbec3ba027da47053c4889134452345c49df70da2a168c90d4e529464f150d0145c1a4534494e4c91e4092b1b4156aef))
(k 0x7db94c121c7f1cc892e4912bd1704a9bd2e47820a6976a5c554e4735a922ef)))))
(b 153
(b 119
(b 161
(k 0x1430945484a1ab2a823d69b1941419e3ea08918295aaf)
(k 0x122fb07d9765e4a9e68fa02b30a09f691284b378a3e44a5e77bd4e941408a834354d235199795a94a0aa39ea8081160289a4487122bbc34938b85d05d2bd224a94259d0446a568990d8dbede2ff))
(k 0x1da43c14ef25cf123c23dfe749667aa027db04b5))
(b 129
(b 95
k0
(b 161
(k 0x2bd1d12e25c952267a2f9195297a2455f05055a5ca62394a2fa0a8a87d8be970fb96a1689aac7f24f054249cc54d613f4ba1684a4e9caad1548632ef0bd4667a534fb358912655ee9)
(k 0x16160bc53705f569ea59846dca8ba466b55a2260c04414a580a2a4f9823bc643954a7da2ee9)))
(k 0x3d49b394ab15b7aab2971fe5990684ae42253eaf29a598957292e57c04fb0814b94e3a9f6469365292a119328ea972948d2f4d63ed422855eed)))))⟩,
⟨(b 85
(b 204
(b 129
(b 167
(b 111
(k 0x6fcd52b49d614b54912d6da1b390d37ca3682ca42ce26569827c9bb112165b95a70902899a66fa1f19)
(b 119
(k 0x44d26951d46d1fccd2150f2d48d0b19099a4295324c8542d6687a6c1cd2669a16a1)
(k 0x121464ad444b111b4349d06d378bab339c8166a3254a6ca103ba85da35841274b32349304eaa61a598e2994a58eb53042cdf2909264291a4a93256af43495a4c8b52b4e24e8f20e6b11e49da59ce9f)))
(b 152
(k 0x8c96f1311388840b6d56429be1e5d70d09d31d6a5193e2755a5e851b1c5724d661e485126954348d5b95221adb464811ad570f)
(b 182
(k 0x2844acdb2861aad1ac812a4b3059936225098221adb2cd1955a743cd215b9566fa8a6698296a229308899a55acd3a21a81508155523e9064eb1c711ad32b5)
(k 0x40d0d42ced2846b2dc9346485a767384ea04992a463aac5d1dc7f27c872b4b786ad421f2b5596e9b89d768991fc9f15a879f25aaac9521cc11e4bd14290a1e5aade1ad3))))
(b 117
(b 131
(b 104
(k 0x9d51c049c946409e69096f0d43c434da7993a13b8693d023ac4c266168789aa04754de26ed)
(k 0x85b850a41902b323c2a61a8d1249d0cd4089a388fe5291e46859bdc4935d3a3aac410b0569876c4c757093a99))
(b 135
(k 0x434a7112dc8f1ac16f39af9023589d2ac6f285060a15b90640ce4874454701384235467093290a1a29c813dc6b5893a4ed2713793c2ce713a86c4d42ed)
(k 0xab28452a62143053dc932ac8891e29d568314e49ade0214e4ca95431565ba22831c4dd8c840a846929c99275dad9)))
(b 125
(k 0x8990ab70dd2b93a499d2a72a4d30db699ee6e9c25b94a74aacbd)
(b 149
(k 0x15c9d34c9b27c932a427626434a1274b3698d6499beab089bcd623fa1e55842db27344d0f1e5215090a085799cd0f4855a0e2ab484f35987f364ab1d529464ed28d4eb7)
(b 153
(k 0x9b37ab46b4c4ab23c9316255926f7026e1a8795647ac5ba11355a8ab1284993a54a49b1cd3)
(b 161
(k 0x87a26599a68195aa326c42c9b24d4244c931acdd3dc276429b31d62708509b29b2547529c39ab473a4d6ecd)
(k 0x2ad624996f131660d70b2c4711748d569065b9d640b342856e34902559324e94ed90569ae89a6cdd5b851b758e69bccf7)))))))
(b 119
(b 149
(k 0x79a4c9112f39a8c9515651acca110b979ba699ea89a36a7)
(k 0x8514626d036c97a50bcccd3acd324c2b493669b253bb423cf353956234ed23cab1daa13859a529262349322634a84bd23cab63ad426cdd8495616b292cc736697a69926c1))
(b 135
(k 0x206b124c21b2f2acb34d9eedf4041ac59b74d9435621ac5f1dd0d5698ea309344cdd53966c12f413239234a723cad8181dc8359a8c9d24c8f589034850d394815084cbdcc120c40a16ed23dc2b5)
(b 131
(b 117
(k 0x8f70a647f1445b24ca326a8291e24f0d4c9ee8d2741fd464d47f23d035989221aeb728d2b12ac10d93b85327690279a42af913484f74d51b4adcaa1)
(k 0xe91beaf8dd599ca9aa8cd3264a123ca92f4599da6fa94932067c9ba4e9be8996280aacf7))
(k 0x242f721c419e68ca3cab03852f39a9cdf5296a2750328556c124ca3052c05d25a96279af47f)))))
(b 117
(b 124
(k 0x635ba8cab264f70ae8f1dc45e0286a5e81926769f21427524c9989b34499b2226932851e44d0d4650524d567bb6cdf)
(b 149
(k 0x934788f5091a692764691e56cbc8127440ca91950e56acc0fd0e3f849d0519414532855605b6fa1c40c76932851e99)
(k 0xe546b311e3499a136c723ccd4ca343491e24ec723c8d3647f44d324195ae1089a04931fc7720c8f3484fe1ac745cab23cd92f5214ca8435c692851a4989263966b7)))
(b 125
(k 0x1ad1aa323cbd2cc871d49d2fcd3226819d25b94210ed31d46b3dd7eab)
(k 0x1a6db2849b24c8d20cd92fc0aebf31d46498f9375136daac2fd568199a206937698e79af440cad668429a6bf31c8099a935195659897ab4a12fc3cd26a32cdb6b7)))),
(b 143
(b 156
(b 173
(k 0x27eaba7a242431b50e5a9fa5651a23070971b51141cd20db07499061126d2c48f20475454a31ed571320e0da9749952479461fd4331)
(k 0x1d288c1cf50978cbbc4c60a12f318890d7a95689a3a0db135348ec1d150533488b49cc4977fb6c09782c4d276da32a7a36508352a455c4e1607a891b4abc9c2ad131d2853128e0eed))
(b 176
(b 116
(k 0x475567d9869525cdf20479)
(b 111
(b 92
(k 0x1453fdf76f4b4e90eda0a1628b1937df674c9ca7036c9dbeb9a5a1ac69232b996e75564951b4ff1fede13c3d254559f94f1d)
(k 0x24eed0a6b151993823cab27a2926fb4552d404e93fc7fa5a93aae749f21e9620cd36becdf9f93f1d11d7d81aac6fb3a8f6a7))
(b 76
(k 0x6fbec2265aabbb53f11137e82b28877da172713f449d27a88724ca725cf57d9ff31076cb4dfb787d9daa11172d0f543b7e9e21e7f1d)
(k 0x23a8924cff3ec97314225be3ba9ca1049b34974489353aae0f2fb3a53f0a59e476498751854e9fc75276f94287))))
(b 192
(b 166
(k 0x3ec19b1122276c64e3b7a241f6abb7b16a785be32ab4aa640d512628464f6ab53cdabf)
(k 0x2868dbec36df236c9955d2b5fc1b46a2271950d2b3492a4351925c6b37c6d44c6df6ab4149f84bc6d117d855d56752a616ed))
(k 0x14ecb89a2a718f243bfd31262f51f68e8db476228c844a2e91c04db465ea25c951e48908b7fa231d59be4ed))))
(b 135
(b 176
(b 169
(b 197
(k 0xa144425b4f6d91e6929c12eaea4a2257a5ae540c284f24496e53a7e87)
(b 187
(k 0x49d2b7194e6d96f6f0259b5124392a5594e0e35949a5bd0c8ca54cb434d34f034adee686b9425adb43a221125f05bd25c68c91e35a55573f)
(k 0x894645588f04971a546b349420ab9fb8cb743513272bc026a250f43255c65ba1a5395f09)))
(b 153
(k 0x2969b86c748712614f269e49529e3a34a4ef5)
(k 0x2241e52606d558be50dbd5f4494f093d51109bb294a61a5a226225395ee93944a912283154154d98a9e71a1a84855e5281c75ea21649cc54f4241e5268191253c75fedb)))
(b 149
(b 156
(k 0x11d464fb4452b42d053e42332d7ca228e82fc8cbd445152bd0b7fcc425b237da2255a270d)
(k 0x1570d7ca0727036c0e3a93a16959c686a9e11949c9d3d4ad0d4ed112067da9e1c7434b51149cc5f253b3c5be628ca569b89929d1d8ba06ff07d9c74f5fd6793a6e8697ef5))
(b 155
(k 0x50c0992a8d2fb8d891a2e94d0d0b0954cc6d1184aac13288d0e4ef54c4464ab0af1ae828ea57097c94285a22223434c50942c50c9a12b192848f348c246c9df6cf)
(k 0x3fd131be8ba227499e7c9ea7f8226a26793288c9cf57d83a8d21b48f2ad422d95e88bedcb0d))))
(b 129
(b 155
(k 0x43d147f1ad193a44762aa2a42849dc41ce62f9ea43a4c10ebf7aa360891a68a5492a82c9dda2556703044a5cda27f073e52a3a836a5c1b43d4ca550706d8d83d8399e8993a12ab)
(b 161
(k 0x6783c74af03492aab939ca112ab294df8395f051569e87b224fb35899578a2c45032251d2ac44b7e0ee910b3589f465051453ecd6ab4545f93a12ef)
(k 0x4ba2f01294b337c89919405312bca52ce0ee9)))
(b 123
(b 149
(k 0x1de99475073fc839da870ef435ea41dfe8aa2220eb70d45f25d2d4fd15769a422a88a1a7393aac96a627fa2680a7655849cda96a847b444ab4062a0b74a8ef2d28c971cc919f683a863ae5)
(k 0xcf24d113eced0a1264e690a1a8897e578a10969266da7a1669444ab0a136afddb27))
(b 153
(k 0x5fbb51729c892cc0ff89becd2468da5991307)
(k 0xd30301aa4cda3d91a479fcb3053a1e5a719660877d9db2d3ccb38e8e6212fb42d1744c4a8da449671d135fe8b03ee26694a8f62690924c7b36912ab))))))⟩⟩,
⟨⟨(b 181
(b 131
(b 111
(k 0x3bd053e478bb497354e9)
(b 117
(k 0x1a4ed414e3246f33c4933fc97)
(b 114
(k 0xae278d74111551c741ecfb0b25c1e67b3c92e3b4f3448eb2f0895192e799dc9109f578d63d9122f89e66a166a92e5b)
(k 0x1d2973b4f30d649a643c4ba719164b9da12f2f74a16669269d0f3488ba8ea163a4f33fd05354cd45926216ed3cce74550f3e4cd3c49351874cacf11e5534750b24d2eb3))))
(b 143
(b 169
(b 111
(k 0x4644be268ba1e78a7a9512a349323d8eaad15f4fcb389a1e12e57515314e4ff7c9222a31d25c5b5a4e345d3909ed171e95bfe5e6b)
(k 0x1e566ff304ad22c1e4ff3e5213e8d24595a1fe8b1ad667709b7c8f21e5224c92a569134f52342d213e47d24c4f65e93a6698a56919ad6697))
(b 164
(k 0x872e5211cd2f07911d359f5729b2546907d255be49aac1b5323caa62e92a7192e0da972e421dbe4b8ae7938c7184e2e8727d2965e22a7d38d26b3)
(k 0x11374c042262695a5e49a1a4ca3e0f297b8e2eff43d0512f48895a1ab98995a8c966498acb8e2e91bcc9a8d69ea32f9)))
(b 135
(k 0x11b9787d1ad2f858918bbfcdb0e380897bfce557a3a52ba4df097535152c5b686857579fe4994a0d6ab564e524d212c45d2bc7971bc4243092b5c64d93138d1d35bbcf9)
(k 0x7fa5c7f843c553d0fb214ba127683ca7a9a9e2ff3b4fe1ad56e328c42522529da278ee25ee33fd133f89d559460f2b30793e9cb2f244a34bba4b5))))
(b 169
(b 111
(b 143
(b 196
(k 0x59a4c910475366b28c954c97a2188223295c3d5a6d2740d713254654c9d41271c9ad6625665104050f5327d04aeae654fd531f5f289813e3a957887a69)
(k 0x1b61e771cc8b24c91089dbcad95a169986b8b895c750d4554345de215a6d1f49545e1eff))
(k 0xdb2f245173c43a92a49af47d1ca598599ad22c1))
(b 125
(b 116
(k 0x44dbe8f0ff4bc5b748ce6fa443a5126aa8c3a4f23e8da9aa3a8a9ca779c61d26b7fa5ced)
(k 0x22e1d2bd25e5eaf8ba909f27d226b78d50e38ba7c27b173cadc97979f2913c41f53a48bb4246166d9da2c41ad224bc2dd2e5))
(b 153
(k 0x869e32f1dc26d1f133a4a6a7222c8f86922b73bce312f3c9725992a5681129b2bac4992b62625e9b2cc97c3c4ac6b57d23175b96aff)
(k 0x87bfd154ec415266d88acedca0fb457696e4daf48f27cef1393ba2a0d67d2cc8b0793e8d22dd22569322447925d66937fb54e9))))
(b 163
(b 153
(k 0xb376a8655c3c5b9e2ff45c2dd533cc97258224d6b73795538ced36e3b1b)
(k 0x44a42c73544e44e6169fa46cd3a4ff2e4972d4bd38e026384e92a4c9cc42e9278b35652d4ff43e120fa9d25499244e376aac518733a50b4050f46497729365587ccc51525dfe2447d2cc8d225dac1))
(b 175
(b 153
(k 0x1cf2f355124b95e71acc4548947d2258972568fa5a95659a1e57bfc29b492bd6eed)
(b 111
(k 0x1b515264913a44bdfe8c897bc5da49a3ae32e497404cd)
(b 97
(k 0x1e2ff33411572bfcf35b92edb294af4650138c799fe8a97aed21e789fe718ff2f4b576a423595e6a92ec7)
(k 0x3a562c72d4b3484972f4e3354354db7f84bdfe34c2497354db03c9a52a5795746d1a4c8e512c6944922f36390e808ff1a48927ca521caf05b7f84ebc57a8494634837a24692350b38d6ac7245db1f))))
(b 161
(k 0x45416e9390af4af2d4e92ac245266da9aa282456e93274b1515099aa1a8a95674b1c8a9fe3fdc658946529565e8914bc8d1a4b314199abe8ea25d2c1)
(k 0x484c14ad19425ca63b8c47d128aa3a56ab26a93d23e9787f9eca5311218fa6b0112221cb75056517d824995663c25c6ff27639416e3cb8e129aa264bbfd1d4558294a32ab98ee9)))))),
(b 155
(b 180
(b 112
(k 0x2a6f72ad2f28454d2690a5e76a0a50d242e8de97aae829426b)
(b 111
(k 0x6b4a942ef3dc3a9394ea5a4abe40d68523d7e2633f4ad024aa5f05)
(b 107
(k 0xf759486cbced2850509cced217b94212e0a39a5e76afc4c91a4aa5a97949909429312b979ea809da2860a4789cd4d592b705585ee81)
(k 0x909f2829da9d2148b2047ba0a5087ba3c7b9ac3e92a47be526ac9dab1102a3))))
(b 184
(k 0x3c9cd1e348b2358ee932848087cc05219aaca242f53e62a4e60aa5142428be97aca37a428aa0a96ab412aef869f23583f1bc853e4bf8089d264952860aab)
(b 175
(k 0x59b5cab93bf4f917e7ea8255a5f1f)
(k 0xc2937cd5d33132499460754caacb1234a3709db1f097a54ad7e9ea909e68f9db0d1277ba3e3dd2147ca148d3351d4f7a9da97846926a504aaaef68f9124695a732772128df315))))
(b 141
(b 167
(b 107
(b 180
(k 0x855692c99096a35daeb254a491a4ab4c1ae428aa7256a6a96a26931211f91a4a8ce89a5a0991fda5db1d2e6adab224267475314b5da5862681)
(k 0x8f19c93a2686a2a8f9845311d3391e7311d819fa8fa14234d64c91e0ac730466712d26968a721))
(k 0x7ca4c7b22c9543d5320444d3a4a87ea3f2105da392b1349ac407f1d87a06898954f90349cf543d26ad15a82a067ca262b5052561eab))
(k 0x43aac9e9ce77835c75114853d7ea940e69f554f98ea5a89a06284a527e2a14235a7b3f82bb4274a117d0e2cc9d2c4952851e10aad0ad19cfe4cad24b23d4b0d))
(b 183
(b 107
(k 0x404f742ab4a12fc1e50a25a3e12e1e99a3477a061da5344c734061e97a0437a42518aa24d03428932648115ce689)
(b 111
(k 0xe69991e87c346b39d053e4428be708e6899827ca1e1267343d1f010e14291e7c86b44e1ef7)
(k 0x60a1e47a1cbf1bc8511e991cc1adee4ca4c1adda2fa1a60926a301f4a176a1c731dcf7298f649849c84751ac7f11f809ee61101499cd1eb110e868e728444a5f03769261cc9343deead)))
(b 92
(b 111
(k 0x1451e74bf4c70c77394b0520688a8a4289f9ee0af720a2b8e656a4651a8a7c847c150e4282ec4ca33e48f31d2701050a1c9e398f73048f4ccf70d)
(b 107
(k 0x174c6bf2147ba4c8109f27a6698a6aa691e7489aa4e42370564f82b9087aa68c242851c7cf940d132b9540a70d4453e37a022ba665f07eda63a93a72909de819da11e937ba2274a1a73)
(k 0x10ee72fc359822f91ea33dc6f254930ee7b90a7ea1a05d5f93d1e99081a65da509260e69327deead)))
(b 85
(b 105
k0
(b 167
(k 0x4e48b2428993270a4c810814f870c4513498d6b12724f9264e4ee598d6ad0e14c902828d65690a20a89a1e4f4e93eab)
(k 0x13b0d09537531589264c9fa35b1c5f1dcc10829d49d988d613b053849f1ac932058e6090a3baacad)))
(b 190
(k 0x47a6444dee73a0686ab43dd2a4150144d0d4c94256aac0f29f4d54a2073523c9f3cc8786a8a12b0f235032145d2ac6934c729a687a6aad2cdee5f)
(k 0x8723c21cfe99254444937b9463f90e86ab44c84ea3c6b3dc9e5692a49823e26992b4a1304f7399052b48724d0aab)))))))⟩,
⟨(b 112
(b 135
(b 173
(k 0x2cd4f43bd52d5253b29e7ca4e538fb5d4879f966d711b72aea9fa1683a844d52bbaa7f111161f235a648729d2a5991e3ec5d4ad12ab)
(b 169
(b 153
(k 0x6b23c792250d12f9fa428bc1ca1)
(k 0x31cb543134135124392a888e611a631ccbe35a4c3e5073c8ce39a2e35b5c11cc64990e4491eab28408e5a12a2fa0f7508d214988e1e54345dae4785f2552b23d56263174855b3f5428b))
(k 0x1665292adf424c3284c542c85a1e61a5286a7a9094f4dcb31534a94b0f49c50e1f176fbd4e52568691924ca54ac6b6191ef91429ea5e90895975534f48d28612fd)))
(b 95
k0
(b 129
(b 111
(k 0xfd4c9dc871a4b32844652e2e90e1fb173e5233d50f41ce6952a6368ba89)
(k 0x7337a94691fc2648d3589a5988e4a91243b7c37e9a37d153a4e68ca7a4d5153a48b1bd45595da439dc54a627e90e4a94aa1))
(k 0x1427343ca71f25992a4496e22ef555a22528ed295be21b173b52137ce729542d11ac77))))
(b 102
(b 125
(b 189
(k 0x1eae9083bb62a338d6974c4e745c839ea98a2e73a1ca594a1154b88d1a21c978b9ce5f1077a91a808f222e80bed0e88b3445d461199a4b84bbb50e9f)
(b 161
(k 0x12e9f30d0f4b485c550937c0f35b83a3e47cbf4fc9fa9e16b29bee9)
(b 168
(k 0x8790d0b2ac454fe4b9869a9e62255673)
(k 0x156a747d0f1f61fc897a8f279a024fa8ce70cd88a168a9be849e68f9cf4b22e224f551a1e7d883ba4cd27cf210f5fbd50f3d08a3ca2e51a224f98a45de68784a60e8bb34777d90f2f))))
(b 135
(k 0x48415d463c90e94a424698a4abece952d3d05f5f92a8b86fc1e9605f5fb7d012567a37e42f5)
(k 0x1ca871314351f3b52127dea8284124df2bf22e7caaca50ba37a3e3f8ed1da748fe77414935f9521f277414f51326fa1e6b1255650b0c09539aadf2829e676a42c7)))
(b 152
(b 125
(k 0x454e932d3d4749d372251f54cf3445171db0143d2b1174b91a74956fb0e946a2e146634552990835a24a921d1724474a4223a367a114914bc0a7afa5e2344a3656fd)
(k 0x24ced3cc379666f92e0faed21c6b3f8808dd4d4788bbed0155b0c61a1279b1c0f2b1484932ad117eb3505101559ae46926b7))
(b 107
(b 125
(k 0x43a8435a5e1eb273e45d5f9ce912543b4fe7a9f24ba2445cba21d1117ced2251a5093e79)
(k 0xd6839fa8894216ea1809ea1077ac852f6fb343b5267a8ee3f9ce7cb441232104d7a9e526549324492a4694d1cc873a4ed6ba0a0f258c1d0f4052145d2b23dbe41542c3))
(b 92
(b 119
(k 0x1165d28c4ed463c9169329c31d46399fa76a841f26966aac41c8d2ad461993e7c9da4990e2350b404f941ce6c1)
(k 0x2fcc33a45f31c9f06959a4e9ba5ecd06921c8d080a8dfa5766835a8d3e858ee4bc97946fd42d0111f74bb41cc86f93fb04978d222a0e73a4619b4d7c93e9d9ca82a16ab))
(k 0x7c8f94bd7521d01609a26d9fcc712aab484978a12548d4bdfaa78d60767d1ac9517df2cd3b40c67d1e54605f96b1d160f4873b4fe0ca50a448d1e45f2cc9518c8b39956b7)))))),
⟨(b 111
(b 154
(k 0x14f3dd37465273bcfb07349d127fa2a47a8ea7a2e4a4f74563e53bd509095499127b8a1c9c7553cca9595a0937b912569a51e12b1f2658af9)
(b 129
(k 0x44bf42762e7aa46262fb87a3a8f88f7ea8c0a2a6e3940c3d1fac91259a549593a8b9ce1128f2cdfa8acbc45dea7e89d87a12ad1122248f04ea78ea438e647a4d2f94832a25661175fa5e912a5cef9)
(b 149
(b 168
(k 0x7e1da54a949994b13048327cbf1ecad1433a8d64992a8f1174c97e2631544b9c464bf4495ab3)
(k 0x5693a2aab2b66531704ad95558bc04b34dd15444f73fd1f0ea4e92a5190e49a5e0d92cc9c951bc9d7d9ee23c8b24c2892a7356c3c205465993a8f849d5b1948d3351d1747d2af5))
(b 169
(k 0x3d633014251d364ad095ca5b2738854e89d568df1703650327a291e23d5aa78a99bd4d3dcad4e9670f09341932448ea4a96656916f9)
(k 0x5195b013f48308120cf9878165072923e2e62966b14bc205fa0d31724db27b9ce7a86b20c732cc8f7c898a744ebd4b347d0939c479cef93f546bf)))))
(b 125
(k 0x13aed164f739c2863e738de979f64093a0ed51a052987aa439e2e4e9f64a9daa70f92753e6185fbd5094fce73f4fb5194eb3)
(b 105
(k 0xe79d93a88a940f33b2851e076ced42889bb0f4089a1e415d42378ef0f4e8d2b11f643ca14e9c27c9fa2c4a13f51ead0b13ba7e888696da42429fa21f11214773bc9d39cfd5f9f6b3)
(b 107
(k 0xa1081598f73f4c53e5264eac4e711f59942909ce1f2b106548cdc7cb9d26bf09097e93276a65495a21ef73f5019b88aa4dce15af721566c3)
(k 0x1630f3d51f264f92fd012a423ef53ecf73f41d8e64abe56245d1506b87a7509569ce930ff3d5b65fa3e509da7e9067381ce22db5982563e3b942834446b0f53f6a61db213fcd92b6527ca4d629f))))),
k0⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x440040100202000000000000000000000000000, 0x4000000000000000000000000000012082da10c2080000000000000000000000000000) ∧
ClosedState 279 (0x2040050100000000000000000000000000000000, 0x40000000000000000000000000000000821a8aea082000000000000000000000000000)) ∧
(ClosedState 279 (0x40040500002000000000000000000000000000, 0x40000000000000000000000000000125825b00c2290000000000000000000000000000) ∧
ClosedState 279 (0x400040040110002000000000000000000000000000, 0x40000000000000000000000000000124825b0cc6090000000000000000000000000000))) ∧
((ClosedState 279 (0x2040050300000000000000000000000000000000, 0x40000000000000000000000000000000821a88ca082000000000000000000000000000) ∧
ClosedState 279 (0x2000040050100008000000000000000000000000000, 0x400000000000000000000000000000208a1a80ca882000000000000000000000000000)) ∧
(ClosedState 279 (0x10040040900002000000000000000000000000000, 0x4000000000000000000000000000002082fa80c2080000000000000000000000000000) ∧
ClosedState 279 (0x40040500202000000000000000000000000000, 0x40000000000000000000000000000125825b00c2080000000000000000000000000000)))) ∧
(((ClosedState 279 (0x2000048050100020000000000000000000000000000, 0x40000000000000000000000000000020821a00c2082000000000000000000000000000) ∧
ClosedState 279 (0x2000040058100010000000000000000000000000000, 0x400000000000000000000000000000208a1a00c2282000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040050100000000000000000000000000000000, 0x400000000000000000000000000000208a1a80ca88a000000000000000000000000000) ∧
ClosedState 279 (0x2000040058100000000000000000000000000000000, 0x400000000000000000000000000000208a1a00c2292000000000000000000000000000))) ∧
((ClosedState 279 (0x200000040050100002000000000000000000000000000, 0x40000000000000000000000800000125825a00c2080000000000000000000000000000) ∧
ClosedState 279 (0x2000040050108000000000000000000000000000000, 0x400000000000000000000000000000208a1a80c2082000000000000000000000000000)) ∧
(ClosedState 279 (0x10040841100002000000000000000000000000000, 0x40000000000000000000000800000021825a00c2080000000000000000000000000000) ∧
ClosedState 279 (0x10140840100002000000000000000000000000000, 0x40000000000000000000000800000020825a00c2080000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 155
(b 111
(b 177
(b 112
(k 0x1b5171331b2fd113b41b5f30729cb3)
(k 0x24695be428699a6c5d1149c49d425393285c6ced47c29e9b07031599025c8254d62f8ca2392753c7517cfa47d350b4c8254eacd1a50b32d4f2f2468d9da8fa0e3e56342c50d8619a0e8fd365e89))
(b 192
(b 169
(k 0x96cfe0e950694a95a4790635d0ccb1424a912479070d12f4a8691ad1240932479071914520e0e8dace2b49946e865352f86996db3b44f5794a9da8c8eec3)
(k 0xef1513d4ef66c45593e50d30c27e222a32f5051f7ca768ba0656a0a286f9445de1f40ba7d66a24752e483204a12b454e3e44a3a40a6e569e297a55ea65c648ea0aed))
(b 187
(b 129
(k 0xbb19599f4ed1346d204752b42b6ca8ba5441df2809da89)
(k 0x544e6f94b42c6f94aa9ea18449945d1547718c8125567193b51102665e56be42555a53a3e16f4590d3744bd632778a7c6c3a9324791644cbcad02fde52a26a1a35c1df6cd))
(k 0x8dc0682db534c33bd2d434ed07d8d9f295a46fb06d4c9423c51f4dcfa6587d4495b1912d78a2f11))))
(b 131
(b 175
(k 0x8fbe4ed4847ca9a90912859ff313c42a2f58f9e27f9868c91f3e6433b08fd4e324998647e4298a82859da5ea2327)
(b 135
(k 0x7ac7cf12072142cef3fc0d28b23c89a688e9a5ea9d9fe789df191324a9de2f45f78a067fa6311)
(b 181
k0
(b 119
(k 0x8951a8285a9b31514ed4b4ff12aa0942939df1923ea888cbe4a124cf1234f33b68a10176a24635465b1d)
(k 0x203311dd2d14981a42768a6c7c1a5461cd26f921e031d3fc24dde9093b80a0e859fe79ab20eec3514f323e9d913198ea3d55)))))
(b 116
(b 181
k0
(b 149
(k 0x7ac753b13e3f92e4590e4d414ad25e20f1d969968584490e3e08b97cb676690fb42e62808a2bd48b8ea127f95a3fe0a93)
(k 0x13b4bc1477216829f280a0e8c95a7f07a9f48112880bd4c282834be5128f)))
(b 161
(k 0x77206a2a167f24f055942856e88a0a1fd1f2dd0511b97a228fa0a7d9da0e5150b41c0ff5985c345d53e98a7afb2c31111f8697e9ec164ebd)
(b 166
(b 86
(b 192
(k 0x8fc152d5253123ea085fd0c95a69de82c644c5e21a48926505a1bec5363e2f97b11)
(k 0x534bf450fb50912b74151105fa4eee44a9e14d8c926434dd118f9431d17a6da3661a0288a3244a6e2034d4350530d194dc82c863f3b))
(k 0x1f6a124d1f2765ea7ca530c3ecbd4068a7f926778a2c7e3ab7444a2844ad30322d755449f4f53b8c9de7fa1a24e6b225074f622cd19a23d3161a2212a69204ad2fca7225f687))
(k 0x12f81a3f09414f1485110b2dbd4581811669b7b365a86a22fb0d27da626d92681a024187dc6cf942c88a1244a9f2f40d3741d0545c142f98685ec456f36de280a6e8c886a662e65cecfaff))))))
(b 135
(b 169
(b 181
k0
(b 179
(k 0xf99dbfd072767299e47906a11cc5b09d91d167789e118c63d93e04709ca44f3bd1e4ed06ab)
(b 149
(b 195
(k 0x17c839e2ff08b269061166924d2b2fb3c46cd278849e0a56dbd295360e8723208c95c869517c8393a12ab)
(k 0x262932267a90349d2f4fe0e659e2524934ecf572c74bd2ac95a4683a2641d568d93e5ea0610798a767ca676f46d42ff))
(k 0x96c1cff22d29096bfcf52ade24b47fa5a0ab398f69523c8b32c938ed244b50e53844b3d433183adc4760e4ecc519641dbd297f80cecb8ea548eb2277abaa2a9a8f13477a0d5719))))
(b 149
(b 171
(k 0x25f1917d37434e51f29792731262a082fa84934663a84c1c8992641a1a10f5198a1289141475ca9693d4249f22d56cb)
(k 0xcf13b44a0ea0c3440cbe29a34a24ab41d294b61af5394f108f8db237c9294b54544d1d83863be51b41ce54499705))
(k 0x893c4cb20c989567ac34e50ab44d123941132f84a26509ca9d95aab4459719)))
(b 131
(b 163
(b 92
(k 0x34be53b1dc9342d0144c25eb74ddb6898378f7277691e80c0c20b134c5554664f1110576a828ea7286a9a21b274fcf98ca02ab)
(k 0xf944c490559cd1393a62994ecf10de5b81be472776a027891e8c83aa65567b))
(b 161
(b 175
(b 92
(k 0x49d1f4749f845a03338fa7a94a7281a364a64e6f23e93c2c55a768d814e8b0122c778fa4ee5)
(k 0x13278cfc254baa6a3a132971d4df1f42c44d668fc1c1bcd25092640a1629a85c8c974cc9c2547b1d63e469025592650a0ee5))
(b 187
(b 111
(k 0x12791a647aa0e859ca0bb073da2495)
(k 0xeeb128449a647b0d2498ee228f6890994b89325ca91f53f21e8a45aca2644467a808809a4931de3f453fc13d3215a0f6522d126f142468ee2f966284f54041dd01a2916b4a5a37c7d12b7))
(k 0x28b5b4fd1341d654c455893c8c974fc44a4e4ba769f9be5a7fa632924e2cb034450141d0ba28952267aa248d42d6f4d)))
(b 165
(b 197
(k 0x40e3a8f4a5554b477232399fe86a5ab713f679ca044dd4d2e58f98705)
(k 0x4aade9e59c8c17c4733cd23ba5c4be06508232b786a0b234fca1c063e88a249c8b32641b63e4591e509a64611f949a4772052e13f96cbd0508dc14de97a4285c7d294dca13951313))
(b 175
(k 0x72a54b120434a0e255ca7f97cb33c4838de7f9e26d1e231a16729460e59d9a4ab8c84c9bce549a5c9da4e49df2859fe8da029f93b47c4f4a5014fcab49dca89)
(k 0x5342cd6e4b8be47a7e91c74ab05f50565a2a0283a5a1f32955c3437844a3c3f1bc9197c978e956ff)))))
(b 149
(b 111
(b 175
(b 192
(k 0x837d8a66591e2aa841ca5d3ee0e9525cb905f9e9de868651f52e5ca645f9ea7ca0eb29ca6588f438b7c1d1b3961a89)
(k 0x2b4fb2251f0994b9727d95a44a7e3ec89175ca0498d9f46d1d48947d973b41c0ce75175ca67a3e86a2e7d9e313))
(b 163
(k 0x141404fb4a52d48c4be2e8dc649da5aa6a528b9e31304a99c997da727ca2e859723ed6922519869eb27)
(b 171
(k 0x10713d955f1424491765cec97099524ce25eb9224cb44e32ac92323c890779ec652d84d3497a5aa6a7a998436872f4acf148e7685a3627b2f59626fb)
(k 0x1191727ca0e4b4f9939ca89ca422467849658c9bf4d25225b3b27e5e67a32839ca4b5195353b27e4efb))))
(b 119
(b 171
(k 0xd295284e529cb340c2565a498da468ea17d430737c5392a2e8ca3a95a50822e62f5284861be9522c93284be11b2f3c4dafb1dab90f58ea268499e4b501424df83a16729f289)
(b 187
(b 161
(k 0x1a4ad29c47d2d3ba24b3234b9047c8e892558a298ba3a91a5ca4c3ee8a8393e5c912a1)
(k 0x930919ccda25af141cad2fdf65350749d2f4dd12f5053c7dea23df6438473cca144b3c3ed42838fa46a3e0ee9521d12e52e449a0e21c7d1a4a72f95a5c84dc8ef547d12b3))
(k 0x1dc0be8b254ce0bef53b91a44d341b489a6bb424e5a849be1672d37df6253274c50939512872e41ce6249d1342d057697222566ef)))
(b 123
(k 0xfb3d50717e439f64c817e3a693ec7772c34ef12d81817d474d3ed2d868839f639d149f8ebb42fa060952fd14d2439ca4f81ccde533ed42ff)
(k 0x2997d171664cc0c65224918658ea765c87d395f68ba8437c93478de4f86f9ea8f4394239849cde829a4df1dc1130393a7dda24c974bc4d4149f37d66ef))))
(b 123
k0
(b 153
(b 119
(b 171
(k 0x7d2e54f4114d869da0d34189cbc0d3137d9728ba5237bc42332fa6882bec5d45e2707)
(k 0x47dea89c1c4669a83bb4b3097c2513769e2599f6ef25e2cdf68ba0a91856a260ea6844a9b1911b07285db0d))
(k 0x8921c9711955bbc8f))
(k 0x4746b17c2252e4c8ce2fcf48710744a94112e51dd565283ba0a6921c4492a658e6438691dcfa9f089c28ee4a92742e7a113231f4cb1dcfb25632ab76bbc8f))))))),
(b 159
k0
(b 141
(b 111
(b 124
(b 179
(k 0x13c8f29ca12449d04ccf62ebec6f0ccee2f89e13d1923d0623c754cc9157c1447847c3c857da9284a5257b64204853f85d2cc8144c8f47cf54493aa3)
(k 0x51445d1eef4a52d2bc5152b7d9be57859a149d4ad0f515f29b81ee1e4eace26f736445e0a8fa926ca127b84e91e857c9eae3))
(b 114
(k 0xfd1f67eaa63dd051d61e8f44c43cc6499be7d9c6c5040bdcd64994a6c9c6b34a49d14614641c15311a452a049e4a95e25efb998439d4814bc3d26c56a561e0eb2f53c3a95a529369792b0f47dbf0d)
(b 104
(b 179
(b 175
(k 0x813d86f519dc43eca999463953f8c98cef22695a8699a2edf12372a2e0eafb87a0d1f0eaaf)
(k 0x2648912772a7e8186f9bcfb879cead1063d8de3a92a6991d3ecd34384ac3cb537d0313077b2a1e89893c3dfa94840c3d3f34e0657a3ed9))
(k 0x1b2fd39c8290273c0c6f08eab4873f5137b9b2fb))
(k 0x23277a0ab33ed4545cdd39d25266a7a7e95a2ea492d1dd2ba891743c8f4fce7b292f44d054ac9a95b0f6f848912df43cb51bc8527e3890a978daad81c34e3))))
(b 107
(b 114
(b 179
(k 0x87255251dc7b0f64390296a071537c4c506519792b5be57a3c2bd0e8e9be56902282ed204df3dbdc7b8e64184e4a946778f740d193d50f2cce37687b91e535788ec4cff45d2f445be6f)
(b 167
(k 0x737290343c7aa062b47517481879fb21479db532565381ccba911c47b1d63e15ba9903214ae1ec511e3788b4090f0bb1347d26b3)
(k 0x23e59c0c8f0fd90a26ef47515103585da7ebfc2a687c7d117aa127f9fae3)))
(b 104
(b 112
(k 0x3dd0b034451d4253349d233fce34ace53d51345c81b9c12d1d234fe264124df0f224e73950b0d)
(k 0x26efd274e73dcff44c102531ecd37684d4a6ed4647f44cde6fc3408d7ba9d8a49a2e819326c837a1c4b234a334c998693eaf))
(b 174
(b 94
(k 0x4296a57a7e8ab9cc50b59fa1e90bdcd902c974a357893bb4d928c8f37d6a428f30d)
(k 0x9f8c95f355548f07f44d665491e8796aef1da4f91e25f2173902ff10a629025a8f6438f25792210f214fe479463f569530d))
(k 0x3dc0939bca6f776a32479466fad41be6f7f8fe1f92743d4924e7ea1e3f7b946af))))
(b 113
(b 147
(k 0x8f7eac4f944ced3ac24a937e9da4ea8420d3e4c91a8284dcfa9f234872a5db0312f7e9625f847afc48a1e8d1e4998187f1d48745d052b48d265430d)
(k 0x2fcce43cb53d0fe90876ca4f32cd621e6795fbfc27c7721c1e51e93588fe1464f927111dd0d3dc3c9f251a3d7e13f2113cd32fc831dc6f4340dea38b9da7f41542e3))
(b 147
(k 0x8b9f68f2cc9f40c13f0f47d195f9fa5888c9bdf61329f2cc7731606ed4141425f494ee76a063ed4f4650322e7ea06769fea137840d1a37b4c4b1ec871517dc151f0d)
(k 0x242f744cbf20c28ed269a0a1430345dbe97a430d090a853513550bfd192c4777691e8285f88e58bb5053e4ad21dee9f)))))
(b 153
k0
(b 147
(b 113
(b 179
(b 160
(k 0x9f908ea53ac4872649dade81a7e9b8ea53a56438a91d49d87a849ba764fa7e90a862661e95afc2ff3f55d5348d2f81a9e1354f878a743c2d4853b26e3e0fe568d)
(b 111
(k 0x2246527c9d1d4b1284979063293a69843cb2fb509ec45ca1384ca4d9fa99266979f61d61e93a3e0af131ee0a0894c9b5378193ebf)
(b 104
(k 0x1c2870799ba3e9f414ad26a43a0afb2642b8e61e6534f94615c7327c7b16517494febf0ed5f9325389bc063e9291f8b9fad3)
(b 174
(b 55
(k 0x23d412c41651a4c95a5d34c5d4739da6a76afc264ca2b4992450613e7d2657e29c7328c7f46962194235fc574c50f2f)
(k 0x8d1ec47dc28726cad16246a826982d4dd7e5695224a7c21e6ab2a0a4f93f29d0f3b5a62649f2357e4d42fa2a572b4271fd05524870797ea7e5e77))
(k 0x26cf30b597a1e7dbf4b13b5132fc2fe6e879db3b1894697e69a0b1f)))))
(b 165
(k 0x23eff8ba4ca13ec9f8fe589f68294275a1291a6a4f89ea3d374fd1927c234fe9093e9ac7cad81b5c9789a97cb14952f8b9a626b1f45d4148441a6a90cbd4d818931ddf6fd)
(b 116
(b 174
(k 0x17546831b6418da3ca1c3b4fa9f1946b8da156db328fa990e1174fe3c838aac791fcca1f47923d6293)
(k 0x1b699384b106d0ff89a4e87aac554c8f23eafcad0fb3e8ca3c8650f23e8cb0f6d8d67e87e9746b5884ee028fa32f93edc293))
(b 102
(k 0x45c7c9d690ac51343c8d0405533787a3e89a0a12cd30923ca4ca97c9dadb10f2f9f28990f24d1e7584cc5d1343d56fb)
(b 95
(b 169
(k 0x12d69a4c0c3311fa0a8c91954d17485fb0338d1321e95a02449c68ca267eaac44cbe7eb5ceb)
(b 149
(k 0x4cad5a69341497a1e89bfd3114d82838c0526a98ee8aa627fbe417e8aa99294b54d51505127a2aa7312e847e5e94a2aa9a6e3f699295152d525212a52703)
(k 0x3f9570135cfd415212321191fa349f4169224e4214ed34bcab24cd741c0ceb14da49f282890a0b498188fc154d40d3745e02bf)))
(b 81
(k 0x1036d97e9a9067f484eb0419b763486067fa7cfb0bf71898964837da6a0a1809ec9f21c896daac6b856b6ca91e49f81956759010e13d9d7033fd1743cad5087b3fc9f3b4772ac8913f033ad7f37)
(k 0x5f1da6d9629f1e4a722d2522e8f9da7c8db404ed819d67f11f35dfe6d94e8c8b1c5ca9c3e021270126606ab)))))))
(b 169
(b 95
(b 173
(k 0x6f3e513033f51323aa2c9d2314faa84c95b43a2c5d0d0992161e89a2e5094581b4c4ae1e939fa86a4689a2f05)
(k 0x1067e91669a0a9ec6445e5a879fe9ca3a4a5174b5058c92989b6c3fe2ea49ae96a1e7582590e7782a5f0d))
(b 111
(k 0x2749b0a2a05424d894d552d48d6545d0682c04c51dc0f6a7419174fd0f265430d2aa8ba0a2870f25291a2f55416023b832acc2f26c94a0c6f1de328983bc151321e1adb)
(b 79
(k 0x27a9b1dd2b059c660687a6a8bb6c2332724e95c3d17a2c05132062cb0f207194068a91a26ed1ae7e9d6879da3b66a2860a7fa5f0d)
(k 0x13aed4349b043e1a7ea2e959dc41c0499a2a268284b53a77415b65f))))
(b 190
(b 149
(k 0x2ac9d23c8113632a642b6812b606809f2b3092a1602869f240a0a204f94e93e7f9da44d170f5031c281a0a8e994814c97c8f8651bd5d102ab23c86a3f0581a2689)
(k 0x4650141a3a7996295c0cae8de829434146f2cd1ee11468c91e13dacc0d0141a524f84fa250523d1a769630d))
(b 92
(b 204
(b 174
(k 0x23b19119a2a9a8eacaaa88e9bd1f014d450a32ed4141be6a8293e558379368d5091f0d11f8ea1aaa849c7d19558838293edb)
(k 0x11146bce1a126ab23d0580c7c1bdc28691e779e7133b48c9c2959061c29354d05405b646a26f9))
(k 0x23f011424d9da52c0d050ab23e3e89b844cd134de022a66944d057c847d268f0938f91eab41606db))
(k 0x40c274de20d1e82c042052981bb52109f88a02558d3584ad2ae060509bc8f4ad07598284fc0ddb0d)))))
(b 111
(b 175
(k 0x77535192468323c25a8f2b8ce4190e2869d20cee021ea369219dd0120c3386bec0e15f95c8b1ce6f4c8ee4f8434de73a64831450eaf)
(k 0x2beba870e191a1e899032d08389a06ef424a0a9a969f24391e1cf132ccf95783e5672b44df6ff0569ddf65793e424af1bc7320d1923c93bedc21f6e1154812a50f0d))
(k 0x40d13435050817faba86a0a42829ce4869fe47e0a7abb519424932b5121db0d21c23cca43bfc9d2b55e51a7cfb))))))⟩,
⟨(b 107
(b 141
(b 163
(k 0xafa2687a2444cea4ebc4e5264b3254474b9508eeed)
(k 0x993cd133fc8939447e268191a4cbb4254af17642484772851740e3a7fa12f50916aa3a84843bc41d5e259913137f92a15f2141d2f424f34ed31474e73fdc711))
(b 131
(b 161
(k 0x5ea1645a84b12cd2324c9107b78861449664c923113bc20a8b889223987e5092709039a257b1d)
(k 0x1ac8717441dd277a068b9330147441d628194277c2420aaf226122751f4bcb3244508ba89266264abcc93))
(b 143
(k 0x10e74a27113bcff14939839c452d4e4a193bd44453a2224496d074892a4cbcc163073c6225f9de828908ef1124c20f153a622499cc91115399d25ea863aed)
(b 135
(k 0xb33d51d3a5050d644d092bdd24aa0a4d9f27ac44e5)
(b 175
k0
(k 0x1111fe72897a74bf1243d5e2a11217a9da893fce60f55262a769cc7f3fc1db118a9fe4f8ff09488890e52fd3a508fe10784bb5127792e731c68aa324ba2676a0e0bb073b483c2c6f394ef44a45d2c1))))))
(b 177
(b 97
(b 131
(k 0x1123994633a624799a82bd4e73c4d12bcf92ac59a027fa222ac3f475338299ae322a4d515089459468ac2caf5ba2214f0355845adcaf43e0aed)
(b 135
(k 0x23a9b083a1cb7255b67895ef52acf939c2dd317895e8fa0eff0af4a5073e8254c6fb55a3a43843bfc951ae22e3)
(b 155
(k 0x1ff050bced224c120a7c887609da7f14eab23d213ec3fce6599da25f3382a0e8e87fa2d1b25eab395f6b7)
(k 0x29a8a813d464597c5726c871da7d9ea738e84f1f61f8be5790e113335260a8b405fe07eed03f7da5e8bbfdbeb7))))
(b 92
(b 131
(k 0x3d50f0e90e6227a9428796e82d05771751f10734a1e50a3f1d394799ca26e869db037a9c613783ba4ed484ff88cbc1db0344d2b97a1e5085bbfd0324282bb63f0b)
(b 135
(k 0x237034bce944497a068c8d288a1e86bd4e339cff0af8885ba85037dc1d1f)
(b 119
(k 0x4ce1af514d7f9ca939f6e33cc2ce067a9da839428fa0a8792f3ed0747ce57fb6cef0bf779f693a6e3fcf5414e397a3edf)
(k 0x8fc44f385a068ea0a76b8c17ee393bbcf53ec1f70703fbb61a7f9f685a7d113bdd20ff42c2b4894e9f074bfced859ca7f3bdc6c1))))
(b 131
(k 0x1ff053cc1e27941d623ea160d63eac4a73a4b7110fa5b8f2399ea83a1ea10a7219223983992ca74bd064ca1639473264f13450f334faab)
(b 135
(k 0x9b464db7a9d2779f686b7cff38d1f41c1f6b77fa0ea107d809f635a3286a0e11b78a1c1ade32f41dc6ab)
(b 119
(k 0x3d4ff38ced41c871f68aa0e768a69f6ff0911e431859cdc6c110f3fcf121b2f7da0a7689ebed013b5eadf)
(k 0x439065893e579f27692a2f942e31da5392a4daac3a4fa869de43848bfc6117ced29c3b4e67f073858fe87719be3fcf50a74a8f66fba47d3b4789fe9783aa554e7d9f26fb8d56c1))))))
(b 182
(b 97
(b 143
(b 169
(b 171
(k 0x39bc4bf1dc891e47523c225627897e4e8f28b86b48824ac4612249145cbf1e4fa570249f4757893a5fa2e48aac3e91299)
(k 0x1ccfa34aaccd1bcd114d68946459be770a359a9a55a5c349da4d8e655868924691e4893e932bd))
(b 181
(k 0x7d17c47d7e8ba5c8937ced4d4db0ff3e8b14b886559365e98e0d2b1254b31f60ef1)
(k 0x3fc3492a539663cb44c729a7fa2e1122fbfc7f92eb323e959b6d182bcd19474df1fe10e893fc7708b5f9e28397cc72f60a81bb4f9)))
(k 0x4b53108aa8d2d7693608782855fe122ed3edbe55966b70509e283bb60abd25d111117881e55e5b956ff20c917d9366fb344ba226d9ce28457946688f15e94f052ad11485da669f2c7))
(b 169
(b 111
(k 0x1dd4e4a8e6419a25d2866a9da688bbbc636354411ac99978cd839d43357e9101cbc50d669d27697a60835bc50f2dd2f0d62889287afca36a9a27d)
(k 0x142b700ad6edb2bd111dde2609be12f8895c996a850af4ff3a5113052f769f40f2db5b83b904df29c492243a9125720daa9b0df3fd6e4f9d266a440f33b4457a1f52f16c97b7d07245aad1))
(b 163
(k 0x55c3c289365e99a48c448a92e6aa62ff1155b912ed05f2f542888f60fb0f559e6c70f145cc78894229d56489bed1)
(b 181
(b 159
(k 0x45c5d4743c55e989ff2f42c85912788721628997a2f07)
(k 0xcd8392e7fb6c1857a5f93e3e8fe55b44f9041abc2f65e858ee8ea7d8e3f98207d8fafd0b41c3ca1a95cbc916a9bef323a82a6a5583eafcf16a9826d9beed))
(b 175
(k 0x7f92e6a97e6d99a74bc50121a0eef142d075352f639d26d9aa48bccdf11f7f9aa6f9625f93e7495e5588b5350b0af37a84e92ad8e17e772acdf68850a7ec73457aed)
(k 0x1ab073440e54297b1c83ba4cd2acf90ffab9f23565e90a7e609d24fe0eed))))))
(b 125
(b 161
(k 0xfee3047deb15399fe3fa1eb721ebd37c85a0e879e2ab)
(b 166
(k 0x23e879452f03544ac416e89af94ea105153a3f17074c84e6979564dbc43f87f354ef37cdb3a4e60c2a11acdb439363fce31ac87484df3a4fabf)
(k 0x4441bf177d9de7caacdb05f77a5e799be74bfc122fb749e2439f307)))
(b 111
(b 161
(k 0x3ecd63b83ee047f3a4912f83ec3cf621e788b49b36878a9d0b2646d0bf3e9425139b54368f622af1399fe53b1c41df6d1)
(k 0x72b8d1f45d073e4ff3c4404d6244788be37a5e7d1ac935b97a0514abc5590f188a0ef906b4c94f2f6abec255ea77b44e912a78a1a4d8359e2f528daa829a2df))
(b 119
(b 104
(k 0x112f33bcff41cf13a48fa1e839e223e733fdeadb02f9366abfde2051abb6dea749c6fb10743df641d1f4498e1cdc67ca8e1e26113c7f1d44ede29ba7e839123d63e7319ca2ed)
(k 0x396868f9ea8ba5a83b6c87a767d8e628adb4bd072f85f1f47344bb43950b3d5b61b461768f23c45f1cc793d49b245f61eacd1fdc693))
(b 123
(b 161
(k 0x3e8d6d51698797c0c2d53e8d69300e5e27d31d0713cda0fb96c3d07184be17e616885f9f50747d12770bf7ca0e8f85147d1217c5746c4147d073d61ea1)
(k 0x7926c5f1ad0721cd10d57d8f552db6839d2770c7449a2839e251a1e36cd126df6a107fbc5aa93))
(b 143
(k 0x3c8a27d31c9126cd12240a31f4bdeadf07aa265e7709b789f2489051c68c8e6359e24db7c93404fb3e5ea1058f9f2f53bcfb68850a1c3ba3ed11ac0fb157aa161ea8750a22733a5dabf)
(k 0x39a1d217a9e682893285f21dcb17692ae33fd0726c47de21e30124d111c6aa962db1236da0271c7c95435ea509fe72a0ecd05f3e8d64647328ceec7))))))))),
(b 117
(b 92
(b 192
(b 155
(b 70
(k 0x4d606ed4f531344fb4151123d21081bb69a909f67d23a82b6c195568f8aa3488f954fa8884fbb5af19)
(k 0xfa55bb50529a808ab416328e9be889ac8f4d4fb4847d8f647a1c2f9622a86a2693a26a7f2f49f23ccaa305b1b4321e8be348aa2027334521101a4c64ed3ecdf3293ab7))
(b 143
(k 0x2ea63015352f344464fa6da0298c140b67da68988d4651ac7d464a60ee7d3d9054dc6f0de3e8f62f8d23bd34baed)
(k 0x1190ab2dc4768a324157aed23d011317793147d2d82a127da02db2944b519524db7d9decd)))
(b 168
(b 149
(k 0x1c6a12acd5414773bc5363e9bcb50d4242ad323091f56cba588a23488a0e38fa5b8b4349a1ab594b4fb3b)
(k 0x475564792f0d286cd47c3ea6250a325b91e6693d4dc5f2863ae303ec066a829fe869a23b511285011ac1f4ba398d71923e3a0bb191ac4367681a3e859f662d5))
(b 180
(b 197
(k 0x8297adb3b4416a26da6e4d5055eb8ca511d76a0a86a22d5)
(k 0x86b4405d5bc35a28c9be6681ee9aed4150d3fdaa0fabd3fc5d0ba8fae6a1addc73b087719da11951a42e336cbd37c461aaed459fe1c6cd344db119559756f1d))
(b 188
(k 0x2eb8d1d4c4d537d2f0d59897aed10d4144a9783221dfe768464bab736c8f0d1368fa354d13b4ba6d8163b6f16e769b62f60a888db5d53d3ccdf203053547fa1a71cbc79bb63b57)
(k 0x1da7ea628ca1a611fa71a1a6d9be20a0cc643ec36766ba06232d136e136f0ed8ea6e6b9c656d1d4f5454dd4f8687faaced38d0335e6357)))))
(b 102
(b 86
(k 0xfb2f4ab08eadca64b9ded127cc337c7b10d55b344469a8ca4e10576c7d0d3c5a2066ed1ac732dc7798b54475da828822f93b43d271adaa4f99a2ad0e144a147c7316c9337d6ee3)
(b 141
(k 0x2eb6d565ba0c174818c96e43946770d58296ea1)
(k 0x36ca10a15b88894c7b285aa779ccdf0d6146776da1c973342ddf6779be23aed1ac976a841adc24e818ca7a329aca1718329749321c50e0a81265b6ab)))
(b 86
(b 155
(b 192
(k 0x5d1a44d25c870875992e499846d13e3d9066aa8499)
(b 202
(k 0xa11a451104810ab478d28fa224b842208ed47d0f156f94c894355da358fe4399a478ba61)
(k 0x23ea13e447d422e8927cc750f4bc4152e4391e2ea5e25f2d47cdf134a124e3a6114e0ed24894614f63a4c9434f)))
(b 141
(k 0x82a3d1949cf90ab1292eed13426942b702ec7cf19da4e264f149c7b76a2e7c96ed5)
(k 0xab30cdf07cab6991289a938bd4bc1852ef9030ac52eed1ce622eb54b733422d0d5589a4f8c29397a6185bc65434354f24c4d669befb)))
(b 104
(b 78
(k 0x23ea7a1e7f20c810db3f90226eab2f5c6529376acec479848297a1356e479ae05f0b9fc8120c8f7194a3e4991ad0523dab27)
(k 0x688ce519fc345f26a984ed0d55b97a6f9de08176bbcd52dda207b5b9fc811ac9923dc727))
(b 100
(k 0x1b4d6688aa56cd70d61568b479b676b189429a6d3b556398ba7e822688ab27)
(k 0x5f23cfd2c4830d14793e5599a6a8f6650870988d5630f1345d394989672f3085991e21c6b174c2351aa4d50e761f6db344ef08f278d6d510e59a7a2aa32a189a369da35b8e4e81))))))
(b 177
(b 135
(k 0x274da52bc4db4dd0d060c9d3a418fa47a1afb3f423c7d2ae1a4f4ef3ee4e879f225e5721d0d3ed23445b689)
(b 141
(k 0x769129f24c7f20a4e9e2479ae8c827cbc9d86aacfd0ed8e8476925d7e821a3e1a4b4ab4343c4a2a13f43f6bedf4e9aeb7)
(b 129
(k 0x10e76a94ef)
(b 125
(k 0xda6d9023e8fe52a747b27c6d850bbcdb5b94a3f93e869f2892bc8f04d94f154e91e7d95e5853d36d190915b8c30d294d729a769b68ca632744ba493)
(k 0x1fe7da751d1fc4ddfe8e9da39a2427afb48d3a093d3d372ebb42336f4dcbafd40512df)))))
(b 107
(b 192
(b 155
(b 161
(k 0x182e9285452dc489825bb7c21d424c8454e66b4646f485224bb0c4c912bd)
(k 0x4895e5d036a648139809d87214651540505445226b2022c239b7d22b71821424ec85863f8da449d28899a0ba4e902308da509adbe87))
(b 161
(k 0x8e96e77b04489024b8a6c14e9454dac30da3da2a488ba12d1a9bf3d4551944942d5)
(k 0xc357a32e925c892dcbd3340e71521cb741602a6b548c92e5788ea0b019185bb55013f5050cd809aa36a1e2adf)))
(b 92
(k 0x7f37c47dbe74942d523c2033d6fb34bd)
(b 102
(k 0x61a32773049726c5f4f4cd09ebc51f8aa0248e32df05b9cd82a1)
(k 0x37d667906b84a3c97445155c63d92e264db3b2840e6c13f9860db151da9096e66b8d225e92e4d166408be3d8da4b98238cd53b413135ba65e7cb0493488438dac15097a61))))
(b 86
(b 125
(k 0x10d017e2f2f3590f434fb4850ee3464db3a413e74b8d2e26f4b55bb4262ff6aa2a7d9813a4f348455de6909cdc6b7)
(b 143
(k 0xfb8ccbd3d4354b46ca11f66faae2dd0193a2250d0ce525e5b83d9cd2f768f34f127829be237314553b7696ef11a26696e82a5e7c8129b45f2244107949945323b40b185594bcf91ccf71f)
(k 0x8298643956e326cbd1c6db40410edf555c66d843cf63e86b342f833b6c73508ee49adc869de4f8e9099939d250892ab6188fb457a6d8d119d6eed)))
(b 104
(b 119
(k 0x15c91144134a314435399b44114c671241fd564890e28cc124c3f21c3318ce665)
(k 0x4732a8ce622a619cd2129cdf3a50ee307cc3dc60e6ed37c6d619d268aac6d9da4daf40a2734389b3447321e39be41ccca3094e61a1cf6d5))
(b 149
(k 0x296cd05f5b9aa933a4bd344489a21058fa25aa4db7c1cd6e769be82946719d2770735ba969e9aa749dac1)
(b 185
(k 0xdf22482b44ed304b704d1ddc66083eceeed3e493305aa2256e7301ec475b2e8991fcca2886a08eed2dc7f448ed334d52dcbd56cc13a4fd35aac1ed866696e9b)
(b 77
(k 0x2424db34c34c4b70cd6fc04bd0bd61bb41ccfb669da80a6288ac27e96e334871d29eaac5599a7496e7348582e326223f4f2f5da0ae74cf54b4ddbe80866b04e91cd1137df6d5)
(k 0x80d2d0d3540da7360adc559aa249362f9165bbb40e6d5304d12dd36156ed435013349b2dc0e643b8cca5bb048f3d)))))))))⟩⟩,
⟨⟨(b 111
(b 179
(b 112
(k 0x3fb8ca11c68716c6319ca32249f13a4a8ea4493e5f05f19c73258c64aa94215c6439464f93338d1d259dc38d4959a7e249ca8791243a664fa0c429323993a97966738ba999f67b)
(b 91
(b 88
(k 0x1137dcad0327ee71332196a87a6e42b6ce50b25aa5e7294a3a9128f07544905879caa1)
(b 187
(k 0xb353d4b06544a26a5cad052847daa269a52809be13c7337d128f)
(k 0x91274a1254853acfb09d4191e1630f57c143a93a4c92a15ec123c836f81eef32f42dd447e0a9ba2634ceb4de7e2c49587aa642847a645997954284ea4a83a92a44bed1e7396333)))
(b 98
(k 0x871d4798c852948913f449ca7a9132845f3d5534bc7587a043d62a9f)
(b 105
(k 0x7f1a48510a448ee990854ea7ca90891dcae4ea1e599ec0665d44836c0ceb48cf5a2897c4e66728478ef2f2950a20ae344c57274fb1ee1e81)
(b 175
(b 70
(k 0x992448520463122831124195e7b0999d55e318992be1e449be7285795cdf3d90a8f)
(k 0x8f0879d51e4e90a52a06812bc15f0f2d51e9901db4d423a83747906076f736c832bd3a7b0994490a27d0607593a0644a66990ae31a051e0bea1142834cd414c4990294ea6681912af262a2a3cf64f))
(k 0xeaa12749f47412736bed1e528e23ba644bcea4e91e0eb4355d2356e1e698479b4992c47b2767e810ea4194a449ee7292210f5fa5e9d12f6f9128f394914086fa3c77225325d))))))
(b 155
(b 180
(b 175
(k 0x1ee9d2b41437da3c953aa4e95966568176d72b50caf36d4945d3b45)
(k 0xd69d3ed314a4fd23c3ed534dcf73750259a544e9f6ad040d168695a52264b32549d1032b4a5de2fc592ccad7ecbc2b475266524a84c6b7615fc7507f388ba32d4d3af9))
(b 81
(k 0x44a4f2f2b4f90b2ab5f67cc5ce148c476469c8754cd177088fa3b535ece74a5f30126e7a92a7b95a979de1d495265f315)
(b 90
(k 0x24d6673c05051ce8295b1707391e8997a2e3a95afd)
(k 0x4053b173d4ef3dcfd1fb1d1314e5cf05204127018f9fa82a2e112ad285ce408e1415154fc1253a4c92b1723e8b9ce7ea3a979ee70917829032727d1448952509324a90333))))
(b 167
(b 175
(k 0x429be6b06f44a94ef1ec2be5a479df4524a96a46e7)
(b 182
(k 0x7b4b4c1294734743194a2ba3cdf19ca6a2a778f647a229c93f43e5a27f1547d473463b370813bcce8e9be96ca44acf959a7e4b44f5f982e7)
(k 0x10f1cc9d2cc95a027aa227ea069fa3a72a1ead23c23d664e844c75114547b39a5a24c8f2649d5a83bcbe988a28ea749587be4445f29ba2a1671d27f378188ea9a88a2415d1f1527caf1ee3ee1)))
(b 163
(k 0x7b424fd20ce7142959cf0104e97e569b859a0b0313f5ac4d1212f39a7f031664092a7c84ecde2682c3e2adb)
(b 175
(k 0x42bf50f47c4ac770114d43d7d4390adb44c57857a1c9d4740ae998e893bec89439028f80a922bc676dd142d65a4491e4295a142892cd0e097974de3a95a892154ae7)
(k 0x21db70349509474a508f8e9f6fd087449f69694701))))))
(b 107
(b 155
(b 180
(k 0x7eb124c077bdd7f537ca429795e9d2b42752f3b57e1ee795692b374143b54282a42438b25795a42c343c97e428de439023f85d1e48547a0a03cd4d272126481415eeb3)
(b 158
(k 0x25efd424f724e8bc0417c734862a8bbe44ed7e42a5f05)
(k 0x12145cf74543e62a3e4fd4dcf75f95257824ce6f94de0242a3c4057e4ca5e9ba75094148104392753485f205d49be60242a0a0f97b8f290c75fa84acc9b95a42a422fc85484a17ea0b0d)))
(b 113
(b 167
(k 0x688c22aa34892447310f3ca74ad2641cd32b3090cd57e3793a56966e713e1551a569323991e4850527e9211a9d1da7f19c912b47f0d)
(k 0x40c154611e51a4e922569661128d37e5ee7087baeb6999be37e5e43821d624f2447f818eb4945f12ccf0d))
(b 141
(k 0x39c9e95a4c926b3274b105381a2250c342061a728e64e80bb353d66e7356a3e4c84850a458fd2d23c2e87e96916479627ca4d66f7)
(b 92
(b 116
(k 0x9fbbcbb034250123cfd3e4428de479ce5f9030502d4c6992e8961750256870a1526f7)
(b 117
(k 0x5d13a13b134752376a5a909cef73e4e1534874948f023258b627e555087bcfdce428de4391f05)
(k 0xf74350328482b9c93174206e98082d9bcef73a427e93f4854d8681ba74911543d13b211e4df385eebf)))
(k 0x73cbc25a9359bdc95234c103b3c8e660a3e0a182b9c8108d359029d1fd0d1cc935f82e90e851e46f097c0d0542a048f2fc47a4d6715)))))
(b 155
(b 95
(b 116
(k 0x3dd3b09457484853741ece63790e42a741f27b21d3a54902610bf3f82fdee7b174874e9330f16211fa9bd454a42f98a90a246f94b4f54dcfd49e027d84c63af95244c64295214812a61e93)
(k 0xae4493a3fa0a1e487415aeaf024ce6909f7173dcfd3c9210fd49c5d0d5fa0a242931f2309fa90afd0d4163e4544e9424384ad1527214350113149a3e7b92af91ef0587ac485))
(b 91
(k 0x9d1252634ac48539d1f304474a34e90a459c25895a4c92a24e9aa5aa2c05254848ea6aa29023fc3c1c2db7c94f7a9cf1549acc50a4a1ccfe599f637a0aaf)
(b 113
(k 0x15a9d2fc89244a1)
(b 105
(k 0x81102499e6b1214e72b48f9fa4150d425154fcf91dc9e3850a2a65936e1eb3)
(k 0xba54a5e3c97e4c92a4e91523a8a89e2ebe5454bcfd1524ea5f0f424851e566509013cc4f184f955c9d13f80966799618a9cc36d667bc3d5a93)))))
(b 103
(b 113
(k 0x494734455d2b4ed484484f32d43c758552a5da3995b0d)
(b 167
(k 0x43ca63984ebb5111cc5323c773d84ea54ed68ac4279324e820b1376895113e4436c290a4a3b63a9c93d1213c8e9c286a247791ad417ce679a1a4c84b4352312a733b4f63bc4768879a1512ad)
(k 0x21a768ee4198256bbc4ca0656a2440db6609d2276ef869e673a0a4491e5fc542a4b176b4523)))
(k 0x11d6dc0d6612f45cf272a3e5fac43edfa4490528c878193ab34795ae9))))),
(b 141
(b 167
(b 112
(b 95
(k 0x3bd0d07b86a850321a2c9cab10968f75146caa8191297)
(k 0x39ece5f0e54e9c45722c872240a662c6c9d4ba54dd097318974d8918a45943c5f15507224f70d01e9ac47429124a9161c42566b11a152706d359ed2eb3))
(b 175
(b 77
(k 0xfdb7d1d3f3b9236f91680aa35d1669fab662c752b113928b3959167e8fd2cc9d93d3424e8f3d97e439024e98b3d)
(k 0x5730c23d2e27f0d46cea598a64e98cbf2d40ba4b95d1e232752cc9d374ee2989e97d6108c2b94d191455364e87aae8caa24667e77869ec15ca6318ee5a91687))
(b 182
(k 0x21c27f451c50245a1a69274e71660959f93c3ac3ca7a688da24b32549d21ebe57059c9d3d39cb20ea598693a8c94749d5f53cb30752261a4e9ce34d673fa69ec87962c5)
(k 0x9d12cb513a739ac0a70d2b9ce7b22c23d0e4b98a77a1e4fd234ac8f2c4fd4650f2b84b95d675350f3167a95))))
(b 179
(b 117
(b 91
(k 0x274bf23c10d7e19b6c5b18c6f15a53824c5d3a83)
(k 0x3da84bf15c6f1524cbe4508be379b644827c9d13478dd1426f175070509747936318f618c9d0e4451d4891a45d0cc19d364ea0e6f23cef41a3aad))
(b 177
(k 0x9512c831f2631127b1b6969be22edd419caa6887b4d82870df26db606e7b21d06ad)
(b 187
(k 0x829a6899ba63404258c637912c12b47c86f5687e519ba9b)
(b 207
(k 0x25edf113a6858a8cf608f3dac421cea8325e0add117438de2b8ba4a9073748b9ba8330e0a319ea7cb4c18d1e4292e12e1317d010b12b9424ba6c4b9628f3d90e10c4725cef18d06ad)
(k 0x1628f274971dc89182d3)))))
(b 163
(b 149
(k 0x7573ab49eb4d0b3e51b2742fd2943d020bf7cd151b4bd154d50f47856a0dce29d3b13)
(k 0x2fe4f3d226438f6d324d1702ca0d3d568ad4f4b3306268eb9c45c14683a291e8792b275682b49da2a6a9ec9c57e529ac3e2701))
(k 0x8f3f5074251d035a5c9d09d93d15ba1ba818ec644f4d641a2610e96d15ba1734ad3f35a74dd8ec0415d3d2754d9390e21c9d8984ecae129685704b4be57aca1293acc87a468ba5641d15badb))))
(b 129
(b 155
(b 112
(k 0x37a549d2241cc2b8ea1ca312a2fa4d311667b8be3ba120ee9d2cc7325ec2a08772845525e627b1314a50e39489285ce4c4990a53a6b)
(k 0x3e4c112c988e28b9ac93097a14f64bc4c67a7c92a82c3d3a17d0f49c241ec7524dc2127274df014c493912359ee0a60bdc1a46b43835a3ca32cd0d3d9264a814a74932550d1262edd))
(b 163
(b 167
(b 112
(k 0x8094c19d1b1cea21668dcfd278c9acb5067448e64b8a628a8925cae9b2364e89ac34a673842acc9d358e7434b3275367b)
(k 0x1290afa1e8160a52571299384ec9e3686a22b09ec950c181a26112713047b2463646d132d566e1))
(b 179
(k 0x774a4f91a51723a44a8c9505ad3582871827c90f26c89899466e9ec23250dd4f68e9462d96a2f8c6438a6a0a02ad)
(b 173
(k 0x15d46dd06b4490a2992a8e9baad3042bf1b9392987a2e0bead4f49b3068b13)
(k 0x2cce744c225664e9032516616a9b898e24ab02b189d1dcb554c956ea9e69a3b191660ca40a1c21e7a9d465176e85fc4c87425cec1))))
(b 159
(k 0x4cc9d099c64ae8eab48f404d321c51a3a8ca2e4f50e8089d5692add0599bc2cd1b4495dc20774cacd1b2751d4b55af7)
(b 179
(k 0x26c4bc89c19ec3dcb53da03052544be621458bb4d8282832a6485274775aa1c19d3627f0744d2745d2f39d333da0aad)
(b 167
(k 0x16189a1e82d7494a0a0ad9f99d3126cc1254938da2a87d340ad38cfeaa47a0abc96a20a57599ba15d8298c747384e9bd3116698a1e479ba6b1139fa1e9b2b9824150743d13304f73d)
(k 0x2d62628ab58ec047b))))))
(b 125
(b 159
(k 0x1276fa129794689254e73145f92a7b9469d042accf62054653912348eadd)
(b 155
(k 0x950df4387ca5e999be8729e1237a3a89083d1502249128da1e204952247b59a2ed339cdd3145f8963d9f24b92a2fd0b3942fe9a6fa1e97897c2e2f0906fca47b9ebdd0e9d)
(b 153
(b 167
(k 0x27f073144fcd24fc59c0cf52fc81c3e7a870a13494e59a524b98a87c4c0ca812d67e938ea21d4f1ecf540d1341d126294ee1)
(b 179
(k 0xf70744c878bf43a263da746f14226c852246f70a7a08593a3a9743ad422e8743c7b2fd231767a22e6f89859c1dc2d3)
(k 0x112952621bab34a4e79ea2e8744c93a1e8b9ae11f0f28dba244b3275174a4c528626ef)))
(b 167
(k 0x20444a265f95c8b14570a266f067709de4b8d69e9ec42e7a9ca068da1213b3d5aa2a4f61e87)
(k 0x21c53c246f5152744c2bd0e3b8deb512f44d02384dd1a4f545d1343bfd150ae3d887275ba5183dd642bf1343d023d9f3453fda623c97a048325c2169d19a2e871bd6aef)))))
(b 175
(b 91
(k 0x9ec4d311dc7123c91a06dd3dd2706e8ccd657a623dd09374839e87ba264eb30ba418ee21893cf5355654d6f8d344cf7195170af33c9ea30d)
(k 0x4c9026b09ec8cd657a2c4e9dd0d14d49cdd42d325490a4e96612e751447116d5a8f0ff35a363fd06579ee3b86b25c4e9dd552ccaf20e8a19c9d224972661a6f))
(b 179
(k 0x3e410327708f91c473204854c877075218668f1cd5a572243853296a366f9bc45da6989eeaa9310ccaf969be1bf1734c6933846ed3132b52f13f8990670a5e32b7d1e87)
(b 163
(k 0x264ae70cbc23d2998a8a69be428b4d4a5024995f1c4dd479071312981898cbe3687a2e0ae934a483968ee13a832cd1e8712d378ae498ee0ae851d51ead)
(k 0x2cc974f459d666ea0e8791e70a368744c22d5a708de1f28995c1bd663bab68a09756cc51373a36207314ac91b9c98c6d1345d0eff)))))))⟩,
⟨(b 161
(b 117
(b 175
(b 197
(k 0x4fd0743d53044cfeca9cc2d35)
(k 0x1111bc8b3941a52e4c97a3a9ca5a4a117ce59da166e88693c8b3bc9da3ae54a5010de368ea2e90e8e8d2bd42d133f089379292f4a12950123533a2a1628b3f4a53930c0debd9fa530d8ec1d09))
(b 199
(b 79
(k 0xbb0725ca92641a4a662a2427ea125c827b)
(k 0x1d4f6a12649525c298f68911a4a830a352d3d8d22167b22d014b512b71074450948d0b3b8425eb2341d0b3153110d9fa6e72a167b4583dc745163f3123a96c1d2380885a8d234e5075549fcb6525f))
(b 187
(k 0xb1594e1404f10bc9ee1a2bcfd290f38698603da261b230895894270c1c226d24c9422bcfe8a6f07b509c24b87b2645d385124aaac284f6184514694e0f70d2340babb3d8e6378ea6291b3f449e2b7)
(k 0x4255506f406ca3b97b451597f84c942aacecb7969ba0f73f25cff48e8a98ca41ee469ca329496e46662ef))))
(b 122
(b 123
(k 0x11d868d25f09f5082fbc5023ac1c0b70f408ea339322d31d564e7150f1265023aa5c4fd159da1a12e511a4492645d43473a2882a1e398eb3f48c69454f541e3a89)
(b 156
(k 0x11528a8292e7c9ff1f4651b424a5a328fa2a8d8ea94c1d0f11f50d5346e8a84a1e97a528a92f0d)
(b 79
(k 0x1e31d1078794e39a462247b1ac93a2aac2549f839122d916ff11607391d150544932c31052f916888ea2547d224811d68a97)
(b 46
(k 0x10e40a0e82a7e5f1b41ccfa40853a1c812f8db15087a8e3a35956529ec103294762a5594e2b7454ee0a9714253a0e2848122c1ce0ea72f8409ccf62052f63)
(k 0x83a04692a47d20e84a9cff022cbb0d40c9e21a5d5387b3d4690e4811d4e689112538723e8ea97)))))
(b 132
(b 113
(k 0x4146510e45a0a5d1bca91ec6d0979a8971946722d094c50b828e699)
(b 183
(k 0x112992dc8319c87204791b497254e52a412e794c82ec0d12438ea409ea0da5d28c670a38e97d1abd)
(b 176
(k 0x9abd5051a4f1055ca4ba951b47b1e4bd2a4116652897a3692e2692a3d9ce449528d)
(k 0x11d3fd350aba282660aa920475254ab4b94e06fb496f0343c9730cf311b4ed3246a3a8596ebd395133f1358594e4a95272a0b31))))
(b 152
(b 183
(k 0xd69958c4bd5b46ac42358653cdc970ca3e91a58a1f0b06d4ca1a81986bd)
(k 0xda992c48d0a558a0a3bc2f61b054d51144cfd0b0ff9aa0b311868188930cf34261b23084ac66a379324b97a4249925c4caf53f2360aaf))
(b 177
(k 0x51a366ab729d051b44ec9f3c9028284f91a5d5793236a94196465798a4f88e9570d45455abe9d93e4698a57cd66e8298614f154c4bf94e98cd61604fa8e468ac342356e9d98b35415ca89)
(k 0xf325c310fc1e69f1ccbe49916828332352e09786c145f1cd12bd))))))
(b 165
(b 152
(b 175
(k 0xa1a62a712b57a3e8ba2a1329722c791b48929c53abef2432d42bd2e5aa726f04ca8d2e8a90647d154495ebd)
(b 119
(k 0x8386a2a7fa54af12f8a9aeab9fe57a3425eef5661a81a8689)
(k 0x44ac4993a42352957a4644856dfe994248687fcad3345e2a9fac65e7929c2630d2f93e4b8897497a27a97ac62aa311d9fa4612ea29ec891b4c52d61a7f897aec9b2f62a95)))
(b 132
(b 179
(k 0x895bc8c5ba2a83c5c29cb75d932f50898ea0e8a95ea2a7c0e70991a0e4596a5e82fadd1236a344acc6a2a5e8e95e55ce542e6305)
(k 0x81c7509455234441435bc74e94550542e7e2dd0517cf52bce9456621574a9feb745647011524695ef1106225294bd1a548f21ed295149f1cd2a51889234a52560b07))
(b 122
(b 197
(k 0x2dc3a60e8ed7c54e1a8ebd47796e3bd4e4b9f31716e7fa8a8a9d3290d78fad245889ab897a652e35d0d5391f41dcb05)
(b 187
(k 0x4fc350513e348ea0e6b727ca311986d14bd3da0a27d05204752652f3f12f399f3150955b839adc9f29c971b61b23)
(k 0x25a839d2a714e9493e889df152d50504fc367e47d2f4ae2a7c9de04f7796f0d918538d711174b7284814f47514e949ca4fa560e14f0711f4b895c7d174bd434fe0e430a9cfe3e97b960b45)))
(b 117
(k 0x10d1e28689517c994146d0d750e024048d3161a899f8468ea8f11246ade471d41c4a486bbd1e394a10f69517ca721a8ea52895b886c1c47e02e539e0b31)
(k 0x23e1a4bd0747dd27cac45061aac91694add051070ad62448ea338da458e622a738e9fe5e92ea5)))))
(b 159
(b 177
(b 113
(k 0x4666e33cd43f2dc1f99233a228711f8594a7899305)
(k 0x8faec4a61a8ca3e88a6a82a25171121763f15cef294874d4e612f58b7666829922dd0d3253d4152f53c5499a5e21c4391a519ca8945cc52968210e5dcde6b07))
(b 152
(k 0x40d114148929d0b3fc97)
(b 132
(k 0x2be1a98c448395f1929c954a4f10f68889525e2e85873869598a84154a9957845e3295414a52360e22e9ca54e14166301)
(k 0x11319a2c14f54ed294544a92eac84adac752260e8a9294f4b70893994e4b90ea323e72c166301))))
(b 177
(k 0xab8d8daa2c3445cab519625aa1e3c9ca1570d979f20e68d254795542870d51a256f23414375318da0a7ca9e9795578912529ca8c853a8cf928ab4cbe1b15)
(b 117
(k 0x4a4c307c9d63a6ea0b194454512b809ba384f92dd058ca249ca522dce132632a2a226ec8c2de069ca222730d8ca0b31)
(k 0x12aff91a3a9ca8ac90ab9c9fe3994b310415128d6494548d763d888c3c88c55bac3)))))),
(b 131
(b 163
(k 0x1db0543d0b45c4aa1e4c80e4d22689637c9d127894e769e7030d644d0d4c4e366a327694a418ef11076b8de22e94e47847be47d0ed3d9ad322068bb8d2aab)
(b 175
(b 161
(k 0x2077711f3c461bbc75091628fa0e789d49911d9f9e249a129d08b378a285c4c3688fbc5c6858831dc932344f68cec27f074bcee216774048b2f42d9626f8fa224991347d0b1be0689)
(b 155
(k 0x3bb6d114042f5a2a49214ed494ad1780a4ccc93a254932247793906202e59dc6447e428592709)
(b 141
(k 0x9888fa4d19275b64bd1986a12f51324e91a89906539661d49d1f48d12e939da12f1)
(k 0xa6a631f41c49a3e81c9d0909337a0e3bb9c37bc40d28941e3e98893c1cb325d2684b944b50398834a5c9920e26848252b4cc6072f1ca858de8ec7d1142512f3))))
(b 181
(k 0xa4c3423a34c3416307448d253cd4993c4be41c7b55bb4ff3343c5da9a99a43a4e90b8cd1)
(b 178
(k 0x893fc98bd47740cd1047e0243a3c6b9082252701234694656e2327d7cb8d13434818deaa834c7c7d2756ef3044c749d5ba1a2755681846c7c6929cab2cc2fa645b92645a063ba266aed)
(b 187
(k 0x8fac4769dc8f484b73c44d45c2de02719e2225da68a4c3c5daab0ba53aa2938734c9e2879621c73d41d014851303)
(k 0x4bc40dc676a0286d35590e35bd040c7096d9a220680d34873b559719fe931bc4bdda71a4e202653b50345d213344848980b8c97344ff498df35))))))
(b 135
(b 169
(b 111
(b 98
(k 0x3c63a77adc1ae3a478ce729df0144c83023478c61de43418db0d12b569f2838958e4757281ca0c7d1d4992b4788326993834a2c631ae5ee3)
(k 0x5ba2c9d037bc46943cbf4bce55b9f24f9f49304f1555a3d8d62e8ca348da598fa53a3c969c6539de3e96683))
(k 0x11d465011ac22dc67a88ebc50749a02868e3889f4830e32f839a548f1317197d2686906e50ae4588b254ad1acbe1c67888d1e2391d465013bc4be4e48d2f8391e7fa42e38187197e22b3))
(b 155
(b 181
(k 0x8491c870ba98ab23c6120e5789ce3a41d26951e27fa06395314769223b1f4be3227af13be126b)
(k 0x98a12ff3e4b3485191092548355a5a90bbd0714581a6a969b649a422ac226065fd352f3bc5591f254e652a5a478fe49c7632f5))
(k 0x1ff072cd0b23e8682563b032fc8ea4e4625b094154d40d0d83bd486a220b33daac891a4f5444e580a32ef)))
(b 141
(b 155
(b 175
(k 0x1c9a4772ac254ee930ab18cbd41d651d0894b91e2763b4184ac9c5d5148bcec893ba3b191e281a3a83bb43f91e45c8323d56889270911f7aa2e95a3284a3a979dadf)
(k 0x1034c53524c0eeab8c9271d37c8f09f90a3a8ca1224d0923d194d5f20ef1d295db0b2626f83e91eab40e1290bbc4bd3e8490e2e8beaca768ea6a988fe20d3d4650756a4311))
(b 163
(k 0x73a951304bb7ca33ec833b9ce4f4ad3eca34851313b7da5d1f0d1054b8ee0899564e8f1dc7f21dbe8e93edb0773e88e6d8b6349be8194aed)
(b 175
(k 0x6f41cab0838c8fa949f60777dc9d394a51d44d569dc34df27cdb21a9ea1e839e27f847e1a773c45b24d7a819b6ed)
(k 0xe54a9352553d44c574651e2ca954f46f41bec4192aed21c3b4f58e9f688a6abd27ca505f769264a92e438fe233115291eff))))
(b 149
(b 163
(k 0x85c9ced11d879ea939dd13043a7327599fe76c0d170ffa183fadc8f475668b9dadf)
(b 155
(b 175
(k 0x8f94310cad93a9278a62f542d1b11f21e2e85a62569e2ff41c0d24b8f8be43a1224f0122c7721d26e5)
(k 0x39602b74bc774b50341c23d6612f8191e2248b49acc254e67fb94df5b8ee4fbed1704fc8d2a49ce51cd5a6f91d438bf2b47506d1ce065f9be0e71d8fa24872756ef5))
(b 171
(k 0x4d4fb1da81a7d052cc9721c8f10f7a9da789ca8ba161cb051a60e6f9720bf45bb55937d0911f79c2c5fa6e84acef544822dda2f9dc2f92a3a8d293226df40c45a066facdf6b7)
(b 175
(k 0x23ef53ba0f4d07d2bacc3382264669274eeed096c1d266f844cb53137dda87)
(k 0x49b94f121c40c874a8fa3aa3e0fb5991d124ebd41ea279724749896bed0b3b91aed045cb5da43a0611f34834bed035b90e3f93e9ac75eabd)))))
(b 187
k0
(b 153
(k 0x24c5d132cd0f49c76bbcf1044c0d1771a1278bd43fd3a12a7d2b48f40556469124350f534a69ce80c9d66fb)
(k 0x23f053ecb724c49880add124ca221a493255113ebd447e027a9de869fe79839a55f62f82fab46b2549f88b94207053ecd2398be888469f4ad2645f1ac9d225039da0eed)))))))⟩⟩⟩,
⟨⟨⟨(b 85
(b 111
(b 102
(k 0x54def0f41c5b20e87a16a145c994bcb1)
(k 0x21a6d194b14bca91c497a441d542388be263194bcca7e9ba9904d9d4e6329067e9ba47a9c75a4e7ca5e83a267e85ba9cbd2e9063ad8b3850729c859c283c34bd329ba89))
(b 167
(b 186
(k 0x46c9c2364e4e8be4cd7d470995aabea3afc2fe4f4f02a97d0d4c93a2d49d2650d44cfc436b614d1da2c552666256d5351dfb0f)
(b 179
(k 0x93a5a95c2ceb4c4fd48c54e7298a46b5a0b0f1129a94e91896d6e9f07)
(k 0x90b7531093c0e62838f3454fcd343c4fe16262a154e1e9d27e534dd14d47cfe06afa9e3753f85a262853f29e0f2910344cfd4ca1e4493a71a6a11b0f264553867225644a360ebd)))
(b 160
(k 0x9aa364ea0b3123c4f60647a324f62a4ae0add050c64cda188db34f3414baa3c9b98c1c13a81b350f45652ed23697887cad074bd4f48c8f46cb222a994d5054ad7a5c48f455370d)
(b 146
(k 0x9d6ed4cba8e66e93a438aa3751e35a668aa0b2913a7ec6d07105989c68ca7a09b3f54e4794248cf4e346c244e7355ba9af3)
(b 174
(k 0x5f38415d42329262263696add3d1dc87454dd20e6eaf5051312b8c22d9268f053c14ee1133147a324c45f3f4dd26d6ef3)
(b 104
(k 0x868fd3543b8cf33b5151057997c15dda1370755cfd79a1e0ea572244c50d799db6543ce6b707386841eca99a2729769c2cd)
(k 0xf32742d58986a0e6d97c8f2f4869c68726ced06e9c9362f89ab742c49e539226693ae3ab9da93)))))))
(b 91
(b 167
(b 186
(k 0x8b1514ca5c8f144752a491284a296a2aa972d652665474ad5b5160a90a1e650972993243c997e89a09a8b389228d)
(k 0x570ae469623cd14ad12343d1a2984cad52143d0782af4968a669ae2256b5544fd44d2382c354d0a7a692e25d27184b122ca71e60a56acc1670593a02aa8a7a632785a56758654fca7404b383a2729))
(b 175
(k 0x20ee30d771a0241d214050b3f4cb1b44cdd4c46ea425aa067595a6da3c2ad6ace9271952d28616bc95b0d1036e8b2968ee56acc40e62bd)
(k 0x40c6728d1b43438cae56a1a16a652b50d28d212f97b3512929a1a8dc5432906388ae45e1a7e9ba599015eaac9ca52909365a83cb74ab46cd380a1a758449bb032ac7521aeb2b6628f)))
(b 97
(b 67
(b 186
(k 0xbef3aac1d2b36cfd44ccd1fe79b8d012ac458aa9acfd26ea280a1ef7)
(k 0x202b52ac792327ba729699a8aa8a9d3b48ca027b9165aaf44e5eea68be84a329aa2a55acc558d6aa9da1ee2b808be0da8f3b4b72ac715a85545f32b34ab45ca483844d1f39534ffaaac226e32f3))
(b 94
(k 0x53194970fc773345f0ba9d1ee769fa2eaf4534da5893a538f28f)
(b 112
(k 0xf2bd13c6717cb320ca90e22884f46cf250a7423279af4cd1b8ce4b8be6d)
(k 0x2dc7133467244b30ca59aac1ee973297c08b71aaced3292e9a9e65ea2a0bea12256e8092d50d011c4ff4785abb48b484974d5392adee3311e2428f2dcbd09929cca4eaadc6465133f545595e717))))
(b 67
(b 94
(b 167
(k 0x93a3c733ad153f50d4e44a67296a7e93c1c4b8b20be974c9225f8f31b047dc53639b029c88b5649d09b5ea36458e64f09d25c8bc1a8e65988bd54e030f)
(b 160
(k 0x23d294b51b23647a0a398be96cc45ac34ed21e47a6cbd)
(k 0x10d26c8ba0e9f8ad2f61ea123c97a0225e8bbcd1b8382da3dba5e9157696f49d2f7ea57031fa7693a6e883c8d1b7993616add20c5f26d1ed7)))
(b 112
(k 0x793b41e65d3b99b0326cb725c2d82ea3c9d3c96e4d8712252ef702ea0d3a23c97264ea20e85a2e9d22c5546cb3134f2d70ee24e8926445c3cda2688ca646726cea4193aa1)
(b 100
(b 167
(k 0x1de624d93c7322c32a9c7912781a9ea39d6918f289b3453516398f2359370f022e4e65a8894c0d3d44d0f6d859a1f034353f127a6c6e6297)
(k 0x1db5f19a709e63ba027e85996dbb0314343652eb26c668f26d97eb1a9a1e4833751e4c5133b5234f515465174b936d707d2f9fa76a1a10139ca50d66a2ea1155809d68c9fa45d0316dbaab))
(k 0x5b48a3cab25c25cce4587ba1aab35d1e752f45d))))
(b 94
(k 0x27435cbe0398be991f995ee97284f312d4e84c93af7329dc28d1b39942b705aa65ee2fa0abd103448c2829d62f8ea96861224756b8ee8f)
(b 112
(k 0x1dc892842fa0ca32dc9b05f4e96e66a06970756b8b68f)
(k 0x12e89245171128f11e4b9e60ea97224fd8d8f20e6f723c7535c333aca10f74baae52156752762e0ef391d6ff40cfd534a10974e8d65a97c0d62b4b96a50aae0a99))))))),
(b 113
(b 97
(b 71
(k 0x969fe8b25a4688d1c52e7fa745b4248f)
(k 0xf246a3c6d05d3dcf2c51117b9da0f25b1ee62bd097389427681ed7af71de629d0a1234ee5b91e3383ca75c62623b4b84d3dc710f73c8ee7e8e29acc57a4b))
(b 67
(b 197
(b 99
(k 0x23cf23a8e286b7c15475435125991e5b0794351b3693a11725a645b3a8d6a1)
(b 104
(k 0x41d3a7b224551ac3951a3b8f63c9fe4e9cc2a98a3c87fca52d3693a8b)
(k 0x45912db29c991d422d3a3994644a1ac30774c9ae6f89a44a1a1353a1dd03479e4b721a6f8ed43473154a93b897a74a326872bdd2f7e9ae8d)))
(b 167
(b 204
(k 0x23673535254e51113aed0794eacc8d9b70d)
(k 0xb3afd46566da9e83d35254a483a5a8da52808db4065692839a647523c8925e4f45053e0e79264f61e51248d1b49cfd1ad1a434a74051e142fd5bd532cd173912976846c6dfa478e22756747))
(k 0x25c772343f51b03046a8e1a59b7c0e70d2f51a07a97224ea4ea8422d031ec971dcd7275da25ce15cc5351d1b88a0236c2730f6da7f0d22d016fc4c236220e6991ddb604da19fa50b8ca8c34f709)))
(b 79
(k 0x76af5132cc6b3150d0993c93a5e92e1428d25c8f2246b37e4f45025a653a598ce17cc52ccc34448f4b8e63f4b3444734ad277186dcb53f49d2b23693c461af7)
(k 0x212772346b23c970776d9124786d9dc734452e35a4280bdc1dac53b8d647a12274a17184c53aa12348f55d118697a2748f38c4f2dc13b29a699d054b44e98a599dc3c91a4eaf5ee7b))))
(b 105
(b 197
(b 67
(b 95
(k 0x8d594691dc850ee77c0cab1173c8b22e912468d2df)
(b 77
(k 0x101274773b4b3142ef2349746c4693a6b9bee3)
(b 83
(k 0x8930c6926459174290b26d9e4a92744e8aa429124ca84b1)
(k 0x889c40f2a1225be24a5990edf1daca0bb6ca94048e9de86842a24df04e9e62e348daa17194c40cd72c88b6d8272f46d0ecdb314ef43446d4571a3a86a06629df01509565f))))
(k 0x17c6b13cbd718289cc5d17cbd3b8591a4771c47947a4c35827526598d6e32f97a3bcdb2f4b3274ee7b05f4e966284ee1cdb61dc711a4794051e87))
(b 187
(b 149
(k 0xc556517404df0ae498e6214691e51e43d0c25c6f23dbe2fc3440c728090ab3)
(k 0xae6b0571da424789d23cb345855a2cdf444d6e3073aaa865e8de439565988d40c692ac08d72c6eaaa198aa12f80f33f6fdd48740c692ad1f01))
(b 177
(k 0x1434e8e2949fa36d66e30113332bb6dbf0d)
(b 192
(b 77
(k 0x2cd0b0149442bb489234db2742751b2f9fae3)
(k 0x1dea121d0d0854483da1469509262cbb405f2ba34891a5424993a1d966e310d3791225cb338c8d2b92643b6c2730137859b6cd245a3c4c912349262d820a15162c82650b0d23c9d24db677))
(k 0x236359bf01286db5552510e5e9124b8d64583ca75260ee7b4646b4045ea7ea136caeed07b36e8a202a136d0f53cae8b91f0d)))))
(b 129
(b 97
(k 0x16ee326271bdd1916e838134e68b1ed41485c64c41ae62459b51108d3887eb94da0f44d4a8bab8c97989cdef1b10f388be8384acd67117dee5092a9d)
(b 99
(b 167
(k 0x869ed3f4c52922c2564e86a5222c7b98a56730f21dc3b4c61e939169d08593a42989190ec6315d2958531458e60d68522c7725895214f6b3)
(k 0x41d191611ae4e90a8a15c871ae628cb8d2544c42a06898d64e942ed0285da7b939be8ea630d))
(k 0x11ce67b4b48521c214ae438ce3b876248d645a841fa754490d3d8d60eef7435320733790f014c51116d0d4a81de0e7b0e33d9ad192550121d3aab)))
(b 97
(k 0x1c46b6da74254a26fa3cc5084b8d1d6d8f64b8be1cc9547885224791c40ed0a25d17311c642a541cc8b98bb58ab712d44d162d85092c952247125a771cc5b98a2216e4b08c5b4b4777baf51b)
(b 93
(b 123
(k 0xee571014b4aea110550c4c818970791b4a639a855b2bcc421d591192753d471c95b18e5af7)
(k 0x166f721c7738513404988e643842a5d6689b6c6f3142550e4ba3a0d2712551e38d134c51d3b58a0f643bb4e32ad134748f59a36b7))
(b 123
k0
(b 149
(k 0x4aa148725c4aacd090953d89523d0e5991a7f834bdd1d4b8ee731ee3fc3845f2253f4a9324bc34ae479c60f794a54b34384c51e711dc5f14e9d13412f034adee98acc565316f92e84a4e7bc34f6ab)
(k 0x142e30a198bdc4785350a7e979c30d))))))))⟩,
⟨(b 125
(b 99
(b 167
(b 116
(b 85
(k 0x27f731852755c3ca1e309ba91a5693dace10824a9c27aa4e8990c1b5a693a270313d93a7e87a464aa264e9a68aa52ed)
(k 0x1f44489ecb4953b5272ba265aa046b2467092a628f2359bc41dc2a698a7aa2693096c1dc676a1e81a8a8a895c1cf549c3d5130344dbe87))
(b 108
(k 0x1be4aa34bf484ed0ca3aa1aa79ba769bc1e6429344c484d6219266e8ea435da70a2648a067b)
(k 0x2049ea12742253a8707b4ea1a94bb49f8499a4ed43c49d6a873288da4d0f2b91b43d3aa91e41d4875083c8ae43b7ced469c6549224993aaf)))
(b 159
(k 0x8d047a354e519124e8ea4098a0793d8d30b39d0359b74bf)
(b 155
(k 0x29c359e651843c3c6f1ed665798add090c3cca7993a5187aa1c3f4a4571ea90a8a6f1ed66d3)
(b 117
(k 0x29b0d274c51262b90e4ea2e62c948d166374b344eaa5088d2ce4a4483dacca19a9bc36851b4531554ae41a4a9a8f68f)
(k 0xae8d18489a9e1ca4d2f1649d3946e91a37926a7224bf0ae49886cfcbf24d1321c7b6998a0ed3dc3d2724ce70f7133f443ed676a3a92a1dbab3)))))
(b 95
(b 113
k0
(b 159
(k 0x28c4e87b6ea5e709464a8d2a72fc75)
(k 0x7936cdf214dd04a8d69d689be37dba51a9c226571b9fe709f243843a74a13fca76f846c3c35936508204ae37c04fd4950d51c9cf702ba757e539423dc4da2b5)))
(k 0x11b7ba44a310a519ee6e850b953aa930c28a5724c6f519ee4a8a29eedf4250b3fcc322d3ab3)))
(b 129
(b 99
(b 167
(b 112
(b 116
(k 0x1b4772541ad261444518c4b3baa4164ee2a92a7b0631ec4b76905464d659cbe85)
(b 102
(k 0x20a14711bc44e7e2c3211ed1187a364d9e429)
(k 0xea34a6c4b1ec4c5be2f8754d9a31b06993a4281a1ea28ee498be3787e8d327242e51c479135a8c3c499423a92a0de951c4d23ccfe367308d54d473f52b7288c942ed59d2b164293f64e89a06e7)))
(b 116
(k 0x18cb506f42912478ae812747086f15dda20a6f5344b19c8f35a642b8f2349ea930d649c54e0687b747976a0a4aa260eeed2545123c6b35d3a499c27b)
(k 0x105378739bc3f12ce34697e3b499414a138caeaf20a778f639c6f26443d3a7b1a505435da479c2b525493)))
(b 155
(k 0x375212bcf349d311d48924ca32a47b1aca12fc17d0a24a3b2625f4b5268289897c9d1cd054754221d271bc73375bead)
(k 0xd22b8f635926dd027526778ca7aa28be17e1a2cce72846b40ddaad2fc49536358474ee6f495da86932b5)))
(b 117
k0
(b 95
(b 142
k0
(b 182
k0
(b 167
(k 0x13a79037cf53a7e9ea3aa522b9c282952242dd57843d2a8da4e9d10f41d3aa79126ec84e159b8cd1)
(k 0xb30b14d93a4c952dd1d4bf13149887484fd07b3c90eaf1ac952a435e422c9fa1bc7b15c93879ca85ac5ba5f942e3))))
(k 0x4c536b3284892fd0911b40cdd4251d4dab4d31264eaae969be5f9425791d2848537c6b4b55ae3))))
(b 117
(b 149
(b 99
(b 167
(b 195
(k 0x1271bd329f9041bcbee124d3d24685a0649a1ead1264093a86a52ed04ccfe528790f1a5054352959a3687)
(k 0x24f0d4953146c8f059cfd27709da72a1e4ad0343d1b51d5b3d60a6524e236992cdc287887d55da2cd5a478e50994ec3d0337459ace1f9673b50d4ca6247c9e0b6f))
(k 0x4ccf40ee3a8dd551920651a2676849d668713d069786bcfd2746cf93b52d25e939f28995b034cc9437c6f4c9465691d4b5454c52f099359f251c94ae8f))
(b 182
(k 0xd72d28ba7edf26a98a2ea140cf72863a942989069aa5e92d14ff)
(k 0x4c481c9d254d4dd43c49e1692a627fa86439ce49d318bab429f1b98a8686b844964e6ea626ba072f043cb662949fea2a1e6ba1af9)))
(b 171
k0
(b 163
(k 0x6b4347727c94938de9a9d696bb40f6b356a4219c7b4d52d43ddaf724a73840d2d419fb27083a2c4ceb809be22e97a1edf34e1a4850f46c9ac4dee8f)
(k 0x4f50e6b4b43189e358b33d8551bd1ead0b317cc62791e2a34551c8f4f4c535c149690e739263b8b348d2d41535434f6ed))))
k0))),
(b 167
(b 97
(b 119
(b 104
(k 0x49e3751242948aeed02ba5d292f4ca076691ecf220e6951d293691a48b04c5032a2c9115c978d82bd44e34265212c692357a0f30f62cc415cf2458f695)
(k 0xbd22c7e9e43f636910ae48aacbf14f6d9da7eac4c1))
(b 113
(k 0x379acbd25c15d423c92e5ec4d310c517cab23eba949c6394995eb849c8ce94a5a1ea9d4b8a3d454557422e5a878b7314e4ae23577264f51e50712e458794693a4495d7aed)
(k 0x102739da4ea268791a08d328f67a9ad291ceed11a34b849544c94830c6d0342d07708798995d4ec12f44790f4a97a53dda899fab12aa1ac949c48f1ecc570a620d6c3113a8a52db43cc54a9faab)))
(b 113
(b 82
(k 0x25b0b3f451d5396a427ec3c59d429093a48932122573d4b9a16997695370c9c4b80be9d72a4f674360aa781cd1a8929d6e27e992348913573245c31b050a664e514bd4367f13)
(b 102
(k 0xca974851320a7924e91a363ca428d0e390a262b96686825e8e9915dda6f1078981e65a5f19c9caf449ea283c360a3597541c6b0dc67769c67b)
(k 0x49c065358ba8995e7e0769acae653147d93a6446e22399fa16e76a5e4e8d41c59a6283a4291a528d883bb65a24efd71888b853f3b4f546d273f5138697a7b)))
(b 125
(b 102
(k 0x5755c4c8d0898ed154b84a5da974850938d4e2374d559ec8121eac95227f134acdb195533d5663c91a87)
(b 110
k0
(b 111
(k 0x20e709867b22c4f1ac6f2049544c194df358b629942870225fb2743c53d4253c6c9541d6e4088da853f41c95709ce0ae9392244afd0f29e2675)
(k 0x15c4b8f244a1c430574b8ce48912428da7b1bc0cb2743acc8b075258de0ad1e7692a7a91634a2646ceb44d070958d9fa839ce899d4f6a7))))
(b 129
(k 0xbf0899ed3a0f5768768fcf69d1a52eb32048d1d4a102629744ce67693144a0e359ed42b72a470a2289a025ba620ef4ea53134348f07ea84eab7384f6ab)
(k 0x1da1c890f28d94e449ecb3184b118c6b089c9d0fa8a6216e891bc57434812743861a9888297d31449664c5134e9edb6ab2f4224f6236951c28944cb723ce72cc7b559525e93a8b)))))
(b 102
(b 182
(b 153
(k 0x58c849325c3070d3da0a62a2e4caacaf10d57962629b66f)
(b 125
(k 0x15d174a49712953a2e930e759a1c535668a94e558bd3b61a85839e433f2851b4a53149d2b45dde7b)
(k 0x599e4f64ca8c9722cdb29ca90ae3da2213f82bb5427fabcbf10e6195e0a7a6b6cef42cf662aacbd0a11e55e6d9de10f5092eaf7697e93)))
(b 161
k0
(b 187
(k 0xb35652f71a1a80b0c143014450d36c6b3c97e5485fb7d664046b2846f41556a30635f92a4382369a6b254a92aca321cb397841d67293d48d90b04bd)
(k 0x434f66da0aab0db86a0e77895a430f2fd2f2cce746d0771a8c1c6ef97a425191a0b385a0ee336ce743a1ac103ccbd1b414e724e9ab1849bfce390a16af))))
(b 97
(b 182
(b 130
(k 0x13f50bb45b97a2fac48322497264a72ac4d6ba3384cb857a1dab1265fe5592eaf)
(k 0x6db7c1b6ab304afafa9b1b11e06d4b9cd6e8e9865398257ca425c9157982349125f9462e8991c489174835593f1751753834b041554b9c1da57134951d51750898a52ed45d5e3d841bb562bd))
(b 158
(k 0x224a3304a11e4484f24491aaf2fc24ea344a9e5f956b7)
(k 0x2bd1a5bc6c3fd5e60c1c28dbe41d2d21cff709f2db3f455855be495c3c5b9130715e558e74f4be5253855a8caf07351956b74863620ea1abd8ae3)))
(b 113
(k 0x8d1634686da646b3069a5748441ce73f69a29b2741dc63996616ea13ae1a7b)
(k 0x10a1194e86966399ec87071a14991dc419b65730441cda875983db9cb3434c55ba8c12adb146c130cb72b9061aca128c830a6b9c8694b6cb74381956e3bd347e9ce83b8c3bd46708ca5bc34f6ab)))))⟩⟩,
⟨⟨(b 135
(b 155
(b 169
(b 112
(k 0x2dc6b11c1ad324a91a67044d94c649876262b0ca52d524931ac4e5f12d94895c1d2f4c5ae3583cabe222ab071adbe570fd4ad43949be548d687)
(b 92
(k 0xa6add2f4ad2346c25e5dbd9429598b0712fa9a4690a56f9)
(k 0x11b2f43d0b45c41e525398a1432b50d078b91b6307d5f90246a5e4c8d3271425b9fe398ce558589a4a72fd3c49d462870749d2b90a3685883c5d2b544af42e5e9d)))
(b 181
(k 0x4852f0ad8797e74a3690a3e25e9d2544aab62eff23e97a7a4097e0f2a5244a724e42fd)
(b 92
k0
(b 178
(k 0x873a5290ad9ba5e4ad212b4e94f652ff3f4a4a4298a7a2753d8b8a7ab5f274850a95fb4d)
(k 0x7fa445d2548d2642e97f4d1820f32f21d212fdfe509ce9d12b47d4f9495e9084c99479134b14ec6d234a97ca4c3c9563489643a5e6f8a1934ff2545f49942ad)))))
(b 169
(k 0x1cf4d3fc43a0e98a567e8d6899fe21d12c120e2252d51d1749dce98adc4d5ce4495a29a93224ad14373aaa874c65a4c5fedb226449f29796e5a8af2255b0d)
(b 159
(k 0x26ef547c52a0a97a52a68ae7fa1a6398288cc40569762e792cd1fa082e95a79979124092f88c1d0b)
(k 0x4cbe4bf41480a1a9e824cbf44cde9a535352060e82bd48a9374f49090249c1d05455ea86b7cfd))))
(b 131
(b 155
(k 0xbaab4448154d2320a74986399461057f975570b117a0a1e57a5223eff2c4774460a5092f22477204951cca33e5569d12928d6e10f7cc5d568aa2293)
(b 159
(k 0x12f445151b4444baa99029da0a97a3e23ea72ad154ad1935e1689)
(b 165
(k 0x22e85c14c340cb74349f09fa0a1625f0b3960a89)
(b 161
(k 0xb749cb541044cdea641d272bd1549cd481a82126af127a4a26b3a266a8fc2c8393e91a8a57a2b1114d5a85ac9d1f4495f05)
(k 0x1052d52f42d0745416f070b783cd5ea8aa4c1474d4c441d372ecb485c150d7a9fe979ce89)))))
(b 155
(b 119
(b 169
(k 0x10f508d28b0a6a8c6e7f90e55a4ca71acc10a7608e6a29d2969fe29c7355a2467)
(k 0xe6c10a7a44e6a0a769392a930f2ad43ca70652946b1fc61489662855a5381fccac11743fe5639a6674ca43a4733298a1fac13d94947cba51d35130b1fe6894305))
(b 125
(b 87
(k 0x4f682ff28d59074cbd3a499474d1d27f95ebaa7b113b4f92568b93e13d399fef93cd013f6524ae22749da4bc47dda51ba4c35269b0b)
(k 0x44a8c67454730596227374a9416dd29094a8b8c2338a707942c862da5288bfd0f184a34ea7c4bc877d897a1c817f9f23d887c5c813982ea554e25f0712f7f94f0b3e512ab))
(b 129
(k 0x50ab461454e9043abe0a2fa945363e50a56a0a927486b8f60a8b9fc1750b4489520493878feab)
(k 0x216799fa8f9f2768d250a7d4523e47cad37cbf39cf38b895bfe22769fcab047e2e9d7fa427e95705))))
(b 159
(b 125
(k 0x72a8ca713d33a1a7fa7c42e6e8fa8283a6a2ddf6889073ec2fd0b5ba2297d353530cee8910b4462a13a889e489284953d60ea5)
(k 0x534534ee4395698a24673fd0711576a6283a3280a1a20a8952b0cdf))
(b 119
(b 141
(k 0x235051fc7b20cb310d55a0a819fead42c42e0a7da1a46847ddb053d50d3fd072ea24a5)
(k 0xed45d2953439beca3156979f65a82b5165d28c7f42cee5f9332acb543c14670937a844c2e0a339828b92d42d2f30467a6a0e2aae74f5312d467305f6ff))
(b 111
(k 0x14d3fd2f4ebec7ca0e8b94d2d5f69782fc8cfb82898bd4c142c33a0a60a2656bed077fa2adb30c44df68c88945c43841b9d5a8796a729f2fb1fe1ad1)
(k 0x3b48947d2b465174350730428b2f43cd1769ca7a9826fa1aa53ed15))))))),
(b 155
(b 167
(b 97
(k 0x25d072544c4e6b490f9ca5a55adc0ad9f8ee369cb851124e878790fc51d6707204e10792743cbb21)
(k 0x8dac291a7287a0e8cab4ae8b23cb72ac21e954153a5b82c24b2392eb71dc5f56882a3d567b0952dd2ec11213992e8284ca2cae6e9821fa752b4612344d20a90a0e27a74f6af))
(b 152
(k 0x478f6c35242589d3d916ab0a32ad02c110142c4f21687ab66ab2879ab64a2b5567688f42d2b1625692a918e30f2bd6e93)
(b 142
(k 0x3d95eb3274ab2dcad18217837902c1a28ee42ada089558d48f9891749d0f2ba8c839c257a4a2781bde60f17477384096851ce928f569560791a52a3897e44a8c44abd2d3fcad2ad6e93)
(k 0xa3444ab0867b22c1a6224590a3ba8a968f65712ea48b755e0245a5ab2a4a88956930773b5420a297d426310aa292e575254612ea33d91e0a15b8ef574b455de650a3d112ad2731))))
(b 141
(b 167
(b 112
(b 95
(k 0x5444b0f29313d2d40c2941c9724a91a56938909549796a1e8398c1552e2d8f24ea062e88d8c45f469567b)
(k 0x24c970874a9262549350869214951eca14b94c4290e14c631c5162d8ce5a8e6254f65597c0ae854b84aa84854396a123729664ba0e87a5471224853d956b7))
(b 119
(k 0xfd284731dc8b25d1a599625598c469621a54269abe4b8a68292a55a1c3a86134cb11d52e439165f91221ed34a91a7b)
(b 111
(k 0xa127c4c9508f3da1f05)
(k 0x3752e812648f0d23ca4c20f214e92a485052552e4c9ec44ced285053a92a25c5721d3a1ea96bb5133f47b23cdd2cc5749ac426d7e8989b4f4b144d0e508932341a4f549cb5197685098c9921e0ab5))))
(b 117
(b 119
(k 0xd285569d660a5c059769fa8d8e966448c686a6c23d1aa1)
(b 175
(k 0x3b4a1024e5581a65ba50a1aa293a69a2683037a0dba809428f)
(k 0x86a0ca1304132ed969825097c9318286a0e9ea268ccd49b0934d849a64ad28506608be0ad508ba42926831dcc137c94127252e9fe96a928ca1a2063490a6f24d4956a7a26b013050e8f)))
(b 112
(b 95
(k 0x103096a0e322586ec94c61bb05494ff21d650d10d20d13508f60ea5b9424f55a9242d1411b27419ba4a94293)
(k 0x4717c9528519434974147b2ac4660a0de508975925a4295cab92a1a0a1379a47b214ed5244eaae8a13d074052d3b526830f615c7b4b90647606a48dd5591a5651303b6ca534b485439571d51542b7))
(k 0x29a0aed434c12ac15d664948f45447aad2682c4cb70f63f49541c85559264ea02d308510541a64b72549d23c9b0867b0ed3791e9359843a547527412a5792a4d6207b2751eb12549924d56dd))))
(b 117
k0
(b 129
(b 167
(b 161
(k 0x42a5d5a46932578e63b9826313621e9925d5e8293a10a29a46b4a72828ce8b5696e57)
(k 0x2356e9b2649527422cf62fab42dd2e56956167292dc8d4d83ca6ce12c495aad354e4b0ab449a725892e55adcf6ef2bd05))
(b 161
(k 0x5349b14d81a64752549d3d4b72c5052848d1312f845add0e4b88711d5b8ae8b2bc7796845cfd2f48498a5d0f81815e6237a8c972bd1d45622ad)
(k 0x2ba8c9287b475562f9a69b11c5308792e876e86f49956509a6c111d5995a4694249cfd464e734c44cb295b7526b70851dc8b21cab47455add5a4d9820f64ca8cb73049d2c495232ad6eba4af)))
(k 0xae3d9124ea0e8eabe7aacc75)))))⟩,
⟨(b 161
(b 176
(b 94
(k 0xacd040e64d5c92a32cf443972a59d446d217d97c8b0875ca7a9697b111e65a8e64b94735)
(k 0xeb631265d4dd2126c1d5761339a9952140cba82a254f1e42f4875c4ea82855ca53556487414ba951ea2ea0a7da7e518f69d0952e8da42d3317596ad))
(b 212
(k 0x34a76469ea96c0d0109992efb40dea9dc54ff4a41128d2686a5c834c84ad4a5970b25a9f95aada2a989ea262553d5f632e530f)
(b 185
(k 0x1eaab11b7d93a56dea85d14c716c1a4ad2d91a948ab4e9ea82cc53905edcdf69aa429fa160aa991a45d236061d49d2a4891a5973b)
(b 131
(k 0x2224bc0d014150b21e85cc482a6b15)
(b 122
(k 0x7aaf68b0f13161a7e7dc6c4ff060d2991b495226a621dea9884cd9e7703)
(k 0x1df213fd41415153ec9ca0a7acc44c60a4ea427d9476113b8793b8da16529ea1fc43a22969e6518fe2f9de3dd14a52387daac286989eb0f46d569d2e5050b9829f688a42a09213da1cd73d))))))
(b 131
(k 0x2b3192329ca630528c41cf2778acc65070b586cc51582b0c222b583a2a98891c353140d172b294c1d2a4c4ef455463c9074c52b82bcc9c8e68ca52246895149741c8b455464ec974c5074560b01)
(b 111
(b 169
(b 112
(k 0x14f097c8d174a9ea3d8ef19404465962aa7e36c1c1b6a6519323d9032b)
(b 98
(k 0x25f4557c9f10724a5e40c5c979365e883cf4ff25d0d28e8a4cd2353d2b57eb269)
(k 0xd69d194194757aa361eb191ed0144adc8105ed149d5d8d640a8c9913b5da9e98844aec650cb9d93aa79ae321949d1d51732e0e1029d1a46529e572f)))
(k 0x2552b2dcc33bc4ed594a53d2b5fe61a6a1970f46d0b3fddf1909ea0ec14a95a9590f1113aa09469a8ae869de2530724669394a34a8868f44aa6a869df1707b368ab2b12a4b9de86b2d5b01))
(b 101
(b 176
(k 0x7daf49729c53825e2ec12dc7b27d2a65912752e41f6b73083daf52a268f51b44d3ca341fe8d3a5f64793ead)
(k 0x237293ecf50537fa227d9ac86a3c17a35d4df6808da12180ca48d525394bcdf05746a76fb7f897087348d621d1a5686a96d66232b))
(b 91
(b 176
(k 0x9e9872922a86a7a90a22829292e4ad306b2df4c421b2f2ba7a908d625ca330ce9989260baa71d49d22453bd42544635a3414d2a35ab6b222e7529c8913af507b5e87e2e8a651a342f4f651ab68afb)
(k 0x2cebb7dbd4256c123e5282ab298a424353d4c44f62e988d632cadf6ff25711))
(b 156
(b 81
(k 0x3bc5157a77c04f53cc83a56ff079cbe6a90a5212a69236b30d)
(k 0x17b013a4f33bd230a39aa529585ac64a3b0c343a60e80a0a77877c852f4161b3921a9592ea2a631121a24ad2a4a5674a22ff1595d5313bd0579828e2b2b484ef809fe15b074ad31416225f))
(k 0x3fd3d4344656e80cd44353d5e8f21ff0d224bd1ed6e35bed11))))))),
(b 141
(b 175
(b 185
(k 0x44af53f12f5ea7f811ff3146c819ae8da7e4e98f59)
(b 194
(k 0x937fe7d792f4b0a72b54f437e6a94af29ca7b810577d8a6499be242fb41af36d0879e906908deae8835e92f5908794a1690a7331)
(k 0x98a1d1f574d74e45850e52d3b8fa867d11c8b9e2c746cbd1f694b0222e5720d1f31c972f6b237c833f851de6633d)))
(b 171
(k 0xaac5cf12555921d2112f46de2107692b51950e565b820d5b194f4df2dc931f4878bd048f27a4f51195ab212ba2ab63290bec46e9695a86aca2e11f1756846d3d6e9096923d0f29)
(b 178
k0
(b 169
(k 0x4be6a359592f6d04aab5159581a55b458caf55d11545eb23e88e4bb2a0ad13a5c8327cb082986e2e88a1e8a0f31563d2914f1743d1903da54468caf4a2a228c86d1e61e8aab4af3d)
(k 0x10ef146446495455451dc4731c7d8896e5ebcd21)))))
(b 146
(b 169
(k 0x12188cbc9929d453fd051395165e539ff0d0a78692e4fe224da9e998ef51642619569cc8c5692e7f8920af3d3bc99434ff25cf31714510d8f9ea1a5b94611a87908de9c9368285b90dff0f)
(b 173
(k 0x1d290c7d354cc2431f42cfa77aa6b990f5dcc41355ec863e56a1f3f15753d614a64286852adb214367e8fa1f23)
(k 0x4850b2429496aaca2eff43cc34144bdde959728f92e0bea3464c3564ad26d1f919fe94813d4fc7cf2b9254ad27a86a3f232421e4692248d9e82e9ec8956cfe221069ca5eb94c60af3)))
(b 131
(k 0x1394460a61ad5153fc2f4d28d834c8c8945d15518f248d1516aa2a62448f30d978acc35294e5154c60af3)
(b 171
(b 169
(k 0x9dc64874cc94a623ec3c9ea9e264a7a195ab1a1b1710e8b936b3a42828ca485052b6872b13b9ea622534f4450d7893d4354f50e2e2c687111279162f8fa55e144ed0c4c99211a873cc5e572f)
(b 120
(k 0x12b979e420a6b37a9e869051ae42859f4b72ac9c85348443949dea09416fa0a87)
(k 0x88a1c232ef3e90e9cab20fa9750d1b4be5282cc42532b438d290a8282ab23048f4acab26dbe8ca022572f505014841e65e90ca48bc14fb15)))
(b 175
k0
(b 111
(b 181
(k 0x10d256beada869768ccbc3ec7d20c65439de44a6e8592b3d09fc65de0f73d435f6ad)
(k 0xd2264958b98a56a62919454653126210e569b47517a65a292a3ecf61e4e5814c41476187ad2a0d161afb46d0b40d01))
(k 0xef0ef1df210ad868ae4394ab28d72f456563bd0d255154c4fb114048f)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x80000040050100000000000000000000000000000000, 0x40000000000000000000000000020820821a00c2082080002002000000000000000000) ∧
ClosedState 279 (0x80040050100000000100000000000000000000000, 0x40000000000000000000000080020028823a00c2082008000000000000000000000000)) ∧
(ClosedState 279 (0x2000048050100200000000000000000000000000000, 0x40000000000000000000000000000020821a00c20a2000000000000000000000000000) ∧
ClosedState 279 (0x10040040100002000000000000000000000000000, 0x4000000000000000000000000000002082fa88c2080000000000000000000000000000))) ∧
((ClosedState 279 (0x80000040050100000000000002000000000000000000, 0x40000000000000000000000000020820821a00c2082000002000000000000000000000) ∧
ClosedState 279 (0x2000048050100000000000000000000000000000000, 0x40000000000000000000000000000020821a00c22a2000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040058100200000000000000000000000000000, 0x400000000000000000000000000000208a1a00c2082000000000000000000000000000) ∧
ClosedState 279 (0x10040240100002000000000000000000000000000, 0x4000000000000000000000000000002082da00c2080000000000000000000000000000)))) ∧
(((ClosedState 279 (0x80040050300000008000000000000000000000000, 0x40000000000000000000000080020028823a00c2082000000000000000000000000000) ∧
ClosedState 279 (0x80040050100000008000000000000000000000000, 0x40000000000000000000000080020028823a02c2082000000000000000000000000000)) ∧
(ClosedState 279 (0x40240100002000000000000000000000000000, 0x40000000000000000000000000000124825b0cd2080000000000000000000000000000) ∧
ClosedState 279 (0x440840100202000000000000000000000000000, 0x40000000000000000000000000000120825a10c2080000000000000000000000000000))) ∧
((ClosedState 279 (0x40040300002000000000000000000000000000, 0x40000000000000000000000000000124827b0cd2080000000000000000000000000000) ∧
ClosedState 279 (0x140050100002000000000000000000000000000, 0x40000000000000000000000800000124825a00c2080000000000000000000000000000)) ∧
(ClosedState 279 (0x400040040110012000000000000000000000000000, 0x40000000000000000000000000000124825b0cc6080000000000000000000000000000) ∧
ClosedState 279 (0x80040250100000800000000000000000000000000, 0x40000000000000000000000000020020821a00c2082000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 91
(b 141
(b 123
(b 113
(k 0x8da0bdce2973744d1dc5a9a66e886a420dabf4ba023f7b986990ea43c6b3ad07154977b8dea1)
(k 0x8550a526e9324e92e534343d55a47b0c2d4fd7a9d6508f53acb528602831064b95a5ba064692a4c80d71d9fab542ed))
(b 119
(k 0x57a2425d424692b1b3b43dd4e61848912f71fd07124a72d4ad4cd5f0d106539d6589427b8a60c248bdcab34cad579868f)
(b 111
(b 179
(k 0x47c04770cc5b0ed292d45a9a66e9b28337cf728a6ca7693a62899ba72832a64a95a94225a32b6c6f2fc15d7f3912e32a17310974acca83d05eeaf)
(k 0x23c9d2c51740cc344d07374fd06f8e2bf8d962f711f14e6fa7e8797ef738ce55063613a432b513424df9494661906db))
(k 0x76768d66cbdc484ca25a988fca89125087ea247528682658688fd050b3ad8a1be50b4cdd04d6da42f771a52034d42657bc6c0c29129d412a432a5ca141dee71c35b2af))))
(b 129
(b 149
(k 0x9093a4baccaf2ad1308fbd556d325e4e9ce8196e207314251d4ac79384df59ab41ea99214df59a36869ce4793a0b392a0e86a62f513ae739556b5)
(b 155
(k 0x2ccab06b425562da748b12197a3a86a12989ce0df9095e6b0e55585092c6b2164f0142531a2a9446d0d27602359cead)
(b 161
(k 0x8097d4b452b4af03aa9626e70855695e1be5d2154ab32622848525c819ad5a57af48199a40a1a7395e41c8939cb35296e5689741d3ab5)
(k 0x44c1d094a50d15a52a8a949292f4d6459cf3115e3595a258b683916909ea74852bacb323ccd3a602df))))
(b 149
(b 113
(b 147
(k 0x2cc85a5259be4d7284dd11f3297e8391f25cb5486366e8a8cd53f4c50746cd348541868991945d41d66f7)
(k 0x50c248b2ac7b98a9729c8f0a0994b74b862268ee6f8249d43b15c7119439d122c91e9907ba24ca2c89a53acd56b5))
(b 117
(b 153
(k 0x3b1511dc746f4b42647741102838a29fa9a0cab34345123c83449412752939d0d20d2eab)
(b 193
(k 0x4b4ab3dc0725c4b5f2559ce72a0c54606545566c9ee3de0221e8147d4142d2f1077b9c27c9cf3f2fe5a43)
(b 161
(k 0x11f544428672d20e27b0341d2d598be23f2343cf744d074b55942d8a40dcecd2dc0963ba89ee97)
(k 0x504f9404e520e8f9f272a07591dc545ea73881bd4e71dd9a6ca8cf705fb9d23274f747cda3b906518558ed231dd3139d1309))))
(k 0x6b2c49d2a46c93a45aacdf2b40cd668d9ce12ead1fd093dc6594adc43d3a24284c0c85274d95995203fb9c896ea4eb30854745f598eead44c2ce0e548ee2f9129d3659aa3)))
(b 153
(k 0x5f95a41c048b2ac6b3dc97)
(b 161
(b 117
(b 131
(k 0x29c5995e949d65bcd483962348ca418b65b90a1952f0d13f89a0e599ca75837a64b325e3ee10a3448d62a9625395208d1fa64b129ca9578516e26f4a52f03)
(k 0x7ba24e72dd074d4b10de40a525eb84265127394a598d65395303))
(k 0x1d28196d6617b035796e0bd7ba6b2d274a542434d2e8494ae945a1ac7020c9798ace067097a5f893ba60212e5bab4a14d4bf3a49d29516cd))
(k 0x5e99a6e95671ba4509293dc5717e70acc2fc334fdef0125d0d6cabc2bd293ddc266a125b92eb5))))))
(b 113
(b 167
(b 131
(k 0x14130c8ca6a96a72358b661916ed0b3385330105ac349d66c44112652759a7398b210dd1d51a509a6619124e886d052d4851b44cc351c484ea889124ecfd32f3)
(b 135
(b 179
(k 0x2a2a0a5aed4e52137c236a285a9a3e53f47eb22d31fa0a42db0a8ddcb54c8fe4e88f9953f2751b11)
(k 0x15137c504cedb4e519405214448d0e16294d5151b6d9ce59a2277111484db8d9da36d6605fc4b6d21629ce97))
(b 141
(b 99
(b 179
(k 0x8dd454d4452b5154113b208f2568e423ef39aa768ca425a5214ae82a293c0cea25451fa0cb446496a0a7e118a665)
(k 0x2ac0d454ca329095ab323c40cbf2b8571951a4e95b1b10392a2691a8a8da2247d2346d119abcc49d1238844c0c758f8bec5))
(k 0x112992dcf323486a3cc527430d325091a4ea42e3))
(k 0x19a64b73391e3125f13ced4b5414b8ae71b6c0f4b34c91e4e85ab9c992748f4854a7984b39d192cc39c7eed565210998db6c515331104f6e233768be88bcd2ec3))))
(b 152
(k 0x5ac0c9721a8b82356aa2a6606f3222819164ea6a4b962cd2acb738c21a97ac8d69ea02df086a652e5596ed10ff4689698a4ea8a59bb43b65a869fe81b9d9a2d556db)
(b 142
(k 0x494ca84444fd5eb8ceb30cdf2acb710d55b6c0bd55c7c8f25c9d43d077a91f49cfd284ed2cdc675b44143134c97af3)
(b 182
(k 0x55ad50d394ff344df0992849d2cce72025a93a88c359a2d4c56389fa84e130c892757a1327393ac352bb45083aa84b14351140c896397e6f9b66196ef3)
(b 165
k0
(b 192
(k 0x4ec348d22dda80b3476b44c32ccdf068c05426fa22e310d76a8a11a4ebb58655a42639bea508fbd4ab6d9be4b9665297a639fa066a66ef0d2cca52fc972dc21acd50a2206550a6606bd37ddab5)
(k 0x23ef537c7fa5a8692e06d4493a9955b6ca530d1131c4b71259a4a8ca8a4e9ce6da1a27ac539cbd4e50d2591f28440d32bd2cce737eb217acd43622ed)))))))
(b 117
(b 141
(k 0x232544ed10da8a82df0cd2e80bdc1dcdb8ca0217e4bbddbe21a9d41aaca308f3ba0220ca34650186966b721a21aa123d063b96e13250a82831dd0d8c92e1034b9f449e1a5bab2a2a26a141ddabd)
(b 99
(b 153
(k 0x9973986ab0db4e98a132c37997e73a8286bdc8f)
(b 161
(k 0xf79e9cec313c8b1dc4e8ee73a8a86869234811dce7274a128b0d9e8a292d11274e7436a2c70535087e3890abd)
(k 0x435ee75b1a459ba7e96651c64f31272adea6c9ce31263acce71517b9ceab3cd8651b6cbd)))
(b 176
(k 0xcd1e6046bcd5188a0e1a929ee1c339808a1bad1f44632d92dcc30d979a3e7f9c27c956739eedb13d618a12350d2148b314b329d8e29c9d2859a4357aed11255a1adf)
(b 92
(b 153
(k 0x13a6194a73a1aab)
(b 161
(k 0x2ccb736c2749e3f906599165e8ff2f50d4c95a21b1f534434ee41a8b3f19542cd0994594219821516992748d1dca79182ea2ca7274a1096a51de7ec7)
(k 0x264cd4041de221430d405063dcab4347bab2532228312e32d928a29a1a7c9fe6c81fa64a11ceab1dd06db07bb3532c3)))
(k 0x2048f234ad05323db6992acdf043d02ab6d88144ce776a84525e60996c943592ad496d94a7b98620c8b1064e942c7404b730ca5768a130dbe5f)))))
(b 129
(b 107
(k 0x11183c9c3de222d8d6445ce10a9716d7aed484558be88a8a73b7c1571da2a2a2d97ab894549cf749642127a2ce4282bd9384fdee9592e8a569ceab3b602e3)
(b 112
(k 0x7baac22dee1a2f736d56889d2b33cce704f4a635bcc8b7b9562142d24b515b676a42f73cd1114d6673a5c34485418a6359565b86b215c67992ebd)
(k 0x25cb11018e9b6ab23ca904b36cd110a6b4452e548718d6950814c9220da9937c9715c911251288c6c4a8fe358b688acce704ab8c962f92e19a2268a755658bdcb7)))
(b 105
(k 0x11d809da0b39398adb0b34bbb55a166974042cd2e73956db6eb34f334ca538cd906d74825c9c9d444ad222d3375c69092e668b9c450144d41475dabd1b68d8fe6e9e6629628695a598e36c92ed1)
(b 107
k0
(b 141
(k 0x58a2c1db27445035693a59932699ba8305eab5da29856a3d06b737c7b86d916f76f87bacc5ea0658a8a8b9b66b8c96e8690d34cd92046b3151337506ab)
(k 0x13a6cb6c6c96e6692e418f32dcad39cc538c2826b564e356af49d76857475be8b)))))))),
(b 204
(b 117
(b 129
(b 111
(k 0xb346d0b39c40a328893a27294c0d0b4456673bdcdd11b56a0a4393a73a522b5270113e828ba3d8aa5b95b0d20a22a8a9ba1a4f96673937434e72e8f610635c14869ec9f4753b13)
(b 103
(k 0x651249d0fa3b53a438ca5b9e73539c3e53a2a9e65b9ce438d22b05b869b63490a4ea2699)
(k 0x174ee4690e9d24ca110d18cfe3da0a4386937a2621ca11ec9e990d24695a3b47b5090d44ced2cd322268293c874eb341755a468f6b706f4e88098c6f39c831ce8782813c969d19c739551aa5)))
(b 149
(b 178
(k 0x1af1b5851326289bccc51da8c926650b35b8fe62a0a24d1e21a2352cb70f4654f88324d5759276569e68ca1a62a0a419394648724d570111334a6231a0b2d)
(b 174
(k 0x8726c6d28c932848123c2b5263788a2a9c2ab27c23cda2e8ed0f4de3890623c8727c6f384ca99)
(b 182
(k 0x102ab27c769266fa32829614151b24af3475314672e15647c34f327c9dac98a4f1e64e91e62cb420d5649a766b98a8694301)
(k 0x9f4040dedd3de0a20aab35cf78098b1b4b41acf34b4e18ca4286a76f9))))
(b 119
(k 0xed7bc4d0b12624c7b81a265f9430112782982226f7436328181ee265d0ab8ca7276a068e9bceb80b3420293519064d8da2068d50956c7)
(b 154
(k 0x2cd1b31e3249a429499a609bef73cc3790620d5652a421030f532b32345b63983010c54a6066fa16ed)
(b 124
(k 0x1054650d475293ad1b39c4a60682c043aa9a8293a8c93f130296eb194a5ee479069886f44c8346d0b8086927c9d4c52976b64df)
(b 104
(k 0x1070142ca5042d3a7b89a36c70cd7694a4198e7b9ce89c0cc137c42e32899e6909be06f898aa8eb1dda0da4cb1c7b5193e3355b0d)
(k 0x6f26469114415323d97473a04932b4475f275946051c45d71b21d8e6f982768929bed70de41a226098f010f3519bf0d13d359ee63a1a73bb6068d)))))))
(b 129
(b 111
(b 182
(k 0x1374f5414951d1838dc645a61a0a521ad37106f56d060214a571d47b88d14afa3229a823384eced190eaadb48f67313b378ae3d90d15d1d889c249b3482a22569368ca82608f6df)
(b 167
(k 0x80cac569be8ea0282c0c9539d11232a2a220e1a9c6467304e6415be3d8ad384956693b1b1198db362ce5686a230b)
(k 0x9bc0c42d1d46d5a8299b01274f91020ad6fc0cf942c8569a769584d95a5727e3b0d0ad8099a9d9be75b74e7)))
(b 112
(k 0x44c49294cd46c88a8a6f90a7995c8710a5b94a3f92a3690e6facc3dc9380a2244469286422d849c04ed17d0abd06d2dd365e90e1bc852854a121405117b9b64d1252673)
(b 119
(k 0x3d89ea12cca527c1424f3c8562e892368898da9351c8424d42cd0d350a0685)
(k 0xa155cf726cc104f4ec84df1cc4847650a024d8b64984fa6d0a2763339af41023f8def721d360f7112154617af74981ee5d4449e4d37c93a154ab3))))
(b 125
(k 0x28ccd3a415d426d9d242adc7b926519e674a9cdf07386a066f9ee76a94465297b9d228af942cf76d881bdc89c3529465beab)
(b 149
(k 0x81b4c1ce06859ba1cca35462653aad21085749b229cf3364e64f9262d29329c4c6168c9f294a2673415563e50b40c9f46cc551adcdf)
(k 0x2070126d213cc1267380881a8d2176adcab07b404a53a4a7519564d828d1add79b1c5096e5f91a56881acc930a18994649a32b776b3421a5594703569ba49966227036397edf)))))
(b 197
(b 117
(b 149
(b 91
(k 0x5be068da16249c289cdc2648f81a16828eb2f15335a5286be407e47c0d052fd0b4c9267095a40c8d5193b27)
(k 0x8c995054caaca12dc468e610355a648d37ca1328ea8f142518a35b9f26304f3996663828942468dc4b1cc65479ee066568fd5693))
(b 119
(k 0x20d1912ced08d4d9425195a28ced1ccf644d8b474e149b341cc63509663491e3a93611a3f384491948f4990e5594ec7)
(b 124
(k 0x20c4b077869264787e90906242ed4a4164d28343b34a518cdf)
(b 154
(k 0x26cd941513404ed1fc4c91e518b67b9ca7c9d64d8e51947323c4904f0c9ed4249b1c46cb6419268c91e898771cc8323e1acd)
(k 0xbacd31d373e49329ceb0f679cbcad222979d66090e6f807f8393dbc2797a668f6329025291f2f81a3449d9a0e551b1e426ca16a79d608d728f682a4ec737d138695aa1)))))
(b 125
(k 0xbf2747b1ba66a9ca12f486825c24bf35cfd7490e7ba9493039c246312cbf74840dee732cca728d9a799feb70a115d46898a11be7fb6d0e1b66b28433612b73e4f6227293f4f542ceb3e57eab)
(b 119
(k 0x399b33755cbd3a4dd53ce505d3db34eb14263bcd190a3498819cdb2539fe12670c4d194859aed07f509e65583da9d273e4f707b8ca26ab3983fe1689a36ab3cd2642c8f46cf331546db)
(k 0x5f9569b24c569066f8f2469da2264b5f9c2a3049b84f21be428d285a8d063283d9bea140c930f940da682a2650b6d5646b1c1578198f013b4cd51926bd))))
(b 117
(b 149
(b 192
(k 0x37a268293a569b49f24d0b032c9566a7a0a8cbd4379b2828a13dc694f9261cc9347a6481986609beaca7282a3289a525649f21c8f1761aab)
(k 0x86d4d0b57c6fa5295a5a8c836d5e2613a509bc9f1d48d42cbf0ea46a4e37370559aca31ce7a21add1566cc0c55c4c663094e3acbca9a5292a069da42868bf89a0af9))
(b 129
(b 111
(k 0x3db1cdd1dca5494c10de5ba267c95a948664f926f721689a3643927011424393f0d)
(k 0x76a7c23536499b4a50b73d98e3f94a20aa52750e0eb2ab9c3389e81274f33853f09033c34874d84f18c874bcf91bc936387f27c6f21d4a99))
(b 119
(k 0x498c72920689a367ac04485263da1a318559eccd305c235c6436a26939266cbb420687a0a365f8e749a5e24d8f09)
(b 154
(k 0x135529831937c1bd364f8fe328f66f94a47c344de0697a523d9d66fbb50108cbdd4a24f134450b485da5bd4f3ace53e52f44c0db27215327a919559be1ac7)
(k 0x24ee74dd013dcfd3e42658e409827aa1279c3406f66c0d35939ca899d6958205cac7154f3304df86a841ae3224f21425057689f868ed295016c9bebf)))))
(b 125
(b 111
(k 0x2528cbdc4b63239a4edb0f781a166e90e8088d87b571cce527d0333626c33a43de067fa528ca5675a5e6eb7c46d133d93e9790e25f0d49dc23d4eb42d2f44d7f09)
(k 0x21c9f3a47b26c6f24c84926425134fa9cbd1218d9ee939be7fa06a50ff6d9a681a4e485014b4ff89a3286866c6d5d5452d29dee21b2129ca31cc434f6cd21e12b7))
(b 129
(b 111
(b 85
(k 0xb744d1912b6ea0689b6c40d66899ca759f26ebdc89a36729f2939d6175030d)
(k 0x37a94464e6a0a125b2dc428e62dc0421aa295d466f90a399f2db0ea49902198a28a52d204e1378a32052d464e12ba6c8ca2682a128088085ccd3790143837e072542ccd42495a4ea9c65266b))
(b 119
(k 0x4054b46513484cd28c26c931ad5a519b4284f68294666a1a4d95c24d6673946126a126d2f3ad9b09)
(k 0x8893d4537d2102da64ce51926bd41509113639364397a7b89b2154a1eec749acc3590e4d8de7b8ee498869ce8526d3e16c73214e12cc2b8e69b39d4aad)))
(b 149
(k 0x28c21a7369a2649aad213ccdf09b6c86cc2ce68da260d98ca4e6ea2673081d450a89a3646dfe935588f46d273751331546b7)
(k 0x16e63a12a2a0653cdd210a329cad284bd24d9a5298e484c73347b0f690a02a310d84a32909b29b5bbb424f034d94697926434b3639d66eb7cf3)))))))⟩,
⟨(b 167
(b 85
(b 100
(k 0x12f29089709d6a3a4689a1e508de5f3f444ce286a1e939ba7e89fc0cdd3ad2343cfd98a3c24671a2a522532743d23989fa153328a4fd8da266b)
(b 111
(k 0x11b329fa5f1c4b731426b1b8ca0b0d3749d0894792e4e887a752946d7e49d0743c654a4750750bc6c2b67e87c2d4331)
(k 0x93994492b48d2c4972a49c9daa714e9f92e5f9049d43c769264ea625492e3f45f4e50d21c5e93a8698b3113f40bb4ef3509fc34fd5093a262bf10d3ba84dd1f4711ac8f2a61e6d)))
(b 100
(b 186
(k 0x5bc53d1a56c3c5f24c1d71657e262df673291aad8afa35fb270ea869662fadeb3a528295aada260bf294146f2b531236033f)
(b 192
(k 0x1668718c94966470de46a6d133f42cd2e438de7ea526b0a7ca61687a1a2cf0b56e0a899fa5f08798a0a87a1a899fa8f)
(k 0xa3a332d4a50d485233ad5b53cfd44c5991a5ea468698a3760a25cad98a270f)))
(b 111
(k 0x4052d428bf28502630b340912429166f23c21a772cdb615159a5305358e225adb405291c51e871365b91e25b0743c8f0cb1b44d666e9fa93)
(b 199
(k 0x11a4e92e6f08da347e9495a25cce2765a22c7782a1c2b4ee2fa521da325b82facc8da38599dc6717cd20ee674663693)
(b 78
(k 0x8d83c6d5b54d47374fd40d1312e46942479522dc628ca9723d665fc9c41e4e94a02709d6a9a462fe261559ca624f2cc23d12598df018dcfc1528b8291a479424990325c8d2855b0f)
(k 0x83c8cdd3f50d444b31079190b9fabea797e59cb51311359ace8691a7e97f2727e508ca54a9e195665fc6c1bd4e6e9d689a36166975de4e06f5bc9e69194a72cca6a5246c052d9f9050f))))))
(b 111
(b 179
(k 0x4644f26c23c864d9dd011cc3860a56a0232a52870774b9364493266a022329720e0a509bc569364e94e439325098c2754f41d19418be9e88527453e3298a84ee94a0201f79545654051e7b)
(b 149
(k 0x10510744cbe43907291524cc6c569292b60e8dacc4ea36989660ae8124c6f274ad45c7720e321278cacd1744c50e2685a2e56cc51eef1171a4ad47887a04ada2898a0b0f48d66dd)
(b 173
(k 0x9d264874155526c599f23da368297c429265994eb7374206be0de9b6290e3993a8ba0a3bd3d555654148794a0c20cdd0fcd29887ea84e11a4dd2ba0a10727384dd414f68f)
(k 0x23c2cd266b94e50912898f67eadc1427b5b9062dc0f6994b90243b74a14797f3116e598d63b98a3d91e0dead3acd709d8d9ed0621f1b7e81a6a68f2cc6b26c0f6ad4e91e49a0dbb19))))
(b 95
(b 100
(b 173
(k 0x38455e62a28e1a188dcfcdda6c0c899fa6eb5d4910670a8446e7e8ba72708be6ea4d05)
(k 0x25e8bca5394f47e877a1cfd12e3d8b643b7606235d650cc5491173497a77840cd2dd3ac2313cef2b881b74f629a732f4ef3fd2719037af4a196aca6ba522527b1bdd70d))
(b 89
(b 91
(k 0x28b0336d2d2b4d33ad0512975c3410d4675a5a4e95b31)
(k 0x404373acd72025f4640d3014351996b444c5de94a1a9ebfc203055387e29d422c966759ae1a2ad45c6d1ccff349bc3bd4268aca819d68c9ae7b12d4e5de348462f88cbbdfe93))
(b 232
(k 0xaaad4686f5090a4d89b369268903dcc60e234a142e1a6ba261ec8d6e926a705789a0a868f66bafc24cf9709fa89a366bacc1c602838be9e8285de3b9893f2fca12361a5989fc0d0b6e9fa69)
(b 78
(k 0x6ea3421aa19f9ba693f49d09b1bc9346a242370d50a02bf0deb306f2fe06469524e9ba234bf50cdd758236bf49d0d4f49d0f3f5439b)
(k 0x1667ebbceb41cdd15175c348792943dba5397e86a7a7ec645361e9f9c26e9ae9c94249cdd35ca134a0b0109b3ce2e22cad3f527284bf81a1e4a49b435d731)))))
(b 119
(b 97
(b 116
(k 0x1467d194969ae6da566e9fa80895be52334a14b1)
(k 0x5687a6b9ba5fa265912441de65e98a41a250f0925fd1c5fb4c2b88528ca15e96232850d5b0749d2b44cdd628419af5536cdd3f5e66908394343368ea469fa3897f1b))
(b 104
(k 0x1b4bf2b485194f34d475036a8d1a3b8fa3a95a5710798887a0e32905da7e8ed1cc5717e1a7b)
(b 108
(k 0x418e6948f632a348926c8b041a34de06b31464f64dbccb3)
(k 0x8c98c711ee06ad2fc752340ae93a157e16489214eb35c406066ba4e7e9a51aa3040cde269b45d1c4d7569623e8ea428d743c4d2148906f819ae968a79f52b35cae7e9a51a9b))))
(b 135
(b 161
(b 193
(k 0x1063390f5511a4190e470bd0d0833ea0e45840cae99275b60f70344d0b43c83a16b3a868995d425f)
(k 0x202a326488a0e87a851920e1434787a3275a4689a7481a0e909fa88a1e89acc4693a40966588f64495a40d3209a9a5627717d26c510b1a4ae28cad264de9a91b0d))
(k 0x11b384831bc819031cca11433941a1e96a23013ad4917c758f6318de278509ed792748d2b4f942c4b3ba030d09924e52628ee899420be99284a3236364b61adb))
(b 175
(k 0x4b46b1438384acfaeb17ca13454986a267eaaa98a328302fcb53149c23524758f6a1594d14661a7e9dd0303e6625f81a1a2582fa2d014b4832850d37894c0d0d46d0e0bf034b4a121ceedb)
(b 79
(b 199
(k 0x4448d1ec4e9fa772cc4b344c55348c8f65188d9ec28cd250ab4c53ad070d14259943798d78698a6e91b4351996b6c11c771ee8a10741ab5662f83dc1d1353cd38684693a51a07073e50b44d8aed)
(b 89
(b 185
(k 0x5094e4ec4448e0e93a9e878a72250fc1a028d3fc81a1687a368394f5fe46389fe48c9d35e8ead0ed818ee499d6c5088c349d6e93717)
(k 0x91c0e7adb13d1a546af91a62a425953d2849d3d856c0d4743d4f3f65aed14f93a2e90a7295a3616550a07274ccd74ad464455f46e5b01083bce226987b509ae75a5a20f334acfd48d1734a370d))
(b 161
(k 0x50a049d29c26d1a4e8248f70f53d426d2ccc524e919d624ea34bd23839fa49c8d3aca13f65a81ddc0f64746936498be1370d17d4299)
(k 0x27a8d6e9fa59c65772645f0a3a48a9c44ff8caee9687993c774b5370d111468be4d88397cd28b94269a3701166709e68c9ba86a5a4050d376ee4f45f3750d4b532db))))
(b 71
(b 199
(k 0x1313d90e774a420e65948ee51a1a6294f41c874a48b4f4f6ed1294c93a5694650b6cbd)
(k 0x3ce624da5c8343501085418db26ca33b894bcced4f4a34b95c1a45776a4c1314ebb4ee7b20e20d291947b5e49776a561f465384b14ad0745e0287))
(k 0x1194b95a8324cbd0963d90e4981ee5e539268798b118c87b4350b275da77))))))))),
(b 153
(b 119
(b 171
(b 177
(k 0x21e82af1a47d4a49b3bc50d4f949de919ea9aae505094d85557895aa48874b51b45d3586bec8b84e0fe529b95a13b172b458ec28691256ca50f070448fd564d91a43d2377a6a8284366a82ad4facb)
(b 152
(k 0x4349d2345850d94a6d052bc2492a2e8f2449725395a13d9acbc891ac4146a1c8ba3e4bd1f4ae1a2da9e56a3669)
(b 132
(k 0xfd3517c469f6138ea37a6cef4142554378a9e9ba5612b592b4c14160e11af176894c1d35564af23e1a87)
(k 0xfb2e47d06956845ae4fa2f93acb037bb6527a95a7da1a8283eafc511d4ad2e4958a2899daeca5))))
(b 161
(k 0x20e87424dd1dc2d509ae95a41d594ed0996c143491a5696a62834c8d2f849922d5592ecdd948a2c1cdd4ecaf82c34a50c9879ba82a0643d1548d4346e12ef)
(b 166
(k 0x2025d9928c94a8fc5443a7a7da5296a0b07)
(b 176
(k 0x86c141d5450ce2bd64a586832d21b0c14fb4a42ba0aa7a8a41a9656c350ec90e921ca54b68245d2d087418a7cb5366088f2ac6717c51a1ca61b09)
(k 0x779e31921277a0add39cbb12a5382b67655385124e9bb0d2127787daece1274dd8681e4ce77c3529374e94dc6d01)))))
(b 125
(b 107
(k 0x11b3fd173248d3d4e941ccf4348a9ea1fe8d25cf567846bfc0673ccf60e7f9c2e93d53611a7f3bd0f1d)
(b 111
(k 0xed43d1548cfb13d7dc35013d41d5d23d912949eb0710d91a2a7f8f132e5e7a853c5cf54a60e1db2341c8f8f69499e8da0f0d3d5130925e4553a36972348439ec694494edd)
(k 0x23e7a8d9dadd3250d03267a47c760e0fb7fcbca3485bae9)))
(b 111
(k 0x2b5054f48ec04569baa2a2a46505264a1225078ebb45d8771ed05769360ce23a491745541cf61fa6c3bcf633a6a7d932774155b0d)
(k 0x3763311097568ce3da06ed17c87415073d4cf23c232a5324bb839ba8091ee9))))
(b 129
(b 159
(b 176
(k 0x46a8b2f26243a7aa2a329d28ce15ed570875291260a7a4f666559cb094141a49f45d0e0be43d1531829ea39aec2f5451ad364393a55b2419e625781e4ba9f1dc7317caf8681131d4d974a921d4aad)
(b 197
(k 0x12f56aacf5394d711d4d99e6b95e232ad39a949e8c2b4aae39a662bc9b6e95a13c7d08927aeca1192af23e1a87)
(k 0x1baad072ab52f8e9ae809ba99a0a890ab33dba86a031520222ed72acad404876ea12fb0796b992889ca21e12af)))
(b 95
k0
(b 163
(b 161
(b 99
(b 187
(k 0x9f554772ac3bc34a52aa559824f8f68a9d4ada3285a9291a6f1102ae230fa2aea85a967ca433d)
(k 0x8cd554f4552d4d5052944652dc08bb3f91552a420d23ecb5195acec13a75358ca449524694a5a8fa224811f4751ed7745))
(b 107
(k 0x678491a5f1cc514e64d8aa3f8be8908d608e68cc5505)
(b 103
(b 177
(k 0x558d2891679097c9b2345dc547d1561dd6a9093acb)
(k 0x22286a2a8dd1519484508fa448aa4c976b52741cd21869f68581f68b2f465154861edd11b568a24e96a8a8a11cd4b2ecf60fab543c9d2a5962ec4f1193bad5210bbada9e8cac207a5355c3d131d))
(b 111
(b 92
(k 0x11b6e9ccbb3250913d84992508fa5dd140eadd424f62ea460ae7d1545d9d9431438e9551b39d5a82c3c174693b82e1989d1d43d1550d3da0ab5)
(k 0x3da849d89dc3cb51b4d650a0a992c41f61e4c992408249ac4f2d4811ccf682a744e902368e6298a2d9d191cd364388cc3c6d3b840c3cbead))
(k 0x1367f1acfb17c1ad928e8ff1541417d15358449a47f5da0b45)))))
(b 156
(k 0x23a65c043ed765291a64a5213626e56549431d2ec872564d942ab2125f56a0b0d)
(b 111
(k 0x27a73b04f14ac5687609d51c3c976e96a84897b75831921e43836a324d9771b569f28284bab4991f4cb07334a6cc105d569ba648be849828997c3501)
(k 0x2b53e4bc74fb32d1504861b2f56a8a43b750904fc25158683ca7d4523297455bb1b))))
(b 123
(b 187
(b 92
(k 0x6b02794cd26f285072345d982469fc09e871546929c14176871a475299429f087cf5331cdf60ef194f5330179a4a6739f83994e1aab)
(k 0x29f234ec9b46d33039aec6b43a0e3c9524c9163b9447f234a5176838fe50a0a0d68121c7f234a58a9b421d3a4c91a50b2c528569de0ea793615a774149f3048d26e7a1fcd6204995d8ea97))
(k 0x13bb290e6e93e7f15a5d94a4484c8bcdd4f91b452729da2212e2f17eb23f8ad46511146888ea40aec7fa28d652c541766bac8fe23a665695250834a248710e4fd0747d124baee8a5794b05))
(b 175
(b 107
(k 0x28a8a89e5f2d41cf3143a3283a242eabc2edca97)
(b 92
(k 0x4c48713d3b2d50947404f43aee8a4ba12472768e92e27c3432d0b2b8be196c94244f2392e063454c50b424a73d)
(k 0x23a50a744717c238daad25c17d3a509ca56aecc911d8090e0eaad4b84bab44f0974e902c94267a6b)))
(b 112
(k 0x204399029b2d49914c8725c8c86a9ea0e509ce849dc2e8be1551d1d61e23a531ec5f5a8533992e89)
(b 202
(k 0x5f408a29d2645d92e2ba125a9f41d4f6878fa65a2a2aa845da125a82ea6d0b8ea2a89)
(k 0x5dd04595426ea7a5dc741fc752249da296a41e120fa9d1d4bb1192ea163aa263a9f32426d768392e64932f5))))))))
(b 152
(b 171
(k 0x7dced170b98c9f625c4dbeca52f4f32f08d27cf23586b4b97a52c84275f6b7)
(k 0x52c44a31a4fb1f4274a728e2a40d0b405124b846a5d037db3caf23280a2e8595e98853ae48d84812e9d8b9e48929df6d7))
(b 132
(k 0x1ff0d444e507faae1a729317ac64fb17a7294e449723682dd56511e53a11d7d94a8496e9b468a2af45d27c788f22ae2e4ba56ac9a44749f294863692e8d4ac1caf)
(b 177
(b 107
(k 0x893cb5ce533d1509a97c9f3c8967281fcbb1d27c811d5114dc1caf1de8ca2a3594207b3ca7489314a18395e73)
(k 0x1deb71b47f1ec9f2bc248f23b956136b7539ca23ab74852f7fc1c4bd1f27dae59cef4dd1d53d1f868b7575214d4ff3ed115643fc8639a424dc760e89))
(k 0xc698a1a78c8441d2a509cc0794690e0e679071ec8939a7f1904bc35e6789fe4bd214f5f68a94612e7929c5ee87194454b05f5e96e338ee4f92f2128e0e9d))))))⟩⟩,
⟨⟨(b 141
(b 119
(b 112
(k 0xe347a5a8543423df2ab02bbb52e47c0c9f9ca2490aa2a528d91ea1056e3b3f49d0742d134ad7a8d92a378479551d3b49746498b0e1a174851e52b12566f7)
(k 0x23c972148908524a36a72d4374ca479661da8546cbd2cda617ab122497254a7215ee9f17a86a122851b434bd38da63ac65435ba1a68f25ceb4756107f5092e61c344fcea699fa44af5ee8d))
(b 123
(b 179
(k 0xb54eac4852cc8d2244795a4e8ee429568e96a991315695e5a8ee6e9da8e88fac4ed2cca889627e8fa6682af30dee97098ab682939026c85aa051f7b84bbde3aa1)
(k 0x10f9cbdc465621631f7b96656c84e309779c5ced012f1959bb48f6ea26509fa11e8d2ba90a3ea10b34095aac95e69a3a96a5def03050bb55a284af10a5995e974840ea4f485328f27deec3))
(b 111
(b 179
(k 0x3ab64fd1ba56b94d337c285ca8fa0e0a18fa65a6f513a47856e1e9fce519394af34d1f5094137c1d6df192b52d4b847a6586f7)
(k 0x11f093996328da5d2d2450f2c606f745c9d0952cd4525dee4ea52c3))
(b 117
(k 0x21e72f706f40dee0b3a0bddb650a7ca31fc6d859c0c27c348ea4a95a5aa0b7c5058a8da42a289942e1a4e9d6af7ba529740483)
(b 113
(b 147
(k 0x1b71f284dd06dc7cee81a4a0ef2d4bd1f86a0289bcd21087a830d46a4211a8f27c9d21db621b31545034ad212cc2656679d052ef7242eb)
(b 167
(b 99
(k 0x378fd2b25a799a6859daaca229881d58aa12ce82db2c45091e4e96721036acc8f379a62b92d79c0c9fa5696a3e2a36f4eeca4b5454fe16988449323acfd0f47da60eac534c8d1847f2b49d246830d)
(k 0x30cdb07fa2986e329d2121d0d))
(k 0x36c5095a13aa1445a66eb8d033ac8f)))
(k 0x21a8d8dead23c9d2852e4f962f7))))))
(b 113
(b 149
(b 147
(k 0x47cf94352517c874a4b30ee4348f2f966a0a9a12f2992869c6ca725cb343bdc3a95a46942a693e0ca99274a12b45d234bef3)
(b 167
(k 0x4396eb538d454b52104c93a6f8689d46c893b9222bb34f307585a22769a6194c5259e6598be0be96d45253b511484f33790e97)
(k 0xad3fd2e90a123398651adc1dd3a4483b8aeed899fe28ae714588a3eaca06ed6e88fbfd2f84b34929fe50a5a4b8ea2f84fbfc8d49ca13b90eb5)))
(b 147
(b 165
(k 0x9705f1c9123ca7c2d4ba0772fc35174b8b61ef033ad1f70a641d5d6819a68b8869dd0335cbe8d0997587281a2e83a2621b3f41da6a1)
(k 0x86a949f25cb320cfd3fcab0e12ccca5893b09090a36f770a1b01))
(b 135
(b 171
k0
(b 167
(k 0x28262a5c9d24424e8fb84794fe2281a1280886bac6f2cd865aa64435da758c72956a0eb70a94971bc2b6898faae91a7637a4f0d88a028d)
(k 0x16981a125b987410ad81a12ae96261c45011ba8089f8df13889d70d)))
(b 155
(k 0x90bde22bd2dd0924239e1256a02558264de8fc05ee2db0cdd)
(b 189
k0
(b 131
(b 165
(k 0x1be26a12347740d0927c14e4cad4de4886f4482aa249fa5292a62754bbdc0f737a34eb8685d1bc9f81b740aa972853246a0e5a96653a5e12e8996a6ea64a781a2ed3)
(k 0xe14caf4988d60b6b32f54b0334c34d866e9ef0d))
(k 0x28a88a5d2d4c47f04ba767e28aadc461aa52dc2b4998893a3584c96e627990b7b9d6bd)))))))
(b 117
(b 149
(b 99
(b 167
(k 0x96d4525167410b3a8a1a988bec32626e9662cd0b474be50d2493872c29862f9ca9fa5b29)
(k 0x449167ca4e2d8fc599fe7ca1a4085897c75435e669394e7103799ba139ce5b8b63e4e73a9ca93a141d4e73ce9251a4e7703966286a1e81639fe2d93a73a84df))
(b 92
(k 0x872748d434772b4a310eb72841dde617dee51b6410a8321d4d2346f4c94e2d8ee1ea72a0542c710e7fb0a3dc6f1dc852f87f96c3f1a4853dca11de9a9f)
(k 0x14650b1cb70a36399a5693a5b8ad27cb11a4771947f204a120c31d0341a927b8d26f942992fc8c738d24393e3b89f29c9d8f88fbcce731d421dc9f21cc37b9bf07)))
(b 153
(k 0xb314c5f4bbdc834049fa9a4b9ea1328910d4b9128147deea5)
(b 147
(b 99
(k 0x2067cc34dd49420e0e2930d45d8e35a52f327e90a52f73f44ad024e9c27c847e9b413ac1a50259cfdef19)
(b 176
(k 0x52cacf320c2251947d2f50dd6139509dd5931c5f28de70d404434a5a49064fcb347e32988a53e602e1)
(k 0x8563b842361a28506908de6d0ada95d67e8994448d464f78184461aeb3f50b50a0223f014c51913f59a6252a3e94bdc75c35c289)))
(k 0x10670a24a3142518be53a9237c350745cb130c4ca268f9ba8b889c0cdda48ea7c850a6453314b32a48d28c8586a5c5b8294b7194248707c5114ab71bd12808be8384ca250d61962cd))))
(b 129
(b 112
(b 155
(k 0x6b2750137cb336ce70b3809ceab11b4b9567397af7)
(k 0x1db3139c8736c5f27ca510d74966769b6395ce798855ea244c57a74a1a8e9566d8e76f9e617a8b27cab7bc1c246a141ccd435da6f94a7396e55836d671d3cc5f28a4fde6ad9ce86bb4ab445ee97))
(b 107
(k 0xf72022750d2dcbd769564bc87235bf07264b30f78899a3ddbe45a429705ecccb6749168099a6fa4289050a057a0e5a2c0556849666f9ce0815160298aacbd22c40c85eee3)
(k 0x21c9f0e937d56669b64fa74972f43d4e93b56ed30bd13f1fe3a4e8de6391e0da8944c3915c6140a22975993e1fc9f25d6e0fe3593ae348c35cc49f25cd344556f7)))
(b 149
(b 119
(k 0x3a9ce9f3143dd0943912b323c48e3a47898c0ce3424a1629ee1b4f51350959ab4112b34f9cea3)
(k 0x25c4493a5882ce4f4d4742f8ae8ec355aa320cd93dc13516214831ad2e4391e84879b749734d461d442d3e7cb64814256250952c7))
(b 105
(k 0x21b272dc294ad6f87492ead2c44452e74a0ea5424b776b34d32acf33643a57a5ba1a809b21bab1224d3799c6c7)
(k 0xad2956e07bc0d2eb3284a92c4a5639c67481acf75698e9738cb1102839c644a94a12757a1c2ab6fa2cd9))))))),
(b 119
(b 97
(b 116
(b 90
(k 0x45aad430db939126e95d0125691a067cb140f4617c880be64e6ba66a39fa6e9a443d2b41d23038dcc7a298c72d6d9033f5e64ae02ad)
(k 0xca890ad268ba2ba5a329e450d737ca4e699f43487a558a3399363c8f928d1695))
(b 165
(k 0x27e51c651b4bc9b2c4a13744fd6250c4c17d43568ea459464d91a508ad284894ac1c11ad757d173cbf4bf)
(b 130
(k 0x2c9b4a1194752148d244710b0ac5da248899f2ed374f2388a344dcc51c6c83a7e719ee759f241850963073e5da389ba69083b35464495a4d95642a1e30850bb4f295)
(b 123
(k 0x12b61464448f25f8e2469fa6e94301012d474947602588a65351d4b516ed0691e5629b)
(b 186
(k 0x7b912cd1c4bf1e497234a6912165553f46f468349cd2aa326cad)
(b 193
(k 0x559463708b2c5da2f91a4a90a489125f8bf2543d25d5697a1e6510f389124a85f11c953d91e08b768be4ab348f50834a544d17cbf559220ec6b127428da508574ac054673)
(k 0x1cc6d86925602a32acb11569b4847b)))))))
(b 85
(b 101
(b 111
(k 0x1d4530f244851a48929cbeaca80c345089a2ca5e87b14bd)
(b 104
(k 0xede6752b48917c4d0bec53b442a7e8794e5704d1584e3a8da3795a43d1b4fd1734caf0d)
(k 0x892c4a74b429e1a7b9da838eaeb2b43981e44eb1089bbceaa7798da4892a8791e8db5c3cd4f4250d2f562369220b1568d6f31d48f5391269086b854e3c8e662a067b97a85)))
(b 105
(b 67
(k 0x4bd0f26a34bf29c2261a35a3276bac4f513465e686a36d710d42aac44a72768f23685a48956112851b402f98ca50a62a364a934e6a1)
(k 0xe4f3374d32064a8d2799ae8da1a0de8d2145903f428d23ca7ea13997a55934a70c575a060f842c0c591a4e3398ee5e95689))
(b 141
(k 0x733492e47ab4429da85a1e2170d7ba2e899fa20f2975a9d030e68d91e2cb0779883cd5533cd1786a844489e94d0d4790a9497aab)
(b 89
k0
(b 179
k0
(b 123
k0
(b 149
(b 111
(k 0x26a2c89214911c4949de38a3cdd)
(b 104
(k 0x5750c233cd3108b62a367997c89a4e8d883a266943d1b4a90745d0343c27e4d8ba4e87d96627305781a169ca262671341d8aed)
(k 0x25435d1e8191a87ab52d2248524417e624aa726e8f712d3938d1e2630344de676a9d1b)))
(k 0x3149a6b97e32a84a7))))))))
(b 79
(b 101
(k 0x2447323c125e62b95639a36598daad1033694251922759ee15a6d24556c5)
(k 0x9580ab40d30d419ee598c63b96255b44913b4225b6539561a48f07a47acc10b074ab1420f354753d6dbcd1b56a2c6997a26a36399e686922072a1214912ac2ce064a90a6ec058aa3))
(b 73
(b 112
(k 0x2250a8f1293991e968b323e9a7fa120db29314a12f5da8b2ac8310d479da1cc2ba0e8f7b942d11dc2cc9a12ef72cc6d3491e1888b5088ca0c730ea8f29d569b)
(k 0x449629b08945966558891013996686a154641afc9511658809a6545ca54e8d97a3dca12148f4b53609b2bc6cc52150d0e68790a46d2b81a1b012f5468d))
(b 93
k0
(b 67
(b 101
(k 0x12ea106b9d54e38912368e61d4712846d40d2e0a6730ea8f55ab47d2448508ba1ed73acf74b4b220f2d3aced374f735cfd34881a8d128d)
(k 0x2155adb0f340d0a75a0ca112744922286f9429ae7589135ceb5348536ca10fd81c5cbd11b35aca5cd0f5353f4ae064ac051aa3))
(k 0x406068d36c9b31475)))))))
(b 123
(b 105
(b 111
(k 0x22d06478f7194349b384bf10a318b6164f649a62e31065f9424484d2b4a1224e64e8b3284bf3e50a06f56a0e1f01)
(b 112
(k 0x1d24714c5150343c8d8097c931113c9dc42919214deb291142d1b45dd282a0c40dda878762985e43a1a3b813a2b37c050d2fa8412e62097492845f21e028f)
(k 0xe46f24c8f1128543c3a606379064788f49c0505)))
(b 101
(k 0x30a34469263d9e4749ee3a8f6499a47b9627490647acd0f22499106498ae3f463274852246950962274f6ab)
(b 97
(k 0x41d1907776883c4545719bc7ea0259a328f21e6eaad1520e599624687e3d956f7)
(k 0x1037492aad274b11054193a11e50a0a833dc8b58846942f710786a8a76a0a8310742a065083ca65077ba3d5a0774c916f723299a1e4290e8f1bc478f68ca929ea0d56d1))))
(b 111
(b 141
(b 167
(b 180
(k 0x4148b0a682a9a8da325724d0d1424ab141c68a8695a5f98a7b)
(k 0x869672b0b383c8cfd44c91a1689a1b3f314a2856c654523c7b55d019fa7296a9f1b0a2a049e2491e6297e59835c145313d434ae8f13d869ed2f27))
(b 179
(k 0xd357859ed134fd0f07a95ab49515b87a1697c1426c924e9325951f17)
(b 149
(k 0x10f46d45254b322e87a372b14543d0247c4c44c8f48e8a8b9174ea061054f4af0f48d66dd)
(k 0x28453d8a2045152e3da3c9d6ea531903f50227c9e8a53a5a25a9ea0d298791b2370f4a4854784652745e8ab0a7a836e9f301))))
(b 149
(b 167
(k 0x81a295c08981c1edf29087d7cae37a0aa4a22a693f5f54d21d5512e528b236b3894c0c8943c779889fca61a7b034c9d2aaaa1e93)
(k 0x23c53cd24c9131b2b415d2a3d9061270720eab290a795cee97c342cd5a9684bce75550d3120e5210d56c048322cde35a9a01f29499174ac4ea374316594a3697a8b3141c28b0137c34f6e3))
(k 0xf675c348f1ac4a48b98a223592631b8c46ca14a4be12725a36bf2b51e2049d1ec6b225192b5c701)))
(b 112
(b 95
(k 0x8bb6c8b272428d277c050d)
(b 83
(k 0xf26dc44a11b7171316293a7b)
(k 0x43602a1274c51bcb30b33c92e438de4991611b398a70150b8c166e3378f616686c44d740cae4990edb14388a6294886c4531768a12cc7b6da2e77883a25030c546cae4e90ea12ce025f)))
(k 0x44481404ae24d011ec774358a43a521ad0147845dc675a16794eac440d2776ab2a1841caeed17ce323e02b3)))))⟩,
⟨(b 91
(b 167
(b 186
(k 0x1c2db2dc752742cc6b2253a558e27e94e2aafc225324e9569096e6514e4e9328d)
(b 197
(k 0x53c0d2339499424fd42c2b5670f15a5493a8291a0ca6b2248f2353327)
(b 175
(k 0x12959ce744d2b1c43d64e81a0e89accfd)
(k 0xa2d7d1d3d57d5554d10f469eaa6cb54120e9fa0289ca441e5a5552759e7289a9aa0d744e95a3894e4c856cb5134ad1d484992345996f2913d1c81859d1d3f839fa3b4b32664e27eb34a62669))))
(b 197
(b 158
(k 0x1946b17c7730d013048f16c275164991e51932bf22e938f690a4a4865a7fa0a83127419323b93a3a9828d)
(b 95
(k 0x252eb36d1b1d4ad45c93c1d130ab5f9ca5691a58a5afd)
(k 0x10701194759da46dae6b44cc112740606879664ea16899ae7d3f47596e6b9fa598ca4e8be70a263bcac5b962549665393b071ca598ca39ade4e91d40e52db)))
(b 161
(k 0x2cd524cc0c82a0f2d304e70b3819cf1329c9d)
(b 173
(k 0x2869ac0c9d214ab16f2d39c5064e8ba869ac4d050f593a7e8ba0e16e8f3e5072ccdb1d67a9f34f34a567387ac84ad8da262ae0b1d)
(k 0x12b41d1339c44d6d4e91a55952c14148491e609ae8992944d172352773c943860e928839cf2d16673c964e17797b9d053863a4151738626db)))))
(b 97
(b 197
(b 123
(k 0xe146abca10e1368e625a3c9909e83039c3dee158ae9a906b70ee41c8d13cbf36962328b64c9062dc77494aeed)
(b 83
(k 0x384ed2dca31ee768ba5b9f2899a4284a7af93a51850bb4a3a696e5712773a36979f270a35170b19a906468495b9f23691251b143858a4e857468a2399dead)
(k 0x2852917cdb30422d6e09d1b06576ca4e72fbfc8306d399ce5590660902709daef049e334d76a1656907314e146c9d44cad7f9132dce12b63a3f51939c8f305de57)))
(b 161
(k 0x24ef726a26b27a29dce71ce107328bf2939cae62cb4464e79396e34bbc4b47720c89574af09e4e4e5214a5272652d7baf4ff)
(b 167
(k 0x31637132f40e29d3ba3a9698a3f57a77ab417e3a7797ae106d5e8d28e8e255982b7)
(b 182
(k 0x15ce14d55d1dd4d3fc2ddce7e906ef)
(k 0x2ba9a385ff070af75a0f253f4ef0b783a56779ce0af4320e32534fd394e72f50792c9c15ae12f9fa7389a38826b9d07464711defd5b82bb84e73bc672f473add253e5831d)))))
(b 85
(b 179
(b 197
(b 83
(k 0x27a0aa72ac5d4bd133bc0868f5591ab73e42851e4e91a139dead2226b9d6a3)
(k 0x41a84bd13a509465e956af2b42f07350956b715e55a9a4c8af39529534ae569ee5e97c759c2968b6349ee568ad3bcb7508ad3bd568f))
(b 175
(k 0x3b4772ac9fd24b74b4eb16e3b84624f71535495055ef7)
(k 0xaeed385424e8ed4c91e41957270a6bde4e99a2e70c4c94a2628c990ed2dc7aa193a2e691421432744dc24493a44d462848f4b4d72acef4045f568ad2341cd1a36a848328d6f1b)))
(b 167
(b 123
(k 0x15a9927513414b7)
(k 0x17c59a26384b7949da6723c3f672989da15a5ba57391fa59c9ce111e829c3313b69a142ab17cb34149d21eed969dc274e22dd134a521609322b7214b529769fa1518dadd213b662ef))
(b 197
(k 0x50bb4b7384ad081acd057691e62a366b9ce13aed2dce12b65a771cebd050c2dda609393b4ab5b9ce2dd130ab56bf481479c2ef)
(k 0x142fd39c5ba6a41d0996d24bd0b79684196e55ce48f13547c4d1177a0b01081a86523b9663384ed0d4f779ce0a173bbc9d444c541626ed))))
(b 79
(b 167
(b 195
(k 0x1ba345591647ab4992bc116ab3bc152108dbb9164c95eed)
(k 0x9395f190ed4695a15f392aceda69dd01101569da89bbc9588d2b4b78d9da898469044155e9993c3482a4e959c24ca1e899132b5059fc7521))
(b 187
(k 0x2b417d42aa8e659b6cab3f50d11a45b0428d1a44adc285b673a1a759ae779822b473809fe8f)
(b 171
k0
(b 182
(k 0x8f264c539c7691e62bbc23d5a80a2f0d)
(k 0x6d9dc2cd053bbb4c139d0108f809821425739dda5b956ef0b7839ce16ef5809827ea0a274bd39c2f5164e9ce9976cb4386367696e1e8a156a5a5598a8b888a8cad22470a64ab45cd208172a860b0d)))))
(b 67
(b 100
(b 89
(k 0x76a26a11a48535cff0818d2ed9393ab1a5f2d11376a066babc98a061032abb4f99697ceb)
(k 0x358768b2cc5088e35946ed4340ed93a851651a1a5f1ce80a1a3bd0d898d2226e73843e5ce70d350b2b6628f25a6b9d6869568983b4da8b43542af))
(b 94
(b 197
(k 0x6b0e54ea5a5497a832b4b715a16f2729ca92b50d218da77127219f29795a8f06d479065ea8c20c771ad4e5195a39888c34ff1c5caaf)
(k 0x57c950d07ec651e6d8d62028f3e5831d3b420ca976a1a6091e4e95a2c94621ae54b55f27))
(b 112
(k 0xeea10509b5da8b1a4711acb7262262ab1a56e262e51a5422d966588e28f)
(b 88
(k 0x70a4e47aa47697e6da74b1041cc5ca1b6e5709fa608e543c0d4ea7708351467218be358e645c9dda47a841ad42769b68691e418769dc6b20e4ea3)
(k 0x9d07e9d51e328e2368fa1c241a26226e73851e769d48b1f542599620c173c4ced3ac8528d3abf)))))
(k 0x2244251a629dc990695b93262a2e46838672993f4813fd3598a3c05f36a257e5391655952418a31ac77205053dcc52b53a0fd8eadc21a2353a4e774685f36caf0bd2fa0d0d28d3263)))))),
(b 152
(b 175
(b 131
(b 123
(k 0x1b4792bc8324c811d4176568c9ae95)
(k 0x53c5cf101f9f4baa9cac23cc22c503185451d486409264bde48b9174fd538fa3a81a3615f294e4b524e565150346d3f8c9bc57e2e8ca3e28a7d234891a6570b))
(b 119
(k 0x92872bc9d234775743f2f51d0f37f97a045bec8f618ecac5693a1d4691846ba5e8d14e9daf92a46cfb28c832bde621e53bec9d28e3b3d)
(k 0x2055a4bcf4859fe25f0f5e4ad42c1fc8e8eaf67aed081479062167715c5320d1d5584f68a832d51d11f4ad171d68a9796a775657b19212a18fa3fa2e089179347f24d7a47a62af)))
(b 171
(b 119
(k 0xf24490e5d08ba2ca63391e5c912750699a90e4fa3a951172494e56895ab4f244a742765633a9e349726391e1e4a76b8a0c5d292e4612255923d5e8d)
(b 103
(k 0x3cd099e98eb0aaaa526c8f4a4525e68490e90845e7a529e487a0a22af3ec9b92a2232b4251d3ee5e1e642083979e4891a47556c644be428791b466528aa168e88cc3df68f8a553ce71f4c72be6aed)
(b 131
(k 0x46cd51d4a46f046ac66aed2548f)
(k 0x1414a42b4fe15a7f9aabc9b0ad3fa2f190b115e7609957962549e62e4a9da2bcf110499029c455e479e51a12b97974878927512b22472249b40bb2b4665e6b9e55aa5))))
(b 181
k0
(k 0x91c2453c2c7b47c4f9e60ef197da1221eed091a548d2767a449dafb31d0b4ad6f1d37c274f32f92a0f6ed3ccea538b0ad68e93afb4251b3ce7a1dab5a6697a2e87a5667becf35e84cc2ca743d8f15))))
(b 187
(b 161
(b 107
(k 0x21e9f4542b4fe8380d4ce4c942bd4f8792348b1f2a12756f3f3fc8394208cff19d3e1ee2a14c8d19c7b5bc847793e8a9152748b09e45a356e5692f47c8b2b48d28413f07589169d94279265ff35)
(b 112
(b 119
(k 0x7b4f97b690fe439123d92a5f14f3d8f2a1a7e5e81ecfc79839d43e48e3c9128b07b3493a2a91a448f2a1)
(k 0x12d9aa921197c9b27a112472847308c7b4fbbc5341441ca62f9de1432f88efb2fcc34d542ab27a83942b6aaaa4a4273821ea141c732111b41e5a33becbebd))
(b 102
(b 119
(k 0x574143c8e6518792e9120f25346d140e48d29be42390e8a97a3387299c73508729851f1cd3f29d16510732e8399ce5d2f8fa9f)
(k 0x1f6122f8bf17e3397dfe9fa7c7f45505077a19de9a9966faac1de0aaa85e8a8fe559ce9ea424f8ff41c4fa7aa791afb2fcbebd))
(b 117
(b 104
(k 0x1ea5f27cfb4d4ef11c7f2ac7b31c3d92a339ca378fe5e8771ec7299d1ab7)
(k 0xfa4a9dc8931c1f53e8297a63865a54bf234bd5bda40cf4f77a0a2997a63865a541f4ce29a34bf5b9d46587d2256e5f9564fd8e5f))
(k 0x9bb1e6a908a1a6f355254f22ccb2fd6e89)))))
(b 107
(k 0xa7d2656ff3cd3942479926b4a72584b784b9cc337c584c72964489d97a1e8fa43494c5ff0717a1f30f4ad1f2647909d65addfe639bf19)
(b 131
(k 0x2ddfe98a32b5)
(b 119
(b 185
(k 0x4c48fa748942417aad2d5f6954144a833bfd3a3d91613c633fc8b4497acb)
(b 176
(k 0x94ad4531fc94a3e4fa748918795a7f0512aaa83d69e55a545d32d5a4dac209b19cf52fd5439a553f4f4cb4ebec0a665beed2a181e4769d254752d47f226aa8fc24a3)
(k 0x524f3414fb4242571f7f8797da129d0ad7da9246a2a798d24496a65a0687815a53aad0d4932e12e7)))
(k 0x41686bd109659de4b9565ea3e83a629b)))))
(b 177
(b 131
(k 0x78c141249a9de8a9e48f25562a52dc9a9da82ad416f194b4e550505769ce8fa22949de89)
(b 163
(b 161
(k 0xad1355255a7b4147d4bcb514f918aa97a7a3ecb4204fa878afc6d2343d42ab01ecaa72c853e9789ec854f4be6a8a9e2a5)
(k 0x5149b25e4844728549529563f9364e8fa82bc53715a15a999e8d244a9253a1ee7))
(b 171
(b 119
(b 175
(k 0x3b4f127489)
(b 199
(k 0x46d0748415b0741cf4234e71e4d756d249ea0e949e3312e673a9e6f8fa57912ed)
(k 0x48c27d3a9e95b0722e4e83c8ee9d2d4a51f47e1073d584df2bd313b50e2249d22c730ac5a93a674fd043392a65a3e29a6329)))
(k 0xcf074eabc20d9690883829e31909097d3d9a936578ee78a3282bb415acb3b6ca888f10e790a2e979493b55578d053e478aca4298c1cf93c52f11b78a0e8791297cf427e4296bb66aa5))
(k 0x29cf12ba94c1d193b41fc7b76a623390e6f9e29ecd4fb056a85190a120d5a3b8fe3acf49d7691e286b5274d74642b65f3d5756f05))))
(b 197
(b 163
(k 0x10b55bb48f4141fce7529568a84bcbcff47a0aad)
(b 175
(k 0x3b483a5ab73952125d19252c70ce8c8be4183cabced25a25b3f4acce8b9130723d195b92ead)
(k 0x2068acd410f29544775b94a479151068aa92479261fced579af351356b83ccd50f224838391e8cadd5aff)))
(k 0x73a528f961829beb71fe82b1c1973347d6e6388f996bd8294a9ac64143298185bca49f555197fa162373543c7f2acc73e52342dde17b1b1caaec7d330891dc835e92f194b60aed)))))⟩⟩⟩,
⟨⟨⟨(b 204
(b 167
(b 181
(b 112
(k 0x5705326d658da8a6f1ec388d228a4c14e367cb4c1566f0b)
(k 0xc625a6446afc234aec114c44889c35da329c27c8892653ab50d25aaa49509d4349e7c92a6eaac0f33b46ce1b9a568581b4ee9920493105058992ab3))
(b 189
(k 0x55a98829a85b8ab53b0c3d2726a9d89327c7bb0a1b134141ed0d5d4ad39a322fa0a464c19283dd2d3654cbf24ec31b)
(b 149
(k 0x1da812dd292a444d1b448f649a1e85aac42d0f4ea52ad25a8ea363da52828b0cb47b41616b3)
(b 185
(b 117
(k 0x4ea7c692cd052b4e74352910d859d6b09027b)
(k 0x25acc8d06cad03b38a4d290ab499da759ec468f6568b32fc752dc692b4a12ba6c166bf44a763593a0aeab4fa523d8b31b4651a527285260695ba849d2fceac1))
(b 193
(k 0x2c30d46d1d0f944b045f)
(k 0x1135356109b89a6a86ac22269ea047b60c6d2541423b592b93e2b49f4156a3591d044ee31d544aec1415354956126e73a1ab51ac6610586ad52509f8991a928d2c13349631859c2d134b4f6ed))))))
(b 152
(k 0x2b48a3ac4c1dd5a55902728f2254a92d4ad3490a1e5d70d1190d55a228aa328825a90255822a1455145531947d24c9da05670f)
(b 182
(b 104
(k 0x2fca29d0763c8f6109124c9d4a90b54095a499326d04c9030d5a95a55)
(k 0x232799dcb51e65a966548f652b7c0529d205b6ab0289f56621d3a4f9a64a8f252b0428a4c36d324497e3c92a4094a15689264792b4414e927110df56982132db5596e498f275))
(b 142
(k 0x42d0343c992067cbb42b67a549825b84c8d2b52a4fa55911224bf26479958ad43c891e5036d90321cb71ecad1e5430d)
(b 187
(k 0x10343accb724a88a16ad04ead459ab61e7596e9ba4e13a56d3e16ed11a0aeed21c4fadd6a1324b27cab21d3a1dab54440a90e9b10b508ea88b6d5b0d)
(k 0x1054648146ce74ac3b466738812646950c3511020c0d668585a95b0353d19275da8ba3673850c452136cc11b4bf1a426489274ca3a820a64892b50a5f8ab414b7104ad3688142d1934ad61b27))))))
(b 211
(b 167
(b 181
(k 0x2a70f4a52b0e52fe6ea3abe878c143e571b0b3769c23855a499f282870b057f27)
(b 185
(k 0x33a6caebf0fca92dc9f24cad126b517e13aed5649387a4e86a52c111b75a4ea9a1654c9d4361e24f6716a93d4d13385667b)
(k 0x21a7b2d52d41413781c956a4dca9c3d614146396a1a0b35ac2d034b50f4150d18e4eed09d96a0a868a7c4d0d41636db0bf24cd33062695a4e3da1a75a3729)))
(b 152
(b 180
(k 0x9352c851146492a32559ac438ae2ca6c5b9da869562b46b8ca22b507d1e55359849acd3a3a93e4696ec1)
(k 0x24d1124e36cb53cd214463672a270d08cc6db686a22729daa28ad2f4c12a4b70b734ace430b))
(b 182
(k 0x2d41fcb5889b63da327715cb72946b086a65b68c94aab15586a8240a1e69876ad57ea10bf2b93e3d96649c61224e543d6ac105fa79ce5994a93)
(b 142
(k 0x79be52b4dc42d0282bb54f43c4d83bab4b73d82bafc7b2650f5a94b0d)
(b 192
(k 0x42c0c40c8792a0a5bad566a792adb17ca50a55997a7393a20640c951944487a750539d6aed0a7a570b569823b43b27c4726c771fc7b2dd6b0d)
(k 0x1667cb6c2072f3e5115993aed1d697a4230a1e7c8ff0d))))))
(b 167
(b 181
(k 0x2d33b4ad371ca5fa56a9c6c4697ea992a56a7670c9c4ddda93a767c8f24a895d955b0f)
(b 189
(k 0x20493304a91a47b13e258f669adc1ee1a379ce4997e21e9d264a126d02b50738eaca3da1a739a6ad)
(k 0x2370f4dd0d2fc869525a95a8e96e82b6c4b626818b54b4b72a47b2b61e11abf11a4097eb52a4ad1ee4eed09dd649d8795a899f27e9471db534153b93c6444e5a818e52fe4f29)))
(b 182
(k 0x99284da498bf2853a2a952528b44bcda5497ed329e2847d3b455878da889ca97cece1)
(b 152
(k 0x4448d4ed213cc90a2286846cbe3693bf4e53ac0994f996a63c92a4295a9d8db264329651b0f)
(b 142
(k 0x10336cf946c5855997a3693942fd53d2b2067c8bfc0d4f9396e3c827d8255be65f0d)
(b 192
(k 0x24a5aace067c856c3d3aa7a36db294276a67c97e15e0673a0aed27a76a325fbf412d3b414575281a5f35321d054bc43afc30932349025fa356a21f3b4bd5b0d)
(b 158
k0
(b 187
(k 0x2232f015d66b5295da5696f0f284eb4ad1b40c4451a11b0f3ad2f4a4f54456a5084f4af0f2852f4e89ec3cf94455b0d08d2951287890c3cb340d5afd)
(k 0x90c3d05495194aca9a6e979d65095a7ca230d)))))))))),
(b 125
(b 197
(b 97
(k 0x539662f9ff25242f70b32b8e6799feb7242899ba4e946cd)
(b 85
(k 0x13b2936ce94642d6368993a8b94a6e9eadf)
(b 91
(k 0x2acb51cc7b9b7290cd2116aa302cad4752249d2152126e1a7a9fe6e88949d0d7bb7cb7)
(k 0x21ae944cbf1a434cb544d665093a5594a811ee519525b94a8d0a52dca73a946948b728ca9274bf34cb546827e72c3556951e427ef759b845aa8d0257))))
(b 204
(b 167
(k 0x88c847321a8dca40cd7e0caa749c644b61e93a328894e1272d89a16ed29421a7534d3b87821d66811ec8d0e14091a8981840acc7b43626df)
(b 182
(k 0x156db3741edda6da32439029d081599b64e8eab5036add25335421453a59a4ca5)
(k 0x4ac64872326f9aea539ced24c13ced869ae8c810e8193acc75096cee1681a25b688ad4255565990342d0f1e44eca28d887818d2435214b616b36db4c126a70874093e49acd2f2adb64699a5b9e6dd)))
(b 211
(b 97
(k 0xbe5494f133dc20657599e694a327fa228b94e7b8a929e26db)
(b 153
(k 0x12521a8782064a37c0d0f93ad421d668784395687ad4a51ee1a909fed321edd02772544a4f3781a562b30d87a32f7)
(k 0x42cdb15988a528c9dadd06b5988655b4c70a4e5ba5a76a1e819b6f7085acd2f76885acc8951ad4a5)))
(b 153
(k 0x24e529ef0325f1337415cf7439ba6294a12786ad51b0f)
(k 0xfd8ca42258f6a53352924d131295093af73cced0fd74b74b534c43dee549ba4e89493e8955821479275bb0f06d81b4cf95988954c8d2749f02061e86accae3488943d1b2713e34a856adb)))))
(b 149
(b 117
(b 204
(b 100
(b 161
(k 0x166a9a530f4350539c5c64a96a6294c0d0b21681a0a73a1e65)
(k 0x27c51a5245c6511c23319060764f08d27251024f8de14d263a8d6ab12711dbe38926178d641a1c94a322330f49d053dc4f23d0b59a2e11982b7e1a4b))
(b 116
(k 0x15d5a7134c4b09e6f1b41a5124e88236d4c810a3439da2995641a52258a34f881b7c8540cf42091220a8db7d02498f942cd71051b464d327)
(k 0x1b542812ac3695625a248321c93085cf52720c8f568ca588ea7691240851c35133b46523d4269)))
(b 197
(b 97
(k 0xab10621c751f4834c8e234c94531dc79adcf70f9b4a161033095c694664eb3)
(k 0xb326420c4f928fe8296f592ac266065590250ca41f8b620aed218d6118948fcab4190551a1c0ab8c94c8f285323a90e0f5b48fd057692c3e4ea7b96e9794210ea3284d74b4df3de4e63))
(b 211
(b 116
(k 0x10e373d27669a5f03184464de85926f90f58292625a938591e034a1d27254a50543492a1aa323e0727)
(k 0x8f2a4850ad6e91a769a4810a43918c7528421b039b9f2499ba89a1697a246fa2e518c697926768ea3cd0d7c91e508934648cc35291ce86a52ed23e4e99))
(b 192
(k 0x4ed1d4152959c0d134bd190ed8eaca6291a4948da9a5297c3c12ee251a42b49da207534ed65ac88794870b7e5f0d)
(k 0xdd40d5310d51aa68cbe46f8de6e9563b90676811adf4cb7455a74f7216a70f040a0e1ea1)))))
(b 97
(k 0x27f034dca34652d43c329424491b1b3fce722638a2e7aa5e6ebcc49dea2c3253fd214651d42962b3)
(k 0x94966ad3b48598a8c8967982bab4872991e732066ea8c465311cd5a768967b881c85192530f46c399db0b6c8485670342ced44cf943da67b)))
(b 153
(k 0x1131da11d869bd363b8d6ad24c4fe328288eab4ab12f3da3a8ba629b3ae1add10d3d837c4c4b204bf29a568f70f3d536f7)
(b 135
(b 97
(k 0x11189c0cbf54519384f74d42b57a2f9ef2115a7c9fa7ba2206d56af60731)
(k 0x4840d74537a6285ab48909eace228cb643de1a7097e8183dcf6734849d204bf3669a2427b365194a52d0b33d9025f95af79f8599ecbf2b6629b))
(b 117
(b 161
(k 0x1ef1342c43d3a0695fbe566328f73f4a42dcf7879d67ea172113226ebf485254a5021f53149488a4a9da533d067a6bdd6703)
(k 0xfd49493375174a41ae8392a524dc4443cbf529fa1c2b32fd35484eb43e9a6ea2e3dc4b2fc5faacff4451798841c2cf92cc9b953598f647a5249bdd173767f19))
(k 0xf72128cb326c2628c9ed364652549a2ef323cc5))))))⟩,
⟨(b 95
(b 197
(k 0xa67518d031a483083558c6818b70b28ca104f558d28b892969ca39542811664c91a448f25092713d173482e91a309fca7224be93)
(b 182
(b 196
(k 0x5d6fb6c1a68a3fa06309570d09396a522da1a81a121e45d22509205ae5297c0f502148d28b8c327055a24ba3394e37c5d16cf23087d9bf0d14d09349073d0ab1e962148f23486b954291a5be75)
(k 0x12937d490a17296634a8e4fe2e9da041a5b68b8f252a4c1d53b4f4a1879ae9390d8bbec1cb0d55a2e22f3d49d2d6b94b0b))
(b 192
(b 179
(k 0x12e2ecfc3964681264156998bbec9fa066f92e0bb1740d5658cbc292aba292e5a8b6818d30b)
(k 0x3ed0f42cd739c87a2e85a0a34b6ca525249a2e6fa0685820e7a90ad6123f851d146119c972947f42692e3))
(b 177
(k 0x5d39c4b6569ea925253d50e2e1568bcf5211d65ee31494ee1ea7a6e729f21e7452ac6937c8140e5f0d)
(k 0x50c5d3d0dfa1926e309c9f72f45daea4a466fc34a52726da52aa94aa1a929e9ae738df24d29719f603c9fdaf2f43c9ca5e4f52f7d94690a52b52961b3b)))))
(b 143
(b 104
(k 0x434f508ec3676f93ec28d265a8de909f7173fc9183fc8e4e959ea154434fe6d18475234a59d85254648dda7f2ae3b0f)
(b 146
(k 0x1130b45c3a8fe3da2e3c9f73d0832e91a52cac4b92629d0640817627674494abb)
(b 97
(k 0xd31321e448d2588f2bb11d49e1e8590b45d0f9b885c9d1798849cd25390e3ccbd5789b6c418c22e93208ea921c53254833494a468f32b)
(k 0x42d134ac2ee262da929888925c7b1fdb64694a0a6a92548d2965641c442269b2245309b3dcad171a90612f89a17274c47f20d2d0533a8f63f9070f45db61468322576ab))))
(b 107
(b 104
(k 0x1fc0e65f19cfe2991243c749f0732f82fb0c55338f6810369ce1a3f9be0e65315479769bc93)
(k 0x524ed35c434476f8be4f9da0badf25c736bcf49338c869c60fe39974976bcac16cfe4092e308ea369ca25c5b37c4d21c933caec134f2368ba40932188fe25c736b84c52e3ccd526e7))
(b 155
(b 71
(b 187
(k 0x20626a5c69284ab09f81a8a5588ced149818ab849ae7aa5276d0c90a92949db2d0a3a4a52399da7b0d26b8879fd42a195717)
(b 177
(k 0x14f54a4c8719c9f285651652061eab)
(b 197
(k 0x1cd0324d11414a490209797c0d2688d0d0b4b429d264ba162e90255c5ca1)
(k 0x3fa5d0f097be61a8da2a256934be1e29c792662f450fe94a22559421af295250b2868a909054a52d45535514ed4852727))))
(b 111
(k 0x1be7b21c768908e9bc7b4490e21cea5318c671416da56a49ce176120db5ad7e6283)
(b 87
(k 0x37c1748e1d91d40cdf43d1111a168930d1724c45ce523a1e44a8531079cbdae81a12549be5092683)
(k 0x3994cbd19c8337c4988920ca143814d2a8111d0b4bc141278adb57a1daa124c8725e8a12a5094e3a6f04252a7b2a48e1a506399429f))))
(b 149
(b 111
(k 0x379d47f05f3785acb5062ba623f9743690234a8c224ea2fa92498d24b8da2a90e5316d43ca117e2605edf15c9717e4e41844cfc266cf1748c0bf39436cf0f3e68a7b)
(b 103
(k 0xb54745f1052b9463fc45490fea1044c4cba8ea228b932d7)
(k 0x536ba244a89e398fe6943c20c8710d5a9f6a49da1db558e9bca63f9e6a10951a4a6548f66f926053268d289254a908e93829051496ba624094c6928c51512931fcbe97)))
(b 161
(b 104
(k 0x21b454147f039c74a63397c8e8fe9f0a61e886a04fb0bf1d879beab)
(k 0x5f07b4d9122faac3f92d0d74492a7b28d3e5e9be4991ca920c4ed2f8da4e49827d5240cbcb381a1e12f2f109476930f55b9c3ecbe5e93b81a4e61962434e546cf949d0325d56bb))
(b 179
(k 0x28417448fe408bb1bd0b425413ecba9af1d25cf6ab554f30a0a868a5a8fe338f61cf2f45c378bb4942c9fa055683)
(k 0x4b93ea2aab2b28a0fe558be33b2d4525c7321e7a8ac4c23b0f558fe7990e4ba62e7)))))))),
(b 161
(b 187
(b 176
(b 92
(k 0x444a6771bc7306993a367f95a9085f1d48d1a4ad4fe5b4f0d2509be7aa0a0baab5346996ce496ac27f92d4468a9ba366fa4323)
(k 0x234a13d41a4eeb12b47b0a7969421f4812b55617ce31ec1b8be238de2bcb4d29f))
(b 92
(k 0x9f45a3672bfd0b3d53f1be88a17270dfa69ea2bb4d82a7288a6e069a2b96171f)
(k 0x14f34a42f10df8295698a22509ec89899ced1353de29ba4e85b2c1427378a16b922285b8c4bedea7a6e20a5f729661caa72848d1b63f23)))
(b 192
(b 175
(k 0x25a89115232651f3950b112639322e92685ce429a892f4fa56a366d9ca50996bf)
(b 181
(k 0x143455352d4fd19394a68d2558beaa9c65e92e7792d25a8cd355514cfabf)
(k 0x5bcfabf8caee9ea7291a6290a5f0344c3dc2c243230993da5e5f9eb3181bbc0899fd4c1f4aebf204b94c52f8192d24e0e0f73d5361729)))
(b 182
(k 0x934b43bd07968898fa174d096c1cbfb7a4699a361b72d8fc152901f57f4572a0a81a669082caab83de65b11)
(b 202
(k 0x32d23465113fd2f065bbe02909c67fa0af114f90c0cf507b809c62667d46e0b1f)
(b 92
(k 0x242a6c0d0b165a6a5285c1c2fd4f39533a6a369ca4296a0b1f)
(k 0x3db1c7d1a4368be932fc25303839ea1f4b32663e5d2b41a52e2e8d63f91a40a0e568eab110b8fa0e7f82363e5397e4cd3529818298f65fd162273))))))
(b 171
(b 153
(k 0x14d32d1b48d0d11e3ea9a4ca47170b347bc4174b317e3b07)
(b 185
(b 202
(k 0x326cb2649738c2e5562cca72e5161127d2e4ea46d1788cbc26f2344d125092ee5)
(k 0x97dc5f3111377a89baad2d4c5237ca068b859cb50306b4f8e656926ab83c749792615b071413a9cb4d081b7c5d568188bcbe2313))
(b 181
(k 0x4044bcfa80a567283eb2de2498b7bc5c73b12397a92728fb1304caf5e20a6cb729122727d4a65e9b98f31)
(k 0x39a82a6a0b312e489a9a98834cb4732863b39103284c64195620f050be4bcc48f49d6450556a694114c8f38c93a48934ed2341d4d38d03ac847a865301))))
(b 166
(b 187
(b 92
(k 0x93c15070d231a5a9c8a614d729a4964158e23ee33992611e66aa24314c08f9121cb4ef55c6449e328fc4429f3b7c849cb60e535513e41bd4d2ae9ebbcb4e58fc04202bf8fa9e91a5e4647d2ce0edf)
(b 155
(k 0x534aba2a5b0154447d2739c44ad1034b69a8894f59883a3f0345d334ed2f39a6e568692849529c9906d7cab55719)
(k 0x2930125e8f9f26d4444de4e0caa7234998f9cb230b15994e5091a39853e5b014e5274450d3495b07)))
(b 197
(k 0x23f53436320e6bf5060297a5b4d24c44a029da5a8cbbc31dca93a5a9cc147ca72a09054b5260fa8925c932857f11)
(k 0x8ca1a7d236414df435398fa5a9787b4be334d20a86a33230a6cce3e97b8c6fa0e7790512ea9a5e83d352d3bc1123eafd4f205414be9a82b8e32584718a1afc7da6a5b1929b07514f15262327)))
(b 156
(b 173
(k 0x226833b0975491a449a48392e2da7644c440becb8e8398ae8f9ee62a109782889638e60bf078ea4c1ee9a0ad29a24a12548123e3a8692eab)
(k 0x2326936e4e9da422331155d492a71f4ee6207d93a771178c1412755d9632113aa9f53126293a27194ae22ef))
(b 131
(b 163
(k 0x40d3f0369a64698a64492cc86a328da3a8298694a260998cc9d3188a4280a24f1)
(k 0x992ed36762653b12d2ae9a8924d178ec0416254c7c952ccd21d4974c849e3e8c9bc83c753144a17054bc12e6f82894d160290a1af1))
(b 111
(k 0xbc9bea2a5a86c442a32f938eab1a82a7a8a8b95a6dbe407ba89131d435f28da2e94a7289c0493a5a7ca1680a3a61893be51b8c84ba564a9129e94ca120c14e526b38c13993ac75b7ca7689c6622ef)
(k 0x1c698c0d190e69ca0e86a2682889a2c952649f0973ea733b88bc436e9a8295a1130d9d81ce0649c1d398e858e32ef14d9d92e7d41e22f9)))))))⟩⟩,
⟨⟨(b 161
(b 111
(b 185
(k 0x11d1cd0f454971364a8d64483a9ac9510d8ea265ecb06b8789dc3e3a1ad6afb302a08d6649022d6167d87ca165743e3b3f)
(b 81
(k 0x14c6d2548917c8139ca2a82a4a728aa3a6b)
(b 224
(k 0x1d4bb1ac5d28487942812640ff2f5d94285891974d689)
(b 237
(k 0x1231ed15c697d246d5749710d4be1e73a5a7cb2c2730f508d6a7a5afb1738e90b3ed42408bb3f)
(k 0xb54250d454fb12a4481d64f0f508ee07afb2054935d143d8879dc5338d431d19681a7e84a3a6f92e25)))))
(b 104
(k 0x7340c9d234557a49d0b52a125f0693b8bed505f3c91d398aa5a99644a7c348e6276e310e39c8ccb8e8be28ae34fccb2d45505fa49970f226167f)
(b 132
(k 0x1f6692cc5f2f515294338d23b8fe2392a0da7b204791fd663994a1aca314cbe97)
(b 153
(k 0x474a541487036a951d238a58c95238d3f359767f)
(b 174
(k 0x25d2720410ba7a474593a2a6b0d2bb39c2253e4b86b53c9739cd32f)
(b 181
(k 0x73a1b232351517646a5c4fa8afb0f68c9cecb12e23a972d4d58c8beb094b3f)
(k 0x232849fb2f48ce546ce721e8d9ce91a268490e2f9ea242a7b54974547327d651152b94a3f9c64b9ab1917c4bb9e7677)))))))
(b 156
(b 155
(k 0x1091a50b4150d4046b464730fe1b8e6438fb4250508793c04cd2fa4c6a8e643854c2d09484fb2fa844acda3a88c9d45d2ece744848c931917491cad2a1025f25542ab)
(b 179
(k 0x954ad111a4bb3ecc939c2a4f65592e8c9f70b3d44acee2571139d5652a92a786d23495648294da4aa050b3ed4323)
(k 0x44426c1d53644aac8d3a5ba3f9924a9266691139c9352c64a1079a7816e47111a4ab2851d95897254c924c6ea168e9a49192e36aae32d502e92f139f9f693a1e1567d9ad2b294a1859eb01)))
(b 116
(b 185
(b 111
(k 0x4993b4bc3d449ea5d25c4d246899f21fa3b104530d4e70153b9ae5e7a9b43b82aa38d63e646339ea95)
(k 0x1fc6b38c1fcdf4da5cc924c25c57349923f87f498d6d502e9fdbe1e52664a9425e6a8a86d144fe222232d49749d396a9d277))
(b 158
(k 0x36aac93a950d38c0a525cda77869c72f)
(b 77
(k 0x89a92cb37421eab89a16d51265599249cc991c04f5)
(k 0x49c5f81b8cd544ca505f559369d89fc46161371308eb7d9b0d32464b54dd07f6fb8c8e3bcf426e2625eab444a586a92498fb43e023ecab46c25d529199636c45ab2b))))
(b 166
(k 0x8cbf41926d93c053725e4b9428ec34264fe668792850e2f843d77490d64a9431940556e3)
(b 111
(b 196
(b 143
(k 0xae894ac23112bb0b0c753d7dace2e9d2969ac174ee1a4751ec81358ae498fe1dc6d1d4691751319)
(b 155
(k 0x1618ea8a849dc0c85d254754c87a6b39cbb08c94cda4a8ea2891d424953f4cb2a9ce89)
(k 0x224fd0a46939c3492a2a8da4b8174aacb1a4fd25d12408149d46d2245d254ef1912e8c97673a1e4c88ec64bb39c972051243ca339c53504230a2448da2a92f192ecef0d)))
(b 186
(k 0x21a719966ed3c435424a9ba99355190e791a2425602899fa73a32c901ae7a2fa74554093226d0d354e33a996155130f)
(k 0x2241179f9a61a4c9dd5f43c21b27349328b90187a6cc90a17c86a95976277193e61ed5)))
(b 186
(k 0x933ee2e859ba44d3d5f06f36a4e66a6453e2e6a9ba959fa89a333f086b7c774c8df3c92e6a9264353d4ad0339cbb34cbc1127f668f24b9ab0f)
(k 0x227173748694a669aa9932c4364e95866be632b0a7b3f11d9e9ab0f0798986ed5c97336565d84bc35ce3eca525ccd32e332f))))))),
(b 169
(b 155
(b 123
(k 0x629bc3fe56519dac11a50528a7f85692a9d87a66ab)
(k 0x5146f25c2c61e9092621dbe8f2b4e90879acf64a8d24250f56aacb713d8b8de76a4257a52515211bcdf3fd094384090e6b28d5613d489ac9321c892ad6ec1))
(b 159
(k 0x3b4bd23cdf1155b91e90881c55114b9fe5e893cf44792e4e89ecacaf4d2f41e52e59b16161fe7915ca90575b92e4ea9e2ec1)
(b 123
(k 0xed2dc7724cc3)
(k 0x113434ad4144e835a64772260a51a2a89962db254a6840c25459e847a5e3210e571124e90305424950da34912ad86b4419e7a438ab4f4878a92642d1340c8d257177f886a2495455033fda2b7))))
(b 175
(b 178
(k 0x1d2ff1d247c9394e489128fc0d8eed484fd4044258e8f8e9558ee9195edb23e719527296e7e956d135ccd)
(b 196
(k 0x23ee9396121631f769ae11ae545d1335de6c73342d58e8889fb9d5657b6c256e37f96e7e956d1097579a23b91e558d6799da5296adf)
(b 205
(k 0xe9438ee7fb6cdf295152bcbd07b224814fd15749fe5794549d134e50f2bd093fdda13f98913034842be068b9624696b1f79b1c1218fc258ee317a9d8bd819c6889fa6f956d1)
(b 223
(b 88
(k 0x106e931cb53b4d12f50f394e3)
(b 79
(k 0x3b956db344e337c8c9da6f8fe74a2252a02908fc39db6689be971da2b71f4842256a5395e4ba429cc8d8e6fbcca9)
(k 0x36cd13a4df39cfd35d03074c0cff6d97a71903688cd6f8fc13f91a270345c48dca8bc7cd7639a2f3)))
(k 0x13f8d8af8f9a2f338d0122a7fa06799d2db20636d458f97a889d29ea72ed19adf0889bf1b9fa0695abe7e891aadca81)))))
(b 181
(b 155
(b 135
(k 0x2be168d8358e4a5174ad224659592a1743c92b97ab26b194a92562eff28c4bd5e25ec1254ad95a1a9a8afc252f24c1e54a448de36abd174f642fd)
(k 0x2bd212b41fd5a4f92a90bfca32ac87a2e0e54ecac0fe4bcadfe7997946ac8a30d6499fa979089f3a5dac104fbfd5e27de6519da3b5d255b1d01))
(k 0x5d579be4f956d1097514af22ca327d092163dc55da25c4fe26379fe8bd144be2e9fc55e655b1cc10af7fb3440d2e909fe6195612e51c0c6b2959a4bc59606ed2ad8ee9))
(b 178
(b 159
(k 0xc1093976066b9564850147d8295a24cd26e9d876a9c97564a560a42b2a525e98655c54359fa166cd47cab8085e9dcd77684f62eb2bfd01113214553506b90a028abb582e3)
(b 161
(b 155
(k 0x2c63f4d595555252927cb72fa4f852b04935169b2145431e42a2a2a528fe4cd214558735)
(k 0x8fa2a81d34b74d52916e40d1f6892e949828abfc2969a11f5aa2531424ff07d81926979a887c0d3b2c62ac7))
(b 174
k0
(b 155
(b 171
(k 0x90b5cab2dc2256e9aa822dc4f52f95a450107f4893a5396353cf31794b04c711523d268f96ed112f27d828f8b74f5419595aacaca559291e4d1048ca4a7b48912767ac131e2f09)
(k 0x26b212dc87a2a84a568692f24c29c91a6ac29ab04ad2c642fd))
(k 0x21a8a95eff)))))
(b 165
(k 0x8ab04bd47d0d37c0de8fbfd7a6196e6f8914bc3fd5e7929d82e306ba0a06c7)
(b 159
(k 0x1413dc050930cc71bd0d37cfd0c180a12b29bf153fd2f0b74bd6584ab294a327e89dab4bd2dcab594c129d1f80b8c97)
(k 0x4d602cd3f41832149aca55a5e68b8cc74342033547cb75659737c24ccd56a7a6397a60d9406b48ca549609a29aa428ca772f132183094bd3b3457f4ccdf3c9fa24860974df53d05c6ff)))))))⟩,
⟨(b 78
(b 149
(b 206
(k 0x1053fd6e3fd562ba2c8120c515aa4397a7b38ca2956a323a49a12cd)
(b 218
(k 0x13b39425ab544926519be988f72f4441570d356761ccb721cb38e809df682aac934451d21e630f)
(k 0x1eca33352f09ec752959c5597a1acc61e2ce87cc62e80855c050f44438e6e80a0a4d93e2c9da5e3bd0538c873a4b7404bd4764e669053bd1d3551917a559ab313361f73)))
(b 143
(k 0x1128894c202ab37e4e2253d8ea1a8894a471156fa0244a5a88a2e6b24c112353483ba2c7f127889be975987b2cc6b24c404a68920d571916a3fa2e20a1e13726b8d314344f15d56a1)
(b 155
(b 192
(k 0x53d675ad035bca78a159d4f2695e449672bd4f1ae2c11d4620c8124c8725c2052e49b0c9a14252a04872246b73106448a6528be5b8205560eb0cd62255f43)
(k 0x27b2143487c64df4450112e5e9d22fa229ea1e5b96a688c31fc87af4a52dd4331050e1e891de3215366a245f238fb2dd5530d313b4a53587f344b717d431d))
(k 0x6b30cdf49c3ed9a508a103994d42b721c9768c34018aad125317c8307b50adcaf6894a748749dc5f2bca50975594a439d3273e586ed))))
(b 70
(b 146
(k 0x2f5b70d355191cce3484df047c25a26a9d26f95e71c5cb508f689aa1c6d13b4ef3a4df11980a22d54495f27)
(b 170
(k 0x55c3d0937d174dcaf119969f65e9861568938dbe57c9d31)
(b 218
(k 0xfb47aacbd30c465f688b55373a4df232232c33551597a060f7193448987bb443d0211998aad114e94a3451ee32bc21aa4d65566fa221d2bd4251d37cf6276f94dc1031955c3d1d26e5adb)
(b 242
(k 0x1b73159c36e6317344f90d19e82749b31475b647cdc38c354e9f6a791e3483a6886daacdf40cd11347f44c9caf)
(k 0x87cc44c53d55a9e80c9d2d1e511123938ab448c23ccdc691be224103194e912ab26e4e3ca760db4196e35a7436d566893681119558f2899b835483558e62fa746915689a795e4d)))))
(b 102
(b 62
(k 0x12e9b1cc669426d94f43d374bcdf6aa1c6a90e399a28c9e4ab2328b9a26d942142c3354cd87855c653d3b4d116f1aa62db2864e81)
(k 0x1ecd6298042766b37c33a84922ce494ecbe353f437d363b8be79142168a114daa8c8718627737cd128686669fa1313b8d687334d10188ee7b6aa6c6a61))
(b 92
(k 0x98c3cd753c6a99b271ae8790234a12a78d71a64e3d3e41aadb3fc97294a6519c607b76b444c46ad53f64e7c893b8cfb354df36d9a55)
(k 0x3543b8d6479a26d8db1aca523c6a79103208d26b847aacd71e8aa1acd517cfd35ca50d5559a2869b698a3c6a81))))),
(b 129
(b 167
(b 112
(k 0x85085359364b8e68895c7f1373990a225666f08555881a147959890b8d1549d1b444e693)
(k 0x574f44b4af1346d213d4950759d8ba358f21f9ea4aa4237a643b4591fc95394891e5115ea342ce262f5217a9822f51a930474ceed485131ca879321c8969505b76a2607e9390a22795e9529f))
(b 158
(k 0x20686a048745c8d42424e3f2ea5e42ab49f)
(b 179
(k 0x222ab4544295a3996240a1c264f5558a12647521e762851a4b)
(b 182
(k 0x2c602572cc21eab51602ad274a145c9f)
(b 173
(k 0x49c992343f1fc6f34c9521c9345c285625ea4b210ae428b31cd2688942ad)
(k 0x12553cf53e5152851746c0d75953ca187a567cc748da6e95c248d869cac35c74a15ea7a59bf49f9fa69a12759f2939427a94528a9eac2a996550c7509878bd2ce06ed))))))
(b 114
(b 179
(k 0x55a828891e509ef311bc7b21e3d94693a7e97a5489a2e97895bdd13514f6df)
(b 167
(k 0x17626bf9fa85cdc44cf64fa4e49acd6f0b9c9e425de26e513b9ba06959bea99da11e409cc3f0adb28e24aab67b0b2d24e69321e430f09f1ee42759da93a7285a062268f205be27656c3d0b44d273f)
(b 161
(k 0x9d9d66f9ac43dea3d93ea1263032c27aa1675a0735)
(k 0x49d2b45c11f17979673125e89a1e93d2426321859fa14f318b9be12b27050d4e4e9dc84df87b8c4ed273f52b4fd1345d422da22818831bc7b55890a0435a55310a4ab6628f2cd2701))))
(b 104
(b 179
(k 0x56c74879326290e8b8674692c43d2776a260328d44d460ea73569bc43cab4fe822b495379274089fab5a67b)
(b 184
(k 0x2adb2739bce33f4ad0a3808ad7397a4e9fb1d44c1d4e693)
(b 189
(k 0x8d27c7b1d513274408274deed4690a4191e398ea11e734f8ed2747328cd33dad47a9063a82dbb48344cde1da7320d3e1ea734993abd21c1ee719cca339cde69926ad)
(k 0x2b64e469467690f6f0b54690a7390f3f1e43dd0a329028ec3d13))))
(b 99
(b 179
(k 0x25a0c15b03378f6a33dc3051a3d927818b4c754112a909edeeed2ac4ca1e56a268b91a1a6f72acf6df)
(k 0x5ea4ca337ce71262b4891e5ceac9666f93b4d53d768ad0899ba7e93bb41c566568f24491a937bc0d13))
(b 94
(b 179
(k 0x164feb55244bcb24c9125691e5ec0c24ea373c449e95adf14e7391ec10a99761256a82a483dc9d3b5f54b4dcd3505daf7)
(k 0x4f53f1268f13287cac5ebb52f0bd4ca1e3cbf42c2ed87932849bef71274ca7e3c876ad4ad44a12e7))
(k 0xa340a764293eb317a4289293c7f1ec8f5aa647944c910a31fcab1e4ba2cd0d39d0aad))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40040100002000000000000000000000000000, 0x40000000000000000000000000000020825a00c2080000000000000000000000000000) :=
(b 160
(b 143
(b 187
worker1.1.1.1.2
(b 152
worker2.2.2.2.2
(b 132
worker2.2.2.2.1
worker1.1.1.2.2)))
(b 141
worker3.1.2.2.2
(b 135
worker0.2.1.2.2
(b 131
worker2.1.2.2.1
worker3.1.1.2.2))))
(b 154
(b 132
worker1.2.1.1.2
(b 117
(b 143
worker3.2.1.2.2
worker2.1.1.1.1)
(b 112
worker1.2.1.2.2
worker0.1.1.2.1)))
(b 136
(b 187
(b 155
worker1.2.2.2.1
worker1.1.2.2.2)
(b 152
worker3.2.2.1.2
(b 177
worker2.2.2.1.1
worker0.1.2.2.1)))
(b 130
(b 152
worker1.2.2.1.1
(b 117
worker2.1.2.2.2
(b 112
worker0.2.1.1.2
worker2.1.1.2.1)))
(b 131
worker1.2.2.2.2.2
(b 124
(b 166
(b 122
worker1.2.1.1.1
(b 112
worker3.2.2.2.1
worker2.1.1.2.2))
(b 163
(b 182
worker0.2.2.2.1
worker1.1.2.2.1)
(b 175
worker1.1.2.1.2
worker0.2.1.1.1)))
(b 141
worker3.2.1.2.1
(b 129
worker3.2.2.1.1
worker0.1.1.2.2))))))))

private theorem closed1 : ClosedState 279 (0x2040050100000000000000000000000000000000, 0x40000000000000000000000000000000821a00c2082000000000000000000000000000) :=
(b 123
(b 113
worker0.1.2.1.2
(b 169
worker0.2.2.2.2
(b 129
worker1.2.2.1.2
worker0.1.1.1.2)))
(b 131
worker1.1.1.1.1
(b 135
(b 155
worker1.2.2.2.2.1
worker0.1.1.1.1)
(b 129
worker2.1.2.1.1
(b 125
worker0.2.2.1.2
worker2.1.1.1.2)))))

private theorem closed2 : ClosedState 279 (0x2000040050100000000000000000000000000000000, 0x40000000000000000000000000000020821a00c2082000000000000000000000000000) :=
(b 147
(b 113
worker2.2.1.1.1
(b 117
worker3.1.1.2.1
worker3.1.2.1.2))
(b 135
(b 117
worker3.1.2.2.1
(b 112
worker2.2.1.1.2
worker2.2.1.2.2))
(b 123
worker2.2.2.1.2
(b 119
worker1.1.2.1.1
(b 111
worker2.1.2.1.2
worker2.2.1.2.1)))))

private theorem closed3 : ClosedState 279 (0x80040050100000000000000000000000000000000, 0x40000000000000000000000000020020821a00c2082000000000000000000000000000) :=
(b 141
(b 107
worker3.2.2.2.2
worker0.1.2.1.1)
(b 155
worker0.2.1.2.1
(b 183
worker0.1.2.2.2
(b 99
(b 129
worker3.2.1.1.1
worker3.2.1.1.2)
(b 92
worker3.1.1.1.2
worker1.2.1.2.1)))))

private theorem closed4 : ClosedState 279 (0x80000040050100000000000000000000000000000000, 0x40000000000000000000000000020820821a00c2082000000000000000000000000000) :=
(b 85
worker1.1.1.2.1
(b 73
worker3.1.2.1.1
(b 103
worker0.2.2.1.1
worker3.1.1.1.1)))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3
  · exact close_prescribed hq (not_goal ha) closed4

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2.result
