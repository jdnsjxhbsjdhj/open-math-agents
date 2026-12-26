import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2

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

private def cellTable : Nat := 0x10581c01fefe7ebf1f6f97bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aab552a550a75329548a350a813e9e4ea71369a4ca55269247a391a8843a19088341204fa7c3d9e8f2783b9d4e873391c4e06f371b4d86b349a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1d0e06c34190b0542411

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
private theorem worker0 : ((((ClosedState 279 (0x800042040102000000000000000000000000000000, 0x40000000000000000000000000000000801a80c0880800000000000000000000000000) ∧
ClosedState 279 (0x8042040100000800000000000000000000000000, 0x40000000000000000000000009008000881a00c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x800042048100000000000000000000000000000000, 0x40000000000000000000000000000000801a00c08a0800000000000000000000000000) ∧
ClosedState 279 (0x800042040100800000000000000000000000000000, 0x40000000000000000000000001004000843b00c0080000000000000000000000000000))) ∧
((ClosedState 279 (0x4a240100000000000000000000000000000000, 0x40000000000000000000000001008200801a00c0000000000000000000000000000000) ∧
ClosedState 279 (0xc2040100800000000000000000000000000000, 0x40000000000000000000000000000000003a02c2222028002000000000000000000000)) ∧
(ClosedState 279 (0x10000004a040100000000000000000000000000000000, 0x40000000000000000000000000008300801a00c0000000000000000000000000000000) ∧
ClosedState 279 (0xc2040100800008000000000000000000000000, 0x40000000000000000000000000000000003a02c2222000000000000000000000000000)))) ∧
(((ClosedState 279 (0xc00042040100800000000000000000000000000000, 0x40000000000000000000000000000000801b00c0080000000000000000000000000000) ∧
ClosedState 279 (0x800042240100000800000000000000000000000000, 0x40000000000000000000000000000000801a00c0880000000000000000000000000000)) ∧
(ClosedState 279 (0xc2040100000000000000000000000000000000, 0x40000000000000000000000000000000003a02caaa2000000000000000000000000000) ∧
ClosedState 279 (0x800042040100180000000000000000000000000000, 0x40000000000000000000000000000000801a00c0000000000000000000000000000000))) ∧
((ClosedState 279 (0xc2040100080000000020000000000000000000, 0x40000000000000000000000000000000003a02c2a22020000000000000000000000000) ∧
ClosedState 279 (0xc0040100000000000000000000000000000000, 0x40000000000000000000000000000022023a02c2a22022000000000000000000000000)) ∧
(ClosedState 279 (0x800042240100800000000000000000000000000000, 0x40000000000000000000000001004000801b00c0080000000000000000000000000000) ∧
(ClosedState 279 (0x800042048100020000000000000000000000000000, 0x40000000000000000000000000000000801a00c0880800000000000000000000000000) ∧
ClosedState 279 (0xc00042040100080000000000000000000000000000, 0x40000000000000000000000000000000801b00c0100000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 99
(b 116
(b 142
(k 0x4a42d8e2598f650c645113794a2284a3e53d474251f8cb950708dc76527f96a93bcc47d029b9a60558da6438ce747e4a79a0652e91193f6225151d446129e9194a5b6fb)
(b 112
(k 0x1ed4b0f4e523296a227f9aa851236c9ca7c9aa6dc9ce908b1ece2232631d47b4490a508fe4f926c9)
(b 102
(k 0x3ec2d62a939267da749f0f4cb4b4264ca228c6408ea348aa52c7349c47df23e9571572b640fad9449964f8fe14c7d43d26c9)
(b 132
(k 0x52ccd3cd151b52d224995740f4553991236a2ae9)
(b 117
(k 0xe6449321eb3d15354cd0da34b641b62a4cba4318631cc7f1ed024fb244585f18d02668fe3487a9d16d7d9926ca2a96a82a4937325494552d3663a1930f3546922ce54dc64b8ccd3de6285)
(k 0x12d8da4a8ea22e9214448ba5a8961d2cb2d5023d84fd1303525313eca2c9))))))
(b 112
(b 95
(k 0xf2d51d45919c9927cfd06ac8d7a21b536da0e4fa4e72a3e49dfa3c4d9466765310d6c90a7a9923b8c9354e58cd8c1745506a76508f209f536a8da2c90d838d34c9fc4659286a4e9d9330b)
(b 88
(k 0x1492827a9fe839aa4c8f671b4c6d3c511324318bab255d3950d164ea9aa227f869d4c594ca0f19)
(b 102
(k 0x11f23211525364ff3aa62573cd071444643d49cea630e23a9123ead4c908c9f59a7995664a0e9f)
(k 0x3245718c3f8fa3c8b26ca32751ea991258f9c681a2240d1d50511265076cbf436a32232751ec6d1e59255912f10ae389ca288b224aa0aba8c95d320fd868f44f394f677))))
(b 102
(b 113
(k 0xd54ec3cfb1b26e93a8ac0cf33fcf538c7a9caae9ba799569f8e6f70d9275ca1e89eae9e67d84eb55ea7d)
(k 0xba298aa2290a1ec64334ea7ba748b38c9904ca8d9e87a227aa4efb0639f9262293a9293ec904e9ea751b27f9ba7aa64ae364fb4fa0e648a4c54ff3ecf532596ab))
(b 108
(b 82
(k 0x7bc55253fd1133c4a51167a2a99a92a09fa3bb9433e32c91194ca8a4599271bec23f251a652888eee9)
(b 74
(k 0x454a26d194d911b399eaae8d93fce93d5e6838f3445153a4f52d5071ea0c4a5d28aa82d3)
(k 0x830e60a2e33ba4a699e265894bccc951d353eccb0e6e922cb6811d26e83d3d46d4b4ff3641d31b3fcaedd3ba640ea8b1f4e32881e95ce3154511f48cb74751b532cf)))
(b 117
(b 100
(k 0x10b532bbdc418678a4d32b8f27521a24ee7214a34cd0221a853498d0705387a067ca8e99a0e9d9d293)
(k 0xa342bec792249301e9a4ea5390a698ba38cf66483254ef133d3722ce33a4cd4f80ea3729a9d073a5269111942806388a1546aebed296792693a5a698da749ea99))
(b 113
(b 100
(k 0x1a4e33243d1d28aa06a49e66aa327d8a4b6503464934c59279)
(b 96
(k 0x1ba691e4fd0f4d93c49305f719e20e2339e5262d916c9)
(k 0x3c8aa32b3c933047d04a4a6fd18a661f47319e49b248c99e2f9e2179fa3d418348f47d24d19364f11b67e99e78b24f22663d24c5d324fd6ea44d3)))
(b 105
(b 132
(k 0xa78a7c6cc121a9d3e50b1f4993492a4fc9533085d3ce548a4c4c69e8f9468d94f266323b9c685)
(b 142
(k 0x24cc10633693e649f68c885ca526911ec369927d8ea1ea5446622428ea4a9fe16c7724c853e812cb6fd24ccf1dcda99)
(k 0x18c9f09f8a90a7a87b649f65101ebecff215193d532368348f45d1b4514da2e8fa934891206d14a4c9f648851ec8133d3a83)))
(k 0x2146d4a47d094c54e9368fa6934c1fe737d9a61fefb42a649d))))))))
(b 103
(b 134
(k 0xdb330ee9d494bb5745e9768887dc24bb4dce6e92143698224a6d1f5223c9254a898ccd3a4dd114283ea449d508693bcbd3a45134c6d1f57715036bc5224c90a3e93a53da666a6e4551944542f5)
(b 129
(k 0x3e43f4f71f27d372f4265ba5ea8299943110266ce7b579f250a6edb)
(b 149
(k 0x29c44f953cabace609f2a7af4b5087d9d47454f6fd222a3bcc1568e4aaae2ae3b94c8317d16155f31f05097c5b1e54b1ec8b2967e92267a0d6a3b83bdbccf106dd52c9d214ff6097b09)
(b 159
(b 113
(k 0x25265907090bc9f3f45f0488fac5ca62ae3)
(b 120
(k 0x11d11db99571506fa78be4f91e55877a148f27c95a396c0cabb3e8d2379228b07e0c6f5455faa5956349293d4ab3780fcfa48bf4854f976e306eaecf53e9d2488acc54dd3499f09)
(k 0xf54a5c71b51d3728231bbcfd27ccb1feb7a96489b24292938dea8487d2ec290fccf2ae2b11)))
(b 154
(b 79
(k 0x1a4929764f9fa4ab8cb50d37e8aa238ee378be479de5ea2309266d39de132c17e99737)
(b 69
(k 0x692d49f12c7b1dc8fd75370ab8893aaea823b9fa5dc5416c69928eef5222238c67e96add)
(k 0x3f48f2f5092d438dfa2227d8aaba5d8889f5ba5e8fd304bd54dea370bd348c626efd16cbd33cbb6094e4b)))
(b 164
(b 79
(k 0x84bfcfd375673d54929ce32d491a6e7fa12db)
(k 0xa3bd4ff2ed091257ab04cf07f98612b52964e8857f892b8dea252f54fdbadb1c68da7e7f8c61a667a154511baa9c6f5609ba3f56a1fe8518428b2571942f532c7eb75b691))
(k 0x4dd090c13096a3b8e642a0c40cda1ea22bd21ed326e5aa12dd1256da223f56ae3)))))))
(b 95
(b 163
(k 0x53a0cb334c370f5538fefb47c5d8c6106b3041dc5199fa9c9d59db68fb24166236da3e3b9ce166c9454f55eb54232a794d0b4ed4e2cc8329d198f9aae5)
(b 159
(k 0x2cdab6b3bc9f0de4fa9ccb1333f9ca2c71f77a2c4556a7aa6659c24525115091d3d4d93755e3544b5387f444555999727)
(k 0x2cc8f3ecc91dce513e859aa119508da3dd0dcaa7092acdaa59cfe3489faf2728d343938e6bd13b5395e2d942222a72ec40c76bd93b344b4e26aaa709)))
(b 91
(b 159
(b 113
(k 0x252ef46d4327ce34cc8f33cf1)
(b 176
(k 0x1ea8ac951b52cab14b7a8ab8a9ce8da84264aa53b3c554ff4554274966bb)
(b 183
(k 0x3f37c571fcbb62d7b176ef1125d966b18fe8d9824a9bc9eb945d8e6488fa9f0de8d9de729823f93eab)
(k 0xaba1c542ae2a93cccf5266252613d5411deaeb3a4f1b0f5578d2489324e86eaed56c10f5455295789998ca15387f3d566d5))))
(b 149
(k 0x455112ac96c6461d2553956444bb274af3ba671f24e969ab09)
(b 79
(k 0x7daacd539ca714e55a1a64c7c3195650a665d95e4f85dc6ca732c9f74b8cb5)
(b 69
(k 0x3a533029ca63fb39074351d1b13bb3a96a399313176a5a6a8699299c7c2edd2869f709057c94cf285225d89da9d675ed3336d1f2cd924f8af2ed1f52ccf4cdd2e3)
(k 0x3ec5d9be53ba4e736ca12f45d97a539bec912d3ed224953337cbb749926d9aa0fefb19e5dba4bd36c33cfe6fb2453b56ce4b)))))
(b 147
(b 79
(b 101
(k 0x182532aca12ec7143455976888e2e93ec63)
(k 0x3ed1f2f44a48e5e9f6910e994a927da3c18d7aa136c999e63797a649f6509b63652d324db47aac3f87bccd1f36c44a3cbd3198354d0d3ecfd3d8998f495434fb3cd471fc8f52cdea7))
(b 87
(b 159
(k 0x57cf4ab3046f32c3d55e55c444c93aa599650966538b71f27c4a4f57e942b5)
(k 0x772cc852acb50631f5ea539425a95642bec1a67e5996a5582acd3333f4964f87ea54992cc9f33c9d2fba42ac6f539960befd1a4892ad6ac9))
(k 0x13f96bf4853c4cf54c222fd7abeca72ec132bd29c9d27e4a29d9e55892a52b54b53b29cab1295aa5a9dcfdfa13a5f29d1b444dd2548f5dba412abb2ad6a5e8891fc8f214db2554ec9)))
(b 83
(k 0x3356653a14ab0bd749ca3e9924292a4f8bd598dd49d6753c949d08fa9ce93ecc927d06cf14e479aa749ba7d99211159a64a727cd53257abb)
(b 87
(b 163
(k 0x216332d3ecc1454d53d4c9)
(k 0x304af2149d2cc509664491e4a9324e90d3a49f325565b2f419a72d0cf3508ee6589f1ccab394b6678e72bce5354cd254bd274b325c9c1ca74c4556599e63a4af23c852549d27d82648f5495ab09))
(k 0xab1424f9ce669675ea3e077728ecbd53c9c2ad7a4f8325768f2f5424299f3713e5794309)))))))),
(b 134
(b 146
(b 160
(k 0xbf3bd091fa97a571346cb34e53b)
(b 178
(k 0x28ec369aa264a147927407d50a62c3429263494f2ec851e4694e9924695692ce4910c93c851d86fd2ed3a929561fb0f494bf4891b29)
(b 196
(k 0x2d69d32250a9e9ea4b0f5041de824e88e9bd41428d30d08d5d893a3a6f3bd2f49477ad53b4e83e8c2bb1dc428f26f2d47786a899a65593a46a4d6707)
(k 0x4c54505dc9d0f8390f545315063a92aba89a8ac9))))
(b 116
(b 178
(k 0x618ea627b27220ec34bd3142a52d3)
(b 154
(k 0x2b6c33be3b390c949d3944e3b29)
(b 124
(k 0x12910f949ed233c45ad134bd254ed2383a4e84a36e7)
(k 0x61619c4351dc7f1a4a116a8e8ba839e27b10f5751398837b0d0f8ea6a949e289053c3c87b4e7203d584e23e86a0fb6b30838ae4616995f39839e2b3))))
(b 121
(b 196
(b 158
(k 0x32d31434b3)
(b 102
(k 0x28914fa851257392507d338f3073ed96c92241bd1569a3a8d837c1d354bcfb48d1292a74f5)
(k 0x37b24af2cc990c92cdce65c94f507f6992a74892648f27a9de0533c8e2c965a4c890514c50d8386f24d374363a9aa468d9274752f4353545523699127a9f685)))
(k 0x28b2792966e75051d4a5150ee24b1d3ec911f6a1649e24c90acb3a483a8291a52489d27e9f6d32242ca3648e1a50a2af5))
(k 0x1412d419664c54e9246827d81e3314ead4245f6879e2c98da54f5064c754f9c9ea94886a4741192a13f44e566f13a63609151542c93a4a30f186a62b34564a9f))))
(b 197
(b 170
(b 166
(k 0x575a7234f54f10a489f689b2b313f52f504659f7252569c8b52e5ce6583bae4e716645d6d4769c8421ed3ae822e567b295baa58dd276721272b4957329)
(b 184
(k 0x9b2761a94b64e72552f085244b3296d664939524853254f494d3a393a31d5d4e48b2e56ae1)
(b 196
(k 0x49ccb39c44d0d6c8794358d49d927393a699fc15b276c93a5a9baef0d99490a6495a45837b64b5709a678c3c1856a38a6a769363b9164f9b264846b649f4961a5b87d0c246912b52ddc2b3)
(k 0x49d5112776a4a5d843e63691bd5109fcc61eb570b2443d76dd0a526ced93aa2064c358e5dc3d4b988b4c9c63a4e6ec3e52d9))))
(b 175
(b 146
(b 196
(k 0x3645ac8d8eaccff3249d29e3c9921369d2355a459fab50895993a9591642a4ef1)
(k 0xc910a468c75450d649da5dcc49d4d4d90b55bdfe2d67ead593293c42d4a131eba1f50a7885aaba5904f5abc48b2159321))
(k 0x29eff46cc733cfd13950cf68daec116b49768db25398ea6a86a42193216cbc45ad7667a9e789fa5684f2b46f639292b54f284cf3c4c73f4252bbbbce56af7))
(b 174
(b 161
(k 0x59c6cdd4fcd91235698eb796642bfccf5145996a379fa568ff39)
(b 146
(k 0x193316355d49cef3fd291714e8c28ea526990a0b99de3a4891671164e71fc9b64c84235927f87ead4c12353a112c72d49d26c992156739)
(k 0x6f64bc4e9214911397883249da2bed212ce4a9f33c2b4ee9c9162e48b244ad215397d9a659bfc0fe8963956a4992d9)))
(b 177
(k 0x2e64260a723f8c95d99efb0cf7dbb43894a6fa36699ceff3642ce3a0ff477a9228da7e273313d5fe12ac9364912cc9d214c1909e2e1)
(k 0x385510f91fca39e29a96ab370a53393a4cf484166e198a42949d2918255e31d374c72ec8e916cf1354e96aa7895324cf78ce4ff7dc6cf5)))))
(b 120
(b 146
(b 100
(k 0x4d486a6a56a4a0ad5ad3c9b8ece4c507d299365d8d29298a1093ead4714d43eb155b29294f110f4d56a0d6b58e90a97a4a43de321)
(k 0x1f70262ca5214c407d46ca5494e62a07d94a4a95909e42b6128aa2655bd4349fe0f98e8de35d1cc59091a7a869bfd354851d4348d9ca14f1))
(b 161
(k 0x10f46cdd505254a4184e93748b1fca31e48533e3a16ac343c7f22c8533e1a65ce446e6208d56ca531699965298aff06932e528d91642a4e86886a549d2149c9164ea52692bda66794b15)
(b 164
(k 0x61ab461a46a3916850b58da124f9168694a9d15a31d2526586629faf510a5da1252916cf14f89a624298e5d99eff)
(k 0x12a94a6a485292951692a4663c252f46cfd33c8a9f284a3694aec1bd5a52deaa28939be1a98a568da467ca2a89b0c13ac390bc4ff))))
(b 113
(b 161
(b 196
(b 182
(k 0xa7ab70f4bccb4dcada2a7898e86889679427dacb1b42497a9e5966efd29e849a6659fa2138b9ba46ad)
(k 0x8d1ee8f0f46c86a0e8ad24f121f6511567a52929fe7e8fd86a0e56b74284c24583a52a615687d599120d3293f52b48cc746d3ad3))
(b 178
(k 0x5ee571d4bc3493aa4a8a7f8bbab4fd43e3a2edba48ca45294246d224e97615b4f0e1569772ba4a5f3148ccf)
(k 0x374e994a8b0d0a2cde3a9181ccff699934f15b45176dd948648ff6b0b28bd92ad98c3d2b04eca5a6176ff2cd6598ade8e84c61f1d434fb515926788e9f6bb3f50d495bb1b)))
(b 146
(b 175
(b 196
(k 0x29e77aa6839e29d324b359459acb3108d3c976509123881f5421d1c53a14756d66509e4bb0bb2b68e7ea77031d)
(k 0x9ec74b5a9e69c853529e6292290aba53e8a698951e4910fd8aa74ada6e9ea8aa7b270329594648ada9f4750d1bc0a5731))
(b 181
(k 0x13b39afa9efd5153115f9ca2a8489cbc54986c74ff)
(k 0x30d075cd4750d0d276731d4fc25ec94e4b34fe92a1a1b21494274ef959a6a1a7e64a6248a5f15514f53fc0d7213d68e29f150ada7c863a92a5709)))
(b 170
(b 121
(k 0x9ca54274dd9496647531376728915b8493995a869889ccad6b424309de378ff4787b9c43d2ab283795644cadba7e9150fa958fe37ce52f3f4ff4e856984fd26d66d3090c752a44922cb)
(k 0x3e9e4c92cc29eff3bd0f95a4a9fa862c7393bc2b5813cc75534952b84a5e9502429569bfc7b50d0d2955a78a5e76a4a8b48c9c891acd12649fe0ff23324ff0ad319170f7383ebfcb34c52f475a6bb))
(k 0xbb7ec74ed2420ed8da47398ec3c2a684997393252b4fe3a7fa467a8a1a1261a475b3f52b1435d9da7fa1353878c315395a5e91a1f3110f2eea697b748b186649da6e99e2929d5d9171d8dbed15))))
(b 204
(b 99
(b 181
(k 0x18ec3a9bece102cd4ac7a7a8a6ea6e9fa4ef710f6398669a2a3de4f23)
(b 175
(k 0x2736b0c747bdd253c4fd2b424739699f686a52789fa7b9cec3)
(k 0x64afdfa7bcdc274fd27e56bdd25375358a8c9272908f264b0c912cd253b60e789f72b262769767c9a6121455a70743531325453d5866cc8c8aaa67d996949e2918a2d6529474a53c5233edef27)))
(b 85
(b 161
(k 0x70bf50d3a41bb5934d87296564a51d34e47150de8e94b1b0892e8de7894a919570f0e1659fa87a3727)
(b 136
k0
(b 146
(k 0x28f2149d2949454e4f0d049c1e569aa4e035ab60f2b49e8f153d51b)
(b 121
(k 0x8db1ccb0a7ce61e65c1cbf4a4f1056b4d3f4ad314a4cb839e347093c761a8aa0edf09ccacfb6982574363abb0737ccf53cf144a3614244c1d0d46cef23)
(k 0x8788acad392ce0e7dbb51b139449be769ce929e27da36bb)))))
(k 0x4e5c31d23a6f9f291893d64d33851d3f51b23b237bc54f1018f1ba7cc5397b8c92cdc30d18e78c3c1a6bb8aa4a7096632515434dd27cd332e7307)))
(b 182
(k 0x757da7274b0c42672b30bb288fa4a8ed254bb30ce2c9)
(k 0xff59923234a44ad0f94a8e9aa36dd1239c83de46c92ce362d7072b51b0ba378fe56bde1f312128687bb74c943cbb33df627285324ad38436596619c2910c99894a69ace0f27)))))))⟩,
⟨(b 117
(b 85
(b 161
(b 179
(k 0x1593247b0629a8e633e42748f4cce67c92c2455755932292969154a5d94e7b)
(k 0x13753d253c4cf1dc2ed434dd33a4a761ec4ba9b241a516428eee90735090a3b87b5d845dee66d511e4edf29b95b61d574f5371c4ff50cf705))
(b 116
(k 0x46c1d8d6cd1a4f91ec24caa35b54b733c8b10f3da868d9164988b1bd4346c4b24d254e8abc6d1712d4f22d4ec9)
(b 136
(k 0x45cec4654a4ea52459570d04e98e929db24274a18e966cd09bdc4c649871c950f9dc14598ab234934454224d3a0c63d9c70f51d1d2cd4b17)
(k 0x1051578b9167d837c953745e0a66bfc234978194e458292df8bc0d3a8284ec5c275226aa4cab28566e1))))
(b 129
(b 101
(k 0x97119428da8892eb31e44e8bb445667fa5a429c4911ccf905d984c9818e64b92224b27749321273590a2b12cf925d668d)
(k 0x2640ee9d81b852d354634448299207b82a6566bb049c0d1a52a5a8895e828c6508f64b81c54a4e9dca12ed66d9))
(b 195
(b 91
(b 169
(k 0x14f3fcf1069284917b9325795659c951109d8ca228a9febb)
(b 149
(k 0x10a8d505110a3cb63288a2aa127696a228a956bb0adca52d46a760e6ab2649788a8e8ab3c27d1a949764e9aa6495733)
(k 0x42a35d25f2440f7679765f46b24fb07bd2592489d27da22731422f8de1b896d5)))
(b 83
(k 0x294791546d19c69354430d95293ec9105048ce911427f8da4fa5cbb03f18db25da1232491414bb3fccf7b93e73)
(k 0x20a4e9922b21481037938963393a8ba7c49612829fe9704fa14be6a8cf728cf2584cdb24f8ae2e830636c9761b4d9214c933ca10da977b83de92819c674a3474c453e73)))
(b 74
(b 91
(k 0xf72dc2ee3281b25153fc12d1ae93ed11122509d2d512738a4a7fa6621aa0a5aff25b1940d1a24ac96a90f88b942761e489fe244d9274ff8c9d27da2305)
(b 136
(k 0x324c6a52aca1274910e35299225a2e3fd0f72a3421f31465253da4e7c84e922abcc52d445c705)
(k 0x2344e8973a51540a5a888e945503444daf709196b842740ce8d31b254ebb0abc35171cd1a3a6223dc7b829f6ff)))
(b 63
(b 134
(k 0x4647745c851b5112cc930ab8b9428ab8424e8f24d66398da8a90abb)
(b 169
(k 0x1ac7b3840f69192849a45c68bb651111747846542915e4f6f71fe788a19cb6755d1346d270913dcee4a8b)
(b 176
(k 0x2ce8b1cd2745c1eede0c6551ac7bab94b8b8b333e4e8a8e6e5)
(b 92
(k 0x8b49a453512c73116399eee909f928e6509262589f1cc9d5db247f8e61574993c39a7d220bb13cda338e69f274a71ed9317286a4a7611692c351d40d0fab9763fd0f8b8e13664ee5)
(k 0x6cc5ce92cc8b394bb0e545926c90918c9665d9d22ccd96485bc5c8b3a450966c949cc72d)))))
(b 52
(b 228
(b 91
(k 0x324e955c913ed1110a50976d510d3b9766aa068c850accff4ce22e512f7fa329a9f6889e23257705)
(k 0xa525cb31924e8ee42893b94e317d2e632444152e539aa889cc2665a122773651a45ce988859c25aa83030a85924b94e7f9d24c899154e9324a559859b85227b))
(b 91
(k 0x96adce928294a6681b94fb1ea88a6681a52d50778ca225d9e305)
(k 0xab91e6312c7b9cc25a8523cc935456218961072d39c24a709719c8f31896e303752886338e655d2e6b3e43656687a0674992325767b)))
(b 169
(k 0x1c615a4c6709359922509767b09192a9e788b35d80fe1ec9245428b)
(k 0x2744fa1a74a449722c63444fb2dc0be4f25d16418f648b9429ca138a2e4984fb3c9345c1c5264e8ce3daeca146b24116a164872a2ce13d566d5))))))))
(b 101
(b 112
(b 99
(b 88
(k 0x445493dce146cbb3d4ff25a8d99a2ca86d8dfe9aa2319)
(k 0xbb464466caff42c2ed9e8bd2c6c99e929268c9428d8a123477888715747d4d5772724a499428b9fe8da3238bd4509ee292b59e49192b02c9))
(b 85
(b 124
(k 0x11b679148b45cc544c0f6651e5422c8d62595725)
(k 0x8ca14e92dcf549d1114998a2235bcc45a4ee54944cd2d46cffae9334b4ff2af1146d257a91140d4346d2593c5cbb0ff159f293893c452525cf93b9423d88b8fcf91ecff428444fa6149d76cd))
(b 92
(b 129
(k 0x49c134bb8b9b22b25c3b9766b)
(k 0x1252947d244b708574926488ee5b97cbb04f3d4a693a6ef3088b3c8545a123b976e502baea4e17c2713c93326c631847a166e13c2b214c952cbb192f90e32746ca717))
(b 78
(k 0x5254242a94e9274bb0e58ca925d9e626749285172ee227d0f58b9763582b9392e429f2cd)
(k 0x222679f44d23c72992a12ec24a912e93a2771724c853e4e533cfa5d8bb46d925319272a1a7fa767aa230b08ca14f5324972ecf63248547d118b8a4c95f2cd)))))
(b 116
(k 0x11a7d2dc3e89b2dd173351d509fc851b4ef38c1f48d445ca5b9c6cf066d151a9d3ec0d68e9fc735095d4d5314b4f70db1d41c30a0e7b91b1854581a3b294951ac9)
(b 176
k0
(b 78
k0
(b 114
(b 85
(k 0x127469368bb3c4d1dcf525c0c946ca59e7a9423b92ef71424bb8446a5a4bbfc1e4864d8ca3792e0fb2d5254264926d9)
(b 99
(k 0x469dca122c36a36cf11d3c9ee509b2c9)
(k 0xf91ba448b1cc20679228dac912e368e67aa2e3c8ba1e4916056b22cc51e26d4a5932d0da10c9325cf1489424583a52e989b59e0749b491124671ce52cf24d928d)))
(k 0x1fcab125508314a17b9fd5646926c93a4ff2149133caf))))))
(b 105
(b 116
(b 112
(b 124
(k 0x2263a46a07311c52d5052504bcc25b46926509164d88b18c8f45d272149b3e4e319)
(k 0x4ed111254459ea79f29b25a93a0a7f82acd622e505b1ee327f93688b35031058c81ee0a93a2ea5c64aa818499869e9690ad5))
(b 124
(b 92
(k 0x1170f38d0305b8cd5d3349c43c7f1ec8b1851d3bc4963ac8d1632550de8da1e259ca7787e3f81f92d174f1ee92be49685f42c7f414698c9e6cf)
(k 0x46cf716c3f24c8f1ec1ce5a9da3e4660a77a4e4d9437c9bc338e63f9270e23f8fb1946d3145c77be4c63e49d1cc7f3783fc650f3e4f6a1))
(k 0x3d8e66f0557d8551edaa8b9ca2062a7fa849b1aa94a629aa3a81a3426b254d9de7289b2dc4650aaeb947d034cc5365b8fb05469f6cf)))
(b 112
(b 146
(k 0xb754c45bcd111ec31b943e64a9aa23050a12151649b540fef5a490a8293a7c957170ee82a4a4b88d429569b)
(k 0x137712371741cf91111e99e25c82a2e729173d899de5363d3b90a20a8b9ca4d9dc7b3fbdc1fc772464a509ca3699e4285bc64e926ce5504f57f8528e25d1b4494e22a94a8d1423fa167d2ae228b))
(b 110
k0
(b 176
k0
(b 122
(k 0x18c7b1b4f949c26af570a4a949f64a88bc15fe9d05b16992a668b255eec9)
(k 0x1fe2e4d992136c933d293681a5928d25ca145826ceef52149722ca17089722d0526c16c7a6792e31a0a2150545a35feb749495))))))
(b 116
(k 0x6f3bc7f1f5031b4ff2648509d378e64c91a369fe42837bfcd955c7b1fc3fe16ab93ce5119918c633a9e3fc6d669b)
(k 0x5b50b64318eea1a5e709269746caf08ba6e324652713c1591e8d9ca279dc4ecde091ab9ed3b49cee7281d9f46350a5db2b3))))),
(b 161
(b 188
(b 116
(b 124
(k 0x44a9c5e8fe4a92e0ce5949d1f3cc7b24f073f54e8d20446a663a916ad8f64b8ce9b)
(k 0x524a345cf322c53845cd2ae9fc8b5e9ae71a3e4bb3cc3051bcd5b4da86559c68fb742a4972f4fe0a340916dd25d360e6aeaf49b25d1f1dca73cd1ae9))
(b 130
(k 0xb729443cb28d1c49ea3e93a2ab2a04993045b9925a8811b4b53054a103154351aaed845a93260c9412d1ea94a329cfe548e20da29bf51f20c7ea3e770e952b5d1a95)
(b 165
(b 124
(k 0x2d45b14cab4a94e7f2f42acb69f25c27c313c8da3fa6ca9)
(k 0x254c30955aa92a318226d4951a76619b40f389495468f986f521e6196a4da3e12b2d2a49b51ba48685aa9479235d28fa4a495eaaea0e524531ec9b28c255c63d8d292ad40d2c1408da83a362a91))
(b 186
(k 0x2d51f57426e6687b741e582a4a760a2e32a5170da9d96a559a5231511730d564caba13e9b2f522f512a4693e16b3b4cd368fa2ec9)
(b 179
(k 0x7f136748e6a2abaa583be249f6e89f2f5eaa303ba946932cfe51a961fa3e5a94e1b4814f85aa5a69574f55ea442acfe4f9365396ac9)
(k 0x22aa526cf31b45a9929504aba52e1369547d224548b1c651a6d27999ea77))))))
(b 180
(b 116
(k 0x20b690a15e93e1fc494b68d5392e13e671fc814db24a307f4c9428f91a4b91225b3713d2747d070ce3dab68fd754b25d36b3)
(b 186
(k 0x15d67a845aed216dea38aa283a4426eba0fe9b82a4e22d6b5eaccc50ab2857a4f87f539867182da7c7120536c9)
(b 86
(k 0x117454558bd5092e5ab245097a5a94e5d545528f2cf)
(k 0x1673b30c7133cc924e61dacc505965aa15d5221e48b2951764826d3ef109f4d916a123e4d9dd661932d1671f2d5056791424517649463b89b52cbd5056661a2a47d051c42cd069da359e59))))
(b 160
(b 186
(k 0x14e5ec157908113fb48fa7930ee2ab09f3c902469523498a5390522cc350b2422d1a5985ea35224c92e3e84893365286ba0fe4fa44a32cc6d57497314f349)
(k 0x11f08f9e549a2abb1729e3169f09fd64c92ccda48bf62e61a4e5243f5491df126d504ab8fcb53d050d25c634865c5ca18f97a47d3325ca30a33cb126d30dfb15))
(b 168
(b 124
(k 0x5a9fa9527ca12a414b333fb5c3692e5d9520e2bb16cfd49d1a50a9c1fd4e40942459524faf4245e24a8f23f9028b84fbc45062a96bf4812d85148a575081b693314ed27474474db2d22e8fd15769b)
(k 0x5251f24e47d774528a5db3d691418fa2e26c6d586669fa4edd06d91af2524cf5dad24aa1b2d1464694208da496481255222a99e12a34a3ea7d64254a3acb12fd33cda25cb733d7715))
(b 124
(k 0x4d93e539965ec5c4f922548d20e2a71a4a94a9025e89b250958a93661a840b7154692e71952388468fea722cb327d7a0bd3891b1d284810893f8ce36c5536bb)
(k 0x774d8ea48a2a3cc941e64a6040ee813f8d3155955d5150d41d2d489e20ee4dc945b59a34292f196893c95d222e17b25348ff598a9b4a10a3469166193e448aea6c9728566bb))))))
(b 121
(b 186
(b 99
(k 0x1454c4a12cc2ce6327131465225597650c5449ce29da7e1f4bb2053f0f2ab47e5259b743a8fe1fe762f93e7e9020e2b35d94283850cc5962049132cfd27cab20e7994b242663e286766593b94a32f5)
(b 85
(k 0x29dba3e8f23b8ca911c653a54c5064cc49941accbb034b258a329ba798f2ab)
(k 0x94aac9da625493e5d9ba9496671034a45520a95391665b25424997674932518da46566d5045a55924899e8a9ba509667a9e61ea9f28dc6b5)))
(b 99
k0
(b 201
(b 85
(k 0x1c6a924cb52ec1c7157e93e95051419524c902648da2a5763d92a62a9c74a2a5d9f68c9e2ab)
(b 113
(k 0x13eab24c4548aa1041c5533949f64991695)
(k 0x8ca04a332cb32ac64851676c919ebb1de0627c225c654a4e5da9e5273839d3e41a84a91425d922a78c9c40614a912fd54926464791cc5f2ccfd50946d5)))
(k 0x2edd32904ab8cdd24464aa652509762cc499124893e599072d8c9c41fa95244893d4cb5483baa4f91cc9322d4251b544a5fa0befd3d856276a13f5c679916b5))))
(b 116
(b 191
(b 112
(k 0x20b1d5155d49c4589f90c591c5274684992ebd6aa3f19)
(b 124
(k 0x13b33af443c675e887af44c4e2469bd1616d2ea12262531d465123ea0a4aa7c1a5124a92e3d8da2a88c9a4671b51d184715048a9d28eca51aa7)
(k 0x98a34368a30f5691b4894baa2a0ba41476946a0aa88da38982dd11a6097a4c5167da0a14e8d2f5055191d4c48d4a55147d194b52ecf)))
(b 201
(b 112
(k 0x8ea34714ed2d12650b554907f3b9aa1d48d2244c9c57a8fc0c5ea0a45a3e2c93e4c9120aabd1bc9f22c4f49d1a116bd19c772a4e20b26126471224ff19)
(b 124
(b 105
(k 0xded513c5b1b46727c0da3b339263086e2f88192f5719cb6548e23da341ed1a5e89e4f9527f)
(k 0x3f8ce388fa8d2543f86d35c950a6338b62f8fe8946a7ce30613d9262d93e16ce705d2727cf317d16a1))
(b 130
(k 0x77518ea4c8fb05224952a48b0977193e988da5e90245952c10996e8892657a7e9ae79a3e7f0a334836c556e93ae20c17ec544a89ae94c5699495d1f4552de328d)
(k 0x655194e3ba347d224ab22c1fd7a0d539af47f2dc7729c9594a0638d27129518daa8a3ea0a064d29d5d4bba47192e29cfe8f8aa389821e6e9464a13ec7130516dd))))
(b 112
(k 0x4db252725d2d5255d03fd74774c8ea3e9051dc9b27c9750827af49f11a4589e9b1f4e319)
(b 124
(k 0x7f1a45b33c971b54e8d1c48124c8b0de388fe458989b43b05e3f8e24f07146a2d029b11a9f08d53898a052e4d93e3989db5cf347d3349d0f08db5af438a6d16a1)
(k 0x26c1b52e409f64a932e95051928432c7fab850c652e2849b1a5494593edd4c52d1058c9d2ae8fa4ba824d662205051b5f6cf)))))
(b 124
(b 99
(k 0x2459e2f2841e522598a9509150708d2c8ca3aa0e5592a235073c8da4096c468b23c92a8a8fa4095729)
(k 0x359e4751f49529c254f248839d2a79244a72dad4a9026aacf22c86ea9d22409fc164a1988bd3d4a12a482aaf198988ca4d8a83874b9d614640d5227a8828ca9cb6122a72f4fd456528d))
(b 112
(k 0x4dc14971b41373b82ad24ba344c8fa469d29a9220f23a974a91b4990770e98a8d1f692f541ca4a4e4887ac5eba83a6a4b8314facd2f4e326e0b19)
(b 94
(b 160
(k 0x13660a32650a1aa9f68c8fe5d0ca6d045508fe5a9f41dc5e2770519f4dad6ada9f492b7192d97a898fa1360b2f47735c8b4de528d)
(k 0x9b05a63151f41941efb12d8c88aca51916507469f76929283a6232d4422a8d26e6214946c56524ba0e6d))
(k 0x95150ab12942dd4b4235425198a2acf24cbd44c9ba22e45aac997aa5a8a9b44c84aa891a9492a20abd254dacf)))))))⟩⟩,
⟨⟨(b 164
(b 160
(b 177
(k 0x65a3c8b294a32ac4bd0e25a7e52922a927c932dc78a6661a9a50a7292989204fd2845768f3949546bf)
(b 171
(k 0x2a5f3533f49fca494c8d6b435194ac16b21b0a7294946a697b33050cbe9e5aa46a388124426d6a54986a128eafa2b0325)
(k 0xcb0a9639264b93e5294e5ba666ecbca318e048d658ea92ae5ea2a4a99c644ee4a9ca6a9bbf54748c0b25ea8c939184cc8d213f4a114291993255fc1529)))
(b 142
(b 175
(b 113
(k 0x21c9319c912547910cc322c5162e51646a69fa9b89d2549131cfd4dca19d9ec4d9864592616522838f28928c9590e839224da5c13d34a2e2e4b92251942a5)
(k 0x89439265d94251b1c14a91c5cbb3d899c8d3b26cbb53d5f5ac4ce8ab7c5c9749af4a7))
(b 179
(k 0x5fc8d3715e3f824d2ac91f4732846d1fc6396a9da2ce53f036a9a935e8832949310d6a1229b2957f33152073a9a4d3f4bd7a136a5284915f98e2949516c8b2456b21)
(b 193
(k 0x12942c489264e946b508348b2cc313955942122ab2249b1654d204b5286164c976bf)
(b 169
(k 0x224a542c28e8a28d7663afc97)
(k 0x146bf4254f11d6194689bf4c7109509965a90a9798e25eb5294a10912856a2957f4f152c7216162c285a769fa6eb530dfb2104eb1d2b86976848bb28cc78e82458e62976a98ca26f9)))))
(b 124
(b 119
(b 104
(k 0x27ebac5c0fe3f898339dc6f26c931fc979ce1626d5d14d2cdd4958bccc2859628a528981e653617ea468283f936433f53d2462f21)
(k 0x126952ed052f4812448693648885ca417663a2c5d5d44a9c1fa8932e6682890a253d2444a8da3c9024dd162eab20a09199c870544c6fa293699a16245134e596619faa1))
(b 113
(b 175
(k 0x48a9449b149d048a962e49a725dcc51d0bb4e65e970957e9264ba6e2c9e43d9124098e0819ea2c7926c5b8b92e204891857745)
(k 0x4fc8327a4daa6930a7a5d2641a4a31c93999770b23a6393649a1692818e7f53094a5e3b2f4de42fd0952d84a94a48a0c9b998831269f9e4470f54f3145b22e4317))
(b 125
(k 0x45e669ca4c9992a4292ebb22e5088ebe51710b50a2f2144c7f24526b720cc310650848e728f8ba9e2bb1744d513e48bc852946526ab)
(k 0x1374492ea112650adc9130c9b294ab29c13d5298a91c5cbb878de2de99cbc39a4613e765d9370f51d0503ca84a53d91229a8e2eaa55150d99c5d26bd))))
(b 184
(b 94
(b 125
(k 0x97ad4ab18416b1741d2c10d3f54a1442d2697a129712585a5e918a1dfd3353d2f8ba6a73)
(b 202
(k 0x14f24d252045125ca90a543b1c1ed7e63b2a5ac5c2a4e69da461135d8ba7e979f2f1)
(k 0x22f814145131c28a145496ab8ab2afa5c45d7a5a81ee2ebd304b552885a7eb531d054bd4c2babf31cb58ba26c0a1e125afafd178292f37)))
(b 100
(k 0x21cc328c0e69352a5e9b912bd25ca70f1a2839a84272b0d3f02c5448f14b94649845d825931cbaa154b25d4aa913b4bcf69faa651a6ea588bc3c1e5fa5094634ce54b4494a152fd43ca124d2eb5)
(k 0x136fd196a11cc449e252894ce4f94168e5750591a8c8b16e8595260828d3f7ed4c3f4869fa1287cbd6a9745c54a6e918a952a2e24cc36598a85)))
(b 100
(b 202
(k 0x399870f44c9f4150b10f4bd0e49b1c127534be720bb44a9a30d7421e5e4dce4a525e1eb524a1766f3c497294937ca46a901cc6ea92f672829365294e2732f0879c9130f4fca552d6b17)
(k 0xb58b94639a0b370fd5b56a8b9262d45f1cd8b2908bad4a99898621eb545cbd2a58b0d))
k0)))))
(b 158
(b 160
(b 174
(k 0x2b27d2948d2321f48d1b53bacaba8daa2a2a4a910a96391a4d96a9d044d353a0e34d8ca4a5f8fd26d5d23ca327c933bd1f2fcb746e72b3)
(k 0x4fcbf4ed4f46c4ec8d4749d1f819f3212dc485194957e6596f13))
(b 184
(b 100
(k 0x5a9524ba6c7b245370a94d8f71b1b40c78daa4e622e735e90a59a4e5aa9413943acd8e28d1f4bd6a13944ced2342c97495530d)
(b 196
(k 0x16e9733cab1b4bf0fd8ba360854993f3b4be1ab3)
(b 108
(k 0x5fcdd133e4cb46c2ff02ae9670b41c15c95858da97)
(k 0x28a9129497065add5929d226d0f4b312e152bf2d56925cb74886d5990a7d0acad4bd4c522679864490a62825e9a8bb4aa8a7631115274956719))))
(b 196
(b 174
(k 0x23552b7046c9f3f5493eafaa620c932d65e3682267ea922c9f26c831b62e0da469131728c934c51f5facc9d986579361132f26d525e9aa112c729caf3549b2f62e9d)
(k 0x54acd354497f032dcd53e507))
(k 0x40c295528ba06b4ab25da92929aa9d2fd414648510d4e97628b1b4b4bb81a8214d86d74a525d274b632b32325ba2e81a367e84e966a92f49b28ca730c6d254cb2de1acf))))
(b 160
k0
(b 165
(b 179
(b 113
(k 0x121418dc8f25263936671849310f4d9de529269d16c32503448388fa44ce61a92acca9a6ea4a0691)
(k 0x4854a9315e59a424361e3992152a1d290b38694a48852acd2931c7b90aa45280fea58598e50c8592093c2d4b2148a1a0939cc35214dd66bf))
(b 173
(k 0x43accb7043e533316d4f4bd9248966b50aec35924896640e5a3662abf2a4302598f2bf2d4c5214dd5284331ca925c732cebfa9849ceca95249b127acafe1a1534f2bb2f63cc549c64afe5321)
(k 0x224674aad4a725c85454272b54bd1b49e1a16e9daa412f2997aae84946b530e4282893a5f214557f07)))
(b 119
k0
(b 163
(b 173
(k 0x131649665da5c99274af053657214392e8ea0e21e32a526a14f39c856f4754a9b959525190974394a5b98b2f869aaa9097c552d5ba3255826d92b72ac192415ba4e4257976cb)
(k 0x42b2c9f2a4a312b3565e4484bd52a3a77213754a09d549233b37490abaa0a929c9872f8693928f2130d3547d0d294dd65a0b07))
(b 179
(b 174
(k 0xa50c939abe9f8c6bd22c8f2bcb721c2767e94849acc39926d94a42156f39316de8aaa51f27c2ba918c916a5a82ac8fa94a2a9c89ca253a04352a0cbfa4d92b5)
(k 0x909ec8b14a8ea3294aa515052a0c936496645a2ab523290a7307))
(k 0x16664a1b234251543d2f049a44a32149d5e98a5a84ba4cbb1b485454915b89ca8ca92ec4ad2e5dad5aa4e5410a8a74dd91a769cb1e1b07)))))))),
(b 77
(b 165
(b 103
(k 0x2a294a662a6634f4ab9ba0a0bdc5656828be8f1109bc862282c4c2ed423e9114a8ee94c7425291609d301)
(b 97
(k 0xc736cac952247753ce70a7b8d27859f22998c7c9c705090a5552508598ec53244ff7ca4e5c9821b2712358f3b)
(b 112
(k 0x1ce3592693a847b2e4a52a48d11d498e231a264692f51d334f56744d3788a0293a24c7)
(k 0x4499250aa4932948d3646d2ac11ae349cd5498808e223a544454a7098ce754a4418d4a06d55b8d228e90243926b9))))
(b 189
(b 147
(k 0x1eb193551d4151505666ea32a4b9285e608d168c6a32a4b97a92f1109748992678da94a0b0b)
(b 123
(k 0x81a352eb33d4ff2ec18e22468f64ba8437622a3088a449738982a9)
(b 153
(k 0x3fdba8b25c1117fb75164ba84f9474c51f24392e2d71159d473e4df42d16b310b4a9ba59864a55292ad191ad22a9)
(k 0xabaa4df29ecb9beb928c91a76f910394aae7aa4e708f69b848aa48b5c88d3c4f54bcff35505519ac13b90be5474de0a6aa2a7a9fe948abacc22d5347285974dd2919c89a8e22f3))))
(b 197
(b 153
(b 107
(k 0x7fa5cf53ccb33e43252a3e95691)
(k 0x10b1231141d1d3d5211f549464c9083b750b44516ab2ec1aa7b2ed2e648d620b1941d673e4f54e4f322683c8516a10f33e526489424bace9b8d604d82926471ac770246428c91e0aab23516b3))
(b 123
(k 0xa9294b3234871dc38a0e819f297)
(b 147
(k 0x87679e4ab2022230555a16444f341cf53e552911292a48724e16999f2b9)
(k 0xf542cdf55ca94dc22552b904be0eae29aee999166f95f7c9dc235264892a2224744cf9549824454f1dd4212946c1c45a8e48c4556f3))))
(b 173
(b 153
(k 0x60a94a11424884645ea12ad174755c2548b909d27aa92444634c54948966a9)
(k 0x1573ba5ca5304a91825ca027c8892aca1236ae49ca9284b92acd52cc245535735c4c25a894899250883a4d4a0bea5254a1354bb4152ee3))
(b 177
(k 0xacb91ec39e2226ee7829e660a2c6a810cd695488ce5991660aa45591a1c7014de0a2adaa123a79ac7740582a3)
(k 0x51c050712d809730531d110f13860a93a527f8b3284c588bcc405564386b10182a3a8b48d424a89144552e7))))))
(b 97
(b 165
(b 123
(k 0x42c1b6569f94244c450541cbb10b46c9cc512188a565289ecbd2b50e0b1d0e2509051c507294e1599533b)
(b 147
(k 0x28cf7304f549d254e4d5415074844a582a491a8aa4e6ac2c2ccc1254a19b9215965e3ba16484a34dd6b57c7b0a50edbd2f596562cc3f17c7718e7f11)
(b 81
(k 0x1012a616c1234d54451d3dc7b3e43054f858f629c9d0512990a7e7f93f0715295231d3cff1ed72475f229a4f3b)
(k 0x26f1d4a50742cf94042563a88a023b090967679db2e8e84858a59cedf21535ca27113dc30547013e439d72408c61d9f33b9b97d271378e9f24452a80a766a8e25da4e23af949cd5445424698253))))
(b 173
(b 123
(k 0xb302d9968a448a6294ee112a2accc52a86d2847d4647723c145f0755156650aa652a52710da5494a5b893d14a9294b73ba3429502294f54a4ee45976c1)
(b 147
(k 0x16711515214a531242952945fe32a152490a926a91ab722294929909d24c4b74852936976c1)
(k 0x27aa2a9e9fe5ccbafef91117ac9c60a22949aa46a4f571aa469821d831b044688e9555c909ea235fe599dcbb548a61eb2b4fd0559d4f12d889ea90b0572e7)))
(b 189
(b 123
(k 0xbe8ea32389fef743d2313b81898acca57f9527a898a8cb324e1f99e2fa627fa95ef11)
(k 0x3e49d9e2829f291a3a22d052e45cbfca188b9d533dd2723288a0a16e21c5417d8244ade509671149cf9465eee3))
(k 0x1bef90a6459f2b39723a5230b98cc050716983be4bee72a41c465879f2071b08eeb32840eea662d3e0a071879f2b32dcbec7))))
(b 81
(b 165
(b 115
(k 0x7924c9528d132dcc12ac8e912249fe59946a924488956839ea5494659b8c2ae224a9465496701)
(k 0xa5234c140499184b72acd91b413b88aadc693a44499aa216f5384a59da021ece324ca9384a540622b30a960843c4547719ee7ca0aa3))
(b 173
(b 153
(k 0x11759a1ccf2943fe028ea2e6ea2d57094c054a4992ab904a9c572649eaab888a2566a9)
(k 0x234a99d982a50ab9ad274690e23552304893d5114a50153d16404892cc932452d2acd55cc4c284a944849ae49528602234792cd113645b1b4910713267660ae54ae3))
(b 189
(b 53
(k 0x1112362eab96f13414c73e4f722e9d9ee639c29382ae1f79ced1328e22b308bbd54697a76a2972829f2e31ea1eaa38ba526f9ce7f8185eaa339c22d12b333e22a9)
(k 0xb90cc3cd16ab91748df2314b35cc4cc7018deaa38898246b8c11788acd579da4e639f27b9722e4b37188d384ff295524f))
(b 197
(b 61
(k 0x8bbd4f922259c050531ca511aa29c2949aa7a859b84913d4a188bcc22e0a1565ca46027a9e67c99e64a3a6282228b82a03471d2889167aa03172e566e7)
(k 0xf945ce7284c71925c8234b68722d66f34042cd26e3))
(k 0x1e6c539c5dd16ab9731338d01)))))
(b 165
(b 147
(k 0x94c2cd51ed373d428cab9b92a5c848a84ab2e5ea13717a8ccf1e42ae7a9a976b32451311)
(k 0x9303f9b9c27392648c448d08897d4f4c956c528ca904e5131139c932a566648222b331a24e75092b1d1393d5f25c81facc8d28e6f13))
(b 189
(b 147
(k 0x8caa6f925af54a4f32170509ca8c6d2cdee142b32452179862a8ca1244ab7aa0b11)
(k 0x8998accdd06b509e65cd3c222a16e83d93d3742d4722cf931d673b11639cb34dcd6298f6799467c9720e74de22b31eca3044ace22b93e4bf1311a888913584aa44c92cdce2258ea9))
(b 173
(k 0x8b2e4b302f44b1c2cc9d9522f1665f44d12e3064c5d42a798a5c93b415112e566324b322d52e7)
(k 0x88cdcf345ce704a62ef32e537889ab13055bd5c6a78a6598a1639074744462e3da46b33e4c52e5ce222dd38cc7254b72ac4de2213d4ca25e62258e498285e630a3311234f973accbf3b)))))))⟩,
⟨(b 154
(b 116
(b 125
(k 0x2fd0342c9b24c4fd2e1365b5c90a9399e99c247345d1b155524734d84dce5865a8492648921572f3)
(b 181
(k 0x13f02354659af4f64fc0c8731cb947d2f0be5498e8bbcd0b)
(b 188
(k 0x87e04cf30c2f51b3949cb906d9cb02939165cbccdd)
(k 0x17a7321c671b44d60ab32149fa5e4bd0f8591e50d0b48c9f4ad2f47c28d6b09a9a5c5f972519524b85ca5e1620ac7478bf3cd052ad3e0a325d7f052a52343d7b37))))
(b 121
(k 0xfac754cfd0f3ed132ad2b4950d47c1972f3baa667c244ae4a6589caad9e4485ccbd8ef3)
(b 101
(b 130
(k 0x44a35031329daf5174e4d746ca94a5092accb)
(k 0x3ea6d031348d42c9711a9cc248582f69236aa30586885cbcf365a6e94c9417b272352d46d214a4b548a724b4b5485392aca92bcc135d1b08a9b6b27da7294af54621b034151b2ad6717))
(b 91
(k 0x18e8dae4a72a5033ed05424d72f450caf3d94a55966539528dc5c524fb6392e4da52559530b21682a66b094a9490d4a62eb512f45d5e5c9368d9265e96a5494145d3324e12cb)
(k 0x90a95232d4972e41732524d22cb33c9d851a35292acfe859ae45d2924d6a4ad295ca36952ccc7)))))
(b 159
(b 178
(b 125
(k 0x8babca92d4ab2e54131ccf1253e855a4535504bf495423699ec3)
(k 0x14a8b9b254a46c708ba7c7f9b9374897227c5ae2e95a8d692e65267afc1fb292e52a12b3eca4ab48ad42ad1b1b66e0d2b5655413f5a60b563a442456aa3bf652c3))
(b 130
(k 0x23645a346d08daed5236a1ac324c2947782986a89762770d9ca42bf139255215597e0c68da725251b4e50a9b5d94acb)
(b 136
(k 0x2731b29ca52450d4a44fa5286a3618f391456f4a50d54b0c226364a5260a69b4f95646d52b90b38694a90a524ac9f2949193a2e22e59c34bb10d59a249f1e672bf)
(b 184
(b 121
(k 0xb52e4bf27c2a49f97a465097ea39e52704396afd31d72911398da4685139549724c96a48956cb)
(k 0xa528c82ad4c5304a72a4c722c852769ba1a558ee8dacc25ea5959fa3ba1a2d48696a54a6e8b9d97e0f2f165a528d8b0a249b57cd346ccb4a53eb9))
(b 112
(b 196
(k 0x43b1ca923c34e76b511e2e48946d0e6a9365fa6e284714dc184fa895aaec47a0e5d97e031855127d54b0c1b572508f20c8c23d8f12ac932bc772161a9f)
(k 0x9f5cc6c9348cab2fd052d42256a3d9524f854a7d238d97ebb))
k0)))))
(b 164
(b 142
(b 179
(k 0x9bc3d3948416b3d6da4e82a1e90a444fe6e9ea422f67299a1aa3)
(b 193
(k 0x12f4abf50e84ae4a30c68790e97a165dad4bd14abf089a4d72858a15f8e6cb)
(k 0x43e9ab5186bf2f487a6e8592e69a1a65b1c89a4e69a169b92e5188596a9734e0a42cb54c53d21d3787aec8ea6a82a7aa8a769f855d7353434b59c854d4d0b314c730c54e1e97ad642fd)))
(b 184
(b 94
(k 0x144973c5254d4556da8b9e2aca4a5098e61d4c14325b0a56559179e88bcf6db370acd4d375564a9ea6ab6b2c28f2542d728b98ed3)
(b 82
(k 0x196b9d2d35794e5695b55545c1fa8bd7e7ab4917aacdc29a955a97a4fa2e6b87ea7d0b5c99661d4c8b90a619964584bdfab532cbf4ba4e13d78c2d0525ea9a7efd50d7361)
(k 0x13eb931cc5304c309f5c946639ae5ea468bcdc8e942cb)))
k0))
(b 165
(b 119
(b 178
(k 0x95a7e8ba941f539448da5c94a284bd4f69227c912248d294a155cdc1b465559824492a0db34a8d1a149a3a8d2110290c5d3b5a4f227e650f6c32351720426f3536a7d2329)
(b 196
(k 0x13757d1707994b648d2850d25c0f6b244860a8c97468f250b3c2a535485122247d4866e4fa9213f4d91a712ac45d2f18cc3b9a261ab3)
(b 184
(k 0x2e459a7e2672f5cb0239a0a6d12b5666e4ba92869f5171178298659a1a26ed95caac1129f4ba7e09f979e4915ca2f29)
(b 190
(k 0x13745c4aca50d0918b9666a8f211a911e6525ddbc51922166db254d92eca39ba1b0510d619b2132912ac95368be5dae418d766aa524a82cea6bb9f859b565e97)
(k 0x2ed476f2cc86a6e94b641b64a25655cdd1d6c89f52451e3b6909f9baed9f05)))))
(b 179
(b 113
(k 0x2942554a9c8faa34b4610c2449a6909ba52acc90894a562a6da1e6c9ba91)
(k 0x8694ab311b43cf64f82deb33db654a6a846926aca52d90e69f4552213f1543d2d4fd1b26d392ed46bd00c73f82a7287598e6292db1b48148946c7))
(b 169
(k 0x25a9c9265ed1cc743d3f15fa1a562453b2cd7754e7e9b8489ec2eebe9734e1ea384a9235f534872ed46b5)
(b 134
(k 0x90ad48a845556952047d27d6a698e6912ec8512e5e838aed6ab30a99660a6d39090e39a7e5e41a669fa2ab9)
(b 174
(b 191
(k 0x99d24cf364586929497b64d29acc84566529d859b74b94a50f2d1336e8b7ced592a5665599f39)
(k 0x54d2d4dd214e44e5273b2769996a28d3b2a6735f46c619664890a0c2b32449530c4ee7248b756b3f))
(k 0x6ea8d2ab54bcbd2a4b333c4fd292acb33756a5e912369728d84baa4c713b4756d4a55997ae4a30ab4883ca54814bc9f34d2e12f419e57234dba59ad54b21))))))
(b 184
(k 0x172791761749304a1254b3093acca554d692fd3d85a1e9ba2e7d46c87a1b3912e8da1e93a72a1a2e89a6e564cf3161aab)
(k 0xab85b553f215174e41770f13e54a5a5caa31b6a97e4494a4fc978bcd4d5f605635b54d8bce51f44d0b4cc9186acc4e62e9585fc9c10f1b59ce4a55461a5da1ecf)))))),
(b 167
(b 165
(b 188
(k 0x3b8fe51b8c1c54a48976973251d1335c99e3f95643ce95193e790da4f8b6278be488ee9f8bb28d2e8d)
(k 0x246b2a0892a4533a497667947154750f41c26759146488f236d262a8599283a3a1230b25cb91e4a32931d96c0c2933b8aa5aa5859ddcb999859d24d92ac8d33cbb2e67f11))
(b 153
(b 101
(k 0x6eae5193fc416228ca44234792463298a0e99b2488a0e56e328e9feb3)
(k 0x8cd5c4b8ff45c7f92f194a5679d9924f2b68ca169488ca35074450f4dd234b9925f2ae0bba4a5319445073fe96293194455748e766f))
(b 195
(b 101
(k 0x2937b2fae2aeaa68bccc3dcbe5da76f920a88a335b)
(k 0x8d2323d8ce0cf8b9d9723a9bc04751ec4f93c9661797619cf91ed33b987b5ccf911c972ce762f85dc45314644c61e8195d8c8b6b34a44fe3298a2a28e5281aa6649e6b67f))
(b 85
(k 0x8f1799dcc9f1194a69f0b41c456066ca2259a4a8c88cacc7d574c94a4b227ed93e60f3b0b29f8fa1665948e92559922af1148d3f41e535b)
(k 0xb3b78bf3b2e4a325c4a572679254656629236a0b4f4b9930b2321d34f5fd2354d318594683ace8290b445194554919d679d9bcad8f2277194151159a520b7492246d4d52948a2e9f)))))
(b 147
(b 173
(b 97
(k 0x11b492047d25425553290c1679babb29288a468aa4a9ea5a5da0e54d2151662296526d)
(k 0x48572c92cd110b38ca07451fc464b93c8909e4811b5920b66b18d6605ecf514fea5036a96427483b8fea53f59e7b81b576528ff032423c8fefd64a0e06f5c9b52329))
(b 165
(k 0x9fd4cf712f1d5bd3309183a67293d4a312957f323d8d6b28f59daeead8970b34b8fe3c86e7b2e4910ae7e0f55c946871dc7f2966711)
(b 189
(k 0x94c54b328d211293f972488def525c3f9665294656d3328e2af71ef051ee8e9e27aa76a9a0af9)
(k 0xf741d0513d5b1298b9f2829053e646267153d52740cf9416b6839fc52a0ea9a2a81a0a2462e9f1297987f828bea2a6607f52ccdee22e795cc63324b9294f37a881a95153d5f33b))))
(b 142
(b 173
(k 0x324bb4646d4a440c89378ee3fa221726f19c8b1fca93e54a14a7d4a4b94c5193e44c5febb4bcacab825eaf058c95237a568ea5aa0a528881bcb9296532b0695dcc5fee7)
(b 189
(k 0x4dd0f1532a4f33fcfe43a531739c9741426e6f82a528b8bb43d5f45dfe93aa7110a581a2a2fa22339225190e0db15204ff415252b651c452ef7)
(b 197
(k 0x1110a5829be4b93e21f5b7b8de7ccdd4f1398e852ca60e82a42f31118ca6e90a3a799f21072d93cf90a583a0a9f8ba52e7)
(k 0x26e6f12e79a4e63a9e82825def3749eb67f1273dde67c9ce252f32a5378ba0a9f))))
(b 112
(b 197
(b 165
(k 0x1da83c2d2b49505384ff43c294c91f6168392e9b9ce55a7321161909b27696b4d6731d0c7a99c28787acceee4752b29497b79ce4e55b366ce1ff2b4866f11)
(b 61
(k 0x5d85a5cf73848283c9eca54fd0b818e114cc742dfe0870fc2d2337d5b7acac242a53fd113d98e7abcc7f8ff24d11859e6bb88899f57828294ef0724d0b3d62ee7)
(b 204
(b 77
(k 0x87a22f342d673e4415c3373d46fa167ccac1ee0a859f2e7)
(k 0x1dce711c87020a362285a0e3b9263a94a3886d174754b97c1b5e62f94a246859f25b45dce9f02d449223892e0f6891c4511f51113e7941c720e3371e4f33d4592e926224711dd4a7f))
(b 217
(k 0xb3a5ce70ff1de2e8ea1e85a0e8c836a245d1d52e5f1f222e8896dce9f0a2d9cc785a0e91a3a87a329ba0a20e88c951d465ce6f)
(b 77
(k 0x73c1d053fd2b3b5033d5371cf19)
(k 0x3bcac2f088bccf941d1959d0e95a167388d1b45d1d52e5f08896dce7aa0636a4e8ca7c368f238836a24791c47d27c723a8a216e2c91c971dd193d4ba16c77529267f))))))
(b 187
(k 0x3c61ea5a22839bd5b0f387a061e30f3e65683879c45193d4f940eb68b9fc7ca7c9594a3b8a4a94c73f83a9b48b2ec6313d2e4fc2c29aa5859aafd)
(b 182
(k 0x149879f35348d4f4141f2e7a0a9e9f0f99b8de8289e4fd2c5152e73c2c5f5f2a7a162fac6216f9414f33788cbe50542ced4bcac4e52ba9a96a7a66243111bcd59ba0afd)
(b 173
(k 0x39e7e971bd4f14f81976929db4935511)
(k 0x22337137889377b9c28384491ce12a497919fce7039e93075ad0591a1e6f45c2b67b96e6e15b91c1d11415ce9f088a1e7f548f13dd1154d2e223233c55f54cdf2b)))))
(b 107
(b 97
(k 0x529dcbb39d0f0f14c61e7b827bddf211a773fcbb3d49185cac12a799396e5d922fd)
(k 0x1fa37a959e7921c9f3643d9b27094a1dcab2ed927a9fce70ae73a7613b83a1ef34aca4b9cde7e8865147b27c0ce7d2cb8470cc4fe91))
(b 102
(k 0x7922c4ad12458f27ea6ec90671dc9f3f5921257aa7d0b444465c285a226f41d2213c7933d2f27)
(k 0x7f7bcdd0f414e70e767a9f0b05b94a79204895a4da678fa8c85ca0576949da46cac2e4794a9763a8fa4491a938909e4714b4e933d4afd)))))))⟩⟩⟩,
⟨⟨⟨(b 180
(b 112
(b 141
(k 0x4fd527724c8b51d4b54d054dc07f268ee61b7a8e2660a5293628e9b6e93d47c1233d278c365506bb17)
(b 81
(k 0x73ced1f08b5e92e7127ce5334f92de73a8e9faba8f91f8b9f28d2a450e2e91a7e7ca8e8f85be2f1347e76729fc91a3e47e7683a8e9f9ca9b)
(k 0x9b24c415ae8fa86739175743d4dd7a8b06b828fe7b9328399a41536548b515d419fc5ea34431c4595ea9b444dd8ba7c3893646a22a0a0e20810a6c6141cfabb)))
(b 94
(b 102
(k 0x55c7b2a51706f82851154695ea3e8b09b9db0c2ff3b3dd9582a22659ca8b9f28f93b4d9dca896ab48fa83851469ea9f)
(b 179
(k 0x11b5d15dd697a0d35d51db63d4ed4b046d749e829416eaca5527c4dd3e9fa5a594bda2a76f5)
(k 0x2bb5736d3b09b4fa76838b2d75076d9021b68d2acd21713cd5ceea3c942a9eaaea0e4b883aac5d1f5ba988695a50727cf52051a93)))
(b 130
(k 0x10279374712a49f03db4aa2549162aa941dc7a4d8fa2a8539547d6ea64156e2a093240ac2acaca4a55d2943db4a345054ab2ad27d81e3e89d9f6a24eccb204bd1e93b574772768b45caaa1)
(b 97
(k 0x141ab9dc8126c9f4943c839e0a4d4596a529f24d84de0a8b26c7741caaa109a4d846add5d41c9b5c4aa8fa62bb)
(b 103
(k 0xa10f4772acdb2342657a4fa220eeab2ecfe8f96a6d8bd469849b936889565aa5a8f9b646846c4ccd26cdb7a9e4504f2529325d8a2aec9b36d1a26ccb1024d8ee4bc6945af50747d4255)
(k 0x26c3fa1a7daac692229d9368fa84a9026d32bb6e8c26293e498f2394fb5752d2d51f50b0ca5))))))
(b 188
(b 130
(b 92
(k 0xd26f39425dce538eee92a5474fd1730a86ae2aead214388de53174af407a951b52e2174f1e4ee4f82545497375169b)
(k 0xb552d3d475cc22f3d4192f1f4dc4bb5c1f56a60b9c305114ca625baf42f5378a8528f47d1b52e4c89747cf221aa747dba9b))
(b 97
(k 0x1574f57324d6750d1f4dc2f4a79da3e6084aa347d1dd372522266a3e53a0e20495575074c536bb)
(b 94
(b 81
(k 0x11fb1ddc32aa552e1a85aba929ea8fd5c88a3f4708d3f93ea58c14457a6e93717)
(k 0x2349f13c6d16a3693edd3d4445e64d99a8f96b1708d1a93622ebd458a7369861e63ca04c31fd564a9a44693620e8d4f8fa5583faf4d74598693))
(b 103
(k 0x22f4f222a58aa8faacb50fecd2cea5a2ea7111a59e6729dc07a6965976458ee3f9ca9b1563b92646b6c469023c8ee6d8a19562a24abaa587b9a4991dc7a286bb435334dcb7a86a5c5d5d309eabd)
(k 0x9b173040c26f3dde6ab08d5d8ee52a6c25525548fa4984da3edd5d85764a793a4612a4dd2ed56c3)))))
(b 164
(b 186
(k 0x50954c50a1b6f027328c6d079b48aa5096a36a5c18291276798996a4d98a50bd40e71f9e46d316ae2ba918ba622caa126cb528e6f05)
(k 0x18148c5d2f24d5133ca585533c26542bb4eca997ac250d3799c4407945c466687a464bd05445763754b414155b66ea76889825aa462f3d0a5204c16792a4890f6654229c9b1d4952857731))
(b 192
(b 116
(k 0x4ba347ab712e17aa326c9746aa2690a36051a4a94288986611054d8aca5d6e4f8e26d2bab3)
(b 92
(k 0x25c3d4450560507105839b4416fab30833b89b1d4a9679ce1eea72550d294cf2dcda0e45159d6452946748da05b5392725082c1d4e7720a34a84a94884da953b3a59f69)
(k 0x512cccf1e4812541c8a2349eea520ab7)))
(b 176
(b 116
(k 0x285514f4ab0da6e9424f5374b51fcc9e64a9a4b312e4684ccf5ba27b05599e67d12d5e92e4c966e9)
(b 108
(k 0x3cca14b5370e989a1a9bccd1f14334865d65373d4762a8fe5096150555565662973727d333cd4347d4717)
(b 92
(k 0x1ee0b2d0deecf036ddd7b1739ef32d47d3b0bd4351339e5aa1a3e26f2d4cd4347e2f59117bcaceb0936a3a7e9da5e739e6b49333d5694566f41)
(k 0x9a4aa950d2445194a6e89959c5c5067654a6e7b89999a3e147334dd4b4ecdb8ba0e7d))))
(k 0x45c574a192a2aa08994cca15051509b9ba268fc5eb27d1157997f54c9b8bad2277054fd3792a341b741416268f9796a64a9692558427e6e899174147e2eab)))))),
(b 129
(b 112
(b 180
(b 88
(k 0xa4c951145c54ec6b8cb4bb434636829ea22beaa2b2a5aff04c936e22cafa78a8e449775d)
(k 0x591d48d1e42788f51e4e7fc5c971ea18bc46e8c24491a4e9fe32f4153d2e7a94757525939dc42d2e23a9713d274491e6a93abb))
(k 0x88a4af55140ef2d889b25ce4aa79f4f1222269e21449710435224b622303495313ba343d4ee8192e44a74ff0512791d4450a4e91a1051d4452e44512bb))
(b 121
(b 168
(k 0x254f27726c61464f51193ea44bb2ba509ea7ea329d)
(k 0xfd88a25251dd4f09695dfa2764a51a2694bd45153a5dc64085a3c44fa10add1e49d3fe327da644488cc2cf90fd22298f62d92a2853a5d892aec9d3ed1942a9c1f4f2309764b5193750d429f71d))
(k 0x23abb2328a87d2bdba3ca061f4b76c932232777fa5cf528a11234c545745620c0cfb5d9327fa74464773e996214af4c93a81a8c1e242c64995ba0691)))
(b 179
(b 112
(b 180
(b 187
(k 0x9117350eb2a0acaf9574596768eb9caeaaea5ade9fad68f28a929b26eb32317535aebb47)
(k 0xa57ca0c489fe3e96e6c9376f07726e5a7f93e47888cb4ff41d2c3f8ee478fadd0f12196e429654b5364483fc9e8f2d4e7529ab5d))
(k 0xa4a94ff2452509b938c2a494a42a5a5bcc409b98a36ba7c8fa6e8e12942ee8a3ba6cd53664f031228d94aaca967fa5a5585651f274b4fa5d9ab11))
(b 100
(k 0x454a2922869ee4d94a71cc507374ff0a5a3a2a71ca449d222d4a7529aa3e9c66ec6498a366e9615c5557f9c6fb0bd6ca368a96a528791cca51c4611f4fb164c12ecafa29bb03)
(b 136
(k 0x44aeca12ac8d2647908532cb522dee71932a51f4428779f4bd2d45a95cff11c774584a4af1539c733fadca4824ef714c9ebd1849b38c991f51a5796e1477fd052556549558f751d27184853763291)
(b 88
(k 0x71c54cf0aeaf59e96c651d22cdd098a9d1d67bec7d)
(b 94
(k 0x2b3153fcfb2ac0c28b5584a81a92989f78105be5aab0696b5571549cdd889453fdf63fd2d49d45376323d)
(k 0x7fa22a504dad47a2d5165d8b63f96e3085da9d193eccb2f4b714a8194e5092a4c8f4e6cf))))))
(b 164
(b 160
(k 0x1fa94c6c30cb27f90b192851326b1113a4c885274793e9160a1718dd5d1e48f1ec5ad1ca746d2325)
(b 166
(k 0x51c4668e94d3c7322d550994da62aa96ecf2844886047a992aa9d39a8e0f299284c50c53ed1d0b25)
(k 0xf13549b25ca51f52517692942731458c8bb8ea068993f26e4a2630329ca51a497214b74744294e05b5a93e069b8db3c5da3a4da1a1fb355544dc747322d2909b67c0e36dd)))
(b 134
(b 160
(k 0x122aca93355153d274245c246916428a14ec5470aba78c652928e5994311)
(b 112
(k 0x93a3a81aed254b5490fa8da5a55c4449d363b9e227e8d23c9b5d92719)
(k 0x2ad193c50352531125b4a62a4a141f5421427d234932ad19489763088ea22bb1f4284ba5dd250b154a4185769481a66292942a738e2a9d)))
(b 174
(b 99
(k 0x1863f8f497374364fa1e91a7fa4e2ea4438e327ba3a968fa8513193a8281a923ea5a52c930b2cf4b4f18cacc619ee4c52759861c9e069d)
(b 79
(k 0x33c2dd0b19514dd565492347ba062e87a085619c53f8ca445e94a94a069d)
(k 0x1ba743d3640b29922632a491a288ba3e8e2b30ae9fe96ace324ea142359e1ff19598b34fc8d5252d3650ab713fa487a3fcb3365034451a2f5032253a12f49d74cf4b51549cf113278cfe3291)))
(b 199
(k 0x19f512163abb52433c8525d77152acff12d4548dac896b855642bd42edb23c83b8f4751fcd91e59f2907a428f24b99e309512154e24ed98e87fa14453649727a4292e773c56719)
(k 0x23576cf4b5152442931da0a329499e59b64555493e9222291a8ca52f5)))))))⟩,
⟨(b 107
(b 134
(b 160
(k 0x4ad0944cb701de5e8cced2751d2b23c9788a4249c9f4444d9bc28aa58c9dc8f85a12b3)
(b 97
k0
(b 159
(k 0xc99492274c3d0946d1528d1106f0e78ea7689c1d454952327d0946e721273eb9ce11ce1fc9f23cfa98ce4ab29622b3)
(k 0x8787a468b977311179d91eababaa88de13f1747636a7a1e89acc0e795a330b1ed3941d92f13a509))))
(b 99
(b 173
(k 0x274818909e47f52a5a949ea73b244d4863785b1bc4f1fd4a0a5a7c0c8933d234652541d21a49fe73acd11)
(b 112
(k 0x8d92e3b93e2567f8b90f41cf345e767b13948de68b89dc860e87a567fb9c2b72741de6445078ba8a70a562228ec6d454adee7a9fe8f)
(k 0x3dc7f33c37a75073fc236971fd1733adcaf11e788f146ca5818a5839cec9)))
(b 176
(k 0x6366243a727f94659aec6c84f98c471238ea3c93a368ea267f5998a7d1357a92e23af373ba413c6f07d3599e7f42c95a62aca922ea323ea3c9759956a5)
(b 85
(b 197
(k 0x599eea541d1b43c9121c3c4f67a87ec93a413970c3d66789ee949ea8dbcce720e272e146cf51eccf2ae8e272b3324e93c5cf1714f1ac77245661ea6c8fcab33d6e5d83ea9ef5294771eaab33d930b)
(b 204
(k 0x1931b3cce116e8ea1e8398af73c527020e6303a99ee2731d4c553515278d98a73c5c27e958fc6b244ab59852b64ab39d6e679760ed3e98b4f2ace34c51d33d930b)
(k 0x4ae26a39ce7fc5cf743c325ee294c949d5385a261eb2b44ce746d2754ced3fe2e74cb4f3)))
(k 0x45cb742cbb31497047bc50b64845d4ab314a7a87e73895c2ce737b26764b9c41ce1fa17174ac97529e64897642c9f33c8b2446703f95a5d6e4ed0b052c2cf39d9dce719c739669f0f652a3d928d)))))
(b 101
(b 112
(b 99
(b 179
(k 0xe7444f938c49e0e7cab2b1a320fa8a41cf904f41b9c5f9d8f571915032720ef3339d0b9383e20c7740d3517e76514f5719c4ff)
(k 0x47d1b40cf912779a428d86f46dcf07276939f23e43e5e73b46d6353d27839c676c8c8391b4ece388a06f73fc286928da6a7a96e514f96a9c61c4e13e48fbd4e346e42739ff0b))
(b 134
(b 160
(k 0x8ba4e8fc45214dd3d53d454251922e0fb39888df13)
(k 0xab4851d08d9ee2e458968ec1c38e36859534dd678893a8bbdc49c5f8ca4a48d0b17d3b44c89c5e42f909da4689a2f074267246d271134ecfa9ba6255ce622f3))
(b 179
(b 85
(k 0x12c77c59ce8dd2511236e3041dcc56359ce3dcec99881d15213d55d9da4e28ca53e4e71eeaf13)
(k 0x6d42ca5444529ea81a233b23d1b01ede73b20cfa0f73b38d211ac9d475135154a710f55b9575153738511899464e9fe3888cadc445063690a71274a3529228d))
(b 159
(k 0x55c127a39fd251ee7691a270746cf73fc48d4a35a4e276e749d1b4dd473dd233ec4509)
(k 0x1031fd093e439cfb0709dbd61689a1247d35839fe7badc24f073dcfe9d90341d1a89b240e27d3dc8f264632ae22e9)))))
(b 122
(k 0x90aac972951728cff3cc9d)
(k 0x1fc8b844a26a11b5928a9fe5190a7193a67aece92447920c97294af04c62e8cbe5073cd42849ee819fe18c97064c0e2e8d3ccd58983ec851b2449713b819366a9b4e92342362e7bbd5c6b7)))
(b 161
(k 0x43a3a6d2ec8f1bcab2bc5292e22e5295c8d3fc334784192d473fcfe111b5c74e913695a369bc142228f466d64ea3695b54ff37acc45d6e889e6c5)
(k 0x18a499bcb73547b082a3c9b355661c65d98b2b4384dacd2b3a51338cd537c8c7f22606dc5a56932ee3d9fc9b5995e62844cfeb723d0f17)))),
(b 112
(b 78
(b 99
(k 0x1be4f19096956226aa06648f49f119475b24152d88a127fcdc2374f3191e37b34207458da225065a7c97eae9ff0b)
(k 0x88952bf224e53547702a99477224f6cd324105122f8fa1cb19458aa358ee4f8f688a9c336226a992232c9232d54447e324d535839533110e585c64aa8f))
(b 90
(k 0x74c444b52e3e95246cd923a829328fc65116698c0fa979f9524ead4bf1355160683a5a8e8cd4251b8c9494d52d0cae94f6229b)
(k 0x1bd366a9dc0ee412bc591ac8f26daa85032ba4d9464aa2926d14485165365fa644f6228ea4a09b749ba4993f1140cf957a5a7fa32232d52149f40ca324cc27d)))
(b 142
(b 99
(b 86
(k 0x24d14a374c9527424fb09ad14ab193fc4d6328e832ba5713cce51a51728d35929ff412549997e92a2a7285a63e9b96ca3749ff11)
(b 98
(k 0x6916c731bc59144250273e8731f586550a4c5d3f88a5279ac284a367f8e37d9b495)
(k 0xda8b3a4444da519f49d119254fa7193a5f8de71088ba52a478e2378da5f87f99c358325b45c8b12e5f8ee379b2490bf88a527f9b4fa69)))
(b 176
(k 0x26677465094f4ff14ee545c132652a85f12d34c24e74a817a8c491945539cfae9073a7d824c902bf)
(k 0x34a54d9054c75825a992349ca1f481154715f8ab2648139c8f0e74ead5d3290c9389024ca2e5fa3f1914e8c9563ba12fb)))
(b 132
(b 154
(k 0x1828e98460a149b13f92a044d6262ae49204a38e9fe8b8ff26c7d154a32ae4afb07a3e834ad52a2c8631857b1acab26d1251827a5553b543d4ec4a91e2a946b50ff24a6d0329)
(k 0x3551919a6a9360aa7d2ad31334a736c54fb09b34a8e10242bec6d26d4e15188d1c9b215293ebfce3))
(b 97
(b 166
(k 0x9b10a4cb344dae230932fb14e7d0fb53a229b99a8f936bf252b4a824c84da04991a4ab1e8654293ae9)
(b 154
(b 157
(k 0x19b4312f66c7d032d4c139d09)
(b 103
(k 0x1f4950fb4a9826105140954990ca6094e3b93685)
(k 0x89c152540c9b5251f5047d11f46e76359c64d88192ad673a872923a8d88db54b526d4394a120653d9a4772548ea247d8891b44d6b40d43226a1becc139d254268a5b)))
(b 124
(k 0x1314ea9c7d19418c491bc8f96d3677a048ca0624aba96a2a237032fe8a7781f70524b1b5720b452d5154b4ef11b4d9b63a89)
(k 0x71c444d9ab1d3bc29e6252505154bf026e96bf889f4206814d956d536c54fb23a08953b54551b43ed028187a2aa6e8a77a744d822e226d72a3a5181a51251a6d7e26c7d2259ad9))))
(b 107
(b 134
(k 0x1518ea6a9ea5a81a8a89324449d2a79468a91e779f28507729cf63a5129d)
(k 0xd311274b51317fa22f34b422622cd36438afc0859ae225aa54ab24cc21a4fb4291e23a5a91c63514854495e4eba43896a4f90a4993a4591ec9))
(b 147
(b 154
(b 176
(k 0x9589c756d1124a936c323a1bc9f32a8cab065478953b94e0f5564ed1b47d362d2a8c75125b)
(k 0x95a2c94a592aa8a7e82c74183458fa270311f978d526eae1329b6196a51a4a1f49b274652ac8911b4da568b29))
(k 0x7dc14858409130b3788e1eb552d144691f4bf09ac44ca98a3a2641a4ee4fa6ca35fb64f308f378ca408fa232851458ca3a8922c95538409bcd930c9516509224510369bd024492a61c6d36c9))
(k 0x2aba4d5214c90f34c62a72a5a8189d3fd9a8c82269ea727d9207b0927453d125591e4cca5d26f)))))))⟩⟩,
⟨⟨(b 167
(b 169
(k 0xb38ca628adec1dc7b17d6674897dad4b4dc58d671947c4c9b048c54bb22507989474ed3788847a8e5b2769128d2d51632e3)
(b 99
(k 0x4744ce3a8c93b8db8d254dcb32529ba628c91b4b553275331b5c6d5094b8d574b525859466f894bf66ee9)
(b 134
(k 0x14b949dd4308cacd1f374c53326247a66e354c8342444e669da7aafaaecba3223a894666ea3aa62771963d4352d574cd537188aa66abaa6a5cd6125f)
(k 0x11310ba9a2289a122ad3b09daae2684aa7114b4bee9))))
(b 173
(b 99
(b 147
(b 184
(k 0x53e36912742d93a0567919c552c916a52ac970ab3249d8d9121677e8be13949a68115652a0e498b244932294554a4f9168a9a057b2ad5925cd346d5f5149dbe71e0eea53e5ae6d)
(k 0x91274dd040c6d5f55d4f226067cb242971f55d2d819a6e9))
(b 132
(k 0x109749245f0e9414beacc7d2d59ce105f5152d565ea76a0a2434f4ed2d7c89dc8545415114b5ff2b)
(b 142
(k 0x4a55351535325192ae74a96b1a331f15952a628887fd7d6755e527ca332b)
(k 0x36c849d47d5714552aae99a0a74a364b96712b6f8c6839774f3e55f356627a870d3c1ea77c39fea2acf1f242fd41482a8a7caa67fcae76b3))))
(b 169
(k 0x9723d673144c54a4798ad713a4c521465123eaa66095647aae23290a968ae3)
(b 134
(b 147
(k 0x6062aa2a447921496ba49d3253109d9492e55a8a69844a2c83204425063b9ae5f1b54b21)
(k 0x1fb214a4f5514d71117a94a8e9671325613a439dc51cee5597e124b91e29ea3a92a0c54b312b5854955737213845594b2d7eb4d31))
(b 154
(k 0x12b58642fd3fc294c72d424959c689c4446d2944828a8971c0ced529ea5588998c772ad2e0714392e5f2ad2d69c7c14a5990a061b9fec1)
(b 124
(k 0x59d06958bea51120e2892045515331a0d4b1f23d2d2a4ab)
(b 189
(k 0x3196669b1c7d224d72acff4b42ce5f90a66ab9fe9683e6765f4b4ee6b9c4314d6718ff245033d4eec1)
(k 0xe3445092acd7020e9f1f438a9bf50935cbe8998c233859d8be84a5a1c65f40cee28ae3475136b9c4358be0bee340ceec1)))))))
(b 143
(b 169
(k 0x46d1d26c70a265587eced36b30eec52262568ec84ff4552d11d4ece5fa8f936d3)
(k 0x11f304ff31cf541c8f354f9090a963e889820b32fc75aafd0a52cc8f2a60628f15474b33752f28cc57ecac9da367fa227c855e3f033d65683895a36dd2cdfa9b))
(b 107
(k 0x11b424fd324a39467f9c27890e4891e7c9932b1079d88dc4d5321c7d4eca524622f311b8e87e9f31d3cce13d4f157e56898799ec2568990be4d746e76d5)
(b 191
(b 120
k0
(b 169
(k 0xe17ec751343870c7493478f655acc1dd664e992c505f5189bb851ea3a268fb4cd7)
(k 0x63c1c931fe959fa11b59c1d9241ce179c7ce94b447cee6b87a9fe8795a6a898acb8cff748d3154b34e4ab077529224c9122732b1dd6352c89599ae55a1de711)))
(k 0xb39f282c4d434ac26767718a63ba8efd1ea449d29595669c7c41e3a89a5260d1f2ae22f308fbe6a688a56a2a527a9a69b)))))),
(b 123
(b 112
(b 169
(b 167
(k 0x14995a4a2932b4f4d71148c50e1e95a96192894acd6276468dcc40c73713c5e0fa5558c79274d92948d2b92b4dc9d1639bb0f3b364d616c773664719)
(b 197
(k 0x1d62735a948738c470cd1b26c9b8d652819cdca52ba2d23036a1d199bade3192346511514f62f8d748c878d864a924ed844c4f631b5c5460e1f8c719529625b)
(b 147
(k 0x193472bc65150d7114940a517c668e2932b88cdca4a32a2ac698ab323)
(k 0x91cdc464e6d34451d15cd72721679cd2d6b55d438ea6e13ad346c91a94c93a435e36448d6529374be478b9896ca1a469786495d452471b35c15cd6a59889b95d2318da763))))
(b 159
(k 0x4c4ff41c8a9b2989e2839ae929fe8d10f46d159c887a251b48d6598a6c48d2b52d275296322d27698b7cf52b49d3b15f8e8d79d9c693d263711)
(k 0x10f2351b21c93a4a98a3a41e46247014ed2721e369b1314da2a26d3135d2588ba40a517d249d46846d93654553b4e53674840d52a57587fa2aa53d4d31f4872449b46cb2a4eb48fa5dba6232b)))
(b 124
(b 107
(k 0x6b48cb4c72b1dcd71e40dcf2218574ecce8da1e8d06e278b63c9229b)
(k 0x33a2536bb1e4b1294040c660a571ec871bc793cd625bb8c6508b3d9ea469054a49b46c26d3b011458e89a1c91a895d94aa1))
(b 100
(k 0x8ca0a508fa48a570149ca53cc2725b28daa36a565099e4895e52b8ce90772594a959394155ed3)
(k 0x1356ea10913cd36468d6758f2a914211aa52dd19549d64c982589d282b3c222f3244b7475526aa0a295051ac91354b73f5c67481feb7889ab2b26c8d0ae749ff0580a8cd3))))
(b 131
(b 114
(k 0x719b51949c3d11c4acfe35a1ea93cd133ac8309ccae362f94a45a32cf04d95dc67fab6a1a26509520adc4636e3143013fe56759d2a3)
(k 0x95ba49b80a8cf334c3749d809527190a1c69d2a47f7999e07f1a5b25195e4c952dd33c89275d2bb))
(b 135
(b 107
(k 0x88b642471b5169223517529223e82773988c6cd9385e613188c6d452947d74acc4be928588dc8cb11fe625283cac5574ad234a4a58e852c750b4fd072c5231479fa4679c6e76c9)
(b 112
(b 111
(b 134
(k 0x20f394544d2ad172a28eac69ba2e4ea3602f3dc149b9dc644e60e91a2e88a2b31)
(k 0x2da22b194a9b07b12e46888b3ced37378e340d114c46f52c144dc7b38c4b82898a24719c50718692c912398aeeb1a8ae9))
(k 0x415c675a8e8894a571772d8ea5d92c4de2246d2b4da8e75977474e146e0a6f))
(k 0x274c92aca4837a74a321479828456729d6a846cdc46ecf0b4fd2312d2dc5c4b51d818468f2d58ca8b0564ac4d92452b2bca1)))
(k 0x8d04dcde9285a468da4e89b24eb14689a8a69939444ab136b3c651559b549fa3a8aa4eb3a86859292ad31444b389ba492a22698af9bc61e3292ced662334780815d668b16e8705))))⟩,
⟨(b 124
(b 102
(k 0x1612ec9b2f50739c2e8ca858d325176928bb45d25a2abafb5248592a4f84faec8122d123d8a2a1f795e833aed8f42c814dc0c4de2a9aa46a4a3e899631a64af5)
(b 116
(b 99
(k 0x22449d1a598ea408fa3da4a456627d9b50730c26f4942d07449263d8ea3e99c54d026e8b2379664c459c65414a4fb38a0e7f)
(k 0x2d8da59a06718e63d8fe89254475123d8fe4a8abc0d314646106b349127f46a9c81))
(b 95
(b 179
(k 0x2f4b52ac2354e559665306d539a44d9064b566468fa4f88cc3d5640a2a7f09b8794e8a95695)
(b 99
(k 0x4550542c92a5a4acec1e62b2941c53a5283c3c538ce598f23f9973f)
(k 0xfeab254315565a93e5ea2cb30a5256ba41c95224bd45829a7c95294d757014cda5b53966167194a5561e48b16cab4ad1c22a912554e7aa0a3f86d5994ae3)))
(b 165
(k 0x8301f9acfea530cb323449cfe59a7c49d0639836a34e3254ab41cb635a9c16c795a8fe8791a59a4e9b)
(b 179
(k 0x892ac8143cb526281a54206324d96621e9b09ea0e1e81a554b5a9961fc9b24483234892553e27c9124e8d11a955396c1fd4a469224497a55848c55252554e69)
(k 0x131348de0b6358ce591b51a3e93e3d98aa716641a16948ca36a0e3e9963f8f29b2044d01fe929f3c907488d2ab))))))
(b 112
(b 160
(k 0x14949d2d4dd3d2ad2f4147ea6a9e9e255a831f44c574b3191358c89abc8513e9420abaea447d2a44d2869325)
(b 180
(k 0x8a8baa6469e36110f5d4dd8b887c5c9949d41354a9aead2a89644da2e6ea5a2b65b4fd1754e4e22e9f28c9326e0b250fe6a93e309265182f9fc774c8671fc932a512bb)
(k 0x8d1b51d3c438aeca1024d775d2788d3f5613c44c8dab09c27728446912509324faee4f03)))
(b 94
(b 160
(b 186
(k 0x11924e24a3e3ea3349415353ec2e3154fe928caf2b49e416956465352ad492651b5d)
(k 0x15693cd523575454f5131893863e50a272d08d499561c3597e9420b6e15049309d975c2a1236931528eae865574a51e5e23e9c319))
(b 178
(k 0xa71dca198a342364ea0a6a1366d0f66250a4b5954454a625d52546942a88aa2284c62ea7494db492ac5055d2cac2228d2709565487d5a4acd764b19)
(k 0x22f2715d8ca1a81a0e931a449e0ea8c94a105e62f31368b7c5cf152d5d8c9fa50a832d)))
(b 142
(k 0x4a62ea54948c8da3b8a49e64aab135495eaa111924c9b204fb5d85b1fc9b5598a4196a549163c91226a92bd542c305b36a823ed428c8d209aa05eaab928b24fd29525355744da1efb4b50728576a3)
(b 160
(k 0x42d152ad25265133ed194a46d08d8fa267da320f31548d1970913455192347e8f3294093744d1f4bd353c5233688d2ac349f6a11495591ab8aba509e64aa3)
(k 0x52542559e407b3f40dfa034a3662bb49427f6b5d8a3cfd374d5fb2936942a350519)))))),
⟨(b 112
(b 116
(k 0x4da96711847d01c6335d2749ed5224f3047a8632499ca0d6a13e91a4487b89e8dc651142d312253705)
(b 136
(k 0x24c9b12eae83e9ec5b26d1d67a1e49a66e50e57f93e3ea9652a1e4da37170a53d816d4319525223588b927193e89d98cf745c9346d3705)
(k 0x4953af51367d164ab234679d248a4a509e63d536528e91f4f52949126e2e9f)))
(b 100
(b 67
(b 116
(k 0x1edaaa105f829fe8aa369b)
(k 0x45d0928425cfa09f3b0293c97c6f4dbdc17e2a81a521e5d21178dd15f695028b057bc96327fa6a86a3a81b842849b728de3e94a4950f4744ede2f74d60a2369b284af1fe2ed9))
(b 79
(k 0x17abb27c50de24099e3193e5d9ec21ea17ba167f9268da66679769b0bdc09fe7a8fea5850bec8d5d85ec3d4b235b23fcbd234794fc5c99922929c26c9425d9ff09)
(b 99
(k 0x1776f04f7f9c204fa7c14977b8a18dc3c17cce1b91e7a8c63fd2e22eff3dca106946aec9f57)
(b 83
(k 0x1253a47f9ee8da124fade7887d678acbb0a18299e4b9ea788e93649f3d62e5dd5c1eee592a36679761b2e546e2f0f)
(k 0x1e4bd0eca1424971bc3a70eaba0a87b8c7a9766c9c23f92e7fa0a930285ca6ac54f53fc4f9fee9c38e9354f3b792e8288bbd46f23a7bc144093ee925eae55c8f1bd1725e1e6b)))))
(b 94
(b 67
(k 0x24ae92347d2ac2529b1e8fa3d556f714287936558fa53a06e108b984e325e527da547292e7a87ba6ce343e2e21f193fd354352523d1b41e0ad9)
(b 99
(k 0xf5494379c63eb652925450a1e7494eff0a79299e50c6c50827d5d0f25c7323c6f2acd24f92af7)
(k 0x364bd27d574ed1b18ca125455d06252cf284e63792f0908ba0ad949a1e4a9ee219e2e307bbc556849fe708d94993e1eeab27d9e4692a3d422e7d8c9ea9ab64fb255427b)))
(b 97
(k 0x4a8d249ba4a109b509d2ff3c41ca7d294b67196e7fb642dd3e7f8a54747d40db274936cf)
(b 130
(k 0x7d50b64bb29c3ea7c102a126e32469f61f49b4f9e407b297b9124994e4d84b506a51f4b724c9b6c90f2f5760d93ea85292947fa34792ed3e73)
(k 0x1ee6b729c69a8e6a145c9327c9543410d4249a5237adc3de0a8a8e694855cf27d10d298b8dea5)))))),
(b 179
(b 188
(k 0x951a4bf26c45a8655cb51329b849ae538c0c6e9e5f84fd2e3f4715614a6909b69a54abc085ad3cf34352516b434dd1f1e834ad53ae9)
(b 180
(k 0x27a9db1ab347c13b699a54e4c85aaa567714dc4b69e6b93684a3e27cb52066f47)
(b 164
(k 0x4fa8b3728a4d84dbe4e99d97e8296a9b85a9e4c13168f2520a9b93e9997eab9965aa22444c12d6960dabd27c77216773d)
(k 0x19b3bb8a8e55a2aaca66a2a6e2ca7d1b4992ae5a2769ba0bd44d94e4c9660f2952fc91204993e8cccf4b30599e54b5569a1a748489d2830bf3b916749e4bd34d1b2cd5711))))
(b 186
(b 154
(b 112
k0
(b 188
(k 0x2e2b0ad39515baba164aa6cab1225593a3cad40f68a25499ae8aec2d5756d43b4aa31f)
(k 0x828f23493ad356439f2aa2b020779da8b0b4d8a7c2d6a21654a7677265820f581214c12ac9d13ac08a26fa044ed5973a869ea660afb54541)))
(b 164
(k 0x182851a49d2a499314b52164a8a74daca2154322d825ad54077849f499608549f56a12a7d26537470958284a8953660952bf)
(k 0x72d1c094decd3477299a799664660a9120aa39194a57eaad740694da754e5997e0d398c14b3394bf48842dca66ca519414fb7104e8d29492a3eaa2a0a9ee30d)))
(b 193
(k 0x349ead32dccd2fd0d21b11504e503eb74bf869cb290a78989b949325aa8e9e9474c53d26622fb)
(b 200
(k 0x10d559d249c44294954b5d260926a3ca485073ced7eb8a8e6696b19)
(k 0x2273146413b0d9dca4274bf949eaa3a331f23e969f651c9b336327490b47c772f4bf26d47948b8bd55113b7da1a828e98fa0f314552d276a39529ba3e66a5b1942d3d11)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0xc0040100000020000000000000000000000000, 0x40000000000000000000000000000000023a82c2a22000000000000000000000000000) ∧
ClosedState 279 (0x800042040100020008000000000000000000000000, 0x40000000000000000000000000000000801a80c2880800000000000000000000000000)) ∧
(ClosedState 279 (0xc2040100080000000000000000000000000000, 0x40000000000000000000000000000000003a02c2a22020000020000000000000000000) ∧
ClosedState 279 (0x42040100000800000000000000000000000000, 0x40000000000000000000000008888880889a00c0000000000000000000000000000000))) ∧
((ClosedState 279 (0xc0040100000002000000000000000000000000, 0x40000000000000000000000000000000023a02c2a22020000000000000000000000000) ∧
ClosedState 279 (0x800042040100000800000000000000000000000000, 0x40000000000000000000000000000000803a02c2880000000000000000000000000000)) ∧
(ClosedState 279 (0xc2040108000000000000000000000000000000, 0x40000000000000000000000000000000003a02c2aa2000000000000000000000000000) ∧
(ClosedState 279 (0x800042040100020000000000000000000000000000, 0x40000000000000000000000000000000801a80c2880808000000000000000000000000) ∧
ClosedState 279 (0x2000c0040100800002000000000000000000000000, 0x40000000000000000000000000000000023a02c2222020000000000000000000000000))))) ∧
(((ClosedState 279 (0x800000042040100000800100000000000000000000000, 0x40000000000000000000000001008000883a40c1020008000000000000000000000000) ∧
ClosedState 279 (0xc0048100000020000000000000000000000000, 0x40000000000000000000000000000000023a02c2a22000000000000000000000000000)) ∧
(ClosedState 279 (0x800042040102000800000000000000000000000000, 0x40000000000000000000000000000000803a02c0880000000000000000000000000000) ∧
ClosedState 279 (0x10001004a040100000000000000000000000000000000, 0x40000000000000000000000000008200801a00c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x2004a040100020000000000000000000000000000, 0x40000000000000000000000000008000801a80c0800000000000000000000000000000) ∧
ClosedState 279 (0x800042050100080000000000000000000000000000, 0x40000000000000000000000000000000801a00c0100000000000000000000000000000)) ∧
(ClosedState 279 (0xc2040100800020000000000000000000000000, 0x40000000000000000000000000000000003a02c2222008002000000000000000000000) ∧
(ClosedState 279 (0x800046040100800000000000000000000000000000, 0x40000000000000000000000001004000803b00c0080000000000000000000000000000) ∧
ClosedState 279 (0x800000042040101000800000000000000000000000000, 0x40000000000000000000000001008000883a40c0020000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 123
(b 169
(b 167
(b 180
(k 0xff364a326cb92648d25cb11e4cf045ae4f742a942567f6cadc3752d428996c8e27f9ee910431fe8e5c96291a6e08db5aee56234b72c4577bb241f5ba8e92e699626494a469769d)
(b 192
(k 0x608f29d26c09d74ced727b9fe76a0e9136412b45ced726fa0e08aa5a774eb05ee8ea94bb116a49d2488f2678ba7691ab701851abb1e63a769fe74a4ac9)
(k 0x5c52d45525074c9532a3a46ed34d0714f9d9da314ff2dccf26c45a3696a467a0e3a79d33b41c67bde6e0fb693fd952eca333cdf3de5711)))
(b 147
(b 185
(k 0x60a447d9c8f2356426ea8c2de228cb3c54d6e9b96252b642b2b117c4b34e72438ef52a923e922356429d)
(b 161
(k 0x28f152441e4da468fa8cb3c1b66e52b644c54a8c92e3ca3a6998a9d)
(b 173
(k 0x12f530a52dd2c6322d871ac5ba8a4b9fcd314f51d628ca424b92131451194973a6a6465032ece9a284853a2f1dc5f4f547466364552d3a5a6b9)
(k 0x1729cd1d1913590a329c8485de9d3668e4b9ba8dc1c5a46353c5b485723f8f6358ac9b48d464b167846ce95cda496a366ca45573744e4bb749fa69aa2969baa34843c9125894a8c91acfa392f11))))
(b 157
(b 161
(k 0x3252d4dc47d629b9928ece55134c225625d9aa519225b92f3136411ab16493a579a719)
(k 0x2766f2b09e9e64296d1d3534d0954c1373ec8539a3c1c5854a8489cb549da39b258c751912b5d9073649d3e8b74c9632314554ece8f93b47d57464b114d3bd3e064c9a61f489295454b4d922e8f0b))
(b 132
(k 0x9ca455158e2285a3a429ba519f49924a28e51a46229a92e6ea3a6fa2c24b0b5cba4f70929f5e28aa426f9329894a8c9fe74857c7531464a53fdee9d)
(b 142
(k 0x40e9243a324eabc3ea36a4a32bb064c0dbeb1)
(b 122
(k 0x21cda52bfc8890a10378a3a7990a0e215079c9dab909cae5033e9129d)
(k 0x1623fb3c851128d94a08e852246b1fd627eb248b0ac91cfa5885f2e47d4ea928c8ba46935264439327d224e95d9421c54a0c2bb204790d9439f435972919fa3f9aa6d2356e97)))))))
(b 161
(b 124
(k 0x11b224a52c44d9424a51d4951954d2b2741e46ea9ac4ff46c040ee8dac529a4a564e9076a8c68f96eef12b219fa80a3615cb13c4f53f51b2372306b958fa1b8b701468918dd575145b15d36a9)
(b 134
(k 0x47485244ef1e5193d441d593be7210315988f24e5a67aa74e9)
(b 154
(k 0x1112e9764eaa4958e26084ad2f591f6225dc0460b4c9b)
(k 0x11167a5a7fa2a69862ca53134c712453ac106d888f2036a1e228d40d1967936222e32a4976c98ab708d4890a368f2a88e2609167f854c5479474d33fcc54e936f3))))
(b 165
(b 97
(k 0x24521424a52a65d9525b8964394a2767d1c4c180ba48d097c45c6939de455212763ad510138a768ea52121979c4cf3649d52976468368fb1d305012356e1c70b47412d529d234b72edab2b)
(b 89
(k 0x46d92dd265632dcd53a416cd35c9ba749926787f3a4dd214184fea3549b31d256968672e4cf12151d731b58e220db69275aa2472b4ecfee3)
(b 185
(k 0x324d50e36a992809bb5311d64a6c326723c92271871cf51d4e9b26e936f3052a8dc669952809924851d779bb2b)
(b 193
(k 0x23ac94848924501294e91aa23b01375922cb0174d4c476765098a699ba74bcc3060250a22629a72b0dd97a7646a4e62833b3e029b)
(k 0x18a8aced03252ef067ade22909aae33a418aabced211bc9b5c8fe648c97794667870b249d33d531d0c93a63a83a4a4da229da2b01)))))
(b 134
(k 0x9dc7484a364e92e3cc790899ca7647073d41e642b19ea4587708c2a69790a92949ea8497cf34e9930b)
(b 159
(k 0x4a69e7d22e668ec1c306428ec2d1b23a2529ccec2359248d260e8d9ff234ad1f)
(k 0xc13ba752d47d0918c2760638a527fa472b234366a6959fe83a463d49133d8246adc03bc2d0114d1b2072b1bea7493f880c8d331039ba1684d4d6713b2b3fd1ac9))))))
(b 131
(b 114
(b 153
(k 0x7d3cbbd012021fa80c75193fa3ed93149b2349111d7e9ea7fa02cf)
(k 0x42ce34ac7a9224599ec10f589a344898a484f27484ac8e4c9b4195ea3c9f4e93b5465591a4d82acf250c447d234e907d9c8da5593646c759e38c0d687719423ba02419fcab1c69b44db2fd))
(b 120
(k 0x1de651445b234e307e922e3909ce1de9d33c9795a9444d165493262895c851544ce341cf54e5314ebcc9b1fa93a0251a068ba226792e989c6e9)
(k 0x27447a563f8959dc7127295a3a0ef1d3fbcc2961680ba5fa28aa934c7f139488fe239328e93af30971c4faa52224b917446022523fc2d0169ba4c573ae48d2ac9b)))
(b 115
(b 169
(b 147
(b 167
(k 0x9b36ae24ca0f311f4d32ec4b51551d35af9378399e74895da4b3544d353ccf4b6761f49b33d2d5dc44276d94d99e598d92ccfa4e832cb4b32752319)
(b 173
(b 180
(k 0x9134c8f2c47d26a92a569da94d546c8a9669b)
(k 0x9ac451b4ed1f4952d0a7bbe2a6ca3696cc54528a8ea6a8f9d24e8bb2765b03095be49b1f6b28d8a53e52d0794d96e4398a6d12d8d9f69229e873bd2d6983cb84b125c448be5992f533153d34d3b21))
(b 197
(b 146
(k 0x11c9d198ee5321c9b4ac485e692a2b5b4640e291274b71990e40d11276be8f09d819aa9ca325bd1c2ce724e92214a9d5249b90976f9)
(k 0x4ece44dd4790a4a8aa3707565034649b8ceb09628d89346d1e698aca94d323d392c6b62446d46d61294b134e8f11))
(k 0xe190a74bb34c6d6ac7453e6e29f3790a7a8fa370746503052b65fa709a64b5034e4b348636272892c5d311))))
(b 132
(k 0x26c09d9abf672459ce8c9369121cd54742571588a3a1227fc451527517476727d10e4889ec454f45535474fa6a81e62280b9d36b3)
(b 112
(b 99
(k 0x79a788e8bac4e75dc11dce7c94a459d28dced1d03589c2f16c3f0deb701)
(k 0x7911c5311614f88cec8723b9d010e28d88e7e9c208c5b14c51e36471adce6aa3c185923894a1cec94648717cf27493ab1))
(k 0x11d4ac7d3249d3a421d1f10ee753c7116e74ac49d8e888ba46d2b321464516b28c93b030951e56e4e9aa4894f1ad1b242e73ece62697))))
(b 153
(k 0x34d37115154f1634c62f07475132a4e925c24297899366e9a6a3bfc8e936549a6fd0c9969663e94a5b9fe17745445d301)
(b 157
(k 0x77b9c84b744c89bcd2d2528ea26079b1a27394860e079989e2d32740614e9dea689c8616d5)
(b 147
(b 209
(k 0x1228914a96a527111c873ccb73850714a8d922146871ac675bc443a6165b8ee48a0e94a26c1037a465a0eed319e427c93ad508ecbdf22244e6226d42c8533d01339769b)
(k 0x26c42d4b2b46d4712fb7a3a486165be367086ac553746d47b1a0e8703562290cae168da6e3548797a5c9c9aa4a52f55d114b61683a0313))
(k 0x3552e1bd9c908d32cdaa6ea0264d4c6a92a479123b9ba69a1c37666a9a7637952698d32a4dd3253b3bcac46c8e80879598de9b)))))
(b 169
(b 112
(b 163
(k 0xa7d2c931fc375458ca7290a763f92f5b232a58d62b92e438ff13)
(b 99
(k 0x13c6b1fc6f4ed4f276888ba2fa02a78ea11c2f3f83791c5b404d679)
(k 0x1e49e37c24499d20aee74651ba3aae3fa9e1398ba22793a6125b139499d24e8fe7b21c971ce8ba121d26f4053b53c73a12a52dcf24b90e6b)))
(k 0x8b9473940d11232044cce497c8ff1d64a2a7fa844e9d2678be4d9425b87ca8f31494e964c04232a57bb4c44dd29093681a324e82063a8ba27314650948592dd23a6a96eab90e97))
(b 161
(k 0x1bbe45b0549eea67f142368fe598f28fa6c2762626d6751cf954d6693b5454ace1194759ca95ccbe43854a1e2209b96e62b337536e9)
(k 0x3a440592234d5324a514a7f1ad671725c2a46b59a1c8b9174251f598ce8ea369b)))))),
(b 91
(b 130
(b 181
(k 0xa7a3ee9395094646492e239bafb3cc4a592a08d317)
(b 166
(k 0x13b11a5b94a948fa23cdd095c447d5794ba4166511a51a4ec34f314b39a6e6ea66fb04fcdd3b32ec646529a59f717)
(k 0x1e7153a50d3ed17072c566e92a1aabb64baa1a96a2e8aa96db28e96a1a8ba96819d27d89ac0cfb99c242edf6558cb3a4513cd0d22aa5c5d1b11)))
(b 116
(b 86
(k 0x99b64554150f10546e8a99b242364a8f9f681a2269ba445e223499274887b251746cf3949f6dd22eb89caa08fa5b9297489d375f6989e6ff)
(b 108
k0
(b 74
(k 0x12e9d1154692ed907a07a6b468de2a8a2328fa4a9a6ff0b64e892232e53cd177f946dd)
(k 0x8d0c9949fe7512e4e9d289374b31f41549e0c8ea1e93aa59b24681ba345b08d8cacd9228288acc8d3fcfb6e8e671))))
(b 74
(b 193
(k 0x4944952269c55514b4f5017a34e348c4421b314693a699ea7d946ff0e54245e4797ad9)
(b 179
(k 0x296e94155d0aca451a4ec540f5228793a8db748dbd436e1e9da96abb64297374f54f949f68c85720d3b37682ff)
(k 0x7bbd46e9464684ab74793648d2d8d97f84a4862b8f41d3742f03d658ea2883a07a1490c5117a352223e46a5c193d420af72d9fe86b4d3b25)))
(b 67
(b 186
(b 195
(k 0x4fc146f4ed17354db23ccb3946e9924e9642530d6e87a4ba6a7a8388f421164396486ea45ca8d)
(b 96
(k 0x71364911e437b24dd)
(b 173
(k 0xa785571a448caccab47c974254714e46b249d)
(k 0x38c9da364ed1b8b9f672a663d41428f7b7b8db53d6723e3639c2f13ce532ce39d94c9492e6aaba8b9ea56d3b829f651c9f1e44f15c6f23ccb649cb63))))
(b 179
(k 0x1973709bc5522599ba87a0b1155c9520a47a3e4f99671a9ef714b6e93e7da76a7a3eff017a7e970911f1b21e8a9454b59355d0f9da361197fb75152749532696db)
(k 0x10543d3352c9da0af736c3edb71b)))
(k 0x2cdeac91317ba748c8d9494e146d926d956aa9f62cd3a23)))))
(b 112
(b 116
(b 90
(k 0x11b8192e6746505444452741b6639f8e22888a3d9ee4f)
(k 0x4c47505b2c9f455174652744b8de26b05574dd41d2d3fcea25c4f3fc933ea84414f6468fa319920f48d3247d18c752d86b23c8d274f70a67b278ce46d1723c631547b3cce53548671))
(b 136
(k 0x40d114751924c6e85a7b8eb0d41c3d846a9779279063a8a4a325b284ab6e8fb1705faba2e1eea9c64ab0b542233631ed260c731679e305)
(b 101
(b 67
(k 0xff829ba7a9740b4f2ab1641d4f238a1a83b4c1e64a708a22cb24144b23a828c95173dce28d)
(k 0x3e944754651b23507122828120c9ba3c90745c2758d0b27993570fa338ea1ef05325173c8ac4652223278bd4f26791a43))
(k 0x3d64aa0a9e789264f05b64a0a789426993a632628c89fbf50d475190ea318b3256489293cf53f511165aa206a593c8c91a81b748cb262edb))))
(b 100
(b 161
(b 67
(b 86
(k 0x1bc9711c4f1b6279fa8ba362734c3f63e528bc01e698f8b2398ea2a8923789da371f2988a5f)
(k 0x3846f114591d41651a3c8ea228ba3e94ad905338aec4edc24b98c929b6318b2293294ed334fc22a8da4a630d6c9a40d2792f8c695))
(b 74
(k 0x2ae531fe29e914ce7ea58c68b93c9708d99a3292a2e2b2627f8ce279d2a4aa26c9bb0f14948a329ea62253174c5257fa667303d164de338a6729ba1d84e0f479414be7a9b6a3)
(b 116
(k 0x74a0a7f9426e92f5702fa04714692f3f1122c8e2278f617b1725cfd29c3ca305f0dd422097a3792e448b273)
(k 0x9ebd53128c399463797a7a8a36ebf4d325c7aa7e48a667f88151a4a87840cdd254c4914cce6a1))))
(b 141
(b 175
(k 0x33d193f438902bb41c26add8cc948cb5448d3b2d9fb0d2843a8c64994238cdd25d767ebec0d283dc4f21e9036e9422845b1ce8a13c45576534dc5946a3317)
(k 0x454d53ed554351708bd153f8aaae51b8cab9924b8e6488b66e867cd53b8a9ea51c0cff))
(b 171
(k 0x12514267a663a503464ea7e8f56a9353ece35651d26aa2c0d198b845666a2b8d1d3fe52811293c92ea2a54237032f62e86a3ad914571a52515154ce068c9febb)
(b 181
(k 0x4a4e116d173f4193037eab6378fad942c3d9026e87b224de1463997c671eca79fa53468b62046f4baec454977e9ba69a6295)
(b 211
(k 0x105389025f1eca105fadb7424a5c19f0545d02499424b8949a4fb3a576ff0bb64a06e13d4fd20621ec945ce521ebd1392e10d5e8dc6723ce525cc6d9)
(k 0x10543c9545c45e3298bfd333543dafe4b9050ba929fb0f395b245525515493d50370a662771751d3356c23e7da3a6e9d94e8be4dfe63))))))
(b 94
(b 161
(b 67
(k 0x4694c9f10246b2c5d25436481558faaf0814687a6490c45db63793e31a9c46529929b24a9ba468812550f3759275)
(k 0x252e312971cfd0f1cca336447dea8c87a1e66e4aa62f1234449568ca84114ff8ca526c821a047313d1a29c735592a69))
(b 141
(b 175
(k 0x1fb114648d3ec4edf6cf2850737414e63b091992a0ec9149889f6989034c51b4949564a3317)
(b 168
(k 0x48d3b2dc544c5f6919aaa0c6c2292a86cb4326468da6246a32869f60a6c91a4953762f3f)
(k 0x2dc5cf53246aa16455114667683a36144838b8c6a708ccedea98a2e4647b5d51196845e2315464f19f92ae3)))
(b 101
(k 0x32a4ccf284499423d8ce6499e048c60f8718fa9329c9f570ba649d24694e4310b49902679091c4451460633dd2539cc7a94e8c9f62e9c64a9925b)
(b 136
(k 0x142274dccf46c1ba93ab864cce122531732637030c94a5fa7291e3797a27c3c16d9227a2e3488682a0ee3)
(b 146
(k 0x1422e98d1b235092acc904f468c6a7)
(k 0x11ae90ddab8c6930737489e8a91a4b992498e31a4cf9487ac0cc9192e31bc9712525cfa55ba4b67fc2422ae394a223ecd23181e92f292acfb414dd29cc92d9e295))))))
(b 103
(b 116
(k 0xea7b2541cdb2749ba23669679b68d12e2c8d2749f40e6ff2aa2a4b90925d574144b8df1b679b622b176c87ea9c6f36dba81)
(b 96
(k 0x1290fd3c9b21e8de5b3fc1fa25124e9469f66936cf1)
(b 86
(k 0x2aa84a534c0aacf509f4f7364848d29499e8d9fe179b68d02db8dea40cdb67aae0a58bca48d1f5b26e88bca519375ee1f4b7295fe3d)
(k 0xa10a5679ba7ab6c8d1175094a2c8de142e53e83e9d469164cf4695ed9))))
(b 97
(b 130
(k 0x193034a48d494409f63a956818fadb4443ea06d920639912318f622481378d22048d7486914cfabb)
(b 67
(k 0xa13847b8f764a363e9fe813a43241e8d9fe3ea5446cea318af285eed90c930502749565092a398a13a46f3a8839d4fabb)
(k 0x55cdd3d47d1767ebdce906dca5fa889c2092aba36893a4dd5d9e250c3cd90b714d3f7b8fa869f6379d2ff)))
(b 124
(b 67
(k 0x84a54f72ec630e2db27c6f1f4146126c82ee1e8d6d94a1028d7b9c27311740d1d40a4a2ae2727d096c90f4951740d756d9c21fa5327ccb10ca57b898bdc6f3850936c7e927033ed2a79)
(b 82
(k 0x43c89087bdc6ef10ab89db24f9c26da4c8d82cc3db6baa4a3e9d2cf)
(k 0xab8952251b4cd76188dc5d8e29985d9c48dab9e211b469eebb36e7e4911246a1292b3c1c50b4988a2340f5021248146ca4469c47d1157608d409770918c43cde818fa22b6d9e73)))
(k 0x3ecff27d292ac631f43eaba879badb10f8c95694b640c6bd1bc895d8fa0de631f5b2294ab234752ecd9585254f83ea84fb3a494a34ab0e9298debb8481156e5dc3ca71f42c3298794e81c5db673))))))))⟩,
⟨(b 89
(b 173
(b 99
(b 147
(b 184
(k 0x1332cd9d771e35f3e49711b78a52ac8259b54b4f34c1b5926ba06103789b559165112045e0a4971a493214b33e4bf53)
(k 0x94ccd1b064a24a5819e34534c145a9c0d926ea2a6d036c7d3381a0e92a22b3))
(b 112
(k 0x39c830b19dc3ea0acea5c7d3354cfd4ac125124ace2428ba97013178b64181c54a7898ce10fd3c3fe62a7a427ea4a8ca221e31757c939581f00fd3d4b7759c3589e2ec5c55a4e3f3b)
(k 0x5b1b49d0928e88fd156353d3b748dad340c994c44ae42094c5cfa64c7c9781a22458102c9a2c0dd2dd)))
(b 134
(k 0x112611f4484a5505d27ab4c8b2642a4ee898773841ddfa84a94f14191eb335c2ad22649d23093a465666b8da1029d2ad2d22cc91b4d70c92c9022291636a9642e3)
(b 78
(k 0x38caf095748faa49c6889fea93143746e488da4c92e2146d1e4fa1926d214dd36511414e971a9418ea5444c59d92e2563353ce382822e833ba949125c8b8f91eb3)
(b 71
(b 147
(k 0x2a6e9818a7c0c9754e4295c7d333e52d13b52a8a7c9a69587ca95532f92f05)
(k 0x90852d154f819fa7fc7d1105b5149574a5a8295e30922d302f9cf1f74a0a45a5c95845d079144c0893b906a50fa274f06b5ba5e3eb3))
(k 0xfd4adc674a94992ac9714a112ed599324b93a96922167033b529749ea38c831dd13374c525cab90c7c2da9e4b98a8f8a525d036391e6b8a2c655346cd3445c705)))))
(b 197
(b 165
(k 0x26659877909ce4dc749c9c6cdade709ba64a8e8196129503384e75995307071cac775295255890b8daa829ce4d92b4f477224e74e49b2426aaad475bd6711)
(b 69
(b 179
(k 0x2aca53145b20c9d244ff13a7a9363a52b7fb4c799567ca569b8c60e94198d114e4ab8f8e20f18f9b49d2ac8559c5d4dd2b06db193af91c536b3)
(k 0x38de7075648112b829c67ca3af10bbbccf64acf3639ae7189cacd7b484f141c74bfe3e99c441e7077ca268891109b59c15473a5ce16690c1d033fc599fe699ea5592e42c463e93))
(b 61
(b 179
(k 0x38a22f32ac230a5374ab2a9a65498a7718c294e20529c6ca55ace3e22307739f2831ce699f241a560709de0688956c5c7c0ef391b471839eae74ad6633a6cd7)
(k 0x64a56f13fc3c626f93cc3263e90ac2a99f24b9c28dc1ce712b97a3625d2f34ce38f8472cce726cc75bde711))
(k 0x88bcd053a51751d03054bcd1f888b341d0573a060c779a0b112a4d54651d4551740c34e2e829aaf9958fc9b))))
(b 179
(b 189
(k 0x2cde71131459be4f140c8f0cc2ce7299a5b130dd74a5a7f9f2159cea9)
(k 0xa2c7c20e1288a0ad34dcd7052a0e3e79a5238b743a545828e29ba53130e7525ba1d313375334c6229693739d4752e0a8f08ecb612bba22799531b))
(b 143
(b 165
(k 0x4856f1d25a7a9fec5325113544153a309aad326d03097c7d1190b74a9036ade3a6ea261398fa5ea3c75138285460ad326e22b3)
(k 0x105739165f89d2d2f53d3731c9b04db763e8891d53ce940d47829eb1b3e437513819a6629527a9f32b))
(b 99
k0
(b 191
(b 165
(k 0xe304bce60a9681b4ee44c852d265ab1d375130b344da612e90accd94e63a6e85454a5f4e5214ccab1256f4b5c711)
(b 189
(k 0x4c519454c5374a938cff44c051ce48ef3b192e7f89ce5d674dd6f1acd7898a8ce4912b2f55ed6f3c521719bb11)
(k 0x79a3eb320d1d35d37069ace228ea0e8f38c89913113cd91655bccf1485073753188a5a4754f31c9723e0b1b)))
(k 0x38de67ed4d2d07e7e9c2479ea839e27cb5513)))))))
(b 93
(b 173
(k 0x1ab1b425051333f4cd4744c599367e9a63250556e024457389a56df1c6969924053669a4c4b4ab25d495cd170add2244e9404c93d470a027aacdaaa9)
(b 167
(b 65
(k 0x2337b23c444cb0543524b31ce88a5284ba4b73244de7a9f9c6c784d566f54b54b514e33a55b84b5444d3788a2e8da862cc99204978cc1426f6b8b93356d37599a682a360a281265057192e9b)
(b 53
(k 0x4dc9b8e224582e92cce32dcc913f7ea868e8c29b966459c6d509bba4f705)
(k 0x8b953114b4c911725a1271b54b70b33dc149b1153d531475aa88a5a4a52d39d3d525194c42ce226fcdd438b93f37ce94d8738d67b38e0b6b)))
(b 107
(k 0x244485e6ab9467f9660e789c5c39d132ae2e4738d23112dc3ce2e7aa065b9e27fb042ccf544e2284a8a71a3a709bea39e28388d8fdfad5)
(b 143
(k 0xb1b9d3146c45cb6dd3f44760ac5ac6d30a1c752f829369ba5c488e257d174bd6b82992609ab13)
(k 0x1a705374c14acd520a598ae4c9ba9698241c4c38dfa95a2682884a6d1d4ac830fa88889bd5aa0fa574dace2e93)))))
(b 97
(b 173
(b 99
(k 0xa645847dd28122c6d259661ce812bb7ce34ac24253248b69591636922514e90490f8be95abeabc848b4b5c67f8a513c5f2ed6663)
(b 169
(k 0x11d23a909a6989d2e731d0311280926e3)
(b 134
(k 0x233f47c6996629a3afd029bf45f319672b22c831213e45795895925214b496095a964248a8a5998cbee3)
(b 154
(k 0x9322c812ec1f52a4094a2fa3e499c412c9280b04444a54a9126096e41841cfd0913a949fe9fc7ce744cbe63)
(k 0x8498d532ace74fc7d07cb8cc63e93249cac62a3a23b1f44ce706d8ecacc671836d6582b7)))))
(b 167
(k 0x7ee913c74a6d0327e849360e9ad8fd052dc9b71c6c2a72d3186d3d4b36a936fd)
(b 143
(k 0x74acd11355133e439c9b5996789c14889368388e9d288b9d0326e0a6a9eb1b09b8e966474d31dc9b6a81f6773958d030be5b9aa4dc760afd)
(k 0x3563a88a0afd44c298228288294c477e906444f94ac5b9d2e712183a22749ff1f2fcec40cd78d9f21f297cfd537e9ce848ff384711f4f1244b71fad595aa49b))))
(b 173
(b 107
(k 0x4b4e9095acce2a512d111f4b708b0dd4a5bb042cd0a418852747918512d5)
(b 95
(k 0x7934ce34ad17314b3074c5d066296e5581da89a29c25559c7c405c7050e98081f4056669a5607c792cdc69b)
(b 71
(b 104
(b 112
(k 0x165f285224910fc137312d89d215c648a277d136dd04ec147116d1248917324d73fd0a10a794dcec1c5361fa3e1562e83)
(k 0x94ba44d8fa4a9224eb7480a269da563ea9ed30f990a8a05ba7c85333e5574d8909f25f4a6563a5454860ae3))
(k 0x1fa44810d3489c62d95e59a74b713a3e901719a69b))
(k 0x1d2e73550911952a7694a6c7489b2bc0b71f81a56a5405ba295a62958adf))))
(b 197
(b 107
(k 0x388f617c4c3f3e48aa4288bf414a339f31327a8673c5c44e4288a2e1b9fe73cac7494a8887b0fcf9598b6a29fef3)
(b 95
(k 0x23eb31e4d33e4e32226e9662cd3682bf50112b6a83d62673accd38b9ba7191120ce37988f88ab33e50138d366293c26dc6328e27fa263258a6e95623e88954e34049b05389b55665f)
(b 143
(k 0xe909126d025788dc0d2b3f54add4144094a45a024a95657936d31054e9fec5)
(k 0x11717ce341471a6c73936633f440cc552879cacff6995641827a44710554489e1fa225781fa0c5f38a95663a45f145bf9ce4ea8717416027b))))
(b 167
(k 0x4dc5caf0938d052522fa7e89a0659a0aa781fb54a971881ccce34dc6c4fc9b8893a5ba0625af54a5d2fd)
(k 0xd5445054ac41d1156d4b97982af8ae4454795aa411189b4f361f98a2ab6f58c3f03f84aa656c183563aa95dcb362d318dc5c13a578d87e54882b367d4ad0326dfadf))))))),
(b 135
(b 161
(b 199
(b 85
(k 0x494f116a86a22252b7679e25fb648ea9e0a55b99274d25474453b8d9dc8d97e7d992bb)
(b 113
(k 0x13a489664f33c8f2f4bb)
(k 0x325110852fcee43864a552f3b244918ef3c61a838a13c4bb33e3a9283b8a70d51d2b56c1dde2a3c2e76294bf88a341de369d92e42a5607b3bc6c2ccef0b3c5472785dacd31479229b)))
(b 195
(b 174
(k 0x167310635e90e07d48b1cc94792e4e485324fed913bb7a22ab9464da7c524fe428bf21d1a2ce228b)
(k 0x1e32d8191b3bd538ca629ca5291a4ac94446498e9d9ea516169c96a3bdfe4d93b88cac33e3a7fba48c864c754f1fccf4ee36859fe4e622fb))
(k 0xa4c6ce94ec9b24a9da16fb4448a98a9683fc54f59d9368885ad4f96a94e93fe624558777cac0f13d98f3b8689cc350b3d52d3fd1a8a9f6364fb21c5b92252cacf53a56b2f)))
(b 173
(b 187
(b 176
(k 0x2fc3d4f242c847f4b411aad7aacd150ed5fa368695acf)
(b 134
(k 0x15af5494bb3bcf1)
(b 190
(k 0x116f51493e992192913bcb34699ed9494bb)
(b 204
(k 0x3d4bb4941674f2adeae121a5fa067099a3d4f152912d93ec3f87f0bf3fa95927791a6c8c71458ed3cbb5752559894afd9eed)
(k 0x77d84bb535253ec436067dc6d2f07f649ea15d9ac0d2b495662259eed)))))
(b 199
(b 81
(k 0x1de192ed8da1a709eb4907a9fdb27f9372d1de7a97697827642f12cdc22837f53e373b0f55fa42819667fa3b11)
(k 0x3fc0ff494b511869124a8f5709da4f2ec7a9c27f9da4a8e25d9ab2f0a79d96a6aa228e89db64b5604d5444ff1b))
(b 191
(k 0x276e746ced445154b488a26f53fc46e9296a42ef)
(b 195
(k 0x3fc0896cafe5a8aa3a633bc64a2a365117a9fe25a715ca7c81a1a7a9aa7da3a0bb2dacd1d40d9a5cc6c3b62a8d87a9fcef9d87ac6daa7f8f53bd1b384ff4965a07aafe5686cb51b456228b)
(k 0xc976a42a5444fb2ed253fc06364cc51136642a2890c45fe5db9c53d2d789fee1090acced9d8b988a5a779b2f50a7ace7677a4667a3b1b)))))
(b 177
(b 176
(b 203
(k 0x9099e8dbec4855a7da3670bfc5f9f656a7e0eeb92b6426a9d2f5)
(k 0x1212cccf48cff03cc85e27f99ebf3a4b7890dad2373946ad0bf789d266a57270f56c9c25da373f1d2256b328dea8da0e434fb3a5ff2f))
(b 134
(k 0x25ee754525454a2a36091a268a9d2b4a321576fb3c50d40cf50ada3a5e499cee1)
(k 0x51dff2b05fc0d31335b25dbc4e909fafde32d3ec257473f91a819213653f4950d78a0e5d9d211ba3c94cf1fdf73b)))
(b 157
(k 0x1ab2312781a723f93f0d4b5214a4f5464ed4552f27e95859aed2719286b651a1dab3063c6e4e46b252128e10d5699b2751d2f46d1ad99d846d67394ad154fd276ac1cff)
(k 0xb59f692cc54f474f1434d905dced2f598515771d325f674a1a7fc6cf504faccad3c622919c28ea3226c4da322367f6497242aecad4844ee4311245f727)))))
(b 153
k0
(b 187
(b 119
(b 165
(b 146
(k 0xc30a5b4b249aa2694a1a83a06914e48e818d8f3b1dc833f844c75b62931d4d9aab3)
(b 121
(k 0x10b3c42849185936f51e41225d85a1a949e2891ee839e27b)
(k 0x85c849713944aec7b294f5062bd48d33e16122f541d033ed1d33e7694a5aed0912ccf6638fb2243c8c648bd52933c598fea585a0ef70f714a7ac2d474d52221ac714d3b5ea96c2d6683a52db)))
(b 161
(b 123
(k 0x514d94ac46b24fb3a414ac13b911468e250912cf23246906858ce1c52e4d912b30c691a32063b4b66228a9c2839f691)
(b 173
(k 0x1e252d25570ff374ed2d4443c54a92942659865699e5d9132b149284a548878cfd6692976db)
(k 0x25715384db4448925c3bb065394a419966705d9fca79583cc0d074444c91a3cb3ca51b288a457a3652b11152a9278a4507575b67b)))
(b 173
(b 156
(k 0x1de8ab314ecf28431d663899e31a2218c4f4da5c3f83fb6d6650a2a569d288a94264a1246825686d9bc7f1dd8ef5)
(b 141
(k 0x319f5223c8fecb2948b4dd0d2cc8d1ba4c8959871150a9a0ee7d244d9638913648d535e2f54a4bb)
(k 0x44c7893697a4a96b0c8b334c72ece940c2458e89a06292f11dd5740c894699a9db6425b3f89a427498e5d85a59f1331cdd7d99a045a0de22427dbc5413bc4c9b31cb498645cadeb11)))
(b 164
(k 0x3c5252ecc10a3a24ad7aa4a4359e5dc44ed)
(k 0x55ccf74c44708a14956f2b622a7bd507095619036c8fe515577697670859d45211e52d40ccf2ed69889822ccf5031bd52230a0e978f27b1197a96690d1db6f1)))))
(b 161
(k 0x1dc2a70b4d8a4acd2d55cc3959b6749f6418295232368a67d242959edb5cd2d3a4c339d3ca99f72f)
(b 173
(b 141
(k 0x1ddeacd54c95a428194a3b9cc97039bd6423d59b4f19b2f1225993a7e888cac88acd2d7a9769491d2cdda1c2f1584ed46d6b446073f)
(b 121
(k 0x3ba767f335574ac4ae1b2d2244fdf7113040a31b9f926699ea709493c69e9b)
(b 136
(k 0x1d84fddecd2b52b3ba3429f534aebe4352d4ed119f98d2f)
(k 0xb33baaf4f444cf25d2f0852355a5b94a4d8fe86831a652b53c8d48a5e2930d53c9713d2f5994f1dc9724c7f64b84192934b966319129793abb))))
(b 176
k0
(b 165
(k 0x70d1c139789a6c34a4db0b386a0e64b86768dcfc0ad7098cbb09b9f926c325e7639a375f10d618c9709f65d92f2f)
(k 0x6dc8d6b4ed2b30d1b059d36764adb2272b3244c970a530d4543183b906d924ca5324bb0d98698c7f386762449ab35211f4b7295b707))))))
(b 161
(b 79
(k 0x25b1d4c46493a6190d489ea8a99e7fad42de728a9f6db)
(b 119
(k 0x46a8c912cc9723ac107759922db)
(b 189
(k 0xdb4e92264a76193452456a30c8525cc915e1c16ae94396e64922469b76f0c32456a3b9824b9b75715d324e92451536cf5c389caccff246de36539324e9474f5ab98c306625291aa3)
(k 0x419bcfd2f4db1b6a306e299f6749936718c1c61a8a93a629935306dc36de0fd9d982a7ae7871fa5b5bcdb298869dc8d36d4687))))
(b 165
(b 182
(k 0x1932d374cf0a5c45b664c84e9073679465daae769920c2c943479708cd1cd0d3a49d3258739)
(k 0x4448889cc44f53ed8627289435b6dd314bd3fced3845f861b4d53434e1c39214acff54ce9ab85ac34db384ff25cbb0bfa5a724bc467f3b))
(b 79
(k 0x3d58749314dd4c44ad864b97e679d311012f4595bd5badb)
(b 199
(k 0x3b52d52409e975391e61d9c769fe7497e6ed6c599ba5fa62db07ab6cc3299825a99616661e8c4f32cc609eb51dcbf1c47ab6d2f2b)
(b 211
(k 0x29d7b3a42ceaa74b346304bb4cdd7f9d230c9125deb2b0976c9766dafcc9)
(k 0x4b87fc35213ece988a9e5cc2427f8ace2cd0dd7f92e8a8ef2b9d843c6c43bd48525ccd2fd156de1c2d4db4392d36ccb222973257e5b)))))))))⟩⟩,
⟨⟨(b 131
(b 154
(k 0x18294b4c26e3a27f3b3651d257115ca6260c052346cf53e44d89594b112a49d4e4d3609ce5780d28d304eb959ce44a3c8347cc70be8aa3a96ab2a2a3e879fe85a6cd35d9aef7)
(k 0x85b8cee9d608fe8c9566ba3a11d85ae5ce4d84c5114a5fec134d1d3e4c50c780863bacb9819c6ef2bc444d6628fe6b9565781e6aa96b3d03253154c49d1278193688bfcd360bde56a5))
(b 123
(b 161
(b 169
(b 112
(b 176
(k 0x2669ba2cd948ce9137294ae3d9376c8d74ddd33b202c387495e6e6ba4675cac9ba466ba7b1b)
(b 180
(k 0x13a45974d94dd1b11b3d9325d9b243963231765b9b248c04116574d9bea5)
(k 0x23b033a4d32ecff41d3d4941f5de278be9d82a9ec8d12d1e2473735e373906d2dd36a2a2a7faba6c87748836a6cd71dd4a0db254752b46dd331)))
(k 0x131369dea538d3934c811112228d9de819b5011dd193fd9e7581ed4b6b21d230a58cbad016cadc2468f4ea3643a1677ac4c5232b59aa3e8b617962439367f9d212d8eb54551a50123a9b3a53abb))
(b 154
(k 0x8aacd0f42c9893a4094ad305dbf4b74da166ac748aa3a9da52262b34a56d4dc044766e59e36a9a3e93a16166d721c9b2a4bb9d8b74741f4e25dacca93ae5711)
(b 134
(k 0x2226d2dc87204b12351925636aec23c96b4a1e398da4088ec1d2d5751504b8a9dea9a57315d94a9d)
(b 114
(k 0x27235b8d1f3fcc54653b05d8da59b64ae9b111ba90e5998a22dfe8a88ccee5a7ca368d09cb3d69889ea8a9fec128a8aa5a7e9fe7ca1688a36eb)
(k 0x8d6c9ac9d26c711b26798a759324893a1458cb646d4752538acc3c8ee7f85465311454ff67820486ef1b49b4e9a6c1)))))
(b 157
(b 134
(k 0x5f48c08dcad72f536a62264b7769c2409770104e933215c9e28397611582ae672eb0a9b8c7d4e89ea9)
(b 169
(b 155
(k 0x2924ec85192ec918405b3655654d8c9a69ea6a78cad15081536425dc3c22abb3c535264fa83ce41e56e528a23a8364811fadc9d2c4a59d97703)
(k 0x553b8dab32ec20e9595c919885bcad0f0fabb0b74295e3301))
(b 114
(b 155
(k 0x484fa1fe778ca127ea2a36acc8cc3cbb1b29a8da0d93ec86a6469fa5dc0c0db03a491a7f9766c84ee02d92ed235a6332b)
(k 0x8d13f1ee7683977013041f4ee09f98617354ad2312b3ba33016c87d60835ac51aa9))
(k 0xc12a5230ee81932878daeb0369c4969fec13660213a28ca43fd0299454b33647faa5d72b))))
(b 116
(k 0x3ac10f636ea766fc450341c21e231d38c475b2939c67fadc8ab54a49d69da6a94a5e5484dc0d29051b8ab24c9372d305352cd1d809aae9)
(b 107
k0
(b 86
(k 0x1010d3528a9ba4d543a0a24294ba4dd264c5758f61371d355be4a4a526cd580ae4a112b48cfe3d9d66f88acfce980936b7)
(b 76
(b 114
(k 0x7f439be9c93646acc4864685b8c909be2567f11d214148d3550f1d49c446766f9aa4c91b01)
(k 0x20651c046f9360879dcace35284ca5a8ac04d338daab9046dbe7b121918ba6289db651b3162287828de07b88a1c90bac90b7d4a8089a9c499475d2b3))
(k 0x11d52a1d011114851d524e143925454dd41d117593b4ae02b307f43a024dadc48490c74dd38cd34d4c5439d28281bea66ea0e70a6a8898a69acdd61159dba6024f37cd5)))))))
(b 115
(b 157
(b 155
k0
(b 167
k0
(b 173
(k 0xa9b04b74b53504ecb662a2a820ef4f2253d2ae42d5098a753d8a9754c54d565334f535908a4c75353554d5665b05)
(k 0x1aa6ba770724c38e425b91d2728aa268d93b074acf56a91d4b52b40ced2760b2f))))
(b 165
(b 143
(b 169
(b 182
(k 0x88a93154b4292855b93a4a850e775321c6f3ece4d50a1a1dce26c77256c240aae8d84da553d2ad611dc9ea9e358a64d9b6a721)
(k 0x6ba9c84bb4949fc44243034469ec5090cd52d46e065588a967531bd3b9ca1f130da8781bcee05a44692bcc520672d3))
(b 134
(k 0x12d44cd3484132ed4550a3c8185a66d90c743296e90889c45074755647536b3)
(k 0x7d2ac7703cc0d5943ea6375663782750236d4d2d444ab2563a9b10e27313474486268e967112a87775855a651d11c7753ce73190147536b7)))
(b 169
k0
(b 173
(b 184
(k 0x292a512b529265490ed326c31ed5a1937290a9608a96a89d3e52d4d8a0a92a51d3591249340d354445b9364a93248ada449aaabcb4c753)
(k 0x2531552cac18fa9ca4955065a60ba42871594a92a08a9a67292ed4996966d5))
(k 0x2425b9ab11474f90b73391e0d58ec852b498de4d890a67114b425a90c46667cb553941d0f2f3a494a7ea4a6a4d85d8fd534a5d21b52d4a4676a91f01))))
(b 143
(b 169
(k 0x2cc8f404e94742bf119c9d2286a7ce5218ec6c237214b63a9f98a80a22b19d30b052a2c6d59a5a3eac6525317485b9236d3141aecf83222b355e733b)
(k 0x10759a6d0f2dd1d44d010486769bc46264450b4ee028d9eae9))
(k 0x74c4cf141d1b))))
(b 165
k0
(b 135
(b 161
(b 111
(k 0x11b1de37a364786705274a922254826cdf1b8ea8aac9027583797c8789ba40ea5d1b5112b847c553b44cb38714da223591f758da46df2b33790ed5)
(b 114
(k 0x38d138d9ec5f314870daef09b409323d881a1ceb3fd1312d19cf675c44c536cac1371b6c91a7789cced1b03b6c9d64d91b3f8f8ce519ce15c7f19c632368aa629ca068c9ff1f39e56a9)
(k 0x1b4a53160a31a7e038d247d88aa53174837a226d6a922b3)))
(k 0x1dcf5599d2959fea93e50521c8290e13982ade461194cac4a507d5191659a0e4cadcd5758b32a678847e7eb34aca375a46b71c46309ca2cf559b5552ef))
(b 169
(k 0x2bacd36439d28889647d9c8ea770955c05f17d7d6629e8f9bc2333b47eb7674d812337a6d675b42d3b50df213b8ca6688a468dacdd6f7)
(b 161
(b 134
(k 0x237150b63f9d6263011028ea03191b53642c6d25a75110571b51a418d64388d3f82fc649b42cf541cea08b2f90e20c64e72ac8f0ba0312ec64e21791e2091a9b1b4deb3)
(k 0xbe8d20291a7eb3a4e9ba3a48e3e85894c6d0b75880c6d1f42d360a4c6d668759d3f17c225663fa6e22e9))
(k 0x839c5665ba029b04fe3301485669ca3ad54243fa1226e1643a3e8d9eae9)))))))),
(b 113
(b 116
(b 124
(b 78
(k 0x1fa6723c7f2f48b21e539ccf323a96a1e2d8e69b)
(k 0x67a2d3f16c7f26c8f2cc5391e798e64d835a9c730e69b23e7e164a74fc730ce9b3cc8f94a3416d1e458c20c2a723c9714509166524d9f41c745339de87a54308f64a9369d))
(b 79
(k 0xa325c6b424ff26cdd29cf3136558b73a51a538605f67489569448e2cf06b44867a254e28afb5e8972f44f46d369d)
(k 0x13aff46c4593a4b95644ba425dd27d364b30349ec7f1c53a518fa1f56696b541fd46459fe3a52eb7052e2e712781bc543d93c6716d3a19e749a4894b9b29b)))
(b 136
(b 179
(k 0x8b50d4b15377993092ad1b11b529eaa5b5c55c8b77996e70b21fc8b5ba22559422348352881d4c733d48b2367aa97113241cd3a46a966496522bd17a81a1e9d9c63e83993abd8d9669b)
(k 0x17a7354c9b0c248a127191e4dcfc0dc8d4a5224a93a5594a18187a44e7424e6374971cd370d05ec3c9122cd24d843e7e4eaf48f0915ea6cef4984eaf49b39de2c9))
(b 96
(b 124
(k 0x10f04dc3dfa819e2989e6f73bc4fdfa7da4a81c243ccd2819060912192f297e9371b)
(k 0x1f6d329799ab153c8fd749a67d9baa31d27fa5c11f173e956349f602d8f62a74ca5033edfa6e9e250a443ccd237a16779fa252fd3fd25545153ea0623650d1515494dd3f52212e279a4f116d369d))
(b 91
(b 179
(k 0x4952264af54b23ca74dcef46cf31618aa7aa59d27aa5a69c244651e4e8fa55a9e539a6798a1af4f3426527abfc1a4cf528e63e84551abd23d3b374b33d4ab00f57a8334d2d2311)
(k 0x10d5e91e41a447d294b70bd7099ec93ec3bdce13792a9e911927db3ce93c51b5e9cc3fe4a949ea88a2af3))
(k 0x518b27d2943e9e652a1a9d1253e9561564f798b32761a912dc97282156691c47d2cc1a54e2c87e49a464a0ef3993687a7f197891b495fac9)))))
(b 117
(b 124
(b 116
(b 92
(k 0x5390c38a6c370d69d4a5030858ba2c495c68e9d28199c73a2e9fa06879163dccf1b9fc1ac7e91848e5238c3e5a071878fc43cd6f746c9f48e9273)
(k 0x4d9cc7502ca6c631c61e13719679de852744d8ea4e8d60e26b1852d1a4511034d8c239c8d427f))
(b 136
(b 99
(k 0x492dc14d269119c7f1641e5ee229c68ea140d7533c8453291a3993aa1)
(k 0x85069558b25b91e5288f498654750a13c293538b846450dc6f22c73509fc195263c8b225b0d5051d10f30a3b4922d0a41d154a5033486b1fc3722c73275428d))
(k 0x4543c7f26242acaada12ab9ab254ec19ee92c8e69680f2cf8da4a451d485235369f07aa8e913bc7f5389118c7126c9d235ee29f451fe3ae1)))
(b 136
(b 99
(k 0x13f5da147319c7924423291429e28ea069499e2253b0d02249e453f8f21745343c674a4e348853174bb1151d10f476d71939d0a0abb9e1e7c914f71037094d3b17)
(b 114
(k 0x1538ec648b0c28c8e6429567aa521ea30934ab216927f)
(b 104
(k 0x11a85a0bdca4a525593a1491a11587a8c43e227f2754571c5d1d)
(k 0x1cd434755c5c4a4ca0a130aac5d1f2f5292858b9fc1ce1eae91693a0621e6119ce327c7310f3086e7c9c64f142348ca41a2e2e8d))))
(b 94
(b 91
(k 0x1a62a8d1945d3ec11b0d92a224459e7d9e24b3d43a525469256aa367d9cc444bac08ea228e2252691e93a698f53dc34bfce10679a44a8a87a7ac451b17)
(k 0x3d481a32869a65593a0ab7aa32a709d8aa330334c3d69296bde2e4f1117d9a64e89633c4b10c530dc85222719d2734680de2ea133c699f68c93134cfb9288d7fa22854a5369f))
(b 100
(k 0x1fc3fda6399824fba4e103fdf2f746e2e39a120453cc0c991a459435c2a515770a36849fe9b)
(b 130
(k 0x28aec9f2ac8903a3b8235171140ca35da6212588aec712252d3dcff2ad2939ba45d916176854a473469f64fadc45d0a8c88d1fc8b9f68891174a15769b)
(k 0x8b294e12ed113ecc12341652d5d9ead50c23486922d0a3b96e4c912528f27a93ee9))))))
(b 125
(b 136
(k 0x7f444f72bd0d03fcfd1347a128b9cec9051e227b9fd56f30911f4f74355616d1d3dc731146f40c5914740e6e73a45929b)
(b 96
(k 0x1e536cf28c7d3748b15691354853ec8d91e899e66a88d40e127387bcc4cf40d36c9)
(k 0x79b3cb73ecd545c9b0831f4ab5196e2653622e9b23522107171fcf30488e7377ba06748fe67a369b64a7c3264a888ee7b847b04c93dce7446ce7f883398c1145648a36099f091fc20d47113fe2e8b)))
(b 99
(b 116
(k 0x7ad904f42d4e6c93e3e9c68506f8d8fe8794e9d11b27a4e7988513daa7facc23e4a278713f93e6785990c6f0e27f27636c9)
(b 124
(k 0x3a41e606948fe4e8e24291f1b3c4932842153ef716c49d22878067378ff538c915424987ba3cb6d9)
(k 0x1fe6f3642c9fd0b27c279263e93a55827c9c9745db211146a15193d53e2366c9fe91dbc2471b4ed0bcb96c27e2e91a4a2792e6cd5c2bae14693a8cc9ceeb3)))
(b 179
(b 85
(k 0x48bd4cf214ff31440dc27f90a4f89da5ae13fd257a9ce1c31b93acd150e75b99ebb1478d9ce46d76879ee2071b51d0f1f4e76c91ec9)
(k 0x2cc3b90a6483bacccf33a8f1b2445d922206d53dd66889fe8f0a72cd925b9ce3249149c854693a38a229f))
(b 159
(k 0x8ab248d2cce93d4ef09f8da4e378ee5d9b21eb1b434ff3b08ac74b35d9c2d533cff0fe49d2533cbb3d5668a9ff11)
(b 209
(k 0x1fca50fe7093e46adc953a5113ecd507f92896c098ab5a5e7b91a143254b48f235b2848e2c9061a28fa5b89d12c9f23c2847e3893a679fd92bb)
(b 219
(k 0x176c909f868a493ebb365928d3ed110dc24eb386a36529d28898a5d9f614f251655710fa1a3696aec20c8f1f48528692d9649fc495662747f23cef11b87a4e92a4688acd76d5)
(k 0x14b2d4d4a4ba4bb11a05142b6446cfabb164fe7492ac93ec11ec95d9ea88a12d5)))))))))⟩,
⟨(b 107
(b 85
(b 159
(k 0x4754783d24127addacd66784e5c2b33a4d9a9c44f114944a8a8d9ea69c8c41dc29aa4a919e2959f27e9a67fa3611b9c922b333ca13a6233b)
(b 154
(k 0x127a9a771b88c0c09b93d3e06ac8a7a45a664a5a67a220734d9746f12d2f0b)
(k 0x1034ad2743c384b24bc2c34cef233f441d66958bb3e5274ad233c52e879fa7f90b7a90b3c4f53fcf93f4c570adc4ae0616687bb52d23a4dace958f653c7b78c0e36949fa26d0b41dc209ba7c2deac9)))
(b 99
(b 77
(k 0x3d528cecf1cc890ea13b79e2d1b3f4b6176892947927acc53d0b3188a9da462c89e67a443b97697)
(b 93
(k 0x9eb325c223277992e444973fe56f733c1dd2e3c9230b059489924b879c6ca525d667a9a723)
(k 0x19d3a42966858bcfd065448ba529923c90a6793c7b828acc67966a5326367a9c2698c934c17966428819e53aa51cce1859dc2169d48cf73b9763e9fa97)))
(b 120
(k 0xe91a47d0536169d28cf73fceea52dc079909d2a5444ee11a771f56e97)
(b 92
(k 0x245b24ea1cb325c630795986e7f9dc6780f5a4cfe168d9dd665d9fe48adc40c5e2c859d253b46cee1eb0b4250f3dd1e7eb24256e388a76445fa4ecee0772dacca32ec6319c613251ef3)
(b 176
(k 0x43594a33192f2b33c4ad223e912294ee439764bba409b1b34c895194a3c8e2112d31f4854ec470e2875981798c7122522f3)
(k 0x1bc7d09139b24b70a5379e2859ff2b03798c77649d20b33b992a524441d22448eef3166429224ba1e7671))))))
(b 89
(b 112
(b 197
(b 176
(k 0x8dd2491097a89222d29726d23246929cc14285124b9a64dc85352364bba4584ee4d9fa578d644a320d72f43d3f13cff48e56a5)
(b 173
(k 0x105698bb3546c26a9b8d9a6709bc0ef0526e3670bc4c51074da0a958de8d89b7898a9707781a320775b96d1a44906278e21dd3623f7307fe2d3346c5e9fd3cf913fa79f32b3f4c6a5)
(b 161
(k 0x8954c4f5cd1b1dcfd1237fa1ea4a4a8dbcc119a8a95fe7ca732b3a42a281c6d0f4669e9ea4ab3a6e9183d8fe5641d034752b494b3c64bf05)
(k 0x1394c53d43ce127291bfd253b4fd097a9a46908f34bdc2416370746503))))
(b 176
(b 189
(k 0x295310a598b3e3cec63f9be6f37411705388aa4d8fe9706b48d534e56f51de67ea16828a4c14a57b8fee3)
(k 0x4e6361c6895cd5352d639789ed2d8b4c4e32631b918fef337d0b24651d4b11d2f3f6eea9a6e3dc8f4dd6b42cfdb193d42d8b3dd234dd2e1374f636f771c1438e366ea6e9893684912e9))
(b 169
(b 173
(k 0x26b034649aa8e62a471b0b0cc4b60c73116e9e4851971a944c5fe8ca42d306b369168c89e2993613da9c7d1b48d3f2f9314be5697)
(k 0x2e71b4ac4763625e5647c8cfd11d7ea06a394aa7a568ca0e91b7cd338c4651d53d25a591911971a3b394bc2a31da7ace97aa7318d898c751951d23564e349656f7))
(b 183
(k 0xd37f9fae154d4711d7ea067fa0edf3c429f31315593c51b3d51d3f4e3959d2f7052cfe06769a68d8a5464ed385927f852bb5d27a8a9b8ce1514d312f59103369ea699c2384ef4f316430b)
(k 0x13554d2b13179a572304dbf5be40d197b8a546c7f3f60e4747f3a5213d5071c4c9097afacebb811e8b531dc8da7a4683a6e1749)))))
(b 114
(k 0x8ebb8b69dc6ce10a79b6167e836c551a7481e9946d4d82044b3093229c2cfe9720c11a8537ced3f4f54b8c6c511d828fe90a5e919e2839ea5287ea5d1ae3)
(k 0xa138cdd044a75c66e9a70509d9c71b508b6379bac93a43dd36509c66ea5e445d27ea5c143054e84acdb153a49d1fdc64846d3d422a90bce22916986fba5054448934dbaaf)))
(b 143
(b 97
(k 0x262f782a6c2ece93e8963a8e2908de08f2b912bb3a46f4853646accc506b828e24da94910ed628c5205192ee0a2591d4d882cc4812ec7722d1ab7)
(b 99
(k 0x1128f41406d3bba55edd20cd3294b709b95d0b46d232d93542d054447b20c46e6b3b1eb233f885a37033d5073dd093fcfd216849fa7acacdeb3)
(k 0xbeb3274e9244af414d3314731dc2565559a94b723a4495e4e94a5b895a947f2442231bbbac60db3152c14b7599828f)))
(b 161
(b 97
(b 169
(k 0x2ccb7204c52944467696a3a8fa47770b59d5665193a4c94a6098a4b136528915652312c2f26c1c54a48a3d667b)
(k 0x8d1c51112c12d2245a62359463d99ec14b49b12712d368f982629fe8cadc475363894a4e9465b982e9))
(b 93
(b 112
(k 0x24e798c674a94912dcc91e69ba462b8f611191bccde95881d951148e4e9b11b98a5e91ac655c918ae31a373151d2f2229ca32d32d8a6a8b194f52541dc705)
(k 0x5764aec631e64eb4c489766496e9694ae3))
(b 77
(k 0x12b3cc913a444566648b3234a134cc53fc67959d2a51cc182c5528fa508e6489d2a320c6488cbe4e946d5340d111119ca1ef33f4444aac989691cacff599829b)
(k 0x25657a2c9b2dc8894a95882c2d1f11d1148c830c73b49d2b1067b4d946b3))))
(b 103
k0
(b 173
(b 77
(k 0x912ec8f38cd325ca4922478a4c6cf5236769a67aba4ff444369124baa61f549709ea69c8536b3314c10e325906458c639aa60f931acc1358a2893297959921122ba768385a4cacd36a5)
(k 0x10307d4a699c21b8beb3192829fc2155e5d9425b895a952f4cd1b26d3f49d668f))
(k 0x71c14c148a3ca11cc9d0ff95841ce246acd1ea53243cd7620f2715c2f1dd1b4ac1f0839c60a971071b9fe6f17c83082c45073fced669b))))))),
⟨(b 147
(b 91
(b 179
(b 205
(k 0x1294b4db364a34ccbb3a4506668ca7a7da5b09)
(k 0x24abd141bda5aa2bdd0936c27b65414e9ae887a3294e9e8ac5ac6659ea1fcbd36c32662889a77b43d298ad0c889ee479b284ccc5d55d584bb87a4a96832a54ab2f5196c9d27a855c550f88a673b))
(k 0x27715489f7252ec21f0b5d9ee849e2c91258aa76f352c5eaba13b64c650b43c34c451f5d8bb1949114c9f15b4ad3c42d4f1904ea44d2bd92c1533))
(b 103
(b 141
(k 0x11a4e9f6914a44fe52b704ec962ad52eca5)
(b 101
(k 0x3eba4b70fd8a8bb4a4fd7497c4462af30e9968b1af7433f62a12315a5c5c2464a4997705)
(k 0x4a5fa691bc1e68d275fa5ea0a8c8faf703ec55fa4ea4a1299fc546f52cfb84a54252fd9f88497b15244633747f8bb64102bd74a966c9babb)))
(b 95
(b 136
(k 0x2f42f5ea99a1f17252b725c3f55343cbe9986d90cbd8bb242aeb62f855ced1917e864783f9c57b05)
(b 141
(k 0x970918a93a87966123152870f54d925f064ace5a4e86494c9d374694561f17)
(k 0x1334aace2d92e599228bc240b7252f92e1432529c7d225094896e9f43c415664e9f67996e6e85b29c9d2f50f25c892cd92bb)))
(b 87
(b 136
(k 0x94a54ab64a228ea92fd494a11226d9fa55a964f96684a6717)
(k 0xa54fbd461254dd1178a834c25ea92a8a6e87bca4693ed254a9e250911494fb284f12548887a96a964ac5db6910a5998fd4aaae85a4a3d52912987a545909187a5abac5d256d9e2c9))
(b 94
(k 0x3646d97a4f92a1b65346509254b7251b6f1084a06963fa7631888a849d254bd4f888c552d284dd52db71729622edb255298a8959f9b20dd8bb6e1efd)
(k 0x1172dd152ac92bca72aca53c4a13f49f0be159426d9e29f92527d09364bb2d9fa25f3b3f4d90c98b8d250a4a7eb6e1e9d02da75177b85ec5cc96c9fc223053a5766c94a3f992b3))))))
(b 103
(b 171
(b 160
(k 0x3f4fb2f24fba5353548b11b34bcc22e227e966819d27f87bbf55522d030d2e934d0317)
(b 178
(b 188
(k 0x394f31176a9ca8b2dc6f4d50d4fc255638ba7e79c7450dca2227eb967ea7a66798e52f4fd50e2ef7)
(k 0xbb1e4d94746f22cf75548bad27493345cfd3e84aba57669c44ff2742edd28ba7e9a9354ea6f030e5a3a7f19))
(b 97
(k 0x7bcfc1ef1196a5281b94fb0bb88a5a8dba4ff)
(b 79
(k 0x1034b4db1a5511bcbb4745306e29942284fa868ded90534f8beff05e9a5024f9fe6993ae9)
(k 0x25b1133cfb2741cb193ee8eff095179765e9fe4eba444519475ca9a9aa7d88eb64ff2cd031b27fa2e2e3ecff545114b4b3354c34b)))))
(b 91
(b 159
(k 0x1738d85e4f9de53414dd3d4699767d81557688927153d652651112693a89)
(k 0x1192227ba967f9df170538d8fead9198281e94d1f2ecdd225caa7252db0b78a834ba4ff274f54dc20cc21ea462e11729d0cb3a968ba664e9a5ca494bb3a4b30d29d3160abd))
(b 179
(b 117
(k 0x3ece90913a49d186528ca0af73d41062ca95ee48966d907f50859cbe35ba51a1f6cf3dd1527414caa308d6e936502bb09d308274c2409ccb72994a3d9669f)
(b 105
(k 0xff46cfd3d54b3bc234a69507d2348172a963d8fe77a36bb)
(b 165
(k 0x74aec50ca6d94f414db2969ea9f2244a89493ee91f481364a65d9ea9e9131b020ec24a96d1a929769e9124e87ab04890d91e9d2679127aa0e52f7)
(k 0x3fdde4abdd571b2308fa59a7c4aa3a5da4a0a7297f9ba88841ca4bb274dd225ee599eaf3))))
(b 83
(k 0x5dd9ce520c954dc4997644bcc205ee929c27aa366c9767d9d2fd0897d9aa8c94edb0f7729d25994a176b33a6ce4890620af72ce6ebd)
(b 75
(b 195
(k 0xd92ec3ce226c98c813fc2ee1ead9dea5cbc2ede65ba7c2de3a3e94a59b6d051aa296fd3567e2760a4a5e6f7)
(b 211
(k 0x10547c7aa0af34654b09d7b9763e96e799f6749eafd16e6a9eadb05da5dca529ea748ff2ed25829aabd)
(k 0x1ff1f2f493444205c253cfd5dac68f91213a6ebcd2b2f0fd978be8297a9f3644957a5b94e6aa32a7a3e828bb4a4fd79bdc5d8fa7d94adb)))
(k 0x3e9c2a72549f27e7d8faa7b6c8687d1cc912ccf759ca14650d6da0b37))))))
(b 91
(b 181
(k 0x78cc5114a45d877aecf1299eb572ab092ac4c5417b992599ea1077350531584f5445d21bb293ed11585093d6ab17)
(k 0x49676f53bcbb2225dc14f133c2ad9e4e8889fd4556cef94c5455d1598a5255a2e7a88abbe1267ccc49662679768f8f717b92d1d8756d37425333a652888dd3ed45445413d62eff))
(k 0x3fc9fa3a74672aeb3444cf1cc709760fd9fcbc9fa3855a74911fc7f976b3ab9ec7a97688894a74b37fc5c39a3a7496709)))),
(b 136
(b 112
(b 176
(k 0x1492248d184992ec912ea44976838728a937309227d0210e4fa48932b7)
(k 0x5a60e9ccfd0347483c8483a7295a067489b9f52790a26eb13923a06899c24e60e97a3b0513b90a061d68f48d013842ee02898a9360fab72347126e3b49))
(b 182
(k 0x7f1b5324aae54923496ab23ea0a468c7a49da0f7ac9daa49c4cf20536a512188a822e93625b1126d761f6720db2b1dca518c8726c79a49dab7)
(b 167
(k 0x11b2513bacc552b052ba5d646a562cb3f4dca456499295299f91b110e95d9da136a52643e932b7256b216536a8d1b2d0b7478ee5d8a51e5363889b4691349)
(k 0x5bc550b41c235464c81c537592354a1029b1f418cda5da0e65134795bc444b54a252952e4bb54dd688a0a111719d73d153aca72773b56f13))))
(b 112
(b 154
(k 0x13576a4b0b474d3090a4471474ff6991a10949e1691ced1d769dc44a824daec0eb44c0e6a1d671909ee92a3a6d)
(b 163
(b 81
(k 0x2861fbac3563a75d4c566430b1ea90a7283c8c4851d41d1529423d5a127f8839d5373b)
(k 0x8ec14eb234ff0de9b3541c58e5ba0e2f883c153b1c48d3ad124d471474b74d9aa6d1122996e24e6f474a53145d4853663))
(b 199
(b 64
(k 0x14934c4d62a92a0227727455135c60eed1358aa26818c548d1383ce49c8c648cc56553536c84508fa3d8e24d91e2e4c5369121129b14ca123cc60c6b92949317230974ed234ef11)
(b 46
(k 0xb7ce5ff3b40d491353adda8297691a930735420e7d564da159a9cedd6699ab2102b975425289a18d1218c5d38830d44174fe77494fa4e5253fd3518421cfa89354c514d52adcdb11)
(k 0x759f49b1159ca0680832a2461889aabb1c4469424796e69a26719120be7138c3b2768f8898a6307d4d846a6d099d876c2d3348d21759aa06548b4c411f48d26e2277)))
(b 208
(k 0x750f44d1f41ec7d88a12938411f56f7593677044c44fa759aabb09ccecd39aa4a5d848ee649ce60a24f1d3b525486926a831a244f2dced1b471294990a130aee2255)
(k 0x5c6768ec54d30e63b91a3e912369ff1111d91a6a75a26629267f8c548d358389ad6d534ad6f5e439ebeb3a6e31d262339)))))
(b 130
(b 82
(k 0x4b6028eaa290c45253ad0306d88a3a90a4f491112e9d63e8da6fa761b63b3912a255114d88e2549a38a926081fd4a31254fa23a953fd1a0fe60a94db29)
(b 154
(k 0x15994c2c9c91a2265276c4c177039aa4a1372d3ad59949830109b80a72a4a431d)
(b 190
(k 0x14d85ca488a6eac94a90877949db1304ad64a188ada2891ae31ee5da6a8184aaa5dab89355656d144ed284992ee53011765b8da3ea921894a94a420495bc45294852b1d)
(b 199
(b 46
(k 0x76a722894a94e048aa6a76a4281db42ed3640d15485115b84aac31506d71c44ff4854b590949c67682a4288a929c85d3b4c6a1)
(k 0x1131da09b290c68d2ec897198f1137d0b4ed273ac235ea28495234bb94894a34a12ee2301))
(k 0x4d1f4a5525211d49547426e3a939c6bb)))))
(b 103
(b 154
(k 0x4dca913d369023b95212b214a5a65dbad2f4154f4749b38c3b4bb3ae5aa49824d894a549b2251b01)
(b 82
(k 0x8a9fe629c7113dd0147434dfe818ff4bd2347673051293e8949c6a5244b7474c5368c749095969829c8446268e9dcfaa487718cdf2243948c99698e3424534748926cdb21)
(b 190
(k 0x8895438e2269a4e89a02f52540c6e394837a3cfa0ab11265a646a44bb048b8e6a5da5e4ca9a939d67b91a4851162848ca52b54e022de3a6d)
(k 0x36c4493494524d34896e759427691a60c5494bfc16f1d3d4da50a2669a42205137fd4490a0e20e899b52734e2a3adfe48deaf9))))
(b 154
(k 0x77488f2a522481699770b12948a1e8ac045b9124ac7539)
(b 82
(b 184
(k 0x14f38d134744d0c15493b14d2a739f49d9c683ab2137495663a6aa26449b40fca62f9bed3)
(k 0x4448093b5652936922899a71543c44692898fa4881b5373344e52879a6f511171a269da3b3907d4aab2268ba4e6264a5a6ff))
(b 94
(k 0x25a8f2520da3f4ce227ca0e2b32d85b8c1dc9b9f86d1f65a76c04409fe8a8ca389521c31137d0b969aad3)
(k 0x2b28eadc8908152932249120c59dadc9b3e52d2249936bd4d3184564c229e61629f211190985a6ff))))))))⟩⟩⟩⟩,
⟨⟨⟨(b 197
(b 136
(b 104
(k 0x12259c34ed41c853e5153fcf5474290dc7d22c49de68a8ed7f8891a477165eabf)
(b 119
(k 0xee7f65a6e3910c3fa46f551553224868b6678ee349125d)
(b 124
(k 0x1f30d28ef35652335c9339c86a923dac2219ae73ab2f10d7939f30310b4ac7d51daef5)
(k 0x8735d0d02ca256642b344339cbd32c21ef1709fea28c786ab4933d43852710c853b58e739566e89e7a843e92f13b4ff3d45d24d7a91))))
(b 166
(k 0x7b59996bf31ce12f4d3139799065f9eb2315a931195f9da5e93aa5)
(b 156
(k 0x1c2851e4a53d418d8e26a5d24dea911fa14b271848943d2dae878b8672679d220cd740d394951924deab3)
(b 146
(k 0x1eaf335c7ea62798728ca0617af97acd43254e8190a4e916a51497a9666481857aad063869fa5eb248b3ce72f1)
(k 0x3243d5036b864b9cb3464d33a4fd28e2457e919065697a6bbd4f192a7c930e79c90a69a8a8a9ba81881c6c78b9d1924d9274aeca5)))))
(b 211
(b 119
(k 0x1079cb9d2740ce91392caa674a529391265895529baf712259bb498aaa2d8f989a52106ad27cbd32e4ed9030ce626529ba94bfc6c9ba459ee5e93e7f852b654748c51e4a9f3c626f5)
(b 135
(k 0x7aadc385265393e748ee47827bb4f55299a73acc0ec2727c4f4894abd2ec1fcf56ca4a4a9763d5cec909cc0dc24e5cea3a129494a749fead)
(b 123
(b 81
(k 0x4ea94851e4691f4b70a64eab4931fcc9)
(k 0xbd1fc7d334a519ca32b44a4ff489664c529648528dccb19cff1ba7a9927f0f129506ad6c96419dfa5e91e518febb1273d4674891e5e96e5291d364bb3dcbd648949e238a8e7fb84a5569ba63))
(b 117
(b 175
(k 0xff3b42e7390e66a749e291926bb2942154a309123d9fed9)
(k 0x73a453f18cb7294ad08b2999215ace9304ecd4a53387e22dce478ad1dcd9214c90f72ca2c9f7ca0c122ff3a5393099a3494a05989a45eaa3))
(k 0x13f4f27e4f94c2256683013e72ef649668d8e76c92a3f4f942c6b39d2323d770f28c29827d1ca3033bbd92474e94e55a8384a564799acb)))))
(b 204
(b 136
(b 187
(k 0x2446735c5b2ecbf13cb322c64966770f5778599dd4a3d92644a46cd122799ce9f085a0dae3b9423d9cead1e6779067399ecb0f16494a5f99e107033c50d3dd22286f13dd2351e1ebd)
(b 157
(k 0x112f932c0b30d226c23cceec721ee72ac2470d46ca554e1ebfa527aaf52b)
(b 182
(k 0x16ba1c3ced0a56397aacbdd0314f85a56658bd73aa6f9)
(k 0x48c0c495f28aa1e649641232b7a91221a894ade6559ee73b74788a2659155288db5d2b219153ccf9a98774accb2b4495f287af4b27387bc54f335ce73c50b31))))
(b 116
(k 0x892142261e7985e9855a208e63499e9d0309f51256a8ab320e9a9e22881cdde59b1dc23c5cec934cdd)
(b 146
(k 0x31ca3077295f29d32cb722c49d156393a0f163a6b2735cab3bdea910bd48895b1cf729ddea2b2426af5939e67c9de2c9fab3)
(b 156
(k 0x1eaef43d0a30ab4bf14a5b98e5e90a910bd31b3c3d91224f2d52838cd525655593bdeab3)
(k 0x3d41f2f5488f24293a3f9460719c9eacd599a667c943265a7a99e6e8c751c0b27d239c9ae514cb27ccf34e4a0b3639dca33bd0f33c2b68a67a1e48946bd374b2f7)))))
(b 156
(b 112
(k 0x296c285564610a57cc9d3144c4f2b293a6aa7a8ef5)
(k 0x3f5d2a33fc7d0f4569e50f2dca50ff5faa677a4ed90e63c87a56b3c2dc7b384d3568d95299e850f53189e529e2709a65b9164f83d47a8b3649f214a534d7a91))
(b 160
(k 0xbf93916f728c9146c4955a4899259a7c899a645bfc56a8e539329c93959916e12b26e85aa99de2464e9490ad9)
(b 196
(k 0xcf7490b092ccbb3650f28e74a1a93a46f734c879464f99e4a966fd0fd215c2449cef1226709a6ff)
(k 0xf7424d33e414ad978a1a879d292852d3d2b35d233a5473c5ef31052d35ee739de848913c4c970869a15ff193f42ecc9255fa14b37424fd7b9b234dff29))))))),
(b 161
(b 124
(b 122
(k 0x549f28b9171f4743588dd2552bbaae9b92d8ba264e9fc2627958a36459ea2775381a528d1628da167ca2e73818acc7f19cde206791f48554883ccd035152d3e6769b)
(b 157
(k 0x46d194a52b2a52318d0b0a98d8f285c7cff44c44e6ed5)
(b 107
(k 0x26c4da168ca2e91a0f3111b85c74f111a9da3e3d9628da4713)
(k 0xf128ca501b7c8963fac412536ab8fe67896aacb13e48b89a8424b49355175891f7f8216b146cf26f2963a22c9b56547295234646b9d8431ec52be51b22e26b3))))
(b 134
(b 112
(b 176
(k 0x4ed514543c8fa71a273925c89ba4bb2ac4da629d9623da8e149389575107bc09633971a2e4ba271b)
(k 0x8dc54247254dd31475138395951d9744d232c430a762b39294e92763ebd458a62aca264ad17919369d835cac8b51c7b26d23574de5143149459545151154b19))
(k 0xfab72ad13214e93d48d465313bcc72ec1f2a3589064b9de5595e63a7491))
(b 154
(k 0xf7374ba62b71174682ea5cf52724592e51a37114c56e57c4c98a7692a924d9fe26f334ac7b48ca955d1f266a5a364bcc45be6e98c4c2267d8daa2a4a668acee22b3)
(b 159
(k 0x5ba6278a0e8ab649d3144751598a268d9fe226b73fd372944e5678ea269dc6e22b3)
(b 179
(k 0xc5445ea44c44e22aca8a8e9fdb2b7234ff08d1394b51b88a3ee35bb3c8505d3fa449b274149629e56e8da4644d1d4951552852c74c546d234d862ce4a544e22b3)
(b 114
(b 112
(k 0x23ac53651b5249b3fd190ff4e4f23fd39458f69d91d8aa9311)
(k 0x38e6ef51477a92e7f24422dc65484bc44a144c2caa4fe25b113d4ff46b3c6326c44cfe549de8c9360634bc7451ad2aba728db8e22d9))
(k 0x13ba2c0d1d13b38c64fa47812cf27d888e33e50345536b3)))))))
(b 157
(b 134
(b 173
(k 0x51dea36a4289976379dab91ea8eb252339c8a873a74c92ae42a094f44deab3)
(k 0xa3a2a90967533c4273475c92e42a4246c1e4a1549129b97230a633928e918f31d64828f1b36d25312ed13091b9cf23d92e4593548e373959c1cf5))
(b 159
(k 0xba9166cccc39d668e88daccc9366770b3fd0944d23)
(b 124
(k 0x4cd1b4752b54c1470dcee39d24fe4388f0b3fd0944d230a9818b34ed4721cc7859394a4b144c87839fe8d)
(k 0x89ae44b60671a3a4b9c44ecb12e4ab859fd23043d24af819a32b23420f2181a328a9fe2366cd251f4b6168991ab7))))
(b 112
(b 170
(b 184
(k 0x11b3cd245ac9b64a933144488b028b8fe58845e927d464e2273492ac7d465373b)
(k 0x46cc93cd6754cff5751702fc6e764451322691a233b7980f29b6496eae9233b4c5138b923123a4aa68bc751155448c871322c1be3648cf979a3289aa6072798bcedab39))
(b 176
(b 159
(k 0x1211399d873939522733b2a5170fdec4bcbb45e726c9d2a793954521242e99d93c49cd5a9a160fb214e6764c9766ca2e7f09ca2e5ea0a7a9b98a98abe139b3c74a4a73559da271b)
(k 0x2dcd52562f7276a9364ed4f90a6679038d569295a2652a431b11b45d579da6697917595591ac9793ba4565d2a7a625d936ff))
(k 0x2744ad136a88ca4e9dd8c1f4c5334845264e9dc6c55e2693a9298a768d9fe2ef94bcff09d1c6760e245b0e4d93a8dc85eab18c97fa3b0b)))
(b 122
(k 0x36a649d0bdc6c6f3f9e27a9fec947497)
(b 177
(k 0x7d354e92948b33c9125caf13b3e50b3f9392859e3692eb70635b854cff1142c9141cff54ae41bdaa968c2419168f9d21fea94e48b41d1ac9)
(k 0x5bbd4ff4a53946511147366169893a4892183896b25fea93a49713b42ce93f92e4e99f1d))))))⟩,
⟨(b 99
(b 165
(k 0x28f1b4dd1d4b511050b263674a5b651298da12839e69fa6a5aa168ed3d27078bee3688b3c28ef58da1e888911e62a93a5a83aac24b153265288a4f0d)
(b 117
(k 0x990e62e846222fb4a5196783c94ce749a44c103f91592448ea39a84bb1062e8f2448c6338d29d119539fe4c8c971a227b9b285)
(b 125
(k 0xe64f16c214ae298b6171fd0b3e450a46858e6a3a3638cf951d0a2f0ab3499e3f9f2498b62173751cf34291c7c9dc3a4e66ea4e6c992e7)
(b 101
(k 0x11933ce32eca13cc53d0a39adea39e65d942718bc53ce6338b60b72553e8e3ddccf119e429e62da9c3c9425d90a869e2e7)
(b 85
(k 0x46cb5a6e0870d46d6b48cf7a79266704dd4f41cee1af902892e9ebfacea29e23bc2c7b26e9da4ee7)
(b 173
(k 0x236c92144f4353b3fd5703e90a47928435c22ddc5193fd11178e7370a78b6470f874a8fa11cc5e0e6e93ba1b0919287a4ee7)
(k 0x19c831dc20f16538ce3c8eee324c4258338d7351ca60ef9738c325c66ad3d6729ccf1b4dce7)))))))
(b 159
(b 176
(k 0x92bd51510a5ae2a5d9fe9f3a4285ea0fe2a7f9d2cb08b5daca869574b176558a4d968298a7aa1c6c1c6791f897a2ae31563bd1d1b7a966fd0898dab2399fa48996cf)
(b 134
(k 0xa7c54b33a45d9e23bc6ca12247ebec64ae2aa97614f929131b4dd2352dd2a3ca49aa7a89a4e91a52f5)
(k 0x50d3e369ba469399c1de3691a4edf50d4739c779ea12b2932ca1224ef4c62a7f834a54890ed432847894267a0e36b51fe7a93274885374e93493a0693d62a85375251e4e73a49d3e99ec1)))
(b 134
(b 79
(k 0x50a44e93d48513c7f52cef43492c253710f859d2e708b5095e3c88d995231152221e3f42af48a84a47f1b495d2a8af68684a4c253a5483285928890a1479ac6d434dd2f49d29445eafd)
(b 199
(k 0x19cfa9524c89214222e92cd7692a9e215157ea8652c9d21612774dc2b8fe2786e8307b44c7e77a16868214f7977e86705d9fe370b52cfda7a9c3c992284934885da231542932bd)
(b 209
(k 0x1bc7f2143742496a4e77b9c3c9266497625b5543ca3428e2bd)
(k 0x12574a55ce4289d214993b848d2cf53257a5987eba4f92ccef1bc8b4184ab9c931bc7f2263fa0c24dd23c9925daf42457aa39de11592d3e1693a9617a6714c858da9ece4b))))
(b 124
(b 113
(k 0x8339ce31f49d094bf67e73a547122c93)
(b 85
(k 0x38c234dd133f473aa69fa0d3b02099c7351ece21473a99ce9d919214a12ae7ea7069259265d90a50811542df1ee7ebd)
(k 0x1193e8ea59a9c1cd7a3e9067e9cea1013d4f4f19cfd9f807e8b39a8414335b09c2988d29107e9cd312989617a26849ce952165a71)))
(b 154
(b 79
(k 0x55c94bb091698fe41912225765e9572d4243f556b511da09564c8f2679fe1f63d1e64a98b0452cbb5e9c673a3711)
(b 84
(k 0xa7a2673a4c53dc653a2673c944a511544c23fa2a59aec2d69625aea5d9ba929eafd)
(k 0x88a64952ec9d08b2549d3d58239cbd2acfe5ad9c891115ea6e41a127a9cf53182448fe4985ad452a4953b3f063539c6849ce5e93a5591b18dfa91)))
(b 164
(k 0x2ecdd3f49d182a9abaf50a7678cf12d3739ce33f4fe1e2e33f56a9124a5a9fe6048543cf546c92bfc95515826e843d9ebd27efd39d0938cf54962273)
(k 0xa79fcece3310dd070bd4293a3291273a0e3e9567e9fc719fab5044bf5199f9ce2cc3d1f54e63))))))),
(b 179
(b 91
(k 0x8746c21e1a5194a60caca70fea1a728282ad23152cd3357d4d95831e34a548490c7c9b4acf39dad43994324d2f46d3b488c699936bd13b50c5254b3346d22cb)
(b 136
(b 117
(k 0x2344cd3f3f87951a9446ecaac93f46eaa91)
(k 0x48cac1e5565494a5393e08d4ed56775649b29ca928c51d56acade5487951dac16ef651a7cfebf2bc5ad5695a869f899a9546292aa9fd59292acbf49f4ad22b5))
(b 101
(b 103
(k 0xb58fcfa48ad44e4ca11a612041dcfe79559374e48d4553544afd1b12d4e6a617e529349116e6e22a48dee86bd)
(k 0x5b2f47329caf304cb3cd1f2a41e64296a4e50afc489064da3e49ce94b5396b9e65485f67c5b49c20d1a3e9363b8ff6f47d7eb3))
(k 0x498b69fad4bd17a90a66b59565798a9591ea335c85))))
(b 119
(b 101
(k 0xa148c7f244a356c0db3b5ad2392a8f053c428566928fe48946153474352f78c4c16ebe5bd5967d2158d7754d5f0bd26959b5a8e6e898b3245219789dcd4b91fcb33cca354cfb4168efd)
(b 121
(k 0x4cca32641fe6632aacb33cd250da48952599364190253932314872ccb7cec992d556fd15b185f6558fa22b5f56cb7cbd330fa2927d984914390239933477ea4e8f851dfa65a1ca92654d495e6a1)
(b 141
(b 112
(k 0x2250e498fec7132498a1439463fc4ca91064496a3e9321127d234ab1e4912650efd)
(k 0x9fbf52314299843a867e4c843b1d258295291a3e1e4c1184812643ec7d31956a189a8c296b255a5a54a4a1f66350a0a6392f4dc10d425596b5f29421e6e9faa452a8eb7a7f3b265fa91))
(k 0x264ab24c8d0a31de57334152531c638d249a4a91129529024491a9da5e234794b5322cb294cd2f4b522fd))))
(b 125
(k 0x52c86830946c73090a949f24e12b91fc8994a8f9d23990e4da2c10afb579564d942c312144e4a1563f9dc852849328e8fa5eafc86665489fbed1f78a445c84c9dc2a4fa4da858649bccc7)
(b 107
(b 159
(k 0x12b2e4b31fcfd2d49f246272a11ac914947f2ae565dca14be362c7475dd6b50cb557dfac3)
(k 0x1872b36d3f294a116a91a5647b032504fde2878689130ca32853f7d9d31331c22d4a439363490d7898614adb639431b09197890d4cb30a3af9673f46d3b51db609ca1c737dcbd86fd))
(b 113
(b 159
(k 0x24259a5e30bf4639228b1fca128c25e8f639464d9564f9294dc874bdfac3)
(b 169
(k 0x3f67f5f48d474ecaf9b2a6a8eb790243a4cd731c8b)
(k 0x99a6ca5245250a3959226c9861f7256d916874a415f6dcfd434dd575dc9327cc390a5e122d92954d09cb6cfa6313b41b0c9f8684bdb6870b7a7edb48cedf6fd)))
(b 101
(k 0x4dc6cc5146488be8293639af4873cc47e764da4218d5f7d9462852526cfd799d2c32127e8fb484f33f65e94a0a0befd3a48726d051824da3e49bce76b9)
(b 95
(k 0x2567eae4b329cbd10a459565994e6bced4748cdb)
(k 0x4cb0cc73cd294ec4596679a46519b21b533484435218d98255a2d720a163bcc929b6a326cf14cc31caab29663b9824286d2648f1f55e155564acab3ed432f61a1cd7))))))))⟩⟩,
⟨⟨(b 103
(b 160
(b 179
(k 0x3bcbd3649b3f4488fa9f2523e9129593a8c97a4d8bd3f54b4a5334adf681)
(k 0x40a56b7444f14955d52456622168d22691a4e87d4e5fa1f64b0d2849ea5694a7286a4650a3213f84e064afb15f4594305))
(b 142
(k 0x692462f294dd0525c8ba6e9992e94bec4893a269294e408f1744a74bd34c3409b31a049516e6617a8126cfb2562ea5)
(b 178
(k 0x5b1f5452844d22e929429d02569efd958b7295331fcdb4967e14748a66fd7987796cbd4449b13467e96a3a7ea7bf62f29)
(k 0x3652d0d996a5cfb026d3b453d91252a1b051663c9024a9425d91a448c2182871f44a9365d8c27b2841a61a8b9e250a253b39))))
(b 159
(b 178
(k 0x1173309d8b9fccb27cfd2844a4d26ea1a4499245834b1c5f2253ac318e0a99fbf47b22d1794a8a6594291)
(k 0x324fd09b64c352347d252cc8ea4b054fc869161870d3f49b648c33f5175150508b30cd30d4ea220a12eda71111f0d415174949f5999739))
(b 87
(b 179
(k 0x156a543422b451fd4a8b184272878694a7aacc6ca96a287a3ed293bdba0819fca5494c62a2228b3f54b4945b652aaa6ea2a05ea91)
(b 199
(k 0x9b25ca53eca135425a9cbf4f186acc4467a78a5a8a9423ee4a6ca524bd2545440ca53741dfa91)
(k 0x52a63674b479272b334c4d8c23f9160fefd26cc76c8b7a1c9b1646131d661fb2d574c7464a2a3e9b9def12929791a98a526eccd230d27209186cbd11495eafb)))
(b 71
(b 199
(k 0xd91453f9de9d37486accc309592b244a8b644942910918b96e6492e78a727daa443430c4e4b9661e952fd34ccb515171883d5f69130cd247d39508c325ccb23cb69b)
(b 207
(k 0x21b2531cfb4e448a1a16d92599864ba6c86966619b2a29ba96845e7d871fe2a77cac77894a447f3bcd38a96622e73170489170b2f58e4d9423f92f05)
(k 0x26c30d3626e66abc34a131c7aa6622d8e4a92e509bb2b15b92c144e56682a2ab18c1778fe99c5c1170d3ed0e0c99cbc515494fd3be56998b1c54b34b5734ce2f2f)))
(b 183
(b 91
(k 0xa7c945ed3678c34c74cc305e299aa26ecac3d64b0522a3bc9126dba59a6717)
(k 0x14d95a5c9d45c21b7b2dade95a0a19966649862257356d3b14a489932b41486272f13252545e7e7b142ab976999666187acec9f2da2e9b))
(b 191
(b 55
(k 0x22eb3061c352ac91fa78a44122fd86a2a649f622a4aa44b38b9ec3d64a859f65da3a83a2a1eaf19594b42cb34cd7b3be2e8b)
(k 0x86bd41fa8bbee7277a74d92dc1869d6397677a2e7eb2431ede21ad94c519495073d9f69124a7d90e22b4530e56779393d57b3be2e8b))
(k 0x13afd61c34b71e47ea5c8f0fd8692e911393f48130cbb4e9ea6c8275872545d922552530cf13f4f5364a1489ec2d85f5147b4e91e7e99620ef116cfd4b886a747932d86455291eafd25cf1285229b))))))),
(b 99
(b 98
(b 74
(k 0x7fb2c7a831bc55c7a559fe651b422e5b3e8aa525354a4dadd0ffa0a924955d8ca062acff1b65279)
(k 0xfa8b89d1d40d414a5191ca4fa528c957370cbac8de47a323d254374da3e8f20dac3669fe4aa4c6193e1e8da85))
(b 125
(k 0x3e9114652522c693c88a3297b47204af1bc3c4853e95f1d22e4a8fa64c0c524da2ea323e912077389e4974a9461ff1f16d56bf)
(b 71
(b 112
(k 0xa4bf4f124c772a62c9127d)
(k 0x3ca949f1bc8b9e242a2c388f21f53a9b916428795b95e4ac744ed7a8d93e379ca1e46916c773746f99837a74891f4957ec0c55e765ea363b8d27e986518a4c352925666e3))
(b 170
(k 0x156af3b95cfd1e4850953c8fa59a7c4a9c65983e9e4b34f91e6697a932662d8829e43d4951bbc83f6670d3cd05b1877669bc0db03499164150d3782ac9f3b55d5b3f57e69)
(b 179
(k 0x126bd1dc9f1ca278ee4f9f45ea2c12a9f06cf2669067eafc27cb64987eafc9f3b912b3)
(k 0x21b412747d4c569444b31113c8fa8d90a59d2519071c34ee5fa4a0f363334954988b30cbf133379cb573fd1b348379e4af2542fcf238a4c4a9563793a6e9a45b29))))))
(b 113
(b 84
(k 0x1e46941a944363a8ba066b9ce95195190bf2d9fe8b95261aac22e832d9e249952b3)
(k 0x39ce506f22d192cd4a831940d3097287a4e894bf54f1852522d1713f7191709649ce9501852a3cafd06478e6379168b966ab))
(b 169
(k 0x24ae3474951324b8ee4f91e2176923c958e89da4c77495c65b2623e8de5253125d7e4c5c65e885d24958e9b4465253c932ff10b498fa4fa4a4793a4c9e2b3)
(b 176
(b 104
(k 0x429f4ff264bd2ac2fe524c966fd01c506775f97a2e859a24773e90d55ccc1e499a3aaa4584cd06772acd73f49f5f97a0e2831f56717)
(k 0x5fa925545c336929aa1aaf27ca901966a691e8894d46936835e66e54d51710a518dacd2a43cbccff3ea644ca6a23a2e106691dca3224935fa1aab))
(b 183
(b 71
(k 0x14986a32a51cc3793e4bb24950fd3bc5c3e9462251928d662927d46532cd)
(b 78
(k 0x2cd170ff94a324993ebf25438e524a8faf314a4bb248e9323e992598992cc6f40d3acd)
(k 0x495534d50d33517265032d2aeb2f19052a0cda3e9120ef3b1bc6945ccb558dd475194cd240eebf22c8952845afd56619468d841b0cf345d3329)))
(b 190
(k 0xa51843e99252a2410b1d45a06718a33e966b708ed25591ccfa1fa5299094afc3eacc7352836d25194c9c4ab)
(k 0xf35253f45c7d12981a32e509594a32bf10d2ce92a0a628384ccccbf94b343d94a4992ec9)))))))⟩,
⟨(b 147
(b 97
(b 63
(k 0x91d5d4f54d2f0c19bbf4f93dd270b5d14c66a9827eaa611b6151501b9a0b0b)
(k 0x1829e9944d4c66aa251904a62a9c9eac1328be3888d449422f1f293a5e28b7349d295bc245834f23294a93574161677))
(b 103
(b 169
(k 0x1562f44c775144466e898a5178ee62a24235823e956a48ee2263301)
(k 0x1217ecdd13113dd57524444a5558be11396ba535454fd44a343e45e2fb5477036a3499244a588a0608d7a8ef1140e2e11af548c0da91178be3bc5e02c1))
(b 94
(k 0x888e250c647d354c10c15b9123881fae4ee252c12dca6339b40f52d9b56e88a527ea26388fa0b31516cee50a328d)
(k 0x3046d234774a44a582a511246a3279082aed123e8953c9ba609ea2223ea6a82a24a5524b7102c1354dab90fa468f2319422f8ee6a8e2b3))))
(b 153
(b 75
(b 112
(k 0x7d0613e91638a6e98c142230545d0b3f51350b55490c23c9fe8d)
(k 0x42d054dd174046d182548f262ae4f5033c4c6d469ba908c66a95262b241e60a8ea16389fe609e27eb3c44c718ca52369aa608a13fcf54699291))
(b 63
(k 0x11d829cd1307ca3542911b47f9fa829f2973144ecfa508e2489194692e88acc1b58a6e91248966b9)
(b 81
(k 0xb345c809e67c99ea78ab235665b19c7325c3fe9e64966a92fe4b95244d054069e599e6b9)
(k 0x2e5174042ce2e2328d809fe1bac11e4c925cb32e6267ed9c4ed6664972f32427f9f21fee93e6266ea2e3a48b3fcc92ce0337))))
(b 159
(b 81
(k 0x1052a4d52841ea7d6aaccdd112599228d)
(k 0x4485d051574160e49e235b07e51a4efd29eab9568b9729e845e2297d5d47131076ea22598c92e4b39d845d1aa3324b32e4f98997c2ce9e469126e8be2e4b35cc919d84452f4eeae6b49cf92e62653))
(b 165
(b 75
(k 0x5995285a671d11147521599924699e48cec88952b391a82c4c42ec2949c32714933c914696701)
(k 0x59d1d97062a24c6809825985ca253d9dcdc11b2725d012a6fe518965c867a4e9716d47244b328c8998280ae505a79dc25c5b9b942598972ccc57c8953151d2cd7211a912ce4e53))
(b 75
(k 0xff3d535484e9074ae512a79c4ab0f29a9011853551966488da3a4f522cc933cb32446d8ba3411af51b5465c922c1044aa4b37ab544bd4a4f53180870d2d014ee2e5c8446024aa96a34ee6f05)
(k 0x1aa60aae5b2e50128d051828ba0a93880ae44071ef925d2706dfc55df2338da5192e9d89daae972cd72531729aa5a9d91a6aa0b4f)))))),
⟨(b 160
(b 180
(k 0x91a297a62c9447cf254bc41fca362820d227f26d3ba2c5c2a9166a92e28a6f27d3549522a1)
(b 124
(k 0xfd9d9ab1f22e45e269d84fc5c912252744dfb2d0fd3f9365496a499aaa2c5417b172a49f4d96a349026281fde6911133f93648952459e4695594f25)
(b 108
(k 0x9f4d9fb1748c1497ba7e3e0bcaccfefd47e2f2d1828f83b9fcf72d52289987150f2348fa4f8922925561845cfe792651f2d5669a81dca73b45ca90ca3c902618ee7f2f52325)
(b 204
(b 76
(k 0x1fab31e4933156b48cf113b4d933250771e49b519061fcfd27d6717)
(k 0x284c313bac8b5c553549542910bd8b9421430547d36b307ea45524b94a09b7e93e9125c8b185420ee9122c9f3c8276929fe3e9196d6b4fd667d))
(k 0x23f2d4544ee0a8aa4e9a861bf5034d4355fa6094a2454315ac9f517)))))
(b 124
(k 0x52c4c894192a7f2d427e2e49976a739c499aa48952389764f96abd09f24cb64757687a2ea2a6c4194a4fa3e4b92644848aac9325c9f5e89145c9327c89539762a47f24cbd224bb4dc64fd)
(b 112
(k 0xda9397749354939760bb3f93e7e97b2743ebab4a27032ad05)
(k 0x28f25a29e3191b541051d64c33e845986a18ca6209752ad303224ab368354f2b49f41e45d154a12f4778187ea6cdb492ac4ee822767992ab21ea6217ad54148b27d1f2d5431948c54bb)))),
(b 100
(b 117
(k 0x1a60c2831a479709cead07916506519ee3f8e6a543c9f22c9b)
(b 85
k0
(b 99
k0
(b 109
(k 0x2126b038a7ce63194c84a0cc70c56984e528f629ed35bc7b39ca63dd4677)
(k 0xf31e6319fe5da9d091ac830d27a9ce699c21fec51e54a7707994c77314991646b398789ec773ea7c0ef7fa947b2eceec7)))))
(b 88
(b 196
(k 0x131070d3cff5c99e879e60facb474d33f4772f5474713e5192a5dc8c7e93e849165d9eb35109909fa709ce779466397ac5)
(k 0x3d53f4907d7fa828ea2aa4a628789aba4c53f4f3116f948e42d33c429f093c523909ee5d9d267830b4d0d44dfefb))
(b 130
(k 0x9ca349f254a5)
(b 103
(k 0x48c4c4d208d4fce4ff254bb30ba4e13c4c52943ea3645890b2d2a14b154e5c2790bb3e8d23c92a1e54add1093e97a15a8d4f94a5581eb14ab124dd3a4af34ceef5)
(b 115
(k 0x28ae90435dedd9c9a6949f6952dcab26479295151de4fbd4e114a4f8a7ba52528e6e8f262c24f92fd2a559c3210771752a5b8f262932077559e54aff)
(k 0x17ecb2f4a51394694a7a846c25ba235fe709764a89f0bd749c22f5fe78a347721c7fa548f308f522c52bfd2505384a541a4a546b84f2ad))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x8000042040100000800000000000000000000000000, 0x40000000000000000000000008808080881a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x2c0040100000000000000000000000000000000, 0x40000000000000000000000000000000023a02c2222022000000000000000000000000)) ∧
(ClosedState 279 (0x800042040100200008000000000000000000000000, 0x40000000000000000000000000000000801a80c28a0800000000000000000000000000) ∧
ClosedState 279 (0x4a040100000000000000000000000000000000, 0x40000000000000000000000001008200803b00c2000000000000000000000000000000))) ∧
((ClosedState 279 (0x800042040100000000000000000000000000000000, 0x40000000000000000000000000000000801a80c2aa0800000000000000000000000000) ∧
ClosedState 279 (0x80042040100000800000000000000000000000000, 0x40000000000000000000000008888080883a00c0000000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040100800000000000000000000000000000, 0x40000000000000000000000000000022023a02c2222022000000000000000000000000) ∧
(ClosedState 279 (0x20000c0040100800020000000000000000000000000, 0x40000000000000000000000000000000023a02c2222000000000000000000000000000) ∧
ClosedState 279 (0xc0040100800002000000000000000000000000, 0x40000000000000000000000000002000023a02c2222020000000000000000000000000))))) ∧
(((ClosedState 279 (0x800042040100200000000000000000000000000000, 0x40000000000000000000000000000000801a80c28a0888000000000000000000000000) ∧
ClosedState 279 (0x800000042240100000800000000000000000000000000, 0x40000000000000000000000000008000881a00c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x42840100000800000000000000000000000000, 0x40000000000000000000000008888880881a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x20c0040100000000000000000000000000000000, 0x40000000000000000000000000000002023a02c2222022000000000000000000000000))) ∧
((ClosedState 279 (0x900000042040100000800000000000000000000000000, 0x40000000000000000000000000008000883a00c0020000000000000000000000000000) ∧
ClosedState 279 (0xc2040100080020000000000000000000000000, 0x40000000000000000000000000000000003a02c2a22000000000000000000000000000)) ∧
(ClosedState 279 (0x800042040300000800000000000000000000000000, 0x40000000000000000000000000000000803a00c0880000000000000000000000000000) ∧
(ClosedState 279 (0x4a040102000000000000000000000000000000, 0x40000000000000000000000001008200803a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x800000042044100000800000000000000000000000000, 0x40000000000000000000000001008000883a00c0020000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 134
(b 157
(b 200
(k 0x2ce3739484ab2ed0b192908c917642927532a656a7f479cc752f09ca54f2a2923293d4156913251d94966e1)
(k 0x224e78ece413ae741e722724ec750b296427a818592952ec992948d2452d3d652ad1274755a83a5e09564ab642064cfcf31d40c8b2ee536b0c33263a9fa8e96a2a599d2fd))
(b 182
(b 154
(k 0xad5051661a4a4ab4c42912bb2349d0852555a4e84a93a3d2164a1849d21576fb32413a4ade55a11b439dc4aab53fa088d25485275459283bc6cbd2b4e71868923d7739)
(b 112
(k 0x1455041fb6141c85252ec2828336cbb7ca4b3944503)
(b 124
(k 0x79274a190ab4c31c2fd2ed25090b2d2a50beca5)
(k 0x13909a1394aab5f65c94a2ec8425ad33edf208ab2d5a7397a7e972d316153d5a7ebee42851f639c61af23cab4899ca36b59fa8a82b5c2f9284fb12f61bf6429d))))
(b 187
(b 112
(k 0x2429ca22852ec93136fd09ac2d074e5114191e36e46ad)
(k 0x1034e49c9ea959233ed1174d5c3d6567d9923ed2574d1464a4a749424e869a14c9284a527473a5523569fa6dc844ca567da067490322d2b3a55a7ea4456932959f648c9d39c793ee722b4bb819fac3))
(b 177
(b 109
(k 0x5652944492a529c94670d1d414d5071d2319af0b2cc24e72a5a5a13951b6dea649af23)
(k 0x256857cc85450c97dce5152cc272874fe9e2572327c773853fa0bd4139a2b0c857da22a785164afb44576e9))
(b 132
(k 0x115214fb2754508b9282f68e8b42d3548d0a7ec841bc61a74bb83ce42724cd0586a789cc4516f51f27ea5a8894f3e672a2829f0b41b0deab314f3d483618a7c8646ac8116b948c94ad254bb215f6e9)
(k 0x4a539125a39c28b0ad7dba4bb))))))
(b 176
(b 154
(b 187
(k 0x156a0ae5571213e9da46922ad31cbb25e56acc25d5aa9a1a6594acf)
(b 177
(k 0x28ef54b4bb4dd3905be16cb419466bab53f)
(b 182
(k 0xa325c93234b330c52cb64291b250896192ec714a4292a9c81cebf5b14aa3184fa16d572cd1aad14a46af29fa724ab3c4292e30cb3449cebb)
(k 0x51d2552cc754d2f4d4ac9968d11b394fcfb0a34fe6ebb))))
(b 164
(b 130
(k 0x4e42166e6591252c749fa565351d44842c761a2069165a724b94b27)
(k 0x31cfd284618ea26928a31ec8939ccb2851349d253c9a62651349d2321155898a3c4cc53de4a245fa63bd4869ea90a8e2857963a725d84de3b212a65d987393ddfadd))
(b 184
(k 0x125136899ba94a726983c9341e5963094628d596e9f445b4d5af5474aca72254916993652856ce4a51e49b8e9befd)
(b 174
(k 0x8d56bdcb315a7e8c32cc9331dba398d22359e4d9ce42ce4d9245270715994622d222c7193dd514ad3515b39495ba232c74acc34e64ef5)
(b 189
(k 0x94a8d1349cd311d7ea4f351397ba2a769b29382d76d6ea8d277a9f49fa4e768a369a526fa440faf55690a6c86caf4c73f5221eaad3f5663759ea5)
(k 0x96a73474fc08d48d55eb2733c37ced96a731d40d13))))))
(b 141
(b 164
(b 142
(k 0x2bc9946c7d3fc9126a90a9a8d9fe52b3c954e4bb242a39269aa5e8e94a4a977791398ea36a3bf44b98a859ea21e8e459ee9189165845b16360a34caf54b4f)
(b 182
(k 0x272c160462a46a3a14296969f98139a4a5692e22c9b4fcad30672cf)
(k 0x2a73955c9c92eff46c245ea3c916a583cce424a917abdd2322ce62b49d2846131d8b451479082169f474adfe4b9764aca52b59e51c8b2b559285ea3d52563ccb4bccf4fe7313)))
(b 184
(b 173
(k 0x11324ea29ba949fb5f24f2f0f5599fea3a3a819fb3f097599163983bacc9740c6f49c631cd1d52849ea6b3475374f)
(k 0x2b47793f5052928ea665842c768e3be5e7d077d1d5a97a751913947493a9850656ef49d03476be14aef53ce74968e2731d49cdd97c1d23))
(b 174
(k 0x12b9fa47594bcfd495412c67ba828e99e97a4f1906ebddde8a9ff290fd6e8a0accdd275257b90a4999f39)
(k 0xf794a1659bd53946419f397b9df1d1c259883bbd4537513464b348d5a8ecd42b33f4e5ee0ef9fb84a394a6a216949eef5474a32eccf4e56e0a381a536b3fc474ff6c9674133d4b2b))))
(b 113
(b 182
(b 154
(k 0x15aed304b32248d30c9d083568b66ba5e9f94692a541ce617d8308e6fb44946bb)
(b 124
(k 0x12f3f24c9fcf4cf04ac355a9c9767d9da5999f530834ab0c30d5a5d9f69096667a6c25d2a5d9c2fd)
(k 0x45535364cf1666c99e9aa94176ef6c9dab74e433db28d82ccc2ad1cc9b2dccf9cc340954bbbc9d5698e13a954e4b37e99f210ad4a94f46d2122cc34bd3f4e88b2ed9efb)))
(b 157
(b 161
(k 0x4ad5a969073f28d1931d154bce9)
(k 0x94d1d2143431cfd4be532b11b39939486a6a395a4989cca4fd434b318eb59fb219f8a0cfcfd0974e5fa11efd56d7e5697c1ce912641ace8695a4b50333ce92ee7f0b))
(b 132
(k 0x1ee4dc344daccb922ca31cc4a60e5092b29f2128d3a5d91a45a6a24261599eaad28a90916fb2940d6b94aaae5992e9f8e676976495ee4594f185257d946e9)
(k 0xfb4a9ef392cc8b092b253570a1a255f69091632439916fb57ca526d3f4bc869f674992f748d7b45))))
(b 120
(b 164
(b 130
(k 0x1353d94a45c9c3c9324e94b1d44c97)
(b 166
(k 0x44cad31ca38a3ce48b62a474f294bb)
(b 154
(k 0x2428ea26ad186c712f8ebf53927289a369392a294852564291d3c42a269c8f2919ea0a279a292e9383d276b325)
(k 0x14f5151d28cc329e22d793f445c94f21a662d3d3532d233f50a63c843f58645a72a2890a14f728d45a788b1e4c592bd4bb))))
(b 154
(k 0xf5033d49d3f485494ff0779f95a45a5e3998e55c84cf2ec24ac369a4e96a3a24a61d652349d473bd3f9c94af704ebd55a92a825d81f64a34a264393ac328e5da6a4eab672df)
(b 184
(k 0x52ae49b30c2567e4194a45ab41dd4aa398e629cc0c23cab4fa215a629ead2f53ae14e523186079939ba7d11d7ca069d5699edf)
(k 0x94bd51d0f56ea3aa29de679fe18ef53fccf5b83d5467fab54133d4b2b0bb81a7214570986ad214fd495ea67cd415b597b9fe9aa46928dd9499e8ea823f418a9d56bdcc7504cf4be730d))))
(b 99
(b 190
(k 0x11d0d349d260e6d349d1daf947475355aca59fc2c61851d7a5d2b4a59f966f723a4f97a10aad3a576df)
(b 211
(b 143
(k 0xf2ad4ec74f53a4ff244cf2cc9f15a4b92a4f8eedd)
(b 95
(k 0x59a3cc32b44a5ba699eb0b3841e5927f9d27aa4e30d220377cc752b3a50acb)
(k 0x49deecb484e92f53511e5e89e3dd5a3392e2a6ad42cfd23ca73f48c4f97a7e98e338ee37861a14c71dd9607d6e922cb0c637a74c9214431e55a83)))
(k 0x91bec24afba9a82b5a476f06eb0c93a369cb3df67f96670a8b5f3dc28e637d96652a0f4f24e196c346d2b51df674824d86fb8e861975ee59cfc4e86e489fe5999edf)))
(b 164
k0
(b 190
(b 71
(k 0x1354855a3994b1d22c992cd0d4ac35ce94355a57cd795a5e23cb932c14a7da0a6ab5ab4e9324bb9fc2c4354f51d5a648ed4e6560855ea95593143254a62ab5253f67ef7)
(b 92
(k 0x51d0b14770a3b3521d2337cf70a57b8826f9fab39326ea4a1dadf35c93385354e55b2b1416ca3294a730d056bb5257ba5e9aa46859fe4a976e9)
(b 109
(k 0xa3ca435d3f8ca525292a106c324ca5648af9cd3f69c2ced2ed3921a9fbdc62a7291a3276a5252826b0cb327cd3384a59a976df)
(k 0x3dd211f5354aced4e4282b9699ee919be9cba4bb1864392b40e164adee94a7e245c24852b4fe3a1eaa1244a5254e6c9))))
(b 109
(k 0x2530d4fc272cb9fd1ce90c993a7e6e9fe74a947ca727fa7e74a4c9ca1a272df74c8c3664e819667c99e6e8dd9c9d335)
(k 0x12637a9b243de72a09eb0d3a442d6e7b8972f4cb3dd9274cfc3d59276a069c9d2529bb2b)))))))))),
(b 119
(b 93
(b 112
(b 91
(b 176
(k 0x82cdd0944d2f03a5524744922388bc072895494a2e8e27d1772bb1654a5e13638d252f41602154473cd17416c70f)
(k 0x20237c646b1dc41cde13fa0c653141e022126f404b99da6c4ee162b8571ae02d544c277373d8de26f014ecae3597251cb94dd1742cf11478e9e28b95c8f05))
(b 154
(k 0x11d21e7f813e7725534ff82cc41b5aa8bc84f513742c660f236a4d4b2e6ee235254bd3145e1f11)
(b 82
(b 176
(k 0x22e21c4c55a32a48555ccec8d0b97fa921e73b4c5132e4c2c143de3b499c94913cab2e5334151390ddc90a9269a2e98c3c2e5261264f1667680a26379527d)
(b 169
(k 0x5270f3b5dd631f63b3957501515133fcd31263785362e83a4c6f2c9fe2a27b3fe03191879daee5ca2721)
(k 0xf6571ac475268d2a4b9119808de0df071d4f53f4f72a692126472e50120eaea2e80a3a8c8dc49a024f9da6c0933ece531839ee859fa699ea3d45860e89964f140632d5)))
(b 64
(b 217
(k 0xa3c24fd8ea2e899fe78ce45362e0d73b26c6f839727f9ee0d73b355052e426507ba9fe7ba6e0278c64425aaa4aa26e9fe958a497d722929cb75415562f11)
(k 0xd520e3da2e5ca424dcec137714ed0751d41476330120aa29ba839aa05d9c4f7195d4613dcff506028993941d23404ff202828d697a6e5c9ef1944d09071226ee3e8c250c467751))
(k 0x1013a93c71244b907b2454180a6c20e6d2e509238e254a02277233f4a944cf7405aa293011c51310789a122ba774c602909ea7eb543553b8ca6e7e43)))))
(b 115
(b 107
(k 0x45a45631a4670909852a25a45d2c0948976339c44a8f287a027a9bac1)
(k 0x465fe9909fa65ff2941d4932485a024644d1f4bb1b622a4a5a277073fcab1746d10288823a44bb8c99236c0536dd089a446d41622749fe1ca0222e791027f9e65dcec8911748c0536d3))
(b 124
(b 107
(k 0x2546e909e4ff14b489fe31a1e8b20e85a1280880cb452a0291cedfe67)
(k 0xe9899125d962308f28d2ac20290a0eab828e24689ac14ff3dd070d68cc0536dd06f83a1291a2e7b820633053fcf79d8255224341c8d154610df82a2e262530709b358e6338f23092319809faa1))
(b 130
(k 0x82ac48d11782a764593646a84bb)
(b 91
(b 175
(k 0x10112934b056310760d252b46480a3254a56859ef1106f4068e9ba5690a2705)
(k 0x242c1415174dd114042034955976529b4203295591982952143054e62291085a6e7e8ca4214783c660a414a5484b12a4bb1f622ff))
(k 0x48556c14449b086a91d44d8c688a72228baa1))))))
(b 112
(b 197
(b 61
(k 0x4fcbaa122c2138782a0e932e450926a89727480ec8e9345c441de223e8e22ba7e678de9187d1e46d49a6c8d)
(b 91
(k 0x9b2f974574142f0be93234414d6bba126f)
(b 169
(k 0x2730742ce91517e8b7110934da12178d66f)
(k 0x27e0775f4865f1743e49dec4d8ba859faa384dce58a1129b2a46b378137213c9e67725ee92ecb188d2c0edf24d849a6cb6849115c88390d09378a8c451d425fb33))))
(b 176
(k 0x5524cab26d4f4aca9055ab3517ea162869e95952794c51325e1734f4cd0f9589e142489aca9a5aee8b0bb97d134c696e9)
(k 0x10747425e2f96cfda490f42d6537a569b44c5dd2b2f845c1cf94acde4994934dfa78845a851326ca985b547eb1627aee8987cc1c8b0f95093645c751942cdf05)))
(b 115
(k 0x1540ff3bcee2282a1689b4cdd1c44b616204d31e51141464b146d3f6769b08b1c47988922a9)
(b 124
(k 0x10b6ea6c2053662aac91035c1cde62a9e22d0b899051751748cc59da8421e8ba59360d69b3386e48aa4fd)
(k 0x1d5029b26485a428392628eff45d3543d4f88a84828ba37926ab0469bd1641d567c93254a444d826d172b3f422e16829fb3b50922cf)))))
(b 115
(b 89
(b 112
(k 0x14a4dc1cfd4452b45d133a4f511d44d1153cda08f4f4593b05)
(b 157
(k 0x4b4a912d90c2cf341c4852b529e73b2428ec1517)
(b 107
(k 0x12179c6cff43c9110f5291648a36445d2710f936512156a54583a627114b51b47d0f3d4ff41cf945cfa7f)
(k 0xff5ba64a525a9d26cc9043d931f4460e7ea5689b74e908ec15be8b852c4caf2749b45a163087f45dd2d3))))
(b 85
(b 143
(b 154
(k 0xb388ced31474dd256a4976598fa98992136528fc59256a93465301)
(b 169
(k 0x28f194e47d485134ec968529e51630a723eb4d1d1224d94a28e4994b194767e444a58d81fa949111cbb15c9924d16b3)
(k 0x464f3012768ba1669a6a9598a22d2d80a6d132a416d66879a6899528ba024b4fd3d656a5083acd4a7f88b54a2622cb326c794b602c9)))
(b 99
k0
(b 131
(b 107
(k 0x1f27d364911848b041ddf393ea32b703ca648b3e6426c9fef3090b4e1688a727a9fe989f28b8889f4bb34e02e9)
(k 0x45e52833bd1d2bc3fe72c534c2227d74a2ea4885c84ff778f562a321fe8b050e433b4b5598592980a367cba5a6a5))
(k 0x4147b2444b15c9903a5e71388a0e8da3a2f622d7f59d77799e311237079d887a9491264b346c2467264c1e2e1f491132b7116c90959e62296aa642a9616a9))))
(b 107
(k 0x12b3cd1b45c9109179895174d31f5d25da4259901649c40fa853fc8bba5a2c1)
(b 167
(k 0x9b8ca8a969a25bc5c26e529d82aaac7d344bb889a660ba4c925aac9a6989920599d917194753126d6705)
(k 0x9dc1441d1179b44dd26c578fa4e9fa7f84dc1dba5b992748792dc7d244713fd133a444eb2b1a8e49a620f67d2449b22e23a4e770532566df)))))
(b 131
(k 0x465767f80b64c134cc504898d6e43888bcc0793ed251142e3ab74a4af3f89b13662a56909d2262f33fd0141d391ea98ba582579fd3aa9)
(b 135
(b 107
(b 85
(b 112
(b 176
(k 0x45e773913b90aa68bbd52b3dcd93fc9c8b27fa1e469565daa22430b4ed161f5b2f30a99f64e524ab9da62e9)
(k 0x474f53fc4c61e8ca2e8ebdc98a261662e8ca3e277213dd178dc1c4e99295a2e3d409d3ba946f1fa8e55927219d9193d5aa36422e0e6cc85453d527316930b))
(k 0x21e89bcca53a42567bc453545e2687adcef23a8ba75073fcc52442732778a262a70f45e0e459fe09d22e1e3f4b54151c49cfa099572b366161577aa73135251951426eaea08ba95cc5eec9))
(b 93
(k 0x444b108b939fe22cef838794b48d3be1ec93a43251a1493cc1cf34d9b245921139918b3cee3679a2f073d5aa749fe14af51492d916f3184ff1e645818672f38da5685b541f69255ba622b3)
(k 0x21e9d214913bc44dee9d846cc4678582761ed54addec9)))
(b 89
(k 0x3fc5c45cfe37a847ba16c520aef)
(b 85
(k 0x485f30744449d2645a8f0b3a513142294c54448987c9ecd93d49b9d9d29346d0b59a1f171921cc9b4fd1345d6662bdcef)
(k 0x11b6abdd231ed05105378f691ced270296767b8389674a1e859ea7ba2293c5cef))))
(b 85
(b 124
(k 0x59bd51313f8991674a52a3a32ff23e51e369fa1689a2f074142362e599eea4a8e13f45a76b38ca0b01)
(b 112
(k 0x46c5453180a1643a2229f1d4ed014460a7ab5452642469ea7f9054051744d278ca949da328089dc1507263013a6ba9b)
(k 0x3a42029b13ba3c15169c9fedd314a12a4d5080ba48b1bdaa6e874a354a54885ba4a11bd053dd369d)))
(b 93
(b 112
(k 0xf29346adc7121cc904c6037b46c96b388ec051342e7e465213d5398bb549f926276793a49d91a363a9169b1472d85e458f609f174ec7b26d2705)
(k 0x45d13131749527fa26c941521474cf09b275d29099e4390141cff41592dd))
(k 0x3dd073fccf09b83a0a22e16c906aa2d11a589e4da2e828a922c9b45d0941636b3)))))))⟩,
⟨(b 116
(b 112
(b 204
(b 85
(k 0x115130525cc92145d11b64a4e82a0e710c97ba36989b2889d259)
(k 0x10540d1b49ce94b5250e99f8e3110d95164e42a5a6d871649d24b94c6482cbdc9d8c9d22d6e988cdc508e2889122468f19c9722636cd))
(b 180
(k 0x7182d4c752349d3345e60a4bcd4194fe49ce2968b246b548508950a7e3a8b23dc7b18ce2c9)
(b 192
(k 0x8940eba7fa7e4139482a366da233512eae8ba968b24690ad511a8187bc757d36ce2508b292a0ec9)
(k 0x11d1aa96867d85694b66a7f8591944f749a71141c2ab2748c719aa3aa0a8a4cd1b4b50fae8a2a248d23696a3a9a9c59303))))
(b 100
(b 192
(k 0x635248b1a4a4b2682afe3246945c94408d2ff19226b0341ce3475b21a5ff57053a99be9da46324df1b1ce519263688d378fedb11534a2e368820fe4b14d92f7)
(b 168
(k 0x267751b66cd74e90f4cf4740da8d9d9822e87a44c5415a1e578ea7d8da11a491751221ec91b4fb3898345)
(b 180
(k 0x8b205591a415192388a294c630b53524a2a2a8d27fa34a28a4c9535878649bdee7f9c6a128a7ca4e6cb1a8799f1d)
(k 0x7f38c750f48d353c41a4e58aa8aae91564a6a6688d075494756174ca42931d92a127f982fb))))
(b 124
(b 85
(k 0x3dd6e75049038f62e8a29fa24329c44524c236538184f4b31b7491626271455254a4e97ba04032652992536cf722916a1)
(b 76
(k 0x1094945862a74a4b293645b9b34941c0a6716052d2dc8133e3a8acc4a48e29a8bed156d4753140a2a678c0a8a38a7e9889d1303)
(b 130
(k 0x47473299124bb6c7155c6722c1450a44902389171b42503)
(k 0x116b7204890651d516398e2498251cd027c90a449b63725c19d1240937524e638a664288ebdca71126725253a5ce9ab9241d5be0a6633dc7b428de458f7524db48ce70f))))
(b 130
(b 74
(k 0x12928f11574fb36d034241333788a1e60a2a1cd5d4b51581a7a12e6521632630fb84a06aea7b1b0f63791136c8546d17539c63ee062b6e545d1731)
(b 85
(k 0x1441bdf65bc747dc0c1450a1ea648b11b4090ae9)
(b 195
(k 0x3ed328ca6274a146f4546d25d0306f8493e9886e6da1e7305bc55ca4b8e68b9f68b)
(k 0x8d28c971b444519468fb4153f8ea14fd0e625ce940d020e9bcc4531428f452e2e87a228a92d7ea4625c6d1317da6a74a163653))))
(b 136
(b 85
(k 0x13d1b2dc7ba06aea1e45c5c262938791614f34cc5ef05)
(k 0x14cff0f7a48d28ca667f838a4c7b2261e8507ba362a1a50a4b8f640a8c4555e408a12262e7fa0a1b429524a1194855b8e224f1710336a1e8ca4a88aba4dd194c5fee51317bc14d28b))
(b 88
(k 0xf7265815551d1553492ea0851bdcdb0dc8b98a33153ec1792e13734a92a3889a6e9114712228c8a7414f74b662699d2ff)
(k 0x29add114d4a74c50525240814c0d6ea33347d87b9cc4669f052a840a9ca1232f70b7989b52eff11a3696e328b21746d2dc551a4891948880e7f946249128d4b932e9)))))))
(b 74
(b 136
(b 168
(k 0x123191228d454af174948daaaa0e4ba329aa1e16b8bd262a9d)
(b 161
(k 0x21a8bca5695454108ba669d868f278a22969434908ac5cda2e91a5085328c7325c571bca14ecc48293a42a823fd0549e2f19)
(k 0x115adb95272dd054348b845e1a83a746f988ca09146c3511a49312863236d251179891b6b46d5794c3c22e9d566620b8a751b0d46e9296a8226299c351b55c6594892c14a528632e3)))
(b 166
(b 180
(k 0x4693a1e90aa720ab8a2c971bc9490282aa69d9428b93b45c3c4164aa0a9e42a1a5762ef7)
(k 0xda1d4353d5049d046d754f51c6d52ef2294cb290e94eb4c0db0f7d8f7489d2414b722ce925c854694a5097111adb2768b564459ef052853b31))
(b 146
(k 0x4642068d48a33155755134c45e064594e9d)
(b 141
(k 0x1b411736cc4a11943d505194890a948bec952928d1940d3b153ec16f153ee624a6324ca0656622cf)
(b 161
(k 0x1a646c962a93a0a91056da7318a8b29d1294ba0a1224eca5031762a8c90aa8a0425b5948a524e853dd32504bd654711131928a4a454f8bab65bca62a6d)
(k 0x8b8de91214cf1466793a267155454b49ce92751709))))))
(b 130
(b 136
(k 0x22b033aadc2d464a12cc48a6a8ba1a94a3426b038ba3237a3a08d98a06214761a9d)
(b 141
(b 164
(k 0x9e9929d0f0995094e3d2744968e98a7e4e94ca3a7e8d9fc8ea1f37)
(b 124
(k 0x46a3b610da8e902948b23893b312e28baea948b22750265c642cef24e9023fa5303)
(k 0x21b032dc4145398a6e8ba344d61a7890218e069d08d3fd6e21e8d2661a8ea07290998685a48a6a9f90d2053b19)))
(b 101
(k 0x993ec754a492b2493992869d27fa0a6d036d3cff8ba4e1fb178886d2148ea06c92cd198d94c262c91cd0592a5281a2a8c91541473888992cdff37)
(k 0x998ca62fb2349d1299ba62e9039cde067193246c24c92227da123a8da4e8de64893bed191194a51a7dbfc434e946c44c99b8fe8b))))
(b 88
(b 136
(b 161
(k 0x5e415d3a5287a368fe6593e3dcc4f5444a0aca4e9378ea0f1911550a3a168ea18d3a23a4928c91468db49)
(k 0x232b72746d098a94931ee2e1423cd24ea4c60e525311422c94d0731c3ccb05546a32a48ba4fa2c2962e4985095cea4f89d8392d4c5354ec6d4ccc6e3))
(b 166
(k 0x10782de5373a662869ea8d2624f9ee74a2e45aa2d3264102a392a7687a468893b9899686bec45d714093232d164f88bc955d4c52d505ee18c8b27d6719)
(b 141
(k 0x3d414e625988a16f3136d2411b3f1147159a2b1912548bec9d2f21b51d43d370e348a1e36a3a532cc12287a34a63f967259884dc73611fc8aa0507474489668ec9632c9)
(b 161
(k 0x45e924ec952d504ba892ba5154687a3f902b49a622d154e883a3a6d13a8aa047b27d933102ba356651ad31109d22d927aa2a9693f19)
(k 0x64cc5193ec454f5264e3464c94880e30da4cc569464c9599f7250fb27dd28c9c636859c65413953327d170908d4fa3259a92264b327d1711)))))
(b 102
(b 100
(k 0x126e11bc753dcff06f3888a0ce450c4ead91ee8b06dc0e6a1be29bdd927f8ff7da04384aa168921e83d14d927f9f621f17414a319cdb3ec971ce6e63)
(b 124
(k 0x7f81aea451c48b07ba2ce222822acd3e87a7f25025458db1e497248a2a7ef755d153fa04248ca3c9223f8bec652543c2373b45e8a96c0c318ff1d3888ba5b034d51d4948bc648ad9)
(k 0x4a9f36c970f570a4a88acc13d221687a9f83acfc414fe398b4a56c88bb64b37fc6415692292556c93e1289e27cf73844f154db0f40a63335a2d228d0a33fe4a4f902fb)))
(b 95
(b 85
(k 0x4eaccc93fc2761e139eab58b31949ed908a5b9221653a1931759932db)
(b 129
(k 0x81a740ed3ad943c431cc63444ff)
(b 79
k0
(b 63
(k 0x24e3713c796c8796da7449cf2b58c67fa220f24f6dacc9f04fbf53b444813fd7f5ac6e0483e193076d88d2045ae7e91a4ee110759a1e94b6448e0e9fb6c9e91)
(k 0x11a491ba44790ac1b4561b9c27fa741691a248c62a8ea4153149cdab3)))))
(b 166
k0
(b 158
(k 0x36d67193ed1b384059c948a7ba44b74f8c64094a0f2b3465c238b248d081a287ac95ee64840cf2f570a7481a920f31d40c3d2cc93a1a828df314e91ad9)
(k 0xb30f74462a3ddea749c26d23afb0b77b9c2599c692b243de2a84a741668ed24b7434da45503475921278ea1b494ea0ed9))))))))),
(b 116
(b 164
(b 124
(b 113
(k 0x2da5d2932c2263a65ccc425173188945c5b42d261130b45e5f453cc2a49b23cbd4e837a2d12329310b7a9a628123aada628942d2f0f)
(k 0x65a84bd2fc6d274b90a2a9d129b9725f831afd2f052a43d9264290e479165493a5c8a297aa14b8dad51232a5179ca16848a6c1418cf71722d0b55d09a293348cf9464f342d969b))
(b 142
(k 0x24d732f036a4c8b25e129b1ccbf43c85274a318f05094ce53a6987ece52e1427b50d46b5)
(b 154
(b 103
(k 0x28ad526ea3a2e91c150f424d31098ea4687a2eb5)
(k 0x5151287a0a1ead46d1131b50bb4882afcb548d254bc4bd6b0b23e8a23aa18b99a6a2d4e5eb587a5c8521689884ad50b2fc9332eae04bd6a898ec244ed2f44c4ccb0bf4bd024e92644c2e8ab9))
(b 202
(k 0x25cd706f4492e40a162cad4a3a46609cc087a86a697a2eb53d93e549721bd0b48d0f098ce61e8ba5eb51cd1236b5409795ad61e928898ba162724ba962cad6129b)
(k 0x5ad5d1287cc5290710c9122c8da9bc74030a261f5328d6a6b97aa1)))))
(b 158
(b 124
(b 168
(k 0x87af4c729ca932c2a69787a3e26c8f1b62e7ece454e1e26d968f9731b)
(k 0x6d46d170bd8b92e499ae5382157a7b54a760c697274615ac3ccb050b2df28d91a5a9523d99e77a2e0ef5492f3746d0b87a2719))
(k 0x12f494f345d0740d4946485083cd5031547d9ca320898cbe4fd42d7e1195ea06971c46d4c45197243a1654c6d456aaccb70d72de067ea568c87e9cd3925d7e859e6cf))
(b 170
(k 0x1aa94ad5171b50525d1b01f56af30448c2f35ab4c9746cbf9c81856a4f92e5e9533946cd72fd0b6aacc4d8a4a74b90b99c8388d3395aa624fb4cbf79a3682b74cb)
(b 173
(k 0x3259695aa682a6ea29126ac64d308f96b194c4cb64bbcfd123424cf77c0c09b40ae61228a9323f1b1cd0f8197ea490f2b25acbd4533c8b46d0355e52e9)
(b 179
(b 180
k0
(b 168
(k 0x17ecf28cb346c13e894268a51a82948a29ecc78d99617a46b248b274b50fd2f6528da8e72e9)
(k 0x19f2916a77836b249d28cb5375fa829a665ce54506d33d450895e98e778a32d5fa7997f1d32e72146b281f5a6a35a9aafd94ba4b3)))
(k 0xbf0a32fdd25a9ae84a3703215192749ca1e7c90a829fa12ef93cd374151b10f5abf54564844ae46d3cc9d28d0f2f51b44c146a92d6730974a071d))))))
(b 171
(b 113
(b 91
(k 0x125242126c999946a5a1efb505033bd053d497a7251a0a6989cb54792449320dde5992152d0332541434cb0efb9a56a5997397488f2bc634ad3334cef26c2f68695a96a312574a4deb17)
(b 96
(b 124
(k 0x834943bcf64187e65c5c29ecb17df6778b69343c21b0b9092b4e4978ea4a96a822432f4fcef4cc9343e52fd)
(b 94
(k 0x18194a1697a5a86bf4a149545544e940c1430751642fb)
(b 100
(k 0x3553926c0f30721cd57ec84069a6b4e429292e86ba50540c12e51c75fa62a663c8d249942117829ec8925e8afb)
(k 0x14a77a8c2f94a82a461a49b5c9961294d8fafd4bc8424a5b1a5a652a1a9c879354242d32d9f71748d4623afb494694e52ee9))))
(b 86
(b 179
(k 0x16d4a8324c484c66ba66499de0be932947b2da741ec83348f54987eca4c9464fb40d050af419264dbd4b691082a76423f62a1fa9d9c84daf56b52cef1f4d327e9ca42fd4adeaa3)
(b 164
(k 0xbd4bd3c4e849a6dea6994a309d248ccc518f212e7aa6d3a6a9d26489724c7b48c9443e3a99a5227f297a821d4da9a74c99ca1608eca6e72f0f525d269f8a353d3f1849125cc63da5f5335642fd)
(k 0x1267482e65efd53c9b47d25286430b)))
(k 0x244a13d42a6f552d054e5f72513a77966519221732f20ca34e642fd03d5229320d392dade07990c15154a5254b4b30faf50fa44ce54717))))
(b 125
(b 91
(k 0x9aa42f93a5290c1909924d91a486528cc2cf5136a7a66979424ad334994afb03d54a8360936498529eac18f97b17)
(k 0x2dc10c37214ab26daa4097a5b91a96a3ec927c086fb4aa3e2ac952a506102d549a444fd524d9028f9269712596a0e7d849bed414da660a0a04ef0b494933edaab9))
(b 117
(b 179
(k 0x6a8f6c94842b594551c4852349b18c123211a48d26cf6a333c9d3041aaa33d9ea828ef4cd05499368b07b49897a9f212a4cf399ae14ac12429c90a8a94ad504edd4c5a68fd90c15469f)
(k 0x12922d92d526d26fb41c25279244852cd236a8d554d4728d2314751c15f69f))
(b 115
(b 173
(b 134
(k 0x979dc4ea8a99a5623f21454de478a2ccd1514a99a4a7ec850e8124292abe1df215169e8f9ae9f)
(k 0xa7a7c6f5053310d1c65eafa524dcb440dd27d87ea954557c21dfa4d81253663314a93bd3e42c10a2a96821712fb4c21d2ab49934174a571f))
(k 0x27290a52d5090a169e3064afb35d1f0fda392a96aa44853e090bf5028718f24e42429668aa729f6aaca96a3f2f))
(k 0x77b248b28c21ad545d6674a7c973ed05)))))
(b 101
(b 186
(b 164
(b 160
(k 0x917cced2f48d190b55e93690a4ea79ae4e98ab2848af5471744c489466098a5c8508f2912e4a33157f05)
(k 0xe26a9825a8f69d0d35c9368e94691a266b97a5a8a5af4b58b82fe6ebd2d60ae90c142838b2d5708bd157a5cb547f34c69b0522628f24e897a5d6a0dabf2d60b21))
(b 160
(k 0x23e9b9ca930d17a5f8f24590e3e936428fe08d5ea32bf47cf33a47d53cd7598bd08d5e96a57a6a78a9e6b93b493047d1b45ac64d34a52317)
(b 158
(k 0x8bcb50d4648b83ce768ba3f0d598f3390d54ba3665a1a1b4b503ec36928cae4a92ccc12f5222d4d72f53b21)
(k 0x13abd024542bf65a0a17e97485aa0d79cc1c2e4da6790a4693b0b4be1af94a43a65290a2e9ea0a4d894a44d55e82169736c8448ca57efd01b57f39245212149d8691594a3624596f3))))
(b 135
(k 0x8524441d0ad540cf53a4525ea6ac5cb726ccf)
(b 115
(k 0x10da0d3d198594660a3aef40c97a0efd26cf53cc2331f4be1a3045a5393193b4d9831f28cf390a5a21a36ce453c8990a329d6abc505)
(k 0x1ea91214cf0ab90bc49b3a46a8c64d9fa2430707a94d2148c5ce674a0a10ad51564698a9493a48891295831751af4f3))))
(k 0xc90771cce23a50d0a53b9374f54d2f31c2cf33f50541cd7064bc57283aa47b48d1712141d4a64a0647e1a67a2e79826e7e509e63895226c832e51f81a26c9054cfcb72ad9283ce53178b2ca3))))⟩⟩,
⟨⟨(b 125
(b 103
(b 116
(b 99
(k 0x4659e37a64811b46934ca10524da694751a818fa69c5497094cdd314691684bfcfb14782a12aa9f64163a213177bb747b8853750525c4bbde6e8d8dd1a612e9)
(k 0x465bb05089cb50547cd6559153751e60b947310969a6e2f83eb74692ad1ee9088ca5d27f92a479b267942f3))
(b 108
(k 0x22e37b649f2224aa1208aa0623173693e829b68c847e2f111bcdb6c9ea11540c5c1ce2e7a9a50536c31254f125c15db2a14dbdc09bc5d03117b8d27f8479071733c7f4253ee9)
(b 120
(b 88
(k 0x11d3d5111f44589b3ccdb36d24954244a9fed3109749eafb)
(k 0xfa6d354792641bb099b87a375167aa441368d2391e2688d1350923d1611e91134733fc7d3d53f172546dbc4949b6131929d2f740cdb36814e53154a9f669))
(k 0x44c44834bd1b26c8a9d23a4d25090b0911788a9210234ca4f14d90a50bdc3762281a527db6c1ee369a536479127890a5089ad9))))
(b 99
(b 116
(b 97
(b 166
(k 0x20a8f7b9f737)
(b 130
(k 0x206634c4e938c38e7eaaa0674a3f1b)
(b 67
(k 0x22cf7374829f2adb64e307d38db6928c64589fa24f956dee83a12c923688adaa7a12e9)
(k 0x1931b3dd555752d454e940c8547d07074a04a63e8d2379fc26f317ba6a3e9c6192f71f4e3949294fcb74d6067d92940d4f425d26d))))
(b 124
(b 85
(k 0xe27d3dc358de389029fa84e9)
(b 76
(k 0x4a44b60698a3e84a4a7da92e308acc5498ea4a38a0e293154b535516068d)
(k 0x9ee33a4f7092389029f892b8e6636d9e732847d8adc6ce74dc39cccf94246e0e31b67a2c3e86dc65c64f9b2379314ddee849d207192a350945a065b)))
(b 130
(k 0x1d31152cb7574f311788899215178c9097db74264e9888a22c8e25ba621e62a8a711464ff398d2378fa283094c52544492ba5168d)
(b 91
(k 0xb6690f4ff414491c44de0a99a3e3f9fea1073a8b174a4927d9d23480cc44e93ecda1c51f4a4fe26f11425193ed1b41d052d91f395053edfedd)
(k 0x22e8e96c88902388d28d3fc45d3232a3a22b033dd0520a1ea651d509fc6f)))))
(b 108
(b 136
(k 0x16c8d1e4731053f80ccd24f1152236872ca4f5504f3525053ca64970e63fa66649e24b89720a8f9fd42f7)
(b 130
(k 0x7d9d2ff44413329444f2508a29f09e71a8e3688a378fadb)
(k 0x6d0a171840c5ca17ba36c944477254ff1ea748739e6229ddfe4452a2227d3ecf56d84f1cca11fe4b9f222f1f4cce67720e28517479371de665b3c5ee91)))
(b 110
(b 94
(k 0xf708b3685d7b9327492a69444328fa7b92a228da77364426662128f1dc9f36c6d3e62e2e9e208b479f4fb34c6d929b25b)
(k 0x1111293687a7a9a67d92b171118b9d3255043d6927d9d29722e2e88b20c9736942d9))
(b 136
k0
(b 176
k0
(b 186
k0
(b 114
(b 166
(k 0x7b2933c791194c90a67a3497284fb)
(b 161
(k 0xf4972148d284e90da78942a28fe4aa52c9)
(k 0x81b8c8b02351677284954890a13f571b495648d24b51540c45c64fb214e967c240978aca50d1bd196790a19e98c7433d318ab8d4924ca11bd19649f67a932db)))
(k 0xd317))))))))
(b 91
(b 114
(k 0x1f6649fedb07739d1a31a0a47894b95173fcf53a4fb84982df17664a7a324cf949ea7d8a0a664b45e12e3)
(k 0xe904247e7748a263291e6d9cf173fcf107d8291e4499239439ce347d051fe32c9185113ecff36542bb1098da4a7486d2123b9f6914348508bb76225dba5c6739b2af))
(b 95
(k 0x79b24cd06740c7f64a8473264678a142481255927a8fe4292207d9e63a48be4f56d8977fadc1fc996ca12368e64b9093cdd2649b622a7aa2edb444bb3cdc6ab)
(b 87
(k 0xb719e5ba7cc108492e913a5331b55e5099e6486d25c9f192954cc8155b8cd9)
(k 0x444c92dcaf2ec36d9e4aa4a8895e25a88ba4c95da5c0ff25579764285bcb59e9f1fe0d674a1281aed2e0e99296d17444ff33c469825ba224b9fe489ad3edf))))))
(b 99
(b 116
(b 112
(b 176
(k 0x3fce91ec854b4db1491bdb62ac9c1d375448f697)
(k 0x24e4bd250734c829926ca3678a0e93aeaa2a5aaecc4e916b27e4e10ba293f276d9aa7499228a50a5cc98dc0cff044b6eb63da5a938ee0f7478d93e12e7516418db689b593a1f5ff19))
(b 132
k0
(b 97
(k 0x12707b4e9930318c276eb0f11b6f9f4ff1ca42a1e205fe31992a716b23c778a8aa31a5a0c689648209b5b2285fe6f2224796756d454f636378eee9)
(k 0x43c168d21eaba124fa2a9fc6d1036c94e6d88ed148a9c303508a2c0d255455d14270a4b1537a74e90538d8c62d8ce5390329c676d843dc2893793e0f69d19c3d9024f8de7f50b24ff))))
(b 112
(b 141
(b 71
(k 0x445251b416cfa7a90a96943494c437636829ea42aba78a3445e0692b240b72545d22449fe1d4992350b19)
(k 0x591b4893c4a12147d325192641b50a27a3485a7691a327ea1e0a73b4dd232d8a11dc9935519939bc49e0688a32b88299445b10c6d3a881c9cf94662e4c9fe9f))
(b 136
(k 0x41e4e7d3c40ec4f2b8753788d0b5074f92e11a891747d464c65b26409f174e8c618c4f27d053e92ea10aea36069aa3a92a0e86a621d53141d3a071468db17122388b2750da99a48752663277)
(b 101
(b 166
(k 0x5090ad345d115042e285488064ae7d5093319)
(b 176
(k 0x24e359dca113cf545cfd214292716ea32aca0a83aa30d)
(k 0x3d519142c092713d816991a3e8da218851f46daa8f95a531234e20f2c91c4f508d0e8e28685a1c4da93d241d5223690a3ca0ed3091adc64b725)))
(k 0x262d341d172af19))))
k0))
(b 103
(b 112
(b 101
(k 0xc67d444831acdb234215f21257ac6cd9444ff8b94c3fdea88994308b60837fc5c994296e6d9e3190c64c9b682abe8390518d1f4462e77)
(k 0x18ed717050c64c60ae770a4c4512636eb651b088a24d68ca4a508ee10ab71f489285f2db))
(k 0x45d1ae1274952bc1038ca5af570894c55b67d92a22f1943dfe2646d22e298ca7d22e8ea8e879b7196cadce9))
(b 95
(k 0x13f1948b84c51b4772552f27511364af0fe1431d3bd0343c6564a5a749fe1c443ca6738eea11ad3a6989f1dc633fc6b4baecdb)
(b 101
(k 0x9135a343a52e3d9fe25d3a42aeca529caf11949c564647f1c48d2da224b9197c82ee069ec6d191178ca82ff3e4464727c8e3252ae4ba4e8cc44f61193c8e3252ec51e5aa8a6693c44d6b3)
(k 0xeeff096a19fe7c83ba74b30b3819327f9d28f2547d3d86335aec1a58a2cc9718c851fc1c5666b3e4735d92aa7)))))),
(b 99
(b 161
(b 189
(k 0x9115a489924e966214ad619fe5292e631fc31ab2a3a4622b4748d5a4c5e252cfc5147f34cf52cd5a48b7c225223c9ba59825d66772ecfebf)
(k 0x2fcc75cc6497624a78a44b325c7f2ecdd5f87895b1d42e7f370c311993a6292a2a9da0f4917b3f648326333749df630c5d1bcbd4fcf12952d0c73798652cee1b4f))
(b 121
(b 119
(k 0x1394c50b48c912cc64a462ececf509db84cb42e6e475073c50b958e151d071e5fb27)
(b 95
(b 189
(k 0xa3c1cd33ec2730d455c27fa327dd4cf119669c8c386930b21a85a0e6c9ff3b0d383a768a9928688934e169ca463248565cfc4553570827d4d3b32cc9839ea78885454c93d6174f)
(k 0xa7b85530e134d57a7c2cf539ccb15b699ce2147d2761a8199265ced23))
(b 87
(k 0x1f73714e9b8722ec2cbd39cfd3c45bd4f1dcfd9a8a74e5e273cec2b4cd9b97b23)
(b 199
(k 0x12b12c5d13cfb3c4fd027a9e6a78cec9594e4c8ba78c2c29e9e56a6e6597a0e178c2ccb1c24289f4711969c8e563c5fa53)
(k 0x2763ae141cf120e042c755ae1a38ba78cac2b5c286cec4890a679327f9664edea11d25b85930b)))))
(b 101
(k 0x246b31478597a739fa419675f149859f6839c278d3d3b1c228f1d3ed0d9ba16df091a464a324913d5fa5d9b26781c2a11ba447f2ec59992679ba9c9126c96e6ebf)
(b 81
(k 0x7eb857f270ff669cf231317fa9e5d83269ec770c2c166934fce120d8e166e1364e73fd7f3b0ada78f153ccf3fce69190b32d261ba7f13cc90927f97659a5d7e1218eb85bf2b)
(b 71
(k 0x3252770b2ccd39c70bf45fdc2769fe64e8e9f9e2474ed3fed72b064b2e0e32c649bcfd294f1709f676cec53d5a4a849d928aa8a67d253b769770b)
(b 61
(k 0x2fc4e92e44a9e5f9a6bb12b4eccb2fe0ed91926388ed1dfa8589faaf3b42ca7a791d54c9d0915f93b3b42c0a69d3657a5f9936b3fe56e1)
(k 0x4ae3a192bd256766597ee1093839e24ad3f8ea322fe46d904ecc63283a4a2147f25c6f2b4933f63abb)))))))
(b 134
(b 146
(k 0xa7cae0e64a4ee717e85a0e86a3afd0f59da6a47464a9e77224e74d642106c3474ad24c2b53f3bd1e731322611af54e62a92a1a90a3abd)
(b 121
(b 196
(k 0x69ab64fa56509de429123c9eacd0d34350a3caf495a1a8c95a9a97e7db9c4968e6f90d53d3f4dcbd39d354663a2f4791ea448f24297b5d20e4713)
(b 186
(k 0xa14293b214b4e71278cacd1d2268eb2515)
(k 0xa3a6b194351513b90a2b0721af11067ac8c8e869c4d0d464e790a5a0e2d359a0619673c4d922149d2cc69a327d9e3137ad3466a3295a2a7a8869eb2b2ec995e8474ba78ab264c85fb2f)))
(k 0x1929121537435454749d1139cacc23a7790acd9c9a6969927388eb9cd359a06bb)))
(b 120
(b 119
(k 0x51caccf27c1467d3cb84bb0ad5297a869c2739faff)
(b 109
(k 0x40d3927c899be859e28eb0ca3a46ff046af6068991678a162729d13b2139d494363a1f48d2744693a5322cdf95b845661a8ea2a1467f384a531c8725c9522c631ae56f7)
(k 0x30ce1314f13dc13ae19599e90a942569763adcbb095c4cbd9298e5d863c3523295fefb)))
(b 92
(b 204
(b 146
(k 0x13f31c871eab732c0eeb32458e11595a74f55e9cead095cc4f74bd273f4ad63886bbd155e9cec9)
(b 136
(k 0x14540c5ec34cb33495831cacc917e649dd8e53d2b1dca51668966c2ce7)
(k 0xe29739c2565f99297b1cee4349f3243253a7717e56a7e592957af71253d6169c90a4d485184798a99eed0b344a8a19ab32dcc94b8dd739a6bb)))
(b 197
(b 119
(k 0xfd9aa565331d0d12551d3585a1a8e8c72f5ee5d033b658e76916a5)
(k 0x17ac963a267ecfc8337c08b5ea0e6a899fa529be49ab456833a94ad32cc65d9161fea514e5e14f52b64b72b5260c93baf5bf2b))
(b 190
(k 0x89afcfd37c9f0bf899be64aec953fc505ff0b4343263a8991342e564e61ae10ff5eaa627ea7ab49929d25374a337e56f7)
(b 189
(k 0x19cd932c7f2fcff3b4f72b4274a65693ccd07b5e98e668ce35aec24ce2899ce53a2c9512f6387abb6167b98c8587ac2cf74bca63252625cf5324dd5f85da75be77)
(k 0x11942c3660e669da7e9c3353fd1305db7e3283a62929fe8188cc2e267b9fb3f24a98878cde72819ea7fa32131adaf53739cfd3365f0d)))))
(b 85
(b 197
(b 119
(k 0xbb1dc458ee9b976bd3f46783baccc37e9b25697a832869c9f63b9dac7)
(k 0x831dce72dcbd29487041b4d5a439767d9da6c9e25b9ee52d3ca78d61c261cac77639ee5397a364c331d073f030d3a76976bd568fadf))
(b 204
(b 119
(k 0x376ff2b12b3ba6e6c976bd3f4b31fa9ba0c6c9c244976c7)
(k 0x3f43b6165d9b270b1cf737c869de93a9e7e8ad91a86246fb294e141d479faf4e7056aecc32448b04eb7d5a28d4a5b922f73657a738fb30ce132d233658f2b))
(k 0x1258594a910e1639eeb721c1eedf42e323e83ecadc24f9fe3c4f776976ad0c31197a9b95623a992ccab374ee5d85dbc58e30ced54c8eb85433dd06bf)))
(b 78
(b 197
(b 119
(k 0x272539bc91192509223fdfa6595a5d94c892f41c28b5e91273cdcb3122569667e99e64a0c649fe76976c7)
(b 109
(k 0xfd9f94c2f11c9337c4aa9e3794a6f9dc61848b84c67d9fe76b1c1c26f6f8f64997645af41e2fd6193e89916274ff5e9ee0de9d294f72ccee83)
(k 0x61a4429d4a7e97a070a9ca6c32f4772eced3dd933f05c966a51f4c6498a65e9be61831a9cc74e4ed2ec8b3dc61a428ecbc61a4c30d7adf64cac29c86298c341a6e1dcc3639ce87)))
(k 0x89b0d232ed2f0c389a4a91a425dbc50d192e13fc19256d36564be1a91bdc4648a929c24a8fa699fe5dc2c0d3709daad2ed0a17eed3dd666e852bb4c3226e132d931d))
(b 173
(k 0x56d8456ec33f2243fdfa63afc51da65db3419b4d619ef190c39f9ee7fa4b2b)
(k 0x89a3aed4bcc33f53b054d7efd8ea7e7f94e73a422733b4d61a2fd3f5dd5f898227593157e16ec5244a5a7cec933c54795b840a52469f2b49d2f3258e9f906f7))))))))⟩,
⟨(b 112
(b 176
(b 91
(b 195
(k 0x3fd2c2ae7eada76798ff49d339585bcaf3b5de0b7d02e95ca5a5ad6318b19dd240aa6526c2f35912238154d61710cc6244651b4891127d1e4af63)
(k 0x1272ba774913380898a24991c45d58d6c9da4a9eab6f34fc32f4b9fa629e8fea8a7674c4c15c7f93952899120fa8916b59cff2757d3b31da61493e95c6b366032b))
(b 154
(k 0x3cd3144c218daac843a48e63f8891ad175655737)
(b 199
(b 195
(k 0x1365f0bc49caaad9fa731337ea020d6893f6c693a264d83ddcc9ba590c258d6c09a68ea6289a4e7f)
(k 0xd3066548764d96726e032b06ba59fa0f8ff132c41acaa5286c9ac37809627a84f58d331598aa4692bf43186650cac86364b13d4aca94d31f4fee3))
(b 136
(k 0xb2b8e67373cc19a06b78f652d2505)
(k 0x4ad4a5f1847d1e69b942529aa285014dcb1296924dd494e62e4ac99294809c619d24d541418da652a847da89540faf595a0a699620faf32f9428196352d394553d13e2e2a26d404f506e3fac69279)))))
(b 167
(b 85
(b 204
(k 0x1434acb5cdd2549c3663298a4a83914818828c9c46ca068ea565da0e92cfc50d524da6e7491619a4eb1)
(k 0x287334dd2b4f51d49413d366c976448ee749438acc44ee0aada86b39513fd4352d455d4d995a2f19))
(b 169
(k 0x2a274a4a7f9766c8bbb1d2b4dd17312569d8ee9ea4aa18ae2c4f226db250d2b1637fcdd1719)
(b 134
(k 0x1fb15475514948aaa2458aea2a4b19)
(k 0xa2a571941c224b25d8e6588da2781ac6f3b3ba34292579bae695896266fd05d2b0a4b663a989fe8cd2d97218a4cdcfd2924bd634666e9d9fa6b1b9461259fb8d6745d573f44ad2250a2e5743c9e9b))))
(b 104
(k 0xd34567675d04235154767f034144da56449928296146cc424f17818ac9dce12262a6c844a2cd91c63a83d244153b10dc63fa4e759fe0becadd727415160fb496ca2719)
(b 158
(k 0x12b41cd542d0f44d6334ca29a705)
(b 185
(b 180
(k 0x15b4dd3b07f95871c15374ad1349cab511363ba0a0ae9d8dc7f5889e7920ad9)
(k 0x11d70d24d3286959fa9ba262c55b50cfd49d134de0e149709553f292a2a76699e4d98ace4e920a83a923fdd26ccc43562a071d2487159f9d2f5))
(b 212
(k 0x25671c55374750b25670a3aa5a32589fe85c9c354ff1312781a1689a624164a709aa52d2b4dcfd44e3a1e4391ea3cb548d414eb364e98a93b61d0558cd5366325d)
(k 0x1c31544c26caa36c746cc64384ae69a324f10f4d9568b3d445e727aa62524d34c5392ee2a162ab364e134ce98e858c3d7d3d537366327f)))))))
(b 103
(b 167
(b 189
(k 0x12781b74204f2338b236bd449e22d90ae898dd364fe7ea472d414596329486915e22ff)
(b 165
(k 0x9b0ab3c9226cca446936aaba4c906513)
(b 213
(k 0xe94444da231748d054648889bc3d363faae71ca455dd313)
(k 0x2329b91b8cc721f4349c99a5a87a8aae84daaf29505314f5d28c826e6687ca693370c7b9826dff17465515c55d3d4d9324d50f288aaa5091a2ca33499b89bc46274b))))
(b 147
(k 0x34c44d506d889c291d544de2270ac67ea1d052948a9ea4682bc45235bd453865a529fb1324679aca0f3232947fa4927968abaa3493cc3c9b32b4b62329)
(b 107
(k 0x939fb4925a29489749faa59c31303fa2652a298270bcc61cf244a8a24f11235ea1b27f19cc9244592354b2b)
(b 142
(k 0x46c4cab0ab89a562048d15c34936a4956479b9b45ad119ba560c946c8d1189a2440d1195a863ad1125644a3626a5)
(k 0x4dc368f244cb4f30ab904d6759a2d90ab7a94a12952c3d1144ba44a59e222f53855d45cf39387ac44eb35626a1)))))
(b 130
(b 107
(k 0x252c123491224a53244ac89268ca648eb1c4c12ea2c3b94a468ca671193c98248992949325d9491348d448469dc41224653254a7f)
(k 0x1c69906988a5264836a525144d116ea320b0c0e7e7f4444467e89a34d971a94bb040b26060ce8d41632294551e46722e527a92b5245f1492e91a891ecb708c95465134e648a9622a1))
(b 124
(b 107
(k 0x9b18410d1a4d99ca5080cece213c02a592b90d3652a44086911c4791191a07aab0e94b47a2291a32a94d22c9767f)
(b 102
(k 0x5505d80a4e8b0c44f1014d99c792447b1843d80be25408ba9b458ce572028ca261c49b4046b48882c661e308a5405fe4305d5da660ba9b458c6308f23992289)
(k 0x5d0d91b4813faac71354950693f936a292a5d912488103293faacf2e31014091d129a4a5a929fd073fd56829224b51d41d0352b741660207f44a04731b54a588f23092a8d)))
(b 136
(b 107
(k 0x3e956295d61d4e122536911e691a7e3a50143d3b59d453ce26a18f51748aa95233c53f1ea52c451d09b9fa96a2c06567f)
(k 0x253374ad1355a327f4143594a12d34aad151ed45899a28d0fe1b44766e899127f41d5688922069468621e9fc6d2454add08903cbd44e369127f144615594ae3))
(b 94
(k 0x88b4c75055455116988aa12047d2646d1119481ebfc51205a644a940c2d37fa820cec11fc8bba4205d63f88a8b28652ab)
(k 0xa52ac989e6a1894a94a14e4ab9bc3d134ac09595da6a12aa0a549624c894cac7d2ad4aff0994d96260877529126d102589524c901525371f556276d31b45d2aca9095ca55950531348f54a7f))))))),
⟨(b 112
(b 163
(b 111
(k 0xf3231cc8714d131bc9708c96d1a43937370f23b95c0de3ba346e2392e3aa4c494a64da6e8c8175368cb66b6899567f)
(b 99
(k 0x1631c69d87f16ceea53f44adc640cfd4ae769bb844c60ee732ea4a564ae32629db01)
(k 0x242ab1ce559fa5092e4746509089addc24b8e12adfa8089ca85197394c1fcb6849c65292e8084ee72e13c501898e277)))
(b 136
(b 111
(k 0x89ccd5b03f9de16238574712c88a67372271723c4c95638a323087147ab69eb8c23a66ad91e9b)
(k 0xe111c89a6e529ac9706d1f5c653465011c20f2e12dcd6498c2ab0b989956719dc710238e337369fa81a26b78ea3085cdac6344dc28f05b1f95b809c623ade158a6474791f499245c29b))
(b 154
(k 0xabada172526f03585515251547445ce3ad8a69e8ee91a3a0ef01899e62b72573cc405e8f9b89b234ed52956898ee4b849925370bc97265135884ecd6499b5174bcbb4dcab2e5cf11)
(b 91
(b 99
(k 0x2772b0b196c6d1c6b662cdc56e6f01276ad8b637a02e7)
(k 0x284ae1731161c934dcfa378ea55b9c3c5a679a6e808446c6a100c445a6a78de8991dce6b3dc5ca56738e7849e6404d518c712767f8e2b191d139ba3cc5))
(b 208
(b 99
(k 0x249921f8ea23ccce15bc24c6e8f37c16c6b9d8ea8ea02e7)
(k 0x719f4ab05ca8da673a1277284385c61ce3312c6f405728f123849262d8fe9bac43f45689ab61f9be5191e264f1445a6738ff4051328cfa6b))
(b 168
k0
(b 217
(k 0x39d3723c7751cb938d17324495fa9b835d65fe5899f11035c4e024782b5888e888359bc9b3fd1173c645f4f16993638c9b7082ba3d6214f2396c2b23c6f04949a6c41cde78a3a8b9adcf39)
(k 0xb79c29b0b94d8d637b4d37404b1070b8c6e5c9a65760235a3c98aba0d73b5dcb91dd4f0cc4b1ce424ed092e47745d4f0cc4b1ce72e7))))))))
(b 136
(b 147
(b 94
(k 0x564da52c44e141d3923519)
(b 85
(k 0x26e32a262d8f24badd012648922280a6e839128ca424c9baab2340ac61558ea4491ab10a27ba0e468a3ab65b8b9c229317464f2a5)
(k 0x1e4a503296d765282ecca3cc451d2952141cdab92ac8d080cdd232d96e908fa48d2b4f4fd40c56e2283cdcda97)))
(b 142
(k 0x4658f0126c9702d9e5365591ea522e3086d4490e4b8a22e8e2469764cac491)
(k 0x16b3f9ac913e48b052d858e58a5ce106d1f4771767f4ac716389baac53d6289cc52b1253dcda55d2415b9dac52b31cfe67923193c856d365b1c47703fa247798a4ab123c5ce6288c4d1b01)))
(b 124
(b 167
(b 180
(k 0x204910839bd16408faa11d47f030b1d161129b44cce7c9628d13d639ce838b218e7396c454d91e79)
(k 0x12583a2e95a840f26b45cf95891341cb945dce9584960e8d1e58e24a3cc1c513dd2b42d17474752ed3731))
(b 122
(k 0x909fa8942489a12709dca113144e0ee71377ca2e224473ca263e4ce3fac40f267498b1294fe7c8ae45815a2c8ea42239e44866e8ea5667449ce9b)
(b 146
k0
(b 142
(k 0x89a428910779a0695816d023ccc53684a95191474c5218b89dc64a544e0e85b9c8e8c250a428c95623b03495074647f3c91ab1)
(k 0xdf07f5886b73c5d3741cf110919c770bd622d98e52a567e8c2459173e48b4dd3b1218b9e2e73f626a1)))))
(b 130
(b 167
(k 0x18ef70b49945c46aec3a48d45d69ac92d5d943311f446942ed07d5d91a5084a8b8f319)
(b 147
(k 0x2428cc2d391b5371f21e632909d25dac49708926a725d8e91e562276e952a4216f2d294565629bba4db11)
(k 0x90a727901e48e5d1b48d63972973e4889429c92e5c81ad1b11424369431796835a9497749f313073a84fa4892e58a22469764751140cdadd)))
(b 142
(b 94
(k 0x14a3eb031111a8ca068b1e4f94c469c84e92b2989a6a4a42819f26d)
(b 91
(k 0x7d07d5d9564694b690ff3ea33510e73e94a819b45295669861cd69baaca57398f21)
(k 0x28aece91e43ca941e602d30a588a628ca42890b614936ac5f239d3328cdf84a421635b4ad2142dc634c8d2ec518867d4858e97)))
(b 115
(b 82
(k 0xee974049b1364b9c680d2480c643b98a9b9c2448d611148a25c64d91f3903bc452d529226a98a788e145cf19c9d2384a545c8ba548931439e764d9223e9131113642d3)
(b 94
(k 0x444242e17cb8d3122d013a407e5b36a72208923e8ca8984d4db11144d53c4620df5b2c647405134589cc5dd2d3)
(k 0x4e48ea023092e738e26096e4c94ae94841244338521a889cab2e37c83bb151d38d01969166d)))
(b 82
(b 132
(k 0x889e647a24c71d47f12345dc68498e268fe7722a88a4211cfd7f91145ce9899e26b)
(k 0x18ac72248d1acab23c1b52d88a32222ab908b7225191f48d2ac55b84c59cb8c38e2298a92ada9e3b83bd651963a5701))
(b 154
(k 0x1014dc8f3cc4de2e3ba127998ed323a8089cc55032962e26e97225012aca588b8cfd)
(k 0x40425df28991a44a628091669863b148d34c8b7f9b41b4c18092e90a7219c918ce96a226d4648d29501718239ac5715b358ae8b0d6448ee84982639c67ecb475485a691))))))))),
(b 153
(b 173
(b 115
(b 99
(k 0x55d875bd675648b58d0112b7aa0a90929485d20ba772546d96cec3fda68e862bfd019482eace320794ab4c7d1b65b3f)
(k 0x25a82c448b2253f3a4950957f9d2a4a0a5b98c464b347a92748e93fcb3699c4948da809ba0f2ff2a5a674976c1))
(k 0x46a4d114b5210ff95a4259aa49099e8c9667aa23093445256696898b759718296d9d4912d6ed5e1e9d843d7682a42dd48d3f13f3a91698acc869b))
(b 197
(b 115
(k 0x16e6988a0f1306d839d309121708912ce2274a5a83c1492859a6c812ee32899d223282bfd355245dba62301)
(b 112
(k 0x1ec41e4680a0a9b2a5090860ae750fc4f4d8b649cfc222890fcdae911980b0e0ff80c65134951d41d219b882a1311355268b06f9ca42369d25d9a6f9)
(k 0x1053dc28633014842a8fa0aaa15d94a48a9236a430712b9baaeb3a6aa4a4206d52cdd5782882db55784c44415096f84daa3193a6027aa42cf)))
(b 189
(b 176
(k 0x11e52a033741415d4a7ba6c48dfea90474593654accd13d47a9fe82966265052cca912d89bfcbbb59ba6886e8fcb34b602b9)
(k 0x6aa32f743cc126c96a3270bfc07f1d5ca6eafc144a5fe96a920df05234d51665ca6e3301))
(b 93
(b 221
(k 0x27e84abe570e988a7e969ea7fa2690cdd2f22284a026a95268c8c4de2284a0aab8f6474dd405311e53654c3c446267f889cce0a9f9294fd1941602b9)
(k 0x9bc142e6c66fc4cd1046567374d949889114a5d3011119b880cfd36609aa6895323))
(k 0xc15249b6ec1ce94b4d53d4f10b3589367499f0109bc063287a729090f4de2305)))))
(b 189
(b 99
(b 85
(k 0xd31b5baa52dcff2ecf502e9de7e7c976b32444c5f2299468e8bb2dd1e1744a5ba692054ad92526c87e5b82531d258be299b546549a679)
(b 65
(k 0x99b64f90eaa308b18d66518fc9114f339f291946b393caf9467f8fa0e2d913c8b59898976d928cb31b2b7244da8f)
(k 0x22279205d6dd48c18d661668d1545d2ecbe488b31b4bb47a244c5664c503404ff42cbe131a4accbb1f8455d7593442f1b4ff1ff234051e75)))
(b 93
(b 176
(b 195
(k 0x2eca1544565472d2925294267922968448fea334e64245460bb495991a36d946783f9f549135b2509161a65ab717d5454a5b83ca8cd2ff)
(k 0x529662ed3f5bcd32ba9238cff2dc5f5f0e3346be112e312c7b344c7abc8c51a7eb39a280a4e3d9fc077574fdba14add3652d9896193a26eb))
(b 132
(k 0x50bfc7f232465fe8aacc6d3d479)
(b 55
(k 0x1fca5375294e48d284bb3fc3f91a9b9d6508819fc8d52b3c23a8aa35b20ece34de7e2069fd65d67f916b3)
(k 0x1053fc82a6e68c8cab8963da469b9a27f4a46ebac4b6268c85e46b0e26e8cb3cb3154fe2ccff455d727))))
(b 123
(k 0x11a389aa60a5a7fd7c10e320becf2cc2f889ff370abdd6232313c14a4344566eb)
(b 147
(k 0x2f8aa3a8ca0a859a75f23a8ccdc60c8c19ea52cc495bd2d284a3af815d465f2946314c2f9b8a8d5d154b53f91c44889665486d2a5123e92a2b3154741465f6c8f296c456e7f)
(k 0x10df2938a67f57cd10f9aba4e88946af9a6eb)))))
(b 93
(b 195
(b 180
(k 0x1518299e9cabab3244f523a82b64794b4ff)
(b 198
(k 0x4b51347505272116b39f9aa9da0a969471141cff)
(k 0x44459aec88b4d292354912d87a0e89a0a1673f28cbb4ecd508d599469dd2622890a4b650f8e86e97cd94b6227fa064a505096d8dba80b0a69c4503ad840e4eb3416769b)))
(b 177
(k 0x96cf64e87ba5573ad674ec2ba169da473f)
(b 147
(k 0x20b6b42d1910d2703fc56069e9151fd05495014a6b73f4bc26d5b44692149afa636b8288693a7f23)
(k 0x10f3a4573544ed6654a468084ce02889aa82c8c1d301a4a770f63d6c4145734d8e9f9d26a93b758ff43))))
(b 173
(k 0x8b3e56674ac40e2d922d0f59a0a74a86131a4acdd6c705e3f9aa82b0e96b8c2232755cee75a5271a3313)
(b 85
(k 0x3e49fa46a1a4e1f31548ca3ada32898eee31be549c61d25bad9313756b4edf2b11332fa9e9d888a1f494fd2d3e5191f33b9b8ee48cb1415034ed074a50f14634cdcbb466b69b)
(k 0x829dc87d0d8b5fd6756c9b07c9dd3726d627485460eb3575151e53111159ba4ff3558e89a7e5f))))))⟩⟩⟩⟩,
⟨⟨⟨(b 147
(b 79
(b 85
(b 161
(k 0x4fe2a91214f52743068d95d224ec5d3333ca7a2e9299f0512da1a6eada4614e85284fd9f91e52666c9)
(k 0x46c14c7bc1c5d2d1bd0d12583a2f0527e22b173e4fb5bc2b14d3fa1ae682a6e6587bad8ab14d5b91b6d33))
(b 74
(k 0x12d99b24d903db6cd56492f0f4446a9024588b96aba4e8ee648a75749d6d9d220b19445354a5254b5b2911533dd4e4ea126ca22cf)
(b 195
(k 0xc6e94b93abb0913db6445e226aa0a5293af71424bab67890a5d94a4eb6c1b53a1f28d414db48888ba5153e59e9f)
(b 63
(k 0x4895e7b2ec2ecd93da8420a7b7b9b6236e933d76970de9d1765ba1a829f645cfb414c12742762e28a0e94a35229f)
(k 0xa13642edd26ca1e9721e9d215330b74bb3c1427b6da44509b212974aecfd4b8bb4e8ee4283db6c8b1dd22465294459f8f)))))
(b 91
(b 169
(k 0x4e9ee8aa3b4f46c47592bb4449e9eea193e9da3650e23171226493b5bd5d5155157d5756cbb24c649a5373893e1f2ad97c694e98b25)
(b 179
(k 0x8aa1f4311148ced291a41827b4ec678a9154ed45526361fe0c09f96a36532ba48ab2a49ec9d9d9eeafdbc8f07b6d9d25d9b34b1aa879829d891889f733)
(b 69
(b 193
(k 0xa127493)
(b 213
(k 0x1292dcfb354c932c97a1e74a228a8fc9d8febda4c63)
(k 0xb7c6cb743d37434fb3a4f9183649f24890f7da221eeb3455aa2ed115043f74d0c2cdaa8a9d24e89d649f61927b3e71e3a4c932c271bc9f0c93d8fc969f28aa4ecf3b)))
(k 0x8a9f674a4449adc3e4de65b243661a8da32889332edd29293a7d8ab27592444f74bc4b63288a2b431774b1767499e5bc6ece4b))))
(b 95
(b 85
(k 0x87c5d5756d4309d92a468ba8f054ccb7096b3a2e2742748e0adb)
(k 0x354aba1e7ca0a38b24d9274388c9274b35da2206f3b50d2343d172ddb204382d4c973e50f45db65312d48a1e8b93a2bb072dcc9454974a5176ca1269))
(b 94
(k 0x8289e531fd293253720a60a7d0f10d090af2864a67a1e0267f8bb6c3fa1a4fc6919c9f90a7f8b9314648ca9234c950d41e0ad9)
(k 0xb388aec14942a7ea2b662e8a92e74a942ec975990a878fe6db54fb0fe429b24b956115253dc9fa1e21a0ad94254259836c86a723d76c9)))))
(b 143
(b 112
(b 116
(k 0x1ec25e222367f44497234f6cd24ce511a1fd264793e38b244792e25c8f49d1b3da2242830c64e14950944526d5)
(k 0x88bf52527e07f52934c98ba4a5b896b2503444b749942e13345283d9c46b669d2499225b9920571724c6b3251a9f))
(b 124
(k 0x9374a369f1c4d51fd0f07f3d8e630a125b9d20e2934e92d475574faec4eb8427d1a6a8fe0da972842348150956529fc9f3581fd76a127cf6f7)
(b 94
(b 101
(k 0x7b4b4d30eec1127538e61ccd684a6e8d)
(k 0x472641a51a266a7888f645c993a51120c731eceeff40c4551934896bf5250f669369421f293a0c3b1fc3fcd23f9ac9f9eceef70f58b824edeabc5cf9538e63d8de465ee08d3bbd4a114a4ec5606e1))
(b 100
(k 0x8bbfcf7384474e946d76131749ac737b88bd15c245dfe8d0c615766c0dc25da36399d21cdee7f4243dd4a39976349c2c1)
(k 0x10f1b43697687a3692a224fc54e14241b4e16a9f666bd41ac479ed1b5d8ee4fa12e90f95399a9b86b87896a22e51cdee2871174a12ff)))))
(b 85
(k 0x354a1a2eb3b850d494fb0b39fa2eff4142ce2e81a3a3996ed9089ade6a92a62529194760a398a1c3d1d40cb34162edb)
(b 74
(k 0x17153a1e81a34648a491681a751a8cb64d5414456628c9fe7d93222ec981892cc5034b5355a4fb1ce1edb)
(b 63
(k 0x4fa44c90d913e2e9f9fe838ff5b97627e4fd0d13385921674340dca8d1228e9c3050618c9c2d513b45842b249117cb79f8962dc4f2be2e3249121ab31b60adb)
(k 0x4fcfb127469b7172cc59c1422eb36d9b2b72ec2ce9f3651a2ce0a176b329d171bdb6c905dc6566d5)))))),
(b 119
(b 112
(k 0x232ff3c431de33903ece5117e9ee7fb84216ed3f64e909fe6ea94819da13943985fa7b9ba890c2e7)
(b 94
(k 0x4c4ed514ff44c559da7fe04fb23276a06a29ba1bb194ed457f9f63d06e9a5fe78a8a1130341d0d93b64e71593e956739fe6e827d747339cdd7d9fb21)
(k 0x7dce4f749d034442ad4a5091a3ebfc272952954b5bd274b47b234f28a8235ee5094a7b39dbaad0a5a295a444a52b5fe7681a54aff3b4f12250d40cfed9)))
(b 79
(b 163
(b 207
(k 0x2752662d148533cdd27290b9cd9121489ba6c90a45b2cff1226e9b214f314659e515fe18aa722e42a5)
(b 199
(k 0x23af156489514f754c6ea3a98ae6cb314989328e890d66062f5eea5)
(k 0xa99addf2b20d7349d033dd4b5fc0a57de6e8a6c87baf4dd48a3a29d1d54cf7196a567cbc4c6a67ea8aa5a8652d43818629de9d5ccdd3fe735f)))
(b 123
(k 0x3bca513252a7ea7bfc434fe529eed90dd7d8f67f9de28aff3bd4a9d0894e9ee5b91a3ed32207272654acf0ff3ee56485450b58da8add14578c9e0629ebd4c5ee91)
(k 0x272b6a9e90b74b509cbf5215ac7559244e716a45a1673a568e85ac74c5295ef450a5c65298e8c55bc531ed359c9ee0aba0b65154652109d73ce56aef)))
(b 95
(b 196
(k 0x23c892356667c34792748b4a4ad09d2155a1f420d5a4d841ab50af913d6645b842dd9e45b2c3755a4283f9f50922d3a16f5321c9b4248b3c566e7)
(b 88
(k 0x5753f25a89455210ff7c922679ba9088cbe44f3b56645a94262f9969fe90b8411d27d3cdd7c9fecb0b3909bae7)
(k 0x9d264d914c0f2ed52acca722c77821be4ff5993a4595a2ccd9484ad514cf3fc9dae984485226c93b151036c95a739164e8225f30d0fa2ea9566dd)))
(b 87
(b 112
(b 104
(k 0x910560fc771e44315c7f3b5f2479cf270eedd077cfc713fc591da3bc9c8c9fe76dbc896393c4b5da3e85c65aff484635d55d3b5111663285)
(k 0x7d9cc25034c465524315f27b9e27fabb1909cbe4f16689c93d0e8182d48956893b44d5da9098a8890a2b4c71f4c535672e115a9c90a889e2e7))
(b 94
(k 0x7694e45af4cb2d47d0a2a62f93fd7a8aa225a9de9fbdc276626c9fe90a968987fc8dba0d92e9e2889da52b1ce132e4f03)
(b 100
(k 0x1de4627b1c5d224e139c0e756ce4fa7f99ac507f9e606388b2262f9164ff7b916a5)
(k 0x16a438fecf0dd52a2c610dd4694a458fa1217c8faa53c9ce6c84e61a7fa34c2ad23245886bbdb27d8a567a2a909fe53862c34d933e7285))))
(b 71
(b 199
(b 104
(k 0x44acc3f98e5691e48c9cff1034e9f2dd07d6382b9dc893b49b3747f5997a85)
(k 0x889fc8f63cc53c4b50d94e47d10c855692211a431e27ca3b190fa4790a3fce5670d27409b7c9ff473c55a4e98a0854d8d6ad1fd6653b841197c9fa76b35664e96a349aa16ab3488fe89))
(k 0x3e4fb45214cf0a54ca726eacc219f293a445b04331ce1cf94a73a7214aff2b4cf2447fb787f9389d244b309ccd566909fe4e98ae109d90922e70851fcee4589e53a95f34f))
(b 91
k0
(b 85
k0
(b 63
(b 199
(k 0x4c92a47ab421aef3fd5a47a6e8d99685224439c23b99a8d9369d042d248f1f41ddf33940c9d8683bab4877089e4349b23c4b1f44ee7227a1d113b512b310d13d660ad13cd4f17096a8d91e91)
(k 0x850315f2873368a67a429d3bc262f986a36709ceb303daf4877c98e8896a91))
(k 0x2159ef914a7393eb3)))))))))⟩,
⟨(b 165
(b 101
(b 176
(k 0xdd2459b491cc9b2b42fd2267a72429461856735236fb0b99ba370d0b38e982899126997a4d95721)
(k 0x277214b490c751544c2fd1d9da4223a90ceeae4ed134551d4849b9b93b979bd1b23acf9469c8fe35566679369088ece52146eaf35064cd5538e85f922e18a9f66e8c93549b8d99e7f9eb47))
(b 116
(k 0xb3389463fc751333c0e3574dcb928ccf8e89734e2294cb46494667c5418449649466796688c6cff)
(b 96
(k 0xdd2349b4ec4dbfc9133c15b396ea2a4299f1135412b6eae4bf0bf8e9a695d0cc588a066493721)
(b 81
(k 0x4ad1b4bc4ee727aa375715786a2a8894667a373f51c3d4fe64a36ed2728a93a8d90a7a886b0546e1484242ad9d8a52fe7e4696ea3936ff)
(k 0x5f9ff1146c1a6612352251c551d1354e91a5b9922351126d6739276489668e8fe89888accff44d1d3265e08d4893abd314c1064ced7a7f2cc9b9f84ae232d274c946c136979693b1d3d6ae4f)))))
(b 161
(b 99
(b 195
(k 0x56a54b3514733fc56a22598e642a7d3f0a2b263674a221927159888bedfebb)
(b 199
(k 0x649de62d72f52323cad22a4e8d25090a489672b)
(k 0x145959cc5b03b94b1b3fd4748f0e3a4fb434bd2b4c92da574f13b3791e4f8fe5e83bb24ff16c7f2f4912ccdd8d95a2729d13ac93749107b44672ad3d65757)))
(b 176
(k 0xa4c9d370ff9b98e9cbed1b17a63a3667c3449d8e6b83c912c323cd79bba42b57a9299e479161baa349ccf3b9ae0eead2458f2b)
(b 120
(k 0x216ad46cbd4e4b72fc186ad2fd7a6798f150bd5693a42a6e638bd31d864e59f0d)
(b 92
(k 0x17e9d9dc474c75f97a14ebf12b3bb1c3c9063b98ead25d642f5928396e7a9fe2e9d34705ec0d762aec918e7fab4cf3bc8c4ee565e92a17f3b2b52b33ceea5)
(b 85
(b 189
(k 0xbd284cf04d7a8d24294e67a1a3e95644b0c3ed7a5f95abb1233154715aa546d7a5f883a950d46cbf29e9e77)
(k 0x7730c49d9256a1a142c914a61ab4fb2fcbba7af40c9629de7e43aa6b397ea3b5c5d856c34fb5e97f37))
(k 0x14a64c0ce946cff0c362a8b0d47485a1a324912947795aa618a5293cbd5f84ec34c7314832954742d5b3b))))))
(b 173
(b 166
(k 0x1370d484e74dd25314989a64dcb46395a52853d3ce72fce221abf4682958e7727d3746c934dcec31e1a97a269ba620eec72ecd79f9d311)
(b 156
(k 0x45a348530c7126c244a5284fec90932964e15a5fc9d3f4acfe4dacc3258e1d327468b34dd5c31d665293619b1b295d24689753ca530c8d8a8aeab54f26deb3b26a8aa5661aae8d859c9d2b44dd311)
(b 160
(k 0x22cad7399a6ba5663c44628fea4a3663a5e609aa09add49d1b88b0ca7895d3e4e9498a649569ea32e1)
(k 0x25f3146c26e972ce2231e3652a9f0312730586389366a89622e364994a044b0d9e5da4ab4c9d1b0d392c8622fb))))
(b 177
(b 166
(k 0x4bd0d505211c27494a7d83bafca53f96e46cec2fd7666a1a5c8bd1fe7f11)
(k 0x4ad864fce5110913a48d295da67a866a9c28d86196667aee23033048d97630cbb46cfe5288daed2133c9d295821928d93f2528e648fe51a36bdaedaa0898db0d254842957e8db3e22fb))
(k 0x4951b27609f66d25354850d1de4eb5a5e95c45294640e95cc464a8ea72aea9e6097628a9b53c9530cc1295118dbec30e9e4da230748c1dd7e5d93b17ae943636ff))))),
(b 89
(b 115
(b 169
(b 179
k0
(b 155
k0
(b 173
(k 0xda74458de3b8aa4ea949908b58ece8fa9e87ac428a96a26068a9a6a48bae2d1f53ca2cec4550a9693a59d0c8f8c8b0ac58754d2d34d471a670a7642e3)
(k 0x4dc2961e0a537c0d310ab3cce5e20f27b5f5458ecbcd338547))))
(b 134
(b 155
k0
(b 173
(k 0x98a75754b54950413ad352906479524c881558db210a590a9255a8a64a822429d22c81949da25a7d275ead7)
(k 0x10f252a9c24f123d2b3ccfd47c47a3e7ea673b44c4ce428783cce48b1f4ab11eb33249d83cbcf5)))
(b 155
(k 0x2432b)
(b 183
(k 0x1034bd9289bc51d51c18ce3b1a3653cd790a26485e65bc2d17)
(k 0x44b44559af0b2c5173421126b96255c2e8623aa68ba567e943464b30989aea585966c94dcfd42442dc68ebcd17117b1cace24ecec24278c7431c2cb14254a719c244e2f2d)))))
(b 112
k0
(b 131
(k 0x2ec7a88db8cfe7091e1f47914c7b9fb2d5941b6925d9568c906eb51adc9d)
(b 111
(b 124
(k 0x8f9b47b235ef371034860a91b8c6b424a90859e48d4147f718f61c47f548d73b20e2347981aa2eb)
(k 0x2165b9ee459d67f23441e46132ff75a0687a129a9e28e8470792ab8c7f3c41e672eb6791690848d6f85abee3425371194ca42eb43db305))
(b 107
(k 0x42a3ec913b7a94a8d28c9d4b455885bd56e62976899fc296067fa0e859765b9168abac8906764946489ea5290a3c95e5b916d5)
(k 0x87a568fbdd2d0c548cbb9b823c7b9ca3337295ee44c141b4f2919921077b9b57657a12d50949f4a15da425288b365212956e4495eeb))))))
(b 123
(b 169
(b 167
(k 0x50ced4b5150a5599327b8c91961e326461931d95cc41f55e5b962318914c94a4fd512ecff48c79274d95987facc9d2c481365ef19)
(b 161
(k 0x107474d94f52d514b134c449620714eaccd35296f310819b96206345accc933c813654b19)
(k 0x13b0703f9656678cdd2b34c1ad670b07d579765ba1e2754a5883d9a721455192c4464aa2de7b9d93291a9566eb)))
(b 161
(k 0x12cbb2cca909d5db54912dc4eca58ca3a319227596e969826a84ea46a5146d54753b4a62b2b)
(b 185
(b 159
(k 0x1fe163baa46f054ca4b18396637cec85b54c1)
(k 0x9dacc3ae321fc77365190e45533ceb9fadc4ee0e808de09d3da3436459468fea91ce92c93043d4fa5193ad50eb529fe1d7194fc9d3d4ff4b529809ab2b))
(b 193
(k 0xa52dc10937ced571fcc17996e6a9930b4ac8499215e569dc04529668c9223e8de6a92946d013fd1995a72eb)
(k 0x42e3af3345011b20e12bb24b39d99e274b76893b0a92de565711cc11dc1db1d4acae3bb56020a58ca425193a571bc731f49119c42546d57587f33cb93ac8105f5b94a649aa4e95e1743)))))
(b 131
(k 0x4ad4a5497290b04256c15cbcc8b8573dccf3fe569d9e68c9721772b1f4f72e5d6256a914d825591ab7)
(b 179
k0
(b 115
(k 0x4146a8e124d034c4d7829530b4bd2b44c7b404eb)
(b 111
(k 0x48c4c8de8e91a2886f2cdef052a411d82a4e76277052a6162353f07b8ca1e8ec15eec9)
(k 0xf74145712ca52bc41ca56a9762f922eb1073ba56259222f9ea7b97642c9fa5652bdc6748c05981cfdee3b8ce8d21691b5592a9)))))))⟩⟩,
⟨⟨(b 142
(b 119
(k 0xcb3d58e44b648b3ecf7052522d97aa06459f67bcacbb1ea50912489b23dd4a5daf413f37909228396687976e7)
(b 175
(k 0x11652922bd39cc7)
(k 0x49ab430506a30a596922909d29fa72bd2ecb309523e72a3a062657a7487723e56176e927ca3ade51d8ccb848979469527cbb7e890a4cb373ae4122ad3e89cc352934ccb7fa3683a127e9f674976c7)))
(b 187
(b 112
(b 101
(k 0x5b668ca3b9564dbcc830b29f5ce2ca7d1744d2fcab7a9da83a06d7)
(k 0xc729c8b33418f3b5294e449aa488f36693c95a264d89cb84676b94e41a36272e1639ce7f16b4589e318ee769ee5d89cb848b3de5673859672f33b4e940cf739e368f139709ee6ca1a459a673976ad))
(b 130
(k 0x1ecad27cd707bd4d12bd46c8f0ad7b9dac7139255e68193e459f6cb)
(b 94
(k 0x1dabf40cf748cab0e7c399646ba42fcab799e273c852d17e2fd2946549234ab709d2538a3bcce72f53e2570d32cbf2f4ab235167bbd4639562ea3231a06948c72fd034acab469ced9)
(k 0x1ae3b2ec1d2d720cad5c97e3fd5c3090a96a730f10a709723c92a39d165fc844c9163190a468f24d85ea952939e1ed9))))
(b 177
(b 196
(b 103
(k 0x7daf52b1fc5eca48f2b4fd1fe4a9b25990b0d1e65697a83a067eb843ba56116bf5e9fa4782342abf1663c9f4514fbd4d30794a841ab47d1fc794f916cb)
(k 0x39ccb214f53645f9fc3d5725f9b22b4b9799fb210997a8e13d4d3569d286996ff0795fb3c385e68689f3d4fd5f95a1aad72b5ceb3))
(b 160
(b 103
(k 0xad05666f7f96aae97afc11b2da6ba4b7cac27e96ab9fab6d1c0feae9faf695a966591a122bd4594b484914bd3f55)
(k 0x3c95abf484e91248516f7f93eb912f459e69fa8e2b2d927c7f16f96a7eab98d7e9103fbb57e4599a1576b8ed3eb3))
(k 0xa5cdccb55d2908d52d592cdd27ea52869ce78cb4d917b4fd5732d721c2bf2b30d34d3da583857a613cc3499652a1ab9b7bfc28d7e949b2679d25990a17ee72ad293f57321)))
(b 192
(b 196
(k 0x4491b49454d5434fb09551ba42f4e99b99686b3c2eb49555e67b9e229af186a06b3)
(k 0x8546c247025252939e1eabb64b92cc4a53f3ef025caae08548ae4c733d29234b38dba42950d4292278cb43661ec881a5db994a4d92ed7e56417e89489d2ed34cd92eef64d59f15))
(b 197
(b 112
(k 0x3fd6f3cd1b184cd43cd739cc1a8eb7a367393eb90799fa7d7083bae678bccff869a61e69f1fcf13f5cf391c2458ab35ccd3cd3e568a4b5c934bd3f3cc52dbceef5)
(k 0x11ae931486a14f534c51d6f7fa426b97e799ce8a9d2b91425297e55b641127f5f90a56b3c39d263d48b5f8c69f9e68790a6c98e91))
(k 0x5dae44958c2e7020f323e04ff3dc9b18c3d8aa363ccff3f64222d4718d2b3ddea9143c3f5729c9fe11ef53fc911847aab4fdb193eb3)))))),
(b 99
(b 167
(k 0xdb031f46f2ec994641ce9174902d310764a921ce6d414e913781b24d61d2c940a9e7c9e44edd28d8c683976949f2e324a8ca668da9e7c80e32598a335b82847a13633e62eb3)
(b 147
(k 0x121c1bf4819eaac9768ca7269a52a2c7c4860ef9145829d294a5a6981f4f2a5225292048da5240ab26d102d33e6430b)
(b 112
(b 197
(k 0x13ca53e9c4358c6649e4930529e592388851e4712e85f3f4e756c711dc8524cda5b07c97e3e8d9ae85a9e82838a95fa6f)
(k 0x294f30b03cb7cd35658f53e3eafa3a5ad3752c9bd8e2e7e96c3171f3e6168d9fa6f))
(k 0x4ee42fd425353a4f30b679a129bac717074bfd05476760b1c7e1682ba4b637cded3))))
(b 134
(b 147
(k 0x59c6e5e83bcd214a5194254709dc8512f9036b4d155a551486224ea0e59bf42734788a428caa683c142532d455fa59a8a7c949274d390a0b0b)
(b 132
(k 0x7d8ba0b130749dc5f8b90eb3aa68ea0b0911d828276779cacd1588a52f313a3e9ea0ef0b4bdd2a78484d67753d66fd)
(k 0xf906d9ca325d93b134c46b9fa98945799ea3a4f5264f389922a909dbce228ca0e464f55ba62222f54753141d0b479fab3)))
(b 120
(b 94
(k 0x4152e379f49d06d889ea909e24ea52e307f9453574a2279a521f48b594818b9bed3)
(k 0x1c50126412f114e4c24c9a618b21404e3454e940e0a39d11799f41dc814e8713145f1dcdaa50899f5d2629feb7))
(b 78
(b 154
(k 0xb3244a513529135474be94a75392268ea2e94a8a6ea027d096cece3534774253585a0a1091fcb51f3ce2ed3)
(b 159
(k 0x90a7254a628ec45050e34494a48835b9c5f14cfb3b)
(k 0x10759b5e76899f485a0e7c9faa4a22e306baccfa11980a62b1c451f4ec7735d23170b3699126292a13988a9e9ab4cc523d014650938cfa0a3b9d668f1114d566d325d2305)))
(b 71
(b 169
(b 147
(k 0x83d4c4b84893b0344c2d3734c8a9d25b8fb01)
(k 0x14c9734c3a602298faa7a3ae72cd090e78e83a49173a25a6849664ecd32cc44c0517899ac69a3a4b98a598a3b163e4bd4f4047d4b51f40d1789a1277))
(b 179
(k 0x1dd134ed372dc1a6e92dc7d3e65a9cb9c2447d54a22d70c544d6e698b71f)
(k 0x11f9dc84e3042d6636c7cc99a8899c6629a71f90a2247ce34ece74dcd73f5d287040e9ee38f871a1280a5444501358be6ba25d23f51f64843b8d0939ca94056f53)))
(k 0x1392496652ba43ca02628ee4ab243291e3b902b706d89a427fa0211351c452141d3971a8a1e4e9215a63f4e723ce313d2f8a66f9a647c4c7b59939444ff45ce32cd8a7d))))))⟩,
⟨(b 176
(b 112
(k 0xef1b3d52d3650d4fcff30c46838a347d4fc946c8389ea7faae8dd953f1709746986fd0359c50a448a48fa893552ebb)
(b 121
(k 0x1423f07d8e93287a06dd434ff3d4e92ec1f4956e9d28a9ea8698427eca27edd7ea1a9108cd1cfab2a9211d31a367d43c8eaec7e7da1a85)
(k 0x5dba4a33fc43d128a81ae1ebb6c9467f98a6e9f6869d2853d4235b27499691)))
(b 134
(b 121
(k 0x1257dc9d2d0855dacd2940c29f1b3f50339ba48c9265d90a13a5d92b31a7834a747d2164a7ec542862a8988ca449d216369ba4e94a46f5)
(k 0x206f50858794e3491a3e853c6d150898c8df0f1dcef112e94ea060c28525c9d4647d59aec91))
(b 99
(b 121
(k 0x2d673cdcb5c8cf153c474a64c9d2bd10a5e9e2498b63b8cf3b22a709fe1f32596a1e91a4e10a1f13eaf0b28efd0b3dbd47929657e8ee5d81ddd39759c994750f05b1cca747a782bd9c771ee471b)
(b 136
(k 0x16eaf19494bb0509f59257c742849248cf146c5b1a4934892f033fc918c637a765d93a19d238dc3c9912e2793e8da2e113355d9e2b3)
(b 166
(k 0x38a74596322d976b332cbd)
(k 0x16697324732152d07d2859210b19234711928c9a65b1f5665da7c40cc948878c8c7716d195992a4ba1e4e84bd14c940d2d0864b912b35dc6c2d97a04ecb71953a451d0c68dc3d92e1))))
(b 92
(b 136
(k 0x10a30a84791f491554bb0594c57a5089e5da524794a448fb0f0c218542658d24997619ca11ccbb1e57a5192e3bc0c990593b91278976b3)
(b 116
(k 0x129749048918440c5a398ef43e2a40dd220a744ee323ea3a8d91b819d211d428d6a38fb194c43392f033a6ae1aca723c298d69787b24a2a6a44a5e83a3a237191c65a74a4ab3)
(k 0x232b3274c905b6480d4712da4479599424cc949496e952324884896f037a92e42a1e8a9494b445dea8aa628da8a77a9c96a62a7ac29dc3d92e1)))
(b 78
(k 0x8dacce1324ef3fd0f09d6490abb1273252381a1a7fa4a505253a47d7a8c92449d3d4ff94b0c4b9fe7087aa4495135291f4b32158610f4ab24853fd772d)
(b 116
(k 0x1134f3248f1acf925430c89a79667ca14598c2349d25ba5d25)
(b 124
(k 0x16648c949543d2f091508fa42b0d2915d81a6ea7a4a8b8d242847a448587b6446d4e85a3a5e9fae1)
(k 0x1672525425e523e922ff062a14978cb8453d178ca525e966d90893c5251689128485434e93e5a64ca522d6a14953724af92368c8de9da534f3f4fac3)))))))),
⟨(b 164
(b 113
(b 175
(k 0x97bc4c734cbb1bc7f0c9789ba99a460a14ed4c639e2478be3cd15319ccac8ebf42fa7e95844a1ca117dba4d85d9ecfd31c5f26d920f69d26c792842853a86a86988f27ea26733b)
(k 0x2b7334ac2732f3cd51948f6699ba83863e532f90a7e7a92f1027a9ba4ece5512453386bf51948c949769293f4194b2ecf53f54709))
(b 120
(k 0x1391394392226f1343d09748f2429ec3090e9193ed324a9ca42cb13397821e7a9ccbe2651a46f5)
(k 0x2fd2343c879f243a46298beb79964193e2727abf57f3b24a2736b7c95251dfa32e12878a14943d57efd3c478c3e760f684c3d252fcf391a6d2f)))
(b 154
k0
(b 158
(b 174
(b 113
(k 0x3aacc4854d44a4a4d844bf49b3cc699c9ea9d2fc26e1e3153a549064bd2243cc51450310f4bc86419522da3e79ce52ac9)
(k 0x234a922c91fd522547f2cc9d4bc8318d0e4fcec32d2209ca24834ecbc9caac7128c9543891254ab5fc7c33d56368a69ed3aa499613b48c6d0f494632fd9209d2148954ced1f54e729b))
(k 0x8dc646d3d5232744ec7b5aa370f3f44e4cb83a8a8dbcc142f52463236a3a3d626819fabf0835482d5565e937212464da071b4661e5fa3e799f27e91f3f5137a84da85130a18dc0cf32d596c9))
(b 159
(k 0x48d4265aa50d4a4bf1235497e4faae65a4a7ea6d2f125949971f07ea5f2169a525da4a050a76a67ea24375425d8d22570f48cfd4e8f2d332e72b5)
(k 0x6eb149102767eb7ce46ea45fab51fd2309fa6b219da2a84aa693a1e8da469b47c50a4a1214a9228aad5477e97689a3ebf))))),
(b 146
(b 104
(k 0x19291275454547940c7d0fa2cacd0f)
(b 95
(k 0x7522f5215214e4b92acbb1de9d196779f27a9fac9047ce4b9b595ab3)
(b 194
(k 0x434f324509274fd40c2352250966a293a77bd49c9ea6487e9853a3ea064aca75550348a1e1eaf35992c3096e558e25091239)
(k 0x10aad1f4bb17ec910ab32ac7984e87a12819ea8d9de7e8f58584e626d73e4fd4f8913248522d964b))))
(b 116
(b 112
(k 0x1e29b84ea29ec09b388c23ec1cf19cb9c3ce7274a32d3)
(k 0x1125ece4fb40c7f2b43d030a8da6449f698a14e7091a25f68a8879aee70ef6693e893c47f9c9d29d04e68af13d9de7c8864781fe63073ece93bdcec9))
(b 101
(b 186
(k 0x91272468e969a151d2fd45142428fa1e2bf489d28eb249d046c1e72909e28c9a6b3)
(k 0x16f9cc3435df69cd1c192fb6bc8cfd04ece572f140c3d54645812e72a33249d2ad4f2ce8e1a691214c947503274b30857493a7791a64967399a87aa8cc92ce4709))
(k 0x10b2b48f0ef9ca427a9a6cb3244854b7490a8a9de256d37a874a34851767264af428c856591d106ef22ca716d0f6497e7493a48a54b3))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x800042040100080000000000000000000000000000, 0x40000000000000000000000000004000801b00c0100000000000000000000000000000) ∧
ClosedState 279 (0xc0040100800020000000000000000000000000, 0x40000000000000000000000000020000023a02c2222000000000000000000000000000)) ∧
(ClosedState 279 (0x800042050100800000000000000000000000000000, 0x40000000000000000000000000000000801a00c0080000000000000000000000000000) ∧
ClosedState 279 (0x80000042040100000800000000000000000000000000, 0x40000000000000000000000008008080881a00c2000000000000000000000000000000))) ∧
((ClosedState 279 (0x2004a040100800000000000000000000000000000, 0x40000000000000000000000000008000801a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x2004a040100000000000000000000000000000000, 0x40000000000000000000000000008000801a80c0820000000000000000000000000000)) ∧
(ClosedState 279 (0x100800042040100800000000000000000000000000000, 0x40000000000000000000000000004000801b00c0080000000000000000000000000000) ∧
ClosedState 279 (0x800042040100200080000000000000000000000000, 0x40000000000000000000000000000000801a80c28a0808000000000000000000000000)))) ∧
(((ClosedState 279 (0x100008042040100000800000000000000000000000000, 0x40000000000000000000000008008000881a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x800000042040100000800000000000000000000000000, 0x40000000000000000000000001008000883a40c1020008100000000000000000000000)) ∧
(ClosedState 279 (0x80000042040102000800000000000000000000000000, 0x40000000000000000000000008008080881a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x800000042040100000808000000000000000000000000, 0x40000000000000000000000001008000883a40c1020000000000000000000000000000))) ∧
((ClosedState 279 (0xc2040100800000002000000000000000000000, 0x40000000000000000000000000000000003a02c2222008000000000000000000000000) ∧
ClosedState 279 (0x800000042040100020800000000000000000000000000, 0x40000000000000000000000000008000883a00c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x80042240100000800000000000000000000000000, 0x40000000000000000000000008888080881a00c0000000000000000000000000000000) ∧
(ClosedState 279 (0x4a050100000000000000000000000000000000, 0x40000000000000000000000001008200803a00c2000000000000000000000000000000) ∧
ClosedState 279 (0x2004a048100000000000000000000000000000000, 0x40000000000000000000000000008000801a00c0800000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 146
(b 112
(b 176
(k 0x26489368ef494b43f52d48a0a799124db4c2a9aa3c82d93c4cdaa3d9267745d22ab)
(k 0x2444b50dbca4a4da368f96a85cc4f141c2165b1b49da4c0d0523e16489065649565aa44859aa7a2dd4945c136fd85a2e4797a84b249996864a6c0cac94d95691144c52fca92664af5))
(b 124
(k 0x1055e9371923c455fa448c58b9569286a9a66286862956528e24496c858ca9c26e2a98a0e8b9178c952bf23e4d8d526d0a9289d1e485204c3224ef8c9fb1d)
(b 160
(b 119
(k 0x524d536bf431479226924ca4a47c793f5568cceca9)
(k 0x8c9e4c5091a49565bd5416f5937d17314da244df2a51755a32117a2ab33546448c953a42a9c4f6b20db053cc9b559178c93a9918136a8a292d58a84ed162ea0a3609ba2c5e3303))
(b 178
(k 0x8eb54791492daad1940c4c5192e82d9e4a75583b8d2a3a9da642a442933b3c91653891989a68e86abf4305065e91349819b4524f2ac8c20a9a645a3a9d)
(k 0x11717244305373351f2462f033c41fa654c54936884c5cfd435564348b6985648ab8c95178c81df178e92319505112650b2d)))))
(b 121
(b 186
(b 154
(b 108
(k 0x991dc6939d11)
(b 100
(k 0x7a8fc9923e4dca4d51ce4da9e5488d9ddab31)
(b 96
(k 0x13b3ec9b47d314b4c91c55144447e8a888289f43d4d9a729)
(k 0xf54a43d3ec7905560a523ca3aac9669934c39cca27e654c5457d926bcab2a48a49a5592e9663547726c934b5a6912fe54936609664c84cc249b2044d952771a4a2126912cdce4f9f4c9))))
(b 124
(k 0xbd2cc9d091388d242a9c8123c9f254ab126479c64e95673ad429cb35493ad50b65f84aafd267190a0b6bf38d029b)
(b 112
(k 0x16af3274d3154ab4644c952bf0715493a4c936cd2f2aeab296a92889a6d5)
(b 160
(k 0x1c660994d322d4529cb509928a6d5331413729719326296a4e956f30a948b341969b2d5224c98abf)
(k 0x4dbec37b54cd394153acc4486b4d22629572d0ab369824295e6a92929ccd43414536bf1a65397ed548837b4c7d38d3b1519a489caa08a73cce546caf336528c9591747d2ad7edd)))))
(b 176
(b 165
(k 0x1f76524d324fa0e8da3a549cadd354bf34cab4a4792144bdc6aba365f8e37dac699859b54992fe6af5036afc5d524d3489824495e0f2bf5590b150bf488914fcfa4296669956099aca44b334e1b2d)
(b 193
(k 0x1dccd069418a23c9a65990b2d0369a4d34892a5590b153ec2273d7d9aa66966f5099668e79a8ee39c9b47d3738c77a49a615134d8d49314c134c952ce1a65ccd26c9db8d37425f6dd)
(k 0x3eafd0d3cc1f56666a1a434cd489dce523285053a3e771949b39cfae9)))
(b 96
(k 0x23ea0a3681a628eba454b25090c9949a6428da4ccb4dd07d3f5d272b04fb10994841c24e72fd263a45fa5a25e5b38c676492f74ca5fa78ad421afd24e52819f64c9d29b)
(b 216
(b 88
(k 0xb38ca3ac919a8cbd434cf56ac5426e32729aa868db2d)
(b 158
(k 0x8ca069164c6d0b4351d)
(k 0x304d526ccd2bcbf2a41aabd54a167391e42d360e2912746d26d9a9306a93b1549d0b265ea819f6132fb4b4c98ea1a9da0e23a71902c91564e8da60c5503264388d54e95e4c9564dba652fd)))
(b 86
(b 134
(k 0x2b2fd3ec4bd2249a6729515032524ec54f14353132519)
(k 0x99274c91ea8699231846e52fd74849ca4d3464c92759b1f094aaca37e9924e92678ad49493a6ea2a72b047aa2a7e8a24c848d0503264fb8d9d29b))
(b 76
(k 0x2eaf54351540c9b46c554d27daea4a49381aa2989eb3304cb55ea8aa1a4da765fa0e7dbf440d9297a5af1)
(b 66
(k 0x4ed9b1f354e9274fd454b5304a09d286c243a6528c96a8a846566936a9832f3c43a652a0a628ca06789371b11ba490a4e8852762a64a0e86884a4cfd46e06788b3324b526e3375)
(k 0x14911b7ea5a8abd4c941c649fb033c498bec1c5e25a9364c97f19))))))))
(b 176
(b 96
(b 154
(k 0x1f7314b55526294c95515041e81de7e3d1247907aab54e4a2e9f769)
(b 142
(k 0xfb47475030fa99b944f59a4ca0648c5c38e664ca068ec3409986a869ba13514f666fb)
(k 0x1050a769916819c65f83c9b4d242a443e84a034c5d7e795551d38d69494d33683bd4479a2eb48fd1a53345eb26d0a2ab1558bb4d2242c54fb)))
(b 101
(b 112
(k 0x1377b294974350718cbf2a42d042a6cbd23c77a49b41c477488f2d31344b4c6139fa9b87ecddbe4de2e8385118d527d)
(b 94
(k 0x42d36e32fce92d471099369d253c5d51504252818a9291f4d3969f638c992fdeafd04dc561674a5aa89ea5ea4c3ec6d09c5134ec60a2c1414631c6167718232b0298a3285)
(k 0x7952c542149b1e4bf7d91238cbf529a61a66d1e4faf51841b5324d98217e773e87ec2d3745d4add04296e4a94a82e9)))
(b 91
(b 193
(k 0xcb0d1f4ab45d5934c156774889329549394bf36c54fb2148b88f9dd7e71bd40bf0d2fce5a8a2eb3)
(b 179
(k 0xcb3a4dd11ebda5a6d2f5372a417b4b349ba113abcedea14e698a8d31a4832a53796a369121458dea5e9caa59d244d3782a36b3)
(k 0x7992691214e9074954ee869ca49acc55834abc992152d369ba0c0c9df6699baa889b8aa32692ad2d03d3794e0ab859455e774889dbcd2d15b5eac647a169bc156725)))
(k 0x45c999aa2662e79bd54b40d2708bc0eb294c551d09fc95225794a56556e9))))
(b 171
(b 96
(k 0x914b42d8ee5493e8b89f46d4677ba4a0864ccd418b9ca96c0c2452d3049b2dcf38aa1a11d3ead481a3b2d4948b47d93291258da4e94a664945164a9eba4cb545295a845e7aaa917a2ba5334a582fb)
(b 86
(b 134
(k 0x1f6e3163c0a06aca33152644957a93a06e934c7eab299a7aa29f68ca52f5)
(b 120
(k 0x4a4ef3309f2754594c5cfd21499092b8c99515f626503455358bbd541)
(b 113
(k 0x3951714581a3a92b24fd0fd719f63e99640e2e79bd432e4a4950334d413be2ee9)
(k 0xe9a998d0d4a431c5c2d862a2a0634893bed036e90a117519cdd249ce91539299693a32f52748b9263493a64ca6ae8a8505d2634a5174363e9b))))
(b 101
(b 99
(k 0xa79e4892647d0451acca2e8fa914343eacc7da32850b33d4fb4a5223c933252068ea2a96a4a0ee6b94a1a6d)
(k 0x36c5c7347d533a50d49445d2274a3e713ec8b91e3e926998b31f64ab50e97e9227290a868da7989d22c992dc6d2948506d359f62ec1))
(b 186
(k 0x1d2fb4b4b5434f3094c6cee8c96a65c5c5ab94858999bce9274d23196a72a2e5990a9b)
(k 0x19341434f34a4d51b4fb2c286a8281992ba86ad15f73339426a9d819a67da3294a5a0ef549dd4b394cb4cc8f26cb5b085665af5455631557aac699a8a96ca4db17)))))
(b 181
(b 96
(b 164
(k 0x26d31494dd053c14b526d3b4514529d438b9fa1233b50d314a4b551e4ae9)
(k 0x22f1529c9126ce33cc25ac98e892902d3594c974cc4f141c8b9d206938d053151593032ac1e6b526ca78a879c75927191f1c44dc5c9696afd11f9888f945368b94635ca35ac95d329))
(k 0xbebd29c770ee6f9328b97ac135c1e4ee7e90a449320b6df215029b1d2a7a0a252e9719cb0b0fb398e2489ae649e6a9))
(b 99
(k 0xc93ca544ca14dd2bc265ea7d9926d0656484a2883a4a9ba428265ea793e8e34a4bd1bc993ecdd36871a14e91c653a2e5b4a5a6910b66490a3c886a15a6524da838f53e932b3)
(b 120
(k 0xfa811946d374992fc3e81d25142b4c6d3b874b4ce31d2fb264ca4e84ca757a91)
(b 78
(k 0x3e9eb450794e8fae9374b32fc789ea5e9f6428ca229193e92a94a0e4c8f5374da91)
(k 0x12a79524f534c7d12a399d24c9ca3b871a54174e63ba9cd74890529ce71dcfa6305148902274fa0f2bf2447d4a9aeb5))))))))),
(b 153
(b 112
(b 176
(b 154
(k 0x1c49b134b722e35a34bb25cab)
(b 91
(k 0x1c9f4f33d411cdaa48e2488f345d133e92f3910195a2f330fa97a9e558da9992e898e321)
(k 0x1b4799aa54a124d98a7d0b19e67d7f9aa8ba920b7234ac26e4697a124f45d1308ecea9e958df639c89ddec51cd65c9fa84a2e4f44e4258d532e49b20e809eb490fd9da9f2145e6679)))
(b 134
(k 0xea3ea27071458ca3a1268ca623ea27079c848e7707424fd909e49712183a3a8ca127a9ee8b11d42e4298ba448e0e89a3226e6f2732313b9caf690a4cfd8e92ef9)
(b 99
(b 61
(k 0x1272f48d1722c3c9bc3c9d3011015c85d1bd2322e93404f22b931485d33b)
(k 0x9dc1d013a48b4252b45c1acda3a8de328fa2e45b64d011bcf21f12b41e92859fe7487cc65073d62f6309d9e4860683e45a0237852663074647cc5cb733))
(k 0x1f4d64f16cf93a41751e1c9d237a2c29339514b27a9fe525161398ed253b4c5f2475d28d))))
(b 124
(b 92
(k 0x4cd2398c1d0b5151909999e0e859f296b74a2a6299a4a7fa5a514e94b4ff94c040f8f2219161d2969ac431f4ff124cf13)
(k 0x10b1173e4ce2427928433a44fd54a66d5525013143c83ccc4ff629faaca8a84a323fd1926a62a928ca43076e8aba5307514ff4b42c9f29699e7fc66029b))
(b 130
(k 0x306168ea1238a029726d1715180a7290a842428b7fa32969f2dd524295fe3e52d4d6327aa7225b1d465398b84a9ff294e509504f574a928d)
(b 115
(b 142
(k 0x83a4296a323e9c44e52296a427494a7fc44889fe909328c84062e4f4cc5b4898a9b2ec42dfe749f283976c1)
(b 82
(k 0x3fd4a78b4c1d30b45cf169a3aa49c4c54044e5223e8a7a54f37fa920394ab4c7d1c489134a9909d31111742d0169a328e98a9b)
(k 0x34ce92247d07d4b9d29c912908e2611113fd8a69a2ea29167ca428ea026d07d96890c24ff40445d82e90771b6ca31a1638888bd50144e6a0fb7145de32d699f291)))
(k 0x525012a5070a574c25213fc83be44e5569aa92888fa0fa55ce5453694a4a511294f37f8305ff0b444284fb0790a2c11b073fd219da92127073fd0b40536609071e4ff48441e728b3a62291)))))
(b 161
(b 85
(b 147
(k 0xc51b4dd244cf21667a72a89ba292ab2547d1dd4679036cad15375464e549679232d123a5a76ad9aa22af546656f922e888fd4549b4643691252c465605b709e49b1b4b725c5123692d9)
(b 99
(k 0xce99d24fd3cc0527144338f29b8b63b9fac534c1b54a808891e5928a852cadb288922dd1c2bba6e03cac48f3342e9e7e95759d373e6760794dc1a7d2c4f33f64e1e4fd56e02b3)
(b 111
(k 0x54d3c0cf492d88096cf21e55274a26c91493c8ee8bacc970ad9dd66f9)
(b 159
(k 0x36445eae45982dd4dd112223bacc859bad3112a9)
(k 0x93ba44b15da7aae59a2e64aa49581aa5a76a9be495aa26c8aba95370dac52a4dd96a2a9d9aa0a58bd4d5b59d154053734dd26b01e6031144d3b3592e2a6a3549a60d6a3324518a6e959e4efd)))))
(b 99
(b 112
(k 0x7ac8cd31b41f2372d91f0122c3f4f399a160013c8b6238ba1590e0b91f3342c8652d3758d0145899c9d0138cfd11ce9279ac23db2748b648821a45f24cd4f4ed011d46d45d1657)
(b 124
(k 0x812a4c51072491626f3356cfd2d8da489ac314679984dd5b5299d233f4b62492236a247503695d023e89e488ea1125b10c4bc126b3c82bd242b65b3c9222b90747519448fa3acdc629227fcaccf01)
(k 0x2341454a249d244b74a1057384dd14489548da91)))
(b 134
(k 0x719b43683cac542c944411136a45c69722cd309595e2a08f589e4e91aca33e64620e797891611e3b9e48b07d3c916589ac6125e22b3)
(b 120
(k 0x3fca533c1ba613e87a984a5468ea62846b14b73a4daa311a06151cb4dd959f245913749629734c144e34e4654a4da1c6a525d393d50131d1a205a691)
(b 92
(b 75
(b 73
(k 0xe93ccc74ac6123c7d22c528ee36912cf18e899e6911198091e7f9e625a894ee26c9)
(k 0x225926d16c44d4688992e92442254610d22278c259b64638560f8866789e295194acab14951b14713fcb1048b316cee790808be56899a69e8ca559e68b))
(b 165
(k 0x1493249125cb31498aa3a9da22d905b44952478eee9)
(b 195
(k 0x33cacb13a4f323c2959e8b9e674c4483a221b2c72c48fb3844c750341cda4448f40d076ed24338b6749b27c9224592f3b)
(b 185
(k 0x338a7132c54953c28d12f311e1eb2d525467c92259b8c3699e519b28a9fe489e6c7)
(k 0x5892e610f3449c6959461934963879589168882c4dac9244b338c5f4b1132a51e7c91758a9e7991612b80b249125d8e43)))))
(b 176
(b 154
(k 0x6ecdcb12ccf32ac225ba558ab5992f13)
(b 204
(k 0x1e4472440da9147b741e63a718da6e8e2cf06b23cb13c916b3202598e2489526e97655912d9)
(b 189
(k 0x1ea31912a30c235acc06d628faf55187922d660f2e318d2eb70a33c9b23692e38a947a8c60c69736a52449a63894a91)
(k 0x3744e52d3589ca8d6f5ed4b56ec71313751ab68a966bdb8cb11274dd4629566f3))))
(k 0x256a32a45d25c89284dd07eb25423c92ea511351b14a499e3c9b24b9d24acd93e4e959850d74dd3a4d92465a71)))))))
(b 97
(b 123
(k 0x1b28d1940f32b4ce3a2246580a4e9d9fc7111196b04d5)
(b 63
(k 0xc691518860ba9144c43315725091b2d2cc5c982849aae91135ca6ea4a4ed923a4aa76629665091aa4982f9)
(b 81
(k 0x3c88c12c6310c6fa772d364c1a7ae4276a4dfe1651c9c49ce674c2444cf2b78909e4e985a4e6cb8c48dc693a1289a76f9)
(b 69
(k 0xb903cc757274a26599b223b2b7cd9c1b45b5852b238c69d8898f3113053b5c9f3370a331a26858c142e46979f23d4d94556f3e656e312d95a6646a767c9d309)
(k 0x3e96f2d224712cca13642265a16e65255466a982525f247)))))
(b 193
(b 112
(k 0x49d010939e4d631aeeb3972849f238cec424ee7a9f2d51013856e508c22a277425214dcab077b1aa6909acf22032b6cc443a61683a228e9b20e993cee029b)
(b 132
(k 0xfc513ba442248e4847f404df354ee79023a4311404f274982a3)
(k 0x49d3621a22709ea308e6a136411d4664a263b9424d97222b491d44569329475114ac9941cf30101b64311474614065a7ca7203ba6e76469e592c5)))
(b 177
(b 85
(k 0xa30d64899f2d324432cd2716749e16e909dc852d71b64709127aa6ef9)
(k 0x1c6e9276f928cd14bcd959d271c65c8da3c99268cb41d2a333cc93654f1e65a599836303ca359e6a8f944566608d9304d518a69cb4f940572305474b))
(b 185
(b 85
(k 0x49d2d3e438e228ea0254a4e791014b5c693b3c62b24a48a4d45114a55d484cfcb5c6d907091dc60ee79364d6298b794d3623ae1355f2b3)
(b 217
(k 0x719cd1a50949444f2cf08a9e51a9698274a8cd5324ff0455c29b1c6928383cc55aa7f826e6e529e4d335622b3)
(k 0x26df2b3404c728cd307ccee2a7a86d34d2990b8c4d65a799aa3564215f59c7693271d26c874c059e7fa428e992629a608f9d9aa93936791c2d93a5015bd664f)))
(b 89
(k 0x28e9dc44c552c1c76f31e76e12764bd3b3cb4c3fa3a474a959922679466c9294b5c669d4c6a9be3d52985a0e34cd933ca38e8219b42e4775999e4d912790e37091a8eb662363)
(b 217
(k 0x4b5a70b4452b4895262a3ab903a5c70b949ea252e980b3cff08d4d61684a56709aa3863a8385ccad474d622b3038c633cc4656a3)
(k 0xf9af9e668ced010b3719f2399528086aa52e334ca94057251d2c6288e53d5268aee0a98ac2ca3809f27f)))))))))⟩,
⟨(b 99
(b 116
(b 97
(k 0xcf1b4ff1f47f2dc2533b47d1146442811312987683a3e458ba89)
(b 85
(k 0x20ab73242487a2787b20592651f4990554c912b302aa647b1766e8f8da3a9563e9254dd1f524f341ce2dd)
(b 112
(k 0x7733c10e4e6e88cd06ba82ae298911476927120633a22838be89)
(k 0x17a8117c9f1bc6702f8cf0346926408de2ea247b1d47d30c991a4cf01e97cd2408f63e8ee1f469205baa307a409ba388d23781e9c4991240f4be7f8b62585e378ce369a51a44a2ca9))))
(b 188
(b 92
(k 0x13ec9244d70915a9d451b2c8913e338da931dc9716a4b9161fecb2f46f5ac8b36d466909127a2a4b89728d2acf)
(b 108
(k 0x4c994374ee7ea440f4ee7e8ca8107fb6922690813b8d283ada79)
(b 124
(k 0x797ead4592241956a4aa4ca9)
(k 0x7aa44a533c1e4a94c8409fc970691d702795b81fcee67a04104fe790fe3b92e45888c54ff576622c9a54a3d0dd3492a4b97a0fe6916d1f41c7725d6e0eea322cdd16c9347cfd25c4b8b28fb3d4a6d))))
(b 180
(b 130
(k 0x528b4b332ca90795296699)
(b 95
(k 0x528f24c9fc3c86dad49f47cdd8b8c94c4dd8393265a4413cdb8b93283accc3)
(k 0x9941d3b2cc2453e278be51db665c5c6e9560dd48b6c5b28c4c54a7a9ba7f8b9a4559225b8e20f6b3294a32c849db6a5c5d3f8393b5063e77)))
(b 124
(k 0x8ba94ab2253b1d4cb41ca4ad69f8ea3f8c338a0e932a427e2e7b956839fa6da4a1d4793f48141cf75a93b56d525b)
(b 108
(b 82
(k 0xaad057f8fa6eb0c553f3fc5063e998aac7e929fc44f11557a847c5a5b32e92839ff25)
(k 0x6d2d8fe99254411747d12416e2a7fa6a8123449493069fa78a1a1dcdd16c65234a932c6f798a0c9cdd83a4423ef51e8ca929468384f28d1a69))
(b 92
(b 204
(k 0x16b2cd3f28d333f4f11c493071598ea27d324492e27d524cd965b)
(b 212
(k 0x9124c52922cf3f4f11049915251888cdd1f495fe69099599524492e52869295965b)
(b 228
(k 0x25b0d49c4d566459463ca0e6ec0d0f3fd0525c16e2e839e23b87a4b99e1ee97244a334cc499a6ea399eaa9e6ad92620f0d1f46992a067e84896c6933e6311)
(k 0x78a3b314fd03515353d4ff4b50f0913492667c4409182c1e627aabb25))))
(b 84
(k 0x27f1d5051f3d449e3eaaa6f113fc88c9449d35819fe1e62a9688ba94b3244f38887992899b95174ec75494ff04f3fa64cb8fd643c932349120f22d88a7f22ca326459528751c4f7474a91dd6749)
(k 0x33e62968f72de2a78a3a9a89ac0d32455114d4a50b77ba4f318ba4a22e6916c710793f9963892ea522493a666ea4a49acc16e228e91d3ca4a99a4a0e6d))))))))
(b 108
(b 85
(b 82
(b 188
(k 0x1493fcb8c95112ba8aa0efd0818a9fea2abb17)
(k 0x45cdd3d6674109d96d133fe82b087e96c69a4c541a5895662ab4a0b1120ea28ee9fc64f1107aeae25c55d5a53f2648d54d557aa22115b59164ca665b375054fe9325))
(b 142
(k 0x6110d53157869e62fa3e252ff41d154b5b69344c9a9323e902bb4948ba66caa6a8aa4a96a52141abc4ed261a3e77)
(b 92
(b 160
(k 0xa4c5537265452764ccb48fa2f35133889324b4f7555fb2903ced63ba46921089a4f91725)
(k 0x4355d3c53547d0744c0eea5348c315494434c234a6a828898aa4a4cd241a54a86a5aaea0e219feb4ca45562e879fe82a92a0a4a998acca5492962b11))
(k 0x5ea048b184a908a519a47f95299069497028aa8a1a4918c902122690846141c9f2065222ef54cd05454818899409906a0e4f4891223293444893f457633073c4c2b3))))
(b 92
(b 94
(k 0x17af10ce418de693f48b17a37929279e65290245a4c0d22d4999677)
(k 0x186227b24c434ff444c2a4a7c77224799b6069889ea3b2057a7e88aaecde6e8412044d1cd3ea309210f5e9547d17c833094a3ca4a3b9328b))
(b 141
(k 0x1c69345d0730ca908ab8d26a326424d2545ca93c51106893374512a54a1bb2783a442a62e268ca6e92692a2c45d2688912269fa78a4ab31299f8acc4440ca4698ba0e0f665a448b1929f929e279)
(b 113
(k 0x27cf261a0cb31ec2da4c419173f4933d827a4c831bdc69122e8b)
(k 0x26a8ad05454b416dea3cd242dc641bd257aca4ff093489120a53ba2c911a4f24c8291948ba44c320c28e2e929064c9e48f1127c194b31dd263c85b4f8e60def335c89a2e92af51705)))))
(b 117
(b 92
(b 107
(k 0x15aecfe338ee10d16690ff4a51152576611e41ac9e1f832c459e649ea91)
(b 104
(k 0x3c44d45c6d0f47f12e3fa4c45c6d4ed9a7711788a82c68f283abaaca2a0db0d06d0ec56927f83f93c6d1dc911666269)
(k 0x222892092686922b306d2ba86a9261599163c836aed9203f9b9ac77104651254987e7899e5348a7c690da4b966454db4b55d55d4925d76a3)))
(b 104
(k 0x8194a323d24471146489024192f372922687a3ca322e88bcc4f14a515649a4a90da1b5490c5197b9b61e5267888324c9e252e33e53b2a4ee7f)
(k 0x9a45a8c9f1746d24c5aa5c8909a9b6815192e0ca7f27c9744aec710f21e46d49912459761d4714ba0e51acc07f54974a32d4b38c931414db36a0e2a59291)))
(b 90
(b 107
(k 0x1bc4d5762e8fa86a7e41a92799fcf113e2ec773f9e6a499a65a34a3a2a949e2544611fd76469eadb)
(b 112
(k 0x49d250325d51625695649909ab3d1a499fb113c50709388a06a4aec176db4999a3f92f19)
(b 103
(k 0xf27f1b455134719ba94b6c6e9eaa4a2a6d897455fa8d)
(k 0x16c729aa0ec918412d9a9730c8b38c649261bd223d93e232cf3c8db3752916c6f458cf1744d32445e9294992dd3c4fd1e22692a67a523491316d293ba34fea5))))
(b 81
(b 92
(k 0x9920c9325c4d4c47d2ec2cc7f4c99ea91223f86933579584f54447136a9222f1153d276e84a5fe9549cfd3d44ce0e9aa93114567607f3493459244411ec951c506a5)
(b 116
(k 0x2dc7f1a4751c4812a48b24ca3)
(b 114
(k 0x5192e550e4fd132548868286d1e4b32a6fe4b9fa7f049e2eb38c9fa94946db)
(b 104
(k 0x8aa233111f3d4fd3f9b67d1c44cd061ba691e62e8e932114fa54d240e3274b9166d932519224a80f6228309add25ca93fca44ecfe8f9666d8e2134711fc33e4e8b9feaba971f4fd0b3e50719)
(k 0xc2db254a31b49322c9f25c79204912926685a868aa4890525c5536cfab3)))))
(b 135
(b 101
(k 0x1171178c8da329294a9763fd15126f51cc973e9fcc91265d99e3992a4b99248a3422f494454a8c849cfab35da5271)
(k 0x952de76932a4cd19e4192a5496e9703da0d4a71a2e3596e4aad4992ec04f49acc9904f99a1645a94b5418a9244990519999e8b8e24ca94973e864c75152d5294a86d4a549464a925c8b2ed6e7f))
(b 180
(k 0x8b96654b6c41d224f9264b8b35d8971fcb336ca95bb34e31c4174b724c993f96a1178fa4ccf1c49959836d1609f533f96693c5c3fd1552d278fb3d4a83)
(b 72
(k 0xa327d4f01a51aa94893e4ca0d291c49888aa07174ccf13f59254a4aa88da11a6907924d92349164bad4912a652950999fd454b4fa98a3a5d838dfaa32448b24c972ee52b7)
(b 63
(k 0x714192e499224c976b309f8badca928c7e9464893e5496e951664c8e22cd065a9264b86da4c9f4a4bb25d6e16ca3234731e46f36cb720c972a52b4f)
(k 0x27d026b3347d2a48d26497117599320b69f0ac6713cdb5288d5492e83)))))))))),
(b 116
(b 124
(b 97
(k 0x1ac14c7f194fa4d90a1446b104630b51c892b9a626546adc9d1d414d2323d1a9d8c6262952dc7d5a9a4d5)
(b 153
(k 0x11378a1719515234c5291ba06146bbd139c96e509361aa469a4255aaa4984a126e6307)
(b 146
(k 0x24c95308d32d11d96a528ca6271061b08f19591ea7a1225af18ca343b65a9396e94a32989ee9b3546391e598fd2a6a71fa9b2548f424ed8e8ef3de62b5)
(b 83
(b 113
(k 0xc7388d69d50d371947d1668f4242744f38a6c950e6bd)
(k 0x4dbecd523426d8e5e974ad23c2f51a4da56849ae47c8c35c8b5093a4a91e0fe71275366f0a4af63a89a567791e9c9664b49b8d83fa849d1f49523c5917e9597a479c42cce24e8b29b3568af1))
(k 0xbd03f6397a919fccd16a9599a8b057428de37cc73c50b3fa6c95)))))
(b 134
(k 0x8da229711d7c9e2839d27da36854c424e38bee8ac091a50a2a3c5133bca3a12779f31d9c8611120de89a2bed0b3bd1598a7426a88a5c8b2146b6681f4d773c1cf140d4e10ae713d2725d36b3)
(b 154
(b 176
(k 0x12f2754d2939d1b1094497a929cf1d212dd)
(k 0x8d42cb54543f9364496b1d217034d446d2e4e87baf51a319ba0f425e371d3bcdd5aca49a8fe4492e9da4613a4b9bd234d9261f469254b7164892f56afb))
(b 164
(k 0x13b2d42d58e569fa9da26938754b90a2c8d226d1d09b4756a5e8c23899b4544a75110989c4853d92e11d4bd7a7ea227325c16a633992e9b21512cf11b638e24d81c5367ea749734d6add)
(b 129
(k 0x896c98c8d4549712d7c9fa4edfe6c89cb032d78898a5e2285136818e283a767fa741449b3e91eae90a3184e4faf141c859e29b0fd96c451212d20bb49a9e33940c9ac44e2b3)
(b 119
(k 0x25c16912539364a8d66bb3c7f3841e3495e98e5393670a56d939c25dfe73b744b83f98497449ce07e8ad2e8913d36b3)
(k 0x5990a712f4950e198a22699a4428c27d10a389c2478fa515ce4b9a7350a32152b2b53570895a15352ac951f52e73adcdd)))))))
(b 91
(b 109
(b 153
(k 0x2d7114a5353c4b5078c85c2849d2a49f27fd1c4c60e7fa230b)
(b 117
(k 0x18af7078dae8e2d73750dee86abe3dcf14457f1e288cde767b0f742922d3)
(k 0xc94ad7f59d4756d4337d2720c5a906b59ee77c253b53d1311a6fa221c23894cff37d119da8e6ab342b7114b9e285a8e1a48d1e465254593547d23d4ad7)))
(b 129
(k 0x2848d24cd544446a225ec94ef032642e1234ed96864b14b323676a497a276c5889aaf1)
(b 119
(k 0x37b9c4ed2e85885c44f1379aa14ac93fb5c0ba44b3e2292a8a868225b3454450d789cebd)
(b 117
(k 0xb77bad5473a4fb4443265e78a22449aa69cac444de6aabea7886b3d5f46c4d24d4753d6a21a8e9d2a7a4ab5234f1445ee73)
(k 0x294b73252521678cac8316721ccfa79263990b24d454ed4f494dd34e56a7107929e2e74247887bb24cf2dc78b54969d8c92152513b36592f133cd59593b1c407ef1495927f3bcd543a22d7)))))
(b 136
(b 113
(b 124
(k 0x10784bbcf726c930b5c352284a4652a3a859da26291235ee4eb1d2509cc352177831cb231a449d2568a4da9e2f63af1)
(k 0x98a42a504f3f9ce67adc1ce7d318e6849314896e4692a27a2a529eead3747b95a83aa67888ea74b71f4ab234e63de2a2b49d2cc8d54c9b9c9bb0d))
(b 176
(k 0x4c42953f7b9c244afcdd4d521334e7)
(b 99
(k 0x4c58e7f9da3da36929c3074a4ad39cb597a8da9e2797e9582f6af2393827a24e12946346c3cb24859dbc40a5509e34954ce16495a1928ca529cb1cf18697ef7)
(b 92
(b 204
(k 0x52bb410b0d48d7a6ba8ef740ce710d294bf5e85ec353749c5914d4f4ac93b9d92f1)
(k 0x5e94a94a730d1f47321cb30a59a83c6069c9861a73ab42243b6390a56b343b58e7b92778afc2f55a095ca531abc1cf7294f963942929034351b4b4e129569789cec9))
(k 0x10d42bdce1042af59248bc4b314a839428587b9aea5569269297e11d5297f494fd2b44d3b2cd0d788f1525234355315a9590e5fced8e7f)))))
(b 96
(b 109
(b 171
(k 0x1236498237a2269b7c0de83d4e52699ee88a467d825e4279434fb27a30ba42a6533c9063e8e230b263ab5)
(k 0x1073eca51f6d344c1c91d2456a9691a30835ce2c92454a69bb40fab5b48ff949a64853a4289b2d5293545a9aa4dcc48d64b849ca4e469f60e995a34ed3ee6269c4411f0d20d6a9e8c93f536f7))
(b 113
(b 124
(k 0xed39c14e366294e9da3aa79064dbc4934240533cd3d3b628298d64da727921e3afd)
(k 0x7ea72793747d9d21213cc74874e4c534cef4edfa7fa5c39de250a121d297454dd7e9266b88ebf45b514933c5369d1f6988d2509da779e291))
(b 119
(k 0x29c790fb509e27e896bb5294c4fb37a441c4de6a93643b2448992216c978a764ed0b67876c74c5445fa97)
(k 0x6a9bcc50858d92e31a5a849ee16d3646b251107d9696e519223c453e767135d25234e71fa788de488f249a6d924eb34c1))))
(b 146
(b 61
(b 124
(k 0xb9b1d4f8e98a95a1246cb5133bc2567f2148763cec7e96e3ca627b83c4fec79d9269b14f7891e77a124d848d4d314ec9b2dcf763ad4d5)
(b 112
(k 0x294c7272bf095ad51e41ab44edda789fa88a6a9b484d5)
(k 0x5691aff3b5394842de329da2246936608485a67118d1126ced2355a6aa14ab0ab96a221e31926d114a4ed639aa4688d3bd6a9109b7892b3055a489fa6a99a9d)))
(b 71
(b 109
(k 0x79242309228a9f4ed34cc1134272b53e9a6b323451d3b66a1414dce2a709358974d9ae9d14a5991a5b8fa2d51e738794d93ac9)
(k 0x59cac14f83b54a54e87ebbd225bad423251add0a48b341dafd489064d94251afc5a9262573b56d1b1fce720c9b23d0b3b5e216b1d4eced4552d5448eca5272fdfac9))
(b 124
(k 0x1191fcf126aaba3278a344ecde568f77894a9b1fad53149d88323c94bf42360e76a42c777a9e18ef739e62b5)
(k 0x8aa948d0c12355a5ba32769aa852623b4c72d48d8aa322d2a29f6429118a139299f4a726d155a99a9d1214288526d115696a8697e6a823536c724cd52144ecfa1851a6a9367bab672b3))))
(b 124
(k 0x33c2b53662906538fa429227b1e2288d24296e3c98a97098c1e922baa19d9fa97a5a5a88f1e4a11fc933163a0f281a57454f53f41d1924e95a76aea7f2d315e2a5)
(k 0xad25c6114a5192ee90e95296e852fc2fe2a749ee7d92696a227890a91048a6df64c9d25691a9c90a5bb3c216ad444f195885a6cfd20cad5f96e14a88c2cfd2264ae7685bc59ab3)))))))⟩⟩,
⟨⟨(b 160
(b 104
(b 176
(k 0x3ccccdd1baacc5c3f4b69731ca1079a4a7a469123e942b307795a6e9f9fa9489ea046e97c6ed666614d5eccd155562ea3159a49e294855cdd1f31ca1aa8524d21d464ab3c67a91)
(b 180
(k 0x7fba9dc814a4103456484c9dd669dd3448a66a2a2ed9)
(k 0x1492928ba3ea28da5154d94c0cfd365051024b840b24313f9495994628aa325d51324dd3f4da365513c55d5148148c353d19236a669d982489522b3335052349d1f069a4a3e94c5cff15)))
(b 82
(b 176
(k 0x9926c9f45ca925ca108c9dcd23692b3e899d353d7d93e234ab2851727e92a303bc967eb6a7696a66146ab8ccb59e94291)
(b 179
(k 0x142c92ccf127c81314488feb547c2ca521c9b27896a136b52f502a3)
(k 0x282a6a732354d2949c968a309b5994323142b592c14fd1699da520a19db25411fb299f9235ad29a4c54c5146999663496a62851c8d8e5ac9b2d54208b4940de319)))
(b 71
(b 94
(k 0x2e816fd4951926469252348b6811dca1036a4b495461a2a36149632f127a112a32d49f2866e8fa4e9d895bc4fd1dd1f45d332d67f11)
(b 112
(k 0x4fc5d49415253145a9e262c6436de21327727d8a4d96b0d0a4a35394ce1a292a11fc9f594fb11)
(b 103
(k 0x28455d2b4cd3f45d2d4c899bec7d50c4436d423f97a8102f6673f526228ca0a252bd1299fbf5338ba3e11a449b4814952946656c5)
(k 0x18a6d1dc7521c7d648e6a72849b2a49f16b2dab697a3e9596e369fa970fd5384cdf71147cc950936c3))))
(b 60
(b 103
(k 0x27a62a32593c52530c436b2949e26d2d495a4a8ca52813644c9f6a491a82a2e1570d96902103591a47d236662b289204bd9f94311)
(k 0x4444e8d132525423eb0c6d0a6c352d12d3ba931149532508fa20b174450d1f53eb332492a1a4096a7e859a64a188a3e97))
(b 214
(k 0xc3264b336c8325c9f2dc2d58651966893641a64a2e9b25aa4428d6e2d98628d427899213f3908566489f4599b25a9e251922264b312c5d244f12c98a8d)
(b 49
(k 0x14689234b33249b16661a844dd8e3494213f231a4b59284fcdd234bd3f78a4421b2f47de2518a34a52f49dfa1669f26c4fe22a49024fd6a9113ea38b98e13f1945ca347d4373)
(k 0x7f46b24c327ca10834f90e3a8fa4495250acc2227f31e567e878ce54b4fd49534814a5158b942a3)))))))
(b 124
(b 104
(b 85
(k 0x12a3bd144367681a9298a3e8b9f68c825902771e53733045819f67e9e20ef033f5314ac9c1dc896c99e368d22b31733c774a50315)
(k 0x5b1b4b50d24a99e399fa5085f47328c2c369a4f1488f6a72a4a49f221a2a18ebd1de0a5a9fa97021942cb3c9e2599fa4b8792053323489254b69b))
(b 97
(k 0xbb3c5191e29197685a0a31902224955a90c98966508a11b4632057b27081509e24897a3f9663690542d769b159969366a9024e56afd)
(b 99
(k 0x2ee0b4542d153f4b517640a167e85b5aca4f11fc09e3f9e2775992a489fa4096a4482d47f38acc950789b54e912ac81224b70d0f25483bc8c8150840c0d76cb)
(b 105
(k 0x6292a4896b2907f2c8867892a7e81dca2634898655c34a10fd3191a3f881d15594543fcc4ba1fb0d42d194c4696296a89)
(k 0x792445b0462d8be449fc7e9f63f61aa0a3278aac33d1a618fea92ecb306da1c89a299661902a1)))))
(b 112
(b 174
(b 196
(k 0x4443ba2245de25aa6d07314ab28c789464b845dfa7f33d3e7d159a99fa78861889368d29a6295225a0e0da9b2a48d7896a89)
(k 0x4c81373138b6427f9f96c451b7902651a36cb62281d645b8975e9061b5174d9fa0ba9b25d051f4612df11314ee55d24968969dc9fa59862c83093733aea2231e0b19))
(b 176
(k 0xfd1f4a9244525320c53ea7cbd234da509222ca7d49c9137513372566aac248a9298a5c36917828faa8a324b81dd7a6d93e3fd364ea5)
(b 180
(k 0x7f52d050bd82952858fe48a249f092c2e5a9ca4e8396b54c9b82a5ca48a6c9d694f4cf5145982a66a5)
(k 0x2473945cfd5654550505295490772ed398fa5a78a0e293450f1a2ce62e415275852d4fd7d2964703))))
(b 130
(b 176
(b 104
(k 0x6e9fc8d0ac9b4fe4fad28cc15510ee4b93e85a5623f3f5252b45cff2703067a32a566dac8a11a6924ae5315)
(k 0x17a549125386065a9925489949a44163236a44a11324b8ba5d8da53d244e499ac9ba2a49f3646d4cd1b0d))
(b 104
(k 0x2344fe0b1d5043f91aa0c545160aa485862a7f30555514da2ac0c8a8fd43459a4aae60a068fca447e2a4b8b59fc9f8291b19)
(b 188
(k 0x9986cb48ab044fdfa85a568fa3293a3430e07230b79ca2a81)
(k 0x4348a92a46a5a91a4a7889525ca928e1a60ce4bb0a2c16b29da1a78a8291a5a0635b9b69228b054757612e3e974bb2047922431a84c19cc0c1453e5d91a519021029732d0d4c8972054319))))
(b 136
(b 104
(k 0x12738b1c2d5024692e3b9124f9b6a311982a52939fa83a4416cf96e9115044a47afd47d198aa0a2930d4148e9023493394c555d4662e7f)
(b 97
(k 0x414b5444771395aa9288bf426e0688a0ebb)
(b 174
(k 0x2d52a559fc9f2248d07e8f4dd4091246a8cc715d8b98e399fa829ba91)
(k 0x45c28e060918baacc72ee233741d1523282a7296a0e0d2912ee228aa2444556409124a96a1366d2248d25499574b53f883ce51108bc455715374995188b9b4fd41c812d52329))))
(b 94
(b 178
(b 188
(k 0xa51a5252557d41c0b63d4aad43f5332aaa4c5cd31113f6098eb493699a4a4fe7645d3f3f55b4ed695562281)
(k 0x14a86a4a6a8fb590b236d24ab151aca5e91a7683a1b1911a2b3335248d31ca15291214b595259711))
(k 0x7dc2d231a44a6669ea631741ca149492929294fb99ad2a8a4e50a0f111252d6324a8da94a460db0b465257881b557374348d4a4194da46a0a9394263156949e436cc6232d))
(b 142
(b 103
(k 0x8112952a1a44a2a9c852c449b1f47f204ab3bccc4457a3f93e9c9123ed33525154a52d4e44dcfe27ea54a52d4e5495e93f1136c5d2510288a848e85ecdc7d88a0ebb)
(k 0xa5204fb27d251b488a0ebb0a4a6c8988a2a7da1a55b0d17))
(k 0x2fa842949594a324698292a8c147297e9423ba5c88852bf5114ba668b840d65230fe4bc440d33388a9e9185272b112062f2951a4a6d)))))))),
(b 123
(b 159
(b 176
(k 0x33c7311b59c14914ac67c9c43566508f25499e34ce40f4c328d5e1a54ab194230d5315)
(k 0x4e5670d41ca911b59886acca928e728d21b1f3049591a06d94a8c9d29d8254c54529665194ea4823d5e9d28d0d2ce7305))
(b 169
(b 103
(k 0xbe7708f2f4b60595ea953a256a546d8a8f98c4acda91a2226f5b46cbea3976408c51dca52051e2333747c6d13da7c8c9ba47472ed39205b687)
(k 0x4baf45b9425394a872bc5b86d2dc1b7374ae3296a4a9ca36b34388d94a1facc4f2f4731a54e6307318d1956d4e959b6204c546d2351c2755e11952d34c549566630bb4e99e7343c7c8f))
(b 124
(k 0x875094a5395210c8b2cc9d294258e6a710b59a1cc74f0da5093a388c3549665394a0912265aa723c872dc9d25aa912b9da94c72f0852ed0e5b8de6190d42c8745d4f1f)
(b 164
(k 0x21ac59ca66db28c910a391a5e53ca38c9426095f08799a465d49155e56a349e22f5)
(b 174
(b 104
(k 0x7a9b212c63aba762a62a8d0a37a9b267c4428d0a978a2cbce628aa3166a2cbdeadb1195994f465ea6ca2b1f)
(b 94
(k 0x12957a331f2dcbd2a4565524e97a5196e57b6c3b8baac8c6379e2369028d0accddea96a529da6311)
(k 0x14554a7428a774e90a8aabc972641b68947c8d1b50695a9e8d84623e7cce53346d2d22d113183bb152b464368ee428fb1151acc4ba9e11a974a4a9958a32357ab7)))
(b 179
(k 0x3d5828736c8d059c0db649e22608a3305ea8f8369a4d933d0b2a62aa5040c56b278a5a6ca4a698db8c8c14552d47c8194851abd1b4b4b32a51f49e2291)
(k 0x48c1cf5152102734b86d4a5468fc545352e4554f5155d214d92cd273188cb6d15444e6152f9454c1175535597aa2a54c4546a5)))))))
(b 121
(b 159
(b 176
(k 0x2ee736c99f6f0d2489664dc9c2ed1246dfa369f6a0a1a3c9e21566967ce42374934d429289cc6c91524d351dfb15)
(k 0x8db04fb05db4ccb93a93074ccf147c55a9299840ccc8548ca94d99f0d12b549421a5561faab285362b3335063e12b929fb2934d8315))
(b 124
(b 99
(k 0x23686aa4811b4871fc8932d5f11d81a2a929e27e851d7654a4640c0d258d8632061b3f0bb2f8f6558fe538c71f)
(k 0xa721a9fa128daa48f1fc4a94251d4e559123d91e73095b2d1b5088954d19539664798c459761bd4e659224a9671f))
(b 164
(k 0x1133f1fc9121a9484fd133349cfd34d0d888fedd30492a1a8c892a6683034bf65650a4aa388bd52f)
(b 99
(k 0x146319663dbf44b2a51f48c4ccab9f93a1bb1151a3e6929e8fa7e40a7296a1447d66a59463992aae90a514f52cd3af1)
(k 0xd26f564fd47c4663e55bc481031ccd068d9460c6739f90b1115e4e8fe20d5251a929692a4e533515153752d33d5687)))))
(b 117
(b 103
(b 169
(k 0xadcdd5f50d0955d4722252a1291c5ccf23648a6e4d92e138d252d3c1a622409422c8eeae87da04a53199e5dcfc7a94a4fa462f85f244a537a7429e857a8f52962ec5)
(b 179
(b 104
(k 0x11109ebee22dd3055d0526674d88a1abaa82aebd44a4daa48ff1535545)
(k 0x9fbd6225bbed2d3042366095d2d4fc55236229106d919ea454f54086d20529274c60db1b4a4f69b086ace7248aba4462a40a8ad5))
(b 134
(k 0x3690b2d575195145d91a40ce429f498d94a86a5715)
(b 164
(k 0xbea59fadea3abe48c452999b755d1366ea2339304465256daca60a1a06352ccca1494794e622f5)
(k 0x11941d152369f90aa09e28ac444b5fa8a83f4db4936cbb2067eb7111369022aa524696e9f98a1ea42cfc9d09d31b75454554a133af9a58f3c4851334e90a2d98c7b0d2408f64291a4e84e2ccfd370d)))))
(b 79
(b 199
(b 176
(k 0x6c9fc852ed174cccf08dc5ccf2b81fd0317494cf3dab61f91e1fe6691)
(b 104
(k 0x324536667ca3adb3550545413a57245b681069a492e4890a6d0a98a9b682a2ed9)
(b 86
(k 0xcd470dc630c6539964bb6c7b5cc206a164b54a28f64899f05)
(k 0xda8d274911eca12ec4b922479764e92c0db274560698a5a929f69487f29ca927497470259fe92969b61b5470cd368284db64f609ba3b64db54c8c1177d9fd3a4690ac5))))
(b 176
k0
(b 191
(k 0x3f59296d24c5294fb11784a2a266918698a27497245337db6c32672d5)
(b 193
(k 0x262db354a5065b247a3493a52a6c5261a6aa8e7d8a525996524c67f)
(k 0x1274171e8b9522749f15ccb25ca9b794c82a475b2941fe064493a1498d9fcef52a5211548d24d54b4da679974704ecacd551d2d4363292a0e8aa1226e4be3d472960af9)))))
(b 71
(k 0x64aa43248b9996629a6c22ec94594a2d93b2f41411e7f6c85994240b242231b59a2aa29de82a94f69993a037508b647a7450a5c23cda50acc5261ab49ea7da724ba2259a15373f)
(b 63
(k 0x54b24b74345b45c9d071869aa5b98a7da2c03fa0542c90ba408fe50a44a92ecf65b850a044b2a54536c4baeccb16c7e90a1930341d115d9b5373f)
(k 0xb7324a516c5f1dc6f25c8f1b652852b6d3f6498214ac92cdaa7b)))))
(b 125
(b 124
(k 0x81c8c53204474da99c7cfb3cca108fd3ce613f5d9cc63454fb4a4a110b1f3cd36b71eca508cb54e64645b10277102a14daac27e468e295969163f9e61fd36a9)
(b 130
(k 0x939ce22a52230d4e44451af313f43483425039ca9210d6da3e7318c9f9568394adcbb)
(b 94
(k 0x107158ba2c3ed1122d299985161af54c4dd4a64a4351540cfb1496e9eb118babcf12848a9e2b701ce23173c4a1478399433f53cf1204f34daac7a90a929e2a9)
(k 0x4448b98297a52a5434a92ec294ab285ea42952609766a93f3bc731b4bb5ba5cf3))))
(k 0x8bacc14b2b7c8a67aa2f4f0b352a2e7d9224e4f93d49d1dc9786cbc272b795aa67d93a94976a31155b9ea488f94454a272cf3c443a8c7f26cc51f210a639ca920ee8751ace1b3f)))))⟩,
⟨(b 130
(b 116
(b 194
(k 0x8fa6ca725c54d7a3f8ee6094e79a649f28e03d519a4611b57a8cac2799ae328e2181989a4551c5364fa349891a4d952a88ca1370525d6689)
(k 0x1849b374771c4a727a32aaa9892a129c2a63154b46d469a4891054cd3f4c63aaabec5554613ee31164948b4c90234952bd47c9ba3e2c91234a6ee626ca92cc13d1a408d2bda3893d55e6e9))
(b 188
(b 92
(k 0x12545565154a50b2af516aa92a4fc5c294ee40cfc96ac30d10296ad2c2afa9292a09b434c4bd4decae91528f8ee899ae0a66d0d4491353f35)
(k 0x2646d5644d1e49f4c4c10d286ab23ca5420c6d348770813fa547a4484dd54f211f3b9b5baa5))
(b 164
(k 0x195533545c5493ea50b4a2e4eaa9021ea2ea1304c0a4ab28da4faea27c6dac8a530ca127c6d9a8a1194551dca5204dd27c6da8aaa99)
(b 180
(k 0x25c4ed6f459ee8b88b6ecb53f04cace1a48aa68b8aab4a7f270914f94a2a96705)
(b 92
(b 161
(k 0x55565a1cb5274cd2502952b6f49e869bab68fa4a99da48aa5ab7a3e47e4e50d274dd1f2d87e9dcbd9fa6759)
(b 179
(k 0x48a648129469)
(k 0x296bd1dc42cee9aaa46d2042b7353a51f45a26829274150d4fa669fb2c26d66529223492a9887a408aa21b2d295334153f45491206b24b4e9415150adc964ea5a0a8aa67354fed33b)))
(k 0x911fa9c9b089598d248a64cb0794a832b04a725420cd28e9ddee4d83ca5532a5))))))
(b 112
(b 116
(b 90
(k 0x4753525d6b3f5330b1de66b2d09b828775249aa39e6e9)
(k 0x27cfa610593597a26832208ca30a5a3a4ee990dd4592e4c8c20f70549c92b741fcb45d3ea8482932268c249d3e3b95226a7f6e91a11a36d1d614c65a71))
(b 179
(b 101
(k 0x4cd414947d4d53d0e2e92ad1926e99a4a07dd4d266af50a3558fa3884cd6471314628fa38a6a4cde51b2d)
(k 0x519b452e5a99a0a74a4e6ea76774641fe26a59367396a04d46ba57a8b0a499e4e9ea6aa5882de5594665adb))
(b 165
(k 0x4dc3de967195225d1b2d5244fd2d3e91a928d59a83bcfc9f2a4f7a4bd50f)
(b 102
(k 0x3fb59227b8ee52c64db27c2d41c41d22309ea4c8f24d65a4faac969ee8eaca9a9c23b86f4b4f56a9333760e7d)
(b 95
(k 0x7f0b22c7f07755a64c317a99c1c369563eb54db)
(b 81
(k 0x4c9ee8d4fc9aa3ef541c525ee9d8fa55a7e9aa0e8cc9c7b9364b89f838715492725d33253544da769fa1a9a88d4d50d4c8ab6aa0e14a7f3547a9ba9941e9333)
(k 0x4d9744d9228d3547913e48a5a7aaac3c9526aa0e7d)))))))
(b 142
(b 116
(k 0xee34a8c0f74728d324091a3f92ea704daba8e1b8ce99a1e398a3a9c8b619131dd46a10ee45946a482d8fb373fa669f8e230c8b1b8389b47f07f9ba2e8e47c7125c8b1fe0e9b)
(b 102
(k 0x5a4f75247d07d9aa7c4528c813ed191e4971ce39d3544cf546a3e1578bcd5078c89ba6d1fa49f68b24a48a6a26d2513749464e73e9f6c3)
(b 179
(k 0x415b6738ee8fa944a4c13b8ca449524d96a91089a6e894f936a3)
(k 0x1dc10748a94ee8d2a481264a330d190e74f9365a87727d4609b83a9d873309b20582045cd4b68d51c7d1e4811dc6d1493ead236c1d2325))))
(b 160
(b 94
(b 102
(k 0xaba4a328b9a4494fa8ba32e127ccb15554a4a3e9498ba3335044916922a8ca1ea32d5)
(b 82
(k 0x349fc6f32c932f49f36c549ee55a524fbf44a54a4caaa9293ea08fa77)
(k 0x14e5e9b445e2679a7a14a6d1f4ab7e97a8c8f44fa8e348ee1a49f1dde64985562eab3f53d564fb4654a6513e2529f3dc812acdb2d89f498a545d47494f33b88b9dd192acd28d)))
(b 121
(k 0x292c51fab6851e6afd494693cd8aab09aaa556448997d936799aa0d5a3924f31849f3ea32a1)
(b 103
(b 102
(k 0x24adb2ac4dd7a3ea2c8d)
(b 82
(k 0x5264af7264934a4525ee54932fd0bd459fa7090214b7ea266b17c7d1dd3f17)
(k 0x815649918489069559023f49f1dd32650ee458fb4a5128c9020fe9f1dc491a48155b149fa664c8fd7ba8254996134309566697a3ea7c811a62e8d)))
(k 0xfa2da84a509f7e8f2ab9fc3dd4a6d))))
(b 154
(b 116
(k 0x1940c2815e834af4491cc44c6d5257a559851aa32243d09b2a844a7c9b1dcda9381b5129f2687a97)
(b 179
(k 0x1573b14322cd2bd2554b32c369262da7c4a889c15152ad3e27d150d2829b57aa3)
(b 186
(k 0x2ac55855a8c95b49e5510bd254ab519b4550ac9a46536b02558564d2ab2d4a927cf20da6927ce72ac559dd1a91)
(k 0x1277b95249a34a5936234e351a4e2348b05e9b6b21e91a5a5594c498d957d949a42ae4e5293671893af48326ce3949dd2333))))
(b 178
(b 94
(b 188
(k 0x16d98d24e54d42cebd4de86a5c5d552aa0bd349b6b2a8ad325034a956d7b9864f8372a4a551d1726a9f3288bdb5695854930c9f3c88ba051afd)
(b 108
(k 0x13351d071e56b3cc3ca926ac9447d253b98645a84931699d9ee5491ac0852bdeb2fd1355053dc0aaa1e4da0da79a486d8eeb317)
(k 0x554d479355590bd6d93627cf27e83f5ee28e2e693845eb54cbac9b40fd54996d228ca9ac85b11559509f41dc9b2a4d249afa50a6a8387ec1d3332ca956436c5ca1494b68d)))
(b 76
(k 0xf75293e4a91afd495170e39f8b68fa6e3564a659491379aa8e9fa93297e832aac9516c0d2a5205ee4a93e7913594a362ea3136309024b8fa4493e55986bb)
(k 0x25c1e92e619f426cb68d45c4943d51ca4117348f49f15546ab)))
(k 0x791ee4c936b29c23e9ab5907a8ba8e3c8fa498a50f4797eca48b9fa1a4291597ea2e3d52a4e82834cfd6d3ca4aab464504d249824e2f354f8a54d49951cee8d0f73491a32d179a845c65aaa1))))))),
(b 129
(k 0x1715550f09936966428e92ce0a4e81add259c945992242c451a9f09d468da889328eb8410b174751a0a13fd260688966d9)
(b 195
(b 169
(k 0x74a4a4ea9e599e297a7c22e8b4c93e65bfc33e628ca222764a7f9e2db3848aa26b89c6679fe44525545497493abb159749eaa4942679e25d828522bebfe32f7)
(b 134
(k 0x22f1521440dea94a8a969669290b094bc45cdaf70a18a9e2598dadb0f550b8411946985662528d2228574840d026d1a47506f22e62852862abb)
(b 154
(k 0x39b055722c1b652f708560bfc692044f916998da8a9596053f4562f1112d4c8f740d155051aaeaae4090a0734ba2a8d0e6810d285264b34ce22bb)
(b 114
(k 0x10f31b641773f31a2e459fe379c32d3ec47515a9ad68793e458853d515379eedb)
(k 0x3dc819ee42a1e7fa3498a1edb1b27b9164f87ba0c9f2650f1b488a2d1a10a9f60c5c215b2a2aba2ca2a409c27f9e221e59b6509264ff085969fea2abaf78b9b6a52ec27576849fe33cf56d916fb)))))
(b 85
(b 179
(b 161
(k 0x3f4c65b9ab3f4cd2355d533a4036d65ab1560932929fe82a8a87aaeae88b1b47741d0c8a94a7a96e398d5294812b93d3a4f53f4a525a0b4f)
(k 0x22c49576459ea355c222db36b4141eae16a9fe529fa6cd5c59dc26c9f65d8a998e9f1b074c45057f9ea454f57090545494aba42a0ae92dd76719b343))
(b 169
(k 0x749176748c5344ce317649a467746cf71c67f976232637baa6919974f)
(b 134
(k 0xb3a2c810a1bd485bda7e928daa98e6db0a159a66e10d6429f23996b1b48b50d4f3e62abb)
(k 0x71a046d1dcb326451dfe71bec8b1b29f9c25d89fb8cbb3848ba49f67faa61ee4b1bc7348d536dadc3b8f6454851cc975d82faecf5459c6e9))))
(b 74
(b 169
(k 0x24a7bc54fb1f6928a7c5662bb0a1ba576286f78ba8e62c44e11178893d43ca7a7b478c8a7a2d711ed253a662ff)
(b 154
(k 0x4a4ff459028d354608a1cb53555d495052525d1a7d90abb06d4595640899c25293985662e99bde2a1b50a4b84b9941ccaa3692e42a357711)
(b 178
(k 0x6d11a609416dc35534449485654914bdc0966d7ba448b889fe4e9763196f171b2a4a8e87a0645823652f740c8b59e22e509fc651148a520f3592ac812dc8d3690a5653122c614a576d5)
(b 166
(k 0x4fd0d45c8521e28f2956541555ca8494a8d3ec0bbaad5dca86822e5b678bc444950a9fa1a399eedb)
(k 0x8bbdcdb11494db4641cabb88a142ecc17da5a21ebb3ec8b88a1acf27411ae352896ca5192ac9d869195b92d4a42127346c0d2522d1951dcad9)))))
(b 63
(b 179
(b 134
(k 0x11525a4a62aa2aba59aed133d48a9eaf7)
(b 169
(k 0x22d1118cb73a51b14f72922f711a5b9228aa9224b313ed3a9f)
(k 0x10ab73f42aed93dd4372a367f9ea1b2853dd2d46c8b12642a7d228d0854b53e7b8997aa96245413d5fe70a2ac1226a19f672a968a836a7c552049327eaba867aa5aa5a3645a352311)))
(b 147
(k 0x8daed114f8c6e94353f05d8bd3f6dadcf70bb2f9ee9fb5424a914ea7f05)
(b 163
(k 0x1b698a6aa4a7e969829126a9fadc4669e929828ea2ae512f7ba8e9f9c289c1420a936d9c2929eed5)
(b 91
(k 0x185aabc96f4309fa7c143962648896a7a36a596e6a9ea11392a4ca13c60b5708d8892214796a2a8d52dca445aa7d96e60892bfc9f3c60b67)
(k 0x1136dcfc44d0ae552c7359c6d93e7bc1459c9627ed589a96a99fa21511304d552dca4649f384f74460b57)))))
(b 52
(b 228
(k 0x3fc409168687d9d5b6911114b62e409b26da941b4c67da2e5dadc94a067b9827da3210b2d1e4911eeff88b9498a2222f114c61e4c84ec65117b84e98cbb71c143a91a488da3ca8a429557aa52d5)
(k 0x25ae5494d54a50748c1dd32408c645c5c0d7577fa2e222e545d167c9b30f1296da226cc0c10b0d3548baba0a2b7197c94f4a46b4f5195162ef71053d9167ba5a8d96e6c976445aae3))
(b 169
(k 0x2ae7b1173dd0d0f36dab56c165667493e4c8a124a4ea5e5f45d9c7b8c6159f23789611c77135174f0f7a485e55d474bdfe8b887a453a44525262749eb5721e59cbe266b0e99fa926293ae3)
(b 134
(k 0x8d5dba49706170976b305dc45d296a149ea5a94a22f5)
(k 0x4c91b111b49d0ff2ed8288a14468da6c9761fe96a14bb55d4745d4b3655d2a896e536c7a8da428fb6d91624c853a497394d946a442690a968da5d92eb7)))))))))⟩⟩⟩,
⟨⟨⟨(b 187
(b 130
(k 0x6548c6cad2ec8d2ccab1da459767b0f2489162d65dafcc73f89e398ee16ba99fd1b26d868901f8babf45827accf72543ba2d1a55a9444942224a13b906479364a87326d56cb)
(b 112
(b 109
(k 0x1c53248d6c144e11eeb67d294851e4296465fa1a9c9dc39d06698e23d8ee479849ca46868f6708ee8d)
(b 158
(k 0x27244c3537354b4a944e49f5f91a9db84e7)
(b 116
(k 0x10ae71ecd325e065ce3d8ee27cc27d3648d3a411b2d9f70eb58c25f8bf7489e89)
(k 0x39c144fb391eca524cd32acd92344edce4d9c25f8f61f54a699dc4bd477aa769b8323d9b222c9f4edce1569b1f5c32556c97a721127d6c91a768d326c491f4793a4eec7))))
(b 94
(b 123
(k 0x1ac7f454fa69b8448e42c33dc8d09b224fa94b64e9)
(b 121
(k 0x1ea7d296959972556d151b28da56ad87d4acd326c3faaed619cab0fce765a84256f530ab6659cead1cef1)
(k 0x12f47c94ad27c4d93e44a563f8d97883ecac8d56afcaf0fa1cead2153e2852a7895609b569f45d1568d4a5b2cb)))
(b 121
(b 136
(k 0x3990abb2849b1e4992ac9c976448631bd2b46c3f2b4a38cecb509567d)
(k 0xad9ce7d3ec1f5421574773ac244a6e794352934c09b50956289e4fa8d9125da5269c544487d46c771fccb4acab50848d393ea84c54295a2143ea6aa4a84c12acc2f5))
(k 0x234f2f50a53c9ea3b9767f18474c3c2b27d92a721e4fb2148b4e41c26b4350aac85fb84e73c9f55a69957210895da4257932309363c91a15a52b1c8b2fc7987956d9)))))
(b 177
(b 196
(b 130
(k 0x50b2c691451b)
(b 112
(k 0x73aed0d34ce1334892b434ce75d9c2429262fae7144f55954734c39cc2e1a08e17e9127d)
(b 109
(k 0xf673b4665acf6b10939cfa469a65dc8cb7cec1a4bb739ea948509f5967e9a747)
(k 0xd90e7909a665b0cf5354184ab618a16c8509f46951d85354f2051dcec3909fe7d42d04a38f27f90afd3a48d81f93e3f90ac3738f6519a6bb))))
(b 160
(k 0x52e5295ac6c3ab5434bc97bf53f2c697aaa8d8ff4f6569fd040a161b2e96a1a7697a7e90c94b4a52a0a5eb1a7e7e89130e4a18735ab4ab4964347)
(b 184
(k 0xcb1cecc8a23d912529167083d949668da1a0c2cb69d2c8da1a94996b933cab)
(k 0x35565434aba8acc8eb3c29ab98d873b0cab2448d32cd721465b3e96e911b5da1a7094a69996116e74353f5bd3b46d3da584ee36bb2b4fd32d72ff))))
(b 182
(b 178
(b 132
k0
(b 130
(k 0x43e6a1694289234a5254cb)
(k 0x44c6d86bb2b427b6b3b555504fa468659f6925ad315042fdfb374bed2137a098e7e9127d9c9e430c5d5092a4594a7091a065d254252dadda0a5232246b5d8a9bf4e132c65a7a9b9c290dae7285)))
(b 196
(b 130
(k 0x1370d46c7d8439fc9b1cd76892b428586cb)
(k 0x5e686b5a929e9f4fd3c42e8636e75b51d635b5974253d3ea14d31234dd5a4298e1134928d76e905d4f69290a62115a66a8f2328bca2d815b53b38416b495d9fb2f0ad189fa1c2ad309e33d564fab3))
(k 0x5caec28ad2c08e652b3c5d8e6186732ee7e5990a112b91dc852ccc733e36e912a15acb39d8122d1b4350a74966678ba3ecfd06b9ba1a8d9f572709a721)))
(b 192
(b 196
(k 0x216cabc8d26aa2abb3fcfb434793a42eabb12515a48b36ab1a7f8f2869d36b11a598f2f1026e37495d88da25f6459d28692acf)
(b 178
(k 0x1766a94a7492256a4b7b43cb5a5e186a12ee5648a4aa0a969b9ac4ad22469b2a0a4a5dafc1968d95a6e878acafd4acf)
(b 166
(k 0xfb23491365692cc116a52cd1a489427dd2cb92ec30ebb32d797da1a85)
(k 0x176b31a49122d0f604a52aa7b94248a56678a49cebb244a54a61ed927e76ab294ad2076b3d66858d97230c8b33d2925696e9))))
(b 197
(b 112
(b 196
(k 0xca46c3535354f5384891faab077388c2d3155839c29aaf28da1a485fa1170d385e27d)
(k 0x46c19ed78da42869c2850d927daeac976449c34b3fcab34ca4976959faad9b2929e255ae422e5e568b7c6d212b4fd4953f3b9daf5))
(k 0xfa69ae49117245bd56f46d0f3a539364cf))
(b 112
(k 0x48d2f505375bd354fcb9256a598e7e9732118e0fb2b5d9324583ec8d5a7e8b598499226b33943d1b)
(k 0x6995ab2c33f415934ce5814aa1e46ab4b9091a56449f58622c978fa9595644b0cc2f5095d2d864a52b4be2a5c92b51e42029cad421fb0c4ae46ad43c48e2a7ab1cfd2e6c691))))))),
(b 85
(b 204
(b 136
(b 117
(k 0x64a848b114592bc792ac892743e606144dd8787b7ba3645a4422472bf069868879e46911d87a15eea5)
(k 0x11d20c1ba891dcab4f57ef33bc3d4f98c83ebd656a19e678a362649d5fc853ba7a434f521cbf3c512c739c1e4898a9668ea729e90a789ead7))
(b 146
(k 0x9ca84a50933e9565fa6290a44c50a535d7a9d18a3c89e0fab7938939f4bf314c2a29225282fe5727294ab7aacc0ee932458e5e94a5598ac9)
(b 116
(k 0x4e9ba7b1f4cf214b32fd291e66797e59a245997ae7)
(b 156
(k 0x112912951d575391e442b3cc514a5fa5a63acc6297a9b842e1e3bb5d4a63996c9020d66bf35e4e9d9def5)
(k 0x79a0e7da067897ed73e4fd14e4590f1749d3257a799ae05189deabd46cf30a35e966a532cc93bbdcc7)))))
(b 190
(b 156
(k 0x2ce4ef5899e2bf1fe7b8a57caf48f1b2318eec70a5879fed705bb858e5184889c892947b28d7efd)
(b 116
(k 0x21423a7d9ca3298966e13a4a11e289)
(b 136
(k 0x43c4c5ae42a56f74f45ebfcf144c5fab2509ba42bd4e7)
(k 0x2ad7ef546c3d4d75ea624794e9ba567ebdc07d569ddea5291621a7710c7b32e72ff093acd1d31529245213e89a214f52450f3de321ea51922bf5585fbd4f743d92e1))))
(b 136
(k 0x52be47b0438d9120c98d90e1ec73d49332ce71321130d3fcf9639ea7394a45bcc3b9064c9121164731c7720c7aa24ba20cbd29c8952afc2962a3d9e29c9e6869ce28f572f5ead7)
(b 116
(k 0x13ac71a42f636738fa70b24b72b464afc93)
(b 146
(k 0x81bb5212743147b51dae18aed5fbd515050ab49d9a9e2112bf62ce47e9e663a1ec9)
(k 0x79afc495ea819f678b5cfd3e417a8b5f87aafceeff31c2447b27c778d91232596459271063b916c93fc855283bacd192dcad32cbd245eaed))))))
(b 78
(b 197
(b 116
(k 0x42ae50f51443d4566a74bf09ca259a3e9ae5f95ab333c3ed038d9c20f69521c8b78926c9)
(b 156
(k 0x4890aad33c2fd4a538ce458ee65b24f5089669164f9ea3b885324e94b4ff3d54ab3)
(b 146
(k 0xa55ca72792725c94a8503ebc4f58ca441e3215c9ea9ca740a75298af990a728c9ea489fa474f54e51943de2c9)
(b 166
(k 0xa3d3d372f50d595554b52551503504255a6659322e966868fb390a55c93a459264893f19)
(k 0x1e6a7a8e819ceb90c55cb5d0f19a4897a4190e3ec538fa5fa324ec84e91ba679664293b390cd5998a3ebd64a9f)))))
(b 124
(k 0x93a2c1fa8316d4a8792245996ed21e4293122c45488fae111b769f27eaec29df2849ee49cdd475fa95)
(b 112
(k 0x13ebf112bb0d74f9f4e9244a50f59a9e2449d2698ad23cfd2e4f53bd4aed)
(b 94
(k 0x3eb845d494ff0f4950bfc09eaed1324f9168792ad3)
(k 0x12abf1263bd213752a9a9e27a98a3fd4ab92ec7b9da27ced33d327f9c20fae15287fb4ced4a976ad077aed9a529ba1dee13dcff25452bb4989a6bb5699e85)))))
(b 109
(b 84
(k 0x62a7cf74a4599267894a6290a64b84245ea77b64bb0f52154a62a52ff1577e92678850b64b352bb477872519663f5e27f8fd4989f3858b39)
(b 88
(k 0x1b2709ee7f82d3fd0d43d8a59c6470966c916ebb1ea7c926788451354aed0c24898a528eed3)
(k 0x50a2cb33b49307b1e8d23ca64d3065769a6910208d2e1419323291e489fe01f9ad06792848f2644d769a6a507b8f652769b278a7269a54bb)))
(b 117
(k 0x1da9922ce9224bb2844ca94295fa879767bb24d30e7879d25b99a44876a8cd9434ff529a685)
(b 129
(k 0x85a7689bc49f16b76be50d0c542ab29c972ff2ca86a727c8acbfd66878855d98aef1c26396e5f98a6493e598895d89932491042d854a8d9a67aacddafd)
(b 93
(k 0xff2dccf35c59b24769ae78a448b)
(b 101
(k 0x1468974bf4b7095749dcc5078a469ea71667490a17522789ced70c57a9123e4f53c48389848974c51e4b320dfa245cebf)
(b 105
(k 0x29443cd2308fa50b24b72648907d1facccf3bc7a9c276a36699fe7b9ce7782257eed255fa91)
(k 0x2e4a30a53a6131b3dcc914a6497e399ff0b0853a6127ca1a899ceef1924994a3e912399de51859bb4ff1e4c91cd7efd)))))))))⟩,
⟨(b 99
(b 158
(k 0x48a771b274792154f3848939c46d0d42824acc79254248e23ca76720909c63651385931d09e4497a13b3b869fa1397eced4770a1642dcf27)
(b 165
(k 0x1e56b1d2167da528893939ce94a4c93850d8ed6c7387939c853863a4b)
(b 109
(b 132
(k 0xd29d13d153fce9115328d238a4442d4725a467f9ee7da329aa1473)
(k 0x2d451064accf238932349224eb847349c51d1d54e0ea2a1693b9c41cfb57d53ada4e7ba46958fb3dd23a2888af57327483a2291cae767b))
(b 117
(k 0x3ecae679f35b53c39e0f6b02eb1d117d9cf530ba7da226787dc6526a7cec324baf70c7489263c9b2649765093b23)
(b 85
(k 0xa3a474f4445d39c1c9cea104e218965387b42e56919cebb2b69ca6a7ca1ab5a221f75b91b1c86842c8cf953ca1698a9c1dce93)
(b 173
(k 0x1772b214c738414345216925ad3ccf18e70a9e25926948bb53c8531da64f39ca7a561664f2149d4483e6427fa14dd275a6215ce1f)
(k 0x49f0efb384bf07b5756b98a9f230f621a7b24eb65390d3dd19a7891bed11384f953e573b14fa38ceada4629f2351cdd63c6ce7)))))))
(b 134
(b 153
(b 196
(k 0x2b68f534d4937c96b1d4bd29089a55922e926449663e97629f2b3bc85053114694a942ad4ec1d1109d3c9425ea9e44ad642966f1)
(k 0x4a4734c4bb2cd193c51109d909fb270f91f2d34452f434f190a142fd194ad35525e285a0e1e6525ad253be62c9))
(b 165
(k 0x86c851138418515c0a4e6493b290918a9664e90ad3)
(b 117
(k 0x89244a12ecc94353934c22672989073eda688a1a85)
(k 0xa38ded33bc1e32b3d8a12ec85449a61237cb4d5b1303e5a77944d5a788fe85a0cb5a9e9da320f678cee56a99a685a9c037d3e8ed37ca7674a361c35d77a06225e2cd))))
(b 113
(b 123
(k 0x15b2b1f43ea4c751bc671fcfb3a47321c830dd86906288fa708ca2567b3846598a44a115d48a2a9c9ba272fb2ccdd3f50e1f4a12ece689)
(k 0x9d69ab52b0872b4e93263a21cc91ce9e488ad9d87dd754713b69ab479324d6fd15a10edd4753b13b869a6ad7ea0c1e25320d923e8e67493504aa76723f895419848b0d641b24911cd5ae7))
(b 120
(k 0x2149d0514293a3c9fefb374d30731a4cf2f4fd3d8fb69a1ae939c4852a1c33934cfb4299e1ce3cb84c72f4834c441b4d3aad)
(b 176
(b 129
(k 0x139494c73c41226ba3bf42157608942c753b245fa929e26313941dba42a06769fe749e271)
(k 0x3f433e4e8da6269a453919e639fa698c67321c2258e9da5684ba4e139c4490642dce93afc329c23e906849fa484ff6993949dcead))
(b 85
(b 197
(k 0x62bf4f124d131d264a9e788244870d3a4f163cac44a1c44976bf20c41843638f6898bb274855e992ad)
(k 0x89bfd2951d353851d2067ec2c4369e9b97e56bdc4fdc28da56449cef116b4ad0b2fca1538a3bddfa7895a0f6c93ecfd1477ba466fab4f15e874c2c2153948dba4ebecf16381934f56a57073c5cf49))
(b 164
k0
(b 78
(b 197
(b 129
(k 0x31dc32b3f4649948524c9a9a6a2a1a83a36948a29794c1860e7e90a892f4325c29c912f1)
(k 0x64bf4c719c4e8e13bcbd649267e9d32b20c639fa70912870fd53afc13970bf4a63da320f1264a67b08e8321cc92158e1327b2157aad))
(k 0x59b1d0d484dd4e43f61637afcbd2144e5fa92a46aea9e4e5e2cd0613e92a5da72599a6272e142ab41ee738d8de9595a869fa85898a45c2c9))
(k 0x6495af9252a39dafd15a53bdca113566a6e95856bbdcf0b176599424895a738e139d92f1))))))))),
(b 197
(b 101
(k 0xc909bcc429228599e568f62370742d66d719c5b14c39d663c81e593252eced3fccf1c850bd5213b5393fcd9224babf)
(b 181
(k 0x272769c23b9fe830d9789da3b8fe9aa473f1fe5994ef351c2ccfe318b62b87f274ee669ced70f6324bb19d733c5396389d668631ed7b0f)
(b 81
(k 0x17e56c85572ed453749d2ae70a8a868f6739ead917eff07f529b211952b1dfe5d827a95c27e9ceb3)
(b 71
(k 0x64a9c672ec9d3fcd90cf338f21b8b64eaf46c8f343dc27c9fe7a926ad)
(b 61
(k 0x2cd126990abb02cc8b35639ae5293a5fb845be0e17e6752a0631cbd3d87f1e46710a3f8d2a505d63b2c2fcb37997a7bb59ead9)
(k 0x13a2b0ffa290a698b633aece732c9509d9c9da1febd6c9ce659ea4a84e9fc21ebda79ce9595a65b64fd1ce7e90a3395abb2544f57))))))
(b 211
(b 142
(k 0x7763cfc430cb6c9ee4aa0c2f68f0f2946ca4c7f93e2d89e7b976bf)
(b 187
(k 0xf73b9774f36442dda6ca4cfd07b9ed7a478ce3f99a272e17ea4685c3ce71c2568fe3b9ea6c9ce3ece73c53ed70cb27d22678b63b9663b49f2ecfebf)
(b 192
(k 0x4eb1cd72fc43dee78acc4359e0f76b93c9f2b5667385dcacbd4e9973910f7c9ce599d235d0f7ba3678a148d9da839ce13ebd7c8fb53d0f2f4ad4fc9d7b996c9)
(b 182
(b 124
(k 0x672890ab704f3d90a658b6a12743b97692a7294a1a2f47f2b5c24a9967107f6c93e2fd0f29493708ee79)
(k 0x4e9664f33cd91535691e4f996678e17ea13391f274a1e6787eb850d4254f32d3f9ca4285))
(k 0xbad933cad2ec87a06c90f743db273a743fd229c9d27a93a093278ce8d95ac759b4cd7)))))
(b 204
(b 161
(k 0x86a4e91294d34e4f52b49d374568f31e4c72b5926e83664ef1175220e6c74ed1452a4e63a46a39f2b3166a39ba649e23183da8ebd21ca719cf92b5b30f)
(b 101
(k 0x1451fd2133c123036499e42b5c1fcf21e2989bb253b4e148afc51dfa85a4673a3640d0b10daeb3)
(b 136
(k 0x54c771fcbd0bf40d0f278ef2b52c2570f27821f2b5e93df273dac4d5e71b)
(k 0x8da44bd2b4f51dc8d9fa8595a26af534d2d3bacc5ad129295a5159211339679ba69937514e71dd6623ab333cfb34cdd51636bb13a14b2164a361933149d1b4890b2b56b13c639eb1b3f566e1))))
(b 190
(b 112
(k 0xf13dcbb3b4ad3643e59a9f0a7c3dee84ade7893c3dd7e09e4fafe4e6ebf4ff)
(k 0x53e1e9f8e62da8af7085709b2849ee3e92a5dab47b9fa909f210abb2544a9e4b7284d987a12c90fd769b24f9f284b3cff05d6c827deae107ea7d1a78bb49546cd9938ed69870be49546cd93c66291))
(b 112
(k 0x18cbb3dc772363b9da7b9fcd90ee319ee70ab42257670a966c9ea7f881aeced3dcff95a1209fcc51ed713a2e8e2769a67ab1e364f1276b9ce799069f)
(b 94
(k 0x24e7aa8a949fa8da7d0934cff0a2a293a7f9a6e107514894a068d4645ae32319e68dd164e1035fa825d6e8428d28d1143dd7a3f93e6597662d9)
(b 130
(k 0x9e894a4a532c9527c9cc244c4fb428fe4ec6cff)
(k 0x3fc34859174691f4fed93a4988fe6e9fe850a13f96e1764f254d93861ec911b1fc6e92ad6318ee4a9c2848b67b846da6c77f931324819ef453a451512d9374ff254a53861e9d))))))))⟩⟩,
⟨⟨(b 123
(b 107
(k 0x42d1af52440139f64f2b48b844edb23e93b132469ea94c2cee879fa970592ea5202cd243a3bacc91364fa1032caccf546852606889fa70acd7689)
(b 103
(k 0x88acd4f20a959023b9767c9fa83a5c0877ecad3341622e3)
(k 0x966d2053b8597683a5c1ff3b5ae2291aa67a9c21213b9770b43d193c44c8e31103a9de1678d7523081d161691a428c9e27085da2499889341b4e2489125dcc4526165d8fa7ec1d2eb3)))
(b 147
(b 108
(b 160
(k 0x13b4a51944cf14845ae5aa4a57170c5368ca46966489324cd2b44edecda76256a39685acdaa351d334ec912ce2f11)
(b 167
(k 0x204a3324d95054941c829028aa7e96c6436666a89668ca7a2465b11)
(k 0x8b9eea336c44f1514f942c1e622a2a5a8aa328941ca4a0e8c9e222f15484e988a9412b51a2e89a7711798529228ac45077b9920d3154e50b4b4e941d21325fb29)))
(b 114
(k 0x3663af742ca5485070b3366b30122e2691a40bd47a889acca65292a4c87ac5cf14851d3f507315461945f3e4632268394d2e6d)
(b 90
(b 104
(k 0xd95a47788a35211740ef3b1aafa8a91b190cf469b27aa2a7e9232910385a02409fac9)
(k 0x179763294a444d2340dd8cc4c88a5b29485329c9173752162a8c4d6223e9ea9ca4690a0e4053b446328baccc9))
(b 112
k0
(b 180
k0
(b 96
(k 0x4ad0116b4aca63bca4c5094bf4ca9089dc0d074551148453e166492251ca4eea5)
(k 0x1dc2346b40836a34ca388fa455294849104697d6f67a071145ceea54e41e65213e2f17c256277a8f62f964899b51aa3)))))))
(b 159
(b 107
(k 0x1eac12221493eacced2c85d1f51145a522222b5da247a94a24ee129556445273d521475153f513385292acbb449ac2232345d121c2f95be7677)
(b 112
(k 0x20ea545c44cfae13d43d9ba0be35c44f9485071de761259da82e189aac476767ba267884854b3b49d138389d9ed1322d3145d2751e2289)
(k 0x7a92b2b1ea9493e8914c771397a91194aac20f29475213054a4a5174ed134840d952cee530755b74b7)))
(b 165
(b 107
(k 0x80a8e5588ca34fc3061651a5a6fd3cc91ea6795664922518a4c544e606b33d5214b5126b)
(b 112
(k 0x23a89a39dd37092aae7695a4ef91112ae6e939ec92a3a3d890ced0149513355059b90b385073564e6b)
(k 0x1294dc2563a9d8b63da4e970534a9569388d49c5f14d372d8562ac533d894aacb728c991495593e51a34d70109bc85463d5214dd92c5)))
(b 75
(b 108
(k 0x1050a5888a53862e85bfc87bc52908d889325995255e762568d3156b5953b8bbd426f29748a5574d5aba0a465114ee2f0122ea0a7270a5307)
(b 107
(k 0x404e12944699ec124481a5278a0e70874d5d3b809ea89)
(b 104
(k 0x1379da2e8953d19414c12020c6b34a5074492b5749c9d9ea80ade9f91137e6e2532b4ece940507ab87f9eb2b4662e8d)
(k 0x892dc26f1146a5211ae935602839be1828d5ac893762ea3244386fa5195d4c88091a48df512b3))))
(k 0x29f0b7aa0f272ff174ed0111a599c24b94a93897294e12b701bf9bef908985a2e8092b56d3b1c28ca022e94a6488efe019a5c23abc2cf11d30141e9ea9)))))),
(b 91
(b 159
(b 181
(k 0x2ba48329c7394e749fc3b34d1111c299129596e55a7619f2b2ad4e4f089a7ae6474ef4c53b444d33d4a644509238449654e2529cc3d11738fc48539c084d324cf4e4b24bdd24e6221a5a68f)
(k 0x44448966909fea299e8f53c4e4a6478d34f47b14d113d6864e51173ab429f3134e2a4a5fe73a221f4691ec8939d3151672679eb2b0ed4461e7aa422ded39c9cea2cec73a5274a427f976869eaef))
(b 171
(k 0xfb3fc8f46ce70a5d7d0673bbc1f6895e91e8a9fe738afa728339dde593d4297455e9ce85a5623673ce5de7aba416630ab5065eb4d11)
(b 153
(k 0x2df1146cef06cc35de83a22699d264a9f0f)
(b 117
(k 0xb291234ab44446afe9b8d27b11148a24d3)
(b 105
(k 0x8dcee7a69c3c3481a3997f1a4634ed4534c7387869aeccf46c3f2987611cac09f1b789ee3f9fe46da641d3c93)
(k 0x12234886514ef434a534e1e1d8462cc913bcff059528a2888a655891324a52191269c3e6e8f))))))
(b 136
(b 99
(k 0x15a7b4ad073fd093d4e7045529227aaf41cd22cb)
(b 153
(k 0x39ab4c93c4f529cb30c202cd26370d4dd534f46b09186a726377c3d11)
(b 117
(k 0x39a348324ca32747a94e7b94a3d9ba324a513c6137408a59399ee1e91)
(k 0x419da1ea6b18453325de48967090596493a10f179ed423c9265b822a0c9d1f4b352841c3d03194b31f4dd3d522c703fc54b3529223da76569ead70ef488fe1de91868ef3d8732447f1f483529eaa7))))
(b 116
(b 112
(k 0x9cab5a67d21c7f2749b1d48f04f439ce569a611e5b095d14f64f19d367107ec767243d3b4fc2b4d8fa77a5aa29d289)
(b 100
(k 0x10f309d4931fc438ff39027c3ca14d9fa2294e649aa679de374d27487eb1ca73bce9309ec879d27799e0f6ef0ac2361ea293c1150e7f9c82f6730f1f65ed1414de6ef114e689)
(k 0x8491d5b393e9f6d30d3498848927d21c77a243d23d728783ccfa24b4cbd51ba47f0955191e739363fb748795621f1d4c4ef1fd125ba3651b3c47817b0f398f71b3cc8f4694e439264a887ab5cec9)))
(b 96
(b 124
(k 0x7976a8a948f70f32ce714e419ce48429bbde64d821a3c3f244612744f11cfd29c9b87c6c24cadab82b46128ce521475de628b68192309)
(b 100
(k 0x29bf48d9faf328c9b35c374d2388f2308d6890dd8d8ef1a45b3f672e72b45c9ee84a2a2ca611c4e926cd51ec890fdab9a6729881f55a79c24ff26d0f29e42d3)
(b 94
(k 0x43dfb2929d2343429e2b313ecb2956dd)
(b 103
(k 0x7d484a71d40cd73dc95a127eba4ff3740fd69bcc83299967b8ca1393eb4cef20e12449ae61)
(k 0x1ff2b11b3c9f4a711b309263c94a448106ffa7984ef4c4dd34ba41a7092482dc24424fa43939419deff35cc2484a53f48f26cd739cf24e5baad)))))
(k 0x139454a53fcf53a4418fe5bb24297027787a649ea9134c14faec3cb952883574912e6367f9a6136712267213671224914e5eab3)))))⟩,
⟨(b 191
(b 174
(b 196
(k 0x9dc84a33d4d90f1a2a42619c29d0cd20cb7788fa499aab3)
(k 0x242cf232d90fb5ea3290a62911ba46a328aa5a90a4e62a3a850515e267d8d4e31d317b99a2b2f5484575e33195a7448616469e23e9b24c4dd8c9c2b3))
(b 180
(k 0x77accc549d1d0f17793293a3a659ea73adcdd059cc489376c23166e6199693aa68eb3413a48b1dba62becd5)
(k 0x1210fb98a4a1de62d751d0c5959cf3990c1cf5066c9e42769ea6a9f628b31495213d6570b1396aa82769eaaca6315)))
(b 199
(b 173
(b 104
(k 0x7f0f160a751d07353b3cdd244969264b84bc85313fc853b51d4652d319bab3)
(b 97
(k 0x2dcc52ec9898a3c8962e98eac9769a9fab58c19cd595ac4b3b94c31c6b14d6e5da4c3c6765785bbc49312ccd355664c9827d97663)
(k 0x167191f4d930cfb274474dd8c9f624f4590a244ae42e113148a3a6e9b2cb0dd4883f15c591fc5b9dd66f5)))
(b 161
(k 0x1c25bc54fb49452a4a4ad5926d5a67826d67393d5e30d)
(b 182
(k 0xad25a8aa1545434a5146dd085a6b3c1c3399d94a44a068caccd9)
(k 0x48c542b4a525e267aa4e2b62a2753986cec51e4292a624c41668db98faaea6339524cb868b38cbc4294cb4e62692a1a24292a73134c4a79daa6fb))))
(b 207
(b 173
(b 184
(k 0x117313151d144b33369dad6acb5e18ea666a5c3ec7d95a3acb12b9dbd418e56e1)
(k 0xf54653123a939ea92897274b33d66acd0973d632fb0977d9b2489668a9ea263451daff46466c548abd4fb374c6122fb3649d4545f662ff3d4e72b))
(b 164
(k 0x25d8b2b40d25256a9a8e90c6428e5667a8a9cc74f51397a9ce484f54e4ffa3abe6599b13)
(b 170
(k 0x1191534b996a39c2a19cf213342ed2e2c2a5454dd32e3281a92449c20ff5ba5e727389d2726290a50a76c0b12a4d4cab39e432b)
(k 0x81c4d534c4ff4941f676a9a2b2124e14790a4b2b4d4cd89a727eabe9dbc4988992b49898a6796621a94a38ca4af716e1671933cad959ba8a9396a99a49d154e6431d))))
(b 215
(k 0x9b9c9670d043ce503869f7210f19d89cced3183c9d2d51d3709ba1e8e41a0666c4c27290c34799da269b8e65190d67a5a6c9bb1d24a39a629da26968a9acd1d4c513909f6a3a6f0b)
(b 103
(k 0x3ed0f7f32c18f43c4d15a3921464fb32e3a119c795b0d7bcdc7aa8a7da3aa9a0e77a2a6e9194e4dd494f5455ee21b534756b454ff32d1307ad1e26f10a0bfd4aa28a55ae3a7a9ba8abdeff2b)
(k 0x2170d9381e2912761a9b54cfb139599f67bab6761f6ad42c1670d2b64a89cec7354c8a9e27da0e4c539384fba9818d673944d2541cff455039d87dc4d312949b85cad276f)))))),
⟨(b 179
(b 113
(b 160
(b 103
(k 0x13491274a110caf26c1d8c692a5a4fa72fd)
(b 94
(k 0x52c35593f55d5551940c292558fb458688d92ab28189b6563365109b2a8aa19baaea4b2908dbf8434da52ac95f35)
(k 0x2768b294793748309d52916578f3455ec5293aef2849f3f42aefe8f9ae5ea56a18932fdfa7f)))
(b 165
(k 0x16f1551ca49112948a2aa093a59946474c9274b39cc3407b291f54677a0a87820cf2c952d0510ca337642a5)
(k 0xc921290a1e6ea95394dc4307b6486494b7f418a65193f43ca3a9926325392dcab2195f0d)))
(b 117
(b 160
(k 0x14b0dd292636a2a9aa4b49375454cc4d51a50ab26ecb424ef63197e24ca540c9ba287f24e673b24a9aa069ca9b05)
(k 0x46e465293e96c340ff6b5f9464d89b2fd594a50f28cf64a47b2253b45505485260fe94a2b492772128d4afd))
(b 119
(b 165
(k 0x3fc347a922a49676b4a44896759484a307f29c9f7aa534712182a2a46a524d946a5)
(k 0x1376ba48536929ccce770d0ab27c9b489462f91327e3197f232a52a4ee4fcec2656e489565293e51dad2b3fbd50b))
(k 0x27e7f29c5193e4dadc868e20ef0d79a5a8fa067a9fa24c3d9e6449ea81aa4fe82854c34f540d051265196652bf50ec7))))
(b 160
k0
(b 173
(b 119
(k 0x1dd933b5a4bb2ad5946451e32928639776198a6f0508d24e1a95a32558389dcc733d4b491219790d161c7c855945676c0a064850d968a724c91264b51264696a9725e93a3a8aa9692fd)
(b 113
(k 0x4850e974a432526b7a3f0d0976482535f41a954f24e42505294b515083afa5f2186bf505)
(k 0x206bb434b706352a4b050b786a7caf0fea908ca4ca98689347cfd3e4a564a420874ba527f5b824d7652a1b4f82b1c2952186a8a8d82cd2145d3e0aaba0696a3eb9)))
(b 113
(k 0x10f49a470d084aae8ea9e97c367257d3f4e486ced2f909568a8974552b4e41e6be9d9232194bf4bb)
(b 119
(k 0x59ce489295212ec55e765191a48ca42451a25cbb27ea6a089dd051f4c54a4e53b574a54961af90711fd392cc8d51e764e60afd)
(k 0x152bd8693690d5cb73cc5c9e71f049c853f43d193bd4a8d8b91395ea4293a1e934d52321ca53bc529525bb1e1a122a92cca52729091f4352654ae5e73b10d16190835df33986a4d1b9d8c791a3305)))))),
(b 124
(b 107
(k 0x1232b11b9da1a85a2e710bb4ee369c9252465aaba349f9163b8b2434f11665692a2e7f051cff1b55cee5da169b)
(b 117
(b 83
(k 0x9f8fea754c971cd2b2ad170f98ca368ba068ab54091acc95428b94b05)
(k 0x1cc3994a36a3c531478da0a8ba667f11b468de829428b25c2754e4590a4491e4b96e102f525d42598999fd1b455174154a63))
(b 71
(k 0x8d1253ba2eb32546928486a32999f6a9a2ec5)
(k 0x294731fc9b08f1fd8a5b2162ca0a8d8e611a772ed05b491b42aa60ee36a4ab32ed364b11b39a2a7c9f686a0a23f454a52f434b66f11b4a95659a4a5294278a2e348fe7b))))
(b 113
(b 94
(k 0x4a62b17434f53ec12986b66668aa4a7d92a6914540bc425db2a1)
(b 112
(k 0x2ee6f053d50d)
(k 0x8bbec7d25ca57aa0486820e2f154154a3da5221a69519364bb64bb21a3ecbb285253660a9492e177050895d92efb3c478c367205b52883174949712ea18a917364a1494fb27dea9d)))
(b 117
(b 134
(k 0x36c548ca44bb10d9c9760f73941497296320967b2ec9f29622b3)
(b 169
(k 0x18d3a5bbec3f91e29946aca2e1a57d564f69129e8b8da51a94bb)
(k 0x23523564f120529869f6914441fd2b9d8235ea8ac342148d86b66927d9174cc95a2e28e66f545622a509fc550d45c853f86d25d17469f6b7)))
(b 112
(b 101
(k 0x3d48894a8b99f0d4e49d11bc0a468ba8aae93a4b94ad5314b7)
(k 0x5da3c7f4347d2dc1de7ea5274c50da0f7112461a3f84897511829762364b22d112edaa6287aa0a7722e6d22e829ec8298d4a5ba9c444852ee368587f45d4a958fa4896ea9))
(b 114
(k 0x2962e459fc9114248903414476929c91a94c359e7aa9c08d9cb3e1a8aa5a7a9366aa7c5493e97034a6c81254a9959de0daa5204c51177a9b287256a93f9391b4fb4a4d933cde5d93ea3)
(k 0x1f6ab415172348504e4fea727ca986828e2e50a9e0a9d046e0aa723c8d236a2a6d3a4148533c871b4fb4a4d951952bb25c91))))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0xc0040100000000000000000000000000000000, 0x40000000000000000000000000000000003a02c2222000000000000000000000000000) :=
(b 145
(b 119
(b 99
worker0.1.2.2.2
(b 85
worker3.2.2.1.1
(b 101
worker1.2.2.2.1
worker0.1.2.1.2)))
(b 115
(b 101
worker2.2.2.1.2
(b 77
worker0.2.2.1.1
worker1.1.1.2.1))
(b 123
worker1.1.2.2.1
worker0.2.1.2.1)))
(b 101
(b 119
(b 169
worker2.1.2.2.2.1
worker3.1.1.1.2)
(b 135
worker1.2.1.1.2
worker1.1.1.1.1))
(b 97
(b 119
(b 165
worker1.1.2.2.2.2
worker2.1.2.2.2.2)
worker1.1.2.1.1)
(b 153
worker2.1.1.1.2
(b 157
worker2.2.1.2.2
(b 119
worker2.1.2.2.1
worker0.2.2.1.2))))))

private theorem closed1 : ClosedState 279 (0x800042040100000000000000000000000000000000, 0x40000000000000000000000000000000801a00c0000000000000000000000000000000) :=
(b 115
(b 116
worker0.2.1.2.2
(b 136
worker1.2.2.1.2
(b 166
worker0.2.2.2.2.2
worker3.1.1.1.1)))
(b 119
(b 136
worker3.1.1.2.1
(b 166
worker0.2.1.1.1
(b 176
worker3.1.2.2.1
(b 141
worker0.2.2.2.1
(b 146
worker1.2.2.2.2.1
worker0.1.1.2.2)))))
(b 107
(b 141
worker0.2.1.1.2
(b 129
worker2.2.2.2.1
(b 121
worker1.2.1.2.1
worker1.1.2.1.2)))
(b 135
(b 113
worker0.2.2.2.2.1
worker0.1.1.2.1)
(b 121
worker0.1.1.1.1
(b 113
(b 99
worker1.1.1.1.2
worker1.1.2.2.2.1)
(b 117
(b 99
worker2.1.1.2.1
(b 103
worker3.1.2.2.2
worker2.2.1.1.1))
worker2.1.2.1.1)))))))

private theorem closed2 : ClosedState 279 (0x4a040100000000000000000000000000000000, 0x40000000000000000000000000008000801a00c0000000000000000000000000000000) :=
(b 161
(b 119
worker3.1.2.1.1
(b 135
worker3.2.2.2.2.2
(b 113
worker1.2.2.1.1
worker3.1.2.1.2)))
(b 176
(b 160
worker1.2.1.2.2
worker0.1.2.2.1)
(b 141
worker0.1.2.1.1
(b 121
worker2.2.2.2.2.1
(b 136
worker3.2.2.2.2.1
worker2.1.1.2.2)))))

private theorem closed3 : ClosedState 279 (0x42040100000800000000000000000000000000, 0x40000000000000000000000000008000881a00c0000000000000000000000000000000) :=
(b 179
(b 141
worker2.2.1.1.2
(b 113
worker3.2.2.1.2
(b 176
worker2.2.2.1.1
(b 134
worker2.2.2.2.2.2
(b 120
worker1.2.2.2.2.2
(b 99
worker3.2.1.2.2
(b 92
worker1.2.1.1.1
worker3.2.1.1.2)))))))
(b 159
(b 176
worker3.2.1.1.1
worker0.1.1.1.2)
(b 175
(b 121
worker3.2.1.2.1
worker3.1.1.2.2)
(b 171
worker2.1.1.1.1
(b 163
(b 141
worker3.2.2.2.1
worker2.1.2.1.2)
(b 143
worker2.2.1.2.1
worker1.1.1.2.2))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2.result
