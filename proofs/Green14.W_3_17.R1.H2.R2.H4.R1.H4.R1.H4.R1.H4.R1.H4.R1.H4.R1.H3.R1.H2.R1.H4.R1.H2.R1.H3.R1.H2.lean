import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2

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

private def cellTable : Nat := 0x43215088341205007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aab552a550a752a9146a14fa793a9c4da652e9549a49208f46a250e854220cfe7e3e9ecf4793c1dcea73391c4e06f371b4d86b349a0ce6632990c6623097cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1c0d06430160a048200c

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
private theorem worker0 : ((((ClosedState 279 (0x2000040100100400000000000000000000000000000, 0x40000000000000000104104504004004104d0010000000000000000000000000000000) ∧
ClosedState 279 (0x400002000040100100400000000000000000000000000000, 0x40000000000000000104100104004004104d0010000000000000000000000000000000)) ∧
(ClosedState 279 (0x40100100400000000000000000000000000000, 0x40000000000000000000000004024824904d2010000000000000000000000000000000) ∧
ClosedState 279 (0x10000002000040100100400000000000000000000000000000, 0x40000000000000000000000110004084104d0010204080000000000000000000000000))) ∧
((ClosedState 279 (0x2040100100400000000000000000000000000000, 0x40000000000000000000000105064004904d0010000000000000000000000000000000) ∧
ClosedState 279 (0x400002040100100400000000000000000000000000000, 0x40000000000000000000000000024004914d0010000000000000000000000000000000)) ∧
(ClosedState 279 (0x1000c0100100400000000000000000000000000000, 0x40000000000000000004104000024004104d0010000000000000000000000000000000) ∧
(ClosedState 279 (0x400000000080040100100400000000000000000000000000000, 0x40000000000000000000104104024024904d0010000000000000000000000000000000) ∧
ClosedState 279 (0x10000000102000040100100400000000000000000000000000000, 0x40000000000000000000100500004004104d0010000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x40002000040100100400000000000000000000000000000, 0x40000000000000000104104104004004104d0010000000000000000000000000000000) ∧
ClosedState 279 (0x10000000402000040100100400000000000000000000000000000, 0x40000000000000000000100501004004104d0010000000000000000000000000000000)) ∧
(ClosedState 279 (0x10100002040100100400000000000000000000000000000, 0x40000000000000000000000004024004944d0010000000000000000000000000000000) ∧
ClosedState 279 (0x400002041100100400000000000000000000000000000, 0x40000000000000000000000000024004904d0010000000000000000000000000000000))) ∧
((ClosedState 279 (0x10000080044100100400000000000000000000000000000, 0x40000000000000000000100000024024904d0010000000000000000000000000000000) ∧
ClosedState 279 (0x100000001000c0100100400000000000000000000000000000, 0x40000000000000000004004000024004104d0010000000000000000000000000000000)) ∧
(ClosedState 279 (0x10000002000040100100404000000000000000000000000000, 0x40000000000000000000000100004004104d0010200080000000000000000000000000) ∧
(ClosedState 279 (0x10000002040100140400000000000000000000000000000, 0x40000000000000000000000005024004944d0010000000000000000000000000000000) ∧
ClosedState 279 (0x100000000c0100100011000000400000000000000000000, 0x40000000000000000000000000004004104d1010400000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 180
(b 126
(b 192
k0
(b 132
(k 0x4391625d745337c6b45c8f1ec1aa1b5193e549323595a539272d)
(k 0xa67f0ec35752ce87f1f8ee219269921c8b03faca9951487b6834dd7835c4a945cd74ecbb07596a4fe84aedf969f27b5741fd32ae88fa579d41cf924d5d5b90e09173b54256e7d0b7e5a8f)))
(b 156
(b 122
(k 0x3393ea12b47b0434d8f61d67941cad17ad7136c13f86faecb528c519d6cb1d6bd2b5423f22c1e61e5395ab3)
(b 170
(k 0x75cbd2b4dd47069baf22659f235cf937cae10d0e8f0dfc89f25e9968f9a243a843acf9509366094e5d82cc8dbe688a7304bb344bd8f96eb3)
(k 0xa2aba759f2d7aa2136572f4f559a528b09bbe4896b98e50a5217ab3689ceb7)))
(b 176
(b 112
(b 170
(k 0x9bbad5b43d3f0e54fbe434e7650b031f)
(k 0x25653265052446cca491a0a9d9423ca5215c9f19d295b91a3e51b09b568f250c7d2b245294cd740e69b82922c30d3b8a7673887bacd934ce7509ae11aef43e532d))
(b 192
k0
(b 88
(k 0xa1594cb34cd73e4c108122e0a48854b5cc13f8eb27d42c3)
(b 64
(k 0x16ed727c4e5323db3a2465b651fe3049f4ed16cf)
(b 52
(k 0x23542ff574cf0fe10f39c797599f91509aa489ae60cb4256a14ec914698247c699aeeb41c9b0f953b04fec3)
(k 0xcf1ec619e24f9c6b6a5a07b4da7c728f68d2fa849115a3c8e62192b4d9c6235421a6eb38cf939d6e8f))))))
(b 206
(b 121
(k 0xc321c10e9b59a2c7f)
(k 0x2cc5b96661850b0c1f3555137d29468f62dd512ccdf166c31ed293cbc4285325ba5222c9b37cd92dd663db8c545325b9aa8f9fe4388726c7f61a5243d5d30c9b37d2d598f6d7))
(k 0x499bee335e5a78acc871ac4f8366468fbc4e5599aeff)))))
(b 176
(b 192
(b 194
(b 112
(k 0x69c7ee35340cd941cd73dd0f)
(b 76
(k 0x1ee729af070a96a97a63bbc8398667996d90a97b9ca759ae93976a7b8c2f4a9729c70f)
(k 0x47df6eb3bc3edc68f9de6736438df660a9eae9fc3963e87b2e1ca6bb8d1f499de0d57aa34d938e9e29ee3608e3394d7304bb32c9f3260e9d)))
(b 122
(b 76
(k 0x152e5244d7021b663e5195e365dea708d839de87a36829aebb0916d8d6538891aca9458ce13a54aeca72197a1b6a72a4e3254fed3)
(k 0x10cd633a3c7b1cc8b11c7f01e4c14490cc64d8a333c8b3bcaf1468797677a3e43358d72bc4db04e33bcfe9d14e4584a9164707c730cc5309c9d23d36b3))
(b 114
(b 76
(k 0x3bcd323e7797a51bac10d5a4d97ab31a65cb54a9aba779a6839f6a91c66997251871d4d524f9655c532bb)
(k 0x673bcf9364bb28c4711a3c8f6258ce1b48d2546319c71a2d5d2848e1de9f26cd32facc7f))
(b 218
(k 0x136e341caf1526ca9e8397b3b0e33791aa7a82ef12a728d64e9b62cda66a9431f25683a4e06f6de3c7ca0e659b35f9d81e5a6cf2543f1ac3053a4336c678f9791fcb319c3f7794299)
(k 0x1ea15a6d9eca74146e499366f23c14cde1f9fcbf284670a9d15de4f98281932b2af2112d33650f24c9b2f4f73bc34e3e77b6cde8b)))))
(b 194
(b 207
(b 228
(k 0x3ed0f47c99aca7b93677a3c4cd3a43a844ae7e77b0c4991a3793e77a0e71982cf1ce7783cb3d0f26deeb3)
(b 240
(k 0x1f675c7cd533c23df66790ebf30c1cab995952b39f60c353bacbb33e7f3b0e571907469de439ba11ae53bcdd35d3a4fa843ece74ae460fae339ca93667ef7)
(b 216
(k 0x13b5d4fb3fc395c66e93e6b90e7f966a125673a1e39cd938d079faa6f7)
(k 0x19f3b2fd833ec7ba7ecab061431f3dd657dde4b31ce9dad687afe3dd7f55d7ed3838d427f2fd0f27ecf2cf2a3556532c17ad72347ea14edf791))))
(b 201
(k 0x36533344ef2cce135cc32ecd332ce712791a6e2a96749dde6b9a6eb)
(b 189
(k 0x1f6a94fccf0f73552754871a84c135ca349cb932e7ec19a60cae373bacb2af25d53facaae153779b34f5fd570f7719966ccff13330bd39cd91bf063c93e609ae1de6be457f1f)
(k 0x10f3ac624a1a9c7d714cc8784fe1e83bad3326eb26cbdcef))))
(b 204
(b 112
(b 146
(k 0x12236aec1b5f28da3e9b29c719a631926b709171a1e8da568f9326702f4767b1784e2993a0f85ebad1f4ccce11a4dcccd339cbea1)
(b 170
(k 0x759ca69cec4adc669aec919d23ea8e54a36469c6ef)
(b 218
(k 0x1ccb72844b13b548f28d9de46a568b1279d9223394277a641e4b79d8ef394d3829aa265431f)
(k 0x2563f3b3dce33a4225c69d9b269a6e73a268788d284d33949f1e63f8d074b4d1639877ccd1b635231ae69c7d36c3))))
(b 100
(k 0x32c7f5b42edfe6ea3cd5046ae9fe51d336e896a11ca4c9fe7b9c6578d677b3c2edee4884db049127ca7218893bca338d1f4586b28db15088f9025141c432bc57b04fec3)
(b 88
(k 0x4fa065d982aea2c432bc5323c4ad16609eceb1ac34d075daae7c827f1b2377982ff09f759363e5076b873aecaf24582c3)
(b 64
(b 122
(k 0xb929c9f28c7b2bc730eb3054e4f8a72ecd351a2c2254e4c92a579fc3a60e609323d95e519ee779ba9b)
(b 132
(k 0x73bad135d0ad9dbfd0f4cd1f)
(k 0x699ae60a649332c0c13eaeccb4c9aa758fe5799cff095b4d277c81cf3b95a7e87e35d68d9aa6349b5b63e7b0a347dae3ac9928da6146f94d8b73448939c1d64319f2299b75768f)))
(k 0x17aa13e4533551f33c73027e46eb4ac6ec7d421ae48be4d31e48d33c8908d5699e3d8f250c7cef4c95e67069bad4793877cfd4f39d0328c9b918f95949b9584daba6b09b739423cadcbd3be3e8f)))))
(b 200
(b 189
(b 187
(k 0x1d76d3a4d3264bf2841fceb34f1250b0c1caeb45d745e9966998659869a1d42dd)
(k 0x93b4c30d5eb2899d5d65af96e6eb1e4db8d3b071994a34ecc9759aae740cd913fb68db2ec992bcd32e6ba4da0673aca07f75aa49b6189f9edbaf9))
(k 0x8f96e6eab2fb54cc3176b2abb0504fcdb5d39df289a1e3e5654ce4e0d7459bb89325590ad7ca56bb3ec6c972aeb943755dc2b4e3f3b))
(b 187
(k 0xef394187059fd1cd357c2dc4bc48e9698c4ec55950abb231d6b3b3a959422eb59599597f9caaeae222cdb1e4ef394bb285873b)
(k 0x61d1d835cd6f2ecd546c1ec219d2c33ecd5284b35668e0e75dadd5d4fcaea7eef30dd72313f77a3695a1f33))))))
(b 192
(b 156
(k 0x2bca933cde7d8779bcf541eba8b0a96b976719deae887926d7345666fadc2ecb3458e63f853b4cf351c81aed5d37942c3)
(b 126
(k 0x10347cfb4ecbb5e47a87612c7b5e5325bdb40a95b9be3e17c991bc3b1adeb5d17a549aa7193a051b547e6b0fe7b22c33dc66a9be7094e398766f1aa9d7a853da637c5cf338d0f275db2d)
(b 76
(b 226
(k 0x1af1b12c9f2ed3b44c8b2dd0323687bc43ce26838bb37cd378a1ef502a582699be4d85d166bb32a883e5af5d49d4513bae9b6a8bc53305)
(b 206
(k 0x415e2779ea5da2c4b077c151f789c6b70f19d9a68fb0c22dc2769c67aa272d)
(b 216
(k 0x40d0f6752746d395d43cc659c70f3bdda6f9b28fa0f2d)
(k 0x81b5c9b44cef3ecbb057ce5ae89899c4d1b49dea87b0c1af05b99273b4f541e775d0cb89a46879f69d9de6f9b283854bb48b26c7319c22c9b76b2cc32edc72d))))
(b 206
(k 0x3d4e30a34e9833b09b60c7caf3bc2cde27d9ea9913b414d728c78c7ef2ceadc4ede26b9768f9dec31ec599da0f6b353c9d6b811d16338ff791ccbf60a0f2d)
(k 0x1c72d0c189a1e839e2f541409f89de65a2ff7948d1b3c4c144dda4ca0b59)))))
(b 194
(b 168
(b 146
(k 0x1128dd447b23ca143cbb40d071ee50a068385dbde1e54b7c7b9be5f8df5e4f66593a1bf815451747ab21a2f735ce541d431f)
(b 126
(k 0x1c6bb21e75a3e2f4a93562e9d99c46d176a838c5dd64d8a953e3e8f22e549ce9997671af222ed339d0f3ddaa7b)
(k 0xfe363d97e83a474505dd65be999a672a76918cb8b9d6e347c37c4787a3683ada08f459423d9a7171bf0f48e8a146cb2a443c9643ccb224eb4599cbb0a3459366f9768f2368f9be54936879ecded7)))
(k 0x45c2fe8a89a3e44d3bacb0547133aca0e51c6f8b9ca699769da26e323e1bed33dd592ed894ecf64bca7c5d474ed0767b2539))
(b 174
(b 156
(k 0x37ce56d2baa124ea2acc7c9be8f82ee671fa29dab733ca39be779f28fbfc938f25681a6b3458e6952b68235942136579947f2850322672c3)
(b 206
(k 0xc111e789ae60aa235d426f88fb9d3959a2c356aea8839e46fb545767794259a3e990f16aa3e1aed547d1e35d4237d66a8adc60aa25d9ae8f8136bb739be72b04d7a09dec3)
(k 0x49eb2ff00f96babcce47aba59aca990f144daa8ba76aeadccf1768995e3f854abdae44b0cdf39)))
(b 170
(b 156
(k 0x6fc5d1310f97a2f3b4ad272a69fa1e95aec3b5173e53f91a5693bbc10e7797a71ace6675972609ae10e509672343dbf03)
(b 146
(k 0x11e7c95ceb04dbbe3681a2e3f9130df779771b1bf173382edf32f4cc7f3dde49d0ebc8a6648ccb3e4bb4ea843bc9b8da7681a2e1dea9c6d0345dbeb3)
(k 0x226bb04dbbef2e327e83a1e8d8c138e0677d646f895de51341c5da0e8dacd1771875aed3b6b88daed8345)))
(b 146
(k 0x4de36df32c789be9dc5d2344c5d94a378fe4b952136df2fc7f3d8a3509271f)
(k 0x69bacae45b2447cae50a66a8adc0ec8fc68d73c56340c8d97646d966aa24db39d32113c6aed170df899d2b6c7d6e6f)))))))),
(b 146
(b 180
(b 88
(k 0x3e4eb32d2d36c659f2759fcc914e4d926df122609ae56a56759bec3)
(b 64
(k 0x3055af928d2b51d1f36c718fecaabe5c9d28bbac4af523fb7c759361d6bb0c172be4d348a2e7492b265bf51)
(k 0xb72b47b36c9b45cdf30c2891e37c2454a35cdf38ccb3fbac4af526f9c65a5b6a30c919c7fb4a4eca4ac9329cad36c369462891a54a966f9f27fa88fcc1)))
(b 156
(b 117
(k 0x8f569368e90c4aa1e9f8ce76d042654656936379ac1bdbe4a89e39cdf5990f4ad1e76adc15a4ab04b373a1e07959c7d2b1bda6a5)
(b 187
(k 0xf2a51fd52d737cb9344cb056d454128cfed30fe438a924ca333837b2d1e2ca37ce50f2b5470e12b4edbcd051d21d593d9555051d425592b5669b)
(k 0x196e745d072e4f334c6b9be172f937da6599ec3d9c25449326c8f659660d6a735dd6738f943c1b4dce7475bea3)))
(b 147
k0
(b 176
(b 228
(k 0x6f51c1fd8610ec323e1697cb4f9044b9d2727d072a4bd758d77ccec0da432dd1e6d8f65f986bb0bb4aa5a4990eb3)
(b 216
(k 0x1ad9110175a1c23e761f93b4393b790ebaaa5ab3)
(k 0x9fa5b791031799f9a73b2ed534772a5997f555744ff221d6799d84c9ac9343ca348873ceca31ec28dd6912edb61b885b9d1f28c29dce87a3e51844b2cc72f60271bacfe1c67ce457f65)))
(k 0x24cce26cf65d833a4c7b2169b59a3a43ce50347c699761771f759826581975f24526671a68f1366d8ce7b276f341)))))
(b 186
(b 112
(b 82
(k 0x88a6cbb2642f08fab5d217d04bd5f569145a089bb493ecca129c95cc33b4544a126dd21ba94769a62548933d763985c68aa0982435a42b1cd36222a8a1294d156926542f5)
(k 0x9499e5d9da892b42f42f4141e299daa123c2830339a22c3294445424499651837a9474b9cdf235760de0f19d8113e608f23390d3699))
(b 76
(b 212
(k 0x2659ef539d052a4d53e49d30c14794a9cd326dea6b97e82c7c609ea4d93eaa8f652c0c52ab635a56aa9ca4ea06bb)
(b 192
(k 0xa928c7b17d392daaabe4df199aa853936f536e8aac802b3ae053239bd46b17c4326ebb1f16d61ab30308913d054c8860f6e95287cd7539359b6bb)
(k 0x3e581aea363da646b14c57532c311fb898612d811ec1fd4e69976c31aeaa6da8b0907b748fe2ec7f67a061337d61a3e6dce559)))
(b 100
(k 0x1e246b4cf92f4c927c2d2f9544df81869ca4e35449b404df30d772b089849514a4a15d9930711f2ee523f9323e59e4f87f61b041ac43a8a12679b6ac87517c8d38c182435d9aea3be49f32652a3)
(b 88
(k 0x6194c9f06c6b2825758d665695da065a4cf88ab32b027ddabb514f661ab284a22b4c1ca082edf2549be9cd04f684ad2112e967a068881ed114d9764880d86c1)
(k 0x50bd45a53283a8b1117cf932581424e94e4619f2aca72748c3234f935ce9a8992a31033fb5230e828fa12479d210cc33047b9ca221467f30c6b1ec28d4e4f9ae719d299296a257)))))
(b 194
(b 176
(b 228
(b 112
(k 0x21a9cb734c9b1cc21a44d74140beeb34c73468bd6b9b2a1)
(b 102
(k 0x27c96358358f6e52f97e4389c470e5258d6238be9d)
(b 132
(k 0x7f04fb8cae7b30c3b2a4d943c4717c7335425a7499065a7cf2569b215a7f2ec9171a0a6f)
(k 0x4fa642edc6b71fcbf3244ed7672a022dd223fbac06f71aeca999a3e2ed016a8fe4ace5244bf21e16086bb324b71652b9fdd67b0e335cfe379465da0ac3))))
(b 216
(k 0x1ae779121cbf2dc2ff227596e7b1334ecd682de42b6765fb3c4acf673a0ab306bbcb222f82f5d7916b90e5987592c6b275070f6b321d334693ea1)
(b 232
(k 0x10b216d8a8472ced2f1399db3d05075b953b59d2f42f2a202eb38cd94ad0bb29fc38d8391a5ea38e79d880a3497acaa3b8c9f50a0afb)
(b 236
(k 0x33e54cab0cbf23cb333d5d41480a5ea5a8e1c7235f9661d6d3364e79da0b65)
(b 244
(b 222
(k 0x3ec7f08cb710c3b23e71a7e8785f98c5719c6f2e4c9a3a642b5d673a1e6a90e5f9c60d73f8fd427b0678284499d426ca1e9d90b3acfe42d7e6b)
(k 0x3068fd4c3ad4288d1c2768dc183fa22a12cccfa397e8fd550b028e8d75a848788a3f5d))
(k 0xc1bad0b415475756d))))))
(b 126
(b 168
(k 0x75a646f1dc932a45e5d65188bbad0b1ced54c99c9d2dc38dd64a8e76a9368fa3c31aeb488da54ae25fa8e8ba66bca3e22ee3404bf39daa7b)
(k 0x2766f0bf47d171fc8ba566a9c6df3d826546e34059f796a437dc6478f621c9967c4539))
(b 76
(b 168
(k 0x71b2c2edc66a99c4b2dc1ab015b9be5da4e8f0c1729be6a89b37cbb594bf719715e4a9565ae7b)
(k 0x26cd75e4b30bd3db3cbf06bb2db2729cf05045c9ee3d888bb3d3b28f012ed6d51513bc88ba6d3b2ed47136599862cacab8cd567c06e2f5))
(k 0x3ade43aef2e344c7db5d1130c3b6f24e9429f17144da97a9aeb3182b6aa23399e0a135566b6a5701282bcb8c1364f1fcdf3d99ec17aa0a5c427ce3a298379275f612b594a11fbec8727cc12ceb247))))
(b 122
(b 176
(b 84
(k 0x1a68d305112646f2b43c91a37982718c8bae721d637bc4e3306ca89097245525a860a1d367b)
(k 0x1ea9933c1ac6e2baec9b0e653912132675d99f0536c0ddea3590e2ec8928e0a595b688a44338db3ac8140c0fccea33d6ca10e9f23622a1))
(k 0x2ee029d9b63045f3f93af54a41cd36508fe23d150505db067693a0278946a889127ca31294c8fea72029da528993a71aedea6f))
(b 114
(b 76
(b 117
(b 156
(k 0x3e44ca56c6a72df31d0b224a91e4e709f9fa4e9998e4ad12879cee3)
(k 0x6fa72f140438d4594a4e9da2680bd40df8dd16f29c873bc4e34ed01c6bec38df66dabab293eac8ce829661ace3244b34c8d31ad0f354d715db2b8e5309))
(b 103
(k 0x1da89549f2a88f6d72e4d338ce736c5e5f6ac8ed94966b2aa274bac71b7c8b9be368ed6ba121cef142522d5)
(k 0x7cab42b6125ebacd915ab307b769c63c9b6a937c35612759be59ab2a8826612d326cdf2f4d7356530307b8493e6b9d21dabd598d92b4c71da9ca126db5d526f8768f30135cdf34dab1f)))
(b 112
(k 0x2269f7a878a862345088b5d5a9492a6a894d940bea19d823b4e53715571a0d74cab4d51292fae246a22a1256bb090656f9ce5e850af4a9575ae76876aa4bd6898ee9)
(b 232
(b 103
(k 0x1327ab24d706d1ec7f284cf0937c152d77c9c65e9ce2646b15c931edbee9)
(b 117
(k 0x32b7cd73e4c911b6fa1e809a66b992718b91c64da3c6727c9511ca184cac749f271829a3c6b15e12eb)
(k 0x84c2ce738cd91458588e3e612649ec11a7b84a2678b0a1ecd137dd2aeada05736c24470d7344dae9499013a4d7324d33b5d71f)))
(b 192
k0
(b 64
(k 0xf7391763da72e940c471f6b6aba47ceb1eca3b8c240995d9bf39748aecaceb6a447a661223d94132df44428d0726cca3caed1f7488f51)
(k 0x4cbec8f8d61ce71aec9b3d9be083a36a2bb26d1147ba41e47d1ed42339324acf911aeb41d1f09111a2959649ae9c89ca8c8f3ad9160511025a3ceb1ed768f86f9fc991ed4649d45d23f))))))
(b 98
(b 156
(b 117
(b 218
(k 0x1cf3934cdf087599023798235907305a23c9474709b7c901235a64ddbf2b08773912e3)
(k 0x959ec3f1bc0df793d912678a63c9c62567b43bd45061e44a72718b2bd5395455a571ce4a822879421950e6484f378f2a51f61bf57594f9a09c688b02ac837a6d4109b28c7e6b0df8d9f28595e737d))
(b 103
(k 0x4db865671b04a12b43e55a3c912d739cb90893263678a4e8786fb84893acb33c9ced3)
(k 0x15ad338cdf384e731cd711a4a9ce71a24345e6739726f8e12a49b284d11e48929d0f69c7c3e6a2beb02b8ab250a5259a8a1d667545292842792250acebb11)))
(b 176
(b 218
(k 0xe734cad254b9139b2ae22b6525999e645431f19e6492a3584ab2cc933cfe71835cca3f50a8c1e5663590e50c442b5ea2b8c8a3c67359420d6f9284b3254871e60abb)
(k 0x5dab46724ccf1e40bb568dcdf2907ebf037aed5a4ac14870d77c92a7199e88865a24ad3449d2a4f2439fc0d73fe447ea1))
(b 126
(k 0x5c4bf2453b2ec605272906b759aa9caf37d0d5819c299a52859538d039daafb5042b676998e36fa8e8f95228dab793daba1f26aaba6f0fc6b948ad0a3ae9766f1dd9e4ebd43d99eae91e43a5311)
(b 76
(k 0x176bed644f1fc28cbb789f28fa0689ca40f27f19d4e3d8cb4d9226a84915c9f4e57d38c6b5dbeccf2024d952699f2489aa598c138cd5678495c49f2cc80b3c13de32938d76f5)
(k 0x1377909b2854659976f5050bc56711)))))
k0))))))⟩,
⟨(b 196
(b 144
(b 141
(k 0x12d84946a123e829761869f88be489)
(b 121
(k 0x2ecf73549f404ed2a4d9)
(k 0x3bce12ed013743e4ef8d9ee1129ebd444bbca322cf77081dd2ea31b4ef2445091677a24616aac42865a5d83da44bb3e5c29d8a128cbb7ba2251ccf10f3d4a5515751d375de9f)))
(b 149
(b 165
(k 0x96b5c77244bb2d43bcfa8f9764da7d0f11e3b8fa97a1e4d8c2b1)
(b 159
(k 0x2c4f1204dd27d2b25a8e9ba4896a4a48f1172b205626b0b19596a1169f116b1474dd9ea1c22562d5)
(b 164
(k 0x2af3d4b4c31622c4872351f4d922162994f4873a5772b05fcb532d5)
(k 0x23f1d4acd534d0b2443a6568590e87aec27aaf58a1e8fa166988711751a1e3da3e6b4d895c14e95743593a4c91e518f71d5dbc52d))))
(b 99
(b 161
(b 174
(k 0x1ee7113f8eaa695b5c813bd1113d2e5de579ee9f3047b942439da1537caa26b2652116e3a27f1d51d2b4a5febb)
(k 0x445d2d73dc3b63abb4f443d62959ee2d942468286aa873dd3eef176438aca1c81508c37ba1ef5094cd61e85a2e76850c4435ca4bf45c2867ea88f6a9a7e3a2528fd65ef19))
(k 0x43c3fd9a232a13b5094746f4048d096a850e9f8dbbcd93e476b0450a1e42df260a3688a5a8ca02d72fa08785b34692c5426192e87982f7))
(b 119
(k 0x6699eef030a849166bdcf93648509dbe54251a3660a568090ad725ced)
(b 94
(k 0x8b789ef0533cef2d4c10f741582489ae3fd3e77afc048a2dde6fa0a749da80b34ff34ce716d6a0f730822e7a4748b35aa204cd234f77887fbd425a5b19d0e3b9ba3dbbd3e256ff43daea1)
(b 89
(b 159
(b 117
(k 0xd69d2c4873b44787b43a52a8a7c7890b0b43490e7d589011f50b47d3e1ec871dc4b616632748b2059a2a695902bf12d8da163598d1aa1)
(k 0x2c66120616a13b48d08b76843d1cb54048b508d642bc44c8910c67f8f645a7d424294613e8b445331846b58b54d3))
(b 164
(k 0xcaa82a18097e48b54b5142142c32cd294f562f1364d310b27d42749cea3a02879a61fe9ea84872cd0f789dabb)
(k 0x266b105dcf626e748cff34cd73650b1325091669a2206b45cf422daa43b0d513fc995883fe96a121ced116359433d54576f1)))
(k 0x8b2c4c6910204c6a16690a5191a0929128c8158ad4588d20a1249ce8b236369581f63699a16b15a87fa670b46c8b1646966846a849d4f4b511aa3215e2bb)))))))
(b 187
(b 141
(b 144
(k 0x10f17651909474a34ba92f92f489)
(k 0x1fe879129323a0d6e91268ca847f78a0a27dee6ab840459a676e95093abd11b87a1643982a3a3a95843e3a92a7ae93fd110c1cfe3a88a5251c65e243d1d4b505305ee9b))
(b 117
(b 89
(k 0x19b0b4ed093a51d1d28dbbc849ea9eb8501044656efaa89ea85ea769738c9b2f1)
(k 0x1dd82475d284b84162f1779ea7490923a84b04e9285c26b12b939de7b84cb049f2850f709fe14287a235507d50a1ef53dced0a13ec65e29b))
(b 149
(k 0x25c9f13e519124b982bf36c1129f7792e789eea112e6eb4c284e9475de7aa0a84a4e3892e7c9ee3c4485de788bea11e2f72553e1b6f53dd829b)
(k 0xa3a85ea768ae49849a84ed4651d77a7c711367792ef74150f36d230425428e9169f28dde1e29f1fcdb43d335899ad508958a466d90a4f9ee27cf74db04bd))))
(b 115
(b 161
(k 0x1fccf2fc7091288a76669deb12564092e388ed256ef2bd3e9b06b8e9de20a9f43d127a9da02ea7e7f1d06ba891a87cad36bb)
(k 0x77c4cd311a6d93e264d939ce92c5124daec2edf21df053d4fb4f84dbbdba11d77a1e9b07b9eaedd209e92576478db2b08f5d90e9723a739ea74a2562e101fd2eb14495e3699ad5))
(b 97
(b 214
(b 165
(k 0x24c8b2842ecfa6f9365496a61b0437cbb709525ea7c1345a9b46170896a3cc34d952b1)
(b 141
(k 0x21eff28e9da5688946668a12be1ef1354db0c0a1ee1359423f9266a851c44bb26db6f9)
(k 0xcd3b4f9058be5b6d5375233a46e8476a6b1375f2a493e1426b30c7b7a83d916bb21dd2e11125191126caf22ce1a9870abca928d0f195a69d9052851939d0f0551851aa38aee106b8e8f645a6d76f1)))
(b 250
(b 208
(k 0x23aa124c7f36ced2f5094b4ff132217594a48e789ee30d633fced3ddd284bd48b)
(k 0x28f093a41db2d23a3ac89d26e9b63f0f9849da7a9d2870fb50a8a7483b5d3052f4e13d4db2b8ff3a5113751d36ced43cf4f70af6b9265e85dc75354852d709da1ef096d8566172d3ed094d5eb61))
(b 205
(b 184
(k 0x4f49ebb4db3dd351e2769aa2c49b7bd14a3c2443de26db741ecf74da5a7fa6a738f127ddb1d)
(b 208
(k 0x136f784b84db1092865a4c9861edd2f5)
(k 0x4247abfcdd36ced4a4386823f9b71d0f784a3a769fe6ecb42253a7a8fe6d8db3d49b438e91ad051fcbd3852d36f220f5ac9d3614449b498fb3d4dd44488ba4db474af3d)))
(b 220
(k 0x11d74b84f748c7f24cbd3fced23a849ae6eb6c9e9fe9a9863fbd449d01425ea6b9ba8e9ff2d)
(b 202
(k 0x50bd59126cbd1fced374db474e924c11dea8e9da06b70aedd26ea1c609ea8893e8e9e26b888ac5ba445d257)
(k 0xf7093a44b64288ab27489691cdd3a6a23c4e9377223f1f68e9da4c9866ea74789f2445ea7692687))))))
(b 88
(b 214
(b 159
(b 101
(k 0x10570a3a6e888a849b789ab3d142789365da265acccf7084c6d13508c29d9ee09b214451d4fd2b788bb5a9ab47)
(k 0xf1245121428958b842354246c8958850c6d9a2651d22c6b08950cf5e2bb2a424612379e2d50a3a66a174850a2cbb6691a10c8b44562b5))
(b 149
(k 0x27d093dcaf35ce73c505474e93e44f5827c9ae8e91d4f5e209b78a2c4d9ac8974aecdd)
(k 0xd708ca228978c14e737c222b12ec9f789b2489be7bbd4f948c3dcf688a3a6e912db19a8d9ae3dd82889124450f465052228ca7a3d8d67aaede29b)))
(b 205
(b 202
(k 0x26e32f12ecf948c76b6d2d3842c622669224d882c9d1333576f5040ac53648816d12cd1f46544d761eb0b3851d15c4dbc4dd24cdb3553eef)
(b 184
(k 0x16d45635055f43c4efacbfd091358d9aa7ba8f2d0f1779dadd076b9cf14fe16709af1d)
(k 0xd7a0bfce11df2136ced1de6dc747aa132d1ee1128daec912128e9be888ae6199e9f779b61e2c351451e02a2a132d3fce97ad2505)))
(b 202
(k 0x222db3c4ff3b52d38427e2688a426e9e2242e13b4ff3c5d2ef07f61976668f6a2a22444cd3052309b93a26889e2bb2d83b1ac7b445d2f5)
(k 0x4247fbd46b24c9b1872136ced1e2879c26dc743bcf7999fe15ddb2d23a87a5a6d9da2e288c246f3a5eb25))))
(b 205
(b 184
k0
(b 52
(b 208
(k 0x8e9ee7cb85234b4359c28e9da7b9222c5aaef28a84a6a88a52265aa4b5093a4ff50bd4405eadb)
(b 214
(b 121
(k 0x2ecd5415234451d2f4ed13a54b6c474d69699a76a229b)
(k 0x749e29b34cdd2447a9d26e8ca7891ab50914687f3bc789de8958b54132b170858b85365a8ef3a5126daec1f25199a9b3497a5d843dd2f1449b6d7))
(k 0x3a58735284ed36d290ef74c747ba56849aa7fa3a769af2d)))
(b 208
(k 0x4b5ef093fced0bb27cf7509da788a3c24cd6abbc78a562c48d509be8099a74922609da7b99ef504fcb5eadb)
(b 202
(k 0x709aa6ba8c912a49f3b42ecd67893e6abbcbd0bb4e93edb04fbbcbb709ae788fe6697a0e9c8bbcdd166f11f6d736512a1)
(b 214
(k 0x309ac7b284424d64f91abb096934dd51b6c7f444cd0f76baf4235c26692278848c25aa1d2e14f9baef0bb739d21625dc2513414cd779fe768415aab1284d3789ae89)
(k 0xa0bfd213eced4a4db0b1284577aa125e9ba949af2d))))))
(b 149
(k 0x2c4749ee6f830a3c91225622129937692a31624f8a3ac49134dea739bb2d1e274a426e858c3c46a84d527e12ef15d7888da34fb3c4f9849ae121aea2dd2bb)
(b 159
(k 0x205131332ecdb84a8ab11bc42542588d64c844a8576cd3a43dd626a8c213d519ad114a49d5dbc4dd0d53c4ed2fcdb449ee9f)
(k 0x5d942739aa669b26ba2c485e2ff26413242b54d378982f548cf7051bddaebd109739827b9096b9badb))))))))),
(b 89
(b 187
(b 135
(k 0x96a847b30cb747450b74ff4f50719e7f9ea1caa93fe528bb24728478df3d204d525c9b05f32d8e879166aa4dda83b5c33d1622cd7549ba479864b932264ff2a55a414ff07b7f9ba933d542e9)
(b 99
(k 0xed40a0ebd3840dea95e94227e0e32a025ca5617ad719479254a11450159b44c727a7891a879ba83942959c2116d73fc7b38566cb07b549e26e98e4f9c2739eec1)
(b 105
(k 0x28e752cce54051738470ae41168154af4c708d2ce128e87faa4b36ba0264b643591621a5a8e9293a5ea80a0a6d84fa64ed1ad851d26bcf44a5ae91a5674bfd261e6ff4752d30d66cb)
(b 141
(k 0x50ab411c591148d508f2369664c93a83b2cc116e2eaed4752d52445c1d015095a64af42fc79b9836a3c672041b6ae7f9b2935ba7a0ee76a4ce536c7940542608a14151d3c50943d16a9)
(k 0x50aa46a9426797e459ee748f7608e7649fe6e9b419250c25b268a026eb946797a569527284fae4ad6c92a70850a7c6f2cccf6598279)))))
(b 194
(b 132
(k 0x51dcb094ecd3415172cc17b09729da709aa8b9969f1ce6c9ee709aa8bb253d04dc14f773b04395427ba4669a768b9824ee1ae3)
(b 177
(b 120
(k 0x394f339cb91017a982cb)
(b 216
(k 0x1a70713f6ba02d932cf33050f39ce3)
(k 0x1013fd1d39d0d4ec71a0ef73cd170cb53859bdd36809924884db9ce334d013cd173393f41d2b3dcf532c71b9d173cd43890d3849c6608e3415663da0210f5e95273a0e80b94cb3cd4371)))
(b 137
(k 0x1ae83aa4d339c8d2e50f0f7549a61ee8f5b9515f87aa4d0739cd32a5093dd4301)
(b 127
(k 0x244d34ad3d0dd35d264590e61821b748b59a9d0730480a0aa38b33062e83a6c4f9ae60afc6b9174147ac0526959ba8e880b8cd73756684a0ea1)
(k 0x5bc049b39cd1384a71c6539ae48905698d338d073654140542c345cbf)))))
(b 208
(b 112
(k 0x769d2cb2f473404f5504d908bbea3a258f64cb3c1cae37fa12809ba8ea843ddc66a9ae809b2b7107345ce8b9c26b8d76c9333dd29244d935dc61d2c33751d434ff285969b)
(b 175
(k 0x4eb6cbf1ea7fa3aa8a16a11426db0c1869b324a12dd457aa1a142f52dcd77f9cb29)
(b 121
(k 0x73a2d0b26c914a51730c33d166b84eaa53648b8c13a8b6797e38c8b4db2cd9)
(b 193
(k 0x5ea84e32026c9c6c339c94a12cf172d5094d75ea7f9da749ba3b63acb)
(k 0xd32e4c34a47b354b71b6a8986364e39499ea90e9aa9ea9491d6d97e8bb2c30db2c29ce34d853659e6aa04a110d614ff85812553016aa2e0d5549b30d264e76795d37494bfd174359693)))))
(b 127
(b 105
(k 0x52d2b10e6d8d6254db1ad164c9bc3c5165090e378436e91a61acc9280b696ed0b93cbc4d92361a8490f365fe93)
(k 0x27c1dad71e5524f9668b41cc11ae4cafc08769ba4e3549666093e9112b7f9e209e9f5af4b4cc8741dda679b273a12a1))
(b 132
(k 0x1a287a1a849febd12b7f9a25685cbc54e59b64e1071bce7a46886a748b264ad37853bc4a92350214e56c348b26526d3)
(k 0x76af41b5aee3425071fe83a1e41e12d30ff6b94253b64c10235cabd508e33656e538235ca5baf666b3050aa5ae4a9c683972152d71bc7938c8d2e5a660b0c365ee8798e80972799ce7094e3d5a70b))))))
(b 82
(b 194
(b 120
(k 0x56b54952dca1364cb2e49914f5ba0e9e982a90935a9a26399605b549be8760a3a9b)
(b 132
(k 0x4dad4b3048af5c64dab4a10364f30972922509c26a9968b9be9f)
(b 72
(k 0x1be7bacaa0a6cff2dcc935454e16a3a829d96e59c24245265b9367bbb51d2b21ca83b5cd32b4d57fa3a2d9ba06ca4e1665e24d54cd0150612a1)
(b 204
(k 0x6ab5c719ae912b473b24df023bb5aa6fadc23dda6f8c147cc337c733250e35a3a9b0651ddc61b9da7fa3a689ae6ea12438136b37aad4ad2347a97a4da7cd137476b5c8ea1)
(k 0x424152bd4593e568475b83d50923af543890d70ddfe4d9ea6f835cee931acbd26d250dd01080a7c761bbd45b3751d5099359)))))
(b 187
(b 99
(b 170
(k 0x374d13c4c131c549428397a7cb5c24dae84a3a6e98ed3)
(k 0xa0b75554e474a526991636e7a609baed30caa87cca433a845b2fcc1b68bf6ec24a896e769a6564db504bf9e942f5182aa9b62a3295b5854f460d05592fd757aa731d))
(b 114
(k 0x34d2529c24849eb454f46b02064ad75492e569724a93e729aaed08f364a127cbd6b9ee6f9d2ff)
(k 0x24ccf3b51d3fcf516c730db54926bf0937fa3a6d9ea59a2c475da848bd3589eab4bd7a8dd6d874aaa35d55ac93e5fae2ff5050949526a1)))
(b 114
(k 0x3a41aef96d9e30d02a5aef9298d70921e998c734ca97cbb42865235d63365094ddf22d49f6f8bea8616ff)
(b 102
(k 0x17996827a91a84b4ce53447d3646b08b879da848ff3583623aff7aaf47ab6c32e1234d4b1af0f37d233dcbec2c65c24d97fa4a93)
(b 109
(k 0xd33e4bd099235a66c9c6cf41d3d30cc135c6b9b24a952bf2cc42dae70872accc95e92a1531315c6d91e3b92a11d527fbe5a691)
(k 0x572e46b36cb525cbd30422ced5e9966f90e4a884ae43b5aecb3cc956da7cbf0ed6b9ea244ed35cf71b47325484a1ac9498d7021be46749a44c10f986a3a8498660a2c736d90e3c97ea9))))))
(b 75
(b 194
(b 132
(k 0xe52d4d5384ad0d1769be6ca7c2b5a66c9ce709aa6fb242b5ca4f9aae31ca1eebd999be39cbd2b4ee7f825a4c9b0ed86a3a43a2d52c1)
(b 112
(b 216
(k 0x3fca137c22c5b0ed8265a6cd9354d335cb7)
(b 204
(k 0x65b449b3dcb7244a10c17b996e311ad302da1d8250a026e9a65bb7c34cb77ab54d7)
(k 0x47adcad29c37d0e82916769fe8e99ca110d22d261eae3508c1bd50523aff4d9ba1f13f7ba02768d7404d507c9b34e0a1ba3b71)))
(b 102
(k 0x1969eb5cd537d4f0675ba569e88d19d4f2753d5e92c2a5aa6c9a6689be65c1cdd05493a9b6b91a6ea0438daa4fa3e829be23ee55041f2fc673b5ae6e838dcb0b364d73561293)
(b 92
(k 0x3dd7aa934cbf049a7c766f9163599610c6737ccb2fcde9b1ae6aa16b7)
(k 0x1594996c9121d3d0dcc90e726d966a952bf2dc608e539c475455206b539ae9341cbf26596152c16aa3a38ce73dd513fd05475be67)))))
(b 170
(k 0x3ca84cb3cc91b6547324d50c17b94e879426ab7c26d26458a937d1e8e8932dc9b9485b91d42d70a11e5d226dae7a96e4b9926a838a4c772549933d5ad3)
(b 186
(k 0x4dbb53315776a670543c22ddadb4e4252534e932508ba94c9957566f5)
(b 146
(k 0x4e5652cc166d326eaa5fc24ed)
(b 202
(k 0x35c738d626c8b284d376c14b704db04b64593e50bd4c9)
(k 0x5448b1ae459cb09324c13a4f53b41a6cf23cb328532739da608c9285eb5d0e992850bd4e9a2aea34cd715c8f768a1424d937cd54acf50d74991eedb692935c34cd77cc2501566bab7))))))
(b 102
(k 0x1acb71d46b91a2349f344f2bd034a6d96389a6549aa3ac1c35d7a4d9bab3063c04ff3751a4b9e26a8769c47d26c8b4f482cb4dd312baa9294ab2ff6b88b344b73646bcb4df1beff394dd1cd3e93)
(b 99
(k 0x534b48b374499ba4e95245cf47f90f5b55d4f526235172910f6b91a4f9ba3a43b3b46b49a3c35e0a609d2c311a6996e6e9feb3)
(b 105
(k 0x29a5a9322cc1040af5163a982359fe2a469bfcf12f4df1ad272910e6d8df32d165b8ed19cdb06b33b2d0f37d273d23a4e8d66db0c3b5263a92a4690eb3)
(k 0x5e84f5b6d730479549be4aa2cb92ccbf008633408ea478fa378ee45b5c691e4e5255520d54999c35495859da8f37d3e1269535c7922d2eb7)))))))⟩⟩,
⟨⟨(b 180
(b 208
(b 159
(k 0x266cd4096aaca369096c41d6b4513d81b2430d6a50a8a439962d5013e5334aebae90cb7c8ae5aa0e8184995ca55c86d9433349d1b40cf943a3edd)
(b 144
(b 146
(k 0x2c4d13c4c735cb92f4cb0ad43926659325397a50972f9162a8932529ae398f6618aeb2cbd2954301)
(k 0x68972789db0139c2f4a96b9965cbe433c991fca10d70cd0e3f97ab9b0e029ed1422d6276a161aeb739e025cb2503))
(b 119
(k 0x142cd5b98703304d73a4a09da74be54511f768b6a843330c6b484c9a0c0424c777c8266d147ebaa125602dd)
(k 0x19a74be4ed0cd2d9f23b4811da99a8acd34c346026eb9cf93a5170a9769aa83b5e6eb7))))
(b 214
(b 156
(k 0xf930cf140c909e281adcb321c2854b5aa0e65966439177c93d30c8723d1781bbc35e962b9668f916a2a6a5790f0f)
(b 126
(b 88
(k 0x21f6523d0733d5d36c8b1e6459b67caea78a72aea8b3d)
(b 64
(k 0xa75123c1f2d7a891e994e54522ccf19f5d1ac2b5324988b24c9927cf617b0347a1e67cb422e8a9691e4989628aa32e49327cf63e52d4e4f135a1f3d)
(k 0x6b9ec6b17c7324ca5087af4d62072b47d6e8f058a5c7f2b4932965a879b625aba0eed72445aa4cb125ca51234b962879ce8f5b81632d47add233bd5d4c8fc8b)))
(k 0xb73c4e7305410b721de6d717a8985b95d9a789ae0b79e95df66090e0db78b0c5712c9f22c58986448fe6b94a2595a4f4d74a4a15b8cde745)))
(b 202
(b 88
(b 144
(k 0x42c09dd0552d744df260a1e1e273bcd0f3be8a9696c2b5ce58b24122d72e5f287a16dd)
(k 0xc096cf115d7ca8a6e864a2e8396c7b3765aad06b94b812d866a952d649262a4ad284b16ec3c87a8a08f96c0d92ae9f29095d515d20feb132c912b4a731dbaef))
(b 64
(b 146
(k 0x3bc9504bc0d9aad294bd4e4172add487f58a3e52a730f0519fdf2db)
(k 0xdb2bd1f2950f19a5ccb42b65a87a723d97a459de6a879a2db7451aa9197a77896ae51f575453c55a28b994b61e1171f2c4972e4936db24919de5ba56e9))
(b 52
(b 244
(k 0x24b0f36cef4b4284936698243d926e9de5c8ef74ad4649ba879b6e706b16d812f47b5286dd75215149cc3d2d3f86dd752d49b5c3a5e677a063765a87a728f)
(k 0x10f3bcad10f568b6779fcaf0c956afa50a1e931ba9ba8a3365a6ba1e14289214a3244951ec770adc0a3c93a5adc0b67fa29923e5badb))
(k 0x126f1514a51ec10a4f528be3bb24295f23d9426897277a06dd3a421e6b2dd9256942689d28f))))
(b 146
(k 0x2f4ad36cc3023ea2b7d492a4b55a52881ea5434d4c3878b2c05076da3e3f21ea19a28f9728083fc05b61dab724c5e97258b6c99296a25714a53962969860cb2c603656d91e91a1d29)
(k 0x778fac4a15baccc31fccf0b315c8787aba1e70f3e5215756ee936c50e1e057a8a656e5e9b68f90e0f74b36d433048f33c5a9323da1e5ac9)))))
(b 168
(b 194
(b 190
(b 126
(k 0x23e95a7a6d8fc246965ba2e8f9b6672748fa7abca728f0975b82bae51f569b67b)
(k 0x634c30c0e35215c752b293a23ea16a6b213acd4056d27d45306f2470d6608f68096e16f0b49c36eca5bc05725956d5c42c4d7591ee3e6f))
(b 171
k0
(b 214
(b 126
(k 0x39c53e3ebc8bcc7dae5aa5e29ca523ca91ecad2c5cf1b29e919ae9d9ee94c1c35cc1738b72b5a6639c229f1f5e97317)
(k 0x45a2e3d9bc571162ba0e1f8f74506f90ada11e5aadcb1285338385ea848f1bca52b29a9ee8fadcd38d996cd02f6f245c5e8a045cde8b7941d916056d8da3e07b6dc1c5d8f6ac94a919b645c6cded7))
(b 126
(k 0x5cb9c76a82999ce6bc1d030e7a7a666bc7c305ce5ca3f17)
(k 0x7736cbd1ce9da0e93a0636e2e8fb0442cd32c57a1ed0b1ad1f16d5a1bd955156d5bb34509b6528b6274ad1ec8b2f68a2f62eb68d52b4972f48922c933460ed7)))))
(b 202
(b 144
(k 0x64c5c7b35d65117909f293aca12783b5d17304f73b07b8393a50aec73ab289a2eaf0f15b5ae22e3db5d92909631f)
(b 149
(k 0x13b0288c6e9519a31748d0b1b5070b185aecc90a7acb575a56244a4206bc6994b9050ad5be5cc85d273c0ca2a2678972af)
(k 0x3a5451ec5152a56b3485a4e90a2e564e98195935e3e3a507485270c9359d2509db03a0af4af15e569465b97a1f25e9ce7b44cb99d83f9ec8b2bc41d0b3da943560eb76686b9e2749ee3f23)))
(b 190
(b 114
(k 0x2da6f037d153e1433b749da919f2247818f8c0c8ce93e5212659b7907b83a8a0fa2622678c8d3b40d013031f36cde23c7b25d1f36cf96485db85d38d)
(k 0x31a5eab2509acdb3b54519a3c866ae4e947d5a08fc08f66f02ba5576e9047ac606c9709429911f3f9b6c3))
(b 214
(k 0x11b0b11ecd389b851736c4e71a8b5146d93935d4538529484de11b91db51764a646499a918c09be261f31340cbf5b54546e523c463646a0b351747c818de8bba642b7)
(k 0x93a829ca8a91af52102dcd5864c8909ac8f28caf2ee9a649423db8424345618debe992b6b6c819cea09b691a66a6b1a9086696b214cd275051723e8a749dab7)))))
(b 158
(b 192
(b 179
(b 146
(k 0x47c8fcf5452cca35952d40cf70df819ae539625d9662cc8f2c4bb2fdef551025f94a3d96650850aa4a52f5ae25ad73347f224ad4799761)
(b 202
(k 0x1aef31b66f2948b1b6499ae52d6466d148b91e5fa82c9)
(k 0xd14951f5e5450479bd9a6b9928fd5416ecd35cde0ff1f56423d6e6f0975b91ec9b0824c7b35d9a6f11eb08fec92ceab4d0f36b99a819660d7bcb02f32aac9504cb40ec32d)))
(b 173
(k 0x5346f564c9494bd4f5411275aa2f2d13345e5add)
(k 0xb7669b7554dd4932c0b7899bd95324dd9183c4c98fc5d955251b375b6f92f4375255e8cd48d6ea2a7a52a9228ad345cc92f4cb16179b75b61b66ede4c9079ad6b264a2e65d8465d265b0b)))
(b 146
(k 0x14ebd524b727a1fc7b28d492ed1fa8a72db3e50f19a8b9e617b1f43e023d8b736e06a493b41)
(k 0x87d050742cb3126080af60f2d47cad5554b36cf140e927ca1e55d0f16f0335d4516ea2ab25099f013e682474e4838669ecd729cb15e8809ad396d94a216b947cdb5ba1e6f)))
(b 190
(b 179
(b 146
(k 0x32d57052de66abb554f31ec22602aa95a23c7f1cc7b4bb348708f588789e644aa5ae5c946709bf1f)
(k 0xb914cbb0ad6694e8090e5d9ad4518e6b87ccd48747cc735d76799be5046b9225d8a12fe02a55342fcae3c8de3f90e67a4d9a991431e640ae4bb35cb56692e091a259af329ce12f4df2ee3eb7))
(k 0x65a4666bc42c4b947cb778a4707054adccb34cbd3364625d132e51f23f1770be426f475b90e3d9ba176990994396e589425e85da5ca151d1c438f73970a5701))
(b 214
(b 173
(k 0x6b5da1c7f294ad34cbd2840b15aa1dc216aa129cbb77b748b0b5458fe1fca15ea1e3795ac30dfa39765fa2eb7)
(b 175
(k 0x30e92bd24670b74af2ed3d0b127e9627a871acc35abbc3dcb5669ae8f976b7)
(k 0x4f51f2bc7b2dc47dc27b8a73dcf377912579e3130d65b9860796ebbca6b5d1730c8b7995e0b55bb34c72f4cb30def0f)))
(b 179
k0
(b 202
(k 0x95bbcbd47cb71475095a459c25d97a91c2cb4a6e91843d04ad5c40faa15a9465697a4a9134777c1c5a96e17eb945c21c955a9726997a8bb7dc251d8d21c21e8ebf53c1acdd43972b54d53345ddf03)
(k 0x2022bb0c7ba466badc2e50147d0b709ee0d3346072b10395a1d1f3dddf4d1014595a5ca2648d015ba1643828d43013e5c21a2a13e52b21d0b0a1459864c96f0110b66bdddf5d)))))))),
(b 149
(b 126
(b 109
(k 0x32a0ebb39cbd45c439ce368de3b8fe799028bac440e3e73a120e7818f29925cf642512d3)
(k 0x2d50f39c4f9f24ca0e44ae4a71e4d51014493263972d31764e54133d0e08f4c912bb2d61e08f4c92e2fc04f90406829947a13036aac4bd))
(b 156
(k 0x6f9f656a2f552f4cb34c0f15dad4b931d3332dbe8b8a34ed1f4250369cad01051b3d6a24a93c049541d7614147aed214a52f4cd092bd628b9970f)
(b 146
(k 0xcaaaa54ad43c1fe72b5a1e39d0f3e4f121e6a80ac46748c4d4f14a5416f95a2532b13b849cead1e5f29ca02404b13c5293e50932e1ebb)
(b 176
(b 111
(k 0x15f4ec252bbaaa8281894ae66b15cb71fcd59dabef91f65da82e713278913170bb4a5e28bc3c12a8f9ca825990e27699a248f40dab01)
(k 0x1010ad5ea1e5ca46a71e42772b4e55f7c8b987a467386525602bb0f2112519fcb32bd2d22e9da3296cac4a642d506b569666a92a2f95e43d551ad3))
(b 76
(k 0x79a9ce727c22c431fcb74b6261a6d54e5214ce4e87ac44ee4a6fa2e69bc411796a66b134d5d495216a82c5ce1d9b52515c575768f2f67301)
(k 0x3c50134c4b5168793a57ac47889dbc56273a82919766093339d0f808a73549f2b50f1179cbc4579124061e789764c95a59ac7025b))))))
(b 119
(b 179
(k 0xcf01519d281a9c8d23e68a02b10976396a4494e56b243dd4e569164e966478f63dd1b5056b52c694ae3e74b5c5a96e429ae1aef71092ca8274c8d014883ba449506b74a3d62cd)
(b 158
(b 126
(k 0x1cf493fca55a42034915c973f8de4f5494a51635c5739c3b3d93a2af2947cb449daf1906752916448be16e2d94cfe6788139cd73d844b34ff2a51f41)
(k 0x66d04126cf8096e58a32938f63f88fbe4896b94a5b03fe5ad73f86bc8e52679bc29e02888f694a3291962dd))
(b 165
(b 194
(k 0x44ac690a76d7604449fe90c04405cec90916ba9290a821be675398e4296259b742259a8b94e5899211317739fe2dd6533c9d1128f52422546549ecb38098f09)
(k 0xa95bb5c809ba6492146d4b4fdaea310935cf6749ba809933b2c41ed19485ae749ba64c7c213214596e7391e52899bed01485298c867a747b109678f68b2948f37682cd))
(b 109
(k 0x212a72c4e942d23081994cd2348964903749622c48d1ecb384b4c444b67fa0e29ca33f9f2048b9e5a7fa4cf93d9664799ad7)
(k 0x12eb128cb729c12d99a9e02dd1553064e0deb142d9a919fe12d73a827fa736d6060210167b04b73349134c7f93a4591eb1848b1555232dc6f24ca52cc8f7483fb2cb16ea54c9)))))
(b 179
(b 114
(b 176
(k 0x6bc7cb10d78096294cb42526f54aec548a348d013d9166b97619d325892a4b4992c51ecd)
(b 156
(k 0x42b1cd72c52128c2d6a2b2a52909ae5551ecd)
(k 0x19a94ad4a0a5a58aa29497e252f133494962d7c096d210b16ba4240a2e3391e5faa219a8f30258b5d172fca3949bc93a2e5199a12f0135d1728e8219b4f45d41176d749652c9)))
(b 109
(b 141
(k 0x2ec7b39cf345d0714e9683ebc497225763fac40cebb7c9260a091df2bbcd4e94bd2247830a3d62cd)
(k 0x19284aa648a2697a46d5374e92ec1ef094888f109789948946c954ad7650499084984760f2dd13e828f5896acd))
(b 111
k0
(b 104
(b 126
(k 0x429bea34a4813551f244a705f8de3ca8d076faec8905fa66a28ca72244bb2d4979484094c8f354672c67922682cd)
(b 117
(k 0x19c5b10a1336d5fa4a4091ecd04499652195ce68a9e928328ce9746c5ba0b7426aa0a8cb56f97253d2516a9291e4492b4749d071024489541d2e4391e8dd059ae9)
(k 0x1bef13a403ca8d6adf749525c9aa689ba28e793dcdd1b4852445e55174a52379a26564323272bc85792ee9a8a3290c059abf)))
(b 141
(k 0x214df0e94252d57b2c6d1f49747c84a525050959c653248549d29969d24a4858faa41d28541cc95a916659320aa91324855493acd)
(b 126
(k 0xf724497224a747d0305f9ef0151b1cb907ba2546548df1e56acd)
(k 0x3dd12cd3c48d254df25cd1146469aa6898e5c90905b4292211d2e378da46996af254245014496a4b83f4246f3ca8d9abf3745b60251d174a4c737de232dba32dd2a7)))))))
(b 109
(b 167
k0
(b 194
(b 135
(k 0x2db9edacd1f623b5d1722648962174e73ccb1a7a528b91240cd73cd2545ca99db2440c571ed324384491b032c4e735ca93f96709)
(b 131
(k 0xf70f741d096badc8f1949542ccf0a0a050923e0e73aec518a0bdcd763d2f11284cecdd42e0e910ae438de5b84a68e771bc995b483c251eb1)
(k 0x6ba12d52a413263a8d9253962f32ecb92461eea351d17166b16087da0ea303dbed9289a13172ed472225dac5aee7)))
(b 184
(b 176
(k 0x13b51d034cd2b4fd2347c3f99e8fb4d17)
(k 0x16d5051b2c48f2fd170b1739e68bbc43d891b9ccd34c39e2e839a65bc08771291fca6599bcff23676a667f9ec8fb6854b4c769ec8764b5c5da8e25ea31cf072ed476b9722825da3cd76698edd))
(b 131
(k 0x10939d3249b4ca3109519267b9d24252ab723ccf0897fa0e4a9ee7694a478f773a3678aec14f73b4df6518a0bb53342521839e291)
(k 0x8ba8de2e70f351a1297acea397683b5ce92546491273a2625d1b39c9329c850938f9f6a96bb4cdd304b9)))))
(b 114
(b 189
(b 131
(k 0x13e479264494a4c976452e481112d3244792aa5f96a27dda5c8d67390284a144a4de959d2848424de8913cb57b844cec91425aaa3109949092fc573a4f61f91e95)
(k 0x649e2ed2d4e74ac6b1e4f73441a68baa44a4de73a8cdf76b5c122e727cf1549015c9ae06125d52d7698e7424265e2c93dd071e49f5192ad5))
(b 156
k0
(b 194
(b 176
(k 0x1128b9624acad290a9808ce9d96294b54b3107549a211f07214952c59a5998ef7)
(b 126
(k 0x3341fe52378ee44916202a927c5731c973d854d84cd224b147bb40f6a323d9a8b9ce63bdc296a980a521fda6519ee04f30a3d628b8e7404d345d292c512d5)
(k 0x116b12a4405624f83dbb58139c9966844bb4f76b96c8f047b9daa639be898f727d292a4a34959a153274a422516b1484226f6908ce94a8dae6f)))
(b 176
(k 0x505aaaaa3cb35948396273946b2a2ef7)
(b 126
(k 0x225a658a0e8bb54f71175052949d02089519ec7f6b8b93351eed)
(k 0x3b44a86bbc4a8c05036aa8e7ba4225327276f17696c335da5fa02405ce8b9ee1fea327ca71acb151d2b094b354b2251faaa92a8bb5ae6f))))))
(b 189
(b 135
(k 0x7fa54f111ced16c2a4ed7390ec9)
(k 0x7394e4ab749f3041cf6d5f88396a519e253b9d92d50a35f90728d764292adf0b539dee959e293825e8e87649aa0ff3d932358b66ea5680a54f12427d9e2d51413da429491e31bdd7ecd))
(k 0x1472ecdebf34c1cf8169976f122e3fa825d86f5457e5996a47c0437d765a8fe19b7939d3542c893057e8bb742fcb56fa2e80899a05a621cf72fd9ac9)))))))⟩,
⟨(b 208
(b 176
(b 194
(b 132
(k 0x6d45cb10819b4de99244f706f72a2e609ee8b10351a5672a46a79827f05f6a9caa1)
(k 0x1716a9fc21c8b05858a2c871ce82226b151d233fb0c45e568984cd36732c4b717199a3e8b21e827bacc11f63cad13b888f97c2571f639ab013deb251c3551289c7d6f3dc97b5ecacce82a1))
(b 218
(k 0x23e74a2c21d331159443ab291a2e74b0c3352f89a2e888f995a36444d548d2b2f51b2b4f13963ea123e47d3251a5650a22cf)
(b 122
(k 0x4ac2c4ae4e8fe95d04a1107a0a3695c5c16307a0ab22ed337486f6792b40cd33bcff35)
(k 0x95a6b3359425c7fc6c7d473e419f3547cb759af26a9f2b287c89acad1199a3691869d063eb31ca488b6749ee2f8fecf595176d))))
(b 194
(b 175
(k 0x6b5893e44b54f734428b236a9827ba3695c5c2a2cf4a5a2509034a576619be19f512cca91ecc347d3360a6c99a468992256982123235db9c599be8b9ee5d86fcccff51652b5)
(b 181
(k 0x141b0a56cf354b545c46d42729de1966f979a66262f33054dcd668d94729)
(k 0x564ac94294c7cc92d54113648cf74ad59394c1266469429b3263e5ac042026f9ef338fa369496b0339c0c1a5ccc5ad831f51e02a0a362ccc933e5717)))
(b 170
(b 192
(k 0x8dba53714595ae659a9e8da8e51c5c5762e959d22cce965adaacc7c0ad64b562e689825d8e92ecc94d52b3056a2daa0c0cc11f52b07693946aebc53707)
(k 0x4ac89a2e9aa234704dd0636df20e89a2e9a8de0b3be98650a6b1744cbb74a8a101a2ace2264ccc183aec5e22ac9d2659354d9931f))
(b 180
(b 218
(k 0x39ca52849b09b2d4c11de52192a367aca4381990f450ed668b0b38fa5299841d76f12253b46cb69592b7489b15d654a59299)
(k 0x28a5bdf5593252933ca116c7b22d551664cc1dd66b299e1624dacccf99d1516a099633c15c9ba2996b34ac7b325294caa36d))
(b 192
(b 175
(k 0x9b136ac8e6ca8fe2db0237aea8bb0c51533504b318d99a8a9b4593a3f8b65b9336d12b354738b85b2ec6b0bba291254a2d6a246c1344b556d332671b0b345bc5375d)
(k 0x16d45c61a564c96e8b8b32d4c332c991aca32debb13))
(k 0x57ccca2accf9594b546c49e0e8f9963a62e991ac2cd367396ab71173999607f83cccb51368196a5bb691f2666fc1eb226c7334cb54acbb1765ac0dd2c3))))))
(b 214
(b 186
(b 193
(b 112
(k 0x1091225db2c6539cb507c2f4f6a10e54697a8896273073a24ae5e8ca3996a8b1111ccae2f93a298de4450916a733d9427f881aecb5304d1445169b)
(b 102
(k 0x99c0eb284aa27c81cb1fc4cb6c23f06b5d9369d2f48b)
(k 0x2fcd7030bb848e7291bc6f87ea88de7c97e7b2264f87e4d93202eeae7bb8a5b0944cdeb0a22cf1172b9965a8e66f845c25764e87f0b5458fea89765712d21a7536c3)))
(b 181
(k 0x33d591323f9423997e45a827cd847b4a4356a65aa2ead9f25fa52a314a679620aecb5d87b5082b912b539d16176592bc5091a3ea24a9294e6b3)
(b 187
(b 112
(k 0xbb67c2415d32b10bd3da8417644b54e5304c72f6128b1764b9166994a6897a730a9c3da21ecd134dca609ee9b)
(k 0x15ad5394c73dc6893e6386ca84d531cd1544cf45ec25d0f184a764d97e7b98ea32a24e936458eec11364a451354f140e12a88fa73a2e34cf13dd966f))
(k 0x99b0c3de127cd3cbb17667a527cb0511050b550977a7694a1e7c84cd2f0f3dcf95d93b39622b3))))
(b 194
(b 176
(k 0xa10f7acae29a9cacf15945e573320e09b68c5cbb13e589765abdcc795d1d65176509de51ce55acd38bc7c6a8de93a2e83a660e537906268186748f7140d6729)
(b 126
(k 0x11b37d1159445cdf292ed131168993288b3c8d93673a669497ebc8e74cd298985a9aa56a4d2b31e2e7b)
(b 76
(k 0x3dd0746d2b39c679769dc4c499fe7da266d98e72c5d03)
(k 0x103133459863d99e5f9ef0739499af313050c0ccb2fe3e79849cbd298989d11d2b39c1f2fe0f5944517256b0ae2ac9f694a221ab3b3dd294ce0e5e51f32d335847b4ae2745))))
(b 170
(k 0x27ce6599bc4dd2bbc889aed1b355421369d15c7f4ad861034dba4a12ec2ee671346d6741074c7cd537c9b59ab311)
(b 122
(b 176
(k 0x4cc8925cfe17707304a347d165722e729a6b30e53f9769d2068d8fe28d0395cd4398fe13e5dbbce54ad0328cde1368b06b5d8fe4309d654eca4a1)
(k 0xe908b748df0717674c3d1701cd0f4d91d6650b2aac881a6d3a3f85d9ccdf29))
(b 98
(k 0x19e94b24fb5656d5147399e8b94294a56acafa65c444d59e8faca7c9763da6604e6f2747f9494309)
(b 90
(b 192
(k 0x5d54505a9ed4547d332248e3ba22b305e6128ba361744d3a1530946d1747c3b37823c1c9da128f90c3b59a235d)
(k 0xe933c23f452b8f60e58fa0695a667bd04af45d66bcacb093eca12124256d2c4e9599bebeaca3d94311))
k0))))))
(b 186
(b 187
(b 102
(k 0x18e3f27421303395766397e3f97a5d2b484a2e4d97ea304cac4a56a9367293e63873424cb17d125e95ab3)
(b 112
(k 0x37214cf0572daeca50997499e9b2126998e5ea2c4d94a639124f86e5e9d273)
(k 0x34cdb3249b136399fcbb3a4428b6578e61a26ac05033fafc1cd76959468b8e94d8fe65982c309b328ae5195a5f982649aa136d125cc128cad45cfecf)))
(b 193
(b 102
(k 0xd75d39c17a9d1fe839d21d092fc730d536aa21766d2249b2f4e53be672d054e03335d97a6396a2ec754047f6a9be5f)
(k 0x7cafc732bcdf32c6f27437e5a819f27f0e665880ccd76739d26f86fc0cef4dacc42576819de519be0f7939bf034b536c30912d97e358cb2fd324585cc0d36cf))
(b 212
k0
(b 181
(k 0x45ccb4bd012a69dbe433ca165a2ea097f47176509da32cc33798e4045732cbb0af699767339d6733)
(k 0x3542ecde8b936c3405473e49d9767cb3c2c5aa579013bce59999e7c872d04d556d4737ce933d76b3)))))
(b 194
(b 176
(k 0x12345c95a265d836d7d3741d132f5ab50ccd652028b8962c51731c7f25ce56997e624d51ca395534ad036a9b4819aa405ca972f5431f)
(b 181
(k 0x73996cf2ecc345c5051a8b959509925fc7c16d4559a2ec08de0b533edad5acc6f9d8514bb59dfe82364333cc8930ccfac99333)
(b 175
(k 0x2066aa2f235bc3551791a07510a15fa068b9ef1f117a59929aa76b3a5e286b333)
(k 0xd3566667f9965f8dea299208d589bf33304b334d0331c1525b48ccfa8afcf717e2da8a6a996a180c7c19e6d808cf67cff256c49aa7fa82659b44ad8ef3a286ad459317))))
(b 198
(k 0xef99db57d2dcff33e570f1fe95c5d5d0e999aa25badaa39f22659e0b69b43ce72d43fba46f45d870716d59932b29aa2fd6e7d8d664aa21376d10f4d96ccb1bce940d176187330dff1f)
(k 0x8b2dca10bb5b9422eca1ae8476195e358a64acd505dd162677a2e8191740d1374cccdf325fe67d0551)))))),
⟨(b 180
(b 156
(k 0x50dd4358b65ba7211ac3076c89a2639ac891fd42498baabaa2a57914e51e3d8fc37e46959ae659de0aec8df26b569ea57142528f677a567a926b310b3586bbe60a9ba8a3d850d7426dbe6b1edea87)
(b 126
(k 0x2fa4c8f0adc8a2e96aba739b60d6a52dc7b6b85ac2d1e3f05d4f6f95699e959fe969be6d95c0f6ad7ca5a679de6d9be87)
(b 66
(b 141
(k 0x344a515a87aba3d926c094a3f2865716e2731f34526a2916b314187861ab5398292609faeb0cb532d0f485b687)
(b 161
(k 0x142b70df5a99694a2e95c142d722658aed1c4d98665d65454ad0ef511a659668b8ae73c3c2d5a24d9a6db)
(k 0xa132cdf34cd939cb9234ad15c73a826d936b39a215ab124c890a973a6ca543b0421d5256834722b532c8150982cd)))
(b 206
(k 0x1867f14c77097459be6795c4d92a5694252acc859a28b99663882a2cf52b4db2dde21fc15db67aa2ca560845c3c87116db0ad47adca56b8cc7b)
(k 0x1b28758c4ccb0f54395a359ce5896e87bc42b586968d652916d7)))))
(b 174
(b 156
(b 187
(k 0x1eb81bcb642b666a89aec34ac2b50e5b986458be35ce73e42b3034a9433335e34344b66b91695d142845b22deac4aa2ed)
(b 189
(k 0x5a5791b4bc8be68a16cd30c4e4de7690e5089b24cbf224a51fcb723c50b0f0303)
(k 0xef40cd9224c72e40d35accdde51a720f2cf34cdf81c4c7c99a7398e1deed999a20a1669acb73448722c9b78c5c5a9a261946659b263a761a29b364c77799b27)))
(b 76
(b 141
(b 200
(k 0x1030a92d9a261912af1526891285cb42a59a51a5b5912d1aceaaa9a26190f81)
(k 0x4b61e8f916959fefb0cab6d679695eaaa567f9da1acabafec6cb50330eb23e4ad12754996ab9e244bb465a3e7cc3cdf30f0329))
(b 161
(k 0x94a9c4d99669a8c5f09b9cc0cd10ad47b34137797a8605365b3444b22e72068e05965b94986af)
(k 0xcb065b454e95936729b6146e127c893962685ac42b56e4f9a26599ecd026eb31f48d297a9f69c85564e5121cd14a436c9b7aa531fc089b2ccdf30cbf9682c63f3345ccb2fd5ec1)))
(b 66
(b 131
(k 0x24ca50d71f84499cb5344811d6f2a122c679a66b822597295054295a7457)
(b 141
(k 0x1414a41d652688a9284d1545122fa8259cb5392cf0321c949da9995aa8856de4e521f41c0c7c2a5626f9962a49d2b5458f966274c32cda2af)
(k 0x12aa737c8b214b70b581879709966d9369591f728b53bce13962656912b116a16adf34e0673a2e6581fe727a9e46b3b4db2b459b455ef11360e153c7d3b344da6d99e32ccf44856b9cd12c55ec1)))
(b 206
(b 90
(k 0x4ed0c973047fa2660de555344cd5451f21c6f99a60bd4b309d7884ea6d824793e66ca539)
(k 0x6bde4632cca51dc07e7719d912ccc63f8562f91e334789ae66a846b9fd1f2528f19adc572742de520f8ee4e86b8fc334e45f3f8a3129968bed727c8f0d794c7cef2520fb35424b2bc87))
(b 216
(b 56
(k 0x32c40dbe8fa5a6596636912b126644bc421d4e819125fb04508c0a84878f9660ff296f26d2248b09b225429d96b5c08b5bde5523581ad2e45de45a97a9d2b49320542cd)
(k 0xa71de5aa3e9d9a259a1672ac426dbe589122c4df51bc4619666586b3c5366f97ec108f8f966459124993a4392947cbe143792942856e49acc8b0db45a765ad7))
(k 0xcb0a0acda2709ca57ac42be26689fe43b044a606f10a17f916cd))))))
(b 168
(b 187
(b 146
(k 0x2b647550abb5d5a5ea2f2d5040e54da85a2859e26397e13644aa48d1e497344c734ccb334b16bc3c45da20daa12b4b128dae89982db)
(k 0x3959a609ec1b6529ee1ed7058b2e1e99a26609b696a821432308f24ca53692d3347b50c3daf5904b61ea96b9a65e98e7fb243d5a26097a6bba4af))
(b 194
(b 177
(k 0xc91ae50a764f962609935908b589423d93e6484bb6c286cead344a56bd146bb4628a964d98252d3331cc132ce74b99a1ecad2953336da2dd)
(k 0x1be919cadd1a2c10ada85c291a6695b5c14256b5e8a93826dbee148d334acb96ec5ccd3240d165a6d2b4ec792b4a734cc76e83da6c5b4aca74a4cb2bc6f4edae669930f))
(b 110
(k 0xd74dc3d133d48b87f5f5558792a56a461970f1ec8b7a94a2c5b745)
(b 131
(k 0x16e7a9ec21ea56b97a5b9eaf932c7aa4615b0f3d5725285b94b0f3d5a30b)
(k 0x12944d3342c22e1e6db2d2316e6f9425ea1e6d9961266daa497214e1295ae7b06eb7dc2698db6b98e1177c8f6e135e769184d9e3174ad235152731ce9324c135ecaa3)))))
(b 170
(b 204
(k 0x29cb122ccb2fca126d0f13b6b9826f9ca1db278d856b3cdf89d642b4df819ca6b8be7ca5ac91232ce06729a256a261aecd31d030cb9db461edd)
(k 0x5fc8cf6dd03068b23d0a760df3bb897e11b5a97f3b26ccb11f7899b2343eb2f535cc91e2819ae7787ad14ef32656b89da06f56b5d0346d3b3265a31ccd2c5033249d88a6c9368fa9681b5e1f29))
(b 164
(b 192
(b 156
(k 0x1671346d0742c1db0346ef283a16b520695a0eaa9428da3e9b)
(b 76
(k 0x3c444d6247de269b2d3b40ccd)
(b 206
(k 0x19a95a1e4e9661a658a8f7989ad50700c2b14ec4d072da1ecb)
(k 0x1030cb87bc4c1058a75966097e668cb699cb130bf2cd2b89a0e4d8cd2ce1e6ddb466a068785aa848b32e260db2da0ecb42d0343d3b59))))
(k 0x24681b0407f60de4cba282d542cd22c9b27ccb4cc6fac9b70b03fced2332cbfbc8b1394bf32cd3b88a1a0858b0ccb2fc7b0e566a86b313))
(b 188
(k 0x1479bc0c5ba760d14dab607232260b5a39acc30a14ad6adf819968ba3613ec72d49329c954ac2dcf64394a49ab616ef)
(b 179
(k 0x78b2c6f2fcad0935ab34c950458a823789db2dba5fb4449d818f99aac92d2249b0893694e4dc7d032bccdbf837a6cd32d497514c92b4b3566ae34d7726c42e5b592cc4ee5a6de06c2d7)
(k 0x35d133c51b04db5d4a7793ba0c0c375231fc93b485e5a668a46d7a269db74aeb3ac69572958dbcd6465af3459686f0a2cfe5ad73c4af3bd13325b70b)))))))),
(b 102
(b 194
(b 171
(b 157
(b 228
(k 0x890bc93045a2566471ec9f1ac31b3f499de708f63233f684d53748b448d65f21c46b42c68f271a0e7f)
(k 0x4c91263b574748c239260a949e84be4396e358f61c757495753dd3f44d6451ef6c6aaec8aea99b2b41))
(k 0x1c723505711aa72c7cd73bc598c6dc656779c70b28c17cf65c53f68656a79de1decb364e3598bd4cca98394747))
(b 204
(k 0x1d6e34bd1f2f533054a75c6839b299bdcaea668f8c8b2a4b41d8d1fd833748d5c68eef)
(b 216
(k 0x71bad071af1f26d330e383cbc959d68f96671c2c5e9ae4d8f26e875aa54f4accb26dc6f7)
(k 0x34d07364a927c77a5e859fcbf071ccceb918c1bbcf735cdda3871b3cd547e5fa11d617b1f35ca91b224eeb698bd77a344db8e16838d541c59b8ce535e5f71))))
(b 170
(b 84
(k 0x1114ad4712b699d68f97a7928c3663e6a9d6729f2282d39987b3bc8928d7a8d0bd9d85edc63ed7)
(b 94
(k 0x51c23f55a38ef979cb714ec4bd1f659b35914651dde6c93741027d96ef364bf11)
(k 0x13311f9da4f594ac8fc442f65693a66266ad46cd7244bd4687cb8cb346cd74dd045f88d4bd5da0a2274899d051f4449b3e4bdaa9ac238f65f875947674ac26dc7332f97ab7)))
(b 218
(b 84
(k 0x1a6eb31ca31de789f25e9b2793551f20e5ea0234c8b12c9940546d70eb449de7c8c612c5f11d16358d33bceb11d868d)
(b 68
(k 0x659174126c5b1c47321c750d535e820ef75b1dba7899e931e26b3d43292612685b1cfa689463a835e7eeb47cd335512b7)
(k 0x2344f88eaa8225ba459222fa098cf533c3f24c1de99a088e7a9265b1cc564d6498bb1ac48dd689a0a75110ef3d6220bcc316ceb2448ba088e87)))
(b 146
(k 0x22596eb2f4a90a991be43be463c9ca5d9a646ccc112b341dd2759cb1f)
(b 226
(k 0x91c7d11289ee6aadc2672b49c99a094146cc34dd1349e8e2567f888eb1f4b730c4fe8e99a6c1fdd64ca66a398649a0ea9918d934cd72f45e986eb2643a68288c1e3f55)
(k 0x2475575a0e7f28cf5123a088d11f495d683a24473f9460f7450ec531ac5153e75966519ae1c66b40448dd68fd15124997c698ca5e9d28085ebacf947d016b9fd6f8d))))))
(b 132
(b 194
(b 165
(k 0x739f44053371af425aa4d9)
(b 120
(k 0x1de8d38ca925c99)
(k 0x80baca939cd93bc51952d50e791a5e77875c2dc69103dc2dc6699de1ac5b2cc1e5c6570d54597cad2643d9324584fb8ca92b499859bcda25ead51c2d65671947010b5306567195b0b3bcff71)))
(b 178
(k 0x13774b4cd935501045d05d2979324e869ba5013fb8c3e95283a666c996f7)
(b 218
(k 0x449fc6c8789b27f4acf73c85493a2f1126f073c8c65aa9e26c95dc61529334ca31b4f76aa2cad0f21130fbd555378b6272d3304f73fa641bc9125d16569364983adc6894e895b4ccb304e3365326b)
(k 0x39dee5f8da9915c718f248a4a38c2365671983553f9aac3))))
(b 122
(b 84
(k 0x1d643922a917a3e5013c86ca355a0a2c14052aa73bc3c91a7182556a7b2258277a6cd5087579d2379ae04b44886a72449925cb52a4f21d6a953d2b25c812d52a6a8225d6a92549b25dc6d3)
(k 0x257410bba096c7926c16d0e12abb34cd7a095a37a441a639d5566095aa8bc2f547aa9bc185367789b224ff6997a6b95d16e9))
(b 112
(b 114
(k 0x997796c5f22c7b1bd11354e30ad4c92a1c68b1ec5e3c97102c8e2f8de6d15a1d67b719aa498f2888de911263d9ae3c9166a8def7054b5d5a4a9ce6897a02f36a549b2a4a32b47d2f5c6e9)
(b 90
(k 0x4dd049315c48817a543335487a08758f3553d48774d740bc950cc571e487356827b926ff0739c70b51d2fb882a5d6d726dee779a72d)
(b 93
(k 0x99b74e94b48704dcceaa969ec9d4446f0a0a6dfe6a9cc1c70b35cd396a1a5b)
(k 0x12add0da992744ca5a5b1471b65a3c95a86856748dea71ccff02b5de5b3755f574da8692d32d0b7ba227f823e7baab750d38c733fdd29b))))
(b 82
(b 84
(b 194
(k 0x19771684f71ee699de919aed51831735aa578dd08c12a4d7b89a70b123a088f9ce54a16b6e0d6b48f420a96bc2d411a164c06e2eb)
(b 170
(k 0x10b1d67c83e55b2b24e177130b1151d550f995b4341)
(k 0x89519f26a85ebac533552e0e391d1493505538d05483d6e4d9a657a221ee6aadd1fa2db4356027ba76a0a661ae69cbdf248d8d50501685d70d)))
(b 120
(k 0x6b4da8caf11a21aaa2b4d6b2a1c471bc4061a859967c81e5967f9364ce35653e47e930d9569c64a8d62f9aab7)
(b 156
(k 0x21d545b1cc635967ca4ab2a1a2da169b32422eaa2b9326e95a7a8d6bb1f210199d146b3fd76688779c629e34ff1add6b7)
(k 0x10c1537121916136b52fcb4f504faddee2d8b70e33e5766a84fa2dd68fe34ae09f21e345b3250f410b7b6aaa6e8be43c446f))))
(b 194
k0
(b 222
(b 90
k0
(b 62
(k 0x3ac38d96649f30d09b2fc93aa93add3541bd76519524988e2f9aa0e375946a90a371b54feb7)
(k 0x93a46eb3e52f4ccbb075a45264eb74176e93d4d6aa844d557e152c1364e32e49b0a3b050153936cb34cfe99)))
(k 0x2775549424dfe5bd650d02ddc6993784d90cc929d0ee91012449b868a3a9dfe649aa152e33e4d93bd6e7f))))))))⟩⟩⟩⟩,
⟨⟨⟨(b 112
(b 99
(b 90
(k 0x12e379331bda22197a65ba43d9a65192b0ae0a92e28995766c9525e996e304f5a9764c8e25ea341d30f7c9ee509bea8b5c12a0f444ae379114b47b27889445033e51f54486c1)
(b 82
(b 60
(k 0x51d1195a4eada67694a42b9d2ccb2b5137575605591c65aa1e609a6729a27397a6bd052d)
(k 0x15ca104e408a6578262f8792b8367305e1fee92043694a22672543c88e378ce28881ba4472d49927c84cb4a0a12dd36851d86e9445752652d3752a43))
(b 98
(k 0x1bc11a1f0d87ea88ae57a526703c06e22078de2993c4250e4449f304ae948ce43)
(k 0x8709f3068284a5a8f9cc3380a2e781a3c8721a5add4a4af020679748ca2fa3c86206779ef053d4e30432bcf2e94449102bc0dd28893c8739836c3))))
(b 90
(k 0x867aba46f4243c976e34b41b0af5d92a4b9525a98e8d304d70792ecef6598e6a8bb719b260887ba4d96ba24469a621986968de1dd8223f0922503444c34b5aebd)
(b 102
(k 0x2241b1ea39a5a1960f2f46714c5f39d124b2b4a521c770ce8881f2581e29a640bd7a83ce608e0f04c2706c6784838dea73d14d73fcdd073b4d1a6f97a6b93e338be827b)
(b 105
(k 0x2a512431ea8492a4e8ad10cee4b051e2ecb449be7b9ccdd21ca5)
(b 117
(k 0x1a6ad39c699de239a27389952a524f09725817ab4a53d82f5045729532670ad699de5199606556a45ce12ae96f8849ecdd1ce893690c06c894f93a34d4a73)
(k 0xbd22413c364ccc335ca937c86444e610969ab4894c95e1f2a928c35e2294af4cb39cef37c1ce8d1e55a5e9ae39b4cf691))))))
(b 76
(b 192
(b 194
(k 0x1cacea0f715b41869f22deb955d5b11528fa9e6fe25a1)
(b 82
(k 0x2955115ef546cd72f4ad1fcdb1adad654bf11f729ee77854a44ad1ada62b4db1ad762344334cdb1ad3709)
(b 98
(k 0x54a2d9d23c4b13c3f0f55694a6d8d62709b9987e5d89b1fcce2981ada70927d9eaf)
(b 122
(k 0x45bd47f07923f56489de818fe6250932d16430796791a3586e4a89e338fe414433d516af)
(k 0x1ff620f17c4e8ff4514c3d49f67873224435d8ce5fabc478be36c5f23c43a28153050799fb123c43ae8bb32c9b33d5e33a2c4591e4e80a17669c24c1574d72fca73655e6b)))))
(b 212
(k 0x22d4eb8b0c37d827f07b3f93245b3c26cbb30c861368f3599e3989605761ec443458bb4cc953e4cb26c892a4cf578f940c9b2ec25596618d667cacf6e9)
(b 252
k0
(b 176
(b 132
(k 0x15b47c5dabaa39b24da4ea1a5a7ba663e4bd51d1f72e041cb5b9d8e556d76698699e49927cad26ce51fe3f71)
(k 0x122db1aea3a3e7f2ec2a6762ec8d3be667389da9cbba389da9ce92ee3f890bd45922ad8ff71))
(k 0x991fc3e53b99b322ba3e1be9f2eeb2cf51cdb624e9)))))
(b 100
(b 192
(b 121
(k 0x7caecdf22c9b137030bd7a9f278c7d2d)
(b 103
(k 0x1864314c1e5425d93e6492c2f4be2193e8b06bc24e3219426b)
(k 0x45a3612d337d17326e68127cbd32cef38c4bdf26f9c60f97aaee763e4e38190937cd32f63e77cac1fd5e2393e2ee76648729af098f8f1818e5969df07)))
(b 212
(k 0x28460a827f23cbb1cc8b33cdb)
(b 176
(k 0x12bacaec3f9ba2f92d35a841ae43449de4d942304af3fb0c2b88928cfe5797615d9d05e8ccda3fdc5596045d9ee43458394da5da345db04d6cf)
(k 0x25b8c9f35cc17f8a3679ea15c531ac7f1765185f1ac771fd82433bcaf2858741))))
(b 192
k0
(b 88
(b 121
(k 0x6fc45331966f8a0be53344488b7ccb4db0c7385db9cffa0ad26f8f937e2296b3cd9)
(k 0x7aa22df2e4ef33c3a5765393e63be467a128886ca7ce935cef39cdfa0986b489ccb0358f711d0a1251d111fcdf245862ed1167c1c27d16509323591e6b9926e89f4251107cc4552d73758681))
(b 64
(b 212
(b 121
(k 0xbb32cd947cf90af53976529463db9c30d1652932df06b459323d9f29b)
(k 0xa30ad478fe67ba4a52bc7b2642ec964c8f636d4661b8c256bb47b7440df28b9b265a3e95b5c26d86258ee39867a8cd947cdf26d1628cf69f))
(b 132
(k 0x13b13b4f992608bb12b5da2c533fc6b1edd36947d2d1764d8a747c9b28d163fc249dc44ae8fe5787fd5d5d39d3343d1741)
(b 122
(k 0x1364f92a3c90cd31aca71cc7b1fc2e2bb29c86578e63d9d23fbd4db11f458f63fa66267053a5361d28b0dc731ec7fb8b33091334d84da2cc15d9be7787c9326f90d464cd5f41)
(k 0xe95c5110ef28d03b48f9849926a89bbe4df2649f88a3e8f))))
(b 212
(k 0x3a4469766b93665c1c99374579e2889ae0fec32bdd24c9bb2b074a84d63b8fe4c9ba6ba8c1bea726ce3364a9354f93f932c1)
(k 0x4db0c7f12b6fa84af4cccf3045da9e5198639982f536c4cd42ad91e7c89923cf930533c0c24a39f2679126d8e608d25d1d4f28d5b3e54260814347699be3fa34d71e4206f93fb058711)))))))),
(b 156
(b 151
(b 84
(k 0x3ec6cdf26d333050b0a35e982cf0b1ca5797f9da85a6693aa50132ce7)
(b 114
(k 0x266bb4a40dee75d9126fa647597676a666f9667b)
(k 0x91579120ed2bacc6b4d97e7f9ec859d65499e1969133ca94487b5046b304a94d9668708395e66949d667a6415d29448a08aeff3b5692bcf65e82ba24bb678b4a6d412ed668b)))
(b 158
(k 0x24cf193a0283b2c2dd6624ac149d764bb9c4990765a0643976578f14dca923699a8e80a259ed3)
(b 165
(k 0x1332f507404cb)
(b 109
(k 0x10799854c6cff55c26d66a7cce8ed335d173c40515dd1d2f42e66e7)
(k 0x91ccd294bd071a693bad170f6819fedf13349cbb699034ccbb6fa0207b5dccd277393327cb33accf2d4c72e4267654f4b34d99edf15e5497659b4d0f47)))))
(b 146
(b 120
(k 0x6f848b8d764b912a5112871dc39d7665a027b860a95be639ae7b)
(b 117
(k 0x9cc44df5296cf70f7299553d9c62645b2947b17d674109b7c82dacce137cf71bc6b739a237c1c76548aa29e902e75293c4ec91b2899cec911be7a31b3b4f45b3d9eedb)
(b 93
(k 0x192571dc6f9f22dacc569364f06fcf672659d711065a24a928dd67c8573e5334f41316cf6db)
(k 0x7b2f4791ee49b7cd310145dd61dc87658876f9ee03e9516d66a7043c4596599ee07b4f493b1c4523504f76f9b69b))))
(b 126
(b 132
(k 0x7194cad354f708b448fe218b61dd74d90a3759526ca642664e809be7b9526ccb4db1016a9725e982202893c4772a4224f6519fda6ed)
(b 82
(b 158
(k 0x202db41ce334d3b075a1d23410d31c5464a97a5c96a8586bc05524d9fc34e8329)
(b 194
(k 0x15a7b8489eea934ca36ab9d170d5a79825f4b57b8f243a7a71b7d2915a264ad38ca910173e34fe949eeeb)
(k 0x13914ceb4a44d8e7354df26d0b3fa526d95240cf11de341e29990d29c6a229c875ab54127837aa4a321c5726cb9365b61cea34a50b0d55197271bacfe99)))
(b 192
(k 0x28d0b1a64bcb971bacf13843691ad5364296d378a5a0fea0bfd3349d2d719b6282e349ddaa912f3dcd57f9e2df)
(b 202
(k 0xda51b4ce25ea2e0daa51fc9336d52eb0a32a52269a2ed51ce122e3438be3797e3b93a5b916bb2823f96e49a5adf)
(k 0x739bebb42c1ce99519be5e91136c931fd52eb0e35d83fa8daa6ca2e40dbe8381fe5ee345cdb2e428e5e8bd952775a2253)))))
(b 76
(b 246
(b 151
(b 117
(k 0x48b9d274a46b18999a729f8a939e4e5113391a4e67a5f574b4264a527c0489)
(k 0x2de5248bacbf4045342cf937c9b0db9ea5296aa45183e45a5244acc4da1680a6e738f2459a6448245a6eb3e5b61d701144ad26cfe7b10b3f8aa2f516225a680936549b6cf))
(b 141
(k 0x16ef92a52d37cd90f6bf04c9dab77c9ef291aa24eed3e5524d9b26f9fc28cbb7c82467f293b51b365526aa02db)
(k 0x5db7c17ebb73a763ddbec12f4d934c519aa244c13549f2dcdf26cbb3d8bb2dd6629c9f2a4bb28d9f01)))
(b 226
(b 192
(k 0x3baabe4950d335d265bb5413b54be5aedb3dd2d)
(k 0xc1c8c2fd526a9be7c9b636d763f0b7759be5d94c4057e7b9ae9d8db1fcbf1275f8ff0175860afcf16f9f27b0df4ede2979ee126ed49d2d3dcdb28e02cf))
(b 192
(k 0x69bc4f73b4db1a64d9763f87d6d97a96b8c3e5a5769aa969ee5d81edf2a9365b6d7)
(b 132
(k 0x91bc5133dc1366b1ff060ee763c62e7bb8c9c8d6969b63ad4e1528d29cc128cfe5d93701)
(k 0x3542dd4a4da0296accf91ee6f8d6202eb3e4df5ba2e4f4f43d86baa50138c531edd67ba6622ed34057d3ddaa4d92d6257d6f9fc6bb42bc89dbacbb9ea02db)))))
(b 66
(b 226
(b 157
(k 0x254ed3dcdb067cbd2d76a727b9b70125e939f25e897a4e7cbb4ad3dd526fb5c4c9b6112a93f85dca4991fd4a578bb1fcdb4e876adc7f176a536cf6e3)
(k 0xa994b5ccf3c44a5e26b9b67b9ce6fa4ccb38c1b6f96b9526f99e1cebb36c8937dc7070d77c84d9ed5136d296581cf3371a94db5d81ed76a524d2d6f8f74b47f36d9ec1))
(k 0x25e4f99e6dbad134a53d2cc4e62e91a52f11da809ee6f86fc05361ceed37d295d85dbad296db042b5e27ba5aa092f3e53b505010913f87f4993a4db2dda32c49e76a936499275b6d7))
(k 0x14d512fcdf22c40dc660ca4af03fb4de21c6d537e0e0e33fa52d32fcdf2dc9f3ddd6126df2447ca6d827b))))))⟩,
⟨(b 170
(b 159
(b 216
(k 0x17b8fa4693a66d543cf719a2026321d1f6a97e879ef73292879ef1b116478d656a1ebd13b6997e6499a23ed521cf72fd3f47)
(k 0x48cff555d52d4856d58450d45a9a7e23f6da3a47a12025886ac051f4fd1b51cbe648509fcc991850b3d3e59d34938d11b5aa5ca7e5ea3687a8e4fd3349c7943d232c4656429fa3672b36ab41))
(b 119
(k 0x8f95b3b48ccd404336832b2030f03db5c8d9d9ca9594747e028789fc8d015659aa12569393e59a469ba1ef7)
(k 0x5659b010b16aa1e0d558a3ca11ecc7235492eca30f6d78094148cb314d1e4b1504be5991aa16983dd478d5e4535aeaa84948cfe5fa859ab70cd918505caa933466ae4bb83869d663e7ba1ead)))
(b 194
(b 132
(b 97
(k 0xe73dd0f065509aa7ba1e6da720d6a123c9924c95a429aaa6a49ff4301)
(b 119
(k 0xa1a2c050f555215e53545d672031f0ad6691a4fae4329129ca1e7bb448b)
(k 0x596865cc0535165808ef68a92aa93e66887e7d7257036d0158bbda2519a6449ce6599a13adb5c95a6d09f779ce498ef8f85abbcb127c936895a0fedb2b57347)))
(b 144
(b 102
(k 0x31c051f3bcd10ec5b2ec4721c5941e3bcbd25cc7344fe43a34329ee4e8f2549a223a0ed727c202e5c0a9a167c6adabac05073deb254c3468ea5a7ea2a86a6aeb0145f425f)
(k 0x14654d87420d731a8ca9b29727f16e3fa9a2a6f7407428b97c3790e459ae179d0ce48b08d809df653fab2c3))
(b 84
(b 102
(k 0x3968e5e9a245bbd1731c2f5a677ac45e8932ca45bbe8e69b349735c13972d8d5fbc96ba4aa62a68d645795855f5aca998eaf97c2f33f5ece742634494e69a2646335ccd236cb01)
(k 0xa6b4cc69169ca8a15369e0cf735ec240539a6adba10c9779ae8b9a65c91a1938b65d6723603651ae69b2a45a6aa6a720d69ce854d554b9648ef4e4ad1ccb7265628f14e56962c3))
(b 216
(b 102
(k 0xbd40cd13351f20e4985ae3e1f23c375e8f65b84ba250f09f5ead66ab44652fc0487)
(k 0x17a5f2750f2b4933dc870bb80877a7c972456e64835b548b40cad12d2b58845ac5ee8f06d7796e5e86ac055521d626b8ad2f5eeb3))
k0))))
(b 210
(b 159
(b 101
(k 0x7b3dcd530c3d986db2543571aa397b1f132d10db3d986b90995098687)
(b 112
(k 0xd547ca134487)
(b 189
(k 0x3543da924c91e5b890d1d7627e6b1ec8750b352747d01)
(k 0xd543a35272e4c91422650e4a97256b34c706ac7cd15bcb9172cd31e760e91f21cb9344e531e4f650a158854b4ccd284793d847ced0f47c7b594d65f))))
(b 171
(b 144
(k 0x1328d09747cbe4e90e4ca857907fb2b0caf06b5195257a461428d28c972f93e7b)
(k 0x3343d9aa5ca1e4c825d1a6b50b84b330c35817f1a6b5145b30cd15097287af44782997c932cc254be299ec99c685f358b19aa3d89f4b97c8d48cb350adc87))
(b 173
(k 0xf28f92a519631703db6d825eb9d270ad4cb3423f47b2972aa90e5995a6d8569fd41384db3c672d3)
(k 0x51c8c28c5f9fb4d39334b142ccb135596170f11f5ba727095aa4c5c2c61e5185ea8643b5cc125cd12edce2730f2ed4921d9af7))))
(b 226
(b 198
(k 0x3bc7f43eca163034796645adccf2bc33d55318ae292533f8b69c97e9936c3f95a779167b9a2c3)
(k 0x22d45594aaa3e77c8c958db91923b2a7292ab301266a2a5668a6e9cbdc3bdca9f83dd4e3e594991fccf149598be9fa3e81a2c7311f779a66ba46334e73bdee5f9ec1fddec323eab41))
(b 122
(k 0x15b3b595490ef5967691a2f554e41fdb656a1e08758d64cf5547f77cd42c5ae5c959555654d47f47db608f9da06891eca33dd7a0fe6d15cbd23c51d3b40d17468ae5ed54469724393e68cd5df8d)
(b 198
(k 0x66bc4991476691a4baf27f35cb322c7799a46a065d86aa252e2b49540d728f)
(b 206
(k 0x51c04ef48eca7f1490536a99b653f8793347f18c9f2547d202972fa848b2b221a820a19fd64be3fa2e8f1015f869bc4486cb013f93e1425f97c971bc473beb2336827b)
(k 0x4860365066c8dde7b87f2848f9d96628e7f3bd43526ca13f78a8e5eceeb20bd46c5d0747ccd43e8355)))))))),
(b 146
(b 82
(k 0x24a7f2a4c109dbe52745d01548fa87912d73844baf4292996b98e1130132c9951a0656afcb904cd2d80a7687a4ea941dae5c880a8d7a0a988a5a51c050f46cbd65a44a5015daf414e549295f2bb)
(b 192
(k 0x32c0b5ae7baed11254612247c97265a4cbd295030b5385623e4bd0a5a8de6a943dae6382fd07518fd967f)
(b 202
(k 0xb10a36b94e29576f92fd0b17d8ca8264a4653a16f3)
(b 72
(k 0x10f2a499625114b5811034cd05690a7808f751972819772103fcb55d808a9294a724cb932c999ca065d8a52650328e8379)
(b 120
k0
(b 62
(k 0xc1065cee02589e68fa243f9cf0309abe53abb1966494e4292632cfe7b97a196a92e4bd4884890f214d549275410cb4497681a656365)
(k 0x42a4c871e4bb12153bdc809ce65992889fc089079fca51dc8721880af4a35250f3e4d61da4451912438ee8889e1dad2a493ab1)))))))
(b 176
(b 82
(b 101
(k 0x3dc1be5295be52748c4ed2dc698f17096d8d165b9224693301)
(b 103
(k 0x2f8caa92240af2d809ae3c97a6ab240fcfe3397ec1044c04fe3384e1d9328d20246880a242d0fdae5c97669a1e639326f)
(k 0x264d769ab4165324bae4c132cbd0d7c697ea69767ba5255447dae63976698f38d53423ed71e5f280d967621ef714f6aa7660a970148d414a65aa9)))
(b 192
(k 0x9d7651be561051be4d343ca91f9fc8b17c34e065693e549ae499728797610369aecd131cb94c9bc8790f354cb7c9a65e91f819129d)
(b 132
(k 0x22497358ae4891a29ac4a324c9f0cb4f982379a68b2ec80a1e99aba92869a24bb28e829aa742ec653447f589462759699)
(b 222
(b 62
(k 0x891035891a5a95a549fcbb2442ecc1324569d24c3b2dc81873ac53f1f4a93dcb943d766399699)
(k 0x10e499925893a2b2064496a1228948546089489fd625d9ac2a4762a42313e519532d2251649860a8c9722c87358d732cd313b6b9a6bb3dd3267))
(k 0xfe0a980cee9a92aaa9a84e602b1818993e52b47d2343d7611b4d272a343d034cd352ec6b99669a64116892a499809ce22c998ba6a87cb4cf79)))))
(b 126
(b 141
(k 0x12244ab4a712939d2d4c912809da93a8d3307b4f9464eaf50f0f745d2773852e5288a772745de68da1e12d3da97494954d465414cd0f4e6024a51f2ed1b25ca3445f2a9)
(k 0x652e4b52c4892645fa2e51880ad5172648941d62d52ec147177ca1e5c8bf685652d45380b1c4484b602a92b4a73e4f76a96a5197a274a924c8b22444a8cbd101549ed82e7))
(b 76
(b 141
(b 103
(k 0x969ee929ca24f91f2991828c9f69ca529d9aa7caa41836580a7691a5321)
(k 0x13244ab50143cf33049d27c2027b4fa3e87a4256af4226524c9761fac419d298f8a4a5b794f529449f2264fb5d919277211f28fa2e93d253d495292fcf6a9))
(k 0x24a449ce5d9174a4bb40e4eb122e5e97e2c49129cbb73b042c71a25a898bacaaea42c0889244a707b9095258b05ce28c8d19d7f01))
(b 66
(b 226
(k 0x8199e4cac47b12765b04e7044a7d9e5fc04176f99491214176a5aa93d93ad7)
(k 0x88a0644a7665ac4bb054c1d96798b173b0427d965896a292b527c99585114e59f01058c7c672eef21418fbe4899ea5a1129d264939488927e8fa6687a3693a5aa92ecf6d7))
(k 0x80a2c7f24c670a927e027b))))))⟩⟩,
⟨⟨(b 187
(b 102
(b 141
(b 89
(k 0x246fb40c4b5f6a517ca3a1e76a8abaca5010ea918be96a8a879667b2c6a38acd564680a76ff)
(k 0x146db26cad0a90c9625693ee515a549e2819c26393e490db5491a588be6598e4f8564a30b4d9642f9524291a4f99a5186528d5a709e44984e9198e3da065989b24c65504be5193e97))
(b 133
(k 0x669e45942c973944bd36918b28b9ca80a166d0ff9186b2349f11c5b4d9ca80a242f49365a6647a824cd1b3c50b25d36729ce5f)
(k 0x29a72c2ccd2fd17505333c4cb37cbd384809de65a168b895728b1af632924a0ce439a7c224e542ca24b97d234d91732ce1224bf0be04e5f23d7b11ca24ba6cbd2b4f2c7)))
(b 120
(k 0x26cc12c4cd051395de6099a112299fc731dc8723c7b146a39ceaba16ad6baa4b909b4f9aedf0d7549e24fb2ce1)
(b 99
(b 192
(k 0x16b86bc5aeed4b5232aea0c0ce546ce13fc2970d6b98e709cb0f)
(b 204
(k 0x4ce1ad73851b394b31ca59c3d03)
(b 210
(k 0x16747042d1e873868e433ed0f4e42736c31c9e4aa1e9c9b65f)
(k 0x6d1ae65ac5551ecdb18385a6625f0d42c7b659fc76a8e91b7c55666a2a163b55536de272c5c57e5a9eaaa8b9befb1ae11ecb30cb34cd6251dbf59))))
(b 111
(k 0x1ae5ba5ce53049f3bcbd0a0b4d664b8fe61a66ad)
(k 0xdae7858f2ad0e16fa825692e9982b47b3f93a4794aa927daec900f27f29de5526f94139c28ceed717d6612ed33950b33443d524fb5cdf47adccb)))))
(b 147
(b 173
(k 0x90a564694a76b529cb134c4d92e6b89726d0d2e48d1e426e0e26c975fa66875ad1c086a548c932dd6a6b98e29c28f3328a524bad4b112755e52f108785b1d36ed14e10f792e5555a9af2b)
(k 0x1e57ee127cc1051bc54a435c2439af3b26c18e7b4ce1695aaa1370b4cd474adae8989b4e42f321a5ab7474cd2b70cb431d0e70a8e89a56ef))
(b 177
(b 133
(k 0x284934a45ab6ccb27e769422ce1e9c9b643e529b0f243cad285a64dd0f53d3d4fd4d25b474d9b703047bb4712156e2b50f4e542cd)
(b 178
(k 0x1829b34ccb5cd570ad6b9966da524798f2d15acd)
(b 97
(k 0x142ad3254d2c4bf1a62f90e5e98217a56b164927cf73b16266c0c39da65e98263826e8e65214d32c5ae252598be4f95ad734ece142cd4e4cb4a48f1dc2859a9f31cd32cef32d)
(k 0x4cdded34949f40cc730434d665897a4f9832d0ad3d8a6b4cc12c606a289ea9ab507fa2a7ac72fdde15aa12fd9a2cce531ca10ad27b4cdb2b2cb334bf142668fe26d969c982699666dde65a87))))
(b 127
(b 159
(k 0x4cc21d431b2e4b511b4a61ee14ed2b)
(b 131
(k 0x101)
(b 194
(k 0x50850cbd2958a2ee1021d12b1709a24f98253a1a89b6cd3404252d727ca7306660a16bd6d1752d0f7092f8da029b)
(k 0x3850d087a5db64997a10e9f21ae134d1b2e4b544cf10b0a9e1e8090ad1305133b))))
(b 122
(k 0x1333056250b84a72f44cd0322536d14041294dad60626da251b4c87887d1c87912db2a47da6d019690e3d82c652db129555426da6e06d7)
(b 192
(k 0x5665ad10a5669124d95a77b94db3c43961ea394643d0d36c7b9d89dc3ced44cdb96b5c28c17d2e9b2a5ae6381d56b4728d2b25da6728d74eca110f699da51d3703689deb3)
(k 0x6865a7793c2865e15ad32f4b19dd64879df41))))))),
(b 192
(b 170
(b 187
(k 0x142cb46d2b0bb508f62a78127ceebf)
(k 0x4cd772b16a5d93651996f72fc4d6766a976599470f162116a33347b274b35a9829a8a35f9960decd2cc59bbca14dc6c5d83baecef37cb31eca15a9b26084ad76f13bcad50d1b3053707))
(b 186
(k 0x519da729670f1579596a999da1deb51bca3aea2f13)
(b 218
(b 181
(k 0x284652646b142cb1dc50932bf2d47302fb2ea134e1299883aec7d3cca93356a8b)
(b 175
(k 0xbea116a6a9763595a68adc2ee125f8ee991cc2ecd5849a260850bdd1b1a65dbc5369d87bda4f14cc3c65699aed6a8b)
(k 0x2ef2e49986378c09bc3f4c86ab34a327cc12d52b3dc24d4237966c70f159a5660aed1709)))
(k 0x84dd4ed16a8ba1259a0f45212177091cc41d768b86f17f3a8baa942c30e6089839668dad4a2a668da6d16499964c97e5b8186474e895dd4be8b266136d))))
(b 122
(b 144
(k 0x16245cb53b47c99196a12bca313b738b13dca184a3a5aa1ebb)
(b 156
(k 0x47d6651a6cf72bc6f28483a26bb)
(b 204
(k 0x7b8bb45365d9be730c14d8f26f9a642a742c473449be3d9a636a7657a1c3551269872cccf74d94621f2b41c7521ca35da2c10e5b5d851b544daecbe2395aa1)
(k 0x9934c689329b28c6b2ec4053684a2e8b0bb4da84449767b8cb1cc6f58839a0f3332d426f85dc051f3045d9ee3d88e43c1d3759))))
(b 112
(b 156
(k 0x2369b2d4990ef999335d2844dadc5a4995d55d89c74176b526cef999338f9beff)
(b 204
(b 170
(k 0x9b8db7d0f44c399363d9125b96296a261130141d0f1dd7733)
(b 186
(k 0x1dc4b2848b07d747b133899a64dabc54d1399a3f2d)
(k 0x14584a665790e1df1356d0945d6f594f91a26397644c7eba8b1098f9763d8eeb70cacce12a598e6fa3e7ba36438d31795096f332c4cb21e272d)))
(b 36
(k 0x1132dc9928445e0e6f976a3a3e7b93334cbb89cb42267326576459427cc741eea12c49b4d51b6585dc049b51d131424dc7666ff)
(k 0x101968892edfe4cccd4f12d89a3ae72024c839bfe3a91b2cb71328e99717))))
(b 102
(b 194
(b 137
(k 0x41d2b24c9d11349a0f5921c8389620f3344cff424be43d04246c7498be83a565d90ebf)
(k 0x9780b2d1307737e362f9fe84a2643b1ca32b507080cacf748e66bb39451850626930b5d66032b63a3631cff25d1345dee174934ad1772a0f1f))
(b 186
(k 0x3d8bb4f2ed731415da267fcad5d6041ad7e6a93aa3)
(k 0x839768f8beb73b5551598f9f21ca7cd94d5848a0b54f75460e2668fd05595e6275d0a35aab687a2665976838a0c4d1b5653b998bf5649b3a63eff)))
(b 212
(k 0x9b8fcb47b06aac4bb4e8de3dc745dc3cdf3a4b70df3547b9693307054adccb1ef124e9be74c5c1aa6b5ba3a354bb1dc41cbb7795e7c9463f4c860b2d07354b73e4f6bf)
(b 186
k0
(b 222
(k 0x13a439272d196879767c85fcb45384a2e6aa648b0c10dcdb96848d7e8f9ef2d84899879f27b)
(k 0x45c8b2dced08fb6d525a9464f976146bf89cb5090e943cef99aa697a8e7b9be3a4538d81dd7e29d663eff3e55d))))))))⟩,
⟨(b 99
(b 76
(k 0x82a5274886769c66cacc19d5a1ec793dd0f4752d6b9c6a92e4539726bb7cbf0678293235916748f65fa121e33d1ad335744394b2c8691a7493e8e85fb44d929cb93586b474e91ed09569c6cf)
(b 112
(b 141
(k 0x9911da0a229496c1e5324099c3ca5a7323a7b22c19d16ed)
(k 0x4c8b62b8f67a95af1033ab473699c265ba5013dced3643c4f65a88ebbda2709326ca7c45cae569a64b922474244f63e8f2df30cf742d6ae3))
(b 94
(k 0x1a67b42c21e7699c473ddae71aa421af143d6a10f86ad5c66bb7c3b4e2459c60b671468471b26714c99274f21e2610eda899c8d2653ecb03da1a797891a4e9d2cf)
(b 85
(k 0x3c9c2f1424e915221e677c8e24ba168fa4e83b5cdf)
(k 0x3d986e329cb93449f35c086796b9c6468339ec752648d4fb2c2b86b95cdb3d97e829ea4693b3d1221edae6895a2e42d8ce6d9ecad2653e4e86bb0cbf2751b07)))))
(b 105
(b 121
(k 0xc304ba4d2a3a9f2e7264f1087599b680b6412a414a48719cd949845b9db6a910e10ee74ac951e4f723526cb1c20ce8b43a221d4f1194911f4d6df)
(b 141
(k 0x2ccd906dc152644a52869868eaa46b37c1db0f3790e43c79224651b48d404f721a94a1eed49b2cad)
(b 127
(k 0xeaf159a2c8e9ea9ea5a619323a4c343c8d4b49908d789ad126f0869e46b78a1e1bc8b17d1a689ee3b50d21d3d4acf737c952353e93)
(k 0xb3234b53c4e10cf4693e80b64e70949be753c9520f53a9bcad0ed86a4dd20e7331e4ed2b4db21d1ad3))))
(b 93
(k 0x3c9b6b9067549c67396a808ea4a9bed5036d26f91848954a0e6fb5c0c385b6dcec10cf718723c91a05b67b8ce935c8d21d2610e652a4d723486819e3a9921dd2848ae6bab566d3)
(b 120
(k 0x8d86ad4d7344d90936f92a4c9b2c10978e9323393e43a7a37827b0535932c127c238b62a8da339128091b0d49b2c0772d3786dbd4f639932a9)
(b 90
(b 135
(k 0xf2932541bee3499c230912b53446f2346b9aa7192e748f2a9)
(k 0x24de26785452667a24e14acef3dd0737d3e4c9666091acb1aa4f8f2719be6583559671a7a89234872047190e37911434ed33a4daea9254b5))
(k 0x23a7b15a992a46b234474ae358e640a7416d3a1de89384e337d3e359bc0ae2d37c6725d966990d274571ac6737c7b4b57293)))))),
⟨(b 170
(b 92
(k 0x1eedf31a94449be51a1e58a5c28dae58c7c87ae48711f6a90e5a972ef21ea1a563b52e99af25ca3e4f877ccdeebd)
(b 132
(k 0x3dcef504ad21c9f)
(k 0xef47c3305290eb566a3e7797f23056d8cd65b91676a1e1591f3b49d22d0f15a876b877a1c935fcf44ba82a197209735dec8b1dd6a8f8a55f852a5d1f11c931cc6f1dc9d27daf29)))
(b 194
(b 92
(k 0x6fa5cb123e4badcbb087819da809ee09728cb9959aced162d51465abdef64914631ca32c4f735cd654933390ed3dc775b876adcbd3d8c69f16a66a3e6b855dda87a02635e9c22f53335d2e8b)
(b 82
(k 0x43ab4a325cbd37c25e1f0117a779be7b8bd3bd3e69ccc1a6494460685a0e1655aa5ca927e027dc942a582289325a95a5190e27d39125728fc5c0fea9b292e87854c3cbd4584f25d3ed7)
(k 0x9d90e45a045191254c5c7db5c40d0722e664f8f38b9ee0a5359521727daf290d645af224cf7999124c84ca1cb98ba4acf)))
(b 202
(b 158
(k 0xc65d8a2a521ca715a5297a3f96c8f12c23cc66da2c40c8b5e93e479b67b)
(b 206
(k 0x10e9c96c79c3cd536cfb043bcd2e779464f9f67b)
(k 0x18154527056c5cbfc0c0c1aef3b2c3d3903d94c8b21de2938d521cb71ec8f22e07751e693aea99a7245cdb2d4d722f3923de210ed32f449b34df47cb924f3922e06594d7494bf4e61e6b)))
(b 210
(b 82
(k 0x13e8a9cc3c356a2a2a1e28cb545e7243c044e56a8faea92a2e4790e124b94c88ba653f03)
(k 0x3c50f40c788b2a9c972996e49849c5d9e28d1e6b05468281819ee8087090e535fa4a1ee4390d3943d1e99))
(b 226
(b 98
(k 0x46d0f4e4ad2e4db15523e067bccc7095a2897287c94335aa5ca1ebf)
(k 0x41e8a87a665307f5947b5e4a694ad49f179594a63d9dad704b94daa1a6972e49f2c5da87a3c6baea09787adcbd36c879ef1f5e68a8b2fd25))
(k 0x2ca206ed5e4fe530f7a2a8292aea359ec335da81a1e9a9ee8f06d925390bf87a06a0a4e80d94a615ab921c24afd3936cf621c816794543c21e0687d55394951e99)))))),
(b 86
(k 0x23a430a6b5c3b728ca299ce658474761b2dd8e771f49d09229a7a4784497a493dc8f2e5ca21247a9ab74f51d639425f15a0c56b9843b899963a91e5e840adc8f2e4bd0edca122b72b51d0ed8e37)
(b 176
(b 153
(k 0xeb515152643de827aa8a8adb51f0be3d62e7b93b1d14175a8e999422b8eb4ce924ebfc81903759fe85a3f4d)
(b 125
(k 0x10c5e9264c9125d5590ccba318932243fe6e8aa2d49328a62f0a6996620f2ef13398bdeaa571590ec53515155340e4f16e4f90aa6946509223dceb0cd45285125f)
(k 0x76653043305dbbd4b178864e9265b9ea478ae8b0aad1d594571a1df41456da3ddfe1ea5340e9b13)))
(b 46
(b 186
(k 0x409827b8f28b27c0da7d17ab428317179ee399ea890d58ba6c8f)
(b 202
(k 0x40ced26c45d6e499965aa8239536f113b5a9aecaa8247a2e60936f30a0c554b989824d8bc8bc8fa2bf4f5)
(k 0x52f1a989ca7ad5489863a3c7d22c652356e7a9374545422abd3bd160ca6f8dc6d5b92622a8b2dc8f24cad7b9376d)))
(b 83
k0
(b 186
(k 0x4d97cf501bb94c7049162f10c234ad728ca638ec8f1122d54747c0ae7999a253d42d165693608d99af48fa6c9da2e7b942891e4ad09b8b8da489eea6a165772873224f52b58e0f)
(b 153
(k 0x27c762f10a3a93650912112ff26cbd468f25f23c44a8ab69ea5b5da4edfe8aa9a57)
(k 0x898395b5505e9122f3291e3b844bb54b304f53dcae8b0939b97a2b8e6a694d7a93229a2f15d5a1425f14c770bc3b4f53c95d12c7)))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x10000000002000040100100400000000000000000000000000000, 0x40000000000000000000100505004004104d0010000000000000000000000000000000) ∧
ClosedState 279 (0x10000002000040100100600000000000000000000000000000, 0x40000000000000000000000100004004104d0010000080000000000000000000000000)) ∧
(ClosedState 279 (0x10000040002000040100100400000000000000000000000000000, 0x40000000000000000000100100004004104d0010000000000000000000000000000000) ∧
ClosedState 279 (0x10002000040100100400000000000000000000000000000, 0x40000000000000000000000000004004146d0052000000000000000000000000000000))) ∧
((ClosedState 279 (0x100002040100100400000000000000000000000000000, 0x40000000000000004000000104024004904d0010000000000000000000000000000000) ∧
ClosedState 279 (0x8000000c0100100400000000000000000000000000000, 0x40000000000000000000000004025084114d0010000000000000000000000000000000)) ∧
(ClosedState 279 (0x40102100400000000000000000000000000000, 0x40000000000000000000000100824824904d0010000000000000000000000000000000) ∧
(ClosedState 279 (0x400000000100002040100100400000000000000000000000000000, 0x40000000000000000000000104024004904d0010000000000000000000000000000000) ∧
ClosedState 279 (0x10002000044100100400000000000000000000000000000, 0x40000000000000000000000000004004104d0010000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x10000008040102100400000000000000000000000000000, 0x40000000000000000000000000024824904d0010000000000000000000000000000000) ∧
ClosedState 279 (0x100000000c0100100010008000000000000000000000000, 0x40000000000000000000000000004004104d0010442000400400000000000000000000)) ∧
(ClosedState 279 (0x400001002000040100100400000000000000000000000000000, 0x40000000000000000100100100004014104d0010000000000000000000000000000000) ∧
ClosedState 279 (0x4002040100100400000000000000000000000000000, 0x40000000000000000000000105024004904d0010000000000000000000000000000000))) ∧
((ClosedState 279 (0x10001002000040100100400000000000000000000000000000, 0x40000000000000000000000100004084104d0010204080000000000000000000000000) ∧
ClosedState 279 (0x100000000c0100100012000000000000000000000000000, 0x40000000000000000000000000004004104d0010440000400400000000000000000000)) ∧
(ClosedState 279 (0x10002000040100102400000000000000000000000000000, 0x40000000000000000000000000004004146d0050000000000000000000000000000000) ∧
(ClosedState 279 (0x10001000080040100100400000000000000000000000000000, 0x40000000000000000000000000024024904d0010000000000000000000000000000000) ∧
ClosedState 279 (0x4000001000c0100100400000000000000000000000000000, 0x40000000000000000004000000024004104d0010000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 170
(b 192
(b 126
(b 147
(k 0x9d3aa5a144fe1ddb46b2dc275c7412943dd465a93e78a0693)
(k 0x893b4a728da646dc683bac953dcd926c26e0e5caec4694f2dc53cfe2f916a32d5a64e93ed50a3ab5a66b9b245dee47cbd768498ff4f22daa2829d1bcb70ec991dd2d1fdc6a9))
(b 156
(b 84
(k 0x3bca71e42a5115bb5cc137c2cec1719ae35d429b1477a84db8ca15dd2b52cb1e368276a3ed3)
(b 114
(k 0x22c445c6689be5e93c9335c1135d509266f97c38d8e689725e9be6f)
(k 0x71a6ca11c6218d65097c992cc304bb264d32cdc69585f32c11d5a44b4cbd509eef51a2698f2489ae3994e3583bd3ecb2ccbd35c3f509be93)))
(b 206
(k 0xd37ad8c9b4acbb32cdf3b46c9be65976c12dc958f26a95a219da19869bad6e53ca341d1f37cfed70b341cbb7a87b28cbb529962cc8b34cbb1454f45c3046fb8b2e5a08e8b14695a2f792fd6ee3)
(b 216
(b 151
(k 0x50c1c772746f13a508a13ad4f304b3238de5fcb41bcf61669b2eca1288b30cc6f2fcfaa529e4d8a2a5946599b2b7)
(k 0x7bb2cdf0cb0cd425694a76bc4b702f68eeb509ee6f9966a9da3b4bd37cd30cd0705f69a0e19a8526d7))
(k 0x9349c7f26d1f2dd3b06cd3e5a07b69bb4f745d6e83b5c112a35ba5a659165da0683b8c2863ea39a66092a6aa4e7b87ba84d3136528fe56912608a122c9b5dc1dc61e3a53d4d522d2d49cf737a236d)))))
(b 180
(b 156
(b 102
(k 0x999a246a3e5d97aef09f2f9eacb0f56597685b8c3995a1a25f499125e8eb47cd60e6653fb4c4f8beaa90e5985f21d262d4fedf)
(k 0x34dd66f95c1fd2e7a9766f9963d9273d09ec30b53d916699ea439265396eb3))
(b 126
(k 0x14f69a5e77952eb0ef3fb55172ec58e82df)
(k 0x1a73b38cb705ba833d719bea108fa85337893d6b8df60897a66b309b5b94b3d1edc7454ac359c6498f63990e3bcdf0c4f932c759968fa242f5d67334542dd)))
(b 204
(b 181
(k 0x374cb34cc3355333e4489ae7c861cf533698bb6f9827bba4c9)
(b 183
(k 0xcb37c1a6cb51e7a18eef7c8d351dbee9324d5)
(b 185
(b 156
(k 0x38cc334c3ddc611a8769a5eeb18e51976f914659ac6df0c32eca96b98e689de1669b2342a489b7a1c6b53da60a15dd1d6328dbf3d)
(k 0x75de53d304bc9823ad3d0d2cbe5a19946a171d647c9666fa7a6984fb7ccb28cd7234f934d42dd1bebcb24c3))
(k 0x27ac13e4c34cc5d9366b9a2e9324d5))))
(b 202
(b 156
(k 0xb31ec4d91611b0b0fc5f37d1346d1f11d426b24e9d9a68b8eb42cc337ed27f2368ba169311f9d8df2ed27a3a5685bd4345366b9765c97a2d5636f8df26cbb4adc6b7)
(b 216
(k 0xcb41d3b2dcbf40cdf3bc38ca126cbf3b65f1b1a66f9de1deb7a3c7c16ebb3bc9393a26126d738d831c6df1c64fafcc9969eb0b)
(b 228
(k 0x14724e899c665cbc71c5c4b63677a7689db50b06bb4e368f82bbc62e25ed744d271fd2b25696b8e17451478da4e89976dd049cbe3e899be3562ec9)
(k 0x49c71a265f96d375458f9bf2f1c6af838d127f64a266fc2c649c66b8ded4b0296a8e6ec5c1bb1f4b68eafaa623ec9296162dcdd51e2f89))))
(b 126
k0
(b 216
(k 0x2f2e335d83216df0bb3ac8ef71c6bf03ebddc689acc0bd759670b46dc613f75c2d2f47ca3c1ca353daea1)
(k 0x1fcbf30c1fcc36b94289db4b342c60d2747d139791f8b87f12495983a16249f1c66bb0c2f5d695a8438deec4ace1745)))))))
(b 180
(b 146
(b 102
(b 202
(k 0x2dc4e666639aca0a665b9a25f0d66397a689966f88934526719dc870bb9b9a2a5043cccf1699c66898e197333e4bedb)
(k 0xbd2051b2dd0728c37cdb7886fc6cee31a7251ceb2f89e5289132ce32eceb2f4e537df2112eb204870eb65b6c409be43a94b196a2c6ef6591a4d9b61b45b2245f6998e68a4e675d))
(b 202
(k 0x5496db6568ee9313c6b19225cdf12244aecc625c78aecbd344d616c9b3da940b6eb32db605b61b6cdf32d36359265399287)
(b 122
(k 0x1524dccc6b)
(k 0x2daec4f1e46b14c959dc5f36c1e4dbae8a69306590d4e6f8a66493687036d769937cae318d639875a9cd32dd1f26c39b7c2b8b61f9be4c8d6bb529975109b7c9923ca8a659be5d8b6399b67b))))
(b 126
(b 202
(k 0x38c266e3489be9d95249b9ce9054a94572d8f649bc436d266796e0bedb2dc7f4590e3b8e3354df14652926539d667b9cd75d0a2152e3354955b94e4394a116e7365b745)
(k 0x1015544a5eaba815ca7654a68b6d1ad250bb7396e1ac5f1dc7f364df0be4cbc65236c572648724c6b3659f5d))
(b 156
(b 218
(b 102
(k 0xc30f117d864393259bd47cadc6f9162596e4c91a7f09e639c65e85acccf16f9a26b)
(k 0x1823f2cc1cebb2dc7e948811f479599864f1cc5f18612971a6cb735ccb278ae0c1718f25759a2c2a47e9e8df359a61a71b0d335cad63555470c173a544dab5865b9fc38cb64b996549162656687))
(k 0xa15152905db9cae7a90e50a65251ac35aea15ca1a2adc195423d8be35a8a1cf39051508e653a56609af553f966c306b24c8b286ea9c96e1368b16c16d36539429c9fc2bade8b3d))
(b 206
(b 66
(b 151
(k 0xb775b42a8a536d2cc133739456626652659be85d745e8fe5289146c8b4cdb65ba1616ebb32dcf3d)
(k 0x7aa343d67a5096e61ab4d703fb0d6db4a7a5bce41af294c93335d1b6199630cbb2a4a127ccb1b2d715e7adb))
(k 0xd56b9fcbb2cc0a27f78a84e71b6949c636c1f15e7a07c57598789fcf550a2c4f86652932458fe2b9ce6badc36ca178b0c7b))
(b 66
(b 226
(b 218
(k 0x1e2d14c8fcdb37c6d9960fef1304e35490e21d766fcf437dea7c848bc4bb6dca4126994389e568f1265b6cf13215af127cd74395e0d754b6d39264952b4a73f8eec30a546cb7719e249a02a1)
(k 0x1bea3bc5514e43327b7ab8d4135c506c67aa663e55739c2edce6fccdc69c899b6d2b4bd2937ca151de375))
(k 0x4f0a17aa7689895b3ceb2a4bb32cb32b52978835b3c59a7650ccccb37d2942dc75d))
(k 0x13b4a516076f53c5435d))))))
(b 164
(b 194
(b 126
(b 132
(k 0x1945b1ac77364a90a3769aa6c9c60f7609bc4f54a2c1f89b2b49e2d9b2358ee99)
(k 0x11f6a9fd592ec2bc2d17071d060e8ba1628ca92d4fedf0fe0b5809a67f45daa5d8a79827f38c6f182ac941a793e4f6fde441d76a797a639c206da7b4c8d6a9b241c28daa7bd3dbf29))
(b 151
(b 192
(k 0x919bd1744d1b56434ee6cb2ed411469e899b7ccf28e99aecf783a276d)
(k 0x97b3cb310132cb32ee5ea0dc54708dcbd01aca9e59a844ce36f726654a4a13ebd2d44deb2a926636a2b7c33daa6f9962da8b17))
(b 121
(k 0x48d1742c6cca4df5642ce8a3d8feaca526583dd15be61a6cd508b3ddce355456fa52bb054b54de939013dcdfb686ac04bd37eb2cf)
(k 0x3ddb2a145cb912b355510b6b330ee23550b46dbe8b8acaec934acd931d4f28cb35085dd1cc34accb3555107b96c3ea0acc6a9eeac9becf2e211d2b10b6c9aa5dc1eb259a853f01))))
(b 190
(b 156
(k 0x89509be0e727aec569dad337d1b51cf73d19e6f9c650833efb4738d768fa642857a688bb7381ecbebb7185da846b38dbeb7)
(k 0x994043fafa9edc55d2dc38d86699365bca41125db8d6e6790138c609fca361e544a5320bb83b8d6e8f9834502f94a3be349325ca91fd6e1bf291fca91c6cf47d32c9))
(b 218
(b 126
(k 0xd51c68fa0ea9264cf37c22c1e1d86f4c8d6a3071ade0ebb)
(b 156
(k 0x1be8b264c7142689967082fb0da64ca247c845b8c6b2646f83a16bb)
(k 0x5b107a2b04d934c3662e518839bda66f845c1cdf5dbc45b936698a934e0e50a261bd1346c915b5464f41325b22eda37a8a54c1d76e3)))
(b 202
(k 0xdf44d273651b0c0c6d4769996509bef117549e0e89a8a97a36e30cb789c631b633b5a66fa8ae9)
(k 0x8f9d28be351338d070bb71a4e2ecd344d1f2a4df51d1774b0c3e52730626959be324bb26c2edc66c9a66aa2e0e34cbb47cdfa296f6d)))))
(b 226
k0
(b 122
k0
(b 190
(b 156
(b 114
(k 0x35d423caf4b939cdf06fb846273952a338cc70bd6b9c673a2426dc6689be738d67b07d224be3586f9c66b4052746ca9107719ceed3d8df3e4e738c38e16739bd32bb)
(b 146
(k 0x3f2cc255412ed66359925f9ec3daca9e966871cc2cd36399926f94e93)
(k 0x14124f1a4e50b6456351d413b4fe097649378d028e2f7dc69fc37d3fbe9daaea84d73d0a13585dc1ca33ace3284d133c2e62e719ce891125dc2efa99)))
(b 146
(k 0x8faec23ebb3e6beb89b49e9763d92f5c50159aa29110ebf)
(k 0xa16755d0bd9eee25fcb42865b3d3c5290891fd422a2e34045f47d292cd6e1953fcb44a5c680adcf660d141013fb3cd7968d65fa52ae894b8cd335442f1a59a52d747d6e6f)))
(b 194
(k 0xa28b68f94547da6d73bc60a361d7591bc6b44c7f65a9ea0b8c0a9a0b4e36859aac9)
(b 202
(k 0x3245d9a66496c1a6c93a63741069decef8d850a7e8a60992db)
(k 0x52cd349cd73e50344d1f25e77a068fa267ce341e2a7659c60efacbc4e931d4538cc98da1634d0b3bcb349cbb354f944c4da1689b8d6f5d))))))))),
(b 121
(b 99
(b 88
(k 0x4ce3ae7384cb49cff1477fa6688be4c30f1658ca3e912708e3195ce6108b16c654f9ce298d64c9128d0548ee1a968bf4c867618d725)
(k 0xdb86b9ce34496cc309fca5124a9fe329ac6e93e448be7b19c19c8a4a8d6408e32552919cde991cc0faed235ce6fa5665837b9ce517d2a0ae9f224e7719ee8b))
(b 107
(k 0x474d11ec7720e04a951f5ce3a9ae71a24e510e4a9c6338ee3e41f60a74b9ce31e53244ab43550e72887275cedb)
(b 127
(k 0x3dd2e959094352a8ea7e2566b21c954eb84a724410d488e2e74e93edb23e71a7e6b876c1d0178a5e1226d12a719daaf21a829da9da3a45a75ce89)
(b 147
(k 0xf927c1f54e4893e6a9d4e3)
(b 151
(k 0x26753a0b9d57056cccda44cfce54ac23a5799aa301)
(b 95
(k 0x194772647b14129e663bb6c3a48724482358de5382dacc7b4c83d9b42e28ed04515996c372fceead0e127541a99a248a029f8219b56689)
(k 0x274f5415393b4d51054e922db03299d32748f9488da5f8f6ad)))))))
(b 112
(b 99
(b 151
(b 113
(k 0x1cd1a5b02f2d9ec8f21c670ec1d52a46886aa7334e4ca78a528b)
(k 0x122af3c439ea64e91618a56275e26508d369166e9fe939ce7121639a7c879e289048994ae38823a842f3d90e22cde132a13750f394b695))
(k 0x4a995be39c6f2549916d0168996e91da5a9ca739c28d0ca4a9f27799676b741cdbe769ee4a9ca70a7c475057684148eed7ca528395a809bed7))
(b 91
(b 114
(k 0x7d2b6a63cb4c7791e3ba550f07b4a8ee1d91ee33b489)
(b 109
(k 0x42df24ab4c3b87657a5a4ab8c0b699489d2338fa72a0ae7)
(k 0x1393550f07fcdd1d7793a398b686899c265a76845bbc7316e0a13a5b3b473116398bea121dea7539c4c9ce3d92a1ec67778e61424b1ec772647325678bd5c689)))
(b 95
(b 151
(k 0x11d9bbd4df43c328e74fd114a4a285ab52b10f328f2424f5809ce89095c3d3f3686542e02449beb7)
(k 0x2dc869fe5b9de2ddbe4c9a244837a247b2645b73ba5091a6195ce44a3e779be3b9fe968d35b9dadd))
(b 127
(k 0x9f0912856a3e82d91c911f49d4f9d4991e2509ba2750f05c3321c268da73a84ca0a13e9ed0d264e34bcdd4f887a2d1b1f52f1b4f289)
(k 0x20542244a1354972748f0ef38ef239a3a5093a9f3ab7c1e2b7184ca268da71832be4245d2369c63bb9d0f5687923c7aa74404f2369be87a447d16a7a9f2878faa13ab4c89)))))
(b 175
(b 101
(b 151
(k 0xa8ae48d1b64a952b74044265299a02a8aae78a7aa5a24df2024f5331c5292ae9982da267e78d1d1a22553548ae4cdbe7513d9388d1ec8f11c8715df2379292453d7890d4ad533e53d1be669b)
(k 0xf121c8d3dc952569f8c222475548ae8096e7c8da11e89274871ec615c92ad535c474954d9c26a96e7ba1adf07b788e61e2a14cc874f529449ae859c24e8ef6d9be4a9eecb))
(b 91
(b 102
(k 0x44b54bb912439361c895bd4ff0e4e2e347c36c752dc6b22f46256654dbc4d706ba9b1e7691230c71226569f9cee90f94c9fe99986969cb09)
(b 114
(k 0x16a9b264225c2ad1c4a90674cb6c8b3b495)
(b 74
(k 0x53c9713d23d2d04a6ccf2543a481338da488b6ad05b378f6399864599e48abc459be4899e30d1d4b53d2da1a9d)
(b 109
(k 0x3b2bc4b30c771f23b8de7aa0a869d243a6433a3c19e5a7a97e2d89fbc509435b67b)
(k 0x13d23ca933c1cd5e678ce3b9225a92e08ec313d7aa3a82a5a5b4e91e750b643836ea29496d3a3391e067c0a66494ca24195164e8de0ce991edb67691e0bc415c2c32648f33d0e9b)))))
(b 126
(k 0x32a649d1d4568f65b91e952d421d6a709be21ee339d1e35932679ae9b27e6f89b42ce711e89275c6809caa9)
(b 141
(k 0xa15b9f46d43c1f5e2cb2b4e337c3c59b509c23287d264ff43c2b46a50a1e657ca029b)
(b 151
(b 71
(k 0x6d15e36a54ad39c4e8f64a8e68491e43ae4df33c11675a99ca4896ea90c2959e2349ca488a9b9d4949cf126678cace5509114bd294ce1e1e28b30cdf5454742c85986a9ccd6a9b)
(b 76
(k 0x9299448dab92bc44a6c2529d95a02951b67a96e72a02a9)
(k 0xe29928475274b52523892293854cf73d1d53330c9d5a9f29b09112d3188a890ed4211275459322253d4393aa91539e88ea85454352d1caa9cf682a88892e471186449d6561eb5142e0295)))
(k 0x225aa4e8ea43ae4af20a5b9b643aa4cb08eb3cd68790e6da6c2657235a1e45912438789a6ad549274052a0ed68a6c9910f5c9a2789a6ad2bc33cf645a1c225a66f8d64da84cae9))))))
(b 85
(b 135
(b 193
(k 0x3e4952d48d354c749cd70995c8faf1)
(k 0x1cf4b49d1f0049bd324394216ef951c8d49ee6142ad2de9f490dd6d9e274c3443dae67a0a468893763eed054b6df21b71152d1f3bced6e9ea52c56cccb574889b6d0d474f52dde353))
(b 159
(k 0x37d1d1e2689ce5098ee93b5134243ddaa6fb247fa12889cedd068cccf1359365b9ca569b676835c24994b48b475aa8d)
(k 0x12ae50ca689ba5495a648e94ab9c789364a96e136f153e6e73b7cd70f123536728e52dc7d1d4df07b6d95a4398e5087b2849d76a6dae6a9cef9)))
(b 76
(b 193
(b 99
(k 0x25e8d55c0d68d7892adf31d0f39527404d11feef00ca34457890e4f92a7ba5a6db2cd709f469fe4490d78a4e3c61ee3)
(b 115
(k 0x13ae1254791c4e331c1c5324ebc4729c69f12a4e93e430d343e52b897e779be1bef182ccc2de1274a1a8ec044ea0a7f95e4fa5acf038de28927c954e95a438f65b8572b4951ad3291)
(k 0x4e9e248b7cad43c7d40436cea5b92a568da4889d36cb72b51ad327c1b53a474db42d0f4b4ff4344a612b7469bee30e97aa0a3e9b61b68d414f74053e4886d8d68d254415e28927d3acb)))
(b 202
(k 0x2aa9b2b423d5a87adc9d4749d9c627ef1949be1edd2f50ef78878e05f239d452bd391ae7e7fa5a72c143c4e735a723c60a69a1e21f295b871dd55d254e76da5b0d)
(b 211
(k 0x1550dda9a52a2869ced5538cddae94796c24252ad5ba1e969c6aa98667bfc395f26f9ce789a70506b859ce4e60a948f95b9055e53b4a4f711ae743db70d)
(b 99
(k 0x2fce90cf82a5a870d193a02954a43e652739de82a3adb3dc2a30d489e272a1ee3)
(b 107
(k 0xff30d2d414699aa4a90171a250d0896a894c250d719a2b70614353243a4a679ea618f68ea0adb)
(b 95
(k 0x7380acaaf1d27b2748f27c2bdeb2930c15d32db)
(b 101
(k 0x3c5013bc7cb7c36dc2779becb394224b74051a21a892dd0147572949bee3)
(k 0x1292bccb469c62a9de4889119cd51f48715d4a6124a61a30a3a82b6ce95ca641d5c63c86d1d478b2d1236c533fd0d414c323d1a9d21e778439f48939d0f69846b9cf131d96a7))))))))
(b 58
(b 193
(b 151
(k 0x27a5b2bdeb0f12a7a899d052f3d4f14b501449f26dc74b708d5093e6795f11)
(k 0x78a227f91696a34a3a4e20ae17c8f177ae43a5424b8ee4793adf35c5c9ba8e87d6ba02116479d48fa028974905444f12bd2d20a8d9f296c751ad3))
(b 202
(b 158
(k 0x475de8d49ce52a4b93e4d743c43d124e9d26e9ead3067285125691ee3)
(k 0x143111f273a0a7f97e2be3a1bef17a83bbd53342ce73fdc753074b45de879be5f9ea06744c45c73f1f20db88a34b92a5c6a3a4e8f9de829cee5))
(k 0x43c4fcc3aa83399e992849530ce7ae8e396c446d95a729165b9da96c14dd0a91f48d568ea4aa0a969164ebfc275da729c20e34c99c73a3c471dd5a265b71d)))
(b 193
(b 99
(k 0x99bbcd743cdf11a78be4aba228591aa790b9388d11d999327f9c4957c8999735f54d234bd29788446be80aae7bcccf137d274bd6a2cb0d444ff30cf54b61ee3)
(b 91
(k 0x97be4f13547ab7cd7395010f96db4c1e28b21e3a88bbc719de939c287b3c34db6709be1eae337ce2969de45abc36cb7719a62cb2f42d0555d3b7ca5b09)
(b 115
(k 0xca2d8e2572547325c79069bc4f27c932648e63292a9d0654c848d2d3e67a3c718f238cca38d3e87)
(k 0xf1202369c25b86b9dc652bcdf3ab4cef0df3a844a1e7ba12a123c572642babc8771a549f0893754243cdf404ca78895384893c4f26b93ecb))))
(b 151
(k 0x2a71d43d3b42ccf36c3d82bbb63a15dea5f833c34f535abce51123a95e2b82f4345b4748f11c573d51625b1115d1d36cf54390f3fcf54a5271ce979b70d48d0b0abcce3a85d4cf69b)
(b 127
(k 0x1051e46b36cf511397a4eed1ce97839ddb334bc9b36eaf1d1da789eb0f)
(k 0x9543cdf043ae5c2739521d4db39ce52dd1a0e2e53c4c739c954dbe48e91a6f9525cbbc76a3a8691d285ba43dae10e6954cf51dd1ad3))))))))))⟩,
⟨(b 112
(b 104
(k 0x37a64531ec10cde8886629a823da529b0a6a129c0b5719a278a6cbb34dfe7304d87d5e4caba1ae73a64f12be226ea5a5b)
(b 194
(k 0x5452947c36542739a6ad404d733c7b9225399e0e3b8a52ed39d163bc8b1ec73365428937c1ae470cc4f458863d8b6399a6bd1fe0f82d5be7bbfce63799e3bcf7284cf37d29458f72d9ba9b)
(b 204
(b 170
(k 0xeebb284ad224bd2a4176e37ca5239a6c5d97adf)
(b 176
(k 0x50d1cd517c570f67786e9a77b634a1365365ebe4555d21d29b3daba5089931dde6a97b1f)
(k 0xd34cba426dba55ce93bcad15ccf1dcbdc6873ba58d374bd30ed2132ad22ce9284730e94590e398be9baebe43a5814cab67797a6eb3244a5261a7a1d256be4ef56d29aec6c5a55d2653727)))
(b 214
(b 54
(k 0xe933cd323e73932bb37c1f2d75697a948bd6fa4473a3e6fa9c48869a8ae330d162f830c8e2bad217ba4f64e90e0c18895c871e53219942457749edba9b)
(k 0x132cf3a4a71096e8964ca84a2a123424f04f4d91237ba51faea2c4883fd51079ba9b664f61989626d9e4e838dfea291278a6ce6538e747cdf2f41fedf719f284a8aa8a6d1657))
(b 102
k0
(b 224
(b 64
(k 0x34c45976979b4cb29c1ed9e4594e7d09934d5a4594ee7116df1c64f9821827d1c49e398a62f95e305710ed329fe4cba4f1459ba67816adf88ae26783c609ae139a269996e93d93a9b)
(k 0x22292a44e937c07d126ba2c730ad88a9c1943fae8e629899438be4e8f69b))
(k 0xf6ad1e41cebb5699e912f4df1cca7196778de5e9826ba2c71982328e6618de6e93a304f13bcff05a8adc668995161bf11145219f27fba4dd33cf69b)))))))
(b 102
(b 103
(b 84
(k 0xdf3848d364d52249d38c275e2719be79404195368f9be80847cca8b48d019b876b2d014483892d3ad7)
(k 0x8922cc32747b1dc35c9e2993a0f6449948b30c224963d9868d2fd047909e3d8890bc8d2f8ee6ecb44487e3b93a1d24f32871a750137cf20c77493c9d3545f30c892f51a6b))
(b 175
(b 91
(k 0x7d77b54cb26c9140ce537ce1364d725a2f8ad3f94a359c2bd24e05e65264ff2b4e1226823b65a354f9384f1224d6bb)
(b 101
(k 0x23f2732d5b1526c932448ee3fd631cc8930cd117d041d4be458ee3d94737d0f2d0877f8b6a5)
(k 0x44af4bb0e2529129b17d2d054d05766e9ca809be6c9c26889b6b9967896c698b52b42d4f94da02bb40dc66c9be709960ea2f2f4ad32c659fdd209b7f8bc7f2f45f4b5ae65)))
(b 85
(k 0x1794a3fb5c2de9b4f94e7296a8d976ef3849513e6bace8f99e3bb641da4f4b4770d8771d45b26c5e2346d274773581cdf2dd2354ad306b74a8270a5a528fe6b93edf)
(b 193
(b 40
(k 0x112cb1ae719b25e9b41977b6ea9e7493e719f4df0bd6b83e49f412945f4f8f23592e9b0be3d8e63b4f93fcbda086cb94bd96911528365365e97ccb0c74d9a65ebe4d68d)
(b 58
(k 0x44b2c652f45697a448d63f9b456912358fe5e9f44497a059f2568699764f17cd61febd3fa34df)
(k 0x69a94ef364cb1fc4f9de71a9e859f27d4052d1e274b7c3e6deaa90b9692e42cf9528fe4ea6c5bcf92f68237e5a52880aecbd358fe8d)))
(k 0x4693e6baf4bb384ad1ec4b5ae5696a7f0d33bce376b1a1c6ed32cc33f85b5287d4bc78b7c5da34d935835e8235bb4973d)))))
(b 132
(b 84
(b 121
(k 0xa7709cebd32cf138c9910944aa4df0df7c9c6969cea3)
(k 0xaf2d4a90bd32dda969324b1944d9924892e2d8912b51b070b92f5d26488d6c9aa810e5244ad5c95e4c9b2658f12e4d12f4d95382da24d130c2b2651f1b5526f1c66a9ce659c26c932a3))
(b 98
(k 0x9b0f9569367191273d543a50f410df2d06f26da665839d1ae138c89205760dee93655a1cea7609ac3c4b64e8dedb)
(b 90
(b 144
(k 0x1226ab042bbc49f394f938cd9)
(b 89
(k 0x5e3bbb47905c6a8f25f1ac57486969dabe8d66f0c1739a66c9aa06da3a7d3d2bd2d718d657)
(k 0x8d304df34cd1074aedc635da52d12d3790ea0aa47185db046f35bc4d90b495c5f7689f6c8de2044f0bc9d1bd5235af477)))
(b 88
(k 0x44857415a4db5752d30c15cdb34dda618899696c6095a5c97e2354e3a4654d9b26b)
(k 0x1222fb6cbf09f1ca0e328964094657096a9ca31b5122fa749ad2d4d9522d9bc152ed37986158f12444b5a67398289384bd2d9361768d245690de46982891dc5d93648bc4d69d)))))
(b 122
(b 84
(k 0x7ca7a37922409b6a92d4ad2e4df0a937d02379726597a8084697c0514ab9e16af49582a741c5aa7a6b868ba4f138cd78383e552d71448d40885a06e732c4337c5f4b51f3e48d225829b)
(b 90
(k 0x6551aec6b29c2f8ae748de893041d2d73c946279c635af48893a2fa52358ae1beb5194a316cd72785057660b8cd134c27ab5719a26997a3595cd774a6c35d22db)
(k 0x4acece903e95dd26da6497234a31dc9d4a4df0865793aa705b6d84cb6caf279469685623886358de4ea4413c7b7481824a90c81504aee95553294a5a6d93a0b7112126fd052d15cdb4f50e9b)))
(b 82
(b 84
(b 99
(k 0x2d5830b47cd13c4c739cd93846b9821697494d453fd6a96b7c6b8f13787a2d8a27181a839822251acb0f22050728dae719821478d3b64a2bcc72f51af9)
(k 0xcb023abd2d3b59684aa437d460f93784aa0a9e40a02d754a4495294b92d4469be91922216f932cdf3c8b5809b6bf077d0546859be6c97a10b96c253d3b4df54a52c9))
(b 120
(k 0x2d29b254b928cae4ce343055a518f22d24f09cc121c5f15c470ac6f4d9ad5536ca94b46088e378b63ca02a5)
(b 99
(b 60
(b 147
(k 0x81e34ff15e7c9ff6946d3d5152d)
(k 0x8faaaa095ea91ad2d1823fd033c5c68f9c208d48cf551739ba80aec178af304992b8de518d63b4ffa09b6cb0af374ae92a7a9481837babe34ffa098d4a551375b6f9))
(k 0x76a1c1e2df544434f45b2b839b7cf952a8235c446f0c6aaa8b1784f9da8b2b821699c6aaa8faa26595c6f218d6e923e369968589248916a88e68bb6c5043610c7316d4aaa8d729))
(b 117
(b 104
(k 0xc12188e6d37c730e38398238cc14a9be5b4a46f)
(b 144
(k 0x5796d3b4a49937551)
(k 0x4f95b8d83933411cc8128c22e824c89e2445b569462f054a250e18232a655a3794643073a655a5792e519ac3e46dc6a222d9ee6fae22bc9928c9f27826522ad2248b28dd257)))
(k 0x37c870ed36d966496a224db3e4df518ed36cd3225454b4c95495e8b035df2949bf41278b6648de21ccb3550b545292184f358df5053d684cb445513a50b2b876b54cb21c578aef94a46f6da44a5)))))
(b 192
(b 84
(k 0x1826abe50b05abfd3645992df394db0ed3c53645a5a6db2c36d7e02b3e9bcc1494b52053672859dae9b22cf1394db53992a9)
(b 104
(k 0x1fe54a741711c4f264789826a8789e4c95d9ac26cb66a8863997e6f9513fd766f)
(k 0x45d74e95140be9f0ad163b84e2395e0b6ed1ac26cbb21bfcd33253b4109b1adfe2d95e1c6bb25c172a4ed32d164ccb40d32dbb53a3581975d0bbb5163995edb)))
(b 202
(b 74
(k 0x1829b1fc8d1b51f324245dad53a4bf03fa6ca6b48ee6c87f5a5e2df0789fd4e4e84d9fd466d95ecb0a0a74a52d97e07d0f97ea521c891dc9d1f9d245876994893a48b274295daf12bc56bb)
(b 90
(k 0xe776a256926caf1aa0af6b95d69658e2548127f07395ca912c4776d041aaed2b9e27c95edb)
(b 84
(k 0x26ca32a4152c919654b5ce57692caf0cba095e529b6112ed2bcdb5497e5b)
(k 0x35c916d87e648de058569d065afdb65d8bb054b9ccb769226eb6ca737cb657a1c1bc1c6c6d050e37aecdf2d95e5fa9477))))
(b 84
(k 0x28d825142c890da8387cabd8277946a9051ba56a40922708a36b92e39c6d2bd82df1524592260932d506f4d94e4c8962646b5182dc344b1ad820d6a33045b2fc6f41cdb29916cb)
(k 0x16c6f2243e46b6da74bf1dc1d2b493cbf554d61c66fc2c9732cd52ba5a3e5b69904d9aca9356224ec991ccdf2563796d761ad7ea50df5a4d52b9b68b))))))))),
(b 101
(b 186
(b 147
(k 0x1031423d916ff544459423dcb4143533bcd922cf796854f42a4cb53b4cd311365da9329505fe7351428b177ac2c9915340d764599e9d0757a9421728f21ccb15d360f6952857ac3)
(b 143
(k 0x872cca51dc711b4db2647b23c8b056ace5207b7babd1165a6c9708f29d72808da4c88b9ec994d97e7b8bd1b516cf)
(b 159
(b 127
(k 0x17333525092f49b45c99aa28b936a4bc423ea74490e478f6488ae5f97a2df334bd474dbb4db)
(k 0x10b1768591e59840d8d0b50b1cc308bb0d334d91e51cb30694d9024a8fa36c7c7550a16d111a0c28d1f567525763c8da07d5263ea9255428b946d5))
(k 0x7550a2ed549cbb31ce512270976639076aae4a31427b880cb53b445037298653af4509173dc3c9767bcbd0749dc2809a22ec47cf29da465da0e89384c7a3e91a02619a2a9a6de2cb))))
(b 176
(b 159
(k 0x6db2cbb27e3d876b6adcaf264b333ca2aaab2a92c326656ab2196a147ccfaa9ee565aa2847b355532fccf364e5a3bfc594f75e9aa03db2d42cf5645651ebfa3a632d)
(k 0xbd729767b9c3070db2e5a270896bacf75e9865d85665b072e4c3255aa51c0436dd60284c3474497aeb8093682a5e3ad017bb2c3963e858729ee792b49b36d9ed9))
(b 171
(b 194
(b 102
(k 0xbd3bb84a93bce52245457eabcc4c70a3b7dea5e996689de759cb4501d5eaa96a98e68875b951f37d7a3d4932259759)
(k 0xe537c1b2bf678f66f9768730ceb0abb7cc7a39b2950abaedea5fb542b2476fa3e0f6bd3559e619d6f7))
(k 0x139b2cc55916c7b6348b2dc36cd5496a29c95e3d9876d5d45d5d61ab395954937de30d0d1225427b9766d8d5284e113c9b4e4873dcdb4c91f3d4d137d1b3dd273acd95b8eb3c4df354f736d8745))
(b 161
(b 147
(k 0x1ec8ecb30cb54e4b91ded5364a3)
(b 159
(k 0xcf2a4c719e5693150a7a47966769b6d12ec225164c9863d847cf3555155926e5622c9b45c7b4ec5b76b2c3fccb5096e489465d9052fcdb2451ad5)
(k 0x11f79c5d36d114e4db64a331cd52ec47d4224c3c8f3509da4aced8ba254e2be83a257623ea13b5531e44f622959db174d9aacb)))
(k 0xa3c459654a9cd54bcc7384a3244f7394bb127949a29991a5c84f5da509b71b51596ef03fd72cf3c90b5b9b645b643de365da5a819b25ca725b9aadf)))))
(b 161
(b 81
(b 135
(b 186
(k 0x12769cef4bd330a8b3e1e97ced011597799e9ea7680a5f0545c446565195981a76df0b34364e87a6295a92a9a2e6f92e5265f29)
(b 192
(b 226
(k 0x4ed2b5dd2752413351b2cbc28daa95a3679d3d0d173a2a767d9e681a1b0f)
(k 0x12e98d4d810a7dce8a97ab279e3476a9e37a6229f2b3b68aff29e97a4e7d9be98a068b9e6303531bcbb4ed0387cf493a1ea8a9295aab0d))
(b 201
(k 0x5ca44bb6da1f3d2cc2a51a5cccc5cae646a5e54a2eeb21e5da229cb7c405764ba1e79893274974f5727f886a2552cf)
(b 183
(k 0x384d530cdf44488cc4eb40d49)
(b 174
(k 0x4bc4bdaa1bf819e9863550d30eca6f14595a4ea1a5e9905de3f0644aee81a222e54f779e63b65f33)
(k 0x224a33ed454cc4f4b71140c1fe9ec6d3197a029129280ae6ab9de16d31889e681a842ee5e88a629ca06df))))))
(b 127
(b 105
(k 0x1de9b43d0137d1f08b8e8d62f9fe8691ca32ec26e3a459cc1fca151929285de9d2220be4b1bd1d3f93651b0c2ef23799b24da3a4fd3b285de8789da0b518093d54d232650d3fceb4762e89)
(k 0x2765fa3b0137c2292e518b254a8448e3e68a52449c205744ae42267ae148c598b9be9b1728f84ec6dbe9da4e87a02bb))
(b 143
(k 0x7144a3a779a2b923e0af3b3bd0526d9e5f8f68bab48d972a925ca3)
(k 0x4bd1a3ea3e61a66ab9e6808713bc8f2451747cbf2dc4a5debb5c9d6d10a1549465b99e8fa2e2ba02177015c92ed516a4d8ea09b8ead4d50ab936569faed1b7780e32b475769d354b926d46df))))
(b 76
(b 117
(b 174
(k 0x565a643c74df39cef172ad186db0895c91a5695e123273bd5224546d5)
(k 0x17f1d4acdb43d0728cfb10f36d2b6994665cecef0d349d7265ca4474d64397e7da527787528daadf1be959654ed9e1a73b6d91d5f869c34db1de69cae533121e7d90e6d8b6c3e525f95b1b))
(b 99
(k 0x2253347c7b384d91c4ad23c3bd5a6da3a549ce879c21126d924912a47169b3c23aa33bcd6df31c4749e7798e2f9fe4c8f65190e22f1d4a4ed3bd2321d12cb)
(b 105
(k 0x1b71f30cef22d012cca9384c737c5c824dbc873ad9e549de6f94614644b6cdf2a44143d8659b4c22d123f93a17c7f28c1057280a1e89234d6224ff4750ecb)
(k 0x16ea933c8b40451b7c2a4b74498e469721036a9528924ca52348131c056696a8e26598e549bea33f8e6d30f6779aa73a9280a06639be2a4df061c15a6d52b51b404e131d4691))))
(b 117
(b 174
(k 0x12c285326326c23aa1619cc7709b50a2cb70cb3bd0798a12699be27b0d4e5518e9ac36d3a5090e59a722073d515395463a5b)
(b 196
(k 0x9fcf4bf4047394683cecdf13f779a686a0e659bf1115f77a3e9fa1e93a0e41e1b29047a8a1a9e9daadab22af2f41ea71d)
(k 0x26695c450149cbf27aa9a56436668fc7436e4e8fa0e87ca40927d39da73b11d2fd014ed96739be21c892bccf424b769a5c54e52afa5e6f8879db3d3feb28097e10fa9cf52b3b50d2da131b)))
(b 135
(b 186
(k 0xa8a53314ccdf35450a52599aa67c140d691578be9d91297)
(k 0x75a7a67a1c65a663892e47bb4b330c1c59e7592e2442fa9ca3619325bb6c14e59524a22f8f64ba0630ccb4e5121c50951a842a4a140e0a98aa63992ed5))
(b 99
(k 0x20e6cae47784ae62ef4751767882bbc713650161b44971174894edf28cb331c146c78b94e6f9decb)
(k 0x3fb2ca336c913452f354659ab0108ea852b3654e6896a48827f3188a84bf6abbc22d4e3d9426a946df))))))
(b 176
(b 159
(b 186
(k 0x7fa3ab285d24e540c2cdca6194333)
(b 194
(k 0x39602bd555593546781a38dd09fd65395425d91e59a76ac8c8b5565604cf564d95fd1d31)
(k 0x143454ccb31459fa9228f336aeaa67b0cdb0619fe824897e82854a2c892f4e534499509ab6d2821434133d1f32eaa28355565aa2aad54fcd93968eff)))
(b 153
(b 132
(k 0x224266bd9d9b257c74995944cda65c9b20d68910f449fea122c915ecb4bb)
(k 0x16e973f9224d9ecff474db2fcbb082c7d6e41576b297e8f17a459feb304cd2dacc7da693a0e15975a1eb2cb56d475335e9fea1))
(b 157
(k 0x2931f51d3f0bba397a17aff40d654b50d69ceca4986b6851cff834ec20f4950d65659697e25b834ed750ff652f61b01)
(k 0x42c3da76b29661596ac04bf4ed432d30c564d5a99b29dc744bda65dab66793b1499dc756d4b63e08eb3cd6509aad12b46aa9286aed03a394934d3b2ed652dcc336616e7))))
(b 186
(b 194
(k 0xb515995aa70b355311c2a2b029ca931f0a168a928b9be6c98f47145739b2a4aa672a2e19e97d24a79676745f2b51)
(k 0x1a367a3ab2f50c3a485dd9d0d526a327173959de49d2b739c2879cb454c4136bb444e53656373a3f39))
(b 194
(b 102
(k 0xa955cd543c689d672d1ca49ca472f73131c225a2a39761072daa5aa9584b4c4d56385eb961f59196859c287895af5d66f844b2ce531e8e0eabb3bca51fdab45)
(k 0x42cdf3aca9a8a5daca639be7593b37cc7366b32b053b3ca96896a6f8df39d761ed8f4703dbacb33791e2b2cf2edca6197f0f1225d86f23ccf54d7ed5))
(b 206
(k 0x9b20e72a84db04f5d90e4797e0c68f13d426d8f6991ce479d66f9661cf0b47d426cadc6a8fe4894e4d8f28784bd24a32bc996d877b4489384bb35542c3)
(k 0x1393791f81494b743d755646aa4e9c9c27aa3687db4525cea895187873e55315e48f33e730d)))))))⟩⟩,
⟨⟨(b 190
(b 144
(b 82
(k 0x8d14d9d06ba85f694a474d4e5595b46bb0c9f2b2b0ae32d3741467fa69ba9cada5bb22244c92549727cb7b2ab26784b4ff6121c9f5098701)
(b 122
(k 0x53c7d111a65897265a2417a896b99658a849f2ec2a60216544a2301588d35da1ca3)
(b 146
(k 0x9c8ce0daa72741b54e4498e872dc0d6a32a4b11f856299fecb01)
(k 0x17d2953c72a7e99a9693abe87d952313a338101588fcff65358e61d81fef30117c5957180a72ac880beef26b27c8750cb40cf015854237a52b7))))
(b 114
(b 179
(k 0x2434d23d713e53507bb08f928cde58d94669627cca4a1246172cd7494233837a647f7cde48f92e68962b3)
(b 102
(k 0x8fb4ca339c1456635563373346b99a68c8c59859622bc89d498099b2d)
(k 0x13e7b2cc918f2a59c29b82c52ed32f458b44cd246809f2b935cac47e5a7c99a918d33e5474b5235c966ad1525c99a968fb48d652ccf658844ac4a92e5233351ed5)))
(b 194
(b 119
(b 102
(k 0x48c27274e540cd3444224fe3388918c5f0899fb451f25cb8a3e4b836652590f2446693a4b9952108932a6690a34d61122f88e329fcd719c9f2ccf701)
(k 0x3fb3cb10d33dab50f1793393a4788f588ad194a720269c8453c3cfe6b))
(k 0x679fc67dc51156435e864ba842664e81a0e9185cd1c7f244c933cd534c9c96667ac4345625d8f64f946a180b843360691a8e8381fda658942fb8fa1ead))
(b 94
(k 0x21ebf2874a0cd5ea84ad19cc935d343faba6797ed8a641936587a5270a06dd)
(k 0xa1264dd21c7b067576ca478f650b842e5f28f8448f6c33757a0d7652b51f1ecc387847d4287d345caba99202dd40dc27f)))))
(b 208
(b 114
(b 102
(b 84
(k 0x112d30da40ac4574c624a5a15479404e55aa16cd0a94dcbd809623c9f233646d7)
(k 0x23e6896c8098c2fcc64725c6b1124f8f26b8851e45e99a4294686224bf35c932f63e10acd1ec7d24cd71e4d32c4a9688d32c52e5f))
(b 112
(k 0x11d1a951e4b12f49735cd108b6b9a23d9def7057589263d8ded5)
(b 82
(k 0xd74d0ad25c951acff2d0fea2ae3650ae91a5a3fd2d2a474a5cbe1aa35d34f70d7234ac0bd5a2b8be4b869a5c9523cb4ff8d)
(k 0x19a6b24c4c9bcbf3544717c48daa569c2162d577828dded52a4973e6ca7f))))
(b 194
(b 159
(b 102
(k 0x2f4b127ccd11fa39ba589a26693f7121c3563e51da2a1aba1b55d2f4c72f866d1d0f411aa5e9ca56916659524048b58a4634418d6a85d1d716698e7f)
(k 0x48e8ec9569fc9f22c912ec162896a95ac33dc3695a7b9aa58acc0f34da397a345ee1a26d28daacf))
(b 119
(b 102
(k 0x11231c045b22c53e02598c618d1691a747b1019f88087cca358f65f2161947b0c795844a5dca8d80a2e7ba4627268c04e548d9a7f)
(k 0x324b109c9059e7f92253a544e4ff3fab46b966688405134367af2f7))
(k 0x2c4d31aa3d8354fe9728d07678a19a2b128d425cc0523166679fe7b94228ed3334ff41cf748cfead)))
(b 159
(b 204
(b 102
(k 0x1fe42d121d1b49cbd18db9a225ea8e8dbfd1f07959d0e9ba4e2f85bec72151d1749d01a1823c851748da21ae3f5d)
(k 0x8dc7cf661966ad3443d966f70c6c7e9a7f966b38c31eda2d501e55a4f9ee9a1fd8687))
(b 94
(k 0x2847b19e5097e6b2643754243a3e569aa59d753512146d113452750992ff)
(k 0xa299e3d8202d590a466b4de9a9a95223eb12b4a96198e47d474fd7146d114d5fe3dca122c47e8ab2a8e68a6a56b0c2235d50a6aff1ef227f)))
(b 149
(k 0x1fc34e5680a8f5d2e47b07f5692a50890a2f734dc29c9a518f29349cd64c82c563909acb32b5712e499a0d345993ac89265c90e5f8f6dd)
(k 0x8899ea0d7433cb949a834d374c30653fd423599e3d861d754d4d43e68eff3f93f55c67c85332a54530e460b13f93a56b0c7b0ff3dbdc346021124597c9d1ac471feba22ca19a27f445fe8fa8682bd)))))
(b 194
(b 159
(b 119
(k 0x21ee516eb90a14fb44f710f509624f9ca53850a7c9d2a4912c4a76dd0c284ad8594f1f)
(b 75
(k 0x1a2db24694b54116876dcdcf743c31d42729a63947b45d3f1635348dab1f)
(b 64
(k 0x4fb34ad2e51f2869fa02ae8a0ac63ed5162a6c3c1f8ce3d85c9ed3edb)
(k 0x569fcc919c8f22cb72ecf707f4387e618cedb14347d1a7293e6883fb559a63a84142cd2e51f4fd1227c673354d19a8fca64234ccd2f6d52cd520bea127c8722cb363d750f))))
(b 119
(b 102
(b 187
(k 0xff34d292c51748c25c893d94e7fa5701)
(k 0x2832b40c406564f962972a4dd17c336066d9ba4fa465882f98cb325ccd274a321695a341ca8d3396554d4d3f8be3f80d0c919a672825cfecd16c5127c8d17c4ee0e9591a890896b93e469ee02d1))
(k 0x3fa828188b2447f19d652cc7b80a2f2b1014b92a539af0f13948cfe3dab419cd64e901459523989122d033d96e61b6c11eb168844aa4dd304cd27c4fd4654b24b129e86f7))
(b 144
(k 0xe708946b4d3331c9710f58a425187b73a569fa2ef72e408b51aca7f27cce579324e8e6c68c72e4cb2548b1226b916a920e9f2dcf658865904a31629719668a3e3c8d5469b49f112549a23db5d4301)
(b 109
(k 0x8390ed343cb14dcf745ce70b1879ce69a5c3960e8bae419d2940da64294e5dae258a8272a2f1f)
(b 114
(k 0x95122588fe33c04b345c4b8ce6b96259a2f0f5c52923e66a1e83a061628f27c952e47f80b5463a866b99a5d8478f6a968bdc11fb1ac4e728cbe6691a3348d3386b97c6319c8d598fea1)
(k 0x9cb4d171aa58a1e5d84bac4a35746d1fd0750c052b))))))
(b 144
(b 210
(b 187
(b 167
(k 0x10ea1254971e4a327490a66789acc70576b8de3f8ce99099649a65d83c8fea934c591ac7d2f5ae7b)
(k 0x52cfefb40d3f2ece51caef206a598e9f9ba29753779ca491c25ea1e29cd5254c777d3c779e323))
(k 0x252f945d3343c0f7215cbbd0349c4ce2e819ce80a1e1dea9265414ed032350f9383f4ecbd34ccb0f2ef13f7caee474304bd4df281a2e147733be4737))
(k 0x95a8d1fb69df650e745de2919ee8788bd0dde3be3ec311648d3947c3be8643a4e8fc85416194220eb9345734fcef054b5cd32ecc72b5f27796e4497b1f94d747b))
(b 114
(b 210
(k 0x43cef3345e850b34a9779a64ba02469723bd3f45d2187d0c28a067799a87cdc1aa5315cfe051a2bbc4b9aa4f8574ae345692a6b3d84fb5523505371df0f478ce598672c69b97d2343c8f1fd431f)
(b 206
(k 0x879df215e48f2845f19cb35047b88612e5c9a38d284e93dc8d650d338676919768782e5467b19cd12859b2b0d5b28ce4a821a550f47a560d577a46879d2a0a578d3d8492fc675048f2cd431f)
(k 0x1079188fa3d219babea5a572926e80a5741066c051e1ff3b335423563e90866c7d0750447da666cdce12e43366e6a92a5cbbe535d43d65)))
(b 204
(b 119
(k 0x4ea527f1628f19cb317c25e8a8b594255a67b0ff479868f8ce458f6b29ac47e9ab28f67f8fea1)
(k 0xa6d9d0f0e587c7d035944ed1f43e9a28cf955cbbaea06e10f610f432e4d128a99a1e63c7e9aa3894d4d0f49dfe15250a2f4330d134a4b914744c7ebaef))
(b 84
(b 244
(k 0x1de434e4ff13f485de958c33bd654fe468bd14e1)
(k 0x3bd8552d210539a2439495f5d30c1ee468fa1e4fd17485de70d15651479485cab443d7a6a9ef4391877c8ce12b50f9b8b1b84d50b16a9c268a8e5e98eef13f919ca64c3e3f4d))
(k 0x38521)))))))),
(b 196
(b 170
(b 153
(b 117
(k 0x32a849ea66b6836cf68288a6cbf4a411f4f838de848504d68f5f966ad)
(k 0x5fab4b3285290a96b96a61a244da7a142936a8b8cad598597f2d212b181456aa126e66899a25fb3426cb12867a6a82dd63332b4a159a5311))
(b 141
(k 0x19cda8b23c912c49d0e92e9be7ca7a85a5283a6c8f821cd4ed5da2296ab41bd769ea0eab8584ba95ca5358fa5a88adc27acb9da16889f29485bca5352fcdf2850b4ae3e93)
(k 0x89659be7c9468fb1cb126c32d264d96e5f92297a02d113b89a56d542c23df24cd3696a1611ed144d0b4256ebb)))
(b 158
(b 114
(k 0x1f2bb47c26df259a3f11044b5cf98f99a5d94729)
(k 0x222d733d1f08faaa3a07b6bbe4f328e82ad0a14a4d63da0e2da22b6a7a45899b951b3c63a9b0f9a69a66b8b688916b68d72867a67a4c26da999a0ea897672ab6b2af256a7a8f9e72d))
(b 156
(k 0x534b516ed75b4c344cc7404bb41c1771d4855a4d8bb444bd06f90a22ad2dc936ba56f9)
(b 180
(b 167
(k 0x37522e51e285aec5549359a7a5eb5cd531c175225da169294258a7ab712627b0b2c49b24c4ca7ad7bd81af694cacd653753d2b946ad)
(k 0xd74cc266126e86b9e89b1cb0916cb52c53d5ba2e6fa3af10d78f896acd258599e15b0b1265ba5ad10f6d731e7af3))
(k 0x24c1acaf3cada23f230bb61adb29aab223350b2fd1f17695aaa8ba9b295bbc5410bb61a4a176e50bb61c8eaa07b91ab4d750448ce5669ae5198e93a683db953509959946bb4ad6ef9)))))
(b 202
(b 168
(b 76
(b 141
(k 0x8f2c40f68b96aa5032ec224b63da9456912ac92654916af)
(k 0x136569227ca3c26da25fa2ea92bc8939c850894db2cdf0a5648fe3d9525796206d96add1e4592d2c4a92bd7e65b54999ce16e8f4ad36579965f89139c958f6bf2bd4abb))
(b 64
(b 126
(k 0x9747c2c851ec28cfa5b8ad528ee4591e4b962d508f358f63b916bb)
(k 0x8b24c819769b2946354a769f2659865b06fa2cbd5a94a5199a6395a5b91e23ca51ec8b6a9960b145a6ca55dd14568859ce47a957658912728fe5e9266598edd))
(b 52
(b 94
(k 0x50cb4332dcbf05fc8c9b5665a5b28d110d5969fec90d347a2edd)
(k 0x5b968f62f23c4b6b26e8ee5f9ac096358b63dcb6f29cac288adc2d816e5b6d4d91e5f96e888ad6e9467f05db9cbf26cd63249b53d3396a2e889ae26cb53542a65ad737cbf2d85db74f6a5))
(b 84
k0
(b 220
(k 0x5b2bcbb324b709cbf033324d631a94dd05db24d61396e8f)
(k 0xbb284bd28caf2b4bf1dc26d16509ba6b05b3d97651adc0db1f26caf2d4ce479469301ad36ddc88ee23a8a4787b23c773e56e648969ba479366711d265789ca5))))))
(b 170
(b 204
(k 0x40dca9b2ec1769711d0e1668f21cbf729e7591ca819d63957688b743582717c93b0962448fe4d8ad37cf92b8d52ec9b37cb122d0ec9)
(k 0x295611bcb31fc2fdf2192f96b96a8bac259adc35c9b40cb545f4e54e9e45c9b59cb426e5a528a5998fe2b996aa96e17654b24e52b5ae59a2f11))
(b 180
(b 163
(k 0x78b24b5344346b256cb4c7394af1ce5a885d3da28b98e6581fd3652c2daf45)
(k 0x10ec937414b45858ae1a30b485034d8176ddc8a5cb79284d95c972bd45739968bbc4d708715ca56bb2a1da4a65835e72a0c755e394ad13547aed334e5baf9))
(b 192
(k 0x9697a458de11e37d85366b302379fcb30d796b021fca12cdba93035aed7e37a2e5a9ae4da3a969614b4b659835d424dde4f6a5)
(k 0xbcab27b176dd35c2b4e5a5a0e4496abdab6a1a669198e688294f68703daed3656912be95c8b2f6068dc74f3)))))
(b 190
(b 156
(k 0x11f2ec56976639ae759ec5d94683c74569d6489464498e80875a5d2b26c895da643cd116b99a7598e42cf928ceb41c6f35d76b7)
(b 176
(k 0x2872b54e5b0b00cae55e92f2d5083fd94a15b97e58bac9489b28cbb2669a2ed8628ceb47d6e88a3af122209b94c8c4ba3abb446aa222ad244c728cfe394d73752608f948ff791bcd74456ef9)
(b 200
k0
(b 180
(k 0x990f33e545b69019699ec907cc1f526790f1d0e57c8b725dd6dd28529)
(k 0xb70eb818a133e5a7ca3e470df33e0672a367c9af1d1d68fb741365694a7b3791f565035b852d863aa28931bc9b19a819776128dbb29)))))
(b 214
(b 176
(b 167
(k 0x1e291354b119ae52f4c70972b8da7284acda4bd4d3611e572cd2b504e55baec395526aad61ca9b57a6a26e97889072dca91e576d7)
(b 161
(k 0x354bb0bb72ac45d9624d95cd345c669d68fc6c4ad53af92b4d5ca3ad1f4ae4669a6e97)
(k 0xd51ae4d57625b3572bacd347d1d45c89a5a22695aed2d949ca246a931c48d6ebb2f56b05ecad4254b5c2a536639765bb963e0fed32eca135c142729ee5a7fa4c499463d92e5d94294addaafb)))
(b 168
(b 76
(k 0x1aee53453b3c41edaef913395b7c22536cb17e47a9abe9459495e9082fd5b732c65a7f896ab51f6bb542fd4a19d511ed2d23cae14b332fc9b1365fcacda3fd2d4a52b6b996bb)
(b 146
(k 0x1432368c7ccb4aca340cf13e4df16e4d889a5d4615cb79593abb)
(b 126
(k 0x5451f3e4ae47a6694a6411f2b6aa3e2ee52b7274257916a93a99a532d)
(k 0x22cb132c1369d9696ea105aa2c4fbc93a3fcb747b7c7f824e3e6fde65aa08d547d2950535b691c96a465ba662f2df45a72a792b94d1420eb5818ff2dc8f22d769189322ca11ed292bdaee9))))
(b 170
(k 0x35d1f2661271f2edae24cd775cd52b51481830e06e90bb39606b33ce666a889a56bb335f21d2df394bb35dd7414b43a5d6a7a567c86c9373747d6711)
(b 180
(k 0x9916dc89e67ca3a748fc5ba8a099a8a8a76db52d6486bbe63a6795c136995063a819d6789daa2a5ab3)
(k 0x74c0c7b1fc9d12c932cc3b09bac9f28f85da06d72d5d2b71ae81cb54509b5d9e665966dd12b6f9f275822d6a44c0d87210c36baa294a668f98f1d)))))
(b 170
(b 192
(b 141
(k 0x52a565baec934b4eb3cc8913f74a567c83fba5810e94b95a5d91385476971f)
(b 117
(k 0x9b2dc4256e065a0b950b4da969d9b404e8f3595a424b55b8731ace911c674b54a97)
(k 0x1a2d345cad26cb51a299a7696a3f0b0cd8596e44bac589a6a08e61d2b54da2f030a199a9e83864b356a40d373353695a12e5)))
(b 204
(k 0x1d727067999be75875e7542cd093999f295cec3a5d60b3d8db57d65419ef250966e9476670322644c1935f47b94df759e72d)
(k 0x4ad1f06fc0d1f2ec668f32ceb30cb30d752a171d45d2d0d0d1656a69f68f9d28ba3b09)))
(b 186
(k 0x3945ae3e23ebb35c8944cc72d5d272c0cd542d093c420ed7a0a16788fe6a98e5ead2898bb3b48f26d4152be501)
(b 176
(k 0x176cec2df6b29d68fadc9b83ecd6d7344c734d0b3acf18f9761aa78c7cbb5bd34089afa854d2c5d72d)
(b 168
(b 198
(k 0x1d351a6992479ad6d16c8b176b48bba8a26c0a3e9ca52b70994d96e4e82dd363f8cc25ed26b5951edd03a4d6654a536c3)
(k 0xdea51a6ac85be349916d6d0a55f8fe65b7407f4b9aed64cba6534d2bd7d4e40cecd5b8fe6194657a4345))
(k 0x1e74132d2b0897986f47cdf25cb38194675976b71766b9ba85835d371f34ca3798a516c6f2ccdd81d3410b49d64c99ba268fcb521)))))))))⟩,
⟨(b 178
(b 165
(b 187
(k 0x6096d29524bd48446d7a7fa7290cec9b0cd969ce9c9e274bec5d9ae788d726c8132d630f1ce5e9ae17aa9b046925cc723c7946d0b3c536dd)
(b 127
(k 0x10f09b4155e9db5d1d404bb15287ac4bd094c14bf49976b096291a565eb34e9)
(b 192
(k 0x58d490f21330940c4dc6f4daecd52bd630f059b5f260b35bb5d4f2ec792fcf19d89b87b6429e6f24e5e8ba461612c56e3c4b54daa42de122949ba7a62bb8797acd)
(k 0x51cbd3a4a9404f12d5173042ec23d1721552b7244c14159a08f5bc0517335624ab54262a92c4cd414f1475b26ea9f0b))))
(b 161
(b 179
(b 117
(k 0x3350155d2739c82936548eb470b382b2c35c9b37a3659a7a82902b134c415026995a1bd6e51cd352a1329)
(k 0xcb45c9105bd1d52d723e4a5176599e80a069b0cb4991267854ca4912e4b50794db2c9757a06d311e8f91f3852925ca957a066a966b1))
(b 174
(b 117
(k 0x2b54ae92cc8b2741a6ed459326a95b311325995a2f94a4e9514f4d71d0a8a6c816c9a6808d9355272cdce6f)
(k 0x1a6b909cae59f032a4b3093658d6569ab1139c9cada136ed2fcb3988949677332d3d8e95a6aabc54840a6d96569172c5aacd))
(k 0x1ae59895d1d3b2e57685ab4ed40411ebb244b166a3e73b5411d42d5ecb4d91d365625b9225ca0208ba6c97579e40f2cf4f55f1d6995ae1)))
(b 155
(b 171
(k 0x449964b8415da5d598b3959833305b9bcc14ad9a539c2d5)
(k 0x2cc2ed164e926d70bb8fb046f234cd09b4cc9551c56b4dd2085254d9918919968e6091a69ba4d743d7703424cb35424c9b2548b214b729ccb8f856ccccd43cd75d866c25aa95982fb))
(b 168
k0
(b 158
(k 0x1a6bb17a26f1f414c151cbd54a1e2667b4152b2f4b32570f6588f4dd0532d231335893e54b6ca56ac04e9)
(k 0x2d4d76999a42d5510585a668f99e709672b13d5d86f829671d109678bb51c972cd365397ead6cc0c33e0b01))))))
(b 202
(b 159
(b 174
(k 0x2629f509623790a67afc5391d5d9428f9da8799ee72cc2ed9a4a91a6190e4996673972b514b769ce2ec8d27de21da8d06b988f2a134d11998acd361ecb)
(k 0x5aba44142ccb39d2d43d5d4c410a9f5a9960b35aca4bf3368e5887497ebb13a4993e3db2cb722e62f5))
(b 164
(k 0x2c4d31eccd1fce901e67e87bc5a6b519a6cafc0feaf2ec8924de24f97e4894ecb09533e76445a65b97e489e29199a2764aa1eafa24b348cad0955291a3787b56ba576e7)
(k 0x1211da0895da3ee93352d7395e70c14b74450b22e6a9ae879a6659daff36c16ecd72bec1970f385f67fa226d8508a52d4cbc095abb2c5172bc2eda673c0c39da61974552d395762e58c460af1)))
(b 112
(b 159
(k 0x3e922d332c2b5a63c96a658e72b4ca424ad2d4a73e845a9d0b1e48f2d52ae903ea852d32e12809da4a94e82a3a9f11f8491e4aa3a8785b9dc9522e62b1)
(b 155
(k 0xc141488a76176e98ea0696a026b8ed4452d82cccdd1ee12abb29d2345cd32b4b77a9ae1dad72ecad2dcd382c7cd5)
(k 0x6aa9cb73dc8e96e88a5a7bac4951ee1d2bb2c4f77a9426ba1ed938421ef531cb52c4e17895a54a3e7f9ca6e9ae80b4c3c60a7b84499e9f34cbb2c5eacb)))
(b 220
(b 159
(k 0x6f4fb3d2951d354c41bd86659da949035091f1d48411ab7859a65396216e8f2bc9d5d824cb64fd34498d75d072a7e3e85cb54214f473a49f2858709)
(b 164
(k 0x3fc0df8d5b873b54cb34e5a7fa3a1cee9334c12348b32cbf25d767b1e2539ce5db0c1730145ccb34ce7969d215e6f25c5f1765a97e73a1c73a025895e7f22e3acf)
(b 170
(k 0x10147cad0b172c3d1732cd3364f148ce9)
(k 0x80a06e1096c064a94858a072987bb52114d4be1e85a2e619c2748b743ccb0bb87a5a65a16cd39def092123d99a749c2b68a9147479eecd45c972c4d35b84268e6bc3cd342ccb6e986fb))))
(b 121
(k 0x12a3d4f15da2e85a0242b34d733cb136c23af541576d930ce10cf449c212a57a9cbf12abb245eae7)
(b 193
(b 196
(k 0x415970110584bc4e942c2b4b16c99af7384e71576599a6a9ce61bd47aa6667876c14f55752d658d949e16ef)
(b 208
(k 0x32db6ed3dd0940ce93c4e748ce10cf739b25d99a58a5225acf4a4bb2c596f52ba7aa16908aec46528e874c45214768eef)
(b 190
(k 0x4068f3b0f561c452942cb10f16c9a6bb10199c0c3c576589eacd)
(k 0x1cee52c48b9a6589ce77a22cf0d38899a769d27d9c2818f54452177d1c34d768b9b2879ea65861c15de73ccc40e127da0a415de7a95e0f5b6a2d094753a2eccd43cd31eecb45c32e0aef35cdf29))))
(b 211
(b 208
(b 94
(k 0xb70d7549b66a9ecef1ee77ca4779da92a5a7fa841e4ef849da88a4acf)
(k 0x202ed385692954136c34d865752d679227b962858f7364d394bd47aa2284a3a445294851da3bbc3fd6e6199e949c2529b60b167cb58d5b54530cff425ea6f))
(b 190
(k 0x133052eaecf54452d0995d98667962573343d4f66e9868727529)
(b 192
(k 0xc3334ed374e93ed2d3d43d5d27d9ba7b1b6829c2529ea5b9262b4933a5de27084bbd2d474e13d4969d1ca7d976829626b9b2749da47ccd2ed057b89930ccf2b49322c7b23cbb2ddde6f)
(b 187
(b 76
(k 0x5da4633de4db414e13bc7f9d27d9ec4261e709de8f3d43bd76748fec30a6bbe127fa0acf)
(b 94
(k 0x212a133cdd0cf84a747b04ce9aef849fe7b9ba7d9eb79)
(k 0xe936c849422389e3bab47d8f6b71fc1e55a538ef4f99a5889f334b13a4ddbc95c51d05779b69d0ce5292e4a8ee4c909479163a5053ecf5294dd138fe2149f254d333447ac4ae36ce9294e13750e5d)))
(k 0x4253b3351d484f5445030c32d6127aa228ea767294eef1e2849fe7d87db959a10573aee0641482a8e0959db3ca72ece5a6c25df33)))))
(b 238
(b 132
(k 0x4141329f779ce74a0a819da7bd348b09f77a0b5d)
(k 0x2a4cd42cd93bc539ba7fb2cd31ae858e72fdaa7794d3fd967b0fe5fa3c27d9654916539ae699d329077cc5494e4d6262ed4956e45909416ba4c5baa1))
(b 196
(k 0xb70a9669ce699de29aef3347b3fd2d6591f790ed3dd9687ca41b31f809ce889e23fced22d1139d9a13e76d35054b5dea1077a7e12aea5a769eecf)
(k 0x3fcf5152659ecd33bc7bca4575de76a5a7fa84779ea76a22cf)))))))))),
⟨(b 159
(b 131
(b 102
(b 88
(k 0x3b2b48906c9922c2d64e6e8f24c9fc2648b3fcb511)
(k 0xa091e2fa2294a5a5c5415e4c68d89c72a4612ab724c891e4be154289e4d322c5b91693a367f98cfe88d24a4a5a04498cfe49e558991aca2f32d5b55d94a223f))
(b 109
(k 0x8919c8f2d4254fe3796246d1e63067478fe888f287)
(k 0x932362b87e439125ca64bd354b50b78d833adc8f0fdee498319ec8f0fdaa0f68924d0ea90637b99e939323c91e1328f43a529f1625b8ae2e59e5d8a94797a95)))
(b 91
(b 119
(k 0x56aa49524c8b2dc8f43cb308969ab688a3659ad604944d0c5172916a1)
(b 185
(k 0x36d16a3976498f23589ad0e1ecb47cad10e56a3e146899f91648966d33944fe4257dfe72a8aae95221cc34cc6f2cd16d5)
(b 75
(k 0x2e4f94fc254f99dc7d2743c21e9f98e0e27f4d4ccaecece5095569463dd4e3ed5)
(b 53
(k 0x5c87cab4a9225a73b32d0f21eb513354a4ee51114a53383a065748b114d3938484fea3153568f272952a11cc9f2c63ed5)
(k 0x53996f915a53b84b523e96916d509fbe54e44972519965d96a4851f43da215a7f22cbf11f56a7e87a4e99a844fe3e93a1e99a9dab47)))))
(b 111
(b 137
(k 0x4b60e7d2dcff036cb496a946c2469ea1c3c21d424796d1f52a1cc7f21d4f1f0b3548ae43a921e4a728c698fa1e8b)
(k 0x2d61e63144872a4b90a95a94e4f9c2999125c9358789ac3c8b1bc575246b8db2d1f06b4793e5996e0d25f1fd424391f43d32d1))
(b 101
(b 115
(k 0x16edb1e4c92ece51b47322e648da489eca733cc3)
(k 0xe532c1434965c6c0c6a1838a2519b44fcc6061318bea119cf71e596689f436ca210e3dd25436a94611287659765eaa4254a11e4a7639c2284b71e47329c1b56e50a54bf6a8b5916a15e9771f))
(b 126
(k 0x19d12c74cae4a7354bb2d4bd22c8f01247f8fa25456a85363e6723e7b14cb943c6aa3d8ea3067459261f9ba448a64c8b71747934d1ea9)
(b 137
k0
(b 146
(b 125
(k 0x952ec8f2b4872cc79047aa4a2498fe33adc44932498ca3c966a70e547c7e5d90e152db2ed1b224bd524e52883f2a4f2a1)
(k 0x2f4b9394892d4792a45e97e489525a8f25d86d51cdb2a4892ec879e542cb))
(k 0x7fab4a99db4cb72ec1fd863596ea7061a9d2a5196a5487fcec23eff9daf4bb2d54287994254a33d94e45aba5491f2a50f48dfe23ed3344b92b5862a56e79))))))))
(b 119
(b 102
(b 112
(k 0x4b4893fca31128b1cc469ae7b444e5)
(b 52
(k 0xc30893d8da428fa3191e51b5c5f0897291eb10f96b8ff4b5a62f881cb5ca8d06b33a4627ecacb4fb565fe47a222fabacd05ab35ee3dd653fa3ea48bedd)
(k 0x8d3589698635a24dd1f47b244971fe72a5a63a2248a34ce5894d3759127c8d2f88e270aa699ca889169683fda68d1952d48c5a9a24b912cd394ff49)))
(b 90
(k 0x14edb06c9f2c4b3054b04cd2dc912d5ee0ba54bdd3ea4962598d606d59b04e92349f3352a630cd089ca588cd27cb130cae7b96697)
(b 82
(k 0xff4a952d33dc852ccdd27c7336cd707bcb5265a91e5193ec90c92355a4b9525992a4f86eaa5b6911b67b8de4f92a66966b7)
(b 92
(k 0x7fac4d3324951226b844a5d626b1ee4a99ab7)
(b 84
(k 0x6f594254a724ca31fcb4a95b55d0cd1fb74ff2dc5b85194ef76e9fe56851a9cd6670977f9623791a2592653946cf15a1ae895392ec3)
(k 0x33cd6087b265a6b0a37bb755d33cce378e6599fe059a24cef75ba4cc3))))))
(b 114
(b 131
(b 102
(k 0x1112ec5534c7917d1e238c648d375ccce27040c8cff49)
(b 92
(k 0x83bdd1f2e4d34dc3cac458ab495)
(k 0x4c9bc1aa8524d46548248aebb4c94c8b1525a8fe5c93e5d91a568ad3dd32672540cea3244ad2549fb0823c8e923dca327cad3789f09f1e71a3598d4ac8d3743cae7b)))
(b 135
(k 0x9929c792a4a10d554946508f2d72b4338fe4c91e5ca92c9254292a12f89922d662b897184511e4892b46f47ac4368f63f82b49299339164a9422846f598a12b4891ecf915ab31bd1e8d)
(b 115
(k 0xde990de498f2358be48cfe531f28ba523f91a6709f7095a429ca4a9aa7b1c291a2e8192a8f)
(k 0x8fc8d373850f0f135c7b2ccbb284dd519a21c2bb2b51ae71ee39da28f92e3c94e5a9f27297626ea321e4b9466dbe5aea925414263838fe17d1e378a287845acc8f144a16b86da1e6d68ac4c7))))
(b 144
(b 122
(k 0x45c7cbb445071036a8579fc577cac4a30b17897654858bc4a725ca16bb9cb90917c9464c912cb0997894e4b9465086f21c9122c2a5e2449fd1a053935f35f22c954dc6122562d3)
(b 146
(k 0x126f941c992ecb932c305ce5d9726599c2edf2659727b0e73e5ae6590e818bea1)
(b 98
(k 0x1f2d734c176e734ef24f89cc732d611fc284c9298d733996870b933996698a65895c0f6f95d8fe2988fd35291ec7f5752d3391604d7caed9e6f)
(k 0x7f50de4cf056a1d42118659fca6ba8f9578a335ccb2a46f3249f2e65a7b05799cae7ba521464bb9d1f2a6ba5894243867a8ca932c9f234b134e5a8b))))
(b 149
(b 135
(k 0x23c1428d289724ba3e789acb3035a3d123dcb4875b55d11a8fa5a8b0f95692a43942788f21b46f0fc8f284872cd1a99)
(b 111
(k 0xbb4b45185dbe50347a92285ba438a3c1e5aae9acb30fb1fa5267942598f215a8f2cc791bc8743d769911e59a5a8b)
(k 0x122cb2e451972969ba45a9c358da509162bef943d964ed2143d1f46d2748dce15a478de992540ae91325327b2fc7321d72bb)))
(b 109
(b 194
(k 0x1f4a92e421cb1608a3c7dae59a46e743c285ae2aa8e4788399c33a3c955d8f20fe8f10d295899ecd31c1ac43214a14790e2f32b40ca73fc85324fe0d68d324819e54f48ca933966d3)
(b 179
(k 0x51bc4ff0a9739763e9fe4281ade27faed62d73744adfe26af96b847cd5534ac955d88723c7f58b34c7)
(k 0x2ae7b5494ed741c146a11fcbf6bb9c952e447dfe4c8d664b4c12936a647b3fd763fc991bc8f489ba33c7b53499374fe07e631ac6511c8f0f66ea1d42cd)))
(k 0x53adaf13dcc9394489424b8da728a3a8c952a46d46deecd10a4b9967c854e469aa52cd44552599ced7))))))),
(b 147
(b 102
(b 117
(k 0x294658ea5197e88bc52d40c196069993e7889d5be36ef3ec5b94a4d946b39f6e7)
(b 113
(k 0xf14cc758f69993e9ccb4ff475491e30309f75a568ec440453ca8f8d91a224381e4d24fd5536ef09d28a72598f6a3)
(k 0x11135ceb254913849726c9f088a5ca3789ce4892a23e519e49b708a3bbc934fb2ca494e2c9494893691a3a998f24e47b474774f9aebd)))
(b 179
(k 0x385a6a32f429986819666ba9c2cd3a3991e4d9f628e653ec8d2cccb73986bb)
(b 186
(k 0x1d4b90a89ccc381a5aa29feb51f4cb2a4a889b23c52d447f39a7a5653a599461fd86f12f50b1464b98216ae1245234ccc14d89ec0d3330cb3538a543425e069ca666b2cd76e7)
(b 193
(k 0x1032ed255643d9225d93a6194f5544428d1f2d0655a94e875142d4caa2a666193a4c97a708bb4ed173bd1128de27912d70a06538e13bd7695)
(b 200
(k 0x2650b1cc0b31ef424f4353f739e6953c4c307f8884dad4a527cf65998687)
(k 0x12d4bd414ec9d30c5da069fb9c4fdde384eb2ee5a4e9452d5ce2aebb27cd329cb58181fe28ad4cb779c29b16aa725ca935cc134c1de9b5a94e7f04fa3ef273952bf43d1cf1))))))
(b 102
(b 127
(b 159
(b 101
(k 0xea499dc8726c26ce64f36c1f5123a91aaa8f22aa514d84dccd4546db65f0a0d8c9e8890e3b86e2aa5f46db67b)
(k 0x91091c88bd39c899191a3a966a70792fa66898c248836ccd1b39d0747646b526c1f56a7386544936bb07b21e8e76a3a26c890cc26ec6a3a765f2cca2c7))
(b 180
(k 0x96cbd0f45c80a3e91a2ef114e7d926448fe3aace9ca56e7)
(b 194
(k 0x2ec6b976fb5f4d326c0ccee4f97a518ea5d9362446d2ecb613a891d4d60bc3711cf621f2f41d0b4ec9da5f332fcbe8ed6428f17d09368086699a3a7f)
(b 208
(k 0x47cd34ed3f0bf8e9a6f145d010bb9393917c9f97a02eb)
(b 187
(k 0x1795458d614275d51d3fc5d86e2389e3fd548badaa2a7ea9a020f3553b4e7a0826dfeaabceb25f272709e23a96691859bb4fb1d5236b89b3ed3e7b)
(b 201
(k 0x178b68905b449449721c39d12c69468490e9caaa13379a24e728eb2be97c36c4727e960be8924cb6224972449f43a127b)
(k 0x25eed43cf13ec235dae74048b9367d9a68e844cbd1d3c4fb08976b9d7757)))))))
(b 135
(b 187
(k 0x149544069a7cbf06a9839ccb6d52575919462a63a2c6a7b1d033862e80e8439dcb1103dacde691a9281870d1533545754b5cb590eaa7a4648e3a598be9c8739ecef4445fa282b656e717eab41)
(b 177
(k 0x12376ec5df455650f4e44adcf111759c8abce5512cefa446d2b3af20f673aceb32d)
(k 0x176ef141a483aaa67b0f197d248f5d9ca8b9e73d07577a062a4e74e45f25c7543d761d46d26c8d1ec37036bce765d93646d6426dde3dd056733)))
(b 119
(b 187
(k 0x2024dbbce11e41fd3675b5ce7)
(k 0x1dee526c21ea2b96221ce80a1e9cb942029f72c1cf303d9248927c63a1ea297dca8d96a770b28cc309dcfd1772a828788d8885edca9cafa9da2ea9a572d43d41809ceeb))
(b 141
(k 0x25a555271963e9daa479a8d07)
(k 0x11a9528c8f95223e95234a955d0328de65d8759454723e498fea3aa4f323e3f912a31464f885d1d1d5049f1cc5f28a6ddec70958f9011455281a223a9762ed071ca5d936951d5ced1)))))
(b 117
(b 120
(k 0x7b73a94a33bccb14c4d9de549ce5195a8f)
(b 201
(k 0x4ac04328a53852a6d92251a624bb9cd7122479124a9728592e0296ea6da0bb63e56966a3b4c36d324f92a598372648f1ecb31a46f4492ecb)
(b 93
(k 0x3ba54652e5333aca31338e9e2889f66d9dad323663bbd0b4044c9c23591e279de3a82da75274fd0f6d936cb)
(k 0x23ceb43d0139426cca4b8f656a02a7946e70f6a88e72ccef1ee3a32c7b2ce8a6191d17c6db2cef2827b4467a5b))))
(b 127
(b 120
(k 0x29d51779728f9ae608f24b8795e546530db51a5a779360f30ad121d8b696a9c4fa6c7943cf412287448fe22536368f28f2767992e739e2709325c8f14d9de7b)
(b 93
(k 0x54bae767b0da8ba1e8089ca92531ecb373a249b059cedce3d9ae4da8c43e7a3d86dcf47b7391f1104da1dda95a223c93f4cd1b09f999ed0930db6ef)
(b 99
(k 0x76a8c7b0898f9e67893e88d7d953bc0fec7769a270a1e9389cc7d11524f34c5e317)
(k 0x3bca924c7b2548f234970f237a8c9913d2d946888a4d051121e2e029b6d129d2cc951dc4467a871ccc39d89da229fabf3d06d8f221a267648dde2f91d8890e5327677b0cfea7))))
(b 122
(k 0x8745d369d96cd71ce6997a6b9b677a444d9e67797a6b9520f6a92752d17c2568e3c888d153d6d8dea74e5a67f)
(b 112
(k 0x77b1c2f4da206ad699473b45c2a49528e76a086e8ba9c3446d8f912518689c31f5062e77a6c565ce3d9121d72d5ea061b5a607397a54ab5a7337794691)
(b 157
(k 0x73a9cb72446baa429dce8b8889fc8705d533d0a95b94e07f76a257a7397e202d75194cef039ae4a31fd8e3c9226ba3c0a972af4fe08780b1cbd36843d5abd2e5223c854b1cb95f9ce7b)
(b 107
(b 187
(b 120
(k 0x1c44d9cac748c9f23c55404790a8a3d3d0ea7b79b5cb9)
(k 0x35c4792a569b66d1e48b89e378da0db3b47adc1eda613eef3462e47a6c126c977982739a28097a0e7a0ab48128cd14ed5345da6282d34f4919ed114b501475ae7f))
(k 0x7b136448d734cf72d03daf5ca69c4415a9b639a6ef))
(k 0x69c7d5155d013cd0707b3f9ae73ced5f244bf0ef569a222296ab5174eda6709ae8f)))))))))⟩⟩⟩⟩,
⟨⟨⟨(b 131
(b 102
(b 177
(k 0x484116b53fa225f93626d112dd142deca5fa5b0915a999e23e8359164fbb5968b86b5fa131d)
(b 137
(k 0x7fdcd474147f90f311ac2664551d05358fe7bc744760281a7a9690712d83a06bf39ccba3a222653d535458296c2fcd65ba8a0bf417fa5a08291ad4ff09)
(b 127
(k 0x84ad689a24f713383a12475099188b7bad40c293225163c9ee84a033b1297f8fe438b67bcac94a7a27a5f13c7f3de0af1)
(k 0x1294cdff314750116cf74ad09136a097e4ae6684c1448e0e81a027ba1347))))
(b 117
(b 92
(k 0x3c6031d2dcf74241ae9a4c8bf8e91684d1d3d2169ea9a9492d7ba1331)
(k 0x47417e6ba68a3b9d312fd09475327f94c8b41415a8e1ba6288a82274a582835a957f3d05ad1c1b12d3a5b8531bd3213ab5024992bc955051729))
(b 127
(k 0x51d7299045cf48f4b5293fd3a0d68b1a50f15c494c93eb110f264f21db5143c8d859fe4748b2648f789129b)
(b 137
(k 0x9ea948f264af0424aa8f2655a1bc991dc8f4253e7badc14d324ea124a835c752d2651eb1)
(k 0x10f84d34ed5148b1315897e45cb4515da7ba1e9890f84a7ab702e8dcd63f9165f8a7854990ac8b4d8fb1d)))))
(b 111
(b 137
(b 196
(k 0x1d53d2d896b3d3d35a742d53a3ba84b300bcb4b6a68867f87659942870de2ba647fa122b81646d4fe9e6b0ed1112e5a8f)
(b 174
(k 0x9e9e26b405090fe50c74570a19791a3fa02ff0ae99)
(b 75
(k 0x6b2dc9908f5acb43e92a4c82742a6b4793e59c7436d42678ff479669a96f09)
(k 0x4248f4f41351e2d95e4fc7487a64286124c909655454cc998ea7a2b09923d6e28309515fe2d810d328f14cff1acaf8e95d2d))))
(b 127
(b 161
(k 0x4e9aced1fc8f15c9f13e50bfc76ae698a562b9ee87a2c35a1e7b8ea9902d9f536358ea578fe264bb1acaf458a11d53f1d)
(k 0x4c52b2564d9b69f12b85a6a45a0e6db8419e6b43d3a4591e89a121f46d425424fa02b5))
(b 132
(b 98
(k 0x10508f96cc4bf16c3c449ada1709)
(k 0xf25b10fad91f0910f98a273d4ad6d00f33342cd79f849ee9589da17094ad7a1eeb54ad0b4ce632d0f29da4ea19ee8183ed55e2808a7a3f31515415e444663334a656ff))
(b 112
(k 0x5e9e495a1681a6cd9384136ff26653413c40ffb1e06522069b47cf18ec5c78a168ec248781ce628ea7ce13649543c3c916bd2e88ea7cd9254da256451b48107ced2540bf2b4fa848b21672c3d3733)
(b 117
(k 0x132f14245a9e299c753d0ff4daa2359329e894ad4f150a130512b87a7a8587f9ca8591695998b2afde21433d3fd2909b94a5685a2d6b31)
(k 0x1095f443e1295d3498cb53d3b410e9e25a02888be4da5a4c8b54593f1d08126d2a26d274f847a12795e9317890142480ad6399ca8ba131d4c616a1))))))
(b 101
(b 102
(b 176
(k 0xa0a6c8d474d52d64d9ca9697b1f42c2f2cf9693261d1cdb)
(b 186
(k 0x17c3fd7a731f4871d4812fc258b65e89ecb09940d3342cb64591e1ff1f41d2942cbe9b)
(k 0x1054dbc482a2680a5a5b1b48293695a0e8f822a6cbd51d0780a264a8db4514582a0e908bf41e5a7691f405ff31)))
(b 132
(k 0x39ae52f0994d90e459aa22db6f105fd1d0e6a9fe6dc042595e399264e9324b5b709)
(b 122
(k 0x11d2ea12cb2540e65f8e92a238b64c84ac6b413c50e9b)
(k 0x26d5ab747423ce64894e5bb5478a020ff949bc732fc5721c8f8e9b684b2c8ea027f96e16eed405092d40f8564b4992d8be578865ac7536b3))))
(b 161
(b 91
(k 0x1fd8647a6cbf2b4b722cd508f9497e4d9cebb136739768e996a104f4b6bb2996e3fcb74789eabd9e2fd1117d4245a3b310ff264d5678bdc74ad619da1129b424e73551d32c5f22d4305)
(b 81
(b 99
(k 0x10b4cd1f2165999e29f0b949297b8531ac7f17c0d50dcc65a2e7ba3e678888bf9550cc499aa2508994ad9e23ae14ad8645d2b4cd9705)
(k 0x4159e94a1eb53653331cad1751f14287905274f747d76cb047c24af678cf4f4c323cff4753a5b94ab9))
(k 0x29acf30ccb2648b2dcb312b99a9a849967b97e39c91274ad82aec176ad3e8c2638cf23cb32b847afca79672910f57b3e622cd5133e0a9b)))
(b 176
(b 102
(b 222
(k 0x10f484a99aa72a7685cb45b10b3fadc70a649d8fe859aac3)
(k 0x3965a7fe45554754d42c4763e85a0a12f6acb54d40ce7a392b7b07d2f63ea392a8191d9994d858bb6ad3c39489475335d4d61134742d3396a8a2edfe5f))
(k 0x2ec4d96e659766aa3c4e95e3f8be1b69d24c5f23c11f8da7a621fc9d23eca6b96899a75fe07924ab49d4cb3c1e46b33d3a176ad479363990e2d44942cd534cfec3))
(k 0x11d42cd5087ad51d859aa8f47c1fd6a4e9ce4891e4c83f8f34742d36c3073a765a829326a9fecf21e73ab67fa3a93a068f85fa9daa70a16a1)))))),
(b 90
(b 202
(b 163
(k 0x2066525cd728cb53bc14d2e2e8ee2b8de890b6a08da8b8deaf)
(b 127
(k 0x1177fbc4d742caf)
(b 91
(k 0x511c4972bc40dca7395340d497e94139c511345778aec15981bb4f13f4ca0a6bb3bc51388ae12e6514c5728ceeb5)
(b 199
(k 0x8796d8d96b111112edcaff434ed42c505763684baed4122466578de2bbc4c0850562452842ee22a09de5bb685dbc51b304789825a8cc971beb303)
(k 0x12e8dbfcc148ce735d0b05abbc77b685abb6b244b2a8e8df030bb328da504a12d43b238a21a66d2d8def12220ee5ac468a37881c463a57)))))
(b 178
(b 146
(k 0x1e329021b05e625299d254178a24a31415892239cf3224972d6526fc0c2669bca45747cdf42de24e9967fa02bb)
(k 0xf18894c4334c7b903225827e82dbdc651bd765ad9c15ef3689ae489761ce9987d1b184a32ae51ad4af7bcbc15f42a093a8f9967986f3c4f725cb53ce5257d2c98846c746f4251737de2cf))
(b 214
(b 127
(k 0x176f73443dd6260bc4d7)
(b 100
(k 0x23e99bc4fd051198863788ef71ee1ccef1b42948f2b88ebb2266610f5dbc63e21d045d9de96b3c28b07b68869692d378bb3c4e5224fd4b4c12d48f29)
(b 91
(k 0xa2b535cb11b4bd28c3f5de7a9fe25ce52d606133b6ca4b115cdf789cebb)
(k 0xec530a22f033789ea7b9fe889dc7bab28ea824cd416e9ae304658493c1ee9ac275a1fe0dcce8240e527a8ff8891c40e52849fe6f081b74f78f8a0ac4dd3b4ff999fa1fba1444cf2d5be57))))
(b 226
(b 46
(b 165
(k 0x3bc8923caf28c3e8e232912a10bb40d2e448ae77946770df4b95e44946b5)
(b 192
(k 0xf546cf323683a1e79b94146225a92e4cd125183ba5c6d4450f5dbc523025ebe6d789ea77a8e798d1304bba09ce1c56b03)
(k 0xd1038b94b64b892bb28cc1224d72d46b96a729123b8ca2ecff5951178a841e2d12ee3e6b8a0c7e061b4bb3bc2edfe7ac4666b10b52ecff445e2779aedf)))
(b 34
(k 0x25cee730ef8e95d09252176df2c52978a023c4e57794657844ac41943ebb2bca332dee7993c688460f111995767291213d5e6091c394e23e8da1dcb51c465046f15d82d4ea4f4455e5b)
(k 0xf839914655d865a3ca25790e5310241d033dccb2c5761fea1244b137ccb3dca27995e4f1627b86f87cdd448ca1110fac4f75d95e57296728e21d48d394cb2741943e5a95d765b)))
(b 46
(b 250
(b 194
(k 0x99c454b5248bb3c859fa7ba07292128191b40cd779879b7dfa2244accab532def59)
(k 0xf785a03594543952979885c7cbb4068add445350414b96a728a55fccf3bc238a7294e8f7404f533d114a66e1baf13bd9612973d14dd3b4282bb4ba12f105ad2ca66ea4eb4c0e931d))
(b 170
(k 0x1bf491016f8a4a5cbb7b9a265d64e505199c443cda27e92e8da9681945728b62b333a48df29)
(k 0x266c69ef592829a9dedd44488a16141778cb034ea1257a027b8c0c250f3b5294466e3c4ef6588fc25013f5474a4aba16a59beb7a8e94c0e931d)))
(k 0x9f45274cb3b447454f31bd3103948a44d1569278379cc4716eb298bfc424ff5da2235ce7504b5a486b944329e24caecb546878d14ed3fd3a0bd7baec893bd971d))))))
(b 98
(b 178
(k 0x689bc09e8d3deea559ce798deb1129789e6a5028bc4f315c9edd057bcc8d3f4decf)
(b 214
(k 0xd9cc6f11d425626e95c9985d93de28d8fd6a9835b5ca8d1aa78a121baef2edfa1ddeecb)
(k 0x772341943ea48f7659fa73374f30f7448da579bc0e51f9440f398ee0e5289cc5891b093cc9e6e8b1304bb244df354a5374ae1ca573c4f73ccb76d)))
(b 122
(b 78
(k 0xc1224513d4669715d1737c5b01f11c43564ef049291e27b9fe77dd4225ee219e677d6466b1)
(k 0x475feaa9de772aa6591e9b9e64e90c870be9e8a23544317c8114481a1d624e8789e63321c85bbcfd6e96caf))
(b 102
(b 66
(k 0x5d9bb1d534ef444a2a222faea21c771f45f1b4a57fa2a1dc5f2965a1dc5f6e8cc355033c5073cd621e2bb234f35284a4a2ff4445f72db4af206a48a2658fa468da3c4f5394be7995f3d)
(b 146
(k 0x3b2893cb514c505a2729de24576519dc72a6e659767e9e62f51a4e872a2503112bb0a23cb44665f)
(k 0xb10ca51234819da969ea4b97ca32bccb0e62f8ac91c5f14c771983e8cccb1445f9e93a081588cc354bee510e72cf4b525c76ff)))
(k 0x2345a5b1b4f733c9d0ac73)))))⟩,
⟨(b 126
(b 88
(k 0xd31aa69976a524c9f364b902b5d9de176e771a2e7998e6b9721feeb33c5b244759ed0b69ab4368b6758a68b916a72be678f6858b6083a45c6e735cef5da2e9b0739e299a6c912549f24d6a24d4adf)
(b 64
(b 147
(k 0x8b4dad4b9504911ac5aa4c7727ca5)
(b 99
(k 0x3ddc5c6bb1249325d0b33c11e45aedc669a447c9fd17)
(k 0x1b52e4896a8599e53b4cc10977599e7391ebd27c34d5a4899e4f94eb92ec678f65d8f2478f939cd536cd93687123cbd3f85db9cdb08b288fed533d22a3)))
(k 0x1ec6b16c9117c7701229b7194d6e26d714eca50dd1735a3cdf0ee4694e4d8f26db52488f6147a94aca536c9b1ecfe0e7519aca50e7719aa858a220e9795add1e0fe47cb4ff498fc8b)))
(b 146
(b 88
(b 102
(k 0x49a5aef345073e4db38c2254a6d926ae8da14a394b47f0771d8b69328b4c054dadd75d6d93616c65224531b526cb)
(b 99
(k 0x122618a64f32cdf186359f22ba5a659264b4936f99c3d8f16f9f254996498667f1b67c9951fd2d29552358ae6592621e78e45be5b)
(k 0x167548e4ad24c1ed2d5492652854cccb932d1b4fd0f39db615a4437cd6158a61be6b574fe07f549df2d294b6a7)))
(b 64
(k 0xad3e4c72e4bd35ccb0db65a16758f691304df1c65b91e9b9be449b6bb07b5d8bb24c7b48a2e32cfe26e3db8d0f475be9b)
(b 52
(b 244
(k 0x122bb0df4b8c12ec5b37d2244a942dcda8f1ec569525194eae8bd37ca928cc14891e7f0fb0ee5a8ba7e8da7247aba254d339cdfa58ad2f63ea1)
(k 0x18e499be38952479763bcb40ecb6488ee8badcc136cc0b2a549be6091e7f))
(k 0xce47adc9b1ecdf07d288f2468b537ca32a4cb16e6d89e2f8d6a094a47a6c522b47916c9f25cee1de891ca35a34ad1e47b2957aa1))))
(b 186
(b 88
(k 0xfe1994c26c7f278562b94a7b07f33a8a2f8ae9c9ea6fa2c2ecd7158fe2ece33e4df365829c9aca10e5ca94a06595eeb99565ea6b87f3d440cf55d9ca6b9be27cd77cdd6825b)
(k 0x17535aaa259fc7736c5b3d44d9ae3d9824f8b609f4dd146b35ca7458489e26093e6b9366fe6539139719826d9ae8b1be6b9fd5e57294a104e516af1ceaad14f51dcae2982d99d4a50986b3))
(b 66
(b 151
(b 206
(k 0x1b69b1eda93224d9fc7722cb70a17aa167396eb30659fd0bc89767a9ceae8a12a4c132db6870af5d94a4393e449166d899b7d0b39cdb2253657)
(b 226
(k 0x25aa12941d6af489525b8af4d99e5d84dcb5423f0cf26d265d96e1ed4a3b8fe2be7b1fc9333c759768799e6a9be915795c4e533506ea3d4e72eeba152cf26ca137e5a87)
(k 0xa16cc6b5750b2bda9142931ec1ceb7ae82ed4ae796acc0d73339cbb42eba9c8a6449894edab2bb710895493e568d65294233ca14dd0b49e565a87)))
(b 141
(k 0x15a8941cf9354df1ec145224d912a522c9307b569be65a8a5e95c4e52645acc9c86dd74c37ca3687843cbea94146b1e27ca1ea524c1f2d3549966ca1edbc08a546c574168a87)
(b 161
(b 144
(k 0x3f0ec5087f5d136a295c304c3ae8d326cbba28a92ecd32945da6c6b2d70287)
(k 0x53936792b4a132269996890bb52942d139cc30e75296e4987aa6ca524da261acc26d4a5a8d61974544975574934147f1ada2574a53d5ce13ef562491285451ad8687))
(k 0xcb364574e4df36cd504aaedce6f9f26c8969eaa736d332b6764d8f3087569b610ead36d36e72f4d9294dfa2b050f))))
(b 206
(b 82
k0
(b 46
(k 0x1c6a11fc5092c5730436c9f5093647b0c305554b4f5414549fd0e478ee26ca727c87254db09553976599b6c1354ae8b03f17ca522c7f15de22cc4d9668f2947f718598da8f1fdaeb7)
(k 0x364344f24d986458aef136c7f0b74d89b459b6528ee3fb8c598c62b84dea516529b6d7)))
(k 0x9dcb4ff24cd730424d4e4796e6b0675292625ac1459ae0e728bc4369b2e35bacc2b4a2159be53976828da609ae448a126ca72ecd72bd160ad9d9368299cd687)))))),
(b 159
(b 156
(b 214
(k 0x334d127e470726b1f1e4a7525274ad0312b29e6613ed15f8f2658a3d25071ac670363d876298d6875ac844867a53e5687a6e93a3f11)
(b 208
(k 0xa14a52b49c0fea12dcd16698e6fa3e5384fb34d139ccc4850e689ee8fafc93a564a9ee5c83f8ac3b22c7b10c571acad43ad4b1843c851195a6a97a52839eecb)
(k 0x2474132cb542d1f2ba8da2216a639a687568ae5ca3e2374114ab547cb732e8e15d85b445e55d85a822ba6665a22cd47e573d)))
(b 146
(b 208
(k 0x28421c8150ccd5553d1f2e446d42aaa5e7ba4e95a525cad4bb2aa5c90ebf2cc1431195aaa59a52cb)
(k 0x12b40d211fd4d23d454d465a865cca51f0a1da5425ca1e8f90e10f9188891bcd034ad1b15d11254ada0cf408f7bc6ef293ac2918ae59843de53d10e5da8e91a9ea190a3f55))
(b 126
(k 0x2e51f0f21e9991e50cb92228da4e87a1c9da0a573d47d79022d0eb59ea3f49)
(k 0x129292beaab330aaaf6b3412fc4851a378d5285412d4bfa4c040a187a7a67d04bf5554919e45a6639996948b75fd648e15d494a5353dc28516a4a1652652888ce8a242bf4d56117f2933cdecd))))
(b 179
(b 204
(b 214
(k 0xdd5b9d2bb1276f963030bf10d4a3fa7a4993509ce94f4ce3a4f72dcf6246c69ef7924761508e967850926e92b54543b3511)
(b 220
(k 0x49dbe689726ec0ca3324d72b419ccf284c62947b5c9a215ab5438b6d0c87284d12e4fe1fcbd1292873aa517c574bb341436d66a022dcbd5b5ae33d292c4d737d4321d932d)
(k 0x6bcd48e91a4e67d644b93ab39722b2498fecd2c50ec904eb959ace8f6818be2ba22dd)))
(b 180
(k 0x2b2c90bd2c72243b5ccb058a3dae93ab266d54b3)
(b 192
(k 0x47d6ecd23cc912dbca6aab9760fe499bca58fb5cb532c25acd3a66607f66b24e95aa3e4f4d12ec41eb264cb52b0a75b9aaa589fc2d4b52a571f6b99761)
(k 0x16aa3294bb2b4892f54f4cc2d59a52d84cb))))
(b 119
(b 214
(k 0x23e225193ac52347c6f1f691a8a5a891a85271ed2b4868288b34516467ca4e7ba5637850d64f75253548e3e88b5c2af795247b2ce8283a3edd066a85212c4d349e0e889be4d5378f9eee9)
(b 208
(k 0x68cad0147cad3b4f732c41d33a2996a7a3e1970b80a4e42cdf4043dd1680adaa7a5264c7d076bcb4e9066a852b1ee4209ea15662294992192ed284d13de3741)
(k 0x19a85a3f2949d4b050b753766c85033b54524e91d047ba3e76a4ea7a572d25690a528883256b0b2b31f08fde5ae64ca5214465a7491b5b527564a1374e94852b446833d)))
(b 114
(b 189
(k 0x35c8fb34df3451111f6ba2251972d50cda391e699aa41d1f4adaf610e96f869c851137dae17e6f3a4339423dd051f4459b55)
(b 199
(k 0x4b96246b4c6f3a4dd2224f579284d12c68294b351f088a5d62809ba6fa3e74a3c28d9a8091a6e9d2bf0b180a22899e237d9208897dbaa1245295e48b3259ab5)
(k 0x33541565271bca4a82c9192b0a3e37af2aaa028f101a4ab293ac2334df64ad441daaaa8de8f8d349d0b25307406c229e838bf2912619a8a518bea11ee92d7)))
(b 109
(b 194
(k 0xc94cd4f2d453d2369a167b99e5d962cd30469a7e7996212ecd4d48f1eca33060e12964d3d4741cb1214a327e3ed7)
(k 0x47ca37cb5c64854c7ca3444896bb4cb90e92eca146e822456a1d2bca1d1f4a4c91e44860ec5ace22af28fa85aecd))
(k 0x1a72b0bba3d052d48466a5688a3e4acf4ed0c16f87b47d11749ba20ebb47d11224a36b8bf504673a423627a0a42a14459b55))))))⟩⟩,
⟨⟨(b 112
(b 114
(k 0x286128d344f13a454894b64f956b5cd50d7548f63b8be289122458e699aae3)
(b 99
(b 64
(k 0x132c12549f3652d224f13fc7343c3a4f62d9e48b13e569a62d9824588b16d6ae3)
(k 0x1feae8ed3d4b47e9310c992248b1ec05cb6368ca299121164c9445b218f6871322da5a459128285087c930cc5b288f610f5d30d2d4748667087219263d824ebaa0c351d4152d1cc7b2d84f8ed425f))
(b 94
(k 0x10e5b86a447b4f52d08754a2c953fc2eb3986a7a0e760a565a8784399dfea7076968be3d84f8edfea1)
(k 0xf645b5ca117c5723c9725469810d5267982f93c4d5344e705b218ced348836b0487538e350ab43ca7a869867f93282a5a02ba2cf2cb3648d5381b4b54289))))
(b 102
(b 94
(b 146
(k 0xe22f93e289a2e531c1951f5772e47dfe8992215a511edf2d3044a9dce789fe96b2c789fe9ea5adf)
(k 0x3c4d73d6950906b7c9a66f9b27382db2c5134cdf78d74396024f8e5719bf2d11f699be799ca6c839b7cd94f82b5f2e534c9137dc6ff))
(b 85
(k 0x4fb64d13cce73541cb09338ee23e511ecf96eb4cdf)
(b 175
(k 0x17ae51126a96ae332d013a41ed5a5a9d26e9941ed5a659aa2fa346c8be5e9be448da9f)
(k 0x18ed946c2ce93c4cb3ccd517adf06b729be79868b4ccb789b24b50b1acdb71cf4569527196a4f9b2266d34f51234c891ad1e254e31d47926635a34be4b))))
(b 94
(b 132
(k 0x21d828691a4c992a90f26d9e28790ea7072b05f2879b2789a2ad21a438ce258b69e8f60ce9b4ca5a9f)
(b 92
(k 0x37c6d0ff159922f8e61ccf63595a1fe3b1e4ad4b47b1c656b74869b06ba25293e55a4a8f21b4e9664d94e616b7)
(b 192
(k 0x192a72447322cb70f986871adc8b1aeba878e33248b2ddfe5f0db4ca123586d866a91acdfaea1e1dc171adfe67)
(b 202
(k 0xd939d0f14e4d8be5b9222dcdb3dbe48595d1ddb68795a1ba6996d0e4889cd74e31f2db1eccea90a92f8d136d363b9a65a91216c6714cdd1dd4ecb1332f8ce5e8ee14e87244c973a16df)
(k 0x673a4416da85aba96aa44b9326e848aa4c1374d3338dd3dbe42d8ce4d8f6117218b6a71edba45a5acb10e35916968f6df)))))
(b 121
(b 88
(k 0x53b9ca9152cf364c332cdf22416cdd5492e458d66fa5a17c5b0ecdd1ac2d4ae6d9ee7a0a92f96d17414896199e9b)
(k 0x33a6ca733c891b64a8d6152bd29c1edc6359869b2f84d93edf32c9529cae6a89738cdb2249f354ce8b))
(b 85
(k 0x4a56e771ae6f86bb6cbd338ae4d99e8b05b97d527395a6992a6c97a05f6badd36619be679ec05b6ba6d524f9126a9be048b5d529b619923249f6795a870569e57a35cd50a93c95a36b4d6e8f)
(b 175
(k 0x16a91264d10d16e8b92d4f1244ca2d51a9b324d535c0ce9133cda478d7244c933c6726cf6ad09126de22dc9b17ce51b4df7ca5a9f)
(b 58
(k 0x12b26435e52a71cd3d32436d528b0ee47836ceea925c799f2719b28f9ea56b7)
(b 202
(k 0x1ae8b2250e3d99247aa436dae6fa7c3e50e448eea70db7c9ca6aadc2346716c8f15d162991219cb736cf6116f930c7b32430db65b33d0e9b)
(k 0xd332cbd2dc17a975393f0b354df116678ae43894b64cb34d0f8584aad5be9b))))))))),
(b 102
(b 66
(b 202
(k 0x1dd112d442cfd77a06512049b39ca4b427f9fa67873946b23f4e7194cb8886ac0d11a09b43c5027ea1e5e8fd73881bc682bb282af)
(k 0x565417fa5ac2a1c8106d43812529ca354e53c5762d4a588db4af1094c906a29768a85dd25fe0f27aa665a8892ccaa8ab69154456d2d5fe176b1294369f65a63))
(b 70
(k 0x891f4f501f0ecca4f90258a2e1ef5984bfc194e75b43e84a643bc8942d6a11323739762af594547d4b5fa3fd2d848ef43d0939cf1102699ce5dc0e82dd)
(b 80
(k 0x162331944725c7f94688a5a048b13bc6528c83206c09fe96a22519e8ec2ec51048331449ebf49b28eb2204cb146521faef28d1f0bb7393703a0b7499)
(b 86
(k 0x302889ca57cf40fd410de7add264a694114c590ec9d3d41e682378e9812ae7a57a224b)
(k 0xa091c2888e1cf471b47d1d4718e8ed31424368a66784f4da388ec8927b74990ffa090907f9b40227a122f0ecafac9ea8899e4b)))))
(b 98
(b 127
(b 178
(k 0x2acc71fe7b85b2244f2acbb78ac4176f1245294ec9edd02eed6f13f4b6cf)
(k 0x77559766e9363795e448247e8aaa3acf3c8868886d3c57620d562ec789ee799e4751fe79a24515e67f90b445e26a9b5624b))
(b 226
(k 0xfa9b1dc752ac83194791b4810375d9562d8764796228836ac53733075c34f7278b1679360a2b13bc394966d06d99bdd5709103628afbc45b5d9364a54740ceb58a5e08999a8e8fac51325deee7)
(b 215
(b 99
(k 0x43078ac49e55a223799f0d)
(b 155
(k 0xdd789eec508d2d89e7b92e1e2dd25cdabb17636aac57d0b788797b9d61eebb51d5944606b1)
(k 0x5dbc50b4342ed1a3c489629a654923333cc1d67bac50b2449e3d4f73c59e0924b434f71f557090915d8f22d986859eefd)))
(b 83
(k 0x51d128fb151116c778ae888b6445ceb105793e1a9b10977a1a8e906ab)
(k 0x792c41337bb9d0927aed173947aa2e1d8cacf1092baac9b06abbd62698b648936444ab3149126caf8688691e572ecc51943bd625d92215c6355c245d98a54bf40b7295d92258b9c86a6ca383)))))
(b 86
(b 108
(k 0x11a6d2443710c659ce859ca1b5ee7e9ea4b1ee5198a3e9223c447de33f0dad52249158c34779ee0cc6328d62c3)
(b 117
(k 0x1846d535627290c634f5112441230da08739e3413b46e84b741e2b13763a206372450f08fa0a06dd3f52f07395e82a521e1a3c48f204d73bccb3f439dfa14a875445778d067a5b)
(b 111
(k 0x395292823ca0619679448dca31ba0f7a0c751525a6a1e27b9e7413b4e732e1a430432584315c8f869ae658739b4b711)
(k 0x16c14b1d376820f742986949ba30c8c81a1a6e9e49112f4f61b111b81e31da0a9478b749eb94b6c5))))
(b 122
(k 0x428de269d0f721a3c8725c519031e6819aa7790d1e43ac43bc6d43877218a64e94657a6c1de63225623692e29814e2f131b4778c65189611f033bca319ac4eeab)
(k 0x4f0cf4d85d93c9690acf259bc2b2443692a428969e91a4f9ca528fa4d9225b)))))⟩,
⟨(b 117
(b 127
(k 0x93b6cdf09d3c87b434997b9126da3ae13b437e5644a0e3e95f76bc43592a519322549126421a532da7512e7)
(b 147
(k 0xea4dd1ca3a1ab39f6a9c1d2b08b7393a6a8f2a3)
(b 155
(b 103
(k 0x13d254f73b4ad36cd5)
(b 95
(b 122
(k 0x9b1059f96cfb1cc8b)
(k 0x458d613b438de5b1126b2bc4da2e7a4c8ac12d3bab4a5434652d91226c4da0a2b96c770dd32b313349c9b09b20a760825b2a8db67b9a0e48816d5a774ee624b93b1f57b40d3f26c2255e4cafe8e7b))
(k 0x3591643a6d5f2a50953c44cec439b6267671ac439948d4d9232714f435524c9664b9164880834b9ec751f4cc1ed7e9fa06998caa2d1d3707)))
(k 0x1ee729273c41327d5fb55293de0e61aa4eb))))
(b 99
(b 147
(k 0xe798ce44b666808c3a293228de32b216789464ad1147ca373c744ce3e5a986549ce39cc3519f6f7)
(b 127
(k 0x12d3d48fbdd3f4bd0947451a3e76bc4a9)
(b 155
(k 0x13315a88aa491225033dc23b0785a8e8f88ec7e0a2831f7bacc23b5f459323db3c8ea5eafa8e80a3e81a0a7bb0ca3)
(k 0xa98f9c2f7049e3f0745cbd54a0659b94a33c444586599c28192e67832b4446acc6b264ff33c3dda2c325e3e51a16f3))))
(b 105
(b 147
(k 0x658da328eb1f2f4514041d5ce3c9865ec440faf761861a2c7f35926a3)
(b 127
(k 0xdb2723e80bc4bd091a032b7ab649192a17f271fe8e809e276bccf736c0caafa39d680a264891d30c518a2389228b2667618755245eee7)
(b 143
(k 0x8ea942767a859b651cdb94aa4222872da1a969fe94acc4cde64aabe5682fb6c2355e289fca3a3a1680a2ec3)
(k 0x33ceb2541ef1f709cabd234b31866797a8589551cf718457b6ca52f552f31d605b4aa8f3d5491a3a875057cf52d2da54f7598bd194996794615e952f4a32b475032abcfe5e91a548be7bd1d86e7))))
(b 120
(b 82
(k 0x10d80a8e859cae73ccd912e4a9123dd466d9224cb2c28ee72a8d5809e68b9b22027f2b4db72889364f33caa44754a4c946df)
(k 0x6ac2cdf28c3f8da44a024c9466faa40fe53519322246d3dd0157b2c1fd524c93e4995acf))
(k 0x3fb0c7b57946e71014f9ce61b2c116bd2446d5a93249873a24bd4e81b57a46a2d3e1b4f737cbd2248f9127f0bd729e5525681bc796f912f74744f2b46d36c9135439e3a96916549327f9fd46cf))))),
⟨(b 141
(b 109
(k 0x7794add3d21c78a524caba86acd2d23ea391e4294ec30f15886d21444ac61f0b21e9e9fe5791e132b326c932a48523e6e26d236089eb245b214f6f9)
(b 144
(k 0x2fa2c7b5d55265cf4b12640675baa50f1dd262a5323dca40b633982a92d49f459620895896c9f3050ec3)
(b 114
(k 0x1293b8ce45aa4769ec6b2640f31f3e53d5492d8592e95a0e8f02a65243769ca83932b3)
(k 0x45b2c4a5da14e994f4b5879be96a4cb130c37dda2b9662ccc34f50e5951f3e4c34f5298282c6aac3264ff4b5051633d2aa7fada9eca61e9b))))
(b 121
(b 144
(k 0xb6f154cf46721c78916cf1ed2d0874d94e659b2c3)
(k 0x95689cea72c40bea7458ee589663daf4c90b34a85e1a2952f9864c87e33878a468b7689ea0a5b48cc343a6c30dce4c8ce3959e3d81ee16e73e46b4d992ad))
(b 133
(b 111
(k 0x1074d9028fa847326457085a856eae9fe35a5a8f21c15b7f9451e2d8ae43b3c10f85a6cbe6585b43a8210b5b8d7193bd1e96cf416c9910c8b4d97a0da8f22c775ba5ab3)
(b 131
(k 0xb742a16879ca969fea12b4ef)
(k 0x3b54742c36d523c9a68799611f19414932042863249a0a41566409e536f1216539b620af14d9864a8498b4b73646d1d47b2b4bd3bc9550a7c91996618b78f9059ea16e9)))
(b 125
(k 0x3945b9191e47b43d3665946f144cad08cbc5367796e3c4ef2f489394b75095a9f0efaea7a569325988f5bba48da161edbe77952c9)
(b 153
(k 0x47ab423d5a4b8a2bd21c9b204f12d4b94051310f8fa5267885ad5172051f494e75090ecd)
(b 161
(k 0x1da4398630cff50932cb0f2879426699e4fa4c27d191e4991ec5b3b5636596a69a1e1969f364d391a6c42da6b7162539ce4f96adb1363c94e9d96266a16ad)
(k 0x21e8f3e52d3248126c1decf669a6619ce21e56a5acd39e166fad4d9))))))),
(b 122
(b 117
(k 0xa109b95a0e8ea1ca32742850f0901bbe4894c8e66f)
(k 0x569bc1b5366d8e62c4de9891284a1c9d16a6095a5883056160537038e93a1ec8940cb10da58a529791291b06122b4de7f02fad51327cba838d55195aa1))
(b 114
(b 102
(k 0x51c4d4f41d6105f5dba49b18d1fe930924c4a4eeb09468386aca4c72ed2d2fafb31)
(b 82
(k 0x5da5b795254f0b5519224992e4db243296a4da36e9293090a35f9da83cc45d93b3c4df35489328bb395366f)
(k 0x9328d1f3e489aed0925c7f0991fc7e2a4bb354de1cb1f3549749d943554a2fd1114cee748df3f8b8b55032ece937d449596a499465f94a4d8c674a12278be3f84daa49591224936bb37cdf29)))
(b 98
(b 117
(k 0x8d2947b13cad1dcc125c892741372b41dd2871d2444bf3a453a8874dc51d4444f2fcf65702bb88a63e652748aea254739d9e6f)
(b 132
(k 0x37962ad037ac5ce4995ad532c41dd23f96284b444054626e0684a22c1)
(k 0x36db51d6343f0a6df32c8935463a3e5f9f2819110fcbf6a997510688acda44a228197f290ba689a66f922206f93a52932cdf4d9aa26cad354d3224913949737cb931d927b0a38e9968498e989d2a1)))
(b 186
(b 82
(k 0x2d2a128d8114628ea24f95cc6982b8a1288b02b6ad2874a4545465494a5d9bd31)
(k 0x768fc9d161274feaea846f2ec40d4a5893643c9d5d82edf29d949961694ecacc08be5dd8439c7e4e91263a8d42889ac87))
(k 0x192b29be2589328d07131bc9018492d42524471bd9e2e2b6c05033ec80a8b7952513113a0cc4206cf4d9766f4442847f2fd91b2a2219e50c04d326cbbb8c24609be548fb2fdaa5db24f72d)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x100000000c0100100010000000000000000000000000000, 0x40000000000000000000000000004004104d0010442008400400000000000000000000) ∧
ClosedState 279 (0x10000000080040100100400000000000000000000000000000, 0x40000000000000000000000010024024904d0010000000000000000000000000000000)) ∧
(ClosedState 279 (0x80000040102100400000000000000000000000000000, 0x40000000000000000000000100024824904d0010000000000000000000000000000000) ∧
ClosedState 279 (0xc0100100c00000000000000000000000000000, 0x40000000000000000000000008025084114d0010000000000000000000000000000000))) ∧
((ClosedState 279 (0x10000000040102100400000000000000000000000000000, 0x400000000000000000000000000248a4904d0010000000000000000000000000000000) ∧
ClosedState 279 (0x80c0100100400000000000000000000000000000, 0x40000000000000000000000001025004104d0010000000000000000000000000000000)) ∧
(ClosedState 279 (0x1000080c0100100400000000000000000000000000000, 0x40000000000000000000000000025004104d0010000000000000000000000000000000) ∧
ClosedState 279 (0xc1100100400000000000000000000000000000, 0x40000000000000000000000000025084104d0010000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x400000002001040100100400000000000000000000000000000, 0x40000000000000000100100100004004104d0010000000000000000000000000000000) ∧
ClosedState 279 (0x400000040100100400000000000000000000000000000, 0x40000000000000000000000000024824904d2010000000000000000000000000000000)) ∧
(ClosedState 279 (0x400080040100100400000000000000000000000000000, 0x40000000000000000000100100024024904d0010000000000000000000000000000000) ∧
ClosedState 279 (0x80040100100400000000000000000000000000000, 0x40000000000000000004104104024024904d0010000000000000000000000000000000))) ∧
((ClosedState 279 (0x1000402000040100100400000000000000000000000000000, 0x40000000000000000104100100004004104d0010000000000000000000000000000000) ∧
ClosedState 279 (0x10100000000c0100100010000000400000000000000000000, 0x40000000000000000000000000004004104d1010401000000000000000000000000000)) ∧
(ClosedState 279 (0x10002000040100140400000000000000000000000000000, 0x40000000000000000000000000004004144d0010000000000000000000000000000000) ∧
(ClosedState 279 (0x4000010000080040100100400000000000000000000000000000, 0x40000000000000000000100000024024944d0050000000000000000000000000000000) ∧
ClosedState 279 (0x400000080040100100400000000000000000000000000000, 0x40000000000000000000100104024024904d0010000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 104
(b 90
(b 66
(b 113
(k 0x214512343feb23a93a8e8629045746ca221bbcd74443c8a23a8ae3eabc18a5e914f21149d3a8e2bb)
(k 0x9e91a9493ac5079818ae54b44bd13da0952d70e735ca27989eb5c633f4da4e95ec109d479063297a4a8f56b8ea7e81bb4136a448518441292879e2209e4aebb))
(b 146
(k 0x292c578a441c4a358b44fd2f41e71744862b9c6d25465819fac1051628a3b14a137c437784a626372851251ad416b472288e4e8864182d4eb4739c83204c636867bf4a49e258a074137caebb)
(b 186
(b 64
(k 0x1deb137cbb07cf716d999be85a3f115844cd2260a923162e6fb3caaa1a9ea3e879faa3a027f9ef41)
(b 91
(k 0x31c532d41f13ce704788a82d7)
(b 100
(k 0x58ccc47a099e8300f9948f2d576699826b94c0d86628a52314ef1b46e73)
(k 0x1821f45d0b1eed710394a16b513d68a167b96a6b88bbd4f12d4d73dc67370e615881ca4df2c5175068e2047323c374190b4cdaf13))))
(b 86
(k 0x47976218c6238af0d0892ec3e4a5415148e318f1654cf504af3d02c4672915c2ed03119980aebb789a33d739ae394d73bc5d86658a7250bc5013ae836d)
(b 56
(b 226
(k 0x79b1cbd304e52ec2c5d6ff06d5d9526088d9446d15cf33bd625e8892ecbd244572146d3cce733036a45e2252f55d9e680b9c9da2269a2a5d9423d4333cca194881bbdbe809d6b5)
(k 0x129bccb47ec445733cd70fd7a9e64456a6bcf54116a113373cc75399024693aaa83e1d82ec89588da1890b330bbaabf5fe16af14dcff3f446d6a739af130ffa096a42876f39ed650d))
(b 46
(b 226
(k 0x2d4bb3041ce662ec255a9cf2935c3c91a40a842d576449826bb7c5d8bb408a2268aea78bb739aeb1)
(b 216
(k 0xef2d4d739c8dbc4fd292f3046c0ca12c50103ba4bdc23f3af3278f7224bb17644ac4e72d0bba08e618a60856662edfa0655dd247d28c512356aff)
(k 0x267850b5948fb3d33cd710b4a7429599e8885aa24fa80cb541)))
(k 0x2ba263cd548d35cf314c29a02789ae7985dc4cf335c9e277331b4df2d4af6d1e2299e62ecaf3d)))))))
(b 98
(b 155
(k 0x2527b982c5103ac9aa489d6b12846ea3acf075ac61a96ab2aac443750d25c8a8e906474aebb)
(k 0x2eca11b4a92e48503798e9213c9d5563a968ae7985716cff3cc2e512369de5d87eda730de22345aa9e68e94267a1a41c5c4759e11a3b27489628ae2aa5743576fd))
(b 102
(k 0x144331b48d0f1a49de57a0c5642b438470ec4b912333991a5abfc0dad327906689761de44ad4bd0b522aec6d31b740ff39a447d25483214792282eeda7339cb535caf898b52bde635d1a5b)
(b 170
k0
(b 86
(k 0x792c4d7314bb111398da0bb73db50f2341f2d91133c91a225b0ac7907cbb9ec74330911d8b62226d39ca32256218d4ed05770d08973902628b648873c0c8910d9e7e80f8b7490dd8110d76dd)
(k 0x244315223e92a5d90a5b0acdd))))))
(b 119
(b 90
(b 117
(b 127
(k 0xb24496aeb42c096794a8ae4e8ba40bdced1494aa66a9879234715a8de1ce792349d1bd22fd)
(b 100
(k 0x314b6752041b4751861e6ca0c6f1de209225a9033f4f529a02395b21cc812d4fd7f9c49486e23906890f7969ce7e9fe3dcfd4052b4550b9787ba5c891defd678ef2d616a3a6fbf5ba65)
(b 91
(k 0x84cad629ec0c73a670b099db52a398eee51ca2b8a632a169d9023c8e638ad450a6695a2a8083cd5d155067650652fd)
(b 199
(k 0xae910cc3296a19a843dcae6b9ce5aa54759ce12265808de6f85d1bce720dee97)
(k 0x3ed739cb50651e49e198e7093745b03dccb09959ce39a023fd013de82471bc589063287e99483518b66f81de568093d4120d2a5596d42483405411d6dd4552257)))))
(b 89
(b 127
(k 0x202eb3bc791bcd7)
(b 100
(k 0x244831bcef0488bcc62b8a65586e2586662994d7)
(b 163
(k 0x252fd284b137c31652589433339c3f5fe283498aa168fa06969ce0254bbfc589571528666f7)
(b 199
(k 0xb1244e5202d72d50b141589ae948caf7141589ae7a8b135c657b95633075ac5564b98a6b9be57)
(k 0x2d12473204ab244e5194a12d42860248b5c28cd77b9be628da40562405221224707c331b4652c55657)))))
(b 103
(k 0x27491424fd1fa799eec70c57ba5cb51e439c8da493ad7)
(k 0x394b532cfd28495274609227284898e952b9421fec123c9524459394a19b8d746863a54c135ca11de2d8de9165858a162cb449140cfd3941bb1f4095294922c14e9b497))))
(b 102
(b 146
(k 0x10f7591263c24ed3fcf3089809de858f279ad411277809065a8f2859e6cb1e64894636a5a3c831c04e5234797789d234791d48318d76fd)
(b 170
(k 0xc691194971e43e8767e9dc8d32c369223e93a5883f11c3cc8d99a12659ea4b4492e73)
(k 0x1fae53cc112f3276b22342248a79d64cb274e69499e2f85a9f4b72d09125c8a35d1a234753d47d2d4971e411c8a4e9cccb09dc0a92658ca778cf2fa0c963dc9f1e4912d4fd1f4cf32cb71d)))
(b 86
(k 0x4bb142d9123693a4889d778e788ac4dd13a05772a548ea74912d8e64baec72a0e809fa798b610925bdd033d63a39b3c5191a1facf2c4f731c9648858bccfd525073b51d0ee1a3dd86ab)
(k 0x1032a4e64fac41628f44aaca3274dd))))
(b 89
(b 169
(b 90
(b 127
(k 0x1ce4d5d8dc4942d013bcd721f1713d6b9766d0bb4eb7c15c2a378a23ba7a910374189e3b8664e82d45e7920c96a1)
(b 100
(k 0x19556c12ec4cd2930d15a4a5a1956a3647d18cc34367650b14a3)
(k 0x80aec7d28c425be99a8ac531cdd0bb87a0245cb5548b3d04a145cf751c574058a3e9bf1303ea858e0daab608acbfd414353d37d01629baf3)))
(b 102
(k 0x62c4ccf394b531c731f4a4b2c2ee26658be8493b2d0658998e11abb37c7d314e525bfc5d9e612d969918e0be2ad645320d0121d9631a4606d95b2c8d5d9cadd)
(b 108
(k 0x2741dca641b0c8f3fd0d1cc1089679a1a4e81f43f55434ae99)
(k 0x20c96319e4af1ccd70e657906369221e49125c5531d0110ce54cb148e90e2926d43486922dd419fe318e6374370368de5680a347344c3799e6390639b2d32bb))))
(b 164
(b 90
(b 226
(k 0x898aec5344c72ec9d194629ee68a4627576e7099a9767a4a264ec240ca335589d94ad40cd1548d474051d558a4cce22d7)
(k 0x1119bd15134d561595490ff94afa679ae8498c3796a8e9ce849ae23aab4b5111f6275514939cd72884ee66949462679a2b3d))
(b 98
(k 0x2baaca101bd56269ba92798ae2223733eda731554c43e226738e99e2c4de41c5c226d558942379764746f5546367b9c28e2bd551321c4ba493a46943090a189a52177134446e20c6f5559ecb)
(k 0x12e73424cb41a2e4ec744468a2d4d721c8339c0fb2d092763aa12226a97615996ff0de62b4213a5f55a7ac3)))
(b 127
(k 0x3c99e9f2ec733fc911be4884f444bb1e46d5898a990c7425324044b4f5fe5d9092ed013c5baa12367fa66237094058e54a16799a23fde28b)
(b 176
(k 0xc58d91a992ecaf18a58a2c2c63759274524ff12d1d508e62d4c74598741142258c74595e3984ed553744d3246b3c114a13990618f492349d4c83caecb516d2bb1d16ab)
(b 113
(k 0x25c74af30c229e67b93a0f340a845728c45274ca8b10346d425db748d)
(b 183
(k 0x9fc1c18b4141c0d2d43cff1755553d259867faacf3)
(k 0xbb284419628b2bc730f39e986399ba8f13237542578865580cd42c52a5161139593a79a646293a79a2d1e3cc994b51530d130aabc6271d23a469867f9161764ca84c322d6254db4e733)))))))
(b 178
k0
(b 159
(b 113
(k 0xe503b8e879b948ea5b132d93a8482da75baa131cc32ac08e9d3165255889aadee4684eccd294f41957665a2a75a523191cdd4884eaec511e542176952a49d4a44b6264ea845097668cf4b68b)
(b 137
(k 0x72a853d28ca932cc70574ca823fd1e61a0230e123fd1140596b1)
(b 125
(k 0xb14fb7473052a4a26799fa156b11e59699028c24f35894622f1f4f5e222af372879aa4a3245fa8b)
(b 117
(k 0x1bb331ba998abc4e0638a4efd43c99899cf4dd284ff4ab9414189a7a5b5084ce264e9944d23ccb11f3d458a120dbaf1)
(k 0x9d2c444e668d96287a067e9ca9128c95133399d69591e798b11e467bf53d162679baf165a7c1334cb94a14f84cac4a1244cf28d3d7892ad1)))))
(b 180
(k 0x2c5aa72a645d96a6b9620a33d5b4b523a2c3b03ecf5424c96caf0bb50a0c6b9ce35d335a66e7eaaa2af3d8989ea84bb2bd971d)
(b 132
(k 0x1cc2ee8a8494650a2d4d11639942438b69920c4b6265d8ae44d066585725c913455f1d)
(b 110
k0
(b 108
(k 0x5f30c834f477089c7606a4a6408d8ed553d20e062261f20d461fb1d20d6d1eeb5425768b)
(k 0x1326d28d8a474c320d62489769e87eb4c8d2d49d011d2e6516d6abb45818b138ec0c69a8ccb089c75ae5a93a65aed4329)))))))))),
(b 194
(b 177
(b 184
(b 144
(k 0x22c6b97e659ed1708b6bb0c5e8d5b2b3f6b91a77aca80a26a1)
(b 120
(k 0x43cf5392dc6b2b47b9a2639ae4f95a8f06bd64f2809deb2936a1)
(k 0x534952b5331ae739b32b0b16ba668db2a66992a6c3c4d91e5996261bdc1a733345ba659ce89827e7e3dad59a2c2d5c3d33484c744daea1)))
(b 174
(b 121
(k 0xbf14edb4acad2cc6cc4ccd159bf9ee30db69c97f3f)
(k 0x15977cacd12b4bf44c932cc286e26d96683a26958339429b36c9f2b4a92248f2ce7ed71392567a56a561acad2dc1c95a4acac8b23c15a65624ee2dcce47a4d42cd))
(k 0x324b77b99d470bf739926999aad0c1338899e85856ed7152c12b4f6db0508dce52fcd12b4c7324c1c490e21c32e7a6f9872b0c7a395a256b566a86b217ec1324a16dbd571)))
(b 147
(b 121
(k 0x14ef721cc90f6bd3b4bf3d40ceed539ee5fa4c22d467b9663c8e67f87b9c23298e6d43891bb52b1415ebdcf69b)
(b 141
(k 0xed28490a3e91a1a83a569b097639da9585d25cbf1dc8b23c8d5aadc5aa563ca32e1)
(k 0xbd2c4a736497374c909b2c5fe83a0a869bab544c12f4b29c8d1372b809de1ee95add193bd926eb1c27e027a91a6e8f28294e89a5621cb322cc323d62e1)))
(b 127
(b 121
(k 0x7a94f2335cb10873de0a8ba46e112b829ee9b2f44167e3da264397e5393adb)
(b 141
(k 0x4eca729687a5653887cf5127bc151914658b84285fe8794b56d2b82a6c4ccc24eaa22328941ca3509322849f41ca32649b4acf6db)
(k 0x50cad3346cdb06da85de8ba471338426e1a8998e70b74f71ee2b24f97af7246809ded13d49750b341b7336893e95a364d85aa3eef7b91236cf551c1366ba38f2be932459516dc14f7435c2b1)))
(b 122
(b 144
(k 0x1172c4f739d1334cd9395254842669b6091a4fa2669845cf5af05)
(k 0x136c195c15013dd4720251c9b394a7344a134c4acad0f942d782dc406b8290e9b2b582509ba69851e0a87b851b3fd1358844bdc26e1e9595b051edaf591ae146c127aac912d78297a67))
(b 187
(k 0x202d148cf720a8cb9456632d726672a2e91a267f9eec1101589367098e69a2e7b90545cb13dd82227056bacc3965699a269195a7b882a32d15884bc14f72f5232b59a6e891bfd051ff2b395aea1)
(k 0x22e5893e4da02d1234d93dc569620f6e13b536c113b4655a7b9dab8845abd3f5660ad7))))))
(b 159
(b 170
(k 0xb5324bf26ca713ecb224d92b44e93e49a56ad91256b342856a56a5259b941374d919ee5f8506332346d4246d9280b1c21e8f966949e56245a02919cad1)
(b 174
(k 0x285630f37cb3266b691a4fa16539d25698e66a64ed1c290a4e63a161bee1404cd3a50b31cd74d10b478ce2d48f3a4bf19c5f509da4cd66b719a87870ac50ba2845ac55e1334fb2cdf34ccd31ddb3d)
(b 164
(k 0x1676d37d0b32c2ce260bea185a026d9975d02c56a35b2c8b1eca92fe268799a0b2a86c6e93350f36e173d)
(b 184
(k 0x65ac4b7065ac61e6f96667db50142c33d1b85a4e15b3ab3d2947d0b17cb387d34ed136899a26499a4f98e7285fd8d3336e173d172639ca83a265496a4a545859bedd)
(k 0x9ec1c264ae498f65b94221ca124e7b0b1133dcad3461e8bbb501)))))
(b 131
(b 114
(b 102
(k 0x43cd146d233c47293e9195af907940a02698519dc813c44911287a46796b881465cb1f20a119479748d19c17ef53b8ce93b2828c649327c39344be3a4f70b)
(k 0x2c4993a50d2d49f10b2655a4fbe4a3254395023686ba3ce53c819d027cb5cb5769051e4478f2828cf2948dee1028907b9ddae932643b4ee8f5692aa9))
(b 109
(k 0x464f7414d32d4ff10b1b5aec945c4c9054348caba43374d347ac42cb1987a468586b9e4d319cf742e0a7a833b5dfe0922a9dc7919cf6a1)
(b 119
(k 0x1630b28c60bdcd127c0b538a2c7b27cdd859fe3fccf4651f42dee4043cbdcb12330b395a2a1)
(b 164
(k 0x116b12d4cb3fc7f8aec2d6a4093e1cf3d72a84d1)
(b 94
(k 0xa30ff68a848b324cf34c1fef765ad44f5527696a8597e579d292a1ad713d578850576591e994f465bfd7e769a61e59e24a9ee048b04b8ecb52fbfd0b3954305)
(k 0x58a1699514ed4f4ff13d47dae85a2cd309960b3c769469e916b68674c87ba3ea697dfea1))))))
(b 187
(b 170
(b 141
(k 0x934f4bf4a52b1129da463e6530f304285795d5556153dac85d6569b4ecad0a15ba7cbac8e5319123949826191e3054695942b58934f5594a42d6a14bab695a6cbe3033d46447916a5e14a33051305)
(k 0x60c8cf718e246dd2c501689e2569ef33364919ea8c98268a0a95a1e7bafc2464fa85ea6e97a87a0a589ee2469b41582cb))
(b 174
(b 202
(k 0xa29da1ad624fa4e89b44c7384af0739ad4e5191224d3626ca3225165f8a39b6a757b042b70215ac39998e44856b9e8a1cb8187a564cd2334d6b31c2f92644b326da2ddad7)
(b 210
(k 0x30a80b449f44cf73944095a899eeb1384c0986a2aa259849c3ca336d1905b40946a128ab3142a2cacca2ce26d70e94cced49cd61472149d867c966c1)
(b 226
(k 0x23da535c594b323daeed09fb9d5544e8a7ca1e7aa528b06bb6ea21aea1464c1c0966958d74acc12cd5e99)
(k 0x28c1466b6ba848f133a2acce524c6ba325895e5189b2b48736d822c4d71af2b3948f28c6d936959ee56b073ac3))))
(b 184
(b 210
(k 0x2fcf138435e4e70b6d1b3dd4104dc857e7397a67a530b0f185a82709ee2536517c3a9667b2fd396b9930f)
(k 0x15535dbb2908dd165264ad69d97e80db50b5d5591415667646c5fd94ad39d6b5d52985a2f3d))
(b 164
(k 0x2839d45d014ad0b3046d96e7c92580a56609876d12baca528b97e50a26a09675d0bf3a4a8d652943e16a08a72fce9504db0f26dac4b722ce534e273d)
(k 0x1bb23484568932dc8942ca129c6b485ae899ef0f4f45056e7ca52246d706eb2da23c523374b30ad549424badc6dcf52b6bca61e60bb4e1)))))
(b 201
(b 89
(b 127
(b 174
(k 0x1e28b13d6b9d24f96289adaa6bb4a1304589826ba6641ca31e4c1869c2266359e9ac1ae5d8792a6d93e5890e60b0c43d624f942899a221edb285ae4a8b160a64285ae58a269193e59982ff)
(k 0x53b744f54e7f9a6d749c3c9f2c443562e13049ea160b1b5b5cc12fc991ee1a83a02db))
(b 177
(k 0x73b04bd050ad502809bad32b49c93d87a8e9b9b6d7)
(b 132
(k 0xa799a026cc14bd48cad46d0f44cf7394ff384124f72ccff6cac409958a55c242a367f9cec1)
(k 0xa7364b11fe999b6214b1879b2d722cc13942c5aea09b270a4a8daba7a9fe16ea91c2b13049599accd310168882b94b5344e9699b2709820db58c645895299c15aec3))))
(b 82
(b 109
(k 0x12342b44d92fcf7394bd304c93841dab7549b261a427f8db3a4ed3fdf2d7)
(k 0xa1050aa5ae3c9a64a9465cc3c9f304688cb2a50b304a33e5ae3c9ca5c9a6db051b059e5f9eae11168093e769fe6e9a63dcd150af4192f73856a69887c2da272841cfadf10f769b6859eea934daeb7))
(b 110
(k 0x1e2cb3452933d233dc5f9169eb5c60bd4345e229d0d4f5296bc3c345622a5827c93e152f94f50b6bb6c12ab35397e67886a7e7930c8b36cf558b842146b9e84997ed733e1a4c986ad)
(k 0x14269adcdb43ccb44ccf2f45a9ce65bdc116df5e9ea6d95ac11376fa467c87cb2ca16d850aa48f2cd5ad7067b0532869be43c9d3741e60a992b5627a886b2ca735ccf4596ee1))))
(b 110
(b 222
(b 178
(k 0x76ca41e2d748cf734cb5305da49a17050a3bc53f3e5ae6798269ab46095ae10e158a46539ee74966105b4ccd3d3e44da47292fdaf0f)
(b 174
(b 90
(k 0xc340494986339b6f11626db0419e1e7ba7e9c9da439b6d7)
(k 0x6bce4b1274c11625f86bbe4cf4d8b132c67304bf9e9ac875b4378b60cecb33ce134cd72ce9a17e3f33c35c3e74a166099efa990218cea737936c3))
(k 0x30dd30f10b94a2ef5385012528099e9e86dcf61719)))
(k 0x344e103ca2ea737d960f2b543cad4bd014d9b62530f36c86a86899864bc15a6f13dc15a70c14f5539b6c1013781a6c3e5290845acd4d06b3b4b66dcf41cd3645b0e0ad7))
(b 222
(b 178
(k 0x36df2d746c82a1e9196e56bc4cf1624c95ae10e18da42639aef7)
(b 174
(k 0x1f2d7384c73043c5966b9bf3d1e2639ae8b3dc48e525a9ee70adccf0cb70a464f95a7b98e19ee1609a6142f936d293dd2b6ba642c5e25a91a7493e0ee35ac4db33c6729dc2c3)
(k 0x236df31d2b35cf7385210d3639297ba470f)))
(k 0x69c4c20b4737d4e6387131d365b93e6d98256bc44158253a1a1b6cf8093e6eb8428ecf609924f86eb7e5274bdc0ff80b7ccb4f6326d8df22d292dcb3544993e60ad7))))))))⟩,
⟨(b 202
(b 159
(b 131
(b 117
(k 0x26c1d8b635a1c6f22c9d10e5296a3b91e1d2b71ad435d0b526cb676a527a97e087528d6a1254ad23ced74d1c4593a479124a95a5b89b2dc7742d433106b4e8ee1d2891d4814c5422849b1bd1705)
(b 137
(k 0x4797e9f1212d902568ff4f8ea44a844456e45a449509d5a91eb1)
(k 0xed0b2308da5f9453fd4f3c5314da3a8b91e99a84216ed4d96a204332f49116cb11269f21c2da7e45a228904fc2cfa2047b21c6b44a6d42cb)))
(b 111
(b 99
(k 0x3ea84e52ec690709add30b08b3aa163e8a6678fe47ad44150e4e91e0fabb32cd6378fe57a1ef1)
(k 0xb514247a1f110ff47b94cb0cb98942db06b4a8ea429224e91ebb07f50892329022751e4f95e5e9668b))
(b 101
(k 0x5f916cf07d74845ba4674992a3aa3a5e8daa136cb71da1331ac2c89266958e14ce1681a840ceb33d90e459262dad5d272843ad46f22c7b16c908a396e2245a523d85f1ee628ea85e29b)
(k 0x4dc14913fd214752945c8f14b4d95a898574fa9b295e29d85d9f49539cbd2dc4cd235a9125ea7e959ce818309ac4f22d4717699ad4d378a6ccb32ba4a1))))
(b 161
(b 174
(b 180
(k 0x4da9699e04e906b3a50e5099b5d43d510a15d8fa43996879ab45)
(k 0xa119c772946f22c5094a43a6c9d1520fad739cb92a4ad5d93e588bb2c47f57cec302a14d922262379179d2743a5422d91637e0576cd))
(k 0x6b5dba4d523e86962e13b51116a4d92258a1a65a423f9db0f0aeaa5364b976929ae8e9dadb045b3495ba52932d76176b532d6202db6e6abb2bb0b3a4d3092e066a88a3e176db94d1d36f5))
(b 156
(b 149
(k 0x19e8f9129b42c91284b1)
(b 141
(k 0x2ce0656a6ebd14a0cd3dbfcfb485335088fb02ff56997230cd42c4c54243aecd32f4c332dff05)
(k 0x105529665492ebb24cd323d1722cbd2dd0b11295a0a4ba36858ff66a6c50858e3e6533517305365b83b54a4da0b233041ed4a458de1ed5af52dd76e7)))
(b 164
(k 0x1b68139db24daec4ecd90bf3651248937231d48b5d95285b349f38457ac4d3)
(b 158
(k 0x13b054b49b6694abb3748ea0aa0a1e10fa0a168e95e9b355624497ae5)
(k 0x2546d35c9f22549304dd15e898bb3958226c5b95a4daed2b45d9a13a9b224cd1edba043cf650a6dcec32250b2ec8534cb132ccd1bcdb6bbed1d))))))
(b 192
(b 159
(b 131
(k 0xff09b7b8f13fd0544542cb16eb09fe8ea168284dbdca12b48f09b7896ab798aec2c3695b5497f8b0a63093d56e88a0ad5)
(b 111
(k 0x22c992dc9d4744256e43e3a5ea5ab30b39696e749414b4b71fdff61088bc6ba969fe5ba3b492ba4c95d5ba124790f8e845b549b2848f2ddff31)
(k 0x13355574ad30cff47423d5a4c94a0b35a9e29b264a52dcca50ba42f59e474955f916126aac254944d313c5425c96e4acad3c50b2544792a8ead4db0e97fa3a82a122a23dbc51d98a85369f)))
(b 165
(b 131
(k 0x109414bf2948f35cb13d45685b528f67a916bb16a93824d16b54752d22552858fb43d966e896c2505508969bd1e9b29243555574e921331524f541552225092648f2b4426c298a1e9b41576b7)
(b 111
(k 0x40cbd0bb93c142ed365bbd42f53aa496ab084261aa79b4bb525532d12e579aaa096a6589b5da070f)
(k 0x26d6ed905bc25526585daa536f14b4bd142379369396a78a06dd1226c99642cf12d4894d9b6d71368f8a0af5092d50524d5278a06c1)))
(b 161
(b 144
(k 0x6f3dd54af63561525250af549425dd745d9531d24add)
(b 179
(k 0x10930d055845996e7a8cb458f6889876d1671d374589ae90a0a669ba4884dc14a52dd770d)
(k 0x2a4a13fd2b434b340c2ee62d509b8fb84a516637962116b12ddaa69bd49d95a889424d837ab48b2949b2849d5d808e33a6d4256cc59b05)))
(k 0x6ed549d962a49126e982ff384256a0bfd555253750895c8c2edfed72d51b5692a5850d25cfb70ba4db0af5898208b6095abb26c9f36db2879aaf5))))
(b 187
(b 111
(b 159
(k 0x9b95a7c34a764591ebd3941f4d30f047cc52a45898a3cfad52228491e444db8e93e5b89927c9b28662f1)
(k 0x13b7ac04f73c54b1ae728fe7ac3c2edca7a90f1f4955052d5996e10f76b94971b6f13fd421ef0f4799e9b04cbc4a15d92a4f9aa3f99a0fabb47ab43049723deebd))
(b 101
(b 99
(k 0x1e2ef2556721d2535ce53748e9ca6e9e2ed3ec829fe709e21317fa25454851d3844767f0b3942dd11aabc5dea1)
(k 0x65bbccf22cbd2b4e52143b6024799a5e90a6c9deb735c262ff50505749ca969c24051d3c4852f41168965cc46d17a4996e96c25dea1))
(b 121
(k 0xfa1b2f51f512429b6bb1ce9199ea9384bd04152ab3739ee7d9ba618475e2db2546d3a46ebdd529b)
(b 131
(k 0x1f4bd50b5c25d4aa5a1e7a8b7246869eea522c9d0e75b9fe458b674a851219cd935c8f3c4f756aec11b82b9d76788f1225ee3ec975eced52d1b42cff3c5429b)
(b 141
(k 0x112829cebb091ba542bd36d0f25ce53c47ba568da1e57de2859ca9b)
(b 146
(k 0xb7284e1404f13dc285da7ba1644a027088896de29b)
(k 0x98b3d355454922d212fd1d1ea9b4342fd5a5496e15af53bc8f2dd760f18ea0a86d44d33ed36044c8e76779e2bb2f41e33b5d9a63f8da95a16ad2a473a562aaef789f669a6cca7bba4a1)))))))
(b 177
(b 196
(k 0xd796c14ff2f4db395010db5d95e568f666bc4e116e599feae9ee6d986f50b3aea421436923d218ea8a0b758c165a194f125696ac44ac8f9fa666a96e9f1534db35feef)
(b 208
(b 156
(k 0x4056733484c3ae9feef434e1022dda9b1aca11fdde70c7525)
(k 0x565da93a22f53fcd73c5354852505bc45da909ee07b76cb4ff444b77a9ae70d150d1115e9b678878a6ccd09b5084fa84f16597eed779c31d))
(k 0x474ed74d45214b41df217fa1a7481fecd3c5de70a4ee98e85f9332fccfa2a2eae8def596d843edca78a428e819b375bbc5d325)))
(b 197
(b 159
(b 196
(k 0x1ec991bcb732c8f354a1176136b75745bbfd2d50b34285514599e87a5a6a92a5b86a9749b43c9559ac488aa2479da2db093b5755f55d3fd6620284cb57d0ed91bfd9e9f)
(b 208
(k 0x1425ba6a7fba52d3b478ab2a299a045bb4cab31eccb285d3112aa9689f5b9ff09)
(k 0x13666a0a58a27411bc61ab23796f214b42c5365c89b1b53f2dd3e878bb23d9b090b17a9d24b4f127cc33a4b12ce1276d8511)))
(b 161
(k 0x74c05174ed353fd110896a93615ae94ed76698ae8d66ad254588bd4ed22284a4adb09b4ee62a881be4373202b5a8ec0aa69dcc5455d817e62a1668ae9d30d5654528ab696e86cc62305)
(b 156
(k 0x26d01284097329829b59942254a5434b728444ab576e72c4d30ad7f94a4396e9ba0a95b5ce1)
(k 0x36d3e91a0a3a9621529f2ec897a9b24d9f701384d3374d720215a80b542dcad9190d82a62bb669ea898912ec4156680a6ce12f58230daee7))))
(b 207
(b 122
(k 0x9f3c4dd304d7090bbd2d4fa84739826baec0b588a7dde6b817622ef3850f3d5e27b9829b)
(b 132
(k 0x8eaa4ad37bc4ef4b50d12d26dde369ca9f07b40d7a88976c105aaf65a6a9c281a3a748709b71d435e2b1)
(b 137
(b 111
(k 0x96c050543c4b51e4f9664ba06b711e72ab4e1)
(b 131
(k 0xf727c9907b4f95247932b7109415ee12184ad51122490a223aa7c9577a8421a7b5296e568e74c93a2dcf7478a541473ab4204fab70ed8ea127516d42bb)
(k 0x11e5baa4768aa428f1548ca3a87a4a8da9f0a554b04b9)))
(k 0xcd3a4ed43cf5384044bb63a96a2282a84af2659a044c86569d96aa14fbbc23ced4d88ea84af2ed518289b7a9c226d2b143214d5090a127d1235874bb5363fc75def1))))
(b 137
(b 111
(k 0x8bbd5112ece53ed03384af23a98a4282a22ef)
(k 0x43505089788b72e4cb4460247531255de57a7c2edcec116e78848ce73d4dab72951b3c60210591b9cf122c7543c80bd57623b494151727d414d521445decd))
(b 127
(k 0x1050ed2c63a13eed4ed0f66a46ef364e101ae931d39d31415de6ca4e7aba51b374d722219a9b444ed828f6499c27a9114142c5424f81753e35ba5054dc75def1)
(k 0x1b4ef80a3a9f0ed73b050d2ec26dc2779ea829dae912177a1e6da3af1))))))))),
(b 194
(b 165
(b 178
(b 132
(k 0x22d9344c245b4c4c9)
(b 112
(k 0x45d052919c7908f22c936ba12b73745b8ce3d8b6225ba9b)
(b 92
(k 0xeb4c4b112b8490994a626f075ce51298a52c9)
(k 0x7f3ed0909326cd71bdbe2750926d532932c192895493e4895a5a9be529964b860aa50b32d366709f6b9222d5be3ca3e94a164b848552d725d9265899bed29525314254132d367b))))
(b 176
(b 157
(k 0x2252b2c4e512b7f82fa2d231546744a84339226782aa2542246892d516369627284f9b49135c1b512a12c6575519e4896e5489f97c7f5096349)
(b 196
(k 0x48c19cf60cf214ad861e48967d1ce513f958ceb132b809533309b19ebe33d7124e8f0b)
(k 0x4051261cac2be8995c2ca932c26d66839526e96b290c1948366529b2a60e7299e1124db0ccf1f4cb39ccd95d544ccb5598406672b508449472b67a0e549bb49)))
(b 170
(b 196
(k 0x29680ab6a3a3adf1824ac9face3a498acc86373309faf9663399a95c2c56666127595ad4950ae31f)
(k 0x4db063f590a14a6b28ed84b34ad410eb4a5ae6588fccd66a080f967592d52b5056d23f1d5099349))
(k 0x3ad03))))
(b 168
(b 202
(b 76
(k 0x20e58bad23394df40ccb0f6929ce0dab73248b479be658a9224cb0c1549be3f9a27b335370b)
(b 64
(k 0x8b61d14b724414a6d22dd64d962c93741ee1681b7ccb)
(k 0x284286061acb722e166713c8f10b509924886e2389e4789ca51fc42d2225eb5509be5889124c7b1acb11fdae192b747d1e14a5b1ec6b2dc931fc8f325363f)))
(b 178
(k 0x12968aa499992838df0b31d2b064c043d99248b5ebe94a161fc8f22d629d9beeb)
(b 190
(k 0xc938d95d66f9ac4b1921d66f47d6e25a3c3ad223fa3e6f8248df0b1fc85b7d36245927b0c13f962c32b2103bdd649fbc824e16998596439148ca9758fc594c3328969d31e12a1)
(k 0x84891a44b14a60e64bad373cd2b40ccb37c22dd6919be2854b1e4b13049b41dae6e9931f))))
(b 170
(b 157
(b 176
(k 0x1ed3e33a2c8f4a4524f694adcb31493361642d2b3960288a8eaaa8452e028584fc050736a22b1)
(k 0x2d452d96479ca5aa846f23e9096a1bd1e88ac44365272a0285a22c90c99e9594f464c356d46e528084488ea11ec6f2c45648e518f637a2cc9a4a22d7))
(b 153
(k 0x3dcf4f30895896a252b54da124c51d42542c344484a7a4f4d74ad09a49261ecc30da8f0bda24ce6695349a86630b)
(k 0x23f33076a6da226dbf1b0a0bcdbe80c0c32692aca7a47a230b0ac9bd039ea0298a22958accf56185b5d09)))
(b 163
(k 0x329130b40c2d5be5496665a4657d2940d2337d370d1258199663a4668a5256c44e5)
(b 171
(b 157
(b 178
(k 0xdb4b4eccf37c4b9529db226e99e7f0f6baa452112e4799eb1)
(k 0x2848e67a226ea43251225b8ce39836cad1f28d075085ba446733caf836ccc7b13fb0ae24eaf28972a42a19283fae28b244b7534b127e36aae5192e4a98eb58f62246531cfe48a869309))
(k 0xd149509434912d4d724a98a928892e244246631160c2c526161253dc2cdf329968f8d733d1f46cc140c972d4e516650a7288af286c2d121cacf2c30b4351f548b3292a1434b73258eed))
(k 0xa09dc892b24cdbe369131131d213943965285a4263c2439536ada3e9ea8e44962143252c5d65a825d3667943574461637d1d16a6ba3e7396247d0b4da246bb1e06ed))))))
(b 204
(b 173
(b 170
(k 0x3a51d11e6b91d3a536509ee80b0cc9121809ca9f9725b92266bac46dae75833a4c91274a123cb31ed6a4ba3adf)
(b 122
(k 0x8e921224a345855642b1284fe5991ee903da6e925892b3a52947ca13e5233aeaa72c2525)
(b 186
(k 0x2842cc3d9f29b324cf869422594c8b0c6a85d24e9be14361485491dcc77c9ac6b89b404b139d9e07b9ed5dbe639f2ed)
(b 178
(k 0xcf0df478b66b9367b8eb694b31fdd253424f909b2d96233cf925d920796795cb30b34da2cb119e8f1de34405d62d847baccf749ac6f9366b92e7c98eed)
(k 0x2ce667da23551493ace5849da909934d5f52523e8894259875a8561133396aa44ace123b64ab72ea769be92858bacdf7da42484f91213fb7ceb33c8f749673d)))))
(b 180
(b 112
(k 0x21a79b9c46d2256848d75823c92e244b12ddca122d763be545058cc5ca75942ff)
(b 196
(k 0x4ce77013ccb135ce537cff091679ae6f93658836a3ccf1ed3b72942f9)
(k 0x1d70d5b55d374ff2427fcf43cd9e6b9ca3fce54ccc77c93b35cdf07cc8d0164a129111eb17595c090ccd4267a76eb809ae60a0e72a7a33c7b424dd1d6a12c5f349)))
(b 187
(k 0x41cfb48d093e441df6eb2b4c737c31df68da1246d093b5a223d0975c043b6968d90d1a53b3052146df273a0e1339ec1c2a6970d7db5c7d830537335753f4e48f2dccf4861af7)
(b 131
(k 0x37dfe9b086becdf91bacf33440f69b7fb9408951a2cad26cb71494add690a848f848df3ac6fa12959368eac2a17f88b2dcf932cdf060c6d2b6fa6e1af7)
(b 103
(b 165
(k 0x37d1da4cc5213a5070cf98ac2a19f275a0e05767a2c9d1fca1a4c24fb0f27596e949be242df4d91e23d9f0d)
(k 0x6fa869b244f931c64a1a84884cad211bb25304b580bac21b493edbe4f5014252b3ed2712746dff07759662371d59521425071dcc718283cedf2d7))
(b 201
(k 0xc19f8e59ea6e79c6c23def0d4952b48cfb1333adfe76c1c8da1a65c0441df608b1e63680a84b77f8245f27b95ad78699e7b)
(k 0x1231ed2b48507474cf4a4ed1ae284b33b445952e58d9297b9070a19fc6cc94add665bfc3fccb30ca19999e7685098f214ad2575a3b01)))))))
(b 189
(b 99
(b 121
(k 0x267034052532cdf4850930ca9394dd045d762281bcc3766674a1281bdc1baa988a0651be44cd11548cb2a4a53dcf61fd86fb)
(b 133
(k 0x10141ddb1f1ca83c44cd1074446d85844ba63e61becf7034c1d4247d3359849a84fb496161952f03)
(k 0x5125d074ac494b340e226691294a1224b0b7d9e67bb94a321a0d30b284e730cb32260672a0e0f303484a37c8c347c514448928df6d7)))
(b 114
(k 0x3b42670d74885a7ca925df62664588a3c0a348bed0125dd6e706fc36067c84fbe622d70fb859664a5ee72852606c77c8285ce8919ca935c8f25dd709)
(b 102
(k 0x1498ea52ed4845863b033ccf71035967a92bec23e7a739162d9ba65c441474d1e5913faba24b4d5b5266ea3a30cf9394fb035a259a3cbdeab09)
(b 126
(k 0x889cc4994a8f28cad088a1a91274ad294f775b9c1f68b519264ea1a5295ad7)
(k 0xdf37c0c933ac89404b323e9daa4224e9758c16f8f259a8c08951c24b325dee549be1097ba8ce53f95a10356c2cf9404f702ba8dee92c24f223b1141ca343412630a8e12f7212929cf0348b3ca5)))))
(b 173
(b 99
(k 0x1a47230c2c8911f448e91a51b3dc8985b5cf90d785a22e52162ce66329fe90ad4619664499ec1112848ca7f838bdd0b17c7b444e99991b7299a97)
(k 0x12514a7296a619ee59984cf092a25092b542649826d116495214a54264b5c35e9e2de4a90a1a7f96a849ee5c9ce1f3253fd0d486029115584a4a225ae3ad6a266972d4e5479334952142602b1))
(b 180
(b 157
(k 0x4f5aef9424515335b9170142c2c4e65a9ca6fa7a65992ff)
(k 0x9b7c98f1b0b34ae028db44ad2d4166ff60a7a13d5096658bfda292a12569e67cc2c2933323d297f9e667898ccd2531df2e5037d36ed8090b294b126c499a445922c1395f2d7))
(b 131
(k 0x9b729d6ff3ec0b533cf4c92dc3465660a6cad7da12284914cccb1b5092dc1a2935096a60a6cad7fc2cf3)
(b 187
(k 0x3fe167b9b497304ad10b2261256a667bac4df10d25c897b83fcdb0b224f768a6c022c82fb609b5523a91a136fb3495a3ed0142512d7)
(k 0x196ff3ec24cad6b96e8092e5ac3433cff7b9d29da1a0eb95c253b80a4a94a3a769e67d84756a9dbfd1b494ad35d334261689))))))))⟩⟩,
⟨⟨(b 161
(b 117
(b 127
(k 0x11d05b509ea439da3ca24b323c7681c562ed458e63793221eb14382516c8d89e839025cac44391ebf3587f9ba289f42049e839ac995090f47cfb1bdee9b)
(b 171
(k 0xe7354a15951f1d46a942469224badc838d5429b269966508eaa516285a3e2ea4e172b187942839ee9b)
(b 83
(b 155
(k 0x444b67bc7d0d2844ee0e828af96e22679f650cf4dd)
(b 135
(k 0x28416d4a379173d2cc8f0ff478b63b8de4c9172933d09)
(k 0x13708fb5e3640a4a5cac4f7162978eaa7a7eb38a123d099bb35271365fa1a8ea7a5a91d9289ea850b4a5ae84c1c5fa529da4a858b7849294753d4e4db4ac8b5450b6b9eed9)))
(b 193
(k 0x11f2fabca4652e438a6e3aa5e4584cafd0935e1e6dac52723e478ca44902294995c95f4bd367bb6452a4a4499e0ea44ae666d3)
(b 61
(k 0x4a61e5f942829eecd09b9ba7650aae7b95a1ee9b2950ae710a6d95a7b894c6cf74db6442a6e6d8ea252812461ed3)
(b 215
(b 39
(k 0x1624d1d48d10f26a7ed30ad4794ab9107528ca0ea42a95ae848f7434a12951d265132c49747b342154a5092246b9c2351e438b6459ee8fa1611b4692e27174e73dcc13591d3dd0b4a4de9b)
(k 0x11a9d28499364b723ce72e4f50754b90a73972a50d91e51e4892e6b8ca46875284911950966837a15cead1622d9164288f22ce208ea3e0eb13048d284f735887ac45b244bf3dcde9b))
(b 187
(k 0x19b072e4bf0b79d9ee50b9cb106f738e27ba6d09)
(k 0x49d5141ccf043b5c8f699624d99a5c887b5d2522e0e23b0540ca143d273ec529433b73cf41ef376ca7e8d81d69ecd2e60e1a6d72fd250de9b8791729))))))))
(b 131
(b 102
(k 0x72aa44ba3f011e43cab41c51e40ac48b26e838768fb3745c8ec1e16033278a22d9c4790e24b88a5f12e40ab2289ae3e9b05b22d261ee7d1e47523c991022891a3a9ad36cb)
(b 127
(k 0x4f48b2fc89099a891e439da4590b4151145cfb9e9fe24c7f23c9922e522970f14c8f47dee9b)
(b 137
(k 0x11709942a2e4995a4053745d52b725c3b91e3e90a3aa124b8fe7a93ab1)
(k 0x359169b24d0703ce346b2653d4755a5292e869161eeb72fc4f22d3d3b50d097404d645c75368f0ad144933b56e5890a808f747c4a5da931448740536a9))))
(b 110
(b 122
(k 0xfed322c9135c358e62b8a2af279235553dc6b424fe9b)
(b 132
(k 0x20a7916d091ac09b849acf21ba4e6dd35111624d89b5b4d34250f47cf245a230d0b54e8de4886f4d9ce1370f45cf42129d5893e448574897e132b1234fe4b9167384f1bc990ac3f85679445371d)
(k 0x2c5294741166f47cb19e86bb4d174765239aa45fb541527f14d29235a65f91d4f48727c9722d621328e9e41bd3329444ed22c13d161d8af8df0f474b73d4db2c6b84f2648b43cf721a8eca536b3)))
(b 89
(b 127
(k 0x809e450b5c153059d9424bb4c9e8f2958d6439da23c7f21ca122e225ac791423fb5e3e9b)
(b 135
(k 0x16543c27e514d9c24b95280b0c10d4ead4f246887549164c92ecf)
(k 0x45c913dd3747cd726d0f1523c99e1526f4298605d22c5c854d922b908ba84f74cd366a97e45a0208d8ec5c8567b9c11a9b1e59e94a76166b76b9eed9)))
(b 173
(b 99
(k 0x13358c753d4a42167e99a569bc1443d1d416e62b8094518e9bb73ab9271716282aa28fc044cdce93a0e8fa1e6ca02d725cf71175ca022e5b26b8caa7a3e8792f0b)
(k 0xcf39cd93dcd70a16b972d325c21e5cdceae808be4052e6d942829aeb1))
(b 180
(b 61
(k 0x8bae4215ae50b9c56b641d542d332c42db28087f285962b6cb46d3f4cd0b1bb0f4752b698bacc5495957d545455562e9b)
(k 0xa96badccf1e47f32d0f37412e8f22d6eb10b75891a73996a14748ea2e8f899a3d1d47d62829ba2c4d945cdb32e7a3b4dd30cff9491f42d295551b414ff234971e5429b))
(k 0x16ea9404e7284d73641528f5b93a458d650ac4cb384435ee39e3a46a0261a2e252b15651736c7f6e883a7ce732c8514517234971e5429b)))))))
(b 165
(b 131
(b 192
(b 127
(k 0xee8b1e57a2f8fea12bcb12a49905f4591e3f93222c9d284992d88b3fcde9b)
(b 102
(k 0x24e879336d53426e06a294f87c742d8ee3f9ae45a2f2d07f4dab25fa2e6ba62ff)
(k 0x21e9b564294995fb54ff22c4c43116a8b48d415b80df2fa7bed1724d07116409263f8df0f4daa44c96a4588796c5f1f66f4d88b2dd314751ebb)))
(b 102
(b 187
(k 0x4d8b6a29336d535592945956d2da8a3fa632d2b24d866a2a62ff15a5e9965f90212b409ac7117d371d)
(k 0x49cb44f26c4b52618c24e815d9d55b45d6e4c92a58996d547453612a2a3a8385661e83d5ccb24d3196c2cff))
(k 0x3fd34354feb7564bf0549fd0d4d94a6a97e0fea92ed6f654740855baeca5224b18f834a1237adc936a9090b784d348b5f55908baca1287cb50d14b43d365297b1d4c6168f)))
(b 111
(b 187
(k 0xb746d030a934ace7da6c950a9608f24b879478d77faf4ad11d4d97ea79966b85ee3a9b35c592b4b72f65253dfe23dab0f)
(b 117
(k 0x2fccf36c9b41ca92d4cb03ea3d5a4096a658952d49923c7d51d0b4dc3d01)
(k 0x143072f4cf28f0108f6b9aa84c3cd90a133e02949664592a4c91e8593703011d34aa61e9b2d4531c4d936e5236d9e809aaaf)))
(b 141
(k 0x51c40e1f0b03f96647ca53656b648508994aa41b287a168d8e29b57a766db2d0139c136cb8d95a81912878892742cd129b144591e48521e1e51290a8a7fa84ad2957b1f)
(k 0x26c26e528fa0652922bd354bb1128f9766a986e7))))
(b 155
(b 171
(k 0x66a84359429c92b8e93244b3cb32ecd7304dd02da87888ca9b6182be56539ca5da359e27e8d35ccd5096f470e12254e4297e3697610a99274931fcbf2455125c8f0755a912a166982d5)
(b 168
(b 146
(k 0x22247b0c93274a52dc911224a95abb32c91891a6d3b1b54f35e3e6192732d76a1)
(k 0xbb09da2533515763f8b68b9ca8f936459961365b11635aece550b34c30891bedaac847ab48b2857615a9b28586d7))
(b 164
(k 0x4764ecf09547576729226193623acf8bb04d348c51c6b4b4b722d1d5d996cd)
(k 0x176a14ece509b4cd42214d72fccd2848d5dc0c136bb9e84cd42bb49c475421531d9eaaa59a621968b1f6b9aa65a264f41125f5da46729161131f8ea859b05))))
(b 153
(b 171
(k 0x11b14f879ea959b69cc2d1d3fcb310f475eacf11a5c91b66932264b7589fed5)
(b 170
(k 0x41d4905ec5d9e6acb4b134c35e1e8b9ba679ab1109493699c3d62bb10f50ab68b84daeca19e84dc3e52cd)
(b 164
(k 0x22e4fc2487952929aa8ba5a5da12b13044a64a5fa2ecd)
(b 176
k0
(b 183
k0
(b 168
(k 0x3555e89ac425b1f5494283976d73042c69e9997add11b4ce3e85a8a6a876c7d2b93822d763fa6c4d96e26dba8f2fc47a6646dae5fa861ecd)
(k 0x99dad1b549621514ddad9a5fc7c54976929aa5f98285c1cbd)))))))
(b 164
(b 171
(k 0x42ccb2cce104fb650e15e6b21c2872d6ca06994463a45a1e7fb3cc314e5c996489765f99a5b88eb3cb70da65a4a993fd62d5)
(k 0x4a429f478ea2e5da128991a6099b0332c43e7a4b61260a261328b99a9b32cbf2946b4263b0b22e45c9f84a4e5ca0e69a2633d8223b1725c4b61683a06cf22cb358b84d5))
(k 0x1420a18ed5d6b3fe3ebd2ec5dad6cd29c5b4b142d425294e4696a14e5094b1f23576d3)))))),
(b 170
(b 196
(b 112
(b 99
(k 0x4493e36cccf734c9991a3293e569eeb532c19d3e44a1e4a96a96a82bb078a863e94849c9cb75a52d5bd0f85a82625593a5554b488a1f414a666d1)
(k 0x13e932ec8d15cd32a44ccbb058bb2b49f31c8da16c4a3e74a23333dd6e8f050a7daa788f24984fa4d8e859ee6992b5db2c4891674a527b9be0ca2f0ce94a0e8da22933dd42b5))
(b 102
(b 94
(k 0x22d364a87a3a9d27bad42d6166a9969119a6aab40f28fa78be45b1c889aa948aea2d2d8592d8fb44179859dc76458563d8961163d8e62f12cce26cb532d1f2f826d9b0b47c96afd075048e9f)
(b 114
(k 0x5745d99ca320e33ad417e0e2ea3e88a3c26e0e8f946bf)
(b 74
(k 0x9595a0ebb089255766598e5f28c658ce948cba0a228b1a2639225683dcf24b5aa52889ca4d9462c495194cd26c5d11c775dd3c4cda24897a65a365698ee9)
(k 0x32cbdc4a2d0712d4f1ccbf095cccbf6a9ee65a7a689d42ece5504ce688e69b1121129f244bb65896838ca0cd99ab6392f48942c4b5a868cf4f13950b0895d9a2a097536518bcad))))
(b 92
(b 177
(k 0x9f4490cb5344bb2b427e572d12d53d625a95a6b0399e8e54d5295c4de47e0e16a9b27e56b70d1a795a37d292fd3e649d293)
(b 137
(k 0x3aac4bf2dc9f058c063a8da1e49aa65691464a0e88a1c53ee26faf224e53350b1a793ea9a765195b1f)
(k 0x3dd29035b4562cb244b511b4f92263b7ce50b5838f18fa5a93a229ea1e41d0f729464750f47cf113388a5287a3e6b09b44ade56bb)))
(b 192
(k 0x99274136bb4597e6b1ec4ea0e8d9ab4104fb7d36a097e6aa4c43d762a4673550b5a83ba7d7eb7)
(b 202
(k 0x9f14654a2c91033aa56e93126cb08fab5aa4f976bf0999530b5a88b689ca1ac6f21d412fd769b)
(k 0x72ccd2132cdf19628dbe749171b51c999e2959971f122249d24d85fa4c8b27d2b3da5a1bc8b4b41535aa6dbe93264cf0b))))))
(b 208
(b 127
(k 0x959ecb326427d864e87315d669eac4d32fc42cf1689ee8da6c2f4632387e438be224dd445453a495a831d1785d9d32b4f4dd3acd6a1)
(b 99
(b 117
(k 0x16ad140c9ea3e35bc5010a7c1eae599d2358df0b06551c6199aba94878c74e9508e91ed471cd6b2b)
(b 133
(k 0xf2bd3c44ae0e808a22ec2c4ce0e3fa3a8f8bac31bc819e25a98352d594b46f3a616a082bba46d28666b3)
(k 0x19a72c2d2b40cf73c4c337c6191b0911da7a2894634c0c7d4ddbe9581a53e56c1c51859eeb5)))
(b 120
(k 0x2447294a2957654cf49f2641cd76468ee4c8ff290e95495a37922519ec7294a3584a90e2b23576a1)
(b 113
(b 157
(k 0x236b111b96a4e9aa6697a5680d152144446d11509762b96643b742dd16358e63d90e46d214448750ba40d6a322e7ac9)
(k 0x8b28425b0b3293e8d98646962283532de660fab71fd355065307252176d58e922d4a8eb68a1749bb2b3242949e358ee3d81ed3eb721c5730cb32a51617d411aca521d1b508a32850b2a48730cff3d))
(k 0xa3a566eaec548d644a22b11fcc908dcb68a13f416ea0e5989f74a846ab06638e6a0a5668ae68d81173d58a3ad5324af17)))))
(b 202
(b 204
(b 126
(k 0x15ad52ec19d265d8fe14a2b43ad42c4125d88a43a3c9b)
(k 0x2cdca9b2ecbf04daf44787835ac49b8dd651700af215ab7e0672966142eb2cc9b8db7451e42a1a6e9da5e93a668b82b69b81ad4ad31e36e9))
(b 180
(k 0x15d332942f1765894264a6659ad464cd46aa2e65c7c1bedd5aa2e65a5a870aec2d1bc88ae59a1e81a568b99625a872ce669b)
(b 192
(k 0x4d50b47c37c5c166d3528dd5b9169a8fe96ad424ca196b2c27ccea59ca3fafc1d26b19c4e3fa5a4984997c3fb085dadc934b5663452d2ecde9b)
(k 0x1b62ed13ac294a166a2e2d64e9992643a968fc2cc718e136df3ad3521d6a99c6c10b4dad4cb4d4d32edba968d564916142a5176a38ae8d9ec7f21dd321))))
(b 220
(b 192
(b 99
(k 0x20f330a5689265693ec09e2471fc3966e819e2a5899d3e571d0bb2f8e652966dd0b5399425b8d6458fee909f47952659766f)
(b 113
(k 0x53d1d4ac9f22d952cd815b5593a45d9ba4f962cab02b6ab217c6724c7f74c1cf3)
(k 0x2b26ea3a8b8de7314f5b829f0b47eb2b72ecde95aba8ba8214358a565d914f747e3a13f4f31d416ea3ce90895889d358de499a6cb)))
(b 204
(k 0x99a86959365a976659be79c3c58993171be12b479163f9435b4dd435bdaa6582c4bb4799a65caca92ccdf30e671d)
(k 0x59b4423ea132da256a2e81861cad6b1d31ceb362bc986ac85d9aac926c471bca133c848f)))
(b 180
(k 0xeb4ad3526c50c7c5663e75936b3)
(b 204
(k 0xf732d370d54ea665dc1c4da8e5d9456acac285358d9d2939eeeb11687a3a509ee5da4e8b895ccd36b3)
(k 0x8fde51d0dd3a4a79d674a563799ef23dcbf2ed2b354eb3d82d516571bd59275176194f645790b51fba47f47c9d50c84b3)))))))
(b 180
(b 202
(b 173
(k 0x16b491ba1bf815a97699a1cb31768babccf08f43d21859e294853e4229ac6879e2b5174b16f9126793353ca0d1c6f962959927495d769b)
(b 161
(k 0x1a317191aea2e4fa8e9b0b7284b121ca515d76b528a0d1a2a66a12ba9115cb11fcdf4d890d3d3357cdf46d0f2e56a24d970b)
(k 0x2474f484cb50c8927cc7054b96ba63c6d2b44c8591e5e93e42e66759aa157a7c2d134b475c3d3f12d6ea6274a83335aa2f07)))
(b 196
(b 175
(k 0x16b2978cfd4533cdf51d2d42c176f1354b542ebaa290b3565b33)
(k 0x1011e35d474dd4b40a12ddda67cce032b19e79a528f952788a9a6af1859be930f1264b7405413b6baaaa3a0b5346b3333cd0b96acca3))
(b 208
(k 0x95d74ed46caeada4ca8a1425abacbb6ecccf104dbb56e6e9328ec0c99899a42d140ce5133b6a3af14d9ba2171d3b5293c4376baa2ccd6b07)
(k 0x818f6c905acb499a7a2eae8fd1d06fc7606759d28f99e7995c23ab58396e96a2eaea3678acccb))))
(b 186
(b 156
(b 127
k0
(b 173
(b 202
(k 0x5097e6b23c605875531ca5099b7d6a479668b82daccbb4ac8b2247f23d37690394d98e16a872857644916479664848923d8741)
(k 0x95b7d2916aa0a52c309b2ccaf95a1e638d6448894cc7f61d850b18612161d056a8b97e4ca1749))
(k 0xa0b44f71579e94993a6227acd8dc2cc74cd0f)))
(b 196
(k 0x2ce67895c4a1177411694b5aa8fc1cf1)
(b 208
(k 0x13ecb0cb959365fa3ea8c04116a7ad67a216a13557e59c0c50a826f850542d52ecb34052b5a850b549f344f12a57f07)
(k 0x16cae35a1caf5d9ab0346d29052d1ed50c6cb5ab0749d294f4c745d0f047b54df95815cbebb9ec0e8289a1659aa361))))
(b 188
(b 202
(k 0xb535df4a51a2344bb85a56448439acc31413490e35a2c42d36a08aea39ec935ac1cc70a55f85dc2cc3164911e4ad46c894d8127071de357504d9a4a321dbe469ac28cae15cfe46b0d6b03)
(k 0x1ac42d337d5a5071413d8fe618eb1ee027b996a2a0e4586b28cc73dd2b1764c827d05429490f07aed240f6df81a0e5089b3dc7f095b7e061468b1fc8d1ee0eb51bd8755))
(k 0x4ee7a96b442deb2ae9e234dba5d987375693a5451fe7b0b525551339586ecdd8743d792672d44ec2a08dd26cb3aaa2e26c931babf1fd2d1371733c31ae9bcd067b03)))))⟩,
⟨(b 196
(b 112
(b 114
(k 0x574ae9aa2fa6647c453511212733729ee8d9e22ee160968f284631bdaa3ddc45d4f6195161ec932f93608ea11ecce4c89926cde0df5d5551f29)
(b 194
(k 0x99a96d131c8b98e899ee8902da6da2b517199a1f0b1675d6667fa1ed5)
(k 0x10b09fca5fea12bacf266a3a3e08b6a95e223c47b0f117a64f746d0f678435748b6b59d5349994d5426e662991657912cea6a31cd5ae8e524ca146c572748f6e872ca51b202a4ace50a7ebaccdff41)))
(b 132
(b 194
(k 0x9599a1ed108999a1ee5152d528cf70b972ad65d9a6a1a967bd3c4cdab07)
(k 0x4fd149328c19eaa992842a5ca6a976518345e29336ca34c9435d29e4e8a7a65b650946a089f49c19c576686b2bc99689e4d528d274d))
(b 192
(b 114
(k 0x63a4d072fa84a31ac992ec8b16a5da6e6a8f624d651ed4267057516f15da164990a6a9bc5d73a9bac2a2885d3c9312349cdebab28f68f)
(b 94
(k 0x569a29b394b5214d52fc3958e6a9225693e45ada08e8b55cf1ae9a20474fdb55d505fea1)
(k 0xbb574431bc5d93250b756d1aa4e91e4496a8da0e19c8f72d04575166583c5468399d7641c7b5346b2644b50a16db)))
(b 102
(b 94
(b 137
(k 0x471ac671ed4122ca6ae25fa82ff072a3e663c91680a1e90872ab4c74057e15a5950cc71b4cf2d)
(k 0x1533c51346c18996cccf168888a36495ad2354c5c51e792ba96b958f1f06b339fe17cff486ba3fd0f133a9ad4892a5112b65b0b))
(k 0x13f4d4b4b525a3595ad52f4346d678899add4f729ee8d8595cb6136d5d859746254196a8e7faba25ad18fc1c35a5a5ba3e89a968d9ee5a98ea3))
(b 222
(k 0x23e85aecd13dd1b32cf1033b9576789967ba3611f2d2dd4f1ae166f05bc5cbf2a51e0f14fa6d9663a4ca307baa9260b6931ac8b2c4a396854a4c9128c8934c8b2c49f2556ed5)
(k 0x7fb55333754151c48daa5d9eecaa22a3cb535096a4d1e14f21b128f5b9465d885d7d855b5454d54d3384c9526f1ec4fb2c9328db779))))))
(b 208
(b 157
(b 114
(k 0x368fab31fca90aabfd8d2d52d4f95a518fe549ecbf07d2d4691ec6d2543b2f85a9f4fe5fa02a1)
(b 84
(k 0x153232651b14c2d48928d1b55d33358794ca4f4d1212d533141aaa9b1b50962ff101589965c95a549a6c30cf5195a5a9526196228cc7404a92d4cb16a4491663af5432d)
(b 194
(k 0x28259ae2892f47b28e5e85988e2fa242faf682a11164a8ca569321425f15c9d28d12cf)
(k 0x4c84fb3cc345976568d60f65f22d111ad425fd542d90e399fe358176cf35d353a061a7caf551ad165f95d16a569aa236dd236ff16d4d30d122f047249fe5f893bfd5d2f9ad4341))))
(b 112
(k 0x9bd1d3326c142896aa36788f263c7c236a18f96a1ed4d30cff9988b30cff6ad043cab65a89b858285131f4cdaa5ecb41332fc7d42379762b899286164582fa85aab7)
(b 175
(k 0xa90bf5bb549b1fc78a360feb72032d46d5d4748ea5a7fd05aa5ea841120b5096223ab2748b53fb0c458fe4ca5acf)
(k 0x7f16e3fa665ea82a13546aa1627cbd2ecd32b63f4f216a79aa6194d67ac2b2a5a6f01fd4246b54d32f51b27e3ea3))))
(b 214
(b 157
(b 185
(k 0x63a8cd332cbd122b10e58fa7cb50bd60ccb1e67e879625aa3423d2250962116911e5965a97ea90492455a5f95e458f21ed292fd3e247215051153542cd)
(b 64
(k 0xad28c1b5aa5e99a3c9720f34b394c34fb3cb5093568b323d3e4cadc3dd3e5196a4caec91a1e81a664f96a116cf43cff6aa443c9ca449334d5374b5aa5a932b1)
(b 119
(k 0x2c4de9f26a9fa3e99a068911150ad4285232dcb183a4ee5)
(b 75
(k 0x9f72a6ec7334d12c4b92b55b28e88a2e9a90f91827dcb332b4a32c5631462fd5b538fb54cb)
(b 53
(k 0x2ec79225525c8fb4b43ccd22693a1eb5051b4cfe399164f89f2357e1534343d221170758b544a6263364659a9699a4ea7a1e2eca92c63ee5)
(k 0x1aa851f4b51cc791aa5a9528b2268ba3e8889bb353f91a8259a2423ed5569075a9165c9763956b40c614f93219b1347d3f3dc7f40c336428f98e99a069fa851347))))))
(b 187
(b 153
(k 0x8969ab49524c2853e6a9865996e69962d1087d3482bb0b7549764f8a925542c7)
(k 0x45c69a5912284a32ce36c71238787d2f4951b5426991ad10aed1da254a1e5d9468bbc43c95a4a94628cb18797615b531e4bb468ad28cbb69a2e15a651441b56633a7cb113e792ed42d5))
(b 175
(b 192
(k 0x2cd22569a65c9a2e52ec5d8de5c9624699a5493ef11475d966ae97a8dad42678996aba5989d2847f6194348c9f40d334587d1bd6ed5)
(k 0x43e469a962d52f4b504faece53c51b6191b50cd148ca32d5032edab470b1619425b9661d2b8cd517478b546ea733))
(b 181
(k 0x4b53546c61552669663949f28cb556c54acc82166cb8dca42ed7220952499668dccc2a5cab995a689424998e5196a2a56747)
(k 0xbb91bc50331d5b2d451ec25a9765894246b551b05ad1d365491a152d58d8dab3)))))
(b 194
(b 119
(k 0xa172a67290895b96272894c1c895056b2d50142d42eb32c4fe46859d6aea431f)
(b 75
(k 0xeb29eada66aca96d54dd0b32cc7054b1c9fa5875a549f7299685850b943ad62289265b95a5fa55ab1f)
(b 64
(k 0x112bb1e51f31ce532c49976619670b2028fabad514d5d9463f93a48880ac4bb22d233dd1747966eb)
(k 0xe5a1bac4dd1f0b53d65355070eba58639fdcb1f1434de1634cbb47e962af4347c9372ca45c54d505d60a1a5b1cd51063e2af535351f50e1652d0b44d23394d51d689b1e535d))))
(b 186
(k 0xa1b95234dc2c4bb72aba91c7c5d98665b6d0b)
(b 210
(b 114
(k 0x10b1fceb2cc8f86924cb3194be3597e3fa8457)
(k 0x94a3e63a84bf165359521ad6531cff12c5f508a92c49b619fc35a6e6a85093a6b2ccc37595eb28a5b44d506b5db94c78fd0427c8944dd6112eb2ec5d8d6e53c63e9b80b7275d942871fd86db))
(b 206
(k 0xa13fc8f1164790e22db63793a2a49b3f942c322e4fd175957144d1e9791f1e47d59542b7)
(k 0x50424eeaa5a7e35872c1e821fd0745d6f290a161830dd72349c72c7cd5284ffa096e85872b747322cdb2843560e85a26933c447e9616aa12cc6f123499768f9ba0eb794d7565)))))))),
(b 168
(b 202
(b 76
(k 0x28ccf2d05b1b65a499161d94692a2ea90969fd12cb3e435d52699166496e5283fa3e8baa5364f9ec3da4a4d8ae659aebb)
(b 64
(k 0x6e9fc931826b98e4f9b412e8b30e8a6e9268914545a8c618feaf09b6e9927b0f6bb)
(b 52
(k 0x374a52250d28c9347c16cfe1daf2358ee5d82db5cb5344c72ed432d01db7722a2c44285ba649ae7b)
(k 0x6e9b4772dc9328c1f0bc8b13d61295112bc0328a1379124c7b6e83e64819a845b324b53bac25788e2789c7f))))
(b 178
(b 82
(k 0x13275982c90c14d9965db741fdd6519825dc245e63e999d647cbb96a16212eb684bb42e726f)
(b 222
(k 0x3f9324991685aa435e3ef94244cd1223a12cb0676491245848a8e1258bac1ae12378604de84cd5274ca5abb)
(k 0x64a124e92660c7c303354caec7c86bb1a60aa63e85996296eb42d8d968a6a653b3752d5d99d11)))
(b 190
(k 0x594cb2ecd70903d9bf1a50add595f4c95b41feca1bd095950b5e4f66593a2f29d11d432d09b1ed038484b4db095093e51976c3)
(b 214
(b 82
(k 0x5d9ae8f936c945d3332d7911c4e63e839f2899966f12b5da66659425492d6346f2ddd62a48b26cad394c145cbb2dc1fa863f09)
(k 0xdd45d1159406bc7cbb84d353222ea91094caedba8894c8b2121769ad35393252132d3225a8a4595e11f72c252141d1732e5a1094caed1732dba8899c2126722c96067bccb5216ea822396e4ca22a1))
(k 0x2bb7440e6690a4e50aca1629926ca310c5b2dc670e59fb02a124caf8fc2475aae9daa299a160ae8b5355e06784a64c35dd142ed65545322ed1f2175113a3fd95ba5786e9fd8735)))))
(b 176
(b 167
(b 117
(b 193
(k 0x2e5ba48a64af2c4a121c7526c12353388ca63a350f)
(b 157
(k 0x2534d4854109ba14269bc4295c434c848cae94a64b73d8e75504eca52f0d)
(k 0x2168daea9b3144d3743d0d10fa693aaea1a6ed8443c6f234574c833a5d424ea8c4ceaa9aa9615faea350f475e22bb2950535475cb07)))
(k 0x72c7c974ac9f444a92e50b2aa51875a44a181a3e87af4af32c3d95e246a951a22818d23ac7b4450328d2e2c24b93656c7caf72a16d71035ba3e54846d54eb3da562648b51891a235d534a358542c7))
(b 157
(b 178
(k 0x95af439d12998d7549332d31c226965a98e54aec24248d954d9fa8e9c94b8f8246ca7f116cf2654152c1226fb2a827b96c040ce995d99e1131f2fc652d6525ea82146d32fc912c60303)
(b 190
(k 0x48d110a16196ebb1ba5ba3e9ba466185e59e7f2447b2dc5e5caac94643ae22f8f6a196c045b8bb2c5ba6997a61a5a2dc2b3335ecb4dd30e0303)
(b 214
(b 165
(k 0xdd1ed652bcc3264338de2b90a39d3f2a4f639aec27cbd2544ad127d9f895a24a1265ce0ce7f1ec8b17d532d)
(k 0x2dd232c44593257b4cc3025735249bc854c84b8af233d8e6bb019d1a971ec6f04c99d1a379b457255766097a2527f28499588618ce991ec8b285a61278d2849f4b48b30e2f03))
(k 0xc32ed232bd1f04eca4a15d95f5d40c2ee4699a4e9b8449e32948e3f4d0a32a4fe5d96e4c889ac5036195e4e8973dc6d2ee522f4512eca1a7e95a2681a24a0a9e9ba562672b42d4b809b5432d))))
(b 161
(b 117
(b 193
(k 0xc30988af554ca524e90f6d585250d333d474ca3f5d2531d)
(k 0x12347d294750709994a2291a3a8f93b551423da3a5bc940d333ca51f4cb3a0f25d28c6f618f64bd2343d1f129b99469ad5e9a07b2ba648716cb7306db31))
(k 0x574a342c0979e536d10e549b1d4285946609631f40d1d2bc07957a65a25897260b3c6095e3f932438f68f942c3))
(b 187
k0
(b 165
(b 117
(k 0x1652ba649b2750d31ce70d661ad4a928cb706f948ae4eb747b04ecb6c23d90e85a8e2573320e95a7f2942e62a1)
(k 0x12eb2892739524cb3c54ca4d731cb50c161abc26e8267aca9aa9a9494285c0ccb10d42d525a89b6584590eb11ba3da6c9928d8609d5e95ccb6783daaa67a172b41c6c99685a076128d432d))
(k 0xd79892250c2ccf))))))
(b 178
(b 167
(b 117
(k 0x1294cafcd74cc215d63c8976b9524a9ef4b32c3d90e4c826a652e3ad964688d28cad2a5af3b26c9e9926e9394852935cde1328d4da6265c2c1350f2353213337275963aa82235372b)
(k 0x58a5cbf32c28dee42a0636996c727d0b26c1e5524e8c94b93605bbacf62225e06244b71d60535d5224c9265925e76a926c839d61b4972352126676ad3d83c9eca911d9da5d46d7))
(b 165
(b 132
(k 0x5dcc517)
(b 192
(k 0x42c146d7549366cb24eb6056d18e4d83fcb56a5ea06dd4c4cb)
(b 82
(k 0x4cd36dd29296a430b29298a82bb11b98b2c292892ed2d505ce0dd54afcd790996eb)
(k 0x9da4bacbb40d0b25d31045a25d6c6a424ba82988c0a95414c5215d99ccb051aa64298837c851f28d2b5da82237491225dc84bf7599765))))
(b 163
(k 0x13b2fcc92d4949a207b3657f2d446168096209dc3d3394a426d23ee75adae5aaa4919a26ba3e88a765896acb27681a164492e46d0360946cf)
(b 196
k0
(b 186
k0
(b 157
(k 0x25a6ea1f7922273a7e968caa448b90a1f6524288a4a87b02324dda0a9a1216bb026f374c9a49eccf182858494da652548d5da666897a588b12ed2942d6a698bd2c511214972d49aa22a0aedcf03)
(k 0x88b24cb)))))))
(b 167
(b 202
(k 0x1227b21cb123477284bd133364ad72885abca1374a51aca35da6c75b2cc72822b90e21c439367b24eea1d898a4c87ae82a55b1d26cbb08b8eac55ed7)
(k 0x996bd45910fd5d0eb4ca6a09983d463a6585dbadbb491aeceafa28e3a509ba3c4e506b8ee5b2853245aca2f9e21f90e67e1495476bb31))
(b 163
(k 0x15125a0d12e9965b15cd712cb7a2b021ae9764cf52915d9494f509ae95946659821a260d759e3da5a1cb5d4fd3943c54943455d52d15f5d4b63db2e7b31)
(b 161
(b 196
(k 0x13347ca1266bb2c4245ce5096a07b50b44bb244c14dc2d0f)
(k 0xbb475030bb4d91667a8a42e3a508f6285bb49099aa30b4baba949428ec9445ebe5da4a998dd15f28576e702daed1d374c9b9ad49994294a1e4882bd143b57493afa6e173d))
(k 0x2630b40cd715199992a2822542a2ccccf1ed254e69287860a92dd2dc9943c870cc5b81bad3d)))))))⟩⟩⟩,
⟨⟨⟨(b 180
(b 88
(b 200
(k 0xed7d414a5475332b48924d750a56f9f265926dd04daed82689ae63853bacbb699c66b)
(b 240
(k 0x15cfe2ddd439e366ed742ee374515a65a6e719f26fa8e85bfc0edc6bea3a95a0b33)
(k 0x14b2c6ff39d1b375331fe828fe0d375ab4d644e040ec5b828a10e334c76ff14d4529d2b604c90e71d96d4a266a50cead41cd64982da6c1d8f645aec6b29c739be65a85eb59)))
(b 112
(k 0x3d43d9169529c672dc931363d94a2d8ce49ab426d4a5b912389ea49b8d1d01d99d4a499eaa1)
(b 64
(k 0x3fd2b42ce73c5454cc39eea7fa16e347411dabbe533ba9ea0cbaaa3dffa90c77c91265a665b860aecdf73a1739)
(k 0x136719428f0ff33851a443732435d5a2169b719ceb74149347895bfd95574bd08ee05ba35a72254a72b587a93f89b6ccb737423d6f753d4ff12b7f9eaa2aba719ce514f53fd7b91508fca5))))
(b 117
(b 88
(b 164
(k 0x51c8fa0e659a2ff38ce742c5b18d2dae31d)
(b 204
(k 0x83bb51349d2b4947b23695aae9bc357503d8bda9768d61ac8914d3739f031d24686a26c09be11ad337e36ff)
(k 0x2f3dd552542d1b4e4570f652c7426c5e2d8460ad69e045f39cd62fc8b7fa8a32cdf076e72e4d39cc150d)))
(b 82
(b 64
(k 0xb70e7a8aae8d871a0f2b46ed293c34f514a839964d8956f89530d0b1c4b5225c624ee347cad495cefb0a52258959a731d)
(b 164
(k 0x94d1cfb4fcf1344e149d2546cf932c46dbe7ccace71a6ed123a3a4a4bb8d1d)
(k 0xb4a84e33b57115afb1bd394351d15a09d36158da8f84f6445a656ff4e52950a3a6b06b37a8a83a1a0e3a9d65714adfeb7081254ad2fc27d4227bc8ed2b40edfea11e5667da3a2d8e32b46b254dea5)))
(b 104
(b 76
(k 0xb7593ed29139829f671a1b653fd1d)
(b 64
(k 0x4ceca5b14c3b23cdd2dd1d09b4792a639be3c8fa6b)
(k 0x13c6709b2558234cdf39c67409466b079298244e2448f22b31902238762d82db4ca323c40a6cd68e89c23ca6374a11e4e33b4c68e936254b6b3)))
(b 102
(b 112
(k 0x15d459db052dd65)
(k 0x388fa3c88e409ac8b16cb708d3389e2d895c15413ed1f495514e52935a3a2717c30c8912c6323c5b82a4a94a3a7a86fa54a323c8926ce738c4e60aa8ad28d9ea5a63a639fe94a34d63f))
(b 90
(k 0x519ace30bcb704d96c5e2bb056047938cb7238ce27acc8f17c2545f82a3a4e4a33596e6f10d83a268da3e7a8b4bb5458e84dce4be57)
(k 0x2b44b0d35692a4d9c62d2678e95c0a69b23465719f24a8f277a3eb70225a673a355a4a8e1518e728cd73bc6f4d9966b))))))
(b 159
(b 186
(k 0x353550a62f8ae598f7410d62b8f602f4d9ed6645da529)
(b 170
(k 0x1371b48cc35a9225497a50b7d0b224a709b2b9429190e49a0a8fb2cad246838a98da3e46c9b2a51f56b4c42dda09bb4bb4e38b8de81b1c94a2e21ccb284cf91856c5d3342d294ac6f4da3ed1)
(k 0x34c6f32cc72cc93a8e8f8a2c9d8d545428d861c0d5a2d2d33c4cb9582b5a6cf3e4a931c22d4e5093e3790ecb2cddb05)))
(b 173
(b 135
(b 82
(k 0x16aa524c89244b91be22a3e6199ea30fea3966508da798ff1fe892563e739f2ad035b3e1ab4a7230df6236a3d6451deb2935d1715c619bf417f8b495d4130e3a9b)
(b 89
(k 0xd66730c5726c8b21c1bd4e5c9225a90e519c64d916cf29447ef2a1)
(b 103
(k 0x9518bfc45b0cc733ce7)
(k 0x59a3465244b52f495099c151d5395ae717a4a90e46b7c194bd5087fd55394756353c7cb79f28fa667f871ad4a16f873c351d3fd6623c7f61a6c166b54d92a68849acc7f2955a5057959529475426d))))
(b 147
(k 0x26ca538c9530c8e90d55d1d21d333284ac8ce34a5177f9e208b598fe9b61ad4e735c37a3a7398639cc338e6651dfebd)
(k 0x3cc5cc13452338cc70a18f9f2799c6d707ca8ee738d828b9e25c88fcccf1194b941d17689fe63882be4c34750738dae9b)))
(b 187
(b 135
(b 89
(k 0x236ff45cfb4ad1d4e47f9e67dccc14f793794243a824b81ed437921d5a2b9aeed)
(k 0x35c953fc812e4970ff195424b92aad0ada9ac67384dbb4f5474ad285a2a91ce70a8c515c256a667d9fe3d52949541474fb45d527b))
(b 141
(k 0x28c19489ab91d78b2cad37cff24a8e8891ec8b475da5b9fea9044bb5365196e45a3a2f9febd)
(b 147
(k 0xa3126709e25ca7c8146c9739c4ccf24f9e27fb04aba669ca3abd)
(k 0xbd709e4972b4a32a4b9304c948ce7152369823857a7f9e2759f25ca2e51845b9d593c478c8d9664a9c65a5e4fa665ea2e78a465c8768bf2f1ed23475173fda29b))))
(b 103
(b 222
(k 0xd7293d4c30cb37cd7053ec7d8d6136f13ad292cd126788f3ed865bc5c34e4e449cf0d)
(b 215
(k 0x93b5cd337cf53fd2f0716599f131fe93c3434e5e719ae828e36f9867ac6c7c8f13aca92cccf449fe6f8e128587171125f94e679ce50863cdcc33848939d362d2b31bda71d)
(k 0x659676930cdf5e43e5ae538f223b4549da66f91d73986711f27f986c12a2cf)))
(b 82
(b 135
(k 0xff839eab54351d224b90e38694a7685e7aa3aa91337f9da087a091df2ad)
(k 0x1f6ac9eabe8fe4599e5bc2c2e5967c9ce54a44224e35085a4cef949d5283b5cc912e4f92a515333fd174756a0cea52dd52df))
(k 0x999dacb2f41aef176bcc42d7a99b8c29e3a92a46e725e95a668e9ea92a52d3)))))))),
(b 149
(b 165
(b 111
(k 0x33d3a4092e4c5161f90eaf1dcb323c6d9164d887cd4db26e1221f2926c5333e3a74a8c3c516369ce4d84dccd1d3c51e3e931424fb4c8df474ee12e9126ca3286791f61ebb)
(b 141
(k 0x37caf47c6fa3ea343c9d2cc28d3e9113343cf941d2b57907518e943e3e9b)
(k 0x87a5c1f74f47d5e8ea929b2d40f69357946e9244458fa97a3e74a12489b62133b3c51f3a5761ecbb2652d47d369f121519664e932256f94b51f4d81dd326b1d4871ecb35d95ec1)))
(b 161
(b 117
(b 186
(k 0x11902ba2d3e2d91a518ee5d4149d1576fa3e79232828b674a1c4aefa60a3209eb12e52e2349717451305362c45b1e53a8f8526aadf464e9275466b)
(k 0x23f0916c2190e829d28f8f69d93237d294255f48d4d4ec5b13bc8cc505046d5d36e935cac26ebe328b6469462c50516e0e3c88cb7c5b4a50506b67cc5330f))
(b 99
(k 0x4a47482c516279ac671ee3a1628987a461ec7f5249d3ca8c1ad578e9be6ba722048955e1e43c1a729ab89e3dcad493cabc870e96fabe919ba43a168b84651a3ca8c872be3b1f)
(k 0x9f42c7f13e10f3b23aa32248d2cdae87a2c22d2e448476763f9be7951972d310f4c88ea6494a2c8ea5646a1e4b8a679578df077699163fc744fdbe949f2899e410e6a2e89e264f284c3d46b1)))
(b 167
(b 117
(b 121
(k 0x12b2f13a9592a4d9466b)
(k 0x6dced470943c5b42c1629783a76276b135c6951c7428d2e0f2a32567685b744c93e8e8ae36a0a4da9a4ed0903ca745723cd643c7562132b909ca302b92e993593ab12cdbb2b))
(k 0x3553e1b7312347951a1e599a6d70d71ee764e9666788e2da1269a445788fd2dae47d828593e9b02e9e4c14c92e458abcacd543c476ae849ba4ba1f5335c6d8f2878da40ced46b1))
(k 0x58c3d763fb74266af41d6595841d76972255787ba53b))))
(b 144
(b 165
(k 0x13b5881033b3d982a96b96a5b44cbb28c4a49f2c4c15185494696b5cbf43cf6679773104ed52d7244953ed0f26c993d9620619da7d2d354b1304e743d46ab97709)
(b 167
(b 141
(k 0x1312444990224c3948a12a941c13d3daa502b0a0f1f09b94962538b124d5d22e7a83c442053a4f8f6bb109354719b97a0da9922c7b1f477374a914ebd9d89da64dd2a47ba5936a3)
(k 0x4ba568d93e85aeca3089a8c915893ed5))
(k 0x44a349f292bcaca53a3e31d4687b5ccf41c899ba5d889cf5624050b2451b44cbb60b9cd9)))
(b 119
(b 165
(k 0x4dc74f69f23a53936809ce22c7b39e6274a1259b04126a72cc8b36a76212613ed1f43d3b3d90126ca722c4d9e51f51b5c3fcb528d291ec951e50b4580f23567a2c8f4890a3fd36cd)
(k 0xdd859ceed3e4276a347e3a29e1e8893b26c913349d29ca337c96a72a4a960a344d0e82224fe87c05da74b5cd9))
(b 99
(b 161
(b 179
(b 117
(k 0x13c812249921c2bcb6671322d9ec2d9627d0bf468baa7a0e668b628d0216c8d335091ee566b)
(k 0x2cac71e4264f20cf293a47f4f519485096baaeaf14663902449551ed291838c94e288ed3a4df408f33f1d32b6bc7c1ac7b5791e948792c41e4ce7491627abc8f41daecd))
(b 174
(b 180
(k 0x16c870b2a3662ed26551)
(k 0x305651e49948cd7604f713e988b6749311acedb2abc15d163a50e2d93a4c841e62ed4e46051ea88ce94c74d67baec4593247898a2caf275da0699faa2d72ecc12049d1258e9ee95ca4d6cd))
(b 186
(k 0x7b2224799e5fcc54947c7f10e1527f3d95e5251f374cd2bcd6970ed458d62d8f67b95e0d68f9487b4f5492ea6ec7d292bcfed7)
(k 0x47d0b405534c4cf2fd4d4d50945c4d6122d9ae2536533c4790f1198cac0ff514c6225fa2e0ff1f16c654be47cc652ed098abcc2f7))))
(b 165
(k 0x4c4d9405091314652d578f6a49468fa3a84b5cfb1f698a524ea42504fb23d293fd0948632cd3a41b2968f23eabc3a6d71f6b8a7c6d0756c91669470f)
(k 0x87b1d0b1515493911f99c75f26c9be83a16959f67484059aed3ed0714b46cbb57966c7a0e53d4341d9a14f4b1a47dc6e3ef92261e8cb5d23)))
(b 94
(b 179
(b 141
(k 0x65539024b922a914e890ed45b34790b24b8d23c8fa469124282d9fc6b224791a4b322c989e26fa027d9ee44a127499d4eaf)
(k 0xd516a2353b47d4e5198e7b82fe62a300fcc45753a1223abcc73cbc46f99ecd244dd))
(b 156
(k 0x2d243b1af10cd789ce889aeed)
(k 0xaf59a2ccd0c17393e23eed4b5116b9126689cadaaf46511544cd7896c2bdaa738669e42fcd69cabc87445e296835e5a6699cb333d297b819e02aba9cd3444cd1a64599a88b5ddb31)))
(b 161
(b 74
(k 0x9d35c475aea31ae51a2630a6640ac446a7ac0846d5d46a721e9584ecf4c14ae624a46721c8f4f63abb)
(k 0x177311fc21a1ca72cc9d05da1dda4c53a5b098acd5e74a52479114652921ea8a7b3176a2c545aa9c819e762bb545d21e3a99))
(k 0x15ed5988b6669a7013a430602859d2166bb406268da46e7364fb)))))))⟩,
⟨(b 156
(b 179
(b 127
(k 0x2a2a7499234d962f13dccd025cca3ca4d5e0a8ced4e934496266b5cc7)
(k 0xf707fbc84dca4205375125293052d376ba3a6691a77615063ed72f4c7049ad51f6998e282af2dc9b2b4504935496f1f0b490d365bca5aeb32767b96a7882cca35ac0da6cf))
(b 174
(b 158
(k 0x9ec8c81a666ba2f4149cb34441a26bc7d129b9529da2e93893c0ccd225e2638df47d6523d3b3341be3e59a2424c7e59abe6751)
(k 0x1be6b33c2d4b38194666a2257a2663881d04c14450f4710b8191358e6692a228f881a17474cd1f90aaaad))
(b 189
(b 109
(k 0x1518fb5ccd3b4215ae66c2d1b40c499034ccd94d8f253accd307968a3e2549b2d4b92f4d381982579462059acf)
(k 0x37ccf10b6890e789925bd1c336528f996f70b5b49a2999527398e69859b44df31d7a6694127659ca56eed))
(k 0x12ef73347ba16137294cddad12528895a90b5cc737c0436fa6f0342ccd76a4e90a66505294cccd7baf487))))
(b 146
(b 144
(b 127
(k 0x112a721cb127c9b1ec99274930c14393a49c7c3f9c24c8f6609364ea26a3)
(k 0x2069b35ce72fc40cd75693e539c2519725ebe41ef1f4a5365f962919469d81bd472907f94a82969ec9d21c6090e4986f5e4c13ed3d504f644c7daea9))
(b 149
(k 0x2c4f9192162b57ba72df47ccb01e63eaface72879f6589ee1ef1f485233edbe47d3937cf7052c7e727bace529b)
(b 179
(k 0x9dce42f33d8f89b65bec2b5f2589ee6394e5189da9cb159d043c59625a9b1fcb1689ee6684d926a92ccb129c2cd369da2503335af29)
(k 0x3dcfb06f549db291a69d83057ea98f99a0498fcfe47b5cd10d75499a69a730b1294d9a6b3969f2ad32c225a20ed47e164aa6cad4ecc93d94628247d336f96685a529b2c4a77b99abd))))
(b 126
(b 147
(k 0x30682ed3dc504955a92e12d5ac85ee78adc10303a7a764a9217baf43dc972648796a06a8a82e1)
(b 132
(k 0x9d99aad29cd936cf73c4c10c1a0a523d96ae1)
(b 167
(k 0x33443d4e09daa4f70f56936889460499651f3da22a928db6d740cbd30426cf6e1)
(b 149
k0
(b 177
(k 0x3b523444cd0a96b873b5d5a52a024dcb4bd02c3215e5693db5d52db)
(k 0x21e58c974ecf15693b0c1b2a7b21445796db5cc7049bdcad5a98263826ef7bcadd4b2649b5052324c23d6e4995a3fc3c9d1324e9275192688b6daf29))))))
(b 76
(b 192
(b 226
(k 0x3845958cec8929cbf26cdb17e919ee6d9366fb0491a72879a6f115a0ff0f40d3951d3669a4612d56a1ea92cd6e2767b224a33e5b6d7)
(b 236
(k 0x3851336c9f136769eec134ccd0ed92a2e569c25884db4e1ef1082a6d3b52dda699c2969ee26c4daa52d2c61e044ac67687aa5b6d7)
(k 0x2c52d49cdf17e5193681b043dd6e60b34d324681a1e6d8b751c53b6cb134e760b7a39b653aa50b2ce5ad7)))
(b 200
(b 132
(k 0x3842027f3860657912b1099b4702f123e9da4a5fb04cd)
(k 0x87d34f14ec35d0196a6f0b15a7898e7084d96f81384db6bbe42656e9694e52860e052d33acc26e0a639ae859829d84db051327cd731cf17097edf))
(k 0x1818795a6da160f66db5ce1335f2385befb0d796835cf73b335f280860bddbf212cccf)))
(b 66
(b 226
(b 112
(k 0x16e969ee87927290f78089b2b5473dc992ddae58d0470a2658880b85822830f2ddaf39)
(b 132
(k 0x24d050996099b41162db)
(b 127
(k 0x26ca72c50144cf1096a6dae78a0427daf0715e14f0f6b9da88a026d90e9312d4d97a70b04cd)
(k 0x282d787d84c73c4829b64da46c11ee7887f24dae6dca5111624d84daa505282ad444c136daef91da589c263a267b849ad4b76b852bb4f72bd82df))))
(b 112
(k 0x126d713c4da1e89963412dd110936b9628094a6996e8886fc05294465b39)
(b 132
(k 0x70e4443a5266982a8a23050e19ca1e9309d94b6c58876a7487609266695b41)
(b 127
(k 0x9cb5d2353a4cb1304bd3849481e2fb57c3dae4f9827ba8280a229b0f24496a4f982db)
(k 0x14e8126cf11418795ab09821e4c16db5c4d84dc3cdb49cad6b9b266ca415aaf2c49d2dc7b152db305ae7099af91367da522d49b35cf12ddda16a874dce14b44fa043fb5d4109b70b0672df)))))
(k 0x96b2cdf334db166267612ce0256a0e17af72b4ed36d822c4f766d0458916499b6699be4d91343d6729)))))),
(b 214
(b 180
(b 126
(k 0x18e21e576b94e43982aebe429e95b1e5a43aba4f9e2609aedf0c145b3d29)
(k 0x67a2c568b135cad2850e53b0d292dc545361fa3e6f9fe2659e5b8f66090e0ad58d1c9f056ac50ec1544df61a534513650b5e3d83d98ef95baa21ae56a3c236065698265a2608f7cab5ae3f61a52e9))
(b 192
(b 76
(b 174
(k 0x35cf90c14c99a789ae5bd74df33c54893ac4cd19c8f45982678f12048f04dabd52d7079589e26084b449b6cb4cdb41cb27589a2ac9e240daec3)
(b 164
(k 0x89cb5163daa457626cf11396b2cdf2268b9a665a1ec3)
(b 168
(k 0x6bba4d65bd341969987a376d51435e1e7c8f64d89b659c26fb7435e9e609be8d860b85972d)
(k 0x8bc8cc335ccb0c3a69970f1ba6d85bb34cb31cf9898d7376060f6d7044add2d6b95a5f91663aa4225ae53916cb33e1eed))))
(b 100
(k 0xc13d52d2c4cd35c990b14593e669326b821b5cc161d1496b254d)
(b 220
(k 0xb70c96bc3d1f3c48b45cf940cfb035d1ea924c7b17ca587899cec0ff3b6b9961ae354798e4dc3df681b7426cdd32cb531d8d22cb730e1e83a06e9)
(b 146
(k 0x3fc3c89847d3ca587a3695a063dbb4c1142968f64d826d46e147c3f4ac66add1e1aead3f982fb)
(k 0x116f53040fe267a9e2909835910f76913304d796aba6186bb0caf5b48b2dccd3060b4522e3d52d898f581b24206f5458ce4797a528fe5b85b9a6b5364cb07ba6b5cc787982e9)))))
(b 188
(b 156
(k 0x3e6ca8f97a919de2bd9eae9ac23ed733e1e819be7b2846ba8e16b037797a91b743c5794ae3e8191f50adc2d68e5ea46378d740cb52f48928cc11bcad3460a13381ad4ad3dddec3)
(b 146
(k 0x6bc3cff11b4d99a639fea10a36d9422f63e8799a7fb2c0a199c0dde8f8bd284b7050c1dc32d44d1f7db7cc3)
(k 0x15e3db5d2d49cc314225ad7415965b9654b5be1ae6fc0ca33058667835e0adf4b4cb334829af1f33cef7fd642a2e15f55d659de66a3e678f1304d76196f451f2c9)))
(b 174
(b 206
(k 0x1e3513fccd11e5090e37aa28b3044c9de7fb7cb70b9a8682a89831f078bd53260a7274b3c2468947cc1a89334ee72ac9dec3)
(b 156
(k 0x65abe726f99c81a725a98e8f0af9c96a60b3c47a2d5128447d4276abab709b87a26609a250946c3)
(k 0x47d164719c8f33d39035ea2cb595325b90a4786bc0dbe0af358974d6789dabd4f49d5928d866f)))
(b 170
(k 0x304fb35cdf0ef51d9a6fa06899823042d5de6091756b359e7c891997611428da5e93a2e89b7d2b305bb41)
(b 158
k0
(b 168
(b 194
(k 0x2b28bb5c9f2c42369b7098e609ae87b7422ee16eb7ccd25625663a844db04d76ec7cc9)
(k 0x6770b74d73a5132bd2343ccd10f4c8f65b8b7748e13347b285baf91e2ac86bc3eda6f86621f4d5b5d260843cae9b2c4db2fcb72c21fa85bb1f))
(k 0xacb0e671351d3b))))))))
(b 170
(b 192
(k 0x11f87b5cf110f5659a4d82852652c3dae779e2470d74de3e0f98fb5e1e8185b95ad73065a779bc6b9ee12f1f2d4c73de1e959e2c923e47d2b40cf791a821a33323cc72cccb1966691254b5e1edd)
(k 0x6fa842075991a3e678cd4dd2d649ba3dcdd77c850f0ad2c48b66966659ae48d136f92356ccb1135899a60ccc60b7cd7239f213b99c3cdf6e8a937d9341))
(b 188
(k 0x186508f6dd594cd0de3751f35d3b8796e23edd1bc7b6dd34af3257d)
(b 194
(b 164
(k 0x48c5162e36d2b284e58f9930130c8b942a08a15051734ce54ee665f9931307b286f25686e769b626cbf5945fa6665a84e71bcc3ac83f97e6d9ed930b)
(k 0x25e9e2b33b6b94e6998e81c3c2fd4a3f91e6596649a760b34b926d7324c1336b30b45c2a4cb31d0f336b26e854b5d9313))
(b 164
k0
(b 192
(b 158
(b 179
(k 0x19a6bd64c947cb33a407f1f1bd6e659663d9b612ebf1bcfedd2068fa2608f85ab53344cf7668dd335a225caf40c15b8144ed664a1695c7daf4d)
(k 0x1ba0cdc6d642676569b744dba54f3256e52c2d17053536e94ec34e86dd8593351d5d89bbc07b6bb761689b02ac9928bb6d41))
(k 0xe101aef98f9af0231acd28dba23ed742cf731dd30f))
(k 0xfec348d17594df08f669bb0b)))))))⟩⟩,
⟨⟨(b 76
(b 194
(b 151
(k 0x23d6e4de055d22c99165574f254aa289296a8a9ea39f41aeeb5e9365c836b5d4722c9b54a161aeeb6a98e93)
(k 0x3cc8d1b2799bec126cbb0bd7b98e6c9aac90eb37d7a5198e6c83b72a649eef337c51ece4dc3d526a976d7))
(b 117
(b 144
(k 0x212d33dc0e19daca8d4c93e05b26ece99605aef930424f73aab021b53f49d33b2811b657ca653331c95226bae3)
(b 174
(k 0x35b5d2727d3b1078e9aa6f8891ad3969bc4f7)
(b 114
(k 0x35e6ef91816b912d31aadf26ca88d64d9ff0f3dcaa84c99d0b4debaa8aeae3)
(k 0x13709384d11c6892742e6d337dc2718af275ae6b1728783c482316f9a2ae8aaba51d51d5d69818cac3b1f30b2748926dc6a5))))
(b 173
(k 0xe33645296e6cacc26dae53be46bb54eb0f3415e2359c65195a6d9f2aa852a6cad414b75985cbc52f43daa425273c4e34bdd6d304fb8d1d5ca8e6c92a21ee938d7a6a9aedf)
(b 201
(b 135
(k 0x56a64a51724497a4a96eeb274af29c3f9724997a1267b569b6cf16eb337c939666fa8c5b8fe0ed26789b2528aa9fd5e1b6d751871bc48143d12a9)
(k 0xbd4fbdcc13441f2bd7197270a1e910f16c9f275952a70ad5b97a2ccc936d46538a71fc38ca333a46b724443d12c9049addf2879226c912db54b5c1fea3498d69c94a5ba1edf))
(b 110
(k 0x29cd721e5c9a29b22cd51362e4a70ec5b60aaea6de20ed549fdaed310f6b9be6c9f293a123c50f4cd27425a765)
(k 0xe34250f07f4c9ae9d1aced3c4425c6799a6978d587a243b64674a4e3b4d53e5ae7bcdc4fdc613f7ca12a934cc7355aedb))))))
(b 112
(b 156
(b 94
(k 0x4745abcd33b423aaa3395a76c0d11)
(b 104
(k 0x1448d69c0cdf28caf03d9b46371aeca7)
(k 0x37cd34dc0c206e34da1ebb444af032a6d16549135515a21e9b2a489264f6298b6318e345887aec8b264136d338f1a6fc0caf21d0404f47aecd7265c66f97ab7)))
(b 186
(k 0x95b8d769b2075529caf34c2eca657d0426d3245c140e34caecb6478f6a5)
(k 0x152d54ec9549d0f3dc1ed5a7b9269cb5c9685dbdc8b26e8269a8ebcaeaae9034b4bb0932fadcd322e7216e631ec6709b238ce7b9a68baac24ed)))
(b 100
(b 126
(k 0x1aea915d6f8d335d5247821a646314ecaa306fb5546539724d9830308b719ae69854a4daa479332d1320db7594d5d3b52d2d9e231916bb)
(b 176
(k 0xe37bb3c879b2a71529b0d5789b6718a996b4c41ce121936aa8266ba5b6d88d34c4d8f26090c6996c8b359e2bb)
(b 186
(k 0x69946609af3b26c26dbe69c0cdb0719e25c9a6a7a0e87902432348b35837d82a3da4305f341078b7ce31fd74b6bb)
(k 0x1dad71e4bb354db27c5d9ee6ab0445a5a0e35d94c67abc19cb55d176db2d9336d))))
(b 126
(b 52
(k 0x4ca4c37d82719b32d4ac7c98275c0c14ae395aec46932318f6478a63fc99254d536cfea3)
(k 0x24d2d11ca51dc24cad3383699d4a6d8ef030e3478f63baec0f2bd26ca5478ee5b86aa645b1dccf4989c7f))
(b 156
(k 0x4fc4d83f5cda667916af2466f8d78789328c99295a645cec69848b4c9b51dbe45c0c4da1e5c946659a61c69933810dc6271accb47819e06e343d4abb)
(b 176
(k 0x6b2bc11adb0f87e991f2759526a836b5dc69301adc643aa8ce458435ba3c35df26ca5a71881be52d4d8a7bada67f)
(b 103
k0
(b 226
(k 0xd3819766fa1ef10eb09d5e5d9b695a06d720625a7f2648b75a9e1a7034b4f733c9b49b8c25abf3d9160bb3dcec5d9370328f2d2d9b6c1)
(k 0x2bda64d976f102a5a73b49a5a40976d70af539b64d976c1))))))))),
(b 99
(b 146
(k 0x2250b2d5174350743ce73b5232ec6295a3b51b1336287256bcd6a7397613355ddb796545f5045b13d83031417fa1676a2e79a1e3cd574c4a3869173ccff1b51b2e707a48f32e4c52d4ad2ee06f1)
(b 153
(b 90
(k 0x21f315141777998acac0a06a4bfc2d4664689e60db452dfea2a4e87899af6071d)
(k 0x266efaca7ab2b02ff6354d55441ca11cc4627db44cd771d0ff2f8e614583cf434ede5da0652bfcb7950ff198e6218bd1bd1d5b43335cf3278515e3075351516f5e98a5abfcb671))
(b 104
(k 0x430144b69d10c66508762f2925b8862d86b90c2b0bcf10ecc2879e6469a66f1425d9e2879525c9126998a1e72d6080ecca252844748a28a8ab69cc8e96d6a47)
(b 90
(k 0x3143b6161cf4b7e91a11f3d78aec810b6157989949896d4552c5e2193a478ef3d50b3cd1b3c4f752c8e27ad44489e91c4f14d6a378bcd6545525415b531474eec1)
(k 0x6660d65454c465474731fa7895a0ef2d6082f5a96c25a5b3b876c2c5698246c89304eef7234d343c32e367397693a1efd1a65dbc65e6f)))))
(b 114
(b 92
(k 0xbb5293e3c95a330375298e830623c976198aa1b922454551f55a459bc2b4bb898fa4f89e5b)
(b 141
(k 0x28c24552449464ac4cf706d378aa3ca3e6c9ee2da941e6893d6968f9eec7)
(k 0x11f78b1c5d9126393e51cbb16cca6cbf41bd5a03741a946f5db9c2ed065281e3b8222d85b2784894ca503c5b0dc33378be81)))
(b 102
(b 104
(k 0xf2b527cc72ecbd35c63a0c7306527da65e88125576399122b2ff4756d63889214111c56a4716c15923bfd9504fbcda65e976dd35f5a2f)
(b 119
(k 0x52dfa0ff1796d0b5a91275a2c06e0f9887fbdccb1e4d7238e6c720c85b7408f790edfe398207792d8bc4f17c471dc895a87ac75aee5)
(b 109
(k 0x1266391c6100c638dcdd13c3fd1d638fa3097616ad339c31394bb6e9ae2f)
(b 94
(k 0x1f5d6cb0ff2d8be968766e84b4b68b0b6dd238eeb535c0ed59178220d85600f328228b0ac8e39a5ac7)
(k 0x6545aec7d31405ef52dad4d720cdd0cb7a89e03fc6f4763bd4fd22cc5239ba394c52d479116cb065bb52b98aec5e89)))))
(b 117
(b 104
(k 0xb514c3323c6d0668e9ba418789b4f74790c368667311e178665b0891e56da38e617a73214d73b48e12a8f35cb63687b9fb8d419552d50b3fdba37)
(b 119
(k 0x3f4449fa39b1d3d0b64f922239064495a4e88d3991ee50b52d93a379468e8e647a2cdd)
(k 0x4591c5b1cc458e62dbd48323cdd2625a99613f4722b314fc837e9ce6b88b1cdea8907390cde1b8c2819e29e89e21f41728f139dbaad)))
(b 123
(b 104
(k 0x239044ab531c095827320cd71bc7904c8f1b44745e3796c0f28f20cfd6383cb9c8f569ee22567184dd60854bf4f76b83bca28b23447a8208fac8cd1d819e4f71841e51e8e96d6a37)
(k 0x4ead40515a8bc474589e39a24e50c745af4990de6e89e9198e265ca3eab40cd161fe2f8ccb6419ba93))
(k 0x6f206e53d511072bccf5569e27791d10c4716d4a4989f3d45b06f17ab493488394fd40aa49523ccb2442d8408cd26218c20669d0f24713a5b42d0346d4ab528d16d3))))))⟩,
⟨(b 132
(b 194
(b 143
(k 0x9f43b949b28ca9202f7)
(k 0xa4bdca345c8d394bb384b90ca0a936bdcad1adca4e9debd26c11e9f5e8fe5c9264d93251b7c5693649a1e5393a4794642ca3274a74c89cced1f26c8d4748b405124744f2b552d3))
(b 170
(k 0x13b5056d4752910e94ab24e8fe3ad7d37cd547682434f421c73699de6f91711)
(k 0x871e2449b26a9b66b2a50f5b44d87647a12b2c34136d33594e6c93e54946459be4ec7428cad699be1ded529cad304dfb697628e1a15a54946d337e3a99)))
(b 82
(b 147
(b 177
(k 0xe10d97ba565c9aa87a732d)
(k 0x13d09f1fd59d0cb51d4a575504017b69fe8a35a728689cae5324ed2b404d54bc2d5594ad1cef0b5959b2f74e52996de48e96a4792a9293ebea8a14fd0ad453f42a94e413c87d0a7e5a73))
(b 137
(k 0x36c7c8d2d5090a357c998f92e5a92246b4d0f4043b56e4785b24c731e4918b85b93cdb41dee5f8bac74934349903493e0249a2f2d3b4fea9)
(b 157
(k 0x891b4b71a65a93e2455a398dabd3bc3692211a6b224654b91e1c2569fd0f244db4c8f22f5174fae425e46a25a6809016da1ea30bd4b50d7b95a449a63c96d58d0b435da20277b1db6a9)
(b 117
(k 0x10748b84ef26d2928cd7)
(b 107
(k 0xad3b48b3dc35cff1d36c992c6769b73d2028b97e7b9f6accb434d3da29b68e8a0a25da4c92608f6d968772913d769ca779b204f6b8fe8b4e5014349f24e5b0b)
(k 0x172e534c5ea1e639ae79895a1e9c9da7f475a64f8b91fc9b6ca5cef))))))
(b 92
(b 177
(k 0x1db3d4750f1527798e5d972709bf2d43511)
(b 89
(k 0x2e46ba025c90e3c9de46bac1dad36baa40a63badd1d4b552d526cd9)
(k 0x1aaa32f4b925c9b1ee1df2b3dca36f9da28daa12a7bb7d777904ba94d6b68b6ca4a93546f9aaef1debb7f82548d6fad4c734c5daa4b93565a731415d97a6aa1a152d54c8a92ed169d)))
(b 192
(b 117
(k 0x1071fe359164c8eedf)
(b 107
(k 0x1daff4749922d11076b4e7a6ca3a868d95253b475fe890de4e91602986eda76932253f876a308b448ff2d)
(k 0xff5ec7d270d32e49b448da51a5cf30974aa220e653274953687bde546df0535184493249ab4971dc8d2741c4fe4c8d649876a32d5a6d5)))
(b 202
(b 62
(k 0xa911254a166f97688a94db091759be2d9aa8712e469725e9be23e89548d5519367f10e6a8bd21cd536cb69d)
(k 0x25e3e8975b4cf3364df2549b22cef0c6498fe5189e4e8961bcef28d16a905692ed32f4a3275d685824d5a4eb4daa1169d2945b2fc4f36d1124d520d70f1e2df3b5762b))
(k 0x1fceb2657d40cd53bd0b2ec759aa3fa828bbfc45dd70d0d5699de6d9366c952859be0896995277946eb2ec3b5a6d53650b37d6e22e80bad0b2ecdf86d951d)))))),
⟨(b 141
(b 187
(b 170
(k 0xed414a54ecb72770f03ead4ac17d36569123d81ccbe4fa6ca52b48ea1)
(b 114
(k 0x1ec1127fbc8f716cf645aa45708b549465394a4baccdf0594a627de4473f8ee3d8be6350f29682a11425492e568f26f8f68f)
(b 122
(k 0x17d428790f94a229b044c3d6222c7f539294cd52db38453942478f6ad)
(k 0x50ab428616528fe0ff0b284a72b48715e7aa096c8f07f569013dd414a52327d367b44485ada829ee889b610fc1c2d05216db1d47b3867a8b))))
(b 122
(k 0x1eeb12848734cd129c7b09743d3605f4b9122da6d42318ea3d89b5683f8be97555b72d06da5c8e438fe688b656abc162971ddb64391e09b3f87d5b11)
(b 114
(k 0x969463d99a88ca4468c6509125293e4d93b08c549ec7d27d2f0b0a1968eadf)
(k 0x549c256a84771ccdf23c21d365093a5295e0b31d537290db9494aa137e5a5b0ad26ccb949beff15a2d82f3293acb5367b044a84a3709da43a1e8581edee80a172d2bd1121d364f50b0aca3445b68b))))
(b 131
(b 132
(k 0x142b51ed4d07f5abfc9703aa84875a97a609ee8b264378fe7f8f6ad)
(b 102
(k 0x68bdcf139416e8f22c5b295a2329ce43c2ca0a2e789ca345cf1f0f727cea4492e1de332648f21c5317c3dcea5b689e2cb)
(k 0x22c1328f22e167ba6622cf5225968fac47b0f747d5a5a93e504b51417295a4a5ee8f40552b7)))
(b 121
(b 99
(k 0xcf30c5f1fc5b28c4a5664b85721c5b1fd866f90b144973d9972d264889ee3da16186732647b58ca5a890b4cd41469ff1f)
(k 0x11f3fc4f5b65ea2c5307f4b97a7095ac32642bef2969fe59932166e147cdb4a4df344bd4595a08e9728d1f21d112b49925586b11ec459467f90e3d932568872b6224f4ff4cce12647b2b63ecf))
(b 161
(b 187
(k 0x4a52339d3b40428536709a26d95a88c5d33)
(b 180
(k 0x9758a16d32e41425f6793e3c9625ae16d131caab7c27d36878b643ac69c9dacb)
(k 0x34cf2b508725cd1699c26c8872848b38596892b41bda6658aa9e5bea302d9869b688db5894e136791b6c36984dc3c1fcf64c9e596af)))
(b 111
(k 0x1d42367577b2cb742c94a66659be5abdc5eb94b947cad12d4f5272e497659666f8b51b48921c9728caf61b8432e362659e4796e0b73d22d5e598da1419d97d018fa161973b2d4f729ce542dded1)
(k 0x44a9cef38410edb1d47b50b2cc73dc5bb7cd9095b7d8e5a8c32848f6345d1e4db4e51f6888fbdd0b32ca7344c336c3ddbe8f91f42da272a853f01)))))),
(b 146
(b 149
k0
(b 156
(k 0x892f5075043e50b2b59a15af14063f2328c6688925c102795496614a49aa51224cb32dd2f1f6b9465398f0f)
(k 0x27a598f73985cb50347cf948c8f9f34143cdf13752d23336161232ce3ed734ca78794634d0f48cdf36e0729)))
(b 156
(b 114
(b 187
(k 0x1e2cd093768b0cdd235083c9eca12c566d112e21f61044c3e526f2c27b54a7a224ed24ca75988124cb326ca350b5cdf)
(k 0xdf4ec7ca76d722454b44c742c2cdae949a311087aa5ae5a9a20f2ad35c48d4256b4616cd))
(b 98
(b 179
(k 0x25d623cb34c70971e5117c83ca6cb32c4a78f91285b5ca3)
(k 0x142cd47d112cc35df28596667a3ead08fa84cf569365198215b0b3451131e8e1be67c86561aea323ca133cd1604df9cc1451e667898e608df95942f5))
(b 82
(k 0x66c2ca11429da3ead4e51115a8f8081b0aa5371f6b94663c3c345a65f9be4da22f5)
(k 0xd742c66a165863e973448708fc3d4e589365eb2cdf2169194614b8d0ff392cac0a3ea121e0a8893b47ccd445eb3d))))
(b 126
(k 0x3d9529ec8d0b27b2d384db0f9b28563e6526789d96ef94b44b656df43cdb33cf6f52da85a5a6f825c573fea55da888742c7f2a44b2949347cdb37e7a9499f11)
(b 76
(b 164
(k 0x27ce544c728c37095ab11cacd0cb879625b95a619b6f12aa53a5a4d8f633c9b3b4db5163ec1)
(b 168
(k 0x32d23534e11ed3b3351f4f415b23669beb736c35db66f9c25691e669632d)
(b 174
(k 0x65a6453b0cb736c20713c6986ae8b730d5d6b8b72ba9940cc378ca42cb0b5b9466f99603fac8ff654c9666782654f036192733513304df4065b39)
(k 0x8fadc7b37c7f33cdb1237899aae8f934cdf5b9826da7b29))))
(b 56
(b 131
(k 0x8f9626b1ed6d2fccf3b4f50a18f9f2b7)
(b 194
(k 0xc32d4e12cc2ccdf32cc32fcd9809ca9f0a16f98654996859f659ac4136df3d87f618ce58966c117970b0282aa2a0a1e6d9dad7)
(k 0x1455b9da699826b9ec6b414c305bc4cc12c50f7a9da1663dc4ceda29ae8289e9866b3eeb31f0d794880b0d297aa0a35a4303)))
(k 0x2853e58bd4c30d77da3e8996e6fa172d27a50932cd07f619be6796e33cae4f858c3ca1345713b4f130d6711))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x100000000c0100100010000000400000000000000000000, 0x40000000000000000000010000004004104d1010401000000000000000000000000000) ∧
ClosedState 279 (0x10000002040100100400000000000000000000000000000, 0x40000000000000000000000005024004944d0050000000000000000000000000000000)) ∧
(ClosedState 279 (0x400000002000040100100400000000000000000000000000000, 0x40000000000000000100100110004014104d0010000000000000000000000000000000) ∧
ClosedState 279 (0x402000040100100400000000000000000000000000000, 0x40000000000000001104110100004004104d0010000000000000000000000000000000))) ∧
((ClosedState 279 (0xc0100100440000000000000000000000000000, 0x40000000000000000000000008025084114d0010800000000000000000000000000000) ∧
ClosedState 279 (0x10000080040100100400000000000000000000000000000, 0x40000000000000000040100000024024944d0050000000000000000000000000000000)) ∧
(ClosedState 279 (0xc0100100400000000000000000000000000000, 0x40000000000000000000000008025084114d0010840000000000000000000000000000) ∧
(ClosedState 279 (0x10002000040300100400000000000000000000000000000, 0x40000000000000000000000000004004144d0050000000000000000000000000000000) ∧
ClosedState 279 (0x10000002000040100100400080000000000000000000000000, 0x40000000000000000000000100004004104d0010000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x100000000c0100100010000400000000000000000000000, 0x40000000000000000000000000004004104d0010400000000400000000000000000000) ∧
ClosedState 279 (0x100000000c0100100050000000000000000000000000000, 0x40000000000000000000000000004004104d0010400000400400000000000000000000)) ∧
(ClosedState 279 (0x4000000001000c0100100400000000000000000000000000000, 0x40000000000000000000000000024004104d0010000000000000000000000000000000) ∧
ClosedState 279 (0x10000002044100100400000000000000000000000000000, 0x40000000000000000000000004024004904d0010000000000000000000000000000000))) ∧
((ClosedState 279 (0x10000002008040100100400000000000000000000000000000, 0x40000000000000000000000100004004104d0010204080000000000000000000000000) ∧
ClosedState 279 (0x100000000402000040100100400000000000000000000000000000, 0x40000000000000000104110100004004104d0010000000000000000000000000000000)) ∧
(ClosedState 279 (0xc000000c0100100400000000000000000000000000000, 0x40000000000000000000000000025084114d0010000000000000000000000000000000) ∧
(ClosedState 279 (0x100000000c0101100010000000400000000000000000000, 0x40000000000000000000000000004004104d0010400000000000000000000000000000) ∧
ClosedState 279 (0x10000080040100140400000000000000000000000000000, 0x40000000000000000000100000024024944d0010000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 180
(b 66
(b 104
(k 0xcabb1feb5304ad35c5aa82254834b5395a576371aa40576728b228b414b56a6095a6b91c2672d4e6dab485ac04f11f68a419fe571e678a3a759ca459ae1b89ba550b26ce75d95a8f)
(b 153
(k 0x80a3cfd22c9b078a6ea27ea8a7ac7426caea09fa799eb3d1455ba9e5a9427ea2e0b50da6cb72a4bd24e66ff)
(k 0x6abfd6d4b51d42cf130422eef4d9e67a9433d0ae3a92616a78cf50b23cd74d9528b0b55093e4f4a1499ae1ce915698d2e49f2ed6f13)))
(b 86
(k 0x1bf1d2441e54a4ed3d31d768e9be6ba2672856b9522370da13e458b922b708111d4a639fa439ca3b8bea1)
(b 56
(b 102
(k 0x9b2d4d52f426e7a8b2b4b71331db944fa1e44896bacf145cf3328bb2f4ad315fea50f3b68810e693134ad32d177f96ec7)
(b 93
(k 0x3994cb74f4371d626cb799aca8583c49e87d067ae517a449265bb1c2255e5b97a4984cd768d42ccb37d368b)
(k 0x282bb32a949f0bb529829b32c10a5d9ae375297a498314e66ba94934596f3b3029e889adcc722d3da2a5b170851cd4a4a9261596ba951613d5aa2d36df)))
(b 186
(k 0x5da94116fd449ea18a3723d4b3b26c278062bc9b4dce700e6621814536e585a446b8ea5e839aecd7528f11cd594db7c076033b8bd47c712b4af1b896278bea1)
(b 46
(k 0x13e7317550a4c9ea6c432b4b716e032aed169e8c269a94932de7611ea524dbe4d8819e72d3c4498e6ff50d64142f5395120c5999be205426ba2e375295a9e8285fee54d82b4c78ba3d6f45)
(k 0x5b666ff364c114d3d050a6ceb7fa168faca9eb94137552bd6d5a4ae5486e5091e8b))))))
(b 204
(b 146
(b 102
(b 169
(k 0x2b4d30656fa669dad4f127c3bd6a5693e9db2c34dde80b1c569364497a51cbd27692819cebb)
(k 0x1122f2d5dec72ec449013bca5225fe8795aeb26ce70936380bdfef35a97673c0c46d36529e637e0689aa2569d68fa1ef1))
(b 99
(k 0xa4ccd22e53cc6fa1a8ba1ef105dccd229e996a382d666ef2edbe8bbf422e5739e668f9e6a382dad44f224bb6fa3703)
(b 117
(k 0x5ead602eb39d032b45aa0295912819036fbbc57d4a489bef1025512569833b1b8952f4e72d89e2b57320c5b0e71baf44f48a8e294bd14a5b1b49513dbefd)
(k 0x16a56cecdf07e8bd0977a44237159da1a11ead819be8ba12489ce089529233337d1f78a02c5))))
(b 153
(b 170
(k 0x9105b24473655174d86e3c90a4598aef02dd7d365ba9a8ba3b033dc294d31b96e2d53335481244bd2d9833b0915e8bd1b9ee5296e989169d8e6a389f294b52b42d6e69b43c1373d4cc5e47af4b6bb)
(b 114
(k 0xa99dbf51f3cd4d10375c24a2a1e809d6a69e65b23e2e90a3e93662952f7)
(k 0x7bc251f23e93a128783dd4a4dc0cfd43d3799c756551ceb4545d9e68a82da6d154ed176051d20e06153152bf3331d0f7ecf44da1e5b51d819273551f3dceb43e134d)))
(b 104
(b 66
(k 0x23ad737c154794555a22cdf51d155a9ae8fb14d5099c0d6a6ba3a60a6cb71fa759ce809ee8aa8a1cf7323c9b2d5e2284eb4ec1986eb54adfebb)
(b 186
(k 0x2d479628dcdf2ecd551d1f0f1285013dc6f51)
(b 86
(k 0x789ee42e361aa68dc1771f3dc6e2badc8718e00976a1)
(k 0x2ed16509ee374541825d8de760bb39942f716a4f9ee608deb2ff45cc68bb0f73149b1b75b33142df4f5feb296e16a37284ef2ed073ac5d936ff406da8a9013f4f11825dbfe8a47))))
(b 125
(k 0x21ab4912f48924c51926699228b1cc4f9de98a3a489e251906bb12611aea2b62a077aec8e3c8c24995a2f17d1d7fa8a41a84455e67e91f3dcfd2ec8f419fe14944bdcf147e12b7)
(b 90
(b 121
(k 0xa5b14bd081c5cf73ba6ceb)
(b 117
(k 0x12b4fd0f40cb74ecf721aa59ee81a569b0d7509ee8913d298f77fa3e95a8a8a9d6bd)
(k 0x3ac8908946d039ea8e5e936788fd131508b6ef45cbd9982da66c551ccb7b9d6b52dc87a027588ad2c8aaf51d7b844badfad7)))
(k 0x69bac56bdcc112b6a9ee75bfc833c426cd5a49ce7984fa6d23789833d0ef4f5221e2ad1f491628b5224933fcad50841a445b13343cf177984455d828dae8934cf10f2d50f130aed6f13))))))
(b 216
(b 48
(b 114
(k 0x27685a0448976e731c40e9680b5c35cdf1b46637c912b4de13ea51847d24427e6648b94b68f)
(b 104
(b 102
(k 0x11279bf51b2f47997ae71124293e3c8b6b503c91cca318c2d7)
(k 0x12d9d9be3311c3cc3b5a91e399ae73b4c112c1999ce5691e1128b214796b8145164791a428773b22af74054d4756ac508ba39ae4b4332f54d35ce62d865020a54663296cd71b4ed3dd1ebb))
(b 109
(k 0x40c76d313383a2a7e99647b14ca9babb0a2328c23e8b6a1)
(k 0x1223b5359537cf723c9fa56a3a367982465ac528e7fb2a9691e399eebb4f51d0ff178e6a17ea240e2a1458e67292a4493e2a87fb95763c91ebd))))
(b 60
(b 114
(k 0x27c5b0e5204b66cbf45d922e70e73b6f2d709104933729ae45a6c27dbe3fd371754542d2d2d9ce8f06f779e2459ae0f2ef638a3bfd151de7fd35cb09)
(b 99
(b 146
(k 0x3946d11f7296a5da16a1304999de81a363b6167fa0278a448da067884cddeb585a02df)
(k 0x32e66f7245154ac3f522789823f5ee6f9f42372f489ae798c13c4d72edbe1fe1796cd71bd1d7ba2c47dee6ba9a23a9ee0d2f3fd0123ef70ef8ad36f64754d2d44cf071b404d73cc5ebdce2e5))
(b 119
(k 0x254c505aa2cdd3952a51aec7316a7398a6b87639a442ecb63e9ba6393e4485aa122f225ca39a848f)
(k 0x5aa44cb37c8f1cd4d3dc3ddae6e91a3c8a27796a4f845b5c9f2ed4242a247298a3c886479966b8611bce5488fa1f4e53dcb539cf335d42ad))))
(b 102
(b 104
(k 0x5a90e28902739ae088e63f5454f4f33dd4d1365dbfc8fad)
(b 44
(b 99
(k 0x2d91c16c724088a30876448a28b17c5d9e25aa027fb74144da30a7a1da3e4f4ff424b6e5)
(k 0x1bb0102b32a2ce50b57e9224f98a6b9ca931d437576728cb3e96a6bab4639222d8c25a8fa0cabb21230ad4890ed160a2d7185cabd))
(k 0x5a9149d1765a872a07794b5361d8a277224145ba198962d839936331225a93e308ecbe0f7329367d114d31cc9996ae535c4b56abca2c35c6239b1c8e93)))
(b 66
(b 99
(k 0x5abdc245e27b87eccd0b4f4df5a91e8b5347b9fe799e26aa943cdbe609e25d93d45606dd0ff535de7ba16a29ba57a3ee5)
(k 0x21526b514aad4249d23c6d3549f1ca30926911cc4885a8bc5f23d265e87fccc9d528932748f2955ac51ba3a92a229160363322c8f5e82d5fe172754abb))
(b 90
(b 56
(k 0x9b5d8ea609525e9b48924c21926859de7597a910b5528ea5e926608bb304b54db7c4ed8a6b8960a521994935a9d6f7)
(k 0x6fb7417a340f0dd219269d9ee5294426c8649a760869b424d712c896f89b0bc4b7b99401949b5c5e4780c30b1656a2f2ecc12249d6f89b1764d94a4391e6513617b05ee33))
(k 0x5295a6d3dc23c896f847a94da2a90a7baec3755a4f9ae911e672899bf51b394f140d156e9ee9b136478da0781374d7286cbe4389b10c4f9ee4da948e73))))))
(b 60
(b 252
(b 146
(b 99
(k 0x1098fa855f0e72084a44aa68e9973310350d1c40de28d9e6a9982df05132de2729fb17404caa3a6f8f3a2a7b0b)
(k 0x44bbcc52b4d30fd65a06849d66fa0285899c250b3157a9128e179ce99832e8f4951512a896d84a8517))
(b 176
(b 210
(k 0xff3dc7595b134043dd6e5098ac704c9bc5377a06579eee5)
(k 0x23a5313602f5eaecad13397a6ca17f96e4cd24a3863d25137ba3e85a2e8e822eeb44d24f747dcb450f7abada289d69592b5b62680875bdca13f52b45d8f2d))
(b 186
(k 0x3959535c8f22c7334ca11337291650af47e9163bcf197a06a69be6b9ee2930b45cff2854d3ddca9b)
(b 206
(k 0x54d2342d17085bb4f34d97a5b9766bcf5010bb85a8e56a46a6a2f130fd2ddee8bb1c47dee8ba9a809fee5)
(k 0x979763eb0a5baeaabafa15f179eaa22644dcb53d196ff09b3ea02b7ca9bc7796a45902569ce0ff99b94094d96e39822def2d3953d09b7bbfcb76d)))))
(b 146
(k 0x16b3727c25522509de629e6891de3c9ca858ff5dab4525ca42d01425553fd76a898abd1766f878d266660a5a8aa3e72886a4545395173ce169b)
(b 153
(k 0x525810574256e10184aed3bbed144068aa4a762daa36d08abfd6a6ba167b8de1bd755e4ff3dd654050b84d3477aa285a2ea4a3e7ba76a69af1d)
(b 125
(k 0x1eea291cd745cef3f4176897ea9a77a2e569bc2f5766bc742edee7e95a788a9add4d314a147517595df09)
(b 181
(k 0x13b5556d524526171d2465da034d)
(k 0xf7304969bc5b1825d9ef651371d0fd808a4c254d475367b9d6554df2eccb5251f454eb4583dd76bd314d33bc2272a56adc9913379a1e76a3625a777b91278a6cdf2f))))))
k0)))),
(b 206
(b 171
(b 114
(b 92
(k 0xa134944952c4588f2972e4355524f9bc8d142549ee5d8da46a1e4a83fa245f1e46d2fd2e33)
(k 0xd5089a19aa5c94e4b91a688ae3db9c3192e0b6d127c97508973d91a45ad51f13e5090a3f9624a91a4c8ee354f6bf0977b9aa4893e3b91a47c973d9b61a65e9468925cbb1ec8d1525197a46c7d42d7))
(b 119
(k 0x25c2a49f4592e225625292253bdc11acf2c52e95097459728fb6c66872cb49728c7b3344299a3d9ca6194686256d78f8369132d3fcb13bc448be619fe45a3412c5b96b35a2a1)
(b 144
(k 0xd135d1f08b438fe3992e196b15949f50aa32d14d4d0b9a89ce6586f67942990b56aa86659ae264a927caf2d4d743851b9cd74b8379fc9927c795ca3ec3)
(k 0xa11427fa1ecb3547fafc8f044b34a9659fe334ff43d6a9398e7f1323982668eb134ca38ba820b1a3c1d495a85d9124aac48d244d337ca7344a3285ce2c57ee135c284f60925b4c91e35c7b2cdfea5))))
(b 141
(b 170
(k 0xd35acdf19a3ccd28d3d20e589a6a11ec27e52479423da948704b9fc662394a4790e3dab428c516fa0e878a143da2284ed3dd2b4a63ebd)
(b 114
(k 0xd32c4cd0a9879624b8f66999a15a8f1fc5b1dca51ee22f32f4a3157285e268a8287c1c10d1e529426d8a3458fe3d8f2f7)
(b 122
(k 0xd34bbed0f32c4b95253912699964693ef307f5890e50952ad37c2447b969f6bd)
(b 90
(k 0x890bcf4a33dc2c44744946a120e47d073ed4288946159663da7abd)
(k 0x2a5b6f32f49f43d070a1529b63fa0e7d850bccfb2bc5795a7f41c669e68790e83a94bd9e96c41e7a798f311d0756a1e5e9ee7b)))))
(b 131
(b 114
(b 92
(k 0xbaa13c4d51bc792e4952b52b1236a9da5694245bec739a293a0e8fbdd0f)
(k 0x1fd2b05d6d4a47b1f4078f648cee4f9162b94a2f9ff411ee4892a459323d9073ecf750b9c07cc6246d117c3fa46278ee2d98d42458f6b50a5449224a8534c8be4f8ee28c5b3d831c8cf739542bf))
(b 170
(k 0x11741284a51ec0fe8b2247717d424395a52a523dad49f97acb10e528f6bf)
(b 90
(k 0x32c18c1f50ad42856aa099668a2411f0f588b57b9962247707f31ad5331943bb2c224c68f17d42bd)
(k 0x9f2847f3bcd32ec14a1f5099e1fca14cce72fc5eb2e7aa0a9a5b0a59297e1765fa5b073dd413ecb67b07bafca15291e7399687850d04d32c43ed627bb9d5a99))))
(b 121
(k 0x8ba2c9142cbb739323dbed1f37c07f7db0c7b22dce65bdc7b95a5d912529c30713d2d8ae5a8e6162db45ccf4458616a85b6ced3dd16658f6f30df39996ff)
(b 161
(k 0x859770739cdb1e5230bb76a1edf11e2099673b4c6f9a6659626da3e7395b1b20e69a469dabe8f85bad5be36dce9745c45da66f962444a13452b43c795b91145ca32d4e16d95af3)
(b 111
(k 0x56b4c8943cef08d8a28b77b2ce137c7f9e62fa72b92ec1cf653cdc215efb1b5110d188bcd1f2ecef6da0e7f823c3e3b8af1134c39d4677a3ed537d6e0a2e53ec6d47d073dd7b27)
(k 0xef6db2ca937c4896e539e677ae4bb)))))))
(b 216
(b 141
(b 76
(k 0x7b9e986db0f7618f6bd2bca52b47b9f6458b122cdb8fa0208f5ea2cc368cb42c60e549a65e9464ad0f80adc5ba1e21ebd3190f2f4f7689863d95a438892f50f2b63eff)
(b 56
(b 170
(k 0x4f96ea127493194ad16ea9244a723425cbed316eb122ccb03353af745a46768a256a1ebd)
(b 194
(k 0x1dc931ccb1244631015d9ecc327434d0f47ccd1ede67b84fc850f47e027da8436d5269996588225ef1f08980a0e7d8bed11ed7a8b)
(k 0xd6a12f50f0bec0aca284f62bc6b224bd45cf46d976579224e8f6458f75eb0c12f75a6a0e48447e0ef14cc58a0f0fc69dab7)))
(b 170
(k 0x2351eb706d2856e43a2245ac4a505f5ba8ccb1eea495aa39da87a22bd)
(k 0x10778aaab721ec33b5112bc31ab722de2a89db3d08f258d63992617a7717c8f5094a16280a0e8f294635b82c51eb7284f70a1809662791ebd45cb487))))
(b 131
(b 66
(k 0xb69dd3517c7b0a12f8f65795a4fd34a521c8b1e281a1e5797e508a0c3cbf39cfb3c71a10ead76cf45b9260bd3194a4990ea133cb95a82f5a2a122dce17aa121d972d)
(b 76
(k 0x2b4589225e9ac93294ff0a5918be4fafc162ef99a2c568ed3ecad47a16122a373a02879fe3549f3fced24d7eb7)
(b 90
(k 0x5abbc89504ff2c49739c5a8e70ee448ca999972d509da7faf4b7)
(k 0x25c9d5d9626b18c5f1dc0dd767b24c4b67a044af53343ecb2d5345f48cd6258cb48dfea1063508f62f828526772346b17c7b5aa4ab7))))
(b 161
(b 163
(k 0xb147d0f3b48b30cff1ec2dda6809bf030b99297e8fa8d112b4cb)
(b 97
(k 0x16edf1865bac50134c731e48b020f495d9ac7b928c32dc7b738e6459fe47)
(k 0x1252fd0f14e5196e529428795ae73b4ff37ccb17e5190f6fa3e93a6669851b6dce6590493a0e42d6239da65190f658df32dff1b)))
(b 171
(b 170
(k 0x1aab6858bdca11b4ef5a8cc87926cb08fadc932951e3d942bf)
(b 194
(k 0x5bac4bd086af9ca4297b792e4525c290a1e33cdf251a277a1e5eb2cc597a6894a958f736d825b8a12250f2dcb32f562e7)
(k 0x8b2f71b0f4fd7549521073dd64e708c12fc8f2d49f496062ce1e13f5130e434d)))
(b 121
(k 0x4bc618f61625e93a4894a51cee065692730c8b7bb9cdf0e70bb43916578f6ed9e881ac4bb6193b494734ccb532e5b070db9ea5a598db6195a3d8aab9cb532cf73b51652bcc2fe0e5a996ff)
(b 111
(b 191
(k 0x1ff332d483a5ab4a4299b8421ef6b2a9a495864f95e45b6c144ee458de3fc6f479deb7099c448f4952d3dca28f90740cb5494bebd)
(k 0xef3cd0f103aa9165b9e6633fc40e7a36e5a4f966a695a459fe870be81a5a5ba1e7fae42244739daa6991697))
(k 0xb95bb7cad384d525cbb2d436de67b9fecb)))))))
(b 226
(b 66
(b 133
(k 0x2fc81982889ef273ec6a9da87a067b82fadd0f2658d4b542cd1113850f58976f11ce87a6aa69ee6da825fc0446df65b8f26d95e95a22768b3334af22c50a527b9672d2ee1ed7)
(b 115
(k 0x13f0336d393b50f3ec76a1e9c93296a6639e065ab344a9aa549324e52d8793f010b183a025d9be69996f1)
(b 127
k0
(k 0x1133c5012ecbd0892edce5fb049e9dacd07b969165994276b5c3cd9a1f680c9cf109f4056ecd5f97a06dac5833b2ecf7739a62ca91d5c9f22d114050722280a0ef14cc949ee5e966459e283c3daf1f))))
(b 76
(b 133
(k 0x4ee06b193a0f3339cfb3dccb1a66d976f10e78797e7b9b70105bc0552539267f93e5d94a57986d7)
(b 115
(k 0x9cc0ced32ce743cbf3fc1e6065f9ce76a1ecd0d35ba0e6d976819be878d336de67fbc4619b69684f36dce7f91e6796e3fd7f01)
(b 187
(k 0x22e76fb40cff40413f274056e7f97660afc96853bde1e5295a769868090f1fc8b2b5fed7)
(k 0x3ccc149cff43cef0f75b97e7f916cd206739be87bc4879fe4596ed7045cedce399664f9e28091e2952d2cc8b23cc36b97e24a8122cc333c8f1166199e5bb9c599864591ed72feaa63))))
(b 171
(k 0x4b44b4f621f2d4d4f149cc35a92d41d492dccd73a5ccb1b6588f267a1e5bae4ff21e9290f2d5795ace796b451f)
(b 161
(k 0x2ecb11ecb7334df1e45bb4d2332c87a6665a2cff)
(k 0xf683b9cff37c37e66738a94cd0f2dcef17aff58c9ccb0f77393e6f9a6659de09761c0c893bcb92dcff58c4c34d5a5d94a25a7f8fe8f9eccb509620893d94ae724c7f5b8c6a84b543cb732d16cd)))))
(b 76
(b 236
(b 141
(k 0x13530d251b687a273d3ec4057b4488b404db5488f2cd2947e1e99cb423c7baa8d0ade7a7d887ded232b652ff)
(b 171
(k 0x1fcb730c5e8f647cb4db2fcff)
(b 161
(k 0xbeaca9aadd1b1b6c310f79cf4ff)
(k 0x18683b9cfb3fc769f6819fecd047c3d6273a4a5f894c0d173067a61823d633332dff27022d82e723cbf20651aaa527d9fe0589fe073d3dcff4390327cb73ed3530d2d3fd7313))))
(b 171
(k 0x2cab9087b44d6035c85393f89f652991e4f8b736cbf3d9674d0b735c9e3f9b64785eb9c995ec68972539170f67cb4ff)
(b 141
(k 0xa6bdc57a9afb41c7b9f63ed0f689672d21caa8f6ff)
(b 181
(k 0xe74f503c6d55255e53921d611034f90e7ba1e77d342e6067991645c8f2cccfaacb4ff)
(k 0x79c0c8b41ccb264799663da0e679972d20e5fa9a96996cd3fc3d82bd7f033ecf7a69da40caf4e50f9e90332cc1494cd39e5a32dff27)))))
(b 202
(k 0x6bb6c9ca3687c44bf14193a263b59a45de2a382c5b656bc5af071de9da266f97a69887ccd9a34de303)
(b 194
(k 0x166e7334cb0f339ccb43cb55899b2732a88a528b97265c4cbca2e4c9e65e9125489228596284a92f50f73c042a6f787a222ca7f294a17d8d10a131c3c7f47e02d7)
(k 0x1033c4779ce789ae4e6027bb0ced)))))))⟩,
⟨(b 168
(b 146
(b 194
(b 102
(k 0x9b1dc8905ee46168f8fcbb1361373f2247b1ae168197637cd73963e3fde439e1687946839769d)
(k 0x38cbd34c1b5a68f037a948f1fc244de7b85a1ea92743f9223db0c26cb6478ae26cfe4e97ecb12a7183fb8c9541cf681a3e87b7c2a50d26dc68199623e1e69a3e6f93abb))
(b 82
(k 0x78c5cdf43cc312765a6673a1e6fced030bf529426593b285ce699be0dea587aec5f926a09b628ca93f82737cbd0fd431f)
(b 222
(k 0x21e0feed30e2ea348d0b40c142e391839d4a50c2e4e17e37a6e1e6faec0e550977792fd89cc903ba83f95e731f)
(k 0x4353749d0b4cc2853686a26699bebb081de5593c6ae93aea999dac495f37cd34ed172eea31f))))
(b 126
(b 82
(k 0x2452ebd34c4b57a4b839d12d351a3e4fbac1bcad4496a4a92e4fb5409b48b8d6e4edce9497ebb03f14d1f5156e6d926a9)
(b 194
(k 0x6d19c6335517244a91dc469266a92a4da164e848a95523b96c529aa4b9125197639c8947d0b479366b054b8dd685ae26aa524e8bd28c9b2a51e8b)
(k 0xe743c769163592e479265ba731f15a719ab03122458ce4b91e54a1a2596ea30534784da3ca335a1a258e34593abb)))
(b 76
(b 141
(k 0xf10a993a1e7b595392a2ca95187abc578f687adaed0c77685db8e1e799be1c70b1170f37d0d45d532d)
(b 151
(k 0x3dadc12357699826fa8c9b054a456e609be12260aa536639972d1a6659be45936af09b5bb1aac91e4584da2cb7a2833922b72fcb8a2e5a0899d9ed5ebb)
(k 0xaf073cb4bf549aa244a722c9b6583d916e75d9bec102be76a7659aa1229499682952a320aa2abda68f96540c53abd3b47cb76f8d51aca52dcad36c57c1576f1)))
(b 206
(b 194
(k 0x45cf30a972a870f37d0704dae28b12c7b2dcbf2b83a9170f1fd294952345ef2e307b3f93a1987b244a72fcb645cf339d072ecdf27516c1)
(k 0xf135d232f29d9821368b43eca13a8c44ef24e826e4e5745aec10f5bde5c6789466b9ec088609367b244d729cbb1c66ba1e6d9aa8b2b94a3553aaf))
(b 216
(k 0x35a85650a1768d67b24c8f06b45926af10f6b88799dc64793e7acb4968662d9be1366bcb54225a67498ee608a116cc1644f6478fc4b4d615ef12d93e9d)
(k 0xc304dc0cf14ed2327d1f306f2939eced02ee5f0f41dc72d27430d398185341d2344ced1ae4d942769a654c7cf64e834e0e4d9bee34151f2746fa3eab98e548ad1eca12949d87b5e5a5b))))))
(b 164
(b 186
(b 121
(k 0x48d0b1e4e547c395ce5e99645a9c117576795e6c922df07b4baa676b02729123e6068da6c369c6949165497e8d88b54cbf4ecb3738c3275bebb)
(b 101
(k 0x1290cd5e6f19e489be4d84eb7ce321d762b97e5096c26dbe5e9128f95e6ca2c1e5be0571b6bee337d7672a52565415c5294d9427b)
(b 151
(k 0x122bd67cecdf2fca126c1175369abc136ad679f26a9166f843dbe9b6197f0308b5786d9ecc32848b4394608e8b16ce759845ca5515655736cdebb)
(k 0xa3a9c28596bb1fc8b24410f94a76bb2bc9b286a63034781b4c22d4e5093651ca3819221bd3727576df))))
(b 151
(b 192
(k 0x2da89cb43d916bb0ee1f96d24c8e3f8a126cbb2d84f0312d2ee8ab3103569aa54a5a5b9be17b034d9960da912249b22d766f)
(k 0x12d8991c0a179d665a5da8a93a4a4b4378b6bb394af89a0f2f0bb8785dcb559899be959031be4b3b141818dea284eef25fdb46f51481ac6838bb73d665b23))
(b 121
(k 0x1cebb26d2b504db29d5f1da6d9ab2337c1225fd14d96565a6fc2c73a166ca3e919ca6d9bf3b0f95f9be4d9165d8bb26d6628b2b36cd54e82a54e85bccf932cd9244bb37cdf29)
(b 161
(b 192
(k 0x771fc9d0ee4e8be458f657d64b30bb37e3e83d141769d65a064da0e6c91b40da65b14e5da1e69822ebabb29c9ba28d337ccb1be69aeeb248865d4d03574f310f46cd5a9a06d3367026f)
(k 0x1034951f1be5d8de92c8c51eb292cec5b))
(k 0x12aa768bcc0a1a3ab5cad93e52f244bb)))))
(b 192
(b 76
(b 174
(b 161
(k 0xefaedb45764e7fb1a9cacb590bbb29de4d95f4513b53936779a26d9be6a82a55e51bb50310351b54db6995d474db51d534fd7781)
(k 0xef1f277c74bb37cff1b2619ca5999e7c9aa659be5db04d30a3769366f97a7c9760db5d95e9dbe43ccd346d27c0bb4d55488f4ad1d36db2d7))
(b 158
(k 0x35c6d0f514c90d3358f61a64d96c6b5563e9d95e77a94b8831acf49b8ca7126d7ac854b8ca73ccef26c43d527185b1fc9b65b5f022a4a764cb428d0f9d9a606996c7b32f02d78f913475dedb)
(b 170
(k 0x26d9d3bcbb069b5702a38b1a8f81355ae4fa5693869ab4d52ed920899d93e5dd2c5da6cd971adc17a6cb5d5a6487997a6cb5e1e6a84fadc9b1595b9924593685a4cbb32dc72d)
(k 0x13ba5abab7635391c72d36d0f0a9d0b32c4b1abc8f629acac93c51d2bc5d9aa9c912b1a3a3fa768787cd74f343db62f4e337cbb9695f81))))
(b 100
(b 186
(k 0xbe8b1dc384f24a9525e96c9b1da15a942d2ed2d916db0edc09de6495e609fc43cc17684af3a65da432dda8b9be819af815d5e26b)
(k 0x25b590a16b8fe35916ff3b40a1969fdfe116ed255078294a6dd150d1e23043c6baa2b6e0a9694287878b2d7526ce52ed0f34c25a893bcb3457696c839167f856258a92ec4b22ddac9))
(b 112
(k 0x3550f1160d55bbc424cb74d982e37f8b61da57bc4ff4b60a6bd641372d47cc17f87695af32f4df41e0b4515e528f6aaa831d)
(b 126
(k 0x96d743ad6e449767186b96bfc234d525ca923cbb52912258ee45bb47b)
(b 206
(k 0x4b4a511f78adc8b3043d826cb2672d97eed36c1b2d7799e27796b05)
(k 0x49982ed087c347e32ca926cbb1edda6db5c529365b9b63fa1ababc424c7f36c77284b64592d7fdb41e71b43dda96852b5c7b27cc138c19c7e199c64593e60cb5ff59))))))
(b 204
(b 186
(b 158
(k 0xe7459f26a8fe67abc8f0d6659de4799e549421ae5f33ce3284cb2d81953644aecc935c9f2e4a9344cb36c2edce65952c11fcf6871766586e3f9926a91e6795e459429d)
(b 230
k0
(b 146
(k 0x48b9d76571ce35a747f)
(b 110
(k 0x182e70e72da0ab31fc0e760c14b63fa744586687)
(k 0xf91766de05511fc1769d1edf26b47c4e90e13aa536d762a49b2ccf60b6afaecdf1edce13abb324d738d0f28d1f35e34e53bc16d3a2f8fe508d62b966c3)))))
(b 170
(b 126
(k 0x28cef4b7528f2ecdf11c7722c7f06fbbe3686811e9f818b8fe89de440d2d354df358be45826e6e6b5d8719acd544a1c395da5d9be12daa9d)
(k 0x44cbb4ed2b46d0f3bc136ef40ef226ca12ed0ee3043c9cbb37d8237d1349d0746dae7792d41c27ddf1b44dc7592069da1e4da468b9ca48d332b5274adde2cd79394a527576dd))
(b 174
(k 0x284f3564bb39457893aece526cb65984b566e71aced37eb2c111f604ad58d2b354b63ceb2d7)
(b 178
(b 146
(k 0x5fa06b4a66c0cbc7191e5f93a3d9672d0649a75743ef26d9334e9673b0ad2b82bcbd0f4cd4a122e7598e737d3abb)
(k 0x45d3b44cbb41d3337c1f33b2ec266bb7c9ce29f2f81e34a62772f46d33ae85dabee335d1707b5a9d67c97654cedda45c4758ce737c1bee7bcac67b2765ac9))
(k 0xa13db8cd70bf1393a9d8f6dd)))))
(b 170
k0
(b 200
(b 174
(b 186
(k 0xc3359bc39de27298676aec37ec6738d961c0c604bf6b8b6788f9364b937caeaf)
(b 76
(k 0x364302e75da0651912a29b2186f357b04df34c76861be4ed4b5525e9be8188f2bcc36cb5c1a6b928f022f83cb3d5919c8b3441ac3bc0916d3579ce1138139ccf5d9b6f1)
(k 0x182872dcb312c8b0df78983451be10ebb2bd4560856de5452edae0a5c0aecad36c5f2243f9b6acabde25b)))
(b 186
(k 0x10e479466b1ecb328417eed439165091e59b036902bdda571beae3e4df819fd1f05daff0286a94658ae57a1adb)
(k 0x117564dd5c42e7339391351e5a6f8d715760a260e373a44dfc09bc1cf9537ca6ae893b9ce337e5a5fb24489464d97e5db765e578375b7570e3c09a16499e5fa9f2d8bc351f)))
(k 0x3e4dd3049f3bcf12bc741e26b4e9161225db9cd927c152f92d8d645b5d5f05))))))),
(b 204
(b 112
(b 156
(b 197
(k 0xff0df9183ca4c8b21c8d2549969c0d5d14e1cead1e5a6af0894d8da469c2699be21e6515a8d375ce3c9a2bb)
(k 0x2ec1e50f699c654912cf10f51a068d90143d76eb39c51e369d95e38d2b47499818d34ed0323a73aee1edf))
(b 146
(k 0x1f2a74ccdf4b40f2a36f9f29b071b9e5ea3a6669a760b69b13a8ea4456cedf2266e77b873c7473a547538c9d1e5bebb)
(b 186
(k 0x99abd0f0bba38af0b64d8ad46996bb34e66e708d295ce6f99e6b916538d7244af2650517660b7d174d9a6f9)
(k 0x25b014ccd543cad10e7b95a4da72d715b97abe1aef934e7615b96a7cc14ecd7196548fa5ea1e4d9b273d95ef09))))
(b 132
(b 100
(k 0xd57696d130bb604b6c1096a7cbb2db8c38df299a02699be87c744eceb469c66a8c12edef09276819be0df7cb54635182db8d76c9)
(b 88
(k 0x81b8d010df809966c8932b5c65b13e5d9ee76c74eb0e35c9aa15a8929c9326c99699b2c90e3449c211232b4cbb384c181952e9)
(b 64
(k 0x2028ea2c9337c4f88e57a3a4d946176f784b8d1317a9d849ab5a6659c64f8e322d760f2893b4ff51ba44d916479265393e116d343cdf519b2c9)
(k 0x7b264db18c5f1acaf16c770af4984e4c8ee1c6793b4db2b59223871a248b0d349bb4ff1c6768d68f11cad265d3794747f))))
(b 92
(b 126
(k 0x15d36e399946bb35c225c65cbac212a9c88ae4393ad52f4d91795a9464c952146e34dce73890728d3739d361769b2649f24d0e6c81b4862b28d3adf)
(b 146
(k 0x26d6adf35cc7244d10a33582054a5190cbf26ef25687bb852b474ad2053338c4495aeb2baec9d)
(k 0x26c9d146469ae4faec0f775b5e5a7c9363e4eb2fcf75da770905ec0dbe9d91299871a1e999db793450739c21edf4ccca4f95c225d69ba0e73a1d76e9)))
(b 82
(b 232
(k 0x2572d4ec7f3e41bf2d4ecbb406da2fd814ccdf6096c45dda3f93b28c7f7c8991fdbec902ecd34ccecbf7c8fe3042f01c931467f6fb7438ccb5d881a6481bfc2ee570f0bb95ccdbee9)
(b 88
(b 157
(k 0x152d713b4b6cb090999225d97f8d44ba40dab94c9225a93ec9)
(k 0x65ba4e735474b7c8ea12f909696daa648475cebb34c9f35c36d766b9a6f9c6c1c15333738d72ed96799361232f26d1739df22949b4b5bec1))
(b 64
(k 0x3e46e992b98f274a8c425f2659be6b84cb7dba809d32b0f9424e9c6c1c294a371a76288ca4c8f24f9ae1ce99244df405ba7484fe5696d9612eb)
(k 0xc1354d738ccb31a65ba4c94249d99284be421e5fb1a996e889649d22d922eb))))
(b 72
(b 88
(k 0x609bf2d3e4d50c1739be6bacabb03066ef95d95f1d3ac4edf281912969a67395f090995c95e549961a6a39bf8d3ad76e904bae6066a8eb37d76c9)
(b 232
(b 40
(k 0x4d8b6039d25797e64a4c6a83e6083e576db1e51734c9b37dba99)
(b 64
(k 0x7fa8d8d2644caeced5b52d0df819125d86ad5c9952c89519b2c9093969d61bea526546204a35db74af)
(k 0x324c137424dbe37dd6609166ac0c489164d97e568ee1b6dd3a532bb06ba4cb624cbb32dd2af)))
(k 0x6e9d62d982649126f9aa991c66593e64909324a36a9ba2953b40c9327caf7c84c90d3739cbb2bd2d6f869946bb1124c946cb32473a124fa02d50c93754a3589f458fe344e732cd34cbaeca57)))
(b 232
(k 0x51aaecb4ecd540c768993749d518d381bac718e725ee31dd92899ae7b899a74eb3dc776e875a1dd2bb)
(k 0x1ac77109718a23c88e1967f2b4eb6e86a9b6991dd92570bbc088e176eb848df2edd26d89737c6daed928705db8c47b68a326c4add6998b6bb84869a8c9b0db4caedba08971bacd52666faed929d)))))))
(b 200
(b 112
(b 180
(k 0x35c09b4cdf4ae1765b29d81529171d414b74b555)
(b 132
(k 0x4ed2d71a026f0e37ba77093c5050df1d)
(b 72
(k 0x2247b0914c9b32dca8866f14b1d2bc5f14796aab090f251936132a522576dd)
(k 0x2948925576379ed1d22c5b0a507d71a02b726c2ed4a96e04432bcde040532a5caafa9daedba8282baec5b1ecaf6048b8e93d09))))
(b 132
(b 76
(b 201
(k 0x64b4ce312653ae4df3049f048b8d5abd0f1689c66daa42b5b2708d9449766985db8db6a3)
(k 0x34d473dd1d45cdf41449a0ab9a3a8b9beaf42c6da168ea0a78a027baec78a5f0308d6a88597a5de55c6709be6ca0b2d))
(b 88
(k 0x1c6891fc60cb4bb1ad054741e2896996a60976c9)
(k 0x20288afa931ad055544ca02c0875ced5357d014be12788db23d939113b49ada5797e2792d3f8f713b968f64ca5e5799c34e767b9fe12027339b2991c649a3cdf1fd9379)))
(b 232
(b 84
(b 194
(k 0x28ed5152ca99280c2c28dba22c7b26ca737932df23c133476494eb59a685a768491eeb)
(k 0xcb10c6b9574bd1775a8e265816f92e659aaa323c325be6aa8f032066fa8e7ba02858375a660be4f10c16eb7e767b276c0a12af))
(b 72
(b 201
(k 0x3e5813ac38dd66c860e55f287a666f3c434df275c24969125f8f636d76dd075cb712c9)
(k 0xdd4bcc9405053dd09122859ee6f8cacbd2b10eae8281ba4c8ff2b2f46d01c0aec41702af1097c9bea3c0cb5a02829eea785db7ceb3250197a12060e56026f10173b2475c2454926dd4168f2d))
(k 0x1134050b4151740c5d87baed170bb7ca6665cecf675b6caf0de968404de5d9e3950574cb2437d4add3d95ebf)))
(b 92
(k 0xbfa3cb451e5a7daed3b026df3a951c743ae5a6f936684f737cbf4151d5da766f42c1bd2d54a2251888e85f29d87baed1120297a3a88b9dbe3237d446161eebd2e4a309daedc65ea25d6c9)
(b 82
(b 252
(k 0x1832d09cc907f64a1225ac9425d6874744b5c68e8df3acbb6eaaa1bee72ed2b40d110895195a5da228193eeb6495c37e060892a5d6c926c60a02df9693337cf71bf4736d0b475012fd766f)
(b 76
(k 0x404d342d331b6859a673be4146f764a2e689093c5016997a85bac28d224f9825fb7c739b66aa666f9f285a3a1c6eb34d3b42c6dbe4dfb986fcb4f94cf124b4db5f68ebb)
(k 0x9dafc5b09c4be12809e29d8a38e875b6c75aecdf26dba1d63fae4bd1be9f26c405d67c9bea324d925705faed2d4ed821bb0b425d687)))
(k 0x42414b1d5d8fe49a5a578fd0b37cc9093969764095e04c90daac95195c0f92db0576659be9da166e95e8712f518a36aa661cea36fa0610c8b22447486a514caf0ae9694a6da65766f))))))
(b 180
(b 214
(k 0x1030b39bb12f903b1f81da3c1ce3fb28f643a66d20e7759ecbb23e5aae8994b59ec9078cfdbe65a9651dfee9)
(k 0xddc0e441cf3337c873e5ba59b67696957d3a56d33c5a41362ba64a5b494e6f9173350d3b59a4ab2992679b75d16d648d538c8747aba404a3b74d70bb6ea2ee3356ca679672d))
(b 176
(b 194
(b 165
(k 0xcec0b138d14775a667d880bacd539f128f1d6067b6c04fb39d0f3668e9dde438dd66c99697a1ecf2cc8099e6ca1e738bd27ee333c994cd4f43dd66a9334bcc726557364e743d9765)
(k 0x14743daa80af2e74cc38d8391a8e2869152d755752351e02eb2cccf0d3407228395ac0af33b))
(b 214
(k 0x51c2cafb488a3badd25faecf92cccf40c167335da867cb1281a8f1d0f9b2856e3acf594eb34f0227ef9bcb133b)
(k 0x74b02995bb1a4384eebaeb6d839e5ef93a4bf36ccf15f3f9f6918cfa3a962a4b92f4d33e4ad9dbacd5c8d951d62575)))
(b 144
k0
(b 132
k0
(b 168
(b 194
(b 232
(k 0x6f51d3b21ed712287b02e310b71a026b9a615548b9daac90bb71847927651ee1624c6726c549ec8f2edbedd)
(k 0x18d5b41d66fd558d37a3c4ca66c886bb54f729c9b10f6e9c6df37d946b90b3ad654cd920a32949d2ec7e37cf76505dd1d33d49364ea3dbb69))
(k 0x5dcfc97b1a1aaa3b2a77811c769))
(k 0x6343f0e72d82aee334cdf99d75475dacca340c7b))))))))⟩⟩,
⟨⟨(b 194
(b 168
(b 76
(b 202
(k 0x32b54bb2a42a5224294658a3ee70245ced54cd173ac8a7295a5898e818c92ee3e8f048aee1672a069b)
(k 0x246d1394c745d2b40cdf095a3e3e75a5273aec257898ba069485da3d0924e3ed50bb7b8aaa3ce775a76959be267094e5aa85981a8c345daf2639be07bb8c2424ca32b5aa5d98f79a39e725))
(b 64
(k 0x11f45d0d13e3f94a2ecd54c9364999d0b0d56492e4fa1613f333fd0b3ae122d9ec12ec72d4b126d9222f552ec58baccd42e126ea3ca5a165157747c5b2c56d6a9be6e936375714ed773d)
(b 52
(k 0x45d255b50d21686a6688a4a8bcf43ac761cf0b26d172fe7a8698d92e444adaa75a3e2f73d85adaa7a020d564b9e1b79)
(k 0x109aaaa29ea166f99c39d1f3b8b686a1226ca939c7d3546b11651926b531c7715a7596a638996a8f627338338cc3b10c4b1ec42c9f9e9d6a7a460ebaa92e12868f627478ff79))))
(b 170
(b 196
(k 0x37cf742c2365ab7cd580a16670f73d11b6f9aa9ea3e2fe169da228f07bb7e269ea0e6263e84a22152673343da4cbf3de16a123e7b936a0a12b3)
(b 176
(k 0x83aaabcac2d50fe7b91f0b4351f2cd29047c4e6a3d966889421aea12cc729eeac889a0a3c52e3f29b084d5ee8f14bb0ca5411ecb3868809fd410473fab27b1bc572ce92eb)
(b 208
(k 0x40417c335e541508f65f93d37d64b30663ea564da02378ae1ee7b5fa2e59d141791fd5e522ba82c9)
(k 0x1d657bca53411bc27d4f379365aa665fa2ea2ad2bc86fbcd59a0cf435e0ec0a2e1ae5abad0b3dd1724d9211e23c4d174f52906775a528b9be498fec9a0d8555))))
(b 158
(b 175
(k 0x7b64c34dd5146f19ca1565612cc545aa599be4da3f31)
(b 171
(k 0x4e48f16d2daf233d0463d4411edd1ee8237c94a12cc11f4164a4b6114bd0aa25097e59d2416a7b6aa665091e4d9caa5a3f31)
(k 0x5ad650d85ca4df31d41444a0ac294b1a1aad723ce726d128f961505494ae660de7b19d29284b363c0d31)))
(b 176
(b 165
(b 157
(k 0xda4ab1cb092e7298e5aaa4a32c4147471b5125a8aecd0da6396a738369bd1206d37a3d52bb0fe549322b8de1fcc72a4f749)
(k 0x1b4112a195aecad2c4a9036a86c23786f5d92e1436159ca45c52695889a3c674a6c30b))
(k 0x2570b14985a2e94a665896a51c6d4fcb939d121b4b923436c5d8e2a46724c7f03fe349f6b8ae929ec6b264504daacb22bcada928fe48a3c6b8da9280da892fb5e9259a8602eb))
(k 0x266d542d394ad51344b525c58a0647a2e6bbad294c48fa7247ad29eac26f90b988b342cb594bcc5e5928f9be598bc8fec92fcb3a49d60a92796e824ce6236652f7039e7a92c2de64d5d66ac44e5)))))
(b 189
(b 176
(b 157
(b 208
(k 0x35cb32eccd27c950892f8fea128a448d64a93e7b)
(k 0x5947cd7345572b4e94449f0a29bcf6225554794208fa2ab4952849f06f48aa4b2cd0574295a4b93e519423d92a2168f5485c8da67404972cd12bb))
(b 112
(k 0x8f9aab392cd11ee6109f6892a3e946a1374d31ba7b8c2698aa9ec671e542bb)
(b 102
(k 0x4959ab2a168fa8abc87b92e5fb089c41cf92f896519aa7bd2422293789468f866a4ca37ca0331)
(b 92
(k 0x3e50b1b4a922454837aa525435f6809d31f2167c82461659569d268837aa5aacd12574a5278a62b09ee1f7253dce94c4749ee7dd54debb)
(b 82
(k 0x55439daa859844a6aad32f3253ec0bb29bed293e6aaa68a31bc7f1464b9ae4b8d)
(k 0x1aaa307daed653792e9911f548a36aa4c7d92e7c8931fd524c97729049b34a34455227c9328daa0da4d9bc751e48541c9728d7667))))))
(b 180
(b 99
(k 0xa129295926284e99ea630b3ec4ce0e739467daec6b9765194235cbb3c67af912b5d9b278942449523cc9ec0d1b689a6b3)
(b 143
(k 0x79ca53321673bc4a0a4aae93ef9)
(k 0x2ee92e74c486a0e8b9f6799f20daf96ba0610aad2547d35cb928c0b73d56952498a251966910a275a9259a249773ddc63a0e55525575f285a2e759f622e89788d125ca3354cd5243ee76bb3c5cf1f)))
(b 178
(b 158
(k 0x1ee0751040f53513acae4cef3411bd2507fb282a4fe74c04f6598809ed365fd245460e4d9be51cc440dd264b029898e1928f34d252fde329)
(b 161
(k 0x18119a5dd44a347d751ed254f41928f28ebab68aee055134d365fca42ecd623c3326e523d97f31)
(k 0x3aca32ec59a3e669d64b8e93dcfb5dccc6a9769aa529e9e72714975c6c6f9ce095da5766f9844cacc478479ec995d98e6fd45d26ac0d31)))
(b 168
(b 202
(k 0x2963e5d9221766d4d9464b94c3b9d244ab28f88e9985da6ca3379ac245cf45)
(k 0x1335db75455b43c62e839763e539504d54a607550abc2d1fbc8146676488f74b028190c971075da768fa06519ec3aef2b09767c873c5f02819bf1b25))
(k 0xa4a570342d312a2b6b02b4a72acaf2948a341e622a23dd2481ca5073785259b0b47cf335ceb3651b07b3355a1b33b1372b25d76f931dd3253dd35)))))
(b 180
(b 112
(k 0x6ac5e8aff39d033e485936729e609132be5ae8bcc44cd6226d764891263836be47b2a4896bba44da6a98a7a73a8a5b15575a1644a626aab2b8a8a3ad35516db09)
(b 157
(k 0x8faab24dd514d76a45b0b17ca4aa29fe574241927f16ca15a9f28b9ae6861349)
(k 0x1f3554948f05aa45aa3e4d56b8f9638fb3fd765d24a98aca50a520ed3db5ccd245f2932925d9aa7fa1294cac3ee6679885b649b4cd1b354e57ca8a16b0b45d1f17672a164996a2ba6dff3d)))
(b 176
(b 117
(b 112
(k 0x3c4970b2368ca991eca1116478f6953543c54275a02739ee89)
(k 0x44a84673dc12a573d8195125f508369948d265613dc912851f2b05f50874a351e3da92eb044a6c913d878a344a6728922d324d4912b4e91d3254c43c6c256a9e75a1a0d3573c5524cca51e6f))
(k 0x85a02d735412e44d85a2639ae164972b48935dd71f0f995ac25354224b0134dd6224d531c8d2449534d670306abc62e09bb0a4cfb3a4f9526169585ac2dd6cd))
(b 178
(b 112
(k 0xa93449b08f3d936ad254b13544da5c911ae809627b9ce4da24252f9379e298a8213646c0d2739dd2bb)
(b 76
(k 0x122569f30b35cc72248537c26d9a7b832c2ce7688596b847c7cd744aa52b0ad66a0658a3e4891f40cf994b543c5ce0f1a7bed3129f293dd2b47832c2c69164894043c65274cad36bb)
(b 94
(k 0x11f76d058103f949fec93ec2a5a25699ae916a136ad2d4d16692f31)
(k 0x1eeb525c7ba06bb1134a4fb4e503525921034d98e8d8e4d774cf426d9a354cd648d77489902cbe4f13fd1e4592a3b84dbed32c92667fba5772b))))
(b 170
(b 196
(k 0x2ecf94ed274a41429b669770b0f194a6631d7f1f)
(b 208
(k 0xe515cd51aa8fafcbb08fa25a2669ca3a51f5da6c2ec7f2e82f9173d4a4a1758f6b5)
(k 0xcd8da763d97741047aed172ce8253d0333464ad53b47c6ab2a649d31794d842169b6898e5d889aed0347d1704dba6168f9edf61e2639ab172ed4f2fceb4ecb5949033ac7b3949b2ee833d)))
(b 185
k0
(b 168
(b 173
(k 0x5863f354e56d05d95dba3784dc2d1f3dcf41f2c9c6b027594325)
(k 0x2245aa2e09137c954513356a4e9c9125acf616cd25cc72c294a563e64a07522ec2b5899ce80aec536c230361928c6b24dd9eadb1f))
(k 0xa947d493e44d9a634c9b35cb322ec3034c47c85d9daf9404f18593937607254d4f7))))))))),
(b 216
(b 76
(b 141
(b 187
(k 0x478d62faea43cf693966a8d348b08597d03c6cf429db656b0d211f66d9ee22cb33952b87cb42fd5a7b844c3d1e6f9163d986ff)
(k 0x36c93294b71ecad26c519b65694a5b98c5565259996618b352ce5554c34acdf96946750bf81a1c66916659fe216b732e5a35986d1))
(b 131
(k 0xad5ba3c5493ebf204e722c5fb2cd308f569fecf)
(b 161
(k 0x364a337d571ecad32c8734429d862c5a28098e4cda62564da9dbf031966da1e9e95a999ff1f)
(b 121
(k 0x30ccb33c739866798c7b2fc9b0bf9d99e8709b30e06d10f77f9ceb6a9a2fa023da5b1f)
(k 0x53b2cb72ccc31ec37d3e61ace5c93b68a3e659ca32ca31c26fc0c6067aa6bbc70a66859bf2d89ac432d3e43972729c2689b701)))))
(b 66
(b 194
(k 0x1968997e999b29f37d1f49cb90cb5a9c256b161decb4cda25ca3e44ac434566619be658f68fb046585fc2ccb3dca5508f66095acd)
(b 202
(k 0x87bbc9f49ced1ed1f206569b676b051103de367688a3e6d9daf1152509da4999e6093e5694acd)
(k 0x6685bb34f14a4cb1e2c3829838d6ad7504e9ae52598a15d4b72ccc35a4be43843ad49f304c33da434d)))
(b 56
(b 131
(k 0x3da34b121ccf25c32d6267a2ca524c4b8d6459ce6b85ea2c9f4a65a5b9fe408b1395410ad32962d78f868c2cf727c8135c7b21d96a1)
(b 141
(b 194
(k 0x17dc28b24c89294b709b4596eb307b9d5367b2662b49b2a4770974da2c7332cda49858c7c9b07d87a5cbe126a92b49b3d82fac4d12a4bcaaa68b2d12a1)
(b 187
(k 0x5f30dab14261881a1e90aea93a6cad2dcf74d22c509634cd572b71b3d099a6dee5296e56825d365f48c69abe99aea892b542ff)
(k 0x2dd3d2cc8b04bade167b37cc3058cdd2e1db3d599fe1d43d98e288ea9b0beb16f8b105f438e23a8863da6d8703)))
(b 111
(k 0x1425f21c1ff339391278c7c4cdfe508ee5b876cf4ff458e12cc8728587031be5a9526796668a02ef0a925ccb4590e2f28b18c7317c9d21d660a303225432d)
(k 0x33cdf065bbd4e25a8b1ed253fcc380a7d1f16e5094e26646b4cd92e469a56df818285364fb2e3ef107f9869697c21cd66d539123d81cd86d14b41163990e6d93c7c739be7b22536c1))))
(b 194
(b 141
(k 0x1cd3d08958b0cdf13ca52dc499365696e52acc1b4b73594654926528f256899ad55f3b44b9dab14acad206f71eedf4da3c24c961d463478479b49e2c4932b4a33b88fb6cff1feb72f94aa1)
(k 0x65850b44df80a4e9f0b37384f1cd36c134cb7050b844f17d6a4e90e598df99839b0d0b285ce3bca12245f26cb3073618d6876586fad4cb384e74cd1eb1))
(b 170
(b 141
(k 0x12928c999869fa7694c0d3d10f94a7b1121e7ba769489dc3d4722f1abaa7a2678d52d916ad3d5d5431f)
(k 0x206df3448d22244ac651881b7dda56bc4445e26ca667b9de8f90147d113bda272ac46597e5892930cb34d99ec1))
(b 202
(k 0x1030ed132fe34a522c8599e6f9ae11e5f21c77589ac26d1e087659c2b1344d75098245b0ced)
(k 0x28d651dc285af1f3bc875d424cbe3596614c25e06aa9de8fe351eb73042668f4b8e135cee6895a4386bc0cbe26c9f44c779e28190e939ee88ac413643358e643b040e69b819b65690e88b5eaac3)))))))
(b 76
(b 226
(b 141
(b 122
(k 0x116a7384ad)
(b 147
(k 0x14e4fb1ca32a4b1)
(k 0x36e0a7dcf41367f869fe530892b57e45a3c26dee569160ff0d6da467b09b7b872cb4b71ed0d87a461edb7290af4d93e5894a1b90d2dd2d9490eb30a7499fe2a29336d163d827cf52d3fd291ed36cb)))
(b 161
(k 0x58b0ca926c246ad6c912699b6cf28c6ca671f3349da0a4da468fa02cb0ed818f6df)
(b 121
(k 0x162c34a4b3494cb404df0795953245a3e868f67fb3c298f64299e6fafc1463e8090e819a29b)
(k 0x6fa9cf732d1b053b3e664db4468b949497e6d9be099659be61b84f729cd32b56272c4c9299e61a3e6897e1a33965c047b93e7291268996cd))))
(b 236
(b 122
(k 0x60a9d0135cd30e735cfedb)
(b 127
(k 0x2fd1e94bfcc109b60a369d94e6da272d3c444c26cb70f25523948709e4c126d7e16cf1334c11ecfe14653b5c9f305b73d)
(b 147
(k 0x1e51309f9cc04ed0b981946f110d1ed365b95251962d71ee518fe5897e3190ec1)
(k 0x9eb043fe2e9dbc5014b4434f6879f6a8a7682878c350f4ee7ad71a2789368999a27a96c3cf736c36e1e919ef0d6bca447ea29e86e4b50f2dced3c4f7078dae1f0d3fe52b3))))
(b 141
(k 0x10b334b74a48f28cdf2cc7b434859be94c0cff1b68796ea6aaa07b54ca4b3869ff3b1b685afabaa9a04acaa89be144f60f71e57f4722c9b4784d93d672d)
(b 131
(k 0x2a49315acf2fc7d0b168b2d01)
(k 0x53b7ccb077cccf2d136ce51292cda26f93d40cd13fcef1b72d39563132aa89946818e72cccb0e1449fecf394df1ee76c1096afccb33e8e0bf86b7ca92cccb594cf9c9b701)))))
(b 226
(b 66
(b 141
(b 187
(b 107
(k 0x27b634cc88ce53f51c7da532d2a29da22ed1119dace51d4da59514b5cb0f)
(k 0x21e7b5790e9b2c4c136cdf078a1e7f21d36c32941e55e6094a4693e588879b55ab3136568f2539263d94a163031947b29512a1))
(b 178
(k 0x4dc3c579161370f27cf6cb21c29e0696b7c26dee43accad)
(k 0xa52848920661af2448549ec891524a56a72913679699a75186bca0aa69da8712d879ee5090f599da4282254f0f3b4db27ca165894c3c872b586d1)))
(b 131
(k 0x5296e5894291a02a939c345de7b96278982cb34c22d6a4c9cacf)
(b 121
(k 0xdab10c3969be3d99e81a1c1edbe9499e99a070d2bc2ce52679b6d11be729ee7897e2830d32ce744676808a937d0132d371f)
(b 161
(k 0x1332e4d92fd1f39c2d59e4d986d3088ce56adf0a78793e509da21f3d4e622cb)
(k 0x65a9ce1394d937c8196a659ee8f9ca26679395033bd114b5a227acb51d2d40cd339489444df89ac4206b56f865d1da2729b301)))))
(b 131
(k 0x45b3cf71ecd32dc1263fb45968f90e7895a3d92e7296ea1)
(b 121
(k 0x45bdc4583fb6d865e8af6599ea709eb9d864499e65ac4df0c381a665492678872c9d033d9129b)
(b 111
(k 0x266b34344b30c772dcaf0cf7f86db84f73c4ad6196e7f18689a025b91278a848f95e969ce619c25a8af4b4db3bcf7659be8b)
(k 0x579ded13dcdf0f52368e959b67bc04cf34ce514e34c8d17c9f366064a49b34d1237cd3284f626c8b4155ef1)))))
(b 202
(b 141
(k 0x29426cbe59a4c6b0a98790a6f986598f29d10f29d9643d112b48951d3918d527f1058f966618548ee225fa1c26e064399a1b73b40e3ea1)
(k 0x689e4db394435624da06c143d11088a4672b4542cd28e6da4666a22729a66fc4c48e7294a1e9d94247db66683b30ccb28622f1))
(b 194
(k 0x2d4d132ce50d19493f1309b94a226d97e3db04cd23e5f96a2a31b659b301126048f68faf26faca36d863dcad445664cd79344a74ece522480c7d42d7)
(k 0x8fa84995a53927276d95750af6ba769caa2a0a0266903545413ddbe3c4535447b4041e2ed4d9b69cb5ccd659411e32948d01445670d))))))⟩,
⟨(b 109
(b 194
(b 168
(b 76
(b 94
(k 0x912166482dcf5ae24aa50331cbf07b5f8863f92233b548f)
(k 0x152c92fc7b26c8f02da95924287b4d8245ce44a65764799c729ae7588939d254f4e55d811e675d963076a886b9c245ce4a912122bb6a99a4fcf61757))
(b 64
(k 0xc14cd0b434a324c1ecbb84893435922d97e58b5440edac30fe5d922a08fa49a8a1988e2d8892147d1dc1b5267b64962eb0d7a2a3e8592e6197647881aedba24c6b3547b28c9b25cbb1dd933d)
(b 52
(b 94
(k 0x31d424dc7c8b8b52a4c96b91eeb2fc4ceb292a1b0b0d7509925f8b6324bf16cdad5)
(b 226
(k 0x12575c0cd751d2f435293ccf7342479862fc8f30e8e4467aa8a53070eb50835c53093f8b71f)
(k 0x3dafe46d54a4c33dc6b992eb0d526c8f9ec2c41d921ac9941c7b8484cc261a16cc99e9073ac1f26448b264a670eb8fa0e17985a0f09514c9928bb41e1a565913cd1f049509225f8fe4dc2e7b57)))
(k 0xf64ca12508666716cbf13c3acee579321d6c921208a84bb338eb1ad1e868a123c0d6eb2a5924da125099cbf498ff79))))
(b 170
(b 157
(k 0x6723d3334cbb0a4b54921523e9b69e0daa14fa222f237ca61ad70bb8f9ae58942435ee72a1709)
(b 112
(k 0x9b16a4da8511424bb)
(b 102
(k 0x11ca347c3345c4c49619a0623a2e79d3d0b4249f11da4a6285c1c9ea1219af73566293)
(k 0xf70f7a49ca6490d47daf2934c2a67a98a1a4353147c2c2624369ab26497e4c54f23d290875f9ae64a2f3d72b544cd1e8f93684a7a6ba16bb0864c83e3b8de394fec3))))
(b 165
(b 178
(k 0x913251f26c5f9264da0f0b136949bab3054cd4c96b99a42962eb26612ac12cc9742dce51a52224cd2a51e4daec16eda4785784992cf)
(k 0x2d5365099f470a12a6c26c99a37977295242d5366c99a5dccc54c9398a26a4c2c2246d6692a3e96a549ae5898eeb))
(b 163
(k 0x9b35e522533335ca0ac51159c34226c259a4a4f55d35d25888c126cb334cb14a426e623f97e9386c2cc3)
(b 158
(b 175
(k 0x354fabf57d2f07d5f9363d96a1dc2cd33953313b45d1dc4a3eb8ab3311cea8a4a988564ceb6ae33199a17111225d97e3f9365886ac751e515314cc5b5082a61b6323c3963e99b459f41)
(k 0x4ce1b6d5e5614f445cbf26e52934954912575a7a94873c366663a2e6056d4763f41))
(k 0x73aecb114786a829996a47a4b1148494834cca50ada994ccc7244ce4299e5883fd248f286822852709))))))
(b 178
(b 117
(b 161
(k 0x11ea91945f8de4891e9eae42456637a6ca304450aa52d91e5189fbacb328c4cd51aa9bd22e7)
(k 0xa8a82a4a6333112998244df334249973becd94842248f669366c9219989fbadcef70f6438ee449ee47a122e49b26437a3c89748a3c1cb32166f28dcf03))
(b 99
(k 0xfb4a54b3c440e666ca127b9ce78acd2146c11b66ba4c1819e28895e519a6cf0a49f70799848b35e2908931bcc12ce070b)
(b 120
(k 0x216499b4cf3ac8f1d65491ea30e7428fa4b952af1e254a16819f63c5aa424f1759ba7b)
(k 0x1fd12a0926b4aa2aba664ba1679a3676a06d31aa3295266a366ba422443f8fb28d22d524d1f73a06c923c20665769e20f148b35031fc8547824caecd28c8540c7f34e12cf))))
(b 176
(b 214
(b 122
(k 0x2e51e33946bb03e9b1367f0fea1)
(b 146
(k 0x47aec7f3e466a84bf)
(k 0x3fa84af20e8f8759fc9b28c44a84bba69acb31f250a4a4946b1e259a84af126508fe5fbae9a699f67b092be4b333d36489d619cf13dc788f236bacfb5d9a60ce3f09c8f2cd4299)))
(b 204
(k 0x7c9434d47ce758503474d3374eb0519fcd643a6a1ecc38e9baaed24fb)
(k 0x677c99e509d6a4d7426d861f2789d66b30e9a13261c9549b69fc03fdb5369992a6a6053147d7933cf75b5612bd03a6a4d1d)))
(b 168
(b 202
(b 82
(k 0xed4999cbf23ca51fc516f2aa94a35a4a478ed5a4c93c533484dd498fc42d366b8935fa7681976479bc6aa065da8a648ee282e924cdd2fcc999885a6cbb909e257)
(k 0x9316ca130d17514bb0858b9224d91e5f976508fe6b1ba9fa66a8a42a2c442fcdeaf))
(k 0x6f4d4192913d97674c948f4454502bc960688db4b6a4ac317eaaa0e49adaa7a82dd))
(b 180
(b 202
(k 0x39c7b16ce919ea094a3f84db3d2135bccdd3ad07133859ae9086e95c93266909ac5b4d899b34652a52116dcef9)
(k 0x9b789ce599d2839550bb749cf5d2845b7c9d681a6485a06142e71ae73accc12a3257cc743e5365da52509d6dd))
(b 158
(b 186
(k 0x524a4a2692be4cf56d3347d595456d504306822fb4929439e9f4123e7a59c0d3127a2d29b2fca5a488fa24f946d455468307)
(k 0x136aaa926e91f03574f34c50b1425da063a5030aec8a8a37ab2b4cf5313d91342dbb25))
(b 173
(k 0x4da92a7cf51739c29321a0854667555263e187415a57553cbf9ec7499)
(k 0x4ccf306ba49863daf25267aaa9074eca33353715eb999a50a773147c3dcf446e4289a1673d263a1ad3b47ccd574a32169992be517))))))))
(b 178
(b 99
(b 117
(k 0x99bb41bb41445da5053d74a530349d21282f70a8cb4de74bec1467aa3a9e5994660a42948674ba56f1)
(k 0x1bcf704542d52348f295a364b874c2c7922566d128cb91123cd0316cf1599ee1e2cd27d516f9f6112dd444871fc8d9ee789f67b33552c1))
(b 120
(b 117
(k 0x6b2146d2549716c750852b87e670868f2922da3a908a8c0dd27d9ec99a02a49ee94893d45f64047b90847b9de26f)
(k 0x74b346d23c07b859e58263922a9078a8ccd27d8263a065cb7c2a5e2909467397268bac2e5e2739d6809da57a06d5))
(b 117
(k 0x252f13ece91ba7b9d6888a0c0dd27d837ca5e28f16c3adee8e9921b8dd324671b4545f6789bc97489514f485a7a6f2cca320666a5dd2243013c5113554120e75a24b6e7)
(k 0x3c4d573a44d131c7f00ed22a3738da4a8ca609be6392e0daa931cdf2451ec9))))
(b 168
(b 202
(b 82
(k 0x60976dd26c3e582243913754511d766a95c3e536428b6152c1344d55157e6f)
(k 0x1bd2d25c7f23d11224a124c668428e46f5d9aa5198e889acaf10b2265a81a2266ac2152bf26cde57842afcf93acae5b))
(k 0x35c45ecab6c955126cbf2847b4a54502ecdf29aab751125254873b247b2fd2923daa6e9421edd606f73a647b2864b2d))
(b 180
(k 0x8e95c7b03adba912b8f643a5a8ec941e2a1091a8942f98e9d607b60942f96ed24358c9375e22d8609e29b798915753317660b75f33d)
(b 186
(k 0x169495074e42ee824f5425997f4942c0f6c12a295adaaaa7abb7c8aacad334e5415b4b4cf606e9)
(k 0x5fc0c9b2867abea8a7b095aecc16051f335f32509597f4d8183a6f3039e85dd64e92b237ada969ec5da5281b764aed)))))),
⟨(b 186
(b 147
(k 0xa355cd943c63c9d65ace3a9b28b986f142d03)
(b 127
(b 158
(b 187
(k 0xa5d456355d3d5054511e3f8d64e8f659844aa21f36cb345e0455e82a4a4eb189ea2cb3a28509fe738505b449b64d8f76d11253894d9d365f9425d9a775)
(k 0x1126daa426d5e518db270a93f8f64b54b31c9f2a5125d95f2f116969424d96605b9497e895d89ea2d292cd5f0f))
(k 0x87cb49b28c63e4e26e1e9cc7d010899d93651a226a83fa2286c3d179e85dd7d3b948afcac2727fc7abe4dd25594a453c5e3ef1))
(b 143
(k 0x12747e523da8e9ea16a91ee53acc8f936c3)
(b 135
(k 0x43d431f2cc5391285aa443d764491785a061132f2bdaa1eca71528b23c9b4a413edaba84e70ac6a2682a18fbb4c32be6a9424b96661ab62ce5280936f1)
(k 0x59cf18faa43de1e21f093b6166184591eed116b330d290fe2eb8f3dd1628d3691a02a18faf4d5)))))
(b 122
(b 99
(k 0x2b5e67ba5a0fedb4b45f2849db696c36de27fa1e509ee96cc41e652438a92b4fe4a542489be0d9b2a4eaf225572a71f7bd1509)
(b 107
(k 0x698f27ba250f1d46f21c49c77458a4c9d0e1ecde87a12db2b42daf736cb608745bdd0f1a644b6c44a868a112db4b4af21cde292eb8495a7f)
(k 0x1fcdb79a9c43e52206f343d4e6a8fad32449f37c116894f966578fe1aca11d4db4454ecb04fa2dee02d44bad4281a22bd)))
(b 194
(b 102
(b 216
(b 56
(k 0x19449dd6a79e64db4cdf41ca484fd0f2ce8512838d670b2c11648bacad394da81883b94d322c9b3d887bad294bcf726ccb47d12bd)
(b 46
(k 0x6313da65197ab71cccb1dd07054b951e278c8bad1f4a4be7b92c1dd9669a0e5ea2cdf)
(k 0x3ccbd32d0728e9da527b8e632cd328ed6358f3a8a061f08b759663d827f4975c055b49c9b4bcd33551f2fc24df)))
(b 176
(k 0x14747809529da5e8faca7f)
(b 196
(k 0xf7)
(b 206
(b 66
(k 0x147399f6bce85b14ed6515a4d9e672aea83ca4bf)
(k 0x7f0cc8f1dc1b1795acfe4d8c2a89be8b1cc1b4fe4ea52478be357516d428e8ea89bfa16a43e4b1ec45d793fa76a3aca2a27b7d8a89a7955958d5d6521ef47152459a67295b170963d8fe2fca74247))
(k 0x97a8e7be84bf11f5e9be65bec39552659e729)))))
(b 82
(b 158
(k 0x10b11f5b9361375985af41fd3645b2cbb15a0fea92949b2da62d3)
(k 0x35bcc09e5b2fcaf26d095498e5dc3c4a50f58d525da16ad0809fd52d50b74b94628ca932d225693e112a92f50b364f228c791f63faa42a48e4f4590b4a465bed07524ad47d36f7))
(b 92
(k 0x1e6b74ecf737c2a4435b8e6489367b9be22eed3dcdf28d17452fc26dee6fa23311597b97f090cb28d169497e17ef74a49137cd55489490cfb37d36569766f)
(b 112
(k 0x4a4732ec3b13c0ee91aca522f8c64492688adc3de5248a224996c13d2217a3a9b26594627d65ee8ba228b)
(k 0x10f2447125cd52fcd926c45cde2f8448cc5f28c6324cfe4e97ea937c13abb355a61ac52512a2ab2ed355966c9be22497354c72f4eb3650f2ecdf0e6498fe0ecde0fe6f1d4811a672936932daa42f29)))))
(b 170
(b 192
(b 206
(k 0x432747717c7b9da6a9d66f9fc2dc665d9be8fa3c2f2b7239ec525a67993605f23dd56d28e3ea1)
(b 226
(k 0x4dbdc4f355034c5112ec17d4e5d8fe3311f26cbea1)
(k 0x27f0a4e90f354cb28cbb51c9d9ee041ef0ad5b32d2af2ca9422971f58d0734d27bacc43b702b19034ff1a88a922a45f29ccb1777b1269fc293a4bd1f34cdf365073cc65cfeeb59)))
(b 202
(k 0x7f4151f2ec3b54b4fd4749d6343cde07b91c7e8ba14c45d88f4100fa2676819466f93a58ceda48142ed97a76cb364df2f85fa246354248af24737cf7590ad3551311)
(b 180
k0
(b 187
(k 0xfe7bbac8cf723e8a37b02a4a5e84e853128e878cb2f5ee6a9530a39da8f3f27f4940d4359)
(k 0x97b4c5185fcecf75049b525965dd1c1769da468928d27658564df2f51da65ea1eeb1599daf28d9aa87a92a2b7d03)))))
(b 202
(b 158
(b 127
(b 120
(k 0xfe4996caf564a3)
(k 0x16d0b697a7e1164d96d458fdd4bb564458b61765b564aca8a8b1fcbe0d7595784891c9b16c9f2a5451fcf75f27e4a4a0cbcb7490a33f93a4f95e0b7291fd054d88be052f46cc743d166f))
(k 0xbf6dc7cb6a92cd0b2064a54529ca2a2e3ebd354bb25e0a937e046b8fa1e81a5285976869aa23e578fea9284a4aed032d8145126f4c4a12ed4542c0ff455095e4d91cf6d3))
(b 206
(k 0xa927c3cbb18cdf11ca51768f88ea4a84d536c8f90e1fd49509f68891f6d9be2cb5f41e1e8b06abc472c3d27239ec355e2938d93cccb6d8af51d3b394bb0a9394ad28c461e5b)
(b 179
(k 0x4ecdf81434445524d9766f96c469364b94a5f976b49ec4b9965d9be6b0a99d9763952f0ec8b1525daae5b45f021cb3b2ecf78d152858f6759aa5d8459375f1e42d936158f67f0b6bf659b2af)
(k 0x45ce546d6352d3f36411d0e50a720af3daa4a326ca12edb72714272c0c569526584db2d119c9766f844b4ca332daa09d5d94257b4c97946459b279a7e8faa5b6f1))))
(b 178
(b 176
(k 0x5942a676a0aca87bad2f)
(b 196
(k 0x5cd3bbaca4bf504bac448d865abe1e93aeb65)
(b 226
(k 0x12754bacbb37c9fa0693ca4ed4e46983dbb48726c9d3dcdb445969c9aa6f857c3d2740e525b)
(k 0x1a6ed5d5034e443d494e5d63b6a2b29aa49cbb5450315e5dc3e5249caaaa2eb23cb3272df127759aa87aa24d9be5dca4df81))))
(b 114
(b 242
(b 206
(k 0xa943cbb3c49b3cc80a8cd90c60b6a93f886278ae6a9762f8ee1a45f2f44f16c7718d420a6278cc8b15d1e3b4a1518a0bb45b3dd073c509364a33dc7cdf)
(k 0x11f549aa6f2ec4a5418fc3c5b1e66a9bf030a98f9e63aa2e51855d772f47d0323f0f69bb441eaa809b309))
(k 0x1012a4d537d0b26cd907b5463e24ea93acd5ba9b61d894c1c5dc3d27364f3094a25526a9b63b927545424581fef2a113cf71fa2854cbcd51455093687aa2478771fc8f1ec6f43da71f769bf6d))
(k 0x65bdcdea290f36dd6439767b37c47cdf7ba3d050db1d893a7e87bacdf0a0cfc5a282373da9227c7e8aa1)))))))),
(b 102
(b 91
(b 68
(k 0x53b4cbd184713541b71f3e5da8097e83a12d70d67781d9c536bb)
(b 72
(k 0xe93b4892f4789322c8ca5e9129b3542cb0576a3a9697a7fc7cd90db5d98e4d95a6a9b25ec4435d7b09)
(k 0xbb258bc1b1b63e8c64c912598fc8b14c4998629909359ba8ea740f816259261f8a61de76aecd7404d68f)))
(b 81
(b 100
(k 0x35c168936c931dc475e26aa126c9ae6b)
(k 0x4c9125f8fc7b24cc336c6b0dd6d8d676a5a5e9263d853b5cd3164d54499c35d5a5e9ba6186cbc4dd6d8f122c370ccdd449dc2f5ea6d8d66a96e07baa63ed7354d3449765f))
(b 71
(b 141
(k 0x67749c43e6ae9b3643e4624dbfd2d23a19d6d574dd4b496c748b76a0e1272919ce97fc7c809f309)
(k 0x31ce939c7733cf33c49b2f50109b5da3a1169b24c6b23cbd74b7cd51763895a5a98e779be06236aed368099e5eb8cd9))
(k 0x492ecf939cbd0ef449764db2c8f91e2f8eed33dc4da3a8897a489ee96926df08fab5da789327c9162652d849ba1131f2746137dfe11ebd23e80a263ad7))))
(b 90
(b 137
(b 147
(k 0x82be51d43c6b3c4b70b724ea69499eff0c117c7794bd511)
(b 165
(k 0x2a51f176e70f47945cb53bd0f)
(k 0xdb27d7125ed7304cf043dc6755d8a91e5093248d6993e60ca421ad37898223a6734c8f41daf050a8c14892a4d3445ae779ea67c5c0dea93b99273864aa46d13479698196572f45e1e608671ad1a91)))
(b 147
(b 74
(k 0xac3c597291dc789d2879c66b9927f99c649ae8f0c173a1e7a8ee182672ede2c3)
(k 0x3fc3346ce73d42f5fe7aa7d0f05aa7dfe329f26b97654a1e3fd3a7882edfe9b61b8c2edd24f9fe6491e61a5467a228ea1e4ea0a7a82baf4f51d58679))
(b 127
(b 144
(k 0x4749f0f986a3a4f9c293b5c2ba6f3399e61c250f)
(k 0x6f1e24693e0cad71124f9262c99c9d18c35d126f1dc66ed304709829502d448fa2c8463d86e4c8762f8ee619e411a615388d5d9220e94dbc582618f20a8925da894dd6523c9d6b9ee6b))
(b 117
(k 0x54d3b4047935ced0f2d331cef3dc619f24e9e24f98e7b95267b8c9e92a9c9da879eee7)
(b 167
(k 0x109244ed474e35492e608ee3c8d659b5cef3849b23ccf30ce7)
(k 0x1e4c734d2938c3b58e719ee4f96a5e9820677f9b6ed3ddae73aa423ef7829ce7183cbc4e969b0c13e48952e33dd8270a127fa1e77891922ed385a6cf))))))
(b 72
(b 98
(b 137
(k 0x183051bcb734cc93dccf)
(b 144
(k 0x4fd772933c6b9e27cc147cc74c93740f6f9bcacac0c340c8d963f5d9d9767b877aeccb3e6525fa0b09)
(k 0xcb7b904cf2ed0f044b048d659f274992739ac6b9366794e61882b84d338d76ad0e1449de7192e6b9a65986cc15865497679)))
(b 94
(b 170
(k 0x7cb5c894f43a5da3c97ecb23c4a56e7bb5413ef743c666a9223caaadf)
(k 0x19e84cb4f91ecc92a4d512976a5a448eeb737ce92223dd751e4d5298f65789d8adda6da5a0eec13e4712b48924479354d70d1826ba3e1370d1e4e94459621e6b6f9eedd))
(b 92
(k 0x4355a4315c9b3240c4de469923b0ad9699e4b0868f9c676912dd071ab576c308a329225f8f119432b0cc72e576225926b)
(k 0x4b2045d835ddb1f354df5ba3a6792e5f9227726c27c6f48844a05365797e2256e648ed6d8d67b))))
(b 114
(b 82
(k 0x6f9937917cdb2a4372fcb31dc1786e6d87e5fa34893541fee92b8ee448be6da7c113290787e2b9e43e5ae5d9ee3c9da6a854ca5121aaed425b66f)
(b 80
(k 0x2ec1b6551e4916b871b6d769e9be0da93245aa3f374252ed38d526f8d76a94c5d9aab89da3c91f4150d3ddae6ea22b3)
(k 0x6a9be6ebb1e48936ca906f6b9aa3c912b31b62f9a6299be4b97e2b87104c8fc3b43e52299bdaa93)))
(b 120
(b 92
(k 0x9b5ab8cd943c953845dab47095a6bcdc4897656b9c891227c9be6491d3fd2b435766b)
(b 82
(k 0x4cbe41ad36309ee4a95a1b9b6c1374770c24d9225d8ee8d17c1beff434db499bc37c57225261ba3a358376d8be79)
(k 0x32c14d2d4346b6f83b0f760a026b8f26b6590d67a4ca92ec1e5c24b8404f26b0dc571b5961e59e549b699)))
(b 126
(b 92
(k 0x86d52f46b25cc70d5448d691184bb086b9cdf5d9ee6b98e9b)
(k 0x1f36533cd51e4890e75d9aa5712d6781b4caf933d2d3d8d67f89ca530d3fcdf3753d4b46b378a91ecbe930bb31896449264c86d24c916a8932659e9d))
(b 132
(b 81
(k 0x890ed2d1ed26879fe6195c1b69386a5a7f98642493414c1474ff3a52d4c9bc1b64cc3526619dc20a2b10cde318ee619fe9d)
(k 0xc2e3274c106f49932a727c2b8ee4e8c647815c352d3fc8930cdb37a440f6573284cb8cc1224d93fcde9b))
(b 54
(b 117
(k 0x1d46f26c1d236994ae0da653b93e991e41ac3f3c8ea489fe6193640a7447dd27b9de6a9ae569c66184eb5ce31ba739c26530d368f)
(b 99
(k 0x47b5cd317c931ac9d3042246b379824892924c991ecf27bb2c7f926389ba598f635d1edf079609323d91ec3)
(k 0x2cc7b6b91e61ca4db0d76dbe436dae979ce87b543b93a478f635b7c6e95e4e81ad229d0794c9ba37a4d961dc6f61837a2566a7)))
(k 0x37a4cf925c3daeca9354c317c749327795a598f24e8ea07794a65b61963b92e7ca653d37cb35383b2746f1dc809acaf0575d9824693e3c9127b36d2237)))))))))⟩⟩⟩⟩,
⟨⟨⟨(b 146
(b 159
(b 132
(k 0x2249132c793c4a91fa4d9423c8869f1033c8797e9ca788c644ab440d12899968b9e6285fac7)
(b 192
(k 0x99b94f342cf153c69a3d1713e56a6c78b2c1e4664b51676aaa7f9073cd0b26d42b5)
(k 0xf31b48b244d311e8483eb7081ab5a6629961be9b3144eda7335a9e25b0f12b58a658a932d166390a4ed4d5549b45cdf2187e91ceb0fd32b1d813c42d85e298194f20f23ad45a83e699364f97d4341)))
(b 173
(b 192
(k 0x76a6d13314b52844d96a8d18a4d8da73942a39a6ad1424291e6283cab5ce458be5a8d1304c525d36f3)
(b 204
(k 0xb716c8b8b648e758118a893cc16f1a18a5b2dc8bceb02aa9b437ccf4d89f26d6eaa9225f1e6aa9bea690c07c333696a298b6136d12d4bea1)
(k 0x5454d0ad4d91e4e9d6849fa42c859365a98b33534df3f5e646d6517)))
(b 187
(k 0xf32dc689caa145c5b8c13fc9f394ed25d366397c3cdfea79ce84a2ea693b43d09406821370d32d0b41e526d)
(k 0x790530f8c62f899bce82a130443021b05e6758be72a02cf1beac9e680a2e9482b2d199bcceb424cf39cc71e6489be8bbf4db2d))))
(b 66
(b 132
(k 0x3bc84d34432bc40dee78a630d3f45f44439d5920f1acea2ab2872c54832f8e53c4d53455f3d1aa739d6659334acd546dde8b933364c5304a92b5ee13a4fa44d53043ca1669ab5fb2d)
(b 216
(b 194
(k 0x16aef314345e683a02959826a9d615aef1b5fa849f403e33345de759828b1fa629e6509ee116332856aa5)
(b 170
(k 0xe516a9d1cc8f2b5130e51995b1147c3154a314b5729368892245bbc445364594a478f3444ad7293a6d113889de4898a4693a65a3e5f)
(k 0x3bc3be2ab710d9d26481d35112bc395e678836b960644e2ab4aa23f4333c55f3d)))
(b 180
(k 0x969ff691399ea5a1e275cbd3344dff7511b3c5a245a06609d66b899ad52b46ceb304f1528a135d473fe2626f332d4d772db483)
(b 192
(k 0x4f59d47cb74354d10d6544c8b6541b65e8185abbce735d4a13362d944cecb031cc8f47cd772a2628281a7a8fb95134b4bf6d)
(k 0xa5b2db45f13d44eda0beb73fdcb030e59e82d5cac526ccb344ad355fe41a1289bbc1e36d9ea1a52a9aaf)))))
(b 176
(b 132
(k 0xcbb29162bbbd03534af057579ef0d17c0f73c92cae5082f5d6beaf2aa95cef459332d)
(b 108
(k 0x10d534469169a9323969a2fa1b033fc16b3539499b681e66ac73956e4ccc74bd17565feef)
(k 0x95bde5aa12649b2441beeb3bc3e488dab70a11b49d969e2579de8b142075c4c8d0fc0d6e8688fdb4ff4595f41)))
(b 86
(k 0x14133c0ad448fb0d1f8869e88e2faac44dde448863b45f6382fa2412f132f8da218a703a0856b94b90569b46510c7e23830bccbec75589a9b2ad2f486a7ab69122bb1e22b7)
(b 196
(b 180
(k 0x9978c1cfd3cced03687e7276c343ae029e9da2bf3d37de72d16e558cb4ccfd394da4d87281f3332d3d4896d5d4ed9482baadbe15af13f48b4cc99c4c238be7eb1c99b9542ff)
(b 110
(k 0x333291c570099e8b)
(b 159
(k 0x1331ccff2445f26c430b5489a263a2c9e80d9cc8b7f886a6a2b4108b9e9ca18eb726d5922c585422fb95fe21a26a6933291328aa6aba9155d67a76850e055917ced7fa26ab2a28a89fbf55345e5acf)
(b 194
(k 0xf343d07266899d70b2270131c3fd4295aa64dbdc7e833224ae4c8761f90ecf)
(k 0x76aac4a5ea79afa869da8b0655691aa0a2ab75341faab33eaa9916a6296e4cd562b9166582faac7916ee522e82ff0f78aa7aba867512535b8862fa9a2ac6d4c9da0e62fd648b2adff1f)))))
(b 216
(b 98
k0
(b 56
(b 170
(k 0x799cc46adaa0916a79364ea26568e52748b4b51144dfa5132c659424d9ca31433284cb3996e5f0f3629ee1eec518aa137c9d22c917e9023cd9689)
(k 0x89509cc43f1a7e9e620f8176a2a224f15d4af2ca57c56da234ef41ceb404cb3cc32d6a7993afd0897993a0fbde5a8b0be2b48d244797e856bf4f317daeb7))
(b 170
(k 0xe526d2d57d013dd1f3bc7934c4d86a449ee1829b1cc9d36a2c3c87e2fadc8d97a3b8ad26c7332cda1ee531dc730e6e5448468ecbea1)
(k 0x1e4658be5aa84d723c3de2a5789639a223b96512c779e886032d12fd178764b0873683e949cc0657b9b4513bc3e839de5a8b08d36936258651b4be458f2b7))))
(b 90
(k 0x891beb52847339ccb07aad4eb3dcffbc8e622596a79ce4dca44f66694aa6aaa9e65c44af206d2881bbd65444eb52f1a7b8bd41d11ba9113bc8932dfe3dd5f41)
(k 0x1412889b444cb0ef658a28193741508beff065d5429d04897faac39cfa44adcaf)))))))),
(b 109
(b 76
(b 192
(k 0x12c0918cab90c5b0acab9369920c330da518864d8ec789de819121d840c875528a1a3ea2a8f)
(k 0xa7811444261a2591231a64ff4b43b075c24e74c9367d454370b14c81f1dc8f0ec37ab9464d90a212b13e92213e2b59))
(b 86
(k 0x3e9e425576612c43747e6d2828883e5585719a726e87ed05154a46e630f755a22a092e5dc340f2e723cfd9483e98c611b5562d8ae39cf11dca315e82245170ccb1185392846d16e233d)
(b 80
(b 146
(k 0x1ce09144fd0b628902739fa4dd64738a2329024dca422af347e06759fb41)
(k 0x2c6223e98cbb10cf70c6aa8ae1da5a07896768873107ecf6aa0fd28cf541a28b126eda2c4d73f47d26eb2470519e89e94453514e52ec9e5b))
(b 92
(k 0x96b1449de1a9ee3544f245293dcdd289767508919846122892eca6282dd45486650558cca60faf7258891447d3dc9e790ca77962288513e90a5b)
(k 0x85238a6890ec7ea12739f43f1126ea122883c92c7d434bb204b607d0fd1509374ae99)))))
(b 163
(b 89
(b 204
(k 0x31b3d26231bfc50c5412cee458864793b2848b1980fbdce51dca531d141dd8e47936dd0c58fa8e199be23ec79992e429ca83)
(k 0x102f7344c719447d8f170c57b9726ca7a1ef1563bf434652e72528ba763c9627b825ca4de4acf74047d19a3c0c6a53dd5263888dd4f7b692d80a1a0df594a4631dc832862ad7))
(b 97
(k 0x9523c811bc7d21494a828323e379ce789b24da8c1b8be1d9562b87fd651e2794a4c8e7064d926cf71ce7e9ae4dca4de6d)
(b 101
(k 0x3bc87335051735d1f4441ae4f15cee3783cac4e534c6512c851d461479425f103689ae95a162593347de26d28c0deef5e98efd)
(k 0x6d548f2d708b17c615497a0fa791bc650f2858ca6d394ef4db441d4794791717d4131502329ae7e91a23c7911b62a04953dcd7152fd36b1ca3))))
(b 181
(b 117
(b 155
(k 0x13b145015054d3dcd51034b9db292ad0b1e33d)
(b 141
(k 0x46a24a135501364a3083285ea75a54df)
(k 0xa5c0c5b3dc40dd67b8337fa2a8f094915ea819fea08952d89ac1c5b3bd0b47ccc8aa52a5872a54652da167bbf46f91e2f823cea4f0cc4716c5f0be55a0eda1be6526483318df09)))
(b 103
(k 0x8bbacf7106e7364d518afd1526c92a44889759be6a873e35069eb5c3ad16224832f8df09)
(b 89
(b 92
(k 0x1812988622a22968253d109b6a7a6e92c588fa2c4de468ca33)
(k 0x41b5418c5f1bd8e7e98a739525c8ee4692422f3337d8e6a9a2652829a8c622a127b8de6aa043d506318ee7ba82808de1ee6f1dc910dc5f42552d7))
(b 159
(k 0x2a4d108f69a2e9f194fd037ca31b84a2ec7)
(b 173
(k 0x5c92b5942434dbe5ca7c830814a8ea3c8d3175014f98a2829aa0c6f4252e5f2345c9aa638dd8b9b23298a255ae25dce17335849fa51)
(k 0x1b28316c3aeaa9e9062da3ca102dbd66678a5275a02859fa51))))))
(b 91
(b 117
(k 0xfd4f50b3c50909b3693241a121cf5913d0937a5c4ae12859ce09b36c0de24052f42d417eb7425ef184a666b9fac72762d91e16c9b3f44b3b942e5)
(b 125
(k 0x1172b2a0a2e84a9b033d4f12367a92e2231778a026d3f4067013951e419fa89)
(k 0x3bc1b5a64b84bc0d8a54962315128fbc4a3061449165c8da4f9a63ca5eeb07734cb93151f2883ba3c6f44b942957a589ca3b86d20c6f1dd460deed3d43d56255a0d0128512d7)))
(b 199
(b 46
(b 85
(k 0x5f0a9225165091e2f9446f0df84a16889f49a9bac2a8a7baca7fa5288cac94a22848da2f8b65091e7bdb418c5f16dfe41a1341)
(k 0xa9479b41ee8b5d9ca951524d9f42ecde0cabb184b13dd0619417703789d67ba3cd736a5c08f5da5cca6b8c61945125d0623c6d2c4a51ee9b1f4de89))
(b 64
(k 0xd10b18b90a5594ac735c9b0ef27a8288a0439606779d69e9e2910a57b9de6a936738992ac8520de2bb1095d9ba81a222388197741418de97)
(b 89
(k 0x20d2e811fe789ee8f2ec13cde9b0916aa167b9e26505091cc63794b7b8ca419dad7)
(k 0x478c69742c26d0236825a3c654b9af1f081729ae73a568da0275a17110816a9e258bbc378f116d021bd1e12b4dbc50939cd5329aebb))))
(b 64
(k 0x7bd141e52a528fa8b136a291651ada770dd31a64998ee8a9fe528f70cd0741084a55164caac40dde3fd01a29db11)
(b 176
(k 0x1324498c471767b9d63dc892c49e8b20c3a8ca42ab2419565f0225d685a649e6f)
(k 0xd511f689ee62a9e6a98ea0a04bb22e7aa0e8da1a80a16a083b8dea0af5ee9b222809154b51f7b9ca76b5c444bb8392d13cab446021452ac3e4f7ba82e7))))))))⟩,
⟨(b 99
(b 173
(b 186
(k 0x10e5f2bc50966162af2b8de8b0ba60976449a226692aecdf9581750ebb3e4df286826b16b44a4a17644a1cb3a09be9497e7b0c093d0e57916545613f9d259a52c3)
(b 156
(k 0x974a5471335da5260c7c99c4414fbcad6b1b7d6b1b0d1366829998723)
(b 76
(k 0x24acf2ecdf)
(k 0x2c6828b1ed253ec930df3d9167f06d598ff2902faed4203b30c9eff1ad0e9494a176a51f67b4a4cf30c9326a679428723d643ed865da1e598bb4ce222ce521423f51c9321cf3aca365b))))
(b 185
(k 0x94a251f304df2d4f1334ef1e2359332cc5322457abaa92d9d3110e5689865e9967899a5aa526fc3c2f666789be4f96a445534bd826595a4a5533951168bfcf9)
(b 161
(k 0x1435d12f8f822e62379275d53d2594c1d234749aa46a983d90e45aeccd37d1f4b9de79c3c15d59458d63d845a44a18e8fe55d454cc26687ac92659d74b711)
(b 153
(k 0x3e5451458fcccd93fc4b828a26668faa65a87b5684aacc1b4ca3faa46f68817e8732d04a113344a5c6f2bd770f)
(k 0x2ee666195244c1c2cdce959fe223530999b5d2a58fe06545ba4cd4b97f2351d292d412ecd224b55d98677cae0e8e888b4cb517aef2248f92977a232b0891e696958bd97e654bc8e1ed1)))))
(b 120
(b 117
(k 0x790358b6754a8f2a12c4a92b49f25caf2144b9dc92a268ea1e0fc47bcb220d942c4caf40ca3244ae43c1dd5a35c4e627b1130cdfe3a4d61074fa1e752b4951acb687)
(b 153
(k 0x8faa4872c40f6473fa5c9f40c47d8e4b93e5a95aa12bc27c6d1ec5b6a99e1ed315095e93)
(b 189
(k 0x40c1425f4292e40cf648b1cb933408f2d16cda13f0777843aa4976684716c79245313db54af28c27dbe54a067c9f6c1)
(k 0x1469321caf244489aa9d92e3d90a1fe87b54c76f9547f8e981a3a4fa5e899a22dd62569e4db068c1d0f6a9b6ef))))
(b 127
(b 102
(k 0x8dbbd11224b1334444b68ea6269bc434ca24fa3a4884fa149191b5448d128fa1e12687226221e4891fd0f4448736d1b474ff77b1c12f0f7881789e359d4871dc9890e3ba2626bb)
(k 0x10a9f09359844cdea92d4973fb4c3bdb605b8da26a969a44df0b63f9124892e7f8d6b105b1dd3e258de5782d4913aa5274c4cf13d9fe3592ebb))
(b 113
(b 117
(b 179
(k 0x81c7444666958ae8edcc2850e9a95e0ae75458f6972f22bca12ccc3a0a5331)
(b 181
(k 0x952f8b67505d48912739315499a4692e7b0a1668ae4b9dc1d8f62b912308751946115c77224b635a1c1073b9d5524692e2b946599ce8b)
(k 0x57b5a23033c5253ecff13ba09e240cea99a96779120ea8d2c4cd2265707)))
(b 147
(k 0x50c451d077ccdab0f1de87877cc5fe61a5a1425b8895f1b1418d91694a6a61a4a88a3a10f289fca122d6303)
(b 111
(k 0x12e4394257a2651b0c7714228c754592e2b90e0b71128cfed5)
(b 135
(k 0x49d0f44c499160ea49b35424388da8b6d3f91143cef41d032db542a51650a0651b0c08e7b508948ea6545a2215d77ca4e92bc99c44b6b3)
(k 0x2447f254a325c854c5aab70a3ca51b30cdb445de335034745d44ca9445caa1)))))
(b 155
(b 117
(b 181
(k 0x286235d1ec8b1bc3a54a489125713b44a833108752942458f697)
(k 0x5b56bc5453a416d45a4aa69fc8c12ed19daa69994a56825e76d1334277416896ca11be47073e425e7648851adca56a96250858a5c9154de30f))
(b 111
(k 0x12ec111344a3a568fe969f6087ac8cc2252a569225b88b54af)
(k 0x892b416d5251b54e925c54966788a346d0f445aa6da2691054c46364b986679e266946448ad16c7f3ec2b6a651c3c2b6a7136ab4cc1)))
(k 0x699ed1d3a4df2447490e8e8de619223baec2ece95283e498ee122a928c8940c9f3a4deb703dd16263685d9ed1d21ce94baba7997aa1)))))),
(b 112
(b 102
(k 0x1aebd2ecb52b4cb0dc5ea1251976589029982f65b013cd0f6b856b5cbd73880af5975918e5e9967fca417d03779e647c995260218cdf344cb1edff41)
(k 0xcb7794a1ba9ced2f4ad13c40dc28790e5ea0277ac41627970812f01a3b84ef4a8ef569da65aec1de31a54976397a7695a73858ab4bb2f4a36b843cdab12f5a2b7))
(b 200
(k 0x3fcb542789625e8f65da2265c2d090a898689444cd28cfe4394a1b6c92ec3354abf21cf60febd59cd1295790bd8f9a23f89f4d21c5f4dbd0a225290ecaaf210f7d5345f4c7793fcb54301)
(b 101
(b 144
(k 0x32c8750c2446d965e9ae5cc1c3d9de9d9a251a06f312d2f8eea88f69298701)
(b 102
(b 68
(k 0x14596ef0635f9a25a92e6badc47e0284a8299a22bd)
(k 0x5a98cd7224bb3440f8e6888768f066ab6b25fa1c1de8141cd76698e5da026f9c265880b5d41444cb5e9dc2ed6e568808e44d184ad668f608acd14487779960c6852347b25d7a4f))
(k 0x1bf03424c31ec2fd4a498bf2dc932c51e3d852b24bf43987470ef6692923d2a659861c28f43cac2dcbf7790a6b881a3c873bd1139562ad1031de5283aa241ca5224b132cf124cad478f6ed)))
(b 189
(b 102
(k 0x555beff41d01384ad05aaaa8777b2c14509779a2809014263e4ba22bd0ed85a22808a0d0c8732cd147dfe8481034107cfe6597eff09f9fddf0939eaacd)
(k 0x2b5093fc8729cbb0a6c24cb778b732c872b5ff47445010bb4859a739e288a132b066ade0eed0bd809ae8492a739960a743b2dde88976db))
(b 68
(b 102
(b 233
(k 0xc6b56698e4b9ae5dadc4b60265b8447d8eaa91a589964394eef1464b976688ef405968fb6c83844d349780a2e77aaa88a3ebd)
(b 244
(k 0x10f39d174242d4db6598e4699a871ce6ba1ea0a127fa5c45e02589767fa131f10f36d417985ecfd415ae02849fed1)
(k 0x20f5958a2447cd644aaabb29c2fd2a51aaa8499643b1c36dae970e15892a7399ad10c7556128392ebd)))
(k 0x2ec9d36c9525c8735cbd24c4b97a47972b721e4a90e4b8e181a22859fe12a2fc734baaa469fe52618879e299b84b73fced2251eb11038792a79aaa769b621ed137cef2e65236d865ea02a7))
(b 57
(b 233
(b 144
(k 0x1ce952f4cb2e428d8268a3e5cc1c45e5a85a3e77a06f304e94c7fa89863d8cb3451f28d4301)
(b 158
(k 0xcd3cc892b4bd222529125ea2e4999707)
(b 109
(k 0x142cd21ce725c8390e4bbcc11ecd77ae4336125f9cf1f)
(b 102
(k 0x9dbccbb3bd1147c7092ea1a4e8fc0480a232b109779ce79a0e8bd5420e892dd9a70847d8e517784b5a30147d7b47)
(k 0x2c4bd344ef2025897ab91de5ea8ccb0a777844ac4ef29ca52168e872025da3e224bd3bc7b21ce1a385dc0cef30c7b396aa95)))))
(b 144
(k 0x2c5e3073bd110b12edce79c0d0928a6188894d4d508f701)
(b 158
(k 0xe78199b0b49d1f2fd4145cbd)
(b 193
(k 0x4397666c0c7fc7cd739ccb344b945d09095669462852d47d7a7790f010df81a025ca3f11)
(k 0x23ef33bd0723e839de88a2ea0877d351f28d1115768a868fcb602a12e415b0b969de84858b84ef2f4c74847f11f969a29f94a70a860218f1f335433460747)))))
(b 102
(k 0xa0af575394bb3bc4a5fe8586892e772347347c8f294871fe0345129a3a1ea08e73fd495d9b73d0a0c0d76a39b67290e3fd541b779685e6848acc25613357532e028bcb437d028b9cf11)
(b 92
(k 0x2d46d2a40daed54adc7312a36aecad12a879de4490e444d72ed5ab1)
(k 0x80a22769fc3f97e6594e41d5219a7f1b4bf4b9773d1be6691a4984bac4df2a4ef3f8ee65ca44f5b65e9464b95a5f96e49856cd412ecd879b6569478116da8c44fe531b6c3)))))))))⟩⟩,
⟨⟨(b 170
(b 112
(b 101
(k 0x751e52d15c6d2444396a729c66c9a29b0dc8598e569ca6f9b2689aab7282498f20da2f4da0a72a222dc11eea9318c5f32d055a47327ea98e755a38a0d253f54d695e65aa1)
(b 91
(k 0x23aa7244bd2dca13548496e679b2ad)
(k 0x56aa482a6cdf155a496e254d332ca72b4a937cbd31cca254d332ca72b4a937cf2e90ad5b94e112cb34c9b2dd42dd15a6983eab5426f856996a12a4df4886fad479224cb2f536e3)))
(b 102
(b 101
(b 94
(k 0xec4b1cc8722c7b01337c5e2599c27ecb859a2459ca5f18f45a466265aaeae22825f525535c4551468ebe9ca47)
(k 0x136cb21682cf4224ce2f85e4b08e568ea6f8f65ba0413f448bc73659c68582fa6c671b5a26f9cb07))
(k 0x5aa4cbd32cc709b9198e18f337499e56a3e849b21beb531dc66a994d11a282872409365b97a56a5a26653b7c89244e5354ad34526790bd4894e4086a99cd9568e9205a28d))
(b 132
(k 0xb92a48d3549d3449908d5f8f20868f7486f64ab42e656a39da5a83090f2b4f596729ee235aa5e9be9f)
(b 92
(b 99
(k 0x85a7c89244c7344ad09f4f56e82a5256a5a6f021ad5be3c9b25e8f7639a6729a2569da93)
(k 0x1bc6f9964c952569aa3596a6eafc7922c5493e5a9125e8d6c908fb7d3e9b952839129ea5638cd54acad859a2b7))
(b 192
(k 0x24d6a9b12b4f9473b4f74252683b2c4151683876a2d265faa4d51be4f9f23b89f6a9d2b7)
(k 0x9348d4f3a41528740a5a959092fcf73a5051c6df4999c27e826aa3ea3a463a52b85a127b09b51ced22ce36592a6a95a5b849b8cd53b4d921d0554874a6cdf2fcdd3d93b3d))))))
(b 186
(b 112
(k 0x15d69916baba4a704da648b749e26e94f692846e899ae916538a6c0aeb414143a4aeed09b769b32d)
(k 0x27aed21cdf3547885453eed5759609b76ca55296a2c0a9a0a2dda7b2646e9160dd749da434b536648d65fa3cae95d27a25bb682789326ea0ebe8b4bb4f131cd93e4d64ce0a1be8fa7d0b38e5aa1))
(b 176
(b 218
(b 102
(k 0x444ce8117d074b4459baab9e26ca4c4c93e969ba719aab3)
(k 0x36ccb354f733d94659022a526a7a0e35ca447cd5b89eea0845ade528f0de4c95a4f8b62b91e35a5acf036b1ca726d5a489c64599e2ddaab3))
(b 194
(k 0xa9d3e3ea127ed51b24ce9e5a9aa54a0ea4b3d0b27ea0aaaa4af2ba9334fd5731c4fb66e2b3)
(k 0x1eeb36c9cb55355491963d9262b59e5b9aa5a827d264cdcc4f932a2c1d8550db447d495c5a663a7e52596dd)))
(b 174
(k 0x95bc44f8d52b4a1789ce74a64b31acf93b46a942479be7caa259adc35622748d693a2639c78a2699b2ce5354d376cf42862646a0e95a4f2d)
(b 180
(b 194
(k 0x2cd22719937145ccf0a76eb7c2a4df6e837e6643b753e569a2639b280a84d5)
(b 146
(k 0x19d276551442da605748a4d966fcf43e6ae999e283ad263a8aa1)
(b 218
(k 0x9354ca4d51be69cf4c90ad22c6b789c643992cf0ad4c93e3e56e8f132469f27493e1aaf138d6e73acc38d126d9f2359ce1b65be146132cdf1ade2a1)
(k 0x1429978a8b553a4c90f136c531ace7ba850adcdb39e8b3d))))
(k 0xe344c1bcb3638f126cb344ca747c65a268da7d175d1e235a2e8fa833d)))))),
(b 156
(b 117
(b 76
(k 0x8929656d347499b7c28e95234892de66e7137a39ce9da3b0f12b44a4e12aaa8d65bccdcee3)
(b 112
(k 0x1364309b279da8b38cad2bc5316c6715a1c69b254ed2189b2549f16cae5b9ec71a1e6fa6438dce809be878f2a5)
(b 64
(k 0x1125192a4fa2c38d3e73946879be20e6538d334da3c0b66b2b44dc3cca4f8f240ce771a94195a6879366f94699)
(k 0x33c0d0f4cd2506795a951b39c3596e38c6b32ca928d0547835a3c631ec795289c20eb72b51e3c9822d8ce57871946992dc139468f35a0a3f))))
(b 112
(b 99
(k 0x1a6e72a4e132d2735ca33c48915a78c44ed056ccd3749da65e91d4adbe609af03)
(k 0x933cb3cd728cbd2b4a5152679be879ce8085b1cf0333d0f07b56916af28da6910932d8de1da931bc5745946a717a719beb7))
(b 76
(k 0x38c959c687a0657bac9b276689c215ead29ca928c28e765c9524d9c63595e8969b3c28e56999c687870b4cc15792adf)
(b 64
(k 0x788f6cf43d333acdf1367592b6f9ae8ec0d0b0df81a66859971114e699362570343dbe2250f679cea3)
(b 52
(k 0xaf0b771a022b4af2a5a687bac9b0c151835a6ca73f887a9c9b5791e88b2c40d263f9320ce6b1e443244932fc8f518bf264246f27f5796edf)
(k 0x37c631ec1ad368199e9d8f25ba3caf12b264ce279827586b071b7c994999c531eca5578578af28cd65488e930e375a944ae764da1e9996e8f13de47f))))))
(b 146
(b 117
(b 104
(k 0x506bee74ed0109dd05f2d32fc2463a256767da223c46f5fb8c9b9ce608f2df)
(k 0x27acc9919d2d04da449959859d7d1e2d97e1f8de6f90c739368093a1cf1d446be2b4e39d89b6f97e5702ba25724d97e379be5193a6b))
(b 99
(k 0x3daa5110ae49a22cb2cd0323a9696627a664aa06df)
(k 0x499c49d13aa31bc37ca93c95a141599ecdf44489274a369a441ae8237939264a52cd1d3b4ce888389d67ca8d2d40d113fa9c38d526b9be1ae758ae7f06b78b7c6f3e48f51a06bf)))
(b 186
(b 180
(k 0x3fb9d551363c93e7c9ae57504a51417382bb8d41afaaa39dbe9d82db9d4ab3)
(k 0x5b73aecd337d0113620657dcd4f379477d1322eca339cc1218b9be55ec0c1433cbb719ae206f94ec38c2b2d91e3b8ae45aecaf18271b3d3a3d84dc0c7b22cbb07196ca645b9d6741))
(b 226
(b 76
(k 0x1275da5a2ecf16fbec96ceccf)
(k 0x4b4fb25b0127527414f105d9e26b95e22267118081ee03415f83560f014cd2340cbb5e4f16f93a1ab113b60a222f13b4d72b44e47e7693ac10fe4896e529126993a1f3415db8e765b))
(k 0x6fce4889db0143d1b48c88bc427293bc89e3d8ee1f341598fe4eb5d270f149e0a0e771aee461bed73c62e6789baca82cb5274cd23496024b4fb37cd73e6766f)))))⟩,
⟨(b 117
(b 104
(b 97
(k 0x6b279944a63e789f63cac2dd0575f91e3c90e36936c905063ebf81a5292936738599952b41e66e9)
(b 75
(k 0x1413a47391e1d2e7448f34b3ec7db544a91e4da666ea4a7dcad3b)
(k 0x11d81bb4f15442fd926fbeceb48448606e9252999d24d83190ec916d6a1aa917385b05d2da14a92b46328c7526c9123c3c50a2c92a3c9bd7f73)))
(b 114
(k 0x14d0dd394bcdf5453b0df45cc4758f62d966458ee41e63410999bd514f5226fbec3ad1ebc9662d9ae06d7d9e28f35cde7681bcd6f198ca4505791bcb34c4f62cd514a5323ed01504ff4c51ee9)
(b 99
(k 0x1073ec6f14b7d96a83b5c1bdf72b083a7a94c752b7686912136cad694a4b5116958d651ac259a5dd3033e4475233589cc74fb2b9be06b9aafe620a3479ac672647b1be52f1)
(b 92
(k 0x1f674a12571096a91278878da662430eb848ce8e9f6289d20bf84a523b3ece9379466b07ccc4d651966759d23ece93acaf41)
(k 0x244ae339d6598deaf1e2909d26ba121d29712eeb2ccd5a0a1c788f173a5e9d9f694836be5ae99)))))
(b 141
(b 110
(k 0x10ab33accb3e4fb07cd05227490a3faa424c917c96675ab4b1116448fb0b2f9a596a81a369587dad5be9b)
(b 173
(k 0xe95a9129b31c41d36df2f4d5)
(b 187
(k 0x3fd6e9d9268d9aaa91a41fc992c91a3c91e4dab47d88e126f32dd922f8a5aa5d28ea5c276f33ed5256962839d689)
(k 0x7ca4cff2c9a6a910724df269966ad1f6599aa65a242a652809be6a848d12d54ed2b7d836c05094a5d72d))))
(b 157
(k 0x4256e81cd4c93a4302f9669632f05fb352e3c9e2206e92dd2922c795a996df0b7849be65a0f2345c18ea53696ab9946578a3294b74b52e07f44a8cb12457b01)
(b 137
(b 168
(k 0x16547cb10d35aa466491e9d97e809be58dcc2a56e6494684a7658884a45174ed5a6d0c9969125899a51a5caf)
(k 0x544af11e9799663a02f940c6fa7614b2915e468ea2e15e56c8cdf2244cadca32c662f1))
(b 133
(k 0x2471f4dbecb13c4137294ede6739e248acd0103ca6cb5225e678a024ba3e6697a48962cb1034da5234c9b7991778a12cf)
(b 125
(k 0x34d4659ca45fbe50332d1f0b9ad46d4ac9723d4a4c95259b7c89)
(k 0x4bc8d3b2cc24dd25e93b17395a429da665ea52e93fdbeb5224a932cf946c0df49b351f28e463fa064a5135aa2e588b522e9499e98aae83b34b12e4b340d3b3e52245d5af1))))))),
⟨(b 99
(b 161
(b 146
(k 0x2ec40e925d8da83aab293f477a069110d40d3edf2842e53e1bf1f60a8b17)
(k 0x1094a4a137d1701d9b71a988ae378a4c2d1145e8b3d129b6a130d0e298811e82bb3952f43cd33695611d422d3495ce2e6f82995e9115ebac5d4537caf1d))
(b 169
(k 0x3783d8d11d55424292a1848de98a2f2d20694a9257a5aab83b50ad2af9be8bc750d0891f47127d0b489be32a2edd)
(k 0x27d0b2ecd515a84a5a6e977034046aa9a2474d4b6129e8e540cbb4acc18ebd420665609caf3)))
(b 169
(b 186
(k 0x9f0bb519824f9421d98aa52442edce4f9cabd31c315e2878fa18a16ad0b4a733b4b5491794737c9184aa22ac4710c531e55721c5597c2edba578be820f29f22ca32b5172acae89)
(b 194
(k 0x458ae890bd508f25d9be9db744717d7b85ec2cc69bf47a4aaa256f74becb0932a2a73f5952b1790e23863d962e2bcc427e52498b6569be05e8924d22224ad31ce75084497b491f553365ef59)
(b 202
(k 0x1b6663316f1ab4d657513e127792b45757877310ae489265594283017ab49f50872a7d225184fa4576dd)
(k 0x176f72845f0914245a76729a68b8e728c3c916ef34ce51335eced1748897af46d06d529133b51d76dd0bd378b61ee4897b492b49d8488ea889d916892b444aed036ec3483))))
(b 176
(b 159
(k 0xdd1b49148cdf354f13dc355426f9ef2d45c155120c765c6d0b3c9a65d83ca24ad6a8bd22413eeb24926c715dcb4d)
(k 0x2860229b033ac458f32d394bb7baf4f111d45de2728bb1f4c57bab4aa8f752d2b304d54be5a17ab6c7e3a1ee81b7cbb39431dca6a9be51a4e8dd1e9af5))
(b 155
(k 0x9160976f5045a2582276f1404f7059429b25b5da943ae023de0699a2287a0e7a9e6bd)
(b 127
(k 0xbd11b5e87956bcc9127c122bd3be36f72ec4ae8a569828d9eef505dd15ea12386a150b3dcbb06d869ee859e55af1)
(b 183
(k 0x1ba5cbbca3314c11e24f982729aaa51826a9463bcf56398a891459e81daacf75063a49a5aad)
(k 0x2f5066ea3b035140f2b92ec732854a2348556bc440cbb529126098e83a16759ee7998a234c5206f33dc952250b568226770341cf342cdd5e8819ea7b8676d4c493264e733))))))),
(b 132
(b 170
(k 0x8199a43ad4a70fe6996aad394c1)
(k 0x56ada99394f7304e11ac16a8723e0615acd4c8ea51856a1eb53dcf1394c1384f68fd3415b0f3d9c2ba81fd5ab5394cd304b13848f29cd66dcf42c5c26c9e25a99b0d))
(b 147
(b 165
(k 0x17b031fe96a1b2947cef12d4d92e58a7654946434a33bd6a5ea3c217334f92e548fe5f982518bd254a926cef28d6a7b)
(b 158
(k 0x3da7d36c10ef8b8f60a28b1fc7b4d92e5fb1c8f10b4d94ad70d609b9ec0cfe88a5a3b9162229b4b4b742cef478b704fd9e1681cb5232223fa825ec34f6b5)
(k 0x40cd6b552d134ed452644ba2670a5a99a7613647c0d6a14ac73047b1c20f6973bc932960699ad50f47070c0d3228c2ca973590f033bc4c9ee9a88a8a25cb944cd7304e147e5b2b)))
(b 107
(b 187
(k 0x204f70e5879eec73c4ad136545453fd2d29e1e25b291ed415453d7685b22d2d08b969da7b6d8299fc24cfe7b2955ad7)
(k 0x4b95acd15a4ba1e6d9ee25a76b5e1a7b12d365825198e1db0d27a7fc441ee1e5295a6dcb5ae1aef72049f394973c47bab59b29))
(k 0x9eb4d0347c4f4d69697ecd05ececb726c922d49b214933f9ee5f9ec0d6c72660687877bb51f24e7a3b61a3b4d743c25e1ec72e65a8f))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40100100400000000000000000000000000000, 0x40000000000000000000000000004004104d0010000000000000000000000000000000) :=
(b 169
(b 184
(b 146
worker1.1.2.2.2.2
(b 126
worker2.2.2.2.1
(b 141
worker3.1.2.2.2.1
(b 121
worker1.2.2.2.1
worker1.1.1.2.2))))
(b 196
(b 103
worker3.1.2.2.2.2
(b 117
worker1.1.1.1.2
(b 110
worker0.2.2.2.1
(b 159
worker3.2.2.1.1
(b 180
worker1.2.2.1.1
worker0.1.1.2.2)))))
(b 208
(b 186
worker1.1.1.2.1
(b 176
worker0.1.2.2.2.2
(b 178
worker0.2.1.1.2
worker1.1.1.1.1)))
(b 202
(b 156
worker2.2.1.1.1
(b 180
worker1.2.1.2.1
worker3.1.1.2.1))
(b 178
(b 192
worker2.2.2.1.1
(b 212
worker3.2.2.1.2
worker3.1.1.2.2))
(b 190
worker0.1.1.1.2
(b 186
worker0.2.1.1.1
worker0.1.1.1.1)))))))
(b 151
(b 164
(b 202
worker3.2.1.2.1
(b 190
worker1.2.2.2.2.2
(b 196
worker0.2.2.1.2
worker0.1.2.2.1)))
(b 159
(b 176
worker2.1.2.2.1
worker2.1.2.1.2)
(b 144
worker2.1.2.2.2
(b 179
(b 178
worker3.2.2.2.1
worker1.1.2.1.2)
(b 119
worker2.1.1.2.2
(b 114
worker3.1.2.1.1
worker3.1.2.2.1))))))
(b 157
(b 178
(b 144
worker0.2.1.2.2
worker0.1.2.1.2)
(b 184
(b 146
worker3.2.1.2.2
(b 176
worker0.2.1.2.1
(b 126
worker0.2.2.2.2.1
worker3.1.1.1.2)))
(b 176
(b 214
worker1.1.2.2.2.1
worker1.1.2.1.1)
(b 170
worker1.2.1.2.2
worker0.1.2.1.1))))
(b 163
(b 196
(b 180
worker1.2.2.2.2.1
worker2.1.1.1.2)
(b 184
(b 146
worker0.2.2.1.1
(b 126
worker3.2.2.2.2.2
(b 206
worker2.2.2.2.2.1
worker3.1.2.1.2)))
(b 178
worker2.2.1.2.1
(b 190
worker2.2.2.2.2.2
(b 202
worker0.1.2.2.2.1
worker2.2.1.2.2)))))
(b 133
(b 184
(b 159
worker1.2.1.1.1
worker2.1.2.1.1)
(b 175
worker2.1.1.2.1
worker1.1.2.2.1))
(b 178
worker2.2.1.1.2
worker0.1.1.2.1))))))

private theorem closed1 : ClosedState 279 (0x100000000c0100100010000000000000000000000000000, 0x40000000000000000000000000004004104d0010400000000000000000000000000000) :=
(b 82
(b 132
worker3.2.2.2.2.1
(b 108
worker0.2.2.2.2.2
(b 192
worker2.2.2.1.2
worker3.1.1.1.1)))
(b 94
worker3.2.1.1.1
(b 114
worker3.2.1.1.2
(b 109
worker1.2.2.1.2
(b 99
worker1.2.1.1.2
worker2.1.1.1.1)))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2.result
