import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2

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

private def cellTable : Nat := 0x854220d0481401fefe7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed72b85bad96ab459ac962b057ab95aab552a550a752a9146a250a7d3a9b4ca5d2a9449a3d128842a1106813f9f8fa7c3d9e8f2783b9d8ea73389c0de6e369b0d6693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1c0d0602410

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
private theorem worker0 : ((((ClosedState 279 (0x40000008040500100000000000000000000000000000000, 0x40000000000000000000000100404004000c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40000200040500100000000000000000000000000000000, 0x4000000000000000000000010000c284000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000040500100008000000000000000000000000000, 0x40000000000000000000100401084204800d0842000001000000000000000000000000) ∧
ClosedState 279 (0x40510100000000000000000000000000000000, 0x40000000000000000000040405044404800c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x40500102000000000000000000000000000000, 0x40000000000000000000000401006204800f0848000000000000000000000000000000) ∧
ClosedState 279 (0x40500140000000000000000000000000000000, 0x40000000000000000000000409006004800f0008002000000000000000000000000000)) ∧
(ClosedState 279 (0x400000040510100000000000000000000000000000000, 0x40000000000000000000000401044404800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40020040500100000000000000000000000000000000, 0x40000000000000000000000405044404800d0040000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x8040500900000000000000000000000000000000, 0x40000000000000000000000401006224800d0040000000000000000000000000000000) ∧
ClosedState 279 (0x40000040040500100000000000000000000000000000000, 0x4000000000000000000000000000e284000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0xc0500104000000000000000000000000000000, 0x40000000000000000000040404044004000c0000000000000000000000000000000000) ∧
ClosedState 279 (0x800000040500140000000000000000000000000000000, 0x40000000000000000000000401006004800f0008002000000000000000000000000000))) ∧
((ClosedState 279 (0x50000200040500100000000000000000000000000000000, 0x4000000000000000000000000000c284000c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40520140000000000000000000000000000000, 0x40000000000000000000000401004004800d0000002000000000000000000000000000)) ∧
(ClosedState 279 (0x400020040500100000001000000000000000000000000, 0x40000000000000000000100401004004800d0040000000000000000000000000000000) ∧
(ClosedState 279 (0x4000100200040500100000000000000000000000000000000, 0x40000000000000000000000400004004800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x8000040500100000001000000000000000000000000, 0x40000000000000000000000401004204800d0842000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 170
(b 196
(b 193
(b 204
(k 0x58cdd54d73314544d63190e18f5d47d06ab29c389de6989ab3cd34a6f20eacf34e82b5097b1aa2588e652a524394e9eb7c2c5ce6f9a66484b21d4ef1)
(b 197
(k 0x106d150d5358cb537c21da3a19a2b1c8d8f0a5b391e254833c50e182ab3c4b568d2d090832d4df3c50ec7ac6538256bb8f68a1373)
(b 218
(k 0x8347b1cb92b4b521c9b29c142c72ccaf29d1e4d98c23cc62cd1f2bc8f2ad06c1)
(b 211
(k 0x14155d435645ac8d8f0c7ad59e3bde26fa7b4b17da8a1a91ab373069d063e6fa068ba7a18eef34de35f)
(k 0x1e29d29c3bca726de25a97e1deab254b70ab60a9647acca541b1c5656a19eb59aa26a69038b9bf61)))))
(b 175
(k 0x106b526c6321cd102656741638ab64a2a09531b9c994c51567cd444ce733cd363863c0d5e5cc5c596c62b31f40d5e4d82659f6547d2a5954554c7523d0edf)
(b 187
(k 0xa5a9972cf27ed309d63a52e73249fc8c20d8ec1)
(k 0x57c0cb315ae729c5762692bbc4dd29515df350beb1e06898c19497317081acea653aae438831e5079b84aacc9929e8a2d4b12b4c14247923e52df))))
(b 208
(b 193
(b 167
(k 0xab224d13d4b11924e9ea4a83bd828326c7f23d8e5c962990aca5c9531a7a5a94a4d9be6587726c6325d695cca51369f23ce2a7)
(b 188
(k 0x1cf5547c5feb2ababe9b853c0ce734ea6950f25f962678d34eabc275ba7c98ab909dbdaaea99092749fc1982e90e255a12af839a947f4c93a688e7665695855754d4b57d06c7)
(b 153
(k 0x43cab264264ad5b9aa589ce69a54bf106389ce8eba44a97ef5)
(b 195
(k 0xe93a94e8f09d4794e57d734b92cc126cad0b346932448ee2be6b54c774a972b516e4e956579923b8bdba551a586793d3db98954f6be830956794e649662755e16ec97a9d29f)
(b 209
(k 0x11ec712cad25ccf1fcc126c31cfe4d9a63ba3eb509b5999e579923b9a274a7c3d4e94d4ea166dd4d5754a869a75795f9f252cc18a8ab2ccaf0c1a989e77a64a52dd8e83)
(k 0x65a6cb32c4c5454f909963c24d13d426e1273a3a3b9ea6895e95))))))
(b 169
(b 112
(k 0x13e9b14c48d6a789be2dc714f97e689ac3253e224b33049f3bdba325a25099e83)
(b 103
(k 0x59b74c11dcc50e76b9ba428e6479329f26c505ba42932b51ae3a9a66499e63c94106c94c91ef1)
(b 85
(k 0x995fa5cc10b7ae99e5c94e519669f052cc5395fb7c26d326b9aa5bad42fe62f1)
(k 0x4b982b31dca3294106c14c98a5091edf29c53a6ef11823b98a318d678a7c29d3652966479420975ba64f134ccf1d4a7035a656e59a7cab45))))
(k 0xd32cc4329c175669c94ead44c275a63c94e3a96a919825993e1e5452b4c1819e21e25596b4b27d57026ea6ab2d696609e29d7383c52a9d514b548cb927d4f2b5df15)))
(b 188
(b 193
(b 220
(k 0x53a6c8347c6727c732940a7a2b2cbe8f94aaf3449713e6894e4ba9652a463bca44bba41cd4a319063f9ce1668326d82c7)
(k 0xe69f1dcb931c17d823b8d6528ff533443047fa992e5cd7caf9e2559a2b3a6e1a34bd9ca526d93949734b))
(k 0x13969d5c2bd2da798e60a7227ae748d410df39d2b39aba6e1cf374b4992e44099e69b1c4c9665c9933da5bfca7))
(b 204
(b 193
(b 167
(k 0xa74d4b11c4e732c7798a65860b1cb12d5454c852aaccb54c9b53d5c3bd565393629d96060bbd06c71fca727cb12b4572747709b639cd3363)
(b 153
(k 0x18abf2c4a73e4e70cf9692e538f92c535a88b194aac4f5294b94ea59295a9454d464cf4b117e58ca6c699)
(b 209
(k 0x2657e55a0cb15449f3e4c509567ad49485fca4af27c9b2d5326288325c7f13c6b34c774a55763)
(k 0x4a4752c4d5374d3094b3cd34da6260b2cc51aaaba52252cb12967a54b9284d53156a2aed34d4e73bc5fa9638a1329355575d))))
(b 175
(k 0x14198cd4d30aba093ee7464f518a599ce64a3267821e0ecf1e4b35585d6ba97214b506b42906399354b8fe7ad8d32df)
(k 0x2555adf53d5d17e16aad58d394ca1e4e9ce62842b54dd3140f2976e825e62552b4a74ca5a0995fc752942b7eaef5)))
(b 192
(b 220
(k 0x13dafad4e93d5231ea6e96a55837507213258291d054f12d4848387941a9a529ea9e355412bd4f324b37aa7c143afa56427f95e9ea3a94a469c85fa149729c1f7759ea829923deadf)
(b 226
(k 0x4ba8a6b0514d6df4b96a7726c832b41ea832ae42242835a9d212af51cdbec11d28aa5aa286fba5452be429489ebecd537c2ddbe6ad15ea9f)
(k 0x2544f4ff4ba5a7ad7cad0634796a2bb212ba968df7aa835f4547a855de54137e428ad4d06c153c242d12d4972b4d61bf21454f531890a5c852b54f2bd06484e945460bd4af2e4e69f)))
(k 0x4540df91a669696a76f54d45a915494833a4c937c20d677498ea8abeaba5a5321))))))
(b 162
(b 181
(b 208
(k 0xdb324b129cafaa6e72044c583afa9a4fbeca326670cec4855360a660ee5ca12539eebe6bc5c485f6a98f26c95b23)
(b 188
(k 0x15616242dd4db32c58b5d3e25c25d56713e4d912ed79ba12153451fc531cc4326ebf7b48cc10555cf7f60a6ebd87f0b10df3a17d820ee31e7d933faa6bf33)
(b 204
(k 0x4cc41e2694a5c83ab4c9b32d90569bf0754b335f056a8b2b2947b8382ace307535b3834841c44f549363b90e528fe21864a5cdf48506a5cec0fe812b4e789a827a9f29492178d4d23)
(k 0x129304fb48c4a6f6a5a4690c25330c1b1a0ea090744cd91ee764eea60ada5bed675ed5d1ed53af835ab6471f))))
(b 175
(b 161
(k 0x4e66aa3b24ab31cb333c18d824f867cf55392867aacb12cdbe276c11eca999c7c30533a084cb253e0fe992cc4d92ecf224d304bb3f3656d75335584d50a9929489254af34d332c5bf37)
(b 173
(k 0xaf93285344671969f0b7b19624798adf)
(b 179
(k 0xab679a337575254cd19036d4461598f22c74167855c7cd3324a32fda262a32df)
(k 0x2accf4c41e556df2bcb34650313e91a761be4c9a4a926aa5a66ab32e3e2a75f5353b4cc4c9a699aac2657e4296e9db7e6f13))))
(b 169
(b 167
(k 0x2b5464e98ac937cc734c316be949aa27ed531dcea72c69b9a29095a6098e29cc12dcad9f92e99)
(b 153
(k 0x2a582995f95a27e8525cc55b95e6ac7416392add325095e6882aa529b25cc55fbeccf)
(b 104
(k 0x13f7d86d2751373acc2c6d94ccad4fdceaf0852ea66898eaae9465c52f3ec3dcfd0f73b244e94642b4c53839add323391e7c98ad5)
(k 0x242a6b5d6667b9cb7234bf34caf4a4a33551d13f8e87b2a4c74fc57e3e9fa6e837398b330216a6b334dce469464c94e0b33189fae4ad19d2a528eee76796e63c9523))))
(b 193
(b 171
(k 0x157414c966e74d4e13c4d53ecb72c428e8bb9ce19b9f694a46cf2fcd3)
(k 0x2c4d55342eaab344a9bc67e99a1227c3069e9daa6aba6641aacbdaaa9daceaba664fa662f0327e17392a669f504cfa39e2c197b4fd8359d3355cc18bbed37))
(b 173
k0
(b 187
(b 177
(k 0x1ce97d3d074253b13e739b69d9066fa673f)
(k 0x2ac26f2984a624ddb68cbc52f48cb333c15d3ca6aab9b859cd5ce98a320e79bd0533679b62c4bf324c12b497345694640f6c99ba5eabacc569664dd2f1d556cf2f69da5e99a9684a9dbf07))
(k 0x5999e81a5e4f9be5894e99a4a87b9d13)))))))
(b 180
(b 169
(b 208
(k 0x7723c57e7a8ca429997a5abeca3a6685a7609d92d7ca34bc99ced065a9ab1304f50477419bf0d1373547b1bd32f1)
(b 173
(k 0x5165e9ea4292a737b25eaf894a14bf609fe5aa4a3b93a908d742cdf26e47630b5a3a46859e34b060a0d328596b33)
(k 0x1335fb04ad7896a990854354141a4a1ae649ab13858d55ab64506263054186a46129b1c8d5f5ac8448d6a5291ebc92933cd544899bc52f48d363c592df)))
(b 175
(b 188
(k 0x4ed5ec118c770afc867b3707f5792a6f992161c1abab2e766e70ccc156cf5a90a96a16132831fcc52acbd2949b5781fdb699214cb63d2c41a96d9)
(b 173
(k 0x59abe679a74542cc920485b842d646d9)
(k 0x42cdf20691a3299a76ae859cd4b5464cfa093b8589d90aab28c7b23dbee1099dcd4f819a66da6e4dcad265bf0d1336985159ea88f2ab324db23cdd465bf07)))
(b 167
(k 0x2ce9b85590ec164ca4db3851934cc70795f98e2fcc75154e6a95a2b4153172b66e22ebf949e4a32c5930b)
(b 173
(k 0x145305174a4b51dd4b27e57cc113cd14195a5894e2bf4b58c25253b1a9f2329cbd3656b2115f9e90e999234cdc2196c16c8a298264aced08ef6345d8f4bd775ec2a4fe3d8569064fb1982c9d7e530b)
(k 0x408db135142d62ed92b4e111749d8e9690a8ab4c4355a58a5a2c64208526e52bf85a2adf2744b65281a7248d47474d928e4d95691ca6428ab3cdb)))))
(b 104
(b 82
(k 0xff579b6952c4df34c5799685b24a7242aba8aa3a6e8b9376cacca52e44aa42879726c857a3c77294812e46ea8deb3f)
(b 90
(k 0x2744f1fd0b1fe96a427aa164eb042167f93a3b9b83584eae7aa8e99ac697077aae6e8590aad0b33e4f59ba8e47a5ed91213c9b24e95a819e27c8813046eab49d0b36ea8deb3f)
(k 0x304a72149d2b44f58c34d565999cc54fc3662a9092f968ad3047f8583cb04ad9f9ac215ea6ca66859fe5898258cf54dcd94ce52215574fd033e4f18b897c2d3755d153660e7b)))
(b 124
(b 90
(k 0x3bcf54caa4b72b423efb3d4ef6e877b1cf542cc94c942b3042b24ef45d3210afb3bd964a4ff42c8ba7efb13f37bbd076eabc8b9e285a0e7ca5218f213fd0b4fddeab)
(b 82
(k 0x995794f0b3c457a5478b24b309fa4eb3859e28f)
(k 0x672acaf1fc333c517254ad0ce5582f9fc950a78b9dd2722466a925c2314e648263a91e598ce4a8354e2ef3e5568b9ec7fa667893f32533858abbbc953e556bd)))
(b 204
(b 169
(b 90
(k 0x141abb64166ddab99e639e26996f5d13353354639f26e95b7b43c56859a14af2b69a4e84ca5cc72dc85324c5519ab3f)
(k 0x1ec2bdba639929499e14e996ac2c519aa62bc41ce7e548fe4397a2fd3f2525790b57534a6cccff4b835966dd3555adf))
(b 175
(k 0x17eef3252e599b6678eb412a2899b699aad17133559ba4399e5f93128c874cb7c505326d851d759298a2641d4d6f82ac269764d27294ad256874cd5f0b)
(k 0x106d959c2ca899e41e1696b7cdb34c9d0759399e5398ea2841e567951616abbbd33098a64ab6f9de35479284354f2c9859a6f1)))
(k 0x326ff4bd334b47fa5239a4a999ab273c43fd2ea3863c84d942cb90ab41a74a79f9dc7f853e9a9fc84f914f93bfd567d9ea0b735529aba9af51eaff49d216f8a9c85454bcd964c11ed97acfe1723))))))),
(b 174
(b 196
(b 194
(k 0xc73732cad029d02635598e4e8662199687294bb0cb7f9bea2a925da5a6387c9aeab32e426c9aa6b22a4caeeaf9feb9894cd4c765a6c3fc31d6394ac32137efebba8e31cbd384d918d2fb3abe8f)
(b 182
(k 0x559fe3b35cd531c4a90e6092e53ccb25cc7354c151d1e569ac20f715162a6aa52b18a6c858e5c9ec29f454ba161fe85dee6e94857b058e83)
(b 170
(k 0x5dd3141d2906a93ad931ea34d023db29b6ab0494b2c36549a68cb1e4c729e5253ccb3266b15)
(b 179
(k 0x574d93aab12a47855bfc9d254ad4198e5392cb51374b96a6394e438a3c151e5c9b26308f85af425d965393a5295a2c337515294bc366ee97d450311e7f9b25cd1d567b)
(k 0x7cca42ed478a90baf9aa978a6aed454b6525eb84c1)))))
(b 178
(b 200
(k 0x1a26386660a8ebbae635ce14b6a6830bb4f9066899619d1e630e15597e6095a6b93a176d79688f3058e7b)
(b 204
(k 0x4a5831778386612e19c1cadc1913454cba998283068a76c21fe68c1ce15983fe0eb33459663059d85c26a9827c85852e7caacad07faad2e56accb98394a7b)
(k 0x25d063dd7c2ee9a6dd4c4a4634d5b217247b649731cc13dd1d132d543)))
(b 214
(b 122
(k 0x129454bb3dcc1355072b42ee3a70a52839f71f0d790a6301)
(b 74
(k 0x8fb5d1504fc566e4a63eafa02bb35435d66859fe8aaad470d73563ebb9ee839fe8aabea7a8e8f3ec8fa168a9fecb)
(b 170
(k 0x59cb53132d4f2529097665cdd15)
(k 0x47c0433344fb53ccb57c2ce3e809963044ddb268abe80aeea3a6ca5199150e18a9fe6598289a5a9acdc8f3455f060cb4f531e3a659a2949b64b9c31f12da8a6265c050753))))
(b 226
(b 90
(b 192
(k 0x32c8f1e4bb146869ee51cf7558f75a8f66706d9ed5623e1aa99ee4096a09c5702b2e9ec4a84e4b59a5c204f74340ead1ae8aa8e7a854daf218688ab2deec1)
(k 0x4a4f54369a7da6a60a72859c34f23b474c4cb3fd1557c7fa62a3a5285a423fd962ad0732d825251d5dcdb38547204c14d62b37))
(b 66
(b 192
(k 0x950ab3398251a3caf264a71ec1e4d960a6c8a99e6b98e658ab2bcbf4a9213fc8136ca7304d959a5c48cd63d982ad)
(k 0x5d94f4d47d3c29d366ca8f234c4fb32cc14555f07b3f8cb45577204d93fcf74b87b569765a84d9327f1dc20f153fd564c9ea40a5c8709567ab4bb91855c54551aac1c84f7364ad2ed8337))
(k 0xf92bcdd1f32d151bc4b09bb56426b98ea7a16479968a890a5cbb2b63e6b0ab9b822a59cdcfeab32cd147c1ab2390a2a4e9b232ca32fcc78fa8ec14d94a33)))
(b 212
k0
(b 238
(b 200
(k 0x25ae131cd508f7098e6a85293d9656c2cfb)
(b 204
(b 187
(k 0xa9aeccb36c2acbba99325e986609971d041dddbe599970706b5d8a64199e6593a106cb1ad2e639830d)
(k 0xf51aa7fcc5215a44b5c29aa3a839a2639aa4764212f1d345695ddfeb31776ba0ec1a1ac10a6a5e1a90a52cb))
(k 0x1511515de9a98cb53932c4e42ae9a6097f2d3edb20816bd34f94d642858f94a4bf31cc18a9974f3fd5f26a85a827a89ac852d304ffa7a2a2d34548460cb57742ca2a42969ff311ee659b670c56a71f)))
(k 0x6b4046350c5de0e7ca268eb1e3186b18e467bcdd731239aa52609f663a727fa3a0c7233e51d908fb3dd1d48e2b4f)))))))
(b 124
(b 131
(b 181
(k 0x93bdcff4dce914586a2a7fa1e748b1d1527839e420deebb)
(k 0xc77fabc79264a12ec41d4e5d8951cca91e4a329d0f8a9ba4a537908952eca37fa7c41d4e10691c354b06127593075a62a4a4f79092341dfeab12a8aa4e8293a6e9feb5))
(b 151
(b 170
(b 204
(k 0x37ce6bf04c37d665da7cbd043aadaa252995953559ad42bd2a5051d4b4c34d566355132bcc355a1683)
(b 196
(k 0x364df0af9a9be898df94cb47c9365193528c7931d661071f5f85ad44af40ca34a52b41)
(k 0x57da52a63841a54af2eea72d48c5faf6b19869284ad14a3496a689bd41b29f5997e4a95631c9513cd91dd6a1b2b331cc32bc57a4a5f8ca89bd5073f)))
(k 0x2567e398f647a7cbf10ca92f4579029490e3d835b54a32a682ab24e4f8f65690ec313f7a849e52b31ae9f97e94abc2adaec3356821665fa04c33566e83))
(b 143
(k 0x122bf28cc726c9d2543e52293a1a1b2bf8593a7f84de16f7414ff40d8e1bea3254832d4f97aa6407b53a8b0744c7982a7e0836cbdd4521d0f48c7904aad5eea74a64226e83b651348d0f43616ab)
(b 147
(k 0x274c742c7a9fe4e8ba3396a244f53fcb557a1654b447b30ca304fc369e51a3a4158685aec0e951c2d2189a528e9fe28a91c85373fd2936e1a0afaec141d2af82b1d154a463b660eab)
(k 0x1153fcbb012e5d4c9a2f58e8811e4873460e7d8f67cafcc312d7ca2a8384cc950763a1e7f82760ec72fd21434f93fd56db)))))
(b 104
(b 208
(b 169
(k 0x23aa30a6a752557aba3691ad704ad05ee6281ce06af28c3a90251c4d760a386abc81264d948d2f2356653820deea361b7420d32318e63d91ed5454e1)
(k 0x1aa90bdce145414e4ec85ee82a8a3a5052752165b247c9d270a166ea2a1af5d3761a6ca3b19070aeca74560adb))
(b 178
(b 200
(k 0x1ba4ed7513324fb1766ab6d31454cb14e68a16152cf0f6a714768a5a10ed336ea29d5596a39827552d11ed571ccb542d9707)
(k 0x316870704e8dc972b60f5f63d9954cf50fb41db27092e689b7470d732d0b37626aea628a8d71ec2cd31454f607603a5c7f54aac2ad4e6795d7f8af4e96aabb2e0f37))
(b 220
(k 0x3d5371159ba0c8f48c65a2a6fa42730a79ba2a534d75749d4c50f454d57aa0ef7)
(b 214
(k 0x1150cb83931264ab32dee54cdd235dd473fd5f25a85835b14994b94e689971f)
(k 0x94a46a3bd51542c7b20d071ea749564d8f641a2b3718c1bb4d7b9920f756bd4db020d56e99dc1e3e3d65e067a0d0b2a46383aacbb10b3a60e2bcc9474997fa42cb384d53766f7b)))))
(b 149
(b 175
(k 0x1228f0af276029b9eab3334d332492aecd12d415f4d808d591a2a8396ac737c2cb4b2053b13c770b540a0f2380883a9aa4c050d9ba4ea3abeab)
(b 187
(k 0xd71252ef122edbe98a8ea7986bf21ac726d07384b5)
(b 193
(b 127
(k 0x1c69aab0c38084795259c05568e9334104dc8d4d80a1b4f0b380a1b25)
(k 0x2cb015db851d274c92ccc302eabca94893a275765f99a05557d34811e4bb5596a61b5ca293a28a4f2d5254c5566197e7a892aacbf4d54ed5))
(b 169
(k 0x474e135cb530ca75349543cd5132c718e6697e8781232d9fb1d233852943e4a619bebb1ae96a0a639c26aa1e8396a9d)
(k 0xafa68553554e618cf451e42a24ba696a8399a61a7415eab4fd3123e8a3c90f4b5074eb1c0df5f9290261a52bb)))))
(b 129
(b 131
(k 0x1077baac41880a0ca30869b55eab4bbfc730cd7fa2a12eff20ea5a471555a7443d054559a1e48726d56a72ec2acaf9babe539aa439d2879770b)
(b 143
(k 0x2745ca025194e6c9428f21c9b2a4ad1ec42ca9489ea4e9721f67b2a54e9926e2032d49d05a6a162b423cc627a442551ea710d90a767e09b4aa8b2142d072a646ab)
(b 123
(k 0x8726646ff34408396b65569d29cbb13741cd14b95a9194e5dc54fb)
(k 0x2650142cbb1019d90212f1d435352748f2069a8a825e3aa34ec9d20646af84de0acf12212259b3dfe6c89749c545b32d4e94f4d06fa45fe93c8c296df8f843a744f1fc7929e6e93c560eab3ed3f))))
(b 169
(b 84
(b 208
(k 0x21b1d1eb9314b53743754a539be5c9063d936509524e848c4c9d34d15354c74cafc375727c8f6419365fb0c7b8dd2d4c33e6266f837ce6a3274b531e3a5c503415c2bb)
(b 204
(k 0x2457edd30c25dbe6998e6a98699344b52625f9024a94a4ea2abb)
(k 0x12e0df35a8c97314a7366464d96a8a9531f157276625485d9528f06fe3e3e6acc6960df4896ab4d9d5347d8365d735fc0a34cd04d52c9865aa0e4dd8c2e5225384bafdbe5dd5e4701)))
(b 99
(b 194
(k 0x5784c0631cdbb4d474ff579c26997e639ab4f122679c26e95733c944fdf2c32640aaaf4a4916e8a34fd769694e67986839c26ab7c1aadd2c8949eedd578994da0eb5)
(b 204
(k 0x374475669127471264bb30d1500a69757b74f959a2a5d9c26aa0edf02caaf59b74e1809ee6b9aa83a2ab5)
(b 214
(k 0xdf06ea3a92d95519fa2af751ce14a50706ec7d774a56615eb554529354c3a691d5467f01)
(k 0xf74159c044f1b254a0abb93b2f51c24a5d809ee3898a4c96a5d9873f11d4bd6611e6bbdcd5294e19fa0e54d7d15))))
(b 89
(b 194
(k 0x176e137c7f9325d9c2bf0bb5799a4ea16d743cc3132d501952ea3599766192d30d0b3357edd)
(b 204
(k 0xad96a1e7f8babf264d5274a308d709fe4e9aebb010691b2cfd5128d7e5da526b84a5eebf534f938566dd)
(k 0xab89e98c05471ba27ac696cbc3765a5d9137c9468784199a81c05c33f090b751f7b8375672f7092f839fe7cd7c1babf35d4f455ee83a8e7092d3fcd50bfb2b75291228fa6294b5e034b)))
(k 0x89afe46949660ecb35193add41c375669191e4eb84246bf3991e70b5515))))
(b 109
(b 194
(b 151
(k 0x5d95ea0c053f44d0f40c9fc553914f6cc2c525354550da799a6fa1e85a0727)
(k 0x31aacdf2fc5d95648a2a9396ae126412b214ca4e09b3496647c8556d509fba50f6683556b0149d4f909493550f57c8785a4acb))
(k 0x4eb3c90a169ba4e5ab2cc337c80a0a47a1670a4e969b2d510154a6265a8e709f69fa2a86a16dd063c2da2629aa0c69d42c2b5aa4e9beb313767c555625d1522ab51839ba2acd1139ba4f0b4959707))
(b 175
(k 0xb37498419e975598a6896aaf5855135404faeaad5e6a97e63a4414130a8cb35597edf)
(k 0xd323d2349c4e82a5514eaada66a96a658418c63ba6eab3e4cb6798634c912cd8f0537c09d4366ed326e3cb7d5715)))))))))⟩,
⟨(b 86
(b 159
(b 162
(k 0xb1ca44a57e8ea433f2533344c5f9db3b0bf26ca7214b333dda4ec4b8ee4d93f635054383c7c2cf3b38c7f54c9b5acbf57f0e36cf12fd219f81dde24fe745fe6eafc1e6717)
(b 202
(b 180
(k 0x2b4a731c5f8c68538c3b5aa9785ddb6fd3b6529da2e9b1126a8a8d9d634ed6b4be52c1)
(b 174
(k 0x8197a26db2cd4147433ec2a794a2149b6f96660ca4182539bace76a4226d661373ca6d0652b541219b9e4c75994a67825cf3372e4a56f9b307)
(k 0x286eb83cdc9f3044de0f1147c25d6129936418e159a0e52bb52f)))
(b 210
(k 0x4dc948568ed8797ac676966fd4fd1f12f2f4ed38a0e6fc4517)
(b 218
(k 0x3ca0c5f8c14dd0677c34634bc0608aec6838f890b5493056afd07299b8568ed8724e5efd)
(k 0x14f88ca51d59ced0a7b6ef72f47c4ddaa8ba5283a5f0d05fa94ff88a1260cec12976a0e3e97a9e9da124982b32931cef11e3e8315abb9b21153cc1d13485830f256902369832941cddfb63)))))
(b 124
(b 178
(k 0x4bdb68314e64c24e10db56a0e538ceeb0eb84a1e709ae83b8cb308fc1e5e79a7e355071073caccf14f66eef)
(b 122
(k 0x769e6db107719d64cb24b32127590d77a2270b54d7)
(k 0xf14d9be709c64bced47d17444fd3ccdf38ca733129869e6307373cd4f3b50d7e83cb54f345d370db759da71c3426eef6a9c26bbf52fa9a220bf3cbc4e138e6683)))
(b 89
(b 164
(k 0x3550775b242373d7593f215354b5334f4b131d7edb2ccd314a84966213212b537748a6319062fc5320e66e1)
(b 162
(k 0x27f0542652212eb35cbf8ba26db45541242af96357e3e8d98e276ad3655f4cc0fd5b7735e6f07)
(k 0x22a796a9434ce0e7f9c66bbcc456261e41d4360e64bbcc7137649e684894a2f3112f82a670941d0d6d83cabe9aa0edb35450e0f1530c99c25faeb)))
(b 117
(k 0x20aef3f4e138d1120e6798e445c28ba52749a671a9c41cdf38cf226e6f9e68f9df0774b242b5c2ed)
(b 109
k0
(b 110
(k 0x13774b4c0d5759e3373c83ac1cff3bceb3c5d2c94440f36acdcf127cf271972639c2105afca5093841fe6e428ce369223c8eb0774a22db0319e4e199a8617edb7497aed)
(k 0x829e68fa5e0e25a76768eb3b5aa61b2426eeb3cced3a4e364876cdd1b414fd18d3b20c30d5a3fba5b709)))))))
(b 76
(b 124
(b 90
(k 0x1aaf347ced45d293bd1130c1e2a15fa0e759c2639de61d842fd226d9c64298f2d1053cd3b45d4288b5c21db6718e36c88bb8cbf749c28d)
(b 162
(k 0x41ced23e468c6778b69f0bc5329e31a1d171dc36d2179a0e3b91a1d9da2152141c913bc8d8faa47f)
(k 0x17edb414e138ce543517444fd3dc318ed5e9ef3d1aa719b6709ca78cac3853eb3111779e67bb7c1793e468a608529ca4c75496a568fe1c2712ccdf2357b4f)))
(b 159
(b 162
(k 0x90dbcd9064afc8d76a462672352ced27e0f1f03b9d93f17)
(k 0x1dea7c8c6a92341d3354cef52c94a0ea5a66838fa8615abd18c9327c8397bf491a1a9d890b6c79384d9a7a0e10b1f4cd0631d0738566ed45c3be9e99a8625677ddced4ed438988edddfb11))
(b 117
(k 0xf73bce935ce138c11f83ba5be6a9dec9153385aa7f98eed)
(b 110
(k 0xf3079a3e7753d2374b254b435112ee82a5e78a9e4a48313b3bba5e686a4688b6c67818ec2714f5b65e9066484ede6db385d2ed)
(k 0x1ae3e79b246da964f84fbce0e869c23de22979de106db20e70a527ba1adf31dfa106eb34ce13a5da3ccdf53cef1a677bb4e345d2f8a87eb7ce138cef4ac3b4db3acd741d264fba64681)))))
(b 66
(b 124
(b 226
(b 102
(k 0x10978ccd3b3ad43083afe3ee948c15a5fba5097583cbbdaa639bef7)
(k 0xa9242829ee999c697364ad11ca703ddbe75a9d7a8704bc84e21b4ad35c799da7b9fa795fa0e7188e8326e82a46759d24f5ee78877c8dda978f73ad2921ca3226127f))
(b 206
(k 0xf24b8fe41bb4bd44ce309bcf5bef71c23fa7a6f9ae568ee4394e0f29eb6c9928ce135c35edf1330d36e908784843a6c837b884a466b98e6da6d2141dd2eb)
(b 216
(k 0xfe95c5d2f47d093b5113f47e8d67492e4dd0cb4a1289a22748899fd3d25dda17ae57eccc17ee176a267e840afcd525cc7778e92b49721dd723)
(b 202
(k 0x47ced444f713f7ba56829e276c4d2f096b7dee76cf426c83729376f9aefd)
(k 0x13d719be7ebdc4ba3e9fa5e54ad64395b05364ed4444ddde53a0e8f89ba0f694fdd29ecac7797a799d24d871a6dee76d0c386c27b9da6d9ae719d61c6975fd671dc8747dd323)))))
(b 159
(b 174
(b 216
(k 0xad53af415a4791a4c6320d332d4252a75ea8649a1a97853b548131c24cb2b391876579fc2fe661b737364df2ccaf0ee4697)
(b 226
(k 0x25367364ad91c2448d3656a5249a131f434838b32b50937c77038c1ec2970973895a9b9191d4a50741890b1c4a5aa83b64ad49cdd43)
(k 0x1be932cd090b7d84ff9ba132320d1147c4396a6f9060df8398d2e0f2d543c812ccd941c8312984b7d3733)))
(b 162
(k 0x9da6ceb44d2b04b95b079b8b4a26972b5db1f13c2f6979ba9e3fc5c151c3a3f0775845e0f8744d330eb4b8fe89a6d3f9d849a27212fe9f23)
(k 0x17b3726e75c8c3c66649861e6e6cbae4709095cce0eb48a70a7a7a923868686a6f1320dde84a071114544e46246932a4242eb91a5e9e4d899abd3b41841e931313cd559899a9d2144e12ed)))
(b 89
(b 88
(k 0x3a57edf384db424d738c91a0a74bacff3249ba9e97a12779c2fd1238496689a7a75a867b9d2424ff444d94997aed)
(k 0x1b4d536ceb04da7edb36a6636cf27f9b288b1ce30876d827bf4e921d26b10ed5a8f73ace92fced4986cbad1138ce13a536851be3b8709b24713cdf38ce9499723acf3444ef384e33650ea7))
(b 117
(k 0x38b85263491aef34ce30af7f95a749c60f3073f4d9445dec90d341cd5778ad7090a63bb4d7)
(b 110
(k 0x4bb3c2b879215113b90634c8d41c215d2b1a4c632789ebb54348d634141e66e41d3b8fa9e79ba52edb0f213f3b9da8b91ae920a799d23a5d6794ba1288906c9)
(k 0x74c8ced9f9e697856a6c6c9c63ca76979bb241b4f16989b3fcd533cad3c4792c5921d81fe769b0ad749c27e9d66389e9306aa1536570edb610f64bc4df1454398e6c9aa46bac74b854f09))))))
(b 206
(b 90
(b 124
(k 0xeb05b749aa768ae889c29b12b749ee88c1c37dfe6d9ee2bdd6bf0df839ca6acb474a0e4da22d704f428c248a341c75345d09759da56a22354e37b8431fc245beff234611bead1073ad926bb8dd22b)
(b 159
(k 0x2abad0d47d0308ba5c4f83a12424fe9fba4ef2c63c89e999d6a9bb46394b11)
(k 0x11f3cd110af435d61d7097ba0e8fa2e47d093ac572a5d288b2417a97a149e409633cce938e124b95a86a22db057b25d6599d26985fa627943db615ad3445c2ed)))
(b 98
(k 0x222ed324e3334eb084b6c9ea945470992389dab327c4b9da8483bba49e4383551353bbe22e5)
(b 122
(k 0xe54445b424c1095b9622192eb84a1a3b0919822b239fc77a121d982305e67b816e22872a48d15c913dc2e77)
(b 162
(b 102
(b 58
(k 0x103094fc0516c6480a5704c265ca1fcae7721c4fcf32b88ab24ee3c82b438205d70945cfec1)
(k 0x4b8fcc1038b04851595c871823ba12408609e4852047e0b88f9cac1c8ca7102ed36c9f0c3719ca709ae6f9b6c10396c7f))
(k 0x23eed04f03c461b869a5c994fc79214566c9dc0fe467f30407))
(k 0x394ff03070e3faee9b75c243054e3f82bcdd111dc648ee888eb38cd56090d36f7)))))
(b 216
(b 98
k0
(b 56
(b 90
(k 0x1c2fd445091c6779e275952c9075b24fd3855a5a98e81129a5a2695aa63b51d3641b57f29445fa0f2bf86a2ee5)
(b 74
(k 0x40899bcd093b4c3355113c5829b0c1769e20796db05d27e9ee9f059c8cd674a127f2461e6c148ce552d333b5d27b9fa97)
(k 0xf360b067b836d8256ba6467ea229b08490c2374a227b9fa7696a6688e212c13b57a7f15a3693e1466d3a49f72874ab456bdced445023ac1988bb6cc338d3677ba4d508c0b2913faf5826b)))
(b 90
(b 124
(k 0x7ea228bd2c3b6ba7595a779b271d8d2b094badfa709da7f9b69fa5697a2e789e671d4c36e124b9c65690ee9)
(k 0x76acc0fe4b54b6d150ef6a9e275952c90e3384eb5696a639da8113384a1a325da5293e979de3be220c69701d77364ef0ed09435114bdfae5))
(b 74
(k 0x214a90ed426467b972749fc2f304911337e982779e295a362051191890c25d2a99e67ba1c95a2e7b9fa252ed3a5173de468da6697)
(b 78
(k 0x56bac7f3044d95a52bbce315a768ed3964600ead25c84a368760ba4394da1fcff444e33ccef3b502598519fc8d60af49f1da6487eab4ed27d1140a12f7)
(k 0x2049774a6c7b8471d6889fa7b8ed7a749360b6e9076bd60a1ca912c21248d82e93dd112a4ed4d8961d96a1827e9ee439da475e9fc9f))))))
(b 90
(b 164
(k 0xe513372a2a4095a7ba7f373cc10ac9728da4096b1f0bf3ca52708ff09)
(k 0x72b25faa58ae3b9029f9531f3dc3f63a949ef093cc1b6a93be0a599ca2536b60e127988abbd834246aa0e4858394b95fa252813547727def37))
(b 122
(k 0x3b46b3fc250d3dca92940967f84a1a8f9dcf3)
(k 0x1de791fcb5060cdd363b9da15a4f8ff374fd0935bdc2121341cee1b7094ad1f1dc7f1378da3e698fe9f35884b049f4fcf70261c6f75ad834a46b6092e3fcdd36e9)))))))),
(b 98
(b 184
(b 210
(b 168
(k 0x41cef31ccb44ca73e4d738c2a58e7c9ae58b6c12b07589f26b93a4d8a52558ee7)
(b 165
(k 0x6fc1c9d4bd1d1ca7c84aa5f4983a7f3705ab94a732e0e739769794a5fc3c09ea55498612ae532d2f47556c70bf909be4a84aab49f4d8ee9fa5e454734fd2f2a54ae1)
(k 0x20ea50bc9b46499053ac54b2f095a794a468ee5fa0e3953d14a4aa2e729ce3b9c6d32fc7192a3b97f07c1855b94731b4912b49d30cbf31d36f9)))
(b 173
(k 0x41cb104f5ab94d713d2fd7652962e130c1adbe97cac3869e14e58dddbe4fa5f1b)
(b 161
(k 0x192d33bd971de5895253cdc3253af312b2586e318f3a59dc5a93a5198e5398654a6c2c706979de63936a5)
(b 155
(k 0x1be9b1768e9b683be5294bca738c09ead4a94650829dcadf5f98ef512f296568e8eea78952954f4fd0f9d9beef)
(k 0x34cef3d4f323619e9db95ea18e9d394cb77c74949ea719ca1cb1d49ccb3cd31087b9531559973b069a95ca65a632b37dde7ca3707)))))
(b 104
k0
(b 180
(b 234
(b 190
(k 0x69a0ef93242eca7294ad70bd40b187d666e9aacea5a7ef1)
(b 169
(k 0x9b8ee8c9fee143cc7394759ca464df17e5dc94d74c5c26192551cc92fd8343c1b8da538966491631cbde34b)
(k 0x4ec252ab41cdf40cc936dfe8eb94fb52cf10ab359c224e70bc6969db8c0f34549cc7839c20879e5be63c1cf138cfb025aa58edb38696eb)))
(b 214
(k 0xfb04f6da8a619167d8ab649c6eb0db8a98e5d992718325f7478dbc43957e8998e619b6839c65d8a128ca731c13d126baedc22d4a2976a72a5e2f5)
(k 0x18f3b385293d51b3c41566fcedfe8ea3679a2697837d2b07325d63fce53cceb46dea60de337)))
(b 190
(k 0x4ab9cdf3ec7f98e6bbd5371f673996719ae2e6afac49d4dcbb28c9b2963b89e7da9de2c901dde2ab2851e7d82a66347bc4815896a0ab3192a3bbc53adb)
(b 198
(k 0x4de2a90a178322c85a32254e783a2e7d9b66b9c74b)
(k 0x26e7fd5cdb50d0757d5b4ec2ad673b9167ad8c39e163acf5899964aa8631cf550e0e7dd2c69a1622ae748487bad927194b6d8274eb87b244eb6cffa9c5d73))))))
(b 90
(b 174
(b 218
(b 188
(b 163
(k 0x33cb52dcbf324c34c426dca6593b5b192c1)
(k 0x4a9667cadf5b534c14c4df02542eb7d6d9ecea9660839d82b32dd8ee5193599820b59c97f935b4f9514e7484a7b05caff3cc10a9561c9d2ccc131dcb15))
(b 200
(k 0x36cafa52a6bc513204e50c75999631ccb4aa6272902e70a143dce2ccc1729466fc2c6b91eada6278839e3ab32b4a372bd44a5565b9466590273861aad82eb)
(b 192
(k 0x24289a167aca4eb31cc328d150f572a2a619ae6d82ad9e8d3243d546bf759fe6995d4a4c12d4bb30ddf1d09b659ea51835e42b363859bfd213052ae7)
(b 204
(b 161
(k 0x27495294bb30413b218e9fe85996b3)
(k 0xf90c3989a687982f13bd0b115779fe7c9ea31cf54a54b564ef485cb13115485ca7f9e27596e1674d3044865267982e52e87ab94cf34d461be4e9de79c54b3305871d))
(k 0x8ab7cdb42ce7)))))
(b 188
k0
(b 202
(b 242
(k 0x4a44bd092b65259894c45f60ffaca173783b9472a5e19f0f454c74a495839f6eb13790a9e8793184a5ef121e909e643e6ea79d618e22e7)
(k 0x2debbcbdca849e279c3c90a0e789d6af9e6c7177839e2619b6438b52ae1e394b326c336398c26f0759a3a879f6699e25d89729472acc4f2b4bbaf873aecc7254db3ecdf0669090ee50b752bae5e7b))
(b 204
(k 0xdf4560e0feff8982cdfee52ecf13dddd2107c9d677ca4f38a8779bf153ac6399660a628aa132183e0c30d291ecef5062a7383f11c39dfe7a9ca90982197297792e3b6b)
(k 0x5ac1cec70bf19bd529bb875ca4e74747bb5c7c39c7bb582ad826fa6a758f76b57e5283c9d83)))))
(b 184
(b 161
(k 0x10f060b1ccbaca1e70a6c953cc2ce6e519961829b274a32958e879ae619c307)
(k 0x5bb84cb09bc5d134d864c5d7e3252921d4533c36e26c7254e183883adccb38450afca92cdf6e5107559c694a1e639aef3))
(b 180
(b 202
(b 155
(k 0xacca66ed333c8b2dcc10c15096efb05fca5565695251bc433d2a5597eeb)
(b 167
(k 0x38c9530cd336d4b1c6859b6306e342d570f045d2db6c720e5fa5a699924a8b7254a32a6b22550722a94a0f83558e334cdb2dc55a1ec92562f37)
(k 0x1fe71bccb731c305378b867c84e334cc9514df83a1e2170f2ddf689b949b96e6398617eb78985bd2c954ddb616f451dc8b0cfa5b1c3268e08b3cd670737839f6eb)))
(b 169
(k 0x15c4b0fd7e3ba8c20ea345adcb32d44c48ba6a0ea920e1424f4fcdf709d73b)
(k 0xa0bacf120e7288ececb71bea59965f96e7198707758ab454e378cdcf93ec7f9c69dca4839e20c1a594adb2dc8b759f2c71ca1caab2a4b52ec952b49e78860df6b72eca9458e32ed3b37d82e1)))
(b 202
(k 0x54a54e7679666994522dbe6bc1ce30eb4e83ae0e4da06c734d527f9f65b966db09b38de2659ae21e9b2cdce6f97e1beb336e0ec1)
(k 0x3060e28dea5d96f3b3ec41d2a7198e8a96f2b22685a2a8c96e166ff3ad15464e72dc1770f6d9ce899ea5fb063e10b98b6c6b9565b976598df5fb062f53)))))
(b 82
(b 184
(b 165
(k 0x8ec2d071667c84fc35967297e839be619529521c0a54fb2c8d8592a4e89127c9d41daeaf0bb6597f0f14a579224e96a5fb841b69113d526190e5791612307528eec7)
(b 168
(k 0x9b063a55525a90e459920c75995f1742d0f2d536e72fc2957e5495e59936df)
(k 0x58abcc722e529be489c287c1c589c263b4c14a33639c287a6c1bf374a859c1c152474ab4c2cd2261a6dce5f9c613e4a9ceb12ec891bebf1a69b38dc2f9)))
(b 196
k0
(b 159
k0
(b 182
(b 163
(k 0x1b73f41d73047dbe5e3fa7c771925fa0e8aa5f3701c53eaf649c6619625b97e639b6c1)
(k 0x5f9c6f30db41e2a20f0f514c990a16968db42cbf41ce39bbc41079bb2d3f31e16282d731cf12fe421375db2cc73c4bf30e2aef))
(k 0x13b4dd6b42d5f1dcb522d4b152090a549ea936e964d875aa4db43cb73e5152549ca168ac1e6e1666fa6cc90bf57bacdb38d8317)))))
(b 202
(b 74
(b 168
(b 161
(b 99
(k 0x48411eb32c4b58d9d6fd2a4879d70721e2a5966bc446496631cf1539af15)
(k 0x31c232c936cd74dabcdf33cd32d4c331421f0747ac4324b12f8e2838ca9e93a638fa6f98aa70794d93a839621528aa6c8f3f58eb3))
(b 167
(k 0x47a54d738cdb2d49b304cb31c608afa1c954a47942d924496e21d096daac096c76d84aca47945d5964aa457cfd53e3683a6e94a1e718a9a1c8b31e6236ce34a507a2855b4e16a7)
(b 179
(k 0x43cdb2acc342d3140cbf0a99ba8a8c96ec92528594e5492a8e847aac872550929d15a2b7cd7)
(k 0xd73acb1254b316e6f81532157b25d6304ab424952cdb669c5c2dd926d85bcf5c6819522acbf6f9a71d29c32d4e7f9b62bdae8796efb))))
(b 174
(b 161
(b 117
(k 0x23657b5c0be794d91e4bb2cb120e90a5e93a22951374b890d4d2f60d1e888fec7)
(k 0x892741b4c74653644abcdf30cd72ecb10b16486be0d1f49d5e5da3ce509d2c69a6792e4f96a40888a42b523e97a22af65858bfdca95))
(b 167
(k 0x12b075352963c75a42989ca2c5bf3713a4d91e6f9ca53cbc26d4e558f204db7e3759c1a5f09)
(b 159
(k 0x4db1d0f2546f60c87bec21d565fa224dd669391e84888a5e84b6cd34aca425d7e4d86fcdd566391e2129bb3cd329d2a12b7731d834bd6707)
(k 0xc9a6c752924e9b90e5152a9498f073ec3ee5e8e9565f9be8ca6e11f2f56612af))))
(b 180
(b 167
(k 0x30414eab2c4c32ecba4593b0f2dcdb064aaccb4d9165a9765896e5f9e4539ca5b9b6e114e81a325a916548a96da5295)
(k 0xdb57b5ca72dc156d370a6e6fa1e4de2e09b70c2d452d5f6e5107559626d9c25b8187596fa0707156db4a836a6c275364ab24ab2fc8f0aba2a6e5fa63072dd5eeb))
(k 0x26cb3059d65362a4ab698b32a4951de0e136a72a5f6e51034f8729528f98e4722d4f3fd374a90e3b863a9ce537c9d35ce143d074dcaf3ed36e7))))
(b 174
(b 86
(b 99
(k 0x6dac4eb2852f26ca734cbb30cf343430d1e5f9766096e4dbc423d624ba6e50976e7)
(k 0xa726cb323c970899be97485ca789d656a1b370b153897b94e7509365fc3c5f95a699ce619361ce83b94f1454fb3cc8f53a1c24f0759860a6c9773a12789d6c7))
(k 0x4bce52b4a73c42be0e142ad0ccbf7292a29de22852f2551129dce1ce874dd153c4eb2bd4f1f678a530944537833ccb506c256126f9e647a5f0d))
(b 184
(k 0x5ba842a60e5fa268b95622e7b2a5360a7aca852943c877d8ee97b944bcf6439167f83da560e12a819ecdf3ecb54d8eee708b548f6439c6182871ed36f3)
(b 168
(k 0xaf9ec4355eaface8392a3d90754a2c9b10d4596a438ee3d879095759ce9734c4713c7b37c8b54cdc14e54ac4cb64976579425196e5598e6b8873c57e10e3c9c6cb2fcab35c78b1cdb30d36c1)
(b 161
k0
(b 224
k0
(b 182
(k 0xb70a925d0f9b98e3b90e47bc415e9584a9e479521529525cc52866e558eeeb)
(k 0x152af759e263936539ca8b0539c70b7da0e6f838d9651a6cab23de2c1059d660e09bc1c1dd609583a2c255929b2ec8934c772ade337))))))))
k0))))⟩⟩,
⟨⟨(b 109
(b 155
(b 196
(k 0xa5ace4a8791f0b254455212095b0344ce308f415378795260a2e7ea7a6f8fd43d0b4a525126ab4f50322612f1)
(b 206
(k 0x558a72547ca1093558e70f8590f59cab3a5211ce06ed45ce344cdf27a8f9da85a4a14a1271f22566819d412b5529912b50895e8a649b7e12f5)
(k 0x2066fa3c531fa529da749e28904b4798e37d1a3aa84299aa3f4ed0fc8f1ed1aaa9464bced164e963acc07f5994ca52e2409827b1ddda788f1063748a625966ed4bd1eab)))
(b 143
(b 167
(b 196
(k 0xa922c9321242a8422d3ab92ac39a943f64287a528a9b2639468f)
(k 0x4794a84c3c84a1e8aa32c90b9429925191255822ce6b9284ab2994a2ac4f94a5c954a115650a14f6071829ee7eae482ba4ed424ab14642b651f31))
(b 169
(k 0x8f116623aa848942c10f42d66168c9d2c913b2e50d3b94a7d8f63884367a8528d1e449422470b294a12f62adf)
(k 0x126749430f0d959a8a94a2a879d2fb49c23e165e9262130f44521465373edee3edd2df)))
(b 167
(k 0x93a853a47b24852dc7d225192ac26238c9d3a3e8a63ba7a5c91e92887b052142c931d49d55884a0b0f4850d4552adb0aa4690a11ac93f515518f23d80e6955e9ef090fd3dd2a8f2e64edf)
(k 0xf33d40f6f550956e349cfb039bde767da4edf049a16ed3cd31415273f61e59b1ca3))))
(b 95
(b 155
(b 174
(k 0x16763a9a0d271eabd059bd4ce931238ba527888d924b9254476524a9b640acdea8184ce13314148f58df73d262029ad56698c752331d1b7a93137d2585a4f2f)
(b 164
(k 0x41b6d0f49cf14a447d114752559bd406760aad062f8ee499d29299a448e613d2759c2c40d127c881bd436c2c8f50894c0cf94252a4ed291a52336d09252499062450278c2d5721)
(b 162
(k 0xab1c6a5a429d8a791f2185b052f11b8ba1282a2a9090f85a76db)
(b 184
(b 171
(k 0x24685da5432d25b8f6fb415271354a9ea9888bc147324dc641a426f83ac8c7345db65e839d3d2b415f73d)
(k 0xb75093f3d42c1673d92a1691818d4299d3c932f483989352cd3d255034844a8a649b7e76f549d05))
(b 178
(k 0x36d2540d3d3ec7da42859b6f923e24af947e7a9ba12aca4244a16f5)
(k 0x9da0c8b18c7b1cc52e1659a6691a064ab049309378a169da467f92346df2db0f65996a6f91e859f24492a12a6fccc7324d0b07750ad491027b6d668f8ee60a0e76f5))))))
(b 157
(b 171
(k 0x4f9ad6ea0a22c34b4d92e4f510955906399ea5c8509571748dd2db)
(b 167
(k 0xf536c7d0852de1eab1c4b9224df23686a1e829ea8488f49d17a59ee4950943e7ac9)
(k 0x1ee6b4ec9d0614fa84ad2d47d106ab33409388bed92276f53cd053a47b5b91e93c3c559b68787ba7c8328c4c5ee7499c1053e549273b6491e938fb36c1f6e958b24f52ce7aff)))
(b 153
(b 167
(k 0x25efd7da12953249f3dc7328ca91fa90a1e99a5a7da2e5ba1236cfd8a9fe3dcc97acc42b92a869ee458e65bc9cf9)
(b 171
(k 0x3ee229ba7e9f3cc5cb6d2313259bd4849e607393adc8f2cdef21)
(k 0x2167ecbcdb3fd1d2dc42cfb64ba4950b9858859cd2d4248f4861e938d528c59a54af3ec7daddfef7095b2a4a518492a4c90999aa2b312b4a31235ca2b0b6a966f5)))
(b 149
(b 167
(k 0x296d52166285a85212c53d4943a62a5096e4e91724c8f2e50958b244995242a0a27ab143c8543582216e94a50f84aac0e69f64a7a87a2e2c50f9395695047a4e368ba5a74a4ef9)
(k 0x10b455212dcc7474a484aaacc7598fa1e4734848364bfc389069088324d563e92a8a98f0f3e492a0a22aa131c95474ab4161e8b9f68584fa5a85c5d1d3ecf33d5f2e9))
(b 143
(b 169
(k 0x40cf10da81a7a09eed1941dd5232a14a3988ed7ca850b1220ce9dba53e28de27e93d28e16c9)
(k 0x2470312d4850320cfd5591549d034842ad8243d52989729e9468dc2c9d3ed92f13e5110c985a1e7d9429387cbed0310340a4a7d874a7c817cacc81902ab127819e285a8a7db2642ed))
k0)))))
(b 193
(b 74
(b 196
(k 0x123849be4a9faf915620cf940c5ae46999fa8f6b9ee8599267848aa4a12adaa42c712248308f85a4681aac9570bb4999564aa5614f50a3d37a988f7e864cdc9523cfd82a2e305eef1)
(b 216
(b 162
(k 0x1422b2e4384ed509aa7a848c7592639b6a92dc95042e46ed47d1b33a4c40d0b175c2649266192345dae172671fc836aa7c2470b35dda7a89f6a9be7892a4250b2adb68f)
(k 0x9f02549f24e2247c8df2e136c98a5a63bc44a88e98ef936cf52bdae6499e12991be50942d312261035348e16ab7086ba4493274f92c491a6263a8441aadaaed))
(b 96
(k 0x3844765ef110960a5e46d0942db68f9f2e90f18e9624cd3f07c9fb1dcea131b47dae678ab3652b31d3342daa10ba2c8d2b26285a131b47dc2ed)
(k 0x216e1849af3354cf5137989da7ebc4df13f4dd054f952849dae9))))
(b 88
(b 155
(b 164
(k 0x9d23c4a5f2848ea4ea16a110343e768491e3da54425b640e7641ac612659225f298849a048f1639492640c2616ab)
(k 0x47c2e12f9042d42b18a69daac9d6092a47ba4fb0a7a632384bd412af9918f6559065ea0b11))
(b 167
(k 0xed4c542d53244c5b61d4f96093a8aaac0daa1a78f62e916489261daab24ca9478e620adb3e53ad706bd3d824793a7d8c337df295)
(b 143
(k 0x11d50bd47a8992a4a1649027c832b24a14f956e93044c93a0ca9f2649d14d668791e13a84bd50323cfb50841c0cf946d56ed)
(k 0x92bfd5659bb53145460b7cc933c22f1385a3a578b331cc34c4af05ea55fe5798681c75dad7))))
(b 155
(b 164
(k 0x236f53c5132ac4ed6e40a669192b0308189a528d98298a1267be42470f40d254253152820d22c12249308334a05570b)
(k 0x10512a82c8d3f4ec9f46d17027e86fba7a765591263a17113c43047e918a6339263d91e26ef16da96e9098d3e222632384a3ef5))
(b 167
(k 0x23df2459724eb54ab0eac9254f52dc13ac99891e4a9057aa4e07347c9c4793b31769fad7093c3d3a5589d4fcfb4aa16db)
(b 147
(k 0x13b4151345cb752d1948c2268160a32f90db46e76a6a52f50b70e948e1e8aa233b2f5297aa3a7e9230b78795e9498f3b4c44a56f1d81a2609f3f652b73551947423a9f4a95663b0df2ed)
(k 0xb531d2b0f414ab3f50b04aa52b1962f75b9d27aa4a8a9b6df3ec5c9f21f2f52dc45df25b9b69f2c5d26495611981a1e5ac5481c94ab074a7d66364fd50542408d955be5dad5))))))
(b 88
(b 164
k0
(b 200
(b 167
(k 0x54c24c117afd27c2f9fa8da9e8ba1a5c9d2670c6459467e8a128cfd609265326242912639720c182c24e93f5563ecc14252a7b2121b6634c49582a1a518ab425822630524dfa8f)
(k 0x3ecce829ae8c84951f0527db69dba4fd1924f8bd2e4a13a49f6f98e9292a6b9c64150b4ed1b4c52323c29a663d91e82c246b8bd48d4d24e3a3da62368b3639aa116a3254932bd1e4ebf5c2f5))
(b 155
(b 184
(k 0x286624199a3b9ae5c92a82bd450e6a8b9f6958fb8286f24c8128e4612ab336e76f9)
(k 0x4fc5c23d377ac14ff3ec2c6db7ca0682891a5483415330b591a0aa1335ea7dc2414d6691891be55f849f68b8a127c93204b911b45df29523e9efd))
(b 127
k0
(b 167
(k 0x156f7415824e9fb3723c1ef317a88f8d9c64c52d4de0a4acfc27592324fd10b74b069e4ac5c858859d4852746d2ad37464fd6b9c624cd51d28d9aaa31f49d38cab6492a216a117a74aacf9255b709)
(b 157
(k 0x216e9559ee8e9eaf902762e84b6df2445ea2ccf57bb5c85324fb)
(k 0x17b0d2465c9fad53fc5995647bdc09d4fc5db664a32879ea849ee819f6679be10a9f2e4ab1ea8ea0ab1a764ecf58db248f6a9fee9)))))))
(b 167
(b 174
(k 0x1054747b4245353d2724e989ea8f)
(b 149
(k 0x11708f9fc14a93d4c345413f052950a4ea365b8f63562a70cc414a7382c9c09f94a15ae638fa215570b)
(k 0x46cb701551e86b5cb798bd48b384e349c47a2a93a0a7a93a4482c60a55cc509719f60756baa423d3ea322cad2ae16c9)))
(b 196
k0
(b 169
(b 155
(k 0x48d0b0a699827a0c7324e77094744763e6bc151b11e63a36498a614db7a668f304b3858f6fd)
(k 0x39cecc70ea868419545d1acbd205b64996e51a52d742c0ca9f2850a51842aa49d28ca110f42a36a7a066ba7dd2d5))
(k 0x4fb8545495154744dc23ca58793adb455ae0f260c2daa6396ef310f46c4c61e5596e6ac14c76d88db84b7475157da06e9)))))))),
(b 193
(b 95
(b 149
(b 115
(k 0x48d1142d0d40cff09539867499564ca12ed414f3105299264dced3cd0d399caf10ce23b233b6067581ba4c8f19e168283bbed23394409ca91c2d2ee9)
(k 0xca8b4f94a48adc7a8e54250f75a168896a829e6749c2af0d7489cab3078b5ceb489caab087b54e137d3e579661feed3c556bb))
(b 129
(k 0x4cbfd0f27d1142cf504bbb5fe81a16558ea7d832a849d7892ad509d2c5f67a89d2c5da08f4993ab17895ed732c27dea154d7117a28eab3454f14e956858f72ac871cd0b10b8e9f6788f2932bd62e5)
(b 159
(k 0x1630d45ce9355114c8d2558f2df1f6588f2af2750b32c15681255625c9fe7a93ab3)
(b 169
(k 0x4f994df13eb73ec97294f12549d3ac275f281a626f96ec32bcb31665a93ad7)
(k 0xb31767598674819646f73cceb6fadcf11023693e789962850f3e49d294ab12a36acdaa204af2449f2dca5274ab2cdaeed)))))
(b 88
(b 111
(k 0x2549b9d28482ac25d685a226f9fec9074ace0a789d6db3dc1ee9d6aa1671a1a6da1257a22e5)
(b 103
(k 0x88b9ce5205176babc3951173882b9ce56b9c6b32841ce78bd5aebb30c2267dacdd27a9c61730d7895e658424b241986af75a22c9)
(k 0xea9f2bce530c3296a16a36bd54211b749ee9f599d672b54e1059b8d3e4c875b949157942cb0ff749d67c976789c2729960eb8e9cad7324cb3fcf73855e95)))
(b 74
(b 103
(b 129
(k 0x28a76bece33ccf71377ba128ba4e39b948d9d28b9eef10c3879f648e125e9098b855b0d5938d31464fb3c5eeeb)
(b 125
(k 0x12a5cbe4a12ccf10873e56e59b8c892ace7)
(k 0x8dbd5093ec1f2e15d9c68b8f9444ed205f678849a3e95bb47ac453345cf173b5cf7076a54ab739425bb2c0875bcc4b93d5421c2f53fcf73c4b93ed765581e5f67ca7c8f20ce52e566d5)))
(b 115
(b 98
(k 0x1036a942739662ecc31b4f16bbb47d9ee74a1e042eb789fe6fb243fd034250b769d6a989fc24f13ec7da074574b6c16afb91aa67f9f278864c75ee216db2ac74b24a13de12e5)
(b 96
(k 0x1d6f73c449dee85b951b1e684b6c6ba12939aa959ee8d8af85815c74af43c6d619e2ed)
(k 0x1230db0cee5ea54a1224731023c4b732cd5509ce6191257861c8cf1444f33dce539d2a87019dda95444f9919e685ae6a98279be9f9d685a85ee8b)))
(b 111
(k 0x3dce911b499b6859aaed3c4205763c8ee999ee50ad48706db54b738e121ce954086da4d6610ee33b59691)
(b 113
(k 0x35c9f3aa2cb72d46d1da5b83b4eb233a5ae91284424f77596a739ea1da7a9ced73fd227091d39d7695)
(b 105
(k 0x10f04aacd22458f91d46522d76d5394cb084bad22709ca658329caf73accb384f13cd16b7)
(k 0x9132c893dc39cd73e4ff4887b9da913fcf96a9ea72accb922c262c97b92a598514f974acccb44522b70ca6b9ea7c9be6d9f6449e25b9c23b4e73c52abb))))))
(b 115
(b 159
(k 0x45e4664a66fb10c33646ed2f4e73c47da12e911e4592e579c64a90ef7)
(k 0x3dc6fc8d5f5054b4dc8b35cf13cc1ee953edd64b9568587ba5c9523de26fb251139c3696e7d9d66188ca8461c0cb36a9e22dcc310ce93c5ae6497aed))
(b 103
(b 129
(k 0xa29dafb38d2543c7b9ea74b949716e5cbc43c972218e65590620c8f1cd5e4b926eb)
(k 0x2bd19384f53ace505bbedd2759c25d9317a9724ab54e3232598a2accb7205112e49546ccb7d9c613eaf16341a36b7354f13acb525dead7))
(b 119
(k 0xf527cc337ca11ea309ae6f9c2788daa88e6186f720c7375a2c295ae7493e788849e2a520c9f709bebb04f3b5667599691)
(b 111
(k 0x1aaeb3c592598eb6da5d1142c32dd66d9e27692a739666ba4409370c2515769ee799e2bb)
(k 0x57bacbb13e73992619b4f13941cd5e70a067d9ea10f76aeceb3c5ae509ce72a543ed3e1ae6d59992729ea4594a384911eaa13ecf12cd76d504fb9ce33956627cb5579425292acb))))))))
(b 95
(b 200
(b 169
(k 0x10f36d15274af28cc90af4296ee513e4e96a11532ba49d244732d5765e86faed464a94ad52cc13afb6495ed713e849b66b9aa5ba36e1)
(k 0x115649be38427df715245b6e942c1624ec6c5dc2d274259212abb20a45ac4b5424a52adb6f14441632d7d9e26d8b12ccaf3c616e5))
(b 214
(b 169
(k 0x1f71f4dd0b070aed2624c35617533ee3e5e86ac2cd70b56ac3c8b91bb41f6bb6a9d68abcc24dae619b670a764183fa0d7a3550b30c9191c249d9ca6b8633fcd72dce59197b11)
(b 181
(k 0x3a4f10f158a529d9c255aa68ba46db44458a12759d259a4e78b9425ce6418d64586a95f233a4c607972ac4d5384b34997aed)
(b 173
(k 0xb16d848b25ae6596e6f9c25ec6d174cc122d774825d9257b5cdb769ca8bbfc46ce9a2a3e8b9e7150b5394dba29928a9965d9e66fc446195e7294265a2eeb)
(k 0x758b108b99956eb84a2e88b6cdf08337cf1649e68b9ca84a22126b310c63394733cc41c253344517059b55da8ba1e6fc8db6ff))))
(b 149
(b 121
(k 0x84bc4f538443e3639a16e92d511)
(k 0x57bfc166975b95ef511757bacab42c3fd566b9f67486575a1678a44758c688a362196a8592ea18ff50d1746d093cd1139879111729e6413846d3c5260778bc0d090793ba6e76c2dd2b1))
(b 169
(b 125
(k 0xa12d5032ecc905ca153e21af951b7caf254b3)
(k 0x124769223cb5c593ac95474f93c4a3284e13546f96e709f2789464aaec435f24f9da72898a128dbb50d245aeb342c4f9be5191d0df9ba164fc343ecdf27d0a85c45ca788bb164993ec9d1e5aac9))
(b 129
(k 0x1feed42c912ec9d21e7f9d27da3a8ab7ccb1fe85bc40590650aff456d2252ff3caa2117579465c9d2850e94b95eb11e616e5)
(k 0x4b4eb61bb4e52225895e11157a2aed6b966658515d6af72bec2ccab619ca6ba230b02153ef788a06789ca10ae52cc913ec812edfe3ca2a75a16df))))))
(b 164
k0
(b 88
(b 200
(b 169
(k 0x509324fa15ca4ab244ab841669f4e9725a9b64085d3949f10d4f9029d57b5cc316a2149d1ccb5424e15da1a5e92ad5)
(k 0x27cdb32c81a6625aaf354ab32c43d3ac922e0ae737ce10455770335ce313e6b9c6fb37d09648bb27ce12adb6e9027572c97d842e1a74a155e55b9411ea130cab6d85dc6ce31cd092f50b649caf1))
(b 184
(k 0x50a14ab15e7c9b67f9f64e9eae325420c9d3ed925a9aa4f92a659421fe5093e851f69d2555ee5)
(b 180
(k 0x4c93ae52ece12841955ecb354c32ac384ab5d95e75966db057bfd0b285ca1f68b88b91abdd66a976749e2246eb3a4db42cbb21556c9)
(b 188
(k 0x3ad5e5d9be6a9e2709d26da7cab0d7454bb3ee0a85a0642de2869b66f9fe2ac9d08b86a46af1ccbd75b242bce96496a4e966e5)
(b 204
(k 0x1f32305ea14af72c34f12ac7381ceb34fb5caf30dea5599622b4157d533c5134a50d48d930508c96a5da7dae6f96644dca85956f7)
(k 0x3ecf546c0bb81c74f9918eb284b32ac9d27cf92ee1a39c54dce75b24f932ce148c39d5e649867c9c22d5aaf52ae0a0e74e96672986f532def3f))))))
(b 169
(k 0x51b951d39d0f254db05dc3d3e4e9e2859c27d9ce4c96a10a8328c732544f2d55ed737c09fba51e9f24c7322c813849d5db544e94a13ae920d3e439c2354e145813d3ee928c8b20d253c4e14296ab7)
(b 159
(k 0x48d0d4450b22c7388738df664ac49d)
(b 167
(k 0x27e3685c64232bb8a8519cdc62ec8723c7324cbd8d85da8cb185b244f839a143a51e9f2ad76db)
(k 0x65a7c9d28627443e224588b58a3ac982a0685a326db9cb737ce10bb5b8215931538cb13842162adb465f68480855db6cb633a7c4f2c60ae922a5b82753e589165bc54cb22a87b8d92355b6f3))))))))⟩,
⟨(b 165
(b 204
(b 179
(b 103
(b 236
(k 0xab43e0c7b1fca902b25d563fa0c2304f9ec3ea5018c57830043b10d565a9dc54826259fa5a97c2556a56966528e6106ab1cca5548a92ccf647)
(k 0x9f20c13f812cdce55ada15eab324c32cc811844939cfdac8cf7c81ad04ab574fd3c4559924a9c68b4d14360e8b150a7639024f95f31))
(b 117
(k 0x13ecb234912fc5b55d35d3e0c69f5594a4897e790e6418c63d8f21065ab2dfe8aa5420d2a4b8f23f982c7)
(k 0x2a48d15a53afcc715219e4faa69a19eaf1e4a7659458aa5412d826596a514793fd3120515318954c5268684f9e4af25c8134c9533d52ab)))
(b 161
(k 0x834547d166579fad73fcf930c305525394a59859324a12bc57accf14fb2c1ed665794e50926c70c1419860c15da7cad29de2304d74b4f93c5fa95)
(b 167
(k 0x12acb13a8a9869095a53890a755698b6cbf05d7092a5f94e61b044b53a4a94e7fa4285a2ac9)
(b 155
(k 0xdb2d4954a49120413abb6daac274ba4999640a5257a7d0b0bb4197e9296a09f3898c4a49640a16832d556c1)
(k 0x12531d313ad0f0ab7f931494fd6ba1f29454f91928a8af205ae87855a049343d9614e9330d8f1309142e9a94956174330a55793a94992732ad3e27d870d)))))
(b 184
(b 155
(k 0x29cb527c39e823ba3e7ca4e952528fa4e97aac32ca99281ed3a332bd3e24d56a5)
(b 127
(k 0x10721c1dd3a931cc7b09539883b6d0649aa4fd04f6d90e3b9260756dc94e6a5)
(k 0x33c948254dba2a74cf83aac4aafcf512939d2a86a265f9f6838a2a7c6357b5c4954e5793e25e92d35074a92f8789529d6b2d47fbf54149652cb)))
(b 200
(b 174
(k 0x3047b1829f1fcad3d4af31c8705752b4d4c4c612abb31ca1418319ead71076d98298b1d668f106218b67390283896a5)
(b 124
(k 0x12aa92ac8f970ce4f8f651c4738436d565995c9f41c7c870712ac87318630c718f16a9aac7b41a568f)
(b 104
(k 0x1474b41768f4a94a7595e2e72913a96abdae09d5dd35c2db047dfdaef509d579560afa6b2cbba9ab9a2aab3868a56a6307)
(k 0x1073d4a50872582e8f84b47854b6c1727d7c1e3735496a7aa3e1074ab24a73d4bb31c2ed2a59b6d1e63))))
(b 196
(b 74
(k 0x25ca92cc950db4a9825995e7e97c157296092a16a5f2a54783c7c2adb657a0e12b07af841d92ab29c55abcbb385822d72928b073c5fa8f)
(k 0x15b5cca5052ab6b59ec56fd1078f91e0f15496a5f15341a3c56c1))
(b 192
(b 174
(k 0x7398cc708f3d85155f074a4fb31d7d630972ae8a252d72d5cf53)
(b 124
(k 0x13e4198c7baf8862992e39e2c2bee139f176b2d4a951d0d1075493e10663a3855a0ebe868cc156db5065273a165a98753)
(k 0x83a9c47032cc7c598c77839b67d9c35f3d4a09ceafa5a7a82ee5273956d76d8bb3d519708bbd0d7f62c2754531d7e0e9f)))
(b 208
(b 124
(k 0x38429d1e17ef52acc331ca72a9194a4f34513e41b2ebf87398d1e5a8ee61a740f6474fa16619523b956bb)
(k 0x92b6cf513a5a82e4b51957cf54798c13aab6d9ea13b0f4552931ca546447bd4c95d9dcad12a25a92aeceb27531455b625423d5e9d1e4eb384ad8c88995ed73adea9f))
(k 0x529ec1cd82a924c41d29af982a2cac89a32738ab4c5b67ad1d0d)))))))
(b 161
(b 137
(b 129
(k 0x27cf12b51528c0e2791dd3e2f95a5094d3c50f3f52a4bac4f5)
(k 0x708f25d9127e98a126b150a7c43ccb27542789127ea0ea73d41faff3ca327c9eab3070a46328b9f2619432cd173e60e7a84ec447332ca9879e212d65a7dfa95))
(b 179
(b 117
(b 127
(k 0x18341418de3fa74b1204af1cc1fd1f7ea2e48906972944aa86489ae98a2ea9)
(k 0x2a5fecb35c3d9ae31c6c1fdae5499e859fa61abc36bd45a9114dd175493e619fa45cf92c4c932d4733cc33fcf617797bf457e5ea3c7cf93fc27dae588f27fcdcc695))
(b 129
(b 115
(k 0x8aa328724ca94ac54a322998a95abc1c66ea6a3267c3c3e9e23998227e2a4995295)
(k 0x14e57b2cf130c811d47d214ff2b4d70953066e8da1e3198a6184cd1e4aa2e633147330d5e9d13e6290649952a3))
(k 0x19eb131cc5047a7cc757b5cc329c21ecf5498609d57b6ccf504f121e4e96a57b0e9a15e9d29d2d3fccf65a2a95)))
(b 109
(b 155
(k 0x48a85031336599e85c3c7d4f4c5)
(b 131
(k 0x2458e4495e81844c6463274c94acb464bc42865a4a93a638f33d063a39e27e8fd27e7a9996a51c959083db2487294932d65f0f)
(k 0x2745491e27a9d304a33151578b24cf295192848a94a3e84ec64f118660933549270f4ab1cb3)))
(b 193
(b 99
(b 74
(k 0xfd33c43cb54653abb0d74ea1eb499e7fabcc307ea32d7a6888a74db3c4c7ada2ab10a3c65ae659fe23f2d4752f4dcf932c9bbfc9ab1dfab3)
(k 0x445194eb5ce13e51536cc33c42992639b1c1829f9ba5e5796a7f))
(k 0xe113d5990260b2cc33d4db04c5fa973184ea0c7526491609423b94ac707aacccb3a9121c56250863174790b357b6c87444e11dc814e8af0531c4831fd2eb33d4bb24ca9284772958ed7))
(b 200
(b 81
(k 0x9536cf10f13ca2a4ab25113d4e122a9ba7a7898e85894ac50b255fa27afd7ab5c6599ea09867a860a544dd3e5691eb1275926380f35d57b5ccf275b70f)
(k 0x10f18259831acca37e9528f3152b27c1829f2a61e599fb37))
(k 0x3d47757cc327c274c63bb2460c5cfd09f2edae3b95e54a1e629860f25d93ed73fc2ed3e59b2c8b8aa9d3c59337))))))
(b 163
(b 123
(k 0x1c2b71425795af5254c315e4648328c83a552e3d9f67a843a74815687ac8ca12c4ab25526c9)
(b 179
(b 129
(k 0x1572725427e3e7e92a48e320fb313ec9d9eabc8fbd451e8a3c95a8fa464653199c3c57893204739191965a2a6088325513464b71553a1069f244a3274aca555337)
(k 0x21ec72dcc512261a1e26f5147d695351567a54cb01e66257a7d9e409227098e8998615f3144c91205b6ab))
(b 200
(b 129
(k 0x8492aab0764aabc5064a2ddea6da3e4a89d42c9330e1e30479274ad14c6324e6e71)
(k 0x7ebecc142c9512a5b98ef530c50887bd52a9895631b3c0e6b72354a0c15ba0c7b1fd423d5254a4a9205494a84a506549c4952048f1070929556db))
(k 0x32c8d254c3033a848f2959ef50af4de7e849f605f54abe2ec9))))
(b 167
(b 137
(b 129
(k 0x49a74106874eab4ff09d4a996a71e4439263b92e28a9d4aac4f509e839ea3ca2ea9)
(k 0x7ea9c7727d073d4c50a78a996849520c773054a4d8f373f51b27d5f45c876daacbf14e24aab50c9d09355a1254a2b0f6d9097aa06969371edfa95))
(b 149
(b 179
(k 0x4ab256255d34c143c710c95596253cc515)
(b 193
(k 0x275032242c54ad71625496ec90b9a6f456093a54abe2a4e25298aab2067995b2b30f4dd695253a4de2a9395295)
(k 0x559c48f1f489087aee128a93a81a549285d9c42ee1e929ea819769a0bb529c4b108587aaca704faed1e54a56520e6a54c5098b847aed31324c5455872f)))
(b 125
k0
(b 129
(k 0x54a648d1e4b110b5892a3fa5a09f3c9c48323c955d93b2f0bb5193abf09d5895212aa94c49d9b9ea569f7210f307)
(k 0xbf0797e8a523c7f2fd212a4c17a813f3755b052d0a35fa0692bd5c2bb31c27f037a95687a9d07)))))
(b 169
(k 0x146d329ca131c295f29bafc4752a638538cb095fd5448df29292351cbf84891a5309204a99b92597a241fd6a5796e46a1642d7e63a0ed727aa0a3a51a0e25ebb9282b50260afe171f)
(k 0xbb0afc2d112dd766388b93e38a559f2136c67922559826b96e63a167dc1cbf0b18c843d63194f9568584aac4ad284a914784a16a2840aa50b5892224ca51dc9f5daadb6d3)))))),
(b 122
(b 196
(b 124
(k 0xb30a6a85ae7c966839c42b2ecd508f6393a7f97641bbc1c52e438bea7)
(b 117
(k 0x2824ac1d1d2ece135cd51c412a977fbbc35686ad95685c840567b24c976aa0ea7)
(k 0xff41cd53bc559aa6d99241ced254db3bcc92169a8f0ab539a664a0e36d213bca71724798d67a680f9ec372d4831726723c41b3e6a9de2b172418f64798eb69d)))
(b 96
(b 192
(k 0x5383aa7a75dc20e17afaa61f10b4852da9aceada8ea5a668d9c27a9d68399c2556663a0e97063c2d2d77a0e8da66c1)
(k 0x18f2159d5351cc10d790a0e69890d9d4f4658e70bb5770cf31f06698a19fd07b3976908d34858725ebe0f190dbd675dde6a7c6cef))
(b 216
(b 124
(k 0x43b1cd52cd1b1928d89ba54c746e4299a227f05da0c879696a4ba167084395711254971fc7b63bbc0a6d53ace131cfe0e2d511c5f3d84ac44892842f17d0ea7)
(b 159
(k 0xef42d13474ad45c4393a5794e25c8321c7f63837c5c372b52b210d34eaa2166ff428da133353bd8e5aa16588872b4b119c7f90817a947f1c24a962872b54f11)
(b 117
(k 0x355022b88a94831a64999c4852a539c28da5c3e556519216b90a539c27f)
(k 0x156f9214eb33ca315690942c7121589c21114a97242a9c81324bb6abec0abc1c450e5295a1df11418be56d113f9370a743c44c93fcd3384eb2b47f052a9c5e238ff1b3d831eb7212e4ce9d))))
(b 86
(b 256
(b 204
(k 0x2c23f92a9d2c4485aa7f90a8392eb342c42dde53a425898ec110b539fe889de83a2e12aa725cad35c9d27a52b1e42e5)
(k 0x9556c2cebe0a54ed6cfb76c6c99d1c46e62609ca7f84ab94b35be43172b61af2129c7fa1a2e3bcd3a3a6711))
(k 0x4ea0eeb3fc60b0e1836f85cdcb78d39ba7aadafe25e3ea3ccc9b844cdc56dab5f51c09f83add9d4e162b33ecada8e9ba760e8f89bd7d67254f347cfb51da71b))
(k 0x305764bc2c34ef6ff9b89ba5cd323a7694e899fc83998ef2d4f92cc4aa667f47c9320e22284ed4ccb3023deea699c7ccf77)))))
(b 98
(b 96
(b 196
(k 0xf4c6ab2149b1b4792944aa42698861e9aab12b6bb043c851b2592a1c49521cc637887c84bb2d887c8486a7043a0495698e24d84e88643c851b539d743)
(b 190
(k 0x539761b41f29e3e121598da1c2a75d87cb11e65ea3dbc6396609583cbcf33b57751d6225e955da863899c5986bace5e7f)
(b 200
(k 0x2336f0e55994f5313aa9bad4307931ce5b78b12ecce19cc929d6f033e7566e5a9c2c2a69543cb31074a902c73d4ce53853c3c951fcbb5450b072accc64ab1edf21)
(k 0x10b4854b3d4eb0f55390b909d6969ff6f))))
(b 236
(b 76
(k 0x254e532c9d04ab2ddebb32450a0eb124e40a2297a3642d114bd9623eff46d3aab23697a0e7f9de638fe888c6b3)
(k 0x1aa7292a6f21c812745d8ff59916988e27297c44556538b1254ab658be12ab52ad3a12ec9254a75985c26eb332e162528ebfcf51767fc7d433ccebb182cd36ff50e4e8894d53))
(b 222
(b 196
(k 0x9b0b337843e5f212f96a41cd30bcce0a565966a727d0c630b32557f0ba36528b66689e2f9213ac278bf0f384409564a96672b1c17d2a5d89e33c6e5f73)
(b 76
(k 0x2ce22c705591da71b3d44b6d6978630be361ca75cbd6f61c485021c281698ff1b3bea74f0d351cab2ce3763)
(b 86
(b 184
(k 0x9523a8e1713c97897a9e1e8e852cc58ea2a3743)
(k 0x7f61d9d5cd6f50d6304ad8f060e56392a879d79d979e68fa2f210bb76a5ec3890acccb14e97a746e1665f11c9e157530beb345cfe2c49d2ad5b1b))
(k 0x121))))
(b 86
(b 226
(k 0x72c753147ceb3d4167670fa62a7a6e8f853becb32b4a526e8f1b)
(b 190
(k 0x1764a93a5983e98cbcb3a8e599f698a9f4309b5988e5895a3f9a753)
(k 0x4bd2d51412b8b5ece597a9e8fbd4072ca40f434c4ed59c4a96737ceade8fae7210d329e8e9083e1cb454b46b14e4f5365e1195391c2f53c6f19c7f13e8711)))
(k 0x10747cd329d4359ccb3ecf33acf553d1111194966b79298d890aad1ba192d46c9511b4a942759f298c84efa985591cf32927aa36839d61caed90c7ec667)))))
(b 90
(b 218
(b 96
(k 0x85b4c484b325cc109c7d8752cf30fe968c175aa242b0e2accb394385dec1859eb2f)
(b 86
(k 0x23eef59a625094a1da5c274b34d827aada6ad2ec254719089d15d360477fa662ba6c31c4a9692a6bc85565d95ac1)
(b 76
(k 0x72a67210b55dcd32b4c1bd8f54842d5feef306c71f3cc3955a90a661570b485832f)
(k 0xad4f5ca77a42989973719656c7cf30663d4073ad5a8592e31890c7d394b50b2ecff609333bcad4847f1fa2f4f))))
(b 226
(b 196
(k 0x41c964dddcbba436b055c84ad2ed827b)
(b 192
(k 0x1824b060c2c96ef34c9b0c1908ce1830b559fe508559e4e1569767b)
(k 0x20e90bb5470b383a3a7a9d64a56b395998582ae0e6099783030556b38e9ca65dae4202ac84ff3d5664ea5c72a16ad294bb56c63a168995a77a8e5db04f737)))
(b 86
(k 0xc62b82bb948f4bab633a2227aac4784866f5f60d2e5d8ce88acc34eb64db065dab40be9b274e13556631d0b4b54755976c1)
(b 242
(k 0x43c679792f889fe69a0f7725e8ca234f484063b39fe5e8ca428f)
(k 0x10747c1827fc594a5595a43cbc4f3cd1157d4702e509764591e11e7f05c4f578b325c4f23d56439366304a8a6633064e3f85633897b04630ad1119eee33)))))
(b 202
(b 74
(b 96
(b 117
(k 0x13a4b90a3fabc1be4295354b129c25f8b47e1693b84256428399e539763f9fe588b3e0d4770c6cc1aa646c1f1fd6719ddaa3a4e2ef1b14e5e5c5833b5534655b4be42c7)
(b 113
(k 0x8383e18f838cdbc255e6a799e6498e389be972a67f09583a43270b0a1672a338348527b78d714d1937cc7394ff2f)
(k 0x25443cf10f8fe5d996439c293a9c6725c9f1278ca9e8d9be2432f49d0e11940a849735ce563867c8507464c329d274aac429d0b638ba67a52709be3aa4225321534c31d52aab)))
(b 236
(k 0xcb45a9c10eb125ca6a119cbb2749f038abca729a4e619be4ea6c21ce2409be2393a338ee3f93eab10f4d88732cb51fc9741ca62d49d34ccb2ecce950c729829c7d2ea9a6e338fe7aa228d93eb3)
(b 196
(k 0x538ae5990e1213d9c25795d365d96b5f1ca5a84e95d3659cbd47)
(b 216
(k 0x54c531b511484f109b4465290e0c26cf643a42b784ea7cce888ff5b)
(k 0x25e45986464c922ccd25c908ca4093a2ba54df58936274973958b19672b164bad2a6a54df558279362fa169f62c973347f31c5714d667b)))))
(b 86
(b 109
(k 0x2b4fb26d3120431e4270acccb06aa6d0e559c2638ab355664852a87b045bc1263a325992e21f2f938fe8f)
(k 0xe269860a548f97a8e23ac49b0639c5824091e21d0f23ce16f890a5c4f1fceb2152aab13760d2e4a90a6990b3d4859ea851373f83e9390a0db214b88688b1d36b3))
(k 0x7f14e60942409ca2b863abd1f2f0d388a5e60a3283a4253d1e5dd1129c9b9423b860cdd4f4a99a8b02ccfe60c2eeeb1a4288a329b19e0c1b)))
k0))))⟩⟩⟩,
⟨⟨⟨(b 181
(b 162
(b 109
(k 0x45e073b53ced23d374ac4de7684a467691e959e51f26e0393e3f91e1ed234ee1243a56d909b8499a1127b22e7727c7f23e8f54a5733)
(b 123
(k 0x26485050a0c89609664d8fea928c8121c7b24ca5)
(k 0xc945d8246962408f26799a4794b3d2cc0ff33306129b9fe6c99e226c78f8c11ee2e9b13b8ba3e5190a6793b4dd1f3b4c959845d373b23cd93b55f07)))
(b 113
(b 90
(b 202
(k 0x3b4d91e48b4bd1108b7582fa2cda1fa4b2cc6928cf20a6fd0fc5f2cd1742afc888da3c9da4ba6c53e2213b8494c8f76aa675a2e7f)
(k 0x7da2cff1074ee1aa5a6e84bb49b01e67a4b4351f5f936fd04f9fc8b869fa4dd4d11))
(b 194
(k 0x1368b21ccd29ca91fc3f94e7ea3c53e1a4d94a479cc45a1293a22948485db71535294651e8398c5f9f62ff2144dda9781fd370929cbf75a0e136b329cbf0b390d3dfa53)
(k 0x8f4444d91e93bb4bf54c2fd16849fa1fb111099d952ed45d363ed1111e4d92e93bf50711e2e8de2ce0ec1a12ed3194b33)))
(b 109
(b 202
(b 108
k0
(b 66
(k 0x12309a2f8a936566ed4ad173c4143832fa461b28f25d6686bf4509824799a5996a558898b47b3acf140ced4ed3709)
(k 0xfb3b4fd05997daa66a221667b26c2a58e8f335da9584597cb30d593a6cab1dc36646949f689a3e1263)))
(k 0x11384bf4365213ed66af9263f50e8bd0d2b54c6311eb1a1a7eb0e93a224842caed59b650d22e924850d444b63f50e22729514ed5451149ceb40e1323))
(b 117
(b 102
(k 0x48d093ec2150670a86a9a4639825cc73354d8eed12e3684cdb253428c19b2a9a04936387b58d270634bc8d4324c8f54cf2fd)
(k 0xed1bc44d0a909f2818c9485da7f3f44286ca14797ea2e88a1a99a340de634b8dabf11fb194343426e8318d2e49bf52b3ecf28ba2206376a5ca524d8f07))
(k 0x10953cf2308ab29294b1059529363fa0e1aafd434ed55b3c4192e398c2958fe84982086bc50f4a57e769e55218c3687ea5d533c8c28350d2324d5642909094bfcf243a352b0799ec1d62c9)))))
(b 193
(b 170
(b 196
(b 99
(k 0x11e4d8e6a719c8b3fc7906b4dd2e17c571cd364594acf)
(b 113
(k 0x11eab3f4b523e12eff31c8bb694a47a0c730794b9164c96a39aae478f4a70974196652a32848e692956479a414e738187120d03464b34b96acd)
(k 0x4cb3c0f54e559066796a69966a29e4a504cad4ab678d26694213652c0d4e47820cc636a6c69334a741d66c7)))
(b 206
(k 0xceccc59e676f5fc12b33819f25994a41a4b3f1064aa1e9498f110af4b94e6384dabd668c819d6a4bb3c4ba9d114a9831f0af4953e0cf4ba0c7f2949355966106af2ccc766846b3c991cd6b37)
(k 0x13342484a673f5bd1f21a9fa662ce3e9480feab67d14af304b523e121364b9425994a45b3ca73241570726d9e64962609fe5344e6f63)))
(b 174
(b 226
(k 0x1834348395e29caf458de166974dc8d1f0cf4b96a7589b34c99284af44d8e60a0c83a4612e53c1c9b49e6e12991c1c94c9c2474553b661293)
(b 196
(k 0x29e5e3248f33cb52cd09476e693069b1e1a12f5f23cc65accc325d622c9b1bc9721c95538d633d6a5298e31cb50a5ada7ab7a06a72fd2723)
(b 216
(k 0x1b28f0714b94e15e8b25e665996a532526c92e4aa120a745b64672d440db29731e46630af6396a15e8f4ba2260a0c6c92e5996a758b9b4d8e3647b23d4e93)
(k 0x31c9350d1d26f330b14c46749a4699a3a609da6ca128fa3cf9))))
(b 180
(k 0x5a82ac9e5ab3cc7419d6589825399b6318c3b4fe9b9825a9b293ccc29ea766824c7f63d8d2729d5645824c9e3f94e4c8de579365310e4d92b275aa2f23)
(b 182
(k 0x116299526ac8d0745c9f3c44a69e14e78b24af2ce8673076abdfea998e789d67d81cd5eff3ecc722ceb306c683)
(b 184
(k 0x67038b354e5992a16667ced4f2c4fb29d274318cb59f218e930935393efb22c87a794a93c8c83)
(k 0x8f9d615359c7cc935d837fae67ca1e8323f433c4fb057b4e3e18f4f254e12bc41c9e067d854abc53b6493b1e0f332660c74cc95b7ced271664a88ca055e55d3ce181a3a89a1f23))))))
(b 175
(b 137
(b 111
(k 0x4a4126599491267a1eb521c4adda8ba5ce90ce2c8c2678ea348834c92ec7)
(b 117
(k 0xaf12b45d069738511424e93f49a8ea92a2e7ea1470a128b9ee16349c5336abe3e53dfab5)
(k 0x27693a058e36ad425d4654afce923c9f3242668b419fa0977d916833f592638855299e5a84594c6d45c45d164b96b274d83250a8327d1eaf)))
(b 129
(b 123
(k 0x22ca93ec9b2dd514e4ab28c44916a88c23c8106fd57956794b8419e49926d0b29)
(k 0xcd89a6d173f47f424e908d7d932252b33ec21b6341abd514e4e942857c4cf275cf49e966a8a72b1a4e1eeb1a0d2b2cce94265307))
(b 133
(k 0x98a068d2bc25cb340888a2e7ba056a54956424fb45c25652a5bdd0357a6c13b4dca54131ca52ac8f57a4e1d3333f4b54652b4f66307)
(k 0x12ec722c7f13d4197e23e8326ec6252bfa7a2efb02d5da8b9fac74d91a5fa0e0dad747c446927ba2e9b3a4fd0da7ea2e18d17334fd42afe26b3))))
(b 163
(b 129
(k 0x4cc2fcf253bdd2f2665399a55c250d16e57956839620f6e948d1349d0f2bd4f030a72bdfa89a2e7b88bb04a774a1afb)
(b 133
(k 0xaa8327c8b19431caf45bf44c9073dd093f56e458f224ef70f2fd40ce945d5e9b07f4593e7e87922ca94d8aa4694ea1094c752f7ea1a267314e5452be0e7ca123a4469d3073b606ab)
(b 173
(k 0x439d33111d1e429ef78bbf487948b16c88bb04a774a8426ca6849ee66a2e0fea10fca7a7891bf4e94250d20d1eaf)
(k 0x10d48c14d169ea0e31ccce92468ba1207727e8b1774a1a48c276434dbb4a14352945ca51234d93e47ba666a7))))
(b 184
(b 133
(k 0xd363d0d077c94e4c51d40dfa930b57da629394a55c8c14d0720e069894a152a12d4a57d9373321e276af31d274d91a43caf29d4f31e96049e1333a8ca60e1565349c671dca522da6f7)
(b 109
(k 0x599db1343d234645150f699372bcc789bdca7a867ea8a0a74f3f5314ed2d2952799a2f0314fa1831a2c9f99a2e39a467ba1a5a99afb)
(k 0x3ed2f284af41d394644d9ee66952a79fa133aca6caf41e0698849d6a7ea6ca50a6265494e5263d95252aada6c7)))
(k 0x3f54e49aa6a1a470310726c837e9f284b3c24df66395e1373d09b7dabc9f2ad2f2c59e5f889b2458d92232f145d4289a1afb14f789da919fa868fd93c0d4f2d)))))),
(b 149
(b 181
(b 111
(k 0x9bc1c107c1cdd5f82acea94ed4b53c8f083a3f0554b06a9a764ce2ea7b05230f991a2e82cfc1c3374fe0b09)
(k 0xa17c9bebb34c7d03acb5171f576d7264c92bd072627da2a9ba46839821f6d74795284ac448d2e4d94a609520c150aa4b12bca729576bf13f91a2683a2ec7))
(b 169
(b 121
(k 0x25415566c7284c327e5bbe529204df12d5494a2e902bf098c54f95097e10b15294bf6fb542054f54942918a992a5225a855d439cfd3ed7)
(b 171
(k 0xb727e61a74bf49467)
(k 0x4696e5790ad7294a129cd530c6f92e599424395e53a4a618ce3fafc2771d5fa9a4745d4558e4e902091a693ab32bcb727dae1533f37c9127d3319a5493e6f93c9d17e7f19daa99)))
(b 187
(b 121
(k 0x9f6abed3b4a53337cc30dfa597254c0509)
(k 0x17e97083a5dbeb130c9f0b18396e6193ea72461ab2f48c6f305f69ba129909d9faaef904eaa50a5c94e5ba821035ba148f19d8658a4a17e854c4d526dbf01))
(b 193
(k 0x51c4ea262e6c752d232ecdf87a9e6ac05170ba9633f45daa13f55dcd237093e60a1f0302c52ec56b9764e93224ab12447140cc935cbf29daafb)
(b 178
(b 121
(k 0x27e8a8eaa25bbecab31cd74b427e7e94abea3a6e27ea3a7e2ef909f98ee651d3f4f9830f)
(b 103
(k 0x13ef930ccd4cd4123cc12a44be1e2a4631ec27e5e9baaf3922e54a6260d460eab)
(b 202
(k 0x13f539ec97264cf31c2a35f51e0e87932a9)
(k 0x15f4dc80a3e8ba8e608f28794f6910f80abe4c55f839f68b91760a6f5709f305560ab97c1cf966abe14e8f4c4a9306827d809147c06af733055f47e4a27c25d3e53accc70a755b062f45))))
(k 0x1c33f43cd542437d6213b2f133978ce4eaccc12670955c1cbb13a5d93e60be4266c527d62678a2a7c8f43d76fb))))))
(b 169
(b 143
(b 121
(b 104
(k 0x4b4a751cfb1649b9eea6a5e99a26192557da46851151ce5f1b055549ee919f6194b9224f935ca140cc64091e09eb91dc8f294e73f)
(k 0x12318c63902278e65ba374113f54a969bccca702850a8f3bb0c07732a154a4794e649238a97edf))
(b 101
(k 0x22a8519c7f274ad0d95b89b27e7e5c95af70bf52972569528a9ae2b47b4fcb92a4a74fbecab8e6539be3f8ce6698e073a2a6ca92b67f23)
(k 0xcf04eae67ec32440c6b94e9223b8e6478fe5f94a6f946c52a4a7)))
(b 147
(b 173
(k 0x36ab42851aa6a4a42a16b3274a693eaea824ea6692906af04b4b8974fd3e4d95ab7)
(b 179
(k 0x27e6eaba8eb309f57842a171f4bd674943cd9)
(k 0xbb2fc2ed3f2949424aa0aee7e84a3e94a6eaf13f92868a7cc52ee828ca52b718290a9a919214f54d2753e9697b1fea6d268282a1e0ea9f2dc99929475dc9f3053b57e6631e1713)))
(b 153
(k 0x33c25c25d665394a56b450b839764c825e3e953eca91465d84bc7c9b4c952c18eafd0f27e3993e53883acd234fd2e17e92bec20d824b9f71d48d3248cfb3fd76b7)
(k 0x4fe3af904aa95764d9527ca0ec732429481919667d9924e952bf))))
(b 153
(b 179
(b 181
(k 0x15f8fa66b1aad2352c09f31ac5926282b69ac95dcd948c2b4d641b055737)
(b 175
(k 0xb716e6293eb3304a32c5193ec7933c8f12e5199e5293e699372fd66d116e25557455634044d95b091d4a523c18d0a3c8fe3695a30cdd662e28d3242b612b72a59eab)
(b 187
(k 0xa768afce128c26e972949f2b5a2628f6b103cacd922495a3b8da60902b489ba7c609e43b9824f8ad9ba15864dcc9515572b5234bd9e213454cd574bc56a66abcdd4eab)
(k 0x8d2c4a73145981ee12ab538f2a698a7d91e18cc51ec8f03dda5669b86384aad620fe5991e3d8c69baad9f1b))))
(b 175
(b 124
(k 0x4dd47132ec2bcab8ea6a918409473789afcfb2c44d9567b976b7)
(b 129
(k 0x2af014b48fa7c8ea3f5f0f74ba2a4d8c67d976628e684d2c12f1da59a323166559464095a6a8a38a96284a465f88eaad5337)
(k 0x26e97245667d84c4aa9748cb12b5324254911d2b66eb3224fb42adcbb)))
(k 0x6a9f65d957153dd03364455ab194b47bb046a885404ab4dca32c50f4262a6ca6690a26969ee85b242ee329685293e4dc8c5dc24974c4b330642b7)))
(b 155
(b 119
(k 0x1fe63a2ab322a539228d9fe83bed2d10a659fe908a568b3c9b93e7fa06bb)
(k 0x9bc15033ed153fc1fe97464cb4b4ad59a42819626a9422cc9d3fd31464d14fd2369a7cbb085a7df657d054f52d4052545c9d27cd53ee32558559530548cfb4560ea7))
(b 147
(b 129
(b 181
(k 0xa34b53d3651f4241fe996c8bb2b67e84bdc569b29f90a58a3efb02a582cb9bc1c226cb9692e4693658a42509f64ca1f17)
(k 0x25b174a51930c0974f9029d48d338a92251d234646d2c533404c352e42fb2ec80a6618291a6713574fb166629327da5a4bd05224b51f57d4720aa4a32ae8e7374853eff))
(b 124
(k 0x55c85174b50700c74f9bace26ff4550f4244de0e0919bc1c136ab9ba3e8bc4d665f962549961fe96a2f1330d3b505235dc2c13b4148d667c942859968b986fb)
(k 0x7dcfcff42c1ff5d42e6e8baed2f1fe4dc2366e7fc2c9559a2a2b5156198f071869089f5d92e13e91c85f6b7)))
(b 124
k0
(b 143
(b 129
(k 0x1154fd1b4b432e5a911cc15b238aa142ba75214a196a362469f8aaec5383da0acb5d95a8399e4289f274ad2649b33d1b29e2a254bf45642fb15a2eccb504c54882790b3751d1f4b5334f99aff)
(b 179
(k 0x226ff4544553ec32365b956cf4b4c7122a7)
(k 0x1f6b111281a2a2e46346df2968fe7faec9b1214c9968da2a2fd1591a9c1224ecfe4282a365da26176cf7fa1e9684867f234b4bb2b6065389d2ecad26ca7090a6ca7365327f97662c8df6b7)))
(k 0xb941e330546cff4850b4dd23))))))))⟩,
⟨(b 164
(b 117
(b 181
(b 202
(k 0xa67f0bc5f2942acda5198283085578fe3c922589c28f)
(k 0x79444909219398233a231f094aae4e3654948428e82af8fd4c2648d9495e15f7141d212fd0214f33cd4d92bc8351c3425ec6989b29b836a3c935594a88c6c1226d90a6e339c22be2219c9325db343))
(b 118
(k 0x12b8aa3240a668d8a58ec214957395358e5251a0c7324e3eff09541a568dbecf308314d27b1c1c256951fd063392e1066319e3f01)
(b 111
(k 0x102ff1fd1124ca7404266834294f0712986a2253bbc257418da6e799214b4854549d8094e58ca72747924b1b4860ee7)
(b 97
(k 0x255fe79a3224b2b524af83a62e721a2b7014ce3e8ca22f53e446e6283a3232a0223c9724d074ce3e7cbec2bd2a7da228694eef)
(k 0x20e3fa748fa5cb724c1cf01a9a2245521445079592986830a647d2ec8d1b4a320e9d0ef95a6279a6e0e7a9c063e0af40a0e2b86a5e821324f18441dea9d1fe7aa62949a647d2b4c5f686a166683)))))
(b 111
(b 137
(k 0x3e4d285a3c9929d0707f1ed4e9d4c414f2983a1e86b9457e42454ff43d079494e1b2f931483296169993a81)
(k 0x98a441e502368b26094e4e95ebb2640e590ca58e24d4e989220c14aca513384a724d762555e16b2912d5dabca740bbcb741c46c1fd3a5491f015da0e85823e4240a2b0141ce50a54ca3699c2d8ee7))
(b 123
(k 0x33902a9244a5254e52dcb13ecad2743c50b549ca4e922236f142d33205f6a7051c2dca0ad41c2c9131502af)
(b 99
(k 0x28dde7a94e9996ac71025a9f6999ce838ea5babc435ae739fe8aa1e27f013c4ff1015a9e31543e321e29d454b577840a44b520c5abbd0f7daec123194ea027ca2a7290608f99a45f620e1ed3)
(k 0x99a1ac11d4c52c428c8124c996b9225aa4a7c9debb31cb729cd30ef6395e5b9ae4887896e92b5c651f4a71dcfb1e2ef43d76a5)))))
(b 184
(b 111
(b 165
(k 0xc125532c72ccbb404e13544a9c2468ea4c97e408952cc81275aaa7)
(b 161
(k 0x993fd3741cc12750f484f340440da62ca423c89b93c7f599322069941d8e9510e3f8ee4ca024e8da4995aa7)
(k 0xb342d5e69a148b9667097622eb7385c6f929c21d8a858d38ba6a6a859b4d0b83bcd01)))
(b 99
(b 97
(k 0x172b31f6528ae43bcc771f659a86057589ed72638eee7059b14e6a79765398eef)
(k 0x2e4173013f94ae743cf91a67aa0e579fe728bb779f2809d41eb1f5998e819de39cf53ecad1fc4f43cef5783ee5ae73cc4f3bcc71dd7683))
(b 117
(k 0x394fe799f233c5ca924c3d47f2a4b94296260c2c056a526e7f24d4e358c65ba442633342d0339d0a409227786ca148d2bd8283)
(k 0x831dcb9122bf0d7799ea5c9226297eb739c4ce76718a7a94c5579de7396269b943d5ca48891778389ed011cc87274fb5c87a9fcef62848c0ce33d4bf122fb0eae521a7da16ef52a9cc1))))
(b 176
(b 169
(k 0x2a41dd524e9222971f7dafc8f1254e8af37d5211eb91de7e5aa3e2531f35d3d435f6952423184b9225a8cf1fa5a7e8d9728582bd2aef1638f8a65aa5d0b35cb94fe6eb3)
(k 0x6facc79204912bd03092a74d759a72e73e42adce6f966719e64543edbebf4fc9d0df3cae42449d73acce38ca9c5d9025c92a7d97e6f845d06798f6e33ece152d66b7))
(b 168
(b 124
(b 96
(k 0xf1559324e9467aaec4cd0655a16af46507252859ea6fa0e3d857a0e66a1a364a4e741d56b3)
(b 117
(k 0x2b0ed1721a0af42a5cab26411c2b8f9ae959da0c1634bc7c5d13d0b419be5588e8d9ec6b)
(k 0x106d7264a72ec473bc6b1dc2073b3ed5e4c9466387f9cd763c94e530b16f9ec21b3b41a5a31829c2d0e3587e12abb3da0eab)))
(b 169
(k 0x4dcff54d0343d0b3ec1ddf647a4a3a93a8596b1b09137d665194e5293a858ee7d91f0d10612aaf2a4a73194a1b8a53ec122b33daa49e16aa923cef33)
(b 119
(k 0x20e8129dbe5da073113771c544de2e37e0e8c937435074bacc46c633d94a4b853cb4eefb)
(k 0x42d154cd293c44ce6f0d10d46ee6b1bec34d52266d37da2a10a9bccd3b099ae562418f24b93cb55986fa16792cc9d05993cf662ccd4f07))))
(b 124
(k 0x276823aabcb11ea7d8f6539de9538d0b19c2dcf1719ca26f29355deab07f9f6832ad1740dca7c820d5f6325d0b19ddeb3)
(b 204
(k 0xdf2ac275760e6df254ab53bc4b3216ef252599a62ccd337c977f8af7794ee515212adf675665b9aa5290b041ade6272b7e763b82052e53b7c07929b7d2eb32549d3c58af5)
(k 0x4aaa44c5ea53956788ce1ecc52adcb2f49c71a327da0e4a853afc9934dca778a34cc7b23d477aae677))))))),
(b 129
(b 115
(b 98
(k 0x5317c8b10cf123c729e2671771ba0a799da3b4ce97871a5f053cd3b1d709395433b49e20a96a36e738ce548d0b8891c8aa5a279d685ae67ba4e0dfa2ba4e342d279182186e33ba4ed8da5663)
(b 100
(k 0x21d274149504f99bcd1f45d1b3b4d9029bde6e3da0a79a3ea59da1d71737d0b47e46e9)
(b 96
(k 0x1ce21c14f73acf34cd09364ed12a849b276a3663)
(k 0xf112397a6e93a1a849e6889ee2230b254eb19c7d93ca61d64ab0c671d50b37c4f244e62544cd2ae92452b49c8abdd0b31a1c13ae7828c66fa467b88718cf72bca3759ca8b))))
(b 103
(b 163
(b 125
(k 0x554ed1d22c8349c4b4c63f8872aa2eaf0fea28aa8ba4e73ae431890c24e9438feab)
(b 111
(k 0x21c8290e3f97a4b906791548da6673a3e93b8cf1)
(k 0x71add1928c83414fb2f420dc62c8f2af12d4e55e5e9063ca327d848bec792f45925c8fa12835bccc5bbc45e972919d2246b908e3b8ce2fade320feaf244832f5f717)))
(b 157
(k 0x16ef525c4bd3eae986e91cc5b956a18e69692f1d1055592e88b9cf110e7b92e388c727)
(k 0xa2bed194f9869c9227aba4484f5929174c49f25dd2d72ac25b315cbc4749fea892e1d2b32bcf1908909cdf6e51379ea2244d253c4c33983caad2e3d874926ab23c8725c732e5112f636e7)))
(b 97
(b 111
(k 0x12335423665749e6df4244bb8ccb3b4f1031a1c7f196123649709e31a1d96eb)
(k 0x42c0f33775a627aadc6523c32dd2769b66f92a0714b89e7f8e6e93b50b6a9eab33c4bd0e391a1207a8f195d64a996a3))
(b 91
(b 111
(k 0x7b851586858f31574b7cdb08d3fcf2a8a8a9c8ed858b26db944ce126fa72988b285885ba50d36d0972bac454e5435be888ea95a1e82a12246e5425d6e3)
(b 107
(k 0xb313d859be2c96ee53ccf530c41a4e829d238b8c42dc63887161a2aeb)
(k 0x1d6c31f67fa2a758493acff445ca65888a0c6371adc8123d0b0df7489633906b32f418c757192a8b9866fa1611c831fce548ce91337ba46634f91aaf)))
(b 100
(k 0x923ca527d97a550e971872954e937c37cf68d254f52dcf2b30aa859966c87a0e93e8ea551fdc67f92a4686b234130ae3d9e67694c75096869377ba0cf2ab)
(k 0x38bac1c45539d966b92a3aabcc31cc930eb71a8c8d))))))
(b 125
(b 103
(k 0x166e94c4f144cab3acf504fae4b750c813a5f21d2554b4853ad56e3)
(b 115
(k 0x18c4852a789ce87204242e93c4e74aa3ce31d66d9c66fa2c1db2781a62409116fa167c9ce71859b9cf3063a889e8290a22f5719e3671a16e93adb693)
(k 0x40b549538c6d1e48b3ac355f640ad446c9548acc37d0a4881550a65719d6b711e7b9d2769d646abc3acb53b9ae489da738f24a916a303cb7e2a6da161ee49994b3205c6ab)))
(b 117
(b 100
(b 164
(k 0x1f6551e447cda46c85273fccb42c4de1674b54e1)
(k 0x4cdeb3727c46c95739ea1cf3747dc25b9ab051ea7192af71337a9cef30b1354b79192a79836a5a4ea2a85c5cb3c7d3e3f89e04ccf6b72ab7ce13944a8739547f4f96ed712148a6627dc67ab6e6ee9))
(b 104
(k 0x3a41fdd22e8fa7c856cb2e4f5254415ce74a16d7234db090a3f1b415d285b54415ce8da740f2e7829ca7a9da2ae3fcdd1f7b9e6b5)
(b 118
(k 0x39c8892a769ee83384e31bc733d49d1026d90339cf50dc7f13d2a93)
(k 0x2ac8f0749ccab415256da4d0b0e90e93f9624f23c8318c2b1cc952bdb67a9da6596e85a44a312a126e509ee93cdb6659da7a9465ba143e52a236e70e94a9da319cdae7190a9d))))
(b 113
(b 147
(k 0xab73c851104fad52d73a74f73948b214419ee74bfc9696a4284fa14911e66245bd420d3e278e64784fa14ff244e946e3a13e9d73a4ee3)
(b 131
(k 0x4f9f423e164f9163cb950f254ab2240ab828c69f4ea162247f40cab4896245b9c48a325b8e21164f9f47181827d0a657288727d56e3)
(k 0x73065719f68520c892d48d1ee759c68b09298906910fb48a16729be2aee94796adb1fc9d)))
(b 115
(b 149
(b 97
(k 0x24c879192ee949c8f434f34442adc64a9d309)
(k 0x2068891e2e85a4ca510eab0fb104653cd2655b7c8f099c0dd24c5e285899bcce96f9c673a244b84bba4e78b84ac456a262f925e1624252ba50d49d1146cff3e5be0b988b94f33a55681))
(k 0x1568139c9140d1b43ced3a4eb3544ddee7d9112050b7292125c4b9f689394e328c915bb7c95))
(k 0x84b949175902799e2db2249d041512819ae4aa453e0912d50b449c6e7394eb40d5652b2c2948e4f844a1c9f1f43e48e519567493ed74892e0a571a14970fb42a24eb0c639a45beb7))))))⟩⟩,
⟨⟨(b 127
(b 124
(k 0x36d233752f2d4a332c106911dc7b55997073f426e9941936f7)
(b 99
(k 0x52b4cdb30c5196a73355071ee839f25d8de618ce689aa9d0634d9063d8de7ba0e6aacc106ab238ee5a8db164ce19cf903bb4cceab2d60e52aa412cee398fe0eea926d6a3790e3d9fa52976cb)
(b 109
(k 0x489765590e4e932b90963d8ee8599aa941ccb09a558f68c9327e9669b17a09d838ba6da52ab42cf6919ee1ec99244e6a5)
(k 0x48c9d264284f6295324daa51541c20e915495e6193a7e854a948d274c33f5155d94d3fd4f1aa9195325454fd4c820e8e83a74a508352936b31c2839364193a3b932a955b6ccb))))
(b 109
(b 155
(k 0x6307b4f9227da4a5797e3ab749196685a0694aad1507397abe1cca3919523d881da5152967622a9d16a952aca316652a069a27cfd94aec598a526cab284b3b28fd8a8ab5350f81882aac8d37652cb)
(b 143
(k 0x953747149cfd29418d824e92a52966ab038d95292cd6a5494acb166949f66584156660aae0e7b)
(k 0xf6b3274c3304872042ae0e61a52bf3eca3094aadee4380f6ab82cdd294ad2542e0e579f62aca90c69f1bc7326c8749ccd19aa51ed0b87b2c50546808bf32e52a3a2a8195e129a6afd1532df6dd)))
(b 118
(b 131
(k 0x26eb33048119e7f902af1dd0f404e115e9088ac845760287d44af678e68193a10631da44f3f41712c531dd7695)
(b 111
(k 0x795146b4a4d7489bec13841ee83acdae8a9be0ea579664de2b0767a5241c41c6313d06182918b4ee43a45aa9507f5995290831a6cbd304a90bd11d668321d2220ed547d1d43cf93853adb)
(b 121
(k 0xa38e92aae95e7f8fad7274d33ec8d2041129f46922508ee418834e94d4b5294749d1dd2ae1)
(k 0x46acc953e4d3274c304ad14a33d5ae699025093a1234fa447736ca36ab143992a6d84f902b3255aa6f9a699))))
(b 136
(b 110
(k 0x34e0e6d95e94aac4ab7427e0e80a16a794acb13e528e64d841ab52ae1)
(b 108
(k 0x4ab4dee6b09d7099694a0e7ba0c34ce1204fb2fcdf5d9ba599b673)
(b 112
(k 0xa7a04c912c3327c9b040a56764f966619f67b99283)
(b 104
(k 0x559ac7711d3c865bdd767d982949c28326c15f074e9ee196f75da52489f61074a85cf54dd295998c4dd2a4d883cdd66708ee73)
(k 0x20e0e7b98aab2ec732cc12a5991dae649965f90e3b986608c14ec77048e0c8e6098d569b)))))
(b 181
(k 0x244c1060aadaa0ab6cb54f543cd335eca65bdc5d9fa0dabb2accb4fa3ee11667c84ddbec12cc9f1b5566799707)
(b 199
(b 121
(k 0x6b9a661a549f4bc53e4660ca4195ba6b9826484fdee8ad3cfd4a494b7d2b1d0a980a1e94b6c4a6ee80a469dabee1)
(b 151
(k 0x2bc811232bd1d4aa5254a4437cc32adeec1)
(b 155
k0
(k 0xb33242e5aa9d3e4db2b4c133c23ab36798210757acc1aa8354a54b91dcd721c41d2a6a90e57a528104708783cdd4f6a9b657b05228a8515ee80b54d336c57da69ba2a6b89bb4cd543ea26dc1d3aab))))
(b 208
(b 97
(k 0x1ea7c9a71d33c9d36c26db67d8f78eb5c515ea9b9b280b544f836d3483474a928d3b5d9aae11c2a08ee8e88ed94d528c813dcfb40c5995f414a98612f5998cf726ca91ec2555e709aa619cd3edd)
(b 108
(k 0xab6d9a66a9c29d3740eefb36d1d199ee2791d13cf541902196f728cd3204db04aa7e9a9d94640b84e6bb)
(b 86
(k 0xd532cab3747093e7ca2a9299613f4d4ecab8e986bb11d6a9ba65a4a0b3a3a7dc29d)
(k 0x2ec832b4cd26cdd0c12b6474f041a7596629ea156ad2a4733349d1ee70a3a474cb146e139a7d760fb3853ebb504a337cab30dbb69))))
(b 217
(b 82
(k 0x166d52e4a5314a330ccb1aa6d9969d125659ae275b6bb)
(k 0x3553256acccf1a6919fe6da2aab32c156db5f996bb09d6d9f65195613b41534fb7c88a99e6c9beab83855a45012b4b94a4f56a836d32659570141dfe61))
(k 0x1fe6aa64365375995edd13e65986409926da7435dfe2a4a56a93a708af3ed054a4a3524d56ea447da4a6b9965494612aa56f986057b752af73e4a335cdb129aea9e91b853ebb))))))))),
(b 103
(b 159
(b 184
(k 0x43abc6727c21d5e49a1e52aacf521e4f8ee9b9eab5)
(b 170
(k 0xef93abc968c6459de83294f11dc670774990e8795e4aaac21d5e87a2a7a92e3d4873b9deb5)
(k 0x24e22a79464e943dfe77a5aed3ed173c4f509f45cbf2ccab418f55ea470d076cfd065aa46748ee484e349d5709)))
(b 169
(k 0x12e6520c7743c8911f598ee9b9da4aa3684b84c30898792a8ca1264bc41128b2cd069da9e4752240a6625a77619e2bf)
(b 164
(k 0xe955c1c8a996839d2ef1e4af3ec2cd5615f2d25dde7d96aff25690a4e49a0e96a6e7490743cfb4c636849fef11098ca7296a2613e55c6e0e21e8ca24b37f9dee1)
(b 129
(k 0x2430774aac20b1b83996e728c20ee345596969d28784baadfeef3ec4a896a1c95559d2f1)
(k 0x43c1d2b33fdc278a1a1cf0588a7c8b15e0ab739fe98c14af3ecf33c443c7a968b34ba329da62429dee94f8619c2ab0c32cd56e73dc28b2d559d2ef3ed2b07)))))
(b 159
(b 91
(b 169
(k 0x3dd5e832d45ac44f1)
(b 175
(k 0x48d2b51d3b4cd372469b9730d4a4e93ec519269a97a5282ad2687959f64f9452bd374ad293ee67110fbbaaa639a671710626a935594a4a62e749f709)
(k 0x1115ca5276a12f940cf11664ca8a4a8b52ae52f71f688a52869468aa26839e2748435bea111143972ab3a4fb107445be5aa4a55abdeee3)))
(b 157
(k 0x23cb513e41a8cbd29497284b93a424e22848ee20ee949d2eab)
(k 0x43d2ef73bd03445090939855e529723dcb33b517294bd3a421ef73a4daab4ba120da9910e1f3292ccef36a8c9f1294088724c8336aad6aff0a39b93e97a4674a128881de1277a8d6af5)))
(b 111
(b 121
(b 149
(k 0x3b4ff3cc10ae13a48d20d661d30b4450d45d0525502f93c41027b428fe418769b47f3cce93c52709)
(k 0x5993e49be487840a7ca520c20d6677a1261a54b57c87fa05152d43b8f641c2424c2540c2dc2ed38cf1))
(b 91
(k 0x70a12788ae59c2c385db150ca40a12126e13cdb68a9e24fbfc0e149a52f941e127495e3fd924f8385264fbe4e940a2ae3)
(k 0x3b5266d38c748ef4549b8c2b34c4cb21dfe6d84560e65b24db7192a97242849093b5f298a16739de0d674c1c3fd2141d11359d2f92e5027892a12171b250b39d113fd9691)))
(b 107
(b 169
(k 0x87c2cbb47443dde8b2442471f425da1df0b4f50982a3ae110fa2a9a8a97e8484ba7c8159bfc4f92639823d7683868b382a228481dd86bb21449a7c4a97e5c8ca44a441cdda40a6e84ad646f9)
(b 175
(k 0xf30918665b828977490e999069f3dd09057dd66a878919dc8f27c8b3dcb62d612ed0979b9c65791622dde769cec9)
(k 0x32c1d29f5d90a85be4df384415de8a90a06d6fa2ce985c1c236969d2bb7ca0e70846d0f36be4af1e40daef164b35d92e428f2e11f4e785bb4c9010f2382be4834f992e3)))
(b 131
(k 0x859fe79214a5244a108f64922216ef3dced4592aaf044b8cb33b4934f932b5)
(b 123
(k 0xf210b251b5ea6f9fe971daa12448b0fb45abcbb0733c83bcea789cc79444f55d878bb4f5429be1fe813ecf14c465488ed3ecdf3d4f11f67a9e28abdc245de789cd16a5)
(k 0x90a84425ea8a8ed4f9debb131255f2778ca449ea1268d08142a1eed45d3e5a842bb5095092e08547bb4f527d5e0f946a2a859ff0508d7a9767fbb51742566e1)))))))⟩,
⟨(b 200
(b 174
(b 74
(b 117
(k 0x46c1fe5a90a16d72c4b929cd503fcb49d1590a2ed4ee11763fa668ea429893ac7)
(k 0x31e666182561e8b58a42558a74f5762429532ca14c47110bb0ac43f6f18e5393a41956237614a9fc4e9766b99e658872556267))
(k 0xa731c1301d5330429c8b62ede284a561cbb1fcc11825385d824c163acc867b19c070dacfe63a1e45e2d7321c96a98ce8304aac43e21976c3838accb1338a70f24092ab34c4fe93))
(b 124
(k 0x29d2a5993e4582e2990e55843d5e55a538b60d7321d064b54c31d4e4f93a274b13856601720c86c714d567b03250f3d538d731d73578c5a1d5346d735596215683abce11338fa0698a26c73556663)
(b 104
(b 179
(b 76
(k 0x254e92e4ab2a4588e24492a488b12456663)
(k 0x4ac5b71a669098c931cc8b067b1673879de79a3e95887dbcab2e51b4ace122cc75710f589d262d733a4e64891654843aacb31b4cf1cc98a1eb122cc61f))
(k 0x2c4871e4952752d174a920c8b09d6492a709ae59bd4578e2539165485d3c495454b11d2b7b16b9b5cc675906db))
(b 94
(k 0x29495274eb354af2c4186a7284a387a3e70912f5087b0d2a5cc1c1c5624e946548af41a561d68798c73504830c658bc52ac9)
(b 74
(b 149
(k 0x2ab1d1d289a37314545798e4a874b1c955dc3c51e0e6aa2a2ed8f2b063aae92648b12aca798a7e04353aacbb87a0773)
(k 0x31ccf3358730c31d564a9de3f986a719c9884ab1cd72761e8f8e135d66f513a04aae9f8fe958b0bcd313d4274bbb0a2ab494d42c679e9c70f2372bc391b29cf533c854b4ab2eee6c9))
(k 0x6daacf13d50b2c439896a7))))))
(b 208
(b 165
(k 0x1975d4fa16649871915e559aa7c9e28ab6ca0a324ea5a070a46831f1aa6b93b193c716c1)
(k 0x42d8b4b41de1642ebe61916f50258c78b8ca5a51b04ab098c6e827aa5a031c7f3260a54e987abe9586ae2c9d4ccc32666199ac78c830e1e8fbd42beebc59aa859c3192ae7aa7))
(b 88
k0
(b 192
(b 179
(k 0x55b04fd0156838b3d864ccd8b2acd73850b156c31667e986c731d7c47095a0966609fa41a5674a6663916053a5562c935c36d2a74aac2bdfa7a9d28dacc2cdfa99aae60b1cc777)
(b 165
(k 0x51e5a9f29d5f0afb25ab4142c1ae3daae5abca161664ab54ab43ca332e82c10a2ddd6b31a8e0e133a0c4716c8b24c1ae974a9c26398ea6fd)
(k 0x60d047a98261966559b6633f44c5194559618f19708b3464974c557364ab6a89adad4154e1e0c7a0a84b32acfd909d608ba0d5ca0a167ad7cafbf485956298e661b067aa7)))
(b 212
(b 179
(k 0xd941e0c304a714e9f5cdb23b916599fa7b1623b9fa931ae6194ebb84bb5d6619eb95dd0f58889a42e955caf2e5562636f4cd8e0748f5ae63abca70c34aa32988ca48ac5b263)
(k 0x58b6435d826d956879ea98b3a6310f3cd6b4c4e63251927cf33d9fa464d90f16c9969ec3d15384c649a9c43db625ad98cb3a4b8a0accc335cab6092d465faef))
(k 0x57cf54b5194acfd1b65053d5bd5f3c63690a5a7e83f5ab1943d1599a56a70e6b7abe95aaeef04fd0cceab91660835e9b5f62e6707)))))),
⟨(b 111
(b 109
(b 179
(k 0xe310f4ad264d9026f90f1110259c2c4090e11c871fc771024f4991f05)
(k 0x17f0f12687a1690936cb204e34d413643a05966397608e3bc44e342d26e11212f6e65a95a0ef21165312cc9d4991e2cc8149cad27536d5))
(b 129
(k 0x54b3cd52fccb1e424e5a479368789d2450b8397e658f4bb09b6a93a4a9524795e71826caf75274a493b2d839966104e937216aa1671849dc70b3660e1678eadeabafe9ea9e533a49d20e9321dfe97)
(b 157
k0
(b 149
(b 127
(k 0x11e5d2a53b276949fe9b2d434d05549ff0730c1c5524e922839fe969125d91e93)
(k 0xd735496aa29d13c4996a8789ebb1e4498ad2744f6b9368792e5f96b210af4ba0ea89025d926245292049b24d6aff))
(b 99
(k 0x2ec9331ca9274970cf888cf35e423565a4b8cb7f8a918d8e5908f3196a299524babc3559e639da7f86133cb531e229b0d354511235275159e7e93a544c32bc912d4fd968cf7f9bf07)
(k 0x16af94b4534da96c2c63a427fa1628d634fd6925cb542cb234cd596849b84a342d1d32d4d4a425d46af30cda2ecd5385392d4d31366bbfc535c30b32d02ed))))))
(b 131
(b 118
(k 0x774dbb42f8ee909213549d4da9cb30719095e8e90e3393a15e45275fe5da54e3)
(b 174
(k 0x2bca331ca72cc2bd164b94f21)
(k 0xaf15e5d8cf11192598eaff08eb25768393611d64a2d5e62893d254e59c2c9093a0d6ff2a471275922a5165d893a3d0f2042060e8b13c93a1c93354439164e9c690a5d4ecd)))
(b 121
(b 147
(k 0x39a048b474829da091c4b849911eaf7a9ff2512647946578e6cd2550b025642af28e5aa8a4e85bf41cd1e1cd46639424995ac3)
(b 155
(k 0xa90775484eaa45d29c9539cec6322c5797ea692a16a914ea0413aa1167124a94e164df29cfdb985abd4fd42e6271a4c1b481255da8e91682839abd4e7189e9651d4b447916af38deaa3)
(k 0x254e696bd4c942ccd0db619027182e4e6f54c4e3519faf9039a8c934b63a4ea1e7fafc28cdb4596a4991e9895ec7)))
(b 96
(b 127
(k 0x3d4b929cdb30c17a6736c8b7a94f312cc2cdb67e986ab8ee939fe45a6c950cd9e9667fa16292a929cb34ad227ec1c41c5d05da698cc36d8233212eb5ce128d0745a16af)
(b 143
(k 0x4bbf6429b2e4f52848b264bd254a319a7a916859b24da42a7)
(k 0x33c6f87fa0eb32bd9e45986a329c22e164e9b682a425387eb644a95e4e91636bd5211226fa9d9e71b840c64a8e69159890bf49089522ce6409214165a9157a16d7)))
(b 101
(b 143
(k 0x2e4ad29c24d66638e60739a994b92b5ea2047353dcd0b2d4399725398656a165a967311fe599865ca4e56a16648909554e9b)
(k 0x4dbfcdf274123457b9f226ab8a8d3b4a5fea69864eafcdb1225fa22a2aa2599fa61a16d70e6495b61eaa96b9f25992ac738ca7))
(k 0x83942b330cd72548b043b5d22af38c399265a86fa04b34b9c66483fdbe652bd16a306dcb57ea7057916d748896ae586126d55a92e5399a9d)))))),
(b 137
(b 115
(b 164
(k 0xab919ad094acff49c1c61695a12e122a06d4caae4245986c70c390ba424eae24cce4b84325c67318e71b0c649b64484ce8aa4e5e9b24991695)
(k 0x41dd31b424f748c55e3684a4e86a4612b1b74916db23612a9350cbd93a42fd))
(b 127
(k 0x2ac95091c24fd43556e522ca52a4ef3d4e93cc10990c2cfd5098648cf707fa43233594c4b1a47b07f908cebd30cd900e4ce5b1fcda3b9b27f92a930858aa7e8d87b96d2930e466355916ed)
(b 111
(b 91
(k 0x6b394873dd0d3a5073cc9f254d90d98492afd0e1156162375f42d097fa7e9388da4c53455276c92aed)
(k 0x424236930cbb50d08498cfd3a5b64a870984d93a442dd31b255da910e96d874c8cdb1dc7b25486a0c48dfe8d98dda97))
(k 0x216e142972a112a1faff3d50b3646d2550ab322c9f264c307ea166d769ca4a9723b93e61916a3))))
(b 179
(b 196
(k 0x48b860a6f9aadb31ca52a4d728c729c60db48c15c2769beb309d559724592a1b6f15898ec308b71a1a8d861a2e0a2ccef4c4e537d217e89350ddacf)
(k 0x50e16a3b6cd731d213d50d37d3b364fd46c67a7696a167a86baccc38dbb523060cb4f57187ec8e426c838cfd3faccc32c63709))
(b 165
(b 164
(k 0x1b6f5364ff42cc30977f9fa86a16619567ab54e11460954ed4cf5599527491355986cf13f909ee7e860bdc632f64e0a385a849126460b5460b0e46c7)
(b 174
(k 0xb30b3609ae4e9b66f9865c91670870c8d1d6788b304bd2cd8f27)
(k 0x85c9deec14ed2b3d4db2466a9668c87facdb66798e2cc8354deb0d16604fa7566db33c8b304c79f8b31225993a51b04cf22e4f05)))
(b 193
(b 125
(k 0x274f527c254d77693ab306131d824a9fa4e99eab046b041748d9192674bb5ae679beb1)
(b 133
(k 0x7eb564670b951b4149f3cc07154b1dc24c92a7e9664e956157231cca52a47142daaed)
(k 0x1da409c6fb234ab23a89a5206d8592aed275096a9c6b33d43f4919fa93b945d2356606d85bb5aa8e9e270b1cdf)))
(b 207
(b 88
(k 0xdb274c12cc8b38ce53dcd9048dfeb3358f536e366cc2419edb30d0b204915597a3d4e142cd94ad3f13f6dc6d66ed)
(k 0x1fa85932db284d51c4df081305b63690a8592e4e9be6a98eb30ed36d62429fa969ea6393ac309d319e67b946236db3f4ed559521db274244268a71c8d669b))
(k 0xed424c7464e53d4cf3f41829fb8d86639da22b3f3fcfd38d665c91723))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x20040500100000000000000000000000000000000, 0x40000000000000000000000405444404800d0040000000000000000000000000000000) ∧
ClosedState 279 (0x10000000000040500100008000000000000000000000000000, 0x40000000000000000000000401084204800d0842000000000000000000000000000000)) ∧
(ClosedState 279 (0x40000800040500100000000000000000000000000000000, 0x40000000000000000000000000004284000c0010000000000000000000000000000000) ∧
ClosedState 279 (0x40500900000000000000000000000000000000, 0x400000000000000000000004010062a4800d0040000000000000000000000000000000))) ∧
((ClosedState 279 (0x40040510100000000000000000000000000000000, 0x40000000000000000000000401004004800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x200040500900000000000000000000000000000000, 0x40000000000000000000000401004204800d0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x8000040500100008000000000000000000000000000, 0x40000000000000000000000401004204800d0842000001004000000000000000000000) ∧
ClosedState 279 (0x8000040500100000000000000000000000000000000, 0x40000000000000000000000401004204800d0842008001004000000000000000000000)))) ∧
(((ClosedState 279 (0x4000000c0500100000000000000000000000000000000, 0x40000000000000000000000400044004000c0000000000000000000000000000000000) ∧
ClosedState 279 (0x50000008040500100000000000000000000000000000000, 0x40000000000000000000000000004004000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x200040500102000000000000000000000000000000, 0x40000000000000000000000401004204800d0840000000000000000000000000000000) ∧
ClosedState 279 (0x4000040510100000000000000000000000000000000, 0x40000000000000000000000401004404800c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x8000040500100000000004000000000000000000000, 0x40000000000000000000000401004204800d0842000001000000000000000000000000) ∧
ClosedState 279 (0x4000000000040510100000000000000000000000000000000, 0x40000000000000000000000405044404800c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x400000000000000c0500100000000000000000000000000000000, 0x40000000000000000004040404044004000c0004000000000000000000000000000000) ∧
(ClosedState 279 (0x40520102000000000000000000000000000000, 0x40000000000000000000000401006204800d0840000000000000000000000000000000) ∧
ClosedState 279 (0x40500100008001000000000000000000000000, 0x40000000000000000000100421084204800d0842000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 184
(b 202
(b 179
(b 86
(k 0x548e2ab33443d37559c2df0598197a0c6cf36d37559927d9826f98611c4f31c772f562182531dcbd53a544e97a53a9426e957f94e7d9e6969ea2931f50d314dd8e52a36b3)
(k 0x2acee254838fa62329126b99287841da4b3089c7d0fcb863c4e566faa4a652ddc19ccd5495a439365e94a879beb9a6f2715b5288fa6c9529a1e3cd0f0295cb49818a598a3e87b1cdf385073b))
(b 137
(b 66
(k 0x215ca58996a128c3956a9b21e7298e53a1679aac14f03709eab309b4b6067a9f695)
(k 0x1574f1c489324b32543b8f6a549c15369a792a09f59b84c73950f0799b53eab3da4e49c2cd0a6394e8ca9e7b2d53663))
(b 200
(k 0x62ce5294254c66694b0f05a9c4c66694a8cbed431069d95221e9f3d84de2d435cca966a4e18f3b26d4b03)
(b 109
(k 0x558ac5e7b1dd4b032e0c2b2ae9e47c772cc9526c892acf66312a858c732e067a9be798256d6d532ca3194b10f6c744d278c94d0f)
(b 221
(k 0xb30db1edfe429eae545442b84a330c245665a9564a84b64a911e4853949d1ca609164abfd0652b2c0f6e5254f5a4852cec7b818599ed193d495319e60e53dd250b46457a924ac0cf53cca6c7)
(k 0x4c5fe87cec7f98cf33ec43))))))
(b 210
(b 98
(b 86
(b 127
(k 0xb377b947296669843d4e472965f031664a99a5894b0707f11d565894af9)
(k 0x3543e4ab35e426987f83c6ce509d5594a41d62428e64d8ab4647153c3c1f2ab6793a5e877b2d7652897c1d6241c713949d30d4e951a65297a0da81275560857c9050b465660db752cd192754ee1))
(b 76
(k 0x72922f90957c9ca48b4d2f44c2752a48a5e36a264499266c1c2d52a6c956156772558e87bbc3e5525591b384c739491698e12acc7255de3fd3c3be5f27)
(k 0x32cab274b3264430771b8a708c9f5b0853cd074a842a54a742dc26c8852d4773350b63853c0cb33e50b4be2614e471fc2ecc79f96aef34e9e5302565ea51bc9b038a727)))
(b 122
(k 0x5ae0cee2165344d0e3792252cec1cd4b2752c1de50d3c776397264966670b32960e539de33838aa4609deab2849d2940dd2ad317252956a7a9f067b07c9dd172d50b246760959094c913be9e7f)
(b 86
(b 102
(k 0x950914a8f2b3294d32e4c30ed859866d9024a94e8b85e6697252b1c9d)
(b 108
(k 0x459c412ae15dbbc2561e3e93a63b4c35562328da3e88e4e98ea7)
(k 0x7d324892a44704ea7ca71d95241cc1238fe9509527817b853e4c93a608fe8dacc4bc5711ca94a869ac4bb4f8fe119639ca6fc0d0f3554eb9)))
(b 206
(k 0xa9324f341c7f37cf9122538fe51932079179c4674f93ab321c18e715493e6994e438fe93a540d37ca7ca9394ce238fe53ae41e5ae7095e4a8b32d4076593a0e23f334772d495639729b0a7819f2a5)
(k 0x24271488feb34f8fa448e131ca94d91604a9c48ea921c8b29832a54b32e45493e48b4cce52d3c03814a8b25c0e5e69a964d81aa719793703136f93b55327)))))
(b 122
(b 206
(b 165
(k 0x3da54830534a9ca4cad4c919c6395259c2c6b976278c27f8f24883bb5d6a8594e0f654a2a9512b3b92a52b958eab)
(b 137
(k 0xe58ba54b52746742c29d3a4a8a73fdca2a4b3395f2ab)
(k 0xc16bbcc48976132ab294a1639ae58be50b0b27996a48956a73fc2962e5796253a1642d92489f220c675049142d662365ca1e57b6cd70716d94ec742d5707)))
(b 214
(k 0xff06bbec65b49de2acff2552548a274f3d50710741a16a7ae69b97327)
(k 0xb9ab68be0c672427c94ab9d3c558caac831d436919495274a742dde48813ae5319924a94eef4841f2ab42cfb3fd21298ce7f2443bca75592383a794a3bd7393a0f2b)))
(b 86
(k 0x83cdf1697e0c3bcce0f89e53877a946700c8313c3989e539ea8d8bf0640ccd978bb2c4a518e429067793a9fa5eab0df97a9c73238df077a946e3b85eab335373b)
(b 76
(k 0x8d9c4ab254e543d2f4ad7749c1de360b9e608e17aac95156cd9da4f0705e8d92a3b8ab254c93967648a4ed30ffa8aee156d94a67695a1e0ee952ccf3244a153ccd63a4eef)
(k 0xb5047418b648a26ab042a1c4f5594e58b943854e4192a4f87794eab27acc1b5568989e5894a40cab53922cb0e55280e66a96a7a5727))))))
(b 164
(b 202
(b 179
(b 90
(k 0x49c9534c548f657d8f93aef3730cd704ec94c96bbd40ab93af63e54986d90b38f95685895679d6e1)
(b 122
(k 0x166b52ad271669399c649564a94a7b0b18595642d8e8f)
(b 108
k0
(b 74
(k 0x31c67a49d695a377712a8f8adc7f4eafa8e7b0d77a9c29584f5568cbccc5c7cd7639a74adb22568cd7d494f6368f2e295ab62ce6eb9a320a94ac2ec762c95b651f27)
(k 0x394a734ccb33ca330cd7063abcc34dc64c922425cb555cac47cf65a9ca57a4a95a325681567acf324d746543225529509b0f615a5cc12b4f5384678fa563f91eb3)))))
(b 175
(k 0x23d1b0958f92b4953d1fd569888f49d1f1fd1b31d6652c8447a6e6a9924aa360c6af30485b244cb1cfb36cd52b2318a6b7af6a5ace7da4263ace3e9b12b55847c6c4fb85667d9ea6394ad3)
(b 181
(b 159
(k 0x2425320d53047a9d829e95e1276cacca32acc92bc1b27559a42c74dc7ca5)
(b 207
(k 0x55c7db2d52bca33d4f346c063599571f6c831aa55ecb0fa09b54bac136eb8fa2a535097a152eb5594a4651f14d66c7)
(k 0x55c0c5663e819c21c4ab63a6c698d592aaa355921c2549968a91f1f3cd574f2941558aa929b4863e79a6a8e86c9aa6d384d31f45528c852c4c992acc4d54e69a5a8ea4319)))
(b 177
(k 0x31c2562a9e88cc54af254a52cd3d63a5a9b11959d8e72a7a0eab3956c74f4e12f62aa729a938365571f4ad5d3ce2ad3)
(k 0x192eb3845b5668db5c35ceb3551d8f88c9af1f2cd254ae2a11ecb5351d354bd8d9cafb)))))
(b 190
(b 122
(k 0x16633c1c70942388fa4494a64c2c35cceb5083d9d1f33a4e528b3be4a529cf314a609668ac1cf63b83fcc6d3484db1e4bb42d1eab)
(b 98
(b 96
(k 0x10f589c29f23259a7b0b3e4d7107589467c843d42a72ccf963b0c1b5a68394e3f820c1cd3264ceab)
(b 76
(k 0x34d9250ac4bb2b4712241f22f4ea2a32aac48507d2892bfd07b3a162c7078f9e6b3)
(k 0xe255a744660eb342d3f1078fa1e7f9f25594b273ec5894e5d9424a93642d073e4d73fc9131d661f30f44cff42d567b)))
(k 0x27cf909fb18ce61bec9b44c1669f3d8ce618b3494a329caf4794b07038a9e1e354b1649764f4e14750759c2c63)))
(b 196
(b 210
(k 0x23c3992e478ab2cd2687c2c8b063a0e9120ec33981d566d92bc93121599465295e53926c730c8b859569b)
(b 218
(b 90
(k 0x65c2d0f454d730c559fe878ab85a3f2105db860625b1f43e164e838502b343c47902ab325fed309d8a9c22761e72865d34ab396162cce516b4963e8aaad0b1638fa2a85b2dfeef)
(k 0x2168f1c442cff4794ad32d4305fe4b96a85bbca7166156ff77a06aca4269877acca11a620aaca72d4c614ead2ac8f31cb530d3693))
(b 122
(k 0x9d2a49723c2acd3418be47a4243e16898e208f55b2495384cf31e0e6bd2ca7)
(k 0x23d568ebfd130ab31dca9896661a56adc1d031fe8392a69853e3e69bfc23ee14eddf0b0af9b9a6619924a91f4adb3074194f63))))
(b 198
(b 175
(k 0x9769aad3b4854f0b383a7a8f8a9324bb274cb455de275a76313a9d82e2ad7347a3a838a6a7863956ef41cd3b1a4c2c6ab779a690a0ea0a4a1de67324d3a788325c6741d1ebd)
(k 0x17b03065a0cbd4fdf27d8bd26e8fd8ccb2ce0f210b5779869da42a5ac67d9e68395d61d4f29cf352c29713639f694a0e70d8d261ae5994c672752518ea78ce4294eb1a0e47aad7b15))
(b 218
(b 90
(k 0x485ff4f3d49b062d67257f819daa6095b3b859d689d2c72877aac9732d0b2b5fe799d68ca2a899ea60d8c779ea90887a6ccb2bd21384bb3d4c334e173f)
(k 0x5999cad1ecab1569f922a5a3d431fe85875c0c72c2cff3d87fa16d32c685bbd4b3386316cd910c2ed4255962429d66726d1e93))
(b 210
(k 0x3368b074fcd92f5390a0cee0e7da9f211225e91e27f192cd261459ea9e670c75ea3c8ba58cb2a4a330cd924c31e42498f2b32ad370b)
(k 0x1fe47bbd213ed153d5073ac396167f9568385588e59c2d153fc216ef41d3d254ce66d2d26067365de9dbfc2bddf0b3acf33d41573785c1d0763)))))))
(b 202
(b 179
(b 206
(k 0x14db9ab69893c29ab67732c4ba7c2cdae5895644a16c1)
(k 0x106af26d829b94ca527c8b19c56cb12a4b39b854acdea8794a2b7373d44dcaaaf9eaa91eac14a9ec0ab90dbd5e8a831bac9f3061e13a96abceb7a86094c4552a959d68ca7a632958e8f))
(b 124
(b 102
(k 0x508fcab1c4df2ccd720c21e792754e41885b55567a9ec95079455aa11987a6ea7659ea6b92a618539570b254656394653)
(k 0x20cd72ccc710b879aa55a364798e7a84ee1ed7909c417d9221ecb2ad15479aa5997a4aa7622a78942639570b25e47c3ca6a7))
(b 169
(k 0xc76bc54fb2751d464d50a941835d5e4a98d1e5d94a5e8f70f)
(b 149
(k 0xf69d0389e61626d8b8792a53aa4b3)
(k 0x6723d966a98c136cb31a1e9d8819d64aa1e6a98d1ea708785a1e7da2a1a6975e93ea590319c25da6979164e92d42cfb539ec4aaa68592e2c4953d8ca0e30f4649575a3cc6c9)))))
(b 122
(k 0x9d899eb21324afa3e95a2a1f6d5454c736e36879ea236d5454b1274ab9ba9c9ba56b1a3e45c9d3ad0b9d9eb0715385ac608f0b1075998f219d853a0f3b0a7649ec6320e2e25ca721c7b23e36c1)
(b 210
(b 98
(k 0x21e85b4cbb4b4eb11b87a5aa590ea726c43d4e4d952599f281a16db0c9a296665a1e4795619c8f22d8f07)
(b 179
(k 0x12b1523cceb1cbd3745c18f4585a72969375be42abcec5990e1beb14a8588cf2f5ca1e7b)
(k 0x1aeb30e29531c4a8f263a6c2972f40dd6282a5a1e9bcbe2a6f819d627153caf25ab337e161ec9b34d4b8db2442d8e57966274a9304b34d96218f0b254b13ad4e7c9dedb)))
(b 218
(k 0x1167b23cc70a74ec9e47869c3c7133916c911b43d0b53b6c3d91e33bd442d567a93659a5a8a92a778ab3bc35d424e9363ad2d559772f609a683)
(b 188
k0
(b 226
(k 0x6db1cfb42d15063d165ec10cb9da2a04f90a164bcee0e7ccdc167079dbd44552a8ca768fa161669dd2dea41c171ee6e1972f4dc9707c7705c7a99e3693)
(k 0x23d214b61e7a9667dd2c83cac7b4dc255a621ed364aee6d8879ed773ec21ef1aba3d4f1b))))))))),
(b 170
(b 159
(b 90
(b 127
(k 0x4250740cbfa129ba066792a52c84bf06125642d3092c4e428a863a792a81a0eef)
(b 113
(k 0x3bc9d3fd0734c4b93a69c8412b294da0e469a677a06cf083985824293718d1f53d2ee3)
(k 0x67adcd33bc242e33bd07275924296e2dd07679a7370c98397e7790e698631ac8d6798212ebf33c99295032ccd737cef3acf329063235be819de275a6479ae95)))
(b 102
(b 99
(k 0x9190e630cc2b0df0151f4dd2e530da3093a4292e57)
(k 0xad2cca537d0909bc246b649aa6792e25cc66f9e41e52e52abc8f0eb64a06b995f4461225c85304a76f94a87057d85de849a6478d35287fc4c16cea40c8566c7))
(b 74
(b 96
(k 0x42abc6d3c49508529da74520ec7)
(b 100
(k 0xdfa294cb30ec57857a54b338cdf34e8a7897e1715e040ee63b38b3e8a7897ecd18e4a9bf1f040cefbd8ed4ba297f4f06fd160e7f92a779a6899e337)
(k 0x63a5453a06a792134cef2bd034a97e2fcb513783a06a76f82d642cf3250334ce384a1cb3)))
(b 98
(k 0xcf0a76f8e2872cca523c2347121c6b679be42966214a56991e9508f21d4e6789e3384ac85a6c7)
(k 0x4a95c5b18e29e7140d9e29dbe69a1cad06f8e297294b1326424790a6395a2bc5151a5690ecf23ce315a4b91edf839292b4875f84a9d69721cb54551123cad38dde6b)))))
(b 165
(b 124
(k 0x83a3d3771a0cbf244a72d4ad1e49726c952cc20d377184d9073d5451f41513435152b5d65f9e2c9042db3374d81c477373ad6723c792749143b54c7)
(b 129
(k 0x2b4952747921d232fc4152d599b22752d91c1c9193a4191e4abacf10b3c1db315)
(k 0xb34546b93a909d68a9c68112d828fd4445999f07a69d61af1d18e75c1d0591a7e06769a2290b1e2a9524624c9721c514c68f6a9c678a2a5f98ea7)))
(b 153
(b 124
(k 0x28ad55385e31a1c31a3cbf048a1d7e318f26192a8311e2b97f40d092fd0e6a87e9b)
(b 179
(k 0x5152a94972b3047c2d9290a5a7599e539726aa8a5bcc44865252a8a5c8c95151e254872966f23041b25b25295e14d412050e3c91e6a84dca6875380fa1c8313c20c9ead2948f10e2b94a47d152b09)
(k 0x595a64a9d68e9e26abf48590926d2148dd64b91e10e8123caf26c957f9e294b241c6ff919d69f87fcf5660ad75c8612b72126aa1681a5a47884a3de2a7)))
(b 157
(k 0xc62128711a75a5a8360a46c314a318874d92e53adcd30ff69a3a9494b8a94e90937109319829b7582766e59c952940d234544391e58ceb418c649a2a66c260ec9)
(b 163
(k 0x13685c24c144ccf4a53141cbf31cd72bc292c123d256ca26055c2b046cc56421836154c609265690f3753ca723e62484439362b87f3724c282fd4d97a49b6612c9)
(k 0x26c9535c6498290841e1298b64c9699aef133cff))))))
(b 164
(b 90
(b 218
(k 0x2628d3c41b6bfb0a9e4d96661c2d03072b6ccf7f8db4fceb81898b6ce585c842045d2bc4f7f9e26c92a4e94ad310d4e9226b99e0af9dacc814a54d26d154c494b05feef)
(b 202
(k 0x34dc31540cdb3c4839b611ee169bfc5a98254ac64799f210afa49c29a94b0b152ad894c850772a168a986eb)
(b 226
(k 0x1211ae8abbcdb3c4d338513094b957e789a6778c170c2c4297e2b91e98828d66af4a531778e123da6ff1374a4d9729c23bd2b4850b699862b4572a4a53648f679af07)
(k 0x95b5cd356c42dde6d9d74b04856a173aefea794a1f91f73))))
(b 98
(k 0xdc5b1b4950ba6d4b063bf93c9753c638d620626d3d2b2cc5e8f99c29c9193c7b2cc4b2a42ea504ab4cef3394e2d863cac95214a7274b3319368f)
(b 122
(k 0x36c6b3253718c6d9527b34c36d0a1de408acf6538b6a50db35dde819e25991a838b1275072146769a16649d68f)
(b 108
k0
(b 74
(b 194
(k 0x2b8cf033fd373f46b17f53daa4a61669a267fa069730c599fa87ab64a50b30cd53f69e8f)
(k 0xc7908bcb50af8f859c2cff44c3cc1cd39ba5c0aec78f9aa4a8b315e6e9b1c28194e8595e67992619ae6a9d68f))
(k 0x14f25537038ca4f2909a66a806970ef158aa54a3c4850bbf9fe3c92a25e9e47a6c31e428388397e0839e66ea9388ad2e6994e6095a3d91e42d3d2554f23c83a6e709aa479a66bacd3733))))))
(b 165
(b 178
(b 124
(k 0x8f9c412cc6970a738a7a1d96a872cc9525e9b9ecad0db15a1a618c620ee11750d30cc78f9b297a0c0ba4321a6d92ce1419aa91870b5cd530c3ad0695a1c70a0e61b1cc68f)
(b 74
(b 96
(k 0x48ce10c77eb6d2b09d5790e25c9133ca74aa565c848b6d8f07)
(k 0x91b85133c47b20ca90a989b245cc955493a41a568f863ca4af38566db026f5b1da469d3352e9892640972091cdcc77ea5c930bccd2e56626e3aa542f5fccd31cb94bd5307))
(b 194
(k 0x2548f2d42cccd4dca629d1eb994a93)
(b 174
(k 0x52d34f649a740ac4b419268f07fca5b66a89325c8f09d70a6e5c8db639ee0eb3)
(k 0x3d91e2b838a98ac4f6d9275f0599ecc9204871585dca956c56db43454b250649cdc29cad2e4f65a9260ac9319d5311)))))
(b 174
(b 194
(b 98
(k 0xd9484e21733456a946492a6c8956394e6512a6c98eb32049d10e638d68f)
(b 74
(k 0x3ad3a5398e90a1c4d60e6aa52439c2971d64b94e638d55be428f)
(b 102
(k 0x70b048f15caf13a8729c2555a3c91e5392e638959090e53)
(k 0x29c6723c2751e5694a430fc970f2438ce5691e5308c3316c0ad225298e1aa9118460b1c6d4799e5a82551ea78ac3fd5e83d9c874b84ddd6c9384db204c32f55a6b))))
(b 122
(k 0x52922d5454b523ceb31c29d0e8399220eeb479024990633a74515aa9095a9b8ce63906c1)
(k 0x4392a174c4b3384d929413cc183860a3c7925c6d13cad2584a91e2b3255b204570ae7898e70b044f3d815a44792745715ec18683393a6cddc53a3d276312e3292a4093a5994a1b2a74789f43)))
(b 184
(k 0xa75286e33ddca920e9d97295a9e8694a36ca75dd5b306e6bd25e3d92f49937430c666a7a5995a3593624d4a6f8c742d2d514ff3869f23)
(k 0x192975cc4a5d67297e6d98e1cb2938cc92cf0730cdbb1b04648355d7414dd0b6094e6daf45329e5290e548951e48706da78b3254a9b390e97298609b66b19c8731d075e94f23))))
(b 167
(b 174
(b 153
(k 0x115424e13648f0afd9c8f4bcf625cc112d0d41972129bbc555f15d093194b3350c163217288558c9547a4c53a2a8d9076091ebd)
(k 0x1c587214c4a11ca4aa6e8183d9caa7244ff2c6528db248a8a54550953849b95052f48340d154ab4c5ce42828bd4c4712950520d3a127737289cc1420c934ea66eb3fe12db))
(b 178
(b 124
(k 0x874dc6d986832544185cdb68731ce1354c64aa3c05397a1d4e5a9060d553a1c833195309)
(k 0x4ab4c3d9261d91ec9047c247654a5627926db2dc69813ee6a9087af92a8f64898a3c2f61ccd4fd3725f096d96e63))
(b 210
k0
(b 180
(k 0x18f4b4dc57cc627a4c5343414f5f8388f21d922563b18db6b183251a871ac8f60af416e6d93cc909d064d821e0eb591e532fc8d0fd8214ea2b24db41ce110b60ca4aca5283cdcc733)
(k 0xe50db54d524e96eb9877374fca723c12b71a36ce9ba9e5f94ec1)))))
(b 163
(b 180
(b 194
(b 74
(k 0xcf839b649829a9cb11e49d619c2870fcd51866da0e4aabe909c26aa3ca9)
(k 0x1b63b2e92a40af48f0434391a479ca5b92a1b76d23e0e6b354a91922aaee6a855304b721d7729a6c2d91e2189e154712352126ca693))
(b 178
(k 0x3197f134d46d9c69999281cbd3d)
(b 202
(k 0x1933b278a583a0c9b12183aee479071ecbd23e1afd09b23ce121e0e6aa6e63)
(k 0x5894e2d98e8f0dc4a8f64f0fd4da5e02b13e3a89d2ca59c29bcec6c9830d0c9ae8aa6396e67c1d07630e17e81dc4d4e319aa8691a1be71ced0d58d733f42aabadb18e0ebd))))
(b 174
(b 194
(b 108
(k 0xe55f8e26b0eccf16c9b29c3314e6791e93)
(b 153
(k 0x90ace532ce97a0e9094e9b97246a1cc308729afe9ba4c7fa429b0a2b6e0e4d94e8f)
(k 0xb3a6c930c65692626a5e538db485294390b4dd3cb923c5b5b6819aa678db4989089adb324d9479373d0811c5b649992047dccc649b6cc99093626c8723c932e60695)))
(b 159
(k 0x83ddcad26c8f3d841dbe7b36c8f3194b331b6137679ee0eb5a1a831216d9aa9784a8e2db37ccf83a4d17)
(k 0x10712f909214f60edb45c37d054197ac10b0c2d925b98e539c294a2e6a9332b48f3543560e9d6d99f311bea197a538c68199e2527b51c6fc34a73866715)))
(k 0x20e72a6e5fa0d154fc5ccdf879fe9e847dcd4f2f4a929e072313d32646549024a894cc4a74bc8f48c956d96e1ec834f5032551f60836d830f4f4296ef2342c648b09c5b6859826acc60f05)))
(b 159
(b 174
(b 194
(b 74
(k 0x37c28adf4a5ff0729d0334d2f04f468b7ad50b29d0e5c86aa9cc7478a6926db0dba896657c1c5d66ed510738afe43a8a5fca52f21)
(b 98
(k 0x41d93291fedf31d0336c10ae131dfed34bc2d8d6479a66a9664a86dab487298639c4953386fa12532949f21)
(k 0x52a160e41d5a5aa5e6b34ca7057708f2478ad3590e9b2ce9095a058b6d1b213fd2e9797e6994e438cf424a71e4953fc3fcae3c91eb32424794e84b7d3653)))
(b 98
(k 0x6fc550b4843651e52a1290c1c5dcce2790e9b89547a9f43042642db94894c84db34e3a9786fb64c704f84a5e47c860f73)
(b 188
k0
(b 90
(k 0xc721424a619c1c486527088536cc742e0e409a67b0bf639a651847dbe0eb9c344861aaf84357f212349b9486fb3cd336d0b0c78495e9bc860f63)
(k 0x42d5f1679097e698d34d858c865f290a78596267a42d520429cb36499e81a166d95f26d8f4bc3f51dbf073d825daa47c7437e169091f294241672f90ae629a7b4bd476fa13073194b33)))))
(k 0x294839269497e4d8c70947d1706dd2e769b8d34a49a97f1345c4ae2685a5298a6f0788ccc8389cc1d2943c83c85038497e8bc8d53083cdd4f34e4688982b9aa626e69ccd2141ac70d))
k0))))))⟩,
⟨(b 174
(b 131
(k 0x275a65aa54b12dc0798abbcb15597e5bb240c69f46d27a298e4b8ef4662a136ef07b77c9c6f45e42a7057d4f273d96a3b8d14bd1746c6b4f8a73451ebb)
(b 173
(k 0x9507098d763dcbc6d9a25395f1ac43294b52f48f11e4f93a619aa635dc6d4b0bb4ac841c31b4cd765f9a237d866abd5150a194a9eb194b8a962536428b94552cd52c4ad11e97d3d2158e3701)
(b 187
(b 196
(k 0x11edf34cdb58c53db66f94e64ac70d10f6d9de162c92ed0f29ce16fddcf7)
(k 0x4851914edf0c9384d3256fe14f356fd2d2936c8ca526da428dd3c30cad4e9324294e709aa949f25d84ab44f9284a515c996d8a12fca730c1e5926194eab0b1c1d9242986572edbf37))
(b 103
(b 201
(k 0x23264aecab49ce1121538eed32c28dabea3a2e99a4eb485fc5e4270a02355eadb)
(k 0xc934cc3097a54c951ca731e0aef1928ba4e69c84324d75d93269bd4236c97f98e5da8aa0a1e35dea8c90149e42db))
(b 201
(k 0x31c6d7f57c46d920c71b539fe4294670c9d47)
(k 0x6db45055898f2f3d43460a13e5e8ff2f10cd18daec8d8fe4b98e53c84ff037dfedb58a422369125d9207b8da544343ce12e4c72157637d054845326d4f27))))))
(b 104
(b 208
(b 169
(b 121
(k 0x7f12aaf9aa50986709ecf72d48f1ac1be6bd652d40ce14dc6b1595a2249e831596a92a35cd530caa819ee359c2630d3878956fa5a8ca06988f764831a3d316b9c273)
(k 0x192d52dc1dc736a91e6eb0cd12a4a3))
(b 149
(k 0x11eb1829568a954c307323e0a8da2a790d54ca1b212629097296a2a9d04ec6c7f0dc4f2a515214f65a91e12a9d2acc323cb945cc643c7746c3b1accd23cb911e90a2a8da54e6bb)
(b 129
(k 0x3a556a72b423c7368956658f6b11ee152d785855b562a8d9e44aa2a909212add25ca369d0cb2a46b7489b9547f27506479373dce93ec9d4551b3183bc846b2e48f4549546ce6bb)
(k 0x6ec4d2d40cfb0485d2b14ca164e9ba658b9224cb3bd0d37cd73757719))))
(b 204
(b 131
(k 0x10b698f289aad1912abb244a1484b70f282a36968c2909fe2428abbd3a3a5626296e1aa791fd171dc954b51b1ad76c9)
(b 110
(k 0x4eaae0e42b4cd5264a13d4a7087c1d568b8ba3d9326ab242869a649568b87f3a4ad18daabb)
(b 103
(k 0xfee90d34b9926195a5dd572b4667b3dcb517c55c565592e5696e2acd125d92830fe0f86d8eda2bb84ab4d2e6304a9fd760a56dc15a27b8f64b9ba73)
(k 0x68b247b28c8529cdd1be649ae51972bb0ab8396e6a9ea698b129c796486daecc921ac341ca3374e715))))
(b 188
(k 0x1cd0a4ea63053fd1932c74a17071d299aae1769565cb54b)
(b 178
(b 149
(k 0x95a6aec14a373d9a29d2d4254a55d9cc12abb3198a418f68f1625d86aaedd27a94aa9)
(k 0x3a577504b9314831cc8f08ab2dde61a1610eab2a4952e47369c1cb70852e50f2569a2eca96494e69a0e709465b9862c6d537662f5))
(k 0x1774d42ccb4652d058dbee9839f687a5a8cc54dd2ce32a668691ea9a928786aaed522c6d5434df3746b2dcd7385f6f5)))))
(b 204
(b 129
(b 131
(k 0xee3fa9c91344c513c733fcb72ec11d76106bb3f92a48a4e6884492238aec992ac9527aa4b12024a8d620f01255fe0ee954e88ba0ea929cf72dcf297)
(b 110
(k 0x3ca5c831fc4b9dc1e57e4a93c20cb12793a3f883ac4ff274794baac0ba7f5594613b4412cfe399722b8a61795a14244b5c83454448fe4245526506558e248b54b12782a8ba4f12c9d55ca31cceebb)
(b 103
(k 0x3faf49726c2652e730574b9ec34536418f67721c3fd21354ef4547f5598a5c97663)
(k 0xaaa32c4bb12e539a24c95a5e9063c84cab44a4f2972b858b149939c549b07f3fd56688e63c8a35d89e5886aa44832ac7f21cbd26d5b09))))
(b 149
(b 110
(k 0x7f5da749125c5597e85a6a87a14951561230509c8d5da43291ec1c5a25f94542cff5594e7ac1c990a7278864d9063f89092305559f21fca12e4a51dc5f9425593d76d5)
(b 103
(k 0x202688ccb5121559765ba0c29576618364c80e869cc1fe12bd068a549b2ad173b9062f8ae438a6aad2e9397a3f972631565350745d4a2397a3b87745cbd15e7e162f904b69a42ab4b8fe7b)
(k 0x2ee0aa525d21234b52dcc326c6196217e4690a4ab154e15479508bf4c86aa94a7234a15dc54ab0ab5ee168a855a6cbd99858a949b2ddfe10639a1a5ea957709)))
(b 119
(k 0x6b912dd4a5211312657e275ae489764aa1e50bd515084a6d152b42b57e9d2adbac30ff4c9765390a8d9ba6189faecbd2d47b9563d94e5eab612df)
(b 109
(b 169
(k 0x95a6b4c2150150a1ed530c29612988ca61b7c1ee94c25ba6f93261a2a6a81ecf289b547325cdf38552bf)
(k 0x32c9d69aac954a50b2fcd50a96e8d32ae2a61b7c34d1b4c84dc24791cc4aa74ef6ea428581dd467d284890995493abf1156ea557624269a756942d3317e52aed9719))
(k 0xa4c553a3cb4cc30b18db7d293fc5a98e69851933314549b2841e532a930c69a757e10a4ea947f23489264a12f428d7e5091294aa57634c295bebb1949d284a931d0f30cd535d2af5)))))
(b 214
(b 129
(b 74
(k 0x9d4242c4612ad0b1ccb762a1cd119621d09245562b8e65ba6c27eab3b99aababea3a9e9397a5ba2e97032e53213fd1780aa42bf1b8490e35896a74a909550aec252414ba7eb111555a9e028f)
(b 64
(k 0x106972dc7b906ad2c4bb29c4caf441c438085357683c05064b97a6aaa473)
(b 84
(k 0xdd533448f314971cc4fd2e4e88633a2e3994e5da12f7033a3e02848e6bd0a720e02a9)
(k 0x4c92e2c501478fe439ac23dee73049c26f75d87baad2e1988ac04bb56a0ca7030aec97808de438e653a168ba4ebd0569a2838091e3392ea9))))
(b 149
(k 0xf584a9421e0245d4a5b92c972d49b09b22a834fc3345e03531061da7e8b8febd085424d527aa41aebb26cab45e12284b531ca725ca941cbf26d172429fa6284952ab2dd2980a4e63)
(b 169
(b 180
(k 0x44aec2ee7e96a62dd30c59d49929365fb4c143315da7a4a95a99b5427e89505764d8a52fe6299b7c1ee7735576d7)
(k 0x2ec9d077399364a95a17f3135d7614e7747bdca90bf9f814f578c9ddaa709a60bb50946772a4b76f854aedae14ebf354a123c50b5ce198c0547))
(k 0x8cb0cdd32d293bc236a2c253123ca96fa52899de85817abbafa2e999d256c25210775d97926e2a1cc9718c8723ca926e43018ca9c466127d9fe8a9429093f25a6ea024c831c6d7709485beb7))))
(b 224
(b 180
(b 169
(k 0x2d51b414a5053aec4f3d9eead23d632f43c95a4d96a5e8c6478ad2d43d93ca517a5a9dc5a98d773f)
(b 149
(k 0x9d4142ad1f0b2f44f4b42367b4794a27aec31e4e8d97aff)
(k 0x28b1b11ba290b03d97a895d95a98c6c9b58e320bb6fc6d635ed3f96a9d053fc236dd6f9f66194e63a0a9f86fab48c9bebb26ca13fc9d96adc4150e74ac69f85d8ec3d98c771ccc512c3baf636c9)))
(b 208
(k 0x1bab710b7491ec93064788593c9d063d14bb2752d74a3cf6358fe4b96a4d97a90b6c1ed315297a5a92e4d95a2942e5763d9dcc94e818deea7031a554e6b9c23594641aeca52f51ef5)
(b 131
(k 0x2dc77a5a8ca167ba42a7031c9cf74792e27b2477)
(k 0xe19398edb828ec6344d193a51b17631bd48d9a231829deec925507938fe4ba8e3ba3c4f08f2ddee13ab96490b6d8ef3107b46db664a161aaa737cc3324d7384b71ac28576637a9ba514e98ba8efb))))
(b 234
(b 74
(b 169
(b 208
(k 0x5ba6ca9344c3274a1142539868f13a5c8a13dd1e3d9065e85fb54b923d52bb)
(k 0x11b29ca918e7d898ae54e5f9365b844a9cb72fcc94e864d35535707da9cd55d97e649866396e4d9a25a8bb354c95a4fb41cc34e82ed4f574b5455ed3354cbc25ebb5491e689368da8f09))
(b 149
(b 175
(k 0x12d44ac4aba6c0527)
(k 0x3ec13ab929c9b2ae9b0109d80cfc5dc252713a0cf2f4fd523f906a3a4e8490e14555a9c4fe5a2af014fe8ab11622a9c255a5abb47c14067479534d007d634d47d5cd10b12ad1e54cfe0293a8f21))
(b 129
(k 0x172bb08f80a5e9f97a4dc6c659525891e33847d3576173054053b2d1764e97a5c93655bfc1626129d1e549f61628f2aca932e7ea3a4f21)
(k 0x24ed33bcc306faae125093ab74853f06aa4265c04486033f51e327ba4e82899a37094160ea7))))
(b 84
(b 208
(k 0x2ec17b018d96f194cd0509b21952399ee4197ac9047aa6433d8c33996a5497adb16a4183613a5094e433d87f055a69ccb554851953015e839cc5254851d275eef5)
(b 180
(k 0x8daf5473d4d121a278264d96a219a333)
(k 0x1521190763105bb95353344731f639a0a8398e6e9317f95229c8f2f4b72a642073479534d2525e952fb0735c97a51953317a839a9a21a3c871ec9b20c64b2c7aaa65b57)))
(b 129
(k 0x7b5dc24bd32c1753f2f4f63f8961192f4fce627ebb4850549cff41d06a9)
(k 0x1bb09052aee1250bd52732c253095d83dd5b09265be5092f1bdf6b717a84835542f52545f5485160f270a56a9ee5ccfce6a7))))
(b 208
(k 0x1bf1548412b212de02619732d42c790c3909ba5baa609680aa6a72e51b5dc64262b18290985a2a8ca5a0431cd868f294a94b5175d84eae4ab2a4a526e42db)
(k 0x20b074b51563d9d58d67505195dd1b4247fa8a8aa0a8ba4347)))))))),
(b 163
(b 129
(b 109
(b 162
(k 0x26f0b8ba46879ee8182f8ee37a6c7f21c9f24e273b09bc2d2318cab4d84f365265315689a2a87a06969266aa324e9f67b)
(b 148
(k 0xa69ab0b123299366abf49f2ad1724c4f5fa85853d173d8c92255bdc2468b7ea2e48926558f709)
(b 113
(k 0x1ee47d641e536298ea3290a11931b34fd42d1e5d0e24d9b44f51ea793684a329d)
(b 183
(k 0x1ec9322c848ea34a3238a1c4ce16b08a1848e2144698c9743c4f6898e29d9135591e79)
(k 0x212934147f274634cc26cc6398f14990b026c2d7e8c9ee4bbc49f274d50fe31aae6e7911982890bc523584fb465fa54d054ccab798634148b58424d0555d161287)))))
(b 123
(b 181
(k 0x1069b2844d82a892831cd2e4987ed3c6714d1943d16a3106608fe5090e1b2831e4af21c6324d2eab10943d164b9d2a9)
(b 189
(k 0x28ca90ce419e207aaf36516669243c49a5795279078d84ba4387b2dcf2509b29d1d2359163c92e5190e91)
(k 0x123092a4af106548975595e790795b8fd3dd09559e24ea6442662212a3126e92a4af4cac2879152a4f124c9b24420d2e749eeab2bcf313074a45364b9524e90efb)))
(b 102
(b 113
(k 0x14dfa7120d0b10983a2e4192742c8345dee4fa2c23cb23dcfd1d6327da74e9)
(k 0xdae985a32a32449d10a4e922849068b9ee1faf741d133ec9f45db23ec9d0fb898d27fa45d2b71e42a8da6c9ee908d94b87bc243f8eee94893a2128348cfd50c25e6ef73a4f2ab))
(b 179
(b 113
(k 0x1167d0194790681bed271624e8fa3f9160fcf3192ac2148b9e9063f92e749570b)
(b 111
(k 0x4192247a7a849d2790799e9222a8b30b)
(k 0x6b42ca9274fb01c5231903f1ece235906794f92eb70fa3c93e51922439524788cbf50f1e51b4dd0b13e85ba4c6585210ce4b90e479166c86ca1f314fc64e2b1)))
(b 193
(b 81
(k 0x2449d2a43ee7aa896e87a3234abcf10c6399177d90f25deeb107ba46728988ba5cf258a1eab)
(k 0x57a0c20d57094dd1b45c274b14795255841adc41a4eaf2ac937e9e62c4a92ac938488c906af2adee63))
(k 0x4fc5ca95253928c2755e589d239c645793e5b952fb24c45e0a97a1243d3d3a442517b08b297c2d567d820e070d414e906d1f9327d8b23c90d45d1d85cf55e7f))))))
(b 133
(b 111
(b 109
(k 0x1ece923c4360698942899312853d1c64608750cc476c0c1ee63132ad14318a64794a10740e463da6dd333)
(k 0x633dc831b43c9da4184f4f2339c46144d038394a7ca7c1c4f287a2620e46ad497989d27ca06b7))
(k 0x3f49f0b241a2ce30f093add194f4773889f3f465539db033e4116fd41d5e246a7819f20fd98c3d133dce908d83c0cf93fd6e9b08b388aa548fe768389627eb1c9f19475134555391aa1))
(b 109
(b 177
(b 111
(k 0x28afd48ced484d941c918e284a42a79da6329412f34d14d97ea129328a60a5aa791e979b2226aba6e46e9)
(b 105
(k 0x11f4bd277ea5a769529dccc424c6299164fa2e9dc8c4bdfa9312738a7a298f68cc14a7a66a2a32e9)
(k 0x23c4cdda969e2919fa268f174a6c8b0c79095ea51da99a464893e7492621319244b53c431e66ed0759996a4fa4f230384c6b799926fd4d82de8b074848b3b418e667492682b1d9a71)))
(k 0x4647e8fd14c938ca2e7b9d34f42c18c938da528b9ee9e8f7244f1425176c896b047b45dd33105933428afd2ecf4913a49d3c4919d2499ee1229b24c8b7ed3df69da4ebf43cab))
(b 113
(b 177
(k 0x55d04ed464155827e87ea3c7f45cbc7e87eac455508fe9d8ca6686355c848ba4e79a124f84890c551cc8b769d29b04f9c6664ce32749f707)
(b 181
(b 123
(k 0x20c6d25c531ac872a47318c7f2145063e8385341e3252a120d283424a50f5fa87a2c23253459fe559d21fb272ac5322d06c1)
(k 0x7e7098e9b18d0f204c127a20d211fd1643c636093e3ea8426dda20d824f9d22c94a161248b33d3a60eab))
(k 0x41c8b45c459364f89b9e8fe3ea84651333f6c63f4c125e9ebf)))
(k 0x9893e909da713dce924cbf0e994b049b2943f5171ec8d978f914c63909ee1e4fd2442628b7eb851b21ce95f87ba5c0bb21a78f69127536b7)))))
(b 167
(b 137
(b 129
(k 0x499e4e9043c2d224e874a6c8f2549d24c1952b2153aac27662909f68c8d624d053dcfb22e7bc2e1e232931c5054263619c911fe33a4c9d21dd2b1)
(b 164
(k 0x232a52ac6d2541d2a53d8da3196a8906d5594a4a9a44aa9c23ea63487dc6d0942d273d877284b52c46d10399a9e9a5d052a9d766f0749ec835596307)
(b 174
(k 0x1494e9128a922952948b04858f1916477508e23e956b10934a8b24189e8d8ee11b49a553e4c962bb2d49ca425d91e24293a7a2a4a84aa2c9b23c2eebe4a87a45a4e4ea7)
(k 0x17649c6d171e6749ee93829aed2a4da2ea72d4bf10b435166394a5893e13b3927d0b5596a4144de0a9088712a849d27b1b68a20a7b93aad1942d4f07))))
(b 129
(b 115
k0
(b 109
(k 0xf32901d6b27b89a4e929f64ad142267b96a4e3c874926559ed4f3043f1ce8b1b2663ca5698a1e8c8e67b889d3dd31514f4166e76a4e39a1a7bc844f6264251908f5dcf4f30b)
(b 121
(k 0x1271b4fb5482884d8d4f45e16478949e4e946e5e7f21e10d3f5053ca16d746d3e43d2946c95509324ec844980f4f28b06785a36938d6935090b04cc2daa87841c2e52794b426f1785ba5524a93abf)
(k 0x5fca4a912955c548b2dc9d07e9e44915461559125096e0b7399e4fb4e9ef210954592e4da7a8384dd2eb19e4e95496e55bfc26d824581292f92f375f9362a9e46d43d5221e849e5570b))))
(b 179
k0
(b 121
(b 109
(k 0x9381a1ee14c51905f458e63f8ee425267094a74afccd06ca42fd9e97e3f51398a4e1f6fd818425267b14c8f48442527278ca16a124e95)
(b 123
(k 0x879fa8c9468b04b51341b5c77508e6429f68c9123d9324e8366133354d0f38489a5a70a830511785ba5527bb049329495)
(k 0x25285a851908f96a32227057ecbced0a5769fa3f8c66084fc652d154c14148badcf75084fc652b21)))
(k 0x20d05294a9242b12151542ced1194488dc850f3a4e15f9092fd0f4644867a5fcc50b5091b49cc142d17425193a4ed48606a7)))))
(b 155
(b 164
(b 181
(b 206
(k 0x2ad5f212cc20d824d92ebf1364196a39820d2eb32fc9b2d441aad02d309b59912528e6878e95f956a7)
(b 89
(k 0xd350c7b18d831498da3e89a6ae94844c5565385269ad359857a0c9b5fa33332329b8a698c59976834663e11f2acc64dd04692ee4e8dd4c2ccab2fda65da9690845afc8f4851943f0723)
(k 0x2fcda31aa6af294b329c579362e94e1072729c5d5f96655d7d1d48c0baa15f9662fcb3538fa5599e0daab2fca72cda74d)))
(b 177
(k 0xff245669c9633d224a12ec4e56255a8a5d85ad4d332adfed313b44863a266691c845362a5364255855c468a2435f939d2090ad666533a676a7)
(k 0xe25f840ae29b5994253c4c4f5fe89859ccc7f8c9f23e4a51c4a190b3c1573148e2a8d88ccce12afa7688a2687867c44c72ec58c84ab7c88cafc9d2c49f2d498a72ab09b25e624facdfed3)))
(b 162
(k 0x58acc13f054ee32113194b61655a9cf94dcff0fb4fa2a819fe09f8dbed034dadc0838293ea15d95e4aa06479564d91b42d052ad4ec1)
(b 174
(k 0x91adca12cc8d2fd0b10b459269e93e38aec4a6364f8cf8892a45a0a2824fca51931c8b7f90545c236934088b509363692b2996809b6ccdd2740ca616d3)
(k 0x2432312d50a068599f05464d32cc0bf96a44b17da328182867afb2cd0b2fd760815aa6ca12cca520d0567839d0d05255a711))))
(b 162
(b 147
(k 0x13f0748bfc465dabb2dc4ed3a48859a451922683a7d297f976c90918398220e855793a8a97e5bbec19e0e5d9464c8fe4091a0fe4db04244ff4dacc991e41e4ff60aa4a10a12a4995faed92639570b)
(b 124
k0
(b 119
k0
(b 143
(k 0x2cd034652f2ad133e4952fccf023eff4f99e9140d1531d6707047a84894f922a7a9c2369f5d8a2a441054699c7b4f952bb7d8b1a6e4ac1d4f2ecbf7f956c9)
(k 0x82a167fa0e9f2327fa469f8465769f8d89f23c7f26e16ed)))))
(b 147
(b 173
(k 0x3656664c54918a7a3ef75796a95a1e8dbfc0916a91eb1acdb258e36266ff41d5f21)
(b 177
(k 0x2666ca0eaf09dbfe328ea8a83992276af27ca131d7721)
(k 0x15e837fa5c9d5147346d0f24248825d372112eaf28dfe5f9528a818d5e8dbfc7143c41afd433dd77190c79097626c2055e7bafd211365fa36639e69588353642b37f893cccf73660f13)))
(b 143
(b 173
(k 0x242bf24688c3c834ccff42c53d43889fa2c71f1ec9b07f59936909534f0fd18d66455428f998b352c4c5664aa332124285a9e46d90a7b18c71b)
(b 109
k0
(b 177
(k 0x19e7fa1f5341cbb0bb419525a96220c20d1e939fe9133cb159b642d52a23c9541c3dc7340921488aa9b59976c7)
(k 0x20c91254bb3e4c759a1f2141c16695908255665294255a37217c846e42b383b3cbf17e1229b4f4bf185074c4792ecc70bf3ca426386cc85077ca629ea05668784bacca3649570b))))
(k 0x318d639c8c9f0735896b0f22cbb0ab90a5a8a90645a22950bb4f8c616396cacfd4dc5aac72741962244b32ecb109b48aac5593648ad5eed91024891e50932449764a87ba6c951b4771ee631ed56c7)))))))⟩⟩,
⟨⟨(b 194
(b 102
(b 179
(b 202
(k 0x1875dd315fc4acbd151fd9f5bd5f55c0aa63b3aae12e5317c7755c953eeef1f085e4dd671a4337)
(k 0x48b8cff242698c3cdd2f47dc67ca0692aac324ab5270ea5abf0b04e95ac9759a67cb0c514e3a5a367f80eaaba2d5ce38f829f0f454865edf1d690a2a7f9c63f95aa3859b8cd32ad2135cad30e6e9f))
(b 169
(k 0x1667d95ed728cdf34c3fd0b7d922649a6bf33cc33e4c7)
(k 0x30c1fd5699a9a6195ac933c9aa7e649d6679be6998690c0c72986f90c134dbe7195e598eb44d9267bfc709ae75890b252292829e167fafdbe7c865acd3e3ad86fb)))
(b 98
(b 109
(k 0x46cbf1248f42d030329d4cb55b8cc73ec28b1b3edbe2432f2b4e38188f2fcab85b84f50ab909be89a4aa7a127a9f641ce32b616e5)
(b 104
(k 0x956999272ac469869b8cc33ad2183a1e7ba06859f265aaca135c979966f9c269aecad)
(b 129
(k 0x28c1d6bf85a0e6985f1dc6718dbeb127442ce2ad1fe729ee84a06859a60fe318ef077192f4842f2fdd6ab)
(k 0x5551562df34c2ed4af538ca12b43fccf6f95a71942698a7b4d0b4852f4fd03274ad1073e5a665b8d56e5))))
(b 112
k0
(b 74
(b 104
(k 0x2ecfb484393e46ba3ef734c3263e5992a70abe659be69a8e15e5bb24df1c6699beab0df4aace6f0713783a1e20e9538cdf1c48f40dd6699f2c3)
(b 100
(k 0x9b92ab11376f8763a9a6bf2448f083c7cb16f9cab32dc34ce347dee1bec3cde0eab)
(k 0x9baacc3254a706fa560e20ec130cdf579763fd2140d2f2546999e619c6abc1cf955890aad0b3dcc33ecf538d4e8f)))
(b 82
(b 104
(k 0x20e7134d211fc1c4765d9a69507f0be0ea7a7e8facc4bce269a3c97a0e1f73f41da6a5)
(k 0xaf4bc20f376498e698c911f839f685b7c915f841d7e72a42df245669730c187074a841d46d760a5e8f2dc1beb1729223b96ea5))
(k 0x29cbf2dcc33244ddbe709a67196e972ec7f24238a0e7f9c6578e33854e41cf93fda634ce15d8fe9f0ab7296e1cabf29d072dd2e4a98653))))))
(b 124
(b 102
(b 180
(k 0x83e64c33aca30e559946788c6949c285a9e7de0c4a55611d3fb24df519676b0df5f9c65eceb4cd4b89840b7c83244a731cc33ae0e3adc33b)
(b 192
(k 0x3fcb330c2cdfe879eae72be102ab28cc730ea6a38729d6c931ccb9dc4ce119659bec59855d1cb352cc64693e5184fb247717c7330e7707)
(k 0x3fce33c4fb2165994683b9c1cef33fd079d93f664fb41d1357d4719873d3d831cf374fd47319c31b)))
(b 90
(b 111
(k 0x1c71f37cef0ef82bc4c3071bae12909f27fa06829df1d09bc157e618968485fbce771308fafd927599677bdc6486bacc8d849e6959be2750b244df1bec3046b0e76198c67bb8e3f07)
(b 117
(k 0x319dee763c84f92dce31133ee3e84a9679a569da528e91ad737c1ff1f4c98e23e4bc4c8d2449d6b9eebf09d72899aeeb1abea3b32198c71f4950b415096b9bf07)
(k 0x27495384f1234f70bf6b9de4683fa8305709eea1011fa0b5d7efb234e350adcc730d07)))
(b 74
(b 96
(k 0x13ad746cf3485073dc2be421c74b48513395565894f090754855e1139091ad7395666f98615f07484e55594f1f)
(b 180
k0
(b 104
(k 0x41d92192a72cd0730e0b373dc5ae42839be39d0757d92a99ee61899c1cf7415571f)
(k 0x1bea72ac17ea72dcb152d6b25a67373dd47078c847539d620796f9aca73c4915f93a23edf35d665b8ef175291378da67073dd5697))))
(b 82
(k 0x5fa0a9723ec64b50d3f3cd09084b5c4b479e60535fabc1b254992c4b7234a38fa6f6b0c38392e5fa123fcec649de5fa12f7)
(k 0x671b03fc2496a9a368f2fc16f3754c8d039e6b5a5c6f883d9c8d52d6b8f8fe9f)))))
(b 104
(b 192
(b 179
(b 117
(k 0x2675f525675ed4750d634ad211636bbdc2429711c75275066284ed055d4d4df398cf3b0d75b9ca1af778a9a6829be06d58b9ce54a9de7b)
(b 129
(k 0xa398d4b3dc419373b16752d267be4d2f063afa9613a56a0d1b5ee763b2c6829466183cbad1538d6e7321638cad8d8c641a5e0c75f4de0a9583ad8653c56c61ec3726cad20c9719e6777)
(k 0x1ac631cc1c679559224ab2ce5384df2c4126e329d0b32d564ab4cad2dc2ef155592ac3)))
(b 159
(k 0x2cdf72137c3ec8d2c642c932c59a6c485f6a713b4adfed3)
(k 0x3cc750585889bbdd65896e6f9ae196d33bdfe2ecb729646b5ca713a5bbacff2c5f6c9384829c26b9d68aa1e7ba263bc9b7f86bd74eb3fd214cdf719090bedae519865d9ce6f9a6f5)))
(b 170
k0
(b 159
k0
(b 178
(b 204
(k 0xb169a2af13ad192dcff3e469b84f51c26b9ea9794e0a796b2c539628abc4d764b9c3069d989ae0b173b262a13ad73fcb72ad661a6ab39cef2bc3be8a3cacd9707)
(k 0x3bd976b8cb9cf13d4eb474e108e529ead30f543d15bf91e0d747b9c58b4cb729ca2b24e130e0f2f))
(k 0x11965bc515474df3e4e33d4b738473a3287895325e25b9c22ccfb4acbba3d15839eb2f0e7648cb789c25b855902df274d303dddd92699ea7c9ceb33844adc6a49f278b2e0f37)))))
(b 204
(b 179
(b 180
(b 98
(k 0x48706aea3a989934b0ff6f95a071b94aa4f55ced77)
(k 0x32464a76599863d9c6bda0c6b35c5b14d331bec185fb7d2535ec6b98ab37e768da66a518c90aee0f77760ca7204271dec6c9ae6bd83ae827184caea93879da3699a6c7f))
(b 159
(k 0x8324cab4cc242ab9d8f6998c685a5c2ce66ad)
(b 117
(k 0x26c6b1cca513cb718c0a681259065ba5c7f10b17a4a619066fa665b92a7b)
(k 0x1de739c6c94cd2504ec14b7649562831f42d3340cc429ccf2c5be558952ad866b96e718bbb7c8330c8738d3310b39d62429465ba041ed5a559e29d2767364c544e92a4d9065296e8595e999c6cb))))
(b 159
(k 0x24b1310b4ce269aa522669b73bfc56a520ad649c6eb4862622ac937de3093e52b)
(b 129
(k 0x559263fbac5f9970b46cd32426999659bfcef1be829aee73d427b0b6b9be77884ab5213cc2b4ab84a6c7f3bdd6146d32fdff130934549d8d84ea2b45564734a50b4860a56844a4ca31fca74a612f1)
(k 0x32e16e737ce13bc1b5ae7398e7f86ba2a9578a3a18ed73fd1d59bd4789ea425c6759fe67986b7))))
(b 84
(b 180
(b 214
(k 0xd331aacc53d4bb1cc1ee419542615896628d33997653a947f0eb39441867074856b55a6c589924e9426394652986154709ca718dc331fd4e7a878a9cd73857693)
(k 0x113aca5a94a6cb1484a52ed193d4c32dc4b5e270a664d9be2278772a9c24c9b5ed73a382adbf1b5ec9b20c1c71d455568ca4b879d87b20c9b5ce6707))
(b 192
(k 0x83b24a70d3839eeab35ca3284c720eb709557e0ea58e65dd4b72a7e8ca4cf5031b94c38393a8c942519767a873b1ce13d4e553a3c7283323c93839c2619ea9b)
(k 0xa1254d31215891a69a56c926c8dbd42969395ac6b3a86ababe7b831a3e664da77070fe4b91e7a9464d94a5b8c934cc3274ef294b7829567bcfce5)))
(b 74
(b 180
(b 119
k0
(b 102
(k 0x41cc94cc20e916b97e37dcab3072afe9671a4270a9cab)
(k 0xe5090b4ccf72aac91464c32bc2ae422fa9cbb3d4485733950761d921ca7f324ff2449d2ed567a8196964f1248f1075cc5eb5a16a7c84296df5f97d4e93)))
(b 192
(k 0x1071cce52748315c37dca4e95e58899b4d4e619768f04bb262670a3a5b9ca0b14bb24a72ddf61028f25c47a9caf2de0f4b)
(k 0x22b0757cfb2cc9b2dd3f0e73268e539ea23e7f0553c4d8f33c54e5895653caf90e5dd36598f64bbcd476496e83c6c4993618e83a9d1e08ee1d2a7aa3e0a5bcbce5)))
(b 214
(b 180
(b 98
(k 0xf2bf17c7f2ecab0bb2fa9c6f0ab6f9ea37cad2ace334dca619760814197650956bf1fd9214b2113441324952848917d4e4f)
(k 0x1ee1d83dcaa4884d4a5d8f7569ac176f54a9661d96e7329cc91fc28d924a96e14167adc812ec5bad69d8e533ce37bab49e831ca3c9ea408de3f89d97d4e9b))
(k 0xa747a4d4f2dcc90afb25264da565ba661278383bcce507a89ce6338d6a986656854cd6e5254a74d816697839925bcec3341823d4e5f1acab2547349c7cf7))
(k 0x11b078a9cf625b0672a3d2b1fcf712695a66106a546cc961c93979ca2fc2dc9635a94a12aca7072afca73d4959d8a2bad054865e931fe124f)))))))),
(b 184
(b 127
(b 170
(k 0x4a932378e6b5284a7033aacbb4a8da0e27e99a5353a4e9312144cda1bd4e1f8c67ea4e60a6c5da2c1b53639916a5)
(b 178
(k 0x5dcc11fa041eeeab529424aa9cf745564f93348b0c14199a2ee39a9c9552c9cb5)
(b 194
(k 0x93559dc9b42c872941dd52296162551f5a82a4ee4394d9b3b0459cd9b2709b3f926458e605ea922cce5284aaad2b2950f4f)
(k 0x4f53aad273f44bd3b539ec8b0473955650966670a725552529162556a3b5076687722c4ee0ea78f6939fa952820a6cd0473d8fe27aacfd89a9d2743))))
(b 109
(b 216
(k 0x21aaf384fb0e17d90e9318c10f0d3eca57292a8a94d40cfb709ab23149256525794af7)
(b 196
(k 0x8293d1f26c0c7231cd0ecd21691ae64be0a7e9eea5)
(k 0x12b054c4fd42c21b253f4ab42d0fa1a620fd7096621c5d5592b4541d0f829ec4d99a438f68790b21ca59193e0955593e9b2d5ee2ad073350b0a57bc3c7b14a5ab85273b)))
(b 118
(b 99
(k 0x277212bc6d24e9d04f418eea78a7c8ca620e7b9c461204cecf11d498a63990682a4e3b887ced2753deebb)
(k 0x2ccab04fd3dee82cdd0f1264099a4493e4ea1c29e9f5993ae1085d3646319026093e4189b53c9f7ba0aaf))
(b 181
(k 0x384116793e936529ccab15e95a1e22d4b232cc83087aecf25289f22ca557966f7)
(b 208
(k 0xab2bacea1a17745829ed233dc27cec4f916608e60e69f3dc835d93b4f)
(k 0x2fc4eabccd294b30a1bce4aa78f25799a70aec12abb2764a5094a598a7966790f6949c266895a7aed3e2744f50c9348d5751))))))
(b 178
(b 196
(b 124
(b 96
(k 0x732bcab0433d95eb5aa67b9768329c95b168caa663)
(k 0x18d0e4b916170634b90f371cc2850e398bc2a516788e63392a4ea823d9fa5a97c578be4a9325d9427e8839eeaf2ec814a4f12d427856ab9ba5e83))
(b 174
(k 0x13d1772956c5394a4b96af151c4a54e9b93a0f7316391618b47ab6b998d5f07070a5c952d4c73184a5c2a3dfc8f4dd26528af17d7f3348f4dd1723)
(b 129
(k 0x7fabc9520c8713c20d5e87a742ad2e5792a1572347a9c15f07419e25399a8b2ec2ad2e399665d91612957a2c2bdfe55a5d0737)
(k 0x15f2535547504e14a417d6a529164790f66c8cf11fe5a869aacaf2d53a33858ceb31d0b41abc673c4cd45843c8cab2d4389664a98c399264396a4a87352cdc66a2d4f07))))
(b 96
(b 174
(k 0x12912e539824597606391d158f1f50c0f9825d92a339672f)
(k 0xb308b9f84ecc51f57cf351d3e63c652f09f29e8a94a1e6390b47d1674c1c53804ce631916cd2ac950738fa7e8a7c857cfd1f85c8c5395e74853a7d413c441aace9a29f24fd234bd2b3a616c1))
(b 86
(b 204
(k 0x27c3c4ba89926c91e2fd23259952529567ec2d293e5310ab4e841acc954b8e63f94a6384e9c6ab074c4d415597e4ad154e45c1c2ed2a5397e0f307485134c50b3e556c1)
(k 0x47cc93cd2f2cca505dcfd3e85c64182ab052a9e5e8fa7e8a8598e45c1ca28b1a0e4ad163e528296eec742c8b304952cd213ae5efd))
(b 76
(k 0x256c93f413e9d2d68a1068711c5f2558245cbd191d29192a12b457e8eb27c73254b5609171f)
(b 104
k0
(b 226
(b 66
(k 0x12f0c91cd524992a419763fcdc8709724cb521d4e4ac8c217073c4cd9ba3e8b053a4c8b2ee6ea1a3efd0f347d064b9167490e12a44aa47f204a10f15092a8b21c1e5564a9425da0e6ec1)
(k 0x17aa4833f4a51fa8f8be8b))
(k 0x2cc9532441d2e4092b3704bd154e4a9f243c8c5384dcf2634b9f243bf44dd2e4a8e643899254bb28506c1)))))))
(b 170
(b 196
(b 127
(b 193
(k 0x5aa6c8f59bb4a12264c91e5094ae52ac28aa58b48f7e9369b9ca8c8de95055a6c954cb041d92652855c8d36609161facd12d193c51ea7)
(k 0x3041770b2d67eed464e541cfd09b42cc14595626c9d22d4eeb))
(b 113
(b 96
(k 0x30a2c9d1fa71a9c551e47320e2528b2751929dfa89bacbb0ab75a3b0b)
(k 0x6f4e8e61cb2318c7353a6c275d63997671a0c3c9362d96a242753193a6b94a1c6e542ce60739bb8ceb33c71a7506970a54b82fd06388be4d94aeb33cbb7e86d0839bcf507466168b))
(k 0x8b2ec3c54e60853d07157ea4659a0e8c84ead45f05a9e25f53a6c93064a0d568c96a23b0b59a5e6e7905dd16065593a8c8ed1765abf4f12ac4d96a41b062a9ba0e95)))
(b 181
(b 204
(k 0x47582792ec136971da831fcf25d9d2528a7458c11665395e973a4932ec5395e8b29d8c136c7769565794a7e9922468c9e4e34bd3c23a7976a0e64a427182f94c7f24c24c9e3f92e5b2954f3b)
(k 0x53e3a83a327eaa6b79830d48d0f57c53d5e53c13f1db494ae935cb33e6473f))
(b 193
(k 0xfdb7c7d3f28a79a7e2ac9e9065992afd2d63e94825dfb1d304a72bc954666f630b55ed3e9fa4663aae79a968c90f29cb32eca531c26e1eb5768a72d50f5ac95575254666f3b)
(b 187
(k 0x7ea55e674d3d774ed0f0b553cfda289529c8b55d4f63a76182ab74a1f1f09d5596a8689294aa727cc112ab5919e33f)
(k 0x9b853e6f1343529295ca609d33f156869e641d7743d1346421ea766aba559933b0e5899927e93a45d3e6e1ca9caac305564f916af29cb5545310b5899fa53d421cacd12efd2d4ab3055f458fbacbb)))))
(b 162
(b 194
(k 0x5dbe69e9f2ace3335070bb4f956a0a6e669d6ff0eb52d825394f61d3b9b8a7d256f7687324c9f26ca51827698e53a3e7f0b)
(k 0x1829f2ad07060aad8eff29c4ee82b1a4a7d8bb4950758cab1dac73adfe9f84fb24a73851313f5267689abea6a0e8e9fe2a4ceed04dd25dab19c20ce47a8e3a1526783b06171f))
(b 174
(b 196
(b 194
(k 0xaf14e43a6ce142ca50af949c285a2c252ff9a916a28a291eaf284a77584db54af4a6425d98c1ff295166a6a84dad4a1324a5759294764293)
(k 0x8b478ab60a0e4b094acd2e609767b0afa694d0ae530d50c16b5b2ee3a8383fe5283ddd4756cf1b188ebfcf1386e693))
(b 194
(b 226
(k 0x10b3fc8f15e9b88b0a7a4d14b3182bb8a8a4a6f4f3e4b385855cdceb7f894a6c8724ced2be4253)
(k 0x1e65e8ac2c9d2ed393fc2172fbb84b94ca72d4670af85bac93a7d1429f1f7594f85ace7da7231d372d49f21c6723e436f))
(b 98
(k 0x10b70a964a51531ceb42ec69099c5594e75b0e5a85999e1627cbc4849e167153fd0b1774b83e53b1a9f37)
(b 210
k0
(b 226
(k 0x6095f4f31d290c73396a4e82be1a3dbfcc722c9d4552e75885abd1509d5798f211ed831f0af4596a3d88a9fe791548b2752106d5992a5094a4e9ed2e274792d4af2ed8337)
(k 0x2066e63c556f61cb54e44b87e8fadf2152cbb4bc324e15595e28b1f86bac4357b8fa3aa5886a5e6e1aac15be5f0b))))))
(b 182
(b 90
(b 226
(k 0xee970e594a0e42cc949d074bc5f4651f57a2cbb121558e54844ae0e27a4eff2ed5eed07198ee55592a6a93a839025d80f46147b8c8b1e4c72ed5ec1)
(k 0x4f33c971fc8b27447a3e9384bd3d3b49ca99bb24c713767847bacbf19cc745b949d8952bc814ba7e6a8ff1e616ed093abd29284bb2e893d050b4083cb25aac1))
(b 82
(k 0x14f769454f8ce60a532141d154dd3f38c11e8b5798e769664ee6f0b047abd37536166aa5210f51a3d294fd3f23)
(k 0x85e74c122c609165490f4f29c21d8245c9c5495ea294e838fe948255565d9aca73351e9b90e152671fc519525395e8b21ceba794c9f)))
(b 164
(b 194
(k 0x29ecd2d4f90b537a4a9ba1e55c55450e611e3a9cd5e66aa6b1899494cd63a1e26f2120527515530a69543d6aff3ec4d55e559aa2bc6f5350f4ed273563a28caf2ec792050f2ac13d76a5356930b)
(b 196
(k 0x26cf93c50341c8f18c53d614f53b8589bcedfe0baf10815aa6e4ea2a5d9164d9825291e87bfc25e6e7f9168794a43caf5dc2ea683)
(k 0x5754b0253f19cc13844795290982598ce4e9774318c09dd2d4f4bbfd3f08b579fe5d98233a1f0b41d4c2562a8797653d3b1665595e4794a54d8d0f305fe9fa872b)))
(k 0x4aca72169baa652c9d43ce33acff2570b49b244de86b1a562a683859fec1055b1d265a9064ddfe26e49d0e1707))))))))⟩,
⟨(b 196
(b 74
(b 170
(k 0xc7298ce17a4c3f15c9b090b552a719a663a5cc12e410a815ba2a699de4e8df60840da6cf38dca87)
(b 178
(k 0xb370bf4cf30ceb3c4b738c719dec1107438ce4192e26e9d7799a759c6db)
(b 194
(k 0xb9ae4ed244163091b4a61da1733a4c85304570fc4ddfa8898e7686e9b1ca6798e7093a719a666a5c909c669a0e34d0738cef30e228d87f9d6db3bcc3485fa87)
(k 0xb34ad091da13adb34dfa71af51b26c9745c0fd0753))))
(b 102
(k 0x12aad0ba4c572dcc10e17e96e728c1439a64992a76842b84e3254cf31c9721ca7231b272a2243871a14ad3656e48c9709ca502e9ba1248986574a843b7cc331d82f7)
(b 90
(b 124
(k 0x83b8cdf36c43afcc71da8697a829eeef)
(b 164
(k 0x9d38491214cf41cc31154a8daa794ad3)
(k 0x3dc7285652ace6d93c435b683ae634d07384b738e0ab387fadcd338cef7bcdc829ca4a8957798f1104eb6e825999e8a92a204e515a9569840bdc6d53ca536ddefd)))
(b 98
(b 228
(k 0x4241fed372a0e8d8cf2345d3704f6d9de15a9536cb533cc725ca60e295334b3204cefd)
(k 0xcefd2545341d111da81059a95b64f26e04f4ac24f721c679189199c95336221ac651c46d24269b94278ce81295fa0f))
(b 92
(k 0x3959e71414d30d31d8d6304db3bcb533cc334e46a9a0a43060c84bf3be465306fbf4d6298768892a83881698d3205076d9c6bd)
(k 0x8290cbd3b42451a839de204917b86abbcbf30c2057ebd54c3bd2a5f96e72bdd5a6b059a54e516cb7305ee0c177a426b41ced16ef734ca9414a697))))))
(b 76
(b 184
(b 216
(k 0x1da1a6e13bc9504770aa6868da4c1b5a6718e16d96e8daf46aa7a39487255a67193e5bbdc3bd6a42869b949f5c9c60b57fa16d33bcbf7084fc5ce31fe3634ce53858f23)
(b 206
(k 0x1e7710cf708c5b18e8304ac8cc7669e62990616a9546cd913c48da6c1b1c913b834e8a9538c36d6259b851324440b1cd923a4c0e13f9ddb6639debd)
(k 0x415c71706d8bc7092a4f91c7722e83b952660d0c8311395a3a83b06256ef82870a4ca91ac779c249a16292d3639dc870c64f8fe70ae51b919ef77)))
(b 164
(b 190
(k 0x42c216bf40a2648b6d2117a0bc652cd264b8c6d3)
(k 0x4a50f36506a19530d0c7455de44c2534f72b3cc3909b72b1b6a28a4b4d138aa069c843eead33848d35cbf7f8676536361d773a5450c777d3e1610bb7a4c456ceb7d8c104c72fc6d499524bd3e4323))
(b 168
(k 0x54a7c9d0d35993a3b84ae0f774ed52db45420edb38dd286a862a60a7ba36c1)
(k 0x21a473f54f46c3ba0e3a5054f896d4d057e8db38d0b415820db499dc61952c12e49f43676096b4d8349a8609369b96427bbf4e90d37492a5e96a36c81395265b88dbf53f232a42428374b069f17))))
(b 66
(b 226
(b 124
(k 0x186df2abacdb414d92c4c70c34d90e638da59963211094da0e4b90ee3)
(b 164
(k 0x34cd913f3665289a470b16644d094552369bfc06d49b1cad25c9520da66b9aa778568da9320cb72a59e61c84eb)
(b 174
(k 0x24dcb213848791891ca55a6cc2410569b84df3bdfe20e5a93c2559e409fc831669721e423dc13d0272a4db20db72966930b772bdc82a4275c8d5b37)
(k 0x20e56c24f327e242e536e1277054a564a7983fda6db48424dc70726e128aa261ca5898f2144ceb414ff42def3712172a1a71870b6e0a1ca9341c8704ab4cd643ab4485ca7f26e1323))))
(b 206
(b 184
(k 0x2549eb52e4b112abd304f721c429c66798e83069ac48531cef2fc9e56842a044f5c2db44c8e930e3918db2550a679b23dd8e9b085a15a66a872a64b33bd8e3dd3d3bd1336d9e719827f)
(b 194
(k 0x90a553f3044b9c68590b45ca9c39fe26c771fd37ab89b60e7ee912d8798f09069a4c9b7f9d634c1fe1e5692f6f4fe42ed)
(k 0x109041d52e98ba127b9dc19f2138d0d2f5ca5b9e684863b94eb3fd0b7bcdc45d061be71b0dee5f97ac10e98aa16a1849b3d37909d6ed)))
(b 216
(b 194
(k 0x3946d9de859a7450b73062a6dab4599b6778abb94ed69bfc16e9b749de69b8c6796e609fa0c34a9027f305da43a132107f729de71842cdaff2c4e321dc2182ef3958f11)
(k 0x853b4c1069a14fe56a2243bf4e34343f4fe49815a9523a4c7f88d0c9707fa5dda0e531cdc7f57e2ee91176c95a5b9c69f8ff728b9254c73bcb72b622f7))
(b 194
(k 0x3ac33e7e84a0a27eed30617450b78a98282a12ad1b67783fa0547425a6609beff09b9fa0a708ad84b8c4a824d6797709022150e226d341cb54f4e3848839a6b524c873b8871fd7311)
(k 0x1830b41d134244c62a899e6849c6839832b10b6ca2a17a7f7fa12fd04b95b376d9097ea7e42d0738d825bc1418eed95a3a898adb7ce34fdef11)))))
(b 206
(b 46
(b 90
(k 0x212772dd0736cf31ee9f242242c7455ca709d62ddc677a162c7092750d6dcdc8496671986869b68b88bb8dd2c1091909866d9d6859c2ed1228797a70a167198f11)
(k 0x11115c772d484a1c36902438cf3bcd33b9821ca5716c43304b74dbdc27e77919e63fa2e1224081c729fced081178865727e60826774d90ee91236f92a60888b6c275b67291cfe52af49f))
(b 56
(k 0x1fc53dc2849ee9b25c9f2a42b49f1c6c13b4571fc8b826774d896e90c12149110cee2daf427d538ba121b7173dd0907f3ddd27f9c6e59b8ad484e1768db3de2283)
(b 90
(k 0x84adc13e1274b6d3f3dc4de2e4b93e86b9470a7e7593ab7a42ed1be61a16709b67484dba5c6c11be7799e879c643a163958f11)
(b 98
(k 0x13a136cf369662296c234756d90a368849d4e327ce5254a92226d6997e4f1ca0dab5889c66c9523952e4885f8dd3a77)
(k 0x8d34cdb18221a1cad11ca52a4e925c0d2e188888a54c11ddee4383069e138272327e608267721ced74a6c9f)))))
(b 216
(b 98
k0
(b 56
(b 90
(k 0x7193e973ccf74250d12b6ca429fa1286bb472a2a849c24098efd18f11)
(b 74
(k 0x17ee13a41ad828da7ca931cb92f4f7022c8d09359d27f1ee1b6448ec711b669b8dd27e98e97)
(k 0x1d2b334ccf31e467ba6c12311529824f8bd304b726c813dc9f569aca90d66da227693e60835e6e9b0ece527ced7483bd82911b57a7f)))
(b 90
(k 0x899a66ca06ed38d0b0c63faa7172f50922e76bdc27da6438ef6098f0d0ff8ba1a8a982849b2025ab5a65999e609ef371830db1bf418eef38def11)
(b 74
(k 0xf772a36a98a1244b31c46db8e466093a970bcb90fd395097b8ef34c88a04cf4a4c391aa6872a47ea22ada568da12095679c64121c810ca40a12609c6599accd30e467f)
(b 122
(k 0x95244e3284b32648d30424681569e67b9b21de8188877b5582872a41ad2a369c67287284e6b46c34cd6fd3b4c7408db2cce331d827f)
(b 170
(k 0x12a43a6c4b3949727c64d092de6e9f8e32fdca1a6ff2b4ef42ce39188121cad27e226b)
(k 0x3048896e7e9ca609acc72d41ad82889ca5ba1ca907f4fe468b9527690e46c3bcd338d2e42c81569ff2335896e927d63)))))))
(b 90
(k 0x95bb44adda6cc24c73cc76a0e828d91b2e5454c77e9c60ffc1b84d9849523650939472b8cff31def37)
(k 0x1360ad91bb50910b409b27193e9fa1224271ca5cb3735982f72a42b5da60936136f72949f25c772a47f9bba42443b4daad359821b4773f952bd))))))),
(b 101
(b 137
(b 159
(b 127
(k 0x90af4a93fc22ea37fa4293a0c2a62e7fa42242a15c9ea67090bb5025c88ba8622b5)
(k 0xf721c951beb0a8a2f4f75c90e254a92f4a52d59f1548445cb55c92eb1a4267bfc0855ca85ee86b8ce912388ac69da7e74a12f5))
(b 127
(k 0x44505254fd3a448d1649a12399361264d9fe9aa056a52bb4f1)
(k 0x42d426b0833595a2090e81294b93a47722c950917f9b622c853fcfd245eabf38c4990e10e813b4773f48b3c542399524f86736c6d27c8d14d661d2db5c822db678994b91dc53147425e2fd4452ab1)))
(b 123
(b 149
(k 0x22a8b0d55495454982eb1ca859d275a2622ab719d117a91685126439024597274ac43c50e749062cdea9d)
(b 153
(b 169
(k 0x27f6386a0d1115786a367e9fe338acc74b93be224bc8cbd)
(k 0x9ba12eb05bbddd68aa167fb050d46c215ee58c44939fe212f7475d688a368a85bbad0a12a45bdd62fd12e11d50a2cc144d0975a22425273acff44d113dcb94750a11690a1684ca562e5))
(k 0x76a160fd30b04ed2849163bbcc3048cc4ef86aa6829d226c24546529daef2e50930ce9919faf50a112e4dc4d1963841bf53b252669fb0d19d1d3a5ea58b94fb)))
(b 165
(b 127
(k 0x7eacc8b04aa1aa96a9faf5097255668a94a2426d35d525e9164ebb4136b591a1641848646fd415117ba1ac1)
(k 0x7fa224e9ee7ea0a9392ad73052142cdf0e9205da8883a646ff42d3e216f7415826d92ad538c26eb5759665c92a15ad5445ea2cd3ac3))
(b 193
(b 143
(b 102
(k 0xf775cdcf53656f57d5355d4351d3f46ce91da7e860c245a91639bb4cf37c1cd6ee991d3c2de2e7b83a60723769ca60cec7b9824aa2e78966073a7b1cd94dc95769bf27)
(k 0x4aaccf531c531dcc139409532ad59e18ea12949d2556e3dd726081d29f4898eed599c40c14a94c835a80a7637ea8633a76ed395665493b5c8ee7f))
(b 133
(k 0x3f64edf7b9ea749dab704aac56e16a6550cfd9492e1fa958e935254fd1d4fb474fe0939cd6e56bdd174db949d)
(b 127
(k 0x444fd2260a6b519cfd164fe9396e24f1345cfd4daccf1)
(k 0x94bdd173d4911177ea1237a760b993b9473425ee8d09188ac64190938d174453b3fc917ba6c2ddfa58a22789ea0ca0c2f73a4911ee889cd365c93ab72c5c6c3))))
(b 102
(b 207
(k 0x1237ab5c3dd033ed15429226b9b613ba1c4523424e971add0b3ac0ad91bd50a6f892489ae93a228585a8e64450a48addc6c304450ab572906518e674839623233a56ecf088c8c937699e749eec7)
(b 206
(k 0xf556966d536ce50b572b3d1128c3b5ea759c641871a14c1245d211571ba4ed44495364e6b723276a166c9ea888f744dcac7)
(b 66
(k 0x30586f710b9bbf4f54446798e60916569c6888679beff38cf54553f0df7ac456f23)
(k 0x13e88bdc3fdaa6792a1c6e94456e3b58f230e95995a8891660891ba48b20d115b848dfed5638fd46d0948ec63f))))
(b 88
(k 0x1caa119c285d67ab0ce337cdb081254ad299d2549065e8ee223235c8e6cf09abd5ae4e98e275ca35dc65c9beb3)
(k 0x7aa7c6d255ae729beb3091275c66d96a1ea06429ca589fe2227fbdcb11cc43652f56fadd0b3544592258a167595a4e9824ab0c12ad57aa16c7)))))))
(b 137
(b 196
(k 0x85b7dfa811cd152ccf116683a227b9e2952a4e31154a94271854c44b32c4fd255c2db0975994a0aed92553661bb426d6652952569c62927bc448b3f52938d72e5)
(b 206
(k 0x10b15a8d9d24a9c6db4543fd667493e869e6f50b33d493708b34a9ee4fc44204a15a97e52906398531cc9313ca520c9559bb484a2e7196a769ea0cf91ae4bd24cbf254a58893ee5)
(b 76
(b 184
(k 0x2e6e24aaba9ac8cfd62d053dc255267d9527198e72d0c2c5261532350912519ee4593e14cf74a872c8cf728c8b27d734f)
(k 0x41ced42d153d54f3f4166932b5da4f972a7c6ce50b3254bf8a8a7a86167fc8c7293e4aab659a9e9186cc551b3fdfb17))
(b 66
(b 226
(k 0x85bb4e33fce5414f510b76a0e36e0a549eb370ff76a16619be71c8c4d9162cd0545495569eafd)
(k 0x1feed4245aa0f053d41eb09c3a0b2303bad4b991a169ba0b11143599163de22fd1ee71a128592a45859bfdda569b27a8d92b4bd50d233d5fa2c4b92f4a92b4b5166439ea6392b231267bbf6234f))
(b 216
(k 0x1fa7f36ca91cc9b3d51109b398d6529727ea0441a7c41a2c1fc8b508b9549624b93e63071b9542529724a9ea4d93e1664dbfdda1eea12949526ca927e223dcbd48cd918c395ef1146dfa2b)
(k 0x1076dcdc419d29f22c849be5a93f2315a508ee52bb41668aa0e6e82a46fd))))))
(b 123
(b 149
(b 169
(k 0x21ebc95498a3682a13293f511274186ed9194f86a12889fb15088b7d36299fabb912b3)
(b 162
(k 0x10b0ce449364ea842b61713)
(b 163
(k 0x87274a930c4355a9194d3f4cd37e524ea2e61a05131152197a4198229952a1)
(k 0x126ad4150f3cce54454537c1750f396620fd4abc4ed46d0f5081fb394ab95536fa271506b40a1e438989026b5293654872a1e81304f12a5430b))))
(b 153
(k 0x395030d08b72a127fc8c6324c2ddd685a0ef710b2ce4616e9142dee172e5255272dcc3a1c4424ef7849ca29926608933ac42d16888a6f73fcf54085b9cad93d4931374193649a5566fd)
(k 0x8156b0c59b94f13acfb)))
(b 179
(b 117
(b 196
(k 0x111959fae12543f5c2a19ee4ab7ced)
(k 0xe33d43d6466fa1276842dc26fc8e227ea2e5310579a3691829a469595247334b9889fa6709337e36869ca858f5769ee79870c4cdb38cf542cc305ba6ca991945499ee41b7e233b))
(b 125
(k 0x37ccd2b49d0f198a46b920c1c737b18e9444b92b67637ce348e4e9b)
(b 133
(b 196
(k 0x95088916e1529da7193a7106fac52a6307bc44e35b9529b)
(k 0x2129b88c8d433f50509b7192a2ad8c9d023ac6227a888d1d63415724199a670955497a2a49f5c92644906087111550b52820d6f1145cb93cce92a5373b))
(k 0x244a504aa25624d8919ee9b49c6371add0b274d7354c7))))
(b 207
(b 125
(k 0x1eab90b56aa84e32cc2049530542569664f9fcb70fd569da9398e4aa5a679be5b93a425274ddc61ee4fb8e22247113b5093a5ea9b)
(b 133
(k 0x13ae528c11172ad4b9919d2a108150a549f1aa40a2e519e60b370c8ca3889d220ce909d7a9c622e4315ca388c8d6e9b)
(k 0x38d029b31c7f28cd742cfb2c4711ae26a8110963a22f5414957096e4ea167d9c6294306e3889fa7aa6cad6faccd5)))
(b 206
(k 0x1bee16dacc7727c8144ca3354514ad769824e9c679a268b9ee88b0c445c28b8b338dd21c7113a48aa2e7690cad05767966719865694e46b7)
(k 0x899ef3742439c8c749ee88a462224120d6e1ef534441cd6e709fa769ee74c8c574f1ee167637ea2215aed33cb3284df31cf53fce34440ffa295b09b19d27686fa8e228bade4653)))))))⟩⟩⟩,
⟨⟨⟨(b 169
(b 117
(b 104
(b 192
(k 0x5b19c0954491c5f33a4c8125c3b0ac5da0cd108f339a27309d479a2630e134a0e5c8ca41d2a619de7b)
(b 204
(k 0x43423258666b8be5cb1432a0e709725ba5ea0a1a40986989de7b)
(k 0x47d1c23972bf856689ae77a1a1af8b2e51f3f1239895505f2e5c3254f473cc50d35cefc5cbc54c6e99a8e2549e2e55756d7751cce8892ef3)))
(b 89
(k 0x86bcd314253f4051f1215492e3bcd74c51f479f28098c6692652c444050b77a7a989af23053398c62395a0ef80aa50662833643013150d48c9142cd14b94a23e97294214f25fc2c8930cf737)
(b 125
k0
(b 119
(k 0x15f41c7d312e5332b4a5)
(b 99
(k 0x222e147c0f6a923dc22a4ba0e68f2a55e9109bd360297a3a8391d99a1a7d9ce09babe02ef0631ed2e88c7e828306779a3e9ba460e70124c8318c6770ad4cd)
(k 0x3348d28cb534cfb40c2fc8923d22298532156ae1))))))
(b 123
(b 125
(k 0xee73205092e4992bc849022c888a4c84a2d0148ccaa7085459023d94e22cb729d8a9d)
(b 89
(k 0x29c83264f913f48d22ef43cbbccc4064697a8e9f98a989d67db349b9aa809f61198f9dea770a270b)
(b 109
(k 0x1234cc1cdb27da670b08b7d8ca77a626aa449d126519aacd022ccb5546e122633724d2f57c9d92a26f1)
(k 0xc54c49d1524e8549dc7351aecb712342546529f61e25c9de8b1e28082e429e6a39dd52990a34a5164a9deaf))))
(b 99
(b 121
(k 0xe146ca75a4b53c41dd6a3d93e778a624af120c910e625a369f47cfc113297896aa3c2415eef29cb570c8cfb)
(k 0x23c14cef244a754b1cd72250927439adcfb204152a75c95a4eb4c94a0692a46849f6879deaf))
(b 93
(b 126
(k 0x328cd1b5da7c731fc8f22c8524c5ca8c9729421516af04fa75a68791a57a0677a62a718335e3284a3e98884bc49d929f2b7)
(k 0x203194c56e4f94e8495247b34c728caf3e45a8ce275253e4a98093e31c7322d1e2c2a73dae423c9619926549a21c6b71093a8849d5e263906bb42cf6a5))
(b 147
(k 0x22c91294334a5719e248adc9f2b4b528c22675489e24ca528d98e5a8f127ca52dc8b5189f31d02bb09f6888b10a3994a9f4251e8096a13e47cccb7165252d58aaf)
(b 165
(k 0x23cb954b1ca327cad2d4c52948d19481274af03aa94af9296a40a525189d404814352931d9abb09d5c886a758a989467c90241845ae448d8aa73e4812bd1ec3)
(k 0x9d62aec2956e5d932146bb23cd534cc7294cd204b7265f2651725b95e8f9a66a838576b94c5f223abb31caf29e1e71)))))))
(b 119
(b 157
(k 0xc3629764c86552a862757248be40e69d6693e528832e4a548df65a9e6d7062c8d034c5f6122b97ca2445df25c95a528a09ec834facc0aef118e6e19441912b316a43a05f2ab)
(k 0x2ceab17245432d4ab059c1d156184fc352f81bcd13172232bf2e49547cf97d9193e429e3256afc8161956eb0255f6bb449569b9464ca0e0d79bc24b95550712d398894849d2ae6f313ed86f1))
(b 109
(b 189
(b 165
(b 125
(k 0x768b1946cb147112327452b90bb639464e9b28f)
(b 132
(k 0xc547d5751ce74dc8744465aa6514cb5352931e269ba82b594591c9cfb0812757e5997621c8125d9701)
(k 0x5fc4cbb40410270966bf31e823a9469139c5fa1a65a6a4d5cf0b06a9f57265a521b27347870b2d8a68a7c4aa02709aab5)))
(b 161
(b 117
(k 0xa91ec5325c9314d4894a3fc4412e7b8b99a9993a5694b3723c405264b8ca9ba3e5c839478f6630224653dcdcf251ac2a696247871a2432b156323dc20f67d5c9b29f)
(b 99
(k 0x13308b47a66cd2d49d14765b1254a0f17)
(b 93
(k 0x519c2c51d54d2ecb1018e4e4f5882fa2d1113c9f6294acb)
(k 0xb9065a7d8a11ec75ca9a6a9c4cd16211e54b1c874059a708ca13ee14c4fb1cc8f62862a747b23c1ed3e459ccaf93e4eaa4329524e93f4798d727d))))
(k 0xe31dc9f30c8b12a59987072ecd516a8598701444fb17223f414c57e384cb31606858316267dafd86eb)))
(b 184
(b 165
(b 132
(k 0x2027324c170ac3f14d612cca5126c5)
(k 0x2cc951dca5314810e1599525350d404d50c525927133ac9425259a95963a98a579726a87e68a7c7393a40a2a628c604759b84951d513194c749aac1c4656297e55902c3))
(k 0x55c1cfb14cd149d0f44ce14042ae0e1671531cfb2266294a26253554b42e4fa5592b410755298a4a9674509138912328b35599b4d81961254cd0334f92665b144e996498e6a52a61ee7))
(b 194
(b 165
(b 126
(k 0x102972d49f174a324a8599a8b08fc95c2930479cc8bb7902c3)
(k 0xb522c37a162556a40838cf4b3669865594d770cd3fa56aba8e24b573648b8f829d8c4338e7e8f093558b0c4d0f4d4b36692a85c9cb7ac22cb3a2529350494a4acdb98bb71848afd5f01))
(k 0x65246aa9ea62b313143c9d62956939724792aeb))
(k 0x8f61cc4cb335ce71c3cf11022629d738c67591e71aac953ec9b9c670831ae5174cc9d2551b385ce80a4ab3))))
(b 104
(b 189
(b 117
(b 161
(k 0xa39951f2c68d8662fa428b9173146ba8e40a8656d5f8b9eca39b9e42c74746c898faaaa185ad1dae1a317329de951173d9de32b8416d8a318911f49519c653dae4d9)
(k 0x1125b58c8f7cb8458e3a47a0e44bccd9147709724a9e691a6e6cbbcd1))
(b 121
(k 0x35cf28784e8e6d75ca2e6c83d8ef1b335332d5174ab9c23e7e899f6619465abbcf911b3da2ab191ef3)
(k 0x95628409ec8f0735ca6ea69969158946e7032a1e3bb9ce35898a5187b28d72d33bc27572759f27799a569621cf1f3acf347902c3)))
(b 179
(b 117
(k 0x8d91b7c95ee350cff4953103dd8d2a61a164795ef33449ba4223c65141a49727b8f8a0cbd5b55d432bd3347d7751e62e7)
(k 0x989e4f36babce32c41e6ab495123ca167181128554aaca3255f27db4c3cd1e9289d3cc7155a1e3ecf13cd0f6283dae48f7c9d6c3))
(b 136
(k 0x1311373cacc890739e566ef314c32ace11dcf9)
(k 0x913b95659ddc459f2b90953e5a600ba55df3f3e576569126184abecc33e57220698b16e73bd2d55839e6e733cc4f01ca54e6b9599ec25abb7795e429e60c2bb2e4b32bdcec5))))
(b 99
(b 163
k0
(b 184
(b 161
(k 0x166b14fcc7344a52a40f6b14895e629673314a589163b95e54a6f170808e749599ae81a1ecd081638caa693a067498c74d59a42166854b552ab)
(k 0x1a7032ed211a290a328ebcc345c2639aa15f01434d131e4a7d88b344c70a96a94657a4682ef))
(k 0x2cc525127ca664ce32f313af143c793ec878d332e328a9ae579f625e8c9e64f45d1f1194864ea4825cf7412d63e7998c4b9228b9723f95a66cdd66e7)))
(k 0x295aec748b9c3ed1943c8952b4c23dae92abc879f26697247873a3d5e7595ac3)))))),
(b 174
(b 170
(k 0x90d141f6999ea6a63c7c29ab2a65ea63a8a87a2a1cf0f9a82571eb501995da2bba94b994d2c5472eaf95e639734313947df69aa5a142d137d359498f4f12194a6ac9a9e4d54fc18546530f476ef37)
(b 173
(b 224
(k 0x2e50a589a23308512d4a56a0ca714cb516a17a9e8f972630f55fa525c962a899e2525ca14a72c6167b)
(k 0x7ad36ef334d5390955eb1e29d0cd123a94a6a13242cd50b3d54517a5a9a23d8c729c1d3d1f099346e685aa32f0cf2c5ce14d39eeef55450a658c79ec532d49b32c63539f347))
(b 161
(b 212
(k 0x69a7212aff2cd8e6794f354a4f52a267894a54af28cb9284a56395a1dc2b2941ed2b2f2b54f0f)
(b 200
(k 0xb14f90f665365c8cd7317b9b896b998e831734d972af98cafae6aea1e7b)
(k 0x57c4de425353753eeec795dafa972950c53dfe264951dd4b4cc4c99e832957a33c2657a52b1d2929d21af87faa3770c73bd0cb90ffa8cdc428da5a932608c118c7f4195a53d3f0735)))
(k 0x18edb29d5f37cd53e53133c67a1629aa7384cb3461eae9de7acbd2121e5a887a9cc70a3e0e1ea2a6a3275f90b6d5610f4f4dda24cca48781eb75bba14cf57cf65a97a909a31d))))
(b 181
(b 173
(b 224
(k 0x1c2772bcb947d2917294a3e98a867b172988cfa88a6a14b132ce194a945f9425365259ac210aa1534d5235ea54854a657232ca11e48d18ca92c55f3d)
(k 0x5842ab3350e9a9ca4298a56948326533da7e0d2352ca685ea652f4a67a47c4a54d4cccd513d8b3354a72bccb2c54b77))
(b 179
(k 0xa2a6e6cbfcd5296a2a6694a7b2b)
(k 0x9f9ea0a777da47c9ec5894e39a94853d676e12be60d034fd5152aee6da4f232bb2929a7a83d7073f57d770831ee7ea54de5e7f8aabd55d29a95a427ada4ff0856a9fe95865a9ce133ddea59da4ee7)))
(b 153
(b 170
(b 197
(k 0x2155673a5acf3d4dd)
(k 0x133454dcac9ea9bd5d4f10f6e99e1cecf969ea19f373d56a157453d54f6528a9b96a5385667e53a64c52d5ea96cf46794e0cf5294eab2861e26a8529c41d9e538f233ca743aae6e579eb51))
(b 169
(k 0xa733d367cb845657e5b9aa8ca729da5270859b459f1d129324d5a2814e994daf2492857e599c2fb)
(b 175
(k 0x1699daaccf2cca31ecb8a76afc8d510af2496aa8bec2155eac92a67a62709b27d9bb07166264af4299e5896ae7)
(k 0x58ce52d43d5141c28ee1589b251d1d41d4548c2d68e4db859ef93752900ca6f53a64d12868a9c9ce7c93f29cd32ccb13e5bafb))))
(b 195
(b 169
(k 0x539326795e919c2132cf28cd38ecfcd948451d4e6484294b3f67a4259b9d29)
(k 0x5461ecf0a8c3d56c70db8390f545ce6cbfc19ed94fce173be50948439e1ea295e63a5269873c3cd34e5319f8516a33f60d4b4d642f7))
(b 202
(b 173
(k 0x1ab3f0cba8aa458966629729f98cd10ad2767e2eaaf1755797e5b9934d1cea136d0a0cf87adca9385a2830b7bb97a2e55214c83c1996b5)
(b 169
(k 0x13b4ccfce1067de69a70a2a97ab28ca527fa72e7)
(k 0x853752d055994a5a695a9c8f25ab3c6ca1e94a7e52ac45365270a1e97897b650f3aa9c1ee6a0f73541a769793609e8352b1c16703544af3266a67a6206db16ab639664a9c33543dce8cbfd1d)))
(b 216
(b 118
(k 0x1c321464ff3bc4853548dc3034a491a3a62bd421cd920e76a3a4ee728e948af284c5329665c865a54d7314a70f54ca8462ae67a314832856efb127739a68ca6a948a135d3d354d332cf92ddf6f7)
(b 104
(b 170
(k 0x739ea5799e631fc3f95a8315a689ea578fe6b0836497259a6a73)
(b 173
(k 0xa2d7d472a44f535bb9a2834a523145428a153a469ea7e6898c5997264a86cc82beeb3d29ebe94852c864673)
(k 0x659aa76e705c9edce6d9c2688e69dbe523036aeb3573bfc90a7694a468e9a2083bbc767ef5)))
(k 0x4e58e6790a31b9ce134cdb12d04398d8ea88ff3573bfd0948d293bc24ec73866a909b29195aa289ab1e53031ce6aa7e6995ef7)))
(b 223
(b 118
(b 161
(k 0x8329c9f224992ee1787aa84a733ceea39195c9336923327)
(k 0x246d12cccb156ef4a4d50c795a6e7f9f294c1c9914e9495e1ab214c5192bc12a7132e4250ca4f5678c52ac993bda6f70d54c9625b95e6b9666985ea645d35cd3354b731542fb))
(b 104
(b 170
(k 0x1eb3b50c3585e27eb71ccee1dc6b52d5cb90d57399267a7f37)
(b 173
(k 0x29a8355d734bd7b50c9e94e81a3e68aa27095194d7c1634d3567ea89ce18d75355512a50a14aa94bda21cea11cd4f47)
(k 0x39c8cff3bd3b4bd29053b24cb34caf1847377c1c4de0e97a5251d2db4a764fd372cca74652d4a52f3d854a147929c732c54ae7)))
(b 161
(k 0x11504193d4a5398ef74acb313f52aae31ca52e4a79da8693c0c3659e4c838a0c9aa42996396670be4ff)
(k 0x4a6429c9214549918c7567bdc639ff0329c90a2a9498e7094ea3a5e40d514a5150529b55e69a72a8b1e0eef))))
(b 101
(k 0x28eff48d1d4a473a529f9a609594b3e4277bdc17345679fefb)
(b 111
(k 0x83b3dde952cd091b667be42530925642699de73bdc40ce72cd8e6a96e0af90bdce74a59e83)
(k 0x40c1eaa133ed242b9d3d2dc36d66234b31d4b129cb707cc85c27ba0e956788529ca3275a6d113e5b9621ea9536d5e5189d6994ec5))))))))))⟩,
⟨(b 196
(b 170
(k 0x115aea55292e4c10958a982bf29cc927464982f111e45b1c3b51e528c64595e23b5d23ca6abc6f3c52ad7)
(b 178
(b 74
(k 0x1454958edb04a51eaf2a4b56db5cf90a9b9982969927ebc414d47e1d734ddb629ab3275733c52f51dfa42cab23d8213a40926fd2a5292d646e1)
(b 200
(k 0x12588b84f10c7b09c2599e226329b9b6cc909353a46459b6949e260972fd)
(k 0x1af2305d6d9ae70d34255ae7cb0c3c5b65a982919fb291b67e9263851122cc194946618d7384c74462613f6da2cfd788c34461a1fae12accd30cb519e460f)))
(b 174
(b 194
(k 0x1c2529024c97e469466b364b918c3861690a5a3193a53a2cc7036a2ae1b39b25398e1c2a12bca731a3c3663a63859db28f4d529275c293)
(k 0x8698e859b270a3c102e14a4963da1ac104a5beb3bb9e20b39a93b775cdc263a5e1e32950c8eb84ed4bd1e9318c7c9ae6093a7889d6391e106c12cc9d23dc2bd))
(b 164
(b 74
(k 0x41cac9317d6b23d5b12643cb3254af1fe87a75061567f9850b31d1f531164994f42d1e8796b23)
(b 214
(k 0x1530b58f926638e678894b5cf131d7aff50d2344c205a618259aa28aa0ca550c732f5c247a470b)
(k 0x42d4a47d4cbd29c730935596a339872308b218e65291ea98a9a3d7ab9838502279666095e4e92a6b96b534183d43)))
(k 0x304bd169a9a629fb6c619825598e4a9be64a1653c8c9894b5ea1a97ab607352ced2fa18cd2949356c1af214585f98e8ba49c25694a6cd3e4711)))))
(b 206
(b 184
(b 122
(k 0xab53b84c7274d720414cfe498e6378f63b94a48a54c9)
(b 170
(k 0xab254bf14c83274c70b54a9027a84e8ac2ba951dc564194a7324d3ed7)
(b 98
(k 0x6cc751543c6db1c2cde67c9ea879b3730775598e529b323102279064a8559ec29ca64aacc732748e13c73274ee6694ae1)
(k 0x1723ba34992546f2b41edae5f8a5708bf27ccd1c2a50955793eb9919cc83))))
(b 164
(b 181
(k 0x10f294a34091ed3474c931c205265494253819d7ea99194a39966e1)
(k 0x123434c743d253a4bf3dcf936416af99197e6b9c2f503a6c6f995863d1d0f919c28f84fa648133cd331def1522ab99d2b185ad4e3e798e686839d3c9349429ad646ff))
(k 0x89bd49f9ae7c839a9c9f85c8d033fd2f092b6cc927e2636dfe87bcc399924dcc74fcff6d94e27cc758cbd7ac34365ae15f2d2266d13f89a74bf474c743dea53992f7)))
(b 181
(b 155
(b 164
(k 0x9352d3754d3f13fb1a863a48152d43a684091e53d34b3a9c7c1568153f0647847d24a554cbf14d1d43d46182a78e45fa069b23)
(k 0x11e53a3e9ba9a49c8c28ebe1667b28e6e4782ce4b2f7a8c13e52b2953791c1424f064d4c15351d9b8c111eb1927238f8206a35d2bc23e4641b065efd17a89a3a29a4f94a49d3e4711))
(b 147
(k 0x4d50d3d43cdea29f233cd113f65a3d58e3e957131237b9fb1d3c444e0a11e89a8c812a4f1748ba79a227aa1ac1)
(k 0x3a5dad33c4365da7a9be7198296848ddaaf3a5fe879e2a3091bb51e54b1c91864aa4c1444fd3dcb38e828d525794a7bbd4b30f77a9fea69d281699e2bf)))
(b 171
(b 184
(b 216
(k 0x3857347412a8eb84e69fa265a91d63d0d0d1494fdea968811bd7225a812d49f534a31473f7089322d8f230b98e9a627ed34a93a7d98ef7)
(k 0xfd4142556a4998e5cc8c1271da19054ac2d52dad98ea38d651d73233deee6699c1c3777da7eaf9da89a1a7b))
(b 164
(k 0x6cc552113f7098e96a1e6c827dd2612d44f31e2b2b3d4f7163278e65e9ee63c349fa1e14f96a7e5ac55214a94f4b435d3e7313c4e92ab57a91528cc3639c323)
(b 174
(k 0x1028ea428993a968d958d2d2544f48cc78a8df4158337)
(k 0x9fc5409f5190294986f536e7e63c35213fcd94b470836a4686bd4fb3c4156772994a13f5d2acc13d99a13e95274ab47b6e7e63894982aeb8430652b1bc50d9bc14f7))))
(b 191
(b 184
(k 0x24b5f3dcfd37c4b5eea1a1e7f86da4d8e5e9c2670a1b1dfa7b0f734ce631906499fe5e93a12d59bdd4309596a86579cc8b304bd6b84f67f237088b24d432f4f71cc831465993a3da558f4f)
(b 174
(b 127
(k 0x28ca548d21121339b29d3d4419263dacc24e3e6ca86979ee8f)
(b 199
(k 0x2c649a86c99ecf748c6092691851b84d748c255fe6ca4ec65e9ef1f29b2f061a549f3ddae699f68a93a78847a4c41b04bf0936c98294a55c34f)
(k 0x12347d293841bdc294a1aa1a467b97315364255661471f7f9f654d1f48e2ab5)))
(b 170
(k 0x9fb5d1912a5fbd4c1)
(k 0xbdac6ff4fc31dea7fc8d3704aad5034b4e923d1343e567aa861c2cac0c8ab0d7128c6d946ff919f6ed1fe8aa6e456862c6ff4b4c131e56f31fe76a6e454f5638e3454833d67f0d))))
(b 127
(k 0x11e70a2c1870d9089348d15889c274892a3cb52ac9d22cf12960adb)
(b 155
(k 0xb1ad52d2751f8abf450df697a524097e5195613afb91c44e9)
(k 0x10d2ac275b651a1a7b9daf1444f5094b6cf78aa0a7f9eabf20a13af74b6227f87344cf33a5821354ebddea435111f481cb45abfdda1059bb05e213b054352d2acb53c5b6d7)))))))),
(b 169
(b 192
(k 0x4fb262a599d6b73bcd31214a827d6e8d64856a55a651b9439d665b94657926c7045abc9f2b4b5565079e85793e83accbb31d3177b5c5095a77966618e6319261164bbf4634c49372982bf)
(b 208
(b 147
(k 0x13f4f2d4495c65a95eaca34bb3c42b612262bb789669295ebf14f88a6285a4aef)
(k 0x11a78b8d0f39ca33acef084a54a72dca56790a51845c9483699e2e50a74a9662cdde50a62c70a34590f6998e989cabf))
(b 184
(k 0xb3454ff98a4a8d41ce734cef2fc6785acd531494ef34ca335cc9a598e5fa464faae4d4d328cb7294d731c18d16bf3be9ee5)
(k 0x22d3d396c6699c72315a699c73b4850731cf1035d1a22ac95fa2c9323cc72d521759a615b254845fa9ea28c6fd3c4b5729761aefb2ddc74b))))
(b 127
(b 159
(b 137
(k 0x22b1725c9d285210a7c462e4794a7f8a50674a8c63fa4c8713244a0e42ab)
(k 0x2ad267ec85331173f92e8194e8c89d089c7cc68f2dc730638f8a6359569729642b305ba5ca520e4243902509323f916cf05551f41acca590b9c44d1f3f4e74ee4275a0e14aa72cca139e22ef))
(b 165
(k 0x13b0511e86a4e75bf53f0575290e41c4411eeb579e68388aa96229fa2c49dfa87a5a8aa0e29622a712d4194e57956c1)
(k 0x45bf44652aa74fd09055c1d9eeb3fd1130443da608f59a1e7ca628b94b21445fa3f812e4798c7f599624ac858223249a84319fa95304b353b9cd7)))
(b 183
(b 159
(b 137
(k 0x13f45d5747d3322d310add66128fc8455bfc24cad29f2a7e8ad5291711)
(k 0x81aa29ca6696a9ceb35c5fa2a7794e32cbf234b7212b1274f1909fec911a739960835aa35426494a8b907095506a294c850329d6e445073bc41d291a6224fd3384c8556cf))
(b 161
(k 0x1114ab4c47d178c9fa14ebb1de53a54c188b2c8aa0a77a225795a69869c1511589fe75b24d7)
(b 163
(k 0x12a4695689942cf2fcd73bc42562558af9f96e78aae8f890a670959d5747e0e5683ca5c9d21c9510b5792a6193a8b2b57e47ddec9)
(k 0xbb0a5c2c9d485924a9177ea0ed308ac6596858ab093539062babb4f95e4585792abb29d4acb88bbcff))))
(b 113
(b 163
(b 129
(k 0x47a749722c954244f93aa68fb5067a71055c9ec279a124ac1c1c52e2f8de4a8e64395abf1fa9f8cb38cc121c732b64e8c89d23cfd484c10aa3ea2ce32b63eef)
(k 0xc12849546483a32142fd778fecb2dc1f68b7e96ebf17e13d47df68b204e77e93ed7))
(b 157
(k 0x47b249f559468c9df07077c7c894f9824794a4594e1568f1ad171cc838d645a7d92cb1de13f1f4260e8c8fed7)
(k 0x9298d2b213247f35c6784ea16fd41cb527d3f01ce8b3d4fa531165a5a0ad22e5a52a5311465276bbbcff)))
(b 197
(b 99
(b 159
(k 0xb581a9cb71422642d32c9f1a4812346f45e424282d4ab84a76a5aaea1c84eb4460e73b3c15641ab4b367a2e3c94e2cb4cbf)
(k 0x8a927445052ad9648986839a696bbc88a2a9099269b9ccf11983bacff))
(b 78
(b 159
(k 0x994f9425899e699665fc7c2c6424597e2d4e3294b1a5c5c25d4b3bd567891656a2e5a8cf097679632122cad3bdfb27067c861292a2eaba3e7e8559fa69a969638cb32dccf2c69f11)
(k 0xeb445de7399e58bf41decb8fa2258a7c41cbb719325095a429ae5f962c90fd659e23252141d193e4a171966b7))
(b 92
(k 0xab31d2cfd3044548f649165b94e608c93f4d333c91a9ea59827eaacb572c9c22aab35dc6524831dca12fcfd485cb11)
(b 159
(k 0xcf34cef0c95596e6794269b8cbf0fd839a65696a4f956ff0bf5099eeb0ab5b8c9589e24c8212e355a0cb3284b1659d669845bf4f12ad7f21)
(k 0x65aae0e7fb8cd339c2ad96f12fc156ef88a0e5bb5c2fd42559deeb)))))
(b 99
(b 211
(b 137
(k 0x196bb24622ef3c52148d19029b3d213a8ce5990615d41d9f2121556e5)
(b 161
(k 0x44488a5a0beb553b2d1d3e4f13ace53fc24ee57794ecf2c4c3)
(k 0x5a881ae72752d3b4452550d3f45d1f2cca16797f213c44553224293a1a81bf4c13940e649916bba199e509571165a0e48bbcff3acc3)))
(k 0x22a69c64fd474cb2eccf3e4167153f6428cb94ff18272879996c93962a759f27fb9cd70c98287e98245c7d2733d4b8a9caef))
(k 0x16e52b3c8b29cf32c4a12fcd73f4c30909a6ab729f6589ce5f9ae5b98679c44c1)))))))⟩⟩,
⟨⟨(b 178
(b 137
(b 179
(k 0xb104fa95624099e4498e4886ccdd2744556a9055cdd627aaccfb)
(k 0xb971ac63255a7c849e27d95a88a3afd03f502bf31cb9255c2f517e599525292a4dd7950c953f51149d620b38eac50b3a4f3244ef4b4f108554902e333d56db))
(b 165
(b 196
(k 0x36cb331cb944438566c130c12eb3839e222d7263)
(k 0x5fa23471aa4fa22619357a8912acc36dcfc5f9b661860b549f4950b869fa09590b54db78848afccf31cb929456e4ab185452325bba627eace0f37))
(b 179
(k 0x1433ece93d4c70d59bb0d27078a74f59ba4eaba228b8bbcdd274c4f33c562db1b61fab345c9d3d521709e6cf18213e55cdd665296e67a4e5c952e3)
(b 123
(k 0x3f56285894bf5ea93a2e90b842ac61758fd45d02788309750b22cb1508b118485284454ba70a76b213b5b424275563ba633f55cf308156a8260a63374470621b374fdeadb)
(k 0x4d566d7354fb1c63f92a7ab0ccf1c69399e7da2e59c84db)))))
(b 162
(b 188
(k 0x13d7191a02759e97318e261b273790adc1669f46e76a2a5a46c9f71a17072fc4fd211fc6367a0e5fb942dc554d9625f96626f3d3ad154e85c9368d1fc59c1dc6db)
(k 0x1aa6389a32b7254fb4b44ea2659bd459aee6cc1c306b17d93a172b12b49f11c773354f2767e838bbc1d3f4c5159bb6c83956899f6929ea5fa167882b5024eafcb36d9ae254ab0ff85acda6ed))
(b 122
(b 174
(b 196
(k 0x13a40966bf41d210916a99e63bbc42c856d92ad3)
(b 184
(k 0xe57d9eabf33c31d493edcad33547098eef48517)
(k 0x3aca13fc9d2cccf31ced3bcd35dd090db3d53a6f99e779a6086bf41cad858ab5bc4f2b4973bcc17f8c9a5e43371be4e99e568db204b3274f55f856c24b34549569a431b)))
(b 184
(k 0x699f68da8ea0b850745c839b6699de2dccf2ccd342c77394c170ceca7a36c1ab62dce536ce30916d92ad30914abbe762b09ba14c73bc40ae5566795a4e9fc63)
(b 164
(k 0xab40b4c4abbc9350c559b6509ca5b92a6b9ea63a0e599de67c3442c7f6d840aacb32842f295a66b99f1b)
(b 182
(k 0x4ad1c6c88e69a7e719dc2b1fcef0d34fdca7788e3f8ee156e32fc9d4f47f3bdb65b86fbd50b46d2783cdc59a0e7798ec1)
(k 0x12117e2cdb71b275073047a9b69e9a6839c66098e3f86f9dcb338cd38d8c709)))))
(b 210
(b 82
(b 184
(k 0x34c6d88e5c9f6729ae44ac499274e33bc7f31c11d2a4993e52a363f8a56384aac572b330c04759b05224e9c65c93e699869b)
(k 0x1bec133cd304eafc9b8da16db41c599725293a217074f8eb59d15458b971c35270a58d885c6d66ed))
(b 184
(k 0x811ad0f37cef274e50857293a8da542fd626993a6782393c9b2547f27d66e1023acd02839164a9867794ac7)
(k 0xbf589671b1661b6b133cab2163f92ab38dbb48b3947d93a5995a12a909fca52c44322c4f25cad9ba9e93a2efd)))
(b 218
(b 98
(k 0x27c5984095659b6cd72c4f531ccf15a40b4e36909deed22ce54dd170ab6ca42568729fcadb18bf5bd218b82fcd3bbbb51748636fd)
(k 0xb70d35995a5bbb4a927cf53941aa977795a14f6dbd4e521c9531cd95f83baa49f2045fab4c369c34a783553a58c9d599b2971154093a5b9be6791561ab66eb7859dbe2efd))
(b 74
k0
(b 188
k0
(b 98
(b 174
(b 226
(k 0x36cd3add9d5f768bf63d7741cd359d4784a9f1b12e0e511ddd0907c813f8ee3656252842da709484ef33c9d454c356870ab4ff3949531c9d25d673712e4d94a5895b27)
(k 0x44e9e7dabeadc442acb3af9f6b3884aacb3a7c6c5696677c9d6f))
(b 190
(k 0x1096d93c6da12771629f09d4d836dc2815592a7d823b849f13c9b08570a556711081559f66787f99adb354cf484d759834de3670d340aac90a1669acec6ed)
(k 0x3949e9b83fd8cad76a4e839b3090b15f98e25509394db558e60df70a042389e9527d6711)))
(b 182
(k 0x7aaa49f4fc215ea4b99e569b2ed3f5271aa3bdea5698e6c9c6c1)
(b 174
(k 0x69ab44d89d2dccf23a8993a83accd94b98642cc32cce131cb760840b84e52dd073bcc1274b333cc356cdc1c2bf484c733cc334d073645618f1d384d92b53727)
(k 0xd3071b05365f9da6d9a67f84f38c8756c2521))))))))))),
(b 163
(b 180
(b 204
(b 102
(k 0x57bfd2163a66db32c1cd2a729427c818cf2db55b3cbf15e1e8ea54a2e48829bfc931dc6349d35558e6c907f64902608ee3992a7aa42569f2c3)
(k 0x33d2b072a45f8eea52b430c95908c618d929798a52834a947318d7e3ba2c2196a3195241d563998a5f9fc7a836d578730e0e90a4e41d7e2fcab2b59293))
(b 50
(b 226
(k 0x1924d98e559512bd214ad14489be55b845797e6196a5ba0ef5)
(b 214
(k 0x1924591741d4a619ccb50775f8e22f8de3fa4c1bc953198e0795798c773048b878db708a2abdea9b)
(k 0xab453852d49d2125ea8a0e9ea7226dea21f0726e4f6751c60d5e548c65a887c1d475654f3853733)))
(b 64
(k 0xcf3f8e654ad491264c52fc8390221a94ad1ae5492a6198a5696e318df3d4c35fa2c2359e63996619ea3d57e93)
(k 0x5330c930324a68b23c6f2dd5e18696b7d2b4520eada5ece926c9b069d86f22c7724e9998ecf0f09b5796a548864995af5))))
(b 98
k0
(b 174
(b 74
(b 113
(k 0xdf5fa5c9d4645f1fc7d22c49d1f9e8a7c5e32979be9b192978e245a426fa3c2fe6e97a9e8ea3e9488ba3edb464cfa288f2749722e4e95)
(k 0x37ccf27cb72748b25ccb31c8f2fc478df23c87324c327d2a5fac44ddbe81a168b9027c98e9492f0979ba5f0745c40a2e97a6db6ab))
(b 66
(b 102
(k 0x46c1d2acf204f53ecc128a55a6e56b24cb1824a96a5191656b0c408be6492747e32205be1952aaf)
(k 0x2bcfe952852119c6f2b4324955199e6396e0952eafc7f17d1f5785fcdc4df0f2f45d1f50a2c8f))
(k 0x2342fd422f93a568ee14257afcc736ccf52a2c8f15694a6e53d8e7a82ec3c9d4a4f531d861025f37ca523c870c3a1e5e2fa6e8b47d5e9b)))
(k 0x102db3241754264a2ca512a4b98a1bea32b4a9254c547d164794ca791a4a9923f90f3248f97864dbd2f49c93b7ca542e0e3d44de0e52b7d7e73))))
(b 159
(b 174
(b 74
(b 196
(k 0x9504ac84df5597e4dd66970bc5f1bc1b6b143a3c8b053b24d333e0e9b)
(k 0x28b173ed514e52d3d417e97a786da0e9532441d2e4faccbf9b96212b0797c844253697ade439071022fc9583e745f9beb8e4e6f33))
(b 66
(k 0x1fca134ca728c6f2b4519ea6992a8ba0e1be7aafc955399e63a2c8f16a3fccf48437e164092a79558bf21d37539ea0f3071bd5a0ff215148d2b46f107a2a4e8b8206170745e6e519e5669b)
(k 0x1be872845394214b0b4550f31d7e7aa2cb323c5382cda737515270bf9ba4e59c84f228dea56a2a1668145ca363855b4d2f49d0e9b)))
(b 184
(b 169
(k 0x33d0b2954f19c5ba7c4c53d47d7edf34c4a9a65996eb5)
(b 173
(k 0x58b7cb516ea794a439be85ca45896e5f99269a166fc3c2d49b2959e6596e0b149b7d1719d7ee1)
(k 0x6d993352fc385b6df53d1743c256ab70a528ba1e1cd4a59b4c225c263a4250a72126db31c26e429894ae167a16599c6f9)))
(b 169
(k 0x4ab84b313685afcd7324c728cb7)
(b 175
(k 0x26d454a50f2dc698f24aa1e94a9ebba8e0f29b2a4a522c992ce6664855c84dfb18cc242b537d2a568b3c5cdf5281a76370a0ea3a4c635593c242d35599e879665aa3271a1664855c1cbf6fa2f37)
(k 0x1c2b54ac84999c65aa5a90853c2ccf37dc2fb40cc7)))))
(b 157
(b 171
(k 0x839cc1a6db2de1e14969a2edb484b541dc21a6a32ddeb0910e499361b6ab28ca12ecb78789b35dea126d311724c9f6996e83aac55a6dc311)
(k 0xc941d091098da4acb08d5b96645c9f57b5c4c4bb509ae6596ee1084a85c2284c95ba4a1669f425412dc5bad4bb495ae6fbd4ab))
(b 169
(b 155
(k 0x7740d2535c5f9bf31053508e64a87cafcc74dd3c126bf26c671f16742cea7da422ed212bcc74896e1214ab3c7ca7abb4c4d72dd6a254cf2fc9b294a72bd4d3fdbf09)
(k 0x3e50d47d0f3f50907fa5e6e43839cdd1f459074753d29477496220b37fc1e1213745c75fabf))
(k 0x85a3667a2e96b4c9b304bf41d452dc93a0e67c8416acf4d97622e49aec2be63adb3e422949137e0e116df5f89533c7742c8122c14a9358912489764a93650b6da711)))))⟩,
⟨(b 98
(b 164
(b 184
(k 0x1a65d91d3f12afb0bb989f66730ca9262739de8599a61cec14d565f94a4a9f74f49c3858b858ce4a9e67da426c84a99e9e93acc3ee36858e65d9661f6bb2fcab2cd0b1b287a9c8ec5)
(b 190
(k 0x83b4d0b10f5894e4eb0cbf226bb23283a426193e79acc5158a4a94a478bf1e29530d0f5d86cd04a72549f23d66fb)
(k 0x94c1d191f70f2cc3ee0e9f9668988123ce50ad4daccd985c7c2acb3839e2294b33148f43c2cd5a3991e9b8597727)))
(b 184
(b 168
(k 0x68a2e3c89e87a9d1d3ed0722c32e066f859d160e778df8e9152a4b37380e74f33d15f695)
(b 165
(k 0x43d0b47437d2a6194efb3451311342d2f538da4592a8eb1c9d85594f8b2cd3b3da4e339a2e1)
(k 0x952ecab27cc50494a98ab112f6298e5895668a9c2baa7639c2a2932b31660958db9cdf38c59b84f614e53a782556252b9c7392aa72fd8afb113638b32ecfb70922859866f9c6f9)))
(k 0x12f29c8b0df5998e4e8f25391695)))
(b 184
(b 165
(k 0x37c9529cc51dccd166619c28e9f6899a29b1ec2454e5f98231d3637c9119d2a3b8b366aa45d95e05eaf4ec9b3cc671ece1598ee66a7c122c54a93e04acbd3e66aecbf31cf6a5)
(b 168
(b 86
(k 0x60a6c8b27c2ee2e4f859c5c9f739074dd173451b3edbe9506711ca55893e16707454fb53936b9)
(k 0x1be9527c08ea94a95e4d93e8dd3c5792a6f89f5c9128597e2cc9f14cdf4dceca51032cc2ced2df103a79be92b9d2a5f96ed1))
(b 164
(k 0x11f4dc2c95334c329429617273ec09f9eacc898592a12a677da1a52d3c245f6a5a16c5)
(b 171
(k 0x2265ba0edf27cb134cc7024572b74d9765895286b8ca509b5b92a4f89527c9d304a92950b599a2e1)
(b 173
(k 0x2cc264674f9c67292a5c82e5ce670fd1686d3ca50b34a9c61be8b46c9552a3e7288b27cbb2dc055cea730d727b066a55ce14b2f5ac529ed168697ec5)
(k 0x549ca8b09b639665298a4ca9cc10bb3454a4d93229acb1f5669f21ea4a0e37d0f9d98a57a7e2e4b32a4d1314c12be5e28ab11390aa8a8cb1cc52be2e95))))))
(b 164
(b 182
(k 0xa58caecaf2cd2944c2cd2278bbc778a527c8f19c2451e4fb65670b0d962a423fa9ec3)
(b 190
(k 0x3eebe4d93e3324e0d2b32ec9f3c4a330d1e4b12142e32659e67ca1e98cec1363f99b215994e0f9b3bed767b)
(k 0x83a6d130b30fd36338f662c2c8f0972a61616707166909529b95e2a4536c9170b4d91f27)))
(b 196
k0
(b 182
(b 159
(k 0x364a94dcb313cc12bc9d0ef316168ba2c366168f0b35792a5896e6c9be539a69f)
(b 124
(k 0x9504fc85455997ef3464f92ecc3166859869bbbce3)
(k 0x1e68b27cf1062b7de2759e7371e21b2eb4dd4513ce35384dcd978a9ceb458d93bcb33ad3f190df9b9f67595e619667c84aabca737c9bacde707)))
(k 0x30697bed1723681896a370347d3713759c2dce27d1f46cb52a5f622aa5ca4af31d0f5151b8bb0445d5e87912929f269a162e515485372bdbe216a29ed172746704acbcf6479a254c856707)))))),
⟨(b 167
(b 99
(k 0x10542492a12fd40d2d45d193dd1508f6da5a9091d4ad214b50930d0545df6f9024e1e5f1bc8915c631cc674e9065c91943c632f4733e503435093dd1f27)
(b 111
(k 0x42453986248b23bcc51d3e461a1653a1207cc2e3695a4e8f49bb4a921e8491e4291a4f952152674247b11b799fa84a3d26db)
(k 0x714fac413a555390a891f449d0f708fadb3d427d6253952b90f57d93a54845d32a52c49d2a44155284a1e7e8ee4ea4cb96d9eebf)))
(b 155
(b 164
(b 111
(b 181
(k 0x1667b24c8309fafd262995d41a041b50a41a4e8da665e95353d6b3f55f49d333195e8f)
(k 0x4a53b49d11484aea8a9091e126639398f0313140ab2599b6ff098ace2289a121035d4a6361272346c7b4ec834c642f9))
(k 0xe640be48923c83274409464e9070f0849b5f28a88abf5098793a950ff43d02276934ce12122589468185afc216167a9f220d1549d1140c8da22f9083408a70b4688abf53a1faad36c9f275feb3))
(b 169
(b 174
(k 0x9f46acc4a851a7c9d36c8559c750921282a228d926a7aa61274f9191ef9)
(k 0x9548e4b1d40c4fe46f9059c7d8b8e94a9b91262c2473722ec6b97cc145997e4aa9e4783baf4531cd3342c5fa4437ad4328eec5a3e9ba0e7709))
(b 174
(k 0x1fedb4c4491268da6a20a934c64ea1aa6a3a2e2374f42d272964688a04499b20da9318e4e41a3c2a2ab4991e468ad0a627aff93a2296a4c8f4094610b41cdd0545d3e2531b4b52ab3)
(b 109
k0
(b 171
(k 0x1569385c8ca50ff5291a489274fc58e470b08f91c6d570927c950958789ba469310b9ba4693ca55f55a2f052865f91a5997248cbd07b2c8ce3689e3ba4d562cd7350d054f88ba3ab3485094b52b11)
(k 0x8ea1eab2fcb3))))))
(b 171
(b 164
(b 111
(k 0x4852abd2b4a527c2169493d02187154a9d284a0c4453f45523424c34086c94c6759a4e9306d8da4261a5a1298d98d2a11595a0db293863494ff0a46508149b0d8e8f)
(k 0x9323c4188252a8c8923408141ab4a5879224c94659afc7e97ec70ee4193e3298e87849c6cfb4252111b84cb4c77e87324d1522d274845320d8695))
(k 0x7a97288a469f36c91891ca50d45cd641a0a4f9b25caac2cc951ec8f48cf53fc85234ab4f90b11d82a1691849cee2eb109f82a469da6e96a3a13f4f8ba26ab6dba4f731cfd))
(b 157
(k 0x43d56ff)
(k 0xab848cac7234854c49d45495042d029387afcfb2c4b3084bce1682a320ab5f92a932949f23e1ee9049a547120cb940c4ac758e8aa8a858929d2831cca90cf1d24443d5252972458ef0b3f57ef5))))),
(b 164
(b 193
(k 0xd7074b5d22679b261cb42c5ca6c99e879e33f3840c6ff3c5b71b0396526cc3533418c636dd28d9ee97091425ae43d3d20d0964bac0dac3779d6789c243d0348cfd435096d9eec7)
(k 0x13d04252375cf4fe7fb6d1340c30e261d31b6d9b29b15e8aa5a599927fa3663c1c142c73662a579d248a721b2cf31cbd3a5feef))
(b 174
(b 163
(k 0x20cd74898663bbc2bdcacf4244cc9318d9e90b7c3ca6284a5e9c897a54f357d099082c6d941c7c933dd43435dec924641d2324cce848afa5f2352c834350554cfedb)
(k 0x41d21384365a6849926f982f119e1bf1f4a54f8aa72426426d9a697b948f81b69741d8dfe1636c982833dd2396a4297867cb4ff3cd2f09597c858eef))
(b 124
(b 165
(k 0x4b52b50d2f41ce948c27f2941a0ea1a470d02bd0663bae3ef7)
(k 0x6dc14e5082c1d060d971c8cdb58c554161290bac31a5a639aa64a0e6f936f31097298643890b0dbe5992a6c9aa63bdc10791bad8659a267f9e2709ca8198e1d70940d1b26d13415b6e9))
(b 149
(k 0x3ad3f17a72883af4630933869f2375c244fa3611ba9d5ceb3192ef30eb979e643d3f3c55f3cd138da3e27e9d2c52d27ee32472184ba406aba4ff2f31abe0b9ba4c72f83a4705)
(b 129
(k 0x71bcd0f3654b48d1b414d51e68da1a82bc425de66c9feef29e879e648e1a978fe8d85ea467f364f784a0aeb)
(k 0xc36fbace134c3ae3e86a46ef06999dd237dd677a7c1c6d37ba1a779d66783a50ad3364eb33e12e5))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x40000020040500100000000000000000000000000000000, 0x40000000000000000000000100404084000c0010000000000000000000000000000000) ∧
ClosedState 279 (0x40000c0500100000000000000000000000000000000, 0x40000000000000000000000400024084000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0xc0500100000000000000000000000000000000, 0x40000000000000000404040404044004000c0004000000000000000000000000000000) ∧
ClosedState 279 (0x40500100000000000000000000000000000000, 0x40000000000000000000000401084204800d0842008000000000000000000000000000))) ∧
((ClosedState 279 (0x4000100000040500100000000000000000000000000000000, 0x40000000000000000000000400006004800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x400020040500100000000000000000000000000000000, 0x40000000000000000000100401004004800d0040000001000000000000000000000000)) ∧
(ClosedState 279 (0x40500140002000000000000000000000000000, 0x40000000000000000000000401004004800d0000000000000000000000000000000000) ∧
ClosedState 279 (0x4020040500100000000000000000000000000000000, 0x40000000000000000000000405004004800d0040000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x500000040500100000000000000000000000000000000, 0x40000000000000000000040400044404800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40040008040500100000000000000000000000000000000, 0x40000000000000000000000100004004000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x104000040500100000000000000000000000000000000, 0x40000000000000000000040400004404800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x4050010a000000000000000000000000000000, 0x40000000000000000000000401006204800f0840000000000000000000000000000000))) ∧
((ClosedState 279 (0x60000c0500100000000000000000000000000000000, 0x40000000000000000000000400004084000c0000000000000000000000000000000000) ∧
ClosedState 279 (0x100000040500104000000000000000000000000000000, 0x40000000000000000000040404044404800c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x40000800040500110000000000000000000000000000000, 0x40000000000000000000000000004284000c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40500148000000000000000000000000000000, 0x40000000000000000000000401004004800f0000002000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 104
(b 170
(b 169
(k 0x14d3751d454ff3552d1577da626a95b1f3c429ad92edae51a1e789ab3709b28d666493a6199e13a4295ac94c4956a84c95aaf12d4eacc79284a31b4d53c4274c63995e3590259aedaf3f)
(k 0x13b3f53cd72b465878aecad2c67e7dc2c4d839acccb9ba2e7dbfc4759d4b67e4da828fa62abc546ca9e8baae1e2cb90a2b19))
(b 178
(b 110
(b 204
(k 0x4f14e0b24293c0955cad3d8713faee3312c7709e3f827acd5a4ea0c9700b87c9d9f94e429835ec852ad995fd73484ff278579663b3244a9dc894b98c32e0e579ae42a7e5d8fe4e92e73)
(k 0x675f50c41e86384b9afa5b1720d2b5cd633a46aa1e74ae69695e5c855d9f0f12db9a66e983858e7a96b0aabb5cd543d317acbc7497226674c5e321e44f254af6d84cdae9ed7d8343cf13e5eb3f))
(b 86
(b 208
(k 0x65ba4b11aab913d2d1968aa1e589724acdc374d5474955da6e8a91751d3a56a664cc9d70c641ab2d74a3a8aa1e7cb6c375666a870b74f9355766495af5)
(b 212
(b 169
(k 0x15d354d73c4f923d31)
(k 0xcb2c4ff4541964f25f2604f41e4e2a39cdc242b34b9725d8b3355153853353c641bab332e8278a669c8c332cb13ecb91e9fe156ff29dde29aab2c4b49ba7fa66b34a877cdcb333ca758e2b07))
(b 200
(k 0xcb455374c498a1edb0d75990a98bd48f09d11d565883e629720dd664dc156d99bdecae9ba67dcd431d8d92cca53991f07)
(b 188
(k 0x4c420f314f6f7373ec32d31d2d5c32e6e749735f)
(b 204
(k 0x263415349d11c20d2e166832787e23859c1cc793055b2c97d287c55d3a2631555cad5a551a0a163b17259876529cc2ad2e5695d1fe5693b073e4d51cd660ab3cc1d21274ff2c47f2ed975f)
(k 0xb983d04ad))))))
(b 74
(b 208
(k 0x550b4cdf066d9e4b923cf507723e3211f8343db67a8972ccb12bc479b86ec64f54dcf95ca745dd1e11b4782e952243e1ea951b8fe21edb464733d4b32e43986e0b876650ee47a4706bb)
(b 212
(b 131
(k 0x2ad073747c47335574648f)
(k 0x195625dc542c60e64976fb2ac19d625c92236d765794e8f2d4535566b9ea1571b55c976d82ae0f4d4553764a325aa74479f27096a4b8976b89746d375584f1cc792447d23dbab3))
(b 204
(k 0x32ac4af2ec3b2ac365764b81dc569755c230bc4707d565ca740b83eab8714b8fe07f25c738355accaf89ec2d19504156ff4b93dab93a6cc1c91c1a5ecb)
(k 0x4f6af1f4e52d4c51b365734ad9960cbf8172674ec1cdb23d33506e6bd9071febe0e6b9334db23eaf2f))))
(b 62
(b 82
(k 0x2cd1f1c4b12ecd72542f0715892a4295e25576cd0c92c50a488e25194e5a9dc3268e46e7e8fa3c2ee5e9b87aaee7ea5)
(b 118
k0
(b 96
k0
(b 90
(k 0x16302e1d8fe4b9973745c4f04b955927ad1c195ea1f8fe4b89f3f0099792e51c9e3f89d0ac851fcb301e4cb07559ba5190a971ba5590a4f9b8af464bb2b44e8ca2790af59f94b83)
(k 0xbb9799d5729c4f1fc274673f)))))
(b 50
(b 126
k0
(b 82
(k 0x6758f3657b50d5f45c36d4a3b9733f47c14adb2e67e9b87e33d1c35d666694a8b898ae68e648ee1418ca94cd9f8b3194950bc5f2e4770dd3c9764ea966f83)
(k 0x2147f4bc3b51c4f15a5dcfc13d5a429964e8fe2b44f9f94b83)))
k0)))))
(b 208
(k 0xf108daecb178c2c853ec9d09d7c85d93b8378a5edb16281a2a7884ec852d455f208978b2ce12c6171909d5d9f213b3b2cc6d18c9d8fe31aecf16b8850553d91e418fe39902bb28daaf5)
(b 169
(k 0xf143cf90429933d2e89ba5d2d4bd3a519e23689db652f51d76d710a53d5d2a4fb5d936a3a62142ad53946d5)
(b 179
(k 0x4ec7d3932ca74dcad06cb2d3397a768fcb5172a42664f9b95aa69f66cc2ca582ad5ac935ccb2cc9d5747b9ba6630d1b364cb2cca76753397c546499658966af832966ab2c4a932e6eff)
(k 0x11b40d2d43cf1078aed966bc2c9da8e8fa66aaac696abe0ab41a5c851ccb12ee35952ad9bbfc25f1b4b5b28aa17190d7859f2db))))))
(b 129
(b 204
(b 187
(b 178
(k 0x12cc5031a5d3f215565da0c732e4266b14b90613a9998c772b42f21cc5559865c9ec9f95a3fa16279ae9992aa9)
(k 0x25e7ef13bc5199a4b9e246c9b54d393bc8555bfc2a59e5894e60c21c9dc1952ab28d2e1ec9b1aca956c1c55d4e8390a4d8851fc8726c7b569753fccf1fedf43d2e156ad2149b1e29d2ee7f01))
(b 131
(k 0x13ce63f90e0c66ccb49d20d2f0546c999363f90e1e4af43cf74bc2c0fe9d54866abcf128cb12a452506b342d2eff)
(b 103
(k 0x1133dd0f404f50166634b9530555c1c3b89a6292a429668b81fe9f2d059abcc651a5cad1cd06ff0c52c4a9828bd2ac977f97641cbd2b4977a84b552771ec9b20e7ef1)
(b 110
(k 0xeebb33c952ac969ae8792ab10793c5ae58a0e559aa87c2c2b4bb355e222497254cd6bbd425d624a9666a93251976ff)
(k 0x21658a62813c4ff2ac29d0b6a92a4292e58856a5cd728e0e8e8318d23da5c9b264d509b1252e3fa8cb17f9eab3)))))
(b 214
(b 74
(k 0x3c67f5305894e4ea3e4e419564babeab9428b84ea0cf12ee7ef704baaca921c8326c9d2854f8a823e364baaccd4b5fe7a854aeca72c429e6a6da531578a2f01)
(b 64
(k 0x2026b0d65ea5c7f059e02ad8a9666a9968329c7faa473)
(b 84
(k 0xf721aacbb2c4b92025da0c33af4a904eaa51b29c9b214d9808cc73)
(k 0x12a47962438ab4ba166b27e749cc7f24e5da7e8082ae02ff454a13d52e4fc9728ca112d33a755a8329c47a7e969ea3c8de43a1639867404ff4b94ebd12d7f9eaa9))))
(b 224
(b 175
(k 0x31cb4e946d6336c7713d17)
(k 0xab3c48e9765889d789f6b49966b91732d692b49fbc4c304f74cce5b0513d2a4fb6ba9a5195678831cccbb65c2c4fe66928d65e92e6684953a51cfde28e841aed4f334ad42daaf5))
(b 234
(b 74
(b 208
(k 0x1393c4b132d1935cd92021d3332ecb9829ef2d1e21af2d4e90a4192ef5)
(k 0xff07fcc6ae04bd3e9b3d4c5674d636958a7bc4275e357334834acd94165b014cd4714e7a8f18d89e6ca6609d3d5526732e5b2f078da65e7b9ff27))
(k 0x4151b1ea7fa5a41a5292d5d471054786e399524192f3f2a68d8a920e5ea3a662a4f793839aa45da0c9732e7e4f))
(k 0x15382a168d9b31f50d3b45c4b9d347054b5e0a8d825af18298c7320cf74e84dcb5b33f)))))
(b 149
(b 204
(b 103
(k 0x7b5997658d044bccc416631709780818dfe972950f3e44721e0aab30c0f6bb5290e419724d84b557052ecff3d5275497af1)
(b 110
(k 0x91354f93fc953c45060a78ac50b04cc159a489ea99a167f976428cd41431ccd661372141c4bbfd2ac704bdde6678878c064241e1612e82d25331fdfeab)
(k 0x1053e44858e5596299cc425ca5589765c99a419864dc54ff13331d2e29576122d73d64229252c15feb3)))
(b 214
(k 0x1664e9ab1f3c50b41c35e2698a0e27e78b5d077aa1e156f143ca913d89ad2788f12a49b2be9a98b5e42063a4aa50f2ecdf2c441e92b37f84ac3ca12ccc3186d72c458b7e2b01)
(b 224
(k 0x4ec1cf90d79f9e2929f2f50d75dc2c2ade28f8ee11b558ee7b294972d67e2787b25d1713ca5598ab2d44f42ce91623bccd5305)
(b 234
(b 74
(b 208
(k 0xd73e41b4f56ba329e9f30143d034bc5c9525d858c84a74b4ab47bc5332d413ab53b99a999763d82ad869d15678aed1f05)
(k 0x78a3d2d26ca94e5330cea09e263a669696705129a7a0a97815678d4d1e671566b9e34f8d92f4f541125588b1274a9788484ce8f4bca94155641d342ade263cc6af0108fb4aff27))
(k 0x11e1cd53574ec08d3a0133da3c9d219521eaa92c4e65e96b3f))
(k 0xc73a51b3fc20aa9a9a770145c466428dad29691b43cc72a52d82a173f)))))
(b 169
(b 84
(b 208
(k 0x4a9b24e9a66e9c2a733cf90dd5cb0cd707b5c878c3cd7549f25e96ac704ec94f9449463286ac54a33e4e15083c632c7494f933ce14a83dcfe39a3c832d5aebb)
(k 0x13152c14292d353130eae9d83c5aa70a842a576d7a5c04275724b9760979993aabb1cbb54cdd47))
(b 99
(b 204
(k 0x14ef1504754cc8330c2ed9a4ea66789873f19b1509ea7a664b99e78aa44b9ba7086ea6cc73fc8935e823a83755305998c761844b74a92e47f2b59ab3)
(b 214
(k 0x13da7acc16590bfd4d41d154a52d598ff63986789aa14d59d04cd3c5af0143d47494aa9c24852d6b9866aa3a8ca1e928ad2ecd7495e33f)
(b 187
k0
(b 224
(k 0x13d949af054652d474d53c4267053fd6656c7d250a0ace3a6ba32465e2908b392a673f)
(k 0x6bace832f51c568f6399525a88399cfd253c44f5413c446e7a969e34f80a7299a8e46c19d7254d5cd94ccb597853dbab331c4dad4c3242cd4ccf12ec4cd665da1e78a3c0f8f25d93a5aae67e63)))))
(b 109
(k 0x52b54c728c65465253843c4e163840ad49d2a4f123daa61a845360a63a0e708ea5193ab3)
(b 147
(k 0xaa5d92244aa49b274a32b42255227f051e4ad669f64eabc1b541488ea0ea6320e660eaa1374c752e16b3)
(k 0x2e576f93747f831a6f554c4a36ea2a7cacca11323885a99cf94cd0b5088a9f299242a1244af194554a632906970f990a6d66c7)))))
(b 109
(b 179
(b 204
(k 0x4baad3a255526c95a61c1407b55a760b15014d5654a5c7382936cb37c13a4b82a2e1ece9999beb3)
(k 0x11736427b1baba8e9ca6608723e0a6c88f9989e9698e5e047b1cc72f93dccad1b256a3278a1e6f9d2a3a2e93d2c8598e96877a9ac7464a921699a3e5a9728bace0b5f))
(b 131
(k 0x13f121398f64d826e3701415274ccc65adcc12ab53c4cd80a2e99a174b1054b8fe4a98a5293a7b890c053643cdc287332d60a7893a7b8c73bc89909375f)
(b 151
(k 0x1474cee73f05cc0d3323e7e94a6b5f454d9117599529fa2a99cdc4a9664e9367d8a5a6e2b01)
(k 0x254e14ccbb30ca3275151339f8e24789fc850b78a6252d3f42d574ce2ac712d5360a989f6166b13ec9d038c069a9590a161c5372ccdf4ce2ad5))))
(b 187
(k 0x33cdf80d2d4749d2f2cc599be99a727798737)
(b 175
(k 0x2a522aba6b3c0bca1e7a92b3c0fe91a4a2556cb37cfb0b4d2506097a499b3745e0a56a3ab3)
(b 178
(k 0x50c3d952808eea3a4e2f29c8ce6ea665358e96cbcd931dcd1708bd24d36e9ae659862ad174cd9e0ee9d2a5174cd8f5f018d9eab4b94a398dd4cd2d2e5665684bccd572752d2b55337)
(k 0x14b3752f57d374cc2d32d59aa26c8f265a727d83caccd93ed9e6e83d8ecc526d011229996661a32929e2632d53a56c6d27))))))))),
(b 164
(b 165
(b 181
(k 0x91c3c2457e47828efea7c9cbf4dd66d932c305565387cc849129d665297e45b1c15b355997e6291e22d214459660a46af)
(b 184
(k 0x27cb3354cb28cc32942949e9d9b2bb86c95e912969f3f156598ab4a4b32b4a3295762447322cc12cd5f2d0ab6292a93a7a599b2136d94a4af30e9ea71214d95691a2a3f8ce6191665982c7)
(b 187
(k 0x2ec6c9769198a53ad58727c8fa4f250bb9498e6cd3c90a1e9da52939b2c3)
(k 0x53d1f4a5373648f0ab9496a5d94a539b226b290833167e65c7ca557c9c1f2c32ee469b8c32bc8f31d3790a730f055abc564a98e0914babca72ed7f4dcad2967e2df252acc314155cfe430d))))
(b 181
(b 117
(b 148
(k 0x1830d0c155a8611b3753d372713e539364786d29e7a2bca79385948c945a93e569264b90abf91e29d414889128cad29e4f31)
(b 113
(k 0xaaa05353ccbf50d2709aca5534850222afa969962452783cc42776936a4e5292325)
(k 0x83cc49aa424f9124697e11a714f52530cbf36946102f35c535555212acf32909b999025fa8273a6a26cf306d9dc94bf42642c7)))
(b 123
(k 0x489569b9465389ea061e6cb0c09726e628115894a2c836298210731116cb24ec148cfb314a6af)
(k 0xf963b0cc523ca527a578a6528af29d8a47c3c6384d8f279a0e81454d92426cb0420db256a6f316184261e98a051523c2630d455f287a4a9eb65a62628f11f0948d5eab)))
(b 173
(k 0x22abb1864cc6b4252159884b0c915f9f21337996ab33e52b291113ce9ea191e20c5323e12242b196eb308fb1916d716148afe3eaf041d3e2291b64176c54f829e5a9fb148f6196b0f)
(b 161
(b 183
(k 0x670c375a524494a8aa7b3b27e8f94e4ea6e61b148f)
(k 0x1311494dd3359824b2758d3359d253d4aad31f02c93f31304cb2053d5794e63c4c4fd56798d92cd299894a5389fa54ab4a4c52cd212964a63c442ade6584bb2664a94a62484c73cc9d585354a56715))
(b 137
(b 183
(k 0x14b2523c594a440ad46729c90840c8d0994a2a212899c93a4ecc523d4eab09b3291e0ce9323d155593ac3)
(k 0x4c5251292ce92a084ace4b3928b3366630724a57a626cc4c9fa2a6c96689a6215741424c32132149652f9))
(b 99
k0
(b 185
(b 125
(k 0x49e52f931463847a2d095796a56b5c8490229db24e95ebf085949d63f94e6289e4991e08360a3c9b5789b484f93ad8eab2468fa6e90a970f)
(k 0x52abe7e6394ebf27e6c841a2c9f4b5095798e5ab5cf90835b8102d79fa0d5e5a98e53aac23e825a94f0f))
(k 0x15b0d0aba4a4a62a2a84c1c4258e83a229bbe41d68d4d8ca499125f93a2ad1e848ab2758b0f))))))))
(b 124
(b 99
(b 153
(b 196
(k 0x10749420d667f8e643cdd4923c20c9b0aefe4789b41ecf033bd1109740d064791694a224da5a14520eceb383c7c2f827aacaf52d065a8b1a965f4d91f09)
(b 96
(k 0x777f54d33194eb)
(k 0x654d9cc871dc171114c82ba1461212888ad6657a1e830f388a2e1455ba0c8b8f99c073599f6b7133839d61064dade5b092fec62430740d3f4b4eb05da0e5b0907ccb5069bc467687a2e53)))
(b 165
(k 0x5797675a4291c7d150b333957113c4b54dca095650503455062cd6b27)
(k 0x23c23ebb4ee5a20c6734666539e226e4e9fa2e91c0c45517599e6484994453952529224af29e4a7d8992ccc729c54e3f2d2acaf8181e8e6bb29cb53451787b9ceb)))
(b 117
(b 148
(k 0x5e9f14c1bf093fd159da6cef20c6745c7791a4ea2296a1256808177c2e6e570b59b97d1740d094dc9c9ea461f277c2cff40cdf48d0993a1a8f)
(b 127
(k 0x90a6c8f19c971217ca4a8ea5a5392e81a2a57bbc47c354b62a888cae7)
(b 113
(k 0x1132727c42a0e0bf77a65072ac8593a0cad1fc1cd3e7792ed110a3f8154796f9de81c9d3f485174b95a5320e79a7ea9841c1c5528c8593a128f)
(k 0x1274db7c973bcd12dc83986739636f9de85841dbe41a5cc317cad93cdc8f))))
(b 111
(b 90
(b 121
(k 0x12713d372bc4f89e87cb5112dc79)
(k 0x3cc3c8938c1d6c7205de6aaaa229375ba648d0859ba0e8791a96859e832744429cdd0e26284c9d17445376c81d6ef12d05070c24dcb58ec320e61a4a429d65f9de348a663834bacc71d663c1d1eaf))
(b 153
(k 0x44c7e6c96e96a6c4f2bc971132f67679a22318ce47896a6c8f14d6750414cc73793a1cbb)
(b 180
(k 0x43814d0f13484634d9b2c340caf2d4bb)
(k 0xef03cb1d4ee74851340ce30c64b8fe47abc89a1644cd5444c343d1577a064550f4444f53737739c6839c4bb09ba6e8221dc6879124dcc742d1744d1113d8681976f9))))
(b 123
(k 0x22ceb20c8942616af2ec24e975794eef26c0ee8b2c4f2389025d96e6c8535395a0533ca8d450b7939464cb653641841a653b09bc9d065392e5328d5edf)
(b 127
(k 0x554e709d9c6428990a3bd46102eb5b9ce47b0d03103739dea7)
(k 0x8f87a4e1de7165a06a71122c296c9cf34442fa7684927444a68b932d90fdbe7dadc3292312128ca7373bd33071cddf2929df27444a74387e4782195a438f251a273b23e1ec3))))))
(b 119
(b 153
(b 117
(b 100
(k 0x8fc1cd940458d5e0b76780a426cc8d0d06541dc656a4a7ca2e869b220c635a4534c5770a68fa627348dff37)
(k 0x13635c449118c7327ca72e4a519c4a8d6528e63197249d0141c2712a5c8c694c453685))
(b 173
(k 0xb7a0f1f4a5174fc4a5313e467364958b89526e1208b94d3d638fa1b2d2ee0d6ad27c890f96c95a4592a4894e9b2969e10aaf2e4b13e58b11)
(b 180
(k 0x3f2b41de6e81a2283a5a2255a95063938ee41827a0d5a888a6ab081a243f93a941c74b93a6614d2910a29b665a1c7271dc2c72993a028b4864609d91d0ad92bc9529e229b)
(b 89
(k 0x774a51f057aae264ba4337014d4f132bcff9ba0e71913445076c98609bccc92a5c1cf938e53310af4592a227373e4ff4051140d0e2430141d133fd3f4451f0fd3723)
(b 82
(k 0x30c22e694f888a2d4eb912d5395e94a6c9720c89294bb0874a92253a3e389865a93e44849d166b12745a227f92f014d834a2c207272fd16a728c9f19d7323)
(k 0x26d6a45a6444d0e80b0cbb25c40d72a71034da8a6cb8c3e536449324b890a66028192a22d7729))))))
(b 157
(b 117
(k 0xab1021051148a6ca51e4670f92be466c8505f3179ba2a83a5c8891f41d5e3c91d4847941caf215319b94683079578e6a091a9890681a2a9f)
(b 111
(k 0x2447718ca512257a1c20d7690a064c62683994238ee2794a3c98a298ce3195e41d374c4af41844be52141d1340d0e81)
(b 147
(k 0x4ea4430c814592e5a845c0cb557840c7acb44d229b12d488f25892e4e972244891953ec51164f95e3aa6ea5)
(k 0x91c04c527d41294b913a10a4e96480a2e91a22a090e26a05364b572529761294dc24813ecb91f71122f2341d12f9))))
(b 177
(k 0x4cd66538af4ccb34ed0953c8b96bcd0145d274fd23)
(k 0x212711949d4dbe44c95abf15aab136b30c75284c54ebf2acf941d152743e5025c8874257e8f90662956eb61c4caf23e619177c94e4a9330f9949724a9772d35d150bf35d5e6894e5c9f311799b2fb))))
(b 179
(b 109
(b 153
(k 0x157375150f194d931480a4e9b9022498a26f274450132c8c4458afb093238ee4a888ced27405364594b090a2cc509939e68fa1e86a028f24e445724f98a47a125688fa8a9bc9e02b3)
(k 0x10e89c24424e33cda661c944391261cc4fb131559d70f42c859c65a93e489f6b3173939e68f93e71a029da4703))
(b 99
(b 163
k0
(b 153
(k 0x292b135416253448f30923c91a2257bec8fa6e91a960675a994979088588a6627c8f4052203bb3a5c9b1bc5f4249319c25c6355a3cb92b64eb3)
(k 0x92a667d8ce32acc495663c894964a522e668a8ab789f6d3)))
(b 104
(k 0xb9082b14892adc6819beaf1f67c9be9b86fc7d253e6463cd1f55d373c6628ab0c244af8fa763c8b52e4731746b1e56323c97798af1e4971ccb99b9a2b3)
(k 0x93cc54ab10816f9124793a51972c340cd732cc7133819861068fa82889a29ba02d7719d6858eb2e4a5314fb405beaf))))
(b 184
(b 109
(b 165
(b 216
(k 0x3a98c732fc6514c951bc9116cad1664a98e9317e4a956870bf299021f9728b125619663287331e268aa5227d967da6c498b6438e6a5)
(k 0x294912fcc532cb317e62a7b0b2d6629725fb0c5fa4640966629f6df03baf4fe31863994b34990eab15e4d95659972529a29f))
(b 153
(k 0x16737699aa80a130b098b0d0284c3c45a7e5148514cc52ae626a89bafcab84a03130bf205770fd16fb)
(k 0x4994aab17e84a7a658a559c2cbb02bd16595f92a59bec4056689a528a9727db8c59844d569d32ca50d548ace4a7d84f8cac52e49b2ac62a961ee7)))
(b 99
(b 153
(k 0x84aec569373f2141e6bb3397e57beca549c27cef9b9fe869f27da42b3)
(b 165
(k 0x1e667a09564facccb0ea0ce7305c612944f4f98e55aec4fe7a9689e9388b6894aaf03ed2d39d3d765580d69f15aee7e6886320c9b5998e91)
(k 0x4a4c73e429e67216ea43cb32c65afb0913ed156ba42558fb09fa6a6e42accd131cab4863e5a51532cfb87834b2cbb24293acd152964ae7)))
(b 136
(k 0x1452cc0ef39a95ae8fa1e44956af)
(b 126
(k 0x9d35409f0f409724eaed0b0b948acccb27e7790a859f64e966af)
(k 0x73adae416576318d6459624c95e4d90611394a049d559124b41c6d92e576732bc6142c4fc794a52d26c7e579729159d3ca5106398735d9aa5895e4e9960f25787e7324c675994b3b)))))
(b 153
(k 0xd945d1f12722da7034dd013bc266d55c95e22e0234db30b3ac5957e4de666a9c60e6bf49c49314ab23c87a2820453b2afc8f6cc4c1058a8091f0f)
(b 165
(b 216
(k 0x1b30b4f5454a5274d494c54d53ac4a527a2aa2a5a5a8a83ca6cb92748f314d99fc4cfb)
(k 0x25287a2a5998a818879c60245a6f6b3ed1323e9fa025f96693a074108f82a76628a2c14c74550f4dd039f8ab4b4b380c945c9b262a6f0b))
(k 0x12542cfb1f7310e285c3d3d24a559b280a6e0d981a4aa2a6ecb59b8c95))))))))⟩,
⟨(b 218
(b 98
(b 164
(b 176
(k 0x53b0c85a7e539de5a962810ef5d92a58a2614ebf61a741b5765181f539628f0226a325335cea09aa779463bce71231928d155398614d859ff1f454709aa9ac64779ae7cc8502b3)
(b 196
(k 0x8f18c9b30d0f11b47a3e5aa9e77bfc2cd362fa9e528465628129d1f0b)
(b 190
(k 0x29c619ea859fe3d4ff42d8a810e24a88caeca730d8a4d97e9d0b527dfe2fd7785a7eadacc2167c9fed3558ff3e4674c51910ca75d827dfe1f10d668f)
(k 0x34c2ce32ff30ce744c98c3c23c9d899e60815ae4d7758c9723dfe06736556812c4ad067484d9408c656ace171f))))
(k 0x8ba7ca923d1542c254652cc9e4d91e176bf2049d19463a6c2f9e677acc78a3cc60ef5f9125f45c04ff3e4236b34f88ea548109fa9d7e5a92546d2f47566630a94fe327991f4b47c8b80bd4e5))
(b 164
(b 182
(b 125
(k 0x8101c3b1d69d2cc2055a4ecfc5593e57a3d2708f6c9de7aa1ec1)
(b 117
(k 0xff12760a2a7f93a15e5d354a34bbbd2d2ea579fe47cc14c49f225b290c2c28e6a8f836cfe529892d235214d682f5)
(k 0x4ba64ab027a049555b4cc132c4c51e5f9a6659ca13140982bf858c1093b94c24bb5c48706cb77abcb71028c9de7a9564847ac64ab454f947e7e3d52913e51c665abb)))
(b 176
(b 117
(k 0x25a2d52d495ce26b697ac7c16b3b7a88fad64e1374d968366b6f52767e8ac641ce972d6d22575d47e9a5789d1c4f930cd79fa2b21057a5c9b738ff5188cb64ad40a430b)
(k 0x15a5dcdc3bd56a6a3cb730c5f9ce0ceb55d8ab619a69d044b9d6a242e72052d4e4205370b579a65bb2c559ce5d84dadcab2058715))
(b 192
(b 181
(k 0x102bf304d3023482c3609a6ab394cb10224e8b6592e5591e60abc0975fcdcf260a422b52125cff579ea099a6b04ad18c9728db2b3)
(k 0x3044797f3f047cfdeaa5a430f2cd2745493aa2156e74a513428ab2bc18c7a1f9ea518aeb32dd2e05995db294c9cf5254bb64c2552e6c88e37d8d6aff))
(b 169
k0
(b 196
(k 0xd308136577132dc9513169a4216aef34cbb8abfc69c3cc30c1559965f9de13194db4ef5783ccdc2b66e4495677b64ff485670b)
(k 0x1df3130e2a89be477869acce78a94f89a3239d294842d5de5dc66c6ff))))))
(b 176
(b 169
(k 0x90a5ee6a7826e32893bcaf9b91f3f16ead90a4b877a54d74967e9d15e779ce5daa51f0e713e7e97a3a6194685a1a8f8a6c650b4769647d3b5351d12ea3384c31f28ca1686a3e51a066eb3)
(k 0x2cd213851337c13d668a9166593a8f9561154dbe45052eb332cdf9ba96e3))
(b 182
(b 124
(b 169
(k 0xd747abcb72ece3224c313b1c88561902858d74c51f30e82b3)
(k 0x11e7fa268596661a6e71abc13f2d61a324aa06f125a8c9662fcab85bcc409668c92aaa9ca282af1ed190a0c85668f2ee7e16611e6f30d5e6598e54d064e102b32754f2bc2cd03272ee6eef))
(b 159
(k 0x4fd5e8534cb31fcad5cc3be4e8b47c5495a9f93a859169698e7585b9ecc52cdea22ddf37)
(k 0x25cf93c4f32a4ad30c1c7377c9e2659669fa26819feb73ac3bcd32dcc309e4baccad47e7e79ae645896ad33b6754f3149d03da7cc5c3cc41ed6e1f97e4a98b3f22e6ef5)))
(k 0x25c45cdf7fa2a30f1d81add0f1317fa5e54bd50b39c85a3a81855c2d3b52d633c65e1a2ff39d3b42d638f8a0bfd1553cd10c75995f0b4b62ec1)))))
(b 98
(b 226
(b 164
(b 190
(b 117
(k 0x3d4a72d4ab42c4f0ab278461b8ab238859ec965a85da424f55c9749c5e8113147e329f)
(k 0x1b273b14d30fb464ee8487798a3e109789dc816baeca72264c8cd205762c58685afc39d3a226bb8aa1610247b4e621fd0b2ee12ab))
(b 198
(k 0x424fb41c55a2a849f68392f2944c4860e89b1d27176599f22d4b383a127894e77b842aca7779f658890cfc9d23d8604f55a048f254773cd76464593cc952150729d6701)
(b 206
(k 0x1667f9ea08f6f85a2b1f069b861613d0b7ac243363285a3e466128a8532ac1fd6a9530c5f334364e2849e608f1f90a056701)
(k 0xa7c851323c2533131e1689a0e6ca03273cc48616839b2939fe3651e0beb32fcab23e0256c7c90a16629ea55a6247a3f09))))
(b 176
(b 169
(k 0x59a9d1b0bf4ed4e54a7e6396a7747c8b08f6184aa8cd713d761950928d132453f5f832a9c8f25c831ad674b)
(k 0xf122c953eccd39ce138c8f2cc9b05f40916329c24b9121e6bf424170bc9e204973bce33bd2c37ca7599e27191707))
(b 180
(k 0x6c85d93e3645a5270bc4e33cc255e2296f16f9f659c1c57e528ea26e51f6839e2899022fc495c2b335ca527853becd147d3f4ec2fe765dc4c7f4a5073b853b4516f5)
(k 0x2ec9fafbece75150747c8b31c20ec5a585d97e59bee3647a16f5))))
(b 184
(b 190
(k 0xbf1dca309d5594a849a67d966ed0cd769e6739096f9f695058cc502659f6274fb294cb1cc895d87d9e7193e5669f0ed40a06206df2ac92708ab3d5033ccea166e139d8ea7)
(b 206
(b 109
(k 0x81c04f33d444e02819eb793b4e110346602769e6709eb4d15684a0e79a067a9d42ce02769e67a986c7)
(k 0x3867eed186429be5588cc04f59fa4268a052d0f340cf2559666ca7c3be06a7a4266855a147313dce689ea214e53e4d16fa542cce5408e7334bb4a9eac7))
(b 198
(k 0x166c712a949da4a50f53b152725e949f6d138423a4a819f24185e274c32cdde6f9f67185dbb4b30e7bca9d9b01)
(k 0x776fa4ea79cc5d9464296655b148cc04e112a3b98a7dcfc43cee809bea7a4e49d560b9c2a703bd52cd80a4a7995683a1e98a4e849cac70c37d9de3ecd331cc37aa023bd56d1))))
(b 164
(b 190
(b 117
(k 0x1cf07484486127ca927fbd53106bd05213e5024fbec56d129da7e84a02205ae9383dbee6319)
(k 0xd3465131195dc047abe5271015592a5f833ac4ab44d1f4d1ea55a268788f3d4d37ccfc8c9a6559ce6194f31162539ea0f6a513c812ad765ac24102b1619a6538f921e955d866a9d7efb))
(b 198
(k 0x15794a1ec55dd3b21e7398659a6277c9d0921e8ca267da7e176c72c4c32cc7f2b49749e4301)
(k 0x66a9f2177c049f85daa4b330e4294a0e7f892a52f584a7275a628ea1f3b51c2025f4d892c1d0108f55c3d4fa59f327)))
(b 176
(b 169
(k 0x226cd4bcf30f1539466398659c643c4e14d63289c242a44fe4ab3278a93ba273b04f59a126391e4e9466b986669371b)
(k 0x4ac954246526c8f2cc334f1a5a7e84c9c176bf789371b38c3c52d46d4e1274aa3690b9d6707))
(k 0x7a859b5e0e77896b153b23e1e55d2c31e432b3fd1d1967d96616afb7a9571b0f13d9d693a7612778a5434e36759f679a76a72ce0e0ff9dc1cfb72878afc8f46cbb2cc4a97e599873b18deb09)))))
(b 182
(b 164
(b 169
(k 0x1579ed04242b3a6a12252d760935486634f0b3609b31f0f24c9f28c9de4e9a612d51b5c952fd191b54114c8913cef5d9861df1d4846b9de98ca51f2ae5da8cc3275673f)
(b 113
(k 0x4a50730cd74e44b5868fa631309eacce58f849e0eb314114d02bf32e630b095d05fe282814a64216140a532147e7eef)
(k 0x232d31565f8909c566849ae6a96e212ad3048f6192a3bd77291465f95669a162eccb4fdde102ef1e70b30cb759c044667e8fa1611f409830b5983063eab2cd86d9)))
(b 124
(k 0x6c9e27197631ddeab464fb254f3394252e5909f2719e6b30eb7d9e6718a0aad2f0b3ca48f4d6822e987273cd1f77abc505ae5d9de719126181769e9f23d0b1de79d0566f5)
(b 104
(k 0x23e83a32fb3fcd93c4f911ea7835d77194f4af1dc2ce7661cc67e1473f8fbd4f3)
(k 0xf56fa5680ade6ca4e1caa93c4ef2965e4f3cd4f47c3cd866f9d6719de10b97abcdf2dce331cd349dca1527f1520aebf57cbcb715eb3c7c4f25ca57aa2d3f))))
(b 176
(b 164
(b 206
(k 0x1de912ec14959c850945519278ee4ead44a82a9c4ff35c9d5996e9720e54a1285a2a8f9de4e9090fd0b25c2747c5f4096ead)
(k 0x1150d38a9ae15ab32ae43094a527055a5cad2596a57c7c2273fae94659a3e4a56b579e6ef084ab4972596a12e8101c335996e5782ad775d0d773abd0754cac7b))
(b 119
(k 0x1464da56569563b8cc0812793a59be5c62749b2cdeb3b)
(k 0x15678a3257837e6eb3274d773a541124bc851f425665f9764e8a93ba7e0a345afc8f2d4bb13c1990225c9e25acc2ee7e9b857bbd192ec7727aa696f5)))
(b 180
(b 206
(k 0x9bb8c30586eb254f33fc1c6af7fa3a89b942ee5a60a328fa4a304b313d3147c8942dc2f51a615e794a6166092a252bb47deaed)
(b 86
k0
(b 214
(k 0x1eb5f3cce52befb354c105593d8a8a87f0715a62a26ed29a78a5e09eb72548b83983835ac459f66c92a709e6758b32bd82116d913dea304ad7692c609ca4092a709d6107278fcd17a9daa9)
(k 0xc16fbc4ff44cfb1e260952459f7070b36fa3a4a5f689b943eed694952ed))))
(b 164
(b 198
(k 0x7dca537364af3cc5aa8289a32949f67889dc85868ac1c12eb32ec812dc4f2b4960ab73cdd199d813d02b32ec55abd52ff)
(k 0x3bcf93fc2ce0e949de1df374a6174b12a399166095aa6820ef559a5d27364c12b4969480e3d42b4979bade7abfd190da4f9c256982204973055e7ac2e771f))
(k 0x83cbd6b3fd151fe1664f22e0e8585595e4b60cac7b0c1474f58f87acdc971dc9f15e0ca5b8f72159a3285b060f3b))))))),
(b 96
(b 115
(b 137
(k 0x99ae52979c1c7bb8d2336d1b424c743ce10db6f9c27f8ee84ba48c9263ea06879ee83899926f33dd92f108b5299223259b84c92bcc7a0a1e262e143e2aed)
(b 109
(b 157
(k 0x1d6af82a12879ca799ee425054ac633dde2c9049bc54281b6ce1)
(b 94
(k 0x24e29bf4eb10799a5f051aaed3c5093cc5c9e676a467309787dfa79849cc999bae0a7698c37d72639e2f7)
(b 85
(k 0x1fa9348ce93dc3b5aa759926f9c27b872c34e93dced39cfc1cd23759ee7887376c9cc1)
(b 193
(k 0x18e438ba930d5729d6749b6709e2630f7b79d2730e5939c27d9e6649b67895437de6729823acf13dce99f9c215ee53acf13864e43)
(k 0x3b4e137cf33c4839b6e93dc3a52fb7982768e13c4e59f90c394e1319d2788669c2632a4df057b24e131c9cc1072a1e4931b548733)))))
(b 179
(b 196
(k 0x46d61759e295b24b33847bb7c919da99a1ae5)
(k 0x10d018e66c96f9e26aa8659bcd1b48ce51057d972709be266df79a361929318d052f5fb2f038d5f053cced64966708f36f84cdfab3324af2e5ca395d31f))
(b 95
(k 0x59bb4e33a4f1384df040bece33a5ae6f9321ace121cb96795ee50e97283ce865f42505294485e684a7691ba5ae3a5bedb123424937292f79839926e576a0a7b824e5e958e5271ee76cf43cc25e2c9)
(b 193
(b 74
(k 0x2670946d6f54cf13547e9e684cbc3b5d270aa6299527b9aa669e33f1da7298e6b9aa78a36849c2305233b5d34f1da99a126b9be5e9c670aa678a0a3adef27)
(k 0x78886c9464c135cc73f46fb54252ed91a3e849fa3f57a47ced749e2e5))
(k 0xfb82b251910cd53847da4679bf4bd1fa60916319e2e5))))))
(b 127
(b 109
(b 155
(k 0x50bac5991947e667783be9eb390c6391a12ed24c10e5922c5391899acd27354c651526fd2c2939d69294a95a7e849e30510948eb29088cacdda60a0ee9)
(k 0x10f224d5112f1284b328c2be0e6194628a7120a919454ad1f49cd948ce307484f56abbcd3099abc813a60e51b94618fa8c87ea1a91b551377a06529d24250d12ce9165ca266ed39542eb))
(b 117
(b 159
(k 0xaf3b43a8c6228da123769fa9b4bd03133bc40aa684ab277b844edd297a4ea18c60cf1f49dda91a5707)
(k 0x4dbf43f5c2369b2909327abb44c9fe77883ba4f33f5ae579ea41cef2bcd93fcf5424fd4bdc2c1))
(b 113
(b 159
(k 0x14b4dc243bd170d41c0b72fb094a8483fc35065ebf41c5d69e9234ed25385274a4a34d88b77831cce0eed)
(k 0xfea1102848a1768c6829d283b84d330420e76c8d0520cc321af745bbc3e90f1f4bd76a0a7f9ea749e61c2ed44a0edb))
(b 105
(k 0x45aa5de75bb41fd2f759de708993851661bd4d33c43597a6bb043b5de6093631a12749e2e5)
(k 0x112db2e49b041d06ef34d16265da319027491333dca3cced3a47d264813940ce711e49175890a35d245b5db6a930cc1)))))
(b 107
(b 94
(k 0x6b3bcd91fd0541c1ef3d29dd6c320ca9384cf34c20dde08386a127ba0a29b25d6246ef7090920dcaaf)
(b 124
(k 0x17a779d2799fe1b2a76aacc0e939c75ae879b2839e2999ee7ab0caf37c1da6b4cc867b9b27f82682875c35053dc671dea19ee82b64e61aa2ebd4ff2bce312f339fe719ad7ac9)
(b 109
(k 0xd93acf1394e3021ccdfa355ee719e2799da828e33ccf748d093b4e74d186709b21b27310daa698d5729d2789242e5d66c9530d)
(b 129
(k 0x998e6eb3cd073d4d51da5e9de71830bfd5e54a5c1dabd15eff19cd92e5ca799c620d071c49b75a14123778e2b9759a66b8b6619aa4195291)
(k 0x11325dcab303a64685598d93fceb679c66aa049130c7706cb3ce69f)))))
(b 143
(b 109
(b 148
(k 0xf73f519385053c50d424e5042b05da728fd3dd0d4650975a0ac90da2a9f672a6a3b5c2b3)
(k 0x3ac8d1f4850fa8b2cd210ed369e67a9ee789de3e9d67915423e554256676b840c6e54bd0d4fe4678a3e4cde61de434fceb4651f119999c278c9cf382839c8c6322c318e645c9deeb9))
(k 0x3d49f30ccf294086a5cd66d7284dbf4c127c3bcda244eaed6c891304e50ea48a46ed425c279972b3))
(b 147
(k 0x1b48546b24ef3dc932a47f26ce925c99294102837e8c67483be0e7ba7cc93f5223f825efd7da1ae53a507414e33dcf34289b0fb72889a05d26d1077a9e67f9d43f5ca799ea74a3582b3)
(b 155
(k 0x91b7c7d3a4d32f4a50a1699ca3aa0e116813bcd33b4e941cfaaf3044cd2f7e842b4ca11d47d4093e488215cafd3b4d33a48c9f50553982b3)
(b 137
k0
(b 159
(b 129
(k 0x7541c7b49c6c95eed0634b97257982419265ebf424db24ba0e50972166fb539b60bd3fc250d07f20e7aed49d230fe3c9172f10d9397a91a3e95c1d5e85)
(k 0x5396683a12769d23fc7557894bf4ed2043f566fb36d073a42666322c866cabd0acf))
(k 0x19ea59fa919da57a847127d251f5033bcc1)))))))))
(b 159
(b 162
(b 123
(k 0x8129cc953c9f92e499523dc7c5319c27a6e9dc5d2b0a6a29b2338673669e909ff231068487e9492e1e62ea1a56c1)
(k 0x8b99e38cf4db2ccd70cf5c96259a341f4cd2e5523d94aa7029ab51f48d0a6d9ae0769fe26753c58e8b99e9b))
(b 123
(b 164
(k 0x9b17d4e58946529e4bd20ca12cc20d92af29e292a922c44d4e59ccca6204af5e94a0b390ded6129526c7)
(b 174
(k 0xd5539ec253274dd16146938de8b25e9e33a1259937232955314f31caf459829394a3da0c5290e7a98e33966931293d8fe4b82aa5d11a7842c7ccebd)
(b 184
(k 0x57a4677a864994f1336d1d4a4bd2760a71d4ee66399266ab062bb4f91bd407b5c9ea539997a94a462867f1cc932f4832969efb)
(b 180
(k 0x13b3d4fb3c5834ad271ea6097a9dccc3d666949f693c8cff)
(k 0x13f0ff54d7a0817a9ee66a1a4f37044deb373651f45ca633a4e1472f0af9fa674f49d068b057b1d1741b043aca66c8fe9f92e52a4e514ff033baca693a2e9f23)))))
(b 127
(b 165
(k 0x6f3ad3e469d97b110a3458e65ec34f10a3899e2a2a2aed)
(k 0x2994aeb2ccb128c292f5899fe81a1290a2e76853579b67f3c43a99a769e2a70c129a7691a220fdfa9383f2cca91cc931279fa432328d5376a2e9b))
(b 143
(k 0x78cdd112c4eb45cc13b4fd2cc3f5725a9365984d9e453a22b92ccd92c4a652c8c91a2284a1a7a9cc42536889fa5296658a4c83)
(b 129
(b 91
(k 0x7eaf49320caf2b4670af2f506339723d9261f73324c57a2e51af4a73d17a0ba7f1bc7357a2e3da3424d5a48d093b48359a2e9b05f5e94d3ed174a4a63d926a7)
(k 0x498794dab44a57a3a95e3c8ba6ba3517036bbc93569824d8bd2e4eb37d4ea3))
(k 0xe322627b117d9fa10d3fa466d1549b7a9de4faccdb29caf07d539423d4b94d9da10e715883b936a10b92be7a9193653294831425c95ebd1cd1acf))))))
(b 123
(b 149
(b 167
(k 0x29c5d1cd15424a910939a4e76a4cc1098c34e282992849ead51d28498317)
(b 163
(k 0x834cc932f55346ced4ed0d14a7d0795296260c74a908b2c8e6418ce54a342c98237926548b13389899d1353502c7)
(k 0x8a9fb374452500f2a96a94e663997af34243554e8e961475ea5097a92a3658858a04a505391a66408b25eaa58e57bb4d71179e92363d4163a9a1625493c8bb063ae9)))
(b 129
(b 163
(k 0x458aa33bec5354e7d134a30915198274a127dbfc28cba3e8f24890b1d1fe459ea509723c8f53a552f1)
(k 0x8503eb04492463a3a4f73eca97fb7c1fea93cbbced29c3cca33ddbe769361eac1425153b4fb5397242b544583060a41b5493284f21cca3539d2f1))
(b 124
(k 0x4894eef3ecf11334d8e6419613bd054253d54bd4b10ff399fa45d3379a527d84bc7523445ea0a37aa771d534fb4a51774885134eb05957bfc3d1f4475ead54a5eedf)
(b 109
(k 0x535153ec5c9e61cdde8c8f68aa12549da78877aa5151618a9de813c47ba46889cdead5)
(b 94
(k 0x1fe849f68ab7ca931cd73c4419da78842632f16b8f615f29c7473204933ddbe1de73091bbd37869e684a0aa9205aaf5)
(k 0x34c3652e07927a223f529725089bc35053b509444c754bd41aec77a9be76886b7ced7f8499deed3dcfb08aa94f2f52e5aa81))))))
(b 147
(k 0x24d92ad31c7a986212ad45c2f612f1212e9649c6599fcb11d27198e618a9648e659a342a5b66196622ca93c442523569b254a2ee93f5113cd929b03d5ee489d2b34f98eef)
(b 143
(b 165
(k 0x1eea31cc136ed6397298a22a90a3205726494f3dd273f53652c8c91829a8c734da0a44906c107528db2b3)
(b 129
(k 0x3dcb93fd251c48d154a92cc21479154a94d8e24696692946ed0555694e29cb93aa7a30546f11525c8919eead28cc11cd360a49b46471144730ea4d8e22ab0c7953906eb)
(k 0x4db3c890ed2a4894d9725299e3ec0ca32c4a71233dcfb454b1494931dcf31cc7d2954edf0c78190236840b1c6d4d9beb3)))
(b 127
(k 0x7691d294ff3d515334f381a625c9e23051240b6c1533d5094e6dbac76bbcb3)
(b 163
(k 0x45a849f1f4c328ca708ebbe4a06b56cbc47552a7bbc9a7f860a6ca72a47319cfa152ad26c7f0fe4d8a6538e2c107d26c2916582418d6389ce7ac936cb1)
(k 0x74936853bc91648fe45b7ced38ccf2c4f1))))))))⟩⟩,
⟨⟨(b 157
(b 119
(b 102
(b 111
(k 0x41244b5174871b4b0a5cad0ae4895a15d2e4394ee90b64894e5a83e1ad5a32d2ef7)
(b 91
(b 153
(k 0x87a1e6aff4744f5ea7fa8a84a1f0708d30e6a9c9f6b0839cec55dfe9ca528145c15ce619b0eb21eb35515635260ef9)
(k 0x74b250343c21e81c55d27aa623eb0cb533448ab27aa0683935194511847d1cd61244b33d586f9))
(k 0x2d9845f21c438aeb51dc1ddf21f85e2f9cca712e408da399164c95e449666794e16615cb43b9cc5f29c31a5d220917c9dc8921d6acb)))
(b 109
(k 0x1be6595643ad42e9968ca6287942689323195697087b0e066fa2cad)
(b 95
(k 0x689f2a11f4af37cb5063648fa20e6b11d6694d6644a5cbd2b41d8ee132f72d4485ee631dd2e619022b95aab)
(k 0x55a1ca10897b9a28ba9e3ba5c21546569166696a2cc631dc89344cb3e52e0f937cc697204472b55707))))
(b 129
(b 131
(k 0x59a5c5926c9d28c7529c549ae9e8a38e849bedfe53a0e912bc0c68d4b89749a5a5d8ee24d527f9364e90e45b344792e74a7a96a8a8a9feab)
(b 147
(k 0x24c8b244a9274ad0fb85a2ed10b34d9628b99a4e97a57827afb49ab48d284b128caf61a14bb)
(k 0x215bf0734c669d29e885aec8587849a153d41c9711647b4dfeb11be4da7a46a1e94a5a2430926edf25d0b4148590e5390a3f8574f5360ca9e9052e56ba60eab)))
(b 109
(k 0x11e83b0c24d869ea1eab4b4bb2cc9d28c43cfb5d9a634d21559ea8cb849691206574a632d11a488eb3d5993a0f29b3a48aa0e9321d56cb)
(b 131
k0
(b 149
(b 111
(b 171
(k 0x392045d15a5889e5a9362e90e4b823cb51b18cc54fcb53fcf4292b348986448e240ac307025e1e3ac5cca4790e8395221eae9feb52152d2b502d3)
(k 0x1af1d40d3d25cd326c854b50f04b9235d96aa242a1707))
(k 0x2eb0d0733cbb08baecd3509365685aa349d25c9b45d66e113d7c9fe83ac40ea8145d5e5684dc5c8159a0e58a1623cf926d86d7))
(k 0x19eb10699024ead4bb2cdf2136688ee62976b5335c2116af2eca1234a36bbd4ab))))))
(b 155
(b 169
(b 143
(k 0x1729d28cbf2d44299a5f9be5aa84ad24423e7aa7216539fa479ae489124e8194eeb523c913ec8b5095abb)
(b 179
(k 0x91a8a9ab49129c9b3253350b0655a91e4a8e25b84eb3c8f669ae5f9a262a17494844a8574ff515b6855994614ec52457e28aa4a6cb53148922d6edf)
(b 107
(b 153
(k 0x234a70ee53aec2168b2ecb2474ff3c85d53966bf0b34d94eb7)
(k 0x216d73f531059cf59e6bd4cf94649b34cbf059cbc8934cbf928d78c99b3f05da54b32264a6ba330512d31d4d06ad25f55d4b54d1c85aaed2d334ca26cd32fcbb7e85994f25334fd4667a2ed6f49))
(b 98
(k 0x509dc8531c8f0fd5392f254a7414db2b50ab33141fd424e89d4f4e24487ea84952d5312451a25440d2a9ebf51f53aec1451b5bf3d5391f2cc4f35c29cef3d1669127a59bf576bf)
(b 89
(b 215
(k 0x2cd36508e2c7274cf3e4df484b70df62a9c6ba7a5994ebb)
(k 0x4f4432fd2142c9108c4d53669a425d9725f9cc22d724a92e2ccd1244b71c53614eb742c4b936b5334a67ea0a2d4a72ccbb2748b2fc6fa162e9f238a6cc783))
(k 0x12131ccf2cc3f5766fa9c9b1424d96e2dcb334cc7298951dc8f5e97e29d3f2ccd326cbf047b1d765b97e4e9374912a6fc84e62ccad13d6f922a92dc90a6244ad45756e90a6cbb3b))))))
(b 164
(b 181
(k 0x156bba4855aee1f4b14d818da2ee1ea2a32a715e8798a6593140d566ac842b5568c94287b4c4855648942539a65988b0be59a4cc51dd76bf)
(k 0x53c64177153fd1a2ed4e5fb6c9b14e9382edfa55a9e2a6ac0c22e627e903464ff43c88a2aab408a4a6c84936218e6b59db4c36d225d99e8189fa3c932b4d56697e13d3695adb2fc5fa4d453555721))
(b 171
(b 149
(k 0x2c446d1a7f92abb2dca11c49b27427b452b57682a2296afccf25a7f92d3fe2e82b4c1bf455899f07)
(k 0x33c812ed2d41521107679a696845df6bb37d0734e42953fc205394d96648942a09f646a32819760955ab3ccd2845d2acd537d079097eb7))
(b 181
(k 0x11b212b424d7e47942bb26c5dafea9b0e48890a3e8a26d5aab0933f8c62ad0f485192fc725685faecc52acad2783e957452b522a7)
(k 0x5399a8bb6cb741cfb46423d765892a839aa5196655936df04bb7cfb5bbfcd303361ebb2c4c509363a1e9faadb61be975b9a245c479726296edf2fc9b1be4790eaa9265da7a24d2f26cad81aad4f21)))))
(b 153
(b 169
(b 143
(k 0x13f24408273196ae29a7e851b4b51c56e9b032ad576429024b936a123c458fe4697a4b9020ca8b2042b26142c9745922995fa8c1dd32428e23196a5c8fe4d8bf214b94097a4b9154f4a32551ea7)
(b 119
(k 0x14e8b022ccaa72448983a5cf928425cf730c652057e3896a08b39be4a3514912fd25474554d94e99029afd2e459354744d6767bbfd254a5369794e116a72cc1ff35526ae4595765e229b83a14bb)
(b 123
(k 0x2a2b6c1d3549455efe7ec54bb11a7d946264db30df256d4519cd922e0f3d14259832a2d4628eb254832932a32cd2e5ec7425d664a91a7d926629225d87babd32117354e4b31e51924546ff)
(k 0x2ecef3d0fe4da0eff4bca7))))
(b 170
(b 175
(k 0x2fc41ecea8a3a46a9690a7a5fb2426d664c97e5a84da64851cd0eb7)
(b 181
(k 0x29c5fa6ea4c1cbb514d34951d0b35459223c710fda2a324c8e287a4b6553a06d5)
(k 0xb1067adc8b2ee1e929aa19f077ca3b114e429cab4a4d326e1e9a97e8e855963634441223d1b53658976b77c8236a24bac4c52dc25ec65a8da093b1adefd53aae0f21)))
(b 175
(k 0x4bb3c25e7ab7aae5450b83a42a5b24a890e20f1d4b90251976b7)
(k 0x156b4c1c354972a5b64d95610b3d43c26c72d5538a75a4b328cab06a995624dd575783c54b714e8790f2fc489b628b61538daab83a169fa3a20eb12ec1c60e5d932a76a853a5d6f21))))
(b 164
(b 143
(b 102
(b 111
(k 0x42c8529c9d43cf9)
(k 0x4854e4691efb36cf940cc33d481856b35ea7c9fe2fe16131a2bd4fb22d2740d0b017cba432bab586851163e4b590a360aecd7a94e3ca167f8b32d4fe15d0b245252cccd2d43f29d5a99))
(b 123
(k 0x852b414f317da1e8a9f25daba7f8a3285ea8b2ac21e816d87e98b212ed153fd25335f614ec3195ea102b12b4ab2ce1693)
(b 109
(k 0x11542c3c32d425992a928fd42d1547bec24d9298912f5)
(b 193
(k 0x31a3cb711e4a9ae49a168792eb1031bf51e618e685acc5dab40a6995998a3b93140c7f50839a64774aa1eb513f25e06a2a1e858f942d268d95aab)
(k 0x8da2ab32b445606ab3d443df685992559ea42cf5284fb22e622b4a12ad292ccdb3253146c5abd67a8d)))))
(b 147
(b 193
(k 0x7fb6cf940cfb09398d1e5e95a4d926fd0634793656926cd09340db6ab022d8eaf2cd1e5d9425595ac3)
(k 0x122f5324fd22ac31fe162853fd2946df663899245ea8d2ad03061932ad8a85ba44c723c857aa06559fe9b2ec10aa8c54ff7d976132429232508b24d3242b34c57a956bf))
(b 149
(b 123
(k 0x4550a55c3cf93d43d5f22a50987ca49090f8a85d9c6167aa042169b3d50ac3053c861e8e98e8d9fa7da4a1fabb30e2a167254f5ea09e8149d1554cfd4961693)
(b 171
(k 0x3d4ab27458a2a7acf4cf3fc40b4cbb)
(k 0x9ebd50b46412ab529e0610b035b942649764e963153ec30d164d9564b921254852d43192685a4aab63c3c64a969e8fe699365b823d026326c855152508d2c90a4da4d56ff)))
(b 171
(k 0x18955c85153fd3d4b4fb063a6d6a1215ea654955dc431d02748863992b3b12131dfaa7a4a7f83fbfd1b05b42a3c9726cad55ca4f5026d02531dd6a459fa55a8c5896a4d956568479cc9b31d16c3)
(k 0x12556afcc52d5032ccc9)))))
(b 149
(b 181
(k 0x12504d9d61e83a3281b1cad454a2849aed7f4853f87a3a92afc6184f514ad5f92223ca92b49b90a0ed7)
(b 193
(k 0x10359b54b7324bf2ecd706195ec74798b0f0978bade388cf0712e8e94509b53afc9550449b1e1e6b9670c787aae81d74abc5e0eab)
(k 0x22ebf1d503504a741c2fd0a5d95aa5a0ecd26c23eae4e95a206854d976c3)))
(k 0xab19210a5baacc3819f294a325d94e26cc9454a725430d36f923d0f5742ce0707908bb325fed542c41d865da5a7f84dd152106b48ab4bb2a616d7)))))),
(b 86
(b 256
(b 200
(b 108
(k 0x95838ecf531c3a9b68b21e1b9667794e6d9767aa7c3bd4e81a6210f9f886a75590f29d3122d8e6bc4429c6e988ad0dc762cccb3acc70f8aefd)
(b 120
(k 0x2acb3839e2a711555a0e78a54d70c34ab2443d11589566b8732cd312a4d783a7c475669898efd)
(b 111
(b 60
(k 0x4452a32dfba52a43b18c2c28da74cb2cf4a07cb31fe6e9e9529f2e67092a949b62758ea99b21230b31c9529e6ec1)
(b 48
(k 0x76a79bab4a918d111316d95209f373bc5687a4e8ec1f1d2a983a229f)
(k 0x1154fa170718241d0b29ceb1844f3047f4fcdc2a60e36d0779a2a1da222164f90ec10acad0ec51d822b9665493cbb9ba7e83)))
(b 117
(k 0x27dd253a167aa370713ab1a168db5c4f9ea88982e11de989267e982c7)
(k 0x9f04297ceb0bd5a619769d04f95307748a90f12a662455d25861e9f38ac4196bb1d9066396214ecb2c4c72fa8413f1b29c7331d7660878a2a81b24d7186608be7ec3d6241875b24ef35d5295)))))
(b 204
(b 179
(b 117
(k 0x1629f1b4a529ce125442bfc3853e4294e9d1638aa6290a36ab1625c94a888fe85982c7)
(k 0x7156a74a91d2089523a62a87ac48c952b920c43d62a5061a76325062a8b9969503fbf636a69521211ea7cef2a51145c7f6592145d8214f21214eb51e62262a3a9c8533d6342e2aab))
(b 165
(k 0xcb90a9cbb09f53976e133cd73fc4a956619e27eb1d0b1754fa7e63986c1a1715)
(b 137
(k 0x464ff4f5211318dbc45888dd1d4d4c53a284a5255970f027e8f0f8c956274b12cc954a59315)
(b 193
(k 0x25563184ada1e6ba631b3042ad9687c2c5092a60860ac55659b1c05eb32e4ab6a94a3292a32de2449c227515254733061ea7)
(k 0x13ea13049508eab2e40aab389898ba5e26392a70859b54c73854d8c8529cc9d2ac953061e1572945c325ab192542ad93151194e9828ac3e7aa7)))))
(b 188
(k 0xc11668c9824a9d32109f3ae32819113a5218a9c278854c64a53067aa715f4667299864ac4b3294c722cc11fe8618eab2a4b31fe6307)
(b 208
(k 0x87c4531324f5555432cce907799a1f190c93b94a599724a9563fcf42630f88a369e9e28e9ea01cd4a9f58c3ccb23a99a16e18cb4c8a9c2879e2ef)
(b 184
(k 0x14e63c853143d07063c65de8aa1e8e95b3bd192ce421966aa9c2cd86529fac798d1c2554a598a3c550743d4f33)
(k 0x90d5d394f41ae83c84efaf8356535f5388f43060c550f53a1675ccc14ef51793129d722398347))))))
(b 226
(b 200
(b 124
(k 0x9d224833c49513e58acce131c23a6e119e641c41e6337555734f57f3cd06ab)
(b 104
(k 0x8aa0eaa92a8f9155551f659d6c909da18e23fa3ed70c96b99655cf53f013b618abc53d474d764855bc541839eb31)
(k 0x2a4ab254ef57cf315d9892a15b153acd72cccb649eb370c9588ef4a9128f94a8b)))
(b 204
(b 242
(k 0x50632a73f52d4a4f14c427592969f2948e18cb4c60a3285a52ef1e28c8ef2cc11d06ab35d0b60a627a82cdaec132d1b4c5fb210a5658272cb7ca6274aac56dfab3296428589d8c82acd5412ce2b07)
(b 212
(k 0xab3f433e0e539a639a7c7704f41b0407cfd4c6de29cab2549e6c82ad3f2147d8247)
(k 0x3f414b074f9facb2273f05dbbd0653966c10b3299fc989a68a817aa4fd53a7e156836084e952c161d3f238fd304ff53)))
(b 88
k0
(b 192
(k 0xc357c4f6be9f3bc02b4acb5068393ec122c3bc564f92645ade4b95a53972fd)
(k 0x149af8acc150c988ee1218c859ac49d2accb1ce0ef34f9de45869c651d7e983470659aa9f8c832ce14f8ef192ada6455192e5df3f)))))
(b 200
(b 124
(k 0x13eb1275927131cbb2b4830534aa7a5d9b663885bbc9f0ac874b4bb13c275de638f24741aac41d2a709765894e56a3a3f8a6b3)
(b 117
(k 0x4442c49e5292b0736ce11114995a3fbf413e0e6b8cb41e5a1630735d1139a7e9f)
(k 0x83c3c733f52d3d46322d1d0a52061f3f0789c4a55898e0dcef07d3f204c715d5731095759c250a3a2c5aefb027d4ebb6494a7e89529c3653a53a7e9f21c7f15d56cb)))
(b 179
(b 188
(k 0x2e47492a7ca625c94ab135ccb02565a52d6c971fd3a3f4f9659373e582ab0ff9baae4b8c12997225ab1274a725cff4a84f8a7372e4feb3)
(k 0x2ce3241956789fa85cdc1e2f90a742e9b199b8255629f20cb93f4305065caae3ea1d7d33))
(b 165
(k 0x222bf89f5c94a859e33f5bd574c4f309d8c956619137e9e285cdc09fafb54cba0a161735f7e82facc4713523aad831f)
(b 137
(k 0x15f4cc3fd927ec7d433d43c5927c83b996a70e37c9965d92a9f8ccfc3e6362761e78a620e3a0b852d3e633370f99f8b332d1d12a529570f3fc56e82a1be6d614b0f4dd333e4fb3ff0711)
(b 109
(b 207
(k 0x2335b05cbecb31cdaa789822acfd3059670c5d0f04facc9539847255827ec7c43cee5ca3e43e6e52865acca52e49530e333f)
(k 0x16745554cb384eb3c49f9e3030a16a9e25594a59cc414531d664ab2e5a758fa4e986162a131c9d1f459a5a750ea953adab19055c7ed6182952966e295192567f0f))
(k 0x50ae42ccb98c9567ecdc9f))))))))
(b 76
(b 188
k0
(b 236
(b 200
(b 174
(k 0xb5509267120cbb19660849bed622756a9525216a9f708fe7aa36b3)
(b 124
(k 0xc654912509c443d427a90e6c9c2830e65a90654a5439906318feb3)
(k 0x12b8736c912852d3d41952b110254e2c9335628b095318db41ce92a52d3d5e628269e663e2a475926952d4891c27a9d28dacc8e0ca7595ac935cb52ec8905ab860e6d9eab3284be9f)))
(b 179
(k 0x24e8e1625aa54ef1112d879661d247a1885a4d45959eaf33351b1ea7499a5e5414cc633f52a18d9930483444fd3855613e913f4633a51b305671f)
(k 0x43c7fa1efd385154b4f53e43e53143e8e3850f8fc440ab96b044b6a63c8c17096afd3a63e89a2a959b208324cada39672d4e53155c732d4a096b2b88bbc7f)))
(b 200
(k 0x153314ad1f45b24ab2ccdb04ae0e64a86071cf4a74a3e12a5cc1cdb3d41747d529f1313ccbe5588e4a92d41e3ec1)
(k 0xc97980e6b95abcd3e779077e91660d1c5ad3e1576b609ea6984b5df53107a381eada4cb97e9171f4ac7f))))
(b 66
(b 236
(b 200
(b 94
(k 0x162812a6c2a10e27594665b248e875bc4c387a568f83fb05fa95)
(k 0x9314214e7f3d526632b487137505269996b1107098eb33f92a2b9068899643bf42f90e5595a39952598992844c9fcad21c4706315e6e0b90e23aad06c1))
(b 179
(b 111
(k 0x25460a0d4723e9315e15a5cad1fc8736422a5798d2e075a566697549b28895a222633f52737)
(k 0x11522a899b2799d67eb251147c305865aa2275a824ddfa78a54096972a4938fa8e0fd31a5c83304ad4466eb3))
(b 165
(k 0x30f3f47d4108a9b6ab29d2e3f97656cdc23e83968ab20d132cc9530e6e5aa82c114eb598ea08955ac4494a6e98a862546329cb524e3efd)
(k 0x4dd2b4c4fd3350325495a2a60aac499313f5aab30c18fa62969fa9ba570f078a1f3764825526ab8887c9671147dfad3))))
(b 200
(k 0x6da0c64a4cb92d4f521c7f0c7989de262d54acb13accb13795cf5928b07145952449565997f47ca91427792a59cdd06c1)
(b 204
(b 242
(k 0x65cacc10cb53a16a098683c644fcaab293da0952a3a5315169a099a588ca6b895284d7788a907f1c506c129d5632cc14c5fb21)
(k 0x1190c125e16a930cf13f41568a93c1f499824b8e645d1c4c632284951cc8b29d82f7))
(k 0x22a77364c10a16083b917193a52b539190c73b92ac1334b977cfcfd1ea8391610b96bbcb541c8b6084991dfb1f))))
(b 204
(k 0x60c0e2b91f53e459cca12ad5304fc55565d8922b8e67b87f95ec93f4bb65a0c0ef7484cee4f8cd5dc9f399163f9073d4c92b506a9)
(k 0x13ecb50cd922ca954d1b4ac324b99e9165290605cdad3e3bc65a60e6459dca520ddf3f1b614f1941d3e7e9171f)))))⟩,
⟨(b 131
(b 162
(b 104
(b 157
(k 0x3bd032acc904f79a072d3950704f2ae0e799cb37)
(k 0x23c8917ca1194770e54989e711a672992739de5b06e3f9173ece14bcf11fcb607f24c6cf33dcc672ccc7da2a839a63f91541dde728ef1fdd6790ab8987b1fdce699127083fc15de9d))
(b 98
(b 64
(k 0x40d073bcfb3ad1543ce5236f1123229e70b0752468a558f2324ab19531225c709)
(k 0x25d16969b8fe0b3173c5b25589c84a2a919b22267517dc63c6364dd091fcd91e6166329639a5a71a2a8da164e8d92748d1947917cfe1788da1345364e347c426327517c6e77))
(k 0x731031dd0a448f677956489cf4504b3b8862f8f7330ef3ba741cb3f27a469b83ac25233b8f6e31053950b2f9de488f139c3b3bce548d428f)))
(b 170
(b 113
(k 0xe73ace33bc4b512445ca85992758891fdde9f12d319ca219da85a3c4f9d68b8fe718be859228b)
(b 99
(k 0x20655a2287b94c93ec1dd563f92ea79e245bbc485338c827a4c6f29622e7)
(b 183
(k 0x2929999281b95054544fbad0b1215f86947d073cc596431144e8a48e16ef3ec998ee3f92645a7e22b1948533444ba22e99c65114dc9322cf2e7)
(k 0x77aad37324d342cfb39c25e6e4693a5bbac38ceb89825c9fb0b8c9390913424b527d1945c4596a55c4652e5))))
(b 178
(b 161
(b 184
(k 0x4b49d2d48b27c4f8f6999270f)
(k 0x85a2c87a7cf145c27cefa281ee5e9f87a2f0707f176be12b174593a8781eebe8b974389129d4fc640ec5306d2e1991604fc1a253e55aa60be8b13c732aca511cf60ca5f11c9f2ac971124f14d2737))
(k 0x1571538498a325fa5a55a6e85a0e8788b1e50f2ad0b64bacd304c5c65d9ba82afa5a45890b252a949c26cbc405d92a1f458c889d14af839e298a1638c8796aa0a1624d57454c64620f4543e22ef))
(b 98
(k 0x6cc8d0346d0743d0b34ce31ce9492a55bbc1cad93864644c81a367095627a169bc8dd68786cb8de288c244a89097515739de859d6718afc6d37424e327843e32e738e22f3)
(b 194
(k 0x4942d49f88a12e546cd345ce1085b660689a1a87a1208b4ee92a6c2d09709467dbb4489da84a2e5a9564fbac43e16579f61ce1a839d6718394e6af28b0f254ab8893aef)
(k 0x85c1cef0d945a6ef10e781a1e3da1a9da2e72c44e10e586a228d92243d1b7899aed18c9ba12798f63fa22334f14588796a45b9d0b38c479f6889c29ba530904beb6e74f9e25abccc733))))))
(b 159
(b 129
(b 162
(k 0x4851a3ac5d2f2267ba466fa5e788bdc549d1f683b649fc862e93137839ee0539b89c236423a9dc6f1ee2e76a5c3ed071fd13918a28f41d46f151214e9fe2e9f)
(b 170
(k 0x132791e28f2147508d98932429ce3aa2c34a765195e7388aa748b4c9e29f)
(k 0x2acf127c1f7331c4f550ca329851c2c753c4e6364f51ecb95e93f0d1b24a4fb3c6169395709246398963a90b5e9ea5593e20e714a50f0bd09246f54dd2711)))
(b 137
(b 184
(k 0x935593eed2e5334242d5454a50a4abec73bd4254f54985c9d51605ca550f1de8a752d44cd72ab3f94af7)
(b 180
(k 0x777aad41950f78a2e3f91e10a935ad1527024c9e771ec7f38e8aab)
(b 170
(k 0x456466f96a929eb3f0ab4b96a31a5a499164a9eb3713a27e45d164291a6ea7a671712a12a8b5c95727)
(k 0x13a919f64ac5d3744d0f0ab43d0790a468ca4a96a267dbb4e33d412b214c5e227dea9da4f0d))))
(b 123
(k 0xfb424e9669095592178b6c22f07425d286a2245876a129325c8b709de6c95f0b3dcf51079194a36498bd61a3d6229388b13188bd54541c973a5eedf)
(b 149
(k 0x1e32790c0cfb26681a167d839e0e989e3150975ba47214b42d94b0b8ba26879dae90459cd72948ba3c92a57c344c5f68392a55a1e77c440eeb174a4e57a1f09)
(k 0x22e4bc1d133c4fb3d47aa7690c3428b17459eb1149ca28e34853b5166ea7a2e41e229385c9ea34cc4990f51e8ea34d1516f7)))))
(b 155
(b 180
(k 0x2964ae9164b50bb498eef543cfb3ad270f5929a617699b6e4ef1089879620e6f11b4811f57e479a68c9670b04f7482ee8aed36ce33c5265e9d6ab)
(b 178
(k 0x1e2fb34d234642d646ef09d4f9de7d96eb31073bd66ab2fc22d2377c9c2067e7d96608d77aecab91c2c09fa0a2e9d42c8b4563255976e7)
(b 162
(k 0x455bedb48445db7033b4ef2ec0cb1b2cdbe55a3e81a2a78816edb4f8ef1748df74539c2fc8f455da8ba0e59a329b846aec7d464b32ac558de528febf919e30b)
(k 0x2929097e78a751522a8fc0cf508f91f3f1cd265e9670b0779cc412ad19859eaa297f23))))
(b 163
(b 129
(b 103
(b 167
(k 0xdd1508b5c8ba3bd5c4c60a849fc9749c495e68da4e95)
(b 125
(k 0x6e238824fa4c55214a317cb903aae46e2f9b24aa2c10d46259263d84131896c350539a3c82a127f)
(k 0x28d3d11983a8a5185c9f62622f0f41d05739d424dce4caacfb1073edd226319264ef7ba1a16c45eae9fa2a373bc971fe0a9f)))
(b 96
(k 0x3c4af1740edee45886c8cf139926a302597463619ee4986349de295)
(b 82
(k 0x1e48b3c4852e49125c1992e7495e3e972a30793aa4e10f91a2c6d618969d9ce95)
(k 0x499161dbec2492278a549f4546d1d48528cab0a32e8da256128aa267da62738973e845a127da54e978889c55073c4934255665))))
(b 149
(k 0x13145ced434559ea82a1e459da86c8c989425b8fa4a9defb3cc43c8b4a9629896e42d053c4f34352330c8b5f9cc4352a79a0a778fa8f1d24a893194631fc4b30cf15f97a24d5709)
(k 0x246ef2ad09274a12dd0308b8395e22a93435033d45150f23e46f73cd86789075bb7ced3ece7)))
(b 167
(b 180
(k 0x45c149546c8f2f4e91278d9d27a82ad265ec6c42bd4f749d05a2a16d30b12acba7ab8cd9)
(b 103
(b 123
k0
(b 119
k0
(b 137
(k 0x10d2628da1b0f45cf74144be0af51216483fc1e62769f67aa32e910f829e6193252ac829da8d9e68b9570fa287323e4e95)
(k 0x1310a3799ea7b82971587bcd1312d98c5d2b1178389f9b9ea4bc15ce93b24ed))))
(b 173
(k 0x3a5b686cbc26249b6cc334e3671992f342c989a695bb41035896e87d152142db68c99317)
(b 187
(k 0x27c25de64fa1a7b9263104f498ee3f90d273b4f517e649be879a6769377a9542de6e79b8c192e7525194a9c677a625f9be7aa2c829ee74a3c13e1a8d8254eedb52dd221b0f3a4959b9ea76a4e73)
(k 0x10f8dba53742cf526e1c6d946e867a946b1c352705cac5920935fcdc8b6d9b269c14ed0b9398c676882a4d2a7a9ee3a4a3434f741485989b28f)))))
(b 179
(b 153
(b 119
(k 0x1eaabbdd3b2ccfb12390a668d8e6ab9f6e9364813cc0a6974b5d24f9f645840bdce93cd1f5150d4bca37acc527)
(k 0x3ccf74dcb338d274551b3641872349a2a4696647d1e1d44b1ed2ee90f33dd7287a3609f9da4690a62651373f8f649acdd26caacf51ee22cf7445ea3e95677a366c84bcf4813ecb32add2bf))
(b 157
(k 0x1f6c31748136d093dcb3206b73bcd327424d3a77a4686a127b89d48481454b3425d2ab)
(k 0x754587545424e0a8a92e9d04bba495598e94156143d3ad355b9c5f9ce92a7a4a91a84a627d9de7aa1e172b31024cc4c53e49c856685ba47942556db28cb7)))
(b 137
k0
(b 183
(b 103
k0
(b 149
(k 0x187233ecf3424224e6ed2464ba2a3d93ee911149a76938334ca8b0f566abaa0a4a3a95685a4dda1274521240c2d1774afce7)
(k 0x10a79a0ac328c20a8b64b9cf73b4e92acf51d27b9233ece945d111117dace40a42f749d6edf3bcbf)))
(k 0xfb3b47a9f6bf234c32e4952c43de62819f66d966e322e799ea88b7cc93bce7))))))))),
(b 196
(b 109
(b 159
(k 0x89bc5190b98b9de89a529a873296431123d03039a6d2a649aa1324ed2d722ad330ea559e455a751122d8f15)
(b 187
(k 0x22c634a52ac944545464d507361e3296a22b908f17ca576a5aa5a6247e2245847d755326cc130e32c7)
(b 131
(k 0x26277b5412aaf4d94a47c953d40c7ebc42bc73458af304954d926216d9479d719)
(k 0x232c798a169fa9aeb1fa60a1681bc4b304dc948f31cfd2e61678a2e988a7cc4b3296228f890b05313acef4f4589d64aa3e32d5))))
(b 102
(b 124
(b 127
(k 0x2062d8be99244a11e4810fc631cc3949552d3277a8c618562d8c61f91e4f52129aac0e6d54c8154be732043f18e420f27fd04d523239c54953a93ab3)
(k 0x95156789ca7f8ff4a9dec901cd223cacca36c90e4292ad505f4a9461f942cb))
(b 159
(k 0x166853545999269bfd211375580e47a742162281a2a5c9111bc5f14c0b5afd262281a2a57116734ab3c12ab37fa7aa9a2e45a7e16a73165113f49d284b92bca522e42c7)
(b 129
(k 0x3a90a9d284c31cc8f32ca312d3fd966b93aaf10a659aa4e92a215fe67acc18d2e438952151125cae1f91eab)
(b 164
(k 0x244a3274d74a4951e4af04ba55665a84abfcef57b2ceb30c5a9969f93a3991e6194a57842cd57723c731b33f06d7c92a8ac8566c7)
(k 0xc79b95c9d266528decb11e196af35cd527a59a42c74084bb2d111848531ceb4852afd)))))
(b 137
(k 0x21c8b31c3662a659424594aed0b1275b278b247ca22909928ba327ea3a78a5425d2a569167f96a22a855c9212849d28c952e48f2958ee5)
(b 165
(b 127
(k 0x454b32948b2bc593f4446e6954c42acb39093a4595ee50832d49722d4247841c85660837cc848f18d56659466a95ec1)
(k 0x6ac84d732ce51969686aa74d73952d32ea294c449e9e2659af0b0c94e9566592a8898315))
(b 74
(k 0xc132cb13551533411960a3c83639963996a49acc3058e7ea62ab2e4a29725791e1f2ab2c4af4644cd1e55926b363b9476a22b99625595e12e595cccb535fa95)
(k 0x25425596a6916fd4fd314543552a2cc1fb69505326191ef947c4792b1963b0459cfd47d2a6aa6e599962ccab4dcfd2bca559c58a558ee5))))))
(b 96
(b 192
(b 193
(k 0xc75ed5b57cfd18e9e9f6759fe89875c65fb6f076c55aaa0a327598eaf9ea29c9b609ff3b)
(k 0x1eac12bc759fe609866adbc4ce2b3f2326393359cc775899986a2cfc9755e2a71a9c43cc74ccf58a8ed7f9227eb4c4fcc7769caef))
(b 202
(b 164
(k 0xc6af2ccd530cd92f45586c8ad0b25d667587f25cc95798622ae940caf39459a9f1963a6c1ab258586598c8b31d578ca0618eab4c4c98a9caa707531ce58aa167fb4c18f15b3a326c9d321)
(k 0x3ed4f1927c4b9160eb31a9d5f6493e0c74dabeb3c2d156096710f319d76f57c4bc84673051d34dfaf31ca09ea6d8f1542d2543c4f62a72a2721609a73f))
k0))
(b 206
(b 184
(b 165
(k 0x5593acf13a2bb2d4a51d4557685b5c2d5b2a2b54c929d0f13a53956e515e5296acb136899563289e4394a418b24883cd6a4dda52ac7)
(b 137
(k 0x4db2c9516ae52ad1d4550f09b4a87ea5)
(b 193
(k 0x12ae52acbb12a59a3e8a962988ca5594ad543c9b30c329ca4a84d972717c9568789b52b1c4c59a558e53e6ba87a16cb)
(k 0xd74dd19244f33fd1543c255f29a9fe579be5198664896abc953e4c12ace52959687d6426b194c5aa8a94a5589f8adca32e1e3951543e96a7))))
(b 204
(b 181
(k 0x53b54d727a136d92ee3290b2d514a4f50833f9426599227aab324c32cc21b5536c1)
(k 0x13d3ad45544e33d4e53bc60997210a76098e4e99e5d8929c5ea699de304e52c49d2ec20d3acb90c3c55a42729829e844d56c933c4bb2cc705355b0536ff))
(b 192
(k 0x10f9fabee5454f502bede1fa9ce649906242e532cad4d9fe77a7c24c9720cad8a9fe2b49724c733fe420c77fdbceb45454e2a75cfd36ed1d28783bad453539fe354ff3ac15e66418e6c745536c1)
(k 0x4db24ef3f16790a2a3b9e6a5a7a8cabeabb043f84567a7f3fd065294e1aa60ace7fa7e75c2c1b2d731ce92969eb3c5536ed))))
(b 216
(b 184
(b 165
(k 0x12d4544a87a9d0bb96a9a8aaba12db5d351519d3a7db5cc9092a559e8ab94a71564e85cb3c91968e626e989c52d53a16d525257b2c59a7e4593a0b396a2af34a9cac7)
(b 137
(k 0x2ac7e9568ebe52545426db245b2c9d2943e5425592a9f94ac706b569724393a2d4b9254dfb48f52e49529cb531dfa4594ae5)
(k 0x7ca551937c9f30c8b3242ac56399194c58e65d2c7999611515cc47ec649549449626536a8275722b32489a1c9f1cc8b0fccb31dcaa729467)))
(b 188
(k 0x2ccfd2ecab2e48b14c6588b4fd4b2ac9d6489d3fdfa9b115459fe9b9fa132b9455cad30d996a7e638c93ecc331ccb2add622e2a22dcaa7)
(b 192
(k 0x2b48a9173d3f5670ff769fa7a9c69fb4cef03f7695a7e855bfceb32c8bb781673376c567e9b)
(b 204
(k 0xff0b36ba5a6597255832d5e55bacb338cff07ab5d666a9d69f93a65d2d360ad72bd4f132c27592eb2ace353c4cd33bc27a7fa6cc74d4852c43f49f4db5d6634ced29d1935cfd3bd970b)
(k 0x44d3618d3f7aa068e91657e323adfa728bb8ac9514c5593e5aa9d1922c5995685a32d32944e9ae5a9666a956619fe6988eacd8e0d98994d9625a6a92e63acc1fc566caacc38aa6ddb33)))))
(b 188
k0
(b 76
(k 0x242b5b39a679bb4cb8df254e52cc4957263a5287bbe96abc44267157693343cc788841aaf11779d6b3863c64fd25489b95250c78a9faef3fc8a9fa7a98e45b4ec71f)
(b 66
(b 226
(b 204
(b 185
(k 0x3552d2acbb38cf531cff3946ca929a9c67f9cb3d18296bbc2cd82729aa040a6d82c71dced29d561caaf2cca7659bf21)
(k 0x18e72c842cd2e569a68ebfceb3bca7464136c929d6614f194a59627aa1324a7146659562ad8e61a6cb34a5830b))
(k 0x9b85a2a22b3d4750b57e7e698b39a68322ddb3322a7fabe1feab7684db1ca73bd2537d8215a6b22c97059bfd2e609d656a6dfb1f))
(b 184
(k 0xab0fd57956cb266c71253f4e299889b55be63a9c3fdbe559f20bd7296259cddfad304b66eab32892a9cc77ea16ef)
(b 204
(k 0x13d27a9fa8a69a667a93d4b4f553c3cef1fe4090f659d627b2543cdf2ccef475830b149999ea96a7e72885d253f56e7a4fddf13)
(k 0x3b8fe419164dafe13713454d30af65a3a75a2b3d76ccc22ca77284dcccff34cf53adda7783fe669b60869bfdfb1f))))
(b 192
(k 0x464e3213d5373f4ad22c7ebbc1dce65c916a7115729fe658ad32dfa639169b)
(b 204
(k 0x4b98245bf426cd727cff598d531c85494b13ad824d49b484b335cab4952965c2ce509f599ca608d5484e532dde2f4cb3954e18242b54d730c394c13caac3f9ca53916c7242609c67fb2d3713)
(k 0x13d3b4d3484d93ccfd))))))))))⟩⟩⟩,
⟨⟨⟨(b 204
(b 165
(b 131
(k 0x2bc5596a679261feb533e22459e290a32952ec4a9523fa32152cd2ad2e1e2bf458838e2b32849522227aad26a7023a7481499162bc8338c2aa7b0b274f14b976c9)
(b 117
(b 100
(k 0x4f17a4cb51cc3fc9e4092a3559213a0c738274b6db325567a9ae63)
(k 0x11c4f2542a5535a8c67f2b44895653a16619727b3242555a344b52b4bb3fc9d2fcd56d8d564a0c6d95a739323d9561c2bb1075392a64aac731ec8e14e47254633f85388aab264d730ce342c9e93))
(b 110
(k 0x7122c9563b9cdb3243d5a69935c20ec72d52ad10adc95ea649e2bb091838489a2471dc972544f6d87725c7f20d92ab)
(b 103
(k 0x24c710b9459069918cb50b53b9723f8b5284831fc4749992bb095539067b03fb6c4741814f4da8ab64704c2f0b99fc9758c961988677498a72d4970e2418fe4b9f2db324c6ab)
(k 0x20ea72fca317e6b92a878b57c8498c641aece3558d73e6627fa0e81)))))
(b 167
(b 129
(b 110
(k 0x90a4c5d28d174f4a73d4f342d3134c5ce1e95a7ae715b73a2a909967a92b85a5307)
(k 0x21d573116271b149527e498fe0ee8b24d4e5689368838d5683314934ba74485074b8b729cb138d162aca72c526cb))
(b 149
(k 0x17ea714e5097f154fc572b4ab0bb879f21428335cf998890a730f52561127313e5569d095638bb4c54d5f9a613abf089588f2ab2460ea9)
(k 0x5498e61a55312c455a2a9884eaad3153b4cd535ce31214c5c6b742cbb0bf28489989a6539069e92af5)))
(b 161
(b 179
(b 111
(k 0x2cd92971dcdb1fca720422e634b95a409ec4088529cc74e89e658239fc971839693d5b35d66931224993a0ed2e418ee3fa16a9)
(b 117
(k 0x1fc6899a8ba16a90f68b99a548c7254c66ba5cad274c30473994e85a4e6695a04f8318d2e1867d3fcc735c9e93)
(k 0x9729cb928caf2b46297264a7453a1641a2e4e9224a926cb03892acd639128b9ae64a16a9)))
(k 0x10f3d443d926a92a459ea70864c3cff2f45c336b61aecd2acff6d99721055be52a7fa1e8c9ead3232325194f5961728bc65c22e4cd2ac33526568feb36a82ad3a58b0d0b32c32d0ecd2a61ea7))
(k 0x54556a0a4adb484255075342d55b4f4b742ace4a8cbd4cb4550b0a730e2a7f9ae7a9c2838284ab46a82b7156d31513d5665b997077cb8cd5))))
(b 184
(b 165
(b 208
(k 0x41aa4db204c929cc318a53976659735455b4f5294b4e34c556930635a8e630cab3d992b922c928a329d8641952256e131d6a2269d4b453cc4e34a55677092a65aa7c98a8797e2b4f56b996cd)
(b 198
(k 0xc7559a2628ad2a44995263aacc32ecaf4a84898abba4d4e470b5318fe54ae48b03396a158b645d6d3a2acb5549f677)
(k 0x5cc54863aa4872d4ad668f649d6d77059dae4a87a7a32d3d3850f41d2dc590f4f56b27ac314d599969ec953112553a7a65952cdb9cbc77)))
(b 161
(b 198
(k 0x879dd6aa098666a9cae8e143cf935d27b5c8421eab4996a5c91654cbc196cd1dedea682ae738714dc1952b50d72ad2289b1eb707)
(k 0x20f27232b99f298cfd2110f939f29c82ae1ea719a59972629063bc1e635b05cb5ee6063dcc8eab335153161f2f))
(k 0x4bcb94644fe2e17895a542ed7f3f3b869cfd72f92ac27a98b5df62b693adc83ad72b1569e9733f7c94ee3)))
(b 94
(b 169
(k 0x2a463384fb2fc1c34d92a3e354f12fe632f0cd779f2988e1929e2063aeddecd2e52f23f4a0ef66c64629a67097247c96e73f)
(b 179
(b 200
(k 0x36d3143ce3053bc52d64ae69e98ee72fcb998e65bbce1)
(b 198
(k 0xc1b9c58a3c47ae63199acb0c618ecd3c563c3a16a9)
(k 0x17d1f1310b161e62e733d2536ce138d1f8bd6cf35cd631e2c5972bfac6a6a3e17c719cecd47cb923c7b172589de929c2718cd2e48f7898eb727)))
(b 149
(b 165
(k 0x6131ca70b9cc4bebf866aa48fadc9d570c7a6a1e6a9c32f1ae92c7c494cd5d98a4795f3f)
(k 0x4aa1f2138cd3384f33e4bf054dce4ec18fea9a2e9f82ee1e95cfd2727e95a43313cd7e17654c3cbf3252b3cc5ccaa9598a5891f31979a6f1))
(b 189
(k 0x19acb22a93a3ec74ac9d45c4f59a9fb554ee73e4f31965f8adc9432d5bc3ae698c9d57047b35aa709973f47d4eef)
(k 0x13a7f9627996e5f88ab9d2749432dc673cade213142f072b54d274bc4c54e69a56b9b9d1f3cc275aa5fbbe5ac9)))))
(b 84
(b 208
(b 165
(k 0xd54e99319254bb053c96e68ca5646531153254a576db38c9aae68986b9c29d929c696a52f5)
(k 0x2ec095a4d3adb5f9a6f146409d31ca39e9c319539ae959f26db9cb70ab6db8c69a4a232e738cd7494bf9e93d3e4d3466e6f5))
(b 198
(b 244
(k 0xe10ab739626a9aec92fc14d49aecff0c75daa5dedb2dc24d1e156934c42d70671846418675b4e877d6cf14f455b8d5307)
(k 0x8303fb6d3a7d91e20f773c54e930ec5b0b12acce3f9724b96f3c54e630db3f92d41ca73c4c627aa4b7))
(b 192
(k 0x9eb54ef384e30a7505cec91de969c2799c6a0b6c98ac60b19a98ee73cce3adc1cb7)
(b 165
k0
(b 190
(k 0x78a9f0f7324a3c4f598a2a7d919495073e4719e33d1eafb27a539ce55cc6e7570f63c453a325f8f983e1cc61984c6e6db41c2d5cf193e427aa7c39315f9ae7cbd5275b)
(k 0x20e71cc425a3b98d4d6b3eca91f2a086dcc4e3839521aab561ce138e335b))))))
(b 74
(b 234
(b 167
(k 0x4c4cb73a9cd33d4a12ed2d1627d93a242b141cb90fe93a9d1e24b3f4b456e0f2727e96cad52c909d5895614ebb48419e567cac51e4fc9339d2b41d2111e73a0f2754b6cb7)
(b 132
(k 0x41c1c707959f2a9a7a4865ee74fcf50a94fdb683a5e49507539eaef)
(k 0x3ccef384f92fc39cc738552831c241a3cb71669f9f231ca725507324af25dde5b9e7252e43bc8e799c64ad2f38433e5e93bbce383853a369f91c979ce93a7ea925c49d07739f270a7e8f6d96eab)))
(b 179
(b 222
(k 0x779636929cf33c5574551b24e559e26da2e7c9c2256ab263172d5ce79a742ad2b669f25aa365b9728bb8cf5)
(k 0xbe3c46738d1f8b073a4ed2988d738cf13cd523fd6938d1f2b11ecb87ac94f1c58e78b9c67ca3223e3757))
(b 169
(k 0x15b23d533cc3363298a4a24b3d354e347cfc789e68e94d3864b2f)
(b 149
(k 0xb32fd2b095a3de211f0f35dce59a2a70cbcd33e5192329290f4965e21e92aecf1939fe11f2d15e47aed314fe56ef)
(k 0xe72ecd33ece1274f338c4952d7792d12d35e7a979ab0b274ff22aab45dce5349eb9c4c6568d9e72d255e2c92dcf9)))))
(k 0x65c94e12dc4adce9799634cef49d5219654cbce156d4e7196f07107559aa6b9f67f99a79883d05c6162ab0ab49aa4ad78b242a5e2599de668e32b67ef5)))))),
(b 196
(b 90
(b 193
(k 0xef63d344bb33173c4e74dd4b5cd8f141bfb1e9b9374a6c6f726e4e9ce569b68b9e247831a3c8701c4f0cc4b1ed8e31e535f)
(b 188
(k 0x17f4b982ff)
(b 203
(k 0x33d773c4e136c5fe2a63c35394bd4d57ce73dc166e73d907bba068a9de1ce3da5c8f2b4852d6bec79073be1a264df2bd032ccc97b9a2ff)
(k 0x1ee82a2c1d4d4a4a6c352f3dc282839ce86bfe6e42dc245652a284ac1c9928db35d0bfbfe8e9ba96b9c3c9d))))
(b 74
(b 96
(k 0x2ad9b31ca7252909aab12bcd92cc25e8eaf9ef4512155bc52f)
(k 0xb105cdb7235a9a6739925fa1c6f28473a526ca6e166852d4ae5c9a20877fd9cb94de469b15f1d848545afaee94814b9c8d17b387fd7d778f87fddc485575f344e79b95f48ce13dce745e9e97))
(b 86
(b 66
(k 0x6f9669b25499182b12fc852dca11be909b21b83ea713c41d153fdbea29ce87a2e5355f36ce745e429710d57d5673a1e6c9c2ad)
(k 0x264870ec14f21afaee97a9426d4e4e92a59b043048f5594214b77429324eabe7386090aab0d56fa1eb12e470ab616121438ec9b384d90bc4a62a6c9de59a3cb953a2e43))
(b 102
(k 0xe76f933774bcf145c5fd674dd637f8afa6642a2ae656c8c39d039aa2a097ccd9d4b31c8f63d732feba93b63151918a663d7e42f7)
(b 78
(k 0x28421c86156953c8a2c8c3342a940f2b333ca32bcb129821671589b499344af219828f2d415f21a2a6e948571ff5f3051750d4758d7753ca7abea2c8c4b29a5c37e1a2592148dee689cead)
(k 0x264f71bc87))))))
(b 148
(b 188
(k 0x37d4b03da5cb5a7a972117b599bf2d)
(b 212
(k 0xb34c4ef37d4b1bf152d4a74cd293ec1ec834c9364794e9996aa5bd463)
(b 216
(k 0x10307b23e42bbbeca310b659331312d6ac7485932558831c26335cf50ccc1c196a11e19decb5474c110ea729102218972acb92d47f21c9f2b4d61989723cc723)
(b 204
(k 0x3d4df4750744c77a46868f6679f29092a12f0727cb56f842d930733cd53bcb30df33cffbdc3506ab19e908af2cd1354d2385b2c20cb51eea667646ccb062531515dbda670b5161a99)
(k 0x2726b0ab41a8a5692e91d8d4b01bd32334d96a568f631c6095f632757b2b4b541d4d33)))))
(b 202
(b 200
(k 0x29c990c11feee4794f53423cfe56d7d617d826d4db094b7787843b04632849f2bc0cdbe59a6ca5b3c2cd1)
(b 204
(b 193
(k 0xb525c94a2612ee74a4f1477267b04aa6d29739e265e0cd1)
(k 0x14b0b5747aa1686c3c1670739d2e439a21998256896132c125cad39d7a8684a55763083a5d5155bfd2d29c05383a5cad305570b3d4f6df))
(k 0x90a5c7a92e9a98e609bf77)))
(b 214
(b 188
(k 0x2acce8326c971fc95324df32c5c9664a8c11fc9741b9c31dae14a3fca51f25c9b558c125d960ce3f982c729c9b4c82cea660a6c97295a321)
(b 192
(k 0x7dbd4ff48418e633396a4a9214d9fe1ce219ad5a183213d4855152d3fc9d4742540ead4550753)
(k 0x999abfd212b40ed7a3193a6885598268a167f8cc1318d365287f3fc792149d2167fb0494b45064a4e70ec43264873447f26d5b530ff4ca52a2a7296996558aca52ab26a5aaf29ea64cb25e42f7)))
(b 226
(b 204
(b 90
(k 0x3cb7c9d515394b4f50c1274ad8aa17533dca99ee097afddcb53dc9d2b4d19abfc1ce949ed2e252609ec9d1fcadc19a24a4354e73c93ac12b6a6132c12747f2b4f932def21)
(b 86
(k 0x7f04c97cf2254b390b055f5dcff0c1909ea7f83fcf2ab39cf511359962c196e7c92a60c852e121afa16839e5473855a53)
(b 102
(k 0x3892a3b9f3213d40a77ab550b6084eb54599ce4c9a3213fcfe33024697344adafbfe6a60c6394e609eaf7344346529e9967cc8e4253)
(k 0x1aa7f909fe4852e56c8c27cfe2bf3548d2ea9982688299fca515f258592bce732dee9734642132f74541565d67c84d142d5a6b))))
(b 90
(k 0x37dfe97344ad4a4c109d60a8a68bd443582145af9ad2e4e96a56c84254ae3d5213fc8f274ce858354e7cba5321455824555b53)
(k 0x4aab44b0a2b3d2a8a859a5dea639ac4a8d6609ea4c9a207a97caa359564eb05365c8cc4298e689824d8f61be8aa16869ea29b293dd674354f90a466b4b96a1eecf3855a53)))
(b 204
(b 193
(b 188
(k 0x18e8329c9f1ec1ec862997a7f0837393e358a65e96ac118c2549e9e29494cf6076c75e81db9d293e4c6971824b8fe4f85fa5cb320c7f2d4c6d1)
(k 0x3fd353c4aaa7329345611754b95ac189778863b9c973e4cb89a3a6889914e77ac2ae9ed83346535f15656982659a28e91d35c872b4f9264cb13621b46520f6c10fe9b294ad0c76095a8318dcf53))
(b 175
(k 0x9786abe689cedf083b6ea2989a6679de2cda210acdd45cf351be13273a8b659c9b717)
(k 0x25ae74e5452a614edf3bc4395a8eca5395586add51d16b2931d331521a6f929355534352f344f23845e8f6709cedf56c2d17)))
(b 200
(k 0x544a74e52d083c18c6d103fb7d564c9a23ed073554e23cbd2847b20cb93395e0669b14cd543553055b54b34f98c833c894d9d0d2f5533845756c2cc7)
(b 192
(b 218
(k 0x344f50d54a932478f694841ca49f18c8f68c851542c215565c82c5aa631ad1e9898218321214b74550b28d065a99c4850b359360ed06ad)
(k 0xc7344f512f0b068a53453597219a632103dd162e7a91e869720f742a3cc11eead27cb51174a4f67ba5cd1358c14a4f52e4674f))
(k 0xc1063d9673533855f2e4af18257868a6cbd1ee520f69b2f58e06b4bb1cb51fc633444b8c6688663fca69e5c860a54af03b41886358c6b501ed4a3bce8fe2cd82c713e60b46a721)))))))))⟩,
⟨(b 157
(b 119
(b 179
(k 0x3e53ac52cc419669b9f226f1d6f93a78a1426cad9ba228a827a0c7726c6384aac8ca4e25e6e84a228fa9678916cb)
(b 102
(k 0x1ae9fa2ccf2b4b529d152cc968c25a94eab274106c93fcdfa59117c9e28511696ae69da4e242974fd1d45c8b44d279bb0e3071788873244cd3c4a72ac852d696cb)
(k 0x2ae6e9721c8b2751528494a3a96a82b99ea2b48b88972424b32acc91374bb2e42284ab1dcbd21cb92b4732ccdfa5a344d5426f9968c966a7)))
(b 129
(b 131
(b 94
(k 0x9ba35072ec175e2a72748326c232d3969ae9aa7a7fa0eaf)
(k 0x2155e4894e6308fcb4c60e3612c4b335d2d274a325aaf29e6e9744490a0e4b9e2368f2428e24e9467797612d5991cab25c8f17c4f53a4c4b95e4e94e48825d072d41d4b44556789469b))
(b 147
(k 0x14b8ea14d1102598e24e91e9b09d4798666a1707)
(k 0x11198a2b4b16255a6ed311e6f9868ea827fa164e847521a5c251147c23f4959a4227cdd570712e5d95a53a6e0a5c264e8f41d375897345c1d9574b53c770aabbe3a90a2b3f1768ea3290cdd3af1)))
(k 0x22c4b55e5d852d1f412ed16469423b986d733cd33e4b12accb049d2184aae0e49d0306596a7a78c65111268396a4791ab324288aad96a7)))
(b 153
(b 117
(b 184
(k 0x2628594ed50ad29e6e909630724a98936ff1518e90a4096e7fa7af9)
(k 0x6390a5c26e974690a4d962c929c9b8a5c242b47f25d573790a3e42821693377fc1c4757e20f1d47d215bbd449e7a6c84bc7d3723cf90954884d96d4ed52fe429c90a7a976fd))
(b 180
(k 0xbb4645396247c1cc90a5cd54540daa94a6e69a4b0b21e5f8a72edaa2550f324bf14b4dd4ea896b075588399e27aac83a9cb10a787aec735bc849fa6e9889493698afd3726b4b23de283a3ef5)
(b 96
(k 0x649dd1f3f478916a68909ff4b22d924a8162a7a6c850b41c85474f97ec9c157213d5933f)
(b 89
(k 0x9e9fb0b051afe6af514e90c3c90be45ba3e67a4258956938a5ced3785c1c2dd328fa0e9b956ff1ea889de81853c850b878cf255f33f)
(k 0x45aed7ef5088a15aa78936214f141d7ea717e5399e7f946045c757ef517e4dbfcf92c4cf4c976b7)))))
(b 161
(b 109
(b 131
(k 0xf142c24c8b9ecb425ab312e47ab73d43e42fd04de1645da67a4eab6a584dcee2a1dcb326c9d25a8922ca116f929e2879c6431912a166471dcab53d265a8b3464771c53711)
(b 143
(k 0x1c48f3bca13253f494952ac4a893bf67a256322e7214664a9d19a9ea1e649571509b8ca5a1369d7e9e69887f88a2ab3)
(k 0xc91ea8a898c54f54dd92f12cccf0466230f3bd3a4091e9e96629688c64ab4f62ac7)))
(b 129
(k 0x1254eb54f1098a2d155897251966569ea4292543dfed308b6599e5588ab5cd55688aaac889967facd0a296ff465394fcf53f47fc445991e6591288cb53a9b)
(b 169
(k 0x8cc853d8ab1ccf1212ed42d50c72cd3692a3ed7)
(b 174
(b 193
(k 0x24ef998a043e58e4d956172c75352a9d02c4b6c7409353e49556daa36a4ab315e25ab308348aaca12bc9d2ed0229aab25aaf54d5b2cd2acb)
(k 0x4dc9d4d0a7b4e62599963e5592ccef9ba4e2530f4d69711))
(k 0xab7cb3ccb1aa13a5932df215ecb87a2b2118e8aa4a65b4cd715b55a326ba4a93a524fe5aef)))))
(b 165
(b 131
(b 184
(k 0xeea72749920caf0adb3d2a43c1c48e27aad4e9307f1cd2a24b494fd4e9b0fd9ba9e8b)
(k 0x127414d52d50f24f0b3c49b84dde2a726d252ccaf9089fc744b9162acde16c90a2916a742e6ea5a770709acf64e32f254f44f52e5a9673708f3263a2bc9ba6a62b9c9e42fd))
(b 117
(k 0x9e9b52d7ab5d212ecf933c3d66e7e857b5d073562290a5488907131839faab6a9765197ea721626a4dc85070fd4dc2c2449d55cb5aac9)
(b 103
(k 0x98a6f07092ce4d96ab24fd053cdc9aa9afd5552d5a53f4c4f96ac842e48f47cc56a97e8384fe4aaf2eccd3f5aef504954eab6a9766198e679a65fa1e8e9f283853b54bb2f4cf1516a9ae63aaeb711)
(k 0x35c9f976699f25590b3f5073e4f51c4c56aa044fd4b578f56a9863b92a55853d2d92698a72acd335cbb7ea3ccf))))
(b 137
(k 0x127096c252723d2a989969bbf53f09d56bd44f642212f532e4a8a92141e628784dc25312e48f45632a70b19f9168ba129b845a9c9920c9b65845a9cad2ad3ac9)
(b 129
(k 0x15a5d9eb0912753a164b91683a3c41e324f4a72551990a7422cad849767f93ad708b859362e7274dc9b90a0ecb)
(k 0x4e9ae4ab0ccb1fa1770923e3265a9cb7098bf57e044aee97098ca0e90a062ed2514b84c650b41daef5))))))),
(b 155
(b 169
(b 178
(k 0x31d253f44a5fa91a7e5cbe4a7094cbe4a7c8aaca52f84860a0d594263f0b)
(b 180
(k 0x22d52a78fc730fe39c8c6324c4a66285906216a928666538e67b09eb98ee218e652a6627ed747c891dcc14dd073b)
(b 174
(k 0xc1129609f6a3a269798e834451b18c09f6347d669793a9308b85a3a8d8c723)
(k 0xc15695249a370b22623ea922c9129617232629d892c2d1f4ec23f1d8598e834f4a7998e6217254c442d533b33415d8599d263f9725694f4f2964711))))
(b 164
(b 181
(b 98
(k 0xe31b49d3114e5319c98a762926791a2284aa4938ce638a62927b23e7e94d4e8e8c6b3)
(k 0x1030902999c811dd1a14d12a928c3ba46b1aa67ca8684a2c912940af0eab4fd49cab2cd020818fa63631b2a4cccaf54820522ab3f4af22cb32a44fc678f9f298a1e84a858283))
(k 0x7b2b5f31b43d2d3a4834cd27484458c674840cc5272632928d06102f92747facd094994f13))
(b 174
(k 0x6dc253144cfb21624f0b91aa6a182630bb1a5b374452741a363184f0ce6f8a8a7509205b689c6c849670b31d26f9)
(b 162
(k 0x13b8d854a3448ca639a4caf29616db216548ce258b69d8a6318e62772111747d4248c2d06c1)
(b 171
(k 0x82a0d570b4b51750d1b055c9d0b499060ab9f9ed1782a7adb06f3048124df659a161669ec8c7b18d05081278a539a164e9669320db711)
(k 0x82d06130b28d173eca746c4ae4e928137859ee530558d3124d1b53e127da2edb))))))
(b 153
(b 169
(b 191
(b 199
(k 0x3ecaf2a4b324c95123869ee7e982a11298a9667e9228d)
(k 0xfb58cc13a51521679a367f82e69e51c8c7b88859a168328c937e839a2cc12cdef85132149527f8e651850bec5d3fcca2a4412447328d1b59))
(k 0x869f71510d969667da34af28cf7051bde6257bfc7e84354646d8d3f4b42a4722c9328546e6253911434833f55324c9ba9ef7859420e6a53049322291a1286aa676d5093848e6425ee46952f1))
(b 167
(k 0x84b6cc111b849f63edfa7b8a9c54ff46d831d29c213373f62a14e938d9ee6ccc43ddfa14f1b364f784a2e8697327)
(b 170
(k 0x222fb42c7db24b30ff2cc952b52d2aca14191d2bc9545b04a7)
(k 0x29d52b92bc95088c75155492a529cc0c18ea2b0b3fcf24aa0c325f68aa527e94e930c141a2a1175c94a60c74c924df6146c9354fb7f94ee9))))
(b 149
(b 167
(b 196
(k 0x21e31bb5091cc52a120a984ca52b3c839a958e4ac151b21639a367e97384a2ea9a4cb9)
(b 181
(k 0x2b4a522c931265888b5291a7353c03499c791c89ea1418f653932c11e629ef34256354d43213056a926a9)
(b 201
(k 0x1434cced3cd174252d163419faf502754e7b1cd271b163459265494a4a4294ba49cdc8b3cc09cbc8dc5cf705)
(k 0x4151b7d9ed0911b1ccf6932a42858284ca515045a74f63998317117749fa8483993a932e636f9))))
(b 162
(b 181
(k 0x10241982ad08bb5c69419f6a11ac732c4af29c992e43d90239a9409627a0d423d8fe4088319cf348d1a4caa419c2e7989e2c8e63d8d743cab246279e67694d0293)
(k 0x10525a929268b8e6fb1257da1ef51e610f2aa2a7512584a0c817a99a55a2f3b03dc5e363994a549067aa0af9))
(b 98
(k 0x7cbf5f71b109ae9fa96a4293a2a92c3c33662928a69dbd443cf27a9f263831e3f430ce7a8b323425530b)
(k 0x339170b10b46a86409563d92948d0f205432bd164a94c29e2fa2e16669567c9faa998c4551d4ed2543dea7ca22938ad2a4a12bc2bcfb8ecce1683))))
(b 143
(b 167
(b 124
(k 0x7b7ac148b0b194c67458c614184a1f053dc2c6b53c73045cde0a398d7273e444932558892349125aab46499859f283)
(b 129
(k 0x937ac24b91727320a7aa1227a1ea9051ae4e68495a2c7094c51743ced0ce27bcd528dc2c49882c3c931cd5220aa95c8d68dc9ce9)
(k 0x4dd0d7aaa4a53e4fd21e0f70925a7b8a1848cf317a9f2939fa8b04ccf6a98c82a612f5434f73b54d4947344e6211309939faa7)))
(b 164
(b 181
(k 0x123b09fea93ed093e4b32ad5350cf72940aaa97a94a5195687a0c9d9663fcf531d02a1a4e93)
(k 0x2a666e97f9fa45c641265d8d9d2a7bec42855027cfd2d5494a4cccd068d94663898a5a8322c933e52253bd4ab))
(k 0x504fb21289a3a7da46f53e4a7)))
(b 167
(k 0x10954896a8c3dc26628da9ef54752727422d463fd213d52d22422d46499318bc2d528d93ac93f482a528c90f4147393a3a8d9d21e5292ac22e0a4c506a12442130545a8e16c1)
(k 0x2a6267ba470b08154b04af08b57a3a648a7a049928c933a626ed12d4a4c776a1613b52a04a128c9d2bc993b626f5))))))⟩⟩,
⟨⟨(b 117
(b 195
(b 119
(k 0x1bc10aff9b9825c9223794a56a22df19c448e6488e29f039ced8288a02688ce5691f3b52e4e98e83)
(b 99
(k 0x8ecdd4d4450534ce741c2463e6ca02a9a6e8297c8095ea6a22469a683c84c7)
(k 0x1333539d1d25d1f3fd2124307137111be73a22318d269a9c25d7e428d2619ce1a2339951a4795ec1057c153a838ca1b30b4151141c6b4851a9f)))
(b 192
(b 153
(b 99
(k 0x88a8ab2a5b294e5213fc4b96e81a5a5e91e48c74194ba33a8a3c91f07)
(k 0x41c88982839228527d450ff41c7286a22a313d3fd3540afc0d355949f696a8a315632ecef9aa02205018399418288a147329d364f9225687fd9c9b18c674052eb7))
(b 104
(k 0xf4bb3be6a739954159555035cfe1ab1a0ad707320e7e7f8e382a8c73a42829f64ed3633a54a09223292b07)
(k 0x3b52158d3731c305de76a223c8c15b98f410957da525fa8a4c91a8e96e8384aabc9941cb72368291146428da4a96342507768a092b3b60ad456906838c63691e26c8f28d82c3)))
(b 180
(k 0x1351456fa6b23435331636fa672142d0314f4dd027696a61a6681a7f2903d99a4216e9da6ca52bd4f23dbe8585f90a9b24c8f28d872d)
(b 204
(k 0x2b49b2949125d0b29cb507388a1682a0e9f1119fa422996a8291d4d616ef04bafc65406529092a51a467f81ce529f2b4a5888c127c7f4b44fe1a80a5e3a1fc9f0e33291a488f2972e4ad2960edf)
(k 0x12b014350b27e8689f25d018ea1696d3c1bf234aa1a83c0d3310b76a7e30ea7cfcc186a068281af16491be7da929ad3d2131e2331)))))
(b 123
(b 180
(b 125
(k 0x1fca726493204851cc832dc8709342ab49d2bc01f9754e7fa79aa3b67622e029b)
(k 0xa34950b08185a9caf27a96a5285a2692a44519327d94e5ba0211640a8cb74b65257b7c92a264da6214e4ccde52f1))
(b 201
(k 0x9ea5ca6428e2629825394aaf354892ec86bc4b7077a8d02539f67fa3a7896e910b1a5e3e9b89fcde1a116792442154a569468129e22df0ad4096e5193a2049d1cc9b444872454ec3)
(b 124
(k 0x21692b7c37cad25e771f43cef3c4d1)
(b 173
(k 0x122af136c32b41637fabca65398adf3450f)
(k 0x47d374150f44451922789324b4df4850f4cc12f4f30dda9bc7d033f24a8589947cef3153d205228781032922ddf4f5850f21f3d6182be6f013fd1129c1fe5ba5c7729ec688c7dbf23)))))
(b 99
(b 195
(k 0xa74ea124493294ad291b4cef3041651e37a127893a2e440d2991bbc9943c894255e0e699224a760aec12960b7d121ac8b14c670ec26caac12f5324893ab7)
(b 165
(k 0x5ab1c4fdbeaea5a4096abb27496a528e89f48d1e6093aaf)
(b 183
(k 0x1f6a0c7ca731c595f67394e5aaecd3)
(k 0x84ce4ff57c7cbb3c50731c6095e5d8af1f62c72d94932b723ca38494e1831d3ecd5109a29fe8ea0e58df6b729e3edf01ea65456f860a7cb55d88f579a66394f03))))
(b 147
(b 113
(k 0x8f84a6638a2ca50c55b94a24a99a3e8b18c5947a444451f43d0940a4a1f71f4251140516832d41c53a529024d9124189fc8d0343d0502a9cc1268c7d1e9f)
(k 0x4e9224094a25292a6d0347d32b704fc7a8f519ce5c9e24496e4c96a23d3a56878c250f4949d31c734c54abb))
(b 153
(b 119
(b 102
(k 0x3060f632987e4d5f681a7f1f29e8fa7a92c444fd2d6084450e1f8e68b18e9e08729b04d944677091294961223e975bd572653f91a2301)
(k 0x94c2414f37839fe7da7e86a06c5405251cc27ce64895e5194a4cae4c1))
(k 0x1733d23c23d4e4f96a7da225184450a9f23e88a9d0126572849825683067647c7c8fc054f3ec1954f110ea14e8528cca47c2536c32944f8a329c4f916735c90627e7329d1e529f684982bb))
(b 165
(k 0x29cd522457a3c83314a5194812740ea8f1953e0e232a6a86d3d462bc652764abb3041553a468ea4484f60287c8c3a9073f44536989462eca7125148aa9d4448162982c3)
(k 0x15ec7274bb14663a9cfb0a79f9c657c0cc30ca2d4e742d3387a6a8387330c9d27cad2943a8ca4eaecc1053194c1405364eade4a89))))))),
(b 164
(b 147
(b 174
(k 0x46df683c54bb4b43ed1ba5a9e84a6f213bd27)
(k 0x839b43d56673a74ad09d2c95ebb0f54295e1333d1b4e72fcaf2dd3a5898e2cd772516610636b9d032b51b41e424697e7f841aecad445deab04ec6cff48592589de0752569b215da0ef1))
(b 137
(b 161
(k 0x216a12cc12d41a55c29d13a4ab1cff13227e7f1ec8340a561fd6631d1e25a8323d3aab)
(k 0x46dfa5a8bb214c73fcef55be4f51fe494fd31cb52569f93f8da4eab7cca49d384f10975f94e4e9e222a954788aa549d0cea5aae93a3d5707))
(b 155
(k 0x42dcf212acaf3bc599de5396a85b3cb702ce37254ad132170f53a6211e87d3483454a94c45591e448e68aa62939084aab69d23ca94c5debb16677a16bf)
(k 0x42aacfeff454254775a91e20e6d56c712644ea9cef559fac71467793a58a167e94264b3cb72fcf1))))
(b 174
(b 161
(b 117
(k 0x58be44e9eae13244a8f27a818d2f214e96242a0ed711b4a8e2778971fd4ed5)
(b 103
(k 0x950ab7c9426b8418f63fd6d2a47c84c91f25c9924a9071105f53592509c2839566b91e7c87b1fcb923c0dd26478fe07f2f88f8331d6d2b1b)
(k 0x142f9214a728d070c747e42859ea93a3c10a4aa7aa76aa1e7c9a6649aefb)))
(b 165
(k 0x1aaab2ec42d565d87f539ae4baccc71ea8598ec3885a04ce1af214b8fe93a3c35d2a0d755a548133e4263a7264a4e05cb952c2f19d3788a0e9d)
(b 167
(k 0x64a9c454496f9ea6988ab7d3d4bcd349d7709038636955d97e649a690bec464e13ed4e6b93241da69d11b27592559626998e4ba4e8f)
(k 0x81264b32ecfb23c485f26a91ef51a603fa8d764e9aa952dc13a935d9aaa734cbf7aa0ee1))))
(b 169
(b 214
(b 153
(k 0x10928cff2cc8496662b848f41c29d42d50ff4080ecee973fd323395abf0993996640a0eb7)
(k 0x4c576e139c18eef8fa125bb5c212e13b9de598ef4aad43bdc26b9925fc2c3b92a448d55f91e7196e132b76b9a60e731a74b72fc1e4e25096f190bb8cc2592f1))
(b 204
(b 218
(k 0x6ab7c21c97788972b5063fa74b5078b4d2a5f9926b902518fea9083278e137d2e6b8fe8596ab3)
(k 0x3c44757e789aadf34c3fdbe6adcc58e421cf2192a22c38e185812b355db856a6a82354ee115ab72fd07355bf3b))
(b 184
(k 0x505972e573)
(b 192
k0
(b 84
(k 0x1310789bf3d54d4d8334d2138cb558c5f819d1e5d9033d5196e27b57204e34254e5ac6c519528488da8ca76f86f902a734cbf3bd250b54a96e5f9cc839de50a3c2558e5faa70f3b)
(k 0x6fa04ef35c95324fb05fd9e631b08f3f13a6a90254864a0e7e56c7f23c1ec5e2751e33dccb525e3663))))))
(b 129
(b 167
(b 214
(k 0x14edf559f6509242655a4b9f66528c484b298956839c6a907f559524b8bb38d468f0e7314ab2dca91fca725cc649d214c4a701cd34bb2d4fc90a5c769d)
(b 204
(k 0x3faad0b2ec970ff73976a90a709cfe2395a4990e18d2e9d)
(k 0x29c8aa2e9d25c2765a8592e53cac478b921cd54e9f64bc6c1c68f2eca74570e212a72ecfb8d9dc4fcc60c6ff49c41d524e94f2195a1a0e3839ce9d1dcbb28c932b4fb13e3773)))
(b 161
(k 0x26f070c9cdd1b34cfeb19de2cc7938d0b83aaca70ab4e95a5094609359c2c9d53b549fa2e9b8e342e0ed7)
(k 0x2fd0720e5fbfc10b4b6bb8c2ec13d52ab7fa224eab67da4a8782ce5a9d25cdf29d0b6a97eef)))
(b 119
(k 0x59a45e65894edf33d1b4b5152ed4b445033ec41e12909f670bc4d7156284ab4692e5194e122ab3c60ee3)
(b 109
(b 184
(k 0x119708989c52b6a8b587a4a4e925205152cd56e70ab2cdc26781d9ce9d4c4776abbcbf)
(k 0x1c2c522a4547b2e4956a9764eb9c6292a588e7699467089d6a87b5dbc4e309d55972449e65f9aa355de6399e7086fa542752a0f643c8556d313a4a956c7739c707))
(k 0x242cf2126fbc4af2ccf33fc33dfeef454a6a4e31d4d2ce429ba5a6b9fe2cccf8ab9c599f618eab41cd720c7708a9c4875593ad32d5ce1fc9120cb51664386e5696b4f1dddf11)))))))⟩,
⟨(b 129
(b 121
(b 90
(k 0xc285b54f71aa5f996489332910b509570f23422ea16b9564f9eee92740aa5fb55524f9424693af50399b97a3d9323a91a8b8de95)
(k 0xfe950ec7718c9f3a51710c23d2a4f9cc5595a489325893a4f89f2e8969752a8b9ec0d57ac25124891a3e9566fa1e5182eb5d2928dd2a909528d7a749620484ba5528e6e331cd3e3191a6b))
(b 111
(b 181
(k 0x835dc792eee94244fdd28d8ec999b6588c236a4329)
(b 193
(k 0x36cd530d170df9ba7e3ddd2879a28d9541538a9e66e7b96329)
(k 0x1d30502ab7d295393a48d140c648b6d0e5894e0f7094bd532f63635cb40c6a761a926a909084b7ec69594279949467bc54a98795266e8ba1274a36ff)))
(b 131
(k 0x1fe9542c176b2908aa8a92e790489ad1725dfe3bd3a2a8c2a30553550e42cef484f24852a74a9cb1)
(k 0x6b2c4a129c0baa73fd3648831a7c87588f26d9064e8849ea83a1e51b5d52d12f47b0557aa2a7f97e4ba2e04f9f8e6a921c9546c1e4f54d91e4aa2ea76a9b699))))
(b 153
(b 121
(k 0xa306b2fdfa318fe77a84a71f47b2a4890c38da1e539413c9b63dd1b454ff74aac7791e568e6154ab0d17ea7cad2dd061dcab3f4ef29d7a1872d46d0929cf695)
(b 111
(k 0x7b53d152936c84912539b661cb414ef793a664b52a4dd333c8d69fa36dd1aa53a92778d25093213e3dcdd2f52d2d61aa7151ee6e96221d4e448f207b53bf5866dc843c932749de6da2eff)
(b 123
(k 0xf26ea6c972dcad2c4a9244f928429c3f25e2a3dcb19089b2a5fe0a1519ee9b20c7b2a5ea99)
(k 0x6e94e909fe953d40aaf51eadd23c853e5469695a909420a6a72d4831ccf923c7b19d2ac336c43842bd4ff28d32488f6359f20fd7a9fe551374ca127fb74914a942b7))))
(b 149
(b 111
(b 193
(k 0xbf9ba0c61a2ee9)
(b 121
(k 0x26a748bb05085849d25f9f287c2cff)
(k 0x1d33113a48b1cf929e0a81d440778bba48f3e4b51ec48a0ca982d141d28198c7b20e0a1d241c15232d1228194295a1240d314f569424913c9f30b0914258eff)))
(k 0x13a8f264bb0998f25daa45d25c6f45d32bf031a3d620d68f43c531dc7f20a859ea4e9f69aa1e832a576a1))
(b 147
(b 121
(b 99
(k 0x112551eb29374730a33597a3dc644dd3e5197aef)
(k 0x25af56a9223796289274a308927cfd3c845cc70b484ef30d4174a36ab252779864fc4f8ff375050f85885a9a5d10b2928dea8da8428dea87a36319d28f))
(k 0x952fca1242030c4e6eab244a1859136eb0cff3ecf5))
(b 143
(b 121
(k 0x1ea2272d43c4f54a24b1464911ac9928c4b4d65387943d4b4b616ab)
(k 0x2568a839f294aac31dfe6ea168c93a15299a427fafdea992c42ae42859f644a5287a6289a3210b3cafdeaa70ad7c94e4a96247883c2ca71842566f21559eac3))
(b 151
(k 0x54def4105fbde7ef545d29464256127797e13384afdea8ba9cfb028e3309449de0a49e4f99bc4d1b4a49bc84ef55b0c3d6124b4f540d41465173ed294aa36bb)
(k 0x484a14549527498a2a2193a2aa26819194de42a71599b94647aecff))))))),
(b 149
(b 115
(b 98
(k 0x3ad092ec09f1b848caf1395110817c9f60d681285152ee1659bb4df032bc4818d9d682a2259bcc37e0e5da1282839aed45394a1859d6424e545d15414fb20642e9)
(k 0x7898cf9414733ec91a12e904f84bcc72c44849f67c9e6789c276a2c15f05759c2799da789234850521d3345dd2a50873aced8688779898bc60a3ed0b2050737dd297))
(b 121
(k 0x3d4fb2bc95081559c2778e67a9f6933c421481749167884f49a221de9337d0d45cf309522e0af1066a173f91a128bba4e6a5)
(b 91
(b 169
(k 0x6f97a45abc37e6292a1e425118aa666ba9412386b7ced4baccf1)
(k 0x1456f9325bba4f11da74a85110e94b9265e891a22ed08ad0cf284ba4f152845bb4e957c2c8487490c334e26f9e54a2f5426192a4c9091cc7f20c8b3ed5eeb))
(k 0x8a994235d6408ef22eeb3b4f33c8eaa526439483759ea6f9e6619deaf1420e2ab26461759024596e598311543ccda4de1a82acc8b7a82abec748e68ba62729daa5216ab3ccf297))))
(b 159
(b 153
(b 184
(k 0x28cb124ca150caf3dcab1fc265625580e6817acc4ab1dd4a3496685)
(b 170
(k 0x7724c9394a3b9268520cf51fc938793d5210774c966ff41e6e971273c84c4ff51962792866ea293f7a95e8b)
(k 0x5592e7acdd3f10b49c5d2f26e3643987aa04b329cdcab20d2e5281ccf25ea5cee579291d63c832d9d2f7aa8c51882af295170d)))
(k 0x3ca8c20d0b519ee3362274a1278bd4b11234cd2e789f6429d28ba2284956a1035c9e31ac5263f848ddb0b334ef3d4f74b92ab321658875a16833bd11424f50f47545956af))
(b 169
(b 153
(b 94
(k 0x6324c42cee5295e40c8d6354c00cecf31b1a8d067d825ccaa32bc0ef675195e8f9ce470d10751a1688a7e47df6f7)
(k 0x7ba94910f741cf35992250a5c111498e73152806b1ce2286cc54ad521a88bbd2250a3e3f87fcc4f3028dfe3ccde630d4ba040739fc366e8d87388807940cdd2eab9770d0e711519f677))
(b 155
(k 0x216b322ca52bcbd24642d665295e78c14fb1319993a57966246cd20d335d9e309)
(b 143
(k 0x919847322a40a5cbb07791896bbd028490e91042cc53212632bb48b098bbe2286a5e99a36799d28148a94c313f185164b90a25d02a1)
(k 0x42c7f885a2c811e576a33ec97224b704352e8351897295e202741a74915ba1699083a45025bacc0928b48a669299aaf))))
(b 164
(b 155
(k 0x2cd2677aec0977facc212b149aecaf409970b)
(k 0x533bd5e8b2ccfb12e6191b284a5045a45864bac4857d8247297f9b29142dde0fb87c2cf120d76d508122d863c92e15eef236fb3acd94890a4e874a950f3c576d7))
(b 119
(k 0x3fceb20a6b898c651f122af30dd66a9fe8890afb048dd27b9f6972bdfe166e92bc8b2aceb428ff434f33dd113ed22df)
(k 0xe6910916a8a330c4a5ee1377b9de795284c5d6859e5466cb7ccb3843bcf7859f6799866babd164ec1cbb))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x100040040500100000000000000000000000000000000, 0x40000000000000000000040400004004800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40000000040500100000000000000000000000000000000, 0x4000000000000000000000000000e684000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x40500100008000000000000000000000000000, 0x40000000000000000000100421084204800d0842000001000000000000000000000000) ∧
ClosedState 279 (0x100000040500100000004000000000000000000000000, 0x40000000000000040000040404044404800c0004000000000000000000000000000000))) ∧
((ClosedState 279 (0x40000000000c0500100000000000000000000000000000000, 0x40000000000000000000000404044004000c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40000020040500110000000000000000000000000000000, 0x40000000000000000000000000004084000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000000000c0500100000000000000000000000000000000, 0x40000000000000000000040404044004000c0004000000000000000000000000000000) ∧
ClosedState 279 (0x50000020040500100000000000000000000000000000000, 0x40000000000000000000000000004084000c0010000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x60040500100000000000000000000000000000000, 0x40000000000000000000000405044004800d0040000000000000000000000000000000) ∧
ClosedState 279 (0x100000040500100000000000000000000000000000000, 0x40000000000000000000040404044404800c0004000004000000000000000000000000)) ∧
(ClosedState 279 (0x2040500900000000000000000000000000000000, 0x40000000000000000000000401006204800d0040000000000000000000000000000000) ∧
ClosedState 279 (0x40080c0500100000000000000000000000000000000, 0x40000000000000000000000400004004000c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x10000400020040500100000000000000000000000000000000, 0x40000000000000000000000401004004800d0040000000000000000000000000000000) ∧
ClosedState 279 (0x4000000000100000040500100000004000000000000000000000000, 0x40000000000000000000040404044404800c0004000000000000000000000000000000)) ∧
(ClosedState 279 (0x40040020040500100000000000000000000000000000000, 0x40000000000000000000000100004084000c0010000000000000000000000000000000) ∧
(ClosedState 279 (0x200040500140000000000000000000000000000000, 0x40000000000000000000000401004004800f0008002000000000000000000000000000) ∧
ClosedState 279 (0x2000000040500100008001000000000000000000000000, 0x40000000000000000000100401084204800d0842000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 164
(b 193
(b 208
(b 102
(k 0x137a9a76830b3639f27897e13b5323d565bd3c11f3b30db60aeab14c471cc8f6a9a631cf930caf29d452b5cf6b)
(b 113
(k 0x1569712e83494c3334335c2779562d7196b9068f)
(b 201
(k 0x2456653b54e135ca90d5669e26b9ce61ac441adc9aa760ee9353ea6958e71fcad20c478fe3b90627a4cb7c189723c6b20c812a4f13e4c335ed6ab)
(b 234
(k 0x1026b14f55a5c7f1cc1ce9d7c9b68ea4a8797e6baa4c33c44308e61a4a558eea09e22fce131cab3c59a93152598d7588866694e3e4d7384e73c5568f)
(k 0x668ee930ef53a3c832dc2a59ac1a76a9a4a19aad426d624ac717e87af29a8a9aae4ad52dc2c4ab6a97e54bc47797e92a1e8c9e2e106ab9d227898613a47a9eef55b5f1259)))))
(b 206
(b 187
(k 0x162c32b48325c9b04d9cd875758c26dce53ac6ab)
(b 201
(k 0x83a7d5d9d695675ad7316e6aa5a53962859ae1c4a920d576f)
(b 215
(k 0x24a679ce59b1cff2fc3bcab4e976588e6d50c7559624a95a5f936e12dc156b37397626c9d31ca92b4b12edb623d866496ed7)
(k 0x1df2541c31cdaf904d9b5de7fa0ed70ab3e58e7fa0e58858b9cbb6b992a9))))
(b 198
(k 0xa98c656acc774c47f0aba59763f94e5698e930ab2cef6c9ac67d8fe9895e0f94e156a598d2e8f081b89ce7d9e2838ab3ccf141e9a29a912ad073c6c6a9)
(b 204
(k 0x26283454570ab73a2a61dac0c6972a5565d932629277b4247f8e72ad0b3c4d798878a5c7f20cad26e2a15ae135e134b0d6419022f8a63fa2a4e8b62451520d2e1c2e735d09455073c55363)
(k 0x6ba3d7f67567106ad036b9d2ebd8e726c319264195a619376f42ea617655a3cc342c63d06ad29c735bc9b0e18592625831dac4b24d5697a594d4a4e72b4c342d07b1c7d57)))))
(b 181
(b 206
(k 0x41c92936cb10f4558e649fe3fc9b514bb65b9cbf21e27e84c3d7e9e962db232425199f9368f85d91ec72b4ff26e9213f92a3e8aa62bb3fe1ee1)
(b 214
(k 0x7facc811cc5592e9f9e26da3d091561b8f23fa7e9b212419f659ab45599e779925997e1565fa048facdc293)
(k 0x59d4cef59c2fdc277d8d070a9384bf3c6c677aa6699b7370f65f9de3c4e13bd520e787cb4c31df254c436e9b1db5877926bb2b43864a739e27122a92b0ea73f)))
(b 175
(b 198
(k 0x2ac3bd566a946589768f2fc19d66639625f89e7d8fe56a4c9e97e6499e184c777aa4d30fb5f9ce479a61aeef34d5697)
(k 0x3ecb7877aad31a9b26b384bd3d5da5833a3ec656c7d57232899c2678b1cf5ce474bb2accb779a73707f41dce8c855a3d09699ae465254c5df3b))
(b 214
(k 0x3ecd744ccf3843c5422157e4a9666b9924b8b74db6c19a93539066189f93aab4da0ee7)
(b 208
(k 0x4c4db30c4f5ce7d992325e27088540d56a70a8a15b67d9aebf1452b586559e2bd90335cdb14ee71ced69b)
(k 0x16339d070ab9e9e270873aad7b8393737061e7ad5819ae5753126c30d365fd5d635edb643cab4f49b41cd730dcf3b))))))
(b 204
(b 119
(b 102
(k 0x4fe42f938467bfccb35c10a979695a12eab8aa12658ab3e52116b55c74f74667ee3)
(b 100
(k 0x41dbe82acccf29c679b653c540f71737e0e53b8c59854cd6076293a688ee2cce614c7729c719b66f8ecf72119e71837e0eb32750a688107212da2a6894eb315d5663)
(k 0x85484e3344204e21d83351a4497e5393c9d3d84e43859b7cdb10a4088ee327506ad)))
(b 129
(b 175
(b 110
(k 0x3dab47f1dcab102a6ae694ac6839ce4f1635593a6b8ee97)
(b 100
(k 0x1ceab204ad1625f8e738d566ac54106df519ae25922278ef34c8d39c4f5599a0e74eaacd135cc6b3)
(k 0x6faac6f9e2518fe4c88d2fc771fd564ea4caf0d1558fe4292278a6c2fd0a49a42559de3f90b2ad36ad)))
(b 187
(b 157
(k 0x3e996b135cad2849d0ea468d6439964da7e56aaca3)
(b 167
(k 0x157214bc3d8caa7032ca52e549764ebcc5594e6191a5195a54c1c4e94e9b)
(k 0xad6ba0f0b234d5274cb20ccd2ac0f2ab2cca38399653826cf2ab6a825cc683aad4130d3a5db9c04bafd0ad556856d34bf5895241c1560e59a5c41d0635ab4a955976df)))
(b 181
(k 0xbb055b7d670739c17e79484ad54bc416293409362ba621218ea6d075985faec9b41d52d71de6b8d75d8a726cab21dc6cb)
(k 0x39c73962679aa96c1cd715298bc465a32969569e9de5889cc5d094b60ee304ecd4bf77814e4bd6dbeab3549d4b4d183831aaca7129558f2389323f94e4eaa4ad345e321))))
(b 149
(b 187
(k 0x4f0bf328ee4a8bb3154e6b8fe4094220e4f29c7f5993a66a4c8309d5997e429c66ba5c17f553ca3e90a624e9aea90856f9426697e3892a2fdaead24a859e22b5869b)
(b 193
(b 111
(k 0x2745b15c87212138ee4e9521d9fc29d024e966ad07b598ae328c63b8fe4190e60d635ae12204e741c631fc8324d524f13f1d8770ecc6498634ed2935ce754a0e1ced7494b11063d8c698c1d6697)
(k 0x2258b312ecad2fc5ad8b0912a5fa7424d764a9aea90b17398e83857576916b97eb3))
(b 181
(k 0x17670a0426d7e6fa7a0ad5fa4dae92c25070bb5594d2b57e102bf41daea9)
(k 0xab8ea32e10ab8b966f909b4b63a89a0ed715639a7e1078bb8cbb126ad599e21af133c4f90638b8fe56c1d3a0ef49a0f2547c9d39d193e55305))))
(b 109
(k 0x1156393ae738c4fe168aa2e719bee106aa7531909c265bc45995206355a5c7f2a53a2cd318595a2cdc66fa121669895a4baacc526ca990833d56e717e1669355952df38e2b07)
(k 0x9d3bc912bcc334ccb2b41e5be8c9af151565f9969ca528c9de639aa6bbfc3da2aab8fe8498a569a321)))))
(b 214
(b 149
(b 187
(b 74
(k 0x17ea7284b91be339724392eb1274479624a93a41aecb7)
(k 0x5681c4312c7f21c334975396e439727311a4291e4b96e830bf5895a4a8669948f2554e2b4a72cd7f0c9589425998b0927a4c4c85b9cd3f53d0a8491e9b))
(b 181
(k 0x2c42c60e63a1e27a712e49b9fa9a8109eafd26a6bec227075353f559212edae8f0d7559c25f96235cbf1fc3faac5d9564f4985fa0d5b09)
(b 193
(b 74
(k 0x539e2638ce9325c489765396278a3c438fe63a7e0654eb1d3f4251e4193620eb34c45756d2eab)
(k 0x73058b0d3b399e24187f55a3cb72e4ad1664c91e9b13f6195a0cad5599e20ce8f1950955a4c12a732ad1e5692e2b463aacbf264bb2dd063b11a4392e358e62ff094fd413c5264f))
(k 0x23ed670cfcfb44d071569fc3d19))))
(b 129
(b 74
(b 181
(k 0x4692eb12fca72bcf109b24902ab1c6509623395e3f9065590ecb)
(k 0x2ae3acb35ca129cb10854ba1239d5666bfcf109758976509365c93a5b82754e3cb9c59a52df33cff21243a7ee355c54499e24b9364199a13ad53fce341cf10d559a5d5721))
(b 98
(k 0x96b2c308ce3faac970ab659e2328fe4ba9c3ed625f9e2ad95665829e1f874ee2a06591e167898655d9c32d76559de7e15abf29ccf2ae124f)
(k 0x4249eab25ca700e4b896199f6659c63b90e6b2e47f10c27e438493a61871a156e9b0fe5b88a8ecb72140ed3255bfd2e5d86bb44ab1c4274a319871b5cff484df356763b2155a83)))
(b 119
(k 0xc341c23edf839f6ff3c435df6789c220dbe5dc842ac6b3160e15aab264854d972e3)
(b 179
(k 0x33cdf39c194ab6f9af1534c166c773859b448f6f9af21256989be1e4157454993647b7c9d3c62a32dc65686aa3cb32fcc50278bd264d91e43aae42a7)
(k 0x3c53f274b3424652fc84b84fb0ef659be8490970c2c65b8c73976969f66599e719c315)))))
(b 84
(b 179
(b 206
(k 0xa6a910c9b20cb712147ecf63055da55265a624ddbc10639d6e4265855c0cdf2a5198ad5c15267909feb3a6284dcc96a1665a3292ab684a621beb72a4ab7f86d9bf312acd74b5195762b87)
(k 0x13114ec3898a9cc936d3a71855a7b878a855a5ca73147390d6ccb20a28aab32ec6a0c7d0909d49a1647a5aa295b719fe0abb1c14e342ca754cad73))
(b 149
(b 208
(k 0x14eef18e5894e43d3d494d75dc2c9d4644b53d539364ec542de7a5494e5888eb4d2b29d56e324a699c68ca3a384a9494d5254d72dc97039dade2b11e22586d5150f3c6d666aae4373)
(b 206
(k 0xbb2dca7514b135c1573169936a6a7a6bc2cef0b15ce622e6ab4e96e2ad252c553211523f93626221a9ca938c85274b726f0f15)
(k 0x25d2141490972c39275b26c33ace1aa8aa5c9b2a6af1f4244f65a9ca8a1533d85cad73)))
(b 129
(b 199
(k 0x4e9e26ba4353121aba0ab19371f0a9859a677cad095cc34d966aa426b9df3b0d3bc93642c9b38d42a6ae6176f1909df3f)
(k 0x54aecb122a6aa9cd32dc9b0d329d966ba0a0933d7f91f9091d35ce34567f41))
(k 0x22e9b29cd535cf12ec27e73275364b82a62eb9dbc8594538cb72767787131908df8a9f678996b9d5c3853a85a2a54c934553b218e1719363bc449aa5b99b2132ce3b9cfd4f19))))
(b 74
(b 244
(b 149
(b 198
(k 0x4eaa57b0b1478fe49aec2de1e8ea0e8bb8c2fd2647a0f0b)
(b 208
(k 0xcd0f197a4a8f1fc4b5ae24e4a8ec2d1726c970fe4692a4293a4b85da9cb12751e11c8f4dc5443d568591e58a2a8ca5e6696ee3)
(k 0x5fa4d0b55cb941420e6282d6ca9853a3c812a45491f5338c9d8ab1683ae621ee741d2512d559623c5255d9c68f82cbd09)))
(b 179
(k 0x2e45ed69516635b5bd674b4e3092b3dde899c72f4250b3fc1394a94f5b82a5aa28a97f969326172b)
(b 129
(k 0x1c68bcfc39e1671cad2f27a9faf6adc545d9625f93a8a96e6a9e27fc642edae71aae1c76b354f19788315c4e9c6470d785ae4cd25e7e7f873aecab354cb536572d)
(k 0x9d4ad0545d5738d5b065aee166f8bb6a9c24e8cb71cfc8a88ba6c9796ab67ba5682adcff))))
(b 175
k0
(b 208
(b 193
(k 0x1c36b354bf136b712d4f2ac549264d92e66b24499ce4d9be4899a4b98a0e74bd3d093355614ee131cf12744b87aab04baacd7b5ac51edb)
(k 0x47b6cef2acb7324972e44a51d245b66499aa08db8c9bee3))
(k 0x2a48f6699229c3d9523990e4db6cc92dc8fab9a32115673a422a5927d91e7190712c3755c871fc676d96f05))))
(k 0x2a5bf1910955cb52505e56926628e62cf07464a754c8424ca92b4e382833aa4932de432f0ad649c649a0a12ecd38e333f)))))),
(b 155
(b 169
(b 121
(b 104
(b 178
(k 0xa3bed252551f40cd73e43ee7a44a067c9af3f146948199fa449af2f4deba8f93747e360b59e974a320e8eb3)
(b 90
(k 0x26ead2147f57c3fcbd6347d472ee85a5ea38a568c4411e8eafb073f)
(k 0x2544293a6a9ed2306d5094aa9314b328c2c8e24a8d6178ee1be774bc6d529aa25ea31b4d55c9cc1b4af2169a5b894c45534c53f48c2269b2f1b4ba1726d4bcc523daa63)))
(b 174
(k 0x53acc7f2f49d04abecc6a997ab52042d4b327542579468348c11ab33ed062ccf65ea46ad019c46529787da5f113da46a525e5197a59d4f3f94e2a68318d4748db28f)
(b 84
(b 110
(k 0x888ac671cc41942819ae448cf330595f9132529688a6e82aa68f89dc24f99fc2c3e4ca0a68d175426bad428ca542a6247912df)
(k 0x1124a94e819be6bad48f0b97c91e829065e85aa548f6f97ea326608d849246541431a756a668f6274bd41a165fa841ee225e93b4253f4dcbd48ce64dc0e6df9dc44bd1ecc1a773f54d06a5))
(b 184
(b 108
(k 0x37cca4e9523314e4a9225c902730891cd6e368ca83)
(k 0x3da54732f44a95e508c64494eb52744496e2f47519c6f4a902ad1025f94219c7b5c92244aa45197e4493a6d9426b96e0c6b50851bd5a894552916ad747d2a83))
(b 74
(k 0xcb092e54eb5274212afa84af5aa0c7b0734a93a5094e91a3c6b94e2e827a248f2e5028f9aaa9)
(b 194
(k 0x398ed311954f314a90a948b5d1f2e45333429a626b972b5)
(b 204
(k 0x2f4732a4284bf225525c8a65e9fc37d4e4893a4092a5c94a7b15d205662c97e50ace167654a5125b856912812dca198a3e83)
(b 214
(k 0xed011acb5112809725497e731125eaee13c95284db9d8d74c51f2a60283)
(k 0x27ead0a95694e508d65a92a3dc243fa7682aa698a8ec9a36ab81bd2a831fc8f3367e10b56866831fc730bf40aa49f5f2e51f)))))))))
(b 151
(b 117
(b 104
(k 0x9bad4ba3da3f054fd675241ee0eb94c40c72f4dd3f2a5472d60a8920c9b)
(b 89
(k 0x3f0b335414145319cc727e4b98e8306384844c166ea9a46b5)
(k 0x3da44a4a34fb28cbf2743352e5c8e62994a4d8a55049128c9d26d06b7099cb53f4457541854a25410f6b9194af26d2210aa947cb966831936298e7553648515e3487299a5251a24b919d6a95)))
(k 0x1724aa8c9d10b40a6238a4a4e4b72fd033ed2a4fabc40d365491e1d52a6a93a7d899c25250f632902912757ea7))
(b 126
(k 0xdf2d4852e4d73548f2549d2949f09527c8123dae6f9a63697eaf131414d747d234b8c64793e0b7a0a0ccd2d53ab30b76f93a5fa16a7)
(b 136
(b 123
(k 0x1316fa168114648a22a7a4a85c8c4f5025b906fb0795295a5b92a3194f09)
(k 0x9504fa345d509f24794a53832a0c6748c18e2a13653919528eaa6424812a53f9ead49f4ab3c9135c4a9225a942859beaf0af4d9425294ec704fb6d065a8c653922b7))
(b 96
(k 0x4eae50b1cc9726cd328c42d422470154b1ca518ea727c7e902669be418e653a16af15748ca3206028294e85836502a2c05290cf2f48d3357d477e93eb3)
(b 91
(b 171
(k 0xd3224db354949b6b727448e8a9fa269ba3a9685caa5239ea527eb3c0ff5f84a7e809074ed1d88a46475234a5fab3)
(k 0x2dd1f40c63b5d3d14d67a066b9aa5ba543f5316798ea1041eca7da6d0328d6e50b7c28a9b6f9fa5c8a698d429297a5685bb7c634448329afd4eca626c950653f5b69e98d0329d6ab3))
(k 0x142c72dc97294ad3f49f13f679126d97e9d29e1faad2766eaba1246e2215ab72767eb3)))))))
(b 149
(b 175
(k 0x37cb71099d9025baad172742ae0640d2244a2e4e89ac0d1940ac45493aa3a2e2933d8491abb282a2a5689a06a4a2e2834782a32b3)
(k 0x1295dbf4cf4fd0909d9ca8294869ac59e96894ce5253f5175dc145989cd3d031ecfd5056296842a54a12759e5148eae29e9473f69b3957d2d5dc4414d81a14b18899e5f843d4a852848f235770b))
(b 119
(b 133
(k 0x4444f9fa599066f99a5a98cad2e4a5105ba9be1fafb4a6724ed194dd23909c42eefd8d9fe9088588a469b)
(k 0x58c442069125dba7f888a6c9763a5ab312215aff2c4712ae1210b094b5667db7c40e122070944923949964e93e1028d8df114a5f6bb))
(b 104
(b 184
(k 0x1be9ea0669cd50721683a7a81acc2ec85afa3683bec41da67da7a1b59e59a072313f67a728c820577354845db552341df747)
(k 0x28f170d39bc1d034b4bb0bb419134a50b9ba2e7d85dc6cff2b4972d68efd48d3f))
(b 99
(k 0x7d9a70537c176df4a52d5993a28f397dbf503485230a0a7303599426f9fe13b41c0ca69fa9e96afb37ca35da5a4fcfb1a27dcf4d33f51919a8d9a26f95a339061dcdf4856a7ed1d9f11)
(k 0x33cbb414fb49d110b39abfd232265da9a4e9be91ce429ad994cb49b8506ff2357e4e7da230b))))))
(b 169
(b 123
(b 102
(b 101
(k 0x474730f71bc815ba446a8ee4087cc44d95b9231ccb3284a98ea146e8f22a87a32a4aa71637d9b6949463dca11e63ac1)
(b 136
(k 0x1bac328cff2bc7f831a04ff88983070fd4a9831d)
(k 0x9730415307889fe599b25686c9feb72b51536cae16f073fcd5a288eacd0b36484ca5f2854b448e02102d529caf28dee0cab71e4c3949794c5233063a12eb730caf244a72bea0a52b2a05f6dd)))
(b 100
(b 170
(k 0x13d4753f3ec712828ea526ca7e90acaa2a4a991f694a7a80a9e0b38ecdcfb2aec11de3edd)
(k 0x7dbfcf90993ba62ac83cce4992ce3a60a8cdb1bd5f175468fd3ed3146d393063a96a4a24b234c5bb29137216468da96a295a3d98a6ca66afa8f07))
(b 110
(k 0x30a641cd3222298de50259a14ad29d2d2ec475014a52d429771f2f4c9)
(b 112
(k 0x1aac9204c32dca30b34a8fd4099251a16832f42063e5091a7b)
(b 108
(k 0x8ecfcd113c888f208895d32b7073288f232a050a5d832b754f310373dd3f358214fb629763ccc51529c8668879244814193f264244d640a767bc44e65e9dc35902919668a9a2fd)
(k 0x73519662543fdeeaca650735481609a28329c7b04c98a735194e649fa5097a87))))))
(b 119
(b 171
(k 0x27b2112e449fa4fa224fd36b323a4d9fac127e60860a6e89568c14da230904dc06c6139bcc45459fa1e7ea5b23)
(b 179
(b 126
(k 0x2153efb204a32cc20d6644a5c888e61b32332966a7)
(k 0x11198a6c972b483083568ceb3088a6df6578e2528ca10a65335860ca9b2b4a5538974c54540d2d29d1209b41a149127ca707b2782bd250a40ab4a28ce56a5d66dd))
(b 151
(b 195
(k 0x1234da52989cc654744d9128eb0427f317ba3e9092eb3)
(b 211
(k 0x4dc24c13ecb304ba6d1f225fe2cc772643ee528947c7a28a540fb529cd76599362528928d6a5384de9af73ed2e65)
(k 0xd426e7ab33fc710978ea5a534ad949220d32d2644e529a6a251d09b6090a5691ab3b2a5426cb39e8bb2d4ad16698a5cc1a6859cc4c126e3aa3)))
(b 195
(k 0x91a64fb425314eca32ed0f53529)
(b 211
(k 0x2ecfb534c109926d0a6294e50b540aa952ece63d98a0c64d96723425313050aff)
(k 0x29499204225fe97933232b509304b310a1652aa9ac2a64fb7fa5238a5a87a5426c554c8a72ee1e21a9eaca9926dfea3))))))
(b 143
(b 121
(k 0x2aa0ca12a48f0553b8caa50aa5294e479425497b4511e549b66093ef90194aa85529925691a5481956a772152d29d4315047af592398f216a6523cc13594ea3)
(k 0x85285453e45153295044a65924f9024692a50ab48f28cbd294a90c14d8f64a828d829b294954c8794797aa7))
(b 151
(b 117
(b 107
(k 0x1316151d254ff225073e45370a83a62a4a7a40a5265)
(b 99
(k 0x839f6831cc1f28d949f67fa4a25a8d2060e891292e9297da460bb4f59c998e8652360e9b0a9bde3a86abe409f628281235495160f1f)
(k 0x2b45312dbc95a53aa2a49945693ef949441dee14cf917132a63074e50253a1545)))
(k 0x1d44e55e4c8ba9ccbd4b65248a54f903d3ba365a8ca53a8c5399a182ad1d4af235360654de1546c3))
(k 0x4f49b30d0f2b4c12344688dbf5394fe3a9ea1ebb12e1369923a5696a7ca1ad1679825798a4288d2f47356576ff)))))
(b 151
(b 124
(b 102
(k 0x17e879e42ceb793a5a87aa68712754d660aa42ca4971cd6e3c94e95089afe825053f4456ed9)
(b 99
(k 0x81a0e5ac9d2d474fb4a4334843667e3fe6e84a4e7344423b377fa5a838a8be50314583aa71f5985bcb50744652879f683)
(k 0x15e9726e2645328c8523d5e32841a7c8f6cacca743c26e9f25d29318ee5e91e1275ba228717eaf3643c98694c1d06ab)))
(b 119
(b 117
(k 0x26c852940d68588ab4d919c9f06b96a026c9210afa48c635a3aff9ba5ca7)
(k 0x26e88a427f888c1cbf39cc4950b54f9364b859e4eb1a1d025384c9dc97224bf21ce72328a5d9b2888252ab3593d5a1b2634453709040ca53f514f929e22fb))
(k 0x55c3cb32bd290b37c9f694a544b5a64449b949889514a64e95599f685c1c366268184a8f29bc9cad2cd0142e0e879f61cc9b3ee22a7)))
(b 175
(b 124
(k 0x2cc05f42a6d6e26c8725d7e992c42bd7ebb23c5791243932858f211f276ca1e12e630b35b8d285932a8a0e6eab)
(b 119
(k 0x22240a651f33c25cb5204a89cd326291267957232ec546228f976fb02a9ac634b8ce3997725c6348c7ca029b294734298ab3)
(k 0x14d4dcb32bc2cd5658a7cfb13741eee478992ec4540d5121e46b49f6950972148f519765f9f611f015888f1a499194cf14983842d963a9aacd56c9)))
(b 181
(k 0x4fd1126e4fa222ad82f9494af29c3655688a96a2abe166ab3066f072221456095aab2ec6b4366e26e88d2d233f61ed5)
(b 193
(k 0x4aaec8f29cc52fc51522113a2aad4e8cb549916259a7e4f9aa96a1226e599373f021e8b735aac64b89726537235b85da5439ac582f9)
(b 184
(b 171
(k 0x59d052abb204c1182969033d3ec2ae129f8b9d14b35ba867e93e2ed82879f751)
(k 0x21d62b76299e246a733c2c61260a6241d44167291d6ae848b8d454964d574c66eafcb55707061b053955891aad627d99e14e7325427d624aa86fb28c39b05770f))
(k 0xf921c8326c8f04daddf210953c1d2940d1d3e5572d))))))))⟩,
⟨(b 86
(b 162
(b 159
(k 0x48471826f8771b24df36e2f073b4f10a8cfd1375a066f858e0ec94fdc62c6ed4bd4790c24d3)
(b 149
(k 0x12f43d1715f275375de36799528fc1c3ce5ebba2e52a7e3ba43051514b53a3c81fec29d1224eab5d61628d41cd318c7f7198e26f6b4be4309)
(k 0x136e3354185a6819226f84893edf38cd7414c7384d359c1cef121759c6829aa819e20ff48566df0b9ced638493a8fa2ae3839de0e348612eb04bb7d666a9524ec1c38e0e69bfcef9bb243bdaaed)))
(b 178
(k 0x97b6ce102752afd69871304d3485b6f135507192718b0a74c15650747c11d8254a132f6dbacb3)
(b 122
(k 0x8393289bacb31073ad22df1cad308d926ed3ce425f9a683a227284ec5c794a4914ecd50fd48c1dd6db083bae1210ad3305e6e3086a45d67692d31dfa12a9d13c6130622ef)
(b 98
(k 0x4abf51131ced00dce2849dc9f6d9c6236db3bd920476d9c4c34aa74236db769c24298e71acc3ad211ad733858736467a426fa126990a59d8dfa1a6a8a5afd889c6e5)
(b 90
(b 202
(k 0x137759e2a7a7f0d4446d9e26f9c20bab54f315274d34b5ca0ae974549d75bf4182956f9d62629d305b6719a687bccc7)
(b 184
k0
(b 226
(b 174
(k 0x1ca75a9f093cd533641bed9759c28a98f1f13a96877acdfe699866a9093955b9086facc573bcd330c9d8a83ae42c930c429d6df384b331d8337)
(k 0x60b7cdb3ce127f9da77cecf139441cef769c64f9e279877b54db3cce538cd93c5830d))
(k 0x3ac6092e6d98eef4b42aeeb609664e9fef31de3bc5d5ca77c54c74852fbdb0e3bce533cc30c96a9be4cb05d6fd))))
(b 202
(b 74
(k 0x1074446f93ac590759a9e1bf0743d115483cb7cb360bcce506dc1d3a619be0db94a5c3ace2cf284d3445ca484e13cd66fd)
(k 0x36d52f33c46fbf467bb51138c3b60e1be76a5d1f51d2f2c48553dfa8b9c688b94242977e9feb30fd729e61157e9e5be639c6c1))
k0))))))
(b 76
(b 159
(b 184
(k 0x166bd20c4beee5ea86933b4ef067ad50746a424c9de59a26a7842ae50f255a6f7)
(b 174
(k 0xdf0d3709da949b28b8d337ccf3bcc1a7c552f094b6d2f264ef388db6494241c4a5b699cbcd96fbac4a820cf32921cb9364cf25e9f21)
(k 0xe38bbacd348475bb4cf067d3dda8b9c70344cef3c437dd677a4696c3475a3e719be69a42a7a2ef7)))
(b 124
(b 165
(k 0x106fd58ce951c77434a98c6f33dc364e99698e099a99ee832a49f7596b1f18e919ee3096b11)
(k 0xc389bacf140ce112181a0a78a2e2c68346d057984ed7ef341d1774a22db0f3429e287a06889ee132bf7f883c7cfd48cf775b7c4165e3cd3da0aaa91a5aa5851e3ee93de0e888fee3))
(b 110
(b 164
(k 0x999fecf0839c59e5092264bbcf13840c799a770390a268fa1e3fe22db)
(k 0x1a6ef37c0eed374a7c61d058386fba4e379a06789de91b2441e0a8686327c4b35482c1c934ede6db52c12a3197a41b1ccf779926a9c6829c311))
(b 117
(k 0x4abfce31a66da0a18d232451783ba437d2669a2220ee94fbcc7f9aa6ba0e70a26ed09f8f9e66d98e7ba1a3fcd93dcf3435da58d2d0934a5078f9e6ff4bc31e5f217e93b2d4c72f54348e22ef)
(b 103
(k 0x142d538c18cd24fa4688b4c29f2175831c1cf771a2279891ba52f3b4f3445dec90a1c45de709c6828414c65b748f33c4ed3ac3b41475a0c0ecc6e9988eb41d0d3fd053a646db)
(k 0x3adbec93843adfa7f9d2db34c242d9649da5aa22126db6393eef0c974a226d96ee31c64a883bad2934c3a60ee31fc749d63cbbc8d6496e0f74ac7d2f3a447d9eed3ccaf15))))))
(b 66
(b 226
(b 124
(k 0x94b94c33c4e13bcc71e6789de729ef21364b112a4c90e8483fa64872bc90936438d6c32a8c326c996c861ba48321cdb2655aeb1e6909de838839eee91e536e3)
(b 174
(b 159
(k 0x6fa549b9e4e13bcd9037deead9b95e499b2eb14f8492e4995f3dc831dc94a4e6f21)
(k 0x484df3bcc734ce1077b247933e6e63a5270c5433cdb18721759e2699c3090ff839da4844a90649bfcc7779c2b3))
(b 164
(k 0x75c1d130af7f99289bbd0936c4a8ee212ad1846d4198e09ecf11d26424b3394af41cfe434ff44cf341d2f21)
(b 194
(k 0x83827a4c43ab4a9364c91926d9fe124d9deeb07fcdd928489e4d84db8d6e3f8ee26eeb38dcaf7)
(k 0x9d9d27bc24f30db396129f9e277a1a7b9e67720e748b708375897908fee54b4ff255ee6d952192f13cce50db41e76eb4849084f6490e5b8ee3fbde1337)))))
(b 206
(b 163
(k 0xf348c41e4686b2436d52ed2dc9f9d28ba1a76b9424d9e649869795a4d9da9ec244257a4250774907485eec1)
(b 184
(k 0x2ddc6679aaf735ced0df34d0a3f9dae5384c7286919eeef)
(b 164
(k 0x67b548abbce136c25dfe5aa7e2a4b56784d926db3858f21)
(k 0xe360a12f3077cde2a1cb874b53f2dcf371842b25fe63871bcc2dd366dc1d3f60ba4255be718855b876278ee4fd15485ca20ee335582f7))))
(b 216
(b 124
(k 0x3f906fd103769fa909c7333ac16e9b56e1281a2ee91c681a26908515d6ef37d217ea2323)
(b 159
(k 0x24303444f71d27bb8ccf0855f99e5aaa2a29b25884bccc9390bf486848666971b6ad365fa8ba26849d2eb)
(b 110
(k 0x3b526472266da5ce3)
(k 0x56bdc7f36ced4851109b75a23230e35ba22769033c4ef3fce30c69ba5d926d86dbf5033fcc7384d303cb25d636d8e8abbc25d92e3919943fdd2325de709b648cf77e86db1c9733c85385dab3))))
(b 163
(k 0x1b28fc1ced3cc8f9929f92a8a96e0ea9b1fc87609daf71523ba47050a2c8d1577a664cdb626ec125c7947d153fcd96fbf4c392f5455b4f505919b309)
(b 157
(k 0x40dd279b6cf744420e6574831a16123be2279b2425dee9184bba5113cd363badc3a5363f90e4ba0ac1)
(k 0xf13852d33cef3940ef7eb3dee6d9c2829e658c443b6063a4cf2cd374251334dca70860ba53348d116f87ec8d3f444c13a5df15030c1c796f99e6d8c96993748d113a5deff))))))
(b 206
(b 46
(b 90
(b 184
(k 0xe524267859c1ce56fa7a6aa1e6b84aad5def7384c7)
(b 162
(k 0xb757d371dc1d6ad8493a90a06779fec9212a5a42db1074ba7e81a42e5083b262a7fbb4a2a2a4ea429fa0614b83c24f747dc6c1)
(k 0x27e7fd4c36cc12f4b775c252140d174cc84a66ab92e3b96e1bf6360bcc3fd5e1df21424779aeffb1a1e70bb438d928aa125b9217689e4cceb47d0927e9bb8dca20ee330cd5454ff31d82f7)))
(b 122
(k 0x64b8cc1395113ccef0db434f7239fca9)
(k 0xfe43bac12ae567966719be6990e6086c90c970fc4716c2b9ca7721cb74d93ef71da3f8d341cc93b9823050921c608ea428f23f90e5b1ee8fa5e9f9e6849da570fe0992e3c98e4893a7f9dd36e9)))
(b 56
(b 90
(k 0x45e0e84ba41c67fcdd3f74856c25d6c93cc749e62964f84b6c7b8f77187bcdce9425d6e50e13a62a3bdfe999373a642ed0e34dd0f7b9fe7098f11)
(k 0x11a4b8fef70304eef715c869b2b4a527ca90c113727d5a4b98e38c611e48531d825b1827f0c125e8a2b9dd361d896e9064bace3394f33bceebd))
(b 90
(b 184
(k 0x3fc41d9e7f8af71a2a6a9aef7384c70f75aa2a72a7eef)
(b 124
(k 0x20ee93dc599b6ff31c619b6569924e9feeb11a79a1a819fe7b8613ad9d4be0ee3)
(k 0x6490ced26e869d28485b76ab44f8e37ba7e86a5cf30ed2a5d29f9eea5abe97876a0f33798ff3b47f95aeb34ce51d27296e69b8e124f)))
(b 98
(k 0xed6d86cc8d1121d925b2549f09d9f96a2846d2c46e3a52e309dc8d9da7f9ee79875b24e538cdb84876c24e509132bbe224f)
(k 0x8dbac0aecf34cee0867711c2d52a608ee4295cc725c874dbdc9f2a409697118ae2dd234253f2948711f6095ced0dc265824e8ae099dc9f4dba43ac7611ac113cd9444ee7794abd)))))
(b 98
k0
(b 216
(b 46
(b 90
(b 170
(k 0xd53c4ff3ace32dc719fe275d688b244fdde8a9a64fd4b34dc6e5)
(b 162
(k 0x76a5cdb3945ae128bb04ad)
(b 218
(k 0xe360cfdde79c3503121454cf275de36515759e61d6ad3048572bf517)
(k 0x1d67f91177a2669d2cf338d0d06092dd67fa56779e279894b045164275bb4c786848509b586abbd824b06ac85830d7ed8c152ff435da8883faf5fb33))))
(b 74
(k 0x11b333f5533046b123849fa7b83956af73ccbd88a1c424fd46cd6a9a66305d21c6e52e49f275ee7f1154dcfd7ba4279a2e8da6697)
(b 78
(b 170
(k 0x1c6d991a22c92dd093b49f0ff6f9c6b30ad759a634dc6e5)
(k 0xfd60bace52947fad60fed521ce325c146eb649a6ff91ba5110764392a21dca139da59864994e51b4fe0ba4a9fc7128c852848d60af49f))
(k 0xda60c8dd29b2226096a728ca1d8869ee3b3f4d53057a872a44b042646433dced445365480cafd27592599ee719ca36894c24fd6091d7a1d9fc9f))))
(b 90
(k 0x6d7696eb3424a908bbfd5e54a22849d2db3ac3bd2e3ddc67890975a2254b244352e7b81e652fd3ddd688834e2a71d2d0ae5)
(b 74
(k 0x1e4a926cc70c13c536851b4913dcb52227e9ee849fc4862e7f9e60f2c9395ee8d9fa97)
(k 0xf7305d284a6c9194a3696a7b93e28c9926c9f2146493ef734d5a6b2a40c191a6c86199527b81e26b48b046d3dd7a7f))))
(b 90
(b 180
(k 0xe372a146d9522a8f24f31c4ddb6769fcd91be6d9ca7188d279d6ad)
(k 0xeb64bf4ed3dd3f4343fd1f7b9e699a563bdfa6ca1a278ef41dda9facc10a67cdd3f7b88fca61a056bacf29092f37365fae52a505))
(k 0x159dd52358962d8fee948c122ad1fc1fd5a9f3592e26e84ca4c10c19ba123f8ee9fba4c74dbdc212ad13cc11dcd6548759db094dcef3dcfebd)))))))),
(b 234
(b 174
(b 196
(k 0x274b317c843bcf1909c2cd0f1385426196214f21385665697d7759c78890aadce51996709be1072dc6d214bd621669888676c84df3844c642f153a3c162df36de309)
(b 190
(b 222
(b 193
(k 0x1baacb12cc4f2b4df0ce5393a558fe3b99627bc4f3)
(b 169
(k 0x274ad4d52f19cfb23c2ce7a989f292a3a17f871fe6abb)
(k 0x59b54e113d41c7a3194e3c4df39d07a2ac441dce78a06c74bc838598dd1113cad739b26fb3c4c5e21c27dbb4df5f9ce2baf137e7a3c65ebb)))
(b 200
(k 0x5db842cda51b976278ce0c6b32eca74795ae711965a06909be3ecb1484a731d1e9895af1)
(b 214
(k 0x35d073ccf538435e5abba7a70a0e0ceab2c4a747b9c25b19658c9989b62f9be242bb31cc329cab32cd94786bcb53137d4151612f1)
(k 0xf95242fdc32d5054523c4c5be4e9966ccf4162d7739f20f15899c7f47a626ca1321))))
(b 184
(k 0xd54f43bdab31474cd4d41dec794885384c73bca79892135ce13e65a9ad3c242ab53a5a709f609555946470bcad2c4b3739bf2f)
(k 0x12d78bd52105db84f14769623c212f1c3aed6f2b65a162f12b54b09558a3c4aa96b79e2779167ab1c6a9966f858ab76f7885e799dea7426432f))))
(b 190
(b 164
(b 167
(k 0x30ca717e6baecc713a47b24ab095c853d4c545588654f54e27b214c556db)
(b 111
(k 0x3844f5fe90b6ca7494c94a50941cd533c4f64283ab65d9aee7)
(k 0x1c2bb39c9b41cc90d5325625694e0fb48b5ce114e258ce9eb6d2759c94cf23a7a98e73a0e2c4bb6b99ec30d75da0e1c2bb20498accfb5f9363554ecd)))
(b 169
(k 0x8ca12479dc3ba741bebf3ba8c9b05f89c4f40ab42fdc28398e4fd253ec2fce3314250313de2a727a279fe5193a5398e6b8854949119cd731992b3)
(b 149
(b 167
(k 0x23e7a3942473073538fe339945389d1944f67e93a3d624d89d23d215598c4c55b39a5655a122429ea748f1ce7e77)
(k 0x2ad7e969fe67a4a668ab71be49ea42f32b4a706bc856209b10522635984db5d253e44ec1d56e7))
(b 129
(k 0x3fcfb35c2ce0e6a9be6b9fee733413aab17eb126c7f2129fa0696a9cee08f90ac4bf194792ac9d0bb249564e8caa73185dafcab48451596a72b49ef1)
(k 0x58b7d190b3445569291e9e8ee6ba32e73ecf308ca44df31cd50eeab30dce196bb4b4c741c553ecab40ce138de2a7)))))
(b 214
(b 169
(b 185
(k 0xe13bcd50bb70afc54a8284946569194259ad7)
(b 189
(k 0x27a6aafca72449d35cc719ae1039a8d7e6392a4d8e256895194bf3854ef1)
(k 0x2cc4198e9e94e618ff354a76fcc5091c2788726b98e3c4a92ccca2b4bb2a4b315259b5d2229ca9384bf3ec8f4fcb39ec849b9669faaa9e848a7abf2b4b39891f1d)))
(b 157
(k 0x13a659e296a9c30dae5892d43cf14fd3155b6c8ca3a83a1e6f99a0969244f77c1cf34252155851aec1ac9eb10e295a1e4793a84aade2c9)
(b 184
(b 165
(k 0x274ff33c6b9c2bb1c2a709966966c7344cb09e8f51d9f9a267a0e7f82546e9d10c7f1b47713d8e4853d535291970f4c466c1d4eab)
(k 0xff3ed2143c1af2b4c64219a55b554e4d863b5cdf5460e0a7b589eab1f6df20d27879fee7))
(b 193
(b 167
(k 0xbb9f9f663bb44c92a4e9865f9765686334556db32c284cb2757611247d653f1accb588a92744f55b24a685fcc54d3eeb2659924665a778bb708654fd3123d56a7)
(b 164
(k 0xd53fcb12fcfb41c2ed9ae1122569665f98a4798658b5c5069a598c24b94e13da7bbe7e98a12ab)
(k 0xab0950ab31b5cb13fdb665863aac9530c9d2c60ee7324fb384708d731cbf3849530c31c816b8ca5f9c254aadb665855996d5274bb2a592ef)))
(k 0x1de96c1cd538473c64d73ecdf42513166739161e31d464f343ce744db623a6595693bbc30a4e84bc485648a0ca527059c1e57133c4fb1b70943ddaff)))))
(b 198
(b 184
(b 165
(k 0x278fe3585f370a75f8a94fcd129c4f559be770cb2ce4a1b6c71fc812455113c612b4258caa292227a9d5647)
(k 0xbb6f9562ad0771be49285e14edb41d213eccf23836d565391d9aed4bc2548e3385e278ee08e85274c332c55b1cd183823aacb3314cd30d4ee7))
(b 193
(b 164
(k 0xab31cb133833d44ab31c9e9ed9d3729c970a09564b2c8bf31cb1274bb928479947713de223c4731ca766cfd27)
(k 0x3c4e137ccd38cd50cb35cc7739c271c1c0cb9baadde162cb23c9d2241fd8a3b912a70896b9f64f7899ac91565998e7893a5495a2ac185925f91262956f137cd13cd62db))
(k 0x10f3244264ea744d2f3bd190636d9e26184e588ee279170705dbb57e6d855c74253678eaa293b25de1e26fac4bf32c31dce7689eb31ae649be789c6a698e4254d6daae0eff)))
(b 184
(b 165
(k 0x13acd284a329c7337c7c97ea908113ea29698e53acccb326989a22798e09ea765895548ee13c11e0e878ee27a9c670776cb1eb60f9b5c84a7cb52943e7eab)
(k 0x2ac2fe32334e136e6219ad753ce190bb4a7156e332c08f355760e8ca1ea783b88eab1cd36354ab43cc353d4ee720e7a9f2384d53fcf998a1edf))
(b 164
(k 0x92cfc3363287a4a98bfd270ab6b9629aa0e70a4a2077b23292a7a81a1f6fa68276a25396255dbe62534d553c08ecdbabe50f038b84dbb2c967f21)
(b 169
(k 0x2c7194952d484538d737d6662942679866a9924f2125398690936509024786fafd5277)
(k 0x335ce6f9ab2138c558b3254ff32dce7c9e671c1c3fdce14ecb2a49d779ae1971949d2171b241dd097fa7e0ef9f952709e6774c4e390a4edb))))))))
(b 174
(b 190
(b 96
(k 0x9e976e1484fb3ccdf3d44855619c7f16d766382db7d4ef1)
(b 180
(k 0x1aafb03faecad29e927db8507364df1396f93a6c94b7dbc521)
(b 222
(k 0xf137cbb04ab854e13c672b57e909aefb04f73976338eecb0db3ecc9485e2154952adce254db2c4bb2fcf57ca742fc7b16c5e20ee73e49b3d5212f8feb3)
(k 0x9b739be5fa0e789f2047a5b9d9602fbc6df4b59d1f7d81c2ee3ea5a8a0e18ada5452fc2cdce9d3667b77))))
(b 196
(k 0xdfae97ef142c53b9c486b6bb9962cbbc1bf15789de73c1c3c6424e9f2569ce9b)
(b 192
(k 0x3bc7791e709be5f9f653a130b26c2fd0733c540ab6bd35352fcfb7799685a0e35d0732c9b739be8aa13211667094e6a98e5a90a12edf5f936f5)
(k 0x176f54752141d3937c2fdbe89a1694a129299632c275564095a1de4f1fd675b15b09908ab3d4f141cc935cf93cc2ed4e55a423f95a83b7e2b37))))
(b 164
(b 190
(b 180
(k 0x9ee1c257875fa7a46a0ec796a4f48435ab4558f67f)
(k 0x4f556db35cf90d75592a3355b39e7a648bf8c8bf7ca7429e32b397e6b8bf7cc546a9ae1af2b4657e5a9f2fb2ce7997e4a99a539920ab35d026723ca71fc4f326562ce2f23c5f17e4735e3eb3))
(b 214
(b 165
(k 0x1e321477133f56c8f3ecff06bd9cff61561a6a267d8ab254c73fcbf35d675d055b5e4285bcc2ad668fab707)
(k 0x8abedaa7fa0e215c2b32167a8ca78842c7db63bafc7f883cad15739e242cf33c4856daac1ff09859ea73a0e425e2c906dcad097f9e62bb1f8a842682bb1ceab30d073c642d7))
(b 196
k0
(b 198
(k 0x79966ef1fd3d424851de73c1c0caf19f9f2849fe156952ccbf176d7426ba7d8ab25de639e0f21)
(k 0x10b038507b3d36167ac7cd73e49f9e683c64192856a9ae7ca33150f99ba3e9e8e223307a695d8aa7f21)))))
(b 214
(b 169
(k 0x2326191e84b1cdf12a779363bad427af131cee779c24489e1c33d4a87f3bc4f6baec2a5be7da124e9c22269ec251f3bcf35dafc4b91f384db29cbf3bcd71386bbbce72149e6491eb3)
(b 129
(b 167
(k 0x670838a5163597c2f1fc972ac470cb488ca54a12772125d921548f365a0e718cb4ad095593c8f)
(k 0x55c550b48413ccb4693638a0e55b8c455365389e7f859c2cab83b9c23daa659665d93a2ecab2cdfeef))
(b 149
(k 0x77ab4739e24d98e7197e70847ac4b36b93d03fc85ceb34fd0955831d6647c852d4fd277789c0dcd677a2c21295789ae5d8a12cde6718f33fdde38ca94dcef4fc78c25564f)
(k 0x2364d98ee73cd1538c73b8432d123b9424d8e27091ef10f12adbe6b9c2719192acdf35c8b73865bfcb3274e322ddf07))))
(b 204
(b 198
(k 0xf1ad965b721424b332cf93fc853cc549de7f9be7390ac90abad8ff3bd964ea13070f141cf96d99607755b2cb335cff42592e3)
(k 0x1c285a0ea7454e302cc9f5b90a167186bc862a84b6c26e6a7fa0e79855b2dde84b24242bbad84dad4bf8a87fb7e12106971fc3fdc24f4b566f5))
(k 0x73c94f556d15047b7de2aa95b8ca92718ab3c47338d7723cdf9ec6d090e3b3838de23fcf4bf6da32216c9778789ceff42ce383cac1dec9c3878996c97190a7985fbfe0e8b))))))⟩⟩,
⟨⟨(b 164
(b 125
(b 96
(b 111
(k 0x879265da264d8a6c707c99ca6319acaf1e4d9)
(b 78
(k 0x45a42d728cf94646d2649f087c850d6b8c684a4e85ac41f3274090a36946b3)
(k 0x2c4af0a5013d4b329c779f28791946ce6868a7430a763966056736c8ef2cd5f2d14e319263c9b24f9762986ba1e6314d5e81)))
(b 102
(b 176
(k 0x2fe5aa72424e95a38adc552ac3e4e6569de8c8a60f98aa7a432751108c532ba04568be398ae7ca4e0ca5f1fc5749ca68b)
(k 0x86f92145d1e4af4244254e3b902444e649cec43cbea79662274f7ca23272acfb081b78ab916f9081999170b090be4bf89a12f5a794f4651543e4e53))
(b 98
(b 126
(k 0x1f68da16b12cca72ac20519105624f96a22d4e4ec3c232b17db641954e518d644966f5)
(k 0x1ace229ab4338ee0ce6b569ea299464e85f14c7153afc4061215a6b31d13425026c93aab16a2fa4e3588e2993eb3))
(b 94
(k 0xad19c575325195a42c041dd32388bea7a4e31842cd9408ba5f1c4a315c99298cebf0d91acf5518879f4f50ca408de388662c8eebf5393e17e5f1bc9f15d5ec5)
(k 0x2ea74a32cc4296a21902ad2acc103669e7a8ad666681f5f6b529c9d214af2ad8a9f)))))
(b 117
(b 181
(b 97
(k 0x2bca73ec630e65399a3f9de6f27c70a4c658fb989c2558fb7ca3277a044da3e14e9b2264a385de55870a0662d5)
(b 196
(k 0x12998a877f29abaae28ea934f4643fd2e56cdd33)
(k 0x27c9724c4fa348919c538e64b8ce58aea65a046095e4f8594d9b4339365a87129d264f86625ca71b4ad27c9b11d4c2a97a5688119d52081b1cdd2e4f829ced114fd6f405264f)))
(b 173
(b 171
(k 0x20603214b45ac6d11)
(k 0x16f55c9f4cc1ff3d5a8972d49f4551b39a665e85aa054113c9f1029149d8c0949b69e734f91e80996202ef4f52b4a50932d31488a61df634ad094c4588da4a89548971464f532d3d6b21))
(b 169
(b 118
(k 0x12b2147ca314fa4902628d7090ba4d92648535408329cc5351c04d7)
(k 0x29b0109ba6a827081b5deaf2dc9b18ce19483e683293850249a44a3081498de3f95a54b3426d32222ef47c9b158ce47a32319269f))
(k 0x202b50aea049d27d337f895505194c42531535a02b57cb4ccd24419b21494ab2bc57a7e1a0c640a44366a29f2accd091205216c95eb57f891274b54746733602ef))))
(b 137
(b 111
(k 0x3fe727c870be6164f95a8110f85a8d130777c90285a668495a4788f234952b57a198f94253342c973193f2922a899fe166160dc7f2b44f8493a93)
(k 0x931769f394f923c8b25d0b2f4af029a1e775a93ea324a21e714041ce7694c654f146f924d6a9b048bd64a4fa2a24d25879f695))
(b 121
(b 111
(k 0x40be431df29323c0e28d948955193e8983864af949bbcd5)
(b 132
(k 0x3896a731fc8f1bc4314ca32b4404f54092a7098e17ea72c4953865221e5351a2c28e02889fe848ef7d8f51e4c78992a93)
(k 0x13e8128d29089a66a92bcad28cea0c65f48afcb5047abd22498146f54e922772256a3e50f3bcd74fb144a5224a4a34595a49867087cecbe479ccc54f828ce67714cad27c205ea7da4d6a95)))
(b 113
(k 0x14d13254c50f11e928b25a93e4a92594b5c12ab594becab2764892a26c634f97e3fd56102cb5abbc53cde51902948409c55622d8a244488e284a045d0a73b3144d69e62a132928d7f0b)
(b 109
(k 0x4450d4551343c102bf465aa65a2663946354e30b2748091b256c617ecd27c95459b2fb12a63a1e5b98a0939dace779d40be8b298ee318de5698a20526cd093329364590262a450f5f91ef5)
(b 115
k0
(b 165
(k 0xee90b3466946bf25cbd23ccb2549d242659026aad49f2b431e4289a1640aac1c2cd22d52519564097a5698a4a81ad5a8122c9b5f9ae4e9f691)
(k 0x136a9254a32024a839a6cad2d59a4b9224fadc10b29a2cbd24c975195292afc8f)))))))))
(b 176
(b 169
(b 165
(b 113
(k 0x7547a2c4a516bf28c711356facc2ece631a4245a82298b23a902204bb28d6a95)
(k 0x1214894e6a912c7274811325c9466f91ebb35c53946858a709732a8cbb6fa4a07739a8c8129c9b48afc37d36136a338502b309d5c840a9cad2457e7191e28c81102a74d966c3))
(b 153
(b 120
(k 0x16abb2cca922c8ca06a72f40a6854d90e48946b7)
(b 192
(k 0x2d4cd25ca7014ccaa3458949cc814b90abf23c14e524794e5a8814996e31acc28d4b4b858ca69717c77b784bac6b72bca7346ae9b)
(b 228
(k 0x254a72ec9330c25ca745afc8f2bc5b96a499022d8fe238ae47acc15d6a57823a545759871cfc7ca5c875ba6cbd)
(k 0x205f2b329caf0f94094ec3354538862a8da3e50a0caa74594f4b89fe1d1125cb7a2ce6b7))))
(k 0xcaf930cb34f4952fd0342d2533414d599366ab85078197e224b326e4a16e66b8c26d025e8e649accbf7cd9c20f25a4a3251a7a6aae448a7685936669c62ce0e949aa61c7c24536579465d966d7)))
(b 165
(b 109
(k 0x81b34af2d4ab5050b37c17caf5f93659a045d92a598e2329be489f6930bf4899a6f966a30e2488b20df87a53274d93ad51360be29a2d7e92a8a38972478655589e9d4ab23ca31965ac3)
(k 0x4daac26d234f31c7719cdf))
(k 0x2ce230322cfb10f3e91f4f56686a06838b3994fb3348b35c872b4b50df848812d45d40c850bab0912911025a8e64c9222ab294e54942b7df29b0855dd36b09124baad6ee3)))
(b 180
(b 169
(b 96
(k 0x1ae54946751ae59a4483b7cd50df4db0ccd)
(b 126
(k 0xb722cbf2eca724cb313a5d9225792a3f9661b2a72ed26b5)
(b 136
(k 0x28cee4aa2cb52cc5330ca91226b98e54891599a6569462bcb35a832b7d869b)
(b 66
(k 0x166b518243a6688a6c499162d52a439526b899b7cad2bcc31fcb364c6fc45374f06fa2ece66926126df364c1599520af1396e370d56f98e53b053763)
(k 0x2fc9b06ba2d7e4499a5a90e4a870afc335c6b72bcb330c872d4ad4dd3c930935997e568fe4382f84c770fd37304874d9133b)))))
(b 163
(k 0x4dc0d312ad0b1334d92a1ae91255f6558e526cab85abc1b2534a95611745364a924d7e3ca1e47b7c44d7e6b91e60a426f81c6426f95ac111387a9c31e428dadd3614e90a6c8f42cad24d56c3)
(b 159
(k 0x1beb1ca52d4e4e34450b0d983a061bf0740d2942d5e87855c5cdf2d50f69bfca705b96729669b257814d5249d8cd123dbe0534aacc4aabca734cb726d0f3456afb)
(k 0x60abcbb32cb108d995668791662a7a81a1aa711258d36568ee59adc5b9f69096a89922859a610f61966c144455860d8d1149d3656addc6f9))))
(b 184
(b 165
(b 216
(b 109
(k 0x10b2442fe567a9b26a9bf131bf0d19a61a1a48bed27)
(k 0xbb7ad242cd3e61bec489365c8de548fe569260761fa7cbf26cb939cfc177217d97e5195661cb41c2b32ad824883d57e8b2455e5cc2c10eab609ca2452ac7))
(k 0x3e4ef494f52b254b31f227ca7254aba08a7668a73e52b85cecdf2e72710b4593a0e68b579665586b4b4ab2e4af42d3e0c37da2c9f24d4ec5))
(b 169
(b 216
(k 0x2b48b31414d16bf2cc316b6449f29aa8a08b5194edf5fcc422d6e59b5c2ddbe4a9ae59a067ca6c18dca3993e4594e8198ab9)
(k 0x17edf2548b47cc72cc26ceecb9ae37c535c89b8fcec26c8b5f95e5693e5b95259b44cd053a2c77989f292853a2e1e116df5c8a74363ec5))
(b 171
(k 0x34d4520690acd3942c2ce9e3b98a55866a7e1ee3042a05366987da549f5d98e5f97268a1613f4f4eccd0fbadc0d272e4d342d66e1)
(k 0x8d9374f06fa9caf4593ec506fabcb34a50a15f13859a287859a7d0d334df053cf57e5baee1295fa9caf6293e68a2df6e531ce1))))
(b 165
(b 196
(k 0xab2b4af0ab47a16c109b94d2e37ccd458734782fa2d0ea7)
(b 126
(k 0x4ba5ea32ccbb4fce50fe4792ea72ac9f)
(b 216
(k 0x1fea298e90a52e50eb5593e61b044566eb1aae1f91ea702beae5694d7e4a91e5992e4f9521355fd454530d2139bd45595212e6b14c8f3995b3f)
(k 0x558a6579ac2deb397ace732f42de9f9cd1e27f673355751c3352e45c7cc329d8d37))))
(b 169
(b 192
(k 0x2ccd7636fa5c9f3447704ad3d468b2f428d665d9865ea3c2cd2e0795f8ca35b7c8f0bf6fa2d464a93a5793ec5)
(k 0x35c47a1e6f99a8185191edf27ccd98cbc8c98a8793e669a33f0195be39a2cbd0b32fcbd43dbe972758a4a9ae4fcdc14d97b7d452fe62819f24a859a7c8b2a5af4f))
(b 163
(k 0xab4a93e83c0ca72fc3e5824594e4fb0c1568722d6e4797edf)
(k 0x87966a7166b73049f0972ad6e87a0e4f966f92ae69966859c610edf40c8944d2934c2ad6e578fa4491ee3085b66ea9993a949ae4facdfe20eaf3654f0d79faae99ca5f6e5)))))))),
(b 127
(b 117
(b 90
(b 103
(k 0x710ab3f9de991272f8ca2e8ce7b0be3388e6325a2a8cab3905779ee6f)
(b 83
(k 0xaa9565511c712542f88e3da6c63)
(k 0x3fa643bdf26b8da55a2a489364b86b4a84ca54451fef944cef08c84205564a8d21def925cdd535328983fa6481284639a8944a936d509111d0a779ba3894209131c14fd6b932af)))
(b 102
(k 0xfd30c08f111e6e2979224e9de6a9fe7b3dc7ea22208c60a819bf4da42e5e818711e6327f9d417d22368f60a7153e4511ec9517c333f90a99)
(k 0x638280a60547e0a7b1e46b5587a4896a7b8e69711c5f1d27e8a67b8d65046753d0b2ad331418faa6a39b2aba7f054bcc68f)))
(b 111
(b 90
(b 101
(k 0xaa91475204b48ce4093a9a8ba2d3412abe4444ce3c8fe27a54db)
(b 125
(k 0x3aa3c9b274671c455144218a68713a4790e339ec19d423c830c1515144473dd3a63)
(k 0x61508da047889ec870a4632bd224abbc8107f308da3395e4b8485fad7489024aa1e6904b98d5e778fe2a8e250a82790489160a909854d622db)))
(b 162
(k 0x531c48f4cd2e179223b98c18c768f917154ee2785e33aa43ca1621a427c8aa4e9b2408534c9fe9b)
(b 171
(k 0xa31c48a92296bbd293c421e2278a0ac32044d8fe164533d8c2444ee3391e99)
(b 99
(k 0x1ec872f499414973dcb52a48f19c444c33d87721c671fd3253)
(k 0x25c8f21c25cf65491f051fa990ff88a5a217053fc993dd299ea2a789348aa1e9ea162370f484997e9118389b8ee889526310c331fc046973b876239ee0a71)))))
(b 105
(b 90
(k 0x2f4ce659362b067548de7f17a658f22291e364f54450a630368d62a7a996485053d50b6b9173dcfd7c9c49a9b24d50f3f6227a8fd4c5553bd0f0997b8baf932e4255)
(k 0x331c419dfa4b90a378ee19d1e48af414ce2b529c7f0f13b8ce48aa41f311199ee10f11299d22f87754a6c8ba227c8822d4da3e51532e327aa5e2672d5051709d3b8feb582847ba4f9465e263))
(b 99
(k 0x672c4b52222faa49d20c9b055418ce519e2589fa05577a0c9b1fd6a9906b2d50e4d8ea0d68726d464eb0c1dd521d4731fc4721d364787ea6cbd2a4a60a73310f8893aa9a42fd45cf6a7)
(k 0x1333190674a9eaf07131888be532132f91d485275523e499184811e54628c651d53d43c87a0e7e9aa4c9c54e9b)))))
(b 111
(b 162
(b 74
(k 0x7742c3fe368594151d574ce0b1f4854f52c7c86b9de0a909ee0bb969b67778cfc41e2a90843b25fe8b9ee9988327cb336cc345d0b484bb4cc3f92e1185e3bb5e0b37)
(b 110
(k 0x35e3f054552153c96a166da433f3fc20e0a859ae4f9364b8ae0aa7725ca737)
(b 90
(k 0x14b57d4f45c7fa5a85a2b371058b883c2d2d215572ec41592ff484f99b8f942e7f83096a750b82a425da1e8184bcdc8532d0b2edff5310b3fe6e9fcec4ddfe9f986f7)
(k 0xf13fc8591242aa63fa2e9f9223306c4560e1927930cd7859ee7c84dcda3cb25fe6da429b))))
(b 204
(b 90
(b 181
(k 0x7983b24dd454d504f3c922158fe1e8c2cb)
(k 0x2a2bb4455d25d334fd2709d78895275f287c84415225990a43cf95d9872d0306573cb24bb32cc382c549692a88b740b34eb265a21cc91a4992ccdf36d2e6e8348c62ab24dd2ed0aff))
(b 86
(b 178
(k 0x21c0e2a7275aa6592a5d8951e50b2edae618ec154e2318465491c25d66439f216697214bb29d2a53)
(k 0xa8d3d153bcff264574bd0b1216a88685ac6098461ac9b44c3d254230e24713c773064d8d63ba1c6609ad8e16bda438351ca6fd))
(b 74
(k 0xbe228743cef42c43bc50725cff4bc1c52e3f9f21839e9f22f4396705)
(k 0x42912569463b902509325309e3faa44327c9705721dee12afd10d4f2cc790fcf91dc66098a742cb335515374d93e4a69b027e163f90afd02b88a1c3e68ead19856a549113cf15e92e6b))))
(b 148
(k 0x83d1d1f4bc51e3e96a4e8b9ecf922a0ee9b49cf923d173fe820833bcfd2723e5af753c14c87a796a7b8334d93e4fda51dd774cc7f9f34f47d2f41a4e4fd473bd0549d334ed2f47cf711)
(b 190
(k 0x3f9366b15c871dcf92b505053d0efd0ee8fabea7d451d15f8fc14664b9ecb503e69e6b88af48f1668194f7ca5e2ef1f11d3f5cd5f0bc77829e263)
(b 183
(k 0x25b3f45d0b3f5274bc4feeeb9aae0f74136e8e12a3318c969b65da0ea67cc14ab84154e7b18e8e9da5e534a149cdb21cf93f6ef11)
(b 197
(k 0x35e2f2112d659214b4876a92d2c52142cdb6b9f3053dd15374829be9097352d3b55d5f584df3b896c0cef42e9f11)
(k 0x419b5923a9b6ff4e4c3184792ecdd1216b9fe5d9ba20c14d2aa0e5a8ac147ebfc37e7e7ea0a8a9ff214a9b643d4cf9)))))))
(b 99
(b 151
(k 0x5993f331d5411cd1b0835da6edf29d2522e4d8ea7893e4dc1326f171d5113c527398ce0e6b35a87a93ccb2bc4b5be90a2e949257aa223fd214b5179bacd06f7)
(b 143
(k 0x3d4aa83274bd32cb528c1ed3a4da7e278e63c96ab31c42d62287a6e166492265a24b5138ac49287bc950f909e20ef82d7e5a1e5eaa7)
(b 131
(k 0x14ef1909b43d43c7897715215390835d936232829746d539e32d082aa4660996a25a7f3bd1525d069d0fe5d8f64e9524d8a9a6cef1e56aff)
(b 147
(b 121
(k 0xad7eaa68b9ac8f1834f9cc1051e954234f9ec9692d155ea87a2e12d7ec16a63bd7a9d8f683)
(b 115
(k 0x339ac14d96bf60a789ecb51f690a8294a067c8da8a87ed44b55061e71)
(k 0x27e9af545475284bd13a3d90a36a3a3d54145c1ed227a94277bf65ab32d40ab4d4e5ea8e91e38a42214b54e9deaf28c19d211ed22c3)))
(k 0x1152ecf94e52101cdeebb90a2af13fc11582c1cf635a3a5484719ca337dfe3a90616253c141560a8793a83a4af50999bbfc4191e3d93233c55e2c9)))))
(b 129
(b 115
(k 0x8727c970734492ea92148f09f5994e43d15474e24b9e27b0e2548ce5091937d1e23259c14f11ad3e63)
(b 131
(k 0x2166f0b2bc83224a91e4a145425b05549e28a8f69d0d20fe4eba552379024291e358f651835ba43189698d0f13caa3584639a0d1928d3ebb20a8b9fa3884398c553a4a91cd3e0f30546d0f21de2a7)
(b 147
(b 103
(k 0x1667b4fc612151b25c266b345e0a7d9e2632f41b31743c878292e57859cb461214bd25dea83)
(k 0xf2b325a136fd284fb369e26aa1f0b2a4af050a14ba8792e5490f519aa78bd40173aa0c731ad3e47821e833a9547f5085e99d46bb))
(b 143
(k 0x3da147f1ac634f952bb1b4871c49b01acfebb4f936b3041acdee3ca364290e7aa7438a6a92a2a0e31521c9b494ea47a9c1c5ee5e8ff35952a3)
(k 0x106879d25545c9726cbd1373b8e64797a4d8d610adf1249d0df3b93635cddfea3)))))
(b 117
(b 151
(k 0x19427c83a7b64792bd1b1ea42cdc27ef54e892bd5114dd17428f251bdcb1)
(b 143
(k 0x26e5f3d8e6418d69f28c992749b0b13d95a5a8e63597b1b23c0e69b0ec4f1fd3e338a63597a5696a1772d1cc9113cb542d06d9)
(b 147
(b 103
(k 0x9726cbd20c8511e6c95e5e8f67e9372d2d4508aa4d8f64b96a20d7af5)
(k 0x85414a32ecb104298dd257c753d1e441e2a42c853d4a19e946142bb20a5695e8528cb196974486a28a97a48842e6e793667a106bb23d371ac911ed5346d073f65a6d))
(k 0x22ee928cff08f749feb1))))
(b 105
(b 131
(k 0xf94545d29d2142c416662ed068b9fa3a4830f6170f13a0912ea1663828d67e85da14612450b41cb4107375da2a8793a21ea79085d93ae946e5af1)
(b 147
(k 0x31c6ce905d4280bf3d99bd52d4eabc7c9d213ee93c48f31ac417d5a3f876478862984b53f3d09f9fa161e29f96a2ee93197a21f110697493a1df0b2ecb4fd016c3d0a3f93a5ebd506bb)
(k 0x968d65e96a438e287ac4c329caf)))
(k 0x13f2c5d239a7ca32f429e9fba533318d6399fa5eabc449be019c3d0aad28d867f902489f24e9b610a4ea8c3fdb2549d2912047ea1e74887cdce977a06a7659329b)))))))⟩,
⟨(b 74
(b 164
(b 96
(b 111
(k 0x10b484af124bb30c951d447d2159a368aa26c7)
(k 0x1a7194aac44aa9cc311323e8dbed2949dae44abc41d0b5792d47d537a84ac7f2e92a918d91f244fb464f56c884bd4e749c49cbe8cc2dc224e8fc2cc34558eb3))
(b 111
(k 0x94a2284b84c71279b9fe8da2a79a42e730c849a6579ce61c4c7298254a1226f2719c7f27c42652639ed670b)
(b 117
(k 0x7b4e92285a0c19d2a19d2285a4e10a29a0d12a929c42d1147e9e2631b0e185a0ebbc7cf535cf69f10b7982b9c29bc2e4e839f68482b90c9f0dcf69b)
(k 0x29ca9047df68497d4e4187da9caf54afcb527429dea5495e6985da7ca72a4af7da541f8a6549193ed134257749ce52542fcbe38a124a9ed4e1cecb4244594ca92555e9b))))
(b 168
(b 124
(b 96
(k 0x2ace740c8137cf52cc54e5eaf)
(k 0xb310e5988760ce754d374f042b0c0250e3a9be2f9090dcf2a72753658887a16c362cdf55827cf29b274ab20d667b2bc2ad0e232a738cdf2fc41cf2b32d536589165495ed1))
(b 179
(b 126
(k 0x2748115e5991e9515e8b0b35ca1e5591e9f08bafb268491ea7)
(b 136
(k 0x6f9669b22c34d4e579be08e9b35d1f59a54b7)
(k 0x4aaa4871dc8b0d3589721be955588926cab53853aa44b68a9509542ae5667b048e0ceb3384890e952cc4596653ae6ae0b348a54eb2324a966a742ede8f)))
(b 169
(k 0x12ac727d312dc9d30cbf09563966e735509136599224e95e548b76b96a0b5b7a5ab32dca74a89b22c673157efb)
(b 184
(k 0x4b4a925422c9fb5b0616b68abe9553d52e71364a89564ca94f9a25349b2e54e21ea714c9520ca926cb945bec2cc275ce7da7cc71dc8326cd1ad84aaacb32e4af31d5317)
(k 0x1e5f6b32d517274315178789b84903479665c87943c87124952e45157e23d728b7da9c2be067894e618952e49f2cc9d26df6b7)))))
(b 184
(b 169
(k 0x2a4b331c530245be9b5b8bb54a1627f3731c9b47cb95989b2e4952fcdf5dd032054e7b13e538a64a845bed352df062ccbf2549b225534f0e52cd3e53a0640916c5)
(b 161
(k 0x2bc4292a4f922b32ec2c52aa69664d8a753d1f2bd16fb31c54956106ab2ccc5344b14648b4f82ccbb4fd34af31c8b03391d0a4d8eea94a84dc64b33149521c66a2d4f03)
(k 0xaf34cb340c57a0f0b0534f6b74d82ce9b0343c6d4f94e1730f3348935c8326cd145858b7cd32cc2558aaf34440c92334b945a9dcafb)))
(b 169
(k 0x8b548a61e2c14d93a4ad3c0f9665493a5d82ff0661a6c8b5dc952cd4e7b14e4391661966c50954293a609862ecc317d4e6a9168f)
(b 159
(k 0x34d4545ceb44d034a4152836c90e3ca2e40a1e699735796afb)
(k 0x41d7326d4b022df68bc65375393a549564a95e24e9b2bd0f2560eeb3fcc10ab26c9d23d822549b30c9d5b9a641cd9254e14a49491647a2698a37192264a9be5590e62cdd4ef1))))))
(b 90
(b 164
(b 113
(b 182
(k 0x206165fcc4e510b5fa4e89254305097ab5c13e162da263f87e2b8a6ab)
(k 0x117095dd6b02d662ff8984c683272261753072c9e1683a267a9f684893c1d0b10313444a6a91218fa4a8e9ea88854982f347e16217794453f3ac3f58e133b))
(b 169
(b 117
(k 0x8558c4f43442de68f87e9fdbcb5135436329090b2d63e814242c7294d6124fd638fb843046779a3e7d828ec69dcfc4f2b6132d)
(k 0x2d495494d31099699a52a6213f84a94b56b91ebb30c5195a989824e9f63eca9129b1c252547d32bf))
(b 155
(k 0x7f9a71341ce742d1923283a5a92a3a8883da6c9113c5927e16b3)
(b 148
(k 0x216d386a5273a22ab2ec952fca93ec4095a5591e519529893e489f6b3)
(k 0x2fd776342c42a1640acc73a16ab3ac216bfac842dbd3f598e742d5737212166817da1a8395623e88accf33edce41ce5464bb3eda695)))))
(b 184
(b 169
(b 127
(k 0x5fb94c32ecc10b71ed36579224a94ab31665f92a72a1ea9)
(k 0x4746d0b356adcc31dc9f19cc5051b8e3a899352bcbb30cbf28eb235e062ec4dcf69dacdc33f0af7d90289946489c261836ab48559a1e6a9af0b))
(b 168
(k 0x2dc7392a7da0687dd41833b5790e87a6e629232d0ab3d93f0b059b052a5bb448b0b75995257976c7)
(b 161
(k 0x2bc22e853466eb3204e14c4d52ec2bd2a5994a68becc70ab4f99610b4d59a16529162269f22c952444f579a2254b32bc8b2958f03)
(k 0x4a4df2cd0b226a4a2e44d1785a52af43c7096e6ba526ca1e15adf2dc2969e86952af72becc7))))
(b 168
(b 124
(k 0x7931cb530cbb083bd5365a98e339a2b723c1af0743d1740c174a91eaf04f4f95e21686d4d1e3398e449a24d84ea54791844f3dacc3fdbe86a1663a1e5789dc3dce15edf40d2942c7939e0eab)
(b 169
(k 0x2dc58e6e4786ba14bb4f84b434a945d5cb508b548ee6742418e955496e5796a7d98a4f9164f)
(k 0xbb035d66a9279a67d8af2753e61847abd17071dc0af2dab90e63883d6d1915cfb2cc9e68907435093466eb7)))
(b 161
k0
(b 182
(b 169
(k 0x35c5647a7c4f9f967873653108f53dcab3a6287b048b013f3b735495a2991e62a9e45c245ba9e5f8a64a98259884a2d8b37)
(k 0x207070bb9b8465b2bb4dce32658269bc4c743cff37c1bf07459f6eb035d170357894c250b2166fcdd0f7f845abcc14a4774c50f45df6e5))
(b 169
(k 0x4fb9aa57722c1fefe1fa7e979371c2c1a7aee056a904f59936c1294f662e0c978ad58e52bba6a6291647816653b1b054b22c4f315f76b0a93f894acd130a989d2c9e2549b264af44d833b)
(k 0xe1464eb0dfc19d7370d39b9d67d9c70704aadcc33ece344d0312a55aecc7789c257b053b057ced373ae2e254af485293ae0e1b2a5accbf2dc23d8227a528babdf6e5)))))))
(b 164
(b 102
(b 180
(k 0x61adcb32bca90b77a9667b23d6b15e6992a708d72cdeb3b)
(k 0x10b17cf30f39d9fe89d3cfb3942bcbf204ab30e167f9a689cf434e0e7f9f69515273840c44e7539165696a7d93b619a719222618639567b11f2730e167d96ab3))
(k 0x166ab3d409eb32bc334ad37334fe338ab424eeb523c4c94e728fa5791e14ebb3ecd32bd2a8b079afc957a9ce6591e5588f5788ca246723d092ad76216671ec4f254b529d66a9))
(b 184
(b 169
(k 0x37d3626d66a7a14d328caf2ec8b022dbea92b57e0f6c1599a70b31437cb3254f60eabf4d99a4598aa70f64ec7b335363397217e7726cb325552c7)
(b 168
(k 0x3ee1a3da2cab14e34c7731c8b4aaa42dd0a638651ed173eca9539169b)
(k 0x1bea72bca92cc1bf079ba2e87a522cda257857c4d2943e16264b12bcad34c2fcf666a9cb37d98ee538403b9ee0695335522acff26eb33ecaf4d98a12ab12b4a32bc9b2a516e7)))
(b 168
(b 124
(k 0x37c6f95e53912a90f683aacb50b13d94e224df3d4a75495e5da542ed2a45a3c1e54e619ea118995ad3b2a4ca1beab0879ba527a92aa73d9074b4b529d3731d6e9b)
(k 0x29c9e95549ecb7053ad52a5f8f65b9567721c8f06fadd2a7a91e5c813ece7b4350923d4e1a657c1cf5549368b))
(b 224
k0
(b 182
(k 0xa3b94f141ce321c0ad729e2559c64f3d8fe75cdc8f0df3ae0e5b95e7f9f640cdf4dcb731cd3729c614ec52a5ea8b)
(b 124
(k 0x2529b7d962549465791e55a26e5063a26328184c9aadf4a91e6b9761139b9eca942d2d40cbb55bc49d9163d91e252b73ecb341ce144c949c33b4d952f5)
(k 0x5592ab52a4396d68b9e28b22e75916b5a52709c63856b51d137a8ab26cf50a96f9a68ba55e337))))))))),
(b 110
(b 99
(b 202
(k 0xa64195c2149f1b9ec4b08e1b83e4f85663023a1466670e131f069b86ea0c236694a4f0b1429365385cc9e33c0c33c3d196396a77)
(b 216
(k 0x306398c6470429ec8e5ca32372d4ad04291cc61d8a667)
(b 195
(k 0x14d404f545543122afaa23d8eebba5ec1a2a8f94b3f)
(b 153
(k 0x1f27faac7143d153752d57c679231d)
(b 209
(k 0x63bfc9d1c4f543c589c26e9969b992538b520c7b19d3543d8f0707b1cd9a0ee2b418a69b)
(k 0x11c671dc19c71b492293c1caf27ea59eac1aae3750f474f597a8625b033d6be0ab80b3ce143cff3d4dd13b7c9fe8a89e9aa1e528ce2d3494d50f83b1ef2cd))))))
(b 129
(k 0x3fc7fa0e57a5a85cdcb94a44953a65c042e6bb659be2256251c3cf5)
(b 104
(b 120
(k 0xce852449d08c679aa3e93a632cc2cdaa5d93a73)
(b 50
(k 0x9b9fe85a52819f283aaca121e559fe589baaf2440b33f5599a4d922e13d457c6e0acee7a9065789e57caf1c4e6a5)
(k 0x17755d4a730851c25796683244231595a0f8cd2cce737055a0cb3c181c50b831cc836688520d4a4f)))
(b 109
(k 0xd527b34e2a78fa4d9be73071489424d9be7f0715c89159936385be879ec8194287a4a5a9be77)
(k 0x59b74f93541ed4220f69384f9598cac70895d93a5080bb31419f2a1639dc7c880a44ff43c792ec9d10780a1e8542d560ef01589ea1f50f2e4651064292283acc09ba4cd5fe2949142e0eab3bd8edb)))))
(b 131
(b 104
(b 82
(k 0xaf32465464a71ec7726c913e49ba9e418ee5aa54574764da3e8da9e6c906b30ef57a1e194ef2550f5d93aa5)
(b 90
(k 0x19e9d13aaf1548942ca128ca52cc2be7b3f4a551c2aa14af1586b9655f295472149ebb)
(b 74
(b 236
(k 0x24acf4a95641129239b4a14bd0507715a5e828ff37)
(k 0x1661f1de4b5666d26f053e54f043d06aea5a9e2531946ebe2ed052d68e2af375cc372d47f978ec8aa4aa39de859f681abe09181e0e323365e87a0b3f))
(k 0x1fc38a7e25ecf2ecb14670646ebea7846a39ed3b3dcb5))))
(b 108
(k 0x489bc16482866978daab1d54e409ec5712266892aecef4aa1e3b9cc83)
(b 102
(k 0xb53254f3e5192cc53caf15d229990a7e83d9223314c631e410ecf2448e3bb1d5651831a44731dc214c64ea76571fc875aa5413466298e63186f598f6cd87e91e5e13ab54b632a7)
(k 0x31aac156873146f1ccb3539065184bc0e4705c731fc2314c3f48e53c1234f57a8e473e4c731a0d1f1229d9ee41841a4457464c6774aad4a13247b))))
(b 117
(b 86
(b 127
(k 0x10d19a79fa97a6c99414730474a94e4882790c639f8ce39ae483)
(b 120
(k 0x27cc6bb0955ea441fa95334892449e4fac41bab14a8fa6a94a4d9cc1fa5719c4714d2a850ae915ba9289f415aa7e9eaa7)
(b 155
(k 0x10a9b29446c5641a5e96a0a13a3b1c49b39a7c13b371d8fe2782e2385590c7352936a7)
(k 0x39a7ca704f93dae6eca53f1624f93a6489f295aa539ba83c6c6494e9f9ba929fe8da5eabc04275aef511f8d97a4da7e11d0a08e9b3994e95))))
(b 108
(k 0x1ac7f9aa429ea6e9c2833dcbd29c3749e639ea6d9324189d38441aec992c53e73)
(b 104
(b 74
(k 0x732ed2f29d4704eae4e6369063c8e20ceb93e8279f47f1e5576911bafa8ea790697896a745ca36d529cb1bbbf41ae6e8f93603e7113c2b2ec2e338c1a5ea387ce12ec8d99c8e91)
(k 0x3f8266b07f7ea763353b279ee4ea0c9b19c669067b86eaec9d19c38b344e9023eae6d24d93702b9d896b93342326d2273))
(b 102
(k 0x29e2ad332d4a6098b539842cdc7331c474186d8ae8348cec053b4a0d2a648f93fcc77e92253bdc538f24896a3984191d0a63)
(b 90
(k 0x2bcab5aa6e8093227b6ca32b44ca6e569aac90471be5a5e82b1fc6314c4704c27428072f49e338ae3998e0c71f0ab3191cfd13d6a95)
(k 0x11d0a6488fa6e5aa54c94fdee219ac244a7254475a84314c7329cfd0d730d2a4e8ca57d4f4bdfa635c8951ac533f49907ea745642a32338a64cae57a7f))))))
(b 173
(b 99
(b 118
(k 0x29a5dc3d1d37cc305ea9a7143d624eb5c2c5229094253b54ff)
(b 109
(k 0x87b54dd)
(b 208
(k 0xbb87b84d33251d30c1953e61922d737c1ed625694ad51032c69a57a3a8a9ae69a42dd)
(k 0x21f3337cc31ba6a992a09867311d43cd341d6290842b3daa7fd442ed3e4895e7e8f6294e65c986629361ba58a5e9f2bcd726cc65dd474cd7b1b))))
(b 115
(k 0x52c3daa6ea9cad3249d264910af9ecb91dc665a8654643b1b4c6528a52e4c9414f91f46d264e69f)
(k 0xfae1454a1325071156496a57b5cff3e41f242a7d766796a10a3faed421430f5542961e6fb854ed5067a953e6a8cf205f2509a66b87eb5d929d)))
(b 187
(b 108
(k 0x2c4bb27c4f20cf536c33d564f9066da142c5a66a9be6d9cc3bd566db1c97a0639972839ea628de439ee4d97aa7)
(b 86
(k 0x16153d56c92e4db2c413a42a6c5755815d0aab1cd729530696b26aba9e4dce13d67e5c84a972b12ece69f0b98c9925098a4a8c553d56405bea7)
(b 75
(k 0x3fd465c96242b2481284db26c3347f5ca0e37c834b53f2f55a0f2308c6428aeab4da542c65a41a7e629764d8c6186632ac9b2e50a0855cac4c341c9b39a7c53d364fa566f98a5697aa7)
(b 196
(k 0x1aca3a6e66a9e871775ea0c9b)
(b 229
(b 82
(k 0x16a9926c9d1765c8e29f0b1669865ca9e6f93695)
(k 0x85969fe95264b926ca129cdd0a7699aeab0874a9064d94ec709b648ad26c26d9eb530d2a5704a9dcc508cc6218de3f95a0c6ab4d9925e84aaecab33cc9419729d))
(k 0x734adeca727d4717a3b8e64193f83))))))
(b 103
(b 208
(b 86
(k 0xab63a9537405253243864a87bd4ef0a54a87705ca52153ef9)
(b 108
(k 0x2568ebb4f9cc4fa0d33)
(k 0x8c93611ad4bd2b5331ae7c8465a98a7ba7c3852a6399e619928307caad360460b88e3b896b91fcc54f95a2b5065ea66651ee8e9ea8c859602959285591cb928e4f972219067726df291)))
(b 201
(k 0x2e656631cc9b1ec27ce64d98e36d6a7097a539c40c6651ed3ec506baae5a578c9354d7428e65a85ab6d8e70a0c2f5fa102fd27cf639906a5)
(b 90
(k 0x12abb35caf43cc333c255aa6d99e6195f2d3d4e10af6b9b6b50d73bdb66193238a325094ac7)
(b 82
(k 0x1952a9f31471224bd08519ed2628e20e27748a4eb926c2c5225398ea5)
(b 74
(k 0x1473f58357c9116a1b63d225566798653942871fc1debb2bcc31052a3e8e244815cdd0f1fa7cc6d568ca7c25e2ba55569b28e1193e30ccaa7a329289593863aad4f1c5193e5fab9)
(k 0x21c122433bad4ad1bc7f294438ae0349dd5638ddc9995c66379ee9b1fa528763396abd01dab48629c23529f26292a29e9b0afb071b29d3e568ec77198ab324952957a7b))))))
(b 201
(k 0xd74c962db0c9589ba5194a6aa7c58a0e5198e4ca32a70ef6a9c26b94264885244a75585ca1d191ecc537c732b439a7c334e6359eea55881fab9979c4990a37ea0c914ad8e81)
(b 171
(k 0x146cf0a56a9464a842a5556bb4b46d93eb1099559627a942c7)
(k 0x18f0342cef2940955d98f4d819dedd095464e69d8a527cf6418c6e13d4156969464cda5764289b639622e48326d22d7083978c6cca767b97a2b4953d936217033dd0520d4b0f)))))))))⟩⟩⟩,
⟨⟨⟨(b 190
(b 86
(b 164
(b 111
(k 0x679e70f27a5056932da6ff29c43d3d659668ac2c2174d9aa1eaeace137412547f4dd9690a2b07)
(k 0x9569a7ca142cad09fc2e1e6ba2a7f9f2216c983ac49b1077d9fe69a426b898bfcd7455133d45251e5293f073ce667c8fb3fe4a09b492c52538616b3))
(b 179
(b 204
(k 0x324a70cb4fa76ab294ad039ac592674a730d564d9af150ab4b88eb192a0feab2c49525d3e52936b3)
(k 0x9557cab23d47274cb47c45d7210fc3a3cfb59d5b97a3e634541271723d6223d5b45556529dc2ad1fa39968a8a1b4b1532cb3acca52e62e3f82cec94aa3e87ac4e10e34e9668aaae5e9f))
(b 169
(k 0x7da9c9d34d252ccff3e443d2a8a8ee7cb1c5d966d7)
(b 149
(k 0x4bd3a8a9e70f44c3c54e559aa4fc0c4eab2f9)
(k 0x1764a9c27893ad33547f26c4b5f661a2692a2a85a06638afcfd312751551de270a6ea70cb789aa6b93a7d8cb454b13c50b35e327f90f0a797c0cd31aafb3fe5a1970b3fcad2c66ec9)))))
(b 206
(b 102
(k 0x5755cdc732753f32c8f57c219867702b81d568aa7e39966528ea32cab35c95355314fcf948bb42451e6a95a9f0c7519ae659561c41033d5593a5196c519cc9511c9117c0ec1)
(b 98
(k 0x27d3f1569f94a6a942a720e1389e50956156d32cdda3b99c13f1f839ea3f8ab1953d7694a8f)
(k 0x1c52eb32249517c471dcc121c7f29c25e550fd3e53ae4578b32be0e58a5e6990737d4e2c4cb4bd3e8f1da4793ea5)))
(b 96
(b 74
(b 97
(k 0x60acca74b4b12acf925481b6c2ee26f53fc6598e559c29e9aeed1366b95635cab4acb19786caaf8b5bd774ae3f07)
(b 185
(k 0xf53b53d5dcdb28e8fc1d2120e539e24f9eb2f)
(b 75
(k 0x58a7cc1156819f2db063cbe1ef53fc485867d9fe99bb40aab14a9ae19f2f29d5707)
(k 0x8fc1cf137ce13fc5cbe53113a50962609da57c3c50962d70ff3e5daa3a5e19f0f40cf983a3ea7aac5c93e41d5e6090f41d4e76841d3ac729ce34fd2142cff2ed573d))))
(k 0x1a6768864b8e2608ed3f9473b5211fcd34bc1941ecca7c6598e43de276a26a7294e64b0e63b8ce4651f19cd93cd4f1075894e5d9eb2f4f8fe2ac5292a55b4c87a9c9b1fdda93))
(b 108
k0
(b 76
(k 0xc125c2ac41c0eb132cbb2587db4d4f304589a65dddc669f097b324b4f9cc7f13a3f92e59897b2476a5e1573d2ce0e7aa2648977774f982630d341c5f284ab4f9b6138b311dda278ee93)
(k 0x244c1358b69f664731fc192734f860a6c6d1cc7f3d46492e2b31d3c93))))))
(b 188
(b 206
(b 179
(b 124
(k 0xe364aa44e95e274e34b50b5592a8329c6b9965598e0866d14ede38c532049f28f0e9b)
(b 104
(k 0x1563b4ccd919c7303d8e72dad9caa2a669c8e585dbc599152a57255859aa4952742c59253987151fcf787)
(k 0x18ea932d310b990a2a484a754d5c56e2a3994a18f0b4555387145616164e9c607bccd6c52b949b5ee4219387254a329cc32c4a556e2b37)))
(k 0xb4c2c196a74f5ca708e54f52f3249b50431d36c12ee2a8c9c70334d21182454e54da326982ae6e4f962e5055a658e619625db0642f9))
(b 216
(k 0x12e85c84a736c9b3cd5f03dc85ca71a0619678b26169f0325e30b454e331ca73f93d42cf131d534d86bbc431d425992e4d986f944d533ee42c1)
(b 86
(b 179
(k 0x27566529569f8a9c6c58ef8709f71d6d21059cdd2e5894e3b936ad8679dc9f216c922ac729c1570bc3e2d5333)
(k 0xc94bd193952d0ee39537859c62153e9b1197d9b7211558aa668c9c6909f628b5f61d57274d94dcfb485ca43ce340c3c65a6393f4cdca70c2f16a7))
k0)))
(b 192
(b 179
(b 206
(b 202
(k 0x41d2c5ec574d906bb8bda425554bb454a7c31c972ad062cd368594ec1)
(k 0x56d8cbd986b3956a5c556f38d41494bda82baa4a1cb415e52531ede534e5274c7b1c84f506ccdd2127cc154819d52b32e4ab26cef2b6de8aa562a4b325c569da4fa6c8fbd863d24ef456970b))
(b 226
(k 0x2553e671cc60a0cb926c25cee4184b98377156ed29a5e16685992ed304df4bccea90ad978ee19c972acad76899cbced63d474553e7b)
(k 0x57c1f75131d2dafccc09392cb50ba58b3aa48f99e2c12b54a8a56dbe16ab8c10c14792e4f94e63063638ee9b9824193e26ab33387ea92b66777)))
(b 175
(b 102
(k 0x10a4baad0b27cf50b34ccea4186cdad3354d566f8f65693ee506d5995e9993a699464193e6484eb4cb3324cb0dd563255aed10a4c99647946c1)
(k 0x2cd0672d3c1969f31c3058e65aad0b768df2ad2d3047b42d92ef13e2c74725c59559767a89704d6d3474b89ab7d0aab4cdca1569d2e4a91624e95251a5d92d3))
(b 181
(b 165
(k 0x32c13f54a6d156396657bb4d715651aa670996878ab2a4a325c9b2649163b04c9)
(k 0x1caed35cb3065aacb376b4cf5055bb54b8789f23cab65854cecf53edcaa708564860c3ce521e55966214e1515217283acce2aed639f60a7549564895eed0855095648912c16595a9b))
(k 0x31c8f38d1544d7758c4ce2a9289a9af33495ca6189db049f395774bd4b4961e69bd4ef0d77a8ce71aeea7ac635d6390833b25191ae47b05771366b96261bb62afb))))
(b 168
(b 202
(b 179
(k 0x28f2131abe8f12a8a9966199d4550b57d562bea9455627b031e1f4d3049b59d3190a173b)
(k 0x6d86352c9f29dea6489b60c3c26e9e97a5a639594bd6353d4f1506db1d4d45552599da14f19325967d8630a76598e489469b20d830b))
(b 124
k0
(b 200
(k 0x43d8e0a79dd2c7b27c27d664e9e26b98f6383c85871258398e89bd433aa66746753e963da6e27ac60c983ac4ab35c8f1075896696956672ed3f15)
(k 0x32d3d52cd3024d866713f0b516ee5393a9dac64ba5b0726e3ec2aeaf0744ddab7a9721))))
(b 175
(k 0x1663fd3d3b58d3d0cf55a8299a4b07282325155593e9297665bbc11f215594ad3)
(k 0x40d0f465131f6b1a7e87a764ec99d8c4ed5699b1cc383c84163313ee424ecfb53a960da81a62ab77823d8693294ad25ca927d634ce0f15)))))),
(b 90
(b 184
k0
(b 218
(b 169
(b 117
(b 161
(k 0x1c2d321642a426889e4ba3e4b53ad71373f51f908fec7)
(k 0x35ce12dcdf38c0e4d7264af769c66f88aa55c26389b25d6e64cec34df25b81b5de97344bb2b5ae6391947dc2811be7198ec307c9b5da6f9fa719c26496ea3))
(b 110
(k 0x2edb63857e63cec7c9a65da04c93c45d9a61a65f8febb45842d7ebb3ba8c324bb6b946698484ee8fa849534d8ee7)
(b 103
(b 208
(k 0x38d4315484e1077719c26bbe46bc94bf34c448fe649365f9a71911e649a66397e619aaef)
(k 0x70abcb7354bb34cbf077a3d5e6196e7c8d72b4b72fcbb98842aecbf8acb42b6bb2648f45b1c132a36b9b6739aa779a6970d5318e2385de9b9a6b5))
(b 96
(k 0xed22c99254ef31c63031974c76ba3a469feaf)
(b 89
(k 0x6b936b728cbb2b47c9c22ee5a7f98ebf0bb908bf6a8ee4d98e2b5192ecd34351331df22dcbb6bcfc31d425195a5d9866f8992b57f15)
(k 0x38adcbf34cbb254c735cc90bb34d1670986639366a8da7196e37ce364a8ca1))))))
(b 164
(b 187
(k 0x35cb3324c310b3c93a13f8cc857642b5426cc3558274da9b325665db9c569664296e10aad5f8a5ab5574db6c156e79691a7f8b34e8f2102ab274bf25576d3)
(b 181
(k 0x2055659936a697ee1324db0494da97599765f95ad53c4484c6599aa649766989eacc26cda3caacc92848b2edce7889726425dfe9eabca12cca4aeddecb)
(b 193
(b 208
(k 0xd5384e735cc323c779ce6a9aebb3c424ad534cc39b99a78809cc697a788e9d)
(b 131
(k 0x2bea26113c1ceff579365ba5c2bdce69932779aa4e976b5)
(k 0x1aaf90969148d2dd224eb5d3508fae9361deab2dcc92cc9b30d3b4d05fb548da89560ab5da065a2ed6a0d54bbbcc939cd330c1ddaa6dad53b31)))
(k 0x23c34dce599aa6183bd468f32cd52fd772d17647840afcc939cab2d4d52de6228ce72bcc92dcbf35cbb01864aaf4b893c7d6a5dbbd96136e735473a3269a1a89a748ca4a98a8289b5d66ff))))
(b 174
(b 187
(k 0x5dafc4e95a55946f12dcb3)
(b 181
(k 0x12ed53ccc759a1e81324bf1665d96a5795670850bbcab26dcecb)
(k 0x176b33c435c8fa6a3a989025d97e205967c84dd2eb32d4c74c4cb6a8bb23c4b96a5ba74ad7884aa74f935c35d024aa4a7cac6b30ab2cd0257b2dcf213cce1)))
(b 149
(b 187
(k 0x9b5bbc4bb354df2fcad2a4b313a5492a5694213ad74db9ce1)
(b 157
(k 0x1f2c34d9569d2ecaf0e76b9f270aa44f66e97a96909c2b3)
(b 175
(k 0x77abcb52b4810c777976a92dcd327aa584b98c4f2044cb54e7779c2b3)
(k 0x31e4a6baccbb204a92fc35d5663a1e669c25f9129d12a141a5d345593b316bab692b9c29b4b2547722d372fd3af10d7535ce98c2cf9))))
(b 129
(b 165
(k 0x59b54bb274e304ad34815584eacd465f9aaff1c64354b4752547d197fa7e5d99a08157a5ca9312bb35616cb)
(b 161
(k 0x24a9b1036ba5e51956e334c4d8a5acdae2aca928c559169b659a70b09b4b9666b9463555a549165dc544dd5e5482baaca94d851acca922da6ff)
(k 0x465152ec1528b52e2e4b95a275872128c2a5765595b0b02ed35528a96e6195ae3)))
(k 0x1be909e2e109bbe51a8c83b916f904bc85f33752d36e3))))))
(b 174
(b 196
(k 0x792edbef13b50b36c4db9c5346d3248b8593aadbbc685de1984ebe4c741cf1454b72b84a5aeef3e4f147a1321)
(b 192
(k 0xbb47bbc2cd76579565a81b566ef39cfb4b93656a130b12e6d9c3151ae0af2069a94b5c204abaeb55de8aa0e6f82bd5ad7354cb73c8422db23393604b6baccb74b96af5)
(k 0x35e9b21355394a5de78a3c78b4ec1a726fd2d5b1667aa5a5d9024e996166d52fd073c50909725b2e4234c325aa56976f10b3a4b84f312e5d95a55b7e2b37)))
(b 164
(b 165
(b 181
(k 0x59d7576e132459b541b5565795245840c3576cb)
(k 0x1772b49c57566789c25f9f229aab3c4c32351d3e576658bf354e132ccd0ab709ae7d9975d3e4af4ec841668f6b9c26abd50715e5d9562829db5d073550d32566276af324814348b2a4b32ed96ff))
(b 137
(k 0x5da05c2b3324f109d7a9fe78afc2cdea909fef91158fa122d69dc85157c9b64e9e2ab)
(b 123
(k 0xdb3ecd912b5d9f66abfd3f49ce11526a9f66d95670c849f9b69d9c26abd48f9aa459092a5b63b9930b)
(k 0x7ab5cab3251542c47d2d6da2a6a9865d9924f6167da3439d56599b65b986649e23e5192851f325aa1b47f2b48d32cc32dcaeaac4e8fe46abdaf210c35587f9aee730ce1355665b89742d9307))))
(b 94
(b 110
(k 0x77d34e72bc35cef509a6424ef47c855fa1af532ce30f1b99ea7fa5a235c6578d7738aa40b24789de649ce7c9ae709c707)
(k 0x78c257ea34ac9d41c51ab4428e215d3665add6b08ab45464a942479964e8d7324bf0c965a7e4ebbd5e4b0db5f8af36dde7c96e7985fcbcef2bc519c67795f3f47deb0d))
(b 84
(k 0x17e4aa8c9d32ca136cc909b38d968a8ae56db640a12ab2ec26cdf9da96b7077b9cd338cbb2fdb61debb6489d9aebf36cc939cd32d45d9cec747deaa9)
(b 204
(b 129
(k 0x9dc2d96ad93abba7e54976ef0cb4552e5693a5493b26cad2a5157f976e70ab27936424a94ad5a3f92ef1)
(b 119
(k 0x2b44f5ac26d217c9be7acec7b)
(k 0x59bfcdf384c33bc739765f9be6a827b84c331cd54abd4e30979d8ae1f33b8aa121565691d522ac48676b32ec2d52e56c550913871ced09454385665f873c85568aaa49edb)))
(b 214
(b 64
(k 0x276b34ac3bd5a9f9327dc64cb4549dbcc4a9ae64957091c24aa0e7395618f191ce719e266cac35deb096d8e339d071c6a69ce83bc592a9)
(k 0x3bd290c7599ae2bcb32ed2a5fbd4ad27a12f3b8fa328a95a9586ba849b2649d2ae2611eef93a12db0ad1992eb7))
(k 0x2a64284a5e5ba4f074344859678a5a9fa127d9cec92426fa4a4ba1af5)))))))))
k0)⟩,
⟨(b 129
(b 162
(b 179
(b 206
(b 188
(k 0x3baa4af24c399069f1ecb704fa749123552499365b97c18582428588f6672149b1fc831cd3f4d0734f8fe1fcc14196337)
(k 0x60a923d92666c249f05f498e64d9060a2a927d831f156608e63f8f66694120d3f37))
(k 0x1270b20c47d8b4f98223693558be0be8d21691275526713358a3655a0a85a3e57d474151942d7747d3e10558a7c55a9c9d1fe6e7b212608ab54a5e4383dc7d2f4cd0b4ad3f63))
(b 188
(k 0x17e5e9d8fe418cea7a46a9072a764f538e2698fe33a4c3ee7a33a5e53a7640d3d3ecf69f1f681a1660881b05374752d4649f9d9ee9b)
(b 191
(k 0x97a44ab274a352c52c674fa769796624d525b93a518f68d1fe85946468e63c8d6439063f95e42b4c1a47f489825495e3dd033fd569b)
(k 0x13f24d0b20d1f0b78a9fe55a069b464d30b1499524d94e24848a6c9fa7819d1ac11ee9f4bec6fb))))
(b 170
(b 113
(k 0x8391669a0c19b371c53d4864ea7845d06d329a5ca705653866bfd171c4ab1d52e8885325c754593e9b083a0d578fa0a85a1210709465b219a908ea6326c7322e4e8f)
(b 148
(k 0x20d3ebb92a349e9225b92e4593a4f94660a6cd341c4f52653d2e75a328389ea353eb1036aee4a2166d9693a45a9c14e4a8493e4782b23c5325d3649d314248f1e49d53d06ab)
(k 0x97276a7a7c5342cc122c729e2a7274930eb4d92ea7aac0e29f465624b9064d83323c97435561279eac54f2eca308353d2e47aacd729)))
(b 168
(k 0x439369b85897494bec972a51d2bcc73310d94a6e5995e730f143a528e95f050b1438f2519525d966538b323ca72ed174ee3693)
(b 178
(k 0x53c5c2be328dc1d090a797a3659847a7c9729d0b45d076c95241d1f4251757bec4f56251a0e25c932ecb722ca327e6ef1)
(b 180
(k 0x116af305293ec41dd6d91e28d8f697a7694a2e7da4c8b82be8b0745dd68da52364af41d177d860a6c9122cbb2dc9d28ca946de33308f2bcd97d8af24c9b137498c6ab2a5d723)
(k 0x8ba7a6641bec934dc3fe0e819e229f173ad1940cff26ef12cce613758dcb0740c29eaf94becf154d070d))))))
(b 159
(b 162
(b 109
(k 0x3ae12a791f13226267798bc0c28a9f2fc1c2ae0e5994a7d91f0b)
(k 0x9b8baac812248d265032dca51034d90344d2f3ed665193e25e8f27d5e69a1458c8f838f745d0322536c101ee072f8b9ee7fa1640c812bceb42e0eb1))
(b 170
(b 113
(k 0x4de76a7a7e8ba5c2ac569f19a222835a49f11d039da128b8c69b22ca50c66094a459031cc8322d3727053b368a8496f20e7e558214a74659a4198cc122e4e8f)
(k 0x4c902b70e2b134ca353c9ba2e84a4e0714bd8e42ab09b5a96213fb1c25314354f559195850714e9aa2f13109b191259a4f219b9a679))
(b 218
k0
(b 182
(k 0x10791aaca529c4fa867334c2ae0e6091a5b8fe599a683)
(b 180
(k 0x15f4b22cc126c16ad99d9669318ca29e29ba268b829de29b2adb20c70744d1757a7733043aaca729a9e54a4e5994a4784ed6a9b2948b23d5e20eeb2cdb323)
(k 0x1133ed2340cf92864da66d91564d9f6a1a06af))))))
(b 109
(b 111
(k 0x24c485c2898c72307b9b926f107b60a0e4991f054450d087298c649bcc41d36276931fc8f6cbdc24e7615ac6454f609f3d9363fcdd038391ee9)
(b 117
(k 0x38613233cd1141c2233d2332d2ddb2f71074d8f753d631ed079691ee9)
(k 0x48e4a759f629a9b96a225d13683adce12340a6af7ba0686a1614ccd3a60e267093dd2778a0a7d9c20a72d3cc8d27466ba483bc64a89)))
(b 119
(b 102
(b 170
(k 0x911ad3d0ad2741d2140c5322640a4ea7922d911141a4e48a9e39916334a6af)
(k 0x1132150d177090e6cbe4af20d3341cff087386667c85a94e46429b28dc24f109dccd5e94aa68dbcc42506215371dcc18b93e5589dbad1753c7b214731f6599fe83a3255a060f7177c8f522e9))
(k 0x12f2748aacb33dc35d224488952831a448325d660af7b98c7b9f25aa44813a4a555c1c7c906748fa819121f28135c895283992e9f295660f735a5c813850321ce933c3196a4190e74a45568d))
(b 124
(b 111
(b 179
(k 0x82a45f2871e4f700f68930be60a84a6626e817ba0675a46d90a4ced27419d67fa0aaf226489d63890b5787cc5d1f4dd6330a06e9)
(b 193
(k 0xb1a0ce231bcc45d2982836b86469dbe420e6e9691ef7)
(k 0x82a06eb22e23c99205d2788f226f2d7b90997a227f0e935a824ca0a7b8ff3acf93a503409128d103749ee11775ba51118cf740c7b48874bcd093851140c81bdd029b)))
(k 0x20e0eaf3ccbb117749121d33b4447941d2936522276915a9ee1f28144c793c5469b))
(b 104
(b 179
(k 0xab4453748d1f45c1a640be4af559670511f1e676aba067c8ce889b2f711e0f633c5d6347c8f1cd6652859a06655890a4e88127461224af3ac791fd56e9)
(k 0x1233cc5991a4d95e90bdd05242709263d9a641a0a43be41aef73f96a58a96578a69e271908414e998ac4896991d276a791e908daf73acf13e53719))
(k 0x20daf277b912af3e4a9))))))),
(b 153
(b 117
(b 120
(k 0x48449e0e42c7d1d4dc7f07f42c5c2950b11)
(b 99
(k 0xaaa7a76888e42350c8920e8ba225319c9b04294d06568ce4f89bbfd2eb716a498c6358de23e831ad5a0a71f1ac632252e28b0947c734781cd825f215092b4791bc974453727)
(k 0x24f1d47d37424ad10b111279f94a28ca59b94ea99e42de127d97e51a1a8e82166aff28c79234695063ef50972ae4e4c828cbf93a2e5ba5ca66291e0a68d1e4ad30420f279ba468bbfd112950aaf)))
(b 123
(b 197
(k 0x26c8b25cb10fb249eaaf2aca310993a26888b1909ea990a393a6a8ea127d9ea9081a6273747d1d45dd679)
(b 107
(k 0x1eaff44c25c8b899ea8ea1a792e4af4442bcb93d4a6a7)
(k 0x3cacaac9f68e95411f4babc797da265c96211157bec4457299c4c5d5387dc7d1348d1d45c7d94e7ac4455485333d04cd4e87216264aa3a7d853c4d8d3fd5e69)))
(b 119
(b 99
(k 0x6908ba78e256a4e34ca467206839f62136319d1194a2440e82b29ea929f62c655214734448b19e5299)
(k 0x10629d8d4f224124a54cc9d1131425c9b939028894a62a1ca7092c253662a1a8fbd414e753ac994d86b1d4695589f62962af093a2d323988fc0d1321d2741d4e448ceb9))
(b 109
(k 0x49cc5194892948f2ac8721449e0689a0e1cc8b88ae422e0687a2e8495a41e4a95)
(k 0xb92d49504866ef941d0f949372b49743972089c1dc7291a50a2652aab22c7906d4ba4a5198a4788f22c4f1b50a12745d452aaf)))))
(b 117
(b 188
(k 0x60c0cb9052a14b92bda68193e7398f4f4841fd564193a4dd2e4fb1425d6e25d8e69aa67194ad1242a19727c9c6106c148caf2e60727)
(b 118
(k 0x123454ed034467a4bfd2a778e78ac7d3741ca4a6a909a6719f68ac2411a954fe067784ac54af41d094de429a97327)
(b 111
(k 0x99ca513033bce7505254548fa2a26693ca4af81a2273d248acd420e614a8d65c8f25296e10757a6f274b8d368883c0d8f21)
(b 104
(k 0x27ef540d33484ff41d152e40722b19e767d95e485634fd534787fabd03a78953d5a31f0e6539a273a4311)
(b 90
(b 195
(k 0xe71ac49d1154d3f71abcef0b74267e7fbd4c71638fa6e96a129f9ea889a25b98f21)
(k 0x13677c9c4749b299df3735c11ec18683067f0d939a28ac7c3d62281a4276826ca6c13b5118489b485079b937444f531c630fb42936969a263b063f33))
(k 0x1ce953d4b9))))))
(b 137
(b 111
(b 99
(k 0x10f184b32926424c8718e52a71274da0f392744b91225cad41cb321)
(k 0x18c59216b2892bc26e694450e5790a5c8c3490e243a1e52973390614ca1e42a0e7c8f928c8544844c1d555149945643292a68494a20f37438855c91313d5ee31074398a44c873a90aa7))
(b 118
(k 0xb9538b257b149907729c990fe7614eaf939f231a6c89)
(k 0x1164a98aaf28c8aa1e9ca0e84a26a70254d34938d5e26cb922a4ad248943d4f2519c22d25294c511f49d16955797a8314f538255164194b275793a5e89522c8524ca325c9d20d8a688cf17)))
(b 113
(b 126
(k 0x52a1471a2e8b21c8f0c620727425113bd169b89e3ca0c1133096e9d44456458f2538fe45d3f38c7f2acef418da9f09f718fe4aa42539deb5)
(b 96
(k 0x93bbce3424449c64cccc424c6ab08f9cdae99a7c097af9171f6b98e848116ef38e2683a127f8f2d73064e83)
(b 66
(k 0x8b09539d0322681a6e668b9de719d49704ba6e6e26d094ee6621aef40d0993a228b91f3ad2d4cd3f49d112b69e83136a78445df6138d064aa12ab)
(b 196
(k 0x22f1144cab09b6b916449725284ac5d414188325ca5255570324aa08ea1589755972e314144d068886d0ad568196aef)
(k 0x25cb91113fdae77a54e340c4193e4b9d67fa2243aac2225aa7d2a558fe09ced4449f4da12528b5305111e4e325c9b12eef1c67792a2ae22769825f8ad073b)))))
(b 109
(k 0x262bf40ce7014d36e74e525639c608b26e66c77a9de751155c996514cb3bd0f6295a6891e58a7c4d96eb5052c45ce5f98a5ba12839c6ab)
(b 101
(k 0xc155afc90a4a8fa2a81a22c711313f35aac8910ab940d6ee312a1deab2d5032c4b92944f62b2163b9c2d5365289da124fa6c27d363396a84a54a55b847546834457ef5)
(k 0x196b519634497314b5274ad242ab07cc851355a0620dea895b8e25cb8cbf31cef)))))))⟩⟩,
⟨⟨(b 74
(b 109
(b 96
(b 174
(k 0x18e6aa1e71159a39ab1916b6a95e7098f3d045d669a5da542ed964e821b549d70a42b3)
(k 0x95789aa87b24ab3bcb310f4a96695b6c55a564f5734cd474ad5b87a3eaf9de26277b1ce12e56707045b3596619c26a812b4daca7ec34cc02f4745b358f19))
(b 120
(k 0x7e85eb69d1ec6aacc31e624e92a7305f4590a4a93aa9)
(b 72
(k 0x27a711165484a45b19658f6a105d4593a6092643b241e29d24d7641d524396a951226a92a7e9825a93ab3)
(k 0x156b3304872d4a924c8b152438bc076fd4bc7c196ab4b89e5492a17cdc2a4d5389564a96622c3892a87a5c1563b389124aa1d96cd))))
(b 179
(b 117
(k 0x46c20c8f5593a8dabccb514b13845dd265488f94d7f3352e2beff275214cd1ec72e4a6a4296a6e3ca7a7f89747d37615772155b1ccb54e8909549d32c548f647d6c3be3e7cac29bddd8e95)
(b 111
(k 0x31c2552e9d334224c94bb2c570a641b045cd5f0b899a5e6e17aa4b90954e9f248857d350a98982262db3058e8f)
(k 0x8f33cc72d4cb4ac25d2b64861a328f4a972b130419297659825c877bf55b3347edcd77119a6a552b47abc18e91669125c866abcb96482d6beabadf2b5ccf14bd1719e99abe8bd6d2aa9)))
(b 165
(b 124
(k 0x31cbb2bc9118eb32d4a9a3e3dafe4b86bcb51eab)
(k 0x61ae4b50bb5593a50831d436b51d1613ab92bcb55dc2465a5d9fe63acd2afd1f213aaf2cd2d6b9e26a87e99aaf2ac25aab6b9feb363b6c3c53a7f89d2ed96c9))
(b 137
(k 0xb90ab499161f2b34abf4499565492a59972c9)
(k 0x2aee659b6c5ce1e28a75dce629e96685bf4c11ae87ae695a6e1768f0d5989966ba0435e52b30b7acd2ead98e957e887a63734654d16b7ea3295a3eb34ddb623ec735c4e92eb31539bafe47aad8321)))))
(b 109
(b 200
(b 174
(k 0xc10c13d89d2cd265f4f42f0cb2196645a94b91164f48b354b3218560d82616638b1ce10b37090c092548704d268f)
(k 0x41cf1384cb444659e29ec0c3360e5994a1c6225591e60cc43360e23d826d94a29622152b923cc1296e70f))
(b 46
(k 0x4aa3ec14dc5992a60870acd4d51d330ecc11cc95478ab445372550f529ec0ec9e4b8be47aa4b5)
(b 32
(k 0x5f7ea22278a6930ca448c72949d2e45338829aa52a8b3041195c9c45f459922566e5998288a3e730b63c8be0e22581d16138a61d9827b9528f)
(k 0x4b01d4a39a2cb3304b92d4ad2a42a4172748712d165f0bc05f2a40e8b21a3c3f05ebf81c4e64f5c9564a82e05cc14781ce222f0fcfd5288cd7d370e6c141cadbf4be7b))))
(b 137
(k 0x4b1ec9343c8731cb91037ea1e5ca3250a2c779561522b9b9728fa1e2a4730ecb914c934de2222c9356dfa9fa5412707569524a9165c82fa4c14cce8b25c732e562c9)
(b 165
(b 46
(k 0x54c4f2e4a50ab6d89720c95549ef372d4b5b16ad96b1104a8868f3d95e5c96afd102438f60e159a6e9d32c59a3e4c942578be54b1d062cc35cc7c5aa6833dc531cca356d1ec1)
(b 200
(k 0x294956396664c1c31d16db0c783973111524383da178b54d1eb9b0442dae789aa6588f22cc16396afd)
(b 32
(k 0xc954d063992a839ef3711f4190e49c448f093bb98e5a90e4bbf45d95e5c9526aaa664946659ee8b0532a52a5595347cc75ad473dd06039daf164b54d1ec1)
(k 0x1b73f254c111660c2c7e982b526e279fa2848f2ad82106a92ec8f2bd16c7))))
(b 179
(b 81
(k 0x57a2ca52cc3050647b4e52830d2aaf2b5164b156a09729794a294b14a8a67b059dddfa45a4cad8d74c44dc570f3e4b3bb8ada56559f22baf85cd570f35e5ea9)
(k 0x1828332c732cca514a479825592a26e8323d664b066acdfa9b916934ac2b08f5595a5887a7c972298b35a55b304d730d2a529ec31dae60a6e59a6635cc923d613e59dafa2e5cd312cd614f65ea9))
(b 200
(k 0x26345b9ac2db2d288c3d3d14d3acf1a49ae23ab3b09615a67a0f6c123c932961e1ab0f3c4c92cd3d58662fd)
(k 0x13a8895239a54b34c53721e9896655b6c11958a55ae7c942479b65983daadaa25ca12aca936d41152c2a9a9523d8ec1))))))),
(b 164
(b 117
(b 147
(k 0xe744cd9097a7a36f523289bfc7e8d25fc5425dfa4189e47a7f21)
(b 143
(k 0x29dcf1b3bc5abfd3940c275365f94f150e27c9fe8192a7799253c8419ddea499217ea725c673885e61c2c4f)
(k 0x4f4fec7324a73bc0bb92bd57e779569088faad257f962db28c27b496d9ce81a2685a32255de454f542cad4654e1eabb44cff42d7ee1)))
(b 96
(k 0xfed73848d0cec7354a311b4fe424690a4d82382c5b3fa16ab13f1e867324cf42d1ab122a5885587c43455aa2adc217821cfd274acd91fde2a7)
(b 103
(b 165
(k 0x7ca5b3f47c29f3f5dc85273fc29f3f90a1e89a4eab)
(k 0x11b455133d46d9869b464255aa55a1e43d1970a9c8c9c24c4f53e4833f4ab6d986bf1ae66a1e7888cd762a7c8ab2fcc329ccf326621b6b511c1f2ab23d3e7f21))
(b 89
(b 187
(k 0x15a8d2849b1aaa70e27a9ae50afc39daa7c992619aeab)
(k 0xad2fd76e133c2c6328585587cb19094287a4e7fb5446d7658b5c4658e1cf213bd0342d2d49d1b43daa047a7a7b2146d0f465c20aba7c851b465af3f))
(k 0x192ad33cb52c4db12d5f9ce679c2a7)))))
(b 174
(b 190
(b 161
(k 0x2c46b9563889b695777ca3264a741c2a75d8ce58a3c274a755962a2976cb03fa74ad4d97696827b5c8f3e49790aee13a5f23d4eb3)
(k 0x2ec8123c4d5765691e9e8db0db5facd1933c8f7cb84cb1b61aaf509e976b6b0a32db30cf94e8c9659be1c4a32c4ab30c7f3651ef1))
(b 187
(k 0xbb98eb32fcf3264ab32cd745cf90b16d986a59566497665bc48f)
(b 193
(k 0x12d25414f4598b9d132fd1d43d0336cf535c4aa2e538ca9bbc4df3e432d4e8fa627a871789f21df1f339b23fa3c0b34bcdcc747dde26ed532cd773898c5de21f258a3ee735edf5b)
(k 0x5ec4c54e5f8f1384bf35cf95dd3a5688fb5c56e3e96a3289b84f959bd4cb05f99d318f86729d3d26d4b16f538ab2c4cf2f47c2d17))))
(b 169
(b 117
(b 129
k0
(b 74
(k 0x19d02c73bc9d254cf37cbf234e308f9f89fcf48f4bf0ea599a33a3e14e4f1fc971c66ee1)
(k 0x11f5db84c729cd704729d5a4b816d76ad08e7f264971ac4f37070e1ee6b3a7e539151769890ae124ad738e6e4f)))
(b 110
(k 0x3c5933709ba35c23247720dae7c912bb0ee389068c9167c833906e13c4f935d421e2e74ab1c09f31709de6f916338f142932bf)
(k 0xe130cd531cc92fc454c72556a569fe7c9766b848b851529d3f2857e8111a5198e4a9321c2bb3554e4da3c639f2779ae6488b3e495324d709eb55427c85ab85de649ae775d877a8ca730d7e9d)))
(b 149
(b 165
(k 0xab1e25a86bcdc9555a748f04dd2d8e9292a6b912a918e4e92a5f89eb30ab2ee9a0c6f313d66ff)
(b 167
(b 110
(k 0x1632142c9b2fd1517f270b1908bf2ac718590a4d913370a6cac615a515254c645895aac5f284892549f4b)
(k 0x262a72850f464f928ab99c696a567fa4e8aa42157210c66e4583bafcab5881798d9320d1511c134fc8ba5a7407a13c85623f8ee1215598c77539368f))
(b 161
(k 0x2ac5496655a36d72549d3fcf91563b96a568ff4f66e166c710f3fd0aab2d6969b2c42ce2a87a9c2cc656aa2a98a4a2cd6224ad52c5564485daa49d0ad9b89eab1dc8b2c5af21)
(k 0xff058a367ae313c8b37cbf12d71a62479364e97ef329d21))))
(b 171
k0
(b 129
(b 167
(b 110
(k 0xba3b97c4719c22f0b344974b4425592a668f2631065586bc84bf234a71085faed124f)
(k 0xab121ada96a08ab38d9a4ba5a9d2c59122413f85a857642c91275564656212123aad1942c8b40d170e355cdc9fcb54ecb04e5596214b9390d4e8f))
(b 165
(k 0x55bfd2138d0b274cd43cbf0e35599a5d89baeca72ace38593acb)
(k 0x2ecbf3fc06e27d2d968e986e31162a48b4bc4f1dcab1fe4293a8aa5f37087b8cff46d159e91f4b3f8599c67fcdc774d962066cb4da5593a87b2c18c4f59b554ee7)))
(k 0x205967098eef04d9128798c92a7e774dcb322c9d65861a84cd2cd8e216b3254893351523daae712a478e2629366697e3291238c4a91238b9c13d42bb40d96f1)))))))⟩,
⟨(b 131
(b 100
(b 74
(k 0x4cd3913759a1ea7c2ccf2c52d11e57a3e3ba969996a58a7440e9a9e8af1d4cf559f2638afcdd665a962ff04ad4d294f63e7bb06a78952bc6baccf93dcb19b8bfacf534de0321)
(k 0x26e9393a828f6538aa9988c14f378284dcdd019083da6dfe5309f3c93a57857cdc59955fe83))
(k 0x2366326cb54047729446c18e368592990cdd172d5334f8ee4394a4f041a54c609d538ae7b5299214e3315c1fe9529eee634847b4d821d4e8d976419ecf70af7f92a2557690857d0f055398d1f27))
(b 173
(b 143
(k 0x1c28daed332665dbd470a4a8fc2c80a3e8d94f21)
(k 0x5d50797a0a9ca4a7cac4aea0a166bb7aa963e9629ca16e148429af55687ac2d015349d46d1d5996a13b2f4e5215798646d514850143d3342d62d7))
(b 117
(b 175
(b 204
(k 0x93a0c9f1ac9b041b1d324e93e829fc0ff053daee2b8d67b9325e93620e82aacb131c5331a5c7093e4e92aad)
(k 0x13d41412a83a997a5c8f64f831abcb128ccf3d44a8a6c73852e3855b1f0631aa5797270827a0cdb63d7c324a8bb98e6611b82906952e53b27))
(b 193
(k 0x27d9eab26a162951e5563a9354e93e2cf4b47d1b4a4f549e9a8eb5d254c412b2d80a4e9b93e94b5426d2a5882cbddf28fa6214f4bb5d1f49e9ac7)
(b 169
(k 0x4b4cf5252a0c69f4e94ee112fbb95ab492d4153a8fb5c31a0a2ed0570aa68e9f2c7)
(b 181
(k 0x5d9375590aa9b5caf1747d494b14b54d1ae3e93327d372b4a755b8427b2f3c88f9993353976c7031cbd764da3e9b91b26e66d5)
(b 190
(b 229
(k 0x16296a54a736c4d51d5d93af913d679564e94ee1025562634796a56936d70fe292954bd1931866c7)
(k 0x92d45315748ea9aaecccad25e99a9e8fa6e9395b2d08f5e95a5294e5a93e1c263a3c9f1fcc61f28f2d4a527eeebb))
(k 0x16b1d5754d41cd73553712a8ea0e6bd4447d3a5da8699a4e29abbb85532b53797a2f2d0634cc4b4b857f17274794ac7))))))
(b 201
(b 103
(k 0xab26c3349c4b052aacb131c77218664f9ec1da2e80a3e5c91e46592a3af4589aa9aa0e4d4d541e7a7088dac4e18c98c2b66e63a427a9aa70a4e83)
(k 0x14a969c2b141c37d626abfcf5142419364ca32c711f5890a4f946a38ab4052e538c946c85354db29d21938fe8f))
(b 103
(b 196
(k 0x559025c98c7b464a520c6d26c1c51e5e93641b248ca1ea715e5e87fd7cf63894e5a9364d51b57cd52bf055ed0f31a5521)
(b 190
(k 0x3301db255a1992a5d91e529ec972d42b5124c8da6d94ebd2ce9b972a78a9c054727244cbcf9464ce54d7757d4f4dd2e63)
(k 0x25b4943d25385473e426ec99aa669e9f2a3a1eff03becf4b53c9b80c844b4b597972538fe4babe29c831fc6325caf9b98f05)))
(b 196
(k 0x4abfc672e5213540a6815e8d664899ddd2f57d21464c6b12be8d98e699722ef1b214e157d0b31cc6bb0f15da42a7)
(k 0x18d4257aec432e4bd29c6d95e64a5d470955c992358a64197a48459e3697a8e632f50b4cd5614c4bd831c63682a66a3a324498d6267))))))),
⟨(b 121
(b 147
(b 164
(k 0x6d9fa4e88c74579ee51cb4f512a5794640bfc5752a368ae25b0344d0d3fd02ab3c43d626739b2789c29d)
(b 184
(k 0xa336caf2ac94889a52f724d028ea7c122e79f8ca5aa2a2ad5d598e627ef71ce3a95082abc954f96a6c9ea9d)
(k 0x39d3b053a52f3dc13f45709d215e85cfdee13b3f86bd5270ff309d20754fcb4ff3c60adb)))
(k 0x22ac948e3aa3234db2549d1236f956173116d9da4ebe47da0a93a1a38d3a55bc42d4f936cab3c4e749d0b82855a472144cf50ab81c5454e3e46a869d836a8c8122d4d91c2ddae1))
(b 103
(b 129
(b 111
(k 0x41a7c631ed111dc7f21c254e94fa1e6c8ee3dd114152343cb4415067b9d291a5c48dee82a4e79841a7e1aeb)
(b 120
(k 0x82cfce9204bd3c493a22918c6789e65e92274cb40d45d6a9e2488e2739cc434aa49dee3197a749e6eb)
(k 0xd9284829d28384fc14f3435074452a519ca7aacccb3ac4790d3b511418fe43890b953e618f721d0d0ea388c69f1fc8375abcf1)))
(b 125
(k 0x1113d412a6cc456a559d612a90c44eb5c9d20e7073acf913f829073e622b57ab54e7)
(b 131
(k 0x16a950474a91e20a888c73f4fabca5264a1)
(b 143
(k 0x1ee6cc450525a51ce93dd0d2ad05244f341d2a12b113fc25e32e93853eb33acf5)
(k 0x3d4e518d111ce83a55050b988a0e70a1a20f5d828fb4fd0541dd29f088bdd0d72831aac7f23d2a11eed444445ee833ad054587bc4d074344967f05031cb5ee41c453eaf)))))
(b 97
(b 143
(k 0x11132a7cbd0972049391aac7323ca511d7f91f3b4c941dd220ac96c91d444ff514b50bd88a0e7fcb4734aa16b3)
(b 147
(k 0x12a9f12a25af73ed3e7694a4183b63a9518c17d1a8b39874a54633dd0524674a0b2d479561ef272ad111cd0539d02af15e369ea31847bb4f7415114a8919db2144493434f710b368ba46c153eb3)
(k 0xaf8392a82a427c9d646a7e7db6cf10eb2f546167073ad3f559f6469e2c9)))
(b 118
(k 0x4fb9495414fb3541b257a22ff3dd05105444daf542dae6f9c67087fbb4f7414956aacca11117a8da6d9024a9e676b0c1ee9f57a1e30a2a4a90548c9954d27204e501852b5341bb5fe1ee9f719d6cb)
(b 100
(k 0x2547288abb4e91ee749b243927233cd05649ae1da992543de1e839c67992643b2596ab1da7492a23e4fba4f32550d095419d285956ed7f89f719c221a76b5deab3)
(k 0x324a1254a504ab248d759ca1070d47d233b511414c327dae7089f3ad0541cff3b51110688a8643dee8287b9ac8336c2d96af)))))),
(b 164
(b 148
(k 0x24d66d534cf13943b2c6919e272ba4eb03b77a66468fe83)
(b 162
(k 0x20f213bc839decf3c4c31fe90a4a838aa878ce3fdded327a3391f4fd0fa2831e4a588ab3f3047919e42db)
(b 90
(k 0x3ae3f2923e94d2d0f4ecf70fe338f290d4ce105590cfc4a55f33)
(k 0x1330d399926c72bc793dc7ba8699cf51b294bd0c731a52a99de3fdc23c9aab32424983e9f83fb24d33857a252e131ce5304d5999ef09))))
(b 174
(b 168
(k 0x354eb294db20cb3252999828aa1a7ba36df31cd7)
(b 200
(k 0x916ad152135cc7143415b684a6623699d3d6f19e461066760bac90a865e98233af61aa41e74c11066f99c79a98bd20e8329c9b06adbd666f98e66e5)
(k 0x3dc3bd666fc8d1b13398a4629c9b48483a0cbd03cb560e4d94edf72a0a0c16c9c283a1a82a0c5169e6cc8cbd77c7c57d233dd3329ce1759231fd4b729a709)))
(b 124
(b 162
(k 0x3bd3f4854f364f13cce542483a3682a469fa12d737c4da4284a0e5391f4252341d2b318fedb)
(k 0x63bbcff3c4419d6c5966959c29fa3e4ad6b58d4354d3f77c14d948c14f8b60d2b58e52a59fe11b23415630edd70946c18d3343a1e5e9666fa365798e1c68d3bd06f30af71a1e6c98ef7))
(b 159
(k 0x6f8c2b4a26318f70709fbbe470d11d75a6690a467f9b309)
(b 149
(k 0x6397c150d03fc8d05848c6eb063a5a0a41abe4fa12f30b799d4398a76af833d2c6325e3ea7a46384f14f54b47d059f81debf3f1fd2348612e9)
(k 0xf73a5093647793e74a466fa367589727de66ca1a7bc1c44de6869ee9fa1221287434f73cde20fe8da47093651f435073cdd6c9))))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40500100000000000000000000000000000000, 0x40000000000000000000000000004004000c0000000000000000000000000000000000) :=
(b 186
(b 159
(b 184
worker1.2.1.1.2
(b 174
worker2.2.1.1.2
worker0.1.1.1.1))
(b 161
(b 124
worker3.1.2.1.2
(b 184
worker3.1.2.2.2
(b 174
worker3.2.2.2.1
worker2.1.1.1.1)))
(b 167
(b 124
worker2.2.2.2.1
worker1.1.1.2.1)
(b 165
(b 184
worker0.2.2.1.1
worker0.1.1.1.2)
(b 162
worker0.2.1.1.2
worker3.1.1.1.2)))))
(b 151
(b 170
(b 159
worker3.2.1.2.2
(b 169
worker2.2.2.1.1
worker2.1.1.1.2))
(b 178
worker1.2.1.1.1
(b 194
worker3.1.2.1.1
(b 122
worker0.2.1.2.1
(b 202
worker3.1.2.2.1
(b 210
worker1.2.2.2.1
worker2.1.1.2.1))))))
(b 176
(b 194
(b 165
worker0.2.2.2.2.1
worker2.1.2.1.1)
(b 162
worker3.1.1.1.1
(b 170
worker2.2.1.2.1
(b 178
worker2.2.1.1.1
(b 122
worker2.2.2.1.2
(b 98
(b 218
worker3.2.2.1.2
worker3.1.1.2.2)
worker3.2.1.1.2))))))
(b 136
(b 162
worker1.1.2.1.1
(b 170
worker1.2.1.2.2
(b 178
worker0.1.2.2.1
(b 194
worker1.2.2.1.2
worker0.1.1.2.2))))
(b 126
(b 109
worker2.1.2.2.1
(b 137
worker0.2.2.1.2
(b 123
worker2.2.2.2.2
(b 165
worker3.2.2.2.2.1
(b 179
worker0.2.1.2.2
worker0.1.2.1.2)))))
(b 161
(b 178
(b 196
worker3.2.2.1.1
(b 96
worker0.2.2.2.1
worker2.1.2.1.2))
(b 170
worker2.1.2.2.2
(b 162
worker3.2.1.1.1
(b 174
worker0.1.2.2.2
worker1.1.1.1.1))))
(b 131
(b 165
worker1.1.2.1.2
(b 157
worker3.2.1.2.1
(b 159
worker0.2.1.1.1
worker1.1.1.2.2)))
(b 121
(b 165
worker1.2.1.2.1
(b 137
worker1.2.2.2.2.1
(b 123
worker2.2.1.2.2
worker0.1.2.1.1)))
(b 171
(b 96
worker0.2.2.2.2.2
(b 86
worker1.2.2.1.1
(b 111
worker1.1.2.2.1
worker1.1.2.2.2)))
(b 111
(b 196
worker1.1.1.1.2
(b 181
(b 96
worker3.2.2.2.2.2
worker0.1.1.2.1)
(b 96
worker1.2.2.2.2.2
worker3.1.1.2.1)))
worker2.1.1.2.2))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closed0

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2.result
