import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3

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

private def cellTable : Nat := 0x84c1a07017fbf5f8fb7d3e5f0f77abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab154a75329548a250a813e9d4e26d349849a49208e46a3112884321106823f9f8fa7c3d1e4f0773a9d0e672381bcdc6b351a4d06632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e87036190b854260b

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
private theorem worker0 : ((((ClosedState 279 (0x400000060000200000080000000000000000000000000, 0x400000000000000000000000880188420a8ca108420000000000000000000000000000) ∧
ClosedState 279 (0x100000800060000200000080000000000000000000000000, 0x400000000000000000000008848108420a8ca108420000000000000000000000000000)) ∧
(ClosedState 279 (0x100000000060000200000080000000000000000000000000, 0x400000000000000000000000848188c20a8ca108420000000000000000000000000000) ∧
ClosedState 279 (0x8000010060000200000080000000000000000000000000, 0x40000000000000000000000000010842068da108420000000000000000000000000000))) ∧
((ClosedState 279 (0x20000060000200000000000000000000000000000000, 0x40000000000000000000000000010862028ca1084a0084010000000000000000000000) ∧
ClosedState 279 (0x8000000060000200000080000000000000000000000000, 0x4000000000000000000000000001096602cda508420000000000000000000000000000)) ∧
(ClosedState 279 (0x400000060000280100000200000000000000000000000, 0x40000000000000000000000000210842028ca108420080000000000000000000000000) ∧
ClosedState 279 (0x20002060000200000004000000000000000000000000, 0x40000000000000000000000000010842028ca10a4a0080000000000000000000000000)))) ∧
(((ClosedState 279 (0x60000200000000000000000000000000000000, 0x40000000000000000000000004210862028ca18a420080000000000000000000000000) ∧
ClosedState 279 (0x20000060000200080000000000000000000000000000, 0x40000000000000000000000000010842028ca108420084010000000000000000000000)) ∧
(ClosedState 279 (0x8000800060010200000080000000000000000000000000, 0x40000000000000000000000000010842028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x400000060000280100000000000000000000000000000, 0x40000000000000000000000000210842028cb108420080200000000000000000000000))) ∧
((ClosedState 279 (0x20002060000200000000000000000000000000000000, 0x40000000000000000000000000010842028ca1084a0084010000000000000000000000) ∧
ClosedState 279 (0x20000068000200080000010000000000000000000000, 0x40000000000000000000000000810842028ca108420084000000000000000000000000)) ∧
(ClosedState 279 (0x20000060000600080004000000000000000000000000, 0x40000000000000000000000000010842028da108420080000000000000000000000000) ∧
(ClosedState 279 (0x4000000000080000060000200000080000000000000000000000000, 0x40000000000000000100401084010842028ca108420004000000000000000000000000) ∧
ClosedState 279 (0x10000000080000060000200000080000000000000000000000000, 0x40000000000000000000401084010842028ca108420004000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 159
(b 136
(b 187
(b 127
(k 0xa92c47d1526791a559f63ec0c2a592559eaef0276927b225623d5174ecef40d56990775493e468be05773264fb3bc7dbd4f6af1122b8f63587e5ec8d51d3b45d3538505648554d2fb264ef7a89915ca90867a8ae7b0fa4c94e559aceeb9)
(b 134
(k 0xe2af22d3b264123c1abc61cedfb313bc48d5e4c91627f5f555192667620cafb06a141ddf0d40c11b3d5250d77830c567b204d327d5e8ea06b7)
(k 0x28dde295247d2aa6ea64a12bc4ed7277b84818af13d87916bca6f57142ef46503448a128caf5bc1414c9959870a43495c916618a55780c950cf52555566ef2953b1f4a593e77ae44f49ea59deaf448ef0af3869677cd499375293ee6240cb92bc5199250bbcfb5ba3421ab777861abcb92a54927a86bbe6a1033baa4c33be0a4c877c3537415f618645adcb340c235125492e3ca1ab929432a663aa7)))
(b 203
(b 127
(k 0x4358f07b58956569fc33e022bc7f264b93d9ba2d855ae49935c9c33cab9a992699724ca4e8cc5c405928b9567da3a19a8b374ad2ae4e509de28f1d2ae3303)
(k 0xb9044abcb61a7034c43f95a5cc1e963d5035ba34a9146ab9ba4c9625c903548a3264dd234a92b4b1698a3234a93bc57374c35bc842a63aab82bc8b9aa8dfa559326e822d0f35265a623b2783a9c1fb3f16d578690d83a623ba06938a548d0745d2740cab698dd30d6ecf))
(b 211
(k 0x87bbce10f6157919fefd3353212c7b5781fa9991acd72970c66793e558af49d1d3d835c75035cb1c4c89933d5e8e95681870a3a91cfc23a8b448ca70c9d375cb4c2adc24c8b18e9ba25b475342cdc25197335374bd9de81c75126783864f231de61973353fe63070b346902519ea23c7b778475ff3f235728188ea4693ae49333d2d4ccef40d073d516b7)
(b 219
(k 0x1fa972bcff40cb741c10f5741dfa8296f231234bae42bc8128d063189927d8e4681a64e64b1ce15c9260fb93ae4e124c8d33d6e8b107968fd41d4a2d87096cf549d07579166797249c8b24eb941d235b8b15244fabd0f1f4cf2dc474d28ba0eb9639ec4967e998992bcb98b8af4a4ff4745345c7d4b61e415294651d45e06a9)
(k 0x3f4ff41c18eaf2e4efbda1e5ec5c318af3bef6ccace49869c14ef484cf26a96ded198b9ff331a699a0e09f874e50755c9fa39dea7c0c33e4e54a0e8e9de5c9fe0af82c3cf524c5bbbcff41ca51fe662dd0781867a5afd524a53bcd918b70972388ab9059e9708543b170710677ade46b3)))))
(b 132
(b 107
(k 0x21eab1216e9fa78b04b72e4385ce1171740cff4dcb9046ae5171b43e0a1eb33304b940dbac9364519327a9ba5399ec58ff9d819efd41527112e6360856ec84a329ccf81af43753f2ad35214af2863683864c162e266e77a81dd930539e06c7)
(b 187
(k 0x10564a65033b4cf3a4d93040cf29c448b51888bf53f45d033d532bd30c5393e91848e2e992accf27cc382abc192c76ea46709ce4685e916c9474e93ecaf30e0ab9)
(k 0xe74142660a5199eaf3743a60ab90af5193e20aaf4c9ba4692608898d92919269933d6e40d275ca2c18d8e5c99260863b3c43d2763972919b283a64a3384d3459860e26395a8395e992acb93b4d9304f74b063a655a11b292acc7474a3739c2678285f664956c73a535234a3304c36e840d8e9927c873eca70d6cf3857b3b)))
(b 134
(k 0x7d22c0fb3188916bd27cad1425892a5b8ef2aca92dd8e569d20858cbf4954b4c94344b5fa789529d8ee7d0c78c95249a463ba757ae1023681868ee53a5ac977a4e699d246cc707b87a3661b24b3828ad22d1b48c4348d648eea71b5faaf1460da9aa36af45d2908d53c451d4361e81898c0d0d2ddba26731525170adcc61e8bc4498c0c2bd6e888fa81c6e0aed)
(k 0x15e9929cf72362354b579624ec144685c93ac72645529c1169531c9d4156e8d1f48573859a5c64a42b720c45838c0cef18e42b38fa1171b4447d53aa4e920608555ce525235de8891693b1d82dd3845e95e1355198eef464f72b47791afb3c44685bbbd4663c75822ac232a37795e56c844651b77b1dc2d9))))
(b 175
(b 165
(b 188
(k 0xad45a36c720a599ce5e98e5bb249d28c235ce63882b251b4b57229c992e5055e9466e99656b34b113d41d72598a72e4992c45cc6da64d8c5ab64dae4b163845a36b92cc9b24cd512a59a36a35bb443348d659464188d5b92e46d8e1b6dd32cef31d52c1)
(b 176
(k 0x3b5252a4dd0a9579dad3354a5a8e5492e76b1c1464116c9ba39166595a6d9aad904ccd6996385c96ec93b45c956c74943fe66bd54996cd)
(k 0x236373d35d4b5645eb749b4844855255892aa4b746daaef12d579ba469da1ae6ea34ab31d823bcd7053602c757bdcbd375aa242a931d9b291826ba5a739ba41e96166ad32d0e63a364b4e727651a7a739ba4ed1b66b45321256ec84e73b473a5aa731d52182dd1312dd666eb44a3a7eed2b5df11)))
(b 160
(k 0x1a6a90405434b49cc946996235ae7bca4ef28c19663aa5b6939ce77c4436d1a69962146b9284d30955c9a62c3076d9398ca4e509de8d68c741528db4e3e93a328885b956a9669d30523a5c87d04ac6e3ac739d0526cb3234a32f5924e95a5586daa4d70a946926c7324a749d82dd18e7499a9288d16eef2f51d35cdd415920ff2de96b3166a5c14ad4ecdd69820f1d49511689974b24add2bdb693a1acf)
(b 161
(k 0x18e8db550709da72a700faa727677159ca4ac73651b6a808914d8f676a9af3b32ca902ad5ac79db758319284af344404404b946a1a50c74cf688c72f51b3048d2cdba88a0a08d83b4546c9)
(k 0x93a8f05066a350525cd764946559aa719ba6095e8883358e6ec9df6e736d0123e50996236af69a7696a46454cd28cab414d9374cf8c9821babd3fd052b5236dba46ea1a1bb0d4a5012a4a33eda296856a026eca457beca7304ff28db6738a746cd914ed32a48f9f64b95a6e857d34db91a2ec76a893a9cb134cc909b6c96e698d52e49963b463a050c6cd328e3f472b4dd4754d05bc9ca18e9b657c960af7))))
(b 187
(b 127
(b 165
(k 0x444e73349529cbd3dd35464d145c1fb558ba52991aa9a8ab769ce92bbc73858b9cd53051536e722bf2553457b9d352f59afb1493bcd54f97a4c962549a63540d68117d4e648ae4e832d54db14c9b4cb45731d)
(b 161
(k 0x225a2ab2c52521495234e74151d384cf0cf7685757c9926e9368a842e4a108946aada27095e0856e912ab2a4bd2dc6924daa0853daaca90d99ba4d8335115384c137525274e741556879da5e96e5c99f190b96e89d24ca92641adbab91f48d2f5a207b86b3c8d2655ec9)
(k 0x1172bcc14d4ed234fd38ce73c41a2b938ddb1d33c36d5e719ae6e9cefb1ba6a90534468bb4db384e75e9f623ecf39cf7264f13ed6211f889cefd3dc70a64f123249aa673b54fb5584edc33f51d29265233dd352a4fb2e67b9e2549327dc5c4c9daada3e7d9ce78d4d5f0f)))
(b 119
(b 99
(k 0x53966d5101579aa6d946d939ce33d4fd2f4dd17a719f6cd3b46d9465799a7393a1eea341dc246b2435a2e9aa426b9ce7b9327d9de16eef2646ebec970775192e5b91a3cc75ead1)
(b 75
(k 0x116719ea7b97a7eb5435dc2d93b43f9e2538fa4a8db46b24192e74697a748fe4a8e9829bacd066bd505388a69e49d39cc92ac9938cf513cfb192ef4dd1a204a92547d16c651e430dda7a9de8d2654e38507364a936c8d3f430cbef53bdaed1)
(b 63
(k 0x2659af53bc2e6f73b5fe77c142f5b64f996232bd2659a77bc41d2cb66992778519cf4b45cc938c933ecef2e677bd5a28d13e599de659fc1564cacca5689b67a9bad7)
(b 219
(k 0xd5344fd334e13ec1edfe7ac7ca10fd68926509927d9d2894341fad9519da579c2f103f19cf6278ae3f91ea99d2709f6db08ebd4fd689da70a0a7b9f6044b463af53dced30ce953882a2ca732cbd385e2344e12bca136dae354cd324db2bcfe0b)
(k 0x919ea325de3d5053bd3d08b5797af11ce689de8d1dc2ccce2f932458ae3ba9f063d5053bc235ded1374bd0792f91649a9c5623a739dad138cf7414f1a583554ee9324af36ccd3d4fe0fd3b4f5689927d9d28d3bcdd1dc19da2458fe3b8da6aa9c374cd749da77c146a95246a0a4c9de70bc41ea651dda26d9426eb5ee623)))))
(k 0x264da27af546a228299a7eb440f54c9c4a929ca53859a77956294f13a4ef67af40fd2994aed36d9e1cf11294e3099235eaa7414cf26a4dd1f435427abbda2b3098c44a776a0a749c66c8fe789ae73ac423af5909ae78811a93a5aa4d7458fe5594e3c4ab1117aa34a752851b6444847542d129a34e12e6d729d0d3c5de1aeef3d4cd3f4ed1a276a3a8d3c5c6c1)))
(b 165
k0
(b 191
(b 131
(k 0x68bdcc138c7194660a0e6d9c2f104c92656a8c78ae48d1fd9a59956589ce70982e9)
(k 0x2ac4c9561c2af3546b24e1e8ebdd3b45c215326781ed9eaf2f4b1162e1474ab304459569d94e49b561ef138c20a99669c25799e0cd4c99e7f0a74c9c25c9aeb61739f84ca9cab384d6fd9dba435632192931a2609927b1429b04cc7ea26ea0e6ba58232b410aab8c9625095e649ec5595e50a6c2aed58c8ee649ae76ef))
(k 0x3f5c678bb4d1334fb34cf7384689c6608a5444d3335da6d9ee6c83f5b2a3305e2ff060b5dee7e8b92ccc12c4ab769f7070c18388fa0ea1688ee679e2ef)))))),
(b 115
(b 136
(b 98
(b 181
(k 0x24d1150d0b26cff1ec0824da0cae3d9c25492e7fa142e87a2892e3c936c936c47d2a4b8e26d9124d81da8cbb2542710415d2aa74ed06222bb414631c49b329a41ad926d90a2c8e2329368d035d2c63a1a1a8f8e21c4951e53632b4c34c8daba76d293633c9b194952ec8d38ec60cb0526e92a1)
(k 0x20a90818bb3d754e82a43377ed5cf703291b4334ca126dc6859b606d9e69290cdd2526dfb4b11f7f91a909ee7da0a859b659d435551f55c59d4e90a9682cdcbd7ea1b331727f8f250a4669a22468f690853a4275bd54b384ff495193dc7bc7c2563e4694244a422c57929c4f32cddfb27))
(k 0x8587641bb4f7050a9d02699522741b2859e3fd8b4dd3b48c143074dd6e44d2cc146b8cbb26c242695197617685274f271834c647920432936e350840c147f58850d065490479434a110a71902b718651a6d4ed50895191a9e8791fc891b2812354e07f2ca345d355760a32364f232f4814d83b29c8d1ac4dd1adb0bb2344f430795191e3f8ae40a6e96b9))
(b 140
(b 154
(k 0x5b82af4cf284c12b41fd2660a549b20a2867926e74adca926d0a5082cf2341bf4b924ca92852aa7)
(b 166
(k 0x3c41e28caf4953c8e27d87eaf4794c97250aecad204208d22e8fa7e91f21a8f9367916ca92852a1065bbf5393c50f16c3c532409e4a92850a464d32152142c78c3c104d226936389723ebf41ac7e2d8be4d84a95d72779e546a7)
(k 0x1e44c847ef7793ca66bb274368f241ac4133335b90e5c952a730426d3a2463cbf52a779824842c4bba1bf49b4649d3057a56887a152d21a4da5a792dc9536ca1575050a1c350a9893682c842af1f91a3275a1e3465ca6b434ee6efd53ba407e99546bb414831c4995e9de50936408f126c4da429b9e2859d277a8d054354ed9)))
(b 134
(k 0x2f576468b34329481414a329ca19c217a9d2952d0b0a228534e429973ba4db09bb6e468785dadd1f26ca55ebf4ad1115e888a14d3325ce82832622a31a4db34d4e17a9d29c43d4e8d2ed4aed14e10a8d265251f49d73a328297a509fae3)
(k 0x8d0ba5290682a22349724ca9c21ea51f4fd468a751a4221f4b28d329505cc1532769de09991bf4ed0994697250a5a5494a769dec95398256b6c2b58210cdb234ed1746490e318d60be3b13c6b5ca8c812654e1923e9e238976a33057a4e842d46bb2349d3849b304db779c6d9))))
(b 179
(b 181
(k 0x4cb342166ad536c29dfa58aa67692666b1c33426dce6da54e12754a4fa22588fa7795209b769323e99a9514c4b532b1ace76a7c5fa9cef5db242651f4b511589864d94e6a853b548d094a3497c79ee5389b23e9ea5a9ba147b25eb288a6576d111166952569de5894e5f83251abf528854c4bf3c5aac1)
(b 157
(k 0x68bdd0531cc116758a4e223875d96e771194452d539aa21b11689ef5f29299a863e91929d1134daa0db5fa9d4a96ab4464bf2b5b26a96e1b7336098e58a3e266a947c999774f50cd5265a2ef)
(k 0x3bece689374b47d2d5ed57354992b4265a2b1bf44f9321274f4dcd36abdc2b3377e937464e71f4a54152d3d4a19ce92a326c8679bbbdda2c4bb2fd373045ee32789a6d54b4a57bccc649ee6a9da2c4992b4d56ca2260833cd588cdce14a4f70566cf377e9ee9954da327)))
(b 203
(b 181
(b 124
(k 0xadb5543334d736cc95ed5315ca50a76a99a2a48d2fd0a235b6789ae1e2a735d926b)
(k 0x5da14a747c2957a2a6bf2ecdb53ba4c3135242952741359b9ac57669aa855f97a58b8c33ca52a4bd2c65a33ca52fc33cd6a994a78aed0a618669b6bf1f4b12f5353bcc353b244b40a711264d62ba15625e888a14ef0bca1519324db29cd64da657609e4da64ad284a738ca93bd86d10295aebb6497a689de7195a69986444d329cbd214db3bd7eed))
(b 157
(k 0x1d7335140d390b9e6e779b61679bae4ef68c052325a2329bb5527539b27698226d7a6d84850b3726693abf6768c446aa6e5d8fa529729687704cd9d873747c9b48da247c9b5ed7afd)
(b 172
(k 0x6b17e9086b63936ad33c17f6752cc78c89bc9d4b26e46a711a6094251962136a71224294ebb304b16a84dcd6bb1fcc32b532296639ac9b3d572d114e52a66549368f8f693af60d593932bb4852d26deabd)
(b 154
(k 0x7699ed32149d2c4d9025622ad2f57e49d1f2dd373ed4ed53ccc90a79b90a14e5f9ac2fe8a9aa4a4aab4b92f64e99b3449c5b41c7b5692a549de5e9f6c1157a98febdade5e91f466667a835b1d673ec484d64d9430133e4ed1)
(k 0x52af4d73451105db0d4e8090236ccd3555a11988aecad3eca72c4996897b273bc35cd334666a5a6e9697a1aea7a329895a73ccd374852d58cf52f48c9a2a5a6e7a97b27889deed)))))
(b 211
(b 181
(b 124
(k 0xbf19a5fc44d13bce31192157e6d926d5065c78fa7194a509de469ec38d1a6694e3ea6229c7b27daa649e2a9)
(k 0x29cbb2146aaa2bd294b148417ebb25d6314d514c8fa0e7b19625ea5d510db5fa9d4ac93bc58d522c5631cd4906b3da5cad12aa74caa210a7b2c4a76a8992a4c32f5ded10cf5e962688d65694e6197e1ce5eafcb129cdb5290736ddeed0b1539da569866499a39c669ce3aac67309535a9c286773c4d64da14a19a678bb57ee3))
(b 154
(k 0xb92c4235ce6cafca129c4852a428e73fd0541dda7eb3c4de0a6787fc9cfd285373649b9ee855f84dafd432dc5b07993cdcd3284a953b5426a6b5392a5fa465c93e0eabf0a7a64bf35a6e852855a24e9b4dd7acd09f2a4995897a4d986468b3c44ff127809fe46d0ca18f73741d72137539fe3dccd07046a9cd7275bb441fd7e1faad464d117f0735850d6788ccd52c1)
(b 172
(b 201
(k 0x4445e932969aa33aae6094e930a6c32e42f6ce96860aecbd6a95a5c832af54aa49ecb7aae5c8d5444b94b5863254a14f33594bf5bc2b38390a6aa49b6d92226ab071e6b)
(k 0xa7937235dd6f3ad5759c5fdaaa1844632752952d2224c94a1acd16a9738f06735b069e3046c9ee35d83312f567abccc40586c79eebd9821ab01b38990a7a29ef19304bd49429ccd414d65e936b9a1850d4e3d95ad906b5c962d12dcc12f5d727))
(b 160
(k 0xbb295491195d883c9da25098e6b97a6d97eb909383bbc0bd49aa5319b97223268972b3d964e528d126e61992b3aa4bf2b4a7464a5186a69822fe6e909ae6711)
(k 0x287013fc88a6aa18d6829a7373c449c1c10aad29e221b6bf345325e919414bf29cf12c4bd6a8498ecbd26cc32325d936789c26d8405d77b4dd8f689ad73271276a8d53fd0509b9466b99a3280936bb6c88cc9cef264b106cc064eb968982f7)))))
(b 193
k0
(b 107
(b 181
(k 0x215a27181f43192179e69a9ab5359c1debb6887694ca7888fa7999a719aa468779a4e3334f360a4c28535688a70a799c458279992c3099689c6589ae6397e324531f4c138cffb38324d6992fcc1356a6142d13258638cff143cd992609c7113cc5e9c66aa548d49d6c29ccf5252d64839cca8faec7b689ee3e9da608bb1ec9f234c37784fb34d11a2c12c4c37184fb45ab7b)
(b 199
(b 219
(k 0x49c7da2e31f4d53d4324ed539c610acd739ee11f1f0a1719324f30da35f1677e9ee444b953c7b68cdc47db25c9a26a992d723ea98ff69ce31ff35255263d972172cd38deabd)
(k 0x688dcd550cbd3ad6715f2f5fa71a6a3dcbd3d9053dcbd7f91b1f029f0563d7cd6a197ab90d9234b950e0aef0bb2f5fa689c63d91a0d1a891a9336cf51edde869aa9a814ec37e993373bd7b59cf55c876cdc287219bb44e938ce70d161976749826dbbe238b))
(k 0x5f6cf5b62dfa7b87ba4ec71f5bc56d26b3ade29d8b7e9a2969db370f749a5a358f758cedbd9fa093c7bf4499fb6355cf754e6e7ab1c3b926b1acec597aabaa61a249bf5539b9fee9)))
(b 219
(b 181
(k 0x4cb24d128c23592688a6bb34ce3042a9c2ed2ea536ced64853d4c85719ee63afc3598e5e863e5ac912d0de2258a925eaa2d12b4f74c982344853dc8c9fa6d92650b05aa0d33fac4f147cc933cbd718136bb7690a71b3c5d85dbb48567af4ad17ec136d4a7b)
(k 0xa1bfc3dece8f9ea5cd5d6f052e3dfe7a864bdce38fa5a7b136172f5366deb38719da96dbd872e66e7baf6ab85cbf4e34b4bd26cf555e3ec71da2fcb1255c65d9822fcd37b82ee5a99304b71ea9bae5a26c83fcdd672955a1b2ff59cf511fa8ace9b91f5de5a47db260bf57b33))
k0)))))))⟩,
⟨(b 179
(b 127
(b 161
(k 0xed58afca72dcc92a4990935390a60a3676936bb0a1a75c27691a105348e29f1dca72fcf75d93656b64304bf3655a5b853a464cbdc691ec284937bb757654b542aef52353e549431ee9920cf515d6211b6494e9f3549943ce93dc46a5a9fa1e749ef435d936d1)
(b 140
(k 0x20b31069a155a82a1e5d9b20fd91d84b72b4bf46d0f3054ef14552d3445dbd50139c2b58210c9b3d505204b75393a4a9521b4a10da95264d906d255a66ea6aa72a4655f849a9cf12fc26c663d8a74caae2bc8c127311dc9b53a3696b7576f7)
(k 0x17e3face5dbb50139c68bd42ecad78896976dd2b4d934cc9415da176dd7b9ea7d1da1bafd1826791a49bb4d95b9d27b864c5ca93c4e71fcf55f93f3f44b6b6498aeed3c4d93dcf520d6207ab6d7e46bb4c1364e93dd5a8b02bbf59a0a77e95acd2fde258992709a246dea0a76e9926c9a64e9c3574b5ee99)))
(b 115
(b 161
(k 0x3c5821e3352ddaa87962649c2f736c59cbb264b16ea464d52347daae9051bc6ae2ed3a4c56390882a8c813548d99932d91c2839525b8aba36671fd072dca65280d2a31badce11ecbb1e483a6641e369fa1e8d1fca5358b7234994d8235c3674dd5708d265eb1b43d0747d06d1)
(b 140
(k 0x1214151f4650f39cd146cc136414f7ec8cad5384d51951a9db24e98287bc5010dd90a0a4d932788a1c64dd4e4fd3c5760823cdcc1a56e20a0c9b16e348b6549ac98a3f2d21e508f26ca044190e5da6a499024a87ecd54654d0d4ef7)
(b 98
(k 0x484db2c46d97682a42709ce4eb3cad324d90e769bdc34d1b484c973942929b2829fa1371f7ba0ed1)
(k 0x51aed9660a1e409ce56ba421e592b4e76788d3044f275ba40992ed36441d334dc9b83ca8c812c60f4b43dda8d93f46dea80b4428cdb254e7385925d9d20fd8fa8cad32db240828dfacb12d658da484ff7390278a3eed4159e7d05dbb51a739e27e9ee0f53b5a2879e27ea34b1699d239cc934418cf65699613665d2d3739cad26e8d9e30f46bb59ea5))))
(b 130
k0
(b 111
(b 157
(k 0xdb344a3334a5264b1354f1046b447528d16174e74c9121b666afc993454a3e85f94677cf4fd21e51bc5050852947f5f93561947676aa9c4647f6a8a63e9de22287afc7b1f4a3143b3a7e87bbde2c1)
(k 0x43c7d294a332c24253afd4a409161faa1afc972ddba83bb4ef17e16ea728ce10855fbc5aa65bdc449ee529fa4c9ce5387ac453343d274ed2d25d0734ddad109aa7a4db55ee9091a70a0a26ad54ede228cc1354db275ded9))
(k 0xa345a9c13e8b275113bc996c84cbdced3a4ef1d24193e6e8f769a227f041bb4e945a9c05751926e9459ce4c94acf68ac4cd0dd78a3e1fb113d4f747ca10a194bbcb129c47dfa46dee77a65a2bb053a2c53a94bb1625397e86c448976845b75ee15335235de13ea491a70a2c1dadd5fa9448912539d31147ca33bde2c1)))))
(b 187
(b 119
(b 136
(b 165
(b 99
(k 0x1954ed3459de57294bd1e4539463c9dc8d0815398e469467093ccc8ba9197a97)
(b 127
(k 0x793aa54891b48d13c05f158da4ce2c46ada2c1b0756493a4487da54652245d589024c9ec5714c4083b9d4892546d1743ecea8158815d12755391a13d326b)
(k 0x44932cd1dcdb194912dc971124ca8c8893213ec9224e31129990a34b11163b835a049f1cc8912c5722c2b5b8be3c82b4b92117c8b32c9746a9c0ca774c8f2122fb374a75b8489322b4b89727c4f9325f2dd1abb08934c775894e0ee3db4d324093a0a72f9049946976d7)))
(b 161
(k 0xa79b8a336c8d4968664c14d726d154444dd525da6a4998e21b7b45d3f35e864dbec1aefb51835adc8d6498e4d94b07)
(k 0xe71165d9794b4694ed4e9096229c69a49c62de4dd2c8d2ed92ed0a76a91a649325da0e7d9ee14ea5b9d070751dd62d74152171851a0ea7414bb3ec6ba62f706ba248f194531ac71699765bb9ee6ff093468ff089698d235c050d16d4e6d9ee1fecb4dcf716cdb5d844dcc29db73752424d969197a27d0d0d8284fcd3b9c04fb4da0ee9)))
(b 130
(k 0x51b65e2bd2b676c14950a3789a69892af738c8299ae703ac152d789da22dba709024a9c63cdcf071460a7254a37eb6d7a408e17b93e18ecd7397609590bf49d6ebd422ce12ec36e6eb9a8678a7b053b5116c9ea7ba1aef)
(b 142
(k 0x1fa9d36cbd3dcef051bb5ae3f9de799aa63ac4a11265ea825093a969fa3c4a3264db2860acd09bbee0a7f9b6779fa329da24cd53dc83bf49b3b4d7414db3bd4646a9c6d94e4fa6e809f674877284e97b959494f10771b66e4f93afb1262dcdb50cda4d93f07445debb)
(b 154
(k 0x368fe4d94e63b9cfd3dc4d4e77a839c891b5ead7205624f81abf425cee448f2509d41aefd1e4a17aa550d3c50553b541e2794c93a4aa964d869bfc2abd4fb31dcecd)
(k 0x5f6aa9ccd414788a093a58b1c7928c9b35c25c6d28cdd6aa9deabd2cc091aaa6a8a8f2709424eb1cf13fca36a962284d5374508f25393e77b1d375dbdc6381a68b83b1ca75f9e246a0a6b854b5cc728576ed09d0ad7a9394209d28a4c69355764d97e699b6242bb09bb99e21f679a1b546b090c057e82b6d4ee9)))))
(b 127
(b 165
(k 0x12a9929ce72fcf735cef2c413e6ba65fa779da6daecc102ff4f23494fb7e9822a35948d357b9a6d51127d94e3ecb729cc91e4bd14c8b2253e589a63ed111743ed12b129d32d1)
(b 161
(k 0x2c46896260a6a85354bf0fe07b5d9e62bd0d358ba84176a9829e63b4a983b24345f6358c93660e6aaa226a1fbdcb75ed052346c96260a6efbb98305ee54b74a73650543cd52f4c906ee7cd97d9da79a2e88a0e87aee8693)
(k 0xa73ccf17e9ce7d3ec1e2b17e9e68b3dc5e9e268962679b65fa645e976a38934d4bb51dee709ce699b6d50dd2c5da7898273817d6e9309ddedbabf344d34586ebcca7364fb3453214254982d12fdc707)))
(b 154
(k 0x1f65d234cf274799f67e9ea78b044a8853d4f13f59a548ea4e82753646b4c5b0c4f133ce72854abf0113053ab454e3f9e2b1)
(b 161
(k 0x5f9aeed1215fa86889f682b644de0a4d60e86a22235ea10546aecb144686d1)
(b 105
(k 0x5eb6cbb234992c4b30db5fb64cf3842748d2f59e12a53afccf6d9b2499a6ed39cf70bb96a22829ee7f9f6738a711a4cab2bb204892c5ead1)
(k 0x4eba50f3f4db3d4cd2fc1eaed6eb04142dd5d9467d962d136448dea1e2fd3fcdb2f429d2d59a76bb7682ed672d748a3335b27b8f13b43c5ba50962fd204d93dd827d053b75fa879ee6c9d268826d7351cfd5345cf55e886bb47ebc45309374b3d0535c7f58a2c13ebb375ea5984e90abb2c4f729dd26997e335b26d83baecff3f4538a8a2acd234a15d9a658bd5a299))))))
(b 131
(b 199
(b 173
(k 0x76bc4d934c69aca739ee7897324dd21a6d13dcbf39c17ef6e9a1ae42a4db3c48311a3e97249d0cd32fdda5cd9974c44146bd3dcc17e9cf1f08fc466a47dfa508937488d2c4e7335a60b353b44bf1175eb3457093539e2c139e86e3)
(k 0x679e2609a6fd0dd1f0bf60a3ef722cfb0d3669da7ba4a78b8d3b0f11c65ccdd257ea1a878416867bae4cf3c45caece32fc286a35e8d1588995d97e71bf4c18fba41d2b12ee0a549825f9e26da22ef))
(b 157
(k 0x60b6438cb926da243d7653982f72fccf444498d3143bd97629a4d72609164d8ae59bfc29d72908a3564a7668a7375627888fa8d7e0e68fa6576719661fc5322d2d1f4a70f229942469e24e9c2b32fce367982fd)
(k 0x6ca5cd34552739cd10b3cfd4a8fbdc939a6e3049ac4f16cc1c30444686459724ccfd637ea0e698265fa909fe96a02829c25c9ee14eb94f5052b4b169cfc13efd4cc9da21fac12f5c6f523e47d572fca74ed2d78850cf179b34b133dc6709a668824d82a547cd338def0f)))
(b 99
(k 0xbf7e97271c1ce73dc15198a0e8fbf53f436f6e91015d9a2ef0d12ed5b4c85ee5ad106adedfaa74fd722f680bdd7ef5)
(k 0x4cbbcf302254e9fae499749c6fd3041ee993c61e469727197e8085bc050f3dddf4b3d423ef7879b286a22829ce799c65c81a2975c93e5ea3e5fbf4e37a83ddaa79c3cb90a180a1eef38e967485ea0efd364f359d3f43e767b09343c2fef687bc53759d3f7e9a270a02739c67b832643013ddde1ad3f41dd212d58b44cd2f4e33dcc12fdea8b))))),
(b 131
(b 124
(b 186
(k 0x5497e349e61b1d4799be88aac7b23436e0f350d29da063091671a7c4c60e7e9e27087736d7e102a929d1d2fcf142ce1889744460e669e67081a54b595b51d5fa2509)
(k 0x1592ad292fcf117edb38d092247097e4683ebf4a53bd5769077b7d56448d270a165890b5f9b66d4441d56236c895f93e8491a951072aca9498ee77a16153437a890aa4895251d425076da04156a96fa16789b677a3a40898bf4cd43489798db3f51d4d57e0caa930c29aa5ccd9b0b3d4d7474693be22a7))
(b 142
(b 122
(k 0x10b2141b4716d8ee3289b3cc771fc4d36d2a1fb034446137ce3428854ed2c8d0da6d8799fa714a8db468e342cd4485b64751a8c8ca3a9464e86d4650a8928a8ca5a9388ec0e66868f52353a11929d0c9b4b495435fa3f48d215c61723cbbd4510c61096c44a6fd14654a2db65d)
(k 0x102bd0754cc8d98a8a248864285386dfa7193a0f2f34151110cfd274e32eaac950fd3a9c227f055195610598a2270a549d474852a41fa951090a36832a9e3a4ea8caba5879a55050d52d2ace14766a444e11f49d1d42750a8ea8c6d2ad12b1))
(b 121
(k 0x3f4415fa79a4e3b9b6bb204752751d04fcfb2d295fa214ab4b94e4a94621f0313b11254e30fa71bf4a73c552cf1e64e99e1b5fa9a84e91703429ea1b4ef2e455184a743c254ce4591287c0db6bf0f31748743d4d53a0a14e9321c7b20505678ea10ea7224712157ecd)
(k 0x11a21c8d3f60a66aca10581b7ca94c5e677878c148d5452713782a5a93a628dbf59ebb1e69a92d1b4a7334791d49d255fa50dea24e87b34ff07767c0cdf3d50abf))))
(b 141
(b 147
(k 0x899a8cc952047d1a44d4d9518b9799de4393e94abc932744762279931215351a44a9b31d27546b113153a228ca3ac138454a0a49a3a889c24f8c9445291e4e3059648d23ccc51a0fd348f253b642360a4a8ee3493e53b24c151aec49e0a499428ca6a549de1293ce8628c0cf90c7a8a6687c15767090924d0343ca749c989e6819f284c6582ab)
(b 107
(k 0x176534eedef547c2193abd01fabea661c3c3bb4e619ea61d6f5ecf58d85db649d2ae7e5eae42540ee5b4a9d49321d1d1b4829eaab2f4b96c9b60811d48f7991ac9578794b5193851d4151f0b93ba623e8a6429a4db0179c49e7a8be3c8da349268d29c7a8ca509262863e215191b4933baad76c7)
(k 0x2ac753bd1d63c0ce13e4cf1312f61e559621c33f5ca0e7198256849942bb27c9d9c6494374eddeab36cc9639ec17d926c97a619465698267a2c5d8779ed3b4d4e155a0a8e857b242bdea8e9823d97aa32943f55ea99b65897acf2326d9ea8887936c7b2745b7799eab15f5594a8f8fd12c4690287896db57b0df21a4ab1dca1234af2063a9868eb6c1b6ef4693116dc23b94661aed731b)))
(b 176
(b 134
(k 0xa1324a73ac8b30cab2b44d6364449b1368da94ef38df281af47e976222933ac8b4fc50e527ea2298c0d7a61aa50b0f65392a4f92664824e227d15c6d11624c8b15cf681a75620a177a74a71b48555b1c0f733b68e294a129aa62024bc65b6d1c49ac2422cfa78a1238cc5fa93853bf47108b8d92a254f65d6488d8f6999172d09f1ed8e7ccf44f531539e258bf50a23ec74a455ccd2710963cd616af)
(b 132
(k 0x989d592af08157916c324cbd14e29c752047137c9d5e986458712041c4ea44ab286a524ab25314255e46aa40c72bd16752359228a4a9d48b4a5095093a252a111650a8a4ab255940ae416e164f9eaa88da879265095aab)
(b 142
(b 110
(k 0xfe40b1d4519c9d0719f5764e9dc1f46e4690a519fa8598ea71532a576bd216ad)
(k 0x248a234a54bd12a7081354e479dcd278aec810f32344d1de068590a7193aaf30c1528ea9c8d5d91658871a9c2345d64a2d5e0695dbbd3ab92b41fabd88945778fd8195e9993a8584297633a9c7732421dfaa9af51d2bc9d6f82e9528ea9c22552fd2049d5c95a1454f5729aa6e9fb24c32b4085fa4295ea2a229aac516a3))
(k 0x7510e44a1a9e9368e92aa3204a121404a8868afd4f54642ac4c72343f4ae10238cf51a4a8269d4812344a606712553eaf0549348724cd21a49527d11518712551abb23a4694270ade579761df45434e199a4eb9))))
(b 161
(b 144
(k 0x45dad4b2a686986262af7ac6c5bcb65c9d28ea2283a960f36f475478d8a6ca56b04fb78be4f9825397b430c18893eac91a559e60cf6f22c9d516534b16f5797e19d564fcec4f89e5e8af46ccf475499f0342c9da5a858813051133ca30af40976bd8da792545512957a74a7474a39825fa6eafd163613157ca5194761ef9)
(b 134
(k 0x1434d9d25e92664843e62c9434c35ee364b616f90779a8863d9921dc8b46c2366a9b434ae0ee8dd0c46d5ec98191b2f4ab4983d956a5d9c9f45c8d24c0dd561d27726d5e9995e16c7)
(b 142
(b 175
(k 0x2fd2952c17556519729b0b994a2298a76a3a3a51c6c5d91a28f1b4751209f4b50d1d274eea9)
(k 0x2dea909d5597f4b0a15c97a2768cafd8f014753317e55853cc51926d1d325725689dafd114d58f0717e8891a55a9608d1b8febf1254b6b2ab4d58e8ec2c25b0b476c69d93617ea7a6c7b14390c2ca97484dca4e14c5352f4a317e5ec769608dbcc448f993294f53128c21d569e8accf57e4ec6446a7a58cd4afc7636f9))
(k 0xb12e4751768d29c812a50d304bd13384a6287a3246a7a8e97686a8c27e5a40ad2a5a8a5397a8da3a8ca66bf))))
(b 186
(b 144
(k 0x4753527c8d3cd7e3eb1cf903f67ebf6398655c442a53e2fcad2acbb889462a4c129cc928cbb8ec0c474751748d6485ec752946c755f956b9)
(k 0x4fd53110e17e91a8897263a7c8b4a48123a3051d3f54694af41752a9e91a17b433c63abf03baeca2c748922d4646a529a95a0ba5191b114d5564e9c229ce12222ea54bb08b4d94e8d0bd22d469ec749d5fb642a5821455e9d48522c872748d2ee228594e5698614f312b4b97982457644a7dc21be3eb1c3f24ca50e142cb6ad284b9558a75149f2b48b26c891435e9e25393645a165d2066fa157ecd))
(b 181
(b 134
(k 0x2a48b4b5072951b474296af4b41ed5f6b46e6a27f359da3ac738c1ed5e52854a4c570f6a54eca33357a11a84a935d0e346afaa2c943254b1d4349da3a1375295e46b26b254cb52a2cb2108d7ecc5494b44b5fa46a8693a435914b1d53be44955266a7674a5217692aa48d25ce98ea0f03)
(k 0x12a4f91aa3afc3f54e5f91a4acd40bb7ca56b240b84176e1968f92c4a92f4bb4ac74126a7559863a9021c6b2a52f927cff11f5394aa995261cd57e1be9f708bf26c812847546ce122c932acc3081649c64491650cc95654ea979b342bea65195a8e916184ad042a9d5e31d16871d456c757e61956db))
(b 196
(b 121
(k 0x6d83d5528166c44f32ec13a7d54aacb105d3a8851d48966a3a2a4f51d45754c1171d5c87522d53036d93abf26a75807b58c446d4eb1cbb4d5fa1fa36e22a1aa51b26e0652d1b4ed532ad7b49df2cf)
(k 0x10b044b858e669b6ab22c116af8598e869fa8e89dc0c1761663abd1d015d125d639d28b515b6669c6bf0c781a6a4fc23b5b9fa2e2acb4a722d94f3f9db1ce325dfa83a4e2b25940455a02c747507859f2cf))
(k 0xe367a767b3642959f1b06d6790251a2c47e02759f29d9561fad91d69336d3f889e6a9051bf622949022a5e6a9a1255a3adf))))))))⟩⟩,
⟨⟨(b 97
(b 175
(b 130
(b 107
(b 181
(k 0x6fd2c7babc5d16a668ba3a91a38da4579ce7991a61176579cea5ace952723ba1abf)
(b 91
(k 0x6ebccf7043609e65aa9ce539c28d5e5aa9e6e9b705)
(k 0x11a5339c10d7646b149b0668c9ee62829936cd7383cbccfd39c671ba798df3f5ee7288fb74757390e964f076cce0a6e9ee859e6729c61c4f73948eb8cdb16998bf45360b33b9873a674d4e5113cd2123273bf696631e67ba96999ce0cda5cad873952144cdd0c62986672d1c9b3385db748d3c88ca677347ce73758f5bd6346d6753c4c51331d2dfa2d4f739dc677)))
(k 0x2d4e50274de731057ba3a519c64a9d67298d6adf2ec519053dc75474a338caf2628eb95093cced5aa6c0eb05258c60eef72d536414d336ce72d516b9))
(b 124
(k 0x1061aef322ceb38ce73dc835ab7cbf0ab7d91a5d8ea31946458318e6719ee73b7cbf46cdb5ab2c3aa42234dd5a89a219565397621ebb4856785844dba654c50d0667714dfa52cf74851322db6a9)
(k 0x95b5cb914e66a1e859b645aa4bf04db357e6a81ab7cbb3b4e522c515be4addacb5a882b14b939ce535c0a995c15a64ad36899ae72ad55ee315629cab37d36419d645895bdcdb464bb5ca160ef3134caf22d192fd0b36c475766d95ef71da46a3a296db4ade685a1ac5549ae14251ae4a71365c99a46aaca913a79a3a3a94f6da1a46afd96d9)))
(b 199
(b 155
(k 0x21ad732c44dfa579eeb5054c14bb2bca752dfa7bb24e72227199650956419aa0ee64c44e335483284ab58884bf4c913c8b1d483284d52ad5e2a4e3334fd32c8b1c68fa1298a8a65c6d6a0ea5d94658a4e559dc8ab6c7b8f75ce3666ad48db241f69156e62449414c62686bf572d1)
(b 131
(k 0xbf344bb3ecb539c2756a5597260976739427bb8c335726094e899ce156b94ad1339da22d45a976632ac832e51371c5ceb00c6cd5aa9dc6559b25198a6b063365c6789ee1a6bb1ee558b253ad4a1689ce7587ebacb536d0b3dc245fa5a98d82a5)
(k 0xa50a5579fa69b24e735434cfd52a56378f6d1304d907ea95b271a5612b71ad4db6898221ea539caf36443d5ed11dcc175aa40d16d96b4b769c68da467b868bb4f93dd2346d4aa98176777bbe4c92d4e339c8b0a944c3b52c433b89e458c6d195ae50b)))
(b 187
(b 119
(k 0x7b9dd36d305a94dbe2584dbde46718f745ce716a73b952327895bdcb52ecfd39c7396ae53b821a6cdb39516c932c11d3bcae0a8b94a15a267d96a14b1d2d4fb2a5534691d2a4753ec1ee752a51d3b9972b54cb55d86ddcc2741d2744d2b0b532b2c892568b0ab5cd211cc1221840aecb519895aac0b06c332a4ea459ddcad1)
(k 0x6bb4ce3047d6ad195aa6529faa920cc10435a8f652864bc62616aa544c7b398e32d4cf3c4a341b7c226c120dc634423f6371a0c233b54acb01aec9a39bafd32e26444af51c71a3ef937c7305ac7d5e459621d9ae8332da2e5))
(b 181
(k 0x146d92d46b0a5bf5535ec86304d952aa42d54ab9a926c8d688a5616acf21a6cabcc129516a59aaeb20c0c1a3c4ceb5298a35a22cb035bc4f738cd120d622727b9eccb1ccb12567caa5823250b33ca907b1fa162d992a519f170a9759072b57878d9d2b256899f2e33ad171ac9394a959c67b9f2d1010c128b91b256adf)
(b 155
(k 0x1057bae457b8cd722ccb20ceb08b589f255906a99535a97665854cc6df3ac3b4acf932c28cb57b99a7ca0e41d317ea234b0fd75a2d72d1)
(k 0x2d8e6b5b8c2acaf21b652312b649a2eb45c3ada20219dda225be49b22e56b920c68852de66896a7b976b930656858d6cb07b68868916a336483588867198222ec10cf7c906d15583d9d7171cc33dd66c9c67b83db655643578a98e6f7344f92bcc10564e76757e46bdac6ada56e35a820ab5475eec915ed93f51732c0634ae0a437b9c675a2e46b4572df))))))
(b 91
(b 181
(k 0x7e97ea3304db2d43c4d920efeeb26c5f9924e9ee7098a1d6bf609c60a532a06899d6c90a5c8de281a26c15a831b2440cc74b58d0b1fa6091726d031823194ea564c8d274ad5edf082a8cc65f94e1d6a339ce10a781ad4f1315920eb6f8da6c9e6c957898bad7359d633c5534cd4b0c96ec4d82a9)
(b 193
(k 0x2dc09b7b9c6319e27292a51b7ceb5a9c2769424f962c9053baca11ecdf2756e206a727d6a519cad10634f9e2659ae51b040c6c93ad6a6797e4f8f651884992a37298276abc7691b09b8d9dad36498a659ae6a82d5d70920aed06b51a0a958e31b23641b95a2b9)
(b 175
(b 73
(k 0xb92fdda1a6b92c4a9519aad92d41bcd36c93a529525b94e1127138d0929ced5ab442dcd35c9be5881cd36df5a876c1471374e70bf4a96aa739552c91720636fad4bf3acd5448ea2f952192b926d09394a75187528ceb26cbf2d5daaf)
(b 61
(k 0xead12fcc926c1ae69b64d120d46b911b26ce36f9425f9a6b50e58d9a66fabcc10af6c8b92d5a23887160876ad4a3184c1539630e4414d2448869948675a9c2d5da60a3a7397e6d97271226c3a0a6f9ba20aed3cce79598d92a9)
(k 0x29d2b6fad4cb364d32e4af1be6c95e5c9a6a30dd3acb6159ca29aa423afd2dca74f98229ceb37ce55f828dfa6db64a15c8a761c83284bf2dce33b4c15a8d116a10c95174a364a2e6da9ce33655237)))
(k 0xa3364d129ccf0a591a2695abcb71172964689ad41468352a5644d6a5b899a951360b2c1bafd1cd92106fd04f41a7671a3eb5314a119da2e51b61629d1a6709e67e9b6a3112af285b25a8f13dcdb48d190f3959db0539cb5649ca4ac550d357a327e9b6d744d170da4195e44b95a2b9))))
(b 175
(b 73
(b 130
(k 0x146b926ce508ea24e528d6a879ba6899a5f84ad4739a1e8e9ba4aad5ce75b7c396628fa1626c3395876cc51d14d829cf2b4944cccd4951d82a327be1cc66e92b664ed3749b2c69da9e3446d37ccd3768f873b8df185093346e9fa7ba568e9e6a714d69a7266a7a739fa8986ebf63eeda59312c4bf434b53143ddbe6c93692abe1ea9)
(b 112
(k 0x2d42acee6d96a142ed37dae9b3acd320c4adae3b87cb5dca3185ab5d36b942c689fa0c6ed344f7698b62ecf91d46d28cee87a16a9)
(k 0x24ccd2ec32d9a6f9fa7cad4d70cb5c93622638b2c9b0b958956d72ed3a548519dacb3dd0f35c9b3e44150f5d91a869b67999a7caa54ed905dadc6f3e4e55c906529426f8b55485b9c4ab394d72c40ed95b4c8d52dae919065b92b2dd96259cab94e8630515f2df5a98a75a4cbb2ac0b531addda7d9be72b2ca5895a3a6dbb4a33e6b228cb53945f374db35aa54ed1)))
(k 0x5f977271056fad50f0bb4f9962ecbf53a1e6bb6432d4e5c87ca4c488e247d314353d53912df2e56a6996ed10a75f89b0e70dede759ca7186327ce558c9e2749b93b7ced5a9a613e6b39572c911b2acb5658a72ac1aedda29ee4aa3a9293a2787eb45454961eb56fb047697227cb93964e68992758128787e9929f2fd270fd3dd9238e1e7c982b56f9a6af))
(k 0x366a67192665a6cd13acc11050a5a9c9175b453949cf75a8a72944994e6b9e2b54ac8d608d138cb53c4f93f4e73dcc149d5edf)))),
(b 127
(b 172
(b 146
(k 0x612e4995252d26d3b0935c97edb0ab2e526bd9824d842e6aab2f4bf304a9b3b5417255a7482a2a6da64856697e1b685334992840ca9948aac2157e5c9524c92655848d14eaa76a96227ea92ac7f24c4295a6d94ed537d82f140c08b6da847d255724282e5ab4524d4eb086aa14955f93a2547729c7d214933c56226c46daa651f4753c4545aa78a15560eea90f65492abcb548b24cdf13f45d1655bc582f3)
(b 106
(k 0x21c571c45d36c42d9a9924c8b1a4752e4df34cc120a2fcbd8ea4613ebd2ad2366857a64ab1d55a4fd1d4ed2387b5413ecd11654972d537c439f88eb550f1316ac16065d8ad4150f334bb2bbac2648743c9317d1b6a849c3cad6d9828e9ae6f854b549924cbd4652366bcc5be7691a1ebd847d7a5d9b6d542c6149972f903ad2d1d17daa1aef98d99a1052f89e5e8ced5236f925cd308b82b3552f5)
(b 141
(k 0x7caa51b2c423ab13ecf608579ac4fb3e5526f8972027ca1e7b3ecdf46d32bb1f2c1)
(b 121
(k 0x8933c1ed324393a568fa3892a448892149d1d4955fa1225a65465054248555b54b1067a253a7990a4a97620a7b1f4671c45928420a571e89e8a8ca4b9b4950913a8ca36a1532cd)
(b 111
(b 140
(k 0xb5bc43313f7885f9562bcfd174dd0f2d8ff3b48cf53e44ee5a799ea0997895c3f49c7f919f29b0999f9f28bc2c1b6a2968ab28455c64953ccfe8282165af1465058b89da24bf3cd434349b414fb13a5790a5099a5585c5474eb3e0af19f82665a5fa324aa0a84d2dea7b)
(k 0x1247b22d322968b26d3b40c1ecc22babd7e85b6c3a93e10e9b2143f27c2167e8b9ea7b25d32cd2c47084ed573f334f196a2e8883b9ec1d6468ba5a2189fa2d0b2bbc55e7ca06cf))
(k 0x2240674c8eab9449e6cd1a48d214914744c80f679b5532449f70f2e55e6081ed330f3ed763cd7e9533cb12ac2ad1d6a857a641ec7d279124ba36ab669b6026a14b96aafc3e54d6a8cd609beab06d6a9b64c8c26faee321e25f9833f24c6122d0337c0f6f159c7f6a9b649a06bb091d9d32264cf2fc619f98281abe1e9f))))))
(b 178
(b 124
(k 0x44ab421e81549123e4f556b54cd0f1336325395e6f9ae1aef92b47f43c788ee6bc650377aac08154d4d2d1fd3b445f242d352a50d2b5dedd)
(b 132
(k 0x82aacb92bc850ad4c8fe4983ec64933755643cad27d5e13e7f2f572f9082c2d5645818532db5697a4284cc15114d54ef1045a655e8592a8c84153aa95e95af5)
(b 140
(b 112
(k 0x993c5234150f4048790a8594e8292a56820513397abbcfb077205de569a6859b69384c9fcf54a9ae46c4315d0f49d4ef9)
(k 0x1532f4f938501254fb3bc3e50a789ea6e9726d91a21eef3ecf93c55aa714e10b1949d5a32a5a42c8129d057aa1e809ba13578a727d244793841f5c292a74375268593a652028788dcd545585ba4095a85778dd29c274fa4dc152d23285a4ee10ef9aa0a859324e9c240994498f62a4ee2b8be3fa4e416161ba2f9da15f2ab))
(k 0x15a7d2c42b63282a75013e4954348d03b95dde26aef3e61a10b3bab60aaf2f496a0a509f24b4d743c2055a6bbe5013ed5e5e97253b6cdd))))
(b 164
(k 0x57a9cbf6aab435cef579625da825e94f0130496a0e929a6a5895494d3549370f0852bd322a50f36d1d539f660b3446d4207727d0f5d95a5fd0cd3027e86715dc85455850a5885d6429fd0d2736d4502fd0abb2ae864d9b72d4e9452843127c9352cd304faed0aa5a424a8284bad5a2937432969da8a98a7e93a3adb5384fc94930776f952a5a1f4343582dd)
(k 0x1ba82a1e5c95a515154152d49d0f5395ed520a6ea4ecd0474ee9f234ab8ca1ec12ec36d526ba32a384b6eebd4663a5dc8b2bcad51c9b82bd42868a8aa32929ae2328d926a8916dd6099e57a0a15a6ea6ca946c8da4c9ca8e82bd44e67653a624da37190574050a8d8af2b4ab37536609262848524c7754d0daaef))))
(b 124
(b 175
(b 161
(k 0x1430db83b2caf22c5fc6d0f10f928278be3bd0d1942515435ba2351115183a229ca86ac91d4b543535599094ba2b75b6a9)
(b 164
(k 0x11da18957e912cb11d6b890b7d4565828d4edf334897ed046b95b2d14366a4a45c3c131a0b7ccd93a0e5489297f3141dea8682fe5a9d49437e969397f211530fa1854913790bf1849519477658a728d252349554d0dfadd)
(k 0x2fd7a6abf4419526fa371949c37e228aa3a515154963286b744a59a4742fd9a56c45592ac979691d2a63223b07424a1bf49712a5142757642a4b2d25e228c86d8e32d5bc7751c977eaa5baf5)))
(b 131
(k 0x38aaca351ccd475be3346e9f63dcfd4718c255ba53c3d4b4322c13f51b7ca55397e61cc42557e0fe38b354e58a5b1f11f6692a6194614711538428eacd384c32ae5a8c854cd4b3830d96871111aa54ec8b23688a4e45b6dbaf504fe76db295568e97e459e6518a0a8c7b4e53323451c750f6f88dc952d215490ea54a2c4fcea8aa3a0636542a94a3071a5a668e8ba87a365eb7dbaf1)
(k 0x20c29e22559525f84fd0654c6414f1d8d9530f48daaeb36cd714a3742554a429566d93e6b9bb0f24c0e2a55faf4f6538a74ed114b51f2bcdb27d5285849b551f2626da3ea727c05b44afd4a7aaf4355267aa76dd098bd4c36ab5e36f90877c91a8e9c28c9e27987b3cccd2a4f95e8b19f2a34747b235ae12654c3c5163a55a1651a2e5ebc4519260e3254d48555a3a0ee7154bcdbadf)))
(b 167
(k 0xa9889625f9bea31323d94a0b66bc7c775263653a764d9bebb1be52a7653a5a54af649a4e223674b4df24cb90893d936a5a593762c573d41327129d271f4349b0555f99e4c90a4994ea58db344dd5b52952b3884d9ca76fa4e2a2969ea7b424a717e7aa6c2eca6a937c6697e848df5395367a58a0a62548a632856717378fa1a3ba4ca3936868bbcb63e988418f48529e6ea517796a824da3293bd636d5)
(b 159
(k 0x40c972ec1733f24c9940d2d4463627ea33cc8727ca76f84ccfd0329cff3ccb93c552cd)
(b 164
(k 0x16d0310a53850b34bf4bb2c8b264d508eaecfa4594a5f8a0a84a32acb1274a75c9326ac6c36d4e4297e449325c9564eaa44752e519aa44956042a254ed51949b6ea0210aa32248f87a248da99136448b6a721d9adf)
(b 165
(k 0x1aab92365d94e6b817d4e4a93a51962b96ac74ab1125590a1c4ab5194a4c9624e83c97eb928c9b194836ab743fe86b393e4ba3e264712253b2848b0794aa5a4c89d284996ea331b5c84ccb48325a10abf244999f8dd539434349c14eee78ade4451d6da3f1b65b34ad)
(k 0x7b2649767a92288d251aecab3744c976a522cbf22e2753252956539625fae42d8992ad172153520aa72749fa2ea36a8b5c154745d4d4d43c92265c7576df)))))))⟩,
⟨(b 175
(b 160
(b 146
(k 0x14e38b1a5510d4d94e929f4950f75092b514e48da1a4be4a5388da750d9ca62db07105672448aa9c47d25d0d4692a92b044a8db5551f53531388b0c7d315a5255454d44a1a1649b3454329)
(k 0xaac1d313e5251a6a591aa38d273cbd1f42ca39a67389da7cd351ca18c92a27d473dc51da31b3ac9534e971d08db4e3e8c94951565959623354d254b198c1441cdb51e968c9d214b83ce5195362e49616828d736d2539d0d97d6424adb44902a391f2860a649628686d9368b27c7d234c12754d202a16894b4ed670fe8d96635d5daf29))
(b 167
(b 141
(k 0x5353c4a61a60cad4b4bd0b0ed1b1ba8692e3fa6c3050d9da969784bb051ba790d3450521a68d3453b06ae6b)
(k 0x49c20b2b36e8e8d9a64bdca25b4749d1b6edcd0d03b808b683a8e4da5a26d6762c530ece55ce4e9f14d68925355053454d7b84adaa773752a465254ac8125d82136d1354d336cc10dba2a4aa7b74d61d26db94cd27c8d344975bd2c5160ea7a3693a76958db02ca7cad27598430ba6725c7f14b4169eb3aae4f4d8276f6c5ced5b655275cd2f14d6899a6ea1a60d3cd723))
(b 159
(k 0x5552b4351d02fd563a21a56237554ad194b54d4154b04f729663f8b74744b444b63a94a964752952da28588d2e49f82b341018eb9d45aa848d564a24b3b53d17515470a6a7499aac9d4b55da24a8596aaadafea7cec5493ec39cb4755e1add)
(k 0x46e0a8925c95514e5375253352d1258d9824ab9c36e8a669475b889e661a8298291ba42061a0c1a3a0ad5095c6c9b8e9f682a9a1634f4347d3068ed102be5b3916a9e8da4adb44834b6d4746d252552e29a8934c27b6117d1222542a3b450b0a5ca5169794285b6e020cb0d0b09432f8ea9a98b45394b452e5e9195b86a168db6c53e5ea5ab67da9aa8a5260c95baf7))))
(b 167
(b 98
(k 0x24cfe3b0937b94e13e4490d5e4886e9a24f3fa6c9d0b94864e278fe5084b65686b55d24b874a74911fd276eb941ee4f9180fce7231fd4719c69395372349521c6f6d839ae47f3ac6f21c07e731c55e3f93da224ed13dc91255bab306d8dd3a09d4d374aa3392e154dd275ee05190a74553f872bdd5743d1b3741cda2538aa318de4bd2c4dcde1f88a959a67297231c9c9206a51054cd0a497394b934d226b)
(b 186
(k 0x4ad12729ba127a59ad0b26d2b2ccdf2d1fc26d0e449426092ae30c14486b4891a408aa4282ca516db75054eb1427d121bc6b1a47f13d3a1ace11449548902b910a70a1a409ee4a9820d228a24951653a0697b982f1345453f4cd1359cc354ed5)
(b 197
(k 0x4dceca593685a364348cb906ea46e925daa10d0b0c54e8865b0bc9b0ed23ab9728dcac48d36968fa4698a549729304d8ec669ba36319727f2e61c27310c5b87a563782655d731ee9b919721027b974dd46cc53842bdb6951dacc36eae939c61b69aa9c5392293b750d6a8c14e49121a92b74f749d3562848a75726b1aa969ee68a1a4351b1316abdebe254db2de96126f746c632dc871ae46e5)
(b 208
(k 0x9174a96538d27b8913e9032d1d2e314c7f1663f826edb6e9c53a2747f48ae42554b389ee348204533952cf7538fe0e191a1e89b6d2b2544d8d677028915526e93f0d48b5410d95a4471218e54e8913f942409370bc6506f1db6d0f26d66af)
(b 219
(k 0x959125b26c3b21eb393627cdd2e51b3a523959024305b0dc67ab97287a4c2bcb67f0a5d3e568387f91b942d8fe1b92237aae468dd21492a44f7629ca0448dc7f6ba75726b21613a5b26c899593348dca8787ba9c8543d268d95713cb11236aa9c9b43cd62b)
(k 0x12baba6e5984dacd2b3e8a672cb4b2a6a82aba489d2e304f599528d9cab90f74e90a869c26087bbc44b5b73744d2b33442c354e05f2b26c77136869ace548b544b5122184e9ca44b565685a6e0712249e8716c5f1446f59a36af))))))
(b 159
(b 112
(k 0x33c6896641c042345669bb49939426b2b3945669a241c4a95c912a393ecd)
(k 0x11713b35a1659c9c13b9896cf153952599f46889d2052e28a1e0eea76688922e959ca9727c5743c86b740c735ada165493ecd96849da22bc04e91fca59923f9d2ed07495d4e4fb34144654e94e66a4a869224a952508fedd9da2c225573a44f548864f8ae508aa598d63f84f0898d893c6d1737a0a8b4eae4929c264a0a14782a9d9a5991b124f71fd074ec459ba59aaa9599b2743da299))
(b 155
(k 0x11f80d14514957e9f678a0a57add2711258d172249751c969124bc8dfa99a3e9585a63e96c9caf4cce97da030d139689ce24f3b47d256e8897899257a0210164cec916046725c7f5252738caf7ec6c4055e8ea0a29c8928eaf255016a8224994bc6ca1474d52bda2435454d52511b8fb45baf7)
(b 179
(b 166
(k 0x93c0536e14b4950911553643d01579e3351373c55b4666a4fa629ea3e34a5a2250f91932db024536e14f51f4b459d36db80a3a8287747d1976b4c25b614e5316d9dadd)
(k 0xff3b2bcfb35d2b314d50896092a708709dd1f22cb752e0282ba42bd1282a6a8784d4aecd36d238d82a95ecd5b92e25d8215e8935448d36cd2c49970bc43b8773a47f325399daca5891a6e94b34c9f43ce91fe3e3c58a0ee94a1c8133c3badc8d254c13855eed))
(b 183
(k 0x21ad11c2459524ad533846dced4b80ba505091d8dc24ba1a8d92387848c3426e4654932e166bc42930f47cc525ce9376a646ce34983fc6c9552d722e48943ce945c93548839d35322d3346c4e9367f5ed4b45e76ed)
(b 187
(k 0xcd0cd4284dd9b3b9abc4d13741ba9792a463766a57a9a73bdd01172535459da6e7188b52464abe3fae53728ec538e3a2b68b0b14598ac91fc8d272af9abb426c8b08d4d952af1ac93315da3f51d494db3851f415e27d8a9a6419abc6b2a4c522def0f)
(b 195
(k 0x21aaf38c9ca3a515339a95e0ff5f4de5e0aeb72569611a3ba1aaf22cc53761e8cbb52349c0ca57cd5456aa4a7682266ab92bd0d3549968891a6aaf25e709312266a82b54fb1328fb761ef7086a6d9a709ee43ced404f79a87bc949d30486a54853b5ba112d5919a6e9)
(k 0x35decb304da250a6da96579664b8b31669db84872654b87bc501272aea02a392e98868a2c5125cab9a2dd2bd3615b98a2c6da969b2bd075cc6a86a916513745fc5a9620a2d38525254dbadace1ef72b62b8869fc8915d36a987bc3c4353a7e90a6092add38566e9))))))))),
(b 112
(b 111
(b 155
(k 0x28a485257ec144566e7ea4a45850e1a9bc9cb53f53d455130a1d453f7ea432582b54db12530a1a09e8943497508a1a1c5964a7322d6a12588985156d82e759b18e69fa064f0a8c566e2531540c7392a574322c308ba86a2695a5ceed1)
(k 0x7ed2c8b34cb5759b73f26c22e463549b22d21219a30b3e4859ce0e69b22d132427bc2daa1130db4c4350c89284b56888d29d136dcac1b72b879a2a0a967385610d53b455282829e1ed55054b39d0534516105a193c95a9673a16d515b91a56a5b6d3703))
(b 119
(k 0x3d99a2f9065a8e644d1b4bcfc08fa9c15be4d9fa59c9b5a9a66d95243091ad53668c0c25c631cca72560a7b81f3116d93cc9125279fa83a7a86a5da2e52368b)
(b 107
(k 0x81a8cf9405930527adb42cd31ca86a1612b47994909ca46a25921f2fd435036d88da8ea325c1fb67435caf910d729f67b9cf2b3bb443e592a987ec1515494e7436070f)
(b 99
(k 0x15e467bcfd0f1252d54b3dce7b3a7e2d6464322c91892b9ca766a8e296a198c5aa86431ce1e45c0c40d6a399167bb952b0e752d2b29cc6298568d9ca59c1b6b51f8eea19cf033949e1237bcad4359d0f12aa195cd33940bc63818ae7739882a86b99b69508718e0a87a46b534c6a96a7394343d2339e06729dc86f9)
(k 0x1013bad4f70776688d8fcb5133b998c959dda2971ce04f89a46d10fd539a224631c34f15a84110c4b2740309cee8324664a56a1a4e5080d8fd6a7282086cf748d3f1a2e53b9cd2edf02d6563b90d2e20a5a90cb77585ac3501729a66d8ae8b)))))
(b 106
(b 111
(k 0x42c952dce728cdd4142148bb29ce8e92a719fa4b872bf4c513c9b828e622ce53f5234ccd324c9b1ce2ad5206399ee12381a16bf394b77ea122fc4757f0344d1695b6c0823f7e9a61ca736d9164983ca224b8d70d3ed214550512b3aa2d8ad1)
(b 119
(k 0x35b6c206a91ad1b48db6659ce5a89320c6b13c6d9267312635a2da25f26c22c9d1b5b65dc040bee524da213733b944163291a1a8e9ac936d936f9054b6cd618c9b1ac8340ccb2d45d90635a4cce11d0145a8c24cd35da2a5ba1a629b273886cfc46d4798a1a9f9947d314a56894b0fd8ca4e8e8c6e522ca5c6db697)
(b 95
(b 120
(k 0x2a4cb4ad4306582a2237e2a73b74f11153f5be88a3a73a8cdb404a58a5cc52b46d2126f156f9d61fadf45596cd11d7c9d691a1e659be8088aa753d355213c4db2d4e76e89bb94eb32d1b4ace30a09a5fa7da421c62a71b7d9a730e50eca9329e26da3687a461950f082cc4827898c1cf273f4ca3b6f85f115a1a3a4c5fa719947ebc59619c06c3f3380cc9d3d23b7c373e4ee97)
(k 0x26c434e5174cb33916a30977299650d2346d01485376f917051373b8329dc9786a329e90690b44db))
(b 79
(k 0xfd36f937c8b32c295be10d4ad2edf689e24286d21536459b6b5103699ca07e52bf4dd39d153c4776f9f26d82fb4cdb3f4970f9689be6ea567754921081b9dfa8a9a6649cacd4ad36bb)
(b 87
(k 0x775191642b55ca759960f98ca0ae525d9a3e4206fd98a5699b95236dadcd107ea164d9d61337d1b11c3681952278972a4eb73881bf521475f2bb0df68a0a5d9b67596e2b94a459654350913c90a6684c148b36dcab5)
(k 0x8b0a37e9a2464b74344b8ce0bf8cd2cd68eb6df245aa4b52949b0cd8294665881b4cb50fd7c86fa06fd4559a40ccb394ce9b0fd7c8ce39cfd4ba02a929576458269b4cb2066590a6fa469b1dc7e96a971ac6e96a6da2d6e63))))))
(b 136
(b 119
(b 97
(k 0x47627050b5658b56fa3637d764308ed2c3b6fac675a66918278d87b6982874b8e98d2346d6a56a94db07665a669095a899168da4cf914355912434fd464612251d52cd28d90d2b526224a36488ea4a89a669ea248c9963195a7d844b2c4f46e3b4316393a4299c356a4949fa4e569f299a270546d15079a8c74a5a3aa0a7b114a5b6e5)
(k 0x35a747932ce52a4631ec1969d308f654905245b23e4271cacb8d99cad0d32a4e520cc92d522152db1ac7b11cb54e93c14346d92a53941934b31aa63a1cadb24cb57c99623c1be6346d92a5274db6686d96ae534d5a731a65a99249844d6a898d95a8b))
(b 111
(k 0x9d0e5378c65a9968521635886819cab18728ee3dcfd3a22313415032a458e0e81912e54293c85a06226b52346b42e7e06fa5a14a12d47772a2c4752572a42869167318a858c638a0e4680dcac8b44d0b9084ad0d71a4ab541c58b2239d0cdb4453152dca97)
(b 107
(k 0x970fd25dd6819161fa41a064f729f2b124c431cc6311b4ea1e7c8c213a8eb75254f4fd088b6d1d27be4e7428465f24f1b6dd32d0f2741fb11465f28788ca751d6e9dce624c7304199a3639aa689cc4f93144adf2db1f295a3698a66719dd2ebb)
(b 116
(k 0x476e63ba5c18ce54ba364880c71d43d4b43434e51dce6df09da1a7e21ac6919d6cb12b72a2cf9125435052ac8720a732248b485be26e672746f87631a5c8b729632248b1cc8f3344ace33ba1a90a5d9693)
(k 0x8ea14833ac4c4ce418d63188e90465545193f4a139b7cc536c3981cceecb314eb44d2e8186ac3cdd335267caac8b28c3ad1609e6fac68d8ee459d69741a06659313accb274829ba89a568b58cb19ca3b9d697499f2b1)))))
(b 111
k0
(b 130
(b 119
(k 0x274db414e10d63c976708275f2db4b936c53f4cd0cd2354a25d764a89e4db9c0c67310518e961da5c4f6f86713d36b5012f7b3662646a028d93adb8296a8b)
(b 116
(k 0x22ce5018e0b435291e8690e5b8a616f1b1950d18442a2cfd33428c26299161d8c6970824e8ee869cd26df3e413ce602631a143193d1b0ac5d88198ce524c49c8d0a4308993cc68b04749f433192623a86d14fd91916736f80cf1d4359a853f5050657e8829dd4b48d3b669a6737c9c29b)
(k 0x46c9d54b9c46c8651839c750525ca30dd4b9ce39a4dbe629d67281e5bb1d31409edb6e9ee9d0858ea328db9cfd13a4a90346dce719b67e9ee7354aec8b04bb753a1b6f918d031ce72a066f90d522670539d233ace14599ab7)))
(k 0x354db32c9b5049543cf7035a74cd2ac8b5c9625090b05))))))⟩⟩⟩,
⟨⟨⟨(b 136
(b 175
(b 159
(k 0x25e47b2d1b294c537cbb2bc434fd579a6559625da323258aa90d35894a4193e6f97621a9799a44b2d728395e7f2b423a87926b56f98a5787ead55a434c92ecfd549cc20ead37d1b5aa566e9465398a579520a915b352b4744f29c7ec1c33456338ee6ea571b365728b)
(b 161
(k 0x1b645abc9b4441fe570750cd909b5799a1592619b6f4ad2f45c6c16aa7669b64694245850c936c9fd1b3d5075cb2c2370d254c52ed924999655833c347921aaf32cab314bb6d942a9)
(k 0x56b4d1d49cb50a98e96a459466995a04daeccecb255292acad6695e13d6f2b4a0a7aac8ada3a4e9dc351d032ad4ba2393e56b2ca3972578b927cb52bcd7398b199ab92d4af45c6dfae505063a66c6d165685db4c14d4a468de239426c9fc4f27c9b1728b2b596f5)))
(b 181
(k 0x2a2ac9ce1aaf32d1d093669f62bc24ce65095f054851d454c96f952ef2b4fd14b5447f284af324a9049ad5be3d99654a5cad8281235a9cd3e49b7c57aa52f2b44fe3ab2a5a5785f98a1a0f698c151d46e92977ebac24e9350d4752dbe2bc935495a126ab2b44b952569b42d4ab4d92e4f8f654a441b70d4d95a698f66fabce610d50abcb124c242e15a9423c92a5194e61976334552d486cb4e155a6cfef9)
(b 187
(b 97
(b 167
(k 0x16a648fd484a157ae6488b149b94959ca3694f57d9248a8ea5a3249aa400d896dbaf93dca548f661926a585364f5f1ec3dbd51d00e25a4e0db0c7124c2f24b06d3d9395e90b94eeb9)
(b 165
(k 0x1411152be82ac92697a3a7182bcba8388a3ee515eb9857dca472bcee138e644a3e1924b14c2b4f888975152bc7b0ac4708964c7516b9)
(k 0x10552428e7f11544455ba2c6ab57aba88993411519fc7449ceeafa1a9095e649af4714b8ea8e524c54352f0a4abc933bd1d3f82a4e83bace317257895986772249f2bdd66e87ed0d191a47722cd324cdb47ca19a6499b68fc5420d6a8f91671a223751f27c775cc9c1dc75a08b545abdcafb)))
(k 0x256c92d4934fc8a92b0c32e9c2a9ae4cb3ac932c60aef49c0ee49ae63a222a3414a727c8915966a0a9dad49ea5ea099a51a7644a0aaf2c49f96aaea82a8a2a539631d72bf4498e524d1936c47d47275c8b908313cb92358695b6cdf384eb578831b491234e10ba61abd6afb1417da224f96a65936539d658830d5efd3ec6d1ec893842bdf72b0fb57b340ae837e99b1d37572f5))
(b 161
k0
(b 193
(k 0x43506568f2658b7a0c932e4ad62c9ea8f0d4cd4104758c9f5c9865d88656b2dfa94b943ecfd72bd50b3844487db346fd1d4d52dfa62a1aeb03b9fa49b947e926df16f7ea9a7b558a4b7dc2a995a858b3b7cb92b4d975be42bd1532ce17d9d62e458d6a6195a6e89ba5b593ee1ae50e55689e9f6b2ad59aeb385fa8b)
(k 0x57d0d35c7722c238db194775c97667b2cc91521571509e86bf4b572916334fd38d96fb2b50738420dca958e63192656a16a2bd42be0a0e557c154152c6fc742bdbe8ca8265a97477ea1aeb))))))
(b 142
(b 91
(k 0x12b0379aa4255d6819ea3d596b10d57e92e354db2560651ab4cd022c6cb1508e13ac19b0538636f31e59213f82b34e17e895c14ef4cc0dacd4360a28ce11e5de6b94e659f678c6db6b90cd284ef384e3134852a60a7d9e26d9ea4b95a758db43487254eb25a889ae82bd606174eb254e136e1eaf)
(b 97
(k 0x1eceb055abe4e8798adf156629ae70aa424eaf2ad0b3349670857c0c792ace154ab4126f140cc3669c2cb)
(k 0x26c1e70f539d6a924c6d97e4d8db5c98a5895644926ef35c6db2c6282255e5c956a97789b2ad0d3ad5a6b9be12aaf37cc30957c9a67eaa4a10a9869f23d9869595670ab4eb29493879cc778db2ac2ad4e4a9be93abd366b98a5894a49870ac4bf65a067586d92c146f36295e20a9d0964eb6ce3485de7e8db65c6d727f)))
(b 130
(b 175
(k 0x405ae8284dc6c8b3cd6a6eb941516e9cde62e8673f52a9493e57a1e4597e8689f3cc21a734b4f36da0a8dabcdd314bb77aa429edd45a8a0796ec6d29415eaa58ce869c62369598a96a2c7912e86a0a4d8cedd798279baa909e9492a8b073b7a5697b0ea3c6ddeb90b5395065285aa5d265f8cd5c8254ef5799c732ecc53ccdd5483750d6693a4692a7e96ab943c5c90d4c60a53a1e7299e6fabcc52fd16eb)
(b 181
(k 0x1069f14186a0a8b46c4f849c34e12bd2e17ea738446d3e4aabcc3374242e14351b66ad536236bb54be41477c926b56f9523f87996a4324ca946cc52fd16eb)
(k 0x116af4b51921cd73750d384e316a2bc874650527cd7374791ecb93850d037d869525dca335d680a1a709ba8b26dfb2705a9ba9b7e94a778f6499be7589f16a82a6e4f81dd366fa8c9f6e9c2fd314ef5c8b515e232795492675875926e55a9ba3941ddca79b749f5cbf4c54b886bbc17ed772851a7657a4a82b956a07f5192add41441519668891e53b6eb94e3384eb5cbf5171b)))
(k 0x7ec0c20c9b69881a2c7f42b34b910325dca24c9b475965c9f2b5079b7ca91cce56683f526cb3cc732a52e4d9727caec43552152ef39482ab4d326cdf0a9a9a368684fbedbf0f398df26cf9066ad636b91ecfe1cab50fd41daa66a7ead2a4df404549be7ec3c16ab966a0287c6d162d4435fad72ac16b0d7dc3c67c152eaf)))),
(b 116
(b 157
(b 147
(k 0x1271ce82a3a202b93ac9e1d91649d2d0d4945ad8358d2524e8e436568da4e9dc3c4361e8e9122bd055151d159ba0fd36a8a3f49c93a58650cadd2249721f052bd3723)
(k 0x18aa59c6a2a1ef932c57bac8b15e7e9c6475e24498a4dc8c629da90a8a459fa86887cad2522cfd48426e1f0d81b743adba9591d4ac83a32958d48ca5739a58b93e5454ace322e6e14eeb4e5034ac7cc361e13acf1c4a7156f138c073288fdf24ba6e46d5))
(b 181
(b 147
(k 0xe74050d494f114939c864990e608af4151d71892bc5050af219ba9b255ee68c8c91a7aa598271a8e8e90526dee7d9a24ac0c15f0d67a0a19501538e260816d4f0d1c4f10fd4d54e57a4b3164bac59e1a6091929dee4d9c6f9)
(k 0x819faaf4ec9332ca14e4f738c75bc41ae86acf037e996833842b685bf4eb19906658468cde270a5c325d681a5645a766295e71aa43c5af1b0836a95e1a26d0d538cca7898a8333ece4d9d6f9))
(b 193
(k 0x28a91916df46d093c46f8d781996499065c9d66ebf4f9057e726d515f2819ba09b83be501376460e29d10d630ec8324c5ca0a49d2d0309b90a8a8294f23033539ca4da2dbe65bdc4ddf26e9168684aef681c6dae65bb412ee57e9d61aaeb3b60e47cf78d9c23ac8b40cd729d236f882a3eab284a71726fa06890edf2d1)
(b 97
(k 0x9b5cbdcd13ac41df2ed0df3ae0e14cb926ceb91bf423ee56a916649c6469312e4d538ce547da220d9620daf3309cb2cd137d060a637b7e4623ecf7c84d9a2c922ccb5cc6c6fa0a46976459ca1fa91a56336b99703)
(b 73
(k 0xe51267ea46df2a4d13b41bdaa769a2f904094e7e9c6d57c9ae14b7cb3dda64ccc6b9127e82bd5650936b954cc533dda6e9f28f9ee08976ae4f73e52368c6c418d748d912a5fa1fae33de3638cc947d470e764b75be4ad2313df303)
(b 61
(k 0x651ccb97b9c6df05ca85ee7e91a76952f93ac1aea9769ca7b9c61eed55bce538d4b7cccc48dee0f1bda9eb976a3e729f2053de2ed5ca46d7224a5be5c61127cb95a31b06ba0dfa0ed57b5c832a6360ddb3c8ce535d6f16f91952a5cad476f96f52d3147c9b38df303)
(b 49
(k 0x48deedf234af2a4d13b41facb9ca0e7bccceb050d2ca920d237e8dd6fc0c0af80b9dc67e9e27b903345ba0a928672578de68ae50347ddb1b090bdd196f9da212d1514ed7c8cf344f938d0d22d23324f799868a0b23474ed2a52532c8b35e061a2df0f9689bf4b32c06d4492250ae4c576a0668b5e376f)
(k 0x91972df0d6f93b4eb112769c6649ef331234adbe579ae54917030e36f9da1f34b395a21dab91cd03345af1b))))))))
(b 95
(b 181
(k 0x304dd2ecd105b999f2e3324548a5aa5377ca5664a468db147594e7e9427882554e28e2c8711ae17cb547e8d552db29586baad061ab2b2ed4b74892a638b7c873cad4b0e795d9d524dc0c156d138873aa4e1469e2296d1538819aaf7385236b936df)
(b 141
(k 0x206df1037e868945be6c9e2769f6673841eed5509b2789c21aa9d39cf3374c106d4eb85be76c9ca9)
(k 0xdc29daa6498276c9c06d81aa5b20e953c75aa12ac9354c13f5ba0c5548a76f47cb707cadd4246c9da34b03ddaa6288eb551f68be50b3ae4e11d6abe4dd395d33719c1d2bb305ba26ca73f46714e3c93a55ba4c16a9c63acb73f51b38429e3a708cef968c8c469ba74840a35827294e206e93dd764451d38cfb2a46711d50953032e5a2cb)))
(b 130
(k 0x46b9ce50fd469c2829daa4a2221ad13f4ed57976eb1ae85a1e1a2810e75d92add08939e1e68a34f38182354e578acc14dcbb254e575aa42358a4a9ee09ea9444df2bce168916b9)
(b 102
(k 0xa73441b48d769aa7e9c60da469be348de40be4831aa5bbada2cf3dcd7042dbaf76a9ae67982194e51548d1097589e39906cf35da2ab06d5d91a679823e4eb40d4b689c26baa4299ee799b246844b5cf1609033aca933da2cb0ed2bc893c5ae9ba32919164a996b9)
(b 172
(b 110
(k 0x21e6aa9d0b4652339c39e16cb3dcc10e55ca46819f20a784b7cd52e5030df989c4be22582d1060c94d146d4b255be17606dd)
(k 0x85a54dd3e420aafbe54e689ba81826ef953cc4f1879368748c35d3a5d94ecb1f235a9675a664b881b74f16086936576579c24cdaea90d72edb24a95e09734ac48d68996b91a216c76bace948cf9589c64d81d75976a34d71b4d5539221f2ed48ceb0df6e91665ba53a07ef925d051b48b35d5ecf))
(b 179
(k 0xcb099b5556659ba5da06f70bb78a2a86a0670b64cf0cb1a5760d3236a9c257898a4ad5474e7454e12be1e45ba42951a6c88d55a665798a5d84ec450f22caf4ccc567936ed)
(b 186
(k 0x1554e559ee7193ad535ccb374cf081aa5b23e5c64d93abb3cc46976659ae70b048192a93a3617d4e7b881a750f38d1b3dcc155b4467887906c540c09593be50e81a9cd733d4b6a83e58a8d35d8211b0f46ce532d0325443df246a9c37e1e6ea6e8d9ca52d3743df260996ab35da25b)
(k 0x37ce9439727599e7097681b54f30414aaa76a9965db64222eb6792a5d98aed15665b042052e5d91a759966098a4a832be4cb5387cb3ce53dc873ece130556d1))))))))⟩,
⟨(b 187
(b 125
(k 0x2e5792bcef15f5c9530d355490ec1c66e878878ce4bafc7c3d5de3ea4e8f9aa5ca6c444ef244a11e52d11a2ba651f5d8fb5ed5f15f7e91a2ba6556081889323b15f4192e4c91240aac4450f3bd371da355e05f279375f35d1f49caccdd72db)
(b 165
(b 189
(k 0x9ec452d4ed5b54c2665a768a2cd6229285ecd5f75f)
(k 0x77c966a90dbd274e51d5055b09f5c9c626aab484fb779321732d38e3a2655f0bce33bca72e4bb4ec2bdfa9d9de2ec99969c41d6222adde4d5f67096c57d725397677a771d3bde43bc4f1dd569d9ba6994e518ab3ed112655e58c1f9de3335127d7d7749d3b56d720f2779724ba8d7a9b013e76995d94d13d88a652d2055e027cb6be9907b1debe6bc75093ed72222bb2e5dedb))
(b 95
(b 189
(k 0x3f6b6bd272a49f6bb2be368ae3f53548576851dc19ef60cebd3691e0cab12b8ee27c3f61e4f96c299dd7759111a08facc9721c4bb565de176ef356a616cbd19d9e70d1417a3b3b8ae5c8ce99)
(k 0x176ef4442f38cb9176779731d0375c8760d8a6779c451f46968fa2c5c62f51d5c82dcd5470c12da3ac5d7d5377a2426622afaa62eb3757daaa397226b5f51ddf0d01dede96a641dcfa7d933115d8afa8e1423b1dedebb7787712d7b06c2b16d72db))
(k 0x8fb4d624e99251982259526d89927c775d8753249f03f27cb64cb4c519564ca5a77b6d5e0eeab2652738d1936c265b64d9aa4faecd308f5593e4091a4c88696c1b33c99425a654855bed2d2648d425b6af179790db0ec9b559024f962ef34ca3069aad36259629908796ca19a95f4c93a4091a6793e47d0d57d920ef0d26da61564c99f0d235094052d6dabcaf53))))
(b 181
(b 147
(k 0x2bc7e1a576588992eca9474b13d9823f5272a556474fd2bca14a4475fabb2ac192a35e91a40963352bd9c69869a9d467091a13782b24774c942948b3c749947d623248d11d3ba6ea1a65295d9822127e9a6af3ec69304ef215567f1458fa867ea6a608da8c87ea0b6f59cfb4741debe9bad6b1c7c4d66e7dd0d215da1a93)
(b 107
(k 0x1dec94d4fd2f71f029b268632a1a8f828ceebd284e3254215c64ca32bb2bc5f530c171a3a969fe469ba6a956355195151d9a85d97c772ac8d77a4c4649941d1a77a3ac3)
(k 0x849568c9767693538d1936d0d2bd4c1827fb3a92578ee71858a643b95658b54ad1faafc79b61dc43176933047f36dde0afa19263769c286d51ba1a94a3b6714935562609766d95a0b70957e3eb635489434992bc579d9ecc30577798e5e8fe3e87b19a8e8fe3da5abb2b53226b0d4247b34c8d3ec4f612869fa96b3c3f9a63b8f6284c93f52d2ba655e0a15dbbcad47c15db66494242a65869b)))
(b 193
(b 147
(k 0x1dd5e31a8c0bdfa6987e9926e5e92e69aac224692c4dd2bd466984b6127723cd35598246977532e41ed321d94e518ee608389dc7b5589b2741304cbf43670936770fd075c9627f29658abe9b876609565c82adfa715142f3b509274ee93)
(b 179
(k 0x17729176219273730cad0a4cdd2d5d95a7d54c212ab3b9c260a3e4d95a61b5455aa6698c64f84466ed927d292529bc24fe1679bb6586af15fa4a522978f3ad5e5d95a61884b6c42692b3a82fd4b66e29a96c26a699)
(k 0xa29d4e32ad2d33ce11826c9c23ba8a84b54385b284abc3f40a4985e3f8892ac772b4bb24c6e06eaf24c5f2c4ad1fcdbc7a64448ee4b8feb90ee09991abc388eeb93f95a3f52d354ad6197aa98f52ac7f0c6558f6af03babdea2983de3cfe99111479326ab0c558963fae6969b)))
(b 157
(k 0x14550c57016dde5755946609764c95e5c9b73b10cc30ab9d9728faee1df452f55b2e41dd567797a5ccecadb38bb057559de4294e31d7cad61a6c930a1a2a5a219de9b814f17373bc8518d8617b1f57c55b16ef4452d49aa424f0ea1a762bece6195aa988eac4af2ecc15457b4853b11d58d9cc377886c8551187a1a772d446bf0b)
(b 211
(b 125
k0
(b 121
(k 0x6f9fea3abf793bc995ec77952a18a93b8a69326c4f83bde43bdbcff3d81fabe993bd36bbbd4779aa8c93692a0a1de6fa8c9f1eca92e5da4c8519ecab33c9b2a49da6e997e8f53bc49aa477a6cdf2e61367)
(k 0x2ac2f25a3885e5792e4c8ae7b2b42adea5b1de578969d952c592e3f81e93e2f8ae371622b99c7795e4c9727f3da242a4653f4931b83e1f87b07d9d2f91e0ef849eced14c4b3f92e172ed2a47f135558ff0938c973bd9c24d524c8993f55e4dd727ab6c2b95e5381d9de67559761097a9da25aacfe4b9729b)))
(k 0x475735b071a4e3ea9424ef1da84884cd49f264a9a9a86bdb7c1267a936b3c8cbd16d1fad877bb4ab424af85877d9c19cee778be933f5375488ebd4366ce07ecdece572d9b6968373b5ac1dcefc5aa621aa4515213f4ae3fabe4ca5a173237aa6edec7)))))),
(b 146
(b 144
(k 0x103495271454eba4a29229694e9b8a724527358654952d43843a74a725c935bbe4950f998aba81acaaca7a93a368ba16207453e50b46c8d9f33d09b538c32d3281564681a3f4542cd146d420ba24ae50125c22e467c9552d2464af7)
(b 136
(k 0x2e67da071b15192a7a25b375149b4384ae4e3fcf556276a6cf5033261af902a9fd5643a1a0ca874347d64a06ef059d8df28ea2e89a167da0e59606032cf6aa3bbe51d4364e24e9f1ccbd029be5727f0532aa7a8b9dbac1a63a1128f9a565167a8aca959ca55928ef09baccbd4d3e5252e67af7)
(b 192
(k 0x71808435f3014f5652dcc23ebf47e9f27590e913bcf7145395674ddfa48ce53bc5969e9dac6f93ed0340527869567586746d2b26dee5509b919ca12fb2a070d7ca168d9d68e9de85)
(k 0x33956f6f73951b44d3b62446dde759f2c92f43a61a8da3e89bf41d7015949691a4daaa28a8af98683a4cb45059c8dd29da3699a4eaac35377ea1442a3a214749ee93992469561a09b9d9fc55676a2b94fb14d8682ce469b4068a9bba5fa95))))
(b 144
(b 167
(k 0x1fc934ac0eeaf10ca72447f4fc2c21d6e398ce278fe4fa364b92a50b940e64f568ce24e9519cfe0e995d3cd34ece558d0eb30913392a3b9a25b90e2794e0a27721cd323443a24b9578156c65109f28972af12491344873fa6c93af2539a64ed275e5727288714c7f19e6e6b)
(k 0x12912b87b850d4752d3951b25c52e368591a5095e4abd49192e9ba368791b0915695f0b53dc28e94ef112f508b1acd0191a1e0934bac74722d378d84bd1c22d2eb945d0f53ce93849f1d287c8e5653d0f40616f7))
(b 136
(b 167
(b 99
(k 0x27acc610af8d89e5e8fe85a5681a1e898e154c874ac6b9390ca10e13f8d6438e6206b1ced132782721c93124bd34c124ba35ae4ce89)
(k 0x729fd2eb10fa498e52cd0e1ca972e4b327eaa652b42ad3e24e36279d65690e5ca76959272ad1b1748772849e9f5519d3b359dc2770b4f92695875ae4a14852d7292725c7f0c6439569b89e67598532ccad24c9735a24aba6e29ac940ce5a7a5229867394771fec617ae52b46b9da270d))
(b 90
(k 0x7da368e97282b950324aa6a1611d2ed5636f538491a8e87aa69b956b190ea59c299a26858a699d4b51caf44d6343c9db2443916bd8dbbc158c6458e60bd9dc0cc91fcafbea2649d032ccc92bcbd138bd3954b12cc92bc7f2cec61fc9714c2b1acb322d72eb12b97a8e8da168eac625f1d4954d394b9298693850d4945ca5672a1697cf47d93891bbce50b377824f16ef8da074742c588d23ecaccef7)
(k 0x3fbbcbd27c631cc7724c6b0b17a9563e9c650a26859c21623fd5493a56459dcb31aca114b7aa5685966653247d435d64950b1f4558eea153493a1e85a3a09386c6d23236e542d4db1995ee9726c869c67aa060fa868bc93a76a695e859ddd67093612f3bb94b31ad0b27a3ea6deead)))
(b 140
(b 152
(k 0x1d285ab4972252b10b87a9e8dbdc9191215e48c8d5a4fbbcfb0b34ed0d42e4689a1e93a568da4a7ec0426e9a90a920fe9b2a8fa0c29b2cc4b1fc219663f92f233490e498a69c4692747d10e4b8fe59936550fa9155821a6d3ef9)
(b 112
(k 0x22e9b3948b43c3b96e1ca9f2cc6a2891248cd734d2d4dbe4ac9169582ad353e85843a6d0b225a621a554f505255caad14d9ea1672a4639448d1685bdd293f6ca3e523434b1b964b01)
(k 0x13d1956e17af9124e943c8b4ad034061a948771449b2dcc543c973d68a850857caca15685394f7534a280893ab50f0b3919ca4fbe5017ea5489a1672a3695a1e226ad43de2237232dc9b27c16632d3cce78a464daac3c492e57cc147ca0210635add050555b9123d52780a52749953a21b1d2ad2325)))
(b 137
(k 0x91be5374ed1342c42d5ea2a76359caab1c61949b7c9f71b10b4291692a32eb1d27b864be4eb3dce525e7ba7655929253f4e53acf14284ddd3013ec0feb94dbe4e33ad5f0d0e956a267583dca6ad43e168da564ecf73ad1744d1b48e02e1)
(k 0x789f31b48caf42c4bd56719e2778a7a6d0b4ddf240cf143c892e4e33ecef8dc14878af2251b77a667ea267da564ad7b1034d8ff3b44d637cc34276af80a2678a1e8d92e959fa7d84bd2d2b2bcb92f44da3695a6e25a26859fc9f7ca4ee1))))))⟩⟩,
⟨⟨(b 119
(b 136
(k 0x1be8da444bc4caf32c8b0974a810d12a95a8e62a4df52c8b40ccb1ad215186f90d5e6327428cb54e94a4b8a32d4a52bcab25c8b82849b7c8b899c40df31a5d4a8189e358e657a3425d5212f1340c7346e969ba462ad96bb14657992a58f24e8ab274c939916464cb0b59ca2d318d898ccc8b59d6332d5b4644d53183d2c0a70718e964187645c9d2ee5)
(k 0x8d244a31b69d4dc4eb2c810d351a2ca124c7e89718ca922d2a409767693a7088b7b8a34f48d274e54358a296a52a4bb26dce2669746ce50919cd3a4d856318ce09e31b952edf4dc8b5ab2434d16b9a96395ee9ba4659dce6d8df48d294cd094eca946d134dc04f64b7e0a9bb956aaf))
(b 131
(b 106
(k 0x266b71a244a4660976669069882d6b288bad3386cac9b0c641b94c559c571a250863698ac98c6b3ed1d1cdfa2fccd454fd304318cebb8583eda32b4649b039b465690a4699c356b03089689463750338d823999a26239c0d762b26540c5b1bc918b686a561b8e648c711cc5b9ab7d6a93)
(k 0x40cab2c44453a71a06588ab5d952458c672847542919be549069dcac3991654c0c5724d6ad12061c6a92d52639828dbe937890324d76c1))
(b 147
(b 112
(k 0x29ca587e40d4b87a760fe46fd49c8b1233d9025193641a8421eeb1ce56728ae3f50b2a60677081c3e0a20b1343d233dd4620b13678e65fb2487a56759254ae0621a92c0c573953612f0f13d0621ea74ac49cba54a56a2a5d1b15d16246b3a56091dd27394a3a4695c0ce6b5)
(b 124
(k 0x20d0324c730b5399534b232688d143d4b375525f9622252513595c35195ac4c2aca52a5ba21edd5551d28d6a62bc4375355485aa94e62b2a34d45a9cd1516d26a7)
(k 0x9d2fcb1364ab22a5b946589564987324c87314ab2fdaaa70a75490649956123559cca90e6935bb44274b724e362792219f2b394519427298c8d4b8712449b024d234d90e0a0cd171b58c0ea4f5494561c4762686a4a95c0cc675a469712628f0324d234d92a4ed4b3c54a959cd9221e9348c8322c2b2fd209068ccd521044c65fa12b48e075986a0241b44a5a36a9906899359192393c154eb5)))
(b 155
(k 0x81aa41cd3645ad4f72c4c50774d9b69b99e66abc09ea9898b67c8d69b8475766ac0caf319033982d98d332662dcdd061aafd176829b6b52acb1498a32bc36e2681a1a82ad516a72663194a0b531a9d26629623d891544610448fcc927abc22721aca669ba5638e3a98a9c46c2bcc733b9a9697548a92bc7340ca708eaa6366ea561c7134bad516d1)
(b 159
(k 0x2adaac1324b5296519825d8c65aa9ca5031a1ec1485ba679221036097690b75332d4fd539b240cb5414e757843d2ea5089ac4b5539825dc0da2a9064a94a9589424e9b20ed53a54a3354d95f8c620ad313152a56cf40cbf5792b29448d4a76a56af15d03206398aa4b8e2d10ed5cd4a18c2f40c5782a5637a9d6a8b)
(b 107
(b 175
(k 0x176c504dc34bf6ea0a739b62d47943ce75db244f50d4158a4361e45a5673abc6d91a8984652e8ea4abb3f44c5dac3aef136eb04267055d95e9e9825aa1a7e9ce45a1e3b50d47479455214148b3f5ba484fd4f53b4cc414fd98a7b4b22db6a7040b062636cc94751a90889a96792bd76113999746b0a38ca729ea664351995d6418546469267d8d6559bb31089899265d90635c754ed1)
(k 0x8ead65697314db0716e9a2878a5a94d143c934686d90d76c10c5689424996a7e9b6a7086cada22ce43345b6879faaf))
(k 0x2ac3b6563196a2d526232b9ad4bf5051d81a9c278c62b8a59ce91b4cf749c52e46b595892ad50f39e06af))))))),
(b 157
(b 191
(k 0x28daa632ed892ac5da1c26cd56ec740fd06458761bce61bca62b87ebc50529d2115878a3c9722c53a582095c9321d3626ca731ad47391e4d95605336a5c3f52eb529c7e09b6ea8c4dad4c52ac8150cae1ce431cd0e1ba57bf4bb1364392e53b9cd52d4c6cf)
(k 0xb59b94e7397643a4ccf0b56e952304e729cbb20a909ab4b498519bc9325ca731d4c5a90e1832fc3d4b4992e4d8a615eb51e4e329d153748c9ba5abf433d364b8be4a91a2b9270f31d0c374f224d212d4fd2a66e484fd474a324e964e852c96e7354934151614ed5474789ce9aa0a929fa8ead421ed629caf35496cf03f15aa61eeb))
(b 166
(b 191
(k 0x7098c26daa8e9e61f92e70a4c2b9ce40a0a6e9a23894e20a8b49ca73f53f374c131a8cab09b6e8c653860bc49b519568711257841a8ca50fdb2a4a9aa0a7108790c83b3a7e9a8ade223ac927576116d320ca29ba7e9bc9353843c8b528a64195c8724c7321e4b912289baa58fd3626c43d377d37426d0ea71ccc6b5)
(b 167
(k 0x10e792d4fd2a629c273c5212ed5343cdce126c1aa5ac8545a9a6e95a867e9a214e8724ca3af98c2ace24d9c25483b41d2b4a44795249c849b5a8549463b09e3a2a5871464d99c33c9ca1a568c84e9731d2c2d68e92a8a78aaa9ea3a8c91d04baed6a54cc519a5854d2d6b60caca1ce118e6e20b254653d0b57894e549c24dcc42d5764dcd45db0651982a8a7a9ac76870f)
(b 207
(k 0x2a5bb0f2ac9b394d723a12f1d3843753a4bc9c570fdae4d94e5aabe8d8a72ec5d94eb535c9b1825da0a4a9e24dc7417daee187a4c1531d47d2b284a3466969b853a4c8728aa3ab2b8a3aa39386a9c28eb4cc1182439c2a3182a90a74392e4dad61e63)
(k 0x24e8e893b944856a713ccbb29e964d9c228f254dca94ace18786a94654c75350fc95b85ae93093a8c6915cd56b8c69f9ba698633751b5a95222c0f2a731a6e789764d9161ab1d384ab414f3374636bc9c5ed0746f0eb787e478513c48f3cc7918ce1938a73c4d72ece126cce3048b2ec634bd2d2753))))
(b 154
(k 0x1ce7c926c929cc530468aacbb0d17c840ce48d2ecc92a4ab73b3cf30634489cc764609b9cc8c7322ce524e3690a027c8a51fa799268289318e3a89404464ce2f91e949e6f9a589323a82a6a7ec8cbb464831fa8ea6a82be61eb5)
(b 136
(b 167
(k 0x233434dc4ad5291a0e8c823463959b45b41d2e9bc2409c9321e6e4153d4864628c8d24ce12d69628ca731c9c4668e94889a599291a8a9aa7610f6760d4b9b8b897d192228ea328718d35a1864a9c6d4e61b0f)
(k 0x474466969bd0c831235195684aa69fa3a648ab3948d21cbb29c1566d91a4e64a86cf8d87099f232348718ca91464b9526494f4387b9c8e88cc7539a5ab29092323a12e8d474a3679266ed2c872a61209647d2c9322d230a343a3a48d4b10e8b20d9f0993815d6a55c8c1b12c14f312251e2ce5b4b8e6cf19e328b6829765391a8698a8705596d6a8e9c293167438ce47aa61eeb))
(b 130
(k 0x3043768ae70e124d1d58d6a031abdc2b533c5ac764620a875c5353851d23a097318a29b2956a1366359d0f232a4375360a29b5aa528291a26dc293738415cea920acf5950d384a330421cca578b64b85f49952b575826d6ae10a2cc5214956b0515267a325ab9c0ce9b295455a9521c321565051055ad0d0f0d151739e262c75f30f)
(k 0xf10b59192670b5ceb3e48b254319ce91a427c831d0d0d7283989191ad4a918de2dd))))))⟩,
⟨(b 156
(b 147
(b 181
(b 95
(k 0xb2a547ea4ab503caeec24ac741952a92c144da869ba7ae1)
(k 0x11a2999e8e92c59c7e45936a193d50caca92a1a6c5867aa1d9c585ba74916a1d2c87234eca91154697614935dad374954321e0aeb0ce4394358cdd4c53629731495292969ba87054748609be4b3a4e9f931a384a51d98d2df2afa765755f49d3f1614053652d2c26e9652a7f6791846b74115ba4a95e4f2a4448829738498a7a8aa02929495ee0a8ea1e8663))
(b 172
(k 0x63224d758d373a46d04ddc24ac669626f052564ef922c4d8ca9e89fa6d054553d468da0f4086712a832652a4792352add)
(k 0x1bb053dce14fd1522a5da066e9d2929c2794241c285a595e49465176949e54d2bce17b8246676ea8e654741371d5da4679494af81865414af2ed1d0654da025533c48d367974d1412a93b18374a94a9cce12468d2be121d72724dd2032c552add3a46d25c26dba8d2be068b1458097698a1a47d2b3e60a8a852e2a8d1f4b52563ae3)))
(b 146
(k 0x33e066996a4ac9487c6cbb23282846d6519879768dbe424b03b4aea5a90a5d8f22328eaec9521525a2ba419536206a4a8699c954d4553d468da125729360f6b734c792ad941caa9a4c552afd)
(k 0x52c50e1e8ea2b0b29c38d1a1237bd2d0f4da4a7e8a2c750f3cd333f576f9098bf5f2119709d687d1503454e309781bf5769287cc1438e3a7910f47607253850a1faf940c97524e329c8b1b51acf0fd50e1e8e9ca15e738da0ed7)))
(b 152
(k 0xb52166cbdd0514ba1a46257239084b9f47328d7650d0f58c8b1cd36df3cccf046a54bb8799e5e9b2eb0a4a35e6869ee2428d8289bc852323283a569ba4a8ea0af74241956a468958298a8e851ec7254c5370f6f8fd5259ef9)
(b 164
(k 0x1171f10f6b8a5cada65b9faa3a3a8d90d2d48d2edbb033ac31a1e5a8e24695e28d4e6291f3760a0651e4d390bdcc52864d98b0f38d76f9)
(b 116
(b 172
(k 0x3949b031a254340c936fd1ceb09348c113433188649ba482badbf0f0d38d81ac14bb051a7b94e346c956fc74b3a428fa6e177311949b4351f4950f087329368fa43056fbe41bcd39292e4690d47d211ca819f209b74d66cb2532872a42699d2652352add)
(k 0x9b6fa36514040956f925234af87c85f210f6fa8a57a6c59646498e65ca56859f275c85d30d394d7121b48be439c6123a6a6e6738d1b09e292f94acca2892f210e68b7b84b8a31d28c50e9645c05d2758af40c21c8c8d0aeeb11a43be493879af05))
(b 120
(k 0x10f3a487a354d38cf91f443c95234811e5d2539ae629ea8a85137c5d285211cc698629f4f9454956f9d2399e5ef1d0b7829a60bf05474a35399e414971ed7a3947347daefd)
(k 0x6335c8b26c2320aa1a164988cb3ca726e06e92e42070531a3e9994e8da1691a420636fa24b94dbdc35e0650d0326dba1ba6340c8b6f972e520a53bac679360a1ac8d6cf10e9b415496e8fa0656e98d051ba9b0e52a26d4ef9086a561e6b9ee9283893632a9c203234adbe5ba1a8b2067a9cad71fa36831a261e0e9a69b6021128d434fd17df23da560aaf)))))),
⟨(b 160
(k 0x19f1752427685b3dcf3d13d93c14f704eeab1b7a8274bfa0c9c659d7335351b42d0fa1a0b111825d9ee6b9d68299f292865499e1439ec3d112dd0593a16a0c342ac8d689b61415eafd369e9ce3e4d934c8d2bdae0a1cf61e45a0495435333f4cb064a8e8246b4423686649b686b74225464693a589925fb9d9f25)
(b 136
(b 180
(k 0x146eb3542a68ea1a7f052ac57b5d0b0df2bd0e73a226e9d29183ea8cab569b6a7069ab45a4aa9e147c1acca72554f7c9c6cf)
(b 192
(k 0x16341459a0af5364c144459e76a7a8682ba4fb0ad67a1e609929cb9d1b2327e842d9d5b54a0a10fbad0d276f8b3a0cb747cdf2b56650636f9)
(k 0x16e88a3673d543f45a64f1153c953dd0b73a0aa6a374336d290d53ec7133d217ea0aa0c7c1f329505435360a7b9aa4448d73860beca1374db414bb3dccf1f2a3a1e6ea3eab0ad3b9564aa3e5b8d929cab304954851b389b67ba8dfb191f2949c6739d29c847f2f0511f73b3c508e2b189215e4953aacc17e8a1a32e78887ec14e34e51133e373d)))
(b 172
(b 104
(b 78
(k 0x55967193dc7d952748ca5b97ebd1053ed76d92bc4956665a8214d5257a3e73a16c1)
(k 0x18d9257c1415ec93068243b5cab42c9b2fc505b24398257a16aa97ea73ec232e9b2a4acf06fa24bb6080c4c6d958859c14bb35c9d36cf742d925f8bd67854a426dbd43b90e549b667c648ba3246a365497e57907432dc9ca7a7d9ea73c7ca397b0d538d411263609625f93617a6342cbf2a4af53874a24a72c4bf2bd9e85))
(k 0x282d95d9ce7d9826923e6c9b660bcc3e51964982919966b9ce8795a7da34365766095a4e936469ce57aac43519539625c859a4b434fc29d0b3946d3b4385dc65257db5446d0e549b66595a85a1ebf04e51ae721f194957643d5e4495a6db3c2adaa6d9924a97e465214344861a7aa547ab6c4a8e246c9582dd))
(k 0x59bdd25365212169ea4a7db6ce30679834388a3e649ee276322764ae709cb5d4b3ee3ea19ce949baaa9b69ea1e43cd927487a42c12be4af3242242f33ac9d39d926d851a9c9d3e43e50aa09e65fc84db608d535d23255c70d21e1f2d571946a0a42549ba6d851bd4f322c9d38d19242a5a3691a668c9aaf96c8f343d0d3d4e704eb7d76dd11f79a1a6da9a73a66152df46cb12dcbd2e49b4ebe59305)))),
(b 134
(b 160
(k 0x9b4450546c13af95099a7e9cf1f36c2868187a82669966e8b1324bf73c944464ea0a728f97f0d)
(k 0x2ea9cbd232d12b4dd494d5334147794db1e6e9420a38c9ba53bf487a3291a0b0d64888d0cb746cdb1be59a9e91c35a2f909fa751b25cd15e96e539662ed154347912abf2dcfd41592e73ec5d9aa7e95a4a99a0eafd4e5152b5ce8697e579f6e30a1af4d192a428da46699b60eebb0cba1a8e9fa768daf428d3640ace32e9))
(b 141
(k 0x6e9da8da8428dfa28d1b6090e64a5c1eaa359abc34546569c60aba08ead17690e7d9bad30ab739f679855b9cc93ddba4951f3cd46df0df29d1946da241409e872f5366fa8cdd24d921571f4653b46d82f9)
(b 99
(k 0x4660a755cb341c6975399a57b54dd08cbddaa7495e13a4390af93dd92769f6a31c674aac1f2bd439c67b9da232e738d0d36ceda99963a4e73b68239df6bf)
(b 120
(k 0xa1b34dd20c972fce915556d1f7c97e6ec6cfb21c17a93a19f25b9a25cacc5187e349560c13a9dd261f2879dd0e7d84aa4cd13dce747cc63f4e7374eb3ece34fb7cdb08cba4ee32a3e7a9f60eee93f4a133505a19b65fb2c33622949b614ecd519ee7391f4852946ca12ae0a39d7e7d8609dc39e329294c92b6cdf12576a2a82a32465ce7bd0dbaa9)
(b 106
(k 0x102cd434bf374df304375666593e5c9b616eb322d3b37daa464fd3ad113cced3dcf525d466307ca233b689825797e7e9ba172d32dd161058fbe4b750e36658b12dcbf435be750a1b4566649828f9ba5f9168d86aabcbf305be6da1c39daa6dbec45e7aa59054453946e8690ace193052fd67869b6344cd39cfb414bf36e32272f3504d13dced0af64c163ea9)
(k 0x92c44bf36cf71ee8cb546da3ef315e799b66e87bacdaa1baa93acdf3ccad32d82630af6a859b4cb72bd9216666b44152b9669665bb2413edf2059294abca338859aa4cd28c3352a51b24d50f93b5a27eac464a52589beaf31c14fb))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x8000000060010200000080000000000000000000000000, 0x40000000000000000000000000018942028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x60000280000000000000000000000000000000, 0x40000000000000000000000004210842028ca108420080000000000000000000000000)) ∧
(ClosedState 279 (0x68000200000080000000000000000000000000, 0x40000000000000000000001084810842028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x400000060000280000000000000000000000000000000, 0x40000000000000000000000000210842028cb108520080200000000000000000000000))) ∧
((ClosedState 279 (0x20000060000200080004000000000000000000000000, 0x40000000000000000000000000010842028da508420080000000000000000000000000) ∧
ClosedState 279 (0xc00000060000200000080000000000000000000000000, 0x40000000000000000000000080010842028ca188420000000000000000000000000000)) ∧
(ClosedState 279 (0x400000068000200000080000000000000000000000000, 0x40000000000000000000000088010842028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x800060000200000080000000000000000000000000, 0x400000000000000000000010848108420a8ca108420000000000000000000000000000)))) ∧
(((ClosedState 279 (0x20000060010200080004000000000000000000000000, 0x40000000000000000000000000010842028ca108420080000000000000000000000000) ∧
ClosedState 279 (0x400000060000200080000000000000000000000000000, 0x40000000000000000000000000210842028da188420080200000000000000000000000)) ∧
(ClosedState 279 (0x20000060000200000002010000000000000000000000, 0x40000000000000000000000000010862028ca10a4a0084000000000000000000000000) ∧
ClosedState 279 (0x400000060001280000000000000000000000000000000, 0x40000000000000000000000000210842028ca108420080200000000000000000000000))) ∧
((ClosedState 279 (0x8000002060000200000080000000000000000000000000, 0x40000000000000000000000000010942028da108420000000000000000000000000000) ∧
ClosedState 279 (0x800000400800060000200000080000000000000000000000000, 0x400000000000000000000008880108420a8ca108420000000000000000000000000000)) ∧
(ClosedState 279 (0x180000800060000200000080000000000000000000000000, 0x400000000000000000000000848108420a8ca108420000000000000000000000000000) ∧
ClosedState 279 (0x8000010064000200000080000000000000000000000000, 0x40000000000000000000000000010842028da108420000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 159
(b 180
(b 147
(k 0x1de93087cd4f64fa1693b1ca9474374c6528fd5ad568e93e54af421f473da76aca6a7f9526993e9f813cf64f8c73f334809fca5054c266a82a530fafabc4d5fa8d93a779d28ea4eb9)
(k 0x1d21a6e91625ca5afd3ed273da135b40c2bec77e857dfb3f69cecef096ab5fab58b64b9054b4992bd23294c3749df0b21e1ab1d4b43f5aa968afbf676858bc9d9fa2e51cff4a51d4ed0f3f60677aa457a0a8eb4653d359684051d9f9875f9d90581851d42a530d1d40ddf1b))
(b 198
(b 172
(b 98
(k 0x1465596215ea32c5bf4742d1b2f451838abc9382b34579fe54a0e8d9c291a830f0b954a7685b0c05f3f3d4a530cf625916ad13f6f8f65495a28c6d1ec891529507b2a8da4b8ba4f99562539871d)
(b 110
(k 0x1232b43b9be368cab195a6195237d9b5f42c4ecb68799a61a368595c3d8b629a061dc8920dbe6aa8c25caf3da1666a061ed1940c5724dbe71)
(k 0x2a4b92bc2c4af4f8b925caf334eafb30c1b2b15c93e8795a61982e111d2bd722547b51d3943ca91b5623895ad51f654992384fb579868d041a14f653852a355e4b992549265e986cf0576f8fa569aa549031b4751dc895249512a44b5440d127d589862a4106b6a71ed0946d5e1e4b11dc2f1633aa3a20a9c16d4e3c9c4459520d53f8e8e23a5272f4b68930d72a3)))
(k 0x2ac8ea0e2731934cdf2bdfe8da1642deb150ab77a522bc8d9a9c20a35e95ea398646bbcaba698266c244fe6a81a4e26a9349d3f3d48e9a64999a61d7e3685a32fb14da39a66e9be8aa0e61a3a2eb474fd4b22cad4760685858d44a74750b334c374857cd4cd385073a61f05))
(b 90
(b 225
(k 0x6aa5a81c049a8d54b50b74a32819a670a9b05365213ec4d5529da1626adf4ed414658142d3938866d34c725d2d384d94cc546f99a829c24e8dd4e4e19681ee96c742c5b25c9fa06a92069fa4edfa6c241bebd8aa066984fdbf013552d40dd31d06fa8c9f5885e529aa389825489c82f4af9b26b7cd5559322a4ab40c99a5a99579862bd4b42ca503fd1cf73b30d0322d5a37c54a06b129499334c33063afd)
(b 234
(b 188
(k 0xf6fd34ce91630b1037e92682986a90955897adf0b99f94a499ea46942619831b)
(b 178
(k 0xef9ab05050d24c95e518ba6091a4ad3427f59709464ca0afd0b1709ba6091a384a942c8d55cb446e0a9a9ba6ca72859fb3d)
(k 0x7a957152a30540458982fd14d414fd3287ed1d2a29b153f67a13960a9b150af26bf503485052067aa167ea0b2d1358d9169da173dc99c481a5a559aa8095a60986852021d2d546d4d828b13865a60a42162e11a45d2f4fb234cf304c308b51ab5fb5915143e0a534d52748d8aa422b5472f4b930dfa99)))
(b 188
(k 0x2a542499eabd305031fa81ab6b087ea4d3f3ecf540d3b3be4ab105eb65fa90ab67aa061417eab33f3d4ef1739faba9ad7e36b9)
(b 178
(k 0x13f3f43be8e3ee7691a1681a5325336b997257aca2e6b677cd44fd9a9ca8eada76778a3bf505b0a06276f549c3ef1b3f11b829df4792d342369982a169d8c7364a977a073d)
(k 0x3be6a9393349d1b4e62aa3bed0f4a53d485031be74a3681a2b0121e9fa4aa3a969aa062bb594f55126469cfd038dc14ada6a7dad219f3b2ad41354c342867ac4ab4e4af354b9127afbef028194b4cd3b13b99a3690d1c2b5aa579726fcfd03ac89ed653b5342e6b24b9934148532fd)))))
(b 81
(b 225
(k 0x2b4e90e1849fa699d21b55eb59b2609727b09d9ed8e8b18e3f52d809a64b8fd8e9bb0b0a32bcab2645e4e887ac5268b8d34ed1d23afd81aa4849825e9fa649424c8404e2fd3750f40d4d4a4fb415564e9093f54725d0520a84a530f14e7da5284ab2a2c055edf)
(k 0x2b5fe85932879bb15135535de96a529da07092364e9aa609c2fb2362a51b37dba3d95a37d1b87c140baab33c9d42e5a40cd96a9c301152578f64987da6a84a72a34057256a16236b92b50b4cbf440d8b3053b548f62e5be2e4a72c4998da171d))
(k 0x253033849da16a09c2a2c04ff3d4fb212669a67d92650a4e4ba1661a1e2136180a727ac54a89524b5334a5be70827aa5a67aa17052c2809a6819f69c9ea85c7427daa578ea7091a6183dccd2d43cc34052355887c55474b53b484c34c82653e96a72aca96b0a7680aec4c93e45a969dac63afd)))))
(b 165
(b 131
(b 187
(k 0x9eb92f44466aa09c27dce4bb0ef559f670b0c38df626622969c20e2fb4d47530ce18f826682b96db341f6cd3896253982969865d91add09f4c9f66e9827788895562449c60e2a32eca722453a35731d)
(k 0x446129695a7ecfc51e2282a6b27474e12061327dcfce34b5211698290a53983036691149d034d5056c9c22eea3c0c31741889328f9c25cc9d1d038bed9a9c95a7093207b52aecb12e63b3f7ed0c4b6867ea72909b28aa1244a970723a0aea31ec771327dc257256831c451d1ba8e8ee44a12b9819c6d3))
(b 127
(k 0x11102b9ee96993ed5327c25d3290a130b21293871ab4e13bcafa58ab2655b4dd1d1b12e5c9166a9de116fb25e3622aab3ed118583be6aab09d8da8aa09b71113d88962e10b6d0636fb42cf739057aad113d9b68fa6aa989915f8f9b6fb8d9c225b5385b3409e4bd6c9929d3f5c9764f95a859821115d9129935535234d32dea985f27cef1dc9bbb81de238b26c889127bafae6371d)
(b 119
(b 187
(k 0x9f4125c57097a09ec53131889de70ab27d96c458af2792ec3077abe2a5dcd325e221dc97235f63ed5b465c3390e14d6bea09f62649f384bd22ca6bece25db3405d57d2f415de2284aa69d84cbf53534d457d9dedd089588ee3884f35ca7225a609f4ed0c8b36c99669764d80f6c927d7cd7225733bd1a61cbd4b49f54d731764f9123b9c64cd7d2f1d)
(k 0x7ecfc27a5a8394e719168486dbf53f26d274bd6d0304fcee7b40da73b))
(k 0x50c2873f8aa1288a0f0b30c9b2f527))))
(b 161
(b 175
(k 0x2736763a2c4b60e8ea8a8291d88a1aa91ba51a771b04499c5b8d94211d5ca4ca141d96879d24d95e25a6728c3250196a1add2250f10d6ea028797c51ede770534989e399124f87324c8d224be419113bc75534323612551a3ad93a48ea0ea3c6d7260853636609f6dd28c94c050d41444576539425197a44c7552db)
(b 127
(b 95
(k 0x50c04b117c7d1c45c9565e93e258b6176fb36509264ce10ba5d9d1d57d0f46cae0fb18aecc1424b1364be65082b65725e93e2d88d92cdf42c5b2b95289038cb6029993a173158e9ba14757e3a194e50d275098d9d21beab3047b109afadecac6e1e77)
(k 0x8d9dccf2649f2160ef0142cf6258be42d3e8e9524cd9c2036f58cbd71a126ec5c2ad3a83a0a8ea022ce86aacaf2ecb90858095e8494e589765ca36774766a15f0922d1d4ed1b43d92157014e515434bb4761657132589764684249b2ba848509b435427b558dd4b44f3657213384a02ab476167f))
(b 147
(k 0x1639a993094846e860af2b1cd4b94c4bd26add84a5a90a8e7da0a8eccc9310951af6193394754a6e9f60fb9ca8cb12acdd57d0d4749aa3a82aecc149c6c11abb2e60a25aaf4f50d2e51d24c57d1602e903db24ab1925e962969765750cc1b389aaecb1325431929aabcfe142892345b1053126d0d21ac952846e0a190a1c6e0abb1cd0129cc1435270f)
(k 0x82ded07435d2a5b6cc942416d465285b234fb28c511e5114e50d424e149846aac9307d548da8e926fb4350732509619bb1b0a1809354248d20cdb2850b38436e2b0799909060a858652a870724e1e15382912a128d393ec43474415728795270a228ea1a7da4c1436f0fca782a1249b0e36cb))))
(b 157
(b 174
(b 119
(k 0x25a94c15413f4dd1564e88cb851a518e17ea1b59146408bb26d56488db1a53a58d14136dbb986916c934588b2a54546e6e36c8922d0d294b11274fc9e9baf97446e5a7fa7666ab237d3b3fd379a8465376d709fa712324893a4487edec9b5396250cdb2ee371d)
(k 0x8eaecad162569468b14681abd1f38ca52ac216ab2355e71a06709268e83babc8b12d9dc0c9354b1c05742cd51d51849a24a347ca95894a5389aa8ca93fd5e3f53519e3a8e24295285cb45655e8593b0d5591adf))
(b 172
(b 147
(k 0x2164f5585447f054cb3511156a0a169b9ff392822ad413fc2c4f6319535982a7614655d04cf9ac3c4d57a4696726c7743471559265c859e6f053fd0d4cb74545325088d2e49faa29925d760ae4ba64932e47b0aca650b37588a928d831d)
(k 0x3750f4ed1d0c3609465784f4ca06ad085ab53b43daa579168e9261bac1224b12ecaf549052b44da765395285b740f6a95894f1d0f69dc3d32c71234d88ccec88a64bb58d8615b3dc153b4d59a27f11384384e3232a5379c84dc150d4ed351c5376e89ba9cb10bb26489b08e69fcee3ab9))
(k 0x52aac990c1475b62f946b1a728795b0310d3b9526e9621318ca86a8a42dd4d5395d95e13b434655f2a53b4361e126b11514568685a32bb4d4894363adf13924d463d92e4ed1b66817aa49322cdf4663ab9)))
(k 0x99aaca76fa370d236638f66595b272a4cd4749394325d9681a1e4593332d3940d0f5493931cab2a5012c51d28693a8eb943e3613566c6d394749ac3d036fa4c14e7558d35515254e50925d6224827c6d3949d030ae81c3d45579014e51d335725690f2c4cb474b949cc72b66ed3))))),
(b 172
(b 159
(b 111
(k 0x344570576a8773f2bc9710a7a84f1aa9f8acd13b813c363bcfc3f39aa4549e23b9128b1a248a2a2df0549d2d7a99a42d5b0f16a9a34b1cc891a33b05e27a1e82abe7e7b)
(k 0x27c974050f13ef906d689724b94e679925f9765895e8792c19ad14fa0a47c2c4492e258e63f90e4795e474cd43c7f404974f8cd1fc975cb7c1569723ca16883fb44af3d4cd2fcbb4f9ec4b9425797a80813d129f25d015aa1e53a2c2e63aa3a0287857c3cbd3445e19b057a92e414d128e809dc51cef0f43606a9))
(b 152
(k 0xb14747495658c3d1922c2ae326d99e5ca7c25d627a9f27da1e21ef957b5c4edf27d8245d31d43d624f99227a96be55ed109d9fdf2126b3be50f34d014d9be45ad40f64d244879f936458e679a762ba2e6c9f67c83da2c4b53f26a32a90d954a467c93f4b4d33dd2deaad)
(b 110
(b 146
(k 0x545bf4348d1f4354d5052f0ef0b4ec86aa45447f27891b44e62465753a6c8db1ebd8929b50521aa4b448548c9d4985be4b5129d0125d3bb3be415d0548a8a8a93af124aa88ee4d8a12c4711de8a292a8995154e848d263bd154e23343505614b4f147d0af3)
(b 136
(k 0xe74b13c4b56ccd25c7dc6c2a29b82a824161e56a22e94eca942c25b0d52d3746cf685a3e9d9525641fea36f244b929c36a9b1b4b536f9)
(k 0x10127ca725cb50bb4f849b554e09bd04f6d55e891a5a9b42d6af90f9254a76a97a4d99e6f96a0f6d574c3c0fa26c150b29c1b53644a1a95143a2a1a78a16856aab426c9e39a1e6f8ce08d8ac964b9b4df1cd3e4e9228687508782a1a3a8e66d244975689b4146f8e9064491cd36af1769125d6a42cf94349b48cf33d4df12315d0d4dba54ecd)))
(b 96
(b 167
(k 0xaf1eca92f53742c325362bcbd27d1f8dbd4534b13d9725e8595ba69ad4bf2ec9f2e4bd4da167f042b756a3d9b2649765c8da398bd53833af55293)
(k 0x1479baf51d2d448d365c9523d8b52a4af218dd37c8b26cb94ee0615142b74a117287abcbf2ecb13f8a28c2dd2e4732a4a749ba42a5163f8da538e64f9720fedd40d5138cbd5a97e58d011fc8b1ed5e206b52c4af2a4bd0cd4d9625797a989b67f0b16e94e5ea1e938dbcc091a6d5ed556854c7cdb6681a2b15e96a53c75114be36f5))
(b 89
(k 0xf656a1e6fa3a9d9baf108b49ba4f90ad749f25093a5889b3e53b22cdf5a8505e2cd4b5013e4749f30f35d5f0d3cc1e73f569626e88fac4ad38ce93c4db0ad66879a161e53ac680abd167c842ab4bb123669ba127238fa764f8dd7cad4cf0adb19d29d94e3da022d6f3879f2af4d86ea3e4fad4d5334a72ecb1a02af6fd145a9c65895e29cb54150324cb597a58b75e62d5f31b)
(b 180
(k 0x10f33442ad5152752d374e309b5aa0256a226f8b1ad50f2b64615add2be1654ba51b0a2b74d327d6a10fb3a5a9b579625c95a54be42d50a0d52d55a7d94e99a5af157a0664a2a4e9b66889b2b5110968870b569725e952dd4050f74811536b50af91536859528daf6af2b5f24f)
(k 0x23ab52bca94ecb938cb136d0319a87962538b929cc96ebccd10525bab52c5263f95ef916a6695e5ea5a25e96b44d77c952f5)))))))
(b 157
(b 174
(k 0x4b5ba8541426d92af2accf45423f1d54936bb28ae112d559725e91e298af2d496aace18f95a142b94ad0b29c85ab4ab868b923a86a42578ba3692271ad4a72b486a5a53a323c9ba56a2aab38536cd0792a4a75c97e5695e5a8951e4af0af888f2ad969c2db)
(b 167
(k 0x86b44b538c23b67a5a4e90a76a990d49e5673086a6d4b6895e718a9c349b16ae19088ccac4315c7f21c34d6a5e9ba6895a9ba2a1424d3786a1e93a9c2e4b58ea7a14e935ed53829b615ba29931f48c91cad3786d4456d4b4db3e5bd2643a765482a6bf0ba995a16b0d1eccaab43b2a54b1363dadea5d7c36c7b88a1b3749e572d)
(k 0x24d0b38d1d4b44b50a5da2a6d88ec85152ecdb2ae16f13451138442c7b4b5d6679b6649de3f926324bdaa64892664d444dcfcad093a5a7ea995b2d1262b9d6a766886cb43550b9fa5a3fbadba2bd5315693324a72a61f054ac6693656a8687a3aa59269d8dd54845b7cb92b44159256a328eaa5d703)))
(b 154
(b 132
(k 0x12b19284ef06d454a9254f524c7f77ae41d5423c864ac690916a92852a9b90ebd079c357a689254550d21abda063f9eb1b77abc26d2a9b9a221af33e50a2b83ce470d509eaad28a0a8c6da2fb3cc853c61a5d81968af33c4ef3ec246f386abd0e3cd034b50d404f521afb23d2ab5)
(b 136
(k 0x10d474b526d631ec8888dac63aa3bd434d124696a6a9169b91b415454c537137c583db4cb5af95b0d45656236b18ebec23aa926caf2b52a26f2d3553d55893cb4d52bc38cf4c92d45ac7636f9)
(k 0x10d3e4ad2fd2af312e64aed1d095bcc25df7052bc952b5ae69ad4cf0f55595e127829ae96a32f30b582a4a448f6fb95850ad4bf2a63a414ef2a4bb2ad158080d24390a6c5e95e5ad153713696aac4155657890a6d6b1b7c879abc22df6778f6429e27ca1c2860a2a47b42936ab036a1d36578960daab2bcf6495165ea555ad5)))
(b 175
(b 159
(k 0x4fb74cd1474191e4f92e06f41af49fa9b7d3b2e413c774b9de8790e27e4bad4345564356a5d95f1b4ed3e4b2b4096dd06cd15a95a5785693eb52bcc99d8b5334a11dcd95ca2c2b4de29a1a4b8ef3398a3345791ec91a4a1464c514d1615a79c54c9475254349541496abc325ba87a3a56b44eea9)
(b 164
(b 187
(k 0xa5a3ab92c4ab0a96aaf49f414b52bcef40422ca14157a0a15799351779565aa426db345590a9096228ab55453a939b62a2852d4d336d4e0bab90babb5848710e4fad592dd)
(k 0x36cb92b480a1eaf37c1170f579b26f8db2c4ad04fb25366fad41de564d8866fabe8a8714561d1542a5a4accd2ec4310f4d95266a5a6157896aa4af22c2b5aa499bb45538bf2b5b29521e5495a5893a49cb553a0a8a942699b612513d36b5414db19aa96490543cb12b5b2286ef4152b0c936d36959530f57c3443d5e539ae5692e26ca72f4d73bdb296853d0cdf2852549dbaab))
(k 0x2b5b6c54b52f1b71134446db6889a28cc7422d5a66a5609f669b2a9345570515e5a8a8c952f869b26883352aa72d443abcd93443454e96aac57aa25095a2bca73452d5ac3536067a1b34d504f669b268942ab058b450a4995f0d5483461a449b264c75152ad712ec3461a3262a92a32dd2bc499063f91622343465364fa8e2a36f86b3636ef)))
(b 142
(b 110
(k 0x1150f9a89de879e285c148a9e27d89307f50bbc77bd60acd1318a9f287b84828a6cad054451b7aa1e22a8d3346943df686824e3687c144a5430d7cb444560a919ae5ea5a1b5432144552a82a84758781de0a438f69535c9710e6aaf44aac650ab64ef3)
(k 0xf382974eb3e4db08da4c12af315d36cd5e91e4592e5ca9ce134412b6dbcd8a8a8fb3ccc95f9a28786ab1492a0a499ea414fb3d4f34ab343e526d15eaa422cee1267f2146d22ca94a87cc14eb68887bcd0542d013bc8b70ac41c2d5369ea6882b9b48b1ed2b34cbd87878b6d0d4141edd67ab547592a43bce4e2fc385ea438ba46b54d12849536ccd038616f53cd8a21aa1668f56894b6d95e2aad))
(b 162
k0
(b 136
(b 167
(b 187
(k 0x2bcae4b9274f849c869f258db5497a2bc6d0455aa326d9921f8ae6990cdd474bd4dd4c1dcab3d89e3397a4b9720fa3bc6465224a14341e4f633b6d522e44f2d4d33249f0559eee7270b9a3af5372b09b92a5a88a3aa8a7a90bd45e9627096a0695ec152515cd3374b916a5cc3458c44ba222a93c837c9c36a1a489ec10577dbcda939225e99d5693)
(k 0x2bc934b54b4ec2ae0a8ca7a9695f2bc3b8feb3926b5474db2b61a9b0bd49a32a9))
(k 0x57b4c2e67eb5475190afcad1d3ba331527e4fd152e4a7648d242a325a95f5ec4b549bc98b2b8da170515e50926050c159a6ed4c44a4a4a9566ea2a889c23c8f6938d8a141c9f3ecbd32426cfb5594e932a61e85bbd2113f4b55a4a94e4b97242c972e5c210b4dab4971367092e5ca5b2b5585ce8a8abec15e8d3dc44455f690a32cd0b9539625ec7636f5))
(k 0x2ecaf1ec1270566a2a549c2ef36d1d14e24c3294e1dd5e5f9c26da6d3b86a328e893548f6f9037576795493e7097e4944b22c0ca9ba280cb45215ba9b92a1d052ec9093e69b84eb5a9b6508531ec8723c8d9b63ba2c1859a538da949c23ca6d5ef3))))))))⟩,
⟨(b 157
(b 181
(b 207
(k 0xcf52b443f5ba53962c14d4e73344546b53afc4c443296ceaf0f73185e559464697e19860a4b672b90e14e8718d4a6592566cfb2554146c3dece7dcd50549aec1ce995d9fa10ea739c812bd3513c950af4ca6a4f505b29e27d98daa10a632ec438c62b9324e9024b94ee72bd9eb3)
(k 0x176932cc2cd67b58c6c1aa2b99273758d352c727043b3c2c4d4935ecb3416bea3c6c0d1988eebb3582f1948926d4a788d539d673b))
(b 136
(b 120
(k 0x15585a4e6322a8cd0d1b0fb499327721c3ed195588dbed150fd2149ca121532cd12782a1683a228d8b746e322e72724d1b9891b3ec265ee4ec5686dd)
(k 0x2856e90a34af21a98a0e9b9d618c992dc18ceeaf374b1a18a9ade37050af3191a4055255836659325c84287e5ca8ca92c4ab264d68390e1725b528cb2250d18c7749a9c46d129face50a4ea184b9dcfd4c55e04d539422d8bc571aa8c9c43f525858a78ca435f46d6ecf))
(b 146
(k 0x10d4550548458bf49326e588a73f5aab311593a8685a368ca4a7393abb1155d88ca1b457894e319ce858cb4648d29dfac1)
(k 0x19b731e4146b76797666bf4e322d21050e6277484a1a8f1922d376abdc53890a9d1b33c8b3f55e28d7612153a5d376a89095e8da9d9b05045a9d46a289c916a738c16ea751bf59e6087ea169b2fce33047190a49a167e8c6829f6bb2e59ae720a5187eaad82679627381f715a1a4d3f42d114152548576cb))))
(b 181
(b 124
(b 162
(k 0x143a0aca6abdc4c47151853a1daa46842aad452a5bafd119a5a8692992e1)
(k 0x548a75fc545fc35253842628d8cb44146635391a70bf43254392a6a989c6708a7354ab3748d385fa29cd786be48aa6a51843aae2210f155f893038a62d188aaca35d9c2222ab385aee727a449353853d4dd21aaa4a2cb3752d0bb383854319494dd2fe86177411416baad29176b2a169eb745597657b542334352daee12fe62f7))
(b 136
(b 115
(b 207
(k 0xa721493284810992a4be4b92646d7cfb146498c6409425596c17d413ec5b14d266789e39cc6711325499e7da7428e620bea924c17ca644a8d190932fa6e99285ae1f66ea6576f72625d99e82a3614f194dcbb4c505c19254d53113ece3745f4d4c687)
(k 0x4d5ceaaa25254dd0d1379d8be7d9ef31049e02e74deaa86d8d670cf0fc870d8989c487504e14991ab195f4dd5b54bac9a8ca90a0a9e9214eca74de1af9))
(b 120
(k 0xf9a5a77194fd1b3ec3f5d67c8fd3dcf91357c9de6e3de4a7dd9c67a223e63290a524ea2a7190b265417b9f75510592a2a9ca32889c67d95117567c648da7f111458ca6afb7389abec994f52550505375ef430326762f2eaacacf0b3ec4c8972359e499aab28937de0cba8935d5f688d0dce2bf1b52c24df66a9566ed0def31)
(k 0x20aeb3e5634fd7929c45cd742a427ba7e53d551b10592a3627f2546d9e46d4f431517ea0a53cc473a027b89ca429aa52eb26ef913775c2ece8d83f59e82bacf746e86099acb3d054a4a3be4d74ece738e1a7d8a1b5d0b38c6bbdc178868b8b652bae62af)))
(b 130
(b 120
(k 0x1314c99efd484dd274292a09bb15a1bad19384e307d456624ea4a9aa0a237414d5633853f7ebdc274fd4fbc43ba7a9ba0a94a92cd8a4c152926c77b381de32cf4d4bf544dd4e5650ddb2c54a8c16863f52937505384af29c690709c5057ea52b2a2a7ba642654e46afe62e7)
(k 0x70a7c9d254a2a0a6bb9ca7135549f27088d11567ab2954f45527475494e1739ee78afc29c89254dd21ce1519024291a12add33c2553682a64155321aa626790a9a9c28d73acc4c60aa0a369ca5266a42242958687ca0acf2fc8214ea341517294b314e8292a4eb3e8a2748d3f48b204414baf71c24d93e5fb9cae12a75a0a4e9c70d33515384fd09b7ebdc46cb34fd366b94e26eb382b9d32af))
(k 0x1e5464ca0a50d0c8546cdd131adac6263374f4e151df20c6992bc952ac87204465154d482a7a1b544293a14b52a8693b9ca12157e829563ecbf10578a1acf4d4b3579623ec50d377d91967bf5154144ed679e8b19dc859ba361fa9924e9da6a8db3cbf9883ac44a92ad054d44c8d21672998d0a4a96725d173bb3cbfa1b9d76e3))))
(b 187
(b 166
(b 215
(k 0x2acaf38962519bb054c457a4a82bc42bd168aa0a73a9c132932ac9f6889ecc49f6e946bb045abdb27092e559766ea6c27aab265a273859c05aa2ad82649766e8d53048b14d93a4a9aa7a42a6260b4546d7)
(k 0x4fd0d5f2ecdd53d8342cb1a02a1a8e196ab264b94ba942de0a799aa55892bc52152d827087725cd14e4dd02ebec754b982519bacb27ce15da4c4b84caecb929c4fa59f628c1b0e151a027dae4dd25dae43accaa97742ce13c5353ef0680a9e3c49737501b985dddd3942c65b7501386873f))
(b 154
(k 0x6ba5d15304177393ed964fa96f30a0bcd9668b350127a67849932bb33d2e44a9682aa628b41534fb8084f532b929caf19e262f34a4fb535324690e5f93ebb3059ae7)
(k 0x20aa30a0aadba14178aad0b39d964690e45b04b3264cf3ecaf35caa8af33449d5f018287e9966ba8caf305e25db64e126253ac6949f638a723ed1146499079559f6cd4a5768091f2cd0150d452ed3106baf8ea458f6b76785cacd5314667a227dce4514b169a3257c05aed1)))
(b 193
(b 166
(b 215
(k 0x9d082a8d214c69ad12fc28d666497ee7374bb0afa293a6e976909c65fbcc132d15d882a655e449ba808bb265370998092ed721c5095e519364ba02635997ed5125355474983f5583324cf129cbb5197ec1)
(b 167
(k 0x20aa1d2d6b14b18d76799c278a437b05dc7dfa5c97e9e9cf6758cc11054dece105b3aecee70a86176d139cf3354c13869652cb7304609c2a1aecc69307e2eca7439675ac714166e78936a19c21aa5797699384d1a582ddab5f3854750c415aa519e6709a283d2cc6b3)
(k 0x28cd66358d01384b3097b89ba809c247d1505f5996e994d4e1406c6931a21c2b34ba0a7996558d4d504e15196138602b927a80878a0367b1c2c515e69e9fa929c2305472ccd14e430546e12fd018cace28ed5505674a4bf0d12757653b75013862a0a358ded673741fa636e92ea3a02b332e0b43)))
(b 154
(k 0x132cd2c4ab2bd052fcb909729d0579865a4c88a036718d4b35d0573d0ccf0f3225056b9ce6797e68a03532322dc54d674c99e31aecb12bcc173868a4d431564c93a5b97212ed149d9c2ad5e5dd4e0af9)
(b 142
(k 0x28c2b2a35393255b44cd2ec2be0a609aaf132c498a3254b1334cb829e29b8a0a8cab2bd0130428d5e4e9566092f536bbcc29d6526495505fa9a99a809e279850d674dc6753d146a9772115f8fa6e4abf49d15318c998fa0e8c97280a9618d37a1b460af9)
(k 0x71539e3053742651a5da725895e66b9cb90a3a191a3d9965588bb75e243a1670859b5cab73890b75f275b045392e3f59a2b36925d41454cdb1aa62ce029c82ee876752c9d235070e24c91a51939262a0a32a33348d2654e1ec7159d632cd9efd75a0a28e6352d434dc265762d85e60d9c3328718e3ea596ea1acdf2d1))))
(b 205
(k 0x669767399e989b3153cd0d3ecf10a3758233434c4f1485e6cb6095e599920a98cbc521325ba24a8d334cf4c5ce232a75d467aeaeb2ec99484e1262233314951550d0b759ba7168bf4131a5a9c50a624b9467ea8ebb4062a788c15554b3f4d142d435c450d8268ce5018c8325c297404dd3ccc12aa44a026ed4e42f7)
(k 0x68a2ad9464c94e51f3040d19bbe64273b8cdd0d1889127ca2a1466726ef9304d78ca420a333c65ba23ed1254dd4852efd0a92644f18e6e4ba520676acdca94a45db84f330632132e14dcd59090126454daa54a0a55a5c19e6e31a8e3ef7)))))),
(b 112
(b 140
(b 111
(b 83
(k 0x21edb214fd34c3f4b28ba1e69a167a9a229b0b3e5237ba0a4f0ee449b63dc9a42a1c2a81549afd1de5a779ea4287aa564d8290b7b902b70e37e89bbe4e96d9ea95)
(k 0x7e83096599bc8b04f4da167711626a16573d41be467d8732152742df27789b4ad0b3b86f7aa34809527aa569f16e0ef6321ce942c959697a68a0a938a3ac6fd49cd186a5229e859ddeee501ddd25d868137457ccb50f439ea3e4e558c4d9163bc2deed3))
(b 90
(k 0x13d85b5cb73bca918c80a5a93af40f72d3952a853447b952d320407bcac5ab73d88229838aac533dc7b549dcdb10172a4e7e90a6d8ae69a1e8b)
(k 0x7ee91dc7a8a6bd4e548d2736c26e7b0b7b9fb011a66d8fe4f854cc4873949f09f3fb6d2a298e527d6e07629a7d0b1ca55aa4ee48cd30d3689ee91d343bba52b4850b2367ba4677a0a5e94536f90b19d285b6d3d544df46cf57b9a65e8255fae93c4db879de1fabd36cd125a68a6cb39ee9b8d13de567a9dc1fc7e3b90a7a966957c8f53bd2324645a6ea68a6cf616f743e027b)))
(b 144
(b 111
(k 0x1651119bbf479434fb3dd290b796861055ee2ca744ddf27a885bdc86a7a1cae996be65213af7435f64dd3d10b7a9f274cb49d889744a50d7ca027d9ea8d03dc8dd278a26809f60f68595c164f63c8e6b3275f2e1)
(k 0x85bed2d3dbdd0d10b7bc04fd13d7b9c27e9e288c3c35cd1c9a5a868772dcfd4344db288789b1ddef3d434cf444fd09b86b449503bc2e524a93674cb4ba224954349f29d1a2624fa547713e3bbdc4da562bb5dc2f9))
(b 136
(k 0x3f4869ea7e87dcacef3d4fd3b9eca10fb275a6829c27791a859ea3bcb92cc8b26c8715441394f53dd923ad0f7e942891ee7d893bacf76983bbadea708774dd0d385fa50ab44d821d128d2746569882a249564892ca4cf48444a0a70d35451740bb6daacb44391a3c9573d3b9420ff135553d4945253d93a4292a369dbac1ec77b3cddfa14d9d8744d9123b8f6d314d9499e2eb24a6a861af9)
(k 0x1ae9b3bc953a4eb384fd07b879f3050bd7e88743481254e13bca3a47057c83bdf2e1404bd07cd550f5ebf515075cb52b2dc9a329427ac14f61de829e30b2846989a3ba4f0d3d472afa9b82cc8cf986a0a7a8b370898c2d374ed0575bf55acf))))
(b 136
(b 111
(b 166
(k 0x2ab1d42d272543d5aa50a16939f4db14d93a163491286a32839b69d)
(k 0x41cfd2f4e3073559c23d8f29580ee9d9dc657a89a1e5992f20e869426dced0b0ee50a174f81835a145d12e428ef53184792752906b958de59cde4ef94547e89dc64e55e8f669a2a13b691851353e06037a758a44b4c37956691f50d23a852840e2ab25856958d63d9167793bac37a4e3d8b34ace5254a109d249ec29c2d56234f92cc8ea9b27285d6f5))
(b 110
(b 146
(k 0x4343b93aa6a7a86bac93284234ee449364994286be42867a4ea5a8690aef09e9954d6aa1a92942f70aaa58fe5e8ba3892a429f6fd)
(b 167
(k 0x5553d2cc9326cfd1aa9e9fa6710a29a1a5093b3b92a4d9fc869a685a7a8c942f707f448ce19cee4993686943031ea3290d2245d4983f552494ad6309dafa567b3b942bd0931ac871ed8a0fdaaa4c0d34daaa5c9f328fe5082ecb54d4f48d3f5121e47f4d8e51ac951fa359752b04b858d69d2341a4654e90a7b26cef27)
(k 0x7bcf50d3f4859d64153d074d542dea8681dd3af73ac85879427e9ec4982ab548d39a16508a6c34693f4772548d3f8d53f50a89085bf5d68a9c65e94252d5509ec5e374d1fc536363fc2ca17a834d5505494451553d1750d285ee97)))
(b 114
(k 0x7f07f75a1e868fa7b8ef3acf513d3a7b02ec35f6779ea274f5829277085ea74f51dc9524c551ea81a163a17afb0b99b9eb1d43dfa890ce448de42972548339747d2149d498ee1fa871ed0d224f52857a127729dc931ec852850b2ccfef90537c8f6729ea12b708d6f93f4f514b96a3a4ea1e45bae4e3f43e93aeb1ece11757a1c27d4349d22c8ea7b0b285ee97)
(b 115
(b 167
(k 0xce3f9134b4349b4ec378ce438ff0327a85942f70953f45a969c28e832a549da9a709fa892e8712542a8ce158d289027279ba9b4683dc3413d134d4ed6526cfd1254b5121ed3b5361aa4b85113eb2408d2a8fa89105925082563a7eb2497285b6256871bca6a6e6b3ad8a234430ed3727)
(k 0x434f749ceb414fb3f4729725091a3bc0d31d77a0e819d696a0a729fa7a9741fc6721dde7e9ca7aa3592890c9278fe296ef3ac953f4f78e8f742ceb3854b4fc7f41e56013d1b3164bbcf7879ec3adfa0898eb24791adea3e9427d882b6cc9285ee971927d8a114d8685a2631b47c954745346b2485779aa4ea4e4bca17b9fadd))
(k 0x951749d3ac853f4104858692a8e8eb2246f394ef3847b4e83b8d50d194e5254bac913a1baef274973f40ef2b3993a358ce4bbe5923e84ac74793ac93a5d0d21a1b70d49df221ab0b25271ddd67eb754eb9)))))
(b 140
(b 110
(b 88
(k 0x1360af9224ad404ef082be49a4c545394ef3d52a629241f3053852a62a2a53893a2a6f1dc7b56c2c3ba1e43c3847635be52a9594e415192552b4b46b41d5ae9091ba61a77a2a468cabaa028284c6a305435f2dd)
(k 0x4ba9c790779ee77c4a746e8fa1a93a34c1429c9a69a4a1ed0b26c3d51a4d12e3790ea2b4d5a4f8d2499542b52220a9113148a2a2abdcfd3e81dc3b19414f74eb8427cbd385159689d4558a216f94b429b013bc55ee7e84b9347b1549d3f50f2249b828489dc244ef150e53bbf505274d36e9943f4d9249de3f966749ee136691fc7c9b27ba1e932a82ddd25ea1efd1dd4e95))
(b 106
(k 0x24e9b2f50d2dc7744c6b1664a8d64156e3527ca909d1a8aa5e8fa970f74187c9e52a7797a3b87eba4f71f24a91adb394ef4556e3eb742ddf27b9ea699e27ea1aa2843bf4692353d4547d0e97e9e30d4289dc34fb16e93a6efd44c5bbc4f53ddb624eb7434bd0695b8e96d9ea8d26d2aad)
(k 0x709dcf127cbd0f6498970f53da14db22c89374299ea49a2a27af942827ca693be5b69d5b87bc1419c653ca2a9327448cf207b27a748d11b92a1a4da6e8e9e5f2db0dd42dde11a91adc3dcdc3dc35f272a1566092a7491234ef0534c3ddea551ee9291adb1f2234ef3d4f15b874b6e1a94a155ac5)))
(b 144
(b 126
(b 167
(k 0x7b27a748d21a2683cca4911ecfa21a6b1551a7b882bdd0d42cdd4eab495122428f24d85a4a8ca4b8ba12e4b1bc93a6e6b24d3a338f6b708da6f1d428e9868aa9e82b5ca6ea1a852e8f74a50d09bde63696a5286c74fa24c731bc6b2ca56a1a7b4e8970ad438de3d92e31a44731e44f19c4364a88a3a4aa52c926e86ba51ab3)
(k 0x2364492e969721ed2d2751d5b85d56bd4dd434e91665692a20a7b48ca910526ab4b75953a86bdca7))
(k 0x8d7c8864ba9c9f284a93c4555c27290d2849d7c92aad3d43f47d6e93e1f5ee4e9c27a89d25cf540470a0af725412d83a468da4afd72a0a4b495235f27bb747b5b846b5c3f5ca10d9d93df28a90a81b74e11f4f723a7b8ce728235ba871cd3b1fc7ea1a8ea5a6724df27a84d0aa8d384654b50d3dc7d3da5566c9))
(k 0x3ebe45697afd214d33bc4b51a758969f5de429f67e87f4552a095ab65a7d7bc2c4b527215f21164d2147f77856cb4bd415fa6984d095cb54d26c2c67554d37bac40bd26c3d0a0ab2f65a857ca024b91a5982167b75a7c0f6f98c9fa58a4e45af4812cd3a21677a347907caf50b3b9a68a9fa9d2555acf0957c9725b9de03dcc52a86bbc8b3f4e93dd66c9)))))⟩⟩,
⟨⟨(b 142
(b 112
(k 0x262f95ebcc8d1f9ae4e9eef51ae879f286b4c0da9b48495799aa86819e4edf40d0f50ce34cd0d09533be60aa1)
(k 0x5d82bdceb3e443e0a24b036ba6e45822daf033c5468a91a49c3161e51c0d1b2aceb29c49cfd8297a7ba1e4d9272c64269942f94abcc87890a369b42d050909a64e8d6293a6b946e124224c11e55285f274a548b828e2409e27b9360557cc15255150b10f829e2936294621af90be49c151542c475f27e8c649a8d4ed5))
(b 154
(b 140
(b 167
(k 0x10951410aaf2d5ee46d0f2d5fb3112b48e8a9ba1f2105566efd3c54e2cb3748d452556a589431d14b5396a46a9aaa9e25097a534b74c53d55565234a13c5771911f99a368ca9674a42194a1959fa2968f43ce99b94b48d3343e8705)
(k 0x99a0d431ed0124c319fa8c906972968ca2ab1a0e908a5c75434a53174ab448dd269a86262fd0af98a1a8eba61e5b882ad51946cd70b598a32fd34d2e10d57ba4f739d55454a1414b74654d22a91a3a86bf55b03))
(k 0x7ca2a7a9a69d155889fa8e8a75160625d1d8a91a8505964682be4d722c566629fab47b7eabc1270333c4cdce95b2cbd4b8465bee733ce932cf146cf38788290ab197ae77ca02bb010f9197d634351f81a36fd097489554ac58d4d73c74e581b7cf12024d8c64b90143d063795aaf6b841a9c9b1ee79a06aaa1a850f77989b2363a7e9d286a543cd36469ae10f7ca369b2b5ce40d2386abda6b5))
(b 166
(b 140
(b 147
(b 167
(k 0x1fb4f58d6f61c51519286467ea6e8e84bcad3d4de434b0f2118389765384e871bc8f48c8614f4b3981e4766f23c5f19d2619c52c8639c84a14d95f19c9b514971cc5d9367907379a86fd31c9ca1a3290815f9ba5a86f19ea8e2ed2151cdd4dc57a9e630f)
(b 191
(k 0xaf80a6ca329c931e40f245a6e03692ec29d05b0942708dd4d84dc74a37895f4523a16193a6e0298a568cc8428b1f50dba9892e51bf44f5e249942939a631878a5c73294afa19fb0f)
(k 0x2628fa569bd4c87825e8b1d47ca34ad0123298a2a8e94a39c3cc64ed0c98a8a958f28ea3215f2761d4b9093118dfa4e893cad1d4651652d1950d2b4f52951e1f03242b1a6e1e3274dcf24e9fa81a86338a590c6725ca3404fd40cc60ca714585dc851d1b54750cb1a5d0128dae1315d9951b3c421d766b8f23692a53d0e1e93)))
(b 167
(b 191
(k 0x262af214651953194305266908da4e9498295e2be8af117178a3ea68f24a95e20caf82878a0c26a7a35a1493255051e6caa723a9895d5653d90a32485314651fa29fabb27a908f295886a194b7e895a0f4b3a54349e8a9b)
(b 224
(k 0x15e53d0c5a842bc479a1c750141d090bb2166f19284fd0a1cdcdd4f4d3284fd99c7c9b0f272b16828d66295a0f3432b4af538793f5372726683aa6a5b16a3ace56a029e8b1bf5271ad010ad5bd2e6f21)
(k 0x133405093c50546d0f0a7219c2579fb314642ee3a7ea3298a0b1f2568c94352c6b404539772bbd92c28aa78c847e8b8d3cd014dce1908af0aaa9eb2fd534b53866229cb59e984afa367e8a2ba54b8c95a14e78ccc7494eb1d2c9b284ad4de3b4f)))
(b 175
(k 0x42cb722ca148ca2a62a1a32aaa7aa695ed323a8ca9ea182ed2f4f48e62fd)
(b 155
(k 0x10128505474b1a8699a0a93a3613337d0cb725d1b8ebc51509bbc55a1154768b374f529a1a62e913756a3a8ca6207353c75154c4afa192efd)
(k 0x3c53147d2b4dc43d63709d29596e7ea36930d7b493d1c28e9e365879faa7d0c52e4220d4f41d7695841cc4fd47493315ae15f214a50910929a871d78ccc266f1b2a2a7e92a5092e3c49b7082634d90d3cf110f989e23c53190d955ead296a1a2aa6ace90890a6d1557a0e27b214c51d2edc27e887d94fd0b0b84368fc7509535e323)))))
(b 120
(b 146
(k 0x79092b7d1f284f14850a47c41595013cc74f9098a434b4950348dbe13147e4e87a6ea5c85437ca36f3115cd96e07cc851bc4bcccdc74ca1f30537cb723e32c76c2475e29d)
(k 0x14385a4a8ea3650a06579e60634ba1449d3a94a3292a4210a5d1cc5719c7928c9787a4dbe017ce70fa1b7d3346cb920a51a3b032c68ea163dc7dfad72527e9e6385553cd03519238089ea17313f54148d25131a1a7a57b85154a4f387857ca4fd242bdaaa9ea86486968194387a36f37c8790797c84a4ea465ca4a78d9425cf999a4685c7c1e52a8dc0c31972b1a3ea7aa681a7e91a3650a6e90b7e3ad3))
(b 116
(k 0xc24bc8425e424d81f321b2a0e3efd3a4f1095799464295e91a3a1fb1f3cd432bd4e42de27090f3e5213f51d3852553d1f46cb90e73f6ca7c9728fc8d36d312522d37256427394657a46a5a1e8e8a2a15752bc2be0244a3ae728c90c9536729e226c6b3c55928cb929c9730aa292a286e53c64add7e887c04634c4b970b7d05)
(k 0xa4c151f4842cb038fb5c7e92a42845a42df6ba364ebcd1d06d2148970a0665b14a739caf))))
(b 157
(b 172
(b 146
(k 0x2228ca4acf0f97288cc0d3703f18dbe9da6f230876f9067ca074367a8c9513790a9e85a069da92a1a3a0da9106d7cac4a392a328ab5414342b95038c94e78a7a21a51d653d9181070a8590872c34df3c54348c81a762b2df919f20ca87244571bc85a1a6e4ab5)
(b 134
(k 0x91bad03050e33478190391a6e9d82d305cad0df2bd07b20d46cb20a57a1e1363e8ca6304d5b93632a0d46a70eb40e8e85a46276df48d0545537495654461e277314dd4349c9b495f2e7)
(k 0x73be5232467ca3a5697281ad4b137c1f30d7294e90851eca8aab5032ed3b28c50d6a5d84dd0d0d2ed4ef937e32092d0d3172ab416291a1a6ebdc7490a8e93859747254dcbcc9e86f9828a5cdd0d0eb579bf314ec1f2bd8296a127b29054e78d0e1e50d3128c52e3298ab2f9485070a8d0d6a4c54326d4f1d14b46a86c1a421f2b750e0a414af78ab646d5)))
(b 190
(k 0xeb09d415ba32c52dd69199e818e6dd3e63a70aed0d2bc78807320a16ca51b74952bcb9869237099682ad44dd2672a1695a1e42d4b51525454af254e14ad5a8d8e64ad4743d534f53b42d1d52e062174b4652b14b0d8968c8f649a1667c3d37758ad41495534bb28ce120ea29c29ea9b2b4541e2852eeca2860a4aade8a9c31d9192b4dd193142b52593a327596b05119a3a46af8a79bc35f2d5)
(b 184
(k 0x21e4c543464a1c3d3748d4e62887d0c932860a37537464a172b5439dba474759ca98b752328d013c9a610649a4639b753a10adf40d534ed0b48c20731baa22e7584af87aec7395348d19428d5509a617a9d48c4d2841badf42c3d6934e86cf)
(k 0x87a9cb586a4a02a994715a9429899f0f82a0210f33d0b05136b539cd3a2abc829c25d48513b25254af514e14156a4151915e86ad4c533cf134c739ba8c98a790b542ea639d19819a628b4b3c50591a2c538d256a16465263c56a69a7493a96ada6e9da568da466fc3dab09))))
(k 0x1230a181ad50f2b4b128650c9713350e6e8ca064ba8c9d729068da465d9c2789ce121819bc8b3854320c90aaaa7a5dd624ea5a66f524b434c50d47ca713b90a66a5cddf2cf02dd5b3722d032869746dca9195f5352352c5b8de588f67094a49a4686907377cb5412eb1429223c94e206a925d0d46cad48c5388286be43e4dab1519e2798a1adc539064dbe4f16a892a0d213e4a73c51b3956add))))),
(b 124
(b 162
(k 0x45b2c48cdf77a8c9f2947d29d111da88aacaf09f64b8492a32558ab4f4af36d1d7b91a27aa353a22d5)
(b 106
(k 0x2228136ccd37c1f552459be8d2bc4595e3f4333fc696fa8c0a37ed554d0eb7ecd51f6687e9dadf3acf93bda2ab2aa8ea6a9687ca9459d56df36e6e25aab22d1b2dcef1f4db9e86fc6d113a4f998b740af55bddbe469ea889fa59d370fd9a95f3126a9eb6df2d5)
(b 190
(k 0x689b676c443bcc665b84346222dca93e5de3f91657a8c7cb544b81f55295224eb2b4c615581bd4ed4653137c25e064194698a36669be5bc94fd38b74038b45f36746e4a8f9da7f9fa98870912d14c4cd04c6067192a3a76b75d60a388b44cd2a5192669faae9699a818f90ef7cccc8958cb746e4add2bdea8d)
(b 92
(b 211
(k 0x1533747c25d522dd5a354972ad1b688cef53843464a8da3e65bbc3be362d95a3e91657bac3550f5695e77824b039994ca53552d3f5ba1acef3ac7d2b449d6e7a8ad5594da2f9)
(k 0x3a49f32ced4dd2d43cfb3f4eb10f55a06222abab50346dea156df2251b40c7d7cb44344e2559553d531328fd3e47d355123e48b3d4d55b8f5354a56db742c6a98f91e528fa1b2b33e4a3374ca5795a40d1b364ad444e92bd1208e9b6aed13a56eef))
(k 0x222cb2bcfb10258912d53741a2b33e5b2749ba4b9bea30ef6c92e7c9aa1cf6343c32bbc47bb4f96f95eab)))))
(b 112
(b 136
(b 167
(b 201
(k 0x59cc32cc5746c04f61aad128d0ab54cee6da36cf08d61b1661d2755d29326cea496e96c144d64e94a4a968acdf5354b549829b67f)
(k 0x13555d2d5933e03274a54d4b446e6af556d05236819ea998c5ccd0f49e0a6d881a1f530bed4e0a55cccdbb3819dea4ca6d293ac7f4b55ba5c944d54667a5a61ab25493e88a521123f1947d0f56a9dd2d164db409294149f4453216ef559ceb5552936c9b4694b4cd1b4b5272cf0f27c87a4e7757d573d))
(b 159
(k 0x11528c512049904ccc5c3214a4fb0cd449f62e9024ca9c49586bf95740d1b2dd3166846d133d52452d517ecc61f0511b41902146fd1b50f30cad988f624e4340c7f3f5253b84fd067b5bb3c3e94a3884ba94b330ca65693a26838b24ad2756e3f83d93c9d19c269c425ab45698c40ddeaf84ea58adc5d4b8795a3196d128d)
(k 0xa38d93256c444ca3ee111198855a8ccd43e7a929c2ff4a414d6fc7d115d52d46d4e92bed0108711b8f8ca5ba6287843d1b25534e1b3a0c7f0a3ab96e8da1e9b5989ccfc8955c55c044c63696a0a9aa4b0f6fbbc73a9a136d5204535363c89a32912ab9e84f66f0f5360af70234c6b751932559ee7f9f6828b73541c5aa8d1ecff3ec9f0ff6aa6446c455af5)))
(b 142
(k 0x13d6abd4eb48cf14dc4860227a814852d26c95405aaef0a33f840cf47f22c7126daa70bdc55e6e78a624c4f53c5869e84eab59a14b90cc49d55c55e5296cddf305)
(b 130
(k 0x1fa758a733dda4ca7a96c3cf1384205e276bbc70bdc809c24d93e7698666b9c759f21274e82bcf6667ba8ceb40c25666f939c1337d3d89ebc5314fa6a9694a3c49b224a546c3dbe1d69d3f4e743c205ce819faed11af96988327c759f2991759b05)
(b 157
(k 0x7dd653d4b5213c52307b618ae698eb55c143c4f74b55a53b6c25aad3bcf7b38a7cc5493e5534fd1f8296929cef3dc98c15e209abdcef51d8ccd3e429dbead95a46d5340a5b0f9eb543b94e08b3da47491c49d34e0a7e905274774c4e1779b6cf)
(k 0x4b43c9364cd4e4a95a4ea0a4153d3c61ed52969a99ab3a42ac936889e273887c5d33829c2778b713a9ba6705255213f4a747c88acea4ab65264a3e4574149f3bca79ea3f0f679eeed)))))
(b 115
(b 136
(b 99
(k 0x3e4c3014bbc7d50a349534cd529ca521c9e91a38420606b755ce725cfd299a6204ef46ce13dc9292a790f9a99ee716a8d925d53262e13dc5684ed33ea8c46dde4ba1e569f281aac509c2739ea55d2549cf57c9fa99)
(b 106
(k 0x46ca129499099889d652996fd0fa4dcf541a3611b4c0e2993295a6dbe4d5041d5d1146dde2f8ceb7)
(b 134
(k 0xaac45031f458dfa529071f26e5bbe5313ec147255ba367ca628fbbc9696e8194aeb)
(b 92
(k 0x4f5ba8d1f4c47f19c522365b88c226066b057518f68d84e831bbbc50a94ad05b448f2209b6509927d07b32a3e41827bacef3e5123d5b6568829904e1daff414fd38447d0647e365bbbcad0ddb1a36a598656bd5424b85bb9c296b788bd50135505384fd3eceb1528d96e38bbd460b457102368aa1889e671ac7f25c4bab55653)
(k 0xa3444fd3e4dd3547e8daab0e1509aa1b2f53bcf91fceb518f546ce73f4eb38475be4654cc84779623ea3e529924e81494c7d47d49384fd519aa112ef47d5625d1b3f4a93e53305)))))
(b 140
(k 0x102837895a3f936ab2544d4ab0ab78a3e4d9b5de2a6f1568c66e92a21e78a8c95414db4546d4b448d0598a3efd23e789b64da2a79082bf66243e3e6d891a8cad3fd19789554ee91363695a0ca51a04ad3a5e208541bc41ad6e4d8fa6d9e52d5392af7)
(k 0x1df053f4b1254dd0ef28dba4092a3bdc23f4d301564a8aa64ef6ea34e11f5cec90615193a4094e6ea0a6486ec449d11f5190a0db1f4dd3aef29c43de27d76b3c539fa7695a3e8dd1324d9ba41be52d384f53c5924e9b2659eedb)))
(b 114
(b 136
(k 0x1113d4994c4d50f53ae3a6a8fa7e8fd76893a07257c8eb3f4293654d55987a4edf46cb71463e9aaa4932f92ac147aa620df51c7549099a0d49659f2ab4a4d59e9c20659b905314fcf54f4103673292e98d251f829fc3e9f60ba291f5021067d1123ebf4b747546529113e5aaa708da8d316f9da3b9fe5b9fa7d8214b6549063bd54265faa68db3129a96adc7d7580ae85446aa53414ef2dd1b3547d40df2cf)
(k 0x6aa62a304ab3c7d39dc27e9da5381eef18e93adf10529dbefd40d46c932c484ad6a8fd1376abe49d3a4f5829eed9))
(b 117
(b 136
(k 0x8b2343e65acf52c4f83e4a27791266b251a9d26c12663829363e5033b4ef3f59e4e84fcaedf0bebb4a70324cc33d4569d67aa2d1aa13543c9f20ae7924c9d1277ca060640c235d75733c9b77a3e0e3274fd0313f2bb3c9b6f8448f240a6c296f54ddf2739de8d3ec8db3daaa3266ab8ed40cf939dbe618dd234cf1a46b30cf5458ae12aad2369bbe5aaa7)
(k 0xd6dd15c6722d234cb34df035bfd321a5862b8ad0d65519c7946c8b469353dcef3752351b54246993555ad93b43350519c5d4c902769b67e86fc152122c8286722d9a6d9369933d2a14f0539c9f14c415f21fa2f4cdce993bc474e13b5be132eb669b68b46840e0a7139cef09f7c9ce6f9de429c2409b68d26d3ac9))
(k 0x4b4f129d5a65b34dd3d4ef39ceb2a4cf3dced0fd335064d94e8883ea34891fc9b355f22344b5f2888fe532b53126d1f09787a364da94175065499a0da42d55f29955b44c9))))))⟩,
⟨(b 124
(b 110
(k 0x63b4468a1e21af93b4a31da771f4af5397a43d3b45c7740d8e1eed578887c650345c933c5ae871f26ea9665826a6587a3efd465172bd4e78aa42aaa1224c747da213387cd4f114249a3e88a2eed39c46666f96bb8447d51769ce96a1a92a7a78870bb50f4f4f145cf98c8346968d43477266b19f2d721a3284095d1944887c6d333bb1e6aef)
(b 104
(k 0x812bc3e566499527e92a2ddde6495e459968d0d57f90e9da2e77812b0f7eaa4873be221c48754c43df283a2ea92ceef9aa9c1fe777b8d55e99653a22f1)
(k 0x26aa91ae54c74c710f6b84457a7b9ce40b25355498e7fb8443cff7b9193fde226a93778bd24ca73c5191eca97cb54474875989890a71548fe9e81354090c392559252d26a9539ae63b741f277a4cfd6e94e658b33e4ef45d030ed0bda2a129c21ef940dba77b243ae1e45996779d2933c5528d)))
(b 112
(b 130
(b 134
(k 0x27682a7c2353b40498bfda24aa2e9ba5a43e0aeb35c4d48d51886a7d054d48d87a02ef40c5661e929fa53a4e2670d5349b68892a760af9)
(k 0x235fa7bbacf926ced3c4409da68a9699bbc35c9b7399a7c8ba10f779dae73e4809f2d146ca4769de4e9f296933554f93bd0f1551a6682a5e30f1338ba369bbaccd54c9ba4ef908daaa1eef5191b3dc46cf6eb28cb954cef16749cb39ba9ea9a9298a06f94cc142370d235de93a5a839ee739fe345057c931434a93c48d11a82a8c98a1a51a661ee1))
(b 137
(k 0x21efb414f909b7f9f2f73ac9a917081235c24caa6538c6ff3edce20aa5ac70f41d537ba0611b29384fb27699a2e8da06cf415d621d4b41d03057a7a1a415294354d54e6f3313b86a969bc3c87a969ba7a137254ca0a81c9df2d1)
(b 172
(k 0x28d0507f9d9aa0e97da9c9f679c30f45ced3e4d713b87a9a22f597d898a37054ed27172678939dd3743d564f9533513f93a42ff7589bc3c16782cdd3592ccc33d563d9725191a82c9df2d1)
(k 0x7c90c4c9aa51a0a6c9ee70bfc3e5a26aae443daa276eb27a96be517688999f281aa76982aac8790210d53a7ad1519c205d1b61e7f92759d377ca2ed13a55611ba9bdc31d0f9daa6ef1273fbe5aa0f6ef3ecff3c4e33a59f3507bbfc7b3e5aa67843dde9cb54eb404ed3e4cd9aa142e4cd3ecff4ca6a7083e60aff3bc9933446dde7c9c6829d27b6784d5de1df3586a9a6694d7cb4556a1))))
(b 114
(b 136
(b 189
(k 0x156ef10f285de7fd441760ac940c559ff273ec1cf1b7fa0a81b4c2ae1efd)
(b 198
(k 0x69cb53d3b46d043e6acf4ed0575bf4d5)
(b 117
(k 0x7cccd2740c80a4e630ef889f66aa9c77b1c2ea5a7e8da7793749df2cf)
(k 0xcf34a74a320434cfe67942909b423ad3444fd4c9529a8ba4d55626afd285113fcef679468508bd25d67781ee6f3324d21879274053d0fd1fe0aafa4e53cddf247446dfe779f67ca5a7eb5c3f5c28e9f6c729eaa651561ceab264d53ecfd6ba428292717d351543359c8b4864a538993ec10ad74cc74a728cd53bc43c7b7ca2e7fa4ea7a3677c166e89))))
(k 0xcf3b54e02fc3d920b3ccd933749df2fd40ce982996779eea313a40b9c7791b47d0f4c4879f2cf31c4f916aaa0a13f2d3dd3af1649966bb8429653bf57a4a9ae499ce779a6d5))
(b 110
(b 136
(b 127
(k 0xb3ae2adbf4f726507285534652745c33e6a82a2e5c9f6eb0ee22f3d435421e4890f4714f455234a19abbd03)
(k 0xa5bb5033ec25e969b9c6ff0499c476eb135a5a668d94b0ebafc14cf3ec549ee7dcd706296fd264cf3ee770f0666e88f9b50d3748950bbc92a4eaa94e08d92a5b054499e2084dd06cf8690f3bd36f915382a6a8f9f67ea2e75a0677af41aee176870c6cf77f9263b9f652d1b415277589ba647713d26d3246c9cd72f4a97c89ac6ddeb9))
(k 0x21eef3f4d90214f232885414e13c61e4e936f71de87a0a6e9fae95980f2a79abdc4ddf293bc429df2fd5e93507d9aa0210b3b24e1eef49ce940cfd63b54e33b407775c14550eeed3858ecd))
(b 119
(b 130
(k 0x1952aef4a47d41482a340dd83b1c8d4abb4f906ea0aeb4c82f60a997c9dacd095779028e9f2829121374f50d6ebbd052a49b4e88ebfcf93bd1a0659e91b8ea3e9491aef414cd3fc3894e8693646be532d10ef17a82be4ff3dd321a48927e9f1ec3daf53a47ced3acff24e829de5ebe52ae10a6a35a27b905264e1759e20ef0529cbd26df24353d1f49d235dea3)
(k 0x11b3e48b84c5db073bd3d469fe7c97a54cf93dcfb4fd1f45cef4d81de6ef946cef47e0a236eb41ce3265013b4dd24c2dbbd271277e8ee49a32f953b44a11327e9f6264d93f4c7374bd285057580773fc9d324491ad12f4a17c8dd2f48d28d05749dacd))
(b 115
(b 136
(b 104
(k 0x49e22a6a9d1d09d8c707a589bc14e14d49b87bb4dd11d4d9fe38bdcfb26e49a9693a3a46bac4643b93a0e868dd4d50d878339134b434bd9bbe48d8cf2366a8293688a3eef)
(k 0x136f93249307d354dd20d0e3284797479195260facf20489354dd54844aa4cf3ecef46a9c779a64ea3a1f3373acef19f1b40d1f1f5261a50529cdd33d5221e6d3ac89033c3d5231a0e709deed1375b90a4dbe51aa11073fd2740d1134e3a24ce73dcd33bd29444fb1df3b879053bd3b4ccfd3ecf749d036e886a9ccf2348941452e1e93a6df299))
(k 0x236e93bc9a9e27ec3d031e27e92a4d8aa82be5aa719daa7284375fe8e8ff709427e9da0e782aa420add32a3a5494288a652a2643f60a94a3ae725c6e9fa4abb51a67846a543e8a72547d9997a1031d1f48d87bb4468f90652fc3d4e4d8a75e92549d1b3fdba78bf546c9274d9))
(b 121
(k 0x112853e49a9d27ea8c954444c88949cfd1349920416e1e81a6d466b98ed1099d9d469aa3293a4250a0609987a06a34d875a8c9f264d55398ecd0f94e81edc2712849529d520dd66bacf7474e113a70bbc2460a7090a4e9a2f94c899be51740c6e9da7ca4e8fa36a993b05474e13dc3e63a6ea0a709fa9b3bc565c288a6a8293a7ebc546c9)
(k 0x6331ccf0ef8e9da3b52126cc733d2a53845ccce13bc0bd334ca0663b9d1a23ae1374993e5054eb24e3046bacdd27ca90f9469ba75a024da2270a7592152eb3e4c73bc9b1f2819fe869fa77b3c8e882c0d17759fa15dde49d037ca35421f69f33cf906b7ca06a90f9999da77a354e0c69daa6ff45d3309bc164eb3a7a9dbe51f3bc469de67c6c9b1052fa9a69a227d99f0351b44d9)))))))),
(b 187
(b 189
(b 141
(k 0x4cb45210d1589926cd4cb9304bd1b27e87ea8fa75e9aa69982a5)
(k 0x1faa71aa90982f71b25bc142ceb2166d92060a67859b3dce54cb3485ee1acb36893c1536cc154e499ea1053ab54ed3f4c97386cc9d877b81d4d6a754cbb26471689dc298d53840d77b68a4c57232af9cef515a7c51daac18ae6794a9d8d129cf154ca50d149c14bb33c57ad96614ac1b3cf7364a93449954c2b14e5d9ce68bd5061e282e0c930acbbaeca933ca60e18ca0ad9324ed067acebe7abf536bd))
(b 165
(k 0xa735c376927393e6bb2429a96a493652a7635c9b5ddaa5caf42ed4b88a827394a57972136af2ecc1294b96bbb41b74152519539aa26471262bb051afdfa9b3c57a384ed44498bf4c16bb644c8afaecc14d63276911235310756aa6c712aa6aa62bb73b8c5053292a326ba024d50171a427093d3f4b76a8388eb7956c870bdbb9ae9da975536c4f53baaa6622d1)
(b 219
(k 0x43cbd4c5490fd64835e324fb64932f4d15c87e8ac6b345aa4c4f127d0533dc657ded251ae4c9ce8286b97af73a50f6a9a21771927dc75308ca9d4b36c763a6464d86ab064de554787857b24c1355ae465495e49b1118c9927ecc57aa5)
(k 0x6ad4cb94ec358ce1d9362649b5ea940ec0f52926689c615a96bd96613b8cd7d230e77193e499a25c8ac346327e94a71d2cbd9a2d73582ce327ea9d530e952bdc77192d7375374f))))
(b 115
(b 211
(b 136
(k 0xb90e335a2567354ad2326aa427595eb70a0c164e71a1e234993563294846aed19514a924e992e62343)
(k 0x235ce63264fd29ca30f33dc4abf49d4ca2276b74a9384232e771852ca4469cf112bdda70888cc5272f4dd48d2122271c65facf1435e9ee4c9197095e5952126426e22fd09953b8c9d82b64c1143829217e9ce6e95a88a1e6088cc3d234849b0af69a425096e42ab4bd71893ab53153c2154e5d9c31943c07f194c64e87d0deed5))
(b 181
(k 0x33c992bd1154c59d324d92f431e2988eb2bcad446ce4d9c605f4c9c66adae6e222a2a329ea4acf4d4f3374829fa6895e9e9e6993844148d1784098c7b2799e5eaf61ee99384cf2f92ed5a1e3c1334359d92132a718ce154c21d4e78976a99c21faa74cd0daa234d5384af26cbb08d539c25d9ab4367a94265a2988d671976788fd1acc6648689ab194c50d4444f5277e846b9d0d384d58cb3e873b)
(b 193
(b 140
(k 0x82c84a71a28c9193c49b59c9982b64c114382a46758b3a9cbd2b48295a67d0e326e848532a72ed05286cf9bbf41324ddad23b38d6708c6bd8a2bc49b18d010a72668b0521e862eca726c388d64da64a18d64d98e3ef7)
(k 0x23ea32ecc1088a0aa32adb2053a1d471f689c223ed10a2b9d058fa7656bb5212ece938549679f410ed95395a0cf38bf5a273abc146a71f9c2b90bd415b27382f546cf3650547caf2ecad7e84ee4288bf409e872f4637ec7da299))
(b 199
(k 0x414d538423ea1b462206aa9c771f2b5372225ed0cc982b8c47db219271b3dce287114853b6894a6e857b4ca556972ed13750e0a909aa06382b44415a6a1a6a4d54331b563ef71ce68a4a6ea421a21da0ba725c6b8f8828cfa75ae6e19e35c7ceb5fd379190d25d5a223434dc20ad5bb9a29bc7d7afd)
(k 0x9dc346a99f1f48c419d64d9ab211ba86a229485d8a8bf5695157b6a9464e973430cf7e94e9b97a70cecc18c8465ab452753b5ed0d137d1ac6bda76fd91815ad5d1cdc7eced535ee42e9)))))
(b 211
(b 181
(k 0x4c50514d3b649a299053cdda2609dad3c4450d2635b542eabb3b53135ab60989ad338f33e8654982e32bc4647b355765897e56a62769364a5313049b578bf2a5c76705db8e6eb395e7b853cdd434c5924a42bc8d67cc53d4d521385da1ab5b50d82a5)
(b 193
(k 0x346cef50d1b3836747112e41aad95d972769825ea4e868395a2cb053ad3b354992f4ad0c6e37a9ec531c64642e5ee739da19ee77190ece5eb1e07ea8d7ad936caf3b5ea9b09bbf59276a0e9d9ea6a8264d531ac4ab105464eb6aa7683aec31f438ca0e909659bae5b263cf5334ed364415a26697f0706aa9cd93371e355353cea65fcddc66b)
(k 0x1c635c14fd2f52906bc797a4dc4dd7b31344c14d5fa7a837552689ae5c97a930ea3599e5ea9454a76f576acf111762769b6857724c5b2a5474ddfb190d14994a759ba56a761c693548555fad916ed13dc7e9eaed384d609ba4f1e2dd6cad26d5306ca6e76c3aee54bd4eb5eacf21)))
(b 203
(b 181
(k 0xc3d6d375ec48532749fa19f112c5a23f429e86bb34535719da6b3043a536434a758d929b9ae15b94a6ecf2acbd484bf76982a5)
(k 0x13acf529eaed3647a9da86a3e9bc8434642434e73d5312b4dd4a51176a460f56895a5ea820d71f919bba77eccc26dc613e5ea9ced3c4dd3645057a505a28c91a7895a6e9ec242bd6c95a73a6dea0bb8cb54c90fd53b64e13b454c995d96e9eb44dd3599f270a573ace80867a4e9ca8a6c9ac9b28b672f6321a26b4dc232d52bd9e42e9))
(b 107
(k 0x1ae7bc7d533a43d60a6e9a2158a9e1c61e22718ce932bc8fbd4c60fc0f54d254358f3d57a3f5111271f3d4b92bdae1ae7197321159689ce6781d8d75f82882bd4fd5e85ea4ced365af1fbdccc989d6b395e0afb3b24324533b6ce5e95e35c4459e86a9b8eb70f)
(b 99
(k 0x119b397b431b271a0e3dce36646b8fa225785395e7ba46432b6cf27071aee8629891aa78f5797a0fd5e9db4336cab38caf34cd752c3c12152d7d872b54f51dd20cf71aec431acab2b55303b59e17e3cfd14eceaf2f425d92669a65581d5db3157891a9ced5fa961e8fd6cf5)
(k 0x2953738cf70938f9eb210a2c8d37829c686a22132d129642e926290a3e7ba4a868cf0ae6e056f738ccf294f53a64663d5a03f1d83c573d4214bb079b2a55e8192975d9acc3a3ef50e9699625d9825ea94c7330345776788857579c20dc936a99e7184bd94bd3b4af30460b84a18d64bb3f1e21a4bb24e30e35d95e851760fda1cc5334959e90bb4385aaa0b054b0f)))))))⟩⟩⟩,
⟨⟨⟨(b 167
(b 180
(k 0x88a12539ca192a7394632f64282ccc142cf5798a287255153d4a5376f94e326770f0fd414c69e95a2f2b7c8d3d43d435397a20d8953d6d1a543464c92859e51d192b5cb03)
(b 189
(k 0x637e96a50abd1d047d7d7690a6ef73243f70e339a6a1c0d1b08f7e827b697e8fd068d8d609efd12129dfa87394b9414931fa1d8d68f9b89092e9ea86acbf50531c9c4390699a363191d38d1127b2139ec6bd)
(b 126
(k 0x14d40c535215460a7ba5292a7a40d213de327a9a44264a909ce24f9529c793848d58d219e81e577274253329d1b5454b25c4192e7ac841ba363a851094467a73a9a4a53d29d518e9c214ed51295463a5d1f60a29c951b4e190a4c5460a12a5d235252ee3a3e9cec9)
(b 90
(k 0x5951d38d291655a9ba7eab270a3b3d0425bb2792a96999ce2074349d378ea36e512543cb4c65374cd517ea3a8d9c694b3c2cae1a68b09eeb54a4e19eaba46c958e8556065ca96f5464eb37c189c5d957993a67377ec845768610edf1be4ebd97ab79c616f9e9854f50547486068d88cd2d0f4dc4349c934782c99c5f2f45d1ad7305)
(b 72
(b 207
(k 0x17a7bcccfd494a5c0d23137366227ba8aa8a7a92a5281c9c445ce302a8d64c9104f79285ede4f740ca738e3b0f)
(k 0x3f52b61c25e5694a434b4dc54646649ce15efd9ba8aa59d70f14b8ea8aa69ce75809edf43d8c5f1bc7b2e42766941a56498868f9b9ea4a4fd414a75452113747a963790e3d8c687c267b2703ae4e95a53099e90349d1b48622709aa2570346c4ada74b43d371ee8492a53a37278e95f4ecdf59d4753d4b3ac2d64e88a4270cf4aca3a87a225e972aecddfb55))
(k 0x8ca4ae75154d3dd290aec461e7194b8192f1d0bcd554760d3388a4a8e853c9cbd54632fd))))))
(b 159
(b 147
(k 0x2bec93f4af13195aaa8ea7e6c898c74c948dfa286a1325314fe2b4b16f52e5703072bf4a3aa897a3926426568a857e128b48d4b6e96166cbb62459234435432ca55478ec9c20f064399293a9608fa58fcb390f2708721b251591830b3c8d1312fa0a6eb24a7484951a4a11cc9628515214c95481b706712ec61255270f)
(k 0x44a06b5284c950d0f115b2833d7b435551981aa44ba1e9e97a99a4e579aa49ca94259ee111546a1ad90e59380ab3d579528903f578de242af49d2e5494f55146aa95957a3343b293f1bd4b49d3150c4cca64853157a2a976a898ab451d275695987a0d1d1335ea1e9faa54b17a87d0e06fd090b5515a595e282fd42531434892b64e6299307))
(b 155
(b 172
(b 207
(k 0x13c10727aa8b1b5cce438a92849ea32f42369397eaa1658aa226346ec65ea5c0bf695646f93a329b97a98ab45ea1a88a328da7625c932b48393b744de4e0cb274fc4ad2cce5697a0e2f74fca740eab1d)
(k 0x5653d93b7ca3a7e243474de968da7627a9747537436c6b915529a6210dadd55314ba360b97ad550d1ee57cdd073317a4650d2a46f1073151898cfd4f52d1951e3a37d2546d0d2a4836ec0c21aa181a7e113274fd06b1a0e4452ead))
(k 0x25ec6f52d503047666b9284937b86eaf60685a428aaa44195256ac608ebd687154c4e34850d47d334b9931114b56c1c9089fc749358c12f1d45697437ba124554314b8a9126ea4c8f42423a97288f241ae64e4456324ea1c7445b754781b7c24a89a39be6aa2262a8a9887395ea328447d2651a7a5a9aa97236aa8289eb7d3b444d540dba16a64a4edf41cf5103549bea5997432863b1b))
(b 166
(b 141
(k 0x11f1c243e86959b2839fa8da3e50d33314a1a668ea4f6547d064c4af41cfd56c2c23b1f49d2b2269690a4a4188e90651c9d1f46c974c6a623a6706d8e9472713d7243d631cca51bc17c892e8f2528e66713c97a1b7c4746f6c837c9d1f0a341a3b437e8d92852b8d88fa871d4ac17cc637c9ca1a4a9ea62369468f8f2936f9554f48928d1f045976628f9128dc75a703)
(b 120
(k 0x1a6b29c657a166a98a508f68d849d8d31246418c64997d37285bf0f286929fa8d98a4dc216eab0992324f28d97cfd485be50c751f22a92852e2ab1972df32cbe11db0a96df9094223ad33f61697092c0d154f5a61439e9cd614554b1156a96a9ecc450cc691c7dbedd)
(k 0x146834944f60692a3ed34ad0727a8ec6c2d5ba8e9c68a95edf11269a0e7e95e92a5621ed32a51d2be060415ad2c5a9fa89474732bdbe630b4bf50665a36959424ba0e4ad1b2e5434dc1cd1e81a865cd2c92a06a1c3dbe15e54a9e50a563298a8fc0c9741c50c6737696c3a8e131cda3f5348d4393832e0d251848987b7cc705)))
(b 156
(b 175
(k 0x2171123ac949d1924c17d06448a0a0ccf518a7234af56992fd0fd8791295a3aa182faeca329d262241e4bb2f91a36c7592df)
(k 0x11549cfd33c93856a66d752da6099ab47eaf7e992286fd13157aba64a22d324c83878b4bf4998a5a355a91906d324cc98ac2c15e64c2696a19637e8b1c74fd4fc8b4dd1924e2a23b1528d474ad5393915324531636ba4c7320d193f422a97318e69b88eaed274387b7c2ed5e5e8e2649161cc8334cc96794e25c7324c69992b922ca742e962e4492bd0b3f4bd49c83325af1b))
(k 0x4c63b0307eab6969594b3642b622a5c56169397223edd4451d4cc4b9ae8eae51538d238d89321d1d2224cc18512a1ab4a3475fa6c9bc5aa22242dd21c03e610fd12ad475fa6ca0c485417ea22958aabf63a8ac6c4448314d46121aaa3efd6ea2a2469fbf53d4452b52d6f455435687ec8d1f4cc59e4699a7e952ab1b50e3ad381bd4df)))))),
(b 144
(b 157
(b 167
(b 213
(k 0xda13b9bbf54e5796aa299e7b886628355ca46b149533caf3c8ec6791a5a90d53cac0dec59194e24eb73196a086c52d4fd29cb927a6c3f4af6a8de62a8a5a8734e8f61ec9b29cf2ad)
(k 0x7ba1e8d91a51d3191dcd0d06eb24af2d4773727a8c93a96945919fa3861e0c6870fc739bcecad13d7b9c25b965385054749d404595ef3db98a9cb4f7959fa29d051cc469fa7f9bc9c4ad376e9ee11b2b43d8a11a9d2bd5a7b))
(k 0x13b3c408b5ac05055cc6cfd2b412d53c34f16a9ba6498a5aa0a5cc8d0f4ac27b0fb1916789fa27b0f49a9e8290f3f51d4ae461c3314052954d053c55b0b08ec6d0d4edbb03))
(b 166
(k 0x2750743d3348ce1354dd13d94a8e20f599193a4ae0a2bc48d4686a9e8099c6ba74ad4cc29da6dd97c0c20cf670a5e56870d8d1b3c646879ba15f2d53c19ec696ad5a70b0a74ea662e7473761e0dd539e59d25c5a9ba56a769e13ac53d83cb54b548cdd20a53a764e25b2f10538b14dd0a5d14af4b4f1565aa82a9c6ea969ea0a0ed72a79a67894e3854f524a73c49ba9f0591ad4cef9)
(k 0x11b032bd1b11a8681e66e8d8ea5a889372548d8295ef9284a33f4e11ba83a8a24add29d3b44519415498d823a9581b5c45c14fd2e40c72523b1b4b6665ca06dd7aa1e70898a5ee14a511096d250f4c4ce2a85271693cddfb054342352933a220aa85a360a72b143f6b28291a4dc8d5863aa72ba96846a6f5743e1a5845ce3691d150f49d554b45651a828d7377eb75f2c92d4f1)))
(b 140
(b 167
(b 193
(k 0x19563052b42473726d737eaf4f12d4dd31416f318295a96a926293652e569ea328d8b72b4a73166ee90f153a5a7095e2bc653c49b9e81573d428d3312752b4de0af7)
(b 83
(k 0x18b51154cf2c4a342c9d2bcd938c7bb4c2f662b985eadc659ba9e6ea1afd)
(b 73
(k 0x1e2b5364d33f4a72dd0d3745a85661a91cddfabd314465565195e729ba8583ebc50d26d3d0cadd3956a2153d4346543da6f7)
(b 53
(k 0x26ea725448d3746ce57eaf4ef3150f374465366296e69ba4d942c1e54e13187bdd6a92898ba5fa10f7bdcda60ae931fcb534c29dd27b95e839ba176315e5a92a1a6a72d5ee819b2859ba16e4b8de3b18c29c76931cc6b08d2096e62ab42be8a56856abca77e8dd3ca6dd34f)
(k 0x4641ac979993a3295e1a76f3cbdcd93f48694e2168724d6e3296a15a8715c4f4d98ae916e718d2858655a95e4dcb521a0b96e4daf5fa6c82bd5ae3375a73b)))))
(b 175
(k 0x1253ec093a7d45194edde15a6ebbe16e919ce549cd31515354ebaa0a3296a194a3699b212f404ce83ad491c2c56b4d5ef7)
(b 179
(k 0x692acafbea468abbcd33f4fb3140d47e519c24ba3a618f643cdd49882bc5254a4e191843e629ed8d274a45ba52709fb4f56a56e908faca788d46130ec609587aacdd498e943d272755a236e53850524f2f43ca6bc6464c54d3652f3845963a7095ef14ae66f7)
(k 0x10b2312387aaca32bcdd1638795ed3364fd04a96e86bf4ef3de460a71f92b234acdd14d26e902de3aa2c8dd282a0205169f0d4c51f46646e9091a8ec6a3a0a8ec6dee20b1b4ed2709794ce358e3626c9515a6eadc0b2da4ab4f568b2d3cdd254a7a3c351d74c8dfae5))))
(b 116
(k 0x29aaf414c940ca10299071b72a16fd494a290f514a7065418aa28a9b2164a7a508eb2ac951651fa424a832a6ce5254a1a2a4e28ae5484f992c35d2096c35d246d065092ee52aa8c84dd164a4be6e9e855d93375953b86be51f7eb74e10e98d96549533515ee48cf95850b4dc7c9c672c6c48dd2cb7e848dcae94cc53a030343d2b4ec9d94e7b8cef9868878fef73ed07324fd3c5c2d3)
(b 112
(k 0x105284e31018d95a6f80fe398fc6720c5391a1ebd759371014c64682a5ab293786af5f285bf4f509ecacf9829d277a4a8a9d6789032ad0b235ea3dda68688b0bb0d2547b3ad42d939c41a5270889083678da469163da9b0d454a7779ca7a9ae06a8343cd77e9ee16ec351ca34ac893e49543c21cd7449065b93638a3448dd66b92a7cbf60a0eb8a9c287a02df23603f91972ef6f9ea72845b948d75ca5cec9)
(b 152
(k 0x7b9f30b234fd4349d3ac759427c83a47f269ee894c616414eb7e9a6b112791a2207bb3c8d0d275f213b65bf4f91966d4b4ef1fa7d17a9d7491a78b3c87a167ea365e92a82846912519169988d26297c8e1edf1ed0b77a562f4a6bbd19204e72468799f05758574a31f443414da42a5aef09a869fa4b49b464fabd0671fe427e8d23d8b71944515d471ee0a5c86fc84fd4d89b0d4552247b46a55f2c9)
(b 156
(k 0xdd11d2096ebaa0a08782b7cd332869ca4d73764a595254a54d4148087ea4b65455ba654a91b495152e503254eb3f458616429d64a91b8ab742a9233bdbe8d86ea45fa93c151ac9274a32acb1)
(k 0x82bc49513b3d5ca276b725c797c848e9e53d5dd6065a2c8cf929c4946b91b2c5e94eeb74b3cb90dd255be4c49572a1a15986a9d050a7c6cca9292f4dd3b4853329e1add083448aaa1a90aca92b74ca50a62957c832a9c954646d22dd6c9)))))))⟩,
⟨(b 175
(b 124
(b 107
(k 0x11f6fa62dd36cad1dc11c536e98cb52fc1fb1943d1d3881ddba7179a1a6d9c7131556596a3ccf53f4f907aa4c9daa9f279c85ba71a34e72327b9e67380ec9e4e9bc8f11c631dc485e688a8a8a9ce536eaec1318ab9d1d2870d44cdb15599aa6a29b6b3a7ea1c9444e668ea1a90bf5bae5)
(b 131
(k 0xa0aac8d28ce522cbf18c42dd6798c6a186e91cab2fdfaad073aac8918dbeb5)
(k 0x1aeab0636b9ce1257eaac9f6ea3a3743f18d6ae50ab39dbe5a853d4a3b16c5f11dae3193e2d4632c45596aa0a4a8ea26d772a4c235625b95e899465f9ae374bf3ad137294a8b0ea17ed72599a0d811b4b4e52549b743aafd165a8c6139a7c854b4cd0f3dcfd39e1639ca189cc95115451d485137ea62dd3dc495fa8a9ae7bafdcaad)))
(b 130
(b 107
(k 0x24ae73cc43d36bf27d193dc11a86a2e0a7b9ceaf1ce67a323a91a1ce752360a8897e798a2d2c77234f308fd2de68ec8423a410dc8727c3d33053878533ba75babb03b4a9625291e3cd053286b44a1a1213ad9e7284cee1e6bb4f49f22d4b4148e88282a96b1b3c4752573b94a61dd1d1ce8299b311ac1dcba4a8d74305b90a670d318338a69093c495ce6697e07a727cc3c2548a729ee631dd36b5)
(k 0x39d5edf28cb139419e829ca9cb9d0d6f9a6b536cf30e75b92523a82aea394d7928c6df3b53946ccd5a94679a4cbf073b3df214b19dbaf916ce51d416b21c3dce728670872138c7515b27c3df28733410bac9baa39754e5615463ae76f887a4add10d4ac84757c98d6a9b))
(k 0x45ad4db26c75334d709b1d4c52056a439165f87522c9b2fc873955a2d55255b8c2fd5e4596255845abcab2ecc56f84d9e682add9617e4aaeccb2bcf728cab2c428d165d92a3493a55c1552d9)))
(b 187
(b 147
(k 0x106cf0f62987eaaca33950632c3c55644ad481314e749b04adaa67b8d65da7e528f6898b7087aedee709c67391a72ad4a349b2489a8603aa457693384cf739920558fea68332d430cb4156a389620a7631d57670a4deed1)
(k 0x47c5369ad4b71ae649c6af3741bb1f649821f4bb54cb130493445a287849a56d143caf305c6a9354831aa6e812daa8324dee15f8fcccf76485a9ae832a4cf33513464937182431f444c17c8445baf950ce358ca645aa4549625d956930c15591f27d6a529168368b940935d9ce72c7da278a4676a2616a5b99e54a26d17198acb))
(b 199
(b 131
(k 0x1d6bf0ab52a120f155a947d22dee739ca62b04b51825a9ca0dd5da0a5bbde3e569da1225bbb4e588b4418d6a609fa6297e679b2e3)
(k 0x78bdced104769eed10628d72b6886cc84c13447e982649765295f11077648c62ec776895e484c9294ed2bdaf1f43c2431f3051d689ce879b2e354be4162d11d8c65683b59eaf344a524cfd304d5046ac4af62b65160dd88b24c1344d954bac294a96e95e5a828d26d5494af2a4637b824add54c7d11648831766097e88906d7335c62c41bab2c95eea9284a3354ab08b5abf4cd0a3305fa5dc45a2e5))
(b 181
(b 147
(b 124
(k 0x58d56cb22c4498c8714cf90f75594643a3a7b071a1a2e478f9528ee29a7e959eea91477c838aa4a52ac8624b4716791cf54544c16a1392a3b434aec6082b545878aa4b5474f735c1e2c93dd6a5597e9693)
(b 112
(k 0x8b29c8d1333c10e1a73be4438f6eb20a6a9f2d920cfd27aa19f289a7e95a6a55b8c59c864194af7)
(k 0x3dd5255aec49952679f27189339cf933d1352d564894251882a24f9464fd4e4e138c44a62a1bdd6a18c8358d133e4384be1f96a31a4d62d120a759e27c8cf7391a1cecf0dd3de86958a6b1a26759e2a95d826ece4344c4653678a46459c2719ee95a266310eeb03f2a4635ec8652be43c6c6708b60b6b14381f3582ecbe3584c10b5c8b20a4d6ac9)))
(k 0x8b3ab5582f7234e714338d4a6c9168898acb26c16ab3abca3444e316aa53646b4d857982499a36754d7b14368ac6e30d990ac6b9aa66ea26a19673658271a9552f907eb54a532ca968916889da222a92edb20b18fd4aa9315920b6959b252aa47b2b4d520d5eeb))
(b 147
(k 0x18c2c56a45996933e418dca2c6fd4848b49bdceb15e28c2792631916b57b9d6c9045b4d5e092b190c8316cb1a4c6b22d6a65b8c4a98aa59ae49996d91265b93a4198250916629761677c9d6729ec3e6f62dac68352c65a4cd755845bad5f35d4348d4b58c106632d97645a4d62d1)
(k 0x57bb4f1016c372b688e32ec4ae427e9c6b1abca12dcad4daf6f9146569da5f9625596a67a225d99257bac24cf7689b29198a75b2c18d1132c8b20dfa8f9f2759922ac8322c7ea22ad32cbb68841abc932ac9f22c6ab22688864599aad32dc6e5)))))),
(b 112
(b 176
(k 0x91cfcfb0ab21e263d889a55921ed1f495318596eef4ad2711b7e8ab5661687bc41fc9654cb9325365497b3d895d3ca94dc7b42ceef90ab2dcf645a4e89bd409713419165490e4f94f0ceab324a7ae49f3b85ccad0b1843f1fd17284f6eb)
(b 116
(k 0x91a7c5c93e388ce39829c5cfe809b64b4ac5595a1bc711dd3e33c2c1070d2e95a3b8a6329124a96e758ef2dc953ad728b1237e9aaa6a527d9293452d3550f3edf240d4f42d2307f2e8de308ce22f512bcec15e525ca1a969c648a2e80c4dde9b)
(b 136
(k 0x77439fa7a92b113ad5138c6493d64c5d42d4d49d2d7c87b2548920ca10fd0b26dde71ca4175b6a8a2a96a9afb)
(k 0x7ebe4b93ad1145c4fcf17e85361a94a6c7b7cc8c4f87cd5529444fb229aa07e3bbf4db5383fbe52b0f3d422dd66a9d2428e93acf97e81edd2d56da9a0ee7b7a992030d34f62bab52385cb41761a4a55145415d5f94c34ab2287f4a8a92e52d296758778d9427b7a881c941dd7d55a9aaca2291cb61601c65a8b2287b1945d1fc674aca53d29d92ef))))
(b 116
(b 99
(b 167
(k 0x1a261384950ee4392655a9c0432327d92309ba2e956359cc64a463591a0d649c8c9f7092d6ea142e5c20ce878fcd65593e37a441161a4ec9f3752a829b6558116526b435a251d2748d1b43c1157a3bcedc27f)
(k 0x4ed0e8092b452dd2936d053ed1b38412d87b8522228ca7190a86bc4214d149606488a62f5031fc918d83864a854b4d185891b8c3f8ae35a1a43a143597a3fb440cf0b489d23fb86760dd43d14e346ca723655b4505244749263fb8626ef))
(b 91
(k 0x3c4b738485a56358632e50b758225d6d12dc851946b36e4e70893b446536cb73846b3c4e99d8ac9505d6890e21db64286f4a9c232c4c1ad1a5099c0ba2b90a1913c49324e14f9223f8c22850e5b8d653)
(k 0x3b94d3e3f8ab499d6918ce15ca721c7a9ccb718467156931ea75a5c0ba5338d3e7f25c6c20c9f344935383ac969f21ce14285596e75c15252143b8764195ae148c2c438ce6492ea58a64aceb0ad95be4b948e4e03bbe522759a2a5a06ad19ca79d8fe6b)))
(b 111
(b 88
(k 0x28adb7c964dd10cf13d41ddd6348a617a74c65c25ba749b07ba2896be50349d0b216eb45cfd6e88bcdd4525aeb8898415795ba5334ddf23a606879d63e52b3d5033ac8b1f2dd93849e6e87a96819baf93be766b)
(b 144
(k 0x85a74f51e44d1852740c6b404fd3ec1aeb27081ad3ab71cd299384ec046b818159dc9f21c7b48be4234d64d9163d86b1ed3ae9)
(k 0x74a7556758c2771fb0d09fbbcf1858d609b2d7a94206b3b9e41d72742cee9d29c8b151564583bbe4b73c4f5538fd234c2758299361a9a41f4d67706b939ea3d9d2759352214b4ac7b559dc42cee37add3b0506b4e8f204955a6327759fa5ea2a49c537aa1a71942d11d2091a79ddf2898f27881dd1a910f1a5a2a74a7497859a2e10d61d29b42c8b1ac1cd36458d727349ea3d94295)))
(b 110
(b 136
(k 0x25d0b40cfd0f2498fe13d4ec9c671fd29544eef903cc5616ef11b1ba16278ce398d65c926818fe24bd4a1)
(k 0x20a658591a9111406f0b54a744548a6ca0a2483b994e1488691947b1c4708f6938259a4594aca937c65829dd3a9f0353b8ca49a8a127329dd227e83ae2a773e4fd4eb743d60a9514524d273f52a49d1913685bbc85bd4eb8a82b2dd5526c871f41d30b4d927130fa468a924cee4399c26ef943c9aa89f67a9be8dc9e0aa7))
(b 117
(k 0x7724df277b741de0abd13c4697a2c8a7a360a22aef414db6e97291a2c6d91a3b8923292e36cf20ef8ac2d0507a994a68b4ad3a3d92a3e47b4ecbd48c858f64dbbceb42a7c45841c2cf522e2a938ceaa9361928b26d2a358ef28a8ab544593627719358cf1d42834a2c7712c8326c6b06b7c9eb2782885a4682ba4919ba46a764fbe4fb3d5b6a7)
(k 0x12a937c9d6419de7ac6c44505649fadf1f232a0a12634be52a74a6c1dc934347b7ca067d942789fa7a819cd24fa763dbe517405033ecfd07e3dbd52a6e81de0a77a768183bc0e223e5056eb241dd12f53f5d6a9112a5a2a819226d8339dcdd255053d49f3f48b0e24abbc4a90522c95374ee4e8d6eb648374f282aaa6d9748d0ee498c2458f63ca5542b9))))))⟩⟩,
⟨⟨(b 146
(b 124
(k 0x14af90a516e833b21d534749330cef40c21a937cc6c24df231daa52a6609355b1dde065b8aacad295fb0b109a99de21e77a36f93c4fd4b5269f9869d89d9cd1d13adb4c50d42606a913b4d55683a0643d195155142dfe494ff51515435e214e7521cb12349324a07738d9c839aaadfadf)
(b 120
(k 0x1e280c744ee02202c73ad0a8d9fe85c54f90ba9ca426d8f11dcbd36e5a4da7442e3a88a0a23a6dc04f110f8d98e6fa170596849b7cdb2e49b31d0b20e759be85cd44153542dbe8d9724d9762aa7)
(b 132
(k 0x1fa643f5aa42d325392615182bf4a76faad03216529be81afc3f5362d916061a8bf50950926b91155c94e4c9463e4df2950a425b628c8b4984ed733f1ec432950310a829328eb7c937eaf4c3)
(b 140
(k 0x103092f49d514a8a4a9da6a54a16a2bf40773cc24fd63c547e89aa1a32c241966aa2bf4195de869131563a14a336c0f2bd7e93a06afd43456c550a4aafc9f926b110f484f186a22135639b6f182a067f9353e612206ef42d058a81aa14ab3fd37155154d41d0754d485b09fe9b9867d11db0a542f4ad2fd0a849324ac342a57285b6dfaa7)
(k 0x4caf53b2c48b42cdf081b1d3a558fd5c9de4ca167c98656844a14ef2e4f91727c9b45d172448c27cbf48d5fa12db)))))
(b 176
(b 132
(k 0x264265b250a2c63424ab04cbf67e819b2ad2ec36d467e94267a120b94d8f69fbf4934caf442c9b4c9725590269a366f84b532fd285010c4812e516af25a7e9d62d95a63863c8cad4ce1681821c9355bf4ff235be13250abd16a7)
(b 112
(k 0x22d7285c043ba16f92a422c468f62648d214813650985dc55a8d9526f89b284fd29d2715396c2ca97c8545fa8b46c439564093256535318a1bbcfd1dcf6df2a61ed510a15c7b5eca53f4eb8794e63a0654a164b88da84fd42df261b3c1fc7b42df221d5a81952d3)
(k 0x1092aca330cbd364b90f955b6cdf2b41e263952bd15296a36f92128589e4297aad2e4d95588db8d0b424fd43ca95898609bbdae48d952f92ad0b10b40d8ead152c337d4ed50e38da3a6fa2aa894680a1e09b71be52a11d6fbf4f938cd928d015e9861fadf2a4b925d010fd85a3687be4a330d4ebb)))
(b 161
(b 144
(k 0x8db0c59d370142cc147425b114ee9e99a3a5ca86a9a370343c4e982bd8f253861c6c9354e5a54c9b3861e2ac9b21b1b4ee8af9)
(k 0xa2be515304ab424af40ccf1096389a859d36bb8c962f941d1d2b459d5e5dc2db260b850d09ad8e128184658e5893a56c2456c0cbf9c849b7d153c50d50e1e61a3a46d3508dd655e6096242d392a54f0d0a7a893654a764953585a5b090ab38d094d94e9baf63d952859828dc65f2d5))
(b 121
(b 144
(k 0x28dfe63a2278cfd5324c0af3f31d7e55a230143d0920294a3a7fa1f03)
(b 140
(k 0xff09b54ca99a89bc34a949884ced4324d7b2a51b8cbe4df40c9da465ca6e6f952849822a52353826e76f94fd230b99dc76322145537cf91cd4329ca53049340c4754eb9a089fcd56b48cf90899f94a7ca073b24e5afd)
(k 0x25b01454819f2c111d818b64d9163dbf50d37c13b2bc6602919e27fa06132f911b26e3ab948d420aab922d261356fcfd030b94d8f645afd2321ccf1235fa76459be27e5726d3b48d2d29e3a9924dfacd)))
(b 111
(k 0x10d0c13acff6a99aa53c4c32064c82bd0e70932fd425aa6c94661a2c0579fd8e9fafcab6d887669b26184cc8d09246f940cff6aa6c1fedb57909484ff6a9c260a220c36dabc938585e2559fa1270b55fa1aac1454e1364cd8c82655e66c04e1304b39864694a5599a4c9a61095595e58b54bf08b6a9b6999fbf65b0b)
(b 106
(k 0x304137351ddf27f9e28ab54cf156cd0ff4d59a8e8ff3e4c34dc7740daabb2760a99ac051d5c98285a06db0fd5199a4492e6186aa94fd474db7c85fc74c33351613566a2af10c36a95efd85c8c21a9b282db2a5f26fa2a098bfd5efd36d9e0bf3f926a999ecd30ca936e6a2369dbe63a086a1dfe3fa8249b7c1330d8dbe48b48d1d54ca93c4c340dab0f)
(k 0x54bf5033fd8284b54cf0cf71952bb1a637dfe9189dbe4a533cc33d95217ef930ccf2a66aaf))))))),
(b 136
(b 99
(k 0xc70a186986172e13f415d6664c36ce6bab654cb383a7b5705bcbd92a325724a7f23ecea48d66184669a671fcc383d2cf511d5c96e5797a494b72b4dd0dd4cae5b65586aa8cdd172a7a648719eab8c9de1196aa8cdd2acb97ac0c2ce0e8ca6a5ea7a57c3c2f34d38696948a5d4dea90a7a14d92a3ab2c647b4d5794f5290e15c95e1a5636aaaa7ec06cf27)
(b 75
(b 124
(k 0x235565494c3d51a8193e519fa7790a891f42ad0b0d12199a0663846b8e4eb7152db)
(b 190
(k 0x9909bc7572539526195a58a242658e5899b0d24e7aadeb7)
(k 0x10ad5264b938cf53344f5123ba1aab14e29ccd4c9aa4f4d5435577906bb24f599833d6f1935e062e4ab55cd3638ab3d64e464349922e52738d35aac1d3d1dc28d6ef5a5d3421aa72accf35cdbab83db3c954d56f8796e0ee994f4a730d53938559de8e9724ca24235325ca6a71d54cf08d5399eb71464c99edba5cdc49d4e132a71fe963199e29a56a1a992a46a8ee81a4eab2dd8edd)))
(b 115
(k 0xcb3753d2108f5b8a9438b623c653fd9c5bcefb3a4e879212dcdb33e6e5e9ea15c11aaf5b99c46a3c5b1f47fa5e2c439124c8e26d96e3d46316c7ab6d4b5541cd5e1badc57468af3fab453828e7a892799e5b97a0780fe1a879a693cdcfe6d8ef48cb4a463d5df6f57c3bd127f4dcbd132538ae558ca3891a6d99e5ed5c09e654c8fa1bc9ece83)
(k 0xaf8c65313c871cc6720c770a620d4f8c98e83ab70335c2ad5a5eab6588719aa5ed9cef2b972bd85895e5e97255ccc4f91a31a97277a892b54fb474cf28ca9076b94351930433da68caac28cc67d99e55ab4ef818448ae57a34a929c92a4e86aacb96196c7f05595e4f2f4b999ac615e5e96f217a9ae67a1e09986ac4508ca44abcc11d6b908286ab4fe7b))))
(b 124
(k 0x38513211312255a8d43455b1cf11867d9524a9c25197acd091a355adb05b92a1e06da051a78c8c3f66e6d9eb2d5697a1e20e14696c7b44ab43845b56aaca9051cf525384db4682dab58e812f6321358ca34a92dcaf112f50f535b6cf153b543bcb6539469088196e5990ad5144ab0ab8c992ef2951a0e3031fa819928d0faa71196a8fac754b74464c3469193d46b4fa1e438f640cf51ac7b5597ad7)
(b 132
(k 0x23a87a7c185d20aec74c9864f9c655a1e33c5b57952a71b65c84dcb94c9aca92ac552158e67b748ca4291a6e6e9fa57a06879da06b6da34ab384870d63ba4e3da658ead0fd3d53281aa62a58e0b6a32654e7099e5285759c85374b91ec2bab6a321d36bd)
(b 140
(k 0x5ea8c33d7a569027a92ab135cdd31c9ba1e7797a6b8a9a8a92b1dba7a842966ad374d928ce92f4d70b3de58ee18caacdb15a69a1e6d92a939fa7a9aeaf095599ea232f10ad9ea62851dc8926c2dd325ca544de469eabdc66d85bd6e9ac64ef4b50f0d64a835add319a846acdb657cddd215b1915c2ae8d569725495687a4e6b2bd8ea7)
(k 0x4dccf3ea9cbd2b4b90b964b7435c3da466b936cf648cf43dfa569c6749b2af053b4cc735d92324ef10d9ba7aaaa630f2f4fd49c4e9424292a51b759eed07e9932335c18f793e993192bd276c821a8164bbcad3f43f5663daf52735d9ee109d569373b5666189f08ca1e8d59a9c24a99469724e952518fadd30d926b9b23f52d0cf5be06ab98ed70cf4298f0f3a55edb)))))⟩,
⟨(b 201
(b 115
(k 0x6daec810a1214fd6a9766da9cbd111769fa71b3c869de21a8336c6b1ec574c8db5c96e71b441e4a1205aa6999e649b61e4d93f48d36ca1194e32e4d3539fc345b6649c67e9e6146d9345d66990b3f4cf1356a972d121e265a2db34cd74b)
(b 125
(k 0x415b274bbc953b4fd035b6cc15db5ce30d5609923e9d6779c65c8d938ca53bcb935cd6a7082b6d0b324e329c520d6b76a8bcc453209e9388d265b6499ad72d1)
(b 105
(k 0xd6b96aa9ccd33cd7304035b3d930f4a9ee324db3b4d938cfd53afc1d2db3254e739ee6baec43d922b74b33dfabd)
(k 0x1c6d31acfd36cef0a36ca4e4f8ee4c8e7355a6b10993b8d6259b6778f6bb19217afd344b14c9b66096e345c61b63b2dc5d96e6b344eb2f5aa1a2bb2c43c6aea596e639aceb778b13c4cf090c45a2b736c4457a4f83cc4579689b64caeca616c53324db09f6c9b66b3ac14cb6146b731c0f0acd67d9d6d15c86a9c6648ecc7264ef2a4265a26794e38ce9365aa77ac43e83bb64d16a9326d93577aef3e93))))
(b 213
(b 141
(k 0x1aa7ab44a53040db68a64d57a8d652aec06b3b936d17a94ab9)
(k 0xf563bf5450d53ab8d0d304e904fa97576c9fa33dc705111768bf29ccf2ccf571976e714a699c613d71a9cbb55d4b414f16abdc2ed1a7a827ea6b72ccf57181270d53a96b12cc24e222b8f67fa466993eb712361a6cf56a87706b3baeca927d4b30c9b149a5acd322ec935ecc317b4f8f53ba1a2fa4674a966b2cc0eeace65237aa7a82a1aa5a6d72d1))
(b 219
(b 217
(k 0xf77ea9cd12e50539c39d0d3c6f629cd1304bb498d17aa7c5161aa485db24db34e630f0fb30da26496260b5c24d7b7ea1a829369e890d55117a9e2bd)
(k 0x14e91b8c4b4d5aaaf4ed17660ade76b5c6a84d94cbb889ae7d9c62be4f35cbd3f4fb5cb441eabd7e9da829ce609ee6884c5fabd3c587365aa0f553c8ce74154b71bfc34ef6499866097a14ec3ac4bb2f5aa6d840a4cc1126bb32abd298a4a54bb3b4a7222c12c4d70c9d3af54b0f))
(b 165
(k 0x2aac92ae9da926a98e91936bd0554ea73b554e14f2366a4a5899260b8cdb3b41766aaf4c14cd632c43257660d5cb97eb5cef053d057226cef38d534ee4a2e4d714d2148d534ed2755c3bd464c857eb36361d2748d3b5ca6e9249ce75bc88c8d573bcdb9e838d4e779369dadc5bdf6bb2cc32536639ae5d89b1ac7725c8d53ae47797a18e6b26d726b8eb3ed769da66aad1)
(k 0x16f1865d94a5ed5cc10b9ab9766a97a608bb364c152dfc1df3d5261eb1a764054958d3b939d299843d4ee93f4bf2eccd304d93bcbd9de20b8ba4a969da5ad131ebeeb))))),
(b 124
(b 147
(k 0x194bd10e85aac2ad128e9e22f5fa27e4f8596ca92068ca3a779f29aa167e84bbf50354a12690fd53a6a849125d85d4250b109858ea2ebf556771f251a0e85a3a84a1a989fa3e5534fc8ec0c8d54b241597cc3e867888ed0e3684a1a1170743c4753587aa662086a71546d05f54a122e8a30f2755693)
(b 161
(k 0x936d9eb1b52d0342c46db67aace50cdb22c934347743e06a90849dc898ca1614387c6d0b49a1ac7)
(b 175
(k 0x27d16bf28cab24c6321c13f4325e0e464fd474db5fb2c3f4ee9893e4b93b476320e3433f48b0e2998a6a298f311163e91e4bb6e9617f1d4a48ecc61ea9)
(k 0x23683b2c16e2ec73a4f911bafa7e61aa4c90859757e8387acc5526482a5eacb31d1741c7f42cc930e768b07cafcf641c3c4ea46906fd3d596748bf25d3f3a616a5024df27b3a8c746e3a439860f55f92f1d30d0941d9612f33858a1bf49fb6d0b065408bd3e92a931dc8b03eaf6962067e4b916f53255311))))
(b 130
(k 0x1d42070d5153d26dbe549e6a331c22de63a94e21a8b4a8ba2145d519be52843e3a8946cdb1ed0b26c8b46afcc303ac75425382fde65d152fd26c7d51840d530d01d46963d2e063ca1a82c7436e8a40d454fd794663a86bf52ab9042c453d4158d5b54d042afd1b1e6066da231d28cba094aa68692937032e5e610a873bd0b4748e93ec7144cf3e829aa4f90f996a3b0f26c7784ee065336d3e4db1d1abb)
(b 127
(b 120
(k 0x852c89f4309b5f9563d81a63b074152636c851ec9354d2c8d0a121ea6103a8a84db1f4a78e892a6c26e06195263bd0d117797413b033be32538fa54879cc55105b2a45381a0b4342854c0db69f0dba98fe499425cbe437de2969365589b77a0b0b)
(k 0x468a122c6107d3d9054593b81ab4ef4e80ef0350a74933f46d2143f67281a5a469f5564ab3c449fa798715651d4681ac0c47606a123afd434f942d3a1169d14cdf152f3428225731d1d44a4ea0755cd2ca927e3a30c0cf942db6bf047513037e90a21a16678fe1e6868f4fd22c771f52607ba1a84771724585ca24653d8ee6fbf4116bf42a3b0b11622cee2891e2ca4d3ab1))
(k 0x8b0ba7e91a8e94a42a06bf30c7d33c93a164da626daec1faa955844aa457154ab29c615f8611c4892ac6508b40d112e8b97ea1a779033f50abf5183f5be5095451485474a12a87a974854d9fa86afcdb2a4d71c47c87e9f48b0538d9122f8ee30c0d524d9e2cf4e9110f58d9264e9424dbe4eb40c10a4994d3a90a1e7989d24d1936cfaa91f28c942798549c53a8eb7d76bd))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x20000060000200000004000000000000000000000000, 0x40000000000000000000000000010862028ca10a4a0080000000000000000000000000) ∧
ClosedState 279 (0x20000060000202000000010000000000000000000000, 0x40000000000000000000000000010842028ca1084a0084000000000000000000000000)) ∧
(ClosedState 279 (0x60000200000080000000000000000000000000, 0x400000000000000000000010848188420a8ca108420000000000000000000000000000) ∧
ClosedState 279 (0x400000060000200000000200000000000000000000000, 0x40000000000000000000000000210862028ca1884a0080000000000000000000000000))) ∧
((ClosedState 279 (0x80000060000200000080000000000000000000000000, 0x40000000000000040100401084010842028ca108420004000000000000000000000000) ∧
ClosedState 279 (0x400000060000200000000000000000000000000000000, 0x40000000000000000000000000210842028ca18a4a0080200000000000000000000000)) ∧
(ClosedState 279 (0x20000060000200080000010000000000000000000000, 0x400000000000000000000000008108420a8ca108420084000000000000000000000000) ∧
ClosedState 279 (0x2060000200000000000000000000000000000000, 0x40000000000000000000000004210842028ca188420080000000000000000000000000)))) ∧
(((ClosedState 279 (0xa0000060000200080000010000000000000000000000, 0x40000000000000000000000000010842028ca108420084000000000000000000000000) ∧
ClosedState 279 (0x400000060000202000000000000000000000000000000, 0x40000000000000000000000000210842028ca1884a0080200000000000000000000000)) ∧
(ClosedState 279 (0x100000008060000200000080000000000000000000000000, 0x400000000000000000000000848188420a8ca108420000000000000000000000000000) ∧
ClosedState 279 (0x400000060000280000000200000000000000000000000, 0x40000000000000000000000000210842028ca108520080000000000000000000000000))) ∧
((ClosedState 279 (0x100080000060000204000080000000000000000000000000, 0x40000000000000000000000084010842028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x8000010060010200000080000000000000000000000000, 0x40000000000000000000000000018842028ca108420000000000000000000000000000)) ∧
(ClosedState 279 (0x80400800060000200000080000000000000000000000000, 0x400000000000000000000000880108420a8ca108420000000000000000000000000000) ∧
(ClosedState 279 (0x400002060000200000000200000000000000000000000, 0x40000000000000000000000000210842028ca1884a0080000000000000000000000000) ∧
ClosedState 279 (0x80000060000200000084000000000000000000000000, 0x40000000000000000000401084010842028ca108420000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 97
(b 136
(b 187
(b 119
(b 155
(k 0x1d5b71147c41ac77305f448e2328ba3c8ea41a7c554417e9122256a5cdb68fa42cb226958f2519413ed299282acdadf0dd11324be8f87eaad05545294f51d28ca93a882c7d11474cb909dc3b9c688a3e324f524cb536e568b)
(k 0x2e613823c1471234ee4fcacfb0a529da649992325153f5193ed7645b9c23f2514da198a6dcae0a58cd33f49336cb547c82c8576f71418984fc4e9a3a8be9089ea9c1de3b1356516f5))
(b 155
(k 0x10b444e336cdf32c454ee83284286a5659b68f82e95715324913ba4c93a66b18d6899167c87749ac43dd136f91f3dd7321c9132d061227722ce30dc66c7d26b50531cc3a218f63aa162c6534594208fc86bea18fcd727c495aaa122c3a812eaa374944551c9e42c821d4ba519dd06af)
(k 0x419267d8a538d2b2d5eebb008a9388a328ea2abb0e6af325ce25649c142d6a60a195d0ce611fb1994c51dd26bb7bb7d130db629c688be4f5)))
(b 199
(b 155
(k 0x759f7151726683bbec8b2d5052855e6ac9417327959ea6d8b992a86475218fa1af928684a2b110b549aaa529525581948555588504ea2f8648b4853d4950d22a3d63a84a43555c81ec9f0b484750531d572418f685a427728429a2d5efd)
(k 0x1c27ba4ac541d112bcb904306c3b24e565783bb246b47c69215531ee933f552f91769595a3d84ae12af315168a91554bac3f4e35d96a2d5211255854a54a0e7eaece37b9d6cb))
(b 193
(b 155
(k 0x9f3e47ea4ccb3ac632843f5d649a86b10fd64506458435bf6349ad410d3e3d9d629ac63ad166ba96af053b1877274752244321c8b38c6f578a1bf49d2c622ad143bdb228387c9faa199a8e90cea88b1e15f6fd6cf99089e9eef94c4cd50d071058ca3a83bf51f446961f27bc75293ed0d11da1a4286a0e9ebf48ea4a86a9711b18a9a970744516b9)
(k 0x14b2860f77b10925d2cad1ae56b5be56320d2322c5c835ab493a599e15ad3043aaa6295abcb145976eb109699fa7ba3e71a22cb03da45765791616a9190c6350c17562932568ea7a256af90ae5ee1ad7b2e48b2bd6324c2d54e678772e46322d5e83a3a4308ec8572358bb49a0f4b759252e4a72d45cc8641a96848c72b1625aa966b54c14e775c87b5d96231a4df2df))
(k 0x58c90a96f91cc8348d131ec386165495e3dbac2edeecb1ee1269148c1fac932a3aeb38cf913152a7e91a56f75d8958ac6d58d4b24d62244f924ce3324484e6b1926f75a839cad233dcf920cb3a1695a425a90d5edf))))
(b 130
(b 119
(b 187
(k 0x1054089cc529c62a8a478a77e8f271a421cae7299423d93c4e8e607ca6629c63c8869f0a973a967ba422a60a53882b8c9310ca76fa26176f7334db39dca770db53a0a729ce8b)
(k 0x95bdc2d5f223a7eaeca716a909427eaa7057bb7c9f07ebdd15474cd6f9b6e503bb9dca62a2691ccc8b105a58cd315194ac4ad3ee73dc415b618dce469e690a274b54839e0aa5b34a72d4f772a463d46cc148d3ace538cb539d1703))
(b 107
(b 120
(k 0x1fa82b5ce538c20aa0be5ae719ee409ce62c6d153750b37ceb4fc58c2629a9621a66898df10c5f1aca57ca370f0c58e9ce339fa878539eeb9a1e7392143dba433ac0bf43a594c9e3994b3dd3d1851943ca5a5699a3ae71f2c53181053a7e97c7e9ad2138d3e414a7314f312179b750f09d82a3a7ebdce314166a565fa3a8db9cef03)
(k 0x1f26b9cefd454e343ceb3dc04c5ce413884145a1a29a411d52113c8b3bc0e0a0ee5318d2b3d5ae1f275b7c3ae0a7b9cf0387abcc5))
(b 147
(b 112
(k 0x10f10c829ee739ca2570539ce53de068b0e77ca3613d95a37057b9c2758449fab509ebde567c8f93f50d39ccd20c160673)
(k 0x2068d384515ce908275468d9ce931cdee077519f2319ce9346c7b27dfa10c1767a8e93a708f68da4ce7879c6bb032a9c8d496068988dbf5253dce507d7eaece30c60829d3f46781916759c705384e60faa31fa8da4245ac670bdceb39c5197628e654948b8299a29ca34f5fb0338c86a0a17745415fa13a419299a0eebb70c3d26b5))
(k 0x35a1ebb21e5a94e5b98a5fa2c7b0777e96e1faa34156a15efd39cb5458f6e5))))
(b 142
(k 0xd55b9c2c52bc3dd7e0f77aabe06669b662a1675aa46a86ba8c45c15625094a5494e5580f7277bc14a735c8b42d5e66b7c206db629ee7e84ccee45bdc959f3038299ab91035b9e251893ae4f12ad9a7197ecb)
(k 0xad72b54cd32c65103729ee2065f3548b82ad4b90fd3b9269387e99a8cc0cf749c3f64e66a1e8da4dbe7c97229b3147d15414f165aec6aab695a867c9728d83bb3552898f64ccb550cad33c41a1a998999ccad44dfad7335ca41527214879ae82916fd34c439064e89a299562197245ad5beaf))))
(b 91
(b 136
(b 111
(k 0x889fab1b94b915e50c1c18aa775b4c1bdea8ca1642a4e50841bd62228241d8c6f29cb1c9c1bdca759ea988b954cfdfa29d3d4950d38c4f51a88a3a9299e6ba560eea79fbd4f769c0ce1)
(k 0x256e56fa4c6344c833ac2c72749942474614fcd9215fa7ac0c1fb1b24dca0eb6e9ef0338d3f0fd4f5635552b28dcb1b6fad446dca3dc9f46ce595a4eaf1d64695e708834ad1d4457f364474be719ee44b4e06081cc5fa92a3288b5d2111154b950544c709ca20a9d384b5395ee889c6468d7464c973cac6d889ab6f553d4b4f60683a56cd9ce08ea94acf544ca7234e7b98a771c7636b9))
(b 142
(k 0x414b12dccb2a420a92a3aa37b86493b05105bda26a33848d555e620af329d1335d1d3c5b6b90b96d9055794e58a3a7e9aa75847d72fd36cf5095c6d554c4d35c9bef33ad47031e25f9e6434eb5798a709b70f)
(k 0x1a65b9cad52e4b527a8daa66a90693a6689a065497222f034ed3f4ad3343ccf48cb52e51356abccb11b7394e34c7ea46a9a269f892bf4a3092bf5ee46c752b819c27580a2e791a6c9387b7d6a237231be51c0d3344ceb21a81842a6d0544ca76f9e669a370f579b60dd53b7d2b46c9336c2368d73a56799d7035b882a565bc0d010a37b95e7091a11b1d7381de56f7474f56da2672c6d72c9)))
(b 79
(b 181
(k 0x2155a6faea8aafc50e06789f279936bb4140a9a1b36068d85ab9cfd1d5211faa92850521c8f27dbe3dabc6d886b6ca91e2df49c7b46d2b34d5e4e94a49996d93ac758e729c07b317b9ce8ca94f90da819221adf27184f926bb18c477b9f6b52847b87758d2115d6a11875d9d0d50abdbe38c69a327ec0c11d6ed0dbe819faf7206af548f92d52b32d5ad1)
(b 136
(b 111
(k 0x6dabc85285193d4d31f2669065095e548a59ada76f19a5a9fa57869abd2b548465f33b54d4715eb1d0dca4f057b96861dd527a88e508de3ada73f)
(b 119
(k 0x2242871b225928c9b695aa511364d33d43595207754a974361c8372a4269b3427e9ea3a6691a961ca9f52e860ef6f48c4f15ed795be4cb)
(k 0x9332d9aa73e41ce71a9d9a55a3a7cb7ca11927383bcad2518c6da3eaaa869293df21116da751d6e80eee539e86a738c9d34d211297ca62719d6c966aa44f833a4c6320c8723c7c8be7e91a9f8e56691d495ba1f24f234653ae429f6f9a665942b50ee6694223ec950df241889095226e62f93ec920c88833be4eb649ce7734d52af)))
(b 130
(b 107
(k 0x176fd29c6686e79a4a7586692a633ace52748957c14bf0f982a3a7ebdc3aa9a6f99e1f31d534fd5d97ee706751521318e73ccee335213cc792783c9dd3add)
(k 0x16a0a6c152a7b9ce0da7eb5ca7234cd39c9eaf2941fa895788eb8d253f413ecf2166892c84653f46f6ead5f29b3ac27ea526c9f5d827b9cd7394f71b42468fa87057ca7d5e08f82c74eb58ce509f5351d73a42cd4ac8e8be92892bf50db1882d9d514969a59d1f4ad2549e42f91fa92850e4a42a6dce759ee5daa2dd5ab7c416869584b1ac93295f2239a6b9))
(k 0xeebf2d417dce6597e56b34d32e43b936a5a0a6fa465a93e729726b827d0ccf12cd7334e52a55a69abc29cbf6d8a1c14d737c3dcd77ca6d5e65b64dd))))
(b 130
(b 107
(k 0xa77e90ce716ef90b753b342549b2197e1ce4328d76628f739c532ea29b74f9314315f2b9a593c7c92a579a251976738b7414af668f339dba631722f8415b6739a26d17df25d8d13dc51d5e95c151d2fd4623ae727e5d96f052e4bf668f339dba771317e99a8ea229297e799f221a953dce73cd5f0f)
(k 0xf739c850824890a2893ab5424c56f972509b269a4c3356e3782d5faf7474cd10b5a9ba52a3a5fb9cb76f8bf2e4f33150539c8506687d0a32a9a234656e892b512386a9a7b9fa66a4a6d9e673836b6ce74354d484fd6babdf29b))
(b 136
(k 0x16adf3946336ca13d4eb0cd2ac6e81aceedf32d9aa728576364329b27ea150946c35dbe9d58853b943dec67c85d53b7d092856a932bc7ea86395062969d29da657820dae489ac4b1dca750c3b7cae411d82a1562539ca24c51374f7494d33f472850e3ae73ad4e71b34db5d90f36c3de1e729ce959dd5e0f953d2c3595e669dd72a9)
(k 0x9b24cbf2eca90a90e96a0a92fb9d7690b34b9054b9d9a829ee5a9ca6b972af0d75897e5596e5499a4884d98a8aa0aa306b26df254b6cd53354e1eea91f291a1e7ba16509b666a6d5ed9)))))),
(b 131
(b 175
(b 107
(b 207
(k 0x7712c6f08e6b4f411d763594e933dc9b14e5a982669365d9cc6794e5d942608ea334c2630bbaedba449465f873bf4eb3de8e0d18ead25fbb4f7b189d3de1e53)
(k 0x1477eaaa412dc8b44c1159e899dcbb2250d0a7238e23b9eaa78eaa5ae611447359761dd36731766096a6693653a4c1129cb456a6d982889ea6c94253822d1dfa3f4e73ad4f3d4616698c4fdea9da1e274c12fcb53348fab28bbf68e1116dc4ce7434eb47ec653))
(k 0x19e531cc93026dcacd518b1284bf27c8e5ad0c8b0c12c4bf33cb54580ae535fa8c734d882bdc8eb34fd36c9b194b549c6c1faa5299265399e5a97e459bc50d465d9165094e5a8ee17e6ea3b43564d9286b54acbb29d36e919e378344b590a8cbb2c4ab4994253830a8cb53b47307ead47966867bf5632d546534d8ee2d516b70518fcee758d6379563a8559bcb5498960b5308d6a3284c697))
(b 182
(k 0xe9395a2a3058b74ab498e64d81e55651b44cd289d6226a331d042054a5094e5f846deb134cc633ad471d0275babb2fca3769d2999ce78866b64fd75aa43d4e9689d622d1b1cc5318c28e3a4ec4c5fa3a459ce52cf549d3aeb768e750cf539446dea9f9cb13146a1a624b96e3bbadfacf)
(b 189
(k 0x54c4c7518d33474d10f52992ea19438d9ce93829672cf3c4a347666fd0dd50d0526c53296369196a518c612554b74bf504b5474a31465498e66f7)
(k 0x87a96fd48c16dfa919b2379521faf1336669306ebf5e27a9e676a0c1a2a920c8967878b05b26ebac0dd67a0dfa20dd2689b21d2eb3ccf5163958778b8d6ed548a318ca92d41d2eb768a32a5fa5096ecf458ed3f4a150cd907eaa4cd679ce6e9e66ca0d4b3b))))
(b 155
(b 175
(b 107
(b 207
(k 0x24ac108a99dba60b9cdb3dd05434142cd8ca725f9822d29fc95116554f51d1d46dbafd0613b8de374ad3586e338260bc6f04c1713c3764a6091c37398ad2848958cc61baf73f54b4451d3e4a6d1)
(k 0xe70c18e9ce2d4e79293386b748a982cd064c96629ca227c99aaab4451e3289a1a1b4c12750d485badb0dd998374adb99de7e86a72263734f41ba77bcae698c4d0da385fcccd12428ed1cbdc5eb607e8928c1fb74346b25fab69efd))
(b 111
(k 0xcd25c6321c6f16e439fa66b54a10873ca2a8292e739aa5b83cb449736d3b355faab2bc668e92dcfd1e47493c2f1823c9a24731916138f92dcfd2bd0e564375fa538f290d948b143a7a431d37a8c286c13a9257e9b6bf)
(b 95
(k 0x182dd354a306e9e6629e96a92a2629cab2d4a3a1ba4a1a8e6dadc519564e9925886118c6b5aa5c5054e294ea288445fa909d57147451325461bafd4f56acd)
(k 0xb7284bf1bcaf05095e36284de1733788dd231a8c28d2729a5c355fa6e90e5792e1faaf3357e286f906ebf4a73b4749723a7c99a286972dd3d3e5fa631192fc4bacadd565fb255a87496e4399c6b11c13051c3e57118fd27c87185054750da1a4e531dc7e9477cafe4b84643e9cbf4f7a198d469b))))
(b 172
(b 140
(k 0xb528c631ec3a4a71307374be4b725c5384e5baa321cab29eee1213aa8ca1a9d13144abb2844a5cdd28d6a0f2a7334972ecb52de3a9310e3751d518a24b95e5597ead)
(k 0x2874b5552144c8b26cad5bceb0374825354820a8ca72c526399d655ccc33c631ee6639a866693646d657c9d656abc1cdf28d899a8cb5458bf56cec1d52637489105194ccbb54830686a924d3329cc6568974cc8924d1d2b42a582dd3c86ea6e7633dd60a643a4c37519a5a8645a6765131555a2a1c749b059669ae6d97e6888db453f8caa4294827593631889ce55545b3d4711))
(b 157
(k 0x99aa5babb344ad1eccd13392ad4465a26e9525a99ea311567abc8acec6d97e67b1426d7623b212b42b66e9ea3aa5a1b45054aedba8eccdb60c16d8f67ca1aa92c4ad13d64a6a8e9f24991d4fd1b43632a32ada31114657846627455ed211cc8b4d92e0f24394f772ac630a33c8c653d941ac79519765bc74196a251ad5262422b07c9d3448b2fd5ad5)
(k 0x15ab287cd2d3f44d2736d434ce229d98ad10dd9298a5797e5aa3612656a7e9997e39ce4af11d49c6c3984bd8d4749890d8c8b56bc44ae3693a32a19391e63a49d3656be5aaf7))))
(b 159
(b 107
(b 175
(k 0x66d04dd4747143d1906ec550d6099a689fb132427e9baa750c88a3294a3a5b96a79aec1437d104753a5a253a23051ce44a22225fa256ed39cfd5b99a0d6fd2d4cd9880eebf87a0a6ebb487a32fd39e86cf)
(k 0x78b04c9131749e244992849c2cf2867ea0a44a6689976d1434798ed4853150d17679ea95879cd5b2af2728aa127e899d04e958d3790884b85250b590a129cbb53339c9fbf4cd67cec28acf76a424ed2b22d2174a2a7e95b45d431dcd94e498a863bcae1e1b293295174ad0d3766711))
(k 0x9d9bc4b14a8198a6b1b26694a336225a98a789c224262b645399a6cc0cb5384b795a4ccf0319bcb57492e7091327db25b9e257a225f874a8ca12fcc13c4b54edba3843c4e12dd625a94a9dbb4af017a1d0315d464e96a5794ae90635194a508a54b95e5bbf59e8b))
(b 167
(b 107
(b 175
(b 207
(k 0x44559475754f4375ce8ea4a9eaec23aa14a4dd76892b751d4654b7e99acf434364ea6494e252ed3f5bb05)
(k 0x51e1e8d9eb314953d58d334ec48636679a282a1ea5a7aa38d15f49b1d4a73363233cbb374b5304a7204cd1da73a0ac998828dba9da1f213453d86d6c0836ed66f6b18a64d886c84f506f1588e49906564c77b346b71f2324092e6699e68873d645064267a0a4dd6d3b10d909766786898e0b47262229a230d2d932b))
(b 105
(k 0x28660c3d334248ca666ea1efd3b4e908ccedfa799da82a3a999053f5333b63f7b11f90a96749fa4c4d73c61e4da364b1da748b64e8d9998674eda18da121e660d94cd26ccf879845d9826c9e23f45d2ac796b936232e139c89a8699a6e8fbf59f391b21ae9db261e60a127e9d30d)
(k 0x21eb54ad193f44c696f550d0d0d7345266c8d1185210a6fd326667a8d94ad533dc931056c8567b9ae8990649dec0fb47829aea9b44fd8dc7c43d9a1db8f3f6968d8a194d1f46da28684663684b44c9364c1486560fd51a374b4ad434ed097ac442fcb5909ee74a1299a867e89dc85337a8f2af)))
(b 99
(b 175
(b 116
(k 0x1398ea1294a7a86d8c7ea72648c25f9d40c75b8ca4a9da3a94a1a95ba424a83768a5a5dfa66a1add1925f96e578ca409ae4183f18c611dd2f21)
(k 0x40b34c52bc870794998a5783ca9d0ed50ad3b4fd43a826689eb54ed3f4ea2b63abf0674989095c2d05fb74cda0a3a3f59458e36a1a1c461d49f24d53435774743f521a08f291a3a3f139bba3e93a7691a1d65298929dac916e3cb54a0a86cd31a8c39c87475da19aa34e8f29082ca918fcae3a92ea30a68712dfacf))
(k 0x1633dc7352d1b12743d5ed914b87a36571d23545b47e4262b46b48f24e8572bced242c506e9611974b551147cc58dcacfd0bf578a34ed2752caf3143e95ea5a2262c85da6a867ced1f35407f3b678756ad2dfaf51655196a29cd93f54b3747ea42a8ba5aa9302d546dd27c5a9cccf878ed43cdd3a4f7b18969190f3b44b424e93f523a58649ab3927cb519e5a92e39c8e36a5))
(k 0x28c19a93819d2a5956628e918c3f4ec6f2dcaca50d14ad4631526529ae7897e7b)))
(b 107
(b 165
(k 0x1053f4f320adb47412e8b76a428aa32829cecf2b488a425f9468999ecd28a88976909ce79a0a2d49b33d052ed2115590b064a5f8aac859a538a7ab429f134fca631a3e97226bbd0ca74edfadd)
(b 157
(k 0x46499a8e8d884df697314944da6290a1e6d8a394cdb34632bd890a0a6329e1b5b1472995a0cfbecc6961466b2b43b0d6a5982dd318cf414c92d42763286b75374f04dad4db6e9115d9a216b0d90a7a28287bb4e74659f2b1faa59b63260a22a978c945415513b4a7bf4b50c70d6ea1f13)
(b 156
(k 0x92bb4fd454cd3cd1129d0511d4651f9ca66aca560aba1b3e4a98a1a88a0add304d1)
(b 164
(k 0xdd2ed39484c1334d905da3edd8da3a9ea1a6691f4ae7236cbb034c85ba878c23b93a9b92b245f8c65397666a2efd)
(k 0x28a90c94d926ca71216ebf53d0a3495a2509565395e6c88fb74a77e96b05067c951b5a9b21258eb44dd43cbf4450d365926694b4ed5b5551f4c5254353d3ddb64e5255653d29d0d4c5fa20a9d3f46797f0f3dc7536c33d02949565a946668c689a0a3ab4424abf5a8fa8690d475a227313444bf4e91f494a77eb7686ed)))))
(k 0x10ea735c933341aae9519563c9064b94b669ae11d74a96a75f9ac08ec14994257843b5d7e5ba2c6687499a3f24d464392e23a7692d533d4f73cc356d6769e67ea1d7e9b))))))⟩,
⟨(b 159
(b 157
(b 203
(k 0x10b8aa9d212c4bb19e1166aa9e32929ba466425d9e291cfc919ce769b2565212acbb265a20c6cf334bb5e9ac688c69b8cf5ea462f4bb305baa5)
(b 179
(k 0x1cea70bf9f976a533c3b4c16ec443454a21a1e67966af1215684854f554e4bb68893a9dce6684353d93a9cc139d432edba1e33f49cbb33c53d4e9fc8646131a89fa9ca6b27119b39e3434861ed5)
(k 0x57c15499f846b45728899e20ad533d4a78849d726b2bc2591a438c63da941a24b568d16e9da28d733f45d6c027b4d735b5ae7e49a22a9093c457652843d4eed39c9b97ab2bf59e6c97228add48d2125421d4e3d926919c267c3c464f69ba1e0fe4693ab5aab3)))
(b 160
(b 203
(k 0x234dd2ecb927cad20d432a53725290a9693a0ed105b9087d1ad3f2959e93976bd)
(k 0x2973139d052f4cf43c42d7e21eb59ecbd52d0b679b269a945f92122d2912154a52b5a92aca97338296650c29ccfa1aa4c952c8b294b387abc6892145c70c9d4341eb6598bd49e96b9085b05636ea8254ad682ade0c945c146eace6617a6eacc22f43b58532ccfd24eb6b3aa49ba4f0b22e1e42c5d96e46a164f97edd41ce10fd50cb6578fd4b99a73a0e5bb3cd33669711))
(b 142
(k 0x176b722cb90456733f6a976296f3434799ab1513266bf646a71117e9e227638a8c9529c992224cb3642133a1c4576bd1277093280a522ab15052e32d551bf50d404cd538fb4053552d333f5760715ca8c8d294994a427f193d9668584bc6501a5b5642d1)
(b 136
(b 181
(k 0x166cf20c2961620b173f552217432653159a52af16652c26506a1acc29e629cc2dfa3045b19ea1a4282acdc2d5)
(b 172
(k 0x15a992ac8d2e625d5b50cb72a5734c67e48c9948566af1739fa0e20eb313297a5ae42cd6ea68acd553999a9e9ba86a38909675b22cb948d7b50c9724298c2e7e24f0b4e44cc844feaaa3a722dc6696d506b52eeaa89822bace52ac648486a425cb4c1edaa57972b72ee7f3b)
(k 0x414b32e4bd4cca522cd549c4e67ab2a4f0b0b75e94e14d8cc867e83cec66853abda698a76167658389ccc56d3254570870a5d072cd334b)))
(k 0x8895e5b0c1889326695e9722c56c992ed9a599160f3318bccf434e72cd5ea90b966916878579a6a30a35497ecd2e4b3538af13f8c94e14f0b87b54b32a58214ca32949903267e88a653b2e55267b34c122d7afd)))))
(b 179
(b 115
(b 140
(k 0x46cbb33d1529cb73f415aa790a864e92a73898abce714e7e99e78d0e1ee936442a6238831a4ca33757616e6b47c4c5fb433754e5581068153a8d0f3842655e55ab4dd2ede20af80a649723e3c90aa320536f7)
(b 136
(k 0x13939e2aaf3eced13256ac6298fa8d8aed0e1e52a027a851c34a550ddb3b14b8a87aa0ea794c87d0d3743533769f69884c4f24ca34588f24194a4e8b38fd32cf041e0e1e99ac68da0276a9dcf113dc58d1b519ee9ca027a85313ddb1f)
(k 0x929fa9933c852ece12bcf1304d93d4196bb67982529c20cb9dbf50f305ce57ba4ad15e739768fbdc39c8d274856787123543274ad4cd37205ba0a3a0a1e28c853254973b3cd93dcfa3741439da361e568c6cf3854a0b28d204a734cf739d5eed)))
(b 130
k0
(b 111
(b 157
(k 0x18f0bd4e608864db548b444af04ca6d5e53d9c1aaa718d110d890a9caf4c49bad868cf549a19114845f4d5191196ad0d63b3cfc156c1788e29090a6884b8d6bf2ac871aa6353932a5)
(k 0xa513187a4ef1384cb1e226278c3d3d52cb71c5216abdc2b33f3d6224590f18c71529330a32fdb66685653a412925767c3cf557bb429e2a90a4eb399e354a52be1e7b888bb4e12bcf50a773a22d30a329916b7222579aa67d0e7ed1))
(k 0x3b54ed92c4bb1063ea3e29932528748fa7ac4425e7ea18ce87a948d9d26e9ea7ba1e995db44375ea29cf128d1646e3e7492ea182254ea59e2ed39c3b4d18da42f58893f3f446d3f5f956ed3dcdd08378c3d0706755899bb50f789ce31a5d4ac1))))
(b 131
(b 187
(b 154
(k 0x3d622cd3b4fb046a9da273accf3073b4ccf768a9294cf29c5711a53bd4fb669e6bf2c41da8d5487578a426b9f6c10855f956469e6c48a5b349343c9710cb33d5520f57ea2a94a32cd43d01415321269735cfd155264e749941564997ab350f7d825c9b73a14f1166bd92e8bbf59ebb)
(b 98
(k 0x73b743ed767899ecd23e5ebdc274e75dba43d546d936c88a7a4448d739b6909d2829ee29af5414fb8f99ed1)
(b 119
(k 0x9b484bd3a4d139cf747cf53c47e99a1469b0a2f15652135db27393a749665d882dcd113d5a34104bb9da27b9b2fb)
(b 105
(k 0x2f67497060bf4f7559b28296658878b057e14b5257eed334e73ccf72c4bb47cd13ad046c9e27ba1e2eda2fb0b136cbf769e2cf)
(k 0x152c13ecb133c3f57a539a27488bd05824c54f0a1aa5da78c5c305527d9a2f53a417e86789f6b33ecec3ecc17e9661f6a0a8c572cdb2504fb6899f1f1fa689ce74982788d72ecf129cbf768d1053a1a7e59ab6ed3c43b582a1bd4d754874aecf17d850dfae7234bf334a13a51947cdb3c59f11)))))
(b 199
(b 154
(k 0xed699d33714a49a4e749a73109aafd9a60a0af10cdad99e7398268a0b0d0bb554d773982689a624c8b97a5f952fd49cd366a0b1f09753972588265f688b34ed5d8ae1f71f176769a260c45050ed9bc3cd35288d2ec993ec0f64baedfacf598d139c1cefb5d93578a96cd4145f8ea55a0a1fabb67bb62f43)
(b 160
(k 0x2a4b341cd317e5899e8b50c304b1319565f9160fafd184b334d3536d520a1bf5667d67c4455926468d25fa6a0ab2fd83416d90a10b11679a6a503aa9cf12c4cd1d8a0cc50d3c4dbad8435a2a735cf12c4bb336864697eb9)
(k 0x9927e6e94325d9e33c992b4cd689aefd34cc10bd2acb147cdd2fccf2ecb305fd054a459467da3ec17ebc428255a8db2375767385d9a6b928482c7ca9365a23f5074953518cfb22ca947d825fbdc5cc614fccf888bd45a862ece73353b10d32286cd24cbb5cd72e9)))
(k 0x3dcd92c4bd1e2469c66ba0ec12ec2ecf1414564dba47983c582a5344bb22ca32fcb97ea928a9ce12ec122cb9344bb7b866ae49b74a3e3f4bb2adc7410dd39d15485a26c8d12edee8782fe4ecd71890a2acd3f50d224b339dd2991ce1c6b3749b668a0ecf)))
(b 141
(k 0xa136cbb2bcfd1552ee02829fae3059bf49d51a026d95e415e271b643551f4c4995cc9895e54932a37b86b4e501070d1602988f64cb4dce07769a8d0107722546e1265ead1082abdb214f4536c2755651b6682589764683bc5d6f13cb30db559625d89e6b2f4f55484ea24b13f450eb298a228fb443f4d23baedc2ed)
(b 99
(k 0x3ab64e93b41467522db3053345059219c4f3ec8b719d2e70775794619cfd29c6d275b25d857b648925ced6d8284ba2791651d4cfb6abdc519aa4a87bb54ed5f9424e9320fd51bcce73a433a64e13ed9abd)
(b 136
(k 0xe13dd3b444e33542663e8099b0539ced3ec8c952749ea90a0aac9da4f4895b54b044c854664cc48b70827b35327da3428cea7d9dab983abb4fb3a54b266861fa469d2753eca9264d6a70f512ceaa98d68291a749da234ab548973349f7d8359dc5f3a532bb)
(b 176
(k 0x3643c59a7b9da6995e749c6286e336c449da45b6476b36a6750a36c95ea99165e9ce59878b65da749c6a91ee76992669ce78b842bca36c9fa669ce7497a599c699)
(k 0x265e6d9038de6bb3659a6a86ab8cdb3f54e70c64ed0d9799ea749aa388a09faa3264f3274d5789c2bd04cb35c64597a6a9d212e0ea773d4a93ec9f24d9ae33b4e95db9c146fd6c9aa9083f552a3264950f33a932db3ece727251b554e708971ac7b06b6da867727d76f7)))))))),
(b 175
(b 124
(k 0x16a49b451137449d566e9464b916df0a74493e1ee85b7ccd3bcb12d4fe2783ae167daad2e45b2c7781ee6553865388da42b749f6494a0f938b74b539cf72ac6e9f6759ee7ca22a70dd759b68d38d2ea9)
(b 136
(b 85
(k 0xdf34d4655932459067cac47d9564cabcef0333dc3f24d0d1adf24edd614d2f51c653345b404ef234a165ad43de4ec88559eeb5979d688a32116b552cef4660e2564d9deb549df20d6d72649dbacf718d1d4bcfb0b5a3a0a76a3a97a1a719f67bb2da6b9)
(b 91
(k 0x54a7d271ee7d9aa6dabccb0692060a9793691a226aadc3b95e34a321d6633949b49cb76489d28da6b920a2b2a91549b76a023891b26c5cb2dde2dc1a56e9b155072a4d37b820b5741c9e34e4e6319a5b9a67120e699425ba4ea775846dee8390669942a3093bae371d375cab5)
(b 73
(k 0x7b95635a56a58c6779d6932dc7c956508a68d66b942f95a9926ea6c53831a9d6e779f64c94a4d9b611aed41cd32156a6eb2c6496e589565a9ca4d8f225eb53acab444e73ece53742de966dbe40d30d5abbd4ea908d12c46b2d134bc4f0f95ab5c16eb524a6ce53bd3a136f934cc92a4ef0f9a69ca7b8be95ad55eb9)
(k 0x2841454253a35113ec9b3543e54e8c9424daace5264a50fb3e4c96fabc6999257ae41128d12d3a579d653844c8c8d27cdd2ad360ab57be4d3285ca16ea72ac5f124511c48094ea126596b5))))
(b 130
(k 0x12a46b7c1d645c14e7549264d93a6d9cab71324ace52a434eaeeb39c02d45a067a73bb4cd3be0aaf3744accd829ba549d673a3a46dde21aef3b4db3dd1d39c579ce4e86928ce73b59b05459cab9046e0a5526ce7668f70a5b75051ddda335de7399c29cdd769de8b485522a42af05699ba83a4a5ba1a8b235d66b9cab5)
(k 0x82c6432da67d9de729f2b539cdf314172d55a9ae549ce6f83398aab28d290285ae674d92e318e641a1634d527583ae0ad345ad511769caaf0a32dca97b99a77956759624a50d1361429b2a48b82a1af738ceb3bd5ed9))))
(b 181
(b 147
(b 112
(b 79
(k 0x82b445599e91c9cfb3549f19e4ca2e9d9aa7dbf46a91a679423d850b64fd3dced3055735)
(k 0x3f32aac9b384cf2648d18c75a66559133e4439aaa48ba46b1a2633cc345dd6299f20e785b24fd4d4c1219ec1dd2333c6685885aad2315c6332499285064cc3de464c99ec916cfd0996199eeb3e4f67f033c1a1619289c14cf0a582bacd53d864c4d3e066a3384d51da51c4c9f33c28d4aeb9a84f9028299e75886bdc5133cef5190538532c938e468b))
(k 0x1cc677958d264bb4445846b9c9512e7b8fe4a91aa333c2747d4592a46b85927182ac5f49a42349427f2a5a2b1050b8586499aa142cb25d1a26631bb45310c52cd6f93dc222a3649aa6ea6a0c977cd6268b24d5239878a0c7b4d4e13e478a269aaa40ef2f3889abb4655391a789c2730789a48561829dfa8385a5e7787b508ee2c697a46f73e419876538aa3744340a5a8bbbc3b902e1499fd56c1))
(b 131
(k 0xfb3f48d48cf12c4d92a49d3dcab058bbcfe5294e7e9ee548eb3bcf7099a0dde4b9c67ea467f5ab44c51de5a8899e275aa51625f134ccb12d52355ceb0ab7ea22709c67d9d6833f8559fc769ee78942859b6a53152ec1)
(k 0xfea5bbc995a98a4bb44d905a93ed12ac97a9a16338ae28ce12651b1a2b53dd0b3fabc19eed5798a6a9ee2d5a26e97b54ca5234c359d1360aa43bcfe6199a769566c81fd56ef6094a3644e94a3d99a6c93eaf018e46c94bad4dd4581928d5a9826ca9511192668294c74756d534ad17689b2af08bad47b649b2295826ea2d52eb)))
(b 187
(b 85
(b 119
(k 0x1025f22dc6448564d9ca6d9eeb519a4e86dbdcef579fad9374c509575a6e6e9ee1bee53b4e13c4e73dcee0eb5a9da7ba8cb109975abce54584a93a70a42a5070b7cbe6e828b351690a8c6f9164aa1a90abddec9)
(k 0xd9024e0a7b9dea3275be729ce6c99671ac4435ca829da0ca72926eb649eeb53e40936ebb4c539cf72c52335c8b295be5a81270b6fa66ab2d426aab7796a7dc4c7348d967cb04758962d8a66b8f677a6691a263990635c9b414c539c7b22cf77283bd5683264e51ec9a9de3d98a72c4cd303dc14ef6491a55bac678ef33c993848d4148164c8dbeaf))
(b 97
(b 136
(k 0x14a6fbb411b3583a0a649f673ae4f748c5595e5a857d24e354932888f641895a6d4b5ed72f90a4cad16b9a4615567932af2dcb511ab92a62e61bac1edfa88ae6548eb3b9128698671a3e20ceb264f732c99c7cf95a8afae691a6c226fb199d6a92645aa42509564ca0c4c9f62e9d67e8eb1756a67a2d5e13cfd2d57316acb136759f66da2c2d5365791258812a34b5559dd72e5)
(k 0x6ba6cc31cceb22c7b20cdf2e4829f276821ab591a0ae52a55e7399a5cb8c3adba6b9069191614a5aa0c7365b0478a26418b510533dfaaf4451f36dca1ceaf20ca90813948ba46cf5796e20ad30ccdd3956a8b758274e2eb3b4953149b374f70957e9ce5ab9572c9))
(b 119
(k 0x3347777a32d939c9d34cfd3dcb53b4db3947d9467e8d73947126cee1eea3394a92549d1c4d23bce51a4f749c512c4811d67298621932579c56ad10ed95aa68b986739fa7b895bad21404fd384f74bd1338822e551ad4657b34db788359c35744d3649ceb1526d94f49dba97bf4f139dcac9)
(b 159
(k 0x19a9928c3f54a5496e93932d13dcd90a554b040ad2b34d52918863d93e28c1ec6ecf27cd919d4a1a2a972abc1a6a51a46b4ad924fa467b8ae6e9ca608528dd0d13d5749c52a24772dda2b5)
(k 0x89b84b72265bb44e3364c115356546679133d93254d3e69870bdcef33e46af053ac4d14185ab8cef3c527366265b8e691b2c53857946fd3dce71a6b56491d3dd271137e9ee449ae8b90264abc3de4699a4e8995235ad5a2e5)))))
(b 193
(b 91
(k 0xa3385926a99eb126448d924c9fa769a6af1da8998271b2c12b44e0ed12bddab90fd2d52e509a67b9be71992788cf3dcc33ed073c4e34a52b57b942643c5726e9dab5394df444cf2c4e16498265857a8c9927ca1224c129c41cfd5393e4c5ca67ad47f010d46d3448ca3b8e2899cab90c653a5667adda2eb)
(b 131
(k 0xab16a2aceb2d49b2249d3ecf75c9428f9be5bb44a738cc5032c2dfa7b96ac1)
(b 119
(k 0xd13e4689f29b45c296f9689ee4dcac7b87ccac04df231a3a839fda28b98650b7c6481ddd694be50d254630ee7c96a57a5ef73eda2e5)
(k 0x5a9eeaf16e5a8b72ae96b1b452307ec34f9255293dceb68992246419ee3192ad135c73324eb57b94c11f20e57e9f2d13b4e7304d7589363994e102c326c8d19e729cc1f275a34e5399466898c829d67c89d7b875b44f730e467b578255b27eabc1e26b9ee16708e6c10fe21932304e5418d64db4556df))))
(b 131
(k 0x66bc4f73b416e0e5b972729ee2248b264b9394fb1caf747ce35ab450b0a3388a54694e3dcfd3c56a226fd38cf73c4c542d56c1)
(b 155
(k 0xaf0eb8296ac93551f35cdb1a65a9d623e8b2d4b937dee88886c5dfa5dcb52e5f2d1)
(k 0x2d51754cd30adbdca72d4d159c2bd6a8c9ef2baf855b44d536cb51b268b06962d4d92bced6b8344fd34cc6a51acc13652b30dd6a920c46505768d9345f2b948c03ba560b13464c535dda78807b57c162f7352d53082c5d9323759ee0a964bb4f10d3649823d956f735e1612a6bb64a73f4ed38c57a9eaf98a5b972b3b45f2df)))))))⟩⟩,
⟨⟨(b 88
(b 228
(b 134
(k 0x4562e93b9d0508db8dfa889d69ccf5234a5212d290a728a9d6649b6668a1d05da57c9439d661c668de5f2668715b9d719)
(b 176
(k 0xe3464c937450eb6a9a969fa8e9e9c68c98d291ba90a329ea523f4a1365623255e750e99faa6a7a36494b346e8699a1c55992579766591b6cd042b7259f85da751ba3aa68ba9e90a96434db2dd4b2be661bb2534517454a72bce346e86a9)
(k 0x13986c9d190e788965504e78ca2b4b3cd2949453dba55aa27ba52504f309b50e1edd929aa39cfd234b73549b8caec466760f960b74f392824b5550c5b6539d0d9c87ac4519169a1a363b937252867cc3682d7169446820f560962fd454db6e9254ede6949aa3e53b54d4f3cc519d6749e74186c84bc9561c6cd889927b9dab2a526d871b34db7983e5c688a37194a5ab3d)))
(b 238
(b 134
(k 0x17d5062aaeaa28fb9d05073b8e2a889a21055db8d397e9b66497f3d484589397696e5d9b664851ce4ed2dcc97399a8297f25)
(b 206
(k 0x1055d9d481334cb0a766bccd32c4287153cd76869367e9aedd1ce828871c4e75d9e68694eab0b1689a6749b25b9821a2609932129d9aa314e90a4a4e982bf)
(k 0x246e9869d67e9ea5f9ee2aa7eced432aa8aacb392fc7cb12859d2b299a5fcf632d522a609b6649a275a1a769ea0aab05ea86bf4eb3a515909eedd494125b2aa6d79c94ea58fd9e8e3304c92fcdd90bcc286bbaa852e32fd4550d9ca1699a42464d7928c13a4e339d0b0f98c9ce85a961f2a942cf538e9ed12fcc99ec444664e9287cc852599a961c76149511324ed3f67b05)))
(b 204
(k 0x7baecab36ccd2c4232a3679766d99a58ba4af4a494b04759ce7bb244662255a0a7b87bbf5191e428e8288a9cc911186a5267ce45a232fd2331137ccd414f7a78889e4cf224cd324d5484f74a5054e636d11115d96257982232f92051146daa37c9746c1ad4368be4892b5560eef92cd1f2dcaf67b8c14f1948dd27a9e66494143dc6355eebf)
(b 192
(k 0x1e6dd0505fac16e956889b257b5d291625d9b257a83052fc5a5daa8a726684e6b6baac2a8af5fa57b3c42e9e9d8b1cee8288a0a67aa321)
(k 0x1fb234e51136d05123a090594a1652e435506ba2267c9e8282a728a8dd3acf341653430ed3cd4333652a0a2a7e835df2d53b5152426bbce7273c7c176d1aea2a454d96aa725f99a38d5173851adccd0876aa82bb0db5daacdd1d2539464e956286a925d7acf0e9519b65dafdfb192325fa86287295060a46aea9c8a0c8d27445ae28ea9a17391f33b0f968d06430d)))))
(b 78
(b 228
(b 192
(k 0x1d2cf07bb7d7657857b44c12acf73b4cf448af32537673ec5c95e1f2c141446e324ba527d952bb2bca637505449375508db360a8c98228d053eda2769eeb70a9ada369d890aa5ba8599e7db6c3f4dda08dd4f5ee878f75051b325293edae1b6f75460a1a264c140f2a35e992cf3544a60a67abed343)
(b 186
(k 0xa399e5bbf4ab364c91fa1faf959d553b85e20a975ba1e6e9cebb089554ea43952a0a7a8a9cec11728d882b4cb9304e93648337d12285153648daa93d4154111acf3ed6ed1)
(k 0x2aae7484f3414ed2dc8da2ab39b688915414f3444ed46c9ba49153f5270d982a832124f112229ca8290a531baabd428d054ccf33ee829ca167ba1e1395db9cd52bd5536d05067a564e2ee66ed3662227275c44dd414953d53b46e2a13a71a55693de534316e7683e5cf2744521c1a866d8d1414f3354fb33cdb3b6d21cf3948e9e444ed3451536cf7416373d)))
(b 238
(b 192
(k 0x68d0521524693043b59e669ce799833914655976355826cc640f76ca8d76fb0cf5eafc4697e799b67b9da3f59ec9)
(b 204
(k 0xcd274a70d13a91abb304464a768982a307ca9e3288a427bb547c8ea859526d9a666aac505fa68a2264b3c28dfa6a9e67197633dda6d992bf)
(k 0x90bf4f339ced1398d88dd054d90851c8505a488aaed1152d051652fdfa82c84d5aabd449d393edce3b4505656bacea5aaae736e227b9e646d6733e2b430ed345557e9e690a82344d73cced48e2a7b83269b41364fd82c7c9c98268a22829b25f9b64e4a90b36e957653ec5d9465faab41415fb19)))
(b 204
(k 0xfb29cbf0bf4662a9c85fc65fae90af6abdc829e67b9cec9111539eec109d6799a5faaa1be7724d7634cf55799260b8c236f5a0921718f29c99e7b8236eaab1e4888f255a9c5e96e5d9731b8c992d1)
(b 192
(k 0xc10cf769b23cccf649829d0c1b3a7e6da720dd67bb539546865fc3c739ae6e956799aa6d97e7b9b369044da5555e95e609925f9ba7b8bb33e720795eb3cc12be82fd07ab75826d95e829ab21)
(b 186
(k 0x7cb6caaa9ad52fc166d1545f28da225fb9d390756aa227d9b2489ba5f91a67a727393a2cd1b484ab354d92fce92a4fb1395eb3d46648a95050f544adce412e75bba827dd5576fd)
(k 0x1db29485050f390a22a6ace93a525b9b6828a5c6d391ae6d9e682ca4505fa60c86aaf505a6ab1133cfb93aa2a4a72a5a1e5060a79a2a4456938d153acf319a75c1653430db3de52242f33360a68a2a739f67e87bca5150fb5d97e67bf6731f))))))
(b 228
(b 68
(b 176
(k 0x13f0b4d04e3546869ea327c9be7bc9d4b53d491ea88a86b58eb3d4f953d66222eb4355265ccc51d528ca829fa929e9ea6f89d3dce33468729119375fa5a5a24cdb3250d18caaa76a86719ee6da8f1b)
(b 134
(k 0x11571992e743525029e66bd519ba649c656bf4af1397ea2a11b7cbf64a9489cb9e1ad108da7ae77ea2a1a26ed064aa4bb4db)
(k 0x8cb053d2b4b726caf3b4db4343563291a2299a86222e74550d0ad6898266c66ce15e76b367aa70e33ed15739da7a9b6799ee94868b74f74a4fb9289d26c873dd552de32bb0fd455ea0eda0c9e227d8d128cbb3e4d98c86cced434e529868fd344f926cdb2bcd9222ed9287ea8d3d45525355292aafb36e36d7)))
(b 134
(k 0x2762ae749438dfa64aecaf434db24a4495a7388db9d05435f2d12229ca4e8d9699295eed)
(b 92
(k 0x39d9253ae4b33643d5125696e7db4471a924e9f66e9b6bb0fd6ea1e94a7a689f62ed3d494b738e3286b041f2c982a1e6894ea4a72719ceaf)
(b 120
(k 0xeed50a29f27428aa49b2dcdb2e41b6a9829e66a9f6690973768619297374ee5b99a4d9b6750a97b8820516fbdc754cca93b9296d936ab)
(k 0x1e6cd354d1304fb374ab1827d9e673a222ad5e4a84e582dd36cf3365112bcea4650d4853d6aa9c998ab3552546cdda9857aacf3254dda09257d837d82ab2c4d51daaf374c93ab5c3697a6693a3349d284a75c95a354872748d9b2769d4a95882a61a44b44db3355621cd3324b927c75192a922d1b26d5f05)))))
(b 176
(k 0x1fabd344dd524bb0f96c9d29ec64346829ea66a89eea4a9ca8a32699a2679fae311fa48275f31fa0851c6d1137e7ac9)
(b 204
(k 0x2b616e98ab54f73b4db3ccfd32438daa7399a7e9b664c44232e93b62a929fa6dafc28ce97e992719760bf7ea4b414e4c929d0f769b6cf)
(k 0x272d13b417f398ca47151433f5ce76a3e7b9b679d2d252228c9da1b3193d62a7b9b6a688cc45413ee4a79aec3069286a3221a873cd25535659c86dd0d3b4cd2588911454ed434f30a34ec946e94668bf6820a3455674346cd336d197db5c3f511506caae9398a90f50523869b6a483f682ed139599f676b45515264acf)))))),
(b 157
(b 112
(b 111
(k 0x1fa75c4d5310cf91236d9a70301e5b72349df23e5a688cac30cf646a226992e276063c889c8c8d40d2b444d3458f73c444dc2d33ad1121c2c1653e6532d3f4b56d9ee82829f454be1a4396efd3e55340d2b52d0b16f054a56721a85bddaae5)
(b 119
(k 0x4dbbd42cd08dc05ce075c4d167c936cd37e0a88a1a7e9c2c9236db29c3bcfe089c34ba5b9124ab35160ce831b48b091974711859aa39f27f4d9cab5)
(k 0x7ba5682b5473a0a1d6e73dce51057b94e7ec8d2edf10587aa64b81ddaa7ea1ac39196e48d0572a06247052d4d375a2c0aee748ec68283dd4723729de8186a9de669c27ea1e96a0a7720a669aa6da1a7ea543561a829eea707351e56819a625ad57291a55891cacab256d3097cb5aae559c86b57ca6c2ae0a7b9ce7e87b3848d3f50d39d11649a6729b6a9)))
(b 106
(k 0x832e48b24ce72349d2151530cad2acc510304da8e3293be4dd25cdf22d6e3998624e1ec14a33c4d33f41ae9e39916852555a49b541d641b2d0326cf95b8b71dc85113619170b34d5a6f926cd09b6e886b949322c434ce5c91665a6d4616e4db34e53e5132e60ab50833c6468180d67920d527e8c619d36b71fc977c8395fa3f3155a399262d4dd3f51d5ca26db)
(b 130
(k 0x12549a748507caa53a45a06db254e10fd06746a1e21a433f64612590b352f6e9ca69be48b4d9d6b50cd829ca4d8db2d4aa2d49528d053bc551f2e19087bb6ca3384b526cce44cb50738993695394b73ace139dfa1136eb6ce7027b15f2759bf05394ef384b54e832ad448dd64da8c95384db02ea2495669364e9b71339516b9)
(k 0x8d49cab3acf92e4d308b58822e630b4ad1356a06d528428d6e22a5a13b055690a4ab346297254a0a7b96edb))))
(b 136
(b 97
(b 187
(b 119
(k 0x1b693893b7caf5cc8b7e992e507eb94da5799229e8982bac3b9869384f627275ccc9729263dbe457e26978889dd7357dca9095e3d829cbb272bc7b45bd482882cf51d434b522dcaf7)
(k 0xeb30ce549c1d68b20dfa7a9527c92624b1d4a4a1414d77bac4a7454c9131a48a13ac7712f524fb38d1f93a0c1ddf27586e7d9927ba4dca1ef2765ad46d9f67e9ee7a829a2d23284f926689a8e7ca0dca07785b7c5f5350d284895cc42dea8291291a2dd6af))
(b 193
(b 159
(k 0x22cab0658587ea9c932b5ca0cafd658a619477224cd45ad47b37c1fcf6499161fc9322d9e2971d39d0d22dcab108590dca0eee5568651dce53d8f539516af0fb659be7c81de7af93750772a462b2a6be41ca89aa8ff1d1dd29a58fd3d51d33516b9)
(k 0x10b27a56996f738cfb44cb93d42d5067a97256a5265889ae4c32bcad2c4a3c35fa116af28561494df2e5eee5093558d6948959dd6f5547b172f736d534a5ca708829c2b929a7e83bd667aab1ad534a5bef9))
(b 199
(k 0x49b94a92e50742cf52b43f952bb9728392635916569f6316a937dd67a87bc7cf90f73e6ce75849ad5eb637294c25ef73d6160af5aa2cad37ccb2a5d65c86495ea91acdf2e5f34f07f3ed15324af3d5ca1facb2bcdf2a5d685c4c85875bf4f742c7752c933d44158a2a649861a67ea1632b7c7722ca93d4194e2508e545cf52aceeeb36d5e0ab828fef95c9967b)
(k 0xf93ac1eead32e16126f73e5be95d8c6f9f67cc4c7b9f242d6375992a59967b))))
(b 91
(b 193
(k 0x254e11fadf27c1fa7ba84d3729f64699a1066994c93759c2b53149587baa68da0d23619d6819beaf2367ea0e46a227199a13d6e99a65a0c8d2bd533ddea69866ad51d08ecf4fed323477759c2b909dbf4d372a067a898a06d3495077b857a0e4399a3b8ac7b1bdd6ad)
(b 175
(k 0x6ca4c85444a1256af44ccd3d4a707ba6d42669a6b5314dd09b5a95e54a32499b60eb64a327a9b6cd4ae266982a5d6c92d50724c4bdf68fa56d3464ceb925e699f6839ea3d6268685abacf73085abdceba792aad)
(k 0x1b49f24c3de4665a26419262973b75ad4c537d1508344c4314cf71edca6688975abc2bdeaa5a2a7d9de0eeaf3d430dde95b26267b861a34a32c4713d8cd2bce339d2b465153ac9334c6d96a69bdcceb9)))
(b 85
(k 0x14b9d9c269906b510c73167a5abd0b0f958baca50e1899ee759867d9fa69b2c0a25334cab2549f44d623d942539361f3293f5053ecef3ad5e52b7c15575d8c6b5a8c64f9066f9f2222a334cf92acb5335265785594243be4494db3d50b435f2af37ccb3153649cdb2bcd92566ca0c4adee659eb2f0eb5a9b67ac1c0d6679593b4d926ad9ca7abe45562e7ca967d9ea7bb4d7303)
(b 79
(k 0x65ad411356b0c937c9974b37c4dbdc1a7532b4a97c8d33e4a96f96aaf01b6954355e4fa327a98a5094e9b7c9d6439564984b52a75b24f73bcc55494a0d6f90a79d9ca8999a832949334c4adf269a26a95c99629ef9284cd03f7cc6417d5eb1b6d131d6276eb14d31435ca3599689b4c3592a65bd55b03)
(k 0x892d4e52acc521cdf2bc4694e559ca1ea8599296a1a4b50d6dbe55e6598a9b3ac7591a559a662962659dea9107579b2669a63ad1d37469464db5492b20d1b1dca90db57a6df2b9)))))
(b 130
(b 119
(b 91
(k 0x19a7a9ca7bc9c415b673827f0533a2e9dbac6b4a50d2559b033846d9ca16a6db748d2bca33dd0516a92a2a51a0aeb159c277873bd505384fd3dcdb274a33d86ebf505314b54950d386271b)
(k 0xaf2d4e1414db2552715e709465a9545a9c2578aa739ea82c84225de869ba6d98a9d1375aa324f9ce07751a0d2536cdf34dba70bf4539ea8296a7b9ce779ca14e6eb6ccd39ceb0d6ef394cf0314b7ba26819d63e4f76f86dccdca20ae73341f105759ee9d27cb538436dba5196a4fbf63697))
(b 116
(k 0x242cd2426e886a428d48ccf03384d349c12b293851b669a70f1ba16ea714cfd3850544d163fbac92a0e5b82dd171b3ac957e95e81a0ae5)
(b 112
(k 0x8db5c1ee1e1aecf43c39bdc729067c9ee4693e266e73dc152edf087bdcfe14d33c150d1fcfd0e1b1a5b0f7ca6c1ca6782a1a739ee87875b9c9f43cd70d77c8f7759ca774baa47b873384ef44d0540dbe7e846d2f0536ca34051133dca3bc46a6693a1e66b9cfd3840f71b2352e48e1e0654bc44b766c15d68b)
(k 0x1057c9cea913a49a5ce149cdf1ec9b01b6fd29a0ae58d99a08294ddecd81a4e7081ba9d46c6c7394e02ba78f68d82b34fd49c95385d68b))))
(b 142
(b 112
(k 0x77aa4b935d0d21cb737c2a5ea7ba0a50972879a66f9cceb0536368699af94d8db5c9d67f081bdd52099c2e0af76f9ea75885bdcf13d4eb56a5c414ef2b616899a66d9ea35cf73ecef41606285d68b)
(k 0x32cb91ea6a972669ccab2c419675b856266a06629fc42ca9384eb589ee6f972659b651893ab47b972549eadb3ad8a28cfb3c5053d59a970b7818a92e4f130cad669c2519d6878ef384519d6fd2848540cf73d5628b))
(k 0x669de829cf0330c1967f42916b52e47ea66829f25482861b0f49cf96f9720e56796afd414e73bca93d41fd36f90ef3f4e74156ab98d85aae44db552733ca9414e537cd734e06af)))))⟩,
⟨(b 167
(b 140
(b 157
(k 0x43c4e479a19c71d46d114252121227271d0e3a62a8a88843aece190cdc38e3a9ca8a88891cf54590cac316425d9567e99e4750f2dc8d3149b53965474cf71cc429e1e9ba567e8afc8d3790c342acde19efd444511e48d385212094216543906a73856e13790a1cab2d49d33d8a2f4b521c21e76632b53719)
(b 154
(k 0x73ce4a718cad0ad82a46af1378e8a2a046b25e3e95976a1bdc25dee91c6d6f09b3199e26d6a56d2c8e841ad6629aa324653114f1d33e870f)
(k 0x10f2d4286799b9baaaa62bd434a723e959ba53850adc938c71f194bd7ea1a13988d0d3d4355918b198789baad454644120cad434a714e4699ec584b449b3c48296e8c9ba2098a23f8b4848346d192b48ea33437285aa95760819c9bb214d8bb204ab0c198a329aa42e11771d1219aa7241a3220e7a5dad5e22dc930c64d9263c8d6348de40c74ab08320ad457831c7d6553d435b8f24d95a87a1d4ef7)))
(b 136
(k 0x31a8cb52248f2b45ea1e469371854b43cbd1f46b4ac41a1f43329218681dc9d1b184632b4bd5bc4420a91bdcc6afa6e20c0ed0e4791a35cdc9757e4e8d843c84a958c83236cf5ec7c47c6e7b99295a862dade8d9434de1e568ab0375baa4b513a49953432b696e31ce0bd419ec814e91e4694e24a9ea0acf23556568c6499c2c5)
(b 134
(b 154
(k 0x21eed2ecfd1438ca3e989da3a5398ea5290a7a1534b3a4832bd0f82ad44e5234dd6a53ade28691878c611a9b1ecab2a696414fd26d3146d2b445d2e7)
(k 0x177654248c98a18ab52754382a3a8891173ba51f232b294e57835a9e2226ea1abd1926c466864dced1b2427aa6f1109741a864dc7d7afd1ce12753cdd5f5a57b4856346e3e87841b9c6330edd43c7393a4da56bd888dd26ea1a770f46d1139c8347c47521b2a764d9068faf54a4f410eb129dfa2e8dabd13741ad4812355e163254f420e4ea5a1e9d13aa597a9ba6690c74318de41ad58aed))
(k 0x879ce873dc950817ba0a57a22749fa8e91abb2acad0a1c3ce95290e318de41a127e83c66eed9d890a6ef78f88d26c4125d3d3c4a71ee74a0dc6b5090c9de699abaaaa8a8282757b2776890c9d59185fa0bd185fab12350d3242b5fac188887a1ca33f4c10bd7e976324c159e1e74aa51f06b76892c3cfd425193a50db2a3eb552892a1a64ad4e72ad093058add))))
(b 159
(b 140
(k 0x67c643c55a10f5392e56a669096c21d4e67ce46d68bf5112bd15052e16c5565294699e5a97613962a34cf2d4bb8c886c85056e84866b233156341539514a2a42dd23a5a8e65790e67c3de215a6f15c1bd46cf12141ad445a6e879214dd0fac902a1a1d4ee9)
(b 182
(k 0x52e3ac145505435213243c616469522a5393a4b12357664bb50914f99a1e4489d48505514e1262a3a7a16253d54899ba9efd7499228c5191aa5a9c9d13a4bb14a915b93a1ec3a8aa7ac649e6625c6f15cb7a5a2c4ae3aa19ce7ea4ea5af42ed52106b15198a538a194cb1194c553d3a49d5d5bc9750c7e93aa192f4b4853346b2ddacf)
(k 0x4ce1233d0970a0e8eb44f11079088eb3cb578bb4a196a2967696c0cf0f54af52329d9efd4544dd5213aed3f4484fdaaa8691ad4a767a1a70982e91052d509749e2708588b2bd2d4a77eabc2352e12765c1c4e5274ea42f12dca77695e60846c35051274e96a78a32469cecf385d264a2ac5)))
(b 155
(b 111
(k 0xdf3f25caf49daa92bdc10f3f6ab8d1506ad0d072dcb5a58476864192e5ab567e234d12d53b20caf41e4efd0fd60882c353153d07127ada971908790ac7371458ea2a0df1d455fa9488ea9d29455c7436a996e9)
(b 207
(k 0x834bb9c47d525788ea4d1b2dc632bc876a96a659a2f74544b9aa1aeb53463a86a2ae309728dae0a6a335d1d88a762f428c6e4b97b1112ee32bd9e20c5398c14d2e41b5c78af5aa1cc49cc65e94a67c449b20d3b11d78a3241b55bafd0832f5fa6e85ee3a8303cc7526bd38c9b853bf6329aa0a8aa527198daae9)
(k 0x7b8a6d52f4cb22cc52dce72d4d12a43a59e6e9a24d87bb5cd14fd2704b98daae941d4c7ba2212e937e96e1961da5c8d23ea92dc475ee54a4a88911354af2a4b77e98eb68d86896e50bdd152bce35ac3de3e6a96e64bc447deecf9ea5e9a31b4449bb3e7aab65b8689ab5b4b854d3daefd2986b96e57bdc8f9ba459969bbc5112fe88a76719aa272d52bce39bbf50733)))
(b 179
(b 157
(k 0x18acf6594a242dda985aa968657a0c21a8ab15ba579c28e9fb2324c4856a889fa6995ead12b24d433188d24c8c94e78d0e1e464bb50c29dfa83a334b2733d0fd539baa193a87bc44e6b68e909959ba3594f219188ca2a7ea3450e1e7ea9d0d13d87a6a4d5317ea1af10a74090615553a1a812089aa96818cc855ad5)
(b 160
(k 0x11f374c554c1168d4dd0f93822cc72743caf314a5b1a0c8ea3e6292641a6e11d679a3113161f4310745aca8799657818d2ecf32cab3858a16ea5cdc67cad070cb344c687a6f43436233314b22dba8794a6589391b1168893ad58aad)
(b 166
(k 0xa33f453ad48141c6bb847e9a6af156c506ba8d1d689ba246dd20cd750dfb1f20e9c95e708a592eb54d9faa1855b842b5024192662ce4dd6b88ca049337576102ad50d0f21e8346c93538a326d4325c408de3d9565335c4cd435190e6323aa1a1e4ba4caaa7ea18a387a3e8312e84a7eb0a4e57840cfd279aab5e2d5)
(k 0x555aa23e9149cad6ea8257992c11466e992e7384f50a1c463656a4270887c451b35428699c44b68da3e5ba0e0ad53c45fb4b2228498a5b97653a3683c9cc973b4515))))
(b 199
(k 0x609ce4594a5abf46096a305412ed05037aedbb1d1e24bad63ef73143c59e568832a50749cfd436765b8bb104b1224b7434f12ac0a7419be867e96ecf888435ba5aa5cb762bb4476222a5ce82a1a609420e74bb3dfa7b9e269890ce51b3f4f7135415224e4918e9ee86bc56ae3)
(k 0x5338d1f2d4c5067cece32d5ea2d63e5498a83111688ed38cc539cf34349747cf741cac25d6aad18a689d243d1d3a5c6799827ba3e2a4e31eca13a4c12d42317c974ed1f314a509d4451d235da7ea3e11d93c451f689e66096a7b82f9dacf2ec8d304d13ddc6838dd0c4edfa718fd3451f2ee3a748f70ad74a728e912539eee347d6a6285b92e41bf45a9ce5192ee941d9f23)))))),
(b 167
(b 99
(b 187
(k 0x1864f66ad4c52e4d921a82a1e71a9c10572d156a4adde3ca4271a1eaf0516becd868ee6aa1ebd057af821c34c32d4e13b9265ca1e2bf0d2d6506be9ea52b7aee9db951d1565cb0c9e15f49c357ad1)
(b 79
(k 0x1232f47ea0aaf2a4ad364c3344668f22bda32929c414fd57897a236f4a545689c66caac3f56aa18cd539a66c9b62d592286d54b50f3f43965a87b6cc934d5e25aad4a51f2a42d68a1fa5ad3d439697ae516f96cada30d0d18ca1e90926529fae1)
(k 0x344c63b992e543c24c767f0fd88972549565d9866294e8796a9393c29c53279c2156672f5262be7f48ca724c772f6c62b0ce2795e538563f8539fd56324d13f4d970d2c25b0d25add52ce534d6a3c9526c81e9fc852ec6552c7928ca9689453f41850eb5294d95e882ad4ef58d4b43cbd34468a5b2920a96b84282b557dcab392a4b5de8297a87c355e43)))
(b 107
(b 136
(k 0x21a4999c9728a24d919baf687a42b397b75a5624296b94c3869c22b097499c34b06dcde222be1a434395b649cb5567090c4458626efd516ce90aa6868b7b2a90c450d5465612d56d3d67151b7a5a62cdd1f4ad53485ca73072a3288a3a77bc81ddcb1962a3e868a0c35494a5191769ea1b11475b71b)
(k 0x82c2cbb3151943429d268cb54dd072af5aa5da0a648ab6e9c2fd0dd648bf2bcab244d911b5da765a15e712b4dda289ba9dfadb))
(b 111
(k 0x14b111274a725c1ce1ad138c972b294932f466839c34e338656529fa7b0d12be8a93a425ec282875794efd38c3f61a94a6ed14845619a53bf4e32741ab0d4168a3ca2271a42af2de86a2294aba908a1dbc775dd5334d2f96b44e6e5)
(b 119
(k 0x1b2b19fd3b2f42559a5793a6c97a06555a4da262d2c21aaf27926bd9064b8d15e886bf421abd6694e16a3f50cc924d2168cdce6e5034506af6194e47853bbd26528932f4af3d87f105648db25d0d1cda24f24c68af5cb1b)
(k 0x2d54e0967748c7304c7b18c7968a5c236b129da25d9924e8f65e84a92e5d94ed14b49d32412533aad454351d6890e4e992b5096a1b454a51997abe254bb344b528d05434d59b8d14352d4be36bd729b293)))))
(b 172
(b 159
(k 0x1054bad4a902d516b9669a63b820a7b2790a818e6219a6d556abccf05748c932b56b4ed9a88af49192661a229d8af30d528e95a246af45972a710b54a462ce498f7054bd0b2b50d66825d5a96c2ec6504a95455f56d4b24ca4cbd0d48e1e9d854d64df1ec256f2aca24b90932e5625695253cc63ad1)
(b 111
(k 0x2ace654b94c32fc4d9411cd2f475ca82a9610d2eb954e85956cd2c4b536ce10a73c952448a925a39a5ea0a22e555a96859361132d0b1b55cb411cd0353472b1a618e6b18ba4dc461a25dc2d127442c8d1ecb934c459732343e1a25a4370a6e82882b54952f501495111e45a92b232b2a1a5e889a253cbf564d55454342e5a1b74f404d359ccda0c3428287b197a3791639a5a80896b6e2282cddcaaf)
(b 119
(k 0x2a2af1cd9a9510d08293d5622d2d4de1aaf669a68e9c2b52748ea1aa703cd049526d0566af4394f20db4dc3473415924e9625383cb349b22ca74a9232f556dd07329e3a669ba504a3374cd2bcf22249b36ca08fe4b922cd073c589e8f9366db7511559634bc3959a51d054d0e526ec6458f64bc4422ebe90a6e728b1d7d3f48d37a0b761a09ea325dc2d1)
(b 152
k0
(b 155
(b 201
(k 0xaf2f4f24a8c680aa4a52d4a717a4288696a0244a4c8299a5aa3a549628094e8b066986a75d9ba6497e0ee54a0ac357866ad5012a47b2bd7a73)
(k 0x58e46af22d364bad410e9b24d41668a36e92e8eaf4123455a98626c2792e44a0ca9689263b84b886498e6d16ea0229e931ed015157aab0bd06fd14d52f5655a92a2bc7353c8d9a0928cab55797e55b3682888566c6b5445a2045ad6829eb445052e96a9e53af5bb0d))
(k 0x414bd344dd1235a95e474af4fd1f4aa222945397a872a41cd92549265395e959b857dbabd27ea087324c9fd7c8727646b5868d157d3b42c954dc7b24d190732f6a23452e24d4e346469dc3c1cd7a549364993a53b74c340556df))))))
(b 174
(b 112
(k 0x12b4d6d9c2ef14172ad4a72f443d6a9485cd35de70959324dba09a685a230d0d3569ca216e52aceb66976679528a8a2acae54a4a900f369b2b968a2a93aad43db72d093a53674d986a99d6548b504fcbb0d2559261a2ce35c95a4a419d2d2b5375a91b134a14593acd38dcb05)
(b 106
(k 0x4b5ca4dc6ca96eaecdf2fcd933cab2545e91623ebb4150d37d265588b568a0a3a82b94ab4db342ac8b5c96a8795adb)
(k 0x8eb3c0f29b5c9163d95a758a0a5a8e9e4b512d544e70d275cacd41421b053bcb15c97e4ab645e8baa3add464ef21a4d8ce4ec152d5c9ca152779e42370d4b553828f294a8a8b2fdb617a4a9b6a9334ef414eb5d81cb454d8ba75b340b9b0cbe8a6990a46a170d14566a3672a7e96c156ac9)))
(b 175
(k 0x36e56af2d4cd3743352a4d86edbcaf36c8912fbda2c9b8dae4ab0dd5c9aa5d95e8c822e3ab929cab11195abdb6a91a26e829d6b414b529097b7d6b0f86a32116a8a8a96ad5190a3459ba5497657b260a88bace5)
(b 176
(b 159
(k 0x935d96aa70b52b51687942a2abc2a50a4584bb7cbb284bd1ccaf30cb92b48b3347ba883bd9cc58c821e5741a365cb7c919728b2b4c35a89fab4a924e16d11722d4af29696a36b96695227e5ea8ca92edba145545beb52a4af1ee1ec9)
(k 0x5459aaf514e343c9d10f57a8a968af4750f376365d17a5395a08b53cb4ad515ca71a1c25a9d539c6ab1a21a2b52bcab24d9a106af619468a8d92bcb529c12687acb242d52657952ab8795a1cc9322cd91fca71164894e6cb0caf2b46c93a46c931cc4f36cc9385a21fc46cfec9455191a4db364a12369345b3572ef))
(k 0x85c5436e2a6894b46e3ab915a8585dc54eb434a937cad2e4db538853550b494db4550f5797af1))))))⟩⟩⟩,
⟨⟨⟨(b 134
(b 160
(b 213
(k 0x634d99c8b21ccb2f445a9673adc45a969893a6299682ba4262dd414b53148ba589b5e85b6ba1650d963e511494495bafd39cc697)
(b 187
(k 0x1316ed6d274ed2b41427672a2a867e8a168af4a1b2c98a3e95aa6ad93b54e86d713d7a96a4693a8e9faad90b3f63e31629a5ca95be874b)
(b 226
(k 0x95d2d434556113d8ace50f13aa191a99a8e9d942649a685a5311062ecb398fbf42772643afa408acac4dd1faa1b45461a2712256a262d750c105623895650b751b25)
(k 0x9da2d1f4accb35c51e6295c3c88a4a7e896b7ac62db2b9cd049ca228ea168f9317ed2c47672c38dd92a2a23e95d153382874c24fd455111f2699fa74cc42a686699fb1d054e1d16a1895a2dd24d96f634fd4b84e964a4aca8a9ec94fd4cc469a65a9f22df1d26ca9a19fb3187e6c25e3e93a5682a12699d287a22235614e4469cf1121ea5bf6622a29cc9d1f4ad454ee4b83))))
(b 156
(k 0x10b5ba8c1e5463e54e52c74890b75194a55953191436fa329891a37ca925c8d8e88925d1988b8cdd098936b5234a7455be24a814648d415154b88b4652543d1541552c909b9ca4a5163295a622871d4c5c653821e1f4322d4f38e2a88ba42a6624d91a2ac9d26ca77c9622d4ab4489d1148d2acb14b844a2cb750cbd272989368aa464bba546494892f4496b31f59c14f5494c835ed0dbafd)
(b 172
(k 0x26d42a32a41eb219ca5d0f12e8fa86f92865a8a925cb57a906dd125a18a5b7c8398a7a0415195683285432dc877aa1e2254352c19d530f7588fa9c892845ed0df2d107cc8d6a659ae87b8c112bd0974da8651b74792c4cb4164a21ea7416622734748d3b2253103f4da634f276a594e65d0e32e9)
(k 0x9d4762ae938cb5053a2b1943d4374b54af09096ceb5a9ea8e9425e93150cf9494a328692c3dd26ec141bb616985ba8e229c8a5b7d43759c6728a720ca350c6f1ccab284a5a8687aa5f2d1))))
(b 116
(b 172
(k 0xd3314349bac9573923e8ca628eb8d41242106c118c9724dae4da1674916892c6358ed6ba8685a42749561be419db0f50c6d26c20c82a347c41a26b2a70a3c851daa9365549b254e78c85064e99d558b5153f4ec9fa769b48e4a5389735d4529c90a76a39da73d661a14e319364bce5470306b27126c979cd2c4e6c6d78f886a0d67234ad15992a328ea96e5044a0d824bb5e86dd)
(b 192
(k 0x3dc693b521244ab5a4415a66bc24c5464909a2729964da243ddbe5491a4b9d2909f25e8459d3051ce74a6d2187887abc976bb243dcd15d874c24f7345ca324df6b81a61ac9424d12a6a0bdce931642dd)
(b 202
(k 0xe52ec9b7b9d2d5232ac9bae75052911f94a624d9aeed02609b09bdcd750dbe469526995b3d4d7224c58d87bb7ce9a7c74484a78f9124d9aeaa852da7215a4e398bcc3a6427191a539da68890ba4dd728c13cdaf0d)
(b 112
(k 0x84b55294846bbcc50dc61317cc3d232f8df45a363264274c1474a0a5a54e469ca50daf0d)
(b 92
(k 0xa76ecc51d76a0a90b4c79b7ce712976a128ca4282ba452e5684a1a8ca62304ed544d1464e76ea7af9)
(k 0x11b28a79a528ea423751d7b9a2df09b6494e71a1294a828eaaa9e9a2f90d172a3682844c15a66b93648509415197487bb451b256989baf939d0d10d6eba443e868292b908f739d1d38e629e90f18e52df32dd421290b751d435057c8225c6d73dcbb1f28e9e686995a6324e32429ea0af73cdbe21290cac28add4d94590c35d361))))))
(b 107
(b 146
(k 0x15952c633a4f73941ce8b5392a72b2521274ab0a3469624e9d6909ee14c8b3f4630edcad107eaf48b18d0f3883f463a5a5c8b21c8346814e4abd47ca5434950ec8372b04474de3091a4e9e6286eb1cc6b20c63328e7474f3208a1a751d47ce718c9712560a3e73af4f311d39e6292c3ca6bb)
(k 0x254f72ecdf3051939c24a8b8294e73c3c76b2cbd105434e740850a34c118d2139441414692aca21055da04c12acda4486f19c3954a530fc831ac3de0a539ce7298d46d1))
(b 89
(b 146
(k 0x56b946526d0529cbb16c18da229cbb7b9d6739ca4db7c8293a879363564253dfa3949b2b50f18e86e9086b4495538635da3ed3242689fa769825d8ca649368d)
(k 0xfd53a0a23424613538c2b72c51b37ce53245b51b443cd0245946568b3be41bc8d53ab46368b4c9b0817b9a2629d24b85ba9caf28d163a48ca5c93a8660ac6f95e905314739f257a9cbb8781c556b72349b2bc286f9689a67b8a1b8d0f74a9d5ad5))
(b 71
(k 0x2ed2e4a94ed3025e9edd609765884a9d27e8f2dd1d23cb554e930d5539266e936182d53455a1aaad2c52e8d0565fab7375aa434f3649961f3211be4192ed73240bdf21ce710bc897e9d2dd608418bafd1ca609cedf32c6b106338d6f91264694e73adda2a3)
(b 188
(k 0x68a84e90b14e94320cf95396e4d8a71e41d2c1a792a8d9fadd324df32c7e6b83a54e3cb545a0814eb94d725c9b1023caecd3324a29309d6e96225d8250916739c653992284d329cad3e4936898a8d123418de5b8204f241a32d7609a61aed3649620d78c9e4893246ba123c992468e220cb7538b4225263585ba9d1b418fda2a3)
(b 179
(k 0x142d1041a9c8d68aac20cc17e92e5b996699d27695e58992a321a2da86a75da6b9ca7b85dba5ce3952535d1f15b4326dfadd0d17584e50331464dd4adee879ce21e7e974af4254b39dd2d5)
(k 0x3048132c5d35cd1414690fd53942609d24b98a6b95eab1ae0a737ab43f54e44a0ce7689d24b95e64936a31ee68a32739366297652cd72ace54149b6e8d7544f92dd1b38ce92626bb4c4e5ae87d0c3e55651c65aa13add344a131449906478aa6b92eab2bcc91822849734c936b996a326e8251)))))))),
(b 155
(b 136
(b 167
(k 0x27691a3a94a5b0d524499429dcac3ad3b26c7e2a493285632d4ce2573358cf63f53d4150d89d1c143579584dcf4b53551d8dbd446e5696a32137495bdfa2ad8b584f74a64a1e4ab46cf7464b53167a276fd4647b44d635161b2f156142ab3dc5d25526319d63c95e284971e503568224a6972bc7924c58c79279be3292a57a528d9dd7262850c6c434a53727)
(k 0x13656bd4979ea4b94275a7691a267dc94514fb4bc443b916438e688a3a3d8de498f26e9053dd1d39c933ed195493d40cf555455526399d681c750550c6c3263a6e9429582764f1d414c975a267db7c3761ab99ea56a4613386b747322c952b626a5893c75472b5132a5d624cb925d473ad134ec7b27ea49eb1d1be549364983ca8d729db7636fd))
(b 140
(k 0x4a64af52328296a57be48d8f2baac2459be93858ea293465f24148b28d45788458e681cbd1b48d333e55ef707953895c351346c91a5689a4c8b5a95a819233e5138cba49d9ea99a1a93886cbd3b49df20ad4349528d1da7ba5014ecf949e4615e7ca76e94cc8b15682b74a34062624b0124cf914692b7636fd)
(k 0x246873acb121a75a3689a320f697434a1554b791b3c1bea93f592e7089a2cad35c59602569f3237eabc12f32ba4a139c2e4974ce1a8d9425bbf5ba8295eb5)))
(b 147
(b 130
(k 0x1fce926c1bb05275525293e3d9723e887d64b94ab9c7e9ce21a7f29c871134ac15de8181469b6ec350524a8e92544d3782a1a957c841a9cb928c8b4a4375525c8fe399063b94253c15d6cd0a53f8a69470d495294dd137ca0a7e9ce136dd147052e4d74f5ee27aef0895494b054a4a175b442dccd43c91a8dde7e8a7c15d64d8529c47b2dca313b528f67f12fb1a765c8f693a6df2e1)
(b 172
(k 0x66a1f233ed1749d3b39ce146cb91a287a229da36eb0f66c9ba5650548cdd669a280a2f1313babace59d0f1ee662667b1061f94b5c9c27f35d139b8559eceb254a72dce126e4ef9)
(k 0x246e9869ba4a9f23a60a75b34ab3848e891b355f1baa8c4dde474651dd0d758869fc9b4adf281b440f6f76a9ba73a0a708a34143f9724d8f689be4e768c648e9e212f55a4733101919bb032e4eb7b9c60f64db5525474e10775585194c831a47b3f90ea98c642a064db44a17c9cf27)))
(b 131
(k 0x88bad1351bf4953bcd93d4a72acdd39cb5113545de81a325a9ce7885cad55f465232e65ca56819ba3d9d63c64693275d224d0344c833acb946dea24c9d9e274c8d1b295173d5facd19a226a32c4ab2a5de7192e7b828deed93364e28e51a3aef3dd275089b384eb0899fc9b11323906b977b34975aa3221b2344ce77e88e9b31b20cdd20611f89a8ca597889a8e3641b35ead1)
(b 159
(b 107
(k 0x4eb25192bc46dc2fd374a7314d90dd44ca74441dd3340cce24c770e28ba7c150d648a7a4d134edfacd22e52a064992b44cc559c266cd64a06499fa6382889a4d3f45d2b4ed6340d9ed1)
(b 91
(k 0x2bc246a32bd0f7eb3d1339cdd2d424f237ea769591d48cb98d9b2899bad1142ada367aa068ba56568d13c64e5ba223f4f533e76105448eea32dcce13eb548ce9091a8d123bd2c74cec1c56a3fc6c1c53ab729831acea7a25310e931c34f112e299d32344626cd)
(k 0x12e7c9fc8316a50a4a889b270a4ce933c3464270a0aad2dc14a71908fe0dd38b44cd284f11fcb72c4b529c19a9da78ce739ba5aa4e292cf6892d271b)))
(b 167
(b 99
(b 136
(k 0x15b093add8c434642561f133d50349cb18e67a92d325192552781a273b07b49dc294a5e54e2681a7a7ad2c2d5033242b31939ceeae7a8863d98b256962a72193a272b0c940d46af9fa5aa4e28f1328527958a12bdea0bacd28419d0e2e8da1ba3f2e4473ca8d271b)
(k 0x46d0d324434fa95891a8c85679aee127a7e9ea96a1aaf31406592c34b73ddba829c2b50675aab27ea26938f657821ad53e57cf724c794652738c4edc28da1a74bf6460f2a36eb542d4ce9da4e8da1e719b2538a13c95e375050dd6ad144aeb2e14b5273098b59d3b14733a4f2b3b9fa1e4476a28cabf45415273f47ec6cb3a563cb86464ad1936448e4296abe4ee1ec90dd8da1e96bf61acd))
(b 107
(k 0x21a21a4ea563bb25c288b3cab314af1fa6e9ea214829ea7e9dcaf385564fb5416e678294e899b2719fa1a47b093a38f69540ce12e4dd3b849d6d2b4ed1386b343b87b44c859588681886c0c46cf689cad927e889975112544bd1319d9eab37526d1)
(k 0xe152a067a8f56881fcef274c4c54351b9582acef27434e15692c3f5465592a578a34147735c449fcaf688689267aa9a6ea6f330b968856578f2399d32b0485ab474dca57e9a2146b71fae1255261e4b77ad2d5a7b)))
(k 0x13727222669064b96ef53a47b90d334953a4e76486caaccd4451b375eaa90b557952739d20f59da0a954359a2d4549f67ab34dd41497364fd08b1e50d66ba4f1899c21c2c90fd4d9aeb51e4952bc0f3034da0a909b2649e27a8797e93acd15111c71669ee3b992739fa12f4b9ecd726dea54b4636b9))))))⟩,
⟨(b 136
(b 119
(b 187
(k 0x4cbf4126b719562409326693b054f40d25bd24fb51a34225ea1ac6945c571fabda2e771161eceeaf9def558b1c7d91a2c9ea6e93216c7908d7e8ce4f9a44fa4e860697da54752356ebb0b72247769a1a0ee9327d351e5f683827a2c5f25c777a84f9d48d22c790ea46932650576a91a15cea891aa2e8ea4c9ddfaa7)
(k 0x22f5b4ecbd15b7fa32599ea91a762866996f5b48dfb3f20e54ba42dd4e838fb41cfd3d907235663a4fd31d3f59d171dd0d2dd073d67727090d0cc74ddb266a4a51c264b1a1912538b15bc9dfa77a0a1b22d92f4313f7eadccd11a53b4dfe0a77e9124cace0f4b))
(b 140
(b 187
(k 0x10d274a728cdd151868175fb594154e80822506fd2859eb1304c70e2638a340495285056784fbf4d342d4e7aadc13ed948932548a91948714c971fa7a9269fa18a11eccf2a412f4b1da4c53a7d6ebb)
(k 0x4fd6efd0bb7e92e6389fa4efd5b9a67b0bb405b26094e8a9ee82a1e7095a43cfd639a60a12c5233dbf5015bd2ce91273edb220d330b74f963273a5fa869a73b083588b6939232b4bb4b8876985da1d8e24d3f33cc75b891aecad2c4cf23298a42ff0cf589770574c2c27d0b9fa661764fbf50542cdd879a6a910607ec8ca74b43d2e50a1a1463c932fd3848129e8642d520ef49a84b11e48129d6eb3))
(b 98
(b 187
(k 0x33c284cfa191296a6286acd3b31c4165aa593f15cf534d3b4358eb1149565fa7b9f6234dd1ec9f17a2793e7790a73a76652846ea462791a4f94e86bb)
(k 0x214d925cd322cf7127a49a67b9ff4b3a4ef2f418eb12b5fa8a97a869a73b1fa27e90a96a4bf50d43ce73dd6253827d8f4310ae9495075dc2c2ee7e9d92661a668b97a0d661bf50b286ef879fea91b211b4933c972254b7e9de1fb0f4b5635bd1549e0eb3))
(b 161
(k 0xf72f5531748d4b2ccf54cd07059c155263c3c4151a599f66e9525e9825883bc5c9f6389f234a13d49353858c15553ec1e52682a163dadd771b)
(k 0x202b748d052f4e92a50745c2c5265e99e14e9f2a4cf5bc6c24e9f304f52751b24d6e8395a2a5053750141d632d067c6cc73a4fb5895a7aa0e69846e028ba244d274d3234f55bcec37452dfa8da3481385860f640942b1274bd2ec0fd5d966864495a8d6787b46da6a5)))))
(b 142
(b 106
(k 0x2e48b3b44dd72b2a928897e4cbf4b34650b2342657acd4b4a53bc172757ba46a29e288a1a7fa1666a6a246fd42cf13fd0a11b77c2cf722c2e6365996e8c95285bf546d513e4449f1a5de9694a11b329d2a325ca92dcbf5c91b42c06aa31d5fa7fbc4a93bdaabb)
(k 0x4647f1277e87eafd011fa7f98d7a3f91a9685fc05df213dc28d72589ee4e9da6a9de13e91a36d54b47d29428e16ef60bc48d9324291a4e9de858ef589423dc116893a8ca3e90a9f23582c711b859ee7da3299816f4b9398f1946c8542c3c6167ba32ef4f846546428fa54c447dbbcf12957abb))
(b 157
(b 140
(k 0x53ac6ff9b86ea6a7fd0c951ee1e5683ca9d210cf29e87051323c4b753bf646b34cc8b02c2f122e46fd4454f3b12357d4e135b9a86a7878305e2dd7d99e8aa220b72e542a72c60b1b0f75d93a7e87bbc4c76099e237273f5053fc45a42829fa7fcfc265ba9192e638ae7e8fd829774f1fa2fcf73c61e8298e69d0d4f0b)
(k 0x1daa51da588fa52842de31129582829724c843d21a1a64a909935cec34a229a90a3ec6c4b53250d4a9dc2d76dd17e3e89daecfd31cad2f49d4c9055c982cd17a1daa74ecdd3ea0a6692a5d89d1ce5ec845ebf532053a35dab310abd3f4634ec95528a7214e1414ed3f4b733516cf))
(b 160
(k 0x2e41d49d1f58e889665283eaa4f12e5072fcb729576468859ea4f926469528b07896d7ea510f85a0e9aa32a2916999ea8d98f1160b7449cff5ea1673883d0cf12ed0b053bfd6643e16789ba8dc442b60f3b3e858bf4f129cbf2dd161faa7274bd2fc952ed4acf)
(b 166
(k 0x18e4e877aa4f1236c75d8789432dcf12fe3692a9663bbca560b74e728c368f23c4831a4a124651add4e152a714b42ca953bf45ba4686a2e13ea925cbf8788585bc42157e3881a52abf3f4a12a493538fe374a15dc6d82698609172743c8baa42fcd74b03ad854e609770b01d5fa8aae54e172750aabd5729515c655fa0a172f5284dd5dc6d8ed5)
(k 0x96a659a44942ad2e44fd196aafc4292a66aec9688b3d4a942c51e7f0f6aa9cb105fc8d1604ac3cf15f96ead484bb0aaa6a691757e4f9464983aafc938d952a76ab04b32369d916639e25da0a96878a75720373f52c5c976538ae13ebb7ac6d3211b554b24ea33110a94e9274c9125894a45cb4a713f8dced9ebd)))))),
(b 112
(b 98
(b 132
(k 0x1aaf12224f8af0f2841b67b285f275b44c9216509925b9d24a88b9ed113f4a142dd705)
(k 0x82bacd53a41a6fb284d5385a20eed551cdb435ee8935cf13f443592859fa7591a7d9e212afd28477324fb3443ba1af73dc3c29a91c2daa64a1a7499e719ca759fb010e57e8e53f4a742daa8690b29da6509ae44ceb13a7e8ae3faa2772253710d7292993aae3fa6ed321aa16884dd0efd274f743415d66549ca4d9ae5d1119ba528d09b2ce1ee10b3749524d9ca8593e6bb55b6f9))
(b 134
(b 181
(k 0x2cd350b37e992a906154a466f89aa9d66870fd769f2409a2629368d10b789da9f1674ae5e599d67b0ed4f90250a6a7d9fa7487cacd1b37d0e1b662be4f657)
(k 0x1fa468c66a902f909ba5a54902db34df278b14cd0777584fc5c7b76a46408d32a47b7cc1424ee53f4f6a9a9699a7697a3e919c28ba2671886ab6fd5152f52d371dc7f55c166671fec648d5f8d942ab8a91ee6edb10e3d8fe4db4c72abe918c69bc9df2d1))
(b 140
(k 0xa710b49e566683d91b0b879b6fb39410edf87a16f140d011015c8f6959527288fb95a626b2b34d0f85bdc21ca96b9723da1e31854a25a20ee451ecb91526d9723d9e52a1a72b40ce515c4f43d3e3949f26cb342c6f086cad0349cb6225368790f599ca872166d9aea95383b127959b685a1e5b10385aa47b2cd02f9)
(k 0x13edb13e3d952d143d0502bb6cc17c9da738688bb0d4b4e73150f305f6344d3224ed10e7598ae782a0413aeb689b6439023f4d339cd736d521e4859f27bb6d2b0513b61ec94f982e10a7254e77687eaa4c94a45f405a27d982628949527d9c2f93b5b608371081bada276ca50b15d354bc15da281a1a75bec105d6e169a34cd))))
(b 114
(k 0x111a5a747d23446d8ae73dcdf364d726442dee4599e3a4d935d3a649ce429024684cbe4c94ab84c109d7d9123d92e3e9c247469384d33f4fb1f27da75725084a9a4451f48514503097be4eb9a9927ba055207d275d67b43c5492a4ebb43164e7ea22508fef96781ddf2729d64b91614d7ca75053dc7d4b53d254d327049174d63d9ca7db4ca10f93f8fa4bbf532d1)
(b 115
(b 124
(k 0xc5038a4cf1248f22c8d2d51b649a348b384a107b3ddaa409c2889a2348793449743d1a10d40d2a42be4f722ceb20405b8cb55f281a35baa9)
(b 136
(k 0x879f29540c9b03de1e936a824f2f62be59e81a74eb10d24df2374eb3b50f1274391af967a0603b2dbe4e5454c93ac45c0d52a70e56e85a7c93a469d6a10c97e864c3c9d374a17b92e709c619305285d61279bb6c3b13c3f5446940cf7464a14347f3f5f299)
(b 126
(k 0x33ce712b4ddf221e872548d8589b9144ea1e9537481234a74984aa4c873c50ad532410e9b9265ca74a97c9ee40c9b92a53be5aa2470f3ec1e5aa21a9b3e82788d3af94c84f5ba4a5d283a1a8786b16ce99bbe51adb)
(k 0xdb0fd36dd273b74e540cf12141356e9a9194d61a4d9ee10eb724d2a26efd1e50f48c6f2469912386a35b6f907ca74ed6e87486aa347d1e4dd7c9f6db41446bb4eb53902cf384d9046d32dd35ce746902459c20e73d92646b74813843960270a652ac9))))
(b 117
(b 100
(k 0x42e22729dc164771a5ba9309c4f1440a704c4f35be5aa6f9ca8d3848b04f6e9a27d8414fb669a45d459c2b905b819ca6490e70843d5c538586ebdceb38443939f29f1f25384dcd6c508cb25ca48dd293b74976d8f929d053c48b42c9f669c299)
(k 0x42b24215f276b148933c40834a2c7b204d5385124291ac10b94a99e11a61204cf24da24c982a11f28592a429366f9ca33485254d5678409f67cb448533c81b34819f272b553e1ab0b074be5aa939924b98c7304164e6d86e67be5aa649ce769ad1a035be5aa80a344325cc90d21a8ca8aa327e8f9235b64ab3532a7))
(k 0x1030db81be47b3c4858952144fa969b902db7c9fa7890c8d07cb14694a836df2d51a54e4293746c276954bdb7034aceb43cfd6e8f90b6819dadb25d0f3ec771a4853acfd469ac3e58a4690a3486e8d47743c8d3c881234cd12a2291a32b754e9328426e3bbe4d66999a48886b4440dba6693248a54e12359223a4cb6c9d0eb34a321f279244fd154fb1033bbadbacd35c813648d50ae4cf)))))⟩⟩,
⟨⟨(b 127
(b 144
(k 0x236b944bd4a73f4f31eaad3a409935be54e4f9e65e916449d32310b26df276c3c0d6c10ea60a16a77c856972753a50b0754490a4f91a8b305db1914e02d42b244fa9c5d799126082ee9653225495842e56122e96b993f0743d0d769aadd)
(b 120
(k 0x11a950973f4854a942155231049f1a48a8d26d53b5444519325de7bb647689d16d3126e1618c9b29d429389d284ed464a73b88d9dc18d1a3b94cdf26d9209e4dd0d193cd311dc85a4a0df3193c77a1a628c9253ad194f94d0add)
(b 140
(k 0x779ba6d274e70e7539552513a651113dd126994277860a24f76e9ce09b0d262a2a3e738888dcb9374c11a6aa459dc48cb926a6d4e75022deab97b836bf41b52d46d72f72b52111b5cb8c9e07754ae52e18ca927c69608772e5433745d47cf522c9b34c9903f418068fcee479166953a54a38651dc896e885c54694f45b26c4d2550d27d5a478dd434f91ad1f2466ea6d4e85)
(k 0x7b93ad3214c90c933ce32e52a46b9cdf3f4d91de286a14650d6e9be679a67388fa2c26dba8c9a6429ea71ab4df2e51a2a264a2d1934d1f26c1131946c9b41d0d6ea3e5e9eab938cdf4abb48c9ee2630b3f414cea8ca624a8ca6914e4e9124a9dca1852459fa8c9d26fa15bac1))))
(b 120
(k 0x3acb946d2326c465724f9d61b4a342c9d215ee0b936b6d1927c445f24fc2c9b77b64df02153e4694aed3fcfd879ea798552a4a5539721dcff364a329c792e4631d5ee4ec36d4ea92550b46dde12e990554a8ea3c91a4eb343b52a4e91adf29dce1369527409f42a74a63a92aa923426c9d739eedf6eb24cb)
(b 106
(b 144
(k 0xbdbbbf42f57252932f34650f3ec2f4c1b0a96518e63693eef33c3246b5164677a1e0d6fd6095285be47ca0ea59969ea1aa4a5a8fa1e27367304f942d3d8cbb448ca93e6f63999e167189f2ad43d2333e168fa36e9)
(b 160
(k 0x33ca33f48d43ce73bc853040cad32ea967399e8fa2c2559ee3)
(b 104
(k 0x64916cd045b66aa121aab64e92692a15d9afd0eec13bce7)
(k 0x1ac556a8718aa35234c11959a799cf1507b8e351348fd8aaca50a8a3e4e747d0d7191a14b3bab4710f575a1add3e45932d8275324365f21235b8d50d135d27b8aacc50d7188aba4aa94274b8c8b669928504dbf5f2069a8b548b454cf39dd2a5880b348b3f5927984dbe54b434a947cf31d2939427a9fa54b34e77183998cdd52cf914b2d84122cd28f8ee54b558295))))
(b 134
(k 0x594650a969b6fd39c09b42d4af91551573b246d35434cc94a93a6a9fa42b8c2869d32d2d5e835a553b32d0b22e1e21e54b25ceed)
(b 190
(k 0x9571bcc10af73f57a434ef71a2a75b548d32410b414b5fa25af93cd0f375924e887be4f509b52ccb56a15c6cd28691896b25ea568dd74818d12a93a421602d928d1b77a1edb1de7a87a9deaaa5aa5ab4f93ad0f469ee518325bef72867c8a1b75de719e693a470d0956ea4e50cdf43d2725d0a509faeb0a1d54db6ea5a66a467cbd4c628677a1eeb3e44b59af536ce2c1)
(b 99
(k 0x1ee953f4491e43f5b666a2a7ba14376b2669da9d0757b9de798214e6ad2559a7a9ce76b8c879ea7b86ea96952150f235da798768696e92e9523471264cd4f47573b24569da469e63a856a348b6d83cc64fd1727691679bdd46d9)
(k 0x65b4c851467693a42b64df0429ac8b5693e719eec139c22d5a658621de76ab4f3304856c93a21ecd719920df5b912c9739190ef4595a8cb6c752149d1da45875b74f95296e6f9dec139c7ca322ddce29a1e6eb2413dce6995a429fae3a5a34bd))))))),
(b 119
(b 188
(b 104
(k 0x1dc9b0549dcea46a9c512448105b349023b8b228881a5552c90be2e8b24d9e48f8a6268ee4b95286ac42d85ea365b6c8f2465d2365056f88bb5d0318d5289)
(k 0x2a4fd1e440cd240b1ce111296a328d37c1ea8f9e473144412449f469babb0697e8889346526c8936d0d3a84d2a4811e4bb0d27a9950d2e93d254db1a51aa70952746d28893275052ec6d34826a4c6d40832a4c269267aa249f47d350656ea6288a3efd434eab1))
(b 152
(k 0x2449d234a28fa8c82e9f4f26c92211998a4a869748cc24a944a8d2906d498d21d936279fa1b4eeab0fd3a81d4ca44bf4b64a8fe3b8328393124d453650941c7f3e83fc9d3ab1)
(b 176
(k 0x28c653a49714ea9a34cd27a4e91a7e99a24edf1956b25d1b3a5072748d336a6751be6491a8193a545d23b83b91293639ea83bbc41d1a4bb0c1dd465583aa9c911a40be7e897e832a9c89234bb6493aa9)
(k 0x98bf5091317e9fe809eaa28a6b7cfd849022026d97454c24fd55963350cd40e8a778da7f91b3bd01274ff46a1a84ca4535de74a4a9a864c5e0e175fa7ab74234e61a854a049d2ac0a73ed0e5a66a1a75a2a6a7e919534a3434ff4d429c792c4eafd3d43d4ea619de7fa0e8d9883bacac09b664a8a669d4bb0bb64a2e8c84b52ac92ee06a9274156db81a1a7abbcba13aef3f61311))))
(b 110
(b 147
(k 0x77afc14714d50713d82a0288a9a8694283a76415019a935445fa750bb17a064ea0ea90fd58a7284a6a3063293b844f66a4e9292c49329e0a142c12748524e1283bbc96aa2c0a3282a22948afa6e93bf533ac8b2cce130b)
(k 0xee9da167aa4a4db1d2709fbf50654b2d1b1536399e4d894b6c5b45d192750f41d530302147781aed3554a162962946c9b09b4e9828da1a54a842f8763d8b69312d4953d3dbd4aca22929829481bcce1286c2d8eef049aed521ea7b1b44d6368d1d4c143480a073b05d448be3046d3b8ca83aa58ee31d29da0e8da1a4fce93ae1649a0621421acf4191afd3d493186cd224d965936a5))
(b 120
(k 0x14e651453edf31ca11423e91e3b8ba4eaa49b23e4fa62206a93bd0b4c6526584293ec9245311e471888694ed0b46d112a4a11647932ca58ea34c3029a16c74f926618284a664c0c169f48d549314a421e93236871d49c8ec1c475423e94e468bb053bd0b6fb743e9fa14b0714d1a779c61b67e9f41e53a989fa8fa3a1e4536dc0d52749d6cf)
(b 114
(b 134
(k 0x2a67e2b926a4bad110fd44a16a547cef086c44ef204ae298fa5495b49b1c4354a0fafd50ca53bd077087d22552cb0d212a8b1b47d548ea2b93e65a4f03)
(b 104
(k 0x89044b86768e9d28b434a91097095a86c4444686ef054c16b26ea224fa130347c222858fa62225097e864a7c5724c6912a859fa894d63adf)
(k 0x225bf031353a844a4c6942c329d5be0812acd4651441547d449fa7b424224b6318fe6970b2c3a850c65818db1d2750b6f888b2d1b1fadf70a7c475021946d1f4dd3f5034486930495374891c22d9f485498829ed1f27d3541c869fadd4a440d0d0dc449a9be29a3e719de889113f4c981c74eaa9)))
(k 0x3e9868d1d4c72747710346a841028b8e9be3e88cc0c7d13622a71261dc8932481334911458881dc8963c14d27f834c0c7d4d4e367847637033bdbaa130552474476069aa3e88aa4ef25c2d902348ae4e9220ae5b388ef1597ec74dd275092a512df51af408b1d5430b618ba709964f89b4ec389f4a74b444a9450a2ce346888a348b3a45b40d46ad)))))⟩,
⟨(b 201
(b 115
(k 0x344bd324d315495374db0d5778db688ae8d099869b66ea2277841c34db6a9a6a70ef689aa789b6cf1fa679ba769a63bc652648d68856532d1375b61ded133dd60815b94ed53b42dc6e5c932d111a4c9aa6e99edb34cd74b0a7679ba608f11e2a7194dd255aa55c6b375b67f)
(b 125
(k 0x6abbc19e3b649b26a982952ac5798264a3a82842adcaf6aa9c9a9b664932359525c9aad708d579326a83599d720b6af2e61a888a32bccf6d82355e3b29cef2e56ed1)
(k 0xab3bb54c106da9c4b4c9aebb8f6355de3c50d36d9eaf0c75259a5896e6d8cd2acb72c46eb04db05eb3c8d29b44a78886796255b45c631d0d344f136c53076639824f9d2b70535b9e2ad94ebd6a8ab2c4cf29cd932431d125b9e2c1779053f45b91ad129c7db6cd53c47f31d72930d7355826d92a4099e29cfb2acd73bc36d4e4a8f6cf5793214ed53b4c116d7aa5)))
(b 219
(b 121
(k 0x35468a22a49c24c43b14d476aaa6932e42654e668a4b859e60a94465aa829a292c0c6e91d265a22ef19345aaf5)
(b 141
(k 0x10aab30cd9284cf2c4294d555b04c936c2acd5439521b711355867e881c959e829c2af)
(k 0x14ed54d5210c39ac142ddaadd0b99aa22d11b65399a60a3a67892c0dba7a8f52dcff51c2768d2c579c2679ba6a9828e86da1acf474c3538abded4940d2568c8c0fae12e58e5b962578e1649ea6e8a9b551d3851138caf6081b9729328f0355ca5a7af568a7c589c6464f14c5aa889926d94a14acf35559384c3415533dc9f3455f0f)))
(b 213
(b 141
(k 0x7a9ba6caac5886b5ecc35c8fa2994281b44cf36cc91ea6d867324d1679fa30dc2829aaaf111619c26aa068e9f6c1)
(b 211
(k 0x4751927c8ebdd3d4452927a94c143d6e226d79415115653da49826a911475235660694b443f532639826796edd)
(k 0x6a9eea70d5ac99edd16e9d972299d659b4492a670506b4f49b68a327b8af0b953532708ab6aa529ea22d10d5bda06dd639e21aab12dcaf2e503829dc3751a079e262e0a0d155a0a6e9823b639d69f0b76798678861c150d3c45620b032e4af3858e59824a86b467693d64a4c14773c53723)))
(b 165
(b 136
(k 0x1454d47789b38cd74ed21afaa60dd77dbc992acdba5c94bca96779aaa691d6b8ef0b98e94655d7c9954d4b49d3690d245b8c1444a3778ab7194e1dcef484d75c851cd4fb5789dbecdd4444cd215cc75335502e4ef99aa8995e84cd55ae1371137553a59aa52c4d96ea9ab36f3551d2aa8ea6a88d5ddf3d)
(k 0x1824a857d8cb72f4c70f192b049b77b54ed36c5c9b2559625e99276892aacd5474fb60b5c14b9dbf5925589ea4aef40c7f29cd7609aadd))
(b 159
(k 0xbd0bd82a327ba1ea5a4e0cf93d55a34937443e92989bb111193f9ba68cec19aa7649ee6e8992957a21ab330da35704ac34d93759260a7a9aa4a8ea0a11b355e4a7554cf0935be6b3d15f5994f0d31da2ef)
(k 0x1334ed3551cd51dc2957a2af0329433b0d5e8308d2655e5e9869b0c155932619526b32aa5a9299adeb19deaf86a95f0d2e54921aa52f4c1a3a0636d3d3c5494d49e9929a98660abe559bb0d1b6609faa69a66ecc6af8b)))))),
⟨(b 112
(b 119
(k 0x69a2c97a46759bef740c829fa69b9c669452748b64a467ca06ef39448e263342f10d162b95252d053bd23818711126d936869fc5708b48d9b038d8f736dcab5)
(b 107
(k 0x4150b42810ddf13648ee729fadf36cd346c26e87ded4a95a16eb0672d66a3b9ca859fa6d85a9ca87b54ef33c86f912d6d86a99c8b8290b779cf03)
(k 0xab3fa56770d595a9cdb40c2aecec526a86a368196e4392b6989590d034050d5591ab5123528c6889323da566c8a5a95a6eb04bdf37340c83969ee28e970996a98a678a325d1b0ab7c9ee7340c86ae60ab96be4a3a7a3e9590d6a9b1ee46a589740516e50919364320c324ce2198c75a2cfd3ed4621ed549ca13f4c9415321df133ac335d7233f48d394c567923134a10e54b8f64da067721556df)))
(b 124
(k 0x5a94add14624cf709385a9ce73154b010cef1329d26ef3c55658b7c0ed6fc2c7340cfb0b99fdbe81a564bcbd565ab2c375f277a1e0d6dd59d0346c834acdf24ccb1dc1ddde4c51f3147740cdb086fd6ec4ce23ade20f94bc3c6d16c0db279adf2899d6499e4027372d8c687a26959be419d665887be4ef0136fb2cdb4999d1a1ac830676abe513052e62df32cce6da4c559270338d4ea9)
(b 106
(k 0x7caa4df39ced10b3b6a66f93628dca548cd75885b549b18cdb394831cdf2028d37197cb54cb2acdf22cc981adc931312dd9e1faa976a1a216f937daa739a6b109355a1a28d0d958ab4360615686a36673f4e35491640d1b2a4ab1cc930d591a3e71a068caaa6dc34f712354e1a5b9b682a2dca2065b081996aa5ba562b9e286869a966a8b758571fce518ceb0854159a2f9128694676a4c919a686c0d96b5)
(b 130
(b 119
(k 0x10748d0326c1fd2a338aa1de7f36ccd415467089b2a56b453944a99a519c226ce55a9b72106eb7d2a5abf4155328e91a7096a4d8e7254e12349b2d64609566c6cdf77a7412a6d9ca32b754276902738fa7082a9a4a14e96240ccd26d133956a12fbdc4d2354d054ec4be0a9aa768e9dea98af1b23a8693703395468b)
(k 0x91b7ce533d03051a2ca9829de469ce72ac4c510b48c9352a064c8869a70333d1343c8d3f49310d524d8fd7299ab5))
(k 0x32c46596628da409aab9254a909165aac8d384499a6b1))))),
(b 136
(b 187
(k 0x1fa73c651541435df273888a752121cf77ad54375d273a967b9af431f67ba8e1767735cfd7cc7c27b11415f26e99adb)
(b 213
(k 0x13f4ed0b133759eea91ee8fb7c1b6dd928b98ca4656ba44ed668895299856ace4a8f9bef9)
(b 96
(k 0x90a32fd44545454e75e473a2a7ec7c177197ea5288a2a11ab32255a253257bd0cdb19e539ae3e55a6f9c6749b70d)
(k 0x73cf4db10f5d9ae2edb725415191a66f8df7cc7c699ce7c9ae6f9d30d1d67aa228ca1a32dd26da3e1ef3d47dbe24f671ad5b37df38350c3ddfa74a1a1bf1f1ce92d0d19434d30eee95184956743435ba6d83f2847712559a7ad336d0d3a55a152bd2347129d9a286cf1aca70fd8fa4a58b7cad03f41a1a5ea96569194154ba1acdf369))))
(b 154
(k 0xfd1552bd2f053ec893d5154650d43cad1ae87943464f52fd5a8d91b13b5399e90a7a46a0a50c65f2d5046dfabbaa899cf61e8c82ed059eb3c5d67aa2a9b1946df2e7088b2dea45455637113cd4d514fb47dce86842b3cad29e32cd)
(b 142
(k 0xfd18c9ba0af4cb2ab0d494db3dc50cf9799ea6db5c1eaafa3946929b64e9d2243333cd2536c9d3a59a2872949c9d2cd3352d2346df305)
(b 130
(k 0x1fa5ea0a6e9b6a919a7e97a2edba25cdf494dd2de0a8cbac1b6a3375faf728a9296d36cbb14953a4acd2ce0a5052137427e0a6b9bb250bdba966a5a76539274edb7197e8cf464d715f052ccdd2f61af911f36cf77c9a635e1e5ea8e1214f8d68dc152343c9b669252cdbaf31056f97e2830543549534678eaa6c95337ca2ab18f312554a37056682aa2a8d11a952f4cd46c8caedbae7)
(k 0x4f4a6c6529414dd20a6a9ce8d9966eaec1274dbe5aa0f9518ea75b3c82946bb32cf325429d3b50cb37c916d50485d77529d52286f94d9e62fcf51c4f93cc9d8db35fabd36c87a8a929ce538b3b3d5116eb3c64d31195e95a829ba998a0c961f43434db8a8b3c552529e99a8f0d9089e9cf2343d474fd3b5254321e7389face0a9d8cf6ec942cd47a7ace9fa860db53d1d679dc65fae9)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x400000060000200080000200000000000000000000000, 0x40000000000000000000000000210842028ca188420080000000000000000000000000) ∧
ClosedState 279 (0x100000000068000200000080000000000000000000000000, 0x40000000000000000000000084810842028ca108420000000000000000000000000000)) ∧
(ClosedState 279 (0x20000060000202000004000000000000000000000000, 0x40000000000000000000000000010842028ca1084a0080000000000000000000000000) ∧
ClosedState 279 (0x100080000060000200000080000000000000000000000000, 0x40000000000000000000000084010842028ca11d460000000000000000000000000000))) ∧
((ClosedState 279 (0x400800060000200000080000000000000000000000000, 0x400000000000000000080008880108420a8ca108420000000000000000000000000000) ∧
ClosedState 279 (0x400000060010200080000000000000000000000000000, 0x40000000000000000000000000210842028ca188420080200000000000000000000000)) ∧
(ClosedState 279 (0x100080000060000201000080000000000000000000000000, 0x40000000000000000000000084010842028ca10c420000000000000000000000000000) ∧
ClosedState 279 (0x20002060000200000000010000000000000000000000, 0x40000000000000000000000000010842028ca10a4a0084000000000000000000000000)))) ∧
(((ClosedState 279 (0x20000060000200000000010000000000000000000000, 0x40000000000000000000000000010862028ca10a4a0086000000000000000000000000) ∧
ClosedState 279 (0x60000202000000000000000000000000000000, 0x40000000000000000000000004210862028ca188420080000000000000000000000000)) ∧
(ClosedState 279 (0x8000000060400200000080000000000000000000000000, 0x40000000000000000000000000010966028da108420000000000000000000000000000) ∧
ClosedState 279 (0x40000080000060000200000080000000000000000000000000, 0x40000000000000000000001084010842028ca108420000000000000000000000000000))) ∧
((ClosedState 279 (0xc00000060000280000080000000000000000000000000, 0x40000000000000000000000080010842028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x8000000060000600000080000000000000000000000000, 0x4000000000000000000000000001096602cda108420000000000000000000000000000)) ∧
(ClosedState 279 (0x8000000460000200000080000000000000000000000000, 0x40000000000000000000000000010962028da108420000000000000000000000000000) ∧
(ClosedState 279 (0x100080000060000200040080000000000000000000000000, 0x40000000000000000000000084010842028ca11d420000000000000000000000000000) ∧
ClosedState 279 (0x100080000060000210000080000000000000000000000000, 0x40000000000000000000000084010842028ca10d420000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 167
(b 136
(b 193
(b 201
(k 0x469c4cf03151b195b9065c8fe6caacb12bcdb254a1083679aa62a3a5a9b6a71fa468a11c48d29c43b396a08d051c5121e58a3f882a34b93751146db699)
(b 211
(k 0x991323596af731495305291250eee66fa021569926e5683d4c11b73444765cc6c2ad9e1188626c4b498f6b70ab5b8894c95e94a6a8e972eb)
(k 0xb3a8e4496e219b68297262a36132dd224b731556142e12ad1b4d8a756449264692e5052ac265fa3da84c1b993c37d564db06a39352acdd33ee63dcab384df8c92f8384ca25d688c3c4be3aaaa4209b5acd51db3a5a534b72acc146cfd8c93525a9aa92b9cbcdb838a3c84e52ddd723)))
(b 181
(b 99
(k 0x62c25c6d50ac7735fc4c942558ba469c3670ef37ecf0d4ec374a1b9c6425eef4d7169da9707)
(k 0x4ca853d132b50d5a8932a595e7e82bdfa50e2cb59baf66fd9c1fd428c9564654e27aeb0b54c9c69aace8388cdf4651a1256faacb538a2429daa949f688a3a8293267b14aca6a559ba1bea13f415d5f7eabd196784ca8493355352bcb52143bd0a5a93257aacfe7bc3433d5e5092e418d614408d5e509bb73414b99ac833dd32db))
(b 211
(b 144
(k 0x1322ec94dd3dcb5254b73046b0c14699f0703dabd9e539ba5c811dcd1d444b946a0a5a846a64d737)
(k 0x55932aaa840d6992aeaa60a6eb526efd57c5582d556a7264970ab1183775a6e6092e40cd68d138e23f855a9c3ace649a35370ab4694267025a356a7f77a243b0952363214e46dbcf72de46aac9519d266092ec50d5558ab1a54e4b82adfa498dc496786d1421b59d49846af8d63740caf3f46725d1ab70765793224d567781b52679235420999295e3292eab1756a9b))
(b 201
(k 0x11aaf1fe2d5f16377b071b06de2c6e046b6e938b4ed4d434e39789f6f09336ca1098768289e172db434c54ae7225e892850d4d44850dc5bf4c5046db57d5c55942579324989daaca12be1a475996d9193f4db3be667f)
(b 161
(k 0x48d275746c2366657a1a4d92f434fe7ba850311b75a0eb3a0624681a5f5786881a0e86d5d36b5)
(k 0x16abbaa66dac6a3af6b3a6a7ea768392110d8c8da9c95e9a84ca249b50cacdb04e758df3dcafa7867d3d771fe5733049536afa79d71baf93c11b2520ece4b8d66f9d64ecfe1714bd5f4f8d88c8a739595b78cf4f41d2f1fe060a14ddbc1949b9d956499fcdb60d0512b82a43034bc2861a6d93683a5675abeaf23))))))
(b 116
(b 144
(k 0x8d9eea2abe4f3b4dd305330d67482e6e6671a5331adee4688d375834b0ce4d95ebd8fe53a8aa5982ab826e8b25435d3230991da663585c91a234e84cba4a7a2cdc7b932578af284a79a870dcce9918494e28326ca16e823154e11ad1b0f)
(k 0x3dc2acfe38a56653944c95672c340ca92ba4e2c529c4e935214af275379992387891aadc62abc42bc66709454ac873dd0d74a6c1c71b82a8e1d232a47053f55646a1a4dd313c49b3144b9deab769cacf0d5878aa4d93a468154fe539364ea56e940d5f3061a4349b13c87254c17e8a14c4892e45ca070d055b3e5e2ab15dadd))
(b 144
(k 0x3dd32af0a5aa51a26e99678fe72936dd4141e4fd4b4b73b59e25f0d4654b087264f23795e54cdca2a664ea1e548d643bddaaa71727b9527695e4d94e137a5cbc4dd3a54a1ee9679b21b49d3dc9b4dd0d29c4dce2d94c98225ea581ad33574cd0f9bb642524ec94f21ae6eaaa0a869254353787ba51ac5)
(b 140
(b 126
(k 0x4943dd2a82c65370ca6ca6a60a4a9314e558f22ac791bc811652aa35d260a0685)
(k 0x234a50329c5ee718f24d91a0ca42ba5ba7eaac99010ce2f742d02af33c9d2c47e95646a5615f0f375212c43f562579c68d127589fa7b95f05989ca11afd2ace58684eba4af1d2e5484c1071c15d28d5ba544dd0a9892a4d96e435514d4ef4b52742d3d4652b41449e0a85a32b726dd224ca896e1a5e2488fa98a7a4da141050a9eabdeea7))
(k 0x13d093629de36a1a142ef204e33f52746b3cdf2544b52a369427bb844084dd237e94296a9cc5679be4aa1aaf0897798a49442dda87a4e4ea347f4d4fd6e9e2c1)))))
(b 159
(b 136
(b 117
(k 0x1234848da9c2b41d0349c55dde81a4e9181bbbd0749e968d02ae0e377789791a560daa12355e2bc4f48c8b32e4ecf)
(b 90
(k 0x3f532988e3052d465932839863d9727f2a4ab1525095e7e96a83a9c37e961fb2191a7a82a568d8df2bd294749987a0641d036589ac1c5b324a937c4f5421b49964c6d0377a345ce368184ca2d1b93996e5)
(b 180
(k 0x4ad2748c37eb29aa9d031be81b942af235794a659164c887bf4a16f846e8f0f48d071fddecf)
(k 0x4cc9c2652e5495ee5274275565a9027e9323f55ecf0694e9564c8b557d272bce7324b28d0c94699e19e72c1ca93856a5394753cfb475fa1331d0997eb3cdd3847f29e4e6504d5beab29ca942843c8d195beab29d26578cf385050976f9c283a359221f470cf87a0e6494e9bcd42653943d9e61c8dfa41caf1bca91924c9561b51a6e9ca5329c3f4ef87a566e9956b31))))
(k 0x385df214f4f13951129c4ba3655e5670a0699916779da14e8d2a4992561f05032a54415324aa35ce50a1a4348d494ed5a846c0c7f60b7415546bbd825792a7ea1a7b9e2d910f86996458fa29c919fa85a22728f62c9c245887a2d2382b255e0f157a1b0f4b52b41d0106591a5a8e905475e295a02e93bd6a6e8af4149d1b48115e989e28291686ad43f4b54694e4e916cb375dacf))
(b 175
(b 160
(k 0xa594ed1222cb22cd70d793aad0b3bcb929682a5e549de53842d8268d2d1a6bb741429b22ca76e9a28383a5ba83d2d2f32d1a5784eca18ec1d2b53c9749c55ade938de4192e50cbcdd6ba0ab5)
(k 0x16ad139d0b1167394b5a9625595e7da0a65ba52748c6ba1a6093a7396a49c954650b194b5414d910bb4a8aa3abdaa3ec116974dad4a735d05375b6324475926e9c51904f5aa3a6ea6c97b5c4bdb67f0df72ae6474dd416469e872a64b96b9972768bdc5a91a5b9526c897ad4c9364e942e0203f2356a5492650b45193650b4482456a4e92a6494e8aba4c1345baef))
(b 191
(b 157
(k 0x36ca71b66aa1e86a3a53cbce11ab050a7274af6ab944996a24d0b234b56a95e70bbccf16a16b1d43daa60bc4cb06ea5eab42daa7395e5156a6099e47d969b9c2fd)
(k 0x192df26e6ec2d0520e10771abd1137c57d3e3615b4b9930793b9443e1a64a0a8593a6a91d32cdf35582709b6f1055943350fe9aa728aa4dbe57af633c1a29930caf304235070f1f84aa64e130526df649c6ef087b4443daaa7385be858939c4d129c7f4ccef46c354e16f95e539366da3a86c3e5e064c95bf0f82897c9cdf324db32d0746de225cb746c265a2df20dcaf7))
(b 119
(k 0xb576c1c629a27499257942095a5b24a1779fadf06fd2ce922dee6d9e252e0e6b996e50769c2829ceef3dd92459966b9566e98a7e850b74af235b619276bf4fb2bce33dc9d39c93013d328d64936ef688579f665ae6e53c426b5f51dae45bb537374c93dc404e22a91a4d996e90578cca9285da1c5ba659ee64844a34af68bbd6b1b)
(b 199
(b 155
(k 0x29eb99ce789ee6fc6d2708b9c9c611d9cb45ee789971f)
(k 0x6bcec559da046bb592653c4415e25354a4e0a655bb6767dc3c428a62d855a0ed1508861a49911f20d868d33d92ef182769ee7d9c24b86bbdcf141a5e16b2f3c43c56a8891a70bb4fd39cfb83868a845b3b4386e6b51da6894283068ce73aab8ce6b8e13fa4ddecb21e76996959ae1b6f1364ab2341c28d6c9daef39c779c27ea5e9ba36d7298879e2d93041e2d5b3a6ef74acdb3ece73f4829de6dbb5070b))
(b 95
(b 179
(k 0x3f5bb271b2749dacb3547bac6a5b5c06f1b59d4fce8fe2969d09d679374f485d21c33952c4346d294055358eae9bbbc3c6ce4d8d90cea93f5270d519a36a99dee9b9877bb4e7364e14bc47e3697bdc49ee6ab9e2bf8993565655e3e47dde65ba6c70f)
(k 0x3eced3a41536ec7cd7a592f060b25ba8391a55a6b4b1fd5777819556f71ba7b942b79834b0cce909acbdee7d9c273a223dcef4456f1ef353f52fa5d8e1edf1d2e506fae71d57dca23aed3ed354bccf384c187aa69b88fbdd63444e3395733a5961576eb7d4743c4d5a2738fe709825a9d37314e46aae78a9667894a5e9ab7e1e1bac932cfe74d8ddf1b))
(b 87
(b 223
(k 0x2841de6bcee0e25ef760c3bd929aa4f3b3ecfd3c61edf36cb51ec3753250a6a55a4e7e87ebb4f716ae957c67942ef49d971b07e94f0f33ccb7489eb75da6b86b9aa70c3d5f78822e4f1b4bc27b2f6aa928fc3c2ae4e6ab5dee3851b3c49e9aa73a62a6a5a9cc7ddf0b)
(k 0xdf1de6fa326496a6da4f1b41c1baedab9ee1eedb32ce73764e203670d56ebbccb3c52b74859daaef3b4f71b6f187c2c1bb1b3c63e85a0e0b56ea2cdb32dd2e5))
(k 0x3a46893a4c9b6959431b37436dd283b949b))))))))),
(b 120
(b 172
(b 98
(k 0x4650535c47d6687a7e6393e8d9d685bdce911f599e27b9d2759e68d93e8baf4cb143b092e1ff4b46c9f47d0b7b8d26784f8e7550691ece66793f4375842a6755122974ecbca3eb326df2d1)
(b 130
(k 0x1470f2340a68d28e1e9f0469349d1f61e1ec695ea5af13444f8591e47d42d46f711f3ba6e31aae2784dd1acf1d5a20d2a3235ae09b1dc7bb3a8d7a4f92d0cca928cb333d313042452e60d553b26e1ef9)
(b 74
(k 0x146799f2d71dd0527c5649f3c4e96a9d654af4cf0c1499525c937768f624e9cd85253fd575251952c55d0a24e4e7da72b1a97377ca362548d10f499668da7e5315c21c9f6a91a651724993e46addd6d1)
(k 0x11ac128ccf1464699e9108d6093e7c9b26a99e490eb285b20ff74a367cb450f254cb1721f29f2e4ff6a99636546f748bec414bd4899667bc411a9c9e2cb60952689b24f8ea12ee9464b3679641466cbfdee798ea4699e749960aad5244f914f74b3da278825df2a3384f13acf35e9e41d6a1254d72f49f6a9960ae3da14b36783e436d132cbd27c2f5f2d93c4853a82cb5c9f1b4cb25546b1))))
(b 166
(b 179
(k 0x42a641e4ee649a265cd42557e6a9322c8da265a27b0a1a651b689b2519827097eff060cdd31584621dcd1304c92653d10a87cc53f2e84c4e285284bf9ab741fc974fc854b592689b29f)
(b 181
(b 130
(k 0x9d4f926e112549b74288f25992e3a982a3024bb52a508f23a8274f64f9dd0a6eafc27f0699a3eb18216ab597c9366e84fd56361ed1b13cbf18d3f2cca925c4292e9f2c2dd2868699)
(k 0xf22dc65352c4dd01c553216e8f62e9224f88cb44573a42ea4edd27d328517b7c86ecc5274d5394651fa5898d4636788589663cbfd5931c573053527c0a321389322e866dda1a4cbf1c20f7293ecf16a817527436e8dd15c554c97ea1))
(b 173
(k 0x26686c92e44ba3e9ba4c4f04ca14a1272a2af64ea4cbfa1ba43b942c4a72b1a4a12a42b24d92849f07b27d929d32c1dd325489a64942d1a1cfc9ba3e7897e59d3752d194f5f2928bab2539495193c4dd10abfa98254f26e92e9928c18d6e3b9ba4ba4c87085b39b29f9ec1ed92bf32e8727099214dd1d52768879275929a9e250a431b)
(k 0x1d29994263aaeadac6a9926fb264853254b0f12c449942dd28c9fa1855ea22f6e9a193a930dd4d66ea17d9931b49c99afa8c8999dcfb5c9e64fa6af9))))
(b 160
(k 0x50a6674a2eef49c49942939931b050b7562034cde868d2859248c3c10551b2519998d19397e4f97a1638f82fa8c4aafe8620aa39ba6260a76286d14c51a4db24a187be4f306eafd9213ec954d193451b9894254ca121e6b9a24fb2539464c13a63f07020c3d2a235a236878a4dba3b8234c7aeac668b25394b49d4853f4f9970b)
(b 164
k0
(b 157
(k 0x22a779b283c2c24da285a32468b3b44936e972789193c5b30510f2762a96a32a89222f5196c93747d350531de869ac6d0768bec8793a21e9360a163ba426c85bcf53759ceb4c459e4ea9a7e9cab30b46427e6319d324394a5c8739945346d370734c9223c8d27749d0da2ff)
(b 142
(k 0x4dd052f64e4f9ae96be4fb3c4a5a0e8585fc1d338aa7e7d827efa51aa3054d428e6afb44636ef)
(b 136
(k 0x4dd278109fb26864c442824d65323a9627d8d29cd0e1ea9a160ef790c94693258a73433ee36ff4845d6b26ea525ba729082847ba1c3c859271b82a327dbad0704c6535113c50d26509931b2cd2d828f2739ba889f6ef162829f6214b16a9420d2851e4a121cb3936509ed9e19e8fb25194a4fb1949b46888acc9708d9099aba8a1d853788a328528532f9)
(k 0x8d88da6caca2a46a724d97e8d88d274bf25485a8d0dfee7042bfc46a0b1b4ed3ef14b4c141c4a89a3e84a0f65d27c932947da2a6a51419f5d889ce4f8ea9c97e46e1c23511a1aaa3ba52989e36342839e8a991f48d59895608236c7594d5111635ecfe49a7e5af9))))))))
(b 124
(b 162
(k 0x46ca9519dc438f63b8c62b8dabf051b26163b8da7cbbc7fb5c192bf879fa147879f238bdd46889e6bd02bc3dee798ee8b9262c5fa2fe16cb2aa7ba1a8c9da2c5274661e8ba2a0ea42aeeb12a5150aaac5ee74a1e92a2a89858b110a85aa4cb2f4928ea46c6dfadd)
(k 0x126dd5894251bdc21ef968838c9554be4dd3bccb3cc3e5a26ebf6968d0f72c57e7e99604d61f374c5baf7152f932d07389e61526597f4349c4d61e9fc2cf33f4a9bfc21aa987a6677a4ef9318f33bcf92fd1b210a1bde1e7496e6a9de438dd43d075f91a79b1c3f51225452dfe64a8ced444e141d1b38cef234f359996528f7284d5087b75ee799de7ca4d62d7))
(b 114
(b 136
(b 134
(k 0x28687a96ff4b53349d1747d2142d0121608ba8a4d0b8da7e99a4250a4e0899c9465d26415d46499521135b20cf6850d61a49fa1a026d7ebac9ba4ea58534147b0a62b9a6bd91217cf64aa161ef924a879f69ba3e939428392149c7947d438089f9b49928c909464395249899cc5433da15fae9)
(b 127
(k 0x8d95c41d0275a4e74a2e49ae48542c871de50a2285a0e7d85c8f6eb42d0747dfa99)
(b 141
(k 0x1a4d3414e715250a6a498294f74358ca324da6f71278fa367d9fb07404286b38784ba4c6b1124c90293aa6b3295ee7d9b24c4a539c1137958c9769a4f5345e36ff2668dbbc446ce286a31acd312a4c8f69aa4e1e5eaa6f9)
(b 176
(k 0x4f8825b25c1b5fa3a90b31042c94b6288ea50c7c0bafd41d011b6da28c9a1b4973dd6713c8592a248d8f64093e4990ab71323d902205722090a6523ea19d67b9fe83a1647cfd2252521497112408ea42994c9284358ea499129696642d0e1e06d80bdcd93f4e33b64e630c95650b284dd1ecd387a4e5c9d234c8947e660f6d332cb93bc9f146867f)
(k 0x20eef3b450e1e7fa0e80bac83b9c216863a97a99aae6abe442c6549d1f7b90f214e37ca2e13280bdcfd45cef133070ea4c90af9909fd1b)))))
(b 160
(k 0x7f04ea4d0b6e90ac728c12aa3649ba7b9de8da2e98b5c040d1e1ea3649ba4ea227ebc451a3674a9693808178835464d1d48539d9250c9d39dbb05)
(k 0x9f20a40a5af1254c70496b2cf3fd0a4e9de3aa0ae710542ba4f309d6e8aa3a9e251a0a23f0507fc6d46428fa13ea3a8e1ef131cbf70bdc64b8cd50a16b9de78a16429eed90bd28cc91d485274e12560a6e88daf4f30c94f8f71b4bd6c92e429d259a8de23e47ca1e5ea369fa8cdd354e138dae6798efd)))
(b 122
(k 0x46d367098e7394a3f946f733439df2789de5184e946f126c9546c7fb9d0d1fcc77bb24f301954b1b4b4326363ba55277387cc3c32636e727c772f59a42b8c1d4f328d366391ad90bd7ca363e4a523451bc49d1fd2138e1e8b887bc4d98598e10f4db249d2146547d0d4860eed)
(b 115
(b 130
(k 0x89318fae73bca106373a34fd374112f9469020a1879de8dbdd071548d08d0b61e2ebe4fd4cb44415da549ce7c87ba0aa92e5020ff44bdc43dce7ebe5073bd3209944b9ce13f4ef13382824a6c8987a4e8dbb51a95052dae954151b095224591f4816b88d82c3cf176852cced706720c7d1313497dae1f5e24dc3dee02ba361e950ec43d369bb440cd36bd7c846c14d73c5dea3)
(k 0x8540946e70ff739f24991f164692dc9526c25dee4a9062090a4da641ae5326c99b18338a6d733e6e3fcbe7920419d27415ee769d65e85ed65f20fb7e8cd1934c992361e77a2546112d72141c60a779ae67882b54dd33cf987a4c1b5526e99e7ca0443d2677832ca42d2150d26d157b92a71a0e06332c849b7ca6421f0524dd677a02718892642d2150514b28b8c9b7ca3542d1))
(b 121
(k 0x8bbf50f2651b49c7b8867caa635a368bb5c7b9f67e8f224f6343df24c9de8ba6c7b8d26e9967ca84c70a3415d2265273a50f7ea2e718146fd82b652d43ce37c9e6cd14346e0a1eca93c4ed12a82819a6d3346deeb19de0577ec6c9758de2a3334e787a0224ee12a49f0e18799a7e9a2990428870f4da6e78af6a9a8df2c9)
(b 119
(k 0x2660a7993ed9046b9ce98da0ee33e4dd1d27d9f240875c14d33ec090c6e7e7775bf49b41d323bd3f3dcfd25c225fe1053bb65f23e507415db2708cb660ae9112389369c9f64c86c9dc991e5af1b51b4482826d2a46d2dda808e1414a326ce77b9e2071bb4fd55d374ac152112e4d91a969dad127df20ed4ac1486c6d07234d94fddec9)
(k 0x4fe028cb3c46e02eb1d51738ced24ef93dcef0e9828e67688291aeb3dcef8d9b27ca4d42237490fd4fcc69b3ec3b4d98c831d64ed46c9f44902a4c1411b48bf5d610a891e4fb46dd27cb3d46d1039e16f727532789de469da6e93e7e885b9d053b5173bd2a11b67a54e3405053b482bbcfd24e67be5a2c9))))))))⟩,
⟨(b 155
(b 172
(b 187
(k 0x518ee54a26459a2a18963d9ba65a66231733ba063743747bb9ccd1d45a8e6593629ea92c4d1336262bea39ddf253066b46866e9f21a34353e066aa767329e88a0628699a06a39dc03ea388a8f4f66931555033e53d51da224aa4b751d49d31485aa9303baa49724da24d9420f2932a49f25c4f0689d6867312136922248f27766916b9)
(b 97
(b 199
(k 0x7645ae4eb32c0777344cde1fa861b86522c711d46923a4c50626aaafe0ee3fa19cc4f0ca528ee67ca0c4cf52bd4b5543ad0c0deca20a1a58d6c216aa68a128995e45a23732398c1e47722d26344af2fc59642cd2ed49548e6242d11dcbf5c94c344e742463b98869625ba4c63ad8688c6473e443a18e6344dd1dc931ce26578aab44cd374d5524a67b)
(k 0x4851398c0d1749415592c0cb95eee60eecd7588e9ba7757d7b89cfc21b5b819f327075374e992adea58b2c0d3115a3dc767e16b81ab44732c3aae43755a531ee4f43))
(b 167
(k 0x15e4db54a92f612156cdd434c6964d84dced2549ca924e060de9319ca521c7718c7b99a14b913320973090b2a1b0356a6e99886435374c44ded24aa6677498a3a4f034d972a70a999a8e9da262972149d1360d6b4ed314366e176774346529699a4eb7a764ddd4495aa89a1a8ed468673)
(b 132
(k 0x44ce94ec3ad5286ccd4b081c666286aca3463a929369d8f34349c49606c3a76898e6b7a4e7587b32caca4d1721c771ce662071949d334754b564d5a1a1429eada59d6898498eea91ce669389b24d372b52710d748ee73a1a9ca195a5b90e5c83dd0c5327d0321c7310ccb5ecb91a844686a911cb93a487689364dd3b4cc7340ceb2e48ba2a92a328e996399724dd0cef3f)
(b 146
(k 0x39b447908556926399e2539bc9b056cfd3d4de26a58f1436669dba49ba667393aa905399adc3a9465a9924e9aa1bcb72a54e2d53345c9d454d14ed1da88791cc6327c871eccb10cb726e7f43)
(k 0x819cc4f68aa4e92dc7b26c54a7e4d9d649a125397207781a6c2e5a281992a91aa93a3a8c1271340ccb748e65c889a06ada969bb449d2ed524d8cf5b827ea368aa4cb24c9b29c345d2549ce871d0aaa9c7922c9d4247339d9e4a90a287054654b4dd554744fe62aaa965ae6e93a1a26f551cd1da19bc45d4e86a8692a3a84916b76a89d9cc11273509bc8b4247913f90a62a8a129baa452e3a57ba5a2ad))))))
(b 136
(b 157
(k 0xa8a6e93083193345463a8c99a8da7694a56415154667a24cb91ccc992a2442992c513db98d547446d4acd8cabe2231d2e4cd64cc425d2b5a90a4ae3222695a4caf286a30d11d2994a19b194351525d1d2bd5a658436ea8aa4a42ccd0326e81a2625d251ce2b6352c92a2a868738ed448aa06a3c6d2743)
(b 187
(k 0xc540c3e519549426594c50d526aa767317350d525796a0ef1114d2eb908a9ce9e8cb113552e0dac539d3d5491150888a8cdd285211e59a93)
(k 0x11d38d0d41409f29506c7151432bd5a49a667b91650a428481fab4b5334a14b88b50c93454a109fb7449ad763a1c0d2154c940ad9fa4e977a8de54839d5b3f1254b9528195e509c69ed8e8662a1b1111d416f2aaa868c9254852b465ee86849a3b434652781892ae5634ed4546412f635ccf4a115f99c3612f9)))
(b 157
(k 0x4ea4ccf8a8a733e3a5aaed0d04fccf0564881c348195e4ec164228b43465c6277194dc237193ca66219c60f25d594a34f5268293b438ab3406342a8c7322c2164284a2a71ab6321ee8ea1a9b25d255a9094351d4943de8a82a1a92a2aa58a79bd4495a8a92a2a9bc64465c607953bde3a94a4a2c6a88d49d8ad0d26d5)
(k 0x12554a12e70ce9097212575c15154855220af91e5214db342071d3c51b5d95e5a822d5e4cd2690c6c39899c6d274dd214994349d2156bc48ca4e46d21594788f29bc751949be5aaf743482857ab545474bf1274de0a8cbe5aa8aa2212b553e4d52ecaf4f50d2c67ac559ae3))))
(b 131
(b 136
(k 0x67d0cbb103285ef1b3ed0d38ce70a9739eb11082a8e9a90a1ad92d447e0a23b1b7a99e7d90343c97759cefd143829fa11b51a4dea529f6719ce1530320c971dca12d44bb8d76cd21ab1a467597246606a19330bac0e8675c151b4ac81aed26e9)
(b 132
(k 0xee42a8c9129c9d082d0e0616b498491553a4c40e0a75a4e789057ab6429d2a93a327396a223035d8a13d4a744e2ae312e9197289a1a266e78b8831dc7b1cdea09d54d0cb91212ecc639a5e0627f23214e33d50339d1b528e33c4eb04bbc4790f48599a0639d94d942429e6681c351b2064b8f11ccd9998e78d9dc789b21d66f53a868dc8d26fd)
(k 0x286f7374bf236789d674916cf19e46c25e0641a36cf26cbf7ea127b9c6e729c9504294315049a7636749e2f739dba7187a9ed037eaecb5)))
(b 159
(b 107
(k 0x121040e0ae7445214250d67a2a79899c143893a04add656730774ba750982c0c53a124bc3d9ac92bc19ac9908e253a1a78b642554613a42a9425d470367976053dec733bd251144d0d4ec82a828ea6229e82a5e429dc0d9afd04fdfaa3a09f68e886b24fd47642a1839a6765179436ea928bab368684c0cc58283f6eacd554973157639d0943cf9384e94642254a8195a8ebf59ed1)
(k 0x19a5cb64296f9849b2d13a4bb14615afd474e73250d679e228caf6c856bf4d91b27ea5c44d2b8198a9dba5a28b))
(b 167
(b 99
(b 175
(k 0x19ac9364d51eaaf284739e6869e4b50d9a1aa2539ee57c3c286753a5aa2550d2ecb506751a1e3cb35934506ca46a32fca72ec7349c612d5e610547cee91b259a545196a85fa32cd354af86c845f88e9d521465aa6497650d192e4c966b8c9da3e92a4e399b2098c3e868fa4a8ddac51d43d0d2d3b3b8a1cc52130f3b8684c6977f4ec82a8292e1d1f49e46fd)
(b 187
(k 0xd5959d29299c57324a50936c992958ab4519aa98ee52c3cf52566494a5a923354d9499eb2133e23298a7a5cc8d497aa3efd)
(k 0x20ad9544f53f43754aa9c3d09007eb5b7d14465ab2138c7995a865284ae1277365233f64e2878f54d3b879cc54d2948e1e74a129da4e7a8a3c3d1f56d3b276f549e436310553a3a74a569392b47485416127a95e12b93d14f33d4a497e8ea0a525c26ac85b2127a9a8695b35052569094a9d9ead5718a518736646a4bd5fb4b)))
(b 107
(b 136
(k 0xd718c43325432960eec95466684a320c982c7ca18dcacfd23e95843656632ed2547d929e86152c63414d9a1c0c0c6cd1d4ba3ca424a899c7d0f485ae93)
(b 172
(k 0x1929d29cd910a53a3e89b34af1318d9333d6968fa8e9ba76772428fa6ea1a266bc3452d3b90a1aa3a3aa19135cd0343cc7d0c67a3290d1d3b98835d473350d514ee3f7b)
(k 0x2ee3242b5ca140cf5424af3741ea95214a1798fa86a3a1037aa1f054359ad9090b651f46d0d51a4a19f2535d1b1d5ce4a93343c9d1c5c20f73cb9d210797bbcc08c533b8e23c8f69d38d7626684a8a39adebda9705274bb44d1b06798a1a20aa73bc3ce32625b92a8ea4a06751c152518cee10523c0e1a70c859ac9)))
(k 0x19a6b8cd35e564f94a9d95e7894e322e35443bba4f712138caf6a99a68c0d5a4b0fd6b8a5668ee6489e4a9560f590a5c389ae936895e1a239cac8494a499eb3343c3a656689ea30e4f2dc7715d8f294737ed2d5a7b)))
(b 119
(k 0xa9344e350d333c41eb3f3c59a4d91668bf409b52cfc9713c734ed9a54916e915250ce944da23894e4d847e0aaaa868ca9673aa438e866c8f22b7094fd4374a6d9a6bc0c1ec8b5198a1e72b11d7b89b22c9379a8cf16c93a5a8bc9e7053a5131faf11e428cce529e6279ce1b4e77e9f678a6d9a1468ebd474c14a9334e708b5190654b5da31b)
(b 107
(k 0x649b23194e0f723c149b2fc7492e539baa1b3dfa30a1aa320a12542b24973d4a350d9e3a95662b9c3a60a192e93cc9d445156e9c67eaecaf1fa2430d47d4b2628fbf50f38de68c825ceafd11da6a32849fa4aa2a92b24857391f1351b53d554ad3f2dca5912aa96e8f98caac953b14582a3a8a9c7437ab3467a3290a2649976508baa3a9092ab1ba51b2eccd648fd4f47d2ece738d1333e86d1)
(k 0x1c6bf344cd414c52222149733dfa1a30574a2cb70cd50dfa10afd5b8f2499423f5433740c263a1b35d29b))))))),
(b 130
(b 119
(b 99
(k 0x3b519414dd3dce70c73a92a5191a669ce8b0f510da26e9466692e234a31d4811ddf323031a5d465093a4a99a0897ab6c9d14499639ce1d4571ddf2bd0f96d93a68829db6f3344e73a8d1469ee3b4f73e4a73454616ced2349739cdd3dd2b4b)
(b 92
(k 0x1da45a968da9ccd38d2d12a6d9fa12b4b76a37050b727912598be06b1a52a33d2d0513c8b76844aa436e96909acb37cb44f30594c4be2a46b18d1216e6b16c3b18c8b4b49766a1a59b9c5ba363591e519666c813e86a962d3f22ca1c6db6ef)
(b 106
(k 0x31c991f2799b276942753bc3e4ee5b9121faed0897ebe43d3bcead139c3b4ea344a16e93273a541b28b3e519344ef2d92e0d6890d23a92e459127720552a3)
(k 0x7eb74ef28cf73cce704c9bacd7a9ee7e9b6799c446da67c96650848bf48939cd128d25364c62a4286f554b34d1284d3364b346ce3051ba414dd11679a659a7c9223e5a27b9de20471335053cd3a739da0eaed07692e2f9d4791a476448ee0751a5baeda1aa40e24b2f8ef1b1053a9ba7b9de738448d23cb7505769ad2ac7))))
(b 115
(b 104
(k 0x1e481234468b20aeef538f24089e2ea0c5f17a7c88d779e62f9ee17cf53dcef3ccd36b94e89041b5c9b338f231902778673bd1a9511a03b6999c8353a4267846c6631bb48d36dae4097a799de7d)
(k 0x24aff36d0a79a642b94e0c6a1224833bca91e532d129691a0a6b9ce71a1e77a2a428a20fd67a9cdd3bdda13d769f2a10923e4ef278622c9028094e896892e8d0df34ca96e9b6738224a547d31699521b8a5924a971bb4f53bcdb39d1a3e88d08969831bd51a2b9422fb44794141551a1a8be6eb9d3295))
(b 117
(k 0x9506b485f24a845c149537d8e798c60ea8b3e54e9f05d485de828e2739e66693aa9102538889cea92843d27d2a7eb3c548948b51b36ce38285f14cf538cdf236c39be0a74fa5be5a2798289be9f2546322ca773a4622c20e5f145a227aa5de8d091a9c857c9de459e62f4a925505035a154e4d95146e0af938d9a12542a36cf4148b29d211d49b09b42a0acd739ee99)
(k 0x215f2418f24ba649f042b34791f5364b88c92e82bb4f935dbea32849302658ef5344ef3a9ce6d9da6794e0894c98c7133ca74287799ac739c8db3cf34e889484a733d463fd110e4db41471334df29d2aa9))))
(b 136
(b 119
(b 106
(b 92
(k 0x373492a769ac931fc65294085ce519c6409b689)
(b 72
(k 0x2fa0a458fe4d9a4349f2699fa809f624d122f9b6751126c9b65b8f536df2549d2811fa7a9b669a641da5d699b67e85d7aa964f9dedd)
(b 96
(k 0x13b639463496c330eea90f5174f92d8661aceb549d2fd0ee638ea7496e548d63d14b518d22f2718d2f93edaa6e93279)
(k 0x49b1cd926c8b17ce908b3b936790d6b72a43d50271ab26e9de80a24388db18d673eceb074d3164792a486116b705b9ae362d9b23e55277294791a8932f9193f4d91e4a936c3cc04e33bcf534c31d266d8fb7e8add35a64f4f31b449d43a8ee4583bc6da63f866749364085f1dc6b3bce926cf21d46b19c4f54852cd67504d4d9b6811645d1e4236573bcb654a256ea3))))
(k 0x12734cea71464890e3388f244a349b2861f9b68c9ea4692aa59266987ab1d4b414db26cfd8da644091a6ca32236b705ba44d659a347f22ca9254d20776bb4ca94c88dadc5f1fc7708d9dcd659b5cf20cb6ca348b254a93bd21023338c62facc28721236b20f2469adae7dc6d122042d82dd65b27aa24fb3349901647e1d8874d1d4e9338ee3f9e536a3))
(b 115
(b 104
(k 0x1ac8906ba7a030b272534ff2351240b7cd31e44d840c2cfd1c54e69a324a82da6c5f3cb54858e220c9b214d23f9a667a320667115c693fc0fc573ed190ccb24da34d33c8ff3648348ca934c39e428c9f69c9de3fa35125303c8fcd2499b685a4254812afd1f95c35e3669418f91fa7ba55a699)
(k 0x37d1924ca942c76b4c38da64096e32869b8cdd54841be4d32b43e4be6e8ae2e9e4d90851a4be6e995321a6f53b4e73e44d2dc651ea77a251aa7018e86759cdaa299ba14fa1b3cdd29d01548aa0dd67d0c893e4e33d502659de0be31a148135cad374ef2241a5ee7e9ea779d62a87cd24ae6e9b5320ad5bb8c89374f53bca53f4eb1ea759da679c68f877835125694c2a81fd3df24a9de6ba651aa1))
(b 117
(b 104
(k 0x6b469f70533c8111b469367da326f99e59242489213ed3926e36465b26921677a36338be6f94b4d9aa0531b524fb679e446d9e10b0ceb29b33c7727dbe909de46a2429711859b64f9ea0ea4d2a50b14b42df275d3c34a222a8f29514f7c93f1b3bdaaa7)
(k 0x38c811d442cae0e6d50eb67c6c953b5264e8ea19e69444d35488db3c768e6a922433c92df26c04f77d0d52e322d1aa10f938c8b678355d65b204149ac8d05d204634499a218d22f8d68b4f9362046b38cd31a44305b3bc4d4f8d2889a67510a888be69b5552a7))
(k 0x8b284459a68d2541fa16458c620d2a4290e9927c4e952439023488db2c1a4ea113434051f22cdb63aa49b04593a6d2144d54b3cd75093e112df3e4e946c90b34cf26c3e5366c9e42559e34aa546bd))))
(b 132
(b 121
(k 0x2eae4cf05571a04415fa71a4275214829d23748927c931e58e4d875aa59e71a74165fa6c9f61372133cf2a308dd452607596a0ac77aa325083ab1d056c8651c4cf13c27e5a6e8b90b5193751b82a444d9e4d938dfa4a87eba4cf0634f9e66e8aec73650a9907ebe4e93cd361fa63936993545536ccf28e36126e93d596112fd3cc650fd88a4cdd2841acfa8536d52a7)
(k 0x11a53b3c8587e318f90fcee6d92e0ee858092a4fa64216ff6a829e8515c9d56a651b39c95016a7daa11a6b0850ae164d95c954c9e6a7638eb6c84294ef927c2668a09b7fa649f2350a2a93a49b9dc6b732c0ef2d4892a0897aa2cdd39d194e850d2a4da96cb0997ab9dc6414a32049922ce33adb2b9))
(b 134
(b 121
(k 0x1360a73b54ed28476942408f2809f6db38c466226a9b695085739fa0dd2247725686a920438dfe6e926a176a7450dce769528c890a64974e4fb1e41e5d254a9dfaa3)
(k 0x7c92ad5234e311a5092aed08d93ed5085739b691916e9539da0a5a15f276a9dc6b710f1e5ce0fa5b9aa51bf4e746d015394210a53b548d719d62343e8564fa44c3d4f38d1b46942a71b40fa796b9ce87a8c112a96595a509a68290d6ea75dab3))
(b 115
(k 0x7e8f2e93dce303d2a85f20ca97e8b671a2216e5f374f250a14499c6509d21f28347cb91746324dfa6ea223f4dd54a54085209e5f28d8a1c84db34d1974877ccdb25483525471134b91e47d154d73adfaa3)
(b 121
(k 0xda439ba199066d92e3ec793a54f2543aa5d7212afd1e49751a6c2a2f53dd273e4dd3ed8e3d5fa6d9471b1ee1731f4c51b7e9266e85cc550521495564a3444dd7a882bd5b6a9)
(b 117
(k 0x43a5d5546f74f5053bd1512385a365c91654ba410b23a792a2545d2044aa3616d16755c9de25c5b1b4db4fb1ca59722ea0a1b485549024f9dee3)
(k 0x429acef21d0b4451536cd32540f5167c8f2719d250889454a30fa509122f9d4db3a5521123b9d4d928ce94d871be44dba47d28cdb20a4d8aa2e87aaa54b4eceb3ab1e9e3acd938c2aaeb3e4f5454e7638d93f479285c67536ca33a636286f93f531152e925c9b0ea2f916549424b8a1a3275a3efd152a10d2793bb1d2ab9))))))))⟩⟩,
⟨⟨(b 211
(b 99
(b 177
(k 0xc92bca32e535364ab5348195acd37448d9e8ea2244546578f6698a3a5ab34c896b3ce14d5566e851c74e112ec31fcef37572d1)
(k 0x9cc655b2426abd42f54abfb160d577cd4fd51d291c26d9fb31068ae4d53f68f25b398626a571ac36da28cc0ca1294c30db579fa6e9aa0a1ab95c972064ca326768ace9f230db334fd38662344a53bc1a2a1324cdb3a64e3050b3cabb3abe4a8cc3c172e16895e6a99e948e130ccf2ad1115e709a25e99a3ba6454da28294e7bb54385a24789e3f8eeb9b384cb4468a9ad52adeb27))
(b 75
(b 124
(k 0xf14c4db374186ad4695616ec32a49f374a7110dd5492655c0c0ab61a25a266b8c23586a515524e6a468897a992266a35b9e2ef0a3c6523ada0692a4e4d5311ee70c9d03a7831904ef29d037a846a14931951d3c454b6cfd3be6ed5)
(b 136
(b 117
(k 0x49d729d38cd533c484a614a06214f56aa9266836235275ca8ca69de968368182146f376a90720572a7)
(k 0x96cdd272b4a73bc93ae5031354760e264ef2e50392a529e847642b93bcab38e6e2c4a3264d50192c5aa71932ab3343ae324a5359ba0e70ae6f289096bbccf235565194e5696613ac740cf5524a72b4c32cc8d4c89928ca71b49d0fd559942658ecd02faad128d5cd54524ad4c952538dd11d5253251cdc9d35d72db))
(k 0x15ad90cf599624ebb41f55677972589aee104eadcdd08d9b9bab96495a6cb6c414f729d353f66e2332125410ab7539623292a77cddc67a9b66e85ba342a69acdcfa3bd0aab384db2e4cf2549d63b5407ea652b055c9c6619560db1ba64ab53825a5ccdd3255b1dba8786db3c7a90a719b69937495384a33b55acd)))
(b 115
(b 111
(k 0xaf82bb4d928cab304319c63e932d13747095e698d37889a93a9e4b92725c571ed6ed508d5794220a46b45326e93a609aadb)
(k 0x3248d364dd38446b047797a6e94e878bd29cf73766208d49b8d271ba53bf66ed5077aae0a539520a79bd9d3215c9746871cdd0749cef40d6ed1046b759208d8eb24d53754e6089e91a992bcf568b6c4b4fd649da609ba23a9eaaa992ace11721927f779463894e2f97a8933c1b95e46adda2eb))
(b 107
(b 63
(k 0x2321a30f28ccd2bcc121d9d07284db63c2bdae18c4792e87a347d35da2c31dc18da26b9926d99a6e8b13261e2cf0f3743459e6acdcff334d75ea4c3557a6ea0ef506dd1eb6232d13769e182dd3460e375eb03)
(k 0x1371a28797a609ba5b868c44ef9b91a9341cc32bc6e9aa83bd4db2e488a6e579727f986999b61a2719aab11aa78b04c3067389123eaf4db2dd2620b29374d541dea33525544f516f19474318ce5b95edb2f6075b))
(b 111
(k 0x355652b8dd1d5ece30d19399a6abd4e10c18797aa5)
(b 159
(k 0xb12e43bd62968fa5b8476cf275cb44ed304a516749c7f6899e8794aaf)
(k 0x3bc3726ebd18e6497a60c3c6a9495799a719de7f049d56e12c5aa354d1335320c13faacbd2ddde83828e3ad1374e12f4d73bd075ca4c355de83a4ef5060ccdaa679c2669b6a5071265aa888fa519ea71aca8e99e1271d1fce13c4f533d626d8326226a9c6689820502c1b5b9655ed771a2cf384f5578570372f476931fd075c899384cf36d4b5b)))))))
(b 219
(b 99
(k 0x1ab194b4c941d5f28e638d52b4af1c2b9234a32aeaeaf986b78fd354e136caf232cf7488525a8eb250512d625454ca3a15756b1cd167b6cab81c8c3354754ca55e986688a1559b64a4a33ece12355328eb3b1e50aa6cf294ab57c3cf5)
(b 83
(k 0x765e9053556533cdb74a0eb3adf231113558e769827ea5a6d95e718fe52ade17afd334b936dd2c7cdcf5057b3481829c66a9b26099e09e64ae4c16e87f4dca9304b70fe7aabc13f0e4dcfe4b9eab933da215e839fd6f56967334d5294ff1a2669aaf5304e15eccc3f5625e992579b62bcd52f4ab384c1b3868a4cc138ca12a4c91657e99e649c2b136c649b667abf1e182d733cdd36d4b0f)
(b 181
(k 0xb663d4c6b26631eb135bf40a711b3b24a10d155b0c12a86b4562414ed384a3344955e98618e539e2d514d8293)
(k 0x13f19485293dcd125abd4f50735c579fe7aa32608b7444ff689ee24dba18ea72049534457a32689ee632e567af84d4ff4998c8cd9d5f1ba6abd4d15e85cb44d53d4af36daf333a426b115eade3452d54c932f4612326e9726db54af17a3587eaf505345266184f19db7119986ad4cb974831cd65b0fcbd1aa9aa22649b6932beaf37))))
(b 115
(b 235
(k 0x96bbc1ae32b3868c75ea75882c841bc64a53dcdd5242669eb78ff2d5688eb45073c4609ab1977cccff3a4415674647641a0e7585cbada209957b4482b54ab374c133d5b2710d6785268f2133d0568982788265a2869832136c68b3e0e354db475053f50d0e1809b64166260a1b57b3c8c6ea0e3bd075251968982789b66a8ef525312949ea62939b6649ba991579894a831476a9deabc66cf0f)
(b 243
(b 191
(k 0x57ccf36ceb4953152505090b44fd415d7470d1909aa355e26d96f4ccd5829493a4e3679df370db3459e9a9fa938f77886c9a2b7dc4e95250382d3c819353f4c938443592539ba8293a9a9aa19f377e9823f06ad44db3f4971d97a931ba9bb4e663450d3f4db3243bd926acc5391a3493061e36c47692d1304fd1b280a6ed540e4f67)
(b 201
(k 0x68c9ce938cef099689aa699b6414db4351d1270fda26aa0a83b38c7571357b9fa679b6605116e9b2778266435733cef688dd3dcbd3bc5652949d35abb450763046b25a2769268e9aa608d1444ed2bcb993a1a13b054f4dd20ad54351d698d1535772b4bd375470d1414b7b394e6e91256d65fa474af52433da311355b733)
(k 0x1ee82a422ce9b2b5054f5a27ec9cef046a64e33dda26e9aa1a3275255702da264a98d3e0a1ead1304d53c4a75e824dd683b44c94c4d53c40b727c85a2f577ccc9aa7a4c5674f53526d4941d25a383be530d09abbda26e9aa529c7251a30734ea614767adeeb125225a2989b65399e78a1b6734e670f)))
(b 201
(k 0x1563f932d1354dd36c38c99475270d6b91f4ef688abd65b6434d34653d49c35b6daaa711949daa6dbc42cf237e9de2bcef768ad6d80fd075736cef68b3cb7aa611adb354af54d313ac83ab9de878ef19269abc7d264b93c43c6a65badeabb54525325cb6e6705)
(k 0x26e7b25475291e20d568a1eabd4d3d3751140d05b38d158e9e5cc9c4359e8284dd650558d6f21aa2a929887ecc60a78d5e9e1df3158d03053bf662a49b694d5c345c2829fb27306cf233d49e99e3e8c2345de78868c74dd36c4f549b7c14f17a8759b6a73441ac5631c14f10c18cbbc55a4e36ccf416ae77ab69f33))))
(b 99
k0
(b 235
(k 0x232232a7e1c344d6ef819d66b860c1d6787d1c1ada26095e759ba3d42be0a8c9ba5ce1cee06e6ad3c7aae5672bce3af9073061e0c18cb54eb345077782e5a26b324d52bc836bccce9)
(k 0x2f6c67495e5c9de88ade61cdc1aa61cdd26af8485aa29a6a9330ca120cc9a98d70f3d46e8888ee64aa73714758b5cd60db8299e4acdcef2aca73dc36d5ed76189943cd73742f5ba6bb543f54e6d9ba9a8d16bc44495a26a9926ebbd260bd669ab05374db305eb33)))))),
(b 167
(b 193
(b 99
(k 0x3dca7ae6a5b851b12996a42246e1a6c1c52e3a96aca909732b3d4fd0e57b8437095658cab3850b2ea367e811b8b70956673dc471fe97250e534cb97b9573d)
(b 144
(k 0x2972b4653d2544f60af718cad4a4234cf4395aa58d6828b9d2d3d414ff37)
(b 126
(k 0x2522e8fac9125678ab1760a26f238ea220826b46a140e2434e8da1b52a05a711f4f220c631c4a733cba93)
(k 0x1d749296a4a9e3d8719bc75053d470a0aa6a9633c8d9b9ef2505cbac794185eaacf6319262acdd43cf414eb54b5ba17ae58e8f6a68c6949c223a5d2ace11ea9bbf59e14edd1ec6d52c9746d541952e3d89bc754d0fae14a6421ba55c94f53f52d9787bc74eb4b5297287bcbd2b4dcab4b5298291b3acf72d52f2e48d4a67a89))))
(b 83
(k 0x9b88c0da9b9df6711ede3ad2e728c615f0d3dc9e1d64f3f80fc478b4acf55eccc53e669da8e95a7a7ba5e0a4b6e5f6f9b8e51c57b1b12f5cef6b3a6e077c359f47524a4a0b332e73d0a4b3ee7370dbb9a1b2fc5838cdc7f9dc3c26f0f1188ed253775a560e15ebf51d276aa2bc8d1fcbd448793d43eb258a06d8e9e4fd4a52d3ddb74b)
(b 73
(b 213
(k 0x9bae485a5e959b69babc435054be4685837a1e6e72b242bc9b278f79192697a6f1b0ef97a5a1366324d6560d2f91953030a9329123187610c7324db6758d61c32b41d1d3dd3b4bd0b4f5291ba8195e36c6d374b)
(b 243
(k 0x48c90a96b6c1cf546d4908dbbebe9da0e0cfb9c3e8e0e73b2434757d0f3152936d49a5c9443dd6a3abe81a773d0958e8b516564942a8a6cc536e4a7ea927aa365350757e1b2f0415924f0eeae1456e9c28e95f82d5d7a91836e0ab51b6afcf51d254d5a5cac324e2142af67a0a46ade6d854dbcc92f43b10dab9ee5ea0e5e0dd3f6af0d076db2e4fe12a49b6cc52269737)
(b 223
(k 0x5ed554b7ac6d0f4a5234bc237557a9b6a3c949da4651e5a5b65e9294d3851d4b4eba5c1c48e0e879d68da7a97c349e9fa6498ab68419fcdf5b61a09311dcdb737)
(k 0x4bd5728e0f55eabe9b314db436af2b3bd3728e978b55cd5f959739bc6c4998a958760edb631850aacdd484f51ad0b4f42e6569eae71b4a5374b13d44a1e8d98a9b99541d3786a9643d7352d376d850af4c95cd0352c286970742d1b4d88706d5592a9b26edb314e33b))))
(b 203
(b 53
(k 0x10eaf554c952c633746b1b49ba42958d6439ca2f56f1fd2992a7a8908d64a4a9eb144deaeb1a06359234dcad1aede87a96db2329292a469fa94a7a11b1952d032f6369b053d64e558d2191aaa36abe8d9de9ba1e2469b33c876481cf169b21d7a374952846b05c57eae87e2c254a11aeae41cdcff0d)
(k 0xd34a537324bd279c223a0c57157419ac2b30dab892358da9ba1e43592708b53257a870b918d122e4c958d3734ca1868e27f1a62b95220686a96ad37a1e6497a0af57086abeae7aa36b993d3743c67af50615b033246342d214dc64c3c72af50e057a5d3c2b43e3685e2b4df570da83a1b0f21e81a161075f43d736493c3854264af5361429b2d5370c9af90a50c350b3d4fe17))
(b 213
(k 0xad8193c9313635891c360631856a469ba1d5f5732420b2399a1695af6b183185c6ba5a1a9714b568d610e91abcf7374a142d2b24699a5686a5b034dc9e0ca3c95c6b09e959128da6e730e591a369ba1c52e5608d568e650c0e469bb7875a246b18d0d0a92f8ca708de1b4f293065235928695a1c4ad2255e8711b81a5a2964995a7a85a529bab8648ecad17cf71579198c48dc23c9d646d2d2e3f)
(k 0x11d4f666f543d47524c536d4b4a5234bc9b12fb385ecbd47b99be12fb3dccdf1fceb8784bd6abd0b5236cf0f46d3725077d1e1e96abe818a3bbd5f97841a8adf4be468dc3415ce227846cca6f97a7129d0e2ce654356f3dd0610a83284a397a891c4abb6cff37))))))
(b 159
(b 193
(k 0x56bf4e10cf534fb1bd0b7e9c3574a51d07db95fa9099e70a5c556b2709baafa9aa3a527da471b121396aa949f707097665ca2aacf9194e5591a5ca52df)
(b 83
(k 0x10587a172548c4fe1687b849fa469990b87a3a3fbf4a594272c1c396926798a29ac92847114257b3d1d77a0b1b)
(b 213
(k 0x5ebf52b3645090f1b0e543c1c2348b6491d4ad2639b7c2b55e6fa3a7085ea4cdd51e36839bc20b578da0655c931ac6785aa44cd0b679c26ea56a3a3a7ba0e949f61127ec8d1b3160a97)
(k 0xabc2cef2a50337d372ae4b906548e625dcb1b21620a9ec6dba94a6e83846bbd073d4978e98614b77c1cfd3d50313d7792e94a1e9bc6c262fd9f887cc63692c2ec65348c1c30baaa1a989ba2af0b9588ebf50b374b914e9ba965ea4ca113f8eabea3b963623a94a4250c3c51dde7e8fd9fabf234acf540ca59265390a7a91a508a3bf4f572c6f16070c3d92ef474fd3ec3851baa8fd98c2ec667))))
(b 165
(b 187
(k 0x46c2cb524d032e41ca97aa972fb4ac28c9d39eaa95a8a39cc352e7a46c4447e22699164392e3d85ca0c9325ccf2ac891ec8daa82628d41d8d334bd2752c9b61d342d67a2e45caf54b7e91a81b7428526419926b9de9d9ee938e6234a124c838185ebf45f22c971e5731d)
(k 0x2b499ae65ea9624f0756aac92bdcdd47499c2d2b05091aad1b5566e895c14dd7ba3b031633f65e4fe166ca3e839722b4d920ca1234b941e562850728cdd4744bdba9ea228eb4e06cb))
(b 161
(k 0x95518ba8693a1c46536b7ca92666f9238ea4ab691b868faa140c97996112e140c19d72af2f4938d9bab50954695e869426e9c20cf86c8d3d28d4d2e42e8da5088da251b1d4448fa3a16397c8e1add6fb24889b287a46b1a06a99ee578aacdd3143dc21931f1638fa4d3355d3f48d034de370b)
(b 166
(b 155
(k 0x24e81a476111d81a66939f6b1a465ac942c6d3476072f42c4f51d4fd556f955b9a921bf1d4c50da7a8e12f50b752751e3f1b)
(k 0x12f25e41a6682897c75594152791b7d531ec1aa86d8e5e65c1c127636fa0f1b0dd414a12bd472a50764897cf50549507375b68c892a9a86a3b2f35da620b1b475253750734ca6a7a8ea9eb8a8f2f93c0c98a6e6c9314149b708a6cc51f5653741636535054acb5163879a699a073d3765f0b))
(k 0x246df4ec1071b49e22555c26495b0b24e8ea161bf232e425e4629972af29292a629eb241434f6ea3aa3af4446f29ea9249c9e36e50d7859c68196a8292534d0b0db2d4fd51e4a73a4e26299d5d3b49e1b1b0dd6d9a65aa171f15e819a61a6ad93c1dcafb))))))⟩,
⟨(b 98
(b 130
(b 167
(k 0x1526fdd53b26cb0a2266b027b868c44f7b19e6468318f2e7464d73bcf7baa146fa029708566a164d9a2ba906a71a291a1e7794e5eacc53d5229f4b42cf2079428dd0f13cbd3d49b9d9672d04edfb554b5ea4057936c9ba7a92ad8fd486631b)
(k 0x43dbea9234b31e4b746c9b031a5d664196e9d88520c7313e7708280b74db548dd35ca71dd23344e78d936f508590852d8ea903bb1ca63c8766dc6cb326dba7ea1e6bbcc46d423c92e5b9fa1dc9f25c7951c95284dd6fbdc50cd1444db41d5210b46ca6dd6396eef))
(b 136
(b 187
(k 0x1ce7e92650875bf4e717988ab2f5284f7329375505f85cc47b9ea4999a7394211a852a49f3f4f524ca12fd0c3f6627a9723d4e73ecb9a19dc1f65d2f9badb)
(b 161
(k 0x13b73be5073a42a4be46b6ca1)
(b 96
(k 0x142f9214e73d4690855499a469ea410d29b0df3a4be28479335f27a8a277)
(k 0x50c64f924d0b36cfd04fbdcbe74a227e8359364f27c777ca14195f27e99aa70fd5993e9f9263b9ea14c262fd6f8eccb2a49b1ac27df2289dd0a6d832be4fd3354f83143759f67a8a1214773f49b3d59a7b850dd2cb08539cc67b93edf41c1ddce7baa4db2f81ac9e852347924ca136c2966527e866d8f29197c9b14b54a764d9ddf34f))))
(b 127
(k 0x4fcb4970eedd13cd725427d9a829de0c6cd4a921027c97438aa4231bad3136ce926c776ea146ea5a4889e4ebdc48cd51adf24f9e63c9ae888278842a4ee9f19d9a2873142ceb2a49b36dbaa7)
(k 0x1aedf42d23484f328492b74b903cadcdd42926549421069f1cc55244793dd231a46bbcc46eb6abacea1a224f9be9d9e6f97eaf4ef0a1b74918aa164e8a1af42034359b7511429b68c82cf3b8ca0a4aa5abd7e850dba7919d11134691dd1936c3e6465499a65bf54ee9))))
(b 146
(b 130
(k 0x2e99a739deb921c9f23412731a590e46898c6c4293a3a8fa274751f636534f8ee4db1c24e8650c931ddda4d9eedf20e988823c92a3b9724e843c6c7503ccc5558d9be13e27c6c7718d0fa1a2292a1413ef3a1a62b389f7aa1e55d1b3d56777a34a6a9)
(b 127
(k 0x1c57aa92e4772349311b50bdc42d265c93646bbc14f435490b284a749972939b646d84a19726d87e319e63a9ee46853d442f9de76d0cdb499d74b047a6cd53dc8d50898b7cef49c329be8d8df3bd0cdb499741a49d2c552768a1a4cd549d193c97204396c8298b554ee707776a1675a4e6d890d553102f6f896778ee236f306954896eb29d0cdb429ee0549f50a41d0c9336d4e9f)
(b 157
(k 0x65538f33140418ece6094e3b99e4dc2d0714f5556729a621e537191de59a0267972db037d266955cc62797a3b97221c5090a46849b3cf2532e47d29c14d264289e3b8ea5c9c4e7659df43)
(k 0x15259c6c3c8e250b7c2e54246850e3653548936fbb4cd41ca703dd9685255be66875c851a4e94e4f9114c47736c9d1438783be23433dd1936d251893a3b9c552c111a3c96676849b35d66a9ee7797208592d150b4453136d07465521ee3cd0d19284fb042aa49348686aabadbed1))))
(b 92
(b 130
(k 0x8db458e9f35c0fda794cc78ca5a4a9314ed1b36dae8787337d1f0be8d95267a3e9494cb336da24dbe46ba1e96a0a37c9b4aa3633c2d2446937c4f8d26797c296b74a45a8d945a2ed3cc37e3e0529f18d6e4a94a4d8a1a726fb3d010852fa1e4b99a80a7c0d37d68c6ca6e70639a45143c354f8c66ba2210aa913d6e20eed6d946ef)
(b 82
(k 0x1b66ba32d93f52331ce73a50f1b6cb2545b94a678528f9b636936286e7525194052d35d0f48ca1a1665bbcf5298a4bf4f50ed4dc64fb3bc3b5de8ca227db6d72d1)
(k 0x27c3453e77a5250873038b44fb299be9f28d224a8e4cf085ca5a20f95bb44cb509b21194fb6414e32d12dcdb254cf389ce4902753e716c9822849112d7d9dacf3d4ef39da25907cc64889dad71b4a32528c8daef6c99e738329de14a7c6d06d679b23881628a221438d90a7aa7cbe5325a88922b96892a69)))
(b 104
(b 130
(k 0x4bbf5071e4833d4f33bccd05b245b22e8b23499a4d90e3bc774192a35cbd3dc953cbe417a792992aa9131888d28ca0a7f8f21d47d1e5eedf)
(k 0xb2972c413679866fd4b9e46905e9c5fa7b8f748c7d444db3cc693c972b30836b97a8c8d2ed0b31f5fa549de769721ce8ca3ed546d0f3bccd32dd2a7071548aa349de488b2c104f894917e87bbf4ef275f60b97b93efd42cef588ef5f4f71de889ff193c88db5ced2f4e93ac30632ef348f70b93baae7916cdb1b6858ee3485ccc5df332026d8d275c8427dee8f82e69e6bcc543405197cbf54ed9))
(b 74
(b 107
(k 0x215fa6d94ebd254e71056f9ce7694ec931cef3045ea32749d646511325de76b6488a166d99210ab721c8317c651ddbe1dd720eaa12749f23c233117c8a236a14a6d1)
(b 119
(k 0x11b26daa74966a7274c91054ecd64d86b31c651e47726e3636966d13b453a36769ae7d9367488dc146d2cdded9)
(k 0x1a28dbe4bd0df46da25e9b214e8331cd9286b20f2bd1017ca327ab44d9136a788b54a58f25096e67923354ef2f4a71de36284b73e4cf5986335c9539cc732477364f33b5be930c946df21ea35a16758b60db456e7688db548ca4268be4ed3bc9d6c87516cd506c9d2544b29c7d1b288c2d8e05f489b285bacc910a64a5a87be4f313a79bb5be9f)))
(b 80
(b 119
(k 0x488f21dd1b26d23236d71f6db5399ac7119779623f4fb444f925d4ed90f258858a4c798d9b67a9524d89316c431e4a926d4e66b440ee91255f223711778a24d92e799ee73b24cb)
(k 0x42cdf46c8716253a326b9826c92a5ec4547162539927d92a202a1485153f52d364c10d177b24689aa4b8faa788aa4f30856894e60b2c1b3114a41b2936f98e59cb731cb64b8ee6dbed223f4d9304a9588b246cb702fbf5aaa925c2dc776a9b6c705b778fad95391b16ccd23685b1c68aa49721e829fa73b7d929f))
(b 134
(k 0x1238dbe4e9284236d12f5f27499673a33110d17c82ddced13b4c988a4c06a796890a8c99276842af4165423cb4414d0ac97faa42dd227693a4a8fa9f)
(k 0x3f4c12c4c90df2a4cb4e92a53a4e6d942304c929c79275e65d059a9dfe4890a0ff24a84689226cac485123599a253c95889de791591e442198a1be622a749858b44e71ce7a9d6a754818cf295244d91424b8f254879284e92ea9d721befd2547eac4db3d4854640eec72d96e4192e1ea7d1c45d1dd526da9d3ed5)))))))),
(b 111
(b 136
(b 155
(k 0xc652ad48d2ac5461a8e96ad51e4a30db4d54b3f5315152760917110fd98a425664a82a5243632163acc95314a519a1c0c222a33788b468f2c5)
(b 175
(k 0x4644a5973d22d2b3b4e74944996a5487ea1c4c4c5fa869566e92b42d334f4a95be2228cb71cc8b50e3aa70a74fd160b6b71bca71cd964a5254c56f54c1453d96ada9695a1616eb524c6f21ca12a48d20a8e9aa46a9eb321)
(k 0x2327b89a4253b54386428ca0ac52a4c78f654890a3490b547d1c57329c234b6c595be444d212d886458ab3848d629194848d29daa27f130d6b1a66a72b698d2d1988c2c46a22828d6538facb)))
(b 112
(k 0x116a308b629527c9361161b10e1653b4ccd38c1530f10c1b0ac4148e53a2da64dc0ce511a247034d9c24092e3d90325e1624e21a1cfd3dd374ac9bc84a372843a04a1224a738516d5)
(b 124
(k 0x42e1e8cb54cb23252a06718e38e881b6dfb4b09d4cce33f50f6a99a6d8dd3f61610346b75531314a3142d93a8792e8cb552585a2254a8a4fd9671bc481a22848a58e644d4381b74275bac5504a5a29ee4e5374449732c50e4b03295fa355c6e5)
(k 0x8596c8b2fcd3133484bf6e87ea1a8cafdb7032942832b2d9b64697e65b14e305b7194acd0d63797e43a6621e872dce64d89b1bc6b2941b24c632d84695481ab2a9a2672a1c9320516d5))))
(b 107
(b 175
(b 181
(k 0xa0a9d5342cfd51c5aa6695b24d9304af4ec4356a1babb2c5a2358866c8bb60912578a5c74e721ab5224af305920adcc5a29592ebb28caf4349d3046793d4950d64ad4279b1192c62239d82949b264a1a8295e25767495192b30d5a9844751994a6692894bb65616a6386839dba82a3abb2be629512b76a1a9e9fabf)
(b 131
(k 0x4745368dcc9d53d0d464d929c8ca7e92a1a44b7c9988ed8d47464896897ea79b260bac2ed1953da26ea1a6c93a5f9ac47576970b72d50d689625f9b2739824bcac9b)
(b 146
(k 0x8ecad154352136c131a5c749d5d892c751912145c356ac93f4494ee6daaa90a56a59627ea1a1cb0d4856a8cb44454e544cc62ecee0dba2c44fda5a1ac1)
(k 0x51ca736cbb11d6491d484fd4f54e27ea3b253352d6a434b5474b72c5170516e4ac53d2b4c63a16f454ce4acf435925595ee730492a568c882ac66244844976959464f102c12546b19c466569fa6682b0e2dadcc6232bb3b4a72ac4ad765111a5a9626d16e58956890262996e31982a33b89ebb4b128c2334f8e9daaaad51615598c452b485050ee5b91295c643b9625a8d66d9124a8c94ad675bc7696d1))))
(b 147
(k 0x8adec43da273cad47135989fa82860cdd3d4acb78ed2c1ce969588ed2cce4b907634fd3b105459760435ab44c139d054185a90cd125c8b31d4c67ac6539764b8d65290f19cc13f4e759c97294568293f58d0f1a2739772b3989fb450f39caf4dd0545bac14586a32c95a82d5930f8294e8a9fa28ab528abba96c122dba3f48ca028e8a63f5254d5124fd3786ad53110d9ba1ea5a32c11ba988434baeda313)
(b 154
(k 0x13588a328284e512868cab53063ad104450d4766644cac6b68b2c415921cab3c651d404272898ea0aa2a7b1305a9de6a73a8a678b559d4b8ea432b689faf9)
(b 182
(k 0x60c75254550d3f4a712e588824184ce3add4e54b5da6a8cb44af4140c9a2b6d05435ba769fa6c94e579ce08372b04b133cc929cab058ce73746dcaa5814c8f21cdc774eece1de56bb68be43c5828294e699b273bac1a2bb4994e9f92e35830aecbf30666cb)
(k 0x6eb042973764be50b3ac5a8689cc6775936a5a170f0b5ad9ca8b073cadd63597613f2c516eb3e46b2eda26c98234537374f90ed0f52cec4156a21ea53f4d934dd69da3653a567b9ce859caaf)))))
(b 131
(k 0x136b73347e844b7ce310d4192644916975aa768887b2aca32256250851a4c23aa33d92e318ab28d26df20a6791a31b8c1271951956a199e45c0d6ed10f15185ab94f1445562d424dbe88a56728e581aac634b942c11be398d60571fb34c541842e06ed458632065f81b40d6a33b34dd3b4c522ca34d8475bb032ec7528ce32ac195c64583f6b3354f539485be40ad526a7)
(b 147
(b 95
(b 116
(k 0x4e525515fadd092bf51d275baf12343f58240a328691220ab1204bb2ea525b8554b66523c8955b452126c908c6a293a9b84bc74e34e49d05190c024dd164608eaa2672098201254872349718c7890e4d8f14149b2092a5b878512dc651c48d3c516c9091a43594f5fa156d1594dd86a0227b0f8282096c130dc811cc8b2ae6aa7)
(k 0xd11926892a4090f538c65b92ebb22c9d10528c871d4a7689766092a4091a73ac4608bb21da27394eab))
(b 99
(k 0xa751adcdd234bf10f4394645a027e99a7391aaf1ca29f2352e064194e14f50d9303438878fca3a269fa8687a969d96340c4f22c734fe46c92b94329d0325d2317ba1a1ea5a7e919394852914b0992a9fa9f1d81b24c6b5)
(k 0xab06310da27b9ce33a6e39833da33f919ec9d29c21da24e94e3da2c0833d90ed12048d58882a8ccf20d5e6097644ceb03f5cadd608cf2eda2829ce8321d5606381b24395a287a46818c6831bd6a970246cf3db456257886438d65d867a1ce65384c5d6d108182abc7539cdd234a7459234dc27072d0d3b2d70f138260866f9187673048ebec92190e118e641a2d6aa5)))
(b 155
(k 0x354b6a330497294bb2bc0776ab052e6294eab06a95d4e4b9a24e94ab50a32fd4e3e5031cc0c69eb8d9ac92756a1055ab555e9b1a26094e719aa26ec12c4b5335032dc5a9aaa732476182b52dcc6930875194e4155e8c9925b86e906a7126d1404c95a98a6d97e8b)
(b 159
(k 0xbb444a72d42ecb5958c623ab12d6965bc0c1bac15596a53b54414a76793a126d103dbf4c95294ecf365625f8106aa44a943754ac92dcf108e9954a4496ea73156a21a4bbb5013550f4ac1ed4a4a96a8194e62a0295b3cd92fd5e8b)
(k 0x1263b364b701fafce649a9ca3103399262d94a19ae32949321a8ea52b29da82891a1ecf92c0d92b50c68d8f739ace5285ab3cd539c8d2fe060bf67b14f728ce70c9279a62075b31ad486af)))))))⟩⟩⟩,
⟨⟨⟨(b 91
(b 175
(b 112
(k 0xc93dd532b39c9b394eb20a6f9d672a8c799d620a73b24e36fa227ec3c34e0a10d64c154b4f51333d525f9b64d9aeed0d743a164091a6d83aa9da65a952ad)
(b 124
(k 0xe25f90646ad40a246912df5a9b2a52844fadc146469bdfa0e5449bd7e49ab43193147d4b5550f18dba519253ad0f464f536cfd89851b2c929ea79a967e902dd344e3469ce24a73a1add2b5113f5caa9)
(b 130
(k 0x1e6829a28693a46aa4df39cc520a44827e9f6fb9cf38e80a19eb3c8d689eea92fcf326ddab71ba0f369a1add3dd194f4e74150f0949c4d189a0a4696e144651059e72c95524d93f5153d4e51d20a6e81064a512ea8d254a98eb9dbeb5)
(k 0x34cb73b4b12fc7eab421d4e07951a4c83284ad1ca6ea0a67aa56246955234eb24a44a72225fa4694ea92b43b489549fa719ea569ee65b4c3f5129c962949ba71871225eedf5a875ad4d51b432d3a538a129cfd75c74a911a29d1b3f60a92a528886b284a967bb4234d3539265496aad5bb443b63a79a0a1528d0a77e87eaa60a6b91a2a5e6a35889b086cadda79a9cd52351335d7ed9))))
(b 181
(k 0x1e2d53b43b4bf3cd13315b25a8a93dd82cb32411167aa5921e6af444e1314bf6c9fa6abac24dfa5a8932fc043ad9ee9b3c51323646548145c2f139c8d4980b6a5146a29342c2713f3b89ea2aa46375ad5922d43c5c205773a6d6a5f99e468a2c1626086d16569faa5d6c9364d53f48357832642a93dd4b2bce138c24ccb2256a94a226a9ba5fbc4d739d82df)
(b 193
(k 0x284a75bb44bf30415e9fa9b9402d602f764a6cd1918c92d4a3344a738cb749b7c5b9fa76833d42539dab768bac08372bf4e324cb7609da75885a34e52d5a2ad)
(k 0x1d54e7998a1e6a524d2b3d4f758b64b511333d623b4f75ab443c5525ab04182a54196a689923982bad429546af2c4d1304b711d6c9a2719ba80cfe460d93a9a270ac4c50c97b94e68ad526df095ccd5e12641bdcdd2a5828990539cdd36d1364847d52b1044a4dbeb5234a1315a2e5))))
(b 175
(b 73
(b 107
(b 130
(b 181
(k 0x1764dde511494f9176738adbe5255a97f3109dbe6426e9cf0d0a3688475cedd494cd445767987557876d2d254f4f344d055a8375368690d7f43)
(k 0x143053e4cd464e724aa1ad46e8a637536509626d90539cf91cecd5b838a1a4a8bcdd14c3756a9b36c8e9da66adf0e630b57c9e6669da1d5ce15ea3242f953e0a0a64f184950c2bb12b79a3a86afdba7711d3dcf968876adcaf4460a8c99a3e5ce3e4ed39d0b5a97e798f34744e49ea19a6bb36c2871d4549ebf445bb4b))
(k 0x12171a9d19414cb3dc8e876946a782a320ed5fa9c86abe1e2fca36599ad939cdd11a5194e33ca765853a74cf2aca1a58a33193d434e721c63067a96865392631a271d589ca37521234286dd67a263191a82bb4f70a1bf546928c6e55a93d3ac51464e539ccd444e312950a727ea229291f4952b85a62ed11349488a3a92d0d2b768b5275ee66b7576d1))
(b 99
(k 0x3e56a3aa9ca32eced42ca137436cb77c8336426790d495ba82be4a2a4a7b91d0518eb753d415ce5199adf5ab2433cc52fd0f39df2729ee031ad4f364be4e52364228d421c76f50cdf08782b24e505ab25f2d73aa16af)
(k 0x28da2cb0d13956a1be5a962d1659927c956a521c374c9274e32acd95d80638ea22a3689ce79b7ced1be889fa7188ea8c896c91acb588fd19610d53be48732ce36f91ad121e9ca4a7b8c64699ac93b56a93)))
(b 124
(b 107
(k 0x8eb2cd139ca18c68c91a5a9cef9232409c6649e65fa8273b34559c63ca42898c63897ead0274ee7118e42a18771c44f18e2612179a22f546437c9e3bb248da2a739ee68d0d761bf1f3acad44c8a9fa73a1a8ed0dcadd2628ca1a7e8ee0f73cdbabb38d13a197f0f)
(k 0x3f4b56e92652b94cb0d743d4a5d8dd558c6409aa6591a5f9425bb7caf07546a823182da84af0d73a90e31a4ef933656235962fc17f25b5a2698a9efd36d7f24e929aea7be4374bf92a6294a3b437296ead))
(b 112
(k 0x9f64c148d2acf32fccf39414343b5656ad3b40437cb24fd43ced5a882886c91aee33f4793b50f33d3e9b095c860a769ce6695a50d634a4bf4861ea9)
(b 136
(b 116
(k 0x34e767eab4a53351b2dc9316e49b2c4f50f2752621ef7528f958ca717ccd1ee729fa7cb74e34fb7c3b94e7e95a66a1e282ed3f4e5424f743ec65953d38d054a4ea2249f32d4b2b50f38cf73964207aed224fd1050d09e3bb25baa9)
(k 0xcb43c7e8876fa3a6c91a66a7c19f0f375bea51257ca7271a227e888a528e89f6329dda8c9ce0eb1166888ce4e34a5198782872976a749c9ee8d9ca75c747d335baa909f6f95a142772b4635487cc74eb1438e926c3b2c29dda669c6739f2296f93370ea91b833d1d334a750d3ecb18c8720a5693d414cf52dda66aa67eb7))
(b 130
(k 0x34cbf27ca10e726d3e53adc2421f2349d38c632dce54d84dc75194140dda8b9e3a82a74415f2e333451df291a97216fad479a0a4fa327b9ce2428c9ee79be4cd39ced053219be46a663b829a7c774eb757609edd079c354b6ea0a92c853307993dba82a1a92a74b1a4266b8d6aa9)
(k 0x334bb354ad19e8e952bf2ac5f1d4414fd6f9525f85f6691ab50bf3b51d53a426aa0a5087bb7d1d3ac222f97e8a24699a8eaa5766bb64dd))))))
(b 147
(k 0x8e95255b641d5ee4099e5587cca4dd4ace34653144ceb5494ed126c4d5ce26a932a4dd40454a44a1a964990e4793eb3be4485521c4895291e4fbdda24d9e2b52fc3c53e549ee1facf39d294d5c65f9c2af0f12ad4a579ae489764692a8e93a508409babb1c48d1baf111d44576469e34345ce15497ec1)
(k 0x1c6d116a1c29f33cb52955e9b1ecc124c1e2a5609354f51950d312866b24ca5718b390c21af39ab64f73f4cf3055ea90c16a95a11253abccd2d4cf374fd34552eb1a28884ad6aa701ad9b4327aa4ad719d6cb)))),
(b 172
(b 131
(b 132
(k 0x40dcb43126f152c42a86539c629de2908d427e7e98936a1a3e24249916f1a5c8d1b26e1753150ca772a964fa3e75b7c3f926529f64d84726c7b2848b25c9f72b44594a378a227d9c625d2d085a0ccd3725e9bc6dcb0d)
(k 0x41c3d0120a6e97e14254a141ddca78a5d1b6794e5aa8c950f61e30547ccf878ee7a9ca25ccf1ed1b8ea02bb04bc161e9f8ee86841b748b1ecd97a9361ba9f26c8b1ec24c32b7a428ea5dcad1))
(b 159
(b 147
(k 0x7db44a33949f2e427ed1399529708b25c732a44fd46b968c7472a96f90ac93e8318d3f25ca96899245c3d01043418a63987e17341475211415491767448b53ee1a1528920c8b4844595241cde62cd)
(k 0x14968a8cb12acf30d18d850b45031cc894045392e7c91250b3526246975ad5ae529629b225195a8090687a760b968c753b27cf3444e525d0143e368b04d5392a3e4bb10d889caa3679374fd3b5944b5ca81d3c40d3fa0c359a2069fa5a8dc14f9069b39131d11d9f84f46d3fa3a5a7cb95a2a9))
(b 187
(b 155
(b 209
(k 0x25c772bca652ae4671bc3b1ec50ce633839d25a23761a302532e5033baa44ee1a0ae5d254792bc7b6f82bb75212847b68a6c0f29b40da2a796267a1a53cd143475485aa93)
(b 167
(k 0x179ac9dd3b26d272c50d03cde6829886ede531a4a1a9da8b5f126448ace055f4453b86a929896337)
(k 0xf286d04f35651128d3b37c54a9e788a63d9164d853e829d9127322c9b6f85497c931ec9b688a8bed3b5c44069e15e739bd061acd151415499fa76b7a5e283994b4cd5ccf1a78399725f19a930f2a90cf3c9ee6f1d1526694e4d8ee679924e9625454525d6a0f28b26c1760a932a54607755aa4df1747b12e9322c3ca6da2dd)))
(k 0x28cf351c1bafb3d87320c7b21ca5475e645a06df049d3d9a5f9625593a5796a4a9a212acd2d47726cb12bdeaa3ae42961a3b87b47c9315f47d6f4edea7752d4723ed14dd0d548a38ef9f3d43d5464a89e2bb44a54d962f9))
(b 180
(k 0x8b38c5661eafaf693a6688a2edf4ec4b6d63995a295529b848ce69bd9d7b6fbe50312d5050156890b547325c90c0e8e29d23484d15d55107353aeb3717e88a82aca429bcb59a4854540c1e57281a66970ad93a66a719a68a4f2d6e9f2e5)
(b 110
(k 0xd12e41de0668aa4e33c44dd52509f2498653c4792d4b106554a4a9eaa2d16eb944ce6e8787b1cdf25ca021ccb5073b7b449d214f347cf129dbadf)
(k 0x54ae4df04dcb59abca3a57b94d90734da1e6c9521b2a90a73aa6cb94b696f913681837ab49724c9b1ccf909b6692edd72a7641853a0c7327d1f2bc3747393be5be870595274b2e5529d91623ecd3ecf129cdd0e6f91678794e8ba1c998893e4e6549165ca55be14e931cd3f3e40dd54b3ccd37e664f95e569f2458a52a4ad2bcf9399e429c9354972569f245859d5293a7ecd1dcf92b50139a55cb37))))))
(b 136
(b 167
(k 0x9b96ac6e32c6969b24dc9ceb4340734f9fdbe0932e8870d4d810e1a8cd4c566c63c9564a9ba9354c3c7282ec44c51ec65224545cb0d49a3e4f81de0a88aa32b10d88b951f159829ba888444ef3772a4d524ad271caa1214b53243cbd41759a0673c87521375465a9429315c1de5cd1e56285ca7aa3a5a93d371b)
(b 165
(k 0x9775a2ce522295942395112e47b27d9a6e906cb19a7da2a759ca6e84bc463b1b)
(b 170
(k 0x494eb49c2bdc66f9528eaa27736402ed0ec71540d9a88865d0db287854b2d475b55f3ac292a366a22e58da4c23a838da1e1728322c9b57872a3ae33ac225164d9964194a49c6d9ab5)
(k 0x37cc949d150a8c3d520c9ba9cc1cd6a64c3d5f465be8a85ca1adf40cc512d39592a9206938dc14d925a3aca1b2c7b8797215c285d65ca948b0a9649372b1ec19ca1659d655a4e3646ceb052b34a126d0f1be86cb19650a361470d42888c351b64aa606ef))))
(b 154
(k 0x142bf08322de63d9365495a7a97eaf33c9d0df4baed1d324cb10f434f3474f13e5beb50f182a0654926419b22b45164e43a6ca92ad0f7cb543e66e4d942459be57857936f922d252b51543952394ad50c7b3d483050ddf45819f6a937c5966e87a4a8eaea37ca926e8a1634dd15373965af94a89bae46925eb524cc91befb2b4a943d0140c2a542ef4b4f18694545527464b52ed2512d88a2af53c596cd)
(b 142
(k 0x1de36f93c443df27dc35153acf51157d9266482852adf32e0a284fb445d622de220b2723b2104da560a8ec3df24b50548deacd08740e0a24e9b43cad2aca93d5f2d50f256a1e8d82be1ab91274a8a2c8e1e868a31dd0d43e36f94d9d61d63ca8cad2bc87254b1458cd284f53acab21e66a363cb24af5487cc84a340c7905050f214355e3ca4a8aa0a4048704aabcfe55aa6f9a2c9dbef3)
(k 0x45ad4a924d25152f32ec7b26c31886ad4254868da5a82b34bb4d82b31b8693e6eb34758f2f3548f6f90ce7aa525da36458f2439265a9366f9ca22d0d2ec1171b5194e39851ccf0d4c4e54850f27552cd7588d9d672b3409f0d668f24eaa5e703)))))⟩,
⟨(b 161
(b 187
(b 167
(k 0xb7c85455249d51d1d78b55114f42bec75d93a5895e64947050b13066a15f5d97e60de6328293a8ea3ee10578f3354b4f14f6d251d5f3ee8a828bb3ed05304b94ea3adb)
(k 0xa570c24f340c9993b0512181b6c275c26a9f65fa0e81881afcab1edb7392ec7da9a889c26a86acd4fb36d113d428b357da069ea42f3386c68287f15c5d97a5ca4d21105a19b703a3a8c2e47f509926d8d514e7d8b23baecbd3052624b4345451e42db416071d033a663cb6d075597e70879abc41542bb28c117073f902278ce55b6d72c3))
(b 175
(k 0xc12bc609e657a2cbb4142ee327aa6ccb1317997682a4a9ca02a92025191d9292a9695e262baa4aa32bc9b31de623aa982d0cb3a02a382257256b2c9ba1847596b9839061771d5bc8928d52db)
(k 0x4041ab4b7c9b679c848b415091354751123576609e6089b7aa4b92b5c29282ae9656b84852552584a0a0e185aacbf4741ed56c1404f30932363a5f956bb8ab1c4d507789052953530d7b24c2e5926dc1c2b92661c2c51d8ef58a8d528d4730cad1194d67261a8ec12f61333)))
(b 167
(b 121
(b 172
(k 0x5db7d3b2a44c5475dd4a5d946b79529393b2ac9926cbf49d357aa6e25d77264222bb29a76a926d1db3d2c11238b55114b4bb499774ed1f28296a6b5f7a8d54d5052ed4b1b)
(k 0x14552cc741435428de65dacedf219ea3d927270a33cc7943485306d26a97696879bd4a524c29de626ef126daa8e9e68a26af5415374ed1f2e58f1b011fa0bcd1d4cd159a2fd8209da65ea42a2249bcd1d2e4c1519764d4432eca95eca51465d92a54a4dab21))
(b 193
(k 0x34aec672749931caf30c6f851af3455752d4f5aa91a6a5799a6d9e623e6aad2433f57b31c355fb0b0a9ac53735499218bb4991a55972df82a9c28d67a08fd52d194b5052bd36bd8fd41616ad)
(k 0x13b23290b5537444b94142a68e9b83d4f6ad2a549264d74ee96bdac65cbf51f0f55897655a0a5393685870bd57b36d5b2d1725d99a6d867254fd52c9d204c72e40cf1fa98fe5c9dc19d4a6192a4e98e3bcde0a14661aecc11125ca622befd8fb851d43434e8a909ea4eabc2ae229d9828f932639720cf1f3f4f55bc19ebf3761b6daf1b)))
(b 164
(b 131
(b 175
(k 0x4c546b10b96692a113251633147d2129d1d51d04bf36c56892ac4a72fd466d96929d9a80822db651afcb18ed2d05)
(k 0x2848ebf4a5254db3d52d14e458a1ac54937ca730cb90db80a22bf90a5a1e255b04cd2f4b9172a7078a3f635195a98870cc51f8eac41a52a5191a3090a45afdfb3f03fac4bd5197e274bf809827a94a5a4bd3ec7121ca929d9a96853af4444feb11419f94eb91832d8e91f22d2d184a561c6c3856255982968793f49d334a7304bf2f63e0a380ac4bf6f851aac93225012757327))
(b 121
(k 0xa34da5c8b3ac01363a9b51943415ca5aa3a031b20c3f572819825f81fab93ba8d4e4a9e2969aea92b417253bf59a559821dc474c653bf49b5192a5fb7c2557e414a72149520a4d95a418ca4aa659a58956c7)
(k 0x14531c8b05fbf4d5455276394b3f53534caf49c57b6e5aad2a4df46d3709392a58d149d3f5be5c9866380dba8c6d0366a641131b66a8c9d29c15f2859ab98dabcb14584cb550356c1423ae149d03049c9c856fa8d620519de4edf52ca95795a60986d7)))
(b 162
(b 176
(k 0x1ecc346ca332d1f37c99972a29aa0a358956df30cdb2edfa4e98e56d1d2d022d734b37d6f32d3f7e84dd46b9356371d25a6a976569165789922cc72f4a92045e89ba4d1f45a8f1b49d72cd)
(k 0x3f53930ccd4742ed8f23182519b657a5aad1154c9764d485334ad2a4b96a9b61fadf0fb5ca3b1911737dfa7dd052351af41418e94e5cac4db3ec99235fa264ab455354b4194994988dc6546b92b59a4ccfd2351d22cdf116a34b582cb))
(b 165
(k 0x7740dfa8c8bb6baa49b4ed630d58a94e6b9b67da4670ce423e7f9b69a8f6bd4655255b342ac12d3270882aacdb334f74b3ed8e578d39d817e5d2665b154251941404cb865ac78a95e88a0b3f0559ab15304cd36d0596cce16ad30c4d5114151f589566195a0fd51ac4ad7091a96819d1b61aad0329db65e94728c444fd9fab5072a455b0d8211954b04fb4141c6227d9fa41a3653af59acb)
(k 0x1393f5232bc60a4645a6296a1a13b4b58e45bf5237095e13196cfd2785ab4bb3341c44fd522b92e29dbe49bf48b51a5a8687ea1a99225353ec3f68253a8d9a3f576bd)))))),
(b 160
(b 134
(k 0xf973a7a5490e8546ce933551169579badb1665188b35d5e5599a4a9bad30b7738b7469a68895e82b2452d8353d1b688acd2ce33247546d717395e9d815ead87d642b54e5891a57c46d20fa57a9ce3324bba082ccfaa72bd2707551b260afd)
(b 176
(k 0xb9324af34c1a6d15ca96b5a2c3f5b25054d5ad4b699d26eacc18cfd3a68629da64bb2c58aa2a195e6890d2bcab6999a17947d0f99a9c871c569525fa22c6334481214712ecaf39ccd14d339a287a3592a9)
(k 0x7ed554b0756b854c3ccb52c46d56d146ca42cea928c754eda239d768d99601ab4543539766daa6964d846acc7521d3b52daf111b615f693054b6b99a5dbcc1a2b9204f3539924d97614f592eccd4a56926caf558364fa9e976a7524c12bc29e9a6b982c951d0459a964d8f2468bb74819311a591ac108d64a36538fa3caecb1549a6dd)))
(b 124
(b 141
(k 0x28d5eb316c18d668da5cdd0a1bcdba7ea1e146fd3743f6830f7b9c6df21e7ea362da76f9)
(b 120
(k 0x43dbeab444fb3cc8d0a755b34c91a42ad417ea1e7b9ce79be40eedf539f664a8c3e51a668ea7d90e41a161f3433d4db3dcf3345215488ab9cf73cdbedd)
(k 0xf98cafc2a62a7cb74589e61e6f937dba7e98c7ea462b61e458e9689961657cc654b6e9f679a343e4b66e9266499a689b61fad1334af4444b8b66896e57916ad858e92fd9611173a827d9e671b34d11d421f6773a42799a26db755239d0d3ccf71ef2138c7baaaa5a82fd0e7519bad1152c1a16a086eaa4c239d0b5fc3dbea7)))
(b 136
(b 187
(k 0xcf3ec29deaa5a426b9eea09f667a8c1f6bb73b342edd2dd)
(b 106
(k 0x5bc3505234aa9bad336450555518b796d5a828af42e1efd38c34cb75193b16c8342cb7569baf5334678286a99cc44fb51850e225f2ed0b2bcfb2561e444b7568ad2ad1166b9c3f68eba97243885abc3f13ccb22c6b2e4459725b518ab669b66e885abd5ae9)
(k 0xfd0f75dc3ce94e4ad10574a7a90a96cd3749c9be5da225699a53d21415d2132df28cb7334dd414adbaa1415b119e8d32a4e92bccd8288b42ce9374e7679be0eedf334dd3d4e95dcfc3d4cd829ae5db648291a0befd20c5b50ca9255112bcd3879ea264b133cab5685bc848d2a452e2282bd43f4be908e2f73ec3ee1e9ca9ae75186fbadbab3)))
(b 130
(b 156
(k 0x57a1e59b7c29aa937d323aa7ecd22c8a9bebf4e43e52a1fa8d455763e90a82b3c2a90a5e99a3a92a37c79235055d88aa9d7edd)
(k 0xf7090abdf26ea1e9e9ef053ace31f420b6943d415797e9997a6e9d70d4548795e9c912057d6daecf3dc2a4972357657c150f2f5f210f53bac5e97e88a9a2965edde0a2eaa72f4d74cc9ba0be48b057b7d4d539766b9369097ef742d46fd029e0aa95e97e4696e578a0bf52137451d3343d4b549366fc151b7c9c6cd))
(b 142
(k 0x505faf90bb48dfa79a42bd079bf546cb1aa3e4d52fc177417ca42a3a8cdb7e9c68699b1915936cf3539aa318e2282f95d95e92bdc146fd7c8f72bcf92ade6d7242177212bcf73cc2edeefd4b854aaa4cbf533484e92bd462659a5ac6756c9f35d2353d4352c6acccdb17946576599321533349d62fd7c91705)
(b 154
(k 0x25419f0f7eabcdf214cb35cb13cc1fa75454b721459a354e2aaf939d0f5f81dc8556a2c2155a91a6c3ddf31b0ad6990e6b9ceb357b5433dfaa1a32499ea39c59bf51525c9f24ccb2a4bf8783f4c6348ee3aa3693b9c3ddfa7a88d8cb55f2bb0ea4699e5792a90a322228db9c43e8273a2291bf5195d88cb9cf33ec3cd326abf4d31a67eafd4ecd)
(b 157
(b 172
(k 0x176bd2fd6748417ebd5199a6d9769195ecf1565799a5d92a589970517a334db0fba3a76d517551b3e320cf7cb6cd5919ce5656750cbb17651cbf4cd3b518ca468ea4add4db8786aacccd37d4732cdb2a410fa1dd6d2a7b3e0aa7)
(k 0x10d2cc214d536d7a14359c3c911e57715067c65ce1b682a32d533e42266e736c28e7a6ea42b8aca67a0acd22c8c916569a6a18c4aca18d0e1e999b6d58aa9c1a74336e1e334857399e90845b4e0aaf))
(k 0x37daebb214ab2bc24d3255887a0c5b2dd4e132fd42d5ed51ba1668dbe5aa5897e12eab35c7c91b21cfb539564857ed50d52edf2242f922d46569b6cf1464da0a5da4207e9b485054c8549324953b35fabd))))))))⟩⟩,
⟨⟨(b 110
(b 136
(b 63
(b 92
(k 0x2b826510ec9717c2065b449ba669ea4b93c438ae2f8feef10e2b8fead)
(k 0x711fc7721c21dab014d42b90e3fc5c8b8ee2ba96418fee1076348f241820cba32d9e1e668be568b1a676754c3b2a4ee3f043a84ca388d2739023c83b9c4811e4ba0d287204791fc9b4153a590f99b9ea8f88dc3dce608f50f5aaabe772b47943d1f66bec43ece8f9ce7d9f240ca5cfd3757c25dbe669c2a6d9dd6568cd404f92b5eb2d))
(b 112
(k 0x1014c416a0238994f9284809de7c99a9b0594190e2f8fe3382691aef3d4f727a244e873b7cfb3dceb2761e0ef3cb54e7809fa2e96726df23d4eb40d174059a77)
(b 98
(k 0x1a45919d1f07e2aa6c376ce1d6fd20c9daa9364499a6513b759f2969fa4b90a086651e4411653a3e4570fc2326cba77)
(k 0xeec10ca0aeeb44a3e8d39c9d09b34902438b64294221e5721c7f27d1225a571ed3f10c4f25c386ce9fc3d033282b657418f64b8fe6524ca104f43cae3f9261553e8923e93a1e9b93a3d926771bb7cad083778ef1ec97374ca7a9f25681dc04f9374ad4d84953996bbcad3e40574096c377795a73a34f74489f95d033f4e70971fbd4f91de4195a7c8dceed5))))
(b 140
(b 111
(k 0xb63ba6a928d4f126c9b9ee8aac2779d27888cb049b3c64a55078b04d22d89a3b896a32ef3c49aa5af739ecee105b9d8ee2691285)
(k 0x98b12854152526c7b8fa6e835328462992e202f73750615c973753615ef7104d945512811e23e9068f86f954af2046744857be536a710e1fa2e4092e809c2969ea25b011ecf93a432a4a9bb7459e3e9faa70f7792d25ce1405ce1822aa0a651824ea5ae113174a5a1e602af455ee77))
(b 132
(k 0x7d0658282ba0c8748d05578829345b45d2d3ea9c530f22bc89264ca2a8ba1ceaf38455388165e296934fa49a7c26cfa388b681ab43b62e498e141443954a60a7a9ccb05495323c52d24d173d5030edac9c2e73e815d06a74b4eb40c0af0140e9ae73d55e77)
(k 0x7d11a1327747c9b364594e9ee7e8ca1f26cbbc3bccf98a32ad3c4ed3eb84a7374e709296d67299b21df253b5354b48d3f4d93e9c288892aaa495673ba62dd6fa3e78b0453a0a969f23d9a6af))))
(b 112
(b 98
(k 0x414e11ded5494db3f4f10816a9c3010446cf0f4b5b6828772747b2348911a9b6883b8ec9b1edaaf908d275a2309c22683f622613849d1ec8d6d90f3d47a9f280a1ed34dd236aab43eda2569d2789ea6a8f13acf582a46cd)
(b 92
(k 0x26e02ef3ed033acf51a2829b64dbe426d9e73a0a6dbb41a7312b8c23f82bc3db64dab414e554f42b5ea879ce5b404db6a8f540ceb26ca76999289)
(k 0x2bb45594d4db335112a439414226b63b868913352b51112d4495aa74392ad5082ab42cbb4db3c4cd4f9a22e88307777a0a7895c953db3c4f4fb3847d4b4e74fa0a2744140ce73ada63845d1fc574144defa8daba1dc7b82a75356798204340cee388fe478cad320c404ee329126d8f62ce6db4c775695daa81)))
(b 114
(k 0x8934a22d1254611ec2070568b4cfb37c4e857255c25395a7e8df22c951f49d68b3c4b5de829ee6989d3f4fb3dcf524a7ea7a96be434dd64b5ea8fc75a299)
(b 111
(k 0x8702dbbd124e9220f6893eb049529ccd02b94eed4692a0ef2da7c8b2347b02bb6d023da6d3acf0f660882a1cc1539ea6899a4292a1ea891ec5b1c43e60a22a8136dea9ba9ccf274cd2149b46b543b92a269426c90a7099e4e8f606eb6c961fa0a6113a7b3852327c1e5b6689c23b95d9a99)
(k 0x6e93a81384773eceb234ef0a74b847d6dba3b8f6d512a3d892bbca73f4df384613349519a7cb54c13d51a4493a15d5b1ec77284c933c973352611aef089689ba4a9da6d94e0beef3e4ed46b24d911acd07dcfd12778aec133d3e07b7cb6c7ca4614e8d15c9f2760a126f93eceb6eb34f73bd32b7))))),
(b 181
(b 167
(b 147
(k 0x1515fa0a84a4a7ea5a94a3a54b34e111d385fa4eac470a5a78a12668b2904a517e5199e5717e67d141fd0253a661a21b455448d5249d334a54a452cb60aaf08d82827e83637e99a3f505539ba0a19d4fe9f33d373765abb0955f90e549264091a0a941c34932edba948bf8e9c2c1)
(b 112
(k 0xcf4d5b709334505b6679654b5494d54e609aefd1465f99e4c9de11a3db3c9f30c1edb6992a52a03b8dacaa30b735234a953c3423f7b27c57a998609966844ff4b4a917cc35394a3dbcc56cf6668be21acf4b45f4de3705)
(k 0x4157acd304549825dbcccf36ce10bb51a5a539ba70982619f47e9e69695203f2a43ba9926cd2747b5e9c2236d72553b26d631214da9cdd0f32a63612a7f3d99a1ba434dcb57699041636db5d982ef032a9d1b668b63d8fa4e892b758246a0a429865885b4ec14ecd4ca6c9312a6e9ed76a5)))
(b 159
(k 0x18e8b5ac4355e669ba79c6cbb0996e905334c3579de1faa3334dd234f381aa4334e19485dd04cf374e17f8515fa77a8cdd33ce12ee6a15e7b28c9329ca92f4bb3760adf)
(k 0x57c151d028dfb1d2bd3e8697a2bc9f24c81234a72a4bd09b9fd3ebb82a7660b7c41e067089f09986a6a25b6b2648d8293eaf24ca9474bd2fc51e3696ad646a0ebb304dd6f9b6ef21a8f85d97edd29cafa18bf2641baa9818fa7792617a9b29c7727d32bb2c454822d32111d59a1a93f3d8a205e30a7cf221cbf2fabd8ef3)))
(b 175
(b 161
(k 0xa3aec8b4450736c11d63aedba5195e9da72a3c6c4550d6094608de1c7779d0d154c57617f0121a83b74a30dd94ad7111431e5ba51a8f1b6da0aa9)
(b 164
(k 0x4752d224a325cfd5a48d9b613e5eaa446d3f5c94e5ea2d9b05050d3ea5936c75d89fb349d04f669764e9469b09d8e8ea5d8ee5184f92d331b5c982284652f4bf1125ea1444a8c6d97a9d0e2c12341518dd2cb9265076d8928c65326448636929de86bb54b74d7)
(k 0x2a5fe889b6bd35c444a0972cd304bb28c9b35d195ec743f450dfe949a6cd22d114955305236519768286d97a5390acd2748d28ca2a5a8eaecbf176445163b8c28cb0552dd051e1b114b5294551933cbb5e8df3f51b05ea635b549be8db34bb8284c60a5da5a5fa1a18c8b0713290a518eaa95eb3454a2296a969da0e8db05baeb)))
(b 172
(b 146
(k 0x6dab69d9362be9db6e3611b6d93638b34650651c59a2a8fa4da64bf1366da74a70fa4d952a379a1ab9057d3b27deb1b5c826d72b38fa52b34c12225c8fa6fa8d7af9)
(b 121
(k 0x475056f916a31056694509f98d529d9118d916cd5cbd428d72089a097e4cae4a76693a60a5af333c4fe6a2e45c916a327e45a366fa659a7999eeb04b53252b34a32e6969384c947676f99e1464c99e93282f50f65fa9636f9)
(k 0x11d3e51b2fc46de69fae4c10af9fa168d9be27f1d31ceb2bcc346cdf03aae59a6fbe52a054cfdd646ceb52cf14cd273d572cd45c1428b41475466d98e2e99a609864684d9b6a3474cd5f99e216af22d4b31cf9918eb37d1d2ecc73cc79976cd0af36e366f99a63be4c382a9c2a42c622a79378fa8eb7c6cc17c9bed7)))
(k 0x414117055cb34d328d3b46d0b30c147052f572f137d0111654854973054b5355ea4646a16619c207b45946cd48d5eeb2c4c102bd9f39709825ea02619ba82bbc2763654857ddf455796228c9da8a96a0a4ea4ecd33d7a0bd4159a86a648d274e12c46b94e82abd8ef9))))⟩,
⟨(b 132
(b 131
(b 120
(k 0x4d50a4cbf43f5321114d68696c6d7ef54045f9ea498ea50830526a72866afb02d9d4510c4952fc71428acc7d1b26d4210e711f60e29321c85a1936789754ef3)
(k 0x3ec38942528ea53bccf12240f33ecbaa78a8ca3d5326093a14efb204cf4a879a84993aaf42249b7993a4a8e211d789949549532b922a8d8ea929420caa71841b61a2b8c23fa85e67881b54f152827998295275fa1418dc7c46e2a9aa4a96d0cf17a88dbccad2a4ff236f549d0abf))
(b 121
(k 0x1f2573d4505f22c7437a9828c8c7095528a57abe6967da767b2840ae995ca2c798f94c9f66a97e52a069b1417d97e8ea6a4f8995051979b7c3cd927ea2e819421125d92b4143d262ed2d1d5254ec954644b6226aab27f8f679d2deaa9)
(k 0x285f679a64295366fafcc12349311a5f8f35d95e69aa4132f13cccf59d764e912819823f4df4d4f340cc12fc1e6c9265f2bb24e1e91a7c3f4813cdf2919234c952609150a98cb543cdf29948d764682163a98a7a05742d0c814c66a96be50348d7ea705787842bc4f93d50d3d842a6516142c743c2658e8534d36ad)))
(b 140
(b 167
(b 187
(k 0x5c976a70af9893e5d8ee498a0bcc894c52a78aa70f0b115393a5aa7254ea47d3550852912a7254b91de6f050f1475422ee322969daa7254f51d515ea47ca15bc9529c5bde2bb071b7a6e40abcc123e98d7e6aef)
(k 0xf558c1fe76b1bbd054dc9085be5a49d6ca93bec67ea6e9daf454896aac9528496aecbf7784324d4e15c7f56882bfd670795d95260a4cb78ea9d896aec9554936f54dd7b4b1414f95a15a7f0f33aad753285372715e5d8ae24d7b4ec52a77374b450d7e50926c13d94e286c159c3b8e253abe4fd4d530f))
(k 0x1de5f96cd30bd4495134cfd87a32a946d0126c7a91281a4e698f12fcd352e3a80853a25010897ac7636b908aa128dbbd566b97a4a8a1bbcd7579821528cbd4ef9c83f5ea78a3682a9cc18e89684b6df435d93b57916ef2e4fd2f4bf8089f15d5f51d372f41350e3f8be2d8ee1faa7284ae8b3d42857e3e8da4a91a4c81c49f235799e55a6c3bef60852bde2fd404fb4162e52cab7a9ed5ac7))
(b 124
(k 0xf7253e4bd25455ab41f6ab3da06d743c8e9e279b7c3be4a205633f50f435f6468d90df93a3692aa6779534743de60df8197e88bccf13ec50d25255e6fd3d63acb)
(b 120
(k 0x8d3f47aa0a17b0546d352349f35d3948dfa0df63b5d0346de6973bc7dc052d1fa1faa93ed352848d29d1b2fd1565a5a25acb3ed3d4d4ff099659fe47cafcc5474e42b27165cd5f69dbf5154a5be77c3c2f54e678cf4b4c71676fc9c2bf2d5599f1b829e6f9)
(k 0x5d274f9474750a712e4ea5a5390acb27cad69a46779bebf2f4ab32434df66b88ba1ecf46d3737cc935dfa6c84ca54ad325233bcd779877224d32b4fd3242ba070f404a899214e7f54e4e639fa5497b54ccf3f4c98dbe60aaf))))),
⟨(b 136
(b 134
(k 0x92a9efd0a71e6830148d1b14b80a3e869fe5ea0a918ad94e3653be44fa4e5b9523b822e36dd27e1642834d0d474b51b4049f7e8b690b014950d52c9569bac50e224f97a44a467f889648ee444a931c8315c794052342b9c2150264926348f216e8128c87a78a324c871e4a51528b8d8794a93eed)
(b 106
(b 68
(k 0x5b0fd5cb649d926c72cc0ef1b5c8be59a16b732c3e636719d2659f675a16a5b4c0d6ef5c9fa498ee859a6718d2a9)
(k 0x1e4c6d52149f1164a9aa5ba3e7390a6921c1ad521d20db74893d4f927cca6aa04758f50a1869faddb08ed8f826bb53e568be0eea92dd1b4350b7c82db54aa8f5011e53d1950d08132814a04a93ecd3b09b23c935121eab927c5b953113edce7511205b4f9d4811a56e199d24591b3bc8b4190a0eb459de4d354e734d52172fd34cf5444fb29691be454a1aef1e83d0a4370d4b93f473a821aa227db54f2a3))
(b 127
(k 0x9342c810215ce53436223292a698da459122148922dbaa937c2254b1e8409fa8b4edda279b2102ed34d5207bb751269174359163ba04790eb7b9da779f2739ea279d636b91a6968d27a9261a42d3bdb25083abacef3e50a02b2b9dc812148313c8722c93069459ea4292669a263699)
(b 141
(k 0x51bb5727cb64f51f2a113e7e99240a4e4c90a50b7c969ee809f61fca3405661eaf93dc7727e36d3)
(k 0x3d194fd3d437d12b32847c9ded9111549be6e8ca6c9325081eb75a6851166fa9e28c752650a778df3f5da37cd32dd6617343584a14f42e56e7c9430d526360ed7e9d481494a1075508ca8516e9fa5a768f93b52d6fd3cef10d3a9ded931c147c8ca10a99509ba4f8f25c8992e5013bd051d5b214680d6485255116f81ae42852cd2d2e48596665c05a67f)))))
(b 140
(k 0x29c2f5fa3f50550c7d12654a545507ec3c5a739de8da8d4e4eba4f51ae8d8ea2a325284fd82952514fd2a4554154ee30a7415f275a4a32a5ad9)
(b 104
(k 0x9194ee91494e55173a0aed34c5391b3ddae459ea908c66783dcf2d776a1a77b24f31ee50420389505fa76a86f73bd1b6b8ed22c35eaa4c5ee769d6fd3bd21538624ed51dfb31494cb46ce93be0ad9)
(k 0x584b324ce9494c9272408d2439523264a3fcf21e622cf32c991ae5e82ed14d96396671992514e933cc973925828d70ea86b744993ecf76a7463a4253842a8a96b1cc9494f77397a8284953149a165cb1cfd2049f324498fa3cb3ccb769c695)))),
(b 92
(k 0x204891ad3ed136c7e9461ead135cef254dd9d9426d88ca96533746ebbc958585296cf33b4973a4ef65916ad37c1de89299be1df073d4e33f4e925d9664812f4ba792a93295bab303ad3d3e45a5a38ca7255968d94b37c8b254e32962f916a129da20f5aac848b143299b74b6e843616dd1f6215ba2c94e7199343464f502fa2d9259926688d135b6ddea9)
(b 106
(k 0x3a926d518e1de5b1a56e2dcca6e8fa4b99a9f36c9508d8e24a91285adc8b6aa8c4ba0e74b2c6e8da3e8d24a8ba518db1a4950f53e8d2dd3cca33599224c22dea68995193f41eabbb74623753ea5a3e77324b7045d9dba7db6ceaa9)
(b 141
(k 0x3ab7c112b350a04d51a47b84abcdbe7d9c628497599ea7c9de5ea4c5892e6392a41a7c1be8959820d12b37b9e67a9de7c95aa3)
(b 127
(k 0x112919164aa221173150c7d41c77434a8bbd6293088a252a1b7118588146d0b22c9527677a3685a24db5ba7c215624a84aa7d02102d1348e26d88524431036812749f0935892a691dc4a90a3b9c4db6e942a9)
(k 0x1951b0b12b8ea349ba4493e5186aa84dd224a350c2256e6e9421d6d1375521d6dd6fd3c375d6798dd2a5ea989f2951f26c912509aa6ebbcc609359b74d50ef719ee55473255074c4db6ea1ea59f2a90899ca8ce321)))))⟩⟩⟩⟩⟩

private theorem closedAll : ClosedState 279 (0x60000200000000000000000000000000000000, 0x40000000000000000000000000010842028ca108420000000000000000000000000000) :=
(b 103
(b 183
(b 136
(b 167
worker0.2.1.2.1
(b 160
worker2.2.2.1.2
worker1.1.1.1.1))
(b 160
(b 146
worker1.2.2.2.2
worker0.1.1.2.2)
(b 157
worker1.2.2.1.1
(b 154
worker3.2.2.2.1
(b 142
worker3.2.1.2.1
(b 130
worker3.2.2.1.2
worker0.1.2.1.2))))))
(b 178
(b 179
(b 127
worker3.2.2.1.1
worker1.1.2.1.2)
(b 147
worker1.1.2.2.1
(b 167
(b 187
worker2.2.2.2.1
(b 203
worker1.2.2.1.2
worker3.1.2.1.1))
worker0.1.1.1.1)))
(b 188
(b 175
(b 122
worker2.2.2.1.1
(b 120
worker3.1.2.2.1
(b 124
worker3.2.2.2.2.2
(b 114
worker3.2.2.2.2.1
worker3.1.1.2.2))))
(b 147
worker3.1.1.1.2
(b 167
(b 187
worker1.2.2.2.1
worker0.1.1.1.2)
(b 159
worker2.2.1.2.1
worker0.1.1.2.1))))
(b 175
(b 198
worker3.2.1.2.2
(b 98
worker2.2.2.2.2.2
(b 208
worker0.2.2.2.2.2
(b 218
worker0.2.2.2.2.1
worker2.1.2.1.1))))
(b 147
worker1.1.1.2.1
(b 167
worker1.1.2.2.2
worker2.1.1.2.1))))))
(b 173
(b 98
(b 115
(b 136
worker1.2.1.1.1
(b 130
worker0.2.2.2.1
worker1.1.2.1.1))
(b 121
worker3.1.1.2.1
(b 157
worker0.1.2.2.2
worker2.1.1.1.1)))
(b 88
(b 115
(b 175
worker2.2.1.1.1
(b 147
worker0.2.2.1.2
worker2.1.2.2.1))
(b 121
worker2.1.1.1.2
(b 157
worker3.1.2.2.2
(b 97
worker1.2.1.2.1
worker3.2.1.1.1))))
(b 115
worker0.2.1.1.2
(b 157
worker0.2.2.1.1
worker0.1.2.1.1))))
(b 178
(b 93
(b 127
(b 116
worker0.1.2.2.1
worker2.2.1.2.2)
(b 115
worker3.1.1.1.1
(b 157
worker2.2.2.2.2.1
worker2.1.1.2.2)))
(b 127
(b 132
worker1.2.1.2.2
(b 116
worker0.2.1.2.2
worker1.1.1.2.2))
(b 115
(b 136
worker3.1.2.1.2
worker1.2.1.1.2)
(b 121
worker2.2.1.1.2
worker2.1.2.1.2))))
(b 127
worker1.1.1.1.2
(b 157
worker2.1.2.2.2
(b 121
worker3.2.1.1.2
worker0.2.1.1.1))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3.result
