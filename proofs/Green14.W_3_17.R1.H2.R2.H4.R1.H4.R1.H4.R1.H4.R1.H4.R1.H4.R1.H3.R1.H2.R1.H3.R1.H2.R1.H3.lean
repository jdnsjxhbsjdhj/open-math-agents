import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3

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

private def cellTable : Nat := 0x21703803f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b558ab5429d4ca55228d44a15027d3c9d4e26d32984ba5126924823512864220cfc7d3d9e8f2783b9d8ea74399c8e270379b8d86a349a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e870361a0c0582a14098481c0a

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
private theorem worker0 : ((((ClosedState 279 (0x30000302000000000000000000000000000000, 0x4000000000000000000000000000000c42dda010080082000000000000000000000000) ∧
ClosedState 279 (0x80000020400300000010000000000000000000000000, 0x40000000000000000000000000002104429da03108c000000000000000000000000000)) ∧
(ClosedState 279 (0x30000300000002000000000000000000000000, 0x40000000000000000000000000000004c2dda810880080000000000000000000000000) ∧
ClosedState 279 (0xa1000300000000000000000000000000000000, 0x4000000000000000000000000000000452dda010400410000000000000000000000000))) ∧
((ClosedState 279 (0x30020300080000000000000000000000000000, 0x4000000000000000000000000000000446dde010000000000000000000000000000000) ∧
ClosedState 279 (0x80000020400300000000800000000000000000000000, 0x40000000000000000000000000002104429da031084010040000000000000000000000)) ∧
(ClosedState 279 (0x1000000020400300080004000000000000000000000000, 0x40000000000000000000000000002104429da031004400000000000000000000000000) ∧
ClosedState 279 (0xa1000300000400000000000000000000000000, 0x4000000000000000000000000000000452dda010400000000000000000000000000000)))) ∧
(((ClosedState 279 (0x30000301000080000000000000000000000000, 0x4000000000000000000000000080210442dda030080000000000000000000000000000) ∧
ClosedState 279 (0x80000020400300000000000000000000000000000000, 0x40000000000000000000000000002104429da031084010840000000000000000000000)) ∧
(ClosedState 279 (0x30000300000400080000000000000000000000, 0x4000000000000000000000000000000442dda012080092000000000000000000000000) ∧
ClosedState 279 (0x100000001000020400300080000000000000000000000000000, 0x40000000000000000000004010002504429da031004000000000000000000000000000))) ∧
((ClosedState 279 (0x100000000040020400300080000000000000000000000000000, 0x40000000000000000000004010002104429da031004000000000000000000000000000) ∧
ClosedState 279 (0x31000300080000000000000000000000000000, 0x4000000000000000000000000000000446dfe010040000000000000000000000000000)) ∧
(ClosedState 279 (0x1000000020400300080400040000000000000000000000, 0x40000000000000000000000000002104429da031004000000000000000000000000000) ∧
(ClosedState 279 (0x8000000000020400300080010000000000000000000000000, 0x40000000000000000001004010802104429da031004000000000000000000000000000) ∧
ClosedState 279 (0x30000320000080000000000000000000000000, 0x4000000000000000000000000080210442dda010080000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 160
(b 131
(b 106
(b 162
(k 0x23a8b0f236a3245a6cfd11f225163d9463045463b1950d3d4950e73ae47e946c71214ad3d4a63a04d91773a8c755d4863212af522453d1f8ca2c7131dfaaf)
(k 0x2451b1b43c44a4f222d3d3cd1f48c74305225391efd87ae5273342bca5254a723ca38799a8ba4e5c9f2d7))
(b 122
(k 0x488eea724ca30793bd46b931c1ce7ac7df6939f263ab409179a4f1b1b4f57ea1a818f23f41ea634892a9087925517197d9deaf)
(k 0x474fd32406961a450d5695e64b85173050314e09b87a94ad214a36190f49dae03ca966f0f2154b4fcad29cef5c92124cc729c4654e9b39df6c5)))
(b 159
(b 91
(k 0xfb33426d866695a26b1f435254a5f6e1374609d26b9861c5171857256b6469a5287a4e749ae11ba3a444a61f1735db24d529495f666986232f13ed250928eed29ca331f31c26e069ca4b29525c2a9)
(b 95
(b 187
(k 0x475526095a2eaa65298ad93ec10ac5619622271f34d533151d33d195492ae1)
(k 0x4d447552709f66bb3cd31653751d30e3e6c93b788b16b8e674ce447676b29b28798a698b2abc9522df62cb0f6b9d319))
(b 123
(k 0x255b2f129cad29402dca61eaf6ca066b9f647aa4b9)
(b 119
(k 0x1828b7da94ad29c379c20d3292bd166b8fe539faa9)
(b 111
(k 0x149405214746b8ee618595531f30cd3152e9318e6669e33902c5b2a939e3e4d5f68095e9b99a93bf4549c23f9ae3995e0a52f96239c7caf4591e0c6af35de319)
(k 0x162d95cbf46f2545d11b6c972a49a6a5))))))
(b 151
(b 180
(k 0x8c95afb30cdd3ccd708b3f4a35cb6411f474b5ae1de3e79a0636572639a6b107dc0539464ba679ae6c845ca5394650335ccf52a5e08b58b65faa9)
(k 0x52c85af13464cd45ce930c12770ca4b98bc044a4d78b8aea9642cb4a934cd72e632fb))
(b 163
(k 0x8f8d669a8cdd3ec184dd5c9a6799d267a2c4e5526e88f7d98674adccd31c334b97994a2bccf5898a038c6d52cd639860498db350f294d923e86a327da4e1dd1eb130d6ed7)
(b 123
(k 0x3c440d625b8a95791efb36426d6254b5cb9058b5c573ec8f8dc84e9037926a928ca7709721cc7b475625794a226653c4d73a5b329)
(b 119
(k 0x2a2a320c9304ac348934df63edc293822602af6b83d916af1bc38a8c7f24cd746c9b022ccaa58da3a49b855329)
(k 0x295d3372c4911e2334a92963680a4e22d1f2946308b52b4d2708f2e8e6932a22390649a42af7db841cc9523d8a54a4e4359a136449170d23d62d7)))))))
(b 165
(b 119
(b 187
(b 146
(k 0x35cc12c4a728429ce6409368b0cd3c8fa52916a311b3294e0a7318af1b43c518ca19a5aa5458fe29469175211ec8d8c651a42814daa483)
(k 0x1a6af37c529528b94241962ad0549ba8b2c9065cc3c2be1e7d85ccbd711fc812554654827536a96fb14578a912f34952af1fd9a8793614e52bec57c9c7d53d37050d3d5e54a4e3fc3d8ad7))
(b 132
(k 0x46c8da42669ea50a1e629e7494c445deb390a766936879f70914a509522bca93cd16fd)
(k 0x7ab350b3a4fb19a5494709054bf61e21e54bf4c57d9e669822dfb1b66a72df0a928ce720c738da069c9eae1)))
(b 111
(b 117
(k 0xa529ce449d1b42dc2819f666942e74c483083509461a5220979a5b23fa84d34d8e652c24142a56b9b2fd)
(b 87
(b 163
(k 0x5890a6915258ae49d4ec1ad2258abc3a5b27d8fe47a06a1)
(k 0x14a832a431b84f343ccd0833d5af3911b3a5b270922588b15ca16cf2ca25a7658a2e2a4b148d170915c99b2f1c28ba06a5286e2152cd2e4a12c5033a4509727cbee8319))
(b 67
(b 105
(k 0x2934148446dae81a1a74c24a09413eccda8ab235eca12f66c6d039e9d3190f34a9064e952469d2fd)
(k 0x28d3b35ce9294fb1d29ca827aa329099af926c335c2739fa849ead30a96c9226695a4a90626e8bb654ab9))
(b 197
(k 0x1af1b26c0771b52ab28340c2a5ce7c9227d96257972cf4e439dd25c9be668f608357c6c671fc13a3c7b6bc2433e9a669d25c9060764d86c4bb882bdaf370cd57a929d90258c6d0311eb93a68319)
(k 0x334b92a4a333cf5081bedc274c642e29b8490d5c5418ca1690858946b91fcaf1cdfa19a690a0a0cd3192a4b928c1ce875cbf47751)))))
(b 123
(b 112
(k 0x7da451ea92c503)
(b 105
(k 0x252f5384a09e68b9520f72119426d3b291cdb2879c274b5d03)
(k 0x3ec8d9f24a9ba85879a44a529c8507642a6daead081a2cd77d84a54ed77ca929da16b1087ca53d45dc242a92146858f6e135c2169170a3c3ea2ca57caa4e9)))
(b 151
(b 99
(k 0x1bafb22cd909150952699f29c8a6989363e9072930c22e1624e7cc2d1b94a729d9a642d2144d1b61b84e9)
(k 0xd78d952fb525390a16b972d940ca4982859429c845e9250ca53958b841c32935cc59685495a45ca53d30ce950846dc2a569a6c36636859f66291b5ca064e9427499a6991683))
(k 0x2e44a5728b4ecd3252117295ca5a6996261cc5210c346542385572bcc51c2d34853b949d2f5)))))
(b 120
(b 131
(b 106
(b 162
(k 0x87b3c6911d538ee8b119538a94795a468a0c6d3692c7ca311945a82909523bbe426d12408ee33885c3d2545a8446826e8238a52d72a467449fa2324b4850b3f516af)
(k 0x2869b0f10f5798a758d270877424af40cfd3e4eb46e3ea90ee26d2d4747b879fa859f2f109b8f81ee72a10a18f9e285bd61e909ce759fa62a4e579f2d7))
(b 102
(b 105
(k 0x1eae134a427ea1c3cdae8d26d29)
(b 98
(k 0xfd3d4532040ff4d22a6c7715ca722c7a9fa2525b22cf5819ce8704f629ec8d)
(k 0x4dc34eb15c870cc8d39c3cd0f3ed1e459a426d024a50e5194a539123d8628669b15cee468708f5819fe7ea3cd245c7c14d1a4c6f54a51e7391d4591af9)))
(b 118
(k 0x8f049df68147886a6c5b4850f3d4f91a4e761ab4e91dc4da5a48a7634a32859ce39d42a7)
(k 0x81304891a4468d2af232578ee33902568c11fc9b234e761c0cf303c61a9b5694e819027995e067a3e3e579424d9cead235f6e1))))
(b 123
(k 0xe1040b851efb42caf3c4a322c9d294a730487a1621e7ca2c9b0eeaf7d9ba1654da248b1a50913a7ac3cfd42daeb11e68f9ba8188d91e94c3cf911b4a55a8ca1e57a661ea4dab63f0370aa4e9)
(b 151
(k 0x35d5af33846b9063e5464d95225ea320ce122d42fb34c3ec8b709468590703)
(k 0x2a4fb12758a3e23eb17d9e6d7011f87c6562a12a5ae699e65783c61e54ce4789f6a690254ab2428c669c650330c496ca237031bd5d8fa422da7669ca5c2f5))))
(b 105
(b 180
(b 159
(b 146
(k 0x10da3aa28ea66a94642a30d6a9718cbec37926678a6a6c938ca82f1)
(b 157
k0
(b 134
(k 0x3a5271747d4126c0c2b7549165095a5047b48c2c1bcad24d2b295528c9d25c91729)
(k 0x122f334d292851926ce904ac3c897d869669e60638eac4692349307ea1c937dab5521f28ebcd0f10f8e9fa49aca8cbed22d5))))
(b 163
(b 106
(k 0x3b896d51cca310f28d1f6b95279a068b1bec70ee5086a3390e194d63e98eb7)
(k 0x1a63293b54b70696a91af340c116fb4a48d31daaa9152d30896a821daec722e524896e498a909179952b724cb1a9e798712a6be949be9db54d2cd))
(b 131
(b 162
(k 0x9348a6ee31922d0d31c08b58c34d65491a9ea4a2399e2ca4dd448b8ca53412aea9a5e22d2345ee21738bcf487d45798e88ce8435a33515e53d45e8215aa942e5321)
(k 0x8b8b9decd11687a128e8cd24c589726baae66c764219a692c5094653da0bcc2a26b31c5b5491703))
(b 123
(k 0x35e2e9d3ec50571485f687a12b14a4b93a44862e74a32a8a8294a1677b650307b79a3278a1e485f65c606949d2a9)
(b 119
(k 0x19a77c24f935d213cce9284e13ed03)
(k 0x49b34a9364d73a44ed22093b2b662e58bcd032be9d83650663a6962334f142cb119b0329a90bee8210e4720c93116849de81a7a7c8a891c837d9949d3a6e319))))))
(b 190
(b 131
(k 0x8ebec7da124eb5c254772354106bc64d28b7da8448519255f6e115a79a2e878ad1a48d06b2891a34a45f6a90ff94a2e0e4750cdf6818df05c6a26b3863284becff484a940cd2cd)
(b 163
(k 0x9108b31c9d868e666a066910d40c928d09d63ca4e9)
(k 0xfb3a418df7034843ecc678a2eacc3445de67d8e666a07090f18699a908cd2a44934cf1254a1274285f6d7949c274b1c07145de2d944d1f3bcf93fd0b4e9d2819f670952cf)))
(b 159
(k 0x23acf19f2940cc722d33294c53f4d523eb91b262ba424d5279a32a89627ea523db342e2a0d44936a847552b8926b29c2d55e4fd464c63d82326948b55163ba52fb)
(b 131
(k 0x21ea91217ca127f9fa81b34e1117a09164884dab491948a92447946831a6c6721c9112c14e1a8b588153094dc7493116fd484466422390667d04d2fb)
(k 0x4eb5cb92a4fb3f50d40ce91ec868ef314d72a503284f9949037e9e670a42c7)))))
(b 100
(b 180
(b 151
(b 146
(k 0x3c422e2e6396e41a3ef90f554c0c14b34c7d4f40ca5b4c852a6326198efb)
(k 0x4488fa2c7e88941a3e61a84cf28cc76ba06fb2a43c56e6eb4c7e9624884e5fb1f4f40ee857eba56e8595a2843495a116a15b946fd4dd172e423dfa859725496e28d298bbe5aed9))
(b 159
(b 106
(k 0x54b5447c533b90e39adcc70e154823cd2d78f9a69b11a4d9f663952232d704da85ae4f1f4a750cd98f9f2489a68b)
(k 0x45c913ec8511f49a0663b3440d9ab934c6a86ba6cd55090226da648b0c669ae03e8cd372945cf9465c2678ce489b25c90ea9093508a93c4fb47c78a3ea6c65c21725707754c5c9b42db2b7))
(b 163
(k 0x2b4a130cd30d76c9aa6399e35ebe7d9a44596e93922509f68d06bab59a6c972879f669ca46986b9dcfb284f15b94e4798e6a887b1cd71af1f244fb284d3050b5df23bb6516b1)
(b 119
(k 0x1f2d542cf10a981c2428d624288b3c4fb26d03548e64e906509a729)
(k 0x22c696bac4b92a42c61e8f9527c850962eb384ad2e60690b5440db210686b84f91530305745a9a0d2a16b99e6e81fcd2d758bee3220489244a12a4b140e12b7)))))
(b 159
(b 87
(k 0x3848ba2661b5d3340c6c952489630f126d321e6b8e68c9fafb)
(k 0x84c7d1740d0f31a3c8723ecf3ecd31dc10ee17d93a548e6c7162639f6509a635d8667a6c1c2c38788cb85f669a661f6ad30d1a152c3244d33ee2e50c0c370c3d039a8b633464fd33e5293))
(b 162
(k 0x22c2c5fa35c7326c932a48b3848394b1d1933c22e32418e67ea12b0851d75191ccdd45d0922cd347e521ba9b20d274ac8b819d267b9cc3)
(k 0x23e6fa12d71295898a8f9d25c98667bfc08b5cb561e6ea4e272d549e12a099e8c854b75cf0311f364b130c8b6b851b5e4e63a066986cc2d0330dbefd))))
(b 106
(b 132
(k 0x10f0b2c6542ab9410ed198f9e285952f539d2d2329696e678ee0da37c663efb)
(k 0x21f1f4b4d3424f30a17a9e62a58f0b122a0a3a85902f105bb86321124b6a946948a0b5481aa6459ba698f80aa4b70a2c8150870a8ca9639a6fb))
(b 102
(b 119
(k 0x84bccfb07d9a5aa9c813cde49bd4fb42e52e1)
(b 111
(k 0x934b51f34c0cf7da06a6c64f5709a48ca12e7)
(k 0x10b2ab84e70934881a4a12e90329355c2f5129678479aa697da2e90a1a859e67893a6ba125954d0e18faae42a060675740d262dca5ea103349748116c6f425cead)))
(b 104
(k 0x13b849ead74641f6d730cd27391a097adcd2fb39cf540b850331c10f8cb5dea858479aa4688ad7204c37d8f581a84102939d84994230a2e40b5dea77a06d9)
(k 0x3ba061269b64e13ec13c4b42e32418ee6194684836a12c33c477498979cefb34d033650940a84a7))))))))),
(b 119
(b 161
(b 166
(k 0x26654b4ca315195a7699a730f39d150bb28e569da866e8afbacad72c9c146eb6164e0c349bac98ace89bf6726ea2adf)
(b 159
(k 0xe73fd1f4cc50e56a890f0f15587c9c5761ec3a5225691aba4f0b)
(b 187
(k 0x13385a967fcad1714354c843963ea3acedf084aad854e5ca44e4327)
(b 131
(k 0x4e5476f952ff0a984824e43474e5be50c4c84c2d171ae15d6fd0c5f6ba90a46268bc9c10f216f896484876baaa2a2871bd470f)
(k 0x93b7cff45517031cce4e54c3c538b2ce5615f485c24f6789ce55875a1e57518d718d6143ca90df7581f9e61e8b8489c50b45c7d29e4f8b39d26c3)))))
(b 98
(b 144
(b 166
(k 0x22c670379cd62ac93e43a7a89ce44a49e45b751513943e7a4fa26619170725272a266a93e06f98a26cbce58655a2a93)
(k 0x7e902b1434ab30c6e8de73ab243a12949564c50951d0f789cc7fa6e8684f3c4ff61a0e55a4c1bd86849ced5))
(b 151
(k 0x49966f54550b2447accd1315745d1f7aa26d720609361b5c677a9fe82843aad2220a59244d730ce71b10234cb36a9136189eb551b07989b0d053995707)
(k 0x46e06d518648a666ba1e2147b22c7369a34930de49ab2989568e9ba9a84fc0cc33c5aa9b1266aa128794e6e8b34254b04a84c1d3335cdd44ca73c87aa4d230b)))
(b 80
(b 186
(b 166
(k 0x3f43ad266aa1eb14240f37358a8c5cd1d415fa4b8b9ac61a2ec93126a37583bac49318c9f21c5592631a8e57591058683cdce569cb744f9d68791b21656e5)
(k 0xa725614ec32ae1e8fa1a1536535d0b8dbf4dd39ce11d68d9c242d3b155cacad434ce1e42bd4565465395d6a8e64e559869565e5594ac8b30dea82897c14e156d4f375434ae3707))
(b 146
(k 0x7aaa4f1959ca6bc3cd309e956a3739314ac25ae751a133d4d607070e74296685962879a6484355ea84a1e98b95474dc4f606a354a5f1b)
(b 106
(b 144
(k 0x12f41d4357d474a4c5c3d0b1317f9ab370c2548e61e9d615cdd87a8f1b11b9ea0a9c91d43d39a19d6286b98f66e27283dd68f03)
(k 0x3fd0b2a4819aa859ea1e828d3f033d55226d670f0792a5aa6994f51d437a838d7d5761e07070e633a0e57905165667593e1e86327d3115c4e53f09355531b))
(b 122
(k 0x839c50b34d0f)
(b 194
(k 0x39ca9424b311b7fb4c40cdf8790a6ba36549c41badf7f9caa1a566b8e73fe364f52150cdd3943f6726eb7e1e61)
(k 0xff59b9c9b0c2a90d58394e6ea12548ae69b7c41d036a8fd34ca737d093fc8d943839be69c0cc347))))))
(b 188
(b 62
(b 151
(k 0x3fc28ec2334b1385276aa13074a50522eaba0e7095130e4e69bd428d67839ba69c0c6e90225e9158a9e8b9ca389a6818e593878a073d4bdc31b)
(k 0x10f04987a0614370a44d340c938da35071ae83a1e709672ce070b0c67e986499566a9093f4d515b879c28398c61a4dea184713948d1623087938a4c59aee0727))
(b 53
(b 131
(k 0x20491234ab3c4599520a5092ccf21ff39489867720e20f3146d62939ea8b846de281844c29b)
(b 151
(k 0xae31ca4c32ad0341c18636939a646cc3839cc254e655c248190330e0ea3)
(k 0x13998c0cf50aba8c2427b0781a6e9491d8d82a536811ce12b1103569522130347536d321a94a3683a1228ea34e5092ae06dd)))
(b 44
(b 74
(k 0x6315c7528d4b23681956dd1ea839272a63648a1e85875aa47981a4cb1)
(b 95
(k 0xa9296a3a4e83a1e8fa066159c30d6749e0e8d95269a0446dfe59a1eb1)
(b 151
(k 0x212f11ab073852713d83c0c21d225d8cd45ce149d034985325556f50618b962a791f4884c9ddc31b)
(k 0x10a8399a5d9c285c9c911023c8931e45d124814ccd348a068d1c24a86aa4cb140c6330c91374813b956a9))))
(b 74
(k 0x93bf4f52ac84c3c7a9870728c152e52c64e6e851a7d3d2ae0f031123952728d265590e6e9631b)
(b 86
(k 0x30cde5597646c9d5138413d668b962248bb1bcc255a6c374c6849aa354c340ce13ad265d95651aa421dea81a522a4b3244de61861a36935d946214b32447328d56e7)
(b 95
(k 0x5d3c8ed1712475079699668dac42067922c7b088c6439561bc8724c732698661)
(k 0x2b4e691264854dce109e1e4c64f9163994c552a418d22588c20f231a9cb1468dd5483c922bb21c3d522ab215ce5f)))))))
(b 197
(b 53
(b 131
(k 0x12e4dbd51744d0b2ae129a699a368b9395491b70c0c1bd464b8f6558812c4794d8a31cf3946ce1335213d50f07)
(k 0x30d07739ea6ece437cde37d0735c91384b173a629a9cc41cff98a0aaca2641cb16e956709393fc378e6619570773a8c46dc2b3a2e8394658a4309))
(b 62
(b 166
(k 0x50ce54d47924cd31ce9a92e558272e7b89bcbb2ad3551a1307)
(k 0x6f51afa55a12e721255bfce14150b1fe20a83d5d3947c4e69f170abe2546849e2e173c6c5dd4f8daae7fa668fa128390b41c21dc258c6dcea39a6f5))
(b 91
(k 0x21e70bd455c0c911ea48c2c55a92ae90b46d1f40dea1846546ca91e60ee7)
(k 0x28c4d53151ab28ec0cf13d430d1b9c8ab21ce6206610de55c1cb151b9c2ac66618ee5793e51a0709043b9e0e549c23d95e4f956858ad21ce127ca92ae06d5))))
(b 206
(b 62
(k 0x1438da6a99a4ef53f449cdd3f5230b058c6d1773a16ff40c49ce28585dacc8530c4566235d868da3a4fa8dcf07)
(k 0xd70a9589aefd384d3374e709bb5dca43a3e5da6685bd446966152918d95a3a87aa6d1b69a66ff070aa63699c0c18672559ea69a1a7e8e12c4d318546618439948510e519c42b5466ba05ab07))
(b 186
(k 0xe546cf5072a6b5b6fa365dc0ce1031d354928eb6739c2b3881da5493f4c3155739d68ea8e8707)
(k 0x1ab0746c3fd22819c26ba2e8d1337aa5e81899a4d2f35445d3352e62969fe97a8d0983b9c2c636236b145d478388da8eb134d63205177f841e86a346ce54ce06df))))))))
(b 117
(b 131
(b 99
(b 161
(k 0x8a95c7b)
(k 0xad105271e51b236939c469b3449dae4fa0412d3e378fa1cf2f23c9343c9b2a47db08a939d1b5450ba784faa50b39d0795bfc0e637c1d5a3d92616c7b1be1e8d866902591e4839c4a92253f03))
(b 148
(b 91
(k 0x1173fd0f10f4e5bf0349d1b1276ba1efd3c450e2e87936929fa54a4ef5)
(k 0x142e729c8f06f4b9e20fa2540c3b39cff3c53e7315a938ee7a84ebf49153893bf4f53c51e7c98c238e25393e21f3749d1b3e9f278887c9cf53c51e7b1396fa1e1f5ea54a3646d0f78a4e9b))
(b 78
(k 0xe338a7c20e975094e731dcf516c7b127879fe8384f68f0f44d0738a064850740d0f50a4c25ee783a16107b8a6b3d819fe9b)
(k 0x1074f9364b98c5b15c770a159952939ae309229320e308e2549228d89f244e735cf99394213e85275272b4931046135c1cd3e6ba84538e63da449f13))))
(b 151
(b 99
(k 0x2c31737c6fa668da62ff464aea369595b0335c1d536bc9568da7a15b0323d4f46d9955ccd988accae32225673354f1c42758a449026bc5c4faaa9ac9ec307)
(b 91
(k 0x40d0708dbfe9e5091e7cc841bca1ae92e55a6e48c4c1ea773fefa788ff398de0e2d7245272ea062065b4853ee5079838b348a36bb)
(k 0xf68c91633127aea328d91e0f59482293d743962e9b9a43093e6bc6d361fec52b4bb41d1335d566320e45850c1d353ca925593949d1b35dca73)))
(b 91
(b 159
(k 0x2064da42939e48ca160c29b8189b24471938de6daecd312b4de1669a86a79f25864ee5)
(k 0x26d3134ceb49cf1464f940c4786b9c5a50c28f29c7d939a650847a8da56f9527c88f34cf9425031611da56538faa48465f5f247c9cc606e4f8ae37976a38c9b6fd))
(b 99
(k 0x4c4e304d4f7317eb4c15c9f27662309a70303b9a696c9dfa7f93685c24238ee5589d119879bea3887a247793bf4a92b9a6f9)
(k 0x127849ee269093a5db8c4e87ec9d0f37d4e6b83e61e9d244d71cd76ab)))))
(b 113
(b 99
(b 151
(k 0x93c2c93c0d372ba81c6d213fc0e14ed852615f70a4cad81a0b07)
(k 0x15303057475fa9d05b1ecff8295683815b8c7b2ac8f11c3b18ca92e5197eb74318de558a8a0a9cc3ceb4ce068aa52f9093bf5c693))
(b 91
(b 90
(k 0x592ac7cb9d0f3fcdb12752423469f2252f93751d4f61624f0b47d3d46d61739273fdb623b0f46d4745d3b49e32f5)
(k 0x717ab5c5b3ac3d5294dd03759e4e74b40732cac4cd264691f4164e1a19b28ba4e718d81629b27bd5d69d10f7aa168c9f281a4e6d9174751b132e1739fab3))
(k 0x46e3af518d059c8b68c8e623659b75c675a6c46d0519cdd315526b9034b50535ce107e8e645829c66bc6d3a29cdd21e8994efd464f13fc7ab9c252737abe522ab)))
(b 118
(b 103
(b 168
(k 0x47b7451b54a72249d334a138495434f5)
(b 144
(k 0x8fb098dfb1343d31414ff20a7fb9ca90c6479cedd12751a528a9ba4e8c290952f9)
(k 0x1ba8f21654a264ea2f3355c48a3e8bb5c1528f6e94e439ce10b1342c9d7c8499530b275eb2724e18d0929d29232d5375224d8f926c951f5521464898d3b0f)))
(b 131
(b 99
(k 0x8e9f4f4971bc77152a7a0e478b24ebfc1ed523791a8c9cef9)
(b 95
(k 0xa59e2a945cd744d0b4cd270b11861e8f93a7fa2ef503eaa5a64b8f230c1c85)
(k 0x43c0eea98493a969a63983eaa47912c930e27387bf4e714b5493a69bfc214791cc924ec1c939514661e8582566187a2e8598dea738917f824b4c972760ea7)))
(b 99
(k 0x2cc1d627f9dc8926c3749d479ce82cdc1bee782a127c91f29023e4e9ab751d38cd37ea0f0d)
(b 95
(k 0x425feb1384a71094ea2a999ae939a639a0a83b9c38c938e83fd0f589429339da6708accac6951c9512b0784a2ef5)
(k 0x1be53c349d4a43fd07869ce84a6e478a71e47319436ce657b4c8f214d72a507275ea93)))))
(b 95
k0
(b 112
(b 103
(k 0x619bb9c7128cb343c44ccea9334ad1fe99a3e42626089549261e3f4e744d093763691)
(b 99
(k 0x214911e4d711b7e830c1cb334e071907181926308fa69aa419ab383a3648a5282a6e1a67d45c712a46146e06e7)
(k 0xa70a78d9c66988e2a9fa8b25caf11e8c9b61d881acc971e4a934d2173922930db838c61ec85334d734cb32843d8e2791fe54876499e28c9ce914f88dc34912a4489fa7aa06849526316d511bd5ed5)))
(b 108
(k 0x771ecaa9f2bcdd03bbfce76ea4d2121c73aace30309dc392049d24e164481dd3f0707d69c0ce1415292adcea3)
(b 105
(b 137
(k 0x2443a90e428ff4893a27e0ed54147b22cab)
(k 0x4148e55bf455a06d5384f538c7ca0e428b693055cee1e8d987236e11f5ea274d581a0a28d2b3849f2b5058398c8787e93ed509f7ea0aa3474e14e849aad230b))
(k 0x9739c9308dbf4ff125aa9d3d46138c75a0611d2cbf449d0b3e5197ec3ce7385054e887bf48f39cad15b073fda6a3)))))))))⟩,
⟨(b 111
(b 175
(b 166
(b 144
(k 0x22447d0a34912549a65142c1529b8f8e680a7a8590e8107d8c89bdcd3d4d52746e16b121626693237394f5194d9194e55d24cfd3e84dc2d3549d394f519139aca128cc7d4aa1)
(b 137
(k 0x1d73f274dd1d72723250a620eb989e4a976a130f10a4ea4e669ba2d95f1b08f1995e7583bd545b26262a5aeb2bdda86ab28ca02bd)
(b 146
(k 0x49c549d21276cccac9374aceb4b53d46495a635d85a6b0f47c5749d8594a0ba5b3ad355499b1b0932d99a76a325489ac6caf1cc872ae46636869d684a6e16bd)
(b 134
(k 0x2744e62a07d3ca8616472f423f273ea165c97a4498c34d024e97ac10c350a365e88daf4b149c79859398a9d69b)
(k 0x42e02b1284a523442b3457a32bd053a8a3296a7e5194aa90814552658a328f9529b)))))
(b 173
(b 182
(b 156
(k 0x37ccaaf1f41cc935241ad0232b15be04b6fc74631cc930c52a88ea357e3246a169109ca84896f9c2249629b)
(k 0x4e6ba912952126c23a9dce42329162c9d136fbccf70aec65c29c91979a929386cc9cd37ec6ceb))
(b 172
(k 0x1194c454849a44c328cef37ceb3b58b2711b93a6678a5e122a4c9d3346e0213334d3d5f77b842951b35e4e70a5a999370a3548f32737cbd8081f5467695f2777b640af5eb8636a5922f3)
(b 192
(k 0x49d2250b7d0153ca92f4d90a580c5c9b3b478aa662a5ee1)
(b 157
(k 0x4e5e68bb7c1233b4e4bd79a2e698a6c655170c6cef)
(k 0x24e7d48a025ebcd172a4f73ac2f64e708bd31449d8a7d1a5e6d734c35dc2629a6334ff4dd19484e13bd1348de608cbcd22df07d799366c952d730ca536e4f51)))))
(b 180
(b 146
(b 172
(k 0x9892651dc55d4d53d13d48bcceb36478a6a3bd2f43ca7bceba519d71929e0d2bd779b34902da5f71525354dcd248890a45494d5e62a2a4a9ebd879275c521525b24f5434d54f52552ed)
(b 158
(k 0x1a5223692a6bcbd1f0a91a99a5ea326ba7a932ba8a9ae9b93a23d1926d0a81)
(k 0x165335153bc2955287a5eae92625ebbd7632f149d351498a88cd957749e3e78bdceb1022ca571cc811022e9b3496b946147654be2b01)))
(b 134
(b 163
(k 0xb16b95c811cca90a998c2c8f2e4c3)
(k 0x152b120491454bd4640a2bd2465e1af3928e3a35d262f5314551d34cef40bcceb1495964e99a7a8ca9e899df0114298a9e79922808ae9b495205270654daf5df0b))
(b 158
(k 0x4ed3a912a5134752707d93a7a84a728ca3a57b342f527768b62eaaaac309908409f53d54d1d2bd0b24e92db1020d6812257a4a9724e8d2d7)
(k 0x5955112d013f51947c3b67a989faa4a330b121848284d244b5c4bdda80b6c165630b24cef87af5270fd44a2e34919244ef3de3e1be2c9348949c464d244a4f0197b341adfa77a02d3))))
(b 117
(k 0x8e6f9027781cd4235b5e4ec5202d303ca34a9404d67bb349108e608e624ea13cc813e9ee5490f3cc953dca93ad2740536216a35244848eed3ac7324efd24d22d9)
(b 194
(b 75
(k 0xbaa2a7f9be6c9277b90b49cdf799a61e4d943cbd3cc122db87a4e70b14d380d2443dc27f99a629ee8f9da0918ab84d7799a735093b86167b99a8fbacf112d364df8599a78a66fd)
(b 89
(k 0x85b84df0df5197a8749cf70b1879d66f9f4d30b16f9424550b3ad7a69a6c485193c4a61276fe1c79455da808c5204b93351f37d335183cc2dfa91)
(b 82
(k 0xdf3dd013f4a534c3cca36f8aa609da499b60df8fb14e134cd923e8abcca691049bcce12f6429aa32759a69b)
(k 0xab8d2c53cd2f2f4eb364fd023882d762962759fa6c9f493034b861e299b244a94629fe78a32809464d549859d61f52647dfa91))))
(b 208
(b 122
k0
(b 89
(k 0x214fa7bb146d9be69a044da841df0b254b9454a987a4e699ee3de3eb10696d82ab6d367baf41530f4d8ef3ad0128e167ba3ee1)
(k 0x14a3e903272a4d91b22950f364ee101879e6db3eac4bd011e1eed8590f798a4c3d1928e02e1)))
(k 0x239c21c309789b25ec3d130bd6dbfc13f40c55da24e7d6d92607d62c9c816b8c5204933c44748bcceb)))))))
(b 155
(b 163
(b 134
(k 0x50c3c24f0d30e1e4ed274b4bd2a53159636d74dd0308d9f47f50962a498254922939bf0b)
(k 0x96c9d3b6bc6cc5049d9a9ca5adf2a4bd8685eb5d278da1689bcc0a186ac67661a4e1628f224652549d1f5273ccc52762491e131589a53b8da84c36bc3d03))
(b 193
(b 166
(k 0x11b5bc236b9809de75af4a924c9d4e527)
(b 173
(k 0x29f5185b846fa4cd90a8c2c93709be42c8524e4f491e66c92662cec938acaf4ef3ce2a6f8ef4bd276bcb4b9)
(k 0x1016ba4e6f93a7fd4d170d72e6021b2a185cdc2a4934bcd73662a2aea4c55334ec93a5a9d9e6d72a6025c858b640bd97d9542e14fcf349e171b)))
(b 157
(k 0x8aa1298dc44be129d848a744f6131b30d374ee1e15384a5e85d5d175348dceca993b54d5f5352f879027bcb5c3210a18783cd9b3b2bcc544dbe5e862d4490aa262a9b5712f46d428acedc30d)
(b 173
(k 0x1aea149cdf1ec45d2f12c81296660a187cece151d236ba077142c9d9868599a2930b4ee4e8b9e759)
(k 0x23e7a42a32206d95c89db85d657a164bd0f45cacc2e93011719791e7993a61a07090c385ae2334c59d95e5c92721)))))
(b 163
(b 165
(b 134
(k 0x13149d19435130a18d9e6a7a06294d34c4bd23252a92a14864ee90792465a5ea5e1e49149c69294df1cd430b)
(b 132
(k 0x12d8d844ba64e85986cd0898d91923d6246d424e98a3ea4e61c3c35a9e478fa236af23d127480fa47869245730c8f1cd42fb0b98d8e617a6b3a55e12762c350f46cfaf3)
(k 0x10a69a5e819431b086b348179a1e9b88daf60648ccd2725a6e97a66a4f0b29e8194211b47ae453e625092f4c533a4c352349caf0a154d7257c65ba69bece9)))
(b 160
(k 0x3cd4743cdd15346d629d912245a6629031f49c86beccd09aac61e619d2224b12a4d93351f53c813ee3617a54c6c7d30e4ed7)
(b 105
(k 0x25b030461f69134ca12f4d63993b0d3a406786a24a16b849e1a4e9523288c39d25213a4ee1625e954f32449d34c34d624e912df127329be4eaa4d71b)
(k 0x2aac4d312459224812452740ca907754881c64a92723f95232c9c9d1ce3e5c927859be0eeb1285aed9))))
(b 171
(b 165
(k 0x15ecd10d578fa79a2e12d87a2f7152542d740cd3)
(b 153
k0
(b 180
(k 0x891ac7d32d5e40bccd31cd4d384a5050c35a69082869624a2a6bb84f31269daf536031cf51f2a4ca4494249c8425a3a709270d57bc503)
(k 0x12140c585717982f672490fb24d65692334d789fe81c3549))))
(b 165
(k 0x635944b11ca14344d91e3ea46818a15d4a68b9460e15791cc771050b65d2908e64e8e93ee1b59)
(b 160
(b 91
(k 0x1da24909f4eb2549a9cc6ba3c3edae2da2a3aa4e869d69b)
(b 211
(k 0x434fb35d2143cd34549aa3e455a62da6c3bd0f3ee1aaf3ac3ed159a95e878b6759cd27)
(k 0x26c7334c90b62a6a3a6052d624852f4b934e6a4b2428686bc34d3a6b12b2a927590f4e43854ab0aa71b3ad219a843e730d3ae3a63)))
(b 180
(k 0x9350a6ee291bed0b04bb8c0cef0fb318e66992675877c2c429a650927033acd70a5d951f709bafb4dcd408fa8502e1b88c618d711755e698d317118c918f9a639b85135285b4342864286a6d26f1)
(k 0xfb8188e4ea931d484f11cc565c265a3ab8a0649a4f0d))))))))
(b 155
(b 91
(b 175
(b 114
(k 0xa4c3ceb12d61bbd210939ad86409629bb5d13121478e686879cd49d4352281846d2134c2dd62c28ca063b14cd126c5d52157e168aa3cb6e1)
(b 117
(k 0xcd364a9)
(b 118
(k 0x274d958a9650a6f0f3851521e84b7c56de681a1a4aa520d16fa7479156166695327094c2e4e79a12d7)
(k 0xfadf079b84738da1a81abc35cfa48ae4d102bdb30f49e5210f48b853a40a1a06936c3cef49e06c1))))
(b 183
(b 146
(k 0x10b0c14e9029e91e9da5a9b8a9af6362930b2a49b61a6af15c454a1a0c3b6a7a96b049b87a365bd273ad3346c5895262897a449b5ed5e1729)
(k 0x94c4ccb49cc33349a85ebc4cb30e1e97a6e6689ec6cc379b5c42e6293878c3cb949d0b2bd96d9))
(b 191
(k 0xb79984a92f143d593ad03127a4a0616575a4b81454bd30e1e7fa37290b98d9d7350cd2c4bd8d836dd6c511eb930cbd87a5afd)
(k 0x21adf9c9729e860c3e5a304cb8488ad253b44c21ec170ca52740d651be5e99a5ca0735060db61e93bf517612128682a582e140c2461e75a0686b14434eb70af6520eb70a6b0b32c4e57b03426e29b))))
(b 95
(b 121
(k 0x1aee10c554a36818a5aa4d949d8612f34ab481294c52a5aea10c539835e1ec586a06af)
(b 116
(k 0x17b29364df40c2f61677a069a8d698a128a9e26fa846f9e2af4ec2f6a681835af58686a1311)
(b 114
(k 0x10b3bd03949fd65224af0949fdc258a0698a1235cb4426064092158986ac9de8688191284b6cd73bcc34342074d43616b2a668ab84d711)
(k 0x35cf14a5318794a409e657ac4509521527721ea158a0657b842bdde44929244731a43c9ae84c44a940c86a52af28562c51b24052d3c4a91adc242a12c3))))
(b 87
(b 191
(k 0xbd0819b2bd1fca9949b66b992a6962206db7e99a78a848da1e56885b8458b6c8d2a4f15e89d61887b6d1527553216ef30d831105ec6cc130db2b9)
(b 175
(k 0x6697ab12a4b930c40db679b0422ab19382f4bb1b204c1435c22a31b819723050f44c86bbd3d13a86b846dc0f026b)
(b 231
(k 0x89c350b18281896c048570ca4285625e97289bf4ef)
(b 221
(k 0x12d1c280ca54d3c4b918cfd1421c2a140c6f94896579fa5c90c7e9ac6090a5ca5a3345e88e689824b4693f85ee12e4d99495f510c19d82925755d4242ca53b2bd35709fa6697321)
(k 0x182a12e50338417a8394878c341872d5e5c329525427e9727f)))))
(b 175
(k 0x1ded933503085ac4c99398630d826688ab14c170972819ac42ccd5898624e70c2d03609733115e629be5491e5c9828198709)
(k 0xf67eac5290384b729569fa3da14c11274a5623f4629b32165a0670abc32db29b93254a2e1fb0f46c6b1ed624899ab9)))))
(b 175
(k 0x1376e9aec530c40cd36e982619c48132426edd5858a61a444ddbe819a264a366b972206c58f9e669ac40a98dc9d1f40d6223235a06af294912a5bacd)
(b 105
(k 0x162b9334cb314dd40c3759a60a0658a2cd30d35c9321276ed458a20660b6d620b12493281994733a59a6b)
(k 0x1bab92c4126d7629626097269c9437572699869398a3599a2c51b374fb34ea244d2721cc134e42f70d35898660898b742c61e7d9a6669f43edba915cc041ad9a42a3ec90fb3658ad1))))),
(b 115
(b 166
(b 82
(b 134
(b 98
(k 0x153214429923eced231d45beba3c8eb0b45c5be162a75745c5559e0b1b)
(b 104
(k 0x698fcd5474bd1754c7520aa3a2eabcec124611360a8a8d22d9271b28e0c28b8d8f28fa5f0b)
(k 0x27cc122c9724c9b2148d23e9ca5a88a368a91f0629dc6d3748d0b8288b1b412f1560b4d0b3ec3d1e53eb5)))
(b 162
(k 0x10747e863eacd2f1438ca464951985882accef8f8ad414c17c90b83ad4c9022e335745da28f9921477ec2d3f48d3545e4aa1)
(b 120
(k 0x105045c6d5a61b84c1454e942c8a9e285a8e27b1546ca9c64ff42d3e46dc24fd2349cef2feb3a233b3fc4fd670aaa71b42e0aa1)
(b 99
(k 0x27b579ca36a127cad28e8588cd1c9f1dee94f56e8aad49909d8d8ca3a8aa59b842bb0bac9a61f3535a9327083bd4e8627f9f153889a663d9e3705)
(b 190
(k 0x126363cab4d30993689f3c8aa4295ab5)
(k 0xeeb346d3f304d310b9f8d21aa020b53b1d50b41d01ab80d53b3f8da8499069a7d1659a4e4296e2dd9e16f0b83ad44ed5a20ac1509364e93269845ab49720cd110b1aa7d6a79))))))
(b 94
(b 172
(k 0x8b0c23b9269fa0f471a2829d27e9864fc9c4590611688d760a688aea366b4953e83a8425a794f88dbe4a14452d459862369f83966e1)
(k 0x509a69d9d2838e18fa7c6330c415927484d63e8ab6460a4ec941d3e5d92c3c4398da4e7490a8fcbc4e4ee5da5e749869313e8b9868daa2998a3a2eb3ce42851696c6e0afd))
(b 98
(b 76
(k 0xaba8cfb123495d28aa7a89a16789dc20b1151a26a09fa55d017db0c749f6378d94e526495fa089d1cd27949d5741e169f)
(b 70
(b 162
(k 0x15b5ad5312392acc25ab780a329ba8e4f851caf5d2de4b0b)
(k 0x8b21c1174182986598db133c4e90b34f8da458f22aa36d907ec1516414391bd6f3f53e27dd2c908b27cf2ab88213f88aaf5d3f6268d93f20cad4159207988a7c0c33796a668da8e8b455b30b))
(k 0xe9379fa7d93e13e4b3f592851faff1f4930fb49aa62829f6496aef0b741546439e24f8a3b0d331b5931b030b65164f96a4e8da1475d3ecaa27d92116c928e370b)))
(b 110
(k 0x44c1e53e3890a7ea173730ce90794b9365991e364514f95b470f27ca3e67916839fa978b72b49f85bec51d3e8295a8996e4e9766c834d768b27cc33664e12f85cb5f68d)
(k 0x4b53e6985a3283a868fab4b324cc103a9bc9304e4e2313ec7934a7ce15991a5583ee1646984e127c51059a16777da2e2167945d3e6956b6427d4622e6928c7127d3ad3)))))
(b 94
(b 146
(b 172
(k 0x24f2f61a0e6adbc9d1f4911a40f295979da83aaf4512da384f99c9d19676a0a12b6f80a5a8ba494625c912744aa8c25542518ca5d927245b28bae9274ed4f1cc9f04a985166593e4ecf60f1b)
(k 0x4e53d8bb0cf90818ba4649a26ada3f07445090b346e2ef122e61a3e89a46204116caa0ced1f4742e8ca28eb3a852b178d93b05))
(b 134
(b 152
(k 0x11b11b85a8491028da6fd3be3685a3a8f9263aa1347139509e282a7f1708dd04d382a3a978a4a0b0b7c92611b45c8d0b4ac9f0829dd4655cedfb27)
(k 0x12f25447e3705444f9405233f412a8eaca40c16367896680c5c0efa3a068a48a2e5aa4e2844099649d1d4f45c4598491007f5d5454945c14c2659268e93e48c9e370b))
(k 0x46cc31faad85760aa39da86e91471f3bc0917ea0ee930d472f051c6e0a8393a7ea5e5d93e8fc5cb5)))
(b 172
(b 134
(b 82
(k 0x3e52aab1dc4ee5e55a3e88aa61474721cab32c618dab447d22b3a7e7d89fc14912b4fb30a8eb52761571b21d473c5de2a91b155c23c8cf154eaa1)
(b 70
(k 0x9127c33d471e4915bcfb4a93ead22c45ad45bd1e74aba8aa364955d46d6f454794a81d51e795751b4f892cdcb5444ab10530a9ea3c6d16a1)
(k 0x1ce6ea1122b524ce909507793ba542a99925595a979d51b)))
(b 110
(k 0x9f28e409f255adc5732c61475070a9b44c222d255b95a97a0e69)
(b 146
(b 70
(k 0x19eaecbca99e50710e4884aa465eaba26769763ca0e9d1534aa0e3cab22bb1b514d51e55f769537da26a1)
(k 0x46e7aa114b8d93a4896688a05571452c8173a49ac8f4655a7c925022ecbd4f0ad9794279))
(k 0x51c592344dd1368a2a80abe4cd3147443c969e69))))
(b 178
(b 126
(k 0x9351ca34f5864fa848b4bc30cf150a34690c3829e220a91354c31a5533f52f3aa551f1074a96e0ba918ea952de0a779fa7f9e260876c153d47cf13644a9674460a4fa6a0ef3d1ade243c6d4281)
(b 134
(k 0x12aa12aca9956fb0fd4954242a764aba415674954752153b50a351b042c6e0a7d8ea7891613b42a37574fcfb5098281)
(k 0x2d675234b241075779864aa3e409a49104a9671f409da205e288a0e034a5636a147e0ae1)))
(b 184
(b 82
(b 162
(k 0x365c260a85432452f093d0d6626868a849f3e50760ad51f)
(k 0x80a2b2f49ca1565093c44e51b4fd470512b97a2a4be3e788b3a8d3f47cb582c1cc908da8c45155a69d8ea51d2b2547550b649e9e25849c89ca867e83a4ea593b1b50e0a97a3ee1))
(k 0x4ace4b50915d96a4a8d92551b49d42d344c4f54289b844aa7e8f9925aa5efb))
(k 0x2b4465013bcf9455d261a8e88a1278b4c425e2e144cff0f223aef58d27424f95a8ea95a2afb))))))
(b 103
(b 166
(b 110
(b 82
(k 0x2aa88a7c42df68fa228390aad119859466c9ba42df678adc4b5b2428877ca3ea18dd88a2a7dc144588747d11174c25091223711424ff20dbad1)
(k 0x1a2829426d49cfb2b44646f8291a8f9f680a2215a5f2dc3ecd2d121d01446168b03f5b85d68a2aa907188a1683a6e8aa3e50d1f41df608b858aac93f5429f))
(b 120
(b 98
(k 0xc38d97415370c6cba6d3ece92a426654c1636fd0a94460a0c322eea616895a11b114fd5d404fd4a53f0b033c460a859064f9a2708aa81)
(k 0x2b46111bab84eecb1522dc2619d2859f6810817c9d24fa6446d0231d113e50585966252f92cdc2a9))
(b 125
(k 0x4fa74bb30cb31264e98659a642166d7d9b28d98e9493e2331b41d0b119778eafb61a848491931cbb564c34a616212dd59883974c331e36a9)
(k 0xa946c812b499384b332cbb13d5b851add52659763a9124e9664c95a30d5947cfb26d2f21cbb70c04d9))))
(b 110
(b 172
(b 162
(k 0x9fb452f20cb741ca10a4a5a8b25d072cca927da213f492b4d7808bb9365e69)
(k 0x21e4293a0f1f4dcbb3e4c914f3496e40927568f948cbc34992102f91a53724636549ae1272451a40be65e2449f35c245162a9ae812a622d9))
(k 0x7ec9e36e944cf135ccd024eb768bed02669332310a444e947c0698ed3d277f85ba2c912b50afb46a0e6b885334ff3bcd94ed032f))
(b 134
(b 120
(k 0x3f60a84ba4811e2749df2f3ec3ecea8d9fb232367d830a54811753753c693f414d16789034d2a5423a8fd4fc24f29465a28ed3449ceb2f7c9273bd474dc5768e6e84f9d49919e4f053c6230b)
(k 0x1055b93711105918d72ed1b2cd11424f18b91a97849a649088dcfc6140a5e3aadc88ace16d1))
(b 122
(b 120
(k 0x93bfd1b2f15250a4e9698e122a79a57151d2b97a230b3bce1)
(b 165
(k 0x4f58e94a1d0254933171222448d1f63e3aa7e1c2c34c85dcdc2469683a431f25296a7efb34c2c549ae2f8aa3980d62ac7c72c73e52242c89408ea74a0e2dcd71299e8d73591e7c9d291349332f)
(k 0x7fcbc9517475384892a5273bc99)))
(b 146
(b 172
(b 165
(k 0x2458e8147c392846b96e4e9a225586692ecb30912058e839f25093618f37485314a4c33490ea909528d866596699)
(k 0x10732cc718e979371128487049789865987ca34fb24d1131d0754822df2bb2cd32d1))
(k 0x789132f2a51320a3a854976031741cfb04a95269425924146190f0141ca38b9f618e78c5cf930cc912afb97a041a2c3839f28885bd866bcbcb341d652060299))
(k 0x1d41165d2556e63c2d1f0c385902919123aa3f0114da7a2691b24536160fb1f2ae46992488d32344cfd1231713e339225bc2e022252312d19d134a484b74d30b68a0ea9))))))
(b 110
(b 166
(b 97
(k 0x47cfd42c20cee7e9a72728e8895a699c40aa832365afb0794d9163995d424b60a68b355fa13ba39e4d355c8b49d5d41d0b46d0681)
(k 0x1f6a726d07424f146c10b193c53653a3f39274439e27da164eadcc30f140986938a9acd0b41df6ad))
(k 0x20e9f2151b26c91304205f62224e95aff3bc47d0afb97a3669a347799a91a8e990fb46a3e6c949445073e51f3ec7ca7e9b9f627e4e81aa9492651b3b51f445073ec41ced3ecf993a068f0b))
(b 166
(k 0x5baa4ad45c993ec2529f1f63e85b841c25b54932418c32a4fb42c709b28da055a9b09f568116f970b04ad5491a59932419a6c9)
(b 172
(b 146
(k 0x9983c6c102914bcc3354755696609b94ab53207d40a8cc726c9154c044791b4f4794655a6c9865b83ea04775244dc8d3eb1d52ed)
(k 0x2449b83565e872dca91f60228d5f2ccb72a5dacd26cc92644891151cfb524c94b51f404f95694ed9))
(b 178
(b 155
(k 0x479e270ab4990ad638ad34a22839a64cb34d93ec639024393683932a9)
(k 0x235fe78c44234b76688754936619f66c8d52dca929cc12ccc3364d20d756ca4cd30d3227acd4a4a946cfb06c9a55a364e154a6cd312f56932699527da450301))
(k 0x3b4d3384fb048c6ccd809a6ad29c7daa4d9324c316e699c206ca5602b70697da3669aa4914096664c8c7c825f1f41e36ad2cca951d233c4f9709fa6999a99)))))))⟩⟩,
⟨⟨(b 118
(b 162
(b 151
(b 182
(k 0x49e2a911b444a4e7ba4a8528479)
(k 0x27c22b372154a5895a932ac495498ca6281a12ab877215318aa84398a9a5e8f40d258493e5585eaac8f1e49510a559aa39a7e32092d6506570aba18e698a5661a6eb09bca1cd62b2d))
(b 171
(k 0xb71811dd4a4f95a932f4b10775b8de5d8b6359064a95a23d362e3594fcb411258d0de71f11e96a4ab2a468faae2454b49cbd5250397a84143b8a1ab7478e674a06af)
(b 131
(k 0x11555d2477125a09e2a693f2d081a3285558f21ee85568911dc8f58c7c4be3286aae8aa5a26cab1ee4aa1)
(k 0x10d4c51f1418f92698c0c55842aac9f819822d92613f0316c692544fa06931414be4ea108955a8a529264194248abd6f19))))
(b 186
(b 175
(b 92
(k 0x47bcceb43c4061679a7421a9f23d6e5893a4054291)
(k 0x3f437e625e8e23ec0c9108f4893a3ebcceb284405565ea12879d7331646f9fa84884b0a8f799d71f3dc40dbe489013f503424bb4b6621bf03559d61dca14bd7b0b))
(b 171
(k 0x14a7b26ca139cb70b77f9fab09ce850a17fa1a8fa44285657ea928fcc44061e9503e93f0323d0a5890d48aca1267d184c92452f4ebcc23d6e739624e847914952447727d42bd)
(b 151
(k 0x55c7c957ba4a529da85274912850b)
(k 0xf755a14eb43cff434a13cc26ad54a62a80a06285614c4b787a82505494c616ed085245ee286df4a54147e0719048a84af8784ec2e8224d655245b216628f850c3d56fd))))
(b 174
(b 90
(b 171
(k 0x11eed3c51f3f4595424f93657cbc2851f55d3657ac298ca44beb68fa7695a16998ff4f56156e5311)
(k 0x226fd35d45110a124dfa4f9362da23312ac559da9da32a6a6a759fe7b9d286a8a899e2b71563692a748ed445313f4ee4e511498b64449d3c542d5))
(b 98
(b 120
(k 0x113091b4989363d93ad5)
(k 0x1311a42032d34ade98a76a3c25030bd2a8c2445312f4952c47b2acda137014c46b20c953c4fd2ac849fa42531809ed3b571194247b5b826e132907b8893641957014e9ab2f))
(b 106
(k 0x2228f1ec8921cab1b4951564a88e8c81ac8b2d4790e9d084cb4f25e8da4a9dc5b8fa3d8ee43912af2222786b4447b4e8ce5796e7b881c44b73dcd54e4da93)
(k 0xa39e42dd12af030c456e7e8b7979aa9d3248895e5593a11e9d2556ebd))))
(b 166
(b 114
(k 0x11116e266b742e224dc04e72329696356d3f50c4f51247a873342e2274c5412fa7cb512aba865893a2246f42c9b56e2309)
(k 0x405373ad3f2c4af47d09057d1d118a9d68fade99a0222b5d55d014c50950b2451e527ea268a81e65b3751e328f896a2ab147d574ccab2dc47e7699a8622df))
(k 0x11325a5ea2715226df048c36661370d2757a749bf0919275a969896e899ceaba5a998309623495ec93cc47a624894279a761213b0944dbf1f)))))
(b 114
(b 166
(b 175
(k 0x236b74cc11b331e4695b93a3aa1e75855a3c8727d732f13b56d0f569d635a5699899a255b1acb95553e6f236879d6fd13a5ba367593d535194d53116f5553e1f0b)
(b 189
(k 0x1928de1ca6ae245a8f194c42b3538ca126f4a4b8a56418d64256e50a8a75d0450e1213f312de32a2c2c504d6559164d44d5424493f19235414256e116b71d4b8a8e9f555cf2f)
(b 196
(b 163
(k 0xad43ceb2849d39c2b5472850f449627593b1b)
(k 0x1014951b1bd3111b4ae3284936359067381a6130145412eff1b1dd6e236a175d042dd33468a13a95a38912109acadd314a4e736815e32b721c9f265732f))
(k 0x2172543d1b45d35435311bd293f412f46d6f4d8c8506fa4fade121adfa94abc4ac9f2c4d62b4ef43c4c61f1b4484fc951b739d64251911b4695650d043691a8d9070b0698daae84cbd6eb9))))
(b 174
(b 111
(k 0x1e276c6c3c4a18d8aaab9db534c51111b98811eb99ec6d7155e129aa5a46e230b22a98850a3c224a178a4e7daad37276329ca1a4b423e365093b6584844ced3149e232f)
(k 0x969725586f46d278895eb111e55835b252f3b5424d8ee57bbc27dfaa893a06f4ea84774d95e15b37a3c27a6f47a762309))
(b 158
(k 0x88a3d0d3ecab2749f3bc5695e4a8b64291a4c9064e9360d70d444ef2753f091094fa361565b8888da24ab20d72e704461a19e364e95674d04727891146e160e677254ab2224a835a45728f2765eb7)
(b 96
k0
(b 162
(k 0x4bd136550542579621431b50d2d42c5c4af23d494b5df2f5ba7f19096a7d6e0a134a02a1a16b747936619d30904fd3d714be5a2331b01cd1b658ca4a8aa932f50a7ee7)
(k 0x12f23d0d5b93674821ab797bc5124cc25152c44da269384650997c342677f84c6d3742d6f0111944a1a08d224d3412661246e1605b50c24b72ad0b97bbcff))))))
(b 106
(b 174
(b 91
(b 175
(k 0x10b1b51b1948f3544d606949aa79236216eb3da522066f3ae5a9d1fa6aab685a5291)
(k 0xda48ca47ba1276dc4fd46c3dcf2518ce4e936489034552d4950d4e5176123626b1b23e3276adc5da6a67a727d848a7539051a751647c6c65355fb31))
(b 163
(b 175
(k 0xa6e0531194c0a45512bd39156368f2b9)
(k 0x274a324446e3286abc86a124ea3e2b9aa236a12bd29606c27b0c0cecee8c88cdbc7b50a2c4663694b02ab11e23e913b90e558f6a48670ee11a2c6d28c1e496339ecab50828496a32ad1b3557331))
(b 172
(k 0x49447ddeb8b031940446cf15ba53090575db6550a5a808a346c915ccc4ba93f153c0cb60675972bba369392213b2d1e4ed22c912e4f3988aacfd2d4f447d261311)
(k 0xb73542866a6ac65814a4b8c242c30994aee3591698a32559095448b46476cc4b92aeca2e5314244b4d23c9735309d4da625591693d96226f))))
(b 162
(b 163
(k 0x116ad3ac8d95aa148cf74ac939ee95abc5064e86a06b8b0246dce53662849571f)
(b 179
(k 0x75a2c4795646cb73ad16a10ae934fc48cf744a0695a4aaf0a0aa2a1959127b9271f)
(k 0x23f0d46ca124d2d3ac22d26559224395f251158da4b313c50108fcd606498de479e255b9c5f51e06b57b55035468649a4b09)))
(b 166
(b 144
(k 0x116a11dcab26c85a5aeb2bc1172d8cadc49a164ddd67ea4e24f0b5b95f11)
(b 156
(k 0x4c8d23b9424b11f56893ab5427b9d60f23392d73412628cb262e6a192c2caf1ee739d694a1211b459b4692255a93)
(k 0xeb1bc7d88a5657896c04933ae4e4acb709343adead1c6369d23623f157ba4e849fa85a8e1113ca3ca321c37a22859fa8b569111eca326dd6c9)))
(k 0xc956c241655a9d4dcab3dcd50498de85ab53b1b088add1e6aa36df26e8ba4e3f493a387ec9d2a24d112c864b54ef8f8ef859724448892a2cd04f14ecb911f1aa4c2b495478b25cbf498c2e3691))))
(b 98
(b 166
(b 180
(b 179
(k 0x3eca69355754d8fa5288cad0b2e473a8293d1c4b5164eabb0f)
(b 91
(k 0x1be613f5111317ea52a0a228a9b443e22ab9cea0a52505d65b9069d)
(k 0x1557ecc53d4253b494959f693aae92d0442e229a9fa4188fc9d4f7584549cfb958a6bf5354a61ea39f48aa4a98a16949737e96f450c958d2b3ec923f5114ae1f2f)))
(b 174
(b 175
(k 0x2667d2bcc94bd150daada665c8c0cdd4f4ce166912d5baad17109456b69984edd52d85cc527)
(k 0x25b514c46f7692d1bd0b8cd34aba1698884a63574b65e55ca4abaa2aeae2c08d245a325597225e7915dadd5e62fd))
(b 186
(k 0x739da8cd75113f44bd3a5290a222b73eaaceb0854b47157e4a47dbe7fa5f47)
(b 162
(k 0x256b9c65174551f0968aa628c822d5b712ac8373a1255dfb2525a2a71f569fa1e4493acb72b6e72f)
(b 156
(k 0x16f3b8cc05310adb5afe248fa64c9414795d061249a6e85bb4496e6569418fa6e1d6a3c96168ad5c55d2d5b885d5d5a959d684a8f2f)
(k 0x13180c45091a455d478aa662aead8491f4251175b244b5094c55792a025b885add1f09f55ccd153ae22df))))))
(b 151
(k 0x4dd4f2251f32451e9e44a2b1b12d8c9fab1a4a2332b2b47742ca31e6ba2de4e0d3631d51f5c5354b62b2f)
(b 171
(k 0xa9c3d2547d1751c0f3495ba627e94726d315c54116352cf2a08da78ade1a10d524f2b74c58659479504ad2bc1e6962491ab743dab2f)
(b 131
(b 190
(k 0x16595c650d4b50f45412319436828a96f6b1241e50d2de6296a2a772564596e2c66945522449414ac732bcb7454928d)
(k 0x51e327ea2d27087d2662869e296a3e8a87ed3c53e8e89a0c6c3ca3685a2a8ba628fa1f25))
(k 0x1314bc43e6a55a2ea0a3e2ad315065eef12744a3e878878928aa963cbbd2797a8ab7086cbe92929d2fd)))))
(b 158
(b 90
(b 131
(k 0x69265413f495097a6462a0a1a8aa7aaf3ece9324930fd87a2a9f83599c425111765eaf1f49345636435deb9)
(b 151
(k 0x49d86ad4dc24e129ba744eba4b911f4f4fb56a221fa495ca171b)
(k 0x8dc053b44c80a7b314e5275850d05cc6e5e9392689a1687c44e93f47e926a09860d6b92dc9309356d050b8d8b77489342d7156457d04585fa37a17112664aa168fcbd3b09)))
(k 0xdf45cef4dc610d5275133beaf0f2b4f71ce6aaca4465e7493a09d9cc25fa28cad3dd2727))
k0))))),
(b 118
(b 159
(b 210
(b 126
(k 0x1149548c9d2844dd2a8fa4ee520469214e1)
(b 168
(k 0x7b61a04a1385092c495296a746430d3d5750995a1a8cd651727665986939c24ae12d9)
(k 0x6991d453b4cd3a959ae54b9410230d3c2aac54b548a7a0472c24b149d1d4ed3b0b12b449624f52b48ce552d526c9422c5ae24e84c2c95364bb58c58ced4b4ec3d17)))
(b 80
(b 126
(k 0x2550f2ecb10a7ac52bac9429ebfc3fef687a4ee5)
(k 0x485fe72942d70ff4e9429da666c8e2958923c90a6bcfd473841e562709d66194e90977070acc2e6e5dd62a3c3c2a4bbc28492ecc3ac8b5c1d0b6c89d64d6b215cb27))
(b 70
(k 0x30c26ee52853a8b90b3f58ce109bc2ce14ea2f332168bb5c26f0b4ec3c90a969e9b24662e3cc1c29f3f45d214f5fea3a1ed3)
(k 0xb141c58aa53b3844adfe72b4cd90a16b90a30d09548f2589c24ad2347da62570952d174cc9d0d9849c3070d98fa0ec2a2a8b90795a33271377fa7a728b14dd2745e56d3b59550f))))
(b 168
(b 131
(k 0xd25590a6b12b44e5e209fe8b861c84baa18f685aa4b70ff2acb65696e69a1ca724e709e44fe8e70a2e69a54254ff699524ea12538f2abac41d47b1dd15739433790e07758b9c7b21caaa3)
(b 173
(k 0x1627d284d3196a3385192ac7084bdbf311c54358976e3)
(b 117
(k 0x1b271aac214f36cab23cca15652740adca745c3a912a7873a3a322b2bb50d2144e4e2629c9acff113429464ea773d227198b839947590551a4d62ec5d42e7)
(k 0xe6e738c8b92a589b30929c26245be94b11384946798c4318d63c976519ccea44a4a878a0c9d3f45d574a8c3cbd1728dfe24f2f45d3f5fc425e651d5e769d))))
(b 164
(b 144
(b 194
(k 0x486963c9ca692c4414ac1549d50a124789fc5e7a95dac27290ac6b27294e7d0a5caeb287a732f)
(k 0x90b9ce316e25eb143ca14fd3a061a39ac84ac51755d8444e2e39d423e9564942ae5e71d65474156329020cfd630d))
(b 174
(k 0x3ecdcb169cd551c6a962699424795661824d6ea14ecbd17)
(k 0x1e73745c27ea9275336a92b4854b4cd3f1e47d275a6e31aaa5a66539629d8e34c47d69a3b151592852f9f92f4cc2c5024e9aa55cfc65548e71a5a653855cfc5666f2129daf09)))
(b 158
(b 144
(k 0x61c851931ce32269ba1b3945489a6e9daaf09143499c624d2f5654328ce3466c21b2552c66e868b12acfb27)
(k 0x2052345d134dc196962a8365cb0950d233ad3a1cb2f1f53b3651342c9c1aab708961d5c7d90861c5ce542e2a26e61206127594b4eca59b2389d74344e4ed7))
(k 0x13aa375c4d0b38c38d3b0f4550d052cd24bdaf1355d2b8489b93752c55cae2e32a3e72c25be0e5aca566193a8bb54df095959ca55a46a5c261ef1)))))
(b 111
(b 91
(b 180
(b 134
(k 0x6959962399024ed3af315d3686d204714e90a2a8670327a061b2a74b35d90a4a94244bd493a062c60e112a92cdea5081aac4115669d984811c53aeb)
(k 0x26ea927427a42aeac4469024a90a448e32b12a09eb11ccf313af15d9d661c65171124843344c90aba199d65d549ba5d91a4e9213ad628f13e3b92123c771cc909d7852749e5762ea1))
(b 159
(k 0x3347a7a1b88f5994369834a3cd949ca161c844a8e66c91e6188f13c550fc5f1cd3a0e65f23c7914c6959aec72a8684892c1d3349db290a32eb)
(b 166
(k 0x5651e56a325983761e69154df50a1221ea10b350c1d0949db25b079599023498699a4e69882bb1ca5894224a98c1d5d4cc0ef792ac9db2eb)
(b 117
(k 0xa1aec84bb4650f3950b22eff424eb36416d0a32893904651a5667291a103211c53af3)
(k 0x47a7af313c1023583a1ebb2840d2df2ccbb275fe84b0a6ca86858e675890a3d3f35d39464bb1cd3d455e737)))))
(b 97
(b 131
(k 0x11d58a1697881ac44f396ba8b9fe470e58a8d28790b17636428812c5e6979ff35079589024a94321)
(k 0x5b1cc814d5214e4143092260e409667fb0c41c73509525882991e722861275c0c3588e6191a508e64a96622ee544c81254b1186c2c8612103239d640aa53523440c9e82a84952ce331b))
(b 121
(b 180
(k 0x4a94ca14648728c7304ecbd42398ba8d42c1cd124790e78a0a458eeb126a09eff40d053ad46848e681)
(k 0x87a12473ac485e27fa1679851c1d2142502c30205e72184a7275a3282a1639cdc858ff42d6242a123ad0940884a14d3030e61656cbae325886690a12f5))
(k 0x2ee32518e619a123bb9ca193a238e68ca06286814151d8d9b263354102f351a32216774e481465058d9ea48441dea81d0d853c4816a9d687))))
(b 121
(b 104
(b 159
(k 0x21449e5637aa47334c4ae8e4a9b28b954f32163c9c2508a92147925482699627989545ca12c4ab3ccab5726a8ba0ea89e6498b2c1d0f4ccd78c9a454893464e26c8d7274734096343)
(b 131
(k 0x7942503058cadbeff42d270755083a9550b3c90a4a83c84e51d748706fa1a5e2dcc4a1255025588194281384d307)
(k 0xa383a12858e655b9cc7434933ad051fe54a669f9a63caae93a16879d682ca41ce0e638a91b4851e54649a12558df425073492742d3343d091a4ab24cab03)))
(b 106
(b 180
(k 0xa91ccc728d051467a8ba9750b484811bd52e1086298c7519d66aa126f92c0f65d14d0942c81465526991639a7c4660e849fe4e60a579467586b284d9505ead7)
(b 132
(k 0x25255bfc3ca426fa12d528d0d414eb055269163ba86f5)
(b 76
(k 0xe63c9470f424eb49cd31592adfe79b7c8ca1a0da24cfcdf6a9d669a125195707)
(k 0x12af540d051941eb2b2561e594791550b28e0ee13fc9d08b819a687a12559aa2aceb4e92cdf0ff194ab5490b3c916399a69f))))
(b 102
(k 0x146813d4959aa7aa3657926e12ac1ed564986a974792646f28cf524ca1242518de812ad8ed730c205267382ec1d1b21a6b0d721424876a9569f)
(k 0x6b94e84b64a331c70846daef341d0342c931baf5365054c8d91d53a3d4d528d42af))))
(b 117
(b 91
(b 98
(k 0x5b4850f2ccd72ac1753e559ae598eb173ac40dead9)
(b 102
(k 0x20ed944c4865693a06899566c884b652f395d66709eb9cd349e42729b27581562e5d89a069f)
(k 0xbb3ac6735c35dcaab03f13dea558ce9d3c493932308d22069b985273acf207593a2e33bd4d76cacc9f)))
(b 97
(k 0x79224c72acb32847540cd31078cae28490955a6a90b9c1e4810ba40aa4b32383cc1ce53cc99284b39a835a4e56cbca186835bccad2ce42d5)
(k 0x10b0f5409e62060e90a36e73c5093ac8934c1cef52765235a3271850a74204ad4e8ea5995233a1e9e9aca710a93a1633b6612ab)))
(b 113
(b 91
(b 96
(k 0x8eac4daf507d40a3a878a2389d40e3372c5ead708acfe8673a1647a0e81827966f56c9e6e103f3c86e8191eeb)
(k 0xd3708ea6babc839a61c26d3acd3589e423de67598e6b9fe738e18184dcea75ace8b89591f43709b49514370b5deab3))
(b 106
(k 0x4742060686a32949391193ad94d742c40e9e8cc75ea5341441e7213973c151d8da1e6b98c3d5ba559ae733ac36a5e409e21d6814150b29cf534d0e0f5709ac5961edd34cff414dee3)
(k 0x7a9c2e308db850f29d0571a329d1d4e70e71e4d3319ea0599bd0b35b84d329dc641cf308db85ce698f7033ad4699)))
(b 98
(k 0x6f05f49841e0a5324d0946d6281033c24e73ac755895a1d6b1499cc589ea87a1285ab28b858a4c812a40f26f579529f81859ac4a9425e2d518545e1243962308e682926ab)
(b 80
(b 106
(b 180
(k 0x1bc2a455109663994649b84870ee279466f9a63092c1583e2795e699169f06f2ae123194e8e93d3d50d3c4ff485aa67)
(k 0x3d616b349c9f28d051b4eb0ff33a0a75b4c1379ccc49f51dfe27d39819e275b7c2aeb278a128ea0a1570b24d1d819d615709474933adeb0f0933994643d598192a55a124c4e143c751844b28dab07))
(k 0x38499224812349527ca72ac709326b9023784e606e54fa5230aa4a3))
(b 188
(b 106
(k 0x2043d60e549be87a0a78d0c6f9ce78a0a8495275a1e55cbc4166e86a0e2bab3c1d0f255aa7590b50c937a88394d0f8183aacd56550da33a063d8964f9d6468b32354e2d6aece60b1b)
(k 0x7b1bca32bc4b2b4a70288f2a96aa369f21c27c663b8ce378d546d664a95a39a4c24c95549664490eab))
(b 197
(k 0x2ccd32a51b27c819665795ad528c35d6656a4c24e2e38902ab143879be859fe8284e60e87b5529484a34248e40c9f24c4b414a31ce36b1)
(k 0x3555e6e89a6995a990ab728726e8c2519a6a91d48aa4e384754760e699d62646d234eb8d95ab1))))))))))⟩,
⟨(b 162
(b 151
(b 146
(k 0xa7a8297c650b4744b6328299e8392b51d3d33cc72ba4b91648cb4d341f367a9c42a71945a6a8e82ed4d496785060a30c0ccb4d4812aeba495197ab644b4f530922679055053541d1d494f5524ab23)
(b 167
(k 0x102cb0db031cc8a8e65594a40aba5c55b51547818c440d9610396abb414dd1d4c4ae28f85575516b4fd594e64b)
(b 181
(k 0x254d44ad729a895bc5352e72e9b9849a972a318f5ca0e9aa5b1320523)
(b 188
(k 0x4c5172d4f5075153517333e5ab4a8afd2cab9822cba854dc7340cd928ebaa2c644647153f369ba6a6c92fb9c54a2a8eb2a3281aa29a96fa09fb251194d6ae8b907a09154d53da9a8ef5)
(k 0x2d33d4c4fd4d457527255245a63281a5a44d37464a353e2a22d155750332ccf92d1cf514f8c919525935a5515153545949679e2898f18389acdc55a6a41cf5134962a5c515465352329acf5eab7)))))
(b 123
(b 146
(b 60
(k 0x8e9ac278ee4395c43a06788e6919233d51e9316b43a0665882d4d2f5ad8791a044751eb68864d5233c48b23d412b894bd531504f14988b20d413d491a0415d167aa3d965d)
(k 0x65a551d24c32c6a2252f228a7a3aa0a5ecb4d5472ea166d23a78a6aa0a164084a6af6d42c526ff5353d472ea06b3))
(k 0x1236121e25b0f4a4eb5052695a0ab9c0c216599a4810f4b929606488fd89a3ab710208f87906892de6205595a3a1525e949750ba7a0a23a8f89847c755f2cd0f4b57342cb91c606cb))
(b 137
(k 0x1312328295e49a5a5ba0f030a7d1e328e8b1bf50359481c75232de624ad6348d1d40e82d5)
(b 95
(b 159
(k 0x157b7cd5c282cc433966932442469aa0acad51039aa9a759e2b7027c0c5d48d3521cc249a531d04d4bb573acb74590a23261d950b24d22cb)
(b 131
(k 0x4750d42c78a3a8596e48cc413e3b2905d27ede05545975c28796e15d2ed952319)
(k 0x1e28eb84c7414cb2dc2bab7b866281a2a83956408c3498c3204d341c2e91e379028b658618ce8aa0e5d24ca52056f19)))
(b 172
(k 0xb79bcc5451ea6a96e55d3c4c63a8c8f54661e75c0c197318ea929aa7a949312acb714f246ca52d5353d49504e2aba2c2df65988a5dbd4f41d49283574595632e1)
(b 179
(b 60
(b 146
(k 0x2aeb5a93292af35127470aba2d96a6a6aa3d941974b458d682ad72f16d4bd57a5b0e2afa387a07530cba59b2a4a0f4115d51531abacb23)
(k 0x15753d65cdaa6b5cad4751451ede98a1ed33ad0515f87aa682a6aa3a831315babad691a82a7abea9a0b03))
(k 0x8b65c4d45355153d52d41c83a8e42c0d4908ba38ce7aa1e82b4c294f5b2840d944d23cb740d4145a0ee1))
(k 0x1032dc988628ea4a475ea5bb4c54e1e63aca979a6a0a5aa4a0ee1)))))))
(b 176
(b 144
(b 163
(k 0x4e42745a4c8bb774ec259ca189a604f30d951152a764ecdd2520a8882aadce7354610615285a4a8aad3c58584d6932dc8316e8f2ac83b56122148b24d8f47)
(k 0x23a930b7a7f474d4ba9db0e4cb9cb29324e9568e9d7052947392694a3aff3942960a8485d5b9ca3593a2132b4c53f4455d49bc44d4d9529d6a0a7672a7f03))
(b 151
(b 90
(k 0x30f094153f4bcf128e7ebfce1)
(b 96
(k 0xff34adc4ee7f0540d5f474e1)
(k 0x99358bb4727f5f5054f2540ba552e4a53893faf89529532613fc40d9f41f369b93205d7898e83a77472952f40ede282fd41ca52dc4cc170e05d1c96f4727d2b141574af054767e85)))
(b 123
(k 0x424fd0415e2cb2b95652a15033850f12684a0a39956529d62ada57ea44498724a90e9d86b254871687b214871b48a9d)
(b 95
(k 0x9fc44eb425050391b65e2448f354ba8e9262130f414b7474934ea0e52bc44453a3690a6ca0b03)
(b 179
(k 0x11681c3c45b4afd415393ad0910fa99fa81a751514749a827ec1c13a5bc3d05b2a22386067591162cd37ea4a1fb4757e0e55)
(k 0x69bfc9d355073ac8394b031226993a41c9d69561244c72582e4ca4afd))))))
(b 148
(b 166
(b 126
(k 0x9aebd7124c710a527d0aafae65bb9c4f53e929fa98a72df085a3a5719)
(k 0xa39be758c4552744f93a1fb31495be75d5d2b384b8a6a949fab9a32217113f5254653a95c3c1c96e5281cd1e56b99d6af8b8c7ceb55dbe389326c8abdce1e42dc261))
(b 163
(b 151
(k 0x16f03961ed6850c5570216de4b4e53e5b867575393bb4c9d095dbd6333aba4e8b29c9066128c1ce722bf2bab892ba52b23ef5a393a91)
(b 126
(k 0xce9acad0f244b726295830cab31496ae9c8ae24b4f30e8e4e82aadc8327e6edf)
(k 0x10f0a0a634b4895e1ed3adb14f4eb7d5113a06198d5d3b4dd45275beb7464184ce2c9064f8a3a76186ae8f93adb4896e21f3b2751951d2b232a393e95d3dbed5)))
(b 159
(b 151
(k 0x22e8344420f0a8bb4c6d2750b32c9592ba3a2eafa1691)
(k 0x13187cec4246178a6265a9e88a529dc642450d6592619c6d185114652b2ddaa4283eceda6a7875d94c31de1213a6f175410e4932944530c770a9cd61ea09266d70a6c43e7a98a6e6aa9f0b))
(k 0x13148a1e94b54cb2dcd305bcecd387a9e98c64df39c16ee151d154e4b2a6e322730d6d89ccad3d3849d738a98ae8323cab275bf09))))
(b 134
(b 166
(b 66
(k 0x20b3b53d5356c39d66879268e8599a4455bd5d0b02aa4c6f59a0e9aa3a213074ed3554e16e1)
(k 0xb332ce10708c5071547d1a5666f90b6f276369beadae70f0815b9663489a3e9be2a62d1358799e452e4da43d1939d0532c81049b7cd242877409eab709336b84ab57))
(b 146
(k 0x15d2deae9cd39294812ac4d536a0aa68e8a3a6a8eacd3b6794a27f9b2cdcef5)
(b 151
(k 0x3b8910a3a4512772ae9d984a37ea2ae942d110b358c61748610aee1d3f74a1547245572ce7705)
(k 0x3d46d37c61244245d24da3289042c167627735425194750b7aa9e0a7c2cab314ec558eecf117c5aaea7b7dfab712f82a3285a1e4d56347467ced0b53deacb))))
(b 190
(b 126
(k 0x953f4ff4450941d0511121d357fa0e9b10a2e9c291a227894757d7348e0e8aa121e28b2dd1d275397f94ae7)
(b 96
(b 85
(k 0xff87c74fd2447fc14eb21ee101ab9e0b0b)
(b 99
(k 0x2dc7b1bc8147448dfe5ba0e51037a047b82b2ce1)
(k 0x2de1e708f6488e2f139c3790229996388f7053f41974155d3f8292287c2c41eaa82a167e9fe18a1e0e782c8cfd10d4d9ce474b73859ef12592341cf13fc82a4670a1e859167e6b)))
(b 90
(k 0x11274bf50510542b9ccb0ab5b9970b0b939c9332cd61cc5d48cb936d1d4490e52bfcb5a467385d48d3526ce7295e2e1)
(k 0x12adc9532ca30ba89232e113b32c8967a6a8c9aa09665a0a3b9ac2ea773f28dce85))))
(b 197
(b 92
(b 159
(k 0x67add1909faae128ea6a9d34c34e8e9b922e7091888e2878f61534ec3c771b49167a0ae1)
(k 0x19f3f2442759e2ac3cd3444df0e79fa3267a161ce73708811bc7137c9bafe87aaf0b4ec1451e760ee47adccb354c210b45ed73f55d3b4e873a65176991930e91a7e9594ae7275c307))
(b 99
(b 166
(k 0x4524c1c4813fd3a598da4291d24c812ae7d0b1568592606d1c49e7b24c0b305ad9bd3a25)
(k 0x55e328aa7295a3ae7212eb147849965b9ce04ba988a9d174818ebfc2e9a665a167096e8e873b4ce14087b20448dce8ea22659bd3b05))
(k 0x19ee102799c81739be8c93f0704ea4dce65a3a94902ff3ac739022ea3a6fa7705093678e26a93623a9d1847754dcef5022c753a699664288540887a752703070975661ce7a93c5940c814e9230b)))
(b 99
(k 0x8ea22eb0598e9a65bbfce12162770b48cb6b86cabe9a63a63a88c14889b667a329aa162630b144ab4d5195b972fd)
(b 85
(k 0x94a17574153f48c82867465573ad4f7a9fecb030c760e0aadf36c9d42dfa42b54475fe465ea0ba55464717eb4c19ef52ea3a91a2e758cf8385d4660a4a616e1)
(b 146
(k 0x24b353c50509124dea4e902cf2470b)
(k 0x8ba449f9aa6590b35563488e4df0fd4892685a0a6f8db3f525414f520e9dc2d6e611ea1e30f5b8b2489d619eb77e9be13f40c251d8285baacd532d1d06f2fc153185a740badf7ea12829ead3)))))))))),
(b 166
(b 167
(b 175
(b 172
(k 0x1dd7f2d49d311475fd752908ca5d5d28d925b98157496ae2baaaaa8a2d7f3f)
(b 100
(k 0x2dcbf55d370a9c6d2737a6a9ba049ca36a9)
(b 208
(k 0x4fb04b51164b952c926a4b92c872fc16a34a36aeafc9b459526f17e304bf9caae5a99296a4e7f8697793d4e45c67abaababeafe3681)
(k 0xad9ff3f45c558df1b0c94b8e65591b5a822d829b37877d0c9f9375b0c9aea731b40d94bf))))
(b 180
(b 161
(k 0x12e3b67a0427353ba9fa37a2ca31654fd9e9c9437e8ab4e4872a6a6c906f21d5d40916197a9a04a99ca948594351c5190e9cd4d3f25d024fc0ef7196a72aeafb532629cbf516bf)
(b 119
(k 0x21654a6cfd274cf1ccbf2ea59ca5155420675faaccf9e98281)
(b 126
(k 0x51cc97ea8c295fab72a4bb25c2596e3b9525d93e9b1fa788fd4b46f40a8ebf)
(b 98
(k 0x13f0b2fc27365324bf2c95d54e8e9f8aecf4b39fa8ccb52985a2c4f812eea8b5a89f1bd3632b0b5f4fd3c57e6d0e1a9abe16acf2dc5ba6eca136b704b5ab3c54e7a96afeae81)
(k 0xc926c45afc20686fd2a433c962c9c22d53e54d4c67aa67e837aa68b25cfd5f95277)))))
(b 172
k0
(b 195
(k 0x10e4fa84d31fac726c27d82204a51bd427e8ada335d699fe7cad496aa67c94a3e5fa788285672349d470a537a6b5b45cef3fd02bf)
(k 0x45be47734c40b1cab26c504ee0eea57c8da6998e7e896acd1749d5b34d1912ec13bd02bf)))))
(b 97
(b 120
(k 0xfaff30440a72f1295533f429626fb0738c89b0d24b9ce5a558a1b051b4dca528622294ef26da6236815c4792ad8f15125b2a528c84664b474f65a4fc9eabb4749e230b)
(b 110
(k 0x2373941c1173fa388b14cd526c1f54640a95a655c5452becfd08cbf5115ba0f0b)
(k 0x34b04772842ad467ea52c734c85a0288a522731b379569b050c55164b99678a161dca13c4fb5b9a6236a3425294e492a52fd3ed8ea5)))
(b 157
(b 195
(k 0x22cc90a55b8de69a6a6499e499771b0471dd4a0eecf34d35409174d55d49976bf)
(k 0x12d7096e9fa2e84a0e5ad0c17f2daea6a498b7839a663cbc22d7e4d94a638e667926575193e50726c934256e116c931c4bb3c9327a05f45d74932747396a7e63afdc31b))
(b 162
(k 0x7c94263a949abbc2babf2d64a80aa70b41c41e1620f193e57e22e024d4934b4c712d45a4e63bf4f992adc31e2a859190f985d753554d7e3e50948d1944d5364a0e117194d422df35d31d1541d4ae1)
(b 102
(k 0x27b1b3e50731cb311b31d02a508d9bd970b24c4f602b7)
(b 146
(k 0x15d98a22a3a8292c6c23683dc55d5f99667cb52954427a96c6d5d5fc0515)
(k 0x19ea112fb8a4a80be4a3c4433ece11930afe8e93a5eaacb428f2d5fc1c4457e7e83e64efd14c9b4464a5354727b2d49632b7)))))))
(b 162
(b 110
(b 168
(k 0x48c9f2dd051756b14f6bc2cff2b54303ba956e85982246c142ca54f8891b44d23c5d1a4591e5af2f)
(b 161
(k 0x1af5d6096e8ec8cff0a8a42ff8ecbc51e924952f5688b5ba7e495ae8eaa70b)
(k 0x8b4de3a8ccbd4748c4f8fa478b28e9e30b25e5b93e22d564d91ed7123829aea9a5e7795a7f96e898bf0fcf132e1677076c4cff2048d54e8e292d74750591a02156b748c5921cf147616a1)))
(b 190
(b 103
(k 0xad27cbf40456a02a896e8ebe49b2a48941c1553e4d8e65f88aa5301489c2c735c93)
(b 131
(k 0x3f516539364b99e498ef2d4acc132c1cd7e85a028ebe4d709f9099e969fa1e57e8ec1c3249f85825679769be2a67a3ac7)
(b 89
(k 0x34c1c41d3754c8b76adcbb335293e406945d4c79969537ca2a9ba0ebf)
(k 0x2332d4549f28f074ac6399e4b9267ea924fca4d7083addda143439c2a542d2b63848b1ce1524f925c9341d7e32c19e5943a0239b1c9b24e5227b0b3052b2fcb741cd7474934666e81))))
(b 155
(b 131
(k 0x1139fd1d232a451d2224ca995a869fc5c18e693c992ab99e54c2c4ae2a909fa1a6164fe4707)
(b 89
(k 0xa148d374b52954c5d91254a4c54d234b56e5d99669)
(k 0x2becd0a5919fa3f616a49a44d58e4f9fa4995a4ba93292329ba0e8b97f224509133745ebe31d2945d3742d5220b294650742c91a166945e7e81)))
(b 165
(k 0x96bf5355242baabc8d2d9b9c28145c3e64685896d4cd254a3c2462e3246985b542458e3e8859f49154896c5d1544c27ea67ec8c5253e9fa5b0b35cd2ab)
(k 0x13718e859f28153c8f17f4dd0228e79478691e4916a953105919a51741e86bf13f91a169b92b2a53722aa9a173f4092344c226472b3fcab9530b6a88b50d56c9)))))
(b 178
(b 126
(b 167
(k 0x14b074e4cd4a42fe867faae76a02296bf52a043a837a734b3fd7e8899a52a742dd2a4e9764d93e137113c44a9e23b936bf409531b)
(k 0x257011396393e4dca4ef4250751c4e9768497e1294fb1e027799b150ff4449f9b848a54ef3fc595fa522dcbf24511294ff1ce36f1))
(b 122
(k 0x559cd2f42c55b54c73f43494263ca44f50b978aa4a9660a922daa24a7cd277834d7c3fe0e7092685a333f53c4a4b285cbce6ed)
(b 134
(k 0x17e80c2ced3c44f602789a4ab0f15fa366ba4d050ed8597e67a8e8a82628b5fc6d3955c8726ca582a5278a84276ca8a952789565f9da294ab0e655c6d292760b11)
(b 168
(k 0x60d0ca542cd5444d7040a2aed9f9ae52a1623d3d3054f5497f1b)
(k 0x31e368ac2d2d44418f374e54b2961229e54b1d2d8da26a192b46e22f135c17eb2936a4cfe3613d40c6d1554e2252c14949394a5154ac5b982d7889765fa165bd3f5088a93a94a7c4894a55aa58f01)))))
(b 146
(b 172
(b 190
(k 0x5151123288c6d15484446368aa52aba8a90bb43666e95a36ae85748e9f63adf0115617f310bf45d25014a4c7546368aa8af9)
(b 180
(k 0xcf22d5c31e6eb7a327ca8e5daa43e55d5fa929ba02d916fa4aba0e7497ca42678679cca9839e34f)
(k 0xaba94f141c2a66e909aa48d6f4ae0e4ebb43e52b55d6f1a6bebfaa6293294ad21a79b255d7f53d075bd2d3666f01)))
(b 168
(k 0x20a76c6ca553c2a63652abed7334bf0792a4737697e558734545953c99102768faa98dd1d01)
(b 180
(b 167
(k 0x55d5d0bbc44f940cfc324bf5beba0d31d1cc639f26094264a067e4cd1c51e5a5498e889024482067ac755d2328e8ebe464577aec467f53)
(k 0x445150b7979528ac05232226ba46a3be4a38aec456f97952a7a7ef1))
(k 0x88a43094552935d01))))
(b 134
(b 172
(b 175
(k 0x2368b4dcab12739a421988eae90555adcb315d51cad49c24eab45c151d8d82ae0a8b9b9e2bf0aec156e24ea3a0b1b54d370615bcfd16b5)
(b 161
(k 0x1154940ada4cb4f1979aebea8aa9ad5292953f2530105265a8b5b8ab262a492b27829276ba3a0a48c4aa8b35ca30734a88ccb53d494658ef4945afe8f1b)
(k 0xf15f9ccab03baca47bb5015b89bc94116ab82c6cf15f83b516b70dad73bcf14056aa109fa39dea28a4cdc9b24d2997a0a17e9b93643abf0532c508458ef052857e49d1d2f8d92f4de032d)))
(k 0x223092220ee22b36b5aa64fd1cab476368096b0516a78a023e65e499fa16aa106bc6d215aa7ef924e8f13))
(b 176
k0
(b 126
(b 190
(k 0x2d4f11673352a5295223cbf2d5e3073f5290914784e5531b55529081cdc75e216e8f19c22d6a39ab52b668eaff)
(k 0x8d8d8eb053c4b53f44460a119baac29ec16363aa57235ad293355319aff11bada8ea19da3aa56669ff27))
(b 190
(b 168
(k 0x95cdd6f085955aa9b9fe4e92aed1475ba165682acba89164872642aa3c8b6ba96b5)
(k 0x354354fa7ca53015142b652a2a6eed13e889f25b9aeb5096c74f91cd9211d479f32d0fc775a9da102c91cc8b2aca72748f1615b94e4f956b588926ff))
(k 0x1330b0639e4ab85b24893fc4e4ba7f90741492be4d7859deb5)))))))))⟩⟩⟩,
⟨⟨⟨(b 146
(b 171
(b 182
(b 205
(k 0xa16b9535152cf93747d95e54a966ed0c1af537d93e4ea0677c64215f7270dd5492225e912a5ae62a4e2ca91274b12a696f30912495a5883717c9b409e24e91a8790acf)
(k 0x1714a4579624098678a5341246a987aa6c48d524690aaf8e88d2bc9b1224dac68231e534308d6b89b4f9e252e532f1ea7ca5e81afa4faf6939e725))
(b 161
(k 0x8d97854c8df662d35152c453d5313f679e74d1ce3695833d9b4d97bc4c30a7c6d9ea1817df6cf50e5e61a4e49cfb4fc83287255498b29)
(b 105
(k 0x142fb3cc58b34c540c3ccfb8e98a528de063b2a3c832748da6aa410af31ee3a9798a7791a9f27e999e69581ee3a3791aa93349f8d866d365ef1)
(b 119
(b 157
(k 0x17d1a428f6399371b2462347b2041ecc29b8daa467c3c13b5350636f31424d93a679032f)
(k 0x23a66a5ea689c3b0e74f63ab2a820d6f3a6b5c7389681936a6a7c39e5e819e6a0b0c2a58677a5e8792f33ca92f55727e97d0d277d8cd2a4dd274bd33e0729))
(k 0xa5cbc9f0c32f65e6293efb2051b1ce62a46938fb3c61e0e7b29def11198a86b525ae398da3faaefb978c3818789ed251f69156552a1)))))
(b 166
(b 159
(k 0xcf11d4559e8cb348b28241ab2a69ce287252bd1d2851f8cbecc311b46a864590a639424da3e2858611f7dd0d3305d2f9368fa4b1b43d5329)
(b 151
(k 0x4594294c64c75449f30ccd4cc277194f542a1850e528108766cbd334955f7ca6f15)
(k 0x7da8286a6692b542a5ab153e4102cf355438d8f93562a869ba8fca50f14d27ca92f6369f8a122c22e82af14d7c9624695ecf7da1f19)))
(b 162
(b 179
(b 182
(k 0x2a34127d1b045dd53ea899f2f4a419d3e2d869678e69390a8795f4d)
(k 0xf3204c51254593ea694a122a927c8b08b929ce4fcbecaa133c2a682a4a3a25e8d23aa943eca5298aaf1238d89fc9652af98a48d2912954bd69aa08aeb9d934954d545534a65ef9))
(k 0x29446d433e68224b0f50e528ebd4a34343ce3a1418f95f5186a869385053654a851d11a8eabe2a63b5418f1d54862652f95051d4c62acf12f92a3691a7a0cf39a5243a4b2f2a4c5475f2e7))
(b 174
(k 0x696bbcc475ae534c72351f49ccf94a328abd52f0236a3296395e8f93b54d3f5255f4a51d1432f58632f1)
(k 0x252aba7e34a7679c6c94848b348173a4261cbcc55051f19a7785063f1b78a529293b7ac34c7)))))
(b 131
(b 122
(b 105
(k 0x2c4c68f25c99018d3303849f67522c133278d9de1d47d799f6d7018cc31d5494a83035cb5424c8ea152fd11d58bcc490927da122e947033e9de9f)
(b 161
(k 0x9ae74251b3f53b21d1f046bee328a92f535223acad032167d823c8167d363e458a6c66068a8679fca325c7521c73a2c67a2a93a465ead1f68199e92a42a58ad2451b938547132f12e2b1d)
(b 98
(k 0xd278c2c47ca98da1248a6e6fbf51508dd3d1f34a4e174252a4690e65e58bec568aa33ade9991993a3a15a8b4a51d8d89f8aa1303)
(b 119
(k 0x127094c9d5243c6d1f0f38d9e2939fb0b3bc3f53e949e30d2368e95a77c0c1f53e4b8ea568fe1ec7f17d4d2359e1e69927cfb3c5af09)
(k 0x7da450315497aaaa390692c549f04897e3a77a4a8b01227597e2de69fa76919ded708f849ae7ea32958ce548a6c25194891a237033bcf108f84a1b4f3f448896ba90e77c64d31f)))))
(b 162
(b 98
(b 190
(k 0x5752949c1764e81aa47789a8a842c9c8ad73c4938922c8d24890a3f86749c911fc9a2bc5542ca91fd2781a7c10e5d2c8596c71934952468694dc852b6068b)
(b 205
(k 0x3141513389e4e78a04e943caf0672e95ea908c9b4aa11afd48549339520d72d57a7c4651f4d91aa7abe859ce7890b87b5c2e96212d4f3bd1f3490221e4b234591fcad114e72a6068b)
(b 185
(k 0x45628722b8b25891ad706713a2a811158195e93aa434a3a589fa7385c4ba592b60640a2c42e1e7e90242c554a58a54927464e742ca9456069f)
(k 0x4dc3c8d49ce70b2a2d2d8ca3a8ac0c3905d9395ea9))))
(b 102
(k 0x103047ac4b26290640e3e6949c7123a2d8d22e84617d223890e4558a21d06f926c4d93e41a5246aba87b1c3e91a0fd589f53e309160d261418e2af)
(b 106
(k 0xae1e4fa2c811c51f2b40cf2512c8740836ab47d458e2f902a9f4814f91ac735c029819f53e348ca6b936468e2af)
(k 0xf9116b19a49f1274093e6b8fa26c6d14d479368fb5c2064e739e6a1a7d0ac531caf))))
(b 158
(b 106
(k 0x15e63aa442d530f12c75244c50698d94e8a936639e29f)
(k 0x13b2705364f1d7498a08f7ea1b4d1f5376ba1e78a641a4c2879ae62831c834ca1f4d3164e4faa46b90a35c69849fe86a1e8a9523a49d3bc9f26e3e1cea6ba5f291))
(b 166
(b 102
(k 0x8b1648abe50f16c0ba9f2c48230abc49d3e4191a27d0230b1c49dba95a664ae366fa2a62c7c46e3a08adbcbb1b49d094f98a13e5d1a41169f2eca46d4561ea1)
(k 0x10f2b41f425a193eabc6747e1640a7cc53a4454da43c56a8e97a4e9592f5c55787c2d16024955253ec2d1f24a674544b61673894c3cfe84cbc22e1e24a4e84a2a92c653ea1))
(b 118
(k 0xfe7ca84ef01b4453fb5c36bc5152aea926d4238c3c853a4ff0fe424879e2409d27fa68be43a4a07f77a84b104d4fa06161229f3a4ff4d8285fb272749b2c5531f)
(k 0x4ae169f116548fa25a8ca570b232d7a6ac2fd495151fa85a32f1))))))
(b 132
(b 162
(b 106
(k 0x286ad11aaf42cc539c4dd1f46c92568fd1a61ea1)
(b 151
(k 0x19aef21224f2d62a9e308d2aba1481097a359a8d902c726e93a9e29e391a4ef2e693a9e24a56779d29b9365ea1)
(k 0x10a0b27f50c24cf047c250a488b1c252747d0f509e667b2c122690698791a95a3ea1314818499eef)))
(b 158
(k 0x1190cd739ea9095f0b49c136368f93a46e4e66bf50f08d1842769a57a652f39e4e11ac72a4ad20c8f27c7d2bd9a29a24b455865e85cb428e69a6a5f1f46d22234af12d73a4e4693e8523d7b09)
(b 174
(k 0x2a70b3d5de5489d1fc6d7ea848594e07fa8c25de78af4cf08ca8457942f18488d47dea063a6a3c8c88f2369aaba85fab1)
(k 0x3152f3c54f4dce93bd1d465154351b3d44641331da1b349b23612678b1315ea93a2a5490b14d84c9cf54eccd4651b7e9d31f))))
(b 141
(b 102
(b 166
(k 0x25ae747cf94350f050a7d2996a3a87ac27cbf51518e50a5e95a86b0a5a629364f8cb184bd2c48d57c24cf)
(k 0x14d7eca63e979d2739eac50f54b4cf246168a82c58aaf3e4c724612f3074abd2584a5e5099e94850d346947dfb0f))
(b 152
(k 0x81286126399e4cc0c9111d8497a73a8e4593e81a5ef3048bcca1849eac5)
(k 0x96b3c29b0f7ea84913e450a160b1a697a26d42b0c0c2c63e5ebce1277a4212d9b98b4d435434c4f3040d4248c2e9aa18a6ac5e646c7dfa9f)))
(b 122
(k 0x4761658b3c2530b1d5214542a31925c759ef9096bce3a858c2548ea7dbf449de629a489fc834749f2be3e256f997953090475f2859a65e93942e7)
(b 162
(k 0x8ab9d0a7c95ec51cea933cc7045bf4d22129f5790963ac4a109f5791e7c95a4890a8f9021f273c9cfd62867549191cc27e0687a3a7395295bf493c25434d)
(k 0x8b7e9e30b33d153bc47dde939ce24ea17eb14f9046d62fd33de261bcc252c74f9f28a9e662846d16fd1fa8da3273a7d4207d4fac51f2855303))))))),
(b 131
(b 112
(b 158
(k 0x3fca930e9faae1fe7958c1c335269b8e2ab8fd5b8592246b3344dd66ab9527d2553f1b1caa3a2e43926ab912d7)
(b 137
(k 0x2da1e8da4c8e93e358fa1f51b0fa8d96c6b49bfd092ac0e58796d268ea3703109698719988ed1d574bd1783847cd69f23c938d84992c7d0b698a6ea1e05514744c56290a6e97d561efd)
(k 0x2570335c51d37a8c6d1707fa7c99358c63fd033d45b4391e5584396e55d44d72b4770711f6a29f7e881b94d757cff3e526a9)))
(b 121
(b 158
(k 0x2cd1b2363ad0ca749d2d02c4e67d1d8ce5589629912238ee1e4b324c992a51735a7c2ce0e2cc938db843888724c95549c28b91a599174f51337d32d7)
(b 172
(k 0x879fe84a378541d2d43549484a6921aaaca86a36f5256143a8d261e8e9aef9)
(k 0x10f3d4ff11d4384aac4873593e559033e526a9066a2e89518469746f58a2643856a8cb1476061c527474ff40ccd24df2df)))
(b 122
(b 91
(b 144
(k 0x13a4aa7c568d68d8d2ff10fc089e3193e8d8faaabf458d3f8aa4e9ca52f9)
(k 0x1c9f49d12d4e8c70b1d46d214b303ea7c754e83ea7c755990af32b436a0e4e87fab4956990a43cf33fd6606b4e9647d21636db))
(b 97
(b 158
(k 0xaa771d4b314383a369fa54850b128c958390a2772f6f9ca0e4b3124df154e5216367d)
(k 0xaa892b4712150b06f3ec0c3920e3e859c3d071dd096d83ea74552ce160f3374bc3ccad4307995a8696a366b15642ce555559159f5befd))
(k 0x1433e9bc7329ca32848f12c8925c538fa37a641517eb7e1e969b6a1a4e83a067989092c9515147bf56e70856bf4f34ca1c1be8f5b9660e4fd1bd4340e1eab)))
(b 91
k0
(b 111
(b 97
(k 0xf2771749d04354a34752141dc872c48e156f3152fd35a2446cb27ea547290a033a2456df2150b7e8f2a1)
(k 0x1dc96a42a8acaa482ad0d49858a8a3c630a19165a6f9ddfa870fc36d123386b2c495478714bd0e319faab))
(b 97
(k 0xac9f5beb11ca9390a0fab112d7290a8da85176f81adcb5128d0985c0c1531b41d0bcc885c6e4287a2e9383bcb42562e96b7e12fd1be4c85d5491a4292af3)
(k 0x37df246872449e670946509bc22ef337a64ad0d7799fa858391436fa1e7aa0e6f484fd5895a872a421c8d338ea318b341dc27e844bcdaeab)))))))
(b 103
(b 91
(b 111
(k 0x1d48d17c1b5627c9b23485354a54df1b67c9b2891b6bca62b08b6299be7c8ce439c4369be5891a2a84396c5311b7899cdb17d528f)
(b 118
(k 0xf32a4711045550cb93341c66b3e5be93a243ce12878e26d84ec252d938acc24dd365be7d)
(k 0x1c2a91f48901b6fd36ac61e0b26d3851b1d4d74eaecb30389b4a9879ae79ae407d1ca749550e1e799b65c966cd)))
(b 163
(b 111
(k 0x8b0e24b579285162d8cea88baa860a475247b18c0e31b4a9424e9125f0df45a3c449524f9424792a428c63cc638f8be6b)
(b 141
(k 0x87952db1054ea4e6b91a54aecdf2841ad124389bc3d0749cfa8f8c6096db47b14b3)
(k 0x146cd6f9e65cc25312eca90475192a81a0a5da266ba746fa0683a268f8be1731b43d2d2b222a5b27359754b4a32cd4b35d07043ba8e71b22e6227c7b38cf14b4b984ac44cea282a065c97659a42f9)))
(b 118
(b 96
(k 0x3a9ac851645f2ec0ab0f49dbe8918c1bb0b41652719c2939e60b17c8d70b41d273cc79b66127d)
(k 0x2aa5c6d11ea927cd71a46f952a12e42c5526f90e508ea709966b9f4212f13e53749dbe30a24225e622a3e045349c51f6f9b685))
(b 172
(b 111
(k 0xcd284525ea9522c8f2a41ed1e969b309)
(b 121
(k 0x147053693a358eaa10677aa541eb0928e1e7193e6b9c21470338e0a7d)
(k 0x21f052a4d7384f90dd509520f936c3cb32a49f08d84a0a319464f9f562c704f9c27d598e24c9424a8424fa4a94643c3c9f3853acd)))
(b 190
(k 0x32de2a12c4b90a387c9d432267c84fe36f184a4ea941c425628986b5b9b2334b17f9ba31df2df36c659ae5c93a7099a2247333471234d7214a918d6ef3)
(b 73
(k 0x1293d4f909eacdc24e93e989f2f3095659ba948a63198e1f4c784aa413f09375036386e9f46b28d966c9f2df)
(k 0x374b73e41ad6e63a0a5d9cc35a0e039709ade682b8c46d527a8df819f28388dac44b09f639726b365e709)))))))
(b 111
(b 180
(b 91
(k 0x2f17c1c5769d2e485234a914c89019bc6f23ccf5a49fa8f)
(k 0x1ade6589eb392e4cb42d0323c1628f274f6238d6318471ad034fc2410b58bcc8d286927308e50972479529389510e9d2249f2840e29f3588e469cc154ee788c254a3d62fd))
(b 159
(k 0x39d24f121c5250e6332c36cf709063849a6fd2c29089f8cc9d1ce92849fa93)
(b 166
(k 0x9f4e4732ec1a6bb988a62aa126f93a930df1ad1e5ca0a3193a1090f9aca14f926fd)
(b 194
(k 0x484f1212a4bcd0b414bb21231bf4930c5a491a4992a23a161430f1424f92a46b7c937e9cc12f7f9ee121e7093c50f42d2616596a1c8b48509544f124dfa8f)
(k 0xf35241e6129f3c4cb21cbb0f336a5a939b66fa127f8be93)))))
(b 119
(b 75
(k 0x8d3a9bcf110f41616258c6789be4c46f91add25437e52f93ccdeb1086a24f16f9ea83a4e79b1442e6e79a360faba3c48d40d0b3e4f33d4de08b7fb7d073c61acb)
(b 159
(k 0x46c24548964391a5382a5ba6f42c475650d6594c358766294e23b4329c8d3e56263)
(k 0x236b11628d94efd3c4cb3750b41cf309937a3a198866593eac83e886588a66f8481ac8e992c50d51851c3c8d46c6fa365491ab17e86f4a4a327c13f852248537c247703)))
(b 99
(b 163
(b 96
(k 0x2344c52742e1e1326f50c878295a131298f67d12a2a9667fa06799ad0d4fb3450e6e938aa28697b7c428ea3c99a478ee3dc9ec2c5)
(k 0x93aed0d3cd0b314438599ad3e4995a2850d1ad8a5d9cc319265d9728f))
(k 0x84b14b932c18b434dccb3347d4753a314b12e4a7868932e4cb8dbcc435be9ba16949968d85da3446d9b0b4750d37e0705))
(b 147
(b 91
(k 0x215e654cfc65acc939531b0b14348d62a527aa365990b46c8d49d76659cc2a63666a4e84966236f349d766fa3c84a4e569964a8e247a365987d46cb31c4753fd9a6c87a9b4f32cd769d)
(k 0x98ac4e11ad1d29ccd37c4749239b2c8f23a8d932939ba29cf344c54a3d095c835bf51d1cce129cdd41449d3a709bb0d06d8594e70a4ef54a58a28435aaa37bd5714a55d1cd967b))
(b 47
(k 0x1096da4e5d96450d9a69a4ead32ca908da54b379952e1084955b6728a943d278590a49de6c5)
(b 89
(k 0x90ea416ce26696662977614f436dfa5d8c678a7a6b4a46d99a334d32ee1e4246d34d8b49)
(k 0x3f4a746c3355a93a86859e68d84ab4d764696665d243c90a69966176cd6d9ac0952ecbe15964d91f47b18e9246ccd1f4c532cd32cca60798d58a7d46cd30db27aeca92ccd69d)))))))))⟩,
⟨(b 160
(b 132
(b 174
(k 0xfd4644753676a4e7e96e889944d56e889fa73047736b78c9468f11662936d509b6787f26c8f4f4733566a7d85956f7526cfb47632f5)
(b 134
(k 0x94c447323d1705bc7dfa88a329d9da2ca8fbf4bd2e517445cf1b09fa6d1b4ee220aa9b24acf4653b2e626f5)
(k 0x8ca963897a479fa9bb14991378899a7ea3667c7c0da734ca3e3499e54c5c39e2e8f99e90a6e8d9fa26e8905cb54e34f48c9bc7e32fb)))
(b 137
(k 0x244eb125739b26796eef434fd354505fa768bb73a224d9194456e6ac6c4a5da11930522d54589a9f4ed5b936236b73f4914a4d588c3c16f0f8c9e29a844c5519495ce282cf39d252bdfafb)
(b 162
(b 131
(k 0xa099b1948446516579eaa0b05273149b31c23eb94a6328798efd3c4879fa9290347d3f43e3a8aa4229e87a3281a3e8b48436a6caf94b3c9ea3a8c912909fa23e81b3cfd25e4ae7)
(b 141
(k 0xd181b3c7f2a54149c2ee860fb4f9aac24da1af515e5bac26791e68bf42525f22e4a7e9a29ea6e1c48f3f63a19f2b47d3d23e2ae7)
(k 0x19f1d484f1495154344a62a8ea4a23f034f489525259a8949ce32f5092c6e068f86f8ca9290a3ae7)))
(b 157
(k 0x4a4ef1115da2667a3254836c64cf2a4d387bd4ed055e2695bd57a27f11464cf4a51531dde969190cf799322ca44cd224c71544fd2a4ca8ebd18ea98db840e6cf8d812945d8522cf8792ed5)
(b 177
(k 0x77b9ca928c9126c2ae992f4da2a9469f8f24fc6d46d5248b850f34c485118787d23519699ce4d92ad5)
(b 122
(k 0xabc7d4b4b5212a52722294a3f1b)
(b 112
(b 187
(k 0x46dea67c0cd5073c0dbad31ea5e8da7ea7251a5a9fa4275952d92442bcdd7a867a32a32bd116a9da639a30f)
(k 0x7e9baf54b53f3ac79244a93547aa326a99f0f26a6e9ce6a99e54c6c79a32639da375037390f364af464917a8f331dab3d))
(k 0x47c3cfd25443db2cf314c717a4d9024692a3291e60a1e065679ea912f5b329))))))))
(b 155
(b 157
(b 174
(b 180
(k 0x18e96a33614253926c435428ca7ab70e196a766ba131112370a1694abea3a7721)
(k 0x1394ad3f4445bced3d36c3f56e63d1488a5a8ca7237e426bcdc4868a0dadf9da6ea3c3422dbe4d8e190a72a2a229dca42528b4b58ed5))
(k 0x27ee134cd709da76269ba2a9c99a445092b62e95a7e859b2df1221e73936d114fd6ea3a566897a6a9ae53c892de96af4992a4cd152aea6ac74edc31b))
(b 187
(b 174
(k 0xbd7088db1d16b29b248c2c55c55608e16397a8daa4379b2579a248ae4ab98a5e9a2968b92ecf526e36d709b758f63495e8d9229ca22db)
(k 0x136e144d0d05dc9daefd34c2a64eff1de1765eb84d98d98a7a9d66f8759647d344d92464f0b0eb5497a689a67a9df03))
(b 137
(k 0xa2c251b49413aad77a2a489be759ae9ccd50f18a8a8b76f9d6548b72eceb8d9ae1615da744f6131b0989b6aa96a7a8dc0cd587c4411651cc61e629be57a22fd)
(b 177
(k 0x38410b8dd5d3f57dc26f9a626f1b4fcdf3552779860bd4df354b935e1f114343cd220f35b86f1b4fc91709af35)
(b 132
(k 0x6f73c2513165bf9169da4e89bf53715d49e229aa427ea7e1119bc6d214fd27244f56cc2c16598abb1b3d4d5859452756516598a771b355fb0f)
(b 172
(b 87
(k 0x24ed926aa3935485c2a2a82739d71b1314fd3d889ab0f)
(k 0xa96cc6cef43c222d98da1e9f9d67acf52737ccd0c78da12779be939ea66972630575c293cd4e78d9de75a127aa1e37d093bd3f13d4c6ba93c6cf52462277))
(k 0x444d508dbf5be46cd59eb350f)))))))
(b 125
(b 132
(b 163
(k 0x12947c55e530f444911276797a484216a13b9e23291259632b787873a168faf27749d114c58d039b3dce98a2235d940e6e7a3a6293ca5b31b)
(k 0x8f46cf9237112428e9de2af213e50b7884c61f1b21e928e698ca5f675a82cf0364738b97a92a3e44c6df2778b742d1719f2555d1f16f1b7da22e7))
(b 157
(k 0x4dca4b7879297db84e70f388a528c891275ce13d87a52771b5394654167c6cfd)
(b 162
(k 0x8ca426eb3cc718f1d081908929dd366e881a36cf3852163ca426a771da323dbf492a528ea428c9223c97a23cfd40d2d4947311e8dc64aba2e8ea3eb0a3240e862f4cf47c738dca5bae7)
(k 0x8db9d1131d574b48dbf5213e5293ad15088cb53f81836ade1e27aff699226c9191115e98e67c0cf90775bbf473a064a5fa7cb6636b9))))
(b 175
(b 90
(b 159
(k 0x12b2dcdd21621eef2f50b368ee409a68d90f2dd193163ef10775ba528aa36a90bb4f61e6a9e6b90bb4fd375953d4da166286914d5746e3e8b972d7)
(k 0x3be52c546c9b9b6449babb304fd0572a46585a2a3993a1cd0f584df4dc8cc34fd78815e36bb435b6b72e41ff0f6098a8f9b67c9fa6b9e2d5))
(b 95
(b 132
(k 0x236bb3bce70376c8da19a423798a758879b28b9b5091bceb0bb1bdb28ca2f1b5ebd4d5)
(k 0x16f0f3bc305c3154a4df11b70840addbe5d97a0bd5d93a379218da1ae1354daf13ac2071b43ceb5bb6cd309484ce77087a99ceb639aa21ed53acdf6288140c9d4341961e868668f3ad6ea9))
(k 0x1b4ced92f4cd1521533f46e2a1de879b51b78b84d328cd702ac3cd35c99a46dae6fb54db08d35c635da1a6d93a13a5336cfa152f11f519234b91e2db4551eb7)))
(b 180
(b 95
(b 157
(k 0x55ce139cc728423c667aa4273a32b712135a3239873194fb36e7acf0585c2f54b5294e59ed5)
(b 187
(k 0xd9abaf51f3aca16bbd47ab1cef34cd508fc4dae3b9024aa2a77a161b4a98186bc7c6d2a503225f6cf)
(k 0x1527d9af19484c73540a1b2b5e1e868c63ba166aa0635e2af536c1f66dcc5154e52167833de6db35e1233ca90ec634f50b455eb1d23e2ecb77d9b69ca12909aee7)))
(b 163
(k 0x12b36c8b1b645a448f11f45a1e47a4ed70355d91eb7)
(k 0x43e431d25243cf19093a39a061e2e135503a0b3c4f59e77a4208f5dc25e2869f6818e6b708aaa4fb7097248916879b285848c66525b84667acf235e2f5)))
(k 0xc11ae8ea06a0b3c7b04d99df64ba5245972a4a1a8abd52107dbd5aafd)))))),
(b 106
(b 100
(b 166
(k 0x9c9d54766d73146b388244c3cad1163c8ee2b502a78c21d51e116413e8939d50f51ce2df)
(k 0x389f50f18d6726ce11ce7ea3a2055743de34526a69892319f2788e726d660a3bf516752ddbed5434176563aa1e7c9c2448fa568e2f5))
(b 60
(b 172
(k 0x2069592c7738c81a1ec3cc51d2547ca568e887c44fd4660686a8c39ebe6ca068294540d6f70840e3b67385878792ab307cbcdaa8795d57d3d1318795a8c9b36781a1b2d)
(b 108
(k 0x3f50322447cda478fab5a8e6c912670ba4d90e499fa6c8ca8193a4091255adc0bb259aa2287a3a4f606e108f2e89225a066f9257ea8e87879a3c972249b8e8492250275)
(k 0x21e479e66112421f1981b4cad2d656a0a8ea8e8798a951948792abb8291b4a353d2d1e4d343cea37d6f34ed74b081dbd5722a8eb588cc0d2549ce19689ec0cfd5187a9c50f6983ab556b51dbf2b)))
(b 80
(b 108
(k 0x4d9dc8128c9524c13ceadf09326c823c84244c3c26e0647956d9)
(k 0x792741e5c223d0d40cea22a8caba76878e1264386eac3c3e1662ad66c9b4950519c50f3ab4c33818a7461514d52ac950f52b3a98adf))
(b 50
(b 108
(k 0xcf7a9dc9521c369c25b8ce8914b959be81049448ee1dd366f93275)
(b 72
(k 0x27e56a1e329366c902559be451854b0ababad61be06a3902750b3cae7e26cad28eae708ad28c9b366070b216b3a8e95)
(k 0x24a064c9d40cb03b59323e52ad342c450f93290311cab21cd928c95a329b3a8494a8d661)))
(b 108
(k 0x3f444a8e799be4d8ee879b2672548104dbd4ba44adc73a228186d8ea32e104d9dcba8ea061ddfa11e5d37d0275)
(b 92
(k 0x1d6ea9f9b44fce28fb4cd9)
(k 0x5bd0fba9b4d94fc810715b9c22261e4750f386966537c9d103ada3a25c8b1e49d968739dc9d1e4cf26d19519574ed4f61d0f52cd93681e9167126da623ad51fa8e9aaa2ced475ad2b1dc7ec0dbe75)))))))
(b 146
(b 100
(k 0x12ee742d474448323256aab032067a9dc6188cc0cf269c4c1ce9d278c6bb055c65f28888cced315f5394b56f47511738bca7a96c445c4f230a7b194e606a3)
(b 108
(b 134
(k 0x7727c4dc65412648933cf9136448ee4cbd4ab)
(k 0x431d1dd0e8917440d465da6423e7a79a16156b751a828183ce82f540d768107517736a5a762ed363371d4658723b4b738b395b0352c9d5bcc32661679))
(b 96
(k 0x14671478f2568991c513504799e87150493184c5206963e9d43ae8a8188cc0d4661acf0b)
(k 0xa59542563c9d4c35195606d46606a32ae167aa6434a962a903264818591e1748152c4fdea61a06409e6750698c9aa11f3d28d6781c2cf2ad))))
(b 82
(b 218
(b 100
(k 0x5d93a4b5acd31dc950773e4ea4493a264753e5a60eb393f4eb4652b2b606a3)
(k 0x276752551d42d32a3085c0c75368751a4f22492aad1545192a22a763aa7440d191ac4f912475692702ae4ead739bf3b1750b34c2ed2651956568ee752083ce96755ad2b57c89254aab3))
(b 186
(k 0x14b732b50313a0eb61c45314e50d14ab9c75461a77b2955b5ad174ed2b59082c5d3b739d69586fe3d7340e3b3d)
(b 178
(b 134
(k 0xea99)
(b 204
(k 0x14a8953c3d154c5254df0f98f912388d69d1665292ad3)
(k 0x59b9c9d294d340c1056669862ba571295554e51d40c55518df4fcd34ad64294e24c8aa08956a76b337d0334c820614c95ae734cba2ccdf34d2b3d)))
(b 134
(k 0x16e7515503)
(b 204
(k 0xa78d41d63a65a8288a166aaccc52b43a94a3495a9d)
(b 197
(k 0x22285a3a75254a5020a65664a94a890aa3494a9d13252ab66fc0d4f19b5fd6675b0e0827928c31124a52755a105bf3b)
(k 0x1050694e8ea4ac752b10b4e94a9da0675a5609d8ea0656acc39e6b2b0e78aacb3b10d59a064ec2d462dc892744e9670b0b356ced2b59)))))))
(b 74
(b 186
(b 100
(k 0xeb4e91249aec5ba552d30c770df8ba22bdc4c39d566196eb79d21057cc5d1d4453a869191dc9f4f606a3)
(k 0x24cd39da656b27424cfd519030942d4ea262a9126295a7513a4f96e8e87d264d337cea5698a95))
(b 178
(k 0xdf2b4eb3b42c552242273b30cea85838d1e499d5469d314b905b8b4da0d29d9f9be9507ca8cbb4e9aa5b92a25439dd24ea065ba8cc2a5)
(k 0x264892b4126614c9d47d1540c299b78b9224f22e5a72b0ba3096e758aa3ca5a6f84ee328ecf5594ad13435a695040d26a31883ac0cb73084651289c0cf927ad53d4f2a5)))
(b 66
(b 202
(k 0xa30df3c8ba0894dc3cdf9eacc2ccba9d8ea9544c208ca12616a8d133a8831d4fd4a81a5cebb28c953f45d59a64c5044adcbbac91e4a9ea699aa3e4b7254d30ee4ab567a40cd33ae26a5)
(b 186
(k 0xea0eb036c92a2eacc598ea40caf254b339cab20a64c51d6628ba5650387b0e8991f6f8f947c9544d4f2264aa2532a5)
(k 0x42d464e8ba89a654b364b9224082995d90320c759e96e2ea960ee47adc993e5b2b310f5ca76104d95ba163aa546f9764489b1dc8f225461ead32dd2aa5)))
(b 178
(k 0x935993a752944914a295133a9b29900d2e47759986a59a68994a294b340d3b51a24166f534875315a674a06146e72541d606d3365134c839eaead34c365d24a9aa61972b32951241)
(k 0x9dab475294d934c3f5668185a22a828e92a2571151cf912b28e7a5d8fa3bc0d4a79174226a549873b7cf3564d932d133a9124a83aa8c51a26a56984ad478ca3ae73f56699)))))))⟩⟩,
⟨⟨(b 100
(b 151
(b 179
(k 0x40d53185132ad350f5b895681844ab65682be43d4632d8d29a8811c556b782b5c25b81c1c4798654de22b8e14ae0693256569225593e4191e82ae4b89c27aa0682a56d3)
(k 0x818385f295c0cab96a969b9eb0b2ba7c895d160a9a9e2698c0d164a26b2b7ac5c96a4a63a0e7c8f982c4c9ba2e9aa0e0e30345c593e5274dcd9b187cc0d3582862e971742d533665715))
(b 161
(b 187
(k 0x28f174144568223a62559ea5990215727184e26cc643a9ca819567a9670b1cadf)
(k 0x2ad0540ca6a8285a06f53c41cb5345a0a7896e113611847115ce130cb754d562bb2b395477a895d050f5c4ab3d5052de0719))
(b 111
(k 0x40e7b052566ca16fd204c322e95a1e8aa4e85bd427d124183cc4d724d946a4840c6a389ea79184952060e0d2c322d0324c732548120da719)
(b 91
(k 0x22729113859a638ce134e527a9d44661a939c27ab944c52946626709ea69bc4b910663ac225687bf6624d8ad43c717a92d2c46937c592cc879be7934c26e1e389863303)
(b 126
(k 0x1370554588123c6312960506f5504ae3852b43c9598c644d6329493743c30e9687cd6629b)
(k 0x172792bd4531c2332b38c1d57094c0d8eaca0a839ea8c863a0b032551938e8a08f89bf5053d50d5255725694a1678abc7aa9e81c1d1998ac411729415c67a9034d4f5224ab4b632e1))))))
(b 108
(b 172
(k 0x39d2b16f4f2b4d51ced39966a8eb2dcd540a6e7543c1572cc8e563d53787ac46c95a758fa87820d267927c811f4eb349630329271a629587ca0f035accb2ae321967994a6ae1)
(b 82
(b 184
(k 0x7ca2a49a5ae72dccf3ac0aaf94c5454fd039595a75a4f1916537caa051be60753739c66d99f05)
(k 0x70a633592a4f071036fa83154a48196e7ca0a939a62e6498bae738cd395c5c2b60e7c8751645b59d4f2b50341c899589340cab709d682855175a719))
(b 163
(k 0x5bc3d2745d454354f41c43d628b91286a0e93b5448847ae4ab30cf58ca0ae70b93ca0e4f8496ae9334883cad1303)
(b 91
(b 166
(k 0x34c43d72793ace12b4b112b2b50f0886258a24919be739f43d56e878b8b7e32949d669)
(k 0x8adce5683d1c54d1543e569ba1a83bc52506148912348f535441164d930c8f3aaa7171317a93187962968acbd62a93895a24793d4d32c4b733ceb49e332313667a1a13691384f52b4693ae3329))
(b 199
(k 0x3850d0b96191e949571903aab512938c22e9a7170898b9054c56222ae7415a6157053ae4f2307d589230e4751bc7d2e4f25684f9e4d233c9b2b51303)
(b 208
(k 0x16230c8cb9114310e46d0ba2c5032e4d34790e4a936709e41bd051f45591a1e8c82a5c8728908aa25ce33c9b818ba5b9be69)
(k 0x4a4a3a5281c64f93ace10f591a4e9485cc6505658ab3d5f2233176a87cd1cf5415ce699c20579d51e4d8fa709e495104591a43e632738c32de2e87a5270a448aa3283a1eb134cbb65)))))))
(b 92
(b 126
(k 0x24705354f54ac2ddea94a1a4fa6c2472b8a9ea82a0ee743c27d1e4b9164d83ca7cf55b818ce6c524c7105591a054719)
(b 106
(k 0x8b3a9f4972b4b72bc494594151657a1683954c5044e82ab42d0d1f885964491545d1f58e18c6f1746b1255e1f5723b8c291)
(b 176
(k 0x2ad072e46292671a3cfd17b5cc650b1565c98a73a16f9)
(k 0x8bb9c27e694a4cb24cf245d226f8e2409d42dd56611ea6a9ce1e4552e59694877354ab4a4a3205f230a24233233f756b9a2e49a0e3c8c327))))
(b 104
(b 172
(b 60
(k 0x1f283a4c2d1a5131037ca526a89495cd2e1083c0d163c91e2c95e349b2499d4c51031c4ab4591e0934f488f21172528e0eb1)
(k 0x5b8e3031d4c544c20eb734a2623cb7395c261c6d40cd52bc3cdf234cccea792c4102b115c932dce73d46a91))
(b 148
(k 0x119459c45c8e2349b4c543440c412598a2e9fa868d2919e41754158d27449c2869fa91)
(b 188
(b 60
(k 0x1966b1e42bd263ca0f03314478de38a827e926629d43c88c92c93389362c922116b931d03435071de9eb107a974ab315f21758e7e8435467ac6526578146113a92ccb839c689)
(k 0x81229c6579723898a6d0b90a4e3209e4b10f491))
(k 0x20e6f58a2c3487ecc54740e0e719e4af24c81040e6d1724c6d1884db8c693f4f3204f248d13465171a4225c63c98a558d2465137ee2cab4b))))
(b 106
(b 60
(b 188
(k 0xa3c65053f5290715ca4a8ad2c4925283b7d0b20a2c9128c9c285a072307edbce244844b2eae699c30f)
(k 0x123aec1507174c52329b9c281b94fd4350f1f21271950531544e34a4c770a6e3d5314f61f0b))
(b 76
(k 0x478bb4126ce31dc958ee81119479124db150f083a3d5efd045894c2519be7d0af3e9121f972249be4d8f2718ee91)
(k 0x17337c2a67187b366f9b45d184878f2488ba21eab24c913698a5ba0f0b56d4b06d5b98a48893464e140d0d42d2b3e8e2e5)))
(b 112
(k 0x316913d5373540da579c512738a0b9ccf1c49334c6140c7d3a90f1c49107181a8c61364972bcab2acac0aa3ec653e03cb9e3286a7caf449d615686a2522e5)
(k 0x16349d1342c23df25b936579d439d461554b39c9b2acea4f88a0bb197295e89))))))),
(b 162
(b 118
(k 0x3bd22ab2842851547dce848733f45c65aa2acaa6a930943cb747d1e24e8f8a32851f8a9fae743ca3aae50a3f09819dc5ba4e49a6e60842b9cfd14242c647981a529f1152b4852849347dcec3)
(b 98
(k 0x93c2c6a94a073cde17252dd2d24b1734d3c5bc7c60a125b95677a4a2530b6a9870f098c061e689f28f825b0f51e9a8b8ca2e93a2a39d0f3442955a68a2c5c5aa55d59498e77ea7e4b03)
(k 0x57b54f924c324699f925454d5425193c8505aa913f5e650c935fc3e632b72bcc758e062328b11e2328b819570124c499169898f2587ac51f)))
(b 126
(b 117
(b 98
(b 163
(k 0x4e451d6e95c6d01495110b74c5170f)
(k 0x4c4988789b61e4aa4ea3bb54147d1b3e446d1f81a2e769fe78b9c133b88de9ac0d3798a2e789574dd173c52703ca947d81a1e93ccda28d90f4a862d746f13cf91a2ef2551b3c50f3acff45e3f11))
(k 0x809da94838a749945c4be029588a8e0989c4fb0f7ea8c08b7e92a8ac3c88c7cf93087cc451343cff3b446cfafd9389ea52ff47d3351d012562ea5))
(b 157
(b 96
(k 0x55c445fe8dcdd3f11148c7c4e5fe52c5c4dddacb897cdc9f1629ba2ca1ada1246d2f4aa3e25c93426230f)
(b 180
(k 0x419225793258c242866efd454285226893258a2e227473b53d4e51f4a51187a2c23ea3c3d428b9ce4c8e29f0b132d168a8888cc650e7419fa989ce723f48f1955e95)
(k 0xfd12b1139c09345c3c45c5d4a4c98a4e50f20d31314d13993f2921e73a327ca269493147d2f2dd0f8489ccdd5d25e228f)))
(b 163
k0
(b 97
(b 177
(k 0x1fe8b117809aa79a6e93c448d9dee708fc451939e4e11ea58ba6e14764b151b1bc9310a3a8f2a3a954303)
(k 0x9188bcd29165244f38da2ea9a52759ff0939c2229c9454a139629b48d46c8c9473c8a23ea95424ca5f03))
(k 0x48a234124ca54bd2b3444c4e79ba2f01246888a3a449da0aa69488d93a9197be44453a979df0f)))))
(b 118
(b 117
(b 98
(k 0x3bdf3110a589a22969fe8a9de8fc9c192ef859fe78a270f4043f6268aa3e94a4a574b71566b274752b699a3e9305b1aee2938cead84f4989356cde9acc62303)
(k 0x96a1f47444f347c22a3a96ea58191f09385a3e614ecdc39d4a5693a5b90a8f84e63e85b9d414a5f20ee3e984851c43461679a4cb707b5294655be62327))
(b 97
(k 0x93a8448926609cf373bc42d2277aac4262260ca447d225b956639ce85a744ee2a84a329ea66a3a5214752a4ce25b8932dd394a54303)
(k 0x4e4914a49d4453713a6096e23f11465de9b89bcbca1899092dcef3bc3cf3)))
(b 106
(b 157
(k 0x9cadf1b4651544d090958d9164e49b31cb74995688876a331b446161169d1dcb731cab0ee4594296a771b445fb0f)
(b 172
(b 174
(k 0xa14442864a9b95eef27b01455271425793731c93252a14ebb44dd03495818ca4ea7aae24f29465da809534dd814f57749e222e7674ad374654f119a69da25b718da023ea86628b)
(k 0x4b4c955c126cea7aaea3c6c262fd7ca021372d5fe22b71734a64a24a9b9a622a7a7aeb))
(k 0x6ace4394895a49a1ef3)))
(b 158
(k 0x46d5b4ccd547c3565ec33f413b413e4751752a0d237a75153e5418fa66a39267e91b4453709d45a4c5d1319ba362cbf5e291)
(b 117
(b 175
(k 0xab0d5338fa6f5c40e731ac9368ba9411ab727c7549c4a262ef4553d574ce3c84ed5d5b2bb273ec2cfd1378aa4e8d8b29c8acc9d398f95d43c7949e6693)
(k 0x2729b1d7412dd310f98da1628f1b8a926e709893e2693a169291b4965afd))
(b 97
(k 0x52c655b5c5111113ca4c5654a84a528ca72268fa35894a229c9a4311448d49c7cfd25aa69de9aab228eacc95ce5b8a3cb63227b5347d334dd151e49bc9e230b)
(k 0xfd444445a2779aa7e8f77106abbe4a4c541575514f6228a99d2925a889d67e9aaa3a1e949f494a4a9a9a22a73557622930a3c7e3688a4aa8a2a778a3cb61f19))))))))⟩,
⟨(b 182
(b 163
(b 123
(k 0x719ad272dce74242ed26559163990f2928d13035c26827aac6a7a269da0a2ae95dce623947b1256e77)
(k 0x98a9e93955424b721d352832723c2c0ee355ba4ef344c1ad5e378ca5d8fa939164c4891f5410d5262134b4e443e1331575053bb6c10ee5308e6899463791e21cb917196a72e5264eee7))
(b 164
(k 0x1b7114a549294127479fb9c2caf57399f353cc425e67399e52a6b2f)
(b 158
(k 0x12621677c389ab98b24793d70a4e8cd2c3861689a6485b36a5a26d3a5eafa4e5d)
(k 0x10b3ad2f4ad1919e13693879ce9a932af90297bc488a822ea76cda965951933d358794a33c9b39d474ec4da32448fa9da4c4253673d05ca037d95279ecfd414ed0d57571464559cb312633539e16f5))))
(b 91
(b 62
(b 123
(k 0xba3e95cb739cf502b92d297e9f67884b1ed297a8e6bb0fd194da3986e2a87e4097277)
(k 0x1bcfd37cbb3d41b6577e894a24df3792e22cf138d15464e742cfb13d3c5cef55d8ac771ce5986a529ca859be01f153d4ee3903b1f9faa3a1643879bd4ff3ed0f226462ae65354897297255))
(b 80
(k 0x889bc3b22c288d5274de199d63293cb9204731e622a3512caa3f4510cd1655cf37a84a4767b4c498a2cf16795c0ee1a504ca7e9022b9163987312c55134810fd98a127a95d9e77)
(k 0x33d1931c22c663782046a6c84455194e110226bcd766b04453a3293ce537a6c328651546b204574352b3f46a39855134811ccf31ce7a96e4d995b2770ba3687715cd5464aa394ca89)))
(b 195
(b 158
(k 0x19dc68b1ec971bc870fc4a93b504fa979fa44abc32ac2475113f4d691a5ec71123eae4444de98a123953b7ea5e77)
(k 0x5feee70c3c39dc28c91295c154f364384fa2ca326cbd4166266ca9e6da4e2a83bb954f6f9cefd0fa0fb2f51d3d224b295852d1d115acb9a7936ff))
(b 39
(b 119
(k 0x7ab2c6a6f4d90e398a626d3c8915e1e6d5424e737964354e73795e459f4399167e94657a126b)
(b 147
(k 0x27af54fcff5250512782a1684bacd90a7a3ccf3662685bf4939d670a125ccd91f63af3)
(b 105
(k 0x23a8f2c9ec3cd2a6f4146311d1bcf56a8f6a2a0a7d1faa8a827da2a78a0a6b)
(k 0x25ee142cfd3cc79a272713f89a1642e9e939553f5e670e1c1ce59445fe52d4f7ea2a7aa4e4db4c19effa791533cf539cb21970f39c73bfd1344987175e6b9))))
(b 26
(b 234
(k 0x20439a770b44ca53f41ad763191e829ea1d66b4d889a2c8726ccb67b8c1565e478c61eacf37ae44da2a459e67ab1c1ecfa478fd3cd0b359b24bcfd2947ec2cb2af)
(b 221
(b 105
(k 0xf3449641661233a3c475e6679f6a0a16829ac425e67aa167da0a7d)
(k 0xe53fd4f0cf3d91236855358c64592a1ea8f22cfab926c26a4745a2a7a8116470ae5de606b5d8fa2ba2c97678a6c35354db8c0def519536438d62381acde5523a4744d16c7))
(b 206
(k 0x12f3d50b3c43e8c60bae1358e6328def3123445e6eb087169724c9e2fd)
(k 0x67c3d4346433d63426ae73dcd131577f9f6a3a279715e5ca4672a261572cb3dfe892aed92629da1289ac67dbcc7a9f6979e6b795e11ee3879b2e1))))
(b 221
(b 119
(k 0x3c48f4f12f7f9fa7d9f4f311d7990e1c8a373894c74c659)
(k 0x1277e9ce5919e7988e8c867964897e9ceb93d43ea52788379f4bb4a5eaaf26c4592a3d8a632a167a811c553d90259216733ad1e23d36e3))
(k 0x1097fa1a87cbcf539c4d5fe7a9cea5205193ac32e22579c6639c2739d70b262529be639e673a326c96e154e32bc611944d478b0cc5093ccd939c6ca8e73a3c2162523adceefd))))))),
⟨(b 168
(b 106
(k 0x7393b7d24ef5434d54656b0fc71a327a9426a8ee86cd486a6a4d9bef10ad8ca6aac8f67399e18c774f54f4ace227b4724e50d9d2522aa3d3c51d163dc4dbf03)
(b 176
(k 0x22f19073c9c8e7cb0ce12844d5ced54345acf9a39ce1ce6f9e54303)
(b 99
(k 0x15945cfd4d411d0270a2e8c9f34551c45e327e972a6ab2a3a6ac3045d02e73a96e4493a2b32745ce224f1d4ecfd4d4c2e9434455ce5d84acea81224715751751ce1b39314651d2dce14ae7b03)
(k 0x70a8e93c744668e95a4f03057dcef549da66f825eb2e737daa869d251d1d3d43d52e579263bd640d5034b22cc295081739f26f87c92d173853a2630326ce10b349b9cc2bb))))
(b 174
(b 144
(k 0x34dca8ba6a50a26ff1629ba2630d425b9b27cbf4499a65b962f113b8b8f2b3a6e899534eca344cc7388771e47126c1f35dad9f5622c4466a6e54cd3b3649ac4d4303)
(b 95
(k 0x18e848d21aac3509264e9e4e30f14998e309322c542449c634acc0faff58850c0dca8ba268c92ad3)
(b 123
(k 0x1092cc9128c0f7031cd5eb122c3c5031d91693078c155e45a7415e898193ab7)
(k 0x89244f52748495947535365ea719f23e4e540c7ecac3c9f33b44ce3272cc475357a93b4d4a344d1d818f52dc1552e6134de319))))
(b 144
(b 166
(b 106
(k 0x46527474465163d8ee4dd1d5d093508ea388f64d93b13)
(b 176
(k 0xd31c4611e49331cf903cb4f163a96e63a849d)
(k 0x54c93a2e4c8f24083ba04713e6ce8ca8c3c9263d93663aec1073d208fa8c9273e4e245d1f184b746542e50a11de767c87120c47cee7ca04338ea34adea15b85acd2208cb171c47328526d9)))
(b 164
(k 0x4d4eaa323ee52ec509264e977171377ea6a6a93a13b3d2862f1313a84a3aab902b1)
(k 0x28e72c245b92a309a694926518093abba4ea93b64d37e9764e9cb17354b113a1cb375854f36465275fa6a86f30c1bdfa759772939d595351d275f313)))
(b 186
(k 0x256f584b946c9ca7587ea929ed1c7aa62e55649d25612e90717c93a719b273a6b13082bad334ed464ad7658898c251f4ddca07b092cdb303)
(b 126
(k 0x40cf545c23a9aac5fe8ba2622ee54ad0928d134cceb81a6c1357fbd62e51a2a22ee528cb1425678192ae7)
(k 0x207053a4d539cf94ac1a62e51a7695a9651cb17fc24eb38cf5093285b23d47933ca32ec81818425cb17204794ea260bbc7d5751dcb0921273bfc39e13133e52333)))))),
(b 163
(b 134
(k 0x28e48c85572172740d2d1866b9425cc3c4a8488e62aac4a16b90a39cd75c84a527276193f1b)
(b 132
(k 0x1a55749d195848ca6296a3b1b11f4bdce24e8cc6c2259e31c7d0f42d62fb1226e912409725b9f6f3)
(k 0x127050c2d6209193a1f0b4cd032158a9f048ac61eb91434c49f5898a172cf27e3a2e4c528652fb)))
(b 151
(b 162
(b 132
(k 0x15a933cd0b384c33248531c97a1692a3a8d8892dd2f3c49f32632a1)
(k 0x615ba2c4be3293a424fa3e81a3ac533c24d1d525314b473589427a98a24cbb31c85244c594b74103039492690a4a8e94327c972dcc9244b18c99ee1))
(k 0x133293c58e48986e10615cb64274e93c63689be4c5374df18aff3bc49d866e82e5ded72651b314b1798465f267a531b7084756ed74b42856edf17677a4e6796262a45b30b0a161a5a6493e7497303))
(b 159
(b 146
(k 0x23ab11362650f679928c916a1bc4679325891a508c68ba2aa19e68cb5cc520433de223664b3d4d8e9420cf58a052726ca131e52fb29aa488dbe49d26e52c3)
(k 0x85c7549048beca12748b3261646ca48988cc3d1f58932d711f779ae2dcb12e6362d842d629522d1935d293c5134890b3bc9d18cf9494939f3293c586d9))
(b 179
(k 0xf97da44b913f77a1e798225267cca54d475f681ac43644096248bbd170d3033ce161f2509ae06d97a353b87a7ee13ccdf7897208b29a3697a848d9c2b17dadcc5)
(b 123
(k 0x8aac5030a8a2b1d58bec8b504ff17285902589f22c44ca1e589227c992e137cd9789d211d9e9e2b17d9ff21063b84f9455137897274a168183e9ae70a062070b4550f499e2b17d9ff29)
(k 0xe185bccc53ecb13fcf90e1788df819ae58885b74892c4e17d9ff29))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x30004300080000000000000000000000000000, 0x4000000000000000000000000000000446dda010000000000000000000000000000000) ∧
ClosedState 279 (0x30000b00000002000000000000000000000000, 0x4000000000000000000000000080000442dda010080080000000000000000000000000)) ∧
(ClosedState 279 (0x1000000020400300080000000000000000000000000000, 0x40000000000000000000000000002104429da031004404000000000000000000000000) ∧
ClosedState 279 (0x34000300080000000000000000000000000000, 0x4000000000000000000000000000040442dda010000000000000000000000000000000))) ∧
((ClosedState 279 (0x30000300080000000000000000000000000000, 0x4000000000000000000000000000000447dfe010040000000000000000000000000000) ∧
ClosedState 279 (0x400000000020400300000200000000000000000000000000, 0x40000000000000000000000010802104429da031084000000000000000000000000000)) ∧
(ClosedState 279 (0x1000000020400300000010000000000000000000000000, 0x40000000000000000000000000802104429da03108c200000000000000000000000000) ∧
ClosedState 279 (0x30000300400000000000000000000000000000, 0x4000000000000000000000000000000442dda012080492000000000000000000000000)))) ∧
(((ClosedState 279 (0x40020400300080000000000000000000000000000, 0x40000000000000000001084010802104429da031004000000000000000000000000000) ∧
ClosedState 279 (0x100000000000020400300080000000000000000000000000000, 0x40000000000000000000004010012504429da031004000000000000000000000000000)) ∧
(ClosedState 279 (0xa0020300000000000000000000000000000000, 0x4000000000000000000000000000050453dda010000000000000000000000000000000) ∧
ClosedState 279 (0x80000030000b00000002000000000000000000000000, 0x4000000000000000000000000000000442dda010080080000000000000000000000000))) ∧
((ClosedState 279 (0x30000300000000000000000000000000000000, 0x4000000000000000000000000000000442dda012480492000000000000000000000000) ∧
ClosedState 279 (0x80000034000300000080000000000000000000000000, 0x4000000000000000000000000000000442dda010080000000000000000000000000000)) ∧
(ClosedState 279 (0x20400300000200000000000000000000000000, 0x40000000000000000000004010802104429da031084000000000000000000000000000) ∧
(ClosedState 279 (0x80000020400300080000040000000000000000000000, 0x40000000000000000001004010002104429da031004000000000000000000000000000) ∧
ClosedState 279 (0x300003000c0000000000000000000000000000, 0x4000000000000000000000000000000446dfe010000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 114
(b 172
(b 180
(b 106
(k 0x8e8b26c8f1c4d10771da8e8795e8893f8c8732dd2695)
(k 0x978c2ad04ac45471dcf90aa2ea84d6ef49c4f90329e77a074718481c3d421846d1a55a48a4c127734a8d24f97206da7916690d2498ee61244953bd2725ea38c20c28b1dc93a797542b7))
(b 90
(k 0x2dd131750f1a40bac35096e4f8ee57a221545d4992aef03be2273a84b72acf5c39d44a67e57a1e938f549d454a5093b926b1)
(b 190
(k 0x27c2345577916a11b4af2e4f9095778da93835936c340e129302a8da692545d50adc445de93a124b92a3b9268796e1df031b5090ed77a9655b0d4275)
(k 0x21e99c0d4b4051706d9f8aa9996e34a060ba46b0cad194b72c5de4adac5b95a296ad849ea4a96230c932a681a8e9bcb4f92bddf43))))
(b 152
(b 171
(k 0x3ba4c286832ddeaaf3f4c5041ae512ab2568da2e1dc9319cb79386f8798aa1)
(k 0x40d3e579f273c05171034c4f55b9f218b033ddce142e7244f769c549309150a327b96e81c3c699f280a523e5261cf4749c95244852acf912628e4b73a56a2a627ca85fb1b))
(b 112
(b 180
(b 91
(k 0x40c88a327a9c4f942533071819ea4aa66f32dc11e6d1867ae7)
(b 151
(k 0x15aab27c20c9f818ba80d4c0ba835090a4392a5892f4128efd)
(k 0x1410df113d54509f4c5b6fd15af90f3559424b9b70913e4790a4bb4c4792e5582b602389bd16b111780844c0ea6479e610f194044b3d447176820eea12149f36c6d2ac4795689979fab7)))
(b 174
(k 0xfd69a066924cf344d090aa699275708cbd4f349bdc1132d81a124a8e25591a23da6619272f)
(b 171
(k 0x23cab15a49bcc9525cb12842b51e4a906509ce5892e2b45549c5c449fa2aca1418de959634992f03)
(k 0x1ef193e4e7125b18728ca5e94a2303027d1f11699f273897cccb12b46f81c04933f4569e622b6324d3381849abcb734461aaead8989354535405192dce73f5eef5))))
(b 117
(b 91
(k 0x2361e79c443d50387881c251b93a26789de1b50f42536a1)
(k 0x202f54441068d26e1286a6a4f897a54a14ce2225e9551ca111aab36c9727ceaef3f40da47bd46b8091622d11424f5469094d895174633ccfd4a49b4f92ed3))
(b 137
(b 166
(k 0x277152bd11404495ce76a3288cb42b51e3791a58a2257907090b7a093e509fa5895e97a231b11b7384d9424b27c6f0a15b93f2f96827d8b3355d1b889fa6d)
(k 0x46d2b1128e58bf5132364452f435135b9fa94c04f1097a548939e3658936949fa46cb12dced39cf33c51f090b78da1e2de1a479ce12aa39cf1b4a49b84956ef))
(b 157
(k 0x699cef743424ce734e26f50e74ddee86a22ef117369de79c241cd161a73924d117aa5e479570f)
(b 92
(b 190
(k 0x142e7080a84d688912ef2bc1c81cc6ce6448ea4061ab708d478bad3)
(k 0x2bc76f509dcfd475147651e331b22e88a1e7b91939cf73d6366f11b779a679a1e58d4c50e66ab92258893a330940531514e78d9ef41048c9dde799ce7c9eec5))
(k 0x1ae323aa6294a36ef15c564d698b4c42a02799dab72367b95662a2279822a146d0b475046b4edeaa8eb2f44442b1606e7))))))))
(b 90
(b 152
(b 126
(k 0x97a851b43c56527236e74a475979330124c43d4746d42f528e9392a809e6519330904e5eb2748d2f1ce2a8ef1b50932fd)
(b 186
(k 0xa394a930a3c6ca57e93279a2a8592f52602e70fd3b81468297a168cc04f551d429dadcaf2ee73a16a39fa468934c9235dd0b2032f2641de1249d1d4af9)
(k 0x16740413b50cdcf355d4747d1573852cbd477cc6d3f4350b43c7527644844d1e36308ea9f8a12de1f09)))
(b 117
(b 126
(k 0x4d92aa3113188ea12b271d4514ce024da3e43d094cc49a227ea131f46a84f3)
(b 156
(k 0x80c550d24c11b3759d47495430b10b50851e16a126d573cd1f8a927090de8598a49d0121e8fa8f0b50932f51564d88acbd411bc24e5dc5c2c42d46c535893a3ec512f175430b3cd6e12746a852711)
(b 111
(k 0x8fbd50b3e4c53ccfd07acc61689a767e9e649c3c1f4ed24c513e485bd54211dfa1da509f30b4cc8547c4dbd58b27)
(k 0x7a851deb27445268d9b680916a12ac9526c9f264ad21e469368590142c3d61680c3c28f0b2591a558d64dc9d42cb))))
(b 137
(b 180
(b 106
(k 0x14142ce721e3794b114ed1f088c248b8fa62fd15a2a8fa888da4450b3f4ca93)
(k 0x2be1298a16ef2951144ca38fd505114e4cf2be12930a0c04f78c8ef768a149d3b51e1224ca542e22b715a7b94a49a22798b785893a854727c892aca528d1355dfae7))
(b 156
(k 0x42c2dced85a028acdd4124d614242861255a4e49ca45063e93a8e94a170d)
(k 0x404fd6fa2b1347c22e8a98a261170d445622228f5b94255c3c0b788c2d29809e6444c124dfa55c9c2c4fd87a8ea29da79a4e126fd3c61a8fc24e7)))
(b 157
(b 159
(k 0x9ba8e99c4d0d455092230b4ec136ef499969d98a589fa85c7c2b99647e1289a7628e6d445270f)
(k 0x1334251f2ad374fd1142c4a62688888cdd4585a727e9e6df11f84884aad4539e5e49a1a9b84566ee74351185bbc3f4f68684662673514ed23d164d84654284cbd5612729426230f))
(b 97
(k 0x45a727bb9cef111609a6949ee76888c6cc577888c6cf33ddcf150e73aa26444ed435291119ba36fd2ad1f939e607346dcea10c588c344dd4329265df0b)
(b 92
(b 172
(b 156
(k 0x24ec508b8f9f2a2a6e7aac447d4758a1e979199ba52691742acf558a222eabc9b8d6628473a8fa308baa1)
(k 0xf91848795e7ca7ec146c11f57c261e119989a4af5144668e9f9a2aa8faf98dac43b5627382a7e9ea46cf58f8089546b18475508ab5143ec6d253f5f327))
(b 190
(k 0xaf1b3ccc11cc34c898dbe4ab1d4f70189bd1e2e956ef)
(k 0x8db9c891d423e22559f24d8f743dea39aaab11429fa8e87a4e5d23e80844ab6361eb1f3ccba7bd047c96e464f5405a62031b1dd623a9827ba944ee1e449f2738ea589293d49b2dc88a52ab285dec5)))
(b 156
(k 0x49bd54746c5ba1e4685da3a84c14a4750adb3a4a39898bd51987ac499)
(k 0x44e67373e4b151d3f145609630f0b6a63714dd45047b9c7d7c9eb4743d631b1318da0288a1a46dda87851d631b43d0d515fa948f9445eb27))))))))
(b 126
(b 112
(b 106
(k 0x22c9637c54818e28092a479e70f126388de4a9fa33932096713f5164bc6c24dee5b92a7e838bdc8d2dd16f5)
(b 178
(k 0x46a12af3cd1546d0108f5796e5190a4ac444992a4cbd4e710922d8220715738852de02116c123c7720deaa5)
(k 0x2028343ca346c9951c4550f5192a4c83f603031267ec6ce944d0d4f847c248cbd51b1eea33f48d9fa9f39c95a39c4a5)))
(b 152
(b 98
(k 0x2728ca62869e27ac54fd047cba831d4fd9cc24c99e2849eb0f12a9ba063393e8c9538784fc9d234ac6d13f0f97c041de1225ee750602869261dc73a7c951f439cee4593eb77ea1f1b)
(k 0x4bc9938a8cf52dc9b2148d))
(b 117
(b 98
(b 165
(k 0x1bcaa2ed6d6f4cc9546c0db0f4196e4f9f49ca662a9114c62b2f)
(k 0x236f5454f11fa84ab688a664a85546deb2714784824f5b1281b0347d153e88892a36c3c33a4f0997a34b721e1268384a2a9a8259f51b7aa6c2669354d1b819da07d8dd1d25445fadf))
(k 0x3f636951d4e228a2ea33d485))
(b 157
(k 0x10f45a9414a9bc64f387a1273109419ee5888b8793e8f0586330f45a230d1575093258887ac5130b1c651673c5d4af5)
(b 97
(k 0x451b5cea11bea51e4a3bf48d2550f434f70a12dd3147a1a1047d1bcc11557396e4da6294a8ea526606799ef15)
(k 0x22da25bc6c76c350f3cc5ba22739463796252a3c0aeb75095e37962116b146d4af5))))))
(b 144
(b 117
(k 0x712acb723495085985de769faa3ab51713146d2d43cfd88a727692910f49e163eaae3ac45de78849d27117ca0206d498ea2e9da77a024592a0a4e2e4e9b9f46985c441f64e96a02a3a7289bf56ea1)
(b 157
(k 0x4e5112128b962889f250ca4e721250962143097395e1633788a3c42dce65962ab)
(b 137
(b 166
(k 0x2285ba84a52c4af969718fc645b98a609322dd4258c2446d2749a1ec0bf45595a5790b2b4af8793eaa98a3c850cd4ab93a2b11)
(k 0x93093adcf388bb52519458a37011cd3b515194a40a1b2a02b78d9e709305132ac47a365091b44c6d28d6255982fd2522c4a12b52751e1646c612c612ef))
(b 97
(k 0x11142c23ea5314a238c0cfd044636ef8581cd163cc2dce55a524446b24d253f5291e47545606a1)
(b 92
(k 0xeaf9424c12c50f075508ed46c50be5294be4e6582de6e93a8e3aa85de098c451b87a2caf055768fd4b51149c93be5198dadd630b)
(k 0x20a2e99294202695b9261246149e3694849a34b729606a11fa9495a95adea9a8e559f203ec3e6f118187c9b415c7336927184fab714281a22a7c3e36b1))))))
(b 156
(b 98
(b 117
(b 60
(k 0x12747d1b595294247aa134714b84a2293cbc4be2a8fb1476a4e12fc39a49349ca3a5e5d1d5375b892a4c7525d8b0b)
(k 0x4bcd7511f48da6a768611b62219e129b09799e12db22a94ab69b888c548b97c040393ec44f55b95a6598a4688b3d51f444524ce88a972f11176a2a7ac3cda46cd149cad314c30b))
(b 137
(k 0x16e55c648f08b929da25f3b8ca03034348590343d0b5963293a2a9ca8e94c6c51d1e28e798196e40e5e2dd412be3709)
(b 172
(k 0x2dc6d1a52f0c4791a216797c6d3724d6e629569495417f73adc924b95e9f184f117f5b8da09303968b656a8e518464ae6d1875ba1e239242e962a395d53d47878c268956368b)
(k 0x97c0451d2f84a4e9bb9d0f2344bdce25f19096368df154a4933147981a1e86a7c4661e1eae784a1af1))))
(b 106
(b 137
(k 0x768d28b33d3b28c2de16af1092a916868ce47d0b3dd0d43cda93)
(k 0x735b8df413e4690eec5036a4d6e2495e4dc4947d014a46134808e772aadc972be3646c248d23eaa2b749494a367aa6276c3d170b126458869ea87a229336892f1))
(k 0x992549f07d3c8824c885265868fa372742d57165315864ca6e2b49343d1f6d8ad859e261)))
(b 174
(b 72
(b 106
(k 0x233533b5315946f425014448d0968fbf4951263f51181a127bb6c42526f117f9892d53d374ad3151e06848b7bb4cb424af29ef511145c0e370b)
(b 98
(k 0x62c050b09ab0dea78a5e85b2c8da2e46e16a3a5e4a52f44c2447dfa78c4c7e8fa23685c6422e321170bb3cbe5a7a864e16adcbd53185375ed4f45d33888499c49b51c551165bb6d153a6af03)
(k 0x6984a8ead40c1ca6e30a2e1c512127571848945e06b92068b9ea88aae9ba5ec1)))
(b 98
(k 0x3f513101349faa3a16528aa78a32cb1493b6167e90b7aa32b70c31d48a2a9fa5285c667118585ba947d24c222b7859b6554657303)
(k 0xa508b7b9eab930d094ec848295830344cf55c98612d5c61055498c260aae62878b2d0352cdc216a518aae8f98727)))
(b 84
(b 186
(b 152
(k 0x256e703ec26729781cc052f5b93e1fb4727c3f68e97ade36a124c0b780d8cb645cfd404f52647124e36197472de12a5)
(k 0x12f316061e6890aa8d8c2b74ac5451e367992622ea3ab50d4a61208aad46c9f018a856e44a94990a3a4e1288a3ec581b6c137093d5423a98a05d809eaa11e6769eac53f56e4c926c3))
(b 98
(k 0x254ab1940c40d870114a84a027eb6c51d094e5b64a9f2809ea3f58751d3b46515424f53e51f1855745dd2e7)
(k 0x39c7ca124e4e951dce8932c1cea52dc953d5154451261cad2e4952662e5155c28e8974865a949f08b4f95e932ad72711b6748b724d570f76da028a8ba74c5d7261)))
k0))))))),
(b 155
(b 174
(b 163
(k 0x6042bdae5ca67510545634d49c914598b292929d860616b7085e069a8b5c9273106de06aa252c714258922b9a6c843cde25493a57986938325628b4865229eb1545734ad31285af2d)
(b 187
(b 118
(k 0x10b4c4142a9a888651ae2989ec3b9229b04e926a290a721c546c7)
(k 0x60616791b493116579721269763aa426d5a0a4aa6a2c0a7a8dc2d8e64b84910369228b28d824b47b1391e552c726d4a25aa622c7b6049b29290a36c74c616b1))
(k 0x31e174d1714d98f25142316a30d18a6ba17210b74253d4e515524c15082462a849acb122d721c3093cd1b63926314c7304b726e5af1)))
(b 166
(b 180
(k 0x216b10c9949967e96e5ca6aa124e579de2a87ea2d2949caf42b34a8a5a73a72b899612657cb45966ac7ae33942ceb49e52117254a4a8cb5faa9)
(k 0xc72e539326669fa5aeb060616a975c9c22e1a56a4e8ba5a849825bbbcaf))
(b 158
(b 177
(k 0x49aa458526588775bcd4e7135489de73ae4af)
(k 0x96ae4c930ccd49cc72bdfb1b25ab883f67678c6ea2c098e9392d09bbf637516053949e9e60c353d26a8985ca6b1b6053b7ea5a7fa9a86c845c840aa4b978a16b295f09))
(b 146
(k 0x931518d9de93c34c745ca922f0939c2a6420d797ab48aadd092c4ef315421296bc85090a95465273aca9aa4e84c6cef63c2caf)
(b 122
(k 0xdf485092bd153dc53dfa84a16435531b3fc4a65a929de9aa7ab0a627ba2a73a4248473ab27796ea129a86ab29ea42606529ab1e167fa13270ad2bdbe938aa86a36489ee848b1284c72bd5317)
(k 0x9dc54fd31cf742454926778ee0fd3ebad09639930b))))))
(b 160
(b 183
(b 126
(b 105
(k 0x535832f3ccb145d273851f335190a6bee3279a4efd)
(b 95
(k 0x586b2a388a36c54478d636c7cfb3a4205867d9c2388da60ca4e7)
(b 85
(k 0x918fa3b0f3ece71198fa8e7483ea2d2f5c982fd12f3ed175c96329)
(b 55
(k 0x22d27538fec33cce7464a3127319e673ac4535fa52a3a9cadc1e68f0fe7721e8c9c52219b2f51cfa7dae4245725b94ac1)
(k 0x49cfd3ec7f4a42e46b2ddfa62a441fd168fa948f8662e4a54996e8e83fa869388e5225e8b94d473fdcf3914a5898aa698e60ab325)))))
(b 162
(k 0x1fa5549d9aaf30cb731cc12e44752693a32739fa39cfd8fac429a7ec652294a3a73858c7d369390ec5)
(b 118
(k 0x11f13b7996289b5d4b4fc2463e9da32a4c9cc723e588da0e27d5c99213760a3279ae5151e71f49c9b4898f0f)
(k 0x3cc745b89dbf5173051351d7293a44c919227b1d4a44663efd294c7048bcd195ca4e1eb120447d5a589965b98e57b841e6b97ea4e578f247caf6483cdfaaf2c53745d276b9cecd))))
(b 151
(k 0x5ca44ef49ccd45d1d35c6064a9eabaa4852dfab91cd1f26cc930632fb15a668245371f58539628fb5c98264845d73351bc79a3e8b8c2a8cde4ba8f3920c5c92e41c9458a6da715)
(b 163
(b 162
(k 0x2a31d4951f057caea30d0aca3acd5955ea69a60793e8e2b9224cb47d27324ad3051608746b4c46abc4b1e48535d6f19)
(b 174
(k 0x544d65ba447151d2735d29304af22c2af295cb4cc723e245723995e659ae648f35b9826998eb1)
(k 0x21632b72c4c752cdd0b92dd22092af31cb73cc0b98cceea2b091291668b931d292c4f30715c9629399261d45a71b)))
(b 187
(b 119
(k 0x5441368b2be1afb4fd3935d3546d27)
(b 95
(k 0xc32c4af3ecc124c24526349f6b0aa247ca542b141a54e0db1f5895e24582d3)
(k 0x12787bacc10b99299a7d9a693a7260d44122fb43d7270a4e0478cae4c930c5ca2a7db05a62946903eae4711190e58992d3214609623e91b49d9aaf386a28b)))
(b 179
(k 0x11f32cb93c4d30fb58aa212d354e51523b516057257a2c6999610b1f34d8a6095e9b062cd463294b18f812e1e913ecb15c8eb4d54d3122c3153366a93a3a759f686a9a4b0b0c566a758e7596995eb7)
(b 181
(k 0x245724998f0f02456f0f5c9826495e63bcceb236cd09187a2a8b91a4d9354556e9398ed3)
(k 0x40c11f58c3ccd9a9830d5944bd724589623eb14d8f306b1f52266b4cc145d6f150d343cc55b8f334d6122c9b24e2af1)))))))
(b 120
(b 105
(b 163
(b 119
(k 0xa12a51f23ed335cf33a42a64e84a5a24912699e646d276fb341a542588a3aa5431a4fa4291a3ccdf30466d0d12fb)
(b 87
(k 0x3350f1b481ae279a1f2d12d5087d58869224a949c7d66c6d212368f83eaa6527491ad307d548d2668ca56849e5f5d4951d4b52150825974831bc5111d4319512fb)
(k 0x19a79a3e4c8f265942448669f4a9225ae2aaa6b34b134c3cd9a7dcb6426b)))
(b 187
(b 162
(k 0x18ca90771bca6328d2418c618d52c705d5089e3195241a6c0dea16986f1b4554499a1bea1348c6328278ca7d20d528b)
(k 0x116a9484cd3bca126c1bd42668c6328fa41886aa50b49d8e28e8d8daa12a4b142d3703))
(k 0x84a1a85a6c8b01aeb32f7dc84a884d8c75158484dc606908a8a6d7125e32a5b217d8318d7514652d5241aee22593686907390cda6831c26866986b96a732179c74ef)))
(b 119
(b 163
(k 0x49e5e8fab49929ad343cf307d3369a4ae3e789f6b1304a912742e069ba52979826b9032c4a491a94aaaaeaa4d77da3f25)
(b 171
(k 0x153273eca738425936f140d6509b589c29c852c0cfb418c12a52e25f03334f13bcfb86a4329)
(k 0x1bf1f435273cd1b3bcf112566c2ce109cac65279a1626de2759df0f25e73962919e28fa3690a1e24a98a2d2135e3afb03acce7ddbe3a7388e8f293a5f0d5851b9492914754a1e6fc751b39e7303)))
(b 126
(b 106
(b 95
(k 0x8fa2aff42436a3e408ea358e6378cf0346c2a8da378cefb)
(k 0x11d87aa5151293d8c6359bf03272668f68f8ee35bcc0fb278ea32fb08b878d6f1252259161e64b494df3e942fd137115a3bed1d4e4f33e9e23b9fee7))
(b 116
(k 0x424413f53702ca95fe749de799fa9111554a127ea043c61e84a4e258e64d9dea1045975522c8fa8a8da3a8774091afb)
(k 0x22dfaa13fc1fe5224eb09be4b495fa4d83dbf51907fa6c85614944c9229b62a9cf128ce718a1d9fa989ce3f5033ed1b4e44e6530939cf604331902c519c6d4d916a9)))
(b 98
(b 166
(b 151
(k 0x7da4f253f5294ad314cc09693cb46756c6d3927a585194f65e99a769b9314de7225e7326e4b15)
(b 95
(k 0x11f86a3b390cbb8ab23fa371925a8da727da4e849deaca2b310ee4c4da3da363f8551e4df29)
(k 0x12da69cc6b425254e5714a43f4ce0bb0f548f2398fe7b023c650d25a4aa88f64344b53487948a6bed2754456c6c09771a6a4b2d2a5fa8b)))
(b 162
(b 190
(k 0x455cec5022d1e8a97582a935c1cdce98a2a5487f4585d12536ad)
(k 0xe726ca71b64d9ceb149d152a4949fa28efd4750b43d168aa4207362c551b53d1d73c941547b9895290833ac5362530d217211bc43d6254bf5174d))
(k 0x4c4c5045b049b46d623f9530f39d0b33422c9b569313861e73bbce93ac57e4eb7ac2aba8e92a6e97849c971f62982549311ecc14852f584a91ad1b879cefd)))
(b 84
(k 0x819324d8f2489c27da9cc51f61d8967e8c673873936fb1ce3c903037087e98c8b40c81b9d9aad)
(b 77
(k 0xfb09b48a06849c27d8949c29b4849d549cec53344d9fe788f14c52110b78b9c369322490248885c0cf33ca6e5a0f325c847b3c410d02124da4c8ce4a4f13ca6e3eb1)
(b 182
(k 0x7eab45295a66cc4489f670c848b0fd8d8e690a329caa20fda6a3c594953942ca94588ece4fd12c73424d6b1)
(k 0x334e13ccfb2a48199a798cd909c2b09f622a734e5ce6b09d549823f4f342d03334e139d627d9ec7084b11d12c3e7d1ac8f10fa6896929aefd25d628b))))))))
(b 105
(b 163
(b 180
(b 111
(k 0x3e9a6911a4510d644a323eac41252a488df44b341244fb788e6fa160db1f37d0b96922a11553e91211cee045175124385c7d2a30b35893d3d214b4773a4caa9)
(b 119
(k 0x2664ecd3ec8d3cc0c64f3e8e2239123b90635a9a066cccc74f49cca3ecb12247d21303a1845dc65aa9)
(b 87
(k 0x1031193eb4c6b264b108c91a38bed427990328552cb276a6a52276a6dd64286a5a8c835cbc359423ec64194963591c11eea32a526598ee21cc6b18c6f1623589a69d4c448d71f2b6a2cd)
(k 0x1e6cd2c4d315d7d893912fb42ea2a4ac21e757264d311f489196991281895a070f264ad54d45722aaa19231d05554a5e3ecb444a5a48996b2c6434952448e24c8799352269c859a6b))))
(b 190
(b 162
(b 111
(k 0x149475511825492b4d14986d543ccd63491a458e72d)
(k 0x1972d47509304d35544659a0d7a6abacd304cb554d7210b9334c15352db8819b5db9aeb19b0a921963142ea28b0aeca516a4ab28e95990a12c7))
(k 0x424df0d75c9bef32646ea5a0a990b5cb715479246123cd332a527264896fb34334c145a126396e939bed3))
(k 0x85b3404786d75610b9334c1b8e04a6c85f696a2c858b1089a7a84d308695aa4c118df690a3ec7)))
(b 187
(b 162
(b 190
(k 0x4d8cae4ad2848949c2992244b04cb0c123906379229b12b658551c5824899a93c84225820ba551f4791a46354951484790fc4b12b849bd42c7)
(k 0x2e3ad8eb02869268b0d28eb1c669964d98e42e431b))
(k 0x31cb1334ef4249b02e2d3979c4b160854c6d0d3bd9a65860aa51b2c5362128304f50b7d273bc54b5ab8c6c6f63c0d21))
(b 181
(b 162
(k 0x5c45ba9241ac24d8de6597225917638524c75125a19937715d50d8c854983575652d3cccad24608c15499a3c9a77390cbc97a1e4489bac5e62e73d4ad2d5483edcda71b)
(k 0x484d343d25139878b7849be6385cdc637033844b55248a3290890b34b93044b26cc7848b8d44c7524426e286ce4931d2658b9c5d774dc4b5c874a456e29b0966c8636f3))
(k 0x5741f70db8cbca55644b42cef4e525097b3506b8952319e709097c269a499fe1e51b24c19b4d55d4fd9a128fa5a2546909b3c952348c77347eb32f7d94b21))))
(b 100
(b 180
(b 166
(k 0x16586a11c48947c7e9ce3d996639c2232b95452731c7b66a140fafd618fe4d9ce8c9625cb4c49d6e6399a38972738628a8b907b4b8ee23906c71fcb79c8b70b0bf446c72e516a9)
(b 163
(k 0x10b2a48b32c7329e48912116b1548e6cd2665c99a399ce5498e588732a4e7464b18fa4a0b3472c4a928eb74964ed3)
(k 0x272b710d8ca121530f6399673b8431c96cd2e411925c356e61a623999a588f6639ced3)))
(b 166
(k 0xf2aba3ea9284b94b40ff355c936939c25892951d73575274b5530f454e70fd6195260a1e5c89b8a9ced3050ce586549623d9ce6588fa8f394253349d8edf)
(k 0x63c9d1f0915c98e146c758a3f0f45cdf09cc5d3794a3e93b4ce7084b5e3e19ac72851f9388fc4da66fbf4e1)))
(k 0x42df6548fea11dc932144a5f6819123f90a69895a9673a4efb424f325284c0d52c72441a499569a6454c70fe349425d2147da4cd319d52c31e28e9a612db8c2c4b34d622431d42c879f6f142542b7))))))⟩,
⟨(b 90
(b 162
(b 91
(k 0x22433d967ea3a6a9ea5c9b60ee8913435077b48aa7aa4661385ceb31c4e528c379063b85c95cc33885d8eee744d470fcb26ca949b)
(b 112
(k 0x19efd3d51911938a9e799867ab2c505e638a3a7ab543b8221ae268c8fa3094a06b8ea327e92d734969e1fa2b294f530d12e7)
(k 0xc705d3089a42b9d291dcaf0d26395ecb38c3645ab5a962eb8485a324b4c77398615e891dd6ea5)))
(b 176
(b 163
(k 0x2ac991094eec29d2dd191725294f33d6139c6b364db8498f473cc6995e429c62ea3e444a39c688c242f34d195298f27)
(k 0x5d294c3cbcd947d1d0ba1ce2a99eb9194499ca9dbb849c3dc22335d4ac894d51f53c4251282a234710f8cb854af10a54752f9a85d51e7ea7bfca093a97a3a9d972f3))
(b 148
(b 163
(b 186
(k 0x5254ae9057cc2592254a3ecac1b29361d19528fb1f274f3)
(k 0x1574ec36e8e95adaa8aae859be79887aef1f4ec24579128c9e64e96e6f8e24c94ad50224974728c61265725293ae708fa8d2b65dce879be14a5947eaed3))
(b 159
(k 0x49cdeaf26cab2dc2755e5b99669a62739365dd0447d5e4cc2c0e2678ed5e5b93693050e332788a169888906393a1627a0c951dd611c5198494d1433bac28ca7b114551742dcea5)
(k 0x111464a54c4e712f57a321613bb9ccf4654a55937090e173ac693a6258cb749ce724c991264cb850b888a0ae54d049d56e73b52d3d0379269daad5c506ab270712655ee184bcceb)))
(b 134
(k 0x55cf32ac0eecf7ea2282adc0c2fd51d6682b9ccb42c24d4a7980ef3b4c94afd41511738f33f56e65c9c1dd660ee49acc4d62293a8294a951d7a95ee1)
(b 190
(b 100
(k 0x5bba489384bb39d0b3fc7f8ae4e926699c2a3)
(b 112
(k 0xf144c3c34d2a67bf40d6d55795651926659a6ff1aa2a96e4292a4999651a76f3)
(k 0x1c60ae93843882a6f8146e6f30e4710e287ae6959d9fe1ceff1354fde2e149c444817092a7f8d2f3918e73cce14d52332e169d)))
(b 204
(b 92
(k 0x1fb770af15a74829be7ea1e7ab4c0c2a55b9aa6593a938fd699c48e9fa24efd43dd252a2434d0f2968e85a0b1f22284a4e918ba85bcc529e21ced38295e79a16e1)
(b 99
(k 0x34e2e4ebfce93ac891ce6993a44bf50b384f3)
(k 0x156aefd47493035859fa7f9a6448ca23efd47a7485a3e939964e873a4ccb4c49d49de642dc23f512b307ac74fd4153a2e95652a225c86116489276b5a3e9d2aca52e5cebb)))
(b 197
(b 92
(k 0x33ce127481044c5d27749c29fa1f0547ceb42c4e9c29da3a85bcc4e90b4ed275b9a66a9ce7992343ca5175c2f5)
(b 64
(k 0xb7264185e665a0a93a126a96eb326ca50617396e65912699c2a3)
(k 0x9c9ea889e71d0cf87a4d050b77ac2c8109dc74814ea165283d61e7fa75262cca53cd0b24c2767eff73aec4753214a8eba52342e0a8797727523225fea3)))
(k 0x24cf529f114141be9d7ea0a7fb4c5d1118e8ba52a1e82a16e123a4e4a351c8b2756b7e9c285a327889cae4d30fd1f4660ae7))))))))
(b 96
(b 146
(b 148
(k 0x52bc5273cc9942c4dd4a79a3e85aaea4853ce3039699e69037c45e6448717a9e2af0e281a3279a4c26d4a789ced3)
(b 176
(k 0x10f0a573aa6879e69910341ed61c6f140d19a990540d07529c4d3)
(b 190
(k 0x12d40c8c351c41a4874492a42502f134ca50e7888e2579a685a325194b05)
(b 204
(k 0x23287d4d23294e73acf31029aa2e8e94b0716b48dce7894a8cc1412b1940a0b0b)
(b 197
(k 0x2648142c2260e246f342c7388a521c48920c87204937a88eb3d0b2060abb07d4c893444e240a8c1bda648d05409e68586942d0724ce295)
(k 0x24e3aa79648108284a998ea16409aca51078ea16819268f))))))
(b 82
(b 190
(k 0x10b083ba493444fd4650b5b9c6698d295224471f41e956339067593e259aca51ce33a4e2c9d6bb07394c471ad3e26c935b8b7758eb34d191660aa3)
(b 204
(k 0x1927add2669a0c8505982a8c2de7a828d2239d6217378c9a60a21eced1f41cd31a5d2216b71a48534cb2950e91663a9c9d6bb)
(k 0x88c748324ceb0e25190a214eb3d48312783a12888d2b7093cddd234a162cc152b3d)))
(b 74
(b 186
(k 0x107528d7130f34fa068e8b28587edaca538c937584fa247d82a8c44c6340d4a28aec2c6f33f53e858b28e888a8dd607efd42c935ba543f6c613efd40e72425d6699eae5)
(b 178
(k 0x2d65592c8ea5e74a1e8290541cf143d1d24e7a952947ea728ea1e828854151138c939ea8cb08af24c595252d8eaec3ce127aa0673a9ee5)
(k 0x858e46f24ceb2ec16ecb9dad66993b5d94a1570932d1d4d4d351d2c32c6b9d831214e35197669cbc3fe6a759114656128d4f2d69d9ac957ea7f1308cc3dfa339069c9e67a9d6e5)))
(b 66
(k 0xe510e8b9ca9baeca309545cde259fa5194a9b834a54a349ca5a589bc14a53ad1d43e2605f5ba14af43dca89)
(b 58
(b 186
(k 0x48c2552d133944993e82a3a994bc951078ea82b5aa67e89dba5231642197a06416263f49f554eb40dca89)
(k 0x16576df3949933cf3042a54e5679765184f60b6b394a3738cb394a32145979a247e874a54a31e6439764aa1f2f0fd5bb94829fa75a1f134492737))
(k 0x5923c831768ea964f9e6418f372a1e89))))))
(b 108
(b 162
(b 86
(b 99
(k 0x1030534ccb3ac4d62a7eadc73a071d11da994ae1)
(b 187
(k 0x7a936930d97091ecf)
(k 0xbfa56e740cd526ae109373a4e989c20cee75d8da0aa932acd64092c172e7254428790a2466f4d8aa0ab5c926e73d4e138db2529841268373a1e5b9b68294a770cf39d053590e8e91ecb)))
(b 82
(k 0x2562c9850508f739463badc33d265192acb20aaf90b03054e6a919654f73b4c73a168ca5210ecf39cf1155352ea06e1)
(k 0x19f5781a4c4b606498932ac955ba1e1271939dc26113e4a8d2528279448523ca3069bfa54e12941852a918ee1446749cf542965ce0fa9f246691149529536d3)))
(b 134
(b 146
(k 0x2929910e3e8ee368934451d54d3b39d1252893a4ce71dca54cbd41ca162a87742c0eecf0ca4c42e0e49985325283ba3293295352bd072a696a0ecf26d1303)
(b 66
(k 0x19c893cc24e728bc0d0513b79a3a85888bccdb42e2e81849964850874990a3b8a22ea564eb711581a0a88a96959ea85a3a2571f3a4f34750b07781c164ee7)
(k 0x40c8339c79894c756b61e0683a249f07ec3d1273887a26061cf032547d4a64e51)))
(b 204
(b 82
(k 0x24d1721613b79d5d6e8ea2e19517165ce829843cd6e65a0b27087186ae5d946188d693a2428d122ca32d3105739e613b43b9d353ce0e21e16e1)
(k 0xe1465053a4fd4dc5926cc2951444a94618824dce9ba2e211546b28cc27994a93810a54a33cc6b295c289))
(b 197
(b 92
(k 0x82a4e8907aa6e1e82820d268983907798ba6142c838c22a9eabb9a6247074dc593ce4e81105679ce2ea0e79a163cd0742c24de282a0e2db3d32e1)
(b 64
(k 0x1130d1e0e990c2849968296e69a045943c23d0e789a608ea31dc8f09383b3d3252b84ff)
(k 0x70a24ff083aedce18867994a321dc2990a34484ca2f0740c552bd273d50b3ccc22164394a997090740d572472742cf5385039f)))
(k 0x20420d3220f1d40b9c5104190251c151d73b4c08e5d40a1e82820622f311e2cbd435c15328194ae1)))))
(b 100
(b 66
(b 162
(b 151
(k 0x7ab4d4b17425d8e839c4165e31d4b4466be42a6f0512b458b238956429264dadc4d5a663a0e2e9034b49331ce2e1)
(k 0xb2899127143d0508926e1e8eb4c2546369a4e2621b4753649a1625cc74b49341d192bce2e104738a0a11dfaa489526e32b7))
(b 148
(k 0x224d345cf11373c45969c3c84912eb0473f47726d0369adc459ce13545c64e77aa86e1)
(b 176
(k 0x7ea0b5d6fb4c71224eb13d5b91e82a33070fd339d73709983911265fa94a6b27103c392746532a59a6e1)
(k 0x898391c8f164df12e2ca0a5783a4e307414f15b9d73d073ce527829c275893b9d0334c9903b9c5cee18395e878e73f5073848923e96a30a373a06499bebb))))
(b 126
(b 162
(k 0x44c14f5069478fa4088b4196e22c632dca344c647296e40a069b1063e8214fb6b2c8ba175124a90226e6922505384ee1f48920546e7)
(k 0x40bfd2f3f5031e2e525513116464265362ca1ee57aa5e51a2683a0a0d4a3264a5a22e54bdcee1))
(b 84
(b 74
(k 0x51c49e06448775ba0aa30fd40f0e7a82ca4d0393b945ba2e1fa8bcee0624a0a16ee91269dc0d1393b644f84b6067acad47475267595e8282aecad95b9e2fb)
(k 0x40c9b24c993ec33d2781946739ca1dd0344d1d28df65ba24d5))
(k 0xd9204c71061ce78c4ce53d48394663c0ce24aa4c23251cb5078191928cd92bdc21472d20c67524c773a2422db225c2234789a06186e51ca81a8cbb18a4ce738892408771064a9c43d1256edf))))
(b 94
(b 126
(k 0x829033d739faa3146e544c51d465da067e88ca06a3898a3729c49b)
(b 84
(k 0xa324d030c441546499844aa040a303449964993641902d90eb309fae524e309fa4993713)
(k 0x10b085995c2a324cb92bc185368b99e73844dce65a07474dc9342cd9394e240827b0baba0687a8caf364f5709b48b902269268992a729aa146cb354fd146934164e24cab364e52ecc2df)))
(b 112
(b 74
(b 84
(k 0x40c3122461124f33ec1a5121f64b2249521d6eab34c829d620f3b3f56ea30930c6269f9fe6586cb9c933960624e2e9b89261d121fae54bd1369873a3c89464d31f5f69f)
(k 0x1f633b4caf087bed0569a128e996a32ac16e6d5584b1953e49a2420eb73087ea0a7da8da68b95e95))
(k 0x11928becd92542a9b2164d94a9b64b95e611b43cce525427de71755c2dd566133d0a879a604b8caac22c85739e69f24c95185f689))
(b 105
(k 0xb77ea0a092394146f3945d939c51750c61)
(k 0x2da04691072a9fa710e983a0a349f69a8d623a6cbb0e1a593e97a3a7488148c38a5e40a326332e0a1c5fa7288127c714a5353f51d06391a6a728e2590ae9748118e328eb85f6a3)))))))),
(b 117
(b 171
(b 98
(b 151
(k 0x97af51b4f424f2f37bb50311b4ec7c404d749)
(b 95
(k 0x594f14e5414c4d323677d1d2d49c34a824c8ea17b1349527978ef629273312f778f23ba4f1f0a6dbcce939273c83a91d2d535254e8969a52f1b49d24d7b0b)
(b 165
(k 0x238791a506b74a46f0ac1852727506ab141818a0a54ab156a8afb334c65e8b8a4cbd2b4b5274c42f5064e8f281d06166b)
(k 0x51d1b4c4f93acab011d3b65536e24cd274c50f02f49741419d6b8a62a4cbc2ca83a89f275a071b3588dd2d272756e107651c4f153525525570b))))
(b 126
(k 0xda9b2dc25536739e6a309b3ce665ea742373d73a8e4a93287a02a5)
(b 161
(k 0x2ad3346d1725e8bc9d2351d1f2968bab2f33c4568994953a3c97b0b)
(k 0xa5325033bc4daf410b35af50f5684f91c971bd3a529a41ea93a44795699262848ab50b1e4a539c56a16159ce0e8aa21e794da74d31f1ce5297a3ad3693))))
(b 159
(b 98
(b 165
(k 0x4d446c8a8316cab06d6c9a68bab692a060de8f26c832953187ca44ca8286a26878b2c3d1340cde8b98b33)
(k 0x2caa0c4c2ee919ac3d0345c51e36545335952540d3b34e2691a2e0872913536a4ca58790f46d354343260687acb390779ac963e9b10346e628fa2ee7))
(k 0x1359eab4932741b293c6e5281be421f0126d4752b4c264d25b834cd5273cc913e4e7569a64990f03cc347d699929b50c9139d4b1f))
(b 151
(k 0x5e8d2699e67bcb448932b0839a94ab40e625ebe5394d413599af54213ad32662e2f49134c9917a3493295034a2d7a4ccce361573d081af6362933193a84771575ea364cb0a9389927e922dcb61701)
(b 161
k0
(b 155
(b 165
(k 0x1411dd2912751b4d0b08b97a5a95a0698a4a93a2e22d1b32d27436525c5514b5491bd814a48b4c4436a3419989edc5294944bddeb7a9693d05310b793a360af414593a5ed2616a1)
(k 0x969ee9b0a8a82ef49d370d05d4bea298896a4de6529a693c3c5b97a26d0d4cd2515112c8b26c1a517579492f22d4992bbc4da7a92a921b35d5266286a071b2ca06faeca66235a7a5bc3d430b))
(k 0x96d44ef87a3e92a6ceb13587c0d431252749977c2d273dcf3))))))
(b 157
(b 180
(b 172
(b 114
(k 0x2acc79eaab0912fb7a9e579f23e65b194dd0d12f16cab43e7a27b854ce9e86a6f11096a2c7779a6e348aaa858f31d733e65f31)
(b 90
(k 0x8faae96ae2a89db3d555374d50d1434ca1e9791f43e96a8c6431f1fa5932a1a469bcc44f61ea1a3e1dd5597a6f11)
(k 0x21e97a1298a84ad2c425e58c65098788ca2d3273a626d52ccf21e588c3c7d4f2c4d2798c23892d185554c511235329d)))
(b 100
(k 0xa5a8e45b4d0f0e202aa2e5f193d53539d1751da64da549d022cfa39b4cc98c922a1a129884f4ef0922c9d739371f)
(b 91
(b 72
(k 0x435ea9ca633508d5ea9656a7e3891f4d53b15d5b9eb65879331923e9d9328b95d2765ea3a6ae70f584a32cf)
(k 0x3d66abd1ea5096e91444d302ac654216f1939d115ea7c7a9e6888915b4ed34c972de321769134dce4a59e8b02c9429d2bc611b87308f39bcc77224995e857c644655eb722ce7275a695))
(b 190
(b 92
(k 0x17af3425390995589e48a1a96c644e97ae713a7cb3c0d35ba2e329a9ce9c9e6232572857a6797416d5a39aba4b919579365599e39)
(b 72
(k 0x46a7456a4511174712de5791e5699e4d93abd02ba8db7c3e3288a1a9a9cea10af8ca3e679ce157a8c2529435313e6de99)
(k 0x711dc9f5bcad3bc9933c55022ede38c64e750b4c22cba56884d1d124c8449cc8f46af41548d9987288932568ba444e74653752e3e911198793e8fa1a9d)))
(b 64
(k 0x91324bd2dc47cf918d22648ee5e90f47cdaa3ab4d309dc3e3273a22a3a2ea103ba55471a57a6987143d1f1a6e750879af4d333d3353)
(k 0xdaad2ac9726c7d0369a5129d11f34a8e1c8e273a841b59e8ca3e699e699))))))
(b 174
(b 190
(b 175
(k 0x2b68d4a4d54dd331aa46a531913b0b)
(b 179
(k 0x54cab525394252d6844ed2d36850adcaf34c63424ab998a134d2d4ed534e52b6112a4e942a995d6a86d525652546955a5351)
(k 0x19e9d434276a26aa8a679572942d3912923d82558a4a3513255291dcd3a8c2535)))
(b 175
(k 0x4644656e649e655aa35304ae9576a49361292dd75498ca4cadaf654c598c93a4da3ea502d93ad5b8abaa49560daaf9b9230b)
(b 195
(k 0x9dc641b55e2e838cad1950919175a75311684a1a949aa305192455b4cd1f235ea9312b84a6a8ca3ea5)
(k 0xf50285ea79b248fc6499a99095292a67d349342c12b2b4ea3269a769b92b29493868abd4ca53565a09d49a2d1912da9a6c22d824dd4652ed))))
(b 171
(b 190
(k 0xdaab25452d42568af559824a99eef21a57956c90954793e57b4c4650b27d56798ee94a1abd113235329fa965e8bd52485aad0d4f8931c4bd284ef34d2a9d)
(k 0x1534453f51cf315396a8655e66509b28ca5694a8f132952304ace5434994b1706d738f3649deab92252852bd56f515292ad53a199f1f14f999daa1922a5adf0b))
(b 156
(k 0x4b4f545c55a2719315354e51f1539caae8f98b0d09fa565646a3e998266bf2b60a5a9791f4bc86a5ea998b3312b3f4b633110b796aa29885461b334c52f88a8b0b)
(k 0x4662ed34ed574cc47d3f34d267ba86a899262c44bd0e7465515e93a267119f99e8f94aa18aea95a713)))))
(b 159
k0
(b 172
(b 97
(b 156
(b 175
(b 94
(k 0xa3559f4274765597a4d9172912798c3411d3b1b0f24e8dad5)
(k 0x2b92636a112f4a92246af49d2ae979e4d5053e369492297d754253ca154cf243d3aaf85743411b314a69f1b54c9d5e9a40aaa18685ea3d3a6a8a9a54f2c5))
(b 187
(k 0xd28b2ac1a5362d8e65e9561ab1b3b4991e53145a844c8d23c95a3e81e6a2d550982c7)
(k 0xab0d1e48f4bd31509224e95eed30287a6a1576599a624bea202ad3d33b2a6aa4a849d2be364bcd554c5465e989331b4365b1911955a622bca125a92a627909b4c4f24cd35aa13153542bd2be3709)))
(b 180
(b 114
(k 0x4c9aca12dce7364b69b24446b274b7a79a4424b7889cef324c0bad9508ca888aa3896e4891a4e92612f2bdb5110a1b69274f34bb427b69739da848c794a62126692748d2662303)
(k 0x88c0d1953d0945cad0af35a64950473595e07d36b1c9a2c88a1952d3491a9d12f50a328884bcaea1445da91))
(b 174
(b 155
(k 0x7923c84a22d55bd314dc2a32f81af44451a809469d244566226383cb1ea329)
(b 165
(k 0x6940c3ca1296ca42f67aa9a529b88f29e99a57034dd493c9564c52208e990944928ceb2453b11)
(k 0xa34ec445358eb895794a6a98813ebaa101ae05423b9325191a569e434a742ae695093246af62303)))
(b 114
(k 0x1ad4b24d030286072d4c5cea48ee48a524a52d6395e2bc95314993ad2724415d424a8d648ccc9d88c05193cca998a4e9da759e655d2d2852f5cd555bd194c52b4a60709)
(k 0x4cc0ceb3141a65a4b4f220a5eb78b22bd3238c0439d1180a12911d60fa992bc79809114894327)))))
(b 87
(b 180
(b 90
(b 155
(k 0x9aa834939c1312bcbd43652ae9ba82a1a629e8b9cbd5750ebb11)
(k 0x165a8cbd2d43d4351450e3e2a31997a1f112929884c55b2f88aca94a1f010a0a4c698c89ecc62292aaef325e67852d4b3123f4555c2b5e64cd25ce2cf2f50d1f888b6d254b55e52f9))
(b 114
(b 70
(k 0x88bb5193643693b2f3e415d424c9623293b4f065abaa6a1832c4529a7ae703)
(k 0x20649274590d9368e2a102dc92a197a1e2c8e2499e6309744a8dab109250a8e87a5e8d0a1254c2589264e8b22e8ca99))
(b 96
(k 0x8d40d0f18e4914f87ae69196448d0fa9a6ea7a9669088c0e1e0b1779542d45c7b1f492308e204a7152c61234e748cd2a10ca3884a48e191844b2949a468b22ecd299)
(k 0x131aec44888a12c6caa2bb41b236cbc4a61e691648d10f34864cbad9979254216787adf193b5113cd620ae5d076dbc63009623e59e6d1a49b23476a229aa82283194453123936614cbbca5))))
(b 156
(b 187
(k 0xf248ab49d1113e4b63ba5a63926991a48fa22a8a5a63ac42aeb187824d3d173651f3493255d514c54556d4f52e5ea1)
(k 0x97bac24aeba0a8a98acaed3e4b2a82a886ad4541979db190b19693aa893257d5d4b55186a5f11))
(b 174
(k 0x196c780ca48c85728d493ac9324652ed302545813ce6eaea5a989562bb81406522af3506dafcf55b32b5126a9ea6296a5eabd760711)
(k 0x94bb42464ea8a5a81aaf11355190f99493a81af44466e0e727949565bc6924418f114cc9d4b4e881c456f3ad0d4a4286069b9624ea5eb78f994cb49ba2286a457b01))))
(b 156
(b 187
(k 0x21e6911192a4f534cc4b55188d7d3710fb7b2693abe4897b2f079276224d956525f25e89d1554357)
(b 207
(k 0xb716ca32acd5086ade2277092938f26a87b4e956a1)
(k 0x12f46d6f191332ae9292aa6a2a5b0911b848ba3b91992ace399ab4129a46cf9424ed496ca424f94b4ef31099c3525ab9b2989e687a6a48a3e9784ca1f532aaabcbd1f4ce3711)))
(b 180
(k 0x154a110f50a4e7ca3e0d32d1759e1db0f3ccf957a44444ed4a4d2499f28f9e69d2645081ccba3191a4924c9997b1e177888e61e25ea10ee57a22a8bb451d6ef96c835abc772dcf955de6bd)
(b 174
(k 0x4dd09095d4e1223d294c413a6fc0a4f3788c05193542cb095ba629481e703292bc84b54bd129a8aa6baa1251a7622ed)
(k 0x25288c04f9094a465e0927c9429d25ebd364af80933331293ae5e13b2954d371e602a89328fc9cf3))))))
(k 0x324914bd4b1e527264c539c29622f74cd254b529193033ac31632594f34bc9d4a493314a898a93c3622ef0b7a365e9489d81a4e73897b24992442665e8892662a1ea5a75e709)))))⟩⟩,
⟨⟨(b 162
(b 98
(b 190
(b 88
(b 87
(k 0xc13248515442bbc489a446c9a0cf19216561885d1456e38b4c15d8cd8d2726875c64fd4356e8a88cd755142e56490b1d766e428e2a395b03)
(b 111
(k 0x1f48c9fa8499c77924912145fc922e90b2706755a1a20e8315)
(k 0x20624a7c751dc22b511ccfd525094f89b39d15425865c99c2492a3babcad08ad45063a95a49c5d1bd3e75a143bd3e3a982b7a12938b1925478a95e91)))
(b 151
(k 0x96a2d5d49c8bc944aed65698a48996c6aea96a4e4a8f31927a1228b25c8520c9eac2a8ab29fb589ea6e98b149bd1c596a2accacef15)
(b 179
(b 87
(k 0x892acac691c50f0ba2490a348e215d77d05d76b0f2154912e90e2890a2c8249549b51d0f378b1bacd2568e329103348de338e2a8a5a283633bd511c5d6cb)
(k 0x11512d51196ab5049b2dc54522848563c86f19c851e5094d8e611d6e9f))
(b 116
(k 0x86cc50909f84909488ce38dac0f2b97ea8284b2c3f56e95a7aacac2a883cd1e12a4887923970fd879e6627712b43caa2e4f28a95e22a9f51c591e51729)
(k 0x8b47244393ac2b35f8a91678a5a92a4e262778483a9e5272122190a9f21e75a4e8b94a6c124ba5c872348779f4b953cf24a8ea3897349cc54c4753bd4f4acab0b)))))
(b 180
(b 172
(k 0x2dc612bcf51544c6be8cae70313d81a9ea4a5292a8b0f)
(b 151
(k 0x4940c233c0ee2ad3d52745491125465167aa2b4705da3a828b842d1d17698ad54c9f24e072b)
(b 179
(k 0x7145ca4206cb87ac6a3d4cb70ad949228a9d6a396f65035d44b74f9727a88f4ad1f43c536570351d16fd1721731f40cb72451669a2b41)
(k 0x3d4b8ac65bbf545454f1045c3515a0a5278aca9b096addfa949363ac9ba08e281c9d0f))))
(b 185
(b 172
(k 0x15f739d679315154acc914994a2a98c3c325ceab83c9f55745572045cac93732530f4c4ab03)
(k 0x55e9f1748d1f4ac11648b0581949298ca4e7a92b27dce9322eafa4e8a8abc5d2781a3f4113e4ad2758cb92463291a128fbf44552a94842a6c93b9d3e618c2c5))
(k 0x1870b47d0f3a5292bc4258a3d616a09ce7708cd74aa46a1657a7c2b5478ca16216553061e8b))))
(b 106
(b 87
(b 163
(k 0x43c938ccdd2b47d273250b55c29eb98ca06569228fc94f31194495a91a167988ca363e388d3430912384ac64f3224772a95a2330f3ace22dd2b124712b51b1b)
(b 172
(k 0xeb40d2b2b4f30b7a795b1b32425b1b8c9e2c0aaf0f)
(b 91
(k 0x14181a352510d7b9d6c121e38a4a4895b193cce7)
(k 0x129239d67ba9b19454f54c4b2a4a7c87ca24ad1c5569683e53d198692575d0422af74aceba0aca43652739f2878eb089488f22a8e2a6ae44d1a4af43e326f))))
(b 77
(k 0x24447d4748a46859fa3a8086967925c671ce6d10d4d92e551258a2137152489216fd2556e38d0d0f0a8cae1a96a2a2448d5ba531b08fa361a06faecf52b435295262af7)
(k 0x9347c9b31cd31562dcf74951b42d1e3d8da378235ea73bdceb2b526089a1c652539cfd43cf348ae4314aa314b77c843c64b75c9436998e244fd3dd0f42c6f5792695)))
(b 118
(k 0x21ac133a2495244791a64a8ee4550d46527429ea9b022652554b8318db1939c9b27d27488ce63824f15319ce4da543e8c6156329f1850aab085479121cec74f90e1a4951d4614d926ad)
(b 104
k0
(b 126
(b 105
(b 92
(k 0x46c754bd0f464fd06b84a7c4665e868c6609fa939e6b7)
(k 0x1d516c11b4f33d5412dc448e2479263c9eaa090679ae420d415c9163a87d31d094653e22a8ca2c4ad1f5cbd49f31dee1373e9132f07d8d982fd20d6e8d))
(k 0x12b2f1092565e8a810d1b3111942b9d151fa608ba319e68aadc23289b58e70e2288f2a1a8ea691f1920c960e31b9487e8e27d1bc9346a2d729f32497))
(k 0x4268ea0abc7ea8e425150ab54632a09fa98d8e5eb93250f))))))
(b 126
(b 112
(b 106
(k 0x1e63ea44953ad0f464e71c4990993d5fa8aa1e3e92a8b1e68788aa44de739d68f0f7469ce7e9e624471879d693)
(b 97
(b 74
(k 0x45509103979acf724cfd23679a1e7f9ee3c9fa84c4445606e72067b9d68c87bcd5193f61e1ee7e92d03236368b)
(k 0x4bcaf22d125292a4c8db1707d879ee7e8c616f511f537468993fd370553596e448fa3391636c3d821fe499ac4b1578dbf4b77987bc6dce91))
(b 105
(k 0x3f56f3743cf71443dd124a9e6418614693317046e5ef7a387ea2e1e889c45446a3e8e20474789c9521c6b1ee71226320de9bc541565e499fb0f3d58226f1145d1924c47cba8da6f41236fd43de691)
(k 0x117171bc796092647906739171dd373fd19034c3d1e8a9262730f424ee3cb0522a5))))
(b 152
(b 98
(k 0x46c8d2746c49e5e27c7112b4896e33a340ce91a39063bb9ca08963ba525bc9e36fd282a89362771b2549f4a64e60a4aabc242e69bcbe2a939d70302ac565e4947746d237aa1207b9cb05e30f)
(k 0x4253e9149c953f48d12a209321ef2743d034bce21197e8def54bd293cd22af))
(b 157
(b 98
(k 0x1518acbd3939d1148d373d44267297c5c244e212fa8adca896e7ad1c8346a2e73c6c46dfa7a8b746c713d5158c94a36864d6d2f1dca51929794a8ad1c1de727a93a45a55830f)
(b 106
(k 0x1ce7a9dc954b51144d093f48f9e68c9ce388cf1b1264e48b24de6528c64b8db0f)
(k 0x879550962a444e582051cca8b608ab0f46d1f234e73d5222230f2351b39e6e236f72544f9171920c3d4ee8db9c5ba12879ea51c954cd163d93ac18ba9471)))
(b 117
(b 98
(b 151
(k 0x51dfb1b45cef13e9c92e88a367a9f315)
(b 95
(k 0x424ed46ceb0a893f3347eba4550f98a6a3681c44a45214a51846da38612147d1c4558dc0c6291a0ab1f1b5263a94af5)
(k 0x25f1546c8b3ac46e0687a12227477aa2327097c25de08ba3c6dfa20c8b1bc5b1ad2f8182ddfb1b44451e36f54e4eb9a83f6274740d312540ce91a392af525eb7a067a92a8fc6e4e8d)))
(k 0x939224ab14444f5478ee3e5171448f1847d03b9748f28c9d374692a0977bc551b27cff1f533254fd7381e63e2092b272364a985174da9471))
(b 97
(b 177
(k 0x8b9dec14bd434653549ce703c90a8b9454a3895d4c547565274d51946ca8a32888adcc51b5ce6a2b7375cc6725dcf2f50c0c51d17289ce23eb739d2238bdc2146f488e28b8baa9926f3)
(k 0x23620a949d254994dc295ee7e9e69139d170aa8c9ce154e746ca50559792652a346d81a1e12c8ca5a84a4e92a228d25ae71e5faa1))
(k 0x1df090b64b8de8891a41846e5ea149cb173be50f11e4192662a1e4d824687473150f37a322dd0f9abd42223948848d049758a324996ef3))))))
(b 118
(b 186
(b 117
(k 0x136511f495244773e4932647109b4293a10a8f1dc591f4c247d221fe8543c913892aa50de1eb310fa9b39d9240d0a4a8714883ba6ddea1)
(k 0x84a742853a2d8ab42a7e07c98c715595c4f1449b0852d9426f1cc5b9dd23153ac223094293a509de0c6951347724ca1488a51194289a91324a18fa169f))
(b 174
(b 117
(k 0x244126713ca3e48a94ad222389ea9a834a74ef184774d922a1)
(b 97
(k 0x31d3706785a324b8e24da849d055798e249877609d24d84e5824dbc54291)
(k 0x154c9144711d47d3bc612dc892644da842946291088a4c9758956272c1464712ad427b9b41b5e25b9565293a4998ee903896f373ca16589314e9e6749de182a5465292c4ab26d1f3cc9d3a52295)))
(b 156
(k 0x954bcc31561aa96618ba4c93b1f18430d5a4290330c773c4e7254b793b0b8f982a1)
(k 0x9579aac77295113f4ff3acf52841cec37a9d684a1679a75031ea097b9d3e74a32a12c4f38a9d620685a8519244b13ce3ec9))))
(b 158
(b 90
(b 112
(b 174
(k 0x5c4f54449ba66a3982fd)
(b 180
(k 0xa0c5424e2211588d8cef44d09979134edfa9f3d484a222273d4245d4565e499634edfa4cc8f1f53d46682af11e3593e3ea644c9fab1)
(k 0x2833909cabe825c53997c245865ea0c54afa7e89a8e9da664c88aa15112665e9bbbcb1)))
(k 0x1651f3f5331dcc151c9311f64a3649846d26b127cb299bc434b0c47d3a57848d27589bcab27c34cbd0f8a90a618ba9507bd05172bcfd5596e9c9ea49a1ee9))
(k 0x8dbdc849de4253a9f986648f29f17238a4e8b99230c3c2563622c7e8eef12bd150fab924e1e939eeb1))
(b 106
(b 174
(b 172
(k 0x25cb2c915988a5a53e369a9b4236f124cfd3ac7d4ea2a57a540fa8f3acf249ae45caea64a4a4a5d63f65a9f853dfa6d4a4ed3c6368b)
(k 0xf7126459fa11b819233d0daf74a42abf63224c458de55cf7499e46108b94a227aa4582b926ca51361373946e6a76a923d63288848b051f2554a4b47111ec131c931dd357ebc527))
(k 0x11b))
(b 174
(b 172
(k 0x262551d47d4dd2f116338924d8722ab244465a34a8e495294c51625e5551c7d4dd724b5114c5867911b96a6ea393d495154b6ae6d)
(k 0xa54bc6d09abd52688a5ea8a4e6494ac30dae9022d268c9c4f28d8ce5b81164b2a9e4693bd82b9))
(b 180
(k 0x26485819d328d144691f5922af0b368aa1192ac7c6f49d0a38a7c11a671cc614c8ad368e22a8a51843123f2742926c315ab9)
(b 156
(k 0x24aeb4b449a3e249154265e93834ab5314dd4785a7c1566e0aa34a16491847d458aba5f372b4f2b925e4da2aab91573a224988fcdc99938ad4c53751e16c3)
(k 0x12f147468722a8fac34643ad0b45586848b7a8e93cbc6d42c85bac2b617094fb24b9))))))))),
(b 163
(b 103
(b 111
(b 167
(k 0x42eeb0f41d270f985cb4fb)
(k 0x25a4716d0e2f8a1398ce3189c830fd8d08591d89525519690b18c8390a2623c870589b44e470e23f98a2c6b17587a4a84a5a37d0b47cd6939d29f2a290a8a898a29ae62f1))
(b 106
(b 132
(k 0xa4c67533c95234b91079898a37d1342cff5d92a5c95433de25da0a989726b)
(b 174
(k 0x2524544c58546949d52b0df94aaa54d241d44551a26789526b23494a62a483e8b235cc529b9b6c52616b0a0e98a2618cdf314b9335f248509525314365655)
(k 0x93c2c4ac92fb44c0924b85a967f9530710d4ac9618b09898fa4a91aaa8555227d254db23c6b27e16df)))
(b 141
(b 118
(k 0x868c6f344d0743d5120e4993a89aa4879524e92290aa2db07d23e52439063593ea88c6df07d438a7aa491418e6478d6284ea244a14e9270b)
(k 0x485052744b23475164d7053548d69110f7daa2799b61fed743d2b44d1f48ae4a1))
(b 131
(k 0x31b953ea94a48706bb3e1210e4aa44d787895c347143df683ae421e956fa56728d699a4284a0ecd)
(b 161
(k 0x15293a8f095552b52d0506b549470706b548ea858a542c8d2553b0f09124c6b2258a4a95213b0b254894ad071ad9adf)
(k 0xdf43d0749c4199a67829d84475445f20c8f4494219ab0a8d3a19e49bc49d18d5133437d8a6693a9f42cd709))))))
(b 131
(b 112
(k 0xd335e42ff44c359e63793e6dc2416d9a67c1c4899e90a62948961ad314ed095cdb66bc3c45a665499ea895195a0efb)
(b 111
(k 0xf98ea0c7929c951dd2b095358eeb13a4244c63b877388631ac6fa5a775891342ea2870ce38a5a2c8ee37c77959d24b4b11ca3aa444b6e69535872aa5429f)
(b 119
(k 0x13c8789149dbe634b4e5485090ea14b0f22cc646ac433c91878a2a52b116c4f1dc8b6f9ae8720e6992742c8d35d2b7d9e611cf384883ad2acc954d20f1d504b58faac9d32d08eb0c25be9f)
(k 0xc72151d311be2594a968d648a122d883b4c9133d2d0879d516439ca35b7d26117075452d424f342c23b4745b7d3ecd))))
(b 96
(b 111
(k 0x23cea7b24c5ac6ba2ab24a922729068298ca13a42a28f8791d5153949d1721f3144dbe92a0e82a1c26f0fcea8689a0ef1)
(b 123
(k 0x21eb11c621f7d16125afa87226f1589ad05)
(k 0x8798a4c475becd41418d224186b5ad590ee94be4a13d9e2c507b2c282a7d3124eb2be885cc5054397606b6f9ed21235050e398a0a870f62a282c9d0b359d24798d8aa3)))
(b 152
(k 0x63c74d324c3163a52a4a93a16b70d36394e4984c62edf49d6f07484b9)
(b 89
(k 0x5546906b922cbb17262894cc45b43a8c47572cf0b933e421b666a8cbb0b6cf98a8262a4c10fa8ae44e3b893aa34554d2544c4f4750e49887a35134c50912de2b7)
(k 0x7d22c2457262962a3098ac4f6cf34c5294e6286fa7da64886b1ec236b2631bc4ae12f158b1c37d161beb124d09668d6508989ec6b08798a1a35a8d8a1627b1ad0567846c3c27cd6df5b9ccf9))))))
(b 103
(b 171
(b 157
(b 144
(k 0x3949d3641ae56b133445d5235841a44fb0934893a6b628235f72b5899a310b77d93a35c75589ca5299b730cb418e2639126681b5124eb14b73591e4b)
(b 123
(k 0x9524c9d2450531c4eb84b702f3d8de29896890a66393682897396c2196671ec93226930f0919f9c2878964293a5b8a12c49124dae6b)
(k 0x43cc713ac53841d4b77d9628993a8d0898b93a6296231cb12dd1387844cac72c4d33a8aa4244ea7d9624a9c22c6913ece1729b213b173ed37385aef3)))
(b 121
(b 158
(k 0x224f6c51529520c8d095b19ca6ca741f5fe2247d72a164192a9109d938fa9ba2e7d92ad7)
(k 0x10f2a4506272741c8295295a1f0b0959f5621c5ca43d0b4a906df1655884eac4e50b187a45338599a1233d4ac7d2a438922b16fbfc489524690a2c8e54ad2a4ac95b941d61ecf15195c2d42fb))
(b 205
(b 158
(k 0xb93341fe915c8ea5892b470897da2e63b5ce127427485358aa729726c82aa248323d463e83aa147d1229d06b48a25aec5)
(b 164
(k 0x314b717c6b31c4fcb49b0d65886337ca9629ca1cb0f5b99a912265891ab9)
(k 0x4fd531310f899ca70c9c54ae270a1f0b09189a1687b7c5491a318d62149126ca11f4896297227b0f22551384e54a59efb)))
(b 187
(k 0x4895242b14cd49d050917299a1ae3f58a0aff058a5d9e999ca939be85a0a3a8c59d4b12258afb)
(b 162
(k 0x17d4f49f127b0d94136852458a5894a4b2a4b91ca4a8ea42cfc63a0a419c24f88f20d6e8d0752252b62962a7ae650a6ed7)
(k 0x5f438505b0c9c0e2c5bec2c3796e66b7c4cce548844b948520c955ba162d6853950b62899a75c2091359d4852553e04d5493a3149c4ec932e4d663a4537385aef3))))))
(b 167
(b 121
(k 0x2a415990d15fed72548549c485515d6b2b2a8a67a5a12b5f28c3f948b12549149c3e92244aa41b562518c68da4c3c0d68967a1633d5242c1c509524892b54d2a428ea2a7234ad1afb)
(k 0x37646959c27cbed1342c163413859e1ad695ba627cbc4a3096a4ee96e9f66ba2729))
(b 147
(b 161
(k 0x1615469b0f4542568d1b61e99a0f2142cdf11562a162271542d2295d048b86fcad3f49cb12761729)
(k 0x121434e142cdd44d2532c53e1686a1e6faa292bfc43d7285a4e7083ad3d2b215964acb13861afb12949a1aa29fe839f643d96f1))
(b 131
(b 161
(k 0x7d96f41534cb0b78aa5266a9a65a44df42d0f)
(k 0x54c2e2a489be89d04e921e2c4cb4a41b70fa6a44cd90a0eff063ca541aea8a96895ac4b91ae6399e588ea7088d2156f418a835e925bac495b1d07214a7a9a95aa2b91123a90a96b2e42fb))
(k 0x1f6bcaa2cb3c41f70d4850b49d96112736ea2a89895c2d1345df3290149a2b2e1ef112b2a996fb949c25b9e68382930f78b85074c4ff067789e655df68fa7683b2e42cf)))))
(b 157
(b 123
(b 96
(k 0x38c25b218eaa2719c2898d65bc3d07087ced968994b0506cc5c91285963591a52879ced6270858926951bc4b1ec8d2940b74ab2ec2528d77387c24e9)
(k 0x1663ab11ace106b4892a4db2c21f29589ccb724ce9))
(b 147
(k 0x23a5963936b1384136933858a18b314246b5899a2c596733e4126a943c9112d726f9367099a8f2a249862b7ccd3599620d21334f63848b9fe87b15369d)
(k 0x20c733a5450956d9064cc83234db37d3a5493619c7b4dc5b12c9b91a20f6d49c851f0957465a9219658a56df84869ca51541cdf749e63e4d326d0910d43d9612ccb254b18496edf3cce6c7)))
(b 121
(b 131
(b 162
(b 183
(k 0x28657934cca795295aa22861679d5c8514f4fa532d0a99590a3492a3cc1c4750f2b552939e6f9)
(k 0x2a68ba0ea7a567fac31d5050b11696885a854f4ae8241e630d095dc4b606f56b7d0b5458e3192b2b48d1a4750de3ba853709))
(b 161
(k 0x152878d6e3037ce58ea4a52282b145b7d0916c475e6879ff21)
(k 0x11d8383eb94550df17522d72c49584a16f30969489cac50f4fe6271a5ab081bd6266b1ccf18e120fab145c7114f6b9c695a529133642ff)))
(b 152
(k 0x20f0d085a92a3625394a4a913acf49e1e13b0b5c50d475278399b05)
(b 96
(k 0xb0dc4c6a4906f344d073fd0b025a447b0773a8c6498f6b78481dcf7614a443e3b3118cbca53217fb3c3ce427ca4e89a1e67a3a83b8c4a61e5b9067191d4a59f05)
(k 0x46d3c7722c951ac7d41cf34143d8fa35a0acf36407d86ca42148d2c49594bece310956be58e8396e7999e73))))
(b 181
(b 131
(b 91
(k 0x1f7214c441e42989fe6d99ecd34c1f6cf2d9c6358cf3fc2c2fb25bcd433a50f34e42b9)
(b 97
(k 0x109334b72e5214544fe7279c1d1343c245396396e988b712cf333642ff12a959be7f92d729ae0a13ac848d394955b87fcc5214ad72fb)
(k 0x6fc3c5c9c69898f0733c256a95457263bec5c96e4c4b76789636c4b3ce42ff)))
(b 152
(k 0x34cf93cd0713ea3a47052e493)
(b 96
(k 0xf6f941ccd4147992682adcbb2129183dd64b748498a1d5148dfe72a0acf)
(k 0x1f6b9719fe84a0a7b09f849c6829e6c713790a921499ba345b485263fc8719a7da4ca529c6338507679167c936518930fb79a1e83ae49b33dc68f))))
(b 187
(k 0xd5116908489bea52c58ef924e67c1443467c25133e4d37f9d28582b61a3ea1e47a12b92ec73315f693)
(k 0x212b70d68385ca456b2154725612858426565145431c2cd712b84c8c12b4984a168aadc4ae4235a2ab97db5505)))))))⟩,
⟨(b 119
(b 151
(b 188
(b 162
(b 185
(k 0x594fd504734d55128a548b5d25615756549ca503)
(k 0xcf28cf511d5194e3b8c33c4ab498f64f89333ca33f49761055a4d35b4a6c1478d8ea7a969e29a9c28a848b3cfd525ea872068a9e29aa92297153d5493fd6594a8273))
(b 166
(k 0x8bb752728c81384bb0e228b172e6e1428924cabe69b95132e67f9a6b1)
(k 0xe552409ae4c9126996250a4ee544c94a5e8bc14184d72a48134dca58a2efd0a5a06ae70a8293a2644ebe2c65f07097a254b48946549a650826a44892a4d38ba6e4f49aa52874bcf12a562ff)))
(b 146
(b 197
(k 0x35dcb093ec634550b354a34e4990ab72bd53510e9d8998e95685a9a84a829ac1c54a72b88b0c560ea9a6b03)
(k 0x41d4b4bd49495091078a9ea849622acf140c1576998a5292a92fb264b34f4142a4fb8196251a0a83a5e7d44c81a267d9225990e97962a1))
(b 132
(k 0xfa82c9c9145c1cac393a2e849e283d3d134dc2d68955d171c60e89a167aa6f3d26e308711f4894dec2184899ea26122ab52d370b271a7bec0fdaea4dca679226e90e4b966a1)
(b 167
(k 0x8740d854e51f3ed374bc2b9563ed1339a5e9ca84aba76939762465e9bba420d365199e04a51912ab39830a8d295250e10f1740e733d)
(b 181
(b 162
(k 0x1290146b140dfd5b2cd85370e546aae838c294a933d44c4199e319222c9462525920c3b18cb927d0f4f)
(k 0x152e52a678848a34614e66aff13772962509d297bf51309eacca98b942939622e48720c9f51a2707))
(k 0x50b0cb126d252a487099599525087ea8c40cfaa9284974f8c229e97bfd134252339))))))
(b 163
(b 106
(b 85
(k 0x55030b7d0f4599e828925908d184ae5999c9f10f53d0b37d272c88e91)
(k 0x1f53ea94a48112c8d1847729c195269a8ee53a442589f24cfa2b9123b922a307b27c6f1180beea7b082c0dbe67952570fa63244be8b))
(b 101
(k 0x4886999cfb44c9146a7227b0cbb21d0b072a8586df2cc2450e4590acf)
(b 131
(k 0x22e8e27a7c5f1bc7720c1428b4f8be25906e5254ab097a2655b3d2287)
(k 0xa928698a4aa2bec729470944ca11463184fc7420d164fcac91585526f942d321c047473ed521841c62672b0cab254214e2591964e859be1be612148b3e91342d427482cc746744ca12459e93))))
(b 157
(b 131
(k 0x13ce246b0c91254872c4b32128992a5893e9e8425c241b949527cb14daa45490e5891d17cf525d22cf)
(b 91
(k 0xab3a43d65290af24dd0c8ea12489ae98b7c48656949ae589222cca92c491848e6cf)
(k 0x4a5132622eca920c8718c7312b87a26a195e528282a6da57475c6e108354a52d305f4593639843a2c911cdc6474872459eb1054b96a22ad2144d126992a6f84faa56309)))
(b 181
(b 85
(k 0x19e9119d62599a6ff048ac59e418a7ac5c649ac2102cf1c48d26d2794bec185468296622edf4ae5242c0c234915892e419662c59e6a90af5)
(b 91
(k 0x67ae4df18ce9264e53ac16457b0a6290bec4b952318ce256a9729165cbd4599523d5d62cd761be42964672859f03)
(k 0x729469caa418d4648ac4a710758976728be1532933d35136a3b8ca72e5f682867b54dd4148b426067493541d090cf58a526e977033a6727b)))
(b 187
(b 85
(k 0x256dd48a26525c269a42fb40c1c28d7da164993667a4e69bd43a5ba93a8a819c29ec14d5)
(k 0x2baa4fb70bd4bb3fd1351484b55050a11f5f672976a71f67aa9ab0922dd09190a8e055b84de67d85217d93272867b9606859d21657092239abb8928693ce437687251274892a90d35ea93))
(k 0x38607091c24492a4392653bd4d7206708184e6dd3ec893860a489066ba2671a426a8fb40d092e53f410fb48662485aa9ca065381cec2e3455210e120c631cc916e94ef540d5735))))))
(b 112
(b 151
(b 162
(b 132
(k 0x7f28461019b0d26519c4a729a538f6125564196623d9e89)
(b 188
(k 0x392a4a11f4850ab488b34199e24a8b24d1333a24d328c2ad263f9864f87f519c41dd268c8c64b976258f65394661)
(k 0x9abf525106899224592e4f8915194e30c751919e1b88b33ca32f953475295250f05)))
(k 0xa941bf4e278a12829af370ba308395fb4f6ba0a9ba06a134c24c893893250a0e2a90354820d46590c48f69895c0c8e8e259284c26bc5c414ff53eee165093a4ff22505ab8fd414e53fe2e91))
(b 123
(b 91
(k 0x94a3c285ba7dacca32641124b40d1318aae850fb41aa4031899fce244b5c112f1729466e872a2483285aa7d8285f6849fe573f62691)
(k 0x214a112247a064597643a242c24b8e9562acfb82a1e03d935fa8f15cab48b7438946558e53fc8f0de3d9163fbf4a33d522d5))
(b 131
(k 0x28d3edb43cd72841849f1f48925906519566b887a3278b5d427a9fc8398651956248c27109f389129ba266b8c2a90f66190f5590e45cdb0b3357f9ea3747b30c284fe61a2c5b147729baab3d5fa91)
(b 103
(k 0x43ca935ca712941887ca5265388519c6144c2a47f7dc3dfa5183fbeca382c0c910f18c92a6c946a894f090fb71a0a0891c5517d9427f24424d22db7ea12dd)
(k 0x459fda66ea7c3f94e7b069bc632549fa1f654c0d3b424dd3c5ea8ea4c1fd1d829a64fa9a9aa12194154969318c39055184d7389fca90ee3ecfa48b4dfaa3)))))
(b 113
(b 91
(b 151
(k 0x13a93c1cfb21c274e2599f68340c0c64c9860e4488197566e1072c74ab21dfa8a9e28ca26859fe91)
(b 159
(k 0x122989d6aabf4d713970a32f102ca1dd621dae419229c9ba70ca47892e5999e27867d853926c874e87f4ed231d)
(k 0x21d212064d8f67fa432904e9664281a32f105d53b90c3de2939d698a16839fee3038a76067188ed1c8ebc48790830c0c7f244f12627330cf613a5920cd70596ea4556fd)))
(b 147
(k 0x1134c4ff0875887acd4cf28c9923dba53bf41368f15d3170bc40c6fd5381fe1e4dbd4fb514a7415c221efd3ece11fa9126dbaab)
(k 0x156dd29c9d38435d567e843c14f53f5cf1f1314153923a898f6589aefd09ca763af16781ce0afd35d567094605b25c15191847b2acfd474e111238b2e89a3a4e90270a0c5860a8ea8dcf07)))
(b 117
(b 151
(b 146
(k 0x276a34d4f108cdd6264b93240c0cab4bcf50a14d855daaa181a5a51a9269a2685b941ccf1498c655a6a7a946909a683a9210b0353565142f14844dcd54920ea4aae32fb)
(b 132
(k 0x93c1ca142d092acf53c45092b1f51f29ea17ea2a84a2e9ba2678b941c4c612d38b948949956fb)
(k 0x126fd4848ca9a538f64d956fb44c0d3aba3e50b95fa979e2089a6aac8b18c7728df689872bf4f13fe72910fd4e45d8987326df6126baac22867289bf4f172844ce5031cd469f)))
(b 163
(b 99
(k 0xee44c25030ee3eb4c8b16cab11e318ee458f64c95693)
(k 0x35c9fa3b55090f64f9c60c68f28526539171340cab20671855c9cd325655c0d266bbec126ab47e4ea791681942899a60df1554238a7cf52561272b93ae6a1a3e89a449d0933896324d1350b5daae5))
(b 131
(k 0x1fe89a7ca31ecf53942e9428c8a14d886a2c9b4c513425caf1)
(k 0xa104d95735504934a5f67fa1223c7b1cd0902ed2dc28393a9b2ade2e303edc67f4d826d0ae538d56699394a481853632e149e520e14dc65e2fb4241429b94b9526f5))))
(b 108
(b 123
(b 91
(k 0xb2831f4a11b29928ce7129589ce4c92266952870897d90e20a1e66aac73a3a518418b2d9374226aefb2a4cd94c0c3edce8185f26d62f1)
(k 0x2c60e50a6c40d1e51bf41024b81946e7162f10fa4499a2d9f64283ea9d424c9220b6a32850254a1c10ea78288948a1e6b94638df68199aab))
(k 0xdd7ea8c7b29c93296ab3d4f1))
(b 123
(b 91
(k 0x11d35ca95ac1f5164d9f673a1c9111d43dea739120b2df274d7244677e8e2e5089459f6758ce5493b030e6448e25493a3f8ca488ce1cc674d8faf1)
(k 0xf678a6c259e24b8b23191653b8d1f3f4e70e67d9e23f9363d83dbc40e6e74ba1c576ba84a3))
(k 0x3994ed538c38e6a0fa3ba743eb4d21395057ea8cf1))))))),
(b 151
(b 95
(b 162
(k 0x40aa48517a408f6a1142d124c38557042d66e64a9d31f2f4d34a62a0858fa4c69354a934e32f731c4b652399ae619298a8c6908969fcd730c952f61301)
(b 132
(k 0x44513424ed049c866e8abdc2f62284840adcbd2a6022268f4f51953d377bc9c4b62684a768589ba9cbd3d4a926e61c9e22f302dbd54e16588952917b946849431f)
(b 102
(k 0x22b033b41032f8a8aa388d31111f01206769ee80870c0d2744cf53c4d5888df3de3e5d24c2530b70a3e6a89337ca11ecbd40527818939c311425eb2512985a566fa5e89a3e9387bca5ea6ab1ce9)
(b 117
(k 0x1ce5a9da02081a1cec9381a6e50c5417b0170c4cff25a6d9930907691d42399270b2ce6da16389224aa6650a6e6a85db6d5d4d49593c4449ca76a881c45be6992284c7ce9)
(k 0x3be22812dcbd13f364ef88a02859aa4a49d42cd593888c55295e9a69540c5eba454d2f3dde685896a74bd819d28f8a9bcc324859394226631903115ec0d1f3a612db)))))
(b 125
(k 0xc23b9e27f2f4952755a9320650902639b2b93a4c3)
(b 120
(b 99
(k 0x205f2508c6ad0ca0d71537d023d8fb6aaa49d0a185a1206b3195a851dca9284731c475274992462ac33a4244ee54942d7)
(k 0x1150dd549b6bb444731dcbd284454d23d8ee31831c54245e6d788879ba4d72a53b1aef90e97da0680a8506a7))
(b 155
(k 0x2a48497a6395a9340c830db4eaecb906947826e7393a5f0b44d4281897bcd0b4dc7b03bc24ae455263dc9d034eadc334b730e4e14315445ae6992735d0b48a06a3)
(b 160
(b 90
(k 0x93b7499040c9d1f30cf53a52623efb35c24e962ec55133a5aa7f96ea709bc45ae669d27da0211f6b97cb0c9c494442563e93a5ed53662aa3)
(b 75
(k 0x24f1f26424f118aa3e1271546436a7f116ba5a24f192f4c77da9c45526127276b8ee639ba42aae9b9c274a5a80858527157d9a6a3)
(k 0x8fa2a23e5d4ddf670a9c3d58e6ea968a9ae11eb731d0330e4ea9)))
(b 165
(k 0x12731c939f6818e64ea9cc31118190920cfd18e1674a2ab7127859f67493a5c9523d9764dd273ece95198691)
(k 0x12707aa3d213fcc6a71bc7b284b90db5d87c9e6d73d4d53fd4e5ca4c18dea4e986b70d93e616619aa9b88ac7d3742cc3799fea3)))))))
(b 163
(b 91
(b 160
(k 0xd747c489865e9526bc3ccd0a92bdae6dc9c318fe549b660a4efb)
(k 0xcd30cd73c4db0639d8f6b29e26dabc574a435de6122d730d3b36e4e6aa5a8182a4d2c33c4d52e4911ec98b6c30dbe639ae6dca61eed186d1))
(b 99
(b 79
(k 0x6fc0c8110d31a449d0af6e9ae7b869a047335c9d48d44d1324262dd809ee3995e76993293a45b992c3)
(k 0x33622af325290b76ebdced344c707dc06629d9ee6b93a819d28716e509a630dda258d692a426b87db75ee2a592639a257))
(b 111
(b 160
(k 0x2a2fb49e3287b54af21e8fa4ea9)
(b 105
(k 0x1de6e259a4d7091274d26310dbc9726b93a2030d274ee0ee9140c9da89ece9)
(b 155
(k 0x20e1e93922570df859ed0321e0f70f3cdae9d047c3cd21ab0f434f661a06a9)
(k 0x1ea874ec1a78fb55529b93a7b3c43ed4e25e7da06a1275272b850b5d2730c40d42fb3a4f607b6ec349d3d4e930d2242cfb2a4e92750f01))))
(b 119
(k 0xf693b5d3aaf354a7)
(b 101
(k 0xa89d63f8f67a85cc65f6f71e66d82532754a227496c4b3d50e534690e98f9f6d324e54c452931888b6cc3275293eca88fe13b091fceb3ec6d6da84f6c9)
(k 0x93a051e633b423cf62ba22488fea92e4f7))))))
(b 175
(b 79
(b 131
(b 102
(k 0x8f9db7140d2724e8194212750c2cdb4a5da7f9293cd230f3e4dd27a7693631aa24b94e23e9149d86f5)
(k 0x9ac3cd72850b21cf72e4266c1489ae61a8cc925c9b0859f4db9b879b0cf720495939c266942a7))
(b 111
(b 90
(k 0x47b34a92049d0e61cced3ad3a84b6c405b231952c3)
(k 0xa90a76b9529390942d42709f4a3049d3af36b84eb5ca9858284fa34a75b6ed04064e9d3cc656b91e21a892a4636697213b3749d01285b6af039a9dae6d9da49946f7))
(b 119
(k 0xaf09b8492676aa4952e480a6e7b92676a12d70f9405ae6fa125d9722129b29cf924e8193aaf3b55329)
(k 0x54abc15184ca4d724d5261a6c84a526d9767099a5c8425b66babc9d28c771b6549af293d526ed))))
(b 91
(b 160
(k 0x60b849aae46d2053d4651f3cc77b349b136c30af70bc42466e9390a6e9d6db1ea9398e87aa410f79b554e204a7244bd4d8e257952d7)
(b 70
(b 187
(k 0x17a6ac3ce148d1347ceb3fcf9424385369a94e57982f5)
(k 0x1b68f274c31dc43db69b877b0d3785a6a86bb4c735c216a94db5448a166bbd48a9be798f3275ae3b4f34dcd56dcecf111f2556e549868797a6698e6b83fd36a96a86ba44bd4dce1254cd4fdeb5f))
(b 187
(k 0xcd1de8184adad5735dea93a6cd113f759de6fa2a103ab9c4bd87885cbcaf4d4d150c7d93bb4244ef3c47d21d216a83be2a2b40c21ea94d95e93e0426d7a579cc85c85da848ad2a4af245ea33)
(k 0x1e6b947ccd37c5b9a26fb0c429aedb1ae6d98613adb454951e4f52f4d74d86da74df3cd1f1e4d31e6d73e9a245))))
(b 85
(b 131
(k 0x14ed705b5497253a4329374f50f579a7e708f177a6e0f550aa4952e4d78799a690955b86d9e527539a64b879ae546f7)
(k 0x4a552e136cd71dea3474f9374730736b9da5192737d311277785398ca3809826fb7652c726e3c48123c732e4a917254bd4cd35cd251a0618ca94653723c7328d03335eeb7))
(b 73
(k 0x324972e41d894b347342442a52a9579724092a6ab1c549b2989be6d8e68e9ae6387abc4d74ec5498e6bca4db84887b6c956aa6c6a936488913b49b949526187998276a44d77b992a3)
(k 0x48a3cd2a912ec72ecf715e1aa770db4793a31abc952a4d27badc2de6277a5229ab74a612204ad43cd7435aa2a29cb84df43cc73b43d69b094a48f9ea84a2a2461e79b54c69b)))))
(b 157
(b 160
(k 0xd708cbed13709aef52e4c11c2c73e4d308cb5d261c2ed21d5247d211f670c64ed4d922b708ac653f31d0f4e4d724d36d5)
(b 155
(k 0x1270d4e41c30b34cffafc552d09b31cb7a6c2529096addaa69824542b731e9a2129b089cb6ae97adcd34dc50abe2dc9b96ae29bb54d215e4e9aec70934db54912f6530f)
(k 0x1268f43412e1b0909d94b1ce9029b0b47b0ca96ab245729ad1)))
(b 91
(b 187
(b 171
k0
(b 155
(k 0x70c850d25a7098686a6e97c4cdb37c54bfcd90aebbdc25fd57484c7939eb0b10b75c0c146d55c9861ecc7549ae07181942a942c9535d367a97b0f)
(k 0x1a66b8aa9b28c7b504ad0fb3460687982939524d9ae6fb1caf1f66c82553692a9cb9304af10e70a4ea97ba16f5)))
(b 181
(k 0x9e96e9d9a47b36d210af7d97a969de75a4e6383a642a728daa232b2bece92a53f35d131525c95e60a4f3d1ab157abdcd1)
(k 0x3ec1527b859b65c4f58a9aeed0fb4d98e22a9b0a387c84dd1ccef49d392b5aa226d736dda4f4c32e4d709b6a9af152a5eaf7)))
(b 85
(b 187
(b 119
(k 0x43cb9384af3bcdf48513051b5616ed3fc9b087ae5ba6b93670bdc0bd81a4edd3e45eb8475304df2761617a4a97297a4e50b761f01)
(k 0x22ae11fc28e26778ae8197669bb4b93e473016dd6c93da427da3210b97c3cc948490bdcfb3e51951881b24ed4b52149d0b242fb3bc9d35d36d5344af))
(k 0x15e90adc7d96e639ae3dbd5491ea3d4fb53a769f92e519ae5683d54ee935c3ed46b92b4cd2552736deed5))
(k 0x9ca5cf526ca728c60936d536c54875b6cfb07ab84fb2854e0ca30c7ca13ed36a96a9ae5db2404954ca49d3a58e799257a9b651abcd1)))))))⟩⟩⟩,
⟨⟨⟨(b 100
(b 176
(b 166
(k 0x4d541181a6abaa2bf55116f54656ad993a3c6421656ad8ce3c9c2e7)
(k 0x45c64cf4d451dc69aa0f0d2e442c9b4d5c68c97267a3cb70b78ba827ea6ac339c2de2e7e9ce9aa0e339c216e709c48943cc2ab))
(b 187
(k 0x2970f37d172127c9a73338418e3a9a85cc7503564459eaf9516332b099a56a59d5f28e895c25034c5621ca95a6a554ddc30b)
(b 220
(k 0x155c30b2dd1740c16f4d5054751606fd1fa709565896e2ad0b7c84dcc32b37d4781a6b1915624e6fd1dfa4dd032ae1709256a0830cac8f85a2a8ba6a2dc614ad5606142cacd92dcdf4ce06e7)
(b 231
(b 166
(k 0x49e0f5b55ce74d54f4dc1c2559ba62a0a3a9aa0f0b06fd5d4753dfaaca6a73ccc39d166189e4d91931c83338834d4eeb18852247151c79b788ebf5353d83bbf55e0cfc9cdcae8ee559c4db26cc32b)
(k 0x11d719ce8f058b96168ea6a98a8e84cdcb922e7ea12c30479063ab9d274665645c9b464cf72a0e076ff4cd2b41c7738cc39abd47c96e0bf2b39c50c2c9b23cc2ab))
(b 77
(k 0x85a9b032625babe85bf5414d472a06838c64d9319abd43968a7a9728485765b2b58d5756d3381a6ae7)
(k 0x16efd3851d3e4e3424e713784a3a4ddce719f30b08b4260693a6a7ea82a59c622b19545ea2075d2548f2adcf2b))))))
(b 90
(b 172
(b 187
(k 0x1865993656a4caf2aca7ae691a96b119e16656b8c1d53661a84c72a956e1)
(k 0x59adc4aac47d38465962ad0a15b92698855c6596c308fa69563b95a899261f8b739c792b47724d0e8e95d65d14262e1719970d))
(b 91
(b 148
(k 0x799cef533d270569363b7a84ae32e726d294c5276a987a706ac5dce37d1994a1293a1a919878b)
(b 184
(k 0x95bd49b57cb5bcc851196a962df3fcae92ea0a928eb9c1dd72cf)
(k 0x2cc09eb3564c32048cb2e5639d29474cb7f97442a666fa2ea5a260adac4ac2b4aa7fb55ce94a1a67abe79986b90738ef2b4ccdf26d6604f6f9367ab554275)))
(b 104
(k 0xe549d234550d44c3490ecd86918e461ce8f20d731d0588b65672a26fd065a2658956567288932cb144dfe5d1667fa4681)
(b 117
(k 0x464e29f36d273149b0ea9a832d365d2de326d9faa1)
(b 78
(k 0xa156c0b5425c8b93acac2565d5098ae508ebd562949f25b9aaff0409c25cc76666fa4e0ef092527a92a71c75412065623ab120646b3)
(b 39
(k 0xf37c9aa73a96ab0df959ca57a26969fe4a8ff7193619c8763ac44acaaa09fa2e8c57284f3f4955049f04f7a9ab1d3aa843d54b8ead62ea823f48195a46b3)
(k 0x56d13315775cd5f55ce153d274cc28646e543c39d8aff)))))))
(b 80
(b 108
(b 172
(k 0x7758cdcc3434e73547ea6273c0cab0ea81962759cf6b03aac503959d60f3374adc329)
(k 0x23a93c1d6b23ab5926ad973331338ebfc476b6679ce798ee94a7e7fad72311d26cdf49d6250523475276a9f2709a68186aa067973858a332333d273f5032e43d572e736d272b))
(b 106
(b 172
(k 0x7ac2ade8b33c559374a51d1430323cd52ad165521eb5a9eaf896a2cab31ce35ce6e6d103b7a4e9187723c8726e6e79)
(k 0x18b23474df3950f28e8ea469fbfc067459b43d3884a8399e3089323ccf1cc4de32739fe8799e8b2a95e9389b24c8f2bdbf2b))
(b 98
(b 172
(k 0x1572b2ab54e70e795d3cae8aa75a1e8ac0c4ccaa3ca56e1)
(k 0x31495081ad65591a7e99d6d0f1478aa6675a1e81b944d5a673a7e87bfce10d5a8881845a4daa409865595632564936d99e1159b9eb4740d4148ccf475ce252a09fa8eb5509205bf2b))
(k 0x6142b94af2540e3194752341cff3cd3eb926d0b))))
(b 70
(b 108
(b 172
(k 0xbbadd29474e7015d4293258ee8aad6949cf03)
(k 0x14b4dd3f51c73849bd63a69a5281937330d9679b6113178c9e7070e749a3a504e7474475ce949977f2a9b6b59e723013cc38b1e5aa409961fa91dfd3711d3f6ae83d6e06df))
(b 98
(b 172
(k 0x39e678b3a9e50305b9cf8b3aa0689a96709b46faaeada469ba96610e73a9aa899232058b56cd5504c5d3cc5d5dc29b8cdd3d6f59d372469ba1f578195655)
(b 60
(k 0x49b03232548c9ce4ac4cdf1078ea2632e6a7ea2f4b12665a26ff266d3a4639e6ea5b9439d8a81a3289a8283a46758e540dc36b)
(k 0x1cbaf0e4729e4e744d330f4ff0e7729fe6d0919852aa7a067f861adce747529163a5b55033ab7c71)))
(b 104
(k 0x226790df44e0691a1418a5ca2e75c5ade709034b1125b9267cbfc9f9c281a2ee50d5578a5b84f2075999e6af0b)
(k 0x57b941ce8f559261e7072ad368537c7908f2ad41474974295e7fae4246b7b5972729be57a550b))))
(b 60
(b 220
(b 98
(b 151
(k 0x11923d0951495aba8a98ad518aab25685aba2bae127d264295703)
(k 0x26ccfc49b66fa6b2b2324599e63a4c4258663956c5232c8ae24598e58aa2629d60e29b31d0370c2c819aa55a12fd12370a8ab1a06a7a6e23307544e395a8e1b32b51e2741))
(b 106
(k 0x4aa4d0b26c918408e28f1dc9585b856351c1c51e448da3b92a1c24d34d0223c771b489255272b0891dd2ec5)
(k 0x42be512ab24c8f20462a549b12b4992a20ed944956369d63d4eb1ec892ad02a393eb3)))
(b 210
(b 121
(k 0x52d3551c8145d771e68ca4ce711991a0f412329a9ea102a125493679e71d11e4a879254ad26d622c4e11d4cf1e48140d430b)
(b 187
(k 0x33c6fb953562d190b16fa6b4b2126789b2ad5948e329acac385661f32b3854f38d6248c8740c752ad430b)
(b 231
(b 98
(k 0x11d33cdb0cf81bf4f550481cd495aba45a964a95719256a3a066fa669b9fe55b9c1cf03ae9866a9570b)
(k 0xaf08c9e526699ce6a92b27d020e73ba4d124aaccab314225aa7c9c249a06ad0933c8e66a916819125595a216eb3f4e74d4ab2e51eb1))
(k 0x3d503564f922e85a06e7081cddca83838d63372ae164655142d352ac55b9e5661))))
(b 98
(b 172
(k 0x2ac23cd558956619c38121a55c4c4de1273a82cb15d48d3352d2653ca4a6b4b575c255ca45458eaea0e2e32d41e6303)
(b 188
(k 0x32d354a494a1255b3cfd3547eb6c84b7c81891c5cc4c0f025599624d5d2ae26e7)
(k 0x3f51d41c8e9cecd997232068b89a9ce7540e268787ab3cdf39d494d646a0d6d290df9898e7a996559b6a891d9aa834b26e81a2ee5)))
(b 106
(k 0xff43d373941751e4991240a9689a524ac8d4f0a5ca646b7a6e1c28f26cada7c2c47956638949ce3d33d264d8a3a6da64a881b9d732b)
(b 104
(k 0x40d2655cacc5384953e48f36442d96384c52690a5c9e42567744cab4cdce89)
(k 0x7973a964a8c2b92249b08f34c953081de0e9334c3a8a270a1630a3c953c873cad070cf39d27234489f20665a46958ee93224ab25425596709130734d02b3))))))
(b 210
(b 40
(b 172
(k 0x5b9364a9e54f40c611aa7395694996819c2a1)
(b 108
(k 0x4db547920f412548908f368ce4b8b22e95a4f92a439066781c64f47a6ccf3ccf31d03ab7d1e4a91283bf44cd0745d6e91850b7d0748e3a75850ac489959a681)
(k 0xa10792ebfcc52b4384ba7e9e6e504592edf26ccf5894b568da6993e5594b36c9b39c4ae92df56cff509e67501e697af95a46249a695)))
(b 98
(k 0x3ad7d512ac811fa81a1298a3adb4d41d502cf3fc10b1795a0659a667fb9c30845d0273e2d033ab7c7395630a070b)
(k 0x256ab44ae424c9b3c9023cce75051d26c81449beb3232679b6799be9542c0e38bb7c853a98a42c9b39c953c865b9d12ad)))
(k 0x9592689314af26c6998a952044ad124d92a9183e5e6b74acdf40a16b31198aa825b99e8184ae2b37738818d6167f87eb6d0a0eb2b30cc5205bea1))))))),
(b 174
(b 163
(b 106
(b 144
(k 0x1751032c9b23b92a4cacd6744c22d1e6aa220fa8b2bc9d1e47181a9455cac031459f4916c8e24ca273b)
(k 0x13b0711e4cf18702aacb47744c85a56a5885be53a9da8c132db95a26a5896be4b39b3034ae166d25667a263294a8c8aaa5898aae1691276718ee2a82266375464d96d9f2b3))
(b 176
(k 0xdf47a327c984139adbe68e1be9ba64a59d972710f92e6b69da44c7)
(k 0x71275033e44ed223884e93252cecb381a1695848aac40ceadf42cb312238a2e9d7caecd50d595a3a7c8274e2a393d2c0e27ca4d4a309724a92244895294771844ed9e48accad2e56ed9)))
(b 159
(b 106
(b 172
(k 0x98dcd875c4d9444c3aea48cd5190b8be52223f3d3e4da59cfd2b)
(k 0x933bacd4b1648f3e41f475295a636535574a54889346471435873e4da464067a9e04fa6ca6ca523d673b2a6a6ab2498e178a232b))
(b 134
(k 0x1123aa4471384611b40913bced6e4489b1ddc27caccb9)
(b 113
(k 0xb32948e8f2858da9f966f909185a2212238c751149a3e2ce8b8e30b7c9c69d08ea74ea59a5652b841c4b34da56d3)
(b 92
(k 0x232a5c5c9da4e33c9b1751d296b29ba966142c4ed3a69a969ea4e529c449d4a699f2658a3cf5678e8b3a753b32e1691)
(k 0x4ee8e912cf1d294f940d270935993252b84594b39da7ea9a5685836acc712743a96685a469687)))))
(b 167
(b 172
(k 0xe92dccb159b3a2e9d145b2ae2b1051d1556e1445354dc388566635d4d5c22bb595c52d2e7354656303)
(k 0xd348a8e78a2ee94dcab2067ca565ba4e2cd2b1bcf958a2670d4c28dd27ca7658891a45174ed3ac508cc4de288a2e588aca567937cd3464e1233130779e9a62ca32b1819d23a511162acc0df2a5))
(b 161
(b 179
(b 87
(k 0x5d92a7109578d4c4ade29dd94296694e9623a49d4aa071d11d89946b2a2e88ae26ca9458b428e858aad03b8a230b)
(k 0xc30a331986b2c44a4ababc986b894a5897178add15146b296e13aa5789862b3815962aab))
(k 0x23b7115345a16162df5598e8eb8c525793198a8eaca206930e2b396293a951d6f8acd74c33561711))
(b 157
(b 179
(k 0x444d32dcb1384969a70332c16eb9a99aa69962b29962c2cf5250d49cec5d5265c85da7503c09a6a8a22a5c742952d4ed1612ad34ed6e4d95713)
(k 0x934f47109d8a9714de3a65956e30c536daa8e93a7095711))
(b 175
(k 0x4f53a959728ee6c24d3d59d4637d6224d9b6c97670a3aa50e21b3811319e8b36c9368cd75c207759d75514fd630b)
(k 0x2c4296b28595b2cd0b8ecc4296762950b2c41630ba6cb445e9a529633b499892cd1d295724ec51a26a52ed672cda719)))))))
(b 144
(b 166
(b 100
(b 106
(k 0x20b19474b725a94a3249a4a3f63b390f9829268e98f1528288a327ea725ba3b27)
(b 66
(k 0x23a939d6a30757c92675aec24e8f1311f93aaea3b94b7)
(b 82
(k 0xaec15a67ca32a31391d6aed93549d)
(k 0x20c28d26991a49c9ce5b892d922251d2675a3a8b8d21e53d699aa5b9051304cd2d4ecf22aa4c752de8e4e8921193abe4791dc146591893a5d8f29da4cd52de4e71))))
(b 108
(k 0x9913630d265592e4393a4c8ee611272d87d16c93465671dd46348f2810593d8ee2a91e88936639260b2af2047724cfab1)
(k 0x3aa8ce524caf08b9a4813aa741e48124c2d1a6760823cc9c697293aad154456827ea268c8aa1d4249263cab47d72a3ab1)))
(b 167
(k 0x34d23394ec2cd8e2ceb31c418576997c8752eda727166518c74a9455b9764753a13951a04bb69c5cb107ebe4b194812af97ec9d3f558aea46f94dd3b47d3f45d3b13)
(b 163
(b 189
k0
(b 176
(k 0x22e568f2935bc99184952749bac452a969c962a2a445862212a1f2611654a2a856c613b6b395119c84a562e518b7c98e58a968f27)
(k 0x93a3a22a59ca58c9d1d13b6ca664e85954721c9949ce5ce0a549a8c91255472648ea7529939ab17)))
(b 161
(b 176
(k 0x574a53ad33050556715693a283633ad472ce75ca54b2715d56956629e69fa3ab108ad1c9db083964e52a67475552d095ae94b39475aaa29d624f11505672ad7b31e5291)
(k 0x1aa9191bcd3b3a5294752b0a3b551f798b09aaf393a6695a5311))
(k 0xb709d629029d92761474254b11f64e8ecdc3a9662dd625047d24d22d5)))))
(b 126
(b 166
(k 0x1d43d51d6309f5cb94551234093658acc20b3db9a6e5891e41a26a54742cd3652bac938e22749b5d84da4ea57289b54c551c4e509b24a949347562f5)
(b 159
(k 0x914da4f1143413693c152a8fa1a72ba4e100bae7b18aa1068cbe46326e96a52bdcb17)
(k 0x89a9444e826aa3e63a6288a2e294e947c99274b173c54e33850d2ae12b578aa8e9b93b3ac992ce4e3889ba9515899c68fa2f05)))
(b 108
(b 159
(b 186
(k 0x474558a9c2f93f5110619d90e3c977030b1869f281a7a28e8ebe62a2b3651de22f3)
(b 204
(k 0x14f88a2f234ad37364792c4185671d5021f27527459254d947d229b91d47d054dd630b)
(k 0x42c7caeeb3a8e44a06445c2bb1031892285b6537009dcdc46cef3919c28b9b29589959c1dcc23a93a912553740c2449523c9b8ea0a95ac6173f)))
(b 177
(b 166
(k 0x564bb4f53f23a4ca6ea39856719e2aa2e93a6e0ab57b3a0482a4eaaa8e9caf6b7a3ab1a7eb1)
(k 0x414938a9c8d17265f2e72ceaca66a5a7f0b444db33c9b43422f554e5ce1cf278ea8e49d1d4de22868b3b9d374c616f3))
(k 0x12323a15b332c5052534b7c9fb0b26e7ea0a12299be4111a7d2df3571297ca66e185a1a176814cd274f606eb)))
(b 96
(b 186
(k 0x29677033cd0d3f43ae76749faa592a9344c2dec282a9298a3281a528888ba45ea70881c15110a588a531375be41773b4f54b798a0c4505294414e2fd38626e3)
(b 198
(k 0x798ea8bd2c246f974a269540c1a5023891175a2e9b95e58a0a1063ca228f9269115748a2e4990295011cda749a63a00d6ce4743a44717caec7cac5eb0b)
(k 0x45c8189138479899d42ed22408f2a50b3be46940851d9ce289851be5c238ceb1f25dbd5133f5230b)))
(b 186
(b 159
(k 0x44532f31549522ea54ac61d63094d8d5a5baaaa3c5df22ca6f156a52dc933f622e5)
(k 0x6ad55053a4e34351d3ac246ab1d54b899d28b8e74451738d4a2ab174ed1948d2951c2b68f413adcaf90c7899d2fd))
(k 0x141728eaa59026cbe41128fa95ca86a3af5384eb3f4e3052c65f27ec4c73894c55137c9c265856d3deb0b)))))))⟩,
⟨(b 158
(b 115
(b 168
(b 118
(k 0x5ae2a852f51f49d1d139b2893d86aa207852ee7a74a3b090854792a3e8d6899932d)
(k 0x51cf29bc2c3c90a59828e066156a05270aac2d3e9d8ba8e88ea7cab5caf426f0b3b65a93ac2a6a6a9889f42d2f889d28a8814bce920e72166e92d4a33252f2f63a99))
(b 180
(b 181
(k 0x42c4e96a5e9b24892b1145c56848d24bb2dc8b58a2651a4c851627790a8aaaeb796f4e4a344d220fab120c9f25478c4d7ab9)
(k 0x51ae4b52f4950b95e9464ea044d51e4595d3b926b10bd7ea064695a4e96a348c2444b924c5ca4563630fd445226c97a91840923113f51f588b124c9f28c08fb2d9e2e9144d7339))
(b 156
(k 0x14744c0bd81b64a385a2e7fa27254e42e56285c7415b2f96972555472e52585a3a9cc5423d6297a764e90a5e9264e50b51d1720cbd4c9472c4bd81841af5392ed1d4957309)
(b 171
(b 114
(k 0x1ae064a96c8f20c316669d9324d90274a14b1099bb5069d9b289962b9)
(k 0x16ac540c99117619d297a4481b247942cb904e5496ca4cb54462e85972b32c47fa06177614bcc54dd039d85bcfd3352e169d))
(k 0x2151127491254b315759a4a5e9da9799213b3f2ce230b)))))
(b 155
(b 112
(b 111
(k 0x2368f2a49f31446d0222a8f85a269da44888938da2a2b93e91a427d)
(k 0x2068d8d746c913bdaa5aa7c618f26ea2a839ae931258da4283a2a28f1542c9f40d2346cfa42cad27d1b34cfd5a8fd45c9ba4299a370b4d522a3))
(b 118
(b 168
(k 0x69adc9f2a4b527a97a8a9ca769089f2a4b59bc2424eb74d95a54932c31372d536618731f49f2d47540d6f2d)
(k 0x30e23211af1534c4853a54906648e66192e5d9a620661d3c6ba7669cf41be5ab29a68f36536274a934cc3244b12ed2709))
(k 0x2de128d897bfc9f22c9b349272d42c24dfe8a848926b78d967111177f840ade367ea8ed3)))
(b 120
(b 118
(k 0xb527c20e93c44fa9ca9c8534cb11768195a10b749ab2d40d4e8312f51c8534e1281889a17211579ea069bac26cc252788861174712249f24e5ea067d0ea8aa128eba60e9b)
(k 0x13ea31a427a6f1dd394d84fc6dab113f43f64681a124ba8ed3))
(b 110
(b 152
(k 0x754951b2ad0b4bc99212c5)
(b 89
(k 0x46e3afd424244d75ca8cc526c73058d26131116e628ba3991a3a90e4c946425074857339)
(k 0x2ae22d52dd391cc8b2ed0910755a8c445629b0ab88a728484fc0cb1519163991c2430b4449f55a7291a068d96e20eab62888adcef42cd52ad627d)))
(b 175
(b 90
(k 0x8acbd172e416b9cbd58a5c95697c4c25f0962972058dae96c52e53f7abfc274d72ad8a11eabb15897acec4f5ea26eb184a5a90c2c8b885adcbd58a766188f2ecab354d744d731b)
(k 0x4850239b5c25ebd3d5fe499662dd1d2cc9f24e366aac4c3242aba4e8a8619ad2d6b84a9cc14e6361ce42a6426192a53b560e6c810b5b5ececa99a64ea774b42c4f66e7a98647a2690c1c90b5e12c5))
(k 0x2ec91a1281a3e858ee96ac4c3))))))
(b 166
(b 156
(b 115
(b 106
(k 0x10285c94576369ac1492a4d09049c956e51ae45466a8da0b1f14d23d565c9353b842e5e6928c4bd42ad4ac75379272d)
(b 98
(b 190
(k 0xa8cd5155750946d271465b8ea56ac6a3abaaad5d3f213072ba56a4e5e8ea2173747ced4656e20d35575714268e24e5ed4e0b2d)
(k 0x8dab4969569a94654d474d63695b650909f85a0a95932256a3c9505408dec914746e568ba6205784a0d355764a4ae322af2546616ed))
(k 0x28c4566a8da4ea3ab4c110a9ba4e16ca32ad6e0f283cdd274fa2e12f8aa0e93a055ab52748595347c13eb72b4d23a91b2d6c972839472e5094650b41dda2168fcb531495054665ebd)))
(b 155
(k 0x3bcd46f10b27d925199a26b1b4650b5ba845ba4cbb09b8297649925465094b56ed3236236bd4d49734a56aea0e4985cd42b727d0720e8dcacfa3756ab9)
(k 0xbd2c4b72ec9f0a340a5e0a397aad3546d095b9192c4d34ed4347cb982aaa4c8588e725415293550926d3eb515a459351bd46c9)))
(b 134
(b 180
(b 100
(k 0x2af054acbf0929c535ab93d55d634162e9591f93adc55ca149e0ac92c49a9769393e95902649825aa745756ab197241a5620ca12041ddda51cd56ed3)
(b 112
(k 0x81061518a35b9064993e852846d04fafc9655af52b)
(k 0x2b4b728e5b93e50936bd0616488f414832ac42a7c11512a9a16ad5e9262dcc928c610a9a155a4faf502bf2752b033afc9f1357a49851a7cb73b48f25cbb24c56a0a4fa6c874ada6b1)))
(b 120
(k 0x2053651942ad23284a667aa2a88b141be5a51a6a88a12bf)
(k 0x84a94628ab15676b149f2ec54e8684a5652afd0a58a172725a88a124cc1d48f96942849373b27d6b42d7e76af45b9da2b420e12b72e53352a225d93ed3)))
(k 0x374b54bd0711550e0e93afcd32f441d3e5289dc550b374d31378c97a8ac1d8ac9)))
(b 156
(b 106
(b 126
(k 0x4a53717474c947c1968e524c926ced97c14f50a3979da5d92e6485dd1d2f27c974d92709)
(k 0x2850b76a3ed91098f9728591b2ad274551d23d1324d5308f1de92aeaa649c2db24eafccd0ab1dd09978bf47ca149ca34fe16668b71dcb93d42864a8c9db0b8bad4c9))
(b 112
(k 0x89c5c82841a7cd52dccd146d38bbb47d4fc8f84fbb53911d9c8b8c9616a38ba0ab5)
(b 126
k0
(b 122
k0
(b 134
(k 0x1090ab5f932648ee28cbd84cbd1b24cf50bd9791b509469fa4e4d89bd254749d3f2f428e9baf4ad3c4d24c9269fa4f2d137a1a369fc7c26f2d5264a93a7e5752d4fe5e16eab8da857f0b)
(k 0x42d35265079784b51e9cd3c994951b47c236124a90285cbe2ebf12f4397e838ed264409da97a3a34c1c8d44c7695a5d90e8ec2c96a3692a3aab8bad4c9))))))
(b 152
(b 118
(k 0x12545cfd4852b4bd0b3fcc94545da3e9797e9b9376497b07)
(b 126
(k 0x107)
(b 164
k0
(b 134
(k 0x14a5ec5d665a9ea8da1692993090a3c9d4b5f9925e9ea0d25fa94bd0bf8b93ea396ab9326366bbf515)
(k 0x272b9424f13d4d70bf97a36292b72fd2f529724c81fb4f51972751762dc755190e4fa94d74be7307027d6b1b8582371d2557e90c1d093f5258b992bd)))))
(k 0x21ccd031a462247a129390e6499a50926b13b4b90d5908f284a5e4852b4f47d4bd37285363999a5b8a3c25da13f0764b14d9))))),
(b 158
(b 90
(b 116
(k 0x22e87ae455e1ef14dcdf49c27eff316ceabb4e4080d6aea5a4c818b824e474952e4e2c6a952c952e65e56c93254b92066f15)
(b 111
(b 118
(k 0x4663e9ea770f1192abbc3bee69eac23ea6e398c71509be9e2a8fa3327)
(k 0x476f9a4cd2bc77c554b0b98d93a8aab64b2a527047358663d8c62ba4e06b34a74a93352713a32485393356146527434971d24e19a429f8f27793a3ba048fa368caa266a4efd))
(b 112
(b 71
(k 0x6bc5d3f1fa8ea7255d379dc3d13097abcc3a8a3eb2a1213d8ea3e7209b638ac6c8d8afce63e87a7e9d81c6cf3d97a1aef)
(k 0x97a3c7d02b9ea42848b3c744b8a9ae6313d46c9a3ca126b9ec465121a89dc6cd73bcfa93))
(k 0x1271923a8da5e8fa4e8c9de4992345cef47d2f2e9ac8a9fa378ee4d8fa54b24a706b24da653b0c9391e2550949c1aa3e87c55625184563eb106b3bc9cd744d52c5))))
(b 105
(b 122
(k 0x2667a429dc71254930658d9df19037cf52a438ea249524b87537ca91e4c93bd326b1263985190c9337cd33bc7624efd14d6e0bb0912432b7ca31e4d3216ef2e4d67d)
(k 0xa2c135c7d2dcc925a32a2e5c982a91e4076994dcfa44926639c46b93a5b95223e8964a2e389a6e105ca3e472587d2e4de5487d499fa26eb93254b50ca19731b30616b1))
(b 120
(b 106
(k 0x14b4e5274b4592a49fa12f128d1b146398aa3cb343ea3a26ea9e15431a4de548ee43d2762c54456a61895262a32698f228d1d1b4793f61e93c7c454799f98a8e94b5652d4561f0b)
(k 0x49ce1334174cd49d8e6998228a167e98aa9))
(b 95
(k 0x4a8554552740a163c8671e50946cdf589aeb726440a4e1444f0cc6311c3f1e4672156e639152c527609214250f35d8aa9)
(b 155
(k 0x16ecd2a4c53bcc12e442cc34ea2a629825c9ae42cef46c8da431537c4bd9a40b5d6e690cd2c56e629824c8f2619cc26f0f5c9be7793a7098242d1546d4b276709029bb5c2062a6290b273bd6e7d)
(k 0x1734369c5407d5bac4da6998e609870f08d668da429af1b))))))
(b 166
(b 180
(b 122
(k 0x4b9c41f55e239b6c92342951a31a862bca59396e6da141dd5e9c84e47d439392e8a926a9)
(k 0xe10ad47d276492e4295d49d8669885125273f49ac2d6ea11c4b90a9c7c37c2c7d474a56496e69ac4286720ee9b8aa1670926339fa47d2b9384dadcc919caf2c49724cfd2e6baa9))
(b 213
(b 120
(k 0x6faa53349c20686aba1e9da5e50a4e998a91b4a370c5437d1949d42549c258c7c28dce6e9decd)
(b 144
(k 0x2a582a52bc9994a609523e95ea1264b1)
(k 0x12d2155ecd2e449543938daaba7e146a52bcb707162942608de9b69c54285863698a5c96207d62a5e9b14694986a53f4b954c3c093735095a5c99a3055eef)))
(b 191
(k 0x6487eadcc98798669a72793bc2858651a729f9a684c9c1cea5cc952609362aec99a96f15)
(b 224
(k 0x5c924ef424df30c2a61eb194666a7e4291f2c4a9305be5c9deaf14a879727798a6685890266b6c5465a84aa592dd0e7649be608b13345095240b24c54b86194aa93bc58e8661aa29e946c937e6b15)
(b 70
(k 0x43cc32dcb90a9848b3ae30b87a3e5c9de6999aaf085c3d625b9525c9a6669dedd23e37b3e84a1f39182648a14b86fac4b9304a947e6b15)
(k 0x324ef43c8fa16629eedd37c498fa5291a5090a6997277abc69952669725081f5626f204e16496f15))))))
(b 146
(b 160
(k 0x18ab749d292bcdd4842b592429de518da4899b1511f6499a699331b)
(b 156
(k 0xf30b43d274fca346c873341a616afa1e44992af34c9129c069878bb0b5092240a1aaf98a4291ab7)
(k 0xa98db5d271524cd2128c153519ea5e9aacb1b49d8e8a8f2242a946d2f079a4c3d6f0b31450d0b848a9136b72550b2b61e15a972c4cd4355d0a542daeb734c9145636f1)))
(b 122
(b 186
(k 0x46e9eac9be3cc2c24d5e5b98aef119a8a16849be2651f16e399235f34d2f8dbf461b0e49a368f84cc6e32f7)
(b 182
(k 0x10b4bc2454844addbeff35cd3464abaa248a768ca9e619a629aaf235552a55d53e36fd39c23636f7062a1a5539d226495e6f8508f24cabe16ef)
(k 0x122df046b4d1b7ba126f9fe9f852bfd5317314fd42c2e30985a2a13986c6de26985763237491a8a171b1e5097e854c24545225495a9cb7dff2f)))
(b 126
(b 157
(k 0xaab787a6e64c654339d1509cc36368a81aeba8da44a587aa44e5094dd222729b896c0a44a187992c1)
(b 160
(k 0xe28ba42b949c24d724096e878e258850ec28193c551b093a648920485234b9296ba232912c6371f)
(b 163
(k 0x2a51949c8da9e9a8a72464e43d5d49e331f37cc1)
(k 0xb722a8b8b78fa7e9121d0f18286abcc91378789cc5c0cd530f485379486fd763e6e8711f49acdc8147d1737c19d3f4884da4c8155e2ec18abfd27))))
(b 118
(b 186
(k 0xa6c2d494d50d4a5154c4879da64a128f8952631f24d22fd39c47e1a3894243992ef095488916ba5261926518858fa32f7)
(b 174
(b 90
(k 0x26ef726d1f57c58cb7789ee94a764e96277c64769625ce3e7fa661377e9fe4d3dd3b5cb6c34aa44cdfe4dde2ab9ee4dd673fd339c8c0bc4ff19c7fc549d499dec1)
(k 0xa7c2cf714a71324893bcc12a41a4716b89a848da9d9126090b77a8430e9bd653185a5a1aec9137aca9f0b7e9468f8649a4a31f51f7f8a7a7e389250947d37192399372d7889ad3d192551f28deeb1))
(k 0x7ea625293709102ef3dca31096ba2a789ee99853a6ce777a4537)))
(b 163
(k 0x534db3c51f1728fa6a85a627881e66ec996abb810914ad31305b66396e9a9be4c53753e17552568c919648e698a4ed7)
(b 157
(k 0x915c9926f1728cc74d718954a32a52dc56592a59ae8da6e5ca5b0b)
(k 0x27a6f09e9969ea4a4a94a569ba4e988544a6c92deb20fa795cc2c245728eaa25294616763a94b9949538f8a53247d4c4792ae9f9929b9826985bfc5296e8e89ac75729398e4989332582f7)))))))))⟩⟩,
⟨⟨(b 105
(b 131
(b 91
(b 175
(k 0x46c38a2e54bcd292343dd1246a6e388469f4891c522d30c67b9b6cd)
(k 0xad7da350f121459ea87bdcdb03cdeb1b334d38b869bd4f346d4146835e42f307179a327db4def1d0fb1197dbdcd743d161a6fb2a64329))
(b 85
(b 175
(k 0x55ca921e2253b8da5e6ba2e27b2f77a450313d5b9ee38831a3cc11c5332352948b4c4bd2281a2e699eecd)
(b 163
(k 0x46c225138da447904ee3e449e69140e36cd1844a5220e2911ee4896f194a636d335c46e5a8ca4a4b51d4951ac1834d2a46c6c711e48922c7aa5e3b91692aa491a690316e521a697c651f43deefb)
(k 0xf787bccf511b3198244a829118422ef38da32a0846c6d177ab4c8db3420cd37a8a92342360679d06360a95ba437197919335eefb0d35246f264a9458f7334fb42e4329)))
(b 163
(b 67
(k 0x7bc6c1d337265578da1f3b3052254bcc1331f9da0699b344191a7b932305371ee35c649ba66f348b4c22e526690a3c922799a64a833b4d03244092b7699232f4951a23253b4d1f245eefb)
(k 0x47d22f34cd0f07b9ad2260b4cd740c7a916fb))
(k 0x18c1da69454f735a447928c8d12a25e35b04891f48d4893225b4c1e6ef48b3503))))
(b 91
(b 159
(k 0x8d244f70bd46a171110354a16496332910943e2ea3830bdd19254b720da67988baa5198d819ca51d2341073d899a6f72dd7ad9)
(k 0x17ad9769d23b434f13f445cf3548186070f2a4d76c8f366888bb4dd699f6650769fa5ba0878bccbd909f611254b5cd934cfb3356e21ed91e471336228f))
(b 111
(k 0xd90d94be126799a819a67d9ec3d47b425b248a0666a1b1117a6ba7246e32749ea7699e4190ef1031c6ca979a0611e318f71b669ae0696ea3d035445391a6b98c8b3c4f75e9a6fd)
(k 0x34c0fb48c352923d03335baa33c48308dc24874a4f11bc4b44b3cf5))))
(b 125
(b 126
k0
(b 98
(b 91
(k 0x8f31cd93b4ef26a5ba327798e7ec0cc13ec9697a6c84f606bd2051f8d881a2cd723df648986e7)
(k 0x3ec8b374c3040a06dd3f65241b1ced2367d9fa1fafb02bbd5ae35c833f636d9738739fa7da1ed740cf6b7))
(b 104
(b 134
(k 0x3089ebccfd40c975ea4c6b73c6d0f3d40478cc6dce4a91e7e8276f340e7a859fb1b3ad26b7)
(k 0x45dce1ea6bbf45722c13bb4902e78d9ba9330d22f30c7798fe6e91e1fa09dbf51b1b22de68b9f6d740d6e11931de65b9dad733c469ce8f01fb4f45daf1b3ecef79a042372973a327ec0d26bd))
k0)))
(b 90
(b 131
(b 99
(k 0x3364294aca768f698a4c22c7b87a2b1d3ec0938b9ded346cfb7bb9c232f98d9de0ef8f9550f1e4dd18273c55376986f204934ed1d43de711)
(k 0xe724cf320ccf2b4fb28443cae799fa569ee7d9428e811f7aa1e7e9ed1518da6a91de22b7))
(b 111
(k 0x444e7284a318c7b24ca9101549265e99a5088fa8c933bcbd88b74d3)
(k 0x3f4833b46b952930799bae7226367a823e52dd46d5249b3cd3284948479ee88834e22813ec8f8db75fa2b9da11ef70479026b6ba4a23e8abde3688bcce9404cd3edcea3)))
(b 85
(b 160
(b 102
(k 0x9333c610f549a32769463899f173f423ae9739eafb1296e844a4d2f3a5035b9fa45af416e8928e8bb9db253df67998228f1b454f5375a619ee736e0681)
(b 114
(k 0x17931dce7a9167e9068ca9c1267ec6d11255156cadced25ccf)
(b 126
(k 0x464465f68e9fe87b55153748324d1126451ce27d88a9ba3b906e72dc8b4099a102e743d6544490aca8e9ce40ca5aaa3)
(k 0x6ab5c2de0630a2e4c8e23f61e1ce932ddaed93bcfb0551e4ad7d824e06a0a223cb55decd))))
(b 155
(k 0x8da8546679ea6dc0cf303ca8d42889e70f22ed32f40c13c9c61e69a2a73881a171b3ad0f3f56e7ab6473838a16e779a769ba26879de6a942d7)
(k 0x252c722cf55e9fad72ec6eb3c3ecc756a226d9b2699062b5ce679d6a322e6697a9ca329b82a5025eb64fb7399e4ecd92a47aa0653af48ca366bbece934dfab7)))
(b 80
(b 160
(k 0x11b30b9db23c9de87a0651da6127197da9c6b8e71447143db2309de39d9a7d8336228a902a3a427db54409b2fd2dca3a2a7d9ba8ea3ee769a8c28da630847d476991260b65034088fb9df6a9)
(b 155
(k 0x73add52d91de5b902669326cc0d371fa5b9aa959d6d30e79ba768489ba8de677b5c94a229b8c251d525b84a52703509e30f)
(k 0x40d52813d4609ba6999e1dcd736463334d34ed6efd31c236b76c99a236d72a5f6e7)))
(k 0x54b549731c8b17a45c7b5499a449167e840c971b35cf14bc7b43c46db2fd5092ab7)))))),
(b 132
(b 158
(b 120
(k 0x7246af4349164391aa92869fabe9e8d597a6e91)
(k 0xe4fa3a92699085161568b222ead9ea450f2be12bb3444246ba78c6438e62c9a251b1d190a93490e68adc06327ec309465360934f472174c69d9ac9f46522bd))
(b 165
(b 171
(k 0x42d174f44f529858c3cf457a66369390a5ed3c89262a9a52b9a7b2f16554e929891b1f4c92967b0f)
(k 0x2a2b710f5ba5e48916a893e5949114f4beca4fa168ac6d0f31d244bd1b5ba6e12fa8add3387a4e8b9231910f58d8e488a94bd0f08d5e9025493266d3e3729))
(b 159
(b 179
(k 0x694dc4d4f43cb71f4a533435a1e8d94ec9)
(k 0x8ba451b4fcbd31c23b1f4899a5e98e52a1e68d446485da446b17cc78490e49aa42f551ac8a1c6d0f47d178483657a93544a132443949a29b09b5ea2e848c74dcc94acb745d3f8d91b31cd13363ee7))
(k 0x25e9b3250f5ed532bd0d09184c2c50d574dd2f245174fe36778152c96ad44979ab198790f2bca52451312f87a269b22ea7b9c53e7a97c2c2349b2969e6ca5e64922136bb324cd9fd0e12f1))))
(b 122
(b 156
(k 0x11f648e299bd4bd0afa2522438fa57993271230b2664ca4e94a9e22e7e8598b0123664a4e5e8505eb1f4753b133274fc8142d22f3)
(b 180
(b 114
(k 0x1955e892b48b24c9925e349329112f649262f90e8d)
(k 0x15a81bd52f47c56bcd270f6252f549cfa4f9124391649835c25193547127aa49ec8945c9357aa446493458205e70942cf724d018a932126f33c4993dd014651f5788fc24733cc9322499465ea91))
(b 120
(k 0x2868095f03040b9e068f9227c91a80c54f722c79aae8fa129991af5109799229790327)
(k 0x9994b0106d4cdea93880ccc6d849aaaf3dc870499a62e1267ca0317204994be66859ee79822ef33dec3152128facaa8a66f54a64e910b1bddea80a6693a128592758d3f4cd22bd))))
(b 102
(b 120
(b 182
(k 0x237294cd274fc7aaae91a669fb0e789e693c24a30f5849aa9494b0f)
(k 0x1437a97a8ca7e6ac6c54e130f050c8b1b84a1eafa92ac9231528c61e4e7b8c3bd5272f4f7a7a6630f013de7e6283da87732f606af893c261f29))
(b 114
(k 0x1a51e6d216121b5268cabd290e2328d24390a2848f1a4652148794a329b)
(b 119
(k 0x93a53013d46a837bd467849ba9b24ca3051be64e339ea2527b19c3e6532709394bd636a50f5354d627a7b23414a8d298d6f127d0345e12af)
(b 111
(b 177
(k 0x14351a13273d4d540d510813d522245264398a819ab3f04097d22a09aa28d4a4990f1b)
(k 0x2031b4cd2728d0315184a1e7b818cba49bd5224393e528739ee5d2bc875357d0672bd0a45d4457a7d0f8dc7c11e35c6cf58c814e669fabe12439aaf1))
(b 118
(k 0x1370911557a52f53750121c8fa2a404f794c9c8fa066a92643a8733)
(k 0x9128c4a49117c697390f1b3753343c9b2bc93936349e22f93a6ea0246cf547c6717c893750f488a51b4711bc9d23485132479226b2255f09))))))
(b 157
(b 114
(k 0x5973a455127cf34248d93f0b26c2168d849ce8c843e32f5424f34bd0b46d226d)
(b 120
(k 0x2746931485234a122c57e3e7988cc761e9798a6d1198fa661cf094667e81)
(b 90
(k 0x2ca7e99b9c7308124d3a54541555298a89fb9deb0913a4f92a40916739ea031a2ebb1b204f54cc938c9aab7)
(k 0x15d2ecaf2dca5046c255f0f314a890947d173ce7e2129b2ecb78788ba6cbb2de3652a748498a21e8d5b98e18ad515e5da2b0946536ef))))
(b 97
(b 172
(k 0x2dc162629f602689e69d0af28c4963bbc175de9115e0da8f4d8c64bd22bd)
(k 0x2129b404ef204f709fa04a14ce06779e648b24d1192369ee938c9799dec513a63a067b8ef62824536d50856a98af3285931f))
(b 120
k0
(b 119
k0
(b 92
(k 0x57c2425e918d9e6b73142c4915b98aef0f34ea1255dde51a1e11b79c24a34049b48846bbc852750b1ceac85751a92158f32362b9e685d253728cc66aa456e24ef7275334fd8b15)
(k 0x36877897be69280c6d22b71264395ebd4a4a3)))))))))⟩,
⟨(b 163
(b 162
(b 111
(k 0x9f1648535d0b2ac5253ea12541eb6543a3a8f156b599e2ae866fa172b)
(k 0xfa932ad1334ca123c4ae1a54a262ade6b92cc47656528e647895ac55612a3e956d51cc8e9728f49b3c206a5314925887d5594210f1d25635d2b255be2b616a1a7daac7))
(b 85
(b 168
(k 0x8bd8cc7334b32ea319c63b9aecf34c89aea599a6db0c72de2eab847adcc7589d266b7c4c56e638d390895b562727)
(k 0x44c226ab6bc853942cb3266f5048c4daf2734d034b440d6224e8bb55136398a4988b91e74d2ca2c4d6edf))
(b 97
(k 0xb140c08f0958aac73274e924e8193a55adc931270a189867285ca24e7d31b7d8e558b122c7318d6e5997218cb7334db2e642d5)
(b 103
(k 0x79c24599520915b98e4e9514d83aca96a4e24f0942d2259ac4db)
(k 0x44c37d8e909328991ad54244764e8391e6bac49d31441d09529627aa42b7048ac59e62847ac56e6389d49d0744c8f1bee58e9ec2dd2a90a067a9d2729b61b6f537c8b485aa474f52dd1e93)))))
(b 121
(b 159
(b 123
(k 0x2ce1f534ec9145c819caa8d04e34a45962e21e919496e81a4c958f64d9261232b7d831dd4936c94216153aa26338d794a50f1d)
(k 0x24d232340d1d0916aa529b2562ac9b87a3e396060f6b8b94c722ce38ea835145c4761e7da0e81a5216c8b594e326d2949d0c5a5495962e5463a81c9c3fdc686a120c69b8ea06f3))
(b 131
(b 162
(k 0x1572938d31484319164199e90d045050667a622570d20d0f44d2333d4ba8c741e55a5991a588b13e52a090c5d064399e2d93698955430b)
(k 0x7d8ea424ae1674bfc459264694193aa2475416f855b8d4185be49ea12879be7f90e8990a0ab54c24df7296703))
(b 147
(k 0xf9419eccf1cd290509e709858b143d2144df24a450a42a0c2df6ab)
(b 123
(k 0x216fb4c503434e90fb9184aeea72d9606207514f57d564e98583da74b718e3b091097fa1655849c351d7d9d329)
(k 0x7d8e681c34f920d213cc255d279834a0e06909221291dc358e2a2fb09162bcd231061da921428d1ec28472832a8a9c3cf34ad215250735cfa3cd2b5248348c2d5709)))))
(b 181
(b 123
(b 91
(k 0x1614c5291c48304f4d9069d38c7d07d93d36d527a4d96e9487d93d0798a8271a3cb08e53549b12c6721c83b28d971a5620e52077615c4394ff79e0420e0e84cfc8d4a67af5)
(k 0x7da1b0907558a74b714a94a622951e50c0c2dcf24e9ca0b3a99f427a6ca158bd41f7297f9c679a0e1bf39545273ed078185bae4b1163072449d4a4b32caa8a7a7faf271a0e94bedea87))
(b 159
(k 0x544fb624692450d0fba3b8c79ae4a534cb3334b7023b557263862aa55131d2949d068712b3148f2dd524d8849c7ad9389ec253f3ec5cacde693)
(b 131
(k 0x18f03424b7212a492e419725bbec3ed4933497459062587db8c38d2edf49d8e11d0b37c635ba1c2e51693)
(k 0x3dba49323c7d83dc24831f48718e06839f279a92c74c43eea27c9065999a259164d98ee3))))
(b 187
(b 85
(k 0x9381b3c45d0b7186fa16a52acc563be41b70f49943639661bb0f5458a24d9ef5)
(b 91
(k 0x2a49138d091f6c534cb3334df26c20d7212b6ec3d033fdb64dbd443d897a956989aa27a72c3e0689898d94ab23c2af0f59c0cb2c4df6cf)
(k 0x21e81ac4f910f6e9f2f50b1629ea529f2819bb0916284885b1daaa29f26e909374f92258afb)))
(b 103
(b 199
(k 0x1630b3e4d540ce53748ba0e81bd49f049c8dea909726381f98e3e9caa9154d72144b24472ae4b324daa216d5395272dd3140d9efb)
(b 171
(k 0x4f420dca7fd44e327d3b2a6f317d31dca6796e2c4d933cfba48274fa31926c535ccf3355527c6cadcab0b)
(k 0x335ff0b6aa0e49c843ee1618f51585f2e340c314638bad21ba8371a06678d95a52340ccf22e67becb338d26f5)))
(k 0x44e1a15b0b2dcb940d2b7d99ad5)))))),
⟨(b 159
(b 172
(b 186
(k 0x13547555589271f32ce709575be4b71515896e659272b)
(b 192
(k 0xa14e96f3d4647caee4ea3a9dd9ccb3642edf26c9974f)
(b 198
(k 0xa1369d53b52c5ddf28e92a65a76b323a7c83b26d66b108ea3ca18f894c7d557ca1a03b79a1c531f44f26e9e11c3b39cbc9371d424b79e8abacef953d3b32cb739e329d)
(k 0xa7be4cb4744ad099e9265b9968ea6a1439355d7f9dc3ce7))))
(b 158
(k 0x48ccda768e84757658acd4b394e191cfd1755c4d7267ca465dac6ad93a2c7394ed4152ca5a83557296727)
(b 186
(k 0x4ac5cdd62eed9564bb60e56b39fb0f5ac296b18f8ee256c558cfd5052a2769fa831f30c9b55b9523)
(b 174
(k 0x37b54cb474759aa65a3b512ec355ca7f93d9da57353e499849d64b12dcd395a3a6596147551564294c7754f67719)
(k 0x2329f9f2384d34fd51424596969aabea8aaa9db9e3ee50d557d35475363952b51c1ddca5dcccab18a3e8f2438ee27a9d5d8e250cfdceff)))))
(b 174
(b 187
(k 0x2570924ca54ec52d9652926136b16a8859e42aecee584bfce13ad27)
(b 131
(k 0x11924ca51594658a6dcad234753b09dac52b6fa9638be53513aa5b36156e56294a8ebfd270df9586fcac95c9dca8ca760989dd551693a32b6e96fd)
(k 0x10912752be4f1384cb15f7c9ca4fd357f9be2951d24cfd465279da469d135395fe6c9a67589dc643ca4e4ec2d7d7c9e2c3)))
(b 186
(b 158
(k 0x2c34b0c542a963a93b13141b5c8c0cac32758a8ea1b3b1268a8933f4c56aa3229670d9458f4eb5926c5b0a1ae5)
(k 0x12942c6b0535cba71949d15b4e8ca5da3249d862685a1afd39ca4a2abe80eee557626df455aa758b29beaaa0a75c4ec216155b953f2ec2171f4abad1552652f9))
(b 144
(b 131
(k 0x1334e55d72c7c2be8efd4b51509cc5d3a4392d58a6658626ff27a91a7689a5a595134ed1d45e72f3)
(k 0xff44cf93cccb078c262e899d69d24c24e5619747424d37faae859d682828f1375a574b58d393fd33455f329))
(b 192
(k 0x2fae745c739d67ec4ce14a4759c261a2a7ec2d0d38c26e7e6daae85a52a389d32dc613b5f5ed3542e2aff)
(k 0x12b3fd1547d230e37fa2684b4d0b252849e6919ca89a1647cb33cdd74b0eb89a2e8aa5626d092748136c93129355354d9b7157f86ac8cb34253b44ce33ad1d7985c653093ccb338ceb436173f)))))),
k0⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x80000020400300000000040000000000000000000000, 0x40000000000000000000000010002104429da031084010000000000000000000000000) ∧
ClosedState 279 (0x30000300000080000000000000000000000000, 0x4000000000000000000000000080210442dda031080000000000000000000000000000)) ∧
(ClosedState 279 (0x30000300000400000000000000000000000000, 0x4000000000000000000000000000080442dda012080092080000000000000000000000) ∧
ClosedState 279 (0x100a0020300000000000000000000000000000000, 0x4000000000000000000000000000000453dda010000000000000000000000000000000))) ∧
((ClosedState 279 (0xa1000300400000000000000000000000000000, 0x4000000000000000000000000000400452dda010000000000000000000000000000000) ∧
ClosedState 279 (0x1000000020400300080400000000000000000000000000, 0x40000000000000000000000000002104429da031004000040000000000000000000000)) ∧
(ClosedState 279 (0x80000030000300000080000000000000000000000000, 0x4000000000000000000000000000000446dda010080000000000000000000000000000) ∧
ClosedState 279 (0x200030000300000080000000000000000000000000, 0x4000000000000000000000000080000442dda010080000000000000000000000000000)))) ∧
(((ClosedState 279 (0x1000000020400300008010000000000000000000000000, 0x40000000000000000000000000802104429da031084200000000000000000000000000) ∧
ClosedState 279 (0x20400300080000000000000000000000000000, 0x40000000000000000001084010802504429da031004000000000000000000000000000)) ∧
(ClosedState 279 (0x10030000300000080000000000000000000000000, 0x4000000000000000000000000080200442dda010080000000000000000000000000000) ∧
ClosedState 279 (0x1080000020400300000000040000000000000000000000, 0x40000000000000000000000000002104429da031084010000000000000000000000000))) ∧
((ClosedState 279 (0x400000000020400300080001000000000000000000000000, 0x40000000000000000000000010002104429da031004000000000000000000000000000) ∧
ClosedState 279 (0x30000300800002000000000000000000000000, 0x4000000000000000000000000000000442dda810080080000000000000000000000000)) ∧
(ClosedState 279 (0x830000302000000000000000000000000000000, 0x4000000000000000000000000000000442dda010080082000000000000000000000000) ∧
ClosedState 279 (0x4000a1000300400000000000000000000000000000, 0x4000000000000000000000000000000452dda010000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 159
(b 172
(b 186
(b 188
(k 0xa95bd249b2ecfd1faa8ab28a9865551584aac61b8ca6ab2619665d593a49c693)
(k 0xaadccd9129b3a9eb9849ab6b75cccb30cbba4be4e34745261e7c926a592924d49759c638e3a292ab4a4e35ceab1f))
(b 210
(b 106
(k 0x533148c9363badc9527a9f8dec738ccb1268c98a63a526592b4f61271a3a9dc3c156dd5d996d7)
(b 96
(k 0x7d49b14c309fc25ca6e92a66996ab10946556909fa6592149adc464e755873cfd0f21f1d499fa71932bb)
(b 111
(k 0x32d192a4bb3f47ca12879ba9daac28716328a13a865a7a7693)
(k 0xa929d1d4240eb3373a7653a122b4c56eaac2ae423a94e30a76152dd43d3b6299a5695e1cf335da4c0d6a949956568ea4da76848e68c92acb))))
(b 198
(b 91
(b 96
(k 0xcb30cb12dc6e9625b90eab2328eab252529465f26da76bb)
(b 106
(k 0xb39944552bb3a429eb1d3b06f4adba8eaec4f6425d956b7)
(b 226
(k 0x284c737463194792bccd132bb053d3902438ca3c99a6dacc63a7a8c8ae9573d59692b7)
(k 0x8eb167c9422128ce7cf9286ce75090a874e408ca6cb2e0d9368eaa5e9c6550c128b2348ea1ad02aa8cab3b3d3d3b))))
(b 106
(k 0x73a128caace30734d9c6cb1ce399c6bb2cc1be12398da438f931b1c8c91e3b976b7)
(k 0x29e43b1c9d0a9a4a325dadce313a274cd2ed197ca76bb98609db3b14c32edce11f629bdba14931895192ed6eab0b72ad2919863a54b7398872adc6cb)))
(b 174
(k 0x1094cecec3a867515b52d43668f94cd094a6ce9d286286f94ad094a6ceb105bb767a959f2a4884cf51d32e6777049cf51f50d19c38aac7d3d56d19bba573b)
(k 0x9ea87514ec156d78f9423e5094eca9b3a3a66aee2dcc54251d2eccb18e398c65b9fa8cac4cd11d59a7a8caba27ad7454cd94a7693a7d2c2ad0e629962dccb50db266894cad1d35d7733)))))
(b 164
(b 91
(b 158
(k 0x27ad70595676373a12a79633f4753b)
(b 151
(b 198
(k 0xbb51c8b30d394cd21175a4a9a90bc43964aa6a425dca4335ca599623cd945dd565b99aaaacab5ae2aba8e2e77d5c4c5596733d)
(k 0x11f51ec7392ca95a7b574a53b1394a62e9e97753cf151d4d57d574f51f95d2c486aea4a9ea3aba5da5333))
(k 0xf94fc23b4bd3aaf2b4cc5d8d6718b63172b90a1a509569b1398ba7669a7a2134b58d5734e569485dcec4f5765bb7529355099fa66db)))
(b 118
(k 0x16f3f53d331aa71a6cab12b34d368e9f26a90e46d445494e65843aa4b92ddaa55cd45b9aadb0ab8f9526bac669a2e1e2ab29ca913647956b112b55a72bb9fb9cf3)
(b 163
(k 0x176ab4cca92cca734ccd30cc72dcf3)
(k 0x63ae4bb26d2358d0f1ba849726a92335d4752d0f58858b9c8d36cb91965593735bb9bcb72964ccb72ccd7559a64ad4b212a7acaaaa562aeee71cfcd74ed62811729a93646996849e71d))))
(b 174
(b 188
(b 91
(k 0x2c67548c8d3959731327162549c2bbac6468c495686354e13e632848849d4ab6d9255554d93e9c1276ddcd433a95246a7672a324f4a92cd432346ec653bae8a9464db49d578b)
(k 0x12758b1ce32e47c9ba65a12ab02deb6a8aae4e1b6b96a9a684bf43954e57962658e6718f60d56d9ecf121d6e1849532c7545d334d830ceb27424b137556c5))
(b 148
(k 0xdd314a938411fabb15375162426dab3529699a4ab0c9c5c91d4ed6e589c255a4f19)
(b 196
(k 0x26a9ea6c49a3eaaa6a7ec9d575445553d52557629fadb2428e9fa58ac64a9674306f4d9862ea9e8ea935b92a659726296719)
(k 0x4cc49b3670d0d7736d6349c4989348d274651d32cb9364ea2e9fa4a98b5b08d8e9aa659b2849270595f26549d0c9b47d3d546474b))))
(b 158
(b 186
(b 148
(k 0xbb22a66986933f51935452eaea0a2a42a46c518aadaca5da6a8c9fa8e877584d946526b7)
(k 0x5055b27ea0dacc54754b1865b966629193e696b9849dac7d465621270d475552cd762eccb09dad96693085ab8ca4eb15b33b))
(k 0x12165a3e5d9868e9ca5cb5d3f1734767e8baaeb1cec6a95665a3203bd9df2b353d634ed474998a14759b544e58949b9ce5126147cda4d664a9caf94ec17693b39c672a771d3867f23))
(b 178
(k 0x12748d330c76b9664396f434652b0939d966959aebb0a9619725b884cac6f505432ed2933493c64b95585baa416f337ca8652d3395b9c256bb6695a3598727284575655dc6526e53f4c5)
(k 0x133354932dcd352c27ebb4986334d6f190935898624d6e14b55c251957cd362a6c62a76a18475625331573a5849aecb90c5bba7670aae66e70bb4a93621341525654646ca9695b15293f55727))))))
(b 131
(b 164
(b 144
(b 121
(k 0x9da4d5a8ea8c5dcad499568ec847cc4c51e5690a7287ac44b509579ae9c8a5c252d2e73938d621d53b2f)
(b 111
(k 0x12b27c814cd3906b5589e438ee9c8a5abb6165d395551f4ad3f2f)
(k 0x9f12f3584cc6a6b16526af2348f28cad22a54a5e539465693e4690e256612252f4ec7555a264e50f256a58b298837d76732f14984a72aed1d153cd62c7)))
(b 174
(b 137
(k 0xb724cb114e7293a9097358952a3b14b309fb74671e53e47986439264ed1d57ae48a90e589baab)
(k 0x25f61196589562cf3f4e54b51d3b62895cbea28e8b12accb9aa6cf90b18e926628b3845722c4b932c93194baa9))
(b 177
(k 0x2dc2cca94f8b155d94549e237c742c54ba7a2e26cb11f4f1234db1bca39f9e6a3b142c5f24d9ba7282ae66e56d8e5484591f5e693)
(b 171
(k 0xab2e4b13355713f97a5272aaea909d628de25f3355d2b51cb3121554d66ecfd3edb0d797a3e9da3af3)
(b 183
(k 0x35a7cab2cccd18cc726c9314f4998a95b8c5c95153d1f4ac95a9ee7bba2e79817552cb2b4b114f79a3ab930eaed7)
(k 0x9f6bae4ab36cb331ccd434932f69caae79966b1889a5f354ae662a53523d2b374cd3ce7ee3))))))
(b 158
(b 144
(b 111
(k 0xb11ec752052d4753d234874653910997a3a1cb611464e96a322332f5051d12e729f)
(k 0xef2124c4ec9a3790e1ca5e4e8eaaf29c9092a48d668e9ae28eb34753b35e4ecb1154b52149cb324d39359154bd3b47c545572744df2c7))
(b 186
(k 0x29689b5c8530cb72c5732cc42932a5cec4299661943242a5a5f555251d8ac8c08155c556e6192658810a9335d84f948d8a4ca32e5)
(k 0x4ed3a037b1c954862a9e926b3396473f045d53553353951d633164684a274b04cc5ce530e2a968a598662c5cb957ce590a1218f1714fb1c855f4fcc338e26d7)))
(b 163
(b 174
(k 0x56d3352d1949c0c36dd2d272de62a48a8e9e32aab945d527cba32aacec314ea169ca599626398629b5b554f1545274cc92534789b74b375274d74f2b)
(k 0x6bccc1574b62987271265bc5d3b0a92e4b7908a5b6cb70afa3b7e12618ab31ca72bcc32b4b105595a5e729528cade4f13))
(b 173
k0
(b 161
(b 174
(k 0x9da554b4ac65a6651a7661c64b32ce95926ada9632b365ca6659aa419b2b97a7659a3a0ad95cbc774ed96df)
(k 0x2be2a61a32738ab49cb750c4996edf464c38fb94559ba1ae932ac874764228262aad2124cc393a3215f5d24d672ac127214e4b1a3a4ec7156b7395bf13))
(k 0x615ae6da971315152c5756e55b953b9e88ecf53ba183aadc62aacb3049d7495acaa43152a55b6e5615d9596f5909f5bb94ab13ab0cee330f))))))
(b 173
(b 147
(k 0x49aed17095aee4e14f6e96261c9d3385a2efd37ceb10b9f9be13b55926bb0d953b14c393bcc8992626c93698b934ccd6e9beff)
(k 0x18a85bac1bf391394bdbf574cd1345d4753d3f7f9d69392137c4bd6124cd6a7c9de6c708ba5f392ad2d6fa1615e49b1485a26c72cc44d8a216bb55a2e59b764efd))
(b 187
(b 164
(b 151
(k 0x2eeab058cfcde908b155c2451d8e62962296b14e4a9274cd97b7cbb)
(b 147
(k 0x49c4c2c61655c2426c93afb4d3511e4d5162d8e64995627aad23caf2ac8b4e5becb)
(k 0x37c58a1e49a426586f84881424f92c54744dbec70a5be62a65a42898b15449d37cd744c4e9525c98666b9612ab)))
(b 161
(k 0x935dc54989d6629ba909be65a8c7342450d138b9be09fcc657154252785b1c93899b862e242df898a7ccc8b274dd2cc456664e9ba82cfcaac9d4b52616ab)
(k 0x1be9547c24e2e6295e47a5697c4c65855cf61269a330f13b6ea72216df939961ce1f05)))
(b 117
(b 163
(b 215
(k 0xa775c4cd30aba8a270908b7ca130f0a74c8f6639161f30f44ca74ad560a39d994f34ace535d2727)
(k 0x5bbe66669bacae855a630b4cdf2b19a70f4e4e32a26045b9574b35e169ca566dc24274a318d6e538e6459c66383baa49d2cca749872c2487a56f9256b729d5727))
(b 158
(b 186
(k 0x2ad6527cc72dccb09f72a766b9972f38c10b3b5b956898a5c25ca6bb149d9ca5b9ae5d96618ef92dc9d154b335d4fc5a3216e850abaa96ee5132d72cec293)
(k 0x212ff45424dce98832c4d3b62ce52761275d2c13ae74994675a768988ae2c9794649a96599b29d849c73f14b31e2e85a7697a5a75996898934bd1739612d7))
(b 164
(k 0x27231a2ab71b68a98e2adce9344c39d5642cf931e1e69a8c469526d849dc549485ce4da6227ee7584e528c4e8d7274d651c2ca955c2428d96498f24ea12e3)
(b 147
k0
(b 161
(b 103
(k 0x24f2b51c2c931555852f5964e5489fd553306b4e8665392639df617094643aa669d94695a325984ed757d365152ee170f)
(k 0x52617093da3239adc87a1619896639ce318aea31522cd1328e4e72875976c728e168c90b485ce93))
(k 0x256ab4862698a3e87c2519))))))
(b 103
(b 91
(b 164
(k 0x13b094855f39cdd4ccb74550f0b76eb6c52d4795a2690884d2e5e0eaa33951399828a746537676df)
(b 158
(k 0x559795e98a4645b7d3f1216298e96976aba7ed728652d3f91977152b6454cd2b485a596622a6b21cd96b8195466322c8136e765d852e2ac536c8b2edcb27)
(k 0x18ed789c249d4540beb79398e9d9669f9ba075bc98d654f48b454b34661ef906fb14c74262624f2b50d33424f912766cee1efd)))
(b 104
(k 0xdf84bc451a1287a32899bef938cb1a7689a7e1af0918e5e918bb3941ceb271d053b464555ca6b9969dcbe4ef30a35b9028a98e37863849c65cbfc24ee54ecb987a26639be8499afd)
(b 65
(b 163
(k 0x2bd1313b7c9e6539ca89c9c8b35ce3035abd9b09)
(k 0xf92dc79a1e24ec6bccf9ac9cc1e6b76fc65211275ba0a7f862a7637c3cff395217ca8c155659acb379a1e8294ee313b879e237a82409ce15e4ecbcd7455fe24e8104e98d6e63cbcd72e5e709))
(b 164
(k 0xaf27612e514b8495e8a9ae899ace332c4fe12879c67e8a5c24d797ac432dbea89124e96e79a6a899cea3146379665c9c6409fadd)
(k 0xdf89c24a19c272a266fa32f938c31e2672bf42972f6fa7e8aa46719660d7136b8655ad7b56cfd214b306b65b5c50d4b5555b5958a5db964ef3)))))
(b 111
(b 91
(k 0x43dbef90779dab68aa7a4dbccf111a799e2bb)
(k 0x8cbad0945c4aa9618af93c676599cb0f2120cda59d4e59794691a7e8a9662b6df4bc97a333b29284a32e52ee4ef304fd6e12408285470f0f390a9309979e2ff))
(k 0x3fc5196257a0a878f645b2ca70af799fa7394e1bc52e4e8b831a9ce587bf49339c93962f30a77e936799ce49bfd46c52cc1e68b7180d5e6e3499cebb)))))))),
(b 180
(b 105
(b 163
(b 122
(b 132
(k 0x348fa4aadc0d249afa764fb2c9903eaa6be4f9224a94a13e7d0e532d52328f96e65a1217a452651f4ec7b93a2449c92358da349524c82ad7ccb425274ee3eb1)
(k 0x11d1225893e95a529b895d464ea3b7c2dd626fa5218c834a552276f351d2949d1f489320fa449be5519c0ca433e912358cea908934a453ed5))
(b 114
(k 0x11aa15b9f69388979b5c27e0687922db)
(b 106
(b 174
(k 0x44cfb2a57951cb942d192f3292564794246a166792b8ca5ad714f54a127993b8c99f1f11e3e9768c99edb)
(k 0x5baa4db40d2b51d292e4d7063338924f8e26d8966e87d23c895b8464aa8923ca11a5aefb))
(k 0xa18fa526faa4db24e1a4dd224b724c392a49d32d5f2352748932f308d9688a34872544475b9b6639e6252910b98198e9f0612288fc9d1a90adccf36d52fb))))
(b 187
(b 166
(k 0xd532cc723a5c93e65aa4db2ec152714fb34f5264d933cbd)
(k 0x44b7c49e2e6fbe50b2f4f5084912f524d52749065e9726b9ded927c849de196a97a9ba5098e6ac3c334cf659ba499de7c8879971931c8d49ccf08eb3d1258a3ecd2c641a3a4fa4e58aa5aafb))
(b 171
(b 157
(b 146
(b 102
(k 0x17ca1a564498f1d1ad1942c6f0df4d24c2363a0cf618b94aa9a9a37cf407373a89126381ad8e391bca12269b41)
(k 0x5899a4c97a631c4bb45cc71769b1124c833a54d75890acf12f2554223cc747cf93694a4993e8d))
(k 0x42d9679c3d2f47c54896cd264a1173979325e84f63ab15353b51d17264a154e1e11abd244cb27499225e6d7))
(b 205
(b 97
(k 0x2a4a13bcbd334e91625c97a4e912384b92c4912f4d6f3)
(b 197
(k 0xb16c9e64c9d2952f470aaa8e9067c9ea74aa416e635497a48ae44755207baa912a912cbd709be65b345c99a4c97ad7)
(k 0x66dc4b943cf528ee935c15371858799f51966ac274903334e1364d719a6b9526593a5e9626cbccf513a6697ae931d9436616799c25e9423cdd2122f34bc9922503668669f4e9364992f5af51)))
(b 181
(b 158
(b 197
(k 0x17a4f99b952e65cac5570bed86ca2c2a9336e6abc5c245ae669325893f3b)
(k 0x3353b1ecd92c4276cd384d22aae935e2e5a51a58d942c5aa123712c4bd2faa75108bcceaa468b1a4c5466ac219b61a997a779d29f))
(k 0x3a4952e53d3748aa7ae10e166bbc9f02c6e7154952b5480fb73a1a7aa9669426cc0cd7))
(k 0x15197b34e90f545e167493e122f366943651de79a166c91f11570bccc732cbd08d8fa7a8bc0d521b2b75c8ef355031ea8ba0677b859a384cd2f47b1225ecec2773d49c5daf41))))
(b 159
(k 0x930ef859527c92612754c2d962f30b3a4b98eb64cd3c48c99e0d71520c9332d49535195490324d1733c8b9271d66867c745292658c651750515435e2e1)
(b 179
(b 157
(k 0x87ac4359f24ca1ee14ec7d89daf4a12c61e8f9f22a42254a1125397a76a0a341261644ac44ee5e4994a8f8a8c3eca2253ba09a5c2b7)
(b 205
(b 111
(k 0x10f779c30b12f1c9222e97a3354f284d211a5d27d521aedb2a48d27d12fb3a470942459be5e9626c91231972184bd2848d224b16d99b03)
(k 0xf9709963b054b2ccd245e61c2cd33cb9819d213e8b18ccf13e48ae4112b16b9521253e38922cd7d9f2d5))
(b 199
(k 0xb73bc67869284225b6b1384cd5ba770335c35c916a823addc2679de23ea891239adccf24d1a0b91c89667b5493089546ca658c239adcbd1c562fb)
(k 0x1c32f7d9635102ea7ea3033bd3b059647637d9de7c84fbecb13360771))))
(b 183
(b 114
k0
(b 157
(k 0x1620fb0b235c266a76899f2cf)
(b 162
(k 0x11d70b3d4524cf90b158e82449c26693e1e69f2349ec5c53e1687ac63a1e6cd0a7c2e1eb11735899a8923a8588327cb7a79c2a947e9ad5)
(k 0x474070ac4cd6a9bb0ba68cb31ccfa096e27a2b17c930b1878b9aa616999d24c89966b563af3))))
(k 0xa6d448b8691a8ba7a96a2af308ba696e3cd1711a8baa63a655170a92256e67a34e18abec23517549627099a08fd7c8954adce18a93303)))))))
(b 95
(b 119
(b 187
(k 0x24e1ef55eb5cb140cdf0f5849f68183c5618491cfb95a268fa4a15224bd4cf274d549cfa0d784bc5030c398a4a8fbd542e1)
(k 0x3d5ce78a4c475c298b3c79a060a8d2e3aa9254d77d854bece178b5427a8fc0d527491735d86217034f83397b0f3cc588faa693ab084ed34d745d425eb85e309))
(b 114
(b 91
(k 0x28e6ba320ea669ea2a859f6409d2f53c454a766182ca916bd0557799de8191778c252d1526e854bd50b709f65689da16f54244d4b48abedaee7)
(k 0x213030a7b5d0b33d1d43cd32d3d40db2930dc22cb1944d0b55c8cc0dce1150345d0b3bce93c46d27e12a1))
(b 117
(k 0x45424ae129e52a69ce39cd935d3b43c6749bd4085549326cb84918fa4e6b9e6129abb6526152f53bc913c4e719c9f45cd750c252d)
(b 113
(k 0x4a447d62f53c4a94646c90a14178a9ae143d2940cd98fc252d)
(k 0x1093ed1d4553b40c3d61e4a8da7795279a06339b60be6b19d1978a4c3d4813edae81a1678a5a4293e35cf118ca927d621ead7275092146ba7c912a542cb)))))
(b 146
(b 119
(k 0x852127ab0c8d33428616849ead72067d9f227af127b4d494f949e12066f5584f949c378fa3d9e27da064197e52a9)
(b 161
(k 0x1e265c64a942ccd30c49d866685f54c240fbb2a2a78ade325da524a586e7)
(k 0xa698694c7ca13344255750839d2254add0f4a63ef15245862a4f422d4222d9d534d78fc656e66976fb039df7493c56e285865d99a32ce73c5194a63ef5)))
(b 134
(k 0x7e9a424e936d8c67a9022a5f2bb285031227ca4e85842c9d1724d524aa2a6d8d26ba06023bf5ae81a2c9550adc3d5527e9ce56a1e5b869225aeb9)
(b 122
(k 0x979fab92a52721297a3e44a4e7d82358ecb3547b535fad736d03)
(k 0x1ce61972b708331daa2246145d6ea90afa2473375ce6da4e819960e6e70e72f9bafd024d3c61225ae428ce3fc656e638b75499efb))))))
(b 185
(b 100
(b 162
(b 146
(k 0x65c654930c8c98729094aa58a6190a4891b0935c3490a49942e710a6b99a31894c24af49d5250986c7)
(b 132
(k 0x39cd244cbc126131f0b930e124250b465968b88fae5cea1129a19098c9b6afa166ea4e49ca11d45d47c95a6e8fa15cec5)
(k 0x8c90a8ab9caf0ce41912659425c92225293aa57f4dc892550b36ca162b74c3)))
(b 174
(k 0x19ea3b552745d1938606a9244d730c525c24894293a3267972f5)
(k 0x949f28ba16e14bcd90d94893a0c3ca5aa7a9ce712049d81ccc206c75492207cc2d8384aa4db0a981b9cf562987273f4af9b20e766c24d933d5f8fa6e1cec54a4c34b4f57ea2ed7)))
(b 163
(k 0x49c6286aa7d9a459125097a58b5d2936c18b275897a6ba12949262332918c8b65834a851f40cb933c8d4a41f53e6b9228fac4658418a7814f91a63a3a3399ea96abecf5)
(b 171
(b 187
(k 0x285aecb2f4cd0394198a8184e6593ea90c57d97a639967799a6cd0c23acd40daa6cb3c14357819ae6697f4bca959c6694254d3df70b)
(b 177
k0
(b 97
(k 0x97beecad5314ef3cc70aae3186bcbcef669d208d33952d5316074d0cd8c88a8f91279aa67f8549c2652e606465df1d)
(b 205
(b 67
(k 0x196d91726bac503264e11d2bd0d74a8fa5490635522cd0836e9364e9622c51ec5)
(k 0xe16a9f417503549722459a6b81ed6281aa4bd2e49513d448f03b05d061ae7d04d03334ce3991e2f88eb54c726c5f1ccc508f67b5c4f3d))
(b 181
(b 197
(k 0x1ae5c8c68d314cd09119c4317d525c9aeb11e73b)
(k 0x23ef3334fb42d274642a5624a9d25ca762f53b2c4d91727499a3bdae1a5f77131d94152cb46972668b9334e92f4a1b8831a16a91721dbeccd35d6351))
(k 0xfb545035653d0cdb89426296365))))))
(b 159
(k 0x12962972dd46431a4ccf1527daa245a52cb0fb67aa23ee325c854d46531d)
(b 131
(b 162
(b 122
(k 0x8b48434a5e489134d2c49305d8ca1641927290877091246522389164188947daf41175a083e99c872251f20c9497ea31d)
(k 0x2247d19c9323a9490670b1c113198e88ca2c6727d4290831a449f22c9354b2c3e91e48912504545231d43d0b24c40e8290a0d52b9))
(k 0x282ef2c49f31d1d32ce10b9879dea0a4f03))
(k 0xfb4a5033bcf90f387a2a9088e927192e5032a5f67f9f2cf))))))
(b 171
(b 97
(b 98
(k 0x42cf1384469528585bb5e328fbecff25b0317aef)
(b 80
(k 0x81ae5aa65922a92644cb846ba4e389329f96e4e9c2c51224c8aa448e20eaf3225276f9c2cd)
(k 0x418a689254d51c418d969b0cd659c2418d4628e2668ea4c9c25e86696c6918a66a0d3d1bd1247093b15124c82aa259a2257a5c849d8a890d508b34e12e4bd3bd226b)))
(b 187
(k 0x1125eaa4a10a9659729112c4e9e27d972c51d420d522c6910ff62ae62590689265be8197acd09b77a4e8b99a8f8bd3344ad7a8947c4da85f6d7)
(b 157
(b 178
(k 0x9d1ac35cb7a2e852136519152668cd7094211ebd2649d244e11524c9acb6a85af61)
(k 0xfb2848c9b2bd2642f4da4a8c6e118ab1a1e6c9425e82356efb3cca9264d90834897a50a249d6b90f2f4953342356e6798e79936d770d340d766a45e6879433b))
(b 132
(b 158
(k 0x5ccc761385150755e952658669d4ef3849d349123ddc493891669b25957aa5cec0fb6548a7a4c9c2122752559a5ed342f499456ca2fb414767b17)
(k 0x16514d31912bd45517284fd3342a31d318f60a14489c952e4692446346885a85158b842b14bd2a2912a2892842f5126692250cf69afb))
(k 0x46becf3364535f646a1e8bae47da062dcd5274891f6cba6865bee2e8a80c6836aadcbd244a12251aa904762e7092ca332d22548489d448a247d2a41f506549263ab2c956f97acd)))))
(b 163
(b 162
(k 0xa8c7419b4d6a919659a47b40c5ba4e1c89a3a97a44a066da345ba9e8ea06585ba2067d2249125a5b922a11518ca5a90b35aa9f08ed85ba8c926a2a4e224951c4c733ca92e5ab29)
(k 0x5857a8f9e73335c799bb2109186a5a90c9c09f48b14a979a528584ce3a93a529da44992259adf09f36d2213e71549ae25b1936d035088cd44dd36d7b0f))
(b 179
(b 111
(b 162
(k 0x13f6da2495214d728436d42489531708eb6c8b2583e12a6365850c74e12f5ae69047508a1244a93e83a94c5b1a46b32d129f03ec0d27549c20e6bd1b51208a671a4750466d10477975428d)
(k 0x14244ced7a0db657089254c3cdf22af33a46fbe52717a8a9bf0310b5e9b20b6451b49f5098aef))
(k 0x8d33a7c957da84449e64fa0633a1ea908912c6735df6b926427dbe055448fa3aa7c44b5c71384224ea1ca4e3e88ea252758cba708e2917db341c30f78a06034a459ad540ccb385f677b3cbb314bd))
(b 183
(k 0xcb33cf33549145d1549d1d374b73a423b176abe4ff046a85ae15489234492e419a9fa6a669491a912141756e9390ab1835a7c832dc8d44aa5aa62becbd)
(k 0xfb4b50344ce13bc06746addf681a76679c21f7174ed9b1511210a44b14d737475274ef638489becd2e4d7072509126392a6b8ea6782464e8920c7535d0b40d9afb3bdaa6c97b29)))))))⟩,
⟨(b 151
(b 73
(b 119
(k 0x42ca33dc992a4ed2ec95344236f1849ba859be76946399aa252f5425f69b)
(b 95
(b 126
(k 0x23e0daa4fb)
(k 0xd731509304d13b4629ccdd13a519ae7b98268a366e9dc7d976688ef1f07370a2e81a3e6d8953251b2a4d7344dd3b88db848b254db2a4d7374df34c4424ed73ed8a092fb0676d9c30364a3ea1))
(b 99
(k 0x489ddc262943010cd509aeed34c0faa9314cd3b89a335a639bdc206e1424ee859e67d8e63350342cd710b46d1da8bedf2232db264c55087737da6c9)
(k 0x3edc27ba3e399a209539c548da066a9ae85b244a636d137df2cf236459ea8093a769a6bb2848f))))
(b 55
(b 162
(b 125
(k 0x494ee4da3239a5c891ec872dc8f2ecc7)
(k 0x45c64c70815192247936848bb19e51916e135e5301354224696788da04735088db3c875351d355f2236e1639a6c90a363892c0cf531d9e90a3a18ee147c972ed1d34e5218ecf485aa136471ce32f7))
(b 132
(k 0x11ebd33d0b424c93144d6026698a64a8442ddab90ed5b94e399aa7a89bb14bd45d363d52f1111b5192e12ed1334e1679aaf92427c8cd314cf7ba131f)
(b 137
(k 0x24e81af423cbb76936ef35442542c917688a065ca3285a5264a126a9471b)
(k 0x67be4c947c2f5c26ca568ec44a11417b97a6c9da6a9221378a9f4bb345a60d1678fa8cc0cf307d5197ad93b4d58dae46f88e9f5465399e33ce13e4f3284d364976cd))))
(b 85
(b 82
(b 123
(k 0x8fa2af74043ed1f519dcd10b76eae4495017d9924e9bec7)
(k 0x8e5337525324431cd193b497354889826489a509f6699768fa6c0ccbe4d8ee39901485da8c976b707c9dd925b9426987da36f7244d75ca8c7d9ba199aa6f9013ed292e4f19a976c7))
(b 172
(k 0x4452e769769b1cc46dda318e6b705b9dc8e64972a3081a8cf364b541ce028f972cf0cf7d8f25e9be4e976c7)
(b 166
k0
(b 181
(k 0xa329c44f93d5293fcfb31c7ab3c8b0fb5198e4db543dd466793a648639a69b33dea28d114a54931ccf8d87bbed1b33cb96a8e446df6639f2232b731ca333c47df663b55ee27)
(k 0x115679aaa4972f7284d331cf91297d99aa8a2b01)))))
(b 79
(b 118
(k 0x10b3250325c3ed36809a2a13dc3ee02c73e4d31ff1f11f549ae7a8e651a06668d728cbb949ab11)
(b 82
(b 125
(k 0xd98ba1678a3eb72ecf32e50303ba5cb767936fb31cd3)
(k 0x1b270a524dc04d70c7445038da02939de6f9a6ed077889820ed8dc45767d99e5c9fe911358fa5a8e9fe939f290a026b85bbd5273bcd788831d52e136cd7122b934d1f8dbdc3854688942639a6c9))
(b 172
(k 0xb726c245c27daaa9593681c04d535c46d6e509ae5c98eed1038894263b241ded94a9ae5c9e2d1)
(k 0x25af7284d30fb709af01324d13e446cf5356221395d94d1b3554928dee424f33fcfb6499e35d2933cfb68c7503))))
(b 67
(b 118
(k 0x20277324731fc9704d648e6a33b48f2ecd30a73eb1c0f348c5442dc28fc25033bcdf8898e809a67da6cd1)
(b 82
(b 119
(k 0x14ef719c7f1a45f3b49a9e29b474bb324d1)
(k 0x1f59e4dbdcbb1f6d13343e9826697a649a25d85ea369b29c97324ef37cd734c44244335b92e688928faf71cc6bb44a3324df679aa5dbe42a4913e87da5da2809da6a9aeb909b5b9464b976d3))
(b 172
(k 0x7d5bc6d252e4c90fe5b936d13b42456e459764b8bd365032ed366ac44236e1809da649a2c7)
(k 0x689cc9b34d09524b94041ce02c73e48f0b93d4d531dee33ca36488f688799a68fc44bb1f6c7485371d))))
(b 95
(b 82
(k 0xcc45622971fd1f2ec25cd28934c1deca1aeed88a528f9a66ac943b942888a68f9aa909166991c3edc2c70565c277238661e277444d747d2e639a673)
(k 0xfb64a3e772a4c734c47dea949aa6998f1d0849dc8e6aa420775b91c9788a3e5d8a963c2c2029d4a9ae1f7156aa0626a39a74d53ed09484eec5))
(b 87
(k 0x1ea910e6678fa649aa92c2c1b30148a322edda6a92e648e681)
(k 0x454d142c4552a454c9344ee733b52e8eb3cc70d1299da10b2059ed14450909d33c9140a06ed3b8911024a93a489e242d9e7739adcbb))))))))
(b 157
(b 131
(b 95
(b 180
(k 0x36b24a935cb710f2a58e50c746791118d1f5b992569ae50c2c30b1187922459327999e34887b24612b58e6f)
(k 0x2de7f1131cf713f14370c252d8f9fe85b2437a168f8da48a5a8e91d7b8a8c2cc515934a3a97574950dac2aba4a9ae489be230f1418f8a0a331f7ba168ea5afb))
(k 0x11b3dd0f3b442d1d87842e1ec98da1d0908f9ad92879ea439f276a5c8f043c748e0fb3ba450f31443cf58e98a88a1dee8581a63687c2cc521ddab7))
(b 119
(b 144
(k 0x1113249b2752921c811097998a18b0d42e1eed)
(k 0x68b3e268fa2ef543d0b4b4c93b4fb07ad0ced4453657c24485411bc81769363982249d3dabc548f640a6c571ce12344858c637abcc91cc811da7aa82874a4476129496e9b13676a2d9f1b))
(b 123
(b 105
(k 0x226f51f684c6c9d084c6c9d3e4ff3ecf73d8849ecd943cd17ac7410987cf5433e51f466369b8e67ac2c26d6184a526c821f4d849acf9464d14a4d94e8e613d1ae3627b1b8eb8529465ea6f)
(k 0x1eef53b43e6c2438e6a08a09ac7b4a4f5649722e54176a5c949da85a3a8b0d18f81ddee7cb850940a3ab710f8e9f684a1621ef546d2911f8da53091fcb71ccee9b))
(b 111
(b 155
(k 0x222f30bbb86225c94269c6cff10f96a22c5053e22abb86369b88cc6d094ae1e9f9bf0b)
(k 0x13910b689eea09a687a3b1900cd1d9ec3d0d224735790309314629be47473137408e67a89b474c5869a2639ca16136630772be424d8e71b5f4f58481c98a4098c778af0d3d63311))
(b 95
(k 0x379a31f35cd90424df0f3ed1f64a8437a36358633846f4663a39a1662abca8a1e2189fb844346e32948e6286e118595a168fa866f45e13111be94a1a8490909a5797ae12853b45e362cb093161eed)
(k 0x4b4af43cd737cd3))))))
(b 175
(b 73
(b 119
(k 0x6557b850322ca3084a6dc22c98b293b487ae4d537c3d55e778e128ca98d9d649cf36fb345792a6f95284884aa5361dd460e70f3b5170b)
(b 131
(k 0x122c11b52947cd33250b35c9fa36939becd043dee7d245720e246a371521c6d1e4d737caf1dcdd66a8cdb12243c0cf1b819fe7b836c3de6c9245b6324f547ce12851949d176b9a69b)
(b 99
(k 0x8db34c1315092e4212c98799ad7)
(k 0xbb0bd7088fc24d954a32409161a6a96e8e61ba8cb84bb315291cc45d7a62977096b89d35c77204952a48b30443db654a3639cc4bb1035953d4551b2edb6236c96b9830934dda9b))))
(b 85
(b 131
(b 172
(k 0x81cfd27048de6b7549c26bc6cc537c25ac54d9468d86940cf53cd92638a7c84ed28d730f)
(k 0x3cca9334f749c7ab5cdb2425ca7a485b643d416b92c9716e0b79ebcd0334d724a9033cd9a1ef0f6b8908c6af6dc74549be6ba043d61e94a069e9216da4e1469b3d5ae9699ac5))
(b 111
(b 172
(k 0x87b64732449d23ceb080de41f484eb3b98ea4a8c20677dc48e75c6475a4e22a9ea9ee149e367aa06ed)
(k 0x236cd0f5524a35488daa4f58c8e71f3b49b88d9a4a9a49720ee9cb84cd399a681840ae546152d976c54938e69c91b7b98a8f946879de7690126dead7))
(k 0x810c69490b314db305033d4bb769a69b1cc15d9a5ca8c203296e9be5c820371519eaccad239a42dd38549859dac7)))
(b 172
(b 131
(k 0x10f31c10f34b14e154a6cdf35ca71cca311d819ae798a725cd728e1ec9)
(b 155
(k 0x1096d9ae21a6a98a6c93a1298a52a32ec8b11e544574dd554f53124f353b848d353d123353ac7d45881a75274d5b6b7)
(k 0x27b0911b708e664a3a629d64db1cd10bb40503848e6458799eb094dce14352268adc1dd22a3)))
(b 118
(k 0x4d9e71f49cf940c7d6a95e639c27699a6faa421eed4253657a5251b5c81884a4e9d26d0376a1a31a3e9483de6a538da84c3ced40daadb)
(b 181
(k 0x2b6d52bcf526c8b28c3d6a2d72067a87aaee12759e6a48a92449b6a91651c7c15e7fd24f75b936db)
(b 82
(k 0x9b364b9334f340ca33542fb0945d2740d6edb09b639da699d6489a251ca42dd1b549dea99e6939b71f)
(k 0x385e7512e4d547c1dd365bb5c4db6c8da7a5b9516d8489366331c325ead53ccdb8f93d47cb935c9b2591741)))))))
(b 181
(b 79
(b 131
(k 0x33b1c146a147e0611651936a17d9fe798f529ccd28c8b4a492beda608b85c0c67beceb3fd394258ec92e41e69123ca75c9926b9363cccd3eda62a2fb63bdcf9)
(b 123
(k 0x4a431d0e90bdc9d244f50a94db24f9085b65f28793a8198e123295cb442369e992a97a9b2949be21efb6b93a43d1b275216d972af)
(k 0x848d269aa4d711e819ea68adc8b066abe127d854abc15edd54bdcd194b1ca3)))
(b 131
(b 160
(k 0x4f6370347cdb0b8abd1f4a4cf36d730f49c2e61ed70a8c3d824d863cdd514ad49679b6939a6172b728c9733d490a8d16e687abe32fb)
(b 120
(k 0x1b6ff11654c0c4b31cf53e40c74cc6e06799f2cd096ca516989e68f91b7aa42a49fe759f30b35c0d70f5794634d3692857c844725ccf45837964cd4958efb)
(k 0x19efb3343b31c1e70f40ccd9e9036d93643c9b40ca12e4f9859ae948cf0a4c3d519ea469b8238c6b71ac3b12cdb22cd7a0a52af245f71b)))
(k 0xa6bb4663e5bbd41a2fb3fcf79493a81a629c9eac71f68f9ea92845ca4f52dc637b87bb5d1b5c9920d670bd4db4a55e40d21045c0e36779fe7bca49d3d58ecf)))
(b 119
(k 0x2b6366fb34f53fd133150f0dd7a98a92853dc31b43cc580bec40cad8095e76a361e4df46c5957133dbb012bcc93d61e688bd0d21a557284aafb274ed036d3d032f6031b345c30b)
(b 123
(k 0x819a29b21e96bdd2149517454ff42cc94047b202459462371f4ed36689dc3dd1668ae443e42af)
(k 0x8da856d29cd31fc35c7b48496579a61826f42caf4583fcb4a14dbb4dd3e428e167b9f2988f742cf64b846cdef743c810dec915e649f275c2d1610f3bb242a4ee7db1536d5))))))),
(b 162
(b 126
(b 100
(b 180
(k 0x9a8c67ea2c8c98293524f120c4964678892bb54902345907199aadc8720a92a32439064f519919fa4553d4944990e31c666aa3)
(b 166
(k 0x4d5233d52d47c6254641c5415b5aa8e2f2509ab0c974589a93f5d6254d5189a93f8128d0719)
(k 0x3188bcd525525ea78adc9f23ca30e6459e23190e4b9360878aa4b594648ccd483a0a8cc8d46b509b415467e8a6a2ca38c9dac3)))
(b 106
(k 0x5ac5d233549b08ca8c7f5a8a3329262a9374b47c8aa2e8f8b728e32ef0a3479366aacc49936518c926e0615ac96acac4d96e5688b5d9fa91848d0243a8cb723c8d26d6b1b)
(k 0x9aa1536b72ec9f0235365518e56498d2a5ab4c1)))
(b 168
(b 118
(b 103
(k 0x23e24b5cad52c56cad0b4dc950fa528e64492b19119a186195a2e47c89475179ea6e6a85863b7350d4d4de4e85)
(k 0x233270e65697e5a9521cc634f92e4dd651d16a8ebc452912aeb169598293937305274acd42962a95895ab5372d45d2256b5363303))
(b 110
(b 100
(k 0xa4cd52d52c9aac3434753711b9bb0452e2a8ed3caca3a5fa5a25b2376a927acf440d1f308459869e938a7d0d3756d2748d0a27c8b0c239aacd319)
(k 0x8f1dc8b21c7d27c8930442cb64295a479364f9d42cd9aa3a5e2dd0b34a0629eb749c8f40d0225b0b4bc69474eaab))
(k 0x2f974b32ec870695992a44b349b1765b9828c832b04ab2ecc921d46232c324c1124d6b8c2ab1930366a94bf)))
(b 182
(b 115
(k 0x8aac495856a14b38a9fb7322c5a81028ba1ad450cc24489bdae4ec54296658aac5aa6a2d4a519c45ac6de50535938b58ac6c79)
(b 118
(k 0x4641cd6e4da2a92d647abc42336bba936929ab034d413d466c693a6e911ccb1295ae56a56066734941f4e67ea928cc9d0aab)
(b 106
(k 0x4d56f191dc8726c2eed210ecd2ae327a93692a4cd5)
(k 0x2323bad4833f4bb24ccd0836c96aa49767e9fc2de3241976a49fa599a429ab78c9faa4c6c5b9221fa8530c9b24d52779ae5982ea44a52a4b321d252b59a524fd1aea29ea93c651526d253556aab))))
(b 189
(b 115
(b 84
(k 0x46d5a510de9a93f033c4ab08b3a9462326f55936b524e296069ba264a86b23c9f22556c5)
(k 0x42d174549ac6cc35744566a9188b14cea42de2b50b145936518ae94d1b4ad4a9293f031358d9623c98a5760641a4cab))
(b 103
(k 0x15d4a732a48330c4669a233132d48939b149b18aa499a6b962599865aad222ac32ccb52dc14c735ba2c44d8a6199ad78c9a492946b4a2a618892c5032a4d908539a4ac58c93693)
(b 118
(k 0x89bb4f125c7b16c47c654909b2956e5693e539d28323210b198198674a9293)
(k 0x2b2a3524f11526696a61bb45ba323990678992851062d47340d6e4d9a430e06919e25996ea4a4c32234adc9b768528df032048f51a9240ccd2dd26b1))))
(b 91
(b 203
(k 0x364f51175597e609d21b2b78da8b253c418abb2f862aad1b928ab4391b365815fc74224a9365565d817d2243d3c895888d8d57e0e68d35d2709b97cc2938e6ab4d58b19)
(b 179
(k 0x25a25765fa948133460aa4b31fa0cabb28cd74495255966b129a8e8216bb13475819b9ae8ba86a2a06a0a5e1819ed766ac5)
(k 0x5a636898c56a92b3f56155c74f516626ab72cd62619825f8ab4ad8b15)))
(k 0x1d4632ec21d521271b8e7194156a59aacc927c30a366494a2968da2d3748c79055a94c3275aa7ebf3041b2ab23cf58ba6e26e93aacbb25c9f8c982c5))))))
(b 168
(b 122
(b 103
(k 0x25e7361a54bb2d4a9184b313d3f89346527599527ea5e871455852d82817ec3898aa9a276f349d2f4b63a2c25b0b6732e4930c249a1e32a3)
(b 100
(b 99
(k 0x9eaa44d67acdab691b4c5be3282a6a9da87274ac53dda82a56479ab2f232cf9452728cad44d56ad5b99331f0898c8c33727a968b291d5d1be3264a564197703)
(k 0xa73549334c8b0ed3f51945835cdeed4991e3d976c3))
(k 0x2554e732a4b513e0fb194dd17474f32ccfd5196e4aae4c9)))
(b 118
(b 186
(k 0x1e55b0b2a4ab4ec2adba54992d7186b99a61269940cfe88956a519252a7aa1987574ab958dd174bb326d69da141f4a91cd563f8aaa57114f5196195942d3f4f66e95)
(k 0x27f3547d2b119b2a6a96a766e9e66492a97a3e85cdcd30953598296a3252896a22736e937294c342cc1254d54e5da085a798254cfc6140c7f1377692b2d10a81912c334e7b17))
(b 126
(k 0x23ab51f51f519328107d40a4cfd27c95a46979825b96f045dccb28fb0c54a3eb5091dcd865ba76599924ca064e111a5b0cc1374b921c4e6868296556d358ca36624ed09faeb13195667aa347e2ea5)
(b 110
(b 178
(b 100
(k 0x8549c4d2250330422d823faa422d7e608ba4389cbb51f41459d72a5c648da073d51a4e61)
(k 0xad76a2c8f26c9f112428ea4648f214753f4c260a8c20576859662eab29788ed85050c240a4f19519baab2a41fa87558409fc752168e9fa612a546b9))
(k 0x185238cc0d1d4bd1f08cc6cf348d027ea1697a3f4705cc64f3c484ed47194b54a859fa97cdc88a3a7ea3327))
(k 0xbb2e44ddda8c84fc6546a53241f55617ea32e45fb0d374c992f3)))))
(b 180
(b 126
(b 106
(b 111
(k 0x1f23c472ed195744d9763eaa447aba28c8f24e6a8c8499757681)
(b 99
(k 0x54994811fa5290351cfa388819752321d02b52cc9a843995fa8aa3ab9)
(k 0x7d1a47145ad43f8510fcf12e5224387ea44b52345508d49a0516bb2a48f11f318817688125c7f22d769293e6a992549669b)))
(b 112
(k 0x3742955a145ce9fe5da32a324d03670935d9da6c9ba27e9aaba81244fd51a9757043a8c936c8c248d1c9e9266c93e6e9aa59515414fd1fe6aa7a40ce54717)
(k 0x2dc28e064d4ed6183bcd56e4190e6496660a042889aa05865696e16e81326068890e8f89adbd1f5ac9c27a59518d913992a7aa35a89ea6aa361a92273355256f17)))
(b 134
(b 112
(b 102
(k 0x40aac83294933f45594649a22aecdc3f546a0927470834392717)
(k 0x899ba948727cb124c7d0439b562528faa30a5ae8d226b031849340a3a7e840afc69295119b8519c4691f4b54fe8e415410a3c4a831552cf5525394462e85))
(b 106
(k 0x519bc690d31f2a4973f5492acbb26a608a3a050b4fd228e95294c44445222ad115b9fa27e94c45133f57693)
(b 115
(k 0x45546c947c6d4449309551ca24d53721d5d51cab40a148fa6a22b6747c8524ca25594a102352962291)
(k 0x14749a448110b2a48148adcd70d2268c28bad49515d59e06222a92ec692d4c13266e24d113062e16f112ad1332488b0522a5))))
(b 158
(b 106
(k 0xbf1a51f0fda496e932acb52ec27ebf4dd22939922fe2a05bd946a919cc44256465dcfa2a8d228d52568da9b84769eff155152b522b9)
(k 0x2c2bb49a4525177114b5490814289aa3efd4b50b5751510e59a4c2ed028589f1148afc0ed44a049344d52146255d4a7bb4954ec55946dd11d7f8aa4a8fd9dd9c4ee9e9ec4d22b9))
(k 0x55a14b12965d9ba58c4492a925fa7a769aab91722e5172948fc9d0a22e9396aa52ec51e7a76ae55264856a4c49092a0926b917428d11204eec91114596e5c8c12e5268faa56303))))
(b 156
(b 126
(k 0x23ea32ed05045ad4a38aa52499ea28c9b24ced8ba7e1271545ced135519264fc6606b1)
(b 134
(k 0x47d22bb4552d09951a8e55d1947d1d42d3f24d0242cb547cab48afc42d7e34a0622e3e4b9565da92204f523f032ad26b1)
(b 122
(k 0x10b40c40cfa931178a8d2126b1454bb8faac2eca34e63e11f48c562e76a96b9)
(k 0x5ba3eb15248523214b8cc2d465f9da6e9ea9ca7eb923e9ba2e9691f93a7e3c9471a48ca5a9313740a7e95ae45c97e3c89234c7d6303))))
(b 177
(b 126
(b 100
(b 213
(k 0x4731a8c9720c8b24c4bcbe93a0631916498b54d9066f)
(k 0xabd0d3b54c619625b92e489524181ea8d9b2f2562c40ded59aa8ee71f08754c9751a566196f270936196e6c90e4189c9bd7d21d3558410f712384f712b0d64b340cde565399adcd4717))
(b 106
(k 0x97a6ca33544d946479e66a8a1ce52935525464cb4b16e51a527a92626d1e6489b6acac2a67d519367a9aab3)
(k 0x132b32dc22e875863aa33542466a5d8f345d0e76a4c24d52214bb18cad2a5364b982c5)))
(b 186
(b 118
(k 0x4d53b4d9065fa3e770ed9a92a558b63c9925d95311039a55860d6ab2955f0bb32a65223895a2a8f254a4c0c6f34d97e379764c92e4185fa649318d032eeba0de732fcd54a51917e88aed5685)
(k 0xa951c0c519265db349509aacd4b7994a4aafc4ee068f926619661465990e54a4d9aab049a8cab669765f922b1))
(b 132
(k 0xc34b4b728c772c41232f96885ae68eb3b64245565aaa6146cd54d625ca7ea3c7c24d8625b4f44cd5629925aa220d589a4572f30ab5b9862ac934458a09362c451f5898223ac4a8cb7314933557317)
(k 0x97cb415753968934a6231712a8890aaba56608ab28c935ccfd1f1622bea7a256347c42ad62e4c849b34aba3ebf11d8ba26b942c5cac5e6b3103ab9e6a393b4299a3489fc0e22c9))))
(b 159
(b 126
(k 0x93a8f35093589865bc652507fac67e52a4e162bb26c6f59499a3c4409b7fcd56225262cacfd46487264b92cd769298717)
(b 186
(k 0x1765ac0c24556cd2cc59ac4c90b61571942c0ab49d2cca52c45224a841936bb44c5ba544f54d89a6aa4a2eab42992c5)
(b 178
(k 0x9b6292609362a5261c46967e966a905bc44a56c9826191f4947fce53f4d44fd565baae9c937116299ad7)
(k 0x2ad0b2e4a93f52b09aa458a549765ba8f1132424d5758e23033347f8b104fd569188b1519334fd30dae81c7cb3))))
(b 186
(k 0x47455add112cc1f60a8fa22b532454881cb51116d6e4b9766991123d0334c994981f5269592a912d4a51fca914d94a927e88295c7f39a1556c5)
(k 0x52aa4f314649956b930488956b5055c45265b906768e6c540c4f936c91055193e39a5241926d3))))))))⟩⟩,
⟨⟨(b 162
(b 103
(b 165
(b 182
(k 0xff4a4b4ab2a494abea531705d6b88924485779c252cbc294a9b18aa50855448da409c353)
(k 0x11317084cbdaf2d44d15040a6d292389168a2a7494a4ad093f5353e912c712b42e2af922a899538b9869fa6613f3d4b5314a515334c385952a1))
(b 125
(b 168
(k 0x224970855f912a4a42c31b4b51842162ea9)
(k 0x49aa475040a46968ba163990a24c854850b6193e5511f30a6289a6a909f21422ed763267126448c68f98e5093f271298ba2613d958c64fd5c8ea5f4942c54a0a94cb612dd))
(b 120
(k 0x428aa9393f2d5342d65ea6be4670c34d8e6548daa1)
(k 0x8a3693e8f9a4a51f44f4ff448da8594b070897fbe491040c1e4e851023a92e4191e3e94a22e8147d1944d2727d0a1226b2d47506b51a14f997942bf))))
(b 110
(b 157
(k 0x83a7ca51bccb30c632ec971cc44cf24b52f50e2a8ea3ebf0449a65e8594289a3e1ff2f3050b50e0e9b)
(b 121
(k 0x1132151f2dc771194d8206129b97c1cf9)
(b 67
(k 0x24ebf14a7f9ae4952f85a26f94d4159a9a265f1f11376a4e84a9a7eab2a0a4285a6e8fa3a14eff58cb102ad6512a5242c142e5f07)
(k 0x22a4fb0441d3eb72147f29c27ca193a268312f4750b96a4a90840bb60e9b0a3afd423f8284fe9f2dd0607776c1d468f8771ed071fc8520e509de8990a8347c7f35))))
(b 117
(b 115
(b 98
(k 0x2bad149d1510b3e90a28915789faed4048ca9a2af190972aa272d41496c55da9aa0275)
(k 0xea772dc8d1a42d8d2398ee4690a28697a3ceaad25c7d0ee4991347c78c5d0b308a9be51712e3e91f2d11720a6e97c1ceaa5))
(b 155
(k 0xa11cca92943493e102b72b47d1ac4fa260e27c692941fa427525d429b0a52628aa32909d4a12060ea30f19097612168a325525d4a5195293)
(k 0x11526ca109f8c9420b6b4a4e9683ac1d2790a952656b44b71cc2531f4da6aa4c04fd)))
(b 152
(k 0x244a131ca311faca6c146f953b24305264193ed151c4693e22f5d5096e8fa0ebf12547ca28ba5e448934dd1731d3347cc623f25658454ef6b50d0707741ed72f4cceaa5)
(b 187
(b 125
(k 0x1d4a531c56a4c7b20c972ec6388649849995baa9)
(k 0xad28c9323c9732d432ecc7054b2d3652a6a3a94260962196c755cf947d465dc04284d239ae63d8c60c12d8a2908e63acb5654d8206aea1519965d854a04c128440a6aa344cbb25d8eed))
(b 89
(b 208
(k 0x1591362856e8a9764bbb4a928c2165e498b12154b454d250afc968ee4993e50b444b93e549aea5)
(k 0x4ae0e92a2aa1a4e97a9296bb43c5265094ad1034ac4a3454a140a0e24b0b455073f53547ceebf14997a1624ca92149128441e163aad669768932eda2286c12350b2142c502755f8afafcd74754b37))
(b 82
(b 194
(k 0x3047514208b2b48519285da68982a1d1d0108d588ea539832f0c758942649523494e68d4c0fab163942808ea284755f94e649a30b)
(k 0x28c4b84ad62c74652548536418753c49b5ba6a6581d6ae64d1c9132d46ed0f14992e50b44499625b89fa5cc95092226a6b1d4971159aa5e929dd46bf))
(k 0x9b335252d64d9625192e52bb4c9344bf16e4992e4d9154250b3c5493f5626594e0a1afcd4cb529dc26a7d5b8d248a5e3594e6087d2857e4d992689069f))))))))
(b 178
(b 155
(b 117
(b 100
(k 0x1a649dad073c4b732c10aa39e9e249a2b6f444479264daa42864e8a83aa3c77839970b)
(b 95
(k 0xad2244ee0e7f88e4ba047f90aa912b8a942888ff2160f470752760e498486ae939d4f15091b0b)
(k 0x10b0aa216a14f4471cc9ea168f348beb718c6b2ec992b483a8c9715a518ee4992e4c83fe4e8aa0e554ecef1a44ee2a9faae93c2d42bf)))
(b 187
(k 0x13656bc4cd42ca509d639268594688a7cbb2729ea5a50a2208f3198f391394da429fa75fe85a2aa9)
(b 194
(k 0x48a8eb72a49d2945b99a5d95252c14274a583a029fa2a3a9430b272a591e8aa0e2729691c9f295194e93942d07294e6f1)
(k 0x216728abc50b2e61dca32ed5382afa66a62549a20eeb717cbb18c6b1cc8f096b1d2e931215b93e5298e9699a5dd4de29d))))
(b 125
(b 102
(k 0x6742d053fd012ec4848324dfe8298e5dce42232f42cd682a025da7412f49bfcd62e8bb52a168cc1c8598e10a52c0465558d674926dd)
(k 0x14b40a725fbc4dd294bb030c1d4a4893ae9093569ba091979ac4150a48b74d955a7c80a0e9ca422fcab484d624cab42d0540576c3))
(b 115
(b 152
(k 0xa551c1d15364349226c83ac14fd1dc9ec1d47394944ea728a8a32060f2f)
(b 117
(k 0x9f2ac2951e4d92e559572950150c4c99a7a8a83aa8543829de97a167f90580956055a38db0747d014ce22a3)
(k 0x37a6c773649706f9c9224ad3ba1a8c102a342cd99b829902a34e84bd226b214d955a7c4f92f4e50727d1e32976a98359b507558bb4bd0b27d3a2744ae5e779827fa729bac55336502f1)))
(b 165
(b 95
(k 0x4e4a96ba1682d4c5886bac6724197651cdc27ca984a0a8aaac4e571318b690956c30b14f9762852b3054b1fd152ac9d549af29)
(k 0x2ec216b76e8a951a0a5dcdc11ea951ca4a104fdbe3e8aa1682885b755208e47942dd2c5aeab0a34e906478558d42ae668f54823ca155b74d92c5ae584224a6888eea328586a5))
(b 175
(b 100
(k 0x27ad74dd294b527455331625588cb0cab51a526ca4f05424899626c956f1)
(b 90
(k 0x1ad56f14153309cac5e290a3e99939829ba8acdc20a54a6c9323d62272ff519bb29)
(k 0x5893ef114695822ac4ad214b7789829d9de4fa0451a0a8ca668fb0c97a0a3290a839290d294ce50728dfea909ece5094e8ca3989ca52b14de0a83907619094ad1928482b6556d7)))
(k 0x2a4e906374a52fd49d15))))))
(b 182
(b 165
(b 103
(k 0x10944d2f4a420d297492966aa6619c25faec42e6e4bd3b409ae033b5e76e92055f2530b48aa6dd083b356a4e94213e9d42d22a3)
(b 208
(k 0x549449d28cdd364d70ff9796abbaae8115728a84276b2e1)
(b 187
(k 0x9b2a4ad384c3374c74d40ff3990a6aa3099859d2bb)
(k 0x4d5decd244a116e4f936518a4cee165fdf49a898cd50751a7290976a4b0c97af66b91aa58acc85139d9594fd494ee173707fa46b20a340a76160a390a653732e76509774dc1d2049bbfc51a866ae9))))
(b 175
(k 0xff30d055ccd13c4f94242d5de84a4e8984d956ff909bb29055c853f7fa173701e61337334a17fa0a709f353)
(b 125
(k 0x1095596a50a26ef3e4a50c3a6a56af94aa1a9697c1d532de4e9ba50a4e374e13bd274a513aba4b0b0ab48a4a50a8e83a4e152bb486721219ba754b4e54741e5eff)
(k 0x2a4f90a4c25217f9f2217372060e12184bfd0b5264a82884bbc49dae97c1c1465da3a6a5da7ea4a42ff9cad420ea3b9aa68587fa0f2f98861bfd2b4ecef20ee954d0ba38ff44d0b41d56bf))))
(b 186
(b 172
(b 175
(k 0x10552456d6a40992529af53334ac855d549f28d1d4b60a49a12669db373e413eab28e0a89a624b91e7c9a3291de95a0e76849a84a31ad2f44cc9344f9ae9695d52fa4a42c3)
(b 155
(k 0xb707d5ad1cd12526ba76a39024fa4c0fa813aa8e47a524c85b9453e093a49d4d14c54761a84274b582a42b782d50305a2a9a4f95d564518e65bc15870720a3993a4b93e7ea525d94ac7)
(k 0xc382b44bf0bf7ca1290a0e949a32f051bf4a13e4835a98e4999b25)))
(b 168
(b 132
(k 0x44c8103eb0d424f91256d4a58bb4ab4bc13739588fa9d90a14a3d93eb725dda25e88a8eb725cc32acba12f28a247115b2ea0511272a3a5e8528546b5)
(k 0x294ab0ff2cad5371439d9da3a9fe8109ad6e26769029ea420ed2290b2b4ec42ad4ffa3b0d2f28e174ff4bc1768f3b4456a55a56cd))
(b 164
(k 0x8530d2142525204ed4cc9f28e979dad71db05)
(k 0x222a557d474acfd042a84a54d6d6af8a57e926978294c92d6ba68dad2b7cb0c2bb113e6be97b5c5a8bb3b50a648c32d542638a9a05334a4b50ed32586284815aa535b33419281a99871988bbd09))))
(b 190
(b 168
(k 0x444f12c4a53a430c9d769525d91e5394655847ac489214205463c90b3b2754b0555893aff09d74c2d6acd)
(b 172
(k 0x12d3bd47444f90b596a22b104ecb4274aa3a95691808a2a052930dda4b5115ab343c52d4ea968a8aba7e52a29f2524c73e6dee1)
(k 0x2df494dd53455014cd292a4c335ccd3f4f93a42cea988a3a9993761ade74939425211a4733b428d3952d6a4f5614a53348c459aa3a26ff)))
(b 146
(b 172
(b 155
(k 0x9d4ed09514a14444dd531530c4ed4aab93a88c842af19485864e92b4666f07)
(k 0x1758393a78a2a68cdd6f514c34a4f9494485869493a95861a52a5a78f23e84eca5334b52544eae13eab1cc8123d131e41dd4a63a8cbb3666f01))
(k 0x30e2b3b3c4ed09da6d86889564e89d52c147695266a8a5584ee2337274ab2960a276bf2bf153452b48424e420d285146751f4a976d1d8707))
(b 122
k0
(b 134
(k 0x111829e28a93f4704e68e50a7e0a7ca2a223476bc4d0129a88b0e588fa6bad6142e90b547bb52d16b113e68e2032d0d780a2aa12ac933c451b0ab8a92559e249c466f0b)
(k 0x8e992e9415211054084edad5354a6711088a8e813ab060fa813a6765494b07))))))))),
(b 111
(b 77
(b 163
(b 60
(k 0x2cc47224951ac1c60e858ca8fa3c37eae5c885c0d3583a3ed904b6f9ca39616409722069892d259a9e2a1)
(k 0x25417542e750d2734ca5194508c2859a63289247a4e7106d2548e4792640b7cf32cc2cd263d8ce388ca4490e45892cf))
(b 123
(k 0x10309494490659e281a8487409364482aa04730fc511252ab30952e936438b31ccf10ec2c995266d)
(k 0x142e73ec63052c0cf3889aa7f9e27da4a1c41f2050b364a57acd454e129aaba97a16a08f341c5d5052f47d390c2a5888a540e0a47)))
(b 98
(b 82
(k 0x166671ac7317ccb0ab2f996359366d09e33840d563548c4532cbe519369d0cb47936166cb34cbe518e655)
(b 72
(k 0x1cc1ac474e9ec6726c174590d4ae118fd0fc4519c71174f51acbe0af0b1447b1740577ed94e74d51dba92c8e4da2c33c732f866338a64d89e93)
(b 74
(k 0xe6950944529423d2a45956612e42592a26a4b32cab0fd16529265c8b2229540f75342c9e2324b24c514583924d2a9d)
(k 0x184ba449ac154b29aa164499e08f308ba699551615c0e4c25d11d2a7307eb4cba859b64e84eb7cc27b))))
(b 89
(k 0x7b278b29d020516553088a59913073ec39844dfadf274e26d912af1ce0c341445d6788464aa4f3c4717ea4c7eae40ca1f739362387a9fe32a233541d0305d789fe8191ce2d3)
(b 86
(k 0x1728397c87558ca339366d17249acca3)
(b 92
(k 0x3081ce169791c5d071858ba6b216d92947e40c1c3d9962f8d64d8473f50ed30899b461204731d81ea358cbac3290239b3c1dbf4be930c63f4d62e9b24982e89c6b364473f4e6af)
(k 0xe3070da38a4cd3055499a681))))))
(b 146
(b 96
(b 74
(k 0x85b8d0341ca12168194a9b95e50dbd2f15e49105446ca83cfc54d42889c70f)
(b 174
(k 0x78c650350c630597a942719d6828c681b3ca50a19ea0b0b)
(k 0xaaa144d4339d074d4f342c4661a829ce4fde685cdd03085ca69e06b9f26c51b0e819f46204ba89f4730e74b2546f3952fab849c45092bd0341e7f230478597647a644d8ca2c92a4795e49)))
(b 108
(b 123
(k 0xaf26c7d0e6a128c3990e378f650a548113212936bd5e2399ce85a4c499e23c6561ea93a09dc4d94221f531144944a76142439b4730e749a8298892774c90303)
(b 95
(k 0xba328de4f043cfd297aa0e75a0a7d894a4e066d1e27d91e26af5a58926c8aeb660677)
(b 151
(k 0x31ca128c8f2227da0678a4c478924ca0a3ec1c82a0e819f66c84991f4b4d497124aa77)
(k 0x10f479466ca84819e293099818a7c44fb52e0e94865d2c83943034dcab0b1374a8ba188b211f4b24d1140a0644932f3))))
(b 72
(b 172
(k 0x4150f098b3d969a98e73becab44446676a19b2b99f6465114ee1f03)
(k 0xa13ed075050310540d1683894a2cf1498c688c641d68c88d0540d163b8a0cd51d839269b153498ba6382648b9b839cae72bc132819173640e7614271d4d734bc9352c28596a5975377d9cacf))
(b 105
(k 0xcf4750329523285431f50b)
(b 87
(k 0x4ac0f13e92b1939eaea4a4ca520482b1c8f09a67a9ee313538a4681a9f070d51cf364085a2e88cca4f14d4a55ace542e9626a8f40d2b42e1e4145050382b3d0b4d549206cbc6646a1)
(k 0x49942951297190249896a0ae73ba5cc7119989ce1dca1828f6a3))))))
(b 153
(b 96
(b 98
(k 0x85db51d19741395132264da3ca7a0adf13f9ea2703)
(b 91
(k 0xf303f4ae7b3ea324dd048f27a119369da32f511e79a264b5138c93711)
(k 0x3cc6b49d1d4245923a8f46484a5e20b4532e825285064e27a3c4f70e38a6c8c9e638a2d0526c1c222f34153d3e9762ec873587d1ad1d4d8a0c9c7b26c8ec451ee3)))
(b 108
(k 0x88c9c8292e4391e3d5114145190e47a84ab0b2827aa222798e81bcc88b6c358f61291dbd52651b3c444da3e90e279298191e9b)
(b 72
(k 0x11925c7b2548724c1ed4249b7c42502818ce7aa6cdb0a14da0a519722074149b3c35a0a94a2241507659ea4985741cf58e882cb4b941d1f446068b)
(b 144
(k 0x38d0733c930a10c5022b92647a8c1972f474a54ee2287a16818a0a4d1d40c1aec3137ea5244e0a8b)
(k 0x12771972a324d413d44662671a92a0a527a8a7b8cf58e840a84c765a2c26e0e82823a4f83b8cc724d4612993a3ae33d5194147aa168ca843e9e6409325289b5088f1ad0351493464e3072e51661)))))
(b 167
(b 62
(b 144
(k 0x13f44c28afd899ce8ed1c8128a8ea6223aa142e96aed5cb9a272711d57850a2c77206ba6389693a50ab69c8a5a3dd5fa2aea131ea703)
(b 96
(k 0x40c9534ce347c1a671459463790e216ab21c6f579f44b92a0e2408de5f10b37a06471ad1604b3f3f50ea1)
(k 0x85c0d314ac5ce628e881cc51d678c638a32156a121c9773bed2714a14b03458f65792a93b4c092cf558ee4aa165094a3e9021ce770de7d5181de06e74b8f6b3)))
(b 69
(b 179
(k 0x44c1cdce65a13074ec4bae41f4fd45b4c1b5564090e30996898e605539a8ae71ac5732d16a1)
(b 166
(k 0x13abf9f7731f72b47c8944c4767e9ca8aa3aa6575f695a26a11116fa3ad91898e957a094aa3a761dccb474e731ea73d)
(b 75
(k 0x42c3ba164ed951134d133c43f4fa1faf150a829ea7e6cb7c226552947d50932558d64490e639b2e7)
(k 0xcb1c53aa121c61294991dc65073aad1623a7891d0f32d3a7d9f48916591a2278a824d9127392f42d115053b4e8fcb3))))
(b 48
(b 98
(k 0x2f91240a8c37d464b9ec17cfa35902872168ca1e818cf154e71c5f61f4ab39d1d17d132046b6fa2c33e063887ea95be438b6bf61648d0b17c5d295ce73)
(b 86
(k 0x5555becaf28d2743d030b981acca5)
(k 0x1164c8ca408d6bb06b9ba0e6397269a32952324b902639463993a15e6b38cc72e4d34652a71045a7b9742d2f3ec520d39fe6d6b4ed0b4bcfb3892f3ee6e15edf41db27d)))
(b 80
(k 0x9b0819969b508f6698e69d2062750331cd3379c65c8e6a31dc40cae7da7669873595ce51e3a33d968b)
(b 86
(k 0x12f071dcaf0a39ccfb7392d43e0694a768e9b41be06738ee65a3ab3)
(k 0x81a6cbb25c652e41327326cda528e2774644d84eb2d0325d423ba04369368c82fa746112f39c4a8ca762e32d146066d2943f50341e628c9ce8e955428b))))))
(b 174
(b 62
(b 159
(k 0x2627150d7318d2b25319364262b3579c65c9423ba06cf)
(b 162
(k 0x50db73144cd538d29050c0d4345a97190a124e6259a3acf)
(b 163
(k 0x9d146a2a2638c65392bc5cd3a81c2c445664e9572754b4ad4398a0689b6c3dabac393aa1a8e899b20f696dd54344d1d45b7cab91655a061ca51d5d131de62cf)
(k 0x222db275394c4252ab84b3c679166aa325598e88bc50b1538484d6eb578c98e9c95d4762303))))
(b 69
(b 179
(k 0x65a3c9b24d13364186067a97236a267ea8489)
(k 0x19edf4d51d3ec37e128e99ef13649fa569890b576224499e9cc0c556628fa6ea199e89850b7ccf959311ddb2fd27a9a9b2a1ae695911534934c535475362859ef5))
(b 159
(k 0x2851f18c4793a859c4890935da9a868cb1de6a4ba3a9b07d4eb3c23caa369663992e448aeca52719)
(b 163
(k 0x3ea74b931caf07d6f9b65ca3263a4c770b2b7d35574b3278ee8f07d2f9aa44881a4ce2478ee1be3b9b4611749922423e9a5ca56819c6628b)
(k 0x1be67c2498cd498847cc493224cf8cbed0b13f4ae1225a5ca6a69a2c9d8ca7303)))))
(b 181
(b 62
(b 162
(k 0x8b2bce30e37ab22b8ac2a0aae699ed4931c98a2a9395e89cb529206579c6509eacf)
(k 0x40d1125ce32bcc742cf308b8188faba4efd103204951f5436fa4e73b4cf51293fd9e479b67883da647d49de6b304d799431f55e0fd6fe5da6678799f47fa06b32aea7bf471498818b52342d429d))
(b 166
(k 0x1310fd35abc9b3d4459fad3364b90a1b56827e857ce39150c9b5e4d933deb070fd45b1c50e7a6c97311)
(k 0x1b4f69b21c10e556a93aa107b5095e3fcf33f53a5c99e7d9f4893640769d438cf498c609e7a9fa85acc7118d1e63888a74cf4d90733d0d3d423d724cbf5113fd174d)))
(b 108
(k 0x33d4244d2c492643c59eff36d27364448b250ae64d5fe9bbec2663e6ca2303)
(b 126
(k 0xb9a2d518cbed093fd112329aa824dbd4154e27f9330305bcaa8b50932fd)
(b 72
(k 0x19e72d5c73a5e88a827ea330744d03131465166784b942f524dce89a06fb)
(k 0x366325526ce72e47d0e2739723e8ba4648c9265cd2caf31d49165495cea0a93373fc98a6aa9a82f52abec0f1509560e3e9ca1ca611427d11481265fadf))))))))))⟩,
⟨(b 134
(b 111
(b 90
(k 0x3bc4bde67793f153d4df4f53322c3f64e7a95e10f79ac4fd1d42c5fb2744c31a92ef45879c6cfd4fc2c58a2a40a7a999272c63e49aa418e125193e549fa458e649b0c96a36939ee8aa32db)
(b 160
(k 0x6da04ef2f48796227ae718cdb9ba3e8aa2ed730c1f4818e97a8ba26a9)
(k 0x10b61a851518cb12e44ed265c9127a96277942143277eb5c5893e6b8c23cd0b4a9125e97214279b7d1b6d9093cc9321231bd49f54abc45d526d9ae0496ba068b5087ac24fd40d02a5)))
(b 114
(b 90
(k 0x939e2f5455294cc4d8c60d30b2353349e127eb0c9f36c8d9ea539e626e9098cf31e71b4cd2f45527738f344c79c9d772c61216b50d2b56e132f49dded7)
(b 163
k0
(b 95
(k 0x465aee709fbddcf2930c27ef54b5ae61a1e81a4c18a8508562a4d8644952126851851b1946f1a4b112f778c253962810a1bbe5e87a3693a25af09)
(k 0x89a36a8bd5153bc11af384a067c9de4593eaf36cc3))))
(b 117
(k 0xce930429ae8119dde9389398d3a54c249f3dcd13f43d5fa3a9de35849e924dbd5263994698897aceabbbd1324d1b13f77c2d0f0c577a1e6bbcca90937a9e6629f294c9e1291)
(b 112
(k 0x24eaee70612151773b5cb128d15424af43c27ef743cd75894aa9)
(b 118
(b 132
(k 0x286129b2bc1269b7aa4e24cf309fc4d3b4ad0b319e6f549dce11fbbbd6124a44beeeabb9d1942cf349dde91)
(k 0x424d10293577abbcdf8f9e6913dc4253a9394613b151d4892c44fdea94bbd22950e74893a9f14b489cedb))
(k 0x49a7ef54cc850e748a7425685a4e539f2f5455228b131475227390a8ab6c112913ddce475627e93a7caa42369d84a4e1ea93424ef49d229b836c9a849e277a44f72bd62d7))))))
(b 122
(b 132
(b 158
(b 80
(k 0x48b0e4ee73d5534c51b4744aa4eb708da669e48a2a98a5a9d91b454df93b54132918fa4ea5a76ef)
(k 0x991267782354ec9a7964950935d9ce6acf42bd6e77c64265920d597a3e93b2487469de5692a4989924ca95785182715c9f84a436146ca747d1d3d4fd0be49a7a8fb55191269da4ea1a168cbbd226b))
(b 182
(k 0x10914384a771b55c2b4998dc9c93a42f729ce745424c8973a9e8e96e8c962f512212662a4499739625691293942037b1522f58cbbcdf)
(k 0x5b9e31b424910a7ca5ce8d9129dc042495a5e824d4ae73bd194c84cb9cb73565e53d529fc5c246928ba361872b84a32216a9225194bd5b50c917e92643491778266fe7d2a51925aa8d3def27)))
(b 159
k0
(b 144
(b 105
(b 111
(k 0x27f1d4a91e4998af323ea14bc9da4e2f9de8f926910faa92129f8c092e3e939fa89)
(k 0x424ef093bf5e68f95297879a1c7d3bdaa9f24cf91128f9fa4bd2927d2745cfd3bdaa91127799268f91247ddec5))
(k 0x22de6b704ca7de68fa560ef8f9e64322d5a54b24c50ff45c435131f3cd6e1132f3f49347cc94586ac7cc58a8ef12fa899262bcd2b2848923e9798af94a49339e4e91))
(b 131
(b 90
(k 0x5cc6d330a598abac663eef4dc1519dbccfd8d8f3779fe7babc46cef79a3e979129dc545b9e68a9ce7e93e8e98a49862e1d1b7b95a15f7cb1481264f324ddf27)
(k 0x2ac9c7d39d0b45d3f3cc8a847c54871fa4490e9f57aa41f44328c553bd3e7b8a92648f47cef205632352b3de2a5684c9524694240a7cad1845b3de4ec9))
(k 0x232bd454933f41f559454e74a519489fa81c9d2124e789e67b9fa81a3b1b)))))
(b 114
(b 132
(b 158
(b 179
(k 0x2c689c6d1d3bd270897badd41)
(k 0x5d4ed3693097b9d09398456c29149964fd2dc25f1518d6973826ec2b2a92e74f5265b9fa0b2a4cc64f9438a88ba4c4d4ec9f9ea6cc925e25f154f53f56d3b5449fb0a46126b))
(b 174
(k 0x4da1d626d26475109148829ba344392677a84424f1579ea77a4e7e89bc65ee89)
(k 0x48c048abdd1942412b1a9de9b4c89fb9cb254a32095c253744e5f013c4f5508ef1ea2ca9ec06128c9e29b21e9f17)))
(k 0x1433150f20680936579230b45c43c4342602488c6b924c426169784fc24b9456068b847b148794aa42246b23c4bce68798a7f873799e2915b92b10397a36af1cca73cc2c4f356a45fa4da52db))
(b 118
(b 186
(b 132
(k 0x2972b0f6489861231f2c4b72253efd4a4e72120e6c3426166d9fa19c7d4deca8a8a594a330116573a9a276610918a93ea6d84fa2ca9e8cbcc4885b9f5290429f68715b089498661a7a3e54632f7)
(b 137
(k 0x42b9cdd43caf37c3e94afd2327ec0424e2a96952f70d57b8c680a1661a3e49a320b19b9ab8717cc324cf77ea5291)
(b 117
(k 0x1f23e9dee7)
(b 97
(k 0x11f81c245b28cef0634de3e949de91085848925188cbbca148b543ea6e819e677a520fb038fa32df)
(k 0xef0b66e8e63187e85a6e50a4533274294f63e9226a94208f48b75098f8f3374b13de2a11eaf12ed5214a117c9d24c8794aa4df)))))
(b 174
(b 90
(k 0x13f092a494abe7e93e42e026f9ee779268ab743c63e4a8a5a6f1579a524da662c6f13cd52d52c69d9628ca62949334ed4b13b7bc55774c424cb6dd6ab6cc3)
(b 106
(k 0x9d6a9a47185a3e1373eaaf0b47cda51a7c1f55e6a9bedb1b69508f348aa64853e1280a3edd475314b4d53e9ee49aa443936509264a9ee8c912d7)
(b 98
(k 0x57c7b255152e4c336c1533d6b92a6da065c9874d03eb5e02405b6649733b1de549e26a9724a9b661ca4134dd8094e6a912819de0dad5649529f)
(k 0x3ccdb264a542cf11196bae4c30b96e82527bb74c235ac6a91b4ef256ae71))))
(b 182
(b 90
(k 0x73bdd3f454c92a5330a5d0dab09029ac55244cf342d1913fbba2699a76a5b9daef51fe849f2df09b848c66ea528593286a8679a320a14da7c6d18cb92549eb9cf114bb3c65aa4a5beef)
(k 0x4ef0ed737c55dde4ea2a6d9ba689ee7aa04425524fa428aa66afa3273936519866d909186ef3e4e7454a76fa8414b84b7552789468a9de1b5096b9b6b1))
(b 166
(k 0x4cc2062a80a12c9142ef1c4852e4db0fa6a9b6649420e35799aa4c3137408e2285378aa32143334b4814fd156d83ea74a124d5b4cd86252dd25ab14553328552df)
(k 0x13eef97a6f1536c405b64f95261a2adf3d41f5229ea16a1a9ebb8489f4891857758d314ed4f4f4b74666e84a26d7)))))
(b 158
(b 90
(b 132
(k 0x89a1277a4ead0ef4ca6e04dc395a42d8519938d2c92bc84835c257328d0b739a29e89b275267e94ec32369d88bab5de89a12b9)
(k 0x263614f4531cc46e3e549269385915c631cc4714c8f1adb6b715eb90935ba4ec33d4d13244e9e20d29d49c818f86b23d871f62a11f1f649267785f4851f424ef167449deaba7e87c5572d5))
(b 106
(k 0x2e49d6aabc18d6e4f9366daa4bb21e1b4f1454a32a51f23d3e7ba4ec93bc5496e3692a4990263b7cd1)
(k 0x688319ac732058e3e81f5aa4e8ea568b32729d92d71c4df36cbb1ae6393e07d6ab5d92499ee0fad71a56e61aa4b9)))
(b 166
(b 102
(b 111
(k 0x61224ca2f88235abca52ec368d23da84810df509626d92b93a3e7d)
(k 0x3dc1aa9b47d33294fd18c9333a524a5ee0892eabd3ec7454db052c3dba339ee40942b91aa2ceb12863a9482cac5294561e6f81adaaa11beb12753e7bb24c3))
(b 106
(k 0x37c2bcb76f82062ad510f33ae22c94210f36b552737cfb0b465929f344bb1a277a026aae41be6a92693add1b5793adb)
(k 0x1193246fa026384ae12dd4551f092428ef4cd0f49cced564a7c37d0f5794a49b6c879571f55b49cc727c6b26d7128dbe978ce64b0cb9)))
(b 112
(k 0xda2ab45571a436dfa84a326aabc0fd2a70f016e9aa779f40dadb8e9fa54bdc7b95226ef54c53d3be16a8a024487ec753b4a493465154c5b691)
(b 120
(k 0x7b9e2d50ff6aa024c516a7a327a9de78c2c3554f1c45985a3a7eaa429e39268b211a6d21c8b509528ca6ed7)
(b 111
(k 0xb2a4d15404fd1195781ee56af7e9e246526d71227b8c66a9e280b6c406b277a367ea1298a324dd3d3452b52519489ab0b)
(k 0x8b7ac2c137459352257b6d153c425709579267bb5c13edf85a3e2030b3c5527bb1cd1)))))))))),
(b 146
(b 187
(b 119
(b 102
(k 0x6591c5f1fc4268241b24570610e4571fe3646d575bd2757d4b50e1651a1e679f417c573d94615d06a5)
(b 132
(b 174
(k 0x264a11a4bd3240e4fa1cd094c45b509132f0e6a5)
(k 0x216bd294a1274cf3bc895bd2745c2154a0e46d344a5858529849d1b47f01c9fc9d3e8c34f8da64249f61427d3fa4e5ea2eb1a420ff732f439cf636614bd2853d17a3fdce132f))
(k 0x184cf29c7f0fe43a16938871fd3a2da7c2f51a2f5123e9464c90262a1652b3408595af536648fa529021f47f18c7b1a4a50f68ba053ac3)))
(b 161
(b 123
(k 0xbd097a45165692afb08f594ad648de409624a932448fa39b340ae8f64a16a9)
(b 171
(k 0x324649f685a2e5898aa9296cd1b495274429924888625e7d264c52953a348e6c3186348e6bd)
(b 159
(k 0x1334fcef49c4fd22659766694b170b2a653f619128194a2942069ec9334bd32d531b)
(k 0xc57dcfd3b52d3330d274844fd8654c5cb78a5a0cbb54ccb5493a6892a97893a654b454a540ca96197b1b0fb45a4e10ebb54932628c34e8459a57b0b))))
(b 123
k0
(b 98
(k 0x2cac91fc8b244d132ca5204950acaa70f46c866594e3fa2ec331453eae95a2e52992818c353d254ac45a7a5ed946b97a618e7498da2ae713e619225e8831f5612949b17c9112511d064db0ecb09)
(k 0x20d3254b0cbd35ccb3250331422ec32a6928aa0662b9d09)))))
(b 151
(b 119
(k 0xe72f5a4cf2a67b1b27d5128c2a54624ea7c6d31494c3a497b0b44c6188da967d5354385a262374927d2597a2f09)
(b 161
(k 0x8bb0cc73d33d3128d5949419ea5a631b49692acc2c4c6e2a8ac2399064ed3345c325865ecbeb315)
(k 0x1875922e0b788e7a8bb0e5e4498b492a50305ec4d2549d173eeb24ed21495315185ecf4c3848399867dcf531495214ec49d866297b0ba4a84cf)))
(b 199
(b 171
(b 117
(k 0x35d942e8ae2388639a847b13d938d2f90e6c1a2e3f9522197ac7)
(b 197
(k 0x49cb15941930395a4e97a37950b289d5e37c5c46d65a4a2eb09f67caa685a061af1749c953ed2f0ed0342c93a368b91237aa55f4d)
(k 0x1f2fb95a268da3351093dbdf26b8d205edbcc6d73ec950d64891247b355e5098f65)))
(b 123
(k 0x9db5c11221c644e1958c8e46f8a996af31d0b)
(b 179
(k 0x9ec6cf95442bea2a4836a2eca8bb5ca69f2a8a92116af49ca12c6cafb08d3e4f746c87ca893a36ca2b91b2453f40e7715)
(k 0xc30cba88fe7da0c4313d9981a57ad71159da7a379f2c32a4cd2bd0645cd718ccd1cc18d8657917508bfc5df243c5692f5))))
(b 177
k0
(b 205
(b 171
(b 172
(k 0x1ae36a4cf4486e621f494bd039eb1c8f0916184bd8f1b30c9140e7a89a842a636f9)
(k 0x2ca0a963b5ccd5cd0f9ea7e99c5cfb050abd3e7c922649654f4c96698e08ca0eca9eabc50a7b49052c3e7a4fb1dae0d6d7274bd27ab2ae6a152d872f))
(k 0x8dd25ea89a2f3d5450b27a25f0b0c38594a29d2461a8d8e42d9f213ed0d05465eb76b9f25493e29f2f13e31acaaf33df719))
(k 0x484acaa27ca7667823542d733ca9336cb193d4c342cc7))))))
(b 132
(b 158
(b 163
(k 0x4253197c3519084af4cb57a5a9898f1b43c5957b130af5e99a17add32d1948cec29aaf4fa82489163d9b613eaf46676619ef27)
(b 199
(k 0x2374908dd955f194c52d15e5cb3cc705eced2fa8a4e8b82be6697a3663b2848ced132df1754d2f46e7b09)
(k 0x13b464cf45c62a1248a2e9099eaf3d4c71ea33e326e845d27489323e99b3b204c74b45955e99ab6a899a9698e9ecbe134d)))
(b 162
(b 118
(b 171
(k 0x915ec9d23123479d23ed0d1912d3dae2a49ce1f56594cac4f69223d654652d4a53da19435254b58e572f)
(k 0x58cef14193c650f48d0b4840a15be2c8998ac65892b4351950c8593bf426e97a84c78590ae7))
(b 86
(b 190
(k 0x4a612af096ca5738496e77a3293a6273af45b89ed954984a62909728c9a2a1)
(k 0x464f7093d7c6933e322c52384d04e717a848fa4097658a33292be1d884caca4c9d235d857e4eb754d4348d2b43e32fd))
(b 174
(k 0x29e639968c8a79a52f4a612a15dcbfa32192a17e97267a6eb1)
(b 190
(b 98
(k 0x7332d273bd21073a093f1924e989496e8eafd13d8b91ab98d21253e2cac74ad7394c248a839ab4852f53794a42083b2cf6127ea622374f214ef0e4134b7a7a569392692e7)
(k 0x4ac0895a429034f4dd1910942964849965796e48a4ecd))
(k 0x15acd2c4dd4a450b9c8496e909ce4096317073c6e7a171a4a86620fea12c6530b)))))
(b 174
(b 106
(k 0x11b84ced0b2e52d4c4f50b92861329095c65092332929f2d49d5e9883266294a5b5b2771946d42fd)
(k 0x31e6e849849d83ecec30d4a648fb4d849ea4c52d5256513f4d2ae97cedfa0c7c39f52f49c4ecfa97c251994a847a894b75fa61ab296841912399934d14f23d5e50ca612bd))
(b 178
(b 114
(k 0x39cbcdd3fa4f292dd2113d41aca488e615939cf54f12d9eca65ee74642837f4d8b1548b25045550d1ba7894caca153c9dacaa4a5b3d4665f09)
(k 0x109234ad29431ce6992442527373a124895e8ccbc65962a9))
(b 186
(b 118
(k 0x4b485a529da9296b9d414844a52d85b1caf122a4aca8ca5296bf457a26918b2cbd29508fa9d90b09)
(k 0x3ea652f1223ec244493248bf411424a24917ea4294a5e4c822a2612af1294be16679527e9120e6e722612c7))
(k 0x693f5311fa8ca6248a16cb33ca7044abc9131ca71233b8da470901038794d3c914b616e7))))))
(b 137
(b 163
(k 0x13187ac4359425397a4e90b2704a5530f5c93297a4e50887a1d2b5e84ad429ba5e93c3c5261e7da5ea8c354148d134858add10fab90e8c99a428a111b24af4b15c94a21f194a5593154120d5f03)
(b 123
(k 0x97ae44896e42cc4af26227669152af5b9de53c64374b1489ee7d83ccbeb908f66abd035bd04206a95c99b29)
(k 0x852e5030d63184eaf12f77a4e6288d9f53b49e07651227d97a5ca1e315033bc9d2f4a3508cd3ed27284b12a417d525099a58913031121f6f702d0647b155f4d)))
(b 141
(b 162
(b 163
(k 0x12b4352946c22d626596e5e98aaf149978ad54e6214f58c3cc594843ca4a929425303224927d2465668ae4436a2b2a9207da6abeacaa7314f89f2e4a92448334652a1)
(b 171
(b 187
(k 0x63ac4910c797a842bd0648aa4508852e5613e8e627a83214a131c8f57922151c5cad434bd275fdf2c5)
(k 0x52473a82a6d445055248891d0d254ad8a50d940faa943cce6597a41873cad414bd8a569233d22e9797298a929f))
(k 0x16f153e4c707d589f221c812f44bd0e398fa3fb1421e7b1fcfaa963ca4164bd63952628b0b3d315246292268ca5720839ed648bd252b4c4256c53eac668ca542e7)))
(b 187
(b 118
(k 0x2bce931c31d7a55d42a93e4b92129ea9207b84aa5424aa6e106a91cc7f21ca763a7607d36a85572f5730f3bc0fac7244af4354950d528a90b27)
(k 0x122b906d749524fa5e7e8a131c6783e9b4917ea168498eb958c3c2e2c9509627c98e2f4ad2849f214d15c83fb1d2b28457a7cf90615785763a0d5303))
(b 177
(k 0x91081d654267b9cf9)
(k 0x7eaf4a145ccf22c236f3a69ce2450345c46d230f84cf449d314869aa09ce8b9725199e7e85cd055949429b0f9ea56a0c26070b11ba499e909ce0a92f657032444c616b8c3e12e9))))
(b 122
(k 0x4248b4bd293f43161273a2ea145448d2f5b98a95a168a9ce94be43f4aa84a52c70ef7d8ba4ee5e6293e948f353dfa12999a24a93cd1b53c2573da0c5d0b04db789ec5c9f58d7144cbe12af)
(b 162
(b 171
(k 0x314c70b754922252a12a58b4b2ecc910f58819ea296adc9132d29548b72c4cb2844ad428c8cac53253eaf)
(k 0x1434b0f954a0658a2c9f163819425893e62abc4a53ec725a6595e12f5babd414a53131e06fd152628ce908a18b8832862ae7))
(k 0xc7535594b5622126293aa92548b286528ca2a61c3c948fd509328a9161ce45a2aa161a3225ab1284c315e1f58a7cca5174651554c0cf3)))))))⟩⟩⟩,
⟨⟨⟨(b 163
(b 98
(b 75
(b 132
(k 0x25513364dd023b745f45aacb1162f111387aae308f6e5)
(k 0x8990b47394fb1750f2cc338ba7db4c11d16611b2729ea83c24199b26e89e4a8ba1ca553750b174ee41495394fb174c357047459e226a573b93eb1))
(b 185
(k 0x242df2bd1cb930cb107a95db230a2661c0cab0e757c8b819ae6797222d56fb)
(b 65
(k 0x5d5be8ca2ccf2bc0cc3009c64ae6186649b94b91136b8c261a0aab)
(b 195
(k 0x1ca3b8fec320483)
(k 0xd519cc32ac19d86789fc0fee56a8ce8ca2c932620ab3135e6a7a8ce770832b8839dc8b3c4cf4646731c93258c327c8b184ab24c5593e2b89e7f025b9d8626ad737cb32145b244612b9dc474d)))))
(b 134
(b 77
(b 203
(k 0x39dcb3924b351cc244ca2b8e64493a58902630e7489524e962328e287)
(b 167
(k 0x12d51cb918ca9)
(b 83
(k 0x13b4b42b8c6819034d1cd3529a54acaaaa6a87)
(b 227
(k 0x11f2b92631dd489a874d2053712796952aaa8a871cc2468e9baae7d91f24c9d3d64f25)
(k 0x2a62e4e9f624d2d2a4e28f81fa4d3b21d2227296a7c87535132073511f939ce9a952859f72524a84a829ad947791)))))
(k 0x8cc9c409227d93a4f841aadae8fa26690828195631831965065249f3890e850bb0dc731ca4193c6721eca22516244bb47d490e248a0cc64fa4c0c6f57d8b22f92a328fe1eafb35ce2b9))
(b 152
(k 0x24c25b4f22458ce2c3cee2e8f82ea44df5ac20a0537ab82e9be9141e8f2149c21d022e8929ba4e428b1aa49d49ce2a38b9a2c9d19e4ed5d3951c55efb2747d232f1572250a11f93a1522e5)
(b 179
(b 74
(k 0x7dcb4559e2a3a4c87043c4d52429226bae431a4ea393e5890f07)
(b 86
(b 85
(k 0xd37d8924b09313234a3023278c683a4e49a8e61204b1)
(k 0x2498c535ca0c68524e4e5ca6a78863a39849f495570e549a8e89a44810b95590a7882312d3e2143f19d260d39ba9242d35454950731becb1))
(k 0x2ca4c871262f91628e5f244e604123b4c912c49343a548504398cc220a4e1ca6918d134884d0fc6334c8d40a9cb586923485164f57d81a9cc6317c8728d021274f47cd34ed13489ae83)))
(b 188
(b 74
(k 0xceab0f17aa266b99e24b9140d0fb2b1c549f693cb43ed067aa8687d2453503548c208a8553df657e4f07)
(b 82
(k 0x55dfe819cae71cb2720d4333c2af4fa5ae68fa065957393869b966e35)
(b 90
(b 62
(k 0x3d6ae8bb9d4743d5157d434e457dcb270f6cf)
(k 0x2352729cc718417cf63f90e398962ea24bb0e52aa4e7744c93ada6197663b124a90610f2d5043f18d55474be49e729291c1cd064a893d35474d4ee35))
(b 66
(k 0x18da643a54c729c850aeafa8693a6a439dc1535111a86469ce2150f50c8d7d85d2145911d7341e4e89)
(k 0x4492493811bec8d255522a430d0a2e892fb0ab3950a24c9d12410a96392a46815d528d2cceeb1)))))
(b 62
(b 74
(k 0x125525f68751d033c431c972d0279850ea38aa4093a8195678c1cb9)
(b 106
(k 0x73134438c23391a45b1cd30e7819be1be47439e277)
(k 0x2e892892146f8a1bec21dbe42c9d4744a16611a418f43a5ae68f9a633d0a7fa04939beb58cf788e69295625b5734d2750d494c51f4e5134397291)))
(b 74
(k 0x17563bed4718cf10c3b5cee429233b1f6249626b90e63cb413139957128e889d1e722befb2c64b07)
(k 0x73b4ca91a4bb31c770873b839aac631dd2507793a1d126102aa3489194eeb11e25d834cb5274488f98c8b41892a5a9ca8a872c4f13b97291))))))))
(b 157
(b 179
(b 176
(k 0x6770896a121c43e42a9cec70a0a09d499af7554e1e7dcb4106e1b7a1e0a3954e70faea2ad3)
(b 162
(k 0x1ae572e4871cc176937a936a790667a07571ae498e68a99f2d2a6b8a421127324c837aa2ad3)
(k 0x12139c90820da6e123f4726dca58c253b0a9a1e7a50c0cd7050d4cc2698a9d5d1f50d354bca9a5ed34b5c25d4224c238943214ccd354e770f)))
(b 123
(b 98
(k 0xb13ec7da723999c9b0e24a9f67f21491)
(b 74
(k 0xfb26a84a0a90a56c71fce907f7da829ca0b2d2144e90a1a92274cec3d4a923a56749f707)
(k 0x21496891a453c897abec37e0e819f68144c4f4577288e965764a85c91c650837a8ca89b1d0e910448b2c74393621c9b1cd26b1)))
(b 171
(k 0x136e5136b893d73af65b12aab070cf6a674a5623ee72a49b204df10a6fa85ca8314ba6896b09a69d83fd854d839af21)
(b 131
(k 0x1c60eb6a1c9536d514bd41263133941eab1394e124656899410b8c3d7543906f55467a2c4e544d4335)
(k 0x1213d54f1cd4d3a4a15053102ecb29eb9c83b48225ce9e9649b20ee95850f4aca190a4c1cd62438c639c39cee69a1ca1419261ea931cd055d9ca1ff1f1d33b14353e2e8fa5ea3c1e4339)))))
(b 151
(b 166
(b 179
(k 0x103710f5272c4714d4589f683a4e20e729a9642250a3894258cac499422e8b7b955742a76e1)
(b 171
(k 0x49b3c9588333e7a93b949c9ca95b6507)
(k 0x4f5692d2b09c2b99420a9b3ec2874d49b20e7b154ac27a8d5759e96a8b05081284b1678c23ba267dc946ea9e95a26509a6729654b4a134d1f41c9f5367a4b48149cb1285b339)))
(b 162
(b 179
(k 0x5368243a0f6b29aab5942bae429b4170a9e85aa6af841974891cecae5083b89775965689a5a296d341d2d595c335)
(b 203
(k 0xe72b4f4a6c84d94b4d71458bc14438ae32c742c6593654f8babe42d4558ed725)
(k 0x872ac41e9a9eaf32120c4f4ca6ca5682850e2e9ad848326cd98a89ec1e42a349431d0e559ca9a8914b47141e7a5c848b1d2d20507959b22ad42cf)))
(b 168
(b 85
(k 0x12f0cfb0c74f55345369f2124e8ba5f3912774a5f491354ecb1ab9c28fa5e2d31d1cd4d938b49648333ca5a9f398bcf470a6b19)
(k 0x13d425154bcb1504f5283194844668290d349c9429e906a4a32165193851749cc73509c9662e89aaeb9117b0a325090225f454f54939a6a204712869aab))
(b 167
(k 0x277492925cc5d2b57d5342d2f59496a92b0a2e508bb3651328cbeab27d1d11767a329ca7618f174ec7709170cbe9287)
(k 0x20e7b65534b94ed1d2c4ab232a4a7a2335d4f51d31d4d7281237149cf50f0b4d42d721a49ea2e97651a5e84a9a2926144ca32863a2933d585795a52128d3919e9ca866aff)))))
(b 181
(b 91
(k 0x13d33e426527503285393a431a066c9ca4ec2475906848c6b8b129c9ae9086c9943b26d9e46942f5)
(b 85
(k 0x121046ba60b490c77aa929ca0c1d30790a8c1c5ea0f6b919c632145b9e8429c48924481958ff41d053d4b9214b2cf27a83a4289a1e2c4611c5fe858c60e307214912a4837ab54d9)
(k 0x38b54a33a4eb3ed051ea6788494c23354f529cbb28ec241a9212ad533d135264a82882d24519ca81c24be20f213fccf395350a323976899b250c0e727b)))
(b 193
(k 0x13d0a09cc6334c4728231c4df69d82243e4b226a128e07193fcc70508c6d92547341e328a97643946a49aa7faac7b1426c841b753d366924397641cfb40ca12ee32f5)
(b 199
(k 0x414a4a0e8498cb905891ca11cc718cc0cd5020dcb0941dea0e6dd3660a89a4a909aa8c842a24a110238942d949513374bb8186c94242a0ef50bf0529283c652d485f6ab)
(k 0x12d0a1205ca37db25d94693a0f034ed21524e908572c24ff1216787da6290c5e92bc8e984843c0e32f5))))))),
(b 90
(b 159
(b 148
(k 0x22e7fa7ee74d5193cc24d5184a3252ccc49a46a6a328b898a866b0f08fd1e2a15aa3a0cab8ba6a86851ecb097ea1f27)
(k 0x49d094751513595c3cfd079c5dfe8ca4e126cf4652b87a1c26b1d7fa4e8ca2a9187fcd5294ad2387cf422b3f47cd355dfe4ad35879c28ca4eb124e7ea2a86a3e4d61e70a56d9))
(b 163
(k 0x17fa5ace96c2d4705bd45a3c25bf1347cf3044d1d1f84a16063b55bf4742c61bcce7466273345c14759ba4ab254b1848d98590e8b851e6255c25ca37c5861298d1ce7504eb31e2727)
(b 164
(k 0x45e8ae74cc162d544e53154741631d4c53d94a2672a6b0f15986b8c4a50b48cf247d4743467cfcf3589574fd0f14b85aad313cc73a1e6fd1dcb09)
(b 161
(k 0x8bc9c596468aa6271875c4e52df47448d5645837e83473ad1d2de268bc6493872c5d2351d2b0a3c65416ac4e2a8eb9c879c6a0a4e63ae2988e552571566124cd27738eb456530b)
(k 0x44ceb49c8e9273151d9da26274b385c24df)))))
(b 100
(b 168
(b 106
(k 0x23aeb504f53f4459ea3b9d7350ad8599e878eb43c712b64e9a95749d4f4f4776fa2703)
(k 0x2069b355191c293bd4e3296699be9390b1fa8ed2d2b05bc25d3594d4c2951034d542939f2759c227aa1384ab8ca1313))
(b 144
(b 166
(k 0xc2d510fae9fb1355d2745c24ef9389a6ab8c29ba2e73873a7c8b137999e4612130f50b9481071285263b916569022aea143d0949d6ed908b7ea1e4b99e8e88b26cc775a6ab1)
(k 0xb162a4e8e96f0b43c506ceaec4c24e9bb949f2dc994d61618ea2d1c30df3272c49d45e2674bf42862687a6e8b858d1d574dd1772a6aff))
(b 174
(k 0x226a10cf94a6ab10ab85be4eb3a4394cf173589b30b848679e4d994a6a8985b9e51334e3303094cacf29392a5888c93b2934d2772898b952b52ce13666af5)
(b 186
(k 0x212e90e78aa12699c2e5254b1084a165675aaa309323b95a388aaa56853acb1185ca0ef09554936cc0c1b347849d64e9a713)
(k 0x1b3332c6068e9f27e8abbe503859d2709d68bacc212e54cd1744d193ad367c9fa4ed173fdced3)))))
(b 210
(b 106
(b 168
(k 0xb29b5ea84a6c8e8b7599d69fc64fd1fa8e892849d62acfd4c566cf292819fa759413f503171a2c24ab0b13a7e83abf5414c5596a9b22175d4c606df)
(b 144
(k 0x54c739fa849d671c2c95a1e8ebfd290b316a16408fd42cea3b875d750f51caa0eb8ec3cfb03)
(k 0x3fcab0338d153d4e549ceb1f21d67e955033fd1539d670b135174c5475ea499c63acb3679f26da4e8c8a9be503355513ace34a6170f)))
(b 148
(k 0xc555c9c3cab51738443dea24eab849be739fa9d2e4d308abe503425a610b81a6cdb4d61e759fa1fb2d4249d43dbea1)
(b 134
(b 108
(k 0x8ebcce720e849ce1371939d414c52949c0c4264e71a56206b749cdb2ae0efd)
(k 0x1050f142708465974b40cda5b82de6a9b10a819c31938cfd61893c74f384c1c1fb0339d2756841e76752552b43d42df))
(b 92
(k 0x10991d2d171ea93c3d3b14b93bcce10557c9fa8a9be43d093f53a93c2c45e327a89dbd63a2aa8ea74251051731479224eb0bfacd6e75a1e3a98467a16e1a58ab504e3474eb05bba617094c6b307)
(b 85
(k 0x1668ec0d0f4ac73bfc285ea659aa5b957070e73495694c2c06d40c1cdf56834b7ce11853a6983fe3adf3d50b5097222a71be4ff4a4e716e55a6273bf5674b)
(k 0x4edeb0739d0f3e52b142ff5041cf3b59a828e9ff034a440d6e6593a6a98ea8a82949cf0b))))))
(b 80
(b 106
(b 144
(k 0x11d42d273cceb0fda2c1c5261275c3c43e6a1ec8b4a5d703)
(b 168
(k 0x19f1d0e17a9d7351c275a5687c6459bcc1b5c2879d70b166af8e24ca1e6cad727)
(k 0x10b0953f2cd234ac6d3fc49e12729fe8aa32d31ea91a567598a8eab633d3536cd37f9f2212f94c5374a5513ae170f)))
(b 148
(k 0x12384b84d34dd473f53f103455093549d50b7c284e1948276ee2aa84b981c3c4249d62a1e6f9a727)
(b 134
(k 0x10aab254206e137e169d9ce42a84b912743c9f4991227685c1ce74fd2743dc2b3)
(k 0x85a1ef949c81a163fe1e75a0e24f07274798867c9ceb37a81a5360a33749d26b33149927cb91fe879ea91a766fa0e41d0f85a84f249d0f48cdf42c2771d5adc285c1d2b3d))))
(b 70
(b 220
(b 168
(k 0x3f48b9c27aa6a859c6989fa875043e62e859e67ea541f2b340e2e1eab740cc279ade249bed9)
(k 0x42d3f21d4b254217152de9681acd130e743a264db4c40c8a95a4aa13133668e42ce52566e2268ccb4f33f62edf))
(b 240
(b 168
(k 0x103b3a169da8429f199db841849544eb633cdb1c4df9d9fe9fa1717)
(b 174
(k 0x1f31933cdb4d4848e28bbfce10f940d424a96f0b)
(k 0x3fce142d37204710f5a59ca79cfc7fa066ca2e424eb4cd0385acc45dce8ca26d30a3bf4eb5bd1f4fe260aa59a8587819d2409e67fa1613a50cf4d93f4959b8e53f50b3fd3f44e2edf)))
(b 144
(k 0x89ab5372cc9d2043fdce7ec5c226e542df29ba1e8ba0e1ca9b9e46142e06a1)
(k 0x72a7ee140d3745cff254366068fa467f9e68ba7eb310373b4c33ce51c5ea899b6859b2749f27fc3c9da969f9036d8e29e89ebd4d945e6a89903385e62b30338cd50616ccc61707))))
(b 60
(b 220
(b 168
(b 106
(k 0xb3acaa09be62c8d2b49c70a4f3513181a56283455be9ea5a4f0b)
(k 0x1312dd42fd246858e216f193d5023858a285fa870e1af8f58ba26959fa42e4e9510356a2e408c26590345d0b31577254815bc7a9fb275b898c0dc2d9))
(b 186
(k 0x9d42cc510ae50c542b643f5be72a16951ca85a5669a6ab1)
(k 0x40c385f28fa6691a2e81acd632151318a5993a4092a44cf93fd1709330c0d4226f0b44d474ad62df0e581a128ca267f9fa9a88bb94b13fc81274c5255bed3)))
(b 168
(k 0x10319e6f9fa1fb2b8192a52e6a40d4f85a842cd9e79a064261689b84262cfada1717)
(b 174
(k 0x10347440e62df36d35091a859e81a567291f38cb99aa2e69bd4162f984a630b)
(k 0x28421e060f2ff07cadd62509c30ba5acc852067fa6a72b4d1744c3c9664e9024a872c7cfd1ca89c0d17508ff25a9ba8f033cd62df))))
(b 168
(k 0x24e333d2850b314fd0a17ec4c7ea06bb93e95859a664e2cdc262b64385ea50a2e7e87acf64e74a541d606bba4e859c2b1)
(k 0x2126ca249544c45d6e95a2a58870d2e16b30e784a3293a2e899fad31fa2071744d27569a66283ac4d1712672c0c812550b5089fbfd3742d273cd62df))))))))⟩,
⟨(b 163
(b 162
(b 179
(k 0x87a9eaf214932e43165ee717a62c9ca799a62a5ea1a831f057c7cbb5890a5399edb112498916291a6592a5696e6799208b44ac52f13730b157215f5949d412b293824abd634d53e3ed5)
(k 0x6a892389034f49c1af4f58abe6da24a90dd5451a22d528e895ac5b70d137679b70f))
(b 174
(k 0x13b35522f3184a93652701f5aab949d632930cbd08fb144193893add7a6c854aa31f13b57a4e49e5b1933d62d7094b552762932579b25488ee04cf11d43a6e8cae494a32a8abd62db)
(b 180
(b 134
(k 0x7caa55747c614dc22d7661a769102cd1c93548552e5aeb1126749f24f95261972bd)
(b 158
(k 0x2c41274cc75aa6da82e94952d30c5363290a5a9b845b7682619b71f514276b94896215f48a4e97b559a5497b51)
(k 0x1a5226b912d5024632469af3b53daa6dc7ca909135d3244a9e5494d4a63ea2a4a96c9cbd)))
(k 0x276cd47cb14b51d2f642d70abd1e266499a9bbd49da266a9baa29f274a4a96a3a61c9cdb))))
(b 179
(b 162
(b 182
(b 146
(k 0x8ae749f5447307a9a56e62952648f167dd419ccf2dd34d1091249125494aaf0a8ab3755356e26f27454f55758a85)
(b 131
(k 0x21c912bc9529a43a244755e9b8429195a879924daa649ac41df4da88ef3249baea8a2145793a2ac5)
(k 0x14d33c1a69a0898e9844b1f4a52c48d1255e39adc5b8ef26f272bd8aa78a9a469bc74c524d62d7)))
(b 189
(k 0x11d57952c091a5190a78adc24e853099ae721e5e99a5bd1d4bc852e4a543d1223a9ba4e89534a75150f32cb13bd8ad7)
(b 112
(k 0x4dcb13bc504fa3493743c695890208725d04d74757344a5e4ad4b224871222acdd8ad52f4a9)
(b 203
(k 0xbd0876a92b4ddce2a9b6c553ca912f3857a6d8b754a1e6a93748d291232fa4ad743ca362a4c58893d3414f02a8c754f5b9ea788892a4c570a5206b1bd12cd325aaaf)
(k 0x89a2b6d2f8e99646adcef0a93e8ea4692a9798ae1090cbcba24a068790a5b91a67992d5)))))
(b 174
(b 112
(k 0xc52f4912c4092b12456e5e9171d4a4579ae628a698513605294894ad5)
(k 0xcf35c2458a348c54756254c7cbd05865adb3a51f2a63aac8cf244a99497a3d4c52dd2d2f5e293058aa4c52f5b2364c511d3693e4a9e25498a49ac45365aa8ab26caf42a31d6da456e11d6bac5aaaf))
(b 180
(b 166
(k 0xa92e571067b54a98f97210ab76dd34bd0cd57867aa456b363e5ed042bdaa709625497b29)
(k 0x898acbc4ee9aa2a5293c7ccb3e4bd151454b16aa267c996f339c505627aa2a899f2948d73e51f2e5ced90bd97a82b999aa49f29494151d3b15178a832f8a8b5d054d27ca954e3ee1))
(b 156
(k 0x12d44d170f96ab34b113b545e294b8425b155e9c29bb642774150d37515274b59a6c97b030b1a09268ea5a938af4b55149d1566a5e4549135d2d49d8b1f)
(b 186
(k 0x1254a58a818a34a5f21616297ae796aa2a495e8f82a5c2a896c2a56e79a3e62a468315)
(k 0x4b4f34351f33517103b1a964ed136bbd40f997b85032c54764b0e969b225ee724caf44cb93254b5ea3e2c6246765ca272f1cf1f2c5af15))))))
(b 151
(b 177
(b 91
(b 215
(k 0x48b5448d2faa8c52a65627e9931513948b4c75899ed5c2f4be6abe5251f6a5a7e81a2e0c4a25af4393a7b2d)
(k 0x18a9da7a969725e9f23997c2766bb4a7e969069e897d153d3a6f287091629f65884eed2d75e9529b0bceb58ac4ae26797b25))
(b 161
(k 0xb933c43af559039b3481679465295241af262a3a4388da04c915166a3661cbd3f31652e100d29128d9ac92fa36d5)
(b 112
(k 0x21db2b0c74d540c81a94cd2f42f9f6c5)
(k 0x1cd0321d3f4945e9e26192ae151c9ea4a39ab6b099ea1ad28984bdb343948678e6bd2dcc33eca924e39936c542cb42a59e398216b24195261a5ac54d83ed0b594fd272c64b1f))))
(b 181
(k 0x13790b5ce10e1ab9b29bc6cef11b4997296af48fbfcf91216ba365eac2a4c5ccd14b5ca7a6697a63a5ab08c0c9573584bda49a2fb)
(b 183
(k 0x872945e89eaf53b47cb730d261378fa769fb5d273458a7cc4c814bcff)
(k 0x89b5c2271229b1b819f26caa69798a25abd5444ed1f709b31b374f949e267fca48fa5a2a71f93a966488fb14cd778a2d655125a9799a8f9722ec5d23295f647cd524d3d05150e9381a3f295263725))))
(b 159
(b 187
(k 0x3bce132d031fcdd11f6b91a546063fa7e40cdd7dd0c659ae53d0f6e865b64bd45e265451f8188dc0d5747d25525c2a902a5630f6c98e818fb2a4bd524c9214d170972cf113709d327)
(b 123
(k 0x23afb2e4e93352123a6ca3ea4a82f1149498193598fb84ef49d2544ca724e824ec2a56235abc938e97315)
(b 91
(k 0x49426e2a92d049ea86f111754c74455c293d2447e829ea4e49cd74762b59)
(k 0x2dd5e11a319363fb863f41534c70fba897a7499a789b31d1f68699a6ba4e90870ced1d152af8a987592e449ccb54aa2485e2a0823e8da0b862b49))))
(b 183
(b 131
(k 0x24ce147c991925885054d25a5eb93249348902f322a27b1f4dd0f6b9c2408e23f9d25cb1424561545258ab343351267a4e0e98ad65278f89b62a1efb)
(k 0x2f527544f30bd87a7ad727cc33c4cd3ec5eb8449d524c8593cd62408f35e82c5530f44c852f4f96c99a7d8f1017d9b2f7c9264291d24d53153edc2cf))
(b 187
(b 123
(b 177
(k 0x8f49af409187a4cb254a06b13e422e9940daa54b34058522697ccbd9a9f9f64a9028195242b84152f926d62d9)
(k 0xd981c752d49c5497a9fa9e93a3e669b31b05464ac745d1f4b63afb09354961151a78a96c8931f6c31d31cd15897b0f))
(k 0x16196b75f7430a9475f66ba1e5e9c3510af549ae709f32729e8b9de8aa060c57da6ce1334b93e6a20b962a44cd45d1f40cef46db6097abe2acd32c2462a8f9f2c53864ed5))
(b 177
(k 0x136fb4299236b14cf2dccd1f6b93e41e28524d36b0a929296e668f37c879cbd255ca4447df6449c24c844becf30db3599e911b47106b4bdb73d669f2af)
(k 0x1166d95e8ba4efb44cd73c4122f38d9c26285c9234326cc72bc8f95edb7dc34f9)))))))),
(b 91
(b 159
(b 148
(k 0x2aca7284a9584d30e755942b9464b1282aa9e28aac28688ad0e92949774755f49e56272e73ce7a1e32b8caec0ef3d3cd27a4a86b085db653d4d9274ee32b7)
(b 134
(k 0x49d875713d73a3a93aed2b12173a1e79a4e13d5dac616b7)
(b 197
(k 0x55d43335772930b3845cbcd192ee8596ea49726d9e68cac4739c2a1aee87a768e93653de6858dd4ee32bb)
(b 141
(k 0x3351b4339cdb2850d42cb712931976a099a5b9b74f0dba3a532b1725d96f19)
(k 0x36cbb39d1942d274ed410b93581bd8eff3cd2758a322726b34d27465769dd2ca12ee14d95bfdce79a169d85d6250d5d555474a6bcc175965bc2e9f21)))))
(b 163
(b 179
(k 0x11330c3c562bb374cd2cc186551c576b7)
(b 137
(k 0x6aae5134c51d555392ccc3)
(b 67
(k 0xcd2dcb9066c765ea19136f9ba1628d3964e85964329625599a5c9ac5c95e939ba589f48996ed9)
(k 0x2c26caecc71c4a92e46c94e3e942c324e6f9475ccdf359275ccdf3e942899b2156c72ecc395e9424ee5a19b217357504cd2dde616255b1caf6f94f2de162b))))
(b 158
(b 134
(k 0x1c661c9cb30775885dced3a57adccb)
(b 197
(k 0x55ccb2cd3b44cb10991dc716a956b9384275c273aaebb0e52755e59976cd0b31a9123995eb7)
(b 179
(k 0xc32e4bb2965da2672a76b7)
(b 80
(k 0x39d1d384b10d55c93a6598666cbc66976e5)
(b 71
(k 0xb2ce54d505494ecbb165b1a9293a3a8aa772f12dada9a5da72aa96289a16a58e352d9950513b29392cab4ae2aa9732f5262b4f0e1cb9aa84a3a4b51dad8e33951352eca30cbb31d494762b61)
(k 0xcda5a8cb74851d19ae544c2cd6e73a2671aec4bd722ea9605532a5e90b1d62449668982ab1c71174e736d774f))))))
(b 153
k0
(b 172
k0
(b 186
k0
(b 164
(b 151
(k 0x156a92c455b74519635d4e490aaec3274d308d95aecaea562a9779e93ab0adc4fe4245a72339ba484dd44d3d286bab9)
(k 0x162c72a4d3284cd2dd1d44c2856e2e88ea34b758a26df2e4535396ea3a84a26db))
(k 0x476866fa570f2569fa1a5dabb1346455986a199a5da32e5))))))))
(b 163
(b 111
(b 106
(k 0x1b4470475d9ec57085aecf6639468c97c49e1689a76729728c88b31d1a6b1cc258f63995e8f0552a4a221c5604c7327c7b1ac8e0aa510952b3183fc5631d3d1a77)
(b 97
(k 0xa7d75392aa57a628ea6aaecbd1928ca1a5698a32e5364b9a1695a3e79a865de32519b23cca9545434669f4b173799ca95a326cc9c5deb698a56a1a4e4c53b8ca9edd06554a4e9591e6c94313)
(k 0x11e4abcd1928ca9119119e2478d6828c608b238d70b3c484a351314e638f849d468ca0b5144c9d8e68b13b44cd693aba632f85da2c7318d86ab)))
(b 119
(k 0x2acd3019553132553e5590e7ab54bb28c3d556a707d9894e8e845a34f349d8547c4e6837335831d050ba7846bfe56b1)
(b 103
(k 0x15597b5415f31589275384ad1aa89b71f6eaecb30d6849555455d2351311e8fd2c35b5daa7a88991a3ea871f6eae48493ac3)
(b 99
(k 0x264bb2a5132251d29c872c48c9a6b9)
(k 0x6b58aec8f27ca730c61c2b47c8f4647b0a8b763e46a262a4f36b9326b5c84852f169ac990478450e958be158fa4f8de28687544aaa1290a7c6f35ae4b35794e08f4cb94731ed86d5)))))
(b 159
(b 103
(k 0xdd39ccb424b930c73a7653a9e659ba93871aed092dd19364cb70a047199693a7606b8aa7af3849866e937411576ea7673986aaa4e31cc38485267b094656f0b)
(b 121
(k 0x1ad2b4650b23ca79416aa4e84a568ed2ce30af71a32639725996edd0f384b642bcd6b09ab21)
(k 0x1aac72a4b330ce529c23a37abdaa738465ca5d21d6eb9071a6c7b21c571cca7475766a87312c8742c26dba39a2a359bc272dd37a3a6363a821dc73354f14250b4648ca1c2f9023ba168c98d6eb1)))
(b 158
(b 111
(b 82
(k 0x3862acd22d3906b63ac53b035a365e8c90a52dca55977273641adca1a92a5d8c6519b29d)
(b 172
(k 0x2773d57d8752c849474f1571936453c6a479b239a32b1)
(b 181
(k 0x11555c1b29fa4c9ca79726ca4f39)
(b 190
(b 55
(k 0xee8d21caf31ca31cccb0aab14ec2aa129c9ca51a32b902353e6b1a88d2a8d2135ca9d)
(k 0x1accb1cc631ecab144e11274f98e39a7e70a3428eba57a72b91154f9623690a5c8aeac527384aa0d4954ece528d3a39))
(k 0x4fc64708e68cac48d2e521066aacb93588ca7d625d92ccb)))))
(b 131
(b 181
(k 0xcd48ce518c5d234b32c458a42c729e1ca7daba2a5891eb9)
(k 0x4fa54b944cb11625ca72619ca5d0cb4a8ba1ad729c98e8992758ce14e4b9589cb41027c5a31b345d57986469460aacd27556539ca574384b2c72753958866d3c2acb36344c9dce4b135d732f))
(b 119
(k 0x212b112f5388e103091cc6358a274f097b2d4673a3a39a26282b1386720654f8deb11a4b91c2ab336126b)
(k 0x1652bd2f2cd5709146cb1ccb1464bb474b90989bcab4ec575da126185daad4e8e845ac5272bd3d162ab16557a4e9a9d68e9ad96e3))))
(b 164
(b 190
(b 112
(k 0x6e96e6aa128d27298a12a953c2a29ca7cb76a956db)
(b 106
(k 0x4b164d71544e46d1c9526f96e2c8aa1553caec8c5fd8ea7a3e5daae4491e2c8595b9743e8cbb7d1f53c1031fcbcad8e5d8165ba7731d6e8d)
(k 0xa72258ea93346e8aa4e90944d7746adc30d422756e6a99a6eaac11ab74e94254a462e86393aa31cdcecb)))
(b 181
(k 0x16f090b79a8bea7972a357c53e96899ba90b5451e1f39)
(b 82
(k 0x5dd1aa7d2c5d13f9895fa7873ca5092deeeb1)
(k 0x226a91ba73a26b92ec32d46459c64d97651d2b1ad3963ac41b6b96e9ce6193a5da26424e71cce33551348d626684258eb11ace3274d52ec6fc4c3557255a126597671b76ee6f))))
(b 157
(k 0x959caab2f9868f9b7094c51d0cb549625d936e34e519113639868c9769cb9c47e42c2ac2aaa62a7a568aa725daba43e32b715d4651d87895c36264386b1bc8723cb730c8d264cd2c5cad5)
(k 0x232cb2e4bb13a70a4e89adc4fd6250a565da325999646493d251f4ad3945d132ed6e5cb9d1d)))))))⟩⟩,
⟨⟨(b 168
(b 98
(b 172
(k 0x2def91fac50c3738aa7eab4e916e88bac4b6ce9da1a74c143a60a7ea230f)
(b 151
(k 0x2469506d229123caae399fa7489ca0a8ed84fd514733a4eaff03cab55f585573a91761d13429d22227955dff3b)
(k 0x2967f9d4514ab7f9aa2aa6a71a1242a6c2dcda7589e91a1e3ad0543d2a20b3b3f43113d313a50f3ab3c9fa768e8aa6aa62247092dd2adb)))
(b 106
(b 80
(k 0x18d85be75154215aca51c50547ceb2550b48d0f)
(k 0xa79d419154bb42c40ab47128a95294154755683ac2c291cd1f3cc714a9fe52be41e45542c8a3894f2ed673ccad1c4ea144491c4554a9ac154a53891d534733ace33a8f28f))
(b 82
(b 99
(k 0x5553ce90a54492af924c851fe3a9acad13e75a0a7d)
(b 71
(k 0x214eb3b3fc4256f6b42c13d6b45c323e9d6698d41d462498d24292c15614dfe2e55de61f33b3fc34aaecf3f)
(k 0x26cad08e9f8852b46a74996871c4891f44fe16249a67fa5a7594abb093b388e0beb71cd053adf2215d2698fa95)))
(b 74
(k 0x2d63ea54511557b12b0b44c4fd975ae76bd946858aa899d43a976829d23c956a505ba151334976858b7144694a946032259869f9566b2ecc38d2951f27e9d2a33a87527c252ed4b17)
(k 0x42e9e690a37399ea1a244a9128b9fe6994479)))))
(b 174
(b 161
(b 172
(k 0xfdaa838c5cfd53546ab4fc10f1756e0a71d64509ab11105565423c962a6a22cb)
(k 0x27711425050e34c4ab3f4eaa994a889c4898508e2e929513256b6a5aa6051a7f17ad9c677193fc2ceff5892a938529d9274ece2df))
(b 164
(b 98
(k 0x2da7515f54ce53691627931425114d48a9b4ec84b6c21d9688888cfccb5ce1271c2c89a6232e1255916489c6cf)
(k 0xb0abc8938c34c5ce95cc59011e12e51d6ce5295742ca52bce32ca4438d1e0189db8d319b857dcce32cac4989371d43f9d96265d3d32dc611f350eadf699d2226bb1647d2aa899ace9094d271))
(b 163
(k 0x4ecc6aae6989671a260e26792d279dd850b052d45a649a62a4a22aba17190ea188729650b4883e9473758dcc9da3299a962a89667a269a93142616a1)
(b 157
(b 98
(k 0x4b33eb64da1a9a9b67508ccfe769a8a89ecb722c6b24d9e950b72ac9b575738ca72a4a52889b6e5)
(k 0x4ed19154df1cb172945913b44aae74a32911199993f9da96728a1a333b3962e6988cb94349ca4aa333b9b9d2710e39da269aa329fac4579c6529118c9a6e1))
(k 0x15952c509d295444a51424aa22ac94b3b050b2dd294aae34a7696a6a889c70b)))))
(b 144
(b 164
(k 0x1717ca3afd069858d68ea2658b9c8ea6eb0c44e3252518ab54efe72aae122ad28d371c44458a55996b1b8879d64cb8ec24163574de3ac3a3eb3848dcd37888fd20c9b4462f39)
(b 161
(b 186
(k 0x196889caada336154cfd0d39456bb1ab6aaa729fc4d153a494aaa74c2d1d)
(k 0x85adcad47ce91c42531f729d22128ab9442539729563a92b133a496a2b0bb3a4430f4b3a89f9d49589aae918c53ad113f57f2de16b1))
(b 163
(k 0x475093a4b99a642840bc67671a2317294e51a69ca229dc4c4258a444e375aab0b)
(k 0x1564194b4aae7171464aab689848a8c79204b19d834add3955c7954cc57283490b5b0756ad2d1324e5ba12e52c44dce21f5222290258cee22f33a50b))))
(b 186
(b 158
(k 0xa5c252325452e128688a27f613ad5b3b455130e218aae1d412363b0aa6ad3154b84b94424593acad1f428caac5288ea1c8849d53b3ad53388918329f8966b3a50285)
(k 0x8571c4ce9042d850b758389d73b74c148aa2e5690a918395224a98cb139ca5898416125b925552b491b845ae0a7ea22eb858ab14ab5a4b1352d113842ae0a759fa88c2c445d6569c29cb94e2f9))
(b 171
(b 198
(b 158
(k 0x899c54b55c9d9fe8592a810ff3a8490e44d15a7f9a49372a9685a44445fea5a16b1)
(k 0x1e21e305215393ace2729c291c4c9682ae0a91d9d312b55b7cc2d4b5cc0d28f206ceab9360faab26d622ac9159c6938859d8b0b33cdb2cea89b73910b55996abae691aa29dc1542ff))
(k 0x1ceff42cf938517464142e742dfe709028bdcc21650a45173847172a3242d1739cfd3fcd6ab38c03953b359a4e29189aae297571e43c9c40e2753fec29151bcc1fea373a328bb4cb1))
(b 153
(k 0x1caaf90a9fa0a56962799c29bc4d2352ce943428288d9df214550c15114a67f0b)
(k 0x5661a9b0a1aa9c2555f24d9a665a228eccc9d9a6899e234d3f13f1c5ca3962e40a96e7038a467e8895aa5a2eabc2ce37ca1a091b9533b3a44812c5174dc8552de715))))))),
(b 146
(b 187
(b 165
(b 100
(k 0x1271026b829a048920caa61aa4242c393a141663693a1e449ae205528b01f4844a768c6519069d2067da12ae9a279)
(b 172
(b 80
(k 0x1e4ca4eac422c5349cae7394684a5a08e8b525273f94ea9)
(k 0x5e9fc8b0909fd5d4c48e0febd608cb04f618aa7f50a6ca3274a595a77a4e6b93a95942539821494869f1b4b57a8701a5165710681a864c8d2319fd2d5e946d1))
(k 0xa74589a4499656c6d274240a92b912b7974a72c6364ea13530c956815d06a4c6d215e982518f24ecbc2a5da7b9f6818a11093d9924da0676aa4a78d8f281212c5)))
(b 155
(k 0x25ebd486a299a4ec0c2c16d54516a9818a7adf6d24ce74bd038599693c6c30d2d49ab23fb02294f1a8a4e2db27149b6b0b516341f5573fe0559859970f)
(k 0x1362ac6c9d2f40dac168a224dc3d130c164a36ef21c50c8764830b092a9ae45a964a484bd46da2fb24a87850d7ac929612142bd2756d39d0b4d4d15be37031135497a819de939f6f7)))
(b 171
(b 180
(k 0x258276173d76819aa265578a69f4a14dbc5033ad494056504baf5da93a024d88f9bd4914f32c2d5e1bd4d12b4bea29ea9b21295173adaf11052cf5da64a221ae80d94a54bd75494f35be928e936e7)
(k 0xa6c978c452522301534eb0693c61673bb452857a5c79a2e97a92ed24de2809d7612022a47d304f312d34b9d272f4c976a4ac326c24aaf4b8ed2f4c973a9a266af64c851e44d99abd4fe2303))
(b 155
(b 175
(k 0x51c2c93879de75a4e9d13a66c0c2a56e5ea6616f51486169aa4f1b)
(k 0x2751b494e73dd273bceb4d50305b8d99692816e36e75c50f4969275a5aa689bc2c5e9526694a152b785c6e6b011018da26799432744f5e2aa97b1b52581859ef21))
(b 175
(k 0xe70f93b1b3c4eb3bc570da206a542cf38d9de930f34ce364e843e0277a74a91e527859aea3)
(k 0x1a30b14985821751418b697d24c38da2681c04f110f46caf789466488dcd51d205f6758f13edee18ccb28e0321)))))
(b 132
(b 162
(b 86
(k 0x31b9d315ec6d09143405fa78a6a0aea1949ef0d)
(k 0x692f4790697e8928ea12a10cb335fa948feac9265398a315298e97a12f86c04c984846c92bd29430e9e92a8479315ce4d0b79790253a528f852c358a49c9c25ea1326527b98a579a2ef))
(b 158
(k 0xd2b72a4c32748107eaf50e9b93a84a1a0a3271c4cd2f55e61884af4a9335926b081224994e4b9739de4eb44474fd5b94e65a627388dc9d0153612e9)
(b 122
(k 0x23677c9d1715e2a5da6494a53c34e902a64ecb4c51d24e36fd39c42dce98a2e9d912539de2a52f3148121a7f3ac2a5971b30e4f0107d294a93265e579d215257c052f325113aced939df09)
(k 0x1a602e729cb72a5093c4930a7a1ab73294e749267784dbbcd161c3c07f80a84af86a227b97a74a3e25eaf3bc21e16528fa84bb44a49d239422527f424fb013de4ec5))))
(b 166
(b 187
(k 0x274d3204c12244e586578f23fa8480ae657a229ca8e8dac42c61e46c8b495815bd011e54729e58a8f395294217386a2c28503396487f11cc1285361623891c8bb05472855ea9)
(b 163
(k 0x929a54aa3a848144426f4d56d594d55553ca93e92d494af49d1b50c2c50e0228e8b49d43142af92a5efb)
(k 0xa942d0124e8f9469988fa84812c4a99ca7b113ec1531b4d91f2a4fb51d4a1e59247ca13ed5f09)))
(b 187
(b 162
(k 0xb13041e61273c04c93bc870c132962af49cd1)
(k 0x591546985a751b07d4e8f2a526cc907d4e8ed93a8e68942c530d2f47c810c92b64e8091f4355ecd097c351b45c87345e226e8ba94b113aaf335270a161b45fe21f0d46d257e84e95ea94de02d3))
(b 117
(k 0x8896e778facd26cd12944452673a724e6027793679846e66a112799b2469405fad3)
(b 173
(k 0xf10d37899a79c44fb4048f92f7da362370f4bcfb45de280c245096279832d5f33668649823ea032524a978caaf7dbf43e87a13b87ac51778a5e9992f45cef3cd9aed)
(k 0xed1f50134cc9294d130425efd578fd3cd09315da6881a5374950187ac4d12052f45ca985a3e9d0a7c2d094f4f35890250884a951f699ce9390b49d214743e95e64a4f094e46495e93bf59b1b)))))))⟩,
⟨(b 132
(b 174
(b 106
(k 0x86d45364b3f4cf2e50b524a34a40df514d98a3f9fa8590e51a84a5050a74895b9466a857652b29bd215c536af)
(b 98
(k 0x84d355f4ed7146c426168d98f653f4a3069249ea2b8f66ad444d91e419aa639263dbc425e9b364a35695e3d9732901fcd3015b89d9a4ad29536379465c91ac3)
(k 0x899a6ae710714e9524ec615cb6427693a74a51a56e126711ed52146a55c8948f6890f69d57b1424d525b91e518d557986e1)))
(b 158
(k 0x21a779da742268d9a58ea92441fad98d89b8684ed227ec6d2680a2646d8e85ab45495a0ad67a3c8324d229bae489a328593b5c47b54d5f44cf13dc4899afd42e361fa99dc50b18a48ced273de1aaf)
(b 134
(b 172
(k 0x1228d0815b93651a52869eaa130c3d8e646a4286abc1432f268c2a3962b9)
(k 0x2b68e50a1b2b4652748c12f9eadd295097157a4e8680e7c3cbd42b724cb12bd3f49c25f6756965589466195e5ca8293cee127b9670a15b92628cb79d987470a19dc9dfb1b))
(b 146
(k 0x2a4b7294b1061a8626142b72a56530d29294b12be37013c425f3b2be370d030d4aa124c91978286529b2347f21c8f1dc9357d52579630b)
(k 0xa1434578a35091e49922529ce58c2d19424f74ec2bcb722444aa6362b4a92be16143494650d405091523e9225286aaa4c350c2e4ecd)))))
(b 112
(b 134
(k 0x45d4b0834060686a42d33dceb3d45795273854ca546589ea1033d2a4612c50b5b9431b15e5498607dab9c45145ca151854a2f331850b5b9630f)
(k 0xa940ca145ccd07d819e657bbd4b0a93ac83819e67ba6e58c6c252a324cf23f9867a9e628cf34899e22e6928c9327a948c28ba1c94a44b15495f0f))
(b 117
(b 98
(b 134
(k 0x28c1fcd254a16b71099ea6291a5292a428ba4e54a169b)
(k 0x33446e52849de93c0c91484fd44d1713654c3ce70f526e261531b81a4e7798273840c6cb745c6b4cca31bc838089b1e4ef8581a602b7485293d4266793494a85a6e1ee1))
(b 126
(k 0x909277aaa47d2741a48170887aa54737d4a9b1213e936a339c830205b249a6cfd4a887a2e69365521c27d49d1726d4ab7)
(k 0x204275e6709beb749ce73548d33462820536e13354937c42536a4b655a2dd52852949393a60a166a9c23154a6f99a21e5b2dc6b12940d3d45cd26f9ef573655293)))
(b 122
(b 105
(k 0x1270d14649a171b1cd2716e85a128c8b724e1a48b7ca11032a4fa859be508d6d5)
(k 0x1be22edf2853d3d5268c906ad2c41aca156856b7c851e4ef63926a334c24d018d9ee8ba1624eb143491093bf6a2a324ca96fa067a942b7))
(b 157
(b 174
(k 0x2a42755a58a6ca533c7b09d4358a84a42499c2c734c1ed8e49854ce5a621a6d2a4d31cca570adc3598e4d84dac42ddbe9539a42242771ec91254b72853aaf)
(k 0x57bcc2dca92bcb1799fe242b74dc4e5a70d4a4d98ba16df354e122e419e64891e499aa152d344d0b2c42a49386abcc733dc31b))
(b 102
(b 187
(b 119
(k 0x13c7b2b4df4d8fe57c3c1e602499ea0f30144d0343c29481239423fbd536e1)
(k 0x6296c7b50a8caf21e0a59bdea40d95c249d8a3155e314d9385a69b10393a366c83db549b2449d879be6995e05f3658250c3d2740dea93))
(k 0x2056ee121d5707d708ee7b45c8d8f67aa4cb10917a9368696e4e9262c5aa8184dd04f6af0eb939be5b94649942579e68b9414d5452050140dc2c7))
(k 0x2cb7c93364a524448a1e609624ea840b78dac52949db26a93a3c942af))))))),
(b 120
(b 172
(k 0x4bd57494a31373c82fece8128ebaaba4f113f424e995594e24e812347f2c55751be492a7e20e2aab8fd9390213e8319c7730ca725c6b1ecfd08d3590640afc232fb2aa8ebaa1)
(b 196
(k 0x14715444972ac8894236a663c9c22fc9b2ac831cc7d4662a9f28e89a6694a4e28f274e6320d6bf4653908535a327c942a38ab0c9ca2a55a8ee9)
(k 0x569c29f2268a9c24664ec31156193efb3f427e5a30d3749e6609f50d7527146f97d88abe5d254a9440a5e9f9f693861a3255a06227483a4c32067f1950bbc50851ebb39889d2789fa7ca4a84a4eff)))
(b 100
(b 102
(k 0xa3a9c9507061519631116c519fe83a3ed313989a6e288f24ddf733)
(b 117
(k 0x25f2742d1f4440613bd748f5f8ba3cc4c4daec0aa83d5ce28fa668a88f9d2bf4462e3e5114664ea31f2498ee3e8f941e5e8f942157193e52911918a4da247e02fb)
(b 97
(b 125
(k 0x11f3ed7e791fca1)
(b 213
(k 0x4e43ed26232933cafca10a38aa530134c3ee5a5096e42946749a72524e8aa16589428c92711)
(k 0x24b43404e94453324e495156ca5a99a0e979ba42d63734e47913d16e02939429c8969dc934e4a1929a67f)))
(b 175
k0
(b 77
(k 0x7997afd09454b14e51708b947392a8c28a93a495ba978f2e949c4194615a9326c839296a5ba5e688424ded14b87cc9d3150d5719ca1c1cd147c28eba63943838938f9e57efb)
(k 0x63a0f371f283a3efb45d39))))))
(b 110
(b 82
(b 168
(k 0x1f65f0b50cc1)
(k 0xdd88c14fb09b3c9f6c12a6508376b6a1c16221435b8fbbc41622ff051ce60a6190aaea5e7489ec14e947d2f3c851c44e9215bb3b06ccb4a3446ba9f828e4a559392f4ec4f9471147cf30b))
(b 162
(k 0x182795f936939467755c1f616a10f260c1d1f0973ba3e50a0e85)
(b 117
(k 0x42e7a97a4e7f9e4b7272bb051e728542cc2215427791947ca142e4ea3)
(k 0x9ca6cb1274b72aca10973caae2722aa8d42e949c4464e6ea2a9ca0eab93a36511374a34e51521707389072ac97588368aab720cbf25d429f))))
(b 115
(b 97
(k 0x1e471204aaa311a42beca144cd90856c8f27d0779dc8f5184ea8c551c4d612d859acf26c8fb2f)
(b 117
(k 0xa149c4c792145525cab1f4286164b90a4991afb20eaea72a6a4e9aa0245d0b3bc850812162255ab89ea1499a19194548ca7b1141cfd3e65ea3)
(b 82
(k 0xfb56d2747d173fc2760a7d3c421655274d982a668f8857da0e78d5c790755889ecece951847d26ef7dd0ca9ab6146f941d2d1e4d985a228f90a7fa772f)
(k 0x5da74b113a42aaca10ea4991a3e9b24ca5e7dba44e54622a85ac4a17882a95a8526c8d0c13c8ea3ea0eb102aa8e4a42a85f677))))
(b 125
(k 0x790f240883c2df69b10285a5278a4c7893656aec831054e89d4f9e27d81d5f7194a586ab3044da26498fb1e582558ca5d9ba20ebb083aca128cb746b111aecbe16a9)
(b 95
(k 0x4e587170ab39946549de9cc550947c4c6d2152a130c9faca1294c2c4f6862aa5a8a9566c8fa2ba589e4b72ad3e2bb1929d392dca115d9e9428c92ea361855a75094e45d44ca30f23eb04652155311)
(k 0x4ed152ba94a7f0b3051f)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x80000020400300080000000000000000000000000000, 0x40000000000000000001004010002104429da031004000040000000000000000000000) ∧
ClosedState 279 (0x8000000000020400300080000000000000000000000000000, 0x40000000000000000001004010802104429da031004010000000000000000000000000)) ∧
(ClosedState 279 (0x400000000020400300080000000000000000000000000000, 0x40000000000000000000000010002104429da031004001000000000000000000000000) ∧
ClosedState 279 (0xa1000300000010000000000000000000000000, 0x4000000000000000000000000000000452dda010400400000000000000000000000000))) ∧
((ClosedState 279 (0x30000300000010000000000000000000000000, 0x40000000000000000000000000000804c2dda012080082000000000000000000000000) ∧
ClosedState 279 (0x1000000020400300000200000000000000000000000000, 0x40000000000000000000000000802904429da031084000000000000000000000000000)) ∧
(ClosedState 279 (0x1000000020400300000000000000000000000000000000, 0x40000000000000000000000000802104429da031084210000000000000000000000000) ∧
ClosedState 279 (0xb0000300000002000000000000000000000000, 0x4000000000000000000000000000000442dda810880080000000000000000000000000)))) ∧
(((ClosedState 279 (0x400a0020300000000000000000000000000000000, 0x4000000000000000000000000000010453dda010000000000000000000000000000000) ∧
ClosedState 279 (0x80000020400300008010000000000000000000000000, 0x40000000000000000000000000002104429da031084000000000000000000000000000)) ∧
(ClosedState 279 (0x20400300000000000000000000000000000000, 0x40000000000000000000000010802104429da031084200000000000000000000000000) ∧
ClosedState 279 (0xb0000300000010000000000000000000000000, 0x4000000000000000000000000000000442dda012080082000000000000000000000000))) ∧
((ClosedState 279 (0x1000080020400300000200000000000000000000000000, 0x40000000000000000000000000802104429da031084000000000000000000000000000) ∧
ClosedState 279 (0x40034000300080000000000000000000000000000, 0x4000000000000000000000000000000442dda010000000000000000000000000000000)) ∧
(ClosedState 279 (0x80030000300000010000000000000000000000000, 0x40000000000000000000000000000004c2dda012080082000000000000000000000000) ∧
ClosedState 279 (0x80030000300000400000000000000000000000000, 0x4000000000000000000000000000000442dda012080092080000000000000000000000))))) :=
⟨⟨⟨⟨(b 100
(b 144
(b 166
(b 106
(k 0x82a0e9ca1e758d965d5759ebb3b15d82aaa92a6a2b6fd98c9c879ca5b9fa9c9d73711d3da0a9ea0e1e6ce0ce7d6ca2608f75eb6b347)
(b 134
(k 0xf27ccec3893e509169ca4c22d424d93940a4eb7)
(k 0xa3a84614dc4c4e2b0a2e9b9028c88cc5d07274b79ea8c4f68e9991e9ba5a20e612ba75a5a839e543130ea188c29b898cdd5b3895a5b9571269ccdc5c5a65bab60f33749ccd42e5)))
(b 194
(k 0x58c4d0b47ca343c79365273942856e4c50f395626993a4cd3949e26fd044d6e735091e3e94640887a3d471e562ff)
(b 187
(k 0x285a70f44d053ac59e4e89a8e7fa3ef9)
(k 0x1f2a345ce749d070a17ea3278a0e9ec4c1274ea8e0e0e293a8e1e4aa967293d3fc958b9b22754716e4ec9c9334c792c4a189d8449e26878acc3d137c88cac4a14f60e11f47205177fa3ed5))))
(b 168
(b 176
(k 0x1ab47194d3071088ca86c9cb13845fe7aa796270a7451af23ca66a3986429394b6326d9a703)
(b 99
(k 0x49e56e713a8c893a753d53d2b385cf614d50b049e775975c344c61693893b0d3351e562f32d5d55d53d314e6329a839e779b56cb74ad5f26d1d4d438557acc2e7b03)
(b 106
(k 0xc7035acc2ab29b1c4e746421e7d2094738a9612471a794261206849ce77)
(k 0x4ea05473841cf5d9dabe999194d68f031ce7a9c2939d68689214749eb2f569ace951c21c2b31c53a1479ec0c819cee152cc2bb))))
(b 174
(b 172
(k 0x206a126e818fa7aac4284c35b8acbd5623e52d6a9c22b73b4dd5f59c93a6eada9aaface50a677355cadaae70d7606790f270a7a7293738ace52d1f4dd629d)
(b 179
(k 0x26f5940c58966154e149d3740cc238cac274f530a5238ced3307199838ced5d3960675a0aa3)
(k 0x2dce1274959627aa3a709d60616ab943ccad1d3aea2829b28b9032dd1d3566a9b2663c9b27ca96599a63090523cd914938be4fd9d8aca5503414d33e4fd2ce5727)))
(b 186
(k 0x7a93a708f2699d67eb94365ea75858bd4a34153a70c2c4e84ec14c34ddd671a1b131d6b3a560fa9d4ad628c8b9bacb35d8adbad334dcad58dca4250b4cd2b28db303)
(k 0x8ba8d0b1e44cc9b5090258a561b6b139dfe30a324dd33424eb40c611038a9467597757859c2b344c22e899569616272c0d4b4cd094151322aa8bfce14d81eb578bb94ff4dd2d4cca3425ced3)))))
(b 210
(b 144
(b 106
(k 0x3abe5050fdc1a77374a425293a55f29583ec9c953ae6f0b07d4e9b26ac1c7e856d9493165aa85a3a139b2cc66eff06f9da3a499ca15b59c9cff0ea92a0a56cedfa26f0f19d1d2dceb2b4595fe1703)
(b 98
(b 166
(k 0x10b02d5b8b2289263e8fd42d3d474eaa30555b8ead921699aba96a829c8554e4969169c9a526e5)
(k 0x9dbfc613e50b41d1d424814a439ce5365869ba3a849f2949d41d66e94a2e40b4c7ea0ed51fe83a16102b320e751ec4ddfe83a16551f54641d0b4a887bf4c542dca9d))
(b 82
(k 0x129a5acc56a74990f393a0e4c98a2b5173fcf33a89eacc991f606698829f53aa313a8ba167c8ea69a548190a8398a2a92ad9)
(k 0x2b47ca2e659aa72a64d3254c5274799328ba6e3aa7a56a96349664a944195464c83e47726cea4cb65662cd2a7293721ca32653a61))))
(b 168
(b 60
(b 106
(k 0xa5b9d273d50f3acd940c40d66a59d695c6491a56b3a1ea5a7b0b)
(k 0xc5449671714495274790799e94644a566cb842e606629124a93a611464a8a34ea4e819766ca042cae74d4b945cdb42e7a2752a0ab9ea56e74755f3850b4353551859c0d09385b2a1))
(b 70
(k 0x6cab44d8c319274a10d94292a4eb6ce13fcb3061207368ea962b5767098ae71fe5992aa582556e62a06765c9b2f31c24a93a598879ea73cf5430b)
(b 80
(k 0x27410b86b85465d90b5089d2549f40d64c50e742d0f509e6628992cdc22849528cbb4ecf44e8da239661b4b33ad05315361b50385ac43a962629c2d9)
(b 50
(b 108
(k 0x2c4ab39c958f24a9e6d530cd9)
(b 84
(k 0x206811028c9b673a84b925527)
(k 0x7526cd9314b90e73aa848c94295224475626c8c66292a255b62c4a13fc65225ce256b124cd5184e1256166d1ce1026d9ce75509c244840994993655a7f98a2b4a14a97279)))
(b 96
(k 0x166e1254b1204a31467f92a1fee714cdb254eaa1)
(k 0x282b125463142e731440d470b36c146a13a9b27997244a16610752e932859b2629724a8e728c452c4d952cff36c95509e6790b2d85ce6d87925489185e66c8449bcb142d36b3))))))
(b 174
(b 172
(b 106
(k 0xb9c0cd53d4f924cb306d9ba526d9aa319ea1430336c634e9f4284f955a562b2f562d294a9c655)
(k 0x6288337254ad1b47d15439606e1159c5872c0d594ece1369035993740caaa59031fe7ca0a8191cdb0e5309a47aa06829553aa1))
(b 137
(k 0x274ff4753b2ad3149ceb414263375885895f2b52d274edaa8ebf4499cabba3b03)
(k 0x1e2319f3190c53cced03274b348ce53fc7facaafa32939e282a06142f53fd193ad274986ccee3a1ca9d2c4953acf162a6cfd)))
(b 108
(k 0xff39d2b48ce138d174d4eb464db49c22a754089ea827ec251d9d9c2f30e14a97626f27274c3434d53ca063484ecdd4b40d4213a7d59d3d0aa6aa534b206bb4087c9550938d630b)
(b 126
(k 0x1031ca7f96e71a128ba0a70a4e7598a9b081c5cf1499fe58a3a62a4e84b9d19)
(k 0x3cc952b43f6768b9e61e6c53853f1a4b148d3328517729c61433f39cf32c5fe1379fc0cff3ccbb3142ad424a9630904f2067e4757672962f538c81b850585a74eb))))))
(b 80
(b 186
(b 148
(k 0x25687a64613ace10ea629d6b1216c98eb314fd43eb6a79c23d503386d69d)
(b 134
(k 0x62a147542c9507ea530b41d3b6fac42b71d2c879a4c8f26cea4facce1)
(b 211
(k 0x27695963030b148dbebda76f31e637d770f34eb271d43eb6a098a2071d5dcc595a763d49d5055d43503b5c1c3ae6e9484eaeca32ce070b)
(k 0x5adbef34ac20675ad96695aca82c1c40e5682956759f2aea1f0b075818c28598a1d70b255233cd0f4e887c0cf341cf54a566bb))))
(b 174
(b 106
(b 172
(k 0x819c2bbced2b11f5ddea81cfc5eeaab28c0dcd65556fead855d554dc987fcfd73526b337)
(k 0x1d71d3148ea0e959362e9ca62cd41471d9d9ca9fb4f1913b4ea5681b6c4a53bbba46a39b281ab61fec540c933f66edf))
(b 146
(k 0x396a29b095a8727190575739eccc4ecdd554ae070b)
(k 0x2775b2cc4eaca49a3a7e8e5255be5998a0959e9ca30ae69d2ce17371ea1e5aab1a628ea2a7c8729e53a69851a74e52acd56f84cdca9aab66ca7f771334de7aaaab66cc2cfd51e06a1)))
(b 168
(b 202
(k 0x4ad42559669d976518cb5912bb2a828e91d4d5197a8cb3d0f573a32798f26f95686ac45767abba824c9fa5d96303)
(k 0x315ce7fa169da9e6ce1d0318748d0ba7a0695837e577712b37eee75275050f24e9bec53ad039fac4c3a66b5a564cd2b34ebeb1aee919e62cc9e9b30b34d2ba788c9ce79a552b13d79ace7ee1))
(b 144
(k 0x7faeea3a3e1cb334fe06a13cc276167fa567e9d6799b26292a207393acc572cdc18b292ae7e859e60c596a128aa568ebfcfd9b9d627f1d5753951cfd39606b1)
(b 126
(k 0x13728e9b947959d70348c1c73f9aaa2bda12998b173bfce1)
(k 0x1eab140c814dc40e6e7ac2c48de618ab17f83cd9775a3ab1415155dc3d63aacad6bf90375a0b3785a74e113736606409fe5d8e527a729d737053e170972b853b33))))))
(b 70
(b 220
(b 144
(k 0x95042ab4a12562669966a5d1ce5364789fe81850a7cad2552682884a73137e8c3274ff62c5c42dfa79a267fa0644d090fd8b984eb40d3f509a737)
(b 168
(k 0x69a04d551c7128503384142933162e709e669c4c40e2e70aec23d47738d351e32509b6798a11c4f33867e85a5418ac38b9c2d9)
(k 0x40d132856745c25616729428b9c33f137286168ba06b30ff73a263d632d3)))
(b 230
(b 144
(k 0x42ab4b309ea74d92ce767f9ca6ac5c81254a3a7691a168fa2e28e758995b42d3b819caa113a4a9264790b52d13206e54fd4337)
(b 172
(k 0x4dc6aa069d9c2a13e40813cab60627f3d53d430710253c814dc99c0d42b31339ba0e142611c5673e61e89873a848153c6b394712ed133e67e9d)
(b 158
(k 0xf36751d4b2cd1f394ff40d1358d17)
(k 0x40cff23b0f22e388ff4ee1e899171c50383cd4206e52cd17879fe8989dc0c954fd133fe0edb07fcfd134e844d3fada471751d0353c5d98a40aee8ececff52e0ee7))))
(b 144
(k 0x4257794c7d03081bfe7a40d8789cfcb0aee9fa26b1ab22dd392b505a5c5c62e2e81a3e27ead314990aaa140d0789d1c216954e9666c8a5a26752547ea0687c2d4337)
(b 168
(k 0x15b53c8108195513ada9f171c4f30793a96679d1ce12069a94229ec55dd47738e232f5b51d3f5663279cec2867f0b)
(b 174
(k 0xff1c50309d728c26cb6c13a611c67672c64e11378189fc0d3b1ca9d38542a58e30b)
(k 0x50c4ce542c7fa264aa96799c222e717289511338a84bb85cfc73a06798426973759d034cceb85acc26af58b8e289a32d3))))))
(b 60
(b 220
(b 186
(b 96
(k 0x7ec4c894dce10e57ad3c3ae0e7aa07190fdb1a0670a3c3ae268598a82a968b9c2f9)
(b 108
(k 0x1031849341c2ca54e12b465061a4e0e91a24d30eb3e646a58956f8df959c281)
(k 0xe54d8ee7c92e4995e4f90e8522662a0e95083a24c5564f51950a81ab50b20e3a98a40a16283034ad373cc956f912b1)))
(b 126
(k 0x1357fa069b095a4deae748d191ea1ff17739028194752c9540e33071174a962818315ff3725662a071748d42df)
(b 168
(k 0xa5a2681c5cb10a14296347384a3912629024a9b279a0651d627080dea34e9566a92a40c5d43870c55192a959126c885d3d62491c291a961b3773869e2335b52cdf3162e1d4b3254b152e8e61)
(k 0x6ccdd2345c408a30a1c3b94bb4e9b289ccc44d42226fd39d098ba16949aa4e96213b17424952c4e5139829fb133ce6e28ea1274ad2c606df))))
(b 174
(k 0x4cd3d4ad65474999fe95cd42860658a128eb6c4dd2b56d424ad62df0d9589f2958f53549d3e4e115d4ce7aad9569bc0d430b)
(b 126
(k 0xa3c1d5144cff0e37fa0e9592b3514783a06e70ff9ba06df)
(b 168
(k 0x53d4752cdb3cd0b04e9d4e2409b270a163371751d0b52d43870e185a2e89a0695a961ea81a84b32568e61099a860627b033d577434893868e79)
(k 0x14226f59415626cc2d474ac3660670a2e1479f44ce54e98a5cccc40d024e8e23c92a56852e167fcdd234ad6211385cdcf1414f92b685c0d42df)))))
(b 126
(k 0x16327224b9215192ccdf08140d6262a6c73a068c840bfc8544c8b41c4d1b4e56fa8493a2e9ba266f9fa95)
(b 144
(b 186
(k 0x2c536754acb71f28190a7eab44a5f283a6e95)
(k 0x1329b96249081a84b32568e0935ba862e8598a1faa142d03214c59b9844c9026a9f262a6e186e73e4d550836bfcf34dd620ad8590b67395374f6073f))
(b 108
(k 0x6142c7a90270cfd630e75893f51de66c9428b9b685c1c75a2e1eb653660e0d97acae168a9fb27)
(k 0xe3132641d46210b95ac53b2e4ff25517364c59f9034d4db39c44ce3273cd0a5dd17254a1095194e242d1c95c9c4296303384c307))))))))),
(b 90
(b 164
(b 144
(k 0x58cec3f49339a2f291093a96e69ba4e50938989aced1358b5466e3e3f56755e7679ad68e8a12ec9dc4c49b962e9d)
(b 174
(k 0x1976509394a2e9a858c363a89a6cfd1aa9da268eb6c3953a89a763b972509d2cf)
(k 0xaba74b109ab4d36499e26784d5a698a6d133e4cfb2c54e74747e8d2a7891d44e79f872c8c69aba621ca9d79872a6cf339cb3a3c242c5352ed362cae545cbb2c5ce4cde6f5)))
(b 174
(b 163
(k 0x13186b945893aabcec6c93b133e44ee26df2dcf5109869eb2b)
(b 159
(k 0x72cec9556d1d52c7c92672aca65c65232cc2529395ab674a661b28ecd6765d84c4dea124d271ddca9b)
(k 0x212acc15d28ec8d2945d354ece50e984833e128c92e5dd8526829f26a847dca99a47094acf96286b2dc9526cdf21a8c9ab3b48e3af1)))
(b 176
(k 0x49d0d04ec5d4143612f334cdf4a479a8a28eb2ab2a6b7d3f49daa6186f9bdce24eeb94be51d04ebcec2214f9939426ca56a59a6075a7a7547194f331dbefd)
(b 178
(k 0x39ed6e93ccfd4ccf510d79a0a05bd9dbe93a8dd27aa333b09e9fae76f9e25da1a7acac4e9ce709e6285ea619ab4b04e943331746f848b2c9d0d26ca17a9bee5)
(b 158
(k 0xe551c39d3a6aab2a3c8d1d3f44ed3a2b26c9d33b0f5b29faa3a8274b964e1dca304656ec59da9aa0972e54766709049bf51d9381d2af84b96670d)
(b 152
(k 0x6982decb576f99e9a94173c1451e32679ce6f8a3364e5abc251d08cd051d37d0d8a8f1364b30b4992e45d28c51dce679b64db96131f05053b23828a39b27548c9512ae54ae1327)
(k 0x59f3284be52943473a324c64e86bd493a1afd)))))))
(b 80
(b 148
(b 174
(k 0x13ab12841aa795093a499626f9a6f131d31109466a66f909465270323210365a1353314934da4e3195e5cbd4588da4e9a613babcc5274adbefd)
(k 0x713844263e818e2a1137819ff3f03cd5f094dd232153a62c9c51d233fe127c9fa38838ae4b13ac455ce8ca8606213033f64ed308fca52784a327e88ca751f093a3aae7ea8606df))
(b 106
(b 168
(k 0xb3aba4e86a050f0954ad163acf25784dbcc7739c6759bd4df0b293d363995e4a84745b54319ce4c9e64d9be6c8ca39cdf3cc9b59c0c1d50f5992a7f827acc9591891a551f2ced649d4f55e769d)
(b 164
(k 0x4c62ab33d4f338c063aca75294da12d322a81a528eb7c19d3540c75315361cd9e6d89da7547355bf0f)
(k 0x6fcec1c52369a327389393723599e618f1d1d4204eb3b1bc936fc0ce10b24a95791aa67a9053e519435033f4d99d89a966f51270333ca33e4df3f6570f)))
(b 134
(k 0x10f0a13a90a79a1e6292adf2e43a8df4248cb2c3ac0d426297244c1ce1087a4ee949a0e91936185277c8a1738752249b1273ccc273a4c9f81881c1dc2b3)
(b 197
(b 166
(k 0x20e8ed6d532652b2047faa683a56a1069cdd360394d9e542709e66f9312ec8767d02b3)
(k 0x1bf054ad272668abcce11234a86fd6d23598849c2f148e570f0adb3662b9e8e39d4749e46708b351c953a4566b7273863a95c1c5993a28f07424d34a4f543d42ff))
(b 113
(k 0x1be991d257a0640972d33fc939a6126e740a6eb3082a07834dd0230a1e38838c1cf337d0f05987902b323e798e33b939fe9d)
(k 0xaba3e95c250d49cf3454959366fa0a7cc3c25681385663889d3a4d53d4db24695b9d43071ce136cf544e731c97849f275a62246e943cff40e0aa3))))))
(b 210
(b 60
(b 168
(b 106
(k 0xf528d2b3fd8758d0d355031c64abac39e4695a4e9aa32869b20d94dcc606b303bc0d669592adf)
(b 98
(k 0x52d3a819aa759ea871b50913aac9be70a54c31d273a4640a6a7ea3a1cf17565353f53a7089eacc8181a1aa30ea5b9f265849ace069aa3a709ead9)
(k 0x1dc9559984ad103599b24a972792149d13a4aa1a6a98674a56c5051b152a18b8bb16962e9fe9584ac7474a066a98632a4d66890a327495629125d82dd26872742dcee638caa325691a556681)))
(b 174
(k 0x9566d7b1f23e505599eb233f47ca0674a7b5b13a7a9fa6c9d237d0350b94255d29a9fa8bd2c0954db4dea384b1314d5789f23d5fb2b04eb3d122750337ce534d42474fd3e5534ad3538d62ff)
(b 144
(k 0x394f10aca8da693c14f3474fd23aff081599421432b2cc9534e0a256d92b49d2ec957e84ea8dfe72c5cb1093598ac926ad9fa8ea8c6907559b6424e3ee55083b942b33956303)
(b 108
(k 0x48ceb0a39188ba46936cc242671752e12f30754cd156c90e3c90258ab6a99673acd991c0ce138c5190271878a3a9ac55628b976ff)
(k 0xad0a5a8e66212a17297671a74b11e424e95274a174873a071f45d233f5ca48ca14d5fed3)))))
(b 70
(b 144
(k 0x49933035995a659aa9e96ea59ca6998b174dc81072aee2e9d12345cd340a54ff024ce6d927566368ba13a754a884c0cff3f5caa1)
(b 158
(k 0x52d2b072ecd93fc1033a49b84c5db28392a5da961cf07424b71770340acce5)
(b 108
(k 0x2750250c1c1ce8ec1d0f3ff2edb02550307274499b3033fc0acf050c1c0a285af819fe9b)
(k 0x81aec9547d4b3fca113b4d4db36856ea29d874db4ea32699ff0f2966c89530c6d184eb4fe3204ed2e12953ad9e1b29dc25b67f8ff52dcf07))))
(b 50
(b 108
(b 158
(k 0x8330c25b3174dcd51e50d4744f54b3aa7681)
(b 168
(k 0xb11467532c89434d926c6cb0c1dd363c92ad506c9fa7521542365174492a9388ba8cbb25502e9)
(k 0x3f49388bbc48184a1a07584b65fae93846f9fa6d99ea5a4674a0a7cc3c39d42409be39cdf26d62ff)))
(b 144
(b 98
(k 0x1629530cd5204365ce729aa85117425d2619aa7c842a047313cd5254c38388bba4c37f9d41b5ca102a3394d33a91630840b646f395414750b03)
(k 0x1b30710b033fce3254d3184216065795a619aa9911d7f92a8783aa6c93264e581ac4c5))
(b 126
(k 0x20684a2ee72550f3fc43e0a428ca8b850cc6060ea81475fe9b)
(b 168
(b 84
(k 0x102ad33c9b19e409ce399b66aa8495)
(k 0x14658a96629727519433d42952241029b36ce73a84c9d54b569126284dbd4d54a972793fc1313aa068156895b9d3d364cf1cd0d3d4d540d421cf2b33d4b588a12c52a6d))
(k 0x15a50a6c8ea7640cad2c51d4d8c66d33c854ccf3)))))
(b 108
(b 82
(k 0x19f033e4c73fc509b65ba067c8626388e9a83badc9f1d4bb20dce8ca4f0734ce30b73b90e5093a1dd62df0953b98ef3)
(b 106
(k 0x10f1d4ebfcdf4a4f9465274ad0d47c25daa7ea1b071426faa64d8ee738df7ea8303)
(k 0x44a64a313a3c89d28c9b44944d32065051d254d983b84264962e88ec1d2b54c5d9e89da5844a8c9b1dc8325db26109b3d90e2e881d4d1717441cf26ac767a7e92a206cf37ce7175b2a1)))
(b 96
(k 0x50c1d173cc1a9be87a2e79d2c3f5769b8d340a2e448475627b21ca5a04fd087299d542ff050b3e0e7c9e695051579627e8c21fa3dc3ce7454db50a2ee5)
(b 144
(k 0x28cea36ac41d5b29920c6527cc50d536962268c2146c31b4b1394af21ceaa1)
(b 158
k0
(b 126
(k 0xeaa118cb13fc992541e5ea40a0a4498a4c92a9b)
(k 0x285e29b0ff4da765092a95dec28cc34b3f46aa768c89da8489264e140d1d4d9b4276a34c8a333c35902248c26ca6d621d661946751fe58a7a67a966c9b542284e12c52b07)))))))))
(b 70
(b 220
(b 144
(k 0xad2749b204952644fe0e72a4630ee52747525626a10992b5b2619d265a266a98a126d9394d5509026987544c151fee52cc854e884bc4d3296fd3cd133552b17)
(b 168
(k 0x48c9d2ecd31324a8e34744c12ae74653ae1364365ea679b649a067e893254ad44cfd2ddce1ce93315652b63317296369662330352cdb39cc2a1)
(k 0x226fd40cf90e58b92a509c291cfc426969993b81acc9ba467f8e78b9c2d3)))
(b 230
(b 144
(k 0x2b4c3394e94dc9d204950e556840dced925481598415773b2cc954ec5c40e760819dce6d9354c32049d59884ba50f3552a1fb3b89881d1d0f45dcaa1)
(b 108
(k 0x10343d0705bc1de2db52d233fc425e28296e41d3b819fecf22a22e810b395646b2a3aa3cf54b839b27fb9c2053b3ca2ef3)
(k 0x1094da849d9b66d3fc2b62e3c8c25c8d5204e94a8739e54b50c1c73972d3142ad90a9d9fe0a14d9d4ff89824c6e699d4555d891bc4276cf50a2e74c1d3744cf34a87ac3d173fd033ccf934dca9d)))
(b 144
(k 0xe542ab4b325459cdc9d3fc8115e40d5a749027f98a1fe72aec872553a365073fd3b52d67172968fa0ead8b3819177fa1e9d881bfc3f6967fa06758987f9fa9d51d1740dcaa1)
(b 168
(k 0x284f2753fd172ecd962ca392a5d9b2206d94fcff8bacca3a325088cc5db2389e73b)
(k 0x45ca11e4e122e819e6e50f34aa767a9d2212a145dff3f13f7fa069d9e6364ff52e2eb3119a39fe4662e70b4c0dab756972232bb184e14e8a59ca9a9369d36c226558c9b66d30d430f)))))
(b 60
(b 220
(b 168
(b 186
(k 0x10ac50bb91acd2b44c51a2662ab43e68262a567e9be9513a9aa06b1206569624a9fad9)
(b 106
(k 0x26b1f3c42563f2351c2632359a5703)
(b 98
(k 0xa7a0675081b9cea37a6aa30e14a986189d2a3a1b87226a28e6869d21b37781a8e6114745d03519174aa26d3)
(k 0x1190c244d1d2b3cd4f44d0359cd905da7495389a6232d93f49d44842a8cd92558b17079c0d665d9c262891b852a959b281))))
(b 126
(k 0x20a7fc8d1f3f4e54652723e2566f3ad62519fb03095919fe146a1255be5dc5c4aa82819267f881a85fb13)
(b 144
(k 0x8309381ab4c527c9b0ff579f2628c29d2543e5464aa0424f037ca12799feb10b71d4932762e59626589aa7ca461271345e06a1)
(k 0x45d1340c91903204f3124fd99a56b32c4612268f966409b2958519cb0940cd9429c727))))
(b 174
(k 0x20f17184e10f970a74df1e4d32b4b924695aa67e9ea6c9f2b109aa3af54d9aa819267e878c25b61e2b33f4a34259e10351962b3254fd395bea1)
(b 168
(k 0x28e06b314bafb857744ce93654f1c41e6066998a4492a74d1c51b0e30c5d2b073c0d6391a9eaf92aa391f1033ac4cd913d81a8e6cc8eb60b3b9cf3039586fc7d473d696a1)
(b 144
(k 0xb39b9845693a711e45198a4e92a810ff9b849b1e064d9029592ab1117789fa1fb37899aa0f2b324cd3185131d606a1)
(k 0x455093e4e30a9cddfe918a140cf338666b31fe23e91c0d133fce34d884ba4f53fdced3)))))
(b 126
(k 0x589d4e53fc6d31489127839d2952e4852cd1728450a124a9d27f895264a345c892860ee709ac55fe8b845e32f53a60e72a262ba6d216069b0a0c0d621463b8ce619d5131b4e5508e945d2adf)
(b 144
(k 0x49ba4812143792662840e4ea3409b2ad20e951260b330a4e2e20707424d544d0593a64b3a460eb05424d58b9ca7f8933562610b3f39606a11fe839029488b2049381966b1)
(b 108
(k 0x277174351552c79a7e8fa96e92c4e14ad23049378c25093216293bd50d284c3355261c2f345d27409fb07)
(k 0x147093e4d925459ca151cea389724492a6288cc0ce758826ceab128cc52e474a843a532589fa95224c208151ab4d924e992546119e73a850b07)))))))))⟩,
⟨(b 126
(b 144
(b 106
(k 0x3552af92b652a763aa570f2041cdce7e8951ac9b1c48f1f54f6ac1c3e8ea4890941d024c51d43d1eff)
(k 0x3a41dd2245c8540a8cf127c9b41c7d0f13a50744ceb388479fa115bc7eba5228b9072dd1740a5447872be4fd3fc7748a0e6187ca8c953f4f1408faa5))
(b 95
(b 164
(k 0x414fb39d4b5453344434c24102e9828d298c1c434499c9868491ee3)
(b 162
(k 0x22656851d41d50222a0eb148c214466ba814348f43d291b6562966acacc341cea0ab1922a8c90a948ead5425caa117b52d02839aa95186868466bb5951d3552e561428f72a0ea5)
(k 0x9587a4ee9167958156bf2b50838ba52a204eb52c1d1339485)))
(b 151
(b 168
(k 0x1d423c75a292eb130ce927c48c550d573958ba0ea8162d614c56f23c98ba5fea1039a06b21d471174b16a82ea852774a5484ad69a88bb0cd53a94223cd578a22a5)
(k 0x3a4a3295caf90a5285fe8b92b093f4b1040cad4610539a32a34a9aa14b47a6f2b58847d4d232ba919168bcad333fd1d41410b6b6aae64a903155088cd75334d4ff3c44de328ab954afb))
(b 179
(b 162
(k 0x22cb728cb10b751a5422516a541422d422149528e56a1a66589c413ecb5c92672ad6918a9b852356c23c969492932d172b415420a170a2c9f1e49520c8130d055282df2b47a4731544814154655)
(k 0xc3415093c4d547cfd051be4aa93ba517113529f251a0a28ce522d2b2c4226b145a54e24dd2915d4a94b1328c3954295ba4ab0f))
(k 0x1fee33ac4e5fe52e5672962ae96e47c3c3f52a8294695a230745414a897d962a791e14b4138cc7415117c9d239444d077ca9675a54853ece327)))))
(b 144
(b 106
(b 103
(b 92
(k 0xfd4251138d130c7aa9f68988b244491561ef93cc42cda389023a95b07)
(k 0x2168b1350738954310f945946629f42055a0faf941c714592e4d9b42526d0d63ebe4fb858879b4817f9e6910634792e4a46f12caf1b52238cf91c4859f5072b5161e6914acff2b50275))
(b 131
(b 90
(k 0x119b5bec7544cf34eca50c71de12969168789ac74f91de72ff)
(k 0x5957a0e399d47d21c930398f4771ac6f57a548126c4760e85a1e79843e72f93ecff37a6a41d0f51dfa8b0f93aa1e3ba5c41d362687a2c95a116ad529e62a8af22ca525c9b3ccea79))
(b 89
(k 0xa4bed3132cf13ace311342cee51bf42e30b7ca12499fa7fb9c84a1e8c94a7f9fa79d4d112167f9f63fcfd4461f3728e0757dc250b0fd98c3cf638d367587cc4d0b3fccb458f93fe2329)
(k 0xff0ee3e92b0f3ac44de21d7117c98e3e895c55194250f7d90f2b47d245ff293cd0714b84a6e8e894a564596e75be4fd4de164753138dfe8c8568eaa325cb7839e681))))
(b 100
(b 76
(b 82
(k 0x2765ba8d373a4ff35449e167faae7dbe4d9)
(k 0x628c439c22fb44cd53e5270c383a6e7d90a74851e9cab2dcd51137e9f73724ee918894be492711e4248e2212634448b354ff0ace7478ee5ad0f3fdd291))
(k 0xf90f21f31343ce9939c46945c212e57c8397f8ee74a44348f20f993b94c31e5074ed11127948f261ade9bc4ce274808be4e948a4c8109520c77488898fcd5444e91074aaace21f2a34ed02b7))
(b 104
(b 82
(k 0x2168b244790b7c2ece189b279a2e48835d9c4d3650a3ccec9509dbcd0aa5a16ad9f7271f62cf07064fb989fe28c19559b24a9e675)
(b 90
(k 0xcb2dc514a442c725b8938e59645aac9306989a76134691654f7f9f6d5)
(k 0xe73abec490316c986899a4d50125aa7532df69dadea99e449df26583e50ae72dc69618519968520eb722c49d4643916f9558a7a26fd3fc9ea9e49a9283bec39926458eaf91e5aa71)))
(k 0x81519d51326c972bc51a4c9f11e518e2103114d95e23d56b7127558578ee4d49d6e948749dc8f49c94abc9b084a3c81155f2369d25baacea91))))
(b 162
(b 106
(b 60
(b 168
(k 0x39c8141482a5656996ab1317fa0aa7abaa1c341dd8a56a3ad5)
(b 172
(k 0xe74c4f93ad193f53543422ed6d512256a1e31ca138cf951aac84a327c9d686b2ca88c6ac98e43a625090d3ad96142c543d5729)
(k 0x8cbe50543c55d364251d679e6739f2ff084c64d54551d1570548d422ad72639ce424a34a69215d45aace75154b7c90926c4a61e9ba3acf48c5ae2a84b9c2854f56a6e91c66af2b)))
(b 72
(k 0x95056aad6b3a8fa868678ba890d4ad4dd0f1c4f92bc8b2b131869ce82a3a87bfc84996384f94c652738cb3861a10f65a84c741cfd38c67a13292de948e287be5570b)
(b 90
(k 0x109466f69503d3ecad0d2942e70d0d4f9bd87cdfce153e530b055b3c4a859ce7c9e6ff)
(k 0x2c61e9f4b941c9aaf62284a919970b04a87a0a6296e56972ff08f7c9369488f2041926d4251972579d41de6e94a0e509e2a5))))
(b 98
(b 146
(k 0x12b57d351315ce1a99a9691b3d0539c10f2a8da5bd4dca1c4c9abb0f95a460d53c9162b8e694b94ab48c954aca5a5c645bcaa4ad25a2879425aa354e3868cf64c8b4cd5d1034b2ae530b)
(b 86
(b 60
(k 0x2054f1fe47936618cf559cb0908b5ae56b1a5299a0ea8b5423d0d67a0a9a82eabab29f240a132b8ca0ecb11ebfa9e9b94a7288aabb5362d0720465ad6c59ff6f4de56e7)
(k 0x48c33cba3c87933c8a52cad335ac0badb488da9ba5286b945ee128e96e7c9c6828b7a450773bfc196c32ae3215d33cacff3948b2ac39b170773a5285))
(b 76
(b 236
(k 0x41ccf1562528f2ad9e6195e71a0ecb232f921255a2a409f239a0e619fa42adc10b198ab2625719a5a664c60ed5085728aa9199ea48f21e52b5160ee7)
(k 0x94b3cf939c79355071157399e85a0a86a328e92b6a9f294e9ca591967d0795a0a99a1667ae67f8f28112b8490a73a2a8e8739cec737))
(k 0x949969b1549590a9f94ae712b84a0a83a6e428854ad7373a1a7c8e40bacfc5a161fe511750b3687a409aa33cf939c811ac122ff1c902cb256d52b4aa0d595c64e741d0b4f))))
(b 100
(b 146
(k 0x6345c2c71157bda56a59e4af0f98ca0a87a1a1f27318c752050d4d61655)
(b 86
(k 0x850a37fa964da4e8c8a34665683c2441e561662a92a0a8ea3225b9c4a54f8ca0e7398695a967f902f9)
(k 0x20f6b1dc61a1282a3252d1994be50d4dc9883cb6d0b464cf23cc726e120eec323dce930793b8593e5869ba3228d56b7)))
(b 104
(b 86
(k 0xa3a2b9d194352911972a567f91e2e9e4658e28c946939e63ba52850e77fa562ea864aa5299a469121a6a9467f94b3fd2b2ad0565a5255)
(b 146
(k 0xf333232488d287a1ae5414c7094c65f2639aa34c2caf)
(k 0x5d1c4a7a7e48926869569490b4fdaa16338b945542d964d0cb2050a628ba228aa85c9c39d0a6a8820926aa2ca324caf388854c41912527574953cd0222cb736d0526ce709b989ce8c8b2d53ccf275)))
(b 112
(k 0x27d1928ccf07f9d5e6a799e49a441aaf34292b2692a11ecb2ac83b54f93a9c45ba628e96b32daa2d6d523d5e9499e2147104b45c64cf3fd5689)
(k 0x122ab5dcaf05bbcd0a3cc9c2acc64d92a0c37caac951dc9b48a6e750a33cb844890a949361f32311572a4e853fd072bc6d55842c9ce708579a32959fe5526d4689))))))
(b 168
(b 78
(b 131
(k 0x1d471314b92544a94b270b72a95a23c9b3a8fa9594ab1084cadb638a164acad0944eeb278a6a65a8e85b0dcea1)
(b 117
(k 0x40ab52742cb90f993902a50b7849b64da6a2476f62d3b32d0b29462d5a959fe969d5cea1)
(k 0x15a3ab9c712c53138cb93f527075b398a5289db9ccb4d4db50850954753fd628114289898cd4f35899693a170d)))
(b 84
(b 186
(k 0x1e64491f6b4ecd907ce2ca240af69d94138b141c5f289a94e9)
(b 151
(k 0x1ac892943e586c555c2b4ea81354e9255470629f8369ac7527d5661d2d6a882ced394ad1f7498b0752a8722b91265a8c076761c912749ad86a1)
(k 0x186a126c448759d2cb05d2068ab713c835092652b3c9daae38bccf9)))
(b 106
(k 0x95b9cff50c3ad9e85abaa1c34f943c7f93f054753fdce9da1e2136728422d5a38a1f4553d0d85936ab)
(b 98
(k 0x32d35276db254659125592acf2564492a0ab7f914959db9c32d56a7c2c1ff4547986858e721673b0ccf4350f1a7161f2a34144f3650233ce742dd275)
(k 0x30cdb569d2892544aa8e5c9c416eab426ce65a9e59c0904118aac193a98a81)))))
(b 174
(b 90
(b 164
(k 0x4442768b589425ba1271a6c4a51d4b5116aa0a0eb0d4ecb728eb184a26db065abe8aa5adf0b098b2d1e498e6529565156e1c6592e477589d2cf)
(b 161
(k 0x1d4714cd4b15461a226aa94e927661b164a8aab7a5622695295aa159519d5d31910506b58dbca54555614225619d30b)
(b 163
(k 0x67a5693c351312985a2695ac425a555155667986b7057662e54adb6a596293a26d5)
(b 172
k0
(b 186
k0
(b 157
(b 196
(k 0x1b70d2ad5d5254312a5c94a50b3c4fce15255694a1b19)
(k 0x109449632b56c99a56b1b951d09ccad634cd4b525aa464cf849d4a5232ada96a194a3171933d394456f2c4a595b84ad94a968b0c652972a5713))
(k 0xcb)))))))
(b 78
(b 98
(k 0x1fe82b3c89a76789c2112db849cccb23284895c251d44dfa0eb0938d117fa3cf91094da163ab0c2e5fa9f986a8a6a4d8226e596c652b2ae9b4ede2d5)
(k 0x2e4f9295053c4ff1e26a98a569f2a39fe44c895c996711118c92a9a99e759f2e10fd4159e14acf1546b1467d399368c9f21fe8b26c932e5aa10b1e914859fe5c9551eb1))
(b 106
(k 0x12b0f18c9fe733e49b2761f31995a967f8f9285374a4cb85936ab)
(k 0x70cec69314752e4708e29a9b64d972893fc4d8aa4aa167f9b6b181754655394db4ed121f2859549da62db44c3658674a6cea08f2ac65353e50b425053adc2a1))))
(b 186
(b 84
(k 0x89718112a531a4495104254ae6198a2a6ab30cd5529c5f3132e675ba44d95e18db0dad553550d44d564244920484d4d0d518e54542de7672b0d13109559fb532130d569d2f3)
(k 0xe93f45ba0b0b48d092b54b3940abadaf6a5898a5b8450515b1862aaa731322ae972a762de82aace73f4eb4448498aaaa0a2b51175ca4e985be4ada766a8f92b48898ac32bd0d24cd5729d2f3))
(b 171
(k 0xe53f51747cf95ccd94ed4b385230eb385f30b069b0a22a8971858ab7381d46ba3a3d9eff0e58a95e0d64fb5472aaca330d72a5878a14ab42d5af3)
(k 0x8c9fac34a4f3434505f27e9e686b8ce9354e70a0c646652eae9765b9465695955b9ce34a5f286a2315)))))))),
(b 166
(b 146
(b 162
(k 0x4b6868b15b2063f6f101a1c540d32da1a462df434bc1e6f7018fa175312d619f2558c6286c9519194988b285251dc931022468124c773c891c95432b5172d5fd745363217f1950da29aa2b07)
(b 102
(k 0x88a1cc910647d1127b1b49546609a2236f94dd92812ec899a25d99227a0fa8cc922d2d44e3697)
(b 82
(b 78
(k 0x1394544f50b48e5aada22222bf3548328e7650d749da1292a2261863c96169793d30cc7515098fd4c30e7b07)
(k 0x18e9d4e5074bc4e5f28f98e8a89eb0e0ea311b5bd1660a2ad90f18d91b82a5222d19b7850edf5d57cab4dd2f48e2ac9))
(b 172
(k 0x25ad94593141c4ed53aea0eb7cb545424f24eafcb725e89946c331cbb)
(b 182
(k 0xf282afcc70c73c9b2659665ba7cbb202449465d9329784d57f014e4f2c3)
(k 0x187133647127c2775d89aa6839e40c9b5cb53589aa68ba0e20ab725cbb31cbf8d9645f93e8a91b78a0e1428aa0f1328d875b))))))
(b 162
(b 125
(b 98
(k 0x3f8eeb32fc972dccf1663f841466675b8f23c52967a0419c93aba5a94a02c324696a4a8b9068089394a0e22e98a5aa9a6f57536328b)
(k 0x22d7e5bcb50933c2b5165bbe4494f2930775f9068499e24e5b22e3e19e8125cbf7c830afccf4d40634345c660eb531c4b612459f245d2d49a3e4660ea9))
(b 167
(k 0x116f9)
(k 0x84a6ca324c8358cbf31c324d25f8693e56a4492613ec922ccf30d4263a0e97ab422cd24645fa3e93a9a56c1cf95a912549422851f376020fd3ba84b52a4690a17ea328b1355090e31926cf3764ab7)))
(b 98
(b 97
(b 120
(k 0x6acd4fd20c22dfa4197f711e49ca0a399fa74a166715d9cbc44e6de78a528a9d2b1a1719)
(b 141
(k 0x444d12d539)
(k 0x1015f9aa3f9e43f6028da7227249455072fd1b23696a527ea4a2ba559cd5c9e26711495013c90f1316e45926598ce3c8e60e633b4d5724c7515d3e8e23ac9c5b91639ce4266d3ae9e57ed9)))
(b 117
(k 0x45c449b157458ce998f28aa02838bf47c934ce731310285a666882feba39c6d394d60ac9)
(b 87
(k 0x68a7ac105746e0a898f285afce92acdd2b4859a22de2fcadabc6d154dd27829069c9d2c90dd85a329ea728f9d246d0b4b5354cd253f5013a5396c9e2b7)
(k 0x272e944c7930487374c903cafe7280a368590e689925691b03ace4b746d7e67b65270adc6d6a88b744e58e5f90655b260a81))))
(b 102
(b 178
(k 0x99a8cb74151b20cbb494b3a7a6e90689977390c76e9064391649976d1)
(k 0x1ba89964970454f88fa8d6e3399208a9f46c43adc1a8b77c9926388db25a2478f6ce8158c41c61416be217074b51508183ce5054cc7a4446125d0734ec737))
(b 126
(b 82
(b 167
(k 0x2fc1dcb5ae87d88828a33678da8c51b74c13442735d5a982999a226a4fce52d4543ba2f1b5fb641075d5f88dd74c3b3a6ec9)
(k 0xbf4e41f4b7519a23cc7cdd324c14a44181e5073947d7e8b91e4ba36279826390e6496ef11163a93e5b89eadd19519fac3))
(k 0x2b71146cfd6c9ba64c9c28bc40bf2cc1533ae8d98f9fa0a2d947c5d59cdd8ba6e9f1844bca259d5b565434bd3347d371854646592c3))
(b 134
(b 82
(k 0x1e482c458747c47e7282a3622249415872dade272b7a36311825f9e4d1444ef67187446768dc5c465d2688b78fa228d95a4b41f667114251747c3f9825b8ef1b2760b57)
(k 0x4ce168b0b7248f28aa7c2dcbf828b7344289dd1f165d24987316c79214934fc9cf1088c153e1463e1265dce4b32ddd3170b72ae771649374888adcaba22bf24d0b25d3e71))
(b 82
(k 0x612152f12d41e7a3b9f2429e427b075ba724f91f444f982a8c2372d82a0e94a2add)
(k 0x10b2753941cf120ee933cdd0794fab69c9e282868984794e63f3720a8fa7a839f24149f346161dc57672928eeb71f3050cf3cb45d327))))))))
(b 162
(b 190
(b 110
(b 168
(k 0xb702cc756e3994e85d3c8132c35caa8e95a7c9a28923ac116b7f9aea1ac727)
(k 0x11f034ade5a1fcb78fa167c86badc734f32c3fe3a3b8a4addf265c9c459494750aa58ee7f91d465f21af433fd4b8fa24c1))
(k 0x5bac63925c81474c932c6e90a8fa0e8911563a3a49a0ec114b23cd2232a5b0cab425230aa84d4d1d4484665ac332cf9344bb31cc13c91f2fd193e4c932cc142cb7a92ada96a9b1d02e1))
(b 178
(b 134
(k 0x752ed2550cab40410345ab96350d4592a02b73b4cb143514e93a96e55afcc1)
(k 0x35ceac32ac246d1406ae93aa6067aca02c34955751507af83b6b2c32ae9e8911280a265f96392c7cb1abe60afea7a3eab96e16e8b92a3a52c2ae123196edd24d1f22c186928c9db0768aa543))
(b 184
(b 110
(b 82
(k 0xd28b184f9215072843962c2cf07769f32725a7ca0ec1)
(k 0xc7a263b88411214428ee8e9ae6149c892841a2f92aa0e8e89f535434947333caba48e427caa8e91f525124b97e16f7f50d5747d25474c269))
(b 134
(k 0x45afccf204b3324929665fa4e829c264d24cb2ecc12525599e6599254d7e70a2660cb470a4b1f094b4556929d2808abb44bf50ea6f9)
(b 102
(k 0x4155f4cd1f58ce125d49474b741c18749c798247a6e0e140a7ac383bb46396e252c76e9264a5168f832d5e0ed1)
(k 0x7561bb5253042276b204aac596e8ea0e09ec1d4961bb4c90b776992558385165bbb47324d86a1afa242cce1449298097ea18f2bba2648a4b1f))))
(b 110
(k 0xf9041e7a694a5a292d3ccb1428399727)
(k 0x2fec3709292669ba522889e6b8ea3b93e92a8507348b34f20444da29b92955d3741d53708c74955724d07a7aa426ebf2ac8150880cdd134965a51529495f2d9)))))
(b 146
(b 172
(b 168
(k 0xa318d2c69080a42c3a7a9ab79e52755cd14445957c0614aafe362931b485190a13ca4eed4b58699040ade6e6a9861195bcdd214c4d531dda1869e9765d0c4cb2049f1112cb1e36a9)
(b 155
(k 0x4848e68a64ef3b364692a4b706ccbd7e9b8f23495259c4449e363c96624f4f485171a5865ba84bb1294bcf2489a2b7abe11ba7d255f54942c7)
(b 165
(b 119
(k 0x21c792ecab2a549)
(k 0x2a57759d572372f11b4a69eaba5e26ebf2de226a8cb45cb72ecbf196619565dd4c5f9a2559865dd263e5b132a495a6c9662657e3c90e7711f4a9b218d763c86cc44792ac995f9a48997e3c9b2a1))
(k 0x574f288cb57f3755cc35156f4541234b4bd2a5497663c6c6c91f11193a3ed921cc78d977054944bd025598694aae88a2a32d3d59cbb0914acbc871274595a22d6e6b9525db6636f9))))
(b 168
(b 178
(b 182
(k 0x139296b7a6f01)
(b 132
(k 0xb72656f)
(b 167
(k 0x8da267a608e2409436f18469060a36ed4088a236bf2dd114ab4c59e369ba32a9)
(k 0xed26495165194e54353c6911b80a422cf1b5ad2ad31016a9468caa44f696af8d24c852cea9e91690b0c9f21da618f3d4c5014dc874455315))))
(k 0x4f502b7b0c409a64c8f2889570553c2de366190234849dda51b0d324dcf2d70c3768ed054d3e362bf2176b0d619ea222a5374e5118a937444ed2a55715b93c6e0a52e3f23))
(b 178
(b 167
(k 0x61a554313d4e586609b24ebb493aa68ac451f0a1af9b28f9a64ed1f34d8655c04548b2609424a94b0734a93e639873d285a643852d6769a54a96c9771b)
(b 165
(k 0x276de89264a934ccb13d9cadea58a9a75532913b6190e2c9426c966559764ac54292d95b9666194263b5c1871354dae519764a9b22b33732cd54a4365965f97669156c71de971f)
(k 0x46c27ab731d3776a4289a3e599ae559b219d1f3649d5f976f1)))
(b 180
(k 0x5b93e6190269c051523e4c9a688ad7053c4ab859ebaa9051b0d3daea96d317eab9ae40aa6d9829daa7c8c5bd1f48491788525876f244d34541a58663922d78095d4553d4a4c347df32f)
(k 0x61dbca131d5d0c39da3f054a5112a5213c509)))))
(b 134
(b 178
(b 167
(k 0x274bb46c80a3650a4eb73b49c96ebf3041029b18a72399665f91b2ad6f110b75493e459da6884e6968146d7e8f95ad3)
(k 0x10b10a5d8fe4e9525595a659666ba16f12dc24a8da4eb785a520a1322772764aa1adc3b93e45afdd269bf4c109f8aa165b93a8d89d2cdaf01))
(b 172
(b 186
(k 0xed2dcb50d78d9168892a22d5d2dcd73f55318be51f0bf829965a85a9456e8f9dc3a56e8e9ae930ed4f9166b8732d445aac753a56ea1)
(k 0x94c041227740aef2f54d1b1491dcea1c926a79765aa260f25b9d4b544cab3254337))
(k 0xbfced6f1b3c501052526b7404f98dcbd154cc426771f25e0f99cc6c4e6368ea333b54c475f23b9af2f7e939284526365fced3554e0b2712d93a76809f2789fa3f65f13)))
(b 126
(b 178
(b 117
(b 155
(k 0x20f3d25533252b792a8aa66ad3c47faca8892178adc40a0eb793941d217892a99a02d1098c1eba8aa72998ce5484cd428b78a7b05)
(k 0x93404273612de02aea3698a327e9112373d5151982a8c8093e5fa365ba428ca66949e2689fa52d395cd0129660a3268d0d1b17e8ca029ca36689436782a3e95))
(b 167
(k 0x1da4d9a24f839c6c9d51b0483946a2840cf4a9514ed8dadcad09b9473d2850227b4541c8b0739e8be3a917374aa3ebf)
(k 0x8da1280a54ad47c274b227d01344ed4550760a3e65aa4b70916093e459960a1c1d2a7fc6d1109ec854353e3639bb5195b8b7039ce5074192e952748b3fd7ef1)))
(b 190
(k 0x65bc53712d619063a9225ba3a273114a51f4851d78a052704f66e3aa2b3930478a3e1a982b74750307)
(k 0x88c1420b2d425214551940939095ac9ba8dc14d15bcf191c1cfd24448428e369b8ed46cb59dc160f274cd4f54c4053e61a729389ca853783a371f)))
k0)))))⟩⟩,
⟨⟨(b 157
(b 131
(b 174
(b 106
(k 0x46c33d163992654b1d394444448e8c99eb723c9725a3b8c64a863aa4cf8d9269b)
(b 123
k0
(b 126
(k 0xa6c65395baa27f03b56e7bbaa1a8ca528baa51102ba2d226396e3d845d8d118b82468e8b3d5eec1)
(k 0x94a9a8895a85b1c9ca327683bdc622b7094d46369c9da85b0c349da508ae6492207f5cadcc77b926c5))))
(b 180
(k 0x29e8fb0d17224b109b285512a52d618465231f1a51111f3b912418b6a94b56e274f54241ee1288aa5293dd8ee12e423c8d3dd865897215c4be3e5c68e5890e8d3dd170f64590643aa56ed3)
(k 0x2228ab0cb133cc764c7d170b78599a8bb5d330a5c5e866087b96ec34d4a98aa3209ab85195bbdcc7325ead3)))
(b 123
(k 0x63be59b1b3d51337d3709ec6d26639f70f2651f4bc0f560aa5ee4e9217ca12d9)
(b 111
(b 146
(b 180
(b 179
(k 0x69a7a50d348b444226d32a5164abdc34952b10a934c3a498935083eb4ca91a47320d1653d0f4be228d)
(k 0x84d0ced444d30d244850b5d35879f64e4812551124da68d18e88850c261e8fc2c18e2241911498ae1ed6107b9eabc474e49b0f5a1c461224c7b4b4a1c45daa9))
(k 0x1ef194261a47c4661a89bddead31113ca2654a2ed708cc7d2b4ddeea6a1697a12fb0694349525ac32a5da689ea25a609229d466230f))
(k 0x37dda7b89ec2519444733d50d58c3d1f36c1ce62639ea84bec4be1a25f094e47b8d9627688b4e51924c7b2c4732bc834450987887bb43b903094649ca328895e318ee84c362ed3))
(b 119
(b 146
(b 171
(k 0x23ec92748324d0b2bc26d924e95e41926a91024da166b95e1629b15ca6936578834e9ec4a64237a4d531b)
(k 0x49c450b4b4fb24261926888e67a8618515da8b25eb67db04d74d49b2a6530f076c2d1790a227c8a93ec9326d313e543446531b))
(k 0x54c24fb03b4ae39ac5113061e12699b451b425473148312d5654576a121a28b2bd17286530f699f6df))
(b 155
(k 0x186d169b7cd746c9b1866ba124d885aecc334e36e11166f8949a650a2d1323d11619924b952578f66b9b2629628497239976418932851130d370f)
(k 0x213111293fa2228711286128cb8517364c110f26d825d866aee366182edf6e144cc134dee93))))))
(b 175
(b 91
(b 159
(b 132
(k 0x6c99a8492261c7c5898684c3c1c59b171d65d9365ba32e1)
(k 0xe143cc349c2367166a1e912549d0b730c6322e2a9e97266a52d306153e1e66a062de2e948d946e4e18ed33045b244cd032ade3e94c6dc2a9))
(b 166
(b 102
(k 0x4d652a34f45b87a666fa3666b54e111749e1e1bd8a8d90b425c2339ee75b1c328ee60912b7)
(k 0x10f304b74cceb46c133b8b7d1b5bb6cd34549384cd6e9ca528bb7d427b9b662b0c142d534cf2b91296e9a6cd))
(b 160
(k 0x30e2ad52a435cc36299a6da6f27060ae5aa699530f0d72a56e63986127619cced31ca9669731b)
(b 155
(k 0x2a69f1b425c2999bf0b34c84c5c060a2dc2eb424df3351b10d5bb64c385a2f271be252d935446dae549229eb8509859870f)
(k 0xb1274a945cc302a64ee18d93a629d66f986c7047e36d74550b66b546f98a5499a6ea12094b1d6261b548b2e61eff)))))
(b 79
(b 131
(b 117
(k 0x9ba4ef53dc245f22a53d7aa6ed30f58fa366b9fe7bb34335ea87887cc64e6f8f303)
(b 102
(k 0x26b0f62a6c629fe849da7c9ae7aa5c9116c8d9da7f9825c83bc3d5d4cd1b819c2a308fac527bc9ae8b9c22069397ce135ea23d67a6d887c2d271c2f54351706fc7e6a868b7033e4eeb7)
(k 0x769b64a06b1304b90f742e1e4aa3e6da067ab15172165892ae10d758b34d3)))
(b 155
(k 0x236bac2cbb56421ec928cc76b9b68197266a2f09070a2e36869ea6290221f2708d8db84f56b97269a060a98dc0d093151737db6b7)
(b 111
(b 171
(k 0x216f56c93a81aa427b0f3e636939ead712781b6cc3)
(k 0x4344f1dcf52e4435ae7a9a68198649c7a9f2d924e6baa2e1a498cdb21e1c349544f73e4f56ba06207275251b6d986699cc1c295858f96b97281986a3))
(k 0x87b5ea285c24d9374c134cc3080b869281881b84d72747330e72152df384cd49cd33dcd73fc152e1484d38d8c56fbe4c394894aa49d3141cdc30143cff3ac1babb2bd273ad530330e12c736ca3))))
(b 85
(b 131
(k 0x2bd1f8db34ed3150f162ff385170d743d1f6299a8d9c269bdc4e6526ea66938ad2a4b72e6366d9bf03058b5e365ca2e93aa299a16f5)
(b 111
(k 0x7387b84f71da7a8f30b275031a6b937c454f93dced8d8df4e4ed818a498cd326ceb7aaa43de6e0b139d24ed8d8892a5ead7)
(k 0x2a4a322c579899aed34c63474f9374730a35893220664c6d9a62a668f92a1131b3b4f73d5ae5c9a6c7)))
(b 131
(k 0xfb512d876318f718cf543c3196d1ec312a16cf735d0b34d9aaf07ba66c16992a6b9c21278dbe4f740d9a58a8c13c95589829b)
(b 119
(k 0x2a454a1225213c0d1b2054639b751f1278da163d50322d3d42ced1097a9f26e916aea5b2954b8445c373ac5728dc27bb5cc3)
(k 0x23613ae15d95a6889d2a58a8b9826c9a69b0e1849626b9726198a8199a69a8caf))))))
(b 91
(b 187
(b 155
(b 174
(k 0xa36398b0b4b4d9244d325a629a6579ea1a6571bd1b37d8ea918a6998250922b90b27b9ea8198a4e9ae4895256ca940c63c2cd71fc9b4b5c2c3)
(k 0x4851b6b9eee1364f53fd130cd8a98e46ceb31e166c9eb27434df11349d1b6198e6683164e97a6ec3335fe4a97286b4c93863aa49d2bcb934e36c09eb03))
(b 159
(b 185
(b 162
(k 0x3b67ac4c518a106a963942dd30cc10a5d7d82a3a36638b1b0cc746d1f4666a40d4f57c8751e86e1)
(k 0x4d99b4354a3262982e14cc30d9a8998ad70e154986d3054b0dc25ca326c8adaa4d96086cb5d9f0f))
(k 0x89b651f45d0349ce11157095efb0b96e986d323e5d9ba4e59a57912489425c9325488fa2ed742ce949caf2e5b2619a62ed274d4a721c9b18e9a8a94da92c3465c31b))
(b 119
(b 162
(k 0x2c2dd2a50b304df50c9b057c0986398e1459096b82baa50b4d49520d1b6e832c759eaec94305c26f99ed1)
(k 0x186df049d32d713954a5ee1284b147e366fbe41092bb75524e99e61851e3a41aa5be19edd34d0b1f245a4e67aa4b930ca18d9a3033a443d0349cc354854c3da6f7))
(b 123
(k 0xa935c7c95245a428592a75b64db3a4b90939231b7c9527fb345d99a5c82f9ed52579a24dc0c1f26eac4918da5e818f26f952fb)
(k 0x8acc4df2bc8ba4e62be49b099bacb9045a8d8261c3ccd92842b34a92bc9b8dc0c30ccd93a3624f212c61e1219ab0d1949caf26da6f7)))))
(b 181
(b 159
(k 0x1531f3ecd710f6b98e4599a939a6b12e4669f667c5c206cd364fbb8867b5ccd589a65c8a931ccf35cb7364bb2e62f1b1d266a36548cd698c73753d465f61197d9231f36517335aef7)
(k 0xd740d0915cd14349d4c5210be31a7a84a06c7090be6364e9fe1b3172a44c5b666952b1819eecf21e979f213d2c58f1b43cad304c534caf2e6069085cc3ccd34deed5))
(b 159
(b 180
(k 0x47d0f58b5cb2b74b92a4d530c43daad322a254a935c8ca1e6bc7cd945d6e6391f45d86e10a97097219ae12e67a8a892b8539619b303)
(k 0x43e3f3d594d71c29ebec819473861e43ce18b91a6bb0ced42d1518610fa3a4ec3385152e5a66e8524e715594c3494c73750f7d9d26c90f355aef7))
(b 155
(k 0x315aa70c550d29275a426fc2c2ddb6669d703)
(b 131
(k 0xb1bcc3c2374143d17929628cc0d2f0b131e364d9ae939d60598b98ac3244e9304c72c4e133642f7)
(k 0x116fb2a4d734422dc239a1e6bbdc9d3ac43dbe85a369e93a7b9d2c708cac636748226368b4c606759fecf))))))
(b 181
(b 79
(b 131
(k 0x43d27628cd699beff06eccceb33d52116c7284d387863c264f03136f50a9589ea669d2272b1205274bca138606c92dc668b125a5ca5293a727c9eaa93860674c6c24572669a6f7)
(b 123
(k 0x47dea45df2939d6d9335093fcdb2366496225add46d31549ea879be6cc0c81a5a8da925ca3e579f2479eafb)
(k 0x2e636152c52eca14d916f50fb41a727f846d77033ee129888d9eee143d093fc2a61270a36458b66988322dbf0324257b0252d0f37cffa8817cc789584af3451684bee52c736ca3)))
(b 159
(k 0x1a65398e531f69c9365ba32632e42a56e83162cf11b859ae5c9a6d5)
(k 0xe911b7d85cb74df43ce93dc1e616a8a4e6fbee52c73fc3ecdf2bd625c9fe549b2cf1396299a909f28d899d050f49c116dd49d9275ca45c95245ce42b59a549295c96f1b81863b34d32e5eed5)))
(b 119
(b 162
(k 0x989f301101204f215b0345a4e6bb84d310343e4aa19ee9787cc0cd38d851c6ce11cc838099edd)
(k 0x1036f93a409326bc2c43dae80a066fb1440c858d8809f31b6b8c2cd11b3e6167a897c6d0f809ee81b84d3))
(k 0x1a63fb845498a66972ed2ecaf3748f9f666962cf3e449dfe7b846d9aaf2c51f315f2182b934ca92c4a133caf879c21531f374df1726995f0f056b25163d93667c6e06d5)))))),
(b 157
(b 123
(b 91
(b 159
(k 0x87a52a6a83094552113f90a7a468e69daca8ab840fb358ec8db0a7e94a831d)
(k 0x1d2b70969ecab9484da744b17c7b44c12d569c9ae13611cc589c29591289a0e7da1a818e74112217c7119c658ce6ba126b5596e8e9061227d26c831c53b162899accd53cb73a53b21))
(b 121
(k 0x26cab3851d4147305f4892a428e2282f5448e72b20c1c53a908ba1ec6713d55a0a6f17473589f4e90f67a8ee259067486755a84246c2868b14bd1340e0a71a724745d504a9aae426b)
(b 111
(k 0x1ed0308ebd4f643ac4733a4a10e627439244953590eab018e3a8d12dea4e9d250956898e6a5)
(b 106
(b 181
(k 0x9b4e9bc244c66b11a2353a81a520a73f26d611adea7b)
(k 0x33d0521252908bad046f21ca1828fb45095aae262e9c6909acf5019cfa388e5563b82446ba091a2c8e448a94f6394f512b7a9caa084663cf42467e95a5e72a266b9acdf09))
(k 0x2cc44cde992a42ad0344e0a90a523d91a5284a57689c0e3a1ecb925499485130a092c6f3592a89aac8d84a242650344d093594a0b28321c2c2875d9ac9b1f47b8e9429d)))))
(b 147
(k 0xa93cc3cd135ca4cb3284cd23a9d3ec479e64c4911657606b55c2459515316399ab10b184a621e693264a52a5768e99ae10955590698a3a35831d568e926a93ce42cb)
(b 171
(b 111
(k 0x24c6b44d7115132dca12a8f36c5d44d2635a0cb111e418a894c286a26fa0dca388979523935aac4fd51b689638849d5d3b475e62828f295b721)
(b 119
(k 0xd6ab27c8d34ca537c951ca3d932909e61ac3929521234f325556891526fa26909e6cb12b6f936549e69083d9bd054bc9123556b1)
(k 0xcd08920cf354552668e52a52f2355312258b7c933cd9670aacd3)))
(k 0x44ccb0c6559d20c6a548672b7052c0cab033558e690b2e527096ec724c14a635b8632ec2948390ae25dade7239818ccb63c76520b1234711ce72bb5a420d6ea921e5bb6d26f5))))
(b 121
(b 159
(b 181
(b 123
(b 134
(k 0x2240cca61d936358f631aa49303b368d6498c69116e48a7485)
(k 0x1c6829ac63244a14ac2850e37936388f646d2c85274285c6829372124c2a4d648a56e50de3883592622aa4b3255124684393c6d1ed42fb))
(k 0x354933746b1ca70a6cd90c7378d60a1b94b6a91bdaa82dc4246723ed2b2844b22daa829b249c3422daa2850b7191a82c84b7))
(b 172
(k 0x14148463242a4ca50d24c1433167a42b729290a530f1b294833d63414a6ca86a4305)
(b 199
(k 0xc69b33c934adca29ecf435f69140c1b365678c649a42b71233660e729f6908545aa49b961ae1156718fb40d4b67a1b05)
(k 0x4962e934255140d390e586a422ea0684898b8cdd40ce9365274d14d95a43294147285d2450f92aa270a0a0d981b3e622a4b712c9b24e7233c934165365))))
(b 167
(b 103
(k 0x112cf048d539bb2aa666e52424cf5c529819bc8d1524a8d658aa293cbc424cf1ae0671a93411ba9ea52a48d6a09b30b)
(b 152
(k 0x2859e54cbc20dba5ba1626c8d51812d0ea145d9f652164194646ca418d465bb12b895266a531d)
(k 0xde518b896e9d41c0ce31737d9328990a0de8e896892149b20e7a6c94213d25c0d29504634eb3d215250d)))
(b 171
(b 158
(k 0x85aad1f3551724c1f616978f68bae27492249a7c9eacab1aaa49ae24a9d2162e52e49542db2b71229b8b2a7499255718bb5c4d9061ed2126cfa5b9267481065f4eaddb224c9b17c7b1f67b1d)
(k 0x8eadc475316789106f6393655ac4a197a266e96eff48571505511425899e5185cd5250a1f5137d6133dca2dc9d2adb231c5b1b250a0c1f5ca509b2ab071419425895233b3e7b03))
(b 183
(b 158
(k 0x45cb8a9e70cbd3d0e1548e25899a4193b0b364b707d558ee4f9164d98e419260d70d055859f6728bb4f070a7e173d6a9b25bd04319c62488711c8310ba699a7d2248d107d09273d585aa5b9b31d)
(k 0x25ed54751712c19e4b42d2920c9355a3a12c53512418e24ab3c38c2caba1625b1d48dc2a92344759e2ea4655a56a0a523891a2af1d85a85aafb))
(b 181
(b 131
(k 0x5453da0a5e74ac2f352d0f44c52662678d6baa26ff1139caa22a5ca175b8cc5510cfbad067a94c0c4aea20b6334a44b24e6206f58a6c8b19971b1a9e93e459ae82fb)
(k 0x20ca8850963033fcfb175819fe7dcf5794a662a09c6cf5250d3a4c7))
(k 0x3ec6b9629892b048d448b359424fd05f689b54e93fd39))))))
(b 181
(b 91
(b 159
(b 123
(b 187
(k 0x3ec9b13d7290e909f683)
(k 0x9b20cd51319f8ec555ca95a631512125a569f92112c764e83b6c91a47b8c599222e4b30891b9b44f1d90a43d3a20f472649d396aa47870c1d034c4914252120692da67e2ca8f38d1b3d))
(k 0x40cc248aaa46a0c20dba909ca27a90c8c42b95e6cd4a40c28348441a3cb1365521f6834fc7d3a4d923c7da350d79ae40f38bce48db291ec49168a89ec2d8949e52bb))
(b 131
(k 0x489ad363eac481cc4919ff21030a54b3215e62ce064c9ca48b34d3041c0d134350722e822d8244fb679d26d96e6223d3f264e941e42b9)
(k 0x9fc85725b93a4c9465dbccff3ed030891c4e151a124da524196e3fc6b394991a47116444cd694c0d3a0e2ff2a507384cd26451a12b0a8294a27030b32a66290bed1ecf)))
(b 97
(b 131
(b 112
(k 0x15141d033ec4849612d06a49d2868de0cd9cd45614844b07d59d04d6f3)
(k 0x1f53a72932428e24abcc35c0c79a067d9ca3183436d25c8e42b7122748993952179890c8d4118ce57d89cdc4a92146f25e06c7))
(k 0x4cba4b910974a42b726c28e0a86a06c718ee3))
(b 85
(b 123
(b 159
(k 0x1c4992cc4896689284225329d031a94a95ba0a708a55384c9626313d516a84b4ed54245722cc91275633f09141859589c24494e3e9424793a71a344793b29)
(k 0x2430b23c4c5216a96eff06d639729896e47bec2dcb88f73d27515988d66d8c631e5225c0c27aa9d85514b52b4fd295160705))
(b 131
(k 0xf3264a51f6469e64c82ca96067fb1c3cd0b90a921067152adc3fd526da422a5217d890aa48312dea1ea832dcd74849111e419123892de6b9)
(k 0x9d046972f541adc8b4a4484c6a49463d4d329c2cac48322652c714e1858e709664e99ae3)))
(b 112
(k 0xf541c2521414a31f611e89424a72c5e641a0ae340c35a06899f606b4cbd4971f47123562cf)
(b 94
(k 0x18d76a326c3a61271b1c588599ac4f476359cab1235ea8991e27ab1394d944c9d4a606cf)
(k 0x33deab731c1072963894aeca344cb767c0c9d38c7a9c63fc4693a1d8c64f48d72a52f51259e638bb131b2a7e8991a6d81da249d2367a94b3e06b1))))))
(b 187
(b 91
(k 0xb32167ac484b351751cd303e8b2d51cc8f67bed0b19e41c0c0dadb5893a5991a40c4b679524d8a9424d32ecb33749d49c42dba72b350613d26c8367c252734cdd0ddaa9a693aed22f5)
(b 103
(b 167
(k 0x6cc0d272ed4544c5da745956d25a8a43844a8acf2a44337c9b37a16b11125888d1c4df264915d9b64194259972dd)
(k 0x9637a427f94ad5274e940c43dca67c250b3743949d2c6125d848c3d2b2e5baf5))
(k 0x25b54fb42d1540c33e1e49dba5cbd425674b74a76397614595c0c9d3a4f56797305)))
(b 199
(b 97
(k 0x2ca161232f334b131e1a89b54b70cd2c556244e32acb72c57309364484b745d2305579a4292ae4b36a8e6fb0a93ecaa5990a3ea0a2ae12499b303)
(b 167
(k 0xcf40c1adf64f6129da26a2ada63831d25ba3f16da4ad281a26219625456d8490316c67096819ad9f6506b8193aa49067190384a8a38dba6f)
(b 159
(k 0x359072b01ad9ee5364cd849ba5da4413d335ca6b679664da625d906719ba46b844f4e6338f6458c6534633588b4f4db40c9ec2506b7)
(b 166
(k 0xfb5ba26395c2aab54a88b94acc7335ca98818e8d54b94b9106d99e9bb09)
(b 162
(k 0xd78ab3c06b6bb3e2a1af155c827485514956ed537513)
(k 0x435156798ee135cb70cd859226b9725bb55130cd2e4d64a9ba5882559b0b13266b9485235c26c86b08920c7f3d2348f0763590649d956f09))))))
(b 171
(b 123
(k 0x395e6e118cf535d0f12f709d281d445b8ce4886b40c931bcf5709af3d)
(k 0x8940c9e93f172c4589ea35a441ad3a6f80e30b70bcd2258b34d90df42e7a12b0b1c4b11acc6a8adc97a0646889244b124de6b9))
(k 0x1f6d524d5120e13f97ae4c72dca57f84bd72d538545295f689a7633d4f41d3b38cdd31ce985c85030e36386dd25214f56e35a161b667a4d553848398a1af5)))))))⟩,
⟨(b 106
(b 119
(b 80
(b 90
(k 0x47424e3a85a52f55052b4550539ceb26a474939195678a9efb37c48eaeb9832e732f48d47cb8abc8d6b4bd124ad474e69e4d52f3c63eff)
(b 97
(k 0x40c2ad3940a06a09ce3181c9546542d0313c22d965d395216aaa493)
(k 0x84b2c127373b96621c931bc71264da318ba242cb1dcf12ac6f54b8439d66318fe2ace1414e750535394eb32cda4b078b54cf4d4733d8c61cd09355ce29acf2541c8dea918d5667)))
(b 98
(k 0x18421c932793e16e7093d05409565523424dca659e23d9563c51d678812ae0a6d)
(b 188
(k 0x5d1148d394711667aa528e8e2424fb729b42edce789965593e378ab1bce25523a308ba488b72451a75a0627c91385024702a5025d2345514848bfcf53ed2940e9e252fb40d0f388f1395032063e35)
(b 197
(b 53
(k 0x8ed1c6f32aa41ccce5b8ba9521c8d11d7da0e7fa0a469d6399b47593e8112110535475febf9f675a3e91)
(k 0xca7b1fc4b1c4eb33ca32cd1f0951c5525983c63b9b3acab3691a67032aa4ee23a87234da0978f24d3b38867aa42adfc6147d02b70f53fc82165aebfd0b3ae9e1e29abfe3e91))
(k 0x36a7e1341272e74341030954bc48d1f7290da6a89281932468c20dea921cb71fc8d32c74859ce94865bce3a4343f42473235e291)))))
(b 111
(b 91
(k 0x6504fdeb07759ca9c87f1b49e99c712859f1d04e98c4f5951d4548f5d8f534c48e3247c1ce5908e6e707aced5d8c8654653b3d432c1e42032cee4240a56351c4a119c73165338e63fc659ef1)
(b 126
(k 0x12cf518c9f4254141411d078c8e67a9fe82a12e7)
(b 98
(k 0x1b4fe1f8ce3b8e6e70ba39919369aa7d9669f33c19e816b90933cda07e21a048d11ca314c6123d3acb)
(b 77
(k 0x3ae134102763eeb848f547d074e4072067aa0e2ad059ecb2821759e47a627a8e66aa6af108e39a12e7)
(k 0x103358cb9d1d11ef111e40b2c8ca1c2e83999ecb39c874a89f21ce2232651ccb34486cb2c9f39d023f)))))
(b 123
(b 91
(b 157
(k 0x879f4991c45d2a51913210a766d09a13c5d36966328fe23b57284aad71cc2762e9bcda1f9023f89dd343f3b8e69129aa09569da3a9ca0646887c653d51d4540d1d4ed39328e667)
(b 181
(k 0x37ca4651139893c949521088740d3a2530321ce536b841ad6640ca7394873692c1950e4e8fe72b5c1d94e1b8fe911ea2786a6ca5681942729b667)
(k 0x3ed034acd72ca379b66bd04819662071904ee25195b496f5205c21fc6d12b368fef51c5ae5489ec24fb174ff488e64c45961239a829dbd48121c9d37d131574ee7aa6ab6b9a2692a3e95c0dd729)))
(b 147
(k 0x154f516d2590f0a1b69b2a7a7af54e4eb3ccf694c74df3fd054540dae1abada8aa0aab2ca898ce2ae6f435157090209c99f367b234910fe3af1)
(b 98
(k 0x409c49d1dc671ec6d50422a5ea08ba40bc4204a355d072a82525f6ba047736a1e3ac710777aa064b4eb2c708d719d0b204da878e6ab)
(b 168
(k 0x1154143684ecc54122d0512c6d759035dd057090b2046d505436bb2c3b9410fc811c5ae3ebc4458f6258e14ea7a0ca871fc6712c9d131b29ec22c967d1c47f1d)
(k 0x4b3ebad3a6b9c2282f548b2c42505a0a1e8aa06f12060da799f5054acff40d9628284a569143d0519de31f)))))
(b 121
(b 126
(k 0x10940c1be1e94a32f53eca306f51a4305)
(b 98
(k 0x12d571850709e06f6aa8c205ea8b2a8eed727c6b9468793e829d655a126d1d61464b828a68e9ce6a86f1347117c6123d4155c136caabc15ae9d)
(k 0x122f54e5033850535c0969d7a87a9bce73fd2f4150b48c7c0fdea8282eb9c7f4147310537a2e323b8da4e854ddc9d848448fc3e8ca9f22c731b49d6a94707)))
(k 0x12903f34e0a7a9c28ea5248b9c733c4ab1397f9c2838860919ec751921e599ae3f887cf4d953d2b4ed22699c3297aa4c26aff464f555821e62f53ee524853113949a441fd1e49b85e275a0ae3)))))
(b 111
(b 91
(b 157
(k 0x1ea2740cec73a552e5176128309d849429cb3cbb23d5d0c2c250689922ae89da5513679f65dc648488cb840cb4b5492b093ecf53feae8982ea84819d8536aea90baa13ee0f21)
(b 151
(b 183
(k 0x9ea1d4748ce54247acec9ea322d6a9a694307)
(k 0x8ab0aae91541d03b48d98489190f073cce506554c0c918c96c285079ca3a7a872aa46ca748140ca184813ecaf50ec2a476878ca0c5993a8e8e246922bb))
(b 181
(k 0x8f2cc9d28454943034542aeff4ecc79e93f213a4aba7675a424aa8e918abc0dcb090275b2cf27a128a9769ca423184e93cbb06154baca14842a50e3f8cecf2367af5)
(b 121
(b 183
(k 0x42c535f64e9eb571eb3b07ad3552348ca698c24293a8c92b07)
(k 0x4c5b2cfb2a72f5074a0d3a199ea488b65082053a3690b651a4e5174712459f0909ec1ee2a084eee33d0a92791e3992a43d959e283073d5d719))
(k 0x81accb67592b19)))))
(b 121
(b 98
(k 0xd71923c13a47418b6464d66784eb3cee8d2122e829b9e328ea822066d1549d12d9e419a43ac533ed058c83edb28297c4f418b609ee71fd055187aa0682b64dd0dafb1ad9e81)
(k 0x3ecf501ac1d067aa041a5228380fd191a9d26cc1c20e610fc49419dc69408e29d1742063282a121a58e6788e9a51911934a72309750b28d091358ca429c83bd04874859e84a060ea9))
(b 98
(k 0x73c847302ea3cda349b21b5028290a1e371242aeaca9a9bae7298a0c0d353ecf1624eb39c6433019eaef141e4289a06399d70920e4d6062a9ca84883cd5e2d5)
(k 0x2052ad34e50926a8ca12a08c6102fb4e52f4251322690a327d9c25d3660ea9))))
(b 113
(b 91
(k 0x94b847d1746920cd335c95070c1d033c4eb5984752959b84da991c48d20439cd93ad02709c669a1e349ae1eb3b38ce29d09939e1689a1a7f8739c69d789f691)
(k 0x9490e67896378c71d4650528ce307f71bc49104b828ce8e9227a9c28588e9c2a319c59a2651a0e0ee70814663e549222a58e21aa6a2a94adaa2b847aa9a4cb750529dc6ab))
(b 108
(b 91
(b 123
(k 0xd73849110949db20e6a14ed3d81854e1e2eb848335d271a5f67f92290ca41326b6a899144fb1a49132942252e14793a1b3294fe071d22ea5a7a6aa065092240ca124521475f6f1)
(k 0x10978b8478a763860ee7107789ea71a42558175c2558896bd5d0727dcefb09dc0dea83a32909c6d90e94a89e9d278a54c26e9c2448fa489421e2d54750d2ac7895643a0729485f6c7))
(k 0x24e0fe4b23cdd3646f709aacf40cd30836e90ee730c1750748491264856a9c69f109428d6719f63ec670a99b51254b841bd2a91678184de953852121c244dea0b758eab))
(b 117
(b 103
(b 171
(k 0x1c72112f1a47287a2ea11e2898d73865ea0a743690a4e833a4d52276934883c6da3939d0345d42e50834e8ce6b9228595279a0ed9)
(k 0x358a71ca659b2a6a4deb691ce40c40d8e48a768fa7ae54842760649b65eb29067499227393e6ba2719126484d93ed0b44d297094ee3))
(b 102
(b 91
(k 0x2dc653902aa7d9694c840ce121e25590a72c7035c345b20de2e33ac4859633886b2c94c85c21f72940ce5758b29f66cca506f508ca7eba0aeb84bb5720e9f3a642e7)
(k 0xe13c43d54139d21204a342cd370b2ce33ac83021a4319425ce1417d8e50b3949087db2cf14d60e72975aa2265d42dc69f))
(k 0x1132db9c9d126d938d4b28d2f34cfb)))
(b 102
(b 91
(k 0x41cf56a8e28333c33aaceb032b9483032041f638a0daa55dfc3edaa2ea061f747244ca55d3c7d845155ca26833204ba4acac3c5ca7593e48ba43955627902394baa1)
(b 121
(k 0x73bd521033819f648a269ea42828ff3d5af29113108e56b92290c2485a3a8983e89c7b0e5ca4a8a791c7d3a5033d4a116cbad50478e84148e63408fe0fa81194dea3)
(k 0x3849544c41866112e70f141b54424fa3fb85ca4aaaca3174a705d71a7273810e06e58483ba3a3911d13b952144c4f242899132394281975aa9f)))
(k 0x1226d20435cdae527d211051549f204853f8e6309220e73f926fb424e10e33f8de82b74cf36a8495))))))),
(b 91
(b 125
(b 114
(b 162
(k 0x3ca3e5a2b923191298d896c0d1b2372960632dd0c647a5e5082da3d124dcf2d7)
(k 0x47bcc813f4e945c4bdfa889fe7ba7293a4274b7485a06ef10b6c8bcc452d4e513799a6039a85ae939d2d934dfa0716ca848d1549d4ec89206071b))
(k 0x859ba42dbe69a7e78a66908652048f1cdf674b14819f6c335d1b0716ca063c87ec0cd77d9de5092274986b9))
(b 155
(b 166
(k 0xa15e9731b6052727a2d906b2aaa37c2539)
(b 134
(k 0x1de94c2cf7465173f43f4b942dae54922142d74849b254915ec6c9d)
(b 146
(k 0xd2c32c2859467b9551bc5b25d87150c37ba2a56962222f742d6520d495ec6c9eaa68582457b3d59636669274f497285655558709)
(k 0x12942c9136cdf3f4ff4248aa4e6f9de9b9fe84b351b23626ec502dc448f4daf4ad335ae4ebcd17))))
(b 160
(b 75
(k 0xb111966becdd4fcf340cef46cad304d33648aa7a81a3e9ca9294a261dedd889fe7eb142a72d4ddf6464d7364fd40e368b9ba1366f4ed394441aed25b25e2abd)
(b 95
(k 0x7db5d0345440d219a902699f674adcad3047d82db5d022d31547525465297482516cd33ec6f47af43c8b63cc91384d32a642c3)
(b 175
(k 0x34cdd1f51549cd730ccd3bcbd032b16525e98691)
(k 0x1fb1b23cc34f50320c40df68d97a47c647da2a93862bed1b2f52e2d91b7ed843a62a8d986236fd454c348a07391f63e982699728d97a1d2bd2e4c14552325))))
(b 175
(b 90
(k 0xc52f5614dc812744ea52ff30c0d739c6d7a548bd619625c99a4e982f3)
(k 0x69a12f130d1b18a8d9a6142c54e4b12ddbf0308f40d52609a60f303484f334c735b8205aef33c5290b896e169a95240c0d7a08179b5d869b))
(k 0x7dac50321489244f3364d3424ad1c285805a5b479a48934df66c89ecb569425394a606bd0a97d99a6b93a7f87da849d4253d54c232fb9393a9ca2b03629d25c8a1525210e6fd0e2549a6c32e636a5)))))
(b 95
(b 126
(b 117
(k 0xf729c5490c253944473)
(k 0x45537025d4df6889fe80a128f1195e9cc831115b9f684952999392c5192a4a5304b73162b03070c04fb32cc940d521bd62418e60817b9c315424ff5eca4455ee8ea125b9526098ae9))
(b 175
(b 117
(k 0x76af499244a137d03)
(b 114
(k 0x454386a639ca5394648da7284a163150b4bc6394c84448d6508e636cd7204369cc9a6f1da8481e35d79c6509486362265225b7136d154a6065b)
(k 0x2a41b56254c0c911e499224f3115709be9c92277b04d109bbb5b23cc9aa7aed285398d8c6848e624e6fa84792c4a981adc1e6d74066e77ac28495212239c9ce1216522badf214a942606c5)))
(b 98
(b 166
(k 0x4b6168ac04e664d644b4df30e2b390abb860217ae18dca4249be8a9de93a724d4c92c4cb10ba7a7abd2a6371917a4a6369c986ed24a96b0a1cd854e4de25e54b250709)
(b 162
(k 0xd11cd0909bb14a930e169aa2f010735e986848431ce52419d32f47c28ea7a7a569528fa3ccb8c96239992619071b)
(k 0xef18694a629ea6eed20cff11b7098a8fc24e912730d376b829a2a858868f1cc8317b293a5b226b1b25b0b45d1526285a568bca5c301)))
(b 182
(k 0x8cc6c7320c5b4248d89ab84914e63239a12b730cd1121455ee6f9529c922c5)
(b 189
(b 70
(b 114
(k 0x70a3e5e8bc550b2526ca2e419d3014244ddc238652748205ae97c6636fb2723990676a7a0932920d3d4e4ed97a122e343858709a27bc6525405393b509a9c0cff)
(k 0x70b04733cd0940ced1c29c8e1769f6848e6b7344243093b51b70b0c8315d455c2779be6b9fec5))
(b 84
(k 0x30d033ccd911b9095a61aa48326425e5b218a6419323983b40c473652f206731fcc32e884bccd940d02bd0e17da268aa027f90945606c5)
(k 0x20639906c9364431dab705490e52479027696e4883c96ce6c5)))
(k 0x40d92e10858a9aec5244c1040c0c8f4062a619d28b9e620d21849febd))))))
(b 83
(b 112
(k 0x3dd016ba3cfb344849b3033a4d30695e932549a62a7033f50b284a911669952a521db31b)
(b 114
(b 126
(k 0x4bc1d686a4a3239a7af707394a060bb6f3863674a426c9e2d1)
(b 98
(k 0xe71b236237033650b3bcd73490946c46dc284c2cfd314e6ed3ec7da6e3ec75478fb8186cb844d225038db44e91f67ea127f9277490b46c979b68d9c24d18a2ec9e06c9)
(b 84
(k 0x6cc0c8f524465ee6c9fa819cd3b3a446dc29b8ae25b1946d158193a0bb031bd1d3f50174b244651b7da26d1)
(k 0x2a5373b5173256f0ed8ca029ea127fa268bca47bba41f72f70902859fa26a2f1b27209684dd5254e5929484268edb76a0268919859fb03))))
(b 125
k0
(b 118
(k 0x1271f5154e4143031a553013b41e5f6549d26b93a509a6a50a99393a40a6e749a607f93c0d0b205373a542c9)
(k 0x1f6f746c49cf228636819bea527450a36236692a5c23c93279834b34fb204a912784a2a8da72408dd2a5271e65aa18193ac9)))))
(b 99
(b 120
(k 0x19a6295244ab4c11f41bd6254a7662a0290a1618b1535cf3889d27720670982d3)
(b 100
(b 126
(k 0x384405865c9627d3342322414d024e8e6771293de0281a668da127fa3e46df68f)
(k 0x47b0ca92dc49e3692a023a9fe609dc1de3666925629871f07d23848902d92c4a93b92a2a58224f152a4d72758a6199b110716c9f6b9))
(b 90
(k 0xc347d5223a1476a3e66a763a9827f9dc49dee7fa36d308dbcc927fae408f1542d195856e6ba52669520f794c55825c98711)
(b 80
(k 0x20276a76b719a8547c0eeb13356e2c582409871122a13760c5602749f6669fad3152698f77d99ab9)
(k 0x334774b4c10454ee856298258bdcd310158847bb4549dc5b3f4d35b869c44e13ed82236d934cfb3357287)))))
(b 111
(b 155
(b 166
(k 0x8dc058505497adb8dcd539424fd)
(b 180
(k 0x509e6bd2a4b112f16e5a234474d45b889492df21465154b53550b84fd0d73dc4788a3252a424d52d525152e60213da7c4501465158581cd43474ed2742dfad9)
(k 0x79c445e93a938b60d29d7099a5094a399bf5305b8aa0249d019a9014bca531643373f41f64e349be8b9092850b709fac3)))
(b 165
(b 163
(k 0x4b5f693e443ee3685a6f4934d13)
(k 0x1431720623a4244d2145cd329ce45b16196829c452d3a491908b6818e70904bcfb212445b8490b46c8706bb663674a94c64bd090d76ca6b1b1a66cc5c9ba3696c2ce749))
(b 175
(k 0x52c844321c2391958452d263616cf781986631215489c91d4916d2135d4a11f391ee799031b4894c6294a2d92211f8dbdd0b3fe9273)
(k 0x3994224913194250b2a4d94e44d4871cd398cc0c24e9cc7d0b285b27dbf48a86cc54a669a061f5395752147cd325a6ca1e322da9213935db31b3edfa4b47d8b6939de6bc6477236fd34ce6f7))))
(b 155
(b 112
(k 0x35c1fb476ca169b92258a071b30cef)
(k 0x22256b24df2a45b364405c2c1344850a4a84ad70b0c25ee1038b66368a9a517969150d72050b79c6cc340cef8889aa92e13f5474441496c95cc370c2cef3fd1345c28edb8dc0d42bd))
(b 163
(k 0x96ac5971b3343edae3ed7a6098666a4e39bdcd31254499a4b52581a72799a6c9011f314ad42d72a5f66c91b81a2701)
(b 179
(k 0x7db04a7250509cc653a5f65944947370cb4df81a7269b2446ca11cc8140df6568a9a25035c982d1078bcd7a779726ea4e6fc4481962669826981bce72d16d491af114848d9b2d35e972f7)
(b 187
(b 59
(k 0xdf81c95213bcf11b28f925698b65ca92f73fc384c17b972779e27fa5e85c44236a9a85119a8b6142b12f4a93652f90825ebd6b9521f16c216bd2943e61b869301)
(k 0x11d627d2b4bd0a12248f5e9a660b444048e928de68829622f7324873450b3fcae97301bc91114e68c04ffa498c26311378bd1bcad34c765387dc2d1b1bc6090a88c069273))
(k 0x237252a611ebd30e37110b90f97a379d30105ec6e227f9f611b6b8debd334e98098673222818d65ca0261847c469246d1540d013984551ef719b013a4ff1725e9bf0330ca739))))))))))⟩⟩⟩,
⟨⟨⟨(b 115
(b 168
(b 118
(b 200
(k 0x56a3c9327c1fa8f5593e8507556956953049b8aa188ba648894653742892a5)
(k 0x28411eb7509134c52b4d536859fa49841c0c8f52896c0d174d53eed2ac2f5423e8da3c8935296a4a8b0d2d1f4dce94f495449832f))
(b 110
(k 0x9b2b49f34c2c46d6e4f95a8e98281a5e2b4b785a0446c8b30a3a85a5e4f89a9dc79214ab5ba941a54a27aad0a556d0cfd4162e28f2d4dced49d238583c56f2d3f51525b0597a3a75)
(b 158
k0
(b 98
(k 0x52a0a3aad68ea247914a34a370b47c16e7752a169598226f0b1dca33acbc116366096e569194b4b72b5318590a21695bb53157535455573f5173a830adc9f0613ccad4b03)
(k 0x2870b4bc1d55a4293644c0c95)))))
(b 98
(b 180
(b 166
(k 0x9ad8d6f41413f3182d74283058aa627ea4b1f1e256a329a840a82b4a2d6b295279586b6a67d4be0b2d)
(b 106
(k 0x8728cb71b55d0b71de92258ce238de7eaba9592f82a2cb3)
(k 0x53d1d185155742d62eaea5682a928147ca388ed3e2e8aa3e14f5ea2b5311349305634acfd25b5d97a468d25e558c2afaa68591778882a246157646a5)))
(b 190
(b 213
(k 0xad3a54740d1548c4de8e51e070b08d8c98a588ea3ca4685a072b)
(b 83
(k 0x81cb440cd2959fe55dbd0b2543fe8e4ac9c9b9d291a1695c547508fa9a068fa929f9aa4a83ad2616bd)
(k 0x77aad0342c235de85962528f281dbc1de928ba067ea6b270338e6ef4698a7fa06bd12d779fe85877adcff2947948d63b783abfc9aa923abbc4dceb0b4fd035e89bd4d2355d733a50b8a9a52b)))
(b 185
(b 166
(k 0x1633a5471418bbbd5d3f4c54cca3c2c27eba41a832b)
(k 0x93a125eabe8a9fec53bc4096a7f8ea2ae565285bcfd414aca53151f454628eb5774c5c8ba2a55aba5a9fa8ec8c354eaa79b2a2859d1d6a9182de8a8b4552b20d5d315570b))
(k 0x1cd0681c64f1244c52f440e66a3a0a84a4e8a830e128babac50a58c93e84c0cd5959fe455492d5571a503918b7c249ba8aae96b1949d1548d0385bb51f))))
(b 182
(b 118
(k 0x11ebd2ac792952b50c7f85e9571349d2b52e8685)
(k 0x14b2445b8b655af51546cbd2b214b348c10ab75aa0a0b6b711277ab57a7ea5703092a2cc293a966c966498f248a9434a4a5296611e55ade86103b9d0e5620b031a4932f49aadcb324636b1))
(b 189
(b 118
(k 0x2badc42cf2528a542a3c5b16e349122d90a9296a9b0c3528e69a9629303ccd56e3996a6a97a9f0bd216d630a26ab)
(b 106
(k 0x2dd1648aac9b11b42d22097355bae28f08f5ba4c1228f1e4b3a3845c0e56113038284b5c56e77)
(b 110
(k 0x102ad4145d3041855aa516e829d4576068bae29a9e2854743a847aac9b5b81d57a8f1bc731dc8d2255a0f30b44d1b45ca5154b348d3e69)
(k 0x11b11b56847ab4ab858752ac34c8d531e54a0819586985a36ad07795a363496ea52ae06d94bc3a823adc8326c42e068ba3a8da26ab08f46a162250b1d6069f2ccd2bd))))
(b 91
(k 0x7540c554bc79304156063ca950b0b33396e48a36448fd81ac4608ea206792454a5689b27d1554d0ac521610b40ab49f2cdb2978f20f1338f2a562867244b34248f2dd6349)
(k 0x82a944094a0ab52add4724505474f15a9131711e4f956c5))))))
(b 100
(b 155
(b 126
(k 0x12b81ab4b52069580df2b64c0c8f21d5a41a8c93062a4c8b3a91b1fa42aba9bcae06acb0c20cea78a428d8546372f45e6a2331b1e44d6330749e06b7)
(b 168
(b 166
(k 0x8b61ab4c124c832ec9690a3d906c511941a6a54976b7)
(k 0x12f409128badc1128b24e46a7ab2c31129bb3416391ade366192647aa41fa9361a6ac514f9bad62b73d5254f8b92758d4b53e5e0eac326c9f075cf88dd8cd2b730646b5))
(b 189
(k 0xc5565132d52b46c8da2e6296b3518a8bbc4126d76193e1b3494853d5856e60a572322682a364baba6283cadcc331424d875d3765703)
(k 0x99abb0b40c98906aecad351052de071b16e6281d4ae91a36b750891b0d1b4952749))))
(b 185
(b 91
(k 0x1171b3d5032c4b3045deb2318c754752f42e928c8d917c8924556b70fd3a92e3d4e99a89aabb193f60610a7f29c9717d56c5)
(b 126
(k 0x838196aa4a124da7c2932b7aab290a6a5a91981a36b716a1faaea32b59184fad52b304b720e06a3)
(b 98
(k 0x18aab12c334249b03aa47495b92e4d83495cc5334b5559cc5587548d030732b8beab5ba362599a6493e5990e83)
(k 0xab3140e931ad4831447553d6f170e60cc835b92e4d94618a83574971a48b8182bb14b5334a355cb44f62e74a122128d956b7a49fb1f))))
(b 180
(b 126
(k 0x23295a0a4f90e5aa3a41a2c9326c4d56a4f90e98a42959fa10eb58e9193f51d26e0a41a8c4646322e4233a067a9e23987324c4b28c839aa2ab7)
(b 91
(k 0x60c8c912c5032acad2cc7a96248aec28556bcac25d9061571d1ce92b7)
(b 98
(k 0x82b0c332acb729235d05619665a885a6b195b9cc85a0664a0c9b)
(k 0x16eb508551a325a9e32d3f42a642ade32535faa48ef1f0a38e96e8ca064393e4d92f18d0b21cf14d44dd469ea32b3c8c5bc0d6b07))))
(b 91
k0
(b 190
(b 126
(k 0x828e6fd3245f5348726d0925c39adc2b5864849f4c51d415195aa8c83)
(k 0xb1c8d2d32482a124d9067e9dc3a49b629460fd60a2c536628fa869ba06a326c35e2aa49fa82982733a56b0704619a124d8a726cb73990e55906a1))
(k 0x10662a14b13646952451846656a38198a41b4c3d50651a2625707284d38ca3b4d))))))
(b 118
(b 155
(b 95
(b 168
(k 0x2b3171159ba434742d455349b8e6a2bc41ce6f350a3cae1298a1703)
(k 0x455092ba8aa625e9fe6ba852748405550d1d5a42a6e9a9fe90b4d130f16ba967fa0a8aa2e818f145c3aa8a6a9874724e3cc0e572d))
(k 0xe6ad20ca91bc6b1dcb12d47b0695e889cb525215216aa7c27cd239a4c2c51e499225a861a6f0745d0354c4d48339cacb524a93a2a8ca430b5084de266941d0b1f54920eb508539c0d3eb7))
(b 91
k0
(b 120
(b 95
(k 0x4961645521838c642a2669d64496168a851e428acbd0383a26d5103929ae5e9eaab8754bd372245d839d309)
(k 0xad0e685a4283a7cbd2a54d0738ca4a8aa3aa6a063ba9c92a0654976286a6c1d2510b819aa39a854e83))
(k 0x1430b47c224ba23cea5694260c1c539365084b686d742d5725))))
(b 106
(b 155
(b 126
(k 0x22a8badcff4148294625b031ec3f24d6f1b09b4096f2b)
(k 0x40c9f2dc8f2d4cd26a0f3530cc81525035b9aa3792e691ae40c871f4cd1a516124b54d86bb24875191e0968f26d03077368ba91ad47d5ba84bb04566ab73c487305022de069699a479aa93))
(b 120
(k 0x29d0929a818dea34647e88b085c95169f1dc6f2b4d71ac9713e9b6aa1205991a04510970351a843e85ac6d03458ee408d64d92e47440d172b49cff09f93a0a56c6d46d3)
(k 0x3551f284d328c5b8ee5193e6a847adc8b48c7728e3e4d8d507597a8c46e42a4adcab26d421deb7495193f4d52ec9726c929763f8156c29f51823c656e4ba0a4dc6da6b5)))
(b 91
k0
(b 110
(b 190
(k 0xd783a048d9428d10b969de8ea0a8390b6b9a41dea15e90b1cd59354a38392275)
(k 0x5248d3f5195ad770ada79428ec2c05d83add63416327ec0c408851d4d755d2d0ef42942818b8a13f606039d2542b72b61725))
(k 0x90c2d69))))))),
(b 180
(b 98
(b 91
(k 0x2e9dc7108d459b6154fd234db3b90b37d0f35ce2572927aaba41dd6789fa73)
(b 75
(k 0x42ce737d2f0774f9e235c8d184f6b104b7e9ead91394f8d74d5197e956dd061259c248c4c26ae77a8df7e9d6979224bd3752d5753de2e5)
(k 0x772050315d492ac3309114cae4d866558335444f36cf70904f4f8488b67719c6f86623a328b2b95621657234f53dbf4155fa2d90b3d4db3c4f655936d5)))
(b 134
(b 163
(k 0x49ca7244a9254588651cc6724e4e9ba2e40a24938f6339764392671040de5be489135483999c912a64e77)
(k 0xef4944d3945c26d3a20a4e19562215021bf0f2144938c0c484a6198e60633bb9c7136ca9a48939ecab8497614f70b9d0349e3204f5dcf4a922c630ca7736d26f5))
(b 179
(b 74
(k 0x9539aac9b15cf53c409d31a26265892a6ea7c2449a42a1c3c4b67e9432457693)
(b 86
(k 0x939d707089cdcc2588a8d35795d49f21c2593e49d957393bf42090258c0c4d5ba588a7cdd27728b8a1c939ebd45761e7aa6e9aa9275a0ee1)
(k 0x44c9b2a4e1215272ec4d8c63ac95164fd39ac45d8d212afd3d4e642a9e70a443754e438a64d853eee93d2d375d94681)))
(b 188
(b 74
(k 0x57d63071fe91124f135ca9206e143c24eeaa5a7a84bd4fd)
(b 82
(k 0x5dc4908728dce53a14bb26e7faee69a0e93a0649dc235)
(b 90
(k 0x3d5ce89234c721c95384a7226939c2469cc739e24995270a4e77)
(b 66
(k 0x43a545f22c7b29c9b05d7a9624d8b2239dc850c64687b26c8d3c4fd12cab0e59ba4e709565d98c460926198c4b2ac8e89)
(k 0x42c9c591ea42a967fa1eaba8e9ba242150f448852250f54b842c8951dd1a092f52cca91dd12b1)))))
(b 197
(b 53
(k 0x41cf526d17244f14143c6ba7317654a0e45ca941e06859c282a8c1dde2c295639c24152b1448c238507388872a5ea8593607183d0de2d5)
(b 62
(k 0x70d24a324cd5073c1cf53c43e2d9c249a241ea33638be710876fa1614f31d24a3739e2499dc1ed26438e6bb)
(k 0x51a04bb1cc9307b1cdea83a544e5029b1eaa4873d2502349222a4919a8b6770f542e9e878ff3d535a3832bfcf59b8f13d5034d5c271)))
(b 206
(b 53
(k 0x8509cc5d121cd0e6149c839e20cb5d7fac41cf5d2edfe910917f8dd485ea51a06859c41dd52184a92ec895890a8b98e2a50b49d2224f432ab0b544e2fd)
(k 0x42c329ca4c616fd2150740cff3c4e11fe2ed62a4a2e939c2e70f5a4956db286859c271))
(k 0x2ba9aa45171c50341455dba9791393a43073d4429ce38b84f12ec3c576909217f9ea6da9293)))))))
(b 166
(b 168
(b 197
(k 0x43b54a1ac6a34cc399aa8c9029896cccb0299cd413d263189351aec26a7b518e63196549823d7d3334c814fd74152bb3895a42942ab)
(b 176
(k 0xe34f2c458cace1031d768e58c64afa3238936a1)
(b 141
(k 0x2ac51a9f433f4969472b11d6faba969b719)
(k 0xfd11c774c469d0cdf46495a32bb24ea7858903651c6562cb5f474818ca8c9592631a3211c63454a14641e8a69f1d6775894f2be8795b2b18c9b14d61acb194554759))))
(b 144
(b 179
(k 0xc30f44d0d0b5ad3b44ca30894f90f39093ae94655a7727)
(k 0x1473d27c8b14cd926ca10b1239426c9dc98a726ca6622d3950a135b156aea6a0eeb13948744c93a62d931dfa6707746939449164090e4daa4184b17c91714c591dcb16c899d74ab4e54293))
(b 174
(b 179
(k 0xb169aa32b42cb34ec9d08724cf23893aa3)
(b 102
(k 0x9acf50b50cb13941c2794dd673b8b1c5cb31e46715193985331dd124cc532ace32b)
(k 0xc32b4cc2993a7138426743959ca4e9fe69a34a10f24986a238c66c90e9b0518c4617089d5895634831274e2186932cd430b)))
(b 186
(k 0x4ed765495b72a86f91cb191260239ec923b862890d49b0a30a9c55259820aa42a489b9abadd0a9b1ad6e51c50b2b093598f238a32d9)
(k 0x4b50b50d39424eb1ea9ba76a1a5689b4c0e2e78b966408f2698d324d42a38414dc4ad13a39c48154ccd19)))))
(b 159
(b 168
(k 0x4644652b759869da7299967592850912ba3962a7a1250d2c53da6959427e9ab213741c293329624e8e240942b1986aba133d)
(b 174
(b 179
(k 0x85d953d3c53335cb330c9b06313956599a687)
(k 0x2567b24c9b087959b2399360c34dc84eb49d0cab3f421e926a9fb3542495a7aab848ced4258a6aa18c34253d3666f0b0bad25217c89124d490f275966776c849c565727))
(b 172
(k 0x5252148ddca135d1f1098a9669a9fa75cdc1dd223c9626b943570366ab497ca9e212a92eceb30e5727)
(k 0x39cd355c9d0934652269c9d3735c2ce4e0b9a46666bb9d3546442921575194d696d315a42a9e6ca332772c5c1cf174d53b4dd3d4269624cdb2a49b0cf3521da6103574dd4728666ff))))
(b 194
(b 164
(k 0x13307334a121c55649cf4d321287a6669cac4d4e61fa7315cc32ac524e539a4dbea1)
(b 163
(k 0x9db64e501cccedf50a4e1d7278cc4d4f133509665493a75a4f0b4ac3095614e8d22c871c4ab544a30f223a5632275b23b84992adf1e4d51c48d30d430f)
(k 0x232899cce745c1571384847464bb2acdf4854387a2af1)))
(b 131
(b 157
(k 0x16e323da7a3bc3c3b9370747cff44d0936cab)
(b 146
k0
(b 163
(k 0x10f58c2d130876fa1e50cbd1749c24e9530d4f3d93e0938fcc6f916c2b3baa421d9987a27192ae1ec81a7a8e43a5618631d3d2b21efb07)
(k 0x9d4fb7ec2590eea3a2e408ca4d8e2a90598b96240a5707097b7d0f45cdd4e42ba272fc9d1d3d8546930f2acdf4e42564b2143be4a1))))
(b 117
(b 215
(k 0xbb2124985da4c73484a337e1ef92424be12a3a268b887aa4df51bfcaca2684a42177172852624e65204bb4645f26d4707)
(b 236
(k 0x1191be95a16b9a2e45c595770f42ca18cbf54f4f449946909be1396fa434724517285192ae2609892d0b38aecad22c5f29c772861ef903cc266669a2e509176f885a6a9151d3d45e1eff)
(k 0x519030739455a0e8bcf47fa1e4da0e41e4e3fc26d470740cac89af2988f24d902a10a36f851c3ceb4844c64ea4c24f673849e1e85d24c7318270fc711dd26f9)))
(b 103
(k 0xf942402749c9d197ca0b134ac126df28c477ca1282c3c499ba43946ff1174492a254bb21ce2254a34094307)
(k 0x3e43ad4678a13132122123b9eca34649da4df270c3c21f672c533979e28b926ff1769e8e25186f9cc6328c9336c712c91910ea33ace14248f07))))))))⟩,
⟨(b 163
(b 111
(b 162
(b 179
(k 0x16551431ad6b2bd51351c95a2631b1aab27cad856cb54595a1689c0c3aa063197255926c3)
(k 0x98a8b0742c41f1285c0d471fc9f131839be85b0d372ac9b93344c85c1ccf819135588595d35234ab619eaa12cac88c61eb494a9063f956a193e127c89fcab50d872b1ea84a169ba262172d55e06d9))
(b 168
(b 106
(k 0x9f5090ed551477167a794295c0c9d)
(k 0x18c33cdf89a849518437d2a1127f43a6a55a9e33d0b37d4281d5c44e32a19f2559d2858e946416502df34c7143c5c95a5eb5ace1872b53ce92ae4235d455bd2b2ae2727))
(b 144
(b 166
(k 0x4253922d271dc61df275c4c969621175750a4e3881a7233b285573bb6533)
(k 0x13b3fc1b2813a5273a8773e50e4ea6b0b30c5f54790ab23183bba46351db23a53b31cd343c5c3e5168c90e9d93e27d4218ca145d866c93b13))
(k 0xa5c2d03464a5c4d1f3a451d098990e74a073345c2c6168baae8f9ead703bb66069792a43a3a8fa428ca2e212c0b64874bc957484ebe4ab594c734e2727))))
(b 119
(b 161
(k 0x71a9c206df09a42838ce9322c41d265394722cb12047b20c916f9566339c16daa71a4255a06599ce87)
(b 188
(k 0x52d3348481a1709216619570738c51e128592a8ba0e909c60e538912c33562727045c0d626993eaca126195615a9bc9ccf53851d8655c9d260f543927294dc6327dcefb)
(b 98
(k 0x40c710f248c2c43956cf03d42627bee52e713e869c694858a1c8b4084fc1d1744daa24d1322d86df)
(b 176
k0
(b 80
(k 0x6fa7c8b58a667a90f034852f47cd708149dbe59c2c1af219388727c8b58c1c81a1273881d6ce733d07b090349d4341e9e6ba16fb)
(k 0x13345d030df97c1c72a0eb98afc1d03396b6a5c9c21e0e589ca81849ab48b21cc319e83c0cd72adf74f))))))
(b 117
(k 0x53a7d2b3e47294e44c631d45d24516314f637d27424728c61dc853ed517245c7942e420c64fb8ca12e626154633d4d32e5f6818909eb7d27dca930858195a848acc25ca9a9aeab)
(b 123
(k 0x45cea81a4cab099ca4db49956fb09e73a1d21089a45ce1d4eb24431b5d1e35d093ac9103b73bed26b938c2850e394a71fc8719d26b1)
(b 103
(k 0x1574382b6330307aca56519e56e77da121137db9daeb92167a9c60d98fc24e393a0e6d8948fe42b9ca744c8738df6c5)
(k 0x39407941b9df66dae4df13a71831bed071fdea6f81ce6efb274df73b1427483a426993a6b9ced523d0d3a45b38d8a1427f35d0938c7b133426066ab9d729f))))))
(b 151
(b 162
(b 119
(b 103
(k 0x12b1aea4c2d132562cb3c40ecb09049d94e64b8f62f8c64186ecacb32ba6a2ab1544d1720d0f29)
(k 0x43a927333cf5425350935c849d24498ae9733d5d7290b35cf533d150e72b3850e89a6b29041c259f95a62b893e67a6b03))
(b 112
(k 0x4dcff8ea328ba268f11794a6684a32464cf0769395bd4998aec652933e57031438ba0619f17089498fa818ea3025b8c8c329958b1cad3352c4ad52c3ca626ab)
(b 111
(k 0x14943a6e8105f6932b8bbd53503fc658933e570312b50889d954d21e5a21df29a85742c5f35c6721d0946692ab)
(k 0x875248f4b4ab2525249125d263d92934d369a894be4488fe931cd132848b8b2a6a4e99a266ca6e9aa15564fb1503))))
(b 166
(k 0xb727415709428f258854b74d91e56e6693b272e4366669390e22f2d49d634cd2b6e9c258acc7298e9595a5889f2c56ed3049dca8bab58e589594cd5d465270693753d8b8ad89963394256edf)
(b 164
(k 0x55d17484e516e2accf5998e69b74b144c4de66559ca156a9394b1abc2431d0e729629b93e59d3745d8a10ee92c5374d56edf)
(k 0x35d274ac6396e89899b14d737cd33348755cb12cce13a51f2e4b78aa727aa4218f4b49cb74862ef9))))
(b 103
(b 162
(b 187
(k 0x70bd5090f9199c684b0d132cc7a94b3d6326b94e6ea6a84ae487a0659a12cf067c0d2684867c24f9538a1c550b21dc226a970835490a3995d13284cf11a67a1dbac7)
(b 193
(k 0x1b6dd2e4c74c5034842856e6eb3ce144d5930c10b072e56f190fe2570743c19d2b6398b0d42dba61a26e3)
(k 0x8cbd42a6167aa3242b148d35c718838fb0b84b0c6ea06cf44c1b30b849ea959f20b2e462f2b42cd78cadc49e928398e89a161f32b49d15524d741e324ace144cc7375c60a185a0eb731ce53759f41)))
(b 159
(k 0x36e92dd36459c0d513950930c81a0f4110f549ba819666bca46c96e40d0f41dba4a98735)
(k 0x10b4a56311394ccc226e3a0a12a4a42669666196e8cc9c97a130f266a6a4271a6a3550933d353761e59bfc59a2a72a4e6c863b94d984c0c0ff416299e25b195b98e38d215998684c1cd7)))
(b 97
(b 131
(k 0x12a9ac851d041ec3212c66aff44d090b99aa3244e0e6196693a2a58a6220f132dcb349e8284c0cd7)
(k 0x16b44d86fb3a49a9be83aba23c0c81c24ff2164ac554f258c0cd741e127fa6ac74c463830e6258a3b355050b2cc8123cb97daa67f93ae3))
(b 91
(b 181
(b 123
(k 0x1294c509274eb23c4356247972fb2dc163072e63211f8131e12898fb235139885cbeca093698accc794c0c7f90341c8731cd523e7a8b9b231cb97289ec1ce54adf6f5)
(k 0x1478ca4e8692ef52e48b2cc81876418ae7d93a0eb839943b7aadccd0435bf0309732a1a95becf99489722daa7583b22c634a5eac7))
(b 159
(k 0x153173fd5f4641c2e5afa566ca7a8c9bb0f18667abe9983e58f17464cfa19fefb)
(k 0x2069b4e4f91364c49b7db8c8b4242456216658c3d0937d3381859c0d134c447ae5497db3c435be8a99e8998614d87c352b20d15818c0c34835c54919f2b5753d3e5f6c7)))
(b 117
k0
(b 85
(b 187
(k 0x1f64d9fee325cf9334b93547d9d6719ea7f972cf03cc761e5991537d397c8386569ec3d177a885a2ea4c74235ea67cac20e566fbe5f6c7)
(k 0x41d031034c60e7d97247b3cc711343e7299a4e74a167c8d34c45b4660ed50fba2b8c18d3627ad520cfb5b9667192e5c441dc66acd58e18e5cc3ce52c5272565cbed1738c3f96e59a3ea5c1d9ef5))
(k 0x15283a6c86a0e4eb8ccd2e43edba38d626a93acf22c25ce3868a8a5e527c9166789722cf96a92933cdd20c6322d3181b1c33e627aa7a7c9d67dab2a48c6544cf524e93653d3ae12b7)))))))),
(b 162
(b 180
(b 146
(b 119
(k 0xf6675b94e43d24f93c525475033d44d5eaaea5e8fade93912699af29)
(b 117
(k 0xba8b29ca45862a932068f9a6a30a4cbcd28f9a673)
(k 0xa32da057645be473215191a557285493451f24cd313549a5a9081a69e549a701a49ea083a5b4c95244d7204a901f459526ba24850d341a92969ce32b7)))
(k 0xb108c98542a5a4e8aadc40d6e638aa26eb71256242a5e16ca331da648976dd024e9e696197229e6922423f192b9256e64839adc1cd427ca242ddfb1f23d62d7))
(b 125
(k 0x1869798a7096e458b25899e48c2c116c39496269c5c94a3e419fa67a2f03040a5cdd699265c9ae5690658822deae135d6e5d98b19)
(b 165
(b 146
(k 0xafd0e0693a9695a6f1514929906262a31cc832ddf230d42252795248720d8f0b097dbd299691e6392d819a709)
(k 0x31ca32a48b2ecc32dc40c8f22d724da92508629072921d8e5bb74e90629cd4e5b9d20e6a126cc76199ed7))
(b 185
(b 119
(k 0x14f3151d45d090ddc492aae99e6b9171e54b33ce1574e72923a8b94e8f90ef516356aaa419ee959c303)
(b 123
(k 0x93a7a06b12e4a9)
(b 99
(k 0x40c0e67723c95709bac12051f35cad26e479f28f88aa4e7781b14e918a2f9aeb9)
(k 0x206e1459e481334c92b51f20c2173739876a48ca479ea3da0631a3e7cb1408b8cb4d032a5c26492924c8f3d4d71cc6362a6cb9))))
(b 160
(k 0x11f2a52934d031039e98a10370d0d3d9684db0cdd6997212b70a6e3e67c55373f44b49b28d8a609a610a459cc6324ca9254db35ce95b9925d97319)
(k 0x50b15033e4a91a4d318a7c9196998e4ad15464c534e0685d0c1cd4e26c8328d191a65a0aea337df2a499e6998f2f))))))
(b 166
(b 144
(k 0x5fe36b70d14da6e809f28a838a4f11629fa1271140499ade8f8de49ab73934542c311f4e5024e4b162a2eb1a2aa9)
(b 180
(b 102
(k 0x4656ef72ecd5095a163e7ca5ac38e24c8772149b1c47d3e586589514e47b30d6f354498de41cf55342d8e64b84cf)
(k 0x15d4240adcc942c05be9ea1ca50250a155714f4d94f9ca9a4ec7d0b70a4e38b0cd30690b769a048924c491c5b230942b9))
(b 126
(k 0x95bdd1547c404a3aba66959aa6e9a230ae42c71749dee9ba5a99a56c3045bdd866e906cd)
(k 0x45dba222c54e59aa93445098a618dd6698e40a3e093c3b14f72dd1f549a24ec9ce10dd669d2549b6809c28c863b3527286122728b1869b21c6342449df2a32eccf20e2ac9))))
(b 146
(b 180
(b 117
(b 126
(k 0x7cc553d3d56f254f103bcf5db09136399468ac051f)
(b 102
(k 0x49bdd0b40480926f90f1849f280936c7)
(k 0x1013248542c5bd0a3488b1ccd528cd724d232f051c05094287a93ac71cc91408a4be56f53c618592a10b49bb52d3d41be5a39c0449a72a4be5ae99136899ee8a8e6859f31f)))
(b 102
(b 119
(k 0x404519ee76a268ba132927a80c2d1f1118fade8b82ca4c9b94bd43b6161eb2b0f73d2761289bc418d461bd263da72f9)
(k 0x8f95347d391edf2788d2bb0837c9e28c865205b24f5124990a8f832bc51f1268c9daa495cbab7))
(k 0x1cd172f859a67a8c24293a8fadcc70c75d839c2c8922a7a93aa5a731f53c4e6128892a9bb4d6ef13240a1309a43d63e8917449d122b8d240b656e4c992d7)))
(b 132
(k 0x84bd4b111742e6ea29f27aa3eb704cd2616689f25246f44d3548430a5e4cc5e028fb0cc9)
(b 186
(k 0x3d4bb34d0b0a3809ee7a9268f9a623ef55b8f542d8ea93247b9ea62840652a35495a649a6cd0933fa2a2c2d32a49b4f4f91cc957ba9a9c9927a9a21528aa7b1744c7c98f0b80a3ec3)
(b 126
(k 0x3342568b25697adea33b4b724c9b6195315115b1a1263a9666859e5684a864dc54c73c52158d2f344f93d44d947011cd87170c33d62a7ca131f)
(k 0x4ad0113d619ee1f263ca6026a9e3170a9be5314f6030b04bd86f95be2ac944d1f)))))
(b 134
(b 186
(k 0x454fd3998a859da809eab136ce92a4d108f9d254bf5154050b8da22bb34c8d83bc6d2a429a62371f405524e9011cc04950a250b3993b1b6b88e9ea0a289244857ea171b0a4cb4ee42a2b01749b6b7)
(b 178
(b 126
(k 0x46d6f1511b2de2a99a4276a12809eab92c4f1)
(k 0x62b936c812750b1b2c4349265397245936518921491cdf31b11b3993aabc049ca923fa12f55bb5cc107cc6d115d9826f9ae274f5149449f29ea9e58c6d6ea9))
(b 194
(k 0x1010b944e0288a428aa5a4894667b5ce9274f111180b7cfd34c245761028507ecbc9d749b6910f588a02968eeaba3e49b5d6e698892149334c8328d731b)
(b 182
(k 0x4ec6c3dcb7519ead333d7737c3f6369144cc501ce374f5b90a3c922629be69a8419ef5425ae6981cd5ad72a40eea97e88e39adcd12ee36b1)
(k 0x1530b35c9d3a42053a1fa40ba4d744416584e1daea142d6e899a71b)))))
(b 126
(b 182
(k 0x1737bc54c709ca45871b078b462e7ca3648a2a8498adf)
(b 178
(k 0x9cadcff404dd454d51eecd1068d9ba6896eb93d44a481689f27aa361461466f4791649937157ba1280a665b8e6c3)
(k 0x46ecf11182489f31507d51b34b73f501424a11028e9aa8dcdcb937419a58a37156a9ff27)))
(b 180
k0
(b 122
(b 186
(k 0x62b0c4cb2449224dd31d1f1fe850c54997663aa41ee7eac5468098e849d20537bc550b424fd40586d7)
(k 0x30cd53d4dd4047fb24f70285da80b0e16548f707ca64ea80b0d098b851c55091116191258bd63ed7))
(k 0x4de2650a167eb5c9d2a5090f19bb7c7b9aa7aa127fa3e6f83b5270b47d153dcf53f50940586212ed3ddb61bf0b24afd4dd09136479870122a889f28ca3e3fbddaf27))))))))⟩⟩,
⟨⟨(b 111
(b 98
(k 0x275be6794a7b06f9ac771cc715cd2542daa749e29f025a2dbe908471ac6720c711eea27aa4a829313949527d052c4589c47b1ae16ab)
(b 89
(k 0x92aa4915448d08d7d90aa899a25e4b44ccf489131dd5154ae43d88e0aa4ba8922bc8d6388156627b4580aa739891cee78825d44b9164710552a50e773c51ab1)
(b 152
(k 0x1dd12a92352713724d526134c97b3449d4a55896309a6a591a4e926710428e22eae50b9091a5592a13e319566b2768f9a6a4ab646a5a5463aa297d93a1c959797649835b3d433ccc3c9dca91)
(b 188
(b 88
(k 0x20aad06a907b548da2393e3b8ba28a249516447d56911cc1ccc25c9ea699c41cd12458f6259263194934ce21cc6347c4b355651eceeb1)
(k 0x1252ab110e89ad6819c40b16ba1c7b4499a0d6ab488ee49b3c2ad2a22422a54771ec93245622e90adf10e9288727c6b1ddaa3d88ee34f12e5ea2267117c6d19d253d46155926a9))
(b 206
(b 71
(k 0x91668e22d4e8ba72a7c244a96a99e31a86b90da45812caa9f448e61dd3a2165517522b1)
(b 62
(k 0x24576ab12242ae45d3ec126bb308aa4293a44927124d52ad2269a940f6491cc5d5d93e498be338c6638a524c9d234e211a87274f11ec9f144eeb1)
(k 0x8e916a52e4b109c4f1dc44841a948d2e4e20c30b234912a449274ee8703b8ce89235aa4e92255821c9692b549d2ace29f)))
(k 0x4492acd2e48519a5c8ee9118418cc23d93e4483548916156df18c614a8bab1))))))
(b 119
(b 131
(b 97
(k 0x56671ad0318c18c47baa5a43962a0a624ca2c97aa625a4f50dca46a3ea5a26a0da489932979cb0913285ad6a3a4b21)
(k 0x1ca892c499127419223781f5234722d621cad7245326306341aac94a1e258633393241893a6452a852b37cfb6b8a5d1494cbd2156c296b71f19d2287))
(b 106
(k 0x33cd687046c0c872c86fa7c9142cd61130349c8739481a34df95924a11f44acce06f21c142aa7e62318d64887b27c914a44712e12ab)
(k 0x256fb44c9f4246b2642a5f60cf789ace51f612ab093a9492748f643932d30c64c8f6a7)))
(b 123
(b 106
(b 71
(k 0xf113a6aa06898671de630f049439123392a499e31d15512d0e37a3b051e24393a49898a1ce6d71f41dd0e0dce31dc63174e5a69e221eb9274ab2c94e91)
(k 0x28a7306c338de1f4a7318e6f524c9593a1b4917aa8250a0a4b10914cb24e8fa39812572438ee59286627b03991c712548d95882a248d244712c84aa1c731ed4208782cc45f354930bcfaab))
(b 91
(k 0xcd157909ea939f633c74ab0d67d8e26f8ab0f2a41c5aa4e956d70d52255608a4e4ea3a98a2691)
(b 131
(k 0x6b1227a8ee258a6a44d6b929448932358488ce6bae642528aac8565495ea8710e33837b946b21d224a5aeab)
(k 0x12d4abb3ecab06b3a48f5c86b9ad564a94646c240d7098786b829ae02450ebb35a647d2848f2347b8ea7431932a7))))
(b 112
(b 137
(b 103
(k 0x93035cc61e4891e49ac4830da548e23090a2c6e544d212c46b48b542160a5883ecc4958faa7a631f24d22dd)
(k 0xd69f184a72c49302ca447123cc698848a1d3143c8f47551584b61074d0a3c952287a1d657a92f12babd35375054744d3b425652a31d4354524cd6d5))
(b 158
(k 0xab1f6134ab4899add44d031314f91e51ac48311e7aa4ce929ca7a762c9d253565504d61646b584e91f5732a2a0a62b09d290d553e2657309145a347aa424792d138e87fa2f5717344bedaed5)
(b 102
(k 0x6b4241ae628491e719eab111e93474d329c20d56339ea358ee24a8b264f53188b1ad3e0913e98c8f19c244b6458d68706b1590695a7ea2d5)
(k 0x3551287bec18c8f40c937d9c53726406758cc556519064894e6984898d411f69bcad0323dab51))))
(b 122
(b 103
(k 0x4ec142761e909e624f2b72c24556629583dc24db50cdf8785940c7137e0a72ac413b2faa92235887c2cf32464219c3ceaa95a45cad5)
(b 91
(k 0x429e64e9c423d2a4e9ba72b7d0b0e6a08d64793a90a166306ed1deaa0a62979cadb)
(b 131
(k 0x43ca51bc9108eb946f48a1e4aa429909145906988d6a88b6870914590e4c92a5882463ab5d45414849d2ccd69f)
(k 0x37c990b0c0c8f6e9ca1ac1f60644b75314f94e09f3d91642cdd82c0d473956290823b746b27ce520a4eac25398d214ca8cf5))))
(b 103
(k 0x13124d1314593a74d724449a064a4910db958d70524e8a1652b35c7319c6b039d9656359e237c1662b103191ed71f5624c8e20f72b2947d274632660a3590623e8b1ec6f0b2931ad22dd)
(k 0xf10f61229d1ed3253a8c873d48304ecc5c611d47a34f37a86b1cdb63191693))))))),
(b 179
(b 87
(b 126
(b 100
(k 0x14b0a5d4d3747aa32f43d233d5251471a4897a831164351851f430b7944fa2c8aa4492d30a8612f2d48c8d43cd31b)
(k 0x14128428ea1254b750636a197411b2b8da869312a518ba6085bb552915c795050d23c8da8225a55304ef47975432f))
(b 98
(b 190
(b 189
(k 0x2dc8d96e8195c1f39c1e469b6a06d50a9a9669b889ed4d4b2e8de52a9eb0a3c5bae61769eaf864cd28f40ea649)
(k 0xf224d954b5454916e2b8f24d6062a3655d5496a93c4d8aa0572ac6d8b34926093415451a11bb6d755149c3cd8c44b174b2e94a91252a0a3e08daa6572e91c8d356caef))
(k 0x6f588d3294350318b8797181a469aa832547c4a45d63ea637a6a919268594a294f14d50b87a82297a74d4154d258d4d8f163418f91f0126df5359dcea2aa294a9f2d506071b))
(b 105
(k 0xab0895291e858d649bc46f0894bdaa5591f6540c20679a19de24a1a5591e388d523d2341)
(b 161
(k 0x4bcea8928c47d03a1a16b0894a25038d8b7d050346e5ead1a41bd0b5952573881a9f1b4965220743a09e2b10f297a061845524512a5)
(k 0x2340aa8f35496b12dc5d25439d1e81936a512f6aa36819920ae795295605550cd525ac4c92345d4bc9534c7c2831b355625694a5b82530f8dac63e818448e6b12f4ad3446b3565a93)))))
(b 97
(b 105
(k 0x2064b354c5049869aab75945b94238922ab)
(b 126
(k 0x8d2846d25c93314958e66711b508da4aadc0552ea84c5979eea19e45ad2a8d81cc4f2f468ea2ea52bd1374c4e65b8f2a5)
(b 98
(k 0xa5a442de3664956478d22ca4d23d225299d0311e64856738b65292e818e655034d3e3681a02628b740c8d435292ac7397af416e5d32c96819a292a0252a5279)
(k 0x25e79244b71538191e4d89b5b98abd1123494a4896f1f09b3c8da5b847a06e72dd495e9226aa4cab))))
(b 92
(b 105
(k 0x1bcab42d4d3c46b4bcb884ea894a78a1649adc1ce7a358c686867cf4b609d5741)
(b 126
(k 0x7323cb71e4f526c97a4e948f2a30f53991ea5)
(k 0x33c3c94a8d91b349631f2f42dcbd8da52295eaa08913d4cf55be423d7a7a8c22a94a51839a94f29310f8da4e5e8f207935d74b749c9491ebd2ae5ea1)))
(k 0xa9c7d4f51d4b4cd3f42d611267c95e18a58a263f4343c286a6a396285c6cd30a1558e657a7e9ba524da1b2f))))
(b 171
(b 190
(b 114
(k 0x23c954a4632065b936262a126d1ea89dc154912b4954191e4b9264da5a73b0c5591e4a5a657a1a2ae9263a0640d294365a9f)
(b 204
(k 0x98898d4d414351ea88a8a6daa772ac47860ade1a24ea16a9e6245569f141508d2a1a16938e2699ce79956c3)
(k 0x13150c3d1f34c1545366222c3ce7508a26291acd94a11b7329429569e42a26981885d95aa60a1a79846c3d2318d56af0e66aa528692a55c9c40d5acf)))
(b 200
(b 97
(k 0x629e4bd18aab18ad50d255ca4b997a57a3f03)
(k 0x2a71f4a4595ceaca9a246b16a97aa29e20ad41a574148d3149d4d495ea2e6792b4cf49c9728cbd948bd47c2f49b294afa0cb525819dc1a69648834a0c9b568e25597ac3))
(b 185
(k 0x294c13d4bd33ce724c315824f9cf2312b5297b0349c4c65261b1655a8a25a9f2f6070b)
(k 0x799ea774a49b2f4c327c3155a91c9c262c585956296a4b14d35350f61a1a25b2b818b9a569b14269cc4ab31e5301))))
(b 159
(b 173
(k 0x87cd5415cc506a29ac6d3349c545718da8aac9e31f)
(k 0x505424994b570ad98be458a6292a6a19f4122d53568791554a62c7cc329a142b2d5e52499e667aa60b1286ae9b8bbd5d538fc6e6a5447b15f508f658b12bb98e69cd4f35350333e4b0f))
(b 187
(k 0x45c347946d429b19352d428dc2cab50d271031e616143032625283bcaaa11e4bd224ae8b809e26a956c708997a06499030ad2c516f985a1e4da3ecf)
(b 151
(b 172
(b 185
(k 0xf27731ca12ad4962c7ca9f1b0a145b54575f25753d09fa8a2ccf9698f03)
(k 0x11b16f97852cbd038dbe481a5661a8299a4e46d0331e629bc0446d623c83bc042547d80b0d4555cd562850a931b5bd5b27c8f50d453553797971574cf1e53727c2853e7caf6072d))
(k 0x494ad1e42635345a8246ae62357a529495054f04faf66ad312db48debb845a8557a098e52c0c96841cb4d35e4c79e9f2095699136f33c9198856a249127c8d0e46934ca5a4cbe031b3c523))
(k 0xa1c0c2c52c6734d36579564984b4fab125ea14ad170d49c5361a8d9e695a4e91a3e81a1e92856aa677085ab69a55aa691be51f24d9f31))))))⟩,
⟨(b 162
(b 111
(k 0x21af72852b4c519206d103ba84c31b0a7a6e4c51981a2c6330e02df47c1a489a7a328098a7a9ee619d2689024bc29b313f88929f1f5251b1b0773dc04df50b5cd3)
(b 119
(k 0x40c932841dd8ac129c4de0664a3aa1902b146cf7344d3)
(k 0x2ec2be1254a0622c22cae399eab09ee93344af58982cf284c530c8334c2e5ba499b67b86eb3449ac5160c15cb75492bd1f11b49a5a68a3eb10c180b4cf6a3)))
(b 134
(b 111
(b 132
(k 0x55d470be3b9261fc4f22caea13dc0b244a4e36889f25088dc4d1f2a4eeb10a18d8f624876318a1434635893b27)
(k 0x11b2a67b9131ec7d27432c9c24e653bac636a90445eb2748a0640880cdc95244a9205be2849126254a4eb18dc2c3d9a255d3749d472855f8d9eee9))
(k 0x444d101c6367b445ae1eea9609b66987bb4c7b30572a329c1271b36cf67a8c640952026c9cf645be4a736c36c164f6458aa38b5e367a92a548ca4ea4cf158982cf))
(b 126
(b 131
(b 117
(k 0xa18da350f2a4df1ea8da1e7ba4c25e9ba3636759826f8285da571a47b3de1e8b11b4996e76a1e88895c6ceb468de0b29160d4d2dcf612249bb51b9481f637471fc81335ef27)
(k 0x43c1634f1ed2f4456e4198a64a331f1223f9265b8f654ae487847d1a549623bc6d6e84bc446d527ba325c8545ee5498d5ecd))
(k 0xfab1879ba97a6f2904eac61e5782561e40cdc2066ea3a72a6a5f1b5bbc527126164a312776a628b1fc7b8798a538444ae931fc73509021033740d2f08da2dda89d1ca6a663dc9d6ec347ccd))
(b 122
(b 186
(b 132
(k 0x2599ebb7c88b639d2890afb1cc38d91e74a4c4c91a7b9523d8ee4190e4784495297c6d5e62b542bea324e366aa3eb1)
(k 0x8da4ca7222579266796264b74c331c40d1644a3a61897ab48d428f6499066291f08b31926c312f465eeaf488771ec93474b121c832bd52d5))
(b 132
(k 0x24cdd0c38d99e11b319a55ed5054a8d12309ea6181266931cc38da134f6a822d5f1b28d631f)
(k 0x3149381b5489244425aa15e96ade99b548b31e0651b245790a4c9921c9520f757b55120615695248b563e0c2ad11a0c34d2355a3d9068519c0f5166daa6071b)))
(b 166
(b 106
(k 0x10f1924950146d8e1dca14056edf4ac1dd6e29edf6394610f45b1e525791b8faa41be9367a22db)
(b 102
(k 0x46c4198e8798a3f903572dc6a87a3398a5790645875906d5304896391f2056f470b757cc324c8323e61abe8d315aa16e61b548f9b75f43cdd654f61d662b565327)
(k 0x10f3db0ce936c30c852dce936c61b24af6a88dadc4456e458de445714947949a52c31edbea1)))
(b 118
(b 186
(k 0x1dc574a616a9058a8cc74e8279eca331e1a7b83bc44c76a83d9f2a331e52d7126db1ee6aa52088d351ed53d94244ced1ecf74a4d144526c3)
(k 0x4ccdb142a793a28d62d70c3499e257894a8dba508b12a4912753347d29324f76a815c7b5ba84714a4f72744656e4792650ac5af0f))
(b 132
(k 0x68d5d9e93325112842c95a348934a87318c934488dc7c891644452d1fc8f4f3b842cee788931b35442e366a9ed42b7)
(k 0x3eadcc711b53d6e638c96a9828b0c76a95eab82cb1c93948a7c6e3ea908b8d99e1eced21d6e3f91e6095e5da72649a2f1)))))))),
(b 119
(b 125
k0
(b 144
(k 0x81a2ca3b34af25464a9e54857a748724e98a2e1e62c2cf308722e1e46c495790264bc44595e43a4a50d2b43d92fb)
(k 0xa92364a61e37a2cf729c0ce8d3190f0672b46f669e31b42c3395afb45896c90cf9684a64ec9116f12e6367a856a2df687045b36363790e11b5ba344b1bdf6af)))
(b 111
(b 157
(k 0x88cdc8c80ef3722cd79db7c2465ad576c3d093d54347cfb3444a9aa4ecaf0cd1128423d5e889428cb5c88b561e5e99a1112b8eeed23c4e922d5345e67da3f1b)
(b 132
(b 85
(k 0x1dea7273ec479da9897257a7280a56889a30f0af57d47449314ac5455e8897254a174f879f222d274ecf9444a96c8afa1ec391a49164692a54b2b43bb663f1b)
(b 105
(k 0x47aa48d27422ef24e9a30f065256363593a3d91663)
(k 0x23c1431b1cd276c8a8d347314f9688dcc5428895e1eed3ec6312a23efb43d1e4091a4e946a88c62e42baa2a1011b31ceb0e5187a4e24e95274a16c9de36d1)))
(b 162
(k 0x464238d63e8ce47b540ee8d465aa4898c7b12a11f2d3b9463195ed1284df1428c9034b4af21c916f8b9524a18dc0453e36878526372d4363e15f1f53c7d23c776a9a6f7)
(b 172
(b 180
(k 0x246af40cdf2f4cd4dd2747c1de629aa5aa2a32a7898dcd4f459530f04de1f013b51668aaa5195212788a44ed284eed9)
(k 0x91365570956a90e969a224edf52d0d4c4f348c4449db235545143312461eed13798a96ab848b664e96c0543))
(b 182
(k 0xa903bd2c63435529b916911f43e8773561e4799a4aa4ef7274d11520ae5c9dcbb1f4a31fc8f12d2207d549aa4abdd0e3999a12143a9a772548b4648f12cdd579a31b)
(k 0xd576bcc21caf6f952938f649e8e81c6cf7))))))
(b 99
(b 137
(k 0x87a44c13351f03d9248722c4b23d92768faa112143a02488f69c9ee2463673a966bae443c8b3351e4ea06206c1274f6af)
(b 132
(k 0xeed103bd45112a4d9344af8d8af324f762c9c11ec99482be32f9284878d93a869b23b92268c7c8fa36688ee7ba32fb2e42e50e62a226884a4f635a3226516a118d930f)
(k 0x94a3ea9324a12bcd311b2a4dd7b843a03293dc8f2bc94a461eb9142799926995e6eb3411e8b5c9427395e192812bdbefb)))
(b 123
(b 105
(k 0x8cbed0f35d0e378563bb541aa99274535aa7aa44c60c6d5334f137a0623a81b6c3ec779091b18c7735d2da8b54f13d50e6b1cc40cd64e9227d9be399ea7b)
(k 0x8b4b4459f25c8e643bdc6b9f6319e27cb44ed10e968d54b5ee92a02236d943cfb494ee325f2a7))
(b 125
k0
(b 87
(b 105
(k 0x24ed70a8bde4248a8211f7bbec1e9231bb28fb1d49135c46d730fa688798266bdc29df6c91ae66c6e3a1f6753351b2e4359829111f66b5d0e0fb8cbdc545ae48c6cded5)
(k 0x34ae5f6879526097af724423f19035469523eb4c2a8b233a85aac90913b63680a5a399f2bb35d11))
(b 105
(k 0x4a8ee669ae1aecd066c7636369be879825c922db439ac1c5b6608ee2424b2a50b334d788884c4551043c7d9ad714d879f660a44d611ec90f78f9e6a1a4a85ae42369933b35ea63)
(k 0xfb1f4c5444a91cccd23e0867b19c4b1cda6269421427919c632445323db6c9))))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x20400300000000000000000000000000000000, 0x40000000000000000000000000002104429da031004000000000000000000000000000) :=
(b 115
(b 180
(b 106
(b 90
worker0.2.2.2.1
worker2.1.2.1.2)
(b 98
worker0.1.2.2.1
worker1.1.1.2.1))
(b 190
(b 96
worker2.2.2.1.1
worker3.1.1.2.1)
(b 200
(b 162
worker0.2.2.1.1
(b 168
worker0.2.1.2.2
worker1.2.1.1.2))
(b 175
(b 90
worker1.2.2.2.2.1
worker3.1.1.1.1)
(b 195
(b 100
worker0.2.2.2.2.1
worker3.1.1.1.2)
(b 162
worker1.2.1.1.1
worker2.2.1.1.2))))))
(b 175
(b 100
(b 111
worker3.2.1.1.2
worker0.1.1.1.2)
(b 90
(b 180
worker2.2.1.2.2
worker2.1.1.1.1)
(b 95
worker0.1.2.1.2
worker0.2.1.1.2)))
(b 180
(b 105
(b 163
worker3.2.2.1.1
worker3.1.2.1.2)
(b 100
(b 111
worker2.2.1.1.1
worker1.1.2.2.1)
worker3.1.2.2.1))
(b 105
(b 190
worker1.1.2.1.2
worker1.2.2.2.1)
worker3.2.1.2.1))))

private theorem closed1 : ClosedState 279 (0x30000300000000000000000000000000000000, 0x4000000000000000000000000000000442dda010000000000000000000000000000000) :=
(b 115
(b 146
(b 162
worker3.2.2.1.2
worker1.1.1.2.2)
(b 134
worker1.1.1.1.1
(b 137
worker0.1.2.1.1
(b 114
worker1.2.2.2.2.2
(b 144
worker0.2.2.1.2
worker1.1.2.1.1)))))
(b 103
(b 175
(b 146
worker1.2.2.1.2
worker2.1.2.2.1)
(b 165
worker2.1.2.2.2
(b 160
worker2.2.1.2.1
(b 125
worker0.2.2.2.2.2
(b 120
worker0.2.1.1.1
worker2.1.1.1.2)))))
(b 97
(b 131
(b 175
worker1.2.1.2.2
worker1.1.1.1.2)
(b 119
worker2.2.2.1.2
(b 151
worker3.1.2.2.2
worker0.1.1.2.1)))
(b 121
(b 155
worker2.2.2.2.1
worker0.1.1.1.1)
(b 100
(b 151
worker3.2.1.2.2
(b 163
worker3.2.2.2.1
worker3.1.2.1.1))
(b 106
(b 91
worker0.2.1.2.1
(b 163
worker3.2.2.2.2
worker2.1.1.2.1))
(b 118
worker1.1.2.2.2
worker1.2.2.1.1)))))))

private theorem closed2 : ClosedState 279 (0xa1000300000000000000000000000000000000, 0x4000000000000000000000000000000452dda010000000000000000000000000000000) :=
(b 118
(b 166
worker2.2.2.2.2
worker2.1.2.1.1)
(b 106
worker0.1.2.2.2
(b 100
worker3.1.1.2.2
worker0.1.1.2.2)))

private theorem closed3 : ClosedState 279 (0xa0020300000000000000000000000000000000, 0x4000000000000000000000000000000453dda010000000000000000000000000000000) :=
(b 160
worker2.1.1.2.2
(b 162
worker3.2.1.1.1
worker1.2.1.2.1))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3.result
