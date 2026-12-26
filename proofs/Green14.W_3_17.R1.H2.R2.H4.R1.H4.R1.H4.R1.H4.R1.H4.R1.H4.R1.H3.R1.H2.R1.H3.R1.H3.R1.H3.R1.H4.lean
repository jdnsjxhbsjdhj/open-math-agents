import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4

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

private def cellTable : Nat := 0x7f3f5f8fa7bbd5e8f3793c5deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56aad54a95429d4ca55228d42a04fa793a9c4da6932984aa4d248f472350e864220d027d3d9e8f0773a9d0e471381bcdc6c359a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a45027130944823110843e1e0e870361a0c8602e16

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
private theorem worker0 : ((((ClosedState 279 (0x40640100000080000000000000000000000000, 0x40000000000000000000000000000800821b04d2082010080000000000000000000000) ∧
ClosedState 279 (0x40440900000002000000000000000000000000, 0x40000000000000000000000000000020821b04d2082080080000000000000000000000)) ∧
(ClosedState 279 (0x40440100000000000000000000000000000000, 0x40000000000000000000000000000000821b04d2092092080000000000000000000000) ∧
ClosedState 279 (0x440040100010000000000000000000000000000, 0x40000000000000000000000000000830825b04d2182000000000000000000000000000))) ∧
((ClosedState 279 (0x80040040100010000000000000000000000000000, 0x40000000000000000000000000000020827b86d2282000000000000000000000000000) ∧
ClosedState 279 (0x40440100000010002000000000000000000000, 0x40000000000000000000000000000020821b04d2082082080000000000000000000000)) ∧
(ClosedState 279 (0x80000000040040110000000000000000000000000000000, 0x40000000000000000000000020820820821b04c2082000002000000000000000000000) ∧
ClosedState 279 (0x80000040040310000000000000000000000000000000, 0x40000000000000000000000000020820823b04c2082000000000000000000000000000)))) ∧
(((ClosedState 279 (0x2040040300010000000000000000000000000000, 0x40000000000000000000000000000000825b84da082000000000000000000000000000) ∧
ClosedState 279 (0x40040300010000000000000000000000000000, 0x40000000000000000000000000000824827b04d2082000000000000000000000000000)) ∧
(ClosedState 279 (0x40440900000080000000000000000000000000, 0x40000000000000000000000000000000823b04d2082000080000000000000000000000) ∧
ClosedState 279 (0x40440120000080000000000000000000000000, 0x40000000000000000000000000000000823b0ed2082000080000000000000000000000))) ∧
((ClosedState 279 (0x1440040100010000000000000000000000000000, 0x40000000000000000000000000000820825b04d2182000000000000000000000000000) ∧
ClosedState 279 (0x48040100000000000000000000000000000000, 0x40000000000000000000000000000020825b04d2292000000000000000000000000000)) ∧
(ClosedState 279 (0x40440300000080000000000000000000000000, 0x40000000000000000000000000000000823b0cd2082000080000000000000000000000) ∧
ClosedState 279 (0x2040240108010000000000000000000000000000, 0x40000000000000000000000000000000825b04d2082000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 82
(b 119
(b 102
(k 0x21cd275829ec3edde9e9827a8f62f0be3986e1586625952f3073779527f)
(b 123
(k 0x1151336fa2ef3445033ecd90977c91e6cba4f703e9acea4c8c62e8fe1ec6b4797607e6b1fc5745bd487)
(k 0x9728c8b1ec779465d916f921c468f62b8264d6a32ecb71fcce2595243841ddee93acbb37c415fa6a9d6414fb3cd254f5bea33ac9c4c9760ea9923cf6318e63fa5a86833aec99458749ea755489719)))
(b 164
(k 0x1d73340c4153e488da47bf44fb7ca909f4190e54946ad3d4f129c146d58a9e64983f89682a7c938184b3cd0524c354d2a323e4eb1)
(b 169
(k 0x7583f60a57454f6c140cd51d47597eb7434a910aa1a4e499468ca1a5493ead)
(b 149
(k 0x4642fd6e56a4e22e8eab60662a3683bccd908e92d6e1096a99c9f568f654bac3f582f108ec660684a22909ee3da1a5f952f5)
(k 0x11d5b8758aa7a7a906489e245952a32b4bf0977a87aa7d62889461d6a325d5ac3)))))
(b 73
(b 199
(b 167
(b 116
(k 0x1860a86b5d1f262ef445011f258a644f93212c9f19c9913caf1ad164886327d1ab9)
(k 0x7b8c95eab22cef2b4a31868691e4f8c28e84ca7dde19d46b12a419d1e4b94637c693f5221cc7f19c7b4fae41ed82309724f95a4583daac308be8b2455ebf))
(b 155
(k 0x3f45b9fa60a367890ed73ac21e36849e68a9277ea1a81ae4829fa78a8c24b2782a1a8ba065187ea0a51c9daa2d56eef2325c9765b8af5f875904e3414995a822e5a57ac55778a3701)
(b 131
(k 0x3bc5f83dad5272c5de79c0d1b09149d72fd222e3021d165899e4e8c95a558ef47511415354256aeb)
(b 171
(k 0x852be9ca024292295a3a51ae41edf2478b75c946c109213e875347f1a4c15c9e251bac2fe7216aeb2e4351851f60946d7)
(b 147
(k 0x41cef214415f278c5c54e4e5f9e2d738c459de5694a549765796a232e921c45d0574a7cb520a4f8fe43cac8ca8d72eb)
(k 0x15f35c27cd2288ea43932eb28c0494fd0c9975aa691a2e6bc0c913c42e55f45c7f215f224922122952e5432de06304f16bafce3))))))
(b 217
(b 155
(b 119
(k 0xf53acd4fd4ac475e68a8febf1175fa3a43c0c9128c2649f7a94680c6c1f78f8e9d6799fa1a45d27c99958fd2644b2454727)
(k 0x24e7e9e31516247a6a3a946489e30105f8ecb728e061828747cbf9392254bbc5a9ea6297e5b9fa30982519228d9e2d7))
(b 167
(k 0x13e6aae4a3304ab0e4c309f8d9163595657a64a92b4fd314f111b314510e4fd355723381f52eb94c95ab51ee1697222d5e0917c9af5f2656a08dc5d726bad63a7995abf)
(b 171
(k 0x7ca02bf0bf43a026292278b5ceb28c809f27994623ab511d57d1a48c9d4328ddeb9)
(k 0x414182855fbe5013ecad3bd070b92d49f4c9222e427d72ef414f71b4f35f9630338cf10bf2e90e54946799ae40cef35dd67b9c6569e2c50912d6065ca566297e71905404f9759e2d5))))
(b 208
(b 187
(k 0x172f538cdf3acf92648f28c1f2e9232f537cfb5c95aa93c413eab6088cba43acc27da7ca337d721eab921caf5f9ec6087aa5cdf3ec9f5c95ab5)
(b 169
(k 0x7b47caf054a324fae4af47e560f71147cf31fc8f5fbd55322e9190757c304c34328d722d5d6fd10e8b96e56946489ae5f8b52fcad41d197a9e2d5)
(b 157
(k 0x162c3354df3f51f)
(k 0xeba9b54bf0809d5d6789dedf0b9809de5a9ae51bf43991e3d8bf1fc972a44fad57249946f51de1df07105a1bad176a9e63ccfb20a2e60eef6f891bbc57dde8b9f64adbe75ae5fb27))))
(b 190
(b 167
(k 0xaf1eca927d1924c4ae064c88ecfdae88a3e50d0d7ca62b5)
(k 0x4bcfd72e911b809faf135416abf91a0a7e9aa46cf16bbe4e304fa3a439471b4ad075c95a8088da02b914382be51f6a96f594a347cf97ebac41d035c9ae5a9c67885c946eb40ce346e02df))
(b 169
(k 0x3b4f96b1b2b55b11740d720b2b947cf791afc2375f48d728fa5675bf4256595c85c95a5954d2b8bb5450d2255abe0f7055f95a7784acb2b93bd0d2b56af5)
(b 175
(k 0x22e94ba43ae561dbd42fdea759e248b0c2d53d6c8bf2d5f64e53d7aa2f012027a9ee8ba0a9296ed70f51d922af90e7888baac8f5fa3e5bbbca3)
(k 0x5cbf4df3c4d712345d728fbd4ef042c5e028fb8c75a0295a3e719e2619ae15582bbd1f4adbf271464dd053dce93ccfd16a4f91e51aa2eb5c882a7cbf38d8678879c150d404fd3c5af1b)))))))
(b 190
(b 46
(b 74
(k 0x759ed725b95aa324c2b499418da3c8fa42972398f54250d0a6bae5a6c9c67ac0482be4f6b5)
(k 0x5aa0c5aae47130c1ad5e2b294c05054441f5b2f929d6a499ec23a5f1ce528a85ca830507d150f5829f3292a4f69f28c4065a86a3a17e7b9ed01ac835c9e7b28ca9a085c94686abca94752d24e2287))
(b 55
(b 74
(k 0x51c74931ec35cf16f880c14d94950320d1d758832e5ea718b9214d73d5f2b5)
(k 0x35a5a7b2eca924c24dae1e2d73d4f93dad402b13c37309ec4b57959444a93592687039ca5728a98601dc14c27aae4f69f))
(b 74
(k 0x97259471d1ecbb0f73d4a33ad72439766b20c931727e84bae5ea719e21d69720c0ed72f538e02b5)
(k 0x2e45c9ed1520c1d5523d9464181d4f6af828121ccd68724c4043b318e63d926518b54f49930c4143e7b3c42e4ea9380f9ed6a4192278c045ca8cd697))))
(b 199
(b 55
(b 167
(b 113
(k 0x871fcef23c9328c2e8ce4793251a2c3f9aeb5)
(b 119
(k 0x9f529a4911ccc314a7f23c8703f8ed7e5a94a35a0e75a3423ce603dbe44ab523cfe27cb53394675)
(k 0x51c952ecf64794e8bafca504cad5d611a34932f9254f67b83e4ceb527c8f5294e51b04af058e327b558232ab3d9855e4f9228e946c3)))
(b 161
(b 116
(k 0x20ac53e4428fe46ae427e4e8fbbc264fe5c881254d538cce5396f01)
(k 0x19d3e4b2ac5351e3f906429e26b4b428d62479324f8529325190e675c90657a2c8c8308ea9f49c8d28d72789ec0a333ac4b92de4e0c23fae4a7314ad3f53eef))
(b 155
(k 0x49cf328d1b5c9d4f13045c9fa539de78a143d9de829e6519ae819e29538c4391e4c9ae5c94624cb527c8728ddeb1)
(b 149
(k 0x1f2bf40c2a6d57ca2683a0658bbd1b18a7e97e60bcc51daaf1)
(k 0x2e48540cf345cc10609857242be4a718258bc4b53dd1111e5c9ee839e26184ed727ba22fd40d177cb642d5825f8f9214b53f4c15c94e78821d3f0314ef12d562ef)))))
(b 104
(k 0x7b1fc16e4f77a3a578c6870953583aaecf64190e67)
(b 164
(k 0x672a4b91ec830d53f8a23d90a24a95214be5cad425532418e6588ea2fd0a0ea42afcf53d94eab09131a2a1d881c74b939a5a499060c68523487414831d4be082be58261254f69f)
(b 84
(b 167
(k 0x14d4052946511111559452556b0d0aeaad825c8953e56b05033a9572809196192b1d)
(k 0x3ad6a79ae52b088be5b26fa3a829d653a1c20a875796a52c041bf015fa54416367b9e2164f1236eb255fa414fd6f94ec1))
(b 119
(k 0x11539a7c10182bd56a7f1227a93e8aa1c67)
(k 0x17e53c04bb2ac9f454359ea7583ace67f3e5055aa64a90a53f952439260b12fa446110d439ea8e9ccba12c6b2d4a92550a0633fa1a3991ab521c9333b5c3ac3b4346b55839c348557926c3))))))
(b 169
(k 0x27cbf3d94ac1354ad3acb728c3d90ab52a42d5ea0fea90bf309ec3b479764383c98c73214871fc48dd28d9ea7da567b4f946b9)
(b 157
(k 0x1871d1ec8f2a4b5)
(b 193
(k 0xa99e2d544cb5304ad47517364bf46c4ac598295a89bacf33ec51c997794606d4fbbceb28c7f5347345572fd1466b85a9ecd51b4ad28dde5783f4ea871fd72df)
(k 0xd558bc51735d230bf799e28394677b7c8fa027494677a521e34d2e50d3be2afd0b56b839a7c5f93e7f1f4875c94677bd4839e2619ae22eb530c9f464f151d1f7a827b195c9ed5128dd71b)))))))),
(b 163
(b 129
(b 117
(k 0x6b15a93a06a1a3e5c9f519)
(b 111
(k 0x7f52a6c3bdf680a426ea224584d8b61b24c6b22e5a8746444d119384d9f48b8b9d44f8c29087f12c5b20c5f2e4fa4b88326c976681f8be1b465170d)
(k 0x186268c916a521a8301a59a9b538d6478fa4593abf1d49f05fa5c8b16535464a3528ea0f38f9ae30c4cff4f93ab9)))
(b 149
(b 111
(b 74
(k 0xd6f74050324a7badc8b24e8ba2640a1275096c4e06fd0b99394a4b9e619b23506070d)
(k 0xa6752d416acd869fb5744c6b1064f8ee4b9524393635886c4d032a5193f4a7411529303a94e862e86d29517869727d))
(b 117
(k 0x101484fd44519434ff07fa46868b85aae63edf16a91902558e27b9224ba02cd)
(k 0x8699c1474189833d44a31ec6b52ae4a905340952458fa1de5f27ca9434971ed9a495132a43e936998b279c345c8823e8493cd3330c7d4ab5)))
(b 141
(k 0x15a5b94e51c04ab1ec8f0f64f906558a32b64e8f81ed36a72dd7e28e7125a8f9b483444a511f86a5243e5a35a0641a227b2ad6aef)
(b 117
(k 0x1d6d11d67fb74711feb9434ef063bad46779034bc81c5cb53fdba1df038f82067aa32fcad2d5727d1d681a3e7790345cff47dba08fad6e69f37428e324b97e494975ab1d72df)
(k 0xdd0119d5259a85aa2c611cc6f869d235ae4ef11f3754a4297a5495621c710fa3ab745d2a5335685a90ea527cfd2b51903ec9c9f0fab54654a7ec7d72eb)))))
(b 175
(b 116
(b 149
(b 164
(k 0x79a6447cce298d63749914cfe3d8be329525d26c6e9362f8f65495b6314b5296e5489299d494a51d4ca72989cc2f81cd3299c75290712fc3ca6ae90d265369f)
(k 0xdd4852d435014251d364465b290a4a4263a235194f5314960aeb3fc2655129a1a99a1e80a4a3387b82a5af3))
(b 154
(k 0x1fe3e5ba1eef3f49e81aeaa8d4f60a98a260e2b7295132663aeb)
(b 164
(b 141
(k 0x47ca6aea7c2fcda20a153104d8b63e1f8f6998c65b95226e62829c4832ac1ce3a3287f27c7b99855294ab27e1e19c3f4346b24d3699)
(k 0x534d9a29945d0743c50dbe58a267e846a732b44c8ea7298814cbb2ba590f388cb4f4c96eeb))
(k 0x5bbfc2dd3e0a69f4c9163ebac3d59a7985d365250fc4f1c47b2e45f475d64bc0529))))
(b 123
(k 0x99097bd5154057a6f91e8b9ba87a94ef47cd527c23dde5c9166a936b10d56e94a4793e588a526cff6fadcad02dd3e7120c872648f77a025e92e6188727c9726d5a458f6cd)
(b 102
(b 119
(k 0x47439a2682bbcf73640ee996b96e4696283b7c41484f528e8ea0a7788c904992351348496a7a8cc14a6eb)
(b 117
(k 0xf329a1a2d8f33dc994d9fed74552d2a43fd9a19b8b1c505759be082b104d3360c79415aaef)
(k 0x998e261bbc19cb63ccf74d98e54a2a132770454c90e9b17c932a5ded722a41c89893a36569ea729ba8683bad1f11f3690e82936549274ac4714d1f4ca86cd3d44b4ce8390a8a93649a2e7fb55deb1)))
(b 186
(k 0x265363d8b2a5045a95d6b912c9120c8f2ac90a026e9268a90a5c986ad2a431ceb51a3a6ea5a868df3acdd4853654adc2ddba5c88f4b4c722c9309992a6d0d33952b1)
(b 193
(b 74
(b 113
(k 0x9ebad1f1aa399be6e90a14f5b9c487265d6ef3d4b9)
(k 0xef66972759ea6ea94d70eb77aac3be0a6698674a7a969ee869aa14177bdceb485ae7aab492a7a6c9e686a5a282cd3acdd2ea6ec14f34b5deb7))
(k 0x2943cc913a4f73d5864c9d63890aad47ca32a41c60a6693690877b54d7419d6b72e4b1))
(k 0x1ba0f34f3fdae0e6a53ad3242986b71ba619216bab4a70a7c5cff5b95a042af66eef4059a5c8669de7f9be5291eb721ca93f4ab033bf626ad6ba44b1))))))
(b 181
(b 116
(b 154
(k 0x17e565896e7ebbcd5404ff3d4476628f9051f56e1172744d3311d7fce532eb)
(b 164
(k 0x1edbe96a22368fa47c9937d4acd23e89a5ab1b5cb73fcd11525ba3e50cbd8a59fe732b37d1f4c8a5a6626eb)
(k 0x9b92a5a528be828fa4bbacfd3347b089a64d150e020ab271f60a7e84cbac46c7cfd799fed74a4f5)))
(b 123
(k 0x374d53dcf33f4993bc3bcf51ed4ecd2c4133779eb1f5896edf)
(b 102
(k 0x38ccd137599aef04ac6a829beef7592eb7294d530cd71d61b458a263ebaccd37dde94a2a4b986529fa6aab4f5)
(b 88
(k 0xef2ac6a9d67799a6fadcd72944c8873f5ae4298623a6e2ea1aad)
(b 186
(k 0x6a94adf374136b72b6026e9e647880adcd72cbaca93d47b)
(k 0x286eb2ac779aa20b2b26481355d6b730c256ef5b9328999ab135cf5043bbdae6a9fa799ea08b82b744d91696c04f7132a1bbcd54c5d6ad))))))
(b 193
(b 161
(b 119
(b 116
(k 0x817fb7c8d2b4b722c14ce63d8d652a64899327d)
(b 102
(k 0xf7051de2a9dd2d16c47d8e779fe3d905210799063a9688706d2d1ed1d828ff08d4393305424fd44d8e53)
(k 0x23c0d645ab50e7e98e6a91e408f64c890a64552dc412043e83d4c91a5ba95465899c44cfa0494b9ac531848b52814c7a328c220ccd131646aa26388b2209f44b519fa75)))
(b 154
(k 0x4dc85a27ea5ea99325881d60aa32ac832c53d4ac9999add13045a64ea4b92608d7ecb525484f53bc21cd649c14cead02de0a4bc783f516ad2c4993d47d46a26b5)
(b 149
(k 0x1329b42414d3f053ccbd071348823090545e6640879a670540656b7090c053d6aa3288a124154f234cd9984f9dcf740521446560eb51414ef40626ad)
(b 164
(b 199
(k 0x1052d4ad0589c60a7e9fe8994acd095c14e24c90eb70995ba563799a549be4acb758882adcab2f4a920cc252a271f)
(k 0xa5a04b1264410b7a98cd2c4ff20a4dade86710b582a96d10a2c14e28890aad296a79458f95b13))
(k 0x410b74d96254a3a6112b5b9363e9c41ff4347c595288e8ce63a8c8725c8f2a56e04ccf5366723d620d54da666756839a6c714845325c5f1ed6b01)))))
(b 149
(b 168
(k 0x1d477a0e4e8cd4dadc9927d132ac1d5ba83a6695a2ead)
(k 0x47d0520a7fae4a92f4b748cad4b413eb9a5a5a66a3f07405113746e9725195255880d14dd47d6b130975696e16b338f86fa7ca347c8b26572f3))
(b 141
(k 0x1013f51f41c8fb7d133540c3772dc7b47dfa36a2658a22839ee5289152c2654b233f51f4ac8fccdfe56bbcc3)
(k 0x297014152130d4a13682956e96ea22ff41d130b9469fa6e9ee164b147c715d49952c9b485fe89b5420ab93bc8e972b17f9460bf529f49d3fd86f523e16add05193e3a58a0a92ae50d7f9fadf))))
(b 161
(b 116
(k 0x5384d2d5d26539097424d7013bc256df7fa127e96289a0add08fb7d7283a4a58a264151377882cac20c4c19d731f26d32f3)
(k 0x8f52ae4ab2a44156e9094e529329aa0cb1047c15725696277826d32ef2b431e3e899329596e25ae5e69f0dd9a87f2ac8327e728f84b54ab92c51e1630747d2b44de719))
(b 149
(k 0x7fabf15037cc29f8aa325a85ac1515465bafd45d070ad89a6a4fbdc0df7fa9535414975b8d1568f620ea52dc82a7cad3f57213f0520adf3f56af3)
(b 141
(k 0xef5fbf513294d541c1dea35b9523d8915f962ff0f7619aa5192e52bd4b5)
(k 0x2fd727ac5cf753d3f4dd1f3bcb13545696e6a9df07375133f41a92e4f94e4c97a549565a85f9bc613bc8b2d40d6755f9e64198699528245e6a31ecdd16a05363bcc6b2d54a92a1a58ae5beff))))))))⟩,
⟨(b 163
(b 117
(b 141
(b 164
(k 0x274c529d3342c791f442ca23c97f0310b32a0e758ea52a4e81051c95274193e146a785a525f9c441e4a4294a7c8e915d691fd393ce1a25e1691)
(k 0x10b495010eb80875a9cab85cb4e928c4051992a1609151c2d094ace99eaba1229d42e5a6b14ea91227c9f66f97e628a521497244c16b95225a81b6e170d))
(b 131
(k 0x5c9653a6b31c2e58e0eb0ad06ef0a375b1c3a61684a1a7da025c9225196e7a4f9f4a909bbbd4a4f94648a325491921a8c9e63ea6aa52ac97639192a4852449741c1225d298d63ea9602df)
(b 101
(k 0x591e4a72fc910919e8e2122a6c64d677be420dde3982b8ff3d0eb2c9e29397e48cb4b67993d21e75a4e5353d34632590db8ca44bf35a643892b3550b2c8d742cfb48906bb)
(k 0x48aa499202779ae519525d8b905fa9602859728fb7cbb3abcc4198e8c8b69aa5a859521733d37c34546c703f9f5a2a93a85cbe4df264264e31942cd6eb))))
(b 119
(b 101
(k 0x1165180f9aaa2ca2a521a35a64bb2c8c71942c871ec24ef35283ee5a8b4353728e3261a16750f5314f352afc43632779e60fb6dcb5169f)
(b 131
(k 0x7d8cb0c9f214a91d61bf0144d0d6ba0e21a4d194531bd2f7f82cc342058e8fa3275059639ea97afcfaa5)
(k 0x5f984915284bcf552b6cc31f4ff13580a3e8ca1a928f75193ed73abcc14d8c9f651a6a6727d4a0fad71ae9aa4a4fa4e8b9f67aa94c3127465355287f464fa85a8ceaeb)))
(b 108
k0
(b 123
(b 107
(k 0x18719089985863eb14df3cce33f421687969d21d821e5a3dbec8fbd4ff61916cd)
(k 0x1ea7d9ea5e35d762330d1edf277a74851ea4e9ae48a529aa4a7c90a8c9d21eb192149142c7f8693d494f721687cb50d77b3491a1e7aa3294a2e7d9fe6f91337d8a77a949f))
(k 0x592454a6a81d576d1294999e26686a208fa12616d2475b7d331b4ea13b2730cf542c4f63285bacb2995582c926c32754e7993ec1)))))
(b 157
(b 123
(b 166
(k 0x10d66a9c0b64597e3eb12ec308e27f922899ce7d88691687904591ed1b1ad3331deaa5)
(k 0xa550cb10dd8e9ee86bd4fb086a349d3dcfb47556fd080956c39793a5b93e458819be86cb5554745722c7f588d6c5206489ea5b93a25a5b58a0208fc3e02b121ec33d54ecd))
(b 131
(b 113
(k 0x1013552d3a50d37414e86a1e5a939166711549843c05153ee5a7a9e674916f106a9949696947e1679a6a7a90471549166e9d41b61e518ee1e6e707d96d0f2d24c829f)
(k 0x32856a7087cb6168092286b34dd09748a3e75a066e9564193edf))
(k 0x3a9d6a53f4cd2ac9119a3a8d6799ae334fd48adc930eb33428d23669d6712164ea456e49896a3b0b2163cb349f2749158b54f530c1f70b404593d50d20c912ad9a60a9ce7)))
(b 169
(b 123
(b 101
(k 0x18c613761e2099aab2c4b91727722c246b73b9a218ed53dcef879ce14b051a2ef31dba4596448d6e82a5e7aa367da16799ce2aef32ecab43cdd164f568885c14f53ecd1214cd43daa65)
(k 0x77b74116df1049739cfb43c3458e2091660a1e5b9fd4af327c10a82adc613cdde458f610d2c932f5244b74cc8510b7b99556cd))
(b 119
(b 141
(b 102
(k 0x1defb4cc548867787d9ec5b22e0a411de8a9f6798f645ad23a5455740ceba8b5360a65)
(b 179
(k 0x545193cd31414f50ef3793a2c8ef54a4a869336919c2a4d733)
(k 0x82d14529531b48d13264fd4cc3ad4a670a9a28e21eaa528cca3b843516a5534ce4348b1ecb71d2a91dcb3190f52c9f651aae28cee354a31a4993f4ca91)))
(b 101
(k 0xfd42c7d1dcd506f6a9ae7a9e6739326d994232d5329ba7ea4406dd5e5319085b6e526a9f7053ccca9f23268a56739b685836e16b722cc727cee3550d24e31b1e8a1d293a2d4d42cc73bdba59)
(b 161
(k 0x195273554533a948d2c4a9146689ae105a2b549937cfa13146a8cc385831e6ea6a8cb72c4991eca98c9d45160a849e6779f69f)
(k 0xb7099a94ce548a5b6d1b079329ea4cb5c25e7aa948d46cca3b96e58aaedf3aa16f3))))
(k 0x834e83acdf344b278aac834c93e48b047a824cca7982a969b916414ef185d6608e2619ceb12a42a4990ef428cd276168c9fe1fc6b4cdd6710a33a59a35a327ea45aab7)))
(b 175
(b 73
(b 141
(b 123
(k 0xb69f1cc852450d1ec8b1ac859ea868f62c46d2152f57d2b1eddeab)
(b 119
(k 0x2567aaa41328b528b696a166706b2a5f61026b22c5b21d469112d455b674833a2c5b518f2116411e4a321c9496cc220aef4b4869f)
(k 0x62a650b2147927ca92ec9e89a49a1a1df0f244f528d156f8ef1647927c19d0e278f2399f674a6414dea809d2916a84c9528abc4145164990e1eb0b7799d8ab1)))
(b 131
(b 113
(k 0x1328b43487164932a4b70e985a2a82916948873d52b48d2977bc45396e31a3a86916bf)
(k 0x4cb44e7414b93ac265e243a1e75a94d700da8e0a1e277cf52d4750d31cfa1def142cbf4c8a5265196fadca9))
(k 0x344b130c1fcce489fa4fae45bafca7)))
(b 85
(b 131
(b 113
(k 0x434f97eef4b5693c48b4342536b78a3a6f9ea739160f150ca2ef2dd3d22d3e86829e3ae73d50d22d7f0f16e5f8b6779e22b90e49916dd)
(k 0x30dba8b9e266972bf28ceb1dc9f29c4a5de75a3a79877a8cee96a1a3acf13bd27028a8cef9e98e86a0c52afc3bde696a1a9f878eb4151d31dbab7))
(k 0x2e4bf16275c3c772a407987bbd6e4c9525c9ea5d94a61b3493))
(b 96
k0
(b 141
(k 0x997aac48523481354bf1224fa5a5d97e549dca5042d52f127c73294bf589770f)
(k 0x294b72ec9930c16586b129cbf06ea8c27e1e991dd6e5c8c2459be3ac592fc9f143779be5f84fbbd1d73a1a459527ac3c21a2a8c90f969e682916f1589aec5)))))
(b 181
(b 79
(b 123
(k 0x73a5a6d375623e9a2618f64b9fe6ab14a535c6b1d4fd1ee0b17b96cc31ec7d2154e6b9765b9aacd)
(b 113
(k 0x53c7d0b35ceb1d43bcf142c5f47d9a759badf274e7036c9e3e8c8b28585ba16ef4651d22c3bd6e739329f2a5d61d254cf43ae0294a2aef09f2f8c65590e54cb5e2c5)
(b 117
(k 0x10b35c15d6378ea3e97666b54db02d954f12ec6d4e94e518fa5493ed10ce0ef51bacdd3e93a5493e0829f4c99ac5)
(k 0x3ab55464988d0f524da2368b2994154344c8135ca5033a6475859bad55590b5399ac1))))
(b 123
(k 0x35d4ab10a77398668a164f96e4287abbc1bb1d1d9dee7589aec508eb5cef30dea23ab12ed2f29dce18c7b16c4f164a768a741ec997a90a5b94ecd)
(k 0x165326f9a2c128c3aadc66a9c9f2a4a539cb10eb9e99a6f83bd476323e9f52d0b6885b3bc9f47c4b54375a5650c8b89bc4df11d759def525a3394a8e91606d1d22d3ee743562c5)))
(b 119
(b 141
(k 0xf5529531942c0f751995163acf5549d4bf)
(k 0x2ddbe5494a752fcc303aa8e0a73a742ddbe6bb14464b21ba6751a163b92e4c93a5395220e92b1cb72a4f53043cd053be3a29b05458568ca7a414f3639527ba8ceaeb))
(k 0x3ac534c9a26e93e4894ec1052bc58a6ba0a0cb4529d9a739e6bf1dca903fbbcf3415a25f92242cd10ef68baccd37d8ab7))))))),
(b 111
(b 169
(b 176
(b 108
(k 0x25c2d191c475119859dcd711c8b0711d61635d22688b287)
(b 92
(b 204
(k 0x196970de1f8ae2792e830d12c85ba5cc31f5966ac6491)
(b 228
(k 0x90a4ad11d4eb25d290505a24d41ae2173713d4eb37cc336ceb271b6419865b9223a84bb2c97190fa7594a4e9a26d8a1c85614a5af0b)
(k 0x4959648c9c6aa4a6892319095c2c1f5a26592319928a09232707d6d96f0b30c25d966d9871925d3483)))
(b 204
(k 0x32c4f164eb35c61214d10851f89e4ba0c35d6e68a441be752352e5292abf)
(k 0x6f8cc94871ae43a163494a3ea3275015e82abdb64a9107a9d5ae3e94a4aafc172d72de4e6893a6186f25cc351e322dccb1f42bb5e160f53a8fad72557e4b))))
(b 192
(b 186
(k 0x1ea6f06e4b8de3e9225fd3425d86c70f5618b28597e949229b32445cf520c5948d114a5866a80da696d96517689220b2970cc7d1b43711c2720c2c8fa57245968b)
(k 0x197092fc5b6160d6eb31d7ea885e489075522c43e86a6a164888342d163ad2742cd124537411366397e35c8ba084ba44c33acd12fe9af3))
(k 0x1d6cb344bf3543561665ca4949d68b9a22ba6f5b4c72a5eb1940442d966b90b245365f8a6a4ed734435d299cc2cbf35a7af7)))
(b 149
(b 97
(k 0x1254f51663a0c7ea069104bb2c87829361be750973ac1499454d65498f27)
(b 103
(k 0x21ef70f785a0a759e67a9c5030eb939365498e45a6b09082bae7a83)
(k 0x80bacf742425ca941cea489070517e4198e2169b4f4bf20cc73e827b0545b2cbf085c96da9ea6cc7389530f24a5ba0a48863b0c891f50703)))
(b 161
(b 176
(k 0x9692c9d1b196939668d8ea5f9423ecf50b13d4a98609ebd64ecb3a8b7294cb09568cf47d41a168b196a9)
(k 0x46421ef5659a225ca936cc331e32e92fc22d2a5c9864d887a5d963e96e26e1608b4492a50a66cb21ec33a98e30c0fd2e378ae8b1f481b1d0643d7f25))
(b 153
(k 0x92bccff40d3510f74c2d111161170346e3285bd42569aa1a163e92281893a24771d48754a1e24b0343c752450b053bd52a3e92285c6d1705)
(b 129
(k 0x20aff45d1949ccb40c12af79398e81b7d070734192e50a9a3e97e24b194d90f1ac753fd0312512d2a81c64572847d4598ef5)
(k 0x122d120e2161d8fb0f7a9220f590c2cc9214df054a850385a7a8c93641c5c91087c151b3a9228ca06ff6a88b23282a8491045a0e0a7ea36950a98592b0f68adce7))))))
(b 101
(b 135
(b 181
(k 0x8b389d36d13d829ea0384cbd4e73acfd3548a91682c2ce236cd53f52a750798df059aa0211b37c144a4de8cbd51735e7a85a2a83)
(k 0x9530c12a75b79e6db45e0aa8822c75a6b6e16116db09597bd4c9444d13ccfd42c9b41ca98cc6c03ad34a96dc14a18d9ee7e9d620e913d4f739cfd3ad1220b1b48d2b35cfd3ad2b27))
(b 143
(k 0x1f26920a5ba2a9e9d2879ac11b349bd868b1f2a908cba5f25ba1e4d8fa52c2c0f4b79e92a3e94a7ca0c23d2a91)
(b 147
(k 0x3a9fa6b31c910a7bd53225923193c4ff35c950958281a491829ee4dc2c9eaa6509224dc65f29f885a847187adca70b21ea5926c7b31e324a8fa78942b1)
(k 0xf50eb246367e91b78882a167e9ea89091c152b8c9fa1530585be4f16dae4a70f144dd622c44c713c5d627a3a9b6418f7197ca64792543a9e2a129dea28429deb193cc8914287c15cec3))))
(b 91
(b 176
(b 108
(k 0x43be6166b92ad510b7c90e6ba36739beb932ca7294d107cb2db67f8b96b897354b322c8f13b7cb6d6e91)
(b 92
(k 0xff7a9d25cac43ac953a83ae6a7520c2e9bd1952b2c11e9120d0f6a97275897255272e491659b6b71b6478f93a9ce87880bacdb0361b89e73cf506c3)
(b 84
(k 0x232a78f280be49511b6ba4e6f9424186da0d4e3e522cb0a1a9d1b418db8ca4ec3051cbc8d2548532df2878254f2cb215d6618f935446cf97a9468790b5925e8d8de79a7a93a7e42c05aebf)
(b 76
(b 204
(k 0x1d648a940976bc9ceab935407575c64d765875244d76aa1e6dadc4b87fd0cdf419cec31867c92a5c9ea256cb46c857588da95091c40eb014b94a488b71d57242be5aebf)
(k 0x14a91049d2edb46cdf3aae50b048be5966b9be85adc3ab0c0719bc6dae529fe4a9867390a5b82e4a346baca53fc7d2140d5722e9463896e4294ad730df2bf))
(k 0x4c9dcdb16e2ba3c9512a529d65b8ab35cdb2e4c33a87aa949504f5292af93a57e6f)))))
(b 161
(b 192
(b 123
(k 0x1013d41eb114f5f28da0661a1e849acb10614683e4af014251b6b92a6190f58a6c3d5ae81a8279a56c7)
(k 0x26ac32dc24f413ce0284aaabeabaa6936cb2c4d1058b7d1b44ce743d86688f54050f0f43b12ca32542dd562ba6c8314a3a96e8b65c650b))
(k 0x80b5d191a249c833d5960a5978eacb31c4b2dcd120e324851b44cf92dcc75fa1658ba4f3))
(b 166
(k 0x3e4db3fc6db44c72c4a694a5b92258a6adf42c25e4a8aa6abe846d7f2549cff17f0b25535a6952d7)
(k 0x5cbe491284a73d4e737ccb0d548962889ea6f9969aadcd12fc282f99ca125ca2a9aa364192ad7))))
(b 161
(b 81
(b 135
(b 192
(k 0xa30994d94e425421629b37ce25fc3c16e664da4e5f8994fc43e0b336fa548c882b7c990bf42d2e43d34d61f45942cb125516444f342c7a946358f24ac6536f9)
(k 0x14f0f4cd0952d3b3f50b41ca103ebd5f24ba6612b2f22225a1e24efd4cd2b6d45a0e50943534950bf7ccbd073d843e66a73e5274ed4b37e7b05))
(k 0x1252dcdb03d1c4b187a0a739726f80fab98ca65f20b13d936f529cb950b0c13d6b9c61e127a6c952a748712c4d73d4a1294e9025ce26ba68f705255f2bf))
(b 123
(b 176
(k 0x13d52c0c16e714c90a0e29728cb946be435e7a25725a6a36a113d37a4a6f8689eaf937ca1a6a3695)
(k 0x237214f5131eaf91039ea324a9e69fa3688a9a84835e228d2dca1254a3294c32566194a404cb3d5592e4a14686f32d2b4ad35f325))
(b 119
(k 0x40adc8542c8d1f4f1)
(b 135
(k 0x4bcb725c6d0a35b9428d0f9379d292a545ba0a12eb72964b0b02dd2f014644954a8ca4e4bc167a83)
(k 0xa120a09999cf44ca851b40c591c506a68fad13c42860a6f98e242a6a64265eaa18c9ce78b0d0b)))))
(b 135
(k 0x43cd79291b3e5078290f858953e49b7adb41aef53e88db7cf54a812f197aa2f250bf4b9170542df34d)
(k 0x255b6f52fc203257c91946c63a550529c976194258a1edf42c14248b7d6e4c96220a48c6cf14d4fd5c882c943ec6d2745421f4192a6d7ed7))))))⟩⟩,
⟨⟨(b 123
(b 149
(b 81
(b 85
(k 0x59a450f04bc9602298f66e92525e1e0f68714d0d12f3790e4bc065ab51352b64a4bdea87a1a8bbcc17d223990e529324591e23e5e3cd2d3dd1520d2ed3)
(b 169
(k 0x4bc28d4a508434df554b6da1172aa8ca521e82eb37c91454155361cc55214a53598e8685916c9b224d5436824889b25d2f2465aad1413de422fa726ea4a0be3b3fc9180a12b5)
(b 155
(k 0x204a13d52f12d869ee84a1e0bf2d4850943e026ead48484f22c9b4bc97504b592a5af30809c64a41a7a7b8a091f254be5a1ff25848204e2a1b1d2f12e63a5f2d4262ad3)
(b 99
(k 0x14192a1a7f9eab50a532a4e4065a12f80c967eeb4251512f23d4ab3a4e8b8aa435ea48bcc9694a8da129fb4c242731d90621a7329483a0a127fa2b0f)
(b 92
(k 0x15cd320d1b06f5aa46879fa46c83699ef21167698767f9fa879d70914d97a36f3076438aa2028f529232d)
(k 0x25a3b454d34f4b50824b4ad43e2a5a8156cea149ca323c8128e911941cc7bc290ea59098456936449ba8a84dab54647875c353d3cc9b12538ad54a6f))))))
(b 85
(b 111
(k 0x16a9f2848b10aa512f2f9663793f37045944a196a1e3893f4326c0d685529022a936870be87a127c9e62cc7721c9b1be5b0d)
(b 146
(k 0x10a879ec250111f5160230e8fcf48f2661259c94f30879c67225e854dcf542d1784bdc2665e10e6b4be7a4b90925d8f150913d91e23d1f529024b86d2848543d0b23cb525c8943842c3d17225332d)
(k 0x13301434f52021ee8731d0d42c21cc24cc065a7a840c34511ac7a9030124a73a36979727a902879b84cbdd2943447cd643903013761eb5)))
(b 105
(b 116
(k 0x184be37a148b1ec298f637c7c20dbe458f61c4ad3d4de7cc3480a4a04f44a1a38c04de69a643086d18485144b2248613281be032518436c6cd53e4e287)
(b 111
(k 0xbe8b50c8306d429130d2441cc853591687)
(k 0x852644b5328728c8b097db53212a1e898991850f21e8213297c04f579a241c50e4881b48535a1d324489695c5f20d1612f43c545122d1f2641968655cd54bd0e4ccb4c2d3)))
(b 111
(k 0x1be4f86f27caa458184da97439c4730a2298c21b5be439aa40a8491)
(b 116
(k 0x6326492932d31bc2646f8093e17c9f1bc7186b1c19536849a648a2e878699850145d0f389ce87)
(k 0x1c5132844b64a79a43174245052b898e20ab6b4ac6b20295cbdfa798fd48a2437d4248848cb5327e899449150c6439c52f1136aa5e7588babc24439be4591e4ba5e4ccb4c2d3))))))
(b 105
(b 155
(k 0x508e325186026d030cbda6f14547d08ac046169a1e7595a8696a70a166ebfc3d4fa359d63892a4887d48ca12448ca1ef53756a4bc7156946f9)
(k 0xc2b543c8a9ce7c96a6ebfc4bd0a898e20c30f3fdf2eb))
(k 0x2e4df0b93565a6ead519264e13ccfd08fc85728991e599461c4b91d4ad7c87543c569b5172f4b5092b8abe5a8828b97a50c7ca36fbac89)))
(b 119
(b 149
(b 81
(b 85
(b 116
(k 0x1bc6b13c5721c46d2f4960297)
(k 0x25f274dcd91354de1a80a3e72880cb4e53e4f546d0989bace73c44be2a8fa42889ce4b5ca8484267b1345d1f46c5192b2f9a8444c32d4247325de2d312d78a4a73a1af3))
(b 97
(k 0x639fa6f14c7596a435251bd153cce651c5c1d6c7379ca5a916410a6a5b13699e6df0b51865a79a2af1089d052d2b5be21d1691)
(b 169
(k 0x2ca4eeb05593ab4df244f106ac9e2a78a123093272b4c25c87a08be7fa12b5)
(k 0x9a9552f3c4b5086a648b9f9be8491e7886fa243f67e992aa5a3b0ca89a2a9784ba05be2991e4897c5690e25897308a60c341456262d5164893744d1b47cdb3c5be71))))
(b 97
(b 116
(k 0x21a408f65f113266523d9be79a7c2b5160594c8a21f3748137ece3e8355ee86ca53d1be56c04dd3080821f569bf014a64a87)
(k 0x4948909f4cbf4d536cf3244f109f7ea74455b672a3e185327e84850e9e9849d78b4c3592239a6a141869cc5f21cf34f916ad))
(b 85
(k 0x87309524b93248912d31328dbac1332d2a45f72ab44955a7890e73a3e1d76746d1f424f139d32b5)
(k 0x204ad36cf10b2229b678c4c911171c55a2b4b548a2c328aa48882449b699032a656a72a4e2d5b6165e2f9))))
(b 153
(b 101
(b 169
(k 0x7ac648c932959ea5503bcb622f11121c8a22c9523a842cee918d6592555a1193b9646b1ed3291)
(k 0xcb0d4541024595c6d2f8de2a932122c9264ca78cb4892328b88c9661675ba442d02459227892742cf145d92711f69e9925a91695))
(b 97
(k 0x910da438b20da79c7d22890de2591635ab41ccba31d22af8b6518df3cc913e55f47cfd0fb405196fb4cc9369d47d93210e9922cda649bab507588a0279896c44f3405175aa2af1)
(k 0x2ea2475244b51a63284bdf291448f917d6a6d1c47c8ea798e2f1)))
(b 101
(b 147
(b 165
(k 0x1d2991c47484262f3d47d2141d01699f4fd096c5d21425192847b1c41327b96a4284a32258a23a9f5a68abe44f53e3d8de4599295)
(k 0xb5202e547c9f1cd192642653e64864cadca3a95445d1b3fd014bd1f3a91f729f42a83a97c733fc7b4ad6a3e848c6c9b8aa489faad45c244e63a8753e8f6998c952f9))
(k 0x119154775693ef947c699b29783ea65f24452a83bc4a3))
(k 0xba9f2d5073f426519359fe4f89f9cd1f45c1bcb6398c2249464b9f4ea5ab544a499309fa25287264fd1177ca7a4c8a3be4c291992d56984c98490a029ea3264932d53f4df5a9e6f1))))
(b 149
(b 97
(k 0xba6f17cfd21cb30be418b6398d643a447b92143d1786a1279a7c1ccc98693243a4ab5)
(k 0x55045868aa3dd0d155f2591041553e44922851165aa944253e8690a85a4e0a341c34f7425d65290d455097981fa0c0ee997c90b43294a939e5a7d))
(b 105
(k 0x3ec2c5d214dd3ac14683216861469f2cc918690ef92d4e7)
(b 101
(k 0x1069928c23273154a125485194b59f828e328392a592d4d221aa32d49f2a416a64fa2327e92d869529bb2422e5ab312d3ba6522f9)
(k 0x4f96a27cda50c9f4290d59be48c9325ab74868368e70d2a4428e65b4f96ac9)))))),
(b 131
(b 175
(b 117
(b 129
(k 0xa30b3cc45e1693bb43bd11b2bc49f1190e86623b394b52553e163bde2eb)
(b 179
(k 0x8bbb52149c994bcff0a32abc50d0e24286a288438ba1a4bb34b106521517669ba78a0287a3a0a32162e93cf4b174b542233d43895bbc8f404660de711648727e727489ea964391a6e9c49925e9eeb)
(k 0x33bac992d54724239bc491355171192d5d6789eedd093a1c512fd0a5188549ceb4c8992153745d473c45a9e2b138bbc24ecd3fd3751d172c5de2d4bf3c60263893c95193c5471f)))
(b 113
(k 0xad14f234e252bacff47c85b54bf0d54684fbbca23494a42946f10a5a1a3e639264695a12cbf10c928da9699d113c50ee70513b93e0f5a1a165927c87758da8f8779cd2f50c8778a1ac3)
(b 111
(b 129
(k 0x4ca7cfb3b5213d4f722d0d4bca18a2aba1a4586a22e513b5ea8da5f0b04596616908ce4f8da4ca5eeb)
(k 0x2172101462f0b519d61a89f4cb34e729427e3a5290e339b28c96a4ca162164fd0c67265d6d7))
(k 0x19c1eeef464d73c4cea512c8342c9129c186f5264e7529e26691a42afc6b9324f91ab5))))
(b 163
(b 117
(b 129
(k 0x43e169ba052747d17104889ee8f9ba3693e75b444650b75a42339ba938daad)
(k 0x3ad372152f050dd6712161eef45c1c61e979fe8b90add0909a45168a1e63c7c1d74338917215a24883ad0343344ef1419ebdd375182ad46eb45cdd19d0d1455b0b))
(b 111
(k 0x75b3459c71289461f81fa2d4a3386a4050b12f89a86f724e8ba16eb3a8da24ef745d1186b5c3ac8b0b6b2946868ba4e2fd0b4393e7b850e167aa36eb3dd273a8da09f6c9f6a54452724e6d42e1ac3)
(k 0xeacd5f9d6a730cb50670ce7897ec317ed73bd7a35d6a4f8eaa5)))
(b 181
(b 117
(b 155
k0
(k 0x10b5ec13958cace24c9868d9020a27146cff2c54f08bce567388c30ba1bad0d33440622051759d28ed0e167f9f6d5090c05e26e89ea7d2f52d21375d61119eaf619bc58613d7bbc41925c3537616d1))
(b 113
(k 0x2c9870b2948747c28bc48d3fcdf2fc09cc65871d75a3e7b9def5087539d63386a4693e3694342cbf11f38a7cb528b9d0d)
(b 111
(k 0x75bbcdd39ca510d779e6739aa4c86aa650b39d13038a2ca252d0dd6d709f3d54a08777a7c4b20d2119dd67ba1ac3)
(k 0x10aa7113619de40a94d135c7b9864e9e2538d739d4a6690abf033b9cd752839a945743532b5))))
(b 117
(k 0xf7354df3bcc309e9dea34b4c73a874d0d016abc44f6127b87bcf5de13d2054763094872c60a91a93ab616eb)
(k 0x759861def544de268a950b35c1e6f529cf152afc9127c6b9d61ee78bd513344d73ad86ab0a56b9ea468f2b51d644cf542d3d3a50d444fb61a52809de6e9bead)))))
(b 141
(b 111
(b 149
(b 175
(k 0xb53ad1d1278696a4c974365ea7596b21132f713277a4a7ba7c0b243b5a4abf88a3e4eba191d7a9ab0b)
(k 0x1bea53dcbf3541eeeb6a96a5fa263de16f910d7b8252af37c356a7a9aa465093ddd60672d43616ed))
(b 179
(k 0xf303534f54c52d43c3d5f281886869eec32bc145d6489ea5794e99010e7219bbd6522e067c893bbdaa1db41264517b95ea3)
(k 0x6a99c7a9d69903ae26717688ba6e7a9c606ef050e32ed46dd62065527c6d43dea93922c30f24e84cad4613edeaa39ee2648ca26ed1471b45c4ed32d512174bd5d6f9)))
(b 123
(b 167
(k 0x1474dc4cc3c85a6f1b45d0302be8e412a93a4b8f2489da87b0c2aa9722a064c8991850b25d5e8f93e5d96af9)
(k 0x43c1de71769d20c2857c8f343074b55f29108fb7dda859ae2bdf261c4c3c88b9646b21cbd1e50a6182148aef2643a62ef930d2303))
(b 107
(k 0x7bc2ca537cd544d01057c2cb57aa8689c6c910ff489ea8f85ad0dde2bc851ecdb1d4972728097a7abae16ed)
(k 0x28c2367527cd71b43d57bd4a52149110142d2275902519f6051a174342a4e711b517103519d2916a885a64819de913551f185beb71e49d))))
(b 123
(b 111
(b 149
(k 0xa54052d3742c4ea86bbc7aa1668bdc3dc332892f439aa364529aa1f8bb2f2d49b95f0b3a9574b4f742d113561aed0f730a1642e325a9e61eb19444f72bcf3869b2f9)
(k 0x6e9ea7cac43e45b6883de1e9d154794bdea58a0648b0cd5))
(b 116
(k 0xf13e40b777a9458b74af25e1e09992c050f3d5f2df3b40ea9726467809de869f22e896b9ced3e4dd0baef8783a94caf374990a53bca64cc3dead7)
(k 0x1eaf93c4c31f2e707b294b129dea12f61aacb17390230da30f05bc3dbe739251fcd17c9e22c5864e8475ea73a3668a947ca1e7aabdaef3)))
(b 129
(b 111
(b 179
(b 112
(k 0x431bc9d3cd0d4b48b15c9f)
(k 0x13d8789ca972d7bbb4f53cd273e450cb16b8aa4886a35d0f4b49121c0c16259288821a9397c88ca5aa1a2e7acf513484f37682ca7f3d3e4438d87a9320c8a25509f96c432cac606eb))
(b 163
(k 0x7a93b1949cef07bc3d3e7aa4ed711743c4319d3e419e6d108624a7f45d214b4544667c9b53e2a31328d651b48b22ea69d2f91174fac6a6a6e7acf632eb)
(b 143
(k 0x50c2195e41a4f0f4b49110796a1e7583bcfeeb4b4af2453f1b)
(k 0x132f34ecdb45c0ab19d624fc64839dbac46dd658a067ca4e488eae723a878f26ca4e739f26d9f60b2a19f279485574ac8ec0c9ea331b1d5d6f5))))
(k 0x37904a32f4ea5bbac931da859323b50f1ad6e52926d12c491))
(b 143
(b 111
(b 149
(k 0x86c9d173cd09076d0e4a79a1aa5be50742c5ec553e4db1d4b227cf71750d768a1be4eb1d5321f34385888c051d0a6858cef7435ab0f)
(k 0x76a2edd264db39cf32944c873c6d011764ea193eeb1ba4e94a24b277593ef9))
(k 0x7ba8c99038c3dde799b6b51da1d4830ce358eb278096a0feb51d4836e93e8d838c6d1d47c9d8ff0f28c8193287a3e97c9ddeeb))
(k 0x216808418927f1466145df2a5a42589af433d4e7205d64c93a4894e1f6df374b13d4e735d2d3bd070a385a0236a2e5884450993a3280ac4831c4997c885bddae73bad5ad5))))))⟩,
⟨(b 97
(b 166
(b 141
(k 0x13eaf3ac3ad6e56c6440844ade6a569422b4af938ad154db2053edf3f4266692a49b758da608248cead305123d86f27d5ed13c40f5599a63e99936bf)
(b 155
(b 125
(k 0x3ac7c8932cb92044d63e7592647d2f1fc5b28c55205129f374374fe0993fd7e3e759aeb507f1953e264b947cf5449526ec9c14aa13de6690a266e902f1)
(b 117
(k 0x18435cea309728f9ba518ff350b93f95a449b69f0750d58657972448618f9ba7d8b9a3e751fcad225fe911064f81b70d44972d7374ce3fcdd3dd1f13644c94fe7dad448972f1)
(k 0x6dab41d63e17244c3596959b6d73c42d5227a8fe122a74fcaf2b49f1124f9131ac8948cbcda112a72d4ad12552522579d4dd7f86eacc892bdae16a539d4fb475e2c3)))
(b 149
(k 0x45ae4c13d491374a530ca132c1fa579d6b768830bf5965298614a3099c9f3c4565414d60e7e9bd7321)
(k 0x1726eb04b73ac5ca4e26ab7838da89912619ea4e8c212f7badd670fd9a9868cc84bf1ba60c4dfe143908ea34ab41a6428b9bab72fdd6d10c32b4b77a8890af379d66eab46132c6eadda24eb6cf1))))
(b 154
(b 161
(k 0xc101d4b31d458de1d5beb92bc8936c9929cad0a6bfc8d57d173d55a7e85aa1c6f1d48c9065aa2c84b7d6ed1089bfcdebf)
(k 0x839fe6a96ead35cdf3c445dee77a265f9866d9ae186d17a8f53c410ed19b982f7424ff6fad4649ea444ff3bdae5f9e2e125a658c2379aa485ae5f9e26d8d789932fd))
(b 141
(k 0x59b54bf0e25b9425794a5682255e6d5fbac9d0d5a3828deebf7f95a6d87e97f474cdd661b444655a61982529e25086b2b41b512af28d7ef5)
(k 0x8bc84b97ea329195ad536c1a670bfd6e449aa6db448691660d0d3de7aa0a3216f332fc2bcd6b951cad9088ca8d1f899b627aad2742747f4f8ea8badca7075459924eafda2eb))))
(b 91
(b 166
(b 141
(b 123
(k 0x8fbd4af49cb755c75104690f517d6e2a9325794656bac9b)
(b 119
(k 0x3fceb16e259ea5e9470b06528d825699c17d522045713c8f2bd465b9427504f5651d3ecca3a847dd683a8cf5348b71940b6a367a4e979076b9d537608939d53741cd135cfd3d4aa9f)
(k 0x1d64cadc579821433550c40c2cf55b946df49c4f986d13f409f3893261c55016fa0e75a323adea07a75af47f3d53b16ec12347a9164f95616ad)))
(b 155
(b 125
(b 102
(k 0xabb5d332dc9942d2f09977902658ca52c9c3de5e929f677a5ac30a59385a3296e44cea659871f1ea9d9ae4cd1f92946db)
(k 0x12545bd54ab52e4a32b44994a3a9b6a702f8ce37ad50b528fe6194e3a91eb7))
(k 0x1161eab56b97a4894e93a9447d7a0e81d5466dd0d4e3f8af6b84bea293ab44fabc2deff2a90227e5e7787fd0db6a73696ac32e403552bd5576b86d29c3fd5a913ec7927d86276a8c350150db6b7))
(b 149
(k 0x1febf41cfd32cdb052bd4a3869727e9a2739b660cbc26ef56587aa95375fa0e13f3741d725e91d55d073ad6e6dc84c3)
(k 0x1574dd2708b83a4e859ead139c1fe2998313484af42d0768b0c0a77f9bd864e9725b982eb1fe0995aa748d7a9a24bc53265865b86899f1329c8b264899de92a6a908a5ad49f3bd594cbd582db))))
(b 142
(b 141
(k 0x96a7ca12b4a50a18e98223ca10fe9c9469f2bd2b5c9865494a2c70b47511464fb56bacbf36c8e97e4e98250885bddd68c9b64654af5)
(k 0x2b4df2dcd547cff3d4fd0bf195ea8396e7f9ce4e80aabf5c983377e986d705ac35eadb1136b96e6a95a9594e6f94a2b5867a93a6d82655ad52e4a124a5351d84a2616b25545337db7d82eb))
(b 160
(b 141
(k 0x1732941c57870a7d351fe12a0a3a86a0e212b941d3d8cbacdb040ae4ad4f81272ad4cdaaf2dd2b5f94aff17e11f9aa7c8cab6bf305d69494af5)
(k 0xd55696e52c9d3730ce741c1fe8b5689f65932579ce619a2db08d5c80c23516d4d6e95a7e2a8ea286af29cb74650b619b652856a7c8f28ca13d4a72e582eb))
(k 0xff6aa32839277e94ec10b5969a2c33841c2b72e5ea6095e14190afd077e986d739c16a8cb05ea6199657b6c1bec3539727a97e186e1579de1faa142cdf49d0930d6eeb))))
(b 141
(b 142
(k 0x27cca5aa02df3f41fd8279a5a7d9fa155999369ec24fb8e85ccd51d304ad7bbacbf16a9993661821a6799ad519528b92fd1143452a3a75a227dad51f464c332bd4f1)
(b 166
(k 0x2e4232d15c9ee529f64cc3523299d5d2775adcf10eb6b9666fabc18307689be8e9f69f075a6d3527d6e5c97e8b98615f0dab91f27c86bad1d45ccaf5)
(k 0x22ed57eae4c90eaa3b441fd725ba8a8693357a0e1fd3e28ed527c6d4ecaf8cbac17f177b835afdd69da3e52819e7aeb47e32f5)))
(b 149
(b 166
(k 0x2de171d4943ae1a929a63f4b9304a530c847504fad58229428cfe5acdc7aae63498442cf28e9d56e93b7cc3)
(k 0x52916f53f54b42d0737d1339cf13bc212b9759be8c9c21c28cadcdf44cc37a8f54b48b44dfa77b74d3))
(b 125
(k 0x45cad3f4b930c6132c4f86ead516648ca53b9c49d074256a16e52cdc1956b272b5e669b7c2dc53195be7a94ea5a26909d2a280ff0b5bb7cf52646d29dba47d1d3bcf33ec6530d9eeb)
(b 129
(k 0x13aad16e78a16468ca1e2b72b5327397e8994eeb)
(b 117
(k 0x78c2c426420aa9b425323cbacc932c2967abcd16859c215b2d3dcfd3860e3a8c228ef31854b49d3d07f8c906439d2c91d5d6d1078ad65a6785ccdd0b3c5e670a3e20c750d4d524b0b3c5d6df)
(k 0x8b0c245946d53ccdd2b4bf3251aeb)))))))),
(b 91
(b 155
(b 117
(k 0x27cf342cb124495394e1075ced3e3ed226b9fe588bd2461615f23385caad25a6b9ca758522b4919d848a551d7f8d76d813d32234b50722c0ce5a5689e45c9562b5)
(b 122
(k 0x10112f51a4e24e95929ee9693ef33948705465e9ca9546e1086bfd4e52a4e58a5a2cd0d294a32652d729c2d307dc9cda28a7e269627590d1cd0b6b891395fead)
(b 112
(k 0x28e5f0b4049548d2d49cf30555690e4aa7c28a0ee50fa729626b92ab5)
(k 0xeb3fcd71b42869f49d5a69946589ca1af3121c6347c9f5ac1c122f3144b542e3e6d9d62e847e266d97879923253849f42cb5395fea7))))
(b 161
(b 123
(k 0xda9928c21d622a843a64daaf)
(b 107
(k 0x50ce52dd2f27caa85ec4d966d96e074b7136862232f729bd0b1012ea8619d6e107435192f15dca8b0e5368ae5b8960daad1bd0118d6a6ea1605a2ca6d0b12c5696e8789ab539686b1)
(b 117
(k 0x2764f9b43e93e12f1a9b64c9cb3b3fcda509ae02bc2c6a9b0b6438ce27916b539562ad)
(b 102
(k 0x32c378fa25ecb3fcdb36ab46134427a5b234da519fe8789a99)
(k 0x86a0c1b50b21c8356b3c99394265191b55a264b3418e910d4592687ab48339ca1729a243af4234de478a1a650650a5e858962356a6b9621dc6f39dcaaf)))))
(b 149
(k 0x16af33bce51ca699e68c9225a93ee7092bcc7d3964288896b9516444e541d198990b4450722c24af34d916b75887d44c912dd0b0f785a76899444596e43ac65ead)
(b 143
(k 0x4ac4c3a5324a8a35f93eaf232a725e578fa8da0e0fe994a916b5)
(k 0x49562fb39492a7669a46859caa732d1b09cc4d437f8e529c8b50d0f49c8d2fd0b1f65e125acc3d5341c6d4ec21f6f53a725799eff10b79a1e5a90e69cbd62e7)))))
(b 111
(b 85
(b 155
(b 82
(k 0x4bc6712d0b4b4b73ac4b4869f030922bd97a0e5bb94bf)
(k 0xaf254910f386a7cbd12a5797a489cb4522c599465793249922338b319c6f24d7a43897bcd3b4a4d73d4e54fc845b91633886408da48848944219b53e9b0eb5b95edd))
(b 123
k0
(b 179
(k 0x97c9c5513230a1edb2c43093e6793287a7e588b143dea51c8526426d325545cb15ba36eb244e70455e93e67a96409b658828bcce79788326c774856749d0f0e197cc5ead7)
(b 95
k0
(b 167
(k 0x9d9ba6d154612dd1b8c9e690b6c0fd625b96a4f9caeb1194587e162eb49c612c87a4f8e6d7028686d95d6599da968d93293cbd0f)
(k 0xdb06d4ad3e3496a72a3610a9792f369a45a93e369ca992c4154a64d96227f191264f9dc9796e9b369ba599dbac2f5ca959272ca0e5796a4f8e533c26e5a10d579b5d6709625937676d7))))))
(b 97
(k 0x45cff46ce5027b4f4c9b5b69796e87bd49108b289b622c73214291a4b54be56d72fc1b64e1a451184290f45d5dd132fe5e6d9ba079d0ce5c99452736c385ca4faf4936b890bcd3738477375fedf)
(b 197
k0
(b 103
(k 0x27d320ab0b21c590f443c613fa64264feb15b90a5fa7eeb0932bcb721c819d8434cf193dce54593e0d298c84a51fc5520410eb73d4d2b18590ad7)
(b 149
(k 0x5aa2c16a8b4d8eb2949327c11986bd5368b2ccec16eb5588924988b44d3f2b12da195e26d2727deadf)
(b 155
(k 0x12724e9f394bf1744956a909ca5e8ee939baff)
(b 161
(k 0x22cb19d96458a6458cfd1b2fc5d0bd29c3aff0f4116a18754e4cc3c0ca421a47a96272a9d164381b5369f20c2a8fe36ad42ab9532b7)
(k 0x116a706d4c87fc94e55399e8db6ccb043533192c5b624b197fa1ef5))))))))
(b 116
(b 97
(k 0x52ca735c8d8f522d7e40922538d210eaf309171e25b8c2929fc43e964fa32f54cb445b9fe97a0e579ba8d897d14b73449346e6e12f5f8f4910a2b73451b2ceb19b6d79188fbd4e53fcd724cc2df)
(b 85
(k 0xda692950b39c9337c9104f3f8da6f90f3adea992c4bf10e1d72521d326e9a2458beaf1322e97e6d8a5a44cb3ac36a64bf7a84cb461e9f)
(b 167
(k 0x9105f26d0f4592648a9c6d294cb234a59c269a3278a4610e6d13343936b72ae8d75a4e07a871849f29e1e99)
(k 0x68a1e9904c9bdd6589be6b9a2af2444d87f21c6d1ac914ca3665adc175d6699fe739be0b775c04ff92845932a1bacf139c2c5d72587a36a7))))
(b 161
(b 103
(k 0x1f6428790e3c53289af4495165193221687264c242abccf03ec2dea23af5789328795eb112621e63434c265a9c132f52a834bd4c2588a31f43946c61092a6cdd43d1d7aa64593f94eb7)
(k 0x2fc11d78ac4b77a8d65f93e992cc9308ca6c50c9a4c97f0f1eaf1698879e2db1345d4996ea704bcd1309a4df5194a4f95e1caf51aca52bd32599627d))
(b 146
(k 0x12250acce726ca3344bf264409ea6f97eb143c0e526c7c26c9a90bfc61222f11ca789eb0f388135065fb7cff26c91344f143d2aa7)
(b 156
(k 0x216cb030a452a51b7cf12c4e7344990485a27d51891254b36f8d14c962b72fc378e63683d4e636b453212f95a542f52168a84508b2659be9930962af2426f8e27fa1e739a278942a7)
(k 0x1b6a7284991965084aa652f484df53946588950a59f4db48cdf4cadca10f550ac4fe5f95ef3)))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 179
(b 85
(k 0x10992a1a70a5ad710e5290d4f87e16c6b385466105b22c7e70841a8cd65a93e0a392d450945450cb4e9819b68510e359366d946759c279)
(b 91
(k 0x7314a4592e818aa944811d4976f9241bca2328eaa71a414c6b528ea4b89a7906f4354a25a14db)
(b 55
(k 0x1d5d71328c25ad74b946df33428cd2329362ea9c1f84b9d4a51ad0e6103b50e61908ee4fa5e41872a1c9f20ca33a47536cde12f2d29ceb3cca36f8e520c9f40d9a85)
(b 73
(k 0x29d2f2941364b9e4d281be41a50acd09721e064f906519840d73d2d64a106a327c8526c873e61a6385b26ca725e5adf)
(k 0x18411651539a56726d3f097349367935c752147984bbecee40a2607a751e5367fb7cdb081908a63ba5a0a2834c50a4d9b7030ee298429cc791aca50f21e9a51625c2ea0c26a1c3f214a5308eaa1)))))
(b 155
(b 116
(k 0x3cdae84a5a5f86d9496a133d21d4d39409732bd4ff3ae1a969f6449e67ba135107916d3641aa2278ae45a129084b4934d394a74394535d213cd2d4bc04dd)
(b 158
(k 0x1153345399a519164ac34428de449294f94e458ef2d)
(b 102
(k 0x2aa66c54f322a28b1c075afa6cda4292f2d1210fb40ed35121a2a546824565a4bca33ed4125de70d)
(b 88
(k 0x14145425e0294a123bcb4aba2a84a8a25ced96a423ba4e1ea972f52129ca522477049c7f7134a8de70d)
(k 0x1470d05791a2cc70b1bce1a96a5c146fb86a821366f28c51ada97184857984bc55133cc613e5092165b27)))))
(b 167
(b 116
(k 0x36a6ccd184e253803f24d94bf0d21cdd4acac7690e45843bb4cd4a843c846f53c0c5393e288de45a863c84abb44d194493747943a941cdda17c873c9167d)
(k 0x116690a38683b5d69ac36aa53897d955131de635a4e0ed81d650f1e52949d1170a0c435063592a1d7214594ee50e68d83ebacf22caa8c35e69f))
(b 163
(b 149
(k 0x1013fd0f2950310d4a92e3a8a1c0d064f984790c293a4625b0d7293e21a9721cdd224754256b1316586a6a7ba226ea123aa2c26b2d41896c35ca8493e7988698503395090c56a7d)
(k 0x2d4459ee84896a2b0d72c8c38830c9c9f21ae51d53590bfcfb25a1211fad49f1d4da24283504e13cd465e829e032d28dcaeb))
(k 0x256d729c16a6d4494eff2a21b4694851b21a51a7dd694a22919f6539ae4357111324b5d4346d6a0eb90924ff52c4b5165aa244356a21e5a8aa9dcb03)))))
(b 107
(b 116
(b 90
(b 167
(k 0x48529425015444863684aa26fa064d374a2a4280a1e4d9ba950df86a0288a126e9293c5514d4e54964271)
(k 0x81c851339cdf1f6859d67f9be444fb84cf4999d67d9be7f9cf5113d44dda8589ec2d252560666ca481a12898daa89ca7381be070b37c083416fa1644ac46d041d44dee596c04dd))
(b 78
(k 0x389e45451a458e24d9e6f522426e8a4690644a0608232a3483226a2214792248b0cc5d112631d65b0112d4d8bea89e6db)
(k 0x1059af54690a4d86f90664bd49b40d2a6daac329361e51607e654184122d021926f9629b3a8c66d809f0d325ea81a548b36cf65f)))
(b 141
(b 179
(k 0x3cc90c04ed43c5d146768c291870a1d0d39502410135063ac85c2385e64da12f5)
(k 0x47ceb44d0743ce9424d94452304f79bd43b6024a9b288a1274a468782f3cd0f7a9d422b3348d136f93b3dc4dc252344dea88bc4145aaa270d1787696d0f96916e5))
(b 156
(k 0x444ed43d1b40c18642989f6f54bc328de5891281858cb4e912126a1a76a124b08751aa279a1286a5a831d4c30b)
(k 0xa38690e833a417a5ae506945889c05be9f9d428d061627b03ba8c9542e1a4db7d131bceaf3))))
(b 103
(b 161
(k 0x90a0ce52f49b3cc573349f079a5c818584dc2cf212f0b349d484851b85014d50d4193e0ab80cb50d22dca44ca34f4f526ce525ac9334eaed)
(k 0x35c8944ce72c42430d85a36f50ea08387984753e4b17a9ae10f091ace9224750831d5eb210553abe421cc27aac616e121a25c6b4ec8b385ea44a3688962cd))
(b 91
(k 0x249626d91a6ea124bad4f31d49f041c052a85a127ba0618f0d425011d5d61468342c4b08151a7c977983da1cc91bc9702a906a54392f013756adf)
(b 116
(b 97
(k 0x72a02ab27c55c25210610b87e873cc3b54d86a06849927d9fe2a229c3525728e53ecf3424797a886bd4e553472cb5218097cdd)
(k 0x10d3d48708da5dea4849b4b44123602b7375091e4202493581625a9f15d01638a8a5b01484dd438f2a5))
(k 0x434b15186397cb725c9b10d3994630a55e6899d428d0620d2a4f8eacd)))))),
(b 161
(b 91
(b 175
(k 0x10b17e8c96e72a6739414ff44d0f233071323ea1626a7e829fe13d95a32bd8796f4327aac96f1b043d073d3e5654ce8621b0172962689732f)
(b 187
(k 0x13d13d829f28c946831f41467d1b6869f42c478f607d9aa8c8f3a992234874fae41a5463c91647cdabf)
(b 181
(k 0x484bf4d5314cd2d29d2f09d9565e8c8fa5fb450725e3a89dc06325193e27c99414bd1663d9922d81b8b5075184cc348b5ea0e86cb)
(k 0x2671909f9ad730b44c9f2fcd12dc4353e829723a97e1972f4ae32809ca1ad2d466262b4b92de16f9))))
(b 103
(b 181
(k 0x2164c9b343584b75ad0327681c1c752fca70d69e9e24f8ea5fc6ca8a4286aaa434e14650551e629a90542521059a197a4f8eeacc667af5)
(b 100
(k 0x599f91a5b9623e9330b3c41251656afc28dea5f962649d49f)
(b 199
(k 0x2165690683a3690b848587cc65ea9090265a26969d41f6568c87acadca9da3624282bd499788ea1e2872653f32c752de166b)
(k 0xd70352c46c6d1f13d3596264a264f4995ec37504c98d9dcf90a1a760e2c9325389a3aa765f9a21b25e9adf21ec9d3845f9e2859ae3721))))
(b 169
(b 123
(k 0xd68d1dc612b422eaccc5ea8dc3c26e3690a1e710485ea8d35a1ea195a65)
(b 111
(k 0x395327726d1b09946d06729366542c349328da321e53e4d8ea232f558d0346e167d0e54ca7690882a8d3e8d889a651b27e324d8485197aa367d2dc3ca761659)
(k 0x42d2127ce5272a1a7a162598783a9947d2c6664dc64133434eb4410f7aa0d324f921264b14b616cb11921c8d1793e2167d22d2f2dc8723d1b1e4712349f3b83ac2d1b27ccab9)))
(b 175
(k 0x13d8cc3d2d3c4b94bc234b75194a4157e1ea6522ce5405326b099879924593613e9942cc946ce53288c9325927c9b46c4f69e9ca370b3e97ead)
(b 181
(b 79
(k 0x50e76991e4bf29d1b3442a33b8c91945cb14ecf1326628288c9ee6a1e29929d3546d5b27c3a95a6583aced328bc667af5)
(k 0x868f46b226469d5ea9913a4c93e3a8b227b19415414d52d85b2c27b2b2c898d6dea27b198da021eb3d3852d46e16ad))
(k 0x4f5193449f42c146839e93e649663aab4f11e22168d44ceab9))))))
(b 91
(b 143
(b 176
(k 0x519ac8b08f0abd0caa9f7cb1d03034a761693a3e7f94f43cff47ca52349d4186d28c8b5f886a745b2347d4fc6c869034b51950cb25992a12ab32f45b22d063e50d1f286ae4869f29ecb53f2f)
(k 0x97a1e27c8f8c9e6f913743543464bd40df22b48312c9f119435f29d97a3e6dc2c41a865f894cbdc26c93eff))
(k 0x27c365fe1f52d2761681813ba1c6d4e4f8f25cb2cab95a81c2e0a79b6cbf21e14397a9c9f82a4e5f9622870f385277f87d2b4e141d19274db3fc16e025197a969630f12f53d3f8d98e83c1616e7))
(b 111
(b 143
(b 169
(k 0x1190869dc9b4151610f4e9370b3e8da591948725413b0b96a0a9091625a7743e1a4b50d31d2946e32830fa4190e398b63ba7c459363b93e5190ebf)
(k 0x28e5ef51052fdfe6da3689a324fa549b13a73a849d859a52834a97e8590b39c2ca361175945d438597e4fbd4fb0f))
(b 159
(k 0x6ca0a859f42327d7a93af940cdb3fc3d53a539fe5f88736d03286170f)
(k 0x16e979ff0b1b41372f8c897c64653cc9b7c9fe828949c51b164c90c9389e4252e1364fa4dc2c9529e1ef511b3ea068b9727c9b21d4791950309ec3d3a5193642a0a819f616db)))
(b 101
(b 181
(b 143
(k 0x2fc1445a1a4a942f53e43d4f63c92a9f0e23c932f10f51c9330b129b9aae96932a1a7642d2f254c73c60a0fa7150c634c43ea653b435ea59)
(k 0x4ee36978f24a84ca0c7d2552f0f30b1253b7a94e50b2c46e1653a5a2c83aa8665a5b0b29d4297b9cf9))
(k 0x689644c9e6709b6829724aa0e7f8e2739e31b2324d9a29099682a848590525442e0a8d96425b0b2c9dc716894273936f9))
(b 156
(b 143
(k 0x267051430b39d2f264ff1ea82a1697c0c2fc8b1e52a106f550851a2d330f04860af142d2739d1f3fe66099979952747d391de06465294bc40eb30b4ad3b8797e61)
(k 0x90985465ea370b0798796294a5e7f9f2e704cc3d1b20d03255276594253820d0b7cb2c14b591c5963e9e24ac3cc2f5))
(k 0x236ff39c2649b7ca1e73942f529cf136d2f))))))⟩,
⟨(b 113
(b 165
(b 100
(k 0x5127cc710a61a3ea518e749ea388f27528c818339145720251c9c514fdeaa18da990114ce25835aa2b82f1fc7d1946ea02e32898e1f62f15c931fcbe87)
(k 0x24c8723c888964b41ea8f28c823998f27779c65ad1410563b543b1fd46478969ea5a459dc17ca3498965ac8408717b1c675191e4596a115a1bbce34b526dd))
(b 157
(k 0x3fa8daa499bb0b2d40fe43a8c5f1de164990aad09b47dba26d1e20243a6c3b31d467527c75a46338105f65f4f84fdd6819452d27c4b5365f24e16c3)
(b 161
(k 0x24e993744d94a8193e5a9f53313361a5a4596a0ba9f77936144262412f8e64c9563e9749b85cfc30d3e3a81cd323d1367e6e8da528fa294751347d1b428cea3389a36a664f1f)
(k 0xfb49c8f94699a164e83bd3f3f5c90a5ab54c3))))
(b 149
(b 111
(b 85
(k 0x13f38c49dd70b52c3ad02b38da9fc4cdf3cc759c6b39863ac671dc5f29687031177ba1a85a062885152c75a194a368c32548117c85174351b626ed)
(b 155
(k 0x10171a5d2724293b54dd0aa4293e36a4f032941d602818a52161aed)
(b 99
(k 0x416aa17273cd4b55c1552a4298703)
(b 92
(k 0x42a7ae33cca50fd3390e20c673b8874dbac415fa80a067b8a26190652b7421e069093a3690b59caa8990d44e2ea585fc351321d4aed)
(k 0xabbf4aba87034dd0729442dc6254e37e8fd7694a24c9f1dc8321d0b49e07211d6819da52824caa6721c834a8db13)))))
(b 116
(b 97
(k 0x1beed23490c1ceb24e80a0e75b548103aae481769ba75c4c829168982fa4c81235befd23e759fa909e699)
(b 132
(k 0xdf484fd80b8c6fa128d9ba30bc499061329323ea066ebbc5f8854354a36851434811d4faed)
(b 174
(k 0x126412148d29425c933a882359022e91a4d90adf1da428d62e9ba468a54da2c908822a86b4da641724cc6ce3278da408f62e840a5c9924c5d1d8a52647b204d619d367d)
(k 0x3ebbcdd234991ec0fa65374be5d))))
(b 119
(k 0x93a06f713eef10782bcc7d0993ea6a8c9524594a2c8772553eeb04fbf52a6aa0e5f91b49cf3266fd41cea3e94adf2022328b2a43b1ec6b528fa27c7d618732028b25c7d5f9faed)
(k 0xed21cfd3dc6b414990d6438a36f92a8ea021dc9b4ca4245845bcd3504b51635c05dabf242126ed264d93dcef809528abc54abd))))
(b 157
(b 155
(k 0x5f3f92e8f8f64dad4a30fd2fc855688f90b013f56add2f48f)
(k 0x21cbf4bb0cb51ec8f234a32a4bd088946c3289ba538855a9f421abd22d865482f936dd0831ac9330936c328c2f5863390a4f9267d5684bbac42e5add5ac84ab))
(b 165
(b 116
(k 0x4dc04dd0dd46dde23edf4147d06724c9bb18f639a6602a5)
(k 0x1147a9364c8c227c7b53a0ac32347a932a508b529de096bdd211ce0274a6c8d4caae2ea168a93a26d463b9da1aced043a028b24e42779da21c7d3d4733ed36a529d86bd))
(b 161
(b 93
(b 116
(k 0x32a42b90caef2ad0b26c7d085aac671f501179014da6445882c0cf542cfd46d326f82aa54f552c7d46e3edd)
(b 119
(k 0xfb1f146674d51923c8b1dcdd0309ad0e318e63f8ee0ce6528d166e9323d91e54c2c21dde1d9169f)
(k 0xa3265211323ec2c8b20c4ccea4d882cddde4590622c2653649c9dba10e90a8c85184a906751833a2d3654a6616ad)))
(b 85
(k 0x77a323aa946b12c8309f7794a1131ad7d4308185a3608b18946873f61ab4a704157a872594a1ed328c9aa11d4bc2c95294eab908f944671ec85528ba56880a54dd40c6526d3240a16b5)
(k 0x21d724aa2cef2945c9de52a64264958095a265ba6d132618ea4789924cdd5a946459365e94e549563684c97b010613a89a2e876a541d134ceb924cc33754b1f)))
(k 0x6e9f55a55bd41e94e13a5690f1747ca5459562beab0be43a1aad020afd0e3aae43d94a22cf74b51140cdd1455a22c7542c7b28d731712a7aa16339063a93e5198e55c7cfaed)))))),
(b 161
(b 155
(b 116
(k 0xfd3bc234f65b899a34b73fae43d88e9fc7b0f7053ee6623e5cccd0b55d1346d273e4822027f4edda77a643fa32558be4b8d63185bc1d1f4ae3a7793711bb391b2b1451f41e0add)
(b 76
(k 0x12b3f5130994a9071f1335c9f221325415bb1910577bc424a8f3f877c9509465214f4ab519760b98e9dcab0b799a5693b752d4860b0b)
(k 0x116a32ac9721c3be0a830ef4b4ce7891e41a4c9f10b0ec595191e4fa5a1333315add1c4f91ba4fae516217051ba5cc64f1404f67f)))
(b 149
(b 163
(k 0x47cbb24c5d0b5166bea49e677a6442e4a7c9de5dadc3f5f24585b9ac8b1b532438faad)
(b 171
(k 0x105474b73bd2d2e4ab0789de0a33a3abb1f28490590845cb5bab5)
(k 0x2363e5b91f4ca271b07145a863e88b4383fad56e16f274cc2c50d079da3678a2615a8b11ab506ed0d5a46c74f78588fa8b273e51b37532f5)))
(k 0x1013f4f944c8327c25abb7e8288ce691c4651f4871755a146ad2d56f0b)))
(b 155
(b 116
(b 154
(k 0x48e132d42d1d045d349741c7b96a6e8ec04f924e77bf449d328f840a83277e88cadd1f2368fd05210995b956319164b9fa2fcadf305)
(b 119
(k 0xfef3424c277a0a7d9eb1f4fc53c61296be958ba34a9646c9c4157e76a4207b3fa97058fbe43e4f646c28bd4fb0feb732cdd0712135d2a20a957c90a2349593a0efd)
(b 84
(k 0x11f214a54dce311f328427e9da3d4ef3c5051ea4ac7c71bf68ad741c86a8a7e855c831f3f60a8c9daf9)
(k 0x4aa4de25f96ed708f9daf93c532909de32820deb0d404f1414ef11f869e2929f28da26ed6ba947ca0a779ea3f8ce06791c34fd41476a4232c05ae97))))
(b 111
(k 0x9327c1ead793a0e35d0a7188a4c8ca13e773b4bf7ca5c226ed6ba4ea51463f90e8e9161ea7e9de4b90e6b1fa8b3383e5fa439ad7e464c73f5070f97ea16ef22d06dd)
(b 96
(k 0x1b51e33c7c4cac4a728c29b1f789273e5fa76a167b3bc58a9497)
(k 0xee8f2c4a317e6ba4e4f8968984fcdca38fae4518939edba7ca3a8688ab751d4b56e4545362a515f2bf37419d2a949ba8ac9d0b41d72fd))))
(b 149
(b 111
(b 163
(k 0x10d265133f418686369434c8fa7ea14b7111a19ee5ba32f91437c90612d2899c3f17516a5)
(k 0x2fdbaa5932f944ce3050cb2f93ce0a96a0e71a030b17e88a9693a164b9ee4c882d0ce349cf921c996ebd44286ea2e0e215c64ca7e8b899c44971165a8cedd1b5f2fd))
(b 116
(b 171
(k 0x1327c9ec9747c829f2779773307b8e9e27cc84969328f90a9da2e5dbb45b5f25da824ca3245a0290a12dd)
(b 163
(k 0x3d9e3211a4bb44c2470d45a9689976a51f4f33e4b7096c064e8990b47d0a529f2202f33e440686aba164699)
(k 0x20e899a2f93c499236799c6779332e4dd4045f1ed0d25d1342d3b7cafc91a268f9234151f2c66612f0519d1941e4220b1f08b338b97ca4e3eafcb142cca42cbf4654b48c990a28fc15baf5)))
(k 0x17e8b2642e61a1f2ab4c89f45a3afd1f4b1078c151f4b4ed3dd76529e693)))
(b 157
(k 0x1e6f53752306ec2e4696ab44286723ca69eadd5d8a29ed0b375f2fd)
(b 169
(k 0x49aec990f67693a5d9267ba426ebf4a50839a4f66e88dc7d073742d5289d91a7b3745d7e8445b2fd484f53cd333c532b51ee1da4c914a34b96a528ef22c67045d060a834644cad5baad)
(b 171
(k 0x374611728fc148c9728fa16bb3c49906eab60a5c84593a5ab751f2e576374b524d211dd3327)
(k 0x264ad82c9d37275173cc8fa5a91a2e7982ec050b45d5a4ebb46e96a779e63bcb92d42d64edd82c1c4856a7993af1)))))))⟩⟩,
⟨⟨(b 143
(b 123
(k 0x265d6891f52704ccae06c31ead72dc7a90a75a2282a865596f0f082bfd862b428cd66f43c997596e95)
(b 95
(k 0x20e93ab4a5035a2ca18da063888d9ad033e932b7)
(b 88
(b 129
(k 0x46d2aff22f0341c94a2207d2661f3d8ca061274bd6642f50ad3487aba4952664e448611f49549d1b3fc4aa24e729e8705)
(k 0x2564a4ebac13243bacff4a93a3e94aad14259a16388952848729532185393e847a54a11f516b7))
(k 0x2b5969543c20b1b759fe87adc839fe87a068ba0a12a611f48d2849d7ab0c8b845c0c8b9f499274ad41d6e4294b0b))))
(b 135
(b 169
(b 179
(b 117
(k 0x2ae972ad413cc23e325590e1647d4b9d41f52e0faa32c9227998425e4a3e922ad)
(k 0x971f51b12b2c881ab5eaa0a528da352f10f97aae8d925465317aa94234a33a47d979194c5212629294f8c9d5eab1))
(b 167
(b 186
(k 0x235872fc891dc9120c7315d71037a64c24495b2912a618eab295a3e96217e9522c832254a5b93c378ea358e641912ab0bf4a82ea24951ac752b4655b932388b297)
(k 0x7a99618ea44a4e46a0ca52c425e0a911d67484bcdd594ac7d4a60a899e6bf))
(b 161
(k 0x24f051615654141c9539095c960a879ae849625bafc11b2b43e4a2fc892947d1b4b11d65f19)
(k 0x1195bae42fd6e5884cd2ab71f52b48cbc1e52746d069ca5e1f52b44d1748895c150f2125290f448fa8dcbd7ed7))))
(b 161
(b 175
(k 0x88d3c53e0a8d2c50f2dc16e56dd4e29f9d30b20a90a722d2a0c155992a0d2f0889bd1a52a1e5b962bf)
(k 0x7550ca182ccc4252a8c93a7e83d5063aa2422caa308ea958296285c9c12e8390913264b1444bf8ca1642e1213d939d4bf4ad0b143565065fc960b0f))
(b 149
(k 0x1273cc40c954a50689a22a8a3648bd4fd088c6cea3290638a1279942bf10f88a361273a8cb0f09b9d61e7d7aa130b)
(k 0x24a82c3c20cbf60d0b0ea5f9f43a875094ab281464ea718592a5fac61e0c3034bc12f4ad8d4f2c53b87a0b191064ac9d86f5))))
(b 149
(b 123
(b 169
(k 0x18c9931c611d4ad2e5313f431e1695d0c122a385a122ca1e3e9732f2dca0895d3451d064252ae2928a382c6c4950f44e42959fe8d87d50c9109ba5cea95923592960af5)
(k 0x82c9cf33dcff445093f4295ea97a26a18e295825e7ef53fc71424fa7ec3c26586308e2424f53fcf3415120ea97bd4ff42cfb1b))
(b 119
(k 0x46cfd40c12f1b3a9ea95be4898979844aecaaaa6311818fd4adf22232f44cf9037c46aa12b2f07a9d6daaa8c297a6843a54a12cc7da0c8636f1)
(k 0x3c4b746c912950b3e4b10c27a922117333e4fd85a4e222f11e51b61a841ea99254b73e5064891291843c14f924616899faad)))
(b 159
(k 0x58bc443cf998c64445127cbfc232a145a5e58850d2f19274a57c94ef5046942bf5594a5c94e4e9125690f05)
(k 0x3abe482a428b94227682ab632789625cc0d23004f4bd664288d0d1b5450620aa11f4266625bc0c43e7a82c6c4c9423a972f98cbd420a898d82365546bd5f25883790a6b2b5312c606bf))))),
(b 149
(b 116
(b 132
(k 0x4b52635906808a67f17d210be969eb1d25c9b8a6a098a7e88e58926418beef)
(b 92
(k 0xad4050f2524d88bd1d0f96bdc7e8be809f249cad7ac147aa1ea5a4e85a0e809e281a371d)
(b 62
(k 0x7ac64f7485010f5589564b8fe4991a8d90687c1440d2a87a371d0b1198a65590f474513d9014188297d272d)
(k 0x35bdcf94650146c7309b1acfe418852049b1cc6b20eae0d64a9fc571ce820feb143c6d254a3392a2389f280a728d906968831ac534aa1e63))))
(b 111
(b 169
(b 186
(k 0x4ba229689928c9792976498ee6b2224b926418bb24cee92bbc32c6792a5a36a6c50e4ac719633a4a1f8a225a16989068b)
(k 0x45c14ef067165a22a4830cb458d65499c932360a63c9c4a54d828888d6594e47722e5a5498f0b050e7a6b8280fd56469de4f9698ebf))
(b 171
(k 0x1351d42548399a2f1937c96a1e38906838ea659be8bc2d03)
(k 0x1070320612d93c149b2c51785a0e4a845cd642c2c359d4a52549b2fe1ef74642fe1224f09255334c6321d4bf2949587bd40ea7d2fca587a2eed)))
(b 131
(k 0x1f428dee458474d72137c8b78ae50b40d0f0d6103a0c75e2236f17790687acc44636106854d44650b2d4148aa6a957e825b4385c3c75255ee146fd40d2724e81a55debb)
(b 171
(k 0x24c1853a99bc4a922c67236639f2258d65492a7532c7884abc50b26cef99a96ab83c526c79688cbbd0b26cc71017898e2a69385cb5f2b1)
(k 0x8d9da7aa0e8b922859e2659629d058e4e4bbd51746c0eb4122e4ef932d0b49845a4cf70a33dbe4953bc9d588f92250f0fa4ebd5014757f05)))))
(b 165
(b 131
(k 0x11b22c1d61604f9698f0b879eabb52c4586a3d51155d4b2be77aee6fc6cc2468216234345cf5474df21e1ea51d2949dea1a2208796c44a3424f53a64eb1)
(b 113
(k 0x1de4e9364598e0777cbbd354248b26c45a232d49bf40f701969de88a96819f2b5)
(k 0x43c12d8cbe6169d29cf52944ad317c9163e44a9f24e9eb37085b1cfe4ea232d5a854d3b1b45c93a2a8bb7d0b3d5fab9)))
(b 131
k0
(b 113
(k 0x1d6bf054641d3274b63efd2c6968dab527428317858fa49a3e093338fa56c9c4b53a77c2e0a116ad136931ec7509382c7cc70ee4d95a45a76324449d2550522d013d4c72027a91663c7d6af9)
(b 101
(k 0x24b671d4832d428f4d3a52b829de4ae5a63aa22eca32342ca4c8b8c81d5265f2a4c75aae43a67656a32a396a95a1e2cb1947d0f7a8a698d2d43cb526e16bf)
(k 0x8d136418fa439ea2c8ea5f96aad1365997e5a90b0f))))))⟩,
⟨(b 161
(b 179
(b 100
(k 0x87259324e8a33dd254b4eaaf07f4cadc27e7c9653a338f21e9c62ea2610e792bc513e87519c594cab4a708eb8c993dc9d24dea0e315c7e7f22c871e4114d25b8fa672655ab1)
(b 163
(k 0xf7125438ea5b87d304b74c9ac164ea2acaf15a9947c28df2b735cf417a67359825bcb428d6e89a3e1832547d32ef1323595e4e926538994b5170fd5a8b)
(b 190
(k 0x1163dc15194f4931732d27a20a971dc8324c8b568f60cf2d2bc7b0ea972643392ea322d726b)
(b 199
(k 0x8d5360a7b9ad1d4b5130693f90e96ac43046b5ca7a3d9e25ba6456b16419d235a5a5395e8b)
(k 0x3b3ad352d0995c95a308f57c9c66b22ca19622f4ad4c94f5713f3e5725681fc771d5884b3dc7b24d1622cb12e4a31ec4c95a5b97a439ae7a77)))))
(b 165
(k 0x28e0aa593aaf39ca7082a2d5e0fe9b589568494ef544c132af7b9cf1b2dc27aaf7aa5a539df03)
(b 186
(b 163
(k 0x95add43228f6f94b5130a26095e8f89b5b97a5c9f415b552898257a2c2bc9ba68ea499164f9ea1f4f699)
(k 0x95c7d573e48fa564752b235322b282a9b2b7caf63abd4b744ce729c26d6290a0a3e89b4fe5607f5ba6c909ac931ed3253c0c28c7ba6aa26e9139693322cbd26cb723e3a9364c9ac5bab67b1b))
(k 0x14b46d2d099929d289916243014267a3d8909ee0a40ced779059aa0c2e63a768f61ee0a2647c932b91f4b122cb726cfe12c474fe969164c99d050998188b9f5da82a36ef569269f))))
(b 111
(b 149
(b 163
(k 0x9ba27234640fe3285a22869f4f73bc17f014665a0678bcb61a7ba2cf307596828a0c611a47591a2642e3299)
(k 0xb24fa330341cd144c8282653703486323aa6e7988b3cd194164ef538c485ea719e682afc819ea799328284dbcdef0b))
(b 157
(k 0x41a1a7c9e6f52fc852c443516589e60b2b1184972be5b0b)
(b 163
(k 0x792dc3c90a969190fda25198e7d18424a834650d7ca5a0b21fc34f921d169d0a37798e8ca0e8ba1a4f8fa79a5a4b51743516c1)
(k 0x1ea6ea1699a7f0545c20d4a7b95e4d9329d9baf90f98da7e17cdd3eb9d03))))
(b 166
(k 0x1ea7d769ce789d42167f345727895e1dab95649b1d4af6ba649327409dafae5a24d97e5bbe41e265304bd2bda27a97f051724795e4983abd49d24d36b1)
(k 0xe73b4770695ca2c76956579365f97af9484b72c42bde27a97e8d9ba7c92681c14e3)))),
(b 129
(b 167
(b 180
(k 0x1464d8fa408ee4190e2d9175525299a8a2b6424a83baf4a34cca12b48b256a2e14244cc87469364b83d90ea725d2ab503f26c7b5388d204835183493c7d4782a9347d1b52ef3)
(k 0x10f3dc4a5370940545485251ee509d24aa622ae126b44480bcc5460288a7a9aa3613ef725e4227c8726e12b514285a36819f24a9ee46e22e1))
(b 155
(k 0x15a81bdd0b44d2b21c5892b09083518e289a0607376a549b28d5b0d1023aa264a95a42d1544d354f50e81838a6c8b16a951f5038f858ddaad087a0902798ea96c4c8d26e97c0c4b54e4acce1b01)
(b 161
(k 0xa146ddaa9c35094ecf909fc050256c2c4044d95a89a98388c25895b0d9594313051c352d469d23885461aa33a5120daa35694303)
(k 0x10144c21e02b13b5030519d48218478a028143c8d1d54e3e9130b))))
(b 104
(b 179
(k 0x40440c5e709f30d43d2910306e1aa68a7a44eb1d5c258c853529ab294d4d51b4c4235d648d061af31da93a2e7c840e2e41d8d510f355536f94883f4aa711048940d6315)
(b 161
(k 0xa0bdc285da1432b3d5e70d3f447dd2a2a42aa9e605ea8d0493a3e978da9594141bccab4861b01384125ea11b2b3095af9)
(b 167
(k 0x15435a5465155928419751b51e1b01122c19629592a136509d417a554f1f0952252ef9)
(k 0xd34aa228fa9c34e02b126669c5d033cc2ab253ce0223e8ba5ef351d298687b4bc9b2543d936418754aa9c6b8ab7cf9))))
(b 114
(b 95
(k 0x80c5c1ea7d998ee55224ad1c28095a69a5a74a4e65086c04f69691670899bd5d275065859d2242e13cdeaf908336496458f695)
(k 0x359d6894a93e469547313d4b942df2b45090d4a8a11fa2a6892861b01425d60eaa1434ad21a8fa547d7a9b411af5208e2759421da9720c7122c773a80be1a70a0c6323c3aa2c711ed2aa7))
(b 94
(b 179
(k 0x26d2e612047a9d6a719489032c9e02709e68a90e9104dc04e14ad0f2089e55a2a4549b4350eb1)
(k 0x12f01853648cb56253b953b45c1632d9994e086a725ce24092230b7caa836bcc612c61a69a7a7bbd418569868f64da7a44c6d4ad0396bac12e81a44893adeaf9))
(k 0x81a24a1142469e63a92af545c3ea163850d7a92a91)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x40440100010000000000000000000000000000, 0x40000000000000000000000000000000821b04d2082092080000000000000000000000) ∧
ClosedState 279 (0x40040100010000000000000000000000000000, 0x40000000000000000000000000000824827b06d2082000000000000000000000000000)) ∧
(ClosedState 279 (0x80000040240110000000000000000000000000000000, 0x40000000000000000000000000020820821b04c2082080080000000000000000000000) ∧
ClosedState 279 (0x40440108000000080000000000000000000000, 0x40000000000000000000000000000000821b04d2082000000000000000000000000000))) ∧
((ClosedState 279 (0x2000000040040110000000000000000000000000000000, 0x40000000000000000000000000820820821b04c2082080080000000000000000000000) ∧
ClosedState 279 (0x2040040100010000000000000000000000000000, 0x40000000000000000000000000000000825b86da082000000000000000000000000000)) ∧
(ClosedState 279 (0x80040040300110000000000000000000000000000, 0x40000000000000000000000000000020827b04d2082000000000000000000000000000) ∧
ClosedState 279 (0x2040040100000000000000000000000000000000, 0x40000000000000000000000000000000825b04d2092000000000000000000000000000)))) ∧
(((ClosedState 279 (0x60440100000080000000000000000000000000, 0x40000000000000000000000000000000823b0ef2082000080000000000000000000000) ∧
ClosedState 279 (0x80040240100010800000000000000000000000000, 0x40000000000000000000000000000020825b04d2082000000000000000000000000000)) ∧
(ClosedState 279 (0x80000040240110000000080000000000000000000000, 0x40000000000000000000000000020820821b04c2082000000000000000000000000000) ∧
ClosedState 279 (0x80040440100000010000000000000000000000000, 0x40000000000000000000000000000020821b04d2082082082000000000000000000000))) ∧
((ClosedState 279 (0x80000000040040110000000002000000000000000000000, 0x40000000000000000000000020820820821b04c2082000000000000000000000000000) ∧
ClosedState 279 (0x80000040240110000080000000000000000000000000, 0x40000000000000000000000000020820821b04c2082000080000000000000000000000)) ∧
(ClosedState 279 (0x2040040108110000000000000000000000000000, 0x40000000000000000000000000000000827b04d2082000000000000000000000000000) ∧
(ClosedState 279 (0x80040640100000080000000000000000000000000, 0x40000000000000000000000000000000821b04d2082000080000000000000000000000) ∧
ClosedState 279 (0x40640100000090000000000000000000000000, 0x40000000000000000000000000000800821b04d2082000080000000000000000000000)))))) :=
⟨⟨⟨⟨(b 141
(b 163
(b 107
(k 0x1190429eaf3868f678a32264851d4eb968264fa6f20c7b5ac047fa6a8c899d94590309c5065fa1e258ea43bd61a969e2c325a2b48736c7b2150f2c887a14e25183ad026da3c9ea647528cfb0b)
(b 111
(k 0x8ca649d4a4910b54c92e888e27ac0480a8c41b0c25e1a2447d4c90e20c99244414293d51c2c4c9064090e116b520c9f389460b1c356a859bc8b244a921ca327cfad7)
(b 123
(k 0x30cda6f821cc265164411d47d6b8611647d1acb57aa647490e6f8d625a871f46b6ba140c30d6b8f68593242a4a0418690e4c984868d7252d60291)
(b 129
(k 0x50d35494359064393ed728c465d2518d6eb035a060251c2c1d66a749eeaa8b39d6324f8d6f5)
(k 0x42c71404a30d61b70b0d7208e23e92e27c056a4790e4f9469901ae16974c90e208e2203251c5ae4794691)))))
(b 181
(b 107
(k 0x21af52150b17e85906458f65a904a30a36f9e27f9324f51f7a9f45f9328a94a6da2e429ea10d47a0c8b2fcf1619461468b2647b36ca98596a71)
(b 123
(k 0x10d2d47b7a9be8d2c43d4fa5896a7ca6448c7145de26f9e67f9ae85)
(k 0x2a6168f2dca50b242c0b30b829d29aa322f45986b0ca92d5ea5ba64fd3545a9be8a9860faf537dae5187d35ca9264db30c651f27ba1616ad)))
(b 157
(b 123
(k 0x3d404194ac6028f194e92b42b61608f79c35ea35916c3)
(k 0x1035ba1522528e3013acf93f49d3d4c3043a44a3809864f84056ab49e620a5a8585ab413385987011f4a31781e2856f96a75c04c312d2d48f4298651c2c82a7))
(b 169
(b 73
(b 119
(b 179
(k 0xf521c6b29b0528c232992b54121e1a13dacabef582a4b33)
(b 187
(k 0x8f75c6428cf643a7c9711a3595ab5)
(k 0x6d50ceb20a5aa82948d94151913e4cad5eb2b11a4f90e1ac8748946fd035c14a37590e56a56489ae5aa527f919414b57ab5448c916ca0a8b8d927c57415eabf)))
(k 0x85a0c9f2dc35db28b91e8091a8580c3332aa649f23c5aa1a47a45eabf27420cb546dd6489432d49f30ca37a97e16e85234a31469121ca985ab4a5))
(b 64
(b 111
(k 0x43a34911b49f1bc850995a9225f93e7d)
(k 0x21b192dc35d1a1b25942843b647d48a1621a5520a9e8184ba8d86a327d7aafc42d0a43a56369ea3a8358d943a44a327cb53882656af522c8f27aa3244a93eae4a5))
(b 190
(k 0xbd7aa64a335421e822fd0b35a325aae4214b5569225e9863d9462450b2d572a08bc1f4875691a618f64286b1ec9f09735952875c94a590971ea914649f28cb55c841c2c9f2d55a246d942d7e71)
(k 0x1ea8d2dc10e9942ae4c32b4a5))))
(b 175
(b 73
(b 119
(k 0x3acc245851c150d3ccad25c2c22cae47afca90f5549b64395a1056d96e5a51a7c458d610e8b18c7310c5b46827a874595ca902ba5ca68aa030d25a4a51a44415326f82361a97265eab5)
(k 0x1057ab5daa51ac4c308b43442d1686aa27b93ec37a9be5a96e990b1789be187057a96a74afc415d6428b52149780a2a9489f618911ad46ad))
(b 85
(k 0x82ae4f7434bf4542e53261a0a7b875ae5052d5ea7894721)
(k 0x5c9ea913c49f15a80a1ab528c26586528f5265626d90a5187aa44b52fcf1414a3268b92c4c328e4e2dc265eaab97e5aac4c32b4a5214d520ccc414c340499759ee7890d2b4a521ac37a94721)))
(k 0x1ad86d94c92e7596a5293a2654ef544cd537c859862996aad051c2e425a8464a6d93acb542dea7b9e67493d3fd0737c590a6a8dd70b404d72fcb508cbacea2ca6e5f8975abd4cab9))))))
(b 111
(b 129
(b 85
(k 0xc703b4b29d14cb6639bc57434bf06b5fa1c4b0d602f2cc6453085bb4ea6b20c3ab1cde43a8c21705464572c97e4b5192983f2f4a521ca3769ba8b03cd05519bc5f14d8e438569f)
(b 92
(k 0x85a745d1b5f2299ce81964d72fc29cea5fb8c2fe5a8c8154694e9af0b1d45d2946d04e954d937c64b2ed)
(k 0x6b8593a6f264389327ca1a52876a15051e4be9f0429ac9f4149638d7e10b35be4991bcea971da5183717d2e538c25293e4ca0c3d61e82a5a0ed6bafd0542cd65193287)))
(b 149
(b 85
(k 0x3cc5f8912d49f514a6415baf9105034b4434de4e8d64394645838b7ce73d49f5f9530f0572457e41840572b528c9937952116bf4389ec353eed)
(b 79
(k 0x13e5538c1ad0e4f96af91044b96e4391642bb50f29482915234f9214dd3b49390a7e9552e10a8727d4abf)
(k 0x45a1cb727572299324894a0573596a912746f22c244a65f96a8d116a505f22d72529d5f25911a14c75488da4e9165190a0b514d2edf087a9516439fabf28c82e3)))
(b 157
(k 0x4b92251a14bf)
(b 153
(k 0xe7374488da5194a6e851c649f2d505374faf9082a7c995b922388414970b1c51a45891274852344f922235be4e848a145f2dc87859948b7c8912148722c711d448a75dab9)
(b 117
(k 0x51c3cdd37ced0fa80bac8290a438e2214a33e86ec1522f917210a43ae47d2449976a2ad1)
(k 0x1c445ce20dd82c2cb52453ad539c28c6505b379f4a52453a299bad10519bcfa4b9165a93e4387ca7427c997c9726e9f5a2eb))))))
(b 116
(b 119
(b 153
(k 0x10146b7c9122c7d91a75a644f88d27c9113e488e699329baf907917c6f5b9166b8f63a8da4f84cadc9f244caed)
(k 0x414d1097275aa768faeb0f94c83ebacdf3e4d53752e4fadc4b8958e68d245f210140a5c9922c9f768ed24279a0a868ea9922c415ea07596bb44123481809ba2ea5cfad7))
(b 123
(b 149
(b 181
(k 0x8d424853e4f34050510427dea279e682a02368c25890a07580a650d2152e7d22c5f041468f64c90a214ff3e4f3414e2262f5424dd3cd0139cfaa5)
(b 174
(k 0x1ec711f4850ca3e882769ce39a64811594a5c676a448d0ed3a96e4c8b214d2d3b537214fa97)
(k 0x11af93cc6525a264a5244838691a7889f8292e6eb1c7ea6a14a58b8c4f92279be4972649bbb61a4353150e0af5)))
(k 0x1c49952c3e02df3741324baddbe489a20869f50f7a90a1f4ff43ce248b7c4cb44dd39d4af91ea38962489bae3))
(k 0x6f3e48b1e4dd07c9c4dd42922769a225cd53448d202389f26da45ae3e9030e64292232bb44d1c47c8e26ba1a48b54dd1f46d9ae6eb4532b739ca7)))
(b 101
(b 119
(b 163
(k 0xdf1922c1bcb2208be751ec1edb6209469f09f356329108c96c8b35cea868f6549227d)
(k 0x1aa7532bac75a0a17986165b66b9a20c78c964a9245ba1a29f0697a92220a9f2f45985b6ceb39c3a4a32446b828751ec6f22c731ac918cb54caf9))
(b 129
(b 163
(b 99
(k 0xea6b27d2d3c4f34344f4b63d93e868465067b1adea7d057459d607d2796c2b20c411cca38c9e6232a52ad2d42cd659)
(k 0x10f8c9c4de1aa2c3e6327893e0de8b2c8822050d3aca1a3e8693f193ccfad1))
(k 0x82c6c4d48c7109f1647d75a1b0f3c4f329c106421166e965f2799e204f9553282916711e50b17cf11044b4b24f89f0ac8596c6b4c9f61ed1))
(k 0x3cc910489adf221e1d194dd38ced3ace254832a646128ceb38d62d51e285a0a6e9228db447d39ca7)))
(b 161
(b 81
(b 119
(k 0x28cb710b58d46c344ce710551a4ed737cdd05e299be6b882a42d53e91b1f4d7034cce4e4f9fed5329baf936c4fcd7619aa6d9468b96e0dea326480a4e89b5cf341d193e9beed)
(k 0x7c962a09024caae879fe3eb54a70468e305195f203d2ac6cfa78844c712a8e70f3fd3f28c69156518927d1b5da21e9fbb4e713465539c6c3))
(k 0x125414f120a6885e2332142cf12c8820b30f768fa9939c28ce23e9be1ba7d6881468376964f14cadc0ca97164a985932b9))
(b 123
(k 0xed025ef586a95f2df24a4ba5e7c9ea8da6611ea522e1ed708b5292e0f54593c972451e6198ee3)
(k 0x3b437cca7f9da132db39d4b3e5333f5ae8596eb943ca538ca707abb5324690a3c9ae58a1e539c6c3))))))),
(b 135
(b 169
(b 91
(b 161
(k 0x1fa8d1544bd4a5ba0c6d09ccbe1a4b9a69ea5a7992f82a7c4354d4694aa194d5ba1e7fafc5b97a5cabea08da8289f12f5e91e6aa354719)
(b 173
(k 0x41bd49f12f3d8e635a447a91e1e6974acad4bd7264adcdb)
(k 0x11994922b92941854a49cdb1b47d235725fc148c8519232f27d4a8797e3eb44466be2aa1e49c6150e5e488535e697acc79a3c86b256ef5)))
(b 161
(b 81
(k 0x25ad544d233d5054c442dab3310d7aa5a85c3c254d52dd2ea08fa7fc84aba863e96e0eeb72349943c8f6a843d1b575edeb1913293a323c9fa0776a9fb1943493932a8a87212870f3fcb32f)
(b 123
(k 0x157468ca08796662f54a9acb1)
(k 0xee458fa1bc779e93680a645061e4d8b73ba8c294b769a3c184fa7f82cab4f546505469421052ca8d212856e58c2c27aa33593205990a8c65568ee50a0c4c846cbca52546526cc21b4a52555a9f)))
(b 146
(b 113
(k 0xf53fc754bd0543c26cc264a1e4ca0a9f0318eef530a829480ee9926946309665f19)
(k 0x7fa447926d0f2323c922d502ccbcc22be97c3c8d26cf2689230b11951890c9c478ef195c81de0f233d49b256ff4883ca8c8b1c48f14682a52b94b49b0e14b4ee4da4616b7))
(b 111
(k 0x6d414b71f55f2952925e5292af5038547438d932ff0912365e3c8e23a8ca11b2f1f54a5c9fe0f23ea8c8d8ca82ae45d124a11c56f0b)
(k 0x1235bc6c465368792e90a36f51217aa725ea829692f0b091909fe3a8ca8787743cb7254a505930c85ea21f2f1c48f07797972328e247adca126490a5e87932b185b84d1)))))
(b 161
(b 181
(b 134
(k 0x13b4bd4b3d427a7b5296e7aa0d2b41c545418690596a6a84a7c9d9eb0b)
(b 179
(k 0xa1c85414d52d12d80c141f546133595044ec15aa232996c962232ac9f5eb3d)
(k 0x10527d35464bf06b9ea3e8693e9697eb325e4856d1054ccb4a34653516e2494e1ad324e8e22d8f647cf5065889ec9cb34347b1c5194d52d23c4edb29a87d4cc899784adb5411f49da1a64ea2557f01)))
(b 175
(k 0x952dd2f2354708d4196e97c0425e6da090682b245651a2333d4352d26cfa82c2cb1)
(b 193
(k 0x46a8c99324b104caf5051f5726485ec04c2589360d709414614050d26d464ea548f8fa4696e4785bc7d053d4ff1f5724e87d4bc8311a309469d8ea6aa644ce5f052de0221a5b4eca33d43ac159289)
(k 0x64a0cbf464990c94153a58c2c28e163c9164693252a325888caf42cc970502f4193e23301414fd424eaa32c52b33))))
(b 153
(b 176
(k 0x10b0489ec692a4ee329329d25442d4e7992f42c2830b3894e4cc6c954e96283c3d0306494eadcbe1e14f1f26448d3a97b9c9da6a91a4e86b263689)
(k 0x43d3a48c04b143503344264f3089a1a369d2c61e81bfc2030f3e82f6030f195274e9630b))
(b 173
(k 0x2e51b1f5033450f28c42e069990b29e1e5f8e71276990939e0a79d0c73b64a940512a5030c0da6b1)
(k 0x206e72dd0542c13a82b56166484591f0b25489112c92fdea41d2f42c3a81c4fa391e505266166994e2c992f52fd630f)))))
(b 143
(b 117
(b 181
(k 0x7d07d709368fa2a4aa8c8590b4847127c853097e39916b311541a2e4f82ca85031c49d8597e4aa64829ea7ea16699e2c9)
(b 175
(k 0x2cc28e165c897acc7d2e4bf99b849b)
(k 0x23ea342cdb23c3fe52648ff4551b324db909d63c45999284a2a6b0a33fd09325e295a3686a328a98464ab6664da54264a3858415724cb4de28f99216733266c922c9926dd6a1)))
(b 111
(b 169
(k 0x14328685a327d46c2461675942448895fa3420d664c9b64f99248a545086f1950f1328a992519dc5f2ccb20fa99418b2c845b1dd3e4d85f26c96a1a599dc9548a740e6c94f90a5f8a1a14b34490ea5)
(k 0x266b34abad152850f1f4e742c9d0b94a9928590a434e726533214fadb))
(b 123
(k 0x1ac5188547ca32346b1560a919fef944a94e143c1951f5c851c3ca51318793623741536428d23e429fe4640de071b43d233fd1f46a25f2eb)
(b 165
(k 0x997c8266662f358820ba70cccfd30a547736c938466161aaa931c99829fa777c92a9d)
(k 0x45348b24c8fb0b1056a9121fa8947c711dcd29f046c6c8947cd54fbad1708c964d23892a216fd0694f8b3053ccff449d699a06db)))))
(b 147
(b 113
(b 91
(k 0x42c2168f829cf272753f09948d534fc2664e5191f338092785bad03122759a624429e8d2aa525052997c2e0a4bc46a5f05244828f64cbd44f60a4cc2c11f317a9463490a4ca2650bae32f9)
(b 146
(k 0x266b9133789ce45936a125e83c0c4a91e4c90e1528f2448b21e4250845d235149c1853f193289949c2b12c8b2a44be42f11163d93250c64ee0c29949c913c536f9)
(k 0x264a313397942136a12e47d8ca26f920412948c860a1948f2447d0d2488fa778c93650a7503)))
(b 117
(b 169
(b 161
(k 0x24f0d42d213d42b642879364a97e56d21389ea1dd431710b87a4e4048f448a6a5e430501f4eeb98b9124d85ccf49b7a8c25089ec3c1bce250a6d4719)
(b 146
(k 0x24f052751928c911193aa4287bd43c6664295a4da4e7a9331d46527d7212e9b48c5c82ada2b3195053948536359ee1ef2f4665a25f294cc53eae8794290c5c9b07d8cbd4214ee233174da467b0b)
(k 0x8bc3c1232f1293293644c64a143d3a122fd1297bcb49740d372b24da531956c2c0fb3d26e32f505f328ee51922164f143ca11c477464914e897966f502dd667a9096694c2d1305)))
(b 161
(b 181
(k 0x9ea540f53c8c27d2867a90c2c484d6b3099308fa5197e2833348d2b4d4bf465213882ca654301)
(k 0xa12e426d4290c2c359424d91f4050b3e8993d50523d132720a2e49928cb316651c152a85851c15214051750884ae41d62ea6c04534d68ca430b1424c90a4f54647c14fb33))
(b 181
(k 0x41c049d34cf142c8c274e210b0156a0650c5c4155251bd43e8c2509122ccad22d4723ca51d4893c837932714e921415031f4991642ae0a81a250b0b)
(k 0x133285194251b2423ec2c9d0b92c8859f6664d90a04cc661648c0ca12e55a4ec5c89))))
(b 161
(b 119
(b 85
(k 0x10b1dc1d61646be4e53c4952852727a50a161ed1f2563653d19235277cc841669542c8592a4b358b210b829ee908519ad2e97a3513464eb33)
(k 0x13d35a7e4c84199a340d30b154ca388528994214d35c85332844fc758586b5f93e6546be47cad227b270ad46be6421ac612347522e6695))
(k 0x10523423e0b0b08946a7e0eb3d2954b1861e89c042628552a7e8f9422433147d0d1d4891218288f8cbd51af9))
(b 169
(k 0x4360b0b25427d054bcfd17a4f8f719085b4cd98a878c55318290550482a9ebba2e85a27572863277035aa47b8595a7e92e4f8f129aaa88f1eeda86c2c9f8288d42d41284b6c1633214ea66b9)
(k 0x1052fc8b28ca542c9929c8b9429d)))))
(b 91
(b 175
(k 0xc972c8d3b42cff1ca80a32eb31cf312e3d91e64a8705)
(k 0x9da5ed90914ec2dfa46501759e6215074bc31d3a5ba5f0b82c9cb112d4649985850602d90b7959230b7e93b13e73cbc2a89a4696f0b829e6f9))
(k 0xad075cccea8abf52b091a166556916589e682c0c9d12172897bf60a9d9fe122b7266167988c9a4fd52d2b0829c5fa27b195457b50616773fc54e0a2c855244691435698e591ee164ac853af9)))))⟩,
⟨(b 97
(b 123
(b 167
(b 170
(k 0x43d4526cf323aa2ad4b3)
(b 92
(k 0x125079c7566759ee519fd51464ad93687a66ad2bcab91a69a727ba520a3330d63a88a4a171a7c361eb5)
(k 0xfeb13452f1b419d623c86a30cda24ad4ad3ac368e634ce11acf74743ad0e39ad6423f839ad4d11257b99857d3c452c47987939474f727d254d88c77)))
(b 113
(k 0x19e88a1c8b085475be918e6649f68883c8daef9783bc45d64d078b3d361d711354df43966b511e3d8da4cdaa788ef889d67f)
(b 161
(k 0x3b924b50daaf2ccb726c2de4a3b9fc3f95ea3)
(b 143
(k 0x445224d092a6cfe1a8d6b746c24a9b3f93e949e236836bbe228dad44966691a528da2251a1eaf)
(k 0x26d6e36bbc6990e7d8ee4d93334d113ed228dc8c5695e43d83369662a9362b4af11199ad5213ed2251bfc07f2e90a515b95a136b52b4a33ddaa36842a446d4a55edf)))))
(b 111
(b 95
(k 0x4bc6d1fe369ae0ee8b7acacfb0bd368c34bcd755d01289217f8bd93b7c1df4f49dae2e90a74a02d5)
(b 116
(b 167
(k 0x13334ddd4f36c979b646dfe8784cb551ba79841c4734cac410e8d9096287a9e349b60ce5136c9911c9f21d366d)
(k 0xff0fe4390a126d521dae7fbbcdb46c10eb191a662c47f26d328dbac0ceb14da1e908ef6ba36df))
(b 102
(k 0x1fcdf3d4ff35c3fd326aa1437d0e3549946dfe7a9156d9266d)
(b 88
(k 0x15e7313cdf384ef1fcfb0d7959d604977c9cff6f9aa6d0921274caf51b75a5e265ea6a86937cd56b9845e9be85)
(k 0x1aed546c0ee6d5e9aa8db7ceb07a8bc3d51639a6cde0db7a9fe799ae9b3f9527d83adae8b46ca93fcd533c6485)))))
(b 113
(b 147
(k 0x504c37b4b5de6f9ea911ee10e81265ea21c9b1e46d1cc6777ad4484814b5263bd115a8ee4451d3bcff3d4c2f1)
(k 0xb528a446919c791b5270919849343cb3789f6459be21c42516223214cc8b26d0e59bd4af33d6a3ba4e99))
(b 117
(b 143
(k 0x6109caf19c1a467518b23c8ee3fc64d50bd1fce2349f612a5a3ca7c4aea29389ba4e96bbcf56aa443ad664893e3f9021aa9b244af144e20b687202759fc734c8f2b5)
(k 0x6d9849f1e4308289fc8135d6a348f2338512d4794893edf49c7f94f143aba6e3ba4eff37c79779fa079b19ff674dd197a9d2d5))
(k 0x5dcff028acd225787ab5c915ab7c850d21ea6921c9f0369c5ea4fa656a6f97a0c2f152c3d5e25aa649f46cdf57946d1)))))
(b 85
(b 111
(b 167
(b 82
(k 0xeb27d1750c30ce68e9f69118648afcdb2728ca129e9ee88a3a909f6495b70b)
(b 100
(k 0x2dc464576a96b2521a859ee7d8219fd192fc918eb3c20c6d3f83f20d1b1b4ce0ce5520cb51b4ae8b0f7439b62a49936efa1b643294b29f)
(k 0x126b5244bd13c872651d1070b055859be4c8f30f2fc36c835293215e8d20c9922e160c28b1e46d5a97e2b71735d332650b4889936d3e53)))
(b 179
(b 147
(k 0x8b9e5de939ae9b214ff)
(k 0x1b6bd4444c5215e867c849b2c9b76b21a98a4a7f8ef889b6811d61d69b6794a6d8a543cdb5ed0c3cace93a424d9256d8db1e5398b8994cc4c8c29b75adc799c2282e14750d759fe7b9b71b))
(b 161
(k 0x16419d168d97b1937c990615b8df5ea222c9323c99e830cf4d95e8d89d9fc8521c8b5bad4368d26d9ae3ca364c88530c36a645935c21936794ce2e9f)
(b 155
(k 0x50d07136cf4e51b1dcaf2dcd50778b99e6a842add3183857a15071dcc33ecff26686172bd2bc993564e9115e4dafc45c915b95eb514a839b64c9864286a8da852086d264e146d0f3ce2e9f)
(k 0x17aef0209a6763549930d223bc995c8679ab5b26485444b72e4f28dc5c5e939245325ca22186365f8916abfc5a93e27c4d93f3b2e4b24884fbbce13dcf224e9127daad7)))))
(b 119
(b 82
(k 0x42a644b19cb724c911ea789d64ca8cbf)
(b 64
(k 0x9eb5021ccef54597a9c9d23ca94912fc0d6915e8cea90991e8bd22ccf338fea3)
(k 0x4890c1ea672190ea3264932d42f4ce5aa9422e915e9327599e41c672dd461d67897e992455e458eb3d50b14385af51b33d4a41)))
(b 123
(k 0x45c811dccf0214aed510d6e3ca6c08d61bd45546c855a83fc746d21c41244e93d56e9f1177a96a4f85f1dcf548a1e22848bfd0b45d0aaf)
(b 117
(b 143
(k 0x49d228590aa922c3562e93902758c21290a21522a32d455dd6879b6428422c8ee48a64175d612a2e6a9ea6da1642a6c3ac25348b2488f24c9aa0a76545cfe3dd1d0f5a8becdb3a4384f26dcb4869f)
(k 0x11727ceb0e675ad47da4413671505fe3c9d20f31729499184917ab548114a409065a89f1e4db06dabe76288f2b52946d4c8551749b55d3305151a149942d22df))
(k 0xbd3d4913443681ea0c9f7a8d65283693ef55a90a48a64b3)))))
(b 113
(b 167
(b 99
(k 0x2deeb45c0bce64d8ef5714f12c2d3f1233b9369f9162473f4666623b2330e1ef115730a56618fe9108b59857ccd0e3d8fe17840a1e420de3521c574d845a1c7333caf1e61eb5)
(k 0x772d4b234a6cb92569143cf104d988ae9083fa6c8722c4ad3690a1f3156c2c474b548902df))
(b 142
(k 0x42c7da4e099759fd6a131b5a6c998590ead24421d22569322656a36b7c2869b7985723d3310c912d4ad77afcf1)
(k 0x51afcb543c8710e4c8a1935224daf442d52518216ff3ac774d9167f1cc81214792f51121ca928d5a7e851a6c4f22c7924410a571fd464591e4883fbbd0b21d37391de75c457eb7)))
(b 117
(b 161
(k 0x1a2852d50b49c9b04d9fcb23482a86a9b4ce16428f2ad0d12686aa1a167f8b89b51728e4e3ca642af1726c794c81aa6c7948546bf)
(b 185
(b 181
(k 0x851b4791145f3f4a53544e50a4c9aad1)
(k 0x5fd45431e44536c1d8ce283391146768a2a1329f42db64d214a50b51d9365fa673f0da5c9224cc3b2b4773fc671c3212a94b270916a8a3114af1b49f2e57e5aa4e4c95b57))
(b 89
(k 0x51bfeae74b54fd2ae48b44123749dea36893e5c8a321d2b43d297f9f688afc8a97a489c2799b70b)
(k 0x1fe1d5fa447943c569227ac2c309723683bbbce919d227da1e12b36a168897a94b44355ded706a95a9b779d23be1e70a42ff2ac9c94972919ae7fa868584f9e50b265eadb0797a9ae1aa1abd5fea5))))
(b 105
(b 147
(k 0x4d9e50b3dcff0ff5aa7ea193eab926f549ce9)
(k 0x13eeb20cb5214813fcaf0595e93e8dc2c8d99e3c902858a1c2d1b55d7ab91214395e28c9f43cb56784fa1c9142d7adf264468f2419fe4f9863fd0b2d46da7d722d532f5))
(b 111
(b 89
(k 0x4995e4fc2d571b4b52fc4ce2e6faae87a167f9d2d5)
(b 77
(b 193
(k 0x13e4dbacb93fc10e9f75a648bb544399e419366ab7cbf)
(k 0x26d377abfcb948cd755c4c9be879aedb2fc5a9aa8d8a1a1c9936cdf26899ab97e3d4d537c992fe1f1711953c6a95a6ea18df266de13e8d964dfab97eeb))
(k 0x20d16f524c43a7d272fc35e4e1af27136f52bc81356165f96a10f0b26c7955c992fdd68d)))
(b 119
(k 0x91067a152240a4e8daa4f12fc8b088a15228d9ea40abcb50519a4db21d1a408aa2563cc44bd1dd0a9f)
(k 0xbd1b5ea6f82bd0e26cdaf55a922992cc13e85264c35a9d6518994a4b542ceb28c698a68557afca9)))))))),
(b 169
(b 149
(b 116
(b 180
(b 167
(k 0x9919445234a51d4351b23f8fa57937809741f4b2579e695a663a9ec4e54a958b29d9c6b28ab895e64ecaf13c5f2ac9f25cfa5309a1a85a2e9363296209d2f43c79ced4a6a8ea67)
(k 0x4ec27c535ca76c1236ab9dac7354e326caf053579aa33a7677972ad07995efd97a1e7fa0b01))
(b 176
(k 0x23695ae44ae3691a63573544dd7295a7a3ccaf98a02f53f45551ab3a6e56a1e1c656dd)
(k 0xaac8c7b59491a270142d414853d04ccbd2b4ee0284a2685a7a949b271c94dd1fa98a469295d52d3146d258996eef)))
(b 111
(b 180
(k 0xed38d11355050fa858ce6c9824b972f51165290a6c8d25c87d234a53547538cce14aab27caf22c7738ca72f)
(k 0x48ced4ccd559d194ad3b1def5105778899ac514b97a2d8ee57917310a6358fa8a8b64da1c25f239ba0276a1e8ca164cd0f42daa899d4e30d94da0a8a9de22d0afd))
(b 176
(k 0x9f8db0495847bbd828598eb722cb11427798e85aac29697574d679a1a8798eaf10e3a9324ea5e5894a2335d4bd0d42d560c74bd650d22c91294b94055ef5)
(b 166
(k 0x26cf780a1f233f5314651b0af80c54c10b98abbcf510b609333465e8792f2e45463698abdeb0d)
(b 171
(k 0x18250bbc445ee2af1146dde4bd114ee1a3053b43cc78aaac21b2b6ca1e8098eaf09f609366390b42529405151155ca36ef95add19)
(k 0xfad187aacb94acb720289a5660888aadde85880abcef07f55c3511465eacd))))))
(b 141
(b 167
(k 0x6706b9e93686886c645947882cad1f4641f57a2c9830d3daac434aa20b0b3d9b2af2b4535b24f84593ec13ee0aa2835a5c82a7c9d9e95a27dde0ce57a848722cad2761ab9)
(b 179
(k 0x85244af2e4999b25ca2a7195e79a0b2b10b0f172c10b9216868d857a5e1a4d9c6ad)
(b 173
(k 0x4cd564f936611c49d2dc4ac0c4a889abd314853b7487395a0260a444893e5b93ab9)
(k 0x3a51b0fd46cd93bd1374a7288a0213ee92b5110ad8d90ad93ed2b2dc9d9dae42369f2ecad6c89da7cf33f60a5b889aaddec1))))
(b 143
(b 105
(k 0x4352318280a6e869228c90d465ea3ead48f454bd202929de639ea3d84eccef586a2a47bcc03b1acfe995a95e4397a05d33a6516132f5434bd1f4f3455311d4873d899bd51f05)
(b 101
(k 0x1051ec4c8b605cef359062190a0d68a90c853daacf322c20c6b4c97211c6f3ccf645ad49b)
(k 0x554fae49526d0f10d0b65e244faad03779a528c94b23cf3829163f879ae41646b168fa24af3808aa995a9762765a9648f0dc7f3d519559220598690eb9374f51ac912147d2345d22d5ac1)))
(b 157
(k 0x274d97a9227b13b6088aa750d85bf4b12b45351e7d982589ce11ea6c35eaf3)
(k 0x304e78ca1e82b0c23e164356a8795a07b2d53b0d43dea0c297d0c8540d5f2c4256acba56e6395a87c2c948b111e7d8ce87a950397a3e95aee4ba165abd60ad53f4f3)))))
(b 157
(b 129
(k 0xcec706397c6785bcc7f3345721cd94dac49522c9727c7d9823b50f6b9e6669628186093f2d3349b1f481ac43ccea86a629185ab4a1)
(b 149
(b 113
(k 0x23eb53dc7384356a537a8e27bc3c14d367382ba6cce8a8809ce85a5a41245333052b47a62f3)
(k 0x13e3d8bab53e9827e93a5595a0a13ead4912acc10de5592e60916ad23cea5bcdc165299db0d3fd2d12f37a3e90a27015a88b404e7184ff3dced21b138791d019d6a47c347b7a9cf2f455e6a5))
(b 159
(k 0xf6469542d5220ce7997647c75eaa542cc511f3cd0f3fd3652879bd4b50f34da1e5ac2cff33843d171d3fcfb4b50121d1eb1)
(k 0x3ce1af531423e414da3a7fac4fd08e95c4059b2d4c410d3790536f358c2c26ca57f88fad4fd7aa1619cf52d4ff3dd62dd))))
(b 149
(b 163
(b 105
(b 181
(k 0xad485534f54b1f4871851303bc5b675aa651f2367aa430d)
(k 0x21af59bad426ef53fd6b192b4f352c59c6f86a9630a3eab901274f34c9ff230995a9ea8ca3f1313549612067aaad4af22c8f1ce9921cb780a232f))
(b 129
(k 0x42d3643942cd2e49f24689a162268155e1a87ab49d)
(b 201
(k 0x16e90a269586415a8b3aa1a6390e5ba443d556568ea21a80b355e7994255156899427a972204631ec639ea752156a0ce75434b92155a7d)
(k 0x182992850b3fcf31f56a5789aad47d8783ac4c8b1f55a5b88fcf50f3f53348cad0915a9ce8795656cbeae85))))
(b 181
(b 105
(b 167
(k 0x15e9919c19e3a4c95e3dd643e8ce22d1e3d9fc79a7a9a9de1e7674c4994163a7b83989e338feb525ef323e1a53)
(k 0xafb3c8d13082d5d2f918b54be2656bbc82a96bf8ea9898a48e36f3097cb6aa79a3a16b2f46dde7f9aae7))
(b 113
(k 0x136ef48c4dbcc79b9c136532086a798ce23e3a8ce9b3e98209b20c351d1f4ef4151ef5)
(k 0x57a7dea799ce1f49b2b4973ccea4ecdc265ce22ae73748f3dcf3168752d49f2ad8216ae72b4fa850439e49756a0a459324e982c3)))
(b 113
k0
(b 187
(b 105
(k 0xeb554756ae7434ff41445a3e3d8ea46642185324e89dc35e6aca262be0af5)
(k 0x60c15fa1f430a270577860cbd05798652353f2849d244b51e62a94255b041d60a5c9e62032f44d054356a7d7acdc7995ec3))
(k 0x10520a79a947542cfd44ccd214e730c52de68999a242b50ea52c14fd335eb3f)))))
(b 141
(b 129
(k 0x2bd3343c10d4aa5d224f855dde9f2bd7262821d36ef3dce958c0ca10da8595aed)
(b 164
(b 181
(k 0x3150a9b2767aa5e629feab1fe08596d329b2168f1e45f8190a60ac4ad)
(k 0x958fa6e979ea8595aed2c44f9564796e122ff4a89b92aff4bcb91e5010a2ad2850a0b6992164284bcce39905329b2e442d56429f639a3d6303))
(b 119
(k 0x3cd5a58a3a7f9672c4d94753b749f703035a5d420c69f2b43d95a579549d1166e10d39a6562f5)
(k 0x952c5fee90245da5ba15fe7a8475327dc0d0f5893a5095b0107baac854793208b26c87819e6f51313dd057a9fe1da5a8f454855895b0b))))
(b 129
(k 0xaf15e7998b032750b43cad05c9f5e6819624e98a7f877a6ca522caf87b9c859424e94a5784eaf50b879feed)
(b 173
(k 0xa5087bddba94a3e254b1214ed46dde8aa16d5264b90954c812a9981ad51f4550121c9b27cbd22d4a4793a5d95e5c90ad104cc3d3322c2071d87936b1628ea429dae7)
(k 0x769a2b5294b10c5428f2368c24e9fa4c9de1defd264950f742b54a53b582738ef12f85a23032940c74947bd5630f)))))))⟩⟩,
⟨⟨(b 79
(b 147
(b 117
(b 160
(k 0x1178594e429823aab4859fa28b212651d7897ed31caac8267172f4ea7d5050b2fe7a1a6f52f642eb1173aa52699eacd)
(k 0x42dfef708349e4af5568f71fca72949b4b4af5ab74a18ce4193e49d3b27cb51b4bd908789fcb54cbacd3334e5))
(b 125
(k 0x19af12949908f318fe3b97569a16a933c288ea69a9cdd23a6789e9cedd3c4f74c926b527a6f849d072533dea96a1a0a3939d4b57b88ca2dd28a9caad)
(k 0x950ea4a9fa758f25f99a6f9fe42ab4b32a4b5264a70af32c9f33dd6729be7a9ae7899aa5)))
(b 123
(b 142
(k 0x1f4f305f1d4ad1fd629d8dadf3f4c30ef1d54a374a51b48739cfd56b5c3c49b5893e8b9ae5b95acd)
(k 0x146dd3ac2bdd62b6eb30caf344cd27cb735de7253a41d6a76892a6193e56996529ce789af1b0eb689af11))
(b 135
(b 117
(k 0xe91e69ea7664bac27e42249fa9399222ea323c8b26c9f2949d8596af5)
(b 167
(k 0x16a60a6411b276e97a5793ead2543ea361ba7d859fa5a81eb0cc149d0b2d5329d1356fa3e9d9d2859924c9baa5)
(k 0x3dad4e92b51106bc6d4a4c96a61885b6d2535d3a4aa22af052bfe867b9de7e9a21fe6ba750b06d4e91a4abacd137c6f8ce3a93275a16a579af4c1)))
(b 143
(b 117
(b 99
(k 0xf303eb74fe669c2609e2830eb3ccfe9f1e6779ee889fa3ad9e9284aa2edd7a9e2b5)
(k 0xb54fbac4f8eb5a9923a99a5793b1b0eb3396a4e992669e4f11d63a8de8c9c2789a64e992a724278a7a8b992959b666c2c579e69c92145cf56e9e267a22fd))
(k 0x274f3041bd532af3c4b30a5b0d1133d32255526f946c12f45a8de3a9e21e6553c53257a9ccd))
(b 155
(k 0x27cb179abc278ce419e25a95e4f97a8d9eaa547c46d2779a167292a5a9e207b3aad48111e5a932a521c9308abc47549a9c2d549b39ba968ee0ee9975ab59ec1)
(b 171
k0
(b 159
(k 0x4f9e48b394ff2c43d67a79a9c1d658a65ba52889bcd3d324b14454e72b04d7)
(k 0x57b344dd6244c3c516579e689a9c7d13ecaa2653a765887f5a935485ca13358a76e933de29935d8604957c6d111e42c56a8f8aa7ba2e859e220d4a9966bd4db))))))))
(b 85
(b 123
(b 167
(k 0x194b7264af29c375a23f93a952b517067916d75a9965b94e4a95a6a9a68b93aa50615783bb74af2955a4c966c31ba13a56b3c77204af6ba66043ab63add47dbeb10e64f9668b95a4d96acd)
(k 0x8511767917375112bcf11b56ed130ce72b4a52c4cb16257892a3e57a5ef35b93e7899a16e58ad452ab4cd67b7c131738c32f27d4a6e852bbcb13dcaf2866e9e66f9cead67b5c35dee7894ed5))
(b 111
(b 147
(k 0x35e4e859a2739066fb742662e93a167ba3a67a1a4fbd4a18ce4f8823aa3624ec146e1673bace5117999824f99a0868ca7ce57a94a15993ccd6f19c84a7ce5758b74d5094a4eb475154652129616e9)
(b 155
(k 0x1473acb549d3b2950b174a90af66925404ef7598285b3c42d827a96a16b1d42cef5bb74e5)
(b 179
(k 0x1af2136ccf4f4b139ccd2366199a2dcc12c6969994af519e759b62bd6e1ba529626bd2dea668eb36e36792366896e609ba739966d99a9905ebacff3d5965896ea7)
(b 158
k0
(b 143
(b 107
(k 0x2fc5c75214351b422ee76ea5adb1163b9365789615e6f434752f506116675a8f345d3eeb)
(k 0x3746727d431d67a8ce3b97a5b95e11779bacf54b54b4453e791d4075ba758cf15e5b8da438af39434c15a8ee5e8953a8299eef33ad3e99))
(k 0x29c978f2266754952f2d49f53bacfb444d70cf29c99759fe6d9aee73343dccb14b4f9065ab0cb739cf2609473054e0f43ad3ec349d32f5))))))
(b 107
(b 135
(k 0x13e65254a50db5e9c216cbd05eba5252d9470127c4ce32954b5d675042e76db3acea7a8db2f4dd41836bccf50f5112952d4fa741eaff529b6b5)
(k 0x3a9aa27c162eb3fdba4f9d4e534dcec13c4b536c45d430cc4f17478a86f3384d33a83de2e8b1bc9927d6ad1))
(b 113
k0
(b 135
(b 99
(k 0x3ac4edd6859beaf345113046d3d49507fc6cf54ea7c57ad4d5)
(b 83
(k 0x57a165e9065aa744f9ce6d92a979ae6f97aa53543ae164194a4f96ab7)
(k 0x1ea68a969ea5e7fc6c3fcf54e9ae5a96f0b05ab5cf53754adf3542f446c929f254832d53a6f8bd3d4b515f4f97a4a9badf3ad4a6a8f53cc296dd85bacb507f4f9526e9464ab7d6e61)))
(b 99
(k 0xb509f5a8e6518fe788ee5e9caf5204db33c5999a6f9a21ce9f345115ab043f85a9aaeb335ea729e26d90211d67906eb3344d1ac5734cf10af8b8eb3fa5a889ea438ae18ce15ed2d3bcf76ead5a2b7)
(k 0x9d9d4c109f74902d53c4db35c9d30ce701ca755e54a166f9aa0eb0b334af37cb50eb356327b95e5496a1eef31fce1334d54f9e56ed1)))))))
(b 123
(b 155
(k 0x4e65add2bc3a96e57c94ad0b56ebd4d5056ac50e5a96e528eacf)
(k 0x4e8d64ca963fbac7a8da578923cb3427aad759e266b54c30f55696a7e9e64e9aa0d6f53cd9a444d52d5e2658f53751332c412bcf358d1b4bd4b01ae56ddbd9eaa5a65d6d1))
(b 135
(b 166
(k 0x616bc6c57875c1cf5a5a565b9fa792b41de6f419168b97aa70a197aa736d068d93e990b73aa3e7595e1d6ad93836a953edf)
(k 0x3d4d5053abcea3fa4e2f49f4c8d6eb0d77e88cbd4ef418962b499358fd20d5e6f83f9faf5264df3ae4edd))
(b 143
(b 107
(k 0xf375a0c9b2d4df154f1)
(b 111
(k 0x2bdd6dd3ccf74442bdd6749e71b3354b1ee4d5ba96a2289bf413e1e974613f835ad50e5790a3a8da16aeb2bce60eb27cff332aa64939e6578ef6ea5a4cb7c154d76e82ac85d6a5992669bed5)
(b 117
(k 0xfd37ccd1e66e8ce3a832791aa67a220dd79a6c6b385068c84cd36eb3853e668550999accf2a9e67b8b6a59fc9f05b1aa1caf1cd6a99)
(k 0x43abc7946c3f9ea6e875204dd549268d9be3c9e63541fd9e7ba22993cd6a51b049d))))
(b 147
(k 0x993fbac3ade23cbd5173fccd0b59c84ccfe69ba4df2d4dd394ff0b5308a2a599a49bd5134c847bad4e0b3749ac8f3d5028ab04759ea6f99aad)
(k 0x1ee9f20ca53c5327eb341ae5ba94b16683aa946796a3a93e788b53ce2658878b75ea72a4e9907aad5ba3da0582df))))))),
(b 141
(b 107
(b 179
(b 196
(k 0x1ca87a3c20e42db34ceb2b4106a53ad076995a27b116dbb4f309b408b3b950724472ac4eb478a51d5665684bc9a2f15b439fa869049b10d21c828142848bb50f2d4e526db701)
(b 184
(k 0x15578a1c1db1b308b1d04f6a8a8cad0545bf0d51bcc3a8f6d30f6b1a82a8a36db)
(b 178
(k 0x9b404d923cb321ce12b535)
(k 0x266a341ce521a2830d556663da1e6dc05293c42d6020b328d06a8d5476d04b5869a623ceb0ea768dea345cb11ecad41c8570c84b28855447b23c26751269361d6364cd2141962a386a1ef3))))
(b 134
(k 0xeb013dc4b22ced2a44b602a89d276a444249b748df8aa227b952f103dbf4f706cdb26ca996b94ba9ca84a5a1bc811ec8d4250f3b5218085f1bdeeb5)
(b 114
(k 0x418bc3470871224951045f86bd4d5425071526c9d298a1279a5a70bc5113ac1dc830a8c05bf414ce1a748fd4051569897c04d504aa445efd1dcdb2b65ae5)
(b 104
(k 0x1be8faa30d4541ea894386f21d694561a459d411f7ad461a7ba2a4a9d29126c137558abc41aaaa9ea2f869a645b94e1)
(b 89
(k 0x959056aeb10f86a2a4d91343e5a8fb9420542388813ac9120bf489048934a11e29b4395a0970d22c9b10c7b20c3950e489562dad48244b7c2d61a6f92269a5a78897a772d4fdcaed)
(k 0x434f13d48122c9b544435ea698f643a441783dc4c8112f26aa69b96275cccdb969eae5))))))
(b 111
(b 114
(b 102
k0
(b 95
(k 0xcad5224ed37c1f2893b5ea083a0a15bf0d36c3855590a02989e684a2a10485224819947d868969dc7322db70b)
(k 0x22e8537d270736f8ee35916969d67cb94db07d1c4ed4e9065291212c8b25c7717d2d079a8e1a458d670a0d0b0b)))
(b 104
(k 0x7a9bf0d38437d2e8aa4410e76d0477869f2e527c0eb438a28dc85113b5c280a6a504505c28339419483259162992e448892b8ef5108348a563ea5ef38686b26c214df0d21e2b0b)
(b 179
(k 0x5061a35c54e13cc32922a392e0ca912f52981c844c67a299e61070d396a294ccc20d228921a107252f4e553487a8a7e2446f25c8796a1301)
(k 0x45d0314786a5e87872c35da3491289a0648883073489064bad45b1ac8b1bca2a2a3790f96b95bf0127d23))))
(b 103
(k 0x99b85ea9137c6b09d9d84f906617aa2e08124ad4971adbe0beb522c3d4ea4a9ac773a522c9041bf4c26f8fd3d4df48a8c1e2873d916819564d9129586fa1d464f9ea3dcfd1ed033d4571dd92b1)
(b 113
(k 0x10f0b54080830d2d4654393647a152301216869e6a305f208ca3093644842d22309e3014ac9547848c04d3455924548125546d5)
(b 95
(k 0x42c5c80a070b0f564946082f534d0b4b48321aa32887a4a8b1907010f50adf36c0d7156491e4a94621a834252d48d0a3887120d2d224ab42616ed)
(k 0x203333d42556a41a2a47a161db0b20d468107bc8c4050d519caeb1f280c2ce26fa06d5))))))
(b 153
k0
(b 147
(b 113
(b 146
(b 184
(k 0x12c3b90e42936911a4a308728d8e7ca5a478914d9d40ad36208967e83b9e48117c40a158e9f1035089a7ea661c89144a5e9193a25e79284893a9027b)
(b 160
(k 0x3ac5cfd42507)
(b 196
(k 0x131050a7df26ba6b090918ba8648d174bd3d27a989ec425e28f7387b2d484a3e9f15d3564bec5cc7535c6526d0e64890ad52724499a4297bc4e53d91210253bc4729f6912251f01)
(k 0x2e72122d0f0142c94fb28cc9085209ae73a029091228c9123e4a4dc24f9))))
(b 116
(k 0x96b247b10a8735c2f9ca6b8de439ce7c912c7374298be4092d20592439ba9502fa9d0a7e9f24a8508de5f22c4f2549b020becbe328c63da1e5a449bb01)
(k 0x28491080cb5ca203094b4f94bc693a4ea8192a25a57254e948a242841922995a02897293e42420482c74cce942c4b5424484297d2d40c04eaeb)))
(b 116
(b 134
(k 0x9f17c6f9692244a529abec0de9d9692a4492255a4301374225564a8be509224ac5f22c6b909baf7)
(k 0x3095a48b7c4b68f2112996a4a7ba4222eeb80be410e37bde5a7f9be2983a8e6530f929aa2ad21e1a4944a51637cb44a5064ba372180b5c2450e6b9bedd))
(b 146
(b 184
(k 0x13e35cb52110b7c89742d21488fa4f9ca9b1fe859f222ef94f84dbe4ff3b52342c3e52e6f90b64a6e919ad233d)
(k 0x1228584cf480a12389d65196664aba769f68b1227ca1622c8537c244b635b25f66b9ca1e30b39437caa35a46032d25251966919d6e9))
(b 111
(k 0x9122e489ba8590b27c917ca14e50f98593e419ca48a8c455be81a2e84a1675a0227d0b7c872a2c8514129a465ad7)
(k 0x7fc04c942cf935c14138a2e1e0789ad2d389430f649227ca7420d0b309124f9ca0c9b89463e9d42a592e542c404a33a9ace23e46b37cb33252d39542eb)))))
(b 155
(b 116
(k 0x11aa12548b10155a24104e6418d644a44236812260256a129a89b2449f22c971946128484a5aa88de818694c4b87fbf52a9b830904fd488c74051212b8ba46818de412255a85)
(b 111
(k 0x5050b25ca327c3e50b45ca6209122827342ca325cea25c734aa44e520c22e83a9e7f9fa41157254bf434dd220de2f905ca4fa1685)
(k 0x81b95154d425c6b48822a9b4ba4486d052d2030b3a93ef3115405433ccea2046122473215ca4f80bf2163c05094f4f3085d8e0284cb425686399022d8ee969413250b358a1c04fd63c5522d3)))
(b 111
(b 169
(k 0x959ea79244b53942356a91922485ca88bf5270509240e0c9124888a94d213752d2852e12170a5a79286070b)
(k 0x256f549c4ae5b0b3748b88244844a56074b0eb4fd67768f2488611d4468c2b527ce512a917ea2e22e97246161da448f42f9e46e906852460721))
(k 0xf32d40e31569a5a4ab242035b3096264886a22e134c86bcd37b68c9224f942cb1288572d52122475274f3768b5185031d49122a2f93e3b946b1069c1e2a9696ac902da193685be5faa1))))))⟩,
⟨(b 97
(b 134
(k 0xd68108e878c2279362d8c67ba64a720c43cab9c9ee3d8c61850f514f748d2939535444fb39a7c1eb0db38c27d8f742539516461457aa9d353de1e43c9d2b4811d4b71b4e535e5a5f)
(b 155
(b 149
(k 0x4e65b0d3cc79a5b014247b46c909e69e8429323892e30c8e0244c94dd)
(b 173
(k 0x1eb213cc8cc04fb374e5)
(b 117
(k 0x47d3d86a32533dd254b50904f7a9ca5592f01374fb)
(k 0x3d47b404fb4fd250758b8c207b53cdd23264929325c8e4792022d9f68b94525d21464fb7a9d44c90e7a9847a44c7cdd2428ca12809f6728c2f1))))
(b 99
(k 0x4f46b14c94a7a8080dc04539c9ccdd27a3180a2729a9cd2d29879bd47d3da7c35d5a7091224a7308e8529c569b4499181fb5cf14cc1fbfcdd30830a06ff214dd29e1e87)
(b 169
(k 0x9d0d24e8877fa2e3e8a66d374bf088b6cbe8b92e3e86d1d4891f4613c50e6eae427e1a31a2e43a1e6e8f6d1)
(b 92
(k 0x1fe4dab47d2e4138a624aad4b51143c7e43c3f36cf65f10f3c54e1fe368eb3748d726b9ba6882432b5c8fcc2097011b4b2a5a3f34490b755a87)
(k 0x4f87e5f1d46312d6b9fe8f8d780a1e9ea1cdd061788f514cb93692d4a501374536b93a87c4c7b07aa7c87568923c84dcc23aa1c731ed7210edd4a43090e3d96e4ecf5a27d))))))
(b 85
(b 167
(b 178
(k 0x871ac8126c15aeb4667a5ba7c8b07b2fa740f2ab758ae4e9e613d86a4aab87a64b9)
(b 169
(k 0x24b113ed0f4a51910f4667a6c9c292a03393748792e4c93a14ab625e3235a6f21)
(b 187
(k 0x4e5014652908b274f64ba032137447e429ba021d767275258c88cc453525d2987cf4c9)
(k 0xdd1ec3762289a966ba6e1ed29879c4c910f5593a9092e798eb294992329ba1e8b9e69d388c20eab92948b27c6143c4e67a90a74bf63))))
(b 111
(b 102
(k 0x1b49c8445d68c85cda849af3d39417dca439ae39ca446e1a72a12c9)
(k 0x1294e8da2d992728a65f2649b01c6725b4d90a46d4332cdb4e83716d1b1b40e596c9602d74c9bc086999485672872a7290a12d7809ba87))
(b 99
(b 181
(k 0x32e7681bac851e5172528884f4aab7114818bb4450e1a929ca9c992d7)
(b 161
(k 0x21cd936d4308b87d3b438d66dafa3cce440511969438694384a0689b1c39856358b62067c9bc4f2ac97809cb2505ba18925c9af1b)
(k 0x13b52c6d35c9d90a2071f6f9b6369a22373b3cdae8900c5af2d80a2e6d9d41ae76859b68b9ae9d)))
(b 119
(k 0x6bc6d2b969bc3aa5202e6f48602299e66ea5c7b)
(k 0x27d0b37c1d7011e50f42d962da5272a2e43c9745cc722c9b6890ab71d63c8c244817e1a9f6386bafe1e184893ac6d43a9443c4f1e5a246c6d1ec374a45b405962c9ca9d)))))
(b 91
(b 90
(k 0x4a4aa5cbfca737c1f3294badc1092a85d32908086174cc96026eb5c0d7968a532418e22e499375f26d)
(b 78
(k 0x9cc0513294296024ea26833cc4053a8996e36c6c23739809ca3c95a7996e639c4fb1324daba6594a0e5809ace14446d36d199cbe40de762d9ca252809ca6b36d3a36ccb1a44136885c951b6b98f2d)
(k 0xc91e4db18d0f31c09e99879ec35892c852d20cc7808d729834b85ba97)))
(b 79
(b 101
(b 134
(k 0x10110f7b9f680c6c790e6808f22393e3789f11)
(b 99
(k 0x2ba5c3f1ed011e49f3cc0fd964fab40b86e13d35bd54a56a02404ad2a8d26f)
(k 0x1ecbe4f9f26101eb011fc85390ccdd11d5a8b21e3587e1f2b745d1b1d4cb5683865287c84173ccf97a8f529cb932d13396026f)))
(b 99
(b 181
(k 0x29c5a5b9d63716c790f4c9129539fee509eb64eb1e52546caa13d439554f1709ebfc251e45b1d4c9168cb21c751ea2e5bbd4208ea1ff433653955d1b2a992d7)
(b 149
(k 0x18cb41565b3b3dd1b3d44350e613cc868b19bd2125e02849e725)
(k 0x48cf53ac551d472bc53b45d3f143948b68b9ca40a362b487538082cb21cc2650d54b29ca57abfc439a23c9ca809eaa5adc52eea0c243256eb4b5173ed0e4d8f214e7fa467aa06309f687569e66d)))
(b 107
(k 0x2150f1ec830ad37a3e7a9e28b1b406fb94eb1f45c7a16a7e0dce51146f1854b7f87a9ca94c8513878da87)
(b 105
(k 0x215bed71b4f921e3c90a6f184165fe1bf0d405131bdae1171b9a273852f9369e287)
(k 0x12531cdf43c6b27c3a9167890a36ae44dadc7901be4a556b9ea368f21fe4296e6bcf43fcc3290e63c902c94f9061216fbd50f45c485fe759ea6d091b7e027b9b27ab5d2ead)))))
(b 73
(b 99
(b 181
(k 0x3cca4a712594bfceb3251b14363a36d70f994a6ab388cc8443c24ff40cdd9e992f5)
(b 192
(k 0x1af2d4f4ff4246d213290da3cd21425ea2da527281be4739424df3cd2125daf01)
(k 0x10942cff1f2f50e55b8ea7f8da272ff46c1f7595a0e17f8d4f3424eb1b5eb670837a8da78a160cb7aa0c3b7f984968dab89ca949ea79becd7)))
(k 0x5ca148b3c50f1d4f51b47902d92edf4085f1a4972e5168793eb7324f90794d90a0f97fbd46d4bab40df252b5063c8c20cc5f458ff1b44935c4b5ae7c9e2369850f43a946f9366486d97d163690aa7))
(b 101
(k 0x40a266f07e808ae3aa1a8b424170809cd06149169093e84a641326f569b6349ce689723cbe42f9167b9f20be8b1d47911c85264ab27e5a41b24dd)
(b 99
(b 181
(k 0x1ec6c8b1ec75214154f6358b63a917090f68b9eaf90550b8f69484f10c3f438ae6e99283)
(k 0xeb0ed3f2b51b11b20dd6568da9fa4e7cadc751848ca4a79a6a6ca1a2b5193ac758481b55aeb3d4617cbfc4267e0de551b4851d65a7aa36798c2d7))
(k 0x6f17dbe812fc1925f369025bab4184c9568f25b8df428f69f08736916429921162d87a9c7c90e308408d443996f929c857fa7e15a81185ae21c6121410e7b4a4be8b0797abe61ea5)))))))),
(b 131
(b 113
(b 165
(k 0x4d442d023ac751f30d510f64094663976404a326cea1163bc749b439c4639c2145432054d3563b090c77e90e2061e10f2388a2e0f73b43c771592f926c70f64da1e172d)
(k 0x21616cb4df02d49f2d809be8892a8b9ee81b544590350d175a8ee4388b0a38e87770a2a96d0cfd85ab4c3143849aa61a3e09ed53854f4951f85885cb418f2d386165512d8ab7dfa75))
(b 120
(b 196
(b 179
(k 0x7b5f8ba78a743ae5663a2e56835d1dfa8d11f3f51a56a866a911404c725c7778a143c4c656827a3c9763a2e75)
(k 0x8091663cd4255fa23f3580a121019ac7c751358aa12fd42b7c3ddbf1724e95a1e5f9e6eb0ea10ab57e8ee0d685404ab25c7726de311))
(k 0x1265f4247998e8492a1d6bf4251114d84a830b3ccd72504ad063e1acb57a9ae9a8569d48b8bbdc256ba88a9a214d742c7725420341a6c44d60d711504671d5364d4971bf413cc42a824bc2d8f15))
(b 155
(b 116
(k 0x424475aa23a534690a6311b8ea2e849d412d8b98cc74682fafc6724d2a42c7c4ee129aa1efd)
(k 0x6b0789ae9a928cb2fc750858fbc63ab34b48326c8b31c9509625afd20c22ce2951f4d7214425ae429d51d31e4e254754b4c726d7ead))
(b 110
k0
(b 190
(k 0x1f4256e131d2e4d88728cfa0fb0b45c42a0c9d1649530d16ad0f63aa16299461d47b28c4b3b8e641acc24c7d2047b2f9663391a8882e8f6fd24c8123516b5)
(k 0x11111d3b9ea3991d444d696906b321cc73ac45ceb4449eb507b2b56a4394e8b))))))
(b 123
(b 161
(b 188
(k 0x3d46142d1b43d1f32d3d4ad114250140c4ee0680a161ac951fc775188fc069adf)
(b 156
(k 0x3d55651b24ad15a5a8da2991e25cad5196721)
(k 0x1766fc251f4ad1b3cd3d505110518fe81be56e5d94e9b3242ecea3f83db7cbb1b49718d113256a3ccf92ed592025dd34c9113afa5685c44d62ec771fcdf3246729d372d)))
(b 155
(b 116
(k 0x2064f31d133cd0f09780a768782aa04c72dc636b9094e4c718c87a02753fcb43c6167a92d4de0284a061eab735e1f1d)
(k 0x20e2a96a16b71ecf901c63ab34a98e529367c899a548aa3a89a1f3755d2712d5bc2ca73e4eaf307f8e8ee419763990e518774d8fd404f33e58ead))
(b 167
(b 156
(k 0x11d8dc3d1120c4b89e298ce30a36618d63b94647c841d53a5292b131064ba364794a4a9465395661b2406ba1a4aaaafb0b4a642f9)
(k 0xd73918d4d26d35073c6cfa1af0964c74831254d82553a7d8e992639394d4528ea3592a3196e4dc74835ac3c35e124a98efd159544958ebccf9))
(b 179
(k 0x1769d2b4245133265a70896aed217ec9c7e9e6a3b1a2ecfd38547488fa1769d3b6ce7505dc04f36396ea505ab05e64d95a9292d4245689251923214a5c2f9)
(k 0x1c2fd08ead5091533a94a9dc3dee8aa3688843d6b352ed1f4ed1b8091b43de616ac92ec4566a44592757e888bf5f2d7)))))
(b 125
(b 116
(b 171
(k 0x42e1288906e106b84bdc43e6a94a46888b3925210f6b1174f98590f29b0942dbf2d)
(k 0x96c0425b0b809e28ba2283bb52b3e41c5167895250d4a2e8c623a8b2c50b10fa1a6f214acbb5b9f2f504098de24040e27f45a0f1d549ee033cee5b014250f5bb7c1ed62319ea7ca22e7))
(b 179
(b 156
(k 0x25ca90834b8faad294a706b5b94e769ce52b245b956b125a54a127a8459ac4964297569625594af9)
(b 196
(k 0x54a750f3ac759e6b71ec1acdf22cf92c56e3d87ca74df35c915484ed3a49244b15dbf4a507f5492e298972ec8345962ad)
(k 0xa0ab516aac94fd3cc2b5e61bf4d2ecc720c7b7e96315035c1cf35b9ea06b54b7c972c55a789ce6493b1d)))
(b 165
(k 0x1213f44761e96a4e99a0e8da4684b7cf9274bb)
(b 88
(k 0x282ad1fc6b1be7a9e6c71ec1770175992918ad6fa227389db7cd750dfb2d0d74464283a1253956e1)
(k 0x2dcf33e50948d0746cdf054b7cbb3e4d69687ac752d459c2ad12d22ca96f9c27abf40fd5b9adc24493a5897691)))))
(b 135
(k 0xf69143c96a86eb3f49d44449d926f9fa87a22538959ac3cd167ca0cdf475d6b711693845a4a70a6a83758fa8e8ea06b4a90a549462488e906f345c9c6d6fa22ad)
(b 129
(k 0x96a6aad6b91653992ed15a8e9d65b858c75e6484b347503244a732487ac4ab3e5c2f5)
(b 117
(b 149
(b 116
(k 0x10130a0c6b2a4184df279f23191d639fc9b0f54b8fe05f29c0507384f7289fa8b035aa69a319061eead404203376fa066ac751667)
(k 0x42ced37c4d5be2632d47d3585bcc496860d74d4752d47e168dbac7c834be41f321a1a3693a3ef585b846483aa8e6a7c87cb84910b18aa127cd4d7b37e16fd))
(k 0xb107f4dcfd43d6a8aa1248b7c9d0b54063a7c9628a8a3c5509485273e5357ea070b))
(k 0x26c07f0b809ee7ca0e88ad5172751f21c24cb59a82d6772d47d27424ad28dbe7ca22059d024f809265d8ee56cb44b28e16fd)))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 123
(b 89
(k 0x799dcdf3743b8525d8fa45be420d76899be3f4252943b144674585150cfaed)
(b 81
(k 0x3e5aadf1f420d7a4d92e610aa369027c976418c23e9741852e4397a1d8ee185365d8da67)
(k 0xd52742273776a164e9ce7a91a999fa551063b8e233845974fa43be444dc6117334fc7d7a9ce3888b9f428a464387e8b20dda0ba18a0c8d1fc7d08b3391a3592e6121df2a5)))
(b 117
(b 155
(k 0x10341c6425cdd7c9e676a5b0b4d4418feb510b7e9f2869de7693e23475204834256a9a99caf)
(b 99
(k 0x439da20bacfd13f7ea321a616f90588fd361d8d65792e368ee3c87f1dcbb154877592b03)
(b 120
(k 0x3f536671d4339dc9d25479067759e6819fa768e283)
(k 0x93c2c1a55799bf567090bf5d693c0d4b1462f96a4190e81826c826742c50cce4f8ba50e168cc0cc2f90349033b1e606438870dd19cfe9b27e16b1))))
(b 143
(b 169
(k 0x4d1d42d2149d4dca51fa86a0a8ba7c3560a76a6280a6e9da0e8aa1b271163a8eb29475338fab50a5769ba11692bb4dd1ddaa7ea2b191056e8d29fa2e3e82be1b677a882bd5ab0b)
(k 0x10b83c14eb23275a7e7e9ee73a1679a2c829ee9f9fabb2647d03ec15ea4592a4282e9f4614edd6798b39d4773bcf339d0b4cc9c21a8b3390a859fa404f7295764650d42cfa24e951f532ed))
(k 0x3fa8c9f21c5f2d4136a30ecfe439d4474fe27a5a758ba429dc105161d9de2168b96a1a178f50bd6a212eb435012d53667))))
(b 123
(b 116
(b 174
(b 74
(k 0xbb96a2c528ea6f8cb452ae6f9e2718df96c8435a9a42c4f96a32209aaed1be8ea7a9aa0a7c9fadd03f1751f434b75291a3a9ba9b)
(b 98
(k 0x998d9c6a5215170ba5b932428ecf9132939f36d0f95b9723890a4c8f7571be4d9e6429f28b82e9d4811ee6e7d)
(k 0xca8b1ec9b0ec853e4428f6408a1a951f434fd45d5c14475204dd9b9f447cd54b4761c6df264a2132a53e505236ae0eab9264fa7f)))
(b 167
(k 0xfb37274fd184990b9a28ba1d9321e67b2645d3e84b93c411ac3b26cce7509bc76121bf234848b1f46fa4276cde1a03299cc23acce0aa506a9d5371f459ccedd828af99c7d26cf34ee1af9)
(k 0xe708b2f8fe4b936f3484ef374266ef829ba848fa7384b8fe419170d375091edda1727f17c971ecdd1f5f2c7)))
(k 0x4cd6edf0c75c936f922c850ca1851d3d54a3e9f24284d8c2b72ec4fe468da2e82a1693c04f923a5d9f2f53abcc07782a5df207d318d5164d95626c5f06b80a0a7ca2a8f2ac831368e9ed769d))
(b 117
(b 116
(b 74
(k 0x20d47185073ccb113382a6adf12a4ca0a75a42209bb1d0611fcea409325d91a3987eb7cbb184dd41cf34184c8c283234b12ed3701)
(k 0x17cdd0d639933375033f45f3f9069506f9f2b940dde1de7f769c678b1c106df2e8fd1d465264691b46b2052e76835876df0929cdda992c47126cff01))
(b 101
(k 0xd6e341425dde54a164da3263be485ac40a24f2f45f0bc913598e54906bb)
(b 161
(b 76
(k 0x49d0b1461faf142d1d909f2419847890647aec76825b2776c051d10349e028ea6cce3b90699)
(k 0x8bbe5ded52eca942c28d76fd176ed162519762e9da9b13382876259f25889909458a8c5112c334d9527f))
(k 0xa308777a1a4d92285a328abe51d11578a3a5c92e6ea5a28d1d85b7c19cc24c9da588259e4a31ac9b3c5be15ef952d0b3b44797257939404a313599c763edf344eaf3))))
(b 119
(b 116
(b 97
(k 0x44dbe75235033e54b50d07133829d676819d4a46c15f2d5073468a22e9163d976fd1da2893e2947b10455338fa99)
(b 167
(k 0x33a34691fc910df3f8be4b9225d9d41d4fe4b8f6829760d67b4c9331053f3e43b132653b516a50769454a2430734a863cceb4c9ce7d)
(b 132
(k 0x23527329323e9ba81bbc20aef329baf910d9b8fa4dcea73a127e8daed)
(k 0x41cf32266a8ba83bac8dbf4e70d63d83b27516368e64891a28a3b55c6b3b4733f86b1ec8d1cc971d47f33850d4b1b44c6d235071a4e7174fb01))))
(b 81
(b 166
(k 0x7aa64f923e73c6c465f2fd41c3e5058d8f56f963330df80976ed)
(k 0x3e63293a74df39ced26449c76589f2258d65488f4d527255760d7190d21d8e6338ab27374ed4c901344f546d1300d19375073b4faeb))
(k 0x8d6a87d254a54c9fa6713279a3252922076653f4774549931ced4f8b27f07e9a4ed355229d)))
(b 116
(k 0x6ea2c932e97c631d49926c31e667a9fc49a3a4b49b809023a8409de9322ceb26dea67)
(k 0x767f51932c722c674b527051462590513384a327f44457405214b49d458a3404873e5de0b2930594999ca512c9f051a23277a8938fc8f28e3a7782bc9cf1809d536eb)))))),
(b 97
(b 116
(k 0x5e87515092ac0c20d93c2f43a652110139807f0da2a52f53fcbe099a7a80bd68b0d4252d4a50ec31453d956c9)
(b 81
(k 0xb4f51844713c732ac1b5be78919495ca4b880bcd191edeac305f728c2c9244248368a44f36cf61f8e516c6912c91458384bef54a4f12452eb31e64582f3792e619a68c9c2a3)
(b 71
(b 158
(k 0x4b50d0e147986378c6519924cccc872a421dc24c966969531f0d345937011413fd23869364395315)
(k 0xa547a641a5664c91e3790e64a0ca308322c5b4bd665694a43946910632a47159855e028dccd434ca2237d86f1))
(b 91
(k 0x25e1f3d8da52acc871bd190f661a0264946e5)
(k 0x3941b43f869324d9168c8e3014f40fce643a3212f0d2f45b41843ca48b455cac3244394dec905b1a61a9e9c2458ba4b8e2b31ca5682c9cb2b1a4f16195264a74a3)))))
(b 85
(b 179
(b 153
(k 0x13b8da4a90d8d195d428e37154445697a2776350d232d)
(k 0x4cbac8514707012e42755990e4ca5c28e865f95a3ad32319523aa0f1911b86a5a3d441c1c91478e27587b294754c90d1d4614fd371071f8ea37a6e43c6d4681))
(b 134
(k 0x4b537464519d4db0a99aa1a8c9ee8a9154b43547dbe7f9d272c1c8fa0e8ca6e6d9d2f5)
(b 174
(k 0x10a8743475264db1478da5a14756a670d264db92b7c48a668495a9a96a2d61a74bfc83a4a25a1a2ca26133255a88fcb50d5149972bac1bd6a5992247af636e3251abe5f9caf5)
(k 0x1caa51d48c9353a9e67493248872a1c3f1d4771be2aa336c748757aa5a69a2275892bcd2d1f9ca37c8f9c2f54f529424a934d2d4468a4d42f9e6753ad2d4b87ac35b6b3))))
(b 79
(b 181
(b 105
(k 0x2654311f7aa0d011feb53c496a523d91e8f946599198ab943d4e52a8a3266325a8519d4b5409b70b)
(k 0x394395fe464e54a4b53c4aac342cdb0bf2194612912419e206f92c056a850be72a227f851a6dbe85850e17474a4df14361bd4f1394aa75))
(b 205
(k 0x59bd417b11618ea85880c45ca1d50b7ad9c599ca7721a6185f96b4d3d448e5ae5809b72507b419ca5f880ba4f34651142c859ea72c34eaa3)
(b 217
(b 104
(k 0xd243a148fa327f9caa53c4db17447e728aa228da3246535799e275)
(b 129
(k 0x80af4c92025ebad2934448e02e53a4514834d61a749e672839a6f0d8cbd4f1)
(k 0x1fea51357aa2a4292d72a4a5f9e2b30dba39fe228ba4e90ac93ac3aa1a75872cb51946cf13d4b5b38bf1d4912d420d0ae5929b701)))
(b 49
(b 179
(k 0xa3a8cdf59d3736c92b0a51906a5)
(b 158
(k 0x4e5ea91c7d2b4cc4ce0259d2b8fbad1b54c232f561a368aa0337)
(k 0x8695cf30be439d52d08fbd5292b50161992b51463aace61a222a70151dfe2f71348d2b75afc1d72580a2a64a2268aa626ea34ad1f7fa52086a0ede8f8eac3325eb19)))
(b 229
(b 192
(k 0xad418ba5ab0c28e3e85a94bf0f528e8e7536c48e029ea2a51a1621741384f32d68e4c94328d01759b607)
(k 0x121405094d4e942c2448715075599922a843c44394b57aa370d45519619b64b2229e96664a160e57ab0c0742cc9868e536e2a770ad4284f10d4a6d8ba2b8eb42c2a9d71b21a2aa2a79874eaa3))
(k 0x28e8e75c44ff4a49ba8e699b675851a94ad36e172508fc368a858a1c3545534f7495359087bb0e12f5))))))
(b 91
(b 179
(k 0x11b61954478f6309023aa945d214910a3869c284a5a28cdb204f683)
(b 158
(k 0x12d28c751747b0e139accc9073599568508ac352d419d2c3)
(k 0x42d5c5290a99843c44ff61992830855981ed0ea31748530cc92acea21c3daccd34b4599463db0cc94191f351060a33d954591d5867a8ba4792319)))
(b 67
(b 129
(k 0x44529394ff1fe89c0475ba50b07e4c8a54181a9b50ead085689fe56c3c46cda2d49d4194a858ea74a1e6150946c8343caa0da34a3c8688f749ec6f0aa52a1e3aa0e32f5)
(b 179
(k 0x21e398de3a90643a94212f548cdb2454a3aa64c917416b6728b0a48a726da1e85)
(b 134
(k 0x7a932751d287a0e6da14ad)
(k 0x87a945290a748ea10b0f8a87a9d53741c612b45d99acceb36cabade2e9b675a1e16797a7e87a947ab6c5516f9195a99bad3225f254ec59e5e8c9b72325f132ae912850b01))))
(k 0x106b3147648ba3d8418d477519d41ca81324be5994674906851ea4288dbd4eb3c4eac3))))))⟩,
⟨(b 123
(b 113
(b 167
(k 0xb721d3718ceb13121d46b924aaa9fe8ca1e9bccc08273aaa32368ae799f60ef1928c7f21c5f15e3b1f08f9a4875193926d1d2b89ba7ea326d0f98c2c15656398459cdd60fe551cc21a790299)
(k 0x1d68738421dd67492a69abc4393674922116ff3ac9954d2a858f2b705ba6e167f86d26c6f254731fc8f1e5decf10b4d91e439d2d5))
(b 161
(k 0x5ca3636a7c8b28c519724293d21d25444daaf13b368f23f9424a936b712b36ab60aab34ca164ac9955d72f5)
(b 167
(k 0x5743ab49f2cc2cc554593e5195e4c8e67da54b7)
(k 0x74ae52f42c489fe6884fae4d59395427cda48b0c4bdf63695e11148a5eafa52b327da2518f2950ff27d66678489d2ff42d5e55c1752206359a452a2bbfd0b2656e85))))
(b 102
(b 119
(b 89
(k 0x412f9a25b2647f03356a44175226d)
(k 0x43c1ce9104f53f49923643a567e8ab9a532eb1eadb13283a4e22833bd4bd1fc9975922b701ebbe0e689fe799d223af328249bbca0ba64e7a883becff464e9455b66d))
(b 111
(b 77
(k 0x1272a90a6d986df095389321f50a229b661bfc839b6f501ec1d526196e429b6d70938b4ce7f8fa3843316d0e17c5b5492509c5b4c9b6eb)
(k 0x2dcd70db529241918675a166b9ea549325506743a445290679038bfd6e7d9de6da16419d61d6694c9ae85))
(k 0x2949912a5088e9e4eb41c428f2951297d9e6db6f8a12952f4dc953fd0736deab7)))
(b 95
(b 117
(k 0x55d5a8ea0e7d9d2850876f9eaa542c3eedeab845ab4631dc7f0a62689685a1e6223ed74bd071e66fa868cd5c82b123a7a9be418f21ded57f9f69502eab4b93ed0b21c8a1ae614a94b27)
(b 113
(b 55
(k 0x4c5732f25e0e9165784995245145eb6f13b839fe0ce9321d0b7a877354f5979342e5f67a9e68c92b355196b8bd2bd0a38987570df439663195295)
(k 0x7726ab4794bd5721ce90a921d72f508556a542f479779a6458ee579d20cebd12ccf21c4590e775686fa1cb31fc632a52a0e6ff42d2f051529521dd264d022ae4e63087a38d5c56a55eb31))
(b 129
(k 0x6b916ad4440a29528dbe10edf3bc8542d5abd284cf)
(k 0x6d28cbd2bc8524e2aa1601d7a8b251114d533caf03fcb3315e95e87528ba1c2bd41c28abca942897a15012f54f3d40eebd89916ff3ed2aad344a1))))
(b 179
(b 113
(b 99
(k 0x4bcd2ad2dcd536c5bdd60e8aa21b4b554f34a67ef5)
(b 198
(k 0x33c8728d0f0ce9796e929c2278ee459f688ab496aaa43b54db04d56833e54939ba3e10d79ab493554e19fa1ef5)
(k 0x2b4670b2b99026fb3cb90c6f52bca7a5e8fa7ed502cc34bd56a1e6d8494ce9cab56e579294e4a310d4d9264396ead7a8a0a3a9c90eef4040b3399bbd5aa57)))
(b 117
(k 0x1fd32b91845cb6c569b6853d4671e42f4d76f9eaa5)
(b 105
(k 0x2f4869b635d5e889463c9021e53121c53cb2979fe93a363d5e90aad0873c9be7bb5499)
(k 0x3ad7a7d36cf523419d1aa330c165d6338f205e96572eb36cfa268671b675b3c9949c8b354af2a8eb618bd28c8b2bd0aad))))
(b 88
(k 0x519a2af075bd4db309ae36a4e528f242adc6b89e399b669a229d86d3ccff6f8f27d8a51e46d7a8254e6339862e91a492dc0b64e6d90e6d1e5d60af39a1aeb3ece13bd0aad)
(b 186
(b 74
(k 0x8b34ac45d1b47b2348118dea7d90aa12f4a31d67a91eb9254c33fc50cbd2ddd669a527f9c27d89b36d0d15d6da621ce1a5ca368b7aab4d1)
(k 0x1aef3384af3a458942276b706d37abce12a55a479a2eb06bbacda248aa5c91e4a89b55c8f4ad5b0d4b92a42b73b75a567fa6562f5))
(k 0x35c1ded598a4a978dab13ad1b30ca52e41d69b56972b7095294a36f9d61470d13177a1a872e55a5baf4d1))))))),
(b 117
(b 79
(b 141
(b 179
(k 0x1392b4db2029caf6a9bad0f244429d64c92303)
(b 149
(k 0x15b4154cb54ac4050a93a06529f26dc8c24b2380946ff092c8e02849eeeb)
(k 0x93cb4c528c2158a36a4e5a93a48bbcf911f74919434b549ce980a063ed014350f77bfc2660299a06a995a5398a40ddeeb)))
(b 169
(k 0x8c9fc912750f36cad30c1ae3d4c93a3596a092750c46d274b52b5aaeb)
(k 0x13b1119cb5244294fe68a167f86b9fc5b28cdb30cd506ac9cfe5aa165507a6a9b5d653922991017e895ad49d3cc1fc6785ab5ae539aabb)))
(b 67
(b 99
(b 161
(k 0x1030b27d19102b53444450968892b450b4b6068c9fc1867f2a94e6b8da7ca4ead)
(k 0x36c7f6bc8c4d3f50f3e487a026bb0a9392285836c050b6d9232450b7cb34c31a285848be46d21c3d1dcc36b94ead))
(b 141
(k 0x80a44c53aca709140c2c74a16489f22fc9142e02852b42bceb40a0636d01489ee40c91434534645d2750b2055ad7)
(b 169
(k 0x464d51b42d4da8ca16d708895d5a6a96a912948537cbf)
(b 155
(k 0x40d0b0128cdb43ceb0c75290e51a1e0e7013750ac5)
(k 0x37616619ad2d19cb50973596a8c8ce48b5c15b0b6888f56d3321c5319d8a6d9de091a5ab5ae5fcbc42d3a7596a6a84ea44eb12748a2e4e9d6ad6b94ebb)))))
(b 73
(k 0xcd294d1274214824e8ea68b14d51e6a708542e0636d6a2494e68a642fcb56f93210142b7c992f4ff1fcc51b4a3669868109d37d464c986369f2ad)
(b 99
(k 0x103569e6d7334df0d92d5ae689b4a529c19caa28902538923693eeb)
(k 0x1a26f9a4bf27466946a742cf935cc30f914cda519be6190e5393a2eab41d6cd519761b6df1d5413acbb6b986810cd51a168b9b60eaa31376fab481b6dae0d656b5df291)))))
(b 129
(b 111
(b 141
(k 0xd72fca73d51927c0db2762a06fb13e125a19649920c9f8c9ee439deeb143969ee26a061945940e1b0b)
(b 99
(k 0x40cb6a70a78195e338ea5505575a0657b5c75a4e3a9f26d)
(b 92
(k 0x40dd70f49c4bb5c49ce92b8d62172727e5a6c9ee4d2bc689d68594e7a98a25a6f1fc8749cdb2170d3dd3a2165525a7bc5cc53750329442caa2ebac859d66c9ee86a761e55443dd668cb4f749dae59)
(k 0x3ac5d0713f92e3ca32d70eb2c9b43d49a204591e5196b86da7cda2e888b1433b5cd94a4444b29d2326d25e426f01d5d7392bcd187842dd668a768b9653a464daf9))))
(b 123
(k 0x10f429567ab34c5274268ea4e8579c50b0aef53bcf3668caa7)
(k 0x8cbd4164ce19a6721d13628e268a949d07b4190b0f53d96487669e24ea9c232f51c59a799e20e2369ae7506b15c872c93ecd4c9a21ea389a23c9026f3353aaf)))
(b 141
(b 111
(b 149
(k 0x86ad416af92ca5e758eb8c93e7ba0640d013dd0d246979d695a8259939b44356a0cf0d4654125cdb2c90e7b93ea51750b)
(k 0x3acf50b5465d67a9b45d4a4195d67b88785a8c9d29442cca9393a528ba14b0f3ad13434bf3e4819bf271ea4ec2ce2ef))
(k 0x21a5ec051f2a48f27435cea2e821ccaaf3d44d174914c9de23d3a55c874e5473bcab174e942afca30bf0d4b523c7d9d6479327a9660202cce4af80a14a38588597ef32d480a1a8797e5923ddea7))
(b 153
k0
(b 123
(k 0x134b51c4f30597fa74992b415f015a8531be2a9c4612442299d17568164ea4cad50a0f92cab53a2d4672748f045799c4af06162a1a8ca463a9ea7993a2e98e0a633a1a8b1c483569654ad7)
(k 0x244a5518eaf90b21173599d4101dc9ece28e2e9b8a2593a94ad708b938da798e259c254dc5150497c5cb26f8a335d1939cad20c7527ca72026ca4a77a1a8fad4a95293ac5))))))⟩⟩,
⟨⟨(b 166
(b 141
(b 119
(k 0x65278de3f9eaa322411daba8cea2c9ea5fb3c931191d4675482589e811ac370fd46bd0a63297e788b219d0b529264e833a321fa8c9d3aa2c0dea33aa825f9a207537a8cd322c5f3d616af)
(b 123
(k 0x7aadcaf)
(b 111
(k 0x8c93eeb30ca393e909128a93280b7c7593ef516e5e93e40837a8c8b2755e6793b3d4af28cbd27d130b)
(k 0xa13ed0b3051d2245198244942216812249f5b9eadf10b2849b27c23e324f936eb1b56e4e912d1))))
(b 155
(b 129
(k 0x47d6a52a7c9926ce73eca308952af41a2755192f4492a4c9ba75adc0e6953a94a4f8f25187928d1236abc5195e529264a8da4d92222adb15429244519227ba1aa68fe73cbd3ead)
(b 125
(k 0x2dceaa349ca12cc93264a923e9b9d673c2c679264a9bab50758f8992b5d63f86dccc4942c991d4a335d129f)
(k 0x929aceb1121ff25475354559686a66db45c16adb1ac952e54a73942d73c451cea65b0a52ae6a783aa8cad2e53b4962e3fd0d75a5e3adb644a6e8f9e2b7)))
(b 143
(b 190
(k 0x56c951d56eff22eaf8ea4a9864493b0708957972d713e99a869a9ba6ba26eb1d686a5aa1a3adb)
(k 0x6db74727593e858eab7224cb2fce711d3fc9d305b6938dd224af61abe5c8ad7597f1335c2ddd685a265f9ce6b8892dc44d0d75ab58621a969360fe3519d12ad3049d375b72f))
(b 149
(k 0x5abd495659832139c0a586cbdeaa59a6bf10d97a0e7897e3a9ba16b0d4d4bf3c642b9)
(k 0x52c7cb73053749d4b0af2b65e1d5172e50760996e713221a2b28327d2f4cbd4e72258653972eb0eb30e2615aaf37413e99449bac17a84fcec4fbfcaf2f5214d44756a8ca3e929ba90a6af565b6cf1)))))
(b 154
(b 161
(k 0xb7424db3d47ab9c2dcad7a9124c9bec305ac1d5f1d4ff5688fc9c83444f541c4760e8494eb55bb44d70ff8c91a1d60e7395a8ba228990939d827a9e22d5551e27550caf2a5aeb9)
(k 0xf73052730d134450139cdb2162b4c130dea5f9725ba12979ce80a227f9ab1935cf109147586779726d9ae7897e1fe32186779af0739c5cbc51196ad42b5fe7a9866582d57261bd4ef6b9cee1))
(b 142
(b 161
(b 119
(k 0x28d12f73bd19484849ee3f9ae779f68c982213553bc3fbdd1948546751163f932b5)
(k 0x4dbde7a716a932b744cdb35cc309e9fc612846b464b55b93ad13d4e729c33509a39868ca228386aa7dee132c1779ea3ed09355ce23a88a7f3d0acbdcb6cd59cdb464ef48616ad))
(k 0x1d4b72d5be3edcf2d36d1935c1aea5274ad30e1af53fcf73c41b55a5c96a2d97a519ee16956c2cbf0b9529324dad40eead85bdc295725f9ee85c75ea6a9e2cd))
(b 161
(b 119
(k 0x8cadc789195796e93b34bd42ce514d4d5073dce599a3a8fa1a779358c82de673d11946c8616d5)
(k 0x274b7304a92948929c09f60ab30b619de8999aad0a1a133d47d193bd6e2327ba173d41cef56a26d511f5b87f2b4db30cef504a74f899ab632d1))
(k 0x2b586f50a52b4af659a2db13530d6e5294e5c97e8ba12839cee13c4d507585a5e4a9826895a7a9ce61b4c17eb715eb927495294997f8a3afd1f2e51d465ea6a9e2cd))))),
(b 100
(b 117
(k 0xf55a8f4910465ea35349b419c6d094737aa94450912f94b1749c0b52f9a47115d163683bd6aad3f90eb1038ad4be438e61ae8b1f47121cce24b093bd013a4873f97eeb)
(b 102
(k 0x759ea4c9aead)
(k 0x4e62e0b13fad46720dea749e2689be4890ad530c2d4d54c9861af0d3540fc57339324186ba94354c4995abd55a43a2cbf03ae866717c873d55a5480ce5977ab419d0d56bd4fb5a9227897ecf)))
(b 181
(k 0x13e793f42bd629ca4adf344f12fcd51064f9be4c96225435daa4ca943f8f22fac56a789860da4a8d44530d7ef5)
(b 190
(b 167
(b 188
(k 0x554bf11149ad4f30a5179269f)
(k 0x13e611ac4fad420d6a5faa233c34f346434e76a98ce4f82fabc672fc1b49e33a7eb227d5988b84a99a69ba2eaf85ac34f346493b28b6ad55557e220cee1554931c29f466b325))
(k 0x8bce4d34a51d1255297e42a366785ad460e58836bde4edf4446a86ab5e228d93e9d99ef10bf495665190e0be36a0c8735cb52c4a3578ce10f2d67888cf51d11d5bb5d3eeb))
(b 199
(b 55
(k 0x9107aadd4a42b5cc3344296767a9ab1737cf10697a8409165b932f533caf4456a43822e3a95a32f578ac44ca0ea1901464f121d4327dea6f9fa088ad516519a4592648f21c7d5bbacbf)
(b 46
(b 167
(k 0x6107f5a8f64890e57ac48d27c4956e2ca5267a3a8893ea5038ad4f13994a4897e95)
(k 0x41caf30d25294b11de165118e94695a0ecf0df58b54495d656a565192252adc2c5de6aa3a0ef6aa4b556ba2268841addd695))
(k 0x244b11fd172768ebaca32822b4d39da0295a530710a589e2749a2d507f4f906489fa58c44475d65789a4f96e16eb527c832454a07f22e1ab53c499465620e6b520ca527c912fd2af5)))
(b 208
(b 64
(k 0x759aa7798c80a5284a3227bd4fb1de0feeb3bca35ba323bd0d4a51d465eb3901cd6eb57a9aa355e28ca5a7e9f675c44445e27a9c28cabc309723690a56831bd4955a88ea1cef3acfe9f)
(k 0x355220b139b556a5fbbce94643550748dde9f2bc5c9aef115e5f8da8ca0e0ae8321d6e7887f1b53eeb039ad56211e3f926b12c83f922b16f93e1e28cac49f3acbf254c38e849bc5191ac7f27e0ef5))
(b 188
(k 0x5ba1ca32d47f3cc4f0eb5a90e51ce421d2b110bf7a96e7887ac35114256a465e68b075ad61277a820ebb2c24fe2f9ee7d856b5de69f)
(k 0x9f7ac653d13efb05abd67a8c9e31113d545412fdd62327f2229ca52b52fc22d6a2b9c3513cdeb0d1234a5be7a9628b90a689f6f71ea4fa82809e60fe9120c88a7e72ef)))))))⟩,
⟨(b 129
(b 90
(b 154
k0
(b 196
(k 0x40cf6e51b51107b7da0686a12a89ca1fac4d70b185a1a76a267c9af2907d22dae539ca759f290885ccc4304d85a6ce55884dac48d184972acfb395bf01)
(k 0x46a6eb4a1301395413ed2931d0f07ac3e127c9ca90aa22128b2c5213acf937e032514e2a31f6f9126b87aac4ff35e1e082b137dd70d)))
(b 180
(k 0x1627920c8b1f47b07d22dea1eb4540cf34b5be87a542994a3e8c2539024daac891023e92a448e2318a89ccad1b47106d56a0495224a61be95224413da7c36875254412f8c60daad1c4891f4a697)
(b 81
(k 0x25adf29c4065a082b12f9ba238ae55a6c830f236a548905f1f8aa3e92126c951f4893760297)
(b 189
(k 0x226539630f0e54f91ac714a459124692f012069508b20d4a364f94683ecdd2af5)
(k 0x2ad0f2246fa54a709545936409622028b1e47d20489394de0fa4097c534f90f1bcb1254a7224c75521e52936409164492e25c9b22c7e31828b7d2b43)))))
(b 149
(b 79
(b 174
(k 0xae7d0fcf92c48b2b4a513c37d4a7c96245aa2909226ea1c96956a8a421845515cab3cd2120d4a6f1213e49137d1a0bf513e437e8e37c84dd3a8da97)
(b 178
(k 0x1f5a65f31c4f2b4ab045a6d2d2b6523d9ba87)
(k 0x4adfa899da879ff2102b5be8744e5a7f9ba12f513761ef713d769594f4531ec2fca50f96837b1d2b4a48743c7b9090f0977fab4c73aea30d097568f64f89e6e9a6f3)))
(b 64
(b 180
(k 0x94a2cad26c26c81514c30131d591bc448fa56a7cab25c25e0231df256a128d13e2047d2f9124bc3c37840bd53e458759052f51)
(k 0x10b384fd4f50f374e5365350fd1ee8a6382fa446f2348b0de9796c04969564d8d34f91a9a91709))
(b 84
(k 0x12d6f922ab2c49f2841bc5f128ea43a942f85f0bf011be5a3e4a527c871be426e8ab37c87848405226997de67d)
(k 0x83020d1b013fcf32086d449bd090a52f936849423291226c2b4be4da1241226028b374405423095a1bd126ebe4435ea8ba5a87896a5c5f484ad1be02799ba7d))))
(b 154
(k 0xeaf5309f258889cddbef73850b3ad11)
(b 159
(k 0x22e7d1fef93cc859fe3d9ea97a1e459f279a944b4537da1279826e032d42480c3d17384fd3fcf338912b1)
(k 0xe2871bea09fe589223c98ea5043e065a37886a1c6f3d4eb45ea21be42849e68d05f90a028482e7991225adf3d48fa1a3a9fa43a466695))))),
⟨(b 164
(b 116
(b 102
(k 0x297033d4fd47d07)
(k 0xeb3e43ae4696c4c6b8f72741c609fb1f0d52951f86a4a969fa8187a9ec9988a0e470869c55a80a3e3196e499225487ac35013dcdcbaa8a8faa27da1aa089999c993564a2ea7b2162273))
(b 123
(k 0x51d3641a4e3fc04872b44a9226095a6b9ea9727c7ba3e81a5a928314c3414b525889f6ab)
(k 0xf6a0c1d11434571ac86886b5ca32646d93952838a5c0d3e88ab4752440e30d41d223ad3e888a08e6d727a8fa0688bac4792e4893ec193adca7)))
(b 149
(b 180
(k 0x7b8c896c120c9b0754b9824aadc8b09e2b92e79a824aabc215564bab4a9020c9eb7808ea3890a3da7219c7b47d2d25d821c45f0a591a6a9699d5a15af95947b1d5eab5)
(b 108
k0
(b 168
(k 0x25aab13991a6a56a824da5b133f5032dc15330afa96afe469ac0417e6b9e9463da8311)
(k 0x4bd356e93a6a57c050926a16f374854d80a2681ad54308caac1326760ad4b7848609ed292b62209eaf19c9711eb725224c8b25c5713c7ba6a6eb580cb4f5))))
(b 129
(k 0x4bab4274bf4d982359163dbec7f28caf11956a7a969f688a027b8ea9abac3ad29596320d6ab7ba6a5383dc64c12b415f1f8c92e3fafe1af5)
(b 169
(k 0x5acec9d4949128c232a34ed4d7493e5a8a6c648327c404fe36ad48592bac56a52264244ad3044a338fa528e2b523e1af5)
(k 0xfb20d19035adc14e5f5a95a5da14997d94616f3d534264feb51365787f2656b0d06d428ea7896a9d98a48cb4a36f860a65ea164ad304bb2bd3509ba69d29695e5dc649294d25c7f1cd323dad5d701))))),
(b 164
(b 175
(k 0x214c527c9921ca330ca52a41c53e4c8ce9b946a19867b97ead05a9c5ae4f9be4897eb706aa1cb7264933c64e354994f9ea0414c9fc855a922b1)
(k 0x58a7c9111f79afcb509c95a5ac5daa0916a9ef173d57e8fa0e7ebe4f1101999ae7897e869f28382b602eb41d0d44c789d68bac5aa21a8720e86ab5be1469d314bf2adfb27))
(b 149
(b 167
(k 0x27e8dc0481c65333f51f0bf90bdcf30af5f8752b4a55a9630d052d7d3356a7e8d97f1d)
(b 168
(k 0x8499d1d93a8678b54fd080be5273f5b2bf)
(k 0x5795b013f4df464919fa43bc4a347413d33ab47952d2344cfd848b740cc53f40cf276a9fab520cf180a36eb050e4b3b81a665fa367e858c0cfd46d273ae3af3)))
(b 169
(k 0x2029121d474ec7f6cafcad15a419fa28cfd2b6324f96aeb17e25ceb294af485d2799525da025a9f62bcad2d61af5)
(b 129
(k 0x18ae32c4ad40c15b091d48327cf12ad8aeb2bc819e21e9064f93a3c840d5a5293f1950c7508cbae66f1589223dc46cf72b9e6a71fc9140d7ef5)
(b 174
(b 167
(k 0xb15a8eaaf9e257a64a33dcbf)
(k 0x17e81a148f0bf315c6fb28c1fb192fd1f4351e1e2b14c8f65a8af4fcb13c4e342b7c5b91e16f332b4ce629f61468199c831d52344c51bf44cb164e0876a932b17883a902c50da99174b725d6aeb))
(k 0xbb8cc74f7))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x40240100010000000000000000000000000000, 0x40000000000000000000000000000824825b04d2082000000000000000000000000000) ∧
ClosedState 279 (0x40440100100000080000000000000000000000, 0x40000000000000000000000000000000821b04da082000000000000000000000000000)) ∧
(ClosedState 279 (0x40040100200000000000000000000000000000, 0x40000000000000000000000000000220825b04d2092000000000000000000000000000) ∧
ClosedState 279 (0x40040100000000000000000000000000000000, 0x400000000000000000000000000000208a5b04d2292000000000000000000000000000))) ∧
((ClosedState 279 (0x800000040440100000000080000000000000000000000, 0x40000000000000000000000000000000821b06da182000000000000000000000000000) ∧
ClosedState 279 (0x40440100000010000000000000000000000000, 0x40000000000000000000000000000820821b04d2082082082000000000000000000000)) ∧
(ClosedState 279 (0x40000000040440100000000080000000000000000000000, 0x40000000000000000000000008000000821b04da182000000000000000000000000000) ∧
ClosedState 279 (0x80000040040110000000000000000000000000000000, 0x40000000000000000000000000020820823b06c2282000000000000000000000000000)))) ∧
(((ClosedState 279 (0x40440100800002000000000000000000000000, 0x40000000000000000000000000000000821b0cda082080080000000000000000000000) ∧
ClosedState 279 (0x80040040300010000000000000000000000000000, 0x40000000000000000000000000000030827b04d218a000000000000000000000000000)) ∧
(ClosedState 279 (0x40440100008002000000000000000000000000, 0x40000000000000000000000000000000821b0cda882080080000000000000000000000) ∧
ClosedState 279 (0x2040048100010000000000000000000000000000, 0x40000000000000000000000000000000825b04da082000000000000000000000000000))) ∧
((ClosedState 279 (0x20040040100200000000000000000000000000000, 0x40000000000000000000000000000020825b04d2092000000000000000000000000000) ∧
ClosedState 279 (0x2000000040040110000000080000000000000000000000, 0x40000000000000000000000000820820821b04c2082080000000000000000000000000)) ∧
(ClosedState 279 (0x40440108000002000000000000000000000000, 0x40000000000000000000000000000000821b0cd2082080080000000000000000000000) ∧
(ClosedState 279 (0x2000000040040110000080000000000000000000000000, 0x40000000000000000000000000820820821b04c2082000000000000000000000000000) ∧
ClosedState 279 (0x2040440900000002000000000000000000000000, 0x40000000000000000000000000000000821b04d2082080080000000000000000000000)))))) :=
⟨⟨⟨⟨(b 91
(b 167
(b 169
(b 186
(k 0x5941857e82aa68f17e86936a305ca3eb2a9cf45fa96a9a568d9a329)
(k 0x23e9a87a72bf05ccae862a8ea414b946d652647b4f53928d7f0d27c3857ec293ea8ab635c84e50a8c35224fb063fd8340c9153c5461a555fa3729))
(b 134
(k 0x13f03484ff44ce527b0f46d0d)
(b 119
(k 0x94a5e9ea32839d43bac45510d5fa32a8895a7c7d999caeb)
(k 0x2a8c2689d6bf244e527ca521e5fa363a9214f50d43cb729ca141c9140ca58f886a446b2dc9f4d425caa1eafc0aa834aa1e8da1a72a9e66b3))))
(b 143
(b 123
(k 0x4541ac55619fa434b375c6cd5094d5d0a9392a618c328c958d9d70343c968489ec8f28daa7fa827585540d1582a7612f05504ff4a48f1fe82a8e36f9)
(k 0x7ca3d15264d54bc9ea12869417ca1e7e899accc947d273e60a81a0c518eb154ff0aaf9214db5c9423e94a08cbae3f1b43c4dc0d869f10a7f94e91))
(b 161
(b 175
(k 0x13e59a0264ab484a32b92c49da025997247aa2a196251986bf)
(b 187
(k 0x3944acc26a94253c7cad2128fb0c2872b5fbe4c905fa3cc92d89f3e53d23cc98286b4b411b7999a3f05435197292b47d1949d393953556c395193d9c3330758c9ee86cf546b9)
(k 0x4050752d2f49ca71f22665bc9d729794efd2b43951f82896a33330995889272c9e0215a99c151354c4928df2d5)))
(b 173
(k 0x262f925e25648ae64e87992fd0757e92a7c93a5b9864c95a1a50730c7d069979024b9d435b957252c6c489466485461ad94bd1b5c94a619622e4851f291414a32c4c34a57f03)
(b 197
(k 0x21aa372c3c2ce665c946949628f90a64922fd05cab52293a0a6196303)
(b 203
(k 0x5582c6df281ae425b1b2a92e959b6166a72fc2464eaba569fae5fa107368ae36e324c97e8d9622c46d93ae606d9)
(k 0x4650749d1343d032ae9c9273e41f64ea9c0cb144db26da0e41cf94052d4550d36d137287c8ab92ef9a994e64c6cdb44e0ab9)))))))
(b 181
(b 107
(b 167
(k 0x26a833941294d4fa754b85920cf1254e52aacc27a55789cac91e2978ea22c829c2f126c3bc650d394e21847546542c3)
(k 0x789c4b1395170ea729e31b2b4db48d4341d2f07178a36a1a5ed10e26892a50841d0c952843eafc15566f14be0a405172cd234bdcad5))
(b 123
(k 0x20b2334d3b3fd5308d4a49528df259a060253ebe6364cb441f65251843499689667d45df208d8f4fa818cad161bd4b1)
(b 143
(k 0x11613b2aa7b19485297a93e992152f46c5182aa2a3ea0d32b7041c5d325990a649469388528d3ead)
(k 0x286553fc9f0a9c66661865298a369da6a97b0c27b1940d86252c378a6ab122e030ac586992ccfd3e5ea83a46a107ccecc927dea42a568dab42b60252882ab62e7c9a6a38b37aa5ed5))))
(b 169
(b 100
(b 123
(k 0xaaa5b232850d44d0342b640fb1b30a06ff07191a368992b215424a95a81bac45d0a3d8b648842c5daa5181a5468d8db4425de62368ba075594848a3c99868f612b4c984c32aca325e32f5)
(k 0x4665272a64fd048a162e4eb5494b4427d325193a6a9a207e5926522ad))
(b 190
(b 123
(k 0x4b473214913d4e128c10a488bcf670d6c8ba0a565ea489cb19099399466892a27ad942896b65226b0359f4777aa0a4890a7f9a26ca5a97)
(b 119
(k 0xd341c0d72b4893272bd4d120efd068ca4d64b886a5e0a7a9d64fa8225b1741632d5129504ca358b6cb54d72905565414f6331b)
(k 0xd69946cb73f4910c2489ead50d24cb447a83adc2f535506384a94fa4e264f5489caad)))
(b 82
(b 123
(k 0x1f4d11d69c8a0bace5414551f6366cae41f60a9c9b272a14a09b2729fe910fa4c94248aba82a7a9c89e8f63728c918c9caf5)
(b 119
(k 0xf34146c886d04f3416862767a93303356a29122a82bc48da2a2a8969ca7c4ce5a9ca62e50f5b69220d27b5f4415aa7acf66686a5a0f539964913941ed229f06ac5cfa48b4eaf19)
(k 0x264f52dc652147d244185eaa1045ce7194c8e25990a5184b2a53e648364b2993248548ab4e5)))
(b 73
(b 199
(b 167
(k 0x2fc4a5c279c354d4f50527d1b394264bf3092223c2b6892e5ca360e6991a4a5285d719)
(k 0x42badab171851b2445192a869225093252986d13f4ff0bf6c9ca759fe82a2e959294144b93f176a8a0b951909f18a348b25e36b9))
(b 123
(k 0x40646d90b96aa46eb094c0e368f89ea8d2d8ba46d127a79a0a22ca324632f5)
(k 0x232f51ea2c8da429a228c854f8545ab174ad193fd23489caad3f428cd22c93246cd5265190f5708f6694f846b550352ca326522b9)))
(k 0xe65bbd42153e3790e468b272ab4558869f494a5461689ca82a826c86cb451742946bf0a3bd4955f8b2910734c848cecd52650a17e9126469a32308aa818e65fa3cfab9)))))
(b 175
(b 100
(k 0x344c9078bd58630a64853550128c5693258a4422ad151986948b16c88c9cd2928deabf)
(b 199
(b 123
(k 0x12345d0ad53fcb9154912c5432524a9fe4c93d8ba7658b646191f4650d32a525092af5)
(b 95
(k 0xd92dc95215074ecfd294a12c48396211ad93d507329b6b9)
(k 0xd261b44194c33c5a227c45947194a50d7a87a99443135629908c91658b0dea6a8925190aa10f58c90a0b69928d3e93ab4414ee8ba760996c9f5e25884c9345911958a0aafa2e949953eb9)))
(b 82
(b 184
(k 0xbf30ca12468ba0ab934c10d3e5fac443682828f6359a691)
(k 0x1eb195c44bc152f0eb8da5f410e2588218e291214a15c8fa2e4b11f4f52857f1f2767fa2e1331947c8327deac307d4c96e5895a50869264b12b522c9))
(b 217
(k 0x7145c9148cff3acf52c427cc25890d489a278a641ea5995a321292ccac1ed46991c53e7eae40da8d6190a4c922459620f69f23c9122d7210ad52e4f53ad46bf)
(k 0x688b31909961bc4b90c37a9434e4f54bd726a82dc54a356a7c4055a45d72911159ca868d9726196230dd618729264a347deabf)))))
(b 103
(b 199
(b 167
(k 0x122b71d425cc21d5228b87753acca5075538d6c92c43acae1ad07328911c21da5ca73a962b913679a1a435c20a3209ec8322e0a242f12fcd62aca31cc8b26e32c3)
(b 161
(k 0x1052dc4ae0e234592324b9d6364fae4ad4041d57214e7b26c6b349e2fd096b96029093e78a128c88c8fc534ca6b1345725c3592e7527d72d5)
(k 0x51e2a68842ae4b13460a8ca1251b551b202569621054696242a2ed51f5726492291c1c28e752554e025359046509183a15720ea9934ca33250541d62fd)))
(b 100
(k 0xd57594e7aa8c5fb0c85324d1)
(b 190
(k 0x75b543f57253a270711f9594e64bd4839fa20eb96a9c32705cd1cc945dea8388f9ecc94f5d61d6b9404c3344ca1471f4f4ef1b)
(k 0x22ed548d1b1099ea1a8ca9664bd4c3454d13c4455fa83ad242505435ea1aa83c54eb9398622ab927aeb41c4f5ea8ba82c31eaa3a0a8b992729e28ada63677))))
(b 97
(b 199
(b 167
(k 0x2dcbf244105acb8506318e2548d645acc7b2c40f6a769a0a568d686b240d686a64c25697e08330b84711d45b1ec9b53916c3)
(k 0x4169a96c040bcc272acc3fd4e48962bf324c32b4839e22a878a65621170528c829ca589e23ac05d6d51053ad4e3095a5fa366d8b32dcad30d1b27c8dafdfed1))
(k 0x9b75b54fd0a38a9864db446897e4c9d64e8c23d4990bf8fa9d013249d2b4d509fa3992d1908c3017a9cd137a8c7b325371b))
(b 119
(b 82
(k 0xeb49c90a3296a828abc48b9fea0a0abf0eb82a1a4b547909eee5)
(k 0x788f51911e752fc3aeb63a875a64a3788d65fa322f0eb32529505e21aca323dca4097e8cc849703acc3353d4ea11aeb28cf57297e65))
(k 0xa70752b58672992788c35fbd4d5082c7d46648b24f97ed1)))))))),
(b 125
(b 157
(b 154
(k 0x8d9fe5a85a224bc0428616fd3e4ff3d43acfe3aa16145ea319aa3d9b71d)
(k 0x7e82dcfe9db7cfd3660215a3b3e6167fa46850ad3a850c75fa7ca0e6a852b7cd53f420d6e96916299fa25926ad808809daa542cf544cfd13576b561ad7))
(b 169
(b 143
(b 99
(k 0x23a7c7318c831ac5b15789a3ea1a326706b829de8683ec15198f9e769067164ff418fa21b393cca62da929fd1f534971dc0487a4a79a0a93)
(k 0x277054950d05d4f926fd44c1e6b94f8ba5592e49b6c3d8ce418a619c7b14c7abd8fa35a3436d3e2e916ab8d636d0d22cce3e926ad1c43d5b66e8e22830d0b4db1acf6a5))
(b 155
(b 99
(k 0x24ab92b407b2cd768635c2446e56712844ae128da7290a1e8cbd457e7238aa6a1a46b788e21b33415e63e8671f45311c6b5c9051ac7d7a8416bef52dd431f)
(k 0xa13da1a7ec1cb910d4153edb13e50a34574a15c9f6b716e6b8675c9de6eab4710f58685a569425ba12429ba3886b3d5050f6a13ce3ea5))
(b 153
(k 0x3ec416766eab5131f4f30a2c05322326f404f32b60a6e9b2f51054b83d8df69405324e5054a55d365194953eb9)
(k 0x9f79ae495ab4a144ca541c2e4a586a0a898c62273b234a54cbd4829426c8b684a1a9da26fd))))
(b 163
(b 99
(b 153
(k 0xfb1576fa3f0d46d253751109199cb225b234bceb798fb0103596a4a358fb0b080bcd19868faf5)
(b 161
(k 0x12d5353b35449602859fc6d3d4ef07d958b7859aa8da1e779ea24b09899fad7)
(k 0x3cdea1d88e36c7cd523eb39aa0831f2dd13354591f4a16b9fe852022027f20c6b8f8473f52343d4b25a8fbcdae9506f8091f79942358b23cd0944c89c3d01165aea5)))
(b 149
(k 0xfd36d133ccab25c931f475a26aba1a5b837c050d44db6ad2844063e6aa366d9ea15733b7c7b14e1a8788691e26a5)
(k 0xdf1be42bbceb36c7142c6fa3e52a6a879d66d9dedd0db4a51f3fceb44d3d3bd3e359225d8fa4e9424a8f6b9)))
(b 181
(b 149
(k 0xd53f4dd4041466e68a3e7ea264c962ef14b1ed3e408ce498299d4eb569620b2ad4351f3554a0d6eb2c4a51647d4cbd419c4ac7d016f9a2839faf3)
(k 0x1335777bd4dd41c4ca16809fa7da0ad5214f320a5887f1571bde62ca649317d2d1f4971ee029e9ea295353ac7ac150941d0125cfd4b5ba12e4092a711ec2563af52155f4e52d2c5dedf))
(b 187
(b 149
(k 0xa51d51f285be899a24c9faef36c47c7544e6e0fb0d11b056d9faf513755dbe2a30d4b5056d9727ea0ef30f32857211b054c9b6859faeb)
(k 0x1df073d471105839bad52641ea755c852bfe029e84dceb05779badf212829de6a92b35532898ff4253d11a9e9bb05544ef3ed727e9eaeb09696d0b05982841c155151602f54c9fadb))
(b 153
k0
(b 199
(k 0x7ab74ef0995c8dd2c48507999d326e9de958fb7d0b1ba4850d41c537aa26779628582563edf42d073f5e6d70fd339624a83fadc9514c711ecef157959fa89a3e23eff3cd431e7132c52a996f9aaeb)
(k 0x80a3e5c90a839dedf2167aa6e6f9025b8eb7ea26d7))))))))
(b 131
(b 157
(k 0x126d51bc37d1a3a8fa48a0621a80b7d6ed70a16f9aa40846a6cb15bb7420242a4ca9588fae7)
(b 149
(b 97
(k 0x26696839ab0f374ff0994ce56f3152829e66f8c64696e758a7a3e674ac958ce80bccab44c47656eb4cc0c184755296eed)
(b 181
(k 0x12b214e711f8190224ced434ef89877d5d074c52f73a94d5)
(b 174
(k 0x284a56fa271b3cc5b85319cb71645f1ac4f52bb4990995b91a3e9ce47cef3ace741d4b03)
(k 0x3ac990dd3bcff8d9e610b1f39d071323596eeb81c74ed13281a66899ba21adf44c1f5d68fc0d3f375de11f86a26a52850b769cec7))))
(b 161
(b 99
(b 181
(k 0x6d39d3c12aef2dd0ba79ce459eb030673993645bcc350fe85a3e6e94a26681cadde89ce4d5047e726ed553d3f956339166a9ac7aa86899ce7d)
(k 0x95a343d51a04dc04ce3fbcc6b2ad2b331f42347d63a567a9431b14f44cff4aacea190a528fa738a7b1cf51eaa112457dde80a54e74689e9df2b11a27882358b62ed3d6f03))
(k 0x21ea54cca140c255be44c7d43d4a08aa54296e136b747cdf38bbc2552b46887c7c851445d2848d52a0640c8326c971c56edd023a7b45c3d013d54a11a672a5623ab9c5b9425492e348fab9))
(k 0xf50ba8fb74f343d010f56aa3e80a6406b4cc761ee704cb75072360620277a64850513f9362f88a4091a3eb9e1eb13b41034c9ba40c3cff1dab96f9aab7))))
(b 119
(b 153
(b 175
(k 0x2bc57a0aff1054f9331f0992da3e3d922398be4597653839a649f7fa543aeae7a90d405be4b4675d90d829f61291ec35014f4f50af2ac15f28d21ac5a0a20a2fa7c972a473a58929bd05579bab7)
(b 169
(k 0xf4495f68ca72470ec52e1a918b75760a88a320bf5d4e9641f67ad14a6929fe8091f344f548d2b8293af327a80a4a0be7b2b49919c7f829ac3ecf68ca4a0d2534952e458e627841602694acdeaf)
(k 0x7f4c954bb244d73fcdd0959784cc05134450d3d67e5793a12b11435139586f44d224b4fb25a5b9f67aa770d41d0b6fbb505)))
(b 149
(b 169
(k 0x17ceaa927c950455495e4f92a8d0737e86523495959ea9912b3f8de338beb705f7e8fa54886bb4fd41cea5b91aad)
(b 97
(k 0x3f5ba7994cdf0ea11c6b1cd325b95eed15a4f91a5b8c22349f2bc4f11c414c91703)
(k 0x1be0cadf0917e9d5132de36568810973e8de3393e7576cdc6f9de82a562272d37606909e6999eb0726411b1b828fd3b52b257034c916899132651f3d4a1234e71134c9529ba5683c6cfaeb)))
(k 0x73b1c8d2542660a3f8ea3e89f19c9740c2a63699a3e7c9fd1aeb)))
(b 117
(b 149
(b 155
(b 74
(k 0x96a965912d769f26b11b8089b9992d569027cbcc4352a8e98e6e8ad80b8c839f23584da5c7320e02a124a296f38ea329ea1a7798e4a85565f1d4353d4b60303)
(b 64
(k 0x3cd3301464767809b695a8290a3284a16ed475073fd053f42461af912d8098e404fd8e956e31234bc7a80a7a829de0abc7c7af38e9c629f6741d0136e5b03)
(k 0x20afd4f50d3fcf30a18f88a8dbbce3052abd3214a833752d124285061da062d8d6993f842c753d495054b4492652f01)))
(b 163
(k 0x14a8597c04db31c4ad2256a32f910d91a3285886b6d0120c732546331c6ba88db4050d10aa54acf99d842c0c7313c4131cf91aca536d0b06f4195e35a162d8c64bc064a99)
(k 0x79a0af91236d95b4ad0b4edd68393b215f26e922719de0ce388b69b11c3710c4b17c8513c912a56303086a353b7c94230a5a90a3a48a0afd46c10142c0dde7590171880a5705435f2d5)))
(k 0x4bd2143e02eb3fc7140ce30b18eb74829d6ef075a66020a633b7e1a88a52859ba1bea1255032b47143d2b8281c55a829ad1f0ebb8a5339285def9))
(b 143
(b 149
(b 74
(k 0x1e69552c2c8eaa5be4ed2843e69686a0e898de50a943e5b6758ea739da7d)
(k 0x2a8fb0f075529163ebe40d6952a8d21f27f24c6b3ea6441d2a0aa99878de89882a5475434257c8e741c45a26f93b4fa53))
(k 0x39e1e3e9f221e672ac69077a02088ce3ed3e1e7ca3532eb0759f5ce7a87d7ca16404954a4dd39d0b3d4694cd32db))
(b 74
(k 0x3d4dd24a50a0286be52d06ba65de739ba7d8b67f8ef31c8d4063e0998cc74fb48531435eb03031a3f2d809fe85a1ae3)
(k 0x52c0cc72548d2a447e063f8de57880bec7f42d0d375c67fa140edde299fe6e846c15f21eb0510d7ac0d394752d2b4de99)))))))⟩,
⟨(b 149
(b 116
(b 74
(b 92
(k 0x1ee6aa2e9aab51b10779b0446e0a9da6b01384819be83c7490a7aa681a4c294ccd3747d1b49c8d8289bc2c95095a7c0d0714b3292b2715132c6e3af5)
(k 0x11b23496a6d013e4309021857541912468a63593c7f004254fe155013d506448ea63))
(b 92
(b 63
(k 0x1ab0b0652f89a588e24abd441dc282c0c4ddee8bbb484a0e80a0b1b)
(k 0x41bd4fd3b51712b030a57a9fa83c6c1a52e2b88e4d8d6f910b96a0a8e992238d61da5342c9940d1d46cfe1be85be4f32e481bf51b3b4bf57))
(b 100
k0
(b 88
(k 0xc6809832d384ad414f52344e676a09c29aa029e9ea18e0a7793c2a91a7c87cb24df3bcf51a83e4af19404ef40cc2c7)
(k 0x3248d912358c64098e971c48d11c570be8fa5aaba128c91b5d4953e4c60d4b112a991c4c90663194c8084a8cbe6722166b1c42f1038e9fa7ca025317d8e7f)))))
(b 156
(b 169
(k 0x25265d0d27464bf1534a52e64a2e9c89528c7721e831b082c9cce9497e8d8a1a6e8d9441169734982678cbd47e820d5a9740c6b92a3604b56a5d1942529638b3c842540d374a42b6428c99deb0b)
(b 187
(k 0x11d4f4c3424ef41cfd0f545a167e8abbf5073d50b40cc3212ee9ba2e83a4e8ea170513782a4e7ea2e83a06c9)
(b 175
(k 0x611e45922527264135eaf11eaabaa284c2cfd1274c9128595a27a9742d1649d073f59283)
(k 0x44506f53f5572547ea168c92a0a57ad8c95829840a22fcdc71544c37a8837ea5aab92ac945c1868319dea7e848d8d37194f12951755e164aa2c8588597d0530dea4aa5a77a2284a2e7899727))))
(b 166
(b 92
(k 0x254fe7ca440fd2e9a93641d394965a833c446e5aa6a6a4164a7b91b2246b4b4ad2563a67)
(b 100
(k 0x2730b07f9cc74ef454504ce5d9f2244df2fc834b8ff25)
(k 0x12111b4b9464ab7c25cc62380da8d1e599761194bbe5052ecee41cf940d171eb2541bbc4764247893bd50b4b60a12b1d4b417c6c836f819dea974b4ef45d0b4e5f25d9ac1dc538288ec2dbe5da72a9)))
(b 171
(b 184
(k 0x1de0a589beef11ba69769ca424a9be6b0ad38a1296a364c9be9b04b19c5352c4e5d9bea90a33f9764b8956fa364c90719519266752c592c7)
(b 74
(k 0x2168b2a5033dc9b4254546c0f5bacce328ba52ef4d4ba9123b95aa6a172d)
(k 0x96a0c9545d032fd0b11796a865fbe482820d2ead3c4bf2465a7b9de1194bbbd3515a1298e85cb4ff5710b82841ccd1b1338c9e2f92edde9a83ba6d1118ca942cbb31e5b41)))
(b 176
(k 0x12745ab616f74454337d1f41d1b0758d8d68492a81a4e40d272251b33986f50f51452e48a8233897224a922c9d46e321536aab4f5939254dd334a541232a94b616f9)
(b 111
(k 0xf945d0712e7b96233a0e4595280c2cdf20e92906858eaa3a6e22d259392a77841a5c9b0e24aaec41a6a96a2dda494bb07785a6ca922c278fe0bb4b4ba0c778f54a51742e4a5499df319)
(k 0x25c6142c7692e7aaecb123685a82a99eaf9474c9)))))))
(b 155
(b 116
(b 181
(k 0x4148312ef541cd52a49b45d392767aa0a8b31c26f1b4152d3187ac7505459de8391d4b672639fcb1)
(b 169
(k 0x17519e32ef40509485454f48b31c5c516648be42d1945cc73f92f2d11913eea04a6913c632a45fa68f54851942d1705)
(k 0x12af546c1634d31e024750b8d9eaf14250540c255ee8184dcd654d34ad26c6310b33a2e364b672419fa7a98f170ef9b9828289d9daa699c52d82b94e4c71765b07)))
(b 111
(b 179
(k 0x96cdd0520c1932d8dc1c4b52587896bdcef8da06b1a13172c4116d582a6241a724d88322d4d26e4a24a679698ef9)
(k 0xa3a2c9da2e81a36a385d41ca926c8b3551b4e4c73d49987841a8cf5504c9116829de4d9529699df319))
(b 166
(k 0x455e28ea6a8c906c12364ac5c8923a4a9169c98e11d65c2c754d63603fce632ef4953541c3c4957e3bd1b31e1617e9742cea7a912f9)
(k 0x95a16f947d0f29a58a0e82922afa6e9a8969eaf127263a2a2f91555d0731e5a84c3d0309ccb509416164b5398c9e263be4fefd))))
(b 143
(b 181
(b 116
(b 92
(k 0x2071d4440bf2d6aa2279a3b1741c6a9e7050ca3e86a8392af5)
(k 0x4142c30518cbe968d6971c4c92653905f4e49e319fc177053bd394849e19ce13bc9931a0c9b0be358fa3bcf545c50deb0541936264ff11))
(b 81
(k 0x216f518420dc22a8a62585f54946c926c29ea68b93685832bb1da6a94e7d)
(b 88
(k 0x85bf53d3d4f341425b17569ea618c3829e68b05d5da86858feef09945c4a24b1741c5533842c9e973e94e23e2ebd53741d0332d86e1)
(k 0xc94148b1fc7d3843255b1707f414aa608da0aaad4662e4aa0e619642650b185ea83a0a548232e145bd507494fe4d8a325a85a2e4a9dc2edda3fa5a4ac94495ea8288d89a55424354b61636a2d5a67))))
(b 177
(b 176
(k 0x95a0d194eca71d52d1c296c2c2d6c24edde3a9c27a896cedfb2709d3f64e709633f6327b89d384ef85841d848b2b4c14756b1b)
(b 134
(k 0x25afd22d1111956906ef494f73d51d096a3a8b7b9da8ca8a2995277906b50ef8c9ee8888f8e9061db514cd3742d273f5eae1)
(k 0x25b0b2d4f73f5114a4f547485a2e1526722d117aa3694a3ae11de8c9463aa0235a827b9fa7a89d3f5093bc833d56abb)))
(b 185
(b 116
(k 0x8b9bbdcf31373dd1679a6a1164b265c2f5414416369692afd)
(k 0x2648b4b48326c7510374a167b8ea13785b253d26422cce419334b192757a835b254b22dfa82b8420dea7984c94645c9dfa8280ca36a30d696a5c8307d20cce849d226a2e16ad))
(k 0x1fc757a93ac30e1858b542c993847d2b446e0a459324db0dea6a882c6dfa81c9d47))))
(b 147
(b 116
(b 169
(k 0x12d45d194441eb7531a22ef4050f1221a5172b49112817cfe45d345320e5629a45cccb145ccf05)
(k 0x11142d2d4051b20ab08a8c75168893641a7224f0b3f65b1722e08b4ebdcf11fe16888458946d45c7f1e4a720deb0f))
(b 176
(k 0x9bba51d8da0693c2c93bf40ab2d3a48b2a4a540e160ab0b49ca57a94f0f0677a97248a2e4e84bab47f28d4d13d41a2e325497e4cca922c6b256ba91696a7445dde4e916a68c258ab616f9)
(b 181
(k 0x8b8e93a7c9923ebd52d51d411e4a71f21eb1d2a4f94b55a4494e45d2d2a445e8245e5a54be53b0b)
(k 0x11707f25c83779160a33fc2c61445174dbe51d0672ec7d7a83fa6d251632d2a6163bc23a6742dea12ebb26df3195062ead077ac426ccb24682ab9e30b19df215af92c44b55ac922e2e539eafd))))
(b 165
k0
(b 116
k0
(b 135
(b 169
(k 0xfd041ab5de93a5288b0470a963aa1e7e87949c8356c5cbf0a6bcd053bd194452543cfe1fd1b708458948345c67043a5cd63f9c241835a8d1696b049b04b518ce43ac55b0b)
(k 0x20e2b4e18bb2424a9d484e94b51615b2d385930b))
(k 0x4e9de832b47f1d4b909ea0c9b276323e44852e459824e94e83709e6f5)))))))),
(b 132
(b 149
(b 116
(b 70
(k 0x1f27ed64f53243c66a7e92709085a9b2d51559769ea589f29ec0483a267ea36ef22681a0e0fb1b2fde285843d163ea947549d072c5eb1d)
(b 86
(b 88
(k 0xed3e4f51ea7c9fabf13256a8a9ec047c98a87a268dbbd07)
(k 0x145474e14f5354b44992a6297e8da16588f93f50b96c648d8fa96a164a9ad0110b809f29492a2fcf91f4ad314b1255317782651a3ac6d2d2563a53))
(k 0x3d4fd236968ba80a1690885a368386f2d11343d7eef485068ea5c93)))
(b 111
(b 123
(k 0x9705dc06862870b444eaed4242950684986f502fa5d0a2abf4418fe0c1289652e428faf9)
(k 0xf93f4ee39b047f24c950f915d4606b7c9fa8ab052e3f93649c2ca9143809ea7e9f27501f90aed256863aa1270a0e08ca2d86977a9be10b4b8fb437c8608d4853e5fa83))
(b 123
(k 0x12370be51331509404ed3f4df11b7ca1e77897444ef236f111546ceaaba1efd629eabb)
(b 119
(k 0xed3847a9f24c9be62a0676c647c90309724d4190a7a89c6dc2768a1c6d3d2ed174252744d8a549bef109346c5d2c46978a0e126f918535504b137c953a932fd)
(k 0x12d85a6aa5226ef2349908dcb5353aa164ebf42c90aab8fa4464eb1a968187d0a0d8e6e7514636f13043f5c23aac4a9)))))
(b 129
(k 0x1630346cef172649deed3cce741cf90e15ca327c94a43d62799820f938b047539c9d24d5af5)
(b 125
(b 155
(k 0x93a0c7f3c4952fd3543c7e8204e2f13e5525891241bcc1f2975fa367ea0e2af0b3d50146d073f506ad11d2c4f33bc25e3af52fa323f455e1680a6a87a0ea0cb4f54f42fa028d9ce7a8f583c74feb5)
(k 0x2fc5a9e67085ac5cb1878b57cbd420e8dad65a9b93a7e9c2649622d47aa2ebb2a47f16ab129e1f0b))
(b 159
k0
(b 177
k0
(b 131
(b 165
(b 113
(k 0x7ac25270289dd464da227108ebd61e93a9a1023dc3c7f21c9b8897ce9)
(k 0x75037d1f1b309160a30f50c755aa948d1174b6ae938ea26f0b8d84bc2cef37c8544443d1e3a90b431572f9ea8dc7d4a3baeca7))
(k 0x23e4c9fab5))
(k 0x3fbcc3f50f294f55abc475)))))))
(b 167
(b 129
(b 92
(k 0x11e49c64385264c8fe4ea32f118a4989a2ba0a4e9c2b120c2b92603f4da9b193dce9414e14d4ce07ee14653541506ad)
(b 82
(k 0x2c4feb321c9718a4b9e65c9622b52664bbc2c5e68c9ec4c98a799265688ebc4f9599926b1323e9921cceb5894e9b04f1cc7f3e5664c9925390f1c4f958982e1)
(b 107
(k 0x833bcc92c420a8f3c4c23a992589267b1629b)
(k 0x35a649d1062fc9720cfab33249b0834b8fa4d887954eaad04b55926b1077c156655813d07274755a5f98a132d743cc52fcab03ac649968ab4f13583eaccab3e4c9304b9264c52fdc295))))
(b 125
(b 116
(b 92
(b 74
(k 0x484a648506e153414a239330f426ea93a360c6292a4a71d3e46b)
(k 0x389f2532ec812947b2540947e31a0c7d02d08d327394a4f471385064087ba64d63e83847e991ac6323481299fc299762ea5617543568c67e8879c3313f45d4095d1fc534453d385525f))
(k 0x3893c6718d1104f388ce5304f999fa8da4e1f9523197c43d326f9769c84e31a0c7e9320a2fd0ce7ea4e996b9da7c82660a7f1cc973f46743c4761e95a6e7e8c23391a4198dbe95))
(b 92
(b 111
(k 0x12b5c711f22888e35a122fa568d8a693964e92a2939e635a367ca4a849fa495754755d3a63267256a192750e0a9881fd0dc27e9d283)
(k 0x1195d9648290252a24a72a4859a2489069d3c43cc5942cf14c902528eb414e9549067f05333962119e25397235906e1))
(b 156
(k 0x1063ea0a4caacb10f920c4b21d5a7718c9529c858ce7c92a78922a9)
(b 108
(k 0x75a0a5919ce915a4e89615b1d33a22789dca725491)
(k 0x7f51a3279a043b82324b4b9dca321d5a4a8c64ebbca706c5d93a539d62acfe7b0574c9fa4b90925d1b568f6439d24092a5285f9f4fd264632555604523d1b3b9574d4f4833dce9255766b)))))
(b 149
(b 123
(k 0x6fcdc9d3ac17cfa99a1e16a67939d6269d419c4b56a0a3d97627475067a6be4f73583e4fab3709dca5)
(b 119
(k 0x758e92c4c9fae104cbc63691a4e46a0e7e9ac41526759fa5483ac4c998e9dc24a6b2454a9391a7e8759ac7f274fd78a2c37cfd3a94a469320a54997c8d1acfd26516b5)
(k 0x19d165f0eb090ea8308b3e8ea77aa652be459e4e83a54fd)))
(b 131
(b 165
(k 0x4c9f4bb0ee5c89b22d765594e9d2d42d63605f2ead4e920d16a5077889dea2a96938145171d40ca7545215154b26d273888b49cb58484f1fc77385d2b1)
(b 101
k0
(b 161
(b 93
(k 0x16b0342d323a8995f94b4f10349d5a5a97f37266fd1d28285aaed2a1fb3352d1b090b852a992eebf2b0955a97e87a3aa8ac652a2f1f)
(k 0x10f0ba87a3e16b0347c834ca54811d4414ce19c4942c5d47c9387a942d532116671d55a0ad1f92a67144991d46d529027d))
(k 0x116b5))))
(k 0x28e409f2b52325296a468f9274831d4a50694ae9e7ca0e9ba367ea55d6d129cb1)))))
(b 107
(b 161
(k 0x19c8332d0b1d404dc65970f5891a689726198230506196ef5fc94b5060c64b232c5f2549b3a8bb5f8b15a8952fcc130d071104cd5f41cacb941ce72fd0b468bf6190530d826f9e31b)
(k 0x7537c8f88ba0c6173996c12e4bf041c3c8b829da77a06c32d4c502c4713d9164dc3c8728c8362a3660a0e6fbc4d1))
(b 177
(b 92
(b 125
(b 116
(k 0x15a5318c7b534e14746b0829ed1d18ca60684635906709fcf702998c472ec11dbea91ae5a708533c4d73463a670bb18ca935d294465a70887b9cf135cd18e84b4f6e742cb935cd13f60a5f)
(b 111
(k 0x25adf47433a4a6fa0a8e9c22587e7ec64e905f29a3a7085d17cd749cb23dd253a51d02a97c531dd5243cb4cf0b2868c93a0ce1b2ee5a848fd709d283)
(k 0x21cb13cc892743f5d67b93a9287ea260a749e6bb38417d2278a323388f08f96922259d30b3c4216df5365a7499cfea9)))
(k 0x4ac0cf90e178c6cdf3f4254be35ad44e91a5295243a4e8582ea747d234a542c85a4e8492ad75692241b443693a09533c9c836b8476326742ce94b50f3ac9d58b2c233315c89d35d5a82922c3))
(b 155
(k 0x1ae7e9d6cb304b93c49ca3a82a9a10367585392a45491a409fb4d60962b5)
(k 0x612889d2d479384ea46c6c234b95a976fd2b4c33b419319759ae7e87b58b2c0ad82d0cfd41992559825c9520c949ae424cd654a0aad8c92243cc12e4d711b4695a82be56ad1)))
(b 165
(k 0xaac85134f5d71b1c2fd3b572d7)
(b 161
(k 0x64b2c932c4c52e4bb2a43b4d65d9265195259a365c9d43e5fa9593150cfd2ad8a4ca3e60a0c0734c98b0f1f55a52a6e89a3e7e9625c982b5042a0c6b5d9f2bf)
(k 0x11768c3cc16196a7ea3eed03b4fd56a74c168a865f996f92c450e06658cb7ca022867789645ab4b92a51f768ad50d192e4b132c91305fad7)))))))⟩⟩,
⟨⟨(b 125
(b 113
(k 0x11e4cc3c8699a434a322c0d0eca14b5153cdaead09975a0e12d66d9c9911eb747e1e2ddf2df35447916639e67a9b687833a4c0ff1d75a8c8756a1ae3)
(b 111
(b 169
(b 164
(k 0x52cab20c910b67ba7c673ac931c4358fa758b297a3683a8cf5)
(b 180
(k 0x18b33a7c9721c3cd4b3d53e4b90e7194c71)
(k 0x92a5c932444b956671c628932488b2a312904b3fa8d31828a633a2c74a963e8db8a87d45942296972ec8322c389163b8b2a321cd671cf413eb928cf5689ae5b9da719d6c7)))
(b 153
(k 0x15782a64673ac8e9d22d93d8aa8cbeb0292a7a86825a4d1f4b645a64dd28e96b7bb46ea5ae3)
(b 161
(k 0x28cef1ac8b4b4929de3ea3a96a1f6f03fa64a635906499160d6df3351321d47390a38da1e6bbcc19c3b1adae6e896439dea107d22dae07d92d3450cfd358fe43c7546e3)
(k 0x3a5aa79c3c7d2847a9da429ae799be07596c05c7570ce6b9be3a90a4ecdf3443f487519943d5ae38a9e809aa7516e68a161f3706fa8d4b3cccd8d82da14a3769ea6b8285fad73b51328dc707))))
(b 110
(b 169
(k 0xf7435a2fd3ad1336ccd2dc19dfab48d6759ea8d92699)
(k 0x6fc6cd73341fadf55d0a146fd414d73d4cd9bc3ced38c4cdea71b6c3d47d44daa668a3424ef0fd50a1f056f85131c67284a33bc93133829d29696c7311e509da7a8ec768b296a26509ad32eb))
(b 117
(k 0x2e4265425392d284993387ca75228f1d44b20c2757204b759ae32b7d4248a5c415be48896baca13e4ed36d729f)
(b 119
(k 0x1bf0529ceb36c992743ccdf839f24159a4c9fa7681e71d1ac6766c6ca126459758593b5b6a303ac1e0a7f99a7a9fa11a4752d669331b3b5d674a2a6d90d2648a91a4cb6c9e9de8ab35f29f)
(k 0x1fa8f12c832647599ca736c852447f06b0ecb21988629875c7541444d53eced3cc911c67e9ea7d9e6769d4ee258531acdb22c7b0d1319024b3f88e9ace9454cd36ccea3))))))
(b 117
(b 149
(b 111
(b 169
(k 0x2d82f0d3dd0531c49536dd2a44e4f3868d654a0a6394c2acd6869e624a6b4d9427199c27aab2d8d65792e465311d5528298f15)
(k 0xab84cccf250678ea0b6f2642664282d5dd6979be7ba7f03081a64eb31d3f1e9229b84c96cc712d0a3abb40ce9b2a541589faa5a46769e6e3))
(k 0x9925671a029fb54f331d0312b53d0546ce3759fe489eec536c55c854c9f2404eb465b6ed09cc34db405fa96a068c852e0663ac2f982a3a23a751e5392c4f94ade6df))
(b 141
(b 119
(k 0x23aeb025bbd524b9324f89727ca9759056dc0c4551b5492e4c93e152855695e16cad2749f2a5b6f9)
(b 94
(k 0x712c45d1e46b36c879b653962810b136d016f9328298a314b121c793393f030db71a56809f291)
(k 0x15b033e4a927c1c648cce027c8ed1e50f36e063e49f25c454b6779564b0fea956a141da5890f67818ad3b47d7582dab5f212d81bb51b52d2b3e5151f5b699)))
(b 147
(k 0x6f903374df428eb0f1ba47b8cef23a3ea1e4288da1edf47a5638bac4293a48848ba4df4fd297ea6e58a5613d8cba52b495d64f61e1df031ac1ad1f2b2bd151295a67aa69deb6a42b0ab2e943e0af9)
(b 131
(k 0x43c136672aca958b8d053bcb94dc99071ac6a6959de47a0a19c613e97211e58a0b4308f58a0b2b264348e21e88a2e9621090a5cd3e06eb)
(k 0x91152968969fd3d4744b75a1a25c9f2bd2d3ee0b033f4244d68688ac346723dfa58857a5c9f23e0af9)))))
(b 113
(b 141
(b 157
(k 0x12d7da7287886a6d2d80a3cdb3d4ad08a9fe3aa3)
(b 181
(k 0x40cf70a92598a7fbbcaf23cf329c77ad68f95adf0675191e499163a9521ee9b3bd3d24d3909b1d9d532f5)
(b 167
(k 0x21a51354b921a8f3bc7120a3fa8c9310db49d61165726c934167e6d88e9cc6926c93a7a642634f8e89fc167a90aa2b29ee23e1a0b27ba7a994d92667)
(k 0x3acb936cdf23c51972b19b64793280a042e50e6d86fa1c67519320715192c9919d5b4304cbbd5a5198a33cbc1394c96d774dd1f02f51a1dded5))))
(b 147
(b 157
(k 0x6728c754353137410e9333821e2b4124ce951a02c5274212479fe3a9e9d296884a4ca363a62eb)
(k 0xa31f425aeb84a2ad7274ab9feb39ee3eadeafa3e979de74a7e91a5a9bc0c3dd2575a1a8a895bbc8b2bc8709945a1af511aa7ba51513d8195ec782952f9))
(b 149
k0
(b 111
k0
(b 155
k0
(b 131
(b 157
(k 0x21c8d47c4698e929363a9d28aa8c8537421d3622a4da1ca95190a4989690e55b1c8b26cce455393ccf53a4eae7)
(k 0x1de8719c26952468fa4990214f034b48133c3c50c8a33a3e548d240932eb284591d507))
(k 0x2bd032a52d52d33)))))))
(b 119
(b 141
(b 169
(b 167
(k 0x1699ecad1b48529364a9256ef097579323393b0d)
(k 0x1d66546c852348d9de8aa8c262efa1a0e2b9328dce40f3c59f44ca52518acc0e0a65a1ad6276ef4160f2b048abe1aa194327c9d41e2a519434560adb))
(k 0x435ea65214a92649f28c0cf315193e9695e3bc8b4c93154bac51a5a45a3a1471d7a9fe8aa1a54b6c15a8d7a8af2a49f21cca4ea0e0a0a2cf58295256a5b6314d7ba5b390a3988fea0a0a96c75d71b))
(k 0x15e9f234990a182bac751f51f3fced39cdf0ad4884f60a9ca5b5f097aa4af7e8a5d7d2f1acaf82be51a7f9da2729f0829ed3eaf1ac0b269a7882a7cfd1ac8a2fa0f153b53adb))
(b 111
(b 141
(b 89
(k 0x3cc286512a5df0341cdb3ac9c9b64c91654a1aed0ef41caf356c6272ef484a91530743cd58abe422aa34b5b686952e3)
(b 73
(k 0xcef575964aa9937c7f1e4911224f92e3389227caa27877c0ced38d151e8279547926caf38dd6a3)
(k 0x10e791c4152497cb5c9902cbe4ce2594654954a71f2262eb1eaf929a0e434db52d313384b4c4a91ac5b144484b68ea2adb5182c955327d)))
(k 0x4148d14642be52d14639cf9214fb0f4cc3ccce208b7cdc6e9ea979aaf9264ea9f81a533571072a8d2489aaf942882be52d3cd3f3b4fad7))
(k 0x36c9108d759da71a2aa33bc44e02519b648a142ad9a3a83d9f4992848575b14d1)))))),
(b 169
(b 123
(b 67
(b 141
(k 0x11781a7610380b6646879f66aa149d2b42bdb299a266a95ad7030a355e4e92e56a06f5)
(b 101
(k 0xa512350d4a889ee7ea566e95ad70f54795ad516ad1)
(k 0x993fadc1d5fa528c2d7234f13d4e7354d11de05780a14993d4dd6f9a205d80cecdd033a9475869baf56bad4c312f6196221a7ea345d1c445dee6e9aa7a9d4690973a8a243a95aead)))
(b 79
(k 0x37c755295e4696ef31be1b30143d0d6b9ce688f258ad426ea1b7ca53ccd955c8d2c5aead30c3a5475ad4342cf73550a05d7fabd0b355225684052b2b5b2af355aecd)
(k 0x35e327a9ce68a742e93242a066ead4c311e819de3d95e68986569ee4e848cc2a542d414ad1b3bdaef3018c06066b8af4893a8d9aa10d2a922af3551f275ea3c95acd)))
(b 111
(b 67
(b 129
(k 0x2ac0cdb1b49d39c2bcf7859e6d12c4236d140d3e162f58c96e4e9312dc3c9463f9df3940e16eb)
(b 159
k0
(b 143
(k 0x8bbdc6d264973aca9a2ed526e489fa8b9aa75a3465037cfe165a87e489269d)
(b 141
(k 0x2169d1b4f501956a6d7a855859f6125819b50b759ee99033a967675836c847927cf702e9b56a7ba873b818f722e8696aef48501464f56a881c34f719e16d7)
(k 0x13b919b54b50c9146449cc258a66a7cac4e82a46ada6da32fd0f7759b288a1a79c2c749de489ae5a8da8887b8b5671de80cac36a4e46c5dd610b7bbad2f4050d45d11504b53bd4b589f6d5)))))
(b 79
(k 0x3696eeb27445c7f2746175b54093cae4aeb48c2356afd1d66ca22869e70b5bb5c1aa6d6b8819e52744d1b75886ad49f50c557a93a025819e4552bcd72dc9d85b34df)
(k 0x28cb11b49145cf53aca52740ee9d51932d1119518da4e9221ee7924616cd08dc3dea688da93922206cd4bcaf2de16c3)))
(b 117
(k 0x494669412c4ff194c2288275d3194880d7414293afd12b85a4e489d2cd1deb50ce4fa3285a56146751a51723c412743494a6b4ae865abace2d536cc3)
(k 0x4659a799a23cabc389ce0cef52748f1fc9313230830d0c513d4b25abad376a9b6b1))))
(b 175
(b 73
(b 141
(b 123
(k 0x1beb7264af2b4f52d43ed1e7b9e27a815dea5bac5330b1ec2c51d0f50d7a98a429f6c306b558fe5a96e0ba5a93f5721d0a3c8851e48710a4395cb52b42ba6562ef)
(b 111
(k 0x1eab528c9105b5a8f2339223acf751c2c5aa4e9594616ab14c9222867916275a2e339c52f262f524616ef0917784ca45ea4f817de6913ae16c3)
(b 131
(k 0x3bde25aa94ab42c859325296ab72a43ecf5338712d5de2c8ef3d499618871c4f585ac491)
(k 0x5ac04d53fc6d2947a877c2cf1404a33ed192d42ea44e96a8e2b130c6f96a919864f9228585aadc5905abbe3e439ee789d2d510b1e8ce12233904ae2693e10137a2c795abd56299))))
(b 131
(b 113
(b 165
(k 0x1ee4cbd4ff5044a602d944410e99888feaca82949b32d0b7388fe4997e4c5234a5ea1272d4c50eef)
(k 0x991b5434bd0730cd53d41b459759cf192dc539d64c9ea6a96f0b0ad7596eb512f29cdf3d61ebf))
(k 0x2647a97e5595ac322cdf2a4b535c1ea9978946779ce6f86756a12549065a83991690bc57ea521408596bc64210abf35cf330d193fcb501b5190e2b8d6f14c84cafcb5215beb7))
(k 0x132a70994064696a6ed55a95a73ac4344fd5f91735499344dd36c405326a8c2389b6d75a8df56adceb0a71ad325f820d322ebacb74bce756916c3)))
(b 141
(b 113
(b 123
(k 0x2090eef04577d0c5902b90e8590ddeb7)
(b 131
(k 0x1ea998ca86c349cb53c4a305b9456a10e671b4b51664e4a5e2ef0219150e809461331d3dd0d7a8b30b)
(k 0x3bc2d462368b20269663a86c64913c44f51d8c81a946167f1e24895c77a1ab57aa64b70992c8f2939be1eed72646d4a4c34f82cbbceb2dcdf5a843c8b432641fdd643adc53d3286bd616ad)))
(b 111
(k 0x85bad37294df4a51726e75a161413fb146d93bbc6d94a7794f55d2b759ee0aad542c475e69e9dea9a86eb36cdf93b5c27cda2a97ec3)
(k 0x45d7eb509ca14291ff271453708742a4e1aafdde1deff4dd1711428a1435629b675adcc3)))
(b 129
(k 0x23ab175a646b24c244f14c97e4393e5e91617eff3ac9947cf5234b710f439d263bc562c51627a9ce264162353fadc831325ba422e9070f75a4e087964fe93ac4493140da9922e3a9f20c976b97ead)
(b 113
(b 131
(b 165
(k 0x4050f113dcf53a43511e439ced91414ae229186a555754f52d9384465691a5251234992de1eef)
(k 0x16a993fc46a165486d4c8d2289fea18778cead31c8728c2b66e43c191a69e2889a1a8be43c2d6eeb2fc9381163a8728c8d1b4e97fa2e0991ea9c3109f439325f9148d24e5a9b61ee7))
(k 0x77a9d014f52d4344ecf38c96a93875966560ceb2bacf785b5cf53fcf1))
(k 0x42e42eb45d3737d5a549565f9fe78b148536c048d3327759ee7ea965da2ead6b824aeb4f54b36d0b3fa64bb6890a4894e5f86bbdc21d1a42bac115aa7f8da1a893825d628a658ab7)))))
(b 123
(b 141
(k 0xb1404f13ecc33a4538a745cfd7b9ae95a3e6f8f6ef)
(k 0x132c537c919ce3bca54b4af6fa865b95a619feb11177e90a5894a7f895ab5ee294ad1846f2c543265de176a52b4b14ad1715786a3a8fb7de6d7))
(b 131
(b 113
(k 0x42c2896e8ba86568b246879ab47793e5aade56eb0999393e2c99adf08d759ea8fa721b51e475e688b9c54a4e5b93243894bbc42ec32d479e6f1)
(k 0x1b4242eb354df3351aad27ca92acbd154a7274759326697ac3214f124e7b9e2618d53c44fa166a9e2eb4c893bdd9ab7))
(b 129
(k 0x1d6b12f4ab3c4579e275906739e64fa9c933449d079d448306ece4998e95e86c65ea93ab4b7)
(k 0x5aa950b0b1295ea36ab4f146c813f42d5de809e21ee852bd2d23cdb85a9cb72165681e23fbae02995b9ea4e9ba6bb544ca167e81fd33017896a799de8bb44e7))))))⟩,
⟨(b 169
(b 125
(b 180
(k 0x7b8faacb7047a34fb4f96eb9444ad)
(b 132
(k 0x5cbad1b44d3d36ce9454fd04fba5055c95688b44535d68aa526ea3e829eadf)
(b 204
(k 0x11f051a27a95ae937c6fc54265055c906769be6da2c4f9765194a559b67b051265765b93a0db56ae4eb5182ca94b7265566b)
(k 0x6ea0c8f06e91f0519d764993e5882eda2e937ceb29447dbe6888a9469f23d73053dd75250675696e5d95606eaac7b359d65924c3f5ba48a3d018293e06b6dae62b4d))))
(b 119
(b 102
(k 0x6fc34c73a4eb2366d9ae9599a6fc14f50c751a1a7abec3fd056d9f661a44345d29598e6b9ea5690a5b9f6739be29e30a823d214416aed122a86bedb669)
(b 108
(k 0x6da7475334ff3acdf35c910fb23c7f6d99a68c54bd)
(b 112
(k 0x732dcbd1ec27e694c9bc758de6d9be7512c91)
(k 0x82a7a458f65886b4e98e8f2f4ad0b23ba2a4782664a2712cbb0d2469325dcf4d62ece912c99458c60fa2f2f41d59a619b6771fcf60ee9922a479d44b0a2badae6da4a8a99d8ea3))))
(b 129
(k 0x15e9d0af2de9a7497a81a0a589ceeb24428d5a5085e259063a93a4f87b1a48b2f4a320c732944b57922d1)
(b 117
(k 0x1053fc81a668da46959fa8ab5d2f3ec4f60a6ba227d854e0b3d23d4d5752b75b541acaf9e91e4d8ad23e1a16c9b6b9b65498edf)
(b 113
(k 0x2aca3454af23c09e997a95a8088f19d468f897bd49d47dd28b047a646775a6c1fe0a7d8ea8a9ba42828d4b7aa070526d1533b1c234793a51e4292a6395b0d)
(k 0x7dbd4a684cc167a4da4a54bad0d45491202339ce6e90a579463e83eb74856d897944db1d50d528a341428dea8b0fac70cf0d14ca9455aed1))))))
(b 129
(b 163
(b 117
(k 0x27c9b036bac594d93a60842a6d3e419fe99)
(b 112
(k 0x22c07dcf4de99759b268a1a949fe591d6750eb3ee7a51a529f)
(k 0x9922d0d29c275325396483063a8c8b29dd64ea1a12d75a648b4f896b909ec35b27d972918a1b347d30444cb6750fa9eb6c27e8b368fe5e98251a65d64b44b6069aa469944c4b606db13f0d365aead)))
(b 159
(k 0x206eb0bd8d9443ed0f35e367515a81972db3fc878ea7f922b1)
(b 161
(b 175
(k 0x1095c89b36c99589426720c9f053944ce2c93e3e84d9b47d23a5920d322d66ba6d0f1f5b6ad06f4c93e4d98e2590698abc15ab14d95eb7)
(k 0xb999c7c133135897a276579f4bd29da30f48c8283a9f55a6296e075264b28f0e93da7c4b1322c8c714c5b1dcea3d93e25a8d731b))
(k 0x17279c0c09fa5c7606d729c52cfb4ed052bce981b6cd937422aad40ca72e4ff6d9033fd0f79a3e6ea0ed1))))
(b 149
(b 113
(k 0x47ceb08699d42299e6478ad3350d0b29987bd515404ff2e51339c136b78e84dc752d165d68698e6a92226cd923d5d414a34f4c70994d91f0d1d60c729876a326e3a67245ea549cf03)
(b 117
(b 163
(k 0x96a429b4f50d14a9b9b64fb7ca912d80a1a418960ae96c046dc35364f952cd055c94d6869064f83f9646d21491a1a429b25099d3699)
(k 0x236f31d6fd4554b4fd0736d013fc27e3a2ae96bccd94953d4da1a6395303))
(b 119
(k 0x3aa648b0993ea0e6d831a0499234fd254db3392204cbb64a6b1ec23dd67ea2ac722d1d3aa8c41c7d2463676896a911b839b64aa0a75875c6ced3ce8a3d44f60a86c0cff39ced3cca60db6fbf62a9f)
(b 111
(b 163
(k 0x1014b53d214a94344a916548ea52a1a4bcfad107655899498de259068693e1fb2d1d4db43516c1)
(k 0x3350d7a9b67eccd1339c305fa3e88ecede60678eb050d0ea4c952869f4f37ac3c23ad92553d295ea6f90a22cdb12c832ac9f4b5d68a95303))
(k 0x79a94e740c831326fa1e19a829bf1b21b0f375ea68886a94494d6478b29936c7d76b049d)))))
(b 141
(b 119
(b 175
(k 0x1b67dd74d94f52d4351d0fb8fbcc4fa3e83ba4aea1a549d2162674ce3a7fbd4116a323caf27ca94b66607d4cbd49f5067aeb)
(k 0x9bbcc338964593e54a7aeb0fd4add683a1a54962f510d2a9d27ea2a799f6809fe3a60e5759723ca90b1a8cc12bc9f2b60b3d4b55175c6cdb))
(b 174
(b 99
(k 0x4db7cff284f5304ad20c1be75add364598223a509ea9b18d62671d47b)
(k 0x2063f97a9b04dac5be76aecad2bc3f89eb7ceb4151d3f4f533a3e57a8c136df1d45b3d5628da0a4f42066d314ce3fa6c914156e8f))
(k 0x1055dba4c537d03081ac4ce50c74a927c315d20b1879b6fb4cd1b0fb879fe819faa36fc54ed)))
(b 125
(b 163
(k 0x8f75b7d8e1fc8f969d23dc04ab1fa6f9d6479465b9b6dd23e6f8992dc9f758969169f28db6b9)
(b 155
(k 0x29b0980bacb7028eee9579851ae496c04fb415d6979b73352c3a94a6d85bdbaaec14ff3ed2d75a0f1b05b4ca3e11eb12b602389e6949ea202fb4951f0f579c747b1ac8b4f5470f)
(k 0x14b1b43c993fcad08eab61e7ea2a809f67fb54b93cc7ab6c43d0136d46eb)))
(b 153
(k 0x1167d1be3ea66851013ea644c9225794621a9f274732a48b1d45b93a91768d22c4b715422d46671cc5ba444c9ce8aa428fa528990d4560a45a7e06b9)
(b 161
(b 131
(k 0x23ea539d0304ca6d2d29481a1edd21ee727f1f339523aac426d1e3898e25a3e4c9064f952b711b2851a5896e23552b9)
(k 0x4cc04cd364aed5bc051b43cad39c1325d6e9463e896c3ca57390a12d3a93b1b4f50121495133033b572d1))
(k 0x19d462030f3544b61ee71d5626e9dac5274ad2e404dc1d1edf809ba6a9fab7)))))))),
(b 113
(b 147
(b 91
(b 149
(k 0x13148ce5434a9374f510d7ac64968ae8cbf4989ce2630d47c2f18ca92bdca8e9fad30c6869ee72a3e8c869c3487989fa47cfd21dbab5)
(k 0x48b7d2f4648ca3e86b94f510e699ca6f9ea1ea6d3763eb51ca429328c8ef21d2547416a329187f4c94a438bef55a9ce47cf52648547455e2a95a5e93b9da6ff))
(b 111
(k 0xb51272c902d724d0b3948745c494ce3b84253d0d3f4ba428a3cdc77375197f89b3d5191dcf73f42a4ee37916498e6e5232dd6ba552f0d748a1a07777a44e5969ba1fef541d178c97e7d)
(b 116
(k 0x7f294d70fd398fe3c8da932648123e369023d51a126811a47b53dae4c90e3dcef23add7f8289ae7f9ea253f51d23aa2a2221e43230e60831d4cd0e4d985e295)
(b 146
(b 165
(k 0x1474a8ff19054e8ebbc44c32d10d214bc5724c91888e1449e2249a55231f52f164c31d)
(k 0x32543545272fd45052e3a7d48a4e5fb9cfd1423fba44887747c9326c998a9427492117c8f141838c2772861ae5))
(k 0x13326c593744d465272341e311485154a9ee8ea329389a489ba93)))))
(b 149
(k 0xfd4a8ce729845712a789227f1645e8fa408b23b84397a83bf44137c594aa4c0f2913ad16389524990e2449321d2aad073488d2468822b879b3d112f41a5b68690254a3ef58c82568307445ca89)
(k 0xcf3d4f117a789ca9541caf42c23a6d7aa0e579ca8fa16890998790f09b2547d87ad4a33847f8faad538fe2d40fab55392a3f9330f45c8750d9e34c9514e568fe2d52a4cc3ce148deabf)))
(b 149
(b 119
(b 97
(b 111
(k 0x3ad273fc3fd0e491dc8d1b690a5e89a6243a2424626469b6fd07741dca439225a9badf)
(k 0x234225966d9fa7883f4de5540a8c235c244abcdf24424c79759e669872a59bea50771fcde1111794ae11dcc21a2e13cceb36cdf44a7c22d1a409be6d84fc6d4ab5))
(b 85
(k 0x20e81284b52bc8732ca945ca519e5e9ea7296a17b19528672448b4651d21cb583ab4f10672d516529ca7895224c87284a55e886b955eeb)
(k 0xf522c9f46caf2d43763a7a8c2a14bc6d95e9796a890b54f8c2679d614b7aa2cd337d42a5)))
(b 135
(b 111
(b 97
(k 0x13e4599289354385ca8c9fa6aa869386422c85449fa6a9932308c9123d64a963ea42978d241bd453dba919ee778d2a3a5689a5e12197b95fa61)
(b 85
(k 0x5746d097c3511759e6af1d6448f24fa4eab8c22c875cf52f85af43ca767b9de799cb071d611d2ca2c778ca5e1b56a43ceb36e162437d1652f4fbd43fd277aa5a42a0ed5)
(k 0x8b7a9aa712252f13e38a164391a418d527c3d632799ca8b44a941fb132252f2853e143899141151629a244d2857a192228c250b95aa85)))
(k 0x9513e449aa579f48b2d443d7a4a857c2c95164d62b90b1c495394a9499aa0a3729e6bd27c83448712048b1b685964a13550f097c3d5e6a85f27c4fdfe8da96978f4497aa256aa5))
k0))
(b 153
(b 119
(b 97
(k 0x294ad0fe5e9ea224ad2f52b3f4cf33897191a674a2a96b94112997995a7f9fa9f07f21e3a8684ca1cdf7a82650ef53ce4ab50b52f63af1)
(k 0x2b57aff07abfd5a699d667a944952656a344f8ff1b59e949ca1cb3f8386d394610b57a9fe75a4e859ca9946a24f1))
(b 135
(b 111
(k 0x29c6d10b3c91236a3653a34850997a94e7290a950a77f85a97b2527d1d3950775a3614375a4abd46e1613db7a17191194ca17254a427d3279c75ea7d)
(k 0x3d4ff43c1ad5e4f97aeb46c3d5d67fa1608b30bd51b44a1e96ad4758a5bd50f3e9fe4291a859ca116fb05d458faeb325234a51b236e508ccf4fa8fbd512a7))
k0))
(b 105
(b 135
(b 161
(b 85
(k 0x4ed113946d09f3ca768593b4bd6aaf049482794eeb62d532242af27e165cbd4125073d51228f21858da97932bd0891be3288a5e41a162b87a8b62b8bf015a93ea7)
(k 0x1b5167915e3c932369c4bf0da4fa0e5e9ea594bca702ebd51624a9d9243ca8c4c876f51855e1caff43c9f2657a20c2d4ba879bc792346727c6153a240ce5d538da2e57e4bc832fd3295))
(k 0xf5055e1a7d7a92673c654125e73b853348c2d49929ce1125ea8597f0f056d1f29932b5154a97a9ce21ef539ce15397a42a24f3))
(k 0x6980a33743c7a4abd4cf1c51d2456a29c7124a9550d5a1ce7d37d2121cdd225231cad312a8ea4a7b9ba77ad5aa1a6877890f4bdd6bf))
(b 161
(b 135
(b 97
(b 123
(k 0x6f3d5213248b4941fd1626acd0f111378da13d7a9bca344abca7)
(k 0xe5549ac2651a0469fc9a994f9266e8ceb90899b5125c8c22f49f20c292848d4c9faad1134283d51a6f1ea5ea0c44e4a7a99e3225aad266e124dcaa7))
(b 197
(k 0x10d57a64ad2f4a7394e703d4deb515d4e939067d)
(b 167
(k 0x4fe7a95a64712160ef3d5696a9f9164f844c650b2d53f539f50f)
(k 0x574cab4b927c384faa704ccf55a17aa10a13696a5697a991855e1464193e5a9f54f2510b0bd859646d5697e5a82d532874f827d125a9f54f11))))
(b 111
k0
(b 159
k0
(k 0xfd05d4f9e29928d071f412b2b4f9fa1f43f9fa995a8aba650778a340aaaf1c5321166b1a4b9089369eaaf26ca71ea64a22468c67e8a6898592bcf54749b1363fa1e39c94ff4cad48bb7ca34a942bf))))
(k 0x1fe919eab5070bd4d56989bbd4d510f8e937115a8e12f47ea423bc449341d72d1))))))⟩⟩⟩,
⟨⟨⟨(b 116
(b 163
(b 102
(k 0x7eb5cdb2520b8f6338aeb648e434461ed5ef90f3434b735cce4b4f6579dedf0ce318553d9de1de2f39a641af196ca7a6386bca5de798b70fd3cda29ab04fb1be9496edb12381a7279b5e1a53)
(b 86
(k 0x83b7c0c43ed71b4d54dcdb05b8d51f6fa267c9763e84648ed73fcc2252471cc0fe02779ad3d2ec1b92a9405386a128cb5cc10d6ce7fa6a4b4f936cff309d6073808ce779ae4a99)
(k 0x1ae515289631a2c529f67b4944c8405af2d0370d4dd4a318960ea99434db135373f4eb3da4a408e6672dc1ae67244ea14d02609163e8f629a331ac7d1ed4a97)))
(b 169
(b 147
(k 0x1ff37495454f49b9294f92e35bbcdd19c35cfea592e5b8f617d5e8f93a52caf4852715957a8294a42534f91b05)
(b 155
(k 0x35e0a2f8e6a54acfd2bcb7234ad075568d6318f69727a809de3751f4cd2b82867929fc1d6ba9e8db3d91a778b4d0509484d93ecef464a69f)
(k 0xb718c0a69f818fa9929475029a353e4c95a89bf4168aa398f227cad235fa9ba0e2c8fad1099a94ce3c8ff4148d276566e9414a53346523445fadb)))
(b 175
(b 153
(k 0xff6fa567e9325951f4353d544a694a03570d144d3e1ea94a7d329e97645ccc415eadd)
(k 0x4cbcc4f94a7e86e9fd32eb1ea7596e7783febea52b50744dbe2ae90a7cdd7e82a9fc434a6731f4651ed32d7))
(b 199
(b 155
(k 0x8d1e64684cbd4ef23409bf64ec10a579a0a939de89b5d011f644d014d414d3e3f8f62f96e6bc352579b6c20b097e83fc752525c9f1ede66ebfc19e02849fe7d92e12e8d1d48b8290549501424feeb)
(k 0x13277bfc3f91682bac2664e5b825ca7053bd1144cbb759f6d507a9d7056a9fe89882b74f3235fa5db5c22dfa5d889bccfb10d79bd532db))
(b 155
(k 0xf536c6541c29bfd211458fa127dbacfd09f60bbc2aef582a1289a0e909fed71057a9fadd)
(k 0x2b4d12dc165eadb304ff0e4a288232982909ba779fe68895bd5d69913211add4a5b6759fe90bf420e7fc15de59c8d265013bdea12590c04ef44d3d545d6d5))))))
(b 111
(b 102
(b 68
(k 0x264d14ac759fa779e68a932d730c3aca677a2ad51156d9aedf13d3fa32a8a5227ab74a65a798f34b5deed)
(k 0xd135d051aa0679840dde76b5cc3639b6530fd354f95b9ea819da6f894bf51d455b661877c14eb464f337c4560a8c8df799dc86bb5ae4b))
(b 92
(k 0xc34ccd70ee6a9ae3e9a2618a617c4114ca51f44b57aed1dccf270775d896339b7190999db2f6d9ae91)
(b 112
(k 0x4149703b4b63f374533a9bc37c754398675a326b)
(k 0x3aced37cea5b0ed3a9b64b1ac258ea488a61fa6fc9cd677a1c5043f4d514c2eb7e4f05164829be7c9da77bcc961ae752349d3f4b70533b5ae6fa44d697))))
(b 101
(k 0x3ecb2db344b71a209f82c541053d8a53ef922cdd6d9d660a7efd121829220b69f246326eb54a706f5b8519acbb22cea869de438f6355221193dbe53eed)
(b 161
(b 81
(b 163
(k 0xf72d3bcc709f9691e5195e25896c04fb4251763cd46b0faa0a5a7993e7f9be3f8639de7f0fa6b484df504f351c9c0c730a3d4a3d96e5395e0f3a69ad5d1766fb1d4719)
(b 193
(k 0xa59f4f54cc41304fd105608823d84145d3357822c9351528ff1414c8b2ab9fe32a26c119c208b27d51b54799fe82882a7a533bd3e2355e6e89ba26779fac147c476866a9faff36d46df)
(k 0x1378ca2e92a42d544cfd1b6a59ae6094e7e845abca308f5dc65130f663a0a57a7daa4851f3cd132bcb71ac44d825b93e57c65bf33)))
(b 76
(k 0x25c993543554a408554745d48532a33f41da270ccce4246f1ba1ba1b4fe0a819f274a4a76a4220b27a699d465ec64af)
(k 0x354b7264298994147b3a5254d44d5ba829e629b1c4b3dd465899c769466388e11cf6515051dd2d7784167a5b20a3dc744164e9ca0620bbc52e0a9ca5a37de676b1ca69f)))
(b 166
(b 81
(b 163
(k 0xa69f8fb05071197da2ea8a02db226779fe8bb0c47e5a869fad7)
(k 0xdb083b5e66938ef4b1225196e7f98268bf48f94a4ca86899ae2869b9952747d4b3f4411ddf21fe8f2bcfd44d1f304b725c29b153fe4e9ba6aa3066338e677893b045f2d91f3da6a9f99b7ca7))
(k 0x265a2a30d78c9644b244182a53396e179229a896df11651bb4fd0ef398ee518d737ced434963d87b31d333bc77bb53516986a3a9ab7ca69f))
(k 0x11d6f9ee5b9b727037e4f333e4ed609de1bf1511c23475ae2970540d2d1576fc55b69f)))))),
(b 101
(b 186
(b 180
(k 0x7abcd290d98f94694d2d152ca3d9ca4c97a254838ac841ec83af828d3e591ed3290841a3d164dcf43d93257d72688afa64a12f49b7aa0ef91092b91e4d92a2549b41cf6c9)
(b 204
(b 167
(k 0xe2cb0b2458d6992dc9b035965328b8fa4a9bc9f0995d4e248539419394ab647c8b6418d62591629f552c91f06b2c9163da644b2dc25916cb37936e9)
(b 152
(k 0xfadb4a51112afb3fc16cfaa98a132e2f0f)
(k 0x10b1466882ca2d834a4994b515534f985992919ff1b3ed1713b858f68bc444fe0206f35a656343c9ba1ae29c84fa656e4a89b3fd968b90b45c953e5b725)))
(b 196
(k 0x10b15c1f91e949924b97a1b894ba4832ba2c431dc44e02aca4a8a90b4a4b97c96c4e616729f68ba526b10b7493e958ea1846b8f90b6d92a7b)
(k 0x36d213a515142f932437521459b28a9d23ddb44a5137a946aca2a2647b4a49b455f2909935d06f8a8953e4a544c7132c75359321217aa2b1f36cf64590126c95136f93750911b80a128b27e4b4d))))
(b 166
(k 0xd72d08347a963bc34f125a8590b184832661a9ac843d50b86a4a969e313)
(b 181
(b 196
(b 158
(k 0x20a6481143265b27b07b1d5426b)
(b 102
(k 0xdc5b45c2b)
(k 0x35a64c91f4633e4b736c1ed42689322545e364993ecd12cbc4cb49c2e717509e273a26a19022d8411f53245d0b57d96751118aab2908d742d590f7119e93d10c991750d32e522dc75264889ed9283)))
(b 180
(k 0xbc5727aac88a9dcffa09594f66a94a0c64932aa88921a7d270991de82e5)
(b 204
(k 0x26c550e92a82dc54e93792e154db17d043e885c55092d9124f90c1f4960e2993a888c55063a49b2c95c494d9419ea7d91b344892644116e418eaa1041a994a8b9661645de26b)
(k 0x1154d4f13952124a2b9d20eb253dcd68b3242aaf985890c2cd9789929b))))
(b 158
(k 0x4ca2c48682a2c343d8f23586f1ae032d)
(b 179
(k 0x9fc34f91ad0107cd061b2102c9ae9b092829c9ee80a6a46d3947d419e9f20992ce14cb2047d36e4289ba450880a849936d132c9972d)
(k 0x9e92c7b1c40d7259e9114065a4043f1ec7907ea386a0c4368222d0d41cae908e94065b35))))))
(b 161
(b 91
(b 158
(k 0x23c8b3654d4d483106a2c3424341868d6266325bba4439065b8da43c6b21d320da9929d8f2d)
(b 186
(k 0x1d33d3756529c1696e4c8ea1d4fa2026f1dcdd1ec9fa69248f02ca64fa64a3e7f842a656e5b12d80af48097e7486d8d6992c9062593e2fc7527d8e6d0f91d4ba659328f8bf368869ec4b27cfaa3)
(b 123
(k 0x43cff2051b47c0ab574ca3e132558d896c350142626d750c40d329686991a368f84c956266d)
(b 179
(k 0x4fc206370d495010a346e1b21236f30a3a698f09035a84fa5bba42c9062e9725e98f2d)
(k 0x36a5c7b16c4f636a311b4cb5c0e9fe4c96e5094a51886b5c2f174b70dc6d4b45b25cf39aa0c748f67983ccecd7172a31b4f38683ccec6d9683a4da6ba658e9f)))))
(b 81
(b 103
(k 0x3d45d2146126533164f34fc2c88150cf564a361549b4b532d72dc3d5e65584ba329b519ca5c8c27d)
(b 99
(b 85
(k 0x124ab31c6b2e4972265c89e1e892a30de3d9462d9ae0a4315592ef5)
(k 0x38b1c18686658ca2091951d350e939882388ab3d47deb0f0658d946ab86a0e939bd51b87a5a3d03ba79b42a70946d3f87a2e25ce21488d9cccad7))
(k 0x2047d51964f51a47110f1651689afc9f074a8c714091931c46e1a9ca22929ca8c98ea33eae41c4ff17516329be36a26a7)))
(b 123
(k 0x61a1830a4a591b44143a94a32e48110e21d16898a62290aa102cc95ae7a88b9c4da8d9fe99)
(b 158
(k 0x5360292a3ea125a99364a3)
(k 0x4b5424cc0521364f31065190a4d85bc5d424b97224a36964c74b54d4cc6424a3d204b7214b225a9296e594c97242525484486da07d5b92c592667ae93cc43cb24c8fa5bcb5430b)))))
(b 81
(b 155
(b 132
(k 0x958fc3425532ff29cb73c50b0ff57e82c39461b5f715)
(k 0x254a305193ca7a6a5a7d8afc7c6d35c79404db86c6c4069aa38a3a562e173272fd3525dae0fb3ec3547252caa684b9f45c94f1f2dcfb86a4ef5))
(k 0x4dc94b2a6af501f63ef586a9b134b4929f685a6a9684dc95ae31c3e9ae87aa70d3edea99))
(k 0x13e68a64a6bfcc71f4fb44c4ca365ba1e63c2c47d3e5b886cd50b6b9fedf))))⟩,
⟨(b 129
(b 163
(b 149
(k 0x3353586a0cf34b4969ee45a426692d869e72721a7b9329099a79a7c33906459264d93f19)
(k 0x2327d9de4f93a88c8c43626909f245a6a53c5c096973f926359e60daaf294dd8cbd413d96c364e83a6e7c8499b49eabcb737632799273e4992bd1902dca55e7b9f61ed1))
(b 143
(k 0x1e70736c4ce0aa5bd52345ca71ba7ba967a87aa0d4e4bc3c13e6d43d32f9)
(k 0x24426d326e889a1f2b50dde6d9c68cb5ca70619399a6da0a8c889a069127c82c9d199581ec9c613e52f335334ca1e06799b354ef5)))
(b 149
(b 143
(b 163
(b 99
(k 0x11d6a4f9fc831ac8724e2c9e6359a4af21e8c95e2e9f475)
(k 0x13e4522c7d106979f2459fa499523a9191d4a93e97421e7db19fa8c89ac06427c93e27a9f4d5ee1f30f49c94a23213ce1a53093c04f3929de07d97a4f0145d0f96935425177b896cf61a67))
(b 99
(k 0x20aeb1847758d7b52cf3093dedba758aa6a95e15f273ebe41adba368b2579aa12b369aa5958caa1454b2bc6d3e8eb0f)
(b 171
(k 0x113484f709f77a4286abe20add3acaf5aa2a37632f9)
(b 147
(k 0x93a1227b27829de83bac0a7213760a4161ef53dc0879399c752449f829ee8a886bd632f9)
(k 0x20a20af53dcf3998eb174534652d52cf33dc21dd6339e67bc3cb21e7053dd133bc16f01759eb2752c75a26459e67bc3c932b)))))
(b 147
(b 113
(k 0x41cb53ac8296a7b9c62035321c771f5d72709599dd6429055a9228abe427c9b779c67a91d8c83bd366e9fd6b03)
(b 163
(k 0x12750c99464b50b5a090a4b93a41c34428de2996a3893233adca9)
(k 0x81bd4ef3dceb38c505f275d8c3d1d74f3f50f1034856a9aa1e7b9c68d026cce4896aef6684ccc2a9a0a38bbcdf7ca32919c60675bc0454cc2468ef051f511425d6879eb27)))
(b 141
(b 163
(k 0x4d91641964853bc9724a9f1522e8a216c6b42a4413f03779e68ca129a897c9dee4592e25e1a671212660284a2654a322430325caf20e1ab5)
(b 155
(k 0x1e70f127489ea8c93e5a84f96a5d2c5df03)
(k 0x14411a97999d72b19d0f0b2a5a64126a25a861244f52c499baca7a262ea4e389a4a911d9989397c5177a421a5d64995833a6c5124c6b22ca920caf1627593e249f290ad53303)))
(b 163
(k 0x2567f3644f14c3d1c49937c5525c25a141fdbe358ea38932b51522e9763787bc8d195052d1dca691075c9df221b036f93267)
(k 0x2442d49158a4e0a73319d231c4dd09b58a4e612ccac1367f2895e3b906992462d4977c9de6e8db50cb54b52137483236068cb7c1e840cc291206b56d8ee8c86725d034651afd)))))
(b 143
(b 169
(k 0x93bf4751447d0fd3696a4699d0f0da8c8270fc4b4183bdfaeb4f9228552c2be323393e06d4fcfc5550cb520d532668d1d4df1eaa1a5e899f5d699)
(b 99
(k 0x3fb74f727c3f5ba57b6d333d44196a999360ea7d87809cce9b2a4939390e12b9ca870f12b878fa43c9dde4053f4ccf5414414ba7ac3dbaeb)
(k 0xed20c43d3e76bbd1536c910ed429fa93a0a4150f6da6606d2de4e6f99c7d10599a6a5a8df3f4932a45993975d6dd)))
(b 141
(b 99
(k 0x2428cbe6a691bac29b1927cb53bdd6ed2c50f13e16aef54d6220b2b0b15a97a439270127c0a6b14fbbdd70321e202b527d294560657b7c1b47f5aa327793e27a86c644acdab57ca1ef5)
(k 0x206b571a32df3ad3305f5a896868d6ed11950d3340d1375be47a9d66f887bd450cbe3f8db0327d6a1b4b116a588dadf25c9d93850dbf0307f5a8b6489e635bb50aef))
(k 0x11771849d366738dd638c044153340cb1244fd37d6eef3b4f541c40dde6f9ea879c6dd1222f68523517245be8893a7d893d4c7d4ad197582cbac6137c0b6b782a14dd09b4cad562f9))))),
(b 116
(b 134
(b 196
(b 174
(k 0x1ec35d4a488d614d1653837f022f3d95c9b111198ae3a9063ecdf3d97c3acdf5295f53a523b49b35c652253a6f)
(k 0x8ba448d2228ba74d729cc30795b94a06f6bbdc45cd6fb3f53a619be06f7b8f65d20d4f0f083204892349f1e4917d9f2db))
(k 0x1117a907451437ac251714a849365391a48912909162795701084aad1a22d0152835c3c6f4e922f7))
(b 129
(b 107
(k 0x404832349b22421f2d7b9f621c9b19489809bc4b50e3d4ca449068b)
(b 111
(k 0x1133fc1166d1251b388faf535c12eeb14cda89112a688722c9f25dea919e420c97869f67b83aa5c872248b80a12df)
(k 0x1210f93cbd52322c9b35c893fca89ee7da124490e236892ac611f47980b7c3ac923c86f35c8b4bc89184ff09696cde3c90edf808909e691b7c6d20279a1294bb417cfa458de7ca42299e5eaa5)))
(b 149
(b 174
(k 0x30a5c45adc7b21c3883e536a59fa715689a8d1b4652ac9103897c6545890a367137a747d13d37897905216a9561c4ab21c9b485bea50b74591a3a8f63ea8496882438da418b74b94214d694bd5689)
(k 0x116715b8fa44cac27489908fa7c922435293cd0937d4af52844b5ee94aa28487ba12893554a22d426f9e70f0d5209122428b3e51301ea5c7e7bb7cfd38a123e85451a488db0d225091f4a6ad))
(k 0x1127fc04a10891c47952901101379ecff3cd091753ae72b4b7))))
(b 95
(b 156
(k 0x1cefb375133651712b3d626849e67eb5cff0ad1a489a59fe3fcfb504ad8d895959faf9)
(b 166
(k 0x116b339cdd45c2568d98642d73ec4b9ae95a8211544c6dfe8b8a2acd25455f67ebe47a9123e5472252a538d6025e1b6529b5d5adf)
(k 0x2566a35a5e9d37ca73e47d9fa6e8fb48c544ae8b3f4df12d66254f9454224ae8092e12e537ccb4ff3f5aead)))
(b 102
(b 101
(k 0x1bc43086c84de4f5c2a344cb34b4f32a29ea1279844bd50946cff3f642d7083c3ca996886c9)
(b 111
(k 0x7c9b4790897096e3ea8c8682254629c35d679a5a06d969470d424f36fb0c0f2eb224df869fa54a1222b0d798891e5c2d7)
(k 0x1f2a52543e61a74a12294c3968953d4d713c9779830a95c2750f5649fa798799e5ae619c208386bacc3518da89)))
(b 88
(b 156
(k 0x8f2744e95ad73fc243037aa7697a466ca127fa526bb0c7a9467da527ca2e739fe61921565296bc9ca7)
(b 166
(k 0x167713754123c4d5ae3da761ae3f759f68b93a53cb430dea3da2e47a463094e10156a5c4aa4eb31ec8f6f93a12ead224f9485af0d)
(b 196
(k 0x2491e7e9b2485ae8ba74df08b6fa5e3093a53a468b9b27d966ad05eb0e1a9a9d293a121ed2b55525484793a59207f71504bd35c4e8b65ec9c274f62dcd602eb)
(b 161
(k 0x6ed06029a9b33d3ed0926a7486194657a89aea2a42146774d4449f26fa426bd46830d)
(k 0x10d0d78687dc5435cc9359f6aa9eb3d2aaa0c361e9d07722d551666ba467c9866b9e8575f54130cb314187a8a90b5cf9869baad)))))
(b 200
(b 166
(k 0x1ea6ba2c0e627a95ae4b84a92f0d61b7ce7)
(k 0x12f06e86cd73ac7b9e9fa0f715404c386d040eead23e1a4e830c9a56d44dd3f51657266809fa3894e8a986568b61fa6f2ac8f09d484de3d91f011dc876b9cf2d))
(b 101
(k 0x28c255da349fa3f5934708b4f52d809ba4b4fd649c43d4fa64b9cd7)
(b 149
(k 0x3ebace13d50f37c379164b9536aa5a188923cc974550f5047bcb5bead)
(k 0xed46cff3553b48cfd4bc552251704bcb4b33755a7aa1e529f2519fadf28428f3d2b424a952d8092a424e16e94214a894b48d254a1648892dc61284df3d4952b5f2eb))))))))⟩⟩,
⟨⟨(b 135
(b 192
(b 92
(k 0x3e43e55a858ae46471254d64499d2d03fa3e922b86e202971fc7e83)
(b 100
(k 0x3fc2c6d1f47520cbf0758b8da3fb7c1d4593f90eb1)
(k 0x7ca3ce107123c1b18c1a15a3aa3192599464b00ff0b87a66df45d0307f958daf91f5de24f053e47f06c7d70a0c42e1e1d4fa3391e07f479470b6f85f8b285a5c8f11e3394636b7df26b)))
(b 182
(k 0x1d425ac92547d358c629a5c7caa40fef98c97e9b0e18592a908fa6490b7ca8c8b)
(k 0xef20c45cb49b2a51d12d6f91682992a6c640c9359b51e5390e5493a589361f2e14749b2e2649ad460a38cb7cc91de4b1d213a6ca921615a6fa8c25a6d3d2a63280be4fe4652d1ad1739)))
(b 129
(b 165
(k 0x45a06b908da5dc245890c0cb143c7558e3af5)
(b 186
(k 0xd9fcd22a9ac4149e478d6a69f277a3a968a63ba5c3860e568963ea3a8b116928fe779d28196227a4599cf93a5ea9b)
(k 0x23c4b10f8da2245a0e1c297769de29e064d88b1754ba6ab1a369bb855126dea83)))
(b 143
(b 116
(b 92
(k 0x475272550f08ec0cbaa746c1746e258923f8d62b92e7d26a2b46b292b0a4e8ca7af582a022065d4dd07485191ae3a67)
(k 0x1f4671052fa22408f53ea5c8d26d39105879ea4b4f52662e9323ec149e13e7205f82c3cf52362283035db44a29a224ca1e17c7143c95958ce1323118cfa7f))
(b 88
(b 156
(k 0x2229722c16636349fb0529c7d26409ea325e0a5691646e0e7ea0721)
(k 0x518ba80a4a4ddb44864a4d8414ba35a32ad1fd173d222a1ac27ea0e9c85d4d8ad19c3735c7f45cb44b60e92a224ad274960aef))
(b 81
(k 0xa323e0ae10fa5d8fe5d55747867254c91f47f37d531926c0fb0176a36829fb27)
(k 0x14d479aca91c44b192549be4c8967f096518a6318fe47896ab51b11b829ad160d67723a8d9e68b26cef5852d09b9084c9748720b21204d63fc964e67))))
(b 149
(b 74
(b 192
(k 0x1274250124e82a8680a3e70a3a8dbd50745c49dea8ca028ec0c20d4611ea5bd516158965da5a18299414f9294bb4b4d64051d565414b5370b)
(b 187
(k 0x232969f34d565454f43e632ef2ed0922d350a37ea9a359163b91285a0e9bc1448606a1a6e82a0f1d)
(k 0x20b0b51d034754b045c154d4f535426667ca76a5881c164e4d943216a1ccd074dc22e7a9ba87272563a8fbd4ed)))
(b 63
(k 0x839e24cade4aa12b1bd4f9038d5cb3ade82bd666a5a12494ad7cc2cb92fc1072585a769aa0677a128fa2eed0bb4148b5c888bc5ea7ca071b)
(b 206
(k 0x319fc9711c3e5465492a5d9dc1f2e11b5465c9525285fa644b3252e439766b10b5697e43a3a9b07c985de2733346d03708614d97683)
(b 217
(k 0x25c8d23c2c97e7711151a5a929367796a8309b4c86e29962649fc3b6769ba665ca368389db852d465357e8615f860c951740d39081568d32d4761625)
(k 0x3f56ac10c141c2d672951716745d06ed0e1495068ec0cbf22e76a4a5f9ea9d8b5818e14b51785be412151bf5068597e5a84c9fc874947722cd71b)))))
(b 123
(k 0x31a5af940c9b47443dde28c9b3f8a3c3d3747d2b085a3e9a51a6e9dbe4d725)
(k 0x99a1e2cc94a6a4a778b31b4e4494ce24a8f2a4fe24a8ea0b1b3e539424d70b03fc2d098dbc43be329a845c64ef92a728306741e768289e9c90605382a131b43d194e4feb5)))))),
(b 166
(b 123
(k 0xaf3f4c332ce7344a3086c8c6b52a36091cc54a4fcbd1b1fd9e688da6590266b5c23ed7589ba7395e689967591f22c9f32d4a5b92af5)
(b 135
(b 167
(k 0x35d272dcdd09aacd829541cef2d423f59908ef4d49f6fa264ca94494d68ca42eb)
(k 0x276ef14e8dbfd1d3ecc12dc908dab8a765b8feeb09f5395e1fc9f4d5251b56edf027db6a5a42a530c9d8d92a5495a4d60ed709aa2cdf6b9866894e5b94352c496329ca1a8ec4d2137dd6bd))
(b 143
(k 0x1326f91a3e839d3e7d21557374af07d42cedb620c9f66a160554aa2c4fb350b4fc1d4e79799a859f5aead09f5197a4c92a5a8bd27d5e5994ec3099c1ccd30d3e4e9325189da7cfd1b4993d55ac1)
(b 155
(k 0xa8a950693962809ea77a668fa164cc9f42cb13d56ecd23e14ab308186932b57aa162b44354a4cad48f28d0b29d9e0993f9eab51d4a72b50b23d6e15aa34ecd73d447539919ea92a3689c7d3ec1)
(k 0x9dbd5824f9527596e0c19da168ebd4f75252b66a36899b6ad29c35cfa42ca72bd623f97ae7)))))
(b 142
(b 123
(k 0x14b136bbbc8f3eccd3f4b72bcd50578f5ae3281051ed72bd626892af5)
(b 143
(k 0x1ac8d1f47584cc55f673b6c4595e41d0b3ea968ab5c1de7d23d3e35a2aa5a16132eb57b0c3f4f59ca961fa951f56a8a91ec1)
(b 147
(k 0x50cfa6fbaccd254b53fca50f53f93e52a262d5254b4f73583abacb73e94e47b04af454e7)
(k 0x7d3d4eb85a96899fa09f9cbd5ae57ab40faad29dd6778104eb0b45562e72d41f69f8a96e4c94a419fe7e9ea6b858c2ca73f499294b711556a7cf50d6569324f8993e962b56095edf))))
(b 154
(b 112
(k 0x11965bac8c9967ea6a80a0cf72c50b2d437986529ae3e962bf)
(b 85
(k 0xeaa775b2ce714ed13fcd742c42deed52fc3ad5a5b94a53962f5)
(b 76
(k 0x1eed55aa55071d4cb2fcc3022daab560a94a3065a55ae4c9be5287aa2c991b4776097e6d986ad052b55ea65906569866d9fa8593a5fadca9)
(k 0x29d192dc659ea5b9aa8342cb104cbd582569b65898653ad42c5ea5bafc4a856932c132cbf7a81d5165a9664ab04ff2fdaa6186abd4bf3bcff42cfd36d6f27))))
(b 147
(k 0x10aad25455294cb0529d5962957e85899cbc7d4650b2656eeb089a5e90b956651851c9c8f4583d50b93ab4eb4553ec1)
(k 0x42e92e73acc10579332f254a72dc4fa3307759cecb3f4bf3348d99653850d3ead254a719d865f99a60b446083e91ea5a7d27265962659a5884cac4cb3acd15f9ca859cef5)))))⟩,
⟨(b 141
(b 164
(b 116
(k 0x1eb1f354919be6a9fe4bc9c4b8f64f9329687f88bb43d52d3da223d52f0f20a97a46368f64c84a536851b5fe17c7f27c99589eb03)
(k 0xfe4ba149f2747989b25c7b23dda8aa0a26c971348f87a9c0125b478fe26536258e64eac496a064193621aed3e50f4b9ee4f9aaad))
(b 129
(k 0x2069b1adea913b485076a0626bfd0a25d037aa5eaf2667d9d27b9e67182dabc9706779a6c8723c8b7aa9cc1)
(b 169
(k 0x2d41ac912b51516b051ec513ed0a3c93a60c8c0a6a44d681abc9f1b2b54150a479326093aff1332656af5)
(k 0xfd40c7b1ac1bd4e7d96e3f9164e8a73d8d62c5132d4b73f4789be7e96a53cccad25e4d9630316a7da06369e63f8d688bb50a40c23af581a4eb53dcb71be7e9da819ea5aabd3301))))
(b 116
(b 157
(k 0xf5244f31049d3f48fa1e8481c7071d7f962949e244dea819f27ea22dd)
(b 155
(b 169
(b 74
(k 0x10d7a8fe8ba4a87a9497354a69b292a327da427ea2eb92c4dd01343d2352d4a20a065895b05)
(k 0x779cc436a27da1e7b494494f3869fa84a1e07d9ecddf69197cdd04e2fa7a235255c8abc14f62063ea4f056e9fc14c7f86a4a7790d4962e7a9ba0690d93e531ed214944b18e0a97))
(b 154
(k 0x10947d27414ff2c50303be732d474fe7aa0b0f)
(k 0x2bde3332641fd4a4b8be3dc3cc11da3ecf33f5051ea82a7a769f72760a06808f34850111d33a6a80a4a82ccc7b7fae481962979e211b05939da4152d304b72c61eef)))
(b 143
(k 0x7a932c140cf345c4c8994cdde4da1e415ba909faff0266930f4cc9b77bc41fc97374e20fa458d639a949f5c882bfcf31f4593d83fae4a54c8991de86a6e8291aa52b49b20add43ccef9)
(k 0x3fd72f53ec40d628ba96899daef0f18ba329b85cbb4dd415fe8789bae5eaf9))))
(b 111
(k 0x21411ab96f9ea9793a4288d3748568936f93b414a667983fc5c9122c4d1f44d9169d7c8a3bec3e93a4597253c5cf906d8ba1ef576b0c4bdf67ea027a93a58a2e799f2e3)
(b 101
(k 0x20a7abe50f1ecef38cfd30c22d8642a4e5c82d965f2d1)
(b 147
k0
(k 0xaf0673595e266b9459064b93677a943fd724d96ed129cc311e5794e61b8c7a9da3bcb727c6d1ec23c7a608e277a949705329582589164b8eab96f87ca7cbd2dc9b43da2099b05724d9badf38dfa7f)))))),
⟨(b 166
(b 167
(k 0x1329d89975adcbf08b529a29d9d6d744ce747cb1045a95ae859ce16edf2c4998f856516e7758df06792a2c992a5bac10bf6e95e8f8565069929d4b42cb175b0c35e764fa8e5f833add432fe3ecd)
(b 155
(b 192
(k 0xea4a99ad73acc129cb12fc28e834ce6a57a3e3ac5f2bd1f5a86d45d7eb7)
(k 0x57b5c1fd6a4f97e8594742d1f27e3a1fd0b27ddeb705a982d74f9e27592a66877c7cdd4eceb524f128e85a3f355bc6d15))
(b 141
(k 0x113072bcbf)
(k 0x2653e5eb9caf2dcf13f4bf0da9094b4ed165fa164c84c9254b42ca75e9cecb15e13b5ec85964a982619ce58a0e7eb5c42ceb5b92a1435b95eeb495328390723683d1d1542c265d68a9ae85af642d1))))
(b 154
(b 147
(k 0x953e83ab248b7b90a529bead3c41171d3fa2e03fa2d6ad17b9d2116673f40ce8b8ead4df29deab7)
(b 167
(k 0x19d1622c42d5a5a9327d3f56ed137cf1294b1024a8b2dd5b0b2a4ce789064c9be1027f13c671be4c9ee8b3bd6a53b0438499464ef419e25794e5897ec3)
(k 0xb56fb04cb04ad32eb689be78a5419667759bea72fc24acb75a0e5897e7e9e2af21645a7661847636959de3bd32eb22e77bf4e93dd0b689625f9e2404f141d392fc3f97e5aa0e78a52ef3f5beb7)))
(b 147
(k 0x154793d55a6987acf61653a8eb703fb2c8b2fe7a1ad4134e42a5a265394b0bd3a916a08d64ccf4a0a324fc856eeb11d5f91768a8e9aa76a09a63c90acd)
(k 0x41d1942d96eb07f4f9ce5e9fa539924cb44cd2fc23eb73ada23dd1f264e71079a9caa2a1a8e97e4f82b4ce9ea2c9f8cbad860fe9f2fc5fbdd9af5)))),
(b 154
(k 0x1be4851d2fd364e956b718e1bf15358fa41896c04673f4f74d87ba5b2745926ad4bc3d4ce8f96eb10256ad75a23011befd48d17969670fd2b47c17d3658adc631ee3ab5)
(b 129
(k 0x208e248a06bf136b71f48b27cab0769b48b9681b516ed889ea0a70d26d2b22dee2fcf54749b22cd744606ad)
(b 149
(b 116
(k 0x81c04ff11a4345f56a3e8b3cc8f9f41aa5317d1f868f61fe9b4b5031ed1f80a12df)
(k 0x2a4136f7a08d60977fd0d2d4751f17d356fadc81082b19354352343d173f5da468354ce4bc04f3053458faa1a1a5ba5ef737e4ead))
(k 0x4bab4b1018d272d2f92e35936b512d19d6254a3c8f97a099bde4e3525d231ac8140c915b95224eb727c912a4ab6aa8c7b))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x2040040108010000000000000000000000000000, 0x40000000000000000000000000000000827b04d2182000000000000000000000000000) ∧
ClosedState 279 (0x40440100000000080000000000000000000000, 0x40000000000000000000000408000000821b04da182000000000000000000000000000)) ∧
(ClosedState 279 (0x80040040100210000000000000000000000000000, 0x40000000000000000000000000000020827b06d2082000000000000000000000000000) ∧
ClosedState 279 (0x40040110000000000000000000000000000000, 0x40000000000000000000020820820820821b04c2082000000000000000000000000000))) ∧
((ClosedState 279 (0x80040240100010000000000000000000000000000, 0x40000000000000000000000000000020825b04d208a800000000000000000000000000) ∧
ClosedState 279 (0x2000000000040040110000000000000000000000000000000, 0x40000000000000000000000820820820821b04c2082000000000000000000000000000)) ∧
(ClosedState 279 (0x80000040040110200000000000000000000000000000, 0x40000000000000000000000000020820823b06c2082000000000000000000000000000) ∧
ClosedState 279 (0x40440100000002000000000000000000000000, 0x40000000000000000000000000000000821b0cda88a080080000000000000000000000)))) ∧
(((ClosedState 279 (0x2040440100000010000000000000000000000000, 0x40000000000000000000000000000000821b04d2082082080000000000000000000000) ∧
ClosedState 279 (0x80040240100018000000000000000000000000000, 0x40000000000000000000000000000020825b04d2082800000000000000000000000000)) ∧
(ClosedState 279 (0x80040040300018000000000000000000000000000, 0x40000000000000000000000000000030827b04d2182000000000000000000000000000) ∧
ClosedState 279 (0x40440100000080000000000000000000000000, 0x40000000000000000000000000000000a23b0ef2082000080000000000000000000000))) ∧
((ClosedState 279 (0x81040040300010000000000000000000000000000, 0x40000000000000000000000000000020827b04d2182000000000000000000000000000) ∧
ClosedState 279 (0x800000040440300000000080000000000000000000000, 0x40000000000000000000000000000000821b04da182000000000000000000000000000)) ∧
(ClosedState 279 (0x80040048100010000000000000000000000000000, 0x40000000000000000000000000000020827b06d2282000000000000000000000000000) ∧
ClosedState 279 (0x440040100110000000000000000000000000000, 0x40000000000000000000000000000820825b04d2082000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 146
(b 149
(b 196
(k 0xea5e9165b91e4bc2ceb0abc7d3185bccb107d4b94a41a5e4788f9ec8f25d0f6f9623cca52f4ad2448fa1687b7d1701)
(b 156
(k 0x42cfd3ac594eb29c251b45d11)
(b 184
(k 0x1d4a544cf6614bcb110942c9776a2e0b735b7c7d809633d0ed6fa5e0a57fdd4b15451b4250b4bcc2071808fa7eb7d2ec7)
(k 0x61030a95be56a13013ad0b21605f5b8e241b7c8780a22899622023598612798536430143d1b3955d42d11071808ee47c251725))))
(b 114
(b 85
(k 0x1372354b43c4d2b489194a70e9485ea7f95a999da245be979ce899d44f5f689a5281a027a86fa44f58f8ff29d2f3d4df25c6b1e66695)
(k 0x91122468f62664d1ad2adf384234d60e2913aa5a5395a329121e4eb1b4df2b4ff29c1d47e44a452a8b))
(b 104
(k 0x47897296429790e6101c54b013cc956388708738906a53f5091acb713e35a562adf1d247a126f9e61f97a4a8ee70a2c4493e0e284b1d0e4a916479c2b1)
(b 94
(b 113
(k 0x2667b0911ec712b8c23acb422f159e9162666143c4d22475969d2e7)
(k 0x85a5e7a9fea508fa9d4a4a9228b8ea7d27a294308b646c065a5b8ea4541b495268f6348ae46899a5c8d43d0b184713ac058edf06510b96984e12dd4a4484cd2a169e648c04ea8b))
(k 0x1171ed2f116388f2488daa525a439161848722ca71d48d0ee91224f6b1)))))
(b 156
(b 113
(k 0x43c9f1dce9204a31bc3e4f2749ea8f07b48916388de0a4e91c47947820a3c8106f409c5467540c7a8e26e8a51e52b43cf67488793d294ac793a51e61889d444323cab51a2495)
(b 169
(b 95
(b 111
(k 0x398fa3aacca503b9d49a4492ed7)
(k 0x485294ac974bd173ec0eaff99a42449210754686a528cb331dd5f2f48985a8cd904bbfd128ba543aa6274abe9ea4a6e8999126ecc571798225e6974a4d91d642f5))
(b 149
(k 0x1f5ea32985172dc1f5eaa50aa12f2144d297a98e8ba8451a668594263a262630d4f527494ff46d134a4d97aa24468fa459464ba56ad)
(b 167
(k 0x1334a51b45d134f4a29126ec94284aa56846994531dc8f3092a11a552cc8f28d130d1d6448759e489ac95a6ca5225ea523d293088923cdd04d6e91259d64d94a52f21)
(k 0x4ad1a6199a0656852ca4a344c2c3a6665191265a56ff2543896e196a34a97a50865a8cbd448a1a8cc21255aeb))))
(b 149
(b 85
(k 0x10f3ccff42c4bcff85a26ad31c16529cbe1a92a5288a7a2b30d42c85b651146e42f5)
(k 0x1457ac343ae1a7e89bbf4f32b4ac9068dbd4c3213fc29a827ea567fc4c46dea5190638a5a14b213f5093cc913581dc85091c50f3a80edeb214b5094ad1217c75284891c55a8b))
(b 129
(k 0x206891bca7424791850d0615195a4abfc7d12d379123ea1a10d2854661224754a6430b0a2becfa0757dc3d1b9ea228688b43cad435113aca721674a228698642f5)
(b 179
(k 0x12f49c9145ceb4f40ee913a9d630a2c518c2b712f7aa2e1ea53accdd23cea7d44c23e5e9096e868308a70d0833791e752dd46a5)
(b 159
(k 0x212ff1277dcbc3ac5c424e97f879c4deaa5)
(k 0x1333d4ea242f52243ed2253ccd2a8b07fccd2a16f334344aa367515c897a9f4eb04ac452f44cfa11a6f7589fa3689c452f4a4308ea5b94a0ea7d4ac85eadd)))))))
(b 111
(b 129
(b 196
(k 0x224f24bc2c6122c6d0875294e4b88945936eb1f41852e528fa3690b404973acf745b5c1de061f61684a262029722cf73ed093a89b2f49f036418a697136778683964b01424fb4350edf)
(b 166
(k 0x29a9742d2f3d45b29c611b5311f428e4a759bec7030a0dea3685f25c9b7594e09725a0c7731c7d26dbf0d)
(k 0x1ea793fd0d22c43916a70de3e936459ee86b5c4c516899ee63a7a0d69728ca12248b3a93d4946d22d0e2252f2a27ca5697d54974848b1f24f9464b93646d212987145d061aeb)))
(b 149
(b 81
(b 196
(k 0x309c4a5224a11b47d0ee59a44458be101248fc5f455365992297)
(k 0x1153fcf74348b4244be129085344d218abf43e68a89a1290bac7d09b3894a9f92212e716f84da42fd7c8fb4109b8ba1226e2a75a169a851cc46d20e1af3))
(b 105
(k 0x22c4be5a406167c9ea5128c22e5a418fc309164d94675a1c1cc8b2f906116413790f0d)
(k 0x25b0b22c34873f442cfd2092d4f52f95bac96a1a9890e3f5228bbe44b50b1cc798b848cb46b1cc797c90e7d)))
(b 104
(k 0x25c298c221aeb1843f379169b061178da328ae45a1c1be37a1d364198e3586b458435069f22de61bc8b0909061b0b136f93746b225d6a5)
(k 0x42cff0954b8da2e94a48b742465a0fa4896c9714e1a7e815cfa29a4516398d612e835043b12d4893e5b1ac0fde635a2d2ab3))))
(b 161
(b 76
(b 129
(k 0xde830bd308da45a1c80882389be84a0696a3430a061549b294a34c6268920418642929e6848f32f53d1d626a1)
(b 149
(k 0x51c4cf528428e423890222d42b71b428516379f222cf97a8486db013d53d444fd425968d0de7ca266ca7a7b8f918682a5)
(k 0x469e43d51a38892dd22cb71ea5b9421f23c8b4bd1246d37d0f3752ab304f517013f51f44d5d5f4f7749ca6ea8a79a6284a221163c902b70971bdf26fa543d4de309be8d3964aa3)))
(b 91
(b 113
(k 0x3e42920471043c34864d9e6a3374c30a8c352d859ba11a7b3745328caa8ae717c821c358703)
(b 169
(k 0x2aa8c11b519854a9594343256528ba4a8f2728ea6bc4c4b60228cb725656cb07b5e9ca51a1628ca53952d2dc953cc0c0aad72cca3aaaae5b420caa97c34a531de6f5)
(k 0xf586b5cc310d6b89b23c7b4b501286c3374c32140c28c611ed4a3791e799664a8da6e83cd470d43c6f0552f61a2b855968de7998587130b328c8f0d880b5ce92cca3424ae1ae974bde68b)))
(b 196
(k 0xe2658f70144d0b2cca109b1d90250a2628e9b2349731e82d729c42d6250a36a198ec3)
(b 166
(k 0x25d6d1ec3d9ee0df013d48f92a6c3e536479d2c71be89a5e22653a8e3e5889095616284f54c55731df24851b4bdae1eab144c971b48337cc746d870d)
(b 206
(k 0x1f22f51c3486b230137cc7037c4d1b37e1a6392e7b917513a425c2f518f6599d32106fc0536dd)
(k 0x51c94f73ece908b37c71809ee6ca629a9f67484d8e301364147512091323e121bea351cc738a370d3a487694844691e9e9624390210921a8c8f6392a509160d7a29d2413e49516271284813753755))))))
(b 166
(b 81
(b 179
(k 0x25efaa6c85351315058e74a264ba1f152b22792e3c8d6aa89163a632d2a2418c2535d2989625cd2155cc320dea63858904a10b13b954484aa8110620a6644a372f06f25a5d470d)
(b 167
(k 0x186b13e5351464794e1ce80d34d730cdd4bc94fb242979454fd35544fb8f9622b32f1f4974851b6b89bb7c7d2c44a8832f46d8612e99a6f6546cab906b9a372f31df30d)
(b 155
(k 0x8a92f58cf986a268b92ea337428e1b0f4b48b8999ec9b37521a6a1e89a3e136d723c979684143d17107410418fcbe1b010c397a2a12a6f7da82c7)
(k 0x7c98ea330ca743c09780d364297a2629a917c96287986ff21e4365e4ba82589f2969413fd154d50d4b41232d8da867ecbe02d7))))
(b 179
(k 0x4365ea52dc5506186a5ac31fa7492f28ce94ae1a63be44b50d97902b1)
(k 0x8f8096661830c6df2ff0f992a6a28d0197962d731c3e69a9a85991f4d31cb1929f6404294b197b5c953ecb325c25e6215751cc65e63be61af5)))
(k 0x4acbcff1549142c85be52d12d44c6f4bc8b2466e2030d4b42a96f2b7c98ed7202559227a916869d215d1e6392a0c22d10d439548140d4631cf94048f204e740e5ab1)))))),
(b 102
(b 119
(b 169
(b 176
(b 207
(k 0x1563e75a5681b0cfd37cad1d4b74542435d454c13d91e818609a58edb1ea07b41304f54ec853d9f62528f4588ac0ddecd)
(k 0x23447d1a83b0485254752b431cea46a0e9b95ad72968db0c2367b749828aa4a9e9eacd24294a9a4852963a829283dd0529868575bf2948516db))
(b 166
(k 0x373dd0919d59505453a4fb0c16f9ae335de9192e226db7dc5437d5f535b65ba5e689de4bd2b46dae61a870d)
(b 206
(k 0x21d431be0a68d30543869167b91b50ddefd07f16e4a90bac1139db662a7b9d67d91644d3747d394cd2b77a4acd)
(k 0x9e9ecc74340dd29549f619b293ed0d7790d1257599a3362aef06bbf6bec72191755094c351550dfa6193a252ef35cf566884bddd67f))))
(b 175
(b 141
(b 207
(k 0x29e5bc151b1342f8412b60a3ca14990eb8d9ea214eb3ed3d4748b8293265)
(k 0x1150f3549d63dc7441c8279932ef22c36dbe779d72d10aaba36329b67a9d611d77bad324a4df4745060e176aeef3d4da47cef4bd3d10e77bacf54760b5f))
(b 153
(k 0x8aa7694b7d1d4b4fb48ceb22c8fa3a75a467f9f67a9ae45bcca0a3a94a5a8a95f3fcb7a191705)
(k 0x41c68815656994689a7fa0a1de875bbac651b51f132828ca89a0e368aa05b43d0523132eb132f312baba27054ab5c851da759a2a19fe73916c3)))
(b 163
(k 0x10d6db051f274b73f484a1a62b5cdf3fc46dee7fa0e9292d4f61244d5f77bac4b5136fa367fa0e8489dc7d4b46c6da3e9fc4d2f3fd07a88a8b054b46d093fd0728e6af3)
(b 187
(b 161
(b 125
(k 0x4251f35ca35448f3bcfb4f41ed420b72d50d1eb6a6a9e94629c14518b66b89663a3e2267547ddef3)
(k 0x26b1f5443cadc9d39d3d0899d4d29590e5bb5c2a8ff44d329e86397c2d12ca11560a45b0c1d2873cc8b5469a5490528d518e83ce0ae93ed5196850c167acd))
(k 0xea89bbe0e1d51f3ecf3264b7234f53fcad195bec1023657050f33abf4b739e6e16182bbce783b5c3ce3e415ea92a7a13d82a3af5454f39b9fa116ff474df4b60ecd226669e686a5a7b98a7d9cec3))
(k 0x41cd70f58390a89b34c530c336864ca567ebace70f33fca12ddbe1bf052b4f36b98a1eadf41cfd6691550cad04b6f8a64cbcdb62127f4b4c713289bcc14d8a6088b256a19ed3d3bd4257c15d733)))))
(b 117
(b 164
(b 155
(k 0x47c6cf32b4952142d9ae8f90e47c0c6ba0af910a4cabf0f)
(k 0x16d0aeb1e40f28541d2b66a668da1e08781a64f341d1f46c7d75b14a13f4a730443c7d3e47f619fa79a5e62841c950f66bb41fe95819da82a5e8d897a0b1b75875c15f2d5))
(b 149
(k 0x1034dbdd1d3f52137cf906faad53150df3f5da7198a8d9ee979f30d045682b291edf868df2663af30f386a6b05)
(k 0x37c75982829fa37ceb1d7056abe4db3144250546dd6919d2799fe7c9b605b4cbad293e4ff315dac3)))
(b 131
k0
(b 125
(b 111
(b 164
(k 0x10776b0cdf334d70de669be969d64cc3c454b6b29d6f9)
(b 149
(k 0x994252b485253e50744cfd31c518a69a9e7051fb1503ac3dea1d53576a2a37de67ca0b0d)
(k 0x4c9fadf05b8690d22d1b4ca0a7a9d61f682cecf73ad46f908696df22a32327a84bac86ca4a312d2d946fb76a2ac3)))
(b 169
(k 0x24c1b64cb7e0a769a245505435fa49d7c8290a144f5344f62d82c9ec6716d3343)
(k 0x21e8fb7cf5344853b444ced4c851badbe147134550f669ea1ed33284fd3d60aef07b7ba1a8a877ce515285fa3d4a14553582b5ce3)))
(b 111
(b 129
(b 143
(k 0x1237c9ce76a0e6d1dad71054bcdb8d897badf26b9f414c5a57946458519e4850a677a527f4b4fb0f)
(k 0x3cceae714eed3e4cd1034ca2684a0e719ee799ced74140fb09438fb424a31f689cf4d73cc1f61e89a86ef76a0a1326d25c8b2143e946248b74329e06eb))
(b 157
k0
(b 141
(k 0x7da651d4bd054a4f50a787a0a8aa0e75836a64f541d3b4bc4ca1479246067cbbc474da82881a14954c836bbcf354881c75b6d7)
(k 0x36ca528c8513d3bc674a88536cfaf910d769fa83a261fb09117055450d1f5f21d4852bc899ce6da0e36d071d4a6429f61ed7))))
(k 0xa19ce50bacd93fd03414494f7425d64b5e694a1a0a6870a33e8aa7b12c5b82b44cd))))))
(b 95
(b 200
(k 0xd7689be66a546092a6dbd4e7186839fe18aa96bc6c3ccc16d816e5aad315ae4348b2a48f28d9aed0c335e468da266f9ea25658b5de6089a14b70166835d6ea92ad8ae3)
(b 214
(b 141
(b 169
(k 0x256d544dded73ec25690bb5155bbfcd910d9d952988872b5de7d851bbcc115cad2bcd789ae443552909820ae6bc3513568f64994af5)
(b 175
(k 0x2b48f28c1fe715b95aef3d421daa10f334bd6e6d95e2c49555cd92145892a42cbcdb56b5c8698ac30ad1ad2e45946142ef4f52d434b1438f60f34bcc4db4b5153ed52b9)
(k 0x1bf13485073a447626e30f5869fe8389b94b0d41cad77bb4c3)))
(b 131
(k 0x2a4bd39ca738cab1036b8c271876a0281b5cb90875c9af076f8fab7)
(b 166
(k 0x37df2819a2609eadb3bce738c7c952839824995e52962236f93b448e029592b869fe8eb7d6ed720673a266d9fe719f244da2c3)
(k 0x23ae32e4b7304f537cd5058c0dde86a2a7184556e977c95ed7097b9d867698223673bedc621a89bb50710e4b8ee3792645c0daf2d))))
(b 141
(b 157
k0
(b 169
(k 0x254ed23dfe7eadc15a859d9fa958ad28d2b275de575137d982256a944dfe16f034ae0ab90ef4349d414fb30572f5)
(k 0xdf3f4a13d42dcb11c5de043c1c7a979945515a853fc5690e258f2b11465490a588f645b6d720ad43bbd87030715b95656982ed)))
(b 157
(k 0x56a145bb150736ca51c4b13e4e730cf3)
(k 0xdf7fb14c12b4b9274b130c6fa0a4a9fe4e9a261a36609dadb10a5c95a688ad6194a7e835a148f36cfd4ecf33ed233b4c35b8116ad82a8ca12e4b1294c32dd82f9)))))
(b 88
(b 200
(k 0x55b0435cfe829d671ab4c32bc609861ba619af05569ce769c68b314f3076a14db38e0220aab3cdae62868af5870d035d326fa1a88bb4d541c6bbd4e939cfb56880932ad2ecb77598ac7)
(b 129
(k 0xef66bb505344e71466d99a4e9ce10f82cf4c739dd679abce3081bbdd6b730428d0536d8297a06668126064299a2d10ab7146c1759c6ad)
(b 159
k0
(b 125
(k 0x22d5a3d9b67a8e2f938cb729c2ae0a56b74829261a2f9354eb3355650bbc3596e529d62c9de7a94299082bbdbe1ac5931ce322d5a5094ea3)
(k 0x264c50ef4a956578f904b0b50a539eaef4355a5d9424cb349d081a64df77877bacdf374a70ef759c681a467fa1e404ef82a15aa132ef3b48538d15629b6b7)))))
(b 181
(k 0x10107d519324592a6e854a1cab22daead294af022d2d80d4cf544dbeb11beb7047a2d626e96e5694e55829aac932b5ae35d3d0ee47a2c3551f1791ec745546c1075abdda6897a5b962c3)
(b 163
(k 0x152d73050738cdd30ca3202404a347c8f265826a9a25b85b28cc12dd865492d22ca94454124daeeb14654956c51015b93261946cd0f5479ce152d722ccd264d14960261946f3)
(b 157
(k 0x47ceb040546d72a54358b551b29cdd3d4e730c12383ac5ae8a9ba8da2673986ad06d35602619eacd1335b9465588f90a9323cc30f33b91e55a8d62c5)
(b 187
(k 0x4cb7ccd2dc5bb14ad344e71055198a0a186bd5073a41e6a33395247bad15669a273ae46685cabcad08fc14f35ca8dd66db0c083c14f35193289bacdf5c96e529ea559fed7)
(k 0x1d689b34d51ead748cc339c7f9ae669aa3fcfb6f82a572cd304ff7a9b67383cd471d2acaf1728b2a4c723dd733))))))))⟩,
⟨(b 149
(b 116
(b 192
(b 174
(k 0x1025c8ca50912df1c421ce24b9062ba2c4495a4294a6f2461f8c64252d1b5411c4653fd0e246833acf909b9694aa2a42798a2891d6529c4de99)
(k 0x9942c712569c845b4e121fa433d08b3e61272ca50d))
(b 203
(k 0x43ae48500bcb50210e81848869bd067ca641025f459063aa8446d4a419922948796842aae121cc871bc75295f28924e8b9d63a8a65288a27a9d3ac454c83aaac856484265a3b5152121cff435f271)
(b 60
(k 0x9092f84bdce504594e7a4dd21425924298e4392a6fc34f3)
(b 49
(k 0x5f27d9245c252104f8df3964a430d3fc4d65685939424f93246f31d454840eac76f902379aa45cb6026c9fe25adf1bc4aaae9c8de531c41c53e4ab261b67)
(k 0x9fce602f74851742cf93649ea6a959b3090897ca461933738a824a9e70d)))))
(b 146
(b 184
(k 0x25d229b4bc6b31d0b085204899ea5a5f94256937284892b5364dd2d3fd012fcf963b7c0e287359367293e1ace57c92a990be2d98e9a8962365717d274b4f9254974893ec9)
(b 196
(k 0x102f12fc9125cc95f438c2d1b10e8592e10e4d92ef93a99245cec1ca99809ee939228d9e68ba2284c94264919e9ca2991e64a1277)
(k 0x15a88b24df05f45a1679845b234d12bc390e4fcf53584bdc31e02848954c8e2075c270ebf244953951725)))
(b 111
(b 196
(k 0x9922a6fa86859d52508b2ea0c3e4993693a649164292ae5097929924585b0ad0b34497214ee91)
(b 166
(k 0x93c951527d0b1be4ac3483)
(k 0x86a641bce24f9062f85f2549121d2528c8317d548b2127c8f98aa4e4a5454e5098695c93a4a216f98aa127e9ac24e9942ce23a899419226f86383e259cc552446b4a92742d0128715435f341)))
(b 166
(k 0x3ac349b4bc8912d49483454d686a64a908dc354696839d04974a9ea1233544b7c20e1a928d649c914d51237c91122951c4ea8b)
(b 161
(k 0x5046a94275204bf4ac8b26408380a64f9928a0c6cf949d032561a7b8325cb0d445672950342e5a8942424e99929ee848508e2998587ba5b114241274cd4cf992c057e6b)
(k 0x38ae4df21244518d64b5b6c90a178922f906b7c90a3a92a6d86db247748a0689))))))
(b 143
(b 116
(b 134
(k 0x99142418e23c8fa48cb49f20e568ca389ea1328122e2e1427d87bdc205424c8de968318e27d4f875bd4ad45c3421a3543ce63c902418d645a5a95)
(k 0x2b4a549c4092a4590e204871f49910e29a567a25c951f652b943c3e88720cf725532299bedd))
(b 111
(b 134
(k 0x255332644b60e328fb0b2140e6953a61a16e5a848ee9f12a4649503eccc6b2d83a6e91)
(k 0x1068b2149106541cdf4de16999d64292245a8c255be4b902439463e916b910687a16758a3164911c28aa0d0b8b839a7d2a99))
(b 101
(k 0x28c51cf48f4b50d26c1c5ba0aa71859224a9728b0657890a2ca1e21ee922d154352d939d6991a620c4b2a50d94907164eb27cda20cf14348b518953c522c9)
(b 76
(k 0x2cc4a546f11647d4649110f41916dd21e0fb3d4b525535418b8b248a6e8390b0b0a3264b28c9929389ea64a32ccc9789160fb072153725522d30e96e859c9c2668692b752d1f674b2506eb)
(k 0xa340c2c7d2641468b329723e992f11c48ba6e839fa91)))))
(b 135
(b 169
(b 116
(k 0x7da5a9f22cf7044c6d2e368f24586d1c4751f4202872c95d22b9)
(b 161
(k 0x11e3c8b71927d0b2fcab20c224923893e4192af5116569064a8fa0927d0f479059248f3193aa8c95a3e84a2290a5a25c8927c8b26c7d1c496a9a7a94a3c8e23ea3e326d)
(b 111
(k 0x216a33d52f2328b9fe7a9b43a81b53e8922c7d8c8971f616b90573ba16518da6e92a2e83d61b1942d9291)
(k 0x465472f12f9c9d2ff04ba24a38ca4294bd5410a3979ea87c2c0da8f1e52945c9f8c8a3859ea9386fa8d0b3d517124ff1126d3a846682df26eff3ec4e66e8dc2d1748b4cfd))))
(b 134
(b 116
(k 0x212a109f569ea3c92213e7d246130d20c275079d9227da2e1c47d20e1f2d)
(b 161
(k 0x13925511424f71219ea129aba42129f8c9563693a2ba170d075248da4f84f6326b41a172d)
(k 0x71519d296a0e4a83a9ad1742ca94361e9d10b9b9169393a4892a25a91194a1274958381d65a8ca5c918bab4359124a93a45849cd73d5750710b45cb4953a8454af071c55d1b49547d22d3)))
(b 155
(k 0x9122421ee1859d483254698d63aa16b32b4dd085c5d376995a838859d4497592a8fa8cb522e488fa569121153aa032d202b528e0e28dd60dd8b9d4891ad2ab9)
(b 92
(b 119
(k 0x16b17225072b445ce23ea5a753a4375ea9509528c7d3a96aeb)
(k 0x7a8927d9d4910389d5d690a8c1d2ff69a1e7987575acc4652e4d483385d688922dd0489d4fa5095a4e8ad0a33a9fe9d1e49138c2cb5))
(b 85
(k 0x2cc913cce12b4dd21e568f30b0d3979fe70ae4b504947a1612e755c93e27c831ac2a838924839e92aa5a5e755196aeb)
(k 0xeb35b750d21e4a95a0e2751ad2f75a8cf34b4b5075c36423ae5a224714bd6ab9))))))
(b 147
(b 161
(b 169
(k 0xa327cf52b41470d404eb2707124afc5161aa69ea92a423d602b505ccf52d8ba4a5087d23cc94adea1d24e9c4ad2e54719)
(b 134
(k 0x1ef3d2324a96a2fa42224ad1c47d8d8af0d07515e1b0920c4292a4c9061c47720ca12aa025585c9d49f20cfb2d)
(k 0x16af7424b322e4c909464fa59cf42e5165194228cb9434fb1f045ba70e41a1a9696a7295690886a5ae51ac55e5ab54253301)))
(b 116
(k 0x993c4ff48425b179487f9be7a80ae42462e7f88bab4ff4050a7a880bed3948572f93743944592a48907171e501969ea7f84ac5c993fc891e4f52461ac9)
(b 146
(b 169
(k 0xe256c5d3b1198b896c5d09465e2b91d2f53fc06b8ca6f157f97210af18b9ea91)
(k 0x9145c3ecf19eae4f543c1c5e27f94684a668b09ec5e324a85c9226b275e2459ca991191acf112c919e891458489171796952c9))
(b 111
(k 0x1ca4ec8cf53744c84652a412447d5c8aa6e88ab9483265093749142bfc7da2a7285ca7d192149110a488be87cb5926ec5c2e5fe7a81e4e642c662e3fcfb3f52d36522f9)
(k 0x9125e9184cc8cb93f5fe7a851c6495375158b8990e53c6467a9c4a1878f5172434b97f936508869bc9b7ac64d93f5f29d)))))
(b 153
(b 116
(k 0x1254fc3b0874c992459232d2244e93244843cb4fb22522f90c9869f29ea0243a54dd)
(k 0x4a9bcdf3e43893a969327c9130b12d4e8e24abc4428e2369321f30d4e9129f1f21932d13a38be495699fa4c89697c27616f92555a7991612d7ea32c94bcdf1169502bc655a7ebe51291))
(b 116
(k 0x4abe50b43ca13d412b0d29a3284a4a3e6027dae4dd)
(k 0x47cb50943ceb14659a067fa1e858952650112ab328da628cf9254b31b4dd759ac8ba3e87a169685c946f94248543d0b70884c5d1f146954b5a61174aae48542dd675))))))),
(b 199
(b 97
(b 166
(b 155
(b 192
(b 173
(k 0x186a72bc309327588b448ea40adcb10cd4890640932a50c14f8c136ceab90825c94abf)
(k 0x25e579b65c9129bd94dd19695bac6099b132fc44ecab88db42513af9f644d1d2dcb1a18f55f90d475773dcbf3ee6b1f))
(b 167
(k 0x374913f49f2fce145d093bc2d4c36b97e2bd9a608bf36e3f0d)
(b 142
(k 0xa57fa5a7ea4678a2e8686f57adc27d6e529e251962c114abf13e9aa5e609d6475357f89f2663e8997eb9)
(b 122
(k 0x5c9f630aa29f1727f89920e3f3509abde027fa3e89bc43ad015c96e7e9fe669f60b93a8de2a4bcd747e1b43)
(b 197
(k 0xf145ca32fcff3349135c26b1d30a2a8687fc7cfd4352226b0d3c5ae7d87f22cdd3aca507578a3e86ae48aa1aaf5185c95ed1204911d4a52fe2eb7)
(k 0x15f0d3fd093ad2323a9a9c2869df1f2ca139d66e95f17))))))
(b 143
(b 161
(k 0x9f4c9963aae427d6b4ca0e90a26a18cd4651395ab4f129623af145cf7495326599a3ec8b484cd41e56b7037c655a3a9e2a7)
(b 165
(k 0x3aaf5729933c7b16aaf33507)
(k 0x8bcbcb72252b35c36d5a66aae6e97e3d9126bbd4c148c2bd225c94e27cb91d5434c89144cc14492122d4b4bd135fbfc57a56668d27b8f65c90d36cc316ac12e4cb4494f07)))
(b 135
(k 0x5cb6d170744c495068c88faf626eb)
(k 0x1193c45527ca51123c48b3044b244a32d49f5cb5ccd1febf30c4bc732d4c32dca56d8759bab712b589225696a5293eb96b97e030a0d324897eaf1ed1d304a5a9446612eb66bd4a7))))
(b 154
(b 161
(k 0x284d72b4b544cdb0fd6d8ea78982509beb91f4af29c84a0e43883cfc41e2e7d35d133fd5a06b4595e830fe438966fad4755bb44445092be6a83888c0453c1ca12be32cb)
(b 171
(k 0x8c9e26fb54db3fcbf32c1855a16af75c99697857ae6260b79abddbe1aab5465112bd62d7)
(k 0x4adae6da46f544ccb2fcf73fc919ae78a266896e60986809fe5f9173c5093bcff6f9b63552330d0935cdb3bd074446bc65eab50ea7a87fc44a1c1cb92dda25397e659e2e1)))
(b 160
(b 147
(b 161
(k 0x4f4fe9f4052144c1ae4247d1380b940fe2f80a3a1ad4b484611fccd2c51d84a0e53bc43f96e3b94e568f64d8ad5bcb71fb5d45866add3e2dc8f27d5f19)
(k 0x11d7abc507589fca72dc153076085cd3c689ea6094e1851d58c250778b4cad1823051d48de23a93e5f8c1688f14750708b58c650d7aa26cd))
(b 161
(k 0x233094c95af51e289ae4a70fd3a8d644a12539014cb2c2653e5095a1e284a652b405191d56e53884addead1)
(k 0x1caad44c7e890a32ab9228f992af474c111d5f9e2f77aa26cd021a9157bd52b6698660a2e91a325ca2621269a268aa46af1fd1929de26db44cb)))
(b 161
(k 0x2829f4051119ca124c28526f120c6b2d519050adcf16f9ea6b9525794a8983fa7cd75c95a5389adcc29e5af147519494836a88b2e48b9327f8ce9eadd1329da309)
(k 0x1ae789a27dad4ef3fcdb45486a428a9de7a95a6da327894e5fbf421277bc5aa2fc7b4b4d511558bc489294ef6f95a126f72bcb515e7ba3a5ac25eacd)))))
(b 166
(b 141
(b 167
(k 0x2445f82bc75726530c2457257ac44351647833a2caf4889e09f25419324fa941f56e74a3a4ca2e95a02eb)
(k 0x4963a8b9d67e93e8cadd133c54317222eb7214c1294b13acf16fb3c789ae4d4eb22c8927da307))
(b 149
(b 155
(k 0xcb2ae67a4a91a12a390d33e2e8a8cf85adcf114a14b3747d572fe1af5)
(k 0x2dc42d6e651f51710b96c1c85a727e8689170b3f60e5fa4a052984c3b29730d4d4fd7ac84cf20ea5922a182dd9e7a97a40ab6163aa3e0c290addfa739e2b1))
(b 155
(k 0x1eaa58f94ec11627887f4d51f4247d4ac95c2cf1759fa1fc3a8be1d572269ba57ce4eb8b9eab7)
(k 0xc15896e5c9970747c9944c41da2f13f44f8265ea67c2d2541ce76194e5c899078a66028ca0eb729da289822e270711990af42971745add96eb))))
(b 154
(b 161
(b 117
(b 85
(k 0x10141ccb4ad111d4df19677c2cf1)
(k 0x32cfd37cb53c416a6945932438d73d4b1448589a45537c993f8fd3adbc42d16438c27e9326f8ea216c9264df3f9635716285a42b39728b986689327894e28c8b19c7548596197253f5be4d))
(k 0x11965ab424aad60bd4b910b2c5aecf0c3439ae78abc2c586a7))
(b 149
(k 0xef05bad616899c257a46789bef74451908ec2d6a22c1170b5894a3eab4a918cc324e3215b071f5c2f520e08b7ba22b764a266f867bdd073a90a778f54b48b444ef2bd62fd)
(k 0x1eab50b77a9ce809de659bf170b57ba42609fa659aa61963071013d4b15a9ce07f42e032d45d196aa0e619c2f1)))
(b 160
(b 141
(k 0x75add1327cd145cf10b1789de8385cbc62e45da24f8a695e80a5690bc49f0fe5696e5793f1975b54bf0a55b827ae475a2caf78a1a30d7e3ace14f819d728b18d592dc2ddd69f2be32f5)
(b 161
(b 147
(k 0x85984d63fa34ad32c3c521074c2b72025296e95a3e4f90956632838f1294b7909f5130789fc7ea29de1e27f19e32b1)
(k 0x50c466167ea12b73c4c110b46521395970716e10b35bc5074ad1d27c2dc9927e171947d86f5))
(k 0x1e269bd4e741cad3f4cb0998b85b99426e6184a1642a0ed3345e246a3ed5)))
(b 141
(k 0x1e27ebbd0745c26b018aa428fa268ba4a86a3a77b7d1123a83a227e8ce4f85bb7d1d13580b54ad84bac16b0d2fad29a8d688a3249878b051114a4897e2b9070d0b57593e33c7612f5)
(b 161
(k 0xf5354d10d55ba9660a65131aa859e24995a619ea6096ab10abc95355b9e252b7c3a9ae589e206bab98499224835b8613d4f142d86106ad24cb527d8321)
(k 0x11990b5cdf30d1d3dc80bc4fb3bce704de2ad76f91a42a264ca0efd)))))))
(b 166
(b 190
(k 0x2ddbf25344d71865bc2d133f417ad13e9628b9fa66c1c17e85c351f3f5ae21a8366bd4f1)
(b 100
(k 0x14b569ead726422eb542d6edf3c50744c37d6e2fdea42962cd)
(b 91
(k 0xb7858b17aa4a8cb5c992fccb344e730c42dbe5e9eaeb44d071077ea2627deacd)
(k 0x1a285bac4960285b7c8ba1a85bd4e73c417ef5669d68596217f1f3d4eb15b669fa7a96275c5c5bc2cf16fa0e08bbf50b6fadd432570744c4759a6b96275bd4a757))))
(b 160
(b 147
(k 0x2c4ad058c85e28b93289a8ad3224464999e916067469966b34ca72fcad908fe4481fd3319515213c562eb22e7a962a091768821c9fa2ae42b4fe4fc65d6cd)
(k 0x2327d659a2eb334c144ce7046642cb515d673c1cbf3c4609093c51d4845c9d6bf4351f2259a839cef5))
(b 190
(k 0x2fd1d9aaac346b24cfd4b50b34488bc5193dc1aa67849ee7a997475592f602356167ea32eb)
(k 0x7aad439cd13567a30d3221678b5562eb44cfd0fd3c65a41d0b3c5d6df083ad5be8ba267b9fa4d51d13286ad5ea78b343f4f16682256efd1457e9e2cd6f9cf15)))))⟩⟩,
⟨⟨(b 123
(b 89
(b 197
(k 0x113454b318430a4ab7a7f010dfaba2a81c3c40522878c29fa244c8d64890e69843a646fa070f2465a6528c9492d494512444b28e02204912262a95)
(b 192
(b 97
(k 0x48cd70128d291325ab7c910e24896a178319c4d640bfc8f)
(b 104
(k 0x459943b28424512f90553b8c63589e258de71)
(k 0xf972a165e8a99ac8116c8f1f5af0f116378be478b64da8e09725c348b3949e5a8729d56d2dcb54f54d35c04a39d61b5016ba127fa16404914182acb532d3)))
(b 182
(k 0x709c435d4669a1687cfc55dae8a9c30905baa8d65aa8e87be41ae2a75a4695091a5685c04c2a38d64056751da64a85f35e1f2d)
(b 147
(k 0x47d0f3c428df24ace94b6027ba12eb0953e62a84bfc3c62a41a128792b3e50d43e5ad7)
(k 0x48912a34b547254ff0d6d3123809fe8590e4092a35899698519c50324486a2a35a32252b381a1e40bfc8aa027c8e24ac8c4b66e38c2d6f39)))))
(b 95
(b 97
(k 0x1d54697)
(b 169
(k 0x359cb254455f1393abfd4722a43c2c7d3a4132613292e5a90d4941851f192166b2d4faf5)
(k 0x146714b43d5273e93251954e913210b7a9f68e519d21fe6ba167193a5e75059bd66e6f932939094b4f58591542487434750e296c9dae65)))
(b 149
(b 103
(k 0xf51e8c2c32dc6d073359d651a2a8683daad6a46cdf1f4c2650c2368871ad25398fa1eb0d28d013cd2e75)
(b 91
(k 0x226314cd671f43d4ac46cfa611b40c8813a98630cc21c52d3688d9c481141869e67ba2aa334cab5311b79a229ea129a9eef5)
(k 0xae38a8c6b2d4970da9182530c28e4e75a7e858c25538a1e7c840c2d231dd2b43c4927e849f2f507cd0e560ab1b20ea6613289fa127cbd4fa99)))
(b 167
(b 97
(k 0x24b47618f649116a323cb311f3a843ad4971ad866d)
(k 0x14512a31d495a0259a7a85bad47061196ae4ad1b4fd0955dd6990f603d154c32b4fd32348553a8ba05b30a24fa5bbe40c2eb328f91848b1acaa3a9be12139954fa07d7c916359e68498542c3))
(b 161
(k 0x1b4a1194552dc75204bd42c036cae1ac343897c8c6f8aa2097b2540e0274a641d44b809f22aa5474a361550b389f20ff30d029ea265547cf918695985121d46d30cf9508409552aa3)
(k 0x1cce2208fa408ea919031cd231d4b54a8a31b4751f4c2ff14622a65036c04a3929d4308d643946c34c96e0db254bc732d52adf))))))
(b 129
(b 99
(b 167
(b 116
(k 0x15f49569395193853543d2908da04b6359f2459064381adeeab4ace41946d1850e4b8d646d2b210279ec6b5589a93d0f09)
(b 186
(k 0x2a67b07b7ca1e359164dcf429a8b848d64dc94272f9b29469088fd8d219ea5285b84399063b8478b2a520c3d309461be8b3a8f94244120ce928caf0d)
(k 0x45a3c972229a9e63d916359d280a12831e69f05970a7235925849e70b10d90a3e88a0285a46e5)))
(b 187
(k 0xb23a96aff13540837c956a5093e78b5c3fd2a86891c94f1808c951b7c21aa321d0235a465abac918d721a448caa343d030b)
(b 160
k0
(b 97
(k 0x2226913e8881adca4f96b25434c25ebfc22cc25a90a35b5cc91061567520c85202b527e4adf0e13c48b3093e27c615a8d6d1)
(b 207
(k 0x11524a8a8d70f4252d10d7290670836cb4593e48343e22870da9f82bc34e1419e6a3)
(k 0x68c3ca342c2726f8082ccb50b27c8308172a76b543d0e1c28351c446b1ae0b5409bc8323c217032c9ca4f8082d4de93c050b10140b94833583ea054725))))))
(b 103
(b 167
(k 0x7b4e8fa0e6579a830aae32831c2359164eb9425e1a3d9ae5188cd0c7d1a4c24d9d49f)
(k 0x9693a3d91635b94095064f946d1034a8c87405062c896a0f0d1ace13e5ca4fbac435ca9a93e12b0d5562221b414b4f31ac9f3c636d7))
(b 91
(k 0x494394e64293e3a94618c8730a540d29541a164f90ed1)
(b 143
(k 0x4346b21c710811c4877aad4f11849f146748d2252812ca568f895a3e4fbd4e29d0d641aaa3190e868d23cc591a4258d243a0c63308e24f85f2949f21c7b1a41f8d252830bd4ab21c7340c356a95)
(k 0x1448da1c8328c1f85a8ea49398b5429924b94621b19384b53c41250624a175a91e4fd1cc295)))))
(b 95
(b 97
(k 0x6b4042d4e2429064f956d725c55b24b30b635a8c8f)
(b 169
(k 0x10a4eb4ce541d2554c4ce2294a1286b5c26da651a22709191aca3929d2ff0a374a4a80a7288a12f524251a327a9a6359c27ba122648734e5b0b)
(b 85
(k 0x5995e0ef5214d14b4712652728c25d6651bfc1a68f83a7238a4e9b9ea51a130b)
(b 193
(k 0x10136ca30776bb0a22b75519b6710a0b5cee92a0285cb4519fee9)
(k 0x22aa50db4c90a0ea0e22aa541e12519d24ad37345333d52347ce36f12d6b94a848ba404404d72d20d0a74869a145d36ce94494251885256529b692b5c75344929463a96a74bfce357)))))
(b 99
(b 116
(b 174
(k 0x2acb7391be7aa4275a4685c3410636849433b43c7290a97a16535be37e1e4e9ae124551f4512746d286772d2722cef71cd4d3950b3d4de4ba428492b25)
(k 0x3d5f3650f57c90e429063892a4e50d6bcf41cd2a7c90e85a1f291a66d92a35906c9))
(b 158
(k 0x929c4892148b27481202559164293b2d0553894a4e9ea7492a42c3448df285902e1)
(b 102
(k 0x12d818e25b3d4a30f57594642b8495)
(k 0x594c9215293e4972742133b80bac8ab44558ca4e90a3ea7e84a1e7cc2c37cd1274b622ce94350b274f9385ea0f3458d7254547721dae0ae5b22c2b9162dc34f31f285b854683))))
(b 103
(k 0x359a28337ce52741a4735a8ea4f8d63b9064b80926b2fcec774e89690674c1c8fa02eb3e42d61af536b241b5064ea8c4a9ca4190e459ea4b93e1014092a5f5a946d7)
(b 91
(k 0x2491e7a966418da40d0a72b7cf9274809b64a9aa819ead7)
(b 87
(k 0x42c7520c952d44956a2c94a478ea41886ad52ad710b418ea4aa8c11b32c2d464e92a5a84aad52742ca36b90ad1)
(k 0x20c85bea763bb248f42c4193e4aa8c464865a8d64e8aa43501395d68185a9470d08591a8315425016b87d1ccb5325ea0a54d546831469f08529546879eb0b09f4aad5a271)))))))),
(b 91
(b 154
(b 167
(b 125
(k 0x16ea12649d29442dfa5c932192593f4995694aa313248acc5360e919fab49d641852e4aad294b13a6328b1fe58876338c63e87f13d3216e4cc7535204db4f516b5)
(b 117
(k 0x4642456a34a56d7222eb294e13f43ae5697b2c7d)
(k 0x17e569723e93acb0b24a932469964e94adb37cd53fc5f972579c26d92a1648709119d96950b46d36c33a355a54b5c222ef2656a5f9c279a327e9d6b1)))
(b 147
(k 0x872d41af2d56bdd2b0439ef2d56c1d1f42513465013a4e70c12b4a5919ce5ba32ff0ff83a160ad859fe992443bd627fa8d826596efd)
(k 0x2fcd73fc34626859fa658ad30ccb294b16fc1ce7068bfe5e839fa659be6d9254051175abc3ccdb8583fc94fd424db42cd775a227f986b7)))
(b 166
(b 167
(b 125
(k 0x4cacc2b5b652a04b1097b6d6ab716ab2a328f880cec9920c673ac6fc7cfb929d28b1ae859728f8fd47d329f)
(k 0x11980b2cb70cb9289f1bc8b5ca4289b6cff37cb10979a52b5b8fa6897e4251f41d62659bed7))
(b 177
(k 0x12f5bb5c15efd2f46d6693e589aeb92844edb6cb30c35d72e7036e667d484b96ba261f586509964e8b924a8b3f4b34ed82146c12cc9d284c3254bd2a4af2d66ba763bd356dab59ad1)
(b 122
(k 0x1b51f39c4860289bad0b3fcb10ad6f97273b5cfd1327fa56569ae899d6254b12049906715c9951ae489a164cab5becd09f2a59a4ccd742d5a3fd86509ce7e996d1)
(k 0x90bfc44d966b99aeb2c44a95a358a6c4db6df0da589fe7597e216df2fceb66856c2dae0d25f922cd1f4254e6c3275a32f0cd2fcc130e1615b0b759b62e4db3ec9132dfab7))))
(b 147
(k 0x1b422e168c851a649f22dfa899a6c139d1f10777b343095a6094251aba7e9ea899622b523435133dd093d4da2b5a28583fa7c75157b89627ac64e50e580a3a8f9ee85d0532eb)
(k 0x28d725299aeb274d3394912c50b30c7ea16569fe66a5661a865fadce714a2033d435192555d44cd1759627e96e85af43357269a17070fd3fce104ec4cd19ebace741d96f5))))
(b 103
(b 154
(b 147
(k 0x7ac1d112dd0b40422ef76bab445d6efd)
(b 167
(k 0xfd1821e72b5b9c24ea6e8fa0e7eb44932e4bf034ad60e0e56e296c12dc7d37d5a898989f4eb5fb5ce708cab4d29597e4c9e6c3)
(k 0x10eaf92bac2d4d760972619ce68c1cf10c17ea0e5c94a589e25f9ae7b9ce61b3c3dccb6ba567e89922d0919cef3cd1141c90bf4d76897e619e2b7)))
(b 142
(b 100
(k 0x8a7522d0e4c9460fe3eb549942cfd5b9525abacbf30c1627f344872349d44cfd759ea5f9ce6f986216f737c6d3adaead1ae23ab13dd17146fd44dd6919e65f9f610eb12946d28dbecd)
(b 73
(k 0x132d11ea1ea9935c1e35321e02849ea85ac5d66896ed52fcfd30423aeb589ea6ba0e569a25fb7c2a701475097597e11d759f691ae54d4a5fa83843c1cf33acf10d55cbf455e3e83ac675bedbecd)
(b 190
(k 0x60b7cad24d19404f7049a1daa859fa4f82c5ee8eb551342cf53f40cf1d6ab34c137c5eeb)
(k 0x46ae5aa89bac10e498feeb6a982b13f413286ad4fd609aedf03aae5be7ba0e6094a8880feb180a1233946d53f5d6cd))))
(b 166
(k 0x75a2e68c84d71a22570132dd67da3ea59866097e91a166b962b73c4e704cb454b75a266ba1623ecb6f9fa7396261af4172ef66a1673c1c485d66b97260a3e899ce588af619de5297ef5)
(b 147
(b 141
(k 0x1213bd0754d4126c2ddfad1172588fe1098bae4b13c6663683fce46727d36eb)
(k 0x1e2b107a9fb3341de2429a2d342d410b18088d1095c8ca7d3c43fac6668989c9fca5234d344d36232672b4bd1b4b15154114d5ca825b9ae42eb))
(k 0x172cd090bf4bd4ecbf9cbacaf44cf11730730d0b39c16eeb30da2f5)))))
(b 154
(b 155
(k 0x1ee91b5c25b67839fe4dc56c1c612bdeeb5212eb20e969de78bf415a717fa2ef3)
(b 147
(k 0xf73d5071212c4c97ba0e77a23234652d1078c890bdcef465fe8b9d296ab47fa425bbf513)
(b 171
(k 0x16eeb44cbf3040c32122d6e5799eb3a0e89b44b1)
(b 123
(k 0x44dea4bd133f9923a95aeb2d49d2c4f1)
(k 0x464b9264eb15a404404ea9956dd64e9866096e349ee799b683b2c0f559985866099608cc4cf36b96ef53fd17569b63d4b7445d60ad8cbd44acc2ff48c750b7419fe899965c8eaeb4cb44f1)))))
(b 166
(b 155
(b 199
(k 0x1ccbd34586af24a4c97ea52c4c13accb03aa65b6132a31fd82589ea6b9e2b9)
(k 0x2e50d455493acf71258aa3e6babc35d7256a5e709ee7a9de1df135e8d1294cd304b12fccb2b4cb5710d2f65e9c9d68f9ea2e4f50997fa3eaf434f73ae4b210eb5697a9b))
(b 143
(k 0x1e2839b42dd9a34895add333d465484cb4c8b75fbacfd0592dd2130c9d9583791639ab44d1acb53c5323fd7e7eabc7e8653c4ff304fd4ca262f5252fcfd90a0eb9)
(k 0x7a9cd32909aeb911f3d54720dd65b9826ba0e7eb2ccd)))
(b 142
(b 161
(k 0x13358bc4a530a6452cfa7fa42889fa7db44df44cf50993dcfd6a8494da993d4ef06d1f532fb1f6fd68ab421e421defd354b76883fa7c212df608fa752d532b9)
(k 0xef274cd3fcd736cb92b406138adc8141cad6692699932153409225aa968cac5e289a2e5c9a2d50b16a95a619a25fbd412d56c1dde7f97e8f8f65794a5c9eadf05ab05aa182df3d5725f9eefd))
(b 147
(b 161
(k 0x4042f2b5212c5130309730978a2686b4c84a42a0a3a5199a899ac2e5e2568b72e49b2b45b9dcb14ca267f051b44f52656e2bc9f1dd72185621eb3d4cd5b19)
(k 0x78a05626897256bf43f5627a8b14752345c7d41de256a26d3060adcb17e92289a0ecd))
(k 0x12f7599afd03aa657a6db2c06b3489cff12f51bf56e1464fbacc136cf15c8da0f14ccbcbf578f6d1186689fa16e56b44b9305d6f5)))))))⟩,
⟨(b 91
(b 149
(b 113
(b 116
(k 0x4a9fc0113c7315a5989e1eaa126cce0f7a59b67aa6cde25b4f3ad0e410675692a5989e2f90edd)
(k 0x15a573840ce57569c30b10419c691cc4b5691e70c64fd0f56f86f22c7321c671dd5a7ea440eea9569fa2b9b6e5))
(b 155
(k 0x4fab47b4f0f33869eaba94fd0e17fa542b53e48a5a4a9ea8e94f21cf52556b071654351b4c5e67ea5a4b5ca8aa16db)
(b 134
(k 0x474e5255274b4f736cfd10a9394a50b84435ea4392a9589da849f4b52b569b6eb)
(b 92
(k 0x4756b0736d27394f71b6fd4b47aa5e2294a429b67f89293eabd2d278ea16f307ad652f86a3284a222849f44559464679283d482a5ad51b15d1942e3aeb)
(k 0xf3255274b4af214a513e72a4eeb3744fa364195e4a94a6e87592a6da4f0d474f7122dd4b55a1d6f529439527659aa7aa54a136cc321)))))
(b 153
(k 0x162eb4c964a93d4548bee506d349fa799d60eb86ce4874b5253cd329f2ba539ba3695e4a892bac3fbd5293fc6d3ece516d32b5)
(b 147
(k 0x8ca149506a779ee4dcef4aad40f5af984955a848e5e859bee542c3cfd)
(b 155
k0
(b 161
(b 134
(k 0x20d2f3bce943457083afc94b905786a4af5375110712153e6d)
(k 0x464671ea72aba41374429b4172b59ea662b906369bb2f0611b67a0835ea773d4297299c84494fe5e9ea8e8da729d26e84faf42e9b47f3d49db74174be2784e1ba0e7a8b))
(k 0xa70b55aca77f8f2a51b4b911495))))))
(b 116
(b 97
(b 147
(k 0x1aef73d4b319c43dea244e519e421fef76ea2c7b9fe6e90e0f30f7aa64ef11d78a326ba1a96a4a0e6f5878f2c9121438a66e9361de9b3c48eb7451404fe3cac48ba5a7ba4a8ea02404e5879fedf)
(b 143
(b 99
(k 0x2d9a49b1cc0b6dd9c85e86a1c8b099bad7228a4a05b758d4614da2e25eeb185ba0a2611f4871cc95a9e551e61e7f)
(k 0x1a44f8fea597e879f4fd0fe438f23d43713c8734a2c1f47f1e50f4fb241fcba6d9d687a2e5c93edf))
(k 0x43a64a289f21c6b1cc7f4047907928c3c673748ba5e3f9baeb5fa36df3c41a69e50a96409225ca3664891204a11a4fd374611431b2b5bed7)))
(b 85
(b 143
(k 0xa1af94e4dc1d2718416c7f4c94e8bc3d4b0a3bcd324593edb04f894872348b348f20e4691b54203534bd47116c6d5397221c9b1cc5b15c125a58d69e11dadd2d2543d179c9fd32eb)
(k 0x4dcdc45cf242a5e20c3c43d4a1a50b21e209e42d9ea80a9dd6cb374b93c4db))
(b 153
k0
(b 103
(b 155
(k 0xad4594a2a8c2488fed71e53723a58892c048b1e4aa7a94b1705d92a72568f2eb1252f906308fe408f30f)
(b 149
(k 0x1620d3393ad251b55a359fc8d204831d6359fa21285bccfd394dd56a366a88683ae978549d078e9ee69355ea8b)
(k 0x21e8b1e53348422e7987830c3c352c5ea77b541327f878ef3d48b838fd22e2e1172e8da8b3d47943c8d06a368aa4da65d6d1)))
(b 149
(k 0x8b4da1ca53d4b10eb45834d3d0b21cfd5890aad)
(k 0x794594a4391a4dbac3c54a9ba4e779ea21e553d5fe3fc879ba7e9de5510f72a162ed5030cdc9905b1fd174c94e6ac3caa11d8b906a726c458878d46d3f89b7aa2e3c90e9975b44b1))))))
(b 111
(b 149
(b 97
(k 0xe63496248cac1c3212c5ca8c9bafd0b18c9ee77a5a6eb544d848ac5173fc8a908835e9badf)
(b 95
k0
(b 103
(k 0x3959269504fd1cd1708b9da0e8b90b6f9547e90e24a8e9a52d458f2eb034bd4e54584d99c4b3545117ce53f869438f2b1)
(k 0x75c2c7a2a9ca3c90aa30e14390637a7c42dd67e91d799ee72a5a8b09f4390242916c908ca2d460eb8c9644e4ff0b3f536438f2b1))))
(b 147
(b 185
(k 0x7921642dbe5508b8cac43c90b1e4c92aa82538e5429c491045b94aa505222c817b94df428e29509892e16539064f9273dc9f0ee87b94839686ec74e9396327d)
(k 0x6fb95271e43dcab0b48d2f29c1f50b255ca8524ea388ac3d2108587a55ca6f9de6ebfcb1))
(k 0x1a4a71e4950854f9064690d55d254593642c795088297830bf52a538851647293e793d4b909b078b70b4bc42c96419160d53ea73ebac1ba67859527294e3248b21c7f4f89f4ab6cdf)))
(b 86
(b 161
(b 103
(k 0x10b1f46d22c324e2999e2a592b57d193c532d12c41baf534a362c8f27e93364b5cbf0bf4ca16df)
(b 97
(k 0x16427d9293b44f1374b137c26c878fa145363ba7c26e46f1375a2990a39dda28781dd252890a38b453624a9b2cdbabf)
(k 0x6ece54654b2451ac49b03bafd2543c9b27af1465a29909b72a164181e68f4b4f9b649483325190d29f4bd4b3c415ba5ce4774fa6479689f4df)))
(b 171
(k 0x58b543260e4aa5e25288a3aa5a543c946a14bd626db5cbf078a649b4a90f37592d104e5cad74a97e8e9b6df)
(b 147
k0
(b 156
(k 0xf55192acb14b4f94613938a7cdd21d0f2a48f2447aa1ea1648929ff5b3c478c3d2f4cb44b109cc5ca6254eea2827cfabf87a0edf)
(k 0xb150a5ed71367a90f36cf142e9624e9541cf142e5ed113e3e9424da1e1ba950b1214fb0f5f9b6df)))))
(b 147
k0
(b 156
(b 71
(b 149
(k 0x24e41a84a927c852949137c1e5962ca5e489425c962444b17e850d5dbe95)
(k 0x1e4ff2166488590721216538f29f49cfa978794abac2661e508f11f4a921414f34904fa3ca1e4ca7dd6146830535e9463f61e7fa7c4bd32f12452ad1))
(k 0xeb3c9f4a11b485222d73c49126428e32858912a4833e9e22cc59245325fb4424307488af23ca31dd7edf))
(k 0x3c6431d508b2378f2d73247d2644be4a338b2264a38c9520d295264e93bc7d78b441253e9e4ef419fa0fb21284c91651185b2cdf166509327a94a08b8eb2cdf2854636992bf))))))),
(b 143
(b 117
(b 116
(k 0x10f105819057ea66dd3b4308d27e9dad71036b887c049b6aa5a21ed5759ba1ccef5595e3ad3e0a2f33ac3b5aa7984dc95d70110f75a4e81bbc4b5fa758c62db74fe99)
(b 101
(k 0x52ca30fd6e9866ba5e12d6b9ad2f3bcc3769bc30ca3959de6e9ab05)
(b 86
(k 0x26e02714bcfd0f2519276a9ba7ec14879de48b7c26cf15284dbc48327cf77e82029b2e906671471916c4064687bc41371d16d0577a7dd699)
(k 0x87cf4348ce16d332737c27a675195257c640ce994d94682890c0d056b881c8d0f77bc422adf3dd46779ae14b389da26adf3be66a30df76b7426e42d77598675))))
(b 161
k0
(b 125
(k 0x1aa4ec3c374fefd0d20e2d537c674b4ed3f50f779e680830a7ca53e50f3f5ae07576a94fd6e84fbbd214cc29be4f310d6a94a779f288bb44860288c3c1fa7b969fe82a667cb7532b5)
(k 0x9b2952651bcc53829cde40c3c697893e119289bc9f76abcab))))
(b 147
(b 113
(b 116
(k 0x66b8d033bc9f09182be44153e7183f38ca92bd02d71d690826cfeef3e4eb1de82bd64e1057cbd4f10734f87f8ce3f27c534dbbe0657a640a699204fe49936969c6136ef3e4e33395edd)
(b 141
(k 0x4cc26c40cc2ef37e4e7a99ce30f56b8186f70341cf544dde71a7c41515404a39192d1fcef1234b6caa9986067184b49b4cc04d70938aa0e818feef99bc4206ef455ae47a02829be749f67a9c691)
(k 0xf920407f8d4829b55e4e09b33c9d191444723e6699021d8f1540d27789f2017d0666f11ddde06793b5cf90679391f0108178bbdd66ea4c9120a3c9c69d)))
(b 117
(b 95
(k 0x1f29f1fe82a752712549c9b7f84d9c45149e063c9fa74848dfeef0fe35a0695a4ed7769be71b3420b377fa469383f9c5de125769f2cd3c50537ce33f5ae20af93f4e33b5bab5)
(b 79
(b 116
(k 0x415d6ef304dd27477a0a6e8ef4149d7ca42ff07fa6dda828c220af9999c67e83fbbd4b3f60624f0d40d2141646d7)
(k 0x4553ed73fcbb1e4305464f892828f242b3448de2719ba779369d0f14860282882c9dae20a611aced778613bc9d2a43fcc224a6c797c878a664609275334990124cf27b58f26b0829ac7f9398666eb))
(b 71
(k 0x9f7cccc2642bad032d43fde21034fbbd9a8783393641c9c9f06b3387a3c91b3375881bbd231057ca06df1ba7ca1eff5aa649d)
(k 0xd706b2ad2335c9f2a5d642944b51be66c0c40ceb3e4a24f9e2879fa208405db2343c48d0a398f26fc0d6a99))))
(b 169
k0
(b 125
(b 116
(k 0x25ced1cc9f2150108127e0a90a1e7e9da205c6d710543d4a7e9da719165db7477859cb32347d114ccfb44c86bd5da08ea59fc9f1ae1e0c2d73fceb07330902388d641bbc1fc9382a3a80bd64e99)
(b 110
(k 0x10f499c4ed1337599a7a9da298e223c6712d261eb2738c7bbb4d6d720a0e73324c44d053a926713d481938498e3277693aef0d6dd)
(k 0x2652676b5c8a9ee499c61ac91479053b808cea711844b204593fa8cdd)))
(k 0x12d21d15214ef19c8f28c91)))))
(b 107
(b 141
(b 163
(k 0x4644952d5e92d3c55e1f4855ac048c9fe3a9827d9e2c312217c2527b2fbd4915a91e79982ef)
(b 167
(k 0x3c4474c33a8ce3d91e7896a0a91ecbeb520d053cddf0f02f809261e2af554f324d867796207546b0d0126c8f2c6323bd6b33)
(k 0xf18a9df0f1d63ad1578abea19225a8bd77ccc44d193c4ef2d61e4883a9471520c912d48f099579e24da268fa5a588675a91f0121eef99b7cc3)))
(k 0x4cc54a31ed266eb7c9d08ca427aa755e1e2992ad2682b0cb5))
(b 155
(b 125
(b 99
(b 116
(k 0x13949cef4043ce1e23f0d4051343dda7fa4ea507f589da7ca0a77bac18c67358fa29916938e64186b49d0f4d501474fedd)
(k 0x49ac4ed1ec878ce7899a298b241a949f3748f94678a269393e1de51c9d19558593c4cd24d62eb))
(k 0x23c1adbaa349c831ec971de2490a389aeab24c9f2c419cef528f68089ba1e35a94fd2c5bab5))
(b 117
(b 141
(k 0x1065ac0420dda8cb5cef1d681a1a206a341a6a578819456a4fa6421aaf6b9468a9de71896b5cff3be0691)
(k 0x2069114a4d90212239abc973aa3ef30134245b1ce0657897374491d4733b43095e4ba96769ba7ea5a1ccff8194d223f4af45d230af426468b9feed05f579fe33c0d02b5))
(k 0xfeb50a2911a4790e280bac6d47caf28c808da27cb5146067895e99)))
(b 99
(b 167
(k 0x267193c4b51de4fa868c9161de9b5a9f686c0c2c5d61ee5b2c48b1eca5669fa7986ec74593e4ed111779f2165da4fb34f35ab0410f7b94a81aad9a79822d06611d4f31ec9b27d5ec3)
(k 0xa38c93e3bd6aeb0a57589b2959a7893e7e95e1c48109cdd2bd6ad710d3083a9ccbd2adae3f8f24296ec30a25d877b34eb4647f051669d66b559e61df230853ce46d727c611256ac1))
(k 0x1f2fd4b429ad52121a809f6206fb25dde25ab5294976bb340d6a36682fb5d6a6e93e7e93ac1))))))⟩⟩⟩,
⟨⟨⟨(b 123
(b 129
(b 111
(b 179
(k 0x3e99a87a8303444f30913a8a666877588f2458489163f944fb2d)
(k 0x8d9d52225b2f39d62868f2fb0458fb013b62210f033dc977db1439e027ba3a79b5c819ee86a224bc4d1647d668374fa81c750d3de1e405e6f5))
(b 131
(k 0x23e268ea85b352f22c652347d9fe28887375cea18289f4404867ba3e86a23553cdea086f529c71234444e23e8fe329f68781ac491)
(k 0x21679578feb13fc9129c2ba5e858f21030b10e8fa1a3abd4712454e3f83ac4c3fad22428fbdc46c0eaa79bd47158b346b)))
(b 149
(b 111
(b 81
(k 0x1043b37d410567d18422f0d769e67b86137d5342d17809c44b4feaca5225b013ccfd3de3a6c95610f7b9fe825321a8ba2685a127e9ba8e9ea25b2f3f54145dee7c9e667)
(k 0x9706f45cf34b61a43a345108694d270fc673e48a7d10f28a1ab1087bd4a2899094050e21e831048b99e1aa5))
(b 116
(k 0x90bfcfd3cd0d0676ea3e23f0f5961a6c9faf502ca949108a4896e71204d61d48d52cb7554c543cfd21a4891a409fa5b9c421b0f1d4b75299c82295554b4fd47cdd2dcbb01)
(k 0x41589567ea742965e3f9ea5d830bd5628596e4e8404c2bb2dc8fa02b18ebcc489be408e2558fac5)))
(b 154
(k 0x7a9627ea748ea1e9ba2676a22819f27b9faad0338587aa94b147cb78ead44451d5b95a7b8ca5594e4e833c04f7242f523cdf3fc4061639dfe8f9ee7ac7562c5)
(b 159
(k 0x122ad22c4bd5ac53fcbb0ad53833bcdeaa508f529fa3aa967ca743ce167da1e08bb558a5abed1d14af343ce933a2215b0b364ff043a9cbe7f8889d303404a23ab14e2b1)
(k 0xc2a50f55793acd0244eab76f94e4e87f5282c8e2cd1d43f8ae96b149d58897334fb3f5f23f410f2d5893a3f8eac51ac404ae51d0d2c440d6301968fe7ab344b63e7495e63bce168f2d4ad)))))
(b 131
(b 113
(b 179
(b 79
(k 0xfb4048f28cd94942de0298a5a95bace94345b95aa0ada639b21ce4b15e3a5a8145ce21a1cad96a1b0324a2bad2a0a628f9e20cf019696add)
(b 55
(k 0x51bc4650514395a7d2a50d2747393e25b014f4e9475414450e86a1430dd62fa5a8f8ce42a6647823e5ae7282b4a8daa29b01495ba75)
(k 0x475ba69184ad10d4b4853394e4f95b030e73a94e3495abd9d60ea619981450e852b6066510e0674390cc210d5a146772b49f289f45b98e1d4513553d235315183fc05114c45f35467202dd4355a59)))
(b 165
(k 0x81c4435612889b287a5279b9c1c4d921e228fa86a698f0128cf51469ea060879ebd602a0a1e96bdce9)
(k 0x267012b4c339cf543499a027a81a5ee8fbd5863ad1f30c7f9eadd48ce210188a3e6a9044d1f43fdba713cdce7513d7d9ea3d606949fe10ea19b32d494f373a7c216028f91a869eab5)))
(b 117
(b 155
(k 0x40d6a8547c4056a818ca839fe84b5ceb052d231d809e2dd)
(b 141
(k 0x3aca3101478eb519b256a1b0b)
(b 190
(k 0x1015a922419ba63b5c2452e888e633b0c4baaaa3043406168f88d3fc7fa03276b84ee5b0b49cf73fcb56e98450e4e78896b754125c4f4d686a5b038596a7d)
(k 0x50d013ed03444519d68e901568b2944654b50d354ed45e070b))))
(b 111
(b 129
(k 0x14310b209d4f740c42c75768f22892236a2c1b64e85b348193e3a9223dcfb938436963d0d428e8696a1a4891698946167d)
(b 141
k0
(b 149
(k 0x1be4e21a8b859be8d036c9d0342c8a08328d0d0b759f449c4d1649145cde3890b49c5310991a2e859d6674590d41d016f880b550942cf34450d39cfa75)
(k 0x4f6166727485a4a4e88b9d49d8e9eedd0757b9d64e9694748b3a6166fa86a3))))
(k 0x1012d59aa728ca92349d))))
(b 129
(b 111
(b 179
(k 0x3b50f2bc7d334165226b94f033cc25cde458fa81828c0cfb25d2216748c0c6921c791d5632d1621d479079168d25bac4b20f3989e4a7328989e4ab19c4743296a4a98ac4faeb)
(k 0x12d3acf7435292441d6797aa463aa06489634303aa5dae979f648a3727))
(k 0x85a4d623a4f73b50b4348327c9166916a7))
(b 141
(k 0xa30769f4d585882911c51f3ac9d3e46101f72d2451f0b6aac4f51be339e248a26479460af4d4f47d8cf2d4949107da1d62489b68f23aa33d616a72023cd252bd03859eead)
(b 153
k0
(b 117
(b 147
(k 0x24576fd04064b277c9218593eeb29c12d48a1602b5030be64e146df3acb13e6165396a7d9273e4b127422e417ba027e9da750617c9c5aead)
(k 0xb50819756a07ec0482b548b7c69274eb048ac6067c9da2474345c35475be93858c04ed40c6e9f21d4915896412b3fac5d6799fa8b9c616ad))
(k 0x37501086c8cce5a9be7d9461116bc04fb48d41859f2ad23c9d07d6b93e4752d29c23a7f51a5aad8596aeb))))))),
(b 104
(b 180
(b 88
(k 0x1413a4506e29ace5110fce5464892ae759eaaca82f3143a0a323b9e69cc5475872bd6ca68a2250ce548cd124683210a0bcd0250c10c962da06429e86f4f6730b)
(k 0x3ec6c22ec6439c4890eea38828d8dabf1364490e20a440de3b9c6821bc77749c245876e5))
(b 156
(k 0x222a3a7a833a4712463e9ca28a7e79c2c3ae327ba1694832984bf24642f9)
(k 0x38a7c445668322a444e99e9ee4c97e729ac0aa6f3dc579c9e68b21c1d67d1ddca7b97e4883bb94872fc918a86f245192fdd29b)))
(b 134
(b 95
(k 0x5fa3c35073e50942c1b4e6448849f27322cfa348d642cec255023283f17ca93e932428d66122a848be358ae3d5d24b0d6869d21f23f07e7d15465264853965a77)
(b 116
(k 0xbe8b26c4d93e7d2541b5164fa424846f4cbdc3687e398ae1033915d16279322724e9f4710fa99214df0d)
(b 158
(k 0x5a541554e922d19045a66025493e3bcb405ba0a552dc896609d8dd04ee2f9170d)
(k 0x869cc5725a8b25c8692e2587d458c212d095025f35d091c53b0b214095399133d1dc8136cb64d80dcd739c55529f))))
(b 114
(b 180
(b 88
(k 0x7d2948b2865092a295a27287a309b49942c919be6ba222474572a16850657aa826fa226b9f25c511688acc95114293d85a4412de6218762f8ae97)
(k 0x2169125c893944aa166d97e4b9ca8b1c25f8e13a5695045f489e673))
(b 156
(k 0x3fce53e4832130b0835092a10a7d1952225c9d42c25666a39f29128d0c9f0e575a524a9f299)
(k 0x15d036c55064e8ee4b9161251de83154248b4893f3d0eb369a2309323b819533251dcdb4893a214e505952c2cd12fc20c7e3e9b63ba45164b93f2d)))
(b 129
(b 180
(b 98
(k 0x2d6cb215f5631cd0b03486cda4e90a308ee0ba7a83)
(k 0x25a545722d290b54e9422b9291cd360fd0b3951640caaa02888fc61455065f00fd069d25936458a65f9ca771ae369ca709060c2f54a53b39412b657aa5a948fcd72156a87))
(b 99
(k 0x1644a46d70a024aa2a7bc44155d66fc6c20dc27ba3285a02f510607d5ac052922d15378ee85a7a4d92e16d3f25)
(b 90
(k 0x1ca6b0da729ae396164bcb44aa16419cae1)
(b 102
k0
(k 0x88c051905adb5358087e68a3222b2372c950b04ec2cb71b24a4d92a23339458ee4bbd44b62284a3242652729d20ef2d26e2a09d969bc7726c7320cb51ca419364596b2525c8ca527290685b847f43)))))
(b 149
(b 184
(b 89
(k 0x14a4893e4a96c12cee0d841254df0d21c5ea5a94a229e9ac21c7772922a9)
(k 0xfb0b20cbd264d11752f0717292a419b426ca520ce2848a0a6cd5444d31adf20c2993950d1644b20d2a730f93b8be21d2a91))
(b 180
(b 64
(k 0x6142d11505272fc4a4be9cad477)
(b 54
(k 0x4b581535415a5093cd21222aca9aa096c9097e93a6aa096b3d05b90afe84ca4428b27c825a0cb54aa12137210b6459072d424fa05b96b94573ccbf12590ad4e365)
(b 174
(k 0x4a9bc7d22c572441f495378c2369229925c104953792e43a144b5ca9384850f675a97e4ba16099378aeb542c8325e4a71)
(k 0xacce497505110953792e2f8e610eb51b45b22c7325ce20df6517c5b1cd0b29))))
(b 196
(k 0x5f88a26548a679d9425e617bca50f1062f9ee9397e8496a4bcf416a8336ca2408da2b8d64d92e20d6e0616a9c50e9792226c8312f37ad50b2453301)
(k 0xbec2412ab54c8e25bc045316e4393238897ad49f42e133d0264df3922e5216b394267a6d84bcf49b03ea645f9c92e84ad60279c94a9))))
(b 99
(b 184
(k 0x16c1de326d0f455246852741f53a42c2c1b52a2aa1605b91a550a4eb9416d3e0ae65214ee91)
(b 174
(k 0x831cd2742c9721ca6a1a10b2326c7d42c9d96b943690a2a8c209530bd485154e54392eb506543a4a91)
(k 0x7d1ea759a241c653b49c85184554a41d6e19ea524e90a2da7c21cda9493a428fa1b47d7aad48ca4ae502cd3e1a9193b2f62284a4486936b2a123fc7d49e523d49d24503214429f67b0b)))
(b 174
(k 0x8b3940e5abc94beb542c25a912f8dedb095244beb7035cb5ca859228717a0b6955fabe48825dff254456a20e162e32d53545445cb0d)
(k 0x86bad11085c6545484e94243950b96c947f6509192868a445b889a66acf42870d495fe4fa160b686a45a3290a3bfd3b48d221adca4f9a6122b741e1715))))))))⟩,
⟨(b 196
(b 149
(b 88
(k 0x953097c9704f4b21b2f8ae8b264117112f97a438de2b8612e8db1ac81186167d)
(k 0x2ba2cc7264458aa2f90e4d92e26d0917e16750439f516388ee3aa1a449364085f4bafc4c8d645a1a3ba166498ee5))
(b 181
(b 158
(k 0x3e50b455010de3b8bec9)
(k 0x42d29364fb324eb27c27da253a466482c711afcf5d607d2c91641cf4b359c9f07d3cb26165b05b859b29190a7594ebd10b8aa424647526d272fc9f07d859164294e5b31e7a0ea1ba74a72159317))
(b 117
(k 0x3b9b50b1e422d3a3c90a4b8da75097639162d885948da8310a1be9b324da4e8f24ba7c808be4e8ee4f90ee5)
(b 101
(k 0x1ac9b22cc907d4d8d64c82bc34db265170b02ba2c6f1ae2e22ed93e50b2d8da750569f045d16592f9323088205bafc2cd93ad173ea0c1f5323ba1a2cd0145992e5)
(b 85
(k 0x2d9cadf2f53b03f41b4421dca4ca6a3a93eeb21a729328c9b64f8eb1705941972428d10569f324b937cbf36cfc1a2bd45a2e2a8f24c9364f89b0ac3b1ac8322cda2fc751dc8326cb75f)
(b 77
(b 205
(k 0xfb3b9163ac652717c8725c50da26f90e37a0c459be43afc378a62d8be598569f)
(k 0x6f449163a9924bc652721c4b9164aafc0c2953494a43a0c10d36298be1f6534a515324b643a7c449161ad0e3b93ee5))
(k 0x136792e45b29c850752b9a241a0e8b)))))))
(b 186
(b 180
(b 134
(k 0x3d45b4550926d454845722c97)
(b 204
(k 0x4f3e8e27d91677132398faa09f64b95c5186e3b8aa23866298368e61bafe7d3e47714c9628c532d9369f)
(k 0x8b3b8a6f920cc709f4c8ee6f83ea7c3ba2c8912c9b25df2a34a44b9f25ea52729f6106ff424f946dbf15)))
(b 132
(k 0x13edf27e7fbe4c91153e5fe29992146773ed0c224da26c97255fe878a33e9d40da731f4ee1dc53324a34fa6428c993b8e69e8ae4d992b7)
(b 204
(b 68
(k 0x12c4f444fb3243e9154aa7e389964caba07d7ac2cd945d414a5d26f4241f2ff42cfb8aa129f)
(k 0x1bc546d3a4fb4a53945c4e8ee278ae4bbd4d900da596e9be4a2ba2c9f0f59283e84b1b236f53fd171ccde4f839a7cda9b))
(k 0xdc978a92d5514f8d9fe9f9f2849bb250f5378e5484a6a2e36b752928d09928fa2b9b28b0a0ada6f74a8aaea9a368a3324fb4ed6d4a62a4b86e946770e6538f24e894c54b60fb1b519bc6d27e4a9b))))
(b 166
(k 0x143494dd40412e6f27e4a85a6c830b2bfe4e5193e5f8505beff3ee2ac74d43993e4b8ee42d435356549e421d70f3d50b8983ed1d0b49c4d56541a2e5fa4e85b5dbf0d)
(b 181
(b 76
(k 0x74c2c832fce52b2a0a169495d72c94d90ff92a2e7aa526c841d05013dc7aa3690ba509859f73d)
(b 206
(k 0x8bc94833a47b9d26e8aeaea2c3a6166b97e9b3940de9980a4225c838a9ca395d2c7139484d71f535418a335d3d3e5294853e17a615f881c84953a5cb0d)
(b 216
(k 0xfb0b454bf20d0909f264862f8ae07d41cf4f93ecc9394b70d1397c82f90a1264a4e0f2d73245b4f97e9b21a8aa16519f672a6ac70598490694a229397e8b)
(k 0x1298d98ee928e90a7a27d328dc3427a5b7485667a8349d29869f664a2a63827b0d84cd5293ecc92fefa57))))
(b 161
(b 180
(b 66
(k 0xbec4e13353a53f46cf90a38dc2cc9)
(b 206
(k 0x1931b5141f5464f92e4dc8427d450b90b3e4831469f9c9921f92e236bf27c1fa0c4f9086c7c93e42c73749ca2d890a8cb34f5062f)
(k 0x9ec6d234945950672c84485d2a2a12425212247d4f97e728acc6cbf4448321641c84fb4d4e51791755)))
(k 0x9709484495babf394424bf7ba42419ca17e729ae4a8b080ba6168897e3e4bf92a6c227419a909375011ae4ac72429a97e41ad24f8e9a08fb4251131d4320cae243014245f61290a830b3ecd73d))
(b 76
(k 0x13d8dc9d090658a9ae9fa430b12580a127bafc3e62ab6aba9098ee5)
(k 0x106736dc5415deeaea7a8b0d749cea0fb4a9b4794f97e9b1356ea4212b6346e2a849f2c711b35dbe299321ca71225271113ecc9a28beaa06141b5cff1699aa869546d3fa09160c99f9d49922caf0d))))))),
(b 143
(b 117
(b 161
(b 154
(k 0x674b4a9474ef26c4f4ce23a991f6027e9de2668309dcf51d3599c7582c9d350426667f6f8e2778ba29a7f4c97608d418d6671f4359323e9fe0ab5)
(b 164
(k 0x1034dab28ea3e9928c81b7d0746c8d83b984871f64e5aa0705)
(k 0x3dd054741338e99cd611e6b2a435952a33a93e19c971fd6ab90a303ec9e7aed474d64b5520fe99484a91cc835a819d3327484df15c832d53701)))
(k 0xa33b4b507f22bf5033cc25d46085cdcfe959fa3abcd726eb7c55d331f477b760a7691e374b55d8fd464fb1d5011750523dbf0726428dbe3a93a30a423e9763396a2947f25532f1))
(b 165
k0
(b 161
(k 0x7ead4750f91f45d1b5ba9f9de671f2468ea3ea8c3f5064f90e548ea8512b3e8f94cd1a4f90a3aa6446cb51763e4147f2d51f12a753e86b28c7f0769f4d40f705404dd339331acfeb546882c653ab9)
(k 0x1058098e9b83ebb4791b63eb50d2232691f4d53a91a5aa74214673ea7e4681d5baa34fd57454931f4b54e932ad))))
(b 147
(b 161
(b 119
(b 116
(k 0x8d080a36667f5345d275213d447d2e3f8809fd1a3d93b05)
(b 81
(b 85
(k 0x1468725ca91fc3a63651a3212cef2a4a393af4ed)
(k 0x37c4f9624c9771f2a485134258d651a7e5482aaa473105323d854a1c951aca36fa34ed2942ee7e76a744cdde25a4235834ccdf2549da5d86b3e4ef405beb7))
(k 0x104973385a3499896b73b47ba82213333dcfd8e85364b334860a1463fadc8d1f632033c150e3f9464b07f4845e0cf273e47d3bade166b2428c9769d)))
(b 113
(b 164
(k 0x42d2d44d4b095adc9d85a3ef91e22e9263e878a6533a5849a64a32dc6d2147d8f8519f45d3c50518c931cd0f27)
(b 104
(k 0x763fc9ce9274e30999fcce8b3c4264ee4591e2590e4e885ab4993c4fe9b)
(k 0x4063b2716a78a3e8582b94a9b22e0285059498809f2675a8ee024e033f338ee5d27ef12dd36990f93a501043cb5268ea323f99d368f)))
(b 104
(k 0x106ef26d190ee9d01de4e8dc14df778338bc3b12cdf4d952750a93b9da3e51911d6f9330b3c5367f2025d8ef82a127b9c66f882a9b197c88dc14f92ec7d08a258c24ea6e166b)
(k 0x88a2eed1dc614cd05105858359dc9b7ca028f0ce1dc1f90e9b3fa0a105339df2747cf920c4dc2cd619c7f1e46d26d6a99))))
(b 113
(b 116
(k 0x8fa4c23ef94f9ba4d87f71a14f5101788e69920a83877a65e25b9c61eb1f216e33c5ba67)
(k 0x23d370b031de27719c871f5464c91e1471923cdd3c53b0538c858da8196e99833a8c8527c3ed364593b197ca7e215c6ad))
(b 117
(b 116
(k 0x7ea0a78b74bb2642b5de92a2e0d6b90fe80932df2b49d82be4e3)
(k 0xa385be48f52c9b26447d32479461def13e5178ab7d1d0dd3c616769c61de86a2a1469b8cc2cfb0877791e6ec15f29d051bbc9d2a49b858da9d8858cedd099bbe0a7c9365da8e2e939c6ad))
(k 0x12d37d051843d55a788435565ac2c2d5ba478f7054ebe46fa6e56b8c338ef12e459220d68d1416ea42878598f0554442d1e86863458f7191524bad53ab9))))
(b 157
(k 0x2eb763a6fa1a0ff0139cfb45e5aa0ad43e53b3d48b375214e96e4a83756e7f2b5be53bf41f69d478fa1d5be16a7b4ec9d42df2f3)
(k 0x9b1fc2329b9f5ea4a882a2e95082935231e8c2f55063eb50f5080c7d213d932968fd6ea556af10ee6e936474f93bcc726cf1265e60fef33c4993bd03174828fe0929ac4a7f45c7327d72f95aadcad))))⟩⟩,
⟨⟨(b 169
(b 179
(k 0x4f6831911947ca450529749ca63cb41e69a9495b0916e5282ddd6595085c9f4b73a878a8499308b7448612dd5a0f58d9650722e3aab53b21)
(b 158
(k 0x73274ff43c8b91eeb0f64793211365264a52de7256a5b1922ea99ea47d176c95d20c6d265d721)
(b 186
(b 167
(k 0x53d1f4a9d4ad2845089ec3cff1b5325bd4c167a6a8abaaa6756eab2970deae9424ba4aaca8a2748f25c7da6bac264ee4792a3d97e132658fa4f1cd594a41a47d6ea5ceb65)
(k 0x12ec72b44ba8c8f139479ba5595a5e92ea0bfc3769ab291e1963ac962e2b57a46cb92dccb06f2c8ea6596f3951bad29))
(k 0x1bea0c34d94a492a52a0bfca99592b61a839fef521a6ca46485eb27057deb171850f504fa75a46424ad25c957fafc45e42f1))))
(b 155
(b 165
(k 0x7585c85194244a54383a3261)
(b 173
(k 0x11f3941464adc67b1942d0d4a428d29b897e4f6324a61709)
(k 0x12d45d0341d1b42449e2e72a0e84a32232a711286b963e6d42c5f9ee81a0e84851c353d4a632435213d5ca26449506a3859f41d5467a912569077281d636a322616b7)))
(b 190
(b 158
(k 0x48c2b5d70d1476cc3d5b4cd1945c88c0c030a1e8e955c94e8bc1c2754eba84cd1c9d47d0614d83b652af5050c3cad2f9323d5255d49d21f2d5a450e1ea796e9fa3e78d55070b)
(b 179
(b 85
(k 0x56a749925c88a52a39d2491423091b4b8e920d3af523c1dd29565d2a6a12888a12b46127506a3)
(k 0x83a3e831d517040985069690a53a363a8ba4f52917542a19130f0831d51b5190a8bbc48b9123a91e51adc5691251874a1e5f4f4a31dcb323cb29d))
(b 167
(k 0x4f43a61e8fd649d30a4ec4529222252d11853d36507270cbcf5b31928e758fabf)
(k 0x9da0d17075539729d8d650bc4ad083c5d434443eca50641c9d185114ede2d12fc1119ea8ea341a768bab2a6887d1d7eeb))))
(b 99
(b 204
(b 186
(k 0x8fc2d3944428e364aa1256bfcf10d99da16aca530f16f255fe8599675a4e5d4cb4e49587a2e2b30f47dd2f5)
(k 0x13988bfcf52367a9ee81a2e848fabf49c949a26cbc42b6e994845d431b4a50f20e130b))
(k 0x28f0d4ad2940d190e54ea169fc5c3961a88a171f1e66ea4a96a730f22e3e8da728ea938c21e88b9d4b71b63e253192130b29ceb2fc753961e12941d0cbf3946ea7319295fe06184c45e34b))
(b 204
(b 85
(k 0x464d13c4b936478c5d272fc28475255274dcad45cb78c97e7bbd411127956a38495a8b9ea22f292ac0dea394bd5030ddd30b)
(k 0xb30b45d1f2dcf174ca4d940c016a9ec6ff2fe8678a17114948da5a658659d57147dea518a1ae265bfd0345d1f2dd879c87ac3d2945dd31908dd35fe758ea8b90e15b0b3c4871d62309))
(k 0x10e569c47f906728dd59633391d68c9e2435ca51e172d1297aa5a9c83abd63278ba475a868c9e2146592b61709)))))),
(b 111
(b 157
(b 196
(k 0x3fa6c871f4d705b4d9d4c10b69f25c851952b9628d91622d8e9889b46cc74c4a69113d2c50d4d92629c85304d72c4fbb987d4be363ce620a28b2c58e67)
(k 0x42529444fb1ac8b3a5354547d826d627d87916242e97599a98cf4f30b1878b12dc7546dd69891355de71d206919e70d126a09463f9e6488eb2dc7558a1ac7))
(b 169
(b 141
(k 0x2a923073acc1055a6a1b1b17260a2a2689f454a312d0d19d032bcab43)
(k 0xa5b050f1547d0454ab0f9f92243d2f46505244fa21a9f25c9322c8760b44b121e27b0f3ea1a22b0560a06db2862be92a0b433e98ebf843c6c92a0b433cd822e83fa6cbd25caf31d6eeb))
(b 163
(k 0xf3608a7130d72aa963a8d225b43435828b2dc27caa5b9721acf352c4714b4f96d82990d7264aa3c84fce4596090acd0594d9166b8f24395e429724997a0674dc94ef22d467d)
(b 181
(k 0x19d0eef0fa3a8ca68916e74c4b73dc2771b3ea429882aced322073b15e81964c78284b1f4f324d62eb0aa1164dcf41d6032d475153e822a142dd36b1124a752e06db)
(b 175
(k 0x8555c4b4aa58833ac4855b916eb134e71752f13f4ca1a439f62884c8aa828fb435ad1b759ee48b342af1d4152d7996b55d252ddd6d7)
(k 0x12d439824ccfc5d2dcd11463ea6625916d739c0f373cbcfa83a7e5b99a050a6582551d4b705b60ac63f99a5c9f5d71b))))))
(b 119
(b 163
(k 0x9922ca698e7c896a7cb72f47d28d3290a26eb0c14c97a51bcc8d93ec5)
(b 169
(k 0xe94f9470513151a1a57bcc871464f8b0a9b155a49ea9657d5d2140e0adb04ad47437795ecd0fe4b90e5797a58916233054851b7485ba358e236994c44c5de45d0d1331d46eb)
(b 175
(k 0x16974c7cc53cc27dde58b3427aef519d205962a8cb18ea5a6392b4c4b75fccd36c95a629293e6dd3e0aeb)
(k 0x1e707335330b74c8358f68ec148b0ea228b2999f8a6a7c7f22c7d4853d08b50af4c5060a7c79284e9aca3b052428291a3a87bce59a3353d5ed21414faa38dbacdb))))
(b 112
(k 0x36c21caa508fa5b93a0aa66a5ad7464f3184853fcb70b29d4cbb50501bcb68f4e97a3cd065190e0554e9ec9b16d3e25b4427ca13e89b58916e7)
(b 143
k0
(b 113
(b 159
(k 0x19cd73fc1471d25a5a13675525e6e312d439b61370324c969884b52651904eb0f)
(k 0x21e66c0c28d025084dd0c3990ea722ca181bac991d428c8724c21e06519d298a6c8b07f81946439165089699d26c762b8cd73e491))
(k 0x3b4435dacd4ad03414752447580fa9b818c2eb1034db8d8a4e9420854d93a99315da7cadce7))))))⟩,
⟨(b 101
(b 161
(b 179
(k 0x99504a120c7124a32bfca18b692a0e9d86e5e906213211c49f20d4613d8ca3ee94953f16bb7a1ecaa129fc85ea7d)
(b 134
(k 0x10d4652745c6d06f1b517969468306d9687b86a7c424da1f67638a2eb5)
(k 0x379d4464faf52551713e5c9325996a3a5092cd3549d192d4fb1f1727f932147254bd194b4fa1bc9921aa32f5064252d1ec715ac044d5d279a2284897cf43d5134ecfa979d632dd)))
(b 153
(b 179
(k 0x9ea0ce908b489332d0abc6d43456324465a2654346e1e712d48d9a687a2a2333b245412f54d7496a122c923c7b2d50f264bd969ea7d)
(k 0x41c04953a48ca1ed90e225f012e4719692b113cc12b2f8aa1a5a887ced1757d431723e9332f969e6fb16f8c9728f9b28696af5))
(k 0x419acd32449f2b54138437a3641a13190d3409e6455018cc844193285cbcb5)))
(b 105
(b 173
(b 169
(k 0x1b424b391ad465ebace921613e9b07b6acf62ad320286ad451a1a7a8da9ea825345191ea69a65ece5414a632e1)
(b 99
(k 0x1c2752327096a891f48496a85a2a74c3c910a6c061274a5e8f96aeb)
(k 0x34cad0849d5d66891214715385193a51b309f41c2519d67d308d65995a1851248cbcf310b2251951821cc241a8cb3699e72108b436028fa2a859153846b2b48951b7cb5)))
(b 161
(b 85
(k 0x3cacd4d1643d1849f2d40c27347a02598928c34f8593e8f96af525e479666e9b4bd04fa3cc24187b13c3d052611bc5b3a8d6a3)
(b 206
(k 0x831847c84e5f29e965466ec3c599329788b1c5464a8c25d0997c97e3da3e389065993e6d)
(k 0xc2f90898f9ba978f50b07c9d4925f8c25d143404b26e97e4ca3e6d2d445a5e3084a1ec9928cb336a161645184a5ec0492a6add11196a429cbe61f6d)))
(b 169
(k 0x1174bc4f9b428c9487d1749997a3ef58c81e65e7d1761648a82e11a26fa2a87a227daa6a3a2e1b52706137c7d34489478f319978454b22ec3c8aa527ba5a7d24616d30dfa087b3d46d3e922b5)
(k 0x6fc3c1f6160db2f47d0b6fb4c87946389baad2446fa16b5))))
(b 173
k0
(b 97
(b 161
(b 85
(k 0x2f4610e65c8da4fab403d938b630e25370c57275)
(k 0x4fa655a5f8f2448eb0f1841665ccbe4e2d8649baad8c9460d6b93e4dd5f974250649749f1c55a05b4fab5320c98ca5e95ab5f28f88b375471ac4cc7d7e6d))
(k 0x4566a2e9d4f31be1a932265ea998e287a2e4652f5c9baad))
(k 0x4fd1d333e515374b32646e9f2f5079519ea4cc2c1dc5753e5a4dd667a9ba5193291))))),
(b 176
(b 90
(b 169
(b 129
(k 0x2651b40c8db44bf4ad0728a839ea9e846c6d01a6b7c5352e388b256912e7)
(b 119
(k 0x12b25b54591ad2e38adc891ae7d20e2824b185aa7597e689b69507125489318fa1f807d161b9947d184712588904c6512e570ae488c21f35a34e7)
(k 0xc2489bebf2b47110152894a55435154d4ad0145d710594889a3295a2451738d056e19562d512ad136ce7)))
(b 97
(k 0xdf0fd99a0e1d6366d9d6b929cb10df5c93253a0670b0d0f2fc267113f50f3d49230818656b72b46b11c61c3d16d1093ae52b6ba068d9410ada097230b23272531b7f87fade1ed5)
(k 0xbf30cb907ad0d865c9ce6f9aa8b9b7030d129d865f9ea6ac3c1c56e758fa3a94e5f94a6d85c8ea7d0928929d871b)))
(b 98
(b 129
(k 0x8d878e2d12b4b937c819ea9539c225be569d66d9ea879727386f9ea4b3ace736c993ec6c3e8e2449ce1e47d25572112739a55af9)
(b 117
(k 0x8ba7e8d8a6d1224db35437c61319163f5033d4df46c963a91a87a547e9be7a95a5f81852a631e44f15c489ea4b43cad6a8faf9)
(k 0x4ab5c4693a254992b47c8fa4aa35ae254349123192af96dae4a112a6f83abe4a143cf50f97a91a7d6b9cebf)))
(k 0x3d4c31eca529cb12e4ad0714890a13d30be506469be4c820d6ed5234eb2023e50f50d1b3d88da644b2448535b5d7e539b61ea8d214812541c5ea81a64a761aac8b)))
(b 168
(b 149
(k 0x405ea992dc1f27d97afcd5284572b48b12a809077c8fa81a1e0ad0891a4c9ac3f18e429703eafe1e81972272bf2b4838eab91f5177c941384d12dcad1417ca6afd43d2a87)
(b 143
(k 0x97afc45d0e4dd0722cfd4a9421f48712a993261eb7099879f20d6791cd2a2b91621ef537d073e52ec3)
(k 0x21df2b73d44f54d4aa6ea0992254f54bb0cb10f91127ea467aac4712e50e8d95a4ea1e06b4bca4f546c40d0e7ec5c4b9ea64c3d6ed5)))
(b 156
(b 143
(k 0x4cb0c3d4fa5f912509725685ba2d2141cfd44c634aa5d0907a9f4715b94a09545bd5868388b2550384a262dc83a1e6bbd441cfa81bae4287)
(k 0x2b4b93e47f9127cb9cbf046e22eb9ea5e58a42232b97cbd49507c98cb73d6428795a26446dfa839ea89853636953e612b92c50e2b956d7))
(k 0x759eac30955cb5cdf354a1))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40040110000000000000000000000000000000, 0x40000000000000000000000000020820821b04c2082000000000000000000000000000) :=
(b 175
(b 141
(b 91
worker1.2.1.2.1
(b 103
worker1.2.2.1.2
worker1.1.1.2.1))
(b 129
worker0.1.2.2.2
(b 117
worker3.1.2.2.1
worker2.1.2.2.2)))
(b 181
(b 103
worker2.2.2.2.2.1
(b 91
worker2.2.2.1.2
worker1.1.2.1.1))
(b 187
(b 85
worker1.2.2.1.1
worker0.1.2.2.1)
(b 193
worker3.1.2.1.2
worker3.1.1.2.2))))

private theorem closed1 : ClosedState 279 (0x40040100000000000000000000000000000000, 0x40000000000000000000000000000000821b04d2082000000000000000000000000000) :=
(b 142
(b 91
(b 123
worker1.1.1.2.2
(b 116
worker2.1.1.1.2
(b 179
(b 129
worker3.2.2.1.2
worker2.1.2.1.1)
(b 186
worker2.1.2.2.1
worker3.1.1.1.2))))
(b 103
(b 141
(b 163
worker1.2.2.2.2.1
(b 100
worker1.2.2.2.2.2
worker0.1.1.1.1))
(b 131
worker0.2.1.2.1
(b 129
worker0.2.2.2.1
(b 125
worker0.2.1.2.2
(b 149
worker1.2.1.1.1
worker3.2.1.2.2)))))
(b 97
(b 131
(b 157
worker2.2.2.2.2.2
worker0.1.1.1.2)
(b 123
worker2.2.2.2.1
(b 119
worker2.2.1.1.1
(b 111
worker2.2.1.2.1
worker3.1.2.2.2))))
(b 100
(b 157
worker3.2.1.1.1
(b 85
worker0.1.2.1.2
(b 163
worker1.2.1.2.2
worker2.1.2.1.2)))
(b 112
worker1.1.1.1.1
worker0.1.1.2.1)))))
(b 112
(b 157
(b 123
(b 141
worker0.2.2.2.2
(b 116
worker1.2.2.2.1
worker3.1.1.1.1))
(b 135
worker2.2.1.2.2
(b 129
worker0.2.1.1.1
worker1.1.2.1.2)))
(b 163
(b 141
(b 107
worker1.2.1.1.2
(b 111
worker3.2.1.1.2
worker3.1.2.1.1))
(b 129
(b 116
worker1.1.2.2.1
(b 156
worker3.2.2.1.1
(b 111
worker3.2.1.2.1
worker2.2.1.1.2)))
(b 117
worker3.1.1.2.1
(b 135
worker3.2.2.2.1
worker0.1.2.1.1))))
(b 154
(b 116
worker3.2.2.2.2
(b 156
worker0.2.2.1.1
worker0.1.1.2.2))
(b 141
worker2.1.1.1.1
(b 129
worker0.2.1.1.2
worker1.1.1.1.2)))))
(b 157
worker1.1.2.2.2
(b 117
(b 161
worker2.2.2.1.1
worker2.1.1.2.1)
(b 147
worker0.2.2.1.2
worker2.1.1.2.2)))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4.result
