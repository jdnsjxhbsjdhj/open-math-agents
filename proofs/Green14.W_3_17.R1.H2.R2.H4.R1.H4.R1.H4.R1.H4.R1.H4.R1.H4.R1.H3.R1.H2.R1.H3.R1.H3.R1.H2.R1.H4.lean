import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4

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

private def cellTable : Nat := 0x40e05017fbf5f8fa7cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56aad54a95429d4ca55228d42a04fa793a9c4da6932984aa4d248e46a210e864220d04813e9f0f67a3c1dcea74399c8e270379b8da6c359a4d06733194c86331184c05f2f174b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1d0e06c3417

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
private theorem worker0 : ((((ClosedState 279 (0x2040040100180000000000000000000000000000, 0x40000000000000000000000000004010861a08c2000000000000000000000000000000) ∧
ClosedState 279 (0x204004010a000000000000000000000000000000, 0x40000000000000000000000000000082aaba48c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x800240040102000000000000000000000000000000, 0x40000000000000000000000000000080aaba08c0800000000000000000000000000000) ∧
ClosedState 279 (0x40040902000008000000000000000000000000, 0x400000000000000000000000000000008a9a00c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x10040840102000000000000000000000000000000, 0x400000000000000000000000000208048a5a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x80060040102008000000000000000000000000000, 0x400000000000000000000000000000808a9a08c0080008000000000000000000000000)) ∧
(ClosedState 279 (0x800060040102080000000000000000000000000000, 0x400000000000000000000000000008808a9a08c0000000000000000000000000000000) ∧
ClosedState 279 (0x60040102000000000000000000000000000000, 0x400000000000000000000000008888808a9a08c0000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x40040902000000000000000000000000000000, 0x400000000000000000000040810000008a9a00c1020008000000000000000000000000) ∧
ClosedState 279 (0x400000000040040902000000000000000000000000000000, 0x400000000000000000000000810000008a9a00c1020008000000000000000000000000)) ∧
(ClosedState 279 (0x800040240102000008000000000000000000000000, 0x40000000000000000000000000000080aa9a08c0800000000000000000000000000000) ∧
ClosedState 279 (0x100000040040902000000000000000000000000000000, 0x400000000000000000000000000000008a9a00c1020008000000000000000000000000))) ∧
((ClosedState 279 (0x80060040102080000000000000000000000000000, 0x400000000000000000000000000000808a9a08c0000008000000000000000000000000) ∧
ClosedState 279 (0x2000040840102010000000000000000000000000000, 0x400000000000000000000000000000008a1a00c0000040000000000000000000000000)) ∧
(ClosedState 279 (0x100000040c40102000000000000000000000000000000, 0x400000000000000000000000000200008a1a00c1000000000000000000000000000000) ∧
ClosedState 279 (0x8002040040100080001000000000000000000000000, 0x40000000000000000000000000004010861a08c2100000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 196
(b 149
(b 174
(b 112
(b 78
(k 0xce7b1fca5254fd20ce52ac2889210bb1dcd1ba087d949922e70f47d0346dca9d04d819261489365a423d90d538e732ca73f47685)
(k 0x9d02d6494e72894c1c7f3a8ba592141d61249a94215be3b8ba8f1be878ee7683badb29909ca81))
(b 142
(k 0x6f8a27522c949168d8ce01862249a420c522c8ea4e8df2acb7499842869d2365e274675b847ee73551d5f42dbe0f63b2149d559e44bd3a3d9fa5381fdfb652751f51cbb6f9ce8f)
(b 100
(k 0xf6df2dc28842308d233d34810425b85b9ecf2538ca2894a428e54a541409290d432e526734ce437d1a5596e34992859ca07240b7cb73d93b3b527394cf25)
(b 154
(k 0xfd42c309654794a8594240b7c176828f94240ce51d2865091d4794a175027e94f4d)
(k 0x12949406a722427b2496e3484237d212e9f4d519c3513a9092a4695625f252dcab37e1e0932137cab418429d461144672746922d46c3)))))
(b 168
(k 0x759c902349dabd03f308f63496e1a87ebe53d2f4612dcce9329476926348349d4a523e1e1a54e484934250720c55c3d02a90ba84a0e91a3add)
(b 178
(k 0x1374aca1192e741d0d47ccb03acd5be185f2949ba11a75184dd55992fd)
(k 0x692050b3e5526ca4b2103aa34815485eb7d214a446926ab7ea7a0814693a60c8448d274dd4ea39028f8925d8ba8797e9cb7dda51cbf4aca902aa14bb97a5285a9df30d3751d))))
(b 155
(b 129
(b 154
(k 0x14d78c251329c8131cf909ace4f23e8b24790301)
(k 0x204a5174176e26ca42729f48f27c0f25d5193a46902bd1ee869f640956a69928e834a253b1e5712ac418b34d80a4cc714d3951a24d4e0de930394993a539a6022749f20c934091ea9))
(b 125
(k 0x8b075519a24c8fb010ab4591a6a94e40af48f0754c9765391e4088d508dedd)
(b 109
k0
(b 147
(b 154
(k 0x40bdd2344d0f3e4fd08d5353ba39f24eabe89a5e43d1f44cfe1d4491ec7f2055701)
(k 0x12690be4e53ed1f10f7d9eec9474839f215c5b1ad3a3c81f4b23cb245b13c753e51a23e3b1d556308abc4c2f41d1f4949290a40a4c55dcb0f48451dca7da6ab89f4ff01))
(k 0x9aa907b49b246b2ad0b13a0f2ed1349346af4378fd15f2bc4d0f3e51a85889a3556dd)))))
(b 179
(b 129
(b 112
(k 0x55809a42053a479f2648379a52673034b9642268aa3b9fc204fe398f63b89a2890a2e98e3a906ab)
(k 0x52a24174ee648e52245b2fc7f31ca7909f4ab08b225464e9024faf41553e7d82046f2aa7c89648fe1026f1cd566ca1a7c89a93))
(k 0x3f1ccf91ba5ea54409264492aab026a3da208b89b447d2aca11bd467c83d8eea3134ab3e4ea0de3d8eb1126495204a75e83a94650902ab3e5babf))
(b 158
(k 0xfd32c07d4f9a65e5f9466d97665c045fbe408187a7d52449967c9da268cac104a9a4c15484fc04352a526c90fe289923e8f25f916498ee2485922c7924d56222a32748b12442aa493349f2bd)
(b 170
(k 0x1ce548ee4492624c776097b2f1aab70bb2565e9197ef91114aa464093e6387514465294c10e66a9823f9a49354b244048154916349a230835503011cd2b3f48d2ec8936d26ab)
(k 0xde49c04f940c5bbf424cd2428fe32b2ca11baaf9565d97a659823289f49a040b31339c146fd84be57e65854c34932ad0f226f71237cc2582d9))))))
(b 181
(b 149
(b 180
(b 155
(k 0xd540d1f1746aa3e4ea02d1424aca82908f5a89254bd374d602a9)
(k 0x54bd52b46c8d9fa819ea7bcbc3489aa3a8aaea4a24c751dc54682949a5522fe92c0d1f35434aa4fb210a1a751f305ea1ec8520606ab))
(b 168
(k 0x61909ba932acc917492992408d21272f23672bd0699797a6ea122759220469404c937642a9)
(k 0x12b13d54a0673c05072dce50548e5097f9ea65a3e8188f30c651650915990a1281a3e7d1439c9aa8f99684a4c40a42559922051f35543484d2a980c94fd374525fa4e9ce8f8f56e91e6aa071d)))
(b 129
(b 113
(k 0x1645d214dd14c4d20c9f2023a9673d4ff40aa4379ea35a06309b21453793a5914469549ba93)
(b 134
(k 0x13a46aa465374810597a91a930693dc7554855205269f)
(k 0x11ef5080c9477548f71dca95e9bb2f1ca1ef514351f4744d5eedd4a5ea80894c75014950d7f97f13069948ca10b94a04771a552268c2479266e827c8d548fa5b4444d10d54a3c6924deb21)))
(b 154
(k 0xa3bdcbf354c948d2942cdf4442ade21ea6f2351f11a37a3eab50d760f294bfdaa83c74db)
(b 124
(k 0x45a64f71d47ba3467254a70739ea67254df4e847e1adf19d1a1fe811e49524d56bb088bdd2a1479d9bc89a769d1e5fe27a6b47d277ab2cdb21a2529d3dc8d7fa3a4d51d6f97ed5)
(k 0x2a5ca89b5458e4a5fb7d112dd213650b2acdb1fa8991e7b843652ff6596e6d9566fa3ea32ec7fa228e9ea5f9aae71392025da2265c9526639f632a6a32c7d24e127b869494d54d552c9)))))
(b 171
(b 154
(k 0x45aacff424811e4c93d455a4223f39485be5499211b1f2fdea5353947d350a9b6c85aef742d11)
(b 190
(k 0x42cf903ec34ff013dd1f324bb0ce8081d6bad11f41f54e3d8ea34902a9868a97ba6ad7)
(b 178
(k 0x3a90b572ac8d23a933b40fe653dd92cb156a4a227c9eebf24647c838e93b514819ef297c88d20c93205561065d3dd92d7)
(b 142
(k 0x4041af2f8096e88c7411ad76fa7288a9651a1694a270d)
(k 0x10d7ca02d71351147426b2408d6fb5ce53d4ab86a2273aa424e1a2227b22c8d2041eedf2acf234992939c9522728eb55113eca9a29dabd0d73e61a8e83ace4cb4750d514d740546c3)))))
(b 191
(b 129
(b 154
(k 0x9a8d4a9534c70793de7278a128888997b450d48f24c23f393c91e4d7aa071d)
(b 100
(k 0xacc35111a529365693dd1d0ab5ea23393241a6524789a408c264c8423e8d1e59226a1a7b95640a3b09)
(k 0x86c44c70677c94e24adf484fa5289d26c24692acc906fa75da3495626af43b5254f502648d22691e1b2f535d29444e50bd1d44d6fc34aba288128e7a8fb0d4d53d3dcc91a642a9)))
(b 149
(k 0x11d41cf90a74ad026599250a0e73c251f01ed7b3949840aa642768a6c253550dbaf713a0a93fa9c8d41cd5215be13af524d560f6931d4811f40e4fea389a3a9ea4eaa6430d)
(k 0xe539cfb2ad214a51f081889eec9044b24df2ad038e89caf4a97bb740feff3e57a73872a4c953dca964a42cb1be559ce7ca4285878aad073e5babf)))
(b 149
(b 180
(k 0xa99abb51b1eb2f3fd593dcd507ad96ba6aa8e8dc841fe9d6a89304d4bd21abaa5ea8dbe424ced3d4f60edb2a74d520da213af51fc8520552df)
(b 174
(k 0x17d3ec84932dce712154a12f711e34509484ca17d90ced1f3e909484d147c67498f924d453b4b2c855325064c2676479eeb2a42047d95bed16e9cf1d)
(k 0xbb656ec750713a658206429d174a1324f77a9ba73c251f)))
(b 167
(b 129
(b 154
(k 0x2a45d47cc713a47926468ba808db1746f24c9b1d)
(k 0x5961a8fa2aa4f7475111f426a7a979f264c2539111409654351e848d923d0d4a469325091bd113ec844e4a96f8a64f8f6339214251d6489099d1d27ca93ecd293))
(k 0xa93249339d1f09a49af4951be4293a738ba4a9f2dd093648ee3e45b1257ca3e7399c9f4e92acb03bc75ba4697abf))
(b 155
(k 0xa91d4bb1123f93a7daf4bf32424cbd469525f8ff0108d8fa36839fe44cff3547f2fd073c63add2727d93913949aa32544d35809032a61a0a99dc04f790a3a44c7fa267ba0f1d3e503485bac1)
(b 173
(b 154
(k 0x103212ecc7089908306738389a96738ef1d36cbf)
(b 190
(k 0x40a4a5da76f90674ee0264b2cbf31c76a2632c8131e7649a0640512c1)
(k 0x214f91fd1d18254a263fa3a52a72619a264a0c09af91a5019ca12739016496e930b792bb44360621b03405969d9da5f9ce14ecb849a2a3)))
(k 0x24ccb0425f27bafe26659da819ced90c94f8cb24ca9354d1978f95fbecdd))))))))),
(b 169
(b 167
(b 156
(k 0x2ca7da2f314a444d0e819bb2503ac0d1e5498243c845e903438e228b654794a0fb26d14f35445449a2da1d29485530d)
(b 166
(k 0x12690bac185266e84051e3ca4d0e7d88fa4cdd5ec9416e561832f11e2d9844991ea91c483b285a68a9caab2f45cfb8f93946d134fd1f2b6bda8b2f087a287525499ac90627cadd70d)
(b 161
(b 180
(k 0x3349c8ea66db51347c7923e90a4a4e962989845883ca34cd1c4995e90619a692650f2b095a14e64ca86c1)
(k 0x11f6cc0511095a4cc1185ba3e9526690931c16e3e2596693439620531dd14cd073348b6935ec94e9))
(b 201
(k 0x3642a5b321374fb4451f4242c4c715e02729f684884a072f3ed0e444fb5ec940b6c11d4611c48321c8f1e6ca24e3e668792c4cd888b4aca3c91e669b28915c23d0e732c6070d)
(k 0x819cc4354e8925425c8d16d0e53a225892a419bb55)))))
(b 161
(b 175
(k 0x2be9d24ce5234690631ad0aab264a706b96a429290e9595645d2b4950d42890d0d2560d2b4690c2be8f5193a55852a8c9d234bd2c481256873488f538869343f0a3349c4812a52673)
(b 183
(k 0x31c3b9d94f672ad113fd4104396d8e8094e46a824a8e69d035c7d564e92a4c94f170f7b39568ba02928a7154ab45e1b2b)
(k 0x12b4cc352f4251f4453b063a752b2da2e259464684f4ad32143499cd4f1b)))
(b 173
(b 175
(k 0x277412342830d2c539455254092612ecd365d270813d3c3f304932cc06ea9998d25987e2cd2737468bd27a92a1a71234e1364a953a24c7)
(k 0x29e9d28caf4aca72544ece157cf350686202a93cee653a228912a298d6278de10257a02831bc95027a78f29d2d8548e5770f37494e8f2044e61ab112b7ba4a889528a90d80d051313))
(b 185
(k 0x3191a89c7c6f4ac954ec5194ead94189a3ea187523c8708f5190e690c79691a9329e06959cc235f69594e1d6862731f554a73860659a2689)
(b 183
k0
(b 113
(k 0x51c6b224a70448e69331e5e12ca351d3b1ac8325db258abe22a92d3c96c7df703)
(k 0x287153f52147d25404613041530186aaa404a7969c2958388e68092c25a344549a8181bec498e24b8ca0fd54c043f5272b50cead902348797a24a38da5695)))))))
(b 113
(b 109
(b 175
(k 0x2a4d2851647120c791cc9f0733a986528ba5b87670a1cbd0c60726312c611d4851c4eb398f293)
(k 0x1bd273325c8750c438926397a4b9fe7b092398c6358e23a8f23d92a4b90612634c7c5d1ac751ec8325dd713))
(b 124
(b 100
(k 0x11134a242c8d2730613a9023186d11f25bace5348868d1bc998e6538633ed1d214fd43ceb47c07b3d729cc818183362272a1a7dc7d33495ea71)
(b 94
(b 175
(k 0x259b45d1ec271c5331cc3a8ba548e289204850522ea3e0971f1ac438792d34e668d)
(k 0x1333fd293951f4bd1d3ac4bdca8ea2e9986b224671bdfe13f1f75c4c89a2e878364366679a3a2eaeb43c87aaa66c748904744ccc44bce3ef5))
(k 0xd3389ea378ba36aa4850f5279623687ac7c851ec6b3c8e28d29c95069a82a9998f54a9d621e7aa5689a9e2f10d7a9131f07ac34963a8da3d8c733468d681)))
(b 154
(k 0x6379c7c40c0cfd046d3e621126b4c62626b331acaf7ebfc87a1288a268e87508d878df1d4466609330c753d2c4c70f39f9128188e579d63ef5)
(k 0x491ecb2369024487dbf4d33ccf5549d42064a0e6fb1bc6d549064287e2da4cd1))))
(b 120
(b 154
(k 0x1214d432a829d9e7154ac0cf014250f96a06eb0ca4996263849cdd551864a889e6f5)
(k 0x1134ebfc95474fd23e28af3485338ea7a49bd4fb4b423e9d33a4a3d92663bac0fd8099d0e2868f9067e8f6671e5d6429260968a9ec8719c5d1e51303abad323cc7d2a0ea934746f1c53ea3))
(b 183
(b 71
(b 167
(b 129
(k 0x2bc4355e69a1e668de8f3ac13d2b769e229a7c21af34794e5299a89097c7d0e47868a3c972a61a0f30f3744d3b5029d08faba227b8ea4ea1e27479334f3afa3e2bf2b275d699)
(k 0x43459c8115786a74f1adaf427c574c49dadb746f50c24d3e8e8abcdc9d2649f6e9d613b8325428a87ac92644a7c792057b1f))
(b 173
(b 109
(k 0x4c6a63f0a7a9a570d4dc19c931d9bc43d0d338f24b9269d)
(b 129
(k 0x33a3c9f1bd7b21c8310d53a1e43abc29dba889ee79a56639d280a1a8929e98a1e4188ad0d0143511495029d)
(k 0x49c043a8475eccc6f50c4f93a1029d27d0f4acaf29c795e91e418c1a749f102894adba6b)))
(b 161
(b 129
(k 0x5451e27933670971d94e13d33531024ca032b1013ce3e2be671e61a43525475029d)
(k 0x87c3498a1240b74a190e5e94625ae52f4a986c0412741518c64a825a871ae0c932f4974e831a1c9309c3950143a748113d3f1f))
(k 0x5ec7dee609e296b9509474f30c1339e243d0d0878f98251c04f1729bb2f))))
(b 78
(b 167
(k 0x9f2bc10e67204ae2748911a339129f8f8f6bd0474c267256cead81269f79c763edd087ca4f33aece4e827926759ec8d0e69d29c799ba89a18234af1d99c8e9a675a1e9b9cc2b23a66ad237a263ec1)
(b 161
(k 0x1cc9f3b53d40c813fcfd39413de672b044ee06a1a3e7eb744752d409fa518a6ba51d4b63e1caa945d4d21e1b01)
(k 0x13a69af4a317a808439472d0b25893a4b952bd72a7cdd2541eca7a193a5785e4348f519fa4550d28cfd4f887037a7d7a479ac1e7438a98e92a3a2e962c14492aff)))
(b 161
(k 0xe74124c4b93abd21c3f50d51a3e5e9030123e9e9e647cf58e9c2dd0e94b926388f67a8435267b29c9d3986e152831e4711f48729ca5274cec1)
(b 167
(k 0x47caf1324e912bd2b69ea6a8f9e6067ab8af373ce3add13d7ba6a113572b2a8bccf7334d343e1a1e5451bb0f5445453af33363ac1)
(k 0x895ec5cc14741826b4351e4b97a4e8a725c7b21c6327546378434dd54ccd1d0bd3b1c5152bc871518e97a4998e588af5455f86b0512ff)))))
(b 190
(b 71
(b 167
(k 0x31cf324c8f1951d11e87a227fa124990e8fb74339124c95e2e962428f610e4fd447d2bd526894e15966c351d3ccb14b90d2c4e109987a023ce1aaf3451ec1)
(k 0x1b29f4751139447e0260a1e8da76eb2244ad82999baff))
(b 167
(k 0x127252a4c70938e9523aaa25798e4f88723cfd27dc268b74b1027e1ee1548a1b84d33cccd47a3e3a9023cc8f335114992e11ea924c811f562c1)
(k 0x34e7696a2e8ec0511394eb101999d64aa2e44bb451a66949ca75a3efd1823989dc04dd75858b05124b5113850d454e53753f03)))
(b 109
(k 0x1437f96c9f024e2a4b27ce67f8ce4a9d68fc6c3953e3394efd1532f4ce404eb2f4e60e6931d49723c7d1ed3f03)
(b 129
(k 0x99a0253a7c405557d902789e68fa24eb03ae4b714ed1d339ca19ce543cdd1ec5f24d3e1ca4b12d7da04e11751d47d130311f809f670a520bd8f9030143c6f92a723cc6f4e4e13363af5)
(b 124
(k 0xe6573fc04b43b96663d82b8ce872c47525c631f47b81a7c869fa7fa8e8908fc9602b2a529c99a729c213a1b08d1da065395b55d374e95e5705b4e8e6234871c53e44c7e1af5)
(k 0xaf86bd49340d330f53991ea90d13ee1a8aa7a92a3a25aa9495269f015ef3809c266c75ea7e9fe8aa22dd)))))))))⟩,
⟨(b 99
(b 154
(b 176
(k 0x1bc9ea4250a9657a8a15f4b58d457cc653f27e5492a5f847aa51d6891b27112469e68188f214792067e13b80a56537c8f94fd5eb1)
(b 188
(b 186
(k 0x9ca76a2c4d2713b78a4e599feaf95e95c0c78956b7a56af97e97ccc40ebe4e5feb7a5e5f95f3fd5f4b)
(b 116
(k 0x1a33d4ad4b2f4af3cd5149c1ce46a58a21669fcf5d70327e2e8a59e5a28891a57c043ceae579a313)
(k 0x24e46894fccd40c275d65f8de44c9c4fd9a80866c46067fa26999514fc9d27e46f111a79a26a59165791144d4b38966c3)))
(b 164
(k 0x79a4e949e31312378abe7cc44aba5e5e95e4bdda8fa560f2ffa59132f4bf9392f234bf9982c6736b2bf332fd2f58c479263894245d4caf9fe5fd2df319)
(k 0x71b8c647947c8f565134844fdd6478de1275f58c452913d31e221a8aa5ea52908a6962752f4c78c9ff353cc24f0149a229a83e4cb3d07945b1c3caf48716f42895be65ea993e932fe3325))))
(b 169
(b 186
(b 112
(k 0x16b3b51140d0547cff4ac544da4783aa252f399630d0b34492a978b5a252f254ee589ff3d)
(k 0xc2b33fc534344931cd124e76a7230e6624d3351637114ac54e6629b2b4ce1a98a0a4ae8a173393452154e7b1f11f86a4a28f652c48f59895c35ff03))
(b 176
(k 0x2424f04ea0da2889528fa06b123e798e241a0654881cf52b47d9a14280cee4327)
(b 180
(k 0x2bea9054a1c8f11f7d91e1ba5c7d2fea2f352cd309dd456957d9a46d035955f4bd1f79ac412147ced1f79a0688a96c3)
(k 0x40c93881a468fb353913b9ea4f216cc052b4c5133cc4ede6ef44420d26549ca888833951123d9a0b34990654d948f23e5491ea88af8dcfb81ac5e725))))
(b 166
(b 164
(b 98
(k 0x611c48916638b0cb125d3f113a8a36869342ab514965ea4a1a82a627d)
(k 0x57d2f4fcb11758c98658c7c15e61978fa9f92e15e79185622c57e8302e4df014147d93876aaea6cbcbd4ce32618495864931d629d))
(b 174
(b 116
(k 0x151548c2a28f29a91e9cc35192ae99a6aa2aa24784ce6a7923d4568c7420e6a0d1669e68a8dc143ca0a368c213aa297a5499b2f414d325)
(k 0x30d34a14d4752f4ab824e7657c9cc26688f2753f37a0624d12142479ecd161c747d09f3a84bdfa8fd5ced4ce6ab6890a3d870d))
(b 124
(k 0x1034b9867ea271d089ac4d24b9f63c98681c94272932a6322672f1e56243840ceba3d652f12a2dc7d332fd2f0d)
(k 0x2a24f03bc6e1a76bad274cc3aaa213d2b4cd2f86aa4892bca8a4e7fc0c0954bc355244882c6caf235631f))))
(b 163
(b 180
(k 0x12b51465394853530c5ea66bf2464cd23225213ad66578bd5fd7c27abd4e6329a912898cd44ea261a431f)
(k 0x9aa7261c444d4ef4e6462a5254bd1f0b1418ea54cd5036697f014843367a0a9afcf52f1d4a1534bd2fe02949928f857b0cb34451f2f4bf779b319))
(b 164
k0
(b 175
(b 124
(k 0x2cc272b180c94ff47c973c4669f71d484c3039ccceb24d62699869099a51cff5452928a49c7d1d4ce3223290b944fa5c9d0e6808f2b130ebf0d)
(k 0x58c467a8eb350d2be8e96299a7261a4a8683c696d948458c353f2369f9a31d13f49d5f21d6654834b44af2cde33d66c04c9))
(b 134
k0
(b 142
(b 190
(k 0x4eceb052f5293651d0276468f2a4ca669169a97a86c0511)
(k 0x3ad0547d110b4c15454cd623a93b334eb23d339e97a274752c4bd23d333363b011574cd1f86a3a3360a41875365234cca2c742676d58c351f3c40a978d8e7a869068fa3acd809d71b))
(k 0x1194bd2b47c47a244752689bc4af15158a3e8c9cabd16241a2259a3e4f83c67a6d224b127d5301)))))))))
(b 115
(b 154
(b 176
(k 0xeb034d53f3e4bf23cef2851d27a90a5e3794b54d4353462e96a1cbd457c97e8ec64a39e68184fcfe3e47c5262688abea397f3f40cae6095214dc5953194a5f2b1)
(b 188
(k 0x2853752c99c6424af3999c69ba968ca0f2f11e6191230de630a97210ff998d69b879a331fb99331ac8122e864fd7b1e26b38cf6ab0bd4dce32c672af99a90a7e2c4e34e46b305e60579fb369713)
(b 186
(b 164
(k 0x26689cbc438e2458c2ab24c4ccc221c611748b44d1a358ea3c8459858e14249dd48b2ad3d134e2f9)
(k 0x309c469061508ea8f1242428f2a4ea2ad8e89a725ecd43e5663b97a4853302dcad434997af99797f25))
(k 0x2c457d62162fd57d559a9f261c44f307cc4d3947d620aeafac4f188bbc0c301499de9a98725))))
(b 169
(b 112
(k 0x12714a092c13992a5ec64d923ce5026a3c75429265e956b106ccad0a89)
(k 0x44a4c86a32a8a4249a3c83274285e69e9b249839acca12151e638c74ea1c4688c9c4b12e61a8898e14593bcc87829b211e6cc35114159a7512a11aa12c4951dc8b2e63e539252c606494b32e53abd))
(b 129
(k 0x116f34449311968a428299a799d40695ec853e498ef0309e9a51a5293e58926a9086a25a276844d27254151d3bde60b6ff1dc851037f8ee890858d9e6b13c59a8f)
(b 124
(k 0x4cde70d4742acd64fa0ced38c0b7472c5e6719a29d09f2c61a55aa4275c676a42669164295602d9a5623ea74a12141d562ab79c7c4fa3a9e96210d42ac5567d9cb03)
(k 0x3652686c851d2a42263a86bcc1d68a6ca1a82837c750d41b4489a329c88f4bd052ac9d1195593aa4a0a119a495d3b899d4308fa58956499871f79bbccd)))))
(b 107
(b 154
(b 116
(k 0x1dcea8fa0c952249320430502648ea82889c750530a343be229a845aad138e99223f0322e0a59)
(b 186
(k 0x23b030ff50880a86ffaba56a5a06599e26b24d6f0a8dee3eaf926b7a5e8d3b41a5161dc8b1c4a130952bd)
(k 0xf3829d455204a931c58d3516466a34a9344ea4988b24ccd406a2892f40d70308b81c8e3af1)))
(b 124
(b 175
(k 0x64ac4cd1dd1f1264bc74f30935891a43a423e83bd64c90dd2f0d)
(k 0xc32168a270d404ab0698f93ae323e9290615cee8d883558a8a4a931f4ef46425e3e83898974d50190bccc911f4ba325450d34992ed))
(b 129
(k 0x25cb147c143829d4c722501444f190b44c92a4931114ecb649a968db8c5ed2134a562c68f1a57b89a361651b82bcc908d28f992ed20a59a7a34962499c67899303)
(k 0xf303b9f59a90a3a789d4350b630a848c9ca9303ac7c2f10c571acab2c53f7996e82bbc2c64a8e84363e93768d6c9))))
(b 111
(b 124
(b 102
(k 0x9d9d6533e497bb410cf95fa063ba0cfd)
(k 0x3b9c45920c431e4f920455952408fa2d8f23ba3444d1d0ef19325ba1f239c94e547606931ba3b8fa618c3819ca8b10293a323e4c345906729520ce691dcfa9d))
(b 129
(k 0x4f04b93cb3a9c6c7fc0cdd3b41f293338e67738c374e63cd031117fb34e33463689)
(k 0x19c839dbcd1111d46a7a9a9de89a3282883465a230d27464ed2fdf224e6114c7322cfd17e399067ea84d6dd08910d6ca368ca22933b505194ef7c83e676769fb27125a89267cc65bac9)))
(k 0x1e65b8eeef334a94841d6269096edd1628ca423eaa26eb2424c972750e77a222330d334ea11949acc9d2a5baf9))))),
(b 165
(b 142
(b 167
(k 0x8f08b4e8de5c93275334972ac405b2a11016ca9282ac493a3681a1e829baef)
(b 181
(b 191
(k 0xd23aa749f2846d2c43f8ea5c9024ebbc6b)
(k 0x50c3ad3ea18cae70ecfd0eba1ad70346c05777ab82eb5942a18d61d68f738ea27a96c450513eef81a374f1112ba5a1d8aa328809cce7194fb4156236902cd))
(b 160
(k 0x738d232a74551e4813bca31f4b92028191e909d6a1)
(k 0x1d62a38a84b1264ef0ea811de6e99a4c9666503f2cd1e4384c8fca34bc7b05f91a7ccd3a88b23c5d0be3289a693cc9ea5aa69d46d5883aa1c79274b91b46514690a3d4301))))
(b 167
(b 154
(k 0xd68711d35a12b124c2c6ce879269901aa3c8649840ac59a35acc1d25b438ea359624590237a7c22e3a3a8ca779c22393271)
(k 0x52e528ebbce14650511d9fa930f424e74841eeb360a068492e25dce1ee9ec6d0980b34aba06609d62e9ce4796a21eef39d3d485b210f60a4ca123cb51f572e9))
(b 152
(b 160
(k 0x1d5151265091e758ca5ac044f91e08777dfd4396942405d6abc3ca8a329ea5a8da464652380a5e0a1aaa7d494ad3d2cd4355d2f9493d4be2b03)
(k 0x11d389cc650efb1872b9c9948d3d4565a8e87b8dc3c8ea022eb014b51587a4e3e93d39d15406064051d0b580a427da1e7b34c7125e36cd))
(b 122
(k 0x7507196a84975344051d979ee8aa4c8a9f4e111d6ba3e70a2a80c6c47902709de3c946208fa25ee54a440e5e878b69d3bc40686eb07280882948f240bdce749ba511)
(b 117
(k 0x3dde723424dd0716692f031233361e4b91e126cd6e847b0c9325c714247d81c443a493729e63bc933a6464b84bac5154043dd12368b6749a640a4d9b1b)
(k 0x25b0f4241038ac74ae3ab347d0cd699b640a2b1b02da4d02848408e32d1f61e1ce6da2c81102936e9013cc7d36c7148c25ae54391e49ba6369f))))))
(b 161
(b 142
(b 116
(b 136
(k 0x27a8eb9d1f4acfb414fd2067da12650796e9cc424c28d11d6e8f2348ea36bd40fe4211a32876929753d1d4f24f94301)
(b 103
(k 0x2ba341d89f1f3d4a3)
(b 59
(k 0xb314b469faa18778dad43f4da4e8773312b8ebd423a6d429aea1a1e7e80ec5595a369f0321e3289a81a663d50655876e7)
(b 202
(k 0x6d77a5c4922c7d1944114444d2d6ea7a929e6848afc0cf34ce022667ed651d49d1f52dde79)
(k 0x41a1e7925c69194959ba6b23c20e569991ab5063418d64f876e712d80a7a778d6739ba02eb744da5a127923e3b03)))))
(b 102
(k 0xef368fa268aa4c9ea6695c09a92c0d0f44c55414fd47dde3aa342644d77a04368064189a10392bbc634f52d46d194244f21a0a3b946c7)
(k 0x8b1552723c751ce7d334992aca1043925423a8e6639ce21932a3)))
(b 154
(b 116
(k 0x12b2148108d4091d24c774459a21932f523c9c9260d7114e48d3c91eb3088c044796a06468968babbd1d1a88e329e67207980cb50321a12c7)
(b 109
(k 0x93348e29f2cc8f)
(k 0x1269fa799a4cc9424e4e70a6af50872da069392674892cccab21b1c49a224e96e0d23080c43274873d4812dd8e478f608d31cda871c47b2dc8f204751ad3e0f22d9ea9359932bb)))
(b 160
(k 0xb921e4f9465986127ca32cd260839ea427d20572c1059aee064ca265c86b44d46ef09cace063d93e979461ca87284a305d9a46181a9a3da5e9323d8e12f81a4d194e52128d7301)
(b 136
(b 102
(k 0x21e6dbd42126158a04226b18da062b932d728c0619ebd612829e6e7)
(k 0x7743c712123da0251a428d8e2d90da498d2389024594243a228d0b13590e468ee7287551a363ea7c077034ccf528d26728f52043d50943d82819840f2f584a06908daa8c0562b3))
(b 132
(k 0x935dcb4b14fc2da350911f2690e4b851c4e5a92a0277ce43be068784ba3509999ea23f058d90c7d0da93a86348c250a32a897610a879850e5180c32f80aec97498546b2c13bcfb0d)
(k 0x2d50d1dc9312e4991a519623e8db8da7c4cd2e3d8fa869013bc21e724bc3606b326414277ce52e3085547ca3498e228cfab91511d4bb8e9269294230965265623e89fa4c9755d0f1f61af5))))))
(b 153
(b 154
(k 0x163333f51a73c44499127f8d6b33a44fc2271f3c902b1545de96912359ce74b1c0da7f9bd1a5598e5982ad2677a346b6193e23b0144d194448e889c74ff214773c8c28d41562f5)
(b 160
(k 0xa15c96682a2a73a747523cb510f77a5e4796a7f9ce7eb1c91a027e91e9796ad9)
(b 166
(b 167
(k 0x3bc8f058bbe7e8d92a59a5e9d30416333468429b67e27ad41428d1ac711dcde4998609f3f1dd2e8d8fa0ea41a347d1dd3346d631f)
(b 187
(k 0xb69712d3ba7c5898e59a46830774f9ae50a3c24ab16ba2a63a3e10ec72e5de9d)
(k 0x202b13bc9391acce744c974cc44cde4b91e3ea5ab91ac1deb139d0621d3a11b3f4bcff5a8b1545234646f2247d27d2f8f8d6c7)))
(k 0x4040b71146846a0d3346db2ef04fa74d93d602739fa47b34fb))))
(b 149
(b 166
(k 0x8fc3d1d09e3aa353b08d919fa4785b9e4871f48f25c711ce06b310f18542599324e946478e2378fab939c2d5fa20a5712726a3473819fe1d48f47c4f25ca11b4a30b1919ce9d3de1ed1)
(b 154
(k 0x654e91613d8ebbd015890243b4448d132dc8777a128083bcf240ac5fa49b1c359fea18474819c926b1185252dc871c48f33606b3)
(b 142
(k 0x2d636a48fe7e8b32ae61a365991214fa5d5d631d5a5271fe065c88fa26c3274bb09d3da0689a96b12e4a387bbc55cff87a3a88a4e8485ac9d2d43e027e8509628ed0e06e7)
(k 0x46c444ad1146d1f4042832bacce5de202b1445ca7e91eb31ed0939c8f9fa3842363e95bbce781a4284b640e52ec0d096c849c04f73f56646a26cd2e4c7))))
(b 181
(b 107
(k 0x4f444c34b477334e915c368e23e9868f08124d765895651986dd0875d8fa9196240a727299a699269d03ba5da2589862f9ca5192674837124d331cfa1773958d172acff394d703)
(b 167
(k 0x6eb3509284ab30d111f4e90d18e8fa6c9729ca74e5)
(k 0xb1364972e4779b24ba468b93a389723a4d13bd23364cd274b91fd5c275d238858e7b11474ff2ada24b8832c47728d8f430d14e92e15d62669ca7b)))
(b 173
(k 0x42427f05174e124c717a86b3851d44d3d638cadd2e41264eaba72518ba4f84fa4ca323d8ee90e240863c5626809d27a8dd18f15204b93a469032ac5ba5d9124b88951c7696d1)
(b 189
(b 167
(k 0x464cd06b4f98edd20c931f499a0a93a26162bb49e7e1357dc641f64a98c4c66c16c6f3)
(k 0x194b9105ab883a19623e9de8bb1cc344479858a8651ad6c77d9b2d137431de666a126988134cc728cab819ba9f))
(k 0x16a5caaef3364c3334dd081b1de66e902365d284a7d1113a358fa74a126693f2c5baf5))))))))⟩⟩,
⟨⟨(b 167
(b 129
(b 100
(k 0x4ba7411f89cdd0f94a3a799ee6912f4ba1e5da4e54a3e77075c351f4b91281a4e54b2447c973dd3e54a3610d3daa4f747d763993acf)
(b 181
(k 0x595d9668723275976819eea529c0dabb4690e4f9024aaa40eb191167a7ba3a5ea3e47c4f45d3e77a0697)
(b 190
(k 0x224ea9f234952645d2cc652e4a72f4758ea8c88a82a3a9721a214cf47d0d5d92a4a52e5c992a9)
(k 0x3ac9d2a4a72649f097c24ea8fa1a5ea5c439525391a164cf47d2e3792a4fd5c4f92a4c9665c94e40d1f3ac7d5297a21a7d0cf4f9d4452f43ae1a828ea978a6799352f45))))
(b 159
(k 0x93b250520ab2c74a4aaf134ac0eec54e953174ed1b464bf0c99482eeaf2989a322869f46cb92a60b1f232988b925e7a9a8ea6484990e3aa7c97a485dca5354c5195484f95f29474994c5192fe3f0f)
(b 134
(b 102
(k 0x90acc8554417ed24990635bfd0d12b5da86899faeb0f784a26aba067ea3a8db3c0dea727ede0be9fa38ee418d70f2565a48524c895d8de7e9434850f4351b2646f1f53e4fcbb57d0349d1b55d071f)
(k 0x2431f24c23f5151d9e8ba5e8915e3d94e7e953271172ba1e4695e539267593a22621b3d17ad875a9440e1e9f2248f2be8e2428794a872748f24e3ebb))
(b 124
(k 0xb321ebb14e598ef2f0bbb7a56359fa2ed17ad842a243492e49aee8f211524b9425385dc3ceb2bc4c8190653926599120897fc851746d0d4654743d52cf0895490242942112fd2ec8ca7d2e4a9331f)
(k 0x419ae2695bfcfd4351909779a5240e1a9ca628289ba0e32cf1427e919525052ed0d4790681c3c5da726192eaf843d874982a62b4867c3cd925e331f)))))
(b 152
(b 175
(b 109
(k 0x1148543cb309d41cbcd3565373f41adfa80a32849761769321c851e4fd2ce3eb72367e976809de4bc419767b25e7625c25c623c8f6831ccb312e47aee52cf)
(k 0x33c87434a147d2f05baed5f8f88325cfd1fc52aed9eef0ef2ae418b3292852eb5))
(b 171
(b 141
(k 0x24c59d3b93843cea9d9048f134878cbbc1068f904ef4b90eb52a423f3f9da3a9780f9648f12e439064f9489789e8323cf247d1215c974ec8f4051f4762ea3)
(k 0x11f29a43d1f22420e3e3f91f192edde23e6121d191324fa9a7509f8f9fe8373875284a521c21eef3c90e0ce871e63e80a0d46b7454b5))
(b 173
(k 0x2971546d0f4052b23e808ee77cbc247014753a20c9f2ee3e47a1eb72d42971f49a365a94347d5749cb52031b41a1ecf0c14b90e8aa02479125c9a6518225834b34e3f21)
(k 0x29e768f93b28d1f6791f1ce8fcb52b5048fc656e97c3c27ca39d833d2151ced4d3bd2f8da4649d0f2ae6da4e87addce5ac0509))))
(b 187
(b 102
(b 159
(k 0x969de530f4753b4d52345d0914626a5a53c5f134508ea5fa8d193bdb60dee12aeafa8a753bca18f894d5cdb50ca908594c7c1dcea9ed261f05)
(b 134
(b 181
(k 0x47d093bcff51d2922e94bf4db)
(b 171
(k 0x359475b47c414f63c9064c94e4aa3f6718c890e19a92685)
(k 0x51d3d0d0a0a8d4586a26b49c28ba6a96a4221b3d47e0aeb13940a1a599b61335f4e63e293053bd1d2bf2945d47030f7bd9394848e9c3294d53d48cb624ce13dd3d48d0aff)))
(b 164
(k 0x87c34ff27694ae2a6a8a8ca7a86c4c506eab68beafaf6b09e68c86db04b5119bac7cff41861bac593f51f1e68727d463ae1f05)
(b 124
(k 0x1e7352a4b5077a6a26eb4ed032428ca6aa0c7c1e67284a1a81a32a0cf4215ee87a3e59c5ab3c857ea76849b617b67d55414660729)
(b 129
(k 0x44cf743503026c360a7fc7c8fa26849ee7fa1f290b284a1a7b8d20a322c1477216066786f215ff3d)
(k 0x84bacfd44ccf083269a6439764fc1440e3e89842c152f485137fa1e21e979a50547c8506b1ec3ecf7eca4759fa90a260ce75a14ff3f46f8f8afc7c18e52ff45d13474f351c4f90a8fbf59eb5))))))
(b 112
(b 109
(b 176
(k 0xe6872249d0d2438ba430878fc34490d22932970890a3c7b50a1a1cc9f224ea59)
(k 0x47cff4551733c8fa062834f7fa266d99f3d0f78ba1e81a12699127fb247f8b29ca2e90a1287a260f669114857eca4e7))
(k 0x2c97641a330520a242eb3fc833e99e9392619d174a5055db0489041a34895daf43aa1e90a12819fa415125ea1a49b24b5))
(b 122
(b 109
(k 0x20c8944ca51e47d24c40e3e4e9b6449265b08a708f6279063c94a4e9a481a3ea7a26538de87a0229b2947d212f5b677)
(k 0x134e72246b4650f4847d24d01090a649a528ee8c90d3e91349b0420d424f932428d2bd))
(b 117
(b 109
(k 0x652856e851f4892949d0f2678b63b94a44a4c0e6f740d0a4f89e242eb3de1e4e912871dec487e9fe6524e9a8f)
(k 0x2dc4b4ca49a9a49dde8aa1c2263e81af4eb11fa18a53ac9d09a8f5d8a644b24465d681926c1))
(b 109
(k 0x192108a237a4c870db1ec6f4990e3e892690e7439de5e96e52974174b267a1a379b64785921c9275)
(k 0x36d1f3ac8f96e478de4494a5797cff1924396a255ce7f97a60a0c192bb9c8ee67a4c6082cac2495da3e8c986232ef2f4c911e8fb9cbb0f))))))
(b 122
(b 197
(k 0x464419fa97224af29ca940c36cfd3793a09b0520cff4bad41e6977581365697294a9275fe498a8a249327e06c110d9ea028f897224c51bc50e1e832748547dfe18a9d3051f2ce062526947dfaa3)
(b 207
(b 176
(k 0x182eb39c972848f2a47f81648a4199d2e2d952478eeb51fa739d64e91554887a850d2a4e14f52d1cf1f3acb2a3)
(k 0xa329cdb47c9d454b5304147011fcfd75a2a5aa3f21026bfd1f1dcfe1fe4d5a8ff608fd224773147313f7fa0c9d51c4ce7))
(k 0x4348f9fe8bc0cf736c28dfe93a2e47d017e96b2139c3b9d61fb278f9ce2ae4d4d5fe3f5294d4abbacabbfd4713)))
(b 159
k0
(b 117
(b 202
(b 175
(k 0x2f41acef4b90e7e8e6cf4bcb70fa5a52e5490e448f2c93040aabb67a0260a4c9490e7e9128b89724d1721d3e252c924d764bd8aa3)
(k 0xa380cbe56919de64a1293bac05ec92f47fab9ee548b72f5266082f696bb4d527908eb50cf747c9d51bfc485527b9d68096e16e22df485225467791f115210a342aa592fd))
(b 109
(k 0x9d62a1f4321e398b6101828ce3c96656eb2242a49f9598b0310f3992e43a063d9261650a2a512fd)
(k 0x1fa6f25c44c7c50dfe6d9d687a0693b2454917224fd1e4534b8debd12e4fa1e3998a498de44a06c1)))
(b 109
(k 0x216570d27513053c345327e8642942ff47c112cf2851f418e695c0c24cf64190aa39125ea3efd)
(k 0x5b14c89105429124988fa0cdb1062b926fd4bb240c6c914c47e067ea52338637fa0d2eb543c19c7d14d2b18c9f75887d0c7d18c9f7fa2e49a06c1)))))))),
(b 124
(b 192
(b 78
(k 0x3e90d454b3448da5ca04a1902449b68b2eca30de19dc66da1a3d8448dc6d598369f4894bdea40976930f31f66a9397651aa4065122793a5f9b6044b365e375989793c892fcde22f4144e1a97)
(b 141
(k 0x6730acc7122cb905b44aa4444a940c5959a5cbf)
(k 0xda930ce97a5c8d282892fc234723d9c6549724c93a2a52744543044d0552f92e426a8954972282894d4bb88c85025052750ccd275192327587bda551a0c4c590f32c902388c28cc852e5b)))
(b 182
(b 82
(k 0x49cb42d22640cf43f543124b3a08f2f7046be5fa67a2c232e57c92e67a84c883ed1d6360545a083d96a330d)
(b 71
(k 0x7b339a4592a47d2e43ca8421a96a25524d54f0a47d469c65ca042aa6f334797ba32508594861a97)
(b 181
(k 0x2869d4accf59d191f48b28422e5e90992fd)
(k 0x1e48b25c8132415321969a4a0935899ea679f2a5a329e92d9182e4cd34bf65e0fe33a5c73464bb02c9ed9289958bc6d0cf509264095233c379fc55325094852f3b))))
(b 167
(k 0x8184a06a196687bdca692f191d6a68e23697254819e56971b489bf8891c5192e6cb0d)
(b 157
(k 0x25aa8bdc2a294c0d358a85fa5c1a551a0a2a8122d2b7b9ca4d4a94a497534389524492e8ba07414ae1b13)
(b 197
(k 0x1a4e2932248190345ccd3cc79425ee7e9d68ca5c40e2a96916909e64e9029a82596640a5deeb9079a5c891c5ee7284ecdd093cd033dc712262aa9)
(k 0x4e8b654c54f34d4a0946f73ac25cb63693a548ff0d))))))
(b 196
(b 112
(k 0x1f4ce4096a8d2eca320ca11c409b27378e239469398aa5da4c3f9463789e8f064965264945b134c9328aa1119281af94d4e51f4e289)
(b 100
(b 152
(k 0xa33951921a8cc84bb06f8c912b74247e89a5d8339e45b1a4734450d225460db8aa1a5dd452130a12f9038db5fa7289cbf6320419c8e2790a8dfd430a9845504194822389a61ac9)
(b 132
(b 134
(k 0x1121c8c7432ce9da328ba1e9b9bc714240c31950ece87a763883c8c30172bf455d767291248e8637a230d)
(k 0x69079184732247e5dcbc1e5f28c976278e6eb4242234b518f25d881cbd0d30a125b0b6b0976348612eca32247e8f))
(k 0x3e934a53248f02a178728904bd67338e6e52248f3497614644d0c40c6189b952b2ecb6e301299e6740e5e908f27c8e20e2f97596e28c7d1bc0fe4a892051eb3)))
(b 88
(k 0x4948b1ecb71c48f08f5ba1a2a8e2b307c995169ea1ad9055928ee4ca1a4594a4784698502b912f8089a4447f4d45b4dcd95047ca3d0d8aa12c7)
(b 82
(k 0xca5998e8f084b1dfa77a2271a2d0d2e4811544bc6f4462a79a12718791fc8b23d46a1)
(k 0x212652842691e459425bb8c4196e449023e4f347992b30c266b640c93fa8c792843e459889128ba3d096eb1cb9)))))
(b 178
(b 134
(k 0xd9529947e9524bb1d0d08cbae1a7e91237a5e54a2293)
(b 141
(k 0x2326d444972842be9359a329acbcbf)
(k 0x6ca5c3ad2e2752b3ddb3511ea97c647f0718690225ca31ea6c9852f2052626ae3464f95096c2332549aaa4b9029a84bcdd8e53539494c74853d26aa98690d4d4d94654277)))
(b 169
(b 112
(b 180
(k 0x93a34da418e6448a2408fa3f91f5524ecd272af93b1fc731f6868b97741)
(k 0x24d2750e4a6c943110a0c848f45e7a2a9391350137526f7394c70ce2d8e6408fe47912113275994f5ec9d4852b45cdb9784ecfe9593c731dc9d07149a268715))
(b 154
(k 0x4648c91aa1942f524a8b9fa9ba8695a0290acc1ea8f1e48b8c8464bb478f3674acb345c8b92b1cf7)
(b 136
(k 0x49accf52d44482da4d3d2851a6c82c8e33d1fd2f11)
(b 184
(k 0x4ecb33641fa5963c448d06c99c974e8a8a3d666491a50d672ccdb3f4c988a4cb52e4116d9bf91e7b9374acf797a861273d36cfd3bca188a3271)
(k 0x223253acd922cb91846501347b0d75a0228dee3bc5b59cd90977798e599b24d28ec9888b3274c723d191436cbdc50e1a9e94692c464293)))))
(b 88
(b 180
(k 0x364a94440f6727199a33622479ea13934d04515143954c4cf31252e60623c895493a88b3c3d529bb9392a6821432747b419d8973648f2a5d613b75c94d93d519206ca0f5555948f1562321)
(b 164
(k 0x1033cd1943ceb44467a226da968ca6e7ec5513)
(k 0x38cb3809ca88c9438c7125c5b366069d93a24b2188c54404654449723d9a908aa548a92cc9315587a822ac462b3d2722333b44642899fa2232f48d2b3fd212cc6ca5ea09670344c4d56e89bf62ac7)))
(b 97
(b 95
(k 0x1951edd25ccd43455026a5cda479020b68132aa4f31528a83246f0d4bc889b48f269b238a4a1ba81c9515434c9364c293)
(b 102
(k 0x6d8196a8891e648c6799c4a10269923fc35251418694315149a679aa4504a14449a30b340da6916cef2b8759e45461a8a9b44462a7b8b25b3ccd926903364eb16cc2444338f30d1859293)
(b 158
(k 0x44cb630a4ccd3047f33cb7324b51132da1a64889c55455a521334d2a9)
(k 0x1013cccd4342469380a1a223732d4ee16b258b8c604d36902a9284611e66a6f07ab34ca3c88a5b9e6388dd509160d2d93243923c1e496f54945b0798893a479bc71125365ea64a1a639852719))))
(b 214
(k 0x8691240c0ca122cf708f77bcc25deecd16663942dd08f3d92e7b8e212f8ac0d8e08f86c84c93ddb2930bb499c65087ba4a86a4ca1599165c87aa4cf34b8479a7153758e59)
(k 0x16d765991e3099272a4ca14d48b045b25ba5b9420b644c55214952672b1c5d92637a6a7293a115899347710d899fc88a1ac944aa4b90f7435520ff0d668c27985b4bc713349322cd33ccbf8a9de97))))))))⟩,
⟨(b 123
(b 154
(b 188
(k 0x3ca4499274691c4618ba0e81c4831ddec6a3b8773fd214048fa87054649a8f07148a3e9309168a721c5261e9020cf1f1c4ea293054bcba87)
(b 116
(k 0x414b67b0593da0a549d5011842460a7910154a0493)
(k 0x43b8505082b850e40a128c8f249a0242511464e1b296c439125e82ccf230c952652cbc4650e5e926c911987a4a799ee10e26a8aef2dd3d82a0290899c45310bb193f4134f638a2254c85c28f)))
(b 166
(k 0x2da1c1c4913a9273b11d43932489271f25e3c9623e9269d0439264a0d25b86a0aa90ef8c90f404ef929fa8f8b2cbc931c5218e843c74ef5260a0ef1f4ec1c676f91528fc861a8f)
(b 142
(b 176
(k 0x21a3ca74b126471204833dc58aa4a544487a4698a8a8d932869011d44d47e428f)
(k 0x404894f443aacb74cc2463a8da1286c8c8ea3686a12fd0835890f1904f5029d979565888ebdc5891f0d4896f0f088c74ca04d86a3c771856238a3321))
(b 169
(k 0x36612779c24dc7186a1f3b071b3c44aa9c211e83244891ce1a88a0aa9)
(k 0x41a1c338e290a3cd9274b4a0255a3a5ba22649a6324934f52f8490d3dcb7879c224c3dd118e9948f21ad3364434fa549a67eac40a92cc3eae7b8e288b8642e3)))))
(b 165
(b 154
(k 0x55c0c9da7e66a8b114052f3dd35097a459b09040cd48f6691611f1170c841a4922e87e2b922232691ac795990117509465032069fa6f113d91148ccd4cd214dd19424e31d)
(b 175
(b 136
(k 0x484ee8f2cca124c9913d4851e459267b0e1b2a0a809658e87923c711f4612c67a91)
(k 0xef4f646d10d1829c254d5d090b1829ee8ca3a6c9533310e8e916509625b846cad561c57a54d149314382a8a7baca9ea3b21))
(k 0x8ec052f20288a3a912468c83da3d1f244b182877c05118d93a20aa6a3d3d3640c3053a91eb12f642d10b182a22689ee1dca12cc2d95650a3a7b0b15a952916699309)))
(b 116
(b 87
(b 153
(k 0x107192a4bd3740c30d3499a7e9bb2f232475ba92952ab1036895240de64fdbb05)
(b 171
(k 0x16e6703c46e0a909225f15cc90615b992990935b8be4491a64922ff1e6669ee0c2991e4352048b6e952ab)
(b 129
(k 0x8f79a7693cbc0b25b1351f213fc799bb0532493206909e6879ee6e9fe91)
(k 0x2d90286a7616c81435fe3393255c24261799ba4152158e1e5f1920fa640d5ba498d2268beffa1a74152f3558ae7f9ba19b8b3fe06157094850393a372b))))
(b 99
(b 112
(k 0x1f4571dcdd3240de564787a448928110d79a7270a7a929f27ba5206a5b0dc490ee0269)
(b 142
(k 0x610d213a531045f194c226906752843a8ee2b81f97449418fd20d1f1dc8b90a3c16d3a2988e1b86eb6d2b49cae06e494195679)
(k 0x1d47d4243a91ecd1e493093374aa16a811d42ba0c408eadd30841bcc93272dd1d4f28d)))
(b 105
(k 0x1a2868ce5494240cdc1991a339529dc7c99092be505469b254b6c2427722c611e469435a23e9021dc7d548611dc3f10c991d51a102dd26493484f317c694eccf43)
(k 0x234ab2849909520da2299125488b204dd2dc256dd3b8f240a1a7e95c7546b6c103051dcdb468d249916c1))))
(b 130
(b 99
(b 98
(k 0x414b3374cd384d9474799f26ed341c5e681886c0d273e6567ea1e5723e6d9fe93a1e8d91632a0c68a3a128ca6c86ccad1f7096721)
(k 0x1d420a3d465de094751e61a24249708289d4dd274831a4658ea1c1c4358e9b270a2c1fa7b05b3a9c556a1))
(b 105
(k 0x23c408ce1dd0d3e51e33264735cc47a764c9ec8b0730d86633c7c4851e599a26c8f6db11d40867438d23a96e3e8f26c81cd43054852529a90c34d94791743)
(b 117
(k 0x4aa1c7904199e0a468b6409f2a1079bbd6e90a1a7091d3cd0349d1f46d218286ebbce1435f28f)
(k 0x8b82956024a0d42ab2dc3760a9796e8f22cf66cbf44787ca84ab254e20f3559f2a122d1a6c886c84a12ad0322cf6db))))
(b 95
(b 129
(k 0x1c4dd29cbd2643765e909b29329449b240cb05435113dcef6883ac15034359a242e144551464ef6e9261d4ef47493415e68f)
(b 117
(k 0xe66dc0c475b692a027eb74d947c1363a54992328f940d1d6d97a6c8cd40c393e54993cac4896e0d23d922930e140aa4b63745d1f4a91949147881be5b2ff)
(b 153
(k 0x10d2a454922819260e28f3a916cd3bd1d0ea27aa1a3e0a7ea1a8c916d116a5b9263d8499ec869de3a9c48b3451e54bcc4791923d21389a28897e4cd034157b8e952dd)
(k 0x13338d573fd1946cc90c23d8e2649b2548ee1343f2f47710337939162048f3650d3f5fea747c79ace8187e8d866a3c50e065a9ee7111e328ead112768a067c9fe79aa4dd95845a4e713fe3e91))))
(b 88
(b 207
(k 0x434734ee42e344427aa79097a49a22242d94e9b6f941440cce8fa22122e14150d47b341f2bd9282dc0d1f1d4a92449d869c2f3)
(b 193
(k 0x6716d1ac13e5372dc2065741836b18661ca5e35932b312659a6e7b08f499de5ea2254a9c23d9a2cb1f79a128895291)
(k 0x2463eb2bcc54cbcbf444d909149890b6ca73f51e8f9665e877add2f16e90a3c372fde611e88b6df319)))
(b 74
(b 186
(k 0x7cc342ad0e7c91ea28ab3e52690bccd910d474bd43916d108ead5163d9263394e528911c505544f33e51e59b3425ef96d836ce2f94cdde6497e9a86da4cbd929a21b68f2749121c932cc79a863add)
(k 0x10908f609b68f82e9026d8f68f11f47a44a782b449327a84a428e84f6ae8f47e0acd14297898a0aef4797e4992b40cb34953720b1f1d63af3))
(k 0x24cb51c467294475164896e52b7439a74485b67c9264e9fa1234d4dc9d3f5ba329a68f)))))))),
(b 123
(b 183
(b 157
(b 174
(b 180
(k 0x2da748f1f4a7294b10794b48323c691ed8e88a4c3ad414b6a643ce644887926a28f41a6832d2c4b6a9)
(b 189
(k 0x2245c65a9d2ac952646e9a2a8a2b1d0a996a2a93)
(k 0xa0c74a934c57cb69da7f2d1155489268a3a8112143dee63926475d626aa6c551d9d81ba5bb8a1e4092690a748db4a49849dfe76a8a1f534fe5b43)))
(b 168
(b 90
(k 0x4b51d3fcbd24cab324eb2c4968b64dd2d3d8d625b674de1a53af32b0a72ac935e8ae359921a2972f453aa49924c9b41)
(k 0x49a942e90e498c62b9064a92f2b1a22e9463892610e9d28c9337a1a4bc743d90e4b92a4c87923c9321c974ec3c1c52647a8644826a3c5b154594b4a51b4a986a56a7))
(b 173
(k 0xc7a0943878a1aa53b69c55113844ea2240868a74a32c493545bb1d05454f415493a8ea7269a1f0d)
(k 0x135869849d4c51f45c21a8aa06823ac112a93453986a426ed05155392d4550d63875c35154b51795be51d))))
(b 142
(b 164
(k 0x7ba9cab21c91264f94b47b9f296a8c9d2c429d023da5e559464c92243a3a58b74275069693b51c6c1ed1e559464b94186858d9d228f86724433c7d2f1419dc353b0f)
(k 0x10211f0f4ae7abea0253a6a50d7a25e8f29ca54ed2b4d65a12240a74a72663af708f96a328aa0af12c50d))
(b 132
(k 0x84dac2469a499032d444ef43421e631b03fa4dcb4345449a8650dfe54902779e24c892d0d113bdf2dd)
(k 0x10d4ec6df2810770d46b425232f5ee4b41ad6b29a5653c950d0a7446823ba5a87a028a913431413851572a571b7c9e2a9))))
(b 187
(b 169
(b 95
(k 0x3989a888e249accd934449a5a958a2dcd3339a428892d20d2140aa497)
(b 103
(k 0x346765308f59a04971c50f05b3653a889e258b1ceb)
(b 71
(k 0x49accf124443d5259a6e9098e789552cc814949749a740eea3bd851bae5621e38a3c935783ad032121c54c3cf30d9808d93ad1163a1e4ba4d3b430c74789e319667895e102a92cc78992c74ea5733)
(k 0x47cb48313c2a53a57966959e2734ec2cd5e48863c3d3750c1355263a1e499cd3a78c8c4e91e3cc8131d0f4ce7611eaf274c79182990eaf244152a5a09b247a74e66b))))
(b 166
(k 0x25f2d414ef2641bd1e4a8f65b9224c88fc85052452e918e154c3c256424c9664890d4b92d5499e82b4ca09d610147aa5332265e3b99e5ba0a73)
(b 157
(k 0x27b5360ce152d21224eb2650d0434967bb18d302dd3e3a97cb64211f63a4c812c5092cd9225a8723c932547b4448909963c7d6f01)
(k 0x96a46a9c154b4bc7768c3c23d2b3fc4493291c04ef4253368bc4e1394eb))))
(b 169
(b 117
(b 100
(k 0x2251e549032b3ad110836c9ee928864a8fe1072b5ecaf595113c4b644c043ae024dd2b3c62a84a32c7)
(k 0x23c71a29ef8b3cc0ca8f6ca725e98e8893a969e72110280af663a7eb38454fa54b64f34b65644a0c13a739c91f33))
(b 132
(k 0x24c46706499ba968c27fa7a8aa6e2465623c99274913fd15bf94c1cc8178906959232f02760288b652690a56549bb43)
(b 152
(k 0x49c45150a98aa132b51d2f047c5511a1a12a725e0fb4390825a43432452701)
(b 142
(k 0x256478a716c7f25c9120efe5894c47a82829e658d0c95895b75129f88156d434e9e32f)
(k 0x43cbd14eb583291e53244b1928fe448eb09d2d912358894adbb25a18205269692c95a447f29c6f0732694e103152d9229d0539be6e3f88e1fa265ea9)))))
(b 142
(b 165
(k 0x4442cd1e4b92b213cc90a226eb1c1532f2dcb16e8195228f20475909e701)
(k 0x244415fe9d4b4892549929cbd294ab2dc4cd9e6e840abccf21c9525c9d4351f2ac29a5e959023d9564ba461eef42459caf2a4b1564bd25ca72acb787bccd9))
(k 0xa0abcbd21227449c24a94447b1aca763bad1505355f0154afeb5a328ebc5053bc07349c045e91586a62a8a030f2265e4ad213c5665bbccff30cd9)))))
(b 119
(b 187
(b 169
(b 99
(k 0x95aa4af063a5d0e226e139470bc55279973213444ad2e54962578dea7a0c2991a2242065af11bd5268b344adde8ca86a78776792a798de455113bde271)
(b 105
(k 0x4344692ea8a8a9d934d931c46902a8a26638e13667721494639b2299724b8ca39a8caf0536c91acd)
(k 0x2e75308f5491a639461727331d422352e31c7323453205132647137897242c71ccd34048131bc4152d3508832052e399a2cf)))
(b 166
(k 0x1229713a7f98278a34d34bc73)
(b 165
(k 0x4744884851f1109145943016ca128982362711404cf27a889a689a4284a4552cd2e4c7)
(k 0x81058a449d06349b4186a0a970e63da8e26ef33cd93850904bc7c7b275a2609868684ba449d5447730612eb))))
(b 142
(k 0x147294351149437a4add047a3a814490ef714e439323193a4b87b424f9418928ef2712b92be522eb023471546829728d2f414c38a96225c8d5ad5f30cb17c81ad4b29dad2f4064eef)
(b 169
(b 132
(k 0x3c4a708d6d94e732741a50e458a67590258a56630958fed68303bac5526e8a91847125d15484e5b5830b74e54568691)
(k 0x17b45a353b23ca10e2399069da1a2d68329c7312e589ca9192aa419d42a191a4b93a48841922e53c552b9))
(k 0x122f145a56dd12f78858cbc6f2f4eb122f1445ba7f9caa91fe519627789fcede2c725cb9))))
k0))⟩⟩⟩,
⟨⟨⟨(b 197
(b 78
(b 154
(b 167
(k 0xf1564f3185014643c53e378c28b1e4929e694a323c4872cc4d1d4b530478a32af3363a8f119708ca114bb8ea94119564c301929333063a749ee93)
(b 182
(k 0x4ad46eb2048b24d2d35cdb02ed272d80a3e6dbb4112bb464a396bf491a0666a6a689c20f7632d54348e5af1)
(k 0x14a599fa91c050f3449d049c75255998f0309f2ecf1274a3809fa5a81765d2c91b1d20539344e981bac26b0f80a528c881bc43051251b8cd18e96aff)))
(b 149
(b 166
(k 0x2024958a744353a43a06b31ece32028fa4a5d9c6930fd40e3aa688734cdb86a5ce1)
(b 175
(k 0x126c125cd1234a30d1809ee4b9c286a7424d254f60263a3e8e824e5acd7ba1ab3)
(k 0xcd80a7a5a9868e9c275a1f1b3dd3343419aa58084495e937e92e51b8c25afd49a4a7ba1e0918c2b32ee5a9309359b34c32d602ed)))
(b 119
(k 0x9540ceb25c81b44db02695ef5479e24a9466383c4971f096c1e6686b6cfd4bbcc6192e4681eb1fa8a5d017995e2759aed)
(b 129
(b 157
(k 0x23a894cd233d4476927ba5b0f3c51f08924d6296c4422546529620db3c56257c6d4315ef549c042c94a4f91a3e95e4b9626892624ca52c5022a278cb4af50ccd394972c49703)
(k 0xf668ccd1b11f99a86475eaf3204465eae90b1809767aa7a7090303202889b28192e9689ec6d2d68880acc80b1cd17987bd450150c80a530374bc41d2f18d84ce4aff3d5014b5e6db))
(b 109
(k 0x80aecff8f84b60ed34cdda879d28da565b1d2949ee8fa66839e62568fa144b7193a8910152de28390159a1a7e812d0f2d334f35d9c212d7299a61aa23e9f6e33cc24ce596bb63f03)
(k 0x38c8f3b49506749889092bb63e47d1293599a23d91a31c353a43eceb2d1b6a69869c98e74a4d3e25a6dc94eb40c92bd4d93c47b3453a87))))))
(b 167
(b 129
(k 0x4bd8e1a9d36cb3544a2b448d254b5294af087c653a599e27b96a5791a4aba425e127ba06439a2338b23a9164692a4796a57b343a503789266d976dd)
(k 0x1d49331c274c26d82eea2ed40cd18f89d2ecb31b6b14ac8b2bcf116278976a52bb741e2dd3a4b93ccd147d0d4e92ab5))
(b 163
(b 119
(k 0x45a8c1bd0e409b25ca748d)
(k 0xde938fb1c1023b599fcb91ec7521281a223fa2e448aedd0af789761336392e5c96c3b22280a12999ed3ad704e9263913a999bc5725cb6177670591bd8f43258ba448438b23ec0c8946d093a566a3))
(b 175
(k 0xe159a8d3353c7f12c572152b25ca198e5892e40972689cac10eb689ba409c272b5cbb04eb5ca568946498e247ca31f4af2c48922c8124d8e0aedd4f88fb4d2e0e9478fa43a8cc124c9739566f1)
(k 0xf6d787bccff0b3878f68d8572756a1466ea74c10a380982b318eb50c16e9b66b96a7b99bac89012e123dd0ce9a5889424a315e518f715b19632bd6a224d128ce921cd716d1f04b51ad636f1)))))
(b 159
(b 102
(k 0x1a2c70fb3b58e669ea2bc7c27dda689ea6f026a4e22439f62c8185fe7ac959a6192d3ed15425a281)
(b 142
(k 0xea33a74c715421ebb2a887945193a99a9f11d3d4ea809022228aa063f19cca63a3c0fb1ea04aa7aa3a3e90f1f52d3a9d2222f13d4fb20ceb32a94196128091e276060969d2147b27e1eb1)
(b 132
(k 0xb2a32c509224852bc9507faec754f91e75a3a7aa1c710bb438fa378d2212fb3a4c21ba6f1d469519ca93)
(k 0x9ab16ea3ca5254931c44256207d58a04c337471928ea7491e4982bac4751c47d88a7c27e1e5899a8194622a669d440d0f3aba4b130d1ed9))))
(b 167
(b 154
(k 0x1846d1bcbb0da1b8c29f254638ca689664f95e22a3c0df19474532ec92889a2a518e84a228fa4c3090a16a41964d14e8752051a134af31cd147926b1)
(k 0x444ed13ae936d0133425d093ed514990e2c8e25792a4784924c8d23cd90b2a886184a5c711d4872559a11ef125da213a86966eb4748d254d92bdd2c11e257962b5))
(b 163
(b 117
(k 0x75a4c8d609fe8b9de2b9ec0a31f1f44512d466e9b68925c04bc5e728777a22a18c20c69323c9760939164dd24d093a54703)
(b 132
(k 0x2cccd3add1c47d224af27c2edba4794609f7fa2f331ed3a8702d9f62a9708d3750312c871ed3a3f91212e9d4cd032254693)
(k 0x11f2db04db224bb10e8f8ae3f9469f2860f6d71d4871fd021269d468ae519a6972d447840d9a8f1f4874e9764f8d32352ed9)))
(b 175
(k 0x3440518ad8e5c8ce4692e9da1a5642a364f8c11847d394973bd2710f50c9695a8d66eb2ec11f57689468d9b25892628cd15c8814b8e21765747d3e344dd47c759fea325d66f1)
(b 165
(k 0x59c44c727c21ed1446c67b18eb525c146d15987e388ea6c9725a8f72d4f64552f43059a8cc174844c44ef3dceb688b95a92f1b)
(k 0x2367b50c2253377b6cfb2d5170439832b2d509b186eacd1b274c1a1842c049d3051b36c5898e77a1292b7666eb))))))),
(b 71
(b 149
(b 102
(k 0x8fb8d1b42408ea2566e3999b65abfc8da86f1050d1a9321d3a228ea43509638fa58bb4102932c475474c74e84b789c2958499c22a8c2810b1719e670a356703)
(b 100
(k 0xe681a748d0e53ccf14e8f6b91c52b2ec2863d91a9d265dac738c889d68d9c67f830bfe6684aa60faa31fc52cc28d03b3fa0606b3)
(k 0x59a04992e47d234a309d36543769d63d9fe709e6579c687059c6cff719d64e9c26d880b44b331de21ec9d2c41953a3eb1dda444f12643c5a2469629d28c409c2519623eace068f)))
(b 167
(b 129
(k 0x1da6e93a5c8ca6899a812644e85d9b469184493c43d4f8ca871c4b31764f95e229666687b1d4fa1ed6237a3c850756690e638cd68827c34b33ea125891a97)
(k 0x47e4aed38cf140c12576589063d8d2308e26d9664291a274c72cce12bc4513ab147863a74612ccdb47d1149b7497))
(b 161
(b 119
(k 0x23c3a4ea4090e9d1a295a3e78a84345023cdb697)
(k 0x9e8ca509270f1cc49902479764c9073650e0c247a845ca4cd921c9f51c044f9113449927d1e20725444a338d26dd0752e47b4cc454f8ca59845194992751e2070d0cd86a053336d2ec1))
(b 163
(b 173
(k 0x266dd28d031ec6390e478ca18e8123562c1072a1c9763962869d2b5)
(b 182
(k 0x3c4bb11b63a131f23eb509378b74db1e211f4b91ec70f11d53e8136c8d3e8e2c1)
(k 0x18ef180a1d290379d58e5c94294a8c25d3a11b075a8f65d89f40c9d25cb11024b9630760b942860e8688725c6f1c5091f63e5d84392e509e30740d0d1ec775a91f41c4392f0d3dce1424b160b64dd)))
(b 165
(b 175
(k 0x599fd1f11d88a52979a6809fe276d939541475113fd8ea318eb5162639725992e7f9a2c1)
(k 0x11d10760b64f7374b1bfc335828a8b1a5a8f13e59a4dba50c443a58e4bad428688ced46979ca7f8439d2c725d6b1b))
(k 0xf311f959d27988ea8c277338fb66026e9ca162c110118d2b4f88323cdd59a1a6dcccaf285fe09341c974ad0aa309723c931f546b304bd45fe2049721cb172a86c181b8cb5))))))
(b 85
(b 167
(b 119
(k 0x50c9511e639164391a6c97268a752b)
(b 129
(k 0x971f4af18475234b91cc812148b25414de21da1a4b88fbb57624d0d3d83ea3c8725c969d07b4e9024695e429163cccd4252eb1)
(k 0x23ec710e4a93e40a3e30861498d60c29d31cb32bc6393e5795cd11ad1e1648f1ac6158b7497)))
(b 163
(b 119
(k 0x22d46f123e1e2872c4e563a1a889729d)
(k 0x25cb125851cbc670ed3a5791a286c72358208f63a8cc125c931fd0159c0c065479263eacd46379766b9b6890876e8ae3c450d1e588c25ca74952edae2750f255173acb311e49ac5827b))
(b 165
(k 0x27c31d4623d664fa24970d95793e7b0af63ad435cf6619e674a3e1a30144843ba56b1b0d768a225c9262052e3891f4f9b21a2dd31d015996b03)
(k 0x27497799ca959766db5c3446b1ee365992e6d909404b536e660a32596a60d0c589824b90e70ace06eb))))
(b 149
(b 175
(k 0x78b1c812c4970e357b048d046bb5436c9a2789025ca740ca3f4792e2a902063469b40fcda1b89e891546720526b3)
(b 171
(k 0x11e44a4c2262222268a251eaf2e4b52c40896ea2d8e599625c926a311d5996a97)
(b 163
(k 0x3dac424b014452658accb925c88a02c73641b29d438fa5191e5781ed1ab3364c728caf499630d)
(k 0x25b1b80a1e869d6e3274db21a8fa468ba1ef318e6684b4b147c048131da25a9e64bbc47996a689c6a59629d88eb8cf336cb19998e8687baccb9344c743646ff))))
(b 119
(k 0xed31c3c5baa3364b9344b11ea9291623eed6ca2278962689729d0554698e61847bd45921de63f5a297)
(b 154
(b 100
(k 0x139494e331ca3081b05e2769fb11165928e2639d257a22f5)
(k 0x2cc9f184224af889ea4e83c5c3114e4db3441eb1d4b5e2c74953e8b1667593e146653f4af88875194b32bc45464cd7a845946592cd8e8f))
(b 129
(b 167
(k 0x38c11e588ce7b4992eb347c8540c0ceb123c6149abc7690e818e279a3a689d2464e33dcf33a5269f04fc7d0f1d465385da364b9749a29d)
(b 163
(k 0x4f622f14053311187962599e67ba027f9ec4961e80870c458e3951b03)
(b 157
(k 0x2029da96ff364e54dd2f41d1f08980d4c126d380d0c365128889aacc811adff330b1889e72311d80a2231dcb03)
(k 0xff03dc461e80847995a26389d749e644606f1384e516206b87bc4f3a1aa62cc7b99835acd4320606eb))))
(b 109
(k 0xeb7e91e749e6405e27f9ac0faed3fcfd5990a4e9867b99a799a27488fb1cb9444d9345e2890655997263a1a3592e494b934cd9809c23dcd33b421a7d878449f58ee51daff45e3f03)
(k 0x9f023dfe92d356646a722b3254f9a613ae96c857b8cbb63a1cb1))))))))⟩,
⟨(b 169
(b 112
(b 95
(k 0x82a4694c0d0945d1147cff4eced24c7111e32c94328da2890e92c041b5c23a926479b2b9)
(k 0x27a9724b014250d0e172ae41f5c25daa286a028f06e09736a144b3fe0647a8e5c8ed2ed3b46c8f3fc9e1a4b94e880ac49313c299762ee365c9b6565b))
(b 105
(k 0x1627d0751f562329023697a43a3250916d120ced24c0ca89479625e9261a8eeb311bafa8e1f49e4588b12cff5f827a4ce68d02da4e32b9)
(b 175
(k 0x9303e7d3fd5f2844311e5092646b0c4f0378dad25c90a972ec7d8258dc97598ca458ba3a91e892422e9a21da8a3b92e28ab3668974991ab1)
(k 0x3b94c8325ca11c4b32e47312c86a42398ee4b838a9d7e27a3c0d61f4b986399663348f30cd124d631f0a5a2519394975388f394975084ce02458eed11cd6311))))
(b 124
(b 112
(b 95
(k 0x1022fba4b9514435e73352c710928ee72aba8a3888686c0c1d46e408ca2f8e2ed)
(k 0x5d93c21a81a3684a1eb140a322992e5d9e25b324551dc424e9b2919919e6589692ecd14245346d0306976ac4e93ce1a6d))
(b 105
(k 0x209ec73204b31241a4f62491a5f86968ac42044a2a9663b4fa1e89a368ea29916892ae78912b9)
(b 175
(k 0xa125c1f4f24092e5b2ec43071509cc172a71b92e8919a689721d512468f6096399c483235760e67121c792350124d86ab0812d966368ea1e8d23b9260d62da04734691206e3a9e4696892eb1)
(b 168
(k 0x1244f16c732fc43c8d3447124d5659b0cb914c24e1276a2446d0f424f2970f64b986a8a669083c9027b22c9325c774961216c73225dab1)
(k 0x3d89e29aacb91dc7d25c298f650956389724b9d4176d1558ab2c49713cea769131f16266a4211d3cb352584822e3ac30cd3c8d2b12e497879122c44f2fc8925ddb11)))))
(b 164
(b 160
(k 0x21f3b24c619e3033b569093475e286a329d25c1e2a892f45269197688eb0d51277195249787a3c83)
(b 166
(k 0x8f25c4952f8193a9dd453f43c25f0d4ad01479264b838a847524c8fa5e3a0ed43cfa8f92b0c8fa761393ed261e95823e77875448d27666234a124c7d25cab20eaf19)
(b 142
(k 0x4e95757116509624493b3329cb920c4b858c447bce569414b4c35864ecf7a8888c8de30f)
(k 0xb11ccf747c7ba7c8925e2c51127c97274fa5d49fc45290fa4990e2e8e246c9497039944495891a3892f39819294e51d55499434389cd2515186a324ba728893a7d1ee4ea7288a8e8fa361ec3))))
(b 174
(b 100
(k 0x8bc94a91b47520c1858654c251f0b154a12619ca8caa25c96551d5147c833de4aed1254e97254bcc2364a15f2dc9566225525597303)
(b 116
(k 0x4d509194484fa84aa44d14d99a7292a8a8da421ed2576b0d1d1397b86d1a45d2060622339364ea2128d96c891a552cd222849331353a47886d5cab336065484f892750fa328ba8f1b48b2a642d1)
(k 0xd10544faf34851e818ba849720b6f354c348b4f4cd047acdda2428f29da2224ed5499a650f34797216cf1465a25599a1770d2e48f22d3e05b36aed192e4f32ac485a279a255275)))
(b 134
(k 0x43d3e7d25f094ad1b4649311e589530d0e110543cea9f364b31750d3950e1d48f20d2e328369d465224e5435528e9554f47d5b4bb07a3aa5ce543526e9)
(b 112
(k 0x6f45d0307d70c3d111730d39432a3c3cd7266ac67481da7a6d2761e0fa749b5da58a1227a869f4f18196c40a1220a8c99a7568870bfde60de933950d7489d1f46d1ec27b393e9ca4f1bdda9f)
(b 105
(k 0xb1088c36427d2e4234fa5c912f31942249f3950d43d1b438e640ba427b23788fa0ea8986a3ad1)
(k 0xf723d0d194930f12250e4ba221f4871c4d14782921c8d3b4f31da86902449f41767325c3b14c9e46b34710f629896933aa7c3e839ceced47c8f40d9a8dac499)))))))),
(b 159
(b 132
(b 160
(k 0x693aa7c7f2bc952045a906a1050cde8b9654640912419768f)
(k 0xe9f0893c4a34f89a8f8de5a92a57a1cb9059418fe42962a10d238946358ee47d3f4cd2311f37a0e50cb4db268759b72b5250f40d3308ad268608325ac4a328485a2c7c50cb1bccb4b297))
(b 122
(k 0x75b18fa9723c358b6a12bcef0a3328fa09aaf28d1e1946140d42e9)
(b 167
(k 0x4b9d4a14a425ddec32751109f5894243c241f53a478e24293f5092a13558c7d234951d2847d4252ef30f1aba1e8e96ae913a1767530c8b4f8a511d9f8ee35a3c8b1334fd0245a7d62dd)
(b 107
(k 0x36d150c357c3d3f0a5ab90ee90814193a8183eac52d66840cf487848ef2c5e643cdb205bb251020b1879d42c61e8b1861dd334b5625da05ba388fb11)
(k 0x4749698643a2b0f27e69a5a08358cb5b6f344509)))))
(b 149
(b 142
(b 165
(k 0xb334cac7b47abca325c9d1135191e4eb1c99)
(b 161
(k 0x469fa3da5cc12d48722ca326416d0f46e864ca9e0814796239d0d31466269d)
(k 0x26681a3cfd22d0f21cb10b652a663f8b540c7f4b916266972351340c7f1f49922d62ef21e8181d61e9d4acb34791f40d0f15d2ef3)))
(b 132
k0
(b 117
(k 0x3845092e8aa4643a42849ee99b348f11e4b94299847a84b13ac878dbcc929fadd1863745d46d1125d1a438e292820d42c31f4892c4a51de9721e5614643cbc892c5250cd40a5e3b03)
(k 0x6ea947d2048b284336068488d1ecc302dc7d3a0f72b495b65aa92f31c51520509384e53f50334e3697))))
(b 165
(b 142
(b 164
(k 0xa3a9cad1526428e26e948d013d44fa3e3fc0c35a263f9ea44cf58f966446470f)
(b 174
(k 0x28c873ac8108b51a464c9d4f72742246ba18f61fe464ca3cf5)
(k 0x43c3ac4c8926443a3e4c9629ea5247b1c7aa9a3284bcad1f4a65a0cab91fc7d23c971024b8ff0f9e88fa2c9d12134a3c4d016c771f4553e26a5d8ec1)))
(b 160
(k 0x21e7aa528aa0251a7c8f10175a06b304d3bd023f89f40cef4047f13eeb0565792a4ca42b52750e0b6b51212ca7a94a8d1ec7081818fe478264594092b212756a3e88a94226a028f29546b9)
(k 0x10f28d2f3d4b54750740447d2e4091e508ea438b38a8e25aa0283b34b931c28475a189721d1340d236392b41c9587512f958de2dad52e0a197ad50e4eb1e2a598a141c3ad1f48d0ec72e602f3)))
(b 153
(b 154
(k 0x162fd2cc872952548c1c4de9e8ca77a3a11e3b90a4593f3f49d62f5)
(b 166
(k 0x890f6919ea448fa43bbc23c8921d3e4a835c7d2344d2d3d44189a8fa1e3bc6d2ec109a4793a4492a5c84b5632cc7c97c54ef4fc9f89fbd435907434be3e779352eb5)
(k 0x694792e8fbd5831b454639820c772a7cb34391e21cb923c9d2548d5aba471)))
(b 154
(k 0x266b110f2ec21cc31f22d3a95a26609fa2ebd4710875d98658a7ca31165190e409321133aa748b1ecfd58b4420465528a528d0e388652c4a31151eb3)
(b 164
(k 0x88c3d1b2cc41d623e9665d98643850b1d1f46d254b52ef308ca1c8163a0e5283ea8d72e908761850502c3234c74b916529320814ba149d2ce4ed1)
(b 174
(k 0x21cc32646b44d2107f23d423a9ea348a1a8d0ef3051a85728393e868ea286a12747523d8ee906a4c93a3a902599164f899a2c8f26562d1)
(b 129
(b 204
(k 0x2c487a367aa5c871941a50ee90a19d546143879352d3347d4b932d1)
(k 0x8f135033a5093cca2b1a66a5a266c73448126a5c8b1f43d52e11b87a5c7d2648f798132814b94743689d2750bb749a21d25b19cb351812d8f4320509434cd4b9ca87))
(k 0x439869ea130f05ba193289bcc428ae3993263b444b857214a368a126199a4c8ee10246d0cc74e82352e5097238bcc5192e7e83aac4972053a31b463e7481352ed11ec516867490e8498666a767ab5)))))))))⟩⟩,
⟨⟨(b 120
(b 117
(k 0x194f32f254a11427f364258fe6c8c2318fa388f67a92a93038a245f1fc7b498798aec30577a9e68ac65de0e289284734442b926539f65a8f)
(k 0xa71fe5a9e9de7d03c934fa728fe6483493512931b6468f6f5284b108f5393a588fe2e88f2228abf49d174a13db8c1ec4e4f6fd285264e9b617586d9))
(b 134
(b 117
(k 0x9691e3e9947e93986a4284932819a67aa1c1f4454a296a2509254ca869caa937421d524a932bd)
(b 112
(k 0x8d0b180880ac4f17e9a67b15ce51750d086a3d12a7)
(k 0x2863e9eb111c4f146d1f3f45d0395267b3065a88a3e7b8f72251111580a22849ee7b3d45d5db8c10efd3d8ba8694e1147b4e50f3c475304bb3d55523526d9)))
(b 169
(b 117
(b 89
(k 0x88a046911e26912a7)
(b 98
(k 0x768310c952641f54e8c986672462594e7308aa4cef268499a5334aca74465a89)
(k 0xe504b4681bc8d0633902205324a8549264d44d04873d454c2b25849a9cf53388cccca73985399c4b4932697a37185132f015cf233a4c9a5c8e65095224d0ed9)))
(b 167
(k 0xc343125466869d22c5d284570a727632809526cb6c27552bb)
(b 152
(k 0xf1284db03e99e869d224bb07124ca9a1976a7)
(b 122
(k 0xa19164b274f712d4ade315494ef4650d101444ef469167ba1a47a32a7)
(k 0x48d432741fe8644a3272916a72843297a4e9163a9423fbc411b1431f91b2f25bc4571fcb140839963434e94312c895d8448fe26d0c112675e8fe4792650cbd4ea9)))))
(b 190
(b 78
(b 112
(k 0x2ecce498dc1e2bd4690e4996c14f0d728f6439fc9523c4e9027a8ee3f92ab1)
(k 0x44a4c8b1d48f09323d0d9293a589eef512d194c3479163e87296cbb23d264945d58b8c08a954f544a4c731fc6e4945964a86a229330d1e24acc13a611fd7a4a91eb9))
(b 117
k0
(b 71
(b 90
(b 196
(k 0x12f80b8d094351b0bd84a023a92686897bdd0d5890d72aa44ae22309cab9)
(k 0x3ed55a7112c5015a5370b191a82889e25cbdc698a0994d3275523c5721ee6540cd371c5492894ac552729728891140d1b36c7b2e6830d))
(k 0x3d450dc631846d1ee32e8f517552bb2e48d3c4db086ae4fa1f46547a9c548259b6594989230972438ba1d4453d42eac4799630d479ec0c273498925e8aa548672e4ea186672a50e9d))
(k 0xb192bd410e7547962d9174a707d868ea4eae40f6879691e408a78687f224ea2748123d62a9))))
(b 197
(b 85
(k 0x3bc75284274f66d942f546c88a2a50a1243b6423cfab902d9023aa35e25d9125385d99cb14e942a9)
(b 184
(k 0xb3a9d554ad3547c17a814493a8f87b5da6ae30fab936c25a817894e95a3e1fd766daa4228c24e8f64391e3c4612ec7b4980ee3e1f86e931fd4d2f512b3)
(k 0x548a988a3f3d5342cd7a87859984a919454ac60272a23250a978966889fa87bdc2f5e27e880d0cbb47c72a6a5dbf5c62e9b61f57203780a2293154bd40cf7598b1bc4f33dc49962478fe43c05532d)))
(k 0x194f52c4a11c43c50d6694e61b64d31023d91e3f96a7a94e698a7448479ec9d58942a9)))))),
(b 123
(b 167
(b 180
(k 0x14e8f274392041dd1e40926081b2934e638b04890e644902bd13a39a0a798799dd12499d43b9122d9024293a528799d477214e687)
(k 0x10faaa623a9ba9c8bd24cf323e4221cbd8cba42c58279a322048d5ec944f5023a9123890f05))
(b 97
(k 0x1295ed546ec649310cb10963a8ba4284b4145d4a4dd3f4d2730ee4083b87c319fe138ee87955173499e4990e7f0fe6e9268b8ee5890e8f10e4099e89)
(b 187
(k 0x8f043a0d4a4e91e08b9a51e1f41546e906552a8258a0a8117a47a9c2162e6b82ab05264b50e8291e5e834a4c85414871dc5d519cc1fe837490289)
(b 197
(k 0x43bdd2d434bd20421e868b8af0f51c1270d30477399124e812d26735190a4097aa7)
(k 0x42c3ce910a92946102939c9a2749b25383ba2f0f5acd1364e94794c8909a4788f3b8b65797a2e8da3e8ea3190243826c345324c7718c873f8188ee8f4181a526732053a1d43f2f4872051343)))))
(b 116
(b 90
(k 0x3b4bd2426e90a7fbdc930897690a3ba1e4793a3d4c1419270d09d505ba848d690a1f05)
(b 93
(k 0x1b70d1f492a121ccf50ae75869ee6ea94653f4448ee114ca2d8ce1baaf2ea3c8f9ea139fa318722949d2d4732bc6324db669)
(k 0x1dd072d6d8ba6921e8d3d420af534c632263e06916bd42ca34c9868af2247207586a0c73414a3374af24c896da74fd)))
(b 109
(b 111
(b 95
(k 0x19c8a7316cbd3f48314c09c4b19d1e651dc0e54d454ca25ac946d26128ed5e86ca5e8d9161a71)
(k 0x3b8b68519c35c6745c21a2e69398a2931fc11ba89cc938b90a3f9061383744d32a0c391445915c6904b9b9cc5b1fc9e8f))
(b 105
(k 0x20cb90ca69a246722a3a8ce3ea5e508d71a4672e52673)
(k 0x419949314c418e6298b6339d412cd64a90e0676d90e7715cb912506498fe39a84891177ea761f87e9cc5b22453978418ca529dc3b96d1704b609fa730db7e9a673a263685)))
(b 95
(b 111
(k 0x455268f1db0d3f48108557896435da7e9027f39c0a2369145986816cb5053dcca35c671dc8549b24dd04b2e686233254352d34d414bcfd38819687550ed3288238d044d34d02bd)
(b 90
(k 0xcf6bcf50d0d3484ed5f62a7ba1a25ee933d0734e8210690b6cdd3d60a7522a938c6a0a0e7e90abd)
(k 0x20ca51cc6d164ed1f4749a686a826d8e634c83106db8a9d4145922687213b29b6c733d4e93a8f525adb434fd3a63285)))
(b 100
k0
(b 88
(b 207
(k 0x3fdda41b04c68d0fe3b8c66088647a9c950399d64218c737687aa95069d)
(k 0x20d028d0ed8690635a740ae833b51aa73f4829d25ea4a36c63275219e9da539fa27475174fd36ca7968db234af1cc7690639a740da6946a9e1b19))
(k 0x8a538da692548f194571445d1fc711d41dce214eb53751e31a84a510d528ee3891e0ca3acc50d2841d4e6db57a2e85)))))))⟩,
⟨(b 164
(b 102
(b 181
(k 0xbb4ed032cca74b4f3103599022ee1a3a9ee37a5a8f97f4110359a3e3794e4097f59)
(k 0x15f8f809b41afad60ebf1d6a7266aa9eb0317e8694eaa9eaf30eb95a768fa5a9488fc1d2d5f9597ac9c09a8dbf4759fb1f4368215761c7d2728e52e9))
(b 116
(k 0x101578f67ea567520e8f9fa8b43c47d3a4f91a41d1687984c32aa51a3e4ca0e879e4166dd9589a8f9fa5190641d334b4eb3f6022751f215073f46f7a82eaec6f2ce1e8f)
(b 98
(b 123
(k 0x4349b1f057c6dea80a5693a26d728c4c49a5194b80a56080cdc9aaf99bfc59d334346b4dd1f10c7f2cd5e4f9470f)
(k 0x59caca714efd47c4e94e598de102a729826a755e7ec9c4aca34288f9353341d3a43d4ec3))
(k 0xba40c9d1f1bcfd0579353a4a84a47a9d6193e055e3ef54ea1e3d27c7f4cd7612b74bfceb47cfd2fd4687))))
(b 154
(b 116
(k 0x2567b2cc8527436cf64293a839dc4d1b6458de26a3e5d90a52d3347c999bd074785d95e8fa74993cbd41d4f645a0e4289afd)
(k 0x9ea34a3034b6c6f4b4fd3aa2d1d204518aa5da9a968bb16c95264ca7e89527c6f2247587a34a8d073aa1c1ee893f46f0fd5393a7a8debb328f73f4275ea7f9d27eaed273aa6a8f))
(b 149
(b 167
(k 0x5d99495047e1abb5794e93a3c6f1f49923a3aa5c1d4b24392e25cbb86aa48b1036da3e37976137aba0d0346d3ab1)
(k 0x28d0e58cb6365a9527ba2e87825db75b81bcc519524ea3a6182058d47c9a1ac74555e492a1f3d3f4874b82689e3bb6d012cc6324a9d58932eb))
(b 109
(b 161
(k 0x9d09f3a886439331f03dd0cea16962219333d0593a8831ecfd2cc992156301)
(k 0x5b3ac7c8b83ac9e3e80a1afd4f4f32c4fb43c4184a8de7587a1a11d8fa5c22a3c7d2a495a764fa36757496213b3ac4c2c54d80c6d0d4ad0f7988a9d501434b17eb6cf7))
(b 129
(b 102
(k 0x7995ca743c810f521e1a0b5a0ba4f543ceb1f0ea869f610d979d50f7aa0e7fca43a826c752b29cb375a1a7b90346d332b30f49deb3d)
(k 0x8694ef53a499274f33ac2edea4fa3e5a9668792a4193275a1cf71e613386aeca727dea969d68f09ebad0d21af523c873ccfa0d30320576a9))
(b 119
(k 0x1624b94f334540758ea5c9d1be3e1ec85274757fba43183aa5cb18f94e25ca747d4f44e7a23cb180bac3cd624090e4851d3acfb12d3a89a2aa1a7da07293cd2edb)
(k 0x1fae909d8e9d2969e6419ee75a1e1774347d2d43d271f4ea8722cb1))))))),
(b 149
(b 113
(k 0x7501f9ed035188a44c54f73940a7153a83aa8cd596a1c405ca51a4c389ca17e7b235466aaf4424f685912dd)
(b 169
(k 0x9da8cbd4250b394c33754512980a225397e8584052638c452172a132d)
(b 120
(k 0x28c254ca518b64dc1d011266e93653a3a7f1464d8ea728fe8d)
(k 0xa77294644a172d07d41c7f96a3a2548e94707534ababa9aa9a8e9fc4b5ca51a34b72108a9c4fa42a16619ca10aa3242e53551f30d1adf))))
(b 125
(b 169
(k 0x42cea88c54f7085c25469097a439861c44b20dcb2d)
(b 113
(k 0x4b188c7153aa8ce702da8c6f3aa1c7f0f73d8e212c258ea7b424e7224f723546179aabd)
(k 0x7f0fe96a43011159da5a7ba227291539642a351c10f133ed1196a3a1c4878a8e53dd155e9a45e94720e023883dc9c6f20c2770f6a9067f8a8838581bd061f9eca751b7ce7)))
(b 153
k0
(b 179
k0
(b 152
k0
(b 147
(b 113
(k 0x1bc7f3e4475e28728e49af46f91278a22dd)
(k 0x6eb7cf928e3744f07895d4725a7c899fe9396dbe7ca341a5ba728dd5b9f2951153962688a4226b155b9f67c90148444cf150e027ca4f2d4d44ee1e4490649c544566a909ee94b75be7f))
(k 0x25289a8cdd1fc394a330dee909ba8a9a4f9)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x2000040840102000040000000000000000000000000, 0x400000000000000000000000000000008a1a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x80040840102000000000000000000000000000000, 0x400000000000000000000000000200048a5a00c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x8040040122000000000000000000000000000000, 0x400000000000000000000000000000008a9a08c0000000000000000000000000000000) ∧
ClosedState 279 (0x8002040040100080000000000000000000000000000, 0x40000000000000000000000000004010861a08c2100001000000000000000000000000))) ∧
((ClosedState 279 (0x402040040100080000000000000000000000000000, 0x40000000000000000000000000000010861a08c2000000000000000000000000000000) ∧
ClosedState 279 (0x2040040900080000000000000000000000000000, 0x40000000000000000000000000000008821a00c2020000000000000000000000000000)) ∧
(ClosedState 279 (0x80040040102000000000000000000000000000000, 0x400000000000000000000000000000a2aaba08c0000008000000000000000000000000) ∧
ClosedState 279 (0x3040040100080000000000000000000000000000, 0x40000000000000000000000000000000821a08c2000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x40240102000000000000000000000000000000, 0x40000000000000000000000000008880aa9a08c0800000000000000000000000000000) ∧
ClosedState 279 (0x8040040102000000000000000000000000000000, 0x40000000000000000000000000000002aa9a08e0000000000000000000000000000000)) ∧
(ClosedState 279 (0x80040240102000000000000000000000000000000, 0x40000000000000000000000000008080aa9a08c0000000000000000000000000000000) ∧
ClosedState 279 (0x40240102800000000000000000000000000000, 0x40000000000000000000000000008880aa9a08c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x8000060040102008000000000000000000000000000, 0x400000000000000000000000000088808a9a08c0080000000000000000000000000000) ∧
ClosedState 279 (0x204c040100080000000000000000000000000000, 0x40000000000000000000000000000010821a08c2000000000000000000000000000000)) ∧
(ClosedState 279 (0x8000060040102080000000000000000000000000000, 0x400000000000000000000000000088808a9a08c0000000000000000000000000000000) ∧
ClosedState 279 (0x40c40103000000000000000000000000000000, 0x400000000000000000000000000200008a1a00c0000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 123
(b 167
(b 180
(k 0x1d4870da7fa3426a247114c29c9d15dae7fa0d0f47c21d3a9509d1d9128190629a1441a6687876298b2af87a3caaa4cd4345d2f79a368290e77)
(k 0x1254644993a448da3bd54954140eebd2a5625d09d43e4a7499e75945485434960a81126548ef24d3a589052c4933b97b1f))
(b 97
(k 0x3fd0f4bd370b1799de6ca223a9749d11177a0a92962811115e9de30a06829123abf4a6a4a88a5e2c47942912153254e54311796c6c0f8f244cbd113b8a8a4d69485393a5fe0eea98792b0d)
(b 160
(k 0x21a6cca505b594c4a61a8ca0a8f93a11fa0c35216ca5b4305523d064e835a945b4288f87d171b4ee4a4554a883254ff215131b)
(k 0x1dc452f46c1de3f2e8ae8fa1a770a97596212739868135a29d14dde82a04d907f2244f18c6d14c299de860ee4d28c1f8ee5e8c30d204fd15e5e21a7728d1722636a7))))
(b 91
(b 207
(b 124
(k 0x53c44893ecf516adb204bf02e44eeb5397e7ac341dc8953a724097ef723291a5e7aa9a46d19949fe73ba40fd13a9c9e2c8c6448ee5f9b72d)
(b 84
(b 160
(k 0x545b30d4852344cf525e7ac64ff12dc6a3e8ca7b05068cee1a8c9fe15f73cb53b8d9eb29)
(k 0xa69ef094853d3ed193cc242a96da124e9a65fa7a47d5d4f5a3050f53b97e319fa60c3409ea3224636999e5f93a7e882bcd2f077b88fb114a4d924cbf6d9732d))
(b 94
(k 0x124cea118412d6d99c952fcc667982868964485f98d3a55)
(b 74
(k 0x21f21465093ccd1114134d10d5d279c34b13d4485095393a6d9e693)
(b 64
(k 0x4f6428cba4b13ccd924cf703b8cea93454e1833d365d2699e65f9eb0d16a879828fa5e1d2b52c48928493338a15189329cdb3b97f2d)
(k 0x3a52d24c19d461a9425aa5a58926110b11555274888a1a69498fac9))))))
(b 167
(b 180
(k 0x8f9dc6f10a2152f25a3e3b8ea83a7425e9d25a36db15f6dc4caf97aa7)
(k 0x414a741ce744c17aa74093a9e99e42d9d190538973b4466f5520e82a268ca0688a842f4a992a22909b2db25282a8a9c9f688a4a5e96277aa25153d3be331f))
(b 187
(b 160
(k 0x30a7b4120a23f6794a1b273dd211614b60a8988fc4d0339cf7534a194a72272854eca726e8fd051386d7c3a97a20b414be7a9691f4b5414e5de4f50357d4f5065319)
(b 153
(k 0x23279a43053bd29444d911182a9a9797b5444b275139dc343262214f9394cfd7787ec9e0a8c8a8bbd19948c94652921d275465f2d)
(b 125
(k 0x550aa31bf513174cf20421e5a4297b1f)
(k 0x1cf6747cfd17a878759df3986a52909f688a0a810c6679824ea268d025aa4a196a0a86881c1d0d79b4c309fe11240b0461324273f4a13399e0ee67185464348909c770ee308aa379132d3dd7aa7))))
(b 177
(b 164
(k 0x344b15147922d05031ad5b6f34651f12a12abd1d5b68fae32d10f56c6e9d92640a3e7693b39)
(b 196
(k 0xa95c4931848711f81ab6276755465e8cb4cbd0ea7ea1a5eafc254a9224ea49a520957dced7122505438b5bed7adb)
(k 0x1a70950539445210a6c24ea5ebdd190d16d94290c143b65293aa2afa0a7d8a0b6cf334d392fe770d)))
(b 197
(b 171
(k 0x25a38c9c2a61a7ba22499d36d21e82a1a779d319)
(k 0xaaba4bf4342bf3b86a325089dc344f9ba9d0f2148ca22818babc90215b74cecd35ed3340c8d86a1ec11456caa252d3b465d276c7c2a61a8ca1e82a222bea78c21fc352743e76db))
(b 97
(k 0x222ed12591a4e81a2287a32c124acf042bfd05ad8961feed53a2281cdc3660688a4656c612f64a5ab6c75952299720f96a36e23131b291a7287844af622fd)
(b 227
(b 67
(k 0x21e774dc0512c631d269c4c8ca2240bf4bf12d319a289a4a799de7fa46829fa8c88924e22db)
(k 0x3f61e6dc455f1298f92d86a4a7ea2290a12d91fa3e8eab93cc1d2d16088698d13414e9284933bd2d445b667972222db3bc613a5fa67))
(k 0x2332349d1f3b4448ee4990a7497e5a8f72d54f4b1276ca7224e22fd2328690d92a127da0a096a9dda40aa476af4db4262253))))))))
(b 163
(b 111
(b 196
(k 0x5193c3b8de2a824e1ac9154ce548fa4494c22cce2b8c619c7f5f912fd06338926458fa448ef2f)
(b 180
(k 0x1eaeb1deac9927da52888ee24c7d1fc891dc7b55139759ee889e43f8ce5a912349463b8e2147433f4b50673b8fa4494c7a45d1149539324f34111b75a224eaa2949f719)
(k 0xf728e52748c2934642426f7ba327a9b292a133d32446552143aac451992833d0cfd7baf45ea228c8672d4a31fc77619d2ef)))
(b 75
(k 0x88b650d4648d3dd2524acf4bc25ed34ea369c96321d2f5f8fe2b9031f1b2448fe46bf47b9b277a228c850e132d505193bd7e252a88a72d4e541465a707)
(b 95
(k 0xa947ce712d2d3f46f2344350e3a9d277a5a9d)
(k 0x9512cfd1fd071a6469bc5c9860cf071a50e9d0f567aa62b9823396a43d673049e2366f09c333051f8b91f3f428675298cecf0cc7f5f91f4348d204674ea6477))))
(b 171
(b 75
(k 0x414e746cd942511214a90e9689418da5a83a23210955a9323c912308ae4091a0c2672f54e7108d8394e7487399c858d864b6e2293)
(b 67
(k 0xea4f51a1ee9235112040eaa3485d22db2d4461e20f2d4457e45a64db0a96789642a241389e8797e4494624cc939ca322ca13bccea7)
(b 111
(k 0x2195c99086519bc13dae519fcbf08a509de30911498fa458269e4591f48b9699c89)
(b 95
(k 0xcf24c4b215211c433)
(k 0x871bc7f2049517e19a144850a11a34b68fe1987e27845cc2e937887a34331fc8b10cae3cc8d12d458467789abf14111ba49333a640aed133a226d83790ae936e3640830c850f214ef1c51a6b)))))
(b 187
(b 75
(b 100
(k 0x42b4c1b53a9690a67a344352f184ce67a9c3bd2f96a4294a22db)
(b 82
(k 0x2fcd91848d12d91a22db05eb9cef324cea7)
(b 64
(k 0x1b6aaa3eef11f35cbfa0c34d34144690b2d10d6c90225f5f465d225a61435b7211de83a0a4167aaa8d78c8a735c85868611dd1941e3f45)
(k 0x539a73d2fcdb4347708746912428a6538fa3b9621d3413cc87465052c4c92f45321))))
(b 67
(b 111
(k 0x3aca313d4c5b33d172fc890c25199223489268fa25ac9444892a4f728d260933c93c40afd19224ff22ca35e99c9695212d33b04a9268c2509ee0a96d94267518459e6671e44b464613ad7a77)
(k 0x1431acb541c8912d131325190a4ec4b3b83312d12c1085449461bc81224ee2d57ee7089ced535192d44a862797edb))
(b 51
(k 0x24d3a6d1d48f2042154636a2e138de408e92053a6b087408b25897a549a63052638a244bca33386d28c2750c8112ceea7)
(k 0x3384e4ea15430fc4f10a5189e8b80fa148d25885739ac6f11f7a90a4697e21b1f445053bd211c52d6da2412ce9429a65f99e274a32fe8673ad41b44e0715a9e48b1f4ce09aa32347d37912a7))))
(b 203
(b 67
(b 207
(k 0x4ab9c770e944b3c41e8abf07544b6d0f0bd3786daf44449a30a4ca14350f23cce11760a5a4d184a2a5a79ad290af46f3ba9c29d09378ce5f9b6649524a8fea3)
(b 177
(k 0x88aa2a70ee448ff330896d94eb8a1a9c90345145538a8a9db67a8ea3fa4d0f)
(k 0x3d50d12d734bd2518c044d7e5ea8c369e0de979024499e6e7aace67a9c3d622e7053cb622779f601065f7b24d4533a9c85254a31ae1a73a1edb061c45b674a722bf257aa1f13)))
(b 177
(k 0xcea703bb1ae2a3a7240882aa4bd504f36dd1433cfe9790a3dd0d4b57e82ccc07d0a2b9124b45707d39204a7338fe93)
(k 0x6db649292690a3e14f1da9d1f34c6ca228fad282b6f26672be53a4ac5ae6ad890af669a0a79aab0d6dcbc3a63e738ee89837af4a14349353849c45b743)))
k0)))))),
(b 141
(b 124
(b 112
(k 0x33c34d71245513cfa16d62218fe43a347f8f613c593f9ea58a5ca30e20b27fb4cf53d8c6959d2164869c4ff194b3538a3974e929d2e47d074542da0e7ac34714250289)
(b 102
(k 0x4bc7520cb9494b33d441cf54c9071f0ae46906449027d9d3030b387a3640a3e7497e0f6b17abdc6189e7a91a40a5631895a044f538791fd7e1648d29cf52051311)
(k 0xa140c7122425942a4a5a4ca06589ee8d28c0cf0d3e916508c22c9260f69351ae440cf63190e4951107dad90e0c67924e3e673dcd7205323f91a2047128c47e4a5ca4d12b3)))
(b 109
(b 122
(k 0x2c91ea11f4888ea8925c9d081ca62a7da021ee1a93)
(b 117
(k 0x27cec731fd5f4bc4790e3b8fe88a4a4b93a54ca413b153a65277a227913a9594ed720693a3e849a61f622748229cc88a12a73a65e89)
(k 0x77862a6a5274a5e34d1239a7c7935c3f9066b94e4f897a9d12a9)))
(b 149
(b 112
(k 0x23ca7274831ee9702ca348186ac41661a8aa123ea5a38a4a89)
(b 117
(k 0x49521819fe23e40d448d86a4c8ca06f346d1107daa932225269594253c548c9624992f090878c926588a724ca513c9d1ccfa495132d)
(k 0x2124bc442c501484f74990e8c9254347125d8621b25285e613a6f2c4589270d84bd429cfa4992eb9)))
(b 129
(b 102
(k 0x7ba4cdef515d2d2343da04a7)
(b 116
(k 0xf79ca4ca523dea7b18c486229d89cbdd094b4ef205269f094a1a9f408d23a8ee4785b2747518c7aa051aa9)
(k 0x86aa48749c931bc2351b86a12172a947d0329c9d7f84ed3ea9456227791949427e4254b85014449307b54a3e4dd1f4ea070d3bdea7d)))
(b 134
(b 112
(k 0x9ea5a970b14692e7b27ca710d4b60e06583cb6229aa5e8f9ea748fa89)
(k 0x21cf52649329ce91c418cce5291a589128894e1128747acc24c71449624552d3bc891c2f522b113ea7c3d642499f67b92d848f53dd033bd0974a2297))
(k 0x3aa7cb324c26493598934f912872c425de661a223a5513cdea23f192242364e4b844acc9796c1cc31514f9124b88d3a632f54388ca4ab312d8c91a6192f073a5113fbbca9))))))
(b 134
(b 117
(b 112
(k 0xca5e846d0e5a7aa6a749f50d23c4b4ca43a8c1ed1ab101198cfe388fa3ba5c5057a9ea6a589d284a327d8329c4f725caf47cfb96883a1c236326d1c61a89)
(b 124
(k 0x1124ca046f1eca71fc9f2343e912871c4a325e4687f234c63e9ea40895bdd1f4b51297)
(b 160
(k 0x3e912a512d3e8de1039c8bd4675a1c195463ea3c7aa7a7fa06849de0a79cbad1f86887a9c639691297)
(b 94
(k 0x4a61ea6a7281b84465ea90a730d3ecef20e69a7286a322a8fb15071448c2878de4b8fa0caa3164490f42b9f46915433a5e732d)
(k 0x14af70ca4ba5a5b9c511134814849c91e8aa02a19de389f6a8a329a92e8482cadc8f25e5a7d)))))
(b 112
(b 111
(k 0x44a322d12d4b9126bd0c19e868c91944a6afd0a3478d23887b1fc772326d2252f0d)
(k 0x25a731d50d10f58a34f53a4339d22ba1e699ea3b9ce97224435d24a9fe6ba227a8a0c352d464f534d2f838a335c574bc97ba4ff7e9ce7b))
(b 102
(b 160
(k 0x305d70d3dc51bf4e74a4ff47c43d82f5)
(k 0x11b75a3ea8c3483a368691a53c84f711f6991110f83c34e73eca33f51f49cb44b54e439fa9e9622bf074dd2b39d513f5268f8fb090fd408c68da3e739ea0df11204f718c891116b8ce5ac354ebd))
(b 107
(k 0xbd39e1f1129d2f4653750cf507d88a6e2872d3d5194361ec1063399027e97a739d2979eb1f049224714580ce7358cb4811c51549a3243911242e123c752222491a87cb4fb07)
(k 0x35d129aa32a72c470a867ba5a87ace0af97a1f113dcb5378ba1feb12251943e1b070935394a748ba4c8e28fbd4a3)))))
(b 120
(b 117
(k 0x6180a4c5906150926a69121f5274550f779ea87043a5499329de7a94e5084964e88c04f73d526d72c425a7d849d234942388f2194819d6732650e12b2c93e1e9ec7f47c990697ba2526a3)
(b 107
(k 0x47d0729c5710f3e98653a2e7491543c573a63ee7044c7d1773849ba5faa3)
(k 0x20eef22e8f84b61e51bf45729dde4e844586fd29dae84857c3d2d24c23f0f77a2e7fba4fb1068f90e28cb1534ea4ec25ced9)))
(b 190
(b 85
(b 129
(b 102
(k 0xf74252d234e9204a714e6c9ae88a4e838eb43dea41e528f90f0d)
(k 0xfa519668f254a70651d49d2548f3e88f5190ea9051ae4ce1591a7a8f63895237a4c0f6f5498924093a24d0f468752048d13552b1))
(k 0x126b30b98f92953a2e3793e45425273a7c3c8945c4998a4481c6a28f21ce71f59a8c40a1a50a3e5ca5653952b512e49886c6d3aada32968c62b8de588a925e3ed7))
(b 71
(b 129
(k 0x1727d1eab11bc8728c0c6674692a29840c351f1d4bd41d0f5885951aa42c9d296836ba48d2047104a7d21e1a494672e57a97)
(b 177
(k 0xa6a842c51a4b9528f972b5)
(b 105
(k 0x21d2f1f1fe1528725cb924e3ea31ec8d3d5010f525c49204b92a66e2a4978f91a0614b9b25c952a0a2b0d40686d7)
(k 0xa1d1e1e5f9fe44af419dfeb50a9189126c972a30a94492e498a93d4974461a379150d926c35010817ba1e499eabd1846fa1b5d1f))))
(b 129
(k 0x1d33d4b43e90e651bc810fa2527d5490237a22e10a94687f4b8de40946bd0974a452549b2888ca9688b9cc7b2ccd951a4c2229339a02418fa4e92e2a5022069f274549264e9edeab1)
(b 124
(b 117
(k 0x1528d25ca31177ba023ddea699d229d52371124b8fe439021629328c978889754ded1f03fa9d2e498d747d132d)
(k 0x4a61e83a5c9328c893d51f20421a7d2251a4f886bd5261fc9f14d525187e9fc831ec890f78b912889bd2ea7))
(b 149
(k 0x9707d2a61a96888a34a94b526a72c51f0d93d4fa436365ca5a5791a0d925c965c952a0a2b0d49501a1a7425ca986843cb4ca8084e9f562282888a465404a323c6112786a9af30c2b114e80cb526b3)
(k 0x871865895221aa73f51f4b972b53a47d24c364a92e54e8f81cdb2672e53a4487494ea9274f64f832a3c9721c2263e538f654a4d66a3))))))
(b 197
(b 85
(k 0x88b5c79a5a3084e943431bd462b8a15aa9c9682ba8487779021bd19424b12a4c35aa8707232809093dd254b4165d7013bd4637acc27dde4b9465c95207139926a34b5671f)
(b 124
(k 0x4f9bc8924cb12bca32a44f946549ec81051a2c970e4a9a18f74d4f34650135ca97e844a229741cde135889ee8d2a502a706d19c81538f6439461f53e39879bdd2d47d12b3)
(k 0x2cccb4d1517b9e612759a3e938a9fa126b3274611f51f2e4b12a65ad708ac1cde8f94e7e8a754ad4e9047e06e950d3a50d4e5fa1e959e643d1947d117ea0225a49a3c872747d25a328e6891ed66a3)))
(b 112
(k 0x4ad1f23e9c94e7488b9ce1eb30f7a1a1a8f93ad71d4b514347dfe6ba1e93a2e8db9c588fa4ba868486923c8725d6625d0214e972945123c8121cfb097369023a8aa2891e43c3e1ac1)
(b 102
(k 0x364879027a91a931ce8f94ec3087ca4fa588da308ea4388fc95cf091fe8f90f365173d58247dcee9)
(k 0x10f09049c562243a34a139d1f08ba1f1173888b9e3e9f21225a848ff11498b277892748a343acc59851acc7fb9cb57498212c51acca1439626194ed9))))))))⟩,
⟨(b 107
(b 154
(k 0x414e13898e4645d2450528cb71a9868f154414f620a757a98671a4a63a1c25ab7788de618ee2328731c6f445560e3194448182a84bd)
(b 136
(b 176
(b 84
(k 0x25d0946425a593a52e50a3247a670716343a9a21e325186f47c2d2645f2743702cd26ba8ab1a29ada2bf291665a9e8fc16c1e2986e27a452f1b)
(k 0xe58d94a5525c41d0e408e20eb72a3e872446b23e36a1))
(b 99
(k 0x1f7131f68b91e3aa1e6dc6c8fa1e9eb640d6b1c3c968d843dd28f3ad2b4fd3b899b6f5)
(k 0x3ac55b2ff43ceb23c20ee5295021d4eb3cce54b4ed4b8971d455174811ea30986a1438eb494f3475173ece50a17996a848eaf53b4ef13)))
(b 163
(b 134
(k 0x111364fac715f4b96e44a3207548c24fb439cb2d23cef04bca4ea77ba4e112d8390e0fb8fa0f2d4252e2868ccb622bd)
(b 120
(k 0x28ce9224232ef34c225114a5a6753962a749f4f3)
(b 183
(k 0x8a9d48f284bd135afbed171b612f2d30d1983a3eef11983a3e96b94116e55e98711)
(k 0x4662aff14240c5d1b0753e8c65083aa5cde2bc7cdb07dcb50e5ea028888497a710aa1e8ea84a1c6ca2a80a127d97a2f622729f67a91))))
(b 160
(b 109
(k 0x46c673ba5ca52d44152e8f2446c96e7f89955a260934d16458d0e9daae4785229c1c1752e6d94a3792247c6e0a75)
(b 181
(k 0x5911f31d6e7d19c6d1a4774646f30cbd13a3b8de3d88f9f47b12c9914cab3a97a48a5c46cbe4152d1ed193a94220b1f2853a871053e80e3b9226190e8f)
(k 0x455230fd9696b1720a087a1ad3057a9565ba726cc7c25d3a559124784bc7c8f050d163ef548e0a5bd5c25d921f4871493a857cea151be3e9fa6e50a2e97829e31b)))
(b 166
(b 176
(k 0x31cf68b51964a1142779c4779f447d4296a6a789123e94687)
(k 0x43c1654206f96965164492212eeb4b4a343aac7d23c1f65a47942b72325e9e23e8b24498647830bd4e1122ef154b5114309de559e28aa84b73888f9de6723c25c8a968fa5ebad4713))
(b 157
(k 0x12d45942750fb2dd171544c8f0b7424ea7d051becc919e5a4793a8702cbec7121d5607188a4a96a2c2227137a5d9250af4c3)
(k 0x10f0517ca322c23cee0ab2acb53d2849d1a50e4580a67d77a3d2244cab2457b0f)))))))
(b 102
(b 99
(b 187
(b 119
(k 0x1e7053e44b47a34a2e77932299d279bb44651523df2618ef798f637a1271)
(k 0x28c771ec8536d45424268e2368c2cd21c7d0299c5421a8fa638ba669628f1da589052859a6190e3e814c9e4a86e248043ca0a1b96d4675))
(b 167
(k 0xbd0ea38be55121c22677495197596a61a23091f49fa0a8f9257ca1e3e97af31175aa3e66a1ee9)
(b 182
(k 0x12d0711d57a3ebb450cea6181fcb4a35ebe47b0755aca6142711f686ab8f709)
(k 0xfb23cff3bd0538c543ace276c247b27e8b9f2299da1de3d9c5d6518faf3050dfea33aba40a33a8a6f98a81c5f26190e752d61228651a1e2999a75748fad9))))
(b 119
(b 163
(k 0x22ef33c41bdf71b35c57c5b969a672a230710e849d206f77af4e9839fec92467f98e84a529ca4a17a6714e228c821d028c9fa3f8d892a52d93960ef9)
(b 169
(b 109
(k 0xea7ecec7f46c1d52a33a563f8f210e67414798389ddac953f63663)
(k 0x1334347cdb286fd3d43a6365ea2279a2a4d112284db0cd0a2794e2d8fe0db4a8fca74651b298fd47d4312d8aa22db41c41e5a8fa566ca4a143158da3279d14c671))
(k 0x50c6caba56929ea10d1f1153d90ea18dc14fd30c22707319fa11f6dd14fd04d51a96439fb0717cf50633aa0eab8f68bc6e0ae9)))
(b 103
(b 171
(k 0x83ba5154244b505a1a228fa4675a3272be4893d438d1f339d28888cba5091d2e34447b3d4ea75aac1d5d23e97ac9)
(b 163
(k 0x19d1f4452303f8fa0e4e96c8907da8d193a91e4e86741e3e0eb092f622f923ec9)
(b 187
(k 0x20433224671ec23e87268fa3890247ce9284eb0510e5e8509032d4151526819e3e6351be4c9)
(k 0x47d09445134544460e8fa66f911f455093ce0e7190209a50c1ce3205337c8e91d4848a38aa528ba4af9324a73b15679896a84a323c811eb1f7c99b2b))))
(b 111
(k 0x838c713444c917a8889a8123ceb0f910583956218a62f83f96c4d76cb4ce20ef37587f47a8405351cec77bb48f3ac433260e71872be4ef3d4c94163688b6c22b3b4460a3097a649d6fd)
(k 0x19b05424770eebd1093a9e674aac8709a2997a2f83ab6c2314c5f8d896a3e7ca1c8112c5f14dda9d)))))
(b 132
(b 154
(k 0x11247cd4b7284285227c9565ba8c7f9564c96e7c9091d4793fc814448f04d308f2f519522b1)
(b 160
(k 0x8525491224a3105264915a8ea4a8493652919cef3fced24546870be11b9d922abc1513519e2a89da8f)
(b 166
(k 0x20aa147c673ac7d095388309de5aa0a710ed33956309651616b053ad0ea31253e8ce5a8156a377a2cb2b1)
(b 178
(k 0xeaed284812242450250ac4c902aceaa33c4612bcb53246f2451606145be491509c431962459923f8ae37902428f64a95e53830ac471489f4324b74c96a50a0a7592287)
(k 0x1fae541d432bc913c47d184e31ae72bb419d324794e55a2607144adcb529ca12bc1f4a31951e4396a9176a0a0fa9905aa2c913890519c7d478632450e88a8df315)))))
(b 152
(b 99
(b 82
(k 0x7ebb5093fd1f4447d3ad0f2dcc32128a9d65aa2222b11509c2f9)
(k 0x308822e8f6a11f48b1343d9013e4790eaa5c25621f6753ac794247b27542cd0ea43c5d1f287a122ea9a559d48b1ed62c31d2968f69d99a8a93a46c7b5aa127c9d687))
(b 169
(b 108
(k 0x11f4549d3ad1129c1dce2428fe29ad4af)
(k 0x264e9254439626191285089769323e8961f4a69d29c4ece2276a3175334c99a29aa3454715a94e578a73b47d2648743c5584cc55463e986539ca711765a8b))
(k 0x21d0f038a2cea589d250aaced043a75d2459dac90fd3b4519da43a26120ea5d21c6708f9d50e897494eb7)))
(b 157
(b 87
(k 0x96b4d1b444a118d3b28c9d0219d4f54c93a8892d28d117eadcdd13b44932c915e2040925988a2c672857a799d24398621dbaab)
(b 95
(k 0x16f252641f3259d9b67aa2676a74fd1625196f112bc20556618ce3a91e799ba5d0633a9fa8a95e47902222bd538969328e956753748f29d6e71)
(k 0x6f43aacdd23c19d164e8de29a9c508ba05b509c42adf6b73d4ea58838add1e649ba4e84593b433f51101f56f3b318a676a26a316e45ac4ce99)))
(b 82
(b 99
(k 0x3ed055ab34e143cef475390a13e56b09444eb2ac1434d8996a9a9d6f303aa1ca18c9c2788a1475d65e91d1d4b72f66add)
(k 0xa6770a17c9ba4752b46ca13f51ea70a65b84660b2b7ca267e99299254ab236619e65a97a848b52f48f7c99255a220759ea3ca12adbaaf))
(b 154
(k 0x4142dd324a94a14aff284f136e9687a7e4e94cbd2ac4cd3f8296efd0875284160e8536d1e4c8a121c8955abc0d5c2438aa3283094cc350a7e5e88ecfc8ec3d174243cc456291)
(k 0x3bd1e912ad091425ba1e898589347d27487162eb2d5225597af3113a293b838be9b9fa9fa2e8d9495845d87ba41428f89846d6250a3ceb21e0a46cf136d0f2bc99092c24f3589ca3ebad22cd)))))))),
(b 86
(b 113
(b 123
(k 0x11d0d4b74b47102362a249d63a8682fdbe7542e5a8731c7fa1680a127b94a88b740e2f74d91a6eaf40ea739c8a61d51a419ee389ba0dd859ce81c54e54358e93)
(b 147
(k 0xbd20c3dd154d9d2639c447dca7c9ae64a4c26e6add)
(k 0x6a003c3e5319ceaa315483438e226d7a7b028cf67543a84c72121759a88a639ecc98a9ee5eb744290e38926509ba0e29b096a8cea2aa1ca10a3888ea7baf48329426a7596a225eb74f6d7)))
(b 155
(b 184
(b 123
(k 0x8f3749306e428ae6389e5fbe46749c216dd598ea3397e1364f2fc7519d466f0a30de3a6e9b24d51d4797e8d)
(k 0x133352152723a93a9aa9a868d28678a52c1a023e838a6cdd9a9fc55e162c67f518ae3390a468539f4a31d48d3766ad714e3da166e83564e7f789353e86ea6d0f5148d37841e86939ed6344d46bf))
(b 188
(k 0x1d467519bc80a3e8d0939697a9398664a528fb5428e5a848d180a16bf0e220f2d519a2235865da16d7)
(b 180
(k 0x20684a4c7d1aed108d1fdae5f84e66aa69fd29505aabd42c5057a9497e438fe93843ce5299a9ca4e6172d)
(k 0x31c3f9ae2591a5f842d27551d5352dca13087f282a3a3eb0ace46b9537043a8706abcd4f950c55d770b80cb44269a6ea829aa52213350dd4696651ce4bf5e86ecd4a349cf947cd73965af7))))
(b 134
(b 184
(k 0x9a8fa9b2544a8f91be1633aec3d9468591e44932899f26cafc50d3751b12858fa9a9261373da8c7d3f8a342df2d7)
(k 0x3dc4ee3a49a066aa6a7b97b090aec9cfe4a8835f8e27aa16e931cdd1126c92a918de3e9764984aa4c8748cd77287b2ec9535e172d))
(b 120
(k 0x19c29d46738c77ca2a9511f3e65e8d3547f222969ee9a846d0d3542c1960ec32ee3a7289528c284e246cd4bb8ab5cdb)
(b 169
(b 149
(k 0x212f74454513b5d9424c6171530c4bd4630e22a2a170d374126f7516522af11728e26ea4661a122570943555376172d)
(k 0x25a9cbdd2f0838d83aa1ca13ddb2478e26ea22bf2542562a8697e21c8f24c75969bb0b))
(b 183
(k 0x24d76ff2541baff5da34d52527f9ba8aa3a889b2859fcdb0419ec671a5461d327364ff809ea8889da1c28e6aff48d278a84b506db28c691be16bf)
(k 0x26c35d694b51ed131c7d0d7469469313923536499463a90abd08d6ba22dd)))))))
(b 101
(b 196
(b 149
(k 0x3a8ff37235072163a91246a6a5d9865691eb70bb8ea6a518fec9394276bbb6986445ca91875153cea869dcacdd85be424d762496e46902ab)
(b 179
(k 0x1d4692f4a52b48f09327a522a9ca5b97224c8929c24ceab92cdf20712d8969321d56bb)
(k 0x2aca34d405b49a8d76438ab19c896495ad935439cb747d155d95a5e850d273e9473b224ab64bec1d44990f0136e5e8f9561d57a1270151df29195a25e6531c7d2f4a925ea38e29348d92e5)))
(b 76
(b 184
(k 0xa31a5234450b31c51a17133ecd91b22874d859ee6a98e91be4475766aa467da16b71366c996548ce2ec892dc7d28dae639aac9)
(b 188
(k 0x85aec4d90e3a8d2d73554747ce72f4ad0ad3a90e222936b9b66aadc9d93644a4265851c1dae339aac9)
(k 0x1092028f8f947d01909526a8a4a76bb35652e93ed110a35f9ae4a4f935d76445292f4c972986f7)))
(b 206
(b 100
(k 0x1a4d5324fb4451d3650b0dd408e63e8d2418e247838be4c92ac69234eabb0a3468ea3f872bdd154edf21031564838aed56136b91a56ed7)
(b 84
(k 0x112a90ab2dc9234b0ca30f41a61a8a87a6b9b27d3441e9f26b85da6cd26ca3a47592559c42ad367c8fe5eaea2a592568e93496e16ec32f63a29)
(k 0x4ad790854c2df228c9b1f4d255c34ad3241ba7d4d95255b1c2a4e26e9563eaf4b7)))
(b 216
(k 0x9b21ca910eab2b4549a51d0d5389d26890e149156e952c70c943859409ba548fabd040b5df2205563e86ca05925b8f91a4b71f4cb354a20816b90e5b04b5d9a4d50a35daac44576b72f45db245293)
(b 66
(b 226
(k 0x39602e93d4d742d313ecd90bd87a3e8487524e52f71767ca165596e7d9b264c5422b571a6267c9570d)
(k 0x23e6ea2a6f1fc8ea2ab735d0715d2f54d849d28ab24276d78a9ee86be4db22a8f9ee6197a549baab))
(k 0x2f4d92725eafab6a42f74c4fb514c710e388858fcd92acb6b252642d7a639f7151218a9525697a7ca170d))))))
(b 91
(b 196
(b 149
(k 0xdf13c7f41cc920e468fa52cd46f8fe2d992e52ed0b087285464484062293485ca91895a9d2385be414a7b439264691208185cc542ab)
(b 179
(k 0x5bb1d26308f651aacb323c224ca3a94a2a956bf)
(k 0x8fd5c8d3e4db449472f0e53fc8c1fd8e7c84bd26c93e4874ed766e9b651aac1355a05b51c4cab48c89439025391ebf1353f9ca55a4e10f271f48f5f986df)))
(b 76
(b 184
(k 0x192fb1135d88d5b8d20cf1d64bfcf90a69fe4e51a76af8fadf09dd351d37d46d70aabe5ae5fa3a37a4e6d98f0b)
(k 0x1450f95d9ae85a5309344c33941fdfe7a8bf3247f949f23e4bf85ba4fb4441fee994926aea3e395aef705d5f8c328e02448fe11af58f8c97390985890c1cc91fdaf1d))
(b 206
(b 100
(k 0x72a6cdd3250b0409ac551a451184e755aecb3216559ca469b23fa3ad7)
(b 132
(k 0x715da6ca5234a33447d)
(k 0x89b44e9324b7294ad0bb478fe1f41365680aa4c36b87d5685d96cf942c2e8e285aad370d37435cab5493e5f9465b814aa4dd3454a0d79096d1d30cb707b6ba3a74aad3675)))
(b 216
(k 0x136d10a96b8d71a4f94390210e7b144c31c4814d95b0d115529521e8fa22b0b1f5350a50d39536c71be6b99255843a24a33947aa107f6a956061638a234aacb32357693)
(b 66
(b 236
(k 0x51c1d1306f84a2ac924cb722a648ea2da265b926859fc456166f9caf936c43a3a1b315374c33a98e2ed26ab)
(k 0x3fba49c9b272a12809d23fd346ba166c9ca3f9d2931b28ab1c4566a7ca4e559ca61a170d))
(k 0x24def4d374e53ed31484a131c42df255992216d7509be37d8f1510b5d8fe2a47f485376b9b6568df42df30d))))))
(b 89
(b 155
(k 0x26c269ba4da1e388ca252bd3e64e12d5eaa5cad528d0b06aaf41f64294aa61a508ca848714d4a38a9ba2af0b4d4e52a65ad7)
(k 0x3eb5536bd39ca342c948d272a162168123ca31847d1a5ae6e98f211b71325a889b240ca93dce53741c50a4c89985cb5ae6abe47f8711f5aeb7))
(b 149
(b 97
(k 0x2165e7cc351d0499a5120aa88c34fb4123c154e53e94a5182a9a4611c51247cb472a3a889ee5291e6ca2a65)
(k 0xb35ba246728c730dd859462d8ae339cadf059a3ce64c92633824c3e819cd462227328c2ab1197b951511e6ec2d0af9))
(k 0x93214cb234d51ba7c9aa599468908f469ba49c8d51a165e85ea34856ab7c225f25683eb7d11484f90df8ab75360fcf93751ebf))))))⟩⟩,
⟨⟨(b 149
(b 188
(b 113
(k 0x2cebb1431e4b91c4c351ceafd028a8d0b39cea989772d04da8c932c5faf73043d65e91a169d142439364597249850a0c8b3891b1f0f55d982dd)
(b 120
(k 0x146fd3dd1f43c87926389463d94e7b9672712b8594e276a37e9fc286f72c48f47dfa87a367aa3447e1e8d8a661946126b9859fe9d)
(b 155
(k 0x58bf4b350d2729c7e94e939fca3a86599ba2163e93a340cf45112838f962538a1bfcb16eb040ca49aecf2859062986ed0d629d)
(k 0x50dbaf539d1f1653f68aa5a76959ce93a468aa36879ba6913b46d968590f42e868692b46d434b50d42cd27ba467e82edeadd4b44b61743434f71019da5a6eb2c988fe46bf4b721))))
(b 180
(b 155
(b 111
(k 0x2c49314391a4e9aa165c9432d0aa4994658bdc23cb234a16288a09248f56491a4e3da5e418e20ce4547d94faa9)
(k 0x96d648f1413e91e97a1693c7c7ba3e1ec6954856636591a4614eac49b9827aa3e44a4683))
(k 0x1eabb47d431657a91a53a163fa4e690f597a5a9194ea68cb42c6093af5b29ef212865d89ccb6168d99617677275eaf90f6419525d820d771f275314b616030a0d763ac7cb2a74631ecfd305eaab))
(b 196
(b 179
(k 0x8f9f283982791311cdf25b9572b0ab419ce6096650afc59ca34bee66f860b7dda8d93b908b3a0e7b6ec0483a867e847a8e625096e16f073e5baa7)
(k 0x47e82a9a8e7ec050949ca70a9a86df4ad2780a0e0b190a8e3fc04a74251b2fd07202a39baab7ecd4b39f290a128fa366091b7388fc05fb2f21293962514dd52cb74860f23))
(b 184
(b 212
(k 0x1433f52342c1d52a50aac5da16f9137b99ee6e91650906df)
(k 0x50dbf257f97291a1693049538f249af42ee1e37d2142c26ce25cadd263486fc3ced24ca95ed04a104dd0cbd3a91a8094e438f20f2a3184715095335))
(b 179
k0
(b 192
(k 0x1be833e48f3dd2f11e51aca8fa4e25f0f53565a1a4d3525e23edf48e1e7fa367ca0ebd0c17a891c3e860f70122c611e5960dfa8c3c978b9a149d6fa4265c063eb1)
(k 0x7ecd52b4245f6031f3e4ff41d2732c4e4dd58a4f231417fa6a1528f1856321)))))))
(b 155
(b 129
(b 189
(b 167
(k 0x14591c74b146d213ed512a2a2a5e1bd233b68690c340debb86cd527)
(b 95
(k 0x23c934e412db98ecba8ec040e343379162da6c3a8f2378b63292678a6a58a4e5da340fba19bd2655a2628671458b63c962c7)
(k 0x123549bc8f24c2e91a0d69363a722da02389e491a7280837a4c8b63946ab23a1771d42e26a39f69a837bc50b4d6469b)))
(b 180
(k 0x1627d23c87019d1e7d1554e067499648724238a6cde12562a90a78d9da89a46f71e4184ce54959439623a838a9d1e42cf32d)
(b 196
(k 0x2027ca2b2f14ea68f2af9251747131d131b22b230793d912ad9e20f27b224a723e8654c2c21d464788720cb123c8b5345352647a9e8658d1d988809ba8b1f47121c475ba80ae2932a4df13)
(b 168
(k 0x11d9bac69394e90bfcf92cd09106b98d625f0144a6e126589bd4f1b48c476a25044e6f71d3c424e026ecbd2737a4713)
(b 154
(k 0x89a4d2f12f31d1b80a269894f152c4f548d3508724e9a8a92f0f55dcdc1e55a4391649d0dfe78a4627ebdaec5d5453114e418ce379562246f7ad0e271d)
(k 0x127435253a0df092c4fb44c8f54c9429d3a29c918a1925014d94e55a266f548f247c551d))))))
(b 123
(b 81
(b 189
(k 0x1466b0ab358b69b2148d043e0cce5c936994bc2863746952639564da2454d2f868a2a6cdd1de3af5)
(k 0x4d847626ab6ea4e5f97a879acad2ce97a7689a025e889aad2f6ea8c47536968ea51a4e21cb94ec2c27699b98751f4872248da19ba435eaf9))
(b 111
(k 0x6751a0226eff44cfd6ea34519baf942c9b1265197a1f5369d)
(b 86
(k 0x47c852fd2728c2ce867abe451926ab1da49a1e5188ea1f6f28cf96e89abd51517a568ea87d0437512879eb1d8fa348f8d611f4396e024c90f859ea23ab344d0f0d689a4a87b1d156e9f29d)
(k 0x3748f224ab1ec851a493))))
(k 0x2c5464d9f256a0ca13c4b329c50a167c9628694e8f101379fa7c86753966f7037c2e4610b96a467b265fa4196610b4d9fcf9539eadd)))
(b 179
(b 129
(b 196
(k 0x24c1c4d2ac8621268330859c853147d340b6ed20e2638926790752d844cbaa3344c724d0610158974c729c8b90a2428cea0b26f1e5264e87124caca1c791eca92c506ab)
(k 0x48526a950d2b4e535031d5743a4890d0cf912641aad0f44ced548f3151561eb2120d593e438906ab548f30d474101a0c4e1a0f2718eaaa9a83c9071d2a431d06909463cc34b122d571f))
(b 125
(k 0x63c4d0751a2c8726c3e4b12865a8ea1a8f0b12846996a3a474834d52d2c556dd)
(b 113
(k 0xdd2c4790713a93a549ba8704a9d4e25490e1ec351d51d0389862a54b1d069b23a54a5a74816cea9b1e4e20ea30a0c391a49528c711462e52d3aa02349363c873cb531474c26f4358e93)
(k 0x27a142ddfa8992d8fa625983acb4de86a54a906f13d525b98e12f5ca4c49136438f296a1ac72ccb69d07ed9676095d36873b2a5738a87aae69d869ba1264ed0c959326e94e950834aa265af9))))
(b 167
(b 129
(b 154
(k 0x2bf134d4116752f4934483ca4c8f16ca75d84e6267924c8f58c74f9)
(k 0x11311343545486ca9d1d5353a4a9a5e87926a2a1a5593e7d91e9a84051e49c950d58aa51d14391a027ca1e74858acaacd155148d0f869f650cbb19c8f2c50f49e3a9084d91658aae6b1f))
(b 123
(b 169
(k 0x11f3b09326e764e8c2569625ea3f250839796225e61486ca12ba2cbcfb8fc34dd)
(k 0x49b74d23b96e5697a5723a89843a749b24d56e711d2348691b2f4d7069096e9592a15b1d405352c50d2f4ee0873097b1d4d52b434278e62d8e2348c637a6d571f))
(k 0x1bac349cb139c2c61a61a4e6ebe535055c75babf)))
(b 173
(b 154
(k 0x2727ea36a6956bb2fcc713750ca746d760c7988debb89a47150afa8cab2c44e47137a62638ba46aee271d)
(b 169
(k 0x254cb18e549d290a2a037cc5d2bb9dc4d2b48c143a0962bb2fe264ad1b4552348596f7)
(b 129
(k 0x22aed48d2f0a6913498a96280a3a08937d44cb2edef131438aa46ab)
(k 0x29acb44e769aa3a27313485472dcab7bc040ce35c4d1d51a4e2aa6a549725fa5e5b9563f53b05b3f54676adc35aad2f0a34dcde4e91aa491e988712a4c7b284066e5b9dc4d7715))))
(k 0x26e3e895d88aaed1d2fdce9dcbc12f8fc54fd41d2b57d4736dce9d97eab48c25b2f39d7691be4cb)))))),
(b 120
(b 154
(b 153
(k 0x4d50112629a935062a53a430b2c485a4a12a9abf4b129cf1969ff113ccf5)
(k 0x89049cb6027a98e167150956394f2d496166f23cd72c41272d789626b9365398e282a68ea79c548f9ce31dfa95966a1aee3b54f2d859fc2c4d77ea3ea1a1291a067b863cd4b17f9ea8d))
(b 159
(b 89
(k 0x9b0e947d0c932148a92742d3596a122130b88a06fd11d3391e0cf01455093ee5a1c50988906a110b7985919c9f84863a247d34d1d0717dc9e2a61c7c0eafb8a9fa74a1e6ca0225b0b30e22db)
(k 0x23c8382c9263e8fe4e43a545723e0757e8ceaa8ba3f939422844d52c9318f1f1c48383a141c51e41a222172d4451520cc7428e93cd154452adb))
(b 149
(b 177
(k 0x3f96644c8d5316d4319c49d1e7f9ec1eeb393a9d030509fd4e990cab9a024c91a43d1d9188ab96060c2933cd4e85)
(k 0x1fe7ea2414227cad0a3cd01599ff2708fc2de691a6e888b347d3780872ace0607d85c5535394f37e9fc40d4e20293164f75988aa24858f8429d44d21c7d395fa8d))
(b 179
(b 89
(k 0x214a70938e87d21c9396a2a5936c36d36428a13d9263f47b15c8547d32819d48ea2a968ea5889b2ccdb1c5263ea3c0fe8659aa691a0683)
(k 0x136b31eca73f44755a3a9670725a2c89a769264d9066f0fa4792a455364981d6869523c5b3d50edb))
(b 174
(k 0x3a447dea4191e889869b40d2d0677d9b28e9ea479153ecf54763e81a1c166d99da5a889114752d8f9114b5fa0f196c44fb769061ca933a52d474b130e067f)
(k 0x109444891bcd33d44264e78a42a8a6a235869b39419e4e7884399d2a479b6246f140cfd50c833b4db3f81151e258ea8909347896f10fd388fb418966983c49671889bd3715))))))
(b 190
(b 78
(b 129
(b 100
(k 0x11d96c04f73c4e90b17b9ea81bfc2c5eeafa5a4488f26c671cde31109647a5a4298e799d30b)
(k 0x1cb034750b27c8e9468b29c81063b94a73d4ff3eac440dc28e9e674a6c38465518711644d448709c4353448a309628f))
(b 154
(k 0x47440e228e92b47cb33f4a7859967f3d4ff24c4b60270a3a888fd7f9ea8d1167f926a1a3e26cfd29c93859bc24e22639fea0a02929e6db)
(b 149
(k 0x769963f1f5373f51b10d498678e873969c258833a247b21aa742c1c14e35478fa599967e9fc409961ef2347c44c0ccba39fa11eb332e3611149c3475384fa8d)
(b 179
(k 0x1fa1512a30b989653a8d12918f6a1c1c889bc419264d91edb0872c9b64094e588ea4d86d9ecb31948147ce13f51e7f)
(k 0x49d1109bbf622749fe1ef113fd96638ff394c741e0678a864447b92d81962e53ccf150e3ea336c475264ddea9da0e939b63f9ff01)))))
(b 85
(b 129
(k 0xea89194b1204538e6408923f9628b20646a1c38a224750b444ea4190e63a6c36656809ee79838686f13cc99196161aed14451d818386927d194612c5ea8f)
(b 153
(k 0x15af13fd0150c80a3ef528623a96d0cf54351e4a93e5c94f0b)
(b 89
(k 0x23c812daccad09b3e90258a4ea722c7514776a5680a4ecb)
(b 97
(k 0x196dd17d1c4350d5b0b16ec7ca7206a1a3ed7)
(k 0x10ecb2e4992c49b22c7b50cf50cb3a8f612b4726c53996a3196d709929e570b1fc9c4d9baa79e2939daa187fb2d46265438f8f116c4b2647b29e166f)))))
(b 129
(b 98
(k 0x459e6353851525a5893428cea71202859e27ba067f9ea6521c3b4f5708ea8a87acbe1a7d)
(k 0xf4fa810de309d2799a22224b10ba0a227538a6c1464c9d4db388fa409114b47536c6531d01454b28b072b1d032c9063d9ba33825a24493d4991ccea87))
(b 109
(b 81
(k 0xea9b1f431c611c5da399fe93075388b27fa2c6ea0e7ea3e87)
(k 0xfe3a98c8d10718dfa18de2a1080b651e11a8f1c542589363e907234ed3fd16cb08350839a352747926259feb30478ce7d838d64581151e7d24ca122d1a3987d08c3e91650bb4711ccfea7))
(b 89
(b 179
(k 0x20566379164da3e50cec809fa8fc9c40ca741d0d2868e8fbb4538b2478ae3aa64374f64590e639420f68f22d2d47ca120e863754edb)
(k 0x2066ca768ec041e315769fa65a564c9b711394103073b54e59a6e8f9969d8a1bb53b26496b95fad7))
(k 0x3ec1d1e408de508d712c378c240b75030f6388fa1fa3d36b308f21e3e8a9fead858bd51d445ba7289322c376867b127479fe81acc2051e6e8ce0612cc0d11374faa76ba3475))))))
(b 85
(b 204
(b 154
(k 0x78c44f521cdb1f4a7234810204fef1889ea8f1ea6888f2052d88ac4c7)
(b 94
(k 0x1370320c8f05439d0351b1c1ca8319d3e6091a5511e2798207adb969c23791a75)
(b 98
(k 0x304e703c3ca30ca71134d310b3f9b6389cee92c46b9ce80b0c23a45609ce4296696830912c1214b332962d1)
(b 104
(k 0x1e2651f438896788ca3ec0cc30713290230a1e51a823c9d270986f71023d8de1bd8e832160cb15384f738a02888fa4458675)
(k 0xea74a8c3e93246902b120c71065848aa619063a92a4f824a2a1684b1d10b4495441994124518a9d4e2ad)))))
(b 129
(k 0x8923d2d29c9b0878e9038698e7ad1418f154b5f6849ea819ca859c444a068310d30a0621dcb0f2c445896c2d31434c7448f75390e25afb6591123d0f73896c24e9434c781a8c1e3112c63a63a5add)
(b 153
(k 0x96becff4450d3d450dda659eb1f43c8098674a2a86c2c455f679a028e95d88b9c42c55968ff8e962639e64d5ea65a4add)
(k 0x8ab2c8aa16879ea419da79b9d0d09b658f653a34a18ed49c005da93912638fc7315dce86896bb4811d527658589165919d4e7f04fc6c5b519ea538ae2263e4041367551c443d50add20dce6f))))
(b 129
(b 196
(k 0x2467dc450f1b6789ce9aa1e8fc054339412e86a89e272c0cf306f49a06789b6889d2729e70b)
(k 0xce51a4ef71557da228f89347deed11f43fe3a9aa2292a1e63b7448dfe24d1f8ea16f3103949ee80a1ee9))
(b 89
(k 0xf74a4e9045cb62274b9cc33cc739fa619353b52730e5a6d9e674c0424ee73c65a6da1a7998e41c2c1db0196a728ea8a869e66dc7c3b65a6ba167e9e67b98edd)
(b 97
(k 0x11f081c34fd1bd4e2229365842b963ea30936594e959da798f62ee9acb51d7eb5cdb26c40511969ea7f8a33fe3add)
(k 0x28c9518c831ec6750cd732c2c90e12d85a1c3f4a93686b6c15d2a85896c2d11475ba86824ccea710196a16e747d466f)))))))⟩,
⟨(b 134
(b 167
(b 117
(k 0xfa8f1bc0cee94ba9c1b50e3e8ca992c41f4e97292e7b91e37a32389ba9f)
(b 189
(k 0x23252902478faaf16a990ea2d902278751f4be286af378e6222b121c8b1c458a3293121279f48e395373a4bb25c9315249c64ce9f)
(b 181
(k 0xdea523c5491e498e6a72ec2d92e478e6992c44866eaaa3217640a33679ea5204f0dd4770c868610e499d4811ce1a9f)
(k 0x2344650d4b90245a9c8f10c7311eb50ce20686cdd4e7084350e7b03796e6ea1a355e13d84cdc162599bc34e14fbfc99))))
(b 107
(b 185
(b 160
(k 0x2067d2a48110796a1e870f681a4d13)
(b 132
(k 0x25a5491e590593d8c225b51338d231a1c0b28b8aa1225c691857b5b51996a4c378b3c650710937c7c96898ce445094b4f67d)
(k 0x2665b0f41ca91f51b063439523883851658d148f2c8889bc711d48b49a348d9c258a1a24c7143c86a6b113965a81)))
(b 173
(k 0x2131f4e51b087c5496539d23d8a9c550946d1f484b533d7c1edd28084bc55213a50215edd3a4a90f69314c4544ba1a064dd213d9f58e1bd4f3b0818694e4e5d32908b8a952e5)
(b 158
(k 0x40e5a83ced230d2a9)
(k 0x8c9e240d7cef3ed3714347d1340d373ecce256d943e53470a6c45e29492a598faa3a6e87c8caf9de519b2375663851928cd93be3e7d8204b34ccac1fc866c8de7dd0ca78782dc3de33b))))
(b 119
(k 0x21c4249e394552350e53836d044121d1b115d2972bcb111e3942bebe8b9fe6f1d432a323abc51a588694a8a0ba4466228ba34f14b52ea9)
(b 161
(k 0xf6c72548692e0ca8759a22992c4a918e19c731c4a91ecbb4990222e2ac34791c4810675988b99c5b1546d86ba52e459caa7)
(k 0x8d1d9764c94e4b8f61caa9598bb4ac8c298f651a0e63952598ce09a38a5c8f1648b53c5c24c7b23c1e4b6339ca21a468d579460b68f25c930a9468ca388f2408a34652670916675392aff)))))
(b 169
(b 119
(b 102
(k 0x23481424f525419d8e7aa1c1e26d19d1a4aaa477a3e759fe788eb3d632e9)
(k 0x25ae940b95190c7729324aa1c1dcc73088a37a3c1029541d1a63ac41ea6f3b9e243858c7c72962ff0d9af9627723c7dabe8bbc51a1ea753c52aa9))
(b 167
(b 111
(k 0x8f3fc8d1cceb0435d697278fa39902469164e9dcb32321c9024588150c537f8de09c7750c812bd6667)
(k 0x91a04871dc47d2e9515c931bc8d0205fe8d1746f2d916498ae5988f2cce51bc9d15ce6234a51f458a3c6f24cceaf13a6e9d608e4f8f9195992a99))
(b 161
(k 0x16e469d28c286d9878ae4a87e2e46324d66991dc6703b9ce3620c4b8e62d9dc3f18cffa184369e9728d2b46457d2e9d946bfade7fd0d23338a3276973951b2048348c8f1cd66a7)
(k 0xd911eb318d2b46c1270d6ca3272966a72c51303e862b34ca54af16ca1863a741a46f54a34972d9662748d04e9f49720c8f5491988a1a2cc7d544e557c5bd3a47d0c6f9d99cdd5392aff))))
(b 183
(b 167
(b 189
(k 0x2645b25473033d0e4a37a8a7484b9657b2c4bd2347d2da7c4dd5f2d96a2784fa047d21c9323cceaf04391eaf2d96a399164992a4b9d677)
(k 0x3bac42c5272d4732bc5b23d073ad433b93f5f152929ba77872c9539514589ee75cd492bbece13ea4cd427c4e3bbacfb55e8615e4e96c4f1234d53d57d5b2dbae1b0f))
(b 161
(b 189
(k 0x13abb0674eabe51af69f45c77)
(k 0x9f434770c7174ce1dca90ce9f31d02055134774ba9cb51cc832549927e1b4f04352e7716d2b5396a4f9335f09f1e6be13f2d72a4a28b01494ef1434f8fa3bc35730f))
(k 0x12543cef15f41dca7d8b957cef4463eb53c46392a39472a7c734e61e9b863abd113bc952e63e445e3230ee3bd094b6224f896d5cef4258ea69d29ca0f17)))
(b 190
(b 71
(b 167
(b 189
(k 0x25cb15d91e9d0ea991cc6f0a9408ea3897a2326d25c3d1d50e1c28189caf2c5191bcfa9f)
(k 0x15f86c1ceb27413abb27c8f9ba3211e81cdc974461aff075a9d2e5495e21aaf5451e3cd193748f4a41f67a3090e94aa2e12324b9cabd4f83e9023da7c8f25d630f))
(b 173
(k 0x5ea3f4d44432a3ed927615f4d2351123cce204e91f5ca53b1c2a75f3383a6823d4669a948593a47d2f47121dcb0d)
(k 0x96ca4e12c4871118fa0eb51d25a91e5490f3b12987c8c222b58f92a91827a469f878afa3f4783b942a53b2182053f2b48d0333a1e20e872f5ca18445544970fabd1d572eb)))
(b 85
(k 0x2c63e78a7614783a34b172ad4839b31704ba1aa199ce52e54e218e6eb11e5a94e59a1e3992a57887a9c8f2d51f6c8971f4b57580865954a3cbb1d47d22c9d24c97184af1cd62f5)
(b 167
(b 107
(k 0x287070937591e3da6eb3232ff103aa8f659a321d73d375032747bb391154583375471bc7b13e870f10319c8f466f61c34540c471be8e21e4b50c474e89f1f)
(k 0x13a672542752ab51bcb304793dfea71cc588e6598deaf))
(b 173
(k 0xf657a4641aa4b315525a4a40a7cd93a4259667593a4793e379b2a747c153352bd8e6c8ea4e962b5)
(k 0x14381a7cb51c25ac1c445e28fa0e41d6a749065d94ed922e1434a9667b173034f84b926b32050f539ca5aa3eeb)))))
(k 0x10d4b8434cf1743d1b155d62d8e672a9caf2542c53a1d4811bd5253ad40bb86a54971ccb38b84bd7d37235275395e12ab12bd0d1cd4305b4b926a7878e925454ad51b1f4730b123d52af24e3ef5))))),
(b 149
(b 169
(b 179
(k 0x20d035a4c306eafe5a869ea8da46f325296a7a928594e2a73f6570912a4ea9e262832ee568395350d5734d3b7e87d157aca62a93654f21)
(k 0x54506a94849d46deb0d247094b4f7374a341c90a1261a369d939424c34ed1b9197686bf43fd0948e5620ca3929ba8da5a0a7a1d65474ecd35064303))
(b 113
(b 171
(k 0x3aac4c32048b5152120cf310b28cba6c9864689290a1c1d51643986419366489b909c421d769090a588d2a90e25d885a6b1143d094a4839632122cf6dd)
(k 0x3daed3687a3e5f9024293b0b0bb3ce1258a0e61946e73dc3057a6e952958c64e887bcd1d444dd485455d854c3d11274dd20cf6f50bd4488eb9d46a1952909ba4e8dd425215888ea847b2758703))
(b 134
(k 0x19546fd43d0b17681a1613b47bd4832548d40c9d1fd073e963213fc206a38897658a16bd0a19fea381a1621ec11f48942cb17a888a0e5b2550b2c5fadd)
(b 190
(b 171
(k 0x20f1b1f5372c47f55c4692a85916dd09b599163a90e5189a9f50b28cfe2654f29e449877747d1a5b)
(k 0x23e5b46ccb3dd234350944507163030bb8684ac3c859394e32d1f469661625d91f0f4450342d1f4e885a6ca919cb10b1548fa8f21c93a76a2a062867d224a1a1abb4796d82f5))
(k 0x40c25ce8da86ff1116ebd49ca1254a2303)))))
(b 129
(b 113
(b 179
(k 0x4d902bd3cc16e3a14c4d4846f1d2a33a93a09a9b4b4e941a1c16d364586f21c8126cea3cd2d3a50671054c6e7b4d93a4c8fe098935367b4841edf6873790a58837a6d06a9)
(b 167
(k 0x475d3032a4ff44416245c75114960637b742047b2d9764e9522149d589160ea8726c2053e4d90ea922cdf0f)
(k 0x54893bed1148e12749e66e849e230928c0933587a46dd3a5fee7116889922edf6588a31d26ea0c8ea4b0f7f86eac64703)))
(b 134
(b 154
(k 0x3c52323a94a3691bfc73224bf1038e9112247d1e51e0fb112251d27562f5)
(k 0x112fb088c8dda136ed1ec8940e162229b40c5926488a92328ba1ca3c9d7a81bd1276a070b07d878ca5d91237bd47f19d0f213fc23a7587a3e93a366988daed031f5fe8384d9c48340ca527616e9))
(b 169
(k 0x5fb9c375ce24b095a50d3760691bfc732068da3e94a4a2b303909e6939ba7fbd424b032a61274aae79844a0cbf23e5a0b73b2fc8348d0305d96a26430b)
(b 173
k0
(b 190
(b 167
(b 71
(k 0x14522c8726c651530b47d0d2a2859db032769389ec3d1f3e9125da5251e1a0b39e9f5291d43921d1f436168f)
(k 0x10e892fcd92a4670fab110b329628f13e47962818ce4488b2a48f8891f50ca71be1669))
(k 0x87a1a7f91a76ed1dcd3023cfe9d96c868195a4383e9da5b2a4e99486529d031e62e69948de2819471f4871c44d194c77696d360b9cad1e8196c6f20ca73a5130b))
(k 0x2971d3ee068d8e92a4b18791ef510e4d8f6224e921ce26c8539cc7f5491f0b))))))
(b 125
(b 154
(k 0x6f2eca33c4ed41ca10c92adce83a76959da91bfc39dfe26e6f2361e959faf53e437a0e0f64094a509126f1e48f6492b3c4fd48d074a5252cc424e2a77c837a6c09a791c5074853652962419ed570b)
(b 169
(k 0x25285c84ff48c42d76839fa1772130d1e2ecb33cd0741cec253096c9237d91e095389d4bb2cc3e8e28331ca785cb43fd46f7)
(b 134
(k 0x15b41d471bcd30df0b364c1bd41c61696885ab506485ee2174d3fd1ee92847d8255e2812262251a16bd)
(b 159
(k 0x1110abc2e5a3391f1308b07140916518cebd889d279986ab)
(k 0x838ef130f7899fa7f9d2a32ac3dd1156ca389a8e7daf4598f11d4830fe8f9097a2123a90647d5c3f65b27037ab65a88c1e260849d51640af4e920cf330d570b)))))
(b 135
(b 167
(k 0x43cfa37a2677484236423793e2748d89b742347d479364f93a5e962c91037da52ab88f20c85869ba2268f2c642f9)
(b 173
(k 0x8793ee709b3b4752b3b51b1862750f5ec4ca3a22959029c9390ba5da1c811f47123dd2c90718193a1fd0644d2b46d292268da4a95a126751952f9)
(k 0x10f4b5f66e9d281a3ac93652144c0fafb64c8cf9)))
(b 113
(b 94
(k 0xfd4a423add8991d8186ec74fb73bfcf919273bd41ba7b4d8ea4b5032e93a1bd530b)
(k 0x22552469d471152bd3249528c0a9359bca33245b3d90640d1d3d43da26739ba8ebfc3cd1120d0d3d8ea81c2ce29b))
(b 179
(b 169
(k 0x832744f18e96966429ea4e9cc991066ea06278de89106ab8d25c94618e752e65a5393a4aca73d5ba95)
(k 0x1925193c648ee05d3bc4cc91f90a59a54195114a94644d47485ba419526f083bb91e278b67f92a9d))
(b 167
(k 0x8d5e9dc234aea38b6dd27437a2634b9c4851e3793626c8f43c83468874eb242562692a061cd13256421622daa4d908f4ad5e1af9)
(k 0xfb09bc0ce7449469d8b62349d03ca8cde4784346b74e7226264448d1367ba52e939c4e8de469625291e4ab75921297b9bb1b037bdc9d2d9126ec4d0939df2ff))))))))⟩⟩⟩,
⟨⟨⟨(b 123
(b 175
(b 113
(b 157
(k 0x11d3ed1abd11f748e25e88d49b244b90e3c8e618d26a3)
(k 0x3591a5b97aef384cd1c41a68d5eaa4a33a47983f8da8d0fe87a669786d48a5ca508d3f9f636a1dded1324779464882cbbd2e64891498e2d9))
(b 95
(b 197
(k 0x974cca5364d12a4a7152166972a51a328be389b2669fc3bd6254a441f6a76896266926389e6c1)
(b 173
(k 0x74a948d0e1889f26ca528aa3e3590e489d2a9029ef93f90e974692240897344d974accc1)
(k 0x7b19c8d25e7292a22ef2a421b373f9226481c4fe8d24df2d915777a22548e9404c9244f96c8d934424db2e950c8144473598809d2c924c9734ca929dc717)))
(b 173
(k 0x3bda28d2ae469f23da5ea924ca506b87926365397495f4a50546acc20da21c28d54962649b20815ea0cc10ef59a466b1ec4329d2e67)
(b 185
(k 0x1c31102b1eddea1b4471026ba54a4b946499226994e97b6412ed124dde799f224cef3ccf73ee02273513448f43d4374acc126d9519de5e90e48a2268877a3ce1474b12f56673)
(k 0x3bc19ca74bc8d77b44fb04b2448f0f29319ddeb31de21a52648aa3c92211a49ca55f4edf2d9)))))
(b 173
(b 187
(k 0x20cd6a918264a9d2308147d2e4389325cb329df2153749b4b14896c21e911ad1f749e66688d45cf724c24e76e93c5829f)
(b 183
(k 0x454469e697a0266a1ea9484e908343cab25dde0e93ad350d549621fcc14ccf34fb4511)
(b 182
k0
(b 191
(k 0x4796654ba52543cc3049c7ce929db20d980a727f3a552f92f47b91e3a53e549f2266f143d2222af13bd0f3e51a0e93fd5c6552c80b341ee8177953331c512d1)
(k 0x1fd4750c202a9a99ad1f1277797a9ca42849e6a1a24798893ccf74752b68a1f33)))))
(b 171
(b 107
(b 164
(k 0x8fa4d3943c103333a68e54d1787a46d14bcf3)
(k 0x3ec4c8f68a92e388fa43a6622ee93ed0f2ac9da0a7da1f294cceaa31528ea5a0fea949a2258868cece3334f33ac04439268e8969d48f4850f74a66c9))
(b 113
(k 0x1527b74b651108964a3e49a5e0e67b51a66e33ccef)
(b 95
(k 0x24e77a66abb44b347d1108d3fa66f90b37492e5497a06b3facdf3173cce30d152922549e72f)
(k 0x14a47a8c9124c24cd12cdd28499a234d1444b37c808f4c95363748d6ab99ad943c3bcf64c8ce7c9668ca86d13ce2e979fce3))))
(b 169
(k 0x126d938c971fca92cc5980d126a96d6103055494c445624792e0c6cd4155249a34235522d8964788b95c5b49accfe04985db3431b258926365528d0934690239a5674acd1323)
(b 157
(k 0x7ba4d467b1ca8b87b1ace924d1f6494e14e33bed3320299cec996088b92473395469f12f21a499e2e54753e10ed3434f13dd5679880ba50d424f13ce2f13)
(k 0x22e98b4425e1e979b27481fe1ec103fa0553012acb12f40fa9f5248d5ad11879d2ef68c8c20323304a344c994cd3f1b))))))
(b 171
(b 107
(b 164
(k 0x41d632347d094a1d867883c4f73b19c6b2e51787b449313bb681f672831c46723c6b8cbcc1393ac652623d4623f53418144ea41a0f19394f1097418eaa39d894a77531199da0e99395134be1ee9)
(b 134
(k 0x939d9f69a952919b2888e32d474f103acb52e449e20d287518fa4b4e587859dca8bcb43d3c44543d26e9)
(b 174
(k 0x28c450e554a226191e40c344590248ac4277193fdd21d31f116438a2348c251cb491729f69313b36ce94bd1751847676879f688b8e6a8c9e62774d4b4e343c9348de275)
(b 109
(k 0x20a753951d44cb12241a2fb42511395c66189db8db6152931151d27682a7e97a1e8b9d5d32921e3581567b71a0a753dca924e8e44820d2f1d24c132e96ca3a88a0a759d83aba4f72a49343e2f15)
(k 0x873ccfb1c49330cf1444f7)))))
(b 125
(k 0x7cbbce908fa35de6497b0722a1f48747c91285d299887cb483455331c5f2d93cc222b1415f23c4b1779f68a97ad1)
(b 113
(k 0x165df0719cc92342dc9713b4552e5290e7574b64bd04bba473519260eae924d92588593257ae3)
(b 185
(k 0x4edd287a0666b65110b780b44276e9335b24b86568a2238a248111e1f32d335156ca3e3d8e288a0e23ea33e4ef6897a73)
(k 0x21d474550124d331c6bd033b6526908e29991af9145425036ca22112d93bda266aae728893951f4a5152f5c67f)))))
(b 95
(b 99
(k 0xff0f35c92e6c95274cbd173e41b86ca4cb92a5114e62eaf8e9384ef9797a096f92f5feb3)
(k 0x4cc4bd06ad85cbfdf24b966399c6bd0b34ac8d0b92a52ba892e4d31876668be38847accd11c4b925ca9419c67f08138cd1a88863cd07444d125ce341a2ec11723d952106b32e431aa65ea3))
(b 113
(k 0x83068a85dec32444bd2297364e350d19404c9)
(b 173
(k 0x46cbd1ac2cd1e54a44c1025eb694a76835e99219a90af46b7c8c608dcc64ea19f582671068c9223bd8616b35942832047ca452e7f)
(k 0x31bbc4692e92a5e839d2c33ece34640a78f52e61acd2217a8cbe4adb0c2e63647a0e3d88f59a8ce717)))))),
(b 99
k0
(b 129
(b 169
(b 167
(b 115
(k 0x5a9c4a938c409c62749323dfe274dd23d114646e9fe499c7314299d0f)
(k 0x25d6a432649d29c5894e4993a4c90a1d4b125c9346c9d445125343c1dca2a1e269ba68a74b68b8de11e7125c9d4488bbad3b3752abb))
(b 119
(k 0x2649d22c8f29cd10814cae4b10298def14c962c70964790a3794e43aa4205324a9da4e8de538ff4190a97)
(b 161
(k 0x929b268a644acce51a628c896092aa52b2e93aff12e5c98e4b266868309543e8640a364294ebb)
(b 173
(b 207
(k 0x1b25da1e279da4a8c69d28c274a37184e2a49728cce689722180652192c7e9d54d2b4aa0c34d464b9d2498a3275b25c849b4e226ea24c7)
(k 0x1114092a531bd310ed929a2639b224aa95fd5eb5a766708128d0653898a75762771548d254ac6994e95cc512e3))
(k 0x15ed32e497404a7078946539d8539a688b6453902978dc5c3184b2050663888c3d7611b88aec674aced1ac998b8a95ac9941c89344498a3418c6959a6359da4cd0e7695)))))
(b 134
(b 160
(k 0xf69d070ca4b29ca5a44a7c6f13e9d9ea6e9fe71a9449cce44a5a4a8ff43cf134d2d2253e931fe379ea8b9e2a923a8b9fe25a9f879da4191d414ef2e88bc25053d4de41d0f3fcf52d4ed20d0297)
(b 154
(k 0x1051023fd0f4b51729d1d3c6229ca4a9f08ebfd294ec8940a46e307fa2c872053e499324a912c73ac11d879c69f358b2829761e51d21cb122d0584850e12e3464f106f8cc3d5ef5)
(k 0x6cc5c953fc8704d5fec74f9623294e4ac2443d3e5a9fe4aaa40934f8e233beca944d0f40e5a7a8579fced049c75a691a7c419264fbfc24d3a8895e54bd612e3)))
(b 176
(b 154
(k 0x99bfd0f21e2e91e3a962458bca9ab12ed2540a7c2bd1e438ea329d22c46f4953f23d02a9)
(b 160
(k 0x892a4b50892d483a1ae41fd6a4a946c73d4548ea25a9da07432366f4b8c743cf546ccd10f46c7e5d43881c3d029f)
(k 0x11b11b838b67a90e87a7c213254f8eb3d4898da5c2873d87a0e7a8539026725636a907d83a4a8e95296825dd70f29e3615f0f46dea1164ba7cb521499134bb1e405b2ed0d3e51a1c519064baa58ef3)))
(b 183
(b 198
(b 64
(k 0x44c75fe75b451b12651b1c2ec898aa2274a46e31d2475c67fa1ef5)
(k 0x4e932f514d3b28ceb4b4951d67fa0cb517b719e281a661e672c3d0338eb23c56a38d0f96a7c3396a4a9125797624edd3c5ea77))
(b 90
(b 234
(k 0x1072e4e93fc455fe8ba7a75a5ad11ca789fe9f03c61335669d2f5044c75fe7a9d281a1288a5ae3)
(b 225
(k 0x22eed3451b10f4b976eb0ed78a1e9f2249538c849d2a6a2221edd3a63a77a02f5)
(k 0x1e2cd3acdd1baff43c4abb4e30677f9c623c677a96272abc4aa1e7184d4d5fe72a0c769fe2ae374b61e3a4dd4b4d29f)))
(k 0x689a72d45cf32364f9a671c74e51a2ef3a443ce98ea0288a12799def5071a7da67781131d6ea2274b8dfe8b89ed7d3749d171dcff7a85abbc9f38c78a1e1bae343e3a77bd6ce6f)))
(k 0x1526f3c42047f2a4895d94e2a56b1743c10940b45066e8865abac176812be4e95a228b9d28d83763abb879d6f5)))))
(b 113
(b 90
(k 0x129879a6e90955e9ba3590f251412f5fe1a6a97d93e49c54164bda29d2439a21c50f6e82ca5c9f1ac872f53981c7469a068a93e8b93360d411849f1034fa4df72d)
(b 94
(k 0x1e6e93fd01454c94b4fb0ea25a972c9c23795ed30ba9d9ba968515e6f534e3e0594fb4e071d)
(k 0x75549a2a51e4952c47127c22a3ab4c6d5494a890d3184b2548f24299251881a24e928cea97081a9ce254906748ea23e692146f3cc711e4a33743ec05448c61ea893cc9613d2d18cf3379d58e93)))
(b 167
(b 134
(k 0x8723c9325c8491e5892e8910941a22999ba92a7e87a2e8faae991d223ae91f4dd1bae1339b249a743e90e6e9021023d4991e9f)
(b 120
(k 0x4252543cfd47cdd3ecf33a51102c932d1134ea7492638844bf49d47d0f1d)
(k 0x52a0c0de3b4e9065392e0de614c99c1e68f30a2414cce9f2544dce1b3a0288a1279a4a27d0f4dcff16579d5e621e71d8f96c47df6809526e9fe84a22f9)))
(b 173
(b 134
(k 0x475d22da9410e748df0f33a74930dd8e8fa74a768b8e249a545e9d2409269f)
(k 0x9ac0529174505ba81c74e14448a91e709152750f2d92a4fa233110e518ba4a89d474890e45d45e86539262128ad25114cd3b7e93eb709dc55254e84eced114a9c222ae94053329d4b38512f9))
(b 185
(k 0x6725d3d2a49528c9f089528f2478e2498754f90eb710f749265e8bd25ce9424931747131d12475092050120649ba53ec9)
(k 0x409f6c9454d344c3cd0140d4769840e5ad3204933a424cd38e90274a033b43d929f)))))))⟩,
⟨(b 173
(b 95
(b 124
(k 0x1646e41ae4b12065ca76889223889125df6b3166c6897929223d9e63ea7416e228ca0290a6a389e65f53b1c62a154591c438995192c4870e210c9150cdaa0962d3929d2a9)
(b 99
(k 0x223153ea7cf90a73e91eb33a4698b3495f2979d2a9)
(k 0x49c94a902364b1f49a1a538ea888498cb25204e91f5527f1154f9667991547d391d51a11f839fdd2ef23e439721528facc672e49721c9d928ea2870d4cd1527a8a9d622f9)))
(b 107
(b 129
(k 0x4903ece45b99a468109d92a66223432c4b677a34e904ec3eaaa1884c451b41d02749e27b03eaa6562a926418929f4e54e9dea7)
(k 0x54a4c152e5499628694e889fca89868a8ea74bbd43088cf4938aa125488323ca974b240e23ec548d3a4ea2e51e0938dc548a9f5093a53a538e508d99a323d94e69c555291))
(b 111
(k 0x46be4c925c6103ec451a040af62247a353b20c8b24d3946d073392ec1284bf03ecad525fa44b307097a8d2850d88840d06973945923d23598f621a7d3945923d7212f3d2f491394a1435527f)
(b 99
(k 0x4b9d51ab909ca4a938191eb315392a769792f236067495313cf6a92fc2354212534a34e94055f06f3696297cec25e4a978de43562818fe47ca42850d8a9d23f962e5548f25b)
(k 0x1ec09777c0cfeb34440bd46c94ce3a9092f4818f68d3a4fea9)))))
(b 107
(b 164
(b 197
(b 160
(k 0x1074651f3f513)
(k 0x225252e4e50f783a26112f78ad4519444112f3499ca43a34446729d94e5f93a47ca72fc81445127d043c95125883eae41fe2a48a2689a89462028944d834cc874a46729e3220c9d165111c5cb2d))
(b 177
(k 0x12d094cb4c3a88fa51963472e4e50a8a4cb13ccb24cd2b224a73e8b3c64b128e5a4651f4b5d33b)
(k 0x465232470f274592fd373dd0d51c43d1554d3b434b224d1a23f4736d0f2fcfa203473951947e5b251ca61c44e9)))
(b 158
(k 0x43523154453d47d3312d46a76789f688a0e9c9d2c120e86849c3d0d9692d43552c90913e8da8690e619167488a2468ac7d3d434e906a339732d0818a9d205a591a4914965a86aa52701)
(b 170
(b 184
(k 0x11b1434ae5a8fa529291150d1225c7d5cd1c57e3625e224657323222499725194294843a5cb92847528e5b2f03a9c52e0f6972250e669420a35ccbc29d2f1b38d094984bcf4b94348724c7f29cfb3b)
(k 0x4f49343525092aed11a38b180a5ea8b34f3097a3a1e8fa520aa498e31b5d592519125ca221472521e032d))
(b 146
(b 134
(k 0x43aa45d1a497384b12044b4f78dc8c3890e49a2a3ecbc2a4f73a9c311)
(k 0x97c249322444666449074245ca1e9344652a304be2aa90449048154a127986a2c8225532943cb4ea12f3faa5624bd232e52701))
(k 0x23c8946c8d4251504ce0f3b4050f969f4e1)))))
(b 125
(k 0xb69d22428706a99a6a3a6a7283e9d4bd2c491396229920c489a67290e0675094e3f91f44aa641bbe0e122a70594494e48af4cd3262297)
(b 95
(b 197
(b 164
(k 0x5392f071c4b147c9d244a31228a9467993a4b94a8f926b91039c83fc947136e5a25a7f46939444e5404fa29c972049d1bd7a115d2b3)
(k 0x972a5091c47d0e983847d63254554d3a42a64a3e922408c26490f2d80b9421e0284848a4cc91d42e4b2a38a859a9c9d28c3e902b909153a5d7afb))
(b 182
(k 0x11a48c043a8afd1d331fe5ac94351f3bc22a8d3289e994b1404fe286d33dd3d454ea77be42e4814e92e3880e4fa64a572d455255488d2cd3306c25a443d9f2a1a9e719fd4ebd)
(k 0x455a6f9172ef21d013ecbd1227ca025c9521def934cb911534e02a93f854c04b93bd7b253248fa2a081539fdf6219153ed92999cae3)))
(b 111
(k 0x12d72c4438da612f154252d88cac12e59889ee7c892b4d52869c66308aacd2e889c703)
(k 0x3391eef25c8d394494d3446027c97aa912e03b2ac0c4b34d667291e5c94240cf10ec8118c4050d46840c04f94a4c9969d2e554a44e30a18a92e338f65e833bece5719de99)))))),
(b 175
(b 102
(b 160
(b 91
(b 197
(k 0x1d0b4891551311fa4aa34f1a73922a77a0a449e77b113949de8f9e6a89a659)
(k 0x15f12d83a72ef465434a51b32411f2dd4e368e8ce3faae9dc148f94277a3a4481d62b2d4f4a19db64282818da866ca3aff))
(k 0x1644be568382da647b21636488ef46c2ca0a8ea327098c91ab93419e56a1922103513f65e8392945d1d4f51f4bcff8d97c3f4f63f8f2a3))
(b 153
(k 0x14319c8ea2a79857e0f2d2f5f2630673fe2a829e692a228ea0c8a9f67997a8ebf491)
(b 146
(k 0xa2b64fb445054e423691968918ea0e92bcd15)
(k 0x673cc1235720d1f77b45172367c9e20598891141c554190e38af43eeaaa08831e672d177a0a8102a9a283779f20d11647177a0d1b3654207177cbce117d22a7))))
(b 112
(k 0x96b4d05789c291284f336ce929c830415068f21d423f8f62568f3f46342a8c18e56799fe419d20a2218c66d1b6715387cb4c6536ce9488e1245054443860e88a5e633f50289)
(b 142
(k 0x2aa448f29c811de749b6328ea4c93a106a72648f3a4db40a24a112bab9f28093a338f67d9b6b1)
(k 0x405e2cd29cdb23ce9094ba4b22bf15388cea10a12e8ce559121423d90c895193a87051bbd1e3c8ea309168a9e202c8e2a777a04610a177bc44adde3fa8d195eae4b1))))
(b 171
(b 142
(b 102
(k 0xfb082a76fb8aa0e41a6690a32799fedb094d0cea8ca2e7f894c9d5751d1f8eba4f708ec5d2b5ed334ecfb1c43ec851c4ce99a0ebf28e4eef)
(k 0x81093b6512a93bd191174089e8ca849f1125491e25e731e51750a8c6d92223cf977a42b1))
(b 160
(b 102
(k 0x3ac14135de7fa2a848969063ad93cd39326429053be8a22e994b6420fe991e475115464ecef4b52f3e4e541c1c2660a938829d48a5e9ca7f8594a50b1b)
(k 0x23c8710a479223a8419648750b64891e481089bda0e2fa366c9ca26a97a52829bce54188f1d546a9))
(k 0x23672b649f444f741c96a3690a0a8aa22849724ed4341d3946d175499a5a5094cd4528d392448f2c4a1044c45b6a94042857ecd6cbe43891d23c8b3fd724388ac1cfb46d174b952f3)))
(b 187
(b 169
(b 102
(b 125
(k 0x913ac84122754393416d22338c6710ba3a84e40a0cbd)
(k 0x82a8d2b45c852446c98c6d09593d064c84ed064f4890a13d454cc7128cc6d3091278cea7274242532697a439a220ae90dcff23cfb418e281))
(b 112
(k 0x20ad351a3ce529c8110539542409fe95a0cb13c46301c682f1699fe20455728811dd6291)
(k 0x146a70e24890647946a12640654e99dca789468703cd4e7120c655093ab9204b1082ba5460ca915890e8c902d1)))
(b 165
(k 0x5fa2e972a50128c733ec27ca32a50e409422689d98c2aaff949cb215148ba8d2ee909121d424591e80952cd)
(k 0x5fa2d3e4295241a0258b94d105e89a7ba5cd147d7e5c95280bcc2750e47847a0ce5549a213d9d98c5f11da3a3e9ec8418cea7097a8aa5223e5b1d57e8ea0d2ee9)))
(b 169
(k 0x41aa6d71114ea59460a99dd0d064bae52b09ddadde7fa868f9ee88b44116bf52ca144506a3a4639820ea6ef9593320d531cd434acbf3c67707)
(b 142
(k 0x20d570973abccb149c93820c5a8ea5ca32262a47962fb4cd110a94493e041bcceadb28481484ef4b962ff)
(k 0x41c0552c97a836d94211241cbd073c517549333c52b3fc835c8e602cc552edb4642e5a6f14fbcc225fe11ea921c7b28c18d464ad153fd0690a5ccd83ba511))))))⟩⟩,
⟨⟨(b 181
(b 207
(k 0x484f312f719e69ac05113dc54e767199a8e9a2819b6799ef1512d499eec90b25ca2246952bd25a117355048f5658e7b9a2dd)
(b 158
(k 0xcd3e46132438d263097e6c8a964cb4ef0e34be067c99241952bd)
(k 0x13b484932fc7f1ccb73e42764caa7937c99c77cbc7b38c0cedd4792e9780ce8f34d4cab1cdc68b9f2bb088cb5ba799b3191e60b738cb4bd3dca97182cb1cbd2a5bb35)))
(b 82
(b 157
(b 120
(k 0x103a1a6a47c54f337493)
(k 0x2232f485434552326288a26849ee909ba8aa463105dcbe1a888386828ad0c44c7511165709ba8acd6264d0c66c8925f8fe47817af4d923c7f449a43dd2e819265d881a5c7ba06bd20d12ab))
(b 169
(b 207
(k 0x127214b51931d2318f053646ca72b8ad28ca421b38da09e70d17a6ca1a9099aa6a0aa296e509ee459bb11093286224b531444a16c98e7b9e715)
(k 0x11108b9cefe909178899c49912b307386a432f22a979124b9a288aec8d022e5b112cd7a30992639b282b943bd8e5e822e5abd3754588a0a68a2b19))
(k 0x308968d2e525ca9324b35ea2a77c0c5b9525cbccc7242147054d5192de22559925d93507922d922491f154242466a8a91e9ca9b193bd8edd1d65da32799de1de9722ca1488f73756ed1)))
(b 203
(b 142
(k 0x2444bcc6f90f2b71f25baec485ba79a0619b0d3dcdd485f3430dd459423e92f19)
(b 169
(k 0x12d6c888a4ca94865e8a833a4c7f23d665cdb44b62266a42272a2a5a90c5e5ee50932cc7d969727999a70a2a1f4134c99cad28aa4db208f6ca8c7f2447d54849bdce1444cd1696cc552f43)
(k 0x90b95725999a54c0c25e4d5c9664996ef331c24519598242674592647a8c4551ebb08f8a87923e5a36a131963b74d9)))
(b 60
(b 225
(b 157
(k 0x9caca909ca1772b75aae55a6b0d374899f255a6a6c96f151766692679c7509)
(k 0x50d7b035caaf0d4749333515424dd0eb9ca2a50ce145d01425193bd356eb1c2071548ccd425f2d91056e96e7c86ec55214351da18f937632d1))
(b 236
(k 0x12133515424146a9979de7b906669262a49363a2a4e509455b2f917655a2a5e94672a6a5bb8c3adf25ba2a7b9ded10d15d96690952638c79a99282a32dd)
(k 0x4d5525bbcd09143869b227321345097584bc35214e48d24deef905dcbd13868f38e82a6cb0d3de4284b8c45ce6242bd4349372a568e8bd8c8a7d051744d2f0d9499cd05a1c0c44d76909a282a32dd)))
(b 225
(b 49
(b 157
(k 0xe54a5354747297655e0c24cd25b9565d91f530e549a6a732224794672a5e1f4bd9a95289)
(k 0x11947942458f2dd394971f4a940cb90bd7299a0ca8f1e4894d45911ea926a8d6ec4466b652f3cc23e0a5196e4b85ba2c4d1f4a18ca5ed1))
(b 154
(k 0x10568aeca1464bd234933bd35096aed1e499128ca6ac7)
(b 166
(k 0xb738cb94d44d4d2a9)
(k 0x2e4972a4cd225090d980a1a8ca42334549262c91b2d0936ca5b390e596c862284be472a6a505294e4cd868bd8e8a2892bd334934fe2225c8f24c6190a12e3222969d66d8db8c9ded1))))
(k 0x3e4dd0abb7632908b284a063eb1ca925ccd1f2d90bb8296e0d28b284978cb443952651a6a3c9023e92ee3)))))),
(b 169
(b 184
(k 0xcb3d1c44ed2a0e33724dfe90855b7c4994e4a8deff44d0c0deb9a1aa69d8ff4bd562a67124c836b838c35930a7469564ed0cfd6f89337c9baa6ff4ed1327)
(k 0x8947c47d5624343a7abeb68b1226770149c9d87f97aa64a9ae7dc25130bd24cb1559ae3ec4497ba4ff1097f95697890bfc9309da1cbc8f93840af52123c6b185630d))
(b 113
(b 100
(k 0x649bc691fc22b477ea460df1d73a3e6bc9c39d01889f630ac448cbd4449b4c52181896aa545434c780a7a7e9d2e51098e88fc8d2d40c9b39e227d84bd7a3fcb602f1)
(b 124
(k 0x54a249b03fc4d4780a4628e992848526c6926d14ff08b4b6221ec8948dfe729d2898e522d572ec898190d4548b35c893c5fa71)
(k 0x3c65b0126c8335d02a9184c9152459427887fa1a939ca9ec54f13a4a14d8455f678a067fb1d1d649c449dfe89a46818de7e9ca8e9e225af147d2344cff40cfb3950d3a54287)))
(b 89
(b 193
(k 0x3c455e1a2474d4a5412e4bf4862afd4451f39cd712f90a265e992549270123a8099273a7aa1850ca75eb7d2186a460e269424a91ace72247710638926df3262aff)
(b 209
(k 0xfa9b2f4a70718a9d2b709cbfd018695292a4678a3e7d843dca9912687bfe2adf049cb60278a467f83f4df3548d033fe2ac9076cbd03266027f9cb21)
(b 201
(k 0xed2f499087bfcfb8a9d296a5290884b1d0d9a9f42270991a5290a3a74a228697a739ae8182696f437fa2440d7a7dac488a12f1)
(b 217
(b 183
(k 0xdf2c4436468ea53433a55f4bc2d32f8097a87aa29ca42819d2769fae5)
(k 0x43ced40cfd04cc3e9edf3ecbf1358a84dcd52d4950f649628e9d281ab26f9ca86a4323085819ce788f62d91540d0976cbc0de98cbe2a90a3a44864c55094352947686ff))
(k 0xe581cbcfb3b476c8c2dd1d7fa1e8f8a1c7d3d37e4610d72a86ff3b4fd47e267882f5fee535ce73c65f77)))))
(b 105
(k 0x21e9510f73cbd0d49d233c503097c5606788b7c4d2f80b7c9093656880c951d5e880af5ce728e521ebd484b72b4c939c1ae1e909da41a46739f62aff0879db2f28602868b14852350dfed7)
(b 97
(b 149
(k 0x49c7e2a76b9410b1b6fa3e9aa3a126c929e4f0110f5ea1290a3a5bbf459e4e728d2a18ee5b992435034f5232dd433262aff)
(b 134
(k 0x47607472368fa428ea1278a4e87a26df0a29da897d9e3231155d92693a7a8e962ff)
(k 0x25a90d1cff49c23c5b51e2a07fd1cb647a4e5dc55be4fa6c23adf438fa74ab422aff89893d1c2f4750307149a4aff47c15d1fa2c04f16f9dabd)))
(b 81
(b 159
(k 0x4fb24770ed24d2a4fcbd27)
(k 0xdf2fd134bc8f80b6717f9da951f6df8a9d24fa6c1125fd1dbe4fa3e91a5ebd132101c1a54d62263e12b15424ed3fc939ba4e0ff4d93e4ca4676927151455e927013c68ec9))
(k 0x64a544852abb0fd6f92a22aff424ed6b9ce89a068905389e49a42d72fe0210ad77f9be789fb27)))))))⟩,
⟨(b 157
(b 123
(b 95
(k 0x339d4b124c174716496e498f67c9940fd268e9f2559cc23cd238a04a90ce7c96ea7)
(k 0x7303a9cd9243864c552d2dd0f4351e7b3e40ae8f184bd2051d398d63d96ea725419e02498328eb1d43d92539027ca64ab))
(b 95
(k 0x7e7308d1f85e2684eab3fcb724c2346e809f2408dd484f939932b32068a9fe8e9ca5ea6aa7)
(b 158
(k 0x47d1149ce50d30ca921b21324484a739aa69d8d63d90e918439ec8b559321ed932d)
(k 0x126f94ecd948cb73244c94f353844ee424c890a3c9948c165e65e89a54aacc93dac47c9563e4ab358b70833751aab22cf6c3))))
(b 142
(b 99
(k 0x45c64654351d3bc478ca40a1e5b952bb0654196a2e8ea79916c3096a3cca2464b778969fd2b2fcdb234eaf12843f9034b5e65496a6c846c0d451947543dde07980c14ef525bab1)
(k 0x78a3c0eaf14351f2f474f705dc6c9a123479124caed6d29dba459b68c88923c3fa672d47c9902ba3e570378c14265e63f9ba45912539b66c9eeb7))
(b 152
(b 169
(k 0x10149c6ce543cf70b14897623d870d1423a85b57672ce42ae8672cb5261e28b3959a1173361c4422d87090b59fa9e9ba9a91a8ea9a761d4a153494a769c95693a190715)
(k 0x12f36d5943ca5a3a9c926439b654c0cf74550903acd50f6688ebc5574bcc32360684aac0f70f77adcc9))
(b 122
(k 0x7f72a2c931f51903ad0d1625e71286979f522f3077c6e328aa7288921444e13bd1578822e232d465213dd41385caf9)
(b 117
(b 197
(k 0x5d9e639a36849ecf90737c99a84a9c419223d91a538a11847d50cf139c0c485b63997a1eef936d5740e5629af9374bd24cc289)
(b 182
(k 0x1e2f924cbd2448296e1cdf25d9fc1cc896e9e270a3c70b251d)
(k 0xa9a0c7b2643da3ca93244191e649523d90e7314d505f28e96e4899254a246e86e24a3aa587f4756e12d729ef414548c9767f375f23759339)))
(b 112
(k 0x729227f1f4bb1225da3c3cd220e6f12c5f282c6cc9082b74559b69158853be4690fe9121dca2ac0fef996c04db78847bcc87245761ec9129cdb204969f248a1a829925392d132f)
(k 0x8cb6d350d25b9023aa2412df281845be4fe5fb9449a063f8e28485ea2cb51d48f668384d2398dc4ca46449fcbf6ebc422c225e922c3))))))),
(b 159
(b 108
(k 0x4ac1d0f115438da888e2c321e10659809bab102e8ea831246721e02106791fc957e9f6a3)
(b 116
(k 0x3d50f4952d3741950f3a8fa458f26e9470926e84a4e49dd68891187818516db1944910679969bb01)
(b 84
(k 0xf540428c9d4f6027a8658e932282ff74d0c20dd28787aaec9f8ec7c4594a419d24390a4493e4b4e947532fd1464f8fa91986db)
(k 0x2944548352957374834e9948b26422d4e0fd4c93a611e4c30fd9b906892eccb2d27ca3087aeca341a228f93b1d))))
(b 154
(b 116
(k 0x10f425114044f9ea3292a249fa1b7451252d41cfd45c146d)
(k 0x10125a1fb2d1bcbb25a8932a9451164690fd9694a8a9ee4aa1c7128c232f521e0a8aa9a9e97611994a95d206182bacf741c879164c93e6d97e44a4efd969d40ff1921dfa809eaa1))
(b 149
(k 0x21e3b05099909470143ca709d40e32203274850f8ea6a0af4eac47921c7129e0af509587bdd15)
(b 109
(k 0x11341a565d88bc3c1d61f2940420c853a9431f7eba425afd94a3e8991f7f89da3e758289e943157db6cb112b429b68d9fa4f820cb234ac51d1053d8a64f8ce751628ea4e95895a865aa69e602eb)
(k 0x3aca10f53ad3236c654cd1d20d3a8787ab0c7950a1cb1)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x80060040102000000000000000000000000000000, 0x400000000000000000000000000000808a9a08c0088008000000000000000000000000) ∧
ClosedState 279 (0x240040102800000000000000000000000000000, 0x40000000000000000000000000000880aaba08c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040840102000000000000000000000000000000, 0x400000000000000000000000000000008a1a00c0010040000000000000000000000000) ∧
ClosedState 279 (0x80000060040102000000000000000000000000000000, 0x400000000000000000000000000888808a9a08c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x800040240102000000000000000000000000000000, 0x40000000000000000000000000000080aa9a08c0800008000000000000000000000000) ∧
ClosedState 279 (0x240040102000000000000000000000000000000, 0x40000000000000000000000000008880aaba08c0800000000000000000000000000000)) ∧
(ClosedState 279 (0x40c40102000000000000000000000000000000, 0x400000000000000000000000010200008a1a00c1000000000000000000000000000000) ∧
ClosedState 279 (0x2044040100080000000000000000000000000000, 0x400000000000000000000000000000108a1a08c2000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x8000060040102000000000000000000000000000000, 0x400000000000000000000000000088808a9a08c0088000000000000000000000000000) ∧
ClosedState 279 (0x80040040102000008000000000000000000000000, 0x400000000000000000000000000000a2aaba08c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x80006004010a000000000000000000000000000000, 0x400000000000000000000000000008808a9a08c0080000000000000000000000000000) ∧
ClosedState 279 (0x80240040102000000000000000000000000000000, 0x40000000000000000000000000008080aaba08c0800000000000000000000000000000))) ∧
((ClosedState 279 (0x40040903000000000000000000000000000000, 0x400000000000000000000000000000008a9a00c0000008000000000000000000000000) ∧
ClosedState 279 (0x204004410a000000000000000000000000000000, 0x40000000000000000000000000000082aaba08c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x2840040900080000000000000000000000000000, 0x40000000000000000000000000000000821a00c2020000000000000000000000000000) ∧
ClosedState 279 (0x880060040102000008000000000000000000000000, 0x400000000000000000000000000000808a9a08c0000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 103
(b 141
(b 167
(k 0x1034d4f340423ebd9485ec3d373e63281bbc17a7558a229a912f70b39bd3a7ba2281911a18a8a4cbd2c63f252223d8a658a4a388b14e47149836a75e70d)
(k 0x752751f05ec3e82508fe2b9a61b4651c45b097509fc8f324bd46c45010d39291e44962a9a0640849d4c8940cb144602234671cc8124e72b3))
(b 120
(b 117
(k 0xda639f27a9e687184932c4405de328e67a86d639f446501778c239a2a589a6389151f4931c58e8f)
(b 132
(k 0xfb1122c753653547ce546440db247a4a873bc711197ca6a889354448b2c47196b741447d3f8e24391221c931c4d34440b638d9646889f51f15)
(k 0x59c7109e9f4f67b87ecd4bb34c712fc9d47e5ae33e44b5fa5f9ead910e89a2a3e9e6508871f46f8f8e2455e24b5111c51b365fa8d)))
(b 134
(b 117
(k 0x1112c89ec73ec549c90d4646d4d58ea49a67a9ee870fab125c4b9a6bd)
(k 0x5d96d455357e8ea4b90260a3e4b4b12f5eee3212f510d3f54a4b9768fb6425c8b23cb1038a4cb123d472d7e8849d49323d0d5d982c7))
(b 169
(b 117
(k 0x7aaf47d2048f2e48ca221ea9386a2e6998e6c89dc05111c65a1272d3dd110d336cec8f8a93525)
(b 105
(k 0x3d57a970fac70dab93642052e4558e5451a5d88cc35377a935250c7408103114994e8631c818d93350cb9469254dc53049bae1a88d0dea5b)
(k 0xb7110c729a36468aefd2e46c896a362269a026ea767b9721425b3653b8dbc423d8ebb)))
(b 117
k0
(b 71
(b 183
(k 0x86a763669a4a9714c71040a353ab92ec0971178a2a21c935053a21d82c706a30a2a258ae319821096397a272350d12e53284b914333a4d3ae309325c53184b93053af5)
(k 0x23688a86f111e5892ebb06543926408b114cb919cb20817aa5d7a194b923c972c51a9d))
(k 0xef8d91a7b9a69ca2a97030a865a77ae45452d8097e7b90d4844d672af9265ccb4f72f523878e2e32821fe2a8d9ba77a22c710d3793a7ba6a5f962f5)))))))
(b 95
(b 117
(b 134
(k 0x235529723c81374c70554396208d7ba5d7a25b11534c723cf7254ca096289b45519c3d9947d548bc454ca2c8fa25665434f53dcd3549140caa98a92a6992e1461a25e889950d31e5a71)
(b 120
(k 0x8aa4a63a1cb123c25b2f2c5114e9f471063818d26e8e2468c20466f1ec532351e93)
(b 141
(b 192
(k 0x58a8c1fccaa92349d184ef0591d9467a91a9325c13b4d328aa4ba1a3695206e594252d49a1c21d524992ebd)
(k 0x23454c3511194ef222bd0934bd441fc3728e725e91e0fa373d451549152d111549267a97a71))
(b 169
(k 0x24aa91a48f364871c4931253d4b11c63284b744567280a4a48cd94965669bdc2732325a8227a4d2f493144e22f64b11069a69b288a5650d2b0fe4a1274123ce32d)
(k 0x47994451f4c72c4166f63e9c68da4c3d46e4baf4365263898e5e9632d059588fa4698e235513dc453d47146d254983dc6e8d5e847e0292a4cb128cbd1c65b2f)))))
(b 112
(b 192
(k 0xbb10e378fe8f80a68116686bd28ce54e895c4c870f67c8ca89af5765b36c504db3d9762e92e7709d5e90e8691a1fd2e809b621c445a6bd4250d10e8d36cf6cf)
(b 71
(b 90
(k 0x754d5110ea12d7a7cbdc4bd0146c9612f78a864b8899e72cb4ff15f258f67c8af92d8b1fe262f5434e59f0d25a63a423da36678fa5e9f20ea2f28ebd4f47b31e5f15)
(b 81
(k 0x12d88876d33d50d10d4b64284b1cf33e4bd0554b90e8d)
(k 0x19e8d0fc4358e50d150ed0d3a84e32886b1cf3194babb072286ff3a8a2258ca9d08d909e6093169648731c5119434e36959ea328078cd1b4325832cb48d31cba13789b1cbd234cf3261a7b)))
(b 82
(k 0x454bd3e46f0fd3db24639027d1dc953cc7ca1a908969650d4f6223e9e6db)
(b 60
(k 0x64b1cea5933c26e7733d2134cf32ca368497a5288a9945136d0d649ec236266d9928499e973e4234cf269f2588fe81)
(k 0x31c8d194811358497a46a5a408bb274c78a854f31154b9023d847cbe5adb11a4bd413965a5e9ea12cf57cafa1b6970964ba266f12b7e9b60cafd44c753dcd32c50db39ed922f)))))
(b 102
(b 124
(k 0xf747d62f52d5110454aa5b4e9ee8896a8d19e47d112268da2a1d6225b11f2a8c3254e9fabf)
(b 97
(k 0x1342aa2a8717441114594243abccef2c447d6288b348f94a3f992308ea93)
(k 0x574f33bc930f91d5864359a499627990edb0f73a926d32267ca22848f3424f94eafc21a5b61a2a389ee9299a58a0421d6ac7)))
(b 132
(k 0x12da1a36318325172d4551b425fa11196d5496a1a3ea131308b21c5e38bf4f60c949a3647c450d6da8c2c88d5252d1350e45a36455133ea129d)
(b 152
(k 0x5b8f67892122cf92ddb6a33d46f2ec8d1266d99a969ea46a9410f2d434b13486da86537c96e9d)
(b 157
(k 0xce6f1c4b10c92c45e228e228c5d494869ba81916b11c511899ec25ac9528ba9292638aec1627b34a2204286a1d112f4b606932a1d0d17ebd2c64a9d)
(k 0x93295252d51123c86aa28d8fa84a229d22221af3061328da58c941a57b114e926228ea2e92a8d28c71)))))))
(b 119
(b 105
(b 183
(k 0x8d25cb931c2f52e8d98e5c8bc232777a9724bc946e90e8892e5e9725b)
(k 0x1b46543b1cbd1d4d92e40f6bd7a9b212ebd21d0d1d51a364b91ecdb204f5979a4588928890d47db25086a7890908784cdd1b4351f639727710d7a82da1c53204b1638f536d2e25d3346972f9))
(b 102
(b 169
(k 0x4bc950534a92b3c51a44d06db04f63906469026f)
(k 0x88bc4fd0c71a4b28d9ea5e97e7e94116d193f4f32f4b146c85090dea897a8d9ea8488a9eb1b0b12d964d30a940c247aaf4f61fb152a50d2c4ef1bc5faf51b13))
(b 108
(k 0x2a52d47c2a43f255e2418ce20db6f93d431d4688a3620d724a9ea10e5496d1b2e4f5087008e24a972772f4f713)
(b 112
(b 87
(k 0x58a3c10247cb5e286a6e4a9fa6dc848728c588349bd1a4392a869ca51a5e770f11bcb64a9467591e46ce53dcdd4e5014256313)
(k 0x46a264191e43b04a3097bc58e23c6d0d3134bcdb3f51a6f11b4b4ee1946d114b119ce549431d2f78962298de5b468e681))
(k 0x44c8d3646d86ea2c75424771ec1dde2379fa27a1cb163a8cb9)))))
(b 167
(b 105
(b 71
(k 0x90c34f73bd11464dd3cc4992e54c24b70979290e97a866c90d54be4435524190e368eabd)
(k 0x758da5891e979b241876899a43eadd0912e3ea3633952699e621a6d4bd09879dc2ce329b9b212c571dca92f4531864af9))
(k 0x8991e67aa4b30ec1e562478b19594a1e6a927a4c1644f4981856293296a67c886be424d629721aa595a0c10d52a4cf64398e388ce21286aa52e772562da267c8908eab13b96e95))
(b 87
(b 102
(k 0x434d310d54a127eb1c22a3d2f55281)
(b 112
(k 0x1fc272cf3f8da84889a046d2c4b63b94a34a36931f41fcd31f443b1a3605b58a043534c434b6c796a3cbd)
(k 0x4b4ca1d6319fd8e3b8e35291e87032ac6a62da26869026c896994bd1a5663ba54589926c923598b62232d21c71144b36390293)))
(b 71
(b 112
(k 0x7710d4cd1e49a4623d0283040cac8713e86ab9262ce4f21c934ae5e7f1a6368ee4187538d1b4bc5ea2667409269d)
(k 0x5d06f479b20ea438ef4320d8e33a8c8110e6c829a3d0920c791f21f896c050d4446a84a4d8e5ea74899a64091f4348a9265ea04f334d3a97))
(b 183
(k 0x54a9421cce9d254102834992a2a50f34d2e2b)
(k 0x13a20c9d54d5221865599b20f9368f23ea7423f173c6d6a99fc836387ca5f2b0ac126b36798e889926c9fc670f959a54b725e59841966377c96e6ca76464b)))))))),
(b 175
(b 109
(b 107
(k 0x949648710579a2cb12a48f)
(b 75
(k 0x7ca2a509ba74b1c52df219ce54144b516c9474eb63a1c891e5112e4bd2c47c8b61f8ea348f61ed566481b32d43be4c33ccce3c83cb94b95ea5c20c735587da1c693387c9c512a9)
(k 0x929ed394450730c89214308d65490e22cc3338f247a0a6486c9523f1ed12fd2747c91e42942438a93d9cc7c879c14fb41ce54a457df2d9444b2619fe83)))
(b 165
(k 0x23af33a474a430527c3ce0a8e9ba8a88ec4d2945521abb1c5492e2ad1530ca9469723d93f11112559223e491468f63e4e223a96b0e424fb6411a5ea45212acaf4163af5)
(b 173
(b 107
(k 0x2f421c83828e2346425ea5d3d324dd06941ac4e5)
(b 99
(k 0x12525ce50da589b22a9ca888e5184c32c46e8d058bed056897a748f36191286d5c79aa2435861b2d13751d4f4bd8c9caf5)
(b 91
(k 0x14e4794258bd450b6458b4433912a90f352cfb68a427a8e943511494f57c99297)
(k 0x224435f2828f6972f4e9374c310e619625481f9f2a921cb144889d5d2b50cc94cd5b0e9ab8f690d2d2e630f92ad0a4e8e52c48946826a3c89394f6af))))
(b 189
(b 167
(k 0x832bd212acc32f53d324f90f92ad0b2b11221a972c4bd394ae1175f04f226af6b23a449f)
(k 0x57cf912eab906918977c962d927ca18afa14c750cb9225d24f96225a63a8692a5c8909768ac5e7050c7449a228e9141d4327c834b819e0b5720d62fb152aba724f9154360e48842a0c9f245b2e5))
(b 93
(b 221
(k 0x972acf3058c44d3b5a7283848dac6319db2f90a5aae3a92a2283a5682bac4f5b2ab890be60ee506ec155e729124ba560dd30c646d224a94acbd3949720522f5)
(k 0x344973944ba8e7a87aa767ed14317234b94e83374cef93ac2c5f6758b17a9ca31a44c307dd452e758d96190622b07365ca6e9eaab))
(b 205
(b 77
(k 0x8b29c9d0f9a2a560e34521cc62fa5c438be389ba9f0d9509624f8c25382bf2d0dcc6f93d49697ac94b98683)
(k 0x8f2841ed1e4f8d20dd82b44f327af527d22b12acc30f55eb94558c6a5a264e8714f9ea06d7db45113d52220ae93950727ceb3d50697))
(k 0xab0c7829b2e91c4bd30d2137452d4e4aca74484bc14fb41d064693af9)))))))
(b 167
(b 169
(b 115
(k 0x90c64532c48f1ac8347c3cd22bf36417a8b38902418ea35a545160a6ea42142549c46521e320e6a95897a729b285)
(b 91
(k 0x1386e429233f22425e76ff254459622f4914b92abf068a84bf2f56244868c150d2f485364914b9532b)
(b 99
(k 0x6e8875f91a231e6a2ad632897bccbf3891a5c8ec08938a56769f93b5f94c1b6329fa5661d2cc0a1a8fa027f9b297a2333)
(k 0x22d4e47cfcbf0975f8e2339ba54a241c52e259ba6093a950a944a964e9cc35942224952fc671211c6a2854b962224e65581ae42558ce6ebfcbf0448fd2e508f2408b16ea54a72b))))
(b 154
(b 176
(k 0x142599f9125f93a95c9caf4d410a8d938579e48b0f648a3c9f0b2819f952b1)
(b 188
(k 0x9bcfc23d5e4f97a13e57a34c7459a48c93ec90af508bd4fc4666eaf45aac57a7e0bd91ccc91cfd2780827697234fcaf7f8bd4fe2691)
(k 0x1a448a028983caf48f31cbf8c99325284b113f3f53788a5e7f9e694a0e9295612f46a9657a6691116ab11e43b2632ef)))
(b 134
k0
(b 166
(b 176
(k 0x30a6a4ba4244c7c4ac834ba8e809de2568d34563570ef20d2e808269e46923c6158cfc4fd06515dea3a0228ab10618e9631f2a55f27)
(b 113
(k 0x9993d2b214ff47c12f0d9aa86245873f09794d1f4b897c355245a2408b9acbe667fa7e61952af)
(b 99
(k 0x11958a2690c9411b575663217e832be26ef13b4fe0227e3b14cc34ac4f27489ab817b67b28df2f1a23889abf4fe671d2429784f2752b2fd1f226ae2764695f2f9989acbcc344c714867f0d)
(k 0x20c57ccd274fd451c410f45808fd2be671d31c20d2e4e9522f53e57a570d05ec352e9295263c8417abf4190d0a8a7e834bbbc9d58c9a57a4f13))))
(b 190
(k 0x8e87a8f2a4812842e61a9ec653544411d94c9d1e5485355d3ac7d294752f05)
(k 0x4648089ed5cfd267014ad1f8ead29aa4507445130fd4ac71b48bf12f3797e4292aaf3f497ab91d2bd3d2a5010c23c92eb11c68b05))))))
(b 171
(b 169
(b 152
(k 0xe94b45184ce5b079d91a12ec397c354509761858a24f13955245c444a64e9d93b41d46469e315)
(b 182
(k 0xdd4855263972509164bc1461a66a2bbc5892e112518e36d394f1549732d0bfa19e315)
(k 0x63a0ee925e2726709579a1b2f638952acb9127a2a5c18d2e9da8e0eef3444854d6497e5c94d4eda2469ba1474b20d53246a3aa6bf2be0e17268d14a946454a769690f210b154b765f05)))
(b 154
(k 0x2ad8f190af3c5438a9d2979a283a32ff1554ccb19a864ac48f2865b1126683864c64ab4450763bbc83854c1d62228c24494611eb1205a305)
(b 160
(b 134
(k 0x43b1c8529c4191290946a920e8aad294a3a252c79082084ec74750697)
(b 113
(k 0xff4bc51a42838a941cfc4652e8aa424550625c7921d4757)
(b 99
(k 0x13b2a4d129d1d12f6c91a852e4364ffab82e5df5720d21979caaf)
(k 0x63bbcd12bc4550731d1e50850c84a35c890a3d1520c871d54754845164751848751c1665f294b828da28f284a09726898e49e5e9726c14d9))))
(b 134
k0
(b 166
(k 0x2e483a2626b0d4b65f33147559a3150d199a6a23a90d5d4d2462aff10d9fa9a9c826c665e4fa0eef)
(k 0x55c25f3b225f69128d13044d0e27154841a54512b29204711342af3793a860eb3b1a51d4bc55f705))))))
(b 142
(b 173
(k 0x9728c28507194cd213744892e75946277158294257ba4b114d58e2a74a0a8e82462b7b04e9f91283ab895a0caf4ee66f3063bda9646a56f9)
(b 170
(k 0x45676672e505043c662a2be4e9a8ab2253b99cbc33aa28aa869ac7c4490e4193e588891ec67089414678aa0cb127d2ebf10521d2e4e91e13b7999d05419564ed12a3)
(k 0x4bd2e833748f47c9583aa7e76b5a8d2725eafa7654a8e809621c4832be3ef32564e88e8f84398d464f824666f34049f5fbacf9)))
(b 154
(k 0x2555e95bbc15ef14fd2b4947177c44eb0ef8891e508ef5890e5ea7c1be0a88aa428cf1758a32c47b27c912049d2bc894bc91bc5de15f1d4653d4d43c5571552d214e4e93e5fec7)
(b 166
(b 132
(b 94
(k 0x2da0cebaf9fe4fa5cf123a69a24a305fa0d2e7894705)
(b 82
(k 0x1f675284911e4b90a657912309228b23418cf64a91a448a8b4c614185fcfd512252297)
(k 0x3bc28d3b458d63c91a4e8e65793e5084560a9728c892ac61419641f6a38a8d241a0aa91123c9420f644946531fe9797e9107d964ce2fd3b2a8f244a0d2e4d)))
(b 122
(k 0x116bd2a4751ac4792e4893450a1a968af7793e7113314d2e4793ea3)
(k 0x41a0a9728c20d1e4f9463890e50890946534cc4d12f57e567f92f44877a4a555fa0d2f07025c9b2d97896a5dd6518ce58912083a69d5073a5257fa1a4353b41c897d81d4de268e286cbe0aa9)))
(b 160
(k 0x1192247fa0a97ae4af041b94f1919d623c9721caf12e9790ea588fb948928d194beae93a0e0ac704b9369620a95a8ca9298e64f95e12f0548d2f3acff4fd19404a93e50707)
(k 0x25a8a98d2b4bc1d21071458e648946b9096c95153bd0e7f9f688b1c12192d04b128dca7da1a13b64cb6222a30d50dfea9))))))))⟩,
⟨(b 122
(b 109
(b 100
(k 0x852651f3b4405614e8ea81a26429b68892f0674e8df438f9ccfd)
(b 108
(k 0x1fa7411f3b9ce362987e8519c165e63f4a71cda23286b46dd28f1fc1a3152f47787859134775393a21ad1809a63281f9e44d20a94aa259175d283)
(k 0x7491423e36378f26529c713ccbd0e634889434831dc4553812d123b8b641c6c3f429f410642a24fa4793a75)))
(b 186
(k 0x1d5a2a523c5ea224591e1dabd19477134eb2948f9696aa707522da29d041c55a27997a38820d4eb53ace73f511298991c4ed1dc9d3ccc2a1)
(b 193
(k 0x2ba649303a6268aa0cfd45c7736cdea1224c11261069322d21284c2689129d0ce448ee2b9ae3f841ba4eb27521344c21da41c34fa112ed22cb53f4af09e4490222a8130a0d7aa7)
(k 0x126a52349902a89e5a234af22c775e91ea714e4e92624c9d3a8752bc1027ac449699cff1dcf75e88a47a9d1f0ea9d26493a1a24a1))))
(b 142
(b 123
(b 105
(k 0x101294612dc8720a74847c15ea349e67511b82a2697a22a0a7292bbc106611ddea92ac425e8f2590e3a9623cc6520cb1a1826bcc731a4a329e1a3f13321cca428d28690d204ea3e8266f5869d5628d)
(b 110
(k 0x51ba52f0acdd2370f1fc8329c10d9dba6be3988353a22818fc0ea838792a3e8ca3f94e5188b994ef434b14794c3ba066e8dd8ca22f5)
(k 0x3a9a44283295c4d234892147f47a9d1f1dcb721c3be1e3996e3e8f30943f3643540479054236e9b3bbc0ee02415d2399d51e5ea8d03)))
(b 171
(b 109
(k 0x1fa84991cc8912c573cc7f1a4225b6378ae16311454a12f4f73bcf31fa2c5ee5e8b81ce7f2f45d1b15d374eca66da143648f0c44d7788f1e5425ba12a7)
(k 0x3aa4e8ca948b102528ca3e96e4587ba2c8d1f57aa70e994a4e8b921619de6ca841d68a869de468c245a0a284856e96d5150d87a42b1))
(b 91
(b 116
(k 0x43d072222b9eae72fc8d03f4492a5297b4351129542478c2db0c24c8923492a508db39d4a47a143a8626b8f211705365ea5084eceb5f41c691f83a984d722d1a9d)
(b 109
(k 0x14b304852948711b3051347d1e5290eef174224d2bd2dc8f9ce2b8e6878de6097e11743224536d9d40e2a7218626b853a2cf333a324e80fceedb07e9d03f2c89e2ba9cf2a1)
(k 0xca8f2949d23419d4e3a9024ed04f30449d54a1d4894e9828694f432f4a117a5b93a438535341854e3acf4f50eb0d5286e94c491c54319)))
(b 187
(b 109
(k 0x80b9c9d06b4e90a29ba4c12240ccce2dafc446668f93a79a0adb0db359d613a8f21c858fa864a9cc284f2308fa14b868663f28453478e6a7)
(k 0x1350a40916438ee4aa1ea523c3187114cb142a1ea108f8e33342a641d60a1247d2dc812864218644a3c869de6dac4872849a9d116479ce5a9de5083ba2cbf2d57aa7))
(b 83
(k 0x143274a50dd5293a86c64a114e4ea864a93246b0c268d66e9b65eac44ea5e42a8c19d623788fa8cb540db64c8d21baafa66a56084d50c8d1a43de86469eb330fd3a09a8922ca11bc7d30c50a8d4f4b)
(k 0x33a764e3b8fe4288a5084eccc996192a0cea7275121b69d37477294a1588892c45f9cea19829943d1336c42a840ea896d90aa3099938ee4282851667518a3286bd44a9ca73b))))))
(b 152
(b 100
(b 77
(b 109
(k 0x6f304db047c52c1348de25f254e942730f23987909a349cd09a5896a228ad2d097684ea5a34d2e36a70964b46953a3e198aefd)
(k 0xa5cb4c2a747c18269185091bd4e738862bcea3f90f433f4a10cf4c95e0613acecaf2646d16d3a609fb2711b6d8e653b0c678852248b27437a026d98d82739fab1))
(b 97
(k 0xc64eb04831d4af29c2765a5888a3480f32d26a74ea818febb284fd)
(b 105
k0
(b 67
(b 168
(k 0x60a8d073f415e72bb30c23d460f3435dac22aa12a7)
(k 0x1845710c891fc29d762bac27aa3ca19a6146bb74a1e7a986909b6750265d90a4a8a715c7f419093a4bb43cdb3acb417739b6a4e619ce698ea49c956da028384492c7f1a67520cbb4068711))
(k 0x96698d9322da8caf2ec519ee2ed1e30a9c2ee06f5)))))
(b 130
(b 116
(k 0x3ea646b224771cc9518c8d12a51a143d4ea6d91a9d)
(k 0x51a249d13257832c853a7ea1c7d06a5393a1467943cea9088a14eef4c52553521274ca0de42bbcbb4349d4840ca8557a3e739fa5d93a7596a3c454ea14f11264338ca84a8c559693a8b))
(b 94
(k 0x2649d06390a843b4af33932469fa529bc242752353a869f4484ed4e95e38a24458ca508ea44844cdc41cb50f52d093b4fd2e86da84c11cc6f1da9d1095bbf4cea3)
(b 160
(k 0x4b512533a976a525467234a72740f2a32688a2eca31e5de908bb484d31f4ea0a34e9773b174538ba3aa432d47cca8f07f308a6029964f235ced0347d46a1)
(b 88
(k 0x8a891bc9d1d429e7a86c845d075a1a128691a2ea941faa347dde14f4349cef1c43f4db1c62aa396a028b0a53a9828f9469293a2025d0e4694f42353a2e8de5d8d229c3642b1)
(k 0xc23ca8c8929c9d5443a8ba46a94bb04a974ea4690a4eac414ed3869de5d8de34cea5b83acb41b75f14ca75195e34c551636c878835397ea341d1f4854271))))))
(b 109
k0
(b 97
(b 182
(b 116
(b 100
(k 0x33c35024590ac913443cde408c6c1)
(k 0x57c4d0f18ced3f476a42848b226a1e6184abf5132edba53186899b65d94344cbb6e9825eccc2bd865a9925e9822688318ced214fd43c36d3a379fa50cb5bb07))
(b 130
(k 0x1c4ca3ca9c1baa7328ba8680a8f2af194713aa3c4b55e7e93a8b1331394e6e9fa87a0e3fa841e54e93)
(b 123
(k 0x7132a9c7927475455091f41a65a328e23b8af1dcf293)
(b 186
(k 0x29c2bd0a7e94e05576a948f37ab6dd2247d)
(b 193
(k 0x32926418b23c94a47a9c9d009b4153a057a4793a52886a4aed284632949d25eaf499bc418c63043b502bd20c4315c7f5385ea9c9d36d5e7d)
(k 0x19682ed5e8692f44b10c3949a9c9d1d42a8ea182691bc8122c75498435023c842a75e9f4a1))))))
(b 167
(b 154
(k 0x58a4a9d286831bca714c53a8660962ed14e1b72f51e3287ae69283fcde9d29e861ff1989abc3c95e479e68ca0a0cb253fd052153a0bb1944d62bb)
(k 0x934e4a12c4176c1499872519e2b6a127292a74e613b215cc7124d5e609062c44850e49a4a9d1c45d33d77030e6898852c51350d0f25576eb))
(b 176
(k 0x83939632d30ca13f47e98696912103433f56292a32dd)
(b 194
(k 0x16540d514850930c2f51249bdc5855e499924a92736dfa16487485514e50d76a132d1fa16d61abc51d8693bf51977897d0c21562fd7b845b0e4add)
(b 164
(k 0x1394653130c4668e4a88ca1c37502b129ccf7125e4093a89246588e64484968f135149343c8b57896e34b53dd0f8d92d4bd1549ddb5f0a7449ba8c871619fb4d)
(k 0xed96a2a7db4d25534f724aa6879c9cc30afb0a375f494116c379d365a8cc8c89))))))
(k 0x1433bc1d5164c90a5d88543475478bb1bc573bd26af0dd444eb4987d224dd4657a82822e32dd30dde30c992148920e1aa702eadb57b76323ce1a0c2dd29a98a42c382906a1)))))),
(b 115
(b 165
(b 152
(k 0x90d2c872a44482f96c89489ee5986e3f8484968b11eb31ece61c52124d2d46cacaa83fa849366a330116e489c25599249c742449388a0294a328e81d6228eb35565b9114f48f1d51d24e42db)
(b 142
(k 0x3bd05484b14b4448f6978335225b096c851e55a5e894089ea3d2f3bce623cb14bd2d46cac0819ecbd9a90a527b9df01046e2b4188a327996219ab14b52182a76db)
(b 182
(k 0x488a515668a182902245c26982da4c8f2247b1fe5aa94741e5228e8fe39847b0c8924ec6194939097ab30635f32d499c28e8528498625e8eaf51534d4b414e190895b851524c79465ba8d)
(k 0x244c9039a849dbacbc9336c8f14196a2a94866c15094849d3cc5067a8ac04d312611239a4c7f486021ec9d2447f69cb65e6daa4485e68d952709deb5a2a4b53325aaaa3b215a51597aaeb9))))
(b 158
(b 117
(b 100
(k 0x4be029c8dc7f4651f36cd9040d0dee669b680881404db96a32234f71c48136e966c96cb7)
(k 0x43b0ca92f45e90e6d94a50a0c5f0a97c97a50a0a7117a3e8c2968e2229c240864af50f21081509c25e922cd))
(b 152
(k 0x36d9b013dd2d464e143487)
(k 0xfea7038a9d018a9ee22a9d8fa2286b8c9136c17a869f54e6d8205f29d49ae4468f6049c06872d096cbe86f712f34c353a4b52250a0a7082dc348924c91284e1414c953858c6db6a9)))
(b 116
(k 0x276872f374e12040d32f799c29120adb21e82a3a9999a0eb056d811a838fa1e91779bad1046cadf2d904b0679da3a7f92f474ff2dd0d3a1272f3dd1d234ff60956e3)
(b 130
(k 0x47eae79a1e46a9ea18328fdb27ca2291097c05c677a226ca74435b2db0814e92225eef3850e3f8828feef3cce350871a850d194810831fa3e80bbc2463ae136d1eb3)
(b 95
(b 117
(k 0xf338c733e54f0b7a09b270a3aff0f3b1cbcdb11d79c640e5e6809de4085964af353a5e6dc9c364939097a70892b74cd385054b5ee2431d71854cbc93475e743)
(k 0x2a4811ec11a697190288a3293b047334c0e2a979a223ddb2778979a4f93fdc6a70549b34388a0a79a3adb))
(b 88
(k 0x8dacdb6f9053cbd1b799b636db20db23457cb8ce538fe97be4b1a369ca5ef359c9ce3059b8511454b934cbd7c8a90bd549a70d24cff415e622b014850f25f0d385c743)
(k 0xb9494d136423e48b45de8499a11f054bcb924d1b79c9ce3)))))))
(b 111
(b 99
(b 117
(b 95
(k 0x479f479104691b509344810e636aa49704b28a5a688c66d8e636c4b1448e71)
(k 0x38a4c812e473126e511e49a8c334da3f8c61b92619a479b4812dca92d9067d09e1546d24e4a38a762047d01f9c4cda386e6d14725a4cb697))
(b 97
(k 0x10650926c72e42a5d64998e709de7d2d41262a3eb9402927955a21e655284c73850f268631b4e21b45b3cd2697)
(b 57
(b 227
(k 0x3bcfa54912f31dec7444e53644bde697)
(k 0x4bb444ba9e3ececa30d175cad4b2243958217b389069728ce506e7d1ce9e89cbc045496933891ef96c8713e47d5c86c902f924c4f1dc0e37b7ca25526e83ca5c8f224dd3dda343))
(k 0xe2d93442767f13ca30e5a79cdf27faa4f3051b669e6899a7982da24e513c57548c208e630744f1dd4714f688dc4b44d2f2f))))
(b 91
(b 158
(k 0x152599b6499a4ab0e29da226ca5ef93244447e86ab63d92e59854c4cb352e5e649b6bd)
(b 102
(b 153
(k 0x2ccf9444d9)
(b 117
(k 0x466319d7b15c3f07c894bce32a697a0a1de70dad2b6799237)
(k 0x17a154d1779ee813cce30d177a326c9e671a843fa5e648c22f5413844bd7aa89b268935193ccc9b287cb8da60fc0de82979b24d324ab0d)))
(b 109
(k 0x1f2a131c7b11e258a23e8d2a929e898d297942e33641e542478d2296f944992b3)
(k 0x16681464931ecc7344710ef435195c98e24c8f4bd667d2a4d938c1c4810fda27fa3293a2209aff4bd272f47f549b638477a66918f99799351139b5a22928c3275998e89))))
(b 83
(b 158
(k 0x7d2cce3284a304b57ab9459c4c70bd44aa46c9c6548f6409b693)
(b 109
(k 0x696ca4c5927463124511e4bd1f68650ad6172e431d2644a5e5c9325099c36d527b1524988f348b650b8c0e31a9651e5b942b3)
(k 0x1fbacb31d659849b64b33acc7384a9274479264e9c28ab8e86779f4718f612cc9549b66381eea21f80a4d18566344d94bc8106d3dc9a5eaccdb38ce289)))
(b 75
(b 203
(b 102
(k 0x2228119aa79f2a13dd250eb5e9e62a9f269c34435a26cb6c51c79339023f8d664acc485e6669c2242e53cce15e9920feb34549331d11435f343)
(k 0x49cb9116d14bcd9172598fe408f663b942d972286f92f51322cdb2049d338fe7d019db2791dc7b499163f972a3))
(b 195
(b 102
(k 0xffa18ce7caae46e5d6b4bc1fcb23385b1b4c92ac4d22a5513a5e5a8970d07d719a27799a49a04689f249a2a8499a79a8453df2799d616e4eb3)
(k 0x50d2524cd9344e30eb5c92663a5e459b271902919f471916a303f68842889b2498936390d12c81468365fe9349c6d324812f566474d14bd1131c7faccc9364e289))
(b 95
(k 0x24d3101c5c63f236866092c29ebd71a04126670ddfe5e846b3)
(k 0x1c68c9f419d2671972a305c9f57a668d95f4c75452611aa12266da4c99204e2e50e389aaa2582f4b68e8fc9d2d686929de678e53fd66495b697))))
(b 97
(k 0x1270ff308e43722c572ac9712e3686e55a8416d2eb1956c599e3f8ae4b)
(k 0x8f259c450896970a3a1b8c12ef971946459427f24ca18c2519266c9c650850dfeb392ca11fd2e670284aa972c9263e9461c9ec6c8f67fa226387cc344b59dc689))))))
(b 99
(b 82
(k 0x14246a3a6cbc42a502e5344c70f354a24c3102318222391a3e5b66982bc7525235e697)
(b 97
(k 0xb13449730cdd1524392e30916162d13ccc32e4db510815892e6ec94439ca588c25c9860f3269b45d20c550d52e5b)
(b 112
(k 0xb63740470a046536c3499a3bb95250da90902418be970479ec9e2b8763284bd1b494d30134cee3e51b17d02b12360c9e60daf33e64a89)
(k 0x738db347b424424f96e9cac73ccb912120e366386a2fa129706d44986479323a97250826bbcdb3cc6d21c5514177a052e04eef404dd3e4691ecf336d62d1))))
(b 75
(k 0x36d1695a366797a3c912a3204b910299344b11b66c9a258912459729d1436ea1221db28da222ad72419a2a10709e27b055e3ad177b3d026393a698d921cc33cc495e68aa1ad112579af5b697)
(b 91
(k 0xb10e140a5ca339425d1a40932c105ca85464ac5734ce14b9b2cf152509b21f36b55d2e0fcab468c32c4a3394f6db)
(k 0x44a5e8605778a5d1a3398212e54b6c24af36d91aab1dcf61729d34c8d304970ff6791a7b31e364307121d424791a5494611aab28487112a323ccf3d9320f68f22c8d1ca51ae53a73))))))⟩⟩,
⟨⟨(b 129
(b 107
(b 163
(b 105
(k 0x25ca92c40f62f2ca323092e93092ac493259de19c738f87b495214e5514461a7d)
(b 65
(k 0x868e28f22ca91ca870379ed528f92e7ba4c8691e1d521466763850d8881b59c6f16e3e7d)
(k 0x5451e592a51b058c468a8c9de8d3a4232bb46a224851119c33c7ce9466ce3b0ea468ae4788f2351925c8114c8b2c486a4c929c22061a7d338e72b)))
(b 136
(b 84
(k 0x23e331ac0dcd62b8cf1311e4b11f2c92e40a863b12640a3ea188fa04a2a4d1937c5c2ed1a88a768fcac37a2eb3a1a2770d8c8124fa8f2a4975da564f00aa5dd24860a1f4e93ce1a7da3284a2289)
(b 98
(k 0x174c2948d47d2253d1291c636468d6484fa7990e40912e104f1ed76389023e91293)
(k 0x448d68108913d266f22c20576379164b889977538d99c1f54a4bc441bd26458e21c8729749743bdc0ec873d827a4c4ae128dac4e538502a9)))
(b 160
(b 100
(k 0x102a91d531097a897639c7c993dc2a5770d079984758f9e2549ee6f0613aa72348de0dea55492f19)
(k 0x5d9d50e22c7c1650d02c85c3b2d9d4e5438d23088a4ba3b2117b9d932469ee1c29d264e54350e1bc8d1a47b17672a1d530f))
(b 166
(k 0x2a271524ef04b46a928da4c4350e435268da1e9d25c535760718baec8786a6a4eaa421e7d22471709760de8f2246127444d3a8786a3a4b9de1768d3bd195ec434ea92d449946d271f)
(b 142
(k 0x869d51d20a86aaa8cccc0faa982a324ba7a8ec848b3bc3bd2e78a325490e3e8bb45c4f27519869170f)
(k 0x3842793a88911869ca80a267d10d438fa58c2421a871d4815da6a72a120ea8d1ac3b1ed62a90bb90ac68ea26878a2ac61a7d85493a788261293))))))
(b 123
(b 112
(k 0xb61a37a3c69294511745b2049e7b25c871531d92e479e68523414e8dc351e206a546d0a5e853c0c7712ccd28e71962aba5e1a606798ed1a67)
(b 110
(k 0x1948724dc64bc248c8ce47497819da7ba1ee923c2362699c5bab8449368a4c82fa248f1bc8599a1ed1)
(k 0x2ca244951f449022db347b103235122992e931f40ce88a250212c7b3dd2639932434931de38a1af31940ca7125b34810ca989ded147a9c87)))
(b 116
k0
(b 111
(k 0x458ca3c8d0be892648b24ce525c811114b825d02498fa9d3348b9d9ee4c94c2048f264bd1dcb611ea19027d3948b24cce4bbb43e51943d1b344ed2053a7291614c23e422f6127c9d34b24d1273)
(k 0x12eed1f54a4081f4ad12a3a2e1b91e8d875175113451f0e9469e66897a49a74e699)))))
(b 124
(b 123
(b 112
(k 0x11f2c4a70384d30d10cda58a34909c653a1281a5e589e6ab829cda592c5f2408751b4435c2929e65924a712066689)
(b 102
(k 0x2c83b9647ca0d1110d6640a247b264a70b315eb6a38cd3cd1d2663e2194e67)
(k 0x338871d43c9ee99906698ea81559668d05d19cf2598ae4690a3d86d2250e40a641a5398187340cf61f28916c83598ea21b333ed1f1123cbdc75324e293)))
(b 111
(b 102
(k 0x40c790818d8866d99c6122415e5e5c97e3c912ed1f23c840d673d14cdb3e52f3391283)
(b 95
(k 0x2a50306c38e22818b92a471205062e4a906c0dd072f324bf1c5db33039c0e86429fe3393a548444da7dd0dda152ed14c8310cc322e76f9)
(k 0x184a9284711e481876a750306d95a0cce24c8b398835f9f41cd268891a959da0e6a122d2f4cced8197e08b39a053a06e50c74bf22c28622929b506c3)))
(b 103
(b 102
(k 0x753cafc9d20c598ba35a2420d1f22efa0f8a667)
(b 116
(k 0x19c7d1446147cf724c0e62f10cf23eaae309ec298e6498f69d236768e68f9fa68a2c12cf633a3e0f695c351f68861214ba75)
(k 0x73408ce7d284531e49322c1ed565fbc43a9062d87099c6d438f223aab1cd023e92645b0c12c614e8ba3a91689)))
(k 0x1f28facc5d1d48128e338fa328ea3682dbe50238aa48b06d9b87fa6f6524b0d4bcbf99a3289ab6167254ec972e5f27d879a5d252a4b922e3e9d))))
(b 134
(b 160
(b 123
(k 0x99b4a3a909125592641cec8da1290a1a8ebdc20d2e4693244a1a539270312e98a1a82a3a38642879f28f08d439664783aa1c7d4853e4983ac14934752f1f)
(b 107
(k 0x2a48f03a85455448c272a1c82a4270a3e779f42aa5220a121a8ba7b8fa22a420fb214a5c277a3a971218f8ae84a3a8685e93)
(k 0x909f46124c0c2e14acef268fa2292697036b848324d2e9895286a9c839da8ba8e2771327654c3517415f2ab8d68fa24f1)))
(b 178
(k 0x5890c9f21c9d2a4933c4475324993e4b9ee43aec32a1a58912ed1433a96229c9d49952127032a61af9)
(b 112
(k 0x3e61a8901f53b25588ea9f46505)
(b 190
(k 0x1454fb8465099405621ad1f2ecada8e8fa7d33709ca7d1ca6ca4d1d2b68f92e29b070acc1d118f88699a767d4f849c7e1a7bbb4a714d030ac4fa408e24b91ee14450d4c8d92ec7125d26f9)
(k 0x2c4ed8fc050f435030e52ecb192a3286be51d)))))
(b 164
(b 160
(b 79
(k 0x1427329c8325c1cb1f3fd194189bc64f123e1e9f)
(b 111
k0
(b 84
(k 0x56e069d8833f63225e3e21b0347e56991054654a4b9e6bb13b789e68ea72a891f24d4713d4b8fa49a6f0f5a6329f)
(k 0x3d9ce064e89dc652b4184ba0ced4ae3e990a547a3e4992e55aec51e1e4988cd253b41887b0cf34c5393944ee1e76c663e9f))))
(b 166
(b 123
(k 0x4fa3d3925cd14340753bc7d3e559264b90681a1cf9)
(k 0x4ccb308f25ea20758fa771d4348f495865f89d2c6baa731f24d3b2ae99a567ca768f8ca642670361a32a711d4963ea893a438c29d8ea49a1e04ba1c6a6b1d446a4d3b0973a84b9d51e5c9f6329f))
(b 142
(k 0xabaec832244ccbb4c962f91ac9f09794a0a8884de22f147cd68e8526d28ea9423e773a9029f5dc3ca7)
(k 0xaa8eb51464b13e4a294e4192e49a6612e55a1d764cc185fa39a649d02ca5e523de728ca4a47cfa49a7ca787847d3f45465391d43dc9d2cc9928519439635129d7576892a3e8189395a229929df2c3))))
(b 111
k0
(b 169
(b 123
(k 0x23c9354a1410334a4ce125d661746f16d52891cc28e774289e4b91a8f91e14a5d2349310d4acff99aa4fb1c4f3448e675)
(b 103
(b 84
(k 0x66b6a1a898d41133b47c834cc667693b899848b0ed8c92c185067691625a220a72119c82a2cf39dd0ca1a8a429f61771fd0d0d30e7619d7d3ce3f2b)
(k 0x308ce478e65fa573b0ce4197ea1912768891f49730e571f06110d123e986224e703))
(k 0x86a74a5174931c4973ec8092e4ea2246972389f675)))
(b 100
(k 0x11f59a64a910d2d8421f8f6478e61aaec9ca7ea8a4224abb79986394bb30c818d8d3186129f)
(k 0x9d1b2a69a2990ed7b82a59a8136e7a81a3e619d4f3044bccc34c81f513513353e549ca47cab13ea92cc9929503095770d)))))))),
(b 115
(b 175
(b 173
(b 95
(k 0x4951d43626829229e99ac109bbc62a79a3290a0a71b74d911a549622ea1a498a74349359972f9)
(b 107
(k 0x1842da3e46956bd51cb111a72a429d8dd16e0ac1)
(k 0x2c58edd162718f6bd1ac873640c2173c51a9103da45a2439f29ca4a88a366c9ca3e5c66082f5ca47a44c15988730c6124d1f2f4b10f18a9c682b751a5b)))
(k 0x6b40543224f10f190a86c157cdd2423b8fa58d1cb7286439c65e9ba244bd24cdd58911365e2618498d75300e29396b8ea654af5caab))
(b 183
(b 173
(b 154
(k 0x2c408d30b1d62378a69ca8683aac8f344370538c9629aa228396ce30e39a8a652de258a7cc3068c55353aa7a8e9de11d79a82ab4649f639154d46b719f289)
(b 169
(k 0x14363c7c8938c50d2a44915225c65fcec9099b11)
(k 0x4fba4e33cd1d0f39d9068f986ef046aa51f5597e1066b0b71f22d3e4aaf4113155491f2ad3b2250d6898e88a4488847a22e344a3e6395250c890968d3943796d110dd3ec1)))
(b 125
(k 0x3cd228341ce323c9da0a47b4511)
(b 107
(k 0x49b9425e83748fa38926a3bbcd125e77a3e719e2748a920dcabd334729f6789d279887ba4f33c60a77b044485895d0f3c55625f1957d434d489829c6dd)
(b 113
(k 0x25ee90e93ed529138c549a2699ca71af511054b96a671be41e6c73aa22ef1d20459648158b1dde7c9e2689c6dd)
(k 0x2a60a913bc345f6c120cdd38c639225e986669c6152e92e4bd0e55c9f683be4e39d9ba95)))))
(b 95
(k 0x41c749308f3ccd6ef485331fe99a425f8d651d57829c6dd0d14bd5746cea1d5525999a888ff6ea444edc677a8e1bab3444a910d444ea25906d93965ef9)
(k 0x1471fe779acbd4bca74cc1e48323cf66e94e4aa44f905c9529197a868397a438375df2f54cfb3651a1d4872f483088bbd624f97edd38cf60f69121c5eb8d4337443a7c83254d6ab))))
(b 171
(b 107
(b 134
(b 154
(k 0x1151de2ca2653a46a1cfd0343c0eb355d6228a9ac485fee9028ec73b1ac8943c7188cb4bd)
(b 160
(k 0x28ed90e55492e47926818bd430833ea421651e40926451217882bd6d0681a864354341d1d44c3965b0351cec7f9034b493729df0f)
(k 0xb3114996272a6a24c3ed114a60644a8c6b1537d9133544d2309380a46e5969e2e3)))
(b 99
(b 154
(k 0x232b38bc0d691d3632789127106b465fe969de445e258cec8cc3d03)
(k 0x2365eca4f343c78843e5ea93ad237499a88a3679c049da1e79a36ef1467983aa8cf148da28d99a87a23151ca879154a4eb519e303))
(b 109
(b 120
(k 0x6ea2c7d4b4934a47fa523ea026e9acef07d34926388ea89)
(b 113
(k 0x5931a2c8720c1b052e069a965167490e7b2a458ca674a246b)
(k 0x55da3151f4834451b2a4cd40c41cf6dd135449ca758748d7432255346cdd82a0638d2946d0f51cf30897fa0b1540cbd3ac82b762669)))
(k 0x394f1225053ec9d9567996e87bbc2a5fe7584a5c6e5559f6a39debd0f19091226b153bd2d5b838bfc571e26b40d0f5583aa241ae8e34c644fc5eb140e0add))))
(b 125
(k 0x25cf90f96c9de913ace30d1479b2648fa778f65089da0c7911b1fa962299cc93ad2ea31a275af4dd)
(b 95
(k 0x22aa910154cbcef09348df28aa06c92ace3374ff0a98996ea3)
(k 0xc91ac4167e87a3689992a3033a8c9714659a5f011466c972ef74a66146c919d33819054e5112a5076ebacf921e7f8bd5ca5e206916c849b95c63e49140d2eab))))
(b 107
(b 109
(b 161
(k 0x245514f444d2e236634952245af4b72ac49822d7b4b1ae3a7492582b74d906b55a7289a8e88a427294327f252dd1341e7701)
(b 173
(k 0x10d2dd054942591235c4c771d25ea4424dc6798fa8698e27a82c6dd26305ea0b1f79a2a192c74f4b91d4b70a963c15d3430694749352e2ad9)
(b 209
(k 0x25b1147425b4382bcccd3744662a8e8751647d23c97948a19651d4b50d82ba4bd11571a7a07b2c956a5b8c77244b796a0a639b2fb)
(b 203
(b 113
(k 0x38a2d7a43952fb364f13746b3cc1d52e4a50e2ea0ae9)
(b 77
(k 0x34c552944d1d2dd0134d11096a4c8b21cc764952fb08b5e9625490e12d2f516c91445b4f5265bb94f3)
(k 0x8ab8d054449107b498ee45b944f5d2698b7245ca7d8395c72d3650f46543648f14443659290a26e5416ee7987c6305b89922548e53a47e09307cf66c912e318cdd0593dba5935f)))
(k 0x16cb27531a4cbd21c891d2910c921ca92c9ec6b)))))
(b 134
(b 158
(k 0x57e5a2ea1c7d2dc869c6a94848b2c47112d71a3641a8a8f95283a7a74a1abd22a38d1f9685258a32489fe93)
(k 0x273113fc05958c95155e8093a7d1dc697445254665afb3650550c47e46a19fe829155050d47450e529dcb5054bba4dd129485156c9fe038a2d57113a63a5ea0af1))
(b 129
(k 0x12d78cec3386e449ca46bfc889024b9ca43c8445521495fe91a2223aff485d6455ca7d9a47fa76449629491d7890f72a229123e75879d1c20dd2ffa1a4a7da1e27743445e2589cb05)
(b 99
(k 0x969d2449e7513ac7d9d64b9667f8759f6bd3e8e944c642a4d2799bab11014f56643db2549fe8f8eb3fe3663a22e51ca80a2a6889da4d21455b282aae889baf1)
(b 124
(k 0x5cbc43fde6972c4498fa4392e8fb9479a263e96278a522431b10c5747dca693ec16243759f63ea3e949e227b3b3fd1f729dc15dd650a3e4194e3d8d611a43906a122dcaab)
(k 0x3acab474fb1b2891429db9450cff444d62ba4694a0aa3a3e1b91d4151208155bad62dd))))))
(b 161
(k 0x6b13b909a22197255af497033a5cb3ada8e99b248c92e21a0a72b0425cb60976498c832848b3391e0bd3baa4e6a302e636375e9b2809a23b8c13244b9ca3689ebd599ba91)
(b 173
(b 99
(k 0x236f9444dd2f4a927a498932a5125eaccb9)
(k 0x86d2d254753d22cce44a8cc93743e676a59b2b596b25cbd324a9365464ed5b374431851255a0c44a3a648b6359254551d5e915325533e44997b3b049b8cce4ba0a5b0a97ca25471b))
(k 0x7ca44c93755f38c24d2e7489c972adb957a41849a15226eaaca3))))))⟩,
⟨(b 183
(b 64
(b 180
(k 0x252fd40d1d3ed413dc51529b4a62236d70879eed7033de8288bbc23eb18d93b47e1ef50fb6d9de8b9eaf3)
(b 196
(b 102
(k 0x2a31d57dce5fa5ef347d293f4838ba3794e7ea5e5da3ea897eef)
(b 108
(k 0x1d2799fa6f10e53d1e389fa378f63fa8c1d5de202e73f51e6d9e6b1)
(k 0xdb169e53ab12e4a703abdd3a749ce7ea94710de52a063095e839e67e952176ef3acf73f54687077bf5013ccf75d8ea1debb589125fa6a8f)))
(b 188
(b 102
(k 0x28aa8c3d628d8a5a7f755153346e82ef4e5213a481c64fb2769ca8a5d9eaf3)
(k 0x3dd76790c32ecf23d6322ede69d205411ba6da3e90946b12e446912778da588759de9d2ec874194617651d05eea50dd5886bb0c71164a33cc294ea6bac535418376971943902a1))
(b 164
(k 0x285622930f4ccde5fca443cde88d04f311f54682142f3a4a5298af31505da8c972e8b123ca53f4f33d4bf292973a8f550455e029592e87ac48150d1493858c3d371bc975054243cf58fa633d)
(k 0x504f36159b514e94d48ca06b8a2a4ddf69aa22a0959444fb4d437d04a37bcf4b1)))))
(b 85
(b 181
(b 102
(k 0x21af53acf34b4a10f574b9cb10837a93e739e6bd129968f2a089628b1d4b5421bd2d8fa4a409515061aef)
(k 0x7547aecb106f438da869de7ba943fa9c1d5ee4597a0675ea2cef4347b41a8c1eadd2f576539ce6d8e72f4de8f94658a7c2bdba4397a518e66b8fe13e588de571d51914c3991e338f2a31fd06a1))
(b 109
(k 0x24e53a026bb9cf706f74bfc571cd1f434bf08ec55e6809d296b6c36d57418e68d93a628f617b1b404c51cc879c93eeb)
(b 154
(k 0x3de826ba5abb2248b464a13d4eb0a14b5de739b67aac4a59ce749de939ea6f)
(b 91
(k 0x2068f97e539d2ef182db1de6097a5aa3eeb3d429e0ea79fe9ca3e7a9d26d883c74ff3d67ee71de809ce7f9b67b9ead7)
(k 0x15779b9cd73d4bf4fcbd24eeb1ea2748f2c4a125dd72111e1aeeb3bd2e39d153bcf32d54271)))))
(b 78
(b 109
(k 0x4b5cf0109d758def723a75bccfb2fc27602449f65f9d24551d4b4a979b6c4a5d2224bf2f5299684f21e3a58bf4252fd749e70d)
(b 154
(k 0x44af475204874745d8de409169d27aa9)
(b 91
(k 0x614f4871d51f4544fa064ea3a44b04bf2c41d3577fa0e96a3e8d9ea12f1d4b61ee743443dea759eed71d657857bccf54fa067b9125f88ebcd714a52ebd)
(k 0xf3474973dc3fde675a3e6b9ee3b2fd0d07ab5d1e5493e8c8e94b963210e65d95e3050d15ebd53a3a5891939d2d4050d094a5cb246af4b14fc3c3ed2e479165786d9d47baf47d4353e71))))
(b 109
(k 0x97739b6538f6868df6721a3d90e39cac6da2421d42378ae53a1a6d8f639a743cdb6bf)
(b 181
(k 0x83234b12bca71767795e588ea37a3c15c7b4194e468fe2995e0679ba1cdea12fc39d03304ef41af60a67b9597e97)
(b 149
(k 0xf7224f50f544aa51b40c8321cb11de7ba06971333190681a8452dba909ea8d897a36ef3ac86bd5069d)
(b 173
(k 0x22552bb234b10dd4491a60a94475e6869d273841dedde97041a5cf6468fe578dea111a90843aec6f2c5ba869421ce371ac6141a369d)
(k 0x112dd2f4b519c75a0657106c11bc275ea8192e3f9d71f08dc1d2e5394abf))))))))
(b 190
(b 167
(k 0x142b123c69185192327b88ca5ca9869fa8e843507371ec5961abb474fd58b5c196327b84bc661a4c93e8eb041f4fd4492a4fa321a51d588aaca559184773acfd4652e4c942bd)
(b 161
(k 0x52d093dd0f3fd1b36d0723b030977ba5a8e9428ca0688a0f2b0a8d652e3a91e3288f445623e902690bd84a0e12ebd2d4d77ba0628cb16e88eac4329628f2060277)
(k 0x12d282176654351e5c84d1d52e7ebdca136c16d32bf51e4b9427b8691d4971465ac351d12ea17fba4b1)))
(b 197
(b 78
(b 154
(k 0x2331d194f74b428cea5da3c812f428cf796a2c3a632a9)
(b 109
(k 0xf73a4d70735994e4192a4293aeb1bcbb4351f1015d97a94a3efd)
(b 124
(k 0x27c971033de1e80a32f5454db09f9a9622671d4d50d4b52e4395e1768d25d52f3)
(k 0x3aa7c27e6641a74bb0a98693a75826a5dee8a8abc050343c23d0eb2c351579b5c7b88ab6c6f435073f5e6b51fe80a4a88a2a968968ea977b896a5c8f2a5e6c1))))
(b 167
(k 0x3bc4368a77a1e20f476e95c8cc7c2370d6d8de95886c3d0946d195da3ed721e6290d3152e93886a74a73dcdd40d7637912c1)
(b 161
(k 0x37443e566ea0e299068198a5750c475ba8dc7c46e3e95b5c4e94eb51163e846ccea74ba9681b0495a0284a1e2587520d1b14c73608478b45310e429cc5b59850c04a94254ea3)
(k 0x10d40d0f146819438796a60bdca741c47dfe8da0e9686bcacc120d1b87bbcdb06d90637982d787895c041b7f96a8b97b838b32ee06f3))))
(b 181
(b 159
(k 0x4e423e529aa224094e4a51727d3550c0423cde4093e5391b19c9f5091f4b51b2052eef11e0eaaf20c65528f62c6bb4f97a5494e2c47923d42232e93bd2ef5)
(b 167
(k 0x21a7797abb10d27d7637c7c2a63286a3e3794ec1)
(k 0x10f1ea39da5674a06db374a5a8681bdc4b851ecebb306063d94e9d91f2cd4914ca795a36ef10159a0614f4f9da3e3de3610a60e851b2827da229aa72b395887204a72849735e86eb)))
(b 161
(k 0x14b50e3b094ace91099d93b4ae02779eb270bd7b9ce77c6c36d625992f03)
(k 0x4ec13b6dc65152064e74a228fa3684906e7434dd3bcf714f749de20cef3763e6bc0c134dd8fa961bb1736cd740c40eae6ec7e32f5)))))),
(b 129
(b 100
(b 113
(k 0x12331c8944c531c4f523e888e24bcde6dbc4a31e21988e25b235890648d13444f147d3b37cf5379466711d789623390703)
(b 134
(k 0x67899ea6920c5718d031ec0677f9f6863a5e251848cf72d4e4e9365158592c2c622339e2068e263a2a811138f9fe919ce889e20e31131c7b859ea6f)
(b 155
(b 180
(k 0xf944c8f0a77c8a785a4689cb4ff3d4710639be86408e242a4f1f0f6338e303)
(k 0x47de71d23cfb40d3d044c2de61131b7da529ea0606f85b1c7b2cc8180cb440e622067d3cd0b0fe86809460e2a6d0e3f15))
(k 0x1626724685a068920c419ce7a91e112f13fcf523cc71127a99e266ba064d115a1962399e2809f644d013a5154f98e6b89cba5150f944e5b1125ac7859ea69))))
(b 98
(b 166
(k 0x24280ac432c750b28d3543c7145424244a47258fc34226654864a11332a1b4522685c84ba1a4e32d)
(k 0x1e4fb4347d22429b0d226027a80badf92ac5111be7fa22222397ac34fa78c84484fa1288a8e90b224bb1f4cb15))
(b 91
(b 94
(k 0x1ce81a8c5d3940ceff519942ed36552246f8fe4e946c7)
(k 0xf2e93cc892028e91f3ed034058e22a2c5520427a651086a7986f1950d388ba8883ee76849c5011850b484f31e58e9b0435be611a413b90c95be9692d34c044d324fab1))
(b 105
(k 0x58aacbb39c2ad7a328fa34bd4c935c0b68722cca4d90d0308e64a63a3e6c86186ac48b3ec841027b5e9e674a1a6383dd0cc747d0d2ed0e1632531d0d3ec3c0d2677f85399c5b2c5be459cea3)
(b 175
(b 82
(k 0x5ea1a90a4a3398e871f42262a78a1672a2c3948b12c4bd46859bea8b1e2a909d21ca909ec4b204bb868ca9b)
(k 0x2b4874b4c711286a8a889d29b2c4338c7495624c8b6328435365b1950f2122c2e93246834af50d2c53e63c3c1a5368486faf4c73fc37d630d3e9d225e5b434df2ad0ea3))
(b 182
(k 0x3d61a3e65a8091664a2a7d089968f946c5948cf5a2840aae1e458459654621a9e8d21ea6c8b164e2bd)
(k 0xa310d468ba87204c71c42f5be90a2a63a268b0096713789a78a0290976df4d886ab44bde680a6e26588e94844bd35395370d7a9461624f9f44d1c4a30ba46946379f273a1e5a67)))))))
(b 149
(b 180
(b 175
(k 0x1215cc7c485ca0f6bd559028aa127c962fd42ca1a5e09390d0cbd2c44d468ee07f38d0d2f272989730b2c5f2a70935c849ae4694bcf92ae869d)
(k 0xdf7f9c5211be4dd0b7ca472d2ac42e425e9667fa4e8da6e959565da47113d43d5e64296272a4e95a4685c7c17b437fa3e91879b7cf9486162f4932429c9f5ea9d))
(b 184
(b 171
(k 0x1434dcfe559f2a31f5352eca19467caf50b0559f30332546479523e61693)
(b 117
(k 0x26e85bfd1b49d1f4ad2312b3fa3e23e6e4eae685bb4549bef9)
(b 189
(k 0x5593a93819da91b948939d3549c2a602bb)
(b 90
(k 0x49e5ee742c548bb42d3a46bb44b54ef905ed0d4e729cf03)
(k 0x76cdd0b24d2b3e5031f2959766fa6e40dcf3108f348f62f52d2a48f24d4e558871a4b92dc7923c8b172933e5312a43b5be7c992499f53b43)))))
(b 196
(b 174
(k 0x12532a3d090e59289a0cea350a162cd0b2ea1c3f9624793a858815d94ea916658a3646dca8fa4e1729d85a4c14edf324152dcbba19ce2429d3e50249881a163e39cba7d)
(k 0x20721989da8fa1ee539c56e166fa0673c24bb47476a4695823dbf314acb739e16f3))
(b 188
(k 0xfd9ca3685a8d272ed4548440ccf012742849388a028f92b47cfd81c24242fd42cab9d8893f4bb42e3ef3)
(k 0x424909e623edf84a1e889ca6540c7d02064301174fa8f9ca2031f43de6109409fce53cc852acc954ac4176ed84a3e55a06518f53b622bd)))))
(b 123
(b 113
(k 0x1c411adf2549d1c57a64a04831e4a307dc0cf339d3d444e206f40c55527484099d031eca95ea6c25f1f8690d4b4aa4e9523d513404ff55d033f44bd5296a068ec3d7a87)
(b 105
(b 155
(k 0x31d927d10f21a3e8687696cfb474c933a1c11f7d99dda468673e88f8d667408ee39a1a58af429cfa4397aa3)
(k 0x3b4b6873247d29d5317a768b610d3599d2120e260b78799dceff0c7438fa5c9530b23e17b1f348621f8ee738b16496ef5))
(b 97
(b 155
(k 0x2057a4daa4c928c4850d9ba1e388ad21c9b2b8bd47443c3471a3833a9d47030339bd5a4d8617a8bd1e447258fb2c48f449471f)
(k 0x17f133b4fd225030a33399289a524da024397a54bfd1f101a38d25b865648a95e962f5))
(b 81
(k 0x136ff17a8f90e2587d2f52d47d43192e733a54bf3d451a0cdf03ee3e891ec996f90aa9)
(k 0x23d12852cc20d0e479ce5e95a4da54a90ad26d2a4c8388ba654f4b14347d4797a54854acc47d66809ce8f0e247a542ddce81a8e6e4f)))))
(b 98
(k 0x2cd214347d10128cad39e5a86bccc91fa899f290ba51110d33a9a448e7224cb15)
(b 91
(k 0x55c25fa3fa2c234f2ad2cc81324518ca2a98e87)
(k 0x4250150b7ca70184fe871f602569e248df264c4c4390209b013a51d3ccfb50b9c2ca12649025095a0e2ab071559127cb9c3c68b133b456902670ed22502518738f689aacf9459657b11))))))⟩⟩⟩,
⟨⟨⟨(b 119
(b 82
(b 99
(k 0x96ae4d931c50c565cbe4474f34bb448e9e65ca34729e24b986689e71b)
(b 113
(k 0x17a8d2a4f93cc3c5167cae49f9f246a12d9018e321ea2dba349728ea06c7)
(k 0x1424b87a6319cb92345c9bcf311d4ba92112973ccb925483234737c8fc28c89549325c91e6891a2068dc4d210891ebe4f34b9343654254879b6d2e72b3c4583ce8ad10a0b6df3152f52e4390269)))
(b 203
(b 142
(k 0x50a863dac441a323da86970db4b8e64c92a47a8c81)
(k 0x1e261c44cd454f30735e91e908972549922c8f245e640a2ab942421d568aa123c46725d437cb64dd0ab8c94697845aade2a18a1b750d42515395f2c7))
(b 60
(k 0xa908154942dd2f4b925cc313967bcc2357211edd639b28a916f90cd7c9e667a3a82c6c20cc71ed1e4491a4c90223a77c14cf36cf94852ed1)
(b 187
k0
(b 225
(b 49
(k 0x558fc448de7c9326799c1ce660e66f0fd0681cbc12de23784d12c6f1a52e58a34118dd345b609b11346260b28b2a49721d567b)
(k 0x132670fca31bc5498e89067899f2379325599e8307caa5b6379325599a6e9e68d0a3415b6344dd20cc3426263ccdd559ec3e552799ba848899b6349e6b130c9968897474f32e51a91))
(k 0x6f7cb1c7b0cf3e59ad92324b942d101e3336ea2d564391e589a21e26f28c89548f33452f2f))))))
(b 103
(b 181
(b 157
(k 0x15307ba9cd5033942ce67378ae1175315c9e5fa06c9020c73b39bc9eab0a9cb62a13e3a7b9b272a228197eb7)
(k 0x47c17ef9235de5e99239c44445f255ae4dd222223633e44662f2d05345963356ea1281b1c0f6ab2dd86678a1cb509454c315df2d9))
(b 203
(b 157
(b 120
(k 0x969a31d5b4bf624dd3cd111f48a98e808fa79cd4e5)
(k 0x22b1da1cb4bd4fc3789a59a7e818ae4b9765897ef902b1fea6338b14fd351013d8ae5dd9ce51d847486a3818519cc673189697a31a8d7ec91064b809d7ea331cf6399020c663cd5431ccdeab))
(b 117
(k 0x39c0c23d8e40926dd335093cc0cf15779b2cf0e545e820e703405530d99cc5eda286d98a9e2f9)
(b 132
(k 0x3dc556e9082993d033c4d68c957849266881fd4658a327b1265891e5319d4396b745b467b582ae2ad93850d37686f9)
(k 0xbf50cf919d57109558a1a03392fdf2abb64dd0f13997e7c83cc7f58c04424a6bf1cd22404d93dd155b902d1))))
(b 82
(b 132
(k 0x11396c550d424d120a72be4242e3a19ca82a3278c0c99a429685ba2c7f23e2a49a12dd)
(b 188
(k 0x2ddb26692e2cc0d093cc5ba0a8999f1b2e46794289a428296ed13242266355845a8d925d96ee3)
(k 0xeb413ac232f933cb7998d1799225ca34c908959896d4cef1d4eb16e7f468ca5c9b264867a84b70a0a2a4d7cacc9139ce44850988915425b223eb73bda26e9e607555cd4e515dc6bf)))
(b 60
(b 225
(k 0x5bc0d091352ca127cb1cb93cc3756e7c9d67b9065db444851312d151ee6f94a3e759761d71347cb74866a1a2b73263ae3)
(b 247
(k 0x1d71b3ccf755cb911d79a427cb444856e559f2e331c4d58e71a2668a0add)
(k 0xc93e42355680a425ba3a1271547592e3206849157c96e67b64476067b9f2759ba90a261bb153dd1d5bb448ca4249a1268b1cb9)))
(b 225
(b 49
(k 0xb71bc9716e4b98e5d99cb90ab2b98f570575596e4499e688e614cde8d091b1dba6c873689e67b)
(k 0x14266a34b93e48a986d922a84849a8cb7224bb384b14d5bac73cc5083aa556e419761d52320cf33748f48b4414d56b5896218ae5d83da4cbb2049764912135809ed6ee3))
(k 0x15c792041655724dba81b1c73174b925c8a9f267a465b992d9162247574fd4767a2e90a268282ca34891cd6ed1))))))
(b 95
(k 0x7b364e32045d2ac930ab39902a925c3755668b1c549c611571a942f39a224b84ba9471aa52d19d028e826aa422a9355b758f6746c3e4ca55840be4f34e5526c9a222a84aad8e71)
(b 87
(b 181
(k 0x51d2f4cc25b114d52f6ecfc71a4255a5f2b2c7171a25194a4b833a8c95719560d2e33cd5353)
(b 157
(b 195
(k 0x2a6a92546ea368ea425897a84b2411d4a9954647add2f25c4b92aab)
(k 0x735189e276c7476265b957670c9399561570d4558e80cfc8a855c3515639e6248ae32a1222b3b46d2f44cab80838a549323e3b53))
(k 0x244f324c8f424404f397a2a84aa458e5a35a5e91a265581ae769124c8f444599fa6684b1c9716e4391e8994a6786eac4a93c4714892ed13651b)))
(b 79
(k 0x27aa47f069808ba398e26c82a4d24f3c43b63a8cb121cb32ac3e4d19d946878568d956389662048f1cd526ca44385528490e1f2ef6897a619e697)
(b 63
(k 0x18e7f19c91054b767e79824cfea9255f2530d931cd129d8c6898e7ca5e8346c5494628dc687a868d871b1c09ee3b39b278a8c27a5e78aa4e733)
(k 0x49a2287a36339a2718de1528725d060a1cfd8edd345222a6a310e39962c74441cd1e3396252902d111e33922a91c47713))))))),
(b 167
(b 181
(b 65
(b 102
(k 0x4ed394d51f4a4f91d2ef07590a368fa529aa770d242748ea21a723c9327c87566cf4bd)
(k 0x4e411e9f2a5c3213a4f342427aa93ea425ecd42a42b44cf92a73d326c627a874e4f3334dd3e4da3648724ca931cb99097b1911f439d29da729499a4357a77b94f7))
(b 101
(k 0x13d66a1a6d1d23e9025ec5c0d2299ecfa43a741f5520fa695892e77)
(b 107
(k 0x2ce3692c91a8e1baa6469667f8ec2a6375cca63d8e636c5d1f1fe409263dc0c6f072a1cd23685f3e82e184751cc5f1f46e9d)
(k 0x4e8dc0ed5224af91f51b589dcbd0b10dc8d1bc172e5524b91e4c94ec78434da7d2c4973a6061f4371bc751e4875780dcd2a9184792e48f4e96c2a5624e902498fa598e5162a9374f723c9d3b8de73))))
(b 189
(b 85
(k 0x7cac47d07d589527325c3e47d5493c5892e952bc464e5548c21a4cd3cd62b5)
(k 0xbf3d05c6f1039ea324ea425b24c24b3d70a42a895e4f3cc05e2591e7d3ec931849e4695eb31621d93a4088f2c49f1f4b64b8e61729d1f43e90237a7c5a9e6972bc9e47027a5d0e1b44b3e8e295))
(b 173
(k 0xdd77a1290cac9d3ccb513c2a622749e692b8413a0616d215442356a2dcad3b10d3ec0cda5452b3e51b4ec9e4f52b5789ed4d3b2775b43417b259ed0d3b19)
(b 117
(k 0x25446cee9592e3eaa61ba060da9743412d3295a867d3949eeb0ee0d8963ec1b27854b94811f47112c931b81f4e27315277374f724c4f6a24fafc5d27)
(k 0x1190b1669f286a4279ad53b1ccfb10d8c92e1ecfb0dc2b1cd62eb05b9593ab789d445130ee4e278c79ddf207cc94daa92ec753ed512f420716b1256a8a437f077548ca40d7e2e95)))))
(b 173
(b 207
(b 71
(k 0x4251a8ac448f3ccdd21c653a458a1a7097a64832cec8d4a539204e99eaa48190e4e9626e8ea2325505ce55491ec7)
(k 0x8e7b0ace929c3715284a2a74817ab1599eca740c2be4621a06a99e9727f3e42f5663295274a54848fa749264550f424e9a5a9a9297a017278765e9ec8d3a4a717f9dc0e7a9f))
(b 187
(k 0x4fce53320290c8d833e4a70af549e28493a799d2b5)
(b 107
(b 190
(k 0x1d4e9444466765c9ca849d2c72f4818bd5ca3e999cb25)
(k 0xc7424933a48fa128c9098883a47649cac0de065398c9d9cd2cbd49446526548eaa882aaa49346888a72971b4a93e939749ca234a75357b3d))
(b 117
(k 0x95877537593d2310c2a6722075348c659094e09a791553939471194931f443072c564a9cc8e7a7f)
(k 0x1525b13ab52542055274886ba49d6c84e96caf639ec53a4a37483274819e23f962a92d972218e525cb1464b90af2a93ad93841b553113cc2a67a4093a58c956a8d)))))
(b 161
(b 117
(b 175
(k 0x276b1272e550c87a8617b259d93cc707b3e8e251a2e9f)
(k 0x21a2e1f49e1d8ee519ecf93944b83e9246523c72a049e1f4e6990960c293394760bd54ac47d31c8c1cb8346d3b278c699a4614c4f1cca3959f209927a5c7d43413d2e47d44e53e62ea7))
(b 109
(k 0xd93c8a716d7239d0c2a53a3b9ec09f0f2494e63863c5c7921ce71b073898c6998f69f)
(b 181
(k 0x2da5cb125412e5b5394c589ece5097159629d8ee72813dca6d0ec7f1dc735492a4e8f61f4a92f4975cd0c13d4e3d93a4cc6c3689e48d033953b02d9f5726e97a545ca9ed0c4e9f)
(k 0x274204b61d9ca7496a9f2642a53bab854a3e2b29c972e443a1854ac4a725d6f10e367712e0e687404e94f8ca45ce5404e95483eba57295))))
(b 185
(b 107
(k 0x1f6464b40c97394b51bc1c50274a54a70931f49647acc2ce4b9194e299ca8c8de2781f49e372ce070f06ca351b9196a899d2f10279a58e398c6a3)
(b 119
(k 0x53549622a4b11851a3d9dc9525c46d52f1)
(b 83
(k 0x264a76ca8cf10b15488e4a9ec78962238f64ca343cd1e6e8afbecf111991b9552b3)
(k 0x29c2594e40d1f3c47754a349914c7b0539dd2e499026e91e1b3233947b5353940d2554acc89848c930f204f695))))
(b 119
(k 0x46c950d92a4e5af8fe7d972204e94ac9d23058aa4ee3091b4b9724f8589dc9f72c7c15f54a36227da765c9d2f1)
(b 107
(k 0x4731a665b44d03072926631f4c7238e581a572309e818271eca724c88a87039d93a8983b1d4a912c7b23c5d9cb0306e72a76470f0e53992d2e51b09387b654d919d2f1)
(k 0x1d85624caf2a50346c3c0968d88bc47b2e44707892d263ecaf1c5524b90247acc3946554a367792e2c43e8e532876a9204b925e4695)))))))⟩,
⟨(b 154
(b 103
(k 0x8f5b9622e966a8a2659162498f30941471043a7491484812d8b15bb444099249af413747acd434e8ba38849c44e144d090eb052c6cef9)
(b 100
(k 0x97962f74453d2cc7131c059879e447544a74251963a721e4e27996227f01425671d3e43e6aa84ad2426323cd19389673d88f1957d3cd5206190a57014456725)
(b 98
(b 169
(k 0x1134644c6268c966ef4041953a418a63b8ba3895325133344ca418a621d5250ce305)
(k 0x202652a4328e22447754838a2292c15013dd3113b1d1acfc4748aa88ca4e8eeb196e599624a964489ee09bd8d5587a669d8e9fa24ebfa1e4321c43c8c3f67e29ac6999be0ad1))
(b 94
(k 0x2ca54f934477a0a92a12a514aa931c7c83c96519638ce54a1231c1360a488db1d1d4b74ccf91a5a29d)
(k 0x166792a4bd184750f9638d15ea4a8289a2f5053e5528104d3454a2c97a5594e388f92f552891d65e9622c8e2952dc688d11b4773c91228902222e11c48119505224b15496e91)))))
(b 166
(b 98
(b 180
(k 0xb2970747d24c0c34d498e211297268faa8acc544e2688fa49a9c0b6935989a02dd149b2f68a74202931dcae1ec591dc89439455443b9a29faa3654149aa9)
(k 0x1f44bd666796e908c2931150f5745950ee11d425e325ba627cbbc3be3e98a9a90a4aa4c1424b015467e263578d9fa8faca1259fc0487595512c81360a9d33da31d))
(b 112
(k 0x7b4152f12534ac487b84931260b675449d64883ad952e43834a4c832447d09d75a1eb30d)
(b 105
(k 0xb13e86a5e849506b149a0ab32dc4360a3e8793a9f25e96e0921686a791647d58b444be4a8ea0a0fb058f8752247d1dc871e4134f23e8ea3b90f2f34e1a97)
(b 161
(k 0xb12aca70accae1a6189e82a5c9111d87a0212b7caccab1ce1a93)
(k 0x28a4b964711f487244932642cd265e9494b87ca5d49264952249158a0c8e926448fa5ea5e11d55a24494152e488134ee971f4792649124d631f)))))
(b 142
(b 181
(b 105
(b 180
(k 0x2a4b11d4871f50507ac30948f4da33931478478ec7d589344be529aa3a82a7a79)
(k 0x3dc18e8f1be3e7bc1509464872f447e0a7b92289bbc48902262651bc3b478d25b92e24531465370fd431a4b744d0f1d))
(k 0x86aa4a529c4191e539ee39a3a439562c5233f25447886aa5228e9532c52a3b11d55854a449558a224a50531cef5252147497444f74794e77))
(b 176
(k 0x4d90a4e38a3d0946c1de42266364ea7e0b69920e668e8e31f08f4c8e2264b184a1a1d4b12a458a3c7190a3757)
(b 186
(k 0x4ca1a7512e52a0c8921d1d0ea4b9f26397a5b94a43a3a99a7511)
(b 116
(k 0x1071323a8da3eaba4e7c93755535475233f6430106f245b23c9fa67c241de367ca46999fa678764a4971847d09a1da3e430d)
(b 216
(k 0x152d9444c7236ef0f79092e5590e5bc7433d5271a6655841cedf20daa91f6430d)
(k 0x6ca3b0924284a222028f5f63a529de6543417b09476468da020f986a0c7146c2761a889de8fa374522286cce6e2ddfa7911b77a1290909485ee9a9371e50933cf94861b69))))))
(b 169
(b 112
(k 0xeeb190c053146c588ae9091e8897a4490f2543c47a8a87a5e998d94bceb514521dc912748958c341a53a3890e4788f21ceb90922e108395a2305)
(b 161
(k 0x286910934192e3992367254b30d94981e61a9330cbd21cc725886c852f4c5234651b44d0f414c29d20221c0b73959a4cc386a0b2b)
(k 0x9386cdd090299de1b19384439de98a7a6ca4a12629c84c780859af48f30c2430f4b9b263a761a06cb3d2663a7a86a0cb10936ca1a4ba750f84ced051215992e9ca8a8483ca5c8f324714998f11)))
(b 157
(b 178
(k 0x13a49cdceb43ca921c205264b9123796269aac3e9266c94a7e90ec9)
(b 190
(k 0x869a6a91948f2c41cd264b92a4c9373f555184ff21cd3384b33f21a7091e6995258c6c0c2b192869baca923e1a7ea1e32a2229ca927557445c27d)
(k 0x1e67b2f3dd014448989faa34546e1a98a6694a1e7ba22a92dc4352e88a265bb0cc9226879c22acc98885a4ce9d0ce448e239c4c952642052a49aae1abd)))
(k 0x12f3f2f490a5e3ba74245662f4754b932444eb2752709)))))),
(b 95
(b 164
(b 197
(k 0x5b9f30713a6c8ee638afa5cc78f9724f9d42066620e8cacc977c93e8fa1c167157c9fa809f67484b926a72c49f96b244455e5c98e588bf4f83ea748f599151d52e91)
(k 0x236a310751848accb94aced3347d1303e8fd466c90e33889a57514651f4f85921cc94bafc8f89d2551347d22254b34b51b51cbf648ce24cbf2551f2e5f323))
(b 170
(b 184
(b 197
(k 0x2a49740447e6e7ca2238c974de5ac911e548ea91)
(k 0x15f5bb1ce321c970c76497e7192f473e45b8e24b9526c9c64381f58e9f25ca9649437ccec153639ea0215f63aa49f2cd923aa2612aa92347119cb3495f323))
(k 0x7cc94f30a94bcb980a5212f54c451921d0d7c8165631128d1f111288ea4b8e2a921d932d))
(b 152
(b 169
(k 0x11f57e5e96a52538b31d55f29e471512e4ac34548ca9ea1a5897e2c4a92bc713a94711)
(k 0x1152fc3c64694a3699a3e912dd2f04fca6067ea5e90859c8d074bc71114f13f4bf8a8a945469a4d55464999472d888a348d1f2fe1ac9))
(b 182
(b 115
k0
(b 134
(k 0x2469aaa4933742a53d32845a7c976389dc8cd316d2f49c55192461532f2fca725d232cece2be9f4bce2244a307b3e8eaa94cc973e41a495518ee3392e7c88e38a4e772d)
(k 0x96a2a9147d472fc0eb214f9f2a3)))
(k 0x54a46472d1f29497f1528cf3)))))
(b 107
(b 134
(b 203
(b 175
(k 0x2ba4438e8e673c41ec594f5118aa1a748164fa7da22c705b3383e939697aa3)
(k 0xfb8ac7c4b60e7d8dea33044ad2a598de1235f5f8e978c8c4aebe718ee978de3a5e2838445f686cad1b1dc1de5b073c5467b0eea7))
(k 0x4b65e81a8f154344552d91c44bf038c44554364697d341b35f2d98247d1181b06898fb97aa67794e6706ca1e5a40d014450d464f154d2621b0343dd26e9f65ea5f29))
(b 99
(b 122
(k 0x4a4933ed113cca93a51f12f5492692a1a74c0424d2e389d251bbc75946789debd)
(b 194
(k 0x544d34bd033ec54e1e959fa57cf181a3666a3ed937490926669bb11)
(k 0x444a943d1f44cbd375033ac4364689a5e58a0288a3e519e34d2be5ed5387a5e379117885b25453274b115d1f43c6f222f19181f566555394613951c54e92f5253c6073b)))
(b 109
(k 0x3ab653d11149adc0b6eb4a6427d9ec049cee2a96b645ebae427d824c973b5bc0cef1727785b40cbf1edd6a9a5313)
(k 0x1f4464ee43bbcb723e589de88b740979295e26219f61f6973c55f2e5218f89734d0110d3d464e94550d4a4d2bd123869e2a1a063ec674a511899dec1))))
(b 161
(b 99
(b 122
(k 0x4352661254bd0bd549f444c937797a970b63d8eea3)
(b 86
(k 0x28cfd31d033cd01444b105b43d3a53a34bd23621e97c6dde88a3e99a069709e87a66259011ee465ea761594e2c606b3)
(k 0x435035993d1f4bcbf2228c8c24b886a02978ed1f2fe4643626538b74d28c28d8e9783dc35036c8a78d97e2032343c7d46ca9c3439c0d673b)))
(k 0xbd56d33374b3123339928da7a89b0425c773391e3c84bc34a923c8b6496ea3))
(b 125
(k 0x3be664bcef44d1b4458e09dc351147cb625ccc9d6ca44e3067459c60a151b6425aa33392288bbcfb4b9baa7)
(k 0xea2bcbc88a36699f625d132e65e6c888aa423c767da22b33c51b17ab909d6192eaf952588fa5cb664691)))))⟩⟩,
⟨⟨(b 154
(b 132
(b 98
(k 0x1153c44b64626b192edd6739c7012c50312d1a8fe35873cb4b11fcfd1acb31109acfcc235a3258bfc80a7e22f1974a4235a4af5)
(b 94
(k 0x5dbd57125e3f8db291ea4c9e28c92a5995e490f5369d2499669691661)
(b 100
(k 0xf106f5b5893ac9f8896471464891418aa128c85c65b01425d6719197a9ae61)
(k 0x3f93246c44f31844f89f08894cea37932444574b5594f8da593bde24ea4e38a3225b0126a3aa5a1e3353f8d7115887aa0c7126a969646b194c28b22495))))
(b 167
(k 0x2949d4391a4a99406a8f8289ec65052349f749d48b1164393e5d986ef087748e2479193bce930a2293082a2241964ea1a8ba3090a20a35444c32946145846964f747926b1)
(b 157
(k 0x8fbad251767bc3d15203173c5034252311a8a8ca9e92684bfc166aa45a4a05980cd4930265fb0f36cea49bc65a0f14acb301194490fe32892fd36d6311)
(b 117
(k 0x111449d665092778fe75a1c9f25a8f1c40fe30c04ff36e5e8b9257587696622779d293)
(k 0x15efd11e58926ed1c5033fc2656249bac7583aac49340c8930c711bcff16280b9c2472d1c4ae80926f125a358e244926db889d29f)))))
(b 149
(b 157
(k 0x405034451f079c6cf74caec8d22a88844a4ced21c6b80849a24e52c46b81acc96a22126c336602202b121d3511180b0e3a63838a247d2ed1123e2afd)
(b 166
(k 0x1392690e9d0f68d8da9c8f238a8421e7238a4a93)
(b 163
(b 132
(k 0x47a247f25a8aa06889194451e9910f438f1464d9395254452149a74b1)
(k 0x115274eb1fc77846c9526888fa08f91b33014447d1c65a05949c047d36cd31b4809a68f1c62ab309d77a5a1ec8fa34b336d26d9))
(k 0x4e91a3bc8d1fcf12246b59c0cdb1ece7))))
(b 159
(b 157
(b 182
(k 0xaabc4e25dc542867b094e4b1047c065a4993ec3)
(k 0x3cce913e2ea069ea3e50c2447d0357875425e22957658c74286892edfe8b84f9c4c72ac87295f650c5479a126c90e8aa2e0c29327cb136c7d21ca5285f72d))
(b 132
(k 0x1fc0fa8f8aa3e9ca129f20c872c411f2c9d53e4a8f243bcc1d526579124a956e9)
(b 152
(k 0x8cb4c8703bd0e9d24c9f87b0c1270f3090f0928411f0727e5a8183c90e4b4e95623d0140d0f4251d20d42e9)
(k 0x50bcc7124c24a3ae90b238a124452608b8795d861c4f51ac571fc93495397984e4fb0724dd29f))))
(b 164
(b 163
(k 0x2b9fea13f49512adb22a498e261c7c2ee1e1768d31e3e2347d1c5667f09d7a98e5d88cbce3e9692a1fd03274f5254fb3ad6687)
(b 160
(k 0x8d9ad0f44c1fd424e92607b8793e83b655740cf531ceaf10f14f98e0c29321d196c966eb)
(k 0xfd3c4b33d51f12d41cfe8f9fa8d9b63ac5d47c9d2ccfd36db24fdea92a730f13e63a3e929663d48731c891ac712cc9f6d9faf3)))
(b 94
(b 132
(k 0x40d2d3cceb3d424b1f394eb4e95e7a932ed15e4c9cae3)
(k 0x25a769ca7aa3a8d1d678b647d9e2759ca6da067a87da9a74a5aed499b279a3ab3075a64ca23ee540ceb4981ac54d950a6a28b1f40d3324d158e9431ed353ee5ae3))
(k 0x3da3493176e91266393e61a1281849cedb288bc4115889646149425b112c8f2b3499d261bb43c9e67489a3951123d861e2791096c984e5222588de455ca5930d26e3)))))),
(b 167
(b 100
(b 171
(k 0x5552136509)
(k 0x4e562aac752131d090ddaaa86408df25155849434851f27d31749f63c962888b14cd3106eac4f6639bc9f1ba9cc7e3a2763cd551f13980a12b13943d3764b370e99084b1e48123eb14ae4aeb))
(b 124
(k 0x2048ea4a40a65113a4e107b7b91281962468e29f0fa588d2368ea16325475029d103709ee8e8f63c90297)
(b 160
(k 0x6525cf70aa9a66e7e9a643dc3290339945d1d4c74385d34d1e3852e40c8421dc28791e7ea3f1d)
(b 154
(k 0x242b14a52515e58a729890e9494a06a32a3e227cb84879324f94a47aaa1348d1452e89a8f2c4a5708cb1d)
(k 0x892e8da4cc9a32b84e509d1856219c8727c4f13e972bc890b27c93a3793e8f709f450da68798e6c9ee438e24b8444cb378e9f309)))))
(b 175
(b 107
(k 0x4692e750e28f29445dd2588e68091f699fa7d1d28e845d6655474759688ec5cfb709fa8713d2a8998ea87969ba58a04409fa102ff364e540525a08157477edb52f45d311c52547e5a93)
(b 95
(k 0xb3a341c5f6a09cb1f29f3b57cf914f40a3e7e8f6638bb4728e40a66808ca639820c772cb539445254981c65b338ecbcb312170a263dce147515b38974e4713a4c79ba4a4989ec55254b51d3a63f17)
(b 113
(k 0x4d15a0409b15468f69720cb716473294a30d3468814e47125e5a7e86d70a1c1a65a3c831cb47910c25b1fa98864b46946234632042047a710fce693)
(k 0xa1a3c236b640a3a9d11e438ca5ea8c730973664274a628884ea1ca52cc711e48123c84a5c7da02934465a04ecee86430872590258932671e41ce863ca4e4aeb))))
(b 183
(b 173
(k 0x11ee92343763a8125c93051ce5ba7ba0228c9d25c9524dd228c832bc33a762b4322a9c9d64e9f272a4a70a23310a3a995efd)
(b 161
(k 0x405094c4fd12d809a4194b11e6127ed24175464ea624cd7c2034396a4a889fa93)
(k 0x3f50128c7b9d28aa5a2029f7ea133b08145493809fa789ba84cbcf90e97b92684a023e4e94250144828dd2f74053f17)))
(b 171
(b 95
(k 0x8fb1ea688aac24e8e999ba359d2909f33b096a4c366ea42849f32f)
(b 103
(k 0x15ec4a6b1150c4ae76b390249a7c4f39425643a6a76eb1e533)
(k 0x9321d3e730675188755a66398872053e579ac95086519f6979b2126d908124e2224e3a78cece94f8dd21d56728a99aca3374932bd337f911485d67b)))
(b 113
k0
(b 163
(k 0xe14541ed0e4991a27b1746d1f4cbac2ce2e40a868f91f45d329512d409327ba3e3ec81445013fcd399a7c4465a23efb3dc65424c79794908d7bccc9325a84c7e2e89)
(b 95
(k 0x2053290c5cf1394e91335e9d29684fc7d2690c048ea2a4998e7088725c934bd1f31e5afb25a49ac69da8e8ba66709d2f9)
(b 103
(k 0x3ec408ea478ce8f9269f3e4849f274a1e4098249a3eeb)
(k 0x4b4b28ba7272a7c4053a28dd64a9f218c9d1d69d92b43395fe5b1ca33a768b87b9f743425d64ed013c4f73953e6b093889ee42517404ff50cb2339d6070baea69dbfd2d9c8eb3ddca7b)))))))))⟩,
⟨(b 129
(b 100
(b 207
(k 0x102671a48d06c8b2ccf5081338e6a713b809f6839667fa1a7b0734486e9edda375fe7a9bc1b89e398f6238a6359060c77f9f47b1a4813388fbecf33742c637013fcde4b)
(k 0x33c0d5f1bc6b47c29cde408a624a692050d3da06b11157d87b29dee7f9ea3d63f2704b80a2a3da0e8f88fc5646f1))
(b 154
(k 0xf11d4449ee286a37fa12546069190178c74f531c3fcf752a5a9091e40a468198eb1)
(b 166
(k 0x12f4dbdc8721a80a3a8f065a191a23b014351e07144c753663c7cff)
(b 178
(k 0x1370d3dc8b1151d4b492a7aa5a46afa9a939e27b8a1a8cf1969b26514eb1)
(k 0x1033ecf141c5191e449070109cc0e1a47a3a6c8ea638e3213dc86a5a479b27898e1daa523cf141ca33fca1947034388b2b4a70f7c4881d54757d8f269a6c3a8ca69a3ce315)))))
(b 89
(b 189
(b 93
(k 0xfd40c9348c10232d1cc7b9a252700de0e022dc93a084d194b70fe2a99)
(k 0x969fa9a9ca58aa69913b7e880a0e5ba1a4ea98ed06c8a8b233bf5326f40c1cca124d03a1a461d86e76aae0f3a3ced5753d12b3))
(b 171
(k 0x8929d030a3869e63ea12d72b421f2d4268e90c04389e2969ee81a1e49881ced575187ba9c6f4b64f15058c265a2c74128c4de774313296cd62add)
(b 177
(k 0x29d47294250f1039b8b9a9d3b0e676d0e5b010769ee8653a06878935dc7158535206821daa33c65b15)
(k 0x143147a19cb0356d0f1ec86a5a49d09435ee809ba26e80a3e1e086bb51343394b11c4a137606a70a1c850f4ee029188158d730dd48d27a3aaf432ce2af1))))
(b 97
(b 189
(k 0xb14cbf41465b3b686919eab3058a64a3b9a467aa1527)
(b 154
(k 0x6f7fd0c106ff3b6867aa1e81acc848a1a8e2a63932fd)
(k 0x25a5993683c0441d151be860ff33a4ca12c44d62a42a3d4ea301f9670349cff1ee861eea71ed2748d433fe0e48cf74853f43d1550c4861a7ba128aa3b033fdfad7)))
(b 81
(k 0x3745688ea6c8524cb1264f56ed1d2741c359664491652926264f52cdba16d371f035bf50134d071ce860dd7fa5e93a4d4ea3)
(k 0xdd4d90a892c4c30ce9490a568ea439366b8ee3dc9cf111f26d12418891cdae23b154042c5ee809ca61b5d0a027c747342c0d43050bb4ce2b91642a9d4707))))),
(b 180
(b 166
(k 0x11b47d2b0fa8da1ea995e2e4a925d1e5fd6446dd6a691eb296321)
(b 136
(k 0x11ab15448f2a51b12e5495e499d75911957a5684a369a84bac6a33d2a29da36b4a1eafa5288a32f92be91a3e94a6a88a7313)
(b 186
(k 0x23e9a4bb0c714e5091624b8d27d29cb905cc85d628a3e8889c9b451418ea2772154d5750d3a93)
(b 116
(k 0xc7308d2a29867d1353913540a729081dce4d247aa42053d84929908155d6c9404ef4a67293)
(k 0xf5091c429c7a8893a849f45112175a12a89764e8a244a4c2727da19768da6a84aa40f28f25e4650926c3)))))
(b 192
(b 116
(k 0x2ca8c889bae129ca3e8191e7d03e8f716bab0cf707a4b8f2808d28c91ecd06990a727ba12baaa4545ee4e9013dc811b4979c9520548125e1290a4c124693d8da3c8c21f51a4b952f3)
(b 100
(k 0x91a24f313d19184225524193a5b1cc48632419eed90793ea2229a3684aa24bbac556429caa2849217998613af91a4dd4f497486326d)
(k 0x69aa46e91e3096e0d3014250e2d2a9335099e994486024592e3890e5491925ca984b1cf30f98c81969229a3c87619724b83eaa293a3c8b21d1925de6ef)))
(b 168
(k 0x44c24ccd4b87954521588e28d23e90a4e87a6a88abc548aa3292648d2f4d466cad6309)
(b 164
(k 0x59e028fc8cdd09cc051f5264687b0c2c63ea2bcc3e6e68892e25f1b1c4af2ccd925cf90ea4ea4d8611f4ece4b2aeb3b525e6256f943d4b44d3b4bdbb19)
(k 0x36aa5191c4971628cc247d23c3e92e50c444ba0279a1e8ca222a854c24f343d19589010b189a4697a570946d1163cd42c6ba66a6a08f5967aa890f21534bea9ac33344ed8295a5f098ca52d9)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x800060040102000008000000000000000000000000, 0x400000000000000000000000000008808a9a08c8080000000000000000000000000000) ∧
ClosedState 279 (0x40840102000000000000000000000000000000, 0x400000000000000000000000000209048a5a00c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x440840102000000000000000000000000000000, 0x400000000000000000000000000200008a5a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x80060040102000008000000000000000000000000, 0x400000000000000000000000000080808a9a08c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x8000000040040902000000000000000000000000000000, 0x400000000000000000000000010000008a9a00c1020008000000000000000000000000) ∧
ClosedState 279 (0x8240040102000000000000000000000000000000, 0x40000000000000000000000000000000aa9a08e0000800000000000000000000000000)) ∧
(ClosedState 279 (0x2040040100080000000000000000000000000000, 0x40000000000000000000000000084010861a08c2100000000000000000000000000000) ∧
ClosedState 279 (0x8060040102000000000000000000000000000000, 0x400000000000000000000000000000008a9a08e0000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x800060040102000000000000000000000000000000, 0x400000000000000000000000000008808a9a08c8080008000000000000000000000000) ∧
ClosedState 279 (0x40040902020000000000000000000000000000, 0x400000000000000000000000000000008a9a00c1000008000000000000000000000000)) ∧
(ClosedState 279 (0x40040102000000000000000000000000000000, 0x400000000000000000000000000008a2aaba08c0000000000000000000000000000000) ∧
ClosedState 279 (0x2040040102000000000000000000000000000000, 0x40000000000000000000000000000082aaba08c8000000000000000000000000000000))) ∧
((ClosedState 279 (0x20400409000a0000000000000000000000000000, 0x40000000000000000000000000000000821a00c2000000000000000000000000000000) ∧
ClosedState 279 (0x8240040102000800000000000000000000000000, 0x40000000000000000000000000000000aa9a08e0000000000000000000000000000000)) ∧
(ClosedState 279 (0x800040240102800000000000000000000000000000, 0x40000000000000000000000000000080aa9a08c0000000000000000000000000000000) ∧
ClosedState 279 (0x80240040102800000000000000000000000000000, 0x40000000000000000000000000000080aaba08c0000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 181
(b 130
(b 105
(k 0x24c844144c8336447d625b8ea509130fc5386916d10433c83ec94872849322cd9308b68d)
(k 0x8191f311d447c34ef494971de86a3ab991e1628d6ec4d110759d9de4a51e869563be221de8d6ebf45583aa84185063aac51a4792e23aef41475435a20eea12fe371f))
(b 116
(b 142
(k 0x10d3bcdd2dc434d27796e3b23c6e91e11f13358a60df1f41afd03135b599e86a7608312ed62b46e3e77086cc4c2348f22433b58e3e4151d436269d)
(k 0x10d49ced0906175a3e7b9028191e1a675545291848f40d2e1b46940c3b23d52cd0414c31f469fa3491e0ef1f24d2e54bcc06b133d9521e4c73f5432a4d67c85d1fa7924ca94751add))
(b 102
(b 125
(k 0xc255b44870de3a9ee75a3ecd)
(b 85
(k 0x4b0562586e5094e6d1246121a50a3c95)
(k 0x5499a6d204d104cb3d1f44c1336cfcab1561acd1234da2fc0c3ae263850d23cef4bc8fc74eb798fa2a48323d1b1bd1d3f4756883592d1b0d4611a675265033ad9a4f)))
(b 88
(k 0xda4997e41a6a888ee949dea720a799c289a4ea908d23cd92a61a9e8ca7098e779269d)
(b 81
(k 0x469d4a909d9d91e1c63e46952f31fa3da1238a7e5491add10d54a3e47a863a91f50d3a6e9ee7eb44f9)
(k 0x1ba7ca4c8f334771269d2fcd108d8fa26849a21ba50dd43554465435454850924d1b0755591ecd09d43b46327c984a9))))))
(b 154
(b 82
(b 186
(k 0xa12ac8906894ed6418d7272125097e4496e49d2c8f11d559269e91e50c0ca1829a9e5697a26f9)
(k 0x11623b0342535414b73097f2715181a9635a4e68a124246b9aa244866a5d4ef51535889fa284f784881a35134246b8ebc4292a182a4a3292645a6a0d70344d052363ac3))
(b 192
(k 0x2344ee0695a5e264b393985352a4478ee308f2459266f0ca49881548f62e9168903ca352624902478ba36916c3)
(b 71
(b 211
(k 0x1acf924d090f135912959f237aa43c51e43a3a8c8f2508db23d62d1)
(b 195
(k 0x1b66b2342c5a24696635c9c689524688ec056261c0c4696663952f9)
(k 0x24699544d10f18e99a709e682d8d09068bc64623ad1a1a7244a1261c0c4f64698a5ef9093ac602848b1c050955c9978986379437c880ac48724cc31aca981a273b)))
(b 203
(k 0x19aa94647923c284d66391d68966612a29f98e848da5fa268c9bcf90a135966248ba7cb0c2a51e3c892599f263854a04798483ba26796888e9e4bf2048f2a4f3254d6b1)
(b 214
(k 0x1c2a922cc72840b18ec8da2509665498e8f0c75083dd1d89a1280ac502348589ded13dca12a4c747a6a19)
(b 116
(k 0xbac65214050953423da232942a485d3c90254c1410936aa502619e618e6894cf3350374698e35a26202db44d2b68a731d)
(k 0x1c28ecfc2354249b0cd1224f94243c91e49c645487e49a3a5094580c9d35)))))))
(b 136
(b 187
(b 82
(k 0x143054d4e112f4baa2479a69aa0b0d1034b9424796b1d4443ad26508ea4091f3d)
(b 192
(k 0x49a0cb50378197e5a91e40d12b10b19ea02438dea9)
(k 0xeb03ca5c61279265fa844490647ac447ebe93a264250178aa43acb55890d47a0259844c35011bcf13848f54d442a33f405b68ca7a6093f89a3e07e37ac4975f84bcd4e123b113642c5b254c05e33b)))
(b 175
(b 203
(k 0x3c4932047d29c8f2841c55659b0ca914e478b65588c93cab35a5c0b67b1ac8e10cdb25c0f12ceeb1)
(b 82
(k 0x10944495c34a2acb190f943c940d66195c74185265093f4b888a4cfb3d)
(b 192
(k 0x8f54a2493166c31f43e86e5491e3c93f47cd6b10c20e8d63e86a97)
(k 0x58b44890b140aa4c30e1b2a521626935a3a970faa59b678b162bf3d3dd0d3c6468fa3a97a4e3e4b3424b4a5c3f1747b0975494258b46565b))))
(b 169
(k 0x14336d270eb929c286c4d2f058b64a980a2670a22405211cd513ad2f86cec89a32869069382c4a70125d1349e7682886ac52744dd72b)
(b 178
(b 193
(k 0x525e2b124d1d284a72cc26b8db5a7b1313d419523aa972b)
(k 0x2a29dcbcf13f42c6264497e24aafdf6564ede34b1673f65e91aa29e9e209754e2c13c962d8d73b23261912ab95d5c434754b89361893789d68e92b1d49da5cb3344eb2a5633f))
(b 166
(k 0x23c0f3255894254c04753840d12dd5d3f95ac6a18a2a4ab14763ea4c1459da2476a2ac9519d9324ed2313b3bc7ec61632b3f4bca029aaa33b47e7f0d)
(k 0x3aac4a94a42c61a8f444415ee5a91e8f8e29da328888f8ec9ca1))))))
(b 166
(b 82
(b 180
(k 0x13b0f951e06b78b38d9fa1d7694867f6d206c14bc4b96a419528da3e50d475153f23b5181cac57d2e8c90e29926a1aa2548fa2aca946d1357)
(k 0x40d5d4d54d2848f044c0eca90b84bf09dd952f4c60611f1f828f98c9faef09a50aa277aca256c3224ea75926257455456506e994e6071d))
(b 192
(k 0x236cf2c52f2a2438be938fa7c9df4503e9ed624386a4b9528302491e7d5890f2115381956549627592b97a365b8b8c0ca92e461256eb7ca4293)
(b 203
(b 100
(k 0x6f30cb11f45959586a5ca9)
(k 0x12f30c7d4d52746d234642c543688de93a32439522066892f1d07ca5e568fa3297c349b452321627b344978e9523e9f218658d147d2a4973e61a831018e826a5c7d30e1a5ca6b21))
(b 71
(k 0x3e52f47c275b67fa3f570b198a3aa8846c74ff47e870328e97a3eab92f55d356d9ff1b49c8282acd70daba42498fa848abb6e367f9f2163054bd390aba3ab25165f0d06ba2c76072b)
(b 214
(k 0x4ae02ef5153512b20d1e4990e4bc74a92c698a465667ea3a86a29f2564973e458aa6570d)
(k 0x2568fa4ed128a9aa3295a4e8348428b0d47435174b73c94223ad149d1e909724d0a2c346f34aa49ca1a5497293))))))
(b 142
(b 82
(k 0xf73bc65284fd1093cc750d0ea5aa224783af1a6190c1440db286a22508a14182fe8a975a830a5ceb19)
(b 190
(k 0x1352e4784baa4ea3ec15195448b4ec2a4d23094d4f551474c3479941b6523e882a88321d53b24816e0a869d47d308494745d09b0d16c2af0116ecf051f51eb1)
(b 91
(k 0x4fd3b2af2b3f495a32f910d61a5648d1f4ad623ec0c27b3b8ca2280a3a959fa89867c36a277a0b1b)
(b 208
(k 0xa13c90f353c489a1a8cbe45f276889de2645b82c9c58a32a88869b4a915186ac4a125c9a77a0b1b)
(k 0x77c0d0d0f72acb125e062a4b125e369396c8ca0a4c5014a4f74653d44505169678f297aaa82c360616d6325e3615b9ca1a9e9330315191c6cfd415272fd5cf9)))))
(b 169
(b 190
(k 0xacc947151c50dc3133fd234fd2712567aa31b232384b1594d948e0689d6c8daca2aaa3c34e14152f81849c64a91c54314c5ae0aa9c9dd72b27a75a1a69895db55f12e438e254d0dc293a473b)
(b 100
(k 0x13991c04ef4642c656848ff8c98654a5f0d13b48d3a84a56a5a320a958b3d2b50d4b466060f3094ac6175a2325)
(k 0x10330d651d48f4eceb21293a323890e832329596213182a036d21a70962829dc58a1280cad5345)))
(b 175
(b 100
(k 0x2a345595093bd0144471242aca5e678e30d0a255906145621cd3a3093325)
(b 188
(k 0x1754e45f544384924bc85250f243a4a309b22851a1b52e3a917450e1559428da0a45a4271)
(k 0x8f90c95234148d2844ae468f9450f64aef0998c9de98a7204e9990b843d82c4f65720c811cebe468e20bab1364971c4d30d)))
(k 0x2423aac448d571da4a2fa751125c1b22ea4a611d562439424ba0c4ea4a6c8ea86a2293)))))))),
(b 166
(b 141
(b 167
(b 164
(k 0x24b494ed03092acd26bb09f87aae9d97a4ec6495a4a829769c9fa13b574ce3297)
(k 0x14d13e3a93a49a1a1f4bb54a06c125ca14744354e4991b20d1923d4212f1d4352504d379863e8b9418e649c6d3a25e95a768dc352554b5c4b9332860612e67099c34b24ba2552bd))
(b 177
(k 0x5950a5d15404932a4869264c8871f4b9112931748b4f9524bb0420ca9225fe95a760a999a9d2b2fc93404fd1ce2e7daf4508ea4796a52525165454cd39041ad5b6b1af64fa667ecb52e81966ef)
(b 187
(k 0xe13dcb528e5496abd28c469fa519b71540c51966819770113b8796654840e3a972cc7324db6808a6a0aff4b51d434c34d4991bd0f4697ed7)
(b 122
(k 0x10d9d9b6d7404a193e7bbfc35e5697a7628e0260c0c26a51b5e3a86a5a4990f8aa024f952fd)
(k 0x1439996aff43d010697f92e2491e86a0a8a8d71d4872f5033f4892d4a336e5e69aa42a49f4adfe2a5013bca3454bd7e8d7494ef28c730975d9466b8e7392a606b3)))))
(b 176
(b 164
(b 102
(k 0x1b6b343c4ad1a9f89a2573f878af89adb2fe5a99c1c09b499fa4ef5276a6957146db2750329cb52fe8209adb2fd5f5865b1b)
(k 0x8f254b1584a1024a8b2cac461a3c7e5090e38a7c07325589371c44d4784d5350e83acc277274ad03a2a1a92892ac692f5))
(b 174
(k 0x2872d2845348d5888750a1af54943a86d8d28b1d56247a1a096b9e867543a1e50a7c0faa327435135621fc2be4e8753542b308da8546b9)
(b 184
(k 0x28428cb309696546a96d9727fc6c1433ea7cea5494307)
(b 159
(k 0x12d43d234ccaf29cbf2e51d13187887a66eb8ea6aa4bd44b4a106dcb52e54a924d35cbfbc836d532d4750e87875c3d2d474f523a969522db434dd239ab6d493ac6d25)
(b 149
(k 0x81acd0f4942568d59a1e9b8adc35494b45e61a96aa5256d97f1b0494b2b15e47d22ca130895ac543274af2ecea46d2b2ec9d2bd0ef5)
(k 0x12f1b2a42ff1b07021eb1436364d4b97221e7aa5ca308d95aa49f3a897176a927d0ec1))))))
(b 183
(b 167
(k 0x434aba76809d6bd086a4b5175aaeb2b044aa6270aae8793b46d0f8e97ee70573b93f5250749ca4c3cff2fd064c55713497515254fcbf4351e1ad1b4fc5963a4d4353aef)
(b 122
(k 0x17b0f25cc1274b545445d2f96a3a43cff709345496a70a3a8aa021f48b14e9724d7a7704d4b91e54a5a3e91d3a8a18aa022a5261063ba5c8924d7aa3)
(b 112
(k 0x1b6971252a9120d2a736e66bd06748ea2afa1e7d9fea2a2e7b92f86b048da4a7da468ba8a879c2e714d34dfe7da7715)
(b 107
(k 0x4543f254e12722f5013063a28e1a5a9c28ac6c2a2c1455fe15158a5a4497ac12d4a36da1b250bd46a1e759ce21ee728db65a8973bc8f3ae4a8b88b95c7f1de50a2ee72d60e77)
(b 102
(k 0x1425e96a6da1f3b4acc50419dc4d6da3262a1eef3043fd0f36cbf5e86dd450d494ff51cf7608535b6eb2fdce494a688cdd676db234bf2d5030a36dcb5df1b)
(k 0x25aa727487284c123697c54c53846d95e2ea626286293542ef))))))
(b 190
(b 149
(b 122
(k 0x579267d28c77275352a42f5031de1a87a6a7baca26a5cfd)
(b 112
(k 0x3d4ff4551b40d0f0bb7aa1e4ea363acf5a192d435b6773f417a973dd2d386b21d4bda091e8a83d6cb0d4b5155d96269)
(k 0x92a3c751744d2f4872bc710a69a471185262e89a2490eb31265e8b68180ee599dc35037aa1e276a691ea0c350f3f5353863697)))
(b 174
(k 0x2c493284535265e94243a7c24d1e438ba50acd3910e869424991ef510d16cfa269428e9ea9a97ab9)
(b 184
(k 0xdb1175ec1cb9434a1474fd)
(b 124
(b 171
k0
(k 0x45e730306992972ff0ff819d6f512e5490a4f841bd52f4b51727cee57c1c2860e21d6649a4a20e891a487548f54ec469ea53c6cdb14e8e9b692a7d2e1426116ca336d034641d53e2d8c69aa5d7347))
(k 0x3fcdb10e8b9525cc1c87a0e8b9fe09775c352b27dea23b791d4435ea70a5aa6a3a778d881c74eb22f0736d0d21ab19fe8dbd666c1)))))
(b 78
(b 124
(k 0xb392a722aa2a7ba5a9321e41a667ba065a9463a892bd48919d269f1ee3d50f6ba065196a96843e36fd3d68e1ea9f206bb36c6341ce199a5c1ec834b90e1eb3343d4735d1aa9)
(b 149
(k 0x1654b9628795ef540cfd4b449a4a46d2d5961a7ba06b34547ea1e8a87524c8d2b28723ca0c561aa9)
(k 0x29a51a5a3a91a58c042a60e80a367ead4406fa8a9527b87d405623a8ff43dc240cb33d4db4563a1670745d1b36e5ac1)))
(b 149
(k 0xdb14375ae5092ed030c17b84bbae1a8a9424ea06a9047c3d764e9b68da5681853cecbb304af2765da751b40e1af5)
(b 129
(k 0xa93153359ab64250d36e36eb234546c6a1a6641c1c5ca565dc0c4cd3a5994e54af6818a61530d40cef405765ea562071d43636f5)
(b 119
(k 0x850a92e66695c1d03)
(k 0x2ee662eaccf5124a692e41cf52ee6620eada5681bd4eb2bbbc27cf52cc9712f032eca92b84ba0caf27c1530d838de6da9c18e765793eb31437aaee66bd0b38d97295884acdd654899aee06a3)))))))))
(b 175
(b 130
(b 167
(k 0x10e256a147d9e83bbc56c8d4cc9767a5e8faf4db13a1431d4353b3bcb125d2b6795ed7)
(k 0x23b1f4bd0f10d40816daf132362283a024fbad0533c11a75c4d0f8893e8fa726ca0e0e71f2c4af0ae9f4049d2856e04b46a8507264812c49d4959eef))
(b 167
(b 141
(k 0x433d932971cc8915b3d91a44952b11624b912468ce8f8e24390a086ada246747d5239906bb)
(b 134
(k 0xdb4993eb1224af2651f0894b8e65491ab30892cc7747d2e1c31724d1f4f95ebb)
(k 0x87aec83284930b370a1e41a5c4f90a959823d8bda8f0f4dcc147d772f085448d2499324f83da4c9f23562508b120d19224e105759a7d2e27c9724c43d1986959709a6694757721)))
(b 164
(k 0x205110bb499924090eb310e589129f284258c68f93e41d1d4951143e2623ebb3f50f0793b90244acd922be97c750f49443cb22491a40c45511fa59a3a9691a20cfd83a3e92ce59e97)
(b 161
(b 117
(k 0x11b24ca31cc25c6931cbcbb03fc34e135c9f319465da2239c849907d4c90e468e654946c9)
(k 0x8d28ca920c872ec8122c932c4c926425e574190a10307318d77e9115d851c6d073edb69713d5d8ee6d9729f))
(k 0xce968ee9702ca2d464a52e40953250973f4a327e5e839a65ca4a24b194bd090d7224b9549425196664ce5fe27c972e5257d82a64e892c4176ff46902971fa4b972a348622e1)))))
(b 181
(b 167
(b 124
(k 0x14341d2935cef4dcfd47c47cf72b95f1339c3d9ee469628f92ecf)
(k 0x10f05106899ce8f8e65d95ed7444f709fbf5324692e09fac4f68dd1488a351f5097614982a72cf4643f39c6f2dd3e11e50b9cbb5794eef))
(b 152
(k 0x8f25d2f3fcf72227f9ee1ec59214832548f54423db6af27ca7047b6d5e7e9263f51f5193e53cb5deb71a521)
(b 107
(k 0x5ea9c5b8508fecf47cbd2060e8dbbca3097889d647a26838d23bca71256e47d2d12f1b08158c943fc460ae7)
(k 0x7f0af8990662a0a33cd73f50588a4aef0799ea3e23696a85ce3a9b66b9fa1aecf2352d25b0513b50a5662a0b074943ca5a0f250c4ca73baaa25a5f94ea382c6dde97))))
(k 0x3dc20e974051f39ceeeb414cf3f4b716e8292e8ea1a498ea33c20e3a89a1a5d9269d39d2b3f4af6b8970977bb3caf27d7af5))))⟩,
⟨(b 167
(b 176
(b 112
(k 0x8f2341d50e8909ab1464a1)
(b 116
(b 97
(k 0x2ac441bd11408b622a8a508c2459045d06f3a91e4581bd5e4fa8a49409667e9422e9641e442408ba379949f91e2ecaf3c91615e790c2a12c97e350f222690a3cba27e8f286224d)
(k 0x26485204952240c26b508f232a124c850c852743c8b25420d3b43ce75093b3f424b27b2bc4aa8a1baea3085263e99a568ea5259459123b8af06b248ea30a5259175029f))
(b 108
(k 0x9d8de7b235195d54d2bd111e6a289f9eeea10e3523e9a0b33f2666b2bc43136223cc6b52513254e2c3)
(b 98
(k 0x23465224612bc5911471134c30833f64e5d93e57837a7ca727586ef0594f96606a9f0de6514c591151a093754449ae1)
(k 0x1854e4693a618de225192326115cc34fa2c0ca61598ea092af1ed3a1125d06a2eaec994f92a87)))))
(b 134
(b 186
(k 0x43abc1a8924591152a9a58a34092af5981954b3949c37c3c8b46bbcbd08d529324195e4f89d27d4d43820d3e354597b1d037a3c8b1ac94a9)
(b 116
(k 0x5d5028891694964a509bc1d0f88bbca94240d4a994a7aa8a1e90bdc2ea59249164c94a2649d1065da34af9b82c91a812148b2ce1f1d)
(b 123
(k 0x235d2ff4444994b1d126fd49492bac9f0714994a2aa872048d4fc3c90832c44351352947a7292a3a10eb35297ae1)
(k 0x1ed16a53f4930e1928de879667ea9ca92743dcca3c916939fa54525444bd35c53c9dc289))))
(b 120
(k 0x49c241bcea618ca43cfd2cd62f72851924e8882cc3d2b4f51347d3124d629295e5d90f2bced47d274ccc38cbbc449763a986508754e632e9)
(b 183
(b 81
(k 0x3ba94b12846b1c443d4e5098a8d27423469878d68fa7c28e9f87a5e83a6eaf9ce33a3eaf)
(b 202
(k 0x10f1268e93a50b0ce149c304bd7fa3e6ba240f2813f52624ce12bc69438792a49f5eaec234ae2d9264195e3c87b16cd61427b3849ab1)
(b 70
(k 0x24a44c9c77a3a88a4a4fb0c4993e409124692a57a3e2e90e4eaec2053e5089a0aea1134ba2d89fb8622b1)
(k 0x1df273fd2f0a1419765294e3993e15d5f0f0f38e9de9e95288a4b3f0d71dc8393a12748e9a595e152979dc176e193b5c9f2bcff0715393e5096254cfc5b65))))
(b 190
(b 78
(k 0x474e127c75071135c232a4a8f01a9c8e288a4c43dc28ca6aa9)
(b 85
(k 0x1c527553cc87284a911f190bb4a50e274b31bca12a51e40b841bd3a5090a598ca0ae35a8a5e9245d408af4792620552b1)
(k 0x70a74712641953a57a3c2ed661e9e6931d43cd86a108723d7640aa4222951247b408594792630952b1)))
(b 197
(b 78
(k 0x272f71d4bd24d3d3cd010b349916528c27097b252a41528d7097b190354e92a608c23c9664097a2cc9f224612bc71498329bcbb4e4932254b1d)
(b 129
(k 0x59443d768c8de29a568d176bd3a459)
(k 0x1094652507327d3a428e22595217a610cc4b598aa9fef7495195dccc2bdb6d7272579d25da071f01ee8f7b4ee0e2589fa74c520cedada9621281ac65618b4fc3d7657)))
(k 0xe4caa524c1944d528da3a93e5e94249c4423dc23087fc75254450947d760af37a1c65424e98c837874652548f215625e92408158c45c2928b347d253a4bd8ca12a9)))))))
(b 117
(b 197
(b 81
(k 0xa1abc571ccb1840a7c8d1e6af99a1e74946a9857c04e9a5bfd1735c3ddd283849b5c77808a38782f35d1aed0e65291e5093e498c6449ae5e91afd)
(b 70
(k 0x385768f27cbd12d2ecd293414b7284339422d93a4f912206a10e187a5a829d2449951e5b8e91a526a3077384f7478f244827dc27bb24771845b40926b1)
(b 48
(b 95
(k 0x4d1c4a33a4b1146932a4475fe83a5a579e66d9fb7b05d52926388af4d50e54ce434902bd)
(k 0x7b2742bd2d2351e4992d2bcd72350e5eaec0ef2d479020ee611e45718c814697a4fac40d23b8d51e3c8e216e7b27c731dd0ea3))
(k 0xca8f0bb3ba34bd28c9521c9f3a43b91a5497a7490e732bc2951a0f29321e7f9fa875da6a11a7909f17a056217a81304931c40cb1910a1ca94483c994a11c41dc6a748d287069748ca3ca4d4739))))
(b 176
(k 0x50d4e77b8453656a5a3e9aa3293976eb22e429423c8b7284e234bf43bc308bb2d2bd1e408de5bc94872c696895bf48d938fd8c8165332b2049f234fd5895f07)
(b 120
(k 0x1174391339495113acf718471114268e207aa341d0e88bbc5514643a0e8891e30a843f65a7b9de74a2247c44bb4fd425469304d24c659694a358c2b1)
(b 134
(b 177
(k 0x8e984969de5e8874e48f70a241751e348f292a728e8779bd1d4397b192a43991a23a592f4f740952b1)
(k 0x3b4b1295150ca0e99baed0e38a425ebfc2f4b1408f225aef384e94d46943bf4a90a92f60725424224ca778e224e44976651351e2ea5eb84655895311))
(b 190
(k 0x24e0281a72eb41d294440817bd04599cbfc2a493a0830a4c819290e474eb163174a60e1d7093fe227714d23d1125489328a95ea3a2243fe72bb11488a8d511852669)
(k 0x8ea048745ca9455014a4819ee76a1e77c941472575a1e8b90f769df11))))))
(b 112
(b 176
(k 0x214892341151a8794e329b650a3ce921c11f0f2e8ca3193a388ea7e94e749b64394283d3c8116240a7a7494323)
(b 197
(k 0x852253f1077b9d6769fa734245190a578f7424bd2bd76769427ec3c1c8ba44834bfd76769fa50a3420e16ac5ee75a12769fa91a04db23e0f6ff0d2fd1d4a151a4687a6a84a32e9)
(k 0x70c4c8949cc93dc102f73b992b11fa0bb50dfe909dc8909ca9c817fc4cfd70993114d4389ee839ce769e6408bb28cf7348f764c94e9)))
(b 107
(b 177
(b 116
(b 85
(k 0x30a8411a492c97a750b2308ba2ba7281)
(k 0x2041ce49459422233f4096435075878e64a926254611052c9ee8b1b43bcb2932badc8d0f6458a2308ba52843d2a46964ea44890a3aa8a529c964f724d02c9))
(k 0x57a5a691dcb72f420c8f14c6f1a83795c4118471459121748943855184b725487415421bc895ec642a97a40811b2d50d851f154813b840a8455828a712d509de2a95d6ec3))
(b 192
(k 0x1765d1bc6a969868f474552f48110f70a5a7792d5b8ef649033257a61a2c2ec77819ce6d8eb5b9867699293)
(b 176
(k 0x36cb2753bca11fa29a1e50a6680ac489464bb30ca70c35094e46a5a348a31bc151c48d3aa3c5083794cc30db43ca6b1a8a59588e281)
(k 0xe1405033b43865e499128aa32fd39c45e268f9b61ee1e5d870bfd2d739dc17ae17f9de08b9ac3c24e5ab129d19225fac9077c3dfa539b69a858c04db05936eea3492644a2e53bf65ab7))))
(b 177
(b 176
(k 0x1c2fd30916a70c340abc6f07f40a32a104096eb60a64c9ec63958de0de9d28481579fab1)
(b 134
(k 0xaf2948124c8b3fceb3dc2051d4b4eb386561de9d5786f205dab1)
(k 0x4ccb51de7babc8906f4e9c2693045390e408ea5ea567e95e225260b6c35087ba045d2843851e2e9dcfd58c8458831ac4c328656274b119ca12250637877954f71bc7b8de7fca48957a2f13)))
(k 0x5db253d4d51910553d0c2ec6f57c4c2c5b664a325dbbd01105619b641a26ad98a0433ba156241576eb0de609624ea4297bb427f0543d4e89962fd)))))),
(b 132
(b 178
(b 200
(k 0x40892a90755892e7d0d4256a94b475699134bcc9459c4186923691287)
(k 0x979fd2324c89069c552e58a9a97a269e8a6a5eb121c714465b5f0979190e459623e89769d440cb4d43d234953d14d2da4a9da1e9325cc21a71537475124e23ad2f3652524d0f19))
(b 196
(b 112
(k 0x225133e50f494204fe2d913112c416cfa26a2a23d0e6492638c340fa7f2c5353949e4790e4991301)
(b 100
(k 0x1c5ca731fc7d1a48107e0b69d5da4e389ba379921664d40483325ca7921e8c9fa6e92f47d23534bb3260244d4132559869841c4963a96689)
(k 0xb523ca325e47906698499a93a23cb32768288858a04b929c50e2264a028f276427d284464f23a91687a4a908e28a96e889111951f3f50f3e471478d240b7411ea32cca12d489afa9287)))
(b 184
(b 88
(k 0x3dd1c5965e8ba763f97e779b209da1913034346944e83251193c91e5f9128f8ea41952714442fd3a3f95288881d0c3f13a7b29d1f0f1214ae22286a74be068ca268f9411a68944d35549065b)
(k 0x48d662265e5aa87031417fa4688a1a89c6cfd43c246618c942438b54b9528d05aa5ce288a864e97648d52f9))
(b 154
(k 0x26a92c3c1bcb19aaa291c05173fd03485111255194d52d534bd438c96289a42f9)
(b 164
k0
(b 190
(k 0x21b5f21a4693a7ca4d3513525cb146aa492a1e479b214380cd423d630d9d88ca76d94951751d234be0621b41496227d)
(k 0x50603253253d44488a822865b2831375992819130d1d45a5358088da8ac95a48f4f47121d5d3e61aa9)))))))
(b 152
(b 178
(k 0xa124c91a729aa5ea3830ac63e7ea341c516588fa438a6bf2467ea3f0f119499fa9a95250a9c29d033dd19498ea54849952c98687d4d65a2523ac8c892d5632b)
(b 196
(b 100
(k 0x10e7b15cb9224a91c443d52389cc4356239a0640ca944b6c154d22096223e9d2bcc23a95238a340fcf73c8730acf73891a41952a7)
(b 94
(k 0x28cb33944355e598564c97e5a9ee44d7c8d)
(k 0xc925516650b147916208f238b34b948415e572e62a1585cabc9d2fd062090323d0f2e4b12870d909f4f72dc21a755c8ca7b90d0647516cb121a90a7a8a9ef0f349121130d194e2a9)))
(b 184
(b 76
(k 0x17d908ea0aa4d515259b574504eaa493a43aa247a2c4ad1947ce2a12a428e71508fa1c5529caa33d)
(b 181
(k 0x9ed5d0d2bd2f3e40fb11538ea1f30d5493b4347c5093a8f9528d)
(b 202
(k 0x81df5193bc1cd26549d47c9530d4f472946a1)
(k 0x4340755796a54a36472b634fd103a1a468c9fa3f50d3e656a70714b8923e90ebf0b57c99a7eae68c94e2af194a6060b32a52650a1ba30ea5092646db))))
(b 190
(k 0xca54a833d5342330343efa7ba4c46986498fab115150c4d2a4e51c4c31f47a2569ca4e32235630d)
(b 136
(k 0x29687a07191424b92711151479623492a9a8aa548ea9c91b2350e0a6b125ca906158a34a79e8a750df30d)
(k 0x892ed1f394b11d65da3e64c345197658bdc54696a699286c6405187a8264c3465394b19caa487a068f84792eef24e22728af46d392fc266370f8c84b95e4d24c7d3e61ac3))))))
(b 122
(b 100
(b 71
(k 0x14640c0c40e2a07ea32365a2361a929027b92c8f94283102519d47286a204a69c9468d8f603936984792051a9d10238946289e6a9)
(k 0x1534e8869852f818ea7b9523704d1d6721a680a864b0ec8130bac14c611c62a908fa8692e549ee6d0a120c21469023d8ea578810e47b549327f))
(b 112
(k 0x51a84f70406a6919d5e20fe2d902753e9cb2d4943965a38a7216c551b4fa79a430d)
(k 0x9797a848f4d41b48b728c23a946909c440c1d62aa9e43431d51b47d574461a12f819e6a713caf77818ceaa30772a9063f91ea701850655908813a91e77abe5a7d)))
(b 117
(b 192
(b 116
(k 0x80a3696a133b1027f83ea74490d4651460269d4c54e029911718c964e876408184968d36c308db0149c8c8086e3f8205272d9d9e68483791c0c2a502498760a2a9424ca89)
(b 100
(k 0xa70dc57224871ec7d144711948112e3d89612c3b20646449fc12db654a120dc895393a2a51a6d)
(k 0x7d2a49721c8a90e8489739489549ba669a64095403a5d37471478f3438b7246969e68f3ac833ebbc0c2eb43828a24a349d52778af48c7d30c374a2f90434493291cb51e65)))
(b 82
(k 0x4492e40cf48f2dc350fe06d25c467a6e9d65b87f225ee930893290e479ee5b8699fcf7185272d12d88a2a819ee444b740c44bdc839cbbc2a48f6d8e640840a24951fca71ce730d)
(b 115
(k 0x12f3be72a6a1a87096994fea9091c447f3c9121295293083194891f457779527ba1a8f)
(b 203
(k 0x4a9623ece47f25a21279081969fc6d9ca230334c36952479463083de5a2ece44e89f1b58886aa4fa7b1cc2744f8d9a610c4f1ce72991093c87d3fa2230a5a3991ea7)
(k 0xd230a4c7bac50d048e2a6d49a1af9049c56730906a4b88346d26438faa18ca06d49a5c05204872767351)))))
(b 112
(b 187
(b 180
(k 0xeb4d41f2269196a43a348f4042793a3b912730da279128b90e4792681)
(b 192
(k 0x504d3424b139487162a1a4696a4e72c04f3)
(b 184
(k 0x13d2d48906544abc8f1e22db2f554a1809a64be562247d34d3b9e96d13)
(k 0x3c4e2809628492f3d3cc05b3abc4c94f62279827a1eb11cd232744aabc932242ed43a99cabd9261951229b5f3cccf5d53d485e29596e032d))))
(b 197
(b 196
(k 0x69b947d1c4b12d4a18fa89010172a049e4b58840502b12da2a1030144d4c0ca34a04af588ee06f34a4c8139871195122b0ca2a892389423a8fa0acee499121eeb139415454f1125027f)
(b 184
(k 0x1f3411f4d31237c9ca3e994f34241b8b63f9123e8e6750e24b9e6a107cc94da4495e79a1293)
(k 0x2bd1140cf343ce54a4f94249191a8495e1a8849247f234af3a85b2bcf3425264e4f9374f30b63bab24ba344926a79c2562f71f48092350d4d4f5f2818fa79a122130125c6923d414a4e53cd6325)))
(b 192
(b 116
(k 0xacce5293950d59494c252111a84a967c8d390a5a123b1ce5214b4d247c04f3)
(k 0x23cee6925c504d26d27a349ca4b95448d76449461f2891bc7d23e8625b0172a12651e67c8de3f9125797684a5a7594639810341a1be48d1a5ca93))
(b 196
(k 0x449c4106028996cc90ee49902649122b23c3c4f6ab91e389120b6931947d1248f0923e9c6867f)
(k 0x50df2468ab91b415b4ea3d846a5d4315032c269aa0b1ab69f20da971cc8949bdc45686388f611a1e554fa554d3334654687f2248f1f55f3d057a4e7290a462359b0d)))))
(b 102
(b 187
(k 0x125436a6eb445234ec248669424f1ddd640a22479ec369d65f90647a64588d320656bd84e47ceb20d7e7891a5b22443586469a6799de21a871c51f1bcf33f57eb5)
(k 0xeac329c0966d53a4cb51de8a96a9099a8d0368ac24c965b2fc8f539f45092f3ae7a8797e64a4b09))
(k 0x57cb4aa389de8b0fea110f1cc5b348fe4e4a743c21494dd04b3eabd091c4f293)))))))⟩⟩,
⟨⟨(b 64
(b 142
(b 108
(k 0x13b1b40d1549d2d051c76224b535808589eddeeb3a4f509a99c973d50e40883a5cfe163574b4d71bd113d851bbceb47cf51de7ac3c55e2a74bfcd741b9c23c6f1ccea518fef1)
(b 102
(k 0x63c54293c68258bbcf74b51d3f4f312d43cc7779f6e70ef96a726394f47cb13f4cd8ea329abac23af37396af5)
(b 105
(k 0x3298eeb3d428ceb8e9ae789ea418fa4758e46846bbcfb3cce73d4f158c7c3d51d739e26f23a759e27a9694b541475de6698e811630d)
(k 0x25af10c78f91e7e8c644a8cb91bc8d2c43bd828e9064687bb5d11474fb3d4eb40a950d))))
(b 102
(b 166
(b 164
(k 0x1516dc55413f4eb475191b7070dba0ab28cc6c39e7ea4bd52d)
(k 0xeb63c7c31d1f789d67f91a47412fa89662a96b1c6f4e507435b6475eab50b98ea5a8691f4754540d0d3b5174b4b28a0d461a7dbacff63a0e25e9d475eac108fbed8e8e91f7a9d6e7))
(b 136
(k 0x545eb0d3952d3c51d454f723ae70eb869e2819628e9c27bb5ca3)
(k 0x35d0f28cb5454e736cf5050636a8a4c8786a6a709de21aeb41d113d58610777c3d114e51734d2f968d743cdb23277a3e6ba5ec74b463b4e2aed)))
(b 132
(b 108
(k 0x282e53ed194850d444ef0fe308699850e46bcc8ca528aa0273946e9)
(b 100
(k 0x44b747f34c8319c475ba21a6d3c47319d828a84e4f30d374f16ba744465a799d2a3)
(k 0x7f19c4f18c892c46e8f66b9721d2f140a6436850caf8e9e5ba329da30a1a40a428a8fa2ecf1464ed4b5070eb13ba50d0616d85dc750d75bcd0e9d)))
(b 122
(k 0x3bc0c2a11d5ae389472d4d4e11f450a3a499de6d9c2739ea3ebcc1e299409261e270a04610eb96b053a518485e2b53fceb43d010fe41a8d42e9)
(b 109
k0
(b 167
(k 0x50ad4ef37427a75669c2748ce86843c74b13050d4e9de4c89d5851149873ba4f3404ef509eca5058a3d829089d79926749de232ef3dd354744e63a888ba9aac4e16e9428d)
(k 0x873ac43ad47f304498d72bca512160ac5da75a064094311)))))))
(b 85
(b 167
(b 119
(k 0x19af125447dda0c2439edba68a7483)
(b 129
(k 0x4bbb4753740ed7591ecd3d87691acd6ea3668a943751e4391aaf0dd789268fa1a9781ba1aeb87875d0c5319c372551749dda9d)
(b 159
(k 0xa52bcc7037c5d3e3d8834b8879ba7b3453a6111d23c937981be3b3f2bdba0de8f749d423cde7d9d64b96320d3e87)
(k 0x1bdda579e25db741bdba6199a688964ba1c76a3e22c9d2343da7c4fdb678ac4bb6e92e57))))
(b 142
(b 161
(k 0x3c502e73bc7f35d1f30412d169c8c64ba8cb51ae35c874c4572d496739de1ca9e2c4c7494ef474a193f0f46e3e1942d99a752d5029d)
(k 0x6e9642ea8ccd1bd1f1e223f0f49dde9c99a7d8de55c9f374cd8b887bbcb108798c749731dfee7434849ee51a027886f28c47e1b0f40cdd4b5ded7))
(b 132
(b 163
(b 180
(k 0xeb51a4c8f3ecef27cb11fc3be8e9aa2e87444b5)
(k 0x1de870ef44606c59ae5a9f681092a6aeb60a2293a5e788fe09aa1cb69d6bd0c445badb0f343a423892628cef304b539c2b2269e212eb45d119c843c85cb1f))
(k 0x87a025aa74f13bcff39cdb04bb6d1f7393a7896a7f84392ec115c752c49f39c4392ea32d5d6f335c749de6b84fac423d82a324dd605758c446d254a324de2dd))
(b 122
(k 0x9d75ba5152d5013bcff35c28d265a8971c4f31f475ba58278bb4db)
(k 0x754e9623fbb425b79769d6dd30c0ea51a4cef76805b43b5d3aed30c25a8cd38da5c7108728e3e25cdd28dd6818fe25add7883ac45b642420687409a66d9bb253a4a31d5ce9f)))))
(b 78
(b 154
(b 132
(k 0x952244b50e4991222321789069f2d4398c63f92a41912739d247d26a3)
(k 0x1198e9c24986bcb5033fceb46c44194f641846b6c7b1bd5e5a855194931d5114e81bd163ac7447dda9c9e2e127292a4d3ef528c1e311969ea4081771f73a3e3ad1))
(b 109
(k 0x5725c24e2229a97b9511969f60978fbace779b1cb909f75972e93343edce6b84f95cc74045d3f5d674a1ad1)
(b 149
(k 0x272cd88bb4871c52543cc340cb9058c05d64bb44c7)
(b 159
(k 0x10196bb4cd09fc74932bdea83a5a09321e3e9f254af63bcc4097263ba425d2579a4e66a5a789fe879d2d1)
(b 129
(b 163
(k 0x75cb4e92bc953d4db1d29e9ee96c3d1725af11ea1ea8d27c8e968f53ccf74b4ce4a9e31f)
(k 0x3ccb52747d2c4a52049333447dea8ea06969e613e8724dd2f109f4748d2bcf523c954b5e680a1e3add2db))
(k 0x4b58e74bb4f336d3e8734418f333acf179a066689d0fb43a5a97194b1335dab5))))))
(b 149
(b 142
(k 0x1325190e40bbceb3c41950e4b99a589fe379ce78a74519de959fe37a2a31de2a1)
(b 102
(k 0x14243c24455b669a1246a4c3850f36e3646b0c1da789d46128e3646b347d)
(k 0x42499224a34391e1ca50984a3444751ed26588932124d51d3fcef444b22c51a9d6e8fac7011ae530a74db1ed264c8fab930ccd)))
(b 165
(b 109
(k 0x1a27d9df0f3952f4749f1bcff4444b8ea478fa2e8f323c711fd42c7)
(b 119
(k 0xe902cbb4f346c534e8fe388f3374874cb1c2ca426188736d1576a5ccd)
(b 129
(k 0xf54c90ed131c05958b758e5c9da3d99a9d1c43a50e688de3d91e3e8e21c4871f481968e576a7c969e63ea2a43cc768a1297)
(k 0x998795d1f1fc15d3a528f54f9123d9263fb74508a614add0ed83a2268a84f6448f53446f15d3a1d4533b45721d3ee7))))
(b 153
(k 0x455e6b5334e91e6c108d809e6dd09727de69099a3d5ba60a2a8dc7c4cd0e4b926669d218f3924d116ea36ff075c1dce09d2cc1ce946c8d2bd3347d0e1069f609bb0f)
(b 161
(b 109
(k 0x63976872e493095a0cc6a10d143cae21a8fbcd8e97019d0ea123da2498499cc756392e9d)
(b 105
(k 0x24c570938c92e619d44692e2bad425cb232b04688878aebb3953e1b8f619d0f184e5434ff2d5336382b9b4814b4933352e87)
(k 0x21c8310eb39ce3a8fa8188199d829f1fc8d2651f2d440ced3bce718d1f4f8815a8fe46a5c3f9dea79fe3a868c3dce5aa3ea1)))
(b 159
(k 0x4252d76840d8ea15193a74c1c41e5a13e50a0ca3819a27a9ba1ca9f25cb93453b0f21e7d8a363a72699ca18efb34d3e88813a0deb1f1ba11d43e2a9d4ada23e81d4a168a75d223ad131e06ff)
(b 189
(k 0x72b1cb94d52911563a4aafbed2f242849bb1134c338deb38ae162dd2353af5)
(k 0x8aa223a52d77c1c394ef50a4ea334c2856a7291151cbcfb3d425dde17886bbcae3f9423bd46206e559d43274fb1436e93a86bd5830f)))))))))),
(b 119
(b 169
(b 109
(k 0x152e51061524399cc64e912a9bec23e768895258973050c64a906c9bfc25b119d9fa819fe74a02928a5ca419d165090a4793a44cee2ad9)
(b 91
(k 0x4b8fc6f2bdfe14cc70639da0a7989eafa5d2b430ffa5858a848b15f8a9fe749e65ea5e86672144b505339ca6c84e4284ed0ad9416be5586e91c1c4ad0a8f92a6c9fe28aa93760af5)
(b 163
(k 0x896c97283a542a5128393a455b267)
(b 154
(k 0x11258aa4c7)
(b 82
(k 0xc64495243942674acaf0dc911127e8ce83863a5ca1364c62a4f557a1427715318d972a4e88a322795e7aa0e4488cd443ee7691c5505324a695)
(k 0x1d52e5097a45964365054b9ea8c91272a1c12e634293a44a56579ea299224d))))))
(b 163
(k 0x24a7dc4d113642c52a5e9d2c9)
(b 154
(k 0x49d230141d032a4c90878ca6a58952474914458e64bfc58c142564e7f80b3053dac4852752530cc99f912f5)
(b 160
(k 0x107134bc1c276a38199248a02918af52c8383b6412e834899289986a1a0e44d46ff0b2519068e8592048f5c9520c926906a0a5c952a48f08347a8d8f05)
(b 166
(k 0x10140d1f23e23aa381a2a579fa919eaab13f4892a448ce04bb1df6afcfc474679fbd4eb41925474eb51c4c23f5749507969727a8a34ac8f2c403f959652e832467e1bd5f05)
(k 0x1458cbd55747d1144ca3246abad6899b22840df57a0c4d23097a0b1e5492a579869f93a51d2dfe7ec540634bc55fe5184baaed128c8355a221157f96275b452d47511489cb0332505))))))
(b 95
(b 173
(b 169
(k 0x1333748a9a23ed521439dc5501445b25c99494a221b33b56c3eebb438aa3282972999d42771571871a8715549721519da731540531445b2931a2619ba66a0ab1)
(k 0x1d31323a88b8c226dd8e99a549863b923330d16e8832ace94f4cd2dcfdab8a1bf4af4f56b48cb7c4d3371c550506ec7682499624451d4556e66a324951d244af8988ab8cd9334a94667a31e0b03))
(b 167
(b 157
(k 0x1630147cfd3ed110afbce267e9268d99b1d)
(k 0x23a914f423a85b7a0e7eb751f44d0530c2be268e95682bcc415e64aafe8f882aa51f6699261c6c46d0544457d7cd9428b157c833652a3394d2c53d3663ef9))
(b 191
(b 157
(k 0x419db5189bccfd364e90b5d462a88962929d2959faf91155b857e77157caae999927e841c1d1555d3d969dafb)
(k 0xc779c1458c6d274ccdd3b4f9041552f3ab87699df299a0f1f34468843a0df2359d2325053e636192972451b3bcb9769ba95))
(b 113
(b 157
(k 0x81a3efb444830afcb60612d549d4dd24c1c5b24995288c0cf33192d3e41167196bece9404f341cec6c8d68eaa699a0e579d27ca8e0eaa924e22fd)
(k 0x1070734441d068fbcd113f496952159a24b972f937455d0a14f1fced463b8f703))
(k 0xb28ec14ef49ce9324e3444fb03baa592489d28d9deed374d111196a2a4f4d141c930e38acb5f62a60af9)))))
(b 113
(b 91
(b 167
(k 0x47d5ef34e4d115ee32f4c33fc2f64a8cbe4e5)
(b 203
(b 157
(k 0x81cb4d11bce91ac871b27c850becd931cb12c94a0ea509245b1e46131a8cc3)
(k 0x6f02cbcd8e22c61245a2b13fcd9142c308a8d6f34b4616390e10ed9749865e9ba44cdd3fd15444d93e4135e6fb475a2a3))
(k 0x30a2c932a4bd1f68391d81b44d91153a5b2838282c38aa842846351c74af4ac3e64ab16888ea8cb12bd1571bfc38e968c868bccdd2a4e324d627298723)))
(b 115
(k 0x54bcd0338c93374e511d345627190e499526c9caff30c1bae32a4d94454324cde3744d24d62619ca4ad4c24cf98f9c688899c75056e92af5)
(k 0x49d2cc2673fcc697374850319d5d27990f1bca330c2b374455fe799f6d1ab838a546f30c4f28cf64cdea12696856971ec16e726c856358f6a32c4e5819f291)))
(b 101
(b 115
(k 0x54be4e9374e30d9465f2669ba334f338c932f4dd589caf5)
(b 99
(b 167
(k 0x25c49cee95bcc7d274a5b74e511f66a562793a1d9baf9)
(b 187
(k 0x79bad0528ce50a379a2a3e97ab389e4e9d24159a689db3b)
(k 0x31ced526cbe4e9374b91f67e9fe89aa676a1e1e668c9ce9374ed91843da2ff08f9d8964e9baf93ccebb594c1daa943ca63452e3cd626e946669ca7b)))
(b 167
(k 0xd15b9d4dd334872f42f636689dc3ce0a6c9ba4397af9)
(b 203
(k 0x4144ebe47d03aac4a37c9bac73a413a43c14ef8d88ec6dd264a4e5e882c6d111d4532f4f303f3b93b077c9da97051c55077c9d68db44589ba096bedf29723ab13a90e359153fd46e3)
(k 0x8dbccdd41c3cd2f053949ca0ead8e943cf9bd9c61c6e93e656ff21e152c946c324f9a5a3671decb73187fbe505345111f6a1abee395907344a946ce31ec5315271a36c92dd3b23)))))
(b 161
(b 99
(k 0x1012f4b93d42c4f6dd28c82a9a5ca729288290dea54946f306529d19284863e9521f6a14b99a0fc5346c18d0a87a0624ef546cee4358946d1)
(b 91
(b 77
(k 0x1033451b081aa51b519fe878aba1f7b59d031039dd7da3133d405950a8da2b727e02c9363697798d67a8fa6ec14c9)
(k 0x13b44d113643bbd51b394c90d125c695894e649520d158d0cc725d1114c6e96f07082cfdbaf5097829a31b3b90ca3014ceea1274f247926528862a9ea146f34b9ca8298e5b))
(k 0x14625ca38199cff214fd49d0f11379a7e81a0b1b)))
(b 167
(b 99
(k 0x68ac63f2b27444d1b9f847bcc9d2bcc38f9fe31dba4f)
(b 115
(k 0xdf1f20c9d0778c986689c68f)
(b 91
(k 0x1dc3e5feafaae93cac7c9c67f9ba9d46c6e889a0b3f16d2b509925b871a5d3a5393c162e389a363b9925e895c7d7f59ce357df21bab7079985629a9f672c4c439bb053244960e8fa0a6ebe67e67)
(k 0x23dfe3e53f49cfd3394c33c6ce3))))
(b 115
k0
(b 77
(k 0x15745503374e33e423a97749f28a9bb4b43c6888ab458fa5a564ae1e43d157189d96ed1364c90b189b8d059f913455254444752ed1414d9818a94fd7f3444b962e34adf283)
(k 0x364530abba4dda993a3d858b44a381a44e34ac838e940cf94acc96c9ba2849d24495be44a5d28c83da762a50e3a83d2da213bafa968ec0c7ca969d146889927ccadc683)))))))))⟩,
⟨(b 111
(b 196
(b 149
(b 169
(k 0x5dce7433554b0a7d0d11a094f979b2a9a530332d2310d52daaada8665a47274ac95895d1d234bd1181a4ee509d97a56bb21292ace83a86214e52a4bb45486c9d09959bb0b)
(b 163
(k 0xe5444fa44c0cf74d53749d234241fd2740a6e454b393b014de872f06fc052f2dd21a1a4e73c2c54872aa49359d374ac8923d0b90891d3d0b0a3a368291a17434ddbf0d)
(b 175
(k 0x14511aa8aee398fe42a246fa8e97a12bba8c60c2c2a61a60a9e9e85b2747f305bea584eaa48b24e42e5)
(k 0x1270a1c1d1293a12519badf4acb72eccb050b9e5e0a15183ed8e864cc1cbb6fa56658a91f49d24cb3284a537452dbf0717397c9e1701))))
(b 155
(b 129
(k 0x3e97a67374710712c9ba8b07d1aa3c3f902418e247aa406f54c2ca33991e0aebb49c7d28cb31bcf228ced44c869da7cc9cce0961bd0d2704b49e4a5dbec59c2d1293)
(k 0x892fd0b39456cb1cbd5350dab013b4474bf1fd0b809ee7cb74264b64486e3389949cfe0fb339f28124d768597ebd0158696e3797e8397a5c96645942a3))
(b 179
(b 120
k0
(b 125
(k 0x508ca3e9dc691347c95a832941361a135f250a3cdd)
(k 0x12b27275211341c546448479c52af907d549161c51e518694a41f0dd4d49889aa48b23cfe126691f4b33e4771945320c12e06378ee418fe7131d12c1)))
(b 125
(k 0x1f4a51da7ca2cdd2f4a1115769113de2617b117cb948f)
(k 0xe53e4ad39cbd17a0ce9351b2cdb05ebe636768405da7f6aa2651849c6c5dc0d4320313609b6890418e2e57c881b94fb3e5826e9aa5b92b23)))))
(b 191
(b 129
(b 155
(k 0x85bb4dd24cc7364859f6449f281c54e5024e272737bdc1da7d4d9ee4790b4987f2047d274590dc732349323d530d)
(k 0xf74751142c395f67fc54225ee639ca2643dce23ea2240a6c32a3c40a2cb721042eaf0d3dcfe44921594dd3ddfe09a89444f749ce57ac4c40e1288844c2e2a6e9eef9))
(b 149
(b 169
(k 0x4251112693a86f70611f5969591285c54dd)
(b 155
(k 0x549fd73455472350386bb4f54250720e93854c84bd729baf7)
(k 0x9cbdd0d42cf511d4486cb95266ea62858fa126e51646123c469f49d86872bdc3f91a4993a47c34dd22c6534c8449c935993a98942839bab7)))
(b 125
(k 0x37c3f0ff3753685a26569bce717a89a227ba421ee9b6f9ba7f115889eef9)
(k 0x3e9fcfb067348febd2b416dfe3981c5d2e51f44d3fbe4dd0ed4a95a485ba1bdce5e81da894d8fb154a4e749d59375213f849c8d24d7a56bdcfb6fb550b))))
(b 155
(b 149
(k 0x17b09103729fe85c551d0d54e8fe83a070d)
(k 0x21a8f0fc6f41d4922ca11261f83cab48f0679bb751a4d95209b7f90d2f0869f5366e99d3abb046af4dd1bdfe7d8a0a346f4be02086af6c6ff3ec436c701374fed5))
(b 149
(b 120
(k 0x80d0ca11fd1d3dcdd)
(b 190
(k 0x1ef41196a1a166514193a86729b285a4c8b1eb1d4c4283436a816e82e55de06a99eb0d)
(k 0x152ed32ce740cf52eca10a96093b0b202929eeaa9158e8fe0f740a748d5e8d540e1a10d809ef271ea8d40c454aa98a3a86a74ef2f)))
(b 179
(k 0x24c9ea751d2dcc72fca11fcb336c2a5214553608a9a4fe88a6c7320e7a4591e49a3ac1)
(b 167
(k 0x196bd23add12f4eb9c376269791e07d54a6c8b2747923cdd2db04b7)
(b 173
(b 71
(k 0x6b3ea5489a8c26cd6658f251a748d026e872f2dd216a9fcdb054b94f737626659dac1)
(k 0x2dd46673543b85e886739a4ce5ba75272fc7392a21a265f8ee5b9bcdb304286c32dc6f49ce510d216a834d0cbf5ae267f))
(k 0x6a95ca3088bb65e89afcdd39cc1474d9))))))))
(b 96
(b 155
(k 0x405313ac4c8f25a3d93a92a3a9bb5c132f18e8b1bc51349e2a6ba4a0a3c7e5a50aaae53c4c706fb18ff3549602d5)
(b 113
(k 0x17ae71d5434ad073d5133dc83072a151f8183f49c80a8d1f739eed73749d36c08337b9c7b7f9e272a46968e5818988f475494d9395ea18e831d4bd1038ac7481932738f61e83db6ceb2d27616c1)
(b 120
(k 0x37bfc7f0e54e9ce6ab5cdb)
(b 183
(k 0x25abf12f6a8f74b52931ca13057e92a46e5474474c16ea0272a4a1f4a31fcc1394277435266a6caa28ea527296e2aff098bc4cb6ea1273a3e5f9caf5)
(b 190
(k 0x1baf55749342d2d404c739414347996d7969ea1fecb42e3a3f942639dc4d97e444ff394c70dd8ebd5828fa026a898a74934751f41c235268eb2dae5b)
(k 0xa1bd4d51ed3712d2b1bcbf1016b9fe8e8e67ab9c519ea6b982cb36c3793a04a9bcb74359cd740daa7a87fb9cf53dce5609b63dcff444fb4b59669))))))
(b 135
(b 134
(k 0x4ec547524c4edf72d28d1d0872cd3a46aec4b4bd4767697926919ce5188ad0d253dd35474e728dfe6f)
(b 85
(k 0x21a767aff35cd94b41ae9d7f9b2c347435d3abb4bc07e713a8ba5d8d283a8c0b935cf5fe9793e7a9ce6f)
(k 0xa38aa0294bfc1b2ff6ba2a37a026ea5b210a09f69b8a92694a22739ba7a9ae0a389bfcf53ee1a146ff8ea5a69)))
(b 153
k0
(b 123
(k 0x11f28c4b6b70b0933dcff4eb5c5b87e992349d85716c6f435fe8ea3f1309d2ae1632454e5eb39bd132dc2231d3caad433a5fee71ae23ad742eae569ce5e888b9cbd35dfe42ce72f455b5ceef5)
(b 147
(k 0x38a6c7539cdd44d2d1e4b7086c4d557fa5a6b80ff159abfc4dbee867d06b96dfec3094c5592f112f8a9324395a80849d050131d2d4a4ad47e2616e92a4c750a93ee7689a467bcb592e5)
(k 0x41c7f9e225a868392d899ee6f3d435a167aacc21af510d7a9cb434ea562cf0b21485a751f73a0ed7))))))),
(b 157
(b 134
(k 0x17b113fd25514ed3d5032a450c6f549769cc055109d546aab3a5a223552752d5da628f9fa106b125ca50769ed12a92766b09)
(b 113
(b 91
(k 0xbb8a9acaf2c49330c2a70143a224998679a468f9632d058a1f2d80a2a7fa06d1135474fdb3aaea79fe818afc4cfd1be76142af924890bab129c8130e5691a3f09)
(k 0x112fd2bc579ea176594552d30dfa898c684c7cff07ecd5121fa715d95e61c444988abfcfd48d1f44aa44b824e3b2b2bcfd44a226194f03))
(b 120
(k 0xeabb4b4499b288a6a8e98e508265471d1fd3b5051123cb196c04277012263a9694ef31354c94e46cfd40ca751a3e47828e3afd47c9d29d121fa7523c93274f347d7715)
(k 0x504ff2ed3728523444c3335354b4e113988bd50f3b4595492766a8fa22819eb090a12663a539125485093284ced659a98688976083b3a8d29504c34449584396c752a4c74194f352ee5b01))))
(b 142
(b 99
(b 167
(k 0x758cc04ef5a51316289b3419b1d55e0277c6cacbcc0b1418eb4b6c8b18ea260f2cd9e95309058a4749445de8c99a798bb4447525cb13ae3b0f)
(b 187
(b 204
(k 0x47509099389068e99b033c41a56291a9a5ca3b01)
(k 0x8ec05392644560688a3aa294687887c75de2bf293bd114b42c59a51c760278d2cf3147445fa79a1e2c70f44503779e23bd4d48ccd2854531c81c760359058a3a83818a6cb51d809e313))
(b 217
(b 184
(k 0x31ca12dc9d2a47523c80a1e6d98e3494f4b2073d)
(k 0x14b59e4695a329ea4b0110158a22959257794e63a3e79c0c4ba02669b29aa2296a327e9fe7982b3254d563013be470f162638a696211a58ea0f2b11fc494467b09))
(b 207
(k 0x63ad5458a9c4a3334f13cc8ea2a9fa5a79a8a16b631b4ab28c8aaa48f93c04153358089ed8cab88a46798ff40c972ae3b0f)
(b 87
(k 0x11d8aac7013f4ff1194b8c23e9629f9122c59a78c0cbda069691e75a2289866bad0928c8f2a51195a772715960e5689ac61064bce4431bc9da9858d24eb27646226ef455193fd114d6d70f)
(k 0x899fab5ace77a567883ae2691ad67fd2e127985dc8d8b3f52b3fd1358c11eefa49d76b87a4e53))))))
(b 113
(b 91
(k 0x40d0143c810fc894acc72eca701ea04f3265862570136d4610f2cc04db40d62379ec5da1e79a3e37a32f5)
(k 0x2667b29c40d4b4482854e6d9c45f28cf66343c993d422d621fd0280a3a7a96a54942af12e4a8f23f90ebb))
(b 120
(k 0x44a8c7f1ecaf22c5891251901444a331cf55d8f69529c36d1644a3a10f32c04f55d94e3da74a108ec55fa2b9e28d9ea162591848ea5a871f60299)
(b 183
(k 0x88a9d0128d090eb8494c993d425d6a4e9462c51d31d4144c6d0f04b6d7673fe1e7aa1280aec1431564e0277a061d70f24b031bcdb3da22099a0bbd114249b9b69fc05358d8265df3743d09465ea83)
(k 0x8f8de8f25ca7285df0f4ed17465150a9419124082fc6c834ed154794e23c8319d1b50c04275623f9064b897404818e89da0dd709112479424b8b1464db2250703)))))
(b 166
(b 167
(k 0x10f2e49712f1d2a4929fa80a1206f93cec972eceb2257b4acaf8e952ab23a38a6aa2a4ab70a4b0d1ea6a365092b7597612f1f8e95228499244ab11b4189a48a5c7d2ecaf13a2c92e47aa56305)
(k 0x1038ea5c1b675589428aa92479de5a8248489131b6dac4a1548ae69c14a759d392ac2371d3849a0d6972a47522caf24c8355ae4b7))
(b 163
(b 152
(k 0x40c48a4a49a5b0f45cff3942be1e66a7a53a360a749bf5034f65b190af87952509266494e638db29cc72a53d96c4436e06878a750c3a9424bcf5228dc54126a731eae2771931cbb4d4a96494309)
(b 132
(k 0x11124c9a848a86931f48791a369287f2a47d5048f02cd0c9154b26232d3bca0a5a23d3d5047b545228d9358985728c9129d6f150b144e6aa9a964557f4b51b4880fa911113e8de8954cd59309)
(k 0x69a1f3d21230d099e8b289c44bd3242259291a129a88f8aab2728a1c0491a2a84a45132f4e59282bda63ba4b3d27a1f4911a48fb283a8ca48a246929c6f24c8f649cb2d88aa446c918aae4b7)))
(b 132
k0
(b 136
(b 167
(k 0x27a8f3ad1d3f413d58a3b01385134893d2842929744a7e57ac51d82c6c25ca9418508b6838984f50250a0e0a7e95e12eb101867a7b58bac206266c8e2b5127448de78aa52309)
(b 152
(k 0x80abc833c45091e4bc0c87a2a8e94e25c70a5a9ec648dc7606759e22a51540c7921e022fb01474a725e1291)
(b 112
(k 0x13d05b40c0517384ff4551339427b0f57a1296c147589e9b44f46d40c04db455224789123c225b64891e5a50140a12b134e0b1b)
(k 0x2849ea06915644d1a44943cdb3f40b2b1475020111346141ac4a16d9a705))))
(b 175
(k 0x29cc930c24e2669c6cfd244db064a249788a2a55aa44c8575c311455254193a2868b20d56b90af36c6523cb1489324e9263392ed9)
(k 0x414103058da2a9ca4b0f36c25a913fd3d11e4ca7a0ff2d48a3e4992e55bbd093ae1ed9091465de9aa4a55a22091a4a227b25e0a5e841a0ab12ac9784bd501))))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 91
(b 193
(k 0x13130b742ac9e6497f3b4144486e599425fd2c1bcc313105b59e67ca06db2ce0829344ef9375023e5422b9e619c3f0dc57415672b)
(b 186
(b 169
(k 0x1feb312ca144c458da3791e599434b3ad2f1ba3994259e2655a4b2b)
(k 0x19e6daf50f0cf46a027784ed26cf1dcab2e57af303524cbd308de50b740852645892388fa2f52e50c241f497259327e91617a976d95650a26d1))
(b 200
(k 0x222cd21a509c70943c8ea0250bcc4492e50932379566d9160aa9722cc2d1116dd1135fa4287897a5de6758da559babd)
(b 171
k0
(b 102
(k 0x88be51d44cef3dd0543c4760a86b443091247993210cf308f2648df0913b9ba0695895c75217f9b64dd2b3261a1d70d3bd1d3de2751)
(k 0x40db67cd6d2f2127ca97371028688f365fe8096681cac908c27c9925e96b13))))))
(b 171
(k 0x90bacd13ccb5414f744482b753b43c1eebd335c625de654a1e6ecd411f6579a1e17aef6e8fb19)
(b 83
(b 95
(k 0x2127ccdca21b9b64e85f3328e7cc0c07f13719a28494781838b74a92cdf32b068996a22ca124997a3e8e32a45e24cf91f4bd2a64a40cf90fc4738c430bce34b)
(k 0x43d3a2433b43c9344d11414cd38c2f622809e694a5e87a0a1849d1dc8b90c0e867d0fa1f24e94cdb40ca145890c0c4f43c9d038cadf2dd47895b74f913c6dc0c9d1bd2719))
(b 67
(b 195
(b 193
(k 0x4148b11e79926889a23942407e89688ee468ce1b9ba81)
(k 0x96f90f9559fe84c64810eb3b96a3c8ce08c770dcab13844cce2738c8d1e67c9dc9622751424d140a5c719f2375311baf943626ab9e6485093ccf9375fe89))
(k 0x4e935f24597a49a12669f449a1e8ea227fa1245c9c1b6dd4599a5e83bb752643d213351f1903bc361ea5a669f97a938de6d9372accf7986f4253d3ccef4444debeb38f2bdada6dc35f297))
(b 95
(k 0x36a87471e6c9a967c9ba388268fa5e8fc8d81bfc0fc461386f27)
(k 0x25916712f5091ecd13347924c1bab3938968d0339c4962d8ae4990349d1a3d9f4819263e83892c6d2851a0fd0d484cd0b3d0df26492cb3358f697))))))
(b 103
(b 171
(b 141
(k 0x8eac51b13fa388ecede244c2466a768f84eab9ef0f1199d91e8f844d5e3af3)
(b 120
(k 0x38cc343c531f4bf4644f184889e6478c26f3c4b306b589e226a59379a230966dd)
(k 0x33a86c94644f4d4c34fcb3224f111d8488b25cf34fcae71a1e22ccd374713797a164c337422cde4f184bd2126ea1ebf0ea6ebc4f6ab)))
(b 187
(b 183
(k 0x7b284834351f116a488b888cd8f96a6f10da8a221f28b9da928f8c34354947e1e9d19ac1)
(b 141
(k 0x729d204832cc3a942419e2409663787996c8317c731bcd1276ab94d3a332be9f814e6eaba1f8b47c834e8dea9840b35e24b21a888ea418ce43c17561c75e668ced4936505445254e93f2c6067b)
(k 0x21af9414c949430aaead98609af321c65259265b02dc86769f9120c98896cb73e6b675acc12e33309661a226a760a11a7a5b91664c7c16697204751bcb790bc4c1)))
(b 91
(b 183
(k 0xe333c8b3750f15d1f3e416d2e449626188eb44b9524dd30a75270967c86a6889a309726f)
(b 141
(k 0x13b374cc23f0361a1229a968c9f28792d7b09d84a06878ce0da30a745719c6f9d9ec2af1f4b9862cc971ec5d30942459135b)
(k 0x4d16cd14154b31cb93247b112cf8afc14e309192e3258be6b6938f6b309716cd14e86637c7cab)))
(b 83
(b 219
(k 0xb7619ed1f08f366068e9baf12241e6c34788ec0ce34fd093e53b19cc2b307ca3d1d1a8a6459924484d24cdd11e4996c7c97a3e9870f30a7478a12689c6879e6c1)
(k 0x9d59cdc12130c0d6660a1e2065b3e50f1f4934ed0c374c1bb9f264a3a75c4c185669f8ae27a6e8f83661ecf325133e4934e98211d2ad213dc0c3dc24c144de33b))
(k 0x26be45b030c35f2619a3431ec0c3091bd56f1304869e612e3dccccd2047124e120f6bf8789d50d0d7cb3c9f8b74fccf4589e309824850943ce34e9e313)))))
(b 105
(k 0xea409e7214ccbd4241169790be46ea9668a765c97a2f4dd4594273121689e6829f244c8f17c813e525298d12f4c3494e71b)
(b 102
(b 91
(k 0x8288cb6c613fd1390a06d1082cad1d4d5273fd03465256da3ef30693ce5637be50923a47505464db6895223adb4ecff3f47eafde6cf)
(k 0xf3389ecf90d16da422699e5e835a25f2848979fef34152744cbd424cf038a24956dbe4a72b1822199f1b05961a69474f790a121132f33d0911b2146de6fd))
(b 108
(k 0x11e3d9dc953e4330f1424f33d92afd0716e8c23d8de7325637a367ca4e04d6eac5196da3e7e99e83)
(b 112
(k 0x2348f46c8140d0908f304693d902789b67e99e7cac4870d1469f26e9e66f03312cfd1bd1b2c502266fd4151333d1b3d8ee89)
(k 0x20d02829ecf91a47546cf13f420c8d408de3a86d912f30c72c8f11bce21a91a2f5fadd0531cde2448de6cb3516ab))))))),
(b 159
(b 142
(b 108
(b 109
(k 0x20c871748b1c4c725c3590e3391618f0747cff43d0659)
(k 0x79a5c09aeb0ec594b82925c674092a6b0f31250a3c92a409c45f23e7fa3258a1e3fa0c8b02c95cfb4b90a41a32129acbbd196192d47cf53fcde87))
(b 96
(k 0x2026ca22409f72d047c96578787f40906ef3d4445ba4192e378714552d22a96a028196496a0cc21c4419d663109759f6566228f96546c7)
(k 0x41a043525423a1aaecba2a8d23d830d3e78bbd0237a1cc72c40ce2caceef87a127d8de21e9ec7deaa1887bac0f26b1dc9651c7c0ff1f2c9bd8e16aef0f40ab0f4cc7177cb50297)))
(b 160
(k 0x519349520cc33d49f2948e9ea107072ed3e51851a85b2870814f8a09852748d173d58e93)
(b 154
(b 132
(k 0x12d1ea04611b4a30c2969465887f9bc612c55e0f584cd49694658c45590577aa067fa4e0f7675652d7887f92c6f51c74b28b254444b2a89e23f95e84884cb4c293)
(k 0xaeb11bcdb88a2c5d51d22e879e32d24d629e9c292a048711d24a0208158a7ca524cc328c7188b8c5d4874094a1bc15c6a58a125a8cf1d494e14592a27d26f5))
(b 166
(b 102
(b 70
(k 0x124ea83becef4153943c26afb5463ef540c50d75a28eb47c6b43d038ea12117aba871f1eca18a855df682a0e4d0ec9328e5ac7)
(k 0x16b6744d3318f0320a43927091a6269261d9469ca3a3b8751dd3328c1d5f69363cb40ef0f75a5a71a0609afb43ceb40d2d414ea6b))
(k 0x9c850829658e5198641ca338cc3418fea11c64f97651a1c951ea1bd130de3aa265dcb4af4258e77a4a93))
(b 130
(k 0x15c10f094192d1661e38a051528c8510f439067a875385c6a1023cb53e93071cb606105438e23b9272d878d67a92d3d4a324e1297)
(b 100
(k 0x44447d465d95f1519c3c63e2054b4f4c781c24286d381a020b2c72ec2c9b6308ce1da5df6222d31bd010593ab1c9f78cb483)
(k 0x2ca2c475677da067e9426da5caf14240917091026982cb4ca31bcea41881a86127095e22a6cc0c0b32b45d034b9e25dbed0196a1cb1)))))))
(b 157
(b 154
(k 0x9abd47f9ea80a3e87b6ca340c4750340a1e888deb3a3e2043093f1f215431bdeabb0f6818d608b8f9d487405097abc431e6a499c2919d69683a9164ccb4e12949328e22fd)
(b 109
(b 175
(k 0xd963a4c6b22c1e25947d26458e2359d2630ea388f24b8d641aec424e2438ba2485d748713587316cc725a6998e3992c6b3a4b285)
(k 0x214923fa85432ec5b20cb12948722c930ec3aa6424d8e25810aa12cbc4d6319d2fd08f9ac73429261d9327e8439271f1ad7733))
(k 0x3348b0f1818f67ea8440dca78a4c103338baa1428092eb42a84936187ec7cde07f2160637a84931ede20920d8ce2d8963d9d57687)))
(b 165
(b 154
(b 132
(b 100
(k 0x9f3ac1662a3fc44e90def5)
(b 96
(k 0x11f0531847f2d55e4c9040df1d578be3528c12612778c2a0a428aa5a710a1c266a242aca3e3aa92a885ef528e3a3fa5a23e5ad7c6909fbd56a3a886a1a3e51a5b1d096919fe2259)
(k 0x2b8fe4c8f2591b46128c85)))
(k 0x1232ba028b1623f9263a83d35a042c4614c81a85e3ac74e14246121d164a835a22810ae8b4f92612124a3284a1c0f65950c1bd6aaf545098e9c28b38bd43bc811ee1e116ef7aa02d1))
(b 119
(k 0x38a0674a8422a2ec0ce966a42d930cf32043d49a90a124a916c70b27da3ea898688a0e439ea97)
(b 109
(k 0x50c9f41cd9132d13a487a3e889d3131b28393e3644934cc74b91703)
(k 0x6ca849331c990d9819ea378f6364ea49a1c28b1d7a8fe8382ca0e9728425ceaf5879263647b3d5d26387a9ad153a43fc0c27e923d8a683822cb3133fc3da2ef))))
(b 153
(b 154
(k 0x8127caf2156249c447f9d69a9333ac88bf4f358b1cc31260ae8cc7475184c7459025298603d8eb1d2ca2c832140b27b458c24fc7b4ccea8d24d62f5)
(k 0x1d2e52664383d4d6a121c998d683a46929ea977990774bbc3d5353a4e5509860e3133d4958767a89f5703590b5710af54bc9a44d1f3d50738cfc11b3f2b9fe3183d89c6342ccd2e40916b5))
(b 154
(k 0x9c4b2046330ca340c40cb1468ea42842bd5263594652aec222b14693e4983191a40ac47124d8efd)
(b 164
(k 0x1071fa0fd46a15b28793e11a854cca343e0f0347d130d6899768194611aa183a3e9290e49bcc2ed4695a26e9087a5e068f881840cccaa9ad1f4b9065894685958879ee26d1)
(k 0xd1050c7cfd3d48142823ef326a7a9098643a12853f52e45ad4bb43ce90879ee0e0bb49b1c8779883a7c3f5463d976d93d59a146c73f4877488510a51a85a301)))))))⟩,
⟨(b 123
(b 167
(b 169
(k 0x794b8ae5b10e1e23a742761e9107611b409cc970ec05c7d3a819328502da1c534e821e1e9d4ba562e8e295)
(b 175
(k 0x4bc9d25d0f27c8504f7890a9129c99)
(b 181
(k 0x3f1524f92e538f63a52a690764f9325b037548a1a7c3745c50d3ebd3c4764ca44c90b6a89229789e96c9f47dd2648e927dba9d)
(k 0x90c4d1141458e5e4aade8b92282bcc0e71f55e2642ba44bcf189ac6a1a468b993090f19ea3e126914152179878a452f19c8547d9b1b))))
(b 187
(k 0x29ce6f9335090f64e879498d68194e47b1c6719a749063d8f93352a53820e263d94ee93348133a4697082bfc9e78a1e1ba2e4294e13d749a4cea910f86a067999a43d3940d2320a27a2e81b35229f)
(b 175
(k 0xcd1fc6710fa18ce245053e64a3950529c5e99e5ea90f94e8f647922518911ec8625a9723ca9274cec705ecbcd2928f128c4748926869029f)
(b 183
(k 0x829e68ba4284a7c374f3978e54161e889397caa4e925a84848ac5632a4872750f24de60674e8da8720ca6a4c829e69ca32977481269515a1eafa74a728d2b45df2c7)
(k 0x4fa444058e54a12dd29a90bccd9043d3a5ba192e0f29316d8e4c94ef9)))))
(b 167
(b 99
(b 165
(k 0x1034ec7d5bcd117b23206e544d1b1264b847c85513ed01425521271b1f5092049758b341959a46dd2849a26e91e3996a99)
(b 116
(k 0x9d03b174e62fc3d0303b39acc40a541b62e2f9ba49832c24f91ac7629a068510d8d9bab2a6672839acca94248114c9766895bec5d08d8aebe97a145ac4c530e73b7ca0677)
(b 102
(k 0x1661b96c95214bd2645f33423b1b798fa1e70d7c91d6883725485475d210da88dd43819b42f90a308f2930cd4a84cc6a49a65662f80ee1a49aa44b17cbd2cca186e998793c10d27c4c5f23d5277)
(b 158
(k 0x17b0f1c48b2049d4cc0e32170931495114051944d52f910da5821b515eaa61e40a3ee9)
(k 0xdc472cc7710346d3a59a4c8509d9dd52459324294c479a69097a13d8d9e70d04f24ce689be50305e93d66998c84a9663bbe4d13cccd26497c0c13e265393e13a6b9d9664cc3e867d)))))
(b 107
(b 78
(k 0x3a50f3ccdd049ba4966e8f343cdd398fa3c4bf2f10f74a36818c5c3d2b3c5032f8a5bc4e5398819bb432cd1f406772108fc85d26e8b7bc61e40a3713)
(k 0x47d4343d6f3c487a1266a373d404dd09d4391f43c4b2f4992cd2e808959669e9b32147d0144cfa12199b44dd1ba242e987a6681d0cd9405e25b))
(b 103
(k 0x2568547d2e499e24321e8d92a9590a5307d5992a4ad4b46de25e92673)
(k 0x47c4a82ca152f1b3c419a85589cc0ee49cec5f22c9d29889c6419c968990d0cd173ba5e3601c9de3293204e523c8b2cce6a7))))
(b 119
(b 187
(k 0xf3184f1334244cd3491e798f24593a4093eb1344e90e20be913e505215e641a064083fd22c721483255a290a125388520c951ec9117dd297)
(k 0x3a52e458e64ccac58897cacf33e52e68a0c9d09714d2a97858b1d2f2e4d13b9e29112e789d268a2e6e9627299a9f07fa04854b9163b8c64e9327886e952b13c47f90a97395223949715d2f2c53f03))
(b 107
(b 99
(k 0x869cb1317c0fab9a19caff4bc184e525e7621a72d0dfeb31a674a3a828e240bc41f46b45c9e3fcc6a3)
(b 78
(k 0x394f112d250f1978ba8ba03551e281080af6767f902b310f9da9e1c2bd3a51d2065e23aff3c50f20517396261033d3760b43)
(k 0x13d1d52e6ed0cf111e4392e409ca4c4e54050d10d7f9461f4ce23897ba5cb4389887d647d1060b368cf4874ba426ed0ce58296d17)))
(b 158
(k 0x9774966832a40fa3f5c98e17a5b1c56691)
(b 109
(k 0x1ad1f1b2cc6116c631ec4b8c65990667)
(k 0x9102e4da3f4896c24572430837ca0a908b6671dc106c79889686821aa5228d88f24c8359c643fcce077279e47f2cca88be9d99d062d81bc3d2f0d64089e3b9264cacd1b10d2297))))))),
(b 129
(b 167
(b 107
(b 134
(k 0x364e14951d13d949b27b86ea2e3a05939c3ce970bc42048d70a4a84a025483daa51147d267bac4e5)
(b 78
(k 0x2b2f74a51f0e587c9458aaa79a3f1d0bd929e701070ced0378a22769fe808929f5112a4d9589ca3ac842c5ee409d29e9a679837bb48d3c63f13)
(k 0x971f4f10cd4b90e789da752a4e503a9f48d33501409123092eb119a109da8fa3a469a679a021124bda4871f42a35f4ba3ecd3ce1a152811ec7525d6313)))
(b 115
(b 134
(k 0x242e1424375327486f1d526892a4819d2908e949a1254bc48e81ed528e9cc81499ee70ac4e5)
(b 169
(k 0x19c9323c4ece7210e2499ba4351e889b289042aa68a88a765ea121023799c8d215266eac4e5)
(b 183
(k 0x78c74655a50d544e534c4691e44926b126e78a3e279ca699e61e6b1394ce1e68f24ce93dd126911f3754a5e8fa5493a699e62f4a9225621e67510d549bab11951e5b)
(k 0xdf1d4951f23b0128672c3c1c335478de548fa4448b27543225627281a562a9264711f4a70f170a3a868a91347d434ff58a3cb721))))
(b 116
k0
(b 111
(k 0x4352e67089932479030d4c4392ce564e9ca5b0fa95902499cc6f0670de2621b133fcf995a66978f78da0689)
(k 0x4ace63cd1d23c890ea4e9da5b0de26218734351f44ce546d1140cdd7c89356c44c6d1d4acdd384ed3959299)))))
(b 163
(b 134
(k 0x6921d5247c8c933fabc4b4f272bac6723e9da02878959ee2270a06385fe8988abc52d2c6464b5ca9f)
(k 0x991a448e1e4694e43dca9f13e3944fac46521c8f28cb69abfc8194e7283aae4e523c87194e12dbac549e24f85b3944b46972a9aafa7cc74ac496867285c9f55f3961aa775a5313))
(b 175
(b 107
(k 0x7fac486962e53c4e111a699e2759334f4bd2c42065e9dcb5cb13094bc65e205f6918a3759fe5984551f25a26bd05d52c8197a432d729a425a97a887dd9d6223b3b7889dcb5cac9)
(b 115
(k 0x394648b628686ca56221b134853d72bfc097437da42429ca4ca2622a9337521395fe89)
(k 0x12554e86a8be4975ac4b96c7f0ffa18fe318a1c6d21218b6eb48c97b94205f62d9f289825d065e8c75106346df292d0ce516dfe89)))
(k 0x3c4499e291824e3ef34ed12d30f743e4610f0f1f4e91c53e90b9419d269ea1a1e46f27c8b9a8205bb1d444f73cd6227cb11e4a52048b72847a0d3b444930f38eb7512ff))))
(b 171
(b 134
(b 103
(k 0x9d9ed4307555a528897a973acf52244748a4b47d21c652f51625aeb444fb25a5ea3a418ce3c88a63cecf6a325a5e92ee5)
(k 0x7145a247f1bc7320cab294971ec25d7a22912156bd13b21825a2c7d519ba339ed230bd889466ca266a7a8e14753323cdd7881ed0e5ecb5ca9f))
(b 169
(k 0x44411583cee867ba2275840cb4f7729ba99045d35d68884baf4f7729baa7)
(b 154
(k 0x90bd5110f64f94eab285150b19a9eab7)
(b 124
(k 0x53b94f71ecf51d41fd4e2b8c6758e63dc4caf264999fe7b9ea5794e1128104ca8cb23894e5785e8b889d6ab)
(k 0x134feaf2248f3d49f444eb29c55845aad2f3fce13d9ca8983a93e631ecab449d62127da52999ed110e2b7565013ad2144ce54c85bc55013aca123d4ea3)))))
(b 163
(b 111
(k 0xc707d3496ea304b4b82b946972047f89af4dd)
(k 0x116bd1d4af20c8925a5e828653211bd466e81f4bd37a7c992bd930711394a2a226bd45622479ee113113dca3425926ebc44c9ba44813ee599c4d7a0968944d469d))
(b 109
k0
(b 167
(k 0x9f21cc91bc9d855a7c575e91e0bd889d247a669f2ad921ec1c26b87a7dbaf13e450d06808a1a0df27997a6e834c34266e13e97ac9284b73753e9d0de3e4af27cab5e8d6a7)
(k 0x4d72cb47523d110d33da22728e2bd1fe728dec912d729fef9))))))⟩⟩,
⟨⟨(b 154
(b 179
(b 153
(k 0x9307f1ac7ba1b1c1c48ba1c74b1444f54043d9e280cb525)
(b 171
(k 0x4851524c1247140cb50106b3fa6a3d9323a902709360f671081a0a4c952647907b2c8e24ca2e2ac7)
(b 159
(k 0x23a3a962491c535495153849306f8e9c29b0b3c065a929c229e9f1154b554b18ea0418c7b1bcf3385254d5360c315474632042ca3a419bc7f45838d042162a6120c790e230a52929bd26c7)
(k 0x23af50714da1e80840a65431d523969ea092810378d536459ec1ed3690926718e81bc9b1d08e9c4df154d4b72c4a32548522a96a4c26a5959cde2cf1d455554252925a2d8ef1))))
(b 167
(k 0x7fc74e148cc33f497a6a708353852323f0f8e9faf10b2458f24689a30926b1)
(b 173
(k 0x5196c117438eb9ce140d231ce609026dac4c3)
(k 0x47c40a2a80ac6a1a12f109948de26194626b0158bf5030a38191f4bc9f840c768e97c0d2d56d4b4ec24e2a4d84f8e28122c7b8ec8de26d82c6cf2d1c4733849b28c8d30dfb11))))
(b 159
(b 182
(k 0x26ca322c1d5365189b22d431509b8e8969ac19cf2a31354222d62d101d4fe8596b0c2731d4552d0ee1633835c54731bc75102388ea4fcb49b7884d9c4735184099d6293)
(b 175
(k 0x10e49a1297bc46123a5093634d0e7f88519c398ea33b1d264bdd2a330c1d287879366391631840c54e9474e224ac74c48730d394b4e9418a0a7238a04308d6408f241b1d270b)
(b 189
(k 0x1d61f0b8ea5a30962f312b27c8b8ec250745431d16217093cc51a84b1418ea146508c2c7498934f4a1164753848b0758594697a3b2d38becc3)
(k 0x37a1cb118e85a4cc329433a1e3f4a32c48b425b291831d0691a0f81083b44cea112393a2a8ea5e717d863a8c1847e9330c205f68e9c47b0e24094a049509bcb12958e98a0e172d))))
(b 129
(b 100
(k 0x3ee871f444ff0969661693a64f70fb859ee22a753dc23a7119d0239c45e27fc8c2232737a16286b13c50b8fbd425a8658806e9f40c45e218e831c47f2661703)
(k 0x103344990f768906798ea0f1259ed0b40c7931c8338a6c5928c31d060838ac0c590de75389327aa2c435062a9e2859c27a88b174814b50d396062172d435150e26f3cca33aa1cb1))
(b 109
(b 175
(k 0xe245a847883f4eac71c479499864198c4ee16a590997a9e8aa6288825a860e8686392c2b1266b34d4b386561ad157e885b1c5d30c3965e7da3a859c63e85)
(k 0x9307e9c46150962851a47918ca526c42c0b715484de1fbf50d43d2b41d1f3a8ce08b639d49526c96419ef43))
(b 104
(b 179
(k 0x1431538a4249838c86066d98e4b031c549940d11388a19bd268f9d46da2281a3e83)
(k 0x6b3a8c280bf5031ee0259bce23ac44df8abc48300e315918ee4b789ea6d822a75919ea71344871348337a071f))
(b 94
(k 0x12de242cb46f3d48311d7887a99cdf1f0856c94268a4a45a862ea0f0303a924d6409060968949271174591ea8337824c05233a42508ac0e1e7493270926f1286db1bc961d86da0ce91343b384f70b)
(k 0xf6592844d20c1adfa3190a3c485819b693))))))),
(b 176
(b 154
(k 0x55cf53a9133541d2547461284535259fa071912db1952a6a3aa303ba055e6686a29a45cfc5263e91a3a94c1c14e1e4490657a0ea2c45032c952b1)
(b 160
(k 0x28caf8be8fa4654d43878524454b91e5951b1d191f4cd23e8c83fe871f44d19ab93b4752d47e7e9195f87c1c47cceb3aaeb7a7e0cd8fa5d3f1de8e8790f20d19226471b)
(b 166
(b 109
(k 0x3342575f54e5a4957757d139f92d81a1e590a1ced35535492ca9f1b)
(k 0x29a96964f54947d12d3391b1dccd43c954fc5263e8ea1e91a7e969d52e23e96d74fb4322a0f5aec7d0f1491f52a87c6ceb35046d2a751f4b23483b86e458aa669523e9d412e772c98506b1))
(k 0x3b9ff3f0b19d52575c3c8ea7a96c0cf521e21c5b1d4bdc7c9d2d22c90f3f2850f339222c41f9627521d2a224633ad471b))))
(b 134
(b 158
k0
(b 160
(k 0x11d3f50743c49a1eff404ef)
(k 0xb1465011355e840c8358c444d4e205981ac52349bee5a9cb8cef43c445b220eef14fa18de44a6acaa9a948e24bc4519059405071c50388a335f47d0f96bb404986ab17ecb6228c9eadd)))
(b 183
(b 158
(k 0x14113b8aa06cd3bd2d)
(b 186
(k 0x15f3ec77254ed3bc6f48c345f73f1df0f334f513f6e957334a94d5654e549375034962a77a7aff)
(b 200
(k 0x14d9fc54e913f6ea929db8d2534c80bd5073ad114b51b3b4fb)
(b 214
(k 0x10311f4fe3a96bcced43c46d034750f4ade6eb3a5290e3519d2a6a7a8087128ccd4ed078aa4aff126719ba4b9129ca36f512331e2a819dafb13b3a54676892c8e1e7f9eaef)
(b 221
(k 0x7a9f696bcc504cd7f9a641a5a76c551106eb8ccd8ea5a87815d0669a4b3f4b4eb3ede676ac41f5f668a2a37a2274a5a66912a3)
(k 0x10346d0f335253bc1d67aaf54113b2cbbe4a1d66927ef5224ab8ebcc276eb48de66ea232d))))))
(b 120
(k 0x689d4e90e93aa4cdd00c3451045968a0cea22dba7692648ac4418d11c5151ad16748ee4891219c71236891dceb49a8c88876becff28d298a9d67787de0cef799d27a9f4e5)
(b 113
(b 175
(k 0x49a250f0f34b61e8a97549a5cdd20c799a23b9bab11267490e3586cddd1f3ed112a46b2ca8ce5)
(k 0x41bfc26eff8aa0e96a3a91ba44b4ef3ae0e95a2a8e9ea91bcc2829ec55fe7ab7412d40a0d126e9264b89dbf48947d46e31013b95e94a2223add2a5113a52b7f9de72a470f))
(k 0x76c55010b16ca23033bd0f0a381bac8dbd4e51198aa06449ca5197a87bfc8c9a291a3e5e99a1dca32f6067485cbae1e6e888a46ed374f53fce91ff0f3944ecee2b8ff519cb039ea44e3))))))⟩,
⟨(b 136
(b 116
(k 0xa10f629a3c7311299256152231ad2b4be123da7c4ad2f47d3368854a046d1e61217eb194df24c82fa063691)
(b 108
(k 0x7921c6123cfb0f31bd1e4387121cfb214c222c6410ee94fa3238a66889f27db941267a819d290aa2549b2f1)
(k 0x459c4591e475030b4502488714351ea70494391e4591d21c8123ce233a6422cb24ca327290e3b8e240a7c488ca9a9e22a88a4f8ea40836c347521c71212d90ca8f449caa9)))
(b 160
(b 102
(b 91
(k 0x4ac476065451d2fe273f3f507464237632f9191651b9d86e3f6272f09930a564faaf1f12944a3690a3a227294751b47d7eff)
(b 73
(k 0x13f45c47652fd40d0747c7ba567ea3f1b)
(b 64
(k 0x8cbf53d4a51d14c475fa48ada8c88dc758211233a647ea14ab2465745082db5425ea3a4ad294d5c321)
(k 0x3aa24851b427cce2ea1c7e93e5908170942429223784c914ea5e836b84338d6751bc552f443b245321))))
(b 112
(k 0x394895441c29f2250204f37a44894389ec650d1951f210de448ea649ca83)
(k 0x1127b265224291b3453a33872974754fa1c0ca8c94db2135356886a2ea3c516327891e7293e1b2872145914c8123cf1346423951934506a1)))
(b 166
(b 102
(b 164
(k 0x9fa0b134947c97b19)
(k 0x38a7c2d22c551148f2fe3f5d5b54d49426a835faf5511354644d9997a7d8545ff35515594e5218fb849589f544346ae81a7e5ea0e3e8da420352c984a11d5451fe959fa4d0fd42af6671d))
(k 0x3aa2cb9134d140450a1c27c8f86aa41dd7a77906248f268a8a1423a88a7146d1e1a24d1c49f4390d2f4a11d48554c645454e3a9165590e4c85461aa722c753881730d48a566d2a28f20d5289))
(b 142
(b 116
(b 190
(k 0x11b0ca749f264a907582a5ca10452c8d2248ba3a8a5c349a8f)
(k 0x48c6d2b3fd394240d2771b51d425224fd5cf90753c9224ac77165f24789723d1d126364fd144ea564b9129d8792a4651345f225227e93f33))
(b 102
(k 0x1353ed2917a3cc25211428ec64256f95fa5e9091e948909163a7d9df05)
(k 0x21ca986c6c8e93a4897e4ca127c9f62650e09aa7484750a64e932389951e10d3a9446523d0554a24a1065438ea2297a125423ca3b19)))
(b 169
(k 0x72a1c185c284a7a77a5c8f2e4b10e205344cec850e2910a1a2d19929de834ba1abd06d4281b8ce35cac4b4cc771d5123788c9b52513cd91b258a025cc85221fe6d13ce525d06a9)
(k 0x23a7148bc48314e488e2245528906954ac4990d6ab8e290a3632437384fb4650697)))))),
(b 167
(b 125
(k 0x122f311379abc59324dd11938be44f91311fa2a669da6a3cc352ebd)
(k 0x1530d2bc57a1a91a4430d1e589b2f9121a895e5497a2f59261858abcc32f52218723465f31f0bd404a93750792a527ca427d8b10f934af4c709122dba22d7a4392e9c986ef366332f))
(b 197
(b 182
(k 0x1baf94d4f1464af484225e24b91a5c8ce225628caa425df2c30af226be2a89a3283c4aa4b93c8112e388ea892bd52949732d)
(b 170
(k 0x12e79ae44651292972a931cd92a205979a5c3e67a63aa5125ea5315)
(b 164
(k 0x12b31cfd2e41652e7ec4c9f3251f404379b22d86744cbf1c4bd4b962618f62cf2d4659307)
(k 0x1e626f33f45cc042c6262f4a98098e2330717ea6a5a3ca7694952972be2ad312d3f4e98c9f225a89274af2845052d4ecaa274ce12f414dd12f98a962d9))))
(b 152
(b 169
(k 0x673a4c3504a12c4a923e91a669dc444b9122993a1234bbc51a61afe48c8d33947150c394a22afa3e92a4221d6b2749551e5b07)
(b 134
(k 0x4b4972248f1074b4ce2091ee93c511464650ce7e9d21d2a3839de25c2a9132d869e2871e24a94646a32a9)
(k 0x1ec8d8ac0c2352e38896ca50e61c343ae3e94c1c21e1a9e952619d290a6695a227ea06242872bcc33a5e221c473a63e91)))
(b 182
(k 0x91c9df297096a8d927cb74f12822cb0cb9115434f964a269292257834d3d5f23c71244812bc89bc65aa9)
(b 177
(k 0x834bafc9508cd3ea696a3e25a5316c8331d7ef91414b52ea9a3258b24d310d4ba329a84bafe2628d92eb)
(k 0x146eb15186a468a9f2146c9374f33f5130c9919229d94d7cc55de9a9134b5f690b1c1e6b9405d6948bf24501779f21f2b90918097aa921df725))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40040102000000000000000000000000000000, 0x400000000000000000000000000000008a1a00c0000000000000000000000000000000) :=
(b 143
(b 169
(b 102
worker1.1.1.1.1
(b 112
worker0.2.2.1.2
worker2.1.1.2.1))
(b 142
(b 120
worker1.2.2.2.2
(b 176
worker0.2.2.2.1
worker2.1.2.2.1))
(b 154
worker3.1.1.2.1
(b 163
worker1.1.1.1.2
(b 160
worker0.1.2.1.1
worker3.1.1.1.2)))))
(b 131
(b 99
worker0.1.1.2.2
(b 120
worker2.2.2.1.1
(b 113
worker3.2.1.1.2
(b 176
worker0.2.1.2.2
(b 183
worker3.1.2.1.1
(b 190
worker0.2.1.1.2
worker0.2.1.1.1))))))
(b 159
(b 125
worker1.1.1.2.1
(b 149
worker3.1.2.2.2
(b 153
(b 107
worker3.2.2.1.2
worker3.1.2.1.2)
worker1.2.1.1.2)))
(b 149
(b 163
(b 99
(b 167
worker2.2.2.2.2
worker3.1.1.2.2)
(b 115
worker0.2.2.1.1
(b 111
worker0.1.2.1.2
worker2.1.1.1.1)))
(b 167
(b 115
worker0.1.2.2.1
(b 123
worker2.2.1.2.1
(b 99
worker3.1.1.1.1
worker3.2.1.1.1)))
(b 171
(b 115
worker1.2.2.2.1
(b 111
worker1.2.2.1.1
worker2.2.1.1.1))
(b 175
worker2.1.1.2.2
worker0.1.2.2.2))))
(b 141
(b 167
(b 119
worker3.2.2.2.1
(b 99
worker0.2.1.2.1
worker2.1.2.1.1))
(b 163
worker1.2.1.2.1
(b 119
worker1.2.1.2.2
worker1.2.1.1.1)))
(b 153
(b 119
(b 163
worker3.2.2.2.2
worker2.1.1.1.2)
(b 167
worker0.1.1.2.1
(b 163
worker2.2.1.2.2
worker2.1.2.1.2)))
(b 157
(b 123
(b 134
worker2.2.2.1.2
worker0.1.1.1.2)
worker3.2.1.2.2)
(b 163
(b 99
worker2.2.1.1.2
worker1.1.2.2.1)
worker3.2.1.2.1))))))))

private theorem closed1 : ClosedState 279 (0x2040040100080000000000000000000000000000, 0x40000000000000000000000000000000821a00c2000000000000000000000000000000) :=
(b 131
(b 113
worker3.2.2.1.1
(b 155
worker2.2.2.2.1
worker1.1.2.1.2))
(b 156
worker1.1.2.2.2
(b 146
(b 147
worker1.2.2.1.2
worker2.1.2.2.2)
(b 166
worker1.1.2.1.1
(b 116
worker0.1.1.1.1
(b 171
(b 96
worker0.2.2.2.2
worker1.1.1.2.2)
worker3.1.2.2.1))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4.result
