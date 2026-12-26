import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4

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

private def cellTable : Nat := 0x1068240a00fe7e3edf4f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b75b2d568b358ac15eae56aad54a95429d4aa451a89429f4f275389b4ca5d2a93492411e8d44a1d0a8441a04fe7e3e9ecf4793c1dcea73391c4de6e369b0d6693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1c0d06430160a0481c0c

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
private theorem worker0 : ((((ClosedState 279 (0x10000000002040100100000000400000000000000000000000, 0x40000000000000000000000104004004904d2010410010000000000000000000000000) ∧
ClosedState 279 (0x10000000040102100000010000000000000000000000000, 0x40000000000000000000000004004004104d0014450000440000000000000000000000)) ∧
(ClosedState 279 (0x10000000040100180000000400000000000000000000000, 0x40000000000000000000000004004004904d2010410000000400000000000000000000) ∧
ClosedState 279 (0x10002000040100180000000000400000000000000000000, 0x40000000000000000000000004004004904d2010410000000000000000000000000000))) ∧
((ClosedState 279 (0x10000080040100102000000000000000000000000000000, 0x40000000000000000000000004004024904d2090410000000000000000000000000000) ∧
ClosedState 279 (0x10000000000040100100000000400000000000000000000000, 0x40000000000000000000000104004024904d2090410010000000000000000000000000)) ∧
(ClosedState 279 (0x100000000c0100100002000400000000000000000000000, 0x40000000000000000000000004004004104d2090410010000000000000000000000000) ∧
(ClosedState 279 (0x40100180000000000000000000000000000000, 0x40000000000000000000000104004004104d2010410010400000000000000000000000) ∧
ClosedState 279 (0x400000000000040100100000010000000000000000000000000, 0x40000000000000000000004104024824104d0010410000000000000000000000000000))))) ∧
(((ClosedState 279 (0x10000000040102100000010040000000000000000000000, 0x40000000000000000000000004004004104d0014450000400000000000000000000000) ∧
ClosedState 279 (0x10000002000040100180000000400000000000000000000000, 0x40000000000000000000000104004024904d2010410010000000000000000000000000)) ∧
(ClosedState 279 (0xc0100100000000000000000000000000000000, 0x40000000000000000000000104004004104d2090410010400000000000000000000000) ∧
ClosedState 279 (0x400000000002040100100000010000000000000000000000000, 0x40000000000000000000004104004004104d0010410000000000000000000000000000))) ∧
((ClosedState 279 (0x100000000c4100100000010000000000000000000000000, 0x40000000000000000000000004004004104d2014410000000000000000000000000000) ∧
ClosedState 279 (0x10000000040100100000000000000000000000000000000, 0x40000000000000000000000004004024904d2092410000000000000000000000000000)) ∧
(ClosedState 279 (0x100000000c0100180000000000400000000000000000000, 0x40000000000000000000000004004004104d2010412010400000000000000000000000) ∧
(ClosedState 279 (0x100000001000c0100100000000400000000000000000000000, 0x40000000000000000000000104044004104d0010410010000000000000000000000000) ∧
ClosedState 279 (0x100000000c0100100002000000c00000000000000000000, 0x40000000000000000000000044004004104d2090410010400000000000000000000000)))))) :=
⟨⟨⟨⟨(b 109
(b 170
(b 131
(k 0x3c55a6c92eeb0675b99230becd527a5ba1a4b992192fd6c9aa6d07e9e83bbf50d204ce2ba2e3d96acd16a6090e7d842e7ab591a1a5050d194cb7ea443ecfa4383cad4876f8c27e932a3)
(b 159
(b 156
(k 0x5f96b2f32c6116366996baade8fa668dbf45aa6665b7c5f96b21)
(k 0x27e4bb9d2148c33946a12b4cd1e427ec71be3e8da4627650c04bf6454f8b8b8c04b52fccd9e8fac90b6a797a659463ca465095adf))
(b 135
(k 0x3f4bd454a128229f4b3f49ea52b8c7e02c923c9da4648e3e8a92e52a5ad9)
(b 127
(k 0x3de46449473b1235f95a3ca94a91472d4446ca4687c4c2989da94717ea1e9098e89a5a97)
(b 119
(k 0x36c3c853ec2770b4460212ea38691e5fb9c5c5ce11296b9e228f94a0bb3b47d13445fad9)
(k 0xb50f325d9ab94dc95294c131cd91114a99a5f98e9b972f706f1e465668194795cb34d93d91a1b2cd2e52e60880b1c8a8f2799824bb342965d8aa268f98f57d3f51d2f8095906d7991b654afd))))))
(b 176
(b 146
(b 159
(k 0x19317374912a4534a4b70b8b9d6e8f1ec638c739c792b99a6791ed111e2985e1f88ea32425c82b9b59e7d8571eca36391ead)
(k 0x1471156af4cb21ee914a85a22246ad4459e63bec36a466ea9aa39f6668a9c8d471e59e1bb5d44626fd))
(b 194
(b 132
(k 0x222bd3ed1933cab99e88a7e879369085725c4b1bca11e58ef1)
(k 0x3c52344c6f26410b9fd5d7a4aa9e4697212f9188a3ebdb9c8c8ba99cad53c0ca67c8956a7a5d1513f33a848f1bc7978b1c023af5ce975196525cfb304cf284cf21))
(b 114
(k 0xd72e51929406dabaac7d6c99a5190a4a98e2c49745c535c91efd0fd66a423e8672848f254ab63bc43eca63381c59a672b4a37ea2e3791ecf)
(b 182
k0
(b 98
(k 0x1b43f16ccd2447b32529111549e25699e6388f94a67dd41b6499c8f06d659e2d1)
(k 0x2426891ea998e73923365532e57d3ecc7374c917ae77e833b44dd324e77883eb2cfb33c4854a67c44bd39d1f088b451a67a2af112e90962889e267888b2cb93c8cf479234452152bf4d74d))))))
(b 180
(b 167
(b 146
(k 0x48cf139c528f6d923c4f6ba8b8ee439a247b34a3)
(k 0xb4aca9ca5219a68d8d29376ba47a6c5ca028b91e03ecdd9a816786745c991f43be4a7b23db2b72ae8898e99aaaae823d9b414cccb404e7b18aad5d33748bdc5cb1575bb3d))
(b 163
(k 0x2ae8da2263add3934411e8bd2d6e68d743c4f3376baba9d20dd8cbcd5738cc79c8b75062e334cf366233d055d8c899eaca51a22305ceb488cb258f2d)
(k 0x32c23dbe5c99688a965e9c66a9ce60911799b274c2c4b5aa978d5575293cd8e6095d304f3688992f4ab304e9444a13acf39e9b273824616bd2aca329488b2c4899a51ba4aba5a9ca3699bc5bf01)))
(b 182
(b 146
(k 0xd943ccb47ccf4a5115052f1b28f8ab52a226795afd29e99996a09926e8c95c4b728c28d8edd2b602f10cd859fa112d95057a2b4cd7891e2667911ead4459efb)
(b 114
(k 0x284858f13548d294ab8096ac90c966bacfb055dbaa57e8a64484dcdd3d92e52bf55699a22d91f6365fa6a9e287a669096acf)
(b 194
(k 0x9dbc42f5cf1925d113dc14301649330b33d153ac7b956232c96399e75a230f0529ed92759b26599efb)
(k 0x3f5ba588973ad41375e2192dd3047e98301364cf3ad1143cf723e858dd57d637e99e759ee88d04f73d))))
(b 158
(k 0x4b51b4444b9463d86d544a31eccf23d6e689116fbf419b1591a32979a2739236f9ab0b157919ba4b86caae9b9ba65a32fd3a5338aa362de0216ecf364df2f4cb39ca547e2329)
(k 0x2969a6fd45534053946487a2a80a332d00f74d65bdcb546622222cb495194f4bd196f1879aa0a5a6c4478a333d7e8b71e33d464bf32cd54d61721))))))
(b 115
(b 170
(b 179
(k 0x792a50535c7892e94a2ae72450f17e43a6a8fa1e86b3c39d1a63ab24b51f8a9ee282cf4cc973da1ecd)
(b 137
(k 0x5fc8d0112e8f9d68ba1acd31ccb)
(k 0x4548f4d4793c51339c2fde23c90a4f48f5b880d25154ccb54348f669014f4cb43d1d17048ab57a548f26a865a1de2234953f51531cf71e59b2b07b91a2a89a52ef)))
(b 176
(b 146
(k 0x1cf114eca946428e6752a4a67a92cd27673ae2688f21a3494959a2674744dc288c0419d6e568a4b1d21a3844e2ecd2b4d19c8f62aaa6b9d2188996464cb484e738dbaf1)
(b 194
(k 0x11517a669ae88b9cad20a6492e3c95ac7125339e32113978a023c519889aed1)
(b 114
(k 0x928f28aa5247c4457433444ceaaa52950ae8cef23d83da4afdb2a52d745c3f6b66badaaea4a8b9ce3f48bc65293c58edd)
(k 0x12529a9673888ca488bc4ad25e2aa4897524679087eac54932cf1235a21e439dfa78c4478a3273b74f74d1e29ca564a84aaaa9ca566723d9a5685fc84a92b4c988833d95293cca16ea6d17))))
(b 182
(b 146
(k 0x88c2ca9334dd0335cf25466226e996fd1ba334dd39d1189832d56dd9d9de2232537456b1c8932e3301)
(k 0x1e2a0a226ea02088d06c6fd43d0110164b74f73d2329c98e6b8e731cd782a1e95866bdd0588cb411f47bf5054662225a8f77a1e80919325bab7))
(b 180
(b 202
(k 0x959ef2d3f43a5ee969e27ea668cce4749fa79a16879eedd0df739ee79a3311)
(k 0x111479dea0a32808aeb721cdd4e46b1fa5b91e3bcdd94d74d12227b91e8aa967382bbbc6b43d0168cb42b5de233393748f4449c9ba88b4602948668ce7791f5d12977acaa4aba48c95fadf))
(b 158
(k 0x25d2d12c23e0a5092e67adc8caa2df0dfa8a0a8fa327b1192865aae8ad47d1542dbed10cd92a460df92b34b788a0329)
(k 0x47e2243aa2df4e437e028acb4a6a7a8ca16aa87b969be688495377d54453534df3462321))))))
(b 114
k0
(b 121
(b 144
(k 0x8b868f69e9bee913d4b952cb232454ef74a5e8fa26495ee63a4279832d8f175347b82a948ba9a77aba4f49381d9ec6d32e0abe99a9ec5d19484f73bd163ed1307b45a92929965690b0b3ddbeab)
(b 169
(b 127
(k 0x2b4a5224b515289a2e8740c4fd195497e951058ba06d721afb0a99495a7da0aef)
(b 190
(k 0x12274bbc95056b7c977790e6baac9b04d8c47b7ea0a74a94e1)
(b 199
(k 0x52b451321cd720b170a594c0c2962eef)
(k 0x45dc3714e42a51a5fa54d715996a06ef44c20b173a54a5e9de81881b84225f677aacd1103709d277a0aa52292945c53344d7468e10779cd5670c5d2943ce944c52c0cf749))))
(b 129
(k 0x3ddf6bd3840f2fd869de709eeb121a4aa428ba06216f740dde21abd17e33b3df6a51393ad131edfa8ba0612d8594a9bc351f464f73a5f64951924b0b48ce940c74c4ddeab)
(b 149
(k 0x44eaea516a54a1c1d2a5549ee828da8ba169520ad7)
(k 0x22682a06a90cb594ce484412a4a56898e55a5214ad131cab3d9d60ab6495b2d2562e26f2981bec1b2a0b7d138b9177ea4615a9f9232d5360a07b73916ad859414a606ef)))))
(b 110
(b 90
(k 0xf707dc5d6a509566b87dc364244bc468a268ca528b9ae7d9d7010549757d4f62e86aaa9090d4865a43c44ef)
(k 0x12186c44973453d44d17575010ada69c678a027b1a2344a9364ad8694290a6c214f62d92e20b013ecef3ada32d))
(b 113
(b 146
(k 0xa544cf180a067baa406589b852f466028799e079196ae85c4d0f48443d16a3a4289c0ca9916aaa4694ae231e8e6ec35e2a3)
(b 90
(b 96
(k 0x7dc34eb1ad290f26e90e80c5c70af29ea5303)
(k 0xa30a37890e52a9280851bc47b3cbad0d10d7894a8d1136e8f681a84244eb3c8d67783cc5df652cfb1d423a1a7da43110be9095d43e1a18e0689bc546cf))
(k 0x7dc0d3d1ec792a4dd0878194240d9e79a1a27a3d8d6f13cd0d569ba062869ad010791690f034b9f407b869f72d1e3033752ec7)))
(b 119
(b 102
(b 146
(k 0x50c0c6545c4fe027ea2263a1e0a999a2c8925b131561a5f13f81a16909de0654588e9131ca911978a261a67)
(k 0x4bc0c7b7ea44a92242261a3d95250b444683d9b4a9828d642b1c2f8ca549122253d1b4fd295b26384897c551946918c675083291c5f0eca1047a5a259e8b))
(k 0x116ef0a1709f65f8da6392e116fb3bd22a50959ea227d9c6097689ac8b4898ead04bbed1345921256064450d40cd677886a94ef44440d2b133c5bea9))
(k 0xdd45a5a35a5c7926d030a9b29d69e9468b8b29ac5331d5d18e9b3ad3d45d4a508f12028891263a94cf2b4f381afcdf)))))))),
(b 98
(b 132
(b 111
(k 0x21add0a9b761a50a668c8eaf353ccb06347996fb49423e0ef7079a2a323781bcd6258875518c5b478a11e51165906092793ccdd3b5052851f43e1af1)
(k 0x3c9bcc1294a92acad03c5128d869821e2e5234df20c78a0a1da7844c14415cae9304ab918f3080b75e6749ca8d42c6d15eab1e274a943a4f344b2c92bb))
(b 117
(b 192
(k 0x59b74a74253106e824926f474830de59906609ca919cc0255e4494eb2a465b)
(b 92
(k 0x57966398c24493237d64df15e988b6379be370e5248cf3cdce8a8769e2493ed66918a7bcdbedd)
(k 0x80b756d18d250735046e569ba4046b334a73742ba787d94d01394df91d4424a5341a6215a6b374b31b4791861a378b765)))
(b 111
(k 0x1ccfeab494852ca8ca5292a8250bb42526364565494a18c82bbc519494e6d70feb28753c4a6528f215841c746f16c40d9e78b7652cb0f783a06829f61af415651d7887db3ca511d6b90cf71b5ba8f)
(k 0x6f3f922b12a432d224286f23cdf669ae0375eecf29b2ced06e73a3d29304ab54ae40cf0f906535c932ad))))
(b 146
(b 102
(b 117
(b 168
(b 68
(k 0x23e99b94d9405054f4bd3a43a66667a22809cf55)
(k 0xd6e5aa8c73301ba3c2748eab1f43c3b84e09d3991e3314c1b0fc4718c6bbd8cf395053a8630bd8f93a199dc5e9cc5e88e4693a6ba7e6c55446488d6478e72d))
(k 0x27b0373882a74a53347579821a6d3a60abd76d644f50941dde10318e0abd76aaa14ae9354cb1d50579d044259e83a1e7290f445e67697a65aaadd))
(b 119
(k 0xe234932230e40e51f769feaa9b4f7245030397ba0a21651414e9488f739d2381a242460a4e9fe81a943de1e749b2829177385aa5648c14e743ddacf)
(b 111
(k 0x19e9fbdc85bcd053b42230f7b9fe8284eaf71f799c67684cdeedd678e50709d394f33647f335058f9a28b94a739db03)
(k 0x83a74d5414790dd355ee74a0a4ea241e5d2768c6a501ad5287bddba5793acf))))
(b 78
(b 117
(k 0xbd68c14e927474a54ff0d1799d28b880b9d2b112a28b86ea0bbc8895682a4a689d291848bfd033ccd14e9055450f344ef5eb94206bd73a1e84a0e7788ba2299b5602768d1274ab2e5e6dd)
(k 0x156ed0ca5596a8f09d7b9da80c5c5cb441a266972ab23cda23c5f334bd5994f1f0a72d5da609724449d254c13a4e52e5a307))
(b 117
(k 0x3cc50501474ef9ea2e8481fa2e4b6e96cff11179a8e76a568b9ca4f5fe84941778445db07404f36e8dd05074d263a6e97a4aa12d1)
(k 0x2a48532c9d2bcbd19e29cdd1ba8f76888a3ef73cd964cacc1eeb33694a13ab92f4cd3cc52ace92d1))))
(b 74
(b 102
(b 111
(b 170
(k 0x4f0d0924717c23a0f24ab6ac8be4b3b415abb3a8be2398c5b0cbac9e26b9da7393b39cf12b6633d)
(b 186
(k 0x753bc8693a738a63fbc50504ecf4be14a9d344ea718fef3)
(b 202
(k 0x204f323c9d9e66b9da939c684a2a83d6422af7889de6ba427f83ab5c4938de6831ee84a2a8793a485113cde331)
(k 0x92a22258be90a0d55111485e221f7b1d5e70d1c64ea661598888e4b988c6242f13ee1a3b8b72d))))
(b 117
(k 0x79a64ff45505424f10ac91d9e8a9ca1fee7468f22dcb411b3125a3e31807d9e632361a2dc0c678c24c9e62985eb9cf3acc7478906859aa3a4bd2b4dd274ff6c8f13cce93fc32de67fa64ed39d9f3d)
(b 119
(k 0x65c845954d40e1a98a3a4ea345b2429688e8e8b681b953d1038499687a427690d16d3b73b6427512488b25aa6676a1e4c882b650f4cdcecf)
(k 0x5650d474974d4b45b0f3239e28a91a8e8b73d079c34613452d40d1d3c889086bc596819f4ed2659eb5))))
(b 170
k0
(b 202
(b 86
(k 0x9d0f3a09da1f878a0e79d651eb31e659859bc45396647bccefa0aec35d3a248e24c9fc73844472cb0fd6684ab4789828aa3a1aeb1474893c45993a65aede6d1)
(k 0xdd078ad54159a0274922d70d9158a0bcc532d8debb0534ea3a56a622d9767fab2cb111989da5d5592cc490f31d1bde6d1))
(b 186
(k 0x3f39962b32640fce6588968482ebb0ad59962cb5544c83c486335d5663794e8f14c7da02448598cc7579882bed0103cc3ef6f358a46d1)
(k 0x21b55072d561a798963cb445d8b32ca59c950d1f83cc4b59d64ff4792724f0d0f365a1a5c92c8f68a0c98aca0f2fb4148d16d01155565e27da02c8c35a32d)))))
(b 66
(b 102
(b 111
(b 202
(k 0x1117f9111b4cf81a32e70cf7fbb4e341c11f0b6e88fc2cff35d0341d3a579c6f306d2c54133c724451b41cf338e5241ccf81a2af710b40d1120e821ae79d053a689ce40d0b3cdbaf1)
(b 170
(b 226
(k 0x3355939d0504a82ce63b8da428eabd0ee4086d4792a364be78b740e45f47a122981e2383e179029d)
(k 0x4ebc4cf2ee8aa4ab2b2dbd410e23c92a40ced211ba2f91eac8388bd7a5792c0e7a7af4afcd88fb28ea63))
(b 194
(k 0x5e951cc751e27717c5d5ee7fa3c374c2454f16688523d7a5792d6500b478e6c8aca3b9e2868ea6310576a0e9494f2ac75334af2f4777d84eca5e36d)
(k 0x2224ea0efb4cd0f4350938ce74142529d1b4b117ef6f31415d9ce88a0a2986ef1))))
(b 119
(k 0x2242260aa69762fa3a848a68d4844490d225ce36a9a30a42e54f42064b77a429692d42c044c45776d94c0d0d424ff43d0573b64818a67484ec0d0d43d0545dcecf)
(k 0xf2af274788f268a0a4e9b2309cab539c78a3a6ca9a818449e6a7d055914c3c45367a0b03534798e93c5dea3a3aac9bb3d84a4272a5a23ae90aba79b286b953d21a7891e27ab14eb3dcebb)))
(b 170
k0
(b 110
(b 202
(k 0x59d64445e6d12ac9d0ab739e27b840bcda2dd1123f93a3c9662cc9d1fdae29c0177859bbcf314d1735ced0f35aa02d16ede41feb36b81d5e71d45cef5d86ebcc7939ce93dda341)
(k 0x2044bcaacd0129c2cd2a2b3bc53c4b6e84a5cebb07f2bacc66778fc25a1ac68235055abc4e532afb3a50119b44599415da128795665a5208159bcd010dd599124b68c7453))
(b 202
(k 0x11e6693ab91414e8f141cd73ccff4790a6c878abc751fcf935d9668acc2831d455e223ae9446021d45f274cb2bd49799f2223790dc47d04cb3cddebb)
(k 0x35c65aa225878c3d1e29accbd0b3a791e948c2538be298ea91aec2ce0e124755d97ad1)))))
(b 170
(b 58
(k 0x6e8fecf3946c996408e647aec39d4f868919f4e72ec8f6c8e767af43991e0e63891e33436f63f845ce6bd11caf23e9e1e4613c4beb3)
(b 111
(b 70
(k 0xda8f5045f1bad94642b28f6ec347f)
(k 0x11c871cc7f23c1ca6cb74731fc425f63f9ee78a768ac68e5375053dcbd1ccedac8871cc7f02685ce62988e504be9d0144e69d2f4da2c8a68fb68cc0f34eab2739dc7f198871fc8e0f76e8ccbf3d))
(k 0x4a9e44493a9e99643b3c7323c39c49394c63b88e4e8a68e91e39a7abd)))
(b 194
(b 102
(k 0x198bf594347f073c057a5a855b9c7d455b28680cc473e9fc636781b45e92871398b25591e3311e5f435677b0995d88d39cd15e83ec9add39d073bcff3dce32bc3c68a8ea1a559fd674f)
(k 0x2cda2399426f374ad))
(b 110
(k 0x39aa2bb0dd3d2b41e34f185661e55e20d12a30cd1bc89799d2d1)
(b 86
(k 0x52912a33c4b92a45f284cd2bc65a3e839de6e9ce828a7b2d0f4a4376f68f4f50d285e268acc2cdba7da122ce7a1f68f94878af4f318482a4689518e93cda2bb)
(k 0xcd5d4873bc53082b3ca6a7a463c8a7bc5667f23c5d97a7895a299de5f)))))))))⟩,
⟨(b 146
(b 169
(b 102
(b 113
(k 0x5ba4a7ca51fd134e422dc26a9225f28411d162d8a922d332f95e638b21391e508ab994794ecc76e84e6ea5b21c792848f11e2617c6116447284fef1)
(k 0x1e3232840ff2d47d4944cca3c88e1da65364774494207791abc9122c3fa84c77886cc7cf109d995da78dd4565db0b20a548a17893a48a27490f1329121c2f15093246cccbebd))
(b 132
(k 0x14a5ea2263aa4ab043ced4954d12489424e98e0a14f9ee893cae41b5da0f2bd1fde2af)
(b 105
(k 0xc72924acff2bcdd2d48b9da32891fc3a4fe5aa9257886a509ccf5d28ca23132565e8f243a72898fe6e98e1333f9e46b4f48f1333f942ef07f32b756a4fd5ef1)
(k 0x38bc4c70bd529aa0fef15a9c250a2cb90af7894a8b82bc7e890998be9f5a95ef1304a56ea448f0c7788da55982528433c55e9d))))
(b 157
(k 0x4146b5481135982a623f22d1320a75519debd0f1689462a50e3fabc44c3c9ba82bc5520dd7899f3144c2370d78a0a75113789ba82a1d46b507968a0a218e6368a3c0d051b4d137513549c2b9)
(b 163
(b 115
(k 0x44a6e12e3354d1274a931c3458a888e69c90e48c793463ea4bcccf)
(b 187
(k 0x52cdac56caaca13cce30c56882d4e9aa428849b4f143cfe06b3cb1c5b11d46af)
(b 196
(k 0x6090ca30a35a98252952086c52955e5eced2d182579b2cf0a363ab2439c66898a4e9baf1)
(k 0xa38abc4ab0a3ac9566099e6e8dd5544322d17314cf5aa1cbd0e64595e9696a2f97a54870b04e3364a352891aa4af3659e99))))
(k 0x16aef10f3156a5cbc5034146a9724e98257878972a130494a76af62bccd9))))
(b 170
(b 176
(k 0x78d24ed5e428f3f809da56a3cdd33c22cf14fd094ae02116bd2fddaa3)
(b 196
(b 192
(k 0x116c59fbcc295b276916899e2ef33c116c57996a4e9aa519da7d86b314a36c98ef7)
(b 180
(k 0xb1a2def3d4acef0895099ea3)
(b 108
(k 0x1091da609b2239e678a42a6cf43f16a799b246a8d17)
(k 0x3063f175e59b27a82bc4cf4b4365de7b99e7d9e6bdace90a8c27aef3b4a545e764fd0b415e228d9f4111ecd9e26782ea6f43d656d5062ec0a5a25a9d99ef73c67a31c2b33c3b16cf148546bf))))
(b 216
(b 131
(k 0x1f6f72e4116875a9525c96cbf048e3e7daa5ee489166f)
(b 141
(k 0x8b7baac51ab40fb458e6ab2bd825e9466d2fc146ab808f75f98e8f9326081bc86bf28c9957a24458ee1f9461d91e14c6b1dd7e2f86e8860f718c056747c564cafc8b3795aa5)
(k 0x3dce180a0a76a840be80aa5ee6ba2a85897abdda56b04f10f73bd522d9ae1e2af4ea0a6a9c245899c05132951f12939a651562845a246d295467d95af3)))
(b 226
(b 66
(k 0x18a891d4cf3b5793c42adb2859e71f10979ae489a7608b9dd051379a4e2ca2fcf54122d2d44db301)
(k 0x31c22d42f3116c11097bb3c6c82b1f68b3b5828a9425c9e65799e0ec730dd6c99e1eed9455053b4f3529e25c8ad7e6f))
(k 0x1015591684b64f33c50533c23e83151156b8bf504dd44db2152f7679e20b93eca51379cf44667ab281ee736cb04cf3ccb9949150a52bdeed935ccf2caf3414ed3c57e6f)))))
(b 194
(b 176
(k 0x3c515364a4a6aaca42fb146242a3569b247bb445aa6b286ca8e5e8a846a8d1722ced23cf1acc04608829423aaf4b12bc1e55eb97685cbb4c70f1309f697aa6a127e35aa62fb0602d1)
(b 196
(b 132
(k 0x4851142c2958250c0450a568caa6fb)
(b 180
(k 0x22aa3304c7365650fc8f)
(k 0x15135bdcfb33cf1087d458267a2a4d8fb3651531c79235013051647ab4405157b87bb04cf28ced4461e22de2404c528ced35d154460a036ab5826b33c17cb16c99ea8867af5468b16df759)))
(b 76
(b 171
(k 0x1f70154d64c52c421cdb444c78b9fcb923c22602bf089286028898ed1)
(k 0xb13cc04a92e4bf4d485a2a689da1d2a91e4fb18ad13fc6d384912fc4ecfb6295270d649d80b042bcb6459dacf15545a168a9f2768559625b564ac862cf55658a2e02d9))
(b 66
(k 0x3dd29354d944c8f28cbf13b6082c67b0128c756c96a5c85fac535354d944ccf8a9f421d82519b21b255c54bd414a32d48a8be44ab2c180a2c415da1e2a1156c12be02d1)
(k 0x56947150e9609e2679f676a2c0ee7da2c8f1cc5f28d423580da651fab47d90e76a2c5f6086b1cc5f28c1dd7a3696256a2db21cc6b2b45199e990e17b8892c52980867c5cc17d8cf51a2c8f59)))))
(b 202
(b 66
(b 161
(b 110
(k 0x405132026ac44b910194b3e7fa82acbbcaf35c948564e49d5acd5566027fb1457a2218daca726ac058ad1)
(k 0x11260836c055e8ab149d33d1308cc04f2708f1629aab507d629522f8da898f14e99e0893cb1513445a2b9))
(b 131
(k 0x1531f3c4b93b475)
(b 141
(k 0x1827baad132bc282ef444dd80a12859f27fa2689088a262d4a5ee156889fd412a43cafd1308885cfe8b809feb1)
(k 0x3b50144c1ef332d62e779f2f136c80a267ca167f9de7681b55f012fd121e48b03e8ac8b80b1562c1))))
(b 90
(b 196
(k 0x778b13bde6719b30b162378b16c821d46b53659e1bb0f315173bc8744d82f7044b15b25a84a4bf1f13b778de6ea2e1da956560a261b2471bca11def34456301)
(k 0x76b04ad27c8d284f10f15a962f31822f9b289880bcd59789de1fd59284f13b4d958851ad56d3b59e4714a8a9e25e8549174a4dd529a301224ff6099e3643ddb2165e6170f362a23291e6d13fd626f))
(b 131
(k 0x4e8990cc83568be51c2c1e55e5197e6e9b20616096a769b33120d5af7)
(k 0x4550e6e95a4cbdcd103ca94a91b49d5f8a5569a22fc043dd121bcef2b51b3e50b3b4ff528438debf588bed93c413a6f588f236982579e251836b04332c44717cf106d47a0d5af3))))
(b 98
(b 210
(k 0x2bca116ce3054662792857e3795a246a957837a651562bcc0fe129fa2a4ca52aa90e14a6f68b041bd5278a1a608a1305a26795aed)
(b 226
(b 132
(k 0x19ec13b4f12c41626faa90ef30b12bcf17986f16d424195a2fc7f2258301)
(k 0x5fa952f434b133c9aa9278a265882c6aa6f16e5256c542950d20cfe0f8e656b1c18b3374a4e5961a47aa26789d2bc545e22da2658b14fb2b5e709))
(b 132
(k 0xfb52ab2c13c43ed09609e636a26488f3789633107e3a8af2fc7f384c180932569230d)
(k 0x33e5e9a87c5954aac8c1569626ea270919e17f392b4dd29a0c07f0915eca3f8794795a67c340fea25899e399ba6f))))
(b 90
(b 110
(k 0x4262e94bdc62bcc870f28b8b621d173155184837bce5301151aaa1a8a8562c6d933cf18b8c19490d689e6fb)
(b 182
(k 0x7542c425828aa5278bdd0d03b6aec1529e20ad7bcc56747c8767becff0896c831df6d91314ed497db054a5a89f97a5aa85e301)
(k 0x5abcc4357a434f333f1aa330551345752026781f70b425463cb3d6a6391a0f2a521c5f2258253)))
(b 163
(k 0x54b3c4797294891b2a4ebccc168a0c470f2829b2609e20bea92b4a36794b59060abd1256a0a6c8be51a520a88fecb0928d2952887bcd053652958a2a2a3094a4bf454a3679e331)
(k 0xcf44449d52909470517e689625494656c34ff)))))))),
(b 146
(b 102
(b 117
(b 144
(k 0x46de218a665f92a8897c2fdda7727c9f9de44a72e9)
(b 74
(k 0xff2351d5e50d0dc918ee8e9d29c899d55032fd042e9124191abf)
(b 44
(k 0x6e5b194bd0af2d8a2488ca770c74fc5a112328a20144c8da49fe0a29d1d45d236665f0e63b828af4611d4fa5a9d2579363ccd911c168828d2f53b3a5124f)
(k 0x3c4612751d23a5f9364913b44aaa32c8c02e9d26c9e1b97aa106e2782e1fa267f97e75))))
(b 113
(b 81
(k 0x22d122f24c870da188822f82621b23344611d47e1d30d1b80a964511845d1b45e7f)
(k 0x194328db0511ca1244112f3415c219922508c423a1e1b89e789220da3924cb650a2c4145b2f88e3f89f17cca55063994474495e498ea26691a24af22c753a4a2d5))
(k 0x35427e653dc9291942f114a4e83aaad2331ce33a45f6eafc63a26489c6919d21e9c2369b20baa1224c71b42d88e91458c71b491144e9384e3264aa03993c771747f50bc53a02a7f284af2fcf2bd)))
(b 120
(k 0x4693abb0796c8da309227893aab0dd275825d8de9c9222243317cf2a50bb3b65e8f9b29d9e67b93a23c9d3cde20e95da3c910559445b1551ef127646af)
(b 117
(k 0x3a5226f2946d09dbb522af2748ea84122ef06c2753b778f24aa229f96e82385fe35857bb51d3cda2089578bc16d127fbbce11b82dba495284225d2889429112374cedba9f)
(b 99
(k 0xf3294913841def350932489c6b90c1af922af)
(b 93
(k 0x99bc4d130cd9444e938ce1354a52f4ef0ef1e53eb53043c5ba6ca5e9d9aaaf)
(k 0x2725b4990e4c91eb51232bc9b284fe6097a5c8e6d13641eec30dca51246d31c992855f385b21fcef0936a9e44f2556a8b))))))
(b 141
(b 125
(b 108
(k 0xfb97cb53157d1f4653f3dd113bcdd07dbe65a9da325f8cc5fa0c829baa393aada5e88a7a415118787f2750f3763f1d)
(k 0x1191fca510e7d9ba55afd1d2ec5251f415274453f465235e89e91d1d3cc730dc95a3af92fcdd5d9eea3))
(b 90
(b 110
(b 84
(k 0x1572d4451545d75435450435f6ab968508f2ab18a894ad11b6d2c16d19799464a8a0a262277cf48ca2a97850bcc89a5a1f1d)
(k 0x1193ec4d13d2d8be238ae37a744f5de7d95a37a4c444b677a3a4b4ef4763227b454754689))
(b 108
(k 0x28b5f4c4c340d2d5241f749a5a2a97c3452cef4bcfe719bb1d)
(b 107
(k 0xdd3ed2d3bd1d0a37d89e2e9123caf45b4fe969468e93a7d8a0c0d26869bac513ba092286a3a7d89ddb5113ed0d4bd1d4b4fec3)
(k 0xdeef27c2262232a8a818eea3274315125e827a746527e799de23a3a893fd46bb304c3))))
(b 97
(b 120
(k 0x1ee88b8cd70feab186f30f72a8625da24dd)
(b 108
(k 0x51be4f33750b3bc2c5f257a76859863315396a9281a5f0d0f33f9f26d922315f71d)
(k 0x499cc08e2ca7d8a7f244222c53fabc4f23ca3035bcce35192a50a4e47aeca5089276529d8798cd6548ca117c65519f6b1)))
(b 181
(k 0x3e93f113047f23c93314950953f91a0bb9ec44bf48d12b130c910e33754a62976ad1577b94648abe8ca7e6b8629e47d1d6224aabc499460c37b5f95e3a986184891e58a6a922ab)
(b 195
(b 76
(k 0x7f3141fc5a4a5766e95e9f23cc31f65594abf1122253a4457e3549d08977b1523284feb1)
(k 0xad1597c85b2addec69062ecad276225fcf50d04edb652146bd2ecb1ac8f92bd0d5697f2d18a1f2bb2fcdd5191e6194a4f95a86c0c888274bb2b6a6f9bda4e7782c5127dc44e349d8a9185dbe5431d))
(k 0xff4e8da1bac49115ebf27c0b6b111d3a6a80bc8e2da3a4193c5f1ad764f9ba5fa8c469c28c9424e8371145913d064897ead))))))
(b 121
(b 108
(b 186
(k 0x15747d233152712f7d93a62b8d0f51d0b41487b6c0ba8b3f8da5faae5dbcc3452f95871a64913ee9277a2ae9)
(b 86
(k 0x6346286e778ee27cf4c3374fb)
(k 0x45cbcd131cf91f6639172d5151740cef18a579ba77cf44ee5a9e9c24e9f25781fd324598f2d30c4645e3fcf68a5f8cc4d9869da5e18ae954d3b4ae5a818e1184ed041969da81d25f70d)))
(b 120
(k 0xfa932ec6131c63a74d11324d93aab0579e9361d2e13b547869032246b43545198e92250337862ba4db3ce3aa51f63792a468da91a0a3e9761763cba532b1)
(b 117
(k 0x74a444bd12459327dac4e129447c6d385e66e92a05b62a24af374ef3fc8b749da9f)
(b 99
(k 0xfb3bb8cf30c77da3279aac8b294c32f4e1)
(b 123
(k 0x15d160fea101d97d16368ee615593657a4cd102d8fe61749e6369f6132895b50308b1fdd32d5a87d3455e9f052985d2229b6798da7d8fa184e309e276571ba246d1d4449c6289427f3ed16b1)
(k 0x798e9fd6a48a7c3cabcdd))))))
(b 101
(b 186
(b 159
(k 0xa328b1d15464244c5998de3e81fece51a76ad63bbd2b)
(k 0x2329d35cdb4155f2ec5db84464f24ebbc459c24e8f238d76558a8cbcc759d59454d156bec31f1f49d76056cf67694c2c2e6beb5c7d1559d8a23ea382862a2cad1e51531e322e5c2f3))
(b 181
(k 0x7b9fcf282a8cfb3749113b78a328287a2492241ab4b9384266f13fe8a9da4a146568c47f1e446de27da2cddb693b81891bcd134ec8dbc67a1e3594bd6b4151396b144b5e2bb)
(b 176
(k 0x70bcc415f61c282bb4f345d2cf101baed466d84fd22f14149d47d5ac728e818ad40cbb595677d98a6ea4a95cbc04f51bc536146f1819f670a4a0a9af546f12bcc5292fb36e5ad1)
(b 161
(k 0x1469309dc0cb14593a8295a8c9c25dd2cbc976c718a819464e976829c28ca72d10a32ecad1fef24f8f2619c22767928d132ecad2164f8b698a328da2d8b3d)
(k 0x13ba598f1746d7d4bcd10a32b46fa5a5e15a33638fb314a368cb4c3)))))
(b 161
(b 81
(b 132
(k 0x86916b12e4b509dafd5e5a95a51c0cb1858ced8a7095a9ca225dcf48fa766d9aaaba4e74a0a519c31d)
(k 0x2249d94670a32b552c28d12bb0b16aa768297613ab12fcaf2eeb213b2928ce19ea644a5aa5d9e25797256a465f8b52e6322edc315))
(b 76
(k 0x132d5030a2d5652b14c7119719565c97e918bf63a743083e8c49f3153a9dabc314614f93635844563292fd3a18b292fd5ebb)
(k 0x4653ae3454d710b6a8ad70a0a9d97e9913ac723a368b65f9362651517cbf1b48b31d4656aec2bd5a5f93213d56b1cb12fd3a1468ea24af2949d1b47d2b49b2fcc75d98683)))
(k 0xf12653b03a6570f28e5a92acaa09493e63a6da06d121ec70c6ba4d74fe5a51d538e98e81cbc35ce94c91676888aecb56885aba62a6d88b3e58e13ad728c9131c7493663aecad41c153d))))))⟩⟩,
⟨⟨(b 82
(b 147
(b 123
(k 0x1430108b66876409324497eab4ccb51165093e4d8de2fd4ae337c37d7e06fd2db21d97e633ed01195560e7335085fa95e62933d37d2747d17535577189dc8cd94644512381a26809956aa7)
(b 165
(k 0x3ca36a72b4a124d270a59097e53b8cc74cc809565a94a4c94ebd2ae93a628fa66b383b96b2d6392d4ad2347d674dd3349e429d)
(b 158
(k 0x11345a9c8504994f2944e068798e6fa74c915996a16b6a2a89a06ad)
(b 193
(k 0x63a74b527c7936cbd08d6d9165e889c9d3a8c9bea7119648ca5e92d224db3c91a2e906ad0db3ce4696a428d9be8a852cf301455c6a5)
(k 0x2ad7f010bf52942e34cc22d6a89a9c49e4617f2d49dc64b6669d09dcc55a17f0544cb55053321edf5382254b0130d0544c9b22d0f39)))))
(b 132
(b 113
(k 0x232e34e95e872624c93aad0797195e40d8a4ea7c3154d2da7a4e8628f27db3d13294992e49da2885b149d465bea7)
(b 109
(k 0x19e719e683a1e8f9953137d3319e62a044aafc26e268398e9d14a8c9e65e9bf01)
(b 104
(b 146
(k 0x9d1e451d2a9cb9c0c303679d2c5)
(k 0x7491d3d1337397f03206438b613339c0d2a17f0326d8b6d4e52528e1e43693ac52b67a959f60e962c1cfb21c9da6a0c08bc1b9d2a6682560681334f2205f611b194958a226e33153b45))
(k 0x83a74e737c9540ccf30c66a027493a37d7e63a06a526c43e9a27b316e842b8d1940d4d628e35150333df6ad))))
(b 122
(b 129
(k 0x7f093cbd5955bed134e42063b404b1459d25297add4ac16d3a3f8c2af)
(k 0x2d4db1b4fb1d27d95e64a02ad0dd3f8da7d8d67c90a4f8ab579127196a03346b6d5ad9139879f61fcaf535291164cbedc6132fb21d4d254ff44caf4a5b29d))
(b 107
(b 187
(b 120
(k 0x132dd3349d1f46f0faaf31c3155e7da72a71b29c98adf)
(b 141
(k 0x19ab11fc9d2b424e072329cdf0ca6faae99a3242b141b5016299a564df4b5ba4293a207597d9de8b)
(k 0xa095e8c95ae7266c53ece90737d95e3edd250a82cd136539163ed67232939f6e731c6a15ecd16cee1cefb7f992465be9d)))
(b 182
(k 0x2bc9d0d99490ec52b5393bccf25a7396256a6267bec14793cb56555e024b53a28f0121c8b6cb344a84cb3cfb539f26693a578df2750ebf)
(b 192
(b 123
(k 0xa2b39b21f8b6a74c4bf1fc933749d13a066bf1cd4e6e8379547f2752679a645b52d2964e4aa3301)
(k 0x2fd553649d37c6c97e6f90a9893aaf091a9d1566bbc24e656697e4e8cd324bf29e66a8e5fc065afb073668fe2657e4e85d67b01459bedd))
(k 0xbf4c90f4d494ef37c1165b1fdb24e877b64e92759a2aedd4e57f3d1ba5693a508e97d95e9c873274c92026ca2cdd66898ce5574157f2d))))
(b 177
(k 0xb9334d92d4a71f653a74df0539e46d4a90a4e9f66eafc9586677a8a7d992ad)
(k 0xc93145293e53a74b109d539624590ecd1f666853b658a649fc3ec66ad09da394a0a7398ff4748d392152a275037d837c66a71dc832d58abf))))))
(b 94
(b 132
(b 146
(k 0x25512a72acaf17c09c90eaf0971a940af238495ecf0a3aa49d43dd280a4707)
(b 98
(k 0x15283554296aa89cc4a75644e97e538fe438e92d95a39db4c9074c7e0e52a2a33e62aa9934d)
(k 0xab4e4950a783956678bec544c1dabcdd13b41ce9368ad2fa6215e56b151213374aa4852b4bf67841d525f95a8323f31275593269a6b29499912aa84062ec53748719e5694e6b9ea2d25)))
(b 147
(b 123
(k 0x29c712849937c5f214076aba5a36719e64dc4c0b9719945522d4e4c855558b52b50a890e3329b2a0a4a8ba028d97ea5)
(k 0x3fa94ab50513224bf052a6c533c84c55b5126cbf22d8d35a526fcac449368b846eb2a581849d569d294b52fc8596bec4c55a2d9592fc7381a2615915cb51643dbeef))
(b 107
(b 192
(b 123
(k 0x1b6c9cc25ae78096d31115749025a8ee2061723849e032d39a2d4d26c16d9e39912df)
(k 0x749b26faa4c92bccd066e55592765a8b8739ce06a6936fb13a398b69e9beef05f458ee3f87e2d8a6a69bedd))
(b 182
(k 0xe63f8cc96a667f96a4e9b2a096cad11f8499a7786cc9d3953d334c5417d99e8b02b2c584c7db29699edf)
(k 0xe79696cc90dd6ca3243c0cc522c14e5b969be22d2d16d4d1b2df8fd44364fe6fa8256a1e0c62f85d0f1bc3782edd14cef45896c4ccf2c4ef1b26293a6491aac9fe6fc7cb73d)))
(k 0x2a24dd358d4a48b1294595a9897e9ccb46eb7c36e62a39925f8f24aa721d9de6fcf4368fb5298a2f91267a6216aa5314ad21cb133d169c9dea6852aa49d314e733dbf17))))
(b 88
(b 122
(b 84
(k 0x5b46d2758117c17d3a0c6b3448c25b49422d66589bc20e534e956df0da4c9364f92a5c9625095ec9)
(b 144
(k 0xd94f5564aa2cc928445a94b92bc8985cb8cab4ccda669121f68b52a74928c60594a2f84498d1f09da3a94562251317cb613b1f1c6a52c44ee173d44d16b3)
(k 0xe630acc892bc39825ab3398cd3d36833449c22f8c952a742764a3992509cb653a734f4af5980eeb34e8cc5b3246145c4c598da4499a4d93e7092a5c9564295e294b32ad1f205332bc8941d3ad1)))
(b 132
(b 98
(k 0x10e12df03cba51252a0267db49d109218de6789e45a2664d54529becd906b288667a0e8999325)
(k 0x5494e64a260c936a9c893594a2fcf5031125f9c66490720e4329523384c9539ce67b7c52956554cda92239933d5f4328feaf9c26694b6d206aab7d4e8b))
(k 0x9ea2cc913a458ff1729d0326c3f96d0a2c4d0f539626e93b3d4597e6f8e614a8b2c62eab09294d364b46fafd25504898ba260b6a703f9ad4a4f97e89b243254e5a8a22fa2e7ae1)))
(b 122
(b 165
(k 0x8b1ac47e1210645a039ba2a06648cc5e90a6494a634c4569a23699a429b23f87f6483317c6b1fd3a1568913a719d2a541d1755)
(k 0x4ed54e92a4db364df4947f1b2953349190a156d9649be68842a94d95682694a3341d3aaf))
(b 132
(k 0x8f99e4acf4c92768f8dd18d9e83887b3c8938d079ea2d251cc4064a3581f22545326aa39a6c38d4a67871c7d076ea4657912df)
(b 147
(k 0x1173bd3144a2cc90893ee3eaac0d4d26cdf1014d8d6404531249d2d4d9459bea5)
(k 0x11739b7d0311796a7a679128b26cb106306c734cd173683754158cf463535032d8d91cdbeaa83794b5533d3620355074d65f66eca5033bc3ec67170a277a8202e29de5ba8bcf516ab))))))),
(b 163
(b 102
k0
(b 121
(b 132
(b 180
(k 0xfd57b34cf551554e5fb7d22c16e728ba828d9bb3d3bc749e62d9ba465012f49d294e34582bccecd38d375d)
(b 174
(k 0x99912266a9678909d31f1d24ea5c48d728a93257b3e9a6b2aca5090d94e9529812b4919d292df56d67a6c628da5c95e559524e88fbed152028c9d28fb8cc75282a6332343c793a474bec812bd9edf)
(k 0x22acd40467a2aef38c10eaec04e34f57d33d161f6a5504cf6fc5cdd)))
(b 147
(b 158
(k 0x2d5f717465031237ea26cd0b1cf616639b294a9af94542d51f9e9be94b02818d9898654cd172e53f4565b09)
(b 123
(k 0x7ec6d2d4641fb019ec4ceb49480aca7ea3e89aaf17535211f2558fd4a6025ac0cdf0892955a2528b16d6255a06194892e4a9294b52b65a2073d45e2709)
(b 165
(k 0x2a32d485554553f4a48dc0c7b06fd5e12be97aa091f294878082ad0f632247b17ac74565b17)
(b 88
(k 0x1bf092262392e5fa564ce1e58912a6a433d16a4594a6f90940d3d5f541334b1a6695cb68f17)
(k 0x7d2945b2252144c17a9945cc7259172d5344cd12df2268b97a6f96a7b0bd9e887cf5291fb4d7c9be908becb56537d4d4a6126b)))))
(b 107
(b 182
(b 88
(k 0x365164e8b64bc040e68b6c98aa0aca6dc24f909719496cd)
(k 0x2b2739bf015050906d2a5b24053a429927ca543383db64b54b9beaf29684a66a0a729b86f334e74cd39809be579f2c50d984a829ba9222d9a27e8daa699a0b5919b472b51996a26ef))
(b 192
(k 0x51e12a92741172784beccd171819366fabc45a022985639a4a9e8b63dae25c606a6a126fb148491680a064ea2612345bf5094f59aef0a99f35d459de3d8676fa9add)
(b 202
(k 0x96c253925a81a552104ec0d2e428ce87a3275a42af3e46690384a3275a2656a5a33a42c5091abdb280a3266bbc87a3699a42779f2dd)
(k 0x7da5a4a98a6ec25130acb149d2b536459befd2022725b26e1245a26ae9f26ec3c7ea4a96a427786f9bc673bc3b16cdd2c48b01732cb49784d4503))))
(b 97
(b 182
(k 0x5051306ca55525298a4e8abc24fb5aa2c314fb80a125a99e4a97a9b9f30311f7199e62b7c549ce9c93a6ca0a4ccbf364c94a84ab65de4cc776282f66663d8d0f225f72d)
(b 177
(k 0x19a6e9e7135452906e9ae7aa6a5af93ed212769e8672fc974f48bb2a528f89c99c392e49ccf5513ee5b09)
(k 0x75be51b42c9d2fccd4843bd9b032526698aaea7277a0713052a9a9b2c6ca4bada459be8189d2b49722d032fe7a6289b40c6b37e5309)))
(b 82
(k 0x33417b015694a719e43c9b24ea542e59a4293aef052c559a71a268194256b1418a81569ce2d90a4b840b14856683bc4c5126cdf535034e8e940d4d4852545d7eaf)
(k 0x5cb34a93e4a5274bd09eb3e124392a2c58a81894b3ddf23087589de5692ad9113589f29494a43a428bb8c1f85f8b6b19e8a5819beaf))))))
(b 132
(k 0x22b25464c743c1c5237995e8a98f0957488891a1ecf162232a92c49d35bccc7848f61ba8148caf4651533d11899927590f8ba433d1012bde2266f173a464c9e69d9525299edf)
(b 147
(b 158
(k 0x24b152d489a12f3)
(b 123
(k 0x25671942df32513294b12a4b5264eb3347ca2681923405326f98ef3)
(k 0x71b7d4d40c45e127eaca9ec05332063996a71a9a99a42449155558e9543cf311764a0a90a668a9e64252d324d65b9652dd172a4f3485bf2b)))
(b 167
(b 129
(k 0x45c7795624b23405135b88ab1536eb31d0314a57a2e439ba27aaf21c8f89b24929de89a0644d1e44cef40d3d464dd3dbcc2de468a95e247092bd361df253a5193da06cf)
(b 153
(k 0x24a8cc4c9db25170e984b7c0f28f374a22fd022fd42cf)
(k 0xe32532b3c1ab3b649d70137ce931423d5243d1921257a228caa59e5098a22675a12991baa16abcc87b1c4f55d94a76274c5849f25fa2ee3)))
(b 107
(k 0x6dbccc72bd0112e4aa52439bae70ef7990e8a847adcc945ccf0ca42a5d5ecd)
(k 0x109679128297ae721282b8cdb3acc70f27599ecd11145d9e75a4a63a26ae857b3cc7444eb9694d3e411f4d67a3e4bc251345c33df279a668ba233d1116496944533679429098e6dcb5330f)))))))
(b 82
(b 170
(k 0x314d745d0f2f4db0e7949de4fcef244c536ce7ac95a89afa2932f3346284bcfc9d57a1e56b644ed5e89b9ee2aabf42d6e28aa7e6f9fa3584edfb7162a7a6daaae1)
(b 194
(k 0x1b6b92f4a53a43be0a7495e1f70547ce92bd0f739b62168c9b71762aac738899df57315337498e5095ed10eb628f93ad75454d18298e1a3258cb5c45dbe8a9d2759f2266fb3e6568c9b6e1)
(b 202
(k 0x13b6cabdfa87be43bcdb9da33170a0bf55e6ea1e8bc4ce1)
(k 0x7eb44eb35c94a3e70a4a3f4d1496266b9d606cbee0a9498a9d99aab2f4fd3862f6d3bc345d2898579de8c9232544dfa708fd0dd3ed5657b9ce314a7eb862edf))))
(b 132
(b 103
(k 0x2a49b1e49d414891be75957455377da4a46b84c73bc4b5f64db5cdd1569691a8a8e13edbe9e9de92862aa536e9)
(b 96
(k 0xbd2343a62a9bada22afaab1c2458d73d494af0e7579c2749724e874bbcfb2bd572d)
(k 0x2b457284bd2ac39dfaaf0ab22e3e2e5132a4e12acaf6f8ad385373148d274a10a173ae4229d29baac2f5ceaf969b45248a629de8c9164683855a45559425793689)))
(b 137
(b 194
(k 0xaca2af959454d6599a0abca3262c250331c416127da327098f170e14662b3d)
(k 0x2c51b09455490e17dc5c3be5246a1a0dd22d248d8bd7462ada7582358ab1296129b05b579628b862c7e2b3d22e4a4fda498a8aa7a2534948d5343cfb3863f03))
(b 147
(k 0x6b37d2d425174f481a2e9586fde5034f4ae87055d322bc5d514a69240e2a84bec576a286a268b9139ea4a22d174f65a45c5723606c5)
(b 107
(b 109
(k 0x6d9ea06c52743f5b2258e736e0674a5cdf)
(k 0x18b1737c5e5b274a5222f053a5de6d88ba2d2d1cca53a48962c54dd1d21496ca2c9d4a896c5d3d4a5de22f496e894d250326f2d4953d6291408b7ebbdb26d9d266825dce6ca2dba8d))
(k 0x2e65adb2f52b40cfb073a2eaaaea56818df77a7a4f49b62bf439dfa8294a62a06315b717)))))))⟩,
⟨(b 132
(b 146
(k 0x6d07162a9e99a1687863c8517225594b50f08fb9d8e8394aa9a1f4d86bc48391ef349418a8f28c6d1e40ca7f1b58b255349d8392533cbd23e1ef7122122bd789ba9f94a44abe10f5ece4d59da0f01)
(b 194
(b 165
(k 0x1214cc1fe430d23d014643160e86b9c1b632c9)
(k 0x44c650f33c8785b68f33464bf83850d6363aa6e71535ec3e1a8dbc44369a948b69d863b9c89456325fbe499a5ec7a228c89128c6d3243160e24ceca3c65124461f01))
(b 98
(k 0x24b074048f274913ec3f9f70d10d44db45b09d889ee8a9da879e67d8b631c6f1fe1b4d)
(b 202
(b 66
(k 0x78a325fc1d1748447a6618ac92c632f30c52051935a2e5890f5fbdcf90dd58aae89a0e41c2bac5173dd1928c8f44a1f01)
(k 0x20e378cc13a6f0cc26b15d5213e4c9083e357e5691e43d0b23c78c051307e621e69d40483a22bf3e4de41c9d3cd3306d5d5e685a1e7bc6501649ad17))
(k 0x20e3b14c14c3b839f67c9bc1bc26588b613aea178bf16cad29c340858c93ac983a227da1e20e6f5f83cbcc3cbc4ad3e4fb3161a6b)))))
(b 137
(b 114
(b 76
(k 0x53487a1aa69ce1f5b27f3a4912741de1d3e972429d2bf10f3694a788c24890a24a0e33cf1295074eca447cca47a465f9d225a6d294b141d3aff)
(b 153
(k 0x42a0c8f1fc770655597e0b65323d173ebc42acfeb110d479061f8ee3f9920927723806233559fcbf1f4472d9ec0fa5b47a1a89)
(b 125
(k 0x32aac892e47d1840ad86bc4626d)
(k 0x3552343cd92c44524623c4733c6d20c36a1a0f9123c48e1fcb65332416d7e568ee239ee5e3651f3c4ff1230cca68bcd420cca2d88e67a767a7d13b3d8fe2391258a0e99))))
(b 170
(b 126
(k 0x565415343fcdac8ab2a08ffa7a9b3d0df2901d9fd412fc2e43839c7d2bcf52121c5765)
(k 0x1f4d90f186ab45b1245195a3fb551912178a228f9e68094a83a329d2440b6bf2b4d92849d464f613a5fd660e869191f51b444ab234ad78912e7))
(b 194
(k 0x5653a9496d19364912021b26d2752953c917f9e2c91592d9fea309d2d8de80922869b23e5010ec9b48592479467f0923791e1fa9e0faf11252131ce73d89650878c3ce936488b9cb6bf)
(b 202
(b 66
(k 0x3c50ab528c1bd62679e29d404d91073fa824e88395dfe80b24909e2589da809de7c9d2bf)
(k 0x2951924420c7e6d28c41836e049d7889d58afc3fd225697e4e883a252136b244e8de51ab27f841bfcf1222e706f83a757e234c11f4b931d5a06d8fc1cf113b0106d8fa2e3081e41bfd927b))
(k 0xb6ab49d1fc7f839eca56c1cff28c2fe0ec7294d60f163c34ad3a4ed1923f97ef9073afcad269e26a93a52c1c418b652bfcf74d)))))
(b 157
(b 102
(k 0xaabd1e4d52946d2dc8198e6796e2dc7b33d23ac91c8b8d6969f6a6850b9cd933e0731103908a656ab21fe5a35a470d0a7678da6c8f66a96c1b5e20dae72d4915ea0edf)
(b 114
(k 0x4fd65264332d4a5234b9355232841b5b2508a62d88e3baaccf07f198926a9421114a956d97383e956d93a4bf37824c1d03404fb2d4bf639ec112e7354b6378c250a0e3f9f6788f2266f16790a8f)
(b 120
(k 0x1624294a6b23c31e0e889e691887c1d212c4ff48ce99e9ec31e3e73a225ca5e8394303)
(b 108
(k 0x1254d0acf129453244fb264cf0da9b45c8f1653591e0ec0c0a683369f686820cdac72e49914c921b4667b)
(k 0x5048505e9edb29140cdf2823ca665a8fe8099e4c9b24886f9b49126d035584658e6b4b4df3650a0c11bcca6d2445b11c8083a6e9fe571ce6f98e4d9fcfb3db248f)))))
(b 177
(b 146
(k 0x12d33c8f15471124b51e4992144c4995ba7655a9a368512d4992acfed52f49119e2368ba62f14b56aa6a1a799d2808da44c7f5e9fea3)
(b 202
(b 82
(k 0xa32fc47047ab4bf7b9e27988f3120c2dd1e1385e238ae5b1fc162d55b97e3c892429226f05fd2c9d40532789e6738fac9)
(k 0x1590a3989ac831bcc92ac264669689d264ab379928b90658adc274de3e94e29d462b97e0a3acb54bd3647f274bf479625b))
(b 194
(k 0x7f2449d1f52129c4a56e4297e3fa3cac8de0f8fe2967d9ed9267a6486a622f56516cd533c1ed4e3ba86b2a3)
(k 0x9926a33cfb185154790a518a345dce45d354cadc28c6d2c471214d60f764a64a317e7928539434f61bcab4e4a35b9e34d))))
(b 107
(b 192
(b 146
(k 0x12d7fa06e70f74fd8a91bcce9)
(k 0x518cc4329cb71fc246060cae73f90a218c71fd6e4713a81881b749d5b936969ce0f9bc4f6063fa2e4d8368ccc51254d4f49d26cde53b248a9f27f9deac9e67da0664881b7489738d5214913254e5b))
(b 182
(b 84
(k 0x1015352d1bcb73bcf73fd033ec2033d3d8b65bb248fa2a91a02df)
(k 0x3da8dce64ced3548d4d2dcf70e796a42fb05b40dce519ee7da1a64d04478865b94623992ff1033c5ce05b1b5cf3b3c60239df6dd))
(k 0x7da753b37cd5364c908f629aa6c9927d94e5b18a2743b3783e5389b4b50337d92869b48188e379b22da1a6f87fd04d923d0d739f67f09d799f66c9be1edcea3)))
(b 102
(b 187
(k 0x11946d2f3ed210bf2da9d0d0d95fa64484f34348962b9ca088e81a325f903534e74b61ac711b4cd0d1958a20f2339d0d6399e7497adf)
(k 0x9d9ed2d07703cf696cc4b708981a5a4ea622d59e6c8acad4c54c4f64712d73c340fae721d121135953a425b103435ce7b9fe1ee3bb14c71b60e48e02df))
(k 0x1f67f9ec1b2ff3693a2b244df02c19a06ad0569ff3b41c924e922588b1225f6404d941cdab7062adc6d839be13a7123c953d9fccf))))))),
⟨(b 122
(b 169
(b 96
(k 0x2742129d1be84b849150ae4d9264c128c124916c8f22683788ad9284fd304993fa12284d94eaac6b038b5491449f222648b7d091f4993f85d4bd3d26515424c1294c2b5)
(b 103
(k 0xf251abcd5244849428693a48a0a3849d245bebf)
(b 89
(k 0x17e9928d154f48321a7bc24910dd2458a0ab7cb14fe22af55fa126f06eaad22708ce84a263f93a6a96adf)
(k 0x2bd8b0b274ed3045aa3e4e9be5f2fc2bdfa4c9be558e60f2af5f96a1565d284ed14257b7cc12d4fe7b))))
(b 157
(b 144
(k 0x4bb64df3dc24479558c28a97e5a8bf529470512e44917485114d52b465ea98848cb4d7869ee285055153337d5f1130b4450d8995eb3)
(k 0x5abd41bd0f1fdea0fef75654511c753f48337d3189acc5283fa246b504fd599b2af4150d))
(b 163
(b 109
(k 0x1090dd598da608ce89274425e6609bea51ec42ca26087720c471fd6713)
(b 149
(k 0x1093756a50a5ca3044ae542c51729d3644ea166ea228ca2a8ba76295ea0f32393c75224731fc3068e9593685a5e26b3)
(k 0x2cca5799825ac244b9824244f52f132946f415e60799d6265591260a5db2f900c3134bad62a8da4622688aad274cdb2dd)))
(b 175
(b 164
(k 0x28d12d72d4af04b9fd665293a5095e44b8c4ca1226b4915399c4caf59a0af31222571335c8946d11504f359a625f946d9)
(k 0x293174b4df6ea4688bd444dc61b3234247f2755efd013b47598fee38989d1c628eb34ead3132be12f3))
(k 0x1faaf18296a2a27b494acc1449112acc1414b93ccb516a59c552ef9)))))
(b 98
(b 164
(b 96
(k 0x2ccaf404c138c89182a68da849767099c3f5825d98e8a9ec13d765989a178fe3aa8c4065e8e9e68287f4654d8abd44552b63a02096e538d0b45582d1)
(b 76
(k 0x1092ec6d2cc608da15ee55db44172891b632a6a127090b2bd766705362952598da7a8d92bc45552c118285acd4a7f)
(k 0x59a3aa31128e94d15424f534411233a26af628895f813e16a3275761130b0fcf52fd662ece31d5a283)))
(b 174
(b 163
(k 0x1211b43468233a243456657947134e4226723f9bc9c9828f871d1c594fe68ce55952b7d2d0892995e688af14d8238caf97814ef2519a33944e0297)
(k 0x11348531414c6abaf306ca5cdf52a1a8fa265d84bb050d565314ec2eaed4144c4fd768992b306ca8979857aec7f25cb928dd301))
(b 169
(b 180
(k 0x54b7c6d1e4d1274c11fcab28cbb)
(k 0x172892bc1525d6fa3a379fcbb4b425d5e2e9768791296897474fd344ff490bb41d049d97e15e972fcd64e94625e5a1824b94cb919c4b8ba879123dd952d28cff0d))
(k 0x7ec2c3f8369ac7f07f85a23137ea82504977ba5a3f5414e4768fe9c8d6a0c44242ed4bcb5eaaf28e899da2cc7f2941fd2f13505fa87844accb91fca37b857bf4b9115449ee0897b90e26b32edeae3))))
(b 102
(b 82
(b 109
(k 0x7ba82eb20cdd075cb5137b82edcb3d7ca1a7a9ba1423e9de41cf4d18092c0ef0175906a51d67b8fe79a1a7ea9a7a9baed0eb3b9061073d374ef3e8fe90a5a1f2832852d33c7f37532285a30b)
(b 113
(k 0xf750b8c7933c9709c9ded1809ee4c9fc3ad4a7ba1625c61264fe679ca174ea33ce51e512f9)
(k 0x4b5d6892acc51060fb014e9ca8a99e639da2c8ca3aa5a07720ceda0c05121d67d2849d01f5c6619ec2ce5454c727a1073d859ca63a25f210b6cbd4f925ce5435babb0bc7f)))
(b 162
(b 86
(k 0x44c05152cccf03092d0b2257659be4455b22930b4456690b74bf)
(b 96
(k 0x15e71cb5110ed3948440692909667f1495a9565d95e80b746c9e67e85ad253d535610ee2af9)
(k 0x25aa12ccaf3642ed1a579420d8f75999f45044c057696a26559c64e8fe216dd1fcf95991c1b349286031d)))
(b 58
(b 194
(b 156
(k 0x897cc041fc891947531e02729dab52fcb30e9329127286ac55ee679b66b9daaf)
(k 0x424e93e4cf3b47b9c6808ef57a127c91c8088aad457c4d21375ee0d548d055ac54bf2ed097ca5c0af85cbcc7415097c9db0d))
(k 0xc0d047f224ef3948f82267b155da3695be407f29a5d6a898975251320cef5788986c654257701))
(k 0x2bc2f0ef859fc752ec1d5768096af9))))
(b 82
(b 120
(b 109
(k 0xd73d759be3f8f2fd43ca0a2ef74b4435be8e8c11ad113cc891e5d7013744067279906909ba96bd460a166b9b67b891b05ca798a51f5b2f9)
(b 103
(k 0x7ea2e7a9123ca1ae320add1c67b9e66cbe42250d8e8298f2e32349e9add68b9ea062711846b2752e6e8274d67ab8c7f23497414911e486b75bf01)
(k 0x38d070b0f52249d5052d8089d244d97c8e53b5baab)))
(b 109
(k 0x3ad32f927a959cafd4652131cd137c456227ea1a799be63bb4a49ea6ea5a4f626182f94b5d66fa2ef70c29d9d655a323686acb4eb3750f638b5688358fe528dad5245bf01)
(b 113
(k 0xc315344389223c8c28a8d5434b4c4dbe63c040a16fb84eb808da0f3013dc991b4fe1bf0142cd6e3)
(k 0x6cbe52d14c368a663a74404617c94a6e9012953abb13a20a7bb74f327437d3a6e9223fc0542638d6b9))))
(b 86
(b 120
(k 0xf93442bcf3848f76ea9267b7c5786fa24db485ba88a721fac1454f37cbd42e5761daa933857966bb4799e4b871acc5d92eaf0df80aa5ea6b)
(k 0x57be44b224e3374202b934612768d16ea7adf45c22b135c96624eb32ecaf405ba202bb454b33cdf2f5212609760af9cbcd1111185accdf485ea6b))
(k 0xf3849ba718d696a24cf07abb5c6849ba558449c635bb444a2f01424c7344f35c87f45cf51ac424ce7aa268ba3ae30ed90b756a97)))))),
(b 133
(b 175
(b 162
(b 164
(k 0x45b76766bb042c6b28182dd647b22dba6b95e1ba7b22cd720c9794bcc1169d3a6565e8e91f55e2748b6e84aaccb51ecbd32e22d9)
(b 144
(k 0x1033c4b337c14655dbe32cb57a598db2f4df2cd1b819622547d224ad37cb188b644a57611d2f8fa4baccad459726f91d2b4b92bcf60a1a0c7562f3)
(b 194
(k 0x1e315514a12cc4ea823d99a5885ad64cd2b20fa1b2248e1fd2e359452daf546096318cc5b1acb11bd5ed90cd5c96a889565686c93abd2d546df)
(b 204
(k 0xa3088b025b81962d930411151bbd661e28b55c2a2f1459b2f3304d65091136551304a158c740e7367031d4562260a366d8ccbbd2979a6683)
(k 0x1231b2bec44f3335033c48fafa83962819e6789fd2901fe22bd3da0e599828a9160b3519174594b0355)))))
(b 164
(b 141
(k 0x4cac487254dd22c8506b91906438ea09594c44972746d3d835cad16bb13a5a9765797a56916c3)
(k 0x6ab2ce90d75db04ad2742449d6588120c505d27b0d774a2d76cf23e6199684a526b8e94ac8725cd73752932caf5dbcc32cd6998e25a9c642932559ae819413c4d745c5353d3338d16b3))
(b 158
(b 204
(k 0xab22e7488ea2d766bb3ca1027517095d99681bcc47656212a320de69d9ae7388ea74176f38ea2e99a06f14b516b3)
(k 0x45c4551d2d50378aba96d24e9424475e2969d21153cd7668bc54748cd5176e9374e784cc4849ce6f966ff))
(b 168
(k 0x16353e5a9d505154ec12ea313b27622bb43d7ad935c6194608b51aed9e959ae9399a6088904cac53ac329cc12d484a224494e57aedb2e9)
(b 170
(b 159
(k 0xd717196a82a31668495a6b9baf30b36585aacd764c44253abb48caf374ad262a0a4656ad546cf)
(k 0x42546bb3053b285150252a336aed494ec895eb64df05da74cd5192643a566b8cf05b518dea4aed1f2e4df6e996f3))
(b 161
(k 0x5da8d415442ee82ae835cc4c332d2e4cd295155d58ceca08bb13a5d99659a8c872d813abb94a8d16116bb4750f344dd35828aed8781)
(k 0x96cad1534567113a4a109d959d2cf30c2d6222133150533599ae374d725a84aecad1125aa4284a82a323d9e61c5c32c44567414262f1d)))))))
(b 164
(b 127
(k 0x61aa4bb33cdb03cc44af5da1ef3244e305b3a9c6b305b20d7610988d4d2e489de20d664ad1156bc4d9)
(b 155
(k 0x3bc8b0f530d2ea93c48524461b54117094eeb22bd2e0ac7b22c6ba0857dec5f2c4c322e52bb)
(k 0x589d5ce83acc2ee3a73956d538c222b35d95af130435576166bb1f4cf2e5e2719326b956b536c06b9baed9e09567966bb88986d9)))
(b 162
(k 0x12a659aa6c9e659c4507111505e68ca5a6cb3490a22aa859c451f3a682163112e65ae31210c0ace0e832855951e82aaa8a167112b65af105dca62271a1e6c9e2dd)
(b 168
(k 0x166dd20c9319eb546509051966dd73b64e31c6cb)
(b 188
k0
(b 170
(k 0x1415dbccd94c4ef444cb)
(b 174
(k 0x51976e93746b22ccb035b2cb54ad76282bb4660ef31761472b1ac8b5a8ca8c841d1569445960a35dba5454b4ef22c889dea5a5acb94812da2b1194e920c4452d95b2c24f81635e6c345e82f1)
(k 0xa3bc4f3))))))))
(b 161
(b 164
(k 0x256f10a4d6606a0a8c7f0d63f9862dcd45d96225d3f7899ea993f54cc52ef03090af59a92789aa5d82d9fcbb628c0d4d4947c8f9b658a654729)
(b 174
(b 236
(k 0x475534642e6a7292bd550895192613abb14c8745a3a8198651d7d15377a7ebb444d731)
(k 0x2353ab15f4ad22c27e58da662a0abaa99debb5442625d448fe7793157cec5a942629de57895a1c1625b22ed281aa73154576f1))
(k 0x18aafa0c741ee8a778284bb77a93415f4575563a908c52d4612cc55516bb81bc4e3)))
(b 141
(b 164
(k 0xbd22435abaa9a6a1462daed0e31e0494aaa9a9fe87a5625d3535c894382254729444d798d5c9faaa6da565985e67f0f506632d524146db3152b5d95a61857b6c894456299)
(b 162
(k 0x44c6c88a3e3fca32c45b96abd491414463e8daf44a6ae889be2b31f48d5550581524df818bd44428e3edb16d3f50e5add)
(k 0x13b88abc5da92dd04bb76769b8fe919264e9625ebfce311b8f9ba949fe148922ecb14ca6287983094851d)))
(b 149
(k 0x2c517111459426fa929483ba863a90bc4e9304969beff157516568a86b599ae3fa4e6e946f9)
(b 137
(k 0xb348ce923a7f83e9233b2e4c57eb74989d260be4988fa578c2379064692e0e298a2caf20d1d3d566f1)
(b 121
(k 0xc53f4972b4f52448b2f45da067f916dd0893bc9d21cbb7cb840db1b22576458185767b6e97ae9)
(b 117
(b 181
(k 0x264891fe449d28493245b3c8d284b3354e1122748e23bc8d5a90650816c443190ecf234a1314b944a42f1)
(k 0x3a51b284bd445333f4db48d3b49c2bc9d1acb522487789b67e9d21bafd2467c91245a5ae908b8e9465790e5abc61ecf))
(k 0x19edd35415a6d274916796625cb350bc419ea3879666a83eabc8b37cb321d1d1eaaa9f25c98a56a427788b3bc5b234df284b3316631578ad4db))))))))⟩⟩⟩⟩,
⟨⟨⟨(b 117
(b 202
(b 158
(k 0x1b20f91eff13abc96679889658cf3cd1e80ca48191e88885a75e61e2cf3cd061070b364cf989823c5011e70b4263b41)
(b 179
(k 0xcf39c5aa16f1454db32cff3e5013a41f2b33fc5b3594665b64274510d6e9406aeb6842f1a6ba089d3c596f3)
(k 0x1f278d641126cba5fe1124eaaa56b3c8d788216f1a0aaa9d3344d1847532c8979a02a320e749ce85901354cf4dd1f32d3f141b18827490e65c2d2f799f31d)))
(b 226
(b 102
(k 0x298b6b53abc48f184ab081679d2809ca6a9be559b2890595a99e4683333c2f37c8d298692f88d2388933cb31d48d364b612c5341af40bca63090b1b481224752d9fe348092f9069d)
(b 151
(b 192
(k 0x42cf9224992047323c445472090640a9c613a420e81a3e8205dd22072f5aaf4cb073c46067da0e7f88e418298bc5b23c8311c669d)
(k 0x1d281de4a74ccf903cd66a73ee3e1950316c4ee5aa73edda99a3c3edda539e24eb440ddf276a0a8389daf5fe09ab52f48f225f717))
(b 165
(k 0x1d453c9a55acd053a4a0906bd2250132c14ef2768f174a9ea091e65b3cc10b3478a6678524674f3fccf8b85f16c23d665a982419112d4a63311e529d)
(k 0x68a52f33e444bc4e93342ce5247a7666c444462e2399a87))))
(b 214
(b 146
(k 0xbd20e80a3ccd424282ff4e97aa31963ca06d1)
(k 0x444531f6ac9e2989826ca2a7ca0e809a32d196a29e2298de2b28f8fa6268c0c1667dd651e11fa0d146b40c5317d46216f3395a21e3273e5013a4e512ba28a672bce531d))
(b 70
(k 0x2234b3468ab28f13ecf33650133d05acc0c1d329aba2e828395e2bd404415d2a7a02fbac9ff2d20c20abd769d2505de7f9a214f59505cadf)
(b 58
(k 0x32de679364f136c7791e8b99651b3cab25278996e508ebc56a111a0c75e6809d26fb3428381544ef23cd18e9be8b820a6d1a43ea323c3eda2519fe32e52e537e5abd)
(b 46
(b 250
(b 186
(k 0x3ecf328c7da6651d05472b44063e88a0b510fb809e6d10abc1e8277a4e999f288a021f66516c4d18489335d329)
(k 0xf3394a733495c24ef0e5688a37fa6a1f75732d95606521a3053fd0128c3a5ca59a2282becf9accb565))
(k 0x72d05053fd091e6aca1e519f63eda217542de677a23410ef84a0ee94ce5282c7565016ddae545cfbac9a21ca47a8a436056594a9303))
(k 0x5cd15f40d69d51cd1a0849c8e778bf41077d7e82e91ce5299a071d)))))))
(b 111
(b 127
(b 159
(k 0x4cc45cb28795245d033cb3c45e56e30792cc443a892388ca47898cf48f358ae15b6d111accf50f29ad45051e0d6a35b6a284a0642cfb445039486b28cef1d5112767af3)
(k 0x3dcfb969b511065889ee3aa3282a2a779b285a06cf0e20daf73ed5623d3d7983e8e2f36794a9d1e6e3))
(b 102
(b 159
(k 0x33ce2358fa813ccbd0412d8be1b8a6358968f071318962f88e4453d40dda8e89e9fe1eb5)
(k 0x1f4bd8f96a718714e97c81019a3cb56e840ce31f415334648f5e9e68390f09a779e647c7d074e9b41663e5aa9423e52282fb3657a8c9023f8fb40ce74ea2acf))
(b 92
(b 157
(k 0xa712c18e5ab6bec5eadae54f45e8eaef1055a883cf6827f9c66b105a2a2e0ca6d96a0e78906dd)
(k 0x33c3ee0e77c5c4313a09add274be79a0e2899e218d653c7cf10fb3fe5a259de949293c44b8e8789acff9ec3ca5))
(b 107
(k 0x283171cc7782e9e877af4cd029bbcfb134669d8f9b422e439d54e1944d6e8f33bc5abed3acf)
(k 0x9eb74e53bca08a239a0a5a9b2206d94cc6b2d4da06635ad4d9679c51109d8b96a45d1f504da6c8275cf173b59e99)))))
(b 113
(b 102
(b 131
(k 0x65bec750b6298be893b46343c471fc6b0757da0a87af43c8299fc6b1d43c98c3e0fe6d18d311d51d1989e8544d43cbd238813752943cbd2dbc443cf11ac2a9d)
(k 0x4d475e23a9e4bd2ac9d1b4a5112d906341cda16d3345ced4483318d4adf))
(b 132
(k 0x20ee93cc793dcfb07bb75be609f6890415baed248a68ea9440dba8a836b75e6889f6f1)
(k 0x33c1f6879953a99354394ed4a5120a694becad3653d2a59eab3c4a5072ca5e26e9be424f1234872b4d53ece529b2c3c4f2509b21e2d5274b6669f613d87a74d91e59e8f)))
(b 119
(b 102
(k 0x3c51d3a52d2748f40c0968f4491a4194ae5089198c6df01cd063e0fb1cc7c8d41cda4890332d3d1fe5b20d1252b6440ce92c8634894a4e8e94c91e414e94a5334649d23d170752db2d12cf)
(b 103
(k 0xdd1d2419ba20aed7291a479426fb44ef0336c9de72a0a309ba66aac6b0b2359de8083320df6cb)
(k 0x27a8e9caab065414a1689963ed2d11f809ba77b05112850537c60a1e73b95566d06094da24283bd3ac128440c66d91b2e555a24164916591ecf)))
(k 0x53ba54a3690ad1264db33c51cda5291214b01224cf0949b453a8a75f62528fa75ca0be9d6155514c4e99e328e6528cc8f8de5299e2fcf5baab))))),
(b 146
(b 102
(b 113
(k 0x3dc7b3cca53a448a7e1edd250c4c1ed22448c27990345d0d3cd3f0a97095733328899cd4210f331f52f2bc593a4f2f1)
(k 0x899dc339c2508af48c8908699d133287ac7234398ce89a85e240ceb3bdb2bd))
(b 105
(b 159
(k 0x1432b455192f47940cf331c0795c9565b439de459ba26679374ef339c2b51e63c8caaf)
(k 0xf73a475a8e77a923be3257a221ef0943519445179da245e96a7589b9d309434ce68a226e95ea50b91e5e64a9ba5789999c9123cd121caf74a2313))
(b 99
(k 0x3d94ad944cf1284099c26a68ca85e24c9c6b905b369d6689e24894aaf)
(k 0xf12e509304a50da5e912509d66a9175aa26789a28b3841565aa1add1e49b78a227797a529823f4f12ad3f444e948c2ade2d1579c291))))
(b 170
(b 96
(b 102
(k 0x1ac77244a52647d2ac1f5b263af444dd66aa2a63a46b5)
(b 192
(k 0x2bcfb2d44ed7e5a8cd110bd2adb3710f35f9825c96a6b)
(k 0x12b2d4275aea3a22525f66aa465a9ec3eef675a7ebea46531b643a221c2f7b191187912bc9ae3ad0f2eb130f175dc656aecf4183594ed097d9fa8796a889ae6aafa78a2717)))
(b 141
(b 103
(k 0x27f1f4bcfd2b23e98e5688bced237e94763077509fa578616295a212a13f57e5d12245952468c217e79519aa89)
(b 89
(k 0x51a2cc10a5bdd3f62952489b66aa22ab2fc62a7a51a126a932af)
(k 0x55b04ad28c2ad826297e8989ec4d5e6d0ce284c10619d8ce8f93239b14f75597e0c23eafc6d28c79355132755e4f559234c722d5a7b)))
(b 121
(k 0x18ad743cfb385172d4a94ed132b438626bca3e23a7644a1f3d08b8f96a89a7729)
(b 101
(k 0x13af1244c72f40c2f147a7aaaa9294a768bafcb522c308f133a762fa264582f9cc672948b94a2e0aeb90c26716a8b2bcf6c508e448ee318ce4588b2fa265e8765a85aa2d1531caf2f4f6a3)
(k 0x9dbf4795791a5a916569466a9c22531348d1f4ec8d62bcc96a3e97a121e2b5354c52fc425e637abe567da2a1223ea12b54567e15ea31471535cfb43e92eb)))))
(b 194
(b 174
(b 98
(k 0x122e9544d95e48f3448d)
(b 90
(k 0x3dcb554d3f28c1b2571bc475896a51a24ad117baaf2a8a7a518c185aac364b2c709fc5d5382a5686832b14972258333)
(b 74
(k 0x3dd3f35d7b38cb5079749824ba1a8aa463a60a6ca2451d3f74a2a82a1a77ccc9c9f65195ebc9a2db1b25193a5691ac7)
(k 0x4cdd2629c66b9b64eae4c70a1629824b91a85aacd50d94ea82758ce4b9a21bc67345deb11225492e63ad47b9e274912758c1a896a6aabc959568598e12f332256a10ea125d5ea3))))
(b 132
(k 0xfb454c112b9d94678c4caf26c7b1acef4940d697549e2142e144505305f70d15eeb)
(b 125
(k 0x4ad193dcfb1f68aa1ab29051ecad3562e45a269ea5cef04eb5c913edf286a2677b04369564b851d24ef4453f4657a232f95f8199ed0d3bd5a9ea26d9)
(b 181
(k 0x46421eb57591a6c9422da8c6f4348b23d131ee9fa3277cf40fb82e26a620b0f4eee2414fba0877a23054ec3deae88beeb317)
(k 0x91a2ec149ca144cef07dc5cf6899ded91113dbac3e4eb339468b87ca5cc15c4bf4ecef44c99bacf612e178ef17224ef305133ad174b0c570a2e7787cc3c8b445136c9333e5d73d)))))
(b 202
(b 180
(k 0xc519dd53915e97374a30f3b1a722d5ba889465b3ac1bb55aeb02858a68b8f34e4dd45d33baa228b)
(b 182
(k 0xb16cc24f14ec6cb74d505f5597a5a9e2282d95886bc252e8b06e9de56ced1f51ca325db2879e27b)
(b 164
(k 0x2bd831f2b5570d956a2a79ac497a46b29ba87a5c2bd465498eab81f5b3474acef589ba5b15a365595f9aaa09225192e1ab1f949ba759de7b)
(b 174
(k 0x60bf4e94cc609b29398e999d278bbcf31d28f912788d97796a7986cbbd3325ce93cd625b078ce4ef7586da5c893bc3bdd2b1608db55cdd224c76c815ab155e731942c9cba5e66b)
(k 0x12746d110afc7aeb1f3753b)))))
(b 218
(b 90
(k 0xa4c553b3c4d5095bccfb68af2ab98e156c55196a3cd3b31e530d4cc3ce52998c5375a26385e96aa1519b3135443eeb2898d92f4b52c443b06823795a4b8973bd4b3c4d13f5bb17)
(k 0x6f5299cdd244ad09d338f2589225495a0deb12b4c168c34264ce56850906c5305a26e8b713))
(b 158
k0
(b 226
(b 98
(k 0x7ea26689225fa2b550913ed292b6ab0d16c4363e8990d3cd1256a56608c11babf5454a545550fc572b4874ad6309)
(k 0xf35d4b11a278a26baa530d3ac1b2bd59579544a64a4d7545793ecbccad63092be84a2695aa6a4a526e8b5235531336296aa14ade20c1acc7c37582a52d45a97a55a5cf12c5f717))
(k 0x16509dd95fa48cf1495a27dc35511e63441e57e6e8cf65529e219d0d34626568791bcd12848d5456309))))))))⟩,
⟨(b 109
(b 122
(b 164
(b 117
(k 0x73c45072950d10b5c9573b1079e94a859a26d041bcc9b27acc09f3d205068e8ce73a8c0a70d52a7a0ca88cf506bf)
(k 0x35c3f5334f58a5993b073652d27a338fe689ec5983fc54b3344e741c19d073d629ae3c98289091bf53a68a325f86f0cf153458aa5))
(k 0x1233b54102cdcf11a08fefd3742ad766287b3f93a8cc040cf235f4a55f8ae0f6bf28d013b5ba96901224d91b4ff0d))
(b 98
(b 164
(k 0x4ed5b1447f0bb29a5ceb18a1fb4d264e75d8fe8caca4e99c52ab628a9e6b902a314a41ceb354e73047925cca4053a40966d1)
(k 0x3db15653f96651bf4bb4b48c8da768fe338809fd114b6ca5991e3b546404a74b5a3130d943c2953a5d94f237ea5a2fafd2647f3b48f29ca308ccb6365db4602eb))
(b 82
(b 202
(b 164
(k 0xeb1134198e5a84caedd652a8c910eb3582ecca6d81c2727506969babf1999d9d26ea2e758b1a9b333ccab31d17a497e264535358d4b4c7376e229a83264c7346d297)
(k 0xc9a49fd593743dd474114120d464bab296a72ef06b809fa539ba799ee478cc8ed174b4b537547132fc3f6928ba7289a5a1ad413bca74ed130d18da1f2d80a42eb))
(b 157
(k 0x5a52efd374df4047592e33a2e1570b2d5463e9932d)
(b 175
(k 0x3a71afd34480b7d17374f92daac86698a1e44d0f45d2139d2e869be6497f2d)
(k 0x1ba7ca8cfd23cbf0c77ca0e539ee80896bada26f845d76a09934d405faa509d7e98e68848df2fd4b4e74857e8b87eb14bb539bec1))))
(b 102
(b 58
(k 0x23f071de3fbf4f3434c09a289831506bb107131b4cf25e7af943c4c6023de265649777a42868c73ddd618fa5344e71814bae2a0cf5f32d)
(k 0xb4bf488a9c83842e46bb7ea366894b41083aee7a899a24b8bb47cd152a9ef9))
(k 0x2ec4b7c8d633cf4df0865fa3c03cd222b1f47f89cf49735896c934517)))))
(b 115
(b 144
(k 0x44ddadf2ec3685dbe4e94150f3cd2e4797e20297769ee7b2ca82a46879ce8b8bb526027b850a24a524650a5c2962a889ce80aedf2c3)
(b 164
(b 122
(b 89
(k 0x11d59a1a37a328a93c2ed424e99c284de8e9fc1ceb68e8a5284b32ed06d11236ba0e73835acd76609025aa2a97)
(k 0x50a5c7b2d4c112330a664c9023054a222d7404f3264d11119eb9d769684f5064b9a33513d599fb1d0d729c8d054660e9d))
(k 0x679764b9c2258d71d2fc182834e94a0bb41a74c12acc72d46b4b9121b415c435d93a39bad130c1689fd4e7b1ce3d891b050731dc255837a74b32fdae12e9d3843f44c249d6672fd769b))
(b 169
(b 104
(k 0xfe96ada9e90f4753d1fdd67b37c9b)
(k 0x4bb7c70b0d1d3ac6b097899929b05fbf4d64b4df345413ac96afcf617675bf4df35d36435869d04ccb51731cf614229acaeb1bd1d44d365f9a239ca3a5c5f4ed1d41cf761a827f))
(k 0x136d730c7993661a5a779d6bb0b38985dc14d73b5d66f8fe1b462976689ec9b05dc75fa87a7a96a2e89bae46a7))))
(b 121
(b 104
(k 0xd113a9e848c05a2598fedf2ec1b417649aceb3e4530bb7c882a02eb6899289a6c4e841b747337c7cb44da202bb080cb4869d7588baac23b44ed37cfe7b)
(b 144
(k 0x7f2fd2d27556509ecd11acdf3247c83d89236a5c734648555a0e6894a10736a95766487993c435072792a55be4f732566c3)
(b 164
(k 0x22ed9558fd2744eaac8339cbb2d57e449ec2754a5d8bb338560eaab2ecf609d4baacb31d5a244a6c0e73fb652e5a83daad3a838da52870a946d5d85329441d069d254ab26c4e9061d86635a5d66c3)
(k 0xc30c34e9c262ad49b09b1fd7e61a951350421a7f3ac754b97e5298a9da2636976a0912ab))))
(b 169
(k 0xeb51b84d53149b16a639babf04dba53a1d67b3249b5397e0f73d6eaec2756a274279c25fbe4d15d912c3)
(b 164
(b 122
(k 0x4f4c5599c2f309d44b5cd10ea9184b9ba990eab3798534ca5f9565a9d49915e2abb)
(k 0x1d5762596a44a8ca72fc6b06cc5d4620ca319c4f3443aa5d760f2bb3ccd9264b55f9ec2cdd66892e3d8ce04f75a9d769b))
(k 0xe93249b2ac0d6f326d765a9de7597e8d8d70f2649ae79aecdf2acb5539ef1106fb247b30dda123a3b0d1d44d3d799eedd)))))),
(b 168
(b 144
(b 126
(k 0x23e6d1ec994044b17a1162b1edd28b93280b0445cf6449d2258ca808aeb9)
(k 0x2e4f66f0bb5b4ded92ccb13cc9685a582abc2e4e7e9e624ec14b5333ce3e2e62a1828b1ee2f591195294611959ae5625dd142cd17454b92d9793588add5194b5173d83e4583db04b31731547dea97))
(b 109
(b 187
(k 0xe9364bd1fa77a2e81c8c79c0433d153ccf616d6518da5aa28b9ec5764a43410e93259e40d63224ab53d3316674aaf59485b32d)
(b 169
(k 0x6a97a559d2c9364f3)
(k 0x246cb3f50b3a50733c7b9967499f2d08c9632d648f65d92e59a2e2172d1ed2b4859e839e60b6b15062a75087ba5b25e9aa2466b1ed075051545d9e9908f679928c97a23cc9969c6b9)))
(b 158
(k 0xc909767a4e16c7b366da146cf4668a5052d64af4324e96099679c0515)
(b 137
(k 0x11e7b20d152ccf525d9ab908b42d15598e964b8c465e701)
(k 0x2f4b316c7f2b4974048a99e6c8a0ae523166e330c931e7013c867d6527454b338cf3404d72b12143d0745d19234972cce724503699c679a2a66a02a3)))))
(b 170
(b 204
(b 126
(k 0x6bb043f5565ea0e2ccd9889ee15a6316d9e5cabce1)
(b 146
(k 0x95b35012f43f59a908cf8da2a91abc33572568af1acad5d8fe59c442ee22789232ccbd2ec994055ea3)
(b 196
(k 0x197012e4f7182cd1b2bd384b30a357a2ecf0f651966f10d92b4f6518b64696711)
(b 216
(k 0x5b28c91a374749c2cccf57b5c5e9662d48b28d9f11)
(k 0x46cf349d234551113b609b28a8e72ce22709e20bb3dc2ce722c365a65cc451b678a3365272cd071e66c96667c6c66c5434a4e8a97259c47025b)))))
(b 194
(b 192
(k 0x5654f51926cf305013d40f6af5e9965d99e598d62cc1ce5b88a3ebd2d546d90ab16d5e889ae4999e4591ec9)
(k 0x48e2a972029799aa3abe42d2f51dea78847db265a4f2f08ba292e8a99f0fb8819ea3579e37919251bd6b3494ec22323bc8f125657926669e280c3cc132553b889fabd3b3c4d748c87c46b331))
(b 224
(k 0x51ca56591a2283976a486f9a6a378ad46799a33e225da423da92d909394ab29da42788aea4b2c46d3197a4641cbb949e301)
(k 0x48d7aa32bc6c95a933c4571464995b490dd210a37a895c0592909fc4055e3be52a3a4688a42a7))))
(b 182
(b 204
(b 146
(k 0xb98894659a3e7b9c307464cb2f4ef3741727b4799e15ea32ed1165982fd1572adfa8f8b9788b9889c301)
(k 0x888f6519facf28493374c140460946304fd405114599e22cfd28456b04f7311ae2eca335cef304b614ebb3da0cc31ae7e95642d027ba6647907464818885e972a7956af374d744602c9))
(b 144
(k 0x13155b24df4cc305163daa2a4b2c8f0ab8c8df1ed5152596fd2d42763eb2cb947d821318cae4bb0cb48d725d9e251d25bf01)
(b 194
(k 0x2225aa92aea330f1312d55e4c63297a76999ae88c2c6f9114ecb8c649722e626ac0507)
(k 0x8b0f14bafa6087b6f878b2d454ed3548c35d8301a49fd590cfa4878ad5496f9166099209757946f126a8cafb113be6280a4c257013bcb690916a7))))
(b 162
(b 188
(b 179
(k 0x25acac549697a37b64f30f3d1a523fa2aa0a0c579668aaa68ca46949e74506b2e57a789963790a3f9662f4cb2e483534cd2cd5edf)
(k 0xafa4acc2e5e23d9d2708fedf2c52d28c972f46fa9653a469586f9fca77891523e8a983454ed193c4579d28f8d6df96c3cd7))
(b 192
(k 0x47d193cc6ea46172dd29e4e9fa8a24edd514af28cc996c2c2ccc93ce823265b070dd1ac8b1155994e83c092e5887b3768a2cc1eda6589ee8fb652706316d5ec922e5b11)
(b 204
(k 0x8aabcdf405570af6caae939470b2b2598acaec79364aca8d152cdbe46a4e16cb92f59311)
(k 0x1830f4cd4546d190f711133838d74bd1951d5955e1611577aac49dba6c99277947570af648b351962919ba608c12f4b345d161f49))))
(k 0x32e2add504bd0bd969e628a79bddbb0f233071e62bd31a08fe53a5a6e916a292e64817741325faaf4b5b3110b698839cb6bd2c5b245a8a4b86cc64e92ed456083db54ab0e9a0a3ebd282b94459301)))))⟩⟩,
⟨⟨(b 117
(b 168
(b 102
(k 0x133071226e62268e3282fb3d32dd20c5591e3d906af2060da8e11c2708c534c856418239b46551c833da745b5555152d8083dd154d4b61e8fa46bd)
(b 82
(k 0x5052399dcd0f15e28e7320c6d538d612b0154555204e932d034b4736e9170244ce02749c51f5ecec267415e5691984ce5701a29de22cbdaa8d6e1)
(k 0x732453b19b39aab512a67392296a8e878269cc8929caf9d819a74a770a3d4d06e123a7a036d073af6764e8cc63398708cd1717)))
(b 132
(b 169
(k 0x7b45d4912b8ea7e99a2e839b4ab92f4766688a0e9fa5a87a2e912d279a6657a22116e7558a4bcce741d12222e74cd7b3b)
(k 0x14101074dc28c63daab0d7394d8799695bc4b34ece921e839ce9d85ecec897493b05099a65354ad4d83996f3))
(b 144
(b 169
(k 0x4ad4945d07474a89475062ebcac298a8a5b0449427b999da133418ba7e91133544f647af22d8ab8bcec98a7673a1e97a461b6aaa3)
(k 0x26717afb9d0f28d4d554222ab9d35f9aa9a266879125ad7d4d78c1d234eca09da99aa295a1e51bcc1edce9daaaa48f151824e9d9ec63a0a5ea6b9e2e65a3f03))
(b 204
(b 169
(b 102
(k 0x76d2466e931741d5151d330af2f5daa38bea8a676d4742246e0cabd51cab2d489178d67b0992f66755)
(b 182
(k 0x9d8ce7e83a679b063c6a4a2dd24ef0892d93a5397a5782aeeac6bbd4939e767b)
(k 0x57d3316d73a66708968ea4aaaa3c2da8f494e75105ea471a658b6a38915156d5553b2f66613a2f224a74942dc75551adc27b)))
(b 173
(k 0x51c7d792db3306557bb40f69d779e3173a411e08bcd033a53a8b91257a646094e76a060b72b39ca3789d347)
(k 0x73c5c0e7bc8a1ad62ebd23d5176c152b47d333cc0c6a74ccbd275ce5cde60bd8b8cc631055ea8caf1aca386356a2f5ea763595e7b76c0cef)))
(b 216
(b 169
(b 102
(k 0x6d274755cc2b51c990ed328f689088b9d3f1edda9994abd)
(k 0x1227322c5b384358c6398b625a3c0bd708da8b1cc5e538968bcb65795127e95e34af1b8d67b0c6458662da76073d7c662f1c29d8dcf717))
(k 0xe922e458ab9947b3a546bd7693b050b576c0caf117868e74ad4d3868e4cd2b43d7a98bc432d5e133074e91253a56f3))
k0)))))
(b 121
(b 132
(k 0x33cf33a50b13a7996676a325c9d3072952d4344ed4a44a3a798e7839568b873a450f4665b01)
(k 0x21f1f2cced09d7fa1e489667689d83a03511ce83a0287a4639d0f1170748d3b1721e10f6eaac2ad799d94a87c0507649960fe73aad230418fc6491101a09fee141d3a7b))
(b 113
(b 102
(b 147
(k 0x76a9489159809da5f33d0704cc1d3a6a9025ed3c3f93a7f97a7699e1db450dde28b)
(k 0xf18ad1d333cc0be9999ebd73a0e0af80d1d4d4150711b80d05e3172668a9220ff5e96c371fcf62f5e2a7a0e132ff3dd074549110b28bc59f0f0bd82885abecf534a3c14ab1e5e26ea5e8c966ed))
(b 82
(k 0x40b84f124c999564c8923a9427f2441fd5614980bc4ff24a45a670770a74ed)
(k 0x10f0a22d9aae13b4ab23c790e14e829a750f2aced789cc3c61e76878c3c40cd644b84a53b51e3c49d0ab9d932d53b4b31e21b8fe7fb862e8b)))
(b 119
(b 157
(k 0x22e77011cc3da0a9d9c29110d78acc96a9a9d94582966d109fa8ae982a660e7449e32d5054d29b238689db9c22e76a0a4691116449ce57bc602a3)
(k 0x1fda265922f1101519ee64c3ca122c9d264449328789992301434af51815f474cd5386bc41b65a266a324511449430168b9cb3))
(k 0x87a024c956779fed53b440cda78942839c276acc0e24ca748932de6509ce404c938473214b376857c04ed33cf741507202769e63b4f33d8e72307949a0a41a85a2b9))))),
(b 82
(b 146
(b 147
(k 0x5fc8e02b51924ab8cc7284ef1553bd6a9c9e64c8b5555397198e9d02154eb5839328a98ec5)
(k 0x23ea773afcab1e4d504ebcd8a09d47932bf4edc680b0cc7041d8a9ca9c9f5a9d26784ed8b075797e374bf23c93111628c51466640a9c2d58a5fabdce24d8ed1))
(b 126
(b 101
(k 0x2bdaa8091f0f30cc51b49d464ab07f21d32629dee1)
(b 123
(k 0x2be2279a0ed1384e3)
(b 189
(k 0x1551864395e8bdf47937421d326e9a28b8f257db483aaa2d4e331e56668cf41cf3579bb4d3bc4a9ce6698e3c8cf41d5e798f36e90f335df3d)
(k 0x83ad4f323d192fcdb20457b9c265c2e3095c95c2738c2c7088b45ce70882a653b719e66d887a54ef6384cdaa99344f336cc338441532e322287a6680b1eca491ce8f863c45a295a2e99986709c675))))
(b 131
(k 0xb740b9c9909991a3ecd354ad0993cd7e5a9aa1fd9a5b85ba3d5e50c3c15b154cdce5fa0e4082093e5b2b56a28e43c1d113759a41d0f48cad335034655ed1)
(b 161
(b 147
(k 0x5b09d3ca62a2cac8338ca1050b554e3798e56bbc1c4aa5098e16a81a9cf27195ac5)
(k 0x7991b3429ad53c8cd578d56e9df0f3140fe9916daa4293a7197e57b0c0de99a64b516daa0853cce4dd27d036698e081b350a999e47131c990932c67a6f04ea147166a0d8ad1))
(k 0xf30170b150f374d539c0a163a0271b853a7395a5f9aa16ae3629bb05344cd)))))
(b 94
(b 132
(b 146
(k 0x448194e2d5548e64e99e4c9d307071265aaf309da24cf88a028c902e7079789c2c7)
(k 0x22257b3cc7083d451f549327095e63bcc8895e2bc81464bf3a4b6107334650145481564af26674a024095e8c96de6638465e66b41d2145d0164cf505))
(b 147
(b 146
(k 0x13ac9214732a4839932b2dc07399912a92d60eef02dd64f35a98e7186390cf30f2893251ec5)
(k 0xa3a3c952dc9592a508f3053bc564d61298196f07525137788f29d034f44531c52a658af30994a8de3c8265e66b254b51e65640c994058ac9))
(b 107
(k 0x815495e5ab3cc723505284df21e4aa2257b244a4de4395e2391a2072364b34ad)
(k 0xef15967a2a3e9ce82e34c70bf9ca2e83a234d1ce5783ce726eaa49cabd314459e509926d98f3d037ce59e63cb49294217e9b67a0a41896b3d922fcb70c573b7e2e99))))
(b 88
(b 122
(b 149
(k 0x4149d44c8538413b929fcda70b24225ba899c21132f4ee6674acc415424e851e0a89265660c2a1264af13d35856919422da75be13ab526592bf)
(k 0x8edd3146f9e66a98a4ea8416dbe82850bc5926ead4af))
(b 132
(k 0x14e6693a64cf50318d6d1cc14eb5999e68a83154eb58395e6394a2f99edf)
(k 0x57b3cbf31ca149432536039c15c6df8ba6419ecd4daac274a6378b65fa5a818d639838d8abca6c730a3a3d237193a9e96a79afdbe2d49b294c72842aaf16fa9ab6a0666a3d92e1)))
(k 0x1e664b44af3be7a5b12541879a0d0f3867a71a5a6b2848b9a247c0c2bd568892a3598a11ec570a6c0e679255c22d5a2579badf0868895e4e8fe508495c6a108f1fcde42932f36292ac3))))⟩,
⟨(b 108
(b 86
(k 0xa13c47d31c12250bee9a8eb743b5a25198e47942bd07db64fa799ae9d)
(b 176
(k 0x8b4859efb4150f594b147c7f3cc29b21345e681a7452d165da070112f8e97667a92b284cd247d344c7a6be42029b3cd0350a1e24297a2d6a8e8819e5013ccb5639aef1)
(b 186
(k 0x1534c9167dc3cbd414e91b2799f68a82ee2a9931c9130519364ea1331531cc19183f9cd42f93742d48f5594630522689363e8e9304651acdd4c93a163151c46136c7d3451a1e27f274914654301)
(b 46
(k 0x78c5d315149d264f903ee66bd1fcf14593a5f8997cdb4cf1ba509e64e8c127559375fe1423fa2cc71f499274bf8088d0ffbc8fe991134ca75f33d)
(k 0x1634d1164898e50bc4c326c7d9868ba7a50b74284911f6cf45902479a24697e7caf424699799826c9f69d)))))
(b 110
(b 99
(k 0x16d433d3ec0fed597a325dab25f9e67d8813ed013ccbb2fcd97f9bc146f34667a8d82f7d8fb5d8e20b701414ff1b51b3edb28b2025d9f28ca1a88a0a7bb4428de680976248bb5f837bfdf699)
(b 84
(k 0x6aa54a10789e4d550b4453032cccf3509125585102d2ac1915512608d2d9234711463c84a189b27f96a7691a24a86028b)
(k 0x3ccf1405423e8bb28d05214d51cd133fc2ee4682afd32751bc8b0c57890a202a6a853b265762acf1037aec6e78cecff0c550a3a78c6516101509da5d82da2db24193d4689)))
(b 102
(b 119
(b 125
(k 0x3ccccf986a071b2ed7b52cd94ec1db3f44850bdc898da76112ed264950f48d1b65648c141433f789b2224a10bc9123576919ef012768ba5a8ea1a81a020be79164611b47d24656fb)
(b 117
(k 0x4341032596c5e0e4ee908ca1b90d2f8d28b1d21dc657da3ea9a642562f47dfe27e95aa705769de0ee2f3a4952fc6b54c6d19602df)
(b 141
(k 0x449f4790fa8192234a0a868917da3a8b)
(k 0x45179a29d08a248b6328d22ea2ca1a020b68b48ad4992424ac3c8c2488be8b508a20ca3bcb5494750347d32fb2764583224a1e5a90512542369f60b3051f51328416cbe3b88e8b3ed22ed))))
(b 117
(b 89
(k 0x2845f115670be552d5211dcc501cc04be278665048e8b3fc80a923b9de7f9d21f89e7981b41b7c2632b7c8653651120c8d80b1c1956a2a9fe349ba4e98a99)
(k 0x7982fa54b54ca42179d4c70457f9e2819327d8f13ed8edd22c22d42678c237de6349329d))
(k 0x52d15244d93ec69204bf0c2c737c1171b789f6358f223a024c855184df31c790773c45f05cb63c8ca1988e8b26512047a2b1c3c45f1948e4b61a8b4749902cd1c2a78a3686b7cfeb5)))
(b 98
(k 0x3dcfb60a74c71b4d537491090bb5224c9ae202df4e97e63ae4d10f13fd033edba0de73214115220deb91b8e12449e42a85123fd0f3ec533453abb)
(k 0x116f1629beb53fa84375320bf011d4bd3ec3ed013ddb2dd13b3edb27b9e26a96a7f45aac850fe1eec13ec99145163c8865ca7409941bcd7612247862219fc31df6439da60b744ca7556bf))))),
⟨(b 202
(b 181
(b 127
(k 0x6ead4bf2e4b10b578962ad0ad5196a75962162d95f9ec314a32ade2968bf589225b)
(k 0x95abb3b053562af6cbf51f0eb5b8b53ad5a2d84bb9d7ed708525c8b9d95a48a9a2d4c575833adc533be52ab0f15a97e6295a0d6a516caccb45058e5f9ec5a9b27497e9733d5ea3))
(b 179
(k 0x20457739eca53cc80b1cb13645b89ac5d565897ed30f16b9b21b3355ee763f51f25d2f3c4a34a54d73820dae4cafcab28cef3a646af1c22b4976c9464888dcd52b788385e62dac4d731e46cb)
(b 175
(k 0x1aed90d39da826c9ae469e77f16e6b9fa70835c66a52c5161b2e12e51a13b8096b59266a9d04972fcdd157293ddb44c94635e526c97e7591f46cd7405faaf)
(k 0xaea5aaba5ea532cb109ac6eae80852a02fd4cc7b46d419da5b173c51f))))
(b 194
(b 182
(b 216
(k 0x629b2eb14f8d8f75766673a7e16aa33ae2b054ac1eef69998e4055e468d92e451ad4b105b5a9b2458e6ab8acec4fdce5298e4c9a660996fb)
(k 0x1cf6523216c7b59d0d28ecab0a5d153ac22b5f39d658286cc55014ce765183d9cf4754633891153391535c8aaaca345aca1471531eeb41))
(b 102
(k 0x2b31b35c8b39c1860a5b9565f98b151234563e80a0aaca66708f1405153555917e448be17b595942f17cf635c1596c7)
(k 0x17ecb18e8f923454e70c75bc64912fdae7d84cd64c7465c2671c20d733c64fb47d1b565016391947dcf6521647ccb1ccbfac88f997892fd594058f51)))
(b 210
(b 167
(k 0x2c413357a999e739ae58c353b094b654a365629599e6b852b64c72e677150d99d94a58aca7399f11)
(k 0x999c31b1659798e658b29adc2146c74bce794a670d06cac52f65855946f13858e7385794a6b1ece72ddaf112ae9984cef33b33dae2bcb507b51aacd79496315))
(b 218
(b 90
(k 0x35d4ab7304b53842d4d7529fa0b58aa9557292b4384c75297a6097b5a819c55373dcc155c5c2b62a5e91aa3)
(b 114
(b 102
(k 0x62a247733c21477638c24c9fa970654c8fa1f4eea5)
(k 0x3f6b9335138418e7394ad7384668a84c9f6a5455fa6707ec2c6663a02067079deab354858aca44b88aaac85264c747cf146541385de0af4ba767e94aab2769917dbb17))
(k 0xf10fc47eb247d19b299c1bd72629966097f29)))
(b 226
(b 90
(k 0x5a8a7a15d5352c47da02699828693a5896e4d455a569acece74a56531d333c56b17)
(k 0x6eab229d9414a3dd5556658ee5fca4739560cea51ecdd7eaa27086b99d51067bcbf4e1778acc151f3c5350996c9ce7e98f3b0af73a527d90a0366717c1f0fc47245294cb762eb7))
(k 0xe719b5d06949c25193677aa3251faa8a3e6b86cbf65335)))))),
(b 177
(b 93
k0
(b 101
(k 0x6d56c64b5365134a4fb374d11ee7f9de799f69d)
(k 0xf34a4a32369090679afc1d32935d6e7d90a525294e8d92f54616c3d11e78a46613cc4a9326d1ba851e29d5f8743ddb2568da7d8c22dccf35cad3053a53813d3a2f2dd4633)))
(b 157
(k 0x26c16caa868c236836c6d1142d0d6c88db75f6b73443686664a1a4850d7da06ad00e9958e5a90a3aa4612f819fe86b9cdd6ca8cb7a7e78a32979d291)
(b 137
(b 120
(k 0x13b88b9d1b42d1540440cb63799285a02f109d43483789b2649d40d70d3e501789ff23)
(b 102
(k 0x214d905ac6df2859fe638da1da1a40b9c552323b9e27f9e691a023690274a429d)
(k 0x2749eb7324ad3fc2065b47cf33c4ff5b8f11b55a68cec5049d1dc570dd311bcc9434ff5b9a24d94e3cc2026d4e9b2308cd0d40d5b190b691)))
(b 187
(k 0x5fbc5192753b042a8d8e4e8466269d1febf23d0d629d2f310d5f98e7b9fe17f0b28cff799de7ca226db9c277117f9ce6da2628cff81a1a77a36d917e8d9b29097a67a32639d2fb)
(b 132
(k 0x10d2f4c73e5cef13dc13bc1b161686bcc2fdb686bed1117e629324e8e25692301)
(k 0x3153d2d8de11d3a63992b726ca7023b65ce639ba4ea8c91836a649d2b49da2a8c9d28dd1db2788551849d464ad808a3adc85274c52b5f6c3))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x10000000000040102100000000400000000000000000000000, 0x40000000000000000000000104004024904d0010410010000000000000000000000000) ∧
ClosedState 279 (0x400000002000040100100000010000000000000000000000000, 0x40000000000000000000004104004824104d0010410000000000000000000000000000)) ∧
(ClosedState 279 (0x100000000c0100100000000400000000000000000000000, 0x40000000000000000000000004004004104d2090412010000000000000000000000000) ∧
ClosedState 279 (0x40100100000010000000000000000000000000, 0x40000000000000000004004104004824904d2010410000000000000000000000000000))) ∧
((ClosedState 279 (0x100000000c0100100000000000000000000000000000000, 0x40000000000000000000000004004004104d2010410010400400000000000000000000) ∧
ClosedState 279 (0x40100000000c0100100000010000000000000000000000000, 0x40000000000000000000000404044004144d2014410000000000000000000000000000)) ∧
(ClosedState 279 (0x10000000040100102000000000000000000000000000000, 0x40000000000000000000000004004824904d2090410000000000000000000000000000) ∧
(ClosedState 279 (0x10000000040100180000000000000000000000000000000, 0x40000000000000000000000004004004904d2010410010400400000000000000000000) ∧
ClosedState 279 (0x100000000c0100100000010000000000000000000000000, 0x40000000000000000000040404044004144d2014410000000000000000000000000000))))) ∧
(((ClosedState 279 (0x10000002040100100000000000000000000000000000000, 0x40000000000000000000000004004004904d2092490000000000000000000000000000) ∧
ClosedState 279 (0x100000000c0100102000000000400000000000000000000, 0x40000000000000000000000004004004104d2090412010400000000000000000000000)) ∧
(ClosedState 279 (0x40100100000000000000000000000000000000, 0x40000000000000000000000104004004904d2092410010400000000000000000000000) ∧
ClosedState 279 (0x100000000c0100104000010000000000000000000000000, 0x40000000000000000000000004004004104d2010410000000000000000000000000000))) ∧
((ClosedState 279 (0x100000000c0100180000000400000000000000000000000, 0x40000000000000000000000004004004104d2010410010000000000000000000000000) ∧
ClosedState 279 (0x400000000040102100000010000000000000000000000000, 0x40000000000000000000000104004024904d0010410000000000000000000000000000)) ∧
(ClosedState 279 (0x80040100100000010000000000000000000000000, 0x40000000000000000004004104004024904d0010410000000000000000000000000000) ∧
(ClosedState 279 (0x10000100000000c0100100002000000400000000000000000000, 0x40000000000000000000000044004004104d2090410010400800000000000000000000) ∧
ClosedState 279 (0x10000000044102100000000400000000000000000000000, 0x40000000000000000000000004004004104d0010410000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 163
(b 132
(b 146
(k 0x1726ac25491ec2f62e4e95a5c874af4c115e999726d84c7ca9)
(k 0x65c24e92fe7a828f69726c2129d31d96569562762c6263d9df3d5c9165fbcc5357e5e9568b9164dbac2e4d68992a459363740edba8b91377a2d095349526d56c1))
(b 127
(b 146
(k 0x11980ae4b52768499e949ba578daa92f442512578f60be9d5e956a3)
(b 202
(b 90
(k 0x790dd4b9422f9e62d90e1ba84aa443d46f14659eb53649d31c3bcb61ded90cf549e64a8f31121e12b1)
(b 66
(k 0x99c5d5e77bacf32c51115e8894655952d922e5c95e5897e63a5cdd)
(b 82
(k 0x57984d54449d2c4a1254d907d6c95a7593abf3bc1e56a63a8cdd)
(k 0x17e51b3c6d3cc5f0a95f95a79962058a5612bf6c854c5416261548611e4a92655a37c259e17f1522a96a66939e62fcf13649d88c24c74852e6b))))
(b 170
(k 0x252d908bbee128aa2691b3d05)
(b 194
(k 0xeb1d656857094851531ca116c8b25c4256a3e93277a268a98ea323c8a8de6387dc14eb364f611158c2428de27d92e63ad51717)
(k 0x6754562b694237a528f9e3090ef9493635a4225c4e5113c936a998e2da4f6547c6796233d8125cb1359de2d8775184d351345d5d0b1a8a263ed0931cbd33ce311567c462e226b52acb125eba8b)))))
(b 107
(b 182
(b 194
(b 165
(k 0xdf33cd93044fe02a7a825e96a889951915a4b9b2608de679d67b1055aaa715)
(k 0x13f89a2ad91b2a0b9c5c66eb390a85c3c26709779ce63c1482982267093299a759b21470f334f62a4cd5cd1c7390e4a98e5c95f19))
(b 114
(k 0x6d67aaf711b267afaa49befb44c4b9d66c8da6f99eaf1018aa126f99e89bbc39d42469b26f92ea3)
(k 0x424af3bd112d95a51cf4272c180a667c946227093351128e7a5e866beca3aea2c8f94688a270315a8f97a3ee0257a22df)))
(b 192
(k 0x11f2c45d2bc974549526c2de22ba9f64d9ba182a93ec9d47dbf093ac444b7b4a7a24edd48c95aec4c7d9164e9b266c0c30ab78aa5e8098e849014449d9e92347ccf818cf455beef)
(b 187
(k 0x44d6f1537c37e4a37d2d8499b511f2aea5a909166f8b74448b4b4304dadf376136507d3b9025e9162f58ea311380a82889d67c9ce879b28c860ba5334b5193646cc0e133d)
(k 0x375254b5210b15b9366f9461173d2b49728e5b091119e851b6e5b13))))
(b 102
(b 182
(b 119
(k 0x12d234a116cf122c96916eb40c4c8e27d916cf04ec7cbe3b8f21d99edf)
(k 0x1edb6bf254a133c22c797892e0ee9d454c796a066f87dc25030ef7da66f167ad41beb52647931c8d07796a85aa0fb152a4996d823a84d937d3a1525323c7d284e717d9eb7))
(b 187
(k 0x36b7c14d03848fa639d6bf22c36c8d2993a508a14c836b558e17edb2748f17cfab712d849de898b64694240516638f681880c25295050f465bebd)
(k 0x1ad9ebac25255743cebb131ec242f175a2289a2a63cb4df)))
(b 97
(b 182
(k 0x10954b0425a8b84ad4cd2f4af2fd290fb5a95a2fc9d37d5e669ec5f9f7031123ca2a6f88206d6ab655e829d65e86cb6cbd415f6424fb3ad2944ddeb7)
(k 0xf34ebacbd37529444cf05fac5474b67aaebe4446ca6d8be4ba2a94a3e5e8ad2fd9f09))
(k 0x3cd2d0cf5b9be22aaf37cfb4e65b17))))))
(b 169
(b 127
(b 146
(k 0x1093adb251af43d9523cad46a90944d5236a324ea3eb9)
(b 90
(k 0x47dde55b6411db23c942a3444c72a4146791edd65088ba5b0944ceb4bad444de66c9f6267170f36ca1699cf52954612b1)
(b 170
(k 0x1b30931d0d454fb48c16aa3274fa4fe2a1474b4fe12eb)
(b 202
(k 0x3ac4cdd609d58c65e7090c2899d6778a6639a237a2e7b0de4ba128989d44ca37997e3bd2d44dd65b)
(k 0x10d6397e2c5a25690d1bcad52d275440f2b1799e289df6129b0fa4b94675837aa46b28cbf4cc9b849052853b5650945513354ad1948d6390d0a3ba61a8a9e2973bca13ada32d)))))
(b 132
(b 146
(k 0x3dabce92a50b29448891494a3234a10f248abcda194914bd09464fb4484895e51b9cef3d909057c7e2efb44d1952af44b6228c8d6858914654747ca9449d22224e95e63942e73acef3d94ab9)
(b 194
(b 121
(k 0x2e4bd1095694ae9464fb0fb8a90eab)
(b 156
(k 0x1d2bf494b9)
(k 0x5fa8d092229394a6d9e30d22d153bc4e5720b63d8d6bd2fca905b46a4a3dae4b1828ab071579565b028d7a711f4765c9ecb106d9ecaf4cd7a589526b86a5c1723dc15ce15e7b2fd153bcb178aa2a1)))
(k 0x3a4ad2f57d3c4ef1acab1ecaf1175e956779368695f5d2c4b9046c4d72759823d884a7675a263dae62b3d)))
(b 137
(k 0x8ca129d185233ec8b4450f42c9113a22c32a12b742c51d0b4de132d5590926c63cb55d45d7305075cf606868275e6b740cad2d6121097994281a758ef1)
(b 107
(b 182
(k 0xd922d4b4f4c142422a8b1bd092de0a57a16fb12747d156a9726094216e692e48d22c779f66e9467b8286092e519ecfb2be16e72824b43dc652747c3da4f0b7394a1395693abd28cdd1a4af455f6df)
(b 192
(k 0x3ccf93ad134342de2645d74ef4449fa4e8891f77cf447dde85a2303)
(b 187
(k 0x869dee73e4fb3ac54888b9cef31cfb5b9d645db4b2a268694677d74869f6519d60de3f84cb4849e6609b33d0bd6c9aa849f7031f6459aa669722bcfb3bd6e374fb568818f6bd31d46df)
(k 0x7ccb51342d093acb1))))
(b 102
(b 187
(k 0xb709ebcde27d2a452b1ce9254d539c8b37cad1337592eaca963d9421dea163a7a0518bbeceb44dbebd)
(k 0x57b1ca514adb254a1234b522225b110f64491b05275ce819f611388b9c888be1d8eea09ec8d6faf48491a8a853d7a974558e9ea0645bc4226df40c97434fb4eceb5e87d39cc7455e30f))
(k 0x2fd42e73acb731d11354db3ecdf))))))
(b 175
(b 127
(b 146
(k 0x146f3)
(b 90
(k 0x48942a33ecd907db3e1277a266cac42a9425692e8283c546a16a90ab5)
(b 170
(k 0x184b92b495246798f96c942af2d4d70bd67a8d113bcd5)
(k 0x3c5425f9f67c932569a29b05f9edf2455e2909173650933d217dcb4ef3ac88a464ea1e6a9de0a32fb3c5b2845aa6677a42eb788568b70944c7b3acef28de73d))))
(b 132
(k 0x1213cd131ec9b3ecef22c3be0a21a90bc5427d877aacfb60cb41d2ef89946569d67d94adf)
(b 137
(k 0x8f7981256efb39cf34b8fb60aace92fc16f057c903739d277ae43cd6ef116a5f9f6519193c5232fc1a52e5197e5692a60becaf3085bbc5252bce93bcfb23ca34f4da0fab74252522ce92bd22cf)
(b 107
(b 165
(k 0x435be8aa9275a4e889f32947d214b4ef05ba5d6a8c93a588de3495e8697a455824b5151ecdd6f9d717)
(k 0x3051f3e53d37ca340ceb2bd293a4065369d6b72455e0df94add4643892add3d2bcb1484f922d096e9def3))
(b 102
(k 0x19f2d40ca1052bedb2799e205f4e9f4995080ee7d87a74a12251537d9eb711143cd9678a110f2762ecf444f3789be74ad41f5e2459d273a1a3ed036c88bbedbebd)
(k 0x3c5033ec15ed97c8dd799f613b6da22f939cef04bcb57a8a9be88beccf8b9d299))))))
(b 159
(b 127
(k 0x2d55d434f343cf942426709bc9a2638b14da42948af434a128cb12d4f74d08b99aae889172858f2d22e9ca2296a1e4acb1354b52b5f33d)
(k 0x2bd6ea6c342355e50850add5d234cf22e2e9e85abcd174f52d254db31e1ea3096abceb45d3d5f95a21ab15752d4f572d1))
(b 165
(b 127
(k 0x4449b1ec55ccfa3a1e94d351f5742957e88c0c67a2e88a3f2d)
(k 0x5bc5cd12154714a4c9a2db4a49501d56e88c5e0a94a3eab43c5183e68eb728d1f6b91e1baa352caf87893c251148c8b9481d5565fadc1d56e2ad114590a6fa5ab523cc12be2ecf))
(b 171
(k 0x33d0f7c9567783e5728933d2d22c973bd03085679d63a92eb76b94b790d7819ba849d288a8c3be5ad115d40df2888292aeaadb2ef3ad6e7186baacb9294cb354c736ce34465b17)
(b 161
(k 0xb71e50924423ed75cb9c86b348fa726ea2611685679630f0a384a1ed5)
(k 0x223033a4a3344a5464d532cdb3ace343d0d09ec3d174a4912a4d96581af19446f28ba52cf355ce05fb3e7b23464e72ac77ca4d9355d2f9)))))))),
(b 121
(b 164
(b 90
(b 147
(k 0x47d294c52f48d1b22e85b5d0f21c4ee167e97a6daaf2b1315292e8f97ab3c74ff)
(k 0x11d4e94a6bbf4bd0e75595252929474ef4eccd5d97ae904ed570f45dba43b6c4ca3e7e8ba2950346d1742d1d559273f40b71d719948942d76c5))
(b 82
(b 96
(k 0x669c31d264bd59c3bca5652d4ff4ecad0ab6597a7e895c75c2f5)
(k 0x74aeccb0fd6687935d311d2ef196dd5d8dc7e99a488da6d97a70887ba51d2f4b53fce13753a5b0ff4e9ce6c9c20fd669cf993763a7f06d6d9ce5e9964e9220cdc2ad))
(b 122
(k 0x95aec7f39ca927438506ad0feaa99a9d9c297176739524e874e54fd3852e56a0f1d)
(b 110
(k 0x176972b52d0cb3855a3852e6b12b949ba3f9c2314e18ebd45d9d26692270844a9ccb3f47f374e7629b65b)
(k 0x1ac7f024529659ac2e29a5d3b18a6b9fa7089d25d565b0c51fe3a27418b1d29a52bb32c7f2d9fe5692e18b2b384cb3bc5d9fa4b9596658159dc31d36dea83)))))
(b 168
(b 194
(k 0x39cbd32d1938d3318a7a9326197666996699c66cc2c5153b85a3e9982dd948b32e1ee9085bd58a5799687986db)
(b 187
(k 0x74af74b4fd1749c8b873b4d63454d993aac83a2e57b6c3162a749c265ccc8c9de1065f1ec7f629baf3)
(k 0x3d4e12ed09464a2a4e849866f9c26da676542d170ef948cb424ef3142eccb6ea5677c2e4e8aa2e70a333b1b6629de5d8f342dae6fa2e619d307)))
(b 162
(b 192
(b 194
(k 0x35d9d0d78ca3e85d143658a6b997030c53da76db)
(b 144
(k 0x45c0d0b4655d1acef46cbb4ec5d9b6b1)
(k 0x15d1ec7f22c6b3bd0706291eda77962359753ce3a1566ddcd032759215edb474ef1ac7f41d04aea8a819de378d7384db4586dd25812ed060b6f35883716d3b2d4f6a7)))
(b 194
(k 0x66b6cc547d7132cdf4553b10f334df8f86bab32748d4785a2a9792b35cc94554f37e3349)
(b 170
(k 0x959fd591ac9382d8f6db3ce3e978db8ca2a6fb742b32785a2a24e9d96cf67090b4545f649bf41)
(k 0x2c51922c181bec9eae7e9813755132c7f385e61bb2729d0b3868b4955457cab334b99397a18af346d0785877d7d333cc162ab73b35fa2af1b16cfd4cdc341))))
(b 174
(b 110
(k 0x1873125836972b47f1c23f98a5d9ba6b0ac32d8a708f2619221e644b140aeb92ac2f385810468265c7444bbc254c5749e65cb75765b)
(b 90
(k 0xe98f912ab1de8fa5acb3f4c3384b285366c1f5946f20d960a6c555a5aa541c374e132d2b2f4ef989b639cef94a5c275fa559de141c0c75d24acef65832b8cab1d2892858abb)
(b 122
(k 0x6049d41d1f4b5514a420c6e23ae92568ea52fd0e9a0a54b6bb224959e6739d21fb2b94aa297)
(k 0x252974b47f2b4a504b9add2d11d27798ab2a5acb384605a23f92e14174b44d607974b445949574832a74e1154957e8e93bd962bce346ce742c95224f362aecb683))))
(b 170
(b 204
(k 0x2ecf6839866c9e70b35ccb20e6c9ae799966fc64db0df52a32738d939ccd5dbf40b67b629aee1)
(k 0x11f48c126db7eced2d43ce12b2a3a566b9ba738939fb713861e1fb719d8d75c47f2b545324df594dd8cd242ede61af072eed28f8156c5859b6e735e5a47cef39cdb32dbb29))
(b 182
(b 204
(k 0x1578ca931d4c455e3a719c2669569d8c56dbf4df0bb3f64e9baae5ca32858abc2cfd23a939be9da2b1f558ab6d97ae7)
(k 0xdb18a055c66af0b3149db6dcf3132cfd12d73a329da3a11d859b6e76ed24e1))
(b 192
(k 0x55bf5272f41265b2f556d922493a327eb5cd3514f30f645976cb0770dc973d906499561768939d0f3f454a824eaacb6a28b496c7ea4eab51516e9)
(k 0x176fd0a75a43e649234925cb1116a883edd1ec16d067e8d665855a9c170b629aaeb4d25162f9621dc65826458bc5f0c5579125e94e370c55d996689fa5c9225e85d85e6e94f5f4e96cf741))))))))
(b 126
k0
(b 127
(b 146
(b 168
(k 0xd52753b2951f17a4995e973741bb3b4446e70aec1e4be5e9b29193a8f952559861b32d47d5e6e8af3a576a3)
(b 186
(k 0xef1e4a9274b68c94a5ed04375a4971fc017bbd765b1acd51e437a092e09519489af9d25b284b90dc971fd192adba7b1762eaf5072178f6bb1fc6b2d523a0a8cc3)
(k 0xa3524b52e4ab465511119da922f698a672d14758d462ed332853b77d0455d6a55952579768db75e3172366c9ea69a32799c21195abc4bb365113868303)))
(b 141
(b 110
(b 164
(k 0xdc972b48aa3a7f05f25dfe988d61fd578e906224b6a30831b92e37926628be4e86b3f9153bd1d28cb729)
(k 0x55e566291d4a5fa8dc25111ed2d079c751b446823783dd146f16e5af503dc74621b84ea8c892d8de498f516cfe569feef))
(b 117
(k 0x11d3d4f91297a9de7f8371b4e17ca3a1faaf274894b4b67b2124784b4a8ea2e9095e84258a9f8c512a3095af4c581a221e644a23418e9c242dfe3cc893fe128b)
(b 119
(k 0x91274f5097819ea8ebf50912209725bd47b4c483474ad3ea12a3149444a4c75ea11fa4c7531424ff7792e8b)
(k 0x52a0c9340d2d1f481a5a1b9117fa3a3f9ec3d5463f86d1fc8f9ea7790940cff2da251611230836ef24c9d28c8e9fcf6ab11d3d92635906969f2ad12d2bdf25495a7fa3e84a3ac3))))
(b 161
(b 174
(b 110
(k 0x2831d06d594c4973fc6f0ac31702a0ab27fa468ea32344a31e4ad989ac4aeb2aeb1a1e3414a546c08bb4a5de15795da5535663a5b)
(k 0x464ff294af1194495e42ca562cec4ad722b256a851562862a2c971e56a18a792b49757bc40b697449274c51d4a4975450637b0227f2b1e5813bc8da16c521c4b8de62a7516bb))
(b 186
(k 0x418aeef5545ca527a962a89fc60576959815898a8f9e2a48bda8c2d9063f942b10bb1ad06284fe7b1295d9123da2ddf4115a6287f4a4a3316a6f9)
(b 168
(k 0x1aab149d292ec57e4f154cd2328b190bb4c9524598b1f)
(k 0x141519063fb023591b5148b093504b645cc457a8a831bdde11b62a17494441772b4c98b1f7cca462a76a4870c6e8205ba4d053b1471f48e52093c0d263303))))
(b 181
(k 0x94bbca9374d338cd736c3f9c67ca3e7e9b69d8474ef1b4cde2849fec53844cdde70aec51a6249a5a84a528e888d55ea819fe15da9ba4446f6a4986519fa488c328ebad536df297)
(k 0x56bc4bb25cf930c6f044c5d094cc57789c67092e6ea2c6281fd5b4111b62b75e2699c6708e17c9ec3e5124b95a3f46f3f9a2b1)))))
(b 146
(b 168
(k 0xb54eb54ad0969ae228ca3ebd3dbd455cd988a3ea312d6a92651a3eab3a42e4ad3595e5183dba4fe222bd3a5472e65a52b0c2bdaa0915e8da4e9ec830da74a8e22bb)
(k 0xbda090651b440b749a09babb1fc5057679c0d0f30d2d1229d96a5c8445a24b8f6b928c27682bd2edcf1725a0bb88d04a346c836aa3285a0647c4b4a388d05514657af5))
(b 141
(k 0x1f254b543bc53912ab1ac752346d6aaec2b4f58891e4583fa748fa3a8b424af5581f27b2d92f11088d06768b42576103a0bd51d424216f5239064b9f49392905b94cb47f24e228ca3a84b9d46bd)
(b 119
k0
(b 161
(b 117
(k 0x3aa22b917b8e9fe5195e85ba42951681874d052b4bcb984bc41baf53e652988ef4ae120dedd29c8312f95aae519d43a8a235a9295a2e3ad5)
(k 0x8e8f651b550b2948d2accd3a4235e255884ad5aa0795895e95c253ac31ea7893a3c99a48878c0c4652695c24f512b6aa331d689aeb9))
(k 0x30d6a8d1765a8fad54651f124112ef5d986e91d2498f65a9ea3e8c324d566bae4db0b9474f535de2559b6a1))))))))⟩,
⟨(b 121
(b 82
(b 226
(b 132
(k 0x15cb92845f14c8326c0fd0629936138e62bab4df080cb4b66fa0aa7)
(b 147
(k 0xc91dc7f94a55a2c52afc638209945918469558a65c9365094a7f099bdcff6285b5fa9c4c85e53916398fe138aead)
(b 157
(k 0x1565b9d8fe48b6410173aacfe5cb2485073a446d078fe3c9f610d1f9f506648fb19ab453a06bf)
(b 137
(k 0xb15fa64c70994e98e19ab4a7)
(k 0x1073fcdd1ba19ab409d80ccd6a529fc04739ca4be0cd5a159920cc2b22cc91cca736840a747d22c45a9c473ecb613345b1505364fb10140e529e962678df8fa26e73faacbf)))))
(b 190
(b 146
(k 0xd121c04bd2ad132d4a70a7a0a52ac9cc44ca580a0e7f)
(b 194
(k 0x3faacde9d20252b45132fc3f9daac97e7f9ae0e71985e239fd5668b24a7)
(k 0x1fc9d0ed8699e878f945e7668837a74d73b60f4d44ca7083b027f2fcde56840ab4570ad068988e0bf35a94b52acad649df3d)))
(b 163
(b 132
(k 0x6b20d4d29cdf2749b)
(b 147
(k 0x13b5f42669d2b4bfacc0cc745c44d3a56a827f8b63f97f3d0ff378999b28bac8fe638b55fcb48798adf)
(k 0x94a2cad1fc16b3d5f9f6368fe56c3c4059256a1e8c9be429034f5171fcdf629295351944c534fb7fc7d3aab)))
(b 199
(k 0x70a1e7690d7d8dd2d4a72760e629ff4d0e1316b22d992429225f8fe588f93fcb941d3a68cb443d3a8ca26559d2779da13aab3847f2fcad7fcf43ecd74e98a94a2e8f9227695b03)
(b 146
(k 0x202912ac3cd56c5214809e67fb850f07f265fe81a0248899bfdc2839a29d)
(b 202
(k 0x90c3d3af348d3b13af9365193b4275e66c9ce76a33032fc364c55393a64c1c41d3a5f9065684716ce11beb225a8ba7592ff)
(b 210
(k 0x344ed3fc1a276c1cbfcaa1e375fe7ca0c471ba398b65a9da6895b5921f310f34e9f2c91f66ba2e8f8e72f4d176a1f0d)
(b 194
(k 0x1c237d645b1c2378fe2db1531434852440de8bac8fe97a74709f62adfe8ca1e90b241f7214e94eac98ebf09d5294ed1)
(k 0x399bc8bb028697e7695a6e84a602ab2749135ced2fcad1796c97e56b86b303)))))))))
(b 163
(b 132
(k 0x29d5545c5b035c655a2d9d21d8be0b7135597e4e94b3d4945294eaaa6c629725594adf)
(b 147
(k 0x4cd169d404df55a3e6d13696a07132d427a8b558a61f9324d9be42a24819166f912a5)
(k 0x4e9ac8b4a4819928f99e968da589b256c5c2755137e3e3649d43c899fcad9e87db149d3fcad8b8819cc7f37c85096c0cda9d05b11c5f1cc51629f644d3a8b94aacbf)))
(b 190
(k 0x266a22b4b4489ae839c24e879b2532429f33d0d73460e89a527099e52a6cab1176493a7098a4289d558a613389ae4ab41da2df)
(b 199
(b 107
(k 0x1030d9369f6948fe68cb49b37c459be81c4cb113a709a2629f68295a6920a9e9053ed1931606869be33)
(b 132
(k 0x534f93ed5a969ac1f33d419364582dbe4fb96a9cdf)
(k 0x29c6d2c48510322d5a969be5c936206893fc5353b8413acf3e94e58b5c274c95a907569627d8fe5f82b69a6b37d0307f6fa0656cf4b113a56c5cae16ac93149d2fc6d2c46699)))
(k 0x2b49121440d5a5290a4e8e6e10ac81b5c399923f95a829f623ee746d333ed3aab14e769e67d9560b6a74d9bed1)))))
(b 115
(b 82
(b 157
(b 101
(k 0x6ea1a8cb442d8de2f8fe23a1a6eadc344e68096a91)
(b 57
(k 0xc752b24912dc8cac4bf2f46488a6896286a64b5192329623ca1aad)
(k 0x1192ba1420dc2ad1362a85a5a9fc43d32bf2322d95a1e57f390e1568b63f9925fa1a4d84cc169a14e5b384ad1b4731feda6fc8c91099419a23f8b66e8e6122551cc611fd5a5f)))
(b 137
(k 0x809fc5b05b408ae238deac91e248509bc4c9cf0d31cfeb729a82a023fb4470936829ce24afc124f232a0e63902388c24683089c5f41ab4205ce52932232a1205012665a06f0ea648316e0e9d)
(b 147
(k 0x27499a1e0732bb7d21264bf838fe6495ab5345151f2788ad4360e5ab1c0de49488a6569a25383ca9cd5274d1509023c50752d0d639134ec326964ea4e919bf0743532f3)
(b 132
(b 161
(k 0x43c9d45511434df1014898e5393a1e49d1fd420f79d924911fd333d)
(k 0x3dc92890c563923014ad0f264879f286aaa99a4ab2ada22b3342cf9444f72646da2263943019e9074551142d0d43d053e65ae7))
(k 0x489ce80b54732d4c90a15b9225696a15ac74a4914ec245baa0a52568fe86b9d331722a4891e1427f4a5592fc91535ce5384956ef31cc7f284b52b50d2fd330f)))))
(b 163
(k 0x13d509024d9568f31c8391e14e6f90a478a7075a9022071341d8ee1079639be80a9a2db4496a0e9486d37da25f8b71b49b4b47f2fe1e202aba76f31016296e6897e4ec1d2d2d5c299)
(b 91
(k 0x50902e71420be91204a173aacc7037a85e6538a64498ee115a489425b8925f85ba84892b45f47962ed040b9d3a39d7e56b5c1e6dd1cf2d1e489414d7534b6122b135cd66384cde2e73cdbed1)
(b 181
(b 64
(k 0x92d716e6b95a4b61e629be294f12252d70a3d4d04ca85aa1fcad6b9066f98a6497e202a53c48970cf453606276d7264915356e6f8c770c5ca68de64a1ab686296e5a2941e5e280a85bed1)
(b 55
(k 0x24556e70a1969225895ad11e2e12d4249425a922ed0ada6a0e5ba5a7097ed70e1899223f9626797e99)
(k 0x4956b5c384d7428b63ca3c91136629be11ea135c995bca4246066295a1330120c791428f5bc5c4b4b6202a16fada5f95ad1)))
(b 190
(b 64
(k 0x132f345d011c4852d4c726c26d3d8398e44a2696a42e127aa095a5fb5c12d9e9ad9286ada2968331d2d1cf0d5bbb4d10f3708f33b6266e870bb5a2df)
(k 0x47bfcd13247f0b764a7a968ed6fc4c4cb3c27a835697e25899384d74d9a2385bf07))
(k 0x31c43d337398e99244ab1236785697e852749983b5c3c5e6879ce091739acdf31da21e7073e50540ce9434b52fce14c84ec650f434f9415032fdae57))))))
(b 137
(k 0x535f26b40c4c8f68a94eb51bcd12c413a5f1dc6f1fc573e8379b4ad214792441b682571fd3219237b550d07f3e95674b647fb84a38aadc8d)
(b 157
(b 113
(k 0x4f50a81b247937c6c8fa6fadc12455328f2a30869a5462b90a1942f17c573d91a8b)
(b 119
(k 0x384bf3c48923ce93643f8aa3691e5357e748493a5222968b6c9ec9d892809b244a346497e56946918909acdf489b325)
(k 0x3da64b12067da1a50912cf2341edb22ba2a64b543c4853d864a0a7b495155f91a6a956c7)))
(b 147
(b 113
(k 0x4347d9b25b9427d0613296e508fe9929c7da423d9031ac7b4c91e53b240f677bc83e46a1a2ba2c1176d494f783942df)
(k 0x2469909fc051550a0e265212248b245e6c51011017ba65f683a1a3492292af4d5045a256e236893dd565f87ca2ca71bd7ad9))
(b 132
(k 0x17afb2acdb33d153dcd52443ed7a8c9055fa7a7b91e929366f84f4f6bd26cdf2b602c7)
(b 182
(b 113
(k 0x7bb6516fb2acd51544323c7921423c3b64a1a7f11622ad91ecc7988f21ee1a455bea3)
(k 0x18afb4cc047922507244a3021d8b015591e7da1a21a8b5690ac707daf50d5196e1bc332342656ef707b4493281a5aa6c5556d9))
(k 0x3edd2638fb80b1422daa42ad44b6027d9fe3ec7b81b645e9420f6bd3ddb22b91a838364f6c50bf4348d329bea32158f1f)))))))),
(b 169
(b 121
(b 82
(b 186
(b 204
(k 0x32e52e94dd0551cdf42d1938455e16719ae65a2a6fa3270c5c64ebe739be45d9a70a3240d3355e76fd)
(k 0x9dda52e8ba52f91334b9fa81d55495648cb74df5444b5d2aa9fa8ca92266e9464f36ee542f4e38b9d2659e6709fa73))
(b 170
(k 0x276d1334fb385495e44eda2bca3e49a5a3f61e8bdc4a4a5a9da3e8bd641fb0b315ce6b9f6292fb4edc34109d95f417e9e66dad27da3e7c96a3f497359df29)
(b 182
(k 0x25424dfa70b7c875b4c53e4d736c7d8c52f442df6a395e9da326697aab36dcf2d13b37d56dd)
(k 0x30c94936122af3ece11fa73a75860fd73cecfb1337db85bf550a3bedd287a666dcb44a57d1297392e7da5e8cb0eaa25e5a6ebe4ef))))
(b 122
(b 214
(b 164
(k 0x79979ce4309d5d94a8b11d97a328a9cead09510cde2f8384c2e3274a63c92f3f4d697)
(k 0x436693afd384fb0bb2195a4e9124887d9bc739fa6b4b8225f6e13a4e745c351906b56912302bb4581f1bc8b1e489219621c2fb25479274869e67e9ad2f09))
(b 70
(k 0x56a95173e4cd0fb55a2e5c9c2bb)
(k 0x895c44590f0d2c51f25c82c5d290a6f90fda09ce39d29384fd7c9631d07eabc6b548be589121cf41012afd21e6ee2949a3093e5762f4892bc6b5685ecb487434d71ac3eee24acd644c252e4b)))
(b 132
(b 170
(k 0x5daacbd3ccd713f7db84cb)
(b 186
(k 0xabc5c449c6739725e89db748b425d2709e64b26d55)
(b 194
(k 0x62aad26719af7121c73156414e97da666bc340d6937dc251908b499ae2da12ef)
(k 0x11b2ae0dd24dd2ab55cfdaea6679c3439c93b6a82719c2bec5c2aafd3a5760e9b6aee1255a6c126a5709ba738b2bee2e77852b841773f5963ee93ce12df))))
(b 182
(b 146
(k 0x85aace30fb84b849332cdd)
(k 0x16cda64aacd70bb6296239d0b464e12f45daaefd25c74db18c3f6766b9ce5d8e68fc0c20a8597a218dd2f52e5daad03739126594a4150b464bb294fd6b8a51fb5747d3b524b8a4dc28b))
(b 192
(b 170
(k 0xa55b43f4e7a0a1235aed1f0fba4a961af1f7ea12779ce93)
(k 0x141434cd324730bb275c64497a499ae6ea928b16c65976359267c84985686aacbd32cbb3f46b232ef458b75d1335da768daba799de15155c7d3b3853318abba5ea3a6e70a16bb25a931d))
(b 212
(k 0xaca25162b0ef5953f48dbe93afa8c9621dead0ae5b0925c25df284a1e70858c248b384fdb69ae2c6ab1d)
(k 0x95a2edb093bc5c526a09fa24d094b9cf030aaa2cfd374938687e35aba969de49d2d24cab36d1f384fd0bb74996709fadf84d951d)))))))
(b 94
(b 146
(k 0x7c8b38ca136559274245e26e9120f8af244a11eda2b9048b74ef788f6116f13852317c7b5194ab5)
(b 170
(k 0x565fac528d1548c9d2b45794694828e932f22d3b5e95ad9)
(k 0x6f22c5f5516295a589170920c2856a5ec5c6b3e4ef1a24d8b67ca2a35a2e779624bd74868f928e2a379de0fb4bc34ef689b23c4fb28caf4ac77b66132d)))
(b 103
(b 82
(k 0x40dfa794141be3a314ad4a60696b64d118a3c96a70976488af4b4f9374c2a10435e8d67e9868e9f28b9ba970d128c5e8b9ba8e9dedf)
(b 70
(k 0x364c5244d12b49720c40cd644a2e5681961abb2857a6ea2c2bd5a51b0c6a857a8cdd345173bd768c986df)
(b 214
(k 0x5f84b7cb1097799bec32846f3449b17a799864b9423c9de948de1423330c5321ca34a61a8b)
(k 0xa0c5d1d418d6bb4b5031f68a9464b9fa6fb0c969de358bb30cc538cfb22f1d849ba8b09fc24ef5da06345368e9865692e0ccbd06c833744ac666e9bc4252d3ec66439ba57459636d))))
(b 175
(b 82
(k 0x48e5a7ec3483474949f28ebcc13f57bf60696a3ad90bb5e9ba22d2d3e4dd30a8428d6a6e93adf)
(b 214
(k 0x10d40c974b51d0972861aa894694a2c225b2868de48b0c116f15a93adf)
(k 0x3bcf95f54545d090acc260b2d0f15ab7c6f344c30fd4768258a0ab49b24b9be0df8bbc4ef9686fc5dba1bea315e96a6c256f35d96a5ea2cb1849f36d)))
(b 193
(b 82
(k 0x12d5652f344fd3bc4a5e61f32f6c9e30345c8f91f22c6f386963e9d23e65e3cda2176a14edfb1d28286a3aac85dc5dbadf)
(b 146
(k 0x1d25c9228916a6e9465797af10a3475e277a1a09171bf45e942f1174e13ce12bb)
(b 226
(k 0x1033f54668a5a5896c2ee1a449e26e9f28ea6c4b9fac317a2856a2f4ba3787dc346f40c5d4b51d45d768b)
(k 0x968d6ef30cf940c2ea8b565698e8f361acb09022e82bec36ba7ca128b884d2e5a6198c818589e4912a4425e650aecad4d92e968176f368c350947516086b121a84a5d8755))))
(b 76
(b 229
(k 0x43aab0d2d38cf11acdd1ec9d0ef45af4d11363c92e489be6e93a688613149d3dae43c844b0d2e4e8f6b107b7c87b314f32531da9a062230d425174a67ebb)
(k 0x22edf40d1d3e4968aabe46b618a681a5cd13bd29252dd))
(k 0x4bc5496a063f48b4b4d128cb11ac838e9176fbbc436aa81a52969de6f9e2454df8bcfc1faf34463a8ba5b19)))))))
(b 82
(b 164
(k 0x364913ecdb4a4e13bd5312b81cbc3ee2eb698694c54fd)
(k 0x3cde35530c266cf4449d7da76829d32d3f4df1ba1b72d24df6889be11596d24dd4fd2f1badf46553485e31707daf52d374c13ce3a6fbbc889b66b9de79851c84f317650b452f37de303))
(b 94
(k 0x10916a60c5c8bd742bcc16286cb14c184a6cef115519de50982689c60a367ad422d5ac17d9b32d16a7e9ba749e677b7c252f36292e1e2b55195a779c303)
(b 70
(b 194
(k 0x1e235cfb38e2e6ca428b26d0d3a5033e47db0c45976309326b9b222cbb234df35cd9448f1364fb37d5ea3)
(b 170
(k 0x176a32f425db279abd490a34492ef93bc122b3359e611b35a2c615d90f3cd5e509bef1)
(k 0x55459afb17574f30975e91279c25211ac345e67da1a909f22bcf13e4dd436daaea6c3f55a5191690a2ec33bc345e277a1a2fa928b859bf5badf)))
(b 214
(k 0x1f9ae068e836969f2a34a4431cc3ecc13cd5ea891e949f29b151b69be86a5a90a0677835ad4fd40cf33bcc16886b426528b15e7189738df6449d281825d63097989790e9717c43425151bdf2c3)
(b 226
(b 34
(k 0xa7094b4b13e41de52688e69b3bd0304ebf4b6c322a4e9fa6f97a6e986a322e51a3a5e8c528d3f21e12819ae364d7305ba8b)
(k 0x10e8b26cc328c1cc5b518a60872fcaca345963090fb8b9be2d936dd186f93bc256f19688ba2dba79837de67da8c830f3c09125a97a8b848837c9de33))
(b 34
(k 0x7dc5c1b9a2df1ccb126c1761e2ab444894590d498bad27996945cef2f5466f9371d0f345a128bc0cf90fb3cc8920a9784a061ac9717c434246f16df2c3)
(k 0x3747e91745c74f31cc344d65ec0cf928c575f271879cee12c313a519badf))))))))⟩⟩,
⟨⟨(b 109
(b 122
(b 84
(k 0x13d5f95463344b31e4b532418c796293a879ae1e73d35c632d495789b25106488479259464ea4a1f495319366d10118caa02f80b15ba6f831b14533c86292c5b0bc5364a240ecdeb1)
(b 120
(b 117
(k 0x27ef940cfb40454df24cde67d9b76d43d1141c294958a85b254de798d7194f368879b6cd72556606174905335713d6b93274868a3ca57989ec560341)
(k 0x27a3cb14d71ba1ae3ea8caa249664283ecf4331ac834e992f110341dae798f2319b26d0794c8da378aa64ac4629f69da468aa0e9ea025a9daa5))
(b 132
(k 0x5dc2d19505253b4f70bb2d878a3c814ec6349566a69468cc1c2ee668cbec41cb65193b01)
(b 144
(k 0x464fb224b51b47d0857d84cb146f37cda46cf318cd93b4e94943151e74c1d662b13a36a7a4287923ced3cd3d599928084a98c8f405765b025c6d3d78858bed031b5b2749e683832a34ab3a576a3)
(b 204
(k 0x41ced3cc3c58a0aa891b4fb0f347aed665b404991661126c9e46d274a541c298c280a0e4caec16a3)
(k 0x7bc94fb0c54786d4e90a23d766496c630b6868a625a4a478265e6bb3a4d93dcb53eccb2c416a3))))))
(b 102
(b 146
(k 0x51c9e89bc50733c8ba067ba5a76a02878b6cce263321e9698a81961525598b98c2034f48cb563a1e5f99e13378c1cf340d8a2243761e80bc4c548ccf65879ccccb404e73a6273d)
(b 66
(b 202
(k 0x96c04f941c65976838da67a027496a2ed0f96d645661e81b744491e80b446b97683afc3ce927ba028ba4283d0483a06799f274a822628f29c835057713)
(k 0x4b282898c62ec63504cbac89690b520895dacca7167132fce745cddb6c0cd1068e6ca7998acaccd139d138f879e6d1387c740fa4f32f36259ba68a2e44c35d6673d6459b7440576a7202d12fedb2d))
(b 98
(k 0x9e515b40f27f8698a73976989ba41a266892c63)
(b 58
(b 186
(k 0xf92ecb33ed0739cd10992a8f2599aa5d9b23650d73c7c5d60ea28837c9df3d0fe4cab230966739a30f)
(k 0x1e3412629ea266ea4205f3d5157545eb23314144cca5d9666c800d65136291c0a3132d4fbacb3e90aea3f87dc84dd39d1743e1a688b339d13374d123cb483))
(b 50
(k 0x10744eda23d650d485310b352a62a0889d647f505312399f3d0b3ac99668a82a69d29295987858be4f343ce93be7b1d)
(k 0xcb262bcb02b298b3d4742fca66e93d23e26238fe55d753ec7d08f8f97e5127ecb45eb21aeb329e8233))))))
(b 98
(k 0x32e4a7f5645b22621a1f9fd13324bb5664a6e8c7651ce308f204b8996c6fa72968c64f59a4a4ea3c3eeda408da8c8fe2db1d8087f10196836bce3a4b37d966493a2ca8ebe50f325073b64ad1)
(b 110
(k 0xacc5c176c98e83c8771d5fa32488fe2823f97ec932cd73d)
(b 126
(k 0xa09b4911fe7a6b45c27ab56b93d5d96cdf032a033d359be92902d10bb8187e07d36c0c5b404ed2950f11181829d060ebb9e9bebf)
(k 0x5caec913167a5b01452a48aec7114ccb2667a17683cf43b5b56516c4347afd17))))))
(b 127
(b 110
(k 0x23aa1259f2b304c986a38e966891ac9b1bc8b1661bd3d1f45361859a04ed0b2a86da18aa1304b59ec0516359367f)
(b 102
(b 117
(k 0x1062996a75484b322c11d169d26c9931c475f22033d4ac533bcb69093214c4f4d88a8ccc72eaac92c4fe2b3d4860689)
(b 113
(k 0x37c5f22a8186140df682a0276b74f91da5098e429021be154f48112cc24b48dcf52f435211138db7d1d3a881023c6eda9ea2c2c902df474fef113d2d836258f223a3a6f89e89)
(k 0x6fa747f50bc46d3651307976a243cd3a369ae022b5d3a45a84ed3741ba798d9ae798c2c77888cbe5053651b454455e2c72050f3cced44acccf)))
(b 98
(k 0x1327f44ae4bf31cd1304144d7284ed1256543de29283f9146d13ced44acc16c4f1b5124953abb)
(k 0xa113a9e8d66fa0c9909d3ecf940475559ae5c9425a87f374b507f455f2a09bab34484eacc1bab32d9168c9c27d89627a8b0d55a92d1d3f8b337d3d5fa85e2c3))))
(b 115
(b 122
(b 84
(k 0x59a549d02b37a5a839621a3012d5e24ea84435014488e649da99)
(b 99
(k 0x70bcd2d1eea516af102dad5be30a824c8e635ca168c1c2fe7a358a6398b670879afd0592a02bb)
(k 0xe6a1325e20bb2da84b3465a236a245096a3098236a1e2ccd57688797e59a7af30b70145c6140d76dd)))
(b 98
(k 0x1af6d0a7b68fe55a1e6b9da31d94dd0632cd763690a5f88935d3a8f)
(k 0xa138517264ed2fc9297678889b849d35c44e7a35aec3683c9773d2d93a3987621a4a1e6c1225bed153a0d0312c2ec9d9e9030acdf4950116c2ecdf79a751ec9080aec7f9ea2eb1)))
(b 121
(b 190
(k 0x1ac1077bb7da2359aea72acbb14c5997e106f914e44bdcc9689da9b16614ab31b4ab274736e9f20dab341cfec3)
(b 163
(k 0x4ea7abf089a2d562953d44dc20ab459064ecf483b7c9b535a2a72c4295669e9f2809a220eb51be5a94add184d11fd3ac3)
(b 199
(k 0x2d49b2fc910b3255868b9a255a7a5d922dd0895a9565f9766f9369d10319af21f8f98b8ae6fa2613af33e46b9db079e8409ac730577ca0a7da2c9b37da2a7)
(b 208
(b 64
(k 0x3265a6f8c6d10b12cc956e8fe0b579db53a50b0cbf1162950164a3a509f24184598701589be1e713384ed1745335c9937c1765b418d62025b4593ad153cf49b)
(k 0xf34eb0cab26c365c24ea2e398fe6b9560e68316d3b3b4df68a9cbf))
(k 0x59b0cb147d1734420eb3619769d0d9819a282a3e6b956a7)))))
(b 190
(k 0x1135da9d012fcd670896c93445651d19a8c689ae649463f97e76a6d17076acdaa5f98a41c9d14701414c9344f95d9aec3)
(b 163
(k 0x28cc32d4d103fa8d6a58987170d95986b28c8b30d0737d6ae11665f883b856b3d)
(b 181
(b 202
(k 0x30d030b5769766c9d2a728c890bb2d682f12fc2fd866c96237906f91865a97e2fca35d9c301)
(k 0x5dbc4c30d1a69166fa061e2bb3ed874714d5a818576c331c8b37dba4494e81bb46ea0614e6edb4df45a9aa09012d58717))
(b 91
(k 0x16aa728cab31c95aecd130c1e4a34493a3fb5c30d16539ae6e8fe5fbcc2cc8b5a9b26e97e51986045c0d92b54650d2fde2ed1da8b9a25d8df618bcb84c345eda1c2b52fcbb17e5db0e7b01)
(k 0xcc1dab32fcb19e9ae25a2ec9434d120cdf26c5a9ba689da809c2132f337d7ec3))))))))),
(b 82
(b 132
(b 165
(k 0x33d9683abca10a13166653b04e936c23e6674a0276a1abb101414666e91673895aecde239920ca44e4439ccb2136e1abd)
(b 169
(k 0x6b37cbc225cea3315050c574932529aa3e95e889b664824a44f11b5051f5532bcc53257b3b0db5cc64609725e857b14bdac88e5d99329)
(k 0x2f56d2ed190225d2bd32dda29d7662943052745ea1682a1e8c996292aca9b0f057d4d7a5db9cd786a36f1)))
(b 192
(b 126
(k 0x57c5c8f0fb404d94c93345c8f0c139a4c7d73a2aab03ff3f17999ce6c91ebb)
(b 76
(k 0x2f41825f559729d073aadf62851711673aacbd23c7d80a0ec5149809f6839febb)
(b 66
(k 0x374bb0892f4abbc93f5156d0256a47a2c2d53a22e335d9de6c926a70e62f2c52f4bb80a9e4785dc44655773323cdb09fc2d75809f67faaedae7)
(k 0x10162aac355165193ab52968aaec4e8a322d6a76942578559ccfb0dd0b28d0762880be4e93b4f155ccb3ed775902ed6a65458860a75da2ca33c9b273873d642b1fc5b58a5d97a6d93a8b809de47))))
(b 168
(b 126
(k 0x11680aecd913a6ca5ed723ced0bb6e93a5784eaecaf2f5f6990929b5565d95e35d339da02405f6e7)
(b 216
(b 66
(k 0x39dae48a9a7d9169d3142f2bd2bdce45996a3)
(b 76
(k 0xfb39886488929d0374cb14ed024b669a314431cc579ba5e9267645880dcc99267172032b1ba4eb2df6bb)
(k 0x611e46e45982bb2744e84ea2c6d39c8936ce95d8f26cbec2653a6595e6281f8be655e962a32f209980de54613abb2acbd4594e47)))
(k 0x31435cb6158e68ba74ed2ecdd0b545a4a2f4ed29cc547c8b32cb76d0bcd2d3a5d9da32b515e56533ebcc3e4345)))
(b 84
(b 176
(k 0x3648b2acd73b417a8b5193b214543ed3a519aa62a6432b6d2ad46bc949a698ae7)
(b 126
(k 0xb6a2eaf304b92f424f3e90a1eb2a2a458b28ce2eab)
(k 0x2034b3ed1516a4c9ae609db0507dd2d2143d15bc91d2f39c4594e398a7b69daa69ce1162f35d0f29f2a5b20260a3e6c82be5f014550f305966b9da6f)))
(b 144
(k 0x21a99b9ce90bd87bdc0e751c157a60a325dbb44e956578891535595e4ad7686a66b22bcbb9785eccccf47cdb73a2afb)
(b 216
(b 48
(b 102
(k 0x2adf30d32cc521aaf2c4958e67c9b283a1e80b2abd)
(k 0x17a55a2cb12e4af08b559625cb24115788cd1f4155615f0165b1429e0a0e75ed7de27c9050ed53c048f2bcf99d817b17bdb9ca736d2132c23ebd39cadf6bb))
(b 66
(k 0x3aaecc50935a93a439da2f9828b2f48f1da9990586af28b8bb47828eab7da7717445334bd0f80b9c7d98a3ec3f23d76a7)
(k 0x17c2f2747385e97cc53299ea30ca17a2ca70e65d9166a93a2d50f32c61264ed13a9597a6da0e4c91ebb7d85ec44890895d9ae62962579560e2932657a65518cc7d8bd24caf7393a45932c9)))
k0))))))
(b 90
(b 117
(b 192
(k 0x2b2fb4545e55919c5d550bd9faa67d9fecb09d4bdf6889e27f93354d4f59d3f4bc73a6697d1c2d6e712a5ebd80a2b6d)
(b 132
(k 0x11ef11b42daed5ecec91554065258cd7a53aaafb)
(k 0x10583a76257333b5f6aa8968081960aed32c9d4cc76c05467c883a029da676d0ab5ea0e2af2b41d12539b6fb8bd64565174eca72cc6648aaa2da4e91d46ff)))
(b 113
(b 102
(k 0x4c4370449c45e358acc35293187c374631847f1781e478cc28817b74bd24c6b6791e2f88f07c2f51c41c3e2f85f293b4cb4496c28a0e1fc93679564e8be4a44a4b63c8fe7f9db7918c76c351247)
(k 0x202cb044c54fb659da0acc6de36d435571721aaa8961564b18cb64a45b3eccb2cca541ced19a3c47))
(b 121
(k 0x80cecfb199ba7faac1333693b0143cff559db2909daac937d93a00cd2661559b4893b602d1)
(b 111
(k 0x8baac9128ccb36447a1a6a9d2659b2ed)
(k 0x44bed1546c12980a251e4e89dc5d1f06d80ca4ff40b9c8fb6439e0236a1e769b253922528295f6879cea12649168996041e025b738749ce65404cb76a241b88e91076b9cca4899652b6546bd)))))
(b 98
(b 132
(k 0x9318a9991e6b9668da3265bc4c104b5d8bb57962648e65398218aaf49bec0f2cb578e6369220a136aacb10159bc5b49adaaf628509bc6b16d7701)
(k 0x2bced26592488fc3e4af1facc0dc3e158de2d942bb314dd10162873599822dae95d85dd54dd16d9729073aad8a0e79dc04ff16d7db75053c57635caf3fc3ed7683b75668f))
(b 66
(b 94
(b 132
(k 0x62d660e55a1687942659aef1414e93044348f5794e58bec2e51260962089205cec55586d2e4ab0db73a0ec54655f01)
(k 0xa8d647f073bed8a77c5c6f32c39daa629922e8e218a33455567694e42ca4564cb6293a5e9925aa3c10162d646d3fc5f36410144994512bc71ac956bd35dcea3))
(b 102
(b 226
(k 0x2528a9aeb33c5013fc5d9ba7898a17c244e6651c48f5e95e253173c4dd2f55606edd40406f1762ca50d0bd809f69498a86a2a6bd6512e71e2768628bd5e82922599aed1)
(k 0x2527fd152117ad139c5e96a455015d95f590366e95e4096a3082fb36e74492c11580aecb544823e2e48d65215e95e3c4752bd6663))
(b 126
(k 0x12912980967170c5aca527fa3d0512b7d9e282b4435d1eb297680a0a6320297aa2599ae1570121cef374ff8b853c05152cd0737652202bb3b4d7478ab3c4fb23ced415a36d)
(k 0x5705d8ceb23f94e6b8fccb12c5e6b22ccfe3edba7f9df17101408fe25a1a0dd9da04e94150d226dad1))))
(b 126
k0
(b 74
(b 102
(k 0xbd5e44b24c768ed5d9ae59c941124b24caf11c85a027b9ae8a9661fac822496bd68cc42f6425895e4cd8a5d5ba498264b5769ae59c143b4cafbac824526bd2cda30d)
(k 0x8f49d64808fa65b2a828e641501869da1e49129c314f28693aaf2c526d1))
(b 102
(k 0x3291e86927590fe6e88d135765896639c7f579a249873344991f42317c472ccf15edec2f5766b9b21fc7d2cc8f579274f055af5ce3f9a217715080cc6b286b9d1259932c5)
(k 0x8f21527590f27d90a3981b5e2c549b44bd375291fcb3))))))))⟩,
⟨(b 82
(b 147
(b 165
(k 0xa72d4abced1f59c4be5a4fa3eb3a76a50b5448ca2b4a75ea663aa5f2b145acbfd1503b8c32f558bf38d5746d035285665a615395a51cbd59ca508996b456b49)
(b 155
(b 193
(k 0x12d99a9cdb14571ab4b524447491ab93b37d1d719b6a5)
(b 208
(k 0x435334b486a0a9da2739514ad10585a8ed713b5167a4da5ac50bb4d956a396a619474f9165e82fe72a536cbd51d4f1d)
(k 0x4ee2aab294ad28a4b56d2ed8a6fbfd570a3a74ca1b6896296a6b83c98ae350cd7244bb5297b3f)))
(b 207
k0
(b 161
(k 0x27e53c4cff62a3adb0a79c9ae56a2a2933d6295747e3b192ec27ec55395a18abf244ad448bb35c9d4f9862e52f30d2947e3aa5)
(k 0x68df499aae439b6a2a976d20a689fe8796a8ccb4568ad44d2f528ea68a32d71b62ea1e6197a4f8abdfe331d)))))
(b 155
(b 117
(b 103
(k 0xbf9ec747d5951f44c54525516bf293fce30ab1954e6ecec7fbed05)
(b 95
(b 207
(k 0x1129922c9d8b6a715e9995653936e714b53a7e838be4593edf)
(k 0x9dd157b1ce53ccc3166299cfd0722c41d329fa670b07daf9ce7da0a97a7e7f8a2d46529d8b6b9d2f4ed1d99c9c4f95627c824da0a3e89f29c6d4c90767))
(b 175
(k 0x1ba9939d1d0b12bd1b4f29c55a2c27e7a5393655a66c5)
(k 0x2cf33524ff4fd0704d8dc9f5c95628cecfb0411f53a469227d87d264ab23491062aac774f862ca54e23aa75fa74aa116ab26c98a3aa39f67fa7499234cb27))))
(b 132
(k 0x2669d194bd2d48926c51d8a82a0e738e72752b6f9f651d273352b2f53328ee73ec51d3a73c1e3aa70bd9d9f6199064ed0f51d5f41cc50eafb8eab413289629ae828226a31d26df6a5)
(b 122
(k 0x474fe8aab445a5e6fb34fb2942455a3e9169499a6f95e839f69d)
(b 137
(k 0x97bed0f24449ca5978a4cb5f63aa75150c253abe7d94a48a2ac5)
(k 0x66a549d2b52b122bd08ece55adb036c74fb87896becaf1850f1b57e2bd2f51c47e5efb4ea0a292fb59d3d2bcdf12d7da869d8939c666e766885abd3b1ce8ecccfb08b3e9ce49a8f2d4558aab)))))
(b 143
(k 0x9dcf5ba3fb9c56c3c914a443e3a6289dab47f22e4995a8ca043762eafa1e8ca52d9334565474e62e588dd4763e899634e51d21e5a73057cb51a43936bf73aac3362ac3)
(b 123
(b 137
(k 0x2549797e488c2829de7f8b3c7d51594ff7dc9d4727a25efb244dd4f4d11fe9289a7e839ff0b09f9e9f6778d196a0e81a2b19)
(b 153
(k 0x2d60eb78fa99c0d172551f1dc9b38c13e4da55078fa0617b4aa7ce3234751f64ebb23e4ed292ee1697a66126551750b504566062e96296c5c750ea4eaec5edf699c7e4eab)
(k 0x1193452704f62e7da3f2755a0ed94cc1e71926da2e3)))
(b 119
(k 0x11908ec7da24ebec09f77c649349d052747f5595ed90af40c9f6890f4a4ad55a66e7)
(b 115
(k 0xbb092a9d768293a1e45f58e8ea7632d7244cd0bb285072d616474ab43e3271a66e7)
(k 0x56bec5b1fcc912f9fb349d54d1921e5d9ba9d88128450a8eaf2b67e8e9f6252fb284ad18563274bb93b9c292d17d9b247c292fb93a7e5da16e74650f3cd1d1f64da3a8ca2ad730d5705)))))))
(b 100
(b 122
(k 0x7d9c64e99abd3ccd715a1e7192f5125d88ea2cd711b5e9ae71bec8752b84db1475484aac59a878c25792222d074ea0a7d8a0a5441d3a4ac74d73fcfb5d8fee9)
(b 132
(b 155
(k 0x315773d4b4bd176df2948905da252762892858499e4bb52a6c7d97644a0e292bb2f48910e3a2930b3ed3f4ad072f4899691d2b49315c634f54a8b)
(k 0x14ae3414bd08da95164db84ab21623f1942d8a82871c7dc2f30a108d5d9946b47c7d2d64e5ca3224e8b2ec9b37d054655622c6b41d7ae7))
(b 117
(b 175
(k 0x1f66b98a8ea6d2d40c5b6061bc7316d3641ca5170b6ca58aaa9de7da2c358e32acd7274e12da8ba82c52d8be3a4ab3bd173d)
(b 155
(k 0x1ce5398c534dd94df0950d8c62da5a2951692d448e8d60831ce8f6d10c5b4d94a274a545ca411b2739cc50c593a0cb6195166f94b3d)
(k 0x27a8ea54b6e7364d740ca522c11a5b739364588eccc8b45d3d71c9cf3071a6d2a52c14136654746b4f50352b84df)))
(b 147
(k 0x9da6cd751d2b3ed1d0a9c2d8a958859322eb14fb51cbda4a2c2998a4d93b59e064663a2f8d73167b1f37c3ca0694a2e418d68ea7a569be22ec51037d9e68eaaa5d0317d8d64990e9e94d16a5)
(b 137
(k 0x8c94a6b26c9114e35a3a8194a132892953615a6b08c9154e5b2967ac5)
(b 107
(b 90
(k 0xc53a65244cb474a94d907dc9dce668a24486a8c97a5288eaf5b2374c5365b71f)
(k 0xdb0e7499128f9b652ca51723e04ec669336b9e5a8aa1209336a16e73a4899ea3a5b039b9cd98fb7c18ae73f8f25694a9b))
(k 0xdb43cdf1ac8926cb1)))))))
(b 94
(b 132
(b 146
(k 0x8c9e6b911a5c93a529ba55ba4af)
(k 0x5744b84e918a46874c554a439569b2bc6b043d2506579168b8a9454b9234892bcd652cf4225ae5e94a929568a95e17a55d248d2bdce10d97a53494553b495d32d))
(b 147
(k 0x45cac3ee2e4d8a62d8d62b2fb819d23a67b4909b29a5b2522e9ec54df)
(b 137
(k 0x2c4e92949d11562a32489567493a529933d4142257e8c9369498e55cb423294d258b03)
(k 0x45b6d0f26ce9494df129739de7da4a749173a527464db8aa3e1bad91baa9334733251a3349d324d936d5eab))))
(b 122
(k 0x424bb464f9414275725594ae13ec235225595e6d88b52a0e0b6af2943e9326894a45d2576e9)
(b 132
(k 0x1424ec74df1ccab29408974a0e7a2365a52a4a5248b0cc6b234e13263a0ca44ba4e1295be81a9caf1d28a956528a54695e9b)
(k 0x10b5d95652a6cdb0bbb69ae24af30fdc36506edb51717474df0c52fcb6649164c88aba4bf709561bb170ac3b35cc52ad633d)))))),
⟨(b 122
(b 84
(b 110
(k 0x8ac04369e8a7451e6b31e4c141422c8e849671d055b651690a1259c343652a46880aaa458242306c40516248623c8ed426f)
(b 159
(k 0x79aacaf0458a915869da8e823994ab45a42156c5224d5144dea10f32d50d35e161170d1e50576acc2adda135c0a273d5789607980a8c8b12d6adf)
(b 89
(k 0x10d3651547459a026293a868deb2bcce10a36fa0a59bb44554220abf378a3455be89982f7)
(k 0x71acc5b2bd1d3ccdf3b445946025661da60aacb92d4b62cdbe5f4346f0af899f62ccc13cdee829f286882a8dda6d))))
(b 120
(b 159
(k 0x2240b34eb8d122250f09174c055edf3ccd74142d8ea378ae578571bd1d6e86f96d3a2af014fd0f38cd73ccc2a1)
(b 89
(k 0x4544ecc571855c04b128db2419c24ebdcd708f2761652a02708f28abcc6e8f2529c230a0a3dd0559962ed)
(k 0x799c680c7c2bdb279857b64f24696682ac4ed1016f95e59a0a4e9f62cce31e461275e6a5)))
(b 144
(b 159
(k 0x8e8b234ab2bd1d20c21e80a8c851e46d57845c04f743d6adf0498591146cb5415da435ae3c9f6b3)
(k 0x2d4fb2cce31b4c1364892264894a1316ba4f05445665c95eed40c10989b65564296a528829b4d95191f1c62dc4c8f092b04565aa9438e768a94a89a2566f7))
(b 180
(b 99
(k 0x116f33e4a32bca535cc10f32651b43cc15995ef7)
(k 0x146f32cc1e6a3509da459be6b922609d4d905b3cd66809aa768f248837e02f13dcb58c22da3a6fbcd468903cc76df465033e4e93dd461e6f735cf93c47b9e65b59982489b2af))
(b 204
(k 0x16652bcd3b40c599c6ed3a4b141406179ac5492754645c043093a163014f5211f5462851627a4596b0b41566f1)
(b 24
(k 0x8e8eab316c613e4a30f7719e68a9b2769e2488f2890a576abc1e6b38fa5a789f65794a9d)
(k 0xf351c25ee8922cb11d41cd4245bc41e6a543d23364fb519e242922af08b7991252878accfb2bcd9305ee9d)))))))
(b 102
(b 146
(b 109
(b 163
(k 0x25b5904e11c33788f2368c296db4cf1dab588e308a75529409e766790f0a6238b7951e50167d23535e23694b3d)
(k 0x276c53a4ef354d938c8796a899de79a9211c3316a9f942a9cf55580bc4cf29252836b75e29699e40626ed))
(b 113
(k 0x185ee751b4cf06d5908ccf59e28f491b48505b169d44ce02aa984cf78b74a50333c88e278e609f05404310d81993c2706cb6890897b89ecb6026783543645de53d4045f0dd9eaaa8ea12898ede27f)
(b 120
(k 0x142dd3a4cf31d52f1294e32029d3cc0f73caa4a62d82f8b73d364f32750520c65158828ca2f14c5b274362b2d93a4ed3cc54a12f14746689)
(k 0xf1155449b2294f1225e67481fde2c74ac992a4a13cc78a12e343dee42c376163ca0a89bc50376acd01))))
(b 186
(b 169
(k 0xe903ca2d092646520d626897e112994553d5d98ef313d7984e2acf32256263b6427abba489ebcd627da5a4f48b51de2a1)
(k 0x10f3ecb50b378b8cd90508fe44ace3e8a8c5284b52ec8903b4ed4d199e9a2f3))
(b 66
(b 202
(b 111
(k 0x2ede69d35c2ede236abcd92d42ee2a6b9c6749b2891de81bb43a95e6c93a7988aad4ed374d9449c6f7)
(k 0x45e826ebc4ed40cef0445de9faecab809eed91ba5d95e7697e7c93acf0449f2795a9564e93b22d034550f424a9c4d76f3))
(b 226
(k 0x3c4fb364f338c3be5a79abcb50cf6e98a16add38c1bad981a25665f881accd11855ef71129696a4584fe130322c1b3757701)
(k 0x282af4255944cbb274dd22a112f7414f13e5665a99f2d2b202cdd22cd19692d85)))
(b 90
(b 56
(k 0xfb67ad4b6962869843b8508557663a74285664b4a117c8a9bacf5a819542f138ced365627f)
(k 0x589ba6116a599767540c2ec9e679569d05ac2eda10129db562969fc13cb1808be6e92d1e36d3ccff0d))
(b 98
(k 0xa6ed0bc790ac27494599425793c3f03c4eaed599624b0895989d2ec4f1e6af3e64a07eb32fcbb13c9683)
(b 86
k0
(b 170
(b 58
(k 0x112898bcdd0f3179662f9ba90d64526030d0b3284613c45e7c9ba559a247)
(k 0x4f089799e2678798f73cd127699f59345133767a44c9d31cab37476471ee3a85dc2c9935cc733d3a166f72ecf931ced44859bdcfb23e5dbccf144ca0b3d5e1f23aaccdd0b3988f26cabccf2d47633))
(k 0xcf7b9fd133e501057bdd667cd646787f17c89599a26285662715414d15091c7da0a789056e97f0d))))))))
(b 110
(b 202
(k 0x38c3c89635a1678976768debf0d96a9e63cc6b8eadaa28567f027acced3c5017184556af13cc11d3caad11254656c96a4698274c04fe8b)
(k 0x166359fc166b29fcbf4d81fd79809676d4594c1157d9c63aab36d45c5d1d))
(b 98
(b 132
(b 109
(k 0x818cf7b9f280a3a12de66f0a1259ee769825b4c43b606859e636a12808fedf)
(k 0x37c3ccc1809daa938cf133ca10f180982ab16c16d1d808d6bb0a1799f66092b3050f3ccfb09dc251289b8dee2aa37bc4834945b4c5dab3))
(b 92
(k 0x2bc792a4ab294cf2141f4b637aec6d0f28e85310cf112c796f8b6bf021bb5ba2d844b7c752745b5f87b8864b27a26b3)
(k 0x549fc9d2ec8316c554fe27accbf0864e9720f24ea94f120d7e6a8b645852bdcd731ce31da63bc5661664f10c5b5d82dacc434fe679825da63552fc829666797686c96ca53)))
(b 103
k0
(b 86
(k 0x2a50b534af15e0d15c86c530cd126791e404b92cc8f2bd1d534d178b7c0eb01548f26795e404af264a93b57620259bc51d304d733d3b3d)
(k 0x2ac8597211ed93b55608f9dc055289079ae48f508286da76c5c8f54966f1))))))),
(b 210
(b 82
(b 176
(b 132
(k 0x2f443cc1679c25dbecb92742be1e5da3ef33145e824b9d724e902528a9c3cbd294c5579ae1ae5b2250f3cd76f1)
(b 153
(k 0x5696ad72ed5349d1f0a3788bfd06ca91bb483af614993bc4fb559b717)
(k 0x1f3493b54b504dd149879f26ba0a799e28fa2f2f1767d85dc5df262a0e6e8b52ecdd78c54788a33c4d73cd1fa08a33cced3f83b4c38d20d650bd5b21)))
(b 126
(k 0xaf49c1cbd2ed173c5051ccf906eaecb1294c12f4c583a1e7ca04fb1ae7b8d14450f2c5e68ba0a7c9f69d0fb559f25d9dad9)
(b 86
(b 99
(k 0x73c15073443457662bcc505765195afb3e4494dd17d76568b62422faed46ff)
(k 0x3b420ec1569461b6ff3b4d14457662a0a7cc943ed8a1e6dd1e65794e8897b413e4ad28d768ca0439d46628519ba57a3eff5db6415f0f3e55a828f2121a0becf95d98acb))
(b 76
(k 0xd1314c13746898a838a28dc735dc943555e3c98a6097a6e9221febd3cc6b37576cb053c6962538d66e8fed921e838863fa0a0bc2b10c5d9cd0716dfe9d)
(b 66
(k 0x4143156a298f914cd95d963152743fca3ba9baa0b1a375622f3598bb9c439769486e3f9aa7fa9c3cd9688a0ed1)
(b 56
(k 0xb105dca4c553a627384ead4d9496b243068d16825e9b2928214d9a0d154e7c8dca2a82515fe5146e908b5274b12bcc52f6b232da2a316229873c962e688d1274d92d4b128e8a7f)
(k 0x3cd5a6b375454552706e68c841b95af9)))))))
(b 182
k0
(b 98
(b 176
(k 0x76d951f0dd5937432df63ed76529ce5998a2ecf339c9378b44e1)
(k 0x6292cd741d0520e879da709ae9315e6498a5988abe4ed43d114157641da32515a97a2a4c92215e6f375761e63cbc4bb59878a1efb445a2cb))
(b 176
(k 0x2b526599c25d94c3c56a8788ab85126b9ce115a0bc62230af15556549493908b52ed7935ced47c9379a8c2be0e5885ca4cb17998a2ecb1314cf32cb92bcbd2247395e58a4de2d1)
(k 0xd12c407d7916d463980a6b52bc1e2f96cb1365275912621ed1596426ea8294aea93894a4df3314948792694883d941b4a4a724c7e2ccbb264f939caf1217fa22839f32551870d050f3eccb445a283)))))
(b 98
(b 226
(b 132
(k 0xbb6e95ef399c2d0541c14999a62fbaaa6a70aca76c35250fb629926aa5e60a7692a0e3cd25434fb5d9c2948b701)
(b 192
(k 0x2bd93550ab266027f9f673a0ec51e283acc4487b29c736490642d016e8b6bb)
(b 117
(k 0x10db28dc14e1a41ab4ff15a8aab220f65599ceaf03ea716c869ce7d9662daa2dd)
(k 0x434c9305013ecc523c202af648b6d70579b532489e27d9ba45b2c20e995c9fe45ab21ec535691ee10e135ca615ef1659ba2bd1eb3))))
(b 132
(k 0x2775599bcc99a8afb3b4f74447db2d050bba2ba4988a8bce763fa8e709f70141c57a027696637a0aa2c9448de687a0a31433d012ee6755375f6709668383ceaac52ecb343ce73b5e30d)
(b 82
(k 0x15f2faa8dce729c7316262a1a649cea29fcdd09991e3710c73436aa9294ebb0bbc6aaaaca62869c265a8aad)
(b 92
(k 0x4bdbabb3fc7d39c9322cab1baaa9ae83a4ab3)
(k 0x789fe7097698996a2849c34cb1fd250fec9b29063f036c8cd5124e15c9226e962595920c7651d4cb599161bb0d06e809ae7099637d544b10d56c957653)))))
(b 182
(b 169
(b 117
(k 0x276e73fd65111958be838f917e7e3ee6685acb59107a38a79f97aa2ca499acacf899af5074fca14ecb7a96aba7e8929eb20a119cce5349)
(k 0x14244a767daaca52650714a449324880b74951a253b52dcebd03eeb34944a520a4b9cf6ab55cdb9da0ec112999a0e253494fce77894a13f5250283dfd5711255bee76b5))
(b 165
(b 113
(k 0x2ec2eccf5e93a3d94ca5095af49952567456ae999ce650475d9ba4e9e2ab1475e65ea4a8ac3ac683af67392b4569628cab3866689)
(k 0x274ad2cc8f32cf10893fd4b4eaec4c8b2678a5a929ad5d4536d07869ce2cb454d4198be4c92b3dd652f19ee7132a59ce31d2666bd))
(b 157
(k 0x276bd3fc1c33383a5e7f9bab515aaca470d)
(k 0x1232f5332b28a9cebb2cc13373aae8e5da529da567084a68ebb1eca383ad4cb02931573b15565984a6924cc54e15a84a62b3343576f929e8a93265a46609ceff))))
(b 206
(b 132
(k 0x3c616bb46cc1015d9ea4c357afb)
(b 192
(k 0x5dbe5113fcfb044b14a35a9664c9c27685abe489444993a57715)
(k 0x10d0a37994132df67cccc82c7cff07ba5a2a7987b2ccad455f60b57cd2cf3455fee10f15198213b53d057603fd767b7da0b4b5e85abc4dd3fd66ed)))
(b 86
(k 0x2520daf40ae8f5d966948ccf9)
(b 62
(b 214
(k 0x364b32ac9932c46dc299a168699e8f9fe83b04949f63ed013c47f709feb5057799d2789f699899ba52949e023c4fb5051f3fca0ca60e05f333861a20f294cd0d4d5753fdf2bb)
(k 0xed3fc340bd5d8ce0e86dd4f90bd8882f6b2bb3848f3449383838576f1869f38d))
(k 0x384f341c2385dc054647ccd0d4d4a4a0e5ea6a7f9f3293b58d)))))))⟩⟩⟩⟩,
⟨⟨⟨(b 82
(b 131
(b 79
(b 165
(k 0x2dc0f3036899256ad43262aac94ed916ee9068d4de23447d90a570d)
(k 0xff5da3c14679245e25b99228c791b52f6695ab51aae921625ea32de065399256851aecc916dfed912214d5ab44b737de26c9ab0d))
(b 97
(k 0x434da4897ac912a868a31e492a1a6d42ccabb23e859ee81a1ad5)
(b 88
(k 0x37d927f28c216d923e8227a1abb354911469291ed1)
(b 187
(k 0x3a4fa24aed33324df2770d27a9194229a42379bed9)
(b 196
(k 0x129654b715c8f3a4a31157dd050d0fa90aca8ba069eab415b035aa1651a1e4ad6d505655361ad1)
(k 0x2dcad3253d4bc3c61a7d1f6a7146a0b7c3c5464d91ed11472456a6ca767f881b7c5b94e5b0a35ab4682748a0c0d21565173a5f656541176df45d6516581b461b67))))))
(b 141
(b 155
(k 0xfb1f7fa14d53eca54343294a5d82b54a7d29c95266ca5e9aa3314e7d8c67b90e858855ed2b4c9be4912144d4b21dee7f879bfd0b8fa1b2310b3ee2a16f1f3ed0d4c94e3ddbe11a2dadcfa75)
(b 135
(k 0x77c7c80c6ca14cd3f3dd0d0a173a2a4c94e2663e2e9ef03)
(b 163
(k 0xf357284a5942918ea43a3ef30aa8c84c9b4bf21c5bb29463c942428b3a152f466462973702ad2d325ad5d19334e73cceaab0fb16d6e4390a95)
(k 0x10d40e7e8c83aca50b12d7394b89aae8cc06227f9f620680a168dcf43f946df484fb2863ebd))))
(b 146
(b 119
(k 0x202c744d034450b3dc9148c216a386a4a8888dbc57e04951cfd112ec9180b9ce9)
(k 0x39c1b5262022a995464788fa0e879957e3c97646bc50b3a45f9074cd1f2ad390b5469569d89283c05e291883aed0b1d5231e5d2cd))
(b 126
(b 135
(k 0x1030b41d25031e3ef14d93e43a2a5bc349928a3ca5e9d86555896b44c74bd1b01)
(k 0xbf39cb50464fa5aa94c72659a5091a73bdc5aa0e16f0d3447d465114bd07405ae1014da326d2fcab2dc871f48563bc4bb38c2b5a247ca506d78a4cbf2358e4c92d4648d514f71014365b1173986bd))
(b 161
(k 0x6f2ad393a47d7b90a3aa16cd35cbb)
(k 0x47a32d52150b35cb5044606e747d7a35ce70859fa3e5bb1cd1061b45ae404d746cb52dcbb445ce8d455e23c878a1eaf956c72652b0f168a0e46cf173a35196ac34e9))))))
(b 88
(b 131
(b 126
(k 0x24c5312c5b0acdf2066fc5c2762b4c8b62d4d9494fe5d96610315a9d17a0cf41273326d025a9f6d1)
(k 0x282835352d0ac4b40c6b1595da9a6f886a3cd15053681accb524c912c40bba0a273d2d493534b6869412ec5b4d8acb644f434b51fcd144e061fc5544dbea3))
(b 146
(k 0x20e6d2ad3b48d2f2245998e8394af70cd9aa4689ba44362299956234ab5a83f8da932ccbf0dd52a8d8ef1)
(b 111
(b 122
(k 0x1e6a51b507254e938c1b67678a323ea5e74b5c0aa6ea270b44976d9)
(k 0xdad7859d26c9ee2fd9241cf73ccd73d07f869ee929d2478d72d0f131d7e25ed94ccc711d0d518d7031929285b47a06799d23551947cf14447f0fe1a9b))
(k 0x6a8559aec326ce731d1a41c34f73a414ac366bcc5f8d524e0641836bdd86d9119404b52fc2d93661a350d789b229a5340c0db018fa7e469ee83cf496a0e81b45aac9))))
(b 94
(b 131
(b 97
(k 0x2068799a3c9aac9)
(k 0x37c5723c613241f6b73eab447b441b56eb2885cf4df40d0d346469c8fc364fe5195a7d8f31f1f697855c8e7a8a82447f91adca6539be9c91e2467d16c3fadc2f45544e463cb7d4637da263))
(b 146
(k 0x953a50b4042d501bd81fe3f0d28ca114a50c0479639c6f10404fef1365296483fa1680bc4f76883c602e736546bd)
(b 141
(k 0x1015ecb4b73a440daa358a6739d25b8fb1f202749566a9ee8f9322223eaf4ab3de060ee37b54955ba2416e99749aab10e97d9fe79a1a8094e0c6f735606a5)
(k 0x20666b9ca535d1931d1f4695674c3410ab774bccd52645283f294ab434d140440536328d60ca6d21556c778868a7a6b0fb9898f2d13b63a03035e93211f81a2f013452d5052541d19455aac9))))
(b 79
(b 146
(k 0x23e52b64bb3c5073a451d469aa4677a5ecf)
(k 0xbd3241563333d925b4c9819e659906a683459e59906a32c46aa026c99ec99e96c21a3d16c83518222839ea8cf340d0d599ac3448f31a4a6b90664a6c2f5b2c3))
(b 70
(b 101
(k 0x52986c933cd5)
(b 189
(k 0x36606bd3dcf1354f32166fa1a28d0d0f7c0ad52b81a2ecf)
(k 0x80af50d3a5150bb1257a52b64f3111528da2edd23eacc0fec96f90b4c4a31be86c7c92cf0d52ccb66187d30cf7354b3295b24d868c34a33645b2d4833259f65)))
(b 97
(k 0x4d8dab3176bd2c4ab136d5206418f24958d4d9620b59ea8cd6cf)
(b 169
(k 0x4b4224b6559b252b246b20c9b30ca11233c57adf3a4f3)
(k 0xb66fcf4207659eb64f343416db2599067991e6fa1b6d12d2da06618e9365be33096acccf0cc92619be91aca2063b8d647a8cc9594b120cacb0258a470b9ecc525)))))))),
(b 104
(b 99
(b 146
(k 0x1cc6d2fc2471f7f9ee81a02ab1338388cc4d072647f2fde6d11e62da1e1df07083904a536bcce994810466f33fd7ebb21e7f91f44d0f3fd532ede6e1)
(b 168
(k 0x1f4330142b1cf2a5f9bc3169a5fa0c29b1f559ae5d9274b46f4cdc35925a55a1e4dd3370929384bf415768bd142d9564ca9a5f8bf5d82ee96f3365c36d)
(b 113
(k 0x14143c0e72d22d5729156bf2b5131fcd72843e63687a1682a027b80b72d1988f59474bf7db8507)
(b 69
(k 0xf389a528cc7433156fb1bc1f62f459a28ca82267131ce3a10d0637b84414fb5054d009035b4511f4f7948e11f4d78996c749f679a1e3ea06bf)
(k 0x2a6f33e54d414f722687a0a3cd018e8b67f079aee0282afc8fa1e4da9a8bbec34507129053e5333dd0748cf32b4da176f93cd7e20ad143c6f3cd073fc94e1)))))
(b 117
(b 120
(k 0x2943a4665c8ea1d46d67a650536cab0de3986e1d4da414ed37cb695)
(b 78
(k 0x1410ccfb3b4ff414e127618b3b3feb2c0afa70a9a9288b57d0528523314e1b691c369bc3b5123b52aa696c6292a2d8ab25507369c2df)
(b 141
(k 0x106371b4950ff1b88e8b1414a8c243a526296cad)
(k 0x5b22c22682529a2629fe225c301534ad3ec112c583a16878418da6f8dcad929c231529264e12b4315d250af26d809f6650833c8662195a458da81))))
(b 120
(b 97
(k 0x318cc6f3143163a379cc371be918de6d0ab739847d9c23a8fa3cd076294741d1f3b60a5520287a3a7da0a4198a6f87dc74ea83841d9e83476463a50f414fb3fd034846679)
(k 0x529e51d1fcad1541fdb2105559da6f87475368879b50506d28a0aed35cd93ca5483))
(b 123
(b 147
(k 0xc31979a76a9c0cff50d0b1337b9fe85b652301132d5ad651d4595afb0b544a2e7fa7701)
(k 0xfeb53ecd90dc791b4ad13b94a16898ca8ca46829fe0e6611b6027487fa530147d1944d056c873c5c5662e96a2cad475f6ab1337b9f68283ed123cc1d057484b5d28926ca13ce02d1))
(b 108
(k 0x10f0f95167ae13fd0539c61464fb0ab8c9f6266fb1b5a20daf33bcfb87c743654a13862218c23683c902d11b4e13646e83)
(b 132
(k 0x10743cfb1cc39c14e937c0fb199c35996840cce8a0770115ce98e9013cdbe8b0df999ce829f2a683a63b077d9c20e932c752d26c8937e0279)
(k 0x1594b53d5b44147d2d9f6ac88e36bb51d0551986e0ec470deb22d8239f489898b68cdfee1)))))))
(b 99
(b 108
(b 132
(k 0x2bc654d24420d454cdf27b9372508ebcd22a6a1a7ba0a61)
(b 97
(k 0x47c799868fa1e779f630d2583c7461a1e7da3f0d45ce103283c6b0696a838c2299fe092131863b09d170aceec91c2879fe5f9867da0e0ee6d43c8fbee3a33)
(k 0x35c14d509232f485ae7d9563cd2350d4b3651b3ecb5709f43fe3ee7)))
(b 98
(k 0xd7384a50e73ec9e245a27097e2035741dbebb1f47f8ee2888a298fa3087b93ce11fdbeab)
(k 0x1845b37ce13ec7f0df948ae7d8333ba0e8c88e438fe16c565fe52a8283bed0f46549039894f92f88f2908e2ba921d469839fd6a8b14a27a992acd75a90f6f9a237c799fe74aece135d06bf)))
(b 119
(k 0x2b992a50db1f5b2829f6ab284249b2708832acc338542414d947414cda52cec819a261a3a435563cbec7da667fa7667b84b5459013a50f0b5678fa829d2ed0fa4598ee148ab495)
(b 144
(b 108
(k 0xab1179ececa13ec3ee2f311fd192fc9153482a1e7385fc3d0b4f51934491405e71d40c8ba6e30a0a92a022e56d2ad174147d4dd2576a070d0d1a69125298683)
(b 132
k0
(b 110
(k 0x8b9868b544879f648a64f31161b4bf245052148b4c8d414f96b253255a9a3fbfc2657e5d90a1f4f3488fe509120ca7f434891123e95d16ed)
(k 0x37c4c8afb65191b5053ec73459ceab20cc5244b92eca1))))
(b 164
(b 108
(k 0x82a5ed730ce10e1a69a28fa668ca6e049861c2a5264bb3ecca21abb344c930cae3857e7496a7502d51633709f6a6a320fe99384833464a4bcd14cd1d47d178695130cbb4cc5361a3eb85174f4ae89)
(k 0x1fc4c852956c34598e73b24a11163aaec913442ac754d9623e9223596abf))
(b 84
(k 0xa526cc522c709f6369ce829b28b98aab244156ed30d16b12843262e8693670a06618c38eab4d1)
(k 0x6eab3ece12444594248956bb2d4c53448ea32828f23b4c52adf65d87d488a2a2cd12673d40dc2ad)))))))⟩,
⟨(b 157
(b 109
(b 122
(b 111
(k 0x1facd3752d22a20ee3295926f9b2f506d7ea230d027d04c91ad2d6b9761810dd04dd3dd333446b1fd9a172f3454df4c5c713)
(k 0xfd48ae4d739cdf4341b5be7e88b8fac9529eecd1413a5fa859125d9eed9))
(b 98
(b 156
(k 0x19a59bdd1942cd93548d98e5cc04bb4345351166a0291a262ec6b4ed354655b325234cd4d34513be852c451953682fd)
(b 176
(k 0x19e97067649b40d6973388696b34a309729946b30678fd9a3d8a6b25aa6c9467f)
(k 0x67d04b3071c5566971a2df0d5839d29c99e85a22338b4acd0b0d159c4501a0b247a9723d52e7e98e5d9b2989a21fa88acdbe2cb2d036cccb3539696fbd48399ed13f59313)))
(b 82
(b 162
(k 0x12ed92e4d520ca72fc5fb7c9685e3597ec9)
(b 146
(k 0xfd33c16a32a5d075ca1e6797ecd38cc7)
(k 0x91bbd414c4c908bafdee90a1eeb3744fe470d0a741a8a5f99e1b3135a4dd4b94144d920bf7eb34cf464d543cc6a8b0175cf40d5839ee978a8b528d01355d686901435932d)))
(b 102
(k 0x13185acc59b3cbb0b3a4845682b30a653b3cd541a5a19eb50538a8cab34bbd4eb)
(b 126
(k 0x2cca533c7f2fc979e8cea6a1a6b0e99e99e68b7d1725a4180ae272d0b30adae5da0d4e5f9be222b3194bb25cd538ccf2fcd6f5)
(k 0x9ea714d338561f9acdd5046780db1105d64dd5986b4b8b35f8cef5))))))
(b 144
(b 122
(k 0x50c644345f1b60a21a6b4b94ab312e5082262e4bc15273dd0b0449326582c4d66e32ec52a42898a149d2e55a6212199c161ad5)
(k 0x38c434bf648339a2731ad2edf3dca73d437dea8988e8291a98a1a508cd124651ac9909232a321da852e7b))
(b 129
(b 98
(k 0xc95948d20cb333c8f3cc4baaa3f8ae47a5a0976fa9a469ac7f4b4cf0d5040ca5290a59c45ee85a02177653246f10cb333c8f25d137ebac32682379e689841e92bf2d26710cb4c4cb329dbef5)
(b 82
(k 0x3f69a7a866a526437d1e4cb24472548d20c16aeb485133fad2358899adbe4451343d0b255071ae5a97093c4cf267a82798fe10c7f1cdd6a7)
(k 0x2830744e9e166439ca46f52fc96889ab29cacc6f35a2e5fb250d3ac4b25c04359c4626aaa6275889324571cccf5a57e222cf2246d20e759cd4e28e731ac9920d2edf)))
(b 149
(b 98
(k 0x4bd0143d05504598249ac7f4b9e66fc844552ea29763fa7650863a2a7e96791649e6988f52a4e16fc4c17697324b33589da5cbf48d13aa897968a12ccff0d0a3df5fa88a5a44521574df29e0aeb)
(b 122
(k 0xa517e488fea13cc829c28a8fe20b4789a167ea2e970d7829592847f12787a0e44a5ca5505ea799fa85899224c91ac859cd331fc1ae169724626b3)
(k 0xc94b421a922cc434ba8289835a5ca120e5facd92f5434eb0a94497e709222d2e120d2e42836a3ca913933a2e9764b7c4c844dbe3fad4a12ed2e6a91e9e94e7b)))
(k 0x833ac0df75b3da215935d137a9be83598ff1104bb8532638a5464d5649ce2af3951ceb31dbe1924ba64d12fcc339cfe106d53ad4f01)))))
(b 122
(b 149
(b 111
(k 0x491b4611c4a513d89a5e7aa5699a0e82a64af032a5c96398df4171e384a525d134f4d689)
(k 0x7099c37d4a82a747311241890a849d06582a76a56f9f279afc7f04cc4d05368bec91095090a4e94a212a582884ad4a12253b3cdc297))
(k 0x1428494a40bcc374f948d2e50ad4285053260279b84e936c8a966224d550992e7059a25ceaf))
(b 98
(b 162
(k 0xb313c525453f9bc672fd130e38aa5c9682194a85cb6b2b48de38d2b41ce75a4af90b242d2e383a72aca42df)
(k 0x67bac7b2ac9729533019d32eb5285e4cecd4b9be67821bad1e2bc246a575992cd38ce7274df3dbf4848de599428a895c252e25dbe66992044a854b012044ed157ea4e79b35d6e1))
(b 82
(b 103
(k 0x798a94e19b34e341d013cc6691ec920cc7284709c663832aac6b2d4d1669ba97)
(k 0xaf0533f99a359f215e7f1ad690fd669c273a26f99ea5cdd23c1ea7f8a97e75a1e649e67186aad4f339ce138d2f0b))
(k 0x8b9ea68a240cf091adc2559a29733c2fd1e12b7097f0929dbe0d6e3444af3354128238881689125289e4ca9dea830cd35a2e152669b466a94cf2bc265c657a5dea6e9a2c9))))),
(b 99
(b 132
(k 0xa541deec121a74a0a83b5cbb1725895e8c8c12be0e7887b4a4514ad4d5d946f3)
(b 146
(k 0x41e2ef150505404ff294992bcb92027fa464660ec10a4a8e0286ab2829337fa1ebb)
(b 97
(b 165
(k 0x1765320e2f82fa2d761b2c41fc1f299475507f995764495a2f962330474595a3b8d6138be7b)
(k 0x7b066569925c956a695e6d0bb458f62f8d636ca4224a6458531c46b3d9067f2c4579624497a106f310b79994e940d76a3))
(b 90
(k 0x2ac891f655a3ec13c5073cc1f6c1448fb528be2065b4a60e6c83290c5101b10c330385e5b11cf6b5146194b57d9b260a1e206aaa8d171ee8228a7b5b483325fe4ad013cc809465aa227fd2e52bb)
(b 83
(k 0x16a58b64a508dc7df66cb046b94a78992419620a56090cc93d8fe6dabc5796a819ae2bde2086651ecc11fc83325f721)
(k 0x16c3e334947b0e186992829f652d04839e27d94aad03dc0d4535c6641992ff))))))
(b 109
(b 117
(b 204
(k 0x1073cc404b642831676ff3a4d718af330c54fb0329e46e36946990f32da5236862b6df6d11fe7993b28e02df)
(b 182
(k 0x21af93fcfb1077d9fe8f0df7fa7f01)
(k 0x17315405333a47fb7cfb1e2d11fe68a52a7a660f2a316dd286837ca45b47852c348f36cd74043c9bee912d5c18b156c9e6879157491e6f9a2869e2314a33a53f8090d3a5f651)))
(b 123
(b 132
(k 0x10d08d9ed02fb194f746451e1a8ea5a3cc0525)
(k 0x8dbecb53cc788f23c51b2d4f33d9563cd4b1507907eb21970194894c052f484fb41d173f9bc079a3ad62a4a5f61fd2928cad80a3e7d044954fe3c8791acf632d073694699))
(b 108
(k 0x12432de252a2a611e4d90f67d8da991e67d9ee8ca02d12324487b364631e5019d94a0892d6ae3336ca17d8a9ad46329479405e27d)
(k 0x32bc451e1a79a1501202609e4f705ebc4ca1f20fb64550faf141ca537e46066259f42acda58912cb3cd07294f2a3172428f2369f68c87b9fcff404794bd4147c4a4ff368fe769ee7d9f5b2c9))))
(b 119
(b 117
(b 90
(k 0x21651bfcf138424a8251ad6409b25a9d22946523cd99d882c35c2ed4a4f90449761a748b2388da55893d04e93850252899204891c56afb266a58a0d2e768b9a24bdf63fdc24754b45e5301)
(k 0x4ac435db2143cff2d501051c35da74a1e7fb7c0cb0118ce91dcb551992478f6992b441dda95a9a94844c3465264e97d91d3ee02d1))
(b 90
(k 0xe151a02649f64ca24294817d87db460247996a107da953b5690280852c348132dc283992c120e05b409ed8a8794676850855e252ad43b45f5587dc0cf93fd01448b54ed2f1b456b84559fcf6d9)
(k 0x60bb5a24c9426296a7f364788aa30a7e819321da7d9945b5a8894bdb283a8c449b2225212946d43d1f3b4f13e942112551b4ed285a2ad)))
(b 159
(b 113
(k 0x56b843fab25690f46cad1f4fb3b61b210a3b14f229ab216d765187f1855b1521e5d8c23c9c23dd46df0ca468ea1d4f318afb2ec628ea388fa55977150a8d5528ad1ac751fdda8b)
(k 0x2e4405725687f194493cd8a0f26f1852f37d9647a84689423fa4251996d708983851ccdbe689f625ed711570bccfb43e1a1c294aa7151bc0eae120ca3a0b7c94b4602bb))
(b 164
(b 84
(k 0x1730d2acb515a7b08ea25568fa0e8b2c46b95a5a9f6609b23147d58cbc0f2b58395622c8ba8ea4a52c535d121bd6315)
(b 89
(b 181
(k 0x1b9fe65a52d92024ed0740525a39e63fd59998b5949f6c535c16b474067ea4a0e95895da50194a1abb)
(k 0x2ae02bb434c110d55ad4a5314571167f95a869965a9464cd0d366b29918a6c9825c9fe64857494833255a0df2b2d5772f))
(k 0xc579a642528b83ad4a535c405168694670a4a253014ccb59787fde5252ae9998a79a4a55ca4574362abb)))
(b 84
(k 0xc55ac542e53252cd5325566f862a2c99414ad5a9ec1478aad50762982184c51e5073257218a6f4345b474c9345566fa246898a3e982b1)
(k 0x1a2b9314277414a556529a28b20a5896a6a9aea3068bcd2f95a0a8ba0e1173328d655b5254b52f7f9f6bb08b9da5e868b6d15696050d4c5495562a6495568a3aad)))))))⟩⟩,
⟨⟨(b 146
(b 113
(k 0x1fe87922af3748b17c8098a81c4c2670f2adaa57899a858a42bc4cf04ce5b013dcbe3ca0a4295e4790e0f722d5c591ee80ccc7bb1c813cc439422d8bf1b78886bc59ea3)
(b 109
(k 0x3dc87a75133fc8505b79b143c5a2819fe913541ee1e899226a99e3dde2429fc194531ac477887f1dcda1dcf62d99ea3)
(k 0x3c4808ee910c49d1b43f11c791fc991053c4be3cb1ccf08c8da8999ec14e94682922ab354c503d9a248a8489809326298eb9)))
(b 170
(b 108
(k 0x6d1ac1fb1a433d0653d8be89916a30fa0bf6d56521789162187db059e471217d80fe427b465e2a6a3e282f1b291f0d)
(b 102
(k 0x471ecfa368b64491e67abc8b0fb509b24c97e6391e868b6bd0459ee620ca89cc4be4790e3c61a17c4f626479127d08abdcfb2fa2cb6b5)
(b 109
(k 0x1f69d1176293a4344c277014558a4e96c3795910c9d3d9ba3ca1a2d8809f5e2bf)
(k 0x5f9e6a131c9d121608489cc6d3ec5b6298e112d93ec990c59d9f6c133c6f2f4c745aac4c9222522d97c8715d163c90a67a1ab5))))
(b 194
(b 76
(b 109
(k 0xc4b6c510f3c9b69f98a8ca6ad10629ec6287a6a7fafc809fe8ca420aa7b4041d3c61e2430f7d9a29d)
(k 0x9d345430103d9fd3a68886113012f4d106d309b27db05153b4c745aacbf13a7f98a7dab2218d90fd7e1017da85a2b1))
(b 176
(k 0xfb5197cf11054c98e4893a0fb90af4b10ca62ad4c745a6a7f2027da2a9098ebf1535e9f2828a9a8ce18098248487abcc12adf6d1)
(b 66
(k 0x44b149128d132fc7b9fe7da8ea5a621f27f8b9d1d1354e0276db50f9e85a9ff0f4548a95e5fc0451becedac9f43ed6298ab248a525e94644889a7a3d97c7f15d6a8b17a50982579f216257d4df6d1)
(b 196
(k 0x1ec7d8d65798ea32742b10c285f67698e202a35a90e609628b13d28dee7698e82c4c2bcf60fafc3ed5e5f9426090ed1)
(k 0x7f27a4ca2a7da8c9127426713809537da0a7f9da8b0a13ec996293a579a216a7b21c5e96a5f23d465884c98a5ea8c851e49d1844307b5a97a679826ca2cb123d64bf)))))
(b 202
(b 66
(b 110
(k 0x851013f97e6c8be7d315593fc88879274d57f874abc7b5f9bc282d980a1e799fe8b10179a227c9dad1)
(k 0xa145972bd274c11168f9ee306027985cc05e27c99e89aac215e27c8fe4499e146f1224ff44ccf45ad4bf0d147d1222f01595117899e1fc7d3bc6297e7f9bc83344f61f36d20e26af))
(b 90
(k 0x10106f7f87b30602ab10198ab4f344ccf03dcc6026795946d11789fe89ad488822319afcc47f1426f809feb1)
(b 82
(b 76
(k 0x4ea2280afcb1314f3214913e4ff0416055e2c5818098e7c9e67f)
(k 0x1b4a3314792748f2fc7ba02202575f9ba7c857866589db0f3c4f90272985e2b8bf0156a27311fc4e9ba296b52bd465891c43d5e15ef717cd131d213e55a83))
(k 0x13a1a912678da51abcb517c2447911c8378841c3d9ead3fc276625f8deb1))))
(b 210
(b 82
(b 125
(k 0x57bed1f444f343417f0d579725abc4f9)
(b 76
(k 0x414f93cc6b3ecff0b14e90a2bcd93b4f35f8e64d07f589f6489832706896c7f588d65e9367d9e4e1)
(k 0x10f418f33c47d86a0a7fab32116c4702db556a5895a5fa4e70c546e83cc3cfb3e55a398ee518be28c8e0ad063f91f869fe9905f9f73117e1e7c850bc42b562f33061ad1)))
(k 0x67abcb9264c72240fb3cb44de2b98a5f9324395ab107957a1a379725a8be244a31f2799f6ad2fc9d6798e06896cf2af28cb57884e94d214541bcf357b45626b))
(b 226
(b 158
k0
(b 90
(k 0x17d752bebaaac8933c14e3e3daea67ab444546ba886bc53544ce129ad42b4c13d9424499e788639f6aca02f13fd6b170fe829e67b83311cacc5c7f4d5f6b1)
(k 0xfeb92bcbf0fb678f6ad16cb121a6097e55962d1)))
(k 0xf11bcb10f186963210f39d9f6990f156b1c21aad2c6aa3f9225f906d1))))))),
(b 163
(b 146
(k 0x56a4c730dd1929c972cc2e6225e883a5a4b42d5e6082f6172d5153f46d072cd116ebd454abea696a57a765e82bcdb494b901544ab3f888b747359bbc196dda8aca2cb1f41c976884d4c58709)
(b 122
(k 0xaf3fd14830d957ab4a90ff96a0e829e6a327a8487cb652a22af91ae22212ab2f54697)
(b 162
(k 0x15951c14b51e48d2843da16d920485a0e4553d4b8814f50b41936b320ea39de4c8ab3bd45254833d936c1)
(k 0x7323c5f53d665aa8cb9047e12b3518a93ccd920c4f612b3659ac419669b304d1029a4c994b9064d8cf051c5e0a73a5c793665a6887c9e697564cf2f4d920e7a0d14ebbd172b5827b))))
(b 169
(b 146
(b 117
(k 0x52cb4106af15dea8ba3a4ace64dd050d1ea5692e6b304a70545ea7b1cc916ab74295d309)
(b 122
(k 0xa53cb444894a849d2ad33435a3a84a5c3da768fa0e4baa27f)
(b 127
(k 0x7aad4a927491424dd)
(k 0x172733045a94a608505e6a5305727b43c0feef1cd6a5695e0969722474a4cc12957209773abc9d244831cd7a4db443bd2e568fe84a224a91f25c93144bd3984b982dd2bcef1fcbd3d936ab))))
(b 121
(k 0x176e90f568976b92749512eab2f4db039e169d2eccd558f535cbb34572475293354717d6535dd26d9ec4e8d15c97a2747f2b4bb749b6c3)
(b 122
(k 0x39c275e646cf4a13442f5ce849e650cac364a173a125d9a30b08aa8cd1468275e7093450650a940eaa512c7f8a9a217a749732b0869ad7a4e8fe5cc2c8173885cc52d4361297)
(b 117
(k 0x454f50a58a9e6869ac39cd148c6b258d93cd057a94e831113cdaa749ce82a16869a20af9e8eb151055e956e74b9ec79a0a91a169b)
(k 0x115414ab51868c15153da5c8d284222a34bd1f4746b32db220b0f3d5ce50873cb4a13d5a28494ebd26c4f4f52591e529ae1af0523c6b498a14d873a84ad42c4f62a739ea529ae20aef68a5cf6b9)))))
(b 175
(b 162
(b 146
(k 0x6caf4d12cccd0569ee9259b7511)
(b 111
(k 0x41cbb2945f25c516832d2a2828beb6b7457a8a9b3e41e683c4682a4852e9282a52acbcdba2229741ccaa6a94a82b6bcd15415f283)
(k 0x2f4dd3345d93a9e83dcf57a5299a7c9bad90ef4e9863f8e68e936359bac10f95c9821a3053657a444f3454f9305055da0c4b4af74a2279915365ba3648352cf34652930df297)))
(b 158
(k 0x97475411fd3d073cf5466b0c17399e8a942274e79e9e62ed111fcbd29e3a7b09d5585e9566d3a5a23f966df)
(b 146
k0
(b 164
(k 0x49cf5291764da2a12e6ca82bb274dd1fcad9e9ec4186e56a122233d424954b9aec3)
(k 0x28c8898635a6e1edba7185da6d3d13a9db0cdd84bcd2d0974f5466345d9ce60cb50d20d453d81acaf73b64e342515284c135d8659bfd17)))))
(b 162
(b 103
(k 0x88d1cbb32d1f464d94148935caf041ab4d92edf2e90b3828ae8da3e609d28c83060a88accc32bd06e3)
(k 0x1d2af38cdd3346e9c6b31c624311a0a462831196825d767b2b4b31fdf26ecf41c6d55a841a5d075ca0a5d888c1ce3415672b0d73760ac1))
(b 164
(k 0x5dc745d8d649cf4ab45c39d723c982829b24899a0cf414934d3a420c979ea5660ca4cd5d9ec20d525d95e2955a608609ecfe354ad2e4bb2ad050eaa53052ec3)
(k 0x4cc26e52061d0702bb849c687bcc4b52382a22ef45c33d46c685cbcccd3daba42586919c6ff))))))⟩,
⟨(b 170
(b 127
(b 94
(k 0xb89f64ba82a9314ad23c449be3c99e7992ea31b2978d984891b051729)
(b 82
(k 0xfb60af45abc4d94452d0977d98a5055a949e2af0af6c98279a7456946f9)
(b 214
(k 0x79579164b9e2d109d0f9165684ebed2ec309d4597a579f21e2b325c79364d6a3)
(k 0x8496d591cc15f4f84a0a365f25ea8c6b1e22247322e8b1acf18495e4d9f3850c5364c148d125692e78966166ad26d2330c6f3055e63))))
(b 121
(k 0x282e13f41fb1f48ce7498cf1ee822ea9347e127cca45054a4ba3e25d1f66e12679f317099af5f66c9f2438ad5799ac31417d9de8495e6693a23ebd2bcc527602d1)
(k 0x88a2ee716aa0b34c33844e97a669c262c0478a523da82abab6a499e49828d02cf24e2e96840accc328c56a4e3ed3)))
(b 182
(b 194
(b 82
(k 0x304372b51528cdf0df7d9968a91537cc1878c18cdc419a579b4a38785c602ab2bc56b2c8f28df759022dcec15594611155a4caf6f93341)
(b 94
(k 0x2e46f9de19eb51156292a57b06e2ab1058a85c62b094582bde2a96fa32cb1be69a0a57a2a4b9cea3)
(k 0x1896fb2cb92c432de252a568b0bd459865c96262866a2c89214c36095e5192c45966202cd6092e5697a6195e5c98cc9)))
(b 146
(k 0xc4c063216aa32bde27da229306d5c982599c2519a614a49b04cf3c4af7dd04bab0a6999eab822d6a5cbc4d3304e718251916cfcd845b8c932e4d533cd339cfb306cb09)
(k 0x282d338cf90cda08ef7c9c643b044a62a15760e142aec14154f0cee2a2acb9b84992318f6beb0cf1)))
(b 174
(b 122
(b 214
(k 0x22cd928cd32e4b1344ad0a66891623e37a9486b2962c1080b659626693bec9521d8297)
(k 0x25d2d2bd4f0ca5092e5ca94d934c60857b04891ad5211f41e6cd35683ed6a6ca024ab04d34b9464b070b053b4b98a519b2b29a657835b04d923e3e0a99d8667db2cb5334b928d4b85))
(b 192
k0
(b 146
(b 132
(k 0x266b52bc9334cb90cf24b0438d668a9724991f69a461bb1f48cfd60e0452838d4ac14999e4d94765)
(k 0x1830f32c1baab32ce751384304e32b4dd2f4d3458b50fc852bc5b49857651164e95e2b26aa4c9d47d721ba3c44a1e444bd0f187a468a94ab53cd96a3))
(b 194
(k 0x56c155d44a3051acc9738ca1319b26095928c8b0ac9723d26cb)
(k 0xc10b29ad553743ebcb2c9db02b29e2589a6d10a6099b07025ca0da25287999e5292ecb5191e1969715cd343cfd1cc4ba8cb950433d825892ed123d2615aa8a4d790930f8e6d123d374d)))))
(b 188
k0
(b 146
k0
(b 164
(b 122
(k 0x5798b5d2baaaca51122ca306b60a9a51ab412aa682469c46aa51aca9686b28c60d56ba97)
(b 194
(k 0x43c3f087a9a6d4ed328c9ce669ed652cc43d66a3)
(k 0x2a20ab62936c11824db74af3be535d14ca31ec8aaf2b2a22a8a1e0977eb84305fa1524ba4e2a59b2c455e66ca8cd64bc95a5f0f464246a3659831539c15aef609724e92e39bf4f74d)))
(k 0x65983011828a9e28d83593a59b2cd312e234d))))))),
⟨(b 132
(b 161
(k 0x1114eb0c4e8f25d8b65197eb11323593a2149d50912ad13d23a322d97ea2a9cdf0e75d8df21a2da32c3629227b99e8f)
(k 0x5b4c337c08f86a22c36b9cea6912639be0c5448da9099e4ea233d4360ef14740a3238b664c1d1b4867aa6bdc5e912439625199e5397e6391efb061db51b9ea7e112a76fa3a1bee730e2301))
(b 122
(k 0x42a9428e99b14a54790a439424348321c7f909566103cc1c3fd0721aec7f47b7c20242cecbb7996e1baa6314bf2dc471fdfe54cc57d83a57e248dabb0795c97e748b236a06c53b462bee0e99)
(b 157
(b 146
(k 0x53a02bb244405e2c88ea50a46a34347f214c9)
(b 170
(k 0x6ce356f152b4a108e86a644fe1ac705b5b9763faca559225088d56b9c2ecb63f95a5f942a7)
(b 202
(k 0x28ca5a3674c04f13cd1948415b214ccbf41ab264bfc47e9653a2290a3223e8d2546d57cb9739e26a94307)
(k 0x9521ca531c48e1aa33ecc921a7d8a69899288ab42d9f68da2241cfb43532979de2225b234a13ecab46d0d73886c7cfb63adca7))))
(b 137
(b 170
(k 0xa128cbf244b72ec9d0b608fb296d0d5b8da5691a508fee7)
(b 168
(k 0x4cbbedb5111141d3533454e94842648e53962749de998bb39d4f2fce92750617e993bd92266433d)
(k 0x27b0748d1b465134745397e9098e5361a6495af1454e90bf539465b9324893a2dc9d42d0d244c929abf73bcc539465f9228c8c28a98f01)))
(b 117
(b 104
(k 0x41ca4fb40cad08123a9a242794a46d1d34d41a8a11eff6f9f63720e789ce3a5e660a427da06bf0831b8d92048e798aaa3101749466ca8a9d9be51cd981a9a5f9f65b)
(b 146
(k 0x35bfe7a798f341d014451ebf0749de027990644932a3)
(b 153
(k 0xff3ec16d6ef34a4bf51d0308f274ab798812748f2fe0e132b12449d23c5b3c4ab08383afe233d)
(k 0x106ff3cd474a4266e98a883cf521799de81984fb1333691218b013ec9174a1a8197a678913146523cbf7989e95c8728c9d1dcad21a8f23e9eafe0e99))))
(k 0x2dcc74f453264e737c3c8fe8e9ce5f8629e4b621a9c9d32416dfe0b6ff42dce8698e7d90b41d1b33cd52f4fb20e7b9e27db1d471f)))))),
(b 132
(b 115
(k 0x39e223cc14276a9355194493a66857af4ed444da83c050923e83a9aaa90b4ecaf41e12f302bd0b094467624709275118f857c8e0ef7)
(k 0x83bdc275ee739da79a16539ca44b050532ca5051bb4a796836abc79274cd46427e6d96a3e89a9253a8e028480bf5551a25eebd))
(b 102
(b 119
(b 68
(k 0x1114898e85bb423e8d44e7eaa9222749165c052908d94a7a8b92299aaaff2526a93af7)
(k 0x74c7d034149d15e5b5294dcfea49964fc9140d3e6d3dc81a828f9fe4051f3dc3cb2d293a4ee89082bb53e3ca9416b0539dda3ca1e94a267793acf))
(b 113
(k 0x123254a242bdd133b4e92ac3b5561525b364951e5ee10e2f88ef73a50565a244f9daa501022718ed68da143f8f2a93650b7b9d22a93acf)
(b 104
k0
(b 114
(b 68
(k 0x509c46d24489264a931c8533d15294e9)
(k 0x5593a5108989ca26d066cf1d485a0e449023dd9e12d558cca11a48d3696c2c8a23694a318ab1b451104550e2a51a4767f11c5088f945563e850952f7678cf4e94a77))
(k 0x14136bdce5)))))
(b 127
(k 0xa0a74ff44d29354dd2a416c85448fe1130110e218bef754ad4466026a84a5ee7fa3282a12890b674b3c6d549e6b9)
(b 107
(b 192
(k 0x25aff226729aa8caaaa4a22f333c4b5d2849e68799eef0dd67ad6a391619eef375524b53af7)
(b 182
(k 0x84bdced09d526167bbbc0db1f80a0a7bd0449dde72a76ff0b977a0aa49ce4899edd)
(k 0x3f916ac93a6ec7ccf43c33caf3f9ba065369fcff1ccdd1fd448f8da13a6d2a4b72d92215f1f3dc532947bb3c9d3fcf444d0a398fe1ca5b33c374b6369de5799a3fc7d6e8f)))
(b 157
(k 0x17aa72a505394f72442149f66a0a469ee21cf737552b933c24ae54c90d1c54a678a13948533d1eb7)
(k 0x354c7129838f33dd112bdaa8281953b071f4b572819552f767adc0da87b94f35b8895e86d12936a3e84a763faddee7499e99294b9))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x10000000040100180000010000000000000000000000000, 0x40000000000000000000000004004004904d2010410000400400000000000000000000) ∧
ClosedState 279 (0x400000000040100100000010000000000000000000000000, 0x40000000000000000000000104004024904d2010410000000000000000000000000000)) ∧
(ClosedState 279 (0x10000000040102100000000400000000000000000000000, 0x40000000000000000000000004004004144d0010450000000000000000000000000000) ∧
ClosedState 279 (0x40100100000000400000000000000000000000, 0x40000000000000000000100104004024904d2010410010000000000000000000000000))) ∧
((ClosedState 279 (0x400000000080040100100000010000000000000000000000000, 0x40000000000000000000004104004024104d0010410000000000000000000000000000) ∧
ClosedState 279 (0x100040000c0100100000010000000000000000000000000, 0x40000000000000000000000004004004144d2014410000000000000000000000000000)) ∧
(ClosedState 279 (0x10000000040100180000000000400000000000000000000, 0x40000000000000000000000004024004904d2010410000000000000000000000000000) ∧
(ClosedState 279 (0x100000000000c0100100000000400000000000000000000000, 0x40000000000000000000000144045004104d0010410010000000000000000000000000) ∧
ClosedState 279 (0x1000c0100100000010000000000000000000000000, 0x40000000000000000004004104004004104d0010410000000000000000000000000000))))) ∧
(((ClosedState 279 (0x400000002040100100000010000000000000000000000000, 0x40000000000000000000000104004004904d0010410000000000000000000000000000) ∧
ClosedState 279 (0x40102100000010000000000000000000000000, 0x40000000000000000004004104004824904d0010410000000000000000000000000000)) ∧
(ClosedState 279 (0x10000000000040100180000000400000000000000000000000, 0x40000000000000000000000104024024904d2010410010000000000000000000000000) ∧
(ClosedState 279 (0x100000000c0100100000000000400000000000000000000, 0x40000000000000000000000004004004104d2092492010400000000000000000000000) ∧
ClosedState 279 (0x40102100000000400000000000000000000000, 0x40000000000000000000100104004004904d0010410010000000000000000000000000)))) ∧
((ClosedState 279 (0x500000000c0100100000010000000000000000000000000, 0x40000000000000000000000004044004144d2014410000000000000000000000000000) ∧
ClosedState 279 (0x10000000040102104000010000000000000000000000000, 0x40000000000000000000000004004004104d0010450000400000000000000000000000)) ∧
(ClosedState 279 (0x10000000040102100040000400000000000000000000000, 0x40000000000000000000000004004004144d0010410000000000000000000000000000) ∧
(ClosedState 279 (0x100000000c0100180002000000400000000000000000000, 0x40000000000000000000000004004004104d2010410010400000000000000000000000) ∧
ClosedState 279 (0x10000000040102100040000000000000000000000000000, 0x40000000000000000000000004004004104d0010410000400000000000000000000000)))))) :=
⟨⟨⟨⟨(b 169
(b 146
(b 117
(b 102
(k 0x3755345d0914579cad2d3fc525064a91223823abcee45a664cc2d2fdb51d08ed06f66e9fe09794e83493fcea13b77d05953fd592fcf42f8d6958ea448ee23679d0692a99ff55)
(k 0x791246d2845b21277a7a2da3aa489fba5096e94968a0c475592f656a49fe4a941779a22544251e9d922e93c4a16e9cc0972b554f20425e233cdcad113580bd05de8b))
(b 159
(b 113
(k 0x1bb6d12cc31ac554d6299227090e21da245d3312d1d6ea2d3d0dd8aa0a3c8ed1851627e328e4911845b1e646a3)
(k 0xe608951d048e9fd8677aa44152351a3a77942bd2464e88dd04bd51ab26a94268abcdd))
(b 103
(k 0x30c2a5da719226c95ea326ca1028b54e15a97a6c9da489428b)
(k 0x146ed5a9568f982579726d09db44372bc7f26cdd4b5524e922444ab3040e67635ad516122ed06691ad4af06661aaa57cb4458be5e9da579874947d4689))))
(b 202
(b 90
(b 121
(k 0x4ec7c15dba299067182b14cd64ea942ad8a2da2418a89799debb)
(b 141
(k 0x2d95288a3a77a246d294225de88af4ad09fe35e677a3abb)
(k 0x236f1474292c38eaaa7795a8893a05b448ca8f906a92d416b8faad12a12b4e362854e226b21ca35245d12937a169d9fe8e823a8e92c55dbccbd)))
(b 86
(k 0x61154d11b4d928c30815ac4a92e4a53058a0b6b151932285a2790b128de62d9e268a7402b529f4d67889650ab414968bccd63ccd14745354d47444b6bb)
(b 102
(k 0x112bb314c32b44c5868e93a578ea233152d9e430cfe112c32f8ea0896291c1f1f45f358c5454791d4b6d9)
(k 0x78b146b2449d0c129ab43cd8a489aa4e96c0f256bccd61b811d8a8e9acfe08979aec6f254a11a244942609b24e8de79068bccf28491aa39824e9fcb6b1))))
(b 90
(b 226
(b 117
(k 0x3865662bccfb27471444e93c4789f6bd27e146f3959b26096a488a11c22d8daa8946f33058a89)
(k 0x1565abec912a4a13cc2a261b14a3559d27697a5aa24365067996a2acbd5081950319becc53745f21d82a51e618a8d5a97a2369f96ac530cad2f542f1))
(b 214
(k 0x1e2b501be5299a3ec32d5523893271855e571d40ca35dbccbd089629e29683ca25760ab799bcad2945f61a842f4bb4795a61b644b5518e874a94bb3cc89688be2a586c1)
(k 0x16545d311e251a5288a567d9fe56d144568a93a6286a0a6c899beca3accb47185db851947d2b799d24a51578c741b2bd454b54365a112f31b2bd28cad0f179ad410695e6de65e9e271aee3a4b)))
(b 122
(b 174
(k 0x2eb316068294896106a32b4282a93c95e519fe3c45f568cc7fa2e6c8ea77250de079a7682791bc91219620f2f351858bcc78c34c13f878c355b55)
(k 0x20a7f09d51ac44755a869629387f224792449d17cad6ca0b2f3c406eb194a76488f1525527f82c4c27920caf518a2d1d234951d4b4b1354fe0f1a0d151d14158d552d4955b15))
(b 98
(b 132
(k 0x1d2bb20c2da4b3c8a8a56894fd768195af30475e67f628f15d9ba56a4aa105b1ad76c1)
(k 0x22aa92c4c11e4a12440af3c9f4c10f8b64191f2948f3c4b14b565544de4cb141e532298b641942050a3d1237379babb))
(b 170
(k 0x2ec8d0895d95e5eb64d1)
(b 186
(k 0x2ee13513c4529525d8b67893b2914c052576c544bcc96d12b40d6bb948b61584a5492593a3fa32f368ac4256f3525768f94a78a5a589a2918af2d4bb2f43ce57233c4449323f8ca8a8fa68b1496a3)
(k 0x2846b2b4730ac7f094c54665b0c5414962647d6c8b6a3))))))))
(b 157
(b 115
(k 0x1e65b1cc33cf3889fe82a1a969ac1768f8a879abca121cd7375669b20ac340c22622599768286b689de415badf)
(b 196
(b 202
(k 0x222f1374f308b7897a579be619630b3bc4fd46889df03)
(k 0x68a6c3750651b7cb122cc340cac9511ac87a0a5195f5996a529a83c67ea322e06332060fb788a28b30caf2c4661416f916f127eaf519de42c5b26dbb6d))
(b 205
(k 0x28e8aff086cb5669e9bedd30d0310d33d4645a0a0890cd468899f056faf40d6bb6797a61a7615ac32cd2d22e1a20a6891648af4b3284794f4ab22286aedbef1)
(b 88
(b 232
(k 0x799c6a310d030b34f5e28b08b9ea0661d0437d16599c6579825d906d10b538d1661829b05cda7af16f9627f066968e6458d62d9825da1a41936dd)
(k 0x61a84d12066f916618cca69be9aa2eb2a07850acc0d46719e2459bb3d))
(b 223
(k 0x6f98681bc44151661b0a15e61976f16f962333cc4499e869767f9f622305454df28e6ba370d78888c15636d1b27f9e61e2a3819073d)
(k 0x1e26b28cdf37428de270aa6459626edb4ef16620a731fdbe37886298d616d67ad4b3414d92a489458ad61906588cc619bf2507896d4658986419bf3d))))))
(b 163
(b 146
(b 109
(k 0x43c96b330c331ac5b2741fd666ea4a91a0c16e8a4253343cf15454140d17cd8acc3c990dd24a1c789d5230f3bda471f9e8a79dc8714c75454f348eaaa3)
(k 0x28cab088a659e2233b1d52b21c9971942549e687acc44ae4bd0d18a9ba96821de39b17ccf5252d45986102f10f1849aa87a463aa0b152f4f31e26ea46e351ad47192a778688cd556ea7ac1))
(b 202
(b 90
(k 0x4ecf1054b3d318aa1e50ad4c33151f264266768fa92f306e97ce35998656b64bd18a4e90e0de6d2245f16c87cc5bac1)
(b 86
(k 0x3ccd92cc1d56660931579325c9e4589b22d966989829d0d91598660896ad)
(k 0xd91bc6b2845b4541fcb333cc135a8a18af33549d2ccef2dac4358b65791b0662da2aaf1d48167a4615a6b5643a96de612c239126b1e47f21c599ba3c96db2a3)))
(b 122
(k 0x116569aa82a844e9462424ca2a8947d8a43a221bc9d57bcc264e1719523ed3a429123f92a9290ec109d5893245952568fe2bc5658a51a4a374c48f38512d9)
(b 170
(k 0xaf16c6f30417afb679428a8dd6c9e68b0aa952fb678af79932274892bdb2a3)
(b 194
(k 0x9492c2a2e32a4af43d6660a6c4c85b12d667183facc6b16db282a8c33cc521e71a2ab3cd97a60823dc6b3284d9306aa8b)
(k 0x1665891c5b1bc364af259c6928a34a51f79a6260a0c16755a8a4a0b137d552568aca33c2be2a8893293a62b341443b0a92aaaf32aac1a6a6c8b))))))
(b 214
(b 90
(k 0x3a4067d64d7155a912f136ca1264ff10e869be32942449fee311f609ba7899e5e93afb36418a51bc56a6083663e9d59828e7ee3224c52641451e9d21d76f3)
(b 122
(k 0xad056b8d82fb28c7f4251522af140ce937c1e27f215aa5783fc253af3)
(k 0x1a2e337915474bb264d940cf32245f5192c474fe5d88662a1a398cf364f340c78c34145e68c9f6a9a924cc75466b091bc56a7f9b2df057b5d665da466fa067f850accaf33df60868f4a4d11fde69b)))
(b 187
(b 202
(k 0x599bf0f1dec14cc9936d23166d738cd9058d655e71916166a330c5b22d3a2cca32653b2bd76f3)
(b 226
(k 0x12f78b5cd1264c322d5348ce337cd9071d4d82b59e26bbec2754662a6a7784dacd35579f6f3)
(k 0xaf465e677a931d11d6b9c67d9b32d45c3ee428ba121428b35cd9818fb3bc28c8b599a2f338d538e851abcc1365bf85)))
(b 196
(b 202
(k 0x146ac95a96be4147295d95a0b6b12cc8b0a9d051257aeeae2c676f33743cc832d840bccb52bcd7359423cc35ad48738d2d28489459bef1)
(k 0xfb5f40d194bce7e88c74f90f145c0cef37c7da2e749f27982dbe53b0c59495ef39f9ba27547314af3751d3e6a637ddf6d))
(b 205
(b 202
(k 0x2527f8aef937d033bc8b02653ab1aba76f30cf5d942449c615ab1799aef1)
(k 0x21b0337c3c5e67d976819de6fc7486a3a7d9b26fcb4364994248b16c6f43586252f3819de2533f3a5534d4ef21e799aef18e88ebccff3bdbf85))
(b 115
(k 0x20c5b4b4e3474d71e2719ae9b40cc337c315127193a57a060b63fac4ad274af9e9bef3)
(k 0x1bf455053540c30e82969164d4b14b4ff6d3444d9872516a3595e799866c8b530dbe6090658cf43cd369ea066f8a322d9e61847a7aff3be5a2a6f33fcfb3bd6299))))))))),
(b 163
(b 121
(b 162
(b 144
(k 0x10719aca92f2d665a13bc839b2df5146360e1bf074a551aba0241db631aa8d9d1f406662651f4068a83)
(b 169
(k 0xa2b8d152862e7ea46a8a67473fd291599686cc1d4528b17a4a832b1458ba366da6683abc14f173d9363365a7ea6683b14ef)
(b 149
(k 0x3fc854aaa8be0d7214bc541ad2ea4a8262c1418eaa629325cbfc3f4999593a5490a4ed5e0f71f2158b07)
(k 0x6db64455b26d83faaa6321cdf25d1f96a0eaf264b90af739de83a4670af44852d439128f8d61567b2258a1ec55bf5173a4db578b31e4c52246b2be0ecd))))
(b 122
(k 0x995497252a029737c3fa5606b4ad2f094e90a66a1c4ba024e8d6369125ea54ff085649b24e88cbe5014255a6881926f7c9ed4541cdf224feaf)
(b 82
(b 158
(k 0xad275fa539a26ed341f2d94b95a6ecf48c9c2df)
(k 0x8f9078d51462aca67b1a6ea3f3d26c564975693a6499a62cb4e1098bf53d47d5e949c21fb4d4f6561972d6ebe4df09d6692a4989738656568e7274972b4cd5790133ce3384cd5153162c5cd1))
(b 98
(k 0x2caad6058d2626fd44f93fc20e12a6aab2919e9895e44a0e9090e21b44c9)
(k 0x9732c25ca641897384839ea5a6b344c91a291a32879c22ca533f4930e35299e91a0e90b44e118c6b8499238d232bccf4ace13be2edf)))))
(b 115
(b 146
(k 0x2471141d012cd193852b1e680bbcdd057d0602659c25e9ba2cd215049d2a4a5375c6f50af689c25a98679897719cf09)
(b 122
(k 0x7cced1f79b140897cbcd8a7f3449d0da1c66d5793a548be52b24354e1959c6889ce4a94297)
(b 162
(k 0x1c7110e34ba825291253a226e99b1514771a566ec141faa541c712ad9a4a93a5e98a12d4526c96a8a7b2ad5ec9)
(b 82
(k 0xc9035a64794bab2648af285594c4c93352638ccd52857bcce738ccd314ef374df4d0cd8794245ccb4b84cc5d932d06ebfd2e3790615f0f12ecd344dd679de15f69504dd3e5e622eaf38ccd375933d)
(k 0x8f0af679c23794a49a5a4b8af09749a12f338d2d659acc90de1966f629066492a3cccf3248f5790e9b45cd1)))))
(b 109
(b 146
(k 0x344971c64dacc9d)
(k 0x9b024cc2d54b98a599064dc54c34041b5062128fb15362132327586314f64bbcc23e7aa0d66449269686f1b4b310cad4d90928c9d2b5861eb113fd2130cf6d9084c3c79364d64d8f6cf))
(b 113
(k 0x3c91c33414b33d4c3049c55011c4e335a2e7a81e4ff153d90945586970738099e3d9a271966df)
(k 0x284222ef3795a7e9f284b64a914231484aa511354a52b49d799be10955c05110ab4452ef96cb0ce30a3274dd37d2d358967a936508df07935936a571accbd)))))
(b 127
(b 169
(b 146
(b 117
(k 0x4ae82373d9363986c95a1a779ac26d5e95c2429327245ea9d90d74a12dd)
(k 0x39a74748da52aa4e1044bd56a57936848d6499ba52a445a8c14749b52a3e61889869ba7f035aa4dd2bdd2a89551ad1d24cdda49e697))
(b 82
(b 121
(b 132
(k 0x6ea7a86a5ae9)
(b 167
(k 0x9d1fc914ec9703eced5e4e8fead11d7493abb)
(k 0xdaad38437314dd2452d4ec4e95a489ea11d4bbe47f3fd2d3d4df2f06b4b95a1d31d245ba9688eab4c53fa646e8f24b92250a46828fe708a49846b374ad24d2d1fd8b15)))
(b 141
(k 0x27a379ba3aaac932249d244a31ea8da5a889868688fbbcc37e92eaf13a56a7a4b9117eaf44acf54ca4e8d97a7f9de799429f94a27ef53bdfabb)
(b 101
(k 0x56b84d124410d125681be2af33f92696b14dd1f2799de489babb)
(k 0xd135c7f9f28e9867aa7a689fa3f47f3a4751aae3384d7374938aa5c0feab4c94a448975a9c60fd3fa7a8c9ea21b14a325d5e1334113d41a2a379ac54d2b4cbe576f3))))
(b 122
(b 96
(k 0x1e5f21197c7f232518fe84a0c6f08a8def9448d928c5d3f9c68492c2f5f20baa33f9c64e9ae53099869e6379b24767a7f85253dcabe51d1be2a3e50d7e88ebcd694b6126b)
(k 0x1b28a8de8484cbe4365f26f424fe7fa24ad30422a797998270a0a6a9224e8fd1f55aa5))
(b 98
(k 0x7a9fa3693268aa457a5a1093c88636abc912a512688424f2af1237e929379fcf53454ac52b41bc79344914483f67e95a2a370e93cb04913455ebb)
(b 162
(k 0xf30ef4494a6e8fe0be9911e5ad91ac798ee3e9565797a7ea5c9e98222ac5305126e87cbccc1374af2f52e3048aabcdd1bcbd3454a095bcdfa8aa7e88d046f1b28ab74e111d949e670a2af93457683)
(b 74
(k 0x21a469b2a30f35d95a4492e424fd525590fd86a5d471d304252a4c75955654637982115949b2f93f4534752f3d)
(k 0x5da5cd95247906d2a5124b97a5198256857b14ad28ca11e54a5044337495a52f95da0c22b0d51a827f9428498239ab2379a32d)))))))
(b 161
(k 0x2ecf54f49b54ca3b8cc324c8c932232f52ee2a23f474d45da3f299ebe4df11d2ecb9358219b4b31fcad4d931619bf09)
(b 164
(k 0x4342465e70966999fa95b050519e82966d7028e1b2f96a7a61b8c24582569666a8e938d2e678f51ecfd26d77150b37a8f6136f5aa99e61a5a1129b4b6622cc4f666509c293a227eaeccf30d32d9)
(b 162
(k 0x17711304891b64452d525b259abc5d9664ba5a6da0a1332d6cb74df)
(k 0x375325da0a71a1238d66ff4551d37c2ee120f65299f232ed410d98da7687c255e21a9b30cdf5251d71bf41ba5d9eccf414b337dd27e9c2ef)))))
(b 82
(b 123
(b 162
(k 0x52445d5679a8b415440566f399068c8a2c74ff545591ba9c245196b9b26db7436d9a64a332d)
(k 0x7f55c357d344432ed411aca70578dc934199211f73c5dba358fea2cf449c7f35d566c976719b67491968cb43767a94a1a2d26bb748939d0d688fe4ed415a53d4c559545497e9c31d))
(b 167
(b 99
(k 0x4f4df1653fa52b6c34799bef51beef23e959de8c8e746531abad21dd335a60e504a71fe931d)
(k 0x2e5eacd2bcbd364a5384185725595e358a570aec2955e5ea442ad5e5c8d652926971b25e95670ab42556d649ea6f94a8ba8ea4873ba4d93856d868a52e4ab464e15263a7f))
(b 147
(k 0x2961b2b45cbd36d190f9a9a331d3fc4995a4e9a2d7)
(b 143
(k 0x1fd2ac93746d2445595af5)
(b 155
(k 0x6b9bb0d06d336526895aaca8e7fa0a3f85dcec7f336ca330c24893a5697c3fd869da5268a3e6b92a528651337394e9541c94a7682a957649)
(k 0x4644a8af48ca185b9cbb3ccd7334a50978c97671a523f9227999a4fca12550726ce34cdceb90ef6c88b9a27aa1f5707377aad337399abd))))))
(b 122
(b 96
(k 0x44be47094a558d94a9ae4b474bd07cbf63a849d2225ae668fe5313d39e568482edd37b3863a6b92a574f9434bd255691f5fa6b)
(k 0x1125799a79065528be910ba529d2558cd4a9ae0f24aba55ebb23a0cabb295065792a409123e8f29d1ac1ad22289ce2f9ae708709e4d936d125dab4919b2289fa749b67f))
(b 98
(b 117
(k 0x7ac2ca50957195e6b91afd10925565949a2e90797e90e6bb84152399130938491298e9435a27a82bc6e6f18c299cc771ae52c5)
(k 0x7aa9d321530d6895ac50f5629b26b9223c92a892ac5599a3c952389926b829aa479314cd7a830c35a2a5))
(b 162
(b 86
(k 0x3f4e73ccd7414719fa6ba327999ab908ca24ad125ae8f853d14f35d93266b1446cf352a165e9fa8c9fe99b844ace2629badb)
(k 0xa0c7cbb384539be3f855b6cc541519969c229c654ccf341cdb0ab629b72d17cfd37cbd39855d49b8ac2b6ab3170de4c97a3f9b66fd1496c9))
(k 0x4f576708e12ee525e9ba3f862b75092f47f5a5a2832ac1a262a1e6d73a7a6bcb4209123f4839ea5a6b029c7d567e8be4494a0ac733f5173246b5d85597a6d38ca50da84a1ab2ba48968887475c2df)))))))⟩,
⟨(b 170
(b 176
(k 0x2d4ed18e569563c4a92fcad6b9ce276ad1fcbf76d941e2af2e4a56b8bf768bf2b63e8f084bc4ad2ad0531ce56b820b599699ebd32dda52831de2bf2f63ea3)
(b 196
(b 192
(k 0x2db2b14bc2becd72bc31c9939d7e458cc2770221ac2bcb36158e64583796c8b1dc4717c8fbabbc2f5b2508f12f4992bcc739cbf7283b2f4bf39d9ea3)
(b 102
(k 0x47cb4b517ca52bc395e25283b67d051f02dad596829e67395713116298be2d59e2398e8fab452a0a79942728a1789090ac4b1ad9ebf)
(k 0xacafd4d1da5691f5fa829da3d3344c116c15596a579ae35d5523d5a56433dced73b4ad48d7f3d060ced1fac9e267adacdafa505595f4f15f95b17)))
(b 216
(b 102
(k 0x1964e95e5ab94bf454f309f5e81e458eed917c1ce67b6541274735e91c49ce57d942769e66a854b3d7e3683eafc8b29d7a5b)
(b 127
(k 0x50a0a67ae4b53ece53646c96a8ba528b0d9528b65099e0da6cabc33e2aa90fb79a4682942a537afcad)
(k 0xbf1b4a517ccf0e53eef23987db048733c5b0cf7db762e3cce533cb523c0ad82d99495aab053af4b56c9525c91e6a8bd3c4e533ca55f95aed0cf5a97247839dcaaf2e4c145437b3d7e4895ad7)))
(b 226
(b 66
(b 102
(k 0x35556893c46ca2653b94504be53a26cf0e76c9163954e23af43c4cf3ea2a0f23f07d4e4391ebf)
(k 0x5e97ea72e44f58208b8fb05b26791e5aa820be9d44652ab09d5a9053c4e54557ed708aaa59e7293a799b2cb))
(k 0x2e5414049d03edef0160a0a72a821f69d67aac15af163b2c13acf285055ea8c275560f760ca4e64a4bd4595e1f676b04d73c4cf3f83f3c4cf2948f0cf549ce5293a78a0a968ad7e6f))
(b 76
(k 0x6ea3cff4ed2d1ba769ae6591e35d7f655242acfe8ca1265878b5d0959491bb57f3d0d75f9ee57855b74ef32cd579a22196ef6c89d2fdcb29)
(k 0x94aaccb0cf51a2cd70ef35e53090c17699ee74545ea3e13b2928caf455115597e0be5fb3cd96589d39daf3d))))))
(b 194
(b 176
(b 132
(b 121
(k 0x14a792e49535ce5)
(k 0x5f2c4bf2ac3c9f27dabca50d680a2256a1e729da58936276b9294ab35cb12b60a02fa8caf1e4964aaf4b90be5c93a5f9622f55e6b26de28d072dadf276a0e0b6af1e49528de2a1))
(k 0x3c5212ace717e25c5cc72642b4c7738c23e9f64c8de0d773a35153ecc7284995fa3c414615f95a55a025e9da3ed321e31115988a42bd4ccab7388d3c58ea3))
(b 66
(b 132
(k 0xbd889ae5083cc44a15c95705050afde27496265956e53ec5c9ae72880aadf6c1)
(b 102
(k 0xfb3dcf10f745a2678a0a908facf4c4a13641b2ab3e93e508acb949f4599e33d4e90af42f5ceaca0a508792250553a42bf)
(b 92
(k 0xf1468c2a92f49d1bce71318aae43e9ce5380ba9d42bf)
(b 107
(k 0x444fb394a744c44d4e3fd451522c809b2729f21b2f7898c13bdff3d03ed827297c871bca7ac9b3170fb459ce0f773b953a6a880bbcf72bd113edb329)
(k 0x852f4b92d429d6a242e52e4a139d150a734a2acf5fb5c162bf378d93549d3ea0a354a92f516cb)))))
(b 76
(k 0xa960b44cd274b91b49123c731ca608cb0fc490aa3c93a24a3c57962d11d57e6b1295897a158e242839582ac9ff3d45cfb0fb274e560ca5562025eb04cb274a120ab12a5a28b)
(b 196
(b 132
(k 0x101608f2fb235152844e5119d8e58c9ae27cad5184b0fd7e439f705)
(b 120
(k 0x78cf499067b9cd625a3c33d05359e250a8d17)
(k 0x2a46c96a63873af4fb31c9657a8c430ac9b024ad4478b8fb2f4f74045f519628b0f79e82fb2d4699c4c3586b2e4c1738609ad323ed8e17a0f91a2fa8cb131c2b30516ad)))
(b 216
(k 0x23c1e5ca2387d6ca8ccd2a4cf0cb3055a6891e4699e14ed92d5466b16a0778bb041755836d7cfb658c13eda2454e55182ad52c12b4b12d43ee2ecb0cb365f6829ee28942469ca2fa8c8e8b26cbf)
(k 0x6167a8cad39c2ad2a6795a3c91a50a0a7297a5a813abd3f95acf235468b))))))
(b 202
(b 66
(b 110
(k 0xe5374245baab2a49d1e24893a73b5c0d90b9cad53fa820ff37c545f549113bce5116f33fd3a1bd7ecb0889e5722fc7f46491729d2d1)
(b 131
(k 0x2a4b932c116cb42552b53b4bd2bc9108b44a26ac9ce216f121e45aeaf742422d3eef45d6aa322a5481e546f73e54e4e9cebf)
(b 121
(k 0x1a2a7374d717ce50e58f91744dba2a489779aeab)
(b 151
(k 0x28c9d44d073c4a7121594f93fd5ebf1168993a28c9d22de2b5)
(k 0xbf8bbc51341cab094c7d072d5463dc6d445075f9ba899013fd133dcdd55b6428de28993a6e87917568956dd32c8327483996ef5c9aef3)))))
(b 90
(b 76
(k 0x1a2374ef224cf39556c132cca9a21d982949feb1)
(b 196
(k 0x770965652929ad4c10ec4a59b5aaca8f91cd106b0fa2e25876ad0a31d98e19f174a56a25253264ed43d825f44c4246b14d967b8be949a2b1)
(k 0x6b27cad29cab28c7695a4f97a439965894c27582519dc2d6522c4cf65a2e769221173cd6a77e35460a658aad17244889ca569bacb0f76797a8ba8eda47)))
(b 102
(k 0x262cf31cbd2fc8d)
(b 120
(k 0x83e35e252962e53642b59e47a02769a2529633110e41ccf47962659a28302729c5172952196a9678cb529626f)
(k 0xf30369e485244af5c9627297a05f4eae4a760b44cf36424a6d72a128a9966c99e22272bdc6b9966791e88bccf9404d9988689aeb932cc112423d8e65b94d933d06ad)))))
(b 98
(b 132
(k 0x1b662f33ca324a9b66aabd153dd0520ca72a4ab2948d1ca0f337d3555424f24ea0a4695256ac45b5964e94a4694ebf043c154a7b93a7295a55a26c1)
(b 92
(k 0x79a741e69d3799e56ae414d9e4694a2d942bf)
(b 192
(k 0x1f26f2fcdd3ed07037b75724e98e608dd5f9cb6d)
(b 62
(k 0x379aeb930435c8333d720f2cb58854bb4d7609fd131e23699e0da67ae4c11e61a0c16bce506ad13217257454e52c4f16b94a868375065c8f2cf394892c4a516d96bf)
(k 0xbf0ad7693b4d4946b8b63781fcdecba6906928b12b499083568b63fbb41bcfe3c922548b656b2eca3f)))))
(b 90
(b 182
(k 0x5b518f24494a0cd9e3787fbb4fb6caf44c94a4e885bec873dce55599ec10e5304ab448558cd4a6584c546e578817e52a337416cbe28d29238aefb67ad42f9325a9da378ae68867becf14a596b1)
(k 0x2d40f2cb5aa622da8d510acc13457506cb947908e84a8d293445b5e8ed1117da1299a524eb3d05234d95a87db44ed41ccf4cd3921d82530fb9496a15afb564874543782f29414e50ad96395a2b1))
(b 132
(k 0xb93a507074c40f2b1889f2274af839f6e515e839e21e3091bd07088bc53a569122fa0d720f23783c5b58bcc1e4b12b49139de6609da7d85f2c44456293ae4e523c3ca7279aca72abde30d)
(b 102
(k 0x892fcf31f6829e667cc4d90dd4f95a798799e2528fc8f5fc34c7)
(b 92
(k 0x8693a5e96cb5065c15069890d3ed9e6cab41e339739ae659da7fa0e82a2abf)
(k 0x2b414d7e1333156bb45b0532d4b60fc8356858b94cf1bd152e5052357ed7052a0c6f16c379ba20d5a2dd947e3743794a588b68697254afc07d0db2ab4a6cb))))))))),
(b 127
(b 169
(b 146
(b 96
(k 0xf33903dd1248ba4fd2f46b3cca1549c6b91c289a728b9e621ae15e53d45d0eb531c3adaa9e9a27ba2e799b2af)
(k 0x4149d77b647911979ae4dd3543d922689aa3c89d3555b505133fabcb51237498e256eb3bd193dd412bcb510c8b9d68cd25123f8a090cb53ac7797a6396a672bcd13754a0e95ca1cdd2bd113f626a9))
(b 98
(k 0x1fc4c2bd4a6299c7b344bf2b43155e5c9521f91e438892957e14d5a0dac568c341f254a249d339223f886b14c13d9a2074c5552c10d95798254b154a6f)
(b 194
(b 156
(b 82
(k 0xfb59133aca6457b441f5563ba661dcab565328c8af68d2427ad92fcb96298214997a32e33a55e6f)
(k 0xad19c8f4242256a84a665fa8c2250e999323bcf4445525095ed108957a2a5295a8892e9988925d114c9331961214a3f379acab))
(k 0x1ec3bd42609fe63a13590ff628d60fef91adb2549bcd12b23da267f8d1415473fd2344d65585f284a5c978dea59d28a8af8495b68ab30d))
(b 202
(k 0x873bd1f4ecff3e5490af2fcad8f84ff1a7ca72672b54a37bac8a9e61bdf243a929d9d69728252a76a4856bbd49418ff4b84bb742bd8a4bb64bf3ccde898f90f9a5aa29fa6689e34579f2ef4e5d67b)
k0))))
(b 163
(b 146
(k 0x1b287b752d2f45e87f4a54125d5e5cc5c18a4bc44d52752d57bac304d152a3e2f91e949724b965544d147cb914352a3f2933c9737833ceca53043f272d14b51f23d0f09)
(b 82
(b 76
(k 0xd9304bd2847584b57ed93549d12d6c8fe3e1176cafd32af0f9799c6b9)
(k 0x9696aeb414cf18e879e63a9c65a9823ccd93053b4b47fa5a970d988a7aeb4c88aad457bcd2731d054ece35cd842b506899f20f99eabcbd38d2e7792d304f3759bb49))
(b 98
(k 0xb933a1cbf1fcad0fc252f9609a2449723699e6f)
(b 74
(b 96
(k 0x222eb544af3e4c72e54906f7cca44ca8c638ce8a9825c95f2d10f758872bcb9525e615ebf6c8af2e4b5354ad3762b3d)
(k 0x19eef4b4ff084a94ce5c95a67a0c0f391a94c133cdd414b92757e6f06cc257e33d6a5e843a946757833abcbd2d4ad9e90f3046f444b50896cc565aeb))
(k 0xcf5a983590676094a5194243a7eaa96a304b58a972eb31c45d0ea8a2207d1862ab5519b297)))))
(b 146
(k 0xd957972fd084a958a4bbccdd)
(b 98
(k 0x43bf4f90676097243c34d115e112f9304ff629a26f)
(k 0x365f2798de5c9de1b2bf2d4a32f4ad758af364e33cc3e4ef609b23bde628caf314ef75a6438dd67999eb93dcf482848dc70d41491a0a8cc5456b65f235ddf2d)))))
(b 121
(b 169
(b 82
(b 146
(k 0xf73a4374ad739193ad3a42ce966aac39d72669c6529ba7b95ed115a6ca3268a2675889b9d221df4143d1944d474e8a52e4ab1fc57c4d9afd1d6a4a26e1)
(b 194
(b 76
(k 0xe65fa9cd1384a10c570a2e6ba94af0a2668f93fceb648af2553a144671fd8aab)
(k 0x18ac94150f25d0d3ac1fd5e66ab275875d25de3ad8aab2320a74ab14a5464b97592263b5c7593262a2a86ab2e105294ee93c8e12e5ae3bd0d3a58a5e95ed1))
(b 202
(b 76
(k 0x2327ce34ff1931712eef117b89a2c69f2dd)
(k 0xc55399cc92ac419d6ad25cdd15a4b9f22f88e5f9ba3f992634f94e53375d851309ddc62e465d66898a7795a899ba5707ed047f25e2e779f21acad3bdd749))
(k 0x18b3b3f9c25fbf40e962e34a54e5faeb3fd1315a75b44d70676494e3ba1a29cae398fe0fd64a54911e4d7384d137a276d))))
(b 146
(k 0x54bdcb914ae93346d11773a1e7491252a2610ee93dce733aac19d4aa4a2e89875d1d3d45d0ee113a7b836ae5132f5ce2ad3317c2ad0f1341c89295d21727e90f2b2adc2d1)
(b 98
(b 132
(k 0x71a2674b148d224e135ceb2ac06267275fa828f222ac57089d6b9120c2c535dd2a5)
(k 0x15cf72fca72e4c92b43a47f628a2ab10d0f2241fc6743a5a3ca2622a670fd32956449d2a562b84192f9424ce3c95a7097e11f6299cad14c9d75922d7))
(b 194
(k 0x73af4b936d390db54c5cc50cdac92e6c95a5798aab13d4c9d68aa2e558dee11d26293a528fa3794e25d5663b5c2e4ab435ce6b927749c21d270d5dd6d1)
(k 0xef3ad0f44cad09d5497297374c92261e7134ed499588999d8a37b845394a14aeb5688cbbce13ad2ed7)))))
(b 97
(b 146
(k 0x94b75172f4e7274e138c3393a56aa26ea526299e43cc548c87385a309)
(b 82
(k 0x56be45ea7a9693a9ca4656936790e35f90a68a5445d152850744d9ac50cd538cd1bcce157232f49d4b95aef10f77a9add)
(b 98
(k 0x3ac6f0671bd5264a54299a28990a378fe64a1c33cd18491289992c5)
(k 0x790ce3c95a4acf47592e8ac5d5531477aca7c9155955143cce12efd9483ae1e5c99ca529cad968b915c851b475ab4c50da75b24dd1bc455d25a9b23bdc2979e9acd1))))
(b 187
(b 132
(k 0x52b14af3ad4d4e47b4f4dd091d452184a1e739c29ca2edf)
(k 0x1c54ac52f4952bc4a8bf3149d117a6a7a1b57a726f9de13a95314cd5c9eca90c58498e6f9dee13750f09b438de12eaf314dd0d92755e779ba6f3d923425beab))
(b 115
(k 0x77b3ce337c246ad3c93a6282ba9c9b1bcef3cc6b669be7b091b35de8b92aab0f63593637875a269e99d17439be1facd77879c8d1522426e268bb8d3337d8ae1066c55de7592a19f0941dbed1)
(k 0x33dbe56b44425be77aac6b1be29412f19a69edfa96a2631884b7c9b18d2d3bc779edc20529bc576fc247b3bd1368d5445d56aa8d69e852a7a67594df45dc216584a2ea533d134f5a287)))))
(b 146
(k 0x2828298e8395680a3275c5c7599e849d2629e6718a0b3d2973bf490a2e8099e19f291b5ce759de6e9d2d112b2560271a42629510f3568ce759a2571bd2925c25eca75a1e1241ddee1)
(b 156
(b 129
(k 0x57c3c1fb113169a96887cb53d7782a8caab0ef16882fd3455e7b06f558f28f9c24798a15685194f30833d8cafd57adc43c19f1afd579c20f352b84cf43d0e9b)
(k 0x2648f57b3c1429b7ec04db10f36cf2439de6a98a1429b70bccd1))
(b 126
(b 132
k0
(b 182
(k 0x4cb8d2a6698a57adc8884cb8ce75652a378e76299a3352152559579ec87)
(k 0x2bd114c9fe6eaa30f4a4f909ec4cf94846f4a56ea690e2767fa433d4a48f35857ced1321d36fd0999d9e625a4da64fd4544ae4ec73ce26e1)))
(b 131
(k 0x3344b2b25b8deab4245a82dcdf39444ef3751347821e5a971bc9b4cc3c4448f2dd523d87b1b4a9578579ec6b25c992ad9a43936fd12ed1)
(b 132
k0
(b 161
(k 0xde8fb34889393bd9a7398e6d83dd65bb0f0c5849592bc9b899de19cb74b83358a7fa0c97226ef3dbf4534971bcd61094d93283284c71237c9bd8a20e89b35dee1)
(k 0x2a47b3143d96e77b844f4995846721d9a6a86b7080459a37bf4ab2d4e339ce13da5c73932718426ca90cad0f45501284e37095705)))))))))⟩⟩,
⟨⟨(b 121
(b 144
(b 162
(k 0x47cff2c49737c116db2ad332c616a29be1b68b5653b2c51537e1f2d01ad263e7fb2a2031f4cd15ac92e133aca1691b651946d153d9bf03)
(b 127
(k 0x10911f6cc0d313bcff0e325c8984a1e77a3648d1b46515406068b0ab6c9f298a1e779ecdf)
(b 132
(k 0x504f70342531)
(k 0x4b963090ad293fc2b5317cb2a7b37cc909d404262cd4ec97459270f7ca320df654f6499630f7f91f4b41bc970ba522da2e125145b3247b0159bd262d992bc8f60be9348c8b4ec7b4cdb31f50606ab))))
(b 158
(b 174
(k 0x68a0c9798a52659ac1e5a2709965893a5b09d948894b5174a66270829de52e8b)
(k 0x25d034c517385190c981a2f4110743d7a12ee10d964a8aa791a2a1b2c525c8b514539d2c92328da0e9d80ca422c9727652569c265a2ef9))
(b 123
(b 82
(k 0x3fda4ac9b29896b414b4cb2742749329e823fa5a65c5c3f55e5052666899c04fe1fa792751f53bfc3025ba0a8a90afaaa82dca52d3fd03538d6f5)
(b 162
(k 0x838ae58d04909ac40e9283962a708b668de4c992428d72d)
(b 90
(k 0x2067ca125090a40b8444a64cf2d452912cb206d10931fcff45e0266881a5b594c612112812d4d97c93aab)
(k 0xa7649fa4c99668c0c0cf68a0e1294a0e37ab296a42819ac58891ac5c27393a648499b4f933d0922487558588ac5345cff40c9d6590745d013252140da25b))))
(b 109
(b 162
(k 0x9dc1d0f48d293fd03103a09ff0104bc0d453da82948d7550214c66d2c4876492e258d60b66fa7474a6655b24973d9972d)
(b 122
(k 0x52aa47f39c8fa068bb24f90cb3d94a36ab416e067c8fe84a0e9d)
(b 82
(k 0x25d9a68de4ad13a56d045693a66c5c25c63aa8cb8099a282aa8bc9329c7f8fbfc6693aaa9cef9)
(k 0x6ca94b1029c0d2e4e8295b303649beab1ac202258b631a5c7f498f2419be1be6d20d3a59b2c8b992d1))))
(b 193
(b 81
(k 0x7f29d011c684a027c845c04e32c4bae112e25962359169908322dc6499524b9124eb2c3360e81a12d10894cdfe90a065052d334a77a8fd505f27b)
(b 74
(k 0x405164ea5b5909d85a468a99a599faa6a833126303344a092e2ba9732d335952d506b268845b2c9739d2340cfd384d198c24df4841bf0741ab294a06f5)
(k 0x124b31b4d90b93da7428a7f8ba62aca829081fd9b21514df40dea13a975061213a971fdf287)))
(b 95
(k 0x22e7f55c04e33449742471acc8502da9cf649a1235a069d13a0df3fa74d93d85e9c6f5649624996755)
(k 0x43cfea0a2b2156491c0c974c437c7fa485b22c38dc24eb268317052a2c891ad41989066896309)))))))
(b 127
(b 141
(b 110
(b 174
(k 0xa292e37a62c31e42b0af4b9294e966629aa6b07991a02778ef4ad1136cf32253a5b)
(k 0x9d07f2752d4a6227ea02f524ce31214b4e35787f1bc3cda64ca5c5b889452651580bfc9692b4c52987a4e0b67925cad4c4d58a87f101b2ca4ad2ce22f9))
(k 0x40d124c46f4454945903444f6ab20c202ab96a768fa929095a4b4a32b5f271b0c4aa3e529060dec528d126f83f60690a5a719e64b47f88b14f93d99e4babc8893b33d4b445ba7994257906719f2b3))
(b 161
(b 174
(k 0x2330111948d29344d54494656966257014bcec54966cf1294192e12f6b48cad0c256cc4d53582bed7294acc54c4d548cb6b1)
(k 0xb59aa359170108dd26028fc0d0f38d210e38caaea0a3e1bd1f2be022ae974eca937c852cc590df57c7ccf88bfc47ca35264659a8222a970be4bc7ccf48dfe2a4d52bc2db14b30995896a62a8e52f9))
(b 146
(b 168
(k 0x3549d2a44b926dd25a6e93a8fa2a54a76af2cce325a5aa021bab348cb543da68a8b52cdc6a3)
(k 0x14951a220f15ac3ce35051945642f50f187a62a48b8c3d239683556a91c06831715e54869af4f12bd464b96703))
(b 131
(b 133
(k 0x10911622d0f109259e56a4a95658932a31163c932ad084a0516369723790657aa4888d6818ea7ca1e12d5eb3)
(k 0x549ac78a2c7b16d2307f224a250891a8c2cd46779fe6b3746e9525996c1e546569ed5f0f))
(b 111
(k 0x2bc374f52c48b7895f1501e546b57893a8da4e4c4f16e95ed309da2c8352807988a2e63093d5213e5e2425154c45312d3b4a4ff3d562e3)
(b 96
(k 0x4452a55952d3284dd030be5aa449166e9ea84949424f9375e2b5079518f67a90a1f27aac4223297c9eab56a952af)
(k 0xaf5a90e6e9fc1e512789aa6e916c538430cc2a90fe3d8962b9f2849166e906ad)))))))
(b 133
(b 122
(k 0x5aa8c65254a12bc7c8f944483c24a2275c6f302bd3b2d25ca928dfedf0ab4a94684858a74cd2d4a94cc2756256952f9888a30b69d3e4a92b55ed9)
(b 111
(b 102
(b 162
(k 0x293035052942d194850f46ce341cf1088985ba3a99a55a0e579c715)
(k 0x1bf55889df1f02a666518f99ea0c0d0742d0f094cb49d5646b20c973ea329984ebc51f17c8b4b559a0c24e314147d2d98ab24ba8a67a2a81896479bf17))
(k 0xff4250f2149945c205ba258d64c88ab75eab123c4ba1e3752d25dea6788fb75110947f1d4cf29cbd45d568b))
(b 113
(k 0x3d9422172d4a5216c89d6fbd49345c37d3a5495a6e8dd3bccf4592aab0f377a068491646b446a89527488a16f56c97a464d143d212f42f49d49c5dbe78836bc4a91e59ea3)
(k 0x4043bda24bbcc80a32df284cf3a413a6ea32df3dbd4428ff15a8893a13b2d6e906f53bd1702d7a9d22253a67a8dbe45af4d9))))
(b 126
(b 162
(k 0x15f074450f404a940cff15c2bcdf38d278889dc84ef37d0383857c85038ad0423dc6669325885eb9ce33d9b6558e32d)
(k 0xaf40423d9a73a028a9326f9c62bc5761bfc8c95e6692d1fd593fe020e73cc44953141ee02af3be83170a9336027395e99a32679c303))
(b 146
(k 0x57c5c1418bc1d6ae1444ff2f4e93cccf1192557a8b9268a942222f557b9cdd15e599524ea2ee3)
(b 161
(k 0x8f3840f2b5689fe5591e214ef1e4d527441047bfd9add315267196c949324192e16c8325dc213191c248325c4948503689ac404b5819f287a22908fd274c5385fe7b0e1356562a49d38cf91bd8ac3)
(k 0x1eae34c50f39caf03f9edaa418f5599864299a569a2096abdea7c926d53352f15246739fa999568390915e49a2e779ba5b478971fcb116c7923cab24d6acf))))))),
(b 82
(b 117
(b 153
(b 192
(b 226
(k 0x4049d17c2048e3737423b2aa336429c9d1997a7323c6c96abc82f58b334453f80a9e47849c5e334ac4b3b56f14e5e9833f37454e0e9fc46825b)
(k 0x202c55bca6c453f0e74f027e73bfc05955e6b3172632b16349d81bab1aa6a9e1bacb41))
(b 182
(k 0x57eea56cc42daf22763323d7352447a094628707524f15ce663ec16d8a9fced3180d654d)
(b 197
(k 0x5b9dd651d22ca32b42f6767f87fa75f6789447fa3b2b09186a7698a3a2f4cf1fe9d7d898d7c08ab5628976d4441df6d17d94b741)
(k 0xac96cff28c372b449e1acf9fe3991e80a561b50d2444eca71d6da17b6db295e5b53531a0bb4dd))))
(b 181
(k 0x9981bad68e989b256be4184865195aaf384998b67d83ee8e3316cd9a0a9c4edfedd)
(b 188
(k 0xbd3646e4e996518f12d8730dcdf594c41daf1a095a57a570d)
(b 195
(k 0xff7d8cc1988e7fa8c565f2372b4ed0504f2398ceb2504bd364b68ea9c3b56a4a60223a1a6c99628cb53fd3a0b701504333fcd95ea2c1f69d7fa92a9a56869b26f)
(b 209
(b 104
(k 0x738bced05366b233116829f68ea234111c404ed4446618ab5365112d88f291bc6c86c9e447708da7d8deff)
(k 0xad3ec185ba73384a311c3fcde3a97a37016d8a8980883a24ab2d53a5081711c3b5422d8bd7a8b))
(b 97
(k 0x26662a3efb3b43cce6868c52d6034927644666a7a6ea3a3e82d4c94a66aba6e9d8e63ee2e8287dccce14768307)
(k 0x107a0bfcf3185113b4267177d8b6949e676ad4a396abdaa6889299fc044444a8f8da80a0ad9)))))))
(b 123
(b 147
(k 0x5e9f47902da256a7895a0b2fb404995e88e8b0796c8e68086090c7303c0dd165b1fd6aa7)
(b 127
(k 0x265013ccb925eb53ec154fa2d932af2b4f1)
(b 176
k0
(b 182
(k 0x2643c5024e932e74550728c2b2f101cc675973ceca355a0f010373eca34c46615ee73ed1528cb6b5)
(k 0x1012651b3ec3094b7da2cf309d9cc9d22c7f199f6989460ff3b5e48e1e29ddb52d535655242ce9f8cedac69feb2d04b6e708f9d84cb65471f)))))
(b 108
(k 0x39ccb22ced1cce147d651e245ade08b4bde2b57092b28cf1769428f80ddcf414652fb2c3517)
(b 102
(b 119
(k 0xab212744e99e9937405e495a889245b24e8c2349328b04cc6665ac9161ba52164892ac7122c772d88ee7)
(k 0x70c34d9037909327399403d16739e424cd945a0a0fad77383fa2ce73c828d647f4a53a3300dd56d773808a4d165b))
(b 99
(k 0x39d16ab073c1daeb92bc4a556708ab3b8e66b8fe19e55becf339d077fb040c290b847319a520c1198a2e145819b848b264fe39d2922d4745c90845c1d4e28b84b6b5)
(k 0x1c2a71127c9dab5505111d53347c485f67f8ab9da3e06f593fdc2bd374cb4595ed9))))))
(b 102
(b 117
(b 90
(k 0xe716c6b48473a022386631a1a6ca240e22f198d69d3e40370485e5bb688e0ca2f16c4718469258d60757dad497c04d908f4c65286b9cc6bd)
(b 58
(k 0xa79ac5f23c613149907346a9e4caf41998a2f8b618b013645f7391e1ba4289)
(b 66
(k 0x752b25eacd074748eb9c2d5668691e630dd2bc47af4d9599120bd8b9daa395f590da4ea6253d7b2914f94b75cf6d)
(k 0x8e2facc2656611eb3ac912989ce8e81649d3b8beb3224e714eda3308f5997a4498c435ce266b28ea3e7f92d5942ccea6e8bf0d23cc66b))))
(b 111
(k 0xd94ec7c1b53ad73cced2d44757a4e85aaf49db6c1c4ea940fefb3b5c26595e7384eca47f4c439ab5aef1)
(b 113
(b 66
(k 0x13a611e22db1744917678be6bb9c0eabdb68be6e93a19e2fd64f14c52d435268b)
(k 0xcf03c709da8a9cf0d1849947429ef139cfa448be8a932308acc5d8a4b0cf514510f8d62f8294c6e112c5f144499e2ed86a3a09a8924c7f0e1448a239c9d3859e3094c6794a2898c668b))
(k 0x614996cd973a428aaac9941cf31177399e4cabc224af9087d20a384ed45a5299a25071a5b23ed32023e0e5b8b9b2892450d33c276658091a678cf3c61a39836ced056cbb49973af4d7))))
(b 192
(b 90
(b 117
(k 0x2028eb2a968c6b2ea495896b591729d599997a256f165e14275e699880d4d6b4ed333ceb27d89fc04a723d33274f39794f11d3aad4444eb0123c04b12c063a47af42da922fa9e23a75cf6d)
(k 0xc129406d479e267b9d8a202c5384fb4658279aaced32c3c55676996b305b12dc2559964982d93a59aac237075993249b84ed32c66b5))
(b 126
(b 117
(k 0x664cd6416c6631829e9f9b3991f4b05b23c73b6cbc2ace611311204ef374b6479362588096c6323cff6285e92c16d4e5edb52b1d69ee7)
(k 0x39cdabd33cb305316c9d2cc664797a4993765073ccd826ba3e578d7528e767d3c1ce3324c16dce47a251f33d5652a0ec5))
(k 0x47acccb3741cf6d2d94e4c99637aec2d93a489ba13b2d9b48933c851fced35dce93)))
(b 182
(b 126
(k 0x16d564559e2479c22db5959676979ff335343845308f73a2a5796c992ea4bcd8578cd2645d042bde217b19d057652a0e708507363308ba4db67701)
(k 0x158e63853a429235903fdf6a1559666582ad3afb40582839da0b341eb26e8fea08cc5f0f13ed8a708e2839da6591e5b5a8ff13a5e849df749b6d65954c5415da2cad))
(b 92
(b 117
(k 0xaf21d6426666598dadd053db46629836b74bd29cc639ca718cdd6153b2d936c9054c66ed3ccfb556b2159c2ada337f8963b5550bd4cc16631ac5f12e828b)
(k 0x14b6c9ce5cb1414b45a95b27393248af422e0e659dab535caf1324d8b6359ba0a783b851f374a139ced2f516b3))
(b 222
(b 62
(b 94
(k 0xb590a74ed37445ab4e7)
(k 0x3b6825996c0335dd04b335cb76d0ed35cae631555d9669b1accb11fb683654a5aa02332b50d41dc273814ad95e96a56db5da1334bd3bb6d6431895bb459a5e7db9c9d4ecffb6d04e12b5768b))
(k 0x7f5396c9926edac95546b32c2d5c2559da93))
(k 0x295b299966c90331f48933cab294c1649725ab5ccb0c13b63e6596a8b3740eaeda09fe153c0db5168fa9a4d9babb)))))))⟩,
⟨(b 163
(b 146
(b 109
(b 102
(k 0x79b14791c6f1354445aa3c9bb3b0a3c0e763c98e8fc8c4ca5a28a62bea2ea290f0f)
(k 0x26cd50f35c936279321b90e47b14445c679a1e9d0996893ab389da7d0e3a8a2c3d234ecd58f9fc919063651e52823ef338ce962a3cf23c53abf))
(b 115
(k 0x2fd36e32653b24cc71e4b527ced)
(k 0x112dd13243b8c10f6ea250538c9909d878f291a0ac751982bd30c9f0ed099415035f982d96e9e25e9e66391f31cc14eaac0fe61a1cc57883f94475355050ea438fe792f4e351932b5)))
(b 141
(b 109
(k 0x454484c50b487284c33111c831447547c6097e3a90a569467d17e2898a4e9bc3ccab6290a4e9623cd3120d460cc511bc7920d7e99)
(b 110
(k 0x1e5c7152b4a31fc509123f9268b4841467d9e8a29089eca51398a7424c895f91651845bec44a8d3a99)
(b 108
(k 0xea9d304a52843765aa29c27ca7a5197e3fa641adc65186d9de99484a16e8519e53a25a71b0c4ca74f924c67311264e8ea83)
(k 0xa37c9bb3147c87088a641fd868b485ba0df2922d331b461982fb4e98e7c946ab))))
(b 121
(b 97
(k 0x43dba35ab4fb26c7322d3b2f4d12c4b50dd3ed5a5f8cc4e9bc4720cc5)
(b 88
(k 0x85274c730cb5314a126cab22cb1)
(k 0x9f3148b11c79a742bd7e4587db8cdd5693a07968abcc53749d44c3ed7a4e9360f29320c852755e7798aad1fcc43c98a3b9fe1f6bd4c4e32bc3ecfa833fd5a15f5138cfb3fd3b1f)))
(b 161
(b 109
(k 0x554bf0bf3c95b191b4272d128cda1a25195b4d26c333c9430f06650a62689323a8379b5132e6462da744183320c9d4c8b617289a0636ceda20b99dc451542cdec5)
(k 0x2651935468a225f89ead5312acad2fcc751be4c50a18c9c25f91b284a52b445ad58a4c972e30995898e5c8c72c4b92fcc54187fac4bf31cde2d88fa2cc72e5429d))
(b 131
(k 0x991453cb4515564dd2b44f828a0af11e546368578673156ad4bf098abe1e222b92b4aaa628a90ea32fde2ed0f27882b64268cc44716c7f21d6a40881946792b55e6e97efb)
(k 0x28ced0b54c95a13256af5166a93a11f51af58e6297237830ad4c72e41fd6ac53ece10fe309f298932628995798e55a8cdd15e1e4ea1f6af3c4a3989ba41ab62aa1))))))
(b 157
(b 115
(b 146
(k 0x5dc0cdd09b5f882c35114ad03489c2890dd8295e792d4f3)
(k 0x354bb12b68a163797e7fa1ecf20d270b5234a14ed192229d8f32131de30d06eab4c241942122dd2fcde285036896a63c1415ebf8c9c64fd115d9c2829aaf3))
(b 196
(b 171
(k 0x15ab52fc16b3f67a725297e55942639aef1096ab5f618ead4b51325ad1519865faf463986529264f98217596c845945ac74455a4d97edd)
(b 165
(k 0x49d2f3c4bb24cbd384e912f578bd4b55a5897e74976c14442ed5e9097a484b12f4bb689533c4bd21aa68af215697ecf)
(b 170
(k 0x27691a5688af46790e88828d765fb7e566bbc43465651ab21a2cf5697e1e32f4eca13567eaf)
(k 0x222af2769197625b21121a6aeab2ada96b4446eaadf78c35133bc15acf90a1a509e628ecf3cd55374a19faf61badf3ce321bb3d37ddf0b))))
(b 205
(b 146
(k 0x21a2acc728452a260a89a06a322cc31ba52a064dafcf31e441522b53044f85ed050d276959e30544d46878f277936719babb)
(b 176
(k 0x40c78a065191651e5a1e2a337511a6c84146bd4ee0a78a32c72ca7da1ea3a7681aaaa0ab22f4dd4469ad1)
(k 0x25edd20d035142f68aac85ea8cad81b3c97a221467d3ecad5eb642f5a2609625d95a5a906142bd2acad63c14f3)))
(b 214
(b 176
(k 0x2bd3b3ccd515f193744855a459d25295663a22444875788caadbafb09fc86368c85d916a32b59e6b98e9d828cc35363721455194ecd7508ada8cbb2fc51d4657c6c57cedbef1)
(k 0x27a7d9fe819e6a3364c32fc5794215f033fd0b6c9e279d6419efb519b279a0661926470dd559bc256bb2bd465e9169d891a8c9122e168c9ba79a22df))
(b 79
(k 0x6ec9d152c41bef15a9b25597e569830320c5d82ee2a5b49c832b59e6cbecf30d15a97e5d95b0511979857d1cdd444d77898e236f12f4c131df70d)
(k 0x2860a8698e5f922529562d5bef130467a066c942465e629b151e47d31e1a3c4916fabce3))))))
(b 161
(b 202
(b 183
(k 0x15e98a751313a57972ad354d9)
(b 201
(k 0x1316a95aa1bc428e267795aaf)
(b 192
(k 0x1171d35543364354bb51a3a5cd4cdb52458976579267882633f28a76a6c5)
(k 0x13f56c3cd51e2c511f4e91d5daa622cbb2b5e24c843cfd5389d7c5d856bc4d92ee3a9091f2ed492d61e47d0f4c626224a1314ab2b4b50bb4e96a62a66a6a3))))
(b 146
(k 0x172262a34a4b94756a52bc4bf0515193218b294657252a74142f14ea76147134ec870a389d25213bd8aaf)
(b 186
(k 0x10f028e92c522d3250a74e34642a69d265625d88ca855e5fb44f1)
(k 0x34499050abda35549418b494c8629169d2bc6fa284ea2cd52feaac324ea2a269d857b467e11594d55312e48752d11a9db4ef18aa084ecce322be5303))))
(b 165
(b 97
(k 0x6ecb45d95a419826c93a6ed2422f3b6c9824463aa2a9641d4c1b2a13165a8fa2a93a0a41c84ef)
(k 0x22c695d9ae0acc865b315a93acf15e8aa42589ae52b64569865d97a6b96a1770f35d3b2d66225b0f8fa84969a28fa32439168a8e3476a67f93130c295594c6f6509c32d3148b909dec1))
(b 159
(b 137
(k 0xcac853d2fd05)
(b 149
(k 0x10f154c53f54c48946529428d97a28d6adf)
(k 0x4f572cf1567499e509dedf2d60a3e567acf87921043d4e7a68b3d0513da9c54ef8daec1319ec3d9e28dbe469475e51928d113bc1bf33caa7a94a335547494a3277cc62ab5)))
(b 158
(k 0x13d13d67a2a6fc3ce1274a1354d7)
(k 0x143057c3d9e629c646a4e1bb0f6fa0aff5251519e919aa0a3a3c550d719c288a0a57cbf465ae088b0e8621d1b43cd72b67a7d23688aaa6bc546b95e519b68897e2bd5528d11a9a65b2f9))))))),
⟨(b 180
(b 202
(b 169
(b 109
(k 0x2a6b8a528ce053f1555f599afae275a33390c99473f4ed0f7ea66799be8cdd43b636999be74996122d9274c53a45ea8d297ea1f5d276b8aba7ba7e8c9b72d)
(k 0x4b5536653936c969fb5d1336fa22e70c79fa665a8fd73d6c1b77539d7315060bf6ea63a36969ce88bdc2d6723f53f2d4c73ceea8da221235f3c4db172b7a1e74d4c78cfe66cb))
(b 167
(k 0x73d74beb02b3b327baea0afadca3ccaf670a536343ebb230e743cd9c0c4439d72574b116c7b37d5e63996dd)
(k 0x16b332662bf392bd0b6e9c28c996aaa8288bcceb0d148ce98ca7e48c48d825b96a639ce5e95778d76364658188828da6cb364c139cc7969c2f7)))
(b 194
(b 132
(k 0x295da85af4445ce87a0a8594a5895670bc4709560f6e74ece15c9624dd1951d3343d5f01)
(k 0x314b702ddd699879c216f051bf0176d94266f137d1565873bc4f78790131c872665b96a54d1939d8e8ac35daa3))
(b 146
(b 218
(k 0x76982a09465bbf460a1e519a22bdfa86996dd15b39c8946e1a79a1ef11967ea1e8c9c216ae12dd1e1e25eb2cfd31d46276af9c2b93049fa1eaf465a301)
(k 0xfd05eb9cf37e9ba8785a5ced146603254e50d1ce3b4fd43d22949c28cd94f15f575))
(b 218
(b 132
(k 0x19dbac1314a128c871dcb115c32e0a7ba02738aebd0ed3dd0f5788cb15e22c4c1048bf529629922da1eaf80a6cb9)
(b 192
(k 0x6eae43758aaf3243ce1a80a1e202a52bdfab70f75a97a7e9822accb4ce028b)
(k 0x245e70f32d011221fbb46eabe5bae21d892358b645bf43f4da8c95e9da3ce110d374ab2b5960cb63d05015e886b9d1f31d154cd0114afd5b8d6a3)))
(b 226
(k 0x2027ed94d14a468dd5351fa68ac43dce7559de99873c351b3ccef4cdda21a80d952920d753bce77eadc3b7021010f9bb6994aea9ca661fa86abcad11b436ab0116da29b)
(k 0x6ebf53343c202c53692260b448f3ac86a3eba965879467785558f0d3bd7576a6624ab4aeb2928c6ca1e73aeb657e92543c21b55b2bf6fab7))))))
(b 176
(b 194
(b 132
(b 159
(k 0x5ecccc72fd0f404e72ac4554287a02b935cad9aea9a022a6bd3b61e2b691b1d5347d0143dceaf)
(k 0x23d46bd3a4173057682e61e48dc4bf28dcf0146428eada94a1485332ad7a58855b9d7d3b43699f4707990cccdb43d5efb))
(b 102
(k 0xe72d4b73a4829cf012fc1232b659be5ba1e80a2a197a3c853f37d5e73bec16acb6f84583ecb2fcd348d7125e428a835cda87abdce2b6b548d6b404d72fce723e918f21f855e44ce62abd8ef1)
(b 222
(k 0xbf25c6722c3860276b7c2fdae16acb7da0a749db210d75f9568fa0a1e2b7769f6e7)
(k 0x5ba0b193ec78afc3c6e27d93a3698a7087098ef1196fb4ba9a1c34b3ed9539c70a3239cdf485f7890b78cd34cf79))))
(b 159
(b 218
(b 132
(k 0x1166963a943b56256b2c8aa0235ae49fa3687a42359e60f3adb1536af)
(k 0x31c8b4849b18f4d37c6b9da1fa421172131d9670d9418eb7768f3879ae70a3c6faae799a622e422ca8b2bcd73858ea306faad964d95e738e722de60ceb722c972fc9b39d8f29))
(b 210
(b 132
(k 0x5e9e4d7314a531cab0e73ca1e798d6b90ae444e706b33c85533c94a39c5b5d46726d8eaf)
(k 0x1ae975b9966294c31dba739be670d797aea6f81ad7ecb909ba0d75babcab47d0f73d942de6a0ceb726d8e97865b75be73ca40cf19578f6454e7358be3b4a52bdbea3))
(b 146
(k 0x1db19036ab5da65d94fb2325295e909cea32027391939c794fd8e90b4499a968d9cf29)
(k 0x2cb1908f4a58e6b9c33509ab1d6529833adccb2a69a922d139cbf43d3645df40a6a3d081de851658aea688a3b45294d8768ceb732ce10ed5bca44db466b6d))))
(b 222
(b 169
(k 0x16d31d254bce71e6ab94a6395eba9cf5d1f6df)
(b 179
(k 0x76c8468923464c72969ab686f31d6e70bcc8b37c0f3a6ae59e1c2a56b94d639b26f921364e743d5efd)
(b 144
(k 0x15d14687a5e908609eda276bcccb22cdf0f65c9ce46a1e769b26583cecf2339ca34a4df43d5efd1825598e5a87eadcd126d5e2d596fb)
(k 0xf6fb03dbece7a6afab69be0fd6da3290946484fb3b51939cd74d18a7e9229495a9b37d5e1ae57bcc2be9a3d9ae73a5687bf4d337d6f23))))
(b 187
(k 0x129495715d4df1ce0fd5bb765287a0a5ed7424673ab6af35cc17e86298edd146b7384a5445217997b4d)
(b 131
(b 165
(k 0x242afa68b7aeb1e9a9bf230aeab5a25197e5896add)
(k 0x465110d1889ace75742b6466ea6c8b21e479da7091673adc15f1187aa6a398a37529305ce146b737cc12fc5796e5f9475d2f2949825296e5f85babd474d919c2fd))
(k 0x5754d3f48b4043b51165b456d13594947655714d44592f29b6895bedbe3eced5e5232c4974d43edba4bca6ba38448d5e4b96e659c299becb14151122a15e63a94b92c64688982fd39e9b57))))))
(b 158
(b 192
(k 0x2dc29ad957a7a5e97273c455d4648aaaa9d91b4467b01)
(b 194
(k 0x51dcea8c65111aa3b51f73aa299a2a709be5053b48d4768c2c456667698ea898228dce202b9305a305)
(k 0xcf7ec4485a028a9c28ca3edf15f7e94673a66859c2073a45fb11678af5dd1b465614d5059d87ec4515414e731e3eb7)))
(b 188
(k 0xbf15e918659aeaf3b4a5414b588a2a7dd342bd0b78cf48b0f71462746f1f4f668a2a6b92264abcb907dccd965ca32f187a22146bd3b4b12e4d72fcc10a55e9ae60b460b2d)
(k 0x4449b2dd010d69c96e9dbf5151114054b7b96123e2a768a9c055968cb50b))))),
(b 122
(b 96
(b 176
(k 0x2bba519aaa071ac4b2bab6a6aaa86c2187d9c2bb2d4c12394a8b07eaecab306aa5294c1575d5946622b293ece7aa8f66f)
(b 218
(k 0x275551780602a2c6f09c5b21c1328c831ac0beb5449563594a808831bc5b5e86c1d6b25e9e6275563788142c6f22a958de94a170138512528cc7388aad5014652f4a523449fa4b)
(b 246
(k 0x8b5b45b32c9939c7d1bc1f49daa996a6a323594d170612d8d63e9160fa40d54a5298bd45ccb378cc22b7b39d123ea468c8d64b)
(k 0x8b2958966c889ce7eab28aadb5510ecdcd4454d623916acada202e13ed3b464a61cebd37c74456a74d))))
(b 108
(b 103
(k 0x4eb5cfb1a65d9af1515e5d9ae88bf45d9a6609ae8b)
(b 82
(k 0x328cc6d1849d1ad0d3045f61660af2532767097c448c26093abca1a458bc27)
(k 0x3ec4c982408967e9b4e122c404ae258d63c9c21174096a4d3048bc04a31e4e12fa242f9322b8a6b10993f6e6739f6224751ae16146752641957a8b1e65670982bb)))
(b 192
(b 117
(k 0x4ea2a1553aa05ce554fd454de4314a2590629a8c23b4145d11738a618b1595a16202958ccde6096c604122d4445025a9d495a7466518d6575154442d48e37c36aa8b)
(k 0x13a5ec7caf0b64e955518c6218de428f2608b542cbd1746f4acc145a242d5124e94657a2aa5))
(b 204
(b 90
(k 0x92892751f28c198f6b51f6859463d93b4351128d0345d154089d60aec1f69d5d9a66b982a5)
(b 102
(k 0x2588e3ed645352cd7184812940b6bb1e55e4ebf40b63312c5f5d9aa3c8c6528a715)
(k 0x449b4791f4aaa7453214384862249d184812f95e418ae31b242bc892d58a4e8f611529aea0da04112332e80cc9b5f4ed02e742d765b)))
(k 0x2240b28c5b0a51ac66058c62ecfd454cb2d8df9523e0668b858de258c68d819a753318e2e266bb18cfb47ca58ad7579)))))
(b 82
(b 204
(b 90
(k 0x22e94aacd728c2332d49867a8d3b4b62eb2a5223ad43286540c29a76162f8299d54a2390260901204c159ce713b2b3bd12bb)
(b 167
(k 0x446f2cc94cc10dd0d28d7513f51af6405cea9a571d)
(k 0x1c30d40c535ba7d9c2489925655a2070b5351d11d4617640a8d171ba64245aa569034b4b15183acac610dd0b295175dc541572d8b8ef2e5ae8f83062f7b4ad76e7)))
(b 192
(b 170
(k 0x274a30eabb10b4ad76559828b1735d96a60a9ee7)
(k 0x532665a9bb175149b0bb1e94a02dc46f265aecb91ce2aa79824ea3239c3f515a9aed112e4b54661b4d1015d96a8b839e22bd16d80aed75454e71d))
(b 108
(k 0x4ed77173849b22f033f4528e73f53314d4f2962281a321767ea67798a86e4bcfd2651917c3739cc186d34958405f6735d62e529828c9471d)
(b 96
(k 0x1769d2f63a5ac5c5a851af4fb8b9fa8f9c2a6896d444ad964e8acaf6023ac5d4d5d9ccaf02f5467dcb5ce8aa5e7e8fd525194569b0d)
(b 144
(k 0x9d47d82ab2e54d182cb28c6ca3afd1968694aaaa5a8e9338ba16bb)
(k 0x22aa396c347321a8ca2b4d4748b845896a2d766aa76648cc16ae78bafaa694aa3bc85aa4cbd47cfd13a81a9a8eaece66088ba06bb099c5d76bd294b92c4c12bc6f59))))))
(b 102
(b 170
(k 0x4a481564e725d5542ca522c22e895a97a5695e630e780895a248122d764b8e622c3e9ce45a246b5a92ccda9aa0a5245a5a93)
(b 90
(k 0xbb5540919e4c867c5d335a94a799b27ea3e6b9660972b16c5f4a4a51ad0b5dd7420abb45eb216b1735e826e9272d)
(b 186
(k 0x29a5652ab355102cd96c2b073aecad505122955d2d55e399621cf012d47d3657a4b)
(k 0xc594a2258a36814142c5025292f5504cd8b153f5055d92c3ea4c8f9660b58bc542d526e72d84562e9905aa4e2ee735c972d))))
(b 192
(b 90
(b 117
(k 0x11565d1f2930b304aaa2a8bc751140c80a2e8aa225293a222811018eaf4178be23a765612e29a93551065a91233859836d)
(k 0x2569d6b8e64097a60acc629f680845d5d40a9ec5738b3699ae24c811848927582ab1c28598225926274936b94a02e813044542e9329556b5))
(k 0x16a934442247355917225765787e92cbb1cd8541c7416d7697932318e65993a3152635c0c1b46e429222d8e6609726481dc6f1cdba090b66b2bd769b))
(b 182
(b 90
(b 117
(k 0x3ed5d5049aa3ac48528ce8256e6d0328e9d9ceb094a95886a5e6ab28b52249dc049d296b24cd018e90f6d)
(k 0xc12f45e9aeb324c7d84067650b14b3738b36989db7493275828c9aeab1267091219f3b3ecc14c94a9684e97c4b2244318c9311d56b5))
(k 0x1b4fb049a82e7558de389825896a429ae2acb1599965b4648ab0ab68e628258aed1910173a828cb245d9ba732d4971d057a05ce13b19c04735d9826b9c24e8505ce3325d263196703))
(k 0x11f40d16acdb54d2b49b5f4dd1621f86324cdd4d839e82acdb51765474127113589629aba1ac2edbaac92e4b8e8372cc2b2ec734645323aad1b22999680a3259b753751))))))⟩⟩⟩⟩,
⟨⟨⟨(b 162
(b 144
(b 146
(k 0x41d82e92f50b4cc195665ea0a65d25111562f92e83996525764652d4451f4eccd2ed72730669ccb2429825784155abd334cb09182b4ecca5ab92ee92048d24f3859eed343caf32d072eea27b)
(b 86
(k 0x69af4f345447d7a4aa1663541514ff4a559545d21a28765b04a8a2e93a66a28a4b04a547e0a2ee222b30545482bcd294460eb3)
(k 0x364a2acd150775785e2f9152ce9235ac2971820decab065accb42358a66caa2779e6117178d629d64ef58414d8268d452e7b)))
(b 204
(b 179
(b 126
(k 0x1769914a5e9671f41c0da99439760f64923c9b20c57669a25eae4e1)
(k 0x17a8f94e298d64db64b912da28a6218e63588eb30bd5da0a6894670a2a66857a949595ebb17ce70bb2bd730759a0c2eccd244cb5e9660733cb34b326ca92446b2b5721b4b32947b2e55edf))
(b 109
(k 0x366031b45c52c54f322e8091b2ad8d859e6c937c8a9ee6f9728f9e707)
(k 0x4157260883a8c9b5997664b8c839a660992cd37cef1071ec9560890a56d33be0a34c956f992bd041bbe16828cb6f9c25199301)))
(b 194
(b 168
(k 0x28a82c853d32565276a2a0b7103db255e1b2d351a5759)
(b 208
(k 0x23ebd6c9670f48d17465070b325d0b57997151c63c9821ab154650142d5ec9066d1e168cb7c51a02ac9a23f859a42a3344955e94f05)
(k 0x6ac54579b260a2b0f0e75e9b2519963c91a5993637a2b111ae51888ab26fe2c955e8de4d94f05)))
(b 104
(k 0x2cdb28337c4069231906c906bc15c69ba4677877af602c11424d859b8d113352334506609beb9)
(b 84
(k 0xa5c3d0b37d1545d214150715ea5a52a4a46cd0b928e0a9592b599926f86ac1d1947d5ee30efb092f3bd4b39cd141d17a49be94c0447d666f9b22e4af4b9159499311)
(k 0x41a24cd515214442bd21569c688ae237b0214721646b23cd7d48cff24ebe9fee34cd1121e82aca17249bea6e2bcbb47e23214b9ad29))))))
(b 176
(b 144
(k 0x11173c14d52ad46d332cb94544153273a226582e667594c56160cab0286b2bd3060ae74454b4565a7b05ccedd255a3e88a0e14a7b2d425b47594da95aa64494aa6a3e38c8932cab9dae4b382a6adf)
(b 194
(b 171
(k 0x39cd12d4196d13f9229d9ae51c04c12cc5196a5c9be6897660b8c1eda24ac48a42739764cc448f359664443db44ab234b321f2132d46bd)
(k 0x2f4d528cd70e96f9aa738a3b9cd18883059b4791865cfc68ba4ab9dc04518af42cbd28d2733dce5982f54644d5cc31718fccd452aeb20af5d9ec47d5ea3334c335642ff))
(b 74
(k 0x14d18691af4b326cdf03fa6ca6949466192b91b343faba51cd72bc7fa68a3e45be94b8c2e5ce4daba56ab214c7f26d714c56152559685be94c047395e4d95a09754977916f966948909cf7d3f69b11)
(b 94
(k 0x1732307f2b4d157a6cbd246a38b9888565712b5fb3b43d4757b7ca3)
(k 0x15eff15e66b0cb31c68885cdf5110a668a023dabd3630451eca9a8a691abda1415be28c8fabd0707eae6565195e28ce7416fb011728fc45867f)))))
(b 168
(b 122
(k 0x73a8e0a4aaf4f338d1535cc1324cd10147db2798f25c942294bd2e592af)
(b 98
(k 0x4b4deb91e4c908637ae2a2a52171969ed9247abc6b)
(b 82
(b 194
(k 0x1215ea5c5e932909171f55e3354e37b3c20ae747d7a53996578ded916971a562651f57b245a592c8a42378dd4bd212bca741545b884c8de558bedd4054729eb2c1)
(k 0x3f54148433d7260b342ed055cb8c4571a8b982dd056ae5e6146bd6c8a0ae46b5a4a7678af2b47f608d92bccd2ecc11e7014b82e5271764899a4e9745d59325bb3d))
(k 0x4bc7c9312d69926198bd2e5594850614c91a9a5986caf65a5aa8d012e52e379acc1514c9))))
(b 98
k0
(b 158
(b 146
(b 204
(k 0xbd47d07465232bcfd0bb689fa5795a799668f9ee83c445c97a8c9565a8bd568fe579b239d3b2bd7701)
(k 0x1195ca0b2d2cca547c59c1d012ec6e8e65d9fa35a22a6a6b310d14b6e291a9a709669a82e52f0b404cb2ecb341dbb49))
(b 82
(k 0x36549101b4a8b296948885dc04bd418ff4101ad76cf364d557888bf5074157a173056ed340ff9510b2f61e82a9a97a48c14168217b054054b4542f5ba8ca2a5799e88b46632d)
(k 0x17b0568cc4344b398a8a8aa8c6f0fd5e8a36e828d5f311bc97888a396891ca57d445714b5512b4dd5067a6b)))
(b 146
(k 0x12f010a0c0676979ee87abd234142637149841d9ab92cccf2f4ad1ceafa090f110b58ca228fa825da0e4cccb545412ee8faf4b52ce0add)
(b 122
(k 0x7eb9ca9334bb4ad1125cd7414a3)
(k 0x73cc4a3415112ccdd066ae52e4194264a0a1fb114168260880d24a756407f32abd9251983419eada33d07305014144555e83a0a326235929e5a49d070c14ba9a649aa5291e65c15ba7b)))))))),
(b 169
(b 82
(b 146
(k 0x11f40e831d4ccab30ccb23e2f4e93eda265a666ec350f0d5ac95a3ec1ba085193abd35526176b96e99717)
(b 132
(k 0x244fb26c3eca35e8fa5aa66609432d374ef2826096a9697a50c74285725e98303)
(k 0x9d79c74c130c40db279976be98660cbd0d45c0a15acb5265d861a52f94349128d033bd4a2e4ab60c5425cd95e97245cc35590b111869f28eaf5033c4e95d8186168caad3338cbd60942e7)))
(b 94
(b 132
(k 0x3055d15677a1a47d1932cd544856bed4adf3c4b126c1be337d972779421df0560835af53336d2b2be12789620d6a3194af234f12c4444d66fae4a13061b2d)
(k 0x4b44e845b642b62edf25d15415f622ec16e84265b1740d297795eab25ed70c23793a978fa4b8972f5163bdbecb073c165a4596a7991f16c8911c8d555032d5bea3))
(b 214
(b 122
(k 0x47c36ce96882e513474a51f73a2b0d22c14ad58a888a5d1f73be43a562b28a9d05768ca5613af34b84fe82e94363f09)
(k 0x267653e50d4748f40cb135c2adce58a126591f2921a588d68ea062ed16609bed101b4b9b236606344bb2947717dbea3))
(b 226
(b 174
(k 0x45e7e8b14d652c5290a545b2c8326c22e4b0ad062d98285a064a5364147921d16bb0ef8e8e96f9e26d9e68183767ebb4db4420d76b99024ba5a588bb2f50536cf19582f52f0537e16a3)
(b 164
(k 0x22e8b35c22dce60a16bb32c8e888c74d57399aa5922c3)
(k 0x12d6940c8b1865193645929344c1819bf411f630c27eab85a226dbecb1474f18b9966ba067788735d030ab45a1a5893681bec45c74ef6890b25d0523503474d94548b51cb41568b37e2e4d946dd)))
(b 58
(b 250
(b 132
(k 0x3561b5d5f4f13bc4454f24af6519de4594281cb4dd099d3d7b2865a79a070914f6a94a1de835e97250a331d)
(k 0x1debd3751658aac459be84a061aadf4162ebb02f60b2d3ce12aea06a31158ba8286a52819466f8a3ba4ad414415f69735482a8e12c3))
(k 0x1565da2cc340ca356422f1f40e826eafa78b44df08b30f024b96278947092124586fc5d7609744b9c7d37d8647878c1503519ae3c4fb48cc137c8b4651d285a32d))
(b 103
(k 0x1f68494679b0c176f98a9a2779693cd112ae3a8b2128b98634517458e951a32df)
(k 0x8b30c61ae4f10fb96a124aaecb10accee5a2f4c32be127cd3cdd11d6885eb7d7647a526b94678a065886fbecf939d8681032d6a8fa2e3a58aba81896c3479c2503618a0c4509464a33a5bf2b)))))))
(b 175
(b 158
(b 132
(k 0x5ec7e82505bb1d40d5524c37d7a579264e8bd275823c5672d)
(k 0x4752d1ed3335d0337c9721225ada1671f96aba819be3d9266ea8c28e823eca396873cb4f60a0bc4dd8ee14971ec2d4f6609ce59cb516375bf17))
(b 164
(b 122
(k 0x1414545b1b28b444d506b4c90645ab42f4874c92a88916359ae97)
(k 0xb6aed5d35c3f14d030ab588066ab35d6b6d3749345c5c6e855ad4d74592a579065892681ca420b2b22e5aa2aaa81a520e7175554140e2a7b))
(b 170
(k 0x19f0943c42576879a2e745d1f35c10f84a8d2967942689ae4cd2923c84896968d6aaa8d66f1)
(b 159
(k 0x34428e22999364a61aa89114ce2e6b8f76d4846b1a28f9665d8f66b91ea8a66878b6a237f24ca58bcb44465223d118b9d23d9ae909431d)
(b 165
(b 182
(k 0xb3458f667afa61d049337c2b28b8eada499bf0916d559be498963db74abaf65999e88a9e2f6b52248b1469f9be45aaccf446da6d8bd37cd130526156c132cb52bc8933cdb444f72d)
(k 0x5eb0c55a229fcb4dd2db29574d711d49d1194a1e8fa4214af349d866f865a8cab30d4153e5b09))
(k 0x424555866e8f6be9513452913b94976a8c742ab1d9d93ac384bccdf4b517))))))
(b 94
(k 0x1bf091ed2d22d033bc4d9172923c25afb3e56a86aba8191e6f9df17088c5d2d7d9d278a8c4349b58a5a8b9deae9bed1)
(b 121
(k 0x20a71be4f340cef45c1ee1add344cd)
(b 103
(k 0xc3669bb0d3a42131f126f68b8ea9191236d9a4588bcb49b37c7b6ebece307ba6a2e96a3af10bb45996588d6252bb25cf625ce94148b2b586f9)
(k 0xe90dcdd3ccf123cef4a5553450310979894a2ecf7d99a71a0a748b933d050f65da2ecb3a44a5d25cb0df22ec45e5a7ca3a3dad51923a7ca229687b8bb2ce923de32b))))))⟩,
⟨(b 163
(b 170
(b 141
(k 0x147154a451a2e60a5254c249d27a5fa2e94c4427b4d52a262fc8f28d1744cf66792e9489eced1f4a5474bd1307b9ea532330512af)
(k 0x1113e50910551942709e215ea32a5bec712d5ea2a22ebd454bf67a52fb0c513d579471f33e466aa0a709136a52925ccf4f612f308fc8e9a4293a7098a8b9f60d7233ee52c1))
(b 146
(b 174
(k 0x37b64bd38ca9062bcd12b9052bcc6d6290e4e946079b5b1de2af33c54a5a22aa97894a6782967987bc4f3294cf519bab501f96a55a258a54839a2aa96793a2a4d1374672754ac1)
(k 0xa390abcb5304d90a6abd2588bbce310f4b55e5e9c69484cd6a5e93a559430f78c5cdd))
(b 194
(b 121
(k 0x2b46735a730944cc5414fb02b47e4d9526531612778b7515548b45489a1e36ce91396dc3e1290cf44adf277a267b1b22d9c68a98a57913414fb43cf717)
(b 141
(k 0x22c445173da7a89a64444f25fb1c7ca569ea2688a1f150892a49b5f9565453d455174fd6309)
(b 156
(k 0x89cf517415230a390a124c9428aa224f5094549957c3c4c843e8e82a328aa67974ae42fb)
(k 0x12b518f678972c716a8482d516f18b8d688a271538c87a567d96a21ef93bc424fb78a0b1744ce18aa848495a08787a2caf518da16a45a2e5092e8ac247b7d97ecf))))
(b 202
(b 82
(k 0x1111116c92e7ea1675a3e23e56d8d11374a387be5194843c61e609b271c5c2c646719ba88a2f13)
(b 66
(k 0x87bc4ef17e4b9d660962799b2f94ec3163e5c9525a8be2d5e23ccd920d174b89c9d2f313ad938d0f58c24146f33c6c684917889bb13)
(b 90
(k 0x28e671738cd931cc12f52331529504dd444ef1e68a9c67798e6c875bc62e2ad11224b5304e33cd6309)
(k 0x19e8585fa94972c4ad28cb58a82bd5a51b3cb151d113c61ef9054ad59e7586dc8d574553b0ad5892e91cccc76084b91267aa45c962ad384a33149d79825cc2b15647919ca53749d2a4a36cc2521))))
(b 210
(b 174
(b 98
(k 0x56bcc8f18a88ad614abf2c4ca7d9726ed443cd1149f021f68887fa32e6a2908b12fcd9344cf2b6726ed94f1)
(b 222
(k 0xfb0b12957ed93c4b9414c72d65295a10ebf2729595eb1328b125d724ebcc374a69c9a217f393747e10f1fafc62ab4dd494b52a4cac1)
(k 0x7d92e799b2a3091ceca92b5e67d9c66389de0582d1079e5f028faae17ed925cb148cf3328f35c9e351)))
(k 0xf34540af799acfb2d51590c445b4a418a8a9f66c98f2988bbd0526c99aa29486cb3e2228d495961e7895733c5b2967899e2af47589ba152629ad826aca62af9))
(b 218
(k 0x62ca4bf44cd138cf1374252e3374a33c6261f6f18ba428b)
(b 158
k0
(b 226
(k 0x4447d94689a5688acb093acbd3c433d917d9c66cafa33cd98888ab3c89364c184c5cdd03661689ca6aa1655fa24d1152e92b47384a726e9f69b)
(k 0x6081e3ecbf67942418de898c12b4c738cfb43c589827d98e44a1e67364871bcddb29e309)))))))))
(b 146
(k 0xf127542f3244a52ac77b041137990cf162a46364f14e9aa112c551abc315e606750b14204af2861e2528b44d0f8aa8de2919c6b5)
(b 170
(k 0x12e50a8d6b0f454e13bcfd1467ea468895e12151ad5e2d710f8aa529ea129d89eb14a3424bf4a5e2f304adf2bf529fa62982146f93f55a508f94553d4252343ccf24688a1efd579e6d9)
(b 194
(b 165
(k 0x1514548a91667a962da0a60c5d0d1c660b4417945bbd5f3293655ad288ae29b9b687c242d5094b851ad59e1ae6b4358321)
(k 0x11662ccd0f8a845c35ae71bc4c136448db6293233654728cbf5053d36d32095cf6b30f48e2a8c85e4a3aca82b6aeb2b465175454784be4d12667481170999c15ae6895e6a9c2ef))
(b 202
(b 161
(k 0x5747895a9abe53b464a33bc1ad8aa9a3274a1e6aa2645c2521)
(k 0x6cc45093050f48ce34a42c5b260c4d213bc2c5b291a2a7596a3d9ae87835a44a335c2b562d92759ef90b532887a2d9e4191a508b638c3e5467791a5098a90ad62af1))
(b 218
(k 0x1bafd3c42fd4a78be41fb29869de1217d9aef13762e8b)
(b 158
k0
(k 0x6c9f6789230d495212fd512a27da42c0879d45e289c246c9d2799e27d83f4ce6eca5f215162bccfd3e4fb84838d625ac34a1364c13acbaaf2949e6a8c244cde26c9c616af12f4e3445f66ec5d176d)))))))),
⟨(b 117
(b 193
(b 190
(k 0x9d3b5054345393af30f34e97a5fbfc2fd4e619be869a3011a28aa22829c21e71d9798ef9)
(b 181
(k 0xff204f15acb53e4b73ec3cdc26ea52bf25f0d)
(b 226
(k 0x202ad2fc0652bb0cf91657913c774597ebd23c2fd329d0ae434654c8ee41adc7fa1a7da062fc8f6f9b6146f32444f2fc61639a2dd16e458f220c6e1e57ea7)
(k 0xbf37c8b364b5434c70f3486822b54130e026c9f28191f3c505404fb1bd7e404ed242fb2fe1b49))))
(b 171
(k 0x1072f49d3a42497e7daf216a9e4793a6c8a774d2c5f9d23b4e923d255e96f3b0994860e6c94e6f98e2de2a116b729ddab5296194b50c67ebd85d8897a0f2bf22cfb618bd52d517498f01)
(b 182
(k 0xf94ecef35d2324e8aa766b96a88bfc9d3c50d2b2949da2dca737c9d2d46f7fa1a78c1c5e91e4ea1a116bd2dca75a8defb1577fa767d85bd2cdf31c4edbe41a9cba0ff45b8529618df31dbb01)
(b 204
(b 169
(k 0xb6bbd1116e6f96d37cad1be41a9cbf089746fa3a41a06dd13d53a6286a8a6f91a8a9a24f4b709506e902fa75166886e5f9be709f6c3)
(b 161
(k 0x9ec54134611999263906868a36fb748b23e869f6b7051aa6654cae6409be4189e9d15a199426f8748dd4d3849d3ed06a7)
(k 0x222a5a1aed3a52317a53a424ea226fbfc4594e779a263a42819be2971147d3b3fd034c9ae78c1ca2a06a4a1a7488fc756d838a743642fb)))
(b 215
(b 39
(k 0x9d34c1ced2fcd908d4594eb50ff53b5c1d283538de6fbcc2fd7a6c8a1274b5839da8887d934b579a643cdd28697e1e56a6bc544ee7a689c25f93b619f61e73d6e87db453b455d301)
(b 169
(k 0x4ebfcfb12597a768e85fa9d152b48b284fb3451dc7aca14f3b2b4bf3eef25d083afa3a5f8bd9da467dba42757e7f9f6c327a489465fa8e86a3aa89f6dd)
(b 161
(k 0x1228f454613e4a7099a6a769484cced4e7dba497a521e54e6f9c27cafcb51be12f5f994b51044f20d329d)
(k 0x16a81a1aed1d20eb156c93a86be49da2a649be3793a5fbfc328bd3a4f27691e29dae4e87cafd25246e9314e10ca9d4c8872756a86c1c0deaba591e133077493a868a72756afb))))
(k 0x3753b3a4fb384bf4a4f1142868ae479d28b0fba5a02d120e809465fb7c434db4193a5a82badd4211e835ea64252e9798f28a97e4c9da6b96a6c942a7))))))
(b 137
(k 0x9d00eda27f274996494eb131cab244a31e247cc93c46520d8e588f91f4992c53a53ab46ca468c9421ff414663e978d940519214913c56220c6f29d194bc914e83ebe4959e681cbd41464ed3c61ab7)
(b 113
(b 147
(k 0x3ed1e7f0c27da74d51e4ed36485027a74663f8f2a3284199423eadc13a90afc6650a9c539f61fc9d909920cafb364c91e5121f69d15d868b)
(k 0x116792dcc90c97d83fcaec94a5aa5fb0c458fe5b93a1158293a6551819e8b19932a32dc519e485284c930df71714664845a35b26794222ccf3c90aed))
(b 125
(k 0x2026545c458fe6c84051292994d92354648af40caa37989244932435013c4833dda23ecf94f503534c920e2e1f650db5055352546483214c976ab41e2a38f91a3799210164bc461215dabf)
(b 141
(b 107
(k 0x3b5ba8b242a73e41f68b484f282c6d3b2425383ed6e8b29cf7a583ecde86ade2a8906f3757e7c88fc1515434fb5ba641174bb18ea116b76e97e5ea2a1b67da1ab714b1be2e8b4494f01)
(k 0x224e12c48198a1f66ac1d3f448ca4a9d26dadcbf11f32a42044ab62e8b28d2170a525f91e53886c84a714924a0237a2cc92fddabd))
(b 157
(k 0x112748f297becb108b448fe7894e06f929434b15c48e2b0d3256ed52fc28c99284c24350128de221ab7112ad28dc25f895a4274a25011035f91674a65f61170d3246f37d0126522bd)
(b 161
(k 0x55a84b133cbf47c16e37b0cdf47ca75086eafd0d4049d4cb14db)
(k 0x4555653932c534529244db11b29d8a55a020c386a828b112d1484a75e82056ea12248f275072fce90a15b8ca688de6494e47862b0ca33860216ec347dd20f2c334545484e13257ebd4cbecd5)))))))),
(b 146
(b 157
(b 114
(k 0x172889e51721a42d05435727bb75293ac0af17a085c95e2685917a4a52ef)
(b 119
(k 0x1228892aad1fc8525cd114b3461688a1e1a26d82bbcf7)
(k 0x52c041b5565694ac132c8c95a6c90742d9ab533d1102acda8ca5dba539c6889013452275888c3487222f741d5213b86a32dd48d1314d86a331142ceb2555a44d194344b82bc4dde4a86675c2d9ab9)))
(b 163
(b 132
(k 0x84af4ab254ef2a4dd0ef809ba21e1239e2283ae436a0e84a529d9d61aa42994cb2752eaf)
(k 0x6d3ad2933c5793a5a90a4a99e3bd7a8886aa2f2947c3c1de5790f0f759ba948dd84a221b49521c9d2bd2916e80a2243a5e2eab075c05115ca526ea12338fe12f014246733cdd5a97acb))
(b 169
(b 127
(k 0x344af044bad524e86748875aa49d2452e8c8dab90793fa32b5)
(b 132
(k 0x274d547d27465112b50542ca5015e2341465ce7587944c914ed0974ae488a76748af758fe66a1229291334eb4ed1f77a32bd)
(k 0x4b9ce75a2644d0921add445393bc579deeb8f9054ec88a329da4ee742e2eab)))
(k 0x293173a5514cd1f85bbccb4450d43cd938d0702763eab4261642d96f3))))
(b 114
(b 156
(k 0x1571503cae4a51d4ab8ab5cbd36d0b33c1e651c3cef55905405ae6d99e613b411e7789d5617c1df222038d9ea122712d9ea426dd25462b882c05ae7d105529d247cbd0f33c8ca9d7b8796d9ae99)
(b 176
(k 0x26429a522ea1e4a5baa4a2eab1e449ce9809e687a8c5714a12385aac85ae4a54b8f24e94267b5c20a5752642ac9056399e0a396a23052f5ceed)
(b 96
(b 208
(k 0xbd42c264ef6cbdcd73a5073e43a5f2809aa5188b9de51aac997bc542465377877d662e909f305)
(k 0x634a34b53923eff3e44e5ef175444562e7f86abfd0b7989084eff4e60b7922a7fa1e9494690882be4ff1564a50551a4e63bde2f61))
(b 86
(k 0xf699454a52bccf06ca64f3779ba9099eed42439d7e369d25282a57f156793ad7)
(k 0x73a84651e57915c84a2677bcc8aa12739dacf036d12f30bc7e1ed79779422fa5aa4845dee77a84ed0ef1fbcc4a5ee898d577a12d90ef3dd46859e684b3c8f59)))))
(b 98
(k 0xbf32cd12b44157e68996f93b4af14a609da639426790e5586b254875c95f0d091539526b95a33ca535d7e5786722a84b5d514a50f254af23d72eb)
(b 82
(b 194
(b 156
(k 0x1d2f9354db4350f3b41855e5c97e27ab54c851d854e60bdc3dcfa5c8ab539aa9986bae5a301)
(b 176
(k 0x1a2f91560d8749e4a3284af689b30102930573af54605f5ec15a2ed)
(k 0x11aa334515334a130441682899fe2fc5597a67a8eb2470a77b9de7c8bd3fd0b304d72bd1141ccf455013e4f71385661ef710f6ca4e85bbc8cbe45662e539a2359ae7cc169297)))
(b 202
(b 156
(k 0x3361ef7117579df0b344ad2fc68a2a569b289be43bda2539825697f01)
(k 0x1ef173ccef1de1589d5f877b64cf5191c609e6339de7c9a2830dd79a0e88a02418dd3dccf4562e1cf153ccd9445f22f57921eb8d25594a5de97))
(k 0x244bf274ad3e4dd344446427681a30791d25de242ed7f8f709d057ca5c5ea2a7ca4688c347b9f27fa1a8ba3e829ae689daeb)))
(b 74
(b 202
(k 0x33e0e88a16ef424569b279982830cf455467984262ab96b86cbbcf32e4cf76891be4e93b53b524d965a5c28c976598276887a1253a424ca8d7a17aa31850f33c8f29cd73b57eeb)
(k 0x8f9da6723c8f9217694ab2c3429b1ab2a12a885ebfd0d51a5c455968f9ae76bac76a1a196a88fc8f265d64b85391c8d31cbf0cf4150d5a88fc15494357ab0a5c5ea4284a2a53bad472d))
(b 156
(k 0x9e8fc8f28c28d12909ae6d9f40cb3d555157b9c66b9d26da640b982d5e02749b6d1)
(k 0xcd60a1c51942829b26091c1f2fc3bcf943ac2272875862ea882133933d0eb52f5615182e6028a97e57a1d7968a5c3b6b247839e7ebd405465f85c4aeb92f4bf28caf68a130d)))))))⟩⟩⟩,
⟨⟨(b 132
(b 161
(b 82
(k 0x151435bac529c9d32c869423f848b14a18099641d3ab911e85a1e44816e82c580a223aa1a489960db514e9f6bb2824ea02132c5479020c53cd2596af)
(k 0x1369dc058a892ccb90b9259825994e57c1c1ad5e6498245972cf2926e856808a0b14965399212d0d2bc8929ca14d836a9d1f43cfb434cb45aec066795a4d6204b60c599abc96b1))
(b 165
(k 0x13345ba582a715174a02bb2cccb434266cf8392a44a3e3e956af04cdce4b32956298b4c1d0d12db6ccccb4599216983ba50d1d286cccf6bd)
(k 0xbba8c1cd748c2a2bb39e4e99a2249ce99691105457b3b74a52bb2c4a135caf30499a9e50ae45a68e4da4aa084c9d25199a56c53860f01)))
(b 192
(b 173
(b 90
(k 0x52e8eb528d4130447aaab5ada808a5c065618553d2d155b5672f4539e25edd682bb)
(k 0x51acc16d76519ce5e96a753249b04cdce5aa4a399ec9b5da84538a09065b26d7651816cf76d28dce157a58e6bb26ce74c966c5))
(b 169
(b 117
(k 0x6044ba0a2a97ad292aa2ef5b54f16753874d1493bce9673a5eb6d243ce96998b9a2e2297a5b53173a5a672b)
(k 0xab39c779e652d4d2b074b148b294c928e9693d244cd5693bc459dce8caa687893a66c5659af2d))
(k 0x22a739466b813b5373d05494bd155d89d2eca72bd2587bcc2cdae5d9b22ae67c946296a6c9d299916bb8aa3ef90a2aedd216b492f64e958a4c54e74654b79a66fb)))
(b 212
(b 82
(b 153
(k 0x13b3bcf13e4f320e79a66c1a570f3ed050f15d93a3f9257ca0ad7)
(k 0xdd2b4a1658df013cd114cd1f2ec3f9f297a0aac8ad4ed412ecdd4ad5980896b2d497d94143cfb28c3735c7f83a640fbacc1d0b445766ca1e35cfe82a326a86ea7))
(b 58
(k 0xcb1bc6295a648da589ba1acbd37576991ae5e86bc64f323cfb32de2829bab3041d5eb32c5ae5199e628a0bccf9415013ed76e7)
(k 0xc5aca8ca702ee82832c5662ecb128d0523cab7399680db4539622991e4c89787cb1aaa1e6585ea8cb31bd59414f929e4a6b32441eda85a0a879f65d839aee02405556591e15a5dbce4a9b)))
(b 102
(b 90
(k 0x112bd39cb332cf32023ccfb3c5c2274bd3c61eb51337997a8682987c6b568a5a74ef51cf1a09f2bb)
(b 153
(k 0x7ca1ebaad2ad5645661a5d9b31f0d7289765ea02203833eeb333)
(k 0x3851f35c266c56587cccd77151e6a39c2928f354cef3ee6647cbb224e11fc96879ae2b4371fcbd079cad765ea0e5898b593da64869f68a9b283a1e1e3072b4e942d053e5aeb3)))
(b 82
(b 252
(k 0x4b5332646d534d751d1f0a721916e110faca9add232caab425f47809f683a0a539ce52d114cd2d87a3e7f0a7779f6809e688a2a0b570a02a739d114566741)
(b 242
(k 0x2570f0f3a4b84267016293acb21edd2ed1f1deb4a927da0e86a9aad10da6a3e0f995d7ce799880d25078792b2eccb47df63c4f970d6479a0e80ab2739e2869f68a883d2d153c4a73be6741)
(k 0x1f6bb53d2cdd1c27d9ce86d652d)))
(k 0x1752594f41494c915e258bb6ea4a9b0d939d560f179d64dd59843df759505473756a256fb41d471f680ccd0f47c4b1114ccfb4ec66aa896a3d05768b)))))),
(b 146
(b 117
(k 0xd651a027faf5070e5088a295a0af342415f3f80a3aa49ca86a229a947828af28dfee9)
(b 103
(k 0x1dad13fcf30917693a8c906a39526aa8ccd)
(k 0x3fc2755e5e9727f8a99c6ed087a8d3af7111394caff3365a6d40474851bdca94e8f24295e8a92a8882fa757272c1c47616829da5ea5a86a1288a0e7f84ea54af09ea7515b180fceeaaa37b9ca89)))
(b 151
(b 99
(k 0x206788cd551127894a589067d494518f23290694a0e449763fa643696a9391e83819994a33c55530417ea64790623ca5761f6b547d2952a2c94946868fe8ca0a146831fd0f5351978a4ad1)
(b 159
(k 0x2da2c7d1e4b11965aa8d592145aa428aa1abb1654561a2251641ab45057635c7f3ee1a79a32d1)
(b 109
(k 0x232fb0fb3e94a2a9a2a30798f94aad03ac44e98a836994e94c9a2bb)
(k 0xfe8ab54232898a9f6acab445a664a4896ca4a74a1abb14652844ab4a32d5f611f55a2cad6ca1e20ed1264a3105769d283aaa949f20cb417da2d76bd))))
(b 141
(b 117
(k 0x22511404af2549d2acf336c4255e83a225ea0a7ca2ae9)
(b 110
(k 0x4452a519e4d51aa919427f244ad13d1ac660ccbe9493d2d8fe9d)
(b 89
(k 0x253574c5592a46faabdced414405157b9da83a0b4720a79c7479056ceca97ba0e799db111168495a6d9ee5492a23f0345556fb)
(k 0x4f44467a7d9da7d09d3fa6427a9d5aa2c4e89d3ec6f10d564c942548f235891bdd5f1f2b436d9a4a80d73d45ad5034a4ad4e845bed7b07))))
(b 121
(b 99
(k 0x98bdd2b414f93cc82880a2d074150974c74415d2d71768fa423e9324052711f5ea9516fb)
(k 0x36c0cd2a358fe52ba4ab2e4f72f42547f7494a3296a1b441902249563b8c62fab45b1fc85334915ebecd7))
(b 161
(b 90
(k 0x13d3c9f6a508491a65854f223a79529f6b527451aac474f23a87920de27d9b655a0a44819bec8d1ad3abb)
(b 132
(k 0xb57899a5d924db078a8ef65d91a9d214af03cad5e26a9766690a1acb1066832ed3b4f051a0d074e96a4495e2024eae5761767935ca32d4af14dada7b11789d4ab0af5c9aaa1)
(b 76
(k 0x334852443595e809d2bb)
(k 0x3aaecd5334911fc20d3a5794a234a532cd58a9843fa5623ab15186e56878abca53ec8eaed052e50627ef136d2f4ad19354b12e50553cf30928420d5e6a817d467920d3a3f94299))))
(b 101
(k 0x12ad51e4af474d710e0feb922cad244852a4cb8a9ae254d53348716c8535c912a4ad86865aab094f5150d53c9bc3ca2e3af1)
(b 171
(b 86
(k 0xa535ab4b904325a3a199c66baa4871f6809e247a4a6b9d2bb01c8ca337da223c9a29290e6ba74225e21e30d444fb404e95e9c66b8cd8cce935d254e91ea3)
(k 0xf15d96c7f0d1358f23fa125693a7ccac1a233379f31110978a4b1d0d1789725693a48b5c749124e874bb6568191e1e2bd274e9a389d6b95688a3aa3))
(k 0x4e97676c04f903e37a2a298fa147474251d35c6e354a93f8848cd5a28c75334892d44914d3cb5da2f1))))))))⟩,
⟨(b 102
(b 176
(k 0x40c4b184c709c3b115678da7894c4707387c472cb031d867c84e7968a51b41b466cf299fc199ca0fa69508a64559e5f)
(b 66
(k 0x22478a2a30844b64f111236b9515066cf3ea3c2711c8a8274dae53e9ce549425f)
(k 0x47c3f13a5f1ee0fa1f19e3c94c6d1851e3894213a610da3e94a3092d678ec3ed9e4e94a533b91f0f73ea2aa10fb8ab3cbf311fc274fa5e87d6c8fe154613a4d939c5f1fd9e4291a47)))
(b 137
(b 131
(b 153
(k 0x662aafd525690a4884c57e571a4fb4e9563f94c2fdf281a2b3d28481a6686a2a92c5c3ee2a34a4a8f)
(b 76
(k 0xdd464fb5652922a8f41457ba43c65e7da743c5524788495c8f4e8ea5887e42972bf)
(k 0x79c94f12bd47564ef1d5233ec15a5f428862d8aa3ac54275e67d874c650b3bcfb8483abec89214b92be2a610574896a47a0a429f61218b95c7711d3a7d)))
(b 151
(k 0x11f41cf141417e6f16d3a429573720f2510b1529417ef1244fa1dd3a558274de7d14c3f2b4da83962af)
(k 0x45cb902bc15721a5e2a12942663e368fa3a90a0daaf4dc851e5155c814cf2832e50b528af18e17eaf37a122da6e9d285e2f3)))
(b 107
(b 151
(k 0x17c44d1e368960f8f7234af3b88ac5d2922d3d2fcc43ee3e48a528b962471fc39cfe8b91f0d07d8f88ea88c28ba529b9298a95e5b1b24e91e34a1a7391a11e309b4e97b87dca62a6f)
(b 131
(k 0x379eedd40cdb2bd0d414d93e4929eee7455093b47ba127391e85bbc459ce37a524855e117294362afb)
(b 141
(k 0x65a3bdd1522a948defb0f74787e0f8ee3f8155ee6aca4deef1111b5ee76a1a82a2e77a067db74298fe238589fd293791eaf)
(k 0x82b9ca53bc478de8f9f61199b91b1f295136e87493a6f23d5ef34544a4af79a2e479ce86a0aa1))))
(b 157
(k 0xa5235110f75094a46bbc850997991a5290a86847a350d5cb74fb03ca95f650a22cf046a84994790a5a99e5894ae5)
(b 97
(k 0xa11627ca0e7d9ded945483434bd0ca7ba52928378ca9d434a136a2ae50fb41a1a3dd111b4a5097b75f636b6db20837fa06839ee4924420dee578defb08f948ca869b5cb17)
(k 0x3ed52cf354b936c2f622799de7295ee709b9b53a2225b20d0d579f4a10f1799ee8a9f6c7094bccf10dae54e952778ef454dd41d427d8fb3c4a147d114b4c741d5e6f)))))),
⟨(b 102
(b 146
(k 0x23681bc4f73fc48d1362976f327a788bf7ba8a769de799430f0876e89e3f94301)
(b 125
(k 0x142d53bced3cd3b22281ada8e8328cd232861af1404831567b9428f8fa418909f553465bafb)
(b 132
(k 0x11b2f4ed444f7224f911288a3a4dc042331d11d6235936f3)
(b 97
(k 0x4e9dc8713c471ac912d4c504f198ee4888e5a8aa628e47f10e279ba419ee358fe6288e4b21a23a7a27)
(k 0x62bccb52aca107798850d361a358f341c84406468988e1d3012d45535c5943c89979ba11c3320e4248c9d11c6b20cdd2b67a7d)))))
(b 108
(b 86
(k 0x3714c9d484a1136c74f491)
(k 0x4ec1323c19676358ee679429907d995324e91e5305fa65237ca1e44e02509e243d337dc743cd327d922a99e23e93a3c4fb47a0263881a9a4f50c343e93a689426387d9dc8f0fc4f09cbf1fd3233))
(b 120
(k 0xb191976950f2419ba37c832c4551bdee7f8fe9921e7fa367d9e63e80a9067d1be029d1be0872d4e47548cf343cc28f92246d0f35cf34e887c44e93cd7621e798ccc71d4c52ece94b4f28f)
(b 98
(b 84
(k 0xf13ee1a80a1ed12449d1fe80b7c2a98a3c8da3e4ff3ddaa4883cc3cfb4053a6f)
(k 0xf36faecfb44cc7354d106d3149e379ba6a9f606d86becf73152968a3279024c3cfb3788643cf3405a29d099ba602769ae7d9a28da1e91))
(k 0x3cc870b69d364fb1b48501b49ebb355322d942628d5344953f91116cd11fca68fe2dbfcd54eac491))))),
k0⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x100000000c0100100002000000400000000000000000000, 0x40000000000000000010000044004004104d2090410010400800000000000000000000) ∧
ClosedState 279 (0x10000002040100100080000000000000000000000000000, 0x40000000000000000000000004004004904d2090410000000000000000000000000000)) ∧
(ClosedState 279 (0xc0100100000010000000000000000000000000, 0x40000000000000000004004104045004104d0010410000000000000000000000000000) ∧
ClosedState 279 (0x10000000040102100000000000000000000000000000000, 0x40000000000000000000000004004004104d0010450010400000000000000000000000))) ∧
((ClosedState 279 (0xc0100100000000400000000000000000000000, 0x40000000000000000000100104004004104d0010450010000000000000000000000000) ∧
ClosedState 279 (0x40100102000000000000000000000000000000, 0x40000000000000000000000104004004904d2090410010400000000000000000000000)) ∧
(ClosedState 279 (0x4000000000c0100100000010000000000000000000000000, 0x40000000000000000000000104004004104d0010410000000000000000000000000000) ∧
(ClosedState 279 (0x2040100100000000400000000000000000000000, 0x40000000000000000000100104004004904d2010410010000000000000000000000000) ∧
ClosedState 279 (0x100000000c0100100080000000400000000000000000000, 0x40000000000000000000000004004004104d2092412010400000000000000000000000))))) ∧
(((ClosedState 279 (0x40102100000000000000000000000000000000, 0x40000000000000000000000104004004104d0010410010400000000000000000000000) ∧
ClosedState 279 (0x2040100100000010000000000000000000000000, 0x40000000000000000004004104004004904d0010410000000000000000000000000000)) ∧
(ClosedState 279 (0x10000002040100102000000000000000000000000000000, 0x40000000000000000000000004004004904d2090490000000000000000000000000000) ∧
ClosedState 279 (0x100000040000c0100100000000400000000000000000000000, 0x40000000000000000000000104004004104d0010410010000000000000000000000000))) ∧
((ClosedState 279 (0x100040000000c0100100000000400000000000000000000000, 0x40000000000000000000000104045004104d0010410010000000000000000000000000) ∧
ClosedState 279 (0xc0100100040000400000000000000000000000, 0x40000000000000000000100104004004104d0010410010000000000000000000000000)) ∧
(ClosedState 279 (0x40000c0100100000010000000000000000000000000, 0x40000000000000000004004104005004104d0010410000000000000000000000000000) ∧
(ClosedState 279 (0x10000000002040102100000000400000000000000000000000, 0x40000000000000000000000104004004904d0010410010000000000000000000000000) ∧
ClosedState 279 (0x140000000c0100100002000000400000000000000000000, 0x40000000000000000000000004004004104d2090410010400000000000000000000000)))))) :=
⟨⟨⟨⟨(b 215
(b 50
(b 102
(k 0x3f96a9935c5e942d120c0d26d1557a3ed8a6aa9c1ef0f5e96adf21a7d8f25aa02c7)
(b 120
(k 0x374de21ef7314f2568aa8f0a76c98a6f98e8d18a56879b14fb3c9929917a6b956910d1799ae78a02378d7879f69d)
(b 108
(k 0x314c2491b4fb1dac71da8ea9c9d2448093a879b21998a48a1a7da64a6a3a9d91e7d922d1)
(k 0xc332462a9a7da5226d0d3ed4d405a27906d689867d88694a744c9626891e91037c05aa6193a534ed2acc32661a47858b449935c8f29d0f8e8c56f832962d12ac9930d927f))))
(b 61
(b 177
(k 0x7dc349d3a5012d4535f72137c910fb86d4c15abb9d92251a52ef14e37a2a24a5a1d2bb33d53244b51253213abb6f942ff11b071b26a8da5197e254cf304d52fc6619e99254929c93a5084eb05bef7)
(b 132
(k 0x2472541cbf4ec41d7e47a1af317e4ebdc2498a47bec355ee8893b01)
(b 137
(k 0xbf53aecb71fcad28d4717ef12d50713f7c9fe83b5491)
(b 117
(k 0x1154ed3348cef3a51f3c50b3044cd32b3a2afb13a5e9d2a3a7f010a73891a4e9223692331532f3)
(k 0xc553b6447bec9148cc12744c94683a366f9e66098f1f06f8a9e27d93a315be3647f1b5231e4ad2747f9e67d87f1dd7e4eb1532c3)))))
(b 39
(b 120
(k 0x23c479da5da1e5596a6b9849d024b751e559226f079a0d0f2ad765a97adf07910d1e58b441e4313ecb52b51e2a8da62a9c809f687a0e9196a156f76c9721b4b9104bd5d8f33ed8a99)
(b 165
(k 0x612b48f3149d2ec5b91e4e9566f0daa709d629b65d96a3297a99032ab48f86a02d1)
(b 113
(k 0x11e3095a489bf1528cc52745b922769aa94946990ad28cc6a7)
(b 126
(k 0x4c9ab0143cc52aca524444932d91be80a0e122b11c4ab1dd329d)
(b 48
(k 0x6927aecd51b423576629823c9321766d43ca3869940a353a24992846d92b64911422ed366f96e53906354bb315324895c37c4f5d9e26c9a26a95a3f8f2314792b47f245728f)
(b 230
(b 176
(k 0x11d3b429b5378a0f0f)
(b 92
(k 0xc2b7af96c1bd6e3f95b3b1075c93a7498a6cca491)
(k 0x5da644d946e9202999d2388822da74a713b5da1e1846f29dd25684bd32ff133231326fc3d3a4550f4044cbfdb37904cdfe994e9b28a8c26f94e68a761326d1fc9137e0257)))
(b 35
(b 243
(k 0x304d13cc6a977013c4c51295da1e51ba40c2b72d8f22e4fe56a3c79a0e74a021e66941e1e9d)
(k 0x3650f3dcff3140deb74793a2650f3a4d91329d36876bfd073cd0f3c4ff5f053ba5fe4ea0641cf386d34132b74795a538f93fcf76ccec3153a309d26c863539a2a3))
(k 0xde5cb544cb1423d47404b6bb2b4198de2da7491))))))))
(b 120
(b 123
(k 0x38c1cfb3083cc1cfb4cb0cc729ca314ed1)
(b 99
(k 0x132799fe909a237aeca99fe90a1ed736cb5)
(b 117
(k 0x3a37c54ab14cd12449509547b7c3c92a41a9c1e491104555e9e64a80dd2a5c9d307104ca99)
(k 0x40dda519866b92a3a4952d532d90c263956488925abc4439561ee554c9064892afb047af4f25c92203a794692a1e4dd48cdb0f))))
(b 92
(k 0x24aecc5049569763096e184b73b2742ed8a4e9a21e4c52d4b72918a379a2910b72b45b3b94e639a2fb)
(b 176
(k 0x1e6789b49d0f360e669130c878f1768789e6b12b4f96896a63d346796e5598a5d93afb)
(b 64
(k 0xc23ca47013144ea76569926890e4a936490df4e96c56a76879da1629929cdf5d8a7275a26d0b174a1e5a95a6b8b16898a910de5d94e1b69d31532639a2fb)
(b 232
(b 99
(k 0x80aedbea30ac992b127a52419ba1f90e992527f9f6a69bcad25280946d1)
(k 0x9d95a6d16cfb083a653d37d7687851cf5a2491362d96e569012647929d461bd22194997dba45d922309462ecfb244a34c8bb5395ad90615b9465694eb5))
(k 0x43ca31945b30c48946b5314132bb5196e0995d92522e904ca8cb73b9a20deb127a74a7)))))))))
(b 226
(b 61
(b 132
(k 0x3cd234ccbf4551b06f9960ef73c4fb23a5197ea98a9b3df70d09d858da266f336c9b51c89628c52f4db51def01)
(b 137
(k 0x123364d50d53f97e993c46ab1d070fe5187faed7ea72441fd723686ccec9128c6d88a3e2357ee7)
(b 122
(k 0x1f6c52ec5f87db155a94879bfcf71b5071b662bed291b81db14fe990fedf)
(k 0x31c8f37c28cb6a7274c10bf539be639f61e70d364a73a5471f1d25f9b2608e9808bf3fd2928dbe2fd333cd29405478a9f61fee94ecdb4a4fb47c489b662bcd3213a4aa3edb1b4712f5013edcebb))))
(b 50
(b 132
(k 0xf3435234551339c8a93a8697ef93dc2d3293b64a11ec52149d244a3998f186c1c11d8a236db3cf1e9689b64c04519625091e4da9afb)
(b 122
(k 0x3ec3714c7f0ad1b8473fab2994a4df)
(k 0x473fa8ca70868dd8a4e886b1cf32fd466c9d2649f71f0749b55a5184db244729cfe48873bccf1274e95fb5c789226c9aa869f641d03434fb5689491d5944d4d374e9435233ed46ed)))
(b 132
(b 169
(k 0x26d870746c326929da0ef30b9739f64eb6cbd09b2491e5694689)
(k 0x274f1091c2d024ebe4ed23cbf3dc99bec7d85b4ed1d3ec79274c911e66276df3b64aa6c1c3cc9b28de256a3a9791e7c899ab48f7d97f0d))
(b 104
(k 0xda6c9d247841e52e92daec5a98a7f11f419daad10b7496a7ba0640a8c1e71f7fa16769e27b83316e06bf)
(b 97
(b 120
(k 0x2666bbccb52f4ab314f7)
(k 0x3295cbd33cdb23c1735f36de73307f628da569b24eb0cab0fe5693a48946d706d4e8929991e9d8f76cc7c2dd1e51ca4122b18096a6ca1aed04eb6d29618a9a0ec3998d98f9dafb))
(b 146
(k 0x1d29b2ad291fced1ce6296a9497e4042f5da8cc3)
(b 153
(k 0x869471f2fd4723cdb1e68aa0240529838a7bccdb41e3e7daec20e8d44a368197e2470d46d56ed09a4697e5c91e11e5b5588d2ac8f3093644836a749126ca6d7)
(k 0xf3083519560b73d47936bb2851b0c54d94a50956c32768d9e6ed2d45b95a5197ed7091679ae47a524d97e61824ae4ab3a4fb4cd292fd7653))))))))
(b 237
(b 61
(b 187
(k 0xbb1465d9f687982a71b2629e66da643151979a1e7db443057e7497a6a976df0a38ca367db1c3ce1a4792a6d9fe8da228c9b2e7)
(b 117
(k 0x10b3fd333e523266fb274ef3c41bf4f99c048589dc2cb9a7862c2e7ef313380a96779ae789e609d9ea54f335cb973c44265f68a9826b92204d4cb1602e9)
(b 177
(k 0x194f32349d2d51b0df77a42a5a3679aac9da42a59e6f70d57f9ee799e31112153d2358a26e9)
(k 0x37adcbf21491274222999d98a79a46809017893a7db0ce728c859f67ba228c8db4348f275e6314f746c9d44602d113b42a2616af940cff6a922172ff53d193e42148d9dc450d739214448d2ade2d7))))
(b 170
(k 0x2d45093a94a66f1314c31566a9225698630d8b3b0f25195a6a93a28d8b1f)
(b 210
(k 0x39dae94a3e769e7113ec4e9827d8ab445213a5eea9c3c18b1f799da46cab314f343de30d)
(b 186
(k 0x6bbe4f32ad0d3ec40692e90f98c9d2869e218b3b8091f7db0c292d7799f6779d30f)
(b 202
(k 0x274999de3749d2b5e690c2c833a5131ce61a2a332c0c45232858d3bd693cd2187bdc20d5a68946239d261be44ee227ca3677819ab4a39884eac4de2fcad4198635513275bf01)
(k 0x17d3dd654450d3e407f4db1499132ad2758628ced4a5bf5544cef))))))
(b 210
(k 0x495030e76b977113a5234651f22a8fbfcd109dc44ff4c8e779a2a689e30f11d689869296a6bc1c87a4683a9663a8e8a9d2819f30d)
(b 192
(k 0xc580c749d101689fd0306fa59b663adc819328ea2a6f8fe6898ea30bb28c091b8762d8de3f9a2a70375d936619224e94b31d6e8f)
(b 201
(k 0x1333cd119eaec8f58c8906ca25657c9de559e67882aef33d7fa9ed715a222d92ed32478c2379bec30ef9e9be8da0e79a2b0f18a479ee3146d236026f9f2d1)
(k 0x39d0f35cdf0474ea0274a1a879be98a3a0e991a8f3d37d1d04f4c9a2539bf0f40f2aa318e47844d6ee728cad454a76b91d3cd45595a255c64c3))))))),
(b 82
(b 101
(b 93
(k 0x17a954e45ebbcd521ce312139e0a789aa8ca66dd)
(b 117
(k 0xdf10f252dcef3747390e3c8f16e8db0d14e639c66e9de959cf01)
(b 114
(k 0x3cbccc9374e7486325705b738f21fc5b6a9c28103c9bdaa63a1e6e9e26488c96c7f739c28f20a184f11258e678d713cdd6a8464f24f0dcd70c7a695e6b9fcdd739c30d)
(b 126
(k 0x1bee1374934acbd3bcd506ec350130932579ee7789b2bcef739fc21ae72d5014655e202c72f4e33cd336e9b4292f1869c27ba326ea0279)
(k 0x12d86a06e735ce1099c1de263a0a20ef14e50524dc26e9ae7929a99a06a0a4a1bd455042bedaa2c9479c650523c232dd68a0e4c89b73c34fed5)))))
(b 146
(b 120
(b 200
(k 0xbd9da5ea3aa68c9ce78c04f7044c5d4e4d9e25ec14dd)
(k 0x9b29c82c45032bcdd0959da22579ba1ce954452b375e238ca73760b7b14a5f14e244bb88a326695e112a7304e72d4afa38876e9d412a89539224c96a439561e49b6e95f23))
(b 129
(k 0x51c44d4eef13c5f0e9465e6dd1235aaaa88c0c2d53e5794f074e4898c22fa722da4626c9f4889e0e2493a4b5194752ac4f17cf209f0b90f594e44f0539e42e4d89e77d049db74e701)
(b 117
(k 0x123719e26ea6c3be02359ba9f074b3e7612b013a4ef70a9d29)
(k 0x112a721c2569cb84cf4a54e79444dd2bc26c922d882a466d4e4739d8ea0734db1e3294871a1cef4e5c2c912607570cacef4e5927884960ae3465ba91))))
(b 126
(b 200
(b 169
(k 0x78a32b6b1d4b4bcc33444169688a324ed1963986898c7445a32d2226a9e28cac679a4f3d)
(k 0x27b1909da32c7969e606e7f5d4d1a6c356d30d133bc2bdaa5ea22938d150431d5e68c35e224d152be330704658f113749b21e5a2825fa331143487a698705))
(b 79
(k 0x2be1b473cc8ba1a79adaa6cac31e4e8ba6679b748a96a799ee80bbc225e25da5e828a6ab4af2c49b27dcf11)
(b 189
(k 0x86cad4d49d175b53d097b35e686a2edd1fe8096eef)
(b 57
(b 233
(k 0x4490f2b4f4d139c39cf16793271c44c70f18ba1aaf082d2cf1719ce11f0d2bc9963b744057aef)
(b 222
(k 0x24f011f487bdcf143505202d11e2e746426de2829ee8c9dec710573a969e9e677a665fa0213652b1e3311)
(k 0x24e6b4ccace72bcc75b54d4f51722e79b7480a32ef13f829e295896c15ce10596a9ac78c9df11)))
(k 0x9dabce143cf74153349d1917a4c95e7198e73cac80a32ef21add2fc0b578b1c793f8b64897f11)))))
(b 131
(b 120
(k 0x81a9d314356314e988b686cac83037bfd9a7383aa9e0a83a1ad721c225e297922568f25ae1e282953dcbd41d0f133868b6f1738bb1e4a72449982c4483a0a283113c478c34d1a694f39)
(b 176
(k 0x73bc4d51fc9111178835bc53e4ca0a5291e11ef149b44122933c6223c5391d449579aead044bc55e3ca566b91120547125ceb7)
(b 155
(k 0xb71e442d5e83aecaca16918fe5b8f20aad73bd2b7fb345696e3f92305)
(b 190
(k 0x7927d6d1fc932dc1b51e488fe68a0a3c9bcad19a5d9225696e83)
(k 0x1e5e25b48c912b5051aa42a46488f29d88939c915b82f96a4fc0cf3444ff23d076695b330f2ac9265a853b34912465da9a8f204b656a623354d2dc812450741)))))
(b 121
(b 120
(k 0x136e321d035544667a7ba0b3910ad7099828dedd)
(b 108
(k 0xa6b74ef24477a0d590dd35e0a85a3273c34e1)
(k 0x7fa3a72a727c8c9ce68a44850a77084fb74954e5d286936bb04a9cc874949b202dd859c29c9ee1629541c9f29c9b1244f5baf38c842d32b129c9b1d5d2cd)))
(b 161
(b 76
(b 135
(k 0x80a642034952a564c9ee9fa1a490995b93e589de5f095a260292a1a46501435bb2313d80a9b39)
(k 0xb7414bf19a8ca72529c2792bc9123e4d9a25ba0a9d97e48b746e8929c90a85aec464e36e9c25b8b14651f295ae5d95f23))
(b 86
(k 0x85538beb731c6d1d4e324453a72e10a697f11718eabb14e11353cf67285a225f8becd)
(k 0xa7344bb244e1414b72fcad434334b7192025396e499564d95ad51276693911d4e8c95a8688ca9cad6393216e9927c8c88e95a72a76a94a79)))
(k 0x24cec87c8547344d731d190af2b4dd4e5075e98e6bb9c719ba6a8f23f9ce539a210d73b755a5a97e535313447f0eabf354e3405ae5b98e16cad35c792443a5ae63a22b73446b94e4da7256afd0705)))))))
(b 94
(b 146
(b 132
(k 0x10524a32c714a6695e83a14e1107669c2a90af3590e6ea4466942730cf789e6889ee829d2224f12960279)
(b 114
(k 0x3bd113746f13d89a466e94257107778f24a95e8f)
(b 126
(k 0x1131118090e8c96b3d4e443863bc51142dba95c5ce122239ca488ab23ca82359c29486d294f13ddba8f)
(k 0x16cc114d82a52739828c8aca1c793bdc2a9252bc91e2b857c2e4a079789253948c20f472be7b1323edd2d82fa54ef4a52321d39374e6cd))))
(b 170
(b 176
(k 0x3c64288a0b6523d1531ce1)
(k 0x133504bf0bf9eaf2b29bc6a8b66097e2fd9e50a0a56db40e199bbde69da4e6095a8299e5a83de52ef21cd7414af5fd642fd9e99a3e43a0260cc488aca9591e91941594af3584058f472bd0ec9))
(b 114
(b 176
(k 0x679fc35e42469ce56d946bc5c5f3743c62aac9ba4695e8f)
(k 0x4f48f11720dae6ec1531234264f24695e58829bbd062f8a535c794ad654ed113751f2c4af37bcc2fe2a409ce2f9425786f39ca11e4af47b3c1d6221255e465bac9))
(b 98
(b 92
(k 0x21a8d16ca11bca931c5346bc88de6eadac9)
(k 0x534ad2fca706f3f95a5f992324ff0af379fc33d5e35ab473afeca3f37454886b34af3f9014345d1ad5a10e834357e6e94c1ba73494e93799e5397e41a6329))
(b 194
(b 126
(k 0x13910d0b9a2af13350a1c8994a57847cad114355a7f8572bccf68a526b)
(k 0x101989aca11bc1fc6b68ab28c9c23c92239952668570d127565154359a20aa739d0d54a52304a133d11047b3de282c35a25b))
(b 202
(b 66
(k 0x5fc2d070d190912299de7090a559aec11ba9cb251105ac1d9a68a1e7497e1df412fd113a5eecf119548779551144caf0b18c8ea939e415d6237b759a70992374ef23283c05aaf3)
(k 0x344bf42d0124441da2489aacf0858ca1e709226abcc41d5e7985fce449889bac9))
(k 0x17f110b56e90637a225f91e63c14ff0a55fa3263922709a26abcc79a0e88b2419f15569ce6497e78867abd07689c30d)))))))
(b 114
k0
(b 100
(b 146
(b 144
(k 0x20a8923ca53c466a6cbb17c6b23e5d9e273)
(k 0x65418c621c6523d11648d60f96a176951762fc448739d641cd2b4a8b66487317c831d47933e2220c5b5788f16d3d3590177d042d92a398d6578f12f46b33e561e2cd1d622d1))
(b 122
(k 0x192d5254c12a471cacbd44454b5caf)
(b 98
(k 0x4958d15a0b95ea88fc6b21cdd0d6176cf1fcc9578c6d05ae439ba530799ccde6ea0235a62419932915e358b64383aacca16e9928f)
(k 0x731928091e18277ba423d665d9e6809a28308fa0a0e999de57b267a5aa1a5b4944451e589e686a5a202ad16c2ecb668a0c8f9e9ac4055e439df03))))
(b 122
(b 109
(k 0xbb24478a0eb34ecd746479)
(b 149
(k 0x4d9fc4ca44a508a4c9066493630afc748e62b9ee113493c4a53cd0f3dd7e0e65fc152b294295baf71fc41512398ff0792a66b3)
(k 0x192689aa890a13544ad1315839ee55a4e5abc51135c0bf46a9292c14a5465662845163280a4af34b52111579a4ab2c35aa14a5dba5826f992dd)))
(b 98
(k 0x3742b13c430436fafc325627f086a9ac91bc63234f7298b31bc7f434bf3264b6516c2d9926ea265fa4a1ba4f1b44344ca92845b6f8de8f)
(b 146
(k 0x6ea94a948c6ea847509cb448f599520aed149513398d6a708f5a9c6579428ba0e2a54947ca141ce62f99e1e2a92bc6d1422995e8933d06bf)
(k 0x43496b118c7320c5b0d123cbb404b62846b2bd7e1ad620b1719527895e6b0a14796d933d20303))))))))⟩,
⟨(b 182
(b 144
(b 169
(k 0x276025a5c5f55db582789963055d5a9aa8b157958fda4a331d029516ab22582789aa157273f5334442257288cac9d92a7d9573f5db7cdb)
(b 165
(b 146
(k 0x5791213b27224a555b0443556998c6bd08fd268286a569f8c6257276146399aec2666524d9e13a655d9321cd56b5)
(k 0x5e96a67a964ea66569266596613386956bd274514e255a666094ab5b6a2c16b6d73a2a689622d4b153c960be60aac73ad5152cd16648990bb86b9ccb36cb12bd19454f72d))
(k 0x73af49996a45cb4ab574b3295194441570d73a5669839eaeed2ad1b4ed2b4650f4465a2ee3a0a32adce8cc35bef113b43d1d5daba4355d739b6fd)))
(b 194
(b 169
(b 132
(k 0x13b1d49d2bca30fb5d9925198658a3a20b7110b57976fb1573b304b76d032aed7a6198a3996251862a8d3b57a324b0fb449b66a9969d982529ae488284b6e75ca3258824cfc914eca34655e93)
(b 216
(b 165
(k 0x4cd5cca3da8cc11055e93a93aeccb3142d67e8293a7b95f3315edb0aba75474ccc553e92ae9b60f6bb25cc924cc57381edcec507b768de45a66bb36cb53067eab)
(k 0xc52ec9124dce649177115e7697613f76c14d5274af739b662a8c1dabd2e4c12bc93315cf3b))
(b 153
(b 228
(b 82
(k 0x15b2254b27ea39468ca76b7aaca0a8f33146db4443b55e5c96a156892f49d5d94757)
(k 0x16d76c35b42ed920fb9faed7a6a9828b274444ab1d5766a9b64e95e0967682d7aa30655182db148b25d56509225797293))
(k 0x474371be3dbec9307322eda49ced190892ecab2bcb55184fd76a3c151d7d8b2de47b24e768ca5c499925793a8c9aa48844cfd332453b4457741))
(k 0x4e9ed3b062a7ebb44a766084fdf7414753b55a2c9da3a24cfba0857976a33eee315057aedf6649aa87a3a0a35abc50f3ec4fe82a3a1e9da22bbb8b7d19))))
(b 159
(b 197
(k 0x16b505594ec06d46b35d46f0b54989662b9c2bd26519ded11424997a57a9e76a1677b7c42d765e9f676ada49847a056d146933b56a8b)
(k 0x216bb86b9d1b454fb127769a66ba768d91505daf6823b56a8ab9d1b35e167ba562d5153dcab2bd3f2ccd17dd5d1916b85a766bab6a7a3295a1f11))
(b 165
(b 119
(b 82
(k 0x625715e49310cdf0bc86d6a559966da6759)
(k 0x4798a0b6b5518e64e922e704b5d8935192239b44c92cc2f69d4ccca9f95664b7c0b55d9466523eae68a9639d3f25d7b3455955847b9cd1564c124e668b))
(k 0x47a96d139d1b464226363285db44a325c79274c946d577b28e0f74b4568246cb52444323eb21268f68d5c2ee7e4c966a5ccc5d9863da2adb))
(k 0xe709d445cf4128cd52cc4456b3b4cc55c6547052d33493bc50d3a52d335ac7b76986e73457a8ac150f146146af2ce1ea3a32f7))))
(b 94
(b 146
(k 0x2667b93a73becefa0a1ebd17ab289fbec489126a982e79da1e8cc04122ed2857a6a99609180af55e0fb4cdc2ad16c9100f45b12b88f62d8be3dcaba0a8d6af1)
(k 0x3c55d558e720a55a2299bc55d5056a157411337da6e88a1639d715f6027edb57a8b))
(b 204
(b 146
(b 169
(k 0xc1a495e15abd789461da0ddc4c117b7689644a67491e21575f57a773f5de6c222af275765a850ab4b909d52b04cb28c244a55e9126093abb179aa7b)
(k 0xed1da26693994529773f2440739fb055a5d9ce7b7da2277af44cd1b768ed73844aecb32bc99ad5f67ba22f1))
(b 82
(k 0x1f621a2d110e776916219f64ea3256afb01021bece75e8aba967da2b0b7887d3f5755ec60b9d194557d566031d)
(b 122
(k 0x205f631896bb2d95a51af49d116528344b73f5748b05b2048bcdb9d764e96301)
(k 0x31aecc105d8bc963191e51af4cf2949d078c2cfb404b6051aae16f117701304af0d8abbed332bcd746d153f455f365da2299af65ec04971d))))
(k 0xc373aeca5cdc04f12c4df)))))
(b 176
(b 194
(b 165
(b 132
(k 0x22d7d32c37dba808d6bb28cc3314b3156629b612ced37ca367a9eaf15f95873c85534fc28d132ba389387890ba48957d3f76849c852b4fe66bd)
(k 0x59487976739be6e824ee75dd95da7b2561ce90ad473a42bd2cc909be459ce6eaadda2567b24e1e6d8c4caccb24d4199a8c4fe426f82ad1662af6e22f533a0839cf645a96bd4ba2ac3))
(b 159
(b 132
(k 0xe751af4c52c4ab2cd15294bb404d72670b1713d962089b89ed7651887c8511225015e9666ba32ed)
(k 0x459276514d5da1e050d22e75dd95da7b21e08b55af5152cdda699ae8884592eb548d150dc24ddb0f908879750b0895d8475e8d657bb42257a62a4dcea3))
(k 0x2a7215ec3c3d9264487b16cd16554d2448f24225dce48a8d7a59bb4505ce0936261ee70bd91b2ad11a34151855ecaadaf25591ea998651b9d471123d93a5c95e0dabd2e52661c3ee301)))
(b 144
(b 146
(k 0x15513a8c7b1557e8ab9ed5d5f56d4cd4d7da3e76a6a4ccbb4d51178b44176fd22eaaa6926256bb3048b2bcb524df68896765)
(b 210
(k 0x14aa30b55192ce718a769ce7e946931cebc85992d6d32c9394857b14bb3b44b204a568a6c1a2fb3b6a60bb94d4d1947ced79a0a1db4b36c1dabba9bccfb7e8f12f5112e4c128dce7b)
(k 0x1291352eda2768f607362b44fb16cb33b6dabca6c6b28c158b62189645855b04a505dd54de358862d8969b6887eb29475d)))
(b 94
(b 146
(k 0x28280d95461f0f13f6aaad0cf5e972122e7535212e5e2d1)
(b 210
(k 0x769f76506b3d9e67db44a3068becd6bd162769c251936829cf11028dce4b9ad6a5e95658936908f32c49b34cbd39c35aa6af294d72ada2f1)
(k 0x2b41f6f1aab44ed0f14d5a294873a6af15d5176d0a0bed0168a5251a3f5d)))
(b 214
(b 159
(k 0x345cf4f06cb110c1ce8129546908b32ec6f689ac216535d96a448ae5ea2c6582be9a2f32cb36891e458ae21a6c1768b3d91e2668132d468f8739ec6b2e44fdf6bb32cb315da2df)
(b 169
(k 0x1471a21a2894cdbe58aba2672b39d1561936fb3f439efa519494ace761830683496fabb23045db56595aa64d94b29)
(b 119
(k 0x99b05114ac19f2951cfd4cd16b28d14ad212adbe295650e7a0a56bb61bed1f)
(k 0x61b9cd110bb6bf4e937c949861ad465992e1872929a949be252436183e9ad464bc8dfa03cb0536d14a4a317656886c325df6af))))
(b 204
(b 122
(k 0x3cc259da7daca218f688abc1167b769ce2ca652247b7d886bd2960a3b7d2565116238d631aed29ae88701)
(k 0xa492c1a2fb514ab5e9e64e929514f1444bdb6afa8b2c478868d255344417af439d027685ddc4a3295a2f1a6a027b07daf4f11ad11595a22f54d518f6df))
(k 0x61ab4d1534df2228087997a258c7231771159468c0417a5c9ec4b1f4c568a6af1bea526b))))))
(b 186
(b 194
(k 0x57b5d054cd1140456e0285a3e57a368ca2299b4515)
(b 204
(k 0x222bac7ce74cc46d0b5e9e6d137d2909daee225e9b260bf40bb68ea4969487eaed330bbaba8ea4a528da66b69575b45d8b6608d621e86d2d13d9e301)
(k 0x814dcf142d231fa0aebb4ecb15b45b6885db44f701)))
(k 0x176af3d9267b96b11293013c519)))),
(b 122
(b 120
(b 99
(k 0x199e6531ac5f14505019c24d68d2842d5ca5b0f3184535c8669e93283)
(b 117
(k 0x30c25464abc446a94990308de8d789b652837a3451505111b5ca3e9b2af)
(k 0x7b8da74abd352d4b92940e52dbc4d91bcfb3cd5e1ae79bc4f73348950844a34f352954142cb3a5624496a6d9721f6e53cd4a790912c4895096a4c819a246f1d54b05)))
(b 132
(b 109
(k 0x274899e25aa32368331b53af33ec1b53a7d8f25da4ae5)
(k 0x4141e69d28dd27b92a6a9e22d878bcca550844bcced294f76fad4db0734494a107251ac733c4f7284df4eae4e5105448ea5d889bccf73ed9a1823339489b7d3aab))
(b 84
(b 110
(k 0x42546364c12d4912551647242848f30d12a08ea1255aa828f26f)
(b 109
(k 0x729e4d937ccd2441b48e2d9be9d)
(k 0x23a9d26c6f1b4911aa3e9b26690a5c9123691a4a9321f4348a2238da8b2250d2644f5ee89b7d3ab513a4f44745932848d936a1a379be1e6d52745b3951d3ed12ab)))
(b 180
(b 146
(k 0x2ac9d2bd11294ed0a32bca22f94a1591639ba4b9)
(k 0x424331322ad1d2651a4e8fa13b0950a8cc13643347611a9d2ecb128ccb2383dd56cd3c49d284668b04ed1d56519425784cde741848f747498ac6849ae88bcc3dd9a489425db667a5b))
(b 204
(b 90
(k 0xa52ad05284d93941f6e55d8da3cd4a9d212146e55a846b3542f1)
(k 0x264ab2843ccd91f55e16b094f4af15e7d4e9425b0b2b55e68284e97de23c50520c9d13a8ab94d93084f4b6849062fbc4d911ce93e8b12bd32a3))
(b 102
(k 0x892accd2ec839762da746fa945f23c08d79b559a529960fafb3dd5e20e5d94a828bef31122fbdc529ca65bed3a0b)
(k 0x4d99a0b244a12d42d4df198362f97684a7437d565a883b7cbb4e9e2509cc27576589f63182ed56788cca12c4e6bca2ca5)))))))
(b 102
(b 146
(b 113
(k 0x23265a6687a1713294ef2268294ae93951733c6e94a839666694e4499eed08e87868b549d1e5123089ea74e5214dd5560e10b0f1e4752247f2bd9ef7)
(k 0x146026d32ca505f85a0a369b25299e65a0614b1f4cd130092f9c6cb29caf79828a747f5246117d6b4ec4ee666cc1c40d1f6e94ecf7bacc89))
(b 186
(b 127
(k 0x2ee0274bbc2763e67bece3113599aa808d544a0a5d88f9d27927abb4655e05b67acd3d2953a08e9d284ab2d516f31478a9335051359942418c0d055543569515398484fe26a0bcd094467af1)
(b 132
(k 0x13b41464fb414bf404e7394e9)
(b 187
(k 0x2347291a9d33c6c8d2a70fa4eafc7f31c4dd026c89a0ec34b651944d4e4691e141bda6e451f4a117c8d0b67991629936694eaccb6836acc531c4761667d00d0929cb64d872afcb323d131fc96af)
(k 0xa739ce9404f31ce8aa12f107496cf12fdde84a0211177d044f44d3979cf433e168894e6a9c673a0a17658d65252bc85a0a7f11192c4cbf79a0202dad67ab4c4c4b09d46566679fd0d2fde30f))))
(b 170
(b 66
(b 111
(k 0x3bd05131f433d59059a289942af06d6ba2e8fa740ea4f5d9a2a712c51496ac8f3344b535d17b68e71b4f111ccf0617b9e67397e7add)
(k 0x285e2af112789e65093a6c95636830b749d22ca767ad43c51a8aa0a5794e4e956156e722ca7728af564031419eab290b74a744d9ebb))
(b 56
(k 0x1e2a1089258f22836d5644b679564694e19e9d45aec7f078b2c7f185ba3dc733654e0613eb2d5e0d24f1b42701fd433d29eda3b1dc3687619a2d3ab3)
(b 46
(b 111
(k 0x8f44c7f1cc9d17ca7424d108b99d048993a68cc45d9ba8389630852bcce717d3a0fa8f12c6d2755f59)
(k 0x729e42899e508f24eafc8b29cab08b679f6aca466a93a829b250876b50dd468fa6c9564e8dd0acaf274a722d9ebb))
(k 0x9629876d715f1f2eced))))
(b 98
(k 0x284bf2c48d08d3189e30aec534f18fa1e319f676acc11230db54d4249d5d802d1e4edb5665396c5044f599ba0e99282cdd5d89d5f9a283)
(b 90
(b 56
(b 226
(k 0x7b9754eb31ee5da75053ece907bace2e67ad48d4044e8be0cf7bb756a1856280976cb)
(k 0x16b4555559274632ec6794e588e5274d9214ab1b443dba78b3d6a3dc7f32ce33742ede616a6d7ba0e67a75673d))
(b 66
(k 0xf1409f4a11dc67a9c599e230a0e4e8b33693d13475274a767ad427a9d33cee298be558591f54ebb)
(k 0x1768be3444ca63bd14798feb10ec07fbcd159eac91a1c44f1dd66508772d05345e6e1e25133d6a83879d65761d91713ccb1fd636d)))
(b 66
(b 202
(b 111
(k 0x20e68bc559374ed43d1338ce70b5789c6509566794e445756352d89bdcac976689ba7884ec2d070ed753768214e3b0f75a9974544626f3)
(k 0x1aaa72843761e4eb946d3641f5ba5393acf0f13099e83afc2d4ef859da849b2808276ae65c3cd920d074243be1683d05e6bb))
(k 0x10d3a4ab32c8d3746e99e53ab2b52843e99e44942bf3447794e73834d3cdd32ccf2bdf6375131dde25649d374ab29c65c4deeb3))
(k 0x2cd6a2f284dd4c4d11ba7d95e50a035916a2d4410745f2ad664483fad542472fc3c5051e56a50863a34a15f95615685bb4cf4cce72bd670d)))))))
(b 98
(b 132
(b 111
(k 0x1db253ccfb3c4f708d268d6219e23c4f710d5e3aa4a8f10678afc2bdf67b9e6358ea079b59bde2cb083929e236a627b9be9d)
(k 0x4ebccdf2343dd3a5494a46956c108382afc5791a7999a60a4a19aa54188d18c81404cb2d97ebb))
(b 92
(k 0x16c9d31c4f334ab09e11ae7454f348d652d93221aec24818e9edd2cab6897132d8da1456f98c86aaa4a10daccb51d494430dd7695edf2749eb30d2469968e830acca9284b67ba4abf)
(k 0xb3aa9064f10cdf0cb12cde60a4a2cdbe7f04392afc8b16c2cd964597e196599fd13564bb304bf4c6aa418599765fc34c6166879daaca0c7f9285dab227db50f3b47f1bd0d2fc7f65)))
(b 110
(b 202
(b 90
(k 0x13d4e4c9c4dd1fd1d1bc3b0cd7b9ba23aad410e93646623a020ce823791abb06179850aac2b14c80c74fecb)
(k 0x7978acd967f2649106687e4f8e832d5e80c757e4b06c5980fc669532ca52346f5f8354e233474fe6b))
(k 0x167551592788639952378d72d0ab2ec668993205d8cedb593754132e2e879da37a2d1d))
(b 90
(k 0x1172154516cdf0d98b8b64f4b545d413059e8e9be21aac294f13dc92429561d2a53dc7d234ab60b4411727d66da8ea828983e40111d66668b75932b1347459a2f414267a0ab9db05a2bb)
(b 86
(b 120
(k 0x8f92d4d0ec5b18d255b44e84ea3e5f2256d13abb4963a78b4579595171321d91e809a220e47976a90b35d996af078b2d66479ee9d2d8b315247aeccb3b4d11f26591e7b878acda280a74d73d)
(k 0x2e437d5947a828bacca93049908f124752746b9eaec2e5be5286b29566b29e2066a69ad76d1))
(k 0x1660089e8f304b91fc2070759972354ab2d512d1)))))))⟩⟩,
⟨⟨(b 146
(b 180
(b 88
(k 0xed6e93a70ad4a72452344422305769e67e8491b479942e10fd33a2e9ea4602b9314315fa65a02768436891eaf)
(b 64
(b 224
(k 0xc10bd445235695eed1825ebf43f602e10bd8295e123237e9c20a54881602d1)
(k 0x70c45173459937431afd91d7419973a321c2b92be0f41d182f60aed182fd464e1c8d9441d374b55e82a82799076e85cab4b531cbd3549d3f60351))
(k 0xaf17a91a56879826d464b53cce1080b24d15c94e62876b756a0d3c8c442d5c3015687ec1cf340441cf33a64688a5a6ea1a914a55e3f)))
(b 176
(k 0x2b54a55a465a9d305011ec583abe4652bf40deb9296ae4ea1e105b8b455996a0f01)
(b 158
(k 0xd182af51f4ed190b8c3d2351e5aac95a15657b467701068cb60a8ca762768cde5618099e06d689fab9013b9da24c91e76abcb583d04e10b98397a879825aaf329)
(k 0x15a894458f05304af48d0f1075ecab5797a88bf4b542d2d21e9088fb9d07a0883a22af2f4a59496a8c9c2f70ab2bcb52942e29173cb4156c173b1a4496a99cee722775f41caf15683b46b0b9e8301))))
(b 98
(b 109
(b 126
(k 0x44c9943cd70a537ca441cd77f9f255a42295fa8799c0fc36758fe3acae63a420d77fcb54d1fd29379ec449fa07e77036c065a6f19df290a1ed1)
(b 156
(k 0x1b2c143cd72b4993b48f11b6293ad1)
(k 0xfdd190f134e5215e5514a409165a254d35d297c9d2ac93a7ea1e909bc659220596fb233f84ca026d33bf4cb4b48f6287e8fd5a768a6be52927523244ed43da30d)))
(b 115
(k 0x20c76a1a73a1e969ae75c45073fc6f12d378bf41d292b61a1fac135c8975815eca83325295455989c040c13dc8ce71ceb693b077e84cb050705783b1d13708eb2b46f6b996f9)
(k 0x405d6790c522a447b1d6036869a2f93fd011a691a2280bad4abf274cb1920d952be418e5d52a27011cd8a6a90a4893a88aac3ad136082767b138ae75a1a89b05f267a22ad)))
(b 82
(b 194
(b 76
(b 109
(k 0x17187c05193dc465a24e92e39c9db8922f9484bf09ea761e46d0f4450d80bac315198b9ce51dae5fa0e1cec9768bf364c92f61eff)
(b 115
(k 0x869febd3ac465a24e886b45ce8abe4ca9fe7097e758eba88689e487b9d05464c9b88ff4ece12fcebacc048ca1a489d688aa27fa42ed)
(k 0x384ed414ff364a706cb250539c0dae7508c29d215820e736c058a48aacbf)))
(b 64
(k 0xff70ae22025295f71555a30d2fc345724e887a656a6297e1aef945d0f3dd5ec929c4c94e88a7a80a426889ea6591484ed3455eeb)
(b 52
(b 156
(k 0x1055aa651548435dfe8a9b221f3d3fd32af404d1)
(k 0xa3172398660d311d7aff404ed5198f593e47f344bf06bb9d726c841722acad4639ce90ab2bd5190128da25fc344ca26529f2689133fd5e5fa42c9))
(b 232
(k 0x4655e538ce23bbcc9435210ab8a98e688ee23a1a3fbe421ed35e95e6c8c208eaf2f48f73843d7a08a5cf92fc8f1fd32ff)
(k 0x5199cff0ce7c8bec923ca72fc16b717ca1a7f853ad499344c757a421a2739b468a446b0e77fa1aa33857a5fa5c11b4baad6a19d5e68a22eb)))))
(b 202
(b 76
(k 0x11757bfc9d3bc22eff33f229da52b2b03231fa77c444e62e75c04062aae7652a3eff8bb7452856274ce15e3b14cab3acfe7f82bcef3046bc0ca5a33acff595514b9baf9)
(b 64
(k 0xb92d4bf0915e9f26893b3fd7e53a0cdd2b420f23b4b1a1da7eaf4f74043de827fa02af8b9bac91fe8082b6165f9728a96b797ca2690a72eb)
(b 52
(k 0x5ebff2223d658d3bc17ef9bc9deeb1231adfe889ba80b24132af294a7344ce2bd17083da646ff3bceb4055a83)
(b 40
(k 0x1230c533992239e7414e521202ff34480bacbf37414c675f9d65388ef907faf55a19ca5649de4893a68946242fd3cc133175ebfcef4b97e75856afc579a65586b45d135aa5cd17c9bb91)
(k 0x1999c5ea2e972d447324dd21673a026ebfcbf3ac3ad5a5a97ef9)))))
(b 164
(b 76
(k 0x14ad94b9924eb0486a8699a5663a7673a2a1ded13860eb9077b46468ca8e339ba739aa1fb1741c831ad92af)
(k 0x1715a40ce6b45d92689ba7f9157586bd951718283a56fd454d14be450d07eab4bf4198e8a9a215a538683f55f1514a6898e70c1d1764852c551b3bccf434d1445d779))
(b 179
(k 0x1413f5594a50515ebca824e95a5aa3eef14a979da70a1e82c3421eaf294d97e96aeb)
(b 144
(k 0x1793b505544e9484768b912755a6683b062e51bfcf7)
(k 0x41c39e0e879fa93a66ff3255920e7ec34c75a5510ed839927ea4223d0441d9294845652fd15e23a52379a2acc1d0577855e2ec1455d6605072f45706b65dfa5ede55968e1b23))))))
(b 74
(b 194
(b 102
(k 0x21a7ca0253ad45f94e4c98e73af4c519111d211f92e538879f515484a707e8ad85d66298eaf)
(b 109
(k 0x6d1f93276bfc6bbad513e475996bf0ff6b93224a5c8f2ca7c90a4b93a48a1a6597e43ca77598a67)
(k 0x4bb5c2f5da6b97ea532c488326b275a65c26b9960709644508a64c74bad43ad3d158c93387e4798aa7)))
(b 202
(b 96
(k 0x55d07c8bfd13083ce5de20e8fabcb929dfe89c8c43d6a89b74439df1107fc1ed29d9d689c042fc871bd5e5295a5aa5216a8770946f9)
(b 180
(k 0xaf62e8dfa1fb81569c253a0d591325ea224291e6e94e2142c66d7e9e690a655ec93e4a3)
(k 0x3380fd619499cad4188f811bc3682760fa317d06239ba3797e05ebb6d30747cd764bfc5f95e568def928c19efd17e465f6021fa6ba94cf7ca42eb)))
(b 164
(k 0x9905fc1d5e5a93a67883a525319d514b95ad712f5a98ee109753883b04c752873c1cc7294cf57bf4a3)
(k 0xaf41cbd2b237c45411fa2962294a425aa2aeb374a3033a0d7a909d637a52ff16a6e87ec454a17e88d9448c7e6757888abc97375470d))))
(b 132
(k 0x21a759cebd21cc51de7caac5c4ae1717c8da874b880d85d6b90a38981e54236876874b8ae2f30186862c05d6af)
(b 102
(k 0x43a028698e12ecb7c9ceb51b24ca1a22a4220b616390d73af411ec21fc6523c471f92e44d0d484c51ee4cbad0eaf)
(k 0x14aeb067bca7a15f15759cec502be1f3d23dd6bf11343899565792ac878ba42a88ab58455a1cce97))))))),
(b 169
(b 122
(b 107
(k 0x13d76898f6cd224d11cc14d76448be09ef91ccf69d12a6c8ea3e5c25c9d21f2fd3dce942c9566a5c39ccd37cf60b20ee3cb549d0b2e4752552e7f)
(b 103
(k 0x9706b1d5c274aec892bcc908d9f5c2cd4640976bbf4f78499a0a684c750d3cc33b7cd170a742755e5c835aedd2829b691)
(b 115
(k 0x1c268922a11fa84922bb084b8ed23a9ba358be971e4245321d369849be8c87eccc7f464950f66526dce4483d994534f5093cc2fa2632bf5c29d)
(k 0xea4f09707b27a75c23a92ab53f49926cdb05da44791fcc974837ca248a12e91fd190514349e6f8d6648fefd4e912af))))
(b 98
(b 162
(b 96
(k 0x1fabf3dce74e4d90b93d9567f052bf4bae1)
(b 126
(k 0x25a6129cd11126f84f538fe379a34907f5397254c4c3f5c26d94e62a0b39)
(k 0x275563f94e689ec33a822982edfa89da44ed04862e4bf19cd12a4897c824b44bb2a54e8309d28ab2339a22a4fe6f0fd5291205d52912bf346922d2fd38626df)))
(b 132
(b 103
(k 0x28e629ae5d952fd42d0520aed3342c70938d1331dfaf703e4f644a72eb5fb844edd63f9c2e9)
(k 0x3ad5e5485d952a7749ce5f99a6bb14e10a3b8cd7628bb38d1f41d13334e77e9133acbb749c29d1d28990f35ce94b9ceab))
(b 82
(b 156
(k 0x7d1847f14c971e49d2ed5931ca08a3c3541466fa8e8528cebf274bb1e71aacbf44eb7c3b4fe6c98a3c976a7)
(k 0x3f4835943fb7cc51e4ab29c9719a5faca4bbe43255e5d81fefafd3b48943d7e3f4531fd5937dc30d))
(b 72
(b 222
(k 0x62b5cab3dcdb3b41d76752a0e5da1a4b8bb87852aa497274bafd)
(k 0x70bac9d2bc7e88690d39424f9709aea541c709be55c4c849d27ea3a8699237aec3872a25b593f4f91fe1a8ca626fa821c2ac8ff0d4b4df1766b9fb3150612156c0a726ba942bdfac0aed1f25dd779))
(k 0x52a64d72ac84a5c4352e5fa0aa098a086fd5b5d6bb13a548eb2fced35d4a558b95b4e12fd763f4f905caa4af7e94a7b9f37d4bd951d)))))
(b 82
(b 104
(b 84
(k 0x4ebacf545cc53440771343cabc69ea68c744ea26df)
(k 0x574e9945303cb45726286f9069d2ecc53acda2b075b14f2156c5369b64a9be0f736bd4d1474c19566fbad3a431be9da321faa491cdf6698a37dd673))
(b 120
(b 103
(k 0x55cd131e5aeb45d453246b033ab9e6118d6639129e9b6a2c74dd0f34ba8af52326c9ee06179ad47d0c4772adc2df)
(k 0x9394c95224226164b92a628eab50a08d64a98e9d7eabcdb0997aa2ea09ba869d63ad0d31e5a39ccd4b443275beab))
(k 0x275faaf3845a9a2709faa509d4196a0ec831ac53b492a3cae4709fa73a3a45cdd3be7a264e731e5aab)))
(b 126
(k 0x176898acbf25c679e9ac295c268a2edf06b9ca2e9686fa94db254a9274995f95ea0836bdca541410c2b1acdac506da0ab2398f789a723fb6d4ef5)
(b 86
(b 162
(k 0x1c2b914c892bcdd05cd241bb48fd359b6274af514db225f26eafd410295223693c763589d2e4c5224866d85290c1b58a54a165c9e74936c315fa579ee6dc4c56a7)
(k 0x4ba74a70677c94ec6874a9c4b68c75171d24c97e768ce529c2df))
(k 0x112ab06d68972a72a4fd))))))
(b 163
(b 122
(b 111
(b 180
(k 0x4f95aaa3fb350903597c4fa390644936398feb4b8c9505119992359a23fabc17c47a29061c69d455072bd1f3b5921045f5156953c892ad2edd)
(k 0x1125292ecd1128394ae317249d0551692dd09796897296427ea3e838df25d054cce79cc244252e8f93a7e9ce8ca2e83a0af9))
(b 99
(k 0x90b75193349695e66c5ce120e8ca0af9019cb64241a6237d4a1c6b928439aac953f4a54bc24285ce6ca460f65ca13477199a13c611f43eb247f3455f13)
(k 0x226509c24db25092aca5084b856a529561ce4a9b23094ab510944db2ab285ba97042a5c7f2246d29556cd)))
(b 98
(b 162
(k 0x43c5265a9cab268a6ea0abce12fcb3224909faa083157e3fd25595060e7082ceab694847f38626e313983808cce2195cd10865493aa72cd061faa52e4a710cb341d92cd)
(b 132
(k 0xfd52a1ecd19a1c6c53244353aaa9195e4bc4c21912379be7584ebf4df5e5414c46f3ad4a28ee3384ab2bce94bc24528892952b455068295e4add6a2aaa13b7ecad2ef9)
(b 82
(k 0x89a5d5efd38485314a71fcbf3245f956969f24e850436fd5789d53bacdf)
(k 0x10d0f29c4e52e83c24e33e48789d25ce147ce343c8984a0f650bcbad4a57a5a4484baf2fd47d657c9c613a9709d4b97e429befd09755a3e89b861267))))
(b 82
(b 104
(k 0x4319a6e98a758cd219b68c82679043a2866419be7598e9d07ebd59a199be8c8cd75a267308e0fd9eb35d6769a27a9be7f)
(k 0x3ac9d2d4f93741f2fd759bea51c6419d67ca5a8783ba9b413e52d8babc8b9fa0d151e0a89bd4f9719560f97e90aab6689d295ba1a33d13a5290a4a956f53acf913a5591a428d64abf55e97))
(b 126
(k 0x2266b035a5d2d908ca6da82018ccb4938c1c668363588691a5b1353bd4dd)
(k 0x18b232fd09284b32a48ba123592e15259932e312e54b7513284a52bd410cd278399b444d666290c4f294e20ec43525232241c66da48862a59e448ada2a77a9f283)))))
(b 144
(b 171
(k 0x852ef50ab9697e539ecc957449db25c96a52992689220be89a64891727489ea51275a5ea86a5d66c3)
(k 0x619e70f052b0dea6f99a1e6c33256654a1b072e41d2a0bd50696a7a5fa2e64956122af089bcc65aba1a4a912288fa71a828b956b3285870b))
(b 149
(k 0x2bdd25cc1d0d4643d97e3592e0a586d1d071ed19344869bf134da2e15e39acd1761bf4e116a16a971395992e83325eaae825deab312d5d966a097f4729d36294bb097359129c8fe2b94a4dacd8705)
(b 171
k0
(b 129
(b 167
(k 0xd12fc9722e7597ea0a267b057594294ff558682e4a5bcc34ce898f668a829b09759a2e2272f15d4ac3)
(k 0x24e8fbd44dc34c33bd1746420d4a8c92a59853a0c7526477aaaa0acdd3070c389836bd4a52249533e8e55a2e1be3da9dde919d70b))
(k 0x55bf42fd567a816715749be55bd50d96abce1)))))))⟩,
⟨(b 164
(b 122
(b 153
(k 0xdaff0c9579295d96a37102a3274a6a7613a536094640ab42e8de6089d174811bcb9369174ac4b2051f465120cac12acb52049d3d9fc558ea3586e5ca765196a20aab3f8249bc4ac925328d7a97)
(b 167
(k 0x3154a9dabc971c21fe3f94d3ac10c14b95e36a0e51b6420d4a7f85664a16608de1c29594cbd1d46f12ca34b8a52bcc11846f41d2b15c6ebb)
(b 181
(k 0x106bb030906bb94a826a8dd192761ba328fab40dc531d5763c8d68ca0a6aa5c2955e829aa3c92e106891ac14a3d2986e4b9d576a30c96c96a828f26295a7f)
(b 195
(k 0x1c24bc0425d12d747d3b09744aaed94443ce3e6c8d9304f34ad1216a3714cbd4b81bcad0545c6d30576991e66c8560495da24bd4b94a6f)
(k 0x12e3fb55074a4c928c2ae0283b640fec12990651a744a512369464e9d2bb)))))
(b 82
(b 167
(b 210
(k 0x25c91264e7284cf13aaf204cb2ac0974e97b07959ce8ba2a8695ebb01bc34cb2055a41d7620e3eab4a72ecaf6c852c14ff0bb3bc1d3ac1)
(k 0x1babe52c913a5d8d939c52aaab4aee525694620f0135cd92bc0ff8383b06a31d))
(b 153
(k 0x14d47c1fe2e30652569464baac4b95a2b4975aa56d704a60f4d60a828e94d5052947656bb)
(b 181
(k 0x5352945ca332c09749a8e9a56ad44a63a3745b652a4af253b232b2be9a96a16bb)
(b 195
(k 0x2b49d2be9ad74052d364445ae8ead4bd11daba76b2a528fa5a8bb045a63a88a528fa5a8ba16bb)
(k 0x4a69a8eaed191fca69aa94a766c883ae5c25190729a94cad1f45c9dc2d764a4d511d6ea52bb1fd4f4b)))))
(b 98
(k 0x370af7e8fccb2ec1fe0e568ad5d94a530c12be0e5586bacc57b254a449962aa3710d7729)
(b 74
(k 0x7eb04a541c14d2e3992259b5cbb0bb1bc8915c752d04bad4362995a09d6ba951f25d2d598a0a0497415074ad0d08995c750b4b576a3)
(k 0xfd3f9ba56a0c3f58a4b97639ca419ebd1fca6839126ba2a5aa8c16b15176e71f4d72f5472d)))))
(b 168
(b 122
(b 119
(k 0x2bc2ed4699ab28398a992b4c92d2a0bf4274973f97651a1670a1e64c8448507434d62b85a54697434fe0234b88ea3274c13265ae7)
(k 0x51c56db41434c95f4868f67f564739763f839dae65485460fb671dd932d0c59d8fe1472d979078a83728c9d25c4b61a4b9fdcf01))
(b 194
(b 82
(b 104
(k 0x2e2434ec331cc8b9fd19)
(b 153
(k 0x62aac4eaec5658262855bb50742d7950576dd0b8c7e1a83af25192155d8d878609b4f78b9b6af18d1470f959b69098255a9e8581954655a4299d646348e25886478bf71505dabd)
(k 0x43d826f28cb534cd73b480b227695ea7a8242d4128cdd43696b48af17aa3076abd466b03b8acda48837c5c6e1dcbd51b76b2990ed8ca661829d2ecc987a0e10551bb533274c913aa997664c3d7b21)))
(k 0x1769b4bc994846b2cc7315e5d91208697ccae72cc974857a6b82395f2117990a9ab2c35410e74b88e224869947736d1f5e9ae59d64d6a329cc9))
(b 98
(k 0x5145d8fe94c350707b10eaa418d6378ff8d252a718a9daca2ca575d94f01)
(k 0x1fa83ab286883a1aaca8dbaa084bda5171bc7ec354529d5914521d041070d8fad26594b4bc5dc5449c3741a1ae78bb74f74d))))
(b 176
(b 169
(b 194
(k 0x3f9a27b0734991e8b839d7a972ec68a44c50dcf661850ae4d9454df274d54bcc5595173fdc443d5e76862ad41fdda618962faf4bb1adcea3)
(b 117
(k 0x2aa9b1598eaba4b9866f9acd1048bb5716fb7529)
(b 173
(k 0x18733525590e7999c31d07e9cec3aa92729)
(k 0x3fa6c6b1ec70b7c050a4d7a5a9966ea5cc16f9461ceab2e4c12d49d295864dd5c146a530c57aa8861477d30ce13b4d63451d0d139efa14b87df52f47512c3594fd294ff49))))
(b 144
(k 0xdf013373a8c7f5e9565acb4165369ed7adf82a525d966ed474264ab3d94676a1e59abaf3)
(b 119
(k 0x18625d2134425e465db7cb3769ce0fe51c3c07b5db44daa6922122991f43d8d64b88e2f91ee751bb4b396c1414ac14ce4687a0e909cefd)
(b 179
(k 0x12d27455cd63f8bb6196649bcc9b37c176c3aa9be9594a1355d9b3552cd5f4bd0f57926fd)
(k 0x14694b14c132cbb3b415cc31ac60a527b0d6a325eaa0f2c33049741c4da94fe2956d5746b28c9741cdf49bf52d)))))
(b 98
k0
(b 158
(b 82
(b 204
(b 146
(k 0x1a2732f4d52ec44576608dce11019d93a5a836498d6ad09d4157a7f)
(b 186
(k 0xbb4048fb9d050e75e95e608af18d218febd2b4c1838305134b55d2746d6d44602d1202568bb48cad18a37578e6518fe4457afd)
(k 0x578865697a519a2830e75e84193afd29cd15d96b111a225eed39d3b85a368ca2e277312447f28e027ba0f2d)))
(b 192
(k 0x1fb2329d1f46d1945d15554275768fa0e5ac445d9974ae031d)
(k 0x17b1147571344df555011196886e28caf276e288a9b2d0bb29d2d808e66faaaa6a464b54d554df1ad2e518d1055af4df2d29c53a031d2d4ff49)))
(b 146
(k 0x2b41770139906d10dc971ac7f2025d9014785ea0249cb62e083a9d765983c83224af12c5797a82a225ca4da341)
(k 0x3fd445d97a2b8fed10715d862c05233f912a31cc091abef25e94659976d19886e37cb44b87e1fb31524a4c754653a02aea5a47828e46af0a71129c2ee222d2a380c76526b)))
(b 122
(k 0x3b642bd15c5185dc45491fdfa85a0f411467695f2d034547311fe5a37cbb38549354c53452d274a3a0a5301)
(b 146
(b 169
(k 0xb2a1e8ccc44ece68c855922ed6e9c3491fc2b57a6aa0e0da6ab9d5e1ce969eca541ce12748960855abc244c6ed204a5584e13557741)
(k 0xbba0b746e896d851f5ec14af050572e788bdd0f42c3042ee22e7524a541e82fd))
(k 0x1a3011ce4b97aa4826602bd24cafaca8268a8c7f374b31325ea42146bd25d597b8a0abd214a497565fa146bd2bd4b4552f444a705ddc4a32e29dd6551465cf0117173a8217aa35c6b253bde5a7b)))))))),
⟨(b 115
(b 146
(b 180
(b 88
(k 0x852a48f57547032c459aa399c73070c06568890a4ca8e578e6c90da1fa79669c2488e6d109929b426e8ce96b1aa3851c5ecd32e7ab491114c4305da297)
(b 64
(k 0x5a623054ec20288c14e73055b190ad95b84af2028895e912024a858ecb8d5a4d14352188a8e52d49505decd10a48a4673a32dd)
(k 0x6eb259a548e68f086c459a545ba6734482a0270ab4565de71a463f68e9e8acb454b51cad4f622415bb911c27192a6696e5e866a5cad57a46216cd2ddde42d05465273cc4729dbb49)))
(b 176
(b 171
(k 0x4bb8c4adc23692301344b748c5359e12ea92b6ca68ae31127657d3b6457163996dd)
(k 0x4adfa85abecd444a49fa94d1d532b4dd073d55072bd9a0cecd2a4ad38439dfa70d94d1808e76ecec292e97e91270a9a889bb23))
(b 156
(k 0x9fb34f32bd2715f0b4b517484f7101a39c70509fca54766a461124cb3e0a7ba3311)
(b 158
(k 0x973754d5c55912385a0e8086d244d182d24414be8391e11963a0ead2dc91384cd2bd0420ecd48d497ea2a6e9ef29)
(k 0x8cc06574948541064c66028295a7bce4336829ca46b88cd94a3243c44526322331f38c914ec8782996dd)))))
(b 114
(b 76
(b 176
(k 0xf257b350f48d051fa3c9522aa8e25b215660a73b5c9d94add2f4e1)
(k 0x15ec941511374829d2949e688a0e96a026ea4eef0d75c62ec09064d9de83a5a9088fb5cef41cdd485e6ff0fd579c68ba42233513fd01485aeeb))
(b 64
(k 0x33d3d2827fa420cf57e8e26226533cdde8313d41a5a7f888cf4dd8b936c90537ea2aa49324da7a9683da0d1714e42eb1ae45491a0a9aa26b8a9afd29a5a6e820f2267d952d286430d)
(k 0x33c34c93ac4708333a5c46a26678fd3ccff415061d2af1e511648991e52d1845333d21758fc3bd9eac9421d2ef41d27415134052e3a5176484dbf52d758acc5c25d9a8094e1b49)))
(b 98
(b 156
(k 0xa57e95a951bd01048bf4f64499e90abc90a2266a2a7fa3280b5c1fd4d10ca611190a952d3399287)
(k 0x2bc6f2851133c15c1b1bd5ec9414d721d210c94395e809ce378cf3262207f90d948f15e4399d9b0d))
(b 82
(b 194
(k 0x15aeb43457b227fb248690a709226a88e112af4450d345696495c9719545d59305274b8af64a02414e186a421a30175d2419b15416928b992565fe88888b35d62bce186a426f)
(b 202
(b 76
(k 0x38d013fc3aefb171ad110654bbbc3be72a4a42dd)
(k 0x1c6eb3ccd74e501444cf3bcdd03762b171ac6e88e17bbc3b4b9061f86ec5d922bdd74922e635913fc2c7415255e9cc5d92b4a424e51738d23405d66e9de57))
(k 0x22ecd445d686a0fa311175a1a5725cef1238b84bb760a649a28ca1e838af86d243362a878cd7fa0a83a4286867ca559345174850d888265218ba1b053ddba6f)))
(b 74
(b 202
(k 0x6695a83304cf1bcdd159859fa839e680a521ba5389a42888ce7fa5c336d29c9ba1baf34ccfd09966c4626c9)
(k 0x454de2f87f293748f06f25ef2b2bfd213243ce2a73a46a4aca222a541c9139dfa90c34568ac9fe3f23d928aa4221d2e538df2d))
(k 0x1528711c89887005798baa2338a1225a297484ff0a125c8f3384ba1d918b9112bda30d22a88a42415a2eb))))))
(b 121
(b 146
(b 144
(k 0x4044aa028694a85880d248789ba454bdd17)
(k 0x404339ce919a2a3a54c944c334a99ca8e64a2668a1cad2528b9d68983fc3513324d14395a42ccb344eb2b4e980abc549ce89a460db0144d2333c9156a520e6ab42ce9669c2ef))
(b 98
(k 0x29c3354a06f71a9552950a54359a899a287324ad202d71561563cb34a93a54a6599e56922af)
(b 82
(b 169
(k 0x2f42ae5a75a1a94aa26f21aac832557179ea5e759fa74d24e1)
(k 0x37bbcdd2544b5de6e9d4af15e3a9ba5f94e12ea72b4bd2be9214aaf254cd144731e4852f4ef378af1f14e1b239aadde718d65a95a6b882aadba99))
(b 74
(k 0x20e75ca4dd2b5214143f4a66eab273a430d048552992bcce56cb4a71525f99a2f5494a52e569ba10a8719c9737626294f73cd214e5014b5d73d)
(k 0x66bbc872bd511fcad0ad0d3ac2a4952bef22ad0e7599cd71055497ad1)))))
(b 109
(b 169
(k 0x1073f4bd3fd0b156f33a4cb088a9d7aa5a5e11f558fa4aadc6b26dfa65b648586caddfa6898e659d30d1ae5e8fd4b4bd6a996eb15d36497559115053b47d4748ca93ad7a5a98e27ea934596df)
(b 187
(b 126
(k 0x10ae945d0d42c3dd1136a0e8591acd39ce335cc70575fe8bb66460d64dbf59a689be96a22a51fa2a8f2cf1b254af4195fa969d244a1e85a0ed5)
(k 0x429eef3639b2a5354cf37c37dd28a9d66b863d4aa0a6e8891afd42db24a8fd6a98e02ac4d4166bf4df1f59eb706535a1a07b53bfdb2365bebd))
(b 88
(k 0x9731c528ce0368fd9e42cf46764874cf52e6b19e63a6c334b5679b263996df)
(k 0xb725cc906cbf4cf28ce75bc34eb21686a0edf1fa07b7eaace9215b2839c66b98e11186b9d7a0fd89b247eb650f454e96a89122620e6d43491344cac92d59e99))))
(k 0x75a02868f64da949728c4dab4a14b4df2ac1d72d3e89698d2e043c4d1b4bc05be67ad420a3dc352196a7a7e8de4a87ebac97434d614a9121aa18a4bbd1125e0289aa5bebd)))),
(b 101
(b 114
(b 176
(k 0xed5d9c282a64f1464611f4245ba1b8fe3ca32708c31522e799da78b1c45c9e1ba82818bb43d2f488ed43d074169a3b6324150f4ad4114d5ea82a3c5cfee7)
(b 99
(k 0x8ee116c6943c2aef3169bc5f13c99a1e16dae28a32e7)
(b 66
(k 0xff6ba04f319414579c54deb693345ced43d19739ee8f044a66e7184915da32949c28a8fb01)
(k 0x24b18091c0f2838c9223fa4a6d95c41a3c8124a368863c8ca40858b54dd1e5058c8bb52cdb1fcb141519386026f))))
(b 99
(b 104
(k 0x3691c1337c1e63b708ae8e8de1c2ff464d14a48e289cca384ade680aed0f35cda7b86137c5d43cff194693ddc243069368ca289fc405c26b9e6349ee208a25b)
(k 0x3849e6f027bccc370a528c96adf16c7f2c44cd2b5d9056ba32e710143c87a3295b55e67c90e6fa4a8291ed1))
(b 84
(k 0x10130c99244539f28e91e868b111d2d16c6f436024760ad126c1e70d68a1e4cdce7c9ee6b9325a91e1cc6516c8f3dcb52654ed5)
(b 104
(k 0x23b0743d4d1cd0516c405e23ca0a8b87f9e4c7404b570b1423dc223cda45c8f2d8809b44d11ca0b852539a9abb)
(k 0xc31e4e11846aa4426e1a4782ba452938602bb039bcc9962879c348b8da94c05033fd76308202d15895c8f2aced48b74bd)))))
(b 123
(b 117
(b 169
(k 0xf34e95a6526c81234992444d94ec705b5389b29e529f9c24895a89)
(k 0x896dc54256795393a0e92da9c9b384912b5120b76da3c9d4cc1c1d29b2b5ba06f6d95a8f5b8252831bba47353a1a0b77324444a653af3))
(k 0x8945c8f1947d099c049d39ca768883adc891fc2fe0e9d13b1b95a4e97e3fb442024d53912e124532f30898393a4c9e673a2a5895ab51074c87991307404995392252936c7))
(b 57
(b 99
(k 0x1113a4b50b16896a204914c8a08a3534852f4ac0cb533fd1e58a6576f305dbcda2909fe8c90230b5c266d148a4630902184816b8b9c450b26cbf23c95405055d96ae7)
(b 108
(k 0x2c4b71acbd184d111973a96589a28905dc050f798fe35d014650f525125ec7429b1735df28c9c287a0657ce18088cd350376c344cdce709e687873af4c77696ac9)
(b 98
(k 0x6f324405924ad01245334a5762890a8912221b333b4a99daa3a53013fd7642b74225da639ce6b97e7f)
(b 110
(k 0x4cdcebb3b4a5464b5080b74e75d8fa879013ccf93b50d43da291064c04e9434896e82260274aed6e99)
(k 0x18e5dd2cf339c2068f5da02db095c8d770d2d45d83257aed1e6bb3c51e6b8f20a70d36d6ea5)))))
(b 68
(b 99
(k 0x10f06fbcd0f4ad7ebb1a4792d4612243e57e3fa0a37b5c2ec6f5b9865696a3f81e60a90506bb35d7e99036e2e99175223f97e40840d3519184891fdae94820d22b710f4f506bf22576e7)
(b 108
(k 0x1ba44cf5171326b8d73f98e5d880b44812d5225fc74e10e776976689322eca5264ca0ed48d3519384f221f1d454ed46c34479225d9c23297e83)
(b 114
(k 0x254bb1bc7d1848531c2aced739e663a448911237962308faa506f488ca2888e1e89e4090a3c8fe7097e17676a4441caa82b861a99)
(k 0x10d6e8dd2242856278e62dac48f122bd1ba5f9325a9aa6192a5298e7f18489))))
(b 93
k0
(b 189
(b 97
(b 120
(k 0x2ecff35cf939cf71be6e8fe5b93af311d4e992288de3297a6196e4d9bf07)
(k 0xad214791c483a0a80b44f70850954e5bca49d1e65396e4e9b45395a8691e5e8455b8892f50737d3ae119e204451c43b21c796488e6893a26cde7f))
(b 117
(k 0x374ad025448a29b254d12c420d7e368b69d1bc1e57e1b8da112796f95a1b48f1943c90aa68794091e368dc9d06e3c882bf418de0d3073b4f30898bc04b6a7)
(b 137
(k 0xfead2fc11ead418b6398fe20d7e6a8dea701850ae95394a86829cb78d47adc2d8de208f24ac6f308d29d)
(k 0xb735461214791c2ad3a45594e4a9367693a1563c94e8f1cc952c49b2149d44b9c1e54e5596e1f29b3c4f32ddc2c7))))
(b 222
(b 117
(k 0x106a71255384948141a9c3454e6495c3ca3e763711e8093ae14342c53a90839e2f0140ced539a25b1e220ee73cd0f4053a4450143d4ebf)
(b 125
(k 0x898cab4d110182a327f4a44356e4d94ee1)
(b 157
(k 0x4054e83a1ad10e14c9ceb726c3450d449cead2d487a028c9e2bf)
(k 0x9d38441d0f4c90f53986b50ff4054e4ca0a688828c2a741c813453a56b5c35d4316d0214e4eb5cd1265291ae8793abf9989d344992fe0ee7))))
(b 200
(b 120
(k 0x6bbcc2756b011ae73c1d0520e829e2ed0df39e028aa0e828834154ebb)
(b 84
(k 0x264275328aa32f33dd053c4613444cd152061e6b88ba3cd783a0ae70de78b1c356025697a6894eed)
(k 0xbb74c14f30ad689ba3996e61a1f013dc6496e3b42535d5a35d3b190e76b84a93ae737d766196a769a22830135d0f3ccf72d54e5b0f3808e66390a132f35b96a5e85dbcd0f41d3a13a9929d5ae1)))
(b 117
(k 0x1956e3726cad3c4e116c88a1e85a06829e26f879dccb64445b354ff37e02a7071809ce1be711952b1c29943de6349ae9d)
(k 0x4cc3c9d384f11ae4053343d434e9c470887a74ad6b842b5c9d7396a78a044c96e08173b5cb537d3a7897b0720e9ba228297a809e2c7))))))))))⟩⟩⟩⟩,
⟨⟨⟨(b 122
(b 164
(b 96
(b 107
(k 0x1b4732125d9a2752449ea2a68a0273a0a859fc44dee7392a889a28eb340a67d9e9a239a129d)
(k 0xf32eccd424a11124e9aa8c99a27af784933225a2b539c6a8a69e8b4c2e124147f225a20eaa14443938c611fc6b275ceb9))
(b 132
(k 0x82ad4e52ecaf0e55293a4d9431d0a15c9ca83)
(k 0x4f1fcbf28441a3a3692233a263fcf42adb25a942829123c94a2fc752457666c5482976749ee6a829a74911ca7f1cd56e71415d90a4893a216b92957e3fa2709)))
(b 174
(b 163
(k 0x2253147d070c1a3a631304ec4e8e99a0a085d1e2633b341ce269d55851d829d4f57297)
(k 0x172019b05762fa74267055c9569ea5caf74c0442d764baca83882c061a9095d4cd71635554355b35d69594accf626f3))
(b 169
(k 0x60ba4f54f51d2fc44ca5c88a68ea1a60c5427542609760fe7b224968fe93a5d5657b9c44c7f4b9061fe3ad12d29c942558921132d2ad22578af2aca566827626b5244a12bcfedf)
(k 0x39cf537ce5085b652d295ea79a1a72abced414369e65c9ce5095e529d27682952f153ccc137c9d2bdeae302adbe7f85a22a09da1be55a830b294bb36dea364c14c455a2e9720deecd))))
(b 98
(b 156
(b 132
(k 0xdb5d9664ebe45994e9682ed3ae551c42d3abf7cc150f13982a167bc2414a6ba75763a91a8c9aa5498e7b95f01)
(b 157
(k 0x7eb3404a728cbb)
(k 0x40486a72cc5761653acb090404f69d214a92cd8242d015948f395055d853c04b351c7c033ba6f2f938cb38a8466129d29c6d1e4bf28e02d704263b0b79855b34a72bdee7299f0f)))
(b 162
(b 146
(k 0x44e024b95242ae4ab1fcb4a9271a423fa72b3)
(k 0x1fe2a532cd594e4475a25797e17f3910cb32bab2083b8d668090cb928e8217f150435997ed17ca0c484b357852afcaf44c29886318d63de26b371a722d27d524d14e60217f152ec28ee38aacdf297))
(b 164
(k 0x6712e99acabb1fcbf2cc2ee2a4c98e14d66cb0975d93a59b5c59852b04a92fc8f94ab3419565784e982a52ac72aed492bc2493a1d8da308ca31acd2ed1)
(b 176
(k 0xb345591424e9172146e95d91eb297e87c040b34bc1642809ce6f86fd55114b59aed)
(k 0x668a6b92ecb328caf2027bb4419aed5c9a229cf3598fe57b7c454272d180b04d937dd251899aed3b41d0f44de60d183a0c272c168a1e65a1651a5def09)))))
(b 102
(b 162
(b 111
(k 0x1598a92f2d4748315e11c8338c37410a2b8d2d17c66293152bd2e7f1598392e2828335e16a2a221ef211e70b4462add)
(k 0x12d3748333c04b57a0c474b4970d8cf52467a926da0d4525d216eaec7f0476ca3a50932216af5651d678af1498a9327f0852962add4bad4e7))
(b 82
(k 0xd57b8924e97eaf0833ae7a969da3a8ef3cdba7399a106ef3ad4ebb0c2508f23a9126684bb44ed3cce5284fe6c99e0f2eb284e533d4eb5)
(b 186
(k 0x7f2fc87a82af2cccd2ec41a7683a3eaec2440576445013fad26899aaa84baeceb6061222280c4d4e3b)
(k 0xbeb2b307f17ca15995e6791d010c2719422d55e66857ad5560beb541512970216e359c15db0d0857197e197013a55e6d99e5d966eb))))
(b 82
(b 120
(k 0x60c04f30275ea977b9e6679cab50455ca759ef3d7ca2e869ea79819bcce50bb7cbae16af3b40d172c752d45d0d7c9da1f305484db234cf7a85dc2d05404f33b5d6a5)
(b 104
(b 84
(k 0x25ac137c991d66abb51d1727790b11dd6769ca7b9bed1)
(b 78
(k 0x505173e5135351d1a2df13a5ca164050b41582429daeb)
(k 0x2b9831d4b4a10cc831d607cae5d652b44f26ca3210b5cb44bb4e90a2b06f9e51968876b7d1d2848366a9a1055290ad10b930602859569d3648fa0a729da85aedd643)))
(b 113
(b 129
(k 0x1f4d11be899d6ed3e517)
(k 0xd6df345193dc2ac6d6a88abac6d7c8d6af2ec80ae27b885bd4f98ca9a7284065a471941708c6b31c530bdd69d014cbb01082f96593a1be9d524f9485ea768532bc274d59cc04329eef9445a27f))
(b 109
(k 0x1d663be52b1ee419424a8d64b1012998ea50539e9326f9ea688d70b)
(k 0xf97ba750114c85216cd19a529ba4e892bb38ccb0689d5f20d6a51b5ba419ee0e7558fb013e4e93dd9a304a139c531acc73dd3ab9)))))
(b 86
(b 120
(k 0x68be48f0f94e9522ecce4b859bbd1e6b45ced080ab7690da4215301565213599e4ccf345cdb5a5454844b1adba36d154150b33cb4acdf2f5)
(k 0xaf4742ed5e25be4433741bf093e5726e95e671722d225c05f26e966425bed145c5c95e2bcb97c9ba1acaf1e6908d6dd29235be49d59bd403a57659b45f2478ee3a0eb44b449923dbea7))
(k 0x4253265de517109308fe669bad11c66e9aa8593af5032bb5c6b30ed8ba120b8d6202cb7a885a7509225a2b91da679824ca3e5c8892e5093dceb2ada2a7)))))),
(b 170
(b 94
(b 102
(k 0xf115a45ab2cf3ccd94a50539c9712e444fd6c8ca9086cb4d9e504cf444a547cf148dbebd)
(k 0x5291e788b96699e246af4b99270de415e970ceb219233a0982569112bccd404c93042b5f6788f157d06e3171921235ea22d92e42ad826797acd3c5fa5a82e52f3b3c4cf738c12a51729))
(b 204
(b 82
(k 0x7568b3d6a0cf9fb2d76f1304d90795cb344459e6f8666c9de116cb144654154650873aec7d9ded1218a335af41986585ebb334792d82f568792ed460bb73b641e59ed121517454a12b486af)
(b 159
(k 0x4a50d14cdf3246fc5c222df65ada5c992d105db7cd32be7ea3)
(b 109
(k 0x11161cb4a30b351992a5043135fa599721b2e72ce22bb0acab49b10cc945cc6cf)
(k 0x444e125a4494a60b34cf057458e61cca31dc5722c66778a6218d6146d31cc6b25852a2d8110c51aec45946cf4b4c6bd))))
(b 194
(b 132
(k 0x4143c505445a6579726792ccb10d82a025799a9da476d0f14b97603c8cd5f0d679820af86dc467bed1128cef5e99a7b)
(k 0x12c7b30c90ab4b30dc8f166bca2a909ce3d8435ce6c916bd404cd61dc46494688916398d63d828cc66587c8f1ed5e809e359))
(b 74
(k 0x25c8f4a4599128f88b4459e4b845966cb2e5e2d117d78a1a6ca024b8cf0ca598f12b497565977d31a9aa303c51140505386fb0d5a48f68a527b)
(k 0xaec0433466b8b0ccf3c47317a9499a479b2be9ed79088b34f1b8878df5a2b695ca3)))))
(b 176
(b 144
(b 82
(k 0x32de27da32df20ab6aeab2af60d15cc14af999d2196d18881ce0ae728d572d26c2e5fa2f63279a22828c12e5cf4d)
(b 146
(k 0x25acb1fa969e25ca6688b44ab4d4530bd7d854d35abb2de28fc5c1e28319878ae52655936358a765)
(k 0xb9234b33ecf3414fd11752a3e14a94b06babe9e28b01bd26b912c632c4af9485b566d318da29b105a59ce2cd46baa2a35aca4d88b66c6b26c5ed624592da32d)))
(b 194
(b 132
(b 94
(k 0x1f6af304e94448c9e282a56202a33ec8f998fb13445a96420cb655352723e22bd111829e25799a4a9aeb9)
(b 82
(k 0x7d9a6bd44444576678f2af0cf224bd23a8cb90da8281be44a15e8af111808f24723c9b224865c85ca24e30679d5e2af17dc415e976583288e975e8b8bc59e6b)
(k 0x4590caf1cc414f1b8a828c9ac2ce226b8bd5c9f6608f133d5e4592c194892d9864593620abd33cf14fdf76d)))
(b 228
(k 0xdf22c1befb4996231a0a2f4cb45c5c37eda35823b9cb549916a3045b2cd337d7a5c9d26a99ac30b9414d58099e222829461bb9d212b48b09773a9690bed7a7196528c970e7b2aecb92b5e27b)
(b 204
(k 0xfb4995f17057d5d11739328a95a459ec6f91666b0c8a87891dbe4c966a3)
(b 108
(k 0x22d651ac116fb5eb0cb2b467b15eb68960bedf2d48b498f6a3)
(k 0x66b0c8b23cc92cc24cb62591659a8c19a2e0b91615e7b3c48b5191e3721c3ed160935eb9c7d32d15264b317d460d6bd3358628c990a32ad7a78b9c8b454f697)))))
(b 204
(b 146
(k 0x1ed3378c5c2f62f632672b1657499ebda7e8b9c2999e2fb51c3c5a311)
(b 122
(k 0x1a28908b7d92a51af49a8a64c9cec89a2af)
(k 0x3c55ed1045d16e36d4a4a345c2f5a267996959c615f290cf669c6d121d654d9af5d01b57a22036a31767899ed114d113587dbc4679fa739aab1972af444f74d)))
(b 94
(k 0x58917352e27db7d290a3bea522aefb26cb92c5a35d0f335afa17a6bb452928e463453358cfb55cab26cd74a5e22b52928d7d01e4d6f15c94a57b46234d)
(k 0x5d7106c4b19a88b0cdf21cb88c35e535444f123d651ec33cc69a9e2b28f61113dbc4cf3ce9ad1bea526b)))))
(b 182
(b 194
(b 179
(k 0x1619fc148cb7d150fb3ddbe64ace8a967410f778a0a505f65a966a799695a1f59)
(b 197
(k 0x1e3013dc679ee7896665bed152027d97a519de0a9b2eda8b2c40eab9399edbb05)
(b 215
(k 0x11903067f0b47dce78a566b9ab01374cf2cd15060af5ce6b9e2acc14f710160a0a7b966119194f76fb4c1833f808ca479ee5ab9d7a788af23d9e1566ec5596fb)
(k 0x465deacc050537482a324091e659bafb232809de6ea7659a8211f6fa32bd32c202d36f9ee599968aaadf61277db9ccb35c22d96dd38e0b7b))))
(b 146
(b 144
(k 0x4ed5e55a1644a22cb334c14cc47da6fb43cb51195ca3e789767ea2301)
(k 0x202a33ecaf444c905ea8ce1809e288d641f6d3809825aab4571e2579de1e255abdfa8f9c2679ee1e2cb39ccd47c5dc06221facd34c2ce3e67a2257af4c1385f741))
(k 0x3068271852b04cb6e99a6783ed6a80982931052d582089a5c15013f52f44596ddb6a2c17afd3ed11a099ac3)))
(k 0x60c044555e24c3f55e6e9ee234d))))⟩,
⟨(b 82
(b 119
(b 108
(k 0x2028f8db0b33cf73a436506989d2488ab41e1add3841b2839e98e81bbc5f55996ada8090130d92a68e9418a9cb54d1c2c740c8299ee71575252d709d282c861afb)
(b 90
(k 0x8f9a2a7364e94e4a12d44054e2b9424f9d25a992ef2642b273649b25a9a225a4f98690a06d1528acb645b2854efb1d2558ea4c942dd)
(k 0xe7295927f2bc913bcb52146b254246d12650539df677837d5e333bd921b2c91cdba9f04ac04e67396a74a3270a26829b2a7)))
(b 155
(b 90
(k 0x5667a9ca9cab0aaa254e669569ca54ad080d25194865aa2bec1beab5391249a623a9325a93e52a8a56bbc2db333cc99588ca448fa21b2d2246f529be4f87bc2d012b47fb650d41556dd)
(b 108
(k 0x8d96b75012bc3ee2a13701689053ee430d29c23e3aa969a8094e83)
(b 117
(k 0x15685a9c9f234af0439f54e46932651c66e93657a725f956093074e53f1f54e9510e4d9c65f880ce4ef2fcfb53a0aa5)
(k 0x105709f63fa9c2c4f24f86eb7c7f1e51355889b7c47d2a809ee7953b341218594ab127dba4a9365aa444f54e12f5292b01465071395395f473c94d829f6132a5254df2adbabf))))
(b 147
(k 0xb5080b7da2a73250d3345396a8990e87a1a1d44490e5faa6a51e63cc66033924c14e73559765094a4f96a56bbc2951baba66294cf2d5274dd014cc9b0d9406b32d5398efb)
(b 131
(k 0x42d76a721f0d22d33214e7414913ec1e49f2b4897da524990a48ad44a9624d9566f80eb0373a0f474e5052b24dbed4e569aebf)
(b 163
(k 0x3ee4ed9464ad13953afc1171932a727d82828b7dc9db2cd08b38d2731e32246af3757e249f65a86ec7caf21c99224b56ca944cd4e8c903294b1374ab10eaf5f96a95)
(b 171
(k 0x24e53bed1921c79214952ecbf12d738a59fdb29da8292a9a24ee75fa32dd09cafcb5719277d96d4650108b55b654112463afcc3495baa5)
(k 0x93c04fb2bcef35c374d780a1aad12a6bafcbb04fe62dd809de1b496a66ef494459be4cb75193995e3757ecd)))))))
(b 94
(b 132
(k 0x28e7bc1d5295414e12b4af099a332d3a45f7da7a6faf492a1a6f97ecf0292bd86a32fb21e5a6e8a60f2bf2bc8720cc94d870c05bea5)
(b 107
(k 0xdaaf254fb374e922e6f9cc12b2d21cda2f9624d9be6eaa42526d7d9beaa8df6e9369c9aec92b47b93d384ad4a4399d280b35de5256d4b55122e81bdd374a5157d86ca1717098ba5ee80cf5ba8b)
(b 147
(k 0x14b3d2d4a90a55397a67becdf2142da7a85a4e79a62b68a52d4ad819beef)
(b 131
(k 0x3a4ad2d48b434bf21503414fb)
(b 155
(k 0x58afc54a5e53a2a0a74a9623e96ca59e95a20ecd2f48d4587b94aa922dbe711ee529b24897a669365f95a99)
(k 0xc726d03099215c66e9166c95e5a832c64992d4d952bdc2a63e7b99a4ca0a7d8c92b49522cfb42af4d7))))))
(b 88
(b 122
(b 111
(k 0x43d0b41c950b58294a83936e30e94a94aaf1255aa32329f624b051e7072ad332bcfb749b224ae32d489254ab4cdeedd)
(k 0x45ac4954899a68ba45ab840e6f70657ba2d011e59a5d9c2ab0f2459c248992a5))
(b 202
(k 0x3447b868acc792edd2a73650120e7b99ebf20e52a068097e06d5a9df032fce35553970b243a5ba7b8feb12026e8669baf741d015899e1e62dba4d9404ab514324da52956f733d4e8b)
(b 132
(k 0x3a5ba92b7c3252d5aa3274880b84e933dbe92906a72fc2497e5497657a0a6784e54f25555d29b)
(k 0x86a825fa6c839ee6e99edf22c57c0c3848b818cf1fcb30fcf724abf4dd94216bf6f8a0a9d166796317))))
(b 144
(k 0x8f9928096d4d18c7320c1a2e93dd06399565eb7c9689686e3e4494a07196acca531a023a4a52acb54067a8b)
(b 158
(k 0x3fc7e8096cb14b470c0ca0b7c5041715c89264519ea5a6fa2e8b)
(b 165
(k 0x5ea2c9b085aaca58099e1328b5e95f6d1ac2d880cb49914abd45962418d62f4a5224af40586678cc68afa908b69aa2e28abd2ed8635852a92e13dcb32ed0516acf81866aace92bc52af48933e5a63)
(k 0x35ac4cd3445da469b40cc30b374a3298864af6026790b3dce92eccf284529667497667d1cc6af09b59a7a57a028198667b5c8b))))))),
(b 109
(b 102
(b 180
(k 0x27678b4cfd454f32c6a99b69b913013b426efd80a1a9496ae712d9eafabaabb0f)
(b 194
(k 0x3149ea3ea39f4d513da0a8e9911f19de2a398ac71d633c991f479356428ac3c9d8275436f4461e3698ae7)
(b 159
(k 0x2363ca8e56a1f3d1478798a3ec846295adf3543ca3e90a1a94a228d88da3d01445aa11cc556b1c8da2e80ac2a794f87a22e7)
(k 0xfb364a51f4890dae72b49d354c50a0c5d81b5a6e7595a444ad528c2368b6405151847e8c31143d214b8d93ec6711c5b1c488afd0f484db3dcec629f68aa226aa1ecf0f99d9f63ecc59ba1f1f))))
(b 192
(k 0x8f1bcdf47cbf294c739c769ae73a1ef10337ca02878d72adce88a5c5b93a274bf78a1ea111e378d69abac0f91999d37558f165b140c59dd1ca580a228fa1efd)
(b 182
(b 228
(k 0x2b444db27383f5b2e73ad4f9d93a99c450f073cfd47898b1bf67687c0412eb555a024294f3adae314ad65873b549d2b51ef1)
(k 0xf144c315e28fb125690121e2687d7c44d41648a08cc5b23d8a2d55d4b96e56cec08f338cc87629925e52e5b95afb08619a7a5296e4b8f68991eeb))
(b 202
(b 177
(k 0x79a37912c7114cd5f5a54b40457dce5f9d72d)
(b 180
(k 0x88a4444501368c53f67632d23633ac7698a489d689196d3)
(k 0x9799e9683ae5e9d534ed32de2629fa29ed7314fd3c6771b075b5cc53f67667c5453de2979fa39ccb53c739b2fd9dc44365fa7c8bf4cd1b3acf37898aa5a5b1f)))
(k 0x47d133acfb274ad2fcfd1e299a5a88a8e1e267485153accf769117e8afa9a90cb4cf53d113f4eb8792f43c314cf4d364315e296bec5b8ceeb222969e29aafe3f79)))))
(b 159
(b 127
(b 113
(k 0x484ab0c79ea42ad284c500b97d17568b6339f694843e42e14ecfb4a52e8b37c3192e102769a73d3ecfa143476f87dd3d8e1122f96d0f484771f6698c2cf1e4a12b516a3)
(k 0x1123ba2d011e41e542c725cfb1f4b92fcf33143b546629f6ab35c245162029125d4f1e4756398aad))
(b 115
(k 0x70bcc50a1ee731c2d51a7394215b914acf690bb4f7)
(b 133
(k 0x125ce458f656af4d729439cad5e94abf08b285ae5298e0fa5b17c7b14d46b71d63ea5287a423098e0274be8b2d9a52105b338c23e98e7b3dd46b5)
(k 0x50c04691e471244c53ccd5046dee90bedc222c8d76ab66aad422d223e91a56a42d71015595a8f97e0f6bf404b5769aec7))))
(b 169
(b 180
(k 0x7b98aab2752f28cd53b45ca7e5e96ae143c142f3659327696e558c563a1e7ed7cb8a6c7ea7695aa687ccc3b50f9e9824ecb52ad5f8b8b994946e7)
(k 0x115bccbd171477d9aead9fa9eaa6a0a2aa539c5e53da0a8e1ceb987cb52927a5a97299a1e769c260a1617260aff0b4dcf732e5218a659473f4acb72e4b50f660b9e2f3b))
(b 179
(b 113
(k 0x4ecd7364ed3850f018996e143dda27ad53650f69a2c9da2e769c2c711775a5e9e9da6cc546ba1e092ad76a52e7)
(k 0x22cf60d9459eccf10589a768fa1ed35192e3b54abd045b64e75e94a2769745ca563ab41ee73aad0f3b4bf07b739ee6794a8aa8da6b713b63a1e29f3d4348f4ec6bafd297393ab9))
(b 164
(b 187
(k 0x9db04c74d5290c7529a650afcb7)
(k 0x6bdb527153bc9969993b1ee97a829a93ae134ccb9e822d6a55a94f735ca332e531b39c147335a95a5c97ea3c545e9828a9ce2b2fb4d4e74a59e0d919aacb72b45b6362662a739f63d9c251ad67717))
(b 119
(b 194
(k 0xe103dad642fb3bcc739c769ce8f0eb87a267b9cf3d1da6990f3eca534d161a67b4c825e428fa26cb6390d43dcea3)
(k 0xf7170e14a636519961cf5b32e2f3b43445df61c2ed30636859cecf0ed709ce488ed51c4c18aab8fa26949797da762e5ce3b433e1e4ea0a8f9f6d325d4737))
(k 0x87a64a339c565d67695b739f67b11eada3e878d939d0f9e86b9f49939d47153dc43ef28b92908f4a5564496a335551705f6399e4e93273a8da737)))))))⟩⟩,
⟨⟨(b 114
(b 109
(b 167
(k 0xe727623b65151b30f2be08ed936e7687a530113b8091f2c53b36c6f6ca1e73cdcfb07daaf3f0773d94aab2c5b24058e0919d9eca32e6fb215416d99edd)
(b 165
(k 0x78b1e4704963a82a5a24d343cdf17155946758cf2d07d769b64e878b1d56999be8f99edd)
(k 0x282e7465110b555a662371955d154ce1a88bc4eb43c39d5699a2a266aca732d3c4cf87bdc73873a8e26769ae4c922a0a1e44e523b52d35cdb5963218ae72654f3b67701)))
(b 133
(b 163
(k 0x33c888a0bed0f96a26ab2c479282758da94a64f1142449325a93a8990a7899ea3)
(k 0x276d54b54107d51a66f1464eb43c78932276ed638de459d613b77cb4f18aa3212d55964c7275cf052b6264ab3762a4e97a788c7374992754139cbd3c4f6fb))
(b 103
(k 0x997bc04fd0ef80a3286a2a7e9baed07b5e95662a2a679bafb36c0f6ab218ae299122acfd35ebe4c9b61130111aa59baab35cde1fb0137616d9)
(k 0x1aefd3dcf143c889e28c9eee73748c9fa82bb407b48aaced7385f3b532709ae58870cccab36d575083da4449224c53c58f01))))
(b 194
(b 109
(b 165
(k 0x6db14a3acc540ce51cfd5736d8a6492ee74cc51b7c18a67519920c5564cea3449a6c718e04980cfd0d4cd19448766fa1ed1)
(b 163
(k 0x1cea3504d3365434cc9937d4b4555957ceb099519ce6f9aa8c9930f)
(k 0xc544c4cd8b3b1cf1914746d3b85a668abc50f1477392287889cfc73947474dc88c3ee227e9cb9d8f53cc59d828d8ee72c6d153cc58cc04eb)))
(b 119
(b 165
(k 0x11269d2c3dd4adf14152b1cdb4cce734425d8e4e9a2cb)
(k 0x1cf0b43c5c61ea09b2629c239ca5244d1314b59dc04eb10f7098a73bdc43d42345a64cd8e769b248836922ab2d5cf05078c0596829a24c9b2116f11dcd94ecdf69899c14f7639254348f1ddcea3))
(b 169
(b 115
(k 0xab284c543c25cb573cec4cdeee10d150c642adce9f98e8c9b691)
(k 0x196fb03edee65459924ba762b24e870d64e74bdc53919cf6c10c54ecfb45a324e9aa489a2b128c1172b42dc29da3248a2a4ca2263808e5f45a8c65becdf2966fb8666315ceb5))
(k 0x87ad4e731c2d597052953b42c156e75c962879ae69888c2d4b43cfb2acdf10565a7a709f66fccc4eda67da3286b1ce75abc4c1))))
(b 146
(b 159
(b 109
(k 0x86b9d0f3dc9f8f24895a4ec049fa669098afb137809128aa768d98a77901435ce90a1ea3)
(k 0x2f42b6028c90a65b1d3343ce708ac35ce272ad2847927602b90a380a367ba2a858dd3de6673a42879f6b5))
(b 169
(k 0x2bc17b592bf426ed5d19039d565ab04913d9aa659460c7b2b9cef5782ae7efb354914454b3b13f304b52ac4e55a4e9a2b973a5713)
(k 0xcf7b95e73bec5789fb04c74cdf687a428ca26dd3bc1fab9739db11)))
(b 202
(b 169
(k 0x11918e56e32acaae99857a8ce1244e74668287bc47e94a459821568b31533658dd16d4f57a2b3b05b56d7d5c91660963504e77b8b55d55d4fd5758d414cd9658ce74fd1936c36d3f6eac65b43d5f13)
(k 0x3d82bcf6d92e49d6ea4245a1efd1ce43ce715ed9385fa8c96a21f13464d955def1115e88a2a32d2116b3387873ae4484f688a66b535c4447b739da6ba1e99abe16f1))
(b 90
(b 226
(b 169
(k 0x25cdd3c52944c4b98214b574ed6a8998a88d7cb117a5a9830b2b26eccc0dd9daacf6e7)
(k 0x1ce63b0455d6a60a666796255becbd3acfd14a7ec44f718e5194a589566b8afb4d112948535ce12ac32e7e7bb1d0d1a7335a9cef1))
(k 0x365fa859ee32df673d0418f3b6587ba95132c6830115751a424e9429998a569622acbd2b57d314404fbab98e998e14bad596f10fb528b53b419e4d5abed136591a739fadd))
k0))))),
(b 76
(b 109
(b 137
(k 0x83a0296bbc46492918852765248be4919ce83c3487a3e7390a8c9229d836cbce72465aff2327f90a869fa13d96bfd3aeb)
(b 107
(k 0x10152b6491274d539d1910139e2e769e6759ee8ca373b06d799b2738931f33c1b5ee679aa249230f)
(k 0x1fed513b6d8da44a52758d58792e990fa4783b9b673a1e63c5c0ee9dc79ceef10d369224ea0cf648d0afd0a16a9d68699eed)))
(b 103
(b 137
(k 0xd58abe5074347c9d68cc444beaeb2a52449d3011297c8e18693a74a0e8c9221b4917f89ebe4fd275d723)
(k 0xab04944956e136c12386a6515444ff70a3e7ebcc26dfa448434da9922556d90ff709b2202e1414d986aa26a9baed))
(b 97
(k 0x650d1949d0db8b9da87cec759fe1c32b45ce786a1e4e9b72d123949f28b8f34ea1e6d87ec8d1739ced43e1b07)
(k 0x101639ce6b8a2ab156768da48a0e4ba24cf1e49d101558653d8ce6791e1c30123c5d43ced839ba296e139c73a0ad706d6b9da3391f0f2765aa1))))
(b 64
(b 146
(k 0x11e70888bb4f739cfd8bd04dd0a53f9c2a6c34122ed3f6be9da3313)
(b 176
(k 0xed3f4913852d3ac8f91e7689133d4d7e9ae759c23f4e14450135d4a53)
(b 156
(k 0x34c29b5ce14046b97245cd723d132155efd096b6d1f3bca526c0e9e8a699)
(b 126
(k 0x265071323d2d35ca507ea0c7d5791e31ca51b533173849b)
(k 0xff171136367aa8a5a77a827b33ce107f8ba768fa7a07b7e94c83821abc9929841d3a7b9ec5e826e8b694a530db3d93a8fcf5fe3f5174f46471ab68fda883fc5c919e93ab4e8e2683)))))
(b 52
(b 146
(k 0x406731741cfd3b4829e6809327ec4ce1)
(b 156
(k 0xab984db44d1f1145295e8fbf44494a0daaf43d053e63e22ea8a7a99e8e2635c5f2d49b6448936e5a99)
(b 126
(k 0x37420e6d5792252bfc2bcc77e9da1fd328cc4d29)
(b 86
(k 0x2bc533b5131141b55e898923fbf5290da7690ac73843f852bbe52488be6e87099c5f245fe2462699)
(k 0xc0bfd0733d511f3294b43f67aa8c4c113817fa261475d2f8f6478a622f133fd656045f574cf1467f93222cb48f59)))))
(b 220
(b 97
(b 40
(k 0xa5194c91b48f37cad3ac4714d33a52419c2519d66f832abc6d2747d384ab2f4a6970df3288e419d65f)
(k 0xfe534b4472243fca69722e949d634a1a1f2e11fc665f0418cd4a478418ccbe239d622eff4a4a320c333ad2e11))
(b 137
(k 0xaf4b98c5f01985cbe239f48f0be3394647b9c450897c9fe239062fa0a77a02c70cfa3ab27583395e274188e2bc830cd2e53)
(k 0x86b4cb904725d3d6985abdd1f3650f8a90d738ff4358ea31d64b50f33d294ed1f8a84062e9763894bdcf3405be0bf1f1fc122d38ba5dceab1072258e6c96ae1)))
(b 232
(b 40
(b 103
(k 0xbc831d61a6ab3cd01364af2d52e8a9be7c97e531fe419be77049385327e8da6c8ee434ed6f97e67)
(b 109
(k 0x33b247b3f4eb11c7fcb4df43418a6727485419928687eb250d369bf1f04eeaf17809e6092e715629a7b23284fd4b5fe75a5c3e4a647a1a6f946cf)
(k 0x7fc7c45d2d7fa5d0521e829f2eb07694d2f0d1e6df)))
(k 0x664ca5ad323e1999226506869eceb1e6568eecf0678684cccc7727ac73f5fe75a5c559065689514cdf12a268b22990699338fd37ceea5))
(b 109
(k 0x11f3d85631a0c99083219560fd7ca1eef35cff2d491434a69705f9d64341a3c3ac531ee2e15aa23ad46479dc3fe2e7c8ee7e86d3fcf941866273176487eafe1a67)
(b 133
(k 0x19d331723cf918e339da3e932418773d89cc5cef5444f5aef929a5c4ee26df0539e83daad32eb0d7b2a2e879d6aa8b2d2ddb0d)
(k 0xa32ac893ccb50b53e9be86bb414df274912868be33b5c18d2e518f64349d2d4653397e99))))))))⟩,
⟨(b 159
(b 192
(k 0x1ec5d96a529566297a8093a8b28c97885a1a5a93a88aedce284b52ccbd17a77a56a4a3a10bb69db754459573aa6bb1ad1741022d46b5979565798a0b65ea8c0b8d05025b55b14977397293)
(b 182
(k 0x1f0cca32b42d5f687a5ea7a0217d796f91e405cf7115c7687d9ee7b405494ed165796616a932ec5095f014ec4fe025a926b3bb5356f9ae1175f176409da7b4ec16d8a932cdcf41)
(b 102
(k 0x5561aca92ebc8bd915a48b5f4a695abe9be459ac7389212f792b4df5a91662a4c4451d46d161771146dbe5784b3853342c8dbb56741)
(k 0x2d4122c23d260d749a748b316b2709662ed1b3b4e1a085dcb46f2bcd71f4e714c6b4bde4ad))))
(b 169
(b 117
(b 204
(b 82
(k 0x4a51742d174b21b2f1ac9fa3adf4444a6165262ea98d68689dd25335ec4ecae3afd088a3a5b6190d446521da43144a11941b2049d13ac18bb9d15)
(k 0x8f1fa2d897a751145ca46b4351537c39caf64a93170fb3184edb516259c221b4945c1039b8ba22e74752d454b6c3017b4919896fd18c8b912df4b51517842d326337d15474d6a3))
(k 0x4742b4436182987c731ec438e91e97d550f5657911d565466b2f28ea7628eb32d10baea3ab6ca517))
(b 194
(k 0x282aca2a73bed3b1337da1e09387af5cea3)
(b 201
(k 0x7b28cc34a422d8651899c551762a2497097739461ee520e7569ee2e87af416d3dbf511949c28a87e98b3f036dc58ae78ba1e93)
(k 0x38445d5e5abecd90939794670a2e8ea5caaaf2aca3a12f1d565468b87b294ad30c859da2f46b37d4aa3a09755b59b4765349))))
(b 119
(b 204
(b 82
(k 0xcc46d177d8285762f76a2c22ebb2b5f6df264769b26093a204694ad764cbf49d93a569114751705b76894a761643434fb1ad76e7)
(k 0x61b9c4b5daa3a52979c26fa24fd45c3f4ed459be709928ba941c2ed51a2e73b3c4adfa398c661a2e858086a498d174b276fd264df7688f4a517043318960ed968cc4b2d8a6c31adcebb))
(b 194
(k 0x16d76908e711d1664b0c08b87a66e705a8cb31ec8785a8ccd94ed0f12d86659321769921a99b9c6151966970dc39d1e12779116499ceed5185db9d0f08f25c7b73b64cb27499a1e8fbed8759)
(k 0x7b49a8cc31263da3686a3ead0dd171f699a3e879da8b873a8cfb49a5c1adf673ca45d85dcd54d26b0f4a5da1fabb4ed0f4a52f6ca6625d2913351b3c8f0edb48d694aedcf11)))
(b 179
(b 94
(k 0x3b65e0ed67a8d297393ab53f4e1)
(k 0xfd2ecd32d50f061cce5a1872d23c6b5549728c45ca5175db9c61a3a949662949abb65e9686ccfcf73bd179d9698793b45d295044a5b2204ed18e82359468baedceaf))
(k 0x21e97bc9ec282bb739f64eb0cb301271fbcd65f673a1ea3))))),
⟨(b 170
(b 102
(k 0xfa79294bf264ab37cc72343dd425291a2d537679e263adc8894219d136f94a7d845c7d0b414a56c9e2758fb39c8b1c51f14c991f59ebd)
(k 0x1427da2d7ad917a889b25a8f2cd17278982a907da94a93798e889325aafc2aabd4a8f208b5ec5df66b8913ecbf23d0d88ab46a9e233e2217aab295f6444f16ba6e3652933ddeb7))
(b 176
(b 146
(k 0x74a231348c44e2274b3474cec5b9d20f6ab0f7115e9116798efb)
(b 114
(k 0xf19a905374f1b28969f5472106ec1556678fb5e90a0a35ea34b978b9c41546428b9789f6c7)
(b 194
(k 0x25d47210569b497485465cb9c1ecda569824690a3c952c71bc25d6214644a5ca51946f304a12557a5486ba23013c572d1)
(k 0x111829e36590932478f3688b898e5fd94a317a78b9c2e4b178b44f74d0888c2b9738a6558de589823e9322e58e033a357ea52b5a29b))))
(b 180
(b 146
(k 0x2b62274a3ebd0f38c8adb9e228fae50f0b76e8a528cb7778b988c2ccf)
(b 202
(k 0x659e6979d301444cf43cf1079ad672a596e8d99e5e8cf8898ef7)
(b 194
(k 0x5ea650123c28d9e60b9c51b1d1103da8ca92b4b13060ad1)
(k 0x1659ce85351ee829bb170c1aaa6c6b3bcaa9ba518a377a66444ef374c78badc6384cb74a331d6e67982359a2375293a4d132ccf3c467a8d175d))))
(b 182
(b 146
(k 0x1830b47d1943c376768f860d5d394451f8cc041a4f7558ad146a0a222831f4455a5a99e7b16ef75e9bafb)
(b 114
(k 0x39e02d91e4d70f736516639cefb3747d86caad594bcc777a42222a547cab2d4c73edbb05)
(b 194
(k 0x7b9f682d6487a227da0a42cfb3c505446b28b2e41f705304a15e97299a22e70bd3d99646982549e26a942c7)
(k 0x1ee0278cf48297a7899e65a0219f114067a6390b0b56ea23052c4222cf3356a6ebec15705609aa6596a58a5278c06da8b))))
(k 0x96c651b43cf32dcf742c7b9f6a68f69aaca92a5a1f692cb54d32e0b214a41ecb763a36276df28c97344c185a525899e7d882adcdf3443de7a6fca622ef))))),
(b 102
(b 146
(k 0x48c9d39c27c353b3b50f3fc505e29da468793b010a13894e438b63c93ab5)
(b 176
(k 0x31d4941cfb4b52f14796a8aac8ab3c54520e78b1e9ae7)
(b 216
(k 0xeee731c373ec2adce6390e53853a24dd9e8fb13c773760633018b9c9d486f21ba826e87e438655396c1b88dad42b4943b204fa44477195320e4b5494815054e20681314b53ed8e47)
(b 196
(k 0x3dce7375210dd29)
(k 0x282a72dcc70ff6c8ee8089e4ee541b94e4f59529d29534dd2d98e1d81956a7f3fc3167694c0439d6b2523db448cff44a1e5ba0609d9ff2acfcf54d4a521bc93b0c59dbfd29928485f67fd368345)))))
(b 108
(b 165
(k 0x83a653120cc73243340d2105b4667d97932c3)
(k 0x40473a5e9151cff43c6d0f1869063b4ef3dcff2467b5f40cc310d8aa0e76a1e64a72819ef4d1f280986879da78a0e0c55aa647d2952131c9164925404a723c9141a073b))
(b 114
(b 153
(k 0x15960c43d4147f067f374ff1075d94213b416b98e6d96a4050f48cff245575f20683a827b8de3ddb204f6bbc50786d340b6bb80a4a6c9b65a9224048d364b547c9205b55a3d8b3b2766da0e63a36fb)
(b 125
(k 0x48cc536d1f4345361af10b54c91efb)
(b 97
(k 0x4ecb147cf92750321e94bdc5dc1cdb0ae3293a36d1e5a8feff434274d9a598a5da0efb)
(k 0xff47ccd0d364fb3dcdb13b6ca1e919227d98a7d1fc4894241d4b434db3ed1e314fb214913e88323424a4443cb6869f68f29841d1e6d924d72ac7b9fe7db143fa9a7da84df15))))
(b 104
(k 0x11b264f75aa9a379be7f1b41b5013ed561beb523c44c054d3ecfec504720cda2da41bfc80b7d590ccfb1b91e4a4d90dcf13e50715d4d3ecb6bb)
(b 110
(k 0x264ae3eb246f32a2ba826e96c6297616cc92b922370913ed3273857d76e7654990ab7f9226296b3b9e8f7274e73ec91434c52d69a4f037aad9213b80a1aab2d5ce6193a7f)
(k 0x3edba0df2daec9d4784cb14fec3))))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40100100000000000000000000000000000000, 0x40000000000000000000000004004004104d0010410000000000000000000000000000) :=
(b 184
(b 133
(b 94
(b 146
worker1.2.2.2.2.2
(b 114
worker2.2.2.2.1
worker2.1.1.2.1))
(b 114
worker2.2.2.2.2.2
(b 100
(b 122
worker2.2.2.1.2
(b 90
worker0.2.1.1.1
worker0.1.1.1.2))
worker3.1.1.2.2)))
(b 151
(b 100
(b 122
worker1.2.1.2.2
(b 146
worker0.2.2.1.1
(b 170
worker2.1.2.1.2
(b 186
worker2.2.2.1.1
(b 194
worker1.1.2.1.2
worker1.1.2.2.2.2)))))
(b 94
(b 127
worker1.2.2.1.1
(b 109
worker0.1.2.2.1
worker1.1.1.2.1))
(b 82
(b 109
(b 127
worker2.2.2.2.2.1
(b 182
worker3.2.2.2.2.2
(b 83
worker0.2.2.2.2.2
(b 204
worker1.2.2.2.2.1
worker3.1.1.1.1))))
(b 127
worker0.2.2.2.1
(b 121
worker1.2.1.1.2
(b 115
worker3.1.2.2.2.2
worker2.2.1.2.2.1))))
worker1.1.2.1.1)))
(b 127
(b 82
(b 169
worker0.1.1.2.2
worker2.1.2.2.1)
(b 94
worker0.1.1.2.1
(b 100
worker2.1.1.1.1
worker1.1.2.2.2.1)))
(b 157
(b 115
worker3.1.1.1.2
(b 121
worker3.2.1.2.1
worker1.2.1.1.1))
(b 121
(b 163
worker0.1.2.1.1
worker1.1.2.2.1)
worker0.2.2.1.2)))))
(b 100
(b 190
(b 151
worker3.1.2.2.1
(b 157
worker2.2.1.1.1
(b 133
worker1.2.2.1.2
worker2.1.1.1.2)))
(b 202
(b 157
worker0.2.1.2.2
(b 163
worker2.1.2.1.1
(b 169
worker1.1.1.1.2
worker0.1.2.2.2.2)))
(b 151
(b 164
worker2.1.2.2.2.2
(b 170
worker3.2.2.2.1
worker3.1.1.2.1))
(b 157
worker3.2.1.1.2
(b 163
worker1.2.2.2.1
(b 133
worker2.2.1.1.2
worker1.1.1.2.2))))))
(b 94
(b 196
(b 151
(b 170
worker3.2.1.2.2
(b 164
worker0.2.2.2.2.1
(b 182
worker3.2.2.1.1
worker2.1.2.2.2.1)))
(b 133
(b 157
worker3.2.2.2.2.1
worker1.1.1.1.1)
(b 157
worker0.1.1.1.1
(b 127
(b 169
worker0.2.1.1.2
worker2.2.1.2.1)
worker0.1.2.1.2))))
(b 151
(b 114
worker3.2.2.1.2
worker3.1.2.1.1)
(b 133
worker2.2.1.2.2.2
(b 157
worker3.1.2.2.2.1
worker2.1.1.2.2))))
(b 133
worker3.2.1.1.1
(b 127
worker0.1.2.2.2.1
(b 151
worker0.2.1.2.1
(b 121
worker3.1.2.1.2
worker1.2.1.2.1)))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closed0

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4.result
