import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3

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

private def cellTable : Nat := 0x86c32170a84c220f0682c12070280c01fefe7ebf1f6fa7cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab154a853a994aa451a8942a04fa793a9c4da69329849a49208e46a3112884321106823f9f8fa7c3d9e8f2783b9d4e873391c4e06f371acd4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190b8582a14098482210078381a0c058281208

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
private theorem worker0 : (((ClosedState 279 (0x80000060001200400000000000000000000000000000, 0x40000000000000000000000000000800028ca980000000000000000000000000000000) ∧
(ClosedState 279 (0x260000280000004000000000000000000000000, 0x40000000000000000000000000000000028da108420000000000000000000000000000) ∧
ClosedState 279 (0x260000200000004000000000000000000000000, 0x4000000000000000000000000000000002cda188420000000000000000000000000000))) ∧
(ClosedState 279 (0x2060001200400000000000000000000000000000, 0x40000000000000000000000000800800028ca180800000000000000000000000000000) ∧
(ClosedState 279 (0x800000600002000a0000000000000000000000000000, 0x40000000000000000000000020000a0002aca188400000080000000000000000000000) ∧
ClosedState 279 (0x2060000208010000000000000000000000000000, 0x40000000000000000000000000000000028ca592480000000000000000000000000000)))) ∧
((ClosedState 279 (0x260400200000004000000000000000000000000, 0x40000000000000000000000000000000028ca188420000000000000000000000000000) ∧
(ClosedState 279 (0x800000602002000a0000000000000000000000000000, 0x40000000000000000000000000000800028ca188400000000000000000000000000000) ∧
ClosedState 279 (0x2060001200c00000000000000000000000000000, 0x40000000000000000000000000800800028ca180000000000000000000000000000000))) ∧
(ClosedState 279 (0x2061000208000400000000000000000000000000, 0x4000000000000000000000000000000002cca592490000000000000000000000000000) ∧
(ClosedState 279 (0x80000020008000600002000a0000000000000000000000000000, 0x40000000000000000000000008800888028ca188400000000000000000000000000000) ∧
ClosedState 279 (0x800200600002000a0000000000000000000000000000, 0x4000000000000000000000000000080002aca188400000000000000000000000000000))))) :=
⟨⟨⟨(b 119
(b 155
(k 0x14585ac54324e50d4a2c5925cc53e86a52862bd62b974cb45a8a1c95735514a2d7275cc2424e4a43562bd90da88b962c5acb25ad1a4ed6b3eac64e29451a14a0ad45164a4f6476b17792cee8615c96d0c5a69eb13a61edb24e25ec924b3b46859a342bad444ae6ce43486e4466abc2bb1c4bd670faa859b0573196a514149849cec455285b46ae686f1)
(b 187
(k 0x37488b4ca08c769d4489c6469d1444682bd9094656603759b6e8a51497d8d272a5a642c98e7ca989ad4788bda28c7698a52e4a2b6c85b4d324641b7116ea33692134514585b4d6b652b2528bb87881123bb8a9849ad675a8c742d5c94925b4931a8853bc459c268a1b6e98cd24a28a75296955488d057242c919195aa95b62041de22991a634d3226572750a6a8f66a51a6534935dad6273b16a3c5a6214a2e0e962f416b1f7890f5edd45ed24bb488a3cc4b5c9c8f90bbca46b512760a15b6197e7cee2623e6ce3289d350f48d722ec428b3548b35ecc43b911a39137dcec8cd3d4b2d)
(b 99
(k 0x1552533106196be43e9a711141858f914e5ae1b118992316baac34b4c444ee1b1378a4c69866c4ea2434ba22496c0c88922cd52859a5ca50772ca14aba45b64ec88cc4888a5e2cb36d4c8d31a6a7151699dc52cb27d58abc59853966e91224bcfb0d8493121aa723e4c61ab3788dd12228b0b869dc8696b48acdb6bd0d3d9848bc497854cb616d3b9885cc69644434e237518c4cc2c2cac5923c4cd276991a629b773a8b9d35030b89b1cd79116996b5e90914169b5e7d0bb4b19ac98592d25a390b222c96d3493408c142c2c88c7db61f496abc29cfac9106db0c94491148b4d6327)
(b 91
(k 0x28cbb0f15cb3488b242a57232430cb59a81a14458b30f68b0c94cd4485861969514c94e0b9d84cb2d5236e0642c969ec91a1b310dd4362696c459aaf15258eae2a46ea2c659f6925390b147b32aa55da7599d9731768121655eb33b2aea9968abc4cabcb59a44c69a4b2d81c3c859161f6762cd3244425e1af166886a5d410ff09538f351488911799230eb8385a3c48cc6a72ce5abd)
(k 0x35c34d321e435e2265a77319a9112249c93ced1a524aaced7a87ae42d927156c7276af46b242e6223e5b6132b9788513677f36c4eccd88a6496ac44597f3e9b6335324b5636d578b92043a65ab136e1e12d8fe5c8125adb2765d65ab1938dd2ae8d1528125ab11a6204ab731f34b11ac96393b24e2bd9a9119a43c46c9d7231c5cc9da77313254488d64b6265f648b249d878b355e2769963a1f133ad4cab8b2bc59a5c8cda58cd2ae66a35924b496ae5b61f45ea443a90f4cae459b24db21236ef22e48696b59bc469b6eaa7cd24638af6dd5ec6324698db2f4fb492062a52746893b06162a5021bc799f57b2d1920e572072b93a8f14083a9e41cae57aa70c94bec6292b95ea645395e2bcfa488996491f5cb36e685)))))
(b 111
(b 99
(k 0x42c2e5e22c66648cabc46c627c96c469e2af1111f7895788a34888b34fc2d9a8505cc45a6444265a65c95b3b1890509738acc38b743aa9cb21d43084f9850aa566abc0f69f3e88d538610fa1f526db2956613f4b0f620f0b24cc2a513e8d668715cb543e849668568e52248c3ecb466b7448b4cea26ed32824ded7054689f16b85acdb6194449ec488354490ad358c9c888dd28a918710b28599a9d9a24448a14469227159af44886d1661b86d2ccc6710911b9648914ecd4692312648eea370da4498d321643292744cccf9588970ead5075668b29126442ac449875bb8b19da2616c7)
(b 155
(k 0x55482db442e1b51057acd1ac721a37612e108da0896d05632721625e1e375c242c70aaa4f2178d19a7b246f129d5e384928e18c89f479192332557df434e4a13ee18cdb492a333d24e92cb49285cc3de669bc4b75914e554a7a14b3b1ea2554aaa7c84cf45cbc5c26d1e25790d638db24a8d1b6b1939c2fb2d62cc4fab5b642c79914aa8bb9450acd5287d21a6d08559c9d62d5)
(b 91
(k 0x20c2beb24ecc2b321ed31a62cd86f30e1388dd21ed317af32b6b21b4e12c70f4888929ead6aa9c598e1aa89f0a8c454e55e3227de6851e755ac8a7a9c266af9317af325229d0b0b488ad1061b54e3d8835b86147ca4798ad5389141d54858ad52cabbcca7c64c22dc41a9c9213eb325a8324611e66a728a15aacd)
(b 179
(k 0x12d10acd14e0daa730491669c319a3377f6b939d43b8f3598b36e8b35c92d638750853d89724dac1e4ea424b91e671429b43e91142b554ebd10a24f0ba490d2474d4f493c2448927b9931abc454e634565bb3d3ec6ec458618ebd53e5ab1)
(b 195
(k 0x1f4b5b6c3891234eb24edb349df631d228d093a354e2beb21f5b3167277d8590b353a5b2748ac45693b173273355e0629915b9718e515335507d5792d93ac466997708cd4b58e3364f6b2d8af172e1226c725b277d96b0cab11a665c5cac64e4518e5ae4ecd488668cda7a3466d8c589f466ab5aa752922e4a4a5a9123e56b548a3e43554eab846ae69245b18a717299233494b69e23459b0c88cb549938d52d64885f6aa345c8d357a659a85)
(k 0x1baaf0b9b5a9c6999705cb84b76b1a6fb9d8c7618b7668d3282212554e38fb596c638b95e9b44dce29153a345c85b578a72e5c20b3655645ca458e87a64598d5668751e7593541c6d6564925d522155aa8d538b91c2a714f7d13f590b9b6a45322e44fb74a89416ea9ca8accd3a492f19a4454f55424db14e1658e99ab8b925a53d444cb1c2458e51456cb43ec35aa2e447b1cdb7717ba28ba2d60b244d5468b729c3aabd32cd06d5c98e4346abcd4e24566bd12212235572a722937668d511b669d4f3186915e91b4c9b76326e6bc79d9cb5cdd1a5456228a5164b592ef415ae166dc9ee685))))))
(b 103
(b 147
(k 0x31c88a9c5a50d88ae449dba1c3455395521b115c93348d873728a5159a335ba8c9255c857d15234354e2671163c248f8a7b362221e4c63eb9a294307d87a3f455985c85cd666643e4a47de78f91899cc438447d964a94da49888f88d4412333c7c8d8ef11e22cdba48c6cc3572db)
(k 0xcd26ea7122c72822aca0a9cdab9129a29ba42488a4453829ceb4136966b9b287d07d36d145cc643eb7478b1c4b8888e5728f0675c97778986b3b9a14798b32a8b31bb45a588f236b3488b36d8a33574f132265166514e2ac91a9cda48d96265665528a514a0a3c81cb4da36566855cd0c5ad86154b99f442945b5cdd4e4b410a7178a458e5544b5164b6aa6d0489453736dac50efe25bafbb94359a15733318657919668db1f72d28a515225147da44e34b28a50e5b2715f1959857acd4e52c59b0c59a458eb5172172a7788b91730936c6e8dd0a736e34fa4dd1e3cd663ce8b73428b325a550b396a4425a3932cb378ae42cd72dba1879acc3e98e5cd4f091e263cb46e90b63cdc146a778a5a65966b99992d186752e72f25b4318623e5af326e96c648894548de242e6e222f396a9d4b0f))
(b 99
(b 155
(k 0xaaabc78c2c69ac47892769ebc34d5234caf24ac746869bc5321bae958d2c4b5966e95125ad566871246770faaf69a944661229ea910a6da192d25b1f2cf0d48c96853b650a505260fa3157ba50546861b1d32b90da3561a296465ac1651a1723c68b25a1a4c4f8c32c90b56abca1857d052db5c9c52836ae53ed55993d172464fa9f172af3edba3a446db42928592d0c4364a96c9da6db)
(b 167
(b 121
(k 0x6b0ef232866a9519395124f2db88d5464a7ae527a2acc464b24090b1de8652c74a464ed314b6a81e91ab357888db64edd)
(k 0xa8977a1acca5a0c42b1c968c71f5a7270af668b994d9bb4e4e0d31ea44cbc4d8e751a62c6f1a5963899312870316363ddd135c92710e225a77319a245a74b28a5cec68193193ae4a88dd24ee984874c9da6129a8a9c1c566c77894950e5baf1c8a71e2932264b4506ea855cd0c2cabc89810d8d722e59ac7bf94725b9b0e98489169d2c969a6599631c8b3223092472d538b4e4e96b9a78cd24c18abc7fac6c72b219b59b5c9e6e8d0fb968af6687d6e8af20da634c4dc69b350b5122266abcd5539732c7378c8d328b090fb2d1865ad9a2e71169cde4e34c552aa5365ad78d34cee69121658e67372e65ae5b1363a04a8919579ba4448cabda62cc81abca0d0d723c43e6ab4b2c7371a62b50209ad354a0691166045a691ae478c4d8e99))
(k 0xf119a29f1169852aa572852762059a334be1a70da59112f6cd5388d5c8a5c1632af216538ad8c8a7c6696234a49733b9b4bfaa488ced734319652d9a2ce6e618b1066dce13052ca5cc4fd966e176970b699095cc9c5ccb9059aba6737889314dc58d2e16c7)))
(b 91
(k 0xf10f166a1434e22919098cd0c618f3409529d869a9d1966abc37612e1123788f142878ae434ec65668a9492d8c8f1106b1919dc4785164b2fbe891c96b27da0685a18c31baf314360b4cb310d78b355e4b4cb2064b4bb943b1c641b53f0d74ae427e1285b34b4b0d056a923246b91874b0da48d9a4f5bb0970c1c618c31ab073cd6630c96c1cdb6990740cb730d5a2dcad3554e354889b4848e989a5bb72aaf32224bcad74c6425f0974c1d9a1fca1962a31598892d98a466e97652488a2c88a6470c1c58cb5461e2a74b5aa6d22232f136ab34bb8f128a6ea7aa4b494fa89138693f039cb92558dde5a91c0d730f)
(b 95
(b 147
(k 0x91132c707d4c8cd5985a6229163c2466849aed6642e461b44586b4ca458ef122222325b49598c8f124e7d18f3791b0c6387d187373a87d15188cdd4b18691468a8cdc1f59aaf4083eb0562d3137888d351cb596e4e24d524dc34cd19f44327488a32832710a639b5620c4a3b34639b532b9)
(k 0x20440e7caba8b771722e6b2516d727122cd10b84861a06e64b469da469d44acd5e6e235726d9651e3571032d10b668aa34c78c2d23731a625b11b490d18f59abcdc88ae4bf96b4c90313172db328f113788ae463c4ceb532b214fabb1ca2a072d488c78996f34db625a8f1534548c329234c9b5135cd0c638ea34d622cc2f93748b1d024b6264b44b6225f5cccc4c8da2c64e3c4235e2c113d78b0cfa21af11a70b29e5dc7a42a3469ac69622c82abc93951564b60ab1fa3886bc5f65fe068d127354852246a9b5d282ac57250c4f95547c349dc645564b232162bcbcd0c85c9d8225b035d9aab3077bc95924a4f24765938bb87b4db707))
(k 0x16488b1c425964ed8ed3196db1c252c206d6af18727598850faaf20f276988fc458ec110a132652a2bba14edb2636e0f0f20ec73695121f4918ec332f07549412a2932221549b96e8e544feaf21ac72b30f9d8a3c8cd320f4143441e12e92ce63e129bdae4eb9))))))),
⟨(b 132
(b 116
(k 0x20f2d0696bcd41097595d54535510cb9ad0cbcc056a26e5a4bc84fde69663197759aad62e2a25f43656e9119bb9d24d48caecf643ca7c1c5dd0e5a142c32beab6c8bb578a511929afda1ad53e55418cdb071431b954285aa65143c5ad4aa88cd0ce2a565c94c687b14a67646b5578a1c95b222e50e2645ca1c66973565c145a8b58294d1328bc05d20f6fb202c755831ad4a5a9470d558f9738bbed8628b4b1512fc049abf4c34f89d1ae25246551aea1994a19812f905a587b6b96563ad45590f6ba959731)
(b 121
(b 112
(k 0x2bd7b22f35263431af0f1198bad69f2321c5321c54a1a419e1d435aaec98939a18a5a55ab1b2aa366b59a8c19c6630d107968b5107389de6a20f5f4655e15f83b1450e0ea5878a514338ad44fa55ab25)
(k 0x8bc144e9a44f5d30f10e2944f9ea4c5687b52abc328a29f62e2456a13f2547d2a0e33b5cc3897348a94b3848c7e56b520a496aa46e6224a8f58c5daebd0ca1b56241d5a14489a254a2e71f16b2b0aa3a4ca1c52a07f929c55b431d252ce22971b4ac5d7ad520a928f913f25a198713f6b2630d2be50ece12d1fa3c3e84948a8e57258784f9b44788b56a04568558d8b7092fd95a457a14b5518c8d92d56be483a1c4d60a7b1259c8832deada292583a329f578526829f16f3180b14389152f31f4655a244489c4b11124f4e29d8b92511ab1838a1ab40ee919caf4468afc95b22448da334923f5f56abd8a15ee93146c8a2c7d3e710be5d41dc6e5957ab56ac3))
(b 106
(k 0x3166f2516a122c50aeb598856abe4b2d0b22c4a5ad4a9b1522314a5dd63649492d7d5b3d1554194b2727ea32e99e85b1de52e629d2c63ea84232e9a5ad449542a54f91924b1f119bf91f98d2ca1bf5f63ec50d0cafc1c92ad43e895a24ce53d06a596b5447e562932ba28a5c6e7a287378ca4653e5a2f44acbf2d92b6445e3652d5245c1aa857a1749f26f2526a4d696e90e2fb5a892cb58a494a5ba54acb)
(k 0x3148ba964ec5dc5e32cb0cb5ab1c628c5256c7438ad355f24949296483aed9621ebd16f2b15731246f90f641c226366714652e6283112144c2ad5bb548da1a46c6bc366221e6905f48d0e4acb52cb44f9172a32b15f3116a1c54b3d262c56b898e0c9d2625e5435dad486b15964f45dc5c9591b9ebe45d863808b79699657cc58e15e9d254b52562b43488344cad6ea56ac4c9e97910d52af43b92316b1f5e98b3120e62857cd52b2bf1f5ec95ae43c8f97912f2d20ea1cf50e0911fcb5572527a2b56f316393d31c4556eb1d0c3d8bd34869a1c7c50df610b1f5bcc5aafd))))
(b 142
(k 0x2971d1398d94b8eb9446d86dd25a8994b1319fa44a9cb63a29f2d4e586c722652d7a23f312273722626d2f1d688db25a4f54e2153ec9106438bac6d2e48ca1a7b1b53b45ca1b7252f44aa364fb25ba50c48dac4a921728956dd3c89a5b1b26e47db63265b253cca892d10615d234f25b1b3cca1c952e2a6953248da956f1d679712425d6a69716e2376543c4c9291d5b91d23b254b92d4fb244392528673242872872d23692c752edb30a15c919a19ea1eea3ce6a43cdb2732d4764aaf63c045e8b76aa02254d5579176191d20210e918eb14338bacb5172a31b2a31d4b8a2c8d0e4dc1a52b2d257395b896c7c1bc8d2153b448f93d21ea24f60224c4acb452a1cbaa5e3ac9155619234392b1af2d1af23257395bb55ca2a442a6eb52422d66abd10ec508dd2e9e26b4b063439c62e52c4d6966326b2195b25bafb)
(b 134
(k 0x18d0b550a9f17117a790d45e96c922e41445ce3315da1adb22a86cdc2872b2f931c39430952569dceb55d24ae1b1329e1c57631e368692b2d14b9e896c1452c61b1e3677b29754b441ef2bb434f39a93114ac34dd135392d25a9143457bceab2119647d3e526824f63650dd232c65a5aaf1aa2d457ba5971328a31d2e4359623f4f2866529517122c55bb6c8791f1231718eaba08ab86b26630117a16a8f959d22dc8fcd4c49564e56f2b16e4d586404bab0e2f3d12e0de715391b5bcc5921559a93553b0c2ea9310a74a9d872b05163ea761cc5aa4f4529355acac9acc49e81cd4e719891f2432b2eb17aab2480a1a2b3018bcdd96fb)
(b 146
(b 120
(k 0x344bd2aa5968a51e9b430bf8d1b1d0e332916e4e68a44c30df74313e96c3eaa7489716e3173e41c9bb44ee27cbab46e70f0c56d95989d0e7b2b1f63469a6747de152e4fc695273d14b94bec16c949dd5b2daa9370cf9bd4c5366f4b296a7a5b1f2525ae6e133292f6c525253696adbf8b2979a6891c4ca6aa53627438c953119688de1fc338673fdad1561ab42574361bcc5e6522d4debb0d12ff439486795ba68a1a24693d2bab4908b2ca63230e8ad8a4c968d1b5945a79e6749557de24968f39ec556e0f74d0b529a536ab4394c643dc844c9435b9894558668d15a71d)
(b 116
(b 172
(k 0xb1a82556d335052cae6aa1df418d8e4c468aae6a5145ac7c95c1e3a23f2b5c4c88b555d8e86156c707b5a8818387bb1cd42d6571d23e36caaa96ee47d4f43379431d31d0d174971bca1c2da6a4ae3a7b3f88fad455d8c68a8483b1c5156b434fd349595f8f98d1be3a04cd7e3ed1107bed0cf62571f4fabcaf935559558ea9e2a499b9a6216a63cfcb4d1656313314d63f21)
(k 0x4d48ce34a691fce8518fbc4a9b35aacacce843ded23297371433788fad6ab35a694b1a33526a5643dd56972b26a4ae9a4aeab3f2ca52e9b372563136923f754ac52d1e6a2b45add6aa674c8a1d59a6d0df614b751626d56a1eeab4b29a536f266eaa4a68f072aa53e8a5643fd567e345e62aa87a6cae431d0fe1ff1a14b8d579290dee903a1bcbeab22641e529fa68aa95555c7c55c8c676ca626aa30a272ac959be9b1d7d86dd6483d54a5bcc9a94fb28b9e26ab1f0b54fd349592b8e94b5bdd64331))
(k 0x2b37d2872511e474a4d0e4a355d22bf534acb99358fa56297754963acf90adc558555571f6a985a18af958958b55ec7c54c98ad63f1d2c62c458d4b438394b2973f8e93526aa1c94aacc63ed50ee14b3953963959378e95528f1d15543935b1935a9cde324d457e6a5d55f1d2ab311460d34310b35438afa155e55d6b258fb45d2fb)))
(b 144
(b 166
(b 116
(k 0x90899baadc58955af955ba97561d4ca894f07bc9cfeea5d41ee7ed7a98cb2f246f167b203312eac3a5a9435ee64c6369b9552e662d325c69f3f202534be4c55b37a59931ae1a6aa61dd65630c9ae2cc598775132bb8fad4a696b9694da889acaea64b49ae2c3d8696bdd42d4d2bb1352f9af5f8fb449f901318d7af94d5d9192634b29a9f98130331a584f1e594a5cd46172232e634d554be536824ac91cd42c7266bcfc4c87f61d2eeb1728e2455a2c4bfad48cb44a5ab46e1ec5b996910714c929085974bba8d5142d1296adaf86513229a692fad438b4443ab5764b454cfc9687ba892dc0a0c95889302359fbcca8a7e3274756c644fd522d51232983388c356d2d4b43)
(k 0x2c4a8aecc32024d632d52ae21ea230e32d110e618872962c4ca52addaa4c52b2de2352b1752c8fc65924b4af123b2a1cbe865a883fa565ab714396c65a2e512b62919689196192318719123252a24a632928df162f48c92392b0d1e20296adc80d5461c96be49576d92ea24a959f8aacc63e5d49ed5696294389dc52adc9598b8bc941deae1dea662e2f352ca5fe6b75918b516b8f2873f26f5328650e6ed1264bf9579489ac5e7e0de877526e54e6aa1aeca9868e8d3fa1a9632cb))
(b 172
(k 0x6357550c62d7c838d123ed5a2a32e92864a9a21971961cdc2728faa8a122ebdaf9558087115f83ce51923f014dd96c91aa50d7b2d)
(k 0x16b0d4dc52975969439c8c3187758f865a961a34c6e95169c7c34e965b8d365dd643552ea2dc62a4cd5297437289cd2d973d2423242ae42d35b87f12b0e2bd8fb743757b756194318169cd4a18c9bac6480869b0eeb2165975246cb342486a291a02e59ec5c8f9ca5644d633794f4bad04e58b84acd4a19430b6cb61c666ee918630cb98afbd8a7c7ebe1a51b2bf17a1b44429214985163e93afb249c95fa28ee19d5e4ac515a2ab23ee95394f14aa7237392872d48d6ed5729352faa708b9c60245e6e57c52e4301aab24aab0d9618ca79fc6a94314ad514ea1a78a52972195877215322e71f45e02b71aa07452a84d5a695f14a2950ad553814f1f5adfc2de972180aacc0abe35e3e48c9fc84a9c7ca595faac5e02a1b2da731)))
(b 116
(k 0x1a35f06f27c4de46cb98a0a34468e745b9794390731aa5286b537d34689435a90f2eb4b2b64feeb4352b2e3b3513568a0a27e5fe8f071760cb9a87d4b438ec645aa6e50c2659621ba8a6c74c650ca78cb54c1c8f82ad0d32d1af8cb15b8dc1caa963a7c3c8c93e0d69a1578e87c38c1d974352c942956a58c9f919b1d0e4a45468c8e624c452d6a57da21ecd18d498d2d4b438ec04296a241c9ac7e4a0b5b3973aad2e0a4dcb9a6f4b2bf1f2972b41e621719fa945887b25755529375ad2caa813588c72fc1e3b21)
(k 0x40448937a594b23e35e912ea5a66aa5a19659bc663acb19252c488a1a452a2426d838a58af8cd0d6b1d26e4756a49404e4a63e6b1d83b2596dd18e5cca889162b1e62193078e9238c8e980b9432e3231d4b61861b15ca2a452586ad19657d8628ac35888d23257e8ac356c1c244d765a54850b19fa1e4dc479372b88d45a468651656c526e232cb10347488918f9011af45a5ad4a28a3c668695b463ad9))))))),
(b 130
(b 115
(k 0x7f08e2d69aaf2c45a8529c4939f60ebb15fb7907a1886ad4ce3ba7424c5ec963f191579886f28647e6a4d4b2c769a2d450ebf0757a7453ac64ad3139958938fb642763e4ae3a0d31f7e9961871f1498fafe32129233258fa571d6c91d25707286276bf1f12e4ae9a2d4a75785095f53c95b34509395fa1c963f1923f3569a02f316a1a45789d53a96863f58656c2760f25396368c89cb56268e8d5226cb534a1c9426ea7b2c062e2d4929258eb0c499358e9359893526a7d23a2d45ea9e87731aa5fc2ad0d4f5f92bf49c853d1662e526a4d63a8bc4e3efb)
(b 119
(k 0x4948ec3c9d88ebf60e4748ea948ec1e9eb11864c69e8791d0a2c95fb734a8f35291f5aaf4698bd43c47d2a8b2a6b521e2c64f0776b6c2d4d39285657f25215e6226bb11a852aa546764f54ea51b62a2db8fad45daaa5ae8227ab17ec1dda0856196b1f2971d2a63b54b137dcac928b530daa16b79234468815a85d5eb0e3e0d240682b511f9dc4c4e89ac7ef217eb598b6ddb17)
(b 103
(k 0x464db0a56db54898a58eb2c4de6624aeda1b64958af286fb928ed3f476d24ef2d456cc7c95f6c36a8b512b9ac4c232c379c75962aafd29e2d446523437dc75b215aed1946ca545ec1c57f2b76ad5b71f1369b8a1d2c4ea9d866c91314f41262db8094313f3511f25135579439b8b58e89b8bf8fcd586cb12261b64579315c9251136e943a59191d9c586d57d838a7438b5413eaf9a9316a85fc65974b09d658d957cdc388b55f9b21225515e9d23e7d61b6ddb17)
(k 0xcb1963b42e45cd2df6698b8fd58b548b94d58b4c769252832b22e2764a55656fb465aa475961da2fcaab2e5627677256987d23acb1078c8c3a7a564c465b4d13769fa77b5411299112fd24eef5fb6e1ea51da618b110ac36c8db6a8a51dafd6994b186bf08daf849c94b890f95bb57edb14a14afd5bb545f9434ac8cb0ddad383ab42b5a64ed4a1da7ec96560bf7ec95b63cc61b2c495fad31963548eb2cb9b4d032b0695f9de52428b35a4cad0517e2fe6b2576a02db8f94b13e690b99a857c7daa35465d0c21d96ef02fd3f356e91f6abb696c326a286af65cdc5d8bd9358fc65971d10e6c91f29613b34cd63e1b686bf0b2d576b6c536824c55e4ec98d2e8647ca1cdc438bfe3d3e65d2e6a5e4accdc50ec7412df3180b4e2eb5))))
(b 154
(b 132
(k 0x49430ed73712745c6c9ac4c89830ed262eaaaf6d8cb31652e564d9512a6d5aab6d6a1556ed0c42d0424e9162b6d7b1f1b650d965045db6d8a32cb589f9b867a0b0c6c976db5e84cb2da7171a62ec9ad354918a4993b5ea4e8b4545798b45d2b9a97a93ad5b6d71aa579179e955495b24546188d6c8c3ad8d39dc8cc6927adc94a69239ea764e6971b11b62c5db645cdb11758b5c9e943aaa4e30e462871b92b657aeb)
(k 0x2431f2426189914392c7c61cada2d31922c66a3146dc7c8ac5e4229f1f242eb6cbbc5e8f325b2552865c4d8a2964b686b52925046ed2e56648b162b0c325ba24c4fb558656d2a52c648c9b9d3d6a2e58a4c541282b9282bccb4a08dd0decbbc8d9499e6c3a1af4568d95e8b90f6d51b2bd12547c9d6a2b4a0b1d8adb8f9410bbbcd0c93c8c9289f5d8bb6585dde626514a3c95132be29e5b41619412bf2d0b74d32d922bc579496cab45cebf256d8af16596c9cbbb1da71f688af256c3196c92860cb48b0d7a32c8fb75934f1623655e6891365aeca59156dc6c6c8c765b4e2ef5))
(b 121
(b 166
(k 0x6ac8447c2c693070ab4392afcb59559594520ead46e865149ec1d0f8a86714349ab5aa1bd195d94916f2d8fb64a18bb22a9d68892c7d6a4945b84bec64a2454ab107b56b560ed3)
(b 172
(b 146
(k 0x2648ac845d89924f07588b76aafc47e5a21c3f08d488a79855a7f0ad6a9bc48a7e0e324498bd629355ac7c2dd3a31656d1143628c9589ab076188fb442950f0767bd46182b516bd2fe2b686b58f8910931264e7874356afcc5143568b58fb560e0bb9dcd5ae46c568ad83d6c5f89f15ac3c68bb868ad5ecec9d8915697b4375bb4c69439a93b127588bfa19436aab49594da1ad60e4c5ae4d495a75a2d3)
(b 132
(b 131
(k 0xbd1ae5b9b36716b6c8d78b8bf636771b058a3d7f0713a2749e2be6a20da61227d5fa64468a54de7612624cc2b13973127c4eb0eb634d2d17b454e686ad)
(k 0x135186d50b22ee8f58c9c9cd0c568ca2aad94a85eab4489a3aba374316faacad8a4d4cbd0c65d229a90c9a96f95d556b1f16a24e5ed9c52ab67611b272d656d72be0aaad5e82cd0c16d9c43a6e30c13ac458d0e5a327772922ae8b6faacad8a5a49d8ada1cb44e59635d5a8b2764b6567d2654b0f25646c87cad8a09f6ecd56a43dae46ca195f8f9c4d709faace5195ec5c9d8c515b1f5795545cad94faacecaa96fb4cae6a2c457d86ad2fea52be5bca2d9c61da4c9945b7d5656c5878c513e5ad9c5255ac328259ee6adac64e58d1f23e28ca4a7e56c516795a948f96f95ab5aa23d3b2d2525231f08f4689987a946a8488f63e1dd1a2944693d351555b8b7afa461ec515e2bd3e1232d558615b877618c349ab68707))
(k 0x4dc96c6c6ac8caacec65856cec2771bb9a557a2eb431746cab49acad8a116cb11667d24a194355ebf2d1266795f1276b5eb644e95f2784e9c57a2ab5b9ab0da249c80975a1a4427586bd18195cd56b1f18e4ee6a46ca4b46862bcc0a473528f012362eb1f68d0eaa1865ec7c4e8fad123e99afc5ccb8cf47c4f6d224f132b6a95556c6494130d8c1a6aaadc7cbeab75727a5a6ab3b9a8af162d11cd56a3c4a8af6286d5a849b451a56d242532b2d33b6595aa5a189d94d95d9d6b302b3ad741938d39676a8adb5c9c67969add0c648af0db4362cec5795a4d4a6d0d8a4d49568c7ebf07)))
(k 0x14f2aa4f6825da3e27ca9e1c8f8bba28eba5d066252637011394f875c6e7ad913e4f4a9cc70e3644fcf480d569e52e372113e46c45682d513ebd5b91b18da0abc1e6729f619a643c8dce423c8d9630c4ad634f101a091f8c9659ca7c2d66a4e63246596bb2d2406962f6aa95c6e9221f532324ae9657e0f411419aa7c6b817adc4e9495ea7e731b13941f420e2a5246d7498772469365aee7a16b530d743de45ec80d2d6a30c43ad6f2d32aa6baea16f01a58d716b4ba2d04a2c6e62ed06ed26529e895286b52f44558650d965ac95c7e929ea7c8086caaeaa83a792928680cf5318d943196d10ed98ad5a6f5)))
(b 115
(b 166
(k 0x5a66aa1c1c9a8791335f92c7c928c39acac9294783955a19492531915fcd949a3c963e4954595b643e92d096a1e0e4ac8fa1cfa4cc957e48492c1d6e4f43bd945d9a3498ef451498fc648d9aa8f93d8a94379addb24dc2873583c545b861e1eb68cc7c4ea8613a81958af1634d8fc95a6fd11b808f3ad8d30c32d25ac31e67eb668644ca1b02b523235ca3b1e4ac328648e4ad98b975282595e6a6c8c6cd444958f2d95894b4d2518e32c65b4eae992e634cba97d9631d266062e32e4ab526a4c489cd4fe5d4bacd4e5499312be56eeb356586bc8ca1a6ac792b0cba9750c9ba984c35b9472bf4392cb4a18fd958b19694792b663efb)
(k 0x1551498f85ecc53d0c3539159b89564b2ccf330c7898cba1949809318aa7c9eaec2f58614f2ca845e9c5972520e1569daa88aa0e9d9891324a7113a2675faac1d96d31a66186bad464c1c9ac847aca519658d9135b2d0c32597019e95115faac7c8fd0d0198933196c313217b456cbac5587914f5f61d064afb))
(b 134
(k 0x2e433a944e9214f91f489354f4a1cc5f6bd0919a89ad55f6b514f9c8bb908b19e88fbee624d41787133ccc8f8c7cc602fbaab245896b4f8b5162bd122c999976324a1cc5f73717a2f68115b98a725fdaa26a958f89da1af4808d55eb2666b590134247ed230f03354a4c8cf5f713)
(k 0x5e91564d540e2bd898b1648b5187372922ca5569abd98c4c5294b58b24cf3326a4dd4f8c99119329456aa9e955596629f1931b192324a1c4e92bb2762c44685e6a30ebe4ce1e2e4715ec94989074e907648a514b555ab4c89913a68c932313808a5dac5ee24a6a3f5f354c0883da47ae063f351699a8c3c09378cd0cb29654c8bdcd6766cae22768dc0c06aa1a74b0f5a5d347ad0c16ac9a593baac06622c45ead433b0e4a2e48fa44a51318088dba84de478b3164ad1b75b2b025d42955381a1ad45e919b28c0cd49add4a9c663e27f1927e5968f2392b0c2f64a5560227ed70a19e522bd8cb663afb1621c6c7155999317d9c57a4f498bed6a3eca4c64a7939999557db0e6e27c4098b33186aabee2641c52a7458b5c4c933296fb9894392ad5a6ed))))))⟩⟩,
⟨(b 131
(b 103
(k 0x2b72d2670d0e30124648e5a8f24add2664f62aa724648ece48d3231c978b6c365b1525a244ada658f23a3a5cb887f29c48cfe5390f0214396c8e0225b471862b54e29d6b3394a94968915a8fa1772931e404d5dac96d6c34909b5ccee225b5b2468f672486cd1c2d58f3316a2d68f4324b4b2e915122d930d5a49429e5229e5b4325b4b4cacc8a8b3938dd929273034391c14568a3a544ce6e5aa9c59b1e5223cb315d6cb1e4a30cc09c4588875a92561b1c5aa5646166b52661043ee04a7d958fb5924b397450f02b592916b6bc79c4ac8b1123650f2c3b5ab64eff)
(b 111
(k 0x1f51529652daab522a27c92a156a6922a52d6a4b60e24498db45a87b122859ea5a5f2d64250af116f0112a185228f3492d14e4b51ed545563712825ccaed053d83945ad9279b94f2631515d8ac9e970528a4deb64546f9766713)
(b 159
(k 0x264a797722b4b98ab45684caec84cb52236a2a30dab711536325229d6e4b46a87f6fdc46fd8d86a50ad489235b923618752a461ac58eff)
(b 191
(k 0x1314b42eb1c296eec30b55d94714a6d548ff302515fe991475692a5d1326dc596b16b4cab4b1a78b3ad6c72510a5ac6aac469c1448bfd5b27)
(b 95
(k 0x49c8892798d4cb98712eccca2853c4e6253e465964f4313e41d664a5fe15d2e9c68f8b127a98829acc59ed1114f43409434cdac4b50653947838b393b54ad99b2baff0eb33989312fa99162d92623e6b651e872d16b28b434cad45168f07918a1a64a78a7d0cf65266253d634714a5cea699949a1a442cea662c3dd0d32b5948b12bb7341c3d94548d6caecce4a2863fd629193aecad94f3d94a14727d760a56e267f98d27aff938acb652d4191318193851a06274553905247290de0453f450df3149da64f4d30ee49c722d5e3450a92bcb566c329e0df2eccc156475b4484cb0c9e9436c8915792378dc44889158d1d66173adcbc96cccacb7ca9c345773610e912ce87318990d2632715d98ca4a1931a6c8c5a8b598c44c5875b587599c95fec7)
(k 0x95435272846d9771672758b0c93861e04d9a990a2ec17c592f0e33349ee6b51322556289947928b193899ddca2a4629ca3a0e5b590d39290791d8c58c9d875b))))))
(b 147
(b 116
(k 0x7d21ea92764a55e52e1ea526e27e8249d5e4a4496daaf24ac728b279d8c10fb27a5ad45365228c4fad4a693716b094f96e4e30e1e2d49198b9295d949ec518939756a9f2a31157851c445d2c58ead)
(k 0x2b42b652f11e2898bd93d14568bd93927a08b5d9c98dec92c3e1254627231292533157c349490da592913b5aabc28b095ac9cfa44c65d0cda4f5090cd91bc44a4ae4dc8e49cba4c94aaf2b2c3568cb14acd30e1e4a478e044264a95246a729a3668a2be6e2eca2a45e242587275eacca0a2615f511f50f15d6d853d7612bd9485ed742f5873d91866af45eabc29d7ac393b74839255a81d626b52524945aa55e25d9da1e2442c5b24393157c24a5a1248eba4ce22c30ea146e12675d92891948b191bc4ac93b94959918870deaf4441d55f5d98c4d5a2cc94b3491b648715d949819286f122cd91bc41e32922341998d91b35d91b0d7ac7))
(b 155
(b 111
(k 0x57c9dca523159a594597a7a2b32f2b34b2f34f9692d2142165a8f29649d0a2bd9cb6a7a4ee5a7b11219d4ac331631e765ce4eb1b8acc8f86d978939d89f6d9151b41f6e7275888acbd3b52b04928df969e648da6cb276276dbaf857db48fd44aea9c508b193b4e82312d347ca2cbe9705)
(k 0x31c3eb0c599a647db6c125a50e764b42e9432a65b9b25a12d9dd0f371f3492d23e4b55e4ec5af474193b4cfa62ca0886a8327699275994396cecc58b3a1c7db647c929151a67dd18b4788a147c92b1da65d25b43a5ad44c92328ab3296c7a08a1132b3968b352c59a872d5795f0a1c7ee2b3287477894b152306bea10fa596e257e0b2707d4fabca1b1da649c57c14618af9d96b1627b142c31269f9388fd1686b36dab4af945a193d494cd8ada3cb6b6050b36f32d25a2cf2db68a7ab6bf25a58a1cb432f02afc945047dd7da62bd4396ca676a5))
(b 159
(k 0x57c53af448ea6649315e9331324f55b371499bcb5be122652524a90b7318630d622bcbb3311fd09aa8ad0c22b4b569e650d2a52c96b0c48bc4568cd48c2666bd122162d50921752265999294a8bd1e225eb2914550ac912d61861a655a36c42d6515648711b61fd872d0a780c257adfb888524af1067246670909936d7adfb1acc9992ddb9234ccb9cb702798accb6962772d26250e464cc37ef2b3969232664ce470926737131599159dcb76ea71a630c92cb4be25ac33f84b57ab3808c325ab378e04a78c326255eb33396bcc9e8ad22ab3262cd34e5b4bb898136c618bd5994b3033366c24f118152d9ad3b1a949199a42464d4450ede17d4a1bf671be4cdc52b2d5988a92d79a95a624499af58ecb)
(b 123
(b 183
(k 0x2f45387d6e945598c114a44582dd17563ace820fa25d7ab396b0c59996828b31667912dc696eb24b5f60c19bace2ac920250c106c143c05664a45a65213e5aad1560e25d5a8378b580cc4458b5b8a055a87112c963c4ca18c92b48aa546085d38ad64e59c499c57adb0b5948c91653a8b632cd2b510538aa460ab64e304928b988bcd9a437c4cbaa9065994ba12e5d89ad4378cc97198c4d02ad6385dca488cb4446522e75198c4e02d3)
(k 0xdb061618ba245b6b31a6a51a631e5b471a7052b222a1bd02c79884895f98b1e5b1324e2b4db5b28e29c4b66eb36186389193ace1258c56c9db6bd1a630c59b04529b6b649d0905acc58f130ee17b98c4d8e812955a30c5987d608b35697480a959222ab314f410b363856b1c7dace6ec318e1222f691529c5672d12e6e9291b32727aa759c257b331e63058e2f56629caeb1ca2ace6e30429d7ab3968c12864b586b316632d0e58d22c784850e5a61b1cabad431cbac12ae50e5a68ca192d98a44c12eab6264b475182bd2659230cc092d93b0480a86b512236447cb4e2bd6d8ad05d5a95a1f583272260bab5598a4c9d83011f620331ab94728650d6b6d2033196b1da71f))
(b 167
(b 103
(k 0x99dbacc4b64e32676c12b347182374848c761b04ea52488c24f11ba24566c342d8c59861acf96414cd31c2ece21c522b3c78b32650a30c639d582b513b1a9962d58257c5dceec64260a4b45692de5d7c37b033736e8f4329231ca08c7a3ebd2230c58d86c7c385addc96b059253c506c783141b1dac848b561981e1a02b5d1e6f33)
(b 99
(k 0x20451f26991634c8a8db489c04998cba9cc442913a9d8f7645095a992707224e4eb3569270f6173669381702e1504c1103c0d02c0901c0500c0b82a098220781a058120380a018054529f27568c3428c7277132148bb728a4464e98d4d025fc5384fb2566851870f627d0ac95996d89d4cd22b4dd0cad31226cd5ac74cdcc44e0244457db488c05ba4046095da897c608c150a0da612ecd22701538d31a7051734dcbb88da6c19389bd8c2e73b8889198c4d8e75098c4e024ec36d838125a44e634b31727598c16e9012625f18254d428324a686634b29ec59531a94b60c9da653c98d2c65bc49894fa3a449d97398c4d8e5d26e53d222ee506979b12da7d1c69c14cdc4ca79379d891bba0a5de8e4ee27df569372ef4b2126e62634db62ee5da5f7d8224edb1746db2c69c14a7d1ca2c4ea743)
(k 0x374b689144accad8a74c833a144cb06e69505a0fab34a866a4505428956d8cd4c863beceb530914299656498c4ceb33)))
(k 0x4a4889299dd457b253012e645463ad4ba2d441829106692965142b354a22b7b0ce29cb2855e92752ca2cb49393de5a964f682495e24949dd9e5a771019494593dcca6929a094b96cc4c49458090193c26e2b317a2f45ecb4fa31d86293295ac63d659a1d5599d861d049d8fb1d59a2f5878d939272144ee82752ae1b4a0c9f1ab110e63682bd2962ac12a249d1524eb559b2ca598f1b44fb34aa276a15a844b1c5a8833e40bd055acd25a56d9a9512a1459a262574498760cecea2b4a1277292762635d66c054b13))))))),
⟨(b 191
(b 146
(k 0x70d5ca78476afaf23b4fc7993327278d81f5038b5fe8e9d26a748d32af9324e9d8e90d9caec128a15a869428a79fde21a4aba15c22db094745aa6af115a2b44a55d0ae1495264d4485e2b55d97f31f271d266ede0a6fe5668e590e15feb23864ead16d909c31b23a565c2485e34f4ec7c509a692893c9494d3e3e13ad328b0724a5655aa7c7c92a9f1915a4949292d3a4954e4f4a39319aabd270d708569ac5b88169de4186d3ac85dafe6b4f29e2d64259e9a4866aa3c963aff1a634c92e3d472b7350b36385b4b4b3c964f1b17b27ab353a8b0d7897124b291a72128c585ea2349d69d64ab931df9b315aff1269dc7cd434d1e3af310d70869c9c2761ae1b69092e72717e2ae8a51e7b0d4990d11f93b4e923cd1f5b9833034d30686cd4708e1a2d1e4b0b)
(b 90
(k 0x1250fa9a94596c7432da6e916e464ac92563cb55e26a8cb2d8615b1972be44f8c35f882c9da6ef)
(b 104
(k 0x22cd2f12a620a048e953c19531284928ec18945a9904d6093524c9ac7c5a850ff78824bc4854c849d4c4fbfd427d079bc52e4bd0b0af788af20bcd0abd0f5619a628b1d425e21144997f23699788b47090b259094990223e5923b1b788de8e24a1663af51e6e929e1dc523ceb2849310b2778f94f92bc66a1071d30cfe9d1762045398b4baf4498bb59a6451c2cd663a4bc49d661a1027305359387478da75e226ab33048e9c29d699b43e55e42c92ba5a62f4a295792957998c7a742053a3ebfcabcbe9f1d097d3c814e89dabc6c9294597c34127454e8d73485f0933109b4f3ec7de2b5)
(k 0x2f61af129a26ab51eb25a7882b4e8b1d02ccd4f3578e914782b0dde13aef0bfa760b474d47f699452a2d32a61dc59c953b8f236264a2d04ee1674592d1c93896c9cee5be4b357888129eff0fe3bd263a54e857292d42465b9442892d653579b4c8e97fb6a4e53d5129e4764ab33a5313f8d3176ef1a731514adc966a2372709d4f96556d3dcaf135c7cbe9355d859d6457b95fe365f22ecc326ad32b2af798bf84d25e9da7bc402de2a9e3c968f369d647094518f59bcd25788c7bcdde5fda7352eebf88cabc595fef1a7b963e26c848f911d4ebc71e7f1318ecd65279))))
(b 71
(b 231
(k 0x2bc7ac74e12da3fc70be6b682a0c7f8af385f36f0f5b6a13391f319312444adb663a41481d44818af28d022b31982c75a6f31e65463e2ec212936cabc5daf6222f45789d50db43d542938596d28ae91b2f509fa691f2eeda3feb6d38e96714628d3a6f0724650d7f9110ad4cdb63e21b8916ba2db6169370bf4b79518f824ab44baf5e62f486d46723842ce3a3d55ef31c253d538ebfd1f7e8ff17a57bcca79c238ade2bde71f2362ce3e34c4baf4a8abde7030bd8e8f5578af6295929f1d7f870d3e3efd278af2eca8b4c578d35dc445791d628e17f8bd5dbf49985968eb31faafa78c515ef3a2c7c628af28b1d799458fc0cd63e4a3c7c27d8a8309697c2fd163a70dbc6288de2d1fb695970ce47f9478fbf57ef1)
(b 211
(b 124
(k 0x3045fbe4435fa5f8124eafd5e8d3608a30a328abd5aff0378c149abdfb0b1fa0f6f10857ea4d5e049dbd16fd558490feff216854fb14cb)
(k 0x4144cbc4a089f23eb31eabb78a4c408d382888a5c5dd15e24149288188bf4f521a0a2ad21a99188991e65142bc6da2b4a3bfca3a147c91f7ead6f6af18647c7fdbc7f8ff0dac516b1fc0a0c5f92f889458fce4d70afb5bcde2197393fe1251451577251ff1117647db2e97eaf4348f91c8b5bc4818f136c9478be58a214a0ad4e3d4ce3dae3e2f4236ce3d0d28554de628b0914184bc5fe213392df412ef452a24968b6b16bc7d4e172725e4bd1f05aaf57ecb1065ae4ec57891928aab88562c94acc7dfa24ca28995fbc5f22822144297c57a0f025aca0afe4ef1464a289f5e5b22bc1fd5e9f24aa369bf5fe2060f68b0aacca3132af1b22f5e23644cb4c4cabc7b6b1ea5144f94749bf5b269946ff18227d667489969a15e71d))
(b 166
(k 0x59c93f2c62885ab95b79c6cab96724a49de34f4ee3cab98b62892bf4858fd1c5fa3e24dfa3f45ed6c7ec94968bb7e92d8fbc69e4146c8fd9488357bc68a24ab79457e8d379bc6076b1e2514515fb571fa28efdaba764a53c3c5af6b2323c717577c92524ef124e386b224a9da7bf63e5ec4124f5b1e36b2b22bc57bc68b5725a4b5e24945e8af4ebc71f4f79ecc8f91f1c2f941a4e62d6b79ccc51828e4b45209bf20a4a5e2516b36bab91f06915a79a2bf6ee5168e3c47abcc3c879a29258fa5afd4669e10b7b29b679395b28a085a7bc6f7bf1fa2b69e1c2fda2dacb5d1edeff)
(b 146
(k 0x26ad32ae1a76f93c949a95b57849d15b2554aad6c2fe6a6f28e0debf9ac95a7111268c8a110d39cd64a177456c8c50814e8b592cd5a6e9186495764458a2f48dacc4d712bb236af798a3cd5fe34c274df2517651d3a2745dd8e0634e43358fbc45f57e304818a0cd55e9d8f96b15f2585893136445562753e4b2b25aec71f1568d62856d650b24b1924a26b5bacc7ca3c35fee1)
(k 0x74cd449dde4149ac45e63d5874114632d7e7a8f310b24b11778f374c9da64d4f509ac7d96f957cb46591957923708a7abdfe24f05779eae50af8690d1e63ce37453c84fb144e8ff5e89d93b0c498ff5eaecaf8897f2a34f1c22cc8dc8470d3cfe0e351a39459ae04a8935a2ce56f29e46efa515ca3fe6a6ce8f272deb58f91f2a21f2d928ac5c0a0c4e9638fc9c4e98a4cc59d8cc4dae3f391b2568695d8975e859c7d5ef381849ad46bdec7cb843b96f5163f350f27f90d6296f29f478fc9d7ef1)))))
(b 211
(b 61
(k 0x3a432d767486ca35e71d23a2fdea24ac71462d63e2157b2d7c9c2af23a15ea9132cb7c8cb7791d7ab0c6586cbe682868e1232a774b9442d325440f63f277786507a2d28e475468d799fed32d62d71d5d846ba45985ac45a6a7262bb8f8d321a215a71115e5157ae17f8d31c30d4945d9d23861a9286d69aa4598f55d9275ba341be225ba4ab58591116e2dd0a716d68d2f5e65ac4d81d4984b0b6932d6b74296b409b43c8e928d0abd2163ce8e0a7acba6d634ce11c2a7146b7a9a358afd)
(k 0x17a1e2bd3aad47e9575ac8fad5e249da68d017e8af14991f4d89f388cb0e6fd12e5ac4a40cda40d6af116ad3468970bb4d83f95e47dfa59499d44b8f1258bd3153e014619064f8c54d8494bbc4ea314314be31d6af11eac30b262abd2637a146993e47d263892f36aa4364e17e91f146f3698c10b2852066d23ea92ae40e3e31e5eb578a34439714e5dd8a0a43a8a32cddc4b9e57a32f1f18a6bf3f57549571fb1f1e2bb1b226de2f923ac510a65e4e216aef3469448e8a2136bd17a092f16282d0a2f4579d47fa156a41c7ee4c65d5c7e9e2c51e2f346d9c28c7a26cda0de1d5265ad6efd30d0a364a2b8470a129b07f77b0c369c287b4d1b0b1262bc5787512f78abc93591e25ad366d5e8c525c2cdb27f2d64758a6d468d30cb74af54647446893638930938eafce6f11fa216a23fe4ed3196166fd1eabd6a81))
(k 0x32c87b4c4757ef53fc2dd9620c429035dcb55e2bd1d618a70e135a0c88ba5caf9196116b77c881a35b21b29957863cb5862bca886d8ea6494911518b742a35a6f32d62848d8f8b3798ff17af315ec528b031320f50a3cd1b1f278bb4343fd7a2bd8a0f5531114779c0c17745468c54285dd3d531f358a7116a11760f57a993166d38647d3262a147c907978a724c4d8fad57ef1)))),
(b 142
(b 166
(k 0x374a9b1c2ce02252b396a1c5192e30cee4b6464cc43a8c3bc8e0226701485ba267011332d2664a5ae7759d949691f4d9474ccde18f33ad898c7eda4cd4a287018bd544ddf62bf1f9684aa6c90b742f5f62565ab323e5462247e5ac748894c046bcb54a64adcab91fb491f2da5b71a50eeb576e915362c3186ddae94f18eb30c766db45acc6464dc94ccc55e471f50e5b35)
(k 0xb4959ae92191cd49ac3c4d53a48c9dc8491823aecd51ac72caa793b56c9d8ff4685fa187118ae3ad9a66a35cc8ceca1c7c6b94346d6d8e304b39a64e4ec8b1174927622e3f051821aea33888d14e7d71d6d7a49c2f6da26b295ec9ab8daf430b6ca4bdcde6a28c47bb5ae2f42e9472f635ecf353487d5eca434cdd66454ad8d71af9d2435b34cd50125245516adaf5c73b0e39dccd4b2d0a78b8b38793b1ba2654e19c5d599dc3b9355393959c3c798996e9662b33553af4539512bb3517b1f1f7219d91799c06aa2642dd4ebd16630c35cd2b39a8a5166b780cec2e8b35ecce5ac9))
(b 144
(b 166
(k 0x4dc98a6e8726645e535519a45686b71c6262d75185bb353619b532aa4c56e4ce4b1f59c0422f0298823a7c348cd16b43c8acc9391792c54494accd4e2c3b489989b989c4771877513114b8161cd6babf137b68a9b344d9af57989474d46697b2bf1f26cc426cdc09acd98c9e2e30c30cb7c70e3a78aea76639b1178fad66649c93e049bc545f95d2538145b0c5364eb3165c08a9dec4ddc452b5ebb31a1b4c4a6aa26ecd2f6102cd99a869d1258aaf44c84facd9a6cc7d2222c6b8d6b516aa326f15699370bfaec5c4c93517f255eccc92925aa8b32bb599ac7d86c7)
(b 161
(k 0x5ad54a4ca45751b3d2aaa4a7a35cbd94d1ca889eb358f3715d2e95d2a2c7a98c72ba2d337c79745e893c79c4c08dd3b9514987b808aaad4c363d4c31d7a4dd66e3909793165a67a30353bcacc4d9a6dd33a34e235109cb8ca3c88c7a8d542f6933895363b0e533b06bad6d254f034318262d1518f174e8a4ca6761759231c8bd2463d54bdc457b3314e4ee6e6069a187372f228cb7aa9799bceca98dad4f03170b35adb66a2a7550d3bc831d7b7baacecaecde420cd9ade4635ba55ea355948b5287110cd4ddb6731f)
(k 0x1330a75e9f453c3424afca98dd4cacc4c8999989959b1c538a77193309953af5ba0fa5d0f2bd5f8bd47c48974246775314ee35991f1570d14a4e57add092e360e4e4ee2733521a5b6a222673074997ab316645d493e93301aab245b58e31ca1c7c61c8676166605473b2db17088a2677210c7b6c7e6a5b414b8dbccd45198749938aececa19299d93b8fc06624a4b7b02a89816e93b10728c7cd3352a635e3e2ce43010e3b68a8c7c8bb0e6a116b310dc8b0e52c7aa95d1660a38fd74d33516e11f349ec1665b3ddecba29c46b342ead4a5a988d60c9c544a8a34136a6b59d8c3132b54eb1e6ed3)))
(b 132
(b 116
(k 0x4a4bcc8cbc9799d8b3b6cb4b69055d9075584cb5c899c44cc1d660fb8714b5b61835e5b3b14a295ae31eb513a455aea519e1c9290d23f315d86ba9489c15662635d6197cb684cd7daf5b16657556c929247eda23f3baf8c31560e33392aceab0734cd460889598915a8a320eb52dac1468b32224eebe3066e8d3b88d0f6c927423546a926e38ad4d32714638d1a16691648a35485d23d4a30c45d676f18629566f3146d74cc3c2ccd257d3225c4892e68e525f498c8cde8b1571510f24b0c2b73b3485d0b3349966e195229908d05e692748baceaa12329b6c1d522764c5468d6082eccc59e665560f6b30e49492cb4d220626132699bcec9d94389b5c9b85d34898975231f28626f634d67683a356ac7)
(b 161
(k 0x2cc8fb5c66859cec6b8cd4ad98a5648a50fab78a54aaccbdb8ccd14a25aa522a9b9db5cd33521a325c62d448f4a95599355bc711319da557e47c8693571cec91d0dae9328624d0e22c43ad49a1b25b459cc59a9119a951020f5861a4b6d4d22b58f87126dae22e5f16e69143489753a2d461a465766296a2c48add1ac7)
(k 0x2cc9d8b3ad923276a312a6baccd3350f34d89b50dae5ec19cecafd0c38899a1b5d66bd17a4c57e1a44cb5d670f19a1257e26493da5662cc45a344ca744c8bd269234688b4eda426357468655e8bd4ed758e14b0f0e2bd17a7724e43d4a1244cd16715eafc87854a2d1a263234e9312d25926e4db8c38ccd7ac710f928cd468c724a715e94352ace5ac30c3968ab48c55cb5c62ac5bd55ae1175d30c4c5572d5f8f30f7271338689122b3513383d45265461e5ed543490f6b93b4a9672de4e23caacd60f2d59b244d8bd23e464c41c58650d6abd13392a4c334a4dacb59493193d44348d72de50d2a6b9a61e287275ecb56650c43e632d12624e63235f8b32da9b21e2cd7a1fd3ac326e8797b468235670f0bb1f66923094bfd172d0e2c35ea44a196b31f1f48ad58f09)))
(k 0x1292228fa4447d8e47c46cde466790f0b5aac7d670923e47d3231d822a58a2356ac314a21c9aa657a54c46b04af834ace6a2433b5ed55922b3332674720f3d099ca69e2d4aad663f3513235e4f114863a4e49ad3caa899ad95b9a821d7a999bc7c648b549cba60932a99532f31f326b3331222473a2db7d122b523b59b2887ca6aeb9d0e12dd2f65aca7b2666304b58a7bda3426aa5b3b5e8662cafd4c1a66a4946e8a364cd6be26a9b287910b76d96ca4a9a4a266423064f379d849d665d112c90fa51c48e6c5998b83d7cbaa91bbc795340ad4448fac10b59a8b350c2cd5335348196bea9122b563a663e1144894f469245f91a4d42cf2d9da4592166a3528aacd5525d0fa4ed1a26b2752b04488c330eb39a891277358f931888b1a44a551a661ed3))))⟩⟩⟩,
⟨⟨(b 163
(b 136
(k 0x9ca9c122998f98a2d57a53ca8a9c9a97b3b17ac364b8c8f9314e666272bd8d9215a5f62d576cb176294bd0d8bd408de4ed32cf2867d898dd463c957629c308a94c94e830a763beeca50c7dcd44ae4b451699ace586d1)
(k 0x3a49abb49abd46a8d55e8aab2e9e3546aaf637212569497513a1c56a9db766a5e4d523ed7a2bec33c41b0d5e156a7808c37d8bd09539871448715a90148ccc48e031b202fb6593909f9a93565933a6bd46597657e9e626372113e0bacb9994948637011965954e9d8aa93b9ab7586fba5b249098a15e2473515ad5962e59e2d44d58ec368880b3cfb20230e6acb64cdc4e6662ec2bd960c7a6b2e63337a9711976527615755659755d8d174cc6025cc9915565ad4b996565b0c65aee422d429d975951426ecbb28cb9dc8c32eaa29c53b0ce9a2ca5f71319e2f48da95963ec6ac04dd15ec72023eeea9ab2d6a5646eba49296f2126acb1652473563bed8616992afe2b1d1ae46d6e2a2c9286d17a96526490d253b809231937326491a8ac34edf6e5))
(b 115
(b 159
(k 0xc322624aa767820e6aaf619caf50c79b931898e91d31318ec93954f0115589935748f55db2c12abf4c91f263330995f8a4bd58725419492de25eca4deae990775a43fd164ac35694928a26b6fa4a64929499ea9d76f1)
(b 179
(k 0x3d4166463d9164052acb1ea5958e31c63abc30b0e4232c63b262b3731ec9895202a7202a514e32642af67817d5e23e956499d960fb4e9a4a389da791fa1925afa6ec327aa78b7959219bb258f2d24e4549bc84a1a5490a9d277a9492932d0c98d9438fa9e0213745d5c5bcb49092d8d83799e3ea77db9456ed25a5375cef61869d55ebe9394f07d96dec64d44c3cd47dd0c4959290dcc2ed4e1a45685d5089d34d3d8630c61971a78b5335f8f9732e64e693012ab438dbc48a92b968b70c315b4396bc45b8c92ec43c05965145def4a1d55e27d9c7024dca4d6d2a2aa670a4ded5e3ee872d287451e3510c96597b4e91fa193dadc054e54420c5eab6ca2d5f7432cb019c8f11f6a72429ebd49e953958afbee8650e6f2d2ca27a8796c058f13)
(b 175
(k 0x2fc3cd9ef132c44d8e50dca2a3397891f54545b9a9c8e891bed96544b2d3d1b18f2524abb78ad48e8aac7c92c85ea485964f491dd5457d89ac7c928fb90d149a9658dce5e2c319632c90da5b67282f64adb5cc92c849cc6de29ba274923e2de4247490c7c8ff6de25bd212422a5e34f1e36b5684846bcd6f2cb3c57664c5bb1429d972116e5971247e4e16e9d8ebc63635c91bd42863633c40d963af1928b711d5bddca8a9cba9432f4772a393418772f6de9c94ef11594b837a5d9214e6f2b32557925102a778b1df72d)
(b 187
(k 0xf11772d24a3edca2a43c96554955e373125619ca30c49587ab24b57789852ec63bec92d3c4cab65b5f1f69885dabef10fbafde65b1325a4952d2d6024757e659570715dad5e2db)
(k 0x4c44d5e249e03492523c66a2a45eab4abc6e5a4b49ad4d05aa8fb44c7492d7d8a2aec96bef675f2be57dca4b5b7539896f1b7471862d6bd36de2292c396d7e4b7f0d5d7e4a3c5571e2abd443ee5a28afb2a2f378d4e623a4afca46dc94c3aae2f6bf2d12da9c9e9373149908f115f61d14aa861af5e349928f11e28b2263edca2e6bb78a9d1598879c14afc967230c92bc51d9ad6c788c0d7e8a4047db951d2be57e8a54e0263aa2f19891d948a28bfc0a935f9c87d176db07d5786bc05b629c56c04b5b1cdf7f1962becf7ad248e89564adcaf96563c94a8854c04bd28702406de624b2c05514a8bd5454e9c96924b652cb5163bc65b4f)))))
(b 119
(k 0x4055b12d3075b43d0a5aaf45ea9463a1e40487c957e17b2317e4965b1f18b0f768b516abb65b6c928dd0b5a2c74495bb215f96313b2d0b1b1d868d186bd2a665125618815bb146ead43565a74a95f618f134748ec842d6973516a2d69f2d659691174917ab51b6172d591cb4528d5968fb5ac4ddb2b)
(b 159
(k 0x3949510a10af5a78cb95ccc6a8b109578a659e3b445bc480995b6ad1e207f26a58cb8f8d5b6d5a32cca3c4648cb7895666474a1c4c3889965bc52a42af4789962451a32c65cad62256f53c57a1764e66eed095d25db2524af16db1429e561caf56a9351eb2512b3ebc44c92553c059e4045fbc41333992bb5b61ea991e24a66f3329678a3af33a596a5)
(b 167
(k 0x8987994948ee47dcd6eacb18e01ecb0c765c4c7d408bf18e9a93225a3ede3434d49ac76ea4b64ecb5a8c564cacad91d62ac4418b57d8f31e35b1942e5323d52d2fc26522f32ad0c50e365cd329509161913a1b149a98796943899918e85f90de2b5658fb29eb52b6a1c4c515871d6e8b90f1a795b4a8b9629f4af92da18554aa659e30caa849d569e38c38956b7330d2951ba1c656b564af4406360e33b194769162fcfa955e92d2925265608376dbcc7bcab47886176aec809497692790a5b1b18e524fa57d1661c958a15ec32a63b49abc6f2bb1017aa721432cafd0632448b2d2a5cd3c909ba50d9650e024e5e31b1dae907217f434892b9a8b9afde217ec35ec956adb)
(k 0x11d23abd020ddb2d52b542f64a7db74c725a29e264b63a1f68d578fb26e9123a3ee268123ab1638b1204339e48e86761a457acb1da2b45165b131971db58f511649e5aed8d927242f131e4adb1562cb23728a10e301658cb30a356e6404d59e83565d6c568ad27ecb2a8d542d3d620d549c841a52a276d646de630daa1f5635b5e8d52f5631963d5b646d62c50cb354aa4b496c849ab2d633326a32dba4d4d56d97ab51ca3cd965eaa24b66a0718dcb63a92a9656c9)))))),
⟨(b 90
(k 0x44c5dba44fc248891d2322b5ff1172abc4e8bb2c25ebcdde53c7cd148e8f39a97b93c448d8b5514a2d663a13426dae4f2574afcbd91182adc7483ba7622a892d18311938a72a2ff1e70557b4c4e91a5688d17a8513e2f452afeb2304a79464e14aafa2a764a31caf23246636bf7c89f17f3523b0913e27e9e2dda7191595f897c668b2517f56959928c7a7c45fee128e232f9b59537f84dd67191a711798d330b191a65588cb4f026318e6363254e5a3864a8b13a2fcfa9f26a3e63a92ace9e46455dc2384971b2329f14ef31663857e2273953ba449e2211ac170b4eb2136e14b470b4e62cb)
(b 104
(b 99
(k 0x196ef24a445254e89b5389365976f129e5d9457a94f176f565c745163a6589b63be48ca6a2334f8e84f9f64ee9)
(b 91
(k 0x8ebc479ba4ab89f6591b7c9fe1ac8e9b5e6c1126565e6af13e3d5e674870a7c8ebcc3fd3e3c5e65ba38831e31d106e1368811d2712c2513f9250b69f02578bcc4f91dacba66a9d)
(k 0x474af14e6d2b21442507b37799350b63d7fa141366e7d1963641354e8b1fe2ccda97408cb1064fbfcf21f441cbc3be6ef342af449a9e1166e24cb684282e3bc33177f0a2bce3b372c80b05b67388f128a129619b8a2bcf171d49d02474b69bca202ca291913f45a79649b9c48e911a79c390a4e8113e5129e24d0613ecb8d91d799d26995f5920e3d63a5663284dacb611d2fd5c88cbc8e873a78f169bfc1869f0b6938883b893acbc63af32b241ce7259a87708312ce6e131c4daf41e64e1cdc26f08e3a47496e3a46d7a1cd8e811d241de61cd8e20452f86395ae3693369331c239c943864b1b3ccc334c55e4a4d6262d359a7ba4fe9d)))
(b 146
(k 0x111236e11d228aaf70a7474a72bb16e53e4a5141f53f4f49472b4e322b451d5ed928231e9ee110a2ad3a4fb4e2224c4fb0c4955e55c45d153ee117651c5b85b49d3d5ad98ebfc6c85b94757b644e927a895ed34d6224d49aabc4dd3ac73a46088ca4d6616d5a127475787f5bb663af3)
(b 69
(k 0x3844ec14978f541896dade631c92b2c30d1af3ac8f33264b71f6b93c7479ad647459a7e9f19306476ae25b1d7c9b3928abde48cd3e5e1b456cd5e72124a15af323affef856bcd860a97ff156e3e459bfd7a0e570ab47fa747abcd5e236f15dd141a58e13f1d23ac70f336892c753b8f3f87ac766b291761597ceceae1a6cb9782cdedfe58c3ccd39aabcbb4e8d3152c32ed1a31c9abccbb13515f4f1282be9e25c98c7c1a7497959ab8c3157639342dd8f7ba7bfd5a27477cbca7bfd7b11)
(b 160
(k 0x3fc579372d05ea0db226dd31905f6c92f8984195949b649ab0e8aa718630d3a26dfe13ac17984d5370515751658af5db4c186bd798c12e7ab10b9328e9d93bbc53de253c2b5e3572ca26275dec717a3e470ce45dd153655c988e1acd44566f72d19b17b8f127596c89b70d154e28eb72a22d66a26d7acb0d2bb779591ff811c26066aa7182f324a26ec179c9da613578ab478aa4b51fee5152692bd8e6b31e4e72e309930a38f4e88d13a4d6c6a9b1f27799df7f9192b667ee698ce4a9d1563978d30a7acba4234a2f316e2b2af4e96a81ab9971978f28b2f0fe5157d0af69d672ef32c62d4ed9dbace5e5e3a49ac971f579b86d10a5da3455878cd461a9d5e18e9b5e9769d09a4e5bb4e823cd4c7978bd935fea91f2197b3ab9c52be5e18ef17fad69e41)
(k 0x1511e6f5212125abbd63b4f125699476cd14938e92b232e4f258492d196c72a29693515b6b7abcc638d9156f579d644b64a5ade7271f2166d979d163b37)))))),
(b 187
(b 176
(k 0x4ec6d9049da94a094d48f66b521e4468291df46d94afb17b36c6fbad7a69c54878a2c3cfe18345276939fed64a483aa54d48d6a34c54ca46dc9df6263818adc41a5be099a5994549a454891d9cd2b56981be8d07214b55782cf3b5a9a5e21c4bd0a39188138ab451ac45ea64d3aa5d62645e92351df448eceb529efb1235ec554b9b0ebbc8b8c8e6204cb2da669252a536e7666c56e8c91c1cd5875ed647670a71854b7ba7d1c569b34a95f6f8afe055237eda3c68a2b457a6477d6a1d5823b2a4a3d367713)
(k 0x63d745695920347ab9411bf4d5a8c715f0129ad318f5d9d9458ac4c809418a89db1c0eb3befb044088aa96777b89cbca0a1220e6969834d82b50d35a9d480ab480a54856d840ad45a915d1ab49ec1dd727212347119d9a315a2d582d315adb98c7c808bd538d34c957152d32129915aa741e8e099afb4df631d69212b31b745183010ee45909166eb4cb4d6b292ce2b5d6899451471415190f47db43c63d66ae3acafd14a0cf60e34e2b23))
(b 167
(k 0x2be40677291a6506462f65a53e02324649137d941c1a54175a6df29605d69cb69e54676b512629e2a682d363c1cd3791925b44adcc64ad4df96be4264b69a31a629d2b73a8c4e761a76d4968253c326b253c80ceee6950d2df17a54ad65b110b5b98b515a4ed6a8789899085b9d64b5648b1b05b63ec7527696927a0899a5ad5a731)
(b 183
(b 176
(k 0x32c93841c46da44e62c115e2f5b664d9c60901638c789863911809d5926d85713269132b157dcc3e8952f2ad2269915aa90fb67d187d14d69b1c3ec9c88c06e62030d5ead43485184163a0465a65a61d592df16634ce234d325cd5a2a2bb4a45d96b118090129c455be8f0996facd7a6a451e3c598bd6fd646f97356c561ea535e51edaa7927ad83e9d492a96ce34ef307)
(k 0x692945288f1bb6d49858e5cb4db58e2c64f4124a24b97638c120eb1939250d37928a51e4b670a5b1cc6be0d2993fc8aa9696d3059ad55e50458da57a2ce622f48b2c632d27070f624e82b5948b31d43e886da58256ad4b394158c1e4edb2825044ad8cff41e4e49ca2acc87b4c2bab5698b3b4b1e4a2023254f6b2d7631a6ff0bda3a9434ea220e02b594bc49e9418886916b57bfcbcad480a948081bd1c69e3c41d762373948a6c355f1662d5a65761aaf0d315f4da8854b7cb9ad6bac714a565be68d735ac066313))
(b 191
(k 0xaf4bcaea5f150b5639311a745878c70f651d6298a6428a58da779167314c8b32c6d3b3ad469c55d72522a5aa1e2d5febd8c9429316085d0bab5b3c9c568bb4a9af30f31263735289517a990bdaca9f792ae2e2ad699a3a2af73129e2164f673e5d72d)
(k 0x17a0cf62436fb2d25b150c217ab14c88b1be99b3c94a2c4c5e8436f32d2b31556cbca48a3969458a90a4f451d26cf2715e336f65044c945b3dac66dec26626848d319b0da68afa2dce525444f6caeb57e462ccafc8c66d164a514a4ca69e5ec75866c46f773978539f466bc42f6d6eb0a0d9d6ad393bfcbca7a31d159692d1635dbae52176eb14f579732474f75ac65e5741d68264d9c5ce8a9e9b62d65127b597892f56cc7dae5a68c51d9c1a74fc18fb64dcc648c92e8ea24c5d9f6e76ba0ac64f0724a22c69dae5228e622b4539a7490bd12ab1b3cb4cd4564e2b469d2515173accb65f0f)))))⟩⟩,
⟨(b 166
(k 0xc51269b125acafc5665ab322e24c7ea7e6a3f4c2cdc9a95999d84998b38bdd4aa921ae98f26757baa4d2e56517159aa8bd59cce4a47c8ab243fafc6b81b59dd48fcb56ec7153a188950c4cc7e9e574ae929c0a8c59afc59c7e2e0e29d23ed71ae2b6663063e4d98a42d3)
(b 110
(k 0x7ea265a66f352666063f412ba4eeea21b29a0827b5cc095d8b8a7606b3139a93b2bb3526ad30aed4e773790d84968fdba8b3193411932d1673725b134854e48489cb56e266c12b31326e4b56e5d62eb3768d751d2126657490da677139acf49b969b78a3ae85ebb46eb266660469569ac9d52df03358f96913e5a56f952ea2eafd49accc89a70d9488fe248f91f37dfc9ad6c8f91f26aed9dadcac859ab677379691728e4b496e066b1f26a2de76c926a8b9698f93ba9cde435515a15b5f326aa4b483afc5f8cd38a7c9babe8b4b89a99255e6f1f19333608a73aa23d7f590adafa2dae49c8fd044cec62b49aabe712aa8b9dbf45691737276c959a4325)
(b 103
(k 0x9758433843438bf4ba4c498bfc48bf93c943e94352897132b32862ce3ec19b8971258fb04a5a084ee93292772189a9c3f4e21fc8f91fa295c5999c1c66a7ec951e16a570e29f0af4507ba0c957e1ec419594db04aab5c9b929aa89ad064ab34386b87d52a14a19438fb04bd8c94c842c7ca1ccd8337182fd28650e6645cb0c7d0a4ec8fd0ce31353b741fd5a25d8a24aa96e8d712f135f93d25a6711f6bc9566d913645c38d8d7e2fd5a5c54e4c45fd749bd1cf62fd2e21c7991f77a6c7eab45043ebf66647ddea760879c9424ebf9293153d0438d5494931939558f95b2c73392bf4aa8a752cb566ed)
(k 0x13728a43453d150ea7ca455e77254c4ac8dd94925a09110dda0c968a2cc60bbe631f15aa08aa8d7a2ca5fa898a2ca43f54a9d113a2ab49696398c7c96b5d0b43106515132155a1fb554d8f32154e4a4c0927475f8aac7c99c9452da54514b2d5990715b8b9f452b5c25d66c9091226a93889baa5331f1665149dc7dfa155acc5e821333b0b31f9b8c923e7113353b06269315b8b9073e8a4a0f17649ae2ccb08b3aad645766f2126f458fa15ba45ca1a744edac90d6c38961ba9213f98144ddb3b05ad4f9f1f16a45d1f3fb5da7351257793b908a2c7d826b8850a92d88559d8cb1a2ea1b049dc8449b5d1a374a0c949e8fd9292d13776cf47ec96e2b325b2124a494dda089d69b5cd24ec2ce66c935c7e89b96e76ef0dda48fd4e943286226762b5af492db4d4b27)))),
⟨(b 198
(k 0x40463bec92b6480b947db2c7eb84499e649451566fb6193526af36992d28301729392132d1f6142e16087dd5dcb357eba434df634ca2861bec2e88d4fbcda628dc38d609352461175d69bed9631b232475d2ba31eaf0172c74578d977c147d89ab1ce1578b31b32d302c58af302a73ac05caf9)
(b 188
(k 0x27c59c2c57c144b5a6e90af8eb64285d2fb0932ce1212f097494d82bbcf91365d88ed1cbe4749a935a5a728327327082a72e223a5ea74bb418bd2b416c5a9f0b699798bd53f143ba4e2fc997994eaf59bc42f2a77d820e3a18a3a52683d5acc499233aa3aaf15ea79d2a7788e93ec53bc45ab6462b85f2e5)
(k 0x8e8a19ad2c59882d7c36105afedc6a404c7c9535116406db615758265d5f3476fb1d04365d227dc26596d12d59ba6e29c84fba5ca2cc53b95e34d1257889f7086992d13f2578d7cb29818cc74c089f29b81c5b84606e24b6f76da38d31f7250fb61ba4968d37dc7477941809255564624e8b2ab6d9ca5af14b92d1a6e915557bec69bbc5799b61be43c8af07a8b5083c8f5322bcfb4a92d2db390ff81303234e87b1265d5abc5961a6fd282fb0d21f6122758669ba4a08af196d37d9251a7477ec74619250bb1932d5ef9125afb1631ee21f457af435881508452e235102413c85ea3a472ca74fe17457af4b68a7639258ea75f64049cc2491d54b61a41e8072c8c220cd2bf1a606d165d5abc566424809fae92331d1f65565a32c71abe32f90ee56939578c72125d5a939424a759bc5cb4f))),
(b 142
(k 0x29c9993365cb45f96e31d4f1125a14f81a891d8dbc463b844a54e4b682f518e2feca544d9236f1272506a3115388318f417a8af8cd64819032731b78881d35c24a5417acc47084db668252c395b2a74e666364cdb85d345)
(k 0x15910698a742f463afeb30b2ec8f9119c98ecb0826991b2a66b0d35fd359626ac50c7af58a54ca9b16070d2b22ee06708bb0ef459accc5b53a31d771b9c8a728a564accd57ee927a9494527b595f959516230d2222b2a75fc6e5e4d4a6ccc7296b1b0ee6fdca20f2a4d4a726b399996d8dd14ca8992c6692a77f3845371f7b0bfce6a7359994531d398dc0e3ef128a196b35166e4bc20eb263c2d7e32e06f50f1a28acbc541145ac9539aba470c6c4f8bbbc89fa089f10ae18dd358a40c81955a6bc4ad8d3a68a714ed3acc447885f95388d65d254c42b86833526e635d3098f9830b5b1d05352a2364e1bc8b6d4e822233574d14a9949a09092133574d644685fba6224f5b22db3570c3616fd))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : (((ClosedState 279 (0x260010280000004000000000000000000000000, 0x40000000000000000000000000000000028ca108420000000000000000000000000000) ∧
ClosedState 279 (0x8000000600002000a0000000000000000000000000000, 0x40000000000000000000000000800880028ca188400000000000000000000000000000)) ∧
(ClosedState 279 (0x20008000600002000a0000000000000000000000000000, 0x40000000000000000080000008800888028ca188400000000000000000000000000000) ∧
(ClosedState 279 (0x80000060200200400000000000000000000000000000, 0x4000000000000000000000000000080007cfb100000000000000000000000000000000) ∧
ClosedState 279 (0x80060200200400000000000000000000000000000, 0x4000000000000000000000000000000007cfb100000000000000000000000000000000)))) ∧
((ClosedState 279 (0x60001280500000000000000000000000000000, 0x40000000000000000000000000000800028ca100000000000000000000000000000000) ∧
(ClosedState 279 (0x800600002000a0000000000000000000000000000, 0x4000000000000000000000000000000002ada188400000000000000000000000000000) ∧
ClosedState 279 (0x10060200200400000000000000000000000000000, 0x4000000000000000000000000080080007cfb100000000000000000000000000000000))) ∧
(ClosedState 279 (0x60001280404000000000000000000000000000, 0x40000000000000000000000000000800028ca100100000000000000000000000000000) ∧
(ClosedState 279 (0x80600002000a0000000000000000000000000000, 0x40000000000000000000000000800800028ca188400000000000000000000000000000) ∧
ClosedState 279 (0x8600002000a0000000000000000000000000000, 0x40000000000000000000000008800880028ca188400000000000000000000000000000))))) :=
⟨⟨⟨(b 172
(b 187
(b 121
(k 0xc09719cc6c588adafc1c31cca31d2a51e3a2bf393437183d5c4c6de5ce8a41d96236ad41eaa3028dc7e8f792aa1de3e2ab0796a8b4d25a64ce2314528c5b7cb656514b128aa583c3c2761e83d8d37)
(b 181
(k 0x3444b6e31d)
(b 91
(k 0x29f0721ebb256237a1a28779c86db1ba455e3a56d651a31b9c848c765acb1fa4b7263031d32ac62a4aa9c458994a18388556b4c95945878d18d8b183857c6d5acf)
(k 0x64c51996950bb8d96783ac4c5ad4a958cb4865a554704758f65bba8e37ba94713d63d9d76d11424758a5e90751c8fcad631069ea8eb18c395a2cb39c44f5e739638c523ebd23a2557b7509558d6c5eab59e51ca923e1c6c6b50b13b97963ab5a641c83a55af256e18e2b525a47f86bd20ec565a4443ece34c6045097e0ecb20ecf5486593940c1d67628a114210f6c32e8c468d19a55222f9b50ebc4e60f6728e3ed963ee7a0e3718ea0458c5a255534f6888d1531f55539091cbebc31de74f042c7f6631c5a813455b5f23e4059646d8e20ec76296728a8118a4aa457a47c65c1d52684b8c1c83847f0ee25d68e555888b2562c6b5ea9044a9c48394728859a7aa4b8ac5a373))))
(b 159
(k 0x12d18b372b33d137ab93b96e34a09aba2941ad8a2dceae2eb1f5a4428c38b8c94a8b9d9e0e5bda345a78c931f730e2a51b3173167657cafa1b690bb68d5c53d166f7123e33c67993734a8cb3034f5296f8b98a55cb7d3da24b42968b4f83d5442945afaae31c60592a53167619e21586a92aa296ce2950ac9a7d8c61941177636995520f690d183dbe1a2949bacf5914b550c5d7aef49968bd2eec9192c30cf2bb14ba94f52973a4b468b2b)
(b 155
(k 0x14d1a23258647e634f29b3f1b61a6563269e282c99fe5c9e8c0d25410ad61d14688b1d3d92a12d253e72c78f98b152142c934e5c64d9c999fd7c5c55b55e362b446d7d5b2f231c52b4d623251b7111acb9f94514b4f95c74959559f864d8d2b2ab3f7e949317570c790cfcaacaed25a4c5d7d171965569f3f4ae7335)
(b 163
(k 0x4d4afc74b18bce94afd8eea2be8b0d22359363b4b1c8e85c6cb4129f8113ba7da58f1f29e63e765e68e5049ac7c36d3347b18b1d0469d5458d935f9fc045348e53d2a8096f8e93118b811a2a718bdf192679a295afd14418566577d1b7473e94f28f896385beb32b36a34596d8d3d479a94719663155678cba7a3e0339)
(k 0x56cb4c99734ab1cb98cf1454b010cbb98c9186cbc489eb2e0238b4d098e0ee2951572e73fb8b143f56b6363c3433ccb5298a46cb1a14c510d5a92168e258e31cc08a3daca4dbc54d3e5ad18ea6b2b09acad921e6bd14d63b26e636c4fd7c31e6257e735b0c9a28cf8094d63dcc6dd8d2a2037332f5715b4711b2038fc9d3ca6935b1cad6a5ccab95fcbab4b9a14556df2b628b9cac53e562b7afa3c74a0c0432d92c596f95cd44a93228fb3c58a910a194aa99b98c910a5c4aa9912aa9a7d7da31f)))))
(b 166
(b 116
(b 178
(k 0x3ec972025d5622f27f0d141dd54a2fea326a7b14248562d125a5fe8a1f6eaa5e58cc31e2e2ee0e4294a10c28466546ea569fc5beea9768a04568f341d4a1a5769b0ee4050226e710d25d62681688bb12e5d2f21a6eaa34c95314254cd25c50b4b52ad49a847c68abe06ca52df6cb)
(k 0x53429a5f5acdc4dd6a43d4a5fe0f3522e22644e977547e6a52e5a2d66e5d48b85dd2d6b3714a83cb42274bba828d6b75dfcd4f77925632cca2ed2d12bcad34f331650577375a8a0c1c65ad485548bccd4a90fd3dcdd5a2a2bad94c0acb452ee14519e26fe5e6263ce0aa39811a597351062b6962b60f2d52d0c50c7ec7e8e5be265345d69b1f28713286a6d448987f2ef4a549752dd165650c5a828ecb81baa0c416eac715b07969435a551287454b66ed122e3eea610752d0cc4c145d9fb1f28a5e6d3479a97531c6c4774b2430796917286fd4866eb1))
(b 188
(k 0x2bc46a3c41b943bb64798fd3b93110719ab43ba82837293d2567d26a4727a26a57ba926770a995a1dd24f482a7a7f11a472564aea25ae7a875db44388b1479412623b93d4391ef30ee8372b248385bac4f92ded1418d12df5711e5b9073bde450e5b6b5692b4c63650d070572db45e61bc3f9434795c34a1d76cf)
(k 0x79d4490cac419798294f292bb67cb4e28a1b2f2a45c58d2e433d14d7e8c7a89219e97518e295f2534a7dd5a351958488918d87ea8d5ac796d94ba941728c56c87161426351bab95923e4b59315dcb496931bac059e2345be57752eb011f62855a1a5772d68a5c5350652e7a2eb3d7e8a5243b126ec2acad2d349e8d12877d958c3b1cbe86e62a4dd6a233c32c6e106c7bacc60232c63dd48320e2c6a668c6c63806cff9767ab46cbee5ab719e33d762b4a5d5c52d7690cfc0cc7d2bba943286cf53cb496967aec68bec89ba5fa28f4318e33ef2ad286416f2bb3ee5b35)))
(b 168
(b 180
(k 0x51445eea58e72912ea4dda2bcab445eea41c439175eb3c1c62ec932c24e6243b1f0e54411b17baa1ef2bb16e1ed7612643aeda24c596fb2622ec5acfe964f60e8f8a520ec910ac52a2626d2d155656f32564c52b3f92b2631f5d9051872b29f31ba8c0d94828c78bdd596d3)
(k 0x4c467996ef0cf2eac395d14648cb23ed95a91f629378b8a5cb44e5b3450e221586658bb10a9f6ca9c8badf12bd14f9f8a7caf2e25b4d256695759e92b96e5eca4fc6166f4d171c2cb4bece4b897d9c939173a5dd7133d1763469e29775ca8fdb289f1e79517d9eaef1331538bb8aba4713313f4a7cb441937cbce56e4b4bccdcba8d19599641ca5c5c398cb3fad7133169b1c53cb2965c097317b68d3d0a53eab318f96713d34d4c55717079f92d15e4c52b574e66e1f73f1f745262d38bd7ca79539f8fb1634f535398b9170afc7de669dcc69b6cc195f2ab738f96583d3e6231c5dc1cbcd4d1329e345f7179e94f13f7997d53e74a58d3a6886d2eeb6729a3cd73bfa8e5d69ed11532eb737994b69cc46997b51e3e34d0dbad565751))
(b 165
(k 0xa725a5342dd4a52d2b2d51432e633913e2556e262afa2c5f12bd3122ea471a247ee656d2a13fb9dd53931e266220a2eb2bcbce4596722af73ba9575d6f731a68b716a265a32b2ee1a32b173ba975a698cbbc4cc65a44ca9cb4bace4c591725482d2eea2d44ab457652c8698cee1a32d5b8ad76e267ac71a23463e52e7a6049ea7e5ccb9d363e89dd4a6852b46fb459887728acf32c2de7aa2b6ca28a76596563a4c596ee2f440ab7862f73619ebd2ceb5a594af318ee51554a89ea54b292ba2a06265647752b4673431a29d8cba59497c96552cf92aa1a3673193d5551f172e25958e2dd96295a3439ca3f01)
(b 167
(b 180
(k 0xcf179638ad1236344f2e34c69e5d563cc1255ac75e848ce4bcaec9cbec68b4d962d4cb142d17496311e31e8251407b1d5b7915ad33a5b7431a2a19572f434eeacb107c38b569b6c6595f68ba6fe62c69bf6ab3115fa98d134c68beca397fafd068652d5f29636ea652c6dc1ebf7f1a634d8e57e0f471a634c62aed0e3453234db6345d363bc8d3aac5c6996316b6f70d223cc67ab442aa4595a6b5a58d3898c56d861d8c618fb47ddc428694486948dbd932b)
(b 182
(k 0x256b52ab1729e29c96d3f2ec7131a6941b2941aad4468a92254bfb46625550728ad1a7d7c3a5a20d1bad3e5a4eca9953afd3d41aa8bbcac2dd7af3196fbb28afbcc6d8cf152d1afd3e8b43)
(b 176
(k 0x179283050d1af8dba99570d3878bb63d4ca989968d7ee7311a215232da375ca8bd0b562b6cbb0adafb4ef2244b7156ed18ed110720f7331b4c1770fb8b6e8254c5eb6443b45f743153ba8d12de7368f517d8bd29ac717751a0cac5489520a85b9901192c71535f6892b838d11a2c71659596fbd905196a915a5560f79347aa5718641ef232c6996d52285a3a1a18911a2852bea1181a1c0450b1ea74f)
(k 0x16517563a9a34469d0e8a54457e2ea1d1677052be539da29771698c6bbc89996a7202ed17180b4e9a32c345a75f2861a34fbfd04569714ad8e4ad924ada2659d263ca7dc4a7cada74dba85e879dd61eef0d3bac05512de665de53eea29c79b2d01c0aa35f27634e9e5e953346befdaa94f2e6f316ead3ba283755b97d53bbc18f7f5bbf4c68a6b1cd092b1cd0eead32567d92b699492e707a7d46ca34d4b10fb2d3cb88d1ad8a7b2e84b29431074f1094e2d54379a97752e643ee23cecb490d157977a8a1ebb1a2255b650d4e50d53a58951a34379d7e8b31))))
(b 163
(k 0x54457d1441da33d2aa545765569e59dd2a0ce4619012c77511f3963880b3cb1b1cb1941bace69e23c47ce44794ba28cf9cd3d3e50cbcdd4796f21933fbabbc7c98111e6050ec7bad44b3891a7ce42f2c9479a3455d94512b5db24cb7d93d11a2a686ef3162a6873930ca298138951227454a9879cb45d22261a70eb5187b19647d2f244f12658771466598c34aef027117950979388a12ff792f9a10e210dd44caef122f3751022856a5fa38509ed974b1925d4ee34450ad68e27c6898d4652d96c72c65e57619743b4a8b0769cd46594d545a661ca89b63bd9661da2e928aa8bec80d04c651465ba46d8c9a5b4ebe514595de618af89589d0da2e90fa38868996de54495a854e5458e2c4a6ad482aa465a8696d3ba84f6a33529a4febe4f6a375192688a169d157731)
(b 161
(k 0xc521ad14f4568ad30f7b9bcec6d9763645eb6c76b1d5a3b463a1c5da7c67821c08389dede27d8eadbc865b446dab5a74318a5cda29f8a5176b515ac59d8ad17b7321a4d4a8dcda6b5a58cb2f6db1da0b767b6d5a36da779186295a65940396550dec349754ba5428ab5a2e9a1cc45a9512ea43d4b2d21e1c4bb296a5a1cc4ba94da8cd72a10fa1af4a29459a93d2df352c62055bb1ba9359cb45d2514658c53461e1a2a7a8dd463ce61a15abd1a68514e2dd8e86857a29439cb16d72b)
(k 0xb52cad586ca9f23890e5649a629c24eca63524a52eda351131c890e3465a06968dd476cc6cac72863a4286d3b2df555a8975143bed3cf32eb41a29551a7690a569a0e34de7512824c5a6325e7459a8c70c7b59e7511e7459e8d10d1bad04bacc4b5941bad545d6ef3d1a63471236ed745868cb12a32ecf3127b3f1b618aed5561a314a2b45760c6d169cdc4c6ead19532ab672a77f869672a654da375a081029f6d89f48b149bb46d72b1de41db636ca4dd447d149a8c7b8de5762445c576d10c55bb6e825bc6d8b1e1994bc8b135ed1b89439306d9c7870769d0e5b0f)))))))),
(b 157
(b 167
(k 0x8523a9315eb72ba1befe34ca4d6492d3f5e7d0b734ad65fcbf9a56a1831d424bbb950b732f63ed652c7412021c2fb8ed67362f442d447dc74185e6277364250b7b1c2609674519ba798bc7d668e1cafb3cc72e3c798f36096745b5cdc708c37d8b1cdeb24066313)
(b 103
(k 0x598755fbbc708b744dde9b18f7a96b2d42cdf69d658b36cabc4dd2e274f9658a313abf17efb7784fa144c8459c53a2269f42afdeac3)
(b 95
(k 0x15989d4c5b8c718f599b91d52e6c255f74b1a62a4710d8afa587ab4cfa31c7ccc55989838b4d4b7b1ea34cfa34cc78994aa12d727)
(k 0x3e49b89291d35bd68b5d15e9526e4768af32123066f2717b0d92710b6bd791d1bf363ecac95918d4c3d8d37d9597aa84b1c9c80a3a186fb4757f5098f93dac5798f25331516ba387023d43ee9e1b6387b1a731515e63e4c7bd64f7b9b967053d1e6ea123a5654e24d8f7b898cb20228ad323abfaea0e4b54efb202f518653ccd9742be529f69bccef1ea9bc9d4a9d13654c5a91d458cb579a451c9d4a3ec9328d522fc5288357be5422fc7aa4c3ed42f93cd0a2bc57d4c3e55e854a94928f311425166a70c545766e24cc3a94969eb37ac937a78f9186f5a2c74578f5619432526e1c54a294a3274e8e1136b5c7452c9c32df628a93bcda670a8c5166a564f90b227d0af58e9d30d67ce364ebf19632d5e5da54fa4545bb8452937cd937988b3136bfac8d3a2c747a9716993772c9cdb4b))))
(b 166
(b 193
(k 0xd31ee78c045f95b3c4eef9242a3c942e95a0d27b9b4ea384af95f7bc045097dafa8f251c2385e24866e51e4af94ee4ccd8f9368d90faf9568639b59b5e97b24e7d10a0dabf0f2e3bdbdc7da4ea54e8cb332f91bf7da74b8afc8a925c0d847a8f5292cb7dca6972f06d9792fa5856851ab4c39b3364ddf69d50d5c52bc6297361a47d15f21736a508221430a94da49cfab5a58951ea9926e2ff366d1d28510232cfab55e8afa94698d35f8b34b85d166bf52dc44a5e22d5b257c52deda72126e5146985152976f61f4bda945ecdf17474ebcc808bf788d7afc7da5cc0acc78b9506136f94a8af16a385caf16399b167550d22ce6e13ab3afd1c5ab2de71f)
(b 181
(b 173
(k 0x2b47a97b2438f54cbdd7e023de2a24a6d7ca743e57bafb143566d4e8852b6f7d3bcc3ceb232ee215b017289d1962b4da732b3237a9252023d4eb8f1a6274e2174f25c44ebd5abafbcd836b)
(b 188
(k 0xf9182f117a56c78a0d8a2ccf18f8c11f2e5b5e047a9212d6f57c835bd56b80a3f5d3123e6d74b2b65645f5b3a7cd97daf95f1cd8db594b23e306d7a72d6afe6cb5e2e8ef3)
(k 0x31c7aa847aabf6b1434b30218ef1b588515f6b7a8f152e8f2525a7b94718ecb7ac547898d1eb936052a55c7a95b8b2f415ae5c6daeba25c5753af563c0452a4a32dc23275b52c2c8cb39dadeaf92263375731b6b4e8d3659f31f2b62f74e424698bd60e34d88c3a486d65bd6d6404b892d65b4cb8c2456e02b584adad96f5cd9ab52ccdc7c4ee2e8ef322a31e0234c40bd4f91f275d39015758a3d4636f3cf1eaad56cae8f5e7d2eae2977b07b5b55cf717b5f2c347798b2becb98a10178fabe6c587375f8fcc4568ad9b4ea4048a8beed726ae8f9c0d6c2fdf37b4e8831f353629012e22771f5bab9cf18f92e4ce78f9c7d5e962f4cdd2de721)))
(b 205
(k 0xf55fa547b94778d1478c9ca2879b0493afed62d69524f01a995914af362c78955b58bf79d1462b8cdb5b1823c4c254eae2d4252a55a974528a590921b0899262a55f852afe8a6d79d2c4b6963dc2fd4b4bd1ab65d501789011e35b0f534f7b7b90189e2c79af6556d761227530a51f313c598b92b8eb238c798a5d18f97895f92d2c495c75b9089edac288b4929531c9f4a98f394d2cc7872518f194a964e3dc78c046c8a5d19e2f9147a59552bef5b5c94ad95b0c15fbc5ee62c7bded4a4a4c7afe96f3a2a747aab2a28b51457adacea6ac6d24f6b628f11297c904a38c3929212d74520d2c515f3134e831de3292962096b34afde6bd)
(k 0x4bc4bef65ae2c9788362e6c36842be58a55492d665e3c4b579af4ab95913285978b579d2c40971ac8f13e478bce8b6b2ae3c6be2aaf3ac913a2c7c8f8fb8087ad062a55cc7bce3652caac7c4ebcebe404efc7ea652ca4842b0dea66c7bdac978f589a7716494a0bd6fabf2be1c2c7226bf326f57c86d2665ee313a5de020d29569e5f532e631c28be4b5bcebe31e271fac94b254b0df43e44daecda2bfaf4eb8c63c447c98197d4e423d492e9cf19814a901454d7e7eba4560ec51ca41deb6b1ca26df31f2d613aafafbce8a30e6d0f9af86d1ee68ebe3d70e9defa04b5828bdf4fc728a4297d312658db5f4eebe4f5b))))
(b 160
(b 199
(k 0x25f132a22be02708af799f479af4a0913af8cb3e44aaec939277cb14658af52bccfa66d371f281c4c7ca955b53182514b0c86260d35f0a3a295f72c4c7a24cf913ec53e9ab0a77da5cc10fb8f9ab62c4d7a85336242ef289023c69e25aef13257c72e512e4ca9ef13e8d32aa30df6971a6cb1f6e53066e4b496cc461c844b71f7b14e29d8657a14799abef931c895f5f14f2752880c6c7c8bda894dbd8f180e3c658a763dfc63cbc71d7e269d19626e26080c6e06bf126b70498c70abb13a484d2c77888522a1478123e1434cb51b698a31c2ab126cb26ac131dca6d)
(b 167
(k 0x4c4bb921cd9f4b0893728f113b251a761909413c6635f2a2606c233761a2a6313262485e224dca1a689bec78b950a1f4d78e489a047c9a56b732ae5073617a85af8d3dcd8f2a225ef7471f627582615cb5fa28e12af8f51c5e8efc28bd638c74e80f5f699cdd7e4337034d7de218737147a8bc4be424b2834bce8f3713a80849c86a2f10f142816bc53b5f4b8d316b3726e4ed7d964043c55f5f09d3bb1dcb4f)
(k 0x3c43cca27d22a4c6ba3e506539e6a51037cc4cd78e51ca3cc5af1af880bbc06d7ef352d3c78878d5432eaaa77c8a514aa73c5e73724e3c44bfaf7b528c3a277bbf880bc478b1dcf22b7b17179c9e6f8b2fe3973620c90d74788f1c5ce5273e99b19b78a5c6d28e3e7365ec36e59b8c52a61847da075fcd92fbddfcbd95380cde264bc40df6c53e54aad336336f1099933a86d3375f7986d1e2414e8b5041a7e4c579863044d9b5e32f0c39087a3c4dac521225de2f3b98b510178e4c809f69d12e1b5dec51de31c5fa5de25789d61bce6ebd)))
(b 142
(b 167
(k 0x2cca895fa7b2cb895328f4f29faf3e96b56c4e8bd3497fadcc42cd0a66e8f4faf96b166852feb5b9bc4748a3d3de22143fd3e4255596c328a5cc1c8a134d7e62126405e39b0aaabd0613a2d53d7e9ee51662ce9e2b32d14f216587dacc544f7471c23eebf21788af1e321242cb619012d72d12114f2daf95980d54658cb80d947898153d1432d8ae172cdc4b6fe63cc7aa77fa29772740d37742dcc808b56590110b5f789450bf33a15c37f98945173b1e6cbdd1e6f13)
(k 0x1cb3d56cd48b39e8af65cdc9497b0ff5b9b9617292d0afa76637f2be0d2752be9d78d6caf820b2cadbd95727a555969dadcde072116626ebf7a937658cb528b705f5fb843866ecb7b87f38462b644db2dcb152d62f75e2f5322d73d52ece4045fa4e396073d1e331486b71b25a09d94dfe0638497af68a454b393925e406c277ea6a7add644e87aa76b70334a2f6e64bf16576b6a5d167a2d471ab43c697a714e568855eb14658acc04f51765fbc6ce1eaaf1ca81bc6fe9d98885202c99b4bd953316fead2a34b2aa1e361262cba88a9931c7d6e0232c90d546590190a9c81833b2e62f5bda766f13))
(b 136
(b 167
(k 0x101203731325aca38a2d1d0a28a51757034e8b6fe2cca2daee651cb8a769f5f17e54cd25eca89a69e132af66c2ead441b989d2ef730a8d950a40d6b7f8986909912e2bd66bd429ab0722fe062d4edfc44d32217377310acc8414ed3ebf312f654489ded4129f214e97b514bdd3cb2c24a2d0491c87362b432c369d0f642df4568e91674f0eb212bb454e8690d39b2726154f6342b944a8b33cd0afbaf8aec8c3482786d3b5f2bb512721e75f59d14c095fd292318781bdc868e14f810f3afaced737)
(b 172
(k 0x29cc7085c28fe17a6dac9674ded65ae8e2d64dd3b5b81c9cc197d4e8a517d4e9b6b65645995d4ed16d61243a9b4be94f94d2cae89d71a4f6b848c706d52d6c9b8a51a675adc86075f14ba797f2febf838a513b0781cd46596b5f96b16b37598c11374b8bbbe8bb25a9717eb3b59b4b594f94ad61a13b5b0cbacdae0701)
(k 0x46c93bcc8dc043cc89a76ce5cc538a765c3426eb721b08f322701a2a54b9973d289792fadd66265648da74a0dae4e41e46bf09d9785d996b390a36e32d607244d330124327ad921bfc0c90abe939132075f2b72716a49ca8a6481dfcafd3d3b4d55d962148990396dfc2be9d89a4e66e073955d8a40c9cc9cadc6de62744ec35232b64a6fe264acd9d3b1380cc47989d8086d2a78b9c8a0bd4b9b0b39b59591cb4d30a5ae13390aad35962a30980ca61a32d5718a16b5f9d60225461a756b79c26464244c6f6cb18a7095b93ce4bd97f13b7b81bce42384ad85f26275bdb2c564c5d966270ce462ab65e8e92b656eb3314ec062737)))
(k 0x123b5b4c216b62b6d62fc9b871d6ebeab21229d96a34ebdc8a8a1968a1698d380a127081976b79c9c96a02405a634cb5d1452bedc3152120cb5ec25e629df6808cb70c7e6e274a5bec61a944e91f79b4c59859b65df092724242157f0d9a85ae1b37115adafe4e13abf70bde4ae9))))))⟩,
⟨(b 231
(b 193
(k 0x4247d93157dec6996e3ed976d2db011fae115e65b1a3edc63f469a5ccb53c44465f61ec3dbcc61bee8e65c59b645a95d297ad2c96d80bed961644e99765a2dcb1d16646472d7d261b2fd32d421fb471a6cb8e8fb809c2e9051c659632d952e228d97193855e2cc18f578cb2d8632caa9578cabc59c0456b85caf923a5745085d4ed7c6078624d0b6d618d321442a6421506a915dd68b3cea74b62843e80b4c8cb4a8f4166472ca74658539ed677d1233d89d2d8af6186913a5d54d1cfe2bc53a8465a54638bf578a70bacb508bb0bacb54954798b353a143784d04d322ecc308a2eacd0211d69accb29d7d8552144997495242618350ee030c20b2e229cd620cba5959a74318a714ecb7d85d4faa42c845a74c240ab5ca1f43e9a43e877598a11266965afc18f55e19393d830a75ca2be422cb4b327e3659756af1)
(k 0x34c53c4488b847cc0401da62ab2fd1941b18fd1a6e5b08b719685b4cf6536963a465b850153bec7492fbe81ad32b30d38eb2df632dca1a663f874d282bf5abc46c8e18e98629c62b85ca2cc3a5665b2f27f0e9598e956ad4bc859d7ca774b95e252c4ad05de3c442d45011cae1222af7d8d32be3c60aa3c748e91d2e7056997378abde745049ba612698e1217110d3a891170ba4898c170c75fa57441d04a294570986e97c91d38474c04708c7888c31c270cb2e8eae852df018e870b95d29d1c2f90c77095d69b2c7c8c3888a89c2e574a9df64744250b6cc8c88bbc4755f452222bb712978b2236f197738eb4de7591c251de25d857976f9ae8f1698e11f229cbb78a6461a224e5e2cb166297311c283698c761c2df62d465db457d7c77b1de721))
(b 225
(b 99
(k 0xbfd6450a0b570f1a2d1cb08d3a68d3484a8cd47dd94b0d06620e3411d2a7a2a4e6dd4148453d1e9f7b23a285d23c53126a3ee3b59484b25969f4b1e260472d76f6474ada58711f2275d2590d37d89aba5fb8bac83c57ab0dee42938a12fea39643e6f6535e2285d2690d241a7eccb0979a3a964246989abf51d2cd2c7e8d374dbeb21d64e6dcdbd046987572d6478c84788f13a8f154d1e9f9307a1a45797a590b37eab4e20c2ad17a3c63a5946846d745fcb269182bd49cfa2a4578bf78dfca6ab313304eb73)
(b 87
(k 0x5146c9971d10153996e5196c30ad8c8cb9aabd2518e485ca475a652ca5f0c59859c75ca34c69c7587ad2c84d5caaf26ad33792123ad30f65be3ae58095914e29d66bd2271d04fb068a2cc59c06b2e574bec98997396223eccbb4e3a51c9aa22e51a6c170935227c30a1a3d3c619116987d8d3a6b05c35974bf4bf8d3659b39c9252734fa68e10bd59c94d39091d5749ca9a51642b2d3c3ad04a6ba5ca5143a4374d0de70c6e5f53f217d94518e52e42a2dfcab945a5c4e6a3ecc0de4c0c947497b508d5abb935ecb270cc34f0b3c08e5136b374d168ef1)
(b 243
(k 0xc59abc4708372267f14ee578ab49a92120aad7c9fb5d1596593924345789fb251fa3c4e5a28c3136ef03962bf6b2e91d22cd86405ca30c619fa30cfdd69bc29d86e9406b2264579d4165163e459b2f6a371fa78a7e42fb12e3bcbfba4b8bc5663f45dbc64223afb3c596142690a763a35ca2e37b1e23c55e37eb47c8fd78a6c3f5162f4d2e9a3d3c4d64a495f234de2495fa15e9f7d9152a24d5d313125c08a774acc7c8af7db043a84abedd2e50e578c168a2a4af86c1d76e351fac1938698b384ba405587251a630484a4c51a9dd2fd0a730dd2f90455f8c10b8fd1c3ad37a0215ae574beeb23bc779323652acb07f78acc085162be79152690db945992d1b87cd7c59d64d63ecfd3c53f7f12dbd86915e47586789675a23afd1faf14d86974d1e9e3d)
(k 0x57c6c69f512ff69165bfd5c3f6ae5e64249e8a5c47ed1e9f7b18565959bc989b28426b2e9b8d2c4d6ca32ed249c505f35d3874f4d97f1d46586b7ca849a89f908f9a297fa7a672e574b4d3c5055f571836f8097f5c47cd1c1fb474591d1429f60d65d3a3182406422bfc31f63e696e9ac84f8fbacdfc80c84e18a174d1e9f93))))
(b 189
(b 203
(k 0x31c69bcc2abbd6534e5873a56431e9e132af1e2a9d9954386b29d1e6b53594f2f70b2f53e69cb0e74799e22f5de7ea7c658f97294f6984edbde26b2ceb47c94128a5ad3cd629ef114f7895478ad53e9b037ac9152a9494e9155aba4798f13ccc2a163d9088cbe44e525a7bc53a1e34f5ae04a29594c8f317afb35f25c28f93c5935bec2494d6becf3858ef2a216dc3597499d16e598d93876649470f1cc2edc90b1f13a30889d6a22cc599a6bf932222a48de3949d990933b5d22b45dbdee9e85)
(b 188
(k 0x16d4d5712da476ca2f6e2af8f3e585b5e3c55ae2ca08a7bc5063a54e0b478abde77b23a4570a1a715b8af22baf13cf027149a8e9aeeaefe2bd811b2f323a748f982d76f7b330a575d2396c26257a2bea23c5c2574c095d749711eecc78a6aa89658ea771653cada9c3e5cb5d2ba2fcaa1825942bcef7a3)
(b 168
(k 0x614b0dfca78d95e9157092d15db4dfc69dbe6a6a44fd3c273b5bf87cdfcabb3169a7905aea74ae8f35e8d3b0911a7a16be2bb5fc0e4cb4969604709619aa16b62f472b84686d2ae925c0cd6fe2c2f1366f9386dfa31f60e379788d4c45562aafb3cd961f6f15e8fb1a6f33475d8594d2467ed569f7b)
(b 198
(k 0x494222fda8e2c29ea2a69c33a6121a65954e597d95d928f31df25c0888a6c7b246a72f492d2ede3ecc6c24c0c96ffb32aa3be123ecaf928e910b5f04ebcf5b1d698fd1fad370e4c928fd70857c4488c26a259464df6d30d379c9459c263ba3)
(k 0x674afdfc84909b68c718f9daa911a695596decce842a7dc3bf859a16de274ce9811cb6142dbe3a6044f8b342dff122bc969ec6ca5c84acca88e1ae8fd9696f849711163e5668533a9f31381aaa76f7a31425777a59b0238f5d38f691a66b5676f8e85091130b0c7085ff1cb2575425510a3e56a690f996a12a9bd8e90efa924b81155b4acf1206c598cb25ab34e8554296459878acd0a69afe4cbd8e125a3c56a59d697f1a77b428c7316536df1d2137b0e5429252df658e9df523ecd69bce8a6c3e8b28531647752e94f85be3234e5b1d2a25c6123f6caf12e325356429ab4c92d4092d34ba56623ad32bb094b496d6edbb3)))))
(b 201
(b 75
(k 0x121126b32a42a4eb5b1e62a4fe5182d167391f3217ddcc1e8711f6a92ae4c3ed4e515e60d2a7a795d0f934d3f662cc82d647ca8c618a759bec6288d348a7aa45ae5b98d317b551f21a5e63cdd3591661e2592a861be4d34fc9dfc699211e7452ba908f393ecef63ccac9fc61bec3a8a703b96e62f43bcaa1354ebf47ea9dd25ed647987974c9f26c11e2186fb05ae51f6395e3853a8f9166f115ed3bcd3212ef15e87b0fb7e8a761b045398629d8ae524a77c8e3f4f6b3415d23a472bc4c29cc7487578a7c7c84178b1e9f63)
(b 87
(k 0x1452e34f2b21ee9f7f1e63cf56c11e6cbd6c69945a08fd74935798e91e3a11fb15a7dec748f9ac98da789fcb94504b4fbd8cb04b4f2e35b1a8f32e34f1e635127bd879ded6f1ad6f6e24a26be75bdd2fd0d9c5bcd82484c0d14828fdac8e3a7e2effb324a34de64740f45960ba43a5caf90c169bceb23cc1b3064e164f39e44c954638e50b3e7618f15486c618455487c8b3789e46bb70f90d878acc78b94b37fa7e4c618af698425d2c17e8ac8e972e05f21ec98985908f35983765cd40ee81a7b95e363)
(k 0x7ea6a29e3f6437f7ddec8a87b1525fd4227d32fb18715a78fd0f629c4ac32a23847db2c4aaface4c508977d87e8fb78e147eba4d615efb26a285f6f14fd8c7e8c3658fb3864a3ecb8e363a197512cc9b18ec37c89ab2c2854efb1831d1df090a7acbf5d22cc469ec6589959a8a32c05a7e42fb28b3578a0a2db591f693ab38d1e23dce4939598e89974acc7098178c843cd470532631420abf3240566314b9abc7dc6456acc36e52e63a5ca14f111caf91662cd46e9ac8a115e99909391e2b325af9a7dfc72863b98fb2b3272ae371e78127d9649478a7d323c478a7e9e30c6292aa312abb74d8c4c8fb659c23be0a395f2166f38e8a71a628dc2b087ee357f9a8a353d6450841518ef4f94f2774b047bb3)))
(b 99
(k 0x5fc3ceda908f3a2dec60a96534aed16f7b30bfbd8cbace4cac8f11a713304ea3e55a305e77315223454edc6a3a457be43486971bc6ff4f3665cf4e2f76e2e6d341472be469ba455c4fdce62f13a8e515f11102e917e42bc69f63)
(k 0x17f313211df634547885d8d94c8bb54bc7122ab970cb7cabf2afb14fc489fb1921609410a7c4d3d522bd5ae51d24d4a7a9df258de7592ba799577d880bec30df6e93ce8a186f90c19aba474bceb24749cba4598a714ee97dbc45791a27d5256b969e5743c53f5753478985b1901b98e52af13305d3452023bce99a8fb53857bcda63edc359222748b3166e57892d8ed3c7bb315e5d8e1a0838582e57486595972e069e1aca7abc464df112264c72f1d23a564a2ab35772ba5f6186e923ad3798f325afb2ae5fd57d1cc4a595dbdd14c98b30e141b9468eaefb0d97b31a27dca1bdb8c6e76ff4f29e1866f4faaf6378a746996f34f632fa7f789457c8c36dc52de2a2973acc4cb994b9094ba28f9acdfc3e4b9bc4ea29dd3637d9592de5bd32c11662bda76379870be431e223ede36302cd52f1166c37ddfe9e85)))))),
⟨(b 122
(b 124
(k 0x34c908a7c759a1722c6672114628eb32583a949d93328cda134a3529452132328b21468af15f5907b4710a03f4f49e124cca2c9e3a91212a358bac4f8a5278a70d6a5578af14e99107a787593ac429e9a34cb19d55f592d89f234c1053df66627e0eb13692520e9f10720e8f92df44f941898a58dcf546c928a0ca91a7a76484da15ea314f639b59258c3694f2273ba19949d95451953a7a7675146a55c90910a34cfec323abb0b1dfd4f3a8a352ae552e7)
(k 0x4f4a087fa2a4e506da4ce7ab71ce56453d8ee7998d74f63649c46ae5d2af2d294849eb2e918e326b3338eb2c529335a93316aeb236d7122a5a184ce4eeb58afca294524f1f7f8ff82861db5ce75b4c5a90516b07578e92b22fcbed3d6b0721242453d6abf6db5c8f92384b9e864cc65c24c08a96bafc32e0e245af4f123458e8b4b2c26afcac8b0c256b0714a15f698494310adb5fb5c9e8a5266b1658b169b264e50c812869905148ac4938bf2fc249385aabda70575c9457947758af7388520e245feaf31c58986848c3324a5ac5a6eb212e72ae6352e4beea20eaa20e12a2c769e35ca69af0510a2dc49d456ae720aeb8d8b10eb5bd844f8b7aabfc212b76385bb0e3ae7998b918d828b583abc5c8428c35ad5dae16b332ab3f83c7448838b6d6b2717624eb15f8b52aec314b5aa8eb182bae4b21))
(b 116
(b 127
(b 124
(k 0x21428d0a992245d8c944b44a2931486964858e3244cd9377369052970926721a78659dac4a28b119255998519b427eda58e2343328a3123771466d2273b53ceab929e5b6465363e1cb4b2e6422dcac87551a9c48ae622a9)
(k 0x11f1920af05102a75a8b75491b58c842a56f112da5d612344b7968b197cc32c6b723e2212258ce22ef2d0a340c46ea4b666b529a2134d3271141ac445911519756b84c994a7cccda223775aae4ef430a2ecd6a4442c76722932b55c977242a954c90d8e964ccb18a5979b1ad63f21172604a6ae454921b1a9d6b11a892311f98cb4a597f54865dd6c7090b9b19635391e102a71957711a1a84689792425f5a8b1242b51b659bb868c6e9e486c62155234442921a8b24bd859dd45198d02b55383ab2ca91124c862b56b831222444eb3b2a572af2825364653c99c4ca6c6c9997798c7e5a564b194d31edc58ea28f20a34543287639893ba8dd62234427916344ff7d1162ad93591a3470da2c6662c5fe9120aaa9551576d5884b9fd864b452e125d65b8917540ac7519894d2f35188ad642c7))
(b 147
(k 0x5b4a78d12da85a19599388f75c1c5892757c7c588b18fb849195e53457ad4d150413e5ba6d145d6b250ed291a8227e8b059398e5d4baac5d656475ac4a58a393b45c3090fa41ca7c9c52cfa32ea2b15a94b15f512e62c69662e9f2729629f4b0e3375abad1a544a2d2da26d8755644885ba251ab10bc9fe0ad170c842c6a22bcd115157ad435bac588b5428d1708b175a0f0204d54baca290a5155e66a04c0885a8ac4578a7ad6a2d153857d4457ac5722a458b458f11)
(b 112
(k 0x494abc845b440abdd229c88ba6a2444a4925ba8e5e365ae938a25d8d0c691102a788d464e5e4a6cc58f1f2c62d64e2e2264eb1112244532b55792112228d6b1163b5c57899284a6c9e22c9)
(k 0x1751a345424688b52ead182c84236ae335a22056a2d498bac4c58ed1ba8e116aeba2c448894f68846c1c82840dd50a4155ed1938af16ed1708a935c4cb24968a98896b40ad5d7251022a58e1d4aca35920fb2724e8d15e2bc50d4503115ac7c68905918b518ed115ee1908c912eeb1a2146a775d5e22285430f7272225782a696c170888a8c51a24156315a9f64ed11424cc99885bb9b4a37095928ca5ad64ec924e838bac8490f54cfa976d29e50cc5d2c5ad1e4f09829451228329a30eb32788bae4a21493b84204a1ddcbba15d241d5e2a58e5342beeb2d0bfba9b72529a544bcd4c53d36eb114864eb58fac4488ea1ae1fd6b059291f0715ab5c928a388b4686204c95086dd0c888fed15795344c41d624856b2575849105929fc53a8c89baca0b25c2bb))))
(b 110
(k 0x1231c2246e1a7a0d1b1d69f121a8a9c4992147453c4592222931271b5e8a70b153c6c58c756b1f1315a8b5a791d0458fad66626253e474d091919318da9c2c84099420662b599abc998a0cced29f8494317aa1133328ea4fae45d68653c909b666b16c83fc8c9894f8e93391d34bea124ee373d0b92b2c999c85c22629dd44b4a7cb18a74988fa6d0622e729e29b1d0a0afe3b7517e39e6723849311c3695442c48eb9eeb33909572af692ea29d235117a4fdac53d0622ff1323fcbac243acb6665463608b3327c99a849894f8492d2aa459092188ad5ce16b1116e39d6b1b6b888d0cb1951a1c6d7acb)
(b 104
(b 170
(k 0x1770714329b417f9b2564a3b0cbe9272cb448394d93d0c49c7ca7889c09721f4d1286eb2d64e5060eb192858d1435e8ed1365771d0912edd62eda2e1)
(b 176
(k 0x35c8387f6891d5a836c74b5bac33d4b0758868b3ce953c942cd22cb17650db647429e4ae9589436b87b50d7b1f)
(k 0x4a4bad345bd046bcf47f9114bc84505262874f287338ec2429f4329ea529a4ce87278e8a1c9c7f9590c2a1c9d631d7588ea0c5645a8b53eac4a7d0e3b276891d166cb6b96b2b3432da5de869082c69b6b2ef4393ad45a885a1b5e3f252224cf261f64e52c3ec9cb975852a0c93a4da220cb15eb84838a0c6ca0b8488ba54e3843aee71141c4292716941c448d87d41c75a21fca18cf529b4a5ad60eb1928a5286d70c0c771e4968ed10398ea4234622b55d88501bba52650db6445324451d1423ec9d62b52c614f115a94d1231b16ae9a1af63e5057d1625ac7c17aeb938b125307161a388ba0c9ce9857e357da38bed9e82366b3819284d1774170c742e45cccc8eda6c32116a20cc0a7e9e606662ceb1a0c243e874a9457af5720bd708cfa1a0c2bd6a29d7ae9c0c45ff45)))
(b 98
(k 0x4bea31d16982c945d8bb5894515f255c8bb4141f64e4960ab17585d8b193c74a29458ec95a229ca1bac96c7c5163aff5e8910a1c7e8a3b1523fd7a8316251da2a70aa2644cc743fa84ca24a913fd7ab973b6416ae74897654493c745a8b53b921509438eb9c49d3ec908ead5222ee86d716a47e86bd24b0796b2c57a460fe20c82a7e5b25589450b596c154e2da29ab793c944f9332662e69a9f8e8a6a7c49b6468abdd3457f883c9d9709)
(b 170
(k 0x10524a14392ae447572835b9931737b24b0553c246895911ebd09158891186832ee86e75c85cc947f8a1ae47fa0e4b0575b645d8bb2db25649412c664e9f53276a78bd2ad0c51a9453e13337391f66857a3c41cbc5e91d5caedd6e1)
(k 0x28666c4475ac452852af5aee71629f142d917235ceb5d8b70756cae5ce286e72f4cd1558e8a7d3686d765a3c828bd20b27133a69af433ae122c4e76c8d71763fdd26068246cc0abc5d8a592b0f12bd16a92c9cd89778da3e5adfe5aca798192d545ec25af432822e4bce049f30341979272ff37554acb0d4192bae224bc2a576d1222b111325f1b3aaf41b51a1528d223432372f759a15e9430da38a66652d6446829991fa99d5ce2ed4ab914a47d7a295a22f5fecd709050b552af4445ae53596334a9c463f2722241c88d151323f335cd0cac8b96790982bae5a46c2c5ced91765f475d36625045d93b73c6e7ae11c239c58e5ee18da6721122235022d5922157a2f5962edfe214a0941a6b245e8a59d955226bfd06c6e72aaa29762ff45a0bfd7216a771ce2f6862f63f1b53ca18aca3e3f416b88375c46a2a7))))))),
(b 172
(b 116
(k 0x60b24649c46889996d93830974c85cb9c65b251ab31564c8839d4a3c7dbe4cc8fa972106d4c94db3b2c1291f6f94b6dd1dcea111f7f921648df172e7266c93a88951d21282ff558c9172689925b5069e22cc31720eb7d2b34d64b748f94528f4bd2d052395b840d75621e96296b72a42eae5be16285132cb1554c974a694bb5a345deaa5768f1f5a923237a910aff1794cd1ccb739071335b1666145fba4aed3dfe53eab4b1563a4aed3dfe5768ee768d0ca196b11ac9162c1c691f16adf11222562d1a38c1282d59f42350e31f4f68d2c51f1f1f7f8b5ae4cb9b652cc695c2149a48cfabf58ad4a78c9d3cea15d62c90a9a785f9f562d195c9c264fa23446b7d5223453cac1867153a65a212e9915edd05b57a24bb648c91922469f21296106bb3e8bb46d1ca0857dafaa09a9128e7d5fcad62eb)
(b 104
(b 103
(k 0x14322225d871f10e1a31d09b43418791c2919397243459a57692be51e3a3468723059a3cae68d14fe1071d49bfc1cd1e524f6474a1ae426428d9e3a12dc2957f91d5a6422e44bc9c57d142d64f2395893a4433a5566b12461ed0e12723578a1d15862945abfcaf8ffa1c8e82a722238c8eda686cb)
(k 0x1ff451a23468a48dc2346be2c5d747044b468e266bf330b15a94f0b5a3ac5a3270b1838a56f8575631d2d3436890716299883a3b4453d4ae1089a3d7c2bb4758bacb58d158c9cfb5b1b6135be51ca0b847f9473ec9c368b3bfd0da22c47f974659457f84d36d0d6a57442c84a39b5d74b0af4c860bfd4a1c6a56f8a1a941768eb175cec5891d7084d939450fa5660f1d0ffa78ffa3c9d4a6043eeac1cc1c6d865934919f563275a87f14ab903e9cd2212348a14bab175cac49d6241dbe2e72b07d95ac499899ac68f1d1474cd0d6b1f))
(b 122
(k 0x1726d2b6566564ac57b8cbb10a2355eb9758af2e64ce3b5515e0e2afb982ce367ac1145acc845897d36824b0cafac88f13f8d24e49ed33d51cad9247438c8547051ac59215e895ccadcee12d22cd4259c9f5794715da3c7c528b558cce3a294a5ad454b9e8636b690b5c5cf64ecb)
(k 0xd917b2b17aa52565057aff14a366be93a8648495a95c2b90d114abd70b8ca595b4acea52c71d1c67caefe24488c554758947b5a86eb1d6162eb3f9550e28fa68b9578c117b479e8acd365639c5ebfc49d437f95966a3ca192e95a9db32328a3ad5e2c497304516beff6c8e317a22ac9132bd5cd7c5e9075cc9d970d17a8e8c329f1d17b5923b4d08f8ed54a391dacd045ae9ea698714e83ac91f0cee7aad0c468df5387d588c38f97d2bf4111aaf12f1d7f8af14343475ce56425c33ca563872b224eaa24d8624d5fa1286e95ed14b8927be8bd618bb57c35b21697f92957d7d96b3))))
(b 160
(b 158
(k 0x2f469c9c69cc451e7617acd98bfc69a6ee7)
(b 110
(k 0x2f469ad437d7b4326244cbdb7c89af67634e56ff28250c29d6a5556edf0b7b5d04a194d9894728f4d95a6ed3a89211c2535a73129b41aeb9c988bd93c54cc8ee538e74f8a8d54a8cdc89cc5be197512a3270ff132e7a8cec65845c1cc4988dcde6a32b698a6cec95a9ca6b4c8a89153e049893153d744994d9bda6831f)
(k 0x4544ad7aff2aa2d6831f2aa39f5e554a9c4c9ddece21ceaf6c91f0e957b9cff958a38b5e95ce77dff2ba0ae4258e95785ec7e82e326eeb26e4ee3e9594f256e928ebb46d5e39c5ec7c8d8a51dc55862ff2b2d6e72be4adc228f2ba8c7e83451fe4566e575515d450aeacb45458c5aba438b2dcf43988a0d3432dcf43948e91322e5be64d44a899341951ae85b53cdc428c92d45adbc2fc1cc42d686a28e1b48ff0e953cdea3418f9451ce536264c63ee11922b2a3de43885798d4f4d1722e458a9d4253445a9d5f6b7396b2ff590b9acb9c53ad63e60447d6aa70ea5155eb97fd465632cb5a9a7d12e65b2465832cba36ea6b5c1c7c5a94d2e65ced75129ac98fcae4e325d6d317a257457f9278a943162a2c9cc0d047fa546db7c4994574a5613337a0af63ebf)))
(b 168
(b 167
(k 0x2f45fde4545222aac76c8bd5f9c35d14e4a58e54461947aa937b4b1d6e1bab3262c7658c7186bd5f891cc5c2df18e15fbdae44c8e158b1dce5445ddc359648b12aac75456b330e7c7895b9c95ad4bc8879894795a16a22d46e96cbccac215ce46acd5e5445756ac3115bd937d0894e86a3551ce30d665d443d76c24ed4791aa379196545ce64973257515acc58e32491aac73992870b907ab173cadc2d3)
(b 147
(k 0x2a32b61c5c94b9b8bf2cec79db7cba8b31c2bfb48c718ee1a897b126375c34ba2d3c439b339c48af66e10ec79dd745450e31e9e29e8d2bae79b94b2fa53d0b51384a8b1e5631e76d3)
(b 162
(k 0x19710e31d4265dd6a39475bdd4ccade5457652e8e244918bfa2a1e9f3d1be48dba52c53b62df53e8b371a21a6d10eb58a269656c9be9c708e169ebe892c592262c732caf8135d53163b4c6995163b85cf33)
(k 0x34c69dd498d74638b55396169d44a585c992e1ac8b137e8e234aaa24a58a5abe56b15a975096a70b54bafc759476f94b18f2b5aadc5a8b5508a92c5d6d3b0b74708e1919455997b1c22cd6f690cb5ad446591d70d758e554caadce16e8acb8470c8caecc4958dbb9b2251ef3516993114f231064edbe15ed999976b323a65b742d422e53475b95565aba4ec2456f4b16b476f91da7b1c988acea4ef96795d454229c4ae462656755256afcc55e48ca8d55051b62d6e62d596546573163b4eea126cb16e83142dd17a4c56a14229e47556c8c311ca70a76fdd56ec71720e32b183ba96795a86a216ea108ab92c4439334df6e28696b563b4ec2e7))))
(b 116
(k 0xe70c9a7c545ce2a37443c56fa9f1ce48ed648e3e305ff5d1ce375d695abcbf1a229dba0cf5512b898b9aaa9dce3046398272ccc6088d7fc9ca7897c2aab238a8608c93a957150e22bd5613eb92fea92a6b195b9e634d)
(b 124
(k 0xb911f15127b8905a08a0b9e6249ca3ccd518ab1c5754141afc4cd924ce82634a8cac7fc9e3add17a37cb5b263e32458a44958ab389412576ba9ae5ce14f47d0c63e14a1d562a2c45db9c38b24a56ec8c1b34320d761fcd92bdce4c45ec7c98b0e4c4becace2e72fa1728713f41a6c554e17623eff8ac757e2e48aa9c95d2c5d93b29b2b5c91564bac5d8a76487129b2b5cb9c5488d60bfdbb450eb4691b26745266c71be282a75e96364c8e2a4ac1b6f6506a65fe57232465bc99e66aa0a15ed552e5de5689b1dce187272a2a77f92b0a395ac4a194383a9499875282c111227d1a28d632bb5b244f8978d858b241b6d6b995b9c95bfdbb3d)
(k 0x51c638bd6fb2c5c85dae4ee8692707d5cc8d4e434a18df68c8d7eff06b1767711aa791853af432e86b914e29cdab163b9c608bb17e2fd6253af63e3a474afc5e8af5d9bea0c8c5ee7b0d0bb5c8d1176b15f8d1282910d6e9172df2ed671d7f82bdfe53c8c50894a16a24a55e53c368b948ca6862ab2910ac35e8d119e951762dd22b98eacdcf45))))))⟩⟩⟩,
⟨⟨(b 110
(b 160
(k 0x58c5385f51885c4c4b906504c6912262465618e16366914c846c64c4277792da8c83a6865a8c1bf1a970ea911968d0cb458a3c689786a666eb50ea2448f4c8468c55e2567551ae43898630a450a3a6cecea29a8195898a2c39a5d32ad25e4dc51cbc36b2656b1)
(k 0x1231795186359a474d11f5a97228d627f21e2656691869a0abc1d57228d628f0ca35d3226446a44af5c93f22a91e2d6acb1621032d0a9a355a4cd6251a791f14614e6d2e7a15a93b56c4ca9b5c47c92ccd6a28d5a973a955091578915ab5c5ac4c5696a9725a5d46e2bebeb34c97522a1f8d73792e5356b2d16a4495f6b85accd670110329abd562cc6ba648491f18f9be2c9a2971fba838a2c89a2489a0459a4666b516a23439a45562cd5e2da3345ae597311122d4244a35c8c95a916aa5d448ad4b6a6448896d3c66b9a1943286b92aa9192d86ad4429e4aa95596cce622b5862bc83cb4579e4a6864c3e5b7515e1932d48ccc448c99188551a3d632b142285924cca6cec4946fdb49296796ced6b79348c90b34c9532c895899a5ecc9d9a5ae5b65237838c4c55ace02b52da117298094d37ab6622d5870b))
(b 152
(k 0x52c54a88a4ad56719099ad63e4a455c554a48e8e1470f22a54c4cd2e3eb56b9332ee452673b146df3349989153932c91562649a0ab9d9c54a2ef7f102ab99ad62648c4cc7d130e244d3e17d46714fe3316a2eab58f8db91a0c44d6aa783fc7db72923e16b1f4cbec4691f428a55c84310a5d522675aaad67311135c9155a8991328316b31119459375aba54e276630b6e95794911314f375a9552aa4ecb7af5cd445aa0d471114a295661c4a3937a8cec9d89936f4d2c75398c7c4f855e77139893315a29ea73759ca49d93b88cb458e6e54e63235a9930b)
(b 159
(k 0x2644fa14cb15f12f2d3f95e29ecd0c33fe0459ae54a1075f1766189f5ca945284fc1c3fa16beb3b187f2bc24566c914a36e5ac305b5188715e9959ae6aa30ca7b345791e5349f38ae5fe2c4328993489958ae5ae2a44b69236e87070694cb5c9bc646b943287234cae5972514a122d75d88510a992aaa56689f548b36489914aa32522cf229f5c96d4b4c90a551ae5626c43fdb45c9522e54b2d61cac59996152915d915649ae515870b17220e8a44f02a894540c28d737d5798112b4fae4d7b68af15e244df7d0df5917703a683aaa426566d71161d522b9658c90df812fa1bf028336e0ff3a4acdeaaa9c8a95551ae420d76a1b5e5b310cb146cda89624b44ae0751123310d7a8a8d7629c4baa4b1a848598153a9496c65860cb4793b95d4495cc5151fe1635195a8d7311)
(b 96
(b 187
(k 0x9114a770a352b6ca91221233bac4f6195322048185548b6c5984169e55488a581a655abb099328310625b1fd1a1552254ae42272b599052972b44c95c940f70559c644a29f2b425130c71116719a690325653142a306a811492ca14165ae0b2d708a66c64c44cd8ca4cec8cc0e6e2537549437cc4aac1646b5)
(b 194
(k 0x18529755246b12269f048c64ae74cdc27e5659e325755591c145e46bd14d30b27628f06b19755a94d998b529b29858aa9d49b834d2daeaaad63e116d725f5591853a963609a29d9b1f42cc4b192d14f37a9953146a52ee53ad6764ec4293b2776332e8c2e6b2216c69116a2c7a33a94aa79593b146a79989bcadff11)
(k 0x1232cf292473723e1674f9495591c142b6662ce520d67520a858f90591cc484a162c6858fa0658c829fc66a8c66d650383c94668851468197eba0c6cd539333fc3a96d731128a46e5a27e12296325564610b19233233a66e4a43dc8e164ac95c643dca4aea8aaac8e0a53451d046068295a336312f4ae835925b03888b52ba58c81d74a7b1085299ac5c9456b953b7a979928255e268de0446e8a96acc5555d82c8e637b0f64b569398a926e47e1227e1635e22b51299293b88ae5d2574ea84f9ac6b9eed241f032509f35b03452d21aeb3192261ced329828730e78110a47c5ad14a5e060a6b0e63b9885b0913d86b16acb4cb5c3b9d2b92565664b071598297995c65676d)))
(b 89
(b 187
(k 0x1331478cad454b2c4b94b65a4652c65d762a176db13baeb2c659bc65cfcaeba6273125a425075289fad45d89f5aa945b53eb3b19a341eaa2d48cab68e4646f94b5ad9c5c45ad8e2b3f1530765c94ae851ad5965b498b2c762445cb7cae93f6587f4cad6c623c5ad7483b2d525745ab2e47050a53d8a512e1ec9f106a752ad5d244cd19775dd8db6574bb869489313dad44791945ae59711)
(b 194
(k 0x47c5a8b565c64aaa4658c94d345566f3b19733898b5172cb16b558fcc49dace167294f9333a4aeca6630b2325563e47e6232e470513f8c95514b2d31b379d8988a79bad4aaae63e4a45cba45195dc088b5cb2e6711)
(k 0x111c695daacdc4fe634b0b93893f13fcbced4a47d0b63226496224a696396998fb7c858ae95d65cc646554a5885aecc63e4c47dd050388d4cc2a9e2955674889915bf9c5961d438b2ce99b856cdc599478ad9e4a0a9619d62333115979479489f2c6b30a32aa7f59a064fec65569ecb929292fa4febb2528f2382c1c26841e4e52047812ea51e5a83888b50b1c2f032915dc198fb1cc62644cb1cde322d43f8972c67f1326f5acc4317839bc643fac651dbe19719163b3c2d6b25a59314b49b9810a538d76166061b290379494fad5119bc66a6217532a621461e6482da6ba4d1698283b59c6430d0a1371f9ec85d2d6a8311e37c59ad532b98f8a9059dad3e3f8a965c960f6d)))
(k 0x47d052633712d98cac9590555827efb2b59b245563e8291f9b85f146fb23e9f9589bc7ca6cae22b51065996236d5a2224d529370db2f934488db9188197e23750b395a3e88d244094d13311122a72692f222fb40ce2a55a8c0c452930b4513e4c68a2ee5a2bb3116b2d8f8ab8a92d32c5c65a455962592de4619092bb13213252d3115a9312bb132bb1511e454e209533251224ee57115cd8c968b314b5ac7e626064a60431d46234d10a49465c44e21353207188ad54a22b035885dcc55a27713455115ccdc2e51e20f2b968b32d6b565c8cef43)))))),
⟨(b 116
(b 147
(k 0x52d2c3ec94a3854d3b1d9a947938b524b4516632d8735a594b95afca897607fc6c7427476cb59ca45a8d628465cd45064b278f90f575461973514a1dca110b3513b0fa58850fea1afc957eef)
(b 140
(k 0x28416e9a12545aac9b7f07d509374687d4cdac4cc042970f07f5f86b1cdad324dd1abb13e1fd4a475322ec8ac3d521fc4dd967d5f846b2c5dd2dc70b26223ab316731858ab8a8430b5c756613eb335c96524c455c5495961afc942f8413895f83b2e062ec988a696d96b322a16e9622b5d0b64de2b4b3e88ac2d06ab26a49c51ebb1d11d1f93565d2e2a2164ac35fa749b9152630312920b375593761936ba57e0ec5)
(b 144
(k 0x11d07d9aaac275662cc4ecc459d2e3a28c4666e9d0fa1f5474b509c2cb131af94b1964cd47618e85a63b4b9bc5457d1a23556a7a82576621f66632c5990311aa3658b5d75569d9bc044a59632e6e30c3ea8c44d425ae3b292a731113bdcccb198fbd94e58ccd94d2fdeedf374e913113bdca4176bb37468bb3869d2a22835398838703539aa8c6589ab2cfa474988779ab2d3abfa5c2c11d41d1eba53c94d1d1923b6f2824766651d4e69cd9310abb0b14b09613eaec2e8a340931177352a96d464facb099348991e95946a9ebe5045871e0d6585078f9ad74546c2a789951132cb2a29d1655198f618cb2ac3f9352b31d65b0c51e3abb26d749a95d29a7b157614e8af5da0c618fe47576544a8acd971916632cae2ac40b2d16a79b91516bb28acd771f1d1865b63a5b4c7c7597350cbc7ca454dde2ff5dc798fafcc6971f)
(k 0x65afc6295d4ec4495935aa95b1436b2ab0faf895afcbb17d8790f94b2e97250a12970f92c2c9a885b78cb57d512421dd9735a59411975f28ad92564dd97354464f1f))))
(b 126
(b 144
(k 0x3844eb1c708f55595f53b14578af3b9664d49ad4442d154e2bc2554f358cbe440e825ac5ee269d2d74f9a90318a7d9988cd8d7b32654d2a5bc46b1ef62552314e2cd8f3d436d69d9bc045594ba9886d4c5bd8f4b2a33114f335195118fb7a74b2d2e6f0b23a56c65b1e54e8f1323a44d4e555974b156302e95388d2543eb663d12b5365d7e6a5fcc0d3c4a9f4bfc4c638cb4a88553d7e665fc5994553d7e6248ca8897388c14ac045853ac720319242559236593574a9e6f1f)
(k 0x2229b156599855791f5ac042a566123a0abdc229c5ad15b283135af9459b8a713622cef19658a70a0c7e02c1708b51c250602a76cba43858b1b2222ce9eff2222aab34f880ad49eacdb227c5a8ef5527213f3988a5c4acd596ef1262d5f2236167f921166f942c578b0c0e424d6024067a679991d0e4a290323b3799a749b93726f334ec04998b39e8af4a96b71c2c71bfd3ef5))
(b 106
(b 140
(k 0x3147c9154ed2c999357c89f09d4fb2e2a32df7372d62762a51c5753b1522af953d06274a5c74ac94b8ec564a1f4aec748ea2c5e8a3d743e9472cd2d3a03126315165acaed2c32ed7370e7134e96d3e5f42763b3713a1971d9b91d98832cfa9d9ac2c4e84768e9da5c95f6bf1262f6662a5591531d9285ed2c57a727f96d3e28e9943c249f576e318e7c8bb197339ca2703)
(k 0x11124ab72422969d92afc14e6799a229a89b8cb2c5666e50452c948e9458896f8ca757e28c879298e9fc8cc4459cd596e916612e24ab35e9258e8571133fc7d259aa757e28c137acc7e8abd089a0e8b3553852e522be6b1923a5f26a4d6321171913a972683ca8c8c94b38a757a22c3c8fa9750afc5f8af11fa5af5022f51aa7658a30a927c2c5190b0ab1f4c89723e174de8b2964de3e795085d54851d2c1c63f3746b2c5e82ac7d025850a46a9c929250cb92a85330ba0bb358face96464a7233211198facc4663e979b8a30ce556671f89a758efb29612eb30c718e594e9fd419296e25c9ac4c27d7a25d8e31e832524b0b17abb2bac57d89b8a13b8fbaac84639479c8e91765b5f71fa58fb9bcd450976095522847d98150c7c31cfebf4ec9596ef))
(b 96
(k 0x44470865c04605565c57b2133ccc8caec8c8bf167196392511b51afdc26cc7432e022ce4217f330f6d94194716663d8f355dcdc989295d92118b4d18f012630b99846596b324a3e5c283093948b3858cb92a7cb585fb668e2ce6abb8e8c724242e62544a3c2d07331564c46396b4996e1632e029f13a415b25341bd1c85cd45ec0c81a7596bb9bbd43e6262969d4cd0b27b012671f11f919464949a935c0c65671d15dc78b316629d469d8098f31ea3858b38fcdd965ac59894c2e2621a79196506038f9ba7451e6a1565763b35898cb26b9d9bc7d8efb)
(k 0x5346bd14c726a2cc239350f737b7ba632cb2a252ceed92424c596e1119658e141bfca285eb845b8bd7099e6646453a32c7202d95d8d928a5054f0114f1125719748d97f91123f3523f0177c4c7c8fb628f57f90113a13b35252b549bd44589f13ebf519190434b59bed96142b324a85afc27465a7d6635c85892cced34b297195fbedd24044e9333bd3e4d61a28cb30ef352846b8b39bc05f6cb14e52c6bc04ef13af95f88ebec7cc645f9df3565ba456d8a7fb8626a5))))),
(b 167
(b 127
(k 0x2f4a18bda8a9c8da4b01286564cb953b9a87450cbd0ccbb7e7751538a99476fcec98c9602b91424ecba286b58d8b91425055275196df0bb98ad6a635c6bdb4c68975394770d053235c649d45aa64b1ba50ad314e4245aa5d225652d12f374c5be3433b1c3318d92d147196a39dd4425f0a55d97316999d0a769934d0a3c89d7ca3b8682c7)
(k 0x404a9b24d78d714f21283634292d0a193afc5b94ed716398b1dbe1415fc94c77faf4928e3989531cb1b938c70f6b914e115a629e4a29e8234cacc94cbcee36d717e51d224c5c6b54c96d106e3132b91af2d28a44d721af4571a9c658df4895d8d8a7a0b1c46dae1737b24ae3a391b89afd7b4316232c34d82e3469431fe634b21352262dc6505a61358e992021dc8329d2769a356a2c6d3648a71a6e3142c76f880b0437d5950ca1cb4a0ad54ee312629e8e24e4260d9620ca0d74d1a15febf12e2bacb6fb1d7b3716e50e4a968950459ba866345da464eb513249d6ad7162bd5f94314226d748303ee0ca6a84f727202ff093a856adf143123275ab5da635c5bb7cff2f58edb))
(b 147
(b 181
(k 0x8682be7f4553af42355e2ec5164b3b808cf16b455454ee316fa28a7b464a326a50dba65a21bea7529f6b630470aae5068aa59d8486d33f3022643ba4d2a1074153d14a08619fed21ad41a2d757abf1a215f452db5d468d10a946ac6b63aca915ec19d8712145bb4415f29b1ad4b173b4c54a7634440490b4ec6b5738618e139d74242e1aeda448c057ac7)
(k 0x16316d6baa6d11a631e8ee718e56dce21abd58c435af5ba38b91ce345aea705eb86bac7a1cc4b9869d45cf2114e5058e132d7738a7a18af162d3057af54e2bda615ea71d650c6ed348e8455d4e69d1e522f4758af1d6c35f8b8d56021d6b169d74698cf80cfc739670b8d9f0eaf2cf552b3415e8d5d9d6fa18a1afdb745928aab1c53d44aad1473b4e433b20217ea5a1943468bf2bacd0fa75875d761ab1ad89fc95ae53c9916246e4c6697e7d16229cfb7b17b1b69e514c5c050224d9a176b70bea70a3a7b4d5216abf21aaf4cb5da21af4f2d22d34f28345418b52874574afcaea9e29d770115e3446bd146b9414b94153dee9e5f4a0a9eb70d2025768286b1d7a50c54f0eb9434b18b55787570b4c1c35da087569b1dcf2f))
(b 127
(k 0x434165af2d1a635eaf3114e2d4d1abcb1b85a64c46bc358f2f071658cbb196363cdc8d925a2a5a4960214b2f5452d4057214eb516a6d1a28109aa90b98db7c94ddc5a8429c65f63698930d189cc44bcdc386ba9b8bd97d8d8f4305da9d7a2655e2f496ade0250c9094328725a294396a9c28ea30d146928e128f2598c05721c5670919492d72d4ca38a6ae4cb4312251d76548b7649972c6995cb7da65644854259d725e92932d8c94d0c4f92d8da1a56682952ea25c4cae68eac937b5b7d8f3b)
(b 183
(k 0x15125eabc04b394f97af4db14a1594cd164a28a93c6c2e2671d55f250e2d38087525a92a44d0c6c32b4d964045192da3a9577432d635c5ed1cd28d79689969b2e862846d8cb282a75edac6b8d7a2d0e4a0cf5bb5c25ad7a3a9ea50b9a3aaa0a36bdae5abd80b7c8d8cf529592d62ced7a1a64a28d7416d6bd92846d72d74dca794f5ca945664a5665e4945fcb513b5af602684b8a952125b0517280b9562eb)
(k 0x324a7a346ba94468e5bd88964ac4678d768a6f0117a4845edad4e2f4b5b4468ac64e2fc6faf45eb1c17b2d538b169c9e2a80846aa468cdca7a94a7a4eb1125538a786af65f5b23626f7b38d1a29c5392765afc204366f6690b750a4596c70a593ae57a344adb0cb51cab12e45c9b44548ad8c96925a2a94b5a2b052371353897c6c606371380af5d64b463adc5a9b94cb4c4b4b4a4e8a2f45f92767c955e53cb18a393c6c8dc956e264525a28969c0434d6a44d325e868c9c93c54968cbd16372f2ba30dc646d55a2c9444b4cb624a4a6031b29e53d4b2f75869d7682aba9c938a544dbe2d2bd2c62de4f018d92d928b19c493b6da6abb2c688af2ee25441a959e1157ab7808951153892da0a957e53ca8d054e2d42ac3ba5d6ad169aedaf43)))))⟩⟩,
⟨(b 111
(k 0x1152464f453e467599cc44387347c949da67112324bca0c7c8acce221cc9eb0caec564a494aec56622bca0dac4b56e9113388ad515aaa5c536aa4b66e4cd1b9e96704bdc69a5f0d217a69aa8ab469628f11aaf9295517fbecb486c04af988890856a8835a90148dc616b3222246c62770b5a96715dbf9d437d845acdc579375ac444deb22d496d9e633d1672ec2e661673d0deab4441225d99c2dbf1326625cea114589942f6c67520eb1a16d62d69921a11ebdb1a1458c1c538a74489358cccda14e896a8bd2224451e5a4eb63099668eb5319a53ca79637732ccd2243447e83750b30b131388714494f48ccd6b2b)
(b 106
(k 0xa3296b5266b916a54c95d2eae4ac5c911af8df48ab48896395ad66651c5acac69256b920f5f918872962d5234750a24998795e84d21626f11b49644b63e4de23335a937099ad66e7526e832c658c859bd6a9150a5c87899d062241c9b856c26bb33929418c895c249bd749dabe46ff1b225c7f07f9babd239290b14b8593387da4a9887a0c8e7a2b4d98c93310a8337c5aab48a881c8e8e2bca7cce4a206622dc87cce5627b7185a465ab315d5c91a175be117590812bb0b9d9d498bfc989591173b85b7d5a4f52b18c1d6ba4b67b332d22465a58e7a32eadaec2d6b13)
(b 101
(b 175
(k 0x22d226d0ab368479b45197c36adcb1a2c8b330b74890d21b333690956bfc2cc99dc4a7add224b5464dd1665132147093684556c1c999319191115122ccd23a0933222452c6f99b88f26333968cd2aa5c6825561b63899d4368c62ccaac8eea4b43a923630c4559b666b5)
(k 0x1332373125a4ce831120e25b3153e668092324b4147d54287639197b9890712f47c46824a4b4c9484c8e6eff22a2672d1439bc8e4a2848489196ccd2398b2c6c858c8d1e9891b246832ce37d071175231b0d2fa832521e5a93f65cc65a11a7f19c7f9433296a911f22d532df9bacc1d67ab194d12791093949558f894d8e675127650c48d8d324ee7b41888b7142385461bd5e24caaa8c4aabee62662ac06c27527613ca5f7cd212733bfacf3d27a2beba4ce5a4344a86f36cce02ab13b1226d7f8af4a9635aa6422c8a33933488918d89186b2e6313))
(b 96
(k 0x12320e4c6972d19b5acdc44e620d781a3c4cb350914f1325c6c348730a30904b134dd9a255aa1433348c50cdd6a7525632ca7cae5a3fe6e89888ccc958cb9ba27230b1959136bd04c644435e5a16a5989cc4a61feb110acd2554608566cb4439033483340ad48d59a44518959cc4386b4c91ab32622561ad673148c8e5a4f451c4499cad0b21616ab34c8a3146253acc450e63238993b276ff1fe9706535ace6ead)
(k 0x95988ff59b34558b338a22df26e167161566642d2a4dc378bdcc6670b6f90b13257617317fab44fca0d0e62506560bf41318aacc45ceee6912a811bf379991f2562de831105b2f93396cc616b51322778f59d6a4f55a1339eab44f666b57c8992164b666b595a1c96923708b5302a31072392896d9ca5914e19592d2d2286ba96c9494a4c88b22a3089b865616a972c6b788d0420dfe85870b6496ac657232ae4cc8694d99caeea32c58cac6bc4e5a1072d918ff16a2dd5b1380cc52309))))),
⟨(b 142
(k 0xbf74c6481b645fb846598f6386065ea37091f386062b49e97322b9b9bb668b13106385d246d9629c29cbf98b844c5c2cb89a946591917ef532e9e98a064642ece441bd4d91662cd76cb10640cc665885232810aa9959b1e6e1fc98c0c9bd6626af232538598bfacc658e4d42393559a4e3a49626d7719658acabc4955f0315d4e88b33afdeac311f49cc5236b37495a29dea29c28e02c17085d222404a7c64c63d49bc663a56532ad08ecddea48c9ba848eab6328327a4be331b57945111a7abdb24644c66aa71d333119b9c6d96e5)
(b 140
(k 0x1451a73714916b72cde5a26f2d9992d26ec39287093722b4b92b4c4de2a495c6c33f68a2965788561c945dbf69e1667f294274e254b4ce51c214ec172a541c58626e9d69afc7089a9bd412e63066f6b4f8c713ac35694969976fd93c2c9292526aff44eb626b494ce165f4be8e19a8d90fed330ed70b29652f6b159b8e536a30eb62bcc32975b928550c34fcdca585a743f8a55fbfc3947eb4e6ec5137618ab17eb369b2eb217ec31357e842ad737294ff0b24a2957e2bdfa29652ff0d9599372c8bf13f2969b2c7e8cb3f859b2e6a8aaee9f1d)
(b 134
(k 0x27501196296cb9ab4c8085f2aec34066a49c3f8a19ab2da61b2c584cdc5f57e274ac8773fb2d8629451aaa9d11f4589d5fb2da7251d249e024a4accdd965644e9fc5fb2d86305ca4b5fa0fe29546c3292e514680a5c3a566d904eb0d3ebf26e53d4ab7848ff24b091719ba125ae4b270fe29b3796cc407f4fe358214b5fc95ff4569c2c6985653f091a67226abb16ec32e6d360935155accdc4588bae93793b4d9628c4fb0c8592d3fadc32b4c9b84596b2d4a09361a7c62b4c558d36089f61b2dcb11)
(k 0x11f14a1470d4f8d996ab29c8d329a5569f191b32d069ecf1a5fd6629dca56627358fcdc939371d2bb9c8d38a84115974cdc5793a2ad8ae535e3f111c360913ad913089cd5a644e633753e3e38427d825566ad38ac74a79492b33753472a7c538a55fc45d25ace507f599cb4f2e64b69649e6f456c94f106e524e24f6b20ce99bb05c22dab326f4529e47e6ea5cc4b596bb8888a75cb2769c2c5ba7a56e626c94d1777316e27cb29fd4a3b34fadcd5a653c9ec9c6cb942b64ee114a276525b6965264ed38595923a5a63e98d3e22ff)))),
(b 157
(k 0xd25ed4afb1fa3f4aa1fa4741492d30f0d3a27736d352d1c3488db994b272da25496ecd27b9c7c25b1d798af0ded313ab51a6474da991458ea94a15f92a15e295a7217189296d9ab4c5b5a64d5cafb8f8c71b253cb6b4e6a28ef598c74386b29ac7ca69553174f4347ab0e6a3d58e29f3570c95fb4b)
(b 166
(k 0x32c8198a8a98709d5fbde4a40c69cc54579d6c8a8f527acbb59150cbd3bdc8adeca78cb7bdad3a22ab5d6d8a20428d674f2be51470bde9f7b1cad7146516e62b5af6b7fc9cd18d77f9032527ba75e63c43ce5b45b58f713b152be4b5ee6bbfc4ebcc4a8a33f4957bdae9e3cc265aeffb99670d2f132c555a634dea51405f0def151455fa06f326214b9fa2855d39c6ffadd1c7e99717f4579945131b9bfc294698f1a2a757e4a502f3a3d2c516ee26b251fa28a5178a74a289934dac50bfebe1ffaf56ca08ffa2d7c3c76727b98555ac848ffa2927a09459287fbcc7287ba3bc65b5f0e51e2ff96d2e9f1f)
(k 0x3f48fb847bc9c7ea4638e5e12a2fedacb4be36584c518a2eed73928b2f15aff9394f123ad923bdae7471af2f2ce31672979ff2752c35a4234e6a3feb631c90d469e514509a7364bd9bb9c7e62f117e57cb6bf5422fc1deb6f79391f26247d674b29e1b57fa58d7c59b14b459d142869efb2e631eff038fd7cc793916703af94b97cd4a28d7c586ba76b62355b12a2b436a76bf4f1fa1b68b73b598b09d9edae065acb98b30829da7d7e3f277898b0aaa76635b2be1029dad9671a43fe9ef7b5c9c7b865bded72f2d6264a29c77f0bf7bd3e5f4b15f7f8c778c7dc3251e251696384951e2e324329a3921146af12ae131c708d371a521c3457f9ea78dfe5e2cf5f1ee9524aa34a64e274e928e4c6964e6be1cb4552eb615aff28b6bb9bc63f05)))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : (((ClosedState 279 (0x8000600002000a0000000000000000000000000000, 0x400000000000000000000000288008a8028ca188400000000000000000000000000000) ∧
(ClosedState 279 (0x2060000208000400000000000000000000000000, 0x4000000000000000000000000000000003cca592490000000000000000000000000000) ∧
ClosedState 279 (0x260010200080004000000000000000000000000, 0x4000000000000000000000000000000002cca188420000000000000000000000000000))) ∧
(ClosedState 279 (0x60000a00400000000000000000000000000000, 0x4000000000000000000000000000002007efb100000000000000000000000000000000) ∧
(ClosedState 279 (0x800600102000a0000000000000000000000000000, 0x4000000000000000000000000000000002aca188400000000000000000000000000000) ∧
ClosedState 279 (0x80000060001a00400000000000000000000000000000, 0x40000000000000000000000000000800028ca180000000000000000000000000000000)))) ∧
((ClosedState 279 (0x2000000060001200400000000000000000000000000000, 0x40000000000000000000000000800820028ca182000000000000000000000000000000) ∧
(ClosedState 279 (0x2060000608000000000000000000000000000000, 0x40000000000000000000000000000000028ca192480000000000000000000000000000) ∧
ClosedState 279 (0x600002000a0000000000000000000000000000, 0x40000000000000000000000008808888028ca188400000000000000000000000000000))) ∧
(ClosedState 279 (0x2060000a00400000000000000000000000000000, 0x4000000000000000000000000000000007efb100000000000000000000000000000000) ∧
(ClosedState 279 (0x8020600002000a0000000000000000000000000000, 0x40000000000000000000000028800888028ca188400000000000000000000000000000) ∧
ClosedState 279 (0x2060000208000000000000000000000000000000, 0x4000000000000000000000000000000002cca592490400000000000000000000000000))))) :=
⟨⟨⟨(b 193
(b 191
(k 0x145186fb2aa709451c321c498f4bc69ca6a23964e2b469a5aa29fca2beebef118630eda1fabd31efbaf8b59387f1ae2d566bd1522170a63cd90ad0b29dc7accff5f1fe3ff1eb5c9de23f454bfdc32519632f7e5b6ae24b392af2d1774528a5b17e2ed4e638a727566fb16dc08e3a8ad5e2166af2722168a484b6f11ae27566fb1424b702cb61857a9c65c6429df632e335128b27232e172be4848fb8c83ee5fa325eaa3c4b8dac7885abc437b71f625af3b59442bb577da622caf1948f196e6d9656c22d66f1728b71f32d16d7dc6461c94ab92f59bc4798e578d15ae3944f92579b4c24ab379b64cb3844e8c7516522b6d663c5f92f599a65d5a92d72bc5ff1d)
(b 201
(b 136
(b 126
(k 0x7714e14ef950b0c175064053eaf15220d3ab30b23a875139d9a74f2ad)
(k 0x145175a0a8b1d28a32ca2b0cbbacc4866247332978d7a29259c9cf622cc3d91d599553e404aa953bbacd2f0ef396385d059598e12732557a742e8595e8470eaaf0ba514e8bf9e5422b4a2af494b1c7eabd32550bd7f82bd3255e59a71e2bc94af45ea8408357c953a41b59fc1255a1dc928bf3989f458599ccee374e8932e89f1fe591fe493a92d17e66d5e3cd66494284fc7427e3abf1422a50a3e53a4b5027725afd0d3c98af409425d13a62d6662c2bd676306f93c29231deb363a5b252a8a715e1d5762edfa2ec96acc9e4b57e9918e1d55e66d2ea107f2690a2eaa4d347035d7ea74283d14e8503ab1f8654f362bd0a6908ea0d764854e0d72515ea759955322cc4b966a718ecb508cb132a713ebb0bb16853acc7bb305d3485d1ee6c618b353a155231c92aed2afb))
(k 0x1011cafb13e62dfe7d92d4244b566fd166d374c945dd863bc57b4de67d82fd1dfa11cd33cdfe30caf13a7fd6d4972c4432cba31b191670928eaf6c8a32eeb326459a75a60bacb0b325f1965abc19791cdb4df617719494494495a67ba3acc4b5b2d77e9ca1ec8a9254c89b56b643868e4665afd7fc748c9c232ca2b656e5551918f2528e132b3639972d57828d422cdf6c71f614ee91474996b2d8646457a046186f13a835795b7f1c23ed4f5b0af8c92d53d25caf9))
(b 211
(k 0x1f6fd1863a44bbbe1232cff6992125aff7e8933fdcb111fa5ae4e1fbb33fe22425c3251e625ef3097c65e771598b56b87b166bd1a634e5efb659ca34c49532659a6f37fc74659c22d56e1ff2f051b2ed72d578cb215411971d61857d24e111aa71c23a4d29372be4a29f21544b8497f8490ea79264aaad082264265fe22d665556df46b87faf49cc9cfb6b3f81695429c7d4ca1442dec4b92f4cad6082a742af5f6126b30ea1d64e54cbf9e48554955ca104249d4419f4208ff3a84117cf33edec7985dd58d70bbab20a156af1)
(k 0x1392034111965cb451f023385f9de8a2fdc2f11e218f78d8e725bc6596d7f8f1a3e8c7fdee5b110e996861c9de20fef1385fb25252526e268c92daeaa4b5ca24a9d0e157be425d065be4ef117634d66fda39470fda3c947e9e32d2d7297fc7496a6230cbf92671b95f21e6b316acb28e7485d9159628ed31312fb2f2281094b65e6938e90113e9b246833f4ad097bce3a7eacca38af7dafc69aec3b824c7e492e85d71ad4c37887dacce91f64097f4990915f2db696e2bc41aa4b578c443ef7e18eaf619011c2811d293728af15e99106a118e41aa4bb2d5e2f91e62eda615ef91a6fb1d23ed963cda65db6846bcd2632c61be465bccff5b8c715e16d662157e991761a64d358baa917e31c49a0cba6bad49578c74d39b))))
(b 217
(b 172
(k 0xfd1c21d303242fd9ad6c4866a7ed1c9ca82abdcc82853ba47d85ebedd32d618e984834bcda648498b8459a62e97e842d14b5d1c568c7548ad1645d85959a34579d6d651c3ad8d3a5ac5142c0c4e66a64e8e58ce5bee6235c59e3d47042af566fba287912e32d5e165669914745a343a8a74caa4708cb5798163a743a8971e6b34ca16065514564c9ad8d322cc63c8459d14598b3818b3a28f76651457f0c59e4c2cce763429457f8b303d386bd1668dc2c0ed66978d7c788c338531099166bd78c841f6c35ed67122d43eeb27f8e913a5518685d1d1ca3daeda70c748c7c2beca285ebc4acba4fe515469d07df0cf3c2a14788d7a3946ff0d778986acdaebe3e47f8bd302cb90bc4ad8a116afd98ba66b4b)
(b 160
(k 0x1411a7733a4a095f698e989cbcbb92e3ce125754e70ce47e879ddeb6554728fd69d847db2c34fb3608fd72ba6be165b0bec2fdfae989cd44b6b62db2dcd8b1b04a08e9aecbc72ce45dde72daf879d4472b1a8ccbc78ce6e657c789f72f1af351f73989d147d8e1698f157478bce7256c1fac7788c369d7c31df63c455b4dfb139ac8496878d4cfa56c7f8fb38d4c78d5c698a770a0341b98ff26a7dbc4a2b94a98fdab93ad30fdb19fe3f5cb41af9a32b6abde55d2a255e6ae90b5698a774d062731)
(b 154
(k 0x15fb2a333927228e42bc6932d564729a65cd5e30c59a8497d442756629d76bd0a761abde2272f170d145568e57cae9e7472bb4b96a5f211217783ad04b9941ad94513373afc0ca5ad5e331)
(k 0x13581bc413379789c2ad12126b4578bcc81d0426b0114ed972ba4578af0b337bedca1966b0d72f1967d1034d6af1312e2897d1c2fb0bf638770d6fd18ebfcbcd5320bf9a855e5e3cbb8d7b1ad57a34cfb15d7d9a73565d2c4e8129ddc63f45dbfcf23ed7e28459935639acb1b8c9aaff2e34c94d4c215f79b2267fa7c79b1ec221463a74a0897428f34ef0c65eba3fbfd7a5744bbccfb65d7ca994105a574a2506b68554e062b463d05ca2b45dd4c4c8bf2aa15f62f4a9c0c2f576e30fa5eafd6b73788c31420d2f344c32ddf4b9ab4c9ab845982a95f34a9dca29c40cd586fb1a7010b625c53b94b6ad54216b2f1f75f5e8bb1fccdad60225c2aa7c4ec4c2843ba7d3a1fd0b4b176b59abc5d331))))
(b 211
(b 172
(k 0x3fcb7c6c469b323a1f4a29557a2bd0bc7288fd0fe85408d33f4d37731e216363ec8ead42d5d269145708f1197598eebeef4b11da29011fb1d42d5ca488d4294910a2356b41b18b516ba71fe5056baf35f8fa5941b5c9c2064e2ce8a3ee7240c78d246987da05e3451d23c5f7392a861a34db8d3d79a41fc7a35c61a34d23cc3abec5a3ccfa991ae3ed1a81428a2a64515337d5647ea8dfe3c4a48afac8d3a2ebc598afac8f9a2a66d75f)
(b 178
(b 85
(k 0x29ce11c269924748fd709a657c698f989df5e27f2023f5c269a8c1e8f1156be1f4afc4d0a3c465eaea70319b2a67d408af0d65515b5305553a15e2fb)
(k 0x5515af116e8546c3fc395e285bbd6c3ec3ed4f9e3e4fb42d5c7f8ffc7c9c5685ea2c2f5769b5a8ad25e4be26b53a85518e2a47b571c22a4aa16483531961dd6632d8e165362ddfa24dca105a6b5469d366d2a31c81afc2aacc54bf47090378a6c7db0c29caae518a53b4d0a2a478a34818f47882d7d895388b705af1468fb2ad7c2a8af3a8ad15a715480dadc29e065d855a58a90aa9720bc51a2bd4b4ad4c54bfc5185ea9cd31fae11c2f9819417295718a4b54f5f7da14a22d47f8ff5a9d445869c74a31e861bc4e5a98cb26cfd394d35aa3473970ea3e576798e17485d25e236a75b2ddf62cc59a1482aa47dad5a6692220c7a9aede23854644435ede5be9624c5d166bf978c717fa1abbc56a3bc79b4c7fb86b21c2fd16a538e959bc5ca56c7288569c44808ad1e6a369c7457853abf2e5e8a742bc5f681))
(k 0xb32b23a53713242c328a28b2d809278c8ad70b945a89b578ad1278190a21cb94517b2d166515cb272885dd1532f10afa29212d63c57a579c345979090b578d16723942bd6b4528a3ce9303968232ad72be4242b5a4a8ad314179c24a294914f45728b5d1606f193c14a88acddca9977acc4eb631cd989fcda0b451f63f5d359af849ad43c57a102f1d98d37d90172d14618697290169d665e0af97ad4e525e2be9244c53d4c46a14ffadd665a3f48cb94406b2d31a75115e3e98a425df3931e34eb24256a3e5cb4593c446986b9577fbc68a3c47e882d7de34d102a68e9a4d642bf817895f79d165a4046ca5c72c647cb847d99b10ac179b4e5e4a45772f2f1d22bed379d24425e640c59b95e3411e23c4c1c689f728e9176f182840bc4d37fd164f1d)))
(b 161
(k 0x46ca2cb4a484cd1e4213fb318f211f65b683599c9471d35996c449ca8b051f634c6bd165a25e5f1d142284d23f5024c9411a6565d21a72f771e32f1fa315d35f1f214ef11e2f9cbc6d0a28a3c5a78f20665e5e71e37c34e95d505ff31)
(b 191
(k 0x13112528b1dd78cbaf5037725e55c4ccc71e2668fa324a207be4c533631d234d2d8284cbc449d86e99289a8d392bcc7cc9c7c8d379d163bb31278d92724f251e263f471d2891b58c23b57c79472e4b497cc469c14c58e98d98bafc94a2945a3c75021d23a663a71831d1d23c66282869b063a554ca74af8692be993846995f61ba64a51c69bbe0a51e3a3ec61c9492c6c61ba5f28510a133312695d32f4118b4cc94d32c840b4c4cbc5e6ff)
(b 201
(b 61
(k 0xf926af11777881ebbcffcab4c6b9591afc34283acc6a6564bdcc5ff4113225c9cecd530a2858892d40c96cc63afb0b22bcd71ae752ee2cf6e2668e1655e3dd98d717ab7aefb307528e4d0a3c498abc3fdddff252b2564f65655e2bd7a49d1a4abcc3eeb22be8a142af7c8a2bc60a49cd7932af2564b6b)
(k 0xd32d6e30161d53ac11c65af867d1e62b4f31ab6e475825528a1f6d679bfc638470f8cb07f92c9c79c0fc64283d125818e969901202d322a74058a77491d69a148231c74cb42abe46b94593c749c8f3a2c1434e3a31c2358e5578c976634d211f3457f944db91128b1d36ed59ff31414428d5cc4d9d153a314720f4989318e88a9d0e959a14163ec699937d8f5524128e5c579477e80b7d8d31d24755ef91c2fd4e8fb186e934c41429270faaf25bafb58d31ca5e5fa395f71128e49dfb1d1a70518626e3a32cfaf9d98f91545991d7e8af7cf7ea61c3411df2534dfe8118634df64744747a4979953495fa385fe4b48eb0c4c5f6d32624b63a4864afd24a4949e4e60667c28d4cff989ab166afa2bc4aa99))
(k 0x1451c2e9141ac9451fb595be6a1e6cb9692d1974793c44a09699394749e5b0525a26af3698b32436124ecb24ee9789273a5fb2528e4b44d65b7724b47ac8b324aff1a6f3a28bbd1e4f1d))))))),
⟨(b 132
(b 176
(b 91
(k 0x56c94aacdcb9947adbfc53f5622afd252b3bd8a70e2bd22aa3ab2ad758326ab4f9accc988b328aa75e9552ab452f73156d0c9e9139a8ad28ebf0e2b322aa75ecec2ccadac945bd95551459fbf59999714c68619a9915914f552d966ad181c7a6ab89c6770f)
(k 0x15b267254d4adbac5de4aad95b9a8ad75846ab61f550b50e28d638bf5e88fcc4186f7592b285192eb18f2b75966c3c4d85b53af6aa9713a2344ccec49d0b0f5482d263431579b931a1a0453d165aee622d3149e1e4c68622e768d568bf132a707f1dc6fac97b9883f61f3345ab57aff11a3b8ade1c9d95b8f88d9bd648f9379dcc58e26f3ba183b9f438a364e234918659bb1c3b83ebccde1c4fe9b2464de6648c42cddc605bc0c7cfaa75eb043035f5e91f9491f939ad2525645ec7dfa3fe4f4913a43ca2d6d326351a29d7b5528616b9995d7a1555ebf7022654e5658e2164e399b887bac64848d6cff93927879a4634b5bfe4e49e1e8d0e23f456c9c489c4ae10a67116713faf64a21e8512256d3a6921e1fd161fe1250ce28d5baccb993199863d663e1d4bdcdcaca23359d8c10eead5145b91f42cc68713))
(b 160
(k 0x4a4a0c7c2cda47faaa4df523fc92d5702506633323e5649b93baccc49dca6bb1316a9289dca43269e1f5d6a599935899132c6c18fa4edd18e2924d54b29998c705b45d764a276778f8c7227812275d9894993b4c7593b182a3cce524ec5668731899590f39bd2489cc63e2149bb064eef)
(b 184
(b 173
(k 0x17c45d7a911224dd7a7f11ab516a2157a1f4929c483849af4e28d59d8c9185ea7d2317b454d8bd6e8c92128d0e2bd5994556c14bd8fd0f3670fa855e859a2c4ded6bd56bfc9d8209c47522ebdaf87eaf4fa16661cb1e76cabd9b83eaf592c1)
(b 170
(k 0xa559bacb58b34ed0c99915a1af499c3c44887d8c838f33f54a4de0ba93b8a390f52bf51651c9accc7ed0caa9712aa937ec3d0759d3c638c75394144c26b410e2ebc7a0fa93b863cdd165bc349375e97b46b1c5a6830759c5c9b95b7e9178391741c44c83d1dd693af8a75e9531fb15a18a7d8e1f4526a4d4a1d1dfa63e1f31)
(k 0x63c4c5f877d4871282dd4fd743862fe5b0389b1ca9e9aa95fa565459b840b1e262f49b8efaa93b89d743057a89b1d078bccc798bf6389322a4ce2ebf286ef1261662a277138bb1eba18e61e6b3b15a26aadcbd0dfb3127655c43caaceeaeddc6913147bc94f18f3bc6d5dfa68c9dcc49dd8c9dc4eea18f3b21e27e77571359dc1ed26f489afc8b9474d67677147af889bf66a9f089bf66b31ae90f286555052ddac75ad45ee0f47a2ca441ec6635de20eebb496918d9dd5d337e8c726e57dfa3f4efdea7c9b9375f8c163d66ba5741c5ba252f359baca3bf68b25)))
(b 120
(k 0x143127acc1494d2416c4df6a57919479493b09f94b4ca188bcec8e0a49ca3ca6935d2662ba9318e50e8e8b17a2f68e45c38d0d6ab39489728e20c41b1cc7810829fd528b117a09179b8b5a19175eaccaf841bae6e20b81a1d66475524e12329a493331b231823ad6a45e8f29aad145e93b448a92b50f1ff27698bd17aff5f94515aeb13a5244dcb79d46c9ca28e2bd5992317e4dd2f5915a8b1a60e297b4acd8f25)
(b 104
(k 0x26b1f26e5162a576536326e27c38ace6b4726e2f477d0e464544ddfea3ca45ae6e45e8f23ae879a9489c8e8a6d48be048ba7c8bd14ae86f15ba93bab23f53eff0c98b89dc5e8b139ad8493927998bd2b68648e1e26f23247470857e8c7286fdcec4e6a47c4bd8c8bd1c53c4e8a20493d0494a942057a61d4a8bbfc64856ced8e4ddd6274d6ab68655c56d0c274d33b9ac4ebb3126a1c57a2f545c689f14138e345a848b34ea5ea5c3888587a96c649c5add75d17a2955b4f1077ecec93d05fe5044e8eb5ed9caf97a75ab68f25)
(b 88
(k 0x29c1378182cd49accc5a62f1526a4d58282c7ca28eb778ad14b0f69889415bb252123740b69ba2bbc8487f9ab4e0b270fd2f4b5c3e5243c2cf6b15b5b759c59b9378fc145e8b5a48bd82ca68a60499bf453863deb7494ab2252b33754e49da64dc4cdfac1a2d24a29078b9372b69b0fed393c166a2824a6bfa11c40e32759bbc38a6a1c5d620a7193b4ca28bdaf947758a4b064e18e6afd28e87a6add92e344d42da0dc6585552524de6a49d9a49dd7054d91f2273126b252124dd494dca5fa294a0d14928a594a0a7d20a4d6524d64ae36e8710fa16ce3ad0e29b22e1fe0aa19dc2c6713051b272b62951a2a53a49d5aeb15a1172dac67152c3da6564a1a1e99c5cb5a12306632705b698bd56c94a38a514ec15e8a587ca5df5d)
(k 0x4cc4deaa4dc2b73b2782d14ce94999c54c0917a396b9b937a28bd33aeb26f272ae677034382905107a90b64dd8e27e048295f9bd16ab2330261e2648cd35f45673b371a713829051a66754f17aacd449d5a302a2ab5fa3adde24ead15a56c3a772ca8b0ada38a587d15a65c4adab27722d8f251de44c7ea0c24bbd5a49c52bad4e2952715aeb2ab0f699370ad9bbfc9bb046852f551358f9599d88156c4d8f31)))))))
(b 120
(b 137
(k 0x474aa91f848bf92ce43e87d2048d5483b88f438233cd555a890fa09a752347d3f88d489076287d2228d5aa5c49a9247e3a5544e9a48ea368a2b41cbf44e9a458e8a425fa8d9e84c95a7992acc47ce250caf87975a355a4553b253430d31f4c96ad710fa48ea49caa49450d1a7f11b47af91f2770f277273e8c6a366ec1)
(k 0x2b68d17e9d16b9b88787fb5cdcacccd4340892b8c63a1d32ad2ce4dc81569114caf4d72b213ebd9d91f8e955998c1938d7267559c9272b22cc56e4e7f1522cd5a912862f666b53bd94ca9658e869182bd93a5c8a89dcde528eab3559e825e7b2316b8394728eb39eca42ee3a2748aaf6677f22a30f439198d93d6c5e95544e3a4e64e24e53492265657aad85ae2759a18c187a7737a29430cfa1d54a18c1264accde922ccb2d8ca1d66731f2d65acb650d6b292724dd26306b727848bb11aad22a596733d22b552aa56cbd9994fa195f287919da1e812aa2cca1d54fe3fe2a556725dcdc84943ba9479cd265afd))
(b 116
(b 146
(k 0x524aa9271bb2910fa29559887f14e604fe5ba4e353e35c9b94352d14d0d84c09379dd546b8864dc9da94ff31ae84b11e6f0f620e9d379a43b93e810ad131a19fcde5853ea55fcd4ae899d3c56d3f3b3490715a2b53f4f8e8c1292bf28b7d9384bd8c275fe22d1f7d27613b3b4fa635d63c949a9553033504cebe67458e85aa964e54c8fcd547276d7989472633b0a599cd414b499dc9e4b11)
(b 137
(k 0x304839279d8afe3e1e57e3f5d20e294a0b061f7d0f24a447cde7723a4ee0b452aa8283c9c4df31ae95b20e8d1469d13b3b2ab0f2a71f4fcd45f5325148f2529f3cc24a38894e89d6b87135cb3c3d4abf1458385de8ea1d16b6294a1d6dae4d43064f4524f379d8d717ea50a5e28a594b061e57c50e0a9926e1f6be4cb063f2d15247c5387192d552e47e8e4744ed6caaace58d330f52967286996b8a294993c3c4d4de4cc7d8311)
(k 0x1071021251ac511a83aa4908a7d6c92a5146575250f32d444a9c851a4cc928aed0e6b4f48502ad25a2d4d79d451a945a89bcecea28d4a7d0eb1f0b54396ba0a3483907484b69d938969fd6b0a3ada34948909c57e889469d28e969138894790ab5d62fa794244ee6e4c63f2d25a6064a51e63112222d64a4dd475391f3fc858e1e45287f6091f7d131aa8c1a2d74bf24b09262496ab2d14a14ea52d95551c461eef)))
(b 122
(k 0x25ca3aa49d95987a945994148af475ad42d63e06ac9b38c983bcc2f55251c9da5d6a4ed4afd26e0b6eb10abd77c843b9354f8459ec92a15521e6214fe77528a2c7c52ccc5968a21b3592945938c18fbf4ff4848f8990b6bd1433fb066e295d6ef538a921e295aef3143609d6ef5bc4492925077aabceba50d2528a77c9e7a50493e0493d16222f64249cf3192a71258f88142aa454e3eb509ac9666159b0bbe1e6ba957e4445ac7c48c3c918a5878bf8fbcd6f09)
(b 134
(b 156
(k 0x24c4391187a9c2961e2f552bf17e2155a1c451526bf16342a9d7a21c2663f110a54e8a724efd208bd286ad3c8a74390f2b71f17a9771a7c4088554824cfa855e87d133448e30f528adc9d4331c29e3e714e8529255abfac96c27451526bf5e93715ac726e4faf45ec9dfe2b48295992921aab1cad8a7aa4eb270e21c57ebd8f852c44b728251459d26c62b4aca1672bf1254b95daa92729f297f893a15299ca7c4fcb61e9116e4cc2b3119cc7d8e0fb5b2b64e442d14eb1f939592b72732f1fa18c1ce4888c1a2c9c9ccb4a2c8cb58aecdcae8bfc0ce6b325879fc5f9278f89cafe86b5)
(k 0x56cacd2460cc463c9460860e054b2718223ec15e90f5285b2b2674a2c7cb6c1cc84d10a1f58275182990ac88d8221672bd08aa5c193b1ed0f370eaa19435ec4c92885938cf24ad64e49cc949b959adc84fe44d46eb2264dca75e8a74f58e9394722e526b69d28ead2b6bd758eb2262427fb2a1c9c93b28f312cb372732d3a8cace521ada5c4094a23e75898eb90a9c519219ba5b45888fd16a1d6764e95ac710a2d67656d3a273413a93b52c9c2a68eb582154a10aa93fd6d3a2055aeb18a26ec52b5024dcea28cb19b79ba145166ead52c3c87885538690e20907b519374292449856b143e91ad885126a510a97a28ff4dc2dbaceabd92afc9b939878694e95a3ac96c3d4a554c121ea514accb0643cdc2ab3b63c4c5296b468b5568a587bae22b7))
(k 0x51ca39dc4ee6b0d0899c9397fa7c9c89713a1a4e53e51e4a47c56cd52715a2154aeb266a294552c3d4f1113e4b4bf1129f4885fd3e6b09)))))),
(b 167
(b 211
(b 172
(k 0x53ca296f95853cc69ebd2ca16b4fa0c0495c74bf96f28a4c6de652569e2e255526ae606670f29258e8327262206664b69a58c54e3c53e14968fdc68bbc0dc6824c4c6e145e92771a288124e267622314efd19f454b429d3301a4d7c54871314468a738ad428859bfa9ea910acdac4aa35f7129f632de5becb2b208b125446ad5b743)
(k 0x544a4cb42c493de4808d35399b5dd042ecb8a9cc6fb17f89ccccdd3e5b432ea50c53c9e8a32c93a142a6863169ac7236646d6bd968c749c4ceff5190caca28a8d942a64f4595858bec58b4c2a6ea20da6bb96c749685894d5c54f2d17fa0c072a5c4a0cb4638c769d35ea56c6dede18f7babd34cd94fb7d0434e5a619335fba8afaf42c5a70f2bf511a6c089753c06aa55c5dd6c87dc4b8aaf4d1066dd4e2ee4e7995114f8d36e791e7492e2bbf2d4c62a4e192fb5389979d7e8a30c54a9c4cc3c588f56594ebd0a77984fa9d0a12adb58b1c618a7bd6eaa88c3a2a4ecb31))
(b 175
(b 111
(k 0x591265e8a71f6cb14131f3561bcc83a92bb468b5428c3104618d33d8c3579f53a69141c7863b0c165875bbf8928bb5ad8eee4d4085865dd06de7111b208a0d8cb5c6c29b7d267415554f77348f329c96a0e774946997b53bf69ea1)
(k 0x17f2a247716536f74f2f649c4fcd586b8d6c4d6b64d62f6f2725064e2837f1f641f7e3f666af9ad8c969078e8aad442a534f65ecb7c755f6b0aa25b1db58694282cc741660e9317aa75addcaa883abea251c4cd3e3a55453ceec71535dc74594862ee5a484bb6cd441845a548bb175a9893b28f56a2d4a7c9492d953b4334e6c2055a4956a54451526ad322bd1b2135b7c74d21c57ab55d8af29e99659531b22360e2ecfb6b628c715eb517a57d24b7869df8c715b43b8cb53adb09db28a9dd4a6c74a6acb3916b357d935749532cb7f5ec9cd0ca4975a98c0d8efe54eef35998c716582d0e3713))
(b 187
(k 0x9d13a6128e2ee82b528ad90cb538c330939332bac9465ccd6b65165658a9a7cb45df170710e53c459654eb322766b816199d5fc7ed3e5a3a4bfebe9229ea918a53d4255102410786f2de70c4ebf702336bfb2cd0d3ce9b4985a2c94cd82b65a9f2d2ca56e4a515d25569f398398b28a9aa5b971523a53a2a4ab7fabd7c57e8a46c65b4eca57e6632cb7933c09575d91d7ead66a46c1c756bd1556cba6722f4d3030c3ef2bb13a55d76ad0cbbfcce5b130c23023d17f92cc6ae13a2b4d1a76de54c4bdfc41ec8fdab9865a25a54e72616c97f2c4498aa4961e28925cdab462a560e32c2fd2632a0449ab450602712756adb)
(b 163
(k 0x24abb1775353c9a8e9a8ccc9c95398925a09531975b9a87dcc4a2c9465cd702c318631da634e6218fafd0547928a72a280e04494d24d626c79993317b259cd94af9719294f29f519cb645aeb624ca2d0430ef292cd6bf07)
(b 193
(k 0x141151b28b50de2c5c7677b0b5b8d4c63841cd2afbd8c0d360241e1f8718e2f490bf6f6a89551876587b245565a506ae61ca2c3ecb9b0a161855538c3142a70792d1962dd3ac31521a52aa7c79990a761e05754cd7cb492db29930c3d1b257a2caa4d06024c483d1483d04b4d261e62ca489d6189d1b33307dc429ec632c32f3655348ba2f4f230d5a1741eeca619a4209e53a1b3714a880e4d538f2fa63cda8b466d4269618c0b1d012d293b2a5a63692992c636c4fe367258c36ed7c9a2a5b07afc94636ea203419296518d4eb94afd1e5b1d)
(k 0x11d26aafcc4aa8c7404c39876d8fd74cd5330d232f0e16f80dc47e979e3d5db75326670c1e5241a53aa70715eb0f1e14f81ab9512a2a2b679b149c08fdabd4c16f524eccd335f989551974719231e0287d5c838abaa429ca4c1cb29d659d25143cead7a2d67b2c657a3496a142384991cb29d1719c9395276628b6b838c355e6631ccee16c62d18e13bc3cd89dc98a0d96c6554c9073261675771357576dd7e4b7f29255545283659c81a586bd1076599254cfb87025618c3d5869b0ce1a92554cd7cb29492ae354c94583b6ca288dece9232f4dab9b343ecb139890116213b0720385186bd34e1c1a58629f0a22c80a9d96c92fe30c6c8c712dff1e4e60e32ca4abc4e9ec9528e51d9627457ece92554cd7c8385896692404167575fb88c7abb6e4a5246068f25113abcc43ecd63b5b))))))
(b 137
(k 0x4f52528e5c6871d16b9e93d14561af6871b29e5fd5b212b6326e62f6621b6864f45cd8e29eae4f56ac916231cafa66e6bd90ccca38c90db5f3160db9badd0e4a5c451663478e9310c992a8eeb28b1d2664e55b438dc1c648a2a968663ceb9f42c7392c6b3a8586c95ce4e5145dd4464d94b495e18b73a8b64b4989a2d264231c1f57a812a2992f6554aadad9249c4b88b38af6e6c324e54411d92c753d94508a298ea2d928a21e4e516a3498687d264a6a8ad98e8932a2af31c5555e5fef63266a5cd8f212de2971216745a9687252ca544a3a9ad3b48470b6af14b43a2c760f2b)
(b 152
(k 0x96c4ca1c6c5389ca9e612b612f71b9d664a29c3254ea1949ad84cd6cc9b9cf636286ad2875b89ccc998a78c79bd5c32d49ab8566637352666a79284ccf44c96373267533522ecb98cbbce4d2a10661c094d19f592f365638cb2ff315254f372ae5c7262cb71c0913b78a514b7309d25ee2db1a6cb3273d308bb0be2b2e34153d0e5a394b9a9e4f0f2f6287632679b1a77b4e8cb1374cf169d1965bc89b1c4bce53a9914a6d4cb99a9ecb17)
(b 172
(b 159
(k 0x3147498a2b5634328622d634f29e2573db4c3453949a794929f0714f732de4f60ef52df55a19432746db1657452ce32d7318f6b3c8c5af9411b65ceeeb78d79446d99565eacc9dcebf71013afe6ca49491495ddc5b61165260e5965a7b7f1b755a196713a4dd8a50ede812b26069a5beaacb173b7d26572d0a56596b14a26f6b4ab2c0d3434a94aa7308d2cdc9bd0c31eff4f18f9694f1977f83d7d3a5ccb28eba4aab7f083d56feb9d3c4a8c953cdd624ac32ed73762ccc6d94927a52596f52b6b5cad3a4b49bbd5632714e5c56233373bf89d17658dce864740b2b1b8dce6e2944c90718e6158dcca4a8e9e4f4a78c7bfccc52d0c31ee2c0cdd9757)
(b 175
(k 0x264539493eaf45ec9c8388d5dc744c8bbc9907b593d20ecb9a92d8e984c992d41d8e51cb4c5c326df079a8593276b514c9945b3945b7c1e3a62cd6d6c32d8683d8cdfd9c0fa6964dae4e9d14d19765968ad292a55ce362b39b19650a94b7ab49d83d0c5974231c6d8b70250eaa15b43434969453ec76d68b88ecdd0ac5)
(b 163
(k 0xc7364c9d945a9352b7436998763e04a78b2d1c61d3dd615b4eb0e6a2fc2f587652fad9a1ce4a789d2d7022c41a9473e8a746dac605775b6cd14bf8af9c48da19432fa7d588286b136d6ed628b5f163afd0ca1ccc50d1d3494375865d0ebf5b4e89d4cd9307)
(k 0x16b28eb1169be8bbab8e5d5ec73725ab88ad142a70bd61aae9d8dd0c4e89d7598b8e94517f5691d4ebaeae0b345ad8af9a42c92adb0aa2544c6aeb1294db5b1792feb1cf4b22fe69169632ec2dcd846cf5d6164658cbcd9a438a94ebada742a8510a2b1758b15296b0811028db5aec362932d7e736ac5b6ada18c90e7f2cdaa1858cf53b5b141beb1a204afb2e72b1dae4f072ae5fd57ad93728ebd26f3d8694d2e7470bd618c9b9c874a192b121b372d64e465c85635b9389918ac31938119278c32ed29dadc1e6a55c32d869d0644d36b53d3a1c45fcb25acda69adc1ebe204bfe6c5293d0e2a54ed6c58ab68733))))
(b 182
(k 0x15317653ea721177131459ea871b26e32c51dd73715fb2cc64256ca4d0c9bc8626226cb2264c5d77f8dccc9394f243272ce49f171b9e852ac6870728253d6226a5b3153e8d9357493d27aa714f45317355dc5c9690d26249cfb75538a7a29139a86390d93a9c53d0c89cd5965dc99beca0c5c29ea293c358b2b)
(k 0x49c4f6433324f072661b62d6db30cb66f0f1336cc5c59e1e3232d20e234b31db58909f487cdc53c4caa9e66647454c4df72b2ea49dea4ac90a9c4d62e4ae3b0769893c1e1a34c9b9375d8bb99c3c2fda72b9693318e4b63b0fabb2c24e264b4a7a086ddac83c5c83c753e33c8eb1c43ed6d9256c325a2bf6b8ec1d5a4c49e8bd96c4cbac75f614f3114998dd444e3641e1e8285aa0f2b8ed1446d4e21f453d60e4c6af3d26610e564ac4ec5e0f352561c57a2f4a3dacb8c1c5cdf65ced72b8e93326b7914e83dfc41e822b6d72b13d45bd4698a2de51a34c1fd16e634cbcd16637187cb5765d417da687cac699074f6665d6631727b1b18e41da71d49c10f758789d30236e0f0f69cb59743))))))⟩⟩,
⟨(b 175
(b 160
(b 116
(k 0x29d8e29d86ad091a88bb9c490aa51a232a95295120a4cd078146502244b787151a0428d0638a34215522a2818c97338a95ba0834f14d2436f31a0440885a7a95120e26d1225d7034f2425ae8a0dca2aa2634cf0212e7623509aba045ba954eb51022355228c549332fb75a7a0c99b1f0253d735396b12eb52eaa361941282a8a0cc71871929e76b1)
(k 0x16f186ad28ab916e2dd7a27d72dd0a529b33c08a68dd3036f9f96f29b81abd3ed2504a0836cc56a2d6de711ba33c99b74da24ed2b9a2afca88a8ced1e08fb28b75ad3d51b48baa1a4351ab521a2a69e2a26b24d32adab97d2624c5523025a69a376cab5a7a64489b21234f5aaf666c72fa5649dd3d8d3e892ced1e2865ad5b5925f4fb490d17335893b4ab49da3cbf2aadda2c64506a246486a0a14b81a7decfa53c8ccfc53d7b512e70d47823d8f4f16b0dab8bd4dc8289fb589fa7c255516bd28b5bfa0aa7d068a2a3212cb452a3b72622cf31848b5d16825aeaaab9b428efa84d3e66a7))
(b 124
(k 0x4ec5f997168919fc9c5f9b4519214896e43453cfb196192105948b658e8d119369195b88f6194b23b454657e4cc2cb64a3a5c2daa449a458e9920e23c56c641fe42d36190d242d35d98114e4c60f450c393da44995961c657e4646c96c08d47b664a235a67f29e2ca616c9199da44a6a8d8eb114e2fc6cb1e3a2fe1228c41d6429eb2556776b2d2122d9c086b9dd3c486f24eed2bb0d9828afb488f61c963226457ab44655e8f31c909416c96f57a9e1abd)
(b 166
(k 0x6b24a5968a1877da7a3ca7d34aa8b529725ba8bb6e8b3a2c84465232d745a68b74fc2498898dd545a794f083d3e8b311724ccc0d3d6a2b60eb12c22d5269f849233025a6ea5f4a0dce8a59e46b514329eb1a2c1c2e721a594fba9435b4a3c9e46c39283753f4529a41e8b252ca5660e5a5874f8cafc6e945928b11ba62c48ecf253fad45a6b223e32c3b68ad212b524ac324ab15f893919528dd1066e8a34497c929fd1a3753e53d7352562b5a68a524454d644f83fa35862e67faa88911a4a6d2a8a0d62b590b4c49c93ac64a17e23e0b2563aa2584a18bfc08a1d9e4f25918b924a8f11a316b94f9620b94f99d76b329a49459da419eca1d60f4f0cebb58afe8a2e4a6849da68a51458d0e4ead177a3a4ebb29a2df9fac8bb12ebfa2c945d8ee5f8630c66b638bd1776468eb147d3e32d9)
(k 0xa2d9c5f94a27c1ea94b58b9b7ad4db9f17e2d60e63e963661a21ebfa28cf16ac38cd3cb58913e88cafd4a0d3a0c1d6b3b16248e122be32bd2fa30ed26e979a28bb919512432527a26f5992c8db24846cdd4dd2434517a5664b238493b27e2ded254e4629c9dabe8aad14e2de4e9d8a7a293e51d776b08394d6cdf6f60b16cd36d2176b5a2d3c2be8aa58a2adefa4f4a6b649dabed3258c8a915eb548cbe8b14f93b2a2b557c64938a54f94f0915a0b6c30b707588a526e7b0e240a7c4dd0a53e7e8d16e62496514a5c1d1a4fe12b15ac85a705))))
(b 160
(b 103
(k 0x1452525ce633f0b789856a9c53e345b94f53a3c53c05139497309986d6cbdd3e422fca095d21b552b341cfa3c98aab0122a57d5e59eaa5ce834592cec9488ad164a514a2b7d0d17e15ea7a2c96ce2d7451645a853e14cf0d21a47525b492580a0c6e94edf4c86ec84538c0da45ad164b6b9f95d2d2457965a48ad1757731473b113ae93f8082bd0325a2dad5b3714653d6a0d74316b0d2491956ce256e7e2fca7b64a2a9c6cdf45794353d4ea356cbc28715a295a40426652dd29e4256abf4187711f01122506765ad86244710fe835a91d8aafeba2fc6c88aafce7670a2c557f435c8a312e1fca323e14bea2b431462cf41248b3a0ce2b5538cda6531122588c7cfd335b262456c655677671213f8835aa2b371622fb652d5322fb6516eb548d3d8f33)
(b 121
(k 0x10123ad323a7d137b5c4c948a2a669e2e66f0f2324344ab1d5e4656e24b5d283454657e454a52f6496ce2467e60429652dd38ad5a73b)
(b 181
(k 0x29c45b8cb5851a9d1563ab430829e4ad3b5ad45ae8a5ae02b918e43c5fb0c236b6c7718c0a02566d25ac9dd0ebabf2d65a6b28ab1d5a31cc58d6ad18e1ad5b3b5a9450da28a95b5ab4999dba2c3ca896ba2ced72991459d8df8a96e2767f1ca832baa7618a70bf8a98b53c3cae98fa2ced7234c4cd3d6aa521a2d2a96391530cfa2344967f4fb5856d2b4518663d3e1e5445fd745fd1676b1)
(k 0x15f22a37cabe2e6231e9e36cccab913989192ba8f2ab015164b3b17f17e812655a2b44cc95299d88b1aaa71325054ebf1ba4cc69ceeba1fd4e0ad97d6632c314e30c2eb4ee654682464ae85d8cdcd55bdad69ea510d519739f8839981f67f254bd339d95d2e628d5b7b14f5b1aa29d7e23d8e2d3254fd870f18630d5a31e1f332322d5a634c999758e6056f17b619a75d25228f031918f51b996f2333f546833ba788127e24ca356cbc698759792f3037314f97d06324c6a2a2cee86b1))))
(b 154
(k 0x14f2b60a5a5b4e9f21465470a9698d30af4cab3258cd0c23c5aa945ab6da63662a4fcb124a2d5a6db0b1698b76852236413f5d52b4d6b4f9089fc94495b35f9193f62c2bd7653647670d663e9a5045e98f58da64b4f1322c6ce4f647438ccec4885da59292538b15b4b2333ba190923361246386fa2d7236cc7429db33d18e4845af1f196198f35c42dad6a1f463ab459d2db235e0f4f5888cdccb9919b5b6448e8e2cc58c8f9601ed9d18b9c267f435ec9c468a75eafa5f4da48d6a5745688f15a25d7b5913258cee4b236c8ad1327f15ab1242a72425eb75c203623e475d2bc27e3b451c62354a63d624555a06d5288ed751b4b5ac85a737)
(b 166
(b 103
(k 0x1210deb512a4cc41a2cb5a4c0451851a3d16255328aa32564519215da6454b0dba23c90b0c90c558ee128a4c463b8463ac666264c08af6726731132b15a9234bca3858a66b33315b270ea9eb842bb33a7c8493c6586287334849b9459994593b8458943938b3d7667258aafca18495264958e80d745696d6fc8cc383e176954c8bb3888d2d74356d166e29ead978ad2ba71159a1ae44995d9295590b1e665bc488b12ed3c4083c87947e6562ef829d1d0cd58a0dccde2d45f91e2d58e2b237e9b2359926d658d9e4ed9)
(b 121
(k 0xd324a53daebf11ad91b248e87130df92841e4ab1a7c3c5acfa2472508d5cd15b22ec2ee8b6516b2529eb7808a5ad5a737)
(b 181
(k 0x3743174556842b0c27d5a9915a2b62ab192afc878bf17ec3568c35a8a2c8cb4b1d1a5645692791c944a8a182fc5ab57f4558b64485621aca52ba87829d155ab15f8a96eb84719215687f4856a454aea42c324ab55287f2d446c5461b845ac8562d31322645da356b5a8951768d5889f12bdb13ea52d68d5c8a516b4f1762ca994594719f596c8d38a8b95ae2c4f94f46dad5b01)
(k 0x51c34eb32f10652cbb3314b618c3568d310a8d5a98117ead132175862fd6b4b998b511a8513ead93a0e33cd3152bf8797b28a15348b67162dcc5b4dae11a85042ad17f07b58d916e515b2b3e3c5aca2e3db2ada5c9c9297b342578c919c08d3a494b1caad6c861b8d6b2f05a1a66ed7eb5a58992bad91a6c31b2c756ccc83883afd664258e5152f4a63241da70f58d3c2ceb527b07a58b72aa8f2fd01568e329f0729e36469d9e4e34c91b660e8d0b5b38bf83b5ca7b561771929ed99788b1a71517e4792517745598b716f6b2d32591b664e146810d95d82ae6c1cdad7f2728f4f83ab5624048cc8c48cc5a8a5ae9f255f9c30729e51ce5d6545302577374f56ccd3343))))
(b 121
(k 0x14b1862e424af5b30d1234a8715ec54b4a9e0955cdad1a2d4578995ad8d4f6b8950b33e8b569dac1b51e2c5a74b0daa7b5e7f072ce2fd4ad9ac637e6e30c3fc1c58a641b60ea5a7c3c5a9235b8831075ca542c6328f13f232b147b1c5c8b9b3a7e2e60eb36c91931e992b248cd0d0447b0e3234b6b8ad9c918738acfca285dc8cadd1683075f83ea3c454e2a5106176454ff6720f4338ad5a73b)
(k 0x574a2c1c99aa4638c721a8ab8d3243463c54869458aa655b3709f6f84fb8c56adc48a0ebf087b7eb2c3a78a59479dc64a2c5686a520e53c869438ca44399fd764ec93c24a7c64ac8993f89948c3c699312dc1d7e29c506d2d915b3b41d8e34c698b7072b2a3c644bdc652e8e586770d618d317f451a62fe8b5b232a2d0e2ab117e538d917f012bac784883202950e661a3c99b1ca786820e82d92b2c34bcb38acd9e833b8c88ca3caa8739b8bf168bfa1d162abd)))))),
⟨(b 167
(b 181
(b 207
(k 0x15f5f1815f97120b5da68b3a2c74aec8c5b68a2db813a69b3911d728c533a93116a70d3cef64b630345b882f60b4561acb4134a585863bcaeb0e8234e460c359a7f022fc95e3c4bbbdd335)
(k 0xfb2e34f2ca5f4fbbd95db7971a7d348e9f664cb2dec63d8dcb410595a95d1a6316ba5916b3307f256b5a6d144e8255ad06f60bf89c745a8852117f38ade68eca2d6bb35a59392c22d6e34d2726ad6b41a7e3c2bb51cd89a8bb8e93565d771634cc5cd6de2e38b15f6f0865e8d38e85dcd5d3793164760a1d2b53d91d3033565d74d5d04b24d4a89619aa64a08b34eaf44eb2cb09712ba5762765c59653535db7c748e89d9aba7464e44ec766630c516736d2735119354c769f4715da38fb318b37495d2a2fb658fb36f4d1cb41ed9b111a14efb1e8a7429ec7dabc9a83782d74b23957f14e3953b7b24239683932ba72cfe595f6275cb9ba79630e50da744a82d4282d4ee6e675f))
(b 201
(b 193
(k 0x830d6fb17ba2c9c4a9417d8a9246c7a3c94ce945908c71a74b65861d15af290d231c5a257360b53b33)
(b 179
(k 0x254204ba4adac5e8c53481445abdbf82d17ea74ca148199f2aba7e98af264e9dac5e8a7d287963e9efe204c9a66261644f944b5a04829d)
(k 0x14111a24d0a235031d102cb0a7bf9937faf4a88a99a8fb1af413193518efb1672528ed30a934aee3a2ec9a94dedbeca3c959629c728b7cd53ab328e0a22d9aafc928699aaedd22fca2ca47dd04b089fc5941adcd4bf941c985fd1f172517ea08af226c324ab3282bf226bb9af6d323d2f234eba34e962ee8a32c598b354b4c17e4fde44fd7486bb0d75f89f598e5428c55dba66a1a6bb28a2ee6ae90af658d35d99b53bec5d8bb818cb7dd76622ec5eacc57a8eff15ed713ee5416823fcae8b3a29cc5f9215d85a48f350ff4559e145566a204d9a668f6f1478ea7e4a5928a60527a094513251463e04d34792899145c7c14a5b2e522bc4cacc26d3e2ed66570d3c28bb63db427d2e2656652d96bf09fa388359ba66b6b)))
(b 161
(k 0x63cc7cacd99332674d2bb39c7d6c6997fcd8aecc5211617dca45d96a0a53b35c7d2c468fb26ae9349292ba1dd8f354c94506bd85f6586ba575d3354e6ff531619a96d0d3c7d7463e9664f9a2d6bb3539f392c8aea5c63aef461d3355844ce2e6747)
(b 191
(k 0x24ac76344947d93592afcb369252197c7d8e6aef2523fe6ad324a63e52546822dafb63ea6504c0ca6d632c748fb659457f96db5e044cc1c5d8a13e8bb469cb5e8d3e5cade1459a7cd3b1d3a32ce35ae3e6b7f1c25163a63c698e977dbc5170a515d37f9a89af4cd1f3c928a8b4ede2fcb7cd71e9911a32d6a24a5541c514eebc9c9851870730a2edd3819a93592dfcb226492e8c408bd0d98134ebc949819a8c392dfed747197b18217f832e6b97c798fa39a3179c7e5ed72724a16a516d7810d3aea8b8f9499b1395e8b5d9961cbe3e434f)
(k 0x2c663c516736b9985053f39addfc5ae736f13317f6bc0849afc4bb0c4baed7a14492df45ad559662c5f96daedacce92540dbe3b471664ad6a63dfe2e38f2e36fa392516db8ce6d74f23a504b7cac9cccefe38450b2caea6448ebb1da38a3d745c49339a79552832b28a57474e06823a673531d295dbc7494128b6b9592b6385da66da505c24cc57b1499aee3b4705d2d85396c3bafd322ec3949a6b175524cd2a1f429c7ebf1265d5ad3cd39b)))))
(b 147
(k 0x505251873e89da5a7cbb17a6198706b13e9d41d2c2ec4d8e30d961f4a289d9a87d3f9ad764ac938c1a5975a7290a515f4b9297613e2658e8327a2058a31d32bb0d631d0624c4eb0d3e4c577351b8c71472ba5773b354e89ad7d7a9f0fa08359cd495c8d3ad32d8590fb470fb2b2da24cc0d3c49b2e6a13e9d13e930e2bb8ed2d6abf26a35c4d6b761113d5af68e51c6bca4bd861adcd69e1f43eebc9ca965711)
(b 107
(k 0x692cea50514a8f44fa1460849d1d3d12acb57842a4d664753f6b15fbf95393881aec3fe6c81a145dd4e6e2ec89a16b60d39b2722bb4d8e99737b5a346979e16440e1ea61368e1464e2ff3313e0a28199906be17e5109a612721368e99af68152840d4c72e675b898bb26a2bb352ca674d2070119640e3a4d5d2474aeba4868e9ae96533a69339c9f38b1764d5d2435962bb4d1055d8b341e75818edae6e9d30e20ccda14fa66e264945ac82a733695af849272146ce4e50313139189f45d9a68e0813edae4e214c7a037b0d20b22d4e89ca050b9b1762edea0b6814b88324f39598e965dae6ebd28e51ca3cdc89a6e81937a3ccd3a2f74d5bca3a77363a489ce6a62fcc08bf9c881ce75e7d28a5144fd65039ccded72b)
(b 87
(b 172
(k 0x2577f384a7c04b5945b7c752717fa39ae0de5117e99ad84708e8109a99b5e1cc19471e92b23b4717f4f269af222146075b42a4ea518e2536b222379a8a2865dae9e413f8289322d2674781d7c599410f2c31261ad7a508619e58f8f0c72ed9652584fb4a907167652622856660477acc41d66772ff3112cd48ebed7f4b)
(k 0xaf1459bc0c51e9652e27351762fd4e2fc4aa9eca436aa7a8599030e6bf3bba66a26c7a857cccb39b9e499812d766e3ecbdcce270309325976951767488b20e775989749afe9acb1862d54e5f8bf24337638c70babf15e175865f91d5a93728f1363ccc514ba2cc5ae04ef4f41852a9c91b863625453afc898af9bb1c9aacdf64d5455dbe42d76f2970e17735af8bb8996b48e3632ca51a75f939132261f4a244d335b14b6724f6b132516f60d45fa642057e41b5d7e662fc6bcd5bb24f6ba790d0aecd576475a63271d74a678b14e4758e3891d2c72723ac7d391dc9dec47566a08a28a7b2ccdd291dae6f01))
(k 0xa107a8d14339cdb2cadc045a8f952852be432d435b0cbc0d2cfa3e5252a75b0f99ad2d1a29c5ac05ae51cc3c0c5ead495a973530e5945fcd5d28687921a1e49335cdc5db8c5ec0c24d2ebf2d69acb0ee31cb5a08a72fdf62fca2b6576f92d235f0e2d69651446d2ebf252be2ec5ddecd7a98bb9bc049b7f24e2345e93395be501cd8bb0bb4c934499232edf234cbb80a34a29551374d658a716aa18084a672bb26af66e4d453c941e45acb1961e5f24d1f258e4e2033726a36be2f42587946aecb28791c81ca84952e929072b346b2c474cb508a14a871aec4c8f2395e89b29cb346be6962cc809064d8af61892a4d7e18566f90f517a979c9033e4818bf9ace4862f5b24ac8da64610e64abb11a116bd17a9b302bb2027a8bb4dabcb5268792342bc9a4dea6a126ebd17eb51cb2cfb6b))))),
(b 103
(b 98
(k 0x30c245b30931a30cd9a2aa296c6c578a2a65e6978f16dc344c898abe922b58651453d1ca2c25b22c41f55a591aebb16b93a465b0b)
(k 0xbb222970deaf2e4444fad715e2bc2be0b5127723569055cc643e9590ea5915f45569695c845abcd6444d921644676d72e61a30c82cec8cb64b5cb441546b9919dc5786f9d9256c8b9aca145a3abe7705116a38c97d15ed90d915f6982cee4646c546221b61a434a7c44e74111145a8ca2a1b2396a3c5189dadcc35c90d222d720af32224ed5f193e8bb23628e233b47b741dec65a897618976c8799684586d4992f1122244682445bb693581b55ad921b2d91838bfcc312222cda4452ed92ef2d99848c4488cec266232d216d947b1c4b55a8d86f8c941087318692d15b191e68c8889c61b7b3e827741a8c4451cb4518af82c6488911556f70d478bb15f190de0d66d78a0b1b0da858dd70c368a51458c9c96929a8c4494945b5c6c7094188c3666a7))
(b 101
(b 97
(k 0x48d0d2324b64a4961a4968a41461d94b5c1e4641d6629e67270a641443482c671b65233490a370c1c88cb51e24482c1d2d91a6620f653652d59d3c31c51cb6222d3058c8a386892c168a2bc82a8c7f919673b)
(b 121
(k 0x4648c83bc95bb692a230e326ed14a08d5419078c96108a28d3ef14461a8f16e33943569191b57686c8c6b8a55a8a523699099b5a7cda36436a251ab3)
(k 0x1b450de228dc3072766e851c465a91a2ca290591966c320a20c9f9ac22cce225d8452226d6aa9c91955868a71ae224fad48d8d98c9ba1a85ac4482c642a6232d20e2ee1a8ca5b690a7988a7829bb453591929e2dd5257b645ad94708a9282c37884757c1d2d918b1c445f6a3192230d10648cdf2d10a21a8348de282b64428506ef0d18f237891982c1d1e41c44ad41b55650c5a27c86516aad90c66ba3c9790779a14f92870553d668d0a4a16d62cc91b252243444dad6a0f3b3974a2dac79dbc53873478f15990791e2c3a9e687888dfd6f165bfe3ca2d2507b58b5951aaa3cbfd1637633696728e54d13930d7a988544dfc91d0c46daca38af3652d919471ae7f1112fa451e215661f21a41523c791920a8f287452cd23b2945a48f183a5a6da791948c2293186a46f1169c9969b5b84b58c9c6c467699)))
(b 111
(b 85
(k 0x169aca8b6b2b24c5ae24b5963d5d4b2324360e5658e1bb7d28b6b539570a7abe3cabc6c8c98e4354f6bc59b41d55e496b255d222256a29d590bbb28a7aba441871eb5229573269111bb28a7bf8a7abe3cb78b7638ab53dacdb630c244456c66d629eae54c83dfc83d5c310a235c96b1d072cdacb60ba25184889652248d6b15788a32919656a41c56c6455e22c721223d12a736d3ca783acfc67d5a61c99255887d6243aa2c189c422776491238c8b763871539b6d60e24b5067b4356b3b)
(k 0x1271272c88336ab422a44368ace5c83b555a31c5bc9d220b3938e42cb556a5d29e699562256649d4f5383a8c34496492acc3caac79a9c47d3c3a973538b320aab24ea73c85129ea744dacb6157072ce23d121e6ab38a9cda4b4b3871b18390e367368bbd9e4ea7a9d22156c711e514e23ea9daa49cd514e699c453cc6895aa348288bb59aa4896a31c98cb46ab0c6998eb512d8892d91a321668586916ee4f5494b49e9098391196dac4787911e4fa156688a0ad520a14ee6a49510c30b96a442c98f928cfc2c7db59510916ec2e66b59392d11a446b26a92d48e3c3ce2357093cce22b541e9e1e492a2c1973e22cfb6b2d676b1))
(b 110
(b 97
(k 0x12d07ab521a2325a4be22d312d468d7c690d223512fa3c86acc47869c464e364446b3571172d41fa23924a223512a32d9992d2622d6a311698ad3e566530813b891c94fe4446ba2d1e444b5116d9045b5e165051f2d24b0793a776929a41c4664a1fe46d9535c25443fed2590d7ab94196a3c376fa29a5f5acce234f)
(b 99
(k 0x21af10e217cb22d31126e2c55835ab461b4e2375222a0a4a59c36c461a34e9e6321a37622444a894178b4d25434c6212333e450ce4d5e52436d71199a045d61283898d5c988392a24dd9a2c48adc48a1add889f29920e4355254ec64b441e52892d644c8641d6630c55e53312fab44f4d6a6b5d024c46e8852cddc35eb281141cbc9cbb0b)
(k 0x29f532b25354648a04b490f40965234b9aae85b18a9cb69e44487a1552146759da64a79273c9111b8710f25908b38c9ca91534f518590b23864e49c4397061939446cd3d2222c54887459b4d99716c88d44516912261bc4192d379d5077887729cba9bc44cce22a3408a7c444b91145d6470d1c3c8e14b8e1459b489aae5942f9b435aa4aba06b256e1a4c491b869e914c88b18b247273a8af40d64acd1c4c845d66ae50db24c442943b5a065a91157889079e96b2228196a8e16ad16624ea797d1a1346ca0e6d0da7514e55c9a47a3552d5)))
(b 106
(k 0xb32348288553a94db2224943bc45a6514d353945246d91072d59ac4232853e8892d2838889690b4fc944960ef11294196d8cc45a60a53ba470709f83c2d66b52b216ccca8c2d85f51d154e44c3e95914f889eed27720e3263478cb45a91951c45a646492e349d82393cf48cb649ebc52d34c27a5a839182bc8c51616d92a40f68185ad566ad)
(b 102
(k 0x2d6710f650e8e1ec389bd4622c3dcb4d948b6c6d86e25a431bd4616428e2c0e845289b72725a48db34f48a34b795724743248b2495190b38b21b3ba386120f4733f3b04ba1d150d0bf3136a6459a522454f4ec4c67e279314a5e26d56851915aea51462da6d0f654c6dbe894c2c85d0e8e9920e233054886f51a355aa9107828d32b45460a8f8c88f2ae8b2321f5522b69e9923241566d90832632785cb52227c464fb4d1673d262939f32d51ac4548a9859311f9070f6a77893f4f87b1ae610de2b51615b434b93e710721348a24f0b2ca45b636c8c9f26f27c97871a29678388389bc51a4354b12d56a0c96c1c56c65324344fb7496b4d62b5)
(k 0x3743750aa512e1638d5785acdb0d283254f92917798b5d4b2d727a69671632724f3196c2c5990714b1910ba294192e341f68a1ee336d57871162a524b0b4fc14a295591929988492d65f089a5d152f869652c74324a9f85941167a0c344bc8e0ef114655e6220c074d628d4f731033ba88531aeab156832eaa7b89690e229f7f51d44ab96fa8cc51650486cc65e49c20c529c6e69f232a8a8c24e83b997346a9dbb1124e53c8348d1e2d5ba15b0b0c32d0ad85b65662c4a0941a2c140c74fa8c454ed5)))))))⟩⟩⟩,
⟨⟨(b 131
(b 103
(k 0x25c4552f0d464b38b391bc4869336382651ec72caa7b18a712fc0a036321a37d4f55528a724a8f0b594da45accc5a87197c05ff111865462a5ac504df3b0ea50de6711be2ee769928a28457d168650c23f6e444d76b11eb19dab53f8c8aed6c1debac311ead8b9a1b64478b163d3236437b0c1c6d6af56cee4705)
(b 91
(k 0x1191bac3132bd923618ad89a1e58c56cee32f915da18d38a97b15b5b1866055e2e67b3b918a19634b32e2b5633b8cc14a18ab09a999d875162831072d13b69c6425e5aa713b5ab758628c6fdec96c3c4a51e80ced7311)
(b 97
(k 0x43461c4469c543dd1c8a89929e4cc3de2b31297882b64b4f2a33b88bfc34c9eb764a277252b623e76d38893d50ca2a9f4b01d46a4d4c8a18e55b3b8c8991322f74fa9a346c9539eab45ab249e85846a4d4c93d2ba8f56cee4705)
(k 0x12482a14a125e0e261a986309a49dfe6920a58e86445fe71b58d3a5ad4a58b314f05428b3a9897d4ce2c921a16b43828b5c3dfeb918ea390f598c5d4c78c3d6b89887d6449717117f88ab4c5a9616c9539ec8cb593da5c660aad13b8296e4147f9f5524449896b3173b8893b7c9c3132464a622ff15eb3222b71239f859276464b21d4f2415176b2d919a3a2a1ecafc1606c324a233052482cdf36b233433691322656e470581aed5a414ddbfc268ffc5ab48cd2c64cc2524a1aed5a2b489d0d8b26ced6a43c40622ff232464ddc8e77055c8754545ae4b632a6566760a7b5cedf31317f5a84db594b8a9150539d63237e476b9dc159299))))
(b 147
(b 103
(k 0x82cec48e3e43622a71418f9119990523f27a291f23ee90ad9dc4602594b1b6457cec56856cee3ef191898c9c4065f1186ae48493b9190f2831f7493b4249db0ca4a3c99a9c428518fa66b988b74929318f9722e46cc9ca78492512508f31a2c7c8fc8de216b454245155e596132382acc9282dc8e126acb2d763e495c216b330aaad16a9108f4cae492b0e22c7)
(b 91
(k 0xc12274b202ab8d3a8925868c1222b9898f991cec918b92071621ab96fa9e1015cc4ca3c4676ad1a63e5730f)
(k 0x2698b36c0480b745c8dab322253c6d8fb1c2a25450a3e58f1f1f30f5cb7c579e64c4a382d459475796b3b246df5c87516d94b0c44e62f90d64ee262638baba031109189b858ead111a985b0af82acc4ee22c715e404fa61b4d824449391142857ced0149ce2d30b220b0938acc47e221c4919418f937420d39dc4716c75a88730c61bcc928a32269122653ed2c3888a92262a63e91ceca5c9de2c728231d5615f63ced277894349e0ad3568992e66097309ab55690da9aa4918daa58850da15f48bc50bb73063f630af4c959347475ae268787d0afe2c4cae959a091fa8b4c5b5ba5b6a3018895150e0b3b1456c96b8796b8f9f22461d50b5d28b4182c9d728d2e634cda29c84b1c54622d31764ecda0864eb9468b910f48ca46991163c952320a3e546364c348c9d5ab1)))
(b 159
(k 0x564a9a1442ccc5888529eb112299598751e3530ca386869989ab4598c7286b94cb7c639710e33315b4325e50de214f4357ba56618f3365af437555888ad166bd125abb34e206196acc978a396b3433567252a2f9a598126634e5b710b35e92f66ba4f9538cd12d59b2c56c4e321beb349453981659512872daac4572a5)
(b 167
(b 103
(k 0x182c70af668ad232cd0a164b1d2e2a28f07f6193357b74ae992c7609964657311232167553e82668629c3d9c56ab35789116322a1459b2d72e925a2637b6392d08553b352e2b4aa947b19c4b588db1a144c8af38ad4a395b4359bc457865ae4ee21457bcc65ae45c9ac5ca3e322e428e34a8c641455f4515b23538c928ac310a5aabdba1beb90afa450aaf0b557d3457b2d6705)
(k 0x2e4889c488b043376e53d663358222b7b11138a5c7dacc66b06c68524e16727b98b324ed3196c7166b914e2ed6632d9a639c6f633466acca7c14a29f23360bb74294744c69c145ca1c89aad5a41456d2d82b515e6394522248911aca2b6342859ae4b18b9c5a84db98b2c82cd5eb974848edd0b510f63a5825cc5cbc5670127652c48b7456acc9dae7974322662ca7a45f2167b778b1d6a1731117242462d82b950d7c415724150a05359a85d3511661dda61b4d1b05734318205ab97cb1ca3b85be99))
(k 0x2cc60e2c60c9c70869d8cda29e5fcb19c4eb1166a94808752c61a495c2304b58b5ca75e5b0c7609c54188af4698e1648b90fa75b58d3ab8d3798e91f35131c63b8696464598e182ab6863cc2e5d22ff19a8d2c8286edb7273b14e29d7225a26632b922ad356cda444871269912d10aa75cba55b43123a1b854a4146091555c899d54234c69b049a1855b9308b508d31a76d608d356dac50bcc64885829c34b2f652d6a208c7092b51a6c1268a51823060ad3508d31a6871a69956d0d1a20b6b0c1638b93a92379cec426ba3749a31c61b7452a9de73311163874ace12119bdc44b323223d67055cd0d7adf))))),
⟨(b 146
(b 104
(k 0x9314f271271d1264e6ea538a7989311b253ce64e227594c63b112ca43d4f2d18a0ba16d02c54f84f9f52644c89a05864cc89ced4a30c93a3e7d1021a53e43526c514b330cd13e5b6b33b8fc4e2335276226674f6cd30c61cc63e21f4d12235d4a1bd866b53f359487d286a50ad87b0e5a93bb4348cd9a8afc356d13334d9c4ce1b11498cd5293b2669dcd47fc758725)
(k 0x43c534ba3132949b148f857c495d1672d3fb0c4f8a189bd661f2d6192725a9393114b2723e596b7354291f14b2d4c61ec388a9c47a4a43e5a27c499134faec9399d49d3e49c9aa965ab366866acd8224b3525223f134a66a9f2b251652296865264e2047fd5456a94ac95914b3713ace1f2d61bb46086924e9f628489a4a3a644f87f34cec53c9c4cc74c110e11c46a1eda2364a27c8f86922a1ca749b15664b429d4b2925a4de3e35c89cec59ccc4bc7cd33511a2cd2e6093b52c9c4f859a7cfe92c7586fb05d9392749846ced6a24c438ffa2a129f2124748fc248f929849752615d1ab3059ca526a7629114a4b5c3c5153f1d10e27d1b27609450fe771da935d9292d70f0dda2c746294946c9d86d9))
(b 156
(k 0x36443d2762cb443cc59b92da88b7a2a9c364d21fd820b72911a264d22dd459649d86b31b226aa7948c393b7480959a1943939015a8a5155599375bc7c5295525b3159c3d9a16b291ae35e4f2d658b30a796c3c235672761bb43070e898b5314c1132a79b90126f0f969410c3ac8b7afcdcaca0333928c523e304db7d5acb59491f33c50d665bb1452b0c4451facb064eef)
(b 161
(k 0x30c5ba664ee5a2de3f0109dbd98133b5d9d85d6b93726ea19dc6bc765a3746b92d9d8a561afc4d66e2f73542926a788856cb5b2ff15a22ea56b901276a513e4ed4ab323e2354eb7668cd1369d1299da945fadc5395594a3ab3658a1ab49a935ab9396ca5b1f10e21ea24b6021a445d964f9f4b0a9e6a29e873b628aac7c5166e8b95599849c7e865d2346b92d8f8ad99a1ca56092d28a32d6635dba4b48fd148fc5d0b352ba5762f1d61bec4d62e4d6624d426e6b439692d2621a62e4c434cb686a53657e3748d0b7969b214e936ea1c53a95822eca894396acc52a2a1de5abf6591f252932f62aa5f2ab2d9d93313eaac7c47d3f1722e8d4d95d13e4c56f1f48cd4ae8a5988d7968a599c059a4b4968ad98a1471885538a5276cd968a514a9d10aad5f88d5996b2233b6ecd586ed)
(b 166
(k 0x13313f5d1358f93723e6959cb4a7c446b8d74db64a3848c7e622964e47e67010acd7586574b6957b48c314abfaecd49b871a956627c4ea1ea55fcb59615dacb0c4c54a30dbacb88859e4e35e5a9b15d61afdb2ff16e2dd360c5a9b2e0247c46b1493b2c8f8b796a6c5b8d765a9443b0d663144a9650fb35ae95b93848b363ecb3028091f96935aed1c529278b9358fb5d7efb)
(k 0xcb09dd7aa280ccc538ed65d0c5f8bf16e7740488c9d9a2baed252774052765cec20e522aa266cf293b98f808f993859ca480834c557eed28afba1b5c929312cd9633dde28c6a686bf0b39ab2c5386bace764c666cd76c3c56a8235c76a9453cde5a574aebb44e8c18fcdca29112355a3063e3edaf2d428b323e92afc99c445991f6b9450dd1aebfc0c7d0afb2b656dfe516861af290ed889de7650c40d6e3f2d1fe1817f8d33b3e8694e8a1ca485568cb1ba42b0434ace3f379a88fbbc608b38f96f0a792d15aefb28a59bb4348ff468fb3fd1f2e73b92846b5e9235c9da36b63ed4b2d0a5a9a3e1dc5a9a407a94fa56cde4e4e4bebbcd924a7cc4459852afdfe15abf139c197eef8895d9a852b75db37222564929811035953c442358acb365fe17e44ab44cd064c57ea515a2364a2356e5654ab376cb61ec3))))),
(b 173
(b 157
(k 0x92fd1fb671fb630bf252a2dad533e885292557ee1ca79ae00c70dac5556dcc53d3aa524a1243eb0434ce29d24aa10a1a78a169a957e2c29f2b469a947a884cf5b22b456a8437a75c2475a76d1317ae44779a7491160fed32194d4d4de428b5b5c95fb4b)
(b 193
(k 0x31646696a32e630309a587d2deadb5bf4262bd2969d5f84eafe02f139628c2d57fcbb987bab4a28d95996f69a023f5935e9296bdcf1615ee50b7638cb7a9a7290fa0da83788796b857e8ef14e94abf0ad70a8c3642da52ad7a852d35c24a490a75a6fdbd87d1455787509a797bae636478841c79cc2e89f3ce8cd1dbcfabd1fa0f2fd57cfa514a29e5eead0fd3ea86d662ca31e21ced74513e2944fb4dea78ca42538f3f949ac8a31b2a1b5bf6971d28a16f92afc26cf25fd163a0af70a8c50afe32f9)
(k 0x2f42a68e1ad465ac3ed1e321b61afd0bd13f255fbc4a5a4af90823078e2ec52b4c408a5798690d2a56997414a69ef9f6962fca96b83cd7c7e946690fa3f53651a057a4a45197ba2d7cef86d10e5c9489b2d68b7e8d351944458516d6d934dfa51a055b1d2d63845bbbc58696d351834e8ef194c14af94137e7928a5163a3e75ea5071dfe1c8e9455188ee8d7f5fbd95f15998bc4a28b530e695dca2d7ef71d5e87284bbd6e6a9c745cd7ef16b83eb84b9cf41049a2bf3d348a2d7dae4a4b6a4a27de34533a3c6e73d3ec7434d466bc16d62949ebc4798cb94c14928b55d8b56985ddec5dd144a582d3c38948d37ead4a3798cb0ba1e4fac1b5c769767)))
(b 161
(k 0x2f4276222ec62d037bb1dfc8897b1a681132f92b31d2f70b568d9435af7317a434436630bbd8788fd70cc42f5e2bb34c6bc36e7472224361642d59437162048ea647c831eb39b2f73588dfc97a6a4d64294c2d5a1f21e275bfab4b9c75af532627894521b5321b2f0bb7ecc5218894528b4125ed38ed6c4d57626abbbc8fd9e8832fead7c9a737e2c9749d10741059a2aec176e6d325e3c662ad8e82b5c6f509ac34ad7eb84709459ac749a898bd77e5155b2f22a71c86174b)
(b 177
(b 199
(k 0x4d4968f3a5d64a99810a57bd5d4b5f870d754b71d3c71c8c53efa80857b847bb4dc7214342bd7a142c77c97b7094f29f5714facce4a0cb55d7889f1074f26b0d728a908115d1fd3dee9d14f7b9f5a711)
(b 191
(k 0x424f10419773692be48c92526b21bfc14788a3132bfaca4235c3ed84929557ab8c13ecb7a865acda63cd4729a7c7414a08703217a9593e461c844d5a725719470b)
(k 0xc524a446be4a4a7dfdef630fa4f5ee41469c44725046194ef72ba55f7296861bdf122054e90bc453be47888334eba364446aed37989363c769e3be177b222384f901daec769e858e116a434f9729accb9752923ae30817ba8ee61457bd3c8284372ef788a1665e3b73c58610e18888414ef731a0421a29e8a633e6237f18e3654e798c77c8aea52f531e3b4f11d2ac2ef6ad29e11178d3f1609bae945538a163a42f125af90c7aec757f42ef614ee1232f91197cc748e880a0426e037b102c51767d88bc6e6bd24a3de223961a057b95ef1108126622f115a564422fc5fa5ca3409254cc76e617a3d496afef62b6a71d17a274639e42d5e2811caa97b8e517ef13ec469e5ce16d7)))
(k 0x3d43484950bf5631fa3d5ae4b55b7315e34d3aa518eb6a622b2fd15a294f909d2ebf69e27e8b350fdb6cc63a31c53e3a34dc6f51357a9450fe4fa1b35698af0a15f9cc284ba4ea7c4edbcc770bf64a09d619a6f50c324ad37ab8e434b))))⟩⟩,
⟨(b 116
(k 0x56cd7146143a2c54d6538bf29f4714e6d28c63c5454b0c53c45213a8b724e49d7f152eab4568df186849158890f022fcc394a94568a73e854c95865149bc841772556c9e2a4ac8ac94a5c860eb12e653c42683274bc84d0dae59c35ca7976cf254869622c93a444dc84de47b3589bdce2224e6b44686815697324e588534fd144f94d938af3029fa2c94504da5461b1129652cb25be522a27b58c8656b5)
(b 156
(k 0x6b12628f02bd06b56b3c29d6e24db233d3eb308bb28a1af5b32316a106bd5bb744f88149875548a68d73595d49ab4919254a891cceba162ada58b1d1daf654c8cf129a1b742c53f315392724e1c498a666649cb38834c8e33324f43b2af4aeb5c17666939699295798d2c939279198124e912829fa2aaf2b13e245262ccb9945aba4d0252d32ad5a94b093938a7aeaf4a289370ab493c8c5984296156d164e50c9297e46b16cafcae8498ea4c532adab981106d724f2b0baad16e2657ebd5a892d742c68f23127568ad5a88b162915ed05b2c7)
(b 124
(k 0xbb3470f1c62426f3a96ea8881256257473aaee1a10e51682932b230347a2cc43a82dd66bac31762ee3a0ee820d65f43c557e0df150932ca4438921bba9e4aa4e22c90b0d52750870cd164ccdf4887554a658ead0fa5d8a08ac41e621ce8219d42c3c2fab62b4512761da57e2230f0d624666ad63ac42fe3a5f447d054e4945688f58b1ca2a9db215d41afc4cb7486a9c507021333392b1d8650c868ada2cdc2fe8b2715a5364e132315394d63cce2abd)
(b 160
(k 0xc70976198eaf2ba4766647662504485868ad752e2d52f2bb339296b0a7312624541fe671d1bb4138e046e965a09418adbc9896b6e85315a6d8ad748ab5e8abf2ea5d57e2f5336e8cf3768ab72a2302ad31eba8685461e37d5ac7be95d12b36d146eadc2b73ac7226436662d68abda086ed7458b1cbd579591067f0ad89933bab1c548df5eb74a0931ba85eca4fe6ac3586a7)
(b 120
(k 0xad17ab517ab12972717b2f21b2b1665064e25eba41c23d6250d5b27918599655e9de1a2cd4f3d29648e5652d3237c91a0448f167521a9f5693321b750bf3dda4a3c8c478ad9196799d757a2bc93da423d870d14193c8c5f881247273174f1555a14ebf5ed7563250d227daa2462462abf568a70b32b64e53d0d7a48c93acc91ab4b70915a9273e9252eca0d3d5a17d6ebf12b91af4a0a9d6345)
(k 0x51cf7230a3cc68ab2a9c2c68a23a2fa572ba9739d870233b45a08d72cf272ce58e83819196328f732ba507034b98ad4b1945141b5ab4588b15ab5e4e5f4a2d06565741ab814f96345a5c1c4296bcca96675625066212a85b3931ba9310c59b68b4b29a49e965663b3334a2969f8ed1eba4dc59e4f4191c542671a0f7592e74114f93cccb9d2ed258d3724f3d15a2b58e4c5af47918bd15b8b169accf466eb2266bf4f29e2f6c7472674baeb0cabad227dba27e8a919232d25766e5a6978b2f26e937aea7c28b1d16f69b09378aac49295bae937a79239e856da696c32ae4bc92d2eba91cc57f21)))))),
⟨(b 161
(k 0x3ed3566c3f6624766a0f41ef2c46942b5282384b285bb9450e198d07375706f1f6fd9a861cd6423a68b5316e51494d4d6368eda82a9347)
(k 0x2834f1fb472d64869e4b492bf68fa324e28f4f7ed8ca0931c793128b41bf879d5457db68e34c1cafb8087ccb6f634eda6f1424696ab723a93a790128e29efde194119731a9879b4c59bf4df6d1f2385fa931df053ee6c3f482d98fb23b45202cbd07364a6d63f45490446816c971e29c7a5b429d1a3dcd82507a9904a95b58e329d6a690de1e92dd9dec618415b8a73945a396ee2cc749cb2d1f725b5a169e1a4b52122d6ef630822d45ab04fa35d05a2841a7dae4e1fb4111d699fa24dcb310fdb8c9c7e874a4dcb39a9dcc7288eb2ca0ade5a31c2fd86e912d93b64b99825dc5aca31d36735468a3c75274e9354cb4de632cb690593a4b09196e513aa88b51436b93b4dde424b59a7352932d1312d6ef257e93124397263351c2579351de9a975a76d1862a73169adc2f5de4b55e7ec95f74b)),
(k 0x47c4896c9391f6eadc3c9234c96b50cc5939aaa871f09184c4c2a6b656d3250dc6eb77b645a83eacdb24a4a1c5d271de2ce46d97584fb749d89f93acd92ed)⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : (((ClosedState 279 (0x60001280400000000000000000000000000000, 0x40000000000000000000000000000800028ca100104000000000000000000000000000) ∧
ClosedState 279 (0x60200200400000000000000000000000000000, 0x4000000000000000000000000080090007cfb100000000000000000000000000000000)) ∧
(ClosedState 279 (0x60001200400000000000000000000000000000, 0x40000000000000000000000020800820028ca182000000000000000000000000000000) ∧
(ClosedState 279 (0x260010200000004000000000000000000000000, 0x4000000000000000000000000000000002cca1884a0000000000000000000000000000) ∧
ClosedState 279 (0x60000200400000000000000000000000000000, 0x4000000000000000000000000000000007efb900000000000000000000000000000000)))) ∧
((ClosedState 279 (0x60001202400000000000000000000000000000, 0x40000000000000000000000000800820028ca180000000000000000000000000000000) ∧
(ClosedState 279 (0x2060000218000000000000000000000000000000, 0x40000000000000000000000000000000028ca182480000000000000000000000000000) ∧
ClosedState 279 (0x20800000600002000a0000000000000000000000000000, 0x40000000000000000000000000000a0002aca188400000080000000000000000000000))) ∧
(ClosedState 279 (0x800602002000a0000000000000000000000000000, 0x40000000000000000000000000000000028ca188400000000000000000000000000000) ∧
(ClosedState 279 (0x800000600002000a0000080000000000000000000000, 0x40000000000000000000000000000a0002aca188400000000000000000000000000000) ∧
ClosedState 279 (0x2060400208000000000000000000000000000000, 0x40000000000000000000000000000000028ca592490000000000000000000000000000))))) :=
⟨⟨⟨(b 98
(b 176
(b 178
(k 0x294548a54294b0cab90c25f489ccb28a57d9ec5946e3279646c95c4c959230fbea0c518a1a58915b8489c4955e8d5898df23ea12544aaddb62445f20d862843893f6fdd48d8a16fb6d727f27a2145fcaf8127e95d2ce2244bb30c3db241f96f91ad5062d48784890d7a43d76a56b9532ea3313243e865d6677d132b55c9dcdb855dd54210aa5ad8bea0d9242cab22665483226e9a88ff3a0fedf0ff5111c64aac047b51b85e114fe835b8ab546aa50d1b177232670f9ea9c6690f12abd6d87111f19a159237c9ea84b71028561a5c37f022dd722d5ae23e711462edb647b28bb176d70fee9a886b1727f10f749de7a122b755b2c5a8cd4c9252c96d5683d8b52fb2dd217699056e91ae2557aada89b71772343e7a35c48a152e52c6b95f92933aac7caac6df6af)
(b 142
(k 0x4ac5157240d0a1874f172db509d128e2e5f7790e3235e82d57a91252bb26e17eaa2e656fb57c7c5294fc4ada29485a8852de55e4adab1b0b515f53a78af9d97f30347a186a8bba8bee571910a4f4b6cde96296765fe662955f4ce871512a4f6660b59daee8713)
(b 157
(k 0x2946d9c452a149d8a557a6464c1c42841ced2b529012db3b1ab2b5a8ad14b7b406663560e7b10a29ab5a594783929247012f2e9999be2ec5d8954d9d8d714b3387d9c578afbd85ad2d7a16442a0c42a45aa20ca4b7e1ec3)
(k 0x2950d162a1c645793ba1c7c668696fc4c47e763360e37c4fe2b332b6658a553eab07af91941c9195583d7d5e4dd1b1762ed5a5a88cdddbe6252b3b2be5b46fd7eaa215871f15ac4ccd7a2e2852b7832374b2be4365e2d70d9f8cba5c1c57e0e436cf336a8c917259ee695083519192ce952ced7b9a94b38b92ce95b8949aab7c5665f071622c6cf33878b2e04a7887aed4a2b752d714981a2a91d54bc9a348d5a48ecf4726627b458785acee3e83841f875f81dc687252661c42457ad752989322e926f6d05b528c920ea56a8db07f2da957a2955f793d9031725dc8395c7b528c95ab5466a142297514e7b52af4295ae838fb3dabeaa0eebb1065dd72d52f56241c29d237b07d4888552b5416b1f48af4a293348c3d8640cbbd345caa5071ab1929b1327723171928659d92581c3e872b))))
(b 161
(k 0x4ac8a96d95853a7c393bd2fb2e63512da5d59643e6e356570d2564a4196df252bbc88cbbe97e621f3432832b15f31919790cbaacc61b4d1aa2865f21e43e1b2b257054f94112b17211aaa7c5b9feda4c495c142fda4354bf41a690b6c8d96192b12e2ed3274cc46d8ad858b595ca4a589f4a96aa1c155f452564ad551632f9b73bba5724cca6cc69652c98cfc37e63551314895ee9538e915ebb4bcb9cadae35499c3c499333f899cacbf690e26c899ae43eb54be4c4ff5526652dbec31762555a50dd2afa281dc4cabef2bb2771b21edf91cf45d93b15b2f9e8bb17232d6a2d67b2f828a519743286f99b8ad2b2a515ab595c642dc41833ae67a371465557d132b55c9925f1335c992732be6301)
(b 106
(k 0xa71b6d90fe15a932f9415c90383848b254f3d10620c82c6e9652e0e10a7721e9726e49449c6e96839fe7a4f42374b6acac1234338b6ca588fd7f1b0b4f94b0894190f4b97b251aa28f25a5c2db24ac6ac2c52c5a284e29712242d262a449af50a2166e7f7d9070910befba5a142f85f3bab55f45256564b6be4a48915794f4f8bad65f72b2c6292d9a18aca7edb252873da593d29250dab25a0842db4fb10a2955aaf3666f19)
(b 121
(k 0x123692631b2be2ee0b1f26243d1baaca51515f83a1e07f94cf4838bb8794d0ef3d6ac96d223e7f13e494fe46d1ed524c3f9230f1b223c47e4a37e367f1baf6aa12f251aa9f33a8fa084c9318f9078d9dc811fd5f4523643e524a66e0dc658cb5ad56562c6a5c1c47af42beb983b54516aa2e6d30f92c34989319e90fbe93b50c82d342e4ef3db4883286416d34d0d22eea241cef3d43843cf43d926cb17a355228faa85ea3e822f40f6d765a44ad20e2968e29522bb57c8c20ba5928d514394d3cbd9592327af928a43e7632c5aa06bb526872513e28ab528a77a18918789f6a83dca55e5ecaed215e41d4343a08b12c61cedaa128e5b5425c9974343ca1af42c8bd48abe6f19206324a8d563e2e4e99ba1701)
(k 0x334a2d2c489455da9c15b29528bd5a90b191712fa5f31b55928a1c95018f9430bf7d48caad45018a9150bd16c952b64480a9a5c6ab29868fb50ca91be910be08aa143ad63249495c7c5ac655e0e32b1f6235b20e7054f90543a844f8b1c1c8cd0e4a27c839b44fa944fad65698b544388726e8f48af441cfa516a2919258cabe82b90be47d15a893d9194d21f258685ecae321ed5e8087b3ec0fd0b42a7c95a4a8f22a21b2b6a93113f1922b3da897c98a7a4c61a4549eb5495d4632732da5b5424adaa4961a2571925729a8a1c94c0495a6227d6a478fb3dabe9647ca5a3f7f09fa2ae32515e46ea25463305042d153e2f5632b15f31a0899cc448c3c1c6631f1f31521e2acbbcacb74f88ac951e2155f450ce4ac49cf4be4ad1e4c59657c8c2f62a525960e2cb988850b9c8a3c47bec4de92cb95c3455c06aac9)))))
(b 119
(b 161
(k 0xd27566abc2ed5f732762ec65e0ea23345cd5a29d773b578b98090d236535773125b7387a9486885abe5242e464345dc3c56abc9d99b0198bfc7f91b3fc51a9676658a32e44ee8ea55dd0c5365a29c6595b514995e4ee02b5)
(k 0x23c3aa9c86891246a35391e9323e50e3291abc3d9570fb035d90f3b88f42a022d4878a3a2911809dc50487c552e445d242c9dc4546496468f5e94514e772623a57b0129e44492a5485a22a528b435e818e235166a3c5d92547c8d5e28c5e9f420e1f2314aa1a3c9d85ac7e63015ccb48797250c8d93b88a3ea1af451c3d1e24ca8925b4a5abb28aaf15a4ad4157857ab5766b28227705579055c92552d2d505768f8c8bb146494ff237435e9962bcbd50d768f28228d7283918b9256bd1464ad264b61ebb8693107798af602db21e237055791b20e5a4f435cae32051ab57aa79192b24a1ac43a9e56bd86a0309))
(b 101
(b 152
(k 0x12d277191552db292aa6be77338988fcee6e4ec518b741d54419af51c4c539c551a965b111d247eaa4b44ce234710d91d554a36c87c249bc8dfe4345571eb3ccc5856edf16a10cb6122b729a19ebe3849999ece5b2fe6455825546e9108751beb70b751ba4ba1dc22d9a9d9d428efae91379daac50d2adb56e0c20c864253e3a4488e9bc8db6fa0d6f6d2b24ccc196a4cdfe45bb9732fb5f133b3cfc6d8b54fd2d436f959362a326eb59d9c62731)
(b 158
(k 0x5aa7c8ca4cbd2661fc3ee536313e28cbf55529fe51499d54aadb4538b516b3b4fd746a94114f55379512fd345ce1f2d8982d9134997d973117a0a550cdea64b4aaa842d75149c4e76169a8c4c6a975a8d54f2d0667111aa1fcb1a7c5e90fb1a8d4a08faacdc55af5fe22a9f0b68f65c9455596504b5c4e2216337555f632c98d5451c44bbac462612516d220c35da46a294fa5051e5f6662676389a7daa4b4514a2c26c244e6228b6baaa7c32ac61e14f7114f914a57a55452cdc29db25b51f41424888a511f41a28a7aac4dc32b)
(b 92
(k 0x2ab0543ca0c6c95899ca66e4a4b8cae83111d2416825549dba51b26e266c7292d650ccbdae772b888acba67a2527497c6fa7a0be71aed566313155988c994931212aacac4ae122d457c1e83058f8a50aaccc52d0e124a6832b17935c163630c5aa87051d230c4ca7eba5069a544f99e95f310e15d90f21fb119b519986aa2d4a5a8aa9b6872b89d144794310513f4335cae124ec2c707bda868fc1682444266c7434a47850616b6ba8cae262d4a896aa516a504a3d46c7139bc648886f9fcb5528bd11e294fad529b432630f95943266354db7721ecd16a5ae873b262df89cb4a18a0d0ec6a79093fc2bcb1d570b139892d25b7927625aa92873bbcab4aa8709b6b24dec73325a30ba5a28a1a0f55b1a77411c2425b25069a41e5b4f9590704cd0ebb1314faf95da1c260b23)
(b 164
(k 0x2bc82a4a30c7f94ca2d465658e6e7d1761c54a4260aa12c64a62250e0a286e99b8b5b0c5a94c9dac75195c4c6c937257135d9376591b2b55f2329e28737748e91d277385764dc3861305079958a5143439bba46ad053e31ae90b4cddd2cb49923634364c62b5265f246cb2d25e68a44eb2a0943c09419fc155e6b14a414de568a96c8ff1f313246365c32b122384ee26543055d90524b412571326e2574589be4a2986515d250e0b094fa0c528af28737899257f88314f9fd4489c8c6aba65650c9f8e1a0a7ca0abe0a36c88c4ca796952cdc8acb5968f)
(k 0x11b2942a6972b14b432621532b52c3c87a844c542296562546fa46871315e37c88aaaa35291b2871f14b1114b0f9586fc454389874ced968f1462dc519515b97e9a1532b16154b0c89aedb24c52b9686f12271226d914b2d1439e89dc4d5d14b2d3885eab5b2c31058481cb6e7a3f92b2870926e50e273d379432262f6872b96a8c829312130537896cc67a1322d9290eaf1761c64a98b2cee555452ab4f070de68a41ca0d6441d8c2be0f4faacac57943163079588b02daf6aaa3528837f997252be898a3aac151f23)))))
(b 106
(k 0x13e851372a9455e9c2ad2c6a144c44d5e1c65b2322295a461fc95aa442d4b0f14aa196a0c44dc247c4fe042160a5320e8a28499a5c4ce22a508399cac568ad52c4e5a144a087fae92b969ec4b52210aad57a9646a7)
(k 0xe35511e971aaa711e1c546cb3021d34b478915392b2165de56d520f0f41adc49895658999fea714f015b90f1c21fdaa43d22a714f011fead52c4c5188b538a75692d11396a0c2f88348d4e30253cc602a55bc248c93325c49a9505538a112bb1a44fb5d88f17a262d541cb441896a0e8a2235518ea225a8391a9c4a853cc54b015bb244292b3985f5190714a44d2a839de4618c42c149bc8c829052472b2c92d42a3e3225c49d5422293a89138d8ff0c6a54888898d76992265460a1bc899d526ad09149a142b626a328250456d5646969ed4e4dc9492d88853c8e62a52668595d98c4c9989584bfe02af))))),
(b 154
(b 127
(k 0x50e9f230bb91acc578b922abb7092565b74a1b1cd70a7969099292d8a85aa1429f635a9a34b90b4c63931849316992f7092125f09057ca642d35142e64ae1a58c717b250af2baa791c242bd7345051c8d72e10af919457094f92b4e871b1b213309989091a7450d9849457096169c8c84cc434dbf2da1c4c18f479092d2ca2864b23057c9646b3246584b0d1e42c76c85dd0d131428dc94ab8c77fc85a61a6992472f172898dd8dd3469857ae647251635c8b963c85c33b)
(b 147
(k 0xdd454d90bda2a5e27c59a9c32d7ac73764f0917a1c2bd9f8bd2ee5e234235bb5d0dd708b163d2c63af66e2f54f14f5d9dc849095f59c949d9592766fcf45c937b593717b439dc95b22f46c927b5c94b5b7e132313e51686589619b96d919c245491b04a7a5e3ae6e1f64e1f676b124e50d273f94b57b44db9288d29653d632f0eb468a798b93a34d1a5cdc58cee42d3)
(k 0xaf15e5664aa725a45532d31762ce4a69b2c938e126f255d88db6d966e8b325ad31c315212dd1ae4966e08d93acd4a4b496acd7acba1b7c9192d25a8d6c92d699270b169cdc2cdb25154e58d0c2c5a634c68ac64f5b928a6d144c89958896cdda244c64cdc55ac6b649c93cb686d38a89953ca1ab6b124629b15708b53242c5a75b90cddbaeb09ec6d965ac69d0c51e42cb242dd6f896b6451db22f54e1749958c94588b11632570a42dd75cec2c69e2ee2a92855e9ea56e8a124a455d648592b125e46cb9c9e4ad11622ee2a35c5aac458932d192d0da651464b74928dd12364c969eb114a4eca592d0c978a79084cb4e4ad1708d11a2bb1672f6c8a71ba2d5a6db1b66ccf46da5f2d24e4c446b745ab4db61932758c94528dd1aea592d0d9707)))
(b 166
(b 167
(k 0x1271fe8d24a167257f896b5c96b1dbebd19650448c9d7e05fe8e4b5928ab5202a3b7d322c43055e495670124a58afc37e4e49e4acb5ed0cb58bf58945374a0b8d1a50c4fc2427d7f0124acb2023057e71ac4598b3808b365a356a2559231c5d85ad664ab3286cb24a2c57eff5e896b1c31d32bd6fcdc5a8c76f94317b456c8b51af5d17e2ddaebb0cbc098e5157edf808a1c8c598cb13effac9bf372b63066e37e8727848ff37d0717a30dbebf374d71ae35d7b4392b6c5984bcc65a226b71674515f5d287252624c56edf808971becb8492312a4cca3edca3e068ab32b2c76c9592630137498b1dc2e7)
(b 127
(k 0xdd282c748c97c4c7084ab650159858b858f370a58da1246c8f6c92380a5a29eb92b2cb6e92d1818dd14cb22648e370159880b8470d6465a5f4f63884892d3e031b6bd0c4b69e1cb2309591b1c70b74968256ab2d80acc25496d3e02d78d8cb202b39bd4c1de12968450cee15cc70873af2e6a18df98a64c1943198b714aa370d3c1b71654e9eb1809931a22e467a556f011a22c4119bed14a943236b15cb64aa8455cb2d665746494f5cb845b94f2ddc264c047098f0a95ce4d6f2132dba19701197093842ac59abca39554189159ade020895c88958c05c33111221cd925eaa3656650d96425ff4f26e11448b857221262eaacb0d24de625d586b75a836b844aadd6212ab768c858f33)
(b 179
(k 0x2cc2ce4b450c12cda337070a0dc6142b18387126ea16f8bf18e4857eb119a2c2a963c05a238455dbf370da7f927212832edd6b1202485626686cac566d13ed6c55f1e1d41d59aa59b8b324f371ba2ce4223d974f5885bc04eb112588e18ab1da2c9)
(b 155
(k 0x12125b152b725192192898dd5cff24a1f64e0dd93a34ff19631c65ace36c9a7ac45f8bf8a858cb465b5c56e7ebf9293f24f0924e56e7f216e9fedb1c248c46c9dfe1aebb1aeb98b1adc9e4ad117e2cd4a4952d21296acc92b751a3fcb5d14a2d6459a5acb24a565ba65c25af43)
(b 147
(k 0x4c4ac95d38663430d7ae891c96864955dad8aee4caedec3857ea8af4495a2d7a7cbc5f85dafc92c05ae404b12342fcfa404bab9945384cd31ca2acef6bd0b7518935f892b457ad7a78b11a22c5822e42469e5c94f2cafc65acef6bd05dade0232c2eef6176d1a7c04684d7095eb5e87271621335d10958c9c27e4eb3688c13ac2b2c1808c1a2acd1a294346bb931861c5668d24a5f4a7c05062a47595768afebab79f46fb1eb625480c8c7089548d063ac1ad142a6b64d256ba93afc3e8808bf2c9836b939012cf6b4aacc9095d8495d80b1d7b37)
(k 0xbb25e35e9e2966f0137446937528a514f97c05a20a7cbd07015e8aec8459af4a797b2f2a6495a32758d6c8d832e4f7b46889c04939756397b59b2d7a53c5d8d180dac5dd6c938bf498d95d870d542e636b32631380af5d622453d6acd8db9389edd12752aec6faca14a33f5327a294509142c9e4a514a7a44a2aecb58cfac94f97859af4b8b464f255796119f2f227315145291b2ed7ab0c9d6f01093a457e4bc8d891578d15fc9e030925e5a50124b2fa792d988a51be19e37012ea2de5a46e4ab393b2daf43))))))
(b 172
(b 127
(b 119
(k 0x21acb2422d63eaf1ba0993b9a31b6992384d0c5a8b5689df2475953e862e433d4a2894391c6e7625442d0ca1ad63f01)
(b 98
(k 0x434c7c7c1bf679994b8a8a38fd7c4c8d3b694b8dabc9d9968aa362e7458faf4998a5cdda6246d98d8a9133a31971b8fd0c63eb2515fe2467655531123712ca5c6aab5083d09a155d666652cb8d7d2155537067dc6d73b868aaa54b985bbe945cd9abaad0cc5945a493bc08b565929173a190d2e3639acf0a5e2d32d32b22668f2d16a4cc85db94726699d18b58dd563f01)
(k 0x155196426872d2664254a47cb3d0e8e365ff232665ec346f8a386851d7c51865d9d4f98c2459cbea0e63212cea7a1b2399890e3c2671f478f8a51474b247438dc048f8451768fb7ebe42447d6b6d5791b16a2263f472662ac4cd6a83b085aaacd8a0e63211335a8ab156b59888fad546cb1724193b51a46ff80868c6c5cd1cb4961418b9576626194b8ac8468962ff709091155ae6c6891b8f9458ad54346668fd1c91bfe86d321232e3e2d55e42421367998cb8fa86be47cc924251b4c52abc20e4229448c8572b70b799921133335ab2e0247c8adcca52aa1749990ccdc245447da680d549190ab3d1c999a38f8b58db2e86dd)))
(b 121
(k 0x46c46e5a50e022f57e4dca1ad5a74b28e34d973b2e646c59a557a297732f49bc9c5e8bd60d0d6a2b67112a56ce228532b3296d36fc7c64889658b5196a12ae8fd7cb596ba7ab72750d6647ca1ad4a1a957e28cbb296b569c1c4a8b18093ba187d09b5d162955e8c116aaf28b432968fc048f89db052abd59883abcb123eb569bfc2bc3890160bfca3ad63e2fc59e76af0a5bcc9e0e48ca2895127a4ad424636a56e8857f976bf0996eaae13b4cda566cb15e1dd6a45532d31825645ead493e8e3e16aaf17b591225a895b5c9d4f8dc0686d7)
(k 0x50d3b16253ed662c659275fd0e3eb514a4dc4345ab4d636d5796b14b37938a5afd0906d5fc5686ff16656d4a1c6cb23eb3a193b5fb7c57893a9ccd6c88520e5356b7fc9c24eb57fabda63fc83d6c3fe861764f4b5fb448496b9d8b32d22556268afc9bc54b4c25fe0a1a5d66d90e632e86bf8faf44688fae5be37c8fb24485d62ec60aa5fe8d9b8a79949090760b8c4dc2ed0d7e9525e50e0e2e95b26ebf3e9079dbac6092183b256229cdf266eb0bf58c1c8099928e0f3b0b6c952880bac90867a2aeba2a46a71824cc99dcc46d3c58aac83a66b630493ac446d3c58aac99a5855c0436c1d92d320e4cc83a64b09074c9b6b620e265ff611321bf7d24273a2c5696bf6885dc6c80ab7211438db7c90cec4857e306871f12a4fc80c851526f1f5f91553bfd7ae1)))
(b 130
(k 0x17adf28629d72e717a29c93c35fe286a773c24508b511fa8913a1b9e5ad30d1698ff10959ca61a2f4d38a86facc93b4c50d7ad91ba2865e55eb515ebda28a796c263f37)
(b 116
(k 0x1331cb1f0ea345331322a2663632450ce2b989d34ba94f9995b43463c54a9c7ebe16b57b69531b71fa894b16b1f1a313a1cb491a362d45a8b54c9974389c245196317d59b2e6606755ace462ac55a24a3acca5cde2a16b53132265535ab5c998a8a8ea62d532cb0f637c17edea9ad5322650ab38f80eb6726666b91be58666c927e50d32b51435ab46270114255d6a2d6c62d459dcd0a47cba91f31f378091fa8ad42163e59ce2df25e4dec24dd56a7b4696394a3b7e762cc65d44538834f838ae56e0c4b55594f122ab59c04a58d159abc5c90155a9eb0b847092e2d5162ac59d979922891112b1286ae3245588b4cae4b9ad4e253c1b522ab16acb59b1e6721)
(b 124
(k 0x4f4388bca09538f8a1c4e37450af5393350ce2246db2314a4ecb397338cce4220c710e2a357428ace4ccce270122a267152671b449337f8d122ac909e254809d5460db6748ae49ea82bd898915f52323ea7850a448ab2667012aabe8a761d7642c7)
(b 156
(k 0x46c4cebe29c57c8e8653d0d199b3c8437f4e33367c5967a5933a1c4e02b924648e6e3443454f0d196ff3174389a36624b88ab9192139c04a785355a7aa70be44891908b97fa7c4c8a246d1220383898b57fabc96a5c4992980a862d542116455cb2e66c7)
(k 0xb917a50d1b2bf1f53899a856eb323e8991f0eeb999b1c998a159975133398cf5515ea7638d71aea725a46ea2b326691841d56a247c659898acce5ac75bc848f91321ab30be17aa36388fb7c89ccd666727a434ee5346d85f5599d6627a5f63a7c1662d58f1399abeaa27e52ecf13155c595f51ece8f896a0e421ae2b332434f12214496891aaccd0637c686aa55646554e7339098f8f839cf62ac718f8fa9e2645591465a9419d569599accd75b9631852bf5599c8c9d8cca64de9c426471c2926c732a546aa2655eb399c846885ab1cb62cedf16ac73894b2aa4b5562e5333359c4c56eaa1c6ba1469999c7d4f01))))))))⟩,
⟨(b 103
(b 187
(b 136
(k 0x15d0a7638a759c9c96929253017f88f12f47a9daf1148ca28b3a485a68e699d8a70a353b5c9da5c48db2b375c6c5c8d94793b12d6ba2e0248c568e2a51feb90a3a2a46d7538a724a4ee46ff236cb639453646ccb5670f24616a5092d5cded9603c488fb12396a2c51a9fbead2771b6b822a4421522d912d74a9c48ad5671f)
(k 0x2cc8cb1c7091959c94598b38fc1488911266654b9693b8f3538a16e96641499c446b8a747c6499b747cb1c5791974acd235cd048f8af8791921eb39293b10352b7cbc89714eb3618b35cc7df251c4cd4a29552df2ab0f14a2a572d788cb4968e9928a0da463cb4b4ae6dd888b92cb4514edd2c62645399c53d36e66cacccec8e0b091195291591891abc48e768f16627ab33f9339697d4b491d551f1512e5754e5358e31d2359c6df24b499b1c9797b16b336393353d8c2be021333f2d301b192d202a711547b76aaa525e1335d2771911997ded1e4b6d24549dc6e02d720223c8cda5019785aca666ff889272222d31b9294593b748a95122b458dacca291bb486caed694798711f690df4593c645995dc0927167818d93d11ba69199eabb699dc8e0aeb))
(b 205
(k 0x2d3112233f2365ac1c89979c6dd74b16a10188b5cb3758b50b988b7c2ce364f5e2247472ce4a2bca32f69788baed6494b5a54e979cec6097f1c9e6167454c5091c32526232e2af90b996963639416ec459245449566f12d64b62af914e2aadf52c45d7331f22cd4b649494c5118493324ed70a76acc45397232d8e4fdaf1196893b5d6328ac1893dcc91a5c91b2c92acde66aa542858e25491a4af359ccc4ce5a30d662e499cc54e6aa95e30f28a3e492c4488d0449646f19d90d2632328a1c2c7848e186c94618c72aa29d6aeb2d74194c46664954124b0912248e4a49491a2c539674587bc64eff)
(b 199
(k 0x44480897c47061f6c61d54af11621f6aa31caaacc63b2c3a448bc567734a879c6c8512e75b18b325f4b059d8c98a9de252e5af352c3c0a52233492325824048aa9c78b1c48b5c6e905938b3538b36382089948bc5af73428f905774dcc9692d928b37c891b360ac924a3760b092aa265ae4c46bd3c59a66e62cce3c6c99b1bc52b1f276445e61646392d59b244b623098fb7c31e3621b5514b41888b37c92d6f8c718f5518e928a77cacc8db2cc18fccc31e223352512392c3c35e8a246f62450a48c48cc5331f78925222a726230e4ac784bfc2661a23d8e2652724f091b284c8de225aa70feb325a8f7c92549c6c9279f98d27a2b6bb699dc8e0a2d6ad25a496073f0c792ccc6b863a8db3248acbfc58b5e7e294539018ab5d5b2f0b4a3dae56c9e22eb)
(b 131
(k 0x1731735392446502ad14e3e53f8ca1b27105938998dd2c8d8b32632325f1b78947247197c847da51b2d65348cdaed3238292f08b92a5a8f11982a844b5af0188cec91a1a4bc79a94538b16389156bfe2333)
(k 0x9af91625a92d5285d10564dacf36fcec599050917cbc4b9b592d1ae59bc676414996494513174acc88a5a263b778b5c579414797959c150a2e4489415c8b964c6c1736b928b92625ce22c98da54668c363854682a7186dd8288f14e2459af16b8848d9a0c14f159a16c644435de22cd87930955989163a64415226dd32851926e8a75991163ded6a2cc53853be65a59a0ab90a7248b94cb242ce0b096fc7ca28cb22355649254461229c4bc7ab31316592f6b858b5c58acee69518e265ae4c567630c34c8b1cbd4ea578c3c848b97492f60c63c24a38c965cb6222cc32c56ace3f2d7c84b9668514e658d959c3c6689897453a15663e5971f78ccc2ddba4c5664958e538dd618872025463ea71018f9f24ed2f8889323f5d92b1c2a25968b318facde2ff)))))
(b 97
(b 187
(k 0x5c9a6e915a276a5a082a65ed3a5c141a6a528ab3928568839da9646f114b166ad788b9282295e6d34264a1724ee7a84bc64627741277258c8ad151a0cee22ff12e3842cc7ef13a4569677f0f1699035cd545c9661e30769b2d4a24a1727591bc4838a530e4a4ee22d37fc3c8790f84887cb45a92d87b4e4a5445764a53682d313b69cb493c26222bc8a95d4468248eaad34260a49c96907cd9a447d2c55e1e911a6b511e1228f91966cb2761fd1648ae4c178b5c7f86bb1c9eacc99c241f89db0cea1ae3fa7a1323788c30d39da949dbfc9d93b6389925ec769b5e222766e9a5599a7250d7548b569c9cac96ba793d9393d9dc8e0aeb)
(b 199
(k 0x109237311c3252aa556ae4ee83113e44b62246c86abd2a0bb80c454ad721a4ee8e5292725e4964f0d21b23788b3166c77c8d31a634e4a998ad97d5434e5a1f67e16454b4ca7b265e23c8ab248a88ae6d92d393b5e224ed3122b2727a31ac39dc8e0aeb18654d9224b1129e24b3d24a9978acdd625ac3186a71319fbcc30ee74b25469b2d4b0f2362ce4e186eb49e4612759bc4709451d32d87a949d9232ce4e49dd2d718631cfe5560670bae4a186455d73b2772327b2782c1c478a7282c36987590787b4c6993f4eed299b1e4a2770f3e475c1646ff)
(k 0xf122353222b50a769905a88f180a948287882d5a6d788cbc7c8b58885adb25182c9ea60ad264e186c94b49c1206ad91c145a88f0c947a2469a96aa4b497dcca56ba0b119dbac528b51a9112e90d14711568b51815ec9dd46ab1145593330b397927848d72af3b24f6b918f11d63c567710b316b97758c748dc3551e2cb093ac96b939d2d792850de4708b575c9469c9c9d92faac8e0b0715d63863cec75c3652109b4b1c9d8eb83b4e4a41c698c375cbe322d42460a416968d0c32d86994522ad1e2d793bfc5288f7f907425d24bca8b247f861bfefa30ed24beaaeb0ff69c26222cc64d2c99863a3dae4a566eb7c82e925254ad7590764acc6389888f92b1dd62455aff13b525d67f8a725e94a66e62e4a2dcc91cf60ed711e48cb2acd3d8390348c48acd864a52353a95e30f)))
(b 187
(b 91
(b 119
(k 0x113202e92762a4a7c8e0ef10819792fb188554c443a5a64788c91982b4c87cb496bc566cb042a8e0e3c44ca8c38ad42654624cbad4d6a0b9d88aba4cd8f142907bb865072f19da8c9dad48a18451a648b222a72d5be21c8391442ad552b928e4151620440a454e5044ecef135aa0ebb)
(k 0x1132064b4db5b23644c34e4b1b36d2c48c4ca9d7269a5aad22a6195f6993189a5b3b0da5c9be14f135a91505cc14db1ba5ab62e52d1062e60aa70b2c1576991bf15176204ea2bd32c3569150e2464ba1c4699b6f610ece4cad494a4a5662248de2b924646e064668e8aab676eb0b526313a59131728b2642065ec356957247052225766260647132824056b199dbfca58d32834b8ca5232c556ba1de7aeb918c12324656653dba2d43cd722d5530569d2c4163269a46ad20a554e969a8296cee4a4ec61981a09d2d328a152d3a58b1959a2d2d7256acc69c6c5c8baad441e06763055b2378c1c7892d5992d2665db4dbe28c89c0cb730d5a4bc51d7d092aa40ee32d2665565a70c9461be481847d54bb25a3783907262555472d27723458a7c0d8615a8b53bc5730f))
(b 131
(k 0x91d1ca3a2a4c49dad498b5e262e444d22ad8dbe459853aee2634e2a11e35ed2b9236dd2d26868ab3176d3928d3948b520e30d07cdab55b172d7176576bf3b91c143fe6244d6e3fd863fdbe2eb3b5a9725a496c4c9d96ad32e5af11)
(k 0x7b1a74b06da5c14b98d3348b32eb055c8d3898af1665cda669373133d8e5acce594f92ba498c169662ca0d3ca0c0ce7d1c4099ba7d4d231f15e415225c8bb898b313163c4e1e246b90b982c960ead10756a962b612277415c8c72b3111d24ed725358f3115b2389bfc488639747caccad6186915a912762863e49697056994b25a47dd2b31a615f92da697053fd72df1d21a4918488710f3129b11416262d4166af65cc4658afb2d5f0518e2d62625a50662c748c45a62bc8ac054d22b6309ec66822bda7251a6196671a68f3b93b5793b91c1443c5799422a9da68089389c4496be572d7)))
(k 0x11b43c41d664a61e2b51b2af0f91875ccc9dc8c75c6c918b95392361c3e62f12aa24ebe6a90d19ad3878ad32483b5cd52765d8d70f73b5a85cced86eb17255f024bc98a661a20eb9a289dae64634d870f788ad43464c6441d92dd70c948d8d797ab634c96e4c9792dab8ddb6993a895531f2d80b5c5192f6b8894bd722d586eb9d8ad0c3568b95abacaa9631ba4a6a3552db266633475ccc405e25445abaca0c65a73b7f8f10c331a7e49529abaea266c3b4915a8b4c2e5a7011863aebe29e12dd2c71987c44918b56995f6f9232531b24a1a691c97261871babcedd634c69cedfe28ca8c54a2951a0c64a0959579c216b3b75c949dc8e0f05)))),
⟨(b 163
(b 107
(k 0xe32723b56a4e60edb14a29ab76389cbbca1c1db6910b713b0765881528cb186d95e880cfd6236507332be3650241d622bf076d8b5256212d28d27241d02c30fabd2944fdb250e0eb117e95b6d2238c83b6c61b65072510799973325c628b25267396c8b51b3252d650d5f92c1db69f1396c83988d3c8832a25748b657a0f67d3643d93563c1db6bb29a092da51a4d586c765858987a2c95b2fb)
(b 111
(k 0x162d326a2df62be935659450bd47cd5773914e235962fea50a6dfe0ebb29cc2294a7142cb276db4489c8cc2acd30730d3a26b074ed632526258aca2ec9fccc9cc6dde275b126264562cb9d96b0135e5072eb796b506fe396be41cb291d83a7c90aacc3348710bb41b8d7a2ec4899623d77076d88f215631f)
(b 99
(k 0x106bd11a495065dc7c267354e9bb0d244dfc1f871528529dd329d262c77691d2245583da2d329d8087f107769b45290755a74294cb3ba18ab41c958a723b8f41d3e4ed56690b9c5889cd5da998fb4c2ed7a132c731e2ee9a2aaa149af63ed91a625480bb4bd276d30d24951d0e3015f97abb8f9071da712366d2f686296ed23743303014eb6c958c70d3a5a674d18f2524a597122ec3dc966b3911a98c053a264a6deca5af68d4494b24a8d26ac329b310fb303339ad563e2fe226cf4b2262677b4e883b4d1ba5854a463e8126a4d5f647e4a102938da344893738af44eb6e86cb)
(k 0xa8d3c92c744ce4ad318e2ab2c588bb6392b265a60e449a645dac596b90d22ec5d883aed3ad35893b0fab1236173014ca75b6eb1321f60e2e458c1c9d977431d627458cd60eed277016989fac4588aab4c4d5a769a18bb4d67307658b7172eb20f4316f3927627450ac60f2567a941a5764e41f44fbae72ed15f469397689cc6c99869928e5774305cd164a20b7d2ce8da44bb9cac4908afd164a1f4a7d34b594ba799763e3e731f6c8b11622c4de2c49aaeddec70aaa4e3e2ed62d96d92513e20d323fc048f8979c89992ac43e8a1cd5de495b2bb678b118769262ef1161dd325091f2872538858a2d2a9126a59d1a3be624e58614e4f5b3392ca1de6aefa1ba49c9390df352eb319d8f527223e873577aed96bd))))
(b 175
(b 107
(k 0x24448adc244ae15c8ed0cb5d34d0c9492ce53e15cb9d0ca3c943bce586d9139a291d92956cf10fb890f5ba1a9282ba44b241c91799f6cb0ee2456e648f33b53926e50e73251391685cdfe8a2e60e495f654e3a9f23a475e6475f6b76c9252442bd72435229cbcc54d8e49e72fb65a34a284fc7cfa245960fa2dd065715a11e832b87d469e44fae40c9439ca45b2bd14630c77add2259c89649392ab2567a9449e3e2ef02aa93950c9ca4f1f2925547e877b797f83d0e5b0f16ea6897b2943a2c76d61077121f0728b3986855b1c6c94327c2e2cf072ce41d3f910da4e5b3430cdac6390f2939d6b53e342a3a1964a19a187d564adb)
(b 111
(k 0x154aab2c4989d4294929a5948e53521c8c1de64e492a964d6aa59cbba6c1d968d17655431c226ce8d92aec5d9255ac93c7d22cb83b6c37933308bb14ed344a7229c58c53e4c65c1ece61aaa890c227727b194f24f6783a764a4cc5386a508c3388d344e3c1c9894750fc899753d676598414e711cdccb38711c869c3ca791db38d4d243d4244c1de6a5)
(k 0x50c32b6c224a7a75722fdb64b59e34c5cb6d9630c9fb2de6a51964951232c6599465a26865fc046fecb19e65da61db7f65a64b1876d96862c70f11db2d0de62758643d432ec37aa41dda69d658cb0f72567a9572204a58c740b648f89d07d4ec7d02d30a5bce62cf19ea5093a196b8f8af76b6d5b071af9a9da4741ca9686235b24742e66b251a65a4408999c54a5f92d0d962aacb2aa5f985b631c3785d23a4747abf272932c87d976aa4d5d231c595232518e55672fb272e94687dcd532cb26230e6a2eea2316bb8e89d063dcd977533629ee7412b47d40b4c4963a505262eda655492cd4d6c7596db8fad4528bb176cf32e8650c5ce66cb7984fb646789165954508f3078bf3cee632d0c24d426d955155899c596b513e7689149a163ebd)))
(b 167
(b 187
(k 0x14f23a5db4c488655db2c9897f83842b4c9cb1c63c3d22ad2a620f1d488cb5cb1454d9e25ac72a8bb3a62fd627732e932e229afd58b1e0e2fc63ab4b885692682ef1762cb7155682554aadbc5fd5c2c8bf29d7e4b07342d9629410d3658595fd4c628d32ca91659355d8bb11a8f49c1c9c9a624d7f1b0ee2057e204ab816bf49ab56adb1339a87118eb54893579913d18f52e62e6d3252cb398d9452bf2513ba795a8dd350f6c8713659e244256765ac6c2aab5b629c497029cb64274aa10d6a126fb42b1dc6bd)
(k 0x24b1d0fd8eb4c4ab2c8e91d678916394b87ab4c91b2162cf132679276ce0d2a1b35f05565cc666bd18e68cba34c8ec96b623b312670f56949263331964b63a43f4707648d911baa8cb98a546c9d3af8850afa64aacb18ecf98ccc8e9736589971ad57b4f2362b42ab1b92dcd7aa9892d7c16e8c63941a58c7ab927262c792dcc5e66a095adac48d9285dae35b0c70aa6558e2e62ad839312a77f23a46e2c55c5dd4d2580dcc5daf56a49c46935c5c74ab95f55f165145ee1d7641c8099fa2d4c126e77fa0cc4169a3568c7b9c958adb))
(b 155
(b 187
(k 0x123251771d2feeb09192ab424a91569258eb6424b4f4e89156b3c4695b25b0f14b638255cc6c96c745d92548c9d3acb0589dd639d8bb568b1ced5b0f592cc6362ec5a563a78b9588b156c961e5c45692db8aee3a5a4595633911a1c53a4b4c0ce42f96793927699dc9456da71d11e96c3d96314515771d0439ed6256c959ea50e224e7675849c956a1658a4e4a531c2c8d918f4d1456ca4ed62e3258eb151a0b15fce4b88bccd5771d18a176c7bc8b8b1e9a2c4af1fa1b562775f8bb28a9cafd27255694524b1d1965dcb449576ad15aaa9358e85925b692e34592b161edb)
(k 0x12526215455a7456a942967eeb92b4ca289107d4ca748ea964acf2761b64e49e1e24a691318da3a4e4a69a64e590d2a14eb2c4e8ad1929d698b9678ad9c8b57693927b5f2af1d43d9610f64b2c27e1e296b98eb4de615767a7b2115b4e8c9cb96b758c99a9991462959632ee75717169d1414a3369da61f251b2515a64b596294c5b24327173f2d30f92c75634f24e4ec8795b9391b9e91b8ed35962ec93cc67276898dfcb10adadc6cb7b2659ed614b5bab8c70c7adbad6231d8b3b2c62d623562c916b9cb16ce2b424d5ab1adc9e4adb))
(b 159
(k 0x2246db14535963ccdb9e93d3b47ad366f2718a9e8bb15352c041da89a597fc189d17eed7594d2837fa993b62cc5b615a265a6eb1a61b6cf569336497b0116264b2c59cc7d4db636f4632cbfbb464ecf4d5eb166f2d2924ddb234d9679c74b994914af5939272aeb1ad8ad18e185b2eb13220c429634cae5a655d9ea50cb2aaf399af69e2f4568cf2757b3311a1ec5d9844ccc4d958bac204b3af5b2c59b858cec6992d63a4eeb24e1b337b3b15b7251a65e8716d93718e1dc69984cadb1964697113ea0d4c2dd8ead6db146d8db0b919e05a62ed96a5133418cb1973f196e35d8d91b2bb0796cb146c9b6b156af65a5c42b45dde58a611968b28a15ac596b663a34c3292aa28db528d936d8b6714a2c5b25bc478b1b896faacb5b6ad0c56cb8e4b43)
(k 0x4ab2c9293d8dac4bd95f92d3c5aa1a485633724a7999e31c9091d63d6c92849e1b25adb4d622b69d3244ee4a46de6cf1679284b9259ec356262b657a4ec929255d92179a64938bd11af3908f38e8bd0c758d6ca3cee4ad92964955a49d1d24b2158b4e6e31c52e3a52c41b8cad69a944e6362b4928b2bb6731b12215d771d6c92d1b31d1b31b67af437846b1462925b8830c9e8ead6cac6865ed5b16b43302699670c518a3756d0ed72d2270d08db5848b64a29139aaee865945fadc96b4e031d26262c849e8a52734376849d0e031b15725b4756876b6636174a49216cab4b1a66b62f4ab8ada1aec50d9e9d18a263375685eac6cf0d9dc95b6eb)))))),
(b 116
(b 152
(k 0xb52962cb4ba4c54a6c7c2dad15a89d93ba6c9e1a6b4568b999d945c8ad93868ec63f4d5562b3722a45e7699852b945fe04a797f5726f3b97c442d5a216b51a79c513f650d15a8d13e8b18f95a32c41acdcf590a59b56a73c5e6e52c568b3588b573d66665745fd944df1a287a70b13ecdeb22ce9ab508d8b8579f5a2234de345a1418ad2cecb4993c74aa96a57e92163492924f11a7f9d85794d162e443a8c68acc5487d172e72123fad546525661a35953e8506524519175adf42c69309146af558a515952ad57e2a4548a93facc5a88b23a9ecb25)
(b 160
(k 0x1d456dacaca8ccb15a2b4a8b046bac61e494216ad3e9d495b7451916cb57cec9292b14646b7495c955e15eb965b9c9b933878549c5338ec545892b12b46abd72a72664ce562eb2f2a32b4ce864ac4af034f45c4de8b3b053c26560e32f14584cae9a14adda086994dec5fa5222c9bc364a47ca2cac9dca5bb6d2764ec34d06523743aae431a9e57515791f106536a32b2a247ebb372d61ceadc595728381958a0e0667452565166e25c4de3e5fae9ae35c4bcd75728a296af2b41d3e3ab5)
(b 172
(b 96
(k 0x3435ece49d621fda27d0c18795a23493ac4fb3b20aa70ea0fa8d58814d96b13f83eac5470715260439da56e2a5a24749fc5d72e72c658e0e5062e29e25e0e42cb1c1677692c62c458cee0f810d16b94f959a1a5c36da0eaa3116811124584694ca5accff4f28a5a69651f02606bb178e91d03bc0d749b94b9dd349d93b5352e1ed7f6952411269b4d064eb5)
(k 0x1476315a83afc83897306ba1fe9a4548aae51e4dca5c5c58c1d7e8516a2dcb616d566d4c096c0d365c094bb498219d0d38184ad5661356f6d2da2db09348712d82dad4a360d74fe2ad1e2d45a92b52d9c9bd0c348479f4b6b1658569a31514a584accdcc0d34ae83a5072e972dad57f272d21534b2ca605065b98159db43885b4191f60883305475d3f91e2ccacae48ab04598a5458b35188d4bad4518a34792eb1658acac4a909e52cfe2c4a19ad2f1514a2b291534b61143a8a535b44b14bad57f1d20e302c1a688b2fb75478c11812d8a74bac5962c45284558c541856254c1d7f0f))
(k 0x3448586ec2edb2921a4a465c36db2b2534305b8b165d265632e530f1455bae650c296e745504b6ad68f85b56cdc6b89f2d971578d79485d302d70b6ada0c2ca2961083bca8381a6cad6a83c9c5a86f29ea30a79acc14b868ad5676d3f98d2d327a699d12f4d0536568d5ab748385291253566b5a79fd5e52420cc49ad6b5d5353e1a5292534f07d4b85b4587d59d65971d))))
(b 156
(b 122
(k 0x11112b4091f4aa4e26e712cc939378ea543edcd7a4ad72b51ae4752a4a44de3b455cb9d07282972561729331ab3ac84beeb1da6841e665a64f1d0b393cae7a49c83a1a15f57434bfbd0be2d4b6abcfa5c90759e3455d5e50d677594b2c8e8a2c75ce1ac57d1441c056a4ae0eb727a5b9431672b5c8b54f5051813034597c444457243444703453ecad7aa7)
(b 98
(k 0x524b6ca465857c1c6aa9e7a2c4b6ec468dd6932b0fe41c4bd255e0b183cf5962f4b4cf453d95b32524e5255e2aeb514b076584fb4468abc57af54f3124e24f732f86b5b8b724e6fa685a99c5724f4d17283a4c9e84ae7ad533a9d3e67444d34a583193aae26468ad6924f468cae0e93049f3ab5689495e9279ea9d5e2b52f24e49d273716a1aeea5254e5b51f49cac3b8bd49c75b34527a2ac55d163e4f64e3642b53e3664e27e676528a566662be4f3d8e8d917aab03fa9d7a1436caf5074914e4ce933d19656c488cdb3659291355cd08bd559719ea9c9997393ad66301)
(k 0x98c9ccf15ebd11f5ea862f42c4da2a68650d7b11958d91636714d95d0c5acde4eb938c5256a2be3a29e4a1ceb729d1d149a196397c95276b8db2965ee8e19e86e729697cdcac9432bf3173a5e50c4cd2c98b9c41af66f1d2be20eb297854a9c73cc66f2509fa48b1ac89f6dc7c5e8b59bc9d730105ecbd7232c68c9ce309f89ae6625a497c045794eb9196e3928a2e944f9b453aa41ad3e57db4bd13199c9e570d)))
(b 152
(b 166
(k 0x2b415b8bacd2c2f597511b35d163270b3132b9acccc53e5e5c92f173333bd547193d5984726f5116b3ecf4775c85b172b326f57524b55793706e99d947296d1375d96d93d957d3b84fb94cf151b65789ed1cceb55f8cf2fc5d858849da66fa95f959599ddb3451452ab2f17337a88cb15a27d73370e75ccceca3444cd4abad6416a9f9b91568d147862aa2cc57e871c6265722933d5986bcf4a49492dacd5e5a443d95b25645ad945145cd668652c6758b657f2511e439316d9171068b14b988af15f4599b9c6667b150a6e34b6d95c8a2a0caba2b3d6e8b92925b6d45c93173cf56624452dcc98d5cc08a5514d71514348b657eb7)
(k 0xb50b39e8d7a2c9c569559da1e29e2e1a25154f2f8691f11f5ca9d6517e47c8fafdcb45303558acdc7287715f5f9155cd142e57aa728a2e6ab3b28b338f8a2a9c5a68aaf15e2e67b131722957e2e6aae597c445b85f514a5adefa5f4d2c7d0e47eaa1662d72aa722e57e3f455555e0ceb951428d490d7155c8b92fe8a2e452ebc33d725f53df45c82fa8d2f0b35cd1e8a2f5570feb353abc5389dc5fc22fc41d242ff0aa71a315d28ac9f45b8a8e154f491755fc56fa870917385394438a7e6728f6713b529c7c1cdd7355898b51478986b8aadc338e70ef155b85f57ae421d5eb328e47eae34b7528a738aafdb7312622ff02366d24c46cd64aaceca386c9ce7619d6b0d10a564a38ac9d52a5aced3219d7b1f5c90f21eaf057cc62e57e3eb91b257acc589695e917b29475aafdb725))
(b 160
(k 0xcb35c595b23664ab92828e898abd412ae56515ba852ccecb1d0d99e899d963b694352e44c6dda4acd045293342b946c93b489ca24d6aaf2622ba9742d33b28910af4d14d4b9acbb24d6a25c936c9ab56cc5ab44baf4568ad98c2c57db66066f1f16256d4a19d73338ac768a07fb4ad42d55eb934a2f457ad6d2db2d34192afc8e91d3b8992821cc9599e3b455f8992e49b9dc958b9173371a8d7ab895256b973831cdc9b81aced72675ad155edd1ba2fdc628ca8ad68a55486ccc287c5338bd57d1499929ae88bd9533a8905082cad7b7b2ca2be6f5f2e62ff0595d468b415c955172931ced525e1a682bd17e15abf25ebd55c5ccece2546826cabe26a7)
(k 0x4ac538d12eaa7a8acc29e1a25c2b29158da63abf25645e7a2bd7e45ca192753c5427e570d5c84b9ac5a9141f9b19e88f3384a88d2e1ad6eb129ad12be1a71625d62a195f68840cdc67172b7a688117a5669249d6a971277299d2651c9ea445ca7a675dace3b4514e17d664dc579699bc345788d282db12eaf1262f52f1da2acdb24c4589458a8bda18b129ca2922d9133276a58693b49e16b557cdca288f21abd43d6222abd9882d697072962f74b1515f83d745aa1f69a1b6c2b999a19064df1a0b5a5a94b115b43718570568cd4b43998a52ce0d6b1a38b1ace04af858abed659d6a14eb3072da2dc56a1efaa685b0b60b69111e04589c5a18b5689ad2f1517a122975889768b668a2bb5914a257652287d6883ecad62b513212297589a2d9b4c757f25)))))⟩⟩⟩,
⟨⟨(b 131
(b 154
(k 0x4c441e4a41e3693d14488bd8d93d20eaf4448f92b74618c3ae92547913578ad24e1ee76b588b4cb1a7624f4b0b1578b15dcee4a5ecbf94511f0358d2c2ee9a2c7273b9bc64ac9270b19b8b1b5a344deae2edb20f6bb61ab45ab5ea6534468955eb64ae83dab64ec3ad88d8393d27aaea1c5e8a325da42c57aaf15a5aeba2c4aedae7ac334e7723)
(b 160
(k 0x28614b539b9639388cbfc6bdd493e2c1c66225af141a9676d312d8788f9d8a544857a3dae4edfeb915a4b5061254bd549bab5a63fdbac307d6b88f0dd45a945ab5e864a5febd)
(b 172
(k 0x4345895bd18b921abb9dd1c318b514b8cd1d7658c2e93b3ea858611f195ea5c839074ed6a16b4b0e33b133032062333ba3ab57620f632b4a7c3ca19633b5c823d17435ea9456923478a291991abc96a3d72276a5698b50bf3d28291cb438abc40d162c61e276b183a3d76d713ba09861af0715f8c96b47cee46276af246bb276bd8689d8bb529c5a6ff15a2e44fab49d93ba2b662a59c0da99a5cdc2ed322ed5b3b8694b1b3670b97fa645dab61e848a5d5cb1b549d963a58c0b657a6bd0e361b4c313b868c36f9fc5cb54972bc50d32b511a2948d276b150e0613f415aaee0eb3)
(k 0x2ea2b663430a51666852f07a1c8c968b38d89dcc46bd0caf146b391ae49b93b0ad9dd0ca393f9dcc6262274794869cc63650e4ebb21a36636bd252236bba88aecec9eb0c619479dc6c5cc3c3bc56461dc9dc6c568a396b3b5dc4e5a294a48b59d95196aec8aaf4969133bb0e32f9))))
(b 119
(b 187
(k 0x11345487cb4579155ab4c57a5a47d6ab327aaa91f578bb0be1ae9a1ad5e41df7690be2d6d2b323f4509960a3dba454658b357d7cb1957cfd04608a318359838b35ada63247c83de423e8b0f9693b1079d894578a3609162149d895322bd6b632365ad345797665a5b0f699571462d55e465969ec1cb593dafced15179599072d91c9469887a92b94593b17b1f2d70f968b3246a50b1b4c8d88541c8d46b91260da686b28f91b060e34c41c8c568d3a9c7c6ccee34e77135abc4bc90f918ad16abb8c899226b524b1559be487ac626676504608915db748f8a393b4c93c056a8aa5b11)
(k 0x4c49396b5789965857a658222cb9c557a951760c331969014cd4cb1931b9929c592d24ea208b4b1a6f1446021c4c15e8c11838b93ad43052a5288fcc6a226458d4ca59e257e1a9524a44532a509529217b998b3a8b152ad55e3e4b9844b06d623c3eb0562952225898b8fad64e48c388ea11e794adac5991e2cc8ca3f061dd6ab111658cea3056b1f5ecec5a9190754c8755aabc919118caf6762f49d931c7ad4929255795980a663eff2762e53222cb9cb448a6446e224892d568a35c896c4469cc53275a997f14f88ae496af50a114bf9d4b99739dac54a232991723e57b3b7fc3c505269d93f29f632f22e6ce9f8b906e8d8fa4ebe4ecbed3e1e58c56d6c5cd3c5ad9c2d33bc696bb994925b3bad941a7ac64e1a4afabca7c3c59c9c569273bbc67a494acc8d510afced414692558c9e0b07))
(b 122
(k 0x1664554b251114a8c112b1115f055e87b0f6c117a49d831124e2ee7617b7b9bc14b6899e589324fa160c956b1f1199d9279e927163a5d0c9d8afaf8b36aa1e59e4ec92be52daa2c74ba194f2c7432ff4b87a964b072264ec57ad459af66e4ec82cdc5e8b943c47af677118f842b4e46ff)
(b 116
(k 0x1d4b1e2c5693b2e963c5db43d95d2f9258c98d5c93154696af2c6888f12e34b54e63012e63a4b9c16f651d5a1ed832715d3d8f1a98a4acd13568749ed834316647eda5ac98d2d1f9388d0a127ab448c7c8a8ad8fd2e86284938c09ee6ead0b5b58568ad5adad421c43da3450ab6873b1765c87ba18cb3064e80c7e224ec9d91f5adb49890b5116a32d119dc9e0adf2ba48e5a23ecb16b6d15a2cedaaf15b6088d2d6c72711a58e9652c78ced4a12f2356d0e4a32c4bdb4236c6af28a516d22be832782c1c929253696626572166bb568b12764b66248821d8d46bb09e05b45ddc36d2e4a1464b6068b7894b20e3ac0f4e58ae54b0f05acee2221f119b857cde3e5440ef5d83a6ef191907342b505ad6b6316a6d16b3b83d0c3e885156df5c8710fb491722e6770752c3e4aff)
(b 98
(b 155
(k 0x21f2d25a11ead91d0cac96a25a635095b2cf6b2b6c9aae2bdff3b2b61fd26296ad57c7ebe2b4648a5b1cfd1f6a86a8ff6fd2c5c8ffadcec2363e325634f8796b162cb1862c61b7111b6393858efab92548f8b1d2e9223576b51763fca7ac74b368d52ee1ea518628a93608f120657e8b7f5dab687252763568a5153b8f8af949452bf3b918afc8e4f05)
(b 147
(k 0x40489a1f291f282c8c48cbd9b8b51730198c7c8fa0b1910d848af27ebd2bf2317b0d9d8c115f6d18f38af63e2e4618e2bd146a50b952a661f25)
(k 0x1191cd5c9311544c9c5caf42ed5fab9254988aa264e4557a80d2c44d5a98852ea3151425ec65f22341c97727922ad2374b0979189695e32bd92d0c5ce5aa986d091928ad61954c1945aa87f7892382a2a304fa955e87f0e28a9254c95f969b2a129e2632dadc9c6084ca84da126c156d0c47937155a2c95b21f447ba40ccfaf996af496c05be52ca6d5443cb44c6e62ee860fe715ecdc5097a17b4f202bb988c0af40f577532b686f115e3c68a2be3237c65dd42f5bf490eebb96be4748f928b5531865cc6ea32d770528a63e3231ebd50e921e2ad5dc956b1f29e64892b0c23cce6517a12ebd17181aeccaada18bd091648aad14adcb63e2e458ecebd2b6872519632d3250e2a1fd86f96f881aec5d861968b98ad0c15b2596ac42872d92b554b0f)))
(k 0x10d2243064f6b20a4961a80d2c8c84f56896cde9622d7b432862865a91931808f129652e0b1920b231e227d83015a9195ec7c50e5a4649916244e872d4554a2ed970f2a29e9232fe5fcb5a1b0491b2c50e3252d5a247439d94f2474387a964a4f43564b1982c1c518bd146af41cafc7c61c3e4a16abb41451bc45e8af9d88316b3ba190759e1f259182bd262f7133b2770f0bd92ba49dc461a4a48fcc602ff)))))),
⟨(b 146
(b 105
(k 0x5ac2ac64a7e4f3b10e55d571f16b938d311faaaacea2b57a31b3b0aa648ab3eccd1f2ed6c919559d8bd115c8ae67d14798c4e6630c9d8d3af9549d8c32b6a7af9f4b194d988cdb6c4e3e811021750a26b3b9896b918ad2e67d2b6c9938812aa44c2f8b2725ae6a55676556627510e28cfa5d26a216be64d6e3e9318667eb622b3b2a869c7c69ceebe3fc5ada7330ba316be177371f38e3173676cecfa2627517b330a3448c5468ad26ced932535e205b228c2155a871522349a44d5ac3638a90fec7126204fea32ac9f6687d07366a057e27c6394631d5a22a654f9fda647c8f9745f8d363ab4cb89d97b8aa2d023651a9f26a2162aab6295b07d568ad7f9459da1e5acaa82dabe2d5b8fa044087d56af54f37)
(b 103
(k 0xc52aad915a4d93b1b35b2e91f408c7b166e4ee4a7b1324946cc8c4cd8d8e23c48a158a3646cce55a97102264bee3c4ce6eb63cb8f9b82feb7330acb0ebaa2cde3a31c6c974a19525acf22a4bb37938ad266c513393b1c45d944ded631e66c32ce2455b3b92bfcb696da18a715a2b5037f999153fcc515aa79b96d0818fab67713)
(b 111
(k 0x29c91a4c45c949294e4ec929755a8909226ea64295a1ec4dafcad4982195b4dc9cba1331f15a2b72f3b92ce4568adb6a665b63f13)
(b 107
(k 0x5a85112691fe3fd265d11342939838858a889a14c0c95169f167928b3c94459f6764943f87fa9a058654c4097436ba59a22459e4b558a9352721ee4a1662b3b1121f6731f2468fd1e0e2249b91f92b0c55c2e9f6b71528e51e3f0742aac8f849bd834c7d0a54ca1dec54d39938ce87d4fd564b3b1379c93589c7cbaa90858f891ad93b9289124f3710b25469390f651e0f2320e1b50b2510a2152f1f44d02a72b24c58e44e8625d9a277373c893448872f6ff44c439557589daacfa890d94389f3eaa41b536cd2e93750c9d87d2e9eca39d6891479285d99bfc5b6865fe668f850e6b1f9dc4d02ad)
(k 0x48c48c4c51f1e5ed0f26f1f1378fced2e5ec9bc3c9b97392cedfe1d48d1359d8756688153c7e26a924621d220bf2311a5512349a46aa2449912569a47554b92724a1764e11b272cda49391ad3286494b5cdcbb337f898a3f6d2229989398cee26ad21e1f53212f0f4691f0faff4e8712668f84ec8c63c7f228113a48e1e44e3e93085878994e889b1d1b3733631e77255494313d76d1caf893277254691f286eb40a248e88ecdd1a4093b1a68d92bfc9d8b9cc49893143cec91b65031356b0c3e9239c8757f842c7e261ec9287593bfc3ec4d2251d3a54c2e913472f60a369cecbaff0ea102751b25d8fc4d5224c4393d6c8ab69bfd390939dc4c929439988ebfe8e4c498cee269ca055abf)))))
(b 131
(k 0x1392ec7fafc63e8ea98754282c8c7adbfd329d13229ef6699132b6ff61a34388c74288abfd330f28644c768439537cc75335710e4ce22494a3c8ddad90a31334ccdc9bc45feadc55076393726e8d2dc90aeda636410f15638cba4db217502ff5f9435aca9a1c5661a4ce7311102a32b247686bf2d244d8e2fe8a1ed1391bb586ad1272a721538cdc844398b4088aafcbb3311a55c8adcd024e88d11a8531e5dada1f3749dfec50e215a6789cafc4ccdd8eff8a891b1c13337869391694ccdd8e10ca2aad7eff6c84dc14638a314649b38a711aa926e795690d223394cbfd86bd242486ae45d4e4862a48c8922f13415dac9)
(b 116
(k 0x81262c524e2b50f4524e44e6615b5f9dc445596da88b7352c7a089b989452c3214c5871f23e1c43e8cb4eb358656d5a26281608c15ba8c6095b20f175589dc4d6ec914e5b861d759a2dc8ab2c8f9248fa655245431e267f242a7568a315a4c5467f28a4ca9d8337)
(b 142
(k 0x668cd29aff4866ec728a53c91b658e3fc9b9ac65c7c65a8d9a9b1161e49d9d54e20c2f8b790a6c90c0460a42a766890c7c90a9c45d82cd2664063e4d47dd56433b24699c558ec9)
(b 144
(k 0x1131da56a6c3a95a5193926ea755b244b937899363261ac326611eabaa90d619450ba26d5a8bc85331456c85166a81538c7db6731f898cd8eb149b8bd998a34d8bd056a56433b24215a546db772f63e9b898c3c7ca391f4b91f60d04ac8c1aecdc8e89ec5ed31326e23f37b4c850d61861c5d2522492913392ae4de2e26666c1179202939da3a5a66f2130230e3e17453d4cad9d91799c4d92c7)
(k 0x13913356c4d0929b1d26e365222a498ab6261f43e88ec3c9ba758a474a0c955a8161afc1652e4f6464459a56492bfd7e5145687d7f95365afc9995717b33ae9532bac191b1e6e2fc56b1c9d93b5f83aa9cbfc558f411365b48912353b058f5513f05186cb648a29232bb3156b0c9d8bac923e29d0e26b1f5491523e22cb8cee628726cae95d9db0d5a47c8aced92c711a54d9230e764ee622b4c5b2666326462da953246095ac38fb362636461c8c334acb65263fd86bf0c3999118f8c328369928b5d8c6693761d664615acd98b1e12ed)))))),
(b 146
(b 157
(k 0x5bca49e78329b8f212546223ce6b5315327b4dc7dac6557e84884c9db252437b0dea444bca7c57ab49a89388ba5c35917e4d64a4945089f46cd5a62ae5a68f1112651cbf3570c34626b25061e5ec878ab935bd97cb3c32b25378b73c78e1a8436543c51a626dc2afa38d309f9eb64698ad2e65f70abed745)
(b 137
(k 0x43449d7f191661b68a4f58513b5515f454961a4d457d1e3ef115e34cbe31cda518a714ed32b2a31a62dddf35c19552d335a98852bc6d2a2c1a3c44b9951d99031ea2cc3fafc40abda759cd95916e2eda78914969d34a28b742d845bda725a3859d34968f1accd434d3a2353e93c643053e1a78d57d16d71d)
(k 0x3a4a28acc35c2385d21b62216643f36e923b6b22260ca2e6dd223b59b591c2771e21e51e3ae9aca0646460c76d69f14574cb69ac52fe5376626b7f1298eaec5eb1421b5bc982cc86ae4d494a8e9e9dc78e126ae90ea0b2d30ea414ee4c81a6ac5c18a71c25ddfc52dc25bf269d25a3871da2b168e16abf21a434f62125f57b84f12062b42b5029da79472be8b1db5c944869e4d474a9eb24844b4ff4f074cd5c21bda7594e82aea774d656a424a6b852117b4d8a923a5c6f7c31c274ecd3a64c4b7877b42d3e8e1c23853b8f5042a6db4748429e22445c359cd8d925ae90afe2bc4abb850926a385cf09fc6b278fa6c9c9a853b4dd242424f1b3570d66d71f)))
(b 136
(b 153
(k 0x4cccb2a249e425fe82f9035a9ea29686da292720b2d06f5dd164208da6d4459d163af31a63ccafa2dac7a921b4a664765a49c59c768b25326506c6a9ce45158a49cbda9c57d15e615eb331ce10afb59afadc9e4b0d)
(b 104
(k 0x3ccacc74b5c7c158a76cf1a4443ac768a0af79c76b23861b4724e48c2bde7458e8516b2f3889092d65ad67458f9090a762cbccb3ce1a5b24a18a9b1269912d92a4e1ce8a0eb811e76baca763a24e2221425ce6bd13a932aec7869b45d8a7748cb848c099323c9424d97595163a1c49a97c148d9c74af2c8af348c34f8f853cbc63c961ab5)
(b 69
(k 0x7526b1f069b2eb20ff2590862cd6224845164a2be9a7f28b358fa1a9d2ae24b8917643566cb4e927629b4436724d64a21b2513af9bf87d0d27524f3362857c4486df4ac86188cd5e78317d7996fa2a1a47dc32af9360e9e474a5ecc5bf3a286af9310b73accbc998f993a424769e25de64261b5318e496462beb24954d25b6593879d968a515238294518b27848c715f936cc5069e4e6df2713e106b357d163e0f7391c3253ce1b6b)
(k 0x29e4953b8f29e1e842d3cff9b1b2928e19996f3564b702772df25a78b3167aba2d1ca78f3a296f283273ddac5d8bb6189abcd454d857bce1a4d65a30cbb698ef97c57be58e1d4508f9a7e4c578d353afa1de6af313a4e5762843ba75f23e6ae2758a31c4eecc99993a7ad63f8f18a7998fabd4c1e7599c95728359868f316b6fa2cbc831124a32cb4c956b0a965d5c63cbc4b6d61a69da3bce3a28f518892f2d65b13e2a5661ff02b6d1c548af56b963e6ac4e89d8fe3c62d4c8f9411a71f4178a3d52357dae4e474a08e192879c778b470f362cd45391d59b9447db22f5776b1764d5664bc4fc7dcaafa289b14579acc70b1ca8b4c79a4705093ce58b0920a31e8311ac97b097629965b24e29d7a2cd26709b4969459790965b961a6b))))
(b 142
(k 0x31c90a6a11e32cb0bed918ee1083aa890b054e247037a9210a8cd6225f14251d3af50deb36392104d2427d4cbcc8c9519aaed96564671163d6b290a0cac946ad70abc4297e14f1124abf63853cb5190a38ccd59649465c3c659e457afdeac329e29c48606af7a8c515aaf7082d6c29b2424b48fd14d6a76c87525a49e32e965a22e5)
(b 140
(k 0xaf25ee50791a70391c149a8c0abeb25ac65d3e5e51c4ee3c93dacc0a6a5668eaf06ec39289d13a4d6d6b3161b5aac9a885a389317acbb5abc2d89d5fb0de71d14234e1225c84a749a8dd864955e126e12d6cb18f092d64168ad3394d70b)
(k 0x12717ec50935589f598935f9f43152e53c85c256e17c62a5d7e24a7f1d33565b0c4f8b565b941427b9393526a831462871e416d72762850d2c55935508749ad6b2765885c9d76d3232465964b4a3c65b217a6066b1113a2f57e1468165ba586444b8db43dc745163a5b40d5e5642ee2230451a6488a74ee44438ba50b353662041e4ee9dc189da990bb5c9c938a30e335828a31054dcd622af1b309bb4e4d73ac91113abf2b2a3cd836a3460a145f9cf189b79b1bdf0ca7e4cb22439b4ccb381bbdecd029da392929e5c79f2d05b4530223e8115ecbaccd6d61b4b593462a144d7861368e9d81c75a6f3)))))⟩⟩,
⟨(b 147
(b 103
(k 0xbd9342c683a796459851d3ef62fc1669e83b198a8528e51c9a4d441cac94c9ef653ec6811263854627c5aa0d7e7d146b5963135418ef26dec599194f9467da799f1ab37e7d03d9ca2939307273ed3e5679)
(k 0x252cb2144f57e2ada624d96b51ea32da62144296421ef842b4f2e1972910ad3a7aa4348af07abf5298226a53e8e32cbf93ad6d632c69a8c5597e12745ca596b5a59f45a8bf529112ce5484142ad4a79df92a949a30469d3d533e849964f32b28a575024a4c3e2ec630e2be59c9987b1944813275ba38cb1977f1562ad7e511a72295def9451963867a21acb9aafc1359729bf9669617e5ee8b671415fefc1e78602e8e599596f1c25be4aa31a7112df45042b4c9a1c381a2945909351c345938a2a0ca2b4e537b09a05c3cc9f8654420d16f6185c309a79c9cac708d3928d39a85f5c2bf5197122e524d457a7c5fa4ce1a2d2e9e9d))
(b 107
(k 0x4e44e493530a328a142d9561e9271ea694adac2169a939232fe4d47a4d4b34da991b24e3d2621667353ad8a3cd4a3c746589f8ecdc255821a66f27b5a342c95f2896b1977bb39338d8476d6612be1978b5790a51a39631afa3e2c5175f5b38f6b1a6144f239939350b25763b4d1a7151a61666a7c9278adec4a8cb57a4e27c65c663b6b9ba74428428cb4e8857195f4a9445ff3669a39a710b7b12a12a51e3dae4e454d9eac13aafa688534e6ca697f3cdae6ebd)
(b 87
(b 172
(k 0xf48128a5d7862bf266ed2b474cc6994fb79390fe57c9c3f94751d757e57493b4c93f0c9c9db939f62241e8a214a2d7e675b20e2f4a7c1ca399fa794fed9f4b3ccd7e0c2d3197070c170847ed9f4a3ccd466bcafd9ca3a044bd3d2b6b33e2094fe194f28adb934b5c9e0e1355fce41e69f27c996b216672b3761e76e4a428939c38a3afe9fbe30f5f1c24cebe9ae9cc2daece2bf9313eb590dc9944adcae9e14432d7e578a3709342dabf7d861e268abd26a2bcfe3854641e52186bd186afa2d7eff4b)
(k 0x1dc2ccbe949e4b49a7110fe232e9498fb59afc4a8bf5a9465c477ca463a4e7089f2b6e99aafc1f5c2a30fa4d6b71165ce431d960eec7aa8bf26257652fb17f214454e2cca70eef114e59b2e6a2bca3266bf708b3146bb1662fd6ae911318e31d673765bee32186f123a2ede2bf0bd53b645fb868af91a64a8a4c9c4fcd4b4b84476664764e27e6b611ea29b27998e90becb4766a3867b8b5f861bd442b4c5ad7e2ffbee1a292114e23ac132d7ee109563bec8e91d7d8c317ecb99bd4515c2d39b93526abf384a716329f5b93b4e2315))
(k 0x4d12ba68e122a9342a344292b5282ed2753166186a353a151a26cb50afa59f4658cb147255b8cb1974b5a9515da345a8bf1534f3a5f2146a95d8a5cd64b2b0bb348a31460f17b538f45d9550215465ad4fa2bcf2bd26dfc518bf1c47c8bf659f44b85fbe449b2cfa4d5a97b0823515e650f55d8af659e435927658bb26ecb5a9f432d6a3844db2d461171519632c4aa325d022bc7c90d65a8cf24d5e87daec32d3e1fd7645469b2cf935cdc5d9f22327d34cb365a8c698bd6588b70b8d1a2ec5d1f4728b74985ec954e1b3391eb255d9352b6b)))),
⟨(b 153
(k 0x1250c37c8cb10f33be4c37f1a649c59de39337f7f928830e1928f49384ca16ff3324f1b7ca7492a3a7a93313b257892d46cad28a837cb1424d3a13b353d58649c91c759629cc324ebf23acb74894c744c9b493a5c8b0ee4ca743dabc2887d34a15a6f3)
(b 146
(k 0x237571c255c93d3f1e5fc70d3e8e4748529f278da7429dd24355a4463654d4120e1b7363a6a627ca9ba77e2113ead02db4dd20e5c31ba688d9b64ac513a59e4a66c3fa7e9e1fcc37a84fa14a88dfd16aea38a7a7b4e2217f4f2422fe3ad37890d1a78524a26abf869cc698c11e89da7d64ad0609947a3e8af56842abc5b9869e9f70bfc5064e194249f5a630ca0b942857ee930a1fc579f53e54d6ad31e851b4d5b0b1a62fc7a860c45a65b13a749fc495a6a393853c4442d3ed317ef12de6a092bc566bf33616c9e30d8251d1630cc7a7c61d64fe4d49aafc2bc4546d38e85b0fec309d146858e8a388b4d5ef3)
(b 90
(k 0x85216556233510a216232713e11e22cb945aa91917e2fc2b114d9459489d264969a50b1d25a11c8c92d92c757e2177b5444f896cdeb2a2c744f88dafe4a11d964de221a6a72769ba414592c75d216e46e33276591908ebf70be442d6e2de2249c96ba496c4485c257e06974888a6c88d4e172713588bcda6ef)
(k 0xa7bd50921af120a5163a1371d78b4c6993565859b4dea23ae17c91d28a4d63ad379cdc4d8cb186f3748e9729c212d4189b20b0c61a9de220c62ba460835d1e4e4282d88520a5b4d87761b066a57bcda64d44fc2c9ab14ac92d25b8f9abcc858c17995622d6e39474cb5966b77c44788a2c75d24d47483d49bc4b61023cf16f139896ba4fe3e4699c2f110a20deb1d424408771ce3a709c51f2535e71d18b40c9cb7471260dc699d25bac849bd41263f798dd3e0de5a0e2c324af13a4e7351363ccee204e60eef141873499b434eb2239fd3a42c79b4c4dbbcb689b93824de727ac91d127119abc46194b2965166b1d79836c9c8ed653578ba52e30cf913528e9379906f1578b31a6ef14e3fd2665bc46991d78ba474be56abf)))),
(b 120
(k 0x6eadc4bb1c6386eb0449a5a47e46d75ba6c428bd568a1c445ec7dae4dc5ecb456841ab5c6779193915a5150e414a2d0dc72d4785b9278fcb44b8870b543c75af4525a35e3ae33b53623e9124e49e6e47e3a87aa4bd23ab56e871cb496dd4919599692390d54468e35a8994e88756cdc9e89ec8e822053796bb58ec3)
(b 132
(k 0xa71573b17abb276cd25a264a3899a1cb566515172cf2748c528ad93cb576eb14a4b491a5a9b25aa75b84fca453d152314a4cd6e3057b2d59b249692d5993d2672d558c15e9232472d093b5e2a0b38ad6e5aab28e16f433fe5abd75b1c4dc9ab349abaeba2a75b3364e4d452b3452bad4e4144168a2b4ee1dd06eb14549dd73d918ff0ee0fabd53b8c419332954eeb969354f52310a1de8629dd65257a2f64f2d599151f7352673d137a7abb232464ef025fc60cdeb2234b759cb58ec3)
(b 144
(k 0x27c99a948f91fa18812b74528b179a955649212423063f359b84d1456bd064ec316e11f59add2229c4b54eab0998f92e19b554b5664dc24eab3b90add922671109aa5e3f1d2ae99b24908c959cdc57daeaa93318ab7279464cd92243a19bcb586c7)
(k 0x649ac75accbece4649fe1379aa96768fcb42566e4b63e4dc9692d9dcd49dc5592c726a3fe3a4ddd6dd0cda29454e51e25ad712d7fb0cc927321638b528e9116aeb13223d826b847cdd4ac36e85b1359090f60cdc4ce4e5ebac9094a4857ac928a21f45267376484fc9d217594328a4e5565bbac1afa5a2a965acf30212f8126f599695d909331af2726f217582f63ee31c72164b1d4f110a516aeb5b94728e9494716ed7889c73b4cc5b8cd48c745397a4c49dc851d23e132d79dcb56ec9252b284e653439685f4d69914794a954eeb67847d6a9726c96af44ee6a4ee425eb258f01))))⟩⟩⟩⟩

private theorem closedAll :
    ClosedState 279 (0x600002000a0000000000000000000000000000, 0x40000000000000000000000000000000028ca188400000000000000000000000000000) ∧
    ClosedState 279 (0x60001200400000000000000000000000000000, 0x40000000000000000000000000000800028ca100000000000000000000000000000000) ∧
    ClosedState 279 (0x260000200000004000000000000000000000000, 0x40000000000000000000000000000000028ca108420000000000000000000000000000) ∧
    ClosedState 279 (0x60000200400000000000000000000000000000, 0x4000000000000000000000000000000007cfb100000000000000000000000000000000) ∧
    ClosedState 279 (0x2060000208000000000000000000000000000000, 0x40000000000000000000000000000000028ca182480000000000000000000000000000) :=
⟨(b 163
(b 141
worker3.2.2.1
(b 136
worker2.1.2.2.1
worker1.2.1.2.1))
(b 175
(b 141
worker0.2.1.2.1
(b 161
worker0.2.2.2.2
(b 91
worker3.2.2.2.1
(b 181
worker3.2.1.2.2
worker0.1.2.2.1))))
(b 159
worker1.2.2.2.1
(b 179
worker1.1.1.2
(b 155
worker1.2.2.2.2
(b 167
(b 181
(b 207
worker0.2.2.2.1
worker1.1.2.1)
(b 157
worker2.2.2.2.1
worker2.1.1.1))
worker2.2.1.2.2)))))),
(b 127
(b 116
worker1.2.1.1
(b 110
worker1.2.2.1
worker3.1.1.1))
(b 175
(b 131
worker2.1.2.2.2
worker0.1.1.1)
(b 157
(b 119
worker0.2.1.2.2
worker0.1.2.1)
(b 121
worker3.2.1.1
(b 181
worker2.2.1.1
worker3.1.2.1))))),
(b 127
(b 136
worker1.1.1.1
worker0.1.1.2.1)
(b 142
worker0.2.1.1
(b 136
(b 115
worker2.1.1.2.2
worker3.1.2.2.1)
worker0.1.1.2.2))),
(b 141
(b 163
worker1.1.2.2.2
(b 175
worker1.1.2.2.1
(b 160
worker1.2.1.2.2
worker3.1.1.2)))
(b 131
(b 157
worker2.2.2.1
worker2.1.2.1)
worker3.1.2.2.2)),
(b 124
worker3.2.1.2.1
(b 130
worker2.2.1.2.1
(b 112
worker0.1.2.2.2
(b 142
worker3.2.2.2.2
(b 106
(b 144
worker0.2.2.1
worker2.1.1.2.1)
worker2.2.2.2.2)))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3.result
