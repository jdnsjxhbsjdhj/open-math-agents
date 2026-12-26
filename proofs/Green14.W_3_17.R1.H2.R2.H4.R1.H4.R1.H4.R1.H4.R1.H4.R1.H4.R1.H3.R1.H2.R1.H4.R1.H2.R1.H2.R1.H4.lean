import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4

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

private def cellTable : Nat := 0x10c854220d0481401fefe7ebf1f6fa7c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad55aa952a853a9546a14fa793a9c4da652e9549a491a8943a1506813f9f8fa7c3d9e4ee763a9cce471381bcdc6d361acd26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a2411084401f0f074381a0c8602c14090401c0c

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
private theorem worker0 : ((((ClosedState 279 (0x2000040110100040000000000000000000000000000, 0x40000000000000000000040504044404144c0000000000000000000000000000000000) ∧
ClosedState 279 (0x10000000040110100000040000000000000000000000000, 0x40000000000000000000040404004404144c0000040000000000000000000000000000)) ∧
(ClosedState 279 (0x40040110100000000000000000000000000000000, 0x40000000000000000000000000024084104c0210840000000000000000000000000000) ∧
ClosedState 279 (0x40040110100040000000000000000000000000000, 0x40000000000000000000000804824004104c0010000000000000000000000000000000))) ∧
((ClosedState 279 (0x400800040110300000000000000000000000000000000, 0x40000000000000000000000000004404304c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40040110300000100000000000000000000000000, 0x40000000000000000000000000024084104c0010040000000000000000000000000000)) ∧
(ClosedState 279 (0x1010000000040110100000000000000000000000000000000, 0x40000000000000000000000044004404104c0000010040100400000000000000000000) ∧
(ClosedState 279 (0x400800060110100000000000000000000000000000000, 0x40000000000000000000000000004404104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x80100000040110100000000000000000000000000000000, 0x40000000000000000000000104c74c24104c0000000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x4002040110100000000000000000000000000000000, 0x40000000000000000000000104024404104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40002000040110100000000000000000000000000000000, 0x40000000000000000000000104044404104c0000010000000400000000000000000000)) ∧
(ClosedState 279 (0x400000040130100000000000000000000000000000000, 0x4000000000000000000000000000c404184c0000010000000000000000000000000000) ∧
ClosedState 279 (0x2040110100000000000000000000000000000000, 0x40000000000000000000000115074404104c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x1002000000040110100000000000000000000000000000000, 0x40000000000000000004000944824c24104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x10000000044110100000040000000000000000000000000, 0x40000000000000000000000004004404104c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x40002000040110100010000000000000000000000000000, 0x40000000000000000000000104044404104c0000000000000000000000000000000000) ∧
(ClosedState 279 (0x14000000040110100000000000000000000000000000000, 0x40000000000000000000000004004404104c0000010040100400000000000000000000) ∧
ClosedState 279 (0x10000000040110100001000100000000000000000000000, 0x40000000000000000000000004004404104c0000010040000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 182
(b 226
(b 167
(b 107
(k 0x9ca8f274842fe4e8792a979d6494dc639a24996275893d449310f3cd1db7350e55898e75906499c624f474f5450b9d1f1686ce5b65f)
(k 0x14b4755d2f1213392e5197a162d725da20f3216cd55270e59cabaa8a8aab9293257143e4f0d))
(b 153
(b 107
(k 0x18b43420b39c5b1ce30e398a3a92a1a514bc34a1e4149535d3259897c1d05494faa5139719e686a3a6ba1f37)
(b 102
(k 0x1168f36cf32547f414474be4793e86b5cff019d73313e90a3fa0212b314353d45952c7)
(k 0x5e88ea1a9ca04d1495ae499ea4f9fe0f54592f314e52563a6c4360a0c339639ea92819d727d214499ea8b434a3719aabf)))
(b 174
(k 0x53686aab7c7a9f287a5e5690f49d3152bcd05)
(k 0x6055d3e4df28f395153725ea3a6e9ca4a86bd44a61a2baf351d314e4712f8fa0eb185c699106759f4850d230a547145d5c24f574868e14b4d4a61e1be7fd1c8f35d39065569c70f1f5d6a9))))
(b 242
(b 190
(k 0x6bc3d2737cf9193114dc4de72a39027c8ad2dc71afc959f871d8cc70ad7198f474347198e54cfe1ee5038d5a552961e5faf693aee9ba1a4e4454c9404ab612fd113967ef7)
(b 94
(b 208
(k 0x30cd755c939eb1104da5d052b58e19c8b2b5ae8ab944b9ae939be272db1e58e619b2f7)
(k 0x98b961f57444f74d5375cc1c68b3566218ee54e66b3f040b967293ab6ab8475397ba92aba235111d4d95a59b967f7741c11180a2d315551d7993f55cb3405cb5f))
(b 82
(b 208
(k 0x619c66bbac7112928d5c6110287aaea915f939eb1117a6b97226cb92958e6a87f9c7314555ae521e9f89cb8d455851d4dd5af7)
(b 220
(k 0x1be9755d1d35cff11d79aa42032735c9779c44bba0e10d5ea5cc72b67e7aa2ae5)
(k 0x10f071b9682aca0aa69ee9b9aa38cc7444f75366b3f252aba3a8389ce1cf74454d273279ba0a29b27474b723ae54c472c167f77)))
(b 70
(b 208
(k 0x2942958e569026b97ae52bc5510a388f22abdc1161b214a23886122d0257a6c15aeb3de1e26c835f9ea18ee53fcf32e45298ed737d16a9)
(k 0x4463b3f55d274e42babfadb2e4e45053d94ab29cc3d01abb1ebb89ab9557404f74454d3267e1ef3f43d5713587b94719be0c4fd52aba02204c2229935f))
k0))))
(b 218
(b 102
(b 94
(k 0x4c49901f1e992818a637ab4728239caad4c9e463936819ae11198b1dca8b)
(b 70
(k 0xc725c312fd551fc38d7e879ae649ee6726a5b962793541c6f55f8f5639b26aa2c264bf7b88322c9972952ad)
(k 0x72a5c7f23cc73dc17dee729aa24ab4445c66f98e6b9fe8b09958cd74750f72952106ad555ef23)))
(b 60
(b 190
(k 0x37d39aba4f470cbd85caa2a526c9ab0f)
(k 0x132ad5897a5b90647a634724e0ad38b95113dcd93d4b717e719326c9ea364c738cf545aa68e650e545856b94c91ef0f3c95e598e251d3217ee50f54c89fa2d534740cc91cb0f3dccb83))
(k 0x15f1ee4da7e54a2a5bd1c265f3231474d9d67b8186af4738d5a5ba7e9503d57e7b935320f345b3b0f0df719ea619b27ba64ca09933a6c0d2df4da2d033dd2a1b)))
(b 153
(b 82
(k 0x2733f60d4f286c1a6a7fa0f3755c3ccff9b98e52d7c38d268a9ea4c94b2f)
(k 0x388f25b94a4d09b4ca7287a5e639ea1332f43d4a651394d95a9b838d26855f856cdc7327d0d4bd320e70f2655f4dd4b232cc2b6ae83aee9fabe22c9935d7757d019b96695))
(k 0x15f4dd2943d394bca1a6228a6e7d2732307cb8cdf435d625e98d75e757080a0b2360e7e5345f9b2719be6d9a35560c9cc366e2b50943c9cd4487a6e3ec54f34a65ef7)))))
(b 174
(b 112
(b 218
(k 0x13191a4a839ee364619b8d73de4ebf0799fa4f1d0ad4dcf1c19ee74a0ea9bbc3c64e1aef13de620f7b09aa1122ea6262f13de470f)
(b 242
(k 0x1398ea0ea1a62abd4c1bf01889ee8a8bbbdc98c054341e3b3f21e42916bbcdc9fb321e277a02619ae5550ea7272de93aee9b81af0778d8d1d43d0b23)
(k 0x97ade93a153f54c4c51d5f8de45a1e1df313cc779e7253c42fe4a06fb0bde1e45cf65e4fc83d4d7793dcc3d4e58ea1e6b9e68aa4b43)))
(b 102
(b 175
(k 0x4f5ee211ee78a1f3f5dc13fb5cf5e270a928eaab8b21e6ca3a1315698ef13de4e6fd6c13ebbc9de26fa3a92a5f43)
(b 94
(k 0x63c94d7979254048b9fa6ebba0f730f71e47a49cf741cef55d370c77bc3cab8b1be07aad364df409162e86aab48b25cd2246f722d2724845cfcf35b)
(b 85
(k 0x4d63290b7cad48d153cd2735d25424316799a8bef71ee354d92b5de4b9353bd2f48cf7485be798ef3dce53cdaf31)
(k 0x25c4c64e83a5e9ba3c395ee8c98e4b9c2809be3c94362d3756cd79897c35cc1358be3ccc73dd314d9aa0677bb5c7f58849686c5c740ceef5f98f3142498bdd1f29))))
(b 192
(b 107
(k 0x18f37364b1083639b2710d978c14365de589aa799ae95)
(k 0xe1424479de6b9aa45a0a638bd35cc7789eabf11683b167ba02177599169731c23e527aafe6213194afde2df26a7798e92a0a4b97a949eed9))
(b 72
(k 0x1291299f95a9797ef73d50903cbdd3e5eb64666629f9ee5cc6d978f54a4d954d2f83ddc4760e919ee6c8a2ab4d950e1eab87892adf2b5050bf91a2a8e93194bde7f8b)
(b 62
(k 0x15aa18d55348c9fa8697842ca46fa54ad1c60f6b056dae7e8383857f3136687774dc4a61e7caae1be98987295dcad365050d9569be959f84ac566e01bd5af763a54d91e27ba0e87aef29416478b)
(k 0x91afcdf2b442cbc7115b3de6248dbe8495b37))))))
(b 176
(b 218
(b 112
(b 89
(k 0x6f3ac932944291a38b64c320a719de46987270a98451a3090a3193adf)
(k 0x1369d184851c48d3c4ff394234ad275eeb9a5a608c7299aa72923254ad30c3c41471184d53048d78afc608e246aaa51c713055a7283f9eeb12f4a3304972353aef))
(b 102
(k 0x48c851dc8308f26cfe368ee7b906652729fa4e2877748ec609b3f49d662531d364eb246f72543fdaac1879a4475ae569ee23ae5364f7779be444e526ceb11d6bb051681)
(b 192
(b 107
(k 0x246a99a4c127438d064d91e2f98e8d1b27798e5f9c67111d234c29c9664086c98f1d38cb33bcd295)
(k 0xef37ceb2fcc111a7592a6fa221beeb39c714da2cf71be6c966779260e29f24d7e17ef738cd74dbc43bcf7408e29d))
(k 0xb10e7589b66aab5291de87a3ad93d4596862b4ef72a1eeb2469f9234be1e77bdc4b686c5a524a9eedf))))
(b 206
(b 82
(b 153
(k 0x3d6ef3136cbd3bc2b502d7414e731c116a5639aa7397b1d)
(b 195
(k 0x1294bc4a5cf09515054c47aabeb8ac6879de8e85cb9ce1a3e2c82a6256a3a1c73f3d5b22347139dbf6b)
(k 0x98d44df51cef4e5094752721a17f2726cb7425c635cb74b8414dead25cef6c8b75ad4ac105bc9f16afa8f11)))
(b 112
(k 0x5ed47664e50e59cb326f8de30c7410a9b2a9ca38b326084bb8d9951cd746986bf111738a535ce3729830f)
(b 102
(k 0x26ce514d471bcef20c85032d8ce54583aca6d731e1e23cc1195de811b247a2241832ca5362cd63728ef1358269)
(b 192
(k 0x61a9b05112ef992e28ea1e474ef2fd836b)
(k 0x28afcad2742fd366c95a710ef569b26397a81056a3c9d1296b9be9b328569b28160d8c3952d306d60f5b1dac4f50972e66eea983065a91afc3967f1d58cef43f1669)))))
(b 190
(b 242
(b 167
(k 0x4de73014b547295454241bd47344aa52c3c1b54a3495e5b8e2bf)
(k 0x1cf393fcbf0f9afa8b1151d0f0715fa3a8794a09b1c5ce8bb1a8e2b273954715bcb45f8d22731d5b90284835d6f6351c813ad4ae5))
(b 98
(k 0xc74d95a3acd3631ee8093687c9c34a1e14872a51cabd8e229982b7)
(k 0x951c42c56e9390f5295e551b41ee9322ef634894bdce509b5f9b26f95655b196b9387b9025569c490e435528e517bb795e34955271c56e85)))
(b 192
(k 0x26cdf030e2d7e29aeb2b4b76b97a3ad0177b0437ce37c9ae5b9ce77c445cdd61d70f474ef1b49dc5ae23acc74c6024c51d404b327652f7)
(b 112
(k 0x4c44353146ae78b1c57b0de2fcc73bcfe1cac737d165e8f74e4d737cef484e5569541ee6f3bc973d4df2c9161cb1d404ef348e29d)
(b 102
(k 0x8f0f73acaa654c4949ee419f44a4e5c5a4218b75b5e1e4ea0417ef79f97b62e1e69)
(b 82
(k 0x242ad2f4d731d1d2a9be98d8c2b5397b9ea6faeeb35cc7ba229ba8e8782abdcf537e538b)
(k 0x4a5214743bdb2729ae35ce53bd49759be1a259a6c93254c70db8ea42ad2fdef6311d87a629c97e6ca527a931072ab4df9fc74d9c5aee69))))))))
(b 180
(b 218
(b 167
(b 155
(k 0x24c2ddae498fe63ac4c32f49b083529626393e5e98731031ed7515893649896a4e98d34b7255a2619c6ad)
(b 221
(k 0x63a3ab127c0f2b16b93e2dd7a254b73bd8e49d9b384db2fa7427d625e8e64191e4dbc4c30296d7516b841a958f31093719a258a4e528b996edb3acd72c531394bead)
(k 0x18eb730cbd2941bd6e4a9d6b11a26c8f218ed935ceb2953a1a311395713ace306f5b8d258932db568a531e625f)))
(b 155
(b 112
(k 0x14325aa4a4660b642a692428d22ea2230c9ce51527291688936468c727c5d394c1a385294c9b18647311de079a1d4dae152d71fda25e9871d)
(k 0xc73f95246c9d0506aa3c9b2563a41a0aa5098a6da21632915a4da95ae71bac20d2e719de8289358ca560a22d9))
(b 161
(k 0x8d22cd50b16a9c6bf1c6eb20a5e9c66393ed911d3ad113f88293e77b54e3365824da940d54fcb4fe35d3613ed9469c614ad535d82b7)
(k 0x262d730c7798e71986bc8295aeeb458d72dcd931d3a30cc738e62344db35ce322cd51ae71bad5b19))))
(b 190
(b 242
(b 167
(k 0x136eb20c6913ab72b4a52fc2c54a5e91e4d97e26c9d34463a4ca55b833ac49326ce330d2a55)
(k 0x1272dd110a4baf4e9b1cee529473878937292b5052de5a1ceb78885ba94ad2fce331ceb729548497e21b092fd061870d39dd61165527431e3a73a156ea9))
(b 206
(k 0x1053ac435d6829cf271e2739d6a55ec8e9cec1a8eb290d72a7a8a8609cae7436f6b7)
(k 0x4c480a629eadd6b49c6d0f1b289d4c501ab8e73c5054569227d1d7289fd85572c2aba14a49d68e93e6d7b855214e527d295251d1d66ca027ba76d74f)))
(b 214
(b 167
(b 242
(k 0xf51508f96a7252a2a1b64eeb26e0be8d39e3ab0a6a938ef4eadc58834ac5ae71a4e25cad2c4b749da25282aab4b72951549d8e95)
(k 0xb31f4b70f4aa8fa52906788da86cdc2b4aa418f25b92a4556b4356678875dad4d02cac5ae6397d3b4f09abad394769e1a2953ad995284ec749f294253c5555ba4f73))
(b 157
(k 0x4643051e788fe56b5cc317e729870d12d50da26a9c6405434b49b4a58b1fdaee7)
(b 137
(k 0xe738d153bcc128a71a2a609de8304fbbde2718a4a7cef345ceb7)
(k 0x10d2555a0584a91a3d155735be2c35d4a8c9e262c789ce6b9aa72ab4c35cd2a16272b9cf11de709860c33db54b126d1173e2d6f1d))))
(k 0x16f1962ca50c1a796e968ca8c91a26e0c205d634ac68e92d2a4e539d4b6b4bc62e62b58345ce72dadd69792f5b9641cb35594b798a5e8e8bf364c59ca52bacf3b5a2b3f))))
(b 168
(b 190
(k 0xdf4c9d66497f5b0bf37d326099343199a19548e97e146df39cad424d38b23212af188a5a09b4298f8b809cf2719217ec1444e557f16ab9321c711324e5416b6a5)
(k 0x88a931d20c2923d38afe1a73e2d732e639ce337cc335cebc5c051903060b3f1c706326d617f714e52d424e7455194156bbbd0c4b57e8aa3a0e35fa3af123a56c962273a0b5b))
(b 117
(k 0x63ade0aa93fd2537c51cdac138c316df2f68a4b9c71128e88a328ea1a27c7f2b6129a9054d6b6f7)
(k 0x73c148c9c682a5b474342b6b6058a3bdcaa758d552a64938a9153574b69e2a83ae1a82a8f99295155be869b9ee22af14c41b749a2acb0d354516a2e711566bdf171d))))))),
(b 202
(b 66
(b 168
(b 124
(k 0x46acce534cb14850f344ab31c412b411a78e2e7e76a8472856d34e733f16b3ae629a72e2d735a91a91)
(k 0x44d6334d0f050a463a418a13b9c6b51f4c11019f922b19ce354e36988587ac42359e1b2b55087a68962b3))
(b 163
(k 0x55c3d4fd0f3acb336c4f9a277a1f2f050a456a6399e21b272cd016d9c31d1525a96e63966e310f404d35a952458549167b27d0f5c90d5b83c53eb72d4ad2e48b23d66d5)
(b 161
(b 204
(k 0x1de9f55d0f08d76b1671a9eb28d553ced38ca4dcea227e3ebf4543b5253befe96a6a6fa2acbb17030b15b91d38d7e6a97301)
(b 180
(k 0xb12b417f73849669f0e3b9ae51520a8e9c66ab9c4f6e642a06cf)
(b 216
(k 0x42467c34b93650131ce340c4257e34ce35c98e2c69167bb43267aa3a5a8ea0213d82cc501819c78b)
(k 0x1c7212fcd727d0d1bf0333cb9882d84ed38d01d499286a06b1a5e18f05434e738ced45471b5301b385f94441324a14bca69da63a46ff27))))
(b 159
(k 0xd9465034051521a9899e84a5e81a330f18b9882fcb353e1b513b4d95cc68a331f82a1e08f5fa4431d7e6c9c68339e033f)
(k 0x21ab538d310d75898259b9cb917e648e52e531272e7aba2a4e4d94851931e7e192914760667a4e6d8699cf57474c738c36daa8e9c72705faa5c673cfe02ed)))))
(b 74
(b 161
(b 110
(k 0xe320cc9454d936cd7071a6c963bae4a7023d3ef940c4fa063f8c64791a5fa0ba92881fe9a81cfd2155d423bc9f26d5ecf)
(b 117
(b 127
(k 0x58d249f4351d13d64a0697aa24fa3f050638a4d34e7163eac6f9)
(k 0xa16991e910d747b6ca72e4831b6829625c9fc82b84ef0e37ca0ac0882944fe70a7c1635529c26d3e64b8df277a8e37ce334cef4760229c8327c7f23d8b47ca3aa28f9dc47db64fb1e0b3f))
(k 0x23a9f33c27e3aa714e4d996c71ce53996489b68e91d3550f29d3ec104fd359673848c249f699b607b64c259e4749f0f46743c9139d8eb11099b99e39a42354df4f9c6638eeb9)))
(b 168
(b 99
(k 0x47ce12c28eb9c425e643dcab39a66cc34196e58e97e69c94395098f859b6ce58685fb6cd92e4e598a42e3)
(b 124
(k 0x4fcc132cc71317589fb9db68f99687862e3adb72ad484a1a6999e90a0263ac41b73f245c6729c26f99ebf)
(k 0x254142b367843716b343d6a6fa3e609965fb84e347447dc66998e6790143dce868b536ce51cae78e966b1)))
(b 163
(k 0xdb0494a92e679164253616d4ecb027eff1d65a1e53b04d30e14f936939d684acc23a9f6d89f20ccf6589fbbd0f33cd36a936136cf355c2b510943e6e4f880a54d329d0f27c9636ccf3b98eb9)
(b 159
(k 0x5ab64bf3846ca7f1f1b272c343b67ec9a3eb3c649fa4a8aa6ec597f62d534750f58d3798c0c31db25f831f16833993f599cf01)
(k 0xd74c52345427eb1c5ad4b316259b9cb92623657b31cbf40c9f39c91a627393f570b57597f3f829966d845b5c75a7e6d9cf491574ff52b317f6dac68a9cf1d80bb4cf)))))
(b 82
(b 50
(b 168
(k 0x192639ca9f3ace7384d3364d10b34faa668ae4c1)
(b 163
(k 0x36cc12b4cf06260952639c672902cb384d114665a5e53adc7096e68952b302a61ee3c59663b9c268a5e4090d43d3eb9)
(k 0xad13e6495a5bb3cd1394d3304719da67ae48f9664f84fae58b364ad28c8531de2898d1394812bd3f365db050d75198e599b68e9ce26ceb38d7301)))
(b 204
(b 173
(k 0x8544ced2e477a2a6d9738b39c899da6b85cdcdc642993490b9bc4ed6dc741a6f112552779ceb3)
(k 0x1b31f46463952c58c9429728a85457f7f47d66f10f15f9722a5b2739a2ed44c63ae647505768e136cd159a26f30b37097e1e2b3384d90e378afcc14f8f136cc12b592f9))
(b 246
(b 110
(k 0x9f789e65338c7713e7c86267a0a2089280b2471a02739a6779e6a9)
(k 0xe33ccf9071c25527c8c973a0a3cd054f94c3ce927393ee11924fb3c7c9a25493e7793127c3179a0a13e9b708c927d9f430a27788254a142e5e64f99313))
(k 0x5ca4e39324813bcf927c4fb3d8b17e17e67903091c667a0b0f455e21a24fae51d7984fafcb97cd0c55d5a5c99e26827cfebf304b928bb45f94226892879e6078a8cfe4db3ce72e4a2b3))))
(b 110
(k 0xa91344183c53e70a033f0f56e26924773245a8e53c4779e2829e6d54f86aa7cb5738a72fc4fadcc93adb616e7f0c9789c2739e6758435b73f459ac3c6061e9dd9e51)
(b 99
(k 0x9b2056a5b8f4252fcc906ca12a49121450982459a67898e1dad522d6e13f77a4e719cb05424f95f92441519425de73873b250f7c850e1eb529cc179843e0653304ad22cc913684a0abf215e251)
(b 187
(b 92
(k 0x9a8b3046b2842fdde6889a7705384caa359021eb24a9)
(k 0xe7134790a954d6b58de682a0621e2a9cef340f1680873c3ee658dda213e479a02d48aacba3e73afe0f15ba141a2b5799e27799255c5881dfddb3f2fe4295264854ad495304b751c7cb27163d))
(b 77
(k 0x3cce7076ad4c729c0414ced5a98e71a2c73b4c5b8204aab531d0631dce48bbc1dd0671922bf0f92890a404bf3e4aac9)
(b 209
(k 0x1c6759cf0140c39ca75b95a69854a0d3136ccf5fbc49fae64894e679a640ec64268e106d1255152a61ef33e40fef128833c9178afcaa4090a1e9cec9)
(k 0x22af339d3140ccf36cf91dec92fc51d0f10a7e5f9924887a42bc46a9d66d9ce414f33be62a0839d1677ad4bf84855bbc9522cbf0555ab26022862491d09435153b4910a910992552143d205e38b)))))))))
(b 210
(b 82
(b 176
(k 0x19673b84e33941669f6794247d5e6396e4aa221c9967289f40982f54741fd9e5c9668e95a63996729424087213e311c267a3a410e55e60bc4598b311f3691d72ae6bf2dccb2898247502ef)
(b 168
(k 0x56b24c71c65ca82599931f1926389f5c86d578c933d7e7f0f14f9b2579a627d726884fb4d7e9b0514f9b6709b2c1084ac693d353e11d5fa7cc92b5b6475cee5)
(b 171
(b 204
(k 0x31f1d0a994a1a9ee2c549b24d97e6099f4f08eb2e4a7597e56865c74d93ade373071aa5ea70a22649d71307aa6d135c9965f9c2759de1974f64878b6cd93acbf3863b1f)
(k 0x69b04ad364c72fc38e728997e698ee539d6b9059a6d3e64872cf1b659982779c2648c5a2b1d44ccf6596e102952cc69a7d723d2264f9825ba9a5f9d68a9ce679de6489b2fccf5993a75))
(b 165
(b 127
(k 0x23ebf3fa7cb7444952e4c90514f828c7d7e4e8f25c95e4aa6c8101c8a2c95f93e5392a5c96ecb)
(k 0x54a7cd3304db3643cd3ecb1c6869365ba2273a2a72b1c32622a69c6bf0d33b94e6f91339cf34d9d61369f2fcaf20495395c6b9))
(k 0x5ccd515474cb2fcef1ca5fb8c55d924f9025695e5cb3c36e4e5c9a6609d611d5bc9d961b71d44dca1829b28cb734427e3a77b2c9ca5e69ae612f3)))))
(b 74
(b 161
(b 118
(k 0x26e1275a0f47475270ef5f94e659aa79a0e2c49f29c8326c7748d07699af6311d699ae5f9bec9)
(b 117
(k 0x939f26fac6759b68ea064888e9460f530ff6da7e67a06a39668e93429ec67296213f14e2da68386abfe8f23)
(k 0xa3a544d23a639924fa4690a06839cab128e75a129c90325557444e52a5a6b91923d97247d3e7f9ae819ca57952b3)))
(b 168
(k 0x424e5474c10e733c79b393b1932c306e6b39932508ed5ea626962475824ac345a98e13eb9514ff31caf53982183638e871a7cdf474cf0e39fac57e23b53598475b6b52c4bf32c7731d931f)
(b 165
(b 118
(k 0xdf8fa4a83d1c2fdfe779a67388183d8d0d1ce69996c9)
(b 94
(k 0xd92c4c755c65a3a69abd272a4c9)
(k 0x93ae681b16192df515634763e15edf364eb2c60e3bc4b5349b474b1324bf15e5f9cac74de1b530835a98e6597e23ebf7789bae68fad59223ecf435092bc8fc74e553cbf49d624d)))
(b 163
(k 0x45c65252758b38424b1d465fecb0af65a126099275875a9d7263c7c4d94f424eb475375a9726598f0d)
(k 0x23b3f454cf8fa320bf28d4c23b1f6ca226a9d623a4d72a12b50d5a3b049583bbcb194e649661094756a4d1b265b05de4a84d9dcc1474b325409b075abbc4de1a8fb25d6ff)))))
(k 0x1341aac15489a20975072bc2093e5482087d6e753e4910ee639625b9827905aa9c9b1e858a2c3fc3ea720878ac507394832bc9a1358281)))
(b 182
k0
(b 158
k0
(b 98
(b 226
(b 190
(k 0x6a9d6ff24a78a32f938d071e245bec31de26f85ab950f2bcb73fdd701)
(b 214
(b 169
(k 0x3eb3cb135cad23c51916418ca5895a77b1c328f240b04b3)
(b 176
(k 0x3ac409825abbcdf39ce52dcf1)
(k 0x16aef4e4c72cc27d8275875ad59f0f1ce27eb527c75a8867ad5e6f51620829f2c4653ad6a3e982f9162418fa3c902339523a8b52c49b3d4f3988b131c7591654ad5cf01)))
(b 169
(k 0x45d2422cd7588eacb04fb563a6c9be73b04b3)
(k 0x27e4f6508ea439d40c1c90a0a879ca93bc4a28eb474cf27e1a0709dd6acf39ce5304a987922f312279a0a4f9ca73a0e07c651f55e09acf524cb3948eb049b1f502f5034db2b5b29c6f9))))
(b 190
(k 0x365ce7093eff41ce518e379a653a0257a0ef105bcb51672a02fb)
(b 214
(k 0x2bc0e754c3dd6f3394f137cd92dc1aad98a9cea69be989e615eef2cc7d6785babc813951f83bd41e5de798a92bc339ce878eab52cdd70107d26ce557872bbcd739cb343cdf33d6e07d40bad82fb)
(k 0x1ea409f677a0e4893439d0f5b9a683857ac4a977994b309b0c4a9579667d0a979922738d3245ea22cef7d93ec1))))
(b 206
(b 176
(k 0x8e8929f40cfb3ad3f0b351cbf2bf3a51d029fbd42d4afce875b0502a3942ef)
(b 204
(b 169
(k 0xaf2cd27032b558263c74eb0ef98a4a869035260abf)
(k 0x67ca5e269a0a709b68ec0ce3434eb1054fa528ebd4e72ca19eef324d34e54986870c7420ad15a99eeb3c61e4a4e1514f549e06f30e76497e4f9c6f9))
(b 92
(k 0x17e5141994a71024d0fb938aa7c84ac9)
(b 36
(k 0x9f5a9968e982549cb0f262a3c145ba0af536c0cf8ccc5de6d86d99f257996343d2778c0c32d4749f3a879921544d194512857efb)
(k 0x3ee1e7c8e44d90686a1e7c9ce21ef31368ec0d9e09b5fe75f651)))))
(b 174
(b 197
(k 0x6b98e949be6485fca4c92cd9ef10c922d8e6796669bd4169cee2f525fcd51ea0e33c8541c7da52679928e9eb7315d94a0a8ee2e7eef1925996e4f92a549de939013249facc91b99a6f3)
(k 0xb30f336ce58e9bf731eab3c658b1739f9be729ea939de475f6b3c049aa5ea985fcab3f0f64e42ac659bc44fe8b07))
(b 110
(k 0x1521e87c2d61e2d60226cbf1ddf68394455)
(b 62
(k 0x26ca26488b5094e54afc9533c23b0d799f2122c97a9de3d60e67ad45a9de4fe0e5399eb7)
(b 70
k0
(k 0xad18e13124cfd7e73becf5073adcc132ca23c893013e49141d8b08156a025b9525793f2bd0f2488c9f673c3cf94f4f510f2d9a70d32473a8a93c05071cebf8fa659923c4e780a8e2b5f683c77423d)))))))))))⟩,
⟨(b 109
(b 194
(b 157
(b 102
(b 131
(k 0x6f84a5b35415395152135c2053648cda208ba268fe4243cc051217921d949fc04a932aa6b5)
(k 0x8293253a024597e6586f36c8b2be409129f8da83b661ab52b422e1a213652fc86a228ca0a8b32888a2c6f2fd12cf06f195968c9367388e8868c8f296aa6b51578eb2e02d7))
(b 146
k0
(b 98
(b 214
(k 0x36c32d01444d255b5c7f2b50d34ccf1012adae8a91ea68fe26ed932e1a969a61c4892059eb5)
(k 0x559dc8928e8e92951d125b882b50cf4986791499475294fc395a9949b0ad669b64d9a620b3f434ab4a56a6599f23))
(k 0x5d54b646d90e2256aa9b9cbf32ca7069329424487317552d7))))
(b 155
(b 98
(b 190
(k 0xa4c149b605092132d2de9fa3a9ba1ee50b5729b68e93784a5357080ad54b24c819fa1311)
(b 181
(k 0x27ebbad5152eec729509484b71026d93257d1c295163d9266b95e4c8992bcc7a3a1e6505aa2e0eb0a1e96952aba8f53)
(k 0xab80a12a1a6286ad433cc52dd6a52994a9152729194056b532528098a1ddb2678d957c194dec7354c572a428495305)))
(b 102
(k 0x1b645ad4a929cd3354e507741a7641d4e87a52a6845c04a76385aa2ca75bc44889b269a2a3f99e6a845a52b52a5b621a45ad47950cad2e4d572a1305)
(k 0x18aa1204892642e932194c7548d3054a4af0a12648121cca448da5794f11)))
(b 153
(b 175
(k 0x286ee5799489264b293d19d431e422cee3c8cf0d5a9132e55a089379e41deee8e8a68b2b58ea52f40ded95a94a1cd8e4c95a202c7364d72f4992b4ca21a39ad4911a4a52b6469d)
(k 0x2bea541d3f5a9af0d4b5150cb8384e97e029aa8656a2a14aa697d3b4a5ae2b4b5134d74a53b0deaf98e94a94bf8698b1d))
(k 0x31c2331d678ee48a8eb52a52308b6388c9fc1fc65a0b656a5ca94cd))))
(b 179
(b 102
(b 187
(b 104
(k 0xf13ace79f9caabc8c9193276a6ea193f50d4b2dd991953bbfc9d131cf0f)
(k 0x5fe4eb591b32c786db1eb53ded69da0493a1e1aef72f8e73c4815396e75d4c3dc8b6d9a688a76809d66a99636ceb898db224699d67a9ee0fef72b5b66a87cd720a7ba766b9b57f3f))
(b 157
(k 0x1fd9e80c9d0729c55d4d33d6a65c3c27f2d26d7ea29ea90a12d3)
(k 0x7bafcd34055750d1b44d231a6404d34097e0eebf34d52136bf406a7271f29c96eafa4648e0294a773f127789b6728e5195010eed3b2a7244a1e41d0fa08d31b50f0bf3fcfdab05)))
(b 98
(b 178
(k 0xf136c4df1e16a453d49949ea62dca723e7f1d364a915da49aa6c9af0117b5aa2296952d3)
(b 190
(k 0xeb09fb956a63aaea7c0537038dfd0254c4526e55a046d1a4cf938a8b6d01286ccafe4088ae53ae7f1d0b7a1943409d6a781656ee54a54f5aa2b0f)
(k 0x43c40a7f1b3ac57e369fa871127f1d4dc99a7e80a1e8e99424ee5809a67aa0e0ca809a6b5758f136ce53d46f0f51bd8eb73ac6d9ea7299e75822994af5bad63b53)))
(b 86
(b 178
(k 0x26ebdafe83ace9d9b5271642659680a042fdb29b9ce6baa45494240828aa481cc96e2a53933cd3244b722a760a13657ef739d011eea734eff3f)
(b 190
(k 0x3967b1d05b9b673cfe3a699d66f26417e392dc919f8bf31cd70d731e7e3f9331d2aca75493f2709fb2cdb8ea0269a0515)
(b 202
(k 0x5ec23b3f404d53ac81bf8a9204ebb3a872753d370e58ea7e4f912949d70f)
(k 0x286899944526411d50c4e7e4c95282e650f19e17ee543c5ea7e87912a91660a0e537a84af27c691374ca04590d79397a659d6539a673aa63b6b))))
(k 0x364365028097e204651741be3a80954a79fa850f1b4eb08a1b7374097e6cace49cda87a649ca0a29ce735e16919d60b58f4ca408ba36a5285a772720a539d73f8e882b6cd954e1ea9))))
(b 102
(k 0x18ef739c29de29d9eed3212679ceeb40408157b3de275a02738b734ccb7bc7459e76a3902b5a4634e7e116c739d5305)
(b 98
(b 178
(k 0x4559e6394e9a952f1415010d9548a741e228299ee7)
(k 0x20b733dcf93f57b46c93a7e49a8e879326507b9cf0f22d390c555b4e2219ef932cf5394729b63ca72f737501354eb39e3b5312d69a0a6d8889cb05739d651d0f474d34ddef23))
(b 86
(k 0x26ae545483a2a7aa32849b6cf36472c14050cfe3acf78a62659b2f73ac10311789d60f75fbc552d30db5b99e8798e4c88b264a778a62809a63c4db34d52e7)
(k 0xe50de88a7272bdd09404f54a52342d15414d93ac2b6161532742d0f6d87143c54a9c89265b2e732cbd))))))
(b 104
(b 179
(b 180
(b 157
(b 111
(k 0xa9a94a72748f2341f2dcb291e5b9945d05972c74aba76a6a866da6e0f49d114cd1b47505f6caca22a36a689)
(k 0x2b44a5be4d8df3e9562e8ea6989ab94ad37ce72dd4ab947413544a9527699296faba4394ebf))
(k 0x13b34cc72f49b424e50a5a9a76cb0fa9da52db089809ca16b412f4e56c8772e4896d872b1cd73654137d7f051ae0459bd8eb7415b66f97a698468fab735cbd6584db952917cdf5f94f1d))
(b 192
(b 115
(k 0x404f702ea14d38894e91a0a8ebc52139ccb1115f93a8296a4fb645f9e641a9a91899c04bf82888b1c3aafcab32d058ea52e5)
(b 187
(b 117
(k 0xe53ac415ca6d9d611adf36cd75ba56770459dd8e4f8ce7590e4b9ee07128a147d69a52444df6ba6c0ff191ec711b5bea7)
(k 0x29aa52b4d70143a9ad64345addca0535ba2c9b6db1c4e95a25c9b23c8b2ac234de29ad56ecb34ca7))
(b 178
(k 0x202c70d78098e69ae40db115395a5cb64799b2cb1b28896e3ea5220a8535cdf1f54e698df1f536bf)
(b 97
(k 0x53b1cd307ab94ee4b9ee539ae69afc31d6e6b93e729ea69bcc3349934dbe729e6739b26d94e559965696eeb)
(b 214
(k 0xbf32cab34cb9080ad5063e8bf4ad6e7708d6c8faa705fb4d065594e65880a3cbf29cd308d69a567736d6aeb072a0cdb4e4a75a81dda68329d72f3)
(b 79
(k 0x101444bf08b3657e5ca570534ca72765f9a6659723e96eeb13b808295726cc043d5b26d9e2bf829012fcab36ccb2dcb97589dadca74ac7d2b44ed1a528ba36cfa95afcd32662377)
(k 0x95c14eb32c830b54198e9aa46bf)))))))
(b 204
(b 178
(k 0x1beb93d4a72b4bd2d45bb2c414bd808428faaf09d7aad54e41b6414e9d2147d26db2418af5cb4c575e24694e2e96a7a98e65887414b50857a96aa76c855174651b441a0a53a15bebf)
(b 190
(k 0x29cd32f5414a431e025f8b7adcd78ea52759a66f1ae69a04405b2659ae2ddb6419a64051d34dd65fad426e02479a64482e602db3660a94822602d32d5d6a5)
(b 194
(k 0xcb2fceb2e49b2dc2ddb65f996889a66f9b27d6643ad1279a3a4688e87c893ac5d5283cd36db37d1d3acfb3b)
(k 0xfa4196e5ea03834ec27765664fb055056b1ea6ead69dc74c183660abf394f32e4832dc7a9b6639e6539366597a72844b4dd65be0cfb13))))
(b 157
(k 0x112d3918fab92dc226467f9bebf11d9daae1014ea3acb34c22a264689ad6b5)
(b 187
(k 0x2f60290b942d65679936db37cf13d4a70b58085bdad53535ca7a9e26b94ecb2564d9be7aa167ba5278a766b9b6bf)
(k 0x1b2bd17abf39cb532d393d4809b2bfa72739a66584eb64d37aa9c7a9ae7298e535969d93b44db6f3))))))
(b 115
(b 147
(k 0x414f14a5110893e95e1727b9f4f163932c510b3ea228787d5793e4cb64236dd3ea524a485859011f52982a6ebf)
(k 0x1cf01314f732cf118a405056393e4c90f27d274051141487a0ac73eb94bf09d95a4693a1e07d579034739d0f49e1628eff2fcc717f2743e0ad9))
(b 121
(b 147
(k 0x15b87a27474fc9b879c4d054ad1ba3a3a7d0f7829fe89a3a8d9fb6b12b46d29829fb3b0f787a528a9fb532aa8ca6211a3e8db4749d4f928aaa7f654a5e30b)
(b 131
(k 0xcaf33ac54dd69da4682a16bf09779a22789d685a6c7a9e210af185a027bb643d93f49d1d2158e4c97e84a0a4f93f27c3d4aaaf23499859d67d)
(b 123
(k 0x1ee8291680c9d1d1ee80b94ff42c93454f53c442dfe8aa027ba1ed9)
(k 0x15393a1e3ea5d37225e68ea463ba0adb072a6d5379a0a5ba468597e7aa7cf136451cff6d895a1e9ba3adb225e685a0a0eb42c8da3bfdb2ad))))
(b 123
(b 103
(k 0x4451d334711146d53c9d2148895e87a4e8e9f45f87398de24e9970b037b6ce74293b23)
(k 0x10b1f52b4754f49d0f08b3291229aa685bcc22d0f5b8b94ecf1474bf1c4d388a46202b737cbf3d44fc895fb64d3829dc7ba3a91a1651e52879111450f0658ea1ea542d6e9b))
(b 117
(k 0x48cd9444834250142d293d4f125c9f3ac11d7fcddd6829ee85b4c4754e94a763dc9729cf13653b4a62207d7ac4d2954dd610135c6c8b4645694ed94a60adf)
(k 0x26d4e26cad29de6cb2ad053ace737cd934c3ad4a4fa525b906658eb26d0b0f535c15296f93b41427e87a24f554d4aeb42da61bea9954d942c8593e6d9f4cb34d4eb9))))))
(b 187
(b 117
(k 0x11b3f1fc82a94cb78b3c2959e82b6cb54acd3045ad4a78c9e214f196e84a7166d1652b46cd34db7c4ac6ad4d435ad1a0baa1114591b52b3e825daab54154ae5)
(b 125
(k 0x394af1f4771c41ee7d25cb572af4a72acad)
(k 0x2f5165372b1cb534c22c9b6395a2fa52388a523472a6d295a956db082a2dca78852b952b49cf13d422dca6e94a898fe3a9373f5b8224fea51d48d26d6ad5)))
(b 178
(k 0x5c96af526425ab75396ad50af2754e38b2c5ab4c49d374ed674fcfa1bf8f4ec71429965a842c9c3c54e2f90682a766d08a5bcfc511651abf)
(b 175
(k 0x95916db20cf134cf52f416b296da92699ee7a9e2127294eec77297abf0965b9b67a9e26794e5295e5c95a43ce55a89fab46d25c8b2e549214f55f9a6d5)
(k 0x2e52707d6d9aaab85ab6cad31cab2f6a65c816aa540d0c859dc3ca729a1cabd2dcdb2e4fac78abca4d54848d374537029491ae52aea60d584d75314a4ab05ca95b656906659aa5eb96772b)))))),
(b 157
(b 133
(b 179
(k 0xee77a3c9aa1ea49ca99a2a83ab446932345363795e699eac302da3d1a969ba839e27f9a6a714a4d94e779b2809a60eea536532b5)
(k 0x14e83b9cff404b92d4ef28c3fd4e4d91ec3069c64e77c8e735cd3809de0f334d6b01464ad3c452536e787869cd5153fcef83a94485ce7f96a83a2a41dded90e790a4e96a328a9e65a9a6f5))
(b 97
(b 179
(k 0xc35bb460272c8c2d6be6f9a261cacf512eaa9ce619ea5a9e654cdf544c31f53b958738ad310b5a4b0d652e4d980c9c13338afdbe6c9863e9cb0714979845b44615a94e838a9d75870f)
(b 135
(k 0x24aad83a5a989e6973c4ff44d0946439e32b104ecadf289a6230d257e9fe7884eb9ca322cf130e0f29)
(b 147
(k 0xc349497485113fcfd14752825e92a79495a5a9870744c22e261873539cb5465114960ef5)
(k 0x26a88ab5b347172a49fa56a628ca02f341c56a427a9fe28e95c1cf948c90c3db284a02619071e684acb0f1847d4c425d1698963013d5a2e7))))
(b 79
(b 214
(b 176
(k 0x14ed32b4df24292a2a73a1a58b7469a82e535c5894a86ad4539a64ac4d67ed343cef2d96a484d3554ad2bd3da388692edf34d7f11)
(b 179
(k 0x4ce2272b4d011335f9b6779e67aaaa5aa2a80c9c2d506589b28a9565f9870f)
(k 0x295153f47a858be5a66c9ae779cf11069a943a6c9de6f9864b849d4ad7344df454e70104644769bcd4a7ea02789b224b01232f32428aa4a88b9ce70f)))
(b 179
(k 0x4cc1b26fc4656a1a275f43c93a1e79dac43cb12d48f3b12369a1e6da0e5fd044cd7e5a9b272aaa7a92b36d553bc2fd065c88e5a9ead39393d4ad4150e0f77)
(k 0x9ab4d193bd0145469a1e4b9621a711294e5504b583d148ca2292a4689a1e90a2a14788c1d0f739fed901ff4745c86267e9214d5253fcb583a2af5)))
(b 70
(b 214
(b 109
(k 0x39c1fd0d779ce6dad48f2fcad1118389d8093251b5c24cef88a466ba324d50d4656ad3)
(b 91
(k 0x39451c3c8d454dd0ef72c1cfd24e72a0f0d)
(k 0x10d25cad35cd121e459de80ad414c8b4bb0c37d2e45946799ce1baa528c972a5a614ad337d2521cd74555a10d4caa48d6184ad2f0f3f53348d31455193d41542740c1c72a5669c356a83)))
(b 223
(k 0x116a52fc9330cad086ad5b65fa5c25dbe1a297699ae778b21532961894ccca53d4595a8d30bf5292e312b5333645694a4b96b0720ef59aa0c2749722d6a25c9922dae9084bc45213d5a6b1)
(k 0x29a95a2b52b43655a6b90e076a54356a8306d6894a729468f)))
(b 109
k0
(b 61
(b 214
(b 179
(k 0xc32d4612b4990c345c849d15a5aa345696a8f0d95a906559ce8a9be1164b4840d5165696a8d17da25c97e61a9c2956a569b65f986b7)
(b 176
(k 0x88b7cb5146d314aad274c30c34b9ce56adc1bf4734cb5469296e94a4d4df1b4d135ca53bc9d88a9c5296a8f)
(k 0x1a679be5253d51539cb723c445ae61a2a779a26cc043cc97699b268a2a4d4d1485ce61852bccd92b54e0a53992c8d4796f0f)))
(k 0x21ab51a6869ce6f9ae949ea0f2a51b56a83256869ba72a6a36a3c7396a7aa6a39db22670750d2b48d574ee1aa7))
(k 0xdab523caf2749335cab3d4d905ac34d387a667c9fe399eaa7)))))))
(b 181
(b 115
(b 179
(k 0x72d7c21dcb332fc34e463ea7216a9d26ca91f6565f8852052b99cfc4a4f3a9a5691b069d899214e726cf3af842b9cbf34c9999c9c3ea4e9fa664e4ef344d3a997f07)
(b 137
(k 0x4eb7cf72a47d2a6226839c68ea1a7e8787d48d4e99a77210fa93842e647d839327ea1e9d91341cfd3de73351364396a38883b7cff1f4739fe8ad7c73cecc6538afa74af265094ec9a406472b)
(k 0x1013bcf72fc3bd53afb94b73fcf339c3bdce6f9ee519ca4b883bdc8b68ca4699ce7b90149c38956afc1d2977ac422cf15f92612580b7cf73bda2519cac7)))
(b 133
(b 103
(k 0x96bc4ff252484ab4fd3935d2d3be0e99a467fb9c55527739fef509ca6cf1405ae215de569b2699f25a9fe34d3f44deb0d)
(k 0x3ccfea539c264ee8a90e6bab4f524c4356a1330d184bf6b90e7aa6cef02fa949922c7f7395a0be38a76ef3d5a6b103f9cea528dae7995a2ac9b2b4b5869eab7))
(b 97
(b 135
(k 0x1ee973cc789ce87cd4c72c473a527e9fe4e95a639632b15f95a662f9f2838f102f96dbe7f90e7f2e57f0d)
(b 147
(b 208
(k 0x292f72d4ad07d83a02c71faf516545a022fa464c8214acfd48d4ed9)
(k 0x2f95a459ce7aa9cb526497053ccc53a5e1a5298e94916bf15f3e56748d3b86843c349d9f8e683c045590d2767e94929435512760f2b))
(b 123
(k 0x9d434ad14e7f9ead92e4b12fc809fe92a6a7a8c1d1d534ed237b893c061adb25686a0e87b94f1093c360283a8e3096a7a94e394934844b2d61ee7)
(k 0x2c4f32b5214d5253dd453fcf503bc053f5a95a83c342650d22ca75a9ee2d4a751c993d47d43dced909a9fc8b2b54e72a024bb44bf))))
(b 79
(b 214
(b 103
(k 0x3dd0d3f54748d2b57c366027cccd3f0e7809ee7892b6f9de730f369a8e7ebd42acb6579024e94a3e84ba346d184715f890e9463374b935e8f07)
(b 112
(k 0x10d2957edf39c2fd4a5893a51b5cad0db959de6897e7887e994113d516c7)
(b 82
k0
(b 85
(k 0x41c6b9ce63c3d3f1ca6da1a6f9b3010d787a0eef0b5529be689b27a83ca94732a4fe194a91667e34b4c3bd0d394be9e9ea7b91636ca51e459264af3d66abf)
(k 0x999e4af204f5264779f280a8e95a0e71)))))
(b 232
(b 103
(k 0xaac8c78a1aaf9e7273bd473f52b10d6f9fe779cf3327e99a46939de959cc256dfcca1a779e289a862567f44cfb0728689a6618f5534d0d939faf5)
(k 0x1cf273bd2b1de5f9a67a97c4d5a6959de869c46f9320719aa8e78b7cf75f96a799ce21b07778a3a1b334853b48c367027ac9c6ca1b131234ce1a89a567acfda6831f418f474586fc34f551d7eb7))
(b 223
(k 0x3fd0d4ad473bc4d4e73bd0f41a8ea68fa3bc8b2fd6e47162638204faa76c96e2e4b15147d1cb0d03eb7d4ed9afc1c5fabe9fa0e29c8b34c7d39e8ef5)
(b 202
(k 0x8b294d92c4f939d0d)
(b 103
(k 0x57d2b1478389a1ceb195a6686e640796ccd55fb9a567d06c9ccf59a916739de86e0c73a1b23)
(k 0x1de73a1aa69c52304c67f351952b43513136be0c5c9e8e87cd4ef4370643646831f437e1a68845b6ce53c4bf639eab7))))))
(b 70
(b 85
(b 214
(b 111
(k 0x72cacdf08b95a1edb3bc1fdded10a51e8a63f9ead3)
(k 0x12e77afce73dcf32c4872e41dee5569a25c9465fb5c80a56779167ca7e26b013f68e2948b5f9eac7019e6ae537cf73d497c0883b7ca53dcf53f9e614a511e481234f52a67ed3))
(b 223
(k 0xb3b17233f50f44c89ab691a5687863dc5453668e21b2b50cfd44ebe3110d699e2739df33045ab5b65c97e778d92c4a551da70716a5f9a6f5)
(k 0xd13bcc74fd0d22c57e56699deb5031e8f1343d3fc1b3295ab735)))
(k 0x3448b05aa2dce4ca2a7b97e2650d3dcbf6b90143d474cc5bc1dde0af2fc1cf948d0f44d3f69ac47d))
(b 61
(b 214
(b 103
(k 0x1b29aa2a809aed30d786bbcdb14a6b9726d95af308b8087896d33464d7839ea7e81651a5b104bf86b7c37d565c846c1db67a840c1db2e7)
(b 85
(b 199
(k 0x21ab5364f136cbf344ad21a6cb7cf53bc37db25f9ea499a25c96ec7)
(k 0x2adca6d9b25f95a63c35150b586916a2a2a90b7c49e029ca7ea39a687b9c34e0e6397e8795aef0b96b98e909de6f9ea1465f22da2f3))
(k 0x1df0d34cf13d4972b40f2c74e94a4392e6bb9cf3)))
(b 103
(k 0x14756d134ac49d333bc6aa49ea7e86fb6657990c7364f59a916739df830f35a9cf3b48c4ce469daaeafa6a7aa0f0d)
(k 0xa4934ef1c44d58e6badcf31a652a7ea4a567aa4277844f073f4ee1a0ccb52b4e724c9d3bd8e83)))
(k 0x274f307ab4cbf22d4a4393a8324c79a426c9be113c1c9d0f9a9fe739de95a1aa7)))))))
(b 133
(b 179
(b 202
(k 0x16a5c91ea51a672a72a4a1ead1865aa9298a6c1fd4a38a4e77a629f)
(k 0x1ca38cd53721e95adc34e4e87a6e43d3e7aa574d0fa9ba4e7e93795d7c4c52b4d8fa12b93a6ce2273272b47d3953f13ea4c3d0753))
(k 0xb587c0513454ff4c45a9fe80a1251d0134e2626a89b9414dcb194061ea53f4899a29aa7ef5))
(b 165
(k 0x4352114e909369fa63473f4699865a9467398e21ad3405a26d947434db4e53727)
(b 141
(b 180
(k 0x21aad25c5ba1b411cc2d58e68972929ca20d5a7ba1b5312139a6a4f89d94868b1cb529c9d4a4d7a4a1a9b)
(k 0x26f0949c4de6a95a0263a5313495533f44ece5959655253b05fa9a52b2a762393e9b3de4f0d))
(b 129
(b 179
(k 0x2f55f23c2f6bf0105aa96a65594e16b4934e828312b9c8a9a0e1e3e94930e029b)
(b 173
(k 0x16ab73dd3b54ca557d4929c26e713994a9b)
(k 0x26e52b8a4e8abe5213dd3f4dc9dc244854e95a6f132521dc3ead69d85a9164b17c87a9a0cad1fa4593a8c95a9ba497a2a6a523cb71ec52a6c5f2f43f56a9d9ca4eca4e70f)))
(b 153
(k 0x43434df22bed38697b2b3bd3951d151f2a0aaa95a8f1309aa429b91ed326d4a4b97a94a1a24b4143529574a34858f0f)
(k 0x106a52dd29149528be39b4c9730cdf26c4dd0d418df0caa99ce3998e6f9ba831bea72929b80ae4bd))))))))⟩⟩,
⟨⟨(b 204
(b 82
(b 112
(k 0x3103dce4725da0c3d39c672449f23451846a7ca359a264292231d3a591664e97a509465f9ae2cc514f87c5f93e3d9ae1697646922a9)
(b 114
(k 0x3ed7ab328c9b2226d9ea8e8da42a9c8f94e829a678a6251834cc457234553c47b2a56683)
(b 110
(b 60
(k 0xb29726c8724ca70a71895adb0f16494e9f)
(k 0x311649f2845f92e2c824b253e56974539127393e568928d09b5e9426b8e63f91a0aa5949946262594352e5393a568e425e6208a3e0be9f2b4933b5924e8da5553120d0d2743cd071f27c6269))
(b 104
(k 0x1a67dafcd710a4190e4e94e2f9ec5ea1e5f98a1eac52f52917ccb4f9744194e799da1938b374ed62a344198e5388d9ecd74c5055e8418f46727d8a81)
(k 0xc5424f992bf13e48834c3ccd21c9335c9f4e996419925faf41a4816289f5094e5f99a33992205222891aad)))))
(b 110
(b 72
(k 0x9b29cda1e8a4a325cb127c19d2e5393e350bd4d93e26d4e49964b721a268da4b862569ae64a24262e735d364f96e0f1839b65f538c556a3482962448896293e5396e9d)
(b 112
(k 0x4393a569743394e3d9521c9ae249ce56856c347f1dce735ca28d)
(k 0x17e590e49b02c49134ad007d37272b477288922ca3423f1326a24a127410e7b284da3b8fe539264e97733512568539a69b2a4512fcc5124932b458d364e9525f95a49a251a55)))
(b 98
(b 103
(k 0x5954d3ca1224b727c910b293887a04592c47b2a90e11a595b93e235222b1a427cd25b9234b)
(k 0x314bd43c12701638f64fa3ab720cad0b182a524d97a48a1e4191b6b5470b12c9530f5b9bc2d60a5e9361ec692258ad3))
(b 90
(b 112
(k 0x9b2b4106a92b4aa6f27c4fafc165523395a349221b6391a50aa7)
(b 103
(k 0x9f6caa49b2b42b5b64f8b24d97e2d0bf41942839546d986649a4869965f9e26195a91)
(k 0xad0db4054205541a85a6b543cbb3141ea674d862b6d0520c41a0a914a56ac904d5a64f96a83548155a68327d424b94656936bf)))
(b 114
(k 0xbf1092e499b51310e0be554d86944c555392654a04b70bf589466493b2fcb720d3619d0707c839651f474db2dd4e85)
(b 86
(k 0x29d7e69204cd01cafc964f8da48a842fcba14e408f4872a86297efb10e5f99ca70bf44936699429f1680b54e5885241942bf17cc320522a90871e8ba498d2b7)
(k 0x10244ac4bd2fcc51a4a714e2e97a3287a91)))))))
(b 169
(b 180
(k 0x1363e89a58acca9274890989f5524e9764dd3159a0ca7a4e63a5e8dc14568d25992e8d9625f8a954c9746c4e9528de4c98a3697aa63d3eb141ed52519364e89d589766c854a747d4f98eb7)
(b 192
(b 110
(k 0xd91ec5e9ce4f89b605296bcc53932435d7a4fbc49cc341c43d4c9364e9424696e648faad)
(k 0x1ed52a9a0c912b40fec326d52369628297694a641cd7a619465899662c042453e58826eeb455d9426291ac910159e8a9ca7a03fb7d526d2c4979a8bd8495a14d2925cad44d42bf))
(b 208
(k 0xb72ec5999236912429528d945130bb64a0429b154b539416ee176ad89a3699)
(b 200
(k 0xc59c97e1087d44c2127c8d09323472b759e1c512249d244c90bd4067264976810bd4890659a26226b31f4bf2469a2ab0940d39949552b4f144d8a99)
(k 0x11b064a851a5d82cd3cb708566448bb2c4891f49d0adb1a6294a9e4ea1ab32dcd22c4b32ecbf0c94fa451b44c9c891649868d9767d4ccbd53)))))
(b 214
(b 193
(b 176
(k 0x59ddc692dd630bf29cd32dcc546867435661366f2ccb729d3b27)
(b 192
(k 0x53c550134cb317e4c5a659a72831264b9622634d5853631cb520cbd2c53ae70da106a93251a5096e4099a07a433ea1a658229f4694ea7c469065f94e6196e27c9d5e96291)
(k 0x17327563374b362cfd53d39132a8a969883e99253e34b304fd870f552c31d8a86bc56733712581a371f)))
(b 121
(b 82
(k 0x31c3ce2298c54f5046ec34d8c8a97a8f13e6629f039205525b95ae70ad1e94e3f966db)
(b 98
(k 0x6d1c48121e409b6669043d089229024c9627a9549f0aab712743c9f228da21e4573a3e69)
(k 0x21c99389120d3313c4bf36acc0d8fe6d9ce1ea9e5685a942db49c56b9caa83856accbf5b839cdab327cb72b4d28d)))
(b 112
(k 0x27c692ec0f66941d3722873b1c9f2d47b878e2a3a745e873af46927c1f2ee4e29d1539c9f879f46da8e93a7283a1a51d2743e3a14f1536d0743e228d)
(b 103
(b 72
(k 0x2ecb3139a7a7426abb6d9125993e78c3c8d2442b5b65991a4886d9153b2729603f4b4e92246c1c23a59aecc96d93a91a0f1f)
(b 83
(k 0x79c54bf41c455625f93e488faf109f8ea2a83bd41b5761e91a274bb2c4aa488fadb147a291a48a768797e3e9b711)
(k 0x6d19a87a0e6d93e3da74dd0f536d6a5697e8d02a882814e8a230906369129d93222b2736d07468f5454db3e8b51f4bf274f941c49d6a5e9f2cd488f4bb)))
(b 85
(k 0x3ccbf2a47d27487932328da4faf4692c44e8a92649d3fa62839ea21e9ca629b34aeca79327c9395c58193a1e2331f3c4fe17edf2f49327c9b3ccd2b3)
(b 202
(k 0x4d95502bb13e799428d0205524fd557a618d25d9b65f9f44c4b1455113ceaa1e6db27cb139cfe0e2b12f5114c4d2b3)
(b 211
(b 67
(k 0x1668944453d274c5762b50739c9f5995248a6c39e02499224f996bd10e409324f94254922b1)
(k 0x9149c691f4489f23ea9e8f873be4d24e5114c64e9b0bf8393e4889127cfa2cc9d24cd2bd0e741caa8f89d0fe4f8aeb33264e1ceb32649f34922b1))
(k 0x1eb374e53135cbf0d24897f110b3839cea7a4e4f922b10ad448fa48a4ef309d8393e9384c9f522bd))))))))
(b 174
(b 90
(k 0x16343cdb2dc915ad875fd1b59c2de9ab1a629d85fa64c5324b734a1f2f09f4a67615b79a65229887f4a56f37034d8a8698f314194e3d49b29c7ab146b993292dd3e8e9e727)
(b 110
(k 0x6f9a52914b7c8834a66e58c54b7098944419d83f88a989c4a1184859396e2ef271757f5ad6343d2f1b4d29f16e4f9f297a3e16f37878b5a3f694ed0f4bcd2db)
(k 0x5fa2a6702fd5323938b134a76830c5938a24c8bd349629f36c49d92053bc64e9f4dc7b4057a0999ac9d2f5354b3e4a15f986910adc3c9116adc98834c55234c9b62c4db29c4d97e834296ebb)))
(b 199
(b 99
(b 124
(k 0x84a52bd3d41c522b143c56906b31365a94e628a75fa3426ce2418a69497e24ea92b58a7d)
(b 104
(k 0xf547d4f2fcb334d6314d7aa37470dd2899a4e8bf29cf1284833150a20ca73c45326cc5368bf1cc533ec9c20e630f)
(k 0x42a64911228d15a5e9f4b7098c3d674e922429f20d29d2351f3c50d59964539625f91a17ea72f4b14c834afd271f5666d0bd2c53a5096a46858a748d1f54e81)))
(b 141
(k 0xad66ac4b72d453d225b96656a34bb056c3c534084ec3d765999243cc92ed1b6b1665d9622ed1f25c9d5398613658aed5a690b126c835d96e4492313)
(b 155
(k 0x24e9b2f4932a4832dcad2c41a662948b5c9e0256d145e9628098acd127b0a3256856b14c920cb32ecb70c534ebab1989b30f)
(b 92
(k 0x11ac93d53146d230f55fbe436a4652552ada8a6690264a622fdea8ec9c116f707)
(k 0x2fcb12dc9b29cc50b3539364ea8e80a26449025b82ce965b9a5132cc1d0f0694c5665b9425493a649a64c8fa24ebb4c4b72a51a434f12c489176d925cf55f8b348e1e83)))))
(b 179
(b 192
(k 0xa72c45e94e58c741ea9f2c69a88a629d923b5aa417f4d4a60e8a9b6a7894b4d395ad06bb07ad34bfaaa6248d312c49f699b767123789ea98a529d882a9af14c529b38419234d4a6d6c9)
(b 212
(k 0x246727ad34f94a45ea9a79c544756a5d95a5bb6d23)
(k 0xbbbbbe5674b56b46d1f48c325225b8721677b2ecc93493b5fd6b2457b52d134ccbc091b5ab339589693d51b888bdce6521ea5b8fb4b8e9e737)))
(b 98
(b 193
(k 0x19d3e56348d0746d2f29e162d3b3ab6b197727)
(b 112
(k 0x1625939cbb6752759c69)
(b 121
(k 0x56b6ce72a49f11b4ddce6d9f439cda69)
(k 0x2f4b12ec5da2249c9f588faa39e6133371a50751d7a7121e639768325ea7a3687c141554f228f61b2813e52729a1e3e86cac4f32f4f53f87cddd4f49cd2a7))))
(b 107
(k 0xf33dcdcc746cb110f98a0aa391a5da3a64966e741c0d2b15d8fa6391a48912629425b966db)
(b 161
(k 0x162c720cc535c0fe9941893aa52250af48e90648a8a7aa1e0b7691a4f55562aa722a20cc54c69a9296e26f157990f828c72c4d95863a9f)
(k 0xa6c9c5943d4741c2f6024d9ea26f0746d275898ae720a39cc52f496a1f05476d616e4d96654b9ca325c91aa8e72f45db1ced34841b4cbd3d493a5ee794cc41f6526c9425b922798c53cd1d2c5b6fd)))))))))),
(b 180
(b 178
(b 161
(k 0x28b650d329d6229f0529ea7639af492c2c5a0aa2a3b3f00fb4fa2b14a7639628cd4c23e3a8a9ae2731d22d4e4551d495452158b37)
(b 155
(k 0x12946c8b80a4355242ad20cb162c26f19b29ee9f858adc7d2249b20e9290a7462d739aa928e88b1f53f6296331)
(k 0x2233f4953546490a3280a8a1ee6e2fbcd0913a2b47d2229da9a622aad94c66a32ccd23485274b0cc67ef7)))
(b 187
(b 214
(k 0x75c34b108f5a9625ba94f13f41b54e628b25b83da2cca0cac529cb722a741d70d5aa525b85abccf73c54e272f339cf123ceb62a349498e7b94a3961a789d643494bacf73c5fa7d)
(b 202
(k 0x5d295433f4390b4511643d18a2e850cfe032c94a1e8aa0b52ad0d128d3743c5ce7ba6237e1a8513778a627e84688244d5d655be1a6d1377ba7a8ca86989fa2dedb55d6b594f34a61a7d)
(b 190
(k 0x11b0b0d1def8b44c9edfd6f2aea8ad6b7a7b0d)
(b 226
(k 0x52c148f3acc529cb71642e8759aca523d0d1bc3e2a8bf07d128d17e52962629128510d3d9624b98e5a84ba72c53ac8f468eb23c9b2c54a650c59ba0a63a52479ba758e54a4eb2fe1a3cd4a7d)
(k 0x98a935b58d214d452d0c94a6ea1ade52a367d)))))
(b 214
(b 163
(k 0xd323ccd26c9d2f4c51648d0469cd8a419726197a4d994408be27cbd3d946629ee468453149f2358e529f43e82e328aa2899a5285cd550d2b4be31c8d3143d1946d3345a98a75a748a89)
(k 0x314db394d70655b8be4496a5e88d62bdc5153a9a9ae479e2619a67e8d392a428a82d652472b47d30c8d3169b93aa1a261aeb))
(b 115
(k 0x11371194f305d07c9fb5a22485314a5119d84493f0591a146f9ee21c814348910d7ba4295974f18284a5167b22422b1de67d)
(b 88
(b 175
(k 0x50c655bd450f52956c9fa4294a1a55e636b063a7687234ac5553d3c6e6a1a1a1ea573b30626349b5a3686a7695d0492a629da52918c74951b44d3b48d299f95b90a5765)
(k 0xb99f53b3c52350d2b13762a5212162d9529b581f58b659dbcc496929ab0673a1a0e798c045f96b0d35d159d82d61a4b51d6348646eb))
(b 97
(k 0x13b42bdc7d35c30dbe6b95a6998aeb13b8698e4e94af3)
(b 205
(k 0x2d4b72c48f16aa731431d727d0c56990d31cd32b47d82852cec7d7994c2d48f7590611e5694cbf34c7d20e0a1e2c762a4665)
(k 0xf32c50523d4d4452948c7d20c9496282a462fd063ed244c511639629a9d69ba46c5))))))))
(b 204
(b 178
(b 82
(b 84
(k 0x833cca71ee6f9ce829e62eaf4a6a0a53b0c809be789eec5)
(k 0x30c4931423caa8e9e27ba6288a52314f34162623cc5769748d95346caa8693a3d90a98878aa68de857b9b8da222df3d5314de263c4c54e5da39))
(b 90
(k 0x82adcc33dd294448934cbf0d34157e830e74597e699eec52327a9a644a3a829ae20abf2dde2a7)
(b 86
(k 0xb131421d0519d7a618e7629af011052e98a8b0831c9620f6df62b4c434d7789867a8d34ec832851d4a5ee17a51164290e60abf2dc0e4da2c8f1164893148b2c4a2a7)
(k 0x23cde08a048b39cbf20c9108b2fd1250974291643d20a6297e41916650b2098a1d7a59314b70b7378b1314f641994720c5368b4310e43d40823d6a58c143b31437adcba9d))))
(b 175
(b 82
(k 0xb931d2b2b418f8389a56650c74aede9dae636a265296b8dc742b6266398aa19da40a622cb212fc8d0bac795a248e92e6c8da76a561b5024490d4ac8b2b5313c4babd)
(b 70
(k 0xb5c755b3dd0151c1735521531a3c4c34eca80842a279950e3a949da5ec8d33165378b2a2d4a5f91a1626396ea52346f2feef2b)
(k 0x24b7346d0d44d2b0758694a436365890d31c8d4a55b46e760a20fa145918a75206471d0751693a369022eaf42fe462a94e9d93a2e81550a4e8db23a391a1165d48c6d1bc492365689)))
(b 181
(b 82
(k 0x1ae7f21c9717cb929cad1533294eb70a77a9be5692ec52568e93653b1c89a026f8a5c4dee78a56bd)
(b 70
(k 0xc72f4df3dc246f76b9be959eabf3cc41a56629ead3)
(k 0x5f98a53878dcd5b8e96e2e7013de365e91299d4c14b7f4291a8d8b210d0fdfd1b368ba9991223b0d95cec29cbd869b65a9ae75844afd1d404c52f5ef23)))
(b 173
(b 187
(k 0x2946558d135350d4dcf14cd1b07d49ee642a6e869bb6b018b552a9971b274eb3c6e75308dd5531b9a1a95cec18e9d25cb1bf840dfd975dd6b1d45f55e6e618b52dcc35ad3b36ca786a3723)
(k 0x13b3147d2f46509dc86eea0cac534fb1303ee0e2695a4a1ae6f26cc30b5449365bb9e46eb))
(b 179
(b 187
(k 0x1634d12b1dcec2356a6991247962eb075b58a591a669da3689a56b72667b9d66f9e67aa9c50e5275a7629e365de568985de872744d6e7d)
(k 0x2cb2b1a73b60d6b54cf51365389b2fc652c4b92d5a6449994ee56eb))
(k 0x7d3ac1d7472dca77ac753560d23))))))
(b 192
(b 178
(b 82
(k 0x78dce934f06fb99da5f90f5343459d0daa85cd55ea62879a7dda89a5213ea70f48314d1d31473ca5133d9142fc722496e628a98e5da8d252869da789967aa9262a2681)
(b 90
(k 0x5ba0d01445290e78097ec523cd30212a85e0d90a5b8161e828afcb72b43ea7)
(b 86
(k 0x2036553c7b9ce6c9ea4e9162d65ebdde3350a7789ae7398a7993e61d2488a9aa7a0a5ba529dad69ca3a3cd3b2c4aa97f4d2ad6b416ff0d)
(k 0x73ac491292389227aa9c9b20cc522cbf0f1c5ab6459da809942d54e314ca5890605ab138862a84b11bc9b20c5a8de459c5025ba7451))))
(b 187
(b 214
(b 179
(k 0x19d17794ade1fd651872931cfb431b43af62b7cad990b7a8a6653861d45d6369e61966f22c9730e538b)
(k 0x5866ef73cce73c42755694ad66eb5278aaa11a5507d6191a3a94acb374208fa5b8e255a7452bc6e701))
(b 226
(k 0xaa9e27ec040bf5867aa1a738bd6852d348d1d4b729d3b0bf14d6e53a765e96285bf8b74dc752f4fb0d)
(k 0x15586d0d994cd296ad5b0a5b9a56bf8fe9484a6870d40505684fd20a86aab2bbb9f4ab0a4cde02829376b49ea677f86c8c0a580c36fe9599a469ee7e9554ac5ba948d1fcfb3b)))
(b 175
(k 0x2347d4ad830a595a823e9ea9ca022fed6c1995234ed2910d3a8c74850d429a69586d46cc531cfabd)
(b 181
(k 0x31c7982354f0d2c458b4cbf35cad1f6a653314809e66f98a4058e9595a650bf6f9e6629ea16ea72fcd37ba6c10b338683eb14d37ba56bd)
(k 0x4ddce699bf012d634d354d8fa9d94e292530b7a4a6f013d6a695c3453a2a95aa61d695a6d39242c5aaa4fd4cf58683d4c59aa92a3a6d4121a5a9ea1f58b532f602f3)))))
(b 208
(b 84
(b 178
(k 0x1e25313b414c5299b26fa270120c7f18a4690a8b09d798da3f9ee5691a6fa26a70ed44d7a6595a6198a7d)
(b 182
(k 0x479625390a4d97a1f089799868e9ee8295a1ee893d51b62890bdd7a7d)
(k 0x26f6175a532b073c8ca7012f5333d4f746cfd0f13ae4694a2a8d9ea7b895ca4f52c5fb1d058a95a6799be568fa1ee7d5ec441f57a8e88ec6d2130cbd4d499a868dcaca705)))
(b 60
(k 0x8d0fda987582c6c654dcb794aa988946846aaf09405214545561294c14cb2b256809ba7b90b232d64555732a3a90a5691c4d0b)
(b 36
(k 0x2d45d38b34476469d9fa859b422c3e9196e75062a863a54e1675a564194e8d)
(b 178
k0
(b 216
(k 0xa19425512b1f436189fa451125d44c2944b5fcfa4eaa64290407e268ea6a9da4622323a98474826d10166a0a2e91a89996560d)
(k 0x11b2945d27455246750c546882924a595994852a610546994451b65689))))))
(b 178
(k 0x4545b9066284391a592154e8e83c4f55396471244831b4424534286aa67d0629be3a07d4e5e9e618b01224bd20c7b9e23691a4ea9c8a14e3d30d13524ad32d1d2029cb14fa81)
(b 187
(k 0xf395cecf75ad5315348d3aabad6898b5c4d53aa8a9d353b5ad1b6596f78a63013d42df0191b1ea9a96bba268dad655d535bcfb0d)
(k 0x525ce92a2b231cebba7661a4a8ac24df48420349bfade89891d36569d8fb0d3d42aa80a04fa0fac3c35095bd5744e56f3)))))))⟩,
⟨(b 90
(b 127
(b 22
(k 0x2365f3d430dfa78830b8d1646cfd36a84971ea0f56192ec922ce24088b434f525cc2ab2742846d7790d3d43d46151916fd1b592b5055cec8326e1a276f31b4ef4a51b21af53c4e24353b46ca2b3)
(b 32
(b 100
(k 0x6f78ab475314a73243d4ee7e9d664ad46191609a8b7ea56bf)
(k 0x6757f5cd991346109daccbf54cfd5fca2c918e3a99295274350c31087a4e96a5f861b261eaaca71fab55fd923a8568f45aa3679a770d40c9dbc56671))
(k 0x1eb673b7331b0b3288c2409436b04d5994256cec1c55a2496695)))
(b 117
(b 169
(b 22
(k 0x11695aed1b30c1df1b28d926107ebbd2e7aa1a638ab619c6710869fcc341aa424b73a99fa95871a2ca923c9f1ea71b0ed6a1)
(k 0x418caa93244d0e3a991e569da369aea10d73bd563f95232883134c10c9559c49b1944224865144c526c499f8832ccc13a925404d730d29384fd4ac7798e1dd5a3a87acc50d3f5864fdad421b))
(b 99
(b 22
(k 0x4ac6d779e27e83622a84751ea869e2369c64da0a7c9c43f5aa4198a7c9c6508c7354e37893620ac126cd538d533e662610e5869fa1ab0d3f4f97a90526de251)
(k 0x434eaf53b4f91aafd10d3a9baf11ea60855bbdaa508e54d92971cc450a0a7c8a33f))
(k 0x77c0462e068088b1ddeb6b3e4ed0e394bf4dd072a84a9b58619fa869a6a10df34c16a99495a202ef3c4f555871a1aa93d4f9124ed2768087ac6e1a78a867e83)))
(b 107
(b 169
(b 50
(k 0x4ab1d0d2cced038bb52a60cad1b)
(k 0x134652049512b1bcefa79c4490ef4a9826a98a8eaceb1850d1c45184538d88698e1b46c5538ed6194c11c4a90b45359c18f4f38952248c2959588418f6b8e9162a976289673f))
(b 155
(k 0x3c516c709cb561a76a2271bcc6a9766398af9)
(k 0x1da869aaf3414e32a671a5ef1069c34c779a0a7c8e532dde788f1314ab394ef8a90d3c4ed3e4519fa0c13f6abb4c738dca7e9be829de4243961a76a62d5344c7798f34348312ae3315e29f)))
(b 147
(b 169
(k 0x254a91cc9b2acc9154d730455942142fd37a1a4d91b3091b6489528d16c3)
(b 155
(k 0x7ab1ca72ac29dd614e9b7ab0c64880a5cf575a8282a2270ad43d5f2c5)
(k 0xf53c4e3146192c3559427198e152ab314a322d6a314f338d3e156b5b24326d6629c2b53051b344eb311d6689fa789a663878b1d8b15)))
(b 157
(b 155
(k 0x9d98ac92a48f34c93284a735c3b556c303d30d361369730c8f689a6bb286869da25a977c9c63b487324550a2a5d553b5a29b38e02829eab5)
(k 0x1013b4f516a69c346ba7a868b5a52b569886b0c5ae5a618b5b55e6b53acc4768c3869e27a9c61255abccd738cc339c540beab619de5d9c6fb))
(k 0xda9f34d1b3d4c338c30e1afb2568d9767a9c6e7))))))
(b 98
(b 84
(b 214
(b 52
(k 0x5abd4162eb7d9b27ad14f90e78093e7d9623ed9f192b439dd63aa466794e7c9a69b0eb95ad64f89f679baf3)
(k 0x256712848317c2d4be0e59e22c64b587a22bcc0f5ce679f69b05ab7cb1474f32f52180a1a7c86ba6cab1dead315f655))
(k 0xb9a560b60d630bb789f7231826f9fa7d8ef6795a4d9ce91c6c95))
(b 76
(b 127
(k 0x90ac49535c1ce7b5892ac716b7c9deb50822e8629182e8d8da1085a9f)
(b 137
(k 0x20b6b3bcbb0f1a5a563ac54c59d67cc8c3e4e531f168da5690b9c22d7677a365e8ea59becfd0a77a9e23a9de16b5dcb5f62e9fa9f)
(k 0x2ecb51b4931ec1f6bb6b96a1626aaec75739a69b46c9f31c2f5264f982559a63849f5a9a21cec735c5f27d76df1cea9837aede275863b9c9f79a36779fa0e4b30842d1749f335f6ad)))
(b 100
(k 0x18ea988a651746d33c6786d2e85a2aa46b5334137015e8395ded93ace15a99e11b72b64cf5992a75)
(b 52
(k 0x5a9768b03daedb25a9be6d21cad2145d)
(k 0x670535d96a2a8162b58e6507c85174750c754c45328aa2ea363109b5d96a2a8453698e6693e1690a0b1638f4ba2f4ea290fb63aa60f9828d84db5cb531cda21)))))
(b 114
(b 84
(b 107
(k 0x12350cdb104fb255535ccb386a4fc35a19b2a3abe99a9eb1ae61f27dcfea6246f13ec3c6470d514d93bf16554acfd0455fa79dfe7691a9699b0640ea61aee3365331ec26e663dbc4a331f163d)
(b 137
(k 0x3175309787b26909164dae6959b69999a0b1f67a9e24550d39cf666cfc434f15ae76c1abea7aa60952ba9cab1ec719ce879e29b28f163d)
(b 147
(k 0x78ccd2943478a42a99462f8da4ba1a2d49b28e8a573d43c4aa7d9fa7a8dacd0c5b9e522e5c651a1ad7)
(k 0x58b5cc30db799e2e33d4419627a8d147511374d516a5192ed339a1a2d4c33ccd13ec0f61e909b62bb9c4a5ce8e9e678b5d36eb))))
(b 94
(b 68
(k 0xde3161ea6dc61e38b48db2b99ea7e9549f)
(k 0xad2ea1a3298b174aa3d49f2c44f8fe51b64c70585a1017593f8b376463f55309f6c9363f85d5698e5186c550b415ae77d90e7e89f35cc74cc45788619ec9f7ae2c7a71))
(b 86
(k 0x13b0fe4d8d41446a17f869b2e727d6736c203576cacef19d8f41a8921b25f8d4a33f087b65ce21a71a6ca32c4a734dd66646e86b4f57d6b041cc827f32416a4a36717e4f93663a1e8a9be99e2de323)
(b 104
(b 76
(k 0x8a9cea39673b52c6b93e5fa8f8b12938d7efd0557986a7aa0298a863685a38dfb9321a17ee334cc71b5e26c9b673c8c1e2d94f84fe2ce73d4fd43933405471ae73acc27de72b3f5363d)
(b 70
(k 0x1a2972e4d538cbd31c22d1e41ab4f504141a56d912b79a027e8a6788eb988b67aa6c91805a6c20a0de2959fa779eabf)
(k 0xb96f9a60920b5f8836cb044385fcfc874197a0f45502d36478a44f90e9d8f64994e478ee7e86a12978e2e4641)))
(k 0xa31ce79a6d033ec22c6a2a8fe5684d8d53b27d6b86e4c3653e478c5bcc35f1695ad63db9d363d)))))
(b 94
(b 170
(b 78
(k 0xdb54b0cc733ca336443ceb309526c99eb9)
(b 50
(k 0x15a63974c9036759366f9c4d933c5c9842e5679db06a398663abea5ad681)
(k 0x172ab204309029f31ccd063977323accf06f06a584eec29ca9aa4d1c18f032ed5f160db2eaa481284491346d31c2acba60986e621)))
(b 146
(k 0xad2acdf33c9f10d31d56439da4f962316bfced2b1245556974173036f9d6679da7515355962172ed38d5a81)
(b 194
(k 0xfb1521b2ab27cc733e6237cd933d1610eab31c9f8687dd3c379e6a943ca120449184f95697415a639f66c97552304b131cd9394cd3888a2acc22c5023d)
(k 0x9f31ccd1e20f1679d66d125d48d931ccf78dcd670e331de20d584a7ceb31e1a1beab80e2c619525c96607181a7f7f59d7356bb4bb3b))))
(b 110
(b 74
(k 0x739da7793e7db64434ef5ab3c8690377ace76afca9916849827783856acf36c87334d7304eb0c17c9eabf86d2d6309b1ecac136515a92621a209c45d0b53f4f8db5f99b3b)
(k 0x87144bf0f44f8350f421c7a3523d4f92f3b388c25d2853f0b47527e1565f93e7399f930cf7a9f613efb568f4e2168f52622ea1aef36c08f55bbc9ad90bf26b3c9b3b4eb1b))
(b 100
(k 0x3b417f7f76a373b60d235ad531942d50d8b52c4ee466d0ba186552fdb68a9064f8ca2fcab2f4b53abf52b)
(b 104
(b 74
(b 117
(k 0x51a6ea436d0e41aa67d841a7c7b25c871dd82211019d99b3f2140a33b789f72304db746aa583e1fac1058aa75)
(k 0x379a6c10c329d2b66bac752d4c70f5a590d8d8aa3ccf19da562e47f1d4c57eb7c277014ad9aa593ed9))
(b 78
(k 0x3bceb6093636ceb1757efd16a2f4c12e4c56fa121e6c9344c74d8f138ced48ceb43438e62fd5fb74d9)
(k 0xed4ac655ac36c55114e23285a1ebf55352d1b0438f5fa76a969da564fa36114dd409b20d487364ad1da9587a0ef0d3b4f14f9c4652eb0427cbf28861bacc72fdba85)))
(b 107
(k 0xed3ccef3acdb3c56b52c4d46cfb04795442fd48d2b)
(k 0xab3f46d29cdd12e539ea8d836bd4f14fb7c1d5de5a9727d9b6d906f9549f7ea7695a361e29f36c36e768d954256b96b94b4ad633f54d5a82cda9b))))))))),
⟨(b 117
(b 193
(b 99
(b 222
(k 0x2147d24e97a0e5aa3e6782f479b4508fa4b91e44a5a3cb14b1042d364e7ca7e3c54d7a962a7)
(b 215
(k 0x11a4ccdd6741d1f53c97c6c536969dbe4bbad654898a347d244475d6a6b98451cc6f2c4bb03e58a16cf27)
(k 0x2b75152c989e33f0b7468d2489123c8539150a12f313ed9c96a36a59f23c54b56e4e6126281a3e8da127aa5a4714d93aea7aa5b1d)))
(b 127
(b 201
(k 0x44b242c9ec970539f4de3f91e4c97a6d4fcb306f78a3e59ac50d)
(k 0xa72850a4dc9c84a5a8d9ea2972f47e0625a851ec8f1f5532cd0d93d54236a61426f35d2d5d64f1d07d7a8ba6e9661eac91651a11ea1264af2c4c529c1dad4db63))
(b 92
(k 0x7a84e50b4d434deb4a9d2d2c49723c2e8de49a5a25b615d46d28509939e21529fdd69641cf19caf42f5524785569af55384523542df06fa69825897a86a626691eb5)
(k 0x10adf4b4c52c6338b27a9f2a9898aeca1115494364e8d8a11a4b71f53116298d8e7f070f64d92e3f926059bbcbd0753d3f21250927275e98615e8f26d2725c368f64ba85befb))))
(b 103
(b 201
(k 0x5eaecaf2354106d9aacab8ab6b4a46a0886a84b52c69a9106f6cb6cc51eaaa9e265a1a0def525c7b4351acf)
(b 165
(k 0x5851d5c54103c71b279a9fe8ed342970d5351b574ff9aa930716982a3e5054756d3747e3aa4a7c629798ea92cf)
(k 0xc55247b344f124a8e9fea4cdc20eb4a93354d9051f5a23d98b1b11d4893e283054d51d6da0ed927e1e29f11b4dc1cb1a8aba82a4667a830d)))
(b 121
(k 0x26cbd2d46f9b25892e7a99c286364bb6c3d4fe5a9465092e58b3c1151213f509e4971baa93ea060d6a9224a3184d91e4974680ba57508fef54dd0a043468faa91fc509322851b1f1e4da9f)
(b 175
(k 0x19d7a4fc25491557da4ea796a688b13453f5a63f1b04c69a6b3c53e0ff0967a0ef5127509a2a6ac21714f8fe58c9d2f3d5e25ac34283016f8feaaa1a0a14299d7ad9)
(b 112
(k 0xfb1354ddf64da5d4127d1d1f64da3a6893e5ac344fa1a4da3af525a4784b99c9f5e96ad904fa4582478ca5d886b3d0ab1)
(b 202
(k 0x93c6d3f1d131428da38844d353ebd09f9757a3896a424f949d3e78ac4508da4351a154f12c566cf)
(b 211
(b 76
(k 0x7da9a853747416b5336952849f2819767aa6c1b307a5a36a7a8e0fa999b84c9b4970d69f2ec9393af424eb34f9326b9524b9425a922b1)
(k 0x237097da3c974743d5464b942cf2d444d0a3d8f2449223f96ab1))
(k 0x36c49d3f1d50531078a7e3a9ca629aac45da460aab6b4a624993ebd1399ba3615398a864efb))))))))
(b 103
(b 99
(b 193
(b 222
(k 0xa6aa3272aa8fa5e83a7e78b7cb114d9faaa6596292a0e78a5f1503ebc58a1f2c52c69af5)
(k 0x8acfcd141d3747cb317b3e62ab59eaa7aa278a3e83a369784ed4c2a7424ed9c9b40d731b23da9b6923e4f55))
(b 165
(k 0x9bd358b1507d62ab2a69623d9b33d0c54be2a8fd0429e86d2e6eb182773b53204bb40d0d939fe3fcf147d0d3767f1d)
(k 0x629b6aeac4b55a4ff37d595449b3443e84eb460a1a2cb8ea2a3d9671b1613c49b18c6b2c47baac342768268a3a868a6ac433a4aa6819a756b414362ad9)))
(b 171
(k 0xf157b2c33a36619966da6c7b16a7a8994dd1b6d90ec5)
(b 108
(k 0x272832d4cf244e71be8da72db01ecce49b66aa588b178997150675d96678a265b9866286cc550d4d52947d394286c99d391ecc313f8e9be8ab14faf5)
(b 180
(k 0x8e9a31537ccb30cbd46cb1314cf22a6c97659ad423abb6c96a4c91246a6e8d966db)
(b 90
(b 111
(b 225
(k 0x11547d3b41d4f2dc439394a4aa4da1a3d5294896f3f086649363d89a6ea721ea918691f27)
(k 0x3d49b31424db27a85362d847b0c58aaa44a6c68fa368aa728696c9f9366788fa5f771354f46caa8396e1b33f4dd0d41d237b))
(k 0x1b307454993147a9361bec6c6d1f5a48925d376289c844c52dcb3475b23d9e22731b47b6c83a3e7a89ca1b0793a365488346d0d245294767e1bf290cca1314f34762ad1))
(k 0x146df2f493264c345487021697075d99220d6661b44c509ca756a4c9766d8332dc7d304b32ece78a88398a59b4449d3a5d96eb5304c336ed27b))))))
(b 110
(b 179
(k 0x5ba7d153ec7d1dc7f23cdf3648320e96a727faf4345063d9714dad42bd2e0f6af5a9622dc9b4753ecf)
(b 161
(k 0xf6cf3449f1b4c5049be5392257a51a2a62ca425293a7d9ef519eb1)
(b 98
(b 204
(k 0x314cf46cd717cb1224b704dad4b2578393ea4e26c9325cd25893e5bd3433cd2579423e96e7b)
(k 0xe347164a39875de5eceb167ca1e1c64e4a4cf27c592c4f549e9e6d46c1a696a7894d3df296a365b82cadc8387835e526291c2349f3889b27cd23ed34b716e3896a509ee4f53))
(b 197
(k 0x67ca4c523cb10bd62926479625b03ecdd7a6b962678f65b98a971b6679ae439ea3b906499a21ae9321caf2c57a09305536439066d1dc24e36949cc39d36479ed6a55)
(k 0x935e96a590b5479124c90e499ae35d62e709b5a8f6cf)))))
(b 124
(k 0x1868d35d3243926a928cc10934da1eb11124fc4d9061699e86ced63073948964399667a1b270e64486fb150533dea869544a5368d92e869969146ad451835d06973d4db4353612738a6d62bb)
(b 96
(b 121
(k 0x6793eb543c7b334b121427d7a589a44795e11ecf2756a5e90e58955130873697a8d92e4094608f739ecd13d41ba528d91e9f25d527d)
(b 193
(k 0x27d5ecb11f3e93658b0cd137c1229b4699eb50916695e335be126cf20dae5aa3a122852740876793a5eb19f27d37d3ebd)
(k 0x11f54b0c1f53e489febd36cb50975e8f6659125aa1a7a9628303b9eccf26d1b618cf26d6a1be4fa5c4e5a30d1ae4f8da6899a4dc6d7a35c9b27c731a49158d3449d2f47d7a7a84eb3d625da1b05)))
(b 180
(b 112
(k 0x7b428aa5d88a309e33727424c9f29ac433cb5aa93e33c9f2d53ad9)
(k 0x593e9025ac6c62ac4162cd9d9b24f93627d05364cb35cfa03d8d8f6a9a2a6c9f4b562aa46c89a1967d275064549f37c1ce7b409be8f9f4b562abc137311f66e2c4bd20db2bb))
(b 173
(b 188
(k 0x35cc12c4bd0a19f8da3653a54ad40834d9f5865e9b258aec2f5066ca0a589361f58aaf)
(b 98
(k 0x46d7a3d9fe6bd1c2dda26297a58c9c1bf2935cd15e962628c54a4d90b122a441ec53c5add6b3f)
(k 0x49ac49b344c511a48ad42c56e4b946579b2628c548c915a8b11ae849fe68af4db3d4c5062b9d1a44922b5b399c315fe162b728ca12ee7e79)))
(b 111
k0
(b 187
(b 99
(k 0xe2d926cc1414489765f1825d984a9b14b70c5579fe18aaf7a9a28d862cdd022dcbd1b4cb30cbb9385eb447b3c4d926c39d2dc69b67f9a27ab167e7d)
(k 0x9d5e976cd2dcdb3fc0f573b14a33e9964b8de5eabcb10cf4b97a58843576712dd361ce9b2f4cf2c652d7))
(k 0x1868f2bca309d5b94251b3cf33441528f579464bb14334814e9521ae832448724d5e5192ebd)))))))))),
(b 159
(b 112
(b 194
(k 0x3eb044d1c48d524b5444295c25894657b169d1b2ad374385ba9e9aa88c3418638b56de5791a6ea2268cc4439220baab1a52a4e96f5796a689152d5093451a1944112a459a4512347d2bd4acb)
(b 214
(b 146
(k 0x33d17190a551e32a495e9ca2ae10fa3d88a4692a438de8a96a1bca557b2c5897e2330d384bf4595a274952bc8d29596e5)
(b 98
(k 0x52a7d82d52bcbd31cd74640d2b16391a5aa1a22d4acb18e479ae52b44299a25896a0b2af31cd12d4a51384fc9caf20873ac5313851e196af114eae5)
(k 0x696c91627cbf2948b165ca3d85face362a95e7d21e1c35d394d19fa4293911384bf2b40fa4e87b2eb64c63622a3446ab63094a328fa3884ab990f2b531434a549caabb)))
(b 114
(k 0x4dc8b57cad04694517474bc87a4e9c91e7fbc4304d23889a1824949cdd1a52a3e8a34b)
(b 204
(k 0x72d1c3647a4eb0472a5ea39c25fb7418e95659c24887338cd905a964a571b2ce14686aa94c751cd14dd3b5b03edbebe5897e689aaad92108d1d56aa59a259b96d71b)
(k 0x2964ecb38537364d135465d2c7d2756f)))))
(b 94
(b 210
(b 102
(k 0x4bb44d26caeccf32c3948e0afdfc7a8165ac4d52ac11eb1958539a5966a92e3a8fa1e8dac1)
(k 0xad5d996811026382e9bacb31d62911769099632c8f434d53753e6095631dcb2721a2ed1f3895615ab12cdca0ded960856b45ba0de6e93ead21cab364cf1f59669))
(b 194
(b 102
(k 0xd12b4b135415c6f3556251a62c1234af33c1ec3d4893e2e9122c44d25ca7349fe3291a3e8911a55ecb)
(k 0x2de9fa2ad930cdf182689866399e4558b658d99f88ab64d1b19a44458e0bab14353f334d13746eabd969124265a8a7298e6898727))
(b 218
(k 0x1b3652b4cf2c48f3742b5a26199e19f53374e3659aa13993a5ebb32db26909f589825595e910d11257646982049205625699e53b75966a8daa5)
(k 0x7acb3c49d384e52c4d53441b365b18fa869aa149ccc364e1554abb1b4445a258868ab4af1ec9f659ee6f9c267986dd))))
(b 103
(b 214
(b 102
(k 0x11b2346e93a58a968d865b04bf46cb10f80d63e8b274975d9a46597e2d8e66a8695d8f67d11b6c9626a89aa751b1f596810c1709e26a96a6888fb65193c562578464ff1f3c57e6d)
(b 82
(k 0x15ecb4e4a323cd535cdd1be8caca6b9babf)
(k 0x1969d06ca04af2357665a36550afc59ba609662c6bb32cbf469122d24b3dccf37d3a8d9a417e8d5d982208c22a9026e94237d3a8dc9c164cd1153a6b8aa6e85fb5cdd46d1a91)))
(b 194
(k 0xa5354a4996679563e97e60c446097e67a1a68b8449c9a23e3e56a1a6585aeac8d5947d47c22e4246b054ad9)
(b 114
(k 0x38a348106cc7f32b5982692741e251b5982a52c693ad66081b2358fa23995acd23656b5285fc64f1354a5444fb4306d2681e8d36b5297e4291f28d39484f73c4d5444fb4b)
(b 204
(k 0x1476656362cdd1b2529028db042965e8698e59a364693a6e9f44e8fa579662aac66e846b64d12c4e108b468fa08d33d1d02cb354b53754b6b)
(k 0x2956b4ea6e938da3e878bdd112d4cb5ae966e826d1e3681)))))
(b 211
(b 58
(k 0x11b51d4a939223e9ba0a560c3696810b3afad646ae632d6b51e366ecfc6c9621a5433047d52aec589965a9a26f836b64bb384c11437296a88a3e98ad257ac40de8121c7f588facb3454b2b)
(b 67
(b 102
(k 0x17671afcf1444cb1465d97e5a9121b49f28c9760b5435dc273a121fd3f20596989e2b1)
(k 0x11f166609764bb64f132c5991a7290aada366e88f2357657afc9d09d5199658a56709aa910e1519aa57886a7caf2857e7d))
(k 0x1f58f1664e92221ab35accb2764f2b0b33e9ba27cb52c53a55a362846d33c912acb10f167a74c393d4c27d7e6c9566f93abb)))
(b 220
(b 76
(k 0x34cac911662fc7d3065642ad66eab7272562a8fa810456ef4352cd227cad23c7d939bebb)
(b 102
(k 0x17f11384cb31caf204bb06da5976a1ad6ada362fd112c4cb95b9446cfa102892be5620576d5)
(k 0x11ebb040cad1b6095e2351f30576692849585fb0481469ba5d90b2711e5e96208158b95826aa443957a6c9aa1caa12ccaf5f95a7d)))
(k 0x16b15b8fa6e13e7d2769613f27b5aec9146c067d8d3a5d9a56f1b51fa59228d859d2d5b16a56a74dd11a4e91ebb2464f53))))))
(b 194
k0
(b 161
(b 114
(b 112
(k 0x49d6f4d472a2a436cb435cc3de72879398a91e39d1572d4c275624694a1b321b28e17f9c75b)
(b 102
(k 0x8fa59347d26c93ab687a46b1a969524628aa67fa963e8b2cd54b3047d3fcd2a7)
(b 82
(k 0xa786e2d6b49ca358c9f028a7cc728ce2136b34a90d47d4f4b)
(b 192
(k 0xe37f48cbf11434d62719be63a552913948eb686854e3f0d22a9c9b10d60a464787bcf48f454e25f9374b)
(k 0x53abd2354c29da2948e3632c65ad231a29ca2a9f9ca5f9bf53c589cb05292a69f91e951c44d48eb65dc3de7a8fa9d6b3046caa6869c663a569669)))))
(b 210
(k 0x709f4a551c93ad6628fb3f0e1528e250859b85213e9a24898a07190ac4e53142055a6294ad14ed4c869621ca86d4c6d304e13492252831d5a57c34fa95)
(k 0x48495093c35ca1eeb1394c5346426fd4c3961a32d4b3f10f4aa86938cf708a768a342858e669564f95e93825646ad2dca516e6392a5998a8d689fe234f7294bd121528f69c97ecf3fdc35b)))
(b 167
(b 114
(b 129
(k 0xbd0b74e90e1b66f4a92eb123ea5894b5c95434b72fea696a46a3a2652a6c9aad24b94aa7)
(b 137
(k 0x15b4d5532953f0b629c9ba591a4aa470d)
(k 0x13671a02bf0d74a5363e94a5398614aa75244e6a7295fb84d309529cd614baac850d3d815693554c46714ead4353947d36db1363e97e5b94a16edb2c4bf48e1ae5)))
(b 129
(b 214
(k 0x47c4326259c6ccb2b4b75ad5b08db5ca52546ba36b74d8a54354e62a349891a4a95add102bb85e9bcc52cca734853ad4b148871254c5114a79394a31c4535ca55ba1e9d)
(k 0x53a958f046add5b37732a584da944d244b356d4b376d6b1a2632cfd231629c8da46a1a2c5ba6c94a95))
(b 149
(b 214
(k 0x52d7a61b34a72dc0f71539696af374484de8d82757a5bb948d3764e1ca7d23e2a9f09d949423e9664687d5b95ed72969c96656d1a5796e2530d6eafc6b96e3692a6e89cb754b46d7ea5)
(k 0x2b6b5a3691a041274ea7cafad8d92c69652a54bf0e586ab69491a6296e5f9b26e8550c19393a5994a18b4eb14d730cbf434a532cfb5f09d3e94b6b8da273f))
(b 119
(k 0x2a68d5b92acb11b2f8f64aa925894e27f1b62b6cdd)
(b 179
(k 0x49c4fc9d72a4e588bf6ea73531534f5b60b59fadc814c5cb1b1965449f0c74da55b6484956ca3e2a7274fc524deb10cb569b269a55cb4b)
(k 0x93ab66b94a9f82dce537d4cc5a5a74296d6d0894a96a71b14a7298add))))))
k0))))⟩⟩⟩⟩,
⟨⟨⟨(b 176
(b 114
(b 82
(k 0x8ea934b49cf54441372b6b9a7291deb1a4f1f24f2f38c8ea7a6ba42879366d89cb5e526a9a65c9f23be3f5311fb1a6a94a127f9b65c86cbbd5d87a9695adf47)
(b 112
(k 0x2a8d3531c4348caa3a1e978b20d2df2bcd935cb53442d5b30fa9a34266ef37ea65de4ea3a1e95)
(b 192
(k 0x475364791a4ea5e349944d51d4ac494092b35cdb2fd21276be94b041c4ef364ad37cd306fae54e779a669bb8c295)
(b 72
(k 0x2971da4a3f530d17794e699be2561a71199a528ed4d1a13395e6563256909deb1d4c6d52d023e51f56c1a28d77a2333035409a26fa3f2b4bd2b77)
(k 0x9d1c5471443bd0d99a528ea428104abbe8e8fa42252f70956cbbcad38cd737caf23f21a9d8d2f)))))
(b 94
(b 129
(k 0x4d5053dc3dd62ad434df055a5d0d349724895ac31eeb7)
(b 159
(k 0x25eb1659a449d826184752e589133d47cd565a8eab038e3e8b2acf7619626a9b215397ade6f43c3d56f4747d96af)
(k 0x57b3c28f8b54d5e938a9abc6d474b19088d334af2ae56c30ff65a4e6d8b7cad2f4cd5e6999b0d)))
(b 159
(b 214
(k 0x47596b19f4911564cd635aa3e3ea747509d154bf246eec591a5a8fac10ea0b30f468faa382c8fb2f1d422e5e8d51d5eb7)
(k 0x4bd6e57a3e3e8a3a5eaf36dec6696a9389150d8f4ccab1aa55c9d4760a041b36b4f51a4eade66a6613b778f834ac4e33646b96a911f4b760a8f2b))
(b 129
(k 0x91095a8553869be4ba34d73dcd31d44ad6a4b98a6f9a65696e2c4b52dea69d)
(b 119
(k 0x11f57a5f7b30452e1a94856cdac193ac699a1ea3a0436890abd3935cfa87843d6eaf46d4c7199602d4961f4badc22d6ee347c6d4699a588235b669244b52acb71f5832b)
(k 0x2a6d734b0527284b72bccd0275a6d724ccd609565a9425796f2b))))))
(b 141
(b 179
(b 180
(k 0x14360d2f525294ad331293ed4c2a5c67b99e6f90e5a85592f51988e32d5633b)
(b 192
(k 0x9b2c4c32d41dc9b5dcec719aa82ad6a6a5ebfa5258afca89791dd45535219da672b0b93e9766096ac90a8ac4bf719526f9a255854afcd12ecab3048b6184eda56b1d)
(k 0x12d44c54eae95ccd291761bf3b5dc7d8e97208d61cecb595a2611ebb2849b2d487414b15f817e91bbb0e348fa8d2e4bb2c5932f)))
(b 189
(k 0x7ba5cd91bcff37ccf30c4b99e619ff292b4938a5b052f8ea4a969e6689feed18d4b5ee92a7a3799e61858b0cf743cd98e91f43de625dbf53)
(b 194
(b 109
(k 0x14711156a3299a9ae347d294f45f8d29992207f5ad94c925a3fb8c9593c143f81bd5acd5a4bf244a32d5c6748e928d19245ae08754b34b5245871d)
(b 119
(k 0x8fbfd2543c9285dd53273e48d2d63a7fa5eed25cdf414415474ee32989fe94a4a0ff494bd4703fd271b3b84a1e2fc7f3042fdf2a389174a3448ad63ae3)
(k 0xb546a5c0fa995c91a5ab8c25dfe6ba4a8e96a6fa0a11d425d287ced77276c9aee4ac9dc6bb0d982b44ed)))
(b 129
(k 0x2b622968b18e992f71eaf34a4df1475d9e65c96a9498623e61a9cb53ccb12b63a6fd4d05)
(k 0xfebf1ae519866796b292e47fbd4f712d5d9865a91a187297fa5c3dd3d6bac414f1d464b54a5119d9728982fd2234a347d2e4b197828d7e8d264b92d63e0b93ea64c12d4bf12a3ec764ee3)))))
(b 127
(b 124
(b 109
k0
(b 90
(k 0x24f0d21a5591235926379ea3f92e17c893d5461126f3fd273d494c354ebf0a394a563b916129969fca33cd0fa4894a2e6a4a5334ed0f22e1ab5)
(k 0x5c8fe86a6417c7293a846f35cad0938c88fa24ed3d40bb3343d970d55a54b5)))
(b 94
(k 0x10d5c95a9924c3b4f52c58626693b2e1a88aac378e32acff37d2123ef5618e943e1a28f2d4eccb0f53f96265cbc38cfe65c7ddeaf)
(b 119
(k 0x1eaa32846d5f8f73bd214352b28d5e5b9227d047cb287d4d094355e509564a50d37cab109a4bb44cb8e568d)
(b 109
(k 0x2de5e8fa1eef49c435561c7275acad21)
(k 0xab3ce1ab53d52d2fd274851f0f5579564e95a0e349a7565434f35ac642a9223a8f65f95656887a74752fcab5b9123ea2c232a7285275f848a772f1b29dc7c46c9d6a6d)))))
(b 113
(b 179
(b 192
(k 0xbb0bb5fa6cd3344c932c4c86abb99ab5069d36ae0cb2b1aa7d4cd931d6bea1895194bfbb8652547d1ec51b5aa438d7e7a9be2eebb5a956c10b51dd7690838d5264afcab2d69b3b)
(k 0x9596a63570a0d9ed2afaef332af2b2ee888bf4d9a63256a65a56176bbccd219d96f2f0fa89a8699a5e2dd4da99822ed312acbf1f495484d137e770f))
(b 129
(k 0xad2c5450dd4a932648ea5a8fa509527ab4c88a420faa7485ea87bccdf)
(b 189
(k 0x4bd638f9aaf543cc92b505364b107d549624c93660aee939be64854a0ca7364952c5454a576d3)
(b 194
(k 0x14d2acf334cb51fea2a5213649b7cff2fcb571b0cb10d95a9fe3e92e6f887cec651e49526426e12693fc526767d71962bb)
(b 199
(k 0x3d4df0668d5be7a90f5a926e3304205fe438e35aa0a619a649932c92c42d63e949a6a684dbfdb23b92e5885fc451937cf51f52f1339d8fa7ca5f131552fc6184c9c4b5269384da056b0f71aecb7)
(k 0x7d49d7e8f8fee3))))))
(b 197
(b 92
(b 196
(k 0x12a8696268d4c6d2d44505abfe3a86a229d9632b10d5a95a68962c9)
(k 0x2a52b54cc12c4611147d2a61a2c948676a196a2c412ab16b9a21ff7755d6a6fc765689be47782d5a30d17786abeef4e5215486ba54c12d4829e76b958d72d4ad38d9327))
(b 78
(k 0xb5484950d72d6668fa4e69a5eef314a996e4ab443bdea51a1a5a8da5b8344fb1f43d0d0e36f8fa4dc9cb7548579f4b7436a6c3)
(b 159
(k 0x133a3c650d0b55ba76909ee65cbc2548d8690d30cb54a576909ae55c9c2c5a67196aa69be868a8c34e336676186bb434b72d54d94c3c25cc35d96a559e66f95a37cd72acd12c4ad32d2b1f)
(k 0x2d4d11a643cab51430e524d9572752ce96b9261295a92a61b4da26f9eb351116b96a799568ca1e464d16fcac1a705a2aa656c8434e6626d2b3cd2f4a5012ae4e0d14dad487515212acdf879eb0d))))
(b 119
(k 0x3bcb159c09b5a97eabcae3a82a1255962f94351357c2546d579325f88a649561b48699282a328d1d56a58cbc5f90236936132d71bcef2524b8a236936bf5492a5596206b5fb8c9735cab2c59327)
(b 124
(k 0x49d5a97b8cab03bb2ce3469f24d8f697ad4b10775a9824095258aceafade0beb12d4ad93956d7)
(k 0x12e74afc954bcb5132b11b2156952c65eaf8369632f86a0282a428484baa4d91b4ab254b193bbcf9)))))))),
(b 102
(b 85
(b 118
(k 0x32cad41427d091bc7f5349765a625890725db2ef1dee743445a62779927394743ce73bd2b4be120e777ac529404533847727c175dac91d5eed715a0f794cd50d404755fa56849cedf)
(b 58
(b 124
(k 0x1fdeed72cca32acb138c22d7e9892e51956c706b9a4c72fdee718a149d094c5ca6f9aaad)
(k 0x3dd7e891746391a2b4314253139dca6c9de2fc31659bf2b1ee4ad7ea39666d1de44cd932cf7639be4ca04405be5f95a7b88b2fcd96385acce65afcad41d3750ddf03))
(b 190
(k 0x15454a021397bc0d7e4c835d5a4fbdd094950d37d923d07ba7cd71fd7e4595e809720aabf3258e739be6d)
(b 124
k0
(b 214
(k 0x27cad058bddde87916c737c1bc7ab92cc7b84ad5235468f23a89f2a454a625f154d51d4791e8cb4c4f74347522c32dee45a6229284dabf)
(k 0xf71748d0df95a4e149325991b03226afa8e2270351d5f59cba4087bb75572048d59c31cd737d7e0f5de4cc0cb301e8ce8d244755f9724c966a9c18d46d))))))
(b 175
(b 118
(k 0x7777b64d73846c912778eed5324db041d5aef6c819e0270c7447bddae73ac44f91a5889f22c7f37cad3592e08b349744d144793b8555ee809c2674348b2b51ebf)
(b 109
(k 0xad1a98e89aa4cf55c365da8ca4f03097c4d5a80a4e70a12e539c8799e0ce9f23c7f2b57e4093231c9127c7323c6d17c9364bdcdd)
(b 117
(k 0x8d95a2c751e5231b4c911a9f9eec1a460fead19c8d22d9244c3d0d4e92352354a24548a3aa503284e53dc75155990f913268da919dc15a86b96563b4e14960664836a7cc92b5ee8f)
(k 0x22cad324892a4cf2066486a50acc771be50a5a3b9ca369bab9))))
(b 193
(b 67
(k 0x64a8caf3dcd108f7b99eb12ace737c6f9ae67aa651ae41fdae6f9de1de8f519672a49b33d2532ce37486bb448b384cb0d2c92a51abf0ef8ca4a8093672892b959635caf7b9cec7)
(b 58
(k 0xef45afc97033a2d7e5c8fea120407f64afd9e5ca24608fe7798e739ee4e99698ac4459ee3dc3bd273ded691c0c8d5f877ac48b205822fd968f)
(b 40
(k 0x9f508febf0f263835b3cfe459ceb11624f982599be649527193a459ce9b054cab035f9ba609160d2c14e992548459621f304f74acc92a4ba192f731c8b2ccda8f)
(k 0x7b972891fc9735c53354cf2cc3859e6496663972a10bf71819dee45afdae3f859b84c922d9e0f2bf63a6c13fb5a5aef39471b2c54cda64bdcdd5fa3c1b5ae38d3e6a91677927364f737cef478fec1))))
(b 67
(b 220
(b 124
(k 0x9ad738ca331ccf0ef0f89a40b2d13065bbd620e526bb55a54bdc8d)
(k 0x916b902b1056a04de14240ab4a31b4a92bdde1cead40516c72640e526cac1f1b516a995235d326fa02b90ed2e462b311a068ba1da1f0943d54cd2148ea2a826a255318829284da4c844ba552bf))
(b 214
(k 0x839eee51315fc0515)
(b 226
(k 0x2fc0e54687d7f2b2ccf759c2b64e9fc0c43d12468eaa920456cfe4c8569445d2a4ab4487f3a9020ed72ab4b32ac972691ac9)
(k 0xc918e689de13133bb5924d2260dabf324f710264b2c9a54d1c6b936268890d4a95f9661fc8d37d2744c15aa32accb449224b91a4d1b59383))))
(k 0xfe71ab4973041aaad25cc728c8d649726b03deaa68bbd7e8f012e7547bbd7e5c9dc0de739ecce3b87763902064bb4e637a249118e811dd5a1cec13dccb478c739cef38cfeb1)))))
(b 182
(k 0x315033249115f5faa41935f5f9224d0f75f93264e0c49d521433f26a8e9586acd0df54869266d627ea160c992e8ea1687b9433f17e88cacc90ad4c507b5c0c9ab3)
(b 192
(b 98
(k 0x20cc537cf726ccf32c54d2b22e0ea3a0277ac45ac3e09a6f408da54b0622a46a382a8d21f4caf4b3ad6a9acca388a8e96645a56c1)
(b 90
(b 107
(k 0x62d6d321f040b1d064d8e2152bf51d2b628d4b319995862dae0640934306ed819025ae56c1)
(b 117
(k 0x45bbcc730cdf43492b240e29f609922f99ea31b41364c9b46a8186fc0c9a131b5c0c45434e2b303f93e831ac6aa909f137320db034ad43436a6a384face959162ac0ed6a1)
(k 0x62952df35d0d23cf732c9b33cc913e55b040e73b8ce7bb7d8a6b8ab27cc967982b3)))
(b 110
(k 0x27cea54d4c1ee56d6ea695a1a54b067108b38974c92842d1524c982a383bcd798a1abf0ef22e5262ace86b7ce70869c5d2cfa99b40a3989ef03b5abe17e97c0d42c1895dace539cd733cad3dd324d)
(k 0xa908b76a562a8ea0fe4f92ebf364df36834a7cd91b4cd4089a2864520435d62659365cace54aa66d3252b48b04990f4a1))))
(b 212
(b 118
(k 0x3a4da9f274db234ab0912348a5484fb54db31502ad0ab2cdd21676b549927797adf364164ea3a46d489be3c8df27cad2451abf)
(b 110
(k 0x7b9da596643551ce51c4c92a41c5324d91e568b2136693dc712a4da3dd1a4e9cb53)
(k 0xbf284992bc910ad246562456b02c1f579925482fd528326cc72b471132c5a99428d18e7b962549de55a12488a132cc5569be4551d424df3bc48cde1a5324f9def75e99e9d)))
(b 92
(b 118
(k 0x6bac4cb334a336c5cb7cad3552b22cd9424c905be0e6d819ea6f8779b5391bc933d4f737e7e4bc4d235d2bf)
(b 98
(k 0xc77bac480a0e45a56bd264ad)
(k 0x5fb06f748d0757c1eb356b54c2bdde8099e959566693254897a8437c6a7ba0c9b619921436b4149b9c477086c2706b59eea98a16f8c18d55a83056a0ca1819357e8d)))
(k 0x2355b1ee95d9cb5d5d43166324c14699a409b2578ea6f93a1297b996629ca9d234c910d5f8b3275ee6fb06d61ee9d91cfc2576b4e8da469935f))))))⟩,
⟨(b 155
(b 114
(b 103
(b 165
(k 0x9adc59d51c2433d436ee9bc741e3359e9358fa0f630f154a6a243753c63e5ad3c4850da6a2f27)
(k 0x4ee53154652731ca0cb40da9360936969d293c8427ea4cee2a93a2263a1a24e94d251147c7d10a9a9563c8fa94cec3c8533695226d0a58d3e42f1))
(b 82
(k 0x1fe8b31c4550654ab4b90fb3555a933d460a5c4ece27897a0c6d57f8fe7d9ea9f1267ca1ea59e214f749c54b7f9a29da3a21dea9b)
(b 97
(k 0x12137aaaf958d473fcfb1fe74929939f26896a41a770f3d449cff8b96a348ff2d6529da2c468aa4e90a3d4d25a849de2573fcb53d4e2b3)
(b 85
(k 0x95cecb349c27da6689566da12f144449a4e68bec27daaf5)
(k 0x1dd5a5ac3c499565aa2d1d34c1e287548fe40834b4d274e81c48721514ff2bcb545af44ba5a4e9a255a3a4f895a056a22df659869a4c6f21c9f78ac4f5)))))
(b 104
(b 161
(k 0x3d62e93a2cd10c62f5174869e7d98247c3c2be2a7aa4268b4d0d1ea909824692666a9c344aa208fab3)
(b 171
(k 0x13f3157747d3743c9145c4108545d3d0d0e995917314813553e46863314d52e5054348f3d55e7d)
(k 0x27f2b2125783eb153e0813ecac931bd8e1f5a2fb29cab454b51725a8554fd1f49d4f3ed8a58d275ed4f484b911d5ac354ef5)))
(b 129
(k 0x2d423cb15a97a9d3b485234f509b3d56a829e2b33ecb9)
(b 169
(k 0x5c846cac8b57a04b10ad669729349c889165e8e920c6f5797249b1c1f4b92c65a9f3d47a99a4993eb3)
(b 149
(k 0x62cb48d0ab53b0430656aa93e4595e66a1e0da2c955511c566b50af6297a8895660a2a82862d3c772f5172449b535115abfc3159e609266693e0aa4593ac509db1a4ea72456a55972f5)
(b 109
(k 0x2bc0714fa765a10f82a4d153358243c4ad2287a74a74fd0d27ccd2856af910e0a760c84b3558c637a8a849265793ef1)
(k 0xbd2d48d11a5a9e27facc4084b4ff4555ec52f4fa388ba9390a9d8411f56717)))))))
(b 165
(b 127
(k 0x2050d539429f08e9fcfa869c2af2acb940cfb25a86a3a11f2be2e9b20d032d53eb3)
(b 131
(b 114
(k 0xa6a228345517093a353341c151d20e82a5ab1a9e93a261f572594d5485118aa3a10d38cb51f2350311396a3f1d2d53ea7)
(k 0x10d41cfd2156d315f96a0fb0520ca75c98aa90a78696a81853cb4852751523503629069f054a0d7e5ca2296a2a8e848a744491ab32147d1a54ed1))
(b 123
(k 0x13e7d4351120c86bec40d3e7db14689525dc75150a15fa3a819769ca0305067579a246a0616a8a93f4d10d8293eb1a4e2ca2b3f2745344d52206db535351277ea271541c19c831567e83c3576a7)
(b 111
(k 0x2449f8ba069b15281b15111133057625b6b475a28194f49ca744c9170c1422edb09f59d35312e536122a182840a9eb914daaa7d1d2746099a2c902459524f89fd34c1369fa1fc9f4ea45134554f0d)
k0))))
(b 161
(b 114
(b 103
(k 0x1278ec35051a29a81a5a6d186a4a8338c2434b4e535bb890b8d354164f070c786a6a81a4a719269f11f4958edb0c190a229d8445564193ed39aa06b18468f74927d0d445ab15)
(b 115
(k 0x53d527d936839648b0ff4d93a82a2a3e99d3b02aafd151f5524e936831529d9063e91d3fd03454e29f)
(k 0x8d42515474d10934e46f42521568a94fb8cab3fc9b13ec702be0a932148b588fa11542c0c7d4f8414e39cafcab27c2ae6a569a24fd142a53e8895a82c5506d3)))
(b 129
(k 0x13b47d0382a3a4fafc2754e7db1c05d43a0a9120c9f5490d28505454fa34821e1aa944505285664349f45cfb20c29d97154153abd)
(b 99
(b 174
(k 0x1fe86a2aa90412bc8d679feb3)
(b 202
(k 0x38cb12429aa4a8e99a33d660faaf2a4b38ac5c8d0855f9a6aaa2b0d)
(k 0x40a1a7d21431e4e62a349d4547f042c9e468b8c738ca734c5ec569e10abf86966a911543d3a5f91a082cf2429d4d4913348d5392533c29d5e5ec545fc34facb12538cb3908db544ff4861b1f)))
(b 104
(b 169
(k 0x829c6bf45449e0a8ab1c8f)
(k 0x21cbd31c7d02be1b3940c859fa128a956830148faaf5e99a0fb173a41b646a78d548e1b270871f45d5e9aa5888749c8d1f4937188553cfd7e0bf22af4a73345d0a7579027d2358e91))
(k 0x2bcb31035f99e6da2a4984161e81639c6fb29cab043c555e499824891511d65936cf40ccd3049155882a450d514852bca109160b8ca75f9b6b1)))))
(b 158
(b 169
(k 0x812a4c1054c14c16695e0a16397a60a049353ce910540a2a4fabcfb2b0a963c044b50331e0a4f97a74a4e0fa93aa4cb305c6bf13e7f95a5e97e82a2a68a4eb3)
(k 0x272bf2d5225c860afd152d5626d9fa4fb8c2ce5e2448b3149f44e7e9ba8ea7bfcd1))
(b 156
(b 171
(k 0x14f92bec32e9e4763e81a7cb50e24f859a749f70838af4e32d5152e5767dd34cf1164c4fb40d3e0bda7a970d47d521369f3ecb95dca42e4fa5999e819f6c5)
(b 169
(k 0x65c352d424d112987a025f9452fe4a45b1cc5062a7cb357b3c0e29f5d97a96a525c9265899680856aa49f5357ee3)
(k 0xb34544f94e2bc912752d5ac342d4bb2429f86a2a92a568490d0fa9683ea7e76539365aa4e88a3a52e1a89aec917eb8ca9094b6d6a539061769d4358e6984ed22bf2d4db0db88a7e9daedc701)))
(k 0x46afc1c4b39691a1670d5aa7c84a627d9fa102c1334a12ce5625aa12ccaf205150af4ead61ab10fd93a7622e1b89a9ea989dbf51353c4b62a609367d2765614f152fcb52e41c65aa5a2a5aa7e1abb)))))),
(b 182
(b 114
(b 141
(b 165
(k 0x172f3689fea74151d38cdf2d44b9870d)
(b 193
k0
(b 179
(k 0x2472b4bd1547cab9ca5992e97992f32d51d0c6acd5a5a9925fa3af7414c3)
(k 0x3fc2b67ef737cb530c4d5368e9214b5ee3fa4a8a96a82b640ee4ba2c794bd72444e54bc394a288a42a494a9ad1d5a6185268ec59e428ee590ab5eee3))))
(b 113
(b 165
(k 0x1773a527494ff37ce30dfc59fe539c6add1cc30cab58dd50c551be8b1e51f1f68f210b564a0aa6a222aa954447d4154d2a5a60fa51294812a4553768f3f4bc8fa7e99a96b5a9e5ae5f0d)
(b 171
(k 0x3649b47d2f1ec970aaa6e6a3e9d291a9e1945d1f67e97b8c4ce7e8fa9eb5a46136e91a465204a5afa5f0d)
(k 0xd390a124da2a5a9ca97c34df25c4b531699e66f9552fce5425157184ee22a6cfd1f5ed2353d6b16baba9e9fba61b01)))
(b 85
(k 0xe5454d14141355fcfdc68fa526ca2a394c986bdd090d737e7e9896a7b9e6949a6a6a3e8a899b0d51395094561a6cc0437e428a82547da3b0cb532498a3ea3952d39fa1af5)
(k 0x10d0a7869c64b9633f35cc321a6cc7d2f))))
(b 146
(b 94
(k 0x1217aae419eff2e4f5648ff3d5865398a80aacb11fe5ba1a58a9424ab9415a686a2a848ad7ba026fb441fe8a9eb0d6598a6982e5c6ff4251515551d1d9fa2a86bd586af)
(b 102
(k 0xd149c9b9a258cacbf05cbfdc2869ea0f73dad4b968cfc5aa4e9ba8e3a8fa5ba2a13f7a9f4ad414b538d72a9)
(b 82
(k 0x264c907ac8592959c254869cfd01689da71ae4c52dc325697aa5676a12809ee8687b9daa125cb74046fc34e134445972649225396ef54dc519fafc3d57e22b210a734d39475ea86cfd2b619c2af)
(b 194
k0
(b 78
(b 124
(k 0x4dcf55c9a2990b96f92e67825c6b3f50afcc50f5435be679da44aac29b2927f0d809ee0f33dae50d09132cfd157aa0a2a4e347d0d4ddfeb5)
(k 0x81264af2e4bf05fbd4f74367e4cb0c5a98a459724c83fd36672470d1957ea9))
(k 0xb130cab2bd6e409433f264d1008b3f48c357e61a6245aa421b3f265228a99ec9))))))
(b 82
(b 194
(b 171
(k 0xc367952abcdc5485cb25159b9b69885797ea9869b261d7c76a1a15f5d454a5659cb2f1868a8145363d20531394cb5c99e294e130e7f47)
(k 0xc3ce52d454979da82a7e9b8b9425152426da2ad109fd5572e586bcc24f0d32d7230e2a6b85cd94e330ccb35d153967f01))
(b 202
(k 0x30c5c93761a42811ee435214566e979d2aba54b4a5a21aaf8a9b674a72aba42a90f74353290aaec90bf76a1a688ed38cc3434e5808152d7769c6c905f38d1f25e72c33845f9cb0d365ef3f)
(k 0x17268856bdd8686a043fe6e7aa828e8f74d42e5fee1a3a544363a529c2798b707bb8d5e5b92a76b0c813868f3f1727995a699c6619ae15aa52e45f94a56d1dfec9)))
(b 165
k0
(b 194
(b 66
(b 94
(k 0x10d5cbccb3314b132c32d865c9be699ae8ac045595a6d98a186a3aa52f394cb5c99eff)
(k 0x7194291224b121a618ee6294258aa486a0a6795a349427facc6508b3cd6a27e79ad4ad32da227f014bd095882d523013cc8f36cff2dd52a5))
(b 102
(k 0x27ebf35ce51578495e6ba4272bcc1729fc353151d6a13f6bac51565c0414eb9708ad16a912cd1519cdb649caff)
(k 0xed384ff164a1324712c46b9fe2e5ca55a02579010af2e4999bbfd3f2c4d14359695)))
(k 0xcd07bb6da25ca0a7092f2ce1a95164a390a5296666aae9889ac050d485725f922a911d2a49534dee162a3b3486a54a5809e73f))))))
(b 158
(b 124
k0
(b 192
(b 179
(b 194
(k 0x57da33527e73ced1d0b536cb9484c354996234472cd2168bcccf)
(b 202
(k 0x34c235a26dae28e8d169bccbf0db8e9666999e0a19fde5532445e5b6a95fbdc2feee30af2729a2468b573a2b01)
(k 0x2e46897f532cd5f4fc34d4a619a2166d15a852ac4a13057e6d0bf54a969792aaf87baa4d12564617ea91b47d256a6dd)))
(b 173
(k 0x91b9c27f1daaace8a8b954d3f68cecaba2230d16489969faf2446632b)
(k 0xd356de6d10bf8892a6185ab4cad234dd053a34ad37521aac553f68bdd2b1a690852536f3375a2046d0d865ab9cb9454cf9596309)))
(b 146
(k 0x15e54afd053fcb502bcab3f2ddfec30ad829ee54922d1)
(k 0x18682b0489284d1264b7434ff0e59793f45509475624a982869fea5095a7891254694343965e80a12869fea595880a8f7b16f4068f2b4344861a8a9e22d4bf394d72bcc380cfe766d))))
(b 190
(b 171
(k 0x5fc3429cc17092a5b98a9d21a6189a15f5cb854a5b82d4cee14ecac0db5f29572bb)
(k 0xbb82b4c8747511454a733cd727e8aa42bd8a72c6964c9a6ad90d484db264d734d1d4e8bf4351547490a1ac5ab65fb6cd35dbdd2b))
(b 114
(k 0x86a9deed9153808554eca51e47d37c699bf019f856b662a84a0cff08744509355e6789be8a826dbf533ccd51dcc3456024ec7d56e0a56d2b1f5feb90d9485ee5551d52c7d2fe1a84a566f986db)
(b 194
(k 0x456a70d30c1633f4198a5f9860df529b47d45573011729791a4e966172e14a95261bfcdb)
(b 202
(k 0xde8e9323ec552136cd10ef79c243868e5faaa1195f99f3f2c4d1455de8ec142c2c1384c32c67e3bcc38a9a20a5369a2df30d7301)
(k 0x1c315077d4cd130cda082c9c6b9954d522c8a93d5054fce13fd3b5b434951f421adb9392a979fea39824ea7e21ad13fcef4fcfb4b)))))))⟩⟩,
⟨⟨(b 174
(b 159
(b 127
(k 0x64bc57e5a9566595a95a34295daa9c6d2f16e0b732a94995f9565697add)
(b 176
(k 0x54c1aeb72eea6dd665834ac2a6ad72962c194eccaca5e9ab5b)
(b 92
(k 0x5053f4bd293254d2f41756f2b54c3b6e64a4b129c4d18e952deee14e5ba36a6dd0bbafcee5e9920df41a36a75b)
(k 0x1834a55b3742356ead94a959be1525bb758346d014ad7e4a42dd7a63b326f95a4dcadadddd1b06eca51b5f863a356e56d4c295daad96e5d9be5ee0e6283))))
(b 161
(k 0xd30bf698f96fd4cd54b451441d7e439733548da66387ca0d294c523325016fa4a2fe98e2d5b4a5aebb17e21aa731c9b2f4ad43dae17b29404a728b236f858afcc72949543d9edd)
(k 0x1252e4f9698bf11cb33e61ae517e929ba34d19495be67869cfc2ed7f534bd832e4b513fc1c6cdb33e1af5384d7)))
(b 168
(b 114
(b 85
(k 0x35cf5424d9384a98fe86a966c82fee35352d236998ef72b46ca7e7aa8686a66086f7514bf2469b464f5a9b7ca997e2b7253dd074066a90898afd074fe1ae3)
(k 0x699e27b9c690ddd234053f38417a69bdcdfb8a0271d4c15b69bc69a8692a2ab5bafa529998b1a67b9c680c1ea6c186bb853f515219199c869e24a84c97c7d255c6919c2b9))
(b 124
(k 0xa6bdc3c58e699be70d7c950f1679c66f9c3532864296670a322cebe2cea60f152b3cd738ce50c752982bf254db4b)
(b 149
(k 0xb37b9bf5b0df554daa29b252d2c6f9aeada2a46a5a3e83eb5d5b29eaa6e8df9cd4d01)
(b 129
(k 0x2a6994fcb3254df03dd36b3a989a9194e06969d4d3f4e90a394df35d0d31c813e92b4b0a540a7e4a8f72fea6dd)
(k 0x15341d1f3b53350c274a5a9a664a86d2fd830454e8bf2ccdb36d4c33d6663a547da5c3523)))))
(b 167
(b 186
(k 0xdb3b44fd7e6586da9902ef0d75eaa65994ae10fa40a7e5e9661d47da9b44cca1a9f9c616577cfce736f06ad9c23864611ae11f6a6a3aa4c9)
(b 218
(b 124
(k 0xff71b0d1d532a74d11ac5)
(b 114
(k 0x242a72ccd1246bf3bc20cb3525a2909ce106bd70c3c30aee69966cc97e9487129cb7184d32fd2955539a9a4707)
(b 159
(k 0x162a91a2769dc3c60e76acf2f05a97e6d254b74682dde30f4ed4c2a5ba6b8f69ca52bd)
(k 0x39cd30c587a74919daa91a636902549ba4ea1e31d0f2dcb34a8b759539294d72b491041598a64ca74bd376a6d11ce599be4c97a18a53a74b72d61ee1))))
(b 210
(b 158
(k 0x48ca91f436d7e548fa4ac34dd1a66e97ea99666d859ab4d32f4fad105eca4c798a2a7399eef)
(k 0x5dd1c5483bd4d664293a4cc7c2a6b3434bf589534551f60cbf375a22a6b334d1f35ca9a3ebf5d9c225f3f2c4bb454955951f515df07))
(k 0x1a2ed0a4c3f1683aed3f3248694a9189b36d9987a5220d1f5346b9a6878d12fd29a29b69c9712fd378b838d13bc589a25394a4d98e4357e5698b07465bb53))))
(b 165
(b 124
k0
(b 179
(k 0xa6e64954be66bb1a66e97e72962598da768fa4ed4ce933d8319e2fc9b5dc6c97e515de5baaa4dd4e0e97867afce7254d376d2c26d2f76aa66da7f1b)
(k 0x9fb4c9c9ce54d21699c6bb1ba689a6ed3a51b04ad6cb7374bf76a3e176df2fd3f2dd8309d999766e8dd5fd4e0eef)))
(b 173
(k 0x869cee91af072e53348c31d6e9989548cd176a1edd10d36dbe96a626397a8a9c67390d768bd2fc9137d47454e754dde919931b15f719b67086fa1adb454e7a99224a9de36cbf3bc4ab9cd976a0f2b)
(b 186
k0
(b 161
(b 124
k0
(b 176
(b 114
(b 218
(k 0x35cd337cef48c6b9de69a94b911a52a6a5ca46bf)
(k 0x1714bc12ad32feef33294b74a55f0d3a8c8c16da6879de295995fd4c268fa4d8d73bcbf48ce20a51eb4cb34a86fc34a5204d748c8526c7d10d3eafd4f4b))
(k 0x34cb12cce11b4bf095639623697e40bbc14abf13706408a51f4832c4710f4e126cc1244810ef6796652a76a61deb12b4b92cd2b4b))
(k 0x77bb50f)))
(b 214
(k 0x31cbd3844ad6a55b3ce50815292a17771235a255841b1cbd72ab46ea5659a1a5c52f5d8da0db4b2ee32bf022d8ee53e976c58c72349d2c4952eca56ea562948d274752eeb6b7)
(b 194
(k 0x26e4a98e71d6c38ea22f4e332c952dcd5add7d0d)
(k 0x5696e5fa5eafaec1aea56642950d5f89a60e0e7e2947d4bcb75d8c74bd45344d52ed2b4b0b7469022fcad294b75d93a31cb7344bb34cdf38ccf3552b5b)))))))))),
(b 117
(b 169
(b 151
(k 0x20e628996272a8e958d44d816509224690b6b46c4ad3f368de1b68a97923531314d847cc68a7ca5e87a1228eeb426561368b2a52f8999428cb94f8da4b95a26d521ca548da9b215167d)
(b 159
(k 0x464ed50d1b495734dd2b0e4a1a370f28435ccfc693e5192e569960fe8323d1b25ccb3a94750ced40d0146ccb45947404972b419dbe4795b3150cfd09)
(k 0x771bea9a7aa2a1a989da589f28db3d252b425b31a99394b53f03ecfd171d3c48f495da87b5ce5)))
(b 168
(k 0x2463acf09f245a6868ee5a9623ab94e10cfa9936df3fc3c90a339060da2913f0f8fa1a9e48508b4da8a42944914f976e3)
(b 161
(k 0x6ac0ce3094b5cdf819c7314750d3fc54c9b2c4a7354c781a3a869fe4fcfc1ab5d4f96215350cc52781a1e7fa8ecf)
(k 0x38c913b531394b941c4ae0eff27ccf4250302a6919393e8ec0e62464ff4259e2446538cff153398ba6793e2633d47d298ec0d2f4367e23353032add71a9a060cb5346e3a71cfd2b4be0eef))))
(b 112
(b 82
(k 0x9f35cf129ceb3ece1039458a222de20a3533cc9fbedc2cf043aa49f188e33ec771c8e127ca2b90627086b8052a838a2cb)
(b 159
(k 0x8b2c493384a32d445a7646b3c20eeb45b2c391e263996808c72c5ce8a845a348567c9c107013c5ae6f9d67d81fdf6b124cab10a3c8a278a2ca36783ca54653ec1460e7fa027da2d973f)
(b 89
(k 0x1aa35013fc8524cfc13fa3b3d2a3ca4e1c9544105c9fdc66f8b93958e1ca0e5a9940a6cf0f83533d53468aa3fcc739cdf19d072d4ca51)
(k 0x162e735cb932cb53fcdf0d54f8a2759466583c53ed59fa0e1f6659ff573ad2795878b1cb93ec5118e5c9f73f41e026f10a5893ea7))))
(b 113
(b 82
(b 84
(k 0x3ed2143ce504ac7ad77d9ccff03db3c6f2b4e57da0a7f9d6639a64394e718ee310fb95c1c699da7f9e27994e9f)
(k 0xbafb18c24a5456b4424a7c7734c6d06bbcce1458ee7f9367290f4f98e719a6519a2510485e6831049bab863c064e4fa7e15aeb3c4c738e1ea9))
(b 131
(k 0x719dae539ccf3fc20626848ba36922508211546d0c4a112498a052af337c409fe9fa1e83a02eb)
(b 103
(k 0x3fc6d1f27f9d6809e68141c9f)
(b 89
(k 0xc782b94f11f27db8d011217d9f2df1d671982679423bbfc7d9f2959da7f9d631e02e70d7406624398e82aaa7f9319593e72832b7ccf0a45510475083909d63b99e5149e8ef3)
(k 0x1e6d731c3c6123adbe718ee63c3ccf244485be6a9f6588ee6387088441124a9244799366a9d60cadf0d5f6819584daa4e14ec9f1dcb133e1e6f)))))
(b 118
(b 133
(k 0x73c74ff1f22449f79879c75f68389f3adce6f09f7da0a939f2839fe8b0e57993e7fa0ed3)
(k 0x9f1f63a56a024594ef3087bee1283840c1cad0be9f29d0f8ebbc9b0f13ccef4be126f8ee262f32c63a2870f4ac4fe868daaeb9aa695c747737df6d711d79882cc507759f27f93ed3))
(b 111
(b 159
(k 0xeb40d01425071c2759a250a128d1691ddc284a3a9f25e8ca070f0a9c1cc78ea1215383bace34ed0650b94ff)
(b 157
(k 0x414a2a623d91b013950f455093fc08d4db46027fb9ca9c1ccf)
(k 0x98b94cb39cd1354d333c202b1718a73450f405ce136d322cb1414e354dcaf93fc54a02479364f883658d32ec9f6a9425399e15395b3dc2f3)))
(b 114
(b 131
(k 0x1077592aa6bbd3f454f916275b9c9f)
(b 133
(k 0x1016b9e2833ad07474458f29f29c4594e8086bac49b29e3ae7)
(k 0x83a26e539c58a9a839e6739fe28c9b29de21ceb14acdf44df6d73ac7d89519c4092afb1f68329dde25414d023cac4eb1029b20dced1)))
(k 0x83799de3eb94cb38d1d29ccf20a3b94ef10394ded77d9e28094e23a9fa9b03296bf9ca84a56a3c1c9eac22489584916fb405de39412a818393e93bbccf3e40931d4159e77a0680bc58e699ceb1)))))))⟩,
⟨(b 82
(b 104
(b 208
(k 0x15a148f4551c43149c53d4344e1e93942389d45d)
(b 220
(k 0xe436e264fa523f87a52c9cd71640babf72cfc8d0f64694a22c975f83abb52b3dc314f89fcac751fdaee9)
(k 0xb38f4132704fcdc7a89a870f0d1294c737e1e6b92218a273f00f4b2451d431b3a7e23a5335d3f1fc7392e5e9ee71ca69e474f74fe1f53)))
(b 64
(b 214
(k 0x46dbc4e91695a1aa1c3ce9072b1d167b9baaf1d27ba629690d4c5ca8a9ba9f)
(k 0x44dca7bcdd6709abde1e45a923dcb325d1a13ebf609bb3f0ef1a60e9592b444f727455748723967f5f21e86888bb4c13765613f139f87bca41ee9f24cd24688d3755e68bb6cf2f))
(b 54
(b 99
(k 0x318f42761e43c7a5bdbb530468f63a319dea393a0c58251d1d6ecfc738e276ae6ab8ed6e9832b)
(k 0x3b51a50b4493274a30629066aa355a5c8f632d462a6554aced37526c31d27a9ce6d95a729be54d070e58991a65cfd8e8b))
(b 44
(k 0x3a68e9f22d2755c4f87b944a51a527838735334427ca50e4af54d4227c689ea4f80e58e8b72c4d734ae5f3f)
(k 0x3448f0ad288d26ea7ccb0e49d2bc5be8f0730428d7e658a123ca36895e5692e0e4691d4510c77a9cea537c475caaf4581bb7383a8e51284671746911a729ba792753f3f)))))
(b 118
(b 99
(k 0x4ac21e5908839e3a87d4e8640dda1245935d663bce795a34dd2a4228ba548626292246887b9cf738cdf36cc52c8e29d)
(k 0x599a5ae228b29d1e4df07958aac9130c8b1d4174f23a9526f916bf01af0f4be7e1f34a06548ea6fa9435d666595a0b29736ce74592b35d868d))
(b 90
(b 214
(b 54
(k 0x9d2aca91ce6fa02aaa3a869c68b08b50b0c17da2459de728a3bbd5183ab441d66819074c5de2a2d98784ebdd073750d8e894ba6569f)
(b 34
(k 0x86ba48b394e717e83952568e745d6c9d404456879907b471cea782ae86e78e86f274cb2fdee6fc3c2aca92b42b6929f052b55ce8b74a0f2b)
(b 46
(k 0x4feb6838452b43cb303d536bf6183bcce3c8452b3753e59887b1ccf2cc9f38cc3375165923a19c7f144551ac755f95a12ee738d1637c9735d66a9)
(k 0x3dd5b59c113754341d2b0f414d3e1aac34ac975fa024e87f59877b1c9f38cc333d1659))))
(b 238
(b 104
(k 0x7fb3d7d43027e52512cecea1c9c59a073f55d3751c3dcb39fadea3ae60baa54e4dfada870f)
(k 0xb39f922559878b1349d0ef83a1e7b8ed22d013bd372cc4db38e73648792e5989af75167e590dd56c4d5fa022aeed1355b77a6f03))
(b 250
(b 46
(k 0x1ee749653f5cd073741ef6776c0d4310326d86568c62c82b68f4940d3e2aeb7abe93bb432dd347595172b03f965d25be8ea1aae87a7ea9)
(k 0x1572b164ad40c4fd2b5691e5fb443565622b0c4bccb57e56b3966a1ae6ab9ba72a0e15ad9376068b))
(k 0x8b06fcbd1668cac59114ad30d03))))
(b 98
(b 214
(k 0x215bc9f0ef0fabd27294cb9a47103e1ee9f3bccf294ea5783dcef22e7e1f27d2b37cd2688f71817ba4ccf4e4d137cb30f)
(k 0x1de7b2bd674aca558872cfd2b2951608a7b689343961e8ea021ee9fc3d52a3acf23))
(k 0x5487a352ac551148b0b47508b3a9349337411703cc83f93e1f1e90312b97a2cb326a4603e8b246a951d532ccea1aedd4acf209f18a5635134772a4baa5))))),
⟨(b 114
(b 157
(b 60
(b 97
(k 0x13f1c4b34ed232bc6116ba3a4630816c1ac628e6f184ca810b5b8caa86a7685)
(k 0x5aac4ad2ccaf2a48516b7aa7642a0e91a9c36e1a5886dab51d4ccb341c8571a3c2a5a6589b25682fd162ab7cd91caad7184cd7f01869e683))
(b 242
(k 0x1f6551e48560c71a7e5c9b73b41c3b8f23095e22872becff42c8c58d363c8c256902578ee51994718e2939ea91a0e5c8923c8b228c491e67e10a615790295)
(k 0x1c69f87cb8d0d3d50a6c96614e8ed5cf20d3109641fb5736436612b50d1e4714a903a5)))
(b 165
(b 94
(k 0x1561b2e4172d51dda66fa3a7da0ad938c3173f2c902989fa869924581b308929b)
(k 0xf2a325cb5a9caf27c8509faa50626ad642afc1a665829aa10238934552a485539f6d902d57261a04aa5995ec182a5c645d8c610c28e916812bcca9b))
(b 163
(b 97
(k 0x21b3b01fb5a028e9f68118e6d9a28511d405b6a39ca5c9941c7163086d9c408e8bab9853f0d902084811866e95)
(k 0x1165ab6c7192a5399263ae4d10816984aa7daa3d946559a234cc935469a54a75c8c738ce5355f6093d1dc68b29d1d434395c64ba55b6ad))
(b 153
(k 0x18b2fcad0bd699366b880e2d7b34dc6afa568ecc420485c5c8c9ca028ea4a116c711649b8cff4957e6aa123984d174652bca918481254414956386dc75ae2928158d2b24c9571a2d5afb)
(k 0x444f38b37d013ec1c53b19716bf0a72c89f254e25995e4096ad909fa965901d2a429029b)))))
(b 146
(b 94
(k 0x31d62cf2a49f0b131cf238ab46194254962638a95693e5d0eb315560c78093ef33b5727c9d431d927c9f6729d6156c93ace59bb1635cc333c9f31dda81)
(k 0x728c239204345015a9da37ced38d921fa7db8c126fb719fac3344e15f9d47585eafdf64f9e663871b7cc52f4c720264a6d2321c26e62869fe11649b8cdf4e5f6819fabf3a95aa9))
(b 170
(k 0x1470b9c9f32b5a84794ec54a4e1d5275c93e6c93653962186ab2e5f2152ccae72740d2f4ecf9016a6cdf2b68e404c253d5d631aa54af)
(b 78
k0
(b 194
(k 0x116814ec7d96a228a2308b51f29f21cbf284ba16acd231e4af1943b53b39502b9a2293aae19eb32e43ed627f162e515775aa426357799fe1cb577d8e57ca0ead2e93695)
(k 0x3b4f9055bccc250a7e4f95258855c74b133df295050bb4e39faae758e33ac16b0d2ac5538b3c852b5f2b3)))))),
(b 82
(b 165
(k 0x1decf234c334cb92fced0a933ea64f97261a5e31ccf2e4c3abbf43654e719a6988a7ce51d26c9f3bd9f1b44c2fd5210d8ea72cf31d965c9ca619a74b)
(b 84
(b 125
(k 0xa5bfd0738ce540495becc73f41ee6ea99c663bcc3546c36563426560bd9899f9d9da7e22b0933e36ef)
(k 0x525114ec5511cc72f4ef27d1d08f5e9c26d9d65187327d72a919e6b9c64f8209b57a3d8f139cf91cefb4058e9b11d26c77639c6849f61c24d364835e9d6e5))
(b 147
(k 0x2e4bf44463a346d1737093a9b3bc9f07ebc58e3d9b21a85ccac12799c6116fd39cd942482a9)
(b 93
(k 0x4d97e6d33ceb30c4f986ed0cb619164fb8cd9)
(b 183
(k 0xd94aae4bd12b5c93e8e95a75aa4cf2343f46679877bc4f3849c67d8eacb)
(b 75
(k 0x31d52d928cb930ceb23a61afc3edde9aa126193ecb0bd708da4d986364bf394eb2e4e754ce4849f2739d6212b97999e7ea0f4b)
(k 0x18e36b5ca732c953842a4cb84b0c3e5ca539d661861c24c779d2ce3)))))))
(b 90
(b 103
(k 0x5f954df3ac37d86459d69d9347a88a0816797e474cc6d9ce8a96b1d41e561db053e4f33c67635)
(b 97
(k 0x6f2d46fafcc70f54ad3b1aa2cd3)
(k 0x958d4450b55f934f1035384df5a93937d091841bdd7013d5866399e0d51ab0cad194df11b1a89a178ee719fa4595a6f8cab53ecc777813144211647ea564d4ec4056a819be7a8d57e83)))
(b 98
(b 111
(k 0x735eaa6ef07b77a3c6526c3648b739097aa0a7e8d33e4e539cf58084d364fd3ac7758ddeb1)
(k 0x9b459a677832c24b172af437d36729dec70ad38d2a80962364eb459ea6783a916412364d424589941ee567ea2a7aa55decb))
(b 74
(b 94
(k 0x6f29d534bc659848b06cb2cde848425decb34ca72a5638a89b3651d81cec474110b4b22687a1088eb2ce526cc34b06f9d6c3549ca4d88abac759bccf3ed972b)
(k 0xb580bacef276bd1acd94747723a379be5aa6c30dd6104a96ca9c2c5032682fd62e5079c34f120aa4cf18c3be027c9e66797ecb9d8ca85))
(k 0x3947fa2a77b2cfb37c328abb1c185966f9b2152df4ecd963d4cd50b52a2889afd2151b)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x10000000040110100000000100000000000000000000000, 0x40000000000000000000000004004404104c0000011040000000000000000000000000) ∧
ClosedState 279 (0x10000000040110100010000000000000000000000000000, 0x40000000000000000000010014004404104c0000001040000000000000000000000000)) ∧
(ClosedState 279 (0x400000040110100000000000000000000000000000000, 0x4000000000000000000000000000c404184e0080010000000000000000000000000000) ∧
ClosedState 279 (0x80040110100000000000000000000000000000000, 0x40000000000000000000000144424424104c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x40040110300000000000000000000000000000000, 0x40000000000000000000000000024084104c0010040100000000000000000000000000) ∧
ClosedState 279 (0x400000080000040110100000000000000000000000000000000, 0x40000000000000000000000104024c24104c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x1000006000040110100000000000000000000000000000000, 0x40000000000000000000000104004404104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x80000000040110100000000000000000000000000000000, 0x40000000000000000000000105c74c24104c0000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x10000000040110100000000000000000000000000000000, 0x40000000000000000004010044004404104c0000010040100400000000000000000000) ∧
ClosedState 279 (0x40002000040110100000000000400000000000000000000, 0x40000000000000000000000104044404104c0000010000000000000000000000000000)) ∧
(ClosedState 279 (0x400000000000040110100000000000000000000000000000000, 0x40000000000000000000000924824c24104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40040110110000040000000000000000000000000, 0x40000000000000000000000000024004104c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x6000040110100000000000000000000000000000000, 0x40000000000000000000010104004404104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x4004002000040110100000000000000000000000000000000, 0x40000000000000000000000504044404104c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x1010000000040110100010000000000000000000000000000, 0x40000000000000000000000014004404104c0000001040000000000000000000000000) ∧
(ClosedState 279 (0x4000080000040110100000000000000000000000000000000, 0x40000000000000000004000104064c24104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x400040040110100040000000000000000000000000000, 0x40000000000000000000000000024004104c0010000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 84
(b 118
(b 111
(b 137
(k 0xbe539626d08b588f67f9fa4d059068ee9d)
(b 157
(k 0x97959342d1ec452c40465610872a6cc2589b428a862c86a1370d1ee56269da22a349d)
(k 0x1fde66dc9c134e735d6226dca27cb146db62f4c93bdc221b1b3b4f34ace5384ff13aef6ac244dad6959726e93a7e9dedf)))
(b 99
(k 0x72bcc9b354b134c17c8a1621917c450d4da4a91a0a6b91141b5c228af4fb0929c5c9b6789ba7e9eadf)
(b 135
(k 0x1da4ec244ec2152cda7e9baa907322cdaa71ca789f64b9aa3d9d609b3b3f4dd76ab41f6dd8e8a6b754b08e884da26cacc9849fa275373f5d6b1)
(k 0x3f572df07d5694e4e97acb06d77972d90fb469522354e64b6cd534cb1))))
(b 111
(b 98
(k 0x55a982c2d0f541d013aea62c646410bd7788dbbd453e4fd589e64d)
(k 0x26c9d87a1a853d343ad36539de35256652f4dacd1644d034c5ea92b51d1dca737c6a1ea02aa50926cca6789a1fa2a85a1ea6c4d1dc459d63b8a9bad1b4d9fa35195928d))
(b 109
(k 0x63b749f18e26a022a82222af6b594e1c73b3b4d554dfaa5829bbca734dba952a51b1b4459de3f82693eef04d7794ed76589526d8e9d)
(b 115
(k 0x1740aa0ba9a468d9de36a749b98e4d32465028daf09728ef3949f6599e6f9b26385131cd127c7b394a74d87db64df3bcf3424ff2121e80a20a7c17572419c25198ed7549f503)
(b 113
(b 82
(k 0x56a5456e51541755add1e64fb2ccf29c3acf13b4553d59a5183d63672b34d31a84a9b0414198e4f94ea9)
(k 0x26c22c4129c9f23cda328bacd1343267680a063f9964d88a53822a5832676a5a563d175fa0ad76b24df35ce327ca725dba95))
(b 119
(k 0x3bc2f324ed21d0546c26d9226a36ab11b4692a8199636a9c1b4a64291a8d8de6986d234ca136572344d9f604b5c9f1d6848f64f904faa9)
(k 0x5f1345d19479a6a459ce7d9ca2f99e7d0ab26e6a729f60c62136c9b32c452f8dd3949b73a541aa274dcfd9d98ea5a563b521394e331dba18ef139ce33cceb13f9da6e63a367fb94779e672b2cfac9)))))))
(b 168
(b 90
(b 117
(b 124
(k 0x1e2a128c9f29cb525cdf24e95a76539be20298bf52b5ab8c8e9fa9693e639beb9a62f5)
(k 0x1be1aa0622a850d3d4b519e8694e6fb8438d362c6fd4ed42268fac306d1853b3b4dd4ad6b508b21cab53d4df608fa9f))
(b 111
(k 0x80bac848d34d9c6c31dca733d030c1379a69f1314d8ca6f89a3b94e71a7e67a2c257293f47eb8dd663a1a7a9531944d2a6abaff2b6fa12c9)
(k 0x1f68b0db4594e709a651b04cb324459826aa024d8fa648136d6c91853b3ad56698db3d4d538d27142df4b54ec3)))
(b 98
(k 0x42c74aab4394c7689c23b926718da182454f99abd0eb3784d8bad91b5166993e53ad40cab52e98e3d93eb1)
(b 146
(k 0xbf4f97a768da3e9d47d96a6f8869147d34c7537d3ec131c1af095c95a2e99e11637ab58e95)
(b 170
(k 0xad0a15f93e450b4511d4c30c9819725396231cab20664ae4b12e8ea9526cb50eb6b9b26f96a0d5569146d1d53ec112a759169da56276c35ac953063a38cc33457ecd)
(b 194
(k 0x31c1b56a765d0bd228388baa112aad28dca9d9f45126ccb2d453dc6729966394e4a97a2acad284bd2e8262c3a7a6ce52b4a13eb341da9f134b12299a05ea7c8a5ad3cdf144dac1)
(b 202
(k 0x2fd3ecd2c495068a9d9a2fd3e5092a569f4613243d1344aac630830b0cb18e9a63e8569f41f4eb5697a58bb4b51b5925d)
(k 0x9f13414853afc93228bf53cb1b1b04c72542b4f62e93e3a838b257e3685ea7c75608a27d)))))))
(b 192
(b 90
(b 117
(b 169
(k 0x18ea345b247726cc12b454b545ce522beed38e5636a0632ac6a9826bb431ddf012ca80aa30d3863609f718e22e89463a364d156d6a1)
(b 165
(k 0x2e7015355754d6750d291c73117350c4a21ac92a89a28daccf0cf94a02fd)
(k 0x10d9d9ca98c0486a3267a9a989da4c4c340cdd4ee0295bbc638679c78b50c33e06ed9da5219f036ebc409f94b8cc778a1a829be7584fbc50d0525d78364ca59efd)))
(b 111
(b 165
(k 0xcf1aa844d30486b24fd19429c8b3261a7ea036b)
(k 0x72a1a75bbc989be0e737717535fced086b333fd4cec435532b75c04324dd86a066393a369c6768ed435019dac62af092be67952b5c35534b656f3079bad9280986569368ea9a4fa2a6f9a2fd))
(k 0x7d9a23ba849f2a43ece20c24da84679d67db25561d73b538fa106651f46fb24d338c77354a714552c30d56b946619d6539be709a6c1)))
(b 66
(b 94
(k 0x7daad5281b0ccd37cd933c7e90d404ed34d5671878b4d3eb9055bcdca6d8419bc8b7d9860fd7da2c959fac934d723ed62c7)
(b 82
(k 0xbf17e17efb3ccfd569eac936c97095becf13f4db3d5929f334e130c1beb931d92479d65e83b06c6b1c4eb25ced0a2bbc3676af57ea9)
(k 0x17ea92098e5589a8546d2b3f56b1943ac6a4197aa5ad623cbd4acf39db342c6365e99e5693e638da9d)))
(b 126
(k 0x404aa8da74b984fbc6767590da59e67d93a3b4fb27e566d0f384a0a7a9d676a027d8ea09f95af4a329cb952cf5229f4548de6092a07ac1539165f93a172df2a4cb31c26eaa53afc6c9d6b52f4dafd)
(b 78
(b 117
(k 0x1de0c7728941115454bb4a33ea071b3c41c635115523689afd05adc686c055281860aa53f7799edd)
(b 111
(k 0x8093b1b52cf31144d32432d39405e699a3a4f9c672933779ce76b7427d82fd)
(k 0x1fa9b304faa92ac4d3246d3744a890a551b1de02999ca3693e1e663b7592b92741e2dd549564e9ca1faa946c9d395a21dea59f49d375033f53ebd)))
(b 54
(b 98
(k 0x7d4f9567eaf43c53ec13d47b0b1a69e6b19467e8ef374fd32836582ef3cc26bd4eeb5)
(b 82
(k 0x5ca4cad1c6608f338d725399e21b093f4f15e9ea9f077c04fb949ca758f13ecfd868f1404dd4248b4adc60e337aa4ad3f49f1dca733dda34ce333deabf)
(b 118
(k 0x58c24b51b27d93e769e72b17376a567d829deabf35cbd3ec7a9f63ba7cdb1b0b53bcd73c4ed5ce024f886a7de6dd1e27797a7d9e67a9b26f858b6cef5a8799c4df2fd3efd)
(k 0x202bf64b740f6b97e83dae49f6ea54b51951b))))
(k 0x9f2fc826d48c351945496249872bbced2c5033d4fd5a877c04f53ecfd2a57e3e8fd5fd2b04ad7b09479f62c7092994e3b9b44ae127d3553ec1))))))
(b 204
(b 90
(b 117
(b 202
(k 0x14f62c508a2ed1f43c5db031e242886bbce331f16b9886a84e31f5db01)
(k 0x41503395013fc3edc64b96a839feeb063a84ca3e8ba268b228bd4325d6768a9a85f61538ebbcf181a0e7fb740fb50915da1dafb41d010839889a60c0dde494d34354f080e6542b589a60c75eb1b))
(k 0x196d6a14ec4d2367db047d1421c31b3fce73cd6a76a766d98e569f6788facf276435015acab325073fcfb619ba7a82a73319602c9274f550c196a62e87a2889a2cdaced1c686a0a549de79ced6aeb))
(b 146
(b 117
(k 0x5abacff214fb1f46f8ef4050d3fcdf609150307d649740937db8d037688dc04cf475114650d3fd0726232c0dde18e353b4e353d231f44d78840592e33c4ed0776f96b0d41dd675)
(b 157
(k 0x68a02b92c49313a202672a4ef3a9462e8a2b5)
(k 0x63a2690a226a9e27d8fb68ab4932acb505d2b53e1cec95596240cb9638e15a8a2cf03db46027f9722e4e1799c68684a5cebd2e5f62a681b1ce3435e2df)))
(b 98
(k 0xcb7a95a451d427de25699ebd37ceb26ccd16b809fe7a89a328b98858b195de8dad4364cd779e67d9ea5893ec1)
(b 186
(k 0x3b57e451de1150d41ce73fcfb3b4c953c405ea86a9e7db7d829d9b43d17415245639a2668a231d5a4f880bbd0d41c1d5522ebd4511b438d5277a1a82982ab8a2ed4ed7e7d)
(b 202
(k 0x539459a4f964829de7893e5a9e66d0d49540c3d1348e8c32e4c927cb10c9428fabf82864bc4bf3ce065a8c32fcb52f4c91f6025d)
(k 0x12acd1b2779ca818bf7aa9e79883c85d6c105f914c15cc511b5137f85f9d4b9145ea7d))))))
(b 216
(b 60
(b 118
(b 99
(k 0x11d2346d4ec7d06ab4cda5fac6468059b6563d4fb0929c779e67890d3f5ea39df6df)
(k 0x933bc772b47594653b0c1bd9aa92c42a5266f9faa2962162d329dea6d8debf26229ceb3bd313cdc28e9fa1e6df35436a1a7a9faeb6191b1d6fd37562b5))
(b 58
k0
(k 0x6397f7f52c0ef54a3c835acba2765fa3aa926d0927cdacd374750b52e8459fcad30ca316a9b27cc71ac3b95a759cea733d1a5c9ba3a90a588d426dfa1093d56a8d26cbd4ac8f549626515a3693e7d)))
(b 36
(b 90
(b 117
(k 0x2b5c64bbeccf40438dba7e850b24a726d8ef146c4256a80896689f62a2fd46d296f8a13ec6d27ca725e06ef131b58da7eac6a7a867d99ef51aaed)
(k 0x78a84ef064aa4175432b1a89a32b0c5693e819467ab0479822e02f326ce74351138ca73bdbe7f92b3bce738cf5849da21ac93bcf53fcfd3b48b67886bcc98a76a9ad3013d43be62fd3b5d6b5))
(b 78
(k 0xeeb530cab2f4c733c2f5baef068a84954e9824505ac258261077bf582268babf2361a2b931c4b9da639c6bf0cf799d6368ee639dab56e9eac9)
(b 66
(k 0x2c56b195631861bed15c9d66c96267861bb497354f5364cf2c5561fab9364ab2c4569525093a58becf563a54bf)
(k 0x31c6e9beab27c6f3d54b0ed569627a94e0de6d3f4f517edf4f90d4acb11da77962dd364759b2fd5ab04344bd2ad8e5883b942d92f4cf29c33ddeb15a93e9d))))
(b 24
(b 90
(b 118
(k 0x37cc2c32fc1b5b622a9c1df096a9b673826cdadf425ea26cc922dd6b5)
(b 117
(k 0x1e33b02c751b465174450f136836bacca0fd77d4c8a2e87b1b48b344eb3ec651316ebc47ebd46aa1)
(k 0xa986aa11947726cc901eb26a69d8ef05d3788a1dcd577a8419e756eb24a71a8ef10950992f340cff3d4fd329dab5)))
(b 66
(k 0x104a1588bf5359a73cec11683989727d9ba648d6588d49d1424e9165c9ba649626518e58863b24c35599a0fb7eaac9f1b57295)
(b 78
(k 0x8ac10f44a9825fbf4c909364982035679dac93056a6397a3bce33b4eb1b57edd05e9bdb29d)
(k 0x6d36c17dbe9f1ec3b8c2328be08a561e8a7364eb22c6536906b5214558de3da54a10f53bcb15a99e3d9564f92a9d11b4e86a428ca22c7aa9cef09b7a9e67594e329fab5254dacd))))
(b 90
(b 118
(k 0x17eed3d43d59245ad49f1465a93e61)
(k 0x1b668a84035549541b18542c332c077549544d184a991542b50a99140cf5322b1c5d50838c8aa1316f51a92ebf012afc9a09aab29c790f445154a9079d0c9a1c76b2aad42604b24ed))
(b 66
(k 0xb5324b12844d0ad6487dafcb917d52619f46115664821e024f86cc93d5724b89f588d933d1d324e32c58e95)
(b 78
(k 0x648aa97b7417ea16e9825e89f2542fd421e97aa93e86c3752a8d8fa61)
(k 0x7d0b13d4fd5a8de6c9264f90a1a8588c29f18e958c2ab1bd2a5099a0bd548f2c70ae63a96769a27aafc18d460d97a53a4c1bd7e658c65c9ba608dd3ca7cfa45)))))))
(b 252
(b 118
(b 117
(k 0xf13bcdf3fceb2a6fb036ad6365c9f6989faf5)
(b 187
(k 0xfb51b0c6d35c7eaa4e12c43e8da869ea35dfa454df6ea7c5ad1a7796213edb7e9bab5)
(k 0xf53acf116ad92f5630f14f9d6d30c3759521bab56f9b2589fb013ec52cd54ece55a97a7d9ae46c7d50cdd37d3eef)))
(b 126
(k 0x36c6d4b3f4350ed5a8b27e8758a670ad5153697a2f5012ecec2fcf12b4ef2f4f3a58aa29c9f1b6767291a7d)
(k 0xbf174ed39cf33aca71946397edd54c3546cfd06fa2cef34d6a4a47f5f9ea56875ced4e8d)))
(k 0x1e68732e3ec72b089bd4fb4b46c13edd65ea6b99fa5cd97a5a3615a8d28cb10da8ea569996284a86b529658a6636afc43696989034cd2b3f4fb6fa360f586a574b84a7f1611a36e3ec6c1))))))),
(b 204
(b 114
(b 60
(b 82
(k 0xeb469e61f651ce49f72d0c3f87aa5cad3cdca9dc4c116e36d90655)
(b 80
(k 0x4ba266e91b010aa2681363aad25d016d9068b27c4f9ea25c9f7dafc82a02609fe81a2679a76a7)
(k 0xdd2fc8351d0112e3d4f13554e6ea76434e539cd130cf338c3461a56bacd54ecdd45898bd4f135cff5fa345d)))
(b 80
(k 0xf5b188a3ec4c799ea6c9ca3ec343ed1653a0a7fb9c235ea7da4673c0439ce6316e727cdd7da0638cb9b171d3648898272b9deb53)
(b 64
(k 0x46bec619e223a35428d54ea266ca9c1e363548ce0df3d40235428cabf254157326192a3992e328354283d69f994dc39ea66c9eb8b4ec047a90a89b16868aa7d)
(b 48
(k 0x21c1eb53809d632a763794e12eeb3d57e19c434c74595a399e2db25c30dea7192ee78ea345d17e14edb38cc325ce719c6ab5a7632a6e850d94ee0a4b9fe89845d0df619c972fca928dea7d)
(k 0x38f323508b3284b94c6f3c4ad50c04455109ba8b067719ae61afd1a2e837cbd0a1cb2f3e9249d)))))
(b 90
(b 202
(k 0x6aa0b3139525464e30ef4747d3461a63ae6f340c2fdc6c5a02a984cf170586a06f1)
(b 186
(k 0x35d31068accc798b9ccb36cbf30ccf38cff073b16020c3a7c053750c9f202abb9c36d166a9870d8e99ef50e7494cb1eb0d8e855c04e53450d65d3753d073d4345ce4b9164f95a61bee62ef)
(b 146
(k 0x14783bad454551d3c435cf39ca2b430e57199e70ab2a284bad5d62d4f13be0219e98b5c27e629cafdf75305cc8ac5bbd8ea2877a5e3b03)
(b 226
(b 157
(k 0x25d330e3479fe73c04f13cd0550c13b335a8faa1c34116b533c97869fe4a9cef5)
(b 187
(k 0x36d033bd07344e34dd0539d0121a83a029cbc4ff0c380a3292a6ea7a865954363c27e86e555e1af5)
(k 0xe7b2a1af53cd4f0b379a0a809c63e9ce4e5472cd0139d0d3cdea0b3819c7730e5719aa81e2d4f4dddf31)))
(k 0xef0f57799e7898f53)))))
(b 146
(b 82
(k 0x1f6ef21c475e2c73acf33fc0a307779521c9e207197d26a325c71aa62e92e16a85f6bf0145c75346df68aa1a799fe9f)
(b 94
(k 0x78a76c744d4b0cf3d8de3b90e4995a71a3a10d6ac753e1e701394ff39c475ca78bbd8e45)
(k 0x7793e5f96a6f9d6910e45d05fbbca2618ab7d9e4638ba588f64f82c5deb53ec8ea7cf3153809e6c722a74a10b11c9de11411716ef39d8e438351e42d124435f6789c6395fa6e85)))
(b 98
(b 186
(k 0x11d72b1cd927cff14e989ce6f99e2a6b52a49f3047d8ebd44069e39507988688854f1690d41d4f404fb564cf37cde18ee5304b52c87da222ea0ed1a2a5eef)
(b 242
(k 0x4a952cc8840d1525928eb1a02599743cd3e6f9b27a877b2ce56384ce1af53fcf35aa024506bbecff9c8f1779668e86cb1c779e6b52c4475ead13ee1a0eab531e0239)
(k 0x39085633fc0b5bfc34736b27c8e9d683839475eb4b0212a8b2a5877dec1b2b552e1a6f99ef53c5012283aad5110e52d6626fc047798efb52c7353)))
(b 82
(b 186
(k 0x53c868a92fe0265bbd43086c769e92a6e98ae6f51438e9ded0b16b98a18083db45474049373bed07)
(k 0x799145d0e45101cd3e6e072e34771689bfc152871458e3d9260a3475f91317ee53053ef50bf3651578a1a1cac724cd738cbf80a2623a9f25c47552c74bce379cecfb))
(k 0x2aae681a1a79a548097ea39ce79a151303961b8b1890a50acc13e311d44d598f31b))))))
(b 216
(b 60
(b 82
(k 0x77926bf30ca72443ed1a598fb51906538a7488ead125c95a267e946bb0e376a3a7782e5c709799134adfe25af13cdfa3755d3651d236d151513095b8dba8db7df623afd304b944d0d395ea9f)
(b 90
(b 169
(k 0x25c1cd5a4f92eef26c30e123f9ea679be3c4f54f87aa452ebf1a2b30935f93e638ef81a364c5ea0918eafcc53d4c713e62cadbe8b)
(b 155
(k 0x1db094352929d1b2cc3ae8e8dbfc47516b5bd406545ad4c735ca7549361d68b619aa21b2b46d3b2cda301)
(b 141
(k 0xf34051d4352b424ff3acbf2cc2ab3b80a06ed1e280916a1966f5)
(b 127
(k 0xfd3b4eb3c4e140c0fd8cafd3e61bbcf3119779d6819e28b)
(k 0xef344d51de6f9ea84afc778f53f4ff5fa7c2b5013bed67097e1e8c31fa63aa4e12cc8f3ccea4b81decb5a9264b986a93846f98e7993661a2cad489093c4df384f3314d10bfb5bd53f31)))))
(b 78
(k 0xc327dfac1)
(b 114
(k 0x4a6e6553f49f44ce74acc59fa958f5230ff95a86899fa650799e2db538ce3f9f6418fb20d461fee73ed2639c4d4b8dd3943d37cb540d3e79)
(k 0x5f9742fd2e539366d9267d9e46505f88b2b2693e16a5fb5c9f1bdba91276b3)))))
(b 48
(b 78
(b 170
(k 0x2fc4697e6ba2645956fb0facf0d130cf53e83db1cb52fd1630868aa49d2addf31)
(k 0x89e2c3e9668d1345d07ab46a6a5a74353b4869661aed17d9867fa060c798bd4e33fcfb18684a3ae735e0208b6c93ae70f55ce9e81b1661cc5df1b))
(b 190
(k 0x39d76769e2855ed6b52c714ec3d1544d2851b4acc12369d)
(b 50
(k 0x1f6ab0bb7d92b5a90e67a7476a14172a94394e47986519f43ee02789b679861c6cfd7a854b6dc62038b3bcf154cfd07d959fafb6383b936d130dda8d)
(b 86
k0
(b 36
(k 0x31c457d90e5a89a2a8ba2a6454adce67a74407163f58b274a9b19da3ec71384d1174cf1346736ca995886cac5dab51b274f53b4a922a3461)
(b 82
(k 0x7199ebf37c833d4b939c8736c20d7e439b6a59ce2eaa4469da959b27aa36d108b7d9b2499ce51895cc5133f52ebb)
(k 0x559767e9ba508ab931747390120c451545d19d265a90e67a741de9d25d76228652fc5d11552679661dec70fd4acdd3395afb038c06a6e70e395b6c799c663b3d1b45a3461)))))))
(b 36
(b 90
(b 165
(k 0x77d96630143716b3a9f6b1014748aa3a4aa79013bcc32a6631b0fb459864a93e67867b0c9f22c6197e1e58e67cc68efd)
(b 158
(k 0x254c32a4ef27c6a9b7030d54f986549b681ad41e9de738e24c48a3a94e268cad1)
(b 159
(k 0xa7354a91dc78a7c7f9fa71a1294a068db3c405a2e70bf31dbe9caa6719966a81ab170d54d2931d6a8d86392ebf818c5c352910c47906c768cc44b97e68895aad8e7193e2572951e36fb)
(b 155
(k 0x6a94eff4e4d11059c9fe849c68da2c75a76424df344c795a3701)
(k 0x37c25d7e37becdb34437d7e1524fafdc6539b668a061013f5a31d33c5d1167db7d8ef11398698e4b93e6781553671b6d4e98826cac553f4195fa8188a95e2c66686b1a761c69195a1a3545bcd1b)))))
(b 114
(k 0x65056bbcdf31c9f989016d8c5a0c7322df69548ce72a42587a9585a2e87f27cfd12b3193e8b1a88a116fb29d3a7110177880b6ce779a067e895a550327df606581cc4db3ac81a3a68bece7a98ba79)
(b 78
(k 0x1397d8a6689ea156a9045de4589f18e819ae31da22ea54c22a49f33cd7304b5a3bf4869fe789e67d9fa1fac735cb580863d4c7aad5de9d)
(b 98
(k 0x79cad1b1ce1eb31638ba6fa46678ef4f8f554d6a45)
(k 0x5a8f2dd0e12a49f95974fd03ed566f37ce34047b6e8ef0c7779564fb74fb52c3d53e5890e5586baae021ccfb3547f1f6d1365de5cbf4425e67f9fa4f863a442a522ab3649f77cacba95)))))
(b 24
(b 92
(b 66
(k 0x4ac8d27d3b3949d46c1f6ab4a91a709865ac04b10fd4ad2a194b11c2988ca299c67da57160a6ab30cb11149f1d46a8dbbc0f14f8d51abf)
(k 0x48c9d4acc12549f52c0d11ea55fa4597e22a967546c4fa361e84071676cec3f94e358de27986352aa563b4ef3441aa2ce114cca54c652b4a733c8a8d))
(k 0x1fceafd2744552d3b4acdd2cd2308a037e2d2b1fcb32e8f5234a942312ec85053a46bb2745d428164f9665080cac7459a28da0259a745d3f4ea41))
(b 78
(k 0x61c4deb8b5ac34566a19da4886145986548f31b0b93e9565a87a268ba5f9160de3d3c881aacd11f47a9de3ea7cc12fcb530882fd)
(b 90
(k 0x689f445978f40364d01809f7199c36768a72b40cf554c1cef53b5a245c6c8a91)
(b 66
(k 0x2563507da7c6a6121cb92a52a3d1f43544513e379f67298e22a261b1f471956729ea688fb639852a42a451b)
(k 0xb5489341de6127ce337c30922c724dba9510d91a14a928431cb91e4a34395352c794f863aa4d11a2930f13edbaa59ea9f489f4b3))))))))
(b 60
(b 252
(b 82
(b 99
(b 146
(k 0x46ced424f12e4c53fce139ce53cd150a2b84bf6f9ca54e2b1d)
(k 0x1eafd0e3a5898d1d1d7ecb51b18a739c278a1a5c9aea5b043be36a59ea7d886a874b54ced8eb941c6b35ccef848c58f4f38291d38dfb3b))
(b 114
(k 0x29cb3430f5468fe969fefd39c55)
(b 129
(k 0x4ec8722c8f2444edde799ca6ba8c166598a9b6a7)
(k 0x196fd3751b4dd3b39d4b1ba7a91931d26a1a76a5a2cdb052d4ebf6fa2a1fe973ed267ab84539ae4398e7f8f66e87a862a5bf51b1554329d3b3b57ec3))))
(b 90
(b 110
(k 0x1033d4ef3450d39c1a30986a0281ced1b)
(b 103
(k 0x3d5376b4050d54ce73f4cf071dae0e73a2aeb46c665a9a9a8ebfac68393350d033f507b5c74819de86a2a37d03455e27e9cf3b)
(b 117
(k 0x77c05072124dbc44f9da789d6fd033e5b837e92d37d4546ea676ac6a1a12fb0c34d84bc74df31df616adf4360e3ed9e2d686d0cfd3b53ef5)
(b 159
(k 0x2668e9d6b524c8f30c6aa5cfb41cdf33c65a3a679d6999caad07ac35aa709169f)
(b 89
(k 0x2d5ce86cc4f30db4db7c3f6c68da667a878b7d031faf5a98f34050313e6d9cef541ed71d076b45ce7199e6d9e63c4fb3f5be20ec339c61a5c932a43f4169f1fdeb47)
(k 0x5ab7439cbb4d86b97ce7262c75494cc3))))))
(b 114
(k 0x3f4211645d276e736c1b68b10954477167e8f46e9fa65146404a322c936d92e3755350dce0f54750df654d3b4f9e507)
(k 0x5a8b540493184ef091809f6bf6e8ea127311d4b5454778ea9f365fac109f46cba268ea5f926b3))))
(b 90
(b 208
(k 0x22e86bb4acfd133c7861dedc6a99a2c9b52768eaeb46c3ab5283c7427c3d7eae695ad6b1a6731)
(b 214
(k 0x1073f49cbd50d1214ce0e80a2aeb20e7aa06809ca769d6789cf1d0ef38e0e809d662cb37a9ce869da116f13ac6192eef405fb31098d453d4559333cdf477537f)
(k 0xeb38ec686ae63bc1870775b8c3ae0f0d31c2e77f2ced6f599e3ced40d1b4c45adea7e9ce799c67d871ce5330bf6f9cef5435d6598384ca7dce6623f46dac6819fb8f6a63b43)))
(b 82
(b 208
(k 0x33d4670afcdb35c24dae3acdd5f87a3a8f6c3236d1056b945583aec41d5a959da89a86a4982989fa38d1b6e9e29f)
(b 210
(k 0x2cc23b4386bcc779d6fd1b2869ce72886e2d132267ea871d7aa138f)
(k 0x7dd46c67fe3c396368a872aecc33ccd146d1d9cac62eefe7a92b3c4fd484ed58c72bd51dc7d0c1cb1b474df4f57f4adf688a2a76a1a788df4c5153449f4757f7e9eb53)))
(k 0x26c9307eb0e0277ad4fb29cdb1debf05f9371e434b13bdba9109ab30bfa5aa69993e9584d17f434cd5327cb22a6999ca8f1e827dcefb3c646bb077a7dfa75))))
k0)))⟩,
⟨(b 117
(b 161
(b 151
(b 114
(b 202
(k 0x9fa4d3956d4d49c20c8f9aae44fcde7ca1e2e8b94fe4e9f)
(k 0x22331262609529fa5377026e6317a4a0f63034d75829c9ea9fd3c2ee7d9494e26c0e2f99494e86a7c4d9526994e56a0e9217b2910d9495a835562327))
(b 104
(b 192
(k 0x5250b233757147d3b5cd310dd489364194f32cdd27d3b26e7f172e43794e919720ba42d453f0d05da483d32cde4993efb)
(k 0x2427acc4914d4b948c2b672fb434317393d62e94853ce4f58ea8a080c5e72392429119c93174b927e773f))
(k 0x4e527304ae8b3a453b2151f4fe4e499ea6e84dacc13f7cc9d428d3762e9f0a7889368b841abdba9d89dc8582b1)))
(b 135
(b 192
(k 0x35420e92708990839aaecc91c2a10839e9f6a936ca42a5f63b93653b1c3ed3d54bb4176b3304c94d859cfcad4686daecfb48d3220e8d2cd4226d23071a4a0afb0aecfe928329d530d)
(b 202
(k 0x2072909cc360a44cfc0a29b30552709a2253214d53f3850545cfa26c6d264a75dae407d51b246d94a1a3b9166a8d526ca74d576db)
(k 0x1728936c7da6e888f61f7474bd1753d3f3fdda41482bec9b4458e0a97fbece152cbb3a42ce7ea285daaca308d10882a92bec70394cc50d)))
(b 131
(b 175
(k 0x45e4e9f2453522c4364e7a8c15898ebb08327d1ad11278b891c9e1a435495942161b3b9faa45453b94a2e87ab68fa129185091b8b3d4b92cc436a27aa7e4f03)
(b 199
(k 0xbb27c9fa6293c0c891dc5f21c27f5193a7291a0ea7a3b0d13b9093e10701a282ae0331475113444fe7698a3aa7aaa6289b4ee53212470912740d565498a60d14ceb1)
(k 0x1a31d4c4909ea6893b5352341cb986a067fa5262d5486819e3a6ac369a404d55c5069498b45)))
(b 123
(k 0x53936469971d1423b9624895e53c14fb)
(b 115
(k 0x9bcc4ed15d4890f49e529c9a240ddb0532c90a6634420aa968a44679f882907393e54b40d219d827d4eaaa6a54d44b132c875745d4a79a842a7c9143a4aae90382b464f0d)
(k 0x1532710346bb4bb0c14fac454a1a9d9628190376922d109f7a9b656a62ff))))))
(b 165
(b 151
(b 169
(k 0x2a422d52889971342426ca932d8e7f84dae497234a94f9bb31)
(b 119
(k 0x9b56d130fb0711f4f8be41a421369120d5d4749f8b9bb3108354854a0c9b2ec7922c55244cb3e91f27c9141cdd4751b3f)
(k 0x1532727c58cc4cb41c305095ca428984fca52198aec4054d5481f66ea92d57258a0e1a6a92bc8d25cb511a5c9369f9899717)))
(b 131
(b 175
(k 0xa99fc4d0141ca796144cb91f51d9fa0f1f13353e9a3045853989aa48d9fc34526425aa4e9698224f5544ca98b8619a28d106b0a725caa67e1619fa0c9156e0731)
(k 0x8b98683838a34c11dc7d4fb5498a3aa28ce8390d554972d43b1345fa6986b116aa2ab2a7a2629a8751622830428fa971526e8fa60d54469523e8a960d153ec5))
(b 123
k0
(b 119
(k 0x53d6d3f1d11f53a63052c42269f82922839f69a91a2648d214672449f236fb41e1a848ff2463ad5)
(k 0x10d4fa2e6492283c4ccb20229a912e61a8ca0e899fe0914dcd5313fc4883153e8d2e64e84c15c265ad4fb)))))
(b 151
(b 169
(b 192
(k 0x1329b071214993f536bb2b46193e5197656a228d1223888b82962a6b04cb02161b49418e6498e28293eb587ed250d2347324e528981f4a194bb47117cbaa9)
(b 156
(k 0x1ff494b98e47ca573445050c73fe52b9a228b0a992a4697a527ea5709)
(k 0x13145c4fe62a932c6f137849f2658aab752d3fd13116969fea6a6b811299ba2f5d98a4caa8ad25c732e41a52e6391e7c97a8b9899622c854449b32cb302ea867ea92ee2739)))
(b 168
(b 114
(k 0x234ff13e5ca5a83c3413136a27354fa5691c2489a0e20c83c9d674ee1b11)
(k 0x2d66237a42173494a5b70d12b8489fa14b32461a8bac4cb1724d9226690a6d95e6596a27f0d3fd2529b091421c9267489120d6b3141d1ac3))
(b 158
(b 119
(k 0x4689caa60ad5117489b6918a920aaa9165ad2454ceccb9fc0454a2e469fb09)
(k 0x12945c246029c9b684a2eb1444ff074a4e9151c9f909390839ca3a5ac056727694c9d4b3f4ff868277399fa4f012e4fd27e2ea9))
(k 0x4aeab314451d24f0d2525d9864fbfd0529a11a3ecc513084d36429392b4167e91136b954846aa4a72bcb9619b61b72753d1d51d3b44c292a94191a3ccfd7701))))
(b 131
k0
(b 149
(k 0xfb09dad60258a268fa630527d0930d1d3fc2cd6a53a0a166f993a3e81a3b0d)
(b 141
(k 0x4dc7576c73ecd72c4ad27cb516a619767dc15090a13edae4fa4a53850ca453bfc81bed865a962ed)
(b 156
(k 0x2b48d2bd0315a47acc4ff168da1eb198ea91821f47105f92d35294155327)
(k 0x7fa2ca925ad1152459624d92f4fd1753cbe47ce47faef03099a3a070913f86a0a8b99659c4ca4a62a685262f391ab4d868a945e4b27))))))))
(b 107
(b 161
(b 192
(b 123
(k 0x22ca709fcec4d45d0540aecdd068d4d4e8b9f6629a64f92250a745398a13ec568a1a819f68d0814e9f68b86da9d761e8c527c7f35ccb0f552488a1245927d)
(b 151
(k 0x17286a2ed72c42b73b6ba42a4906b5a7ebb)
(b 109
(k 0x13e699ab4c2cda26d94ee71cf150d15d98a669a705)
(b 158
(k 0x2cd3e66902f3454d328491234a909faa4fa7d99a5091a4f881b0566d7)
(k 0x19315514fb36d030812649f235ae6590e1327d2cc9f2448d6888eaedb6484d736cf61a24693ed520cab166db4551134cbf0d)))))
(b 187
(k 0x659a66a992670c771a44e70b1455a65188bc25aa65a7c60a2e5894e4d4a745d768a996db089739b6488a7354db86a0a1153fb9c915886da7491324a92ed8ed1)
(k 0xf33146b8b381cdd052ed1715264a4a8a8b381a0a03d59a7d6353c918bbb4455ce27703829b69aac415ea98b962e3)))
(b 163
(b 129
(b 158
(k 0x93a6418a1240a2664a764f92215588c9d1345d3b3a53f549f45553253ac6348fa9fa7248a9e8d24e4684dc9db67393eb3)
(b 179
(k 0x4ad551219dc753934c9d414b487129d4b5ac4fc16420fab9889f727)
(k 0x3ec4d194e443cfa9da261055cc7d1d494549929fa0a6596713a2a2424b396d8e74949f284911ce8d93a320f64faa4bb36e26c7)))
(b 141
(b 114
(k 0x125a9a6f274753127213651476927d9ce5ca62c74243ee7a98a3a14741c4d3158c41a5727476929cb8c4c656b4a929fa269d8939c63b0d)
(k 0xc1669332716646a1a7da263ea2ca581f582fb2cc9d9396a84a269da7e21ac124eb344c4364e909f684a627d8b81c566c1436069f))
(b 133
(b 99
(k 0x11a3ecc444d533e91ab0c84b3131534fb93a3a5ac35194241031d2cd82284c12cd1a257274b5093fcc93a4faed0a4c9cc190a2a5ca32485171be12e3)
(k 0x424888a93252e9ca1211d40b05daab3fc3252261976b5))
(k 0x8388c9d8e849824fae4a330c485520c963a2a5acc4c34651173b143ed8e3d96acb))))
(b 155
(b 169
(k 0x3b5372c492a6ea7ac28db449338c08d6294e56459923e9060c53bb1cc338d090d52c69a71b5e921774d24cb927cc71aa58b165a08d62b1c2c6b64db06d738e2327)
(k 0x12b68a9e58c240b358a6ce3909b68aa828298a17674c852d455190972c5363f9bad12d4ab3142756268b6e3a071599c64e9bab184be5111176d986ff))
(b 151
(b 169
(k 0x272ed30c1fe4adb24c5499a7c95e5d967130a922cbb9c9494ca2e4693e1f54d304bb2349f45e5682a1f27)
(k 0x425065891d6d9965cbf52141427e3a5ca32263173f4ff4d61288996ed21a11a3ea7c1369f8ea72bb6a858a569c97259ad30d445b62aa8bced214941b6c32ee76a7cae12f9))
(k 0x9cd1d2522f4f2cd0318e7e859ce61a3046f4e438acc8b265da83c9c409425793266967130a73158635ce907d244a1769764e96727197137db6cd3)))))
(b 177
(b 92
(b 151
(k 0x4ada6c12a4bd2d454860ae48326e6a0b5aab56927d85ca7c99234db11ab53a656589ea0faaf3348d2d62ec3)
(b 131
(k 0x16a9d345012e4ab3b4ff28af340cd51825e89d8e29f2ad62f109d5a88bb056257972f5)
(b 119
(k 0x14d36cfb3842d5f28da02a2a6e7691658b9cfd32c58a3a6a9e644e0af5)
(k 0xb1479b660956e7354cb2bc549e678962809aa6584063658b9dc2bd073b25b68083262ee7414cd689967fa0617a809eae73fdc2b5))))
(b 155
(b 184
(k 0x71aec9d0f5999c66b9daa0a8a979542bd66508f242952324591042d0f5034f0817690a509525d9e33b102599ae5087ab24bb468d74e9e3271726198a7a97630dc67d)
(b 121
(k 0x1dad14a49898649becf5)
(k 0x2c4bd30cfb2ece31c2b898671a0c5aa425d962618ab30df63ecb13d5c34d0b0b45e6589f2719e270cec43d253d5015aa42719ae30cd77d85161f634ed774bd370b5b0a4a7fd3e5729)))
(b 151
(k 0x9f78a56405b62629a97d72bb34c252f94f90679a4291a027f9627ab0c27de20f53e902bb2cd7258859976b96d9a71708330c935c96251a4afb)
(k 0xb97696a0675ca7db65d9f6688f561bcc40d3ed3494bd3849ca5a929667fa2e6d8c32241665f5ca3265bb4d379844b248b88bbccb94f9b691bb5e27c9c2d7))))
(b 114
(b 165
(k 0x186d547429db670aaa98bcc14eff6a98e61c3430d726d8ce0c745d24db2d662e3)
(k 0x3fcdb10d2e5f26d9fae34dcd73ec1724b916db63898a02b911c9f354b347555719c2688a5be51f4bd275ae1a3ecff46501384a5a4edb3466ef3))
(b 82
(k 0x86ae4db384ff4047f98624eb92f4c37db8c4f9c27d9b62a4c945ce136e962cca99387db5cc3314e136d027489f2cc9136cfb68bcc3853e6a9a28698e3edc627c9929d86f5)
(k 0xc3489330129c8b07c7d8b93ec994fdc670aa450932588f36484fbcced3ec8b3241323d6198ef534d52851b6709ae589c67d9a21b67f35cfb1e67c9eae1869a6b3)))))),
(b 170
(b 192
(b 179
(k 0x14d4a4f504bc869a1565dd348b098bbe9a9f5bb550134427daa5ba026096a7a90e4dae45d8c0d7d715453b0bb9d92ac1d253156a5264b6c7796a12a9f4e4c92d4756a8b57a9b6cf)
(b 189
(k 0x5db6cb91a25c92bb59b66494d4bd5b52c6d11dd4ced2a67883604a92dcab5acc9075b5a769533e8ac70c9679a26dca45ba5e8ead6f5276569527ba5eed)
(k 0x4ac3db64893e5cb1ced404f522a6392a4ba8a7aa523c4d53d49536d9ec904fb55c6639da7acd46898e9885dc64cb405c6a29773451d324ed6dcac38d5a2acb77a9166fa529c89f6a9ae809a2ef)))
(b 127
(k 0x276b943cdb27cb53d4485aa559be47deac351c619ea94a428c83d65f3116a869eb1965a1eef0b5978ab4bcc32e54743cf54a86aa7cb93e9b6c9)
(b 147
(k 0x27cbb8f98e5aa4a54bd42725dc063e87a228aa325598b2b0256a6bbc05726d91d30e5e6285cb1cc387c842ad2f40662ef0958f97280a424d9423a9064e822e1e8fab5014bd1d2e5b65b922d1)
(b 167
(k 0x8ab5cc51215d9f2435218798aa3a3edb13b4aa524e44850f3b20cb751d298a92276a1a04aa76ad2d61ec70bb6396b2f47db6d1)
(k 0x2542d662689e271a7d39314659aa68c544844e9760d29dc3d2b4a952d1639c64ed2f4e61adb11587a5e3bc6596aa5af65dcbd153d662b7)))))
(b 180
(b 202
(b 114
(b 167
(k 0x106e5384e70bd5a94e5193623e9b73a3ad138c47cf163a1a3447b38d0d3955adb)
(b 112
(k 0x70a7c868f14353ed531cd123a5e9866b98e7184fb8ca56ab9c354e3475ce78a1adb)
(k 0x1b70d3c4c339d2b3441aab9434e339cd3a6ad239d0d34cf13463a70a94485e286a7e4fa32849c672883474e327d094fc93c35aa28f1d4ace5435b6ad)))
(b 74
(b 102
(k 0x1e4af31d09304df2cd1d35416a5f305966a9e2708f25998e9f242869c2b9)
(b 147
(k 0x9fb444fbc535424b53bd2b22c78a2a4a9665ab85194045aa4268b6c584c314d80c84db8fa1216590aa5e212b1f4dc9b2d5c271a32b9)
(k 0x4fb44b936c39d865c8b56d9a70d1ca5498a6d98610ec536cb5708c3264c5254b50839f9ce4facda2f7)))
(b 82
(b 204
(b 102
(k 0x1de78b3c4ab2cc12a437dc2b931c2ddee54966419366aa3a73996d1)
(k 0xd147c27da30d46413f0d8a98663902cf09b36e1a409862f4a910a4aae6c768bdc4855261b1670a529aa5615ec3344a98fa32df))
(b 194
(k 0x202df454e51650921268b6ce1152869864d9ca0c386e4e12708b2e70d58698a6d9967782e54a46e4cdb2bdc2cf)
(b 104
(k 0xf50d21a448d7529c663ae43858a5c9965298e71a1a435ab150d5868f7434c7295a270b9c5258e909c22e4b74161adb)
(b 214
(k 0x19e57b842ce1a52a7c6f93ec30cf438b672ae61ea042bcb92a88d5994a434c7294b31ea543162a5ca86b9857b84c3679ca59)
(k 0x1210ad38cb7c588ac34b931d5e21ab92dd4a40a542cda213e59c2515869de59)))))
(b 90
(b 127
(k 0x36c9f3c4cb0958fbbc810af6ab0cc508b4f90d22c97599121dc7b204895a986e1)
(b 141
(k 0x1bec72dc2b4a94dd120f78ea549b54cb563a52d14ac315be44b849738c2555a598ad72859ab4b543a0b0d)
(b 155
(k 0xab5498eb734cc50c55694a5951d354a95bb4431da2709aac3)
(b 99
(k 0x233093dc356130d4ac54dee5296e95c541eec72d5a2779aa5b986294b7708e195d6c78a3e7082cd4a86b45ee61a573f)
(k 0x1a2b530c23f113c5a26aa56618a52ddc23c4b73dcad434c3354e34188730cb7434f132cb315)))))
(b 66
(k 0x15ac340b04b70c14399a5c98a5996ea933c112d15c98a67a1a619ee0cf959670d25cef30d5a25c59a3a1edab0d18486b8d6e950315a96e5c83bd9eb52e4d1958b733cad4a84aae4cb2dd52a5)
(k 0x6596668a2481435092bcad2dc4359e6f96e719ca951e4c1))))))
(b 194
(b 127
(k 0x4650d36c2d65296a1ae131452a9aa2a52cb212b194a4a8a5424fb2f47d11196778af2d4a57092a384a52b4b532caf30cc54690d30d192e51114e5297294b8457a9a5397294b2c4cb14fb53)
(b 147
(k 0x11947d3e8a8ced1425110c556ea65aa7e52b850107d8fae69790e84a0a2d51f70ae4468d2938fa24f4d29cc52dd0e2a6d14ea0adb)
(k 0x1196ad3501314e156c405524db6ccb50424272b555132e9a9a89d6da82ad1ce7294e2eb1507d86b6ee227c9d20cbb176db32cb917227cd131cc31e9f69a0fac762d4cb196e6dc253f)))
(b 218
(b 114
(k 0x3546727d2aa536ca71ce709b67898e4badc292d13549d3bd6ea98256a6d115373a3e6ac84ef56c9c4f9c27388339c9b09b7394ea568826d6ec725ce138db6f7)
(b 98
(k 0x37cad39ca5041a99120956dab4e726eb763873add5352a52d133c14acf8c96e6aa22a2a52689beef1be7b9521ee9f5e9565a8975b9292dcb354d4ae1)
(b 112
(k 0x22c9f31cc33bd7b1a2529de379669538c355c2629a26d9be659eea9)
(b 102
(k 0x395213243253e106b52b4957bb44df354e1156779c2cf)
(k 0x1eec7324b33059923e56ac6a7863b44c3385ee3c54f31cad6f9a42a642949de7099e71870b7cf132c68ab49b39c61b3ea611f43c54b539d9327)))))
(b 226
(b 206
(k 0x1a2c727ca539d271e270b7c4356a0b552cfc8170b3c1a254a1a61cfd6e56a4e3c49f6f832e1a9f28a52aa6e116ac949d9e8d0529c33f19c9fa1adb5ba4ebb)
(b 98
(k 0x6dc94e70a7c950d6da4e52a531d1256da32809c2df0694f94aa698b385ce0d156a54a92cd4d03eaa5a2c52d5b6f716a4a85a8c54f255c2cf)
(b 90
(k 0xc5232a7861b55ce0d2956dc754d0ad2a93edf0b38681e966d14f8ea2b5ce7083eaecb3314a72a4b56dbdc0a578acd92154a53c5c2316b52cab330e1acf)
(k 0x9f9b69529d275343969a70863a54a76d9e2f7))))
(b 114
(k 0x84d1d8b1647d5153f49c789b61aa52b9cdb1b6a78ea9a3167394aa6b449f3844fdca2958b43549535a293a0c346c62e73f3e96aa6a4edb7ba5353)
(k 0xe133c7092a77863b4494b84a5404ef6f88fc34bd2d4c5034a54a96397a5a906d12954d7bd4cb74252f))))))
(b 168
(b 194
(b 177
(k 0xc938d0d20cc3344c5192619225e9be67837d7268c7c8d394fa6eca4136c32953194a8a1ceb971868b9d152f4c3504cf4c4aeaaaa1ac2a0a7e1b3b)
(b 127
(k 0x6ac551932c4ed665c96a2769f65a724e49f2d4c96dc34c33149ca5282a322ccb94654a27ca294a59a4eb52f4db4e61ae1)
(k 0x39515464cb5acc536d3b38c7289fb95392d5aa395b665a630d0e54c61a8a9b64ed293fd1512960b6ca75298b1d38454d054a4bd709fe13f2931e3271a3adf)))
(b 202
(b 179
(b 187
(k 0x1316aa7c394a56a9a2e70d54fb3c0dab52b495214af4f956409a2db)
(k 0x1112128a9b65ca6505394356127b9ca70a6216ae1679b7390bd689726a99ed3072b56aa69a6217ad1384db7b870bc4b92ad0922d214fd392728aa559eb3))
(k 0x48498a4309444f7212c31157b8ad23a951b49f2149b2458e848f7475214150952b44aaa7219e94ace2a82859d8d554e4bb4154ae1))
(b 192
(b 214
(b 179
(k 0x2533f5341931153716b38a6d551f475673687baccad34d1d4ed2d3950c27d5a4197298aec30e7269a3add)
(k 0x70bc4315c2989e24e8db5b0a578a86989eebb29a78b7452ab67b87bd255b689313255b5548d70a422e5766ec44276967a94a274a5ad89f6e84fa94f52e57719))
(b 226
(k 0x1294d4e14851d1769fa9e468fac5ace4a9930d)
(b 218
(k 0xbb3452122270a4282a6ac9088ab576708e1415354846d648889a2bb30ce14ad7c3d60b83)
(b 210
(k 0x1b53f4641c566bb4742931178a32c90f5689c20d7a4c45935f0e159a125d99383081608c15d87d64a3a2ecb318b3eb24950956db171daf85db4c64b5d4527ce5257070d)
(k 0x14ae1222c583561a689eb4d5c505484e14a6eebb)))))
(b 214
(k 0x10d4c55b2748d374c30d18694a4692a619c2648a320ce15dbdc1ba8ad8d4e5d9664455b2ed92df10dc5ab62950d4ea524a91a618cf6e873c64d5445771d)
(k 0x9cb7d7b17752852ae5be7aaec4a895324b31ee7aaecd22e4bb3445db25214754b5b086d3d1d36b160e19c9668e9b4c92ed4a0c952c354929e6fa233f21a8ea127b9c2b1d7cfb4b)))))
(b 188
(b 202
(k 0x1ef3f0db6882567e90912b96f94b014749f33d153bc34e4227dde679867198539cdb454e330e5709)
(b 194
(k 0x7d5cc0527121a9b3c5ca526dae26798b09)
(k 0x3dda256d6cef33c9558c7d0cf49e1a84986a3ac6909de54c33eaa689a68ec352f51cff3bcfb4b2948698e12786ab51d425b65c9a60fadb4a4b925dbe7a9aa2129f34cd556d4abb)))
(b 179
(b 202
(b 104
(k 0x485012e51107d4fb2c5ca7e38b54568fa5c9365996edb)
(k 0x2359d0ad4682352aad2e4b33eea4d350c6d9eeae9a612ad56796f67046afee727d5762d5f1e8b936cd1354d3488db4e511486ef2b272689e25c99623b5d6da033f))
(b 194
(k 0x222b74d5570cb4f9b668d344aa32689968899e59d4c272dbaba02689578482e52a54d5e235f)
(k 0x1532a4b757c9512a6094a294cf32cb923a69a6cda5b84fd4d1132d3f3bcb7065b1d5a5996e35ca560a546da9a9faa62231dafa525ca62c1aa4fb4b)))
(b 177
(b 194
(k 0x2dccf36d710b746a226e8da0cab75c552609df771776191a489b6255ae66d7c0faa936d72c2861ab48b255557399667a2b3b)
(k 0x4ab44ef0a951da2619a68e865a7cd7779f44fb748d0d5689de172c3039d367d4396e69b44cf3becf3b))
(k 0x3ed8cd34bd552a4046d56a6d17b99e5cc44c33752b0485cea94fe76485314765701)))))))⟩⟩,
⟨⟨(b 102
(b 194
(b 163
(b 111
(k 0x19c3e7920c7f2445d2244754e4588b43d124d28e40876bfa7a7ca4e222474652945a1e6514e3391636a022e95a65887cf4f33b252103274a61a8aa220be208ca810a76b8ca449e61f53)
(k 0x11129c1f612869051fc7729e22434a11dc41a0a7d72996b926c3f833a3465415168799621b1d1dcd543cfab7))
(b 175
(b 111
(k 0x9fa247729c83116588a66ba326a9b6244818e93455d12408da6aa3a8c9b7230895683bc051d55529354868c88b6dcec3ac322cad3434d9474e7219aa8c9b665)
(k 0x1295fa34c736cb906539ceb5cb74b11192e55a63962e5))
(b 157
(k 0x8d0773947f699beb9454972acd732cb10674da3a2ba1a26cf94050d6f99632c9b6bafc54e0e404894450f51509698b3c050973a2a2529d9aa8e90d530e54592e9b36e1ab5)
(k 0x43536bf2c4df29cb736ce70b1739967294f0142454cbf83a325c95a589b65393f26cc751cad6fa1311))))
(b 84
(b 111
(b 103
(k 0x54e3a82b4cdb364475254450d44da66c8ce3f996eb2a68ebdc2e4aa3c9164e91d658cef3)
(b 131
(k 0xf30f32387aeb1ee8e84375ac4939ca06508d0de673a6a7ba4675a0c3cd068e829c35651231ea6e89c05093cdd69b)
(k 0xbf1d23ce73acf30eb739368c9ee8893b20c5f1e5e70f1ce44a0a414f351d068889a8b)))
(k 0x13b878fa7584348979b9475c147f48c7d69a0253853bcc7f43415506538a2bacf33d4eed388996b9))
(b 74
(b 117
(k 0x34c56e0e91a3687a77190df3f94e69a6c13725699e29e89b86bacd521e444eb434f1162f73d67e464a73dc3ada66f9ee9ba9c743de3abb90aa09ab05)
(b 111
(k 0xf32447723c0531d47a2c48d063ad3679b4c8e9ee829d63de467982a6f93cc8d274ecf3bfa8ea7088d251d9d8cabd879a6d25464f727ea70f)
(k 0xbed388a0a879cec718e5890521e1167712465889ba8369942809aa1e683354eb1dcfa4144b3cd37484d553ae49b)))
(b 204
(b 34
(b 175
(k 0x31c8524c53a2ca31e65f8c6ad25cd513e5395a4491e27d7e6aa343b96e8e98e56bdc3cd6e4794e131a3b4d0129c196268b50d12b5)
(b 163
(k 0x29e1f113dccb222868fe4d9ee4ecf732c9b87adc445162a68ea8e9da5279879f250a4eb5)
(b 157
(k 0x6bc04972c4ad434b91254050d4d90a5c94e56962d339c2260e21e7922e028984dc061ab5)
(k 0x35d0d31d0136c54cee6981568f5353bdc1e54e569161371b5b92e55b7c3dd620ee53c04f1162f73d57e6d83cbdc8b1d56a73845b6d0d37c4db9cd713653bdd6f1d))))
(k 0x16e87224b923c09a895a98e479627bc3ccb079c45720eb88a256a658a3ad56e8b1066396a7983cd6a3d449ba47b4c2d5d694a227b9066a8433de0abf0c72b6224457e949d6658f33dd6e7d))
k0))))
(b 98
(b 111
(b 214
(b 54
(k 0x80b1414f8da72d97ba1aa73543d54e6297a569a7110a76d9ce879ca568f73d50d2c56f1d1563991256922f30939960286a0e2c9120830d39d1d3cd292de1eeb)
(b 84
(k 0x84a6539543d0d31e8e62aa626c95a710eb8091669a1e5396469883b4d0d75a22859ee3d4f726c85b654e41)
(k 0x3ac0e22109489468551d4a11c4520a4cd2084da2c411c9b4b714b6660e8594e69ac6a78e7434435d6859ee1f373809eb1d34cf34467e9b8c521ceb1e4b73361e59)))
(b 178
(b 204
(k 0x14ea1174290e47b9e67a949535292dca7809ce98a2269a1e59080d349a2c60a7b87bd1d4e81)
(k 0x13714e839f2b3964a1194b71748d1c4891272287287853b64fe53e526d0f737a0a94a1a3cc714150d8089bbcc9b10d9bb654e81))
(b 190
(k 0x869157b0e50f1ee8da6e4ba5244a1e14f3743e1a811ce8490f4a44a4da44d5e0a88a1b2b058536e5759f288836d8e589b239828447171d7b82ca9e9596e9bafe3937455244cd0eb3993681809133f)
(b 70
(k 0x5ed074dd3359d270759660e879125bcfc224de188da2dc721d7472dd292243943c8b2b)
(b 194
(k 0x4041cc91589ae6a913050ee36912eb08986a525bbcc202e79fa0e4357749dca7990136e8e759f31d)
(k 0xa3b1e8ec1c4350236a3b273e43ce8e2cc3c92a1a60d7343c2c4f26f2dca735c8b829e623698dcd9743da15fd4b50e3b3f))))))
(b 115
(b 181
(b 194
(k 0x1be80a8e4326c63bcd23)
(b 204
(k 0x8b879a42c8fa69d8443516539ee7996d4707d449ee202df6c9a6869e658a042dd16148fa75)
(k 0xda87d1d0d50d3346c18a6d93a8f6748c18b0f3481aa69b2c3c7d1d4b2a390125cd93c50d0fd3ebdcf34086cb7cf7474f32242c912c52dc8b53)))
(b 167
(b 204
(k 0x43c1d4faa3a1e53e4698c15070869a4b6a384d1f50225ceb1d0409f67226b3953602539a70b)
(k 0x1274753748c8da4679a3a9bc850f09ba1eb3966169192743d29474948d2b3c2d2336851d130b46d234747f216b125d033520262a5253889799a63a844964538e2299b4972c63b53))
(k 0x1a5e66d1e68aa166ca0284b2d0513f29de2949ce3a849ecee74a4f182b748688731c973e41a52ea696f0d2c50f8ea528a83e9b4f12c4972b4d910e3283ab66465b8fb0120248a46405b256cae0ae5)))
(b 112
(b 123
(k 0x42c23a8b3dce78790b111aac3ce541c8b5349d670c42e8ca14ef7075809171d1f5110b0bde1691b1eb9c3cb33f0f356916a9a46868fe4d9cf2b)
(k 0x9fbcd470ca9594e3ea16a9888c2d1d29c8d4accb3cc8a7b06f2293e3f95a9594eb1))
(b 109
(k 0xd229b1cad35c75841dd6d71c4e78e8c7829bc88885ab49f4a51d7b9ea80a2a86a0a63a9c3acc773a22d3)
(k 0x44512f7234a1538ca450c47126c09b3491311699e6809ce7a92e2567d25c812847111a3e8d2878a653887d1d0742d2322a255ac51b4cb)))))
(b 112
(b 90
(b 194
(k 0x14e7391e6bc0429d5a459366dc450910d8e9ae6a8cb050b573a2a8e9ae6fa0aeb0ca3ea527688a9b8ed0ad328fb0dafa1e1aa9fc348f5847b43d294dced9d909405291f68ef3)
(b 204
(k 0x3dce708b1e56af52b414f7f3f84a1f4793cc7fa1c348520a80a1a3c83ca7c9b22e1e1170d23c851fc733de3ac710d444f73acf34153b08ac63ea1623b0d22c7b2144da168e9ca78a0a88b1e1e59)
(k 0x42a785c9d471e45911da1a6e07986c75111eceb878fa21aa70a748887bdd5b11053c347ab99da618e645c2c10d568e63ce847a3d91620ea746cc72acf5a1c748b53)))
(b 82
(b 204
(k 0x18f0f0e51146d3b42cb9886b94f33d47f1424fbdccb898c52b04761ae53cd0b1fd3e5392611d72a7c9329c8523d8e1f)
(k 0x13b4fc3c0d37393d9d1d57d8f55c1ca9f0e61e229db5351c10f11799be739d69ba1f2b))
(k 0x10b7bc9c42e1e91a0e34ace5909b24c729d8ea2e853ac43dd6250a0a53b1c3f3f)))
(b 100
(b 204
(b 82
(k 0x4fae48d1d41560a3aaf4eb29c2f4ad25e0a629ea539d66bafc15b118d8c70bd8698e889ae79b94dd1fe562230d1ca56c15013d4eb3ccc389a16311b43ccdd5ca3a8598a22d3150cf14352b26d7a81)
(b 90
(k 0xdec730cab4044155a8094e14e912b61a98ad46c9866b85a986959b61abf)
(b 126
(k 0x1f9599479204492142f4a7408b11fcb550d138e9b244875224855f9343dd7e2f4bf728792b56a5d2025f95a4594e10173ac48b0f72fa9d0255)
(k 0x11d21a949d6789eabf18603e755e8149d46f8e50b5fa152b))))
(b 194
(k 0x5ac75053cd110535a97a8297e589e61e6732c4bd2fe526511d28c735a8e73ad864597e1cf1d3ccab3ad5a8d13e6391a17b1330d023f882c6c2bf21729726397e61c364e20a5f95a89b949b375f27d)
(b 214
(b 74
(k 0x1ee40c9cb91fcdd10d9394e49d0d5f9fa458fe8d)
(k 0x3288a110539fe0e1628e914f53ce4e7c9542225f0464e7d3f4628c314eb52a8c546d434a40ad9cc46de85c1cf302fad4bf2b4d92a88ec36872722a34dd))
(b 84
(k 0x4a57a42ced2344cb108550f1e85ac621b4b8ec1c7b89a24a36858a730d1a21abd428453683f57b293ec9c3f6028590a368fa2228b3c5431b494bf47d0729f46a429ee18c4f1f47)
(k 0x296450355741d7b)))))
(b 103
(k 0x1f5ee619973f41cf922c0bebd2a99642a0417cfa1ea5585a0e1a91238916919152b11d6597a889e25c9166d1532064e2ca0eb5a769f90d3ccf53dd2336912b5)
(k 0x88ae49b0b24d9124181ea6c3b4147720d024743ae1a79a6cda22ad4405025f8da79838a7cad0be369ca3ea0b3f8e822ab4b539cdf32e56bd)))))),
(b 158
(b 204
(b 137
(k 0x16790a2ab12bce52d45fc0cc72347d23a5797e2cd0153d5531d192b63690bbcf105fad54a5c97a0faa9234895992ad1)
(b 117
(b 161
(k 0x32446a5e64966968a52864a94c0c7d)
(k 0x11b40430e721533986a62304a91f4b930c8d80b8d03022ecf018da3a56aaa97a5668a6240d612d632ef07d8da56819a2469de3248d1f4d15689140cc934424582428fa68a7e1ae5))
(k 0x9f2d5136aa325cb8c8982cd3e5d1f4c728c8d72a4298ab4ef3c4648fa809a678827d92e56298615ab32949129c29562568fa80a62c968bdc21a78c0daa639464996a5c98acf)))
(b 168
(b 124
(k 0x5895a5c8c15fb8cc50bfa6a4686972e5344426624f9ce24a69554956898a91bdccf)
(k 0x3dd350bd7b97e9cc851d1315f99e5c9a30d056c75cb031ca34ce539e1298a02688868fae52357e081528b248ac47d2bc8d255036c99f2b))
(b 196
(b 174
(k 0x435aacf27d393454d454f71318a9eed9314b9157679a2b49ae252a8ad2cf535315fa72f10bab48bf23a77a56649329f254b9a685ab662ae5)
(k 0xef17e7e99e0a56a9326d3f5de4ad9d131727294a679ee689ce78ace33dde90b24396266c99e73a8a90a2b2b))
(k 0xb3bbcf75bd5f33c68952b399e90bf41254e5aabf34de21ab3155d1977a3b0344d2326267ace1b4689de61d9c73aa6360daa52a6468983f6129f48ccf39c5f9fa989ceef48592246b79cf094865747))))
(b 168
(b 151
(b 179
(k 0x1ca93b54b91766f96ad930c4f972619760af9ca0ca527e622bca52cc9127cc12d44f96a52a728d9fafc294d9589be5784c9be955c98614ab14a4b92cc52a5246a7d7edb)
(b 194
(b 119
(k 0x1090b594a929cafcb12e495)
(k 0x212ad2e4b524d31404df14a5c966db08b80a924b93e56972bf04fafd096a9ca2c9be98890b9c592fcb956d316caec254e556a026d9662628724cb5244bf2cdb21ced54c501394bf36d4ab1))
(b 189
(k 0x1090f76d9a680ac4bd30c84a3a9cab46489f8f97656a8692afc43dce4aa3a5f97ad9)
(k 0x27e12d54e5012e411a919c94a4fafd1537c272af5f84cd7e8ec05252b45f9165ccc42fd1a7294a4a9731f64cfcd9))))
(b 137
(b 114
(k 0x12b5c97ae54352137ce1474d54c515262a0a3a929a653a725051d2f64270ac24ac9321c851bdaae7)
(b 149
(k 0x17f4107773acd03204952bc8d43c2cda257af4d516a16b65234ee2d57a6a95f2b)
(k 0x15ac72e61a95103528aabdc3954a5997e9cc34d53692a0ba488dae5354bd2bcb3256567eac45a8a0a02e53b90a6d9ee8186dad4bf8e8265ceb32457ad1)))
(b 179
(b 153
(k 0x8b5ab6c122c95897a87a7259bdc27c7d6a98e31a22459063b97aad2e45893e70906244a111a81a7caf9f85ab248b25cb31f4d56d972bf)
(k 0x6353f476aea6b44cf4e46a9a252a728098ee70b12d4d12cd415e5ee94972db))
(b 102
(k 0x4ac411b65c99ee134420670afdca459a65c9dc1b72b4fd625da071d0bb739a2819b670b546da7268a5236ce14241a562d1485ce0f74adb673ad49f3447b916c73544ad8e37a06a2ab5cac9)
(b 123
(k 0x1a262bdd034ad21103345eedb051a357e5792a5d97212b4ab251d2c5032355ae5)
(b 109
(k 0x2e4bf244e91ca84b9cdb3f50133c47e0287a6288ac2a4a4284a529c881b952136e3a1ae85304bf264bb2b4d13f592f7)
(k 0x1f592f733cdf3540b35ebdda227cf7324cf2fdc269972729b616ae7013f315e9f5a2f71a298a3a649166db7c70b3c2636727ce17b9b6bf369ab29)))))))
(b 170
(b 159
(b 127
(k 0x1e26d434c7364146c95f9aa86a629ca42848af6ca34b115e639b295)
(k 0x1e34d31c1d281bc53e90a1a8cafd0137cd13644a65e252d53456e8f96f4a4e9345035f9be8691f6ccc44a5a2719aa2bc46a666692a939236515f39485b315))
(k 0x6da8a94c0cb138c4a612689b2a39be7198a23b27425675753951d216da3ef7109649525897619329224d99a8d35bd45224544bf93b1cd981bc52b))
(b 156
(b 159
(b 188
(k 0x1769f2b4b13448735428abb6a95a6f9c26b96a63a9411aa9464899f9762148d1f53f2a456e524fd4556de29793f1b63284a953ebf11a00fe79a2a95e2bf30cda2c92acf)
(k 0xe71295f9aa84cc4d12b54356d1533c4c4da2b69f454b12b4d75298e0d54faddce67bc409f94b84c798a7e67a2a13187afd092b4b145494b3cbd31de30306d45a32a6868ad4a57393e8a99f1b))
(b 174
(k 0x252e136d3959cd343c34e8a63a522b7194c5254bcb1273295f894d8409fa4a94b150d7ed531e1ef1)
(b 149
(k 0x425453457f4a48fc751304ac256252c3c27e6d5f9ae9385ca94b18797af106dca6aa89a7eb38c5a95673dd1d44e3608954b7caf254bb474b10896f9ce8ea963f01)
(k 0x47d7f0104fa3ed336de33505eaa5be989225f858c7cc72dde22474931d2f49d1b44d2959c2531d2263e8dcfdeed10a98fa1e9884c6a2adc3d671a287a026d98b1f7ba8721))))
(b 159
(b 180
(b 127
(b 161
(k 0x2c4bf31c3247d5f9465b92a639baa52bc1169f28d4a6381fd92a540c8b1657e6c95a8d)
(k 0x4ad4a4ac24325a67392a12babca61ad50a35996e5a95e146bf22cb3484792dd314354ae116657962449324098ed9))
(b 155
(k 0x19263a94c32b4df3942c63a2b66270a024c4a52c56ed10de3c51d584b129d4a4c9265e9a261b542a66249906708b7cc5619783faedaad9)
(b 99
(b 161
(k 0x2dcd3262c73842e7094a5614c4a95154a81a1a9f8dad52f44c55b6a926718fa938235c7611c71f08d3fa7e45877369123ea62d54254abf)
(k 0xa34c48fa6295ab669a2ab4a9235a12d52b45f94656b94df129989be5aa1211fadca4b5435093957ee1))
(b 85
(k 0x809e2d914a2526cafcd5345113963e5b9c20c5d85755265272a3ebf2528fb661a0858f9aa68a06bf78cfd0910d2f4e35b9be6395a0d352bc50d3443561b2931d7e0af8fa9abf28cad40cc7435b331)
(k 0x78adc2ee3e7885dc7cf158858c7cf1224b2d9)))))
(b 204
(k 0x78a2b3122abf96610abf64a3b190e14651dbfa6208d27dab8b2c4d1949b2b28b736428491bf96e5995ebf72c342fe1a6a844c658b1b2b297ea0ab209fd1afec30d94a2b2b)
(k 0x57c56cef13640da4fca6cea69cb0d17e9e9c284ad2a68d98a9cb2b070afe1a84aaaa182fe329fada560529625d2cde33d17fa8acf0d4ad9f27)))
(b 194
k0
(b 161
(b 174
(b 180
(k 0xb95fcf4162e57b96e6d84faf52f3257e6cd84cf0bf4c56648cd933d4916e46cc716262bf33e8606d5fac41746d5f99e98a942f48b41b66b6d5)
(b 192
(k 0x86d4456dca94a873927c5a67a2d33dc5a86a88c75deb7550d34f97e6385f98e58b252f2cc56d3e6b99ed5529b217b0d31ca53683561abf3049131cc53651b7f)
(k 0x24abf34c6caaac59a6b3272c5976c9052b563286a4a8adfc133295953daaa2a6668664852accd949561436ff2f)))
(b 179
(k 0x576c2bf35cd93448f8d55857f47d7e7bcfc294bfb09aa40a4e68a3e6ec8c5457e2c9024a98e6ea3ecf058c75a24f98ee723a7b9626c939679cedb)
(b 149
(k 0x2a57e8904fdbd5d7bac4849ee192bf254d53759ea5)
(k 0x1629f364c70d92dd6263b9c112ad31cbf4fa2a948a308b1fd4abf2f4b167b243dcfa4984fd748d2a48947d7e18e9f067c7ebac3846a7daabf454e75291f474c71ce5e95ad93dda33f))))
(b 174
(b 180
(k 0x18b6dcc56156cc536419ca5b098e6d82fefedb48d4d869b2e5)
(b 204
(k 0x21a98a7246531475b669a53513646d85d91b5509f428f257dfcad5f85fd3f0d5986395a5d234b356d92e5)
(k 0xa0d55390e56d8a8d35614e61a5699f7f0e55ed9d290ad72d6c21ae5bfa2667872d55b698a532f)))
(b 224
k0
(b 180
(b 179
(k 0x5a9acd127d4120d1f36521524584bf5453e5453f525064a9b2909c22d4b15e5214e5b6e5)
(b 204
(k 0x6b315214042b592e51ce8d96a52962a2b44e1364709b6889b268a9a529c71f)
(k 0x3949f4c45a880c6cb5cc5cea2a22d133cd91a2729b26da6239d014e48fb95134259267cd4345cead98a6d868b9ce39884ad6e3e679b3211b252a36679b61b799254bb8fab605949b270929662e1)))
(k 0x525931b385574b50d4e49ca8eaaa3e8082b57ed12ccdb5851f2d501385cb3f)))))))))))⟩,
⟨(b 94
(b 208
(b 135
(k 0xc32dc6d186548355ba5cad2e429aa926dd64f8265ee1b5699e5bac426c8132d5a549620ba355b8da67b1c26e3a3e84cb0719424815698e67972ed)
(b 123
(k 0x364b711d308f64f8429b13ecb28413ebb308f63a9425891d43d6ef733418d0f205054e51d5684e46a495b9928d0d1469362ca75174f52e5be6d99aa9)
(k 0x6c9ee9f2ec9b3acdb3143ddda4d84bb44ab2c4ed535d6c32e484962a29e28aa0a4b9e6759aa27db266ab43b4b12dd3e1eac32c4b726d565cb3c18576292c33052d2ed6544dea11ab2ab4b96c9eedf)))
(b 220
(b 167
(k 0xc7434c5264b1063ab5b6679b24f8cb2c5af1d1da5893e94a8a6c9aeef0c7689aec9)
(b 125
(k 0x13976c750d10d5699e5cbccc922ae308d6393e678ad9c9b2a2992ef0c7798b9768da58a1ad7)
(k 0x19e63aacf538cd5314d943435e1a61a027197295879c743d1d4990989858e61c06ae9b324ab9de6b936132d131ca4922adb5d5a186e33d4b73141f4ea46b1dbea9)))
(b 226
(b 228
(k 0x4f50d2c58667bacef2e4c705554aca9698adf046d45c6a296263ab4d90ad639ea6cc0c1c63db0cc754846b1d0d38d5a13eef58a1ef7)
(b 32
(k 0x25c11a9738d524c93e7a942c33045152ea89aead3646f9ea499ae4fae430db67a956779293ddae67ac40d29b5c9627b91a40d1d43cc94ad5a2b4df1d49126d52c7)
(k 0xbf8b4305de388ad2a972488c22feb12e47a810a9618fa609ee679b2752524b9c67a9b28d)))
(b 196
(b 218
(k 0x5da72f732c8d5fcc10cb34986468c25b9825fd6f5dc7431cf71a88d7187186ede36c3c349ee6091ac9)
(k 0x8d0c1d0984f709f81a7291124bb19248a0646933671494893230cb1779765bae20c36f5861f5744c326068e88e9df5d506529c86ba8b1d76ab227305212a2bbc686af1d1b431d5a6796f0f3b67b73))
(b 238
(b 216
(b 180
(k 0x1352faa4b133cad1f4b71c6639565b97636a1a6115b1a8da69)
(k 0x2930d4155b0c73a9f4434f52c47a8299e9913d304b72c6125d9ae638b131cd9829514f56527a76ac3418cbbc35d6e619c64d9b226ab76385cd05bf01))
(b 218
(k 0x71c14949c62b58e7ab246d3b45596e568b2c1cc94f863c168a9c8a8c65aeef0d7789d6aca9a4d95a4b5314f5c66f9ef0f)
(k 0x7bc15093d46d31c8d0d72361a5893d8299b390d760a925bc050307164a0266a2683a1e2530f35cf3364f5818405c77743c5bc1d1b63)))
(b 194
(k 0x1873d5bd654c6aea49c683bacd931d4d10da6ade8ebb515)
(b 222
(k 0x16155d3125280d056f0b0b5e524b4c7719be6c9eb492aeb091a649c6b7cf435ce67b881cc54977a7b4d)
(b 218
(k 0x1beeb35c3d6ca61a8a6b9da1af49516fe6f06dbdeca990ea408d2092b706c8146a9a4f53538cf141f321b263d44ed516fe2c532ef1eea69e231dc67a8dac9)
(k 0x20aef27a849da81a0a35cc73b4ef38e02b3dcd4d44cc9)))))))))
(b 118
(b 226
(k 0xbf4ac7797e6b871649b28d2742fdc64885a3893a3e85fb8cdf25cab3aaa4162d738dd65e93e629aa8d8b92ac976f847716d727d0546cab354c5569b281)
(b 208
(b 84
(k 0x75b5d0514c9f314136d7759b24fca4759d2469deab)
(b 104
(k 0x3aadceb31427dc63d03eb0d3e5d9ae75876b5c455f9fc4f976668ea0ded73bcbd5fca4228eaab)
(k 0x4faddde2fcab649b26f8da8d05fb8ca2308719464b95a513e9b2209564e85197ee33d4b12acd938aec75)))
(b 232
(b 194
(k 0x16ef331437d566bbace30bf769e74d)
(b 124
(k 0x84d350d3d442706b9a87291436b95aeb)
(k 0xfa55aa48d0eb6a9b2bb1295d9523e96ed71ae6faaf011629496e46886b8cd75d822b5d0d38d52bf05bb553e558a32eca95f8bf2add61d6b127cab2b458adc2a49f22ca5aeef)))
(b 194
k0
(b 238
(b 124
(k 0x1aebb2fcab27c714a43d0d7348de3d9266d8f74fa44719ae8d)
(b 114
(k 0x1297195236afc3496e7a95a6cbbd6f069468e64096f0f4047d)
(k 0x569623bd3e9113a4f8fa469b4ab1d4b705fac4da268ea5b82b5564fbbd3946c0d0f2026b8fa81858b5dde87a04228da1e8751b61e2627513ead9b4715f82449f1fd7e4512439204faa9)))
(k 0x40c2074d4157e912747d2dc34a525baec5f97611b4356d22c9))))))
(b 82
(b 104
(b 226
(k 0xad2fcdf27c3de8f1b0c37b9de56972759be4f98a7b0726d9ae1fd295fa364f9be971724f9ae659b627a752345d03961ca5015fb8c5f9861daca28cbf32cbe0eadf36d8ac7)
(b 193
(b 220
(k 0x3d93e5fb0cf73ccc72f4585ee8dac6b986dafcf146e92d7)
(b 208
(k 0x2c24eb5cc70b9a196e75b3ac5cb4719d62fdae5cd241d66b82f537309c9d57e758bbafdaef7)
(k 0x2354358cb1a7c6a9929cb5d01022c6ece98a72b9a863aa0a86afd0f17e17f494c53db1a26c5ac2b986dc74efa1a8b77)))
(b 182
(k 0x4f61e80aef5706b8d59280d7c31cf56f9aa6d9ee6897e6b9d747)
(b 83
(b 208
(k 0x38d3ebb23427d066b98a5b91a63a9a828d74157f7711b4c8f46f9866a96e5e9727190f2fd8e75)
(k 0x8a9931c7532563236ef09f7198f0f14d76a6abf08d689b663a0a474c92e5054f9ae4353d5fddc3dda2639760c37692ed131d1a18cc92e50d4f90d3b4c76b86bbb50d46d7f5f))
(k 0x2fdc6ad354ef4547523cf32e4c195f4750d219e6a1a8ed718679996779c66b9729f17e2fa0ac70ef31ce38daee0f6d12b48d14971afcf51476197e5ca7c5bb1f063d)))))
(b 114
(k 0xad71afca31295192e6f9d65c86aa7ceb264fe56cb513089bcd06869ea57d0151dd6186d74b4c794a6c6d8bf51dc66b9a2106a32b49b2dd8e8686ba8f774be52f7)
(b 124
(k 0x7197a5c95b2d0e356972cb17e25ce356a52f704a57e2adddeea1050bdd7e619366584fb8c7b31d5a5ca444a5c665a3a4ba0a639ee1223386d428d)
(k 0x7b97256836d5af732cc52e5324f8252a128c8af71fccb5f91a5bd9cb58febb840a653648861b8cc73151a03d0fab4b96588d5dc693456f2b))))
(b 114
(b 70
(b 193
(k 0x61bacd74bc23a9badd7ccebdd654b50350c3ae8e778b9a1a061ee8d40d1d4f6c6c5993771861aebf234efa49b22a4bf2348f2929b968d726cd981836afdef83)
(b 182
(k 0x55cf762c38d524cd1cf54bd5f)
(b 83
(k 0x324a94acb74bc9d05bc3c45415524ee0c26cbfa4a565bab75f11a26ceb2fd525b87a3893b47)
(k 0x1368b23c9711e6198e4b83617a349d0c38e9c62dd8e18ea960d03569e615a990b746a5c8f31cdb2e49d34858972990bf71a6cb7364c72747b81))))
(b 46
(b 238
(k 0x7ba52a325238a8e80a6c6c8e25683fb8cf335d294da64ab2dc0fe9920536568ba5b8719aebf3bcdf2b4e263aa42f86cab4a3354992ad0635cc727cad4d89b27cad3bcab25d6e8d)
(k 0x10134d7d03103bb8a637ce335cbd3fa64b72ac2fd7a299025b956a9))
k0))
(b 90
(b 226
(k 0x314bf4c95650cac31d7e5692e8d9b26bc0c758f525cc738cf727c7198e2aa857e62b242b4ca059921c6a10c7629426546d7ea9)
(b 238
(k 0x15662c0c18e1abbc96a7a92a0a63a8cf75fb246d2041be719aebf41992638488e662a0cdf2b4ca47aa4318ca45a7276a3615ba3afc8b3b4910c777a1e1ae868bce35f8d51b5489ab7)
(k 0x11b64afcad59c813dcb70ad2dd1b97c0c57d2262850e52c90c3ad8a63b55f51c7328d9ea1094b5cdf4194262aa57e2a4911a4814bccf56867ddc17ed5946b6afac694872a959d034bd6e65)))
(b 112
k0
(b 124
k0
(b 174
k0
(b 104
(b 98
(k 0x6399431d36204651755b6b1b529)
(b 226
(k 0x6b98e569165597e498bf3acea1f1625097475a1a7ba0a05aad4a4eb37c1d72b4d97e488f6de65)
(k 0x5f932458d7559224184d9226d2ac5dc18d41225d5692e479e62fd8e136c31476bab4c71e871ac6a1b0d7725cc7949be65)))
(k 0x13e6d114810aa0f9025ac6d95a642b48aa1077ac4c7404c52acadb382c43e408d36b196569d)))))))))),
(b 167
(b 182
(b 114
(b 141
(k 0x27c9b1fcb523c3d9a2147a5c852d524f54555d6c96a4da9c63a7a68aa21a35158a2a529caad04fd4f23c593f9d9eb1f0b1bbad627f3b5aea297a3f0d)
(k 0x7fa42d935c48676e50a768962699ae949cb15123435ca4349b30cf52f5c227f553a4b54547d5acf562ce113f9d92a3cc7c276a79fc35b29f))
(b 146
(k 0x26e8ab94bf30d35324cf12ae11a30d192709866898a5a8af9a3212fcc9aa84ab955a4ecd1254f516e4ab961b3f)
(b 82
(b 204
(b 202
(k 0x32cd7454d9394434ed5499210d5797d8672b6c545b62bb0d6ca3e435ca8ca7c365b61b6ad2863652853d461ad1)
(k 0x50b44152c53470e272aadb579c5d1c36e1a65a42b9992619c35f1a21219edcce52baa965aaa544e58689ec34d930ce1afa3e0c56db0c7ab84bf464e5364a511b4fb468f4b))
(k 0x5ea44af14e56a1e8da1ac30db4561e22aaf554ad53ce955d1f0f567c369695052ee31565a1a87a3e52c9094a68aaa56d1ca5c351f6daa42fe726d9a27aa5262a2ac9))
(b 186
(k 0x1470a59d8eaadaa45906da96d6adb24cd06da267634599384c9529223a99b3f)
(k 0x990db6188aa650f58a54912cc70a2a908d143521315b648aa45f9426296a5696e488639bcd94a9213854a0e54fc34d1255673f)))))
(b 180
(b 202
(b 155
(k 0x151485cab1444c52629fa6ac5aaa8f992db031593319baa6a89b2484ad2545f5fd155953d62d552929092a9fcc51f58b442a58a5999a6492a53826db27b2f576528ef454db39562e1)
(b 141
(b 188
(k 0x18f0a9869769adbd6958d73169b0aeb533173f)
(b 111
(k 0x40aecc94fca9224263519faaa23c9b86ab68d)
(k 0x56b0c5f54ce12422fa7f3127a24c34a489b3446b314b190ade62cd186aa7610d1aa97e6798a6194e8c84adbc9b395396589ce2c0dec74d8b7514fd5b35)))
(b 127
(k 0x11a59204852cd0d2c42d53eae9e29ca2a23f5d709873f09f65878a95352d57e58966c9139659366296295)
(b 99
(k 0xb198b44ef38cbf06d53a424854747e7e8a8bed9314574d18fa428abc45e562868be9898a18b319a89fbc551505312ee3e14ac92ed3f1b56ae51758aab656cd157551b0a7ee1)
(k 0x4d4bfc84b556d3f262659ca788ce628789b2ef1e2e14e63f15)))))
(b 218
(b 112
(k 0x77b041a29f9fb422c986708c3384d1548a9384591e4548b273b46a68d06ca8dde688365df53344b291814ec2b14a852b84d136cff4c5529d2c20f2d94fa7e98a465f88d17cb56d858bbcdb385cebb)
(b 121
(k 0x54d024f8b261aba6492a9fa434f09d639c26ca3669161909c224365324c72c4c3a99b327)
(b 103
(k 0xf113e8c99e052bc6a69f455b288bbcc336c17de2162bb2753f6db44e70d94e9a2529e25fb8521)
(k 0xa511b54d624db44c35745ad626c99ea9bbc51d62222cab1cef1a2c5a735338cd218e9b33c2f9a273892b130ce3938345cab134ccf32d4a95))))
(b 186
(b 112
(k 0x235a261d458d5952f4f523162275a277986a8d4d4728e13ae548531a787d5454748f16a9)
(k 0x3459d064dadcb4f54c2968e889969c9a213ad1384c96da9c3467eb5992348a4b6d314843867268b969ec5))
(b 214
(b 114
(k 0x11f5ac395ce8aa227883953655275276da5427e90a7db2709a21a2e13c62a484e1739732756b1f4a8a7a9ca8e8a8fb8b6da9cc5a9a918f13862ab9829d3ad926dce1629503d37a3462cde9d1f5b6b7)
(k 0x69cfd730cf36d4e6296e68a7f47534a696e5a94a73b9433e429f9ce0db5bd94e7344b5315ca62ce7536a29d))
(k 0xb762c47e7eb78db3c50d4c4e5a7ad626ce5344a5147a49b24e5c2889e286a9c36e8e869cab7c5aecc5062b958e31da270a1add)))))
(b 186
(b 204
(k 0x16b068d560286a46b5d3d2957c13ad130e03734ec27e2ab4a0216edb405296b90d5fe2c589ea8085f16226b94a52fcf53bebe6c873c04db3654e0fac92c652324a96286bb241f5ca65c34ef36676ed)
(k 0x14f91ba43ed1d5b13474876c3515afa46d0891c35a1a7aaead921a3aa52f072cee62a698a8a99ead8cfa3b2436d155e468cc46dc34ef2b69f53))
(b 188
(k 0x22a2fb334d1156c9e24f9a2a711173a548aa1a68c8d291c23ea7e0facf4bd233452936e1b4b027d8b154e5c29a87797f114567f3b)
(b 190
(k 0x11562c9d51cd154d6b2429bb167f8d98aaec4067e24f7f53d3b314c3072cf64e9f97e53c3696404f112786afccf35cc530dbaed)
(k 0x3c4a956cdd27c54cec2c69672a7688bbcc317e394526bf3f5dc7a97ecf058d249bafa22dba591a1e265cfcd7485112a43692a9fb6e770d))))))
(b 165
(b 182
(b 204
(b 82
(b 146
(k 0x27d8a53afcd131ca526c952dc6286ac649b0575b95ec54f9a2c3)
(k 0x1871f394193572de8eb98cb62d734449b396bf1b09eaa54e5ba2a62a5a888b772888cf51539531afa3e1865bb2cc5345113968f4b))
(k 0x57c0eabf194b130cafcc89a5b8b731ccb34cb1294d14ab74b356c26861a7d113652abb))
(k 0x2626db7d155c447cfa6eb0c4aa36cf14711526eaa18f314dd15659cb4b3e9155d8549768ad1dbaadc8427da65d8b59892a2edb667a3f0d))
(b 186
(k 0x1f61aa3a42a95ac3ead6a3b24e125229cffb58be6296ecca5e29f6562cdd395572dd2f86a2a88a8f3f10d68a86b9a5a60a2353)
(k 0x3bc77a121b6c154c27daa53936729f61b4b073d4d3350d3f869dedd21aa18446a7712ed3fa597ebb94a4ea5262c7d6b)))
(b 171
(b 158
(b 194
(k 0xc30d95f99e61a3230db669a2c790db8d9b272a46ad1de97a9e91aeea3cc43254a4a9526182555e54932c326cc1295b614ae536d13365232553ecb)
(k 0x36cc332490c8c0c389cfdaa789cadd2355b3bc15347d0abe9784c5cb2f33d1551d9291865916c9152db394c53642628f6c9aa65bbe7f1b))
(b 156
(k 0xe14ac7ca95ad0f44c456264c447ca7339aa61b851938cf191aec70a2a1c27d8f855d1f445b2bb04eb657a5296e6198ae19199f2b)
(k 0x2953315b5296e4c43656a384d908d78b554b5b4cd3e0f19492b5b46d9eef454db48d13)))
(b 173
(b 156
(b 186
(b 204
(k 0x46b32b72cd1151c7d54c528fa13a958fa1f246d621ab9d96a6a90d7709be5f96e61b0444d5252ae73b)
(k 0x131a7a4e2936b2947dafaa42a5b6a3858a7454abf31436d72b0988b35f958da3e84b6aae725adb4545a6925a98296ae731a7d4d3b))
(b 194
(k 0x1213856b1868696adb4552739c1cedfa9a9ab1aaea3a629f811b3f9daecc530db71f)
(k 0x10d295ce29adf295b625b6b89aec0fb3f6da428aa4e1b4e71f515294b1254a2a2abb17e6196a469b24d9626892b3f8fcec9d)))
(b 158
(b 192
(k 0x91a768a9b6739872146c2de46a99094fcf13958b54e770d1869f8b730cd76da2b2b)
(k 0xa3aa637214d51537553054b6d9673a632b4345fe42899bab1aa699b16b596a4685897ee336e56618234a9ae96a58992bf09dc34c9719b6a5366373f))
k0))
(k 0x1626aa7e76ef36d0d0a2c363e9dc8ccf0a3bbd3b93bb447e46a180cb6a97aef5569aa2a7c27a79589cae7594db28e9e902b2b3e770f)))))⟩⟩⟩,
⟨⟨⟨(b 212
(b 62
(b 186
(k 0x204df60b9d1d33c304b5415be679668e95e569feef1ae2849d304b3569260b346b9d9e1868d6f846acced304a95fbec579362ae8d26dbe4e854d66e120440ad6a9a34c324d9ef5)
(b 146
(k 0x3acbf3048507595a6fb04a14097e4a4e34e8ed46d0c2c4952fcb250aae1d701324cf252679bf0f40c8ca29be9091a4d97e234759565899e81284bf7d8e337c8d2fdf353)
(b 158
k0
(b 114
(b 190
(k 0xdf3941c709c59628abc4cc9c6af8e643da33fc38e027fd8f16eb)
(b 214
(k 0x45506879729fbac0e39096a46b9dd65fa1a8a85fc35bef936c35ce3759ca778499e4712350d5f854b8ce76fbec3e4ef2d4e3759a64a50129cf91f257c7c40ad5bef5)
(k 0x39ddf0508d1a982f95ac38dd684a3a6fbec0b28d6f9ca58ad617edf4fd1d5ad36f5)))
(b 98
(k 0x1ae5896a569a26998a7a85ec04f53edbf5310d47c5abd4f1a9b3d091f6589a6629ea6896a8e8c52d5be3bcd70fb3d6a6af2341c30d79a0a7fad59f6b)
(k 0x27eb505ad961e7c9ca5fa5b531ca948f90eb7399ef3394ef4c4f109561beea67b05a97eafa99664354367992f5))))))
(b 52
(b 98
(b 127
(k 0x13562438f63a8da39114b317487a7c072ef3d6d6588da22aa654df2b548c14e77a7d964d98e2c5ba21f53134ff46d6a91a045a962369f616b534ac6d46d1f77a46af)
(b 190
(k 0x11587aedb21014daf5be53bc44056a6b94e689be569a6eb)
(b 169
(k 0x1d6ef26cbd31c316a68d95a5d9badf153579765697a59a36d9)
(k 0x7ab6469a0a7c9ea6397a7995a54cdd6fa1254d3e8d880dac17a77b6603533acc48d95a329be7c9d6202df38cb132ce1394ef3d413ee37c9de72a1e78b66a715))))
(b 114
(b 84
(b 97
(k 0x7595aff4351d39429c8b73a9a98be47f8a637992808e672a3afb0e664a02538db8e9fef10738f6a6f5)
(k 0x1e4a9374f14343fd6a96891a2cf16e9eadf0ab0f5f626f097fa3a7cab4a98da77a02788f1549ea7d9fe4287ad9))
(b 86
(k 0x788d46c868c3c7337c9b788a71ccb126dd7233d4f9)
(b 80
(k 0xa727c3aea69193f1f3d50f1264f8ff56b9439db27795a7f9ea6fa46b5)
(k 0x1d68f3fc45a6c3d20cf51064f9165383e63f533ecff0ff73b17233c536073bed5e87d4cff52c2fcf1c5a566994e80c8d526d2569196671))))
(k 0x25c6d204f1404ed3e5ba7504ac6a2148cda2ea96a909b46d0937d2352cda26abc1e2bf2be468502d55e509d49a1263917357c6d1f5ec7555c2bc9b4b3690ab3)))
(b 137
(b 186
(k 0xb32745d1e471204ed3ec205ce7db0523)
(b 194
(k 0x2a44d8354094ebb27c4d174779f67ca74b32843bdfe8fa02ab9da11f73aecaf2cdf295)
(k 0x15f013ec815ec608e23290a3c88510f55c9f789ff9910f78a023c8e38b91aec3d5155d93e369b6918255a69f36ce730473accef7f86d7cd2ced)))
(b 117
(k 0xb5a34c10f50d67e769f23b4752a47160a7d2b182959da8db6c650c1b5846a84c16e9ea1a9da194a92cca1958c11522ca34af24c711e636fb038df675305ba95838e12851e4fb3ad768d9db23)
(b 147
(b 186
(k 0x325b6f53ece70da779f6c1)
(b 194
(k 0x1f6d7408e23caec1354e6399262854b25f68d2469d1a2579b65698e629c67d82bcceeb3e46d4d9652bcc555d5295)
(k 0xf9274fb3d43e54e60aec285f687982dd09d809f6aba1e1c7013ed0f6ec8c86878a6cab384c536dfe0c54acfdea779f34b)))
(b 157
(b 190
(k 0x19b2b1625a9a662a742053a54a1edd0db4d9620e6ff539a6bb)
(b 194
(k 0x12b932c4c90ff65964e30878096615f1f2a52a9b87f8b2973b50d2b51ae7136599425482a5ceff3e52adb08d61962599de718469766f2ccef4555afb)
(k 0x30c9d609427a9625993f164db2b4d35dd0c29d2a6d966569a68684a9266d739df4b)))
(b 107
(k 0x7fd2ced4ad1b0ed7c962e71e6db08d6093a508ca5992a5dac695bec39cca509664e83b6364ea0465235821e8abbb4f358d4b38c9d4a89d3fcfb3b64709)
(k 0x79d2cbd2d4c338d4d46c61becd3176b4a96499a6619ba8d836b05525eb9c374bb738bb7893b23))))))))
(b 62
(b 170
(b 94
(k 0x1aabb37cf90b93650332d1fa9abd0f1de569d67199e6fc1d57)
(b 98
(k 0x6cc55072b4cf1de7595a8398a5e88faedbe5a857bbd9f53)
(k 0xa901aa8e8147ca9cc8d91b25a95a96a9253879a5aeb37d368147ca9a9aeccf5aca105495a5fb8ed617650b7c5a95a4d9426597ee34a47ab3cc9a99da8d)))
(b 158
k0
(b 114
(b 137
(b 94
(k 0x5894e3ccfcef39c25aa799a027f8ef81a0429cef699c6759fe6d883bc5097397240df6af)
(b 190
(k 0x26e3e7db9d0108558838a74a95e95a2071553a0ef1)
(k 0xf24e97a4d964711013d54e1f6e7080b7de27a8b57fe653635083bbc9d39d627d9fe4587db8cff2d4f52e5365499434ca92f6027f9f64d8ef2a4bd3ec39dfe9b202a74081cf37409653f3fd3ac1)))
(b 147
(k 0x41d231d68389b2a4932f5e277e2c1730141d365a9de549fe799b6e314e5592a4d84dc04eb4c4952ad8641d7e7d816b334da049314e951e572f5)
(b 157
(k 0x10139c6d34d6b0d77896a79a2a4058677e2c0d173d4e02968fe8a9e2569726dac42fdf62e4e72d6026d840a6caf2d60e8ab8c102d3839074fca7254a973a3ef5)
(k 0x3c4d73ccb52f4c307fca5ae7ab9c1b6f158871a6e79995232acc1254fb849fead09b4d5094b51d7884a7170315f07778719a6517a9febf))))
(b 98
(b 226
(k 0xb11ce6095a628be578fb7190139d0738cef58bac41d8a5eb7c1eb077792a1025ac1cf958b3c7d8ba409a25a8e73ecff4055ed9)
(b 137
(k 0x152c1194b533c7116a84a1e779ea2f483808af7d9fe59101579d673a1e7f9f723)
(k 0x6bac4e326ead3ccef21cf50ad39d293d9967a9a62d5c6136e7454ef38d62eb16a91873b14f62d5c62d5eadf057c1cfba99e270878ac646cf)))
(k 0xef3ac254b2df26c4ab3ca71e67fa02739f6a39cb371425a94e59861aacc967867a0ea15f8a2f50b561926459be53992599360a978964a141d7ee3)))))
(b 98
(b 127
(k 0x10239174116452c9365a8f238832ddf073ed0353036ad5f26395e4f9ff23)
(b 147
(k 0x7daa49b38c4d96a549949f41c2ece25796a2567e82d022a4b53d4fb26cb283d4c09baed7a9b789f25a9d723)
(k 0x34d625a8ca56c255309b8e4b2388af08b2ca0e77a2ab52b4ca409153ecad34c2a69296a3ee708165c1ea63fcaf2c4739fe71a0eb52b53791bacc7)))
(b 114
(b 190
(k 0x3fdd6a91e4425e2253493fdd64f9b41bf574dde22037f47dd685)
(k 0x852b55302d9321c0d794e2d1d81a127f9317a9fa0427126ce57dafc788949b4f53f55206b433f52b408f242b7c40716a187ed4c653d726428152fda99b48f2cc855ac811e4b2eb))
(k 0x1522fca13b4baa58f25790a59b3448e5637c9b48d4b214bf5799e2bcfb33d4b599426d))))),
(b 220
(b 158
(b 104
(b 204
(k 0x9f39486a629298a7fa0abf36c9b0ef35ccb5f95a629ce6dc742fd5a779964798a5eb646ba4e8a9ea579a2529026dc4c9bb26b3a2662b0e6db2eb58c52fcc739c4197e3db5cef364a336f16f7)
(k 0x40e74d72fd473dc39295571ee3ab3a3f94a5fba431cbf30d292985fc34fe6b95a31cf735e2727))
(b 124
(k 0x15a5d3744955c688e468942811a46ba7e45942598394d2f7344cf3555aa5)
(b 204
(k 0x284c32bcc511686aae73a6cad0bf295ae77b74b31424f936116a12bc4758e813455ae506215a8133cd727d5e4497261b2c2f4c35084fa84915f84f8c5666299662cc32fcc527d5ef7)
(k 0x40a848916469234b30cb409164fa5e3dc811a4293769e9babc6658b57a26938cf20420462ad39d4a5085795a45205232b))))
(b 182
(b 153
(k 0x913dd7a4b9ae5c9661a2a12055b3f264a50bf869ae529fe8a8a4c15254753f434d7454d12455b2b15a629fe35d15204f72bd7a24b47404f74742b58a5fcfd8ea9)
(k 0x31d365fb24a52bccb5ec2fe0a17edf3fd0d31d868aaa451d1d2bcb359515404819f8b2dc50115a22996618bf474a552284d1314db0ad4b9262fb5ce164bdd2b))
(b 156
(b 104
(k 0x98ae4c72b4bf4351132c5c94a6b97f010e7639be809de6b86fc357f650a7b153a6b95a5997e272bd314b32ff16f7)
(k 0x8d2b4b9294b30df2bc9b236ce1c45995cb45794aa9a7e9896617ea52ccaf95c442bd9e6397a8093a9895a86b2c0c5c5abc93409a2469324f8da5297e4fd66f7))
(b 84
(k 0x4ebdccb2e47b88eb1ce7414ff729dead1ca7b99ea503155ae58e9b26784e58a2faf63be2deeaf)
(b 204
(k 0x27ca52bcef234cb08b6395e6598a5c9ae59936a2b9427cc31b542349121b4ad528b24a4a54e5ab57966f7)
(k 0x19e6c9ee212bd3dcc327ccf36abc1b55e17af72b64e59987530ef0e4a5c58d26f8569de5e966e5939872b))))))
(b 208
(b 121
(b 167
(k 0x5695e452a43aa04a149c5095e408675e4cb54c4c08aa1324519f91a3685ea74c14089f21e7549c4fa048d30d520aa813748f2a55f8b)
(k 0x3d63a929cac7074902af2a5b2e7454c31151137fa04c73252772986689d26c840c24e9474d149dcead040b9d5e4c93e4e9666eb3c549d2a1a3230e2695a0edf))
(b 175
(b 104
(k 0x89c3c8137c3d3dc9d59da92b5270f7898a4a2caabdce139f164eacf3f)
(b 167
(k 0x13a40ace57af4c103c9926728eaabf30c38d7e729ae409a273ac2ad)
(k 0x6ccfc81256b3cb51332444cc75f95e5e889d2481344c9354e756b943255a5c94a57b7451a3a56a7e409b26f8ad474df52a4ec1)))
(b 193
(b 167
(k 0x814e8dabd2ce9fafcc12ccc92a4c315e6498635d526894f44ca959d8b4f8dacb)
(k 0x2f596e933d4349c1732d74b7d09212c5a9e9395227ebf2ccb92a5b24fcb349ce92059eed2126f94b0706ebd59240a567298f13))
(b 211
(b 182
(k 0x7b88a5083e40cfc14a499a2ad7b9eac90835689f93e833b5967aa86a9)
(b 167
(k 0x1370c94c95e549034f3850749c2f502ac942548db8b15562dda83acf3f)
(k 0x719cead02a5dacb30d7e1029fbb50756c74e1065bfcad49426eaac339dda70a0f090bf4c9666095e52853d5ac72e4c1295021d50f54b642757a5ca0e56986a1952df)))
(b 229
(b 85
(k 0x1dead27cbd30cd71b2e731c3669ea2a4f25454574a932dc68ac4c17b1174a0e89b7c277160a95f9d477af596b3982598c5cfcc92942957ea91b68139d5af7)
(k 0x1ef132cce9274a12041d552519428393abd092b253e6da56102e9324a91ea0ead))
(k 0xef49d2539c11a3d76a0f0931c80a3283b7c152bf7198e6fc4c2fd4a2055e619928989aa7f1354966f7))))))
(b 196
(b 193
(k 0x3434f46693674744fc972f4e7475db315557b54c2cf27325da3bcbf3256b5ed39474b3a7bdc32c9153d553970eb3adebdae72b0abbdd966ea56c3af713)
(b 158
(b 124
(k 0x1ff4d3bc2b5aa65c7435eaf133145f906829866384192665d35ae62bdccf)
(k 0x9c97e6c87babcb267d3c314a15fc9c86b56cbaae89889dc4c5416e614a9cc4cf749c912cf06b5cfc4558152460e4d6ba7ace346ae9fadf2b))
(k 0x2e6c90c59fb06aac4d6b54d3749d4f5bc15af789a6eaaa9eb38aac4d6782a561bef539d8b510f7bdacea997b3a58ab7a0b15)))
(b 214
(b 193
(k 0x30f49a2a4e969ef67155b29ce65a5a17b552fcb37bd3ca7a570f1ce17fab7b98617ef74053930e4f07)
(k 0x2fdca74a9e56c9d9d55c1397bc9d35364df8390753cd94c43ddca74a2b27b8a0c989d2cea1e7b896b64f743e9e0bfc1b95152e4c393d349389ca4e98b95157b986679bec5))
(b 238
(b 204
(b 182
(k 0x3dd3e691d557144391ee18a22b2aae80a94dd11481045ce5da22d394d5ca6aabc910d7414c5205da41a1e434ad494e335dcaa9)
(b 167
(k 0x1372b50d4c49d5542f53a5297e369662ce9abb5375499327080cdeb262a0a273514069a2a331554c54de6a4c567526538b)
(b 192
(k 0x50ccd1b4690c4b30e49d2343955a8118a405374c5254357e40aa4c9)
(k 0x31729060a02a5344e9a2aaa87b64549ceb2ae6ab9badf3942caed575dea2a4a9aaa26b9ce3b58a43cdf2fcc74045f94663bbe5331))))
(b 200
(k 0x29b0fce9ee8088189dec629da368b36703d87a2617e76dbce2b387b97f8b525392ccf51caef37d0649d1337d8aa933a38d0f35e125358b7b9223898a1c7578999e6fa4ec9)
(k 0x10d9a8418eb8b98a32898226a998ab2e5a1c3ce959c2749f0b3289326d09f60a048db3822ba55744d6b4e44047b675bc755499327)))
(b 193
(b 204
(k 0x95a92ed33cc59d2df0d976d3d2541c274e730ccba4a9e92c7435dd27797a7f9ce6f8779cf49639cb3149c53d3a52ae614b735f9660594eaf4a513176afcb3c5986f7)
(k 0x98b9e570f0cf3ddd28e97e3645f85f7b8725cba4c354d3cc944c62da144d5264c9d07))
(b 175
(k 0xa99c9d2f744d2b152d0a572741ced0d9769be46886afcad37d82086d455b1d7285fdbc47567a7886c75392cca930f17510bd4ec05ef3f)
(b 121
(k 0x1b29bbb42b662152ed6cb1d270d99f952e730c4ae5acf1cedf0a7b966eb79daab8bcc756f5967eb3a4ef7)
(b 211
(k 0x256bf05fa797af707bc1e7eabacf5144c12e6cafdde739c61838b2a5be6194f2ccc37ba270125615a5f996c92a4409531359e6e4758b53c9bacef74367eed)
(k 0x1016cbbd1335ce737d2527e9b91ef70a9938f7a799276aae71))))))))))⟩,
⟨(b 170
(b 159
(b 127
(k 0x11578a8cd52bccb464ad0e26c96e5f9aa789861b55e56a34b113e57909589b295)
(b 183
(k 0x18ea32c44353e48b545bb2c2c8da669621658249d2a28e9f334af4e4b14cd0d57c5ac3d2725576d9)
(k 0x267091769397ea6893b54b147cbf849be9f4041ab293661e86a321b30d3a4df47cf14f9222fc912b4df34cbd1aa298d294a1a6f8d94aa7e1331)))
(b 179
(b 168
(b 141
(k 0x1024fb04992bc4ad3e5795a8d12b5693e57a622c32b4e5728099295)
(k 0x556129f2020b541d36126fae4cb4a42bd2a5fb3c1bd5a5899621ebb255016cc546489f46972668b12e52a5784fb6501454d737c6fafd7731))
(k 0x324959cbb40a96ad35157682a6564a932ed2edb7270b54c5b684a7b0f))
(b 194
(b 177
(k 0x4fae4fa46be433d7e1225ba7c992fd7212ae937c7495b5d4b5b6c322a3f93626cad165b65fb262b427d363f95a69ae4bf7caecaa9825b99e132b9454cf404d34a922b1)
(k 0x2e51f36c4fa5a9c85db6c6ca7c9174c64233274a99e9487ca347f19a5dac5b315))
(b 199
(k 0x2c4bf405193dccf32d310255f30932d1956962469ee234f73c57ec914743e122c46a97ea8a523f9166cc24f14f84198495404f15c85cc24b72c5191064f9e2d94062abb)
(k 0x35ccf56bc5192fc3555a6d9525c9621aaf1234db2ecb9172952c53f09)))))
(b 168
(b 179
(b 99
(b 117
(k 0x4b2cc26696489826fa627d2d4dd29a909ca989bebb24e729b66fa628d2566e97641852188822ecf24887297c83368690bc6d8de4bb94faa5)
(b 141
(k 0xb907d6f9b24a86c974dfaaacca507d5996a5cb242e5bf0f0df5994a49cb3304ba1be952cca52b4c130cfa182ad2d51b2b)
(b 133
(k 0x26d214c4a52e4b545419e9a98887d34b9554fb0909b5995e5ab3c0da9b599625785f254a734d2b0deaa9c576d9)
(k 0x172599a6b119e90972f122c20e625a97a5c962e51212f4d35d8a8a34e548566539725a92b264950e2a5acd3134d62d9))))
(b 110
(k 0x5ab6cb9053936836c872ab5aa26cdf5c809bbecc672832946f5faec2e506809aa6b9ca11a4db3cb9365136da540d2bf36a2a2e94b4557636ce52fd4ab1)
(b 114
(k 0x1cabf484b134cb537d2b30c26d5a6190e589ae2e94a6f96b3125658a1e90a03150ad29c58ad49b6cb9c49d361369929db252893a6ca55f9beb9)
(b 94
(k 0xaf1096d9ca5295ead334d929c0bacd95932b11b66b99a578e5524af334d73ea660e530cfe99334bab9)
(k 0xd507d57982489725ab6ca726c3e95e42922bf034a6491368ba36cdd2fc87a562457e6d52ac414e8d5f92e6f99e5e9723e95a1226f214e508d459ca338fe4b8fa90b6d4ac9)))))
(b 124
(b 177
(b 194
(k 0x1f4bf2ec28e62a52c4952442c54a3e9725d92a59a2c4a9325d97e4992252986ad)
(b 209
(k 0xb152a7cc314aad2d4b92fc9547c27d825897e5692a5c8a5a1c9d1317e5c9866d86ad54db14d152547f44cb94f9ce7d0915f946bd)
(k 0x1e3254048b14a46d0c2f4e6459865c95b311225994a47cf124d274f892a627d2955b21)))
(k 0x4843c63eaea5a9a9964c51f4d49572bdd3d50d2b39d1311332cf694859b3d312c5e3150a56d96259a928985aae48d3c5be28cbb2e4913047d11fa4a4648a957f01))
(b 114
(b 173
(k 0x6cc545251678845afcdf26cd93c67e6185ecd4d331cb537cc398a0c5357e9f9be598df2cd6795ae4e7)
(b 177
(k 0x1554fc4d2518b91a2af117e89ae419eaa5e95a589164198b87a273104ab653e4d95a5fa4641c845be4a12aad22c7d1e5552c4d35c833d3d8b695675dd6f9881268bb8b65cf2b)
(k 0x2fe26e513e5f9066aa27214a5254ac9890f0ad73a632b3c5b315)))
(b 119
(k 0x98a26db0b94fdbe5893f1f52b5fc04d539c5c97e1727d4c9620faaf90955405312c5214a8cd28ca89723f91669a7c9b2f4b50956f9b63699a4696a5ea64bf2c65709)
(b 194
(k 0x2559e484cd27db259c541b44d529824ac041c46d599222695533c7f27d2d39c83528265b237dd4b3166379b29f33d2b09)
(k 0x17ea52542952a87902489744d26434e628aa3e39cf727c9532c4f92b3187891294b3256026d))))))
(b 167
(b 179
(b 180
(k 0x27ebf535390cf5f9092fd3f4c53f5148d3d1769184fec284ae2bf1b5234f9964ab945e632a0a7246458a633949ea29e84bad4c9254cb49dcadb)
(k 0xbf09cb6e7e64c6d0913257ccf4a49f4fd7e53c9c4fd7e67a42649769193d4bd3f47c3967f39325b713))
(b 189
(b 180
(k 0x39e62b12b51f2f4cf2b632cdbb0a7a849ca27e619524aa0cdb8f8b1365cf75058afcdf419b6b3131729623c97e6555b425e2739b211ac92a46d0a541cfc72a563e9f)
(k 0xed424cf4fd27254b3464bb3242fe8e27f7105da9ce56da13473255a8083eaa4b125596152b3264c92563f13))
(b 124
(k 0x11b4251913958997133c4db49d1f11f9ca025f88fafc9f788aeafd392d5ca20cbf32c2b2464fb966b0f)
(k 0xdbced1d3f405231b21312eafdca5995a73a728ca0227d19364e56dc3c056ce51f9fc3c9929d496d8bf1ec9b465355260294889afe12c3))))
(b 173
(b 156
(k 0x4c692bf57ce72f448827f1363a62a6a965673ac48da265c936256db6f846cd53f334b95fb0c5f96e23e8f34cdf4ae6217e5a94a84c6d2216ad98abbc4fe628aa42c5a1ebb)
(b 158
(k 0x84bbd470529867d14ac92c57f3f39c4857e4d89fc854a619b24ac8d152dc9b99295a1a0faa930c913249510d90992a59fc4cc58ce9f8c365aaa789157786daa53f2351539cb986a6727)
(k 0x5faa4b12ec48e666fa9a5c9668ac3437c932d4a55f849acdb28c8234b35fa4c5bad4a92548111e639a6a5061ad4f15fb7e6227ed9164b38abbcdb39d13)))
(k 0x30677a2b674853751cc92ba8f9ceb2a8e7299e04c51f52b54d34fd34bf2f42959259b3dde5c8a8b54b12e4bf4cc4a97652c8c58b9c2359299b3e1b0f))))),
(b 175
(b 107
(b 153
(k 0x23c83494890bf28cee1e8fb5524e63a1e8d9ae91a4a69125a39de938d5869da29b2735cc72c4a351e567f)
(b 129
(k 0xc6a11a4912046703bc45e6739aa75ad40f39fa24e63eaa412378cfc695894e7991189a36f7)
(k 0xa78cafc679da28dae869be5fbacc713f76a92869ced506acb68a3787ba773f31d0d9394551c53daea2cfe46f1)))
(b 111
(b 89
(k 0xa3aa50112b79c452349d3d21aaab944453b4a55b60e7e9ea363959960d3b4fe4f19)
(b 179
(k 0x4edb73f48cff1919c10e4e2be95a76a1c9d0f3fb941578ccad1b48d136da027a8938c45d245aa5b25c10ca941912469023a94e4f91e36d2ed1)
(k 0x3d689cc7f24a49dce6a9de49c93c8c8d63d3b8c87334d3b354ef2ad0c7ba32739aa6992e779273dcd316c9728c3bda6639277390da331101728405a69ecfd1336d293cda267)))
(b 109
(b 83
(k 0x6dc64e5524d33bc673dc8d9ce02b63c9dcaa4a529c9d6779ab0d15b9685cddf8350c4d5df3b4364e0db4950ced4d646f1)
(b 104
(k 0x10f448aa0b70d3c4db3b06715512434e734cdb2344c50c674348ca2dae789de73839a3c8922d8e65)
(k 0x1a65529c6d4348719c8b33ca3051b44db98a1a8c90f49de2f711e4f8e733a866b8f151895c6516e5)))
(b 117
(b 185
(k 0x39472a56c1ab6cca4613f4359d2b9d9ef2753c4f8e65391e51891a769593f0d1ee9dbc4fe4ecdf0db3bb1c9f23d173f)
(k 0x5146a1ef14c5493948b03be53879d9161e27754886b1dca27c8f7b90c869ee0d53fc8c63c9ce578a526f9bc3dde2459ca948f119c9739467a2e1adb))
(k 0xef196d9ca45b1cd33ac4349f3f946d50f74b94e7291ed1)))))
(b 157
(b 180
(b 214
(k 0x3cef30126a949ca96c3439cd33ce0256dcd190cb8c9e273d6c698194ee3e912f347444a36ca78856a1af3454f1494be49d0c15a5abce9280a1a235132b)
(k 0x4fc26ce59ad0d2949d5b25a98a4e9aae6ad886ae729475253cd1956e7e4352d4951d2347328d31486876b0df34cf380ab65685abce2678a87474ac0554dc06e665ab6a195a8c825ea34355e1b3b))
(b 192
(b 179
(k 0x5fb3cd11549b394d32a4cb0d37295265ab48d0abe2ea6c1ad69d895b94eea18a925ccb454418fee54ee9a4c4d33951ab5)
(k 0x44d96f3464e70cf8ca4a8e9ce276a9c45a6f9068bcd6a5f854eab1d4652b5753d4b4a316af36b8b569a2701))
(b 168
(k 0x11126a76cfd1d485574a4cb15ad596a1be6999f19456a6cccac929ce808df4b62232e2a116d32c4ad8e97f3b)
(b 182
(k 0x80e651d3d4a92228085aa6e1a8e95b5f1e67a83ea6e1b8312e3f95251833b4c972a4a355c98916549956a908f33fd5a1494dabad73cd3f3d59747)
(k 0x35e52a2c0525485191115a9965f9363ea5a548b54755757e770d034d3701888a32d4d31fcff33cad4961290a2b47)))))
(b 163
(b 103
(k 0x45a45a26dad4f72b50f26c268da4c95acb)
(b 193
(k 0x26ce512b98a1a65a7e4353117d0136e4e77a1eb5)
(k 0xf786c9d09028e62b5a3c4d153e44b82dc346b25c67344a332d0f5a839b444ae224ad275a996d556887b950d095ce5b672913988e633a0221ee565a127aad41cad532e3298a2684ab4bf4d)))
(b 181
(b 103
(b 190
(k 0x6707a3384a39a041aaad1e836129a49108b6f9ee739aa3fc736d95468845955b66a996232b151de26d)
(b 202
(k 0x14578a4a8cab673a1b271e30f2326dcad433b41be5b4d5e26da4a86a86f9)
(b 214
(k 0x1e91a510e441162879f28da56690b9bdeca879f29ea4a8cafea3a7ea19541eeb539cdb9397e8c9f222e1e39e566d)
(k 0x1ce7ba27274952b434f943d1b080a27274aebe78a1ac7a961ef2746d2ba3a867ca1e4d))))
(b 85
(b 202
(k 0x28c6d31c8b154869ee678fe69a32b132c6f86fbc50d7ba7a92a02729debf04dcc6027ba8650c6d4fe1a65ad437de221a32ad)
(b 190
(k 0x21b45021dc5aef74644db9c2fe0286b7c435be929cea6996679eedb)
(k 0x80c9cdb4354b3e5191ca9fa8f2b50d0f28eada86af8afc06566528e9595a1b6bf2b64e7ca1e8d9f44c67e1a7313c4ad0e55c52936d01c5c352b1b6b3ae695ab6e793a8624af150d8b4a61f53)))
(b 202
(b 58
(k 0x3954386c9d0f3e4893b55b21a21ae537cf17ca8e87a36959433b57e77067be5e28690f739b68c8db4c55b3b5eeb1)
(k 0x1eeb533c35d623bd0d1a2f73c70e6f8f137eb61630d33e321eeb531d016d85ac94cf35c50a125abdd363b))
(k 0x21ab52b4872243f95a55b3c779ae4b9ac2fe4ea39b68d9461466dd1d0d3e56a879dcada363de2695ac437cf74d92e338869ceb535c4d588650ed533d45d1f44d2259f29))))
(b 103
(k 0x559cc671ecd53449b0db3d56a8b50c405be589aa7ac341fcb658bc4ad0f1869b67a91a7ba02cb)
(b 202
(k 0x12b434db37cf12e695962abc04ef3dc3c4e5a1869ac4b54acd7354cb809ee8aab7271ca8cae673962369e217eb70f07d869aa7b9ce1e29b2c4cb356e66d8f743eb61b70d32d0939656f9)
(b 193
(k 0x3940cedf4d9ca779aa0fa9b3dd9ebf27e1b68f19519134d5524efb58aba4ef93dd1b43ea6b510fb5a020bf0d43d01a9a36b1)
(b 211
(k 0x36e1a68ad4a32acef0e67a97e6d9969b3c4ad097869ce78996d521a95a1e8da028987bb950139cdb91ac43f96a5685ac9d1343ccb6a895a37ab07f86a2680dad624d)
(k 0x36e4e6ac34ff1314d962869966ac0509)))))))))⟩⟩,
⟨⟨(b 208
(b 112
(b 94
(b 180
(k 0x1730af6b9be4fa5cd10f75dac4475ae77846b447514dee152ab2bc5cc928d2e5bec7)
(b 108
(k 0x7a9552b4547515d6c9be638bdc1e722f7077aa2a1b0abb0cd931cd75fe3a4e60e95a2b53)
(k 0x15739345154246ea7c4e65ed70755082ec1b2f1889f1752b3085dc743465b2b27d1323af510d5d9d0494695308eaeea75727d2b69cd75ee5ee9)))
(b 114
(k 0x6f5791643d52299ea65042711840d78ed4c424f8a21ef531cc551749f879e4748424bc639c70f2486cc3cdf344c727cf5288e28d030dea5137d3983a5e898eb344d9879d27d)
(k 0x2c4475ea8d9be7d44515284791c4e9084c10345465793e8d944fa0536f95f8704f944d177927571b24f9c656916e946cad0f1d41bf83468ca2e8fa898639c632a523ea344fa366f8c5639d61ea9)))
(b 182
(b 94
(k 0x4a50955c31def391ae7998e6f9452a44cac4af2edef0f136679e6639b2186a94e52f6fa2af5)
(b 114
(k 0x3de5217f3937c93719b263a2a28a517a99488871ce5577ba1e759527d)
(k 0x1eb7728592879f475ad61e830dc6f50f575b7cf335cbd31cea4e52931d155142e5bea29ee63c3c9cc6c31d36172812bdbe75bd4faa9)))
(b 82
(b 232
(k 0xf54c9034511d5d8f7409a24ca227acb4b7a0e8e9053bd2995c246c932a2c54e9)
(b 176
(k 0x31c7b8f73ad9d4145bdef2928aecbd2e4893049d28418ef74a97a60972758eb3dcd75da047b9d66f9ba7aa228ea369592d5ecdd5151bce892b8c554b4c53acdd1ee96ca6c6af)
(b 78
(k 0x182810eb7198eb5a86a902f68b676ca3a6f9531b0f7578f7549ae8e99e5f83dd8e409d66ca62af18a6f98e5fa62948d737dd6a987e2d2f)
(b 50
(b 242
(k 0x3dd530f1093dd3e7592a81304512fc2058e36cc3549366b9925f9ea60a341de636c9ae759be18e8130c6d18663aa462a5295879ea2a481474d94ae36af)
(k 0x2fcd937c2a58a94b1c17eef4c86cbbd5e548f54b5bf1b))
(k 0x2bc8137d8b324f7020d02c72e52a3ac814a5764493a1125d23475a0552152450df4f9264a91e312344092a4698436b165d91e5157c3d2f)))))
(k 0x30f2f46557444e90bfb7af6a9cb5150da6697632875ca52d4c4aa19eb131cdf4aab602aa050fa9a74cd24a7ba52bb4b431e3a94a4a1eec737d5e5ca560f634ad1b))))
(b 196
(b 112
(b 180
(k 0x1f49556c40c949764fdcd1a3aab62638313d639c611d81e1e537356d7f4a8d423b29b99ee6faa211ad931c973dc37d2e63a56ba1943dcd25d9d6955887ba4cc74a49f1eed14ed4d1b)
(b 194
(k 0x46d3926c3bda28d95ecb272c14444c70e8daf6b9ba44a6e676c0c31d0d414b15e46aa98989de953047da8903515da4ea3757)
(b 159
(k 0xa29d2abab69560d6705593e6b97646a5295b9c0caf64d7b2629086ab04b137498aa3573a63a0eaed304bb375512c48d81d4c1b2bd964ed3eab71b)
(b 117
(k 0x9c9a5572eea6a89f4b159d1b40c75)
(b 187
(k 0x31cd12341b3b49f35ce9b9a540c29557807c426ea543d06b9843d4a9d4912343d5b26f9a26b9f70e12aaf2ac7531c8d2eeaf53)
(k 0xe35797661a549d33c8d10da99ae688c761cf3544d75ed294a8a35d9f503))))))
(b 182
(k 0x5dd32c91394c8f740cf3abab6bd99238cc72e4ab2c61e952bcbb)
(b 180
k0
(b 232
(b 96
(b 82
(k 0x86a22799ee94d147ba1a8ecb5051517baae94c8477a7a64a5709)
(k 0x84cad03324486564699225a889ee355d8ad2ed2981868ac4e33d4bb40cd933cdf103aaae52a6917681ad61d6c333cef35cb95ed2a55))
(b 72
(k 0xf53eaed0307d4aa06a8a86adc7430521bd8ada7b575ed2a1f57654606ef5fc1e77990a132b0f7aeaf67795d84b26424cf7aa5a252c125606c9)
(k 0x2541868d5088a3c93a5ddbc4aa562560684aa21df7b23b0323484cac27d5a60838deabf46b26de911040f59ec74a12252a5f848bb6565dd5c058a548aef2fc6d48976e9)))
(k 0x1533d63a869d2b3a23455eca8ad6b9a52d3af6adc852b02fea6ef94aa295c6c2bcc1324a1468df15657c74a13252b03)))))
(b 180
(b 214
(b 112
(b 98
(k 0x9f6cbbcc738cd7344569c6679a2eb27a3aaaef71524aa6a3a916df)
(b 90
(k 0x3acf71b27198e4fd74df0c36f9b2639c65b2531b)
(k 0x3f87a4f8aabb2a4719d4af0c23bce331cf7349be18f5d3a82c6feaf27c7a1de63ac4d55da551b2521b29f35cbf344c7ae9be2bcbb344a92da367d)))
(b 82
(k 0x18af30e94752a4eb3cbf3bc306525793a62b649598a9ea9a25ab9315572bcc33052adf27a96b169ca2af70e35f95a869ee6f972679864ebad1b)
(k 0x679be9a89eab63a95a529536417f5d1b4b12a8ef3dc954744b5ae719eeeb5d8eb3dd7f55ca92b43669a759a47b9d6b095a83a7a6f9553b63)))
(k 0xa0a37572229ea728ca369aa274362d2958c37de675ade12975a5441cfa4e9e64a9bf63959eeada3612aeb4a6276b))
(b 182
k0
(b 176
(k 0x15394bdc5dd769c85dbad5340e3a0c1bbc74536ef2d46d0377d0c27acb848a2a72cb779be96a072b)
(b 194
(k 0x1be8d58d6b12a34ac64c54d58c713acb1665225d93ac782bc7a951c44764286a356f57424b19152bc35d72b197a5d965573e861a34bb254652743e8c335d1a579964e9656f5f)
(k 0x177774745fa8620c3a91ab7a9a1254c32cf75797e27d535b972202df3bcb735d527dafc6d63))))))),
(b 82
(b 153
(b 107
(b 220
(k 0x2ae84a42a534441525638ed435a29b9e67f9273f1054958e24b3f86a6f270d5316c26da5f15)
(k 0xe3bba949762d0d3b4d51fe38906c7ad68ea1a97852a0c49e7ac73fc9327d1571dc428ebb32dc66ba3a8aa1aeb050a5d8e4be2ac51619ea9286a9ea28ed515614fd15978ed38cc749e8f05))
(k 0x71ae44e61a479274fa52658debf354d12525d8f31370d415455ca3a75966d7071afd169499624f5f4161a8aaf4c50955c95e5da4a3c882a2d7e68996263292e445c144c5723caae5787a54a554ac7))
(b 125
(b 208
(k 0x4aa8aa50f352c24d1081c9aaf21071b1d2152cfc4855a7596e2895f15063a54a5799d65f96f27)
(k 0xffb9a94d149c33db6229c657d4d595296b82af8d97bfd27988e2ed1a2434e3514c793a1e5b95e978d706bae6eeafdcc4fdfe90cc4af52bcd15))
(b 146
(b 179
(k 0x55cbf4fd5f2bcbd)
(b 197
(k 0x3d97ecf2f49f0bba9aafbb5295c96ed730c7ca8eafb7cd1)
(k 0x38d4a6ba2d810f3b9a8e3cb7d1534430dc68a9be5797a629ae688eb3b437dff4741573550ff4b8d151dda8a9e6a2a0a3e4934e4a5455c6ad)))
(b 181
(k 0xaba632f4fd733154d1c59963c1e6c7939fe6fd7c3fde6909be63a7e71a4f47)
(b 104
(b 216
(k 0x10d415312626b9be82d7c535e69fa0b7704f9064e9f91747)
(k 0x1ff3f0df9fa4e9ca2d0f0ffa39e6a29b263ab487a7293882cfeeea783ae2b3f0d776a1b27af8a5056baf266298e812627197f2722c991613cd5a459da98cfe8f65))
(k 0xad1c4f909fab5d693d1ced1e671a12a2a733105db7ca579aa294852a2c710f4611e68e868f32b4c331cbf2f4c533cd93466357))))))
(b 114
(b 94
(k 0xafbcceb0e33398e18e61124b145a6e2bf1186a6c57c9779a1a758c5b9471719ba6a9621ca61204e31c66ead0135023cdcde627ef31e5ba07922d8e8e91e3f9fe7993e531376b9c69972a94d9)
(b 190
(k 0x524b1364a5434f918e869d61c679204611c4c756838eae409340ce8b6390520d5a549954ae5)
(b 226
(k 0x116811a46c98e7102f5cabf4c843ca299569b24d061a6c36569028195e26ee55499479041c348b3fc8172a623ac9b4c5032a422dae1528b6388f2655ae5328f2a5)
(k 0xa3a6ead1a4bf364eb2dc4d8719864b86d32578e5051aba7e93d1d525b8f265))))
(b 94
(b 146
(k 0xb730ceb3450d38c093989a4814db5c3cd564993ecf04c46a675c95e86b7c689e6729c66b95e1ca6f264812bd4757ddaad1e63cce527d96689be568102671ea64548921a8d26fa2d72a5)
(b 66
(b 125
(k 0x8a9feeb1e6cf3949338c9f31c339723f848a2d8e4793e4b99ea536411e75d1cdeb70b1348e239522879124083d4bd7343d5757d32ad)
(b 153
(k 0x4d50563a2d72a5132589373b58a52a1a106a118458906889b68b63ab4b3)
(k 0x18ee325c31cc6ad37cd7052cc65e6198e76aee589b25b8db18cd931c7f1c55b034342dde6619be879325298e1ae6fae5166c8ab294cd35c9943d5aa9)))
(b 125
(k 0x6915a22a2a63aac31e7a8138ccf3641ca811a55a99206af1153fd5a729c65b962478b12dc812bc916382bd163799c99205aea5)
(k 0x12ef331c7f35cdf06931ee613db9bced66c852b5c99bbc0d0d02fb1d724881432737916c72bca52655a599d6e5))))
(b 102
(b 58
(k 0x79ab4df33cd75ccb10ad4c5e658a0a3fc0d0d15a5f9624091e146b1018d7d0644a2c9119d2963b94568d6102b92b5066791e5b838d8e8323ca3add164544c92245b5c7f33d62cb)
(b 190
k0
(b 70
(k 0x38dcab9414e1344a9105459d60ad3bb8c50952c772afc659ae94a0a4188317d8e67ac4b708b5b882ab4f33fcdf4c4799fe6fa0a8b5c872b8ceb2c57edd)
(k 0x9fddc911d68894757dca6ea7e8187f5b9525d2044c502349965f8e515763a1e939db05534eb0b194b2cbb6b))))
(k 0x116e55ac812244589ba0527b591287aa41c6bf728939c503286d6086af4e372afc6faac829fe799c6679be9935caf26acd2337465)))))⟩,
⟨(b 170
(b 78
(b 117
(k 0x38c7722cc12ac1a8fa60a7cd126c0d4493e8a210aa503)
(b 99
(k 0xf17187c30cd97a91f1d434435567da32789b247bbcb9)
(k 0x79b446892a31cc23e8f71d0b971861d5d312e5a28a96b011a26f871bd4f3638ab67972274ab7da2c31d525599e518952acf649a9a5a8d131d4d5acd52ac55b3d1a8aa42ef)))
(b 90
(b 92
(k 0x9f1746a619823b8aa22c53328347d)
(b 169
(k 0x7d0c1a2e8e3e944a1065d85de5f9169ea0295e4c9501c6bfd49ae7794435c18ef3b4f537ccf38ee68da56b1884357064aace344fa3d)
(k 0x6b94ca126c3d274ab2b40856a638928b254355e6789df151aa0ef6a8f42138877b54f12fc9208b71cc5291f47f0f4a29f0ad778fa5f89727d86092214592acf)))
(b 82
(k 0xd72ec3eca2619522e976bf028b0d7e439a23d8bf21d15175522fd77930f417ee33d4161e9ae6297268a7c91)
(k 0x2ffa9199d4828d1ccabb0843913461174122a95586a9227f4f9725d983077b553e559725d30892459da952849d))))
(b 158
(b 146
(k 0x719e69f39ceb394c72fcef1deb9aa64a90b0303e962e33ccef98a2a4a83151aa9255cf01)
(b 186
(k 0x1eacc5498e5f93e24c7b08b28afc2a4ea3f99e9f7d9f5030c735602728e73bccf30d1d32d317a9c627cc334427cd11a89a3eb9c1a2ad98a0292bbdf68d)
(k 0xd119e819de86a2a80862c05ce8d48c3448a269824a8344ab80b9d153bce333c9f039e9e491372621a9f2acc730ccb1e8689c522fb46cac75)))
(b 165
(b 186
(k 0x1868d1f44747da1ace5993a8ac9531068b9d7337d1a6098e1cac74e967010f64f96609b8ea74b37297e272e5404bf1f4b333d1b0d)
(b 114
(k 0x404359fdcd7f59d3352c5106aa34bf54c51ccd0d130f6469e25f93e405ce7584753e3d4047b2fe1b8b)
(k 0x2d67e4899e4fd4c5d09f4c69aaaa86a7a029f9ce2cae75cd4359d4f0e59f9ce67c36a621aa1845631f5475fd732cca28d44c114e7c59114351d226869ca5154cfa26d2c35)))
(b 169
(b 186
(k 0x3bee659a862cd1d2fcab4fe1ae508b639ae5583d1547530463a74b377c0438966288c22a88a268ba0c7a2b949f4b47f444fa18b95d1d294742ad5261c051ae7)
(b 153
k0
(b 194
(k 0x174bb063b16a9184c12e8922688a95145532cc174f65d93e9d17e488a21e9761525d144cb639f4a99ae7797e7986ba9ef3145538681fd8ae735cbf32d8e2fdc68d)
(k 0x64d230e79ca3b4313d4357e89a8e8e9de1be9b4449fc0d238084dcc5012354348dcf8b))))
(b 163
(b 179
(b 242
(k 0x35c355bb433bce52cc9d06dca63a77d2ca49e24fe02ab89fd56724753972cec235566b9a211ad526e732b)
(k 0x6a9744fa765dd0d832cd5f53d1302ee6522bf8fb2b1d41f6765d91a14bd49f4bba184fdfe5651))
(k 0x9597462e068d1f49d2ec2d6dd81ca44c5ce89a4a8c9e2659368e86dcecb94c4e78093ac707d22d3e5d9de08d9d8a2a93169faee02e3))
(b 161
(b 146
(k 0x13d4b51d454e72c5094144fb162891aa997648d7f0d087a997e999624a88d2547d4fb8c33f1a45877a7cb933e0a8ea2a8688519c91235152e602c7)
(b 202
(k 0xe710a2eb644d1f48d54cc5846d0c8582aa62ec8580b1c4249f3e8bb2a49f4690ae307d23716c185d24485b39769f821d663d244952eeff0d)
(k 0x1cb5341440d8e82a9a7399e86a3427e06b590563a2a99962949c61b3034cd0d12388a064688d73c0716bb)))
(b 159
(b 173
(k 0x46a1b8b27423775b984e9148d1771686abe910c5d0636819ba5da5612b2b46d86428bf40c6f98e5ec6c8f4ad2238c9d13a4797aaf9671b3acc438e7695a37151ca8d91a6e96a70a525591b6aa22e7)
(k 0x55f16b9cc44585467f7f59e1ab9cec1cb3f8693e6eae6aa99ea3a2b1b06cd5dce99a9a28f1962cd998a2b2b058b76628da3303))
(k 0x9d5ab8c8ac74bb1761228d274755ac344c656719badf13a316b546a22235ba3ea464c4b12748d28b0d38e56e7)))))))),
⟨(b 158
(b 137
(b 174
(k 0x26a94912348a96e89852a54ef2dd9398cbcf9)
(k 0x484de5fb054a66932548cd5a95e30439e5ea1a958b44c175824c92a5999aad72ac40a5b5e2e7e5b92214a3ee1d4559e5eef11e5e9de8aa4617a58b94b573a62d1))
(b 153
(k 0xb7aee81a447d4bd4753d2339c1aaf94fa4673a95151ae56c24116c752a8e9f877295238684aacab956d47334b31f51502ed5d2a54cfd5b13)
(k 0x25e8ecc4b72b5595154753d0911d4be06a796284a22cf069a956229298972a52dd396a852ae4f92451530e1244d014445496a88cc491c257ee30b12e61290a02889a2e7)))
(b 182
k0
(b 168
(b 232
(b 153
(b 137
(k 0x9d254a12048d104162e75d8bd4e95e4091a6391e4a9a42924d329025092a46850ad49531cba1cebb2d4a1254b93ba942f4b14ea0646a446395a6a92e479465997e1bc813857a719b67d)
(b 177
(k 0x70a94ad39ce3)
(b 187
(k 0x4fc34d12c4bb10d5f9c6a09462ec9524562ad0c92c56a569465d81ddb64d1f57e4a822d2b0748c589924aa447d11f47b6d8ea5)
(k 0x29452a1a8d2c43d2644d2cc3293a4c9225991a6496f3e8b0b1cb138d2aad))))
(b 174
k0
(b 151
(k 0x434ad484c32c50127294a925c9625dafc36c8d30e3e5a92a5d84aab4dd1fd63090da4e92a2948d1f576d9)
(b 111
(k 0x8698edf11a329a25db64b1424709b68493e7f972639a2a5)
(k 0x15ad912931dbe67a42848e12c49334527104a12cc951455d9a266a425995e639f429cd55da35b21fe770ff6c9b6849fcaf4848d52c7c344b9315be84962dd)))))
(b 190
(k 0x9d7292298a3a84e2c6c9766f9a26d9c25f86cd14db38582818c5d14abb171d3250950d6b59dcaa5)
(b 102
(k 0x27d7e489a2e52e4e736c70b7c2c4ee6397e5d91a0b15a95ae53052d52507a08b16a85a9b6b116a72aecbf235c681b645889110dbfade33c1dca6f85ab95ce1cab1254d12fd036dc74cf)
(b 192
(k 0xbb3648d11a162953348d1f4c11455a2349d39cb92b49531cbd6cb942fe026d85fb05ca90986e3)
(k 0xb162d5aa7ade73b94db21a71b7c344fa4698213ab562cd12c5221223eb94c139c5aa342347d73972bba7a064ab64cf)))))
(b 159
(b 176
(b 137
(b 188
(k 0x38dbd761fd6f1a55e589425addc1956aaf85de8abf2ecfa4a982a5)
(b 118
(k 0x34aecb52b65fc9c4f716ada8e28b8b5055a86a5e28f2f98a86a5)
(k 0xad51cbf2954308d5b962c597e5796b98a872d4345b94a568af2de62a1b1686ad452af25d8fa127b58fb77a192a16359868a2d8521474a295f414bd5ae5)))
(b 153
(k 0x504bf62c5257e9e9ce86a9463a3a5a97a294434346d2cc913055b5f92b27)
(k 0x355392c4e104be22b5cc5275657e17e67a8a52d65c29c827d4b3149daa8b18e8e97e222df5ae4e5a8a2afd1d528c75150d4456ed1)))
(b 208
k0
(b 220
k0
(b 180
(k 0x1b2e728a2f69ed5d7356e62b73940bf0d6c93e9386aca501395ce14f94b859e14ad5101384bf2d56f2949c39d6ed10b57395281b66636b)
(b 196
(k 0x11b29394d945411b31949a272a2a84a441b33f86a3e8493e8a9caa5030f3f98ca4d186a2a2630d6ca12b7)
(b 192
(k 0x4369a41b94d9464cf1316ca12ad8366cb3f295cb77)
(k 0x6cc54cf27cbf0c798a2aa1a9aa500bb31949b30d5b8d92828eca55b34565262d5528a53651516e33cd93551d528da262cf28cd1364953551b29bb9cb3f)))))))
(k 0x37d071315ba9e8395a8faee90b651b33d09))))),
(b 179
(b 200
(b 202
(k 0x3c5554051d)
(b 167
(k 0x14ed10b153b644db6d290b5dc66a9ca9abf)
(k 0x78c74d93fc8327cbdbd43d63a6ca0289ad45696a58a524c8fa5485ac04f52fcf10d72d69b393fd3614d6a9a6a7acebdad689bd4ca9524d97ef13fd4f492e22936b5655554daa676532d)))
(b 212
(k 0x3c4f54cc9f06d4fa673b4e427da6689b694a72f740440562b89a6a08ad26cb56aa761b3393560a9487abdc6a9a67abc4ff39d4f49)
(b 204
(b 236
(k 0x41a14651e47d2a4291349d2dc0a26d3ccd54ef522c48527502a7)
(k 0x2a68d26c6d136852742667aa9c834ed0528882afcf527654b4c8109ba4c050a5ed834ecda4ed9ca6952d0829c9b289f70699a3b13))
(b 192
(b 224
(k 0x9d83fa9c8f26c8328aa64e9544d86f9854e58932136831ea789aaa72c4a25ba1414ef569a024d8fe0f5889e2a7416aa6d)
(k 0x19d54da961d834cd3b1397ba661aa9236836d55491558ea92855649f9ddfc9d))
(k 0x42b4c6faa62a771216fecbccd1d05fa16eea9b0f0748d13)))))
(b 199
(b 137
(b 103
(k 0x11183a32aaa6edf49493a426fa5a7aaaa9ba2ae713f3c9ea9c86927cf54dd3a83bdc20f296fa669c9ea8a83491461204a924e4ef1)
(k 0x9f10a18d3a3495638902276ab2a4b5458fa2fd3ebd1054584fbdd152d5a680ac41ff47459ee13794bfe029b045c44f16f89f4e5ee8a9ce445053de1e808215571141519405393dda683))
(b 165
(k 0x2e7014e51953c7b84dc9d4d3fe0288a325fd9c4056a6f84dcb5ce7ba3288d54475b66fcc42729b24c777b9ce589726d9a2f1)
(b 109
(k 0xfed3049cb5aa59d1d43e22789a668b9d09414789274e49329db6808a719cd368a1294bdcb5)
(b 123
(k 0x26cd714e234832d505459ee9891e2da523ccf7405133fd294d972db34c4054979a628294940483738a726d3120deed1)
(k 0x689366db9cff2fcf71315fb7c1ef3753d735f9726a94927daeb19b6f101374d98a52d173873a9cf33dc7ba029b9fe98a529b415b697)))))
(b 189
(b 181
(k 0x53b660edf5551d4554959cf3494699be9f94ef11559ea4e9fa0e949071e4b927a5cb65234a54ee7)
(k 0xd93e482a5a94a767892e6c86cb9cd3414f32fd2d37cff53a342f4f16392e1e2a739dea17ae7414ff6caa4809ea8ea4a6c9e216545c04d93c519495076f880ced295546c9e27a9fea7475ce9b))
(b 204
(b 129
(k 0x11da6b9c8ebc5133cc475297391d7995a989e23c4f582d249c9e298a528ecec14f0759d31475be465e67ac44275625f8fa9888388a0e7a9e612ebd2c49d8e8aa97d1d3c49d53a52f7)
(k 0x6d98f014a4bf354ff3dc11ad553a52829eef5))
(b 209
(k 0x9d9bbccd520a7b9ce79a0c970857b9ae5a9024b95ab118e8ea5284a027a9014a47cc748b73a6c5a9ea6d8f545905789aaa7)
(b 98
(k 0x252b9a0287b9cf13cc4064e349f287c44a696e9494ef7)
(k 0xa72a43c5524a5ee7d1254c64e83a7287853c75e28d1ea444f547531469e35b0a79ba4e948734c4f5053bc58e7a9631d23a7a9ef29b99542228b494f71ce8ecc5361eab53dd4e788673c50f4c5526d)))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x4000002000040110100000000000000000000000000000000, 0x40000000000000000000000544044404104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x10000000040110100000000000400000000000000000000, 0x40000000000000000000000004004404104c0000011040100000000000000000000000)) ∧
(ClosedState 279 (0x48040110100000000000000000000000000000000, 0x40000000000000000000000000024004104c0010040000000000000000000000000000) ∧
ClosedState 279 (0x40080040110100000000000000000000000000000000, 0x40000000000000000000000144024424104c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x4000080040110100000000000000000000000000000000, 0x40000000000000000000000104024424104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x2000040110100000000000000000000000000000000, 0x40000000000000000000040504044404144c0000040000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000040110100000000000000000000000000000000, 0x40000000000000000004010944824c24104c0000000000000000000000000000000000) ∧
(ClosedState 279 (0x1002040110100000000000000000000000000000000, 0x40000000000000000000000105064404104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x100002040110100000000000000000000000000000000, 0x40000000000000000000000104064404104c0000040000000000000000000000000000))))) ∧
(((ClosedState 279 (0x100002040110100040000000000000000000000000000, 0x40000000000000000000000104064404104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x400010000000040110100000000000000000000000000000000, 0x40000000000000000000010044004404104c0000010040100400000000000000000000)) ∧
(ClosedState 279 (0x80004000040110100000000000000000000000000000000, 0x40000000000000000000000104824c24104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x400200048110100000000000000000000000000000000, 0x4000000000000000000000000000c404104c0000010000000000000000000000000000))) ∧
((ClosedState 279 (0x10000000040110100001000000400000000000000000000, 0x40000000000000000000000004004404104c0000010040100000000000000000000000) ∧
ClosedState 279 (0x400000040110180000000000000000000000000000000, 0x4000000000000000000000000000c404184e0000010000000000000000000000000000)) ∧
(ClosedState 279 (0x80040040110100040000000000000000000000000000, 0x40000000000000000000000804024004104c0010000000000000000000000000000000) ∧
(ClosedState 279 (0x10000000040110100011000000000000000000000000000, 0x40000000000000000000000004004404104c0000000040000000000000000000000000) ∧
ClosedState 279 (0x84000040110100000000000000000000000000000000, 0x40000000000000000004000104024c24104c0000000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 174
(b 102
(b 175
(k 0x6cb1c1df318c82b633776c9b6929c33f42523031e3ad933dda92cbcdf43d27)
(b 197
(k 0x4d4ad3cd4525279b7c949e6cf27e97a1e6490617f6ba6a0227ee919d0f4be525ba46d709fc665283a4e5bd3f4a6ee3b54d4a65eef)
(b 153
(k 0xcb6b9e656c24bf1da17365d152762d554a8bbd56531d)
(k 0x5ddac77adcbf364cf2b41357663aee6797236a543ce867799e31ccf3bcd7458f34757331cef6595a5b049d4dbbbb5ae6c96e0c776b2d4d4a53d2dd0177ac523))))
(b 112
(k 0x25d7e979e67693ec108acfd0755d271a5de4c5453bc9eac53731cd93b65e9548c25d774a98e6ca46548e2bb0719ba626c98eb98f3474c73667e82a0e116973bd0531cd91b282bb65e8d)
(b 192
(k 0x1af4d33c262ef76a54df41415af34168a09592b94df2ed0563dacd9)
(b 92
(k 0x20aad4a439542678e2419bebf424d90bf949b36b0d75f85c9b6123bdb26fb046b98e679be6c861aac4fac6ad364b908b26ac6af97b16918679b2ed0c7569626595e84bbeee95)
(k 0x2fc6d2ed1d37d2333cb323a6c9da9182c49556c7531129779dabf094bcd2acf09f255de91b66c615ae537cb10cf779be4aca41debf98986849362ccef2bd9eed0ff3bd0576a0e7cb66ee69)))))
(b 180
(b 112
(b 214
(k 0x3cbac7f26d0d364a9152939d6609de67872b99f44359e568b64b9c6759961d6e75e55550cd938ccb2b479b9a342c5ae869be14acb3048d365de1649b0c51672aa90d1348b270a3511305ce9d)
(k 0x3ccbb0ca2a2e73cd053bc296a331a4a344f61298c450d10d94a2a79b2c1aea573a126f9e66cb04295ce268594a8c23c8392bcbb08412663dbdce5929455dcec594a691e53b23))
(b 102
(b 157
(b 107
(k 0x16ba8aa4f92341af53739c6c1374cb4152f2a71513183a1ae5)
(k 0xa29de972c5052e4bf32d15434ff0cb729625ca5a73b8c4057edf1cea4a5a3f84eb9d316092d3fd4d659cad706e9f572599624ea1a0bf7fca596cf))
(b 175
(k 0x1b263b9c31e4e6f9ce182e76c99f6b)
(b 193
(k 0xbf459962ddccb14250d0ff6c9be67a74e512f739ae729de19eef19cd738c2a5d2df396d731)
(k 0x17ee335cdf39d0945460ae66798e6f9724256221ab8c24c77292f33c31dcf953bda598a546a85f0e5869cf6b938cb39d0d454e33fdb24a898dadbf4d))))
(b 192
(b 214
(k 0xf4991a4b35cce53147598a60a0eb99767d056b9dd67297e6f99e86a9a8d21a184691f4e5568da6f9629518e0faa925469569b26794d37d0d39dd69d)
(k 0x4d425aebacdcd4d4344352a65982b107a4aab64d9965458b5bd1a60cc421af3568c52b47d549966099eb78c5cb4c175a745bd52adc1411ae331d7e4354d4dcef38d5ae5))
(b 212
(b 190
(k 0x1b45697e6c83c9cdd6bb264374d256a129533cdf0ad759be9d)
(b 214
(k 0x659f4c12c473a1a96962eb2fcdf0c179834acd497598a9d21ae5)
(b 82
(k 0x1294c4e541439c594b98656859afcbb71bac98a924e90260996d9)
(k 0xef1925993a15a8d4a868aa48120bacaba0a969ba20982df0ba468ca65aae60b64cf0c14e9662033162d2a6c97621a8d274d93042751a6e982df3943669))))
(b 222
(b 82
(k 0x1292ae54982305d69d1c6e5534c3b16a8993b7a7ebf9cb312aa5699e1d78f55ca941d3a72d4c263296e99679a2a1c709729b32f)
(k 0x102b17597e56b043ae623c95abb2cc6098a67859b5cef38cdf33d2f75a129d21294a8a56894cc59ea98a9a5291a74bb305b21ba952ed8f274e93047393a5dc8d151827391a96a2a72d4dd669))
(k 0x8aa75310abca53ad90a9b153a98a0adf2fcbb09d4dab225296a75be5f95214946ca52d989967282a653312752d564f941486b95d6315894a57308d969524e9beeb394bfa99f509))))))
(b 168
(b 232
(b 102
(b 175
(k 0x12d0b128cbf4058e709a26a9d684972e5364df374cf)
(k 0x1be9738c31e3ab89c68a9fe848e35c59e6fa5456936989725897e1c6ad37cbf609ba21b2772d344758e5f9b213183afdc68485fcc57367a2a58ca48e9be0379a58307454b9718b341d9eeb))
(b 82
(b 175
(k 0x1be5f95a96a342e5bedd0c7869da84b94cf)
(b 193
(k 0x514cf4742fdc6738b9345ae67c251508db99ba8ca1a4e98edf)
(k 0x172cf434df27420cd586a3290a2aad1ae6f9c6262df33c9b31d1d274e54aa2a0c384a1ae3474d1454c73644b57a59b3ce3711ce6392e5f9b26fa2ac5071c1e4e86886b957e345156c863b9dbf4d)))
(b 92
(k 0x3ac710e55e9d65595a38a74bf324dd08357942679923b4e331c195426f434ad27cdf5fa343955a659864093e579ba95071a35b609a5692a1aa048d6b8954f826ac46d27c8d37d7ec1)
(b 72
(b 94
(k 0x14f38c3b63a84a1a829c6ad06d4d9bacf11d39c8f5892e8a9fe6795a45557524e576927455c6eb0c1739c68a99e63b6430d1a8690d6e98a639b23697243582df)
(b 118
(k 0x1caad38d2912971b64559765993a7388ec9c8d455aeeb2628693adf)
(b 90
(k 0x1bebb1c6bf43505394db31cc532cd933c9d06fafea662acc20cca0f98659902ad)
(k 0x26422d065697e759b20e29906fa6486459d6354daec21a711b5363949a49acccb1b26798e5e91d3adca2b4eb658eb194bb40432a2cc52cd369d))))
(b 192
(b 90
(k 0x55b0c0b364c71ca71afd050b4cf00da5499b7902828a260942ad)
(k 0x54c652cc2eae640a5451334bb0b39690250873ab4d938cc737ccf4e85db64c337ccf05db7ab52a710ad1252a156eb38cd94097ec1))
(k 0x26d0912a4db7c4e92a59ab419576bf09b36836a6cad5d8ba6493e5799a508cf37d013653a41))))))
(b 190
(k 0x106fe9d12a208305aeeb55ccf37cad4ed8d6f0bf27cdf6095e04563963575bc1bd7ac14e89a910bf07ece514cb4b49b4749f1d68e98ee5b7a9238ceb2b4c737c27d8305476aea5)
(b 214
(b 192
(k 0x1af1d4654d38d1502763aeb6b97a799be869c6b9b04718da4e9d68a98acb232c5a1a232713acc5c9ad6b9cb4295ce29aad4b61a809d6e5)
(b 102
(k 0x11537c5f47430f3183a428ca3a8aca4cf11da7adeabb12b99627299e9520e7399eeb)
(b 212
(k 0x10d4652118aa69d72d375391629691a3ea9265860bad3a6ec54e5)
(k 0x60bacdd28a8e9be83a2a11d4e91b0746557b19a455e1a8e9ca4e60e1269c9beb7c1d1559d57b19f467a1a8a886d5d2d6c84ec650d6f86f9d3315cd6f2c49d8e9494746d275d691))))
(b 102
(k 0xc1939b267ae63cae2951c69398e5f873b94d58ed34df0c14e97e729632901bd5ae383a32659be67bac63a9249cb128cd1354af2ecb93adca6f9ba1caa2ab456afc9f36cdf6099f05)
(b 192
(k 0xad2550d2eceb414bf15a639865fa344653a86b2ca29c65fae64fa5a799be86b042de953055a8088d3ac12ac7739c6ad8288d06ad1561829b6ad26e1ae5)
(b 212
(k 0x8ebac4b9b276a1a7110d5da32b1045b7c8dab8d93ae5a3ad9660a74e515a469b26f8ed364df609bb05)
(k 0x2ec37e1a9d41c812bc13aad2bcbb8e9826fa0e7d2ae6088d3058b7599e0c19fb7d873a44e9823edbccb2c4d18ea4446982729ba0ad60e250723ae53e860bacd95bc37e9265ade60c753b63)))))))
(b 176
(b 192
(b 153
(b 220
(k 0x11ac738d42bf2749503e5993aa9806a8163a85534dcfa2c49282f9f45d083509bce722ecac72e52aad07d2fd5a6592a739de00f9bc8bb29b6ad2fc12524e6d5a5f4c58ea5)
(b 214
(k 0x63ae2a6ab50d3148ea1aeb)
(k 0x56b9d0d3ac75bbc8694a63c14e31d628ac73bcb0c155a950c14091a5992a21ab32044343e7d0bf71a34c710206f82d954d638d2955686bbace31c66bd34e70bfa1a82599625c982a6c154b6b)))
(b 220
(k 0x275794f41c5cf2d4c477c4463ab69eb2d0d)
(k 0xb2ab74544543505594154d0a2b04cb75a8273a0a96cf430e3a9ea0a0ad75d94d777a1a27aeb659ce28b0539cc55365b6b03bd836f446a21d74932e0353)))
(b 102
(b 153
(k 0xff063c852a7fa0a0c74a9c32d18effb7a531d4e425dde569c626ead7fa1aeb0b1778aaab5c66a972869ce12957cce8b3bc38506949f5af09)
(b 159
(k 0x5ba2cad1055f96e4acb46fa6256c44a29ae3ac835f99edd098d157e589ce28d3161c816a841ab531414976cb0427e3a80a622bf09274b7242b15167a0b728cfd6f1f49509518abc3ae7ea2a068ecb)
(k 0x16f513fcb49b37529414c1129679ae5693b090bf26d161fe58a2c5b51d054c50d345ba06f36d5aff39d4508b5f95a408fa80b5d8235c2b4de45bfcab2c4d12fd96eb)))
(b 112
(b 228
(k 0x2442e877abcc727cb23d8e29d184a106f114aba293e1fcdd32cc12e8ef57a545113e7595e4992a5d9f445a1237d3909745986289b2ff759a28d)
(k 0x1399ed8d094b55109354d773e98f37d47469a2510ff4b51a9c886bad396ea2265abcc7a224d8bcb7cbb6e8a14e4d1469833f))
(b 92
(b 228
(k 0x6ea548d30431caf4abbcbf27e7f97e98a72102c12bc9584b943fd1a1feaf344ef35cbf6590923582eb)
(k 0x1093acc12b49d1057299e6c951848e5304b175a0467a622fcb130cad75a1a63ce47591a4ea126eb442e52a4693adf))
(b 82
(k 0x9b3bceb2749f3944fea2a2aeeb1ab4425de67a7e1cb2162dd693072a04d78e871ab4ef84871b9465c250d163569866b97eff75dbc678d730cad62dd68698f3928ea48ad3be22b193a4d9ba75a52df)
(k 0xef568da812ccbf2bccf37c444bb9fa124eb1e91982a983adcb2137cff1bf2d252c39a2c99cb4515375a02949cb39bb877b453931c77b3ce31ded91c67f9ae689de658ff4f4ad39e72ebb19a56f))))))
(b 158
(b 192
(b 220
(b 94
(k 0x1968aa7d11434c71115699671a1ab4a3531222bb922528d292a0236e1b5715a4d91a2046165b5c0d73ea3ac756972e5)
(b 82
(k 0x44446a8e8aa22ad59d3f1b696a22679367597e6bc3452a8ecb2ae679de88cc44358e6b97a0a986cfc910f55ae5)
(k 0x17ea92cca113435d726381f2a57e1e95a142392696ea50ef8899e929c68a9ae619113bd1d494e50e272c54c335d5a284b733cb32fe1a8d)))
(b 208
(b 94
(k 0x222cf31d1d395253bc9f30cd723a7998e77b2c4f6ae779ae928cdc94a6aaed73be3272863a34e53be22ad)
(k 0x1713ac5d1354d2dc475d6a696ec114d5f9866798211d4595a59b5ce333dd618f2530ccf0b58a156e7196ef38cc30718cb3d6e8d16e1e9d66ba3aa69775c48b3158b32ceb3f896c667e11aa12959e7d))
(b 214
(b 90
(k 0x67acccb314bf0cf5998b313943899e72a9a21a9f454e54451d1152a4458aad119c4a2a869194366271a3ab7)
(k 0x1aeeb1a491132951fccf1ca3897ea68e7758e73bd6e09122ab4b92dc9331c694a8b70e481679f4ab))
(b 94
(k 0x4354d47435ec2a2858c669a9cd946b91698d242359e63a431114d86a228ca63570c7b4a8275a3ae5)
(b 82
(k 0x5ba9b815251133c13f0dc099e710c5739dea69af310d286a7ee5)
(k 0x17eeb33599264b3134a12dc5f98a619525b856cfcd730c69294cf08b67adcca8d06d7585fbad4a4f8e25998a5b9560d283314b71c51ac1))))))
(k 0xeb53cdd1344fadc3644d374d13a4d215edd3a48148b1619edd5ba543fd7e96a224a96e1ae89254b723c816586925481608759d2bf39d1d1625f98275a3a74b5c3a5968895ecf11dafa0a72b1cdaa5))
(b 98
(k 0x37f1697a7eab9a4164716c9be34932459d662d3c638e2911624ca94aba5a5494a6588a10d6397a6511516b7)
(k 0xd2952a44d0b13f88b6597e1ae9b31d11254a911663996b136a9471075cb4a9a792920c792c49552863a2c951e4459c56ebb))))))),
(b 114
(b 204
(b 182
(b 165
(k 0xc74db94f9545010a2829e664c7c4da8e1a6e372a3a8090d3cd053251d8fe2c539528e9ca4dc491258f98686945374b)
(k 0x2fce5c5b8cd135cdf27c21a9b09cb1f16ad345cafb0d97f826d72f94045152c20716a5b94a971bac2b5b6729a27d849164e5344810e35c9a2869ca514d9d6f3))
(b 202
(b 161
(k 0xa2ad27c9b37c4fa3e429cec71726f93e0929f404a91457e73b8c29d064d98e5f95a549b647d3ed9)
(k 0x1c74947411f2cb957e26cad47dd64046d08fc95ce869c6b0964796cbe4db172569d68e84d9b6eb869c6f3))
(b 210
(k 0x9b83952f149cf91f231d0d38d1178982548249869b31cd30514d952bf7ab7c23ef1289ca7c98254a2211d86a9d1f395117ab64c594e288f27895a7fa1a0da5950c85061afdea569e28694536eb)
(b 206
(b 165
(k 0x11f51b4ce737c9f4749b0ee4d8f64fa3a7db641c68b72a1a316df4763ebf)
(k 0x18b31c8fb7c72a2ad93168f9ca93c1418ee598873af4e34447927db29389726cc9136e375be4689b672873a352925dd66f93ef31ae759b6729266c89cbaec26f84dbacd9395cefb))
(b 242
(k 0xe5759b26d97e7ac34474df4d982519670109b4b6c28a9e66faae728a944449204e545bc43049b2a4da3ed2d444f33d4aa8096672b9c37df2729b2838c345545475eb1f)
(k 0x53c8b47c3d69e8f9be9b27c4750771a1a8f856bedb23acbf2a5ea5549c3d602879f28f87cbc51f40473a3ef52b69e4052593dcc789ea39cf52a4fb6c9e656a4eb3))))))
(b 176
(b 84
(k 0x6dc752d44513111395d66fa5a63a8cbd2e43adfa77a5a4adfe899434ad4b72ab407196e92ebb18f539d9d5ee524ad13808619c66ca42eb08b6fbd4c7a38bd31ce335d09475ca9b)
(b 60
(b 252
(k 0x7fd8d135ad3723ea29ca1c6a747c37ec6869ce9b7ad0c4b4c288a7a554772f63ea38e33bceb475cb4b)
(k 0x75dee73433f52b4b5132274b5ac71a8e94a2a968f13fd293d5134c5ca1fe94a3a639ca5ee3e3f63))
k0))
(b 64
(b 168
(b 97
(k 0x3d4e535cd931c2fdc66c9ca1c6bf37cd94fa3f4d21ab0a8689a56fb05ec24c771a3a799af311be7a9c66389dc84e527c7b3fdb2e7)
(k 0x22aa329cc339c5c93e6b9a2df2f4c7071a9d72425f61cae334cfb4fafc34cbd37d4649873b047f5388fa9cbd3953ed9))
(b 180
(k 0x1e33126cdb39cfb3f428dfa73a2a25cc329e1a2fcb9455c6eb04fa2abd7894e1ca837789f29c9b739fed9)
(b 84
(k 0x212789faa5a267da8cc3154b90fd3c5b6618a325d097d87ab7ce335cf339572297294052b3fdce9b)
(b 60
(b 252
(k 0xe2a71fc8d0fd78a021b6a74c5ea779437da8c3c60a7f9ce799f67ea2629db29f11d7e9f638cf18482e696df7f8c329cbf2e5ea9b)
(k 0x1158fded5309f6fa3a136b9899cb4b5ac1e38f849fe7e87fae5154263f63))
k0))))
(b 246
(b 182
(b 169
(k 0x28c0ab8e5c78b3884ae92f351ca29ba6c51f16a90d762d027c9eae5)
(k 0x40b94df414f317e61bd438dea72a7c29d0d7598e186513e5ea6ba6e4c5113ad0139426ca2f53e5c6b915a7f9d67ea1a80a0a2965151d1f7a9cadb))
(b 171
(k 0x172e324cbf038d726dd2d2b28902df0db869fab1a2a58d72a59ea7dbac1ce5ccd4fb4da0a3b9c6339fa5e895be53ed9)
(b 94
(k 0x276958d42d2cc490d9154e325c16811e461)
(b 83
(b 192
(k 0x73a1c72248daa91ea5f9d67e946710f1849ea5f89f26cbf7ea56568ad26c9f8694461)
(k 0x4f4b9272fb394e73cc3cdc636c259d0f339c4ad16fb6f8fb3bce76ca2a0a36dcb53939cd7434ef455d60b971bc4f51929f4acfb8494438dd66f9b213ed93d4eb28cbf388c2f9))
(b 61
(k 0x144ab90228e2d27073b8e128a9eb4b0e7809de4f9b60e451205e68a873a6ca327df33b22a79a4e848d97c8df43527424d97dcac2fcf136cf5c08ad3ecb9759b2fd)
(k 0x4ad7275be4f54c42e5be7c9ea759cf0110d4d9ce609cafb))))))
(b 182
(k 0x1571c9c43ccf54d944f90e37a9f29f04db2481c596b0e37ed5d4d52ca2b91caa39fa28f2713972d5f16fb)
(b 170
(k 0x8d55d3b54d4b124c90fb28c9f939c426d86569be813642b53128d060f329a6d728a894bc4f53653e51)
(b 202
(k 0xf349136136f9719549f1093e5364b8799453e6d0e71c892136f13cca28a9f2b3)
(k 0x87d3d570eb598aa510e41befb96a0227228beeae408fb87a2a3ad013bd153ce4f8b07f848eb0e328a4e40bd411716f35c871e2e2a09b8492cc7485273adcf4b))))))))
(b 117
(b 104
(b 204
(b 165
(k 0x23eff022c7e26b923b0d05d5ca9e8e89b86a631b)
(k 0x769c75178cece547d1310a719d6b59ba8d9de13b1c8dee3414ef2f51d76c054b0c5b7cefa5bfc63aa671825da31d38cdf137719af136e876a738b0ead107592a02868620ed63a84bb2737e36fb))
(b 192
(k 0x71bf45c9749b136418e48d0fe4f91afb1e27d93e769de7a91a1d6fd1cafb3d4ef1ce4c39472a59ea768ef38ced404db8da266e84bbacc73bcbd0c7299726da9a89b8dfa75)
(b 180
(k 0xe39d8bab92349f394eb3bc3f52b1ca128dbec3c67237dfaa7a3675)
(k 0x553f5930fb3a9fe6d8c542048823c4f50f54d81ace5c66f9fe53a0ab90ff3c726db3bc11371ce726779be7a9fe94bec3b5fa949ea7fa9ea587abf4ed35e26751c8e357))))
(b 100
(b 204
(b 48
(k 0x5550c61a0e7f9eb4b3b4809da6d8f13b5f33b0f13ed43c587dce5da75861b8ce589a76dd)
(b 90
(k 0x1de450ef8d924e1344c3154c93753b)
(k 0x792282d188ea768368d98c9b0f94f97a5698e7aa26668e33bcea68a761e2c73bd4b04c58f737da0e7f9eb1b2eb943ed1346ced1892e03171a36779be86becff3c53b2e8dadd)))
(b 176
k0
(b 78
(k 0x26c9f1a89f3d4d13088a64861b746225cd10eb7ea266eb0c7357067bd4df4f9ba7d9a20cefd25cdd14b8f8c58664be444df246a8676898a1af50e198a1afb8d84fa6cd13bdfb27)
(b 246
(k 0x6c3105cf90b467972709ca6d9da1f38b58d277d8ee0fb29b8c973d4c73fc3f5c6db0f93c5c68292e7ab3ced648e46d)
(k 0x1de4de2d131ba89bec5c86f9faa5b259e689f64fbe45d46c989724d8fd7da260ed9d8e449114311b59f27)))))
(b 110
(b 64
(k 0xcf9ca3452de267b846bb44f514b839f651846cc53b3ad2667bbc3c5c677a967f9ea39509414ff3ecd119ef528812c75719ea16d2cd1235f29f)
(b 60
(k 0x12c7d8ea679dc632e4a336c5e99e779ea49a2c7db44ad10d17527779265c871c256b4ec9378811371cfdca709b667d2d934adf26887cb3dea9f)
(k 0xfb17517931847a8c29f0d13b87a9f238d2d3e459d5074fc6d)))
(k 0x14e228b29f1dc8b12e6383d4f230a7cdb719ae1e3934fcf90517ebd59ec941c85))))
(b 107
(b 84
(b 50
(b 104
(k 0xc527ce336cd90f3319fa5c9967d892c7)
(k 0x7db1c9f234325a24d972728dd4ed1d6b813992d736dc6629b21ca9d98c570db76997351e67ea6e7fd2c9d8e26ea96e7057398ee418d619c8315c6ba99258e95))
(b 204
(b 169
(k 0x1ca4e98218d4c515ece73b5131ae869da8999e71b7423b2572a62679b26f872b1dcf1b)
(k 0x6c9d6ef0e57698e8d9b3052e4cf4451304f89513a5bfcdb1b27198e5cc3c63add46543276a613e6d9d73b345daf92e6769a2bda969b93a6e8e52a48d4443952add20c9d23acb36d8ef3))
(b 176
(k 0x6099efb3f4f10db8da5646942ff44c1ca974f9b6718fb3bce544d8e95)
(b 246
(b 22
(k 0x3aced394ef3cca99090c453df6499593aa5a544e9fa1cf093ac2a716db95bfc1b6f3142b5ae6b1bee567c9fb1309b3edae4f89b46996cf)
(k 0x71a7ce53acdb2566e93a469cafb26e8d8fb26ce34fbfc38dba7689a16a5472a9a989726d95313))
(k 0x10f09f4a9be759066c972fd3e54f33d131d682a2a77a1223a9cbb5f279863bf4cf87cec31c92868a34b1df1b)))))
(b 90
(b 104
(k 0x7d87a4936ceb20ccb073b14ce0f53f6d90639)
(b 94
(k 0x7b0f6380e55dda4b942013e5271be0d4689f62f9c63d939266da0e712ae076bee4ed13e4e337c7a6da0e61)
(k 0x5d63b3cdf3bc7705176a0ec30495088a388c2498fb2843d1164e6fa7c9f9662888ad1)))
(b 99
(b 60
(k 0x485366f454d91743ecf364b4493)
(k 0x6ca847903767e7943d274a872cfd42608df364ed38cc734552451848782561b3b5f218892952ccc112b7da4ea9c9a0e04a319ba89a843b4dd7d9e65c9c678992a92ce7e5d))
(b 93
(k 0x1258e6c85a9b9da95)
(b 87
(k 0x36c0f16fa54e763879b6ce768a4e451d66c8ce255064598a086a95c89fa84a938db65d41c3b5724e9666394261863aa5b6838e451)
(k 0x1529b1749520c9d0f41b6f94a9064501eb6d2a41972cd41c5108a0ed7dcfcf143d130b4450f4fd3fd527c99a288db0fb7387a7e8e4cd27445144b968a0e7b))))))
(b 110
(b 127
(k 0x2ec34f5385153c43ac7270878b24eb1f2e146972d73bc435e65188d70a3e4d84563f4b6c81366f28d2c1bd1528a4e2ecede20f91fc638fd2c8d086b64a270a3646a6dea9f)
(b 137
(k 0x788f65c9d67d93653b443957a7f9527d9da789367a83957af926cf53eca29f334ef)
(k 0x1a251314d338c21ab97c9fe7db5c145a65e9c613e514e46f1d4d13ec8d6bc2439cd76d9a66690d35c3b536e736cfb3d4750fb6481ca34591d47f739b65ca5da2eb)))
(b 104
(b 123
(b 137
(k 0x12b188822e4ff3ecf51cd5c475ea789f6136f5404fb3a8fb3d57b52c729d9df3f0f15ec3c739f647a1a8a9b613ef53fd7281)
(k 0x72b93ed3f1bc9f0b927cdb799fe7aa04455e2738a32f5f67a8fb6d83abf4f539c8abed8a098c3dc67dbf4438a2c0487254f6276fd87bcd0539c4dbd572df))
(b 99
(b 137
(k 0xfb2127aa3a76b14a738ccb1fe7d9da9faf4ef)
(k 0x11b44c30e127f9fa789ea811653f0e18d861a04b949d0f1b49779a0a869fa77887b8d3f17c6d324c14a4c5435e224e750899fb6555c6e8fb150d2043245d938ea40ae5eadf))
(b 129
(k 0x80c9d2e82a1e7aa12e737c236e77d9e6899ea84897276810fd40b5d0f0fd4b9ea17c8f7da35d6c30759f67b6f9da7a94eb9364202799e27b6fa1212cfb1edb2bd)
(k 0x98a5c07a8175aaec34fccb046bad862129b5c97a1fe4b424d307dbf53b758f6c329cbd38c1e2e3434fd6f9dab940b5cd9))))
(b 113
(b 100
(k 0x47dbe8dcfc6c9266e9ae688aa5d49ceb26c6c9b66484ed933f3958e839ae3907f639ba729ae4d8df4f9d4188aa7293e1c88d9c6df6e8530243928c1b5ae2b8351b53e491553681)
(k 0x1dad730ceb07b25cf54fa3653b7cd90f99d8f22570f4fc792289230887984ba9393932455d8e4f984ea13edd3045532c0d4ae1e8b2659ae4f8b62aa6d0295))
(b 115
(b 98
(k 0x126ef424cf21cd90e78092e10f2cbc5b293a12d11ca679be38a4e20a7c0da9b789968d89b639a24b9ca3949f454e73fd4526db281)
(k 0x1e29b29c07b6cb9da26ba0e668c73381edbe3fb44a33a881364d7384936781b5029b37cdd3953ea1))
(k 0x392049b27ccf0db3d5076f94208b3f5b69575a34510f56d85f334971ecdb6f9966c846b6c9b07b3358673886bc4db3d53edf23ad953b04c9))))))))⟩,
⟨(b 187
(b 214
(b 176
(b 157
(k 0x52afcb128c972bcab354346824b9568cad446b0c0b29729d1a16a40ac4451f53a3a83112240916b11f54acb)
(b 112
(k 0x619e2729aa7d0c745962688e23796a3a95e9d0589a4629596a4e9ba2c465274751f596a51ca232a7659567893e222a7689868d)
(k 0x1a31515e50962e52349e8bd28ccb1e2b172d3446d4d33cc74e8fa5f9c413ad18891a51956579865a9aa4e4af434cd464f10b5408aa1a9223ea9596a7)))
(b 180
(k 0x10d065a054a3e8da789fb3b0e52d4b18698668ca47882fb2cb54e95e0cb5ac64d53c54aa70b57e85ab54cb2c4c386bac7e94a434d525cbf2951a2d4f70cb7e9ca689653ab7)
(b 170
(k 0x4a4eb073949d68d3c4991d47d)
(k 0x3c51b32d3f4653727a2aeeb465219b82857e4c986759a27d08c942451b57e5a9a20cb45956569156e8d2c45f96217cb7729d679a943956e63a325596a75840a9ceb2dd6f65a764f0d))))
(b 204
(b 202
(k 0x73c3d25465314ac65dda5bd0f535573b5654cefe2ff514656f4a4759aa72de6570d)
(b 226
(b 176
(k 0x142dd204cb2c4b70a16396f5793e559a2852d4890d15b96a2c95e619028d05abada28c9026a83490aa7204310f11743e32ac596a5)
(b 171
k0
(k 0x78d0c26e855b8f75954a3e8cb50ceb3758b2c5520fae58dc35330cb2d61a2acbf3548b3c47d26e0fa156e5899a4490d414b72c54546d3705fcde1b290b586bad521a25fd24eb3753132d193dd4b0f)))
(b 82
(k 0x18e5b952e5294a72bcc33ac2057a5191a618fe52a22d50bd869868787bdcd6ed114d444eb2de568d886abcc727ca529e0e87b2c3960e9ba52879da396362a55f1bac7aae54a232b46e1abf)
(b 70
(k 0x16e63d6d6f4a4ed4353749d434ccab9fe65a3288a0e394d532d1111aeb0d12fccd5094a5796265d7e1b2b)
(k 0x789ca68b1c2160eb1354dd3ac3dd8ea513172c6c174a595c342768e65a1e949da9bb42a5a62868cb1d672c35194a531959070b7a3a4e87d6d194c4a552d0d05aa34bf2de1a58cac4c6e71bcca864d)))))
(b 194
(b 208
(b 125
(k 0x3ac652dcaf3353b04dcca7632a342060ecc87f3fcca9da9490a223d8ed29612729a27d)
(k 0xeb2944a4a56898e619ca5f9ba20ad13ad1a4d3547287a3f8e59499e252d12c4c384a227f9943f6525288d2961288cec3f5a290a62889d67282651a54b0caf4c57e7d))
(b 176
(k 0x13d425110659ebac86a0a759963eb94397326696236857b2d0d4f5310395f996652dd4a3545455ecb4c5110af5fb94fb5f)
(k 0xeb56d8416ea53ccebb0b2d1b495290cba09d66abfc9d075d7eaea6aeea5c3441632197193aca6b961a0e5aca22b09870daf9192225463290c367727)))
(b 104
(b 180
(b 202
(k 0x232bf3ac5a94e4783f9b4a55898e6197a5b8f14350a2630529ceb2dc7f0f4fad10532f96e558facb)
(k 0x1fb5b50c34652ccac6a19f4cb2ac20ad1a384690aa3ab6b750d317290d1fa86b44a339cf194858bf472a4f0d465d76b))
(k 0xfaa183eb44cb4cc30e52eb46dfa9bd1c4a686a3ab62fc41686b9ddd113accb664fa55868e04eb44486aac1fad13eca6760fafd2fceb2c4cb0a768996728c332dd69086558c36d727))
(b 84
(b 244
(k 0x5ea7692997475ad5b143a2a523ea1a14372c34f752529464fd9dc3ca3ad619eaf354eb2b4c32f47d2761f3752d33)
(k 0x15fa19f54b3f47b96acc96261997274cd1b43c30e7a8783554ab52c64e0d552ad4f704d579d653b2e6f6b))
k0)))))
(b 181
(b 176
(b 214
(b 112
(k 0x933eb1c75116188d29593a3aa94d1114538ca5292e0febf22cb52b4cb25cab344ee8d)
(b 108
(k 0x4c5254cd390a5658fe5e8fa558ca67962830816591a36a9c8699e589a6eb)
(k 0x8d5a97e36a84893aca325cb10759cb0d5a84320c712044b98eb894e595e8539a44524ceb1ae4895a67a32539d68158a742257e32d62369e220ca732cad2057133cab2195129cad2d4eb8ca8aa5)))
(b 194
(k 0x142652347d164c751c6593accd6c065588ef5f52a8e18ea53eb32af)
(k 0xa3ac55b6854b4cd0d1b4283315958ea594aa1ab62dec70a5a0d14d54cc6528b5b2254ba3a1a31caf62cd52dc8d224a54642be663ea330d56f073f)))
(b 180
(b 214
(k 0x2bc7d08d3b8ca3aadcad2f4b1224cd1015e9620c6bd2c4d753895af652758228e6a4c056e9d15a5f840ad54e6a99e2038b5898b5b850de6b52fd12a5)
(k 0x3174346c2cb7398a4a8c912a1cfc2f662a4a4a24a98a533fada36a18989629499463a868d9f553474ac29596202a0a94bd9fa862f4892635b5257350d522f4cd2345f9623b9aaa532e573b))
(b 192
(b 214
(b 102
(k 0x81284a71dcc7256adafcd50c780a1a8ca56b128e3ea568cab6b7)
(k 0x18e12e314ad6e56932369e67d10d5f8d122ccb31c7f1cc975b9e656a34812c4538c71b4d14a4813cd7a56839c05334656275858914c73456e9d))
(b 115
(k 0x314ad6e36932409f44c54286a8e206768510d95a8e408fa1024dc1a669d0bf42aeec18bf344fa55817cba99afe76a1676a9)
(b 133
(k 0x1430d32c9d1f42ce9d86b1676ab679879c3656b7)
(b 205
(k 0x344bf32cb5022d6f019f8f395835e027729d52c733c10b019fa32a18ca9da56b1)
(k 0x435a2b52b4cf0a98cafc3deb6a1a66b12022d4b12acbfaf9965485acfcb12fcab4648127e3eaa70614ab73b4508da2fe562dd3b1f552c70755b93a528a558854d257e3ec36ee77)))))
(b 204
(b 194
(b 202
(k 0x5be62b3c05552b4cb1755ea823baa24a5515bd79af879e65130d)
(b 82
(k 0x1734a54b6651b0b7509965f822d7f653555e2cd7c2fe026895a658d12fcad2be1b77)
(b 70
(k 0x94b1cb15bc8b3455b10d508f332cb722cc756cbf5297b5f0bf63906589d65b858b9e526584ead42256aa52f4a92de1b77)
(k 0x46a841dcd55a9195fa94bd063a2477354cb2dd3a5f95e368449aab52fd4732d4a4d))))
(k 0x18e58c050d06b94ab2dce02c59eea1a32ada8e771995a97ea9a763ea8e891794ce1a7b82bebe7d3349d62e02adaf46997a7385ba361aa1ab6d5))
(k 0x1f4a939d5b54c57b2e76aa6c5c041953a6595a6698e11b015b962424c72b54a102a5264cb1b4cd276b63e832e1255bb52931de63fd292acb14255f2b)))))
(b 175
(b 133
(b 111
(k 0x12b46ced1e45f9b2a0a62a49a29cc3493886c9d07c1b1e49c365632b1650f32a7446d3a7689cc9d2d4a61a9893f43531838afc34350e586a8e94a12651e425c7f86cee56a5)
(b 153
(k 0x27cf19fadca53652b28c39cfa8390a4a5e23f9da4b946bd)
(k 0x12b0bd256b728cfa20ef14351b5293a7f2bc13b4fa561f529da6892e1294fadca129d8651813ef149d4a68a668d9db3f0af52a4e68cad7e8d)))
(b 115
(b 153
(k 0x5160295b447f25cb1584bf28cad252f1095d1602106c72c64e96a52568855fa430d)
(k 0x2d50128d2d37539129549fa18ea993a7e83bc521098994dd4cd2b46d3a9d89dc6d334fd2b2d65b98f3111e5aa632954a0ed1))
(b 205
(b 111
(b 137
(k 0x4e8f24d2853b5ac2053a2ea563a8da9d86390c8152a321533b2844d5ac5933c7106d3fa3d1a5320e95a245c64e86a66202a3ab64355d3d1653b8da2a50d578c9dc8ca5687a0e65)
(k 0x10d0a58ca1a758ee45afd090d384ac4c708b56962e521e8ca7e2d6a94fe364661a959e62aa7319ca343652d1))
(b 117
(k 0x2bca5435494247110d8dace2be5693a320a19dcfcda2ca348095a8cb9469a0298a5676961869faa9)
(k 0x54b64469523b9caad252568a912778b452b1fc83639da67adccd0ad21cb754932579ba4e94a4f8fe69854b448b2b47f0e67395ae56399eb1)))
(b 88
(k 0xe53c51909db66566394ab133c465024ca76aba3614b994651b4a53341e7e2d73f50d2b06f5954b3b51e1eb52ae8da1eada86999fa8ca0e2565aa84236568da32a521486a32a1ad699a1e78aa67ebf)
(b 79
(b 232
(k 0xa1c1c4661a9084667eb5264a96c9a32b3c42357e729a210147b94d11b40faa554bc521638aba7ab8ad5013c53b485b327)
(k 0x98b1c106c76884ec9c9341db2b52bc2b4f1638b56899a6b895b953b2a5b2b10d1809ca13f3b8c880c6d3120298c9d196c9e2bf))
(k 0xb761b44e536411e41cc5a24ad4741db2b513f8690d3664e1068d23ce52a656bf29ea18d139d0193abe9986cd3521274b7959fa3660eb1))))))
(b 157
(b 176
(b 119
k0
(b 214
(k 0x3964a90a950d1be469a272adc9d0a55392e5597e3a93a58b2ccd0a5364cb92a1a21ad1394d98a852b648927632b5)
(k 0x3741ddb29bad4b705295e651f54595a1e90a4b4710d5b86597e8b1dce51b54a409126c83549a32cdc20519528ca36a56d93fc9fc356b41)))
(b 180
(b 214
(b 111
(k 0x869ecd91b42c5434943e525014652540892dd549464daa53342091e6a8d6588ee5b8d9524ca9d03ca4a8ca943e668da1b32d435154d543040b3ec3191cb254eaae89)
(k 0x72a94a332d253349d2acad276c310da493a52adcb1))
(b 88
(k 0x80aa4fd9da4abf094bf531a382578786a32a52646d33676b5)
(k 0x4358351c69ac4cf4acad14a5254d86a6a7714a8695e568548f686dad6e539b220294a1a4e9ec1ce02d9094cfd432a6d6a3a76ada56a55ad0401b4e68d5aa3cb78084ba94a72ac9d2de1ad5)))
(b 170
(k 0x15694a770d51d4122553)
(b 179
(k 0x1952937557052d056a5f9623b9123e9875f044a948db0a9b3b0a6ca4cb394ddd58faaba769288955d33496a7370b594840d35aa958ee2d5774fcd54ae7608f79a94bf29cad30c7d274b72c6a727)
(k 0x2fcb132d252a6a0a2b2730d293fc14a3ed053b9ba8a949aa58c2521)))))
(b 180
(b 125
(k 0x31c24aa5b5a9a53d04d5434286e55861a7ea333b08aabcfa5694e5a8464a68329d4b53)
(k 0x24ab52f44a57a9d91a6191209a9d2244ee3294a4aa55ab4521083a096e2d4b74358e6b9215eb9416ee586946579867e97ad5))
(b 192
(k 0xb74542d6625e9a2072ad6a6832a4a72f59607f52ad45aaddab0d4a453a76549aa6197a2dd4154cc3354bd55a5301)
(k 0x2767fc64202ab9fa3290a8213f3b2dca56a89db95414dcd1465970d51d1516e9aa52586764e93b4dca522529a3c24fd))))))),
(b 202
(b 102
(b 197
(b 200
(k 0xd358cbb1caef3548d27c70936208d6479065b912b3)
(k 0xd362c13f6f1dd664c9a65dbe4ef4ac35cef2993e256db3bcd527d7f37cd7459726984db6c832dc773c4b90b7468da41b548959cfc32f1d458ef476866985d93eb3bf92a15d88e1d575ed7f3be572f))
(b 127
(k 0x112e1474d532c5a93e4d94e5595e519e25684d3849f1dd668d34c0d69f5992a699de172d5384f12b4b5459742bd9606aa0e1b5d3c4871dd666988b34d212cd726d)
(b 141
(k 0x2cc459965192e559725a93e27cd72e4d559d74ad264a702eb06425b9325993e2e4da2d4b722cb346a1c2e6aa869170508b8e9325da6e49d66e5)
(b 113
(k 0xef274849b4044361287a4a8096ed532ce1394890872ed362da0adf)
(k 0x7bb44e132c414b56898e65a02729a6834741ee8ea02b56895627f1d659e270a44d5059adda26395a51872c35253c5aa0e58e9bd0926c8b29d969f)))))
(b 127
(b 90
(b 133
(k 0x13f252bcb52dc9896e4f96a69bb4c313e6596a16c971ec9ca2ce112e9f3bcb5599870d)
(k 0x15f093152928c8b0973b49f59942638da5a996408ee25e95c34fd4b51d3a50f45b6c1da8b5998e2f942f10c5459465794e4d9125083dcdd0d5a986e1))
(b 110
(k 0x26412e5b5596a4c82dc34972ac8b4f974af2246da6e6b96a7083db852f314d5424ef5787b3549b137bd8b6f122d3e6d)
(k 0xbabd314b70995c98a4f9c2659366a9863544d204990f42e5126a92e769965d31d561e26abf46a93670972789b55e95)))
(b 112
(b 90
(b 110
(k 0x27e68a7cdf314d701ca6e6e9f8d287a52db)
(k 0x495ca80b1c62d4d93a3b0d4c423adb97bb43c58e80a622632f769fb630d58aa7e29db670a6225ee94fd2931d3749d172b23a4fa7e23b0d25ca76d9ab0f))
(k 0x244b30c51dcd595a54c707c2d27c5521431dde609528793e13e9735cd125677a02c74a84baacd12848f20c2e66e4fd274de1a9f599742570d29d0131d0687a3a0c25d4f872b1d311a4a91c5b6bb))
(b 147
(b 113
(k 0x9f224a918b80a6292a5e2252f4c5fa9509594e52bb04be526d988b68290e1a512b3)
(k 0x14633bc51138438a0a43a62c54243866e95a024b98e17ab3404c798a0c0a76299c8b23b312cdc2568a743de27ea129f044accb53066e5d829d8ae19482b91abb43cb52858edb))
(b 107
(b 90
(k 0x9398ae53c50902f8ee9f72b2ced30c3153e4da3a44b443b50d4250f4fa2ad521a389662551d31ca943a729584c966f77290d4748b31d3f1dab34de62db)
(b 114
(k 0x35572729a30d25cc720c7298e4a92edb)
(k 0x814f9de7296a699744dc9f3894244accaf31cfd244551315592e63834a1b2725caf31dfa44827daa6dc34b94dc9934436d3e4c9965c9a668bb48e9b64fb1cba95)))
(b 167
(k 0x17a62b84d331cd70b370a421c2bd2353e80b44264b35a982db21e98870c34f1314bb4c4cb4f9fa0dac1434fd31c869ca98aedb669a6c132d131caf429fa5a841a3a53ad51a16a4f9b58291)
(k 0x1b5730d3b52b2350121a8098669aab3110d3b4ba44982196af2d44f92ab9344da21ab53051a91)))))))
(b 192
(b 226
(b 102
(b 197
(k 0x19f62cef3d49f324b309f779a6b19921e2cf59a343560b2b)
(k 0x3d61a78cfc869c2355e29f0e186aca7a996cf404869e2809c26897269aec7299e5c9e280b7422d39484e532e8a8083552f4d4d51d4fe1b2b))
(b 123
(k 0x5ba145495a409ba2e4ea5ba5409b42d5cd743c816daec395069ca82909ea78a02314ad2de623159e8d)
(b 165
(k 0x18b2529d012ccbb36c0ceb330d1a5cb3c7e97627ccf3f5014c51ab7)
(b 179
(k 0x65cc4db09f7296a5ca72699e26889acadb6ad47427e6270a5265972789b6cf0fdc584c53ed53450132d1a6d9763f4475a26aa628d36cdd2eca2b7)
(k 0x8eadcf74c420b2b70a72659ca7b97680870a34d5406a66d9fa3dcfd4c65297)))))
(b 214
(b 146
(k 0x9f7ab7c7b93e8d4a4c5244cf0ab6f9aa639220998f92edf31d720d2ab2b4c331cc567a541a6ad2e506172ad2ec994a94ea5)
(b 114
(k 0x27cc33d4d52acf131cd734cd1252529252cc3d1552a53ae44a9365295a4094e21aad56ce2db)
(k 0xc96f94a56cc4f132c2964a989c27aa523dde29f15a7899664a4461a6290a227091694a723b4a52b5e2124f94e58acf)))
(b 238
(b 170
(k 0x86ab4df1d4b733c2ddaa7898a65a52489a280a343c53e7a8d53d55b6792280863bc4df35cd52de622848b355b695)
(b 114
(k 0x4c50ab9ddc80a1a7acfc1b6851b6ee13e32a146d9f92a0d2b927c5295adb136778c24ca7269cc47b8b06dab64a7b929788d536d293d6635b)
(k 0x628ef6529a9887a9b3b4f532c2955a7a9dad51ca7a9e2c9)))
(b 196
(k 0xf13d46d5bd0d013eb7468d46d1d7320ea5b8cb99488a72dc65528f512567a7a4f9221e3259f872b1cf54a4c598dcd0d4ab745d91a7aa522527a8756d92218ead2de625da56e6fd)
(b 118
(k 0x534db2e4d34a4252df8f9ee78d6cb33b49123a8696e94bf413ed536d5a21a8d36c915b9be116b729cd3529cb2b)
(b 70
(k 0xa56795a6398a6496e8d0914698e6485cb7d3216e41973994049952b742456e5699e16a830cf45adcc95298b2b0b99591652a528e9de6496ebb)
(b 193
k0
(b 58
(k 0x6dc34f55cc8d17648932dd69c5d91a7694a7ad6c1aacf2b4b7468da5d97221b0529d4d2dcb952cacfd)
(k 0x5ca0cb70b58f856c346aadcc595a34ed21426c913a84fadcc9204cf468d2116b75350529d4add3f48694e2dcb9829a620b0d4c4f534d06bb)))))))))
(b 112
(b 196
(b 194
(k 0xf6e131494a226d96662b7c46a1a76a2a5299f1d21a52a2a6dc2430e77c752a4694a06ba561b6f295665d84ba54a502ca7daa6da34c72ed1731)
(k 0x11d43c86a629eaccef1ee8e97322c6198a1ebb5ed373b4223319c8f5245153b4cf8e831d4927dcb31474f5425dedd0b9c3d4d4a84fa72d50d54abbe6268972fd))
(b 200
(k 0x459775b52cf74244d12ab1b741c2df9588a78a1a7ba628096777)
(b 204
(b 194
(k 0x98d04d52f422e5286a626d9ab1d2522226dc350198a8a0f72931c235966dc363b77)
(k 0x4c4166f73564a1ea98ae72508b6dc04f732ab4a528099687c363b6b23a1318eb6d16c194ebb031cee5ecc5de9c94e7b8869eb990954f9ca52dae3add))
(k 0x10d95895c355b4a4f72ee1e6e9fabba976b))))
(b 102
(b 114
(b 197
(k 0x4151e3b936db2e4d33541933f4adb64ad095c93e95153809a697a5659a7e83)
(k 0x3247b1f1068690d6d9a2949a777192959724c8b969cbc56aba43a0a8a93e21d0520cb329d72df0a34be2a4f9363252f4fc9b415b6539c2f705aca5b66a9a6bba2ab894f1d))
(b 146
(b 113
(k 0x45ce4a734c319a625e90a55054a516408ef310e18f94e959315352580a4297b7c32a5e12b33cbd374a9aa449025493f09)
(k 0x13e849369557b2cd33dce137ca72acd533c475166a9c24f822dc28329c9b2aca33559eb5))
(b 194
(b 232
(k 0x105174f94fca747407e7e82dac6d05ccc69a2e5312be5216acf2e4ad82a3a650d7474d3949bec1064ca67ea2844ae5116f877c7d2f326121c29136e3a4d)
(k 0x4fd0f56cdb4c41970150531384d59fc7436e3aa699ea28cf8489127cc9065e56aec3a54ef536632f))
(b 90
(b 218
(k 0x3dd4e9492529e3a82cfd7703d60d9267aef370f18aa229c9be96a428ea530f09fc198e5499236d824a9665947b982949666497c2cd9e41cc479256a71f)
(k 0x4344c64a59cbcf73e55762c59a8686b168786dc34a7385012563b3f))
(k 0x2ccf734cbfaef1d1660f92a60898ad4af30495a9cdd571634da82252d4d8d3124a53c74efa9c7c419665c996578b932d4e3bd820f567ae4cb4752b2f)))))
(b 92
(b 196
(k 0x4742bd2b4b4250d664ed1745c91a8e89a608954a5be84cac37d72bb9ea37d1d6d9a2fd2121cac95a95a53837d92b9394d335d2a12ad32e4e132d5edd)
(k 0x4ac37d7746ad612acf30509958dac1be47086ebc48d989b67a8809c2dd2532b3d5be14f251a6dd5ad017b8dd52d2b08db59bb298ecfc1eec9a9b0629c4d25553a5840b065737))
(b 72
(b 127
(k 0xab094b763ea9a1ea5a5e7ea56992b421ebbdad1a1eb1f3152943d771b6a6b1a5eb32bc4a48d1b5638f886dad4b375114ae7e06ecc4f79faae7ee2c15e6d7e8b92adba59c7ea6252dd1b4af3d65e95)
(b 147
(k 0x376027e91a36a1f1f0da8ea86878474c54fbd4d13c4b936cb30974a5726d91b0143e3f535ad2b1315d9314845c98a4bc7d1d4468a1725dc7cc57a93f3dc27d765cc7d0117660a6246cae5377)
(k 0x256ed394d12ed4543486a5614d86ddd4b8f9122532b2ee5e7a9db090ad7298a659ae234bb29da20e54daf4c332c2cd1ad14f88fc34fd3b5b6f7)))
(b 62
(b 232
(k 0x86a3a8f966ad374176e54198a659a214ebb6dbdc4c9fa27f6b1321acbca9c7d1a9b95ecf)
(k 0x98b1e3e9484a59f0f4c6d69ba5e8d05aa84af2b6a6b590a03d532b98fb7c5598ecf4251d4ab744dad697a528ea12131948e35325e9529dbebb))
(k 0x814fb04af214fd37417ae16fa12559311b653a151d19536bb))))))))⟩⟩,
⟨⟨(b 114
(b 141
(b 102
(b 197
(k 0x2be9b40c652f87c291dc206be4d0b322d1e3d8ef3b414b7024a5d92569721e46926c559544745a5427d523955a4b972255367d)
(b 153
(k 0x90d1d0d2cc2b52a5a8ee4d9069917256a3e97a1a7d)
(k 0xc922eaa952b4b34ec2033f45a3e569f48f9064592a22dfe21ac940479474ff5548b0a34ca3a6484d9a5169517d742772b848f7909ea2e4a926d1f7fd1c0eea75c94670a028687fa551705)))
(b 107
(b 179
(k 0x951364452a5bcc4424de459c48343c9b887b8d1d9db06b5a5ee5)
(k 0x23c9b29c4c53697a5cd547429d1632845a563a979724ad0f47536c7045d546f20e121fea3d25313951549e568ea1e1070922c9b39642e3))
(b 97
(b 179
(k 0x12b4a57760d3b0fa4ad2c80a3a5f23ae50fe459c52f0b55c98e6b812592954bcc50f)
(k 0x10b3b1c47d1555c9c25525425d723d9c66707d5745e8087da38e2fd07d5c834a5ce34aa2c256b928dc60e70122d8e06945a552f31))
(k 0xa4b1c648265ea3eb24954ed054bd7268845a9ca32a58edf434405ae5396a4fa1a38d2e21ab51947d1849535516b7))))
(b 113
(b 102
(b 94
(k 0x4347ad734ce31ae04255439be56994155ea4d9c6811247d0e6339160c621a0c8b374970893625cd311c922c72f2a8fa6908892455458671fd32538fa79)
(b 82
(k 0x40a0c511249b06aaa60a88a8e979361aaa926e773f29c829063f9522494e20d3621ad326dcb77)
(b 70
(k 0x12912180a567283c9761e7a85acc47f18c144be989543daa5a683)
(k 0xa7204791dc26d323c8ee879662e9aa08e129e4b314448532209547325e878825d205073b1323486b954e51750f21e6a9c697a02959a5064d))))
(b 97
(k 0x1e9c65490272dac14502348522c8c33b25230cd74ca1e72994187477a90e869aa6b90921d313d5c63d58e729f412ce36b9be7093e72901638a3a7edf31ce37a90295)
(k 0x1f4e3072cdd2a549328ca12288f6d31214a94e2f8f6d121a4aa6e2891e41a42d512150506538fa095517165f14529485371f4c764a5e1eac9255351f4a929dc6df)))
(b 99
(b 133
(k 0x1867d1314da123d8fa27f0f22d6f0d0fa3f9161063eb0d3643884a0c9b254e54541c536729f55ae31868696ef509da2c3e2e92a3c849394511e46326c4d8fe54cfcfaa5)
(k 0x9528cc707d5291671a1a10351c753f1758e7ab94ab1311ed364b97a45a1a5296ae1))
(b 85
(b 197
(k 0x90d1ce105ac35aa72a8e97cac1c709294ab6a9ea639bf010d55595a2073731c811445dd3b81a5e95a42a3a94e372a02d3)
(b 204
(k 0xa3bd4b531cd738c26e3e8695645b544361ea3966459a67a8a722d193d4b34344368297b4d4ad12b41951634c955696e3dd0d43d2f3e9eae5)
(k 0xf50b532a76869ee2de5ed12f5090d352b54ad38c43e760e152d0e8e2b65ee5)))
(k 0x28ce13d429cf65045e94e51c852f42453b8453bd4ced112a5694ad5)))))
(b 82
(b 194
(b 179
(b 153
(k 0x5ea6c20b3f20d8e8aab4a52cc22b0f9d8456132f49d4bafa0ab9)
(b 129
(k 0x13f5dc9b1b6aeb2c4857248a5f114549fa4269a1282a2b3b)
(k 0x989ae84a2ad544427eba94a2a84b2c25612212d52aed7548fe131c093ed7425967098e0bcaa67ebbb5e22b90c74d96e24e4dd7d2f12f88a535727e87a2b3b41572db)))
(b 125
(k 0xc76d986a92dccf454e13244251276a4e8a9d28792e63a7c2555a5bb448a9c25b9a214ed13849f5c95a72992a5)
(b 197
(k 0x26cc33151136c33d4ae139418f779385cc849f36e8e1ff219f9caa9)
(b 107
(k 0x14ac937cdb424cf34cc738cc339454a6e72a7ea292282a22d1)
(k 0x52b844d98664a8eab9a288ae4e50a31e5726d992889cb550e14f95e6394aaa8e167818b197fde51131d0115280a22d19f9ca18eb92bcb7385b68b)))))
(b 124
(b 146
(k 0x70a6e90a9a1ed8e198d2b91aa6287ab7d3532d3f485725198e6797a9f)
(b 210
(k 0x55e1b373e54f1523884dae4a92965256a7e4a4f531d8b7747c2e6ae54a6a689c2528a93167f4706dc353e6b97a629a223e4dae5ea5680f572a3a653f4488fc851136d8e768a32b54b5f)
(k 0x1a2ad1524f932485a2b9)))
(b 204
(b 202
(b 129
(k 0xf30f1728faaa3c89f17cb32b54a65d14c301f5297a4da3a172692051d4a92221e1cd8552c70b37b94aed1ca485575361e5285bb94db8ea030d)
(k 0xa5b1ced295310df809c6c30a2ae4894f90e3d9026695ee13944861e8a9a64554b41531575b62dcad454b934dcb0d))
(b 146
(k 0xafb563a5ea030d2e4c50af629965b92e6a99e5eb8414738d6e9f2e4d37a996709aec3)
(k 0x4dce13fcc32aa8696e52861bfd0d2de3aa90e586816ee5869ea52aa63a76ac75f0f58f9c20f936889ca1da7ba7caf204a535d5347)))
(b 104
(b 179
(k 0x2bd4b3a44ecd34c6f66ead680cdcdb296b885ca94d1355a66da032747448515576770f)
(k 0xf68798cd753414b0f1ee7693a8eb909f7198e14a63ceced689cb35296b88f52668e80af69d91587b8424f1fafa6eb59ba8e91f64d3137515265771d68e87887ae497224c72953138e7721))
(b 94
(k 0x37c9f4d4e332cd731c529865b9fa59872ceced3d5214bd72d126e4b9aa4d85ca97474dd7b7a81eabcd533cb74ed4a97b8457e4e1731f4769623f4b4dc87a2a709ca689b73b2cc52a127acbef70d)
(k 0x10ea327cb309f59b448926c112b928c9b689424898a5785cd2cbd708b9384f5344a12458681))))))
(b 146
(b 94
(b 113
(b 124
(k 0x3d68e4b48433daa769ea29af56faace30df808d27ab1c4c53f484ce719aa65a127e9029f)
(k 0x28f310f56f932c327c09b4cbd4afa3897809969ba56e10aba95a64594e222d329d353967e7c8a6bd5453e6d695898cac639ea3d5315254ad327e5f03))
(k 0x9981a7e93a2ad5069c367e65b1c34dca13731534ad65a2aaf38431d5e529564f9c6679031bd016a9c2b70d33a95e6f915639c2262c9384a74f99ec5064aacc79899e4fce3354cb3853e699aec3))
(b 102
(k 0x4ac24eb54fcb713169a528294e5bae4cf45c0d214ec29d9609f6591698cad634056a558bbad69dcad015cb8427f0d5a86534c895c96ea9)
(b 78
(k 0x14770cfc99244116df34eee80a5eb599f030b980922243472653643aa40f59ba426393eb9315be699426a80f64fcc5beb91092fb548b13ec55a99624429af56f97c9b1c52931556c9)
(k 0x13f57a04b716e6792229d3f0316426d7a6296ea918ec9))))
(b 170
(b 94
(b 179
(k 0x1b70f1b727344f5454f95ed4b0db879ea939a357)
(k 0x2e4a9324d11b6619925c913294d412764d7e4225f0f4052734d1181a8e585154856b55d114bc51d5adb68b1c93853b0c9799eb931e065495ea39a25bbd4e3))
(k 0x2641c6b987a8ea92444d))
(b 194
(b 58
(b 102
(b 125
(k 0x810b76d9c28b2441068b29d6a5bb443395e569724c92253a8e950338bcad4492ac9)
(b 111
(k 0xd12b4c919cdb3845dd2f38606122d564cc44c5ca709aaaf888cfd4b5051536da30d)
(k 0x90c3428d9e6395a25ed11dc36ed69faee8b25ebba7e7fa1eb5a4e635c99303081a2cad25572649fc9884c65e9b9c6952257270966e5)))
(b 94
(k 0x172db384af314c73453f06dd5e5f1149c8496e9395f4fc31d728693244d5caf35e22630f64c9ae5b9fc222c7224d1454e356b9419d56578e6349226b98e19c8b1156ecb)
(k 0x264870e244b8469324d119268ab4b7)))
(b 94
(b 107
(k 0x9f3b6064c87faa54a44b54c737ce316b8194a2beb9869c6db1215ca1e44a2a4fa2266b440ee5f224e35c9274fd3727f2f224e3639aae5)
(k 0x14a88843c0d55444e562d1671ae4c30316af2f4fd27818e26195751d5f31553310ab599a2639862836b1fc486bf114246b96eaf92284aa497922e55cc344c96e4b99e7198a4f986cb))
(b 102
(k 0x18ee50ca6a8ee44ae4cb0d55c96e6d889659669f09f448ee598774ed3122d6a5bb8419c624593e0f8766388b11606a0c6732c775c9665bb44355126590543d726d96ea9)
(k 0x15a910cf8686a5486a9ca9f384d12a676b322465))))
(b 174
(k 0x915ea64b72848e85565e9956a025496e2dcad089aaa1ab932e1e950b969aaa80856d2a54ae53f33cad2de1ea525e8791656a627685ba950d9f89952e6eb3)
(b 204
(k 0x66a1ea92dc21ed1569864f9da5b9c69505ab861e86a425ba942a54a17a9f2acb5294b9869c6b3)
(k 0xad294c7314ed32da2242ad6196e59884d35212cd1543e1a9512a29532ab99a0a59be75666982e5c361484db534e34550d87922a9)))))))),
(b 182
k0
(b 218
(b 98
(b 180
(b 112
(b 94
(k 0x1a5629301f348fe3c8ea9f037ac452af049964ea065c74535334952c7)
(b 104
(k 0x314850c77391a529ae6527c48c8b6394a329d4528ca5d)
(k 0x8b98a95471d41d5de298ca18e52c74df25cd93dcd3531a2919164f9821ce8c9df374be7e0de6f9ae689a41bccaaf08b639d422d8e68a341def1a787f30475235be08f73bbc757ba4ea659)))
(b 102
(k 0x779049b045badae7199eb14a420c1f5789a3c9125687bac48b26d021eeb154b1c35ce73648b5892e4f95a4fcad27c6d2a5aa6fb04b3)
(b 192
(k 0xc513e638daa6a526920ceb3048d162639567299660873ab4f7306a636a5433cf7254ab3acad306a6810d92b63237cb12b49b54cbd73829b149b254499d431d8a4a97deea9)
(b 72
(k 0x2ae1b1b4989ef2312a639b24c4f746523369034f63c1372937cad3de7e2f48191858bdcad4a9678b0df6297a8392a7b8cf18258bc4953840f9d6a692af7a795b53)
(k 0x37d232b4cf1521ee59204d909b17dee56aa6d63682fa62a9918df54cbd2ccc12a45e9666898e54bdceb2b4834f)))))
(b 176
(b 110
(k 0xb33f58c6d06936c9ca5)
(b 159
(k 0xc12b4cb33c4894a9f92af7052b2e3a929aa6899eeb37ca9872b1cc1234d111d18a94df9fa6eb7095304b79f840eb6a727)
(k 0x295ad49c17e4e5296f5337caf0639a55a67ac63054a1829f3456e6f95f3f18e5595e75982589965e92739cb7314ff37c5bb1cbd33e3a8b)))
(k 0x2a42c5327598a5298e292f139d25119a9acd3993be5473bd2f)))
(b 180
(b 112
(b 214
(b 167
(k 0x3c4bf31c2fd3e792a4c325c4b91e5497ecb02480d8e1e966ad)
(k 0x1df0730d3d052bae8e71c641ddbe8a91e5693e2d8295be8b23cad27d9e2fdc6f1024ab52a4f9866895233cdf36424a94eb458f249dcae7))
(b 94
(k 0x3dd3d5151920e78ca472cdc27d2e5298f3118e45a524b86594c7931d4a98a6e59cbc0d58e5492e0d86f94c931ec63916a525cb324a6f47)
(b 104
(k 0x654c4754dc0b1743d07c2139c315374595a618caa18ad7b873a5cc338c6531e6383)
(k 0x9897cc11346514a6c9a27392e65878a949345d1c27d8f9b878ca5395ec49a629caf66fcdd2fc1b3259127839ee8c84fa949731e6303))))
(b 102
(k 0x92951364192a39c2995649906738de951dd5a1de8133caf45b1cd532427c3e459b239c9f6a9bec1064ca59e4f95236aa66c95ab31e217a0a709ca37ce33accf10705458ef415196a9eebf)
(b 192
(k 0x2ad8ec9254c10d14d97e6c99e25d2ab332c30d4322dbe659195faa43293238c4e421088ca16902c71743d4a91e7589a59982ad)
(k 0x26d8e95324bf3044dd2e568df26cbf638a96cdac12b8b54d566084bb3cdf38ceb19e4fb656608ea62c7c591271a555a69))))
(b 176
(b 192
(b 110
(k 0x33d3e9f9166d50cd72b41c59e629830319e95)
(k 0x1057399ec735cc10a556a066398630863b94d917cf130d2a36c74083b2b952a295826899e61832e069faa6e55bbbc0ad0da846d394c19f8e2142f1394ad29606bf))
(b 112
(k 0x59d0c31c92b78d259a550315a619960978eb2ccf3acd977877a949f38cc7364a130d7e1a21f364950497bab5661dea53953940c4e55a7798681c75173f)
(k 0xc12cd634bc5f906518ef568da6793e5598650a454715a196952bc8333c93344ab40dde3682568eb1b1c24b05031b516082dae7e51224a13055340d7e0519f87d66a5)))
(b 174
(b 192
(b 226
(k 0x569ee61a331d02553ec756bbc29582c9097729c28c89498f317b80da85e20d25d0f439134a11254abf1196f95a7b9e233d4ab3)
(b 214
(k 0x3dd2505f6b9e645acc33e4a7998663ce417ed7365da729c2072d973aad92c742957e18e9556871254d9294ad5988ea62110a224acd6eef)
(k 0xc7474f330cd73842b5de6b9bf194148ea725998277992f701565d2952a3298660ab40bae59293eb7778a56493262898c14cb22d39252888a5828daf10e5a69e26595a1cb319ac957f83)))
(b 200
(k 0x60cc9134c154c49706a5254c52cc1ae28d4c42c7b06b7)
(k 0x11955c3b6eef94951d15a18b1d5ad666487ba0cc94750548856bdcb32fd0517e56a0a0d5c1ac6bf2ce4a88cc415a952ced69499245c754a1df454a44c53e13192bbe3a13f313dcad59d4d6f3f)))
(b 192
(b 158
(b 187
(k 0xa9cfc812b45ba72529d66b91ea90f16793e619aa729ae18ead2dca53959695)
(k 0x62ab4b758ce526412aadb884fab4b330529778989b4d75f98a22c5f96e529d66baa4811e23bcb33155a65a568f194e45f859adc653bc835490267856b3ca51e2c73dcd9314d12652b11))
(k 0xe52ad2b1d2956330d3926454db29facc4657e52966c9))
k0)))))
(b 158
k0
(b 98
(b 190
(b 234
(k 0x5bcb4e53e4e90bd74a64609c66382c58e5ebde0e52c043de7e4aa0a9482c8e441304df3643657a56afe588bd83956c615ac73054a1164aabc2cb1cd10b3072949f5baaf0f)
(b 180
(k 0x6f9ef4f149789ee3dcdf2969ebfa873f49c35d3f7599e5e8b17b95a810c16f95ac59ee1eeb12b64e66a54569b2b1853dee9b50cd9938ad3acf73054aa9)
(k 0x29e45a7a839d67b9ca4650723283a2ca57cc7429552990817b835d82eb31ca57c95301)))
(b 180
(b 226
(b 214
(b 192
(k 0x1f46953c18a7d0f475a78b29d43d9b882b9aa54341c1f5823a83e983931d4824a87a81)
(b 102
(k 0x106eb15ec70d7759bec133cb3)
(b 212
(k 0xfa812b4c524d393442c5aeeb0bd3165a54982df0694a8ea75872a7d3923434b449937d8af7)
(k 0x474df62d0d01435290a3bdcfa2a8af7581f5be9cb1537434eb8e85997adf2aceb94e2c1bf2d4d692b0a7e3ad49bf87b9d7214a4df838810d93ad5e4c9f48d2544a5626f97a5699e4a9566f63))))
(k 0x36479aca5295160cfccb394208d21833f3ea9e414eb52a05270c58ea4e545b22c829502c1759c2a9))
(b 214
(b 167
(k 0x8a59154951f66f63062ab4bd2cceb96e2c56a9a2fa942e361485398a94d0eac5234d160ceb968c54866b4f069688b13443e8f29f234c72293d53d154bd074dd2a5352f4f5210b097e6ec5c54b2b7)
(k 0x252a4bc458e526086393e68bc4e14356e62b6416e8d39e92a1a9e9e9c286a021cef160b7d071ae70a0e2de1a8084d95f2d4852f739deeb))
(k 0x13f5b94b833ad2145484a7f2f)))
(b 156
k0
(b 176
(b 214
(b 234
(k 0x3bcad4bd4926ca5435291256b9de90bacdf1a2729379c815f37cace65286863a54b12949f2f4ad0bcadd2652bbe42f7)
(k 0x4968aef1ef2137c693e43963a35d8b7588eb054a489be14ab12f4d131cc5245ef3f0e5639825296218ef78084ab04bd7796727))
(k 0xfad76098e5ecfc2963a75bbc5933d5551cb3147948679be59599df7b))
(k 0x2c31d41519)))))
(b 174
(b 192
(b 102
(k 0x21e6091682ab51d404c90ca6b8be5089226864dcc77cc65223d0f82afc33d92b3)
(k 0x64bbd56629e260b7cd919e7a92e6cacc37e62618714a52e1f2df7a9ca82847acc9f6c8a32a4245e27b94661a858ebf1ee929b2828f620ca9083e2caa9550d8ead))
(b 206
(k 0x37d7718a8e99ebbb1cd908ecfe62779666cca5050ad2cd127a9be3bcc16c9a41bef58ca4a911196fa3a23a5b0c7b1992465df3194a1e1318ccfd2f43e0aa5)
(b 196
(k 0x4a566f75bc16489599ca42b436316394a441559287859d8e0e4aacea5)
(b 204
(k 0x365254157343d8b0b9a95632ce4a87bdc2e7255f877ca4f73961e8c833e0f6327cd708b27e52a559cc42b5cabb9228294a9882b58b310c994a9495b98a5525070f7949ea6c9df31417171d)
(k 0xf194e2d07)))))
(b 180
(b 206
(k 0x15592549cb631314b98e549b34f0cf5f9d66898e6f9865680967ead28d022fd9221aad38cc7364df549f437cc730c215496683c9c2fe0a1d6c1408a3afd5273833afceb33d92a5)
(b 110
(k 0x72df4357e7d09f5f99e19f296f9a2592b45756537d476798a68a4e95)
(k 0xc7a79825f95e7d0796397ea51646917e6394a6183958ead30d2a5507598a7d5495e2c98631d293152a18675abc8310d57a54ab8b0042f741d5ac74a84a949d60f8b26098b73)))
(b 156
k0
(b 124
k0
(b 104
k0
(b 176
(b 214
(k 0x2b4659563bc8156954c30afaea42499f27a9be7d244988b2488aabf1de4a9eabb9beb30ef31d5e286816097e59a942e71d4a856a05822857e2556727)
(k 0x7d3bc5fac61cb271663a6892754565295de61cfc474c75295e61a0547))
(k 0x20abf30cad)))))))))))⟩,
⟨(b 112
(b 170
(k 0x1f5bf2b2c4a72fd1b34577037ea6f55d92a95c1d030e3869be5397e15f075d9632f0d93dcd1838ea58a2a54a565c99f4706f952c72ede27196228ed14c47533def0f)
(b 174
(b 159
(b 197
(k 0x678ca83a6edd09a46a52abcacc1354b32f4bb56c3742222a1e0bb0f9b9da6aa9683e0c2972995ade20ee5b98ddc1b2ec9cbc11ac72fcb133ca52f5376eab68d96753)
(k 0xada3414b2b2355bbbb065ea965da363c50d97b7ca5a565ea3709))
(k 0x45bfd1533cb343c21f5b46d14dd167094052b02565eed52d8356ce57fa0231d0f2b4cf78cc4809769ba0e539ea74ab68d96622b5387a5ea5a56df))
(b 176
(b 159
(b 194
(k 0xbf4249d32cad434d103bb1cad5797a719ab64e5e86cc55b)
(k 0x12abb37c578a2cc539545334540999deba8b5f9c2df395ba87d4c2953a1e277254bb09d97b45ee18e5dbc4bd2fcdd6fd6d0908a6e8fa0ea9d4a8ba2894a0d295145760dd6395a5ecc4cf37e7f4b))
(k 0x8d384b13d4dd08d5392a0eb53255a26e8fa8689facc95a597e91bdd011536f817f5399a86df2d4e37aa128789fafca743d230a3b6d4e5fd6c4c57f4b7baed2b))
(b 180
(k 0xb26fcfd2b18b56ce19892a54976918e795a8aff424f113f91854da33f8da5e4a846d1c59077c54b23c94a3aa375348ca9a3624659174754eaa4345de70a542b5b69196a9f9de5faeeb6f7)
(b 186
(k 0x4c51ac1a7e26258c34d1afa8e7aba40fa90d9cb17484fd2f3e856cee8da9ba52368bdcff0a9afa6eb78f7a3ab6aba560b27d4ae5e0ee68bdd319f87ba35314aea6ef)
(k 0x70caca72fc2768e5fbdd093c4ed37501))))))
(b 102
(b 167
(b 186
(k 0x779a32f10f91ace3eabe609c6810b16661eaf8b19790271cfc1b50f7788fa1eb570902869a35308958886afc894047d3bcb334d06a909a8788fd4d233b52f57d066da52c9)
(b 158
k0
(b 190
(k 0x40c3c2d55b709a26d435674fc952a50134cbf3244d92a5f992316c93e4bf3a50752d061a30f2fd2139ce136d4ebb)
(b 210
(k 0x13f384538a0cfdde5997e979a2204e12c4d10ef5a982598be3bcb53847b5395ea68fa6da983e9452f51d762c4bb2bd2b07)
(b 218
(b 180
(k 0x5f01fd7e569968ea689d2a4bb387062b4d1274e12e2bba9a0c20d92c199e97a422ed3f33ce1a99cea7083689967099e95)
(k 0x5391a709527c8bf29cf95d9a24ac7c484bba38bb69841aed7e59a5e15e40d1c4a93a36d4cbb27f2f77c1cc9))
(k 0x8fb168339c9b4a53128e4d97f074652f36c176d126294afce183b748d))))))
(b 177
(k 0x77c1d993e51f48ce943ce712f3bd433e4df41e0687b740835dbbce139cf54d4f98399297a6e768f514d699066fbc5293b48392a4195aef81d2caf9fe73c6c73897a5295161c397e7fd7d4777ae32b)
(b 147
(b 168
(k 0xd30337464a7e81d6c326b66ea52b8a0ec1abf430a734e06708f16492b4b0f13257e689c24ec8d0f)
(b 174
(b 161
(k 0x1de7ebf2350f097a628329d7edd32429e0e64936156d34c40ee699fa5e91afd06bb)
(k 0x15317e538eea6a5e6dbd49526cc943cff4accf0836899e749319795e9fa1e20d01534cf4c44ad06699534fd2f33e632946d7eef))
(k 0x1c277c6cbb48c95a1eff344c93c4953d407f9a8cebf1065fae2f1404e75d9c295854d4568aeccf2d44ad06539762968356cbb5c48d4ad4da9afddf07)))
(b 197
(b 174
(k 0x4bcdb17e5a8a1be5a6e535ccf38426ed35f98e96bc43ba52087e0d2f72a52d315372a5297a96c72b50611658ca48332c952b59eef)
(k 0x6ea7e5dd2d7e53656ef25495aa66c9da91c04e710f9492a2bf1b779c2ff10d729927f99e8792a919c2f9))
(b 194
k0
(b 137
(b 207
(k 0x1dcf93d4952c4d5404b531ce938cff1353d4f9699fe709c75b3b40fabb3e431d76f151e0e0729dd0653b4ccf3fe06709c74b2071b)
(k 0xe53c52343d0139cff029deb0d83a2a719ce7fd2ced1ff1b08da9c956395a8a9ff03))
(k 0x40ced086c1cc9a5a1e1a7372fcdd43c8d81bc4e33a51b04ab74814fe0e7f9da1e3294be062fe36ef)))))))
(b 92
(b 167
(k 0x34454dba9f9214347d2fc5ea2a689625fbbce1a5c1ca9324e93b42b6c92c4954355397a72fd036afd376add291a5e64abf1b)
(b 177
(k 0x99be42560e76877b04dd254f53b45d818fb4b2071b071b25837ca5efd058d7dde769d32b)
(b 147
(k 0x13f54d2317e6eaa6aba3617f29979294dd4b4bc9548cc1789fe5dd374bdea46d2b74c0c7897e95895ad54b37422dbaada96bf255df070d146d2f4add2fd0bd6892a70992f9)
(b 137
(k 0x1c32341cf52346997e5a9fe4c853cfd1a2ec0c7d4043a6027fc6c68a1a7f9c6fd0e97f9fb2b)
(b 127
(k 0x3f5f2c92c507384c1a2a8d894a352f25606ef39c52d2a7ca669ba7e74a46192dd234f581a367095b46c375e245957033d5df45)
(k 0xc7394d335c252d781bc4ff1fa95962e32968d9290c7434ad46a0c89304b181abeef))))))
(b 82
(b 232
(b 170
(k 0xdf4d94e7ba8ebb0f78a99e6d8d16f9c67fc7c7ba1a1b6f72e4e95d99e424f764cbd2b)
(k 0x21aa99c264ae6f90df7a9c217edf77877ce5453d4813e6a69081aef77795e7c9b25fd4c1a5be5f9f284aaa988bf779c21b695364e12fdeebba58e537d0995c1ced))
(b 242
(b 194
(k 0x1c67fba4e73bccf41c21afd51cef3fdd2df1df09)
(b 186
(k 0x1c2e943d5706baf4e37b9fe7acfc272a92fd093d42f5eeef3f5d35f3247785eb84c52fcd77b9da7a9fa1facf36d9347)
(b 170
(k 0x87d4d473240df8ac7cb9a9b450d)
(b 158
k0
(b 176
(k 0x6fb84bf0e157881284c12b453afc95779f34b50ca394e4a87ab64ef424e151e862fcf53bc4354e709ae569b651bdea6bb)
(k 0x434ef3e515a98af4353f2ecd154c2fe7e67bbc689929f97e67be6971f0d17bc3cdd))))))
(k 0x2bf0754c3be8e7a8bb4fcbf2bce183d2ced0df43da283a8664a1afd1be7aa127f99e7390933dde70a7f1b)))
(b 72
(b 232
(b 170
(k 0x34da29d2fd034048d0cf9797245932206b9345a6951ee9791645426a636ca1a849c7072e5a63d51f41d7ebb098e4d338fa860c778b3cf797b252b)
(b 194
(k 0x16698cfced395232664e92a5699e84c1d1f)
(b 174
(k 0xdf03656695578c15f82560eb36fd2c1bebf5795a4291246932dd0f94c61a09583b65e27f9de4b52956cdb4bd23455313bdbebb)
(b 158
k0
(b 176
(b 114
(k 0x17f0d37c14b4ab65a629d7e4dbc5554e4539ce63886ce55331cd3485be71a12f5246a98bf2cc9526e96f72660ef53194e32f5be7ba5eef)
(k 0x9d77cccf93dc6d4bd2350c3bd7f37d3a5995e3dcd337d0d2cd2b4b))
(k 0x11f0255669d17ec9ad8cf234dd998a9a7495486469f89fa0cdd0f798d6d991a65f9a26f9eb33068b25ee7197e106c96fc8d76f9404ef))))))
(b 190
(k 0x262f13e4bb21a819f268b643fdc295c24435fe819762064ebc5f2df0d1a9a0286a7e5fa1e648324a77097ef943c3454e5fcfd76f7)
(b 214
(b 167
(k 0xa59de9aa530709d77966879927e834662f943cdb455771f)
(b 147
(k 0x1e2bb43c2f53a469314cd294052b2f53926d77073a4709ba4e899a53074557687be41e3075da06fd)
(k 0x2070d35c3e576e308d83bbc83a06709d2325fa11b3f47d073f66295b3c14569aee0e87841d315dc35f2709da74838e2abb435fa73a56d9)))
(b 220
(k 0x70d6c131ccaee862ee970711fa5bf4e93b41c277b05d31b14b839fb2b)
(k 0x1bebb7caae87ccd03133a5c1cf71fa368a5c1cfd4a84d5f3315dc7c206bb41c9d6ca363d50346d013e481aedbe0ef94c0d0141ce34351b3fe6241d4b46def3f)))))
(b 170
(k 0x192e340c514e3789b7093d43d59281b3c7f82ee0ef14bd0d3fda671a02a3b640d36897e64d4cdb8f92197a1af7)
(b 146
(k 0x98a66ef424ed20f233252f4fd1f50c13f779e3315f88d264ed3e59f03)
(k 0xd378be4e90f13be0e81a6e8fa46749cf093d4254af699ce74853c34f5819fe41d334b51521ae33fdf2d913f7c8a73e5294fe464ab32f7)))))))),
⟨(b 114
(b 113
(b 151
(k 0x12744c4d96a64a2a88cfcf113b92a2a879ce26ce58085fa6d11396265acd48484dc4dbe3d83cc056a5fa2a42501415cb2b)
(b 214
(k 0x29c0b59ac65114054a589ead325cc308790a0268a327ab9c5a94a91b7c47da25a9866fa2315)
(k 0x29c4454ad32fcb325437cfe29db24392a3d91e3b9ea72d0410643b4cad29d4a3d9ea14b275ab5434cb54c926569be4b8974a8973eb2414b5d6f90e2ab137aa6272887b9db24b9629b)))
(b 155
(b 202
(b 137
(k 0x38d27210b58e87d2c49b90c3cab3844e6427092e558ee6896a58a3b15)
(k 0x6b9aaa7161618f69b2ac346028ea2a5a9a682a5cad0f726d2e438ee6a94e9095a6996aa511d26cb547d05455a284a4270864c25531dd1526daeb1061a4e425a826d872b84a2ae3))
(b 102
(k 0x22e42a72b4c10b5589ea849fed337c43d6a349fe256c13dd1f90b641de3e3f96a7b8969ef6b2b67bae2aba475387a42d1)
(b 192
(k 0x9fd2d3356d6b48c8fcd447646add241c6955ad1aa6cad2123a8ca5690a4611b61809c753)
(b 82
(k 0x12908b4b94e7ad4ce32b4d908b539368f95b2b)
(b 212
(k 0x11d4853506cc16ef335052952c1b31fcc92a2428b6091a316ad1e6d72b041456562034d8fa42182790d158936499543deaaa19e28f9a4b52361f53)
(k 0x6c9824751947cf599aa623ae334c29e42d99187ac65090a77b936a9c8c3d67aadaa71f0d7a992e719a28a99a4151547c9b6ccacd377))))))
(b 85
(b 190
(k 0xd734d4c9b354ad294a994adf36454d4a94a028892e6ca26d3080ce4e534e6a959ee2425fc4d01a4a22e3)
(b 204
(b 151
(k 0x1254857f24b0f4552b13b9aa565ac0462e6aaf81e716ad404d322e7713)
(k 0x12979986d12b4bf15387a56808551dcc958a26d73d423f534b9575296a7ab7cd90d2528fa223354f4f7406a6242a56aa26232812153b44c34a9592d3))
(k 0x1af2b3855332501364d112edf222a9a568ca42cb9214d4e389b4c57dae6fa267b9864ad1f3c5113dd3da99b2718972b4d538cf115ad930e7715)))
(k 0x4bb5e3e709aa6f9c678d4d4330cc5c8d4b08fd4e9e6c96b2b23e6c96b130d14b86bacd62719e229db33b))))
(b 194
(b 109
(b 98
(k 0x16a7399429b053ba5260ddd2309373a029b2320ca3bc650f485ce33c418ad4c29323348fe67b8c17f91ad4d736d15a6839d0255b04a32d6c216ae74fc91b59d31d)
(b 74
(b 187
(k 0x1831536cbf2d4a534c16aa5abac2e706ba05825a99691)
(k 0x35d4d454cb4151f2cc954b414ae74dc8c84a9a90a5a9cac28a87399ea535d15649d33b1ce8ca5a8f96667a421ccb38ad4c84a0a20aa5255214552d91882d25210e759c25153a676e3))
(b 214
k0
(b 66
(b 202
(k 0x5aa0aa5334d72546b852d5d4d73c74cf11d459664c81fcd2db32c7952b8c91)
(k 0x2ae64cd44b4847707f649664ac147299a5992a60d3435d2a599424c94a0fe56d348b6d9231d11d4a9924c845ad4c94754a659236b))
(k 0x6929a5f90e5aa44a3081608ca71a54a12bc990349dce33892ab3045b4cada48db1cdc68a8ce0b55195adb34c34d92918e9666599ea5)))))
(b 119
(b 151
(k 0x4d9227d06d5ab0424cba4c97295284415096d84ac24ff37d5a50936212a32857e475054256a8d)
(b 158
(k 0x9508e99cad26e767d1747fa2a66b2cb511d5596a568fa2d52266b0423a9160aae65a2a22b1d52557a9a0ac7847612ad22d01454cb26e768d)
(k 0x2ae6953d4c912d44692a4c97e2555ea697250ddc80a722ea928ea2a92cec4a8daa98ba23b77245151314899e6dd4d054688f9fc8d304fa97)))
(b 124
(b 102
(k 0x7f9069b32cd536c2a71f34cda26cfa2e8bbc7d1a72acc6f9b667afc39632ca845a34bf939964556b4ed054a51d338bf3950143d15a9ad469ac27196a5f9a2338fa8aaa60bab567996ad)
(b 90
(k 0x45ad4a732cd333c691f459a2a609155a8fa489965fa0a9706bacd46459ce699962456ae3)
(k 0x22d6a2695a55a04650f45d0499da5d6b9a2558f64b98a9515625c713b4e324cd25aa4e89acc0ce7f395726086b9a33b59828dae4b9373b4655a7d)))
(b 151
k0
(b 129
(k 0x3ea64a1047b649b25d3ab52acc52fc4edda5093a348fa4a83ec56a6b30799f4e55c9366587b3940824b534da268bb0f47441afd6aa5)
(b 102
(k 0xda598bab932cab2fc20c9ba2a76678ee94a4633887b9ccf454ff6c8df456a6b5)
(k 0x26c7b454f339ccb33cd51227393a2fa4a679e68aad413b15bba763160a3e89b3565248c6098b15486a69707f579fe07fa2ad7054941de0a8aaa6e748c91bfd6ad9)))))))
(b 124
(b 202
(b 90
(k 0x33ce74c429d7e40531475255a9b54345430d565f9be1cedb37d66136e72456a970c39fa62679668a9ce4c8f732d3139d6ae30e7245a645a3e559b665882a9cdf33d7ea5)
(b 82
(k 0x4b9eda2b3264e3304a330c409326893f21c93265daad1727199e56922bf1a25699e0fecf5f9caa5)
(b 74
(k 0x48502c12e4992841ce48a05ae3d9b6508694ca3e5fac44d922b5069689266f8f66989b5a97267acc19da26d94e6a92634d820e787b450936c7b385627299654d451ed0f5a92d4752537d7ea5)
(k 0x8a90dda55a54b91ec3b5a238acc852845093248ac4b5069cc4e339d1f32d62143115a9825587ba45094550f584e539d5aa5))))
(b 90
(k 0x8ee2d2711952d0c2d6321eb1124d638f85f96b11475051114d56a5997ef514653b8e4e87846516b53551f36ccb244ab119939be28afd4b5b)
(k 0x11960a92af973a9a4ac18c125454d7e60962a58f888e2d15465435cc4c4a52b6bf133942fe5252982569c6599a31f3ea674b)))
(b 149
(b 202
(b 214
(k 0x1beb933cc335cbf0d95798225d665f94a8d2c45c96a5787d43e3e659e2989624448b3c5315997e6d)
(k 0x16a81254b312a3b8fa4d9669717b1756a59b645c94e578d95a97e59a94b10d98aac69c8455b2b530caf809620b56aae4c32c61e1be9b5f9293c531455666d))
(b 98
(k 0x182a7404b343ca0a5282a036b09b5894a3648b29c992950f5ac8c33d62539a2599be528994cd234551f0d791c041e54a2cc3d6b53)
(k 0x529ae5a87fad4c12c6465f857a543dd4e98a94b18f8b9304b32fcfa89d2c1661e4092a11f53a1eb5314c32feb68d)))
(b 129
(b 98
(k 0x651b32347d0f294c52cc27ef73ba1e809494fd6b4cc918eac4254f562829d9af739cd35895652856cf30f09b91c05314456b53)
(b 202
(k 0x589433f10f5c96259a543b56656a7e40a524897e509532fd4a6c9f411f61a9e52769361cecd5896a32c27f1f4c61eb38f6b548413725699eebf52841ad53526c3c62a88d4cbf485666d)
(k 0x2fca588a12295494fe3e2fcb92a6b3294fb4b)))
(b 119
(b 202
(b 204
(k 0x4ab8c47e1e4bb168d1343d21412a8b5894e1bf1f4755e5f942929b5133b45791345445c75da4ba628f8579265fce54937cb9719367d)
(k 0x3b4cd1da71a34a1264852c4405da8ea2a9caa68796295073a2e028ea2a29b014f51d849b4a990954cbf71ace2e9624e4d3475da23f0f34cbf474db21))
(k 0x2d5ae48d5e5f93244caf54cfb4b2328f9c687871ccd2720292a868ccfed68d))
(k 0xe738c73b5cc52a6d347d1d33c2561e599a61e31d0e387a3ae70f1a49ee98b4cdb3b))))))),
(b 194
(b 159
(b 102
(b 125
(b 94
(k 0xf64d2dc652344b95a69053348621e8caaf)
(k 0xbf2dca71a4912bcc11f41ca4d4497e14e69608fa25e691447d5b88357a2cad07f3489a8e82e9bd1257922b11165a9ca7f956468fa5681f4ce29d14ad06a2089a6f608651f4a74755e81))
(b 118
(k 0x2ca6b424bf355011ae459c66a93d6990510db35b1565f9464b9aa22c971fdae4184b20da7451aea3aa6729c28e8459a48120c3d1b4916c872ad5aa6f)
(b 111
(k 0x144810fa341b451ad8df532bc44922408d557a1e097b443e8d206d64d0d961e0a7292e41845bfd7b1ed0f37848dbc3943e5e2046d1dcb13955e65)
(k 0x1f63e1fc8d5b956cf344e5069a228d458ce36a1a25f531f4af8f8a325d0d2b49112f69a3ea3a028b6e88f11641b4c893fd0128c910ee1883e3eab5cabf))))
(b 112
(k 0x22cd72bc374272ac5d51d96952cc930ba5f8d26bb04d12d4114592bd6a6b9a29d196116b58695a61897a3a3bb2cd730d2ea388b2fd09718b5514af4bdb28d)
(b 92
(k 0x8699a3eafc2acb12b52a06a32a34cd1349d2ee952c55e5fb2c2690236a7e668a293ad46594e6c91e699aa4e92e619261026d589461c6a32c57e1c66ce1d5b30d6ac1)
(b 82
(k 0x2c66b98651b044bd275994e5694549d42bf10e51a1a3d9665f986af)
(b 192
(k 0xd259b046d194a11c62a69736582679868d0e55a98234858b5cab1bea69d06cb055695)
(k 0xaf1745a9025895e67a74dd284476be0b11ab2e5e5788b1b49d63d2f374af47ea6196cd065aad6256a5465102af1b4bf11a8f8e27292ab309d5897e539464750d2c4c355b06ee69))))))
(b 171
(b 119
(k 0x57c7ec64891a9b9b4236d2458fa98a3e86a5c569825fa3e1168d5a996e3)
(b 149
(k 0x52a6ce7314ab304d5434cb05299cb9658fa0da974357e4998aa7040a949b60a928fb5c12e6cadd1a409424499a899664e8289b48920422cca3bd9445d041b4fe409224eb554ab5)
(k 0x2dc8d2bc5dd0257af61cab932caf2dede9fa94cd)))
(b 179
k0
(b 173
(b 119
(k 0x262b706d45b04951f54911a3ec7c8e92a668facb)
(b 109
(k 0x11671c14cb25d3d454a71823048f9eaa698a3e36837b05450a56099648a620ce6f4e91c16e9d378b2489ee3ad7060a44c52dd3a8f9a24d94ae71455a9ae28a94ad5394253a4a97ed3)
(k 0x9714a45b7d35495154757927455a220ee9d23cdf5e56aa48a52fe3ed736437e624e9ae738b98f99610569a75314548293aa2c74a993ae75ab44e3)))
(b 109
(k 0x26e52e70ef1513a0b5529deee4a9230506bc15825f96a98a2a9ab8c514ab609ca6b96a5f9425799a5981a5aec12d4da13f40b5ca51ceb53953b1d)
(k 0x172a535ccf14adf07f6ca1294a4a8aaa6b50b3a98a9ad54a4ab44cb38c54e3e5a895234af1f52e07d46b05c6c3))))))
(b 146
(b 159
(b 214
(b 102
(k 0x8b464d32b4e5344699ca37a32b52acaf0b7349625a95a25cb52b5ca4682a8929522c814755ecb1163fa326595a358f641820d1918a2cfa4b91a48848516cf24483434e525cdabf)
(k 0x1272c4ad1332091a93ad4bf08b5f96ac11f44593a729820b232ad51a5592ab708a2d445468c26f9a6618d2408da22c488d21649137902cb1ecd34a8f50a771b2c931168fb0c8f34cfaaf))
(b 198
(k 0x2ded73f2044fd6e6517ec1)
(k 0x2942dcd208b0fdacc108b2d4a26596e409952f5291a48cfc122af4dcb1659a667a4e124ad2c4d328ca72ace137ccf529a295010abf5287c919f840a94bf6082956e408d2cb34cc33452b4b)))
(b 129
(k 0x15af727e24f3f0414090148d4d0d43d3ab532cb92fc495a68088108169a03535aa1e34cf729cdf5f99656a94c30a569a8e80956629627b95a95)
(b 149
(k 0xa533bfd152ac8095e52b9c22d2e5c9023692a4ea1a5195662b7ccf0ff2054a2ca0258a52868da918275cf01a9ad4c3)
(k 0xbf4354a5a99e9a98a65a02b13fc349167f96a5b88b2a622a34a15f8452846121481104691b41a67a6f926a9ac6126f55ba5432d134c52f47d0d7a9f55ec3))))
(b 98
(b 159
(b 214
(b 111
(k 0x1336790467aeeaf394cd23489032abd9ea51147515e2c88a91043d5ecb2c88a6894a3d8e2b7)
(b 112
(k 0x35c9721c7b22c32c6518a94711d48d114588f6d1)
(k 0x37ac4cf2acd534ca52bcad0818e8f63f95a1a47b5281bd46e31ed393d50d25c58a955ecb04b5399a6995a558a709656922b10d24890633956a56b9aac1)))
(b 234
(k 0x1771775894a5bcd42bd6e52d1ce30d17b8b72bc5965886adc911b4a532d6a8f8fb2f)
(k 0xc1a3ac6a54cd6f1f53723eb5a4e97a6ea3a546d52c35cc15896a5ba42669ca08160b06a54bd271a491476b69992f2bc062a5659cab714a6ab04464971ed6e408d552ad6d73f)))
(b 129
(b 214
(k 0x20a5d8a448f6b32ac6995a1bd0145535434d347ce734936b1244a508115489b1a2a8ea1a568e20829b1c64e0416994e81528469b48148ad410dee3d94ab7)
(k 0x99dac16f8fada9669a550d1123499a2556665922335634356a43d6e52dec2c58a2d61f154911656a062a52c56f3f))
(b 149
(k 0x5994acf2acff37ca595e5b88ebdd625982c63a6f0f6b32ac8b29d01a9b5c24655224b7bd94a86893a9c6f22d019f89722459244a50e73dbdd0d2dea6b5)
(k 0x65abc5399e8aa0a8e9c6103536b98a3d5a61a6b536caf43cab3361ab1))))
(b 90
(b 218
(b 159
(k 0x772d412516b7224c12bc4896b097aad4d2f5ed6e60b16b1a868f96453865529226195e6d2a648856a94a3b2cd3225826795e61a0423ed96095e2dc2b492a5185966896695)
(b 149
(k 0x49ca558cb743c592d687a2294a3a97cfcb314e5b96652a54295ae6795e6196a4896e7385f9ae68bde3b53)
(k 0x93bd543a4a2c4092acb2b51f08b5ba4e33a8656a3f3f06722d4a539866598a5595a5b8b259856bc4a734cc34a817d67271a65f95a59a9452adea6d1)))
(b 94
(k 0x77abcd1295335cc1df632dd965594a62954349a277a4eb3)
(k 0x9770adc8b284690a51456e50b448513368a6e9783bcaaa1adc7d9f963304910a7384aaa192eb711d2ddde78a1a7aacea65906584aa52bdde0ab194a51d49c913856a4298a0e3a1b058681)))
(b 210
(b 74
(b 102
(k 0x3fdc272ae4ef2bc47d7b3ea46689ca4349b13678bdc465de7ba4286c7ea6bf077c7d2f4c50d2690d918e1434b322c72bbea6b506bb86feb18faa392a6988b2c4d734cbf355dec1)
(k 0xbf24422ce13e9627293686922af2d41caee26d0d47c8b3be4e5895ebdacc25d664d9729f8e13bd4e14e4d922812fcb358b04344a72ccd2489723e867b84c34355e95))
(k 0x2bc3054a739be6796e5c87cd4d0d5f966e107a9fd5e8692e18af5435ee4d982c3051a958256849cfc955b96624e3d2cd7b097728d28c8a2449225b8b260cfd7eef))
k0)))))⟩⟩⟩⟩,
⟨⟨⟨(b 102
(b 72
(b 214
(b 131
(k 0xa71163bce5478fa6a8fe5392c9526a3b94eb90ef6e86d6097b2a8ee0ff1939455289ee1dedd3dc7f7188683)
(k 0x1a2a72fc9b23cd912e8a9ea6da427bb9ce515a259aa6d9b25cb8c101aeafd065c9badf23e6a9561eea720da26f8971fd7e9895a58bbc3f9012fcad609624b9354d94611ea3728bf28c8f26deed7))
(b 190
(k 0x5251f405113947295a8f9b28892e5c9be8b3dc6ba3e88a1a38dee72afca59828f9fe7ba42a7)
(b 226
(k 0x29ce33fcd935c4eab6106ef4868615a71bfcef95b0434c966f9ce6a972539fe56b74436a2ad9b26da2694bdc21b1da5a4256ab687a2628aef2b4d73fe56e5)
(b 196
(k 0x15b77ead4358d4b2c63be56698aa9511547e960850c4734b4ad061be9b5c9b67d)
(k 0x77d05820fa6b4b0d51f5ec4d50c652cd1303126d2a2fcef34cf960cac23e729f4779c66bb069632860bbc7d26c7f36d1163d1f95af75f)))))
(b 84
(b 82
(k 0x1ae4b36d1129cf71b49b1c6608f6b9)
(b 131
(k 0x32ac47739c8f0b125b04d52d4e52543745b4a98237ae47b9ca1c96a6e92360851d72550e46d0f4ca83)
(b 103
(k 0x36e3ac126cb5374f70b5269ee2f9fe2adac5fdee6b9827fc8c15582889ba12872289ee2c46b5307f779ee569fe6a96b47)
(k 0xab2d4a33bc9716a6ca42779ba7f9be6d9ee1eeb12d5ae6f1aa479066b8ad36cb912cef6096a8b))))
(b 60
(b 82
(k 0x9b52d274fd43316a5a868fa574715a4d8f720d1f36d7e5c8d32b5cb53)
(k 0x9b48c8f63ca74ad4708ba39351f053c3d1f91a14b707c5d09b2fcfe0e64b3951e51cad0e42fe3e6d0d73786b9fd7e55418a1a5672dac89a57230dd5f9ca6b9ce6da43531ba259ae5c9fe6dd1d1665))
(k 0x55174bf1f4a706f21c7f3290a2fcfa49))))
(b 82
(b 214
(b 107
(k 0x1366c92e71b6c11a72b651f779ee3dce53e51571a0cb9)
(b 113
(k 0x3d4e3304c323c971be7aa4286a6ce5)
(b 119
(k 0x292a33dc9b1b462d82739066da2c4da1a15f8b7a9b71f)
(k 0x24e728b2ef699161172b50dae789b6a30c1779ee8f9213d5ce3d49b6a880a2cf16b9be0d321434af1ecd769a9c435e27a96671871a6d166988b47d461be8b34cf74352ebf))))
(b 194
(k 0x9b47ce52627fa3f292b43554e73882e2cdb39d5ad90609cb8bafa5f0d08d3056fb5a5e1b6ad28d8f4bdca86a22e3)
(b 210
(k 0x394a31d465254353544d27086a6d1fa0a224b8d92b4a33963b5f0c37b982242f756828cfe3f4711f49c732f)
(k 0x4595b474bc09ab8d1a83569aa4b9865c83da92a3b8d1f3552f4454e1a6f53843963a8fa42888b297a4eef51861a42f5364ad35d1d4353743))))
(b 112
(b 98
(k 0x2d41dea36b877a8cb56ab8c5aa1a779066b9ec5aa5c36d6a8e95a779ca329c254cef6b9c6b1)
(b 86
(k 0x48c5ad23308925ad23384ef9396b9f8b38b1a461861a2c594b845e64dd4354e35)
(k 0x539461a3992e618a71a426d865f9a24995e328fe2a92e510e32587726d86689251624ce730cdb35cdf3449756a341ba25a2cc11bc7f1bb0d3dd86589b2256d937cc3354d110c972c55a95)))
(b 182
(k 0x4d03e22ca32c4ad0e356a02459ea9b28a04692bc38cca589b2619ee851c66f9866c9111a5167b8f762d5a95)
(b 192
(b 214
(b 72
(b 94
(k 0x29cb130cab26c5895a699464b9668310d4b9b24593a6f946589aa479c64b1ee59a56db0df4d9bab9)
(k 0x29c3746a478a7608e2404a71b50f094650f52b18536810c3538bf08b619ae9b21a69a9c961870d364d32b45195ae341a342c49bd484354ed11ee809c69492ed737cd3258a73ddb69d))
(b 84
(k 0x21d07112d47b91aa723c4593a95a6c5a93a6b91e43cd33bd5a254d307c7124c8f1b65f53873a9d0f404df35d3655)
(b 76
(k 0x9b1a92ab327438d861c6c3364b56a4d734c96253a938d068d0574e88a59a425f9060be8b28cbf1cc6d25659a1a9b2751a0b0a292cad4a91e4d93a909ae5f90655)
(k 0x26c3520cd32b465116539ce2d5062a9841c6ad434b66e8b3d484694caa9523c9d))))
(b 190
(k 0x10d60535484b51364092a4eac6cca0294a1b4937453ac6b597e7cab64a93ab7a5269a02f7)
(b 226
(k 0x22cad1550d23c9d0619aa5690a1a77ae6c12fc690779566687a425f91a3489b214a2dd1e2a59b286a52f7)
(b 196
(k 0x2b4a7468c27b9624de656f05fde35b34a549d52c6d)
(b 220
(k 0x16c5a04789024695a9098277a3e4ed6c869c72b)
(k 0x8d56d33cc944dd06d8b5bd4b4ac311b49d30495025a3469157329591e4293a1368d328e32758215ab7d6d6352d2b4a9c43bf166eadea1961364f54a521ad88ebbd29b1871b04dd4465681))))))
(b 72
(b 232
(b 214
(b 159
(k 0x8acac954cc25da29d11599c7c8697e589565198638d1e6f84c69672c752e4b11a4a8d938d5a479464b95e83)
(k 0x88cccc14e51547c9aa428e91a609ca8f88a52d2134cdf38d1595be48ea3e8a84ea9cbf2ce96f70e35c566bfac69c9ee2972147da6f5))
(b 194
(k 0x45cf46b451167cca4ad14423ea7779fe3bd5a4db64446667fa3e729370d1be609de72a2a6ea22e3)
(b 210
(k 0x4356b09da8ab66ea2a95134c11ba609366d)
(b 198
(k 0x27335414e3454c33fcdf43437c6a7895a86afc21aa7468354a91e4eb4c23eb5a9cad1951a28d825891e10d5995a2a8d52a6e93aef)
(k 0xad0b39aa5e94a8290c7cb19ce71a3a7f9be9ac8d5f434345f29ca2a23e8ae64c17a845506889cb995ac46b05df43)))))
(b 214
(k 0x35cf53bc4ae027895ac108377b942a966a5bdc6995a5faaa5c9aadd2966a9a625cf717ce3354d3259b61eeb138cf573a741de9563e5ed6abe9fa520a792cbdeb1f)
(k 0x38d0294b0452d29d28a36b47c23e46bbd3fcc8a2bbcad34ce33d52a36cbc719ee6ea5272a3f23)))
(b 222
(b 214
(k 0x16a949ae8ea1e8ab4448d3f43c93255a25f95af737ce30a77b9be14ef72c49d699ae3dd5b2111d465168f84a93b2f2c95a1024ed1d06ef)
(k 0x267991214a6668edac23481274af77a7e90d1d2f077a9db2589c6950d7949b2719ff23))
(b 198
(k 0x274b33e43bcf95995a4e9c48508d1a95a329442ccef34d2a378ee4e90a32abc6c8f52c5a66b9c6364ad77a4281)
(k 0x26a46826ca7cc8d54740d0d7b5ad2f4841ea9538b0e46895235f2234a20cb1f2747b9de955793951d213bd0353))))))))),
(b 90
(b 127
(b 62
(k 0x142c3434b52045146c7b38c1c6ed3ccdf618f370a067885f94cab3c50938c2547ad577abc09b3db84ef2c8c2289c6b306fbc4fd2ce1ac9)
(b 32
(k 0x43d56c305d638e2ad4fc3c58e1c836c167ea10fd3bf3a9f986c90f39b9da7c9c616a9fa72f3272889c2f98686aa7e9ca2aed38c2b49faec35e2b3)
(k 0x1865fc341ec7a639de7e8da9538c3ae1a769c678882c6539424f177abc1e29f0f95e4a872308e13bc7719d032cacc1fabf779ce5596629ca32ade2c9)))
(b 117
(k 0x3b4e34343bdda548f6289921e2a92ccad71cfcdf0e3789fa76876c0df23c4e33e67e9f1da7e843592f93b56a6fa0621ad731de270880bb46495a61c34df1fa7cb8caadb)
(b 147
(k 0x186eb3c49f344c73143ad2e86992639c614ec7325e23c58b15029d86e33e5d664a068084c55a80b1c5ab8ce1155e618ead78b6c436ae779e218edb384eb7c98ae7)
(b 157
(b 141
(k 0x92be4974b519444e74550f425050c329e72969f284a0ae34dcf105a966ad79a0a7192e649870d)
(b 155
(k 0x3147b2ecc33b45d98656b5cd31524b9f2a29c29ba1230dc6b54342a61a82826e1b6125d39809e2d1)
(k 0x16a56b8d0535cd34dcf32aced344789da80880ad61a68cfc3cd2e769863c61a7188ebb48354ce33e55b15)))
(b 107
(b 177
(k 0x5ab6d1586bccef39d1b029bcdb682a2a4782047a9f6a9de41bb422ad536d7677986e3)
(k 0xe53c4869c640d3f3ccc572996688f9435e277a7c272f96a9a2e727e4e5035a573799c6163b2a72aba1af37e89cc34e330df2db))
(k 0xf14350134ce330ce11da86976689c6e7))))))
(b 94
(b 42
(b 127
(k 0x111649622c966509741f253a3a4b37c9334cdaaf)
(b 137
(k 0x2ec395769f9f26698e59901414e33f55f15082bc58e71b6c2146d788bb779ca769669f095be4ef5d966e7)
(b 147
(k 0x344c326c6d36cc50db959fa628dac70f15d986e3)
(k 0xf338c0ba77c27161c65579a067c87cb8e565989f0f4db7e83547a6da128176ab46d09719cc338cad8a8439766b8f65d2c4f926c931b5ce7e8b125ce330c769c6fd4343b5e67eab5b6eb))))
(b 62
(b 108
(k 0x10336d1537c591d6424df71a6e3d9620fe5895b152e5b2bb0c5339724d9156c8b96f9663bca734cdf24c492cd9e6d)
(b 114
(k 0xf330ce70ef408be79957474ef3f4f971ab4739b63d87cb9cc336cb9455c6eb06bae5c6df0d34fde271a3a739de0a78abc4ef39d0259859a9d01475f2d9)
(k 0x1626b9726f9b267a1c9fa1e9319e40cf935d09768f66c9be87a6e58aac33dda869fa718689aeed4dcfd38cdb569b26286eab45d33d6281)))
(b 66
(k 0x73aacb92c42c5f21865cc3d5230966ab9c68710e5598e62976df2ae5c966116b12cc617cb641c4875998e5c87cb255630b3c2a4611083556271aa4618788eb26615cc490f54f7c863c167ead)
(k 0x4d029c426f2e47b24c9f37cb26d2b439e9eab93e1b2cca3af92cd0f0db759b259a7e6fa6cb210f2cbac9f256d92b4c2bb))))
(b 114
(b 84
(b 137
(k 0x524b920dc6f90b58088eb8cd37ebac29e0298a6682a3aef0ab41a7e6d9168e9464dbc41cb8b4ce0a559d68693622c14e7fc5ae623a414da870f185f2e7)
(b 157
(k 0x15326c2d39d1d1a6739366dac41ce9b25d1536c61bc8db26cef0d14e4d873a6cad3f531454db5ac8222cdb24c83101419729b2c4aae3)
(k 0xe72e4f92f4c30f3354db869de7383d3e4f13bdc639cf13cc14e3d79b6e3aad025e02db79a1a71a122a853a6d0934cbd4d51d325e2df)))
(b 86
(b 52
(k 0x20278b1d093e4872c4ab0a648c299f29f20de255afc71a1a8a9b6eb0a72c93e758538f49f664ab1845e94e4f9370f788aa985f2d9)
(k 0x3c5bea703e4eef13bd3e6dafc7113e779ce7c8e23cb641c69f31c611c5e2759093e47173a6c26ca25497a6a84dcfd1539dc66da6e579560e341afce758873ac49b3e427f35789f273a9db255))
(b 80
(b 137
(k 0x771032ad06172553bc72b9d62930b136a5c1561e809de8ea067ea9ca30779e26d105629f)
(k 0xf1434f30b92a9cae325c38d5a1ceb12e54e1052e49946eb31c24dc64b9465593edf1012a9721c6837ca067e9de1aab11053ebf))
(b 76
(k 0x17f3107a419b6f13ac6f9d66cb9c435b64f9d66ca025faccfd07a81a02759e67e895bccfd2cdb61d70937cd973a475701ea6dce8a93ef9)
(b 108
(k 0x27db25f9625922c831ca499d66f90e4f87a411b66f9d6798f13acf337c6f92637d54829b)
(k 0x1ceef0e34990647bc43c442869e67e84dbc4fd3bc478f339d3649d5483570d9809b67389b3648321ce7455e279c3c75853a1cbf0bf80a6c8f47de33f))))))
(b 110
(b 74
(b 127
(k 0x7f789453e5a8aa712fca10e42d5f2828b577a06af)
(k 0x9f15e4fb5ce116ae734c1456a4d90e36c9b5799aeb4fc3ace15a99a789de1e2a93bd5e136e306cf140d3ed90fe1364fbc4ef3e4b21c2f908354bc67ebf))
(k 0xaba3606bb24ef8d8f4a25f83e2a99a71077afceb39ced20a7e6786daa43933c788829f2ac550a79b29f2c95a1e90e2abe4bf388c217e16cfcf950974af))
(b 86
(b 108
(k 0xa127c78b3c670f43f83d36c836c97e41)
(k 0x78a7c550cf2eafcf9334c7364411d6829e25f8bf13e5f945573b4eb33481369e627edf2fc17e9f39cdf789de799d66d168aa13ebd3ac872c45e93ed90bd78afcbaa9))
(b 118
(b 84
(k 0x21cd724ca72d4b10972eb6449ab4789b69b105769e64d9e27ea7c1aeed37d56538da498832d4db2e4bd2a5b20b939d1e6d97483374a724d5a3743856a37cf36da3a21ef9405ce6d1653655)
(k 0x1b65d3acdf24ccd364bf1ae1ae931edd64f8f33acf16f9b20936bbc53f27eef37d7e6d))
(k 0xde6f926439d60b53fac4eb5391613f0f404a722d366d08f3c4f33bc772fcba136b91e2d931430d4e5896a809de8e98aeb09b809067e9debf36aa4791b6083434aa3527eed2f4ba0da369585aa1)))))))⟩,
⟨(b 141
(b 179
(b 202
(k 0x254af2d4b1325f2e315e589da81a4e0faa9284af2c6a25aa7af72ecdf)
(b 193
(k 0x2bf0130ccf)
(b 94
(k 0x3a5531f34b1d32b186afa2656ade87ccc6f8fa89cbc4ceae978ad2c6d65da561bec12b5493debf27)
(k 0x2c656f94cc749ef27177998f797ad6878549f4f74bcbb93a034d16a5895656855b04b5324b12747d2ed132f952266f903ed25525dc9d2b44ce35f))))
(b 174
(b 167
(k 0x23eb114dbbc9d4b44d1b4bca9a9aa4a7a9ca96899278da5ea70995891a549825fb146098a5f98e5496a6c9761b4c52ed633b)
(k 0x80aed1b4a50915a80a1293bb4b1177ab8d24887ca7e4e7f86fddd1349e5ef5))
(b 194
(k 0xa13e922c3304952c43fd0957d860b19dabe54b8e4e97bb4df0bb6f8912c4bb719aee9)
(b 189
(k 0x37c09b5d996a72c58e8a9fe3259ef13b4c335c2c2b144d4b54d2f3652a22a93b1cd9629da8d97758d5b5ad2f54d1b44d3927297a4f4b5387d30ca9324bb3642646f4a97650ac676f7)
(b 209
(k 0x532c4568fa43a365a93e0a92555ac7628ee2a6ad2ec6f58bdd0930d0137c2725aa347d5f9863040bebb4d98ac738cb17bb24ed)
(k 0x952ede27a96254b1cb530c0fac75696a0faad27d8a618694e53b31491069569867d46d4ef7))))))
(b 127
(b 94
(b 109
(k 0x13b7c86f09e4e9795e74bc440da69abd4d7434e34ac19d03435563c58e389ba3f82c22f659ec3f38ca33c4794f8398bcc34c85507b19cde7a8b6cb2441ecde7a9fd5eef)
(b 108
(k 0x272219ead94351126c7ab14c31ea5bb541ed0d7a9ae7f9e271837b647b3b4e3435decb)
(k 0xa36f8f6f5024ea378b253e6291aad35c1fca3354dd4f9164391a629966badc9a9fe1a4ed40c8d3248931dde4b98a61a1a6f80eb1f6993665b0cb7435eaab)))
(b 124
(k 0x27cf12f438cf55192249d42bf3547a8489aa51956ef3e4f75a9ae639e246cf515f779aa711fcc73c43c58e4b9c73b05aced27779ea8d92e78ca4252b57798e7fa6a8d88fd4d277a92ea75fa34b1)
(b 174
(k 0x3bc5acf947d2f7a9b29d91612938afcd9354cb534af24e6acec6c996769eab777a34b1)
(b 194
(k 0x5fa8586e307f5f9965796f51d2747d294e84c56ed928c5ba7a98a5286afc2de4e9d95e8ab2d1aef)
(k 0x3eb0c1bde28691a5b8fa719be45846a9cb7434e33dd8616a9d1f446ceccb02feee7d4c9625a9229d9c4588d2489425783d532bf354faa71293a55751d0743cfa51d0f4e92f43d1a58adddf53)))))
(b 176
(b 159
(b 112
(k 0x57eb72740d6b0a34b0a257cac4a9b295d1d1b04ed4451a595e8d919879e353)
(b 94
(k 0x4c51e48b442458e21256a7c6f1ecd121ccd2bd624b9563eb2ce33540d38b134af4354e4f91e0de4b9a5272bc34a7d4723d62d9)
(b 103
(k 0xd12327bb2cbb1f4df0bb24632bf2acd50ab23491608fa9c9420fb8b43576d9)
(k 0xbb2a34352d6b09ed2eef530c16c9965897617ec16a83055a81244a11f4e35f04bb557e7b956789be14655b044baec8d285b34d))))
(k 0x292d595c251154c7fa1ad932c12f2968a225f9c617eb134486a72bb07328d275d9825b89f58a55476c98af737c454b16ca6a6297e659aa6f87cd4cbb15363a725d98a5b91e9523545689c6f1))
(b 183
(b 137
(b 174
(k 0x54d767947d770bbbbbe4ff)
(b 159
(k 0xa332c4f9566095e4a92e9cb54ad1dcad8b51479daeebb304f25792293a72a70aba38909e4de578b543cb2938951fcb54f922b1)
(k 0x3dc84a6a6a962809fe7b9ea27d5f49e42bb04ac7cb25897a21e9cd4d2751deed1)))
(b 147
(k 0xa3629de5da4244bc49746ce3)
(b 167
(k 0x2c2b1789aecb31452d494ee4e89a1e8fa8e21e8fbc4f54a53951ea681a36d1)
(k 0x65b0dde71c9c4f9aa0a72c596ef314d5345e27fab42c4b26a986939c6958a9a8e61abe4ba72d549c49d6287b2dde819aeb7))))
(b 99
(b 197
(b 165
(k 0x1c72926cd91f43bdc6b711f3ea0689992c5)
(k 0x7c97e435b264b8d0337cd110365a42519c6f70f7689c69abc458847afc9531c4a56eb52accb6c97a1295d96a74afc95244ab8592eca974a1e21e8d8192ab7205aaef))
(b 218
(b 165
(k 0x8fddd775330464a44c558d47177819921babf31503609b294c9d13053b65138fabea3a5e48877b64dd9399295)
(k 0x242b168a3213b5dc0d5d23d3504acedf29796f216c9c662bdc12aa3485aa8c9621767911ab72247116e8f49c2dcf293a55b2ef0cd31cd92dda25d9c66f8df2fccb355de06f71a345d25592f1))
(b 165
(k 0x16ad931ccb4f5293dcb1484df34d5d3e4355f26fc0c1fdaa6c9ee639a70d)
(b 161
(k 0xdee337c379565f99265a4e6f91e639baef)
(k 0x12acb779a7094a51910d7ca5218686ca4bf1869299686c25de4d9fe8cb54df09dd461a0dc3e96e5aa76909e45a97e8f4345d96e6596a93a129da42b177b64c5)))))
(b 92
(b 211
(b 159
(k 0x12a58ccc3c57e659b2558ab4a85fca4952acd94aebe16309356772705fca4da54d62619560a746a52bf2ad925b82adaa53b2cc74aa072f)
(k 0x37a4ebf6492ae3484f54ad0337c1aa84afc9b28ccb719bec305fc252b274af31c95719eab1))
(k 0x11aa91c477a26959aa9506d256a681cec54d2a95a5264a268184ab5d01364f19dbe42531b2ddde7aa421ab94a76ef95962ab8ef4acd72acd14a8bf5bd1b52cb53d592364df3d6072f))
(k 0xef0df3e97e87aa43153a619824a95e5a9535304ab04d2628c53a6270307ab44e908f779ea6fa56a68790f5486bcbe06b7))))))),
(b 121
(b 124
(k 0x26cbf29c168fa2a97e2e9124598e498daa92acb5036d4ec38f9e2a6952419a67d81550678aacd33848b0832aad47d989174bd1f53c69152539e28fc9c7d73a345395639c89234675a9a6499e2b3)
(b 104
(b 113
(k 0x44acca72641764e4c9029ba3e5dd174dd3f5798e7d)
(b 155
(k 0x8ca7e8bd8c2be8e8f8c39fa2e7d069cc48b47eca6ec9c234aa78932459674f)
(k 0x1c2b334cc31f45f8fb3f2ca9f93146d4d214f108d5fb749d9388d47c85374f1a78dd49d3545c102576ea3f3f3ea7ca2a9eb2aaa33a0a9c8a3a6586fb)))
(b 119
(k 0x27ca72850347cdd2e4b50bba9dba1b51a7e99a8993947d3f1b451e6a9c85093ed39f9028eb74faaf24e8c8fa739fa09fc991a93a726d56ccd2163ea7a2699)
(b 149
(b 103
(k 0x9d3753d59d4f4dc7d3c5191274fc0c235ce4fb051308b5791a4fd3a608bf2bd390b94cd8d1d304db1f)
(k 0x9f26a4caaa11b1f8ea069cabcc12ac0fecf4c98250afc206774c946558c64d982b31272653a5f95e509820da9d22c712248d40c8359a26b5))
(k 0x234af58d4f49d1317e5c9b61831f10b2758cdd1053f0301f68e4c98e5fcd50545882b753e0b37397e8b3b99efb)))))
(b 103
(b 119
(b 188
(b 82
(k 0xa5aa669304a12a43684a4c6b9566ee9c93654a6517232949ba9cabc5197e5c93e458f64d9833f)
(k 0xf24c85ca9e9934a4e89936bb1275d95627f13578f64d9322ed3f1b4c934a14c107fd8cdb164cf2aab6bba0e2b69953d3915ba79b693b24d28d))
(k 0x172551357e9ce2e61a94a6ec14648b1195fa52458cf39d361527d304cd22c911ec815ccb448a329b91697a4e62d2786c0c89ab673a4e8385ca653f2bd0d3e89b27d0746982dd))
(b 114
(b 113
(k 0x49c49cd22a90689a64b3104591848b02aad407898da60a9e7910593a9e89843d8d272aa044352196a7e0d3274fcd344d630da898aa998f9827d)
(b 141
(k 0x11735404ab40d133849b274fd3c447e3a9ca5a88873a7b1f4666ad9)
(b 155
(k 0x4a4c744426b1f78a4296a9a5a893c3622d9)
(k 0x3c50d4051953d1307d2157e349a71f2d447de23c91f699fa86a264596a47d3f4bcf1535b29f1466ca4e1570d49d3f34e22b1834ddd2726ad9434d38fa2649d6b07))))
(b 149
(b 111
(k 0x93c356353d394a5193751f11f41caa26e9b4648b4352219d1f4364e8d11fc593e9ea7513)
(k 0x11f2cc0da54a6e97a6451304813eae4c92bc2e5528f8fe4d99e8386e8cc9f47d0733d0a49d072c71f53d1a07919a9a78a4582bf))
(b 124
(k 0x45b6d0d0da468d2b3214c109109fcd4ce48a146d305e24ba02bf1668697e349564f932b9)
(k 0xb909d5a8b0c7cd32fc48b051d33e1a6e82157ef134cd9434b981a7c45cfa7399a4f9666087d5346727cf15f860a444f9b459224990f65f91f4c9f572a9)))))
(b 85
(b 117
(b 179
(k 0x13f5155d565412229cbed311928bb3d4f13f8fa6281a8299a7305)
(k 0x24282aa49f25cc126cdd1dcc9444cf2d478a0b0302a5bb3f71a325aa06c32262a4c398a0a8cbec3663e47e7a9b88fb1d674a4b94f54f8c84a5c6c3365039882ecfe9e9dd293249f33de335))
(b 111
(k 0x3cd051049b5da2c155c2b3244515c694a0a9f89cbcdc29ea9a81c049ba8a9a986416629ea3289b24d302ce6a9b93a2648859ae60b0d)
(b 119
(k 0x6eaadf6c938c47dc7010af6e9fa469824da1a15f3f4d51738d298fce4d3)
(k 0x27d92cf2bc10d64a6ca3639524fa06bb374c1152152992047b5153f45d0d3e8ca369167d99a60898d949b3ed350d38fa070538d76b9))))
(b 175
(k 0xb364b6cd931ca92ec45a268389faa50327ccf324c198a9e1c3298f88b3ee1abf1134496650a1a6497667854cc52d404c141d0d0a3cc4d69aa8297a8b1f33cfab9)
(b 184
(b 97
(k 0x11adb39d8ebb27ca92acc120e45a727da3ac308b4099a102a93e8f25092260ae4cf07d5d9524889bad51a78a3e42b242a55e6099a5090a0fab927c7120e855d8cf41d0d3ecc349d4f4051abf)
(k 0x22c9128cc727c405823596ab90bf3052e0bf96a84c161bec1f6bf619724f96ae30619f55e28c77131819fa8fa846b4693acf))
(b 193
(b 127
(k 0xa146972e111d50a7281b0cd30a130cf146b2438606448fa7dacc9d)
(k 0x30cb9339b69c98e5f054ae5f65d8bf374932a4c161b8cb520e3f93e8098e0bbaa99d015c9928c9ce40420e8d5fb84e72756a11673d55014fc7944c549324291a83c7d869b))
(k 0x2d51139cc730cf338c4de1a63893aa4ab61a9e6cbec1351d8d6b931de65f81fabb5ccd4f14842d66ae14d84e992b528caf444ab4849b27d9e7183e89ab91c29a854cc4e14d4be8cafdf74d)))))))⟩⟩,
⟨⟨(b 147
(b 104
(b 64
(k 0x71cec799eb434acce8ff3f6c6c1878e3e969f9b41faf540515cea1e739f75344c50e1280a568982e73b4b7a9f73706dd2dce22ae3435297898e77898cad434fdf626f0f798316967ee3deb8b)
(b 52
(k 0x1a9fd130c73d58a6c9367d8759e33b5c9ce3d)
(b 48
(k 0xb987cec425065192b7d9b67a9ce476968fe2c1eb43c5ac64ead673858dceff434f3a588ec06773f)
(b 44
(k 0x2f44531cb90d4651f67197a6ba1a7586a1f671e2d723d18ab582e69a639478b7ea2675)
(k 0x95a763d1b4f13d4fd154751ce2a86a2754352d131553b0d67e146639ea739f63de2c2e6763da97370d47a2a70f52cea29)))))
(b 97
(k 0x4eb3c31cee71a568b0fd63a569552d134ec7aa1a9d93a3db84364e3789ce7e9f6869ea9f1f67a882094551846d2e46735c5e31cd93d4b6364c73d4e71b50ebb)
(b 90
(k 0x18aad28c8b0145daf61ea76390db639fa5f9ea628f66108b0888a5d9444997e0ea115181107d1659)
(b 83
(b 202
(k 0x27ef131c30dd67881ea5572e3)
(b 188
(k 0x944c9d1f22e5c6869463b98e0eed338cbf5553906dc79471d7ad2c1b6526ccac2e5d627db21dcc52e4a344deafd)
(k 0xf50f136a274b28d6b54d633ec9d0f33ef172b11e5f972629461468b58d477dbf41b2a75d9465f98b11)))
(k 0x89c1cdb53aecc5)))))
(b 165
(b 127
(b 97
(k 0x21afb08d9fe5a7c9e689a1ae13f446cda5387b5986a9f)
(b 125
(k 0x9328cbf0b2a7dfa979f63f926a794f8da12ef44ca718646a364e86d5ad1b1bc73144613f53f1d)
(k 0x4f9fa979c6a99de88a366318a4e92a4286a0854f8ee5193a1652b4b3bc12d8651bf4358fa227f126519fa3b92a8d)))
(b 157
(k 0x32ca739cc508fd4e0ea5b4c468db24ca928c8d8fad622b4b3ed96c3)
(k 0x4594576c7314cb385091727d952709de6194ebf39cd308a9a6c54f90520c9f4748ebec23b2529a6cef6390d1fd2d44463a6ccb44cfd4bd4ed9)))
(b 183
(b 137
(k 0xbb3fa4cc51965da8c2e506499a66798e62a5419707779c2a72f4474e33f97a7d87d9fa86b3cbd3fd969f07da7d8a51901538ff3ed7aa9)
(b 157
(k 0x6baecb932cc530ced0cf96952729ae6187dbb47b65cac25f0d79a028e8f171a0b3b)
(k 0x2a49f39ce33ec54a364f9c6a5a0eb192b090fd7d9c28fa2277846a8cb9444c57887dc351b3fce11ece308dbedda869073f50d3dbbd96cf)))
(b 93
(b 137
(k 0xe7495051f6cf21ce529cd309b5d9f6e332c3ed9e4194e7591eef)
(k 0x19eef3fce50c31edd65e9f64dca43859f1b4ed130d77d9ce778ef2568d9cefb67bb40475ca0ebb22d7e4f9b6658ef3fcf94249f41d9e17ebb33c7ea76c32a6a5c1dd6e3))
(b 84
(b 137
(k 0x872748b28cbd29c639f667a0e69a027e9da75839e6eb98734b3f51b7fa6c17a95b9dfe789064f8ad7d94ea93bc13f4b3f5e2758ad29d1d27ddecb04aaed5a6988ea0a436393e6590534d7ae5)
(b 157
(k 0x72ae46d29c8f28cc50fb9b9ec9b0db6195a5c9a667bb44ed1a569ae88936729a65c99e1fa83bbcff52d96e3)
(b 127
(k 0x1f678a6cbd30cc539cb9444e13bc4adda3d9c2719fe4245f1dc3538de6cb)
(k 0x6a76ae4799f6c7314e13f4cb06d6b9a70939c26d3e7387d9da79cfcff18aa59fa3d6d91b2363d9c6a58f6121af370db9dbb5070d626ad))))
(b 201
(b 48
(b 127
(k 0xc67b1065f996518f6c31146d2749b)
(b 169
(k 0x8b6bab43f5da72afd0939cef0d738d7e65986eb)
(k 0x38d059fbc4eb30c6cbbcf30e35f9b2729e6b938486a0a046b0dc6eb7e8ad79b6c1c295b65fe798c375a02e70f15d9de1ded975829d7672b64c34a6c68da2707)))
(b 57
(k 0x3b5093c4cb11d4597a53986116bb719febf34ce139c23d2a539da7e9fe70b643b5ae739a647d3b2a4cb61bac3c4fe4d9f67e91a1d6fd4ed0d32d86cf)
(k 0x172f1364eb1d49530ce13bc3adc24a9864da27070c76c98a8eb9c32d5a899ca2b4c375bec32dc2718a22c91e4e9f646936cf)))
(b 210
(b 57
(k 0xe339433d66b19fe6da3a69a22f932d072fc27dc65fa1269909434e16788fbfd3d395293e63af123a84a5627ce1679a6f303fb8d766799638d86699caeb)
(k 0xe7394d938ccb434bf41cfd0e384871a7cbd474e76c9c226ce167bc47f94932e0e7299eeb))
(k 0x23ae53c43ede2bf3bc32df684a425fb3ce70fb56a0e619727398a67bac09b839fd76719525c97a236a97d99e2427320ca332d3ed9)))))))),
(b 110
(b 149
(b 165
(k 0x4c40f65f9f62e3f90d46cb4f113e468aa8ca6e78c0c10d46cc5364f93a3f93244a26b5)
(b 161
(k 0x49d371af1127cb143454d2935e4eb195e4691284c0c13e8523c873694213e7d2bd154e61a589124dd034547b4e51b3b)
(k 0x131434e70555a93a4b93b49d394461a81962f90f64f91a4496a043ce55f3b49c1b55e3da4eb4ad61af3)))
(b 124
(b 90
(k 0x2ae1a8b9b644a0a53bccff033aae3e06734aae1a6d9468cbd49494e4594620d3b29c7f4348b23db60d2f54f87a97c7b49d56f1)
(k 0x7d1e64ec41789ea0514dbc4f53e9429f1b48939c2aaac155ea6a9b6b5))
(b 109
(k 0x88c35033a50539c445564fa063f93a4dbd421caa4d8d2206895593a06986a153e4546305f956ef0358d2726d32f1)
(b 99
(b 161
(k 0x24f173e91a9b1a47aa1a93c7c3b4a22e91a27f7f575554561b3b2529d846c34412864e2c82890a59094966c6939b4d303)
(k 0x1366dbe50306381a324d96a3f846ab50d6d946f307d56a6286a0afb05140e3e0fea4b54ab86936f5))
(k 0xfadb0ba94afc6f414c51ecab44412f9da3e9ba4edb799f682a3205d50afcab1055fa643b50d9dac693a35e303)))))
(b 98
(b 109
(k 0x95c24c55a862936c77d95690a22e70434ff4f2452739d4e15532579274354f2bcc5698d2f515606f53aac9965a3e3f9366e84854e8ab2d3e6d91f444a7040c5d1637b758ef1)
(k 0x2bd96629f27fc5ce318a46a1af136c2f62e498ee5693e4ca0a1cf0f2648b62bec21af113ef525d5e9ca1e4594e08d1ed4ef543c8b2256ae1))
(b 90
(b 124
(b 111
(k 0x10d3852739c29cd339d0d2aa4e5188686f8b1cca334d094649f32cfd48bd53b)
(b 117
(k 0x9498e5d09fca5424d91217d463f8434971d53ce49f28a9d8f69ba1b0305f869464f8539a47d1b45d638a3270b650a324f9567ea62659464352941419e3a53e1a4fa9de2f5)
(k 0x2aaa71f49cfd559aa499964d946f5)))
(b 119
(b 108
(k 0x5fb8ce139c24dce769fa17e8f71a0655139769e63da2a7d02aca7bba8459194fd24caa3b82fa8ca7354933147b3e906f5)
(k 0xe33ccfb1b4e7086c9c7d154fd53d4ef508bbedc6819f2799c2738435aa3eafc476528298a53955eaa1))
(b 149
(k 0x3c453bd50d3e4127379b4893d5e2499f6a112229dea9ca1e45ad44e5e678a3a29cbf868fa8d92e4353914f8ba3ea9c74c54c5eaaf)
(k 0x3151682bed1d1dc6f6395649d030c793863c150d81bc4933e57e7aa843152b3eabca72d4256c72655a21a4cbccf55a90d3d5030da24e61508ba3c8a2448faf11657e9f))))
(b 82
(b 108
(b 149
(k 0x45539788f7293e4e73cc4549f474da9cc351b17e272f3554e7434bf18a4dc763e23a9f26d294e49309f4fe3a86a9d96f5)
(k 0x2271743d2b17d051367aa0a849fe6d9f2799da7195a869aa7d878c350946c7b06d4363af54ed969f1aa798c51724e52931509214c68ec7d0d7a9f2769f69d8e30b0c5ce38e9aa86bd596c3))
(b 96
(k 0x4a4bf2f4cb29cad3140daf16b8a9ca4fb2a696bd52b414f95f9e6e10dd5f86d26ccb7a9027d9b673b0c0be9f2f4b90b91e922bf789eac9)
(k 0x8a63972f13d4db24cbf078afe7e49c9f2fc5c93e6197f3f2293631c31ced38e7e7aafcad1c84dbc4e308bb75f6d73cc4da7cf536ce130d02a1)))
(b 108
(b 174
(k 0xe1098cbd37bbbd417e914e562266764f841b1a1ef1)
(k 0x1f7554ed0d053b845af10b1168c64f9fe798e1434637ac7c869ea7d9c3110b15383e06f27de2a73cd0f2fced38cff3ee2e14ee143cb11bcfb40829ef520a9cf3264ff3ecdacb))
(b 96
(k 0x1ea818dac30e140cfb4f9ce64af4122c922c9f38de23682ab249f1146d7aafc17f03444cb7a9ce206bf134811b49f21a888c64d9a5e2b1)
(b 100
(k 0x2062d2fc27e0606ea45e27a84c0d0a42d44d7e5d0f111c2d819923f9372702d9fa4e6b8f6228e4648648f6f13b44535c555898681)
(k 0x7a936e7093c25153d5629f21cdb30c0d284ac5e26a9fe7dafc93))))))))⟩,
⟨(b 133
(b 102
(b 111
(k 0x2647f1b4434ee3f946812b44ae2289a466c9de79)
(k 0x5f926d321c1ce7631a9ca32dc0fa7328d3e4ac7d56b9420d5a519165b9a62269da4f354ad4edd1e283a268c9264ed2739d07778b5c9d3b48c779cb0f8683b9e4652dc3500b0c50d288313c9f6567f))
(b 109
(k 0x9315a4f96a458438e2e72d4d3499e424cee568792b546811a64f89de6523539468512b39a4e2567343cca56911394b591a74395ce94a3278893afe1a898732b5130d65699)
(b 137
(k 0x634eaf46f234ef24cbf0e54c8fa468de7f97e49ab4b503fc3d2777926146eb5a97e889eaa7)
(k 0xf1499f49d13b6d9e2a72d5230e55682157ef11b4eb5396e13b3e91b274f93a5a84fdcaad13977a9cb92d4969ca9f2fc34434b593845a9d0d2760e78bd4a3))))
(b 115
(b 137
(b 176
(k 0x444bea722cb52b4a3)
(b 198
(k 0x22c9d164690d34b94e51a0448e6a90a1a8503595a4299)
(k 0x7d2a49d13541962991ca8b28c5893a3f946459074712b1bc8b4e90a3e95a53837a43474d50d4c9475f07bc868e80a2a7e82762b112a65673)))
(k 0x4e5ae45c34c724cdf252478a22f96a4994e080a1c8b39aa414dce459e2252ef3dce69d6395a22c9729c812b47d1a6a986b44a30e768a22849ee0995fb4de29484cab5cab1))
(b 205
(b 109
(b 70
(k 0x1016ba3c7f2326bab4f71a25a9b6e70a6479b6464db459e251b1c4ae8e99a7e7aa26d3)
(b 79
(k 0x266851a4990d995a62ad9ea78a1aa19350f44c4093245889c9c9a4e8da3c9cf8323289932102550f64e3c8a520485878b51a47122c991e49b6b1de809274fe573b)
(k 0x13eef23c49dce7e9e286a9c8b2d6a7a6695a8e89b4c2d5ce569b66b8e7394b51fc8b63877a8cc74d52b485a653)))
(b 137
(b 103
(k 0x1de4f1944d073dc37dee888820ff11298b5c3cf202f0f8cf6b49cd410aa9178963f9b68b07393a66a3a0e266a949b9c0e27725926409322276b4ecf2b5)
(k 0x459dc8728c3c9165193a49b1c2949337d1529877d24e544ccaad))
(b 123
(b 79
(k 0x23c833d49336cf10ad7394e78b445a91e3eae480a2278a32939725f8a54cdb641dea7f9268b)
(k 0x11749689ac4d48b6897e6da9c435b6788851c4792347d4ec8b2d5a272a3c4796a459a60e6d1404d32fcf5299b61a2df22cb539c5ab94db3d4ca83))
(b 102
(k 0x5abac28dd6789ca5f9b68f2e4869725193e569b65f88b2e5213c4f569a0c22cb56897e699b67aa9c0f2b568972789ca8697e49dea77)
(k 0x22c8323c2a46d21c8f689be6d96b0d1dc68853b45a66d96af5)))))
(b 79
(b 232
(b 194
(k 0xd1395191a6689ca6dac42e6229088cccdb6464ad72b1c4cdd66da0e2d5cb0d16aa69b690a0e22d0d2b5ca27f4745533889fed9)
(b 208
(k 0x13383c451336d2748445a26f5127524f59aa4641e427e9ded9)
(b 159
(k 0x22235ccccd2d17e889b227abf514d98ca42aac9d4f)
(k 0x99b64f514393a4689c34e548448d4e1b27a9a278a9e4e83d548ca269188cac4f10c7366671144e6a9691122cb92c44cd7eeb4b414388a2e4ef58687d4fd3341e42d3))))
(k 0x4ba2cb9256a2a3283a02a4a4278ac48c858b9da21172b72a4278b1c17eef6985ab94b96d9e26fc34162479597e539de1632b2d60e90b6428f218396a086a0da66da2e4ef5))
(b 109
(k 0x975ab44bf48439da27aa42d3264939163f9fa99a9eef0ad779a6738fe394e722d8e5b87f2dcc721d6b2b)
(b 85
(k 0x246a54a50d25cd906d4e952256392a5494b83be8f27147c7a7eafcad0f528c422dbe6996a549327782368f2b6cccc3955a6b9a65a97290987070c39fa26f5)
(k 0xbf24cd121c5f0db5a98e61a2c4351a116db2fd8e7ba3cd9))))))),
⟨(b 82
(b 153
(k 0x37a7cbb3ecef0e43ecbb638964392a6598a5e9c237ce441dde20eef3edc673a4c36676a993a76a968dc5409f8e94d8ef5)
(b 125
(k 0x7dbb51552ce118637bccf124c364fb37a121ed094ee2a8d9161c7073ed0936526ef12a3f90e0fee128d9e5388b2354716c6d9c74b21c8ec6d86f5)
(b 90
(k 0x1b6289267aaeccf314e10f4952849108b0898e7a98a3d87a59)
(b 83
(b 44
(k 0x1b2930fcbf384c53d42fceb7e99d1b13ea30d422df677c443f5e2799db3b)
(k 0x123d0c63a8961f24c5546d3b13a23d1109f629269d1bced0f53b0f964172629165fcb5113d4930f9441648b9693a3b8e73ed7639))
(k 0x53aecd71ae93314f52e51b12a7d9de38d2631dea63)))))
(b 90
(b 89
(b 64
(k 0xb5c7430dbe3b9e63d92e2f90337cf563cc44ade6759e276b6c276d67ea570718662a36e71ea719be61862ce656fb)
(b 60
(k 0x21a3a8167e8ce1102491114ed4ac5523a259d6959076fa065a8d408cec4d)
(k 0x4ec0d4a130ce72aa56212141f1932a88a0be8d955b610a76418e453e561089ab592a7e9da12afd3aa761eb535acb540c3d6631b4ee7e40c4d60d6b2543d5c67e9ce3be3a3f52b75d4e0e49)))
(b 159
(b 64
(k 0x7b3f4ed3d4112d4958227da5c3d04b9955395a769116a9d)
(b 92
(k 0x1acd53ec7b384a714c450513285a3a88a2d49a77)
(k 0x154194429f87a7387eafc771159e418e4632542fcee428931ed864a8fb4b8659dc8324d5a1552b3f4ed4ed1b39924568c62b5067392e3c46330cbb424fb114ce3a87a51)))
(b 119
(k 0x244e73b4df38c43dfa95bac1edea75996a710d3b5d62323ddac0868efd2527d99c597aa76bf)
(k 0xf13cd03067afceef50f353cac9d4ec2ca1e951146f037b555a809ea6f8df3958e1546720cdb1cd7ebb))))
(b 98
(b 89
(k 0x2d49a452843918e2a96a0e123ad4df20d233a904311266f98e7a86ca4cc752cf572877a5c8724cbd3cd960d93abbce72c44d48d6a59)
(b 159
(k 0x759559e889fcd505ea4e626cb94254b299ad63a9ea7e83297c390976a96475a9a36cb37c268b11dc751bcb2358f60feb11d47b1dccab5)
(k 0x12b2d43c4b52c872b1cb537e025327c5881fd76658e41f084312d4ca0b8ee2289a429224f8ea136c72c4d733c310b2589f667b2d2a6f)))
(b 186
k0
(b 114
(k 0x1fc922a9566a964ad22c6a9ca3f9be03514cfead6c9ea15a898f48b5cd2b3f58e6130c248aa418819aa719de75c1cc21e9b673882116970414192a47b1cef72a1451)
(k 0x3ccde779f6cb026353299d4972e46f30862328aa3bc551d42b5964d93e4798a6a972611247a1689a2cbf485)))))),
(b 159
(b 192
(b 137
(k 0x5ad672051ab540c9522a5fa0ec115a9ca1abb)
(b 117
(k 0x78a9a9f0c971a568697696894ad68d81cc4648fa5196a58a1acf41c3c53e6ba1a8ca0ec1)
(k 0x4a522d70b728dae0dd4fab4cf40d8ef140454860b8d395b96a2c59e4ba1ad537c2a4b15ba2a8495a15ac72de0ed1)))
(b 137
(k 0xc199c54cf2d411a4aadd9e608fa4ac6d55c9540cc1489772f0b1bb88a92b771f5763a95e5f96a67c7c28f155b97e51cbb4ad2f968b75a9152fcb56085d9a56f2be3f07)
(b 177
(k 0x33d7e719628ab3a252bf17eb1bbc7cb71d25a8b76a9628a9e268d1c91094afcb5bb96e8d834a7c91589a32f)
(b 147
(k 0x47d474bd1b4350105196f3163a36d1)
(k 0x1310c3434f16a83b53e8696ad509574a5e81b44d798add1f404838d151d071763e95264c7c5de3e48c0e62bf1699897eaba368fa7290ab2a288fb1cbf2dde2cf)))))
(b 167
(b 208
(k 0x68c1d3133cdb)
(b 196
(k 0x36d351b70d0d9909e26daec49e0e5ba626d8fad1091689626291d4e51f545b6949b25bc0c719e293a12689621a3036d98ac9)
(k 0x36d5f41d215dcf90f1ad8d14855b30cc909f5dc0eee8ea271f1b65fa1a68a6a6ca523c4d934d41474c938cdb436ee0db68c34c54a4d9505094d4f1af86dc35210d186aa429db66897e6cc0ed727)))
(b 161
(k 0x97afc4bd8e11ac76cb4422a93aedb25f91267a525ba1276cd44cb06748bf2549117eb79784fab4cf36cd709f4a91a48ad63ab1e4f03)
(b 151
(k 0x2fc095a4aec9f2c4b52e4edbb8b55aced489b62556b4b64f2b44cb73a42d5b289a4e6a87ccc5074bd275f899afcf93651d4bd7744db70d)
(k 0x11b8cc0c13380a5f315fc35090a9639728fab64fa36d11be909a2849626199e0b58ea02df12760aee5dafe1adb354ed)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x80000040110100000000000000000000000000000000, 0x40000000000000000004040104064c24104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x400000040110100010000000000000000000000000000, 0x4000000000000000000000000000c404104c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x40110100000000000000000000000000000000, 0x40000000000000000004000924824c24104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x80040000040110100000000000000000000000000000000, 0x40000000000000000000000104864c24104c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x400800040110100000000000000000000000000000000, 0x40000000000000000000000000004404304c0200000000000000000000000000000000) ∧
ClosedState 279 (0x40040110110000000000000000000000000000000, 0x40000000000000000000000000024004104c0000000040000000000000000000000000)) ∧
(ClosedState 279 (0x400000048110100000000000000000000000000000000, 0x4000000000000000000000000000e404104c0000010000000000000000000000000000) ∧
(ClosedState 279 (0x1000002040110100000000000000000000000000000000, 0x40000000000000000000000105074404104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x80001000040110100000000000000000000000000000000, 0x40000000000000000000000104c64c24104c0000000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x2000044110100000000000000000000000000000000, 0x40000000000000000000040504044404104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x4010000000040110100000040000000000000000000000000, 0x40000000000000000000000404004404144c0000040000000000000000000000000000)) ∧
(ClosedState 279 (0x80000040040110100040000000000000000000000000000, 0x40000000000000000000000004024004104c0010000000000000000000000000000000) ∧
ClosedState 279 (0x10000000040110100040040000000000000000000000000, 0x40000000000000000000000004004404144c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x400002000000040110100000000000000000000000000000000, 0x40000000000000000000000904824c24104c0000000000000000000000000000000000) ∧
ClosedState 279 (0x40040110100800000000000000000000000000000, 0x40000000000000000000000000024084104c0210040000000000000000000000000000)) ∧
(ClosedState 279 (0x50000000040110100000040000000000000000000000000, 0x40000000000000000000000004004404144c0000040000000000000000000000000000) ∧
(ClosedState 279 (0x11000000040110100010000000000000000000000000000, 0x40000000000000000000000004004404104c0000001040000000000000000000000000) ∧
ClosedState 279 (0x6000000040110100000000000000000000000000000000, 0x40000000000000000004000904824c24104c0000000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 186
(b 167
(b 124
(b 190
(k 0x21a344e556ace3d304dd24527)
(b 82
(k 0xcf70afcd1394c515a4fa228ca02629ea2f51f2ccad689c33f1525998adb)
(k 0x8d294b157d470ea468cca446723edb5293422527269ba468d2488589b6b2a248124447d125d17c8fa344199e709ca6895544db64d52e0c3967e849b68fa52939c2c1)))
(b 174
(k 0xaacfd5749c9fb4d3910d8e9d214a7695b1d59e7f6b15b939d2abc8c1b6b749d1a17edb364e55293291982135672f)
(b 204
(b 129
(k 0x2949d2cc890f2509124e9232f0595996e48af4a8b5697a8e13a52ad4751e4adb5a471d0ad5b91215b1359e5e4ea3e6195257d6b5ce3a07548aa4a127c9d2b57a7d)
(k 0x23ae50c556ace8f8525c688afcdb464d986aa41c75552a5e8e91d4e97a59a3e06dcbe7b3921e5997ee54661ab10b186a028c95ac316a5f8b3275caa891397851b94db364bf8ea52e1))
(b 104
(k 0x26b5743491070b9cdb4d5d28fd7c9a9c248890b44e17388d294c12cc7d6ddac73a6a6d9c34714f3850d87abeb3a4f23)
(b 224
(k 0x12252932b10bf5bb0c7d0bd3ea9ab5ab66da46d10fa4e94a80a8ee1)
(k 0x29f2349c7d60c1f57a5895b4730c28ea553d2f58a3e9a86cd7d2f30e1a07dafa8e8948c1334f73a0e48a46bd1b72f68853c6d4eaf52f2ccc1295c37b))))))
(b 159
(b 226
(k 0x2954d29e80a326f93e2cb273954f3b61b3f1a26f9c293962728a7cfd0f6cb9c40cb31f5da709ce8cb3c2968e1b2c149d0d5942764e11aad2756ee59f96707)
(b 238
(b 192
(k 0x8fa7c1cb0d5f852afcc12cc9d1f63f3f064c7e06cf28ae714d4e5414667f07)
(k 0x52c7c7094a8b4e51909e9de7ea6a066782fcfe58cfd03a2a5ed90b32471660894a034546507364fa4fce1434e74050752b7c47cfaafaaeb3a5e8c92309))
(b 196
(k 0x46bb5194fd1f0d976ab68aa328f934869be84a9e8fa4ec10365db4f49ece869926e9cabd8bf2963e7d)
(b 208
(k 0x19e5b93416ad92c4bf474c926a95271094653e8a9ce6ca0ec123e419b22fcd947ce167a3221272af4d9474d573a2a36462d1a8fcfe0e7d)
(k 0x84d250d49c3542963ad976a033f1821b2ad434bf72a86adaf7073251f)))))
(b 158
(b 204
(k 0x43421b4980a526bafcad31417ea98691690962a7b950333c294a9c19ea72a0713344122b1609523e8e568a26d9)
(k 0x57d67172729b2b3a9e21b1d649cf2f48c719ce8e9b29a846d3d0944da2212a56499f47))
(b 165
(b 182
(b 82
(k 0x32454992e122c57e3eb5a5f0d1a2165afa7ca3afcff394af54864acca930caf8fa5f3f)
(k 0x9f8eb835ac0a9cc974dd4bc811574ff07033246a40ed6a53349f9c245962649ba1aa979b667c0ce157d4723e45b254a6199a4d))
(k 0x9fa0727474a7a4f013252f04fe072737f0625ee13259f1f1579f81ab4d81afcb736cd993ab2a1a3eaf9be67a9f0d086afce52064f07))
(k 0x8fb650721a5f86dcfd5f294bf51e3a70836dc70d30cd18990d2e460a9a59a2a7394a6da3ae109f9f57a5f96e8891ad16fba4c940ce5)))))
(b 146
(b 174
(b 196
(k 0x5895a6496e84bc4e10c931de2629ae5dd1d43dcaf734d1337c44d72579ee0af4ab4d220b957906abb4ca75296ef512767a126f894ac45bb856b31cf50d248a4e58b4662ef)
(b 192
(k 0x1c3312c49f394f91a2709caf72e4779928fa1a94bc4122f75a986639be5b8d332572f50d17b9de98a525c98a6a82956e9f244cf78848a94df2e4b77adac6783aaf4c7254c54a5ee569765b9bf23)
(k 0x13143c5c94a67a26067abb7d1d0cf70a12ef3fce53c6ef1f48cf7)))
(b 182
(k 0xad689c243e1a67bdce33fc16aa56889f3447d2ec2e3476fb84c75c95e6a98a5b986f5)
(b 158
(k 0x12b774754753cf9)
(b 168
(k 0x14ab5c9cd14d4df384cf17693a6267d0c385be568bbb9d7733)
(b 180
(k 0x384435233255b569c214ae167bc5010b5b449593a120e556d6cd12d509528fa2b6bd6f895324ad30cbd67bbc485a2b092651a22629e2295c27184856286a6a64c9c909ca789c34f38e46f7)
(k 0x24ef751d1d38ce7394ff0afa3856b94f53864eef1013964e7fc8c37cf55d9fe4899f33))))))
(b 114
(b 182
(b 165
(b 226
(k 0x5ad252d3dd31574a49ee72c3427da6979b703)
(b 242
(k 0x526e35b49d431f4e91015c64eaea935f1be5f83e1ab033dcd93952a5b92d3551d2831f40515394fb3f41c14ea92d5c27293e1ff1f3dca93967f47)
(k 0x436bf1f0ca64a722ee6ac7d2d4e4f7394fa4acfd3341d2f04ca0c971dcc92c4af1c4810d55ca949a11f41afc41992a5364ca0d38f9a4e51e52b5b)))
(k 0x5ab6cc31727fb84d331cb135535345030d98fa5e568e54fd013843861e93a7284a0d1d918ad838e53850d4f8c95e4774752f28297c7ce3139a8ad693a3e97c35b6f7))
(b 174
(b 192
(b 161
(b 218
(k 0x63b252902ee0d92a52dcf536424d7e2fcd318c7f529ead5)
(k 0xb74fca560e7b7350c20e8a7aa1ab7ddd2314d0efa0cc4c936c7a3267e2a357324655bd435545fca6ee4f6478b1b2869ea638bd94aa22e49f0a4b343d4b6b))
(k 0x2c4d9584c7434b35cd431c26adad2f023e62e15f9aa9f0bf698adafd6b98a9a1aad337cc9485726d8bf47d254fbd5230bfb3894b24f5282d943d39465093850623ae14253e4751f56cd94bdb6f7))
(b 102
(b 196
(k 0x4fdee98dcd5150d154343d532748d2b7c7c4c5ee78a8a8ea876b)
(b 204
(k 0x9f03bb663e92ad627e3af51773b9a664bc436e3ab28ca1e38b48d92f7)
(k 0x1e27cdac43dee74aef234743250f5deae2629193e6d9bf5759cf747732d38db53535524d95143d4efce932ab9aa64cc43bd7e34cef6c993774741dd7ea29be6ca928ec8eb71f)))
(b 112
(k 0x139b59234e531ccab6155315cd4356e3b3f0f7adae6a1c3cef13187a46a1ad72f)
(b 232
(b 188
(k 0x1094a50d31d1d36cef3d54312a2651d08378b4cffcc9de59b642e5ea56a12729e22c4bf344db7b88ae65232ccb90ef41a8697a64ff36db269)
(k 0x19cd9154475ca988e54a4b359d737bcfce90f772ad72f))
(k 0x3dc3de46989ea6fa3b3f17e5c9b26da9a37cd99f8da59e468ea871f)))))
(b 190
(b 168
(b 102
(k 0x13f5ad4347ce141da72144fdee739c26ce2c366922651d72a3e6f9c35b)
(k 0x37c729a26f9c6f74747ba7ed90d9729be0d14ca735b59d3f7b838d7ef739c29deed9384ab770f780a628ca0ea1ab66ca4327))
(b 156
(k 0x3849a84fafe1a6aa9270a12f138c1c2a55ee3e9493f385494a7167192931ca538eb6f7)
(b 167
(k 0x11d9fc7d0d2dd3d49d97525475ed6b0a7a0e925b9e2b7a3e93d6c474c943535b0a72b582f5b258992552967e71e2c2d7279ea8aa3a42a4a722dd2149eb707)
(k 0x16f0f1a69a94a70a929ca3a14a68c34969c3275ed5b4c429ea549e1ab5af6adb661e84bc4df))))
(b 218
(b 176
(b 192
(k 0x52afda7353d5213e4df38ce139c0f53bcd6ee9f9b2f70e3295e27aa32b2a7247d652d52d4e5b2ef)
(k 0x27f1d077b7e2272a5a8e9ee1b3993dc652fd1d8fddd0f4bc15ad943e8e7f9e2a1a7e274f138cd97badca19de60a8a879e28fa5e18272a5e5aa3eef8e8a3a751f4bdeea5))
(b 180
(k 0x3c5271c6419a2709727c9b672afc6a898bbde292972909c2a5045b8447582f1395deb70e77c9e214b1f28e98a4ee72ddde97b644f9e26d84bdcab17085258ee7295a21ce9d1e51f20db2f7)
(k 0xa3bdc2fdde949ea6ac9c7b84c934655fa94466ee0f56f962195996c9a46cb32649ca4a9aaa54763e1a2f7354df38439e4270b64e393be4b7)))
(b 167
k0
(b 198
(b 168
(k 0x836cd3d314461a70e64bb9668fae62a82661b7749db23510d989ce84886bd5be8390d5ace741c106992361a70dddb38b)
(b 176
(k 0x86bbc6b99255be56ddc2342c902952cc1dd1a166353bd2a329a6ee60b641de78e6465bb8ef2d6d727131a3a7249de2809ca2238b394c149c525be98a1e93daddeb7)
(k 0x60cb75ad2716e86a9e84a4ef1)))
(b 168
(k 0x5de1a56c9d09212e139c345ce7aa0e5cad671b7ce52720a573c7d2746531c1a4249d2d396d648439d99aa9a71f49d395aeeed9)
(b 176
(k 0x72c74a521a4994ad911fbbc9c5dda65296e16f97dddbe719aa25b6b93bd40a746b6447db29c8cab59a6ee60870b7c4694e86a7272926d93e8bf5ad6f3652f938349f57b08e9fe5a9396b6b4bd4aef)
(k 0x2126aa7c833d4b939c70b7cdb0d998a2a23e594bd6b78a4f0f)))))))))
(b 182
k0
(b 218
(b 98
(b 159
(k 0xbbb840b79496331395ce262bd2c42a54ab7708a2adc9549c81304592246d7888fd3c8f98273a952f0a52a6d6b76cc3d191e25bc3c56ec59c33f8e8e1345be0a540a5f3f1b64f07)
(b 149
(k 0x2f7231275994aa39ea459ff073642f4246a75ab64cfaabe4a2854adcd12d4bd255ee679d27c9e2949123554b0f)
(k 0xd962c3c3955a7a92741d4716e52c3c9934deeb11626ca3e529ea2c4a52b4952f5317c9d26f852a4e9fa3ef92cd474bc12ab34e547159270709fadd2173c3deed1)))
(b 174
(b 192
(k 0x6ca52639eb3127d4d4e4f907aa56ae9cbdce5077b6662262bf31cad364ee78827de277a62bf6a87bc7d193944894a4f9ea60bc5938314a8c9f27aa3a263657b82dcc14fa95e36b)
(b 188
(k 0xad2ccc93043bd7e7b8bf4f9b6679aa2aef76486c97e67a3a5999399256eea5)
(k 0x98aeea53d4ed3651d2dc7b8f73258b4885fbc58b07aafe4a879dec5cc44c61e7b8f58edad4a0f1879b33121ef74756f3f)))
(b 158
k0
(b 180
(b 102
(k 0x1495fbc42de7e6492ad139478b064a9aae109fb660e93a529e8d953d274763e5ac6d16b949b2a9204953252f9885ad3ebf31c67a54ad2bcb31b4c12040fecf5fb25e2ef)
(k 0x23eb32b4f70bf63a526795a78878bbdb34f062b268e7083663ea917ec94bccf77c9c23ac778a427092e619c612f3131ce318e68af64abc5deb7))
(b 176
(k 0x3d4f711d5b97e7a96a619be7389fcbd1d2b5eed106d5983c6fecccfd7e4092a3c63ae11be0a55fcfc954863a709ea485332dd1d08eadc81569e33f12b1f4bdb2294b71b4810b76398659a564eef)
(k 0x182a53841964ea93446916427ebf2cdc29092a17e694cc910e15f91652a728cc9d9256be4b7))))))
(b 158
k0
(b 226
(b 98
(b 190
(k 0x5b94a639a30d384ff1a27fa626fba50127ea1acec5be5071997c9321ca70d3cd187a0ef7)
(k 0x4771693cfc9533c0736f54ae69383bcea6daa53f33ce7c585ab84e50a98e9b27799e93bc4f9a1c3d2f0b74366697a4252a1ea3a3a938e562d1d4cc5a9eaa19cab79fc1cf7))
(b 174
(b 192
(b 161
(k 0xa531c295315f96e2959e62cbc17ccf8682cd3eb72b4c134d4a629b2d5)
(k 0x18f4d1299899e09f52afcd933c29531949b2d53461aef0a570a524b98e6798a6cbdc7ba7e6a9a66c9864584fafc8b364d530e1a6785fb44d34a662f5))
(b 204
(k 0x21b2f5652949487966748c5c3435716b9ca5de7acc45fd4a9c9a659a5287b16f70ef9486d9a26c9ca6ac36fe1eee11ea7c9c272931394f53e57f0d3171617e7ac351936ce9396871d)
(k 0x87bbcf12dcd94745fd777ba3aa18b9a94b750e632f)))
(b 167
k0
(b 176
(k 0x3bc5962e7eb72448137d271de939a24499e950e5778e5384f518b2957e5a8b2ef9f9f2618106c152bbcd130d0343)
(k 0xe149cc3474950ef5b8788d33133ce749f160e5a8c34e709fadda27799e70a4e52bc4f9a1c3d2f)))))
(k 0x41d9eef4bd1f3d4e933283be483b164c56e48a12a79b2609f3333dc364f1689d2244b7294f1405c286870a026941d3934d47244b7294c5c3def23)))))))),
(b 114
(b 165
(b 117
(k 0xa96f9c73f44cfd09bc35554654f6fa0a8993d71bec9c90aa4a2212edf869830707946a263ea1a9f)
(b 103
(k 0x79c04f139d4f0856ac349f3f441d3f6a9c26dc4c454e76a98e689b71d10d839c21168cd9db651956789fadf1558aa3a4f87ec1c79275be428a6a7d0786851ea7354351d49c1ee3a86a4f3753dced9)
(b 173
(k 0x619be83354d9344136974158e7189d11d9f8a28d49d135ab6c59d4f5cd361524ea7f6553c795a9aae7)
(k 0x98b0c1c6fd7d8df839c238cc73fcdf3ce6209db5d94b541cff4447953c85738829e6db354c338cfb9ca2c44eeea7a1a938af454db4349f9b93a53c9d9f9fb1d))))
(b 161
(b 123
(k 0x2fc2fdc64f93636c6741c9f5384fb8d0519d844d952388f2428fa4f924539263fa02242a74da2258b9c8384da1e53d2511739be99a068e842cedb640d3e8b)
(b 137
(k 0x202ab88b7c11dce9ca0e6d8ce22ae736e3aad0674149d45a2a4daf438d1a81a7c8aa0a719b64f933117114ed0327dbe26b1536c27692b9a7642c85cea7)
(k 0x5fa3c9b14e739b68493e949c27f97e207314341365393e4eb564e84a1f376b9ec21ec173ac45394658893c5d394fdaa4989b2a5073eca31523ca7d7ee3)))
(b 163
(b 200
(k 0xfb3db450139d1d27c9893e7389cd249f86b544f85acc5273da1ee10854594e56a1e0de4589cff4e8c2db)
(k 0x39c4d892ab425d16359373163b6cfb28cab35428cf64d91622c7d4253e7d83dab49b29c25e629ea028ea2c9d6db8ce1036cfb77939134ad1d9fa5f0d))
(b 155
(b 169
(k 0x25b31424df49c26d8e559a26fc04292d97486fd3e7e8b9a283a6e4c50d93cac29f496c9ae2b651939a30f)
(k 0x49d2b51cb14344ae1ab990b4f2ac3c91a4293b3f1b61aa8b5249b2ae628489d2d4931bc9f1f48511a499364e9654454945cadb2ff))
(b 169
(k 0x719f47927453c51498a94b9865d2b46c9cc2f4c37198e869c26d9ab490d9469474acfa4ea1a9f)
(k 0x1013841f53e6fa2241a0670a02d92c505345531b2202bf4545d41a3a339fe4c4144bf46bf49d4fb8c53a3a61a0a12f49475c625d4f26d5349e1adb))))))
(b 90
(b 104
(b 155
(b 180
(k 0xfb0848b62931689e3650c73385a9ecc7364434f0d13d9b28f)
(b 192
(k 0x4c58aa299c8b06f6291621274ad068d142131c8bb2a926cd3cd51a2809c26ca3cf14844058a6a986dd0d16aa02619067098f0d0977d829aacd1808a2539c2d7)
(k 0x4752b4547d07b31da2289aa6cd1cf52029584863a7b4352b25cd52e68db669ee945c31e023e9ea6886b92eab5983db44c3354f135cab3863a29efb29cf1053bd6ab0d23db33f)))
(b 169
(b 192
(k 0x68c34e125cd52b4f132cd9414789163e8a6c713e639966195a3fb8c3c692958a20ff491cd7e4f90d25cf33c566d7)
(k 0x13981cc5094ad150b36f8bf28a127ad1d1b53c59ab60a3039584bb7ccb524f53669ee945c5f93e6898e0933bacc7320c8f14c9f1f5ae1c6f16ccfc53ea67898e719e70f))
(b 99
(k 0x38ced1218698e8c9c687a1262bcca7821144d51264e7f88ec34dd4c4b39f9c6f510d9b8598864e31e1e0bf6ecc4a735ca223ac7434d94ecd740e7ef1)
(b 92
(k 0x4521a3fcdf3cd0da79c6ada56e9455171da14ed937ce34c5ea37cc7455e214ed12ade7271c60556cad4c317ee37a92b384d5798c729c9332cd12b4ab355e33f)
(k 0x53b44f532cd738ce93b453d3f539d26a96655823d8ef187964799ea78a126f878b7ce123cc3156f32b6626c82fdc686bc435e6271bcc5aa62f53667e83)))))
(b 174
(b 158
(k 0x2632b1538ec5cd95dc2cc9f10cdc8693e1e68b4359e6598668845ac6aabfd056ccbc3ed25434c34053132de65f9b327)
(b 161
(k 0xdf0f6a718e59859b7d4e6b97ed113131cee8294e1670d3640930f49e92c71459e8b1275388a8ba5e9b828c34691c44956d174bd635989b9feb9b661e9f)
(b 165
(k 0xcfaab866327404598f2a4a7a6eace0db5a98e8b30cbf33cb327e1b3f4652f086a7d7e37d4e13edf5999f37)
(k 0x1ff315150d43d1b4ed53086b6e027da328da0b3f4bc4058e2d7313a41b68b344b327f16b38e13453936e573f4be1a19e8b29cdb27d094c436d1668ace6ef3))))
(b 129
(b 64
(k 0x54cb35ede279cdc6941c3f4b34dd3b28c5c40445a794e99a3a3ea5ee91f614f4937ce7789e70f0e78e8a7c74a730dea7d9664450d32c9d79a761166c93ac74c4d72cde33f)
(b 54
(k 0x29dbe73c044f9ae61a2265bec6198e22aa786845b15cef541c43d8e6b886b7cd788af665bc44353793a8eb1af6958ad2d4a77698ef3)
(b 184
(k 0x1e6a9c9c7b78c34fb0db45531789be829f6c74a4fd46c4756553e7e16b0d404f193bd409b80b9cad27d313ecf193bb439dea53a0a4f9667e9f66f9ae49c7d22c86cfde651)
(k 0x21af54044750563a22f113b86a6ef30654e90a378fa1370d59b9c869ce639fa068938de3ea1ec72cc7b79829e1f79c9d3136cd9415db2b))))
(b 119
(b 165
(k 0x46c42911e451d3757a9e6e845a7d0d938f35325e29e6e80833abe9e8eac659048dfd471647d578555fa73e2d013b64f170c58e84597f314351dc58bf05929f172d5950a139475c6659c25949dbb3f)
(k 0xbf86bec7b3545fa029f9fe2282cafdf6e3384709166d84bb160253a1ae731c24e9f405aa4598e4d98a70bcc24e9f1277da7290a1abf405c6202b573886b3d4745d01475b6ed))
(b 149
(b 165
(k 0xa749e6e749154f33d7b045b14596f9ce8e8a7ba52767d4d2f037d3653d4d372886fafd3929d2f53d5e19ebf27e4e59c5c315ce17f0d22c9d4056a2d5394b51d2cd9f3f)
(k 0x6b9bef11156ba3a7f9e673cdcb51be74a0222e8b79a0a7fa5c7f89f99f2753d1513b5fa9e93b7de29584fb55e65a84454ed72cabf32ccf74c342cedf8093e7d99e2d4fb73a0ad9))
(b 99
(b 184
(k 0xed9098a6da12f30d72ad668798e679c66dbecff37cbf11d4fdce5fa9e93828ace1af513b49a2a7a8b33753b9f81457ee3124f537cc535cc793a1ef1)
(b 169
(k 0x49de26cafcb30e374a4e73a1e6f9af531873a6ce9ba9e3c61e6e9641c6f1275168ca1a36cd7364c14b5666ecfc0d793b552e8698e3a5b2719b65f9bf2b)
(k 0x49d66511e41bcf5939d3535ecc3af69ba9e9daa68e91d749641babf36de27f9b229d272fd1d33deb3f127799b32b)))
(b 127
(k 0x31d392fc930a6268363d8f24e4df24c932b1545101cc9c5514692499bf1707b55a0e5910d938de5f926719b26f849d258e45)
(k 0xb2e33d4d91fcad314db0fe6295a55b7c25727739c66f89fb65277aa72c7))))))))
(b 82
(b 104
(b 48
(k 0xf139c738e743d1b64c419cf3f3d9da6cb441ecfb2c8ce43901315cec706c9bd0d719be7a98607b2743cd71164b9ae82cfdf6bf)
(b 66
(k 0x48cfc1fe913da4e5090ec707dba52e5c90ebf43c2fce9c5a5679a369b8e7384ff364a78ce89bd46ebc67e879fa9f)
(b 99
(k 0x38d7ef5454d93ed2b46c4dde24ddea1cef53c5da8dc9cff11d7a9e6769ae78ba4799e30f)
(k 0x749ece339c5150e6b83d68ab939c2e4127d8c3489ee4e87b4474a2a78922739f6629eac71c6489da35df635d313ecc77481bdc66fbc4c73fc6f90e63bd67ebf))))
(b 99
(b 146
(k 0xd53fc76a1a8b91570bccbf3f457a5634a7efb11d8b8d20bf22b8d0d3864e978b25782fe42e317f0d515379fbc449d7e2c861c9d4720ea791459a98e322d1d04561b14a700db0e26739e2d531e7ef5)
(b 118
(k 0x62c59086cfd2f189a42d4aced45d0f49c24ef1868f67493a7d84e8f5ea1e727769141eae1599da9592b45d5a2fdfa1eb1743d27788b92fd274ae1a51)
(k 0x21b2710d2283ccf53c9167eea4a3174dd2b01f9445d058e21ea76c5c7ed4d4b2cc3e1e30d9d9fd3f)))
(b 129
(k 0x34bc408b4535e4e39cf58b85fbecf53fcb46f9fa37df62a67b31c5fc726bcfde27689f9ec9fb1ced799eb1108ea9cd7789f67a84e9ede6cb)
(b 119
(k 0xf336cf50ff7a8d2c71b60d2fb33d070508c4456ecfd177a9fabf43c315be3cc22d4e498f614ee324cb2f5659ce9d84e67ef30a79bace284a79fa8e8ebd52b3b5baaf)
(b 149
(k 0x7b78926949f6d710d6fa027f9f612efb244cf474ff7aafcf311e3ccf6748e76c88a658375be7f29deaaf)
(k 0x9fa4d4559d4743e22c7304dd32c5192e6f9ea478fe86a0a63afc17e772a87ab7dba6582f57f1132cf571a0aaf))))))
(b 98
(b 104
(b 66
(k 0x3c44dc537392e4790f0118e7897a7196a4f9e67a9966f)
(k 0x73cdc7d96a7f9ae13f95a1ee73d994a720c0849335e7e1e2c73cc8735cfb8796449887a7ee73d90616a638ce8b0f56a9e29fa1cb204193b453f4291471))
(b 129
(k 0x43d3f18e1e6cb39cae39cf13ce1e6b88bbcd533a4fd3c4fb3d8e431de27a9a42c9d2b39ea79878b1d96738e721a73bd50f3cd6a45)
(b 99
(k 0x174599c4a71143ccf52c8e2b53c46d8b2349e2434fb175174adaa6f9c2628e2c103dc748b228d2dd)
(b 109
(k 0xd2e959b5cd933c6d99e6babc1273fa22fb739b68e9ba659ae7e822cc4691bd2778b1c9f857b9d0d33ce17aa1e959fab5)
(k 0x1368888a7a8e265b1c1bebd88996719ba7aabc2f4df459ae5392643d0d10f6cba4a754cf308bc5aa657bd56ae1)))))
(b 86
(b 158
(k 0x1032a42ae06549272745cbd9d2153212fe4e97a2e390cf376062c9a48ba06af)
(b 200
(b 108
(k 0xe40dd61cfdea869c24518408af50e597172723094e80a1f03)
(b 48
(k 0x9b5ede2c39f6459265903d22a4e0c71ebc4f31ee1e5fa46a90b33d4b26b9fe9387fa2e1e91c0c639c2689165884d9bb4f7a8c72fce122cd178a073f)
(k 0x43c1cf0f2fc829faa497184910d153916619f6499621e2a73ccfb39c1277778b5d52078afd534f9f98e1563d40c8b32e1e45)))
(b 242
(b 104
(k 0x14e9105f2845241cfc5943c29ef1878788f4f53ee4e8b8e3364e731c7b9f8e42fd42488b25d)
(b 174
(k 0x167869f61bf0f2fcd778c9ce90ba689626e9167f9f67485f8b4b12bcd731de33f)
(b 184
(k 0x154589ba4598e68a1e45078c3c7a24cab2fcdd3ccc79f8e45887a229c20f916af)
(k 0x29e202912fe4e91a8e2cd9d0f202539162c888936968f4729d849ac4cb196d126c8b0f8bf434e130c30ca77aa1a55873bd56263915bb3f))))
(k 0xfb5f92645a7a76bda8e81ba50f04b8e5c2348598e4691bc79588b129d1111678837d7f637ab748a0bf7a8f6458e4691750f2c8b3bc5013d50d818392ccdd16458d225d0b5533f))))
(b 108
k0
(b 110
(b 76
(k 0xb11e66f8549744545dce05954974696baac1ddbe6b92e419b683952bf116439ce20e73a1c7a6b8bad10b15252d228674ec45e76f14b5492b4a239cf312754a7681a6f0d0e63fa2ef12e9169f)
(k 0x4bc0c5546c6b92e4790ea918469))
(b 104
(k 0x37c5528afc438e351c5145d371ae4f94f2722c8a7143c3903db5d264892e4588a650931bdce13efb3d4f15fa7e47a1e5d)
(k 0x17e3d1a46508758986459150f10f499864397e5d09fbf8ca588aa818bf0a770986b51cc6f21c7b2b4dd22c434de4594e0fb3c4ee511bc715fa7c8a91)))))))))⟩,
⟨(b 193
(b 159
(b 170
(b 137
(k 0x49a34bb4fcb52747c4c53ebf30405946a7d6e8f8ea938329836757d2b54d22b5)
(k 0x1493d946458e6d50c1618fe698e63ea2a8fc24f50b5989924a9165e9e2cf514a6884c7cdd2d59e6088d9537349cbb4342a64e4fd242464ea3b743e992b1aa65aa4e2ee7d54c7e62bf))
(k 0xbf9fb651f33cf523e3645a9d3315a4dd3054d47d0937e37013c5154344ac9f9fa125ec17f3f8dab78358d2b05ad3c834cd2b809ba72dad2f3c6624650967a2b0f))
(b 179
(b 170
(k 0x33c43e62cb27cdb404122b56a8e933cb55ca5e5bc249ca0295a1ea4996d93dc54df27ba0e2628d27cc14bc3ea5eafaed6b262a6a86b5aa64e87a56bf)
(b 168
(b 194
(k 0x52d64910abba6d252adf3130eb7ad34f0e52d4916c957396276b4241367d6a8b92d5b6909ca2f4c12d4e56c9960e5259f4a5305212626fa357f77)
(b 210
(k 0xbb6ca0c49d7652b54cb36cc909b47ee2609ca7ba727d23e618da649821829f5d9babf)
(k 0x263575dd074fd0f57c969cb131275f96a969ca98d4cf71b2424df2fc34db25fc4d3f3dd015da1f7b05fd4daa789ca5a92a65b742ef334fdbea79ee0c95f9868d0996c972bb93896ae6276b)))
(k 0x98dae2605f9b70fb5aa6569fa668fba427db20bf91a3e65cadd2999daff3950704fafcc132ce583a9e8f99e769baa5bc46ca269194b659233751306d4f9774b4c57ef7)))
(b 124
(b 167
(k 0x13efd32c8da2684a3e49d3532d097eafcf1)
(b 170
(k 0x3d5092e51308d8f898c6c30cbb8984fbfe62add25537aa1e84afcf1)
(k 0x5a94b01465090132756eae49136c9f33c152b95f93e529966d99e7da4bd515394e743cf1115a5a1289836e3edf33cd53945285fc7cb934ce5bbb1f09454cb44e56f9)))
(b 119
(b 167
(k 0x44d073f454d1f838f289893c25077eafc41d355fa029c96a17f1b29d4b2d67ecb)
(b 165
(k 0x54e6228e8b6f9a68499e236b5ac62d6b7bd9f28d1f4b91169f96398996dd5fc1c27e12177074257efd0bf26ccfaaab713)
(k 0x4ae1293a428cbb53137d1341c37db62351323e9fb7ccb80a427389b4c4d31fa6eafcdb4052109b264dd5c97e306465acae12f9)))
(b 114
(b 189
(k 0xf993c1d15394e92dcdf3fc9b045afe0e919cf01026dbf2d49cc13960ef104fc4e4609faa94e4192ebf3649d839cef7)
(b 199
(b 117
(k 0xb93fc89a4701364e5113919faf73d4f10d384898a2cc17a82164e9f1bc8323de27f87ea5cf123def07)
(k 0xa536cd522cdf084be5beb901f5fad53dd3e80972d926280a26789ee7a863bd4ff3dcf183845a7d073d5fa9b))
(k 0xd97ea0289a12e905ccc4e748e1289a2a21252b05152d513395b2f9)))
(k 0x1131b691a2695a3e7a9cf0123676a26f73c50f))))))
(b 199
(b 112
(b 170
(b 114
(k 0x11380afc4196278c54f51b245a8e95a1f07109749ea588ef1f5b28a9e29f)
(k 0x1deaf18683a1a7d19613f2f43db278a1a61a02590cf22d097783e97e8d3053e5ccac4ae1286a028c8a3cc61e8aa26a91b26b98e57a02212ef4064e3561e95))
(b 176
(k 0x40509364e705ccfd7e58a024e92af53c43dd095f9166aa32879ce6c92d78aed2b12d78a3265890a32a2b2cf1354cf424df458bf0eab527d2d14a5ab2db2ef)
(k 0x4258698cdd0f434e928e7497713074c350f9597677a7e73c042fe362fd3f30d0125472a728093ebb8986193b6b44c5fb162eaecb326e2d7374c49d54ae6a9c6e1ef73c4f5)))
(b 94
(b 182
(k 0x12b404e53a45ca9280861a02b96ea3e485962edca6dbe4d906db957661996f70c3695f2fd)
(b 170
(k 0x22ad53d5451195cb7cf715e8393e74a5e5cb641a70758d5fbb9d2aba1e97c242edaa6c9167a99e4d98e65952618425a69f4549133d62212bb3250f434c75ca0327)
(b 176
(k 0x6ccccef20277a1e9586caec9b3dc9330cc736ccb37cb93d50137484caeee690ef4fa442ce967798e7b95e7d0d932dde5c91680a1e3650995a942c4f76999e7a9aa6da02639966197287a5727)
(k 0x1ee84852d830993bb4395534e519424cb7b9df0f3d424edb86a3e908df789ea72a021632743dee11b2b48d5f53d0f4ce12f9))))
(b 211
(b 85
(b 182
(k 0x2edf3091ba7ec052136ccb3651923217693848fe9ea924d9966ca02f7)
(b 127
(k 0x58accbf1097bb0d2b48484bbcf50b5849ba6d972659eac9)
(b 167
(k 0x87b941cabf6496639576809a46c9e28ca02649ea13f0f72dac4367224e32b48bf7883ec3dca7acfc7f)
(k 0x272f90e593a02749fa7aa0e5ade277a7ebf2327ab7c879de8393ed90c37ca0230c292f94db02bb2c4c9395013487896ad52e4d92c4c33f9df09))))
(b 97
(k 0xe530c39509465262fdea246bf3f51380aec0b30d5fa26408b32052b44d621237fba52727cf113efd3d5523dd011f5231135992616cf15fa7ce736d7671)
(b 109
(b 58
(k 0x47cfd1546c90e4ca574f2841bd3a428438f46933d332712b809923f57e4ca447b8de848d9424f73999e1eacf424fea50b52fcdb7b9fb13)
(k 0x1275fbc4e509f24cadaa860bf49d348fe1fac148c247ba022fc9f7eb6413ebb7b9fb1313a959facf))
(b 49
(k 0x15a61b54972f49f0df2b5823e99e2fa4c37d76b920e4f9ca78880ba4fd549721270941c83972899f57667986bf)
(b 133
(k 0x2e4ef25cc32ec4256a5f90e1f2ad2fd767792e6196c2d8c927d5a4b90e6599e5998613ef13645b44d7e71)
(b 93
(k 0x54afcad2ec2333c41d016ca127287bb94fd3c592364b95d97cc3)
(k 0x30cb50f13950e4b93e0a950a1c9727c27dde5d952232dafc789b6659eab917e649e24f846619ca5c8f139409f2e9f41e61ae4d908cbe73)))))))
(b 220
(b 85
(b 182
(k 0x10904dc05768490290992f9364ed1098d9caf7)
(b 177
(k 0x93a6d1b4ace50ef839ee808d92e5fb8116677992959fc62d768da566ec8c2fd86778fd649664ea56cf)
(k 0x5c9aa8a9b278bf40e5a5ad7277c9fa95c352148c49d7652a8e365de59a570712b8384db756b4ae4e8f9fb01)))
(b 67
(b 97
(k 0x8493ebf39ccb364a930d0710761bd441d767a9b6739b3013c4f7)
(b 217
(k 0x22701203093c50d3dd151018a976d921289b94849e2659b61fabf8094ab9)
(b 229
(k 0x1075fa34b94acd92ecfd0b56c9e2459ca5c9764d23e83a5633cb97e872b74bb899943bdb27ba725c9ea78dac869ca7a9e2808db24cbf2e47f4ad15849eec1)
(k 0x7fbbe6249cf77290d7891b41dea2ecf78086db2501364ef0bb7c9cabf3d61253))))
(b 182
(k 0x152dd10191aecb3)
(k 0x8f9a53358d4f244e93b52b06cc563efd0c1699de5f966959230746c1faa9489153c50732cdb569be176fd41ca96c8aacc523177075f8a93f491a0ebb46d2b4d83c61b533259f27))))
(b 229
(b 85
(b 226
(k 0x24f0d43c365de7a9e307404e5101749fb130b140872c3552598e53c59244d0d43d0146576f7)
(b 82
(k 0x296f93dd011099897e7aa2a7bbf47b9f280cfd2b0bf7ea0e9fa36408f73d49961a561097eafcb32e592cf0bb374e57c82b576db394cb325ef13)
(k 0x25697b753f3f483aed1b24e9f883a56cf324f73f495c4d3f2eeee4d0bb8991a8fa1e7c93a959fa6511f7ca1e80931365097e8ef839ce465019f86d3e4ef3c4f51f27eb259e2027baeced3f62783)))
(b 238
(k 0x1ef073e52724ea947c235fac92ec36d766a9fa8ca026c9cb13)
(b 208
(k 0x11b44cfd41c36e26959767ea2a839ce30d9e1ef1341c5f9e26cbf53e7d)
(k 0x48c251541d193f47ec7ce919295977271bb131fe7ea3e80a328a9be6c869364f749e0ec1242a19f293a3e33d077e813ebf1fe12f9958c92ed4f47d074de267d))))
(b 182
(k 0xdb3f50d354d93950109cb95097b8f7809aa6ca32989fabb)
(b 177
(k 0x3e51b3f41ef237caed071da246bb7c9ea839de2c73141cb17ee047ea4687a0e779fc3dd866e919778fd3e592cf)
(k 0xef41cf912786bc4db3945f9de93a3664976529f2f51235d9faa2a7f011b61cb1b3757e465867e814b1b87b95928084fa470f3f576f7))))))))
(b 190
(b 167
(b 179
(k 0x78976bf274dd46d31465093251f34c4a9326997664852d2c4d1c4c92ed7ee5)
(k 0xb12fcf130c62e1e8ca1283aed5b54d4b46c9d04eac58e6799661992a589d46d0f405130d983ab65fa0278aed4e2966e987073a4f95ad5b46ebf21))
(b 168
(k 0x2552141cff455134053f30c535b280a268493e61884b64df44d2b2b12b849b24252bbb880b6495c24f1529014864e080d5ce5d2cac57e1272c8626bb)
(b 171
(k 0x186ed06aba57661a82809b65f94e65cac305aa4da026d97e6594f2139412b2b7499287a02899ba7294f0d)
(k 0x4fd4a8dac4c916293b74c316b06fa4e9b29576659cb073b64224ebb2fca737c2ee4f0f47d0153cdd3b61a9fbc4e9))))
(b 170
(b 159
(k 0x86c6d1905dc65b27a9e211aa12f4b12ec58976952d61377036b3d1a354f53c5196493a0d3074c5763c4d9354cb33d2b2709f37e3292a4e8686cbfc3d6a719436621514fa8e3546e12b7)
(k 0x694649146c4ac4c236bf33c957a9b678c9c8492276cad5307fb55da6c84a9db2744c255493b64ef76da130d))
(b 167
(b 179
(k 0x33cbf3c5094c42c4ed8d9768fa96db41c27d7e87a265d94b44db62a6bf43e0ee5)
(k 0x9fb74ff43cbb113a3962a4c64d93c4e547d0941c5cd1b08d5b94a538ea73d6e1e47d4730c7d5acb7374e5292a39ea729b2849e2bb839db21))
(b 165
(k 0x98c9519061b7d6e5392aa2a4f2133d0906eb1d4b5b9a6a6a8a564a33c5196f85bd2cbb2fc4656edd938954cd4384bbce946c2629e9f4956e81f6373f2955b47c956497713)
(b 171
(k 0x899d2d52fd09484e736cd93948d9da898ed47ce5959770d0b7354bf20e56b966217f07848cf27d1f08d6095e5f97632d315bc1db2ef)
(b 158
k0
(b 156
k0
(b 182
k0
(b 186
k0
(b 176
(b 159
(b 177
(k 0x3e92b7b1b43ea9652abe4a9ba998a5a55635ccdd5baec394d2ca96e4ea8686a3f2b)
(b 137
(k 0x16a609b4952dd5b2c652aba86a2a6f96a98a4e36a3416f0d5f865c550d2d51f52cac22a69b294e3fa5a15b655b96a939492d4e586827dca692d54abb)
(k 0x14951422d6e5fcc44366267c64df0b74699617ebb32c9593bc4a98a5a7e4692b532ed735ba8606eadcfb5356c8d5ac0836eab58e6a9624f9829593a56e5)))
(k 0x2957b14b84a4e5fc348d56d3f17e9ea2a6f9ca2c6d9424df2fe42bb))
(k 0x1baef))))))))))))),
(b 202
(b 167
(b 141
(b 107
(k 0xb3162729a213295629749b29c52962bb18a8da1a7c94a3153f5fce94bdda8d)
(b 125
(k 0x5fa94c1479744a94e5a9b4262a55571654a7a53ac2314f9768a52d4a743eb68d)
(k 0xf943d134fd7765c7295158942b0dfd5b1627c9d29fa5eed52c2df3f638f9169a8adf3f43c234aa1e8da30b1f1619ca52c6b627d3f2cddb312fa5f99eaaa826b9a2618f93657f344e5465630d)))
(b 127
(k 0x1193bc9c886accf646936629534a55b46d7ee11294e5967096663a42d9)
(b 99
(b 153
(k 0x36ac4b52ec628ce94d551b05d5897ead17e91a9a70a430d26a8d91a368ee5e98a2fb2c36a4a2cced56e7e65e5e8798b4beff31)
(k 0x94ac5a28cb5c4c5a26295b94b84d316291ab624f5b65a1a5050d5551932d1b9fa4ad9))
(b 92
(k 0xe51425292a14b5b39513072c3531bfab685589746c8989973f49eb67085094ebf2bcb521a728f238662b11625796a53b2efe6d0e128477325979f9da8d)
(k 0x242d92dec5b941b2b53c98a989c211b39659014a4c5384d7484cf15)))))
(b 159
(b 127
(k 0x65cad43296197692be7e6bade5faae87cc5092629f9da65c6423dc26aa3658870c64cb52cb62339b5e549535114257f0d)
(b 99
(k 0x92b567e45de470a33430ed4654a84b2cad0a8b95299fa5f0d08d65ddaaba322a30d08db09ca6ce2cb0d6e1e434d92dcc72f4b124a729b26d32d1b035a94b76a9c265a367f31)
(k 0x364590da4c56997ab68a91a93858c64e13b54962c397170d0bf47a362febf3697a46cc45f8ba4a9b23696952cae7e913550f)))
(b 127
k0
(b 158
(b 153
(k 0x534b4a9a9f15a5a9aedb2f430f5545a9a2f62a22cd76d83151a212545d2bd3f2f06bab69a65a1abb922111aaa2cad2cc9532d43495b72712a8982cc956aa7c912c55a08d86a7d7f3f)
(k 0x62b1c8f29c2848f5f94ed7))
(k 0x912622953f31f1695986db44c4adbe3164692a56976c735c36d8f132de9f86bc45136da7292a9a95c35caf9)))))
(b 226
(b 90
(b 165
(b 192
(k 0x53b448b30c629161eea765986296860bf6ad361a9f21acf)
(k 0x24b734f5433e42858a4aac65384bb3ca7364c12ecc33486cb16a1a9d2213f2902dad4bf4f9b667a9c9552845cc498dccc358cb33bcd533c639ca67d0d6f3f))
(b 159
(k 0x2ad6e4acfd2f0b77085bcc4a76c94372894a953125498a1ab76aa7c2fdc29e93d4c5416c82fe1a56add4d7299707045b854a17ee186a366382de7b716c8c30a54598633afcab1ccd928e52cf)
(b 167
(b 192
(k 0x1cb0723ca72b4cf314d909529d3e4899e5b98acb)
(b 204
(k 0x26ccb33ca3404e1344bf3648d9b2809c2a727a8d95a869666b85fcc5ca708796cadc344e1989b25399e2dcb529d97290e5989963495ac5)
(k 0x13546d29534cf4c49158d7f5dce93e557262caa0e2dd8a5386727ccf366532f)))
(k 0x619b26fa9b0110d9fa9a20f299395a4ab94c533ce1))))
(b 114
(b 141
(k 0x1eaa730cd7354b14a4ff39423d6e568be3ba025555119cad4053624e712b54ef7)
(b 99
(k 0x13f5550d6c946989368c9aef7011f3194afdc2252a56a92a0a55396e1f255b2ef13f949f2a69fe7782f92a69528955bb9445a1a7ca5e0d2a726c8b255319fa26f5)
(k 0x6c9c2f70ad3494a4c521404d91314292a52b95ee6f9fe0f6e10954f66256b44ab22c4c5629eb64529b2d514a4a8b22156e33916e577c1cf5)))
(b 146
(b 102
(k 0x1caf93b4f73bc34e0e6f9c27a99e77ca48395a779ae7b9be709a6689aa67a54408d28399e708ce48a9c2528b679ee4f9da7a9cab7)
(k 0x17ef512754932f73bc3d71676adc869ea7b98e768bd26ca1324cf265272a65237cf72a58a751ca3498a5b9326f9a2488ea4fcf53e4ef41d5e95))
(b 186
(b 102
(b 58
(k 0xf753b6cef3a52748d4d33c29d96779fed0a021172976a1a252ef95cfc405623b94e70902459ff07)
(k 0x2033f5bd5741c27d7e5a99e1d27bcc51e6a883bdccf3bd63290f74f8f73d4ef9fa5e67a4683a9c4faae83832dee459d28f354345ee7a9deb1948ee1de8f4ad072cd6e5d))
(k 0x1ef3fada443de4e95974394f783a5e899ea1e9d2abb1621a4fbdcef22e4eb3))
(b 66
(k 0x95295b2ed4050d3e409563a94d97ca7ee52dce11ca4f9aa6c99e17e67a965227f291b24b96239cc4d12b47932d6eef)
(k 0x49c2d5225bb04e907fab5da5ba4e1a557c1dde95101769f214d23d8ef9729c2678a6a0ecf4c4e94bd27395dea5))))))
(b 190
(b 167
(b 146
(k 0x236e14c50d1274a96e55e36154b7a9893dfd7755e1ae5)
(b 114
(k 0x36cfc2fe3e52a1447ec74b2dc294b17091f4fd155bd016d94d4fcb77284aac447ec69fa72a76ce2c295c26396e68852c7db60a09a54f1f6ca4f5b)
(k 0xa70d94a94e6897e690d97c9ca911ca6d9b26897e162d95a521464d134d4ea5029e7ea5c5c6cb7)))
(k 0x1b52ac73fcc536cdf384b705bb65fe72a0e869b680ab6bb46cdd))
(b 214
(b 146
(b 165
(k 0x71254315be68996699aa6913f6a9764aadc2d54e5b9aaa50b169ab698aae7c8352547708b529de70996a737c9b2de7e91)
(b 159
(k 0x19f4341cb7444162a5a8a3e9897ecb08d5b9865da3e0a746c65292454d5f97ae127a538b28a829e52bf25522d115a5293e5f88f2c49f5ba528a97ae5)
(k 0xd352c1c953b4d72f4c5454b73843454a5b92a13953a5ebf30cbd3151549dc21314fcbc254b74fcfcf90b74a9765f8b12fd4b0772bdcdf)))
(b 114
(b 141
(k 0xb9adc6f96e97a4e98bd4712c4e51361569a9394a31cb14a82aa3d6e2aa2f07b178e28cc7d4ef7)
(b 176
(k 0x9fe2c5f89494abf2c5c25192a639a60f6a72550d6c84ae2c55294b772bdcdf1273884e5b270e2c7149d4e47d274a813e5b539a4812554a0aaad8456eef)
(k 0x3bdc272c7c162796c9caf723e2632f56d270389b57e56db20a7ad9a49552c7dde08f5fca49b46429ab16ba7ee534c8f8f24aab6d97b89fd0d2f1e50d62cf90a1a9c79256b71f4c5ea9f)))
(b 90
(b 186
(k 0x3dd7350f3a2aaa1844b35ba1b3f4bcad9ee9499e77a1a80c9c6d9ca93a1ac39c28094b07)
(b 192
(k 0x49430e3e9295a674df8c85f65bbcc53e414b434f862c7ccb92bd41eb1f4faea83a92b0a72f7)
(b 112
(k 0x98c94e132cd520f0f0cb9ca627286d9e61e70966f750ced)
(k 0xf76dce4676c2a69ca7bc7cf943d070993e4e53d63f77252a1a446f99e0a78cd0d31024b54514f99f1f779f229d0f41d7f4c529535eea5))))
(b 112
k0
(b 74
(b 186
(k 0x12992a945cd2f41d4a394cb9398af7434e9)
(k 0x41c09b98ca4b133cc529d66454f53bc87344d7394df4a9a43b52960a5e83a448fa9a94a329892a72886e2d314bd291073ba9a7292b1f77858c7d2f1829533d07065e2e7e2fd6941e3e69a9deea5))
(k 0x5555b1ee83a94e9))))))
(b 196
(b 186
(k 0x6eadc0cce5d1ab749ddb6f44c4c4a746a9a3a8a50db52bdce14ad1312246a2662cc49b73)
(b 194
(b 159
(k 0x1510cb889b284ac6709aa9526272d34cf1774fa62abadeb4ae6131a5aafab50d7348ca44562270ae63b5734a662b7)
(k 0x2625543336f98996d935cd55fd6376bfc2454a3693e4698a09fa59237744d2ae5424e1))
(b 146
(b 165
(k 0x2dc9544c50d62869969116ea8a862c49f9e98a76a533f47c255a64d98b31)
(k 0x652553f0b9ca5c26645ba537352dca86bdcd54450937c1c2a73950d4c732948ca344a32c4e130ccf16152d62b9b2d2aef))
(k 0x47c2563e9893e6dd8d43434f549c7a9eea51074f6e6b71820f758d2a83a1a6912a60a0e86a451f1ee1969598a9272a0e86a3ea536d2d13))))
(b 194
(b 159
(k 0x27cd549d31445574fd150b172a445d63e48a0e8aa22a70d983adc295aa72a1a76d3455cd22af1908d5fb84d1254e53567f29)
(k 0x3155adb2fcd57fcfca1829a9f56a54bf4a67e8a94a18e951b29492b0736c69886b5cc756a025ed34c57cb94cf37ce1))
(b 210
(k 0x1112ec21b7f06dbb50d53b04c53696e898aac641ee77e2dbacbafe88cc4949da7296f0d07299dba8a9b27ca23134acfd570a8c34c7395ee529ba7f834aecc1534b732d0d77c1d43)
(b 146
(b 204
(k 0xb148b24a52dc3956e8fa02629f214daaa26a1a623556e8f8d4657ae6434d6347dea86afe989da0cf134a4ed1ee779db31b984d962e5444cb4046f98a659a269bd4d5c599e95)
(k 0x651317aac62526929468a54f52c5df1f3b4f7077c653e329da269ee3be0e0a19951aef6787bd8cf50a5659f2769ee7ad6d2b27))
(b 114
(b 218
(k 0x4e60eef3e412aa570a3229c9f4c5296c9f212b39535195046cca5ee095a29fe60a52a1a7deb1f)
(k 0x129504dbc587fb6d452554d4c6c71f06dbde3e98a1a0958fbfd0d1c2254b129db698a527a8caf7c5cfc29db24f9eaa89ca5ba5298a2a6d9d343))
(k 0xa7149465da839b2535ea709be1eb354e5ef274c44a4697b88ca9d275f54d50433cd3297798a6d89549ca53fd4336cd94e53112a93b3deb1f))))))))))⟩⟩,
⟨⟨(b 169
(b 117
(b 177
(k 0x5750f36d3944d551fccb33cd740cd90d776849c4d397199e6cd1d2915a71ace6d9b29899694cdc35d5a9ba52989494a531719b26599f27)
(b 100
(b 192
(k 0xcd085818855495a2a92261975533243c53f599b44348a36822dcd3e3b8868e49f31cdf5493f649f4619e256ad66f9b221ac33c4d923cd79498a31d9e8d)
(k 0x2346d2bd674b4193394cd1c3941c27cc7434ad1f5b69492615f3924c6189a5ba35ae24649a0d314b4aea72b74a5c66c8454c4cd134652cc6d2365493e899f5bf3f))
(b 199
(b 147
(k 0x3f92656aec99324893145b98a56a0a5e93146d29434d931506a9041bc52993a8a87a625352943dc68687d43c696749149e369f)
(b 137
(k 0x418e29f25c5553f032bc11f2d3153e93)
(b 151
(k 0x13153e1e834b423e1e4d906658e627f0f4bd3759d4f49a8a2cc739cadd29056a7c994189315d1ca0c5d5496208a5da7cb10ba4faa56f27)
(k 0xb10b15698a5b936085588e32746d5d4f9672b58edb4a493))))
(k 0x9ba4d2f4fd29364c510757a7e61952df063c65e21b3455455d97c0c4b9be86a523f9b66599e61ce45ba06608da46966388a2a0c714a4fd4349f5d894b5ce35950d4e55327))))
(b 180
(b 112
(k 0x3c8fadb037b1d3a6b93f0c5228ba9d40d26b105363aa41a4454fc3e2ea065482ccdcf140d1a9f0c758936519269b84faf5b2739c6bb)
(b 121
(k 0x424cd1313ea5a6ca2a9f07d5499e5895a64b1d390992bcfa4f962428da469866498259b6c204fa4c8da639866099213731f167d54966df)
(b 175
(k 0x152569638b0cf589b66cc9c38cc75196249db34f)
(k 0xbd2c4519866b8ad6d87d659b249d3136cd932d625f0d7589b66f98e6c8bb2349d264b3938ad234c122485264af2ccd230cdb25d1b35c57b2c4fb64519925da62c73ea0ccf))))
(b 124
(k 0x31d525995ac533ca32c4589364b99e609866291a59b6ccb1426595a6091a5d9b626ebb24c5dca4cf1348341562d7)
(b 110
(k 0x2dd3a9f3c4e738c93314a2851a753e669260f73762a1a56b7c18cb108f38ae2468fa0d27d1c506bb569b26299edb1b65d97a06f948f6176715693f4d24c1649f4eadd055899ed7)
(b 173
(k 0x16edb107c0abaa796e3655d39d2d9f8b79ca0618aa92c4bb93b1c5e9765b87961952df024e369ca065d942b130c9736d6ed7)
(b 96
(k 0x58aed1535d0946d7b40c39d8a679ae65898b14bb32cd72c4cf24673371466296271a0a9499e65c9c2c55a13ea35e81f5fadf36cad24c9b2c58627d9667840b6d2724c15a7b3eb7d8b47)
(k 0x696d9aead1644fdb6628b2af1b44e94636cd72848d33c91568c541c2758b371466598b3f57a042bd9662a7e63946a904dc3431d06869c6ad6d97abb)))))))
(b 174
(b 141
(b 114
(k 0x18f0520c973d53736441a9a86a6e2633f9d96e9b0f16ca3e7f8e29ba9c6496653853a7cb3348fe4c81c50a9f14e992dc9b25d7eb1)
(b 110
(k 0x23e86a343c49b1b64e1368d176768282359e8326cd26c90f1756e53a7c4344fcae34ab46b5f96e3fa1e0fe710f4851b4592dd3e4994eb1)
(b 90
(k 0x41522bf3e51f4dcc513f8e99e6283dab51f53b0d0f23e1ea9146cc54ed0d9fa1e122b59ba5ec913f43d3e53ace80a5eb7)
(k 0x9f324a7265370f164849c72a15f932349aeb143c43c5dc58b19b9dab38eeb70b1349922d49b2b5020b15f96a3d16a6d4896ec1))))
(b 137
(b 99
(k 0x1054eaf2fc6296e8ea1e8d0e29497a8e9365b8790f2938826d0b1338f220a154ebb12778a1a8fa7e26d7129c67434d23c56eb3)
(k 0xa748c20c855f996629825996a5bcfd0f02167e9119cb72cd7e8aac4162a38a92e4993614ef14351f14953966869633f41aeccf))
(b 161
(b 127
(k 0x1d9465695e539969f31c245424c894a34b320a419b4c72253e57afcc52dc14ef52bcc74289917aaea7e212911a64e855fa1eb1)
(b 125
k0
(b 131
(k 0x419b52354afcc9314c7454214a12657e2fcc724cc148a2ab1050c9d7e538d24882358257ca5360825998250932bf24e60a45155885fa158a9f)
(k 0x9f53ca4c728c214c94fb149a8939229fcd5317aa462629bcd57148c894fe523d98e86afc24d7a2cd465b876c14675fb5cb1))))
(b 135
(k 0x30c429a659a2a67ac41ba8358c05192525b9067999ecb)
(b 125
k0
(b 163
k0
(b 147
(k 0x30ca3020a9fb0cfd3747e322ccf530c4d9127a94e47a7c6740652bf4240bf54cc50934d0f30d0647d374248f84c57e8d29e4e9f96e3cbd50f4fb14bd)
(k 0x24e359423b9050a19fb14536632941afc21267305624f94e51a442157e57926cf))))))))
(b 179
(b 141
(b 124
(k 0xd6b531c8f30cc12ecb310635a7c971395f9825d966a2ac453c8331c7fb8846ad4bf32c7fa6842ac4b52ce769b)
(b 201
(k 0x20c972b41adc6478fe67a849915a4b86b2b51e4e96a44c5f4ed274fcb74daec09b3facd9a0e2ad17d3241a0a5b95e0de42a846d5ecc12655311e4b8febb2457eb1)
(k 0x26e4e8aab4591b4972d4d91c693ae2828a4cb44fd0a59c9cb54656226c789372741576bf204c31534ed5d7c9865da3616978d4d11938baabb3b2dcbb0f15fa32b130e7f1d)))
(b 137
(b 99
(k 0xa6a6ccb2c493846e6e16b4d9fa9deaba98f1d18c830832c576d324e41a820f64da9c834d5ea7f96ab31714a64ea09ea171a8c9cb550529a6883504f54a67ebf)
(k 0x2fc2ff0514b69afe831645d5f99b3f48cb54542cd3610b3903fce5ea2969ba157f072d5235393a8aaec41c915a820d424794e5acfc49d0a48c1d235fac4cf))
(b 125
(k 0x4a4b54652d3fc9c9928e8a927e525bb5c2fd9e64bc4f5)
(b 117
(b 161
(k 0x253272452335cdf093d4d294f92f296b5c9cb75dc1c252e348962478e34a53e6b894aa4c92c55d37c9f3d50653cfc29d92ae96e579667c9fea5a723d4b327d62cf)
(k 0xa4d745499f392d420e4e67a625a82ddc6520bba599258a0ccf9cb5c649228393691b7c41d054c6721628333c9f69bd441888a9c4fc153b2cd315c5414a5be61a46679af19))
(k 0x49cc737cff4e429d86f54c42d4af4887ab4caf0f553992c71bc877897666a22719aeb1)))))
(b 124
(b 204
(b 161
(k 0x59b5cbb0b1428fa46b1cc502c4bacf5095a3694e54829dea51b3cd746976bf062aa4b11a458a44c742867bd51a2cd052fc83314fa9f)
(b 121
(k 0x27cd31524f9a6851b4b32d48d01547946ad5363e95ae732c5a94e4d92e1a5664f962db)
(b 141
(k 0xa329cf525cbb0f2b12cd4920a4f9825d88da34bb538855896719079a69960795aa34bb2cd4e58a629b)
(k 0x5a99e419266f962f535c106938896a0a188a0c0fe56c450682c646727c8da624fca5bebf09b1f552cb))))
(b 199
(b 141
(k 0x589426199e5996c13f2758bc49732c19d7e989768f962599e265a6c11f34a9d1a50a4e7fa26588fac5)
(k 0x27d1948d39445315fb7cd333cb132c049a7d317aa46bf6f9626583d54e5893eaeafcb367bc4142bf24c9921219ca91f5ea9f48dbe13ef531cb12ccad205cec5))
(b 141
(k 0x2d50f2c52f2ecc50b127cb627d8a3bcc4539127a92e62962fd14d5894e418be6b9eaf1)
(k 0x13e02864eb14291a9f127509ea9494ebf6798a49976f13ccb5098a35093fd364f95ae71365f90621cbf58a0a49a522f96a73a02d7))))
(b 119
(b 204
(b 141
(b 121
(k 0x50a9c852dc3b54208156c6c8fbd55e3c92e7d)
(k 0x5890f4056e5f90623f592c54e7b20a7194e58853b8ccf4145a2849729cb1a6841942e323cb156ce410b0f5b95e489428082b672e327d1d3d5133b4fa1f4c1334bb2146d07d8da731f2c54f19))
(b 125
(k 0x9cabcbf2d4cd304a91398e9ea5f96a910bf1f652d7)
(b 165
(k 0x1a642afc8d27cbb037d063dafc9f71962829ce62827d5ec52c50569cc41c6835f8a94d98a6788328c9f0a971a6d050d357b14fb1f)
(k 0x9f39ca734cbf28cb10f2035a85c6832c4a726c915f94624d8b01))))
(b 141
(k 0x99b38b2369629c9763b0832fdc658a3a041d26a6ad47cb19c96c29cf53e8995891a429da4b83e9ff1f43cdac5)
(k 0x8fbfdce839fa67962f505b5c4b720dea129b49ea9f23cad1be12699be8cafc24d36cb029d3ee77aa528490669a72809965a99ec5)))
(b 137
(b 99
(k 0xe231af49b2d49317e3c96ab117e84a1e833d421526b49b6a296a3c84d99c8336c7324cb57aa1ea7)
(k 0x4e51f4fc12707539365a962670b1969fe7ab9c5884e9626924d4e3ea267f97edb18e1a53953a128796269841d4e393d4df24d7e83))
(b 141
(k 0x17ee329c08d9ca0c8f71ab4973c41325b25d7e23c832049329d5ab10b13398e7f8b3b1d3a44cff2651d43c71a2739569e29b)
(b 117
(k 0x49d29544ff4e423ca716c9b19de202d8ede2a70f14f8ce9b4e5317ab7c970714da464a4214763c91f090df94a7e7a96ef125d3e56827e127a96c94aa2ae9eaa2a12f14e506e3)
(k 0x1ce5e94e9b2b4b534c8cac509))))))))),
(b 90
(b 111
(b 179
(b 192
(b 157
(k 0x57dab664971b44ce878312b809fa4ba873b23a79a529984d8ca5fc59ea72dac526865389b0e2f319453937293971753)
(k 0x3d4d51be6ac7519394cb33c689aa7a9cb052be689eaa69ca5349b6aa0a9499e2d25b33d96f314e5598e659aa5f9be4b99e035c5a453711))
(b 180
(k 0x1536d9974d2866a89a6594f1d20d830e5a1c1462e528eb064d92e449fa958e562d1d4a497096548fe4ba26a6eb)
(b 204
(k 0xbf9e89b83474f9444eb4ec3cc9a82a3a72a52244ca5fe7654cad530db9ca3a8099636e526aa2220c791fca94142529b6d9966aa22539ea6d2229497e65957170b)
(k 0xdf4d52920aa9abec1a527eccd6b3cd0b1056d9aa72a233b))))
(b 186
(b 178
(k 0x317495cd670cb7bc9c6b8db4c4cb315ef3f)
(b 175
(k 0x116af8d5433f449eb6b9abeb7aaea1a1e1cb4312d0122e7f83101b9a873b)
(k 0x4fcfd1313fe7e87dac49e033b01a97d27b9a1e3150f7ea87530a7136027e87bcc47922ccb464f550c7bbf6a611d9fc067711)))
(b 193
(b 178
(k 0x5264ee718b809ee222e798a0b3f37cf9)
(b 180
(k 0x798a3bf5df8329277a6244dad2b1de7ea3a8ccec345e6779be739167299753)
(b 192
(k 0x4c55332d43143a9a76c1c656b08b476a6a781aa2d834eccbb9ad70113ba4b06b5a6afd)
(k 0x6abbd8354caea66f955c88cfd1953c4258ba3aee7f9f27eac63ad8f5dd1557d4f55d3f465119d8466af1d45547446a72b))))
(b 165
(k 0x4051d4c49ea3288ab698880a32a73163a82cfcfd4552555c4061698ace8aad688a327e8adc156b42e6a0a780d5531495153acf346492c46a727)
(b 123
(k 0x36d190fd4c5b61ce3295bccef3fd1539426273689163f8a37299f05045cacc5346028c946779fa0e719404c322db71d0c526c9198a867e880a2cf734ca325e3a08762b6ce53f8db1549133ccb11)
(b 95
(k 0x20adb0c585a0b013f44dc44cb0fd8ea628aa22929054ec9b95bac8e9aa36cfd4c4cb798474e29b3ce223f5114953139d2d3cd3f0794d89b2c872314cb0f455d753)
(k 0x7ecad0b23288cfc1373f3ca023398a9a9113ae62959fb0f)))))))
(b 117
(b 178
(k 0xd73fccf464c721a80afe87a9eadace7ca8edb32cd11278089b345ee59d4f3e61a8cb7c49dbea4a42aea1e14f6fbdcff7a8f55758b1c5054ee1a2bb3f3e54f43c50c9d8ef1)
(b 175
(b 179
(k 0x14957d331335270672b4ac7abf4322272cacfd02f98727508fe289324b8eb37cf1539120a3430943d3f53f3b)
(k 0x14ef13f5334ad4311e538fe619122892e95a62a1cec8c9ee989fa7794322dca1435b3bd3b3f50f78b1c929e2f51ca3ca028c8df465163ddfb1b))
(b 157
(k 0x80c75114943c5196787cc74ff425016b8a4be50f6f9273f49743d87291faf50aed4d3b8790ea1a9e99825d4e3fb7cab06d5094e92b0c87939cb0d)
(b 181
(k 0x3b92e94b5c51b3c833d47f0ee8689b4b8fe87b7cc510d3c4f55593622d423f946c70676f9426b9aa7a89ac9de27e996a7)
(b 192
(k 0xc7789ee8dbf4f509b6394e619af01094a86df3bcf5a9a568d86eb7cf11c6d67b88cbbcf19d9cb0d)
(k 0x98b7cf74e521354d1395093bcf13d4405b6779e27acfc21b2b6f9ca9fbe47b9de3c54e629bf0f))))))
(b 114
(b 123
(k 0x19cdb3c4e525c0faf3b0a0a4590e0fd82a32d13d50b2f9e2a313185a32869e222ce735e221a2a33d4f125e3a9b)
(k 0x4452eab36c7327ca31114592e444f355a12789268293e72b4c4f8f224ea71e5ea3f8f639946d51a64d94603517e4e87c3493bd547538e647829e22df39cf73d5053ad2ed1))
(b 119
(k 0x25273479eb053cc51db6eb1ed0b03ec15b6c512986a32809966298e114eb46d473dc45c15b6a70e77a9be0a76fc04c532cf58e90d4a4a731cc51a6f57984edbf27454f510f659fa86a5dd6ab)
(b 104
(k 0xc72a8a30b4144c6170f46d2b12e6f9e63fa360cef33dcdf454f112b219e3051130b3f58e7304acba9fa7d574492e07eb458e739bf0f4acb20e74ba1ed112750cfdb7a3649d0b9fb1c727d)
(k 0x13f2221ce71216f1184e539b1cfd1ed1b28ccb3d41fb017984f99dce7f99697))))))
(b 114
(b 82
(b 97
(k 0x21649b1c44d8e9da9ea1a567e9c41446d9a8638945588a0c1b5ae7a93e639314bca4869b612f136f95a23a976b9aaeb)
(k 0x995c92f0d3dc933d4e531c7ba526d9ca2570547501455133d50b1eb11639aaa3045c9cf51fe5a20adb4a5ee4adca9f))
(b 80
(b 180
(k 0x25cfeeb21cbf2d4ad27c3955a4b94e7b93e20cd55ac347ba7673825e76ef3dce58ea5248cf73955b07f6a9ca6b9a73b828d32d4a375a166dac4518de498a329c9723da224c87394ad5a93ec7)
(b 204
(k 0x146f728a5639a3a4d23a868da8c8e582cec9f3d56b195534cc58a1a9d86f9ce7ba9ca325e2218f1125c6d3dce5093729e26dac60b23053afcda8996a18e6d9eaa72a9ab0b)
(k 0x1624d07c3d1946d0a982caa1e8da188ca26a64c755c639292c42d0944d154e67592e29cb131c975f87eced1348d0b3cd5a51)))
(b 123
k0
(b 96
(b 165
(k 0x1310ab1319cfd09b73815516db5a93e5197e7b92e0f5131a5a727)
(b 179
(k 0xe526cdf1b4f306a9beba72a2a1b56b0f42c35d7e5c93616aad2fc8b6a87f2fc9f25db727)
(k 0x34bacbf2e4829b61d6a3404f725c6722dae85856bdceb2d513698779eed335c9b2d4e536e8a202eb3dcdb4550ba9ac47896a479627293e4b97e1b45f1a4556b97a232b936cf142dbf29)))
(b 95
(k 0xfd47513404b93d44596280b4cbd05ab9e62809ea127869fa82b75d60caad20c5988820349738d4f74db445a8e73cca74a4ff4d9be7ba0adb)
(b 109
(k 0x1a66ba2cad1a2729ee43a3c06afd398b0b44eb394d55690ea336c15ae7688739eead22d0d6ba6c93)
(k 0x2d5a23da6c8f24cb92ac55837e228b17cd5539ca6d82f9fceb2e41c4fe45972350f47b14e5a9ae389b5370d28c21d16116869fab54da26154730aaa383f68e6142e4e89a2ca353926f5)))))))
(b 82
(b 104
(b 96
(k 0xed1150b44c55256a9a36768c4fd23637a1a25a2a2e92e4ec1b43437e526d9ca62d4d1b1cc3c94a2279a0a7a880dcd434acf705fa1c36a660cc506c973d47136a3727)
(b 192
(b 123
(k 0x31315050459c43620882c6d8a5d42c5e9e61cc5d4ec8f28d0b82a22262f350d133f50542d8a39)
(k 0x10e4505cb90c42d3d897484f73a94656b44db0da869d6829ea3a92e23a75a0b0d20af5394c50eb618869edae7b9de82ca472bf0be20a6286c4a616799465f228ea4b8829f))
(b 180
(k 0xe56b890b7d8a9f3acdb0c375a0a789ca7783aa243925dbebf0eb5f97a82a366286ea251b4aceb23cba2270520d293148ad1129688f1829b68aa22414451ec9f4558ac7)
(b 204
(k 0x8928cc520c1eb0542e2694a7c7b068c14598d9d52b04a8ea222fc6d9a25f845a7cad63c165639e167597421d133dd2b689b61bf0b3b5294ad7e2f4f308f8da5685c151121682a2679b158e39)
(k 0x44e3631)))))
(b 100
(b 117
(k 0x44c21936995bc126561aa1622313229362a882b951144cf70557bc2c7b3d4723acfc949329fa2682a16959d62570d72be420ac74a4aa105728e46db9839958f77ea868981ca56c744c7b1b62327)
(b 107
(k 0x20ae53ad1342cdf0dd6a9724d9e29f1134092e3d98a2f9d6d107262906519e25c8f34448372936c7)
(k 0xa36ba1ae520a3992e3fb449b0736893ec5093bad0b24dbe222bd688dd414e54ed2942d3e67888caced4a5433e4553f5134ed0b26d8eb9)))
(b 96
(b 113
(k 0x90a4f133e50f0c34d9ba93a6a86887b7e4265bace528d1108692ca33fa427aa36889cb051ce78a1a1eac54a41f0d536889970b)
(k 0xd7759de88a0a23aef5e9a6799aa7aa8cc50d531497a2911314d58d9d6137271d672afc7b868bf394c54d4f34450b3addaad))
(k 0x126bd20408f278297e1a27c9c53f5e9869f26c1271b9f87b93863c9d113ad0b1056a98e799d688a173f2e8345db3f25c82a7d02ad))))
(b 190
(k 0x5ea7cd52fcab1725aa64a4a7e78a1aa10e75e9565c96a5f9a618f053dd0d4fcd372986a9)
(k 0x3aca137cd1484512a4306911a9533f31d4f0889368f1b1455aad628edf5493e8d98e88c3c21aeb136be94a0a1d626c3532328515dc4da02329e67ba1f6b4455327)))))⟩,
⟨(b 161
(b 202
(b 114
(b 151
(k 0xb35f97a53a0ca326c4193699ae51d0f94856627e83485a68e898ca52145d0d4fd7e9f)
(k 0x41afcad2e4539365c8b91a65ea7ce70e79097e9fa9cdb456526d11d53a2a07380a6dce5cb1c5597e608830e29f5e955475014e536223154750d4848b1699aa42e709394a1a90a7d4ed9))
(b 110
(b 179
(k 0xe793a6d114bce329d372531524e97afe9ba3ecf2caaaaba13755b38af10ea09f4a1176ff3f)
(b 124
(k 0x53b466e90a8a9f9ec2ac6987a7e89)
(k 0x71cfcb9224d91159b90690a6a9f91120db262b4429e7aaaa329288a9eca9425279bb8427f312c30f2252f49ca99491527db20da8ae749922b555fc89404aea628ac3e6f03)))
(b 118
(k 0x15670a1a81a24a71b44097e66956a910f94a2e648d21e91a324813a50f449c69f)
(b 90
(k 0x1ce56867192e71dc831f4d95499ec52bc36c9f8194e8b9a270a1a0c75590a4fb246d2bd0d679c6bf)
(b 86
(k 0x1033246d27d42bf1b24c992bd28c3693eaf0e15e97e6498e18b674dd4f8a8ab315ce18a648fa9f434c720e7ea9)
(b 82
(k 0x2fcab3f204b91b46897e26a3d6497a62a645ca2e2c91640ace90a7e86abc3853e639d20d75e8f41ea62b94097e17f0d4853217f8b8f4e157839d8e86b745547c2eaaa0bf1cdc4af98e2e7ea9)
(k 0x9f9525c95e4c954fd)))))))
(b 174
(b 192
(b 110
(k 0x534d9514a7434cf0bf514da3ec8f6b906049b5cda9f53811f3136d54c967ca4c5)
(k 0x2eafd3727cab314993650d0a6ca477494d71294593ecf29d7e31d8a8d2e4316a91e86baa462e529f56c8d3698a6cb042fe6a6b94e2b7354dd0d4fa8abb))
(b 92
(k 0x36d2e536745c216cf2f22408aa15f94e57cfc2650a5c98e4495f37)
(b 200
k0
(b 222
(k 0x14ebb2cc27d7e6091226c9f29c9322567291b2a998a2ce7e8ba4627ea908b2cacc992ed7348e5255)
(k 0x15b8face6c9827ca1a9a84d9b4893267e10d97976994fcc108cbe6528f8899f8a2dcd4b97aceee69)))))
(b 146
(b 123
(k 0x45cc5324bf28ca72b4b94342e4e793a1e23443cfa46c9d372fd338b88aa427d2fd4f2767e86aa4af)
(b 179
(k 0x2ba859fa66938e2bf)
(b 151
(k 0x2bca90937da7c2bd2945c9327df6b929ccf129285177d898c5d372433f54afcc1)
(k 0xa93eb14b929c43e2e9f9f6bb84cae4bd314bf18b7dc3c4ecfcfa57a4f370a15f97213f7db5d35485525798a5382e51299304af3144fd423d95253922bf70848952bf2e4932ad9329))))
(b 181
(b 192
(k 0x9faf4bf3142757a5f8d959b44c110d5f97a53a9a62a5270aa49497a7d8435b2a7338b31b4e3404a5a7eb3c3506639cebb10db8a9a09bb39b47b56d739498a11ac526ca72ad8ec9)
(b 92
(k 0x1a31d0d141a523694ebf2bce127e9bb24c1)
(b 82
(k 0x43d2f0c57d9c264d1c5c68e9ba628fa0ebbd4d0d3e44a576ce9a2549934b09da99764558f47eee94b063ed0d327173f)
(k 0x22a59b46a69a9f613ad12bcc99f886accfb3853f071dc60e94a4629e5e8fa7ebb406ee69))))
(b 188
(b 184
(k 0x17b51ca3952bdcfd7354c3667e86a72a998e71d3c3fe6a63857d35074e652a99c6274bb214c738e7f63)
(b 193
(b 149
(k 0x5fd8d1d4e4b917b9ca1e9f8bf4f49d35c7b2bec6a7)
(k 0x4fa1a73aa4d70bf2f4da6c83fec26dd8c2f4d9b1ab6a5c85532730d4754e63aece333d0f0694fe9e87854cfec63076758d5b16736a1b8b5ce4ec9))
(k 0x19f0d344e138c3266a9b98e4fcbd4d483689c2679c74d09fd153568ac663a4e475c2718d95149f13ee3908a0e2d4f49ccf474bf86a9c4fca9a2a4227cc76499e6c9c2c5)))
(b 118
(b 230
(k 0x4f9b3273248938c14f5b949c7213143ea4e4fc5c27ca736e52e112738c9f1ecab9491262a1e6ca2efb)
(b 223
(k 0xa76b97ae12ac599123e922c93147da6e87a2e539ce48aa420c9b6c93a7188ba42d91b54ebb)
(k 0x38d212f45f324e114f949c69b9922f9c2a73142f4ab27d0f9495a5f95562bec40ac64e93e1376be756751d6352cfa2052317)))
(k 0x45c554fd55495291657702bdc6b939c99a3a967493122d7b39d779b90d5fd634c5374767e7d15a5f97217ae72e4ba2e483998fb4a4d962a3b4f0bfa7a9622b8b4e5339b8a71f45fa15171767e91)))))))
(b 163
(b 151
(k 0x17a992eccf31c4c5015db6d1913108354c5cb38488fb0cbb2ccdd3060215e54cc5012cd2d305f6b9)
(b 123
(k 0x18aad28d1125c8333cab045c84a3629b65da3a55cc55530c28e2a6792212154b1573190915594e5a9761165392e4daedb607da6a0aa940cdd2d57301)
(b 200
(b 81
(k 0x213134651f4448b36c96a2e9ca7e8e9666da07310fb619a20b32faa4b5305724ec0416b115554133a7259896ae4b54590f49d2d4e51d8f832556c32e49f19eb322c59ad662e1)
(k 0x80a067dacd1730c9f0b32d66292a2a88a728fb851d04cc4df6809b681a76534551733b4fc9d245136882e5325abfc8d4ec9dc3dc289))
(b 207
(k 0x519f6c536c4958ad1121629b682ae423eb3689166d96a7dc044d97298a063d9464f95688898c5c7136df697)
(k 0xb903eacd73014951107d5991adb27496a724ea9a9292d535118f846b0cb52e49d17a5c9f662e1)))))
(b 156
(b 169
(b 118
(k 0x59e2cbf58c5597f4f1ce80a1a5997e9aa0c5697e499b64b9465ec144f956435355f9365e93b29131949fac5)
(b 174
(k 0x44ac6b3245774bcbb)
(b 181
(k 0x17714656976579525593d435195f90d62d2b59a0c17e7dc5aee93d34989ce8ca56c5)
(k 0x2573f43cc55dc1668f314ab4f1724d8e22e4bf2cd0631d8b270bb2f552389361f491274afc5854cfca32b51208f94ae4cf2f471598a94f4516c71928afd127a2cad8b2d))))
(b 173
(b 113
(k 0xbb9671f2d4af204c30a7449367190615489598da1130529d294acb338cfaa940c1f566718ba3191f4d96a81a76bb0a761a522ab2941497709fa16699a9c834a61ac1)
(b 141
(k 0x829823650d41429e9d46967295ab84c338cc734458e528ea2616a53ca505a79c6a3a4e136bf205052767ebb)
(k 0x22d7682986bf03cafd764e9660da3eafcc32acb554cfc5f8b3a56b53469a8185397aa926cc3304275c2b52ad039fa448687b2f4ab25d0526caf2ed0d30dc26998e26c26e8a82af50d2acc730da2e7)))
(b 170
(k 0xe3088a0ca76c9b663aeca9414c52a682b4460a5a36e230d)
(b 171
(k 0x86aa4b931411388af5765c96a6284fc7e06d930c2d57a889112a4b962a06206b986a0ae1)
(k 0xd98c93e5ca12bb30cdb11159aa64e98ed1059cc52b465052751194888a9cbd2d481a22b32fdb2e112b8184da069f6da728ca5a11eb32fd3517f0533c8317e60a9d397082eee28329e230d)))))
(b 174
k0
(b 155
(b 169
(b 181
(k 0xd925cab192d733c43d8e67a36c5)
(b 146
(k 0x9954b0c9f2849d2bc554f64992946d32459567f95ebd33cc113e5793260ae443c899b83e95f0f94854cc636c5)
(k 0x98c3cff45ca7c6cb092659956319c280c9c2cc7d98a529595a45b142ee5620aad27d7280889558d962966c120e47972136c331cb92b69a116e12e4c32a5312b58b2d)))
(b 171
(b 137
(k 0x4a56682aec9b434c51525993616aa92849b27d8a60b842d58a90a1b11)
(k 0x23f2b28a2ad172ecc394a8290c05314351100f7956191e64c7e5286a22db0bd44a2e20b094d54144636282a786b84ac8f68da826da2264a8a13561c7d112a652c5))
(b 149
(k 0x1335ac15194b55316a9ea9a6e898acd0f92ad68ca0e4ed255ccdd41d6b536572907b5a9765c93e57a0a609566e894ced4f0d)
(k 0xc521a2573b275074c652d1086a9c9b47576d908d27d1d5a9566895a6394e6198adb))))
(k 0x10d3650925688a524d8b94c50727d534fc20e2298c35b2bb13b4c9b68b9fe8697ec30bf6e9b28698288a2617f110995fa5660b7662fb)))))),
⟨(b 202
(b 163
(b 179
(b 141
(k 0x5dab4d12ac970a943ad4cf)
(k 0xb0b0cd317f2ab1689ad42d5ca43a5e78987150aea6d05224a52acb313644a0ab568b9c2eda690a2a728ad21ca52d4b329c2a4ba3ea428968ae45597257840a956a618facf))
(b 102
(b 113
(k 0x6d2ed151f48b254ab425213944194e3396a1525d44a422d4a725481174891f4eed1)
(k 0x38434d7665c7d132b5193c4196d15aa326a9e31508eaacd32d49b5d85323cad0f2a995236ad47d68b9c22dc2cf))
(b 88
(k 0xfa7f4c9c2b92acb516a3c495264ab2d49b2b5a27799eb307d314cd689ae559665a85a9ced132cad46aa4c1)
(k 0x4cae4a735cd332cb51165c9a6aa99678a6cdb14e6b96a679de0b557b8425572d11722e8fa7391a5aaa66e7b166549de22a95304851747d6184e516a1b9d3f1e5152b57697))))
(b 167
(b 155
(k 0x8cab4974d58658b6cb50db58a3e5698ac94542c6a28f94e36d3756c842edb26198a23ed926d6ae123e4a9524998a618a526d1f4c56a515354b55d455212929f92b315889bd4458576b14555ad1)
(b 127
(k 0x15d3e967530892c54a61cfc2bd8652a0438d5e5894a950bf449625a85fd84b547d4a86a2ac9)
(b 141
(k 0x58d363f3f525314b4a6aaa33a6335484635c668962163355855347ce55dab43458617751455135688d2ecb32a56b0d)
(b 85
(k 0x10d38cd935cc334498d84bf0c99897e65a1a56cd43be62868af2ec34d7ea0a950d136d19f9c259c7c192d3988bb23447da656a967e3452347d15869c2b5)
(k 0x1a3612d4dd0d14b8ce17ca719d624798662a1a5693f344e1434365764491a7091e869656b15)))))
(b 173
(b 155
(b 119
(k 0x16104dad4da42a5698a5cd50d1b096b0d0dab116ae3)
(b 129
(k 0x8d2eca511f4b91298acc9337411287a2ae4648c654ac429a73448ee192a9a254ab5087b598a5496221a59a1c735d9a611b651b5311e56a9b)
(k 0x4c4b92acd3354c5152589aa6291a4db8411152932b16b9be09a9735ca555836a948d5ab24192ab4ad496b88b6a92670a1a5c936bb)))
(b 113
(k 0x186e34546f4b4a29c69ab4ce109baa5124baa65a916959863c54d4dcb3649c6df1615496a8a89526d8f308e31f4952ccee55e6e14ad3395153442e97652936b51f69b0d)
(b 85
(k 0x30c4c4c371a2ab6a9a599c28f14d5f838e538b61966df09ade4b59f894ad4854d4c326e6278b4c5f861ca5bea49ca234a55ad6a4d4e330e46598b5bbcdf98a2a14abf3bd1530cab4269b0d)
(k 0x1c66d2552d35cdf30c659ae7188f4356a6f98616b4d434e337cc33398b15))))
(k 0x6bc84df33c67b8c2a5a6739b612b7b67c343253f365152c4e38f8e3366623453f33d1f364e5868d73442fdc73f14ae136448ccf346a26dc35e305))))
(b 194
(b 163
(b 214
(b 102
(k 0x2d5ae089b2ad4ad2747d68a42e732c5d9a6728ad2a4b5689966fae4225de59992cf)
(k 0x43acd632ec16abb2ca74cf0ab4693a8691260976690f6349761563db9d0d20c86b3d1a25cdb2ecc309905ae4db2715a628b367887264af334e55c9766192e39d0d2b5b67d))
(b 196
(k 0x892ccbb2748d17c6d25c695bd454344dc7d4b9964ea1ab70e75aa225ca1aab9ca454b932596a5)
(k 0x27f41534e751462acab0a6aa4b16b78c994a5c16ed1394ba20b8b6d99e1b6b539ccf59c34a0aca65860aeca92547d37ccb3949b5c9666488d3bccb43529678b2aa4c126cb54a5cea5)))
(b 171
(b 190
(k 0x8faec14ad536576a0a5e719cc2d4a570a24c5)
(k 0x5ccc5015bd650d9296a2e736d33052b4c875ca66a69b64ea62a49cb41172999b272c14434b94c72226286e45ce6dca49499222545709de5da1a2aec92ed4b2f))
(b 173
(b 190
(k 0x8ad4d2d2a658912e744d0537cd90e6e343426da692a2a96a0a6f9c644a1aa5)
(b 214
(k 0x21adf32c58e9aaca2315222444b53453a609524d54d53e3e3461ae7)
(k 0x6fa1b8b32d4d0d734d6a6f9826ea926c99672936a2cc44b4df9899616582982a09c65d1f4cb26ce586ae4529623b9aa649361a305869c6e7)))
(k 0x49e676b))))
(b 114
(b 155
(b 214
(b 167
(k 0x2b536db30cb51ec13b5b9096ad911d554f24d8117167b4ea4a26cb156892a6d1d5363ed1)
(k 0x10f8b86b44d535cd327563136559726996a970691e5565a8ad26d57144d32d47968a94526aa59af2a79e286a664fd235ee3e49cd147d154e44e53661a34b714e5291e4d91a4e8b25bad71701))
(b 190
(k 0x266d940549434f121a80aae8286cbfe3e6ea92d518b869ee90b8c4868e78a0b1d)
(k 0x93a9f0147d493c50d0a4b06b0a943469a8ec35e684a8f4320a0d97bc74e34a6d62432738d05364ff0e37bade8f5b)))
(b 141
(b 179
(k 0x1e6ad4bd2753ce30e57bc8d3330c3dd8b5696e4792e7198753)
(k 0x2b64a9744cf13fcc3414b1364e325e89a46909c623b5b62d1f3247d2b67e38d2329cad9a9352d5791a25aa74f31519a8be71a323da2a7296aad3c49a9629f8fac5c7ea6f7))
(b 113
(b 163
(k 0x1130876896a8a9ca97c356356c20d6a4a8fa609c24d9ca28a8325420da272a435369a9497)
(k 0x34c13f6cc7da6619c613355ed7134fc1c74fd7b1674d4c4da9b2386c055b2b4364e39994a4ccd929626ad9d22669aa4697c4e1aff))
(b 85
(b 190
(k 0xd3186a69a634cb586c04ad1495a8be9aa3e869c6f7)
(b 204
(k 0x34c61a9a0d3536985acce1b012b4296b68691f1cc9d3c4ad436a66ca92f716a869365595a6b9864ba521a269a940f2a58fe2ea6f3)
(k 0x14d3cd1944cf750c54de70d2b4f11493dda6ae9c256a429a882cce1b31)))
(k 0x15b11fbdade404f7437172350c23a9711d539624bb65ee479aa869c6619e753)))))
(b 146
(b 190
(k 0x61cfc58a7e9d224c10f75898671a1a9511d58986899c63de1aa9)
(b 182
(k 0x30c7d2643fd7286b24d12142e5fe86aa4b10a97f96268a9430dfe68a1a95)
(k 0x1a3313c42a64e32706c79273bd3fb5a1b334bcf7061cfdfe7885aa749530cc12bcbf7b8d10b57fb84bf2c44fd6a8292aef4bd4b5b)))
(b 218
(b 98
(b 159
(k 0x16a8fcc45b82054acf5a982f316e67bfc2d4cb3452f8a8ea6b9a60895aa052f164b72559ef7)
(k 0xc53dcb12dc8b3c40f2a55a96e8282a6e73db1458adc8929454cf698ad5eed13fc07b67ad4c57982254ab529dfe588b12ccb729c44a5ea9ad5eee1))
(b 167
(k 0x2a4953246960d2f0d16caf64a9c6474e354adc20ccf7796673a5e5fa4216ad33c4cb39d92a50c25495a34986384c33456e0b333b44cb3bcad2fc5992a70b3d4b53)
(k 0x1b2709e2a525d2539cb738c929de16f31709e28f94aff54c0a99bc9c22cb294adcad3d98634834b24ef3852e4480bea95aa0cc90218ce3cad5a2e70f122d924ab3d4af3)))
(b 182
k0
(b 226
(b 98
(b 104
(k 0x4348350d530ad7b9fedb0a53cd0d3c4f7a9b9c29eff96b2e939ca435ef23)
(k 0x79a04b10b780a54ff3dc609625aa6e16a0fb8495344b15b8fa246b5529ef3f0b33859e929ce629a22c4165c2b5234e5304cb20cef809b678881384950e76296e5a94ad13bdef53))
(b 206
(k 0x16b313c43266e6d9a254867b24792a54a618c333cab36ca93961af3)
(k 0x5cc3fe7e54ac693cdce73242033f2a56e7399293e2c192cf9b873ad54a4b9866d8c333c69294b53952786867a94f33954d1d4689925a986db0d156966e77b90d09b25cc3689c66f9a662b9e0353)))
(b 214
(k 0x224a94a4ef1970d0896899667a942956a0b2ef384b13462a6289b434e173c04b70ef659c258a6a49a46739b6126d92950d5a98a31408aad62b9c8348da2f7)
(k 0xb0bcd054bc255c22ca7e86a5f330ff34716bf8d2a4a42868ff5ba8723))))))))),
(b 194
(b 153
(b 202
(k 0x163011a284a7d4d4c458b6c58a02e7109aaa62b7a7f0d)
(b 121
(k 0x56b1ce7494b5)
(b 193
(k 0x14b4d46461d4ab1ade3ec1c2d61a11ab55fa26434e716286c1d4b6b052d160e4f9fe41dae13f0d28dc644cd908d4f9cea516264a456b77)
(b 211
(k 0x56bb4ff404e30e32960ea79cebb0b56cb442449a3ba0e5297e809b2b111e2d45d92a3eab4bd6aa428086cd14e335cb51fd625dcd12949109f8cad57f0d)
(k 0xd9324354faa996ab597a9f48ce704fb8c976c922b13445898e4f9ce689966b863ac49f244e7344d709f434d16a98e38c6f58ab72a95)))))
(b 155
(b 109
(b 102
(k 0x47b028ab05b6691eccf21cd13744a5829f2bc09b295793eb5)
(k 0x3447f2ecc10d14b4d28a8ab60b64cf29a535634e8694aa6cdd2d47488fc669a6ec9c2ce126c8f25085855b0933d6b5352b3b0c13694e228ca388ba6e92a91))
(k 0x15709465312eca5435210bd4c576d92428a9ae86986485152953ed504dced29869aa5398a084ceddaad6193adb10d569b2528d9294bd5a82752f014c4d9484d51766196b294d98ad1))
(b 151
(b 141
(k 0x1010c36099686a3e6cdc49b0c3a49b34d0bf8696a5a5872902d5170143592568b4c25866c93610dc6c25633b)
(b 137
(k 0x2fc4253e8a9465faed2d0b580a124aa4296ac4cb)
(k 0x13b6998709122187092c5214c49b9dae226d099494ebf1164349f4da2a5a8bfa4852c35159489dc34b14a51548e12d508ac85626197e5a85ac3652cb)))
(k 0xad405dadb0db5a9a26197691a7662b7cb1))))
(b 114
(b 155
(b 202
(k 0x435beab15a2c3012030d4db44e33c45393639b6427d21529b214eab35e1a619a2d5242809e272a120dead15a3fa6c9716485688b539521455b2b1)
(b 214
(k 0xe56ac3468a32b11ece33c4f54a4f721a434b13d5316894e7887297daa9b121388be4a89b25c9f25521588fa3d54e6ab641a536149626a83d2c4d94a83cb55215396aa5)
(k 0x29452a42d539493a7ed93d43560e4367eb8a3e9ad2c6c86ce2c299ea6adde1a9aa4333162a4b1680a6a6aa42242b13654b23)))
(b 99
(b 202
(k 0x53d214c5c70d098cd54aa596a2fc5d2d4a586b94e94548698e8a94e2e7216c97a4d50d6abc4df)
(b 214
(k 0x715fa426fc3447e1af514d87a0e7a96ae51153892a2092752cdf4d515254d22cd8b37c9b4c4e55ccfa14e6a9a44926cbf1054af1)
(k 0x7d56d274855762d4f5cd3f14d868df4accd2910d256971324e1274ac35354fe96a78a7c3666b98e5364a589d7c3d61a9a9e2a5a4e838c594a3cd6e7f6b0d9899ee56d8b295e2295cb23)))
(b 176
(b 214
(k 0x3dc22878a9c714a4bf37f16690f1c584b729be7d0e35f95a699aa6c9be29c6731cdf26de3271ca259b26a97ea5)
(k 0x13544c1c721939ca8fa7e3954a89d6d0d0bf719b252a7e7282fd667d0e540a961b4b))
(k 0x2fdcae32acff35cf726cdf30d5d355093643deb6809cb210ab789c6689be56d13485b26a89cbdc908b26cbc4d59dc550d))))
(b 124
(b 202
(b 90
(b 179
(k 0x5bd6adb33cbf0e733daa658599c45f30ca11f5b613e713941f4df1d9557f8b)
(k 0x1b6f7032e92db71a9a8a9cf010e55297e948a52d48b719bf310d51454a6089ab3ca727cdf5f98af120272a227890927d6144515a48bf0db529e25fa22729a47197e889667f1f))
(b 82
(k 0x86b6d9e9f25ca310d68af4c5304c331c1bde28498a39da213f0d39dcaad0c139cd333d3e33db66f9ee639a2a50db4ca1a5697327d3133d4a60922bf)
(b 74
(k 0x2642d5664ca6cbf034bdd625096a91254cf0b34d9966d8809cee55a863bc4db3dc2d5a26da1290b9d6220278b1cf729ccb0f188b3c9737d7ea5)
(k 0xf748ac4c12b4ab10e5090a4591e55acc444e54355a63a5423d9613e72ab4b56a98e688ee142b5305b61fce33dc48b947bb6c9fa029aa42adb9d62a5))))
(b 210
(k 0x19f8b57c86836d4b8ba9c9c2d4bf3954a488e24ac8c21a71bbabe7395a92ad6b98f589a6213eb32b4a32fe3e7d)
(k 0x488ab5336c7143e1b8b5ccf1078c9d7788a32b5a1e24ef130d3322252c7d31a9d6c7d)))
(b 129
(b 202
(b 204
(k 0x29c5d00c53ebd30cbf3ea84b10e52c58e6c9be629ce619569504d9a4da26ce70f14f964fa4aacc31de26d9cea5)
(k 0x10d7290d31ca578a126fa7c2b4b17b986db1b2509025292ae716252886a7cdb39cc3294faad89f36ccb30cbf3a42556259bc4e50a55ab9cdb53))
(b 146
(k 0x10710763a545939c6d1998993a4883ea9d4a15ac74aa533f4cc314ad29d3a18ead4a9be5f91f41d29254e752a6753)
(b 98
(b 214
(k 0xb2b52847d23cbd0975e8da59856a0491589c42c58e950f16ca3e86a0e809b629a9f244b58f2db41c36d3f4b115ee6fa9c4c5b6739ea3e9bec5)
(k 0x93a96c7ae69562d0f5ad071ee638da3d92e529b3234cc26a969187bc1d013d40f89aa5436d63ea533f))
(k 0x14a1ee0b1a483a3ea5a989a48853b2d2a2cc2cf1753244e70bf59ae73f294fb4b))))
(b 179
(b 202
(b 204
(k 0x4e4fadb0e51d8a62d45f26d291b5b653a4238c6f52cb514b59b94dd37d7e65a7c36d0f39d4a6690a13ebf1756657922b1056b1dca61996789b2559660b6ad16259d3cab2942e967136d9be95)
(b 214
(k 0x73a542d4b2154b34a9225fa341cabf4853e6183fafcad22c9cb0db67d2aa4a84fe2e62139a7bc4d7364b5679be16ad9355ce19eb330caf2949514f5994a48ac5b66d)
(k 0x396aa6d255211664a852ac4bf78b3cc337c394d96097a61a02e714a3e82faccaf29414ab3bb8b257ac4da0fb5d204a52c476a9657902619be9cd3c52d6661c4d2adb)))
(b 210
(b 94
(k 0x7ab3cab13660986db39454e4e48a26b12947a9ca3b9b630b2c1b6ad4d9166f986529ea539961ca8b58956c7)
(b 214
(k 0xa52443d0711a5662c5225794e2c51f41c7731d4a6d30c1c5b653834c1d3f16483a4483882a558a7476894c9c20e7159afca73d53e7d)
(k 0x6ec9d023ea275f5dc276d636a5214adb0dabf39582304bf394fb3f)))
(b 226
(k 0xb23d05587a54bf24edd2c42d652538db41ccf244715886943d2a9d0812353fc59223173f6e92b333b513)
(k 0x12a72d7d4dcc95f99a52bfcfc37c9d4fa0e3e92a5282fd62a537cf58f84fa3f4d30c951ca5897f0739e4f53))))
(b 119
(b 204
(k 0x38cfa4ab6d293d55b23238cf5ad9da80a3438daa09b4fb7cbf7ab7406396e72db7b8db26cbf809bf3b)
(k 0xa5936811b68499f3b464ab314f50ed6d962849ea99a4655884b6d019da5493a2699865bdd019da47211019d9eab5ab636ce74ece34051a355bb53))
(k 0x2a691bdce33d4e55ad634fd0f53d31404e74cc9f9daada6612a9fc1ea6dd0f73c4ed4a9ba738599baf71c7313b5019faa639d31404cb3949136ccf29e659b65e99eb998e73bc4db3b)))))))⟩⟩⟩⟩,
⟨⟨⟨(b 182
(b 94
(b 208
(b 107
(k 0x997bac53725caf116378faa50999c92668a7eed)
(k 0x7aa7ce545411d6aabc9b7a9dac33dc2c56e768e63e879ae4bb264af0b9798f25bb2d4ad7052ae5fe49a2a87a72cf1553cd315c98a6183e9164cb0d0525deadf))
(b 200
(k 0x14ad738ccf0ffa4abe7ab0c30dc68aa1a679ee4b8579f49956ce4455e67a9a21769b2dcad455ae67c748a93e619a25db24719ee8aa7b0f)
(b 196
(k 0x72b8c869dad73dccf37c3d4ed5b89f32d4a197034e4ad31515579be689771d0ad6f9a21e6f54fc89559da49976c910d759c615ae52e54b0f)
(b 204
(k 0x1db35404d70f5619be6bc7438e1e76a02869926fc8c7a86fbd4d7394812ecd18e9c61c72180d7c9a91686852b5e026f8f7394a5879ea2acd12ed9383)
(k 0xb15155f0df809269e837d272957d01475394f5323e898b8cf7474df061b7dd66bca5454f61f570619bef9aa8d756a021eb1d4e50f659934f)))))
(b 82
(b 104
(b 204
(k 0x7aae4c36f9ae76abc4dc976f9ca6a9ae869da71a7c2f5ca7a9dad10bd728eb71861cc54738ce57a8e538cd776afc37cd74196ea5)
(k 0xbf0e352d5cc331437eae39521575453fd39b5a86b1837d7eaf0c33ad5cd720563af83895a9920539bbcdc27e1e0df5cc3d4a6b9a22953208adf1eca50f55f47))
(b 124
(k 0xaaeb9ba65beb905cb7cd54c926ad314a30e3a38e337cf59b9429f922bf)
(b 204
(k 0x9f1861c9ea28cea1683ebf2e421ae14b9ea6b8355eb1d4dc5138d3eb7204409c2619be27c6f942759265fb0ccb7a85fa8ec32f4cb204d727dc6af08b5c95a19eeb38d315f8f327cd535d6ea5)
(k 0x4dc13ee387a727aabc89244d10b952821eeb4cae461a1eaf27d1d3166e8155d47))))
(b 114
(b 190
(k 0x394f74542655a5bb5cdf0ad7284f5d6948e2934e57e80a2ae3)
(b 70
(k 0x2a43dd624b986719ea9b1624ba6e7f9867a83ca5c8b2a48f1bcf571afc5c861a65474d9264b9924797adf152718e2288a6cdd5f4c902ad0e351cf72657e6a94743c996b96ea5)
(k 0x4dd323c8b126c71137719ea4dce33d43e992a85a26ed73acdf2fd0a0d740c3c6ba64d551c7952dac13f51e0d6b288e240a6e2fcf5154f71a4eb0e3a3a6eafab5324d)))
(b 102
(k 0x6bac443e068086a195394050f408a3a2d0126552b9079a2e7e6b952b70f73accf1a858b3cf7126e3329ae252df35e060ca41b7cf72b4d72dd52bf)
(b 78
(b 104
(k 0x22c6a87a6e32a1adf14735cbd33a1e86832a65869b0c1b8d319fa46a2a52769835ad239b8a1b7cbd3dc7aa8698b8cd722e8ebf)
(k 0xb927c1c686a8ebf9f83167e353449f648c240a8406726b0d560aa40a073751d723b5033e55743d4f57d7a91a6417a35315be4893617a8b1157ebd84bd7e3550d378184d8d502af))
(k 0xb1284a93244c99250af4315be65922af097c0d5e54adc5883d46b9924d6e3294255d3f2856b4de064faf64c87aac4a164838dea7b99cd71c68b3069ba4687c3552bf))))))
(b 180
(b 102
(b 206
(k 0x3bd0937c27ee337e628ca2a869ce831770533c829c66f99eeb)
(b 218
(k 0x58a5241cfd032a4262ef116eb9f931549ee6aafc415a25f9060beb17b9d6bb1ee5f8cb759aa82b04739aa15af7304e73c5ae709c6459d628eef658ef679be4c4df3ad7295)
(k 0x3dd06bf2b4b932d1d33d05)))
(b 212
(b 190
(k 0x13af71866fa926297a679464bca4829d6679ae19ca924c957bac47597e7b8af6fa2a254d72fce62553ee3)
(k 0x2b46aa1aa47ba8a58a321c6bf33cad37e621e2bf37cc539e5207d20662e3a1e0c3c5be67a6e4dd2ea1865214bf154af26495588a91cc8527499254812ec9f71dac6d))
(b 222
(k 0x15b23426d99989d6bb2256b2742a5d65fb043ad76a28d244ae2186eb192df33e5262c8c9487599f2915a67ac64683a5e172cf3dc6d22467b8cd29ba54719d697a7e7d)
(k 0x98afd0333c972b5355651d3dd0d13a5dd0c4fcf74aa868298a94c8c0df6495331c185fd1dd662a3a152eb0e39fad6a3cc515477167d))))
(b 174
(b 200
(k 0x204af3dc8926c84a468aa64085918e2415f93246846afd8348dbe5699e33cef4ad8c949164492a17edf254b12b532a5058dbe8d2ed233dc652957e2fcc335ccf32c4d194a519667a55deb7)
(b 196
(b 102
(k 0x1aecb4e48e8b72c59667bbcb937c27b1d5b9ca54e52bf)
(b 112
(k 0x2ed2e4f96276c74186f59496276afc1da94dce62789ee83a4aef)
(k 0x1eebf3bcbb33cc91ea7b9da6795a6907b9a5765081a652bf314ad2bd1a919120f74b9a4f52c52b630f72b5924591a8e9966b8cb578b1ca4ed2c57e91)))
(b 204
(b 112
(k 0xf74c48b0f56f9ae4a4b17b9cabf04c6535b8ca2a92bbc27c8a32b32a1a461865d93e950795fa9427dc272a36a71d)
(b 102
(k 0xb16bc74cf3bc232df418df08f98b5ca119423e62cf25e52bf)
(k 0x2863abf2b44d95a57bdc094a857e8da9a4615edf33d2b631767b8bb3d4ed5f98a6495a6788eab5294c4df3d52a691293dd7a5c9ae8e895679961ee768da4bca4f52c57e91)))
(k 0x5563284ddd630b7afdeea99bf23))))
(b 176
(b 214
(b 187
(k 0x35cdf39ccf32cc3b1c84a3a529e8e52970f393e4569be4897e2a830e52af27c953e96217e6bce55d1764eb44df0af9c93e4095a7db19392fcdf254bb27d6e262ef39d4b3f)
(b 159
(k 0x27f314e4df1d698aa2a2c644fdd614b3f98c94295ee5e9867597e26241afceb2ecbd6f99721)
(b 117
(k 0xf737c712dc1a576186f5434e55ba34a108b719ae869ea26294bd4972b50d3e5be7d0e375a3292a624f99e7ca1a729aea5)
(k 0x9ab15ea61b7ccf0d77b99e2b46b986aaa2d31435bf390d79085cc84f76f99692a62719d701))))
(b 82
k0
(b 190
(k 0x15fad5b9264890234a54348d72b46938cdfb188b2fd6ebb)
(k 0x11d3bca55792234a5415b9d2dcafa3a5e4a93a34aec810eb5b94a182a513a45996b77780caeba3a954562d63234f7304a12457e4a469244b1252a54de3b3f))))
(k 0x5fbdc9b83495e6f24cd19fddc3967e9ca628ea45090f76497e4895e8e9334f073aad165fadcf9))))),
(b 168
(b 92
(k 0x729345a86d7297f3b09a474bf53ca1255ca579720f3b19b5960356cd3c8e93e4e8ba268a72c4c91369a1a87093e6d3b9056b5704d0a4da4e86a408a2c10a7408ca649425f89a8d)
(b 50
(b 84
(k 0x324951ddcaad23cab1fca726ca493eb9276b59a209b0fa340b1053e32872d9d92b5)
(k 0x53ae454d4f5fcdab5274cb3943eb44395725799624982950413683e1489211a3ed5d6b59ccb104a24a89b31c26e76b932cf29f15a87892c9))
(b 90
k0
(b 190
(k 0x16281194292b5329825f934c927c71a3ea598e9d8ba9931f4ec213638fa769fb38bacc4792bca11a537ec7490416c9be84a7eae6d)
(b 74
(k 0x26b5738cff0c95a93e5f9a62cd5727ccb6792c708fa6498269d343ed7e5a962c7)
(b 66
(k 0xe332413ed950992b513ec10b332542639f6e5)
(k 0x16b188926092a107493ed6915c7b3fc5895a3d9fedb4099e579664d1e49f0e35c97e6783131cc92ccaf20abf3f8e3324cf31caf2fd361f6c72ccd339c188823c892b92bdca364bf27d827d)))))))
(b 163
(b 92
(b 216
(k 0x4595e54b1c2e906319423f8de3bae4a70a19d8f2288da3b88b2a4ca26ad427d01369162694e69b040212d85a36882b5328a6b54d12d4c72e83bad4a3234ab304cb1099e8849ac9)
(k 0x183635fc6483bc9a368828329d1d3256a5c92a2128d394ff3ecb927c9d60a044a89a2891a329525ca96af15f729ae648fe4699620b3b09ab5992b1aa68d5cd6a2bf0d4249f3ed8327))
(b 50
(b 216
(k 0x31d2a6d09f5ba1e1c8827d2345d3241b56a7d8c91b47d4f97251083289824e8ba4a8db20cb9328db3450f104338f620ae49f3eaa46d9c2368ee7d87dab4b94a865bfd094f9a679)
(b 180
(k 0x1d6a8c344edd684deccb0c5dfdd66fa4f533ec434e1678e12fec796eeb739ca659f76b1aa6f9f6274fb32d9e849cf4f)
(b 192
(k 0xa6a1a72a6265a4a5952d39505b5d3c2d70d38cb97293e5bd7c8297d4353b6ba5aaf8324b9afc35cb7f)
(k 0x5ac7d54c32e5e34d4f549de708ca2691a16ae127c41b2cc7234da0a6cb2a429194494aabc3eb1e84aa6172a7cc47296a64ab49d149a7afebeb2f26384d3255013eca73244d9927d9f6f681))))
(b 246
(b 74
(k 0x1aec110d6d9aa9891626dc2b509f2d612579f6cb21a9ba124fa62a6ae4c7)
(b 66
(k 0x8b27c152b7304e53269f2715a64a9e6096e67c3c192e75a9f66088b0e441145726796f57)
(b 82
(k 0x75b4c7396e63b442a58e40b6ce12bc24902cf22a84896a69092b5f62b5096d99e4fb2c238824093e148ca2684fa04a9248a21530f4dd2f51c62b9)
(b 90
(k 0x4e89ab7204252ccaf2a41fdce41a2a33a627d9c22d453324e62dcc14f8c9599444595a454e733cfb23884b9d1536cfb3990f2dc8b4f96649)
(k 0x39084af20408b50d5c95324492bc9d029becc9aba869b8c4ca2d4c132c3f96a609974938cc90c96d9f65c9cd024d2cc9f)))))
(k 0xb9e952f11b272bda752c2066f630ccbed164e8f213e688d4459a2a6845c25b6511924d1926546850a7cfb304c92a4b72e83261260b6d4d33cfb1524fae4db57))))
(b 169
(b 216
(b 153
(k 0xde689fea29cead17212226a84791b47d5f966e31452c5920db6353582578fa599723bb5c0fb13494be106ad25c7f1e47d508ad1225d1e46d24f1d459cec7)
(b 155
(k 0x49c6365b314250504ed155663c0422dae6399e58ca4978b1a297231d5f3d)
(k 0xad4150d1be96962569967fb8c22cba3e966588dacf04dd1dc29888d80929659fe56b5c1223cb3e5a63a1a4b5314e5052c45bc25c611b0549cb12d64a8fb2d51c86c25aeed)))
(b 192
(b 153
(k 0x915fb8cef304b939c60ace46a8eaf9665cb5c2eb16a3b3250922a1aa6b18549425db3ae62726f36ebec7)
(k 0x3272d98bb579404305deb127505454658209f4655ac952755214d76b5d8216e5f93a21414a12051b675cc469366597f5f0c6df6c2a78a2bbce3c9b32afae747))
(b 180
(k 0x5ad635cce54bc396f6b1e3d311ce72d3d23)
(b 108
(b 222
(k 0x196a91f432a74194b63e93a8d1de3e8da6b92a8a9cee5)
(k 0x29ec79345154f1c8b954a8e7d25431c39a7a6ea3b1e6d0e7a49fe7282495236afe8a59a2a8d21a8a93e6381e9f46d2349551e5a15acb31dcb7b))
(k 0x22ea2848e5b19638f19372952469968a809a8b6b99e6393e8ab2cc9588e55cc392a49b0f41f06ba6ce5c9a0eb19f57210965bbcdb39cdf00d6c78f59dd62347d2b50d2744d84a626fb5d8281)))))
(b 171
(b 157
(b 216
(k 0x1f4952a42e4ad54b6ce12528f894ad592e70db23)
(k 0x1c2b939d1548c9133cdb1721b4652360e6d92267a461b4b90f4b71948d1252aaf3242d59648a46739b64db1e548357270748ce726cdb60883b857281))
(k 0x26d0144416ee35cc24c7394d50a926db6708952ddaa88b64cf081848d5534af39db25fa1e424b54b4bf4a51f4459eef))
(b 159
(b 176
(k 0x52dca1977f52d63a2a057b4bc8f88fc06a6a1a6e88a5ab5ae62d56b1f51f23495bd9094552d4048e9d6e5356c6af)
(k 0xd560a044256a9c99e5993e39d1533c9fc9a3aaf1c272a2b0f0e57393e4899e8ac9c0839c9aa33abe621966aabe2a71a329381aaa96baddcf01))
(b 158
(b 175
(k 0x8d759625c93e134b92b4c1324c772a04c9abc98a4629a9148ce71e47d236724f898b8ce78499f57)
(k 0x17273a04af21a9893173abe91ce471a3a57c5463a1a69889aa495719cf571b6638b9719a68e8d52ac952c5cf27))
(k 0x4344da229c9c66fcc49a9c69e9be86c8c5aa7257c1c3856a8e9c66fc5443d6a43d392bf1693939989392bd11b3a1a8f82c6c65bb5cd108b6ba36aee7)))))))⟩,
⟨(b 109
(b 80
(b 180
(k 0xf7ad9944d5ee8696b6b50c739ee55e1ab79e32310d759e2729b62ddee8cd4c3c49739da290a1a7b9ca1eefd3966b3b)
(b 204
(k 0xd13ad113c47f31cdb4146bb94f544c1cf7f44e46f710d959f27b9a658d2362d475cd6b80a26b5)
(k 0x75a02949fb535acf15bc4ae0278b172344cf704ac9b99b7cec3be7691a26909ce202169b6211bc992065747)))
(b 76
(b 199
(k 0x8b073699166da269931cb71b4a727cab1fc53a864f907115e298916850d20d2eb26cb71bc75aaea62689b97e469d)
(k 0x29a048b1234e916a712b4eca41353aa9aad131273f6424860e8ca4689a6e2b4eb1156a9a25aa62e73f6562a6a3c1dde1a66bc9ce52d513246a9ad63fa533786da49096a639ae29c9b28da301))
(b 84
(b 67
(k 0xe53bc25dce5694ed12f422d36869de80845c6473525017296a405eed708b729ee5396a3fb6c3d5ba5a9eed3)
(k 0xef3f934f71ce5a9eea703d3fbacdb26c728d734c9722dd67b83fa94ad3dc9a07f26a948b1ac411646721d4f651ae689b677a524d86ba6dd68283ada67321c9b36d6b31))
(b 86
(b 202
(k 0x43c8b0d187cc57f50c2be1e1367bc9d6f4fd0fbf8b30d)
(k 0x34c9d0f4cc3795e4c8722c819e1aa522cf134dac34dd64da1a43886b5d6e21a692bc9944d432f994829e2539d6699314fdee17cf739439e4eb73ae1b23))
(b 96
(k 0x1a49b35c4d0db45ad41f374f734c378f639835dcf0d34cef2d516551ae4d9ee3ddb68a9ea21cdb35dca1cb2b36d6a65)
(k 0x22c105164d8b5b747726c7f2dc87104ca1fc9b1aa729ae4da2cd2a5164970ef1bc8b2bcca1bc9b25c452c8654b49b39435d36435cb233dc479ca458aa3d88b25cf74d83d15445194f73fd4cd29d))))))
(b 97
(b 179
(b 202
(k 0x3e4b79f2879ae6a9b6bbbf4e54c461e520a6e587aeeafd0d3f072b6e7e939a26fcac948db2fce565cbe98cdc17e4e3cd3704ce22daa26aa628789743dcb7f)
(b 214
(k 0xca9d1fc611b4710a76f9aa738b76d9ea344df2d5d7651d6439eac3094afdbe75a926ba227c9e6405296d83ad16d1354bf729ee5f1f29f95741cb74fd294adca7a9d731)
(b 226
(k 0xeb30c5f3d4d50be7a9b6808c37596c0fa43689ea639ae5f9e2870c5b75573dd43939334066e710f589a1f3116a2870f4dc615babea68e208b6bcc4d52fcbe3e9d6e5)
(b 190
(k 0x1d6bbdfd373941870193a7f5f50d0f0bf1c5ca6f9e2539ee75dbc29dbe72842c04e5144615b861a14991b4617586dcdce357)
(k 0x3ae567eaae653e5074dd1350c7d01c46b2732840cfc711d638a626539656a1a264acfb5f)))))
(b 129
(b 197
(k 0x75a5ca32f4c74048b30cdb13780b9cf5)
(b 119
(k 0x8b3ace73dd013d43ac5e7ba027abf4ad)
(k 0x1eec73d47339cad0a550dce3f9ee4594e56880bad2e7e87e917012b4f7639eb7f04056a4f738e74b8c75694e097809eae745d9421dce7ba867a9464b8c73ddfa31d5a5f)))
(b 119
(k 0x4adae6f8fd37d2e43bac7b404c71d67ea4ef5)
(k 0x116e72b4e50e74594656822e92eb4bb5cbd2fc4052e8c9b6df0db809fe6fb1c29dce6f83ba2cf76397a5692f21056a5dd6809fe7297e404db3dcad3fcd7639be7a9e335))))
(b 133
(b 102
(k 0x28c8b1fce72141470772a1a3f96a9aa3c435ce398f2569e25a90d4d4ff1b4793fa9c1e25191d3e6990d568ff434ad1e4fe7d)
(b 165
(k 0x3753f271f44d5ba88a86a39faa7)
(b 179
(k 0x2d96e4c8a6358e24eab4ab08d93a7c2acad468ef729ba8f05b3e816e4f53127779e29cced1a3be224e5baa711ab5)
(k 0x23c30dfa459e2a7274234ff61a0218707405ce788579cd011c43760ea70e242adc7791e6193e7d9b9ecad))))
(b 103
(b 129
(b 89
(k 0x3c44351a6ea0e809e2eb27ef528c7a94a0e2228be1f86c44909d6a09de61a0a435ea2f2d42358e7a952db)
(b 111
(k 0x13f3cda6873ac5b)
(b 199
(k 0x5f90d013c425dd677a027b9e27a96c2a51e43a22468eb3c4f53f94cdb)
(k 0x55425d467acf4889d682d246da227ac646d9eaf7179758c7888e27b9eb0d21a94a327a886b7cf33d6227b9b6445193d5462230d8097cf1))))
(b 141
(k 0x4a60e5a91682cad353dcfd3c42aa46a2e02569867b8f678b1cf5)
(k 0x1394bb7cf53fda64a5ae518d6eb3c44454a7592e1116fc35353c521698fe61aacbd31c7588ca8d011114692e479870d19cf10468e25b86987356f9eebf)))
(b 115
(k 0x1bef12acef424e70966b96a949566397ee503ec042f8da358e2638e6872041c48610a2d520e68f21c8b4e82faa4851647d4b956d1)
(b 91
(b 129
(b 153
(k 0x1471925d2518ef139c4a633311316392f0112e2997f0d)
(b 111
(k 0x21adb39d3108b4ba1a98bac275ce369164b94b01)
(b 146
(k 0x14678c053130cd72fc529464ba1aef39cad0c35494aeb)
(k 0x1f2a5434970597e95a4b9562aa346d16e299056d828a34412946d0e62f94a698e265072208e27dab9014152b4c4a38591f58efd061b6e4e2fa629fc3676a9))))
(b 141
(k 0x16ac71ae519ca55929619ce56822dcea530cad5acac31d1655cd4f706b2b552619ee7287291b3b5f95612752a2d6b0d)
(k 0x9ab5c0a551aa4b56bbacc7052ad51629546404a33ada611943516a563b94f10a57588ca94f12330d25dbe7b869cd4ef4e5cabf)))
(b 157
(k 0x11aad3d4df21cc32fcd72aca3039d16d15a97ea50bf9496a3d8d6459ca97)
(k 0x45b6cb52b4a325cf50c76d8ab2d4a32b5a2728732acdb22cf528cd6f31ca08b25e22df5f8863993e5696a3d9ce7a9462acad029c34a56395a55a2ca36d986091ad53ac70795aa947f2ada277)))))))),
(b 84
(b 153
(b 131
(k 0x328f224982b90eb83a3cc93541e7317a9f277a769a9b26aa9a81a2a73a4683)
(b 124
(k 0x9bb9cd536cb53acd131c11ee7c59f71d)
(b 82
(k 0x17283b5c44d3183a3ac734444c490972683a3aad)
(b 89
(k 0x2566518e339726d96a5686bc25ceb10fb84a3a1544d44ceb1960e8f0d76d9c65a9ce9b0ef6c91e5696a558959362683)
(k 0x2c5b2e73eca1a9695c1c989b6739f691a0e758a33acd92d4d131dde162e731c51e970736e3a53)))))
(b 135
(b 176
(k 0x47696ef37c8493698bc51314ea4a22299a63e95a5196aeb)
(b 187
(k 0x12b79b9d4344c6743505454ff40cef)
(k 0x7d26c3cd165f1946b0db84a1a82a06262c934c6736de27783faacad39cef7d91c22a831f47726ca7789de7382e5bec12d50380a26324e7464fb404989f72b1317dc4de673)))
(b 171
(k 0xe7354ad26cb531c3adced9075a55a6379163e94e89843b7cd94dae44598e5691337d1d53992db)
(b 81
(k 0x569a26abcc20ea76c9f6ef1aa589363656a4ea22e70b13f9b2549365ab8c3adf2839c6455e254a0639cb979853906b5172c120f0338dead3)
(b 180
(k 0xd982bc5013e4f338c286b59fa469594962d72eb474789e66a9c6fb22a7da12ba858da2eb364fb356923ac9b3ecd53997f54d7350e3ae7)
(b 189
(k 0x79ab45694ee71165694edf1d6589aa19d4e8e8ee71b4c1cdf27d9de808e78e8c183a0657031dea8b4d9a660907778531049b29c3525465b18c140d7344d9221)
(k 0xd139d0110383b649b2e42d5ce51a0eeb15a639a2fb)))))))
(b 60
(b 86
(b 82
(k 0xbf169fd1118e6d9b2739a24fa6c52d7ee5)
(k 0x1fc26ca71369f208f43cc533f0bf78827ce7c5c3c522c4c729cff04dafde29f20c8c7da864d8ff0a787936b3bc646136799ea7597f3f21e7f93f23397321629f31c7998e73a6c809e673a9e7635))
(b 82
(b 204
(k 0x14347cb31b49f0f58fa762e5e67f9f623ef53ee267f1e67d9eac108fb1dea7fa1a6c9ae1aeb9435317982d844b3738518da1b2cde29b)
(k 0xc6111b47f47c38e1282cec2fc6d4da5602cb927dfea184d9f6b34ac8fae6c59e29da1a0b3f89b27cd73ee27930ffc5ac6968df3c4e33ad013ece73fd366ba2209b5171f4354d2b52dcb07))
(b 80
(b 85
(k 0x1b646411ccf315a3396a5b82c9f174f50bf7a9e2798bf34daa425f6c1)
(k 0x4ec4edce4f850db68b11d81aa69dcfc3d48c7ac4c3ea70634b94e5a8fe2a67387d162fc7f29c8b4fadc36493339726d9aac1))
(b 74
(b 89
(k 0xa58437341d7b20f2b12b10a0e651f65f9de7989fb6e3a53a4e21ee736cfb4850775d4c39cdb808fe1d6d7355e6819df3b080baf167298e8183be2dfe4fa0f23)
(b 85
(k 0x34d6a4f98e3397f310bf7a8d92fddf1f13b779f6a59e691c346b93e5f9367290f424bf37cfef1)
(k 0x14e589725a93e7726c4f8bf4d9925382fe76b13246b29c65788ce269fc435b67d97e75872ac4db26dce0cebf354e71aa60a7de28f)))
(b 194
(k 0x26c9734cbf1bcb528c770fb39eae8b0eb87b26a912507)
(b 182
(k 0x34d065c9363f8eb3cd161b15420ee5b193f7adec356ae83a06249536b)
(b 206
(k 0x17e7347954970d34a4aa5192e3395a77a0e83107b58a610a1e799ea1bef139d1d1aefb2fd073d67e8b075b24ef6ba3a192ce885ca7a907414eb3ecef5f90948d3f4761e7f)
(k 0xad24c7f39cb52e434e7e5fa0c9b05c9b62139d07a9873a3cb535e468b))))))))
(b 80
(b 204
(b 118
(k 0x202eb37cfb464d9434ff0776f9d68e9aa5a9f66dbd4485f27da027fa1ee7)
(b 111
(k 0x23a772c4f5194c59be8344c7a9fe459e6b7)
(k 0x1dcd51947d0809e7739da3ea190f3fcbf1a6a6845c051f39cee5b95717110ebc5a22b9a861eb471f63e29d7b1f6261f2f144e767f0a1c96d68fa264053144de61be95215434ede303)))
(b 180
(b 190
(k 0xa1b64ccb2ebfbc4ff0e76a96a7f9f671bad03)
(k 0x20ced6b40c424fb78a623ed0140d31c593a106f13bc3048efb4743ecf323b9c9fa18852b172b5a1298af66c93e8e8833cd191f279a3a42b9cf19da063d))
(b 168
(k 0x13b020a0ca734cfabf93e1aae537ce395e4d1d05cbae566ca268e9f64fa964a8f40eeb3caca7208522878b4aeff23)
(k 0x3c6461aa136083e3282ec0481b4c650f120afd06246f13fd4e8e881a554348c5c9f680a3220ca727cfb799a7471f67994e759ce286f139db2a9d8c202f3739b69188b304b7255f72b108fb57))))
(b 104
(b 82
(k 0x27727d482c5f8163ec0b6b836dfe3fdf679e4eae391c6358ce36c9f2e4de2e8d73d4ff39cfb1ca273f)
(b 70
(k 0x5f9b52b2754344c22e02479f6299ea8ea4e1f72b4fd7e778e434d06479170f)
(k 0xc1083698ba1c64796f3f49c9231c8f1dc8348c721cf3b27cd320c43d8e69c8c828505cced362fc5fc3cb50e42fde24ea1b3f4186397273a6c9197e9da0cff2083bae44d9063bafd826d)))
(b 56
(b 112
(k 0x731fe1e550e487175271bc0d67e9da1e1ea1417efb3f9ca7d)
(k 0x2778b40d2b5cd230e4484d32c4c773a466a93b1747d4fbe4db04fb7de2798d535ce37d9d610578936c73ac3c4fa36b5ce32d5b63ac9b34cd736cd54ecdf31dcf3f))
(k 0x39d6a2aa2c4da46729238797e8527c5f8638852b4587a778ba1ce7795cff39420afd0a0febf31cd7394fa39))))))⟩⟩,
⟨⟨(b 167
(b 124
(b 180
(b 197
(k 0xb0d1c38e8eae8e78095b7315db0d6d3d45477849af4a57095b6f10668a6a629522eb475be92c7)
(k 0x18edb33ca52b44c9464a8d1599ce1331f5885fa0ce75691f48d5b4fd1539d4a2b1765398e8a99e2356a7385faed62790d1314ce48c14af11763e569968c98aa4cfce14189ab1db615aa52559e93))
(b 155
k0
(b 168
(k 0x344df2d54504baf4a52b5a2659626398a67a8a692732114a63a345d85ea45624a9465699e5998ed70a5234a12b47d4188d29522234a567afc5285686a625898a49862afd8edb)
(k 0x12f38d230cfa3aae909b68f83caecd746c8fa94b50ad3ea4e7f1345467a2a8fa1290bf527))))
(b 114
(b 141
(k 0xa72652313956aab13242fd0ee2734747d2335d3671c3d0d)
(k 0x5ed1d0143cd304bb44ee0f649b44b15e9c31538c23f0f688df4351f3bce11df0f98a261f287d24e1918364fb3951d0143cd738c2f63e7ca1a87afc485c6879e2d39fa0c878ee71936e7))
(b 159
(k 0x5fb3ccb39c14abf2f5061b59e4a9cf1f0a56795273a2a9f973a99671b0b12f4e7c79614bd5b5051f9f8cf4548aa7e36a94d739ea70f)
(b 129
(b 115
(k 0xd74cc5454a14890f1419524cacd23284cd06ba04fa369fa91)
(b 214
(k 0x244fd0f4a524e8f85ac561e8d37411d7e5691207f9cb6c5920d8a7d22a769f2b3)
(k 0x992fd3f2c4d32cc27edb89a1e89122b3a620fda4a9d0143db659836a94955dc549f48d2ce7e9b076ce4b36da2b2f)))
(b 149
(k 0x126bd35c2d5be5e8c2628fb011826288d3e56a49a265ea9c6fa1a5ea26b310653996589b667826d4ab52c4b3738af2a57b0f)
(b 179
(k 0x4db1db66c94f392cc4d9c689a368fa467eaa46b9325a94e639a62ce93a468da3e6d2a4295673f3f57eb1)
(k 0x1b70f2fcb30cf5faf42949587b1c47e1ee7041cfd7e6bb4c2971f9c8ada3afe698a9a4e1ea9)))))))
(b 168
(b 151
(b 124
(k 0xb92ea26ad4253136c80b7c1e2b11f54a469464a972cf042a65066092228ca74686d31c85234ad2454abf)
(k 0xad9cb6c1554e71f136dae4a737c6986da64a52d49fafd2186a1eb10d34e57e569be63a1e3644066a698f2bf2b50f9f8ad8a856c4c4994a63afc14abf3ba725a9af0d5ca46bb))
(b 147
(k 0x67afe0668bc58d4e50f0bd80966e11534e501435068aaec1dd4a3d91a8a8cf63a1ac9)
(b 149
(k 0xbd80c34a70d759a72cf43cc9)
(b 153
(k 0x3258f254b521344103a9a0c9b9aa4a3b5926cb4c6caa6404b334d361b2835e9aa6482cda68314ac92c4ad35448af57f0d)
(k 0x4342fd8e5c50d345ae8aa1e52a1256877554d121220d4521d7f3529c5ec54c935da62aa9534cbf4842fd4a6b92a8a966c943d9ef1)))))
(b 170
(k 0x635d9526893940cd12a4896db7cd733ced01b3155d96e6fcacbf7499ee3434c926a6b97a639be0df8fb45033262a7186998e9aa42952fc8b2c59ef1)
(b 174
(b 159
(b 127
(b 179
(k 0x166bf234c75e4af55c5bd7eabd453f17a589561fc852341756646a2d7f29)
(k 0x253374c4bd464c734cad064cdd1a639621dd5b225511b4d552bc4469666595a26ed32c4ab4b4a32b42b512a6a5acb52a32ed))
(b 133
k0
(b 92
(k 0x2f4d349cb716e8d1b41430d2e9820776394f3f4dd2f469da2dea6a0d2f11c532846b56ca714e3b88e399122ecfd4abf)
(k 0x53da5be56b45092f44dde25ba1e1e2df2dc8c8b3b7cd380ab63964a2538b59d2b2feb386afe7e2b6bb234568a634956aeab69f8a0b1d378089794afd154244566e8698ead89731cbd94b7e6283))))
(b 161
(b 127
(k 0x4555a63b24855546d0a52b8da2d9aeb313d58858b24d3528a52c53d36afce943caa97e979aa6ba1e1bf3d4552931d928d)
(b 147
(k 0x29cbb262a8a5253a0c4fd6680820d67714066e74a1f15)
(k 0x85454bb1555fa4a8ab1cb343c2e4d9aa849d7395a2a1226e48a7e94962bf425313666a4dd094bd0f8ab4c2952764aaa53a02878a52a4c94a4b310f4055259ab6949b42950663aed7ed7)))
(k 0x1aec70bebca625a916df21a17edb535314953724aa6a62d32f51572bb4cf)))
(b 173
(b 158
(k 0xbf77c6d234ac8aa56779ce38ce70a95bb6e1b27)
(k 0x23e836fcfce714d5756122cb55fa4e4a5453c56d535be54e2a2acb7739aaef384d944c2fd35719a27084896ec7778bb4ad1b7382957e5ebbcdb11f6d8bb5e8f28ab84d16fba50d))
(k 0x14a93bbce12ed233244f5ae90a8a33dc62a2cf77c3d35)))))),
(b 157
(b 90
(b 214
(k 0x9b7cca5354945ac3d3f4851541c405f24851d4a61e8a98a559361166eadcb532e0e97053cd49b83bd44c96a5b95a538aeca4df2d4d33d57e1b6af2d51629d562d5370d)
(b 194
(b 202
(k 0x1faed4355f314af05f86aa17695e4b98ad52a4769f29f92e6fa2a9ba4e2af372ae1b1d)
(b 70
(k 0x11d57cdd052124dc34659fe9fa0aab92e939fa838db264af2a61b7716aa29529b884afcff165849feb524c8149d217695f47)
(k 0x2863b474343561a9ba52a38c5434ed2863a4d036e8eed515378ea1a28497435aa4d9f46d)))
(k 0x3f50d60c0db3b4dd5ea3a052721e6282ae1b273b886c9ca332cab8eaa44950f4a445c3501b2a324a4f949cf56a9392a4b728450ad4c52acf58e9373f)))
(b 104
(b 82
(k 0xf52649735c87076cadae869ea9b1fa2fe1a43a4257a2a629eb5304ccadda9fa1a579ea24eed25c9b3d57f1d)
(b 86
(k 0x679aac423b3f91bb449c655f8bf4d95687829e4ebf2ac878ec34f5)
(k 0x869a69b314a148c23a9b2a8508ab1d54c451d5da2d62ec75629184194cbf07c07d329b29cc5369ea17f0d23afd3b5011772c63a82a6e91a5286aa72b11d58c3ccacd)))
(b 97
(k 0x9f922752acb724c810fa0a27d3b435214b1408df3fd094840b7296fc34f52d4da99)
(b 146
(k 0xfa9743421a759fa84b52ac48e7e87819e3a8142a8eb39234fd0f36a56a9847c344d54ef524cfd43ced3eabc3b9aa95a3a1aa7d1dcda58aa699)
(k 0x4c9f5093351911e5694e509570d2c4519326695a40962429563fd3f25d152c4f508142a2a7a9ff0d57b2c245da36962b5)))))
(b 163
(b 133
(k 0x9c97a992344ae428c8fe84922509023a9964d886cac8b2b51a42a7c376264b865a7e1a2273f4ddeaaf10d95a02698ea93a1e9f96eb5)
(k 0x21abd95b5c42d066f99a639a64d88331cd326cdf55c0443dbe98a02404df26ccf9490934d217692ec502fcae52849565a84b9f56ecb0a79fa5269a1a7e86ec84e7434d39389faa4b55252785996f5))
(b 175
(b 141
(b 104
(k 0x1625d3148caca629dcf5119a1a42959fa252b11f61b1d)
(k 0x4acaf1165c97e58c348c850a3b3986a12629faf72d4434daa3a0e878a11dc1f5423b98b1d29c2fd6ad5050c367262a529dc2e7e25296c354731c77129869167ecee568d))
(k 0x10d40493a1a11a7d9fbd509076c049f25cb16298e90b9c52493909fe13f85a34dd0bf9cc35137a9aed5))
(b 187
(b 165
(k 0x314faa91375389bc2d27629ab3526e54c3462a6e11a86d94dd50d3993a528d9fb5310b5096e3a9520d522adccf1dc36d6e73a9ca934d1a13edd33c2fdba45996a72a42a4dd5791a80a86c526cfb3f)
(b 141
(b 104
(k 0x1191ec3ea7e86ca46b16eb12327e9ce7fa9c1bd1e3d9be5b88f3b5393e962c5)
(b 90
(k 0x4ec816845f2dcc521a7390280a325596a949bf5314e7396a848b5314b72aca780a1a405bf2b0a16a96a47a724346f4e4b55b87ba05014e54f3f)
(k 0xfac51ed5a3690a3c87b1acb7869faf74ac1b485538a74055e84853cfd6e86b2cb5)))
(k 0x1294045ba028c9625aa1acb5241ecab80898ad5096288a9aedd1ae86a728d6ab9c34d367f81e63655a6d0d8097a62a62df)))
(b 90
(b 133
(k 0x36c86bae7434b54e515424ff14773a728ca4ea7996236a707d57cfe1af5)
(k 0x7ab6c5ba6d0923c2728ccfdee6fa4269a1273b3c5f9ea7b9ae67997292a42b5ee809323ddbe699522046d2a43d65a989b68ca533f2b5cec5))
(b 82
(k 0x4c93673bd426cc57aa02df34cd736c3fe7e86b2c15d9fb6d9e80a1232e525e8af2b4cb62bdc1a6f5628aabd4bf4a50d6f98e659aea9)
(k 0x15301054b15ea7ba02df35c2fcc529deedb32c37d0d34cd7355366d81633f86b6cf526d2942501315ee18aff3dcd76587ab4ced4a4c72fcd7058b9e030d32d5285)))))))⟩,
⟨(b 159
(b 108
(b 82
(k 0x629d9fc8d031839ae6995a4fb94a910941836bb5074f59e7194ecb)
(b 74
(k 0xa70fa0665d4c58a6e67a426394e818ee8e9342ce033b)
(k 0x1344ec1f1e8b520c70996cf41cfb268ee81284b71445cdca136062a82628b2693a8f284835a88365952750911253b5fa12549022fccb8e851a059e8d)))
(b 174
(k 0x24b4b4ed43304c959cb74dc3911d9299280a0e9ba04b3a0259d6b05d3adccc998c9c4c583768135db2702eeb57e6b96e4f96636cc6e6838c1cc4c94753b2cd07307173f)
(b 196
(k 0x4a53d4fc9fc35374ad0f)
(b 207
(b 153
(k 0x2c5014c498856bb4e7306b5c954393bed093fcb5b3aa5a86a9abf07)
(k 0x6aa7c8328cad31c8f2c417eed7dcb462e7e6a99e84cec202c77daaaa19c286c4507040d1e0e116b72b4b17d922cb06ca060e768a0ac60288848c04e727d076aa521dad928c7f4a447c052539df6c1))
(b 75
(k 0x4e5ab073d5011823d93e183597fa764061ed949c6aa4e87a770913f4e5274559673a5a95a4a80bec1830740a1e739f65696e9d8cb14452d829ea7228c1ce743e3a20b814064ee5)
(b 53
(k 0x39d0d33d154dd3f3fd254c44c5b273a1211ed96a993010e5ce902a3c1c0ad72bb4e798a026ca4a585961b2ed32d0139d82fb)
(k 0x29eca7296f99324b11fe7da6280a0f6b16e54996569f44c726b5a8621a9f41ce70ee910be538ee81c5b04c59cf3b)))))))
(b 165
(b 82
(k 0x46b6d8e8b304cb2cc405be98a4e978ee6994eb909fb1ee271880b7d1d4d9a698a5ebf08eaa49f6394e69abc26d7e579724099213f1d2fcc965a22cf)
(b 124
(k 0x1972523a6fc04b33b436d6a8488d6797e6f846a7eb5304bf394db0d0c78e9032359e6f9c731)
(b 110
(k 0x144a19fb061eaa6548d433c826d1d56b27422d423b96e5891a4d)
(b 208
(k 0x40cdcd350c26dbe8495f070fb8e9be93c9453a0a6a9c655e3b01)
(b 250
(k 0x67c74d32fce714e5fa5e4d9be84846d463b0d04dc75cb31058c74d32fccf26bb49c9be84a3a38e6249d310bf2c6e654c767f01)
(k 0x93bb4df4e445876a636b54d6a435831d0a7474d55a98258b4c4fd1a9886d76a0ebf15794a4e8e8e3988bf62cc12c5733fe7f01))))))
(b 158
(b 169
(b 82
(k 0x1ceb928a8e88eb953f92a0ac732d150cb5b893a7ca91533f5f87a3fb8c2e73f4757e84aae2a64ed71116397e22cb928d365b8bf4688d2fc9f35d96cf)
(k 0x5152524b1d72a5a829052fd1d6c992c7304305b280a3a59b9d150c7269311348d5fad6e30abaa53f4257e4fc5132ca98e95e598c12849193b5c9199250902518ee5b91a18e8191a5ba2c813249acf))
(k 0x14d474c74951508697eb5d35ca459ce6997268836d5c812bd03345b30506bc74e5549924d9a25894e6ca0a6983eafcc72dc0f6462e89ab1325c61831d3449b73c04cf))
(b 169
(b 155
(k 0x5b9832b474639828b16e639f45491ab30b18e9a293a125697263b94262c72c56f01)
(b 135
(k 0xaf2dc649664597265a92989c32743d010b180a1a4b9663e88f2c48b1f59626ec17096f1d)
(k 0x24aff12e6596256972a2b8c4165664a02256ad92a867185ba5c674b4e398a0e0975f9b70d4c4cb2b4670ad50997258eb1d09)))
(k 0x1366aa42d944471c24cf38501))))),
⟨(b 170
(b 78
(k 0x172df35c2fdc6254df49c8b63aa68ebc4c30b586986eb3644a56a7da36639b28a85cdc7474bd1b0c754a065ad5cd998bbc2d72998a1a798f1475312d5c68da8a6f9b29f)
(b 90
(k 0x4fb561a30c9f71cc49731cf30e39daf6a1aa7150c579a366aaa675a1a2fdc6fb21a7d9e616b29758255564fb1de2cf)
(k 0xa6fb3041e83063afb2d5762e9e49f1b21ca2a8da74b933c27cba1e8873443d1255227d7631c7b2a45d1f6bb33c60a7cb27d0e3309d62632f2c8109243d12e612e41c67f2a6e6b1964ba95)))
(b 194
(b 163
(k 0x1e41761a4f92e63a54b309f719a2638f6659767d0cf5a9766393e9d0b2949c663a1ad69930f4e32a4c99c6a693e7d946ae1aa86e2d2931e9e0b3731b673af6a6a2b8f0c5d94b34f3ee6e8d)
(b 169
(k 0xbabb1342ae5d55a6ec5a1a7192663aa6950e49f5ccb31266393e3c860b9cba9d14f2a58f5ccb24f87aaba22659f46f92931d317399ea8a2a71a1a8d)
(k 0x16355d4f40458ea2b5a665d93a4549d2369eab8b538cd73fc86ac71513a4b9c686b9e02eb0d92e9fe4faa299a2a2ae9dcc5112d49d3051532e02ef)))
(b 186
(k 0x3eaa49d23a0e54f9f4a90d794a8ea1a7437e02a3a868d73bec166937da7a4261a9283edcc739f68d11ab31265a9a2a2a7602ef)
(b 114
(b 242
(b 155
(k 0x4fe86f34f4d94c529444ef394ff0a9939d698a22a191a72bec274e64291a3c8bb01)
(k 0x13f36cef05aa0731779d70148cff1f68a93e6d8468221e92ac738cb111563a149d1364f94ed9b084158edb3ecef38c9f458511649527c5d09f718f6378ba9d185aaf1))
(b 206
(k 0x73c34c738d7b13f7192e6388eb6cd560d3b5ee1af3365030db79a2a4f962454e729c9f6caa60a74593646b6c9f454e76388a91c9f4edc6f1)
(k 0x9fccd234ec54ce54ecef3ff32b5d3c0b2859da067f9e67dcdc819d64f9b673a7e7d840d3eef35c117056db1cf309f9db8c3e90aa9b9de373)))
(b 202
(b 90
(k 0x68c14c75cd3740ce3425190e373853e3a59354e364c3d9ba7e0d58ee2d4d4dc68b6d1586bcc7399e1aa9f39cdb37e1a8aaa6152db22c8545482b9d8e21a9f33dc6f1)
(k 0x2a4111e286acc55184790b1789b2869c679a14c58a29b8ba4f89b964610878097e53926728e45cd432c9c651788b334436d52c7174394b278a7de67d))
(b 98
(k 0x14f434799d6779fe54d094c4df78cdc1d4b5236a64fa0a779ff6b072b9df61cf6b799de1ceb548e0213e750df6393e689643d98e6c96246aa639175e38b)
(k 0x62ddf0d4654340c9f9d6679be93a06f354c6da6e4c58e9499e27dc6a9bc43461a80a52779e2829fe7198ee7))))))),
(b 114
(b 167
(k 0x11f1f50d34cad0bd3e97e699c7831212b68eadc1d2f147324d3bbb063855d5250d34f1683c8c49d374e53dbba46ab893ddeb6504c98fa02979551c6ad5251f4dc719363be2cf53f68edb)
(b 165
(k 0x26e1a3e96aff36c36e1a53b1c5cb8d071396c97ea3b7c83a4286a9a194539f5474bcc90a53ba4a2394e955c9c6d3)
(k 0x38db75f3f54b56d2f5dd0940ce148c1c6955c9c2ff3944c5236f9fe05e9f61a92a0d23254d77289cc34d331d5d183c5cfd5b484afc1c52a1abb9925392ab913fc5c8dc6f9)))
(b 170
(k 0x6dd5d4b749f240a5e7d40c3263e172e9326be819034044c5f299c34d3ab87ac0c8934cf73265ea5a5547)
(b 146
(k 0xd397c0c31cd1989c64abe5073fcc937c434a738e7ea6a0e6882967ebf03bd554a5fae4c5325a6f53842fe464850d6899e7090d34d4735c9e97ea3b45013867ef7)
(b 194
(k 0x56caea1a9ea9a96a7f0148ccf35ce137d0907d70a5ea386da1b2f0d94be1a98ba5474a99291bfd07)
(b 186
(b 82
(k 0x20ce17bcfd473fc435ea1ee86d7db62caf734ce538cd73fd479fa62a928eafa1a7689fa9abf344db315eec9)
(k 0x1ea1ecfc993fc81c1a8e3532413f7aa5f033dce1c18f764a8e4d11209b0d7b8f717552769fe4fd9281acccd))
(k 0x172f53e4b30e5699be147bbcfdeed111f7bb8405fc3572d337ce37a9da6da6a689c228f3f15f5f98a53b6dee98aa45c97e31cdf434d37a9c26b9dac9))))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40040110100000000000000000000000000000000, 0x40000000000000000000000000024004104c0000000000000000000000000000000000) :=
(b 124
(b 102
worker1.2.1.2.2
worker3.1.2.1.2)
(b 114
(b 178
worker1.2.2.2.2.2
(b 187
worker3.2.1.2.1
(b 175
worker2.2.2.2.1
worker0.1.1.2.2)))
(b 159
worker2.1.1.2.1
(b 129
(b 104
worker0.1.2.1.2
worker1.1.2.1.1)
(b 119
worker3.2.2.1.2
worker0.1.1.2.1)))))

private theorem closed1 : ClosedState 279 (0x40110100000000000000000000000000000000, 0x40000000000000000000000000004404104c0000000000000000000000000000000000) :=
(b 178
(b 167
(b 149
worker0.1.2.2.2.1
(b 129
worker0.1.2.1.1
worker3.1.2.1.1))
(b 112
worker3.1.1.1.2
(b 147
(b 165
worker2.2.1.2.2
worker3.1.2.2.1)
(b 137
worker0.2.1.2.1
(b 127
worker2.2.2.1.2
worker1.1.1.2.1)))))
(b 184
(b 102
(b 146
worker0.2.2.1.2
(b 114
worker3.2.1.2.2
(b 186
worker3.2.2.2.1
(b 194
worker3.2.1.1.2
worker0.1.1.1.2))))
(b 112
(b 108
worker2.2.2.2.2.1
(b 180
worker3.2.2.2.2.1
(b 192
worker1.2.2.2.1
worker1.1.1.1.2)))
(b 92
(b 108
worker0.2.2.2.2.2
worker1.1.1.1.1)
(b 82
(b 108
worker2.2.2.1.1
worker2.1.1.1.2)
(b 182
worker0.2.2.2.2.1
(b 192
worker0.1.2.2.1
(b 202
worker2.2.1.1.2
worker1.2.1.1.1)))))))
(b 169
(b 170
(b 192
worker1.1.2.2.1
worker1.2.2.1.1)
(b 186
(b 112
worker0.2.2.2.1
(b 82
worker1.2.1.1.2
worker0.2.1.1.2))
(b 194
(b 182
worker1.2.2.1.2
worker2.1.1.1.1)
(b 146
worker3.2.1.1.1
(b 114
worker0.1.1.1.1
worker2.1.2.1.2)))))
(b 157
(b 170
worker0.2.1.1.1
(b 176
(b 114
worker2.2.1.1.1
worker2.1.2.2.2.2)
(b 168
worker2.1.2.2.2.1
(b 180
worker3.1.2.2.2.1
worker0.2.1.2.2))))
(b 163
(b 182
worker2.1.2.1.1
(b 174
worker2.1.1.2.2
worker1.1.1.2.2))
(b 175
(b 202
worker1.1.2.1.2
(b 170
worker2.2.2.2.2.2
(b 194
worker1.2.2.2.2.1
worker3.1.1.1.1)))
(b 187
(b 170
worker2.2.1.2.1
(b 174
worker3.1.1.2.2
(b 168
worker3.1.2.2.2.2
(b 176
worker0.1.2.2.2.2
worker1.1.2.2.2))))
(b 181
(b 202
worker3.2.2.1.1
(b 182
worker3.2.2.2.2.2
(b 192
worker0.2.2.1.1
worker2.1.2.2.1)))
(b 202
worker1.2.1.2.1
worker3.1.1.2.1)))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4.result
