import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2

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

private def cellTable : Nat := 0x10b8541e070280c01fefe7ebf1f6fa7cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab156a853a994aa451a8942a04fa793a9b4ca612e9449a49208e46a250c84419f8fa7b3d1e4f0773b1d4e873389c0de6e361a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b85826120883c1a0c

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
private theorem worker0 : ((((ClosedState 279 (0x20400320000000000000000000000000000000, 0x40000000000000000000000000002804c29da010084080000000000000000000000000) ∧
ClosedState 279 (0x20010300000040000000000000000000000000, 0x40000000000000000000000410410014429ca050041000000000000000000000000000)) ∧
(ClosedState 279 (0xa0400320000000000000000000000000000000, 0x40000000000000000000000000002004429da010084080000000000000000000000000) ∧
ClosedState 279 (0x2040030000c000000000000000000000000000, 0x40000000000000000000000000000004c29da010080080000000000000000000000000))) ∧
((ClosedState 279 (0x20400300084000000000000000000000000000, 0x40000000000000000000000000000404429da010000000000000000000000000000000) ∧
ClosedState 279 (0x40000020010300000000000000000000000000000000, 0x40000000000000000000000000010014469ca050040400040004000000000000000000)) ∧
(ClosedState 279 (0x200024400300080000000000000000000000000000, 0x40000000000000000000000000000004429da010004000000000000000000000000000) ∧
ClosedState 279 (0xa0400300004000000000000000000000000000, 0x40000000000000000000000000010004429da010080080000000000000000000000000)))) ∧
(((ClosedState 279 (0x280020400300000000000000000000000000000000, 0x40000000000000000000000000000004c29da010084080000000000000000000000000) ∧
ClosedState 279 (0x20010340000000000000000000000000000000, 0x40000000000000000000000000010014c29ca0100c8000000000000000000000000000)) ∧
(ClosedState 279 (0x10020400300000080040000000000000000000000, 0x40000000000000000000000000002004429da031084000000000000000000000000000) ∧
ClosedState 279 (0x40020400300004080000000000000000000000000, 0x40000000000000000000000000000004429da010080000000000000000000000000000))) ∧
((ClosedState 279 (0x40000000020010300000040000000000000000000000000, 0x40000000000000000000000010410014429ca050040000000000000000000000000000) ∧
ClosedState 279 (0x20400308004000000000000000000000000000, 0x40000000000000000000000000000004c29da810088080000000000000000000000000)) ∧
(ClosedState 279 (0x80020400301000080000000000000000000000000, 0x40000000000000000000000000802004429da030004000000000000000000000000000) ∧
ClosedState 279 (0x20400301080400000000000000000000000000, 0x40000000000000000000000000002004429da030004080000000000000000000000000))))) :=
⟨⟨⟨⟨(b 111
(b 91
(b 175
(b 117
(b 113
(k 0x6721c45092542224f3aa847f214d5)
(k 0x15253888c6d734750952a520ad9f4db219275f45d3ea597c3384a54e9895275295152d9d21d81292cab4a12d92aa73d9264fbbc57cc952c132d9265494a798308fa8ba7e4313cf31e66b2553f23))
(b 166
(k 0x17a5690a338b65f06496c8522cce0a1bda2ce929cb3ab6459b67496cf6ef0fa348ba4288e9a4b13891e1c53f23d42bf)
(b 180
(k 0x3d9d4ca3592aa90f6799ea8d8ceb5246318f6ad0ce4f8f67992a4ca02529de8503dc25de5f833b251baf9be91a2e5b16a56a7e8d89f46de66fa4c1d523799dea1)
(k 0x13e7b07bbda2ef542c9ea1671bcc4453e7aafc28b2356a526a9c6778f33d4e352cf93bd265f83da03273cd3f45c79afd0d46d4b3bd4339))))
(b 157
(b 183
(b 123
(k 0x254ad222a51ca9e91a848ea6915a9ebb4fd15956a140fe3dd646d1f47588821a2c69095348da7b07d3d8ea4396e7aa1)
(b 179
(k 0x1ab4588a2e2ca4c0eb3d88a84f93ec365f2859597e854e355953d6135622c506b469f21639eddd5f4553f889fb1d)
(k 0x394f77b56d8b02b63e8580a228496c03735ab4590eede489524fb1496a3ab68698aa62a09b22d53d7a9220c2933b485285c70b)))
(b 179
(k 0x12715474e93ece34d43161688a0a315fa749162877759d5f8ea1c508fd42ce382a2e59c8d1dc5de8274cf63ad10b5828b57e9628c92a152653649935491254b160c5a8ea8ca8622bf)
(k 0x4f92d4751542447d32e350c50bd50e5a850c85154c4285da8aa3e42a641ed418ea128aa22b53f5a30b)))
(b 183
(k 0xed22cd120c425da859fa7a9a222d4207f593f4f949cfcad92717)
(b 171
(k 0x1b67ea1c5f52ca7049bf4a7aca63170688fd06599421b85627886a58c73f)
(k 0x698e8b647bf4a144509141849597e9c64793f454fd8ec14b3a1a0d11fbf42b499f62d8ce5091e0cf09284df23ce307ec367e2db4419d5250afe0b1b)))))
(b 157
(b 100
(b 123
(k 0xfd8dc15473b4a1215214d5094ec84a3a349da4190a7ec8c889fa8ea1233a428a9670b)
(k 0x20a91c1c2d91e4f8fb3f485223051154f4bf1d33c6c0e342a64ce13c7b27e470b04e5c699184fd1f616458fd4e4254b642916b9c74d928636998fe87))
(k 0xdd2385ab51308ac44fd2d9168ea0a4a93258c6cb34ec56a0a349dad10ce83a1291ab620b110cf1d284d98d847c4e9312e16141a1a7ea9a76afc7423b098f90b2345c1ee3a5093f0b46da2b5))
(b 171
k0
(b 175
(b 85
(k 0x2a51b27cad8ea766716a54c1493284415aa1de98c74f642888bbc34856be4f66a91a50c74fb0ca26f092b52917cf66a90a8dc1552a7)
(k 0x50bd63b3b2f4416766286eadaa49329429905214f604b77a84852fc236125fc141d612a58b65fb1552a7))
(b 85
(k 0xdc1fb5b5693e42a0a19284c150148d52d1284670373b51d17d4e4c9228297e5681a63aa9689425ec1c29dfa2f41f5fa7182f99c6584aa4a1829271b)
(k 0x3f50948d260a6a15a9324282fca705405091a4a154b442fd052d54e8e94307))))))
(b 119
(b 91
(b 187
(b 102
(b 61
(k 0xd28f61c871f54b1fadf4a41b36fcdb0e94c2ca757c3f63e82a8e949be51d3155d4f85b448aa1689a028687ec554b565137c9594c4f9515f723)
(b 68
(b 73
(k 0xb54050b3ed05057e2a8f79a0a94a16fd047c650b7d882c7df2df)
(b 65
(k 0x4151521cfd23d5f52c3708abcdfa88a52539be82b447e96a949be85847dfdf63448f7990723)
(k 0x20a9b19c0a94385dbe3398a2c90c373cc2b24611ef342d2937d174146e2c845e2a6ac8d0b4a48337d050597e92a949be8ea0ad1218ce7b)))
(k 0x1f4e63191e588da418b3052655f48c1ed367e8fa6886e4386f9fa1723c9b2d50520cc633a140fb30c8d151fa7b2190e00a7d399063394ec5)))
(b 106
(k 0x10d07e9ec4f9f4d2428fb4050723414770fa418ee859cc20311349f28291f3a49508fbe4e938952174674a8e914515515253e4b2829a42d88645906829d285022e5a65474f38ba0a80a1a749ddfad1)
(k 0xd5809f7231053aa6cf31c63e9fa7319c414fa4a94abd31c254731a52948c5b215f638c6948cd52160222b297c89b3560a28b514a4f91068510b71a52afa9677415fab1)))
(b 175
(b 117
(k 0xf51aa4f8a53ccfb1d52371a122f6adbbd4b48e5286a16a92620ef37ced0b26e2a15f2dbbd4e2530b57c1a62a6b27c309ecd5252c59be46ad)
(b 166
(k 0x1d4d2e321677ad4852f47191e9fa6a85a5284a3aab96b4ed1d42d1755d5b4d90a16cb511f150fddead)
(k 0x42dea7c9dead091bd4d2539de2d97a42c85a3e79c8c994548aa46479c68b9327994e339a53f56c74b1)))
(b 171
(b 157
(b 123
(k 0x1c56b1d1da2d5232163a54a4a96a62829590b548e5a9caaf1d52cb6ad)
(k 0xa6bb52d16d314251d4544c58a8ea2a873644fe3a62a5a98a2a6c9cc2468a9bd5a7e8fa4756a58bd41a51d366467ea2a98962e3))
(k 0x1050854fc3f45c5b5697a6881a23f4d8fb3f45e0b1f1dcc5))
(k 0x4753f45c8523a0a97ea024788f2d90b1d45c9297aed8f98a1a25ac54ed214349da22ed53ed0a849ca8aab47197a1f717355094555ac57996323))))
(b 97
(b 171
(k 0x4042464ac4dea5997a06fa19aaad2d4b3799071d3f43788aa5a8eab5e654a023ca1a41b144955aed0ad4d98789a9e799ea419fa8696a0a956937293d50d38e8705)
(b 166
(k 0x15b47d174748b93616b7b9ba131304da9d3789cecf350c87)
(k 0x1153f4858f8e75cc434de43b1539214a791a2ead2cd131070f33f5cf1d4ec53a2284bb55a58a260165cf3756c8c53c4d8ad510d45dce24633a771f4cc4dde6a19060d2f948cf35cd098fb9e3ab5)))
(b 157
(b 106
(k 0x488ee3fb455f52d23077475227a9fa2a51f255a284a2c0fa85859ce3f8d64588e338ee9f)
(k 0xc2e58e98a5ea0a42ab48b31c9f0873ed0b2155a628f20456565b47ab50b7291600ae691ccb6ad12e5616f16d5a9b8a671cad07338fe8f22daaa910b3b8fe7d95242cd12760ab3))
(b 175
(k 0x4253353a2e3ab523c9b1fcb12f414eb57ca1a838e64795a8093e4d8fe85cacb331423cfb33854a2c27dbe2b48b23cb33ecce6288e739dab67793627e9f26cc585828adf9ba12b526d4f05)
(b 171
k0
(b 181
(k 0x4149b5493f2b29420b2b39d06b5073dce5691841552df20d7a1f46723a418fae74253b41448c7119d073490748d17428fa84a0aa70851c5f210aa716ca9194957e8fa848a71f4674260ad15a9da8b)
(k 0x354fd41d05079738ce418eefb0d183a0a7daf4e51fa94a4688a76828164697e8e3473ee2e20a833e83bbf4fb41c3892a3bc35236f842b2d0509e429ca3b8b698bf5a2b5)))))))
(b 123
(b 106
(b 157
(b 95
(b 91
(k 0xa188a0a428d71b51d1f0834762280a2a738c19dd05215fb2b4243d9069e81968241c45423590b2307b8e84f4e66f5093d428d70b)
(k 0x4744768e732a4850f684c1473a0a39891c448b424735090b1f10947d430b))
(k 0x12a7f39c42e86958ce0b1c463ea13facc57e220952163a509ce6fa1a968d9594f4832b446a7aac9c442cfd1f86f1c5094f63a692168522a8091d1bc9542c7f88a864697))
(b 91
(b 187
(k 0x11d34a7d4308ec54d32311191a164cd238ea823bc04ef052a84fe4440e47550c753f050b1a5e739a646428748b31147e668d8592343f1847324a749163892a690b3c5c86829d2774fa96fd)
(k 0x1110fdfb233e50150d171fa91a1685109919d273a8420e3611d59c24fd45c8b20c5b99c1467))
(b 181
(k 0x29c6f027a854a5e8df074cc12b42be4a173a428294a9f11d2f602599ce869ea4282e69f34cadfa266a1849332953b13b29c25212f52f50e0a7f)
(k 0xf91053d83e88ef9405ce9f2f429d4a42a966f8a29797b07))))
(b 112
(b 91
(k 0x52a161fc74693f48e856a3afd24e2a768f385cac2962a4551d349ea7c856ce4a5056c762a95bf5271f0a984a3a26711959e6858294b68f12754a3b3342dfb05)
(k 0xf341aa4b308f9fd5283bf4a5025526829fe3e56b7d0b))
(b 98
k0
(b 113
(b 91
(k 0x23e570509337dfa79832a573350c6782aa4ed1dc852228ba124350191a96a1a364cc4f4ea5663a94a2254c14ed48e567391f60c475ca80c8d1b41543425e6a1)
(k 0x2137729aa51b3350e0a9191650c7c285668488cc250517c7f5490af3))
(k 0x4acf3)))))
(b 147
(b 117
(b 91
(b 175
(k 0xad94a36f911d425292f5eb0b4cc9488cc8d2926d5a7793a5e97e23af54aa124054b15)
(k 0x48cbf1fc3f5de8697e88a1680a7ca32f446d3e859193ec5fc251d4046f42e669d8a2c44bd2941f62271a129a9aaa942cf511537abe2bee523b153590b454fa9d94284ab646f3))
(k 0x9f09117d5a5293a3f95207ea0d0b72aa53ef329c15b01445152663fbcd4349d1b1337993e94bf5aa7aa120fe79c8d1b50dca27d4344e16a3))
(b 112
(b 89
(k 0x3f417321e36fd42d0144d467cb54f520cb5084be63e799aa899fc35622858165e71b7ea0284a264647d3f4b57a899bcd1d4ac0df1d799fa7c87e95a0323236809ea77c4d5a97)
(k 0x22c87115445f280a328584195a3aa3dfa971fc8f837c8d0b1a4468fe2b89e2f8ce37b7cb55197e59879cccf52fcef2367ac4c237155151179a2695a0242cdf7ac8c2d6367a837a1cb5569a52f1d))
(b 113
(b 91
(b 175
(k 0x7d5a9a4f3405093d45b24c0d29b5a9ea549ab1d23a88a1277a1a809bea1)
(b 157
(k 0x12b02562f1588a327ea136335484d0c95a3a4a9f66a9154f4515aa7da2a9fa9f1146d4242c8c153157ea2e849092863b33)
(k 0x2d636fd404106f9949c650a032319c4a4953f459215621198dbed428f1aa80a1a1253b92ab57ea2e9f)))
(k 0x3ec4f0fd4288e9f19c86a3c770e611d2856324d6a6f19d5b23adf2a53e958b653c4d4308aa851d548de5998e6a95a1cb113ed1e3b96a142418ceb50a988a2650a2e99b953ef3))
(b 118
(b 96
(k 0x1fdf71f28d3704596a538ff2b6aa17013bd0941c4f6169c856b5491c2e02869de83c4c25dea88a02719163b91947d092d4e54053ef3)
(b 187
(k 0x3ec6913d331fd1345a9c40646799f6439de9989e7e8fe2d4ad13cfd1fd0a3ba5c459fa79880a2d0b434b1428ee1170d29b01202889e6419de85a1a07d45d35297e9a4775aa7cb3)
(k 0x4de0eb525c4b880a7ca751cf320cfb37c48dfa79a0289a5d5a13e4cbe4973d453627014f41653e7e996a3c356a85)))
(b 106
(b 95
(k 0x3f63695a1a39a0f3723a49a6e7a8fd3994295c7cef14d7c9421a4f98ea0e95c4c455f2849fa173259a44ce12859cc772163af3)
(k 0x2a44f231ed071138fa2e859fa84a6683a8c86850c351541e3e77a5611f8ea9c93899fcf3))
(k 0x9329c394a13f8e6798eeb3))))))
(k 0x4360a5fb2cfb31ca12cc5998e1c6fb2cd094748ea0a6390ad55f9431f10d4ad293ed6a0fb77ad513294891dea1424ed2b58e2fa2c27a7b2ce0a2858e8e9daa3))))),
(b 204
(b 146
(b 160
(k 0x9598aeb0a36295e59a56639e25fa0f173342ed6609f62c55274bbdc2255e15f0763952959ee2bd9a12e5495e36913154358ae7)
(b 165
(k 0x4dc0a591dc55e66a6e1f6af3c4d795a1f0d4b4f50628cea975a6e459ee6b852aec9f48452b5cb36682558a90a241f6bf7597685966a9184d72955f19)
(k 0x15ec5454b343d0d3d50b0972bc90a1a4555ef347d253ed198588aabdeed341c18f0b3de2a20ef742e321af0b50d373ad2b3361af1)))
(b 158
(b 175
(b 159
(k 0x38b1cbb454b54648cc2c25e9e8c99a589022bda65cb1452576ac9ba8b9c2247515253746e1a3ad019c862d5cc74e55146cfb4ecd3334b930e3295)
(b 171
(b 111
(k 0x27267334ff0939c8ce4094e5997291062a7ca13c4b325646499fe970ff599ae6280dc4b2cb14934a9727f1a68ca8a3f87f409d21d2814a972af)
(k 0x8509b509fe7892a59b1cbf03da54a74b97f4f902c533427e1a66b5cb913f3153e409665fa1a2e99a5c88bc6501435214fd272e5a6af))
(k 0xc510a5787f629febb23c9f2e50f08b19d596384aad485315214653f5d97266986d701852ec54a9e24795e2bd5308b93d8c22d4eac92e5adfc10a6d7895ea592f395d84e52e57a54b32e5af17)))
(b 171
(b 125
(k 0xc54baecf728c2ecc7214b528e42315192552eeb042c85d65d96af31fe4fc9517d2f1228c92ab38688c92ae145d3f484f3449f6af)
(k 0x579fe951765189f79a325f8a366bc4812327b9ae519fe074b3662952d5032fd1957acc334af869fe61a32b9))
(b 159
(k 0x3350334cb91fea9886aeccd4aa82b3)
(k 0x21a7c9db232e51b3c422e1a09786b8486abcb9699e2ff097bcdf26b92f564f978a3212ec52048b2e4f175c5cad9ae0af8ca24b343d2349422d7721455fe9b9e303))))
(b 142
(b 160
(b 147
(k 0x2bcc74b541524c5454cd2e42bd165f889629664c9266697339)
(k 0x29cc74e4cd2e44be369c84bce4c552626bb11f44cb997a06ff2b296a02a4885544c733480d05492b2a8b14b98991212b38c4d0d47e72f7))
(b 164
(b 175
(b 90
(k 0x5a58aeb3fccd2ec37d5e5dae425719506068ba5ad718da4a1ab497a66ab2629721bc8b37e32f7)
(k 0x46576d709ca84f75d97a739ae8caccc50e7639568c9ee628f72ad195da0e9f25e6290a25d5b14cbd9ca0e8cb4c21739465765ea566b9267baa4589a653822cdb3946448a9576b9))
(k 0x57c2c25caf5998a4dcff5d9d666c9c86a1683a3e5da2e246cd4ad1f3fcfb3ae76b90ff86a3e0875ebaca70979be9e95abe168ca2ed31319790d95a4e9ba2e8a82ee76cd4ac4aa5e699727dbae3303))
(b 172
(b 165
(k 0x95bec952955ed322ca3334429ae499ee979da5984cabc7f3dc9f52b1c35cff598256a37f3dcb5899da1324aabccd28d4abb)
(k 0x2ec4e5fe27ec721662aec52d455d98e4ca55ef134c50702b28597ce5fe22693ce52b464fb41d3185a2ed3))
(k 0x11742cb30bd4ac0cb92b6a782bdcf2744df683815ebd69c2ce749dfe0ff50512950d34481aa258a839ae49aaa2b6255cc660715))))
(b 134
(b 147
k0
(b 160
(k 0x21abb02be269741c893b576959732f12b8c9726698a7fc0c899d62cd133ad7717025a5595a551959897149599fea5a5519224835d9a6033a255e2249f4bc4d8af7)
(k 0x3dd412553140d2b31440d5225ca97b93e509f65798b19484ff07fce61a5c852bfd31254bd819667bbb515)))
(b 178
(b 148
k0
(b 171
k0
(b 160
(b 110
(k 0x1226323c2bcc266946154611b52258889aeceb19ae73eca70cc04979ce8b976629eea9)
(k 0x5959bdd2f1ee990af59c049b9166689fd45391755e62a2425d9a4f98a1129f2655ee712a7b92642912132e79c8ea0617bc042ed0a5794e89316a313))
(b 110
(k 0x4852f090cecbd759e26695e6b866bc65653c0c44d7653c5cff089a7e568b916579be83bdc41dfe19b2341d4657a26e7)
(k 0x27c25e9f98a27032cd173dc3152b35e0678a5e939fe184d349c25e56f112ba8c4dee95)))))
(k 0x1fe4296674c2c628da5a9661fc0ff135792e66946959fe76acceb09f19c97759315794e89b4e168bc0414a8b7f9d61135a96531204af2960303))))))
(b 192
(b 146
(b 155
(k 0x1171325cb307f79845c362692a3275889bbd2e27ca51b4a12cd46bb04bcacb386a327b8cd28cb325e0ac3)
(b 165
(k 0x10d20e95a1acd3a4435ae11b25a2d53214955dc4c59a2642cd786a0a909193a50522d1295abc45a426282cb1cc586986eb)
(k 0x3dc164f7639d68ca0e6697e61a1a0af79c2d1b30d0d35d661d2f7334c34ac4c2bcf344c972652d4acfb464c328ca74161677913224c530deed3)))
(b 166
(b 155
(b 98
(k 0x2c4d3525390bb36972bd0bbbaba44ad13335de7b92e3fa168ca62c32252d)
(b 178
(k 0x112b31b45d834d1a452145d5eaa5592e41d50b519eec3)
(k 0x3bd0b2152b4bc29e7554962449871321a89a0e519a65c9620efa8e74893a444f3ac334cb13ad64b315283946699de4fcef34e1a17a89aa65b39)))
(b 100
(b 74
(k 0x15ed321d034ec4be1683aec9f25c1f51793a06d708ad257aacbdc464964b8fe6b829cf68b2149f25d7713)
(k 0x1b53b49d2b0ba2a9d29c972468872ed073dc225771335c8b192167f9d27b87d6b843bfd071ecbb538a727cbb35e2685))
(b 110
(k 0x1157fa275941c85d24f717e53ce531077a2dae3fd131fd4e42b0cdf)
(b 125
(k 0x10b6fd256d0ff9c89744cff4acea7b836aed4b0d1167f9eec3)
(k 0x44cea44bfcc3464f74b4216cd52a32112b13bcbf30c4592ebb06191459aca628cb1e269f085a263261a626b9ee2b2639146d30d4ab3)))))
(b 158
(b 178
(k 0x335770b2e53b029d5e61c2cf7455120ffaca9e51c2d1b86b4c12a893dd5e8d9862f4c5264c37f9af030a1c3d7a5f9167b9720f74ac34a3669d6f1)
(b 90
(k 0x8bc2cb3579ae22aff3cd1f5d9d6893c435e167b9d67d9fe81b0c579e28b9eea78af3de0675ba41ef1546da6989724b94e28ccd0b951af4eb789ff0d)
(b 82
(k 0x2b2ff0436d26d5d97e66bc42be167b9e27584bc2d868b89ccbc3dcdabd3ec2bd7a4b9e253d661ad30c35e9feb9)
(k 0x21a7fdb43fae4eb043692bb2fccd7881eebd85db5174c42f672629ee3dcc529eb30d69878af57275))))
(b 142
(b 172
(k 0x989af0b0226599ca8adf6992a5cbfc4f9765c916638a5aca726fbdc7d892226b1b4aa26d8b23a889a62592e5592c52a42ceb3fe322bcc72e54b03)
(k 0xbb2a43ed2a1132bd2b033bcf3524ff4e5125c82557703525391138c92aff3bcf354c54f7))
(k 0x1498685dacd133b4c54aba539484c7085abd317d828e1f03282f72bcc53eced749ff19)))))
(b 84
(b 160
(k 0x42a2ea752d3925c72a2e6198a63a02eb25677bc433493315ca8090a619c2e711338672828bb30d0f41515315ca12ef1454db1e29599a6e98a73a2a2cdb676d7632f7)
(b 90
(k 0x1eebb8b9cf4538479a068c9e26997a61c54c73b41671585a2e759ee0c575c5c386daf73c64af50a57ba2e062bde7f132cd173cdea1256bc0d2b39caf1cf1716d91bddc301)
(b 146
(k 0x45c5b5e32534d21574227033a4f1369ee629a71522690a06959133ed0b8c83dde28bc4cb33ce0b45)
(k 0x44c4534d2104fc06267898606d92db4eb515a6f53b4db22618e5dc4d3e1de9f2ede305059cc6020deb33c4c331c8b829a6909b6a5103708aec4e0a7882edee453c5d23acf725ca74ace73c60319))))
(b 164
(b 178
(b 110
(k 0x95bc445d766bc4caf14b4ecbd186064794e9594278bac959be8abdc23d9a1855e428fe1eecd1f2af44ce2e7)
(k 0x5298f313dce73c422e0669a564ecc734dee73845ecb81789b445cc7596265199a579d6f92263087bb1c827898a5892261852986ca2ece295))
(b 166
(k 0x216b335d2b066bbd5986bc5173e4369f2959a68b972564f937cbd162b9a486faecf14ad17176b91bef9428bb374f72f4e12e52b45d4b13)
(b 142
(b 175
(k 0x1730b37cf70bf369026fa2b392842ed4269972539165e902a5081148e25e94269ad416d36aed2d389625098e7ca142cb233882eed2716f96a0e2f731c4d2f4186b240ae45295)
(k 0x4c4953355e5cc2d2b45d373ccf9066be5664597a5cbdc254b998a4e95a5a5898e4f89cc35f2e70af566165c8bb3ecbd819eeeb))
(b 158
(b 106
(k 0x69c35373e4f315e205555f56504b6b95e7124412cdaa15d9f313)
(k 0x1950eb5ca267ca2f491665ea261d70b3dd1345c61a48434e2f73c4d736a544be1a8ba42819f20b49c4dabb3ad492e438a54b13e62685))
(k 0x2571334c44d42819b42d53989a4e81a04f9)))))
(b 172
(b 96
(k 0x12552a0a5ac0c9ca0a529eed3464b905da95c227ca5589a64e8b53850531e725cc4c44cf55d852a7d8e699465f9725aa32f1)
(b 72
(b 134
(k 0x8bafc89a0685aec89bc4a5166254972d6267da065c94a4397a69bdce7)
(k 0x1ef69464e7135890f54aa0a6396a9d1595d9ea7086fc142eed263bdcef256267387ba26e725ca72eceb7c85dbdcf545cdf465e339))
(b 48
(b 160
(k 0x61b12955248546539)
(k 0x59c2c52415ee61b4cd739c4f90a1eb39414da52a6216b3938505274db37d0216a6dbdd393852b13464759c25298e90b2a8296a8cc0c30e2666a629c8da4294a638b1524854e60a73a32f1))
(b 36
(k 0xf10819cd65813d49cae4db2d5313e44c5ea899e27ca729504d4ea925a94a90a321d6ed3c4b9081899f2619726997af739db68284a9bf133bcf14145e9f27884aaecc73e62673bde7395)
(k 0x58a14f1254d34c4f9)))))
(b 148
(k 0x10b5eabc9f4c4bb35c485ca8ca0a1eec72d51937cef4f86bc5cf73cd2b4652b1302edef1331e2e1de6ec4e0a669e6f12268a9ca44e0a959e27582ee7f134acaf314958c9db03)
(b 116
(k 0x8c829e26eb27cbb25db673a72f9089d264a7b90a769f29cbd481a2678a327290a394a5455ef05)
(b 92
(k 0x113799c29898e81a3315206ed1e26692a1ef255d98a81bd43c4eb499ce09b197b86fc4d1743cc52756d36eca96913484a496a226e73acaf40dcb2d4645788b4858e6698a7a93a22ebb6dd74e2f9)
(k 0x315eebeb948597681889aee626297b054843850a6698e226819ce8b9c5caf9)))))))))⟩,
⟨(b 111
(b 100
(b 180
(b 85
(b 163
(k 0x34b266f6b49d8f14c90d4d2f25f0703fb5afe91a9697a9e7b)
(k 0x51cbe9ba3e93907435091a69667296919da1d4953f4d2829429727e80a12a59fa79a3e97aa6870d23aa1a829fa3f47579a964288d1d46952e0ed1))
(b 67
(k 0xb675224d51348510a8f1a495127468b63497e7f1fe428d25f8ca9ba0c489ca3aa12449aa7e90a6ca1c3ce7e83a4e9b83166f9337dfe7b)
(b 91
(k 0x7b0758492a47dfa439b2bd0d23dba4a115a3a8f67e9aa16aff2fccb051ca8ca2a4c96a2557e7e9d2f3)
(b 79
(k 0xa121d094149b9e64a97ad13a50d52cfd41c50e6e29af691aa683a3eff)
(k 0x68a3c415fe6890a83044b15fe7b074bfcd1528ea1d33717c573d91ea587eaf4ff1ed0b1678da1705085d3d4391a3e9bbcd0e5b)))))
(b 166
(b 162
(k 0x97bfd0742c25e5eaca1294c6c1f65a8a9c727)
(k 0x25cad354439a29aa6e89a16113484ce854547507b1fe6e4592eb39e65fc64a59d8d121c8b5547dafd372268dba652e311b6f97e10f1b9f871d84b18aa1709))
(b 117
(k 0x899f6e30809f6470b46d294341627d234972287d464ea26290a2a7d529cb0914f3cd2e978a7c8d4b85a7e33a6e2f49f23c79a5e36fd)
(k 0x45ced39435c7073ecff10ea3c04112d93390b3fd4b48d0714b1b9cbf4203356f843c050d41dc61f61625d4784a846888fa4297c050752dc69a929859fe28a949d5591f52f42e12ed))))
(b 106
(b 180
(b 91
(k 0x757f98c23e15d1cc627906359262466898c831fcfc770699397e7f8ee4a8ca67167b1a16a587e97834c24fd53d01918ee24e8b20a74d9d7b48dfe899ec68880a148d1643f91992afa36508eef3)
(b 163
(k 0x2a693244770bd838ce9b9fc326f6a9a2c829d23fa9607f5f5ae6e9da4609f6b52d4f4bd0748d167b)
(k 0x2641ec6742a0e84ced0510a33c6c9307b13e4633c2c86a768d9e6859dc1dd4a4595a4a90a4897a122ad0ce952948d1fc8b12a8513c49cfe45a0e79a84f6d1)))
(k 0x21a7b24c5061a89c8d15355294141b27b9892694ab24a9e66a8ee82c2c17a9311b86a46973549fa293947c7741d1b988971ec934abf41e7234b8389fc8b25d4225cff4350b354a11a60b09))
(b 91
(b 96
(b 180
(k 0x3ac164ed14250b44cf3264e908b3da0a799d287101414f3428eabf045994f64a8ea2a98aff)
(k 0xdf1f48510142d0a72a1242d093154a5f9fe3acc44be0a6da164c916799d25f98a5917e6fa5e71a1637dfe7987491701424f342cc53fe466d10151cc5919f6799fe95))
(b 102
(b 180
(k 0x1fe7ea476d0696daf49149513414f30ff426da489da928697992689a64849e6213493f4d13fc7282891bcd133fd05bc891c24ff416be611a2212ed918be4c9e64694f7f893c8d3b3fd0e8b)
(k 0x80c8d0b08945bf4ff212368239ed1689898985e693123809f69285ec8e167fa52ed0ff86a1271a1705036bf6369da268582626b30914849b4309650d9192ac5))
(b 98
(b 117
(k 0x1fb1b0dd0b0fd3e9d2ff0453c8da4aa3a2c81eeb25923c7d1acfd254c323)
(k 0x859ec919fe7e9d212384abe61345e71d1273da36a591e770e380a0a415317e8d53a4fd8ea143f5a242d233fc7d3d9d211d2c8db23799be93))
(k 0x109079aab232550a12b0d555fa6a9fe84822c24851660ab14e4ed314bd))))
(k 0x3fd26fd2544a91e4588fc2c8b3fd2643a0a1fedb1263d91e612442967b7f8ea46a2e3aad2641f431164ad498425fe8324c8f6292a1fc91a2a6d9be6ca968596ce93fe3aa5))))
(b 112
(b 180
(b 91
(b 162
(b 187
(k 0x9b29437254ad21cbf52c52a3c1d56a56b445be5f23)
(k 0x2c7275ec6551d2f034c54e98fdad4b0ca2da9e62857cc2654560a49a4b1b0d2419264a912569323285f53d1b62bfc4694628c8d34a96939fe29eff5ed4b62853e2b093652723))
(b 166
(k 0x116ad2fcdf0d1569aa2c92632936b536ce9)
(b 168
(k 0x464ad195152740b2614551f264b6a50ac894e2568ce2b526b5)
(k 0x5ad342f3234555a4abd4283154a9aa5695f2b52b1594aa96465f86524d6b0115a2b4b55652b194a934875294b5499aa14ae91946b535152fd8aff))))
(b 123
(k 0x202953f51505b49a946f414455267e8c2829e67f936ad0279c5052348b4d906b5)
(b 83
(k 0x82d563685a7638a8c4257e1eab495037a8d5a4e9aa3292a52926ff0fd1d55a449b25292aa9)
(k 0xa913b5692a418be858529fa832b4952d5fea3045cecae9b14b28e3e5289e013e46fdaaa8d438d9074ad0508d295fa4ac6d528f))))
(b 162
(b 166
(k 0x93902975149b15547a32e92b55911e8c85c63727969a25152f8aa12a9)
(b 117
(k 0x46cb54554aeeb694b1b324ff0809ec8a48d59184ff52a8a0b3194b5254550b518406468dd3c8dcad6114d2ca8a3ac655297)
(k 0x56b44c911f9aa4a8aac6b6a8a9b13554ab274a3292a0240a8a9705193ca98da4e152d543a1237a167f8fe4ac8d2b5a24ac1a55aa91c43a96a91a123884ae36b5454db3e912569652e93)))
(b 168
(k 0x12ea52d50b0d546546ed1942c68a3ca329e94aac8d24551954c1423d520aca94fa8cc8d154b97ec5)
(k 0x9a95b05365153d49541c052c558a976c9a214a6fa5cd18090f233b42029328d05569aa62840656769ea82ab45aa0a7692a8cb5480b652f0b))))
(b 106
(b 91
(b 180
(b 123
(b 96
(k 0x4ec2501256acaceff04ed9d333d8ea85c14566029c8eef3)
(k 0x75164ad0e97f9e648a4a1c4ad82a140f759424b207b2285c2f0a49b1041c9e6592a55a1e6c94249d3a49ca1279a035912b97c14e23a51542d013ccf552d2a690e24ca124a9e677))
(k 0x15b05082bfd5f56884916ff418d66912b799dc338ff1fe829e6d54186920ce20e942964f34a8f3425050e9b3bfd42bf))
(b 168
(k 0x54a857134477152689428da16498ef05)
(b 162
(k 0xa2c54e91592c9a294a8b0d36501095c2da279a02159515064ac35d26ca1442d1b9c8afb254b26e567f9dc20d022ca4c1c4a53261a5f90305)
(k 0x94c350544cd9454153055692a798ee499b2344f3415430b))))
(b 119
(b 180
(k 0x41d0539cec170959ce0e770dc4742c276674a50920cd20f683255fea33443390a389063586e4ec591c4957f886a54ee10aa921a7110a869fe54a55a28b)
(k 0x12927cf54040cb969ce0b0b03892a8586a2a4f927454ee8594642cff3460afd0a37fa1709))
(b 123
(k 0x7110c04382d9d378e87385a460a145a4e82c751f48d0b5287347c08677838f71d2a467416129b)
(k 0x1430141616277052844746d0b8e9b31324695aaa5f9be3ba0e4750b2a4a31dd274ae0a0ef2d4a5274951f474bf48dfad50ee8297e508a914334a1a54c74a18d9269189b2847751d058598f09))))
(b 113
(b 91
(b 96
(k 0xff405194148ca468a9f694a1ae344c1525d19632728793fce51633c8b254c64eb0913f89832a76128a9da2269580a5646cdf8284ee2719394ed255e60cb3b2b32b48dff1d)
(k 0x8311ed51647124c8508f71a542566d1d5c64d81fefd4a4b2c54750926d0537cd132894a0b091e682bf5133e92b314fd3ccfb4550144d2aa9))
(b 100
(k 0x14262c4c5f3f423a698d9da5098b0907eb072b4ed233b5f6106451d4fd1422fc74e584a1c8281a8ea83474ad0ea82bf6124292ad1)
(k 0x272fd2850d485090239b542339fa9f2c48e89d99d1347446e0ad51b51e7f91d414ad3ed0d439a21cc3a8c23289e8f434ff07f8d542349da8739423a733fd0d50a0ad184a747f)))
(b 104
(b 119
(k 0x970774d9167e8d9136acbf4455fa79a02859dc854bcaca34244250b1cc6f26c5f19d464fa56488eec512e95a5e3b89b32e167f8cb25cff84884bfd0b4adfb05)
(b 91
(k 0xf33f4851e5133a437dd20e62c936793a5fa56cac464a53c9d2a1)
(k 0x84c1452d2b89833bf47ea8c91276363ba46c504e90b29829423b9fa0ce52bf53b48ca142435526509e684a270b63832e370956d2b0a984bf523187219460874f274f32a4a391c2d8a9f)))
(b 102
(b 87
k0
(b 85
k0
(b 119
(b 91
(b 180
(k 0x1a2f344c4edfe859a27995f3fcd1414a530c544ea12799a29fa64425e693a563cda2a5a5efd)
(k 0x5b50b565134653b4a4ff068cadfa6fa0289a1509109989beed085cc4e67fa5286a7e4fd2b4c52f7eb1449d0b4adbe969fa07596b7d194555305))
(b 97
(k 0x62c250526c5f1f4fd13b82a3a8718a13bb699c9d4147e9964e8c2318e8faff105658fa20b134a4fd1f5314551d47ce60d247165151f53620b5b275fe21449d3b829dacb3f5154c50f0b)
(k 0x43cec43082aa67605346aa6162f9cc83314869529592263a6c5b)))
(b 123
k0
(b 117
(b 91
(b 162
(k 0x1648d2a51d2548ca4aa7a6282a3a2bf1979879c26466108918692ff)
(k 0x89c251d43501414ff0afb8e2626d1b4ee127d9097fc54359fe80a767d83dc648d1d6123cd13405254c4fa2031303490e93093ec52e1684bccdf23))
(k 0xcf0b2751b3f52b11aa9084ae69197e36a3))
(k 0x1f5129326d2b3b50907338e26519da33885bb6129f0ac9a4ce2470189a1a849da119849bd153f5e697))))))
(b 91
(b 148
(k 0x4ecfb17d354850d4749789797d3b1ae3a508fa9092a82a2aff3cc51a02309da7da2a8689cc75ff23)
(k 0x8cb8c8c9b2849cb230f38aa528287fc54f344d05849f47f8650dd2323c5f1ccf24d8fa185594749b5160a46caaa63234ade6fd))
(k 0xff1f50b26c22b094ae767e817e127e99e363cd353549b85a7c4ae328aa1a829f6a5864de72b27d09338611f513434f33ed23073829466a9e63552b53d4b4dd4733bf6368f)))))))),
(b 121
(b 179
(b 84
(k 0x23c8708512d3e2db7c772624a9424795a52841a7d0adb24c20e634f8ae628b6358ee438ce6109f12d1341c8e52cce3b91e8b)
(b 98
(k 0x7128c2d63a7ea4c951093ca1a5ba0c214b58e9fa8f07984a2a869fa87)
(b 70
(k 0xfd0798495a425fa989f34d0a1718e258cf427cb2329fa0c309569431d04298d5a4190eb7)
(k 0xe304b5ac74573dcdf2dc28d1a41962498c23f4f2194ad164934288d069428f29f2dcb12848ea1a8f19c50a1c870908b9e9263c96e43886fb))))
(b 171
(b 134
(k 0x1e4e34a49340c954c4ad0928482153f09b695aa6868ced319ea240b285849265295a294b54c51f5092b1d030a7da23ca464384a6074b4752b0d)
(b 106
(k 0x4347aa2a5054b86a842cda2fd0d1a5a7a3ee1a77b8c4fd1f25a963454a42c74405424693e1e52709)
(k 0x2130144cfb4ed1d0a52c85663b0344d31484fb4a47dc264661173a6a1a68886c25235252f494fb9388d4344254a8692a794a421d66228c284a2662fd)))
(b 123
(b 167
(k 0x8b20ce29f044a7e1247d66a5a5e20c8747d4a3de2c2ce3e672628ca1a8a9fa2448519c8f21e3b43)
(b 183
(k 0x10314b8e88ea94b34ee3e90c04f73d4853e42963a9f9fb0d04fa167e3da6247a1a2e830cfd264bc2c90a44c74b720d4b09)
(k 0x52a031d4ec8f3bd0d3d414e761f91e49c252702b12d3e438d60b743478fe1fc0c7b10d3d850cf7273e50d4cd03255b616652c74792dd017ebdcf3)))
(b 175
(k 0x4dcdf52cf711daf9c684a6e11d45a127ba4c7b3ee9677)
(k 0x137b3a8691d2c36e0a8ca3a2948b2d485184772de133b3f447e821b8e22f92a0db9b95c95475439d96e7e9de0a1a5ca4a54ecb7262fd2065094a76a1a9dc2422d424290d52c750f07)))))
(b 97
(b 163
(b 98
(k 0x2b501455350ad308f24196b09093d46129c836ce230d660a9a889c062ae321a549b65b9223092a8a95b1d26e3ca068aa0afd)
(b 134
(k 0x1e5fa82a426d21a5092a5b882c765e8189590921436967b21a949425b9b20eaa123c931b4858ec4c284d25b8da16f293f4f2364691e50b09)
(b 89
(k 0x7105f459b4771e44366e3b94e2b65981a4e0dad937ca1485167b07ed6cc25a9be3c94e29c792d60623a511b517090595396e919be5a886a2cdf1b4592d63b13)
(b 179
(k 0x1fa8b37cd912ca14145b9172111d459ae5a9b2539bf1302cd6c833091e4282744dbe53871284b71d51709)
(b 152
(k 0x94a9cad28495144b30ea268e29492a3c96e8b)
(k 0x212e32dc953f43a90a5a9fa1227b4ac742b4954a459bf4d93085917d4e0d68d1fc83109415132c92a7b1e56a08ead5427b17c6d0718eacc4bd133ab644cc868fc25164b))))))
(b 175
(b 179
(k 0xe382a3e6ca0e7ccdd03115415c622af53e5058ea521c42f4ec59316124b29c4aa526c9be29d03414df7188d2145490b8914ec51e6125f22a3b94e639f28f8f25ba1aef)
(b 134
(k 0xa9538778690a8cc0c21469574d92dd1d4360709141255095a95a8abe4718ee5390b05)
(b 98
(k 0x429c482b8c952dc38e96afa3a5b92a79a0a779dc48dc66c95a4a8db0b122d7)
(b 89
(k 0x12b4b0dcb50c20f2a15a8da2fc2c1e6622a90a0e29516e85234bea7)
(b 197
(k 0x8493e8b2147f2545f101a5a126b9743096a4aab64587ca341845e99a429d9ed4e4ed5f48d173649542cf90e35aa33093cdae4b)
(k 0x23b050afd75c65bc05293bcf310b093144052aa09ae949de5b9e682853adc75848b1c8c2560684a0a77ad48b1169192ad7109468ad164692550d3da9c9751))))))
(b 179
(k 0x3f66e0b13c8f17c771422fa0b211052c8f25b9b28683ccc51d455057ea941b7059d8c5cf44f31627aa482c346731d1f22a91cee6e2f8e3184fd2149316c6d9be8f0ef429dc830df469264297e8709)
(b 171
(k 0x1052467ea970345421afd3c9de7acc53b0677ea3a93a4284a76829df1f212a7966b9bcca7)
(b 131
(k 0x10150c84a6245bcd0d3e4fd52d2705acfe127e94a2033b2966e1fa5da5c7c59a4a8fa029b9ea7c91f1748350c852961323)
(k 0x23b293ba6e8691699a3f4b1373e4ee5984554a769dcdb15ca781d6cf314a82a5279a3aa5a873b))))))
(b 85
(b 163
(b 106
(k 0x71c5627290a8a3e1b1d3e4778e271c24fd03b8cea1254ba468eab31093669286850c2486b8c713f495094c35c6fb999b6252a7134ef254fd699ea09a6d92a690b4551444924ca92463a7b)
(b 100
(b 77
(k 0x7e8ead904299e5281ab27ea24b7063228eaad284a48baaca52252417da2a76929699fa65)
(b 84
(k 0x1e5054f4652928ea0a90a2a5bd1b40e322140919c6594e4c0cb51a48f99cad29aa625454b425fa908752143f0ca67948e4524ca56a322b4671d50794beca1)
(k 0x3a90ae33bcb705d3290a5b9fa418319951f091b20ead921467848d37e96e51109569c67e884994ad3f4ce5f)))
(k 0x449ec673f4d917433a12405c63daac424f27192a20f095353b364f50f642a96838ce8dca512a7044e530d22501106ea19e9493509564d9998cf38d01434d97a8daa1)))
(b 175
(b 100
(k 0x17e5271a121134b4dd1b2fc5f8e99c338ea269424496e718654ed19259dc23a754490a083092b4ef08499529b0a6a5892cfb3da9c474a27195a065149c64b104ad3ecf623a751951246509214bed7)
(b 102
k0
(b 108
k0
(b 118
(k 0x1c4b50a719e529535c912cc9f0339461a3c8f61ee0236a8438cce499664a850b8d1737c329430953a24296655093e3d4fb2254ed9)
(k 0x2021ea84fb42438b6447443279b259c7c8e8863da1421333196824a9de6c84b1dd1b8e9c70d)))))
(b 181
(b 179
(k 0x152218da2f96efb0679b9a2a59de890694349e639125395aad96e62c4f1fa672dd5b2d55309)
(b 131
(k 0x292acc05052022251d2b4e32ce12869f22f8db513f413b328bea929ce3849fb3f071aa676a9a96fb)
(k 0x1099190f3b3ed5b05f54966448a5a254e2a50f07025994d92148f19d523896e5595a9f84b599b62f83a92d0941d12498dad1)))
(k 0x3dd5b0a984a3a7ba0b3b08eaa6128a9fa7db5c226465aa0e69b440cf3d3ed531b))))
(b 157
(b 106
(b 180
(k 0x1dd06a51eca144c69254244f64193e8d99c898963b9ae9b9ee28450a949568838a947b2cdfe7f)
(k 0x9f45646d942c44e7685a0a929eae30d992a027dbf420d52428f60a99d92d42588b12a513478ff4993f09))
(b 100
(k 0x212e348559404224ad84c644661271a3a48d0b3ecd110b8cc251329c5443a267da2e7b8439d4851dca138c9f84afc20da244868b4cff528f646df67b848da6d13dca2bfe12fd)
(k 0x1092cca52449528419d66bf0b3859f2fd)))
(b 163
(b 106
(b 67
(k 0x12e268f2349125443652849426c8a291bec1e52ab323a46922164e34a9fa7b)
(b 79
(b 77
(k 0x1478ea5e9dc1493a1a81a421c73342626014c4c962688e038ed9c1e505509223892a4244752a849271349cb24296c245c65090a7ba768391d424d94050d5553b41cb337)
(k 0xd90635292b07284932cc3c821adb8e9c65189a0a0caa11c54a8f))
(k 0x23aa9a0c18ce23c9268f2543f2168aa5290a0a50a262671349dc67e82cc151323d4b254858e8a723c6c8f293286127b)))
(b 100
(b 67
(b 162
(k 0x2a31d4d42528993a921136b69a0f09)
(b 186
(k 0x1ed1b2853d38c53db215f218544120dc650a3efb484194c2429061ed4e47943090ca538c21a90a418a5c75b689)
(k 0x11b52cfb284227198aab2d910d7da0a8d9134e62a98b8d2106d9ecea4291b5251989a431d1be53ab20f6a74150a194a72248537e3309)))
(b 79
(k 0x252ef424a5474d320cfd02590db6559068f089539fa3c8861f689a357ec50594dcc22188f224594a4ad285b620625d9c2ccdd4e7b)
(b 87
(k 0x14a22cdc8294a89a0634b7ced1e436a921131d3f60a568e34a626418f2db)
(k 0x1dca7052b15fa53a0d132b4a110382a0e3caa652a1c911a62b2a4a0a593f52930919475136f847452872067e83f94a24ad6d94203e8920a872854e7b))))
(b 67
(k 0x12ae34242fdc694a84d90f67d8594d52a41942212db41d1346cf940c4b44a9cfd)
(k 0x21a8329c91254892842627b53884c0cfd4c54a4a956791095394a449421faa54a4950c63da06a72ad27284f21c6a5284424f683a9c932fe267f))))
(b 175
(b 106
(b 168
(k 0x2969323ca71c4294a61a4573d9ae838cea1)
(k 0x85c34fb3bcf93dd010a5c0e1a7b9de3492312cef9483d92c531dc8f19d1f2a63aa12fc50a029488ea861ad90592a63a9e9b24cd0557cef3ee1a08f14a947b27e7dcc602e3))
(b 100
(k 0x13b0ad3a9ae3294b150ad4294a5b942db0676cafc5691232942428a62d8ad21509284653d97ea7)
(k 0x2bf5b48c2b94a849265591550b6cd72fc44881a24f531a0e999ae19956528818acf53d825a248d8497ea7)))
(b 106
(k 0x85bf4d1364a12fcf741480a16839ee4c5277ea95213ec4784b50a0e469666992709)
(k 0x16385bf452e172729c63514f93dca117f3b10b3444f29cbfb18474cf0742cc6424d13dcd7938794150752c8719da610941b446742e76a9))))))))⟩⟩,
⟨⟨(b 106
(b 144
(b 172
(b 90
(k 0x2b3030ff98a52a3ad2fb4047b)
(b 167
(k 0x4ccaf2669595e9cc4d092723d897a73815054a9ea1294c74e7)
(k 0x44c389f63b92642ac4ff1ece70af7da068483fc4d0939d42c708da3c9384857a148b0af98a368f7d8859fe7da264b3d81c5427f16481a2684a368f52aec859f69593e898fb44dceef)))
(b 164
(k 0x175423a90afb204508e240b9c11efb589263090a549027b2720618e952bb071358c22ec7eb263830974bb31e82a5089cc5150ca9244c3945ca11867a95)
(b 180
(k 0x11f1f2ec950bb548c2389024a9ec89a0e4ab9c5540b3275dd653b4f541829e63fd592754183a9441e52cea0aa8a92989fe8f852a3c851ed5309)
(k 0xff3ecef39cca5089310c810ca7b1d40a73932a960a9883da6c8103598a52851154148ad24ca4296226a3e12a9))))
(b 168
(b 96
(k 0x12cd239a2c7727c3ca4ca9075258e65298e0eaa53c9fc1a516498f267026c3562148fe528ee4e9023a8f2711621d4733fc58c35692c9520e675204e724cf28f)
(b 72
(b 172
(k 0x7cb7258d45054c4a6ac258d0571053be447ac479a883c98cb134e8252a0b6908f5897683a3e9098f59)
(k 0x2927527c08adba0ab2794c4236f93aa065d93e5890327d414fcd33eca7294f33d484b09b6c49764ea92ac8db185492cc7456662409fe8f91f7d9a701))
(k 0xe675479363bd0a21559185291d61a594f44e896579023b93e5d9a44987fa0a7b5397a338ee2f47b24d1e7909f3d88ea167b1dc854d9763bd1d4551ea9)))
(b 96
(b 180
(k 0x733d494a904ade69a254efbac348a9de838ff3bd0786a02e72721c8ea102498082da045319449039a69c48b0723a9761aa5)
(b 186
(k 0x126273d0a3153fc59485052a46988b14c7f23c677d8f21defb41dcf0d)
(k 0x13d1e446e9a9ec5442c398f3033454b012667b9ea85a0e779a609d1ada4d31d48192df60ae83c0c41c7981ccc3c9163fb4d4b0d)))
(b 180
(k 0x184f9175acac29eb4ac6b030d3d40c3158089894d897aa523dd31869b6e707a8690d50cff0ff26aeceb3484c60219434ff2c9ec98902bc832ac8b249a2abd)
(k 0x1f77d0f97da3e8da167b9fe6d8c29ea434d16429b25288f66254d3edf2790227d8f254461204db53479148f73ecff185252c4b30d)))))
(b 96
(b 113
(b 161
(k 0xa0c353a399ea5ba023ca541b606849ce39cce141589d49547c643990e2a8d23b9073392a458f20f30d19c491551f29)
(k 0x13d3d50d4549523e3ab12aca324ac7441cd33a8339d48f2c6521aab30911f46d053ac8134c479d67209a75476326d047bbe521e52ae7))
(b 99
(b 98
(k 0x96d3105298aa634dc80a3a18a2a9889543515899691760a73049174e640a2c434a61fcbb27d059a82dbacd11d46327e8223ed11ccc51c61279)
(k 0x671cc7521a54a0a4eca4b7086bfe16778811fd331e5157aa0e465f68488fa26f5435073ec41dc649bfe52e70791a473474ca129498e6791a45b2a4ea89))
(b 85
(b 98
(k 0x4741ce1263a6282a2a11581d06020f54d4563a0f4c71b5c6194951b42512441e06779ee849e61a530acb8c3e2631d565d65d0ef868ba4492a8f)
(k 0xff1345139d150792de12988298ec6439cf228a3a5bca443529224ff1e5098a96e8c8868c43d1e46d1de8919e9a6507998a1a03f348962ebec861a4b74751531ce74c4a295))
(b 98
(k 0x11209341474e34150e4a9cc448ca1a889718964a8ea7f24c77843bad0d40d071ce8279)
(k 0x226932248734d3d39c1cc65436828590e2a9cf190755490e868f213aa97d8549d4c74dc7344ca43ee1a8ea02398f295)))))
(b 90
(b 176
(b 186
(k 0x2ed1d39d210a41857697a427ca1a668a72bc8b19d0d7d9ce690a6c0e2673947535f67907dbac8d3feda7c93a1f6673fc533c84fa4c5d3ecc289)
(b 180
(k 0x2f47ca02348b20cd9d91a5da245f2f4e7309ff490696691a5d8b235ccd344bb4853b274c379)
(k 0xfb0db8593a80cf4e72f4469765ea24779770d0bb35e06799de7f9ce1eb174ed037d9e42ecb21f7250fbaf9fe32cf501434d257c653fd312ed12e3)))
(b 134
(k 0x4a5250ff5ba7abb057bee7a5b9e4668f740ce34c5763dd793ca3a0af3ca26fb484f73351f474e794c34f9)
(b 113
(k 0x475eb134049491a11e8690b292dd4d3ca0271becbd)
(b 99
(b 111
(k 0x224928e386a268ca0221a7b2963a5921a7aa027cc5c3d8553486220a7a588c21fe7b3c898bd4f941d1b04f49bed1329)
(k 0x225014ac2bd121651b22e2ca1b293ca02fb38d1d10d1e5da7a8ed4348d8ea02eb))
(b 204
(k 0x2f4514347911d809ee7aa5271b347c9ee80b5c7aa02868f22dcf63dd12bb077ca4a24687a3d4eb4362e3c9294650d5cdeefb)
(k 0x21af73ec79126cd38c71b5c3ec897baec0f4511c81eca50d475764690345cf331))))))
(b 108
(b 131
k0
(b 134
(b 111
(k 0x4248b3ca7c9301ee13194f9fe58926579521aa24a303d8ff09414a313384a1a7949832c15090f512369194951d2121ac150ea5)
(k 0x129164932bc465297684154b3b1e44f60a86a4223b211e6530732a92eb))
(b 113
(k 0x1291c40b3594a50a29c931fcf271bec9f10a4e91a458e65494e4f9624988b21c93214f2eb)
(b 99
(k 0x14d3dc1ca2a260f73b2042727c93848819ec937d9ce792329487dbe4ef47ceb41c9339d0a8d11a3c8fe24d191ed293fd122123c985051fd4a15c3c8ca1aa4cfb0592f9fe899ed0abb)
(k 0x7da14650869e48e529a2438a27b88732bac44ceb8491f41da2cd089184654f835a4d0a86aec2342c51a85435d652841da27ba94b14a59a0654f9c48528d774d)))))
(b 144
(b 111
(b 98
(k 0xb2851947b1fc0b33986a7a54823c591b552328e3594360adb10d2c83523c651fd52a08504c3134dd25414f32bd1315)
(b 82
(k 0xda711252927e57a24113099e827b094fa24594343446b2ba8e966b2a928e0adb23aa6a720d3092267a11b89a775f11b2f9263dc253982886965091a507226989fe8946e52a7)
(k 0x21c20a7f549165893e57a243095e1fc672bd4e0ff1554a1a65045a127fa9c8f4493e518c2212a720a8aa128744d3928c9f1fd52869d455)))
(b 121
(k 0x89454b118428d1e5884fc7cb144a1adb)
(b 131
(k 0x2a465112a5044ca4851951e5290e8b)
(k 0x12986afd1d1848956d4d2a427a89216121ed5b5153949521434bf5360ea711d8294a9ca4a7fa3e23d2947e1a63b6c9494a86a7228307574ff0ffaeca50906184a3679a6e829f67fd251315))))
(b 84
(b 186
(b 99
(b 111
(k 0x1165f3d8ba8d9141f8f633a3645835849941ecf2458ce898798487922c8999c338f309bfa367507b6987e7693e2b8ba8d88c9e4654995e85)
(k 0x22a5d424426269888399c5d1649318c20f3d1bafea69d5f6790b63f98e3a95e18c4516cf23085498e1e9d463994ce8d))
(b 134
(k 0x105549625793a11b9eabaed1f67fc544fc24f24d9145d8f2638cd2ecc75790b474eb454fb549367520a3c86147449554c74f96d4f53a65)
(k 0x152fb24c5254d7d8ba4f984af34c3c8c70f4ea6689b27cca3093a2ec9f3bc9b2750a8b)))
(b 168
(b 98
(k 0x9e94cfb414db103344c21e9d6cd314a70db828fe22a9f164d10f4c257952bb1311ed634557645898baca66b898bacd13185d9ec6129c7322c3ad16539d84f90e7faeca73ac6114d8a79)
(b 178
(k 0xf29f235151b6d137427ea73c9a68abac5881ea2c59114515d8b630849a9ccd3ac393ecf285098a9dd60e876a7c7da9d764d89a5491a7507da2cc6ada429d8c229d214ee2a26e9f375033edb665)
(k 0x2373d3b505a086a469524f54d1da1cabe829f6a727a9d91a7d9ff1532d24624f28287aa363ca9c9f345766b8650a79e95e5888a28a4a548c2bb4c44c576299f67935eb285)))
(b 134
(k 0x13d8cab3071741a2a52760e8fb34f9027ebf593b4f7504514287a3aa927ca728a8ff0f4654154abb)
(k 0x839ad4acd35c29a93428c2bb11f75a0a0b33f4c48503f23a36655da9c53846e0e9cbacbb24cca20e81a0a77b3483a72c4a7a829feeb2ed4b15))))
(b 66
(b 99
(k 0x1f6671ec695345918459e3694a3e7f9e50d089a0e7b54a1a0379d9eca524cf28ebac2346a4290d2a48510a8abfcf6bb)
(k 0x42a7ca50933c8d2a493652d349d1368284ecf257a1a69a3c86a6dd6bf2a44e8b213a8f176a52bd293c85d98553151194a5054785f1b4af07b438b28ea1aa55d936db))
(b 98
(k 0x8580aed0d0c24fa2a0d1a0d35b64e9e4d7)
(k 0x348d4d70a74681caee1a0a2db074f22c81ca2c59184db1a2739b679aca14a09ae66a2a075b8c051a4e853934809622694653914db1411456273a0285274f319))))))))),
(b 66
(b 110
(b 178
(b 102
(k 0xa72eccd04529d5214a1a5b89230abcdb0a5aee1a9fa2e8391741e260bb012dd0d21dce8b)
(k 0x37439cb7524f28ea0283a7a619c42bdf25099a58c34a918609fa2b9cb34048f3c860c34db1e50150952ed202bd))
(b 202
(b 115
(k 0x23c8d454b12fc812a4bd09f434bea698644dba838a6c34b730ca941cf614ec327dce5f57a7d)
(b 160
(k 0x1f49f29c8b2cc15aff45a36539e6bb08b899be539f6af14d3e9266293e4d9665395ee7)
(b 79
(k 0xad48c17b01124c35693a4d96e5493e8b2267393e7d2165d9febf1f67fa563d96673886c14c32b626699daa7)
(k 0x97c74bd39c27d9a5382ed5ad727ce74583592643ab55e29c8f2f4e73349d0e72f55aaf48cb74f0bb8997a7395f3d053bfe0217f015793a7699b2b))))
(b 186
(k 0x2036120254c849d1f2ed2bd2544d050a9669fe57a0a89ab4246f96698e82a564ea7a415825786dd3cf9536270d)
(k 0x535cef9cc9c42dd3a7aa02a6c85052f44060a95b52bc85da2ca7534e77cab4db07cab5767398263a0a15abb2bcc15f93a11f13304b339cbd539133e5b70d))))
(b 102
(b 160
(b 111
(b 175
(k 0x54d151d534adaaa9fbd581484db0e25b95e4f91e3f92280902b2986548970a4af164b7314a9a6a3b39)
(k 0x13938accdb1ec56d1657a32a6a52a49522bd37474b72a52f1b11b4ba329498aa9a9259849c0642ff))
(k 0xc529c9722ca92dcc3334b323c4f98a6996e638ac952c52dcc74b986f70a6ce50d2bd8e8e9525b986e7))
(b 125
(b 103
(k 0x80a52cba73050f78d9e621af541616404f3245ff4f0b38297b2b04540a3a4cb02469b65e8594750b204a94bd0715240af672e1132a296e54a3a959ee8389fc74b7404a98997b19)
(k 0x105539ee8b8997abb1132d9229082b6e189a428ea2d765990e5e9eeff1cd2b2b289a027aa160fc1ed4ec531cbd484f37fa5697))
(b 100
(k 0x15e4094ebd089ba60a91a0e4c9fe7394e57b147fa3a59a76818be7393ebf30c3de4e979668187b252c097e4c8991ee72e130c5d204e989a42bb)
(b 105
(b 180
(k 0xe7081579ae2caf482b341171347ccd70a0a8d9227faecc3)
(b 175
(k 0x858e25ebdc216bf3582057f0d639d2af30c42dc2d7086922f59c939829ae06d4ca0339708993a50116632bb)
(k 0x1eebb25c102f763a0a5d932af0af85a369f8f6959ce22daecd21694a566b916535ff03)))
(b 95
(k 0x6da5cbf334bb4bd2140c18af54b850aed4f414da1ad733f95e8e874b1c97336561ef392fc24d2e203393dd166daecef7081ee8b70aed071fcaf31e3313)
(k 0xe957c4c31d5e668829ee6ba3b132f5768b))))))
(b 134
(b 115
(b 108
(k 0x252ed2f482a327aa1a6d40c5e9fe7aa262f60a9ea523e8fb234ed1b53f45cf541486af4369da86a7e8ba64dd8cd143ddc31d0972bdba8193e839da125ea7d862d14ed2f60b59)
(k 0x10d4e48d2f51930c99))
(b 160
(k 0xbb)
(b 105
(k 0x11938542bb3cce72dd2b0e27096e2bd7a86a5261827dc2a12f50d669e6f7)
(k 0x2dca72042ddee81825caf474bf70a42a10bb4ba0e73a42798e63f95eb72c50d89a7cc32f40bb2ca5c6d4f47f245425b8af5e962d3))))
(b 118
(b 160
(k 0xa79cc348d2bcb1)
(b 210
(k 0x30ce28d274b114d70a5a29d132ecaf49ce7071898fa5398ac140e1a176b3314d340cf33b5d2a1)
(k 0x2028c93e60a7a74a84203215097a30c3a64231527869c2a19ca04226dd314c139e1a96a7a3ea926197b45)))
(b 142
(b 94
(k 0x192a9474b32265497e599bab70b754966699f264ca4bd1f25f94222cbf264b35b97b39)
(b 86
(k 0x18273afcb3334c5564bd5243153e8c9164195e53a725997a64aa43dc592be0629ac125ca73e5ba41838932c13253eb7)
(k 0x1155960adc81244f91134fa7aa6a2a76a0218b455351540491414ed22901536422eaa430502182b344c5d5b9227c84ba26bb304c9089d36368aa5a76914812ea5d07fd34ce9ba272154ca581)))
(k 0x868da4cc4c5156e74b4cc340c0c5a4966d73fd6ef9))))))
(b 178
(b 102
(b 50
(b 175
(k 0xc51c46f5794e8d1b420e675d95e9131c4b58e5d9726183d932bb30c9f549fc315ea829762ed527c98e2eda6970e75f976404e75c89ab0d014b60a8e8bb374e76b9172dcdd4d4e7475ee8b)
(b 147
(k 0xb3809eee13e44051623a871ad5e3f946b9)
(k 0x45ced1b08b53bfd2342caf069bfcb95799afb216549767f87ba2df225662bfda697043c0c992355e8d838aecb3a1a95b35ee264a32e4c34adae3750d7facd07)))
(b 58
(b 110
(k 0x5daa47f29c733344bd762025d2fdce53a2c73ab280952468a9434a25b97aaf)
(k 0x1d2f52dc1ed165f99a4696e4b899699225e9640e989bd56625da65b9b44b5f680cc44b9764599a8197e5e8da08d5e9b666b850d59c7425ebb8698a44e3a809ce5bbe42bd7e6d9075d9667397aa9))
(k 0x9713246abca32f51d089a64b29f057a661630922989f20cd6d9d25fa363ab317a66a1a5f897618cd4c9d28e9b42457e3d9b64c99a538475b6af25ccd30ca73151aa9)))
(b 110
(b 112
k0
(b 72
(b 58
(k 0x18a5bbe50123cf51664599b0d086bb516a10c18098a5d96615ebf2ee1a4067a91)
(b 88
(k 0x59aec80b9cc110d7397629ac1809b41cebf80848ccee72ce1a82a2661977750c19f9eb3d)
(k 0x45adc51b0d3d116519ce124da9ea84769ea7c86d39cb38089fbe4fb3d69a0ff47bec1f699cc5dae73de1a79)))
(k 0x46b04ff2eccd44caf18a459545d0a33ec55368bb3d9661823fa3a66886a2caaed73a26a1)))
(b 118
(k 0xa746b04b34b4c315659a5a57a7a618a6be48b4f52d1b53245046c0662348f28693213f0d4049936860bb5354f45995922d316099a81c348aa1)
(k 0x2a5fe6698a1a4a926582a10dd1558213d3e0b34d4f42bf1b452a51d81adc565865095e738aa384628e22a9323db04bd5b9f218abb1c4c12450d39c992c422d767387ba7ca926582b72f4dadb))))
(b 186
(b 102
(b 50
(b 175
(k 0xe910d829fc9925cb92a429ce94b60a911ef2b27254a9a4c96e334c52bc992465ae11725ba9a4ca1af9)
(k 0xf97fc85074acf735c3fd767b93e9ba5661a5c5481f51ecd47cff2bd72e71058da3e91a567b9ce2edfe20abb4acf725cff0749ad025d90e6997e5cabe16b3))
(k 0x3853e59c4c66818e7d4fa5b1312d708feb30975db4eb259244769d280cc4899b648aa41fe1a1ff012ed225bae418a994362612f0d2ddee808f5434b9485fe08f488feb9264b3165cef9))
(b 78
(b 50
(b 110
(k 0x43642cd11eff4aca709f7ca1b1318a5396250b04304f67fa0a8da8c8083bd1ecd305370bed2d9a60d25f2899fee7)
(b 142
(k 0xf92ccc91ce5997e5d82aa64869e4596099282ac427c97609161bd1b3b5f264adc3fd8a739eea6956589665b84168b135353d35d3728d1f3b5761ff7d6488db5c89a7a5b29a794b49714e96c1582a9)
(k 0x226c51da609469eb6d2b3fd074352139cc9)))
(k 0x265f2408b2c73b4b7274baab213d5bbe54d41e42968ba6da62e13d43fc7f27d8a8394e6e9da5984bd1e3ca1af92930127dce0ba548a449284591e4b737582b9))
(k 0x38417ea92cc8a7a82ab24f5175f269add050d4909c24c8e14349929cc939eb25a66281b1c276422a8ba768b339ca73043544cbf50ae4db)))
(b 102
(b 160
(k 0x57acccd1328a94e48a5c5361aa5a76b29525ba3b1306b57a9a4b8de8e90e3f91e071c2a9b0d2dca95dbfc5d9668ea025b8f631cb3314b74b952f719a314c73891a4e92229a9f4c96ee7)
(b 110
(k 0xdabf89a4e9894f0d4742455e4594e69c04db)
(b 100
(k 0x5fc14bd2ec6d)
(k 0x1767196b852b40408b5dd661a6d2dc4b9766dc7409986aeccd31c9189a5682831ea6e7414bb9887faecbf36e3ab3092ac942a69134c97a80812ebb7097a95d64b2132a6aecda5b825d765eb863ad3))))
(b 100
k0
(b 110
(k 0x918e9564f98a5393af90af419667a94f0111b5d8b327ce75f9a66d87f1e4bd22d4f0d0f5374da21abf305ce62a8427d1653a0ab7)
(b 118
(k 0x57a644eacc771b48b0af2ed3259be4c104cc4d3e6996611b89d34ed4b4266266eba418a9f8994e649ce93c36b2415014f4990f359c3662a1)
(k 0xa722ccd25cab324c534c912bcb32f43863a4fb6d0d1c4f50af3d57e2fd662cd427483de1a8dbe4dd5b97a9d))))))))⟩,
⟨(b 100
(b 168
(b 175
(k 0x2672935c7d284af5fc4bef615186a9e665453b57d77565659fc14f73124ea2b1d)
(k 0x43c5153fada7aa1c151959d7f47537090d6e0a4fc5b2ee6e8da32f726623a7b3148f4ee6e33a968d95ed713790a869da668aa5e4cc3ec8475464b78293f2bd374163aeb))
(b 180
(b 175
(k 0x13a40b54a52148f1d49536c758b66da165d8bc4fe22989966d92465abe598ee7b9762c91e27f5f2ecf74ae244aabe329428a9aa65a6321)
(k 0x3ac2bd2a4ec8411ee94dd21415d6839ae859ec74835e6f272ed2a5ba0a4ea946ba16b30eb9c9331857b54d4b4452b46d0b7487b9d6e94e966d5))
(b 126
(k 0xb3444951f4a732c2272930be42273f9ca3621c9327d3a88c54fd1397bae27ea1e949f28a942858aebdd754555546e22e9)
(b 162
(k 0x8f628f282cbc2cd5e2672949d1152dd282c2d0f4542ab294bd0f4153974c6d07)
(b 174
(b 175
(k 0x2672b06d9f67294abf0d3dcd714b9ca0a416be7ba333d)
(k 0xa5acc2ab3f4be16959ae486670d5354545537099c2dd24ad37414f73e96ea53ec7d93a3a8da528ca27ef715f1b34cfb4a9332050746c479ee5da66a51eefb34cfb3d))
(b 120
(k 0x1f683a36f95c5455344e62685a3715)
(k 0x227151850d4f57d5d444e364995e4adf66bac45f62a9e97e86a7443e1adb074bee567b9af4d11353a2a13b135353974a844154e5aa9a1f5392761a6da3244c36d3a5faab0d465379495eb7)))))))
(b 172
(b 96
(b 98
(k 0x484255625d4fa459d3352a31d2dc8e9ae9b91d838af3a48b1f6574d13f57a5609629cfe264fa6e4788ec4d5b22d054de6626f2b4c51d44e0f11)
(b 70
(k 0xaca5f3f21658a2627cbf2c6ea0fb2f9ccd498a7244dd31d2726ba1695d3424e6625f0b41e7ea593e409a67d8bace52152d454d4fb12aa9a1697cfe2711)
(b 105
(k 0x22cd707f4090e4ca662b6812555f0b15b4ab0e59d554bc8b9f9f70713a3a88b498fe4a81ce3b3f56d5f43d0313)
(k 0x4fd514e4baca53134c17e9dbac741d68990ce21665e7794e62a0e534b58ec240b6af85a5e82a6625f55314b775911898ac92d6b12b4d4bd711d656fb))))
(b 108
(b 98
(k 0x2ab336b9650f204952141f4ee459263f93f2b3142227d2c903052220c309344bb9f9fa1a25da0b335bdb685883b369b1d)
(b 94
(k 0x7b053c4d07948d62bd13599d61271d43d5b50d078492c849b649a7c4767e599262672b4151d24c5b3acf6d1)
(b 90
(k 0x24ebf132bc3f916579a24fcaceb314b3)
(k 0x4a53313414790793d88494d269595e11d89a564324d32b528c40932519260b29910590a9cb13da14117138290a62a1e6ba567d84fe0a9cc4c28b133d9673342d26272acc4d327d))))
(b 90
(b 180
(k 0x7b0b590a269489359ade9d53499a166254d3a83d165211a2388b26d88889a433342d516d8a8b35373a54d314c2a5)
(k 0x4cd4a20f1149d2957a6f71129afab268a8683c3c2c9fa948d1274b19a96a093aca94af2d69b2b))
(b 78
(b 168
(k 0x56428aa789aaeaeab29ba4ea196a90c1452a9a4c96ad7)
(k 0x4cc06d49bae5eb14ac4ccd7a6a6a75a6e87a0aa520a89a669596a20a9ca8b134cd3a8390226735554c54c4aaa6aa68cd9889f41d4daccad4b11))
(b 72
(b 168
(k 0xa78ecfd075c4c543cd70a2ac60a2763a4c96b13058d160aa884fd6b518e98aa6a4333)
(k 0x23cb3344d74acaf9a299a16a5a1e6b95ea520a0f659a649f5a9266ba56328da56c59a73134ad0727d3a41d5509359ae2a6c7499c1447cacc535d4b11))
(k 0x11d1059fa1ea5214af35cc708f979323690a3291d534d12051114347a5687a968598a6b8a1d2d05999654afd))))))
(b 180
(b 199
(b 98
(b 64
(k 0x93132dc95164c50875d859345267b8592551e3dd8acd14d5653d4aaaaa89fae9)
(k 0x3324ca54252dcfd4dc6f19d7e9555aa7a5553d4c5134c842e9a95545d27516e9d032a64c5b6832adc8f24905196aa16d597490adb))
(b 94
(k 0x8a9b7090b79facc85264d5068cbd6e61)
(k 0x13932d664795e3892a6d8c2990855192a5f8598f4d5185327e846c4db6b7071848b7554f64c83ba64712046f1ec8f59ad4265752fd392d6daaa8b3a684fd66754e5d2a1)))
(b 190
(b 96
(k 0x1d43914a89a42ba864222a557a6f55166ba837a2645a94d54de22429241d626758922162ac454a12aa5223133acdae9)
(b 98
(k 0x1e90244ccd264e930a544922659afea6a6e688932159a36d112cd4d749c415366c6e9a839d69ba265fdb624d4b4cd2b22d074dc9fc4e2259)
(k 0x2cc95049c4d66659463090a992bc90a2642d3344d66b5)))
(b 208
(b 98
(k 0x42c509163093a6d88daa2fd668b7c6d33565d32b2eceb1335b9fa759b688cdc46ceb38942266db5b8b305)
(k 0x10a4eadc22337535426d2d4414932ed6a4e8b522c8d274db4156e7b13f85a66b304ebdd6e2fd4259976d5))
(b 217
(b 64
(k 0x16f2113a459d29b862cad3735d4b5909d6ba6e74a1629f414fd5f4de269309ed2d1952dbc0f6b589a329ea9a74890a83133154d4654abb)
(k 0x16b3936c3a69a9b9d6899132ddb7590cd959d68589929d1536ccb3a626930eb4654a599f36f19b66a32759f29e88bb7a6e27a9ba64b544d1b3f4db5da149d))
(b 82
(k 0x15146537414eb3e4536125b94b3d13f75a56978b74be6e32d392ec61899fa8293b79)
(k 0xb32dc511a4810d459134264935b94e9591eb51b46aa565646d1d62682a846a8da5996a30a54266228a9425a89ba27117489b9669aa5))))))
(b 148
(b 96
(k 0x1314bd132cd0f13589a36ac9f705294d50d589a36b09629493a52c543689550d29504e61f675505134a6626a93b192568d89cc4d374ad1b39857cfd3352c1762b52c6cd12ba9cc4e6311)
(b 126
(k 0x184a32543e8934e4471f54e44d667ba6453a74c526a8aa32565314ccbb31622a5)
(b 120
(k 0x8f3dcb529d0b4bd0f44485acc4a6869ca229a8c29898f13)
(b 90
(k 0x44c44caf959297bd9d1543c2c6327ca2a7ed0c4ae52a6ae25345c65711454af5296731)
(k 0x4f4dab12d449af2ac91baaa942bcc54ad3352a273105d54b313e96657a0a949a216749a9543414af8d9d6fd)))))
(b 108
(b 199
(k 0x1b713465293f51b2bcf5065a7f1382a333d22694be45150f999ee57932689d68398a4163694a3309)
(b 208
(k 0x56e67052bc9d46446e0a9093e4595e4c93a42a8a94a333d23615bacc6d07282f790966f9)
(b 82
(k 0x4fcfb59cd507bd9cbb24e3282cf456cf66a9767da0aa6be4fd29449d3f7ba668da1e24d672ee265860b09)
(b 73
(k 0x82c25111ef194bd0f42d1b0db52a7b2b3e44159623335426d211a3ecd5b61f3394f545464f51667f1311b8c98a6ba727c93535d3989849c4d4d4f49f2be5767)
(k 0x1d70944c534f99b9374651b9ebdc4a67b2b)))))
(b 196
(b 92
(k 0x3ec528da599313e9020afb8a573144d673dd2a32c45213e4ac98e0dab14449d3e8cb0921e3ea527ba3621eb3554f788852bde1295b540bf0f3ed6259929425115780f6226d2cd26cb)
(b 76
(k 0x2627d2d49d0b57ba0a3294e6284fe0ab1274c543d11294fb0914e52a22d52224e9ee8796a8aa542870f84a2a9c8c543cf72be221633562e0acb)
(k 0x714ed542867d5895e6294f094d5290fad5194466528aa225aa54c71265790a4f89f24ca75a98e5187d25444e0a8531d62cb)))
(b 92
(k 0x1377ea94286ba8ca869bcbc5f66f210286736d4446198b5435672949614e662a18c313129484fb2cd4d65be441d19bc9ee30a9e759f2899193dc61b38b0a857d535196391943e8709)
(b 204
(k 0x143190c59ba33094a511484c74ac465f67ca2a29d111f51552899b5ceb3e61279)
(k 0x8ab2d112842233150a864c5628aa0a255194447d3f50550d4a4e913354a542cd42b2a52d4e65893a14b374650a8288a94b413168709))))))))),
(b 180
(b 112
(b 83
(k 0x29c296023aab4db164891840b261539fe5f9ee6c9941957e5391666a545dd432245927a961a69b28ca7309ee0b2a329cf77f82cab283548d1534db45d5950d4b2363efd)
(b 99
(k 0x3f41364f2a4fd32a7b072d4809fe95161809fe7e952d90934e6028cab26d9ea53dfb1f)
(b 87
(k 0x51bf5433442adfa6b9a2d94ec953dc4ada66b9a27692a5a94a559271f069a369b3454b7e94aa90594a9b21275abf4df1fa8b2b5034ed46ff)
(k 0x3f4c50ce6290656a8c8904f4a9164193a529121fa2b8ff1f1014aa2a52881255fa6108fbf6e64092aa197e7993d052a536d1))))
(b 98
(b 106
(k 0xbb93d1f3f4cd0a320cf32c8fe7e8346b305154f31a27fa96fd38aecd304db460e0e30116465154495d8e6a1086194fe4e946458ba3d8e62490a549fa2024315549274493cce2d9)
(b 121
(k 0x2764f52d1f0728d0b35c6f9b698a2a7ea9611e73184a32ca1a42a1cf7202a189e3f9ee51a1a3f4534285690ad127d1b24c3890a2ca1cc2bb)
(k 0x44a1e0a6ca1a5b8a2d1082d64353f4b73cda232861414651a2fd3648737d76a9091cecff36576439ae1febb3cd057e838e0b1b3fc9f21c55275be45a8ca1)))
(b 175
(b 111
(k 0x1424a95b312150d232254594de6236e1a9191b24d230e4db42a8cbf47c52e1a9d86112d3b214f68d97eb5105448be9d9ee83a1616b0da5894c1636a9)
(k 0x34ca31dd0716a2e9266d9a654d2c3d54682894d7e0ea4c6c6c96a868e645a5666a16499b62771b4dd23519528fa7c4ed46d710a6ca3e5a8b551952a7))
(b 182
(b 106
(k 0x9141ca31747aa029b9e67f852951ee7fa02d9184a9)
(k 0x1154342a576699b265105434ff4e99a508d91ed52488bb41d132910541ccd28cd3aca764ea1424f497fa62a1a1a4050d1859a429129b9e62c31552cf71b70d2153a95))
(b 189
(b 84
(k 0x1193ccfd1193f52928576829368b14e83a0a9d12a8390a7e926cd)
(b 70
(k 0xa4aac5d3f42b5fa45942bb3646593b0a4c6d16ff5d87fce5193b94b439ae08b8daec7721ccd35dfaa3)
(k 0x1072ac8f20aa735cf33fc930a752e0e8198a7a9e636dfe9d20ecd2a4285a653a0645ac66ba8c54a76689057f9e66690e116ff34487429ba2027ea0e86a2c5533696bb)))
(b 106
k0
(b 196
(k 0xa12541d5425b9024a8829a676a3043b2c929d92a5ba927fa2a32d1524cdb205b29d045994855d93a79aa48ca0e4282ee0adb41d2954a3e7aa2a9ca924a832a1c8547c559a25398a9534d3a89)
(k 0x3f51694aaab6aecd14ed074c48ca7495495490bb80a0ecd))))))))
(b 162
(b 112
(k 0xb34521c8923e11eff40c51a1c9b2fcd10479e4b2498fe3892a44b4e2b4d0a94e51e929a21471b21c8b58d4f19c7f344f38ab649391e8f8fe24e9b40da26bc04a7)
(b 161
(k 0x15286aec770d354c6d5b4ac9b31ccd35c236d955833aed5279a4a2959a45a1c86a62a4a0a92916a7)
(b 98
(b 190
(k 0x389b30d574890d93c9521648f5ac0565)
(k 0xa95550552541464479a30d49491a5e6ca8699a2e95a7271a0a22b2f4e53352cd9868b592c0c4e552a099ab6aa2828afa5f5d8a86cad64a2bf394651519ad1d461b27))
(b 189
(b 84
(k 0x45c9cc511b5d90ecd26cd331ca7)
(k 0xd9a2a028c9754fe1b3141507454c89629ba0a92c0c3fc875d9a32710d68952459265691e58b4c56962639362ecd14dd153cd5246c77434794550519a46a0a3ca1c3bb5d466d))
(k 0x131404c7)))))
(b 144
(b 164
(b 106
(k 0x23cbb2f40d3b204505763b88fced4e6bbec24e89aee7214f13a0a2aa5)
(b 183
(k 0x4c58e52a27792a48519aa0a7a989f6cf0639a72181a761238b89ce410a8d51916528ca869421395d9955359)
(k 0x2068fa2d0b29cbf5044dcdf81a765fa972114ea09beafa97132168f850ce49590a9252d5f506273115f3ecff9da5e504d39c89da8d495054b15)))
(b 172
(b 165
(k 0x1629d2b29ca0a50cbc9552c429424a9b321334b514da5ae6b4a4629ebe69c4c21d2a6796a3b9ae5dbec155765a91e53916a5)
(k 0xbf83a9ed33fc11666cbdf73129491857e0b395a65ea6a2ea5a52296bb4a5f690c9c41ebea6a2e859f6a5a4713))
(b 166
(k 0x5555d2144e843b7ca7429f652adcff142439625b956a489dc1cb10d383a153a528409ec6d1d4a551cf4b51215da16142afaecdf3465e8b9454f48dd64ad486765885da24d344c5f1ee52a9)
(k 0xa94f6430341c2260e85ca44dd5290a8a9e88da76a0b1cd34be261529ba7b392555f505312d60679a16524a54ed297f89d4a431d31afa7a89294b51645393a4596a7fb642275f4c65252aa5f715))))
(b 132
(b 176
(b 165
(k 0xa524cbd27436d0ea30689d5524a8aa4f5217fe2415389528c4aa4a5274b18cad22a52f94d7451a267d94aad13752a5e3c96a45a4a9ea2731)
(k 0x54ca452ac6a2c5cd33d421e76fb435013ccff13d7f853bfeba56a36899e629d1b3cdf7230a79797a51a264f879aec90a26a310ebd2c9192a49d2d5630b))
(b 172
(b 106
(k 0x2b23dc0d1742d414a4f73ed4746c20ce28593e4794e4c682a5)
(k 0x3dcf52912128d6d6d94e672945494e528a5519e453952948acbd52951c4d251139194e1f7594a53934c831b59652a7434cf68994a8b836aee067d9ee8b))
(k 0x63c4cbd0a789a367b9be09353b1cbd276173d0a55da428588994aa76383094f2337cab24c8d5e889aecfb34c9307142ca0cc4f33fd7653a94246a78f9fea0af56b01)))
(b 186
(b 84
(k 0x1050db9d97658a7e658df7a9a698cf442d3e8395d08fa0d3e53cf53a69a620f282aec8b4c44c57707216d347d52ed14e97a7e8592669a42275fe7aa36535f715)
(b 161
(k 0x8a95aa91526d92a6594f3d076a750e53adc21e9663907539a63b9ae7fa3f0d)
(b 77
(k 0x4944bc798192a859ea7fc5505484217259da0690a26b7053a8dda8295240885a7469658cb36cf52056f3d095204ad818f733e9895aafc0cd148eae2bea5c0e0f0d)
(k 0x2fd273b5053d51534c5492a65942929072a50b3d62a2be83b6c935457534e1b13))))
(b 120
(b 172
(k 0xfb3d52f4c5392b481a7a97a737133c7a9f610aa352cb531d3934cd181d0431dea829fe8da3e918c747dee839a759)
(k 0x4950a1e4a3087519364f94e69a14ff9e96a89c153121644aba7d9034e54945d053ee7b15))
(b 108
(b 210
(k 0x46d0715293c04f53fd131da92a4e89a466dc2d0d05f9533b28e0a7ac5c549614949d36cb182830b353d11945a26a949602146a7344cd2fe1b03)
(k 0xa4c04ed20666c34a92263ca1a519ea7d99b1920a66a0245a0e8fa1a8986fc151340c21dbf014354741))
(b 102
(k 0x45482aaa918e68a90a989427bc04286070d2268392aa49fe2a5f67a8932a4d33ec499fe54af602768aca72bb2c519254fb34e1b4d)
(k 0x12b3d4655547cc71194146d294f54c67aa684c6065290d1f8a9e42962a45a2408703398df22ca321689ad66217e43639ef01226459466994e52885c4c8398e519a7033dcbf46d6b0d)))))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 97
(b 152
(b 90
(k 0x4f51b0989657a50850d65d31d14d5eada85a7a339ab2114b46d21ad94d749b729)
(k 0xcf5b4e9294bd4143a94a749052647594aa43d8ea284891433d17d05429aa475094159e266e946d234ec33d1256a126ad6e528b))
(b 166
(b 100
(k 0x7b1d42f52f4cc7edb0eea54242eeb3b1eaf92d1b1b)
(k 0x64db69daea7b23454e3a3697b5165e23b7b93a4c90a6aa2a3a243ab9786d9d9bc1f4a149a126a91216e936d95b3311d5667a9c8a14265e94a4ec7c6c0deb51d4ad296a2b3))
(b 180
(b 179
(k 0xbd2f90635a34ab1dc6f0df1bd298997ab78c4cf4df4a5d295056627334d54b4c5455552fbba5218999c4551424d53e51563d29a794b4bede9393d2d573356ce8b)
(b 134
(k 0x44d3703a6f67b5a94b154bd2752d6f137d1a96548ee4aa87291292a6265e8da3b8ad2f48d424a12d51733)
(b 206
(k 0x6f17353d6d99a46a9ace8b1be458d25a99e62af4a53128a8c212c9312b77998ee24e9610dbbe255759cde62c4c509523b8da569666794ae9)
(k 0x264a12448d12989a7a6a9d259a54bd16a1d2a105ec44b3334a4df4a890ded674bd755cd53175949bf4b5bc1a4bd5d69e484bd5d6eeb7ccd1693a4c16ce924c6d999be8a8de3b966a5))))
(b 194
(b 179
(k 0x13d2dc19c77adaa4df16fdbb1e77a96d388ac4cb5564f5b3a4e8b)
(k 0x22c0dab735516264b7356ea5e95a6f2a44466659a9637a941b47b264a53b90adb296898a5af7134555348d6f49c74a2a86ccd1693))
(k 0x167291bd1b0f51b4bd2d486a4294ccd16932946785f19c3f544ab1d23ba945d549b60cf1b2951136d0d11552ba52ac5)))))
(b 85
(b 77
(b 152
(k 0x9ecbd4f52d5b3d53b4e5054a4566125494f4c4a98ea5333)
(b 134
(k 0x3dd15415094bc5ce5e94a62034c5529bdad66e37e971d)
(b 89
(k 0x23b775d5874bd274e57f11d5ad2cad0da08eb561d32a8889a5ea7ad63a242b52b5090848bd6a58d452799aeb7b15a2731547521243515d5ab9b90554521978b54264f67)
(k 0x2329541531090ced1349e0a44d835cd4b3d5236b9ee16b0548d314a4e93d4fd1be664cca944d6749d2352c0737b89a4e189bb92d215ee66b52b63b51))))
(b 87
(k 0x5d2fc631a4751bc432c437acced2646d07eac60a474957b8cf7683f636b14251d2acad3b5aebd)
(b 67
(k 0x2f5530bd4f6465f3546f4ecada7637a4eb311d36d393def6c7aea61d8f37c4c8eaea4a51d6da4e76d2cc78275ee9ea2a6ab78d73dd29a5a4613db897d13284dfa9a4f1b)
(k 0x2b5264cce4499624c8d2379dabd26614d8aa3a935e9aab51aa54a0a8e8da445154f523484ed14b6fc757a509b246d3d4dc175aa44932a94ecf513949e3a88a428a9193f5398da7667af6ce3f))))
(b 67
(b 100
(b 179
(k 0x1aacbd6d5f3a50552c55c4cbda96b98bbb152949d0557cafb2e82e3e861aa5b20c55b14fd1deb6431095590617b314e50931f3d2191d31696475294853d29e274f)
(k 0x874648552cb53f42868721afe9ba4e4b20c4e6268a97a82b6c85ad29ca9656c7b4848994bb418b933daa618cc518a94a12349da7b2fc6b2ce96828a1c15372155316d0ed3))
(k 0x485ee6ba55393b4b310e599625594e4c89eb5ced0e97693253c75154dd2abd0485b71d3551b4a88ea44955989bc144dd13244f65ec74b346da6b5))
(b 61
(b 100
(b 77
(b 168
(k 0xb5414755d42d66e8aa0a6fa94ed)
(k 0x36d051f4e952c3b6b28c9fa5a90d4551d4449ca3b130c54e666e911943a67055287ccdce94147f5d0d39ba269c90e6b84acccd7454d521d4a143396d9db310626d9d2829daad))
(k 0x832ce9b8f282a22870e9529563f94ec5132a890e82889415296d9da4256545511267131ad1b131b2a2ae915db2a128dc154a8f))
(k 0x990a52aaa61f886b6c793a4ed46d8a9511d3f8a24a9aa22a869d2094b6caa98c4e3a9ea54446263caaa7485982a1211399a729ea86554144c943094c4ad8eb4cf6b5))
(b 117
(k 0x2f4ad1dc10e96259aea928452c751ed52d324cdb)
(b 77
(k 0x5ea54430d74aa62849664895a638ed2b485294d7284877f0a12556a35d65445527ccdc7b966698a11bcb32554b35c635a98e1eedb35c4b34ced29d5367)
(k 0x8eb4cb308ea4ced4a9fa9c94abd414bf1665ea96999ae0d64b2ad528f)))))))
(b 131
(b 117
(k 0xd92acf9204a12dca5041be47d1ee463f849c8c7f4cca58a8e6a9)
(b 105
(b 112
(k 0x3db7d332d4fd4ac8f3b5150439ee4613388b3cfd36476926568d6952f87cb75233786f3b48147a2c87a4ea9ac6379ee1534acc54d4e422e23358984d5ea954654d3f498a7af94e64667)
(k 0x1110a926531889f203cce70e27c456a588953e51d0be898de47a631145b3cd9244b7))
(b 101
(k 0x23ccf19c7f2dc478fe54826b113c9f51d354892b516bd25446c94a6a21c4d37434fd338257225f4241ddaaa6c4cad28446e9e89a4e9ba1af745856a047d3f44195a979fa14aa96aa2cfec7)
(k 0x3fdce663391e39af523))))
(b 99
(b 191
(b 97
(b 112
(k 0x1bc694147e81fb3cfd40916d5254930f61789e478de5992ab5)
(k 0x94c1552c51bc832b4c737cb72d410237ad59e5892a7b14206f50d8d0f4359e639a676acc2de0a5892a5a837c451b43c88c743f3a4ed6781fc962faa58ad5))
(b 85
(k 0x143112c40a147b44b13d89e6a996b506f97e566aa428aa1276b1c12cd21f8f2439da49840c151d23ced24c3f55906bd)
(b 73
(k 0x62966bf33cb7077b15426597ea92c41aa818892a7e9da49906bd17a598f25492a58996b5)
(k 0x2ccbf2f4c50b31592a5a8f62cca963953315a77f0813d97e55869aa4ab62cdc3bc8917cb12dcc7549be5594a212d12956a5b))))
(b 175
(b 141
(k 0x46ec7054552152c2cd465e9f30f2fcd30bd889630fcd346d8e5b97f3909cc457a4a96a8d96e5f9a71d)
(b 171
(k 0x27b2158c88a9a94c7432cbd8898a58d8e2d85b698c7d3d4739)
(k 0x59a8c474f6659a6b52fcbd0de1971550aa62d98a1a6b1a850f16cc53e5096a91b54d3b34c166cb37a36a33160b5b040cdcfe252b53153b1ab3716cbd3389cb1cf547516ab)))
(b 183
(k 0x7b2cd431520c9ea5eaba2a2a4c72d6425ec2c4a58a8e8768fd0b56c6f34cc590897a8e362b75f4ecb34a672d5)
(b 207
(k 0xa52f4b311e0817ea0c8b5e94a5089d9bd67051568aac6a588edc47ca2282cecde2fa36d50879d8dea5a3aa694a2f8a31fd0f4c49317d2b59c2c24d66529aa8aa364ad154847c8de4ac757adf)
(k 0x52e1e4aaf4b30979be1ea2aae8e82f6233d8dc14c5067559462d996599060a38da2a87af4bf6f894946b3c2c1aacb2fc7b9498a8497b3b23a62cdc1d2d54f62282a8a8ca3aa5cacff63)))))
(b 106
(k 0x116dd13d4ccf6ab294476129097a52a3cd30dd3de66858699ee4d03da54e645a850f1dcdeb3)
(k 0x37c468fe6c88e3c8de698cebd16ccb28411ea12a61208d569fd7a97afc4cd0b3f8ee4991620a6f2a5427bacc4597e4796eab))))),
(b 119
(b 165
(k 0x3fd5653b14cd0cd59845afcb3295fe4abb4b545c3154e8399aa1a168290531452956ed2d5fe2a4b50cd5996b3f25225375505218093a669db2308194ba4465624a94a5596a74cc656a3)
(b 158
(k 0x465e31334cc5484ff3e4445427c8b12d5e27d88bad4b769bcc3e646ed)
(b 186
(b 160
(b 152
(k 0x112b71d48524495)
(k 0x12d28c7fa568ea425fb9d174142a4b19092ac527a3b98a96825e5b132acb37ba0a1a47713445315055496e0ee34ad4a9584892de3ae108eaad3a51952535011169ba271d5a96e85))
(k 0x4b503133a51d1460958ec55c2839ce59bfcf102ead5218e88e90aa36996678c044c49f5195628c1a691748fa98a7ec5295525b97e5989faa52d16489474bf2ddc278c141fe675996eed))
(b 95
(k 0x4fce71325ce92266294611d4dd6a45c4ca325ccd709cf0104ee2666c750f25c4b99a9ba3e95bddc2629ce51be4f115283946429be7b94a2228ea74b7294f742dc305087a75f283a16ed)
(b 193
(b 160
(k 0x88b84ab214b713a5b92e55d64a32a422cea53882bcce10d29531562558df549474907bb9cc558c643ce224ba1e1fee13cc977b94611ef328c2060248a223ab863ab5)
(k 0x4543fd6a74c44a54c5190a762c150754a4480829dc31d7fa3e6fa3289a2e83853a3a6fac60ad310548bc4ed))
(b 88
(b 200
(k 0x44cfb54a5a83c44d31e6e9222ed0b3328ea42c14f115244a32a6a423a87b9647b174695a8b5429daf9)
(k 0x599f674c54ed23a749a6839f676c45213c42a54a899e30508ea2cc5588628bab14a9565190a2568ea0f1312b47bcd6af9))
(k 0x45ac4b52dcd328cf1)))))))
(b 147
(b 160
(b 110
(b 186
(k 0x2b4b1242428533d1e49f03f975524f8a2588c23a90256d356d0339751648d3741d5b5189523cad6693f011377fa863fa3e89876902ff47d1345843a2d9b1d)
(k 0x22223d1d27d0190ad42c63a1175b9d4b506699cea5aa271d0ad5393ea988d24446363c89f1fd6e26ead3360213f8fa2d133363a0f28f19422d3e7103f8e5ba9ba368508b5494666ab69b19))
(b 117
(k 0x129252638fe5199a48894c8d2aab0cd4898e4e9e65193eb12524a8a325cde22b2d475074654d5397e2026f4fab40e45d4b894a3690a5cfa9889498c973ec7f1ec9327d4ea9)
(b 113
(k 0x4a42d63a9f07794a56ff16af316c5a9e28e9262872904a68b632ceafc6d579588dad4758ec4cee0698dad48524d3e973b425e2611f372b49f08f4b957138e9da8b)
(k 0xef1321d0711991a2a3c5232b493949238dbdc22d5a3f90e3a94eb723c2252921d117b8855393a4a936519da22c9512980a9a853b55644ca72262272b80a7c9b28d6ac7))))
(b 164
(b 110
(k 0x3fd468b29d5b4c4cd1e32b0a34590e939e29594e83c651327c7994653a327ba0e89888bfd194eccd4c4f144d1e4648b4fcdc334cead81f6764fa3aa33c65608b9196a4797e66cedff29)
(k 0x4994eac90a58853c9d8a4f96aa92fc63a320b15692653c659a5a93e79bc4589e2254a723d5331d5a152c52fdba26e972d507254b11512ad0a4847d242855aa3252850cb4673dc8b464c556b1d3f13))
(k 0x272c731626f74544a51162bfcef41cbf3ec41d2b1169e8f2ff2dccd5cbb4f1)))
(b 155
(b 157
(k 0x40572b3095c157e7c96b1d14985a027ca0a167054e4b53e63a97)
(b 121
(k 0xb31ec9529c5f20c9304994b1d3be0a23291b1cb13be0220b134a5233bdf29f0ad828ea7a92642935405033a4f553af42b602119429f282972ad2653f07)
(b 91
(k 0x24e02b34165669ab48c9f23dd294550189a6e12b59bde0a7f821652f94e51b3d50b05d46d62639de85903055fb744ad13374f7809fe233137a82c63b2b1fd3b42cf71be8ec64ef2160abd)
(b 163
(k 0x2e5f29ca3220e56c75353be0abf3d417b1d9584a5f31d4650348dba173290735c8b92f60a2dc753748e0ea7)
(k 0x2f4b3699ea5a87f2b4dd46533404f545c8b5f814b94a160edf45c82af48b42cf52654e2525fb7cad4ac404ef3dd193e48b639be0f98e9ccf55c96edd2653f13)))))
(b 159
(b 91
(b 160
(k 0x94a26e11014a93a4f96256834c4d113fd375a912dd3b4f3252599e646ce124cf3569567696e8cb34224db0b29f1b55a27e468fb151749354902c5)
(b 175
(k 0x9f70acc386564aa9242a7e4c9e616a9fa0a55a7c4b501709ea82a1eb36eb1ca92dc4a8571bc6711980b74930b59fbd5663aaf413ef536c6d56a36499024e942829c25e84ae6ee945552c5)
(k 0x958bb493fdd2c540517374e1063c6ce1335452449f9591544519415ba8bacc2555a588a495a5aa3249acd7a09556956e936cbd6296f1d)))
(b 121
(k 0x8dc54f54147ca3285c1ce926447d667ca366295a63bb44c95a8d9f26295611b3ac45054051942d628eb840b18ca0adb6293259a027491176839952f9264ed48c5998ee94055b2b)
(k 0x39a763b84fe767f7090b62c4c2ac8e8f89fb84b947ce72b21d1b41ced2dd3711334cb98f9ba8b)))
(b 99
(b 163
(b 180
(b 167
(k 0x4e99af91f66697a409b65b96aa908554a024647f28e0a76ae418a9d416528d84eca53b338b95196ad3)
(b 152
(k 0x5cd24a3384952cca54cc48d5b390d35f9727c92b29)
(b 142
(k 0x254ad1d4ab21c81094b4d3abf28c8b12abd294b32d4b7)
(k 0x2d44152b5c96aad23cb3334bf4d45695245a365992a81af4898f944d5a479138da328183fb4d013a5493e51394b1428cf91fd728097a37a46dd))))
(b 165
(k 0x385f32b374f52f44a9c28c9f29687cc8d1346d335752d949d2c509ab166652a262bb292951390a325e9c3052169ea5a29642173334b495949f2ed)
(b 160
(k 0x83c7d2f465130a9a488daa5014858a5bc44ed)
(b 175
(k 0x88a842b5a65ea17052e4f51c27aa9e252a946cb912970a562291a0ec5)
(k 0x121414f508180a8c8b374ed082a8d7254c9c4a4fe5195a829722667f42d8a76851bb5112e4a7a16c546e460a394c14e10bf7097311314ed48e0ed3)))))
(b 121
(k 0x476e7053844ad8a6fbe5373b48ca5642a3a7c854c652915956be47d4458a205db03)
(b 175
(k 0x8e82b6229fa2c140bf95b7ebeada23294054b0855f972628b70313e6398a4a97a5497227cb92b4b12dcc72f60a73)
(k 0x17ed32e4bd1f2475371da828ae33ced1b5c894ae519079405725ecace18185cbb46741457e0a33891bb50519e520f32381a372b0b63d9065cab61055bd6cde45cb533cdda6a3))))
k0)))))⟩,
⟨(b 186
(b 163
(b 161
(k 0x96c550d0869d499225bec72d451e0ea7a5e91afccf31419e7a86c448aa568898b4d2dce9)
(b 111
(k 0x8ecbd3751d274549708eacec258a8f2d41c8e85fb152ea596290c6ced0c54863a89a0e8aaa2498de89)
(b 106
(k 0x5d1bd134b4932c4b32560949d4ba0e2430d475cebf2dc58a9a95902888dec9)
(k 0xbf32425dd24593273868a2c6f648f75faac31e264492e5b9a21172b48d92d724222745103213d48954515639622274f4bd0722aa7a264863a6cb9d7edf))))
(b 175
(b 91
(k 0x19ee73151714da8a4610b415dd27969d28dbdc19e2225abf33cc7739ba29a5fd0c8b62d2d8bd8c29f2d1ca968b9d222f2dafc74aca3654a5e8b9f72b)
(b 118
(k 0x15abb334ab37c6fb9d1b31433ab673a36f7236669be7dcac748eaa6a42113692644153551484d92a712d7)
(b 100
(k 0x1565dc49aec92dc06788c6cc658aecc502eb7cee5da3673956bf)
(k 0x90d649346d2d35ccf3ec156e75f98a7d9be29d1b5d8bf2c4c533cfbbc9ae8520e339ee8d858d8ccf73875325ae62d0c17eb52accd2ed4b90a2a969f70d))))
(b 187
(b 167
(k 0xce59cfd21224ed2a51b58c5fbeccf)
(b 179
(k 0x4f463ac6459f74b33452dae7398a5f99b5f)
(k 0x4fd213dd3d5357527ea59da39df6bac34fd51563058d52e724d0d31e47150a59af6322cb31d292a9abaaa276a5e8a1ce5d8a81d58f89494b1224b7314c9535f717)))
(b 199
(b 179
(k 0x2dc7d92e7eaeccf314bf41d1504bd8d7e6298ea7b9d21)
(b 167
(k 0xdeb30df64976379dc3b59259b44b53ed6306309c77b198e7d9a2679925a966e7)
(k 0x18ae791c54f714b5d92e5aa4676ac6649f62c663b7cb533c4dcee278b631afcd12cdce0c64bb1cb7484d127ce70e6b316a37a6e39b25af17)))
(b 193
(k 0x63c1d2310d7ba2a8b9be6bb252f4c421e2e8a9626299e88a42939ee19a935461a96a3ae7)
(k 0x3251514763c1cf71ef1b4bc025ca9b8cf68a76a43111da9fc352d919254452f2244b59a88b9d594f5213ed158dd3d17))))))
(b 180
(b 146
(b 175
(k 0x1773f625415e47aa5cdf09d869126da6e549eb21)
(k 0x121564f752c4de2ea7b9cd741c5da0e7b92e4552123cf341cc96885fd8d2349d073ddcf43064cb50d8ba0e7bcac3dd431a28bcf52e12ed14c5ce13b7753e431b))
(b 176
(b 163
(k 0x1bb514b51b2b426f135d9a2629b25f993493d4fd121378b26d9ce68992b5)
(k 0x3450746c236bd79a0f31048e7af38d992326565e4bb89a5d3712b68a369ba425da0e2366ed256189aa462551bca42568991bd4d234df5e9b64e83936d6a1a26f174db11a9ec6d2f43))
(b 141
(b 91
(k 0x4351749d0f3dc3757ea7ac6ff2ecc90bb6e8ce3a93f13242156b5689b646caccd)
(k 0x11753d131517abfd2b10da79ee04f68af4e77f93ea1dbc1ba8d50d7a86a7a2eb2b4c468d0d4953d4b2144ddce5d9115e9a2ff5a86f2dc3261a688ff80ad561236f321))
(b 131
(b 106
(k 0x2468dcc413d218bd0d1308d24c815e8d164bfc05b40cacff50c6723da25e91a97)
(k 0x2f42f5fe959e673de450cff4c4975e57a5da34cd25693a4244e7e9b90f486627ed9454e260df173fe629f8b77ed442646f149567491350c3a5ea6ebfca9a78469323aaf6373d))
(k 0x11744c4df32a5bfd0716d28b321ca2e4b8ea1ff4f5cd234ddee68c6ca71ce83a36a58e74b82d61b2133c973a4db9e829e270d3f53143ea2cd)))))
(b 174
(b 176
(k 0x26ef309ebcd2e9bc8cc70e7a99a26d9932b17d549d2247799ea9a63c6ca4a429ba9a9885ec6cdd3467a59992ff)
(b 196
(k 0x242f70a99b93e8686896aa4d15014869f2310d7ba6eb1c4c37eea499b69fcacfb102a291a679b637e427dbfc12327aecb529d2b3351e2f5a25ba9a5e5895dd597ba2f1b)
(b 161
(k 0x2628d569528bb9c4c59a2637d5369eadc6d0d097a298a6ba3686c4cbea5e2e35d43662a7a26a6a42ff)
(b 141
(k 0x3753745d314852f0a94366ea5a424b8a2aa4e95350143521a7c8d0f1ba1dac968a7e9ba424861b2b049e97796e9524fe1a9bc4c2cb5d4064697a1e95840ad56590a9aff)
(b 131
(k 0x2372b3fd311feb34dc8dc8428e361cf4546d13484b227e2e5983ca624bc8d172d4ff68d6c073a0e47454c5212c91e5988ba5cff4c5ba1532315293a432b4950f4dd3125690bfda365)
(k 0x12b8da5c7331d31))))))
(b 162
(b 176
(k 0x9bc6cff0c1cae5a37a86c90c991a0ea1a82a8cbc2a6a226a4a4488dd7d62e7)
(b 172
(k 0x66994b50c95899a8da4e8ba965dd44649ce96a9ae5)
(k 0x545a225cc94c5caa383465b4549d2352dae83c5ccd3fcbaaa25a99a256df3352f34547969cb0f0a8a5e5a49498a8ebd1d4e72c40595eac65b516b8a5aecc52ddcb1b)))
(b 132
(b 176
(k 0x2276337d2b46c58d37738d725d2131cc52fcc9a18a8b9e57173fc8096abca7e6da3613a9746ca936e9323)
(b 141
(k 0x92c1c1af43648b4cc541545ce83a7b17404f7151a2c4cff27e2e9ea6d864bdea30d10787a2e89943434ff31def21)
(k 0x7bc1c5661a80c8d5143d1308dc3d019188daf4408dea896b31214a913db4a427ab1e2ed7)))
(b 198
(k 0x257071014353f64a0f232c425ab74ae1a89844cc50d8ab9cd71ca8799a90a0e63a7a2dccd86bdc4b8df4acdb25d6a44844a15ca0a8d0c523cb7cfb394215a26e93e86ad56f17)
(b 204
(k 0x10d44c7fab2869ca7aa632304fd2f2d4dd276f9caf7256898ada56c97da365262a2a5434550d728d12d55127d1b1134bcb50d21b3d3956f17)
(k 0x3fe0e95a4a89b7c7284b69f0d44c9f6f9ae7dc8d1b0a991a86959ae1a32b50c9f6f93317)))))))),
(b 161
(b 172
(b 125
(k 0x21cd6bb4ac11f278da5ea9a66ad8cea3c432c656eb)
(k 0x24e6b849ee66b2cd178594e49e36bb3dce74ac80a9e81a4a94a2ab4a8a36d014964ec72eebf90b32e9e5b8a5bae063b90946c8f4acd739e4eb1))
(b 164
(k 0x31e4eb19a7194555338c8ca626ba4a5da468ac0d17)
(b 204
(k 0xa19d7151d62374353ceb56cd781a4f2528a38c8d1e48913c26e16a969cac84a3675a2e1660ea99ce71a5731)
(k 0x1e662f538d2524b1b454237319aa4e8291b8a9d6490d38598e9aa2b5541c8da8a75a06939b62374f3ae2a2ed0b40c8da2f3171aa4838e30c681a523bc953542a9239952b7))))
(b 147
(b 141
(k 0x43d093e47cc550146507098d8d3f83a6e5192b1d)
(b 131
(k 0x5942c61aa1c9ce315380912949c686a373121a22b434a52b8d9e6f9)
(k 0x157435358524c5938c892a48d0797ca3a86893962ff435571510d93846d8eab98c2c475274aac6589f212784d450145458c34ba23b534354a4c5273e50d498aa96263d250721a98be636cd)))
(b 168
(b 104
(b 200
(k 0xb56c9c4468b2a9174853e4b705f1c4ba23d0d2c89a548428956e79)
(k 0x26e92bac434f2428d2448338eeeb06744bfca769d3c4166e94a1af9082a14a98da161770b8692908f5dc3505375ff271d67f9264495280a466987a9e48785a0f31))
(b 65
(k 0x4fd76d11055d95286c6d0f45d07454f309b23e86d7087a79e669a870b2468e90a83a8a10abb548f263891a350b41e62eb1d6a6a4ea1ab626aea85a0a8a842aedb66e9c6ff)
(b 234
(b 163
(k 0xeb1652720cdd4a43dcf25b94a428b2db0bd1e4b234a4e5d9f2549d416636524f99490a98a6a6ea24e3)
(b 190
(k 0x79a1b5cbb37d2941c8e8858b952a5a46eb08d2c8b2bd4e3544eb3690b0b)
(k 0x25eeb3dd0742c9fa328ea6e53e529aa9aa8a148da6e75a527cb1d4524e3e5378dab6a2a2a4ddd691a1679aa443a0ead87cbdda29187cca51541636137272cc8927ca56ba1743)))
(b 84
k0
(b 39
(b 247
(k 0x68a871708b759af2343cf92ec4ce3af749c28c8d98b5a49d0e79c2c2d4d98698e7ca6ea4868be6871b23a8da4e1275dd451b34e9a20cbb6d9c6ff)
(k 0x853cc97bad4f4dc35da3232a44de3af743c2ee1a9ba864a5f25b946a498f1b098aa50d50cdb0b1335a9766b9c66fa526da1682a2aff))
(k 0x2cb1d0d0a4cb1c4bd3e438e629297a7ca8a6db647cadc6ca9a4691e2366d2f45d9290a528ea21abb5a559464b74a5b6085759a331809e4235c693a0237d011775198a52829f2a9))))))
(b 112
(b 180
(k 0xb33168a0f332ac0b2b5225fe559a305256106d941cd37f9127b92adf23639a56aaa960812ca8ca525489a19493e489365fed70d34da9643840b6d491d48734c897f92aeb)
(b 164
(k 0x15b40d0b4acd337cd710b879bf31)
(b 132
(k 0x11b37c2c5396b9be839b68c854a732775d150b04ab5d6a6f9d7251fe7587fbac54a871b34525938ff465373ac89819f315)
(k 0x22adf3e4ab554eb266a896a46cd38aa16759b61ff154c4d745cf741c114e22cc6ceb3c885c0c286b16bc6d074dceb44d35050ff3e5be37ceb46d0742cd1047912df6990e419662aa9))))
(b 105
(b 163
(k 0x926ca9a8594b38c4d1261ab52243668a8ca9a7ca2a40cdd2463adf116d70ea48886934f271843a3c6744a0ebb)
(b 131
(k 0x80913311230d1cc81098b65a2529032b14a3c91a4790e4490343)
(b 171
(k 0x4adbe8932c50e4a9ac0cb7405271c6ae9b292a9a808808cf35494a3364f25acc41258e6689324576519a70d)
(k 0xbb33262bb256cd3cd050cd8e9f222f4b5da0af72865d87710339ace71cad2f6fa2a8286da1d9b07))))
(b 98
(b 180
(b 52
(k 0xcd3ac873fc3acd169b7cd70ff3888d87d120f744c1465438dabb)
(k 0x1252ed433fc44aa43fd5298a8648a4a6ba56baa1a3aca92ad47594d7a58bc8aa0a0a9afb452b3fdd6a598c3a92238902328a254a2a22e6faed1355))
(b 190
(k 0x2cc95510f289085165d66f92b85a0f01)
(b 185
(k 0x20a890ff44a5ea1c546b912859d7250eb54a1695c042b4715d8b2688b5545b30d)
(k 0xff99aed0b08f86a2a92912eb37c6896a82a1a4048dc35d67fd643fd127189b9ad2f46e2a9584560f374ae02224c70b2d99282b30114bac6b2b4d73fe1b03))))
(b 84
(b 203
(k 0xab2167f9a68d9314dcf922c5563a7cbfd2594aec8ca4a7ba3a9b88e99d0338cf97fb7c45a3a81902d7262639c68d9072155592894aec4a492aab4c935963aeb)
(b 208
(k 0x129544cb087759fe6f9ae94c74414df4a60e7fbe423d76639b2469ff030df7fa3695a2a8591ad3)
(k 0x42d0335ccd08b5dc6c8ea4a4dbacdd05dc74e3366f27ca6a92a163e51d8285da4b5d5d4e33e65231d1b4ad073e5438a9243c9c62ed0b9a9f292895c9652153033e5254ad438aa0ab1)))
(b 166
(k 0x41cf92a4839a25daea92c747934cb10eb45d76519630d)
(b 176
(k 0x81c2d2b26cad23cd7047bada67c8b1235b31b)
(b 206
(k 0x1d7038cc053546d45042b44ff5dc748ca36999fe6b9be85b64f9)
(k 0x4c53551d251259999a1164b24cd37590185a347f99a4750d46dae83836606938ba4394658c354546c6c9771d7585dc353585875c9d073e50b34dbf79)))))))))))⟩⟩,
⟨⟨(b 175
(b 166
(b 148
(k 0x18aef30d1f2c42be56c703fd156944a32bb)
(b 188
(k 0x15f0b0a95d92ea296edf3e41d4913e5a64093a3f93e20f3927552a735c2a6bb2cb526e9528ca8a7c92f3be0ef1)
(b 172
(k 0x2b2d34c4c3294b912f56da6c3ce434cb920522102c72c65775)
(k 0x1df750b33348b45314459e26fbe569040aed073bcc531e8b5d0751145da2840d157666972257754e569b6857afcc52eebaa911b459a64f97e25df278adc4ae8abaa0e8c8babc5f2c3))))
(b 158
(b 177
(k 0x18aa73a4f723cc32dc30d2a499a6971d285932a597e5b92eaf0c34b96640b5cb9)
(b 142
(k 0x9512aa6a72bb2fc2169a5b54d214955da24813e4b907ba568aa69f221572b7)
(k 0x14d11499204c32dc112f7a2a9a9515e12ef73acaf3a58e5b84ba54eb204852bd76dd2e4f918a4caba9c96e879ae29e89a68817497321)))
(b 160
(b 110
(k 0x293aaa50d204c3)
(b 118
(k 0x3dd39026b15392ccb44aeeaa89629cc3473a724997653b0c5550a4c955314f7545214548aa5739b6a2414ec53dd392c83aabc5d4e4f725d32095a56a3a91d58114e4fa15550957bce5134d)
(k 0x2dc934acc32565bbdd390995d83fb9caf27c976299a5b8a8b165631599544a9264e51d4897b8225776d2dd2d2a5655142157e5b91262d3672e1)))
(b 172
(k 0x5057662bdd2b18a5a9ae3ddd63de56c7066a54e7879ae819d6838932149534c8195b94b90bb35d2b81a1e9c8d34b43bc9769ce4d77f8c74b4c52ecb9255eee1)
(k 0x5b5137f26973035f54d4b4152c54b49a9c972ff05b9e261a0f454d6ba1e31796870c0cf72de2ae54843126dc647f2d4c77ba06759ba7fa42e9)))))
(b 147
(b 160
(b 118
(k 0x44a541872b86a7c4052a7fb145992a4b98a4ad3ef712d4a8c21bc9f44a362e844a2c6327d325b48940416602a6a730d46d02af)
(k 0x59264a957b84cd3dced4642a62a1030d334a946d2b729fec520ec340448952459c286986b9))
(k 0x4ad5e116cd5cc04e139422c9f464952cca7639b68a97212a72b1cb942d076697ef1))
(b 105
(b 163
(k 0x1d2f554cc75dc3b576869be70a572f48cf72e45da06959da5c9867899a4b9ae95052a8cd32fd2b2e55e1db271fca34350554d770b)
(b 171
(k 0x9f51b5c49ccd3b4fe0e98fbd5055196a4baec96a4e9887acc50d3a505a1882bb4b5465318f905434ed0d643882c34fe6d8de8ccfc3a5023990e37a8e9e1d30534cb995abcf1)
(k 0x2555f0320ad743d0d404974ac2e49733656f147c21d5e9581f34b43a562fabc972ce2fa5678b368220663a9e95a3e69a365cabc8b25c25e1a8c9c287b352af7)))
(b 91
(b 125
(k 0xeba6a0282a570b3c4ef45ced30c4ad5e4aa4603dce6b2e1415761ed234549962986ff)
(k 0x2167ba32bb3a4b530ce5045d171b3b57662a5622cc730ccd314a927dee82be418e829ef2b42d3e8b96e53848c5ceb3fd055d8ef22c9552d9af1))
(b 98
(b 110
(k 0x8b0cd789167b9fe53c14913acaf0cd789fe53a5641d19579d650c04db)
(k 0x3a4db434e5214913ad02434db4aaecb730c8b0af809167b9ae5da0a09f95c34f735d0540b1c177052554608182a8c951cca71fe8b6396e08180aed054ac142c786a028ca7d9af1105579467596ed3))
(b 84
(b 160
(k 0x3fd0a62a9c9f242539da5bbad053dc19e3691a869b9e21da1f7590e1db1b485febb18e8d9fe205013fe427b8266365bd34cd2fc45895c0d17a6b1e96af)
(b 155
(k 0xbb80986a32fc257053a4eb518fe7f9a63997e45cbccd)
(b 125
(k 0x176f5539c2ff05fbd6424798a1534b21576eb08ca634b40e167b9210a785bb56d7fa568aa0e3d602af)
(k 0x14f36ce53dd19384eb1763dd074ac8f27d0548495a0ad766872c652f4152b4850729640a0e90916c7579213b4e9414e109576a5e90a0a40aedfe232c5204ed36cbf485d703))))
(b 182
(k 0x20e95b4cb922c3b537819a67caec8f3349f35c1f2c781a4e459ea7497254bac202d333481514a985857946d33bdfe8d9ae83a563b5052050d34c9f2e4eb404a91ca82cae062565dc0d073fdf25f)
(k 0x51c2d2b17695bc431e065d9e25c9a60e78726e16eb13381a0e4790d3e4b934cdf43ce941d766b9e2ff)))))))),
(b 121
(b 95
(b 76
(k 0x21aa54d53d2243dd2a5994a9a9fa7b23c850b55090a659121f8db479261596d8ecb5144fd24ce309)
(b 90
(k 0x732240c24b36ce244acc9316a1c91249c848546c185faa5)
(b 83
(k 0x658d321284245966dacd1b050c760a32a940e2395293a348829c50b090911863e278da89)
(k 0x2ca14a50a1c76130d08ea15168910546e3a86a623dd093f53b7ca4627a89484a5262a1a77093f4a9a369da7e4fd3d8287b23c89a1c760e4f))))
(b 87
(b 181
(k 0x16b7558d3b46cfd294424fd8d94a73a8691a764f11b2255652a0a8084e8b)
(b 172
(k 0xe73e5030a198a3a4aa5265c1d27)
(k 0x1660f432247919c9323684a7680a0a7c9734153b4f53720a9da7b438393c4488ec1cef509c64755a7e96a4a926730225b6ef5594a2529ec24fd27b1d32e0e5a92a85)))
(b 89
(k 0x2168748c79202f724621b2b49cfd46d237bbe48507eccd632f9ce49dee9182e92a7f0a52de66568ce5f1e5171f)
(b 101
(k 0xef85845bf50950c672063e819f25f16a6d9167e9f21339597c6b13c36ef6678fbdc2e68ea2c8713d155296a6590208927a2d0339e363385ba148932ddb07)
(b 167
(k 0x4a98c508ce13e86959fa5b92a7b23404f5295e3a3c96e868ce8b0a5459faa1902769962451d255b687)
(k 0x14b498584f91a1a872767aa467983fc9d337e83dc35277ba069510d7ba46f91532f81e138ce278e61fac6a1a461849d174572248b234a1294fe42d430ba829b6958be1fccc2994a2787e6dc8d0f1f))))))
(b 157
(b 106
(b 95
(k 0x2128ec7d0b23a953f4a941cf90e72962a39c8b2963e8d8e6d9)
(k 0x11f22c831dcbf07b3394a4153d22d1f5997f0712a4256322ca58fa0a858476a6a1c5505131809b269a8a7c83f17457254598ea431f599fc47e126c9c67e9068f))
(k 0x9f849849b13f8e9a67e86596e9d2a4fd294f71074edc665a127ea7c8f41967050cb8597e479fe1a659afcf721c7f23e3e0ea82c250b45552a1))
(b 163
(b 106
(b 87
(k 0xa10f2459567b47c8111f55b9c4763e84902bd46c4760e6c956a5)
(b 79
(k 0x6ca549997a3187e05969ccd474ed0b214dd48cf6a739ca382cb4c5d99a164a9ee6e815ec71d1e4a54063eb3)
(k 0xcea1274f709541cceab2f4730957b9a6b32941052dc1cf65e966a70b339d7e2cc95284cb14eb0a3f0938c2cc9e5294e5e8f71d838bd2cca546dee8b)))
(b 101
(k 0x8f20e7e99ca52dc8941436ccb2f88fbdd15339be9d149152ef1ec793e4be2b89e339313e479284fd4788eaa53b2044f63b1b3b60e8b)
(b 141
(k 0x33a74bd0b74ea661fa4c8b1ec4585e93c672745b83a9c3c894be47946d074ea024495a5292223e31a9d528f)
(k 0x10924ca9224912f48b3f4a50f65497aa71fa539a65988eafcd31a6a72cd0732e0a8d07319d4e0671fd969308f8f96649afc7b0b3279053da9d3a02eb3e131f10c6d39cb32547b29516a1))))
(b 181
(b 85
(b 106
(k 0x19c404967a8ae699ce2adee8d94a0d34daf4e72cca58393d330514ce1283a567386552a3c5f966529634cc967f04312dce6d9092854a9f)
(b 101
(k 0xf513c9ea1273bdd1523b0709e4494a4f90e224a5478ce212a53f4bea9)
(k 0x6d2f5012cc4495297a3a5e84793f33849fa831f2809093f50147a0a0892794e2f8aed346ca521e0e0fd52aa5074253edf11e32a327a9ce9191d8393e809ee4a94aa1)))
(b 106
(k 0x2764b294424ba424e7294969b12a9dafc7ea025397e14f3384b4c6d8862883c9c54a9f1f22c8f27e92a509c63f505434393e63a1a6f96c8954fca54244a97495b4e02b3)
(k 0x69ccc9b29ccb2fc9994b3b01c6424f4ea7c4fa164086132d266994e8d14e21af54251512c871a6a74ea02a1)))
(k 0x76c1cf7949faab0f959a368187ea94e7486669e92341cef17efd4c62ab51417c9a628f1d4ed2f83889434a9294b5574bf2f4ad77c1415af93f49540d1e2af1d51c8146d2f11d7ca5ed33b60edf)))))⟩,
⟨(b 106
(b 119
(b 188
(k 0x42c67031d3d27689672b1ac18d3a48c1c8b0ea5693a4abcc1ac394092a388f28a94ea3)
(k 0x11d444f93a453e22988a38e9222149d24495b19f26f41c20f058e9d2858f24a828cde3390635d3c3463aa2dd5310d19ea3b6388a128120e91a524a879c8d2f88a16fb))
(b 105
(b 89
(k 0x10d2ec44652746f043622968e4a24f4c724a12753644c4fe11f0d38e5e7a90d455054246b4b68a79)
(k 0x7da3d1d1bca321a21b39475294cd4623b054360e488fd474e342d2196847cb5450a3a7a8b574c447cac3182bc34ba51825a8cdea711d2ea462281))
(b 147
(k 0x36652b11292c61a98a2a90bed1d09cb1e1a84a044f6524bc8186a1e1f37542e3a252b18a9b26f093a8e2a84a1a16327a4f156c87aa531548458a72938d70d1d4ad425f293)
(k 0x1835d5574544e96e88cb41ad5a4e942428e23b8b4c34f5485154a84469f2f25523425294782c69b0d48c4790b0909363a5ae3145574f296833a04932561a5684f48c446afb))))
(b 161
(b 186
(b 167
(k 0x1074354d472dca746d2f52c0f267254992448a6395a38d0a644ed445093ad142d30d4a912568a9c355d5353d5b48ad0cea4299f31)
(b 174
(k 0x4bc48e7b4510d1e52a56858e7aa7245153acc4858cec7841ccd1e0ea4f2448319d0b456a74f)
(k 0x54d3d07586a1671d3c2573149d455362a749da90a0b65097d4e1a2cf454be1290a2a85cb428f2354d4d53e2a97855c9e124be36f9)))
(b 122
(k 0x84ac5071358691b9ea5b1149cf9)
(k 0x41c793e49a9ea8aa42a6a5a7c82674fa3d750d29a86a7a6fa5b7988a546506067a3ccbe1a20ea7194a13150b36d274861214f5c65f0d48d1b071d8e7a9895a90a5b114aa0b59)))
(b 141
(b 105
(k 0x1bcc72b43789c99d26909029699441d0244467514c749a5a75)
(b 215
(k 0x8ac2d4b43d5941c24cf994a729ea6a858950ea4aca5392b50b8ab9d0512dac8ea0eb1d2dd0b94c2511)
(b 205
(k 0xf5515392054b4ac4e5498e90296a0a891b6252f94b50542a2221a9303393d2640a5b1d36d2b211291965a20d59475b70927294a96ba9f2849394a5214265ae7)
(b 85
(k 0x86cc509485114b47aa2290a134504acb46586a2284d64204556da5a4992d3a890d64f54b52b1d)
(b 75
(k 0x47465255211b2a2a7283a228109594856666a5c1d494ae3a88a163e511434854a50997b6c195214c92a21c754484c4df4356d4b73a572d)
(k 0x4a50f306a9b2639d1d4250f3724c4a63b3307e4a63a82a1e3795917cd1839cf2f))))))
(b 151
(b 168
(k 0x4750b4ccaca52ed33d7516994a3a3a99e2529d1d4cfa4c6c4e9123293256ad21e46542858bf4c54bcea4a46567a172d)
(b 119
(k 0x4d5c693cb458e4e95a2a96c2d0712b769b237946938979d52742d474e65b1d)
(k 0x82c2c7ec35070d140acaa48fd6cc742b3277aa5a828aaa6afd4153d8da0e8a8954bca352c1d6ab2d2965dc6f3065ea3c1e3a89)))
(b 101
(b 186
(b 90
(k 0x1028dd3d271da7a9f28a81e9231d90a0e8958c37946409062046f33b243c952839f22046f36e3a9ea1a28ef94565ae7)
(k 0x4c95479244890409dcce3c922424e749ca93a4434182ea0c911bd129d0911ce849d290a74cf9696333e0e19cc520ccf7c98e65))
(k 0xa19abd50d4b531444e306f19d2ad13f509091525094e962ac9129ca227ec14689123f4b1a6293a5a9573a3664a1315))
(b 96
(k 0xcf88acc891b620e6cca5ce9ea3688967150f54aa1a769b66895a0c79cbd4872b4d136cb1ac858967635d4db424ed94833c7540ace230b)
(k 0x1218ea8c4863b2d18c8a9395a8896329212fd212839940b194cb6128ea0e85))))))),
(b 89
(b 147
(b 172
(k 0xcda2a6e89c7c4e6267fa4e52d378f9f6f922685ab6a3a86849f6ef)
(k 0x6f3f50f3cc8f3fcf723e1d469165f32913744df27b9fa87a169f11d7f9fae31133c9de7fa627ca3e1e6a1a26e52542ea39124bb1f3363af5))
(b 175
(b 180
(k 0x12a3499af94442ec2c494cc848f67b966e53bc348931f)
(b 158
(k 0x14d216aea125b9c61df39a69448f0798596e1e8ce718c2b310b9c9ee7b)
(k 0xe374c14f9424435ee21afb5d622639ca7195c82ab67b88e38d0d6690d3bce37d93f5f033c25ee3d9e623e671ce0a7fd247f941424ff4a5173953782a7279a1f33)))
(b 159
(k 0x49d833348da9aaca7aa2a2294bed1d10d7f9eab3084a228e9d66e08596a3e593bc3486e674763623e27cdd5f1ac8fbbd0f4fb540ce7386a1e7a866c3d5f26d3e23a86ccc573d66e7b)
(b 171
(k 0x3ec7b1ea7d9e67f9668faa66f3bcb1829bfcf51ecdd19cf3599de6a9fca7a3a879de9f)
(b 77
k0
(b 163
(k 0x20ae34254354c7f1e6444a74251d3ce6693a8e95a8697888b8d2f475473f8259e4f913d1eb3)
(k 0x23a8f4cc12ee637a661ba964dbeca73bd5308f9649f278de6383c8a69f7c9e67d80b311a28a63719c9526e8f8f24b479ded5)))))))
(b 95
(b 147
(k 0x7308fc74d23c87b87909214f99f92cf723a7b90a858d28123a859fa839f2868799ee1e6f)
(b 77
(k 0x266f30f58ea127ca566914784a3a40a1441d174ac4d278f22233341d1d868691f552162a742c149b899d0d0b4351d1cc85969ea19a4f1cc610f24a9a46b21502f7)
(b 119
(k 0x6b22c8790b398fe319172d2144cd0782a3e8590544d0b42a1e4b0829ee737588e81)
(b 126
(k 0x2152b34a3ef93aca142c0966342a1f0707d838de399027791f46c8b23c73358573cc1413c6b3e8ea3c8fe4a90a458e60e7111acef22d02f7)
(k 0x1ee8295d3341d0b3bc86a1e7bbd42870e3ad1f3591e14c8f2152b1d093bddfa34a1e77a161630b508532848f8e96e2168e8a6a14148f19a47a16f743c8709)))))
(b 77
(b 93
(k 0x23cb4f54751320e7bc2c84884cee3a8583bc1cf5214ba7bbac7ba26959eafb)
(b 87
(k 0x1528992cf74dc733444360a8ea96719ce9584ec1d33415a27d9ee5b0b2688de434a944c96409f677)
(b 99
(k 0x32468a2e82ccc999ea4ac2cf91f28290a84a1f133ec1a25b949c682a1a45947415339b9f7070857ea2684845a151d83a16689f6eb)
(k 0x3dc216f768a1e4f3a41ee6b688962ec348b2c47923a689d626f0d7ba54a9))))
(b 119
(b 87
(k 0x6742a567bac51d23486a3af52043ec6f829024ab8c1e50a74a3a75)
(k 0x750f77f83fcdf1d2150d4aa2ca908d828e6878b63a87f9a45b424813ed1610989a0e67079408d2258de730ba2ca1225a2d0aa7))
(b 80
(b 99
(k 0x25a84444ae733d4398ce83b9c8f22c849fe7e91f3fc7382b5419d4207f051de0e7291eb3)
(k 0x38a2e1a3f1e46713c6f0e69783fc7d078e9aa3c9053dcff03f28bbceb35511458dea12148d25428a1e3b9d27b84ac3511164753a542429668f))
(b 126
k0
(b 86
(k 0xeb8ea6c7723a8f15c7f1fa4da3a428fe45c24a71bc338b25b952e714e3b8c639875c148d9eaf74d8de2a4591c4a72551efb1ee37a3a6e91e4744ce0a54a8a7ea9a8ab44dd2e9f6b3)
(k 0x8507a9a5ce0ef89a84f7424a242a2c46c438287e92cff7d9ee434f538dce8f))))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x40000000020010300000000000000000000000000000000, 0x40000000000000000000000010410014429ca050040040000000000000000000000000) ∧
ClosedState 279 (0x20400300004080000000000000000000000000, 0x40000000000000000000000000000404429da011080000000000000000000000000000)) ∧
(ClosedState 279 (0x20400320080000000000000000000000000000, 0x40000000000000000000000000002004429da010004081000000000000000000000000) ∧
ClosedState 279 (0x80020400320000000000000000000000000000000, 0x40000000000000000000000000002004c29da010084080000000000000000000000000))) ∧
((ClosedState 279 (0x200020400300000080000000000000000000000000, 0x40000000000000000000000800800804c29da010084000000000000000000000000000) ∧
ClosedState 279 (0x2000a0400300000000000000000000000000000000, 0x40000000000000000000000000000004429da010084080000000000000000000000000)) ∧
(ClosedState 279 (0x8000020400320000080000000000000000000000000, 0x40000000000000000000000000002004429da010004000000000000000000000000000) ∧
ClosedState 279 (0x40000020010300000000040000000000000000000000, 0x40000000000000000000000000810014429ca050040000000000000000000000000000)))) ∧
(((ClosedState 279 (0x1000000020010300000000000000000000000000000000, 0x4000000000000000000000000041001446dca050040000000000000000000000000000) ∧
ClosedState 279 (0x20010300000000000000000000000000000000, 0x40000000000000000000000410410014429ca050041040000000000000000000000000)) ∧
(ClosedState 279 (0xa0400301000000000000000000000000000000, 0x40000000000000000000000000002004429da030084080000000000000000000000000) ∧
ClosedState 279 (0x200020400300080000040000000000000000000000, 0x40000000000000000000000000000004469da010004404000000000000000000000000))) ∧
((ClosedState 279 (0x10020400302000000000000000000000000000000, 0x40000000000000000000000000802804429da031084080000000000000000000000000) ∧
ClosedState 279 (0x20400301800000000000000000000000000000, 0x40000000000000000000000000002004c29da030084080000000000000000000000000)) ∧
(ClosedState 279 (0x20400320080001000000000000000000000000, 0x40000000000000000000000000002004429da010004080000000000000000000000000) ∧
ClosedState 279 (0x12020400300000000000000000000000000000000, 0x40000000000000000000000000802804429da033084080000000000000000000000000))))) :=
⟨⟨⟨⟨(b 90
(b 142
(b 160
(b 175
(b 187
(k 0x5149352c9720429aef5396a8ac6d23)
(k 0x115534b75452d1154998aa897286a9a96dfc8b844e2437d122ca5a5bac49d5789e912a74b4b76297215f1b25cb9a6d8c46e9aa89525ba1a2d34d5d579968baa7ab74b42a296a3629d4d368af7))
(b 179
(k 0xf7314c7334b74ac5dadaba8b7314c7a682c5ff6913475394f53b67a8919ae7)
(b 172
(k 0xa8bdd074aced13f7ba5d2f09bb054b25dee62951959fec92d2969eea8a565caeae7)
(k 0x649ce224c94b4ed91973070a35da6e5c98a7b92e52cf72cc9739d2d578b1b2497958e73dc75225314ac324ba95d358317037c5d92978499336d17d58cb52b7397315))))
(b 158
(b 175
(b 204
(k 0x284b909742a8a1df3125d436346c3bd5742942a2aca5c9b68da92f7)
(k 0x4c5326bd14b93147943c8945430e99a2abe5c8f26da2a4498a87db43de4a4c9b636d6e6b98a2ed135d18a93a96a2a1e98a365c82668b635d4284d244b6def3d))
(k 0x9976b05250ff59a4a87db4217314958242e3e9b992614992dc89525ff5d02e567038ca6e465497fa4a98d3436e1e0a6b121cd32ccaf2849d2dccd8597246d4f11b3dd12c10c744bfd37336073d))
(b 172
(k 0xc9304e72e42e5ce25ced4ada683bfcb33dc4b50f2e55d7f942a8a565457536def130bb76a5641d8272a1e2c4c515f2b5442eb8560c3e267b876aecf73956703)
(b 152
(k 0xc108960973072bc972cc182a985a46a69326494e59972ff075aa67a5ba5e95a6e9297242d6703)
(k 0x5350729a176893067aa2a2654c0d254b4172ef899920c993b9cb934c2c4a91654d62a5a4b61e5cc4dfe0af44a1f2f3fc448b12a6da5c8892e50f35eba35cb9a6c4e0715)))))
(b 158
(b 152
(k 0x85abc972e4b31464bb0c3e546579d640c97225fe74aec28e1681a9a98a1e8cb240ff53b0d25a592e649b69890f42e9a10b29b0e7a16725285d2c1)
(b 137
(b 175
(k 0xc553412e8920585a6a153d112bea7aa6d242ecaf639665b98a1428136d0f4e5829915e639665b96a1aeaf25d762dcaf3a4c543ca1609735d)
(k 0x2bd32599e2c72dcb911f598f97592e74a06bb14b8b9fe99a3e758a5bad3d47c2dd125990f4921e4493259ba616c1))
(b 117
(b 175
(k 0x42c8d31060abec69936c305324292ee929a0d297274851856e22ea72ed3109da2b6c309754d14c186468544837abc9336ccd1fcc346d3349)
(k 0x1ff0b074cf6165bb0517081d3d5e51a6e4f9ae758579d7494c4ef40cf745c5c6167ba6ae9609f2891828c9d2759de1d2c18b9ee970a6bae2e8591540cc33e5fec9))
(b 92
(k 0xc93e4b330d1f15e6396a599f25b84322d193e59261c4c40d66978f687a367c96d30d4d64a720a140e1cdb0baae9026da9a379436330e26c1)
(k 0x10b3c46b9d2999e2c13ac2057691a8675a5c0bb01536c6b8a728786bd7d86c9)))))
(b 146
(b 172
(k 0x13a77a26e74aceb42cdb1752755e3e9b61833187836e26c13acaf09d53a46b0b2657030bb989b65b9624293a1f4cd3249d2dc8595a72f1)
(k 0x16173a17151855766242a6a8ac0c29b19334c9132c530e626dc1c314c34e96e32408933986c94ea831742a6229b314ca26f9))
(b 134
(b 152
(k 0x29dfec52cc14b0325dd657a3e0a9859ecb928dfebb13b9ea3686a0e15eff3a449dba3d9eea0a5b494352541e168ba624c492883a36a31ec8f156f22970798a9606c1)
(k 0x18b133dc1770f899e25992e75a8e57a723045b65ab4a9aab932aec4def0d))
(b 118
(b 164
(b 82
(k 0x4ad07334ff3ac2ed3e57a24619a678a5c4ae0678840c0cf130e0ec92b64098621ab9788de50912e7)
(b 172
(k 0x78aecf722d233fceb2bc74942bfa72788fa4c61e4b81a713030e9408ea2c8fb311e29795a8c306169e92ec50fa082c3205f2529421f551294c398a5a17250d44cd4b4c33dc6f295e2e7)
(k 0x4fcfcf10dd78d44752e44c5baa534c52a0e10a2e5c889629ee23295bc5274c5cf49)))
(b 160
(b 172
(k 0x408b37d58418b512e45261a75891722c9d499029a8d3496b2a299864c90220a562669b39)
(k 0x4e586591054d12627c9357986892e40b2cc8551261a5a739715a51b30d154b4ea3130746d3f3141660ee74ae7299))
(k 0x40cf718195a1e0c189a649728cb37f913315ee14b2b44c991d5e30d)))
(k 0x24aed1a54d4f4c3107528ff294a386a5e116f77690a6282cd24ae878d9459ba95e5d4c4a53b5cf012dd13))))))
(b 108
(b 110
(b 142
(k 0x1033e4c141c8d9264e8a27ac4c14e4b3b50a3293e509524e9ecb3)
(k 0x1ec08560b745117d264e98669a36f536cb3295074344954a898be226db6295e1b75d3c47546d2f519670514e7fa421066090e3fb6ca72154a57966ed))
(b 142
(b 160
(b 82
(k 0x3da264b84bc6d1345d0721c7b45aec3d5162c952c90f653a9a5a86a9f97e7b91b3dd174ba0e127031bd073d51344992c1)
(k 0x19a51aecc52fc3fd135da5cb31ca8da5a7a89ebde7ea6b042269730a7264830b04c913441cf664ce532b508b649066297e226f74f9ba9d))
(b 100
(k 0x22505484bf36c9d2d513464e5)
(b 115
(k 0x1032d4484b22f9928522505081bb47d6da1a83a0a29a58bd5074150a2a96b59032b6c5d265ea8c9da1df1341d034150a7296b45)
(k 0x3cb6d05155192d50d395070a29f592b32140e53d9128b5d97e6696703))))
(b 134
(k 0x2929722dba5193a452d460c152141c51818a95451d5825995e4ebb4993950d13e6e9325a889b750d4b95e45a425984cb04b340dda5917629c3ae1692a0a8ca3ebb2bcbf0791ed4ac176a268a9caa9)
(b 146
(k 0x35d46f93052b40ccd4348b44d072a4609ea78a0e899523ac27f1775a1b2125cf13dd1341df264a14a51e2206eb4ad0744c8aa295215e42a248b9ecb33249744df29d)
(k 0xf10a3969daa925ca70eb0c5a6899661af173acff375f2788973051f28c4b877a5c7560966dd34d6af5)))))
(b 84
(b 118
(b 160
(b 82
(b 99
(k 0x37abc0a267588c24e8eb1b0678d8ea83a0a2cb05010fe60a7c8d9268b0c589a368b857b7d1783a46649e2d3)
(k 0x2373f30d071bcbf1323b9a6264974f9924194628ec135cf741cc945ac49b2745f9823791b1bcdf2fcee4989e1bcbf4f90613e6ea0e5f13441ce72ccbc751452ea3637a0d16af))
(b 92
(b 204
(k 0x25eaf3945894e7b92605b839dc8122d19579d461060a4d6227307454a745d5e55)
(b 178
k0
(b 220
(k 0xd2af2c4250d4f71743dc9f5898a5d87f1a48b4bc1660e8127d5e550a35da0e3dc6958853e252f4e55e75)
(k 0x20f750459362e57a369ca2606749dd4a7315392ec41d02608b645abcaa51507555710e75794f393acf515))))
(b 142
(k 0x75484e511b538ca6f8fa89dd41d6273915e379be51966898558a813eb1304d28a9548da72751954f6d169aaa2a7a9ae62832c4d1b9c9cb4d)
(k 0x1471739d7d47d19455050b373b0aa697e8398a3754d314e7579743396d27c8b26c9d6e8f65d9665384fabc7d11b2a93a9e8fa80a9d156294721))))
(b 80
(k 0xc514690860aec4be26af28cb36e87babca33ac3a49957946c1628db2cd2570bd5070e960a56ae8ea248aa52c1415f2119475295ba3d8bf629e21d2a51754701)
(b 60
(b 164
(k 0x524654845517e53a142a86a6e9ce2e9461e307304c939d0b6d057974eb31)
(b 148
(k 0x4f9667fa06dd29d2b02174953a42db175823b9a65fb14414eaa3)
(k 0xf12e9b6133210c18bc4cf1494b31fe989b692a26e1b69860858c9d699525210a16096651a32dd11927d5e29c9921582c50c181966699fe2153989b869af541c519213745d2148b2cca33c6db05)))
(k 0x206e91e245946599a63ad8af539d0712b4b95e51a2e8398662c1428d03729d282a020bac17384d5014f95475628e516613ebb2ccaf2abd47541dc331))))
(b 142
(b 100
(b 115
(k 0x13d76a268c9d5052045d121455f2829f442ddadb)
(k 0xed414a994e3293af90459ae829ee45394fa3fced37ca73950a1b70341d313951544d052068ba2a8292e57a26f93aaec7f83ac0d0544d15538ff454485fe9bbe513414fac5))
(b 160
(k 0x609557d534910546264d4beda1be7a82a9a7503babc7fa0e89a2d7615f1741d92242994fd7d46c46eb683d35828508babd132ad156498a9d)
(k 0x1312cc89962c9204a11136d95658a328aa0ac50d3216da6d8fa59858e26a141e62bb014eaf7acc4ea8290a08ad54d32ca7a8ca0a7511485589b6c1)))
(b 134
(b 152
(k 0xadc2d8ad32a4b32325194a7f92e7591613d859a6ff41d054c47fa0b0354aec42dee98a0682a9240d3b47ca341c81cc54ac1)
(k 0x2a60e62c64146dd81a42779e27bba41fed3629327594661982f501fd5251b757605dc0d52b696232b7582669860c1284cb4530c9d62c14e7))
(b 146
(k 0x1e3191ea62a0e959ee0b8c5d8aa930c993ddf27d0a37a845d8ab139cc37ca0e851ea629ee838a930ccd28cb30f74c94e5497e8ab15f29d)
(k 0x619763b566450a3819e28144c3b59228cdf3a5133c576a90a78396d4055d6e9da0ef595bae94055d549013a5021db173a50198b0413161bb5216490345c7c9d6ed5f834dfeaf3bceb1d67fbe58af5)))))
(b 110
(b 164
(k 0x78a94435e27f98275a0ea30f6ed314295827f8a3306329099ae7)
(k 0x89b84694f4c50a7ae96670a4305294e708b2a57675a429e9077398252bb428cc75382eaed6a07fad5c2bb59877c4dce788c13b54b0d))
(b 118
(b 80
(b 172
(k 0x85a62c141416b0185b4cf71ce7f9ee8293aa6c4c44f02a8a4272886216a36494d2d50122c7b52c0c2654a649ce5f9665196a226dd39cbf28ddef1)
(k 0x117899465998a909c222699484e19ebd41b6e96ec150739c256c13c5bab88ba1bac190a0627af1324e725d0a62c04e5))
(b 60
(k 0x1b7134b9669aa42f510b053244844a6dba4e717554626598e52cd754b6061933939cb32c4539de82dd5e210ac925da70d04adcef13050334e1a192f134ce742860a5cb339e4301)
(b 190
(k 0x55a69d26ebd50528cc54f4e741c2e8934fd077283cb043152aa282c340c1819e2a56e8f1295717398b01)
(k 0x19535105609e281a9ae9495194b4315ca7fa0a7ba0e3953929507465e30d0dd464f5384b339cf2226854c8d29ed1501))))
(b 142
(k 0x53aa4215160eaed54aecb503bd765fa7e267f8852bc14eef62bfceb6996a9739c29cb25a889bfd314f4a93dcea1de8173b0409b035d97e609fe549ca8293ab3)
(b 134
(k 0x2bcbf042e26972bdba5294683a423fd0540ca33ad31295dabb07bc4cff4bb14e7)
(b 100
k0
(b 146
(k 0x18af541c7d4849d14a8993e09ac11ec102af4e8fac92fe065980e73ab05df31275e30d)
(k 0x3c61a809d2bb22cb30f185812d030d47a4276a2e217593bc1e662789d281175bac10e96497e7882ee8a8f9471713e5f8b160a06dd34d6af5)))))))))),
(b 106
(b 132
(b 168
(b 200
(k 0x1a4bd26a3426389b093a7936c65214e304325aea6993aac85391ebd5897639dc671)
(b 213
(k 0x2cc74832943ad4e419ee7938c236e35d94e852742c63675a026994a4da1a4293e21b1b4f5317193a71)
(b 239
(k 0x10b1d29c479064d2c49d14ae31fea19628da2e868a57193a710833c8d2262949650a5893a1fe86a027196242d44c4cc475a374121a9ea024ed64e209)
(k 0x11d495215a5611ff494341c63a86d04859fe73a0f29))))
(b 160
(k 0x254711ae3caccf74bc214d2252d120cba28a7e23c79214838d926e7286819066f9ee20dfebd)
(b 164
(k 0x38cc53f04d9749f3891a164f2b324c22e62478f27f91a1ae68cc4eb4aaf4850593b8d6329064797a1fe98b44a0a152b27ce2a5)
(b 172
(k 0x3bc7513059a56a24e86dca5ce42a3649871d65714c54aff15944d4a73bdcb10959f91e429a6498359c4794c54a4e96303)
(k 0x4c498a168998ef34a450d7a8998e859630339c12a7939ec29494a44cdb484a52c97a09581af562ff)))))
(b 144
(b 180
(k 0x1134abd501524ff4250d2944908f2c9221c9b64990a1d47728c910d18690a3f9c4f35292abb06fa05668d82cbfcbb50465104a3529cf07)
(k 0x9e82caecc72c6260710ca55093ecbb2c663012168482ca149110a38916b12044a5fe73a16951ddf62050742463ab232a94b118e83bee06124631ad07204a34a43ec72950b23891e4aac6270d))
(b 168
(b 72
(b 164
(k 0xacc1cff4854934c2957669a0e679f731)
(k 0x3e4ff0b17f90a83cf521524d3274590ff3aa7a4e9f242c7531042d053104b268a33d589e4c720e69951505693aa42564794e824efb516b3774bd4134d630d))
(k 0x4042163a539067f8811d61a593e47c90a53a925e976699a4528ce7b82e4187e5e82f4790a79))
(b 180
(k 0x5e57694c34f52c26da9b210ff1c90b89102a1a1a7b8b2429fe499b6e708597467868e642d0110d6887a489ba39389014941ff510469b0d36cb2b301ea0459989febd)
(k 0x1f7254555d39c338a229b133ca4273be416566739fe6d962839a62c22957c534591ad2cf73fdf70d)))))
(b 141
(b 90
(b 182
(b 180
(k 0x2da42bad2b3e4344e735df283d0c405227ca56859ea83cc44049d0f491a48a79b76d584914f6520babd294d324c69204850e49dbcab2ff)
(k 0x14d0857ca2aae9222ea245913142e028aa2e87a567da2683b8d411073e50a399feb71015e9d67a9ee7ca8640cf941cf76386257b034f50b4bcf753501565fed9))
(b 104
(k 0x29a7a9a46c97a7d912859cf1515998c04b7)
(b 221
(k 0x253073fd0145c4f5ea8a9f65ea5680c0c14d7dbd4ed41d1227af541d196c87fb650b80cc422abd45db23ec894551794be4346068589e7c9ee256bd3992b39d0a0f434cca49902bd4bc77295ff1d)
(b 234
(b 26
(k 0x286b33a8734d3c9135b9cf2903c97b618aa3292b64e3141899fe8a8911c4791666301)
(k 0x12581bb50f3dd133fd3d03ee9b1322652f908998a26399d64a54d1e5fe9ec543666242a464c5fe7b9ce8bc041cef942e86808a5c0cf542cbd4acf9989ee2068942915524854f4f9275ff1d))
(k 0x202e346445d0b46662928a6a02bd8a9c6d90ff7a9ce7c9f729)))))
(b 186
(b 84
(b 82
(k 0x81b1cb13b429e16d344d1d098975da7dc1d051fe91a2e7da5e738d13fd2b83a26f9)
(b 66
(k 0x339febb0ce14884aa4ff2e886d321c7aa12d91138a88999e1292b1ca198e22ad141d1320509548839ff471ac92f9)
(b 208
k0
(b 74
(k 0x13d698f484976a9107479e4549fef91134d8bac71fe63833aa43d1e662152678e83fe3a4d7cdbcaea0a7c91eb120a769c61f76d4bd0b49d038a90349d319e889a9df21f38f13cf73fe3a49)
(k 0x989747a548e69091e244d9175620b63ccc4ff1cc5f262549fe6b2b49245)))))
(b 132
(k 0x7fc4cb339ce30817fa4273bd48522e838792062692a424ebe438d526d8ba2a8548a4554092536cf258883c94e34293b09)
(k 0x1fe339e45d214f931c524f93a93a47a0ea910789a9a213133fd072155259883c14ff524a98eb8c3e5f61f71542414efb3abe55259ab47f9073e52b44cff28cbe28966b7)))
(b 178
(b 132
(k 0x8a8caad113809fe83a3a859eeeb27c21eb683a566ba167f842e2a652b54b03089699d6225fe6b9ee4e9cef5)
(b 102
(k 0x10e1289c1d4921c1ff2f29e9a24849a156e22c6b54aec4569a8094e248849446529d52d3)
(b 108
(k 0x3c9c48728c0d65d24d7685)
(b 168
(k 0x312851e49d134c712542a867f9a69e97a6394331cff2156f3c8abd3447b4d595254541d5265484b2883bacff48d438ea5e85869a0693b451327c3fe3a98baf122f64289)
(k 0x13f97c05d67ba6689aec3fdead30ca82a7aaaa6307)))))
(b 98
(b 180
(k 0x2ca3c8510a712f4491a27f90e1a3013fda67ba0a4f41ac15394c5151960e8908354841c55fe3990ad9)
(k 0x48440d1210b44c0cdb274e36ca0b15504428988f5051cd5a3c8ca1063ccc4856cc04ed1d67f8eb48cff486061ced9938d92a44091e429c65493d54513892b626085a0c0429e0690a24dd2b66309))
(b 82
(b 210
(b 168
(k 0x29d12568b20ca8916469718f20ae35c0d135baec44b1c328f2349b69eb641963a3ca4690a4b07)
(k 0x4f4ed40d0748440da67fa0f1d44c899128e9c6989ce56a7b0108396313485c60932faed6e057c0aec5d1e5572c51305))
(k 0xf5484f92270528690a6214d92aecd93e6a2217258285dadcf907fe2576891e5073647d8d26cd067b090899b4894f60292a4226b1382889d34897c87ca24494853139e3b39))
(b 194
(b 66
(k 0x54c04f5504b7495214148910548555699fee331c455f283a4a909ea80b647ca0e6ba167385bd7a24a25ff1d)
(k 0x235f280a7a8a90e4eb64b74146c8e2438daad0937c89240a0e6987ccc48741cd3c49014bcd341d1371a0a29aff3e48a9f2a956a8275))
(b 202
(b 66
(k 0x22aad44c809f2d9216919ea7fa4ae31217f92148cff7c98e92829e6e719bb6343cf7416270924695a26739ee859d62f4d37f883b749f38d531d)
(k 0x149ff891248e885cc5134bd1d449063cc25410a0c562698a020a9829ff89125418eb8c84a9a26aff80884c148d20d52ad))
k0)))))))
(b 134
(b 111
(b 168
(k 0x68a1a3a8ad449ba58c640c6ad7f8ea0ca893cca4c706d47a9422cca588f20a786d4479414b20f32744c6263a899bb3d3e51285)
(b 163
(k 0x48d1536521415195644a9b224f4941d13293dcf9095216263688f2a54a07e592b422cea329523690a8f3dc214d66741d131d)
(k 0x1b3313b42bf13224871b5d71d1178da0e91a262a494c34854f4e33b4b785bec91a268bbe403ad263683a271d42d1220f1d3ed292531342dc705042c74ed3e5124a89aa551d465454a4b33e61af7)))
(b 121
(k 0x4acc4f32b5073dc4f5123ca1b09414f9076a260e7c92b1d)
(k 0x4a4a72548f0ff949c6112d1829ee832b4b736422aff4a4ed2b6168b9f682886bed07415c67b8d919495414369125ec1d1342cf78e96eeb3e41e58e0f3294aa0a4496e6c9f2ab)))
(b 113
(b 111
(b 163
(k 0x15ab34a44bd1356a5290c744be3294b64fb048c752959a36e31034bd0629a851d63a253317194f09)
(b 179
(k 0x56d34f710a56c750d45c2a5f681a1ae30719e8f246a2a94b640ce87548f23891e58a1a678f94751329d0b09)
(k 0x8f849f74b29d17206f74bd332cc11a673b6962cced4392a53881d0df70708d52e125692a8e825a34853ed4f13)))
(b 151
(k 0x435f7032f417da6a49071d0958189548df67fa2e8eb8c3fda634d1b47483bfd1e10f314198e1625f1e54f09)
(k 0x83ab47fa0cb344c7920e8a839ceef93fd154a8e271a0a76aac215f2868f28c8d332a521f2a94350134d5a0853cc1cf7164ad4d5013fd2a404a9435c6fb)))
(b 99
(b 111
(b 84
(k 0x9e5d1c4328be1d8b20cb1b44c9e850818fe6e2150919e9e25a0c40d533647e898899d4ce34c59839073ad138b96c3a9521e8f2128d24a8ca075239745f1a50a8b)
(k 0x252a92dd1a4aa2e630d93892a3f92942a2e116eb24df60aa931fc8b2a479059499fe85848425fe711d469434790319fc792ca54a9146858997c2d9064282da1d091dc8520cd92c818dd6d9254f2a5))
(b 131
(k 0x67c4c0794aa066263a1af50b1c8e628bab2a7a2667c04a5129639c684bed050894a58e404c74a52a569c6868f25bc0c19f1d5b865216124a88ba24fb44cd942652f9)
(b 151
(k 0x10d0bee3404a91e4d908d989a289294ad2dcbd0655ec742366243820e7e592258e4d81aa0d626e876a1c8b5151d2371327a3291a3ca52638394709)
(k 0x34cce892cd0141ca321c8533d0939c71a5667c4c226e32cda6212bd418f305094bfe6295885254892b509056aa5a61fe63a9e6744ca51a033a56530b12983c248f39d173c96efb))))
(b 131
(b 132
(k 0x19503214f95a4f310991a3a898215a28f4ae068697423cca98a0444e1286828a54654a5194ae0671cfc4351581a3a719e6a5)
(k 0xad4550d44cff414f908f4498e73a1b2907faeca929512439464c4bd4552b1d07daee62899468288daedfee31023c9fe23d4931d524755a7194658834a150d474f9524c73887531c4a576852951309))
(b 111
(b 163
(k 0xa6ab4f715b2915986a0a94a3683b8c4a91eb89ee9487ac4c6da6a2a2368f4a5673cd072371544c744496e29a652b483adcb10988e50ae34a6b297c2425f1949a2690a3a8a90922652d9)
(b 179
(k 0x953ec5350a2f9f6b70a98aa1a82a52e3065548e25b85b91cd11dc5f42c244a4d1256623284fcf34991cd14298e89)
(k 0x3aced1093892ce334c84d2cfb03f369ee79a0e59a1c40e12979ee9ba4e479e64c4a923d0d52c8591849cfe664fd0d4dd312ad673ce0ed1)))
(b 151
(b 132
(k 0x41c4494a548811b61a42842cfcd308942a533151612d144cbd21c1963a98a0694923848438aa0eff)
(k 0x21a81adc41da32934c10da6a3c8d69a0698b8cff3dc1128f235a62e97a5190f1d03ccc53f688689fe651c5a6589465b90f09))
(k 0x3450944d153fc47a6a3891a71a267b95a5b8ff23d1b4a52b3dd06fb3644c4e2329076c821652d14482151289a1a7dca42e98f154a96eab)))))))))⟩,
⟨(b 106
(b 180
(b 90
(b 123
(k 0x22b072f4998d21f8ee42a5ca72ec9f13d7fa1675a0e41cff50d0b3ac859083f96c86a02799a52e7b)
(k 0x34a7cf507f9a5ea839527e9332909f7ea0286c5c24cde8592e1df0b4fa66116c90a9909ecbd759ac46dfa75a0285a96749de2a294a3f1346d0b7a87b39d134861a0f70d0eb3dba51b524f32f5fe59))
(b 72
(b 123
(k 0xff59c4d94e3d93e0693d9162d824e73cd2f9309f459765394a5313aac86a4350526a83450f65294e4f875c9d1b45d1f4ac1dcf695ccd2efd)
(k 0x975dc6c852749919c9b097a69fa35a2e25d6d4dc9d13353c16130d03a9dd0b2ed6d8494a42bac1a4518494a649ce4292e9f))
(b 126
(b 75
(k 0x1769993283aa6ff19c2ec972cc6d0b084996363da021328b7f899839e6eb)
(k 0x34bfca927c932942c8ea4fa147f26e2581a66e8547ca914d3e7f882cdc215052cbfd1724ceaa711f83a268da161ed05215d69b))
(k 0x1d6990a546dd64ba3e73a6c4b9de8f9ce84a2e2960e8da9c0ea597fa368383dbad364ca2e264975d97a152499ec811fc972645286da5c933a9523faec43532499025293a4b9de1265))))
(b 168
(k 0x282328f6eb39ca712e969028f9fe1ff45204f27c89fa5c7929cff2c820626a73f5591349b286899029984d93481a29c61a0653da9cd52ec859d629a367d3455305)
(b 162
(b 166
(k 0xe34524cb4516367fba51f4344b93e538826a936269a2a919283a66aa9d68f9fe9284f9a275e0d1b4bd07968eb3261a59)
(b 89
(k 0x29446cf2809d24cb5473a544b97aa68f2739f48f9fe85a3623759514ff4349599939405454a50d455d659)
(b 82
(k 0x4de3685cb5291013ec9473aa664c341047196a1aa2a4a49d173ccff47d1b2cce44a4d18388b1ec9739cc94f8fe05945b249b345331e61b2b)
(k 0x25da27108b539363452e5922286a168da2e99236192679493368a2f2b))))
(b 126
(b 166
(k 0x594dd712a55f5151b4bc5492e7fc4413e699e9522c9d3171439e8b27492e53a3e13511549ff29)
(k 0x10707d92f13958a69274709b4fcae2e3bbe5393acf342cff15350616aa9fe9b84d9269f1662f0120212a9f1dd1b95a72859f6799ff11))
(b 174
(b 166
(k 0x11b3447347cff25a4b94e8096427cf65292e68aa4a293e89a02097af96481869f271)
(k 0x14a5926c972644350212f293cd0b3fd07325013e864c1c9f4a9011fc97324f93bcac7f89a53a164aa52869de93))
(k 0x324851dd153a656fb))))))
(b 126
(b 100
(b 151
(k 0x10b42c1531265194752909b21c3294a8f28c7b8283db15054651b44e3a79926e90f33da8e137556368f42d268492d46d314247b4a54f629618288123459134892148ca727fa12654163afd)
(b 144
(b 166
(k 0x43c2c528fa4f92643c5449cca5299211ea54a49f2ec9389ba426d192284f9f47f23c81329260f70744d1b2050aa7)
(k 0x47c563a62c45091f4ef18afb21426e8544c932047d53a2a7989bcccc974a1301))
(b 95
(k 0x11b2162e89a2284a3a729d2f942d070791f50b01216119b9b16368e8439648f1cc7d95a0e0d6bb41d1f474939b9d2fd1177482c9951d4254e09b07215fa9494a858653f50b214a5404fb05)
(b 179
(k 0x3e97c9918c6b09bb14637ea2a349328f20a8a88a96e568705b0dc33264a747a16931fa95a0a5198a4d92645d053ecef4243151a49a3a84c544e5e649a8e958c29bbf51e67)
(k 0x9b174450542d093f44154e9ca2a88c1c89)))))
(b 98
(b 151
(b 180
(k 0x614fc9941d7742cff4141d4ee4c91211f993090afd077b8a32828651ac537fa26e9)
(k 0x416b27d09dc860a8cba525265311199aa028f8062779cc6d19215059682e32dac9647b5b53157e4afd10249a0a4593309))
(b 144
(k 0x1d311464853bd0742445a2a7491939d8a117b6a9c7d42c048486153515809d28da0f1d081538b28aa3a4748f4ad174edd305)
(b 95
(k 0xb337538fa8526e23b1b404794650a74a16fd455113bd0912e3c9ce89a2284a1677b144087ecb51d454e92ca1705)
(k 0x3f40932dc092b11263090fd7fa0284a0b1d0fd96a0a13799bf4ff4163a8490b047c96569c98a829d28abf4316db0944425d337ea0a53a12454bb7f91683c74b31b))))
(b 99
(b 92
(k 0x21619c8f8da6efd3b50926e3c88fbb51d3393a1fb254dce34651d42c1d1308eba511424eaff)
(b 94
(k 0x554469028dc7c61074c460aa2894c5df223f058487fba63a750429e60a849da23eed4760ee30f9349d285a12448f29f)
(k 0xa6c5d110c479184495fa849f2749641e5da1c73b45d0b80a36949fe9520e89a168d92b1d51b7c9fe89)))
(k 0x474ed20a7391e22a99bf423dfb058da167fa0e7684151d49c9e7fa3efd264ed255d65daf4e331cbf))))
(b 111
(b 98
(b 180
(b 162
(k 0x13368bfc23cea358ef1b27d1747d4b22408732a3c71b88f6184898485b255a2eb21507)
(k 0xcb093fd0d41c236ff41cc23fa9d050a94a8fe4484abcc505e6849ff494dce530c5485236689d605947a5ca98292adb0b279a0ae9))
(b 117
(k 0x11b3fc4151b42d3f11224eb20a44a2a75854c6ceb4c50b3fcfb09025dccef224f34de367f83ec6d373fc46eb30975bf41fb6753ca94dcf38d87b24c8f2248542626e3)
(b 166
(k 0xacc349f34436886c2c711f4b309214a90d11943186a5a56485549d2fd159869622b30d0d4f28084bc3479214b2564fd16c651ed153a552e3)
(k 0x3cbf4593cc7d4c4890db3f4f24494e3ea1495424859c684a024a9de7f868c7d1b49d373fc950d13ca368692b590793a93e68cc5fa93))))
(b 100
(b 78
(k 0x10104b25e360f6fd75889a9cfd46cf3404ea213293f4eb42d3ec513e8d9a27289b9ecfb2f4ea27e758489a9d453dd72f26b5927cb0963097e90b05)
(b 90
(k 0x990b23f8ce448c2328ba3492e468ea68c741ee0e439fe68bb43f4ff3d92e1b8fec5)
(k 0x13b4385f21cfd27cea4c81edf6a723c6b264fd42b8c1d4a72f8f60f6a74290e74a243b5324291246ab68a816d2e7523c852649f7e9d265)))
(k 0x338f74b7e9e67ca0277842c6d1342cff16485a552607d4fca48f464934444c4ff3ebf4e3226949d67fa16851de889fa3086d1ee1a1ddfe956286d1f4591c497145869c63ebf60ab1)))
(b 151
(b 162
(b 100
(b 66
(k 0x14d96a1a8aa5268a129312d85a329b823d1b2d4363694b15271121378da951e9499297a124d90b1d08f8da5284a6e8ca2a96a3b05)
(k 0x1ed2a4490b1d26c4d0a5478d66897a8492e931f45ae66978392249729f151f63621a794c616c508525c8d2c9a212f46b6c8538d1e2c3834554f49d394a50b564fb05))
(b 98
(b 180
(k 0x2be95344388b245a35091a24a9e60e47b184f32c932970ff6292693a1a8281872b1b4cd074dd1e21a8f84a3e65)
(k 0x1f50b4950d07d3ca148f425150daaca623592a748e54551e86901434794c5a20db5984a4c455e653d2f85a7e9b847cb50d08d1e65a86d65318db1418b93a5c8196ab208facc6d3f11f274ce1b05))
(k 0x46c74952b2829f49f1831b5260fa594360a8a89793c6f2347b27d8a4aac49b)))
(b 168
(k 0xc5448faacac515264e519424d153298a2fcc54c55951cfa44aa4152658aa8e9882d8ca44c55318e820b159797a809f4715651d2251914d8aa5)
(b 144
(b 98
(k 0xef07214973ec455f6c524c2c9d23c9164bd3b57c5322cd142d3f328974d52f4f5695550b3ea8305)
(k 0x3dd1cde854a4478fb05454bf0e944a0a47a2a3a489948fa0fa7b464f323d2e4a8fb41c1ec8f7497f0524ccaa9))
(k 0x54ca49f2649d28cbd2945486542d075290a949ea8081ec657fa02a51bc9b2fc9927c9d0f683a2a79a02a94ac7505))))
(b 146
(b 100
(k 0x2151ee742c9b0be1e46d2151e4dc6c236c54f8fe6484754b1b27d1e093a3c6c9b39d0b849941e65917dfa738ea64a1689a5412f1b82a167da5213e82c6d0b16c857e9f20758dc16127d)
(b 98
(b 162
(k 0x8fc450b11d24c79315ce64c3413e42c7c5b95a161172b4145f42e66d111d2c825db6592547128c532153ea99a2278498932d0c4e92b3050aa96cc239a6286a0a59d2f1d2151f1b)
(k 0x3452a4f98b110b28ec14ef434fb10d8e862c6c8b454a744c79828fb09))
(k 0x266168490b4447d10d47cca2698a3ec253aa7)))
(b 91
(b 144
(b 166
(k 0x1c4ea3ca9c852047d28c11e3986a02688c53f4f23e840ab3134753b7484cd1f0d29ce91d286ab713324b2a511e09f62c4dd26d877936755397e6889f23cd13250b07e518f662c4cfaa9)
(k 0x11352c051b31446d4afd2c4ef3d44a51532525404999927708b4da165605f52c4c4326d8a76bec3e926589464a93a24d52257131eca3539db0b))
(b 123
(k 0x20b0907e9f48f82926a950c9942c9f0ff8ea8684a163f526428a9424714744cc85478ee859fe4fbf60aa5)
(b 95
(k 0x10b358bec51a4871ec7324c1058d97cef42d8aa52c4bf)
(b 158
(k 0x44c9d28d1d3f4b1)
(b 74
(k 0x10941485bf42ca1676a3a9518a89a12152889f5174744766658b06fd82a171b044d8a953e509539fa8294605f99bf464a5442e66649f48906582c4d5329)
(k 0x7ea9cc94ac8f50d13226429da8ea547e90a18a8d2f4849faa5444b18aa3e06584a951d11d9997a54962fd82a171b))))))
(b 86
(b 171
(k 0x14f0714644962227094c51b41d4e4dca411363a9d128ebd4838ded1038a154a448891f5528e93a4a9329f)
(b 166
(k 0x113326528d9a2a91c45927d1d0793e88dda4bf549b68ec241fe5958868c754a4f853becd14249f3243457a64ab2849f552fd)
(k 0x152c51d4a747bf511424f5095588b23490a769364e829e26c53b55329)))
(b 144
(k 0x13aef17cbf2645650a458fd1d4c547932b126c42d134d8fe2267f21533324ed4254e20b293f4953b51ea908564a2644e0a83a763fa12a5)
(k 0x47c140fb055898a52bf42c91e849324e9630d04a9d485539fa5f9364c9da828314ed53a55091f4852fcdb3f50554ca4f5))))))))),
(b 111
(b 91
(b 117
(b 102
(b 183
(k 0x5b41d3d7f08d9f5091651da4adeb690c8d9063daf420cfa8dbcd13)
(k 0x3d964fd06c370f6a7059948fa524a58aa0a1ec6753dc5131292d8434a51d8aa5e0b30d1a4bd6d82a4d74d7e99442cfd8aa3af3))
(b 98
(k 0x171444a1474fd2543f5069a8b22b38d848596c88329d153663b1b)
(k 0xf606b19cfa329ecbf94a3612a359fa671fc7b46a1a11b3e92b114343ebf41fa656c9122c935145a4a263290c593eca4eaa90fa5f9263d9051f4db1ac7b10cf302dc4e668d90e79afceaa1)))
(b 157
(k 0x71424ad48ca13644e5a27ac2c953548d923a29ea68a62fd01d612b54182dc2d334ed2324d5a5994a5091347d237a81d63e5b0fd5f07f3b28416b4f1d4a52daff23688d52cea1a4715285054ce371d)
(b 77
(b 123
(k 0x474e3054e4bd1e4852129c82d9c4772141a6663b87e598ead4ed0aa428d27688aa666922e3a22b1d3f60aad0ef4be8a36a46989d22f63ac163a4aa16a1)
(b 217
k0
(b 81
(k 0x2d60a3f053cfb05549da42a46431dc3bcb26ca128587ee4d454a485d6d7748e4e5b)
(b 67
(k 0x444a742cd53f4ed2541a56a10d2a6a85de528a90aa59172744d5b1d)
(k 0x2b50d474569da3a9fa056d3ef63f8e92a694e44750b4a6fea7916a108ba7a9685ae6a1afeafa4c82a2685aae2ee8b42d1360e4e74abe5b)))))
(b 67
(k 0x14f4eca5a151314fc99dc42ced9ca3e1f8ee49cfd1fb3505b1955258ca60a1d46517794a4e9883f45ab4bf08b348ee099418d23921a752d8d6b52ce3b7b)
(k 0xa11268d94e549627a9644469e93a3a3281963ab52a4a18d9eaa29d40615fc156a0631d57f05509125e92a49b441d61a34a925ea2a21962439322670d49d16ad)))))
(b 100
(b 67
(b 117
(k 0x94a2a8d1fa329224aa0c85224a59aa64a127d84ab266ea71299d8b60fb2942e9e939fa2b5294746b365093f66e7b)
(b 180
(k 0x34ca48d20c9107b6a90646ad4d9035a64b6652244248d22d5a26a269e9127504d94a3e6f8891ec3db7cd12d96695045b2652439a235a76859be90a0a9e91202345ca4df4f4f685)
(k 0x4a4539de85bb515534df364d5445553f456a6a14f075ed4f47e228d90e6fa165ec8d21e1213784c9d4546dfb05)))
(b 85
(b 180
(k 0x324d146d532f45f2b45ae6e91aa63463646d3743a7699bcc42506358a1254d22125e8dceb070d6348449936d364ea5a8fc4882ca84958682dab43f9490a0751f964419b8ca7b)
(k 0x890ad86886289124aa84d54243aa469abb4949aa2b44317cbd324d5888539d465848ad1d47b32456c2507355fb05))
(b 79
(b 117
(k 0x9bbf4d92444e8d1a4c94347b0953662250a3a7ea1275)
(k 0x1431d3b421e0a508d6849db6710d8e8d694a0a849da3490a7b10528485cd88e9d5312850d14309bf8914a5371acbf424b707016d23378ea127e89bb25a2f3))
(b 61
(b 83
(k 0x5688674d9c794dc14f33829d223a752547d2b5099ba167b1fa84856a1475295532563af3)
(k 0x4a93321225090a61fb3746d8a4c9a242a0ea529c12c832b486278be89a0a7987d2b5372550d07d62a3a6ca128313852c3f131e4e94150920d4e7b))
(k 0xfaa59bb147b)))))
(b 106
(b 180
(b 85
(b 77
(k 0x4d50b45293d42f19c752b416ce24a8ee4dc774a5322545d194494ed275092c378ce3b9aa9113949d454ec963a922339671550994850e2509129aea1299dec9dbce6e276f3425a269)
(k 0x22a6b4cb550909c3452a53a1248b24d924c4895a1f8e24aaf4a1))
(b 67
(k 0xa70b65692a53b2477144bd09a0d2591943a9dd324291a53826a449e9a4f34a9ecb3)
(b 79
(k 0x16e2642c1c416ce289aa6494c994dcbd24cb382c92c918297a7482ac854b126489437b4ee6e7b0839b8b2689427a92af3)
(k 0x2ca0c65284d12446b5293228992378ee21a4892d4f49c749e6830595292ad1059498e25694e429a2344695087748874923214acdcf65b))))
(b 90
k0
(b 166
(k 0x2944ce029490d849aa9ed64fd1592ca520f6a124c83848ad7e9d345)
(k 0x1372f553534a53f5594a4b32b443511145162a9d2a12146729a498911c45b264ad1a62222cc92cca57e959245aa05986a631150ce509))))
(k 0x3f4fa93254672c4c521c8326411f689fc9146d26a522c44922598f64a82ca4d011271d53489459b2ad))))
(b 119
(b 106
(b 166
(b 180
(k 0xd54244d194cb4ec6b122b30a3418ea2d91a3d9224292e16c9768a9c429061648313bbba0485519664881f9d48d214456c280a22694ad2ead)
(b 168
(k 0xa728c40c3497222469165194ea907d9e8b2aea5a7ea1b45)
(k 0x10677a1a74ca4b308d25d5a418d6328a75648125cfa599654cc1a3599cc0494cb51525b45434b21a2e95150d2452d65c443450daca5221511a2a2afd)))
(b 105
k0
(b 180
(b 99
(k 0x8b19d1f20d2d2a4458f6419154ad572d695a771f339a50b046ab4b221b334de12859220ea8b20c8d244e92765241d2b3a52342da25b)
(b 91
(k 0x20cd104adfad1434e21a2f32755a359226a96c8a8f6418458f6d1244834a9aa328d62667b454a92452b2740e4b22399d5a69)
(k 0x378b63dab529115338b64e9d2832140b6d138a52488b255d154ad2d245068b)))
(k 0x32e1b293f4e93547e92a8f9aa428fd045aa5593e62228b15435fa694b82cc352347c22e668a9f29d8c4d3d5994c450b53cad09))))
(b 91
(b 117
(k 0x1f44a85b3a416d4e33a2a7d949faa9294109b7c2cd591897d35297e85c60a34a468996d4e0c2a9224730b287144950a97e8fa4a8b27b2c28ea1aa50fd5487d19d43228614a9a62aad)
(b 102
(b 166
(k 0xa29641ecfaa94ad1d0698ea229ca6b15145349094ad338ea1afd)
(k 0x8ad251319d293449d0597e94e338fa418196b323354fd1295248aa18f319c9d4ac563a6909cd36168495b94a62ed0f3919aa7e8ce899f685))
(k 0x253152f50528d392951d3b485)))
(b 126
(b 102
(k 0x692a48524652639374751f4ed0933a9c7307ecb4b28088e42853ca50182906379da47c4742c5b1bc659fa8aca48a94e4e996274de82dbe3aa3)
(k 0x1faa32a456cb133906449663a92a76a3a4c90a6391729))
(k 0x7abcc2b90e53b152b214b3344315524198e429165ebec58a1232841ac4a92cca7295fa1f4a92459623afd4546902fbf546308ce1ec673f50953aa4bd23a2b30d475465ea0d5b05))))
(b 123
(b 106
(b 91
(b 191
(k 0x662ca3f2b2848502dbf4b23288a4a90a7b03b8d22b05c3bb3a5ec784ec74e922d424283b9171d2550d0ec852f5ce6f0b3c74de5ea564752b2a57b74a925141431d42511b39ec832a60a3f)
(k 0x23b6703f59eee94a227ec7c447069da3a42cac11568e3b0b4a4ef39d2f37a5627d0d1b03f2147b0a79bde673a3e7496e3a5fc4762aaca72f32a48b3a54209d2d93ca121420e3e97a9e428fe5723))
(b 105
(k 0x8592a8ea0a6f13c84a3a958ee13319c7c8e8e26f3a463079999ed424a9fc67)
(k 0x13a8393c6f2f411d37945ce5ea2c6717a7f11d0be0e284853f883a3a828fd090bc8b1099b8286235902dc76cf0599a467f3d8cea7)))
(b 112
(k 0x7ea0cfe6fa3abf0fe12a7f1cdbe33a16933b41f4ad349da8ea86266fd2247d12337ab52697)
(k 0x474de82c7c932440ca6f9fc671f4955495a5391d20ce72a45710c951dca70de8b215420fa7f274712cc950ea4a90a94a6623a73d9c4abcd2937a852ebf42ca5)))
(b 99
(b 117
(b 91
(k 0x3ec155205f82aa61a4ea3656ccc3a8aa7493b2319c3f826179263d8ce0cd63075548ce3f3545f52e9e978af96e3713)
(k 0x22684a364896c12982aa6261534b3f93a8d088a1b294550542c852249146d3728d52a11522f89e08cac4bf3351899c24912a4fed5))
(b 113
(b 91
(k 0x13326689a8a86a5ee747d05099ca49e2c67f4cd0686cacf546c67)
(k 0x2533331d2b2a55320a7f2529599c8988a832a114263a5683b7cb6e706782acc338339fd3348e56899427692d1fc911f50507fa9a0e889668499d3ad5))
(b 118
(b 152
(k 0x10b)
(b 187
(k 0x22c934c545564435422791615a418fd2e7dc8c671165a9f66a90a354fb33943070f994ab286a8a989667f)
(k 0x111405067aad42a53d3a56b291fd19059214a524d6a21a7b24ca55695244996244751a4b32b5aa0a94c4f6b51554339)))
(k 0x674e8eab33ec8522cad256338508b63fdbc8e99d0920ca91393c8ce9322dce02ca8e0b29284b122c91214ad25a8e942849d5aa0ff0d1d46724d66b5))))
(b 91
(b 117
(k 0x12922285a2aa91fc6744c9d2f4a33d50d35442c7e07f1317d3321e2a6aab4a5)
(b 112
(k 0x28aad4ac5a9ea47c4ce726f4ad1317d5a93)
(k 0x2d4772cc4356a56cad1321280889ad61aa1049a0c6f244859985aa0c952164622a958981e745418de3a93a21cccf50bcbf9e61791616c3f53cf341c8c05f0d8eac67ac4d42bf)))
(k 0x142b309e7d9aa4554311d4e9e6219173309d3ed7755d6f2d9172350afc354bf278bec5041c74a11dd6a11f8eb2c770bd8f8eedf0918ea85667d9aa2a58a7f))))))⟩⟩,
⟨⟨(b 199
(b 171
(b 105
(b 167
(k 0x4fc27f678e96aada726fc347dc54cb494fd2ce3991d28c738c8b3a7e431ce1a6f)
(b 97
(k 0x676fa048d12c32e6a9f294679fa65a1c82a32a6a2a9e97a2dccb436aa6f)
(k 0xdebb54c674542b34d5743d3358cfb1598e9ea91a9606f21aecc755cd3334df8c8c0a1c6f0fd5712933b1c9aaaa948ad8ea62d9037da57194a2a98821aecd18eb95d33f)))
(b 161
(k 0x9ec6525092ba6e2919ca7a96aa1454cb0675d952659a61d2956288ac953183d3459e4a8cb7c2ece59f99610ee955c6f204d304aba61a44b958a2ab154354b4f4a5bb60f29)
(b 112
(k 0x68c74e92054d102fd232d92dc3662a8e9da3f5194551d7490e95)
(b 98
(k 0x4f92a6999e5d9a23a4b515cfc31d3e4aa8c38e324f62a768871bcb58e9257ec1c50872d35d28a9fa131438eee90894a9bdb2c5)
(k 0xbb32d6741ca1344ed28c7492a5b9a65d8de3a58a6891541596119b8aab3f3153343d073b50597865c74499965d9566899a7691d62ba4d318a379a26698e49c669689)))))
(b 123
(b 167
(b 141
(k 0x1294c50f29515464fd435250a598a528c82ad0a5d1d4b52963b09)
(b 176
(k 0x16b094f4892f4ab0ee5aa941cd675991d8497a6f)
(k 0x1314342ee63094bc2541ac964c51b4fcc6995d99614b0d5acf41bd76559fa5a85acc4cd32cab3b61329052cc50d5996e8491d2956a23b31659fae5)))
(b 179
(k 0x126bb334e515b729a61bc775d9571716a6685ea55767ea3cdd)
(b 191
(k 0x35856cd27d4f4dc5d8569ba4cd313d0ae3a979cc4984e25a3c1fc6f5db744dd26219562f8254de3d2a4b62054b254e717)
(k 0x13f31aec9f14b4a5518b874b95299f9ba6f33431835926bb37ccda58cd4f86eaecdf334673943944ea59673f37c8d63))))
(b 179
(b 111
(b 75
(k 0x952a5593f4c723a5492a379faa52d4bf094c1d2a8bace5b9c662bec4293309)
(k 0x4c8833f5f644aa42267a2528b91e6320df655a54a313222efb4f4c5294bd28425299929d2ed14b1d23d2a8494b3ec4157a7d9c66ca52e9424bf54a1c47))
(k 0xee72c24a545432dca5f96a66cf4bd212254cb5044a9dcb792a62fb))
(b 167
(b 203
(b 75
(k 0x4c5f68e956cf3f4df06f8c9da9f9f66f96a7e8aca62994fc1d612b53f437b7e3abb21a8ca528e966bf)
(k 0x132bb2ae7b1d395174dcfb1f6869da8482ee125d8e9fb290bb5990d33509204a54c9297e97e659da065b36530d45df687))
(k 0x8ea64ab3f4bf45498a4a424ed94865c95f68a859c96df454e51196ca2a949fabb2dccf2fc259325a99e0e3174a576142435f96e8ac24496128cbecef5b))
(b 203
(k 0x18d77174fcbf129374c54fd7614b1723c74b14bf728b3c5d097da1c72932379963b59a5a92624dbe5588cba5f667)
(k 0x27e8962a125f966e52f42fe2e9f9f68487dc64993e525415294247db2cbf43d6d8b))))))
(b 193
(b 167
(b 203
(k 0x295213342630952ab2a6a0276cccfd21288a42e50baade1276a4329)
(k 0xfd52ccd152f458d166994a4a952bb19639b34449da52aaca72e27bb0e4267e334bb529da0cd4aa9529424bd53858ab263a7a679caa54a431e225b9c66ca53211293958e14a435d96e90c24ef5b))
(b 159
(b 203
(k 0x2ad966759cbb22cb529a9496b172fc4a97645d0d1ccde5f9273f0675597ec5)
(k 0xab659bf2142567294379be5a96e6799a5f88b59c6711772b2ccf2fc2ad96c543d6cbd06fc9a66b38bb222b392a6f27e7ed1))
(b 117
k0
(b 217
k0
(b 97
k0
(b 131
(b 183
(k 0x1524aaf4bb2b217a959085da3cc797d4c60d0e3787625a1252886b1c5cc18ce378962f49548506043849b244b1ca9344bd555173f)
(k 0x12abd222a9434813b42957623b310fc815ed4c12abb2d4b65382550edf39c5c2f4a74988612a84b1c4aaf4e5344e604363c2521222bd345173f))
(k 0x16d1758c9f3346b19c0fc6fc184f3f06b499162d886398732aa54a2239e0e7e3954b5541beb6bb2f62f33)))))))
(b 205
(b 171
(b 117
(k 0x13152a5474a9672ca53d48425457528c71b5960ae40a949f224cb378378ac732048932ca953a84bd07774874a04a543a364f827b4b98a252f2f4ded9)
(b 97
(b 105
(k 0x1eb3502671dc7305da648d159024a95c19afd529024c95a5096e6599e5ea1c4a8e66f)
(k 0x5dc84a527c811124fa4255a5e1262ba95214a942c704ab7cd9286424bc95394a121cab44b2c6f8e66381bc6ea5b7d025590ebd))
(b 197
(b 105
(k 0x8c97a5d8de0b8ce871dc4a8363785ea1c951f9cc439761f98c9319a0d8e92ecbd4394a498c64f96a33cde6b1578c81f927634349f9aa62232919ae960bbb198d5527cc74c5d22b)
(k 0x94ba58f3d394bb10265a6248d2a31cbb8cc8406b8c85c734c44f1dd8e5d9a2a512986ae22232968d838cbec446621b3311cd2a12ab29b23f29c6ca1d52bd))
(b 207
(k 0xc71424a962394956596e5ac84cf2ec284ae5da944f5d259e6290a72bd0a6c6e6286a22fb1f61ac9356cbd9a8bd37831ce63d2ece524c3a61a378fb98a547e177354c5333ed2132c56b3)
(b 217
(k 0x455214bcbb3b53146c496a2504a74c642475213b69623ae932d0529cfd4963773037cbda2949be252932cd4f63)
(k 0x11b4867a9aac6689bf734e4222b8cc4e9474df436e74b0aecc6e25da5223295b1996fb))))))
(b 179
(b 111
(b 100
(k 0x94a25094bcfb0fb4bdd25fa1253c149fa5e91a229cc6410a991d5ae72a524a5f65294b3ed534bdd3310e5254723a88a3ed7e5394b3d)
(b 90
(k 0xa6c6422652f93f449542949fa90b1c768f2beaba44a52252999e888e94ed62529749734cd15544e54a63b31)
(k 0x2653133cb542484912c70e3988b2508da5696e51a12448fb395090eea323c4496e84be50a13f88aa63f28d8e8b)))
(b 131
(k 0x27b113e44a8ce479f2cd2a4989fa23c11e2998a548354c718895a5b8254566f6caf4a9a52449fa116a13f4a71669a0ce99445b2c7)
(k 0x45996b99cb05464c5494d918a6697af9212949f68cb1c6689ec14cd4ccdd466221baab7c89e8fdcad1)))
(b 159
(k 0x6fa7e92a0a999f68706ec366672a3233ace91b450f0df6e85ab761a729f2b388ebe50d56ce59f9f74b)
(b 161
k0
(b 131
(b 183
(k 0x11a4f5ecc4854343b74654916bb3342961a8a84aa4ca590d4c5e96209590cc50d2a576435293f58edd14d909f26267aa5966167214f4b786a4b3f)
(k 0x126c72cc3f1761775952d21334d11da7e85d52b5f88af6622ecb386a3c29667cc622222955d88b434fd63b7490a0a869a294ab2b4a233f))
(k 0x2a57694a3c6f3350d454e52aa5d8a5aecdf869533f07324e2255886a55762cc21ae52f96639a4d1109c9f1dc2139b98a0a8888ec2555869be7e444b50b637952bb495056eccd67))))))
(b 217
(b 179
(k 0x4d5153a4515969cc1507145b9a0e849972516a7494e3988a94f194451d4a8f741d973d1715d8aaa3b0b3eccb344e511d3452a65cf6e63b51d27c954660f31)
(b 159
k0
(b 171
(b 203
(k 0x4a483a4e94c344a4b353a3a6fc64446a68e99620371474cbb9852c0499224fb32e0f31)
(k 0x22ae9435054c4296aa6fab6a69558681fba4cb3667a18a8735e63274650710d4653e2ab3d464c5439ae366c65da625551d4f60f3f))
(k 0x1315aca74542336b98976465294256b53a3a495192eda33f05be3ab39885d94eb33463265d2d53))))
(b 211
(b 167
(b 190
(k 0xa12049512a658da6ca162fcf48dc8428622449974b08143c2412a992255933ee2fb0aeb78de07d964c6a710c0e30952ee2266aa879fa1eb3)
(k 0x87599968cd549ca529fa328088dc85093ee4a10f2342ca719653c6e7ac71f691a161330b48e968482059e37acca52554f0d))
(b 172
(k 0x1b3879fa469789fa96967dc2cd73dd33)
(b 190
(k 0x1f71b63c44566979f6a58cf3f28cc514b63d71b990e2234b46d8a4fa7e4fd3d46d9f486a70b)
(k 0x33bdd0b4649ea36a3314465b272a144f4bba998a9183e637537b9464952f49d534e54b4fc1ad1b4a880ba50265cf616c7))))
(b 190
(b 171
(k 0x2e293cf5213ec46df690d4caaa0ea6cbc1f78f33a3a658cb2cc6b5188162a0f4b)
(k 0x9e91ed748523059a9e669e9410a799c7696a9a427dc1d274bc8eab225551a5a5e254d132c6592a899ea6619c8132df71b))
(b 118
(k 0xa6c2c8d8a6cbd212cd5385c95093e4f72d66b94e0e94aab325444cb85888ba4cb41d093153f29e373d)
(k 0x12f4fd050fb4bd254aa0a65905254873449f204a79e9ae8512f4ce4a9e9caa5a3241e7e20ed135d33097ba54a7e9968cc2c4f59683a7e97c6c9e4f48132cfb52d2f4650b55)))))))),
(b 111
(b 100
(b 85
(b 180
(k 0xd121d234dc4dcf693bfc1de4e3a9565f9a23186e0c7132f48917f93a7e9b9ecd5338453b4ad1347536cbd3550f4b)
(k 0x21cf72f2f5133ed4b3dc1dc962f83dcdd4e1b97e6887bc650d4a50907b428ca72a530520dd45edfe53a0c212ed3d9aa7d97a99))
(b 67
(b 203
(k 0x9a9f719435514c53948415b398cb6cfd0fe8cafe4790ed310991a4e90bb450eca72a4e0b593db4ab51a260f672b6ceda78919ec8718cbfbf8e54fd772fcab5ce6f1d)
(b 161
(k 0x21ca7)
(b 175
(k 0x1469f58d371379ca0a8eb6c3154e2da629ca762c6a79b9464b2fcd3)
(b 77
(k 0x2da9c5f5cd0b53d4308c45eb68714f85ab62e9b62530b21ddb2314643bfcb1a463b90e6d9a61095392a6a92e768e9ff37)
(k 0x76a1c425db234fd3b28c426a29fa426d9a68ecdc17adb438563fc56ef68ba4ea9a1cb66a94623a872649f2ae6f9f14f28cab41d631f9a2ad851c2d3e084deddaa996d4f4fd0e5f)))))
(b 97
(k 0x1fb6c0be7bb1a9d4b294ab27d0b01ca7eb67f82fc4c748d62f8c27b1e49b8f23fa59dc44d4e74853c16be528ada95095eca7484db44d1d9b81da23266b677a59132949ebb64657)
(b 61
(b 83
(k 0xa510a529ee8ca0e794743f4a52563abd0a58ea2a97aa676a168bba46d95b5ed2742cf62951ea98b2d6e2f05)
(k 0x62c8c3741c0993a54a579ba161ca7ba59dc8f08f1fa9652d3741509364f63bbfc52d1ed107b6dac6a7))
(b 79
(k 0x14e3da762b0a53b8f74b2fcd13fc870f6629fe439ee35843c74fd4557a0633bd2e2627e87344ff82d9c112c52ba9652a7e4387bcecff29ca152d3f474f62860f37)
(k 0x571dcd10579d8414f63f7fac64f94e68d9c0fdfe2b8ee359a23fd1e2f6ff3dd3c3d9eeb189d9ec8364cee9f9a68e87e11e3ddedfe6894f37))))))
(b 90
(b 180
(k 0x4fd9a9b964a1113a6c2d432f49094a8396a749222b57ad127a8c86db34e9214b5a1845a84b55453d4a6623dca12d4d14a61b4b3028aa8aa8a425a8b9d152152d7aff)
(k 0x17f4340429e6e909fa86a1627e7d4a53b29cfb34e460671186ee91f5213f529a597e17b157fb148c9d286a525fa4a3b9a2729fef72468093d5b48b9089ea427b295298697a29d5f2f64aed))
(b 85
(b 163
(k 0x1052646d5d44352151a2a84a4c4be1a90932ed0db9ba9ea890eb7ae62a63f979772f4b54de971d)
(k 0x8ea9cd1132368878e8ee6898417e8a33b166890e2323f21c9328cda5ecb519cd121e3a85076a3aa32d6965390e68c3417b51a4d4e438da4c88ea84ed1da8e932770dc87a59a331))
(b 125
(k 0x4546ab4931b2859a2478fe43a949907727c4f1fc671a4939ca0a0e23b9fe859ec9350a121fe9924c2fea1214912b5a22967f7f926859ec8327e3ab5)
(b 97
(k 0x13f52a6f5f2d4991237694a428ef3b4741da57919d29fa628e9330b)
(b 121
(k 0x973f48c670afa12779f90e839275b1876297b61c874c67e83c2c19d0e418566289fb1c912d4a559c9941c973b)
(k 0x4dc3393241cec9329d1d42ca794e9b86c9dd17284f73147b98a769d33b44c48e7262c2c8617e91a9e9babf391129fb14f742484bb4cec7)))))))
(b 113
(b 99
(k 0x749cc9d09dba54f9592676a0abf98a83aa44a8ce3c8fe15a122750711315a34e9212629e5525f4dc2049542890a2633c04cb3a58e829228eb542a58a409da9ca0a8e926bd)
(b 83
(b 112
(k 0x2dc9524cd331d1d0ed4aa1256a3aa9)
(b 100
(k 0x38cb72844762e768f74745f9fa0e42c241fb53339213dd19454e60be8d28516fb)
(k 0x434e6adafe58bec12b21809d2d5424509ee76a3282a760a5ca4bf0d90a2a7fa3a10b3b434a1a971d3dcff848459cc5ba3a45a14612428ebfdaa9d)))
(b 123
(k 0x1cb0d2d4a9086a0e9d458f2698fe4985f54c244592a47926bd)
(k 0x3ec86a765a97a1428b2c4d3a599c572542f562ff0c515e2618ea1142a922c9d849da5b92a0815099daa0951445f63a3a5a96f1311c4313180889a33016396e4a9ca489164eb56569f))))
(b 117
(b 99
(b 180
(k 0x11227f0561c74c8d52e54dcff294bd)
(b 191
(k 0xf6a9274c7254cd0cd4991e2b8de3da4a8b844e12a92049539dcc2a4b63f849ac59a1524b17d4723157549465e8424f6a92549f3b4932958f3712976a2a8694aff)
(b 59
(k 0x12ac718e44a4284946829ca7d8be3a4794253b53e46485099baa4a5)
(k 0x466c72f4ad254e4638df233fc28d5266a2e212a927ca32f8812c4b1aa4a53984aa770145d2513e4ac64232d754c25299b9ff75))))
(b 95
(b 183
(k 0x84a2a2b9da6d4cc834acd3294b7090aa443334da2ba3a6996f4fd470b07d9895a20cad638c26c92a8e9224e96e07b3ecdd1319d52d7)
(k 0x4acc7424e534d1755d4f09db35622f9fb733a4a30435886e1a672aa4c748656b9aae1633f55ca5254e51bd75475ae518e926a559624a95b159dcdd0b))
(b 87
(b 100
(k 0x3a5374850507b25ceca319c1fa8d69a3a49a46558ee1fb373a4ae9794b4b4543f4cc29495b29214567614ae9454fd4654b485b2ff2464a9094a4e53e8e6d7)
(k 0xa332cab254d73fca511d519628a9a6bd))
(k 0x7d1233797a951dc9d03bc266e0be4f137b98bf231fcc2a903bcdd527f9faab))))
(b 112
(b 99
(k 0x2b5094748711d3088ead539519ae3c9fa8131c809da8e9267fa54232a3829fa83a2a6b92a909da16e3a21cd71d46524ced47612a9)
(b 123
(k 0x2544555a529fa12aa92b46f69a4cb5)
(k 0x2a5b2ab31c950a33389e35d526992a2128e926a34ecd9255fe8f0475fa74a045b9fa3eaa5095587ec5525485090b7aca72ed4649d9a67f9163a4fd4550954c142b48f7f9526a9b2859171d5192a87)))
(b 118
(b 99
(k 0xa117c892b44fe028cb543a62e50a942947b4fdaf093b4214d53b4e998ac6b99ae2530d404d73b55a950fb86a2a849dacb1b656a726b8ad354df4994244ca1849daa9)
(b 95
(k 0x6da8529364cb3f5091429aa528a996849ae265aa7eac4958506bf0d4e51589a529b8959084de4298a4685aab016a8d73de12b510d74a2a8c818682a6a6b6946449c54e928e2627ed7849daad)
(k 0x14d26769ae84a2aad1094c952509154a9fa106674dc3c8faa9334242f7338868099a951da84b2d1504abee1a7ea728ba528aba50eab)))
(b 106
(b 123
(k 0x21a2c8f29c12a4f8e8ae3b8ce2150d52d093fd162c65d212e535c8ea554e7b11d429427e952212b73f47eb64992a43651f1d45a94d3)
(b 121
(k 0x8ea2c0e37d88d024a8e6499ae35d4a8f3544a824d47014151d41d096a9ca86883902a1474e535d0524d4aa713faf8d74761283872c7509095cc4ae8eb64a352890a0f013a509475aa9f)
(k 0xa30a58696272a025482c516a135e12a734c4753b42c1d33b82b5482c253e285054749d9428e9ca58c2495bec515252c60a8eb554ea59fecb)))
(b 108
(b 97
(b 83
(k 0x1aa80a1a84aa242525436527faaaed484e503947b4b66c74fd4644fc8b42525679ca212cf4a4ed659fa7f9b705)
(k 0x37a160a7b24c11950a14553d9263ea4244b3c2160a458ee5482a59f054755548d027fb549f))
(b 121
(k 0x45a94909ae40916e52c53b41ccb13345a7e7e932228b2369968ea1252902870959168732e76044b5d0249cfc428b23b9972b7282054b554a5194251d32e0ea7)
(k 0x29c1ee7e4a8de3b9b64c94a36996d1354395960f27b234d527c932b48103dc1612e55392a6c845a950924d212750529da2a9)))
(b 121
(b 95
(k 0x19c9342c873dc9da7a859d286c142631945529254fd4367e91b5c48712a8a62729267e9b68689aab50d10b314f54b2b)
(k 0x98a54da86a122fa56930a34aca14591935d154352a84a1c226626aa42869f684905425960e94066272caca14352aa7))
(k 0x2a49f43c144742cff34c21612a728421272a52a7212679ca873fe0a8a9faa3)))))))))⟩,
⟨(b 205
(b 117
(b 71
(b 96
(k 0xad3989e894bd0d2151310c9503a8ad3e1f8171d42b03cb61989f21a5d05)
(k 0x202ad4b944bb4153d032a5d5a8e90a889fa7291b4d32c05944ab4cb7a92b29095759928692e5eb641d6896397a03ad5cb236a5c8d47531204a75699709))
(b 99
(k 0xfcce52942648425292c92a8d9d47115d2e5b17694a1263)
(b 120
(k 0x1cc5b4242250ea1)
(b 134
(k 0x2ca948910e21a12318ae39a340eed9218e656844a1c653646d1fe7a93e953587a9fb4d5651d414d90ea4091a52c24b29701ea250e2793e318e6164870692c96c6d27c4f15c949ea8294a429ad2ea1)
(k 0x14a6b225293642251a3590e6394a588ef0912a0ea6b4b97a758ee5893e37)))))
(b 97
(b 96
(k 0x2d4b28121c993048905695d0243b2ca7)
(k 0x37b24c725413e894c9b256819d1329364b353a3411528ab4958687abfd124c8952b46d3b5094148521d962541be02ad17c895eb7c102395689a538434de813890a6c8ee2ccbd3252ab5))
(b 157
(b 123
(b 69
(k 0x424ca994441b0dd3145412abd2652e4e9bcdb042b263a88a4a9ea12b5)
(k 0x2cad45692a44aaa4e942a588eab4a12552e6f294b308d5988ed0d2a2790a132753252e52942632a49f14b5a9424b850b2cb552e7e15a5f13485274652226497a9512165a24de73))
(b 105
(k 0x33ddc6f0ce2b82c8cc5719cde1bab41154b9bd125aa7a509b265bd431cde6d996e3)
(b 69
(k 0x8ad3509364232c72f51222abd31d31244852055a4e87597a9731d21444fb2852a6f065569420eee331cc98c92a3ad7a72a649a9125ea126ca4a60a7adb0a6d1e2a9e9b298a0a1eac9425112863ab5)
(b 132
(k 0x64a24772ecb532c5e992630956597a5a9cc165764a99693)
(k 0x2f4970ad7f9152d4351bd2e5b17a5a9cd2113c6332c24c9936c73449960592252f6d47463264a956c245d9323b9825a9b6658b53184485c7738ce6a1)))))
(b 187
(b 105
(k 0x10525cff1e4a1234b540454dbe33996719424f9a215c672f52f35)
(b 73
(k 0x142fb3441f695948b27e9b2a993e759c66886c7ecfc4cda2659921964ac35292247738df6df)
(k 0x6595dfedf304d93441642f648ee339d6719825e8976898c25d8e7d877509016c97a0cefb0eec92f5be60864a5c54cce7195a86992fb44e5220a97485a25b)))
(b 67
(b 105
(k 0x394df1525e93253a5c3f4875692abb13947696b50cb225ea7e92a0dedf10cfd368aac16224649543cfc24cb23c90e5493a4f9324a84ab1cff3ec3ed2a4e9ccdf53)
(b 161
(k 0x15abb256e26b32c17b55a9b7d1910db8a368cc2413d3a9538f5345bb190d1cd5518ea635a8729)
(b 168
(k 0xcb36d69565193942258e5d96a3b91a6d99627c97274992c48d126a72d6f7794fc2249735863a24cb499b42b4d6608e21ad7687)
(b 112
(k 0x344235fa8905ad3526439126c91aad1fa889a2769ea95)
(k 0xc73fc949fa609967fd2cd12ed0112a7f97668a0a6cc84b50dea58acab4953f5414451529d8e6c894d654b10e4c9acd15da5c32e526fa3a80a0a5da324a9b313)))))
(b 197
(b 37
(k 0x22473404431dd05105568ee6598c9520a398ee7aa96b310556a024a96a5d54b7e9ac4350559a02399a215b053452e4a91b114246096635a0282976658599dca725cc6a1)
(b 47
(k 0x285ea8717c9f0cc2b52e5d96a3c90e15a9729c9532cd137a4c2557a4e932429420eabb29ca14b966630995d92a3796a5090a6b2428497a224ad194954b86b4258264884b2cc141485325a273)
(k 0x2b46e60a4ccb2ecd1284771135691250a1203d84ab49564982689ac3461a80a329ea0a609193448784a2673)))
(b 37
(k 0x1232d4df3f4bd3b45655a65a425e96628713509c6f522ab1888af4a5284b39c8256866f24e4206f5db44a1565291d4ad99bfc26371358e6aa95950cbb38cdefb)
(b 73
(k 0x1425a86c1f6ff508be6f3f4bd2cc265f64492a689925e962df)
(k 0x792cc909963c9665d96a12a6f1e4f51d4b513d7a932846b0876f8d6508ad3249d3496a2b57a17a93688c73ecbd50ca92267dbfd2a5b)))))))))
(b 157
(b 190
(b 132
(k 0x2d4f506f4a96b3d214fd4649faa71314a5ac24224c52f4de3c9326d9ca5089565888b456b4b)
(b 96
(k 0x12eb51e519424db454569b6429ca65a241cda284a363a95a71a64a9)
(b 168
(k 0x75569bcdb32cfd294b5)
(k 0x3f4e52d44a95a7e9c74d454cb2dea1b5e3d4e34cd43474de95c5c22a6f5699617a897a9fa232c7264cb71acc296995690a548f2718c92f52152c972a52a15af54552b52d12d1))))
(b 180
(k 0x95284ad2149d2447fa2612ac92f686aac541d52e649a23797a4a90a7288560a64508d1485132cdcaa4b2c1ea39d0cde0b3a19bdfe8981fe6f68d0d134953d4ad1146d2e2f2c94f51342982b5)
(b 210
(b 120
(k 0x92ad499224284e69520a852a493)
(k 0x18ea125aad4453d2744651168aa692846c64a1719ca8da6438c896395a5e952609a284b6c96a7a92a0ab50f59aa228da7238d2b54d55092aa8f254b451b96863a54e32b472a264afd))
(k 0x14d504e3abc553548511424f548c1c719a6a6aa0a4288aa67aa133f))))
(b 175
(b 97
(k 0x55d3f0855095a539bf014a4abbfc3795a6592a2556a0a76098a6f50bd46f8b521469659c705)
(b 73
(k 0x129a9d8d4b0db32c3695a0abd98a19d013fcfb4250537d5c5aa0a233094add6a99192d51d32deb3f)
(b 229
(k 0x1fe5b0948e4b31b5ea808f593a226f99d0910d4050937b143f071886159bc6780836d34cb47509056a17acfd2b0c61292dd4cce868296672da9ca11424550d94aa66f32d8afb)
(b 61
(k 0x3392f7b065bfca7a992e82886bd5153ad014250550d8b5706f86a0a848a9cc49749deb17)
(k 0x3799c97264a72cccb4ad2f13952dea7dc5c1bdea84a0a95a233f14b339054a447686adbd62e7580dea19cbd50542411b397a92e95a2282e5e7e43)))))
(b 187
(b 73
(k 0x1410ff3451dabb0ed786d2f131809c694a0a0c9689c6fd28529accfc2df0d54ce37d9d66897a90a7e324eb064b8e7efd065dbe1a949c6fb414ffaca3adf)
(b 61
(k 0x1650ec94f4b1484c110cbd0ebac8df4364e50a2eb78c968a529714756d8755d6f8692371a4ea989719d171438adbd5355e52fb)
(b 49
(k 0xa1429528e91a5a833bed0198a4e9b11a870b36593e7598a7725e5bd2f98a7e8ea4e97)
(k 0xcee332c7727cb53444b314c93042ccee6492e6307ed64c6598ce04dbaeb264bf52e9e83ca9cb3284977d815dfa7dacc850b3324ee4b98c577f))))
(b 163
(k 0x3af5ec7c9d4332ca48ce39a7a1969518cb31ac73435f7534bc988a5a9d5b4cefe4c65e8e8db12e4e358e6c524675a1a3d4a154e3a534f54a437edaad2969ccc65e234a12d50993a8cd1)
(b 151
(b 190
(k 0xa5a12978862eb094552f38cfd4b4a94067f9714bd798a8396c5bd4737a9633aa61fb4b4f4c94246c9ea80a2a2966b84e5e7e731125098a93996648cb4252921c8920244a865ea3)
(b 185
(k 0x6716c63a033d54c852a5550cf0d4950510d7e942a3)
(b 180
(k 0x13d83d34db48c218e68290e51b2ea4921415194f6f33f)
(b 209
(k 0x5fc734d42f34d7e9bf193b5014152513f398ce4f94a43c353d11963a7a0dead2861aa3)
(k 0x27b4d42541494a1046994e662850c35415192e54cbd53212aaa0a54a5aa086da24732b495087bfaa4a1506320cb51e2c4356c369977f2d61b3f)))))
(b 199
(b 190
(k 0x19c4763294a126ccfcb51758eac65ea13174bc2da75949228c9ea8d883c255345d354a4cb869c6fb)
(k 0xed465293d46f9965696b05097ab5be848ad4256a918415be5adf4714bd970d13f8c864d4d474651712e5ecfdea62a4a8385acfcdf55d7727ecb2b4a338e0b1d))
(k 0x7ec34d13d52914d7e9f680a0a4155214afd2d4a386d643ee2e68a6a7aa22949c6112f541d4331)))))))),
(b 115
(b 142
(b 165
(b 112
(k 0x1354c499bca3226e95a6379a6a8a5d0d63e9528a8c27b91607f4d134ed4ca34a6a3a9b9fe95a32a2a7a75)
(k 0x4eca120e1a7373dc6f2043de6eb9cfe7a7b1da9f89fabced859b64cced204db958af7f887a66994fdeeb346c98a668d91e9d9ae5348dc64db2d5eefb))
(b 172
(k 0x12742d074cd5f7146c41caf85a667cd1c45d5e83a16ed474b49334754757a5a628f2ff131809f2ac9b67fcac5667e23699564cd4dcdb05957a6eb5a2a3af7)
(b 137
(k 0x5ea5687c04f946c6da7a9b91657857ad52d59a2a25b1d5a5154ed7aff)
(b 95
(k 0x25d6a6dbdcef42d0141c3ddda0e6f742d075aa2a53b2487a3e9992e8595ee7)
(b 179
(k 0x753dc6d0991647541e9a8e9fe53a2a9eaf4479da628ce8394d7b825b454796493314674f4f745d5efb)
(k 0x9ea5af741cef42c5f5fea69ee1fe7bd167a39cf94ac4549e34bfc29dda579429ec1c549ce0f6a99e94280a3af79b9d4fb))))))
(b 112
(b 158
(k 0x11b494ff07bdcd379fa2a7fadd1907bc967e8a9fe76b0c5263f0126a9fa373d05ccfcd37ba4e9c9fe8dc348da1e769fe9c89ac65375253f4f5eee9)
(b 110
(k 0x1e486a628ea06a742cf71165aa6229a792d4f78683e91ea71fcf7031468ba40ad58701)
(k 0x11b8ea1a47bfcef05d86a721f8ae5891a958f606720a4c811747b61bdc4ae0626a3a24c4b1f4af6ea7203f175ee6b9c58701)))
(b 152
(b 134
(k 0xf70f724e7e4092e4693237acc8f41c7b29292a628fbed29149435ee47a1694a4a98a0ee7)
(b 110
(k 0x46c8b4c41311ac34f953a3a5bb9c7b)
(k 0x47ca15996e8b0c4cfc6d1f90223eb31b6362aa6442d66e910157886acca339c7b458649e4e72ed321e4fb2850145c9746c5f1ec61a1a80b9c3ca3657a02b35387ba56b374b1ca9)))
(b 172
(b 159
(k 0x565499f9a6f52e4e73a4c708b4b9325995e26f01739f6929d2b5)
(b 147
(k 0x5cbe43ed2663a5a619cb312644adf27fa0e8e9f6b515edb)
(k 0xbb23e72f90c557becb94acc94050318a819923ca5215ea33d4b92d602779f70b14e639327485ca3a57a3ce95a88ea3d294f4fb6dbfc3965e8e9b615e8f7d98e5c99307)))
(b 92
(k 0x8598a7bc0c73837bfd171ecc915b7b95ee75a9f62cdb6f941c4563e938f681a3685966779f613f9ec0e0ee513f7da5e7f9ba599928d91f56d3346e2ef5)
(b 147
(k 0x11d1c53541cfb0fa26ec323a0ceef10d87496156a3c96e3898ef90a5a6f493fd1927d722046f0f74f9ba8e87145c7d61a52988f74ecb95648e8b65c8d5312cd256b01)
(b 137
(k 0xe95a9ecf51b6809ea1495aa3c7922ce97fa5c749ae8da569982d4df535648f1f52d4cdfeb3)
(k 0x8dbd495a026397236a5e7dc1cdb3a47a84f5626927c4fba4f71e47aadca93d8bb2449f4b91b4fd3545d073ddf6c5))))))))
(b 163
(b 160
(b 142
(k 0x28b3d53501152539b636d5ec511b4baed1d2ccb71494a54da2ad28a9f6c9)
(b 172
(k 0x2972f51d4505c9efada2c8ca8cad1d0bb54e8e1b6977bc6c579925d8af2ed2f326966f9ba1ce64cdd1b36def39)
(k 0x993ecb936c973dc2bd5b2b0972cd6a6298e57b7447501a49322bd8e8a96e6698a1028f1fcaf1e4b71c57208f49ad4b93155ae7)))
(b 165
(k 0x31d8946cb92b45ecac2bd7add17b0d13331d665b98a56d3547515332bab034d5e9b6e1)
(b 180
(k 0x14d585591618ad24799ce74a1a2bd0124c7b25ca72e57ab5324db1a628ad336d0d4dd3d46d7673a2a292b5648b54b59948cdf29c750b31546d7ae1)
(b 125
(b 142
(k 0x33aa54ec52d4b32f480a1a96a5664922628b8a1b2d4a51b406b29e867264bd3168aaf)
(k 0x293454d462a6b3d5343032fb89eea7c343cd662d4af5ea564b9de94ba43a58a958acc8d2b4ede683899bdcc54acb95e85eaecc54aca725d5b01))
(k 0x4f61af45e8fe56b9cbb)))))
(b 157
(b 160
(b 147
(k 0x3160256a364cb85394750d2a4c3145918fe2993e4787f27cfa45ae427e024fd0d3ed928d96e5c923324a4a7c9743586b5)
(k 0x5a5c247a5c4fdea8ea1eb309dc8d0f2bd4b4ad66123869528ea03591c33d09cc358f4b4bbdc47eb60de869874b0de9f98676a5e461864fad656c93ec7a98e5a97626eb54ad4b45cf564972d7))
(b 180
(b 106
(k 0x4baf49f35ca92dd1b41cb934c1c35985a0e6b8b32f636bb26ea4872a7d454ddc25ea1ac9)
(k 0xb0c8dcf0142cd713d7b9ce39d868686f6491b25d2f4ec7bcf4c935d76e51371bd7a11bacaecbd17ae791992324b339ccd3162ae1))
(b 125
(k 0x2ccb53853d25cbd41c8d95ead97a5aa7683aed2b0af5997a95bdca581ad5e9728646339ee8f8a32bced3d4e18583ea5d3130e56c9)
(k 0x5ab9cf52eced0a9b855e8da1e76a564acc342d920cd56b84a1434c37381867fa9ac64fb9ced5ca0f31))))
(b 187
(b 159
(b 91
(k 0x5eb74a930cdb4dc30d6a6d99a749931d1da5799222aad6196ea498a66857b1ccd525b6f9)
(k 0x2e691acc48df2939d26db34d340c870673758e1d2c72348734cb95691e4c8f9335ce62826502f934d033959216ad34742d4cf032e57aaf))
(b 167
(k 0xbd1a629c8f2d606af4eccd27c26263c0546709ca8e99ac9)
(b 160
(k 0xc34f4b311e3f89f48c7f2b56a6287f1396193a9bc8cdf2658e15b0137c993155e22aaf58c2b67e61c8d9ae70ed579864b99a0ed91abc9770a2a14b40a8c385024c8bac5d0d544baaf5ab24db)
(b 165
(k 0xe9135709d2b33952908170a5e02ee0532e1335011f57a72b5c7b019d5eb5519326f99ac9)
(k 0x4c58e70acc8e9720a756ae4b53757ad7030e935b93a2a66a9e1615cc8e3a18f0b47430cfe4793e5799ab92a662e714e1c269abd495aa76619528ea6e6697ac9)))))
(b 181
(b 147
(k 0x232b922ce1434cd1866499a57bdcef03fb0d6a669267696e5784e5db0d35d7d30d8e2467f434f727d3d22c691e4b72bd72f9)
(b 159
(k 0xd303fcecaf76a364ca2e479ae246bb2dcc770acc19cde7d9da9fa2e8695ec910e6b9726988db4d5ebd)
(k 0x10d7a97287acc4056a13f4061ab3579c25399a77c2cfb11d869c23d5310c69dbe51d768e185b2419ab3709ea9e9de7da2e64861c8c66a76e13ed1b375f2d7)))
(b 121
(b 147
(k 0x35c4c5195ca17014dd1b2a4e54743963af73bc8695a779277b84cabcf78d8c5404c7434436024c96eaf4e4c34745696e8688f61ae4a991be507)
(b 167
(k 0x7b94e64c0cb9)
(b 142
(k 0x246a5ab69dbe50308d26487599766292e4f9928ec2c27b3f43df27da168da3a9b8b9a3c1669998d4c4c96e9ecfd3781b5c81a7693ace9ba1a18b2349d01475f2f7)
(k 0x1494b976f942caf12ef707bbd606bd3247c9922bcb9859de8ea667d825e96f97ba070d))))
(b 193
(b 91
(k 0x86bd4276c96196a5693e57a965d90d2b4d7314c78d84055ec723cb7315cef91ce1bab52b4c5073ad4c58695ac72dcc97c97af7)
(b 103
(k 0x8f3ddc283c0ca748d1b34c1176bbe4f591a0ea5833d2deec9098ae60264837ad517264a9314081568cf2380a363886f4cb1cb77ca0ee7)
(k 0x81af54e9dc1c9f17a7a9f2d706bc8df27aa0e81b244fa029da4e8e91b2366297247c8c5ab25f2e7)))
(b 147
(k 0xf7434ed2e417ae159973011293160297a4e8d9328e96e54972f9)
(b 159
(k 0xe2b32650e9ea373f3ec86af446d7a5c92e8f08dace965c97add0978dab685992c5)
(k 0x4f50f05667e80b847ab14bd649bb233ec1656670a066b9ea7dc6c09fb1d5a4cacc5d992a325e1a1330334cc970903404e9434ed2e44667ef55e87ab258b0b))))))))))⟩⟩⟩,
⟨⟨⟨(b 166
(b 102
(b 155
(b 175
(k 0x1eebb058c357683dcc5dbe454d629994e478fe27cd330cb34b9af2b28a9ba829485db75ef19)
(b 189
(k 0x2d29abfd194dc971494ed462957650966acbcc1865290a94a3d4659847b0d2e4f97f2b)
(b 210
(k 0x9baec8b058cad071fcd729d1952b349d03faeebe151cedc51e8388b7baf495986519a68c9665b859d7cf75e8b9c9d334fd293dd7697)
(k 0x2ec8f0fe7f9ee44d240fec3958b34ad4341c4cd3b7fa6e8f19af75ec64047caec2a3618a1a56a32c53b5ea0e16148bfcbd465767b89dcac6b5251928d070b195a0ef72cd9aa5))))
(b 99
(b 175
(k 0xbb41cea47a024e9f258d7c4660e5dcec46577172428c9f295a8b29)
(k 0x4dcb285a2ebb099bbca3548bd2bd724f8a321d3b40c9f2c656d709f978fb95a425c94a69c1c4089d976439645ea3c5dca552528b14bd213eca51075eced295c890a0e9dda5a6ff))
(b 113
(k 0x12946e42aca0e85a26bb011e375f2351921d53839661667f464bd45e1612944aa4bd23d19242a4a568cacdfeaf)
(b 148
(k 0x15ea304ad2ef74f9fe45ac53b23cef09f4b9fe57946c5087579665891e51a0689af43fe5e2d3295988c98529898103497fa87292a49f215139081855e3facc9f2c54abb)
(b 176
(k 0x7fc845dc4d073ec22c9254af42c28b5ea267c93e1764fd7c17b61a49f2f7ac9d413f6122dae83859aec8f7fa269d8b0c6cd727d2b25deea5)
(k 0x25c226f74a5771b295194ec3a99a14b4f5e8b18cb5c46d5e4fa2645852a8cb35cc7f2f44ed1e59a528b44dae839f3314acff))))))
(b 98
(b 108
(k 0x8b334bb12978b041fd76388de45bccdb0a93a881b6cf1609066b94e4baf46b98245837c6cbb3fdb64b9be13e6b3cde2a3)
(b 112
k0
(b 84
(k 0xa728cb33cc429e65796681b2451b0cdd236839e6b9a3246cff15979bc54151aec74a2e1d49130ca38393f3c5134bd211695c52990ab2e95741ff8124a261aa5eb893341d0b46e42db505bac1)
(k 0x539e274a14b90dd5792e79aec5381aa7c496d2989d258c351e1fe83a9d1302958a5ef104958ba5bac1))))
(b 134
(b 186
(k 0x62a5ebaa15242cc7524946b8860c1cc52ea240cabb3fd42124b76095251c850d)
(b 178
(k 0x15e5092e61c4cff162899667b986dd28d070bb28c7f2bcea114c31744d0bb549828514e51825def592ed527516278a0e8199512bd)
(b 210
(k 0x1764498283a925c946618af28d6e01aa1d82a929d2b3c48f25cef2ae78a8c183174ad5253a0e519e2b75e9d4549625f93e629862a4f928d762eca93e4a32c49f30d822fcbb2bd4285)
(k 0x2a4bd30d2115e66976a1036a853e609725e9940c11aaa57a3d94617aa9684c15c49f314c31525e9e24fa151259a4349))))
(k 0x17f13484a3465290a72f9076f97e369e2852cc6094e8c9166f9e29496690a84bd))))
(b 134
(b 160
(b 102
(b 175
(k 0xaeb0d39272276953dd2b2d4b3a4c54282bf759fe8cbec759725f98a5799a09f62d24c34e5ee434ff5dd451f)
(b 161
(k 0x57cac9391e9dbfcb517e4595e95a764b972eb)
(b 182
(k 0x137335074ac10b5f5d97e66a765abfc23d17428ca5c96aeb)
(k 0x8f7fafc5055e45aeccd0eb2249f6198a6682ca2ccd5d88daed5f2f12b7f99a29aaf9ef0d5d98a3dced4aeb2970cd9c9e295857cac977ba3eb3))))
(b 90
(b 202
(b 116
(k 0x8d982dd48cf14acff31507177133ec3ed022c92e5984ba9c9d2a48b28cd28f)
(k 0x434a3349522c844cc63da5cb328dba76912bb08925e7e599f625d2f564259d686becb34781ed2e5357cfb45e26c1182868f644a264f9ee5d92ec5))
(b 194
(k 0x4f586852be6197636a26dd31487182ed0c12ec6da595f3fe5e0d2bb3347ba865db0e7a09761a3cdf166270d)
(k 0x23d839915d3761a51d0485089ace1a9e946629da7d830e967dc34cd3b4c598da422ec3429da98a0e3899b59)))
(k 0x1bb491766293e11b90824eb464a48f582853340ab495c4cd4688a2e844d828cb7445eb28cbb4ea9082fe0eaf3dc8f27d1307ba5a2690aed0aa915e329d65999a9d14e518a4a8d0ac3)))
(b 152
(b 163
(b 186
(k 0x56a5d5ec528ca90d325d3abf40ce7294cd0ad3a9024b94a4a87b11297a7a751745269e9554aec175425492aa493ab91499e87b2dca323d4a539ce4b89eea4ac94ab3a7a449ce3794e5cd252ac1)
(b 178
(k 0xbd57cc13dc375821a8b2868c17badc8f17641a840a79d91ea95e916509ee2768b2bc9729da65299aad)
(b 202
(k 0x1acbd0f73a94a47aa4eb34c9d0c12bca33bcea1ee35b054ab70bb5497225d8123d3d0c2388622aa958295)
(k 0xad2a5034eccd304b90896094256a9412a7b2ac69205765397e5b94a66942142bb2dcbd0429edd6b0946ad698a908f9ea541087aa55850d2158339))))
(b 167
(b 115
(k 0x13d8caf54927c464eaa4a943a9121ef67529ce7da52b7129a58ce294b7224a9a495e95)
(k 0x2bcbd40c9f08cab57657b342be164f8ad4a54e73c7c15abd5799a4fcac274fb5f96e52ca52bd7612b6f91e9d94f194e57aeb))
(b 159
(k 0x56ae55ed321a7591e21a5bb4d492255e2cd2ebd27c21c86a9f0b46d5e4592e42caf25d4975aec56a1e5792e4fa3681a1a95b34295d694a064f83d9f6a5464e75b90a4e40f6e952a1e7dd252ac1)
(k 0xd395abca4b055348c2568f47cc18ca9252a76eb33451a1625b312dd829ba4612d52b04bf48450e5297a42bb2f5d703))))
(b 102
(b 111
(k 0xa5a16eb4dca33345a9d65194a66a370314b8696a117678c9d613f3f96b4189bdd2108194a1a5292a6297aff)
(k 0x1492c56752cfb95bdc6b484ef3fc3fcfb44d5259afca304fa5deec52d42c4877b94e7f9de1174925d133ade2bd))
(b 112
(k 0x759fe78ce4758aa182ff3acf73a9674940c589f67b9069b875a8d434ad2344d0b3de0719)
(b 117
(k 0x7fa84c1057d05ee4a5fea49f695)
(k 0x185634925c2c4f7609165792e16b134e5febb334094bfd830d52912589425a966a32fc588a14350328d765783fd4b4940ca3262a48a4d2e1a10d52cc60687825d1f49435fe95609dedd))))))
(b 152
(b 164
(k 0x13b939ce83cfc52dd673b7d2b3fc29771759fe95a6f2320e759765798331)
(k 0x73a2cf9544fb3ddb14c4bd0bd4ab3adf1843acff56845c1ca1989ee41dbf611237d82ed5a4ada5fe9f841afcdf4f4a548e0f25))
(b 164
(k 0xbb07315710715298a2b337295ce1062937cf11beeb0716094ec35ea542bd7a12366a269ba7ee73ad168b976256e744cff5f8a539cbd3ad135392b44ceb1d6bd39c0967f14b35e2ad)
(k 0x9f7395f912a4c528c8510a869b444cd261a0e24d51738b4a3df6950b37895e839ee9194e2bb41546263ed3f29cf1185cead))))),
(b 96
(b 198
(b 172
(b 110
(k 0x1df1331ce10f5539663e9e29548419a459470380c6444cf6609a65198e3047b2cc305f65d9631370a32b503fb86264581c8f2113778e516e13747d3c5193b582669e6a5)
(b 118
(b 178
(k 0x989a6fb2467b9d703334f1)
(b 194
(k 0x14ad3acc147ba0a8b9de369bf130a585bc495)
(k 0x14544c6d03a22c0cf7182909c23693e7bd6415e5dc9440cd301b4a540dd90c062648606a2ab298ad4f10405ee58adaacc4c8108192a0258c0dc2828819746d48cdf45cef4147b1c662799e2a5)))
(b 142
(b 115
(k 0x40d6299369028504b7dad4b3096858da4b9de0f7b4c95012c5f611658bdd013149743e269504c92dee80a2e698a6a546b206061a70b3bced45e62a5)
(k 0x47dee0da52a7cb50378d44b1ddee955dc4c12576aa29513157a9576779025a97f0314e5f84bded0b52d1b2d576d3))
(b 178
k0
(b 158
(k 0x18ad3040a03132c5315da3e6486d47cb1262ef6087169946b50af69880bc5315d9de5899a7b98a1014596abb2bcb143ccd10a4e8da4bb1626273173bd1b0fb8f9a678bdc4e4da9896a87c4d8295)
(k 0x22697334b3226789029c9dac1))))))
(b 164
(b 142
(b 175
(b 90
(k 0x31caf2d51734cb9334ac8ce4f9ba2c481294938193f8bb04df09fa95531492e05d1ee0648a6e2925cdd296ba8b9e6bb)
(k 0x176a6a14b929cdf205311f414e3ec0d827586f9b5315da9424c811f51763ab2588d25f89f4c4244f63fae4695d92eb5))
(k 0x8cbdc0ded37599b0b35d170b51736e9eb314fe168bb047b95e5da6e9597e2570b12585ad4bf608a5304b50c152c84bf1765ca626298e5fc65d703))
(k 0x95b054f4dceb29407a815a4a54e5ba5cc4c08aed485726296b194c422678a95ba8c97276c14f30c189946799a62158a669925c85fc432162644de6bb3bcb1174d328c40d135dc84b93256af5))
(b 166
(k 0xc572d14e10e52149a588da8c93a5c94a2ccc14c48b3dcbf449e35d0f179892529ba98cb4206c7429828c9dae9)
(b 158
(b 175
(k 0x254b59298b17574534953a53d9890a9cb74a6a4a42a729ebcc12b4d9296a9cb843a6aa9cab2a2a7a5c9cb21)
(k 0x14d3c64a99575212253d3a40fb8db04cd92ab27291264a6e90c0c3a5ca90a9a0c54ea55219e972074aedcaf32e4cd30472b853d374c598a730b))
(k 0xfb1592160c7aca94c52ed312fe06e143e4a9c9213acf76dbb4e5145535f6898c50e198a8a6092b4d3252144e06788519b7033ddd29ec64b9)))))
(b 146
(b 115
(b 172
(k 0x265313847d41cf10b33254705036c1e62a2a4e41df682882a3ce189bbc3846a3e96682882a8d92134311f4955287dd655158458c14c536c0c5395e4597e929de12b51134855a519565395c5e2e7)
(k 0x2566270c0cf73a426279859d27ba4af54b40a7709e6bb05))
(b 165
(k 0x43507254a32cc70a1a13295579212cc9551aec4352b51a0ec913157a5e3d9ea829129093ec5)
(b 155
(k 0x85c3505097a89ea48a32829d6bf0fe4ba268c9d621af541546bb)
(k 0x4350525431e6291a366b97e5d93270a261ea4897f0b44c9546de67baccc504352ac946ca78b879aecc72fcc52324a8f5538f35f9b6af26616d3))))
(b 158
(b 90
(b 172
(k 0x57c2cc92e4f714e3592e8da62c10ef5d866c2d662ed92f1)
(k 0xb0a4a98a2e2630b40cf18c8a74c5194969a7906dc9cf385a4a40e32879e33d1172bd465898a63857c2c8cc0d8266a642be166290342d764b87dc5d0b314976099ae9))
(b 178
(k 0xbb08b4f5c303514bf324c54ec0852258f0b5783fcdae15d9ee64b4c1b65e8582ca9cc50a71a89a994358e74b0451a9a86ae4f1)
(k 0x5150d1a606d51cbc9d5c9b646cc927c192452255e5d8da58b4c588da44b04f142d64b30c92fcbb428da225451b582599e221a2a9e57339)))
(b 166
(b 98
(k 0x1595b5031b4306b236ba4d33c4b90494e4da5c8e93fcf141d0bacc352d)
(k 0x54b6cc734cc1060e048a70c34f10fb86952749d444e1a26a8a708da4693a6d952788ea5650d5cce4369c24298e40e5a789d319))
(b 178
(k 0x989727db04a934d0f42cff36cf713134df6859727fa72769527bb84e944cf1)
(b 142
(b 100
k0
(b 172
(k 0x53a468186f988fa95262369721ef45304fb49ce714f311f52b692a2458ff6982c8546960448dee7f9cf511ee539f6b94a82ecfa252e4491039892ab152d642b2bb69966a2972939ef39)
(k 0x20685d353d)))
(k 0xb274a14895c4551f5392b2819d2db2e50d)))))))
(b 158
(b 165
(b 163
(k 0x48c5757a9ec54c33b4aca7ab0c6d2543c56eea5ca9a4ca3661858e4abaaf4c530e7b19)
(k 0x10b44b05373dc306865e98a9b99ae9062a267b250236f187a8cf75e9ae047bc57b0f3149f324d70e959bdd821e4f71654d0c57ba168924685a36992168dba55f19))
(b 171
(b 105
(k 0x264bd98abc134935e9b661a1a9c932589dac1078bdd7a70b342bed24c8c143caf988c12bdb6918bd74c7c112bd3762a374a3539274c92774bfc4c55e789729c992f3)
(b 115
(k 0x3a49f0f261a2e749f6a71ac7d3dc7d8e1449b6af0a77dae44483de7a89338622199a578c586836b144c62eaf4cac457874b159d1e4ea8784c55f171aca7449ee5c8a79c849a650d3c5194c562bd)
(k 0x18ab13ccbd28c44a9a538f29e97a7babc3cd7621ea329ccd5e9eef117a7d95eb9)))
(b 177
(k 0x9735d1b2e4f73ad3b0a32ee1e5cab675bc5270e9a49ee759253ad3b47c57a37317d939514774c4c93de1ac1)
(k 0x27287b042f59a60a4af14ecfb47cd71667da3e0f18caccaf3fd1f2e61e1f6c504cc9d62ceb12b093a5c9e2bd8a858a36a7af4c92cc972366693a6193e5c992f13fe1af7))))
(b 146
(b 172
(k 0x1ceb344cef41c1f6a5989b6579c275a2659b046d81351eb89b6a52c58252d475d9929c93a59bc41830f2c54a59a264e9920b198ac270b04a32ac9d2be5614e51bacc12bd8b03)
(k 0x3de83134c507584e134c70b04c5057b15d6609d289c0c4c60e739c22bd07304a3324c306d60b143351252b860719))
(b 142
(b 172
(k 0x34e16af3ace7162a395e5994ac10af98a36899deb922a8cab285a46ff15e639725999a0a75cdfcff5d898dc52b0a46b2cd0f29583032b21833f3ee064fd410bb91da52d31ca512d91a375989a32f7)
(b 176
(b 165
(k 0x4c4a9089ae6ba9e90f42e628da837913d7586bcc626859ff6927654a361d6ba42d3b58cc52e69b19)
(k 0xa0c4c8995ea29a65c90608f77b04b948e36505d6fb4650f0ce1d6892a54d3751b51692b09665ca32ff))
(k 0x2063c8b325224a9)))
(k 0x5162f074c4f7182b93fce90c57ba060a581b04b92edda524f340cc544d39139639825d94aa4bde1adb)))))⟩,
⟨(b 106
(b 119
(b 180
(b 97
(k 0x10b3fca710b569fe096854a54e418d669)
(k 0x19dee6b1fc6f20c338de7fa549d1a24e9dc7b839c24f74167685a7c3f507214ce828ee20ae52547739a9c25696425059d854cb46f12c733b91f53a0e23f0945505296aa90296c1d0d689634b5fe8b))
(b 166
(k 0x13742458aa4a313b71a16e9454ff0ff58c349b9ee689fe7e8539ce172d)
(k 0x11796a7274a1a51bf44b4fb8ba52939fe51a7679a3e89a0e8587b0f625a5712d16a73ce12853d423ed127886b44ce1cd3b4f83bc24d145d2b3fd16f7)))
(b 126
(b 95
(k 0x24a18f2728e72958ea58bf43a90a25b3731c737b8a38ec241458dced4974a1292a3a1fb1b0e70b41d1d2165b05)
(k 0x3f4cf335092c49b050a8d027da0e1dca11a4cf84962215070b71dd4650a04692c60aa7))
(b 161
(k 0xdcab3fc9b0399dd02379564d90a668509cc851dcf6a7)
(b 168
(b 99
(k 0x2623ba4b4753d131a428e2672c146c8c254a0e215172a4ba969031d)
(b 95
(k 0x13341d1325aa0825b64e51d4a3234812de3a41cec8388eced1f4fcb13988ea852d4da470b1059d854db505435378e96e28aa3bf4a1504b70b7b3c1424ae5348925b94686c74871b)
(k 0x13b2763b9746f2348e91a3baac810a7a772d82854a34752063a8f)))
(b 175
(k 0x10d3d47b3dc3dd568d91a1dcf71d1ee4b50b38c7b82a4a8a8f74ac7b4150b48cf54b47aa0a72a0e2eaf541d055847aa0b5128cee3a9f23a83851963674360a91a5aa7)
(k 0x475078ba167aa1a96813e3a9b4360ad111d82a5a92a5686a467aa16a78eea7))))))
(b 100
(b 162
(b 180
(k 0x8912dceabaa2c255152d614e428d3e5b94ed503bc5d09ce94eb09b2c4a7268b24db)
(b 117
(k 0x53cce8d13c7b0f211a7b848ca45daa58df68da9cab28c7f0ee8ba6285b241e4d58d99291a56a7a169f)
(k 0x1f664ac4bf27d1b23d390875897e2f9126c8ce6a8fe4792d4f9a225b454351564cac7da120878ba36b1a2a72f70e55ba5aa7842becc91746d3556305)))
(b 166
(b 146
(k 0x14e9b9d2b2a728ac5d0b4b445e7a8aa5a4f4a727e3685c248d90a569b71d)
(b 122
(k 0x44a6a5fa733b0c58497e43cb507156418ee46d0e4254eb1)
(b 82
(k 0x11315121d293b45d4d53a19279718ed9cced1d23aaaa3686a730721244d0b0bf3c90f294e9299ccb48936c1dd924793e62a164182f9e45b20d4eb1)
(k 0x27a7ca71ad5728cad21c4693e419694390953ac44254e8d9563d95a5f9a243cb44751a3ca0e192c541e7265))))
(b 168
(b 186
(k 0x2c68a9d943470e54b56e58bdc9daeac4a1651a5aed14f2baea4193d625315b56116d4493e3f936419d5753c88da3d3329d3a9b842d7d1b89b14309126256d22cea276a75b4a8b651527662cb53b1d)
(b 146
(k 0x14e7ba144de2e85a3653b151328445aa23a9131d)
(k 0x538f26a9b203ca7ca725d44fb46d8a1e5da5084394ebf11a3c98ac493e289343257e2893e43a748913d62906b1aca1429d8a5090e58823546c52fcd121ea2162c53b662cf)))
(b 172
(k 0x13d4e5291444e53f1325a564b0ab32d4cced4e5ee8eb24539c6a3a5e4784b4af597b889cacf731652fb)
(k 0x12d47cff28b0725a0f372b26166da369c843afc897f9aa2b3133b49d5e52d4e4ff554f34c60f1d12942e568e9e67f8538ee50ca531555f715)))))
(b 97
(b 104
(b 166
(k 0xa73fc7e9aa948cf2146d396131b043b26168d9fa7f91f2721684843c5d1b4a52d679fe06d8dcf52d42cff42cec3a52d5e46194a123a50a9e9594a61b13)
(k 0xcf44c25554550d1928a86cc2dfa86a2602fd148e9f4353113c2f91e7711a428f2a73fe12c5))
(b 108
(k 0x76c6e1283a17293943ea526ac14fd21212540a15132b49d8e99e0616aa268117cad2748982a9c12d4e916528ba4e0cd30a4a852763a8689d9e4fd4a509394ad127929254767671a149d1f60a87)
(k 0x3b41dd3e4548f7fa2ec508dc24a7628f6439169382f94ec5898426267fa1ac513b85a1b051d2ed36429713424d98594e7f834a0b299dc7592ad)))
(b 118
(b 99
(k 0x44d0d1294e62650bd4ed3fc629da86a2642becd514f8da2a868fb4c4d58b9b2fd0ce3c99a252b150a928987e9e43ca24732147f2b4a1629db09)
(k 0xa135509334435da9e894c5cfd7d8b184aac3556210d85bd51b4b52b454f341cbf899da2fea146c7708d99d6256a7e5fbdc11b3cb9475184855895ac53b6129f))
(b 94
(b 104
(k 0xc589ca54549462c553d4b4850c57d9eab8864945451e499ca4f57b9430d10b4f97e4d90e5591e67823db24fa1b292158a50c243fc8f4367a23e5a4352d2dcaa1568723d9e13f5f4b5093a50b05)
(b 108
(b 82
(k 0x20a458eec910927837d6427a763bca48b838f6a7083e154f94a1a959ee514209173b82a4e2a3094163a87)
(k 0x4b44393e10f6d1e5db094f525084bdd0e969fe53c14c5043d0d1f849f67fa0e868734b4551850d828731245393e7919421e9f0d7698b2910b648f61f67bc34ff439a295))
(b 113
(b 180
(k 0x29e53093552d0ed7f83adb6128b9ea8aa7286a1d130652d9da86a72508ea4249942c1c3a5fe86a2695)
(k 0x1173d4ff44d15042cecff3a67a96c1410aa74c8ed11f5098b2956441d3b53a14f267c24316124aa3e7b90e50a0f0d))
(k 0x435093ecf742c53bfc4a90d41c87124993a4850ca42b6592ad))))
(k 0x23653ab495435131dd0b0839b509688fe0e6d51aa83a2644a154e62adca120a11342c151541cd525afd48cf51063e98a3bc253e1f6fd414d542d0702fb1505429aa83c254eb1)))))),
(b 131
(b 190
(b 100
(k 0x3dc451524c872bc4a62a8c9f276a3a99)
(b 104
(k 0x1154f48a942a8c047d1844f4b350a52929fa7c90a3097a99)
(k 0x1eca122c992f44ad534ec56623335e94210e3d8debd1335ea2d2519d762f47913d88a651d18626b302ca2d66448f2afa2e5090a4798e3ec1d51ebd4a48901b39856b348532af)))
(b 162
(k 0x12b63abcb32f4bb3acf911d599628aa52ff)
(b 176
(k 0x4a4eb42d794cd3b31c89a32a9088ccd274dd26ff13e579ff1b)
(b 92
(k 0x409db29354e32a51911b54c441b9662f98e57893549293d494c951309ed7d37bcc442bb7988c64e73f3fc495da242ed44cf94651db99269491d4a519ae8f509eabd253997d192f6374d)
(k 0x27b133d444ef294be4574e65898e1feb32c4891a4791848531e9a8b)))))
(b 151
(b 180
(k 0x11e35a866f2053128445981989b61fb45096439263dcfc9f49d2136ee6bb2fc5185163298a525d544db484bf5492150b4c0be7e97a66989131dd31a59b652e4307)
(b 152
(k 0x4f4434d550aa32552d374d50149d0b09dc2d079e892c1caf52d3b7d8afc5dab292f486af298ab2949594a54d7fa4a404a936d312653d4a66f21)
(b 159
(k 0x9fafe428cc04286829ea3294a6613f50d06430d)
(k 0x98cfc931bc37a2a7ea5292a243a53d8ca4a52c3f41cbf86becbd27e74a4a7e94b4c44fe963795e4fba4a7546325cc3ed42b88f7312061a34d873fcaf8ab1521))))
(b 111
(b 159
(k 0x10d4f4f54a4550ff99ae689a6e284af9fa2c435f6999daad90d4a5214767e991577da769b9254a51d9fa66e916689a6e7ca3adb0f92d9268ca7e2bc4b3fd171b)
(b 180
(b 179
(k 0xafccd150af5ea3c2d916d13551724289ca4a1)
(b 190
(k 0xaf5ea0f33142605670b4a4d518999a2aa89aa54942ff06f50aa23d9a68b9669493f13)
(k 0x99af50b154db2cd1313f85a6626694d36269ba866a83fd7b798a9fb5d050a9b594fcfd9999a6a87aba616909b773)))
(b 152
(k 0x7dc95333a5211214a61a2cec4d053392c2c9ea4286bfc31e4a9e9d27f97a88c6c3553d8da869d9a27f8a0c6d4f3fe664cd073fe5331)
(b 117
(b 179
(k 0x1fb67465433e41bee657c4c8a94e57cf449512549f2a1dc4ff)
(b 163
(k 0x99c4494c54fd36c24dd25e9b771)
(k 0x94ba51924a8ca1b5d043cee4a86943731deb8a76949291650e5193e578438defb50cc413588ab28ce34521263db1d432a8bd92c6727c4f5626f1ec5ec967786e5784b3bcaf1652937e366313)))
(k 0x12983cfd5134c933ec4994e74a7e378aa0ea9328d0734c6f98c2c26526ff045ac5121f2fb2f5322848d445154a5d2133114a49329c6f2867b1b)))))
(b 121
(b 190
(b 103
(k 0x7dc44d106759946a123633a522f8ee2d926378d6b1142479125994e908df07)
(k 0x1bd1a2d8818eaf411b8ec457a9321c9f037c6ca75e8fe4393ec51dc851264f89e838de13e59d65298790e2fac4096813ed4e264a74985312cb14f91e43888cac2f10e7f13d66a1))
(b 172
(k 0x89d453f36c6b24c0af43c1e5662a667bbec0fd1d2bd4287962379eeb3)
(b 199
(k 0x4adfa94ac477c74f741c8ec553b)
(b 82
(k 0xfd46521404d54a51d)
(b 217
(k 0x24cc57cc4c9f41c4a5624fbdcfd129899ee83c75150a72bd8a838acc4d078e93e2cd071fc8723c88abc5f29c36a7e56237114dd514ed0727dee73)
(k 0x17b113e537126629ee50a1e4fc4d0704cabe7e7e9b68d9265e94e166809f33f4093f2b))))))
(b 126
(b 159
(k 0x59c04334f45b27499126a94749f)
(b 180
(k 0x29c4a54e59a428b9bc7fb4eb89660a762a84b3bca2e3a65333074de53150a530b)
(b 152
(k 0xa785cad3750c29e0e99a87253fc2853bad8b3999fe2d9f73113d53a367f9d285a8729)
(k 0x6f50d330fa5494e3fa531321d1b3fc9f073539325f8f64991b42d3e59841d1353967312a6ff50cdf0f09f9a67ab4932928fb7ca3242d5b22cbf27e0256cfb12953a033354d4327dd32b))))
(b 161
(b 96
(b 178
(k 0x8da8662a26af5cc8b2fc459d25fcac45ab65fa36a19d2f7)
(b 186
(k 0x21b073dc85d3c17f2576a1a7bd0c57a967b97f1321aa0a96579d32b)
(b 210
(k 0x264bf3a64aed3d51111176a0274cc4838b4d065662aa29082573f25d05ef0d)
(k 0xa0c04f54445b90a264e929d8e282eda1c9515092c1d3350d13a087bd762271895c1d135fa6b0d14195a6a888c55c507594e34455f31))))
(b 86
(k 0x14b53c4c59d0b41c85d0ee289abcb32dc445298da4aed0899df297c9fa8c894bf51974a032b29a9a8b17495276a02f7)
(k 0xaf23c4a55e263174a60e47bb4b30ee3f8f65f894a66351f54e5e96e599355348f132258b6459272957cac0af355996e126cb25683afd5ef7)))
(b 159
k0
(b 171
(b 96
(k 0x22a74b147d02f89946579a68d8d63b83f24c6b4f81d8ce1f946af379b4a7029a04fe57812d4e671ac7d1327321c7e096af4c50f03f4c8a6339ccdeb3)
(k 0x80af4e94ac498f6898bea73b51d126629da3b5d28e89389aa4b71433792676a0eb327c444de8e94e7485392637a265221c6f24d66af))
(k 0xff0de87a3a5997f1341d1b)))))))))⟩⟩,
⟨⟨(b 159
(b 91
(b 179
(k 0xc5049af5162ceef43d231cd3ead2047733c9d1de1d3114a9aa59c51c734fabf2b4a50f48d273cdfab11a27e92a0b9b9ce74d56cef48d164098ab7)
(b 173
(k 0xd179accbd2c44aa1ab7125474db4aa5a49966ad)
(b 183
(k 0xad0b358d026d8b12dcad49a97114b416e81a2862ab4bd2c4b73465b091021cf4f2dcc5969b70d)
(k 0x5cc3752d290ad1f96e73b44444ad749bea2ad2a69b6809fa264b736c2b6a2fd37e1b2b16b27d3b58ce64e5de79a4e80a522dc3f27d632eda31f))))
(b 95
(b 106
(b 126
(k 0xe66f1dc4862280aa32b23e9b98eafa3a91a571b)
(k 0x3651d071889b3210e225ad148d0f4a88f9bdfa254d74ed234ae3ab315a12333a5502c946c91a6ead8a8c7c734b67641c715448149d2d6893759d1d56e3709))
(b 102
(k 0x6a9ccac9ca94ba54d59d0948cdb0e64a976d123e6387eb1daa468e71b434434e939932459b691ace222c748dab2b)
(k 0xd53e92a4a477137254ef33c6d76c70fd95a464e9a24cacca69125352a388ea9588dd9cb331c75254c97e8fd18e45a471b37c771cdaab1)))
(b 105
(b 123
(k 0x6da447d20475224bd2128e9129d2dc1fe561bd2d1d63e93a1e9514f86a0e958eeb3a4e398338e6db2a6839e6ad9bd274b63e99)
(k 0x24f4b0ad434fd95a3eada1e4a4ee918ab0d55aa528e9fa9148c86a3e9921e8fa1a9533b2440a0e37a5a4b63e9382555a7ecb52991b9c47dfa918ea94a4ed7))
(b 85
(b 102
(k 0x59d1f39d0d11f558f6a597ad11ccc7)
(k 0x1cec7086a54c94c956b71fa3386743576b9848d07454a494a2284a0f3764a56b1236849763d83748c73739060918fa1a730e78f98e86a5a959025bcdd2364839d2b86aac992f5a2b5))
(b 75
(k 0xfd2dc9d23c21b374ad1b738869923710d46dce4acdd09479de419a2b531c90a4e2d6366898ebb43c0c99ba570d5a98eab)
(k 0x1232d55a5ea3cd1274132c9338fe479b6ab3142d622688fe56886ad4e735cd15586499c832ac8fab50d478ad9ed3b46d7695))))))
(b 167
(b 95
(k 0x2b7094a52b46d3b48c16b3f349a25d90e8dc74ed)
(b 105
(k 0x20aad244bb4348fa52a721c1be1ed148ce7)
(k 0x1573b40b24870ab2056ad12c447d734163a1298fadcb5b1882d9d319d87ec3c695dce74ed2aa72ec17afd5397691a12739da555312b50d14e5b95a5d8bb2acad68a5767064ad4ab2f4d256c7e3a8b)))
(b 147
(b 183
(b 105
(k 0x11f425294453116b0d)
(b 85
(k 0x29cb52f45b28cad2c5634e41f4ea5192a4c93a21a8f29d1f5a92e25c891f51f4349558b5c13d4e8f92286827a9c7f5a95a6888dc356e93)
(k 0xa73a95a5bc450d264e533c9d11d5184f498fe84a76b521a34a5623653c44b1454b76b8ad29cb162a3e09f11434b747cb149d2695)))
(b 119
(k 0x5ac7c2970d4dd738f9e69db5d632b458a3f2b)
(k 0x8692ad73463e05bce4c5439a3a347e3624e95bec4a64f0d47422d4634827ad4a32acad49c7cb33fd4c1cd738d9f69388b8f822e36d707313e367d8ce7749d0d5a9668f)))
(b 131
(b 183
(b 105
(k 0x4aa7f114b50913cfb0756893e7a9f69723a7aa5b1f27e8fa56ada5b0d)
(b 108
(k 0x1470d2541f5067a9a297)
(k 0x3667a813f428b5b88a3e7ea551503aa06227e91d25d1b31d2a67a9d091064fa222249f1f5fa3a8993f52ab10a7849b2409263e83e8e309484c94f87dc451f3d49f31d2ab5)))
(k 0x11f06fad9538f9da9fc4505454f34a4264d18fc24b70b56884fc7d374362258854d670f344b17e96e94cacfb08b5e9fa09e9d295889121cdfa6caf51e94a122e655c2495474a72d53f1b))
(b 123
(k 0x5e93cad2dcab25c1169f5697a5aaec15a81b191621d665a824d2abd4788ead53f2b0972dd025d93e2567b27d6a0a7a2d6e7b1169892ebd4248f1b49f4996723)
(b 119
(k 0x10d2b4cf3f12e2693f0f2cc8716c56523435be8aa0a9481bf513b93e2445d4b5670f48dfa13e9b95b0f414974fd29436222b4f327d234dd294363b2b)
(b 91
(k 0xfd73554a792ac54e54756cf30b727e0a62a1ced1dc628eeef)
(k 0x37a8cce53b144f24c519da2783f47411c9643a4cedb991e23a2348cef424ce8b1de1aab52c4679b932a590e16e36c4509ad9dc08963b151f2651d2d6122ce4f5cd5b14d7eb1d0947daa9f)))))))),
(b 97
(b 106
(b 166
(k 0x13710d97884a16b634c4c830a8c7e273b073408f63c8d2428e94b50d3e94f4194f0b0d21672f4a5274ed0b2b5d2103291a53b8ea1254a1a1094ea0c6755cad96a2aff)
(b 173
(k 0x1eb1315c1a63a54a1ae714f799ea74c2c1c71d379068aa7a1292dba5028691542cfd4465aff)
(k 0x7fc34f911e072ff42d024694e548a742ca94284abd473a7c23e679d902859e67fab4a19fe33a0cd31d)))
(b 101
(k 0x7eb9cc5414ed1057793b50c9f53e1e76c2c3f60a8e9029c89a3484192329129b692286a051302aa0c919499e71cb515628952b5daff)
(b 146
(k 0x4fa1679834c2c858995259c7442ca95696283c1450e4e8589ec5)
(b 126
(k 0x3b49f38cc507fa0d8a20e0ab12548523a949fa82882ca44a6167fa15d29c92d21552ad)
(k 0x3f566948d254c3c8544c1bd5ac50ff4281163b292155a08553c4c871392a90b0b2a425a5d5895259902ff4699f05)))))
(b 106
(b 85
(b 163
(k 0x153094452b1458884a94e670fc8f2463f1d0e723cf3245ee2c4918290a6f13d829ee84a1a0d188aac911ae3a42a051511d82a4e3aa664290686a5271cb429e1220c4a68b114b53b829eafb)
(b 187
(b 161
(k 0x434e720ce31dd2910723)
(k 0x1a31f3dc3b9e68fa1a13e68aa51f435ee42cb48e9f2889e68fa0e419c6948445a31d38d29514e97e871cdc831527493a71a8a42b45298283f5624ad448341cf9869747b8b679a1a8290a81))
(b 175
(k 0x853dc82a964292aad956673ec71a969ba1a259dc2771f8e86916cab82ab6839f6a7)
(k 0x73cde8e91a66f71531d3ed3114e83819e7e408de2dc75ceb18917ba5a8284b4812d8de0679fbf4f341cd31d07f2e91e83c141351d2e8b612a6f204ce4293ef7689f71f))))
(b 163
(b 87
(k 0x14c952144ec4e730dc7f2041e46e23aab444b1204fb3de26033aae3e979a25d3e5073ecc65b)
(k 0x4ac731bd1a4d12237873a449d3f9ee4a90613ab1c14244b6812546f26e8fa4e95a5af73ecceab214a788d82a6e8990a05d254ce69094cce26959ce8539841cac42a564f23a6341d132d966a7))
(b 157
(k 0x3993a8d1ec812b447e1e399ee9102dcacd1414c61cc5b52cd11bcee7da268f11f349ee3390a3b8792551f2c6169f)
(b 175
(k 0xab95a7687be51f425073bd0b055cdd1f9da5685c148510b3d87e338ee12d829f29f92a87b7d2b12dc3c2d3e7a8674791d11799a76479630542cef2548bbed4e73)
(k 0xf53f4f941cd14acb32148f09f85a56478cf05)))))
(b 100
(b 157
(k 0x11196a3a5d68a170538c8f27d153543912c48a7e15a4f9cf2b1dc56c2e5a25b9420ae326e563b96662beced)
(b 163
(b 101
(k 0x651f46b2440bacf969fc8f11147d27948469ac8f1f4f73f4959681f58b29255f64a5da67)
(k 0x1dabf2cd0533c8f3142cc14cfe45911194913f43fca65a5d3148723cad828e30678298a47ca5f68d043ab47f2cc8b969c618a82ca5f6d5))
(b 175
(k 0x4a48b5594e87a7223a774e50f6fbe50b0ce0cf4b4ad3f6fa3e2ce16f707729d0b2585fca4cf544e52e89dafd092b48529d0b13e56a16e596c14415664794e1c72b48d165598afb)
(b 85
(k 0x838b6874eced2ad4b0ab2e9bed110d424fd395eee715688a1a7ca7e6aa2a8387ecb4cf37c853960a25307415da1318bca5214142c5bf0d395f72b)
(k 0x7ecac854ecd143d0b25a83a161666f975a225c144ecce85956ed)))))
(b 163
(b 101
(k 0x1758a569fc8b116d13d4ed0c5849168319e8e98a6a9f68a82dc74791623cb14999499c95)
(k 0xb3037acca722da22dc42a5284afc8b23d0658c1419cb13c96e5688b5a416d8a399165396f292550659bec969620673c9325896ebf22c919496629c4750276a72872648f2c4b32555ad5))
(b 157
(k 0x344ad2dd051e4fb)
(b 175
(k 0x86b7d1f22c852b4a709f3b96e5397e5692a629ea73077398b65690a5398a67)
(k 0x8d2c4832fd05354a710d839eeab2dc6893e1be874ecd142d5a73848cceed235662b52b19ce75582ae56b339c952dc8506555b44874594f1f)))))))⟩,
⟨(b 180
(b 106
(b 91
(k 0x1eb1f1eb1346d174ac494754f5134467e0e69f1fe570528a68a7a8da22f310d3a93a68916345e682a56ff)
(b 147
(k 0x4b7fc34d1404f306f2e8fef5137809ea9f)
(k 0x75a046f2149b1d414cea7f10739905429de24a7c1a52627d1622ce244d0742ca950ceb21c24414854f92645a12799fe3f932d5042a9e0e899761152ba2c9375839a04851c53e435073fc7fb44fea5)))
(b 148
(k 0x3d4bb4cceb4344f4ea529aa222a53948d274a95652989c1414e55948ca4a97613d0d1d54aff)
(b 176
(k 0x3949d25d554f4a9097799fe7aa54d51c64c89253a6e09301415073fd16a5)
(b 113
(k 0x98bad1f4a42a4ea72c24e7085809e6829fe3a93ad51058da26809ea7f909414ed3fdd697)
(k 0x4492e4c4ff1fe42bcd4a990992250a44c9f41d0d4c45060a84a0eeb3fd4a8b274a32a48f9de85a0e8991f4dc8b25d250d17fa0e85a527a9ca55a6889bfc4b4dd25089bd63e3a954e535662a7)))))
(b 168
(b 106
(k 0x10359103455b43acd180cc4498fea90a93ad1f9fc142636d1e602a294556521505714c61a7128aaca6213e794f5255b4329d6c699)
(b 98
(k 0xf23694d591f481434053ae9e4b24f8fea724aa390238eb28aa643e9323aa7a45862a7a7d265d651e1b31)
(b 146
(k 0x8fbad0b46d374151317e53c343e94e3a97ea9)
(k 0x3ea2a478aab693246ad29884ca05050c50d012d8b6953aa42a67a86adb313aca4378e31d57e859aa629122c8aa5191a07f9e4ea590533a91a32aa531538a08da7529c654c91719))))
(b 144
(b 98
(k 0x3ed013cca614c54815645045d2148f809f688927415593ae1a8b082c4e1a448853447980a9c282fb8a88aad2fb86a32990889ce028d9d68ca1a12f6d4446d12f89d660ae9)
(b 90
(k 0x9ec451342d153bc12e6989bd4e94343ae326a9ce959114ae2685c040967f1bd4e2c5164b8e611639a3ceb5f90efb)
(b 82
(k 0x4c5628b21a994147d2a4354aa256fb46d0b39c966892ea7)
(b 74
(k 0x4467b0542d0d2a48907d54c4ce70a94c4bf3b5f61d3317a854afc54a5c513560b290975fa2698932539cf19)
(k 0xda49afc972247f1cc8729c1b6da226f52053940519988f53ed0744501ac9548a8fa1075fbed05948bf8c93265)))))
(b 174
(b 95
(k 0x15b6ac4d15137989de89953073b51b47d0b21a6a9523692e3a50d2d5454f4a789c149e92e859ce89952f3)
(b 123
(k 0x3fd769723d5342cf341c0935980a0e9888b4ca95291337fa0ee7)
(b 74
(k 0x1012b634a0236cf50511353a365a97e9baa498a269ba56a9a0279ba41feb599a6e83a627489cbfc972a52b14157d2eb4a8b051b6270d)
(k 0x3fd054d5153ed070bb7f9cea98a3bed054c52b4de0e17682a94fb899073ec5654b053a42046d19672949ca4ac4cb30d))))
(b 186
(b 166
(k 0x2d5ab3d089d3ddf0d5640eab58993a9f9aaa91694e626e9)
(k 0x26e9f3aced4342271577883ad5332ee1a75bfd17092a562a41d0b3fce927513869da12b899d30d41d453a9d6fb12557513224f262a7276aaa0f3312c69cc4cbf464fb46e7a44dd2f5))
(b 171
(k 0x16aeb46c14aff3d62a7290a3a952226ff12d1b3d4d127d4f352642270146d3e11380a0a7d10780ad46f7594e26301415a212ea73ccb5455ea4bcfb0b5acc949d14e95a73134161b41)
(b 151
k0
(b 147
(k 0x4dd0744d191d41ab3780a327288aafc8b29d1f44e1b35)
(b 177
(k 0x8cc14fb454f511317882a36bf3a94a83882c1cb547c974f882ba50d3d4f341da3410a9404e94f9da98a8a8aa32799f6d5)
(k 0x51d3e7ac54fb3fc3a6829a953050bb7f93941626a9898c1c5a60a9cc4e830d)))))))))),
(b 111
(b 179
(b 91
(b 183
(k 0x1dc553b13c7511d9ea2a5f9f6429da9524c4f5aa72b068a9f68b1b272a2a9f)
(k 0x4bec7112dcd51324593f1d3f41eead458adbdd3eaf9526ca1c43952455173f53ed1082ade2e4a9ee0ee74ad4a9364b7888f741515355fabf))
(b 85
(k 0x2a67b172dd4d0d5a497a4c96e5a8da20c6d4bcb717eb711054d25aa368439d29bc7c4f5ebf410ed55497b1d)
(k 0x25b5c9ea323cf73f48713b13d465897e162328eb11474fd419321aa8ac74d94ed0ea92d43a4fd1d4872fd524996e4c98e224d5519dc446429f)))
(b 183
(k 0x47ced06f6aa7a969db3b24c4b55a22284bdce5a29ea974544b53d425217ba728ea2a76b44fb)
(b 159
(b 181
(k 0x84ac297054682adad897246768735c15a8745ac64fcdc19259ad4de0652d5323aa2cadacc4ba7e5ad1)
(k 0xd14b53f20a88854b54b750495908b1a5aa921d433453b8ecdc97087486b612f2d50da22b68b58e6f17))
(k 0x2d4959b90e68c5ca93ec0b5a0c25167d854547378bcec1a28b1dca32cc9f3b63b0725cfd))))
(b 131
(b 106
(b 95
(k 0x44497484fd42495a8621e8dbf5214f5114ec237674a96f1d4b871366122c66f4dd2b073afc6dced104ae5afd47a221377ba571d4452a3dc7347d6ec9)
(b 119
(k 0x1de2e8fa5645d2b4452ad13d445da2a7a6e5490f3ba3c8fa2284a2ca3)
(k 0xf554c9539c7f22c8f0777b8de458446568da3c3b92a0ef1747d155353b39d09364df430b1cb62e90a3a103394f636a1a3e45bdd2ed1)))
(b 108
(k 0x658b93e72b452e5197a4aa6421e64a7c5365a92a72d13752e6abf4a9)
(k 0x6a9d31d3dd113650913e223153f58a4b99e22f1522e4fbf51164ac4d104ac45a258a127e888ce4a91179d88ed0c9e3fa548b4248d89e45bf546bd)))
(b 123
(b 106
(b 91
(b 159
(k 0xc5c5e5afd21f1d4f52115f95c15470389bd1b4587e4a9662a26946d630fd3f1f)
(k 0x770888ee5db188fbf4816493e6dcac37a3e8aa0a8887e23b17444fd4fc6c4a854c54818e84fc7d8736d1b3485bc3d0b23))
(b 181
(k 0xfe37936479ce096a55ee6f16d2b64a2c0eaf73f91604592b41b78faf737acc1c50920c8b485ee0e68ecb5929da362a2f746dce9f)
(k 0x11d43cfd214e746c7e89f2ccc995864cb4e746c8b2a4b38ec54325fa8385bc5d1d7ba229da3705)))
(k 0x2467d254d95faa4ad09f5b83dd52bf2b4c907b9746f27d7e438f69d992b74bc145988b48c282a6cb5ee13940c8cfd87a0a48c4e5024fbf5058da5d6ee5))
(b 119
(b 91
(k 0x1dcad23eb5a969fa1e95bdd154bd09474f50c67a9167d9152a4fb568e54553f23)
(k 0x1be2e56a0e878b38f93ef714672a3e4593e9ea2a7dc8c1aab11d423edead2d8c5ad42051e5990ead0735a8f246a7e3e116d57dcac3dce58fab68aa56628b62b5152a51f45daa22e48cadf6e7))
(b 147
(b 95
(k 0x246c508dd35ee5f9269ea8e8ead4b725a8e848d2ec58da82a3a7612eb78ba3ee5)
(k 0x7a9462d91e349f67baf4c715a7d91b454e53ed1e123499eb153dc47a467bc6d2ebf0a9405aa2a51b7d97e84891a5e2ac5))
(k 0x2fd6b1f2a4b73151b02de0b1f2454b45d2b3957e599053155a23abf4ad056e8ad09dc7d2ba2afd0f31d3e0a962b94b74f48e9fa96c144ad6a9ea768298ad53663697))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x20400301000080000000000000000000000000, 0x40000000000000000000000000802804429da030004000000000000000000000000000) ∧
ClosedState 279 (0x200020400300080000000000000000000000000000, 0x40000000000000000000000000000004469da010004404040000000000000000000000)) ∧
(ClosedState 279 (0x200020400300080004000000000000000000000000, 0x40000000000000000000000000000004469da010004400000000000000000000000000) ∧
ClosedState 279 (0x20400301000000000000000000000000000000, 0x40000000000000000000000000002004c29da030884080000000000000000000000000))) ∧
((ClosedState 279 (0x20010300001000000000000000000000000000, 0x40000000000000000000000410410014429ca050040000000000000000000000000000) ∧
ClosedState 279 (0x40000020010300000400000000000000000000000000, 0x40000000000000000000000000010014429ca050040000040000000000000000000000)) ∧
(ClosedState 279 (0x20010340080000000000000000000000000000, 0x40000000000000000000000000010014429ca010040000000000000000000000000000) ∧
ClosedState 279 (0x20400300004000000000000000000000000000, 0x40000000000000000000000000000004c29da818088080000000000000000000000000)))) ∧
(((ClosedState 279 (0x1000000020410300000000000000000000000000000000, 0x40000000000000000000000000410014469ca050040000000000000000000000000000) ∧
ClosedState 279 (0xc0000020010300000000040000000000000000000000, 0x40000000000000000000000000010014429ca050040000000000000000000000000000)) ∧
(ClosedState 279 (0x1000000024010300000000000000000000000000000000, 0x40000000000000000000000000410014429ca050040000000000000000000000000000) ∧
ClosedState 279 (0x80020400320000080000000000000000000000000, 0x40000000000000000000000000082004429da010004000000000000000000000000000))) ∧
((ClosedState 279 (0x280020400300000080000000000000000000000000, 0x40000000000000000000000000000004429da010084000000000000000000000000000) ∧
ClosedState 279 (0x80200020400300000080000000000000000000000000, 0x40000000000000000000000800000804429da010084000000000000000000000000000)) ∧
(ClosedState 279 (0xa0010340000000000000000000000000000000, 0x40000000000000000000000000010014429ca0100c0000000000000000000000000000) ∧
(ClosedState 279 (0x2000a0400300000080000000000000000000000000, 0x40000000000000000000000800800804429da010084000000000000000000000000000) ∧
ClosedState 279 (0x20400301004080000000000000000000000000, 0x40000000000000000000000000000404429da010080000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 147
(b 160
(b 161
(b 172
(k 0x12b2144be8295d650953449a5e4bd413aa422e32f50562b50256db15a192f52e5729)
(k 0x143495234c50748429a5bd0deb174ac5ce1295a9e90a628ac6ca8a2aa6a362db2f20c735fd1b2aaa6ada4ca5b154268666a9f29))
(b 121
(k 0x730b19fb5539c6cf749d070fd4a63683cc5090878d906388ca7a96a3a92a56b1c2474b96a5e9384ad3d474bc753f5158da0f0d)
(b 141
(k 0x1294241bec626ea98a94f86c8c934bc0de91346c69faa656a1b0725aa5a42c5a7e26e2d4957a95a64e5363a184dec72d95a4f17)
(b 146
(b 179
(k 0x12750d3741c33254f353c48d099ba8e79a56a7894a12692556283117b19e69f8a39dd175349f5de6e3469e6f0a963922ab)
(k 0x4752727e55d99a194f230ba96a4e9f8df1504fcdf29346860949bec725454a94866f071474ae6254841d8f41474a92de6e31d2b2a6b655812741add8cab4a53f4741dd325b95a48912599be8717))
(k 0x22f3127418d52639069792246e4e44a9e45e572929a1ca6e3cab6a78b26ca5684939868694c55b1ccf3079498b2349b28d957432868da72a8c362ab5)))))
(b 172
(b 161
(b 205
(k 0x12b2523a9424296ab149c6b1e449dfa5a9421ef692852a4be52c706fd052a495fa97a532d)
(k 0x12d17197d0d7346cfd12dc5a8259cac9582865e634acb322d8e2c32b50e5a16a94d0e0f310fda1a56c791b4ad5b4bd4754d2914794ae34396aff27))
(k 0x8163c2c750cd5650b45ea28da541632349d17a89268dad4db04092b5124c5468a8e98f1b4a507669534749543d076fbdc4b4b594a2a8d89526e95a4693a86ada528aa172d66ae6fd))
(b 162
(b 146
(b 180
(k 0x44cdcf35253936d250ea6da4b551298dcc441ccd68a524191e59a12559eea3d0c36e8ea9)
(k 0x68cb42a68a9aa5a49e2aaaa0e87cdd394a42eb4f4d6368acac85a869684a68644d3d2d8da2a83a8b2520e9a9121131b9695331))
(k 0x50d2941d3131ca94b498c2c46d2ba2a9e25b1b253074564a46d0710792a5a792d662fb084c2e62a7a5e9ba565ba4e24e5bd263649e2a4943a8f2bca622c6a31b5952941d0b4565a1471b41e3acd))
(b 158
(b 190
(k 0x8ac3c216e59a9c692a9a892d509092b952a63a648a8859d4992253748d1b7299a24c740e587cd5154a95ad9)
(k 0x72cd51501ca6f1ed0e171d5252f1ca11d72db5291e5498488ec3e2b3749c91a3a8ba4e4a61ea28e57da2b25))
(b 168
(k 0x42bec53e36e52872941c0eb0794a5b315244a63a2b4a95652728654c75ca63cdc31d15919a29ba16f3)
(k 0x11b555574dd4754ca90a13493e4aa623fc2d4506f9bbdca1c1d2b0b5a6a1e51ca14ad0b46e6254a8a28698a55072d5f715))))))
(b 171
(b 205
(b 161
(k 0x2532b4f5253cc84a56869314a50d424831dcceb104ad661a76a2a566127e8b55987321cb320c19c9eb2a4cab94b1caea624a67a252f7505534fe1b110aaa6295ca5d24895a8d92b929e688a12e5)
(b 168
(k 0x2744be1a94956a4a8c932247536c1d50e4c4a943506449b620ceb36d0ab10879496a1b697da52942b6428d26979124f94246d5643a7e21afd6d9dac70d14150a7598e549b6e5)
(b 105
(k 0x37bf41d532262e53f52538ccf4855b41502768338dee556d263d21c0f537a048751a572f0729ccd94091249b443f5024492643a0a7aa1adb)
(b 119
(k 0x39bcc6321c830777b90679874ca531534d9435ea5d0737b92a43946559068104ab15ea9f9a2244d1829460916898ca3799bc94a2243946ed)
(b 84
(k 0x5244a9caf310a51a9272c14c70b6c852a799d63a52963aaa1d4e51e4a198a0af512992a6a55a5e8aaaafd)
(k 0x6c942f34acc528ced414df04ab95d27990a76a0a3450538d0d050ba50d4a99ef536c84f7))))))
(b 190
(b 161
(k 0x22f1b5fc50a1a83883d2e52499c767033a55295092684966cd20e3198a60a9a6f9ca9496604ab95ea4f4241d61307b1d0c46d42748a693dea7e9c6445668aa12f312d2cd4d41e1a90a5272a2b2b)
(b 157
(k 0x14d284d14f45f1fa7293e9e942894448a8f21a23ca54b1204777293e2d8a32556ac9075215d65099f09099245ca7a93e6698e56851a049124d6ab3)
(b 162
(k 0x12f2ace51568b9b241b24b533425b2b5a99a4c95ab31474b6f309)
(b 158
(k 0x4ab34752d4e512a8b8c528d4d45cd99794984bac213632ce7e0869f4bd6316ab309572b262e325092cd2f22547430b15a8ea50912224752d58e6c8225d34d5d5ca6d88eb2521304cd33c872852b67)
(k 0x8a902c95552d4f44fe3a9696a6781d67f292d4cfb1c2527)))))
(b 185
(k 0xb398e7dc948dc15494a4a90b3bdd053eea72b1fa28ca94b60a8a9da63bacf51f6424fb26684d9c674154b668da648a6ab2fb41656252c95654d4e54b4f5d70d)
(b 105
(k 0x7566c345560e5acace516a4382b5d23d28dca2e9b26d881414892447521e0f43126378ea284b53989e67952f3)
(b 119
(k 0xa5a0e968b3c1d499f946eb0f741d3fc5ac72b0f572a1276a0f4312a1a24a9bc9b2a49f72a0a10a9528d6af3)
(k 0x9ea552b525055545560a1ee9f959ea1eae91ca7ba0a4394683ddc254e536b044290e4a9eaa49b2839465aa7e861434ab451733cb5285e72114975a7a92a0e252eb86867c150d2d4d924ae51d68709))))))
(b 151
(b 168
(b 190
(k 0x58d62fb4745aa5eb59fa4381e59285539a31714b319166893f231252d6d294853ac59e7e9da8e9124f54758d2d4a515474eb07)
(b 205
(k 0xf34bcd94fce531d371a29f94e43c8c5cd2f3995225f6712f91b165a06f3ba15b213ec519c1d67aa92adca085589133d3b58f1b)
(b 180
(k 0x4e8eb493953d0eb0d2252511b2b5caa913f92a7a51892d05055155172a5a85)
(k 0x1631b1d56162d9d414264eb3d1e43c99d585894a67a850da4ca523296a42942c71ca82a6e29d058da5e8a989949faa903f5632d8b858a2e464b4b18d93a83858a149d624651d4cf3b65f0d))))
(b 161
(b 177
(b 185
(k 0xfd256b89da2b69598dfa8acb5290fd43a36948d6c7098a4ae97ea7ae5)
(b 190
(k 0x4aa1c43ac6a71ac8f12a8da0e539ca8b096caf16afaa68383f65b8b214e5ad9dc1dd627e853c350a6d8791445b1bd2ac1)
(k 0x72a9d1b1ad0758c2b72596ac694a56494a9729dc2165a4a95272a2c868adc3525ac9254b5fa4f652c1)))
(b 172
(k 0x2532b3051b24eb9aae9592f46cc54ac46cea71a4a8f4a65afd092bf5599692d07ed465b4f5365694bdd07)
(k 0x4bd0512982925058a14a974b94125aface772dc8b1d68a0f33bd7d29a78b193cb4c77ec6c96a368398e93a4715)))
(b 119
(b 172
(k 0x5453149eaf174ac5452a7a9fa93b64aca9e8289c963277ea523a9c72d3b40c19fad4ed1d63aa2a5b07)
(k 0xa9515552acb51bd2549c5d47a428a25acc62efd04ad0ae57b83ba4f678bc14415da4fe4a95a2a4a515988b51d4afaaaa9155175ca82925415024f5da96a163b07))
(k 0xcb398e9ea589b267c3458a0e8ec1482a0e8aa1a63a3a68858c55b2fd22a0e5a5dbca957d495563a71a5a929ee2ab1749c5252d3ba4f1b15637a4b4b7e8729cd272c60a89))))
(b 167
(b 190
(b 161
(k 0x2234b4ac48e57293051714d4bd5359d5b889fb1b222a3a5e94a570d)
(b 141
(k 0x4255b4a5214bcb33354b0ed648a5bb65e43566909632b)
(k 0x33c5d5158ea529ea3696ad48928428f119e9fa8da5290820592aca969e8da44b452946d218eb94aa8da909b2889fa0ea892b4912d4815986093e852d612cd)))
(b 180
(b 199
(b 115
(k 0x40ad4a1424891a24f8eacd)
(b 203
(k 0x17706f42956e52cd0d284cd1f2df)
(k 0x1bd1259c144f99242a5e7ba432b424416ee9e851b94cd84c6c1d6ee4d906b199a5983ddca813193213c771ac4aa0d3e2ee9d2548955827a243350a36c856717f9496a72c2440accded1)))
(k 0x2372f2ceaaa5b3420e0a2372172a668aa925abcca9136559be2b2df2d5058691212adf33c753952120d5205145b7d05284b53350b2b))
(b 160
(b 172
(k 0xbcb7d233dd3945458a7e66a56769f729)
(b 100
(k 0x22e84b94833ec9cb7c37e5619244aacfb4bcdf20e8645864aae6f29)
(b 118
(k 0x898db9475194ad2ad152d4df3ec225325692a418ea53a36959f729)
(k 0x274b53f52f46c7545c242e58b9fa97a1227dbe7d841a74953ec911d437d2a7d9568994d0c8292124294c252b20cc97284fb452b22dbe1172946df685))))
(b 161
(k 0x8d9e6852a44157145e4a7ba2a52d0594a5e90a134315910266c456a3a92a97c340ea42b8e527b9caaca4282a1b2b)
(k 0x1fb0537c8d8db2152d0d08db966f09022d6eb59f8b63c906559be54a1a0855566686ad529968df76b240de40d0d6a54a1a252ed6f83ac349921d9ab3)))))
(b 159
(b 161
(k 0x96c5c669cab9a5b1b4fd4b48c3962f4307ad0e4a82c9ca591111154e1b2d4252739529496374f2522c5254a6363aa6a2c60a919da90816359a8cb475625355347eaae1fb355465a5bd3e1b2b)
(b 168
(k 0x194cf214df3cc5167e5589ba3d4f4cd5b729e628a6749d9afd0ab7c90e6c88db659a2673f23cc13343467e9993e60d0dcb1d2362151b1cd4b72a4e1ca8127d9ac5)
(b 119
(k 0x2564a98a8bca4459224292a7c88bb446722e9525a4092b2b86ad4434ce16b0d41485254ad95a4693a1edf3cc257754fe3a9385692a732440eacf96aa6224de2ee5)
(b 105
(k 0x24c663798e7ca3ab50a59ccde43ab660b9453ea68ea0aa1a1edf13295a3a0c740cae1a8291ecd)
(k 0x1f27eb3446d2d3f5f2879a27a94b50d678eb94aca2e8ec14df0ab9ba1a4aa2e50a1e8da2243d29214c712b86a559a152951cc286958ea4e6d091344cd4ae3aa2a14c77296b21)))))
(b 179
(b 115
(b 161
(k 0xb538c53c44c73e4e50fd3398a969f3290778694e7cc2460de653ace50a86b9c5c2e6b57ea2e425f2949424c4732a5ca0f3312d43c96b0d2a6228f)
(k 0xe508f5a82a48519d6d4323d6705f42946b39bdcb0922423dfa7ca0a10a6d274b53e612cd))
(k 0x19af91e4d9284f3055be63a8ba1a88c8425f157ca5a559c6949ea4a9b2892ce86a6e399528b9f20856696a8f2ace5a7ab606f8b8e6e52accd3668709))
(b 183
(b 123
(k 0x13144c3dca8a96a64bcc56d668a99afd37ced0932ccc97288b53d0d13c9f6f90d66be44b5f21fa992149f66a2a50850e6efd53dcb09)
(k 0x7cc352b29e959ea79b9406754cac8550d377c9eadf15279a86fb))
(b 187
(k 0xcd599fb114149337c892aced0ab4be2e319664fa42f916a0d12aec717445f29f90276a1a94896c5c8308172a1eab16dfa22e689748120d2d82897b7d054541d4919695a719fa9495717395f6c9)
(k 0x50e128f109b191644a4e6096717))))))))),
(b 162
(b 126
(b 100
(k 0x46d2b43d0508db153e439264cda51d075a8d023d91223644c152b40485438eb4997427d125da03510e98da3a309128ca0e8a89bc562241e028d11d545fe75a0e42ceb4092656d3341c5b24e3739)
(b 92
(k 0x8da9ceb41c8535d2b27cb745cb323626f0750d333ad0b45e7214e3bc1e56598bb6bc9445d43838eb5d9fe41d671d)
(k 0x9f404bf11a498ea408fa42a02a7474b307d4983ec14891131d1e4b3404c551af427307415464491646a2e599265d9d60aa9335d3eb7)))
(b 161
(b 100
(k 0x232eb50c46d1a85d5443a37051d23ca8a77cad07)
(b 103
(k 0x1e51e44ac4bb41c20e79589768524e58932c7044cc5623ca022c93288a0e15574a250163883c956e8d)
(k 0x83adc7724cb350cc53ad0535c41d3275a0a6b88daec1b54b4ceaaeb4ad262875552d3335c46cad074351eb1)))
(b 112
(b 86
(k 0x3eaecf92644c5d244932b10ff4cceb748f24ccbb414eb44932a308dbfd76519627c87fbe5ae8a9a6838599bc81859d6af133145bea3b1b828d385a0e20b7375926a9)
(k 0x51a24a919424d128e95e1628f6ba0a5483fe3a629ae7ca24a941576751155891b0f28a9f2bb0998abad2654a5687851636e93ad158284ca4dae7d))
(b 105
(k 0xa387a2249a0e4450757c2d1d21658b35152aa5890554a0e4ca3abb07d498de5b95e409f2d7)
(b 189
(k 0x7d518b28d4547935ccb23c2bd125da6411a99689463e6526badc24aeb35d0b468eb2bd0f35e2a11f0d828893e50594ac457a6611ed31e50775a2a0fae911305474af34576a9)
(k 0xa6be43a6528cc2d3343d2b474556320caa98ea72eb15b58932d7))))))
(b 186
(b 126
(b 100
(k 0x74c451508d7d93a4f8d62e84f9f4892663621d2b11a4fb14996983eba4a74c4894091429e12659328e93f32d1d4c5f285)
(b 92
(k 0x1437bc25313a5150c23996ea197698bb411d98c1c8aa3b13554ff3ad4e44c7928d662123d474ff5d9d45b9de24abf46d3783a6224b1b5d82caeca724c7d4861285)
(b 108
(k 0x3fd4e4e91465abec5a668e97e27e867f9543e4a143841676cb519768e92628cf941d4e85)
(k 0x10aa326683844a4d754cd8e69a3aa72cc474c251869a26ff3ac8ec1d113e54e9d041d0a889fe69d74f22d2791113c9d4d39ea2a2fd314563a11d929a64e898cce2255133889a651a628e9d5d2a1))))
(b 96
(b 84
(b 82
(k 0x37ac409a6f988ba519a6991f4cb27ca9)
(b 74
(k 0x1553a4810e6cb13d58aaa699d29d9de5dcc429d02b69d2589963d2da84a7a749e4474e62e8fa998f26995ea9)
(k 0x10953a342e93a659622ca3a09e2ca9ccb1ccb11f51a0877db2c5934c932058e55074c74cb468848ba8d54881455096393265)))
(b 105
(k 0x8d16e409d20de992dd1a42d8e4e846a8e3a5510b6390246932234995356e8e99441e1a9e9d2519525d9078e888cc56d2a4cb47616147133fca90ba39c1cb113c931fd4e75)
(b 161
(b 74
(k 0xa1b2c8112b979de539cc58a26b68b2314f25dcc4850e6888af5398a5f913779770d2228598a77976a9)
(k 0x21c51234812dc592742fe4a54a9a0ce8d23c9921994174fa889624953131ca9153112c51a11aa94e8d46595e0e68153839c1cef53d7e4c91685))
(k 0xa71523649b2cd320477a3abf1f4b7176638ea37a36408b4c151d69ba45a65e77a7a2ee3a455525b89932c7d2c4c74649d1de9289a4e91e65132a2902658bb54a3a752194f09))))
(b 108
(b 82
(k 0x37a749307f95a9cbb2127d9ae46846e12bb3ed2b35df24097e5f08b49a3a7d99a6b9d66895222a240b165c1507468cb41c99475d66b829dda5924cd11bd767b)
(b 86
(k 0x166a72e9965f93c9911432cf919449474314c93e7327ab29629d9de7cbfc5997e6d9ba3da126598aa9)
(k 0x23a614caec811ae539264491665902869ea5988a3e4453ad0536cf5518589cd0d4c84f995527d09934493668f66e93e6b854c150d475d69d)))
(b 84
(b 100
(b 86
(k 0x174e90f96581f96c9353833a043f175d2651313a5da49833d95b6698fa7511b539da77a5685a1e7b87d9f58a6b95e45)
(k 0x572bced24c4e5d276a1234c9332a3aeb0ba3eb5c6990a2e9b6638a736d1d34caf3aaec81))
(b 104
(b 82
(k 0x4c4df093d40a7afa4d76f9)
(k 0x4c42c81cc7b3128cff1ac8a658ce8d31c6998e498ba6d87aa2b6d5647d264454153d1463990ecb3a4899ee57a0ef946954196af8a835df697c553d424d3988979f6af7ca0a75))
(k 0x53a768393e8d2bc2bcff469d64f89f42a74d72ec3a61659884b5ce9454cb3e55e3ed0926429d8a4f8eb310af44cff499ae7bbe576c7)))
(b 120
(b 86
(k 0xbe7d314bf0ca5fa1297a3a35aa42263f82a1649acc1ed52748f27d8d22a5053fd2b3acbea7)
(k 0xbea924ced2ccc50f99591e83abcf709953883a9ca34e8fa63884a14751f4f758bac29cca5882be0f0d4e93e4990acd))
(b 78
(k 0x3da9c9928cb33a415532349f6869353c8b20f24ca633d164316b30d84ac409997e27051ed073dd1a27dae44cb33ec7b3fd375d85d91b052269bb5d0f3de12a9)
(k 0x82a9c993e51d31c14eeb9fa2a07b4ccfd766baa4db)))))))
(b 178
(b 126
(b 92
(k 0x475766134d07145889ccff0ee398f649aa4839f68d8a93edee878ba699141776d71aba9ea3a85)
(b 100
(k 0x930699ed767d9d6498bb4fa9c8704b4693e8d9264e4453dd1d4ad0ee9)
(k 0x9f2f42c97aa72fd1d2cc234854254e5fadce928a36943749fe3a63a9d08ea1caa5b86f27ceb21507538da11b111e45521c80a148b4757ea1)))
(b 96
(b 70
(b 113
(k 0x8d9bd1541c1cc8b9f91e69926eb0c7444e29796efb)
(k 0xb10578e6754492615a1a7f9466f23c889a64f92624d627d976e921412c8d42a624f98e49a2c14649a36298f42b162733fcea32871ac51b4240fd6ebb4298e99))
(b 161
(k 0x10a3ca9a80a223aa2a74932310869d4859aa5e62a56a196e590af2fd4e74aa4578aa5050aa1a0e95886c45015954d164a9424eb31)
(b 105
(k 0x24cc71314767e1464f3792654a34474de45488abb0b414d79f97e5492675)
(k 0x1d259474852a437afc1d4852ca3a2628e9bc3aa648b31c8654c2420b0953a2a13285a14791748d31c55989d21d6a306f3aaed078e88d4555289))))
(b 108
(b 86
(k 0x4246d60545594db2a45d86a369534d41c4fe1283c7436cb182a167daca214a922d764ca0f5928a7f9b67d95311)
(k 0x274428f24e97e3293e83bac9326420e8b42b341ec9f264da3f916498f25183da4c9e9f69942aecd7))
(b 144
(k 0x13d3ac2255e829a66b932256cd414d736853862369af3d36c994298eb1037cf5d686a3a9d1943c8d6499b69897e2da126b88d9327509dcfe0a8eb6d76a9)
(b 84
(k 0x1d646a2ab131ccd14158bdca90eb455625393a54b141b5625491a4ec14328752a5769e93237a0e6693b1d)
(k 0x1d49d0cd3ec693a67a6ba028ea35050692751a3c98e4c9ae428f75444f636fb046dc55eeb45427ebb45b5d055889929d1d2ec29d767d9aea931ccb09))))))
(b 194
(b 126
(b 82
(k 0x5b53d2fc41d4e56cbf4cc95311771d133539a6519de5d88729ccb54c141527d9f8a15f899a3a69a866301)
(b 74
(k 0x892747fa36a1ba429dd21cd5d554ff50839cf55d59d5531cbb3fd324ec44204c7518fa5f93e4c4bf1b5430114283a26a198e16dadcc4734c9fe4ec547485ea8d072ecc5126628d9965f93b1d)
(k 0x27eb72f4b322a749fe9d15d39a2a8da644c9c68e84f92705474eb74996226931f47f1ed072662aa9)))
(b 96
(b 105
(k 0x21cbf204c72ed1d0c7234999f87f9f4733787fa1689c451d498379f4c7409543a5024c9968e886c2d1d98a2a5f95552c9359cff44cbf3b62275)
(b 84
(k 0x49a9c8b1b4cb204991f4415968e83be271b8a9da4c9943b53e9899669a14539ea8d996988a0c4e2a236c54c63a75)
(b 70
(b 175
(k 0x37cc46b1d5510bb4f932d3088cc4aa54a4c2233d5d8ef8a9d282c6c31cc5579d2810eb3290a999a6888eabf)
(k 0xcb535152644ca9a9ea3a554c446d32988a6658fa5fa142a9d24583fd26bb34e6207faee7b114151541e360de5191e459d2af40899bfd7f2f))
(k 0x6597e85234750e95d97e83902651767d))))
(b 108
(k 0x3bcf944488a370b4cd070994392640946a1882ced0acd0afc44993ea9ad71593e9322a499234db29c9322cca1268b1bd1b21c8d0da3da650abb)
(b 120
(k 0x226a72a4998fe3793e7790e839470b0af8390e4354663bac2a843a65665190acd)
(b 144
(k 0x2028aaec454ca44a0e6b8db1d57659aa4cd)
(k 0x2ec2ee62469d2752a49d0bb4c9524e9de65098a7a8d3a8f2828ca3fd3a0b35da34791b4132a36683fd46935d9ae3293a82af48591b1d576999b68a9ae408f2a93ec4485))))))
(b 82
(b 210
(b 126
(k 0x83c954eb727cc7107539768ba7a98a3a5f9ee990a15393a5fa4a5da3b052422245d9654e4597e98a3af9113539a65fa0e7ba3b01)
(b 96
(k 0x39a9c7d07329a0ebf08ec1d164757e0c892589523e9449901256eb1459023e8bb049849eab14747f4c87dac4c734d7e6d0af4f857beca334c6f1753289)
(b 108
(k 0x13f0759ed4e23a84aed326508b7d9766b9ea7902fc25322c88a3586a0be593450953a34bf035539165d8b2176a73d9a2448db05)
(k 0x5d9e5525783ccc50536d215898e4cb8c1e4fb5399a7791a7c98e4c834a9c99235766b835e7e7d9d68dcf49e912a899a759f67936c2ec8b29e7e448de5f9b7052356309))))
(b 126
(k 0xb37db6c95354c44854e5193e9889d54be4e313d2dd3a5093e5151b4855305131509465b9f28993754c041e53a176ed4c9f2415252656e8089ec151335d5309)
(b 168
(b 166
(k 0x196a72ec8924a112cb5146d9ea42514cb2847d5061ab107b1b67e7ca86a08b11bc8d658e32c68ab70bb1f68a1f72f4ed272765dc6e7a2ee42a9)
(k 0x45abcf746cdb3b4a90f746d62769de83b34143257ba627cbec98a26a09425d90d90a0e978cb4c64aeb142044d45173f1429eaa33158952d7))
(b 96
(k 0x4950f31534e3164cb41485a1a65a7a549443d5414957138ced989968929a4c50d404bf9a85bc945fc04589167d97f0da0a0a6d)
(k 0x29a5fd44f51f5050da7cd0498886cc4a99e89eaa4594860a4cb8c282fb4bd0b3352186858a833d4950d5c5218291acb)))))
k0)))))⟩,
⟨(b 190
(b 126
(b 148
(k 0x2ec2345d3b4ad0f05dc4d66758f6998bb3e851ce52b1ee7677117758e2af83d3e9662231b475653bcb29312a4f8b28b8ae69a3ac50591c4564cc79628adc4d1b09f1fe23333aca6a1)
(b 76
(k 0x22e1bc9950976afcf4fd2bf25107aebb45a532629da83a1f090ed43e0e85a269592b6983bd2d7353d374ae6701)
(b 85
(k 0x2668ea241be262f9d68ba6501)
(b 121
(k 0x284590f429a24224de8506f9da3a84966611f424cc24294299)
(k 0x8e94301224a94e4248de3e8731bc5b1fd3218b0109951c753d2cced308899dcd727d5243214495fa9e82cd65752263a84887c1d3744c88a4e0255)))))
(b 96
(b 174
(b 76
(k 0x1fccd27caf06f8993e3155f0b454fb0accae168a9f70745c12cfa4993e27a2e1a30bacccc21c6f62a0e3f8d653932bb)
(b 148
(k 0x2b6bb3fd130ff5dccc7f0733784f498ee358fa4397606daccacff0b)
(k 0x334154fe0938599a5539a9c21a6d148734953756c4f90e408feaf249bc3699a7d24abb9760ee3d574731b55e8781e9fc8723d9a990da478ba7d8cd2043d4c87ddbd3d4cc928b)))
(b 198
(b 76
(k 0x8ba14712d280a1e3ea2b0713e37b14b79ae998de1db2575a168ca2a53)
(k 0x5316c6b08e3791e539cc1bce6599763b90e479122ec8f4c90c8507f1b5328aa02cd04b15ce62d812e0e4937a2a1072b8927303ac36de2496d3235abc1452a448fa40955494ba21cb13bc928b))
(b 180
(k 0x1151bd5e9b8bb748a692dc45d8ba4c9d2439a642d648b13d3a5193aa4a2aa0295)
(k 0x10f4353f52d1b5d5213b44ee028a857b14ed485154ada474a9abac643a64a85a32162c7869a759159276c53781cc79ac92659539de4585393ec541cfb09))))
(b 90
(b 180
(k 0xa6ba49ebad514545188abbd112d90b5952662b351702ca4e22d72a4388a22c87497a9e93d0d264da264b30bd379647a54824da251854d71dcc506f629ae3b9592da2a8f2ccc2bb)
(b 131
(k 0xa90a6bb4f22b77d5c67b1148489494fd)
(b 152
(k 0x1e577113ad3d)
(k 0x1e6223bc2c4d5266691e3c8ef0f3acbb0a21a311668de8a9d65d8468a3010e25e87ae9224a9266e2af21626b0b4f576a09f642c4ce228d8b38da6a2e758eb164514cd15059859fe99a3644aeee2c5))))
(b 78
(b 131
(k 0x62a264f91eb13ac4dc869797abb13d5ea6e66a1a458533149f42d393cc44fd)
(k 0x62e3462a2f6541d0f075cf4cd62ae27dc2441e1e629f60495e8b2932a4792668da16c55da5646d394ad0f27ac544d074359b11))
(b 84
(b 162
(k 0x2174d059859d6daa0e7da348599a759af51127b3a666b90b7da0f65)
(k 0x76c1cfb0d199a2a89aec635da89a3292a428abac298769da5e62b5c2360e0c242c1d9a699ae0f40f55e42947895e48d1842cd641ed05771d))
(b 72
(k 0x2cd1b0b4251d4f5151da7e8f28ebac41e1e62a3a41dfa7792624cfb4f50b45622cd0f26291a8a90a1253d465598e84055f5521539434797e85b24d391e44791a3cb144c8f24991aaf3b622bb)
(k 0x3ba34fb3149f23d074744751aa898aeb1652c566d7)))))))
(b 180
(b 111
(b 148
(k 0x7f93cf70acbfe66759eeb3a4a9ea720cae352c89c49ac62a7e57aaea89ee50a9676dcc286a282a7a9c9ef1b)
(b 162
(k 0x4dd07312a9a0eb9937a5bacd7159939375ce66979a2ff0ffb9a4b1b)
(k 0x5950946c86a133d050c6d0d9e862bfd25556669ba9c848f63f94227b0d28c7f214551851b4ccfc6b1897faaa82a2654c544451a9ba168c9d68690d44ea23fe2a0e2328849b484a14b28dd660adb)))
(b 151
(k 0x1266a8de6b45c29574814241ad0e499464c9b662832b6c9b91afd5757326515479a28484fdc139ba542d31337ea2a54ca73444f696a094baaabe92a267750e7f07)
(b 131
(k 0x4fd1544c8d89ea1b79554f79fa0a0bd41666ff7e9524162b11)
(b 121
(k 0x11311b9ea26099acde6668a91b1cd154360b1150c95a1682a2aef09fc2eb2b7aee459b67ea2b07)
(k 0xa988bf459454e92241d295c4a728cab282a36a1c2d09074cce222231b8a92a77a0e4fca71bd1346577495050c0dc6b282aa28c9dee945616a111137a368395f3fd1b9981cd42e945616849eed5)))))
(b 80
(b 162
(k 0x27292c2c79083c950f555113b98ad515583bad0d2aa63a6ad7099bfce94dd2b889d6a1aca929df05)
(b 148
(k 0x1134f4565db250eb8690d82b8c1019da86b2c4af23553b28cef82cd42aa99af2a185a6a8b8f24695271a720f7ac9535b273336a899c2d553fd9919dacab6aace51b4f60b11)
(b 134
(k 0x13549492c253938c7199b0d13988a1251aca54912719a705)
(b 197
(b 166
(k 0x16ea30869cc873e95e3cc44a934cef)
(b 172
(k 0x18a9cbaccd44421cfa63b5c3eaf28895e6691619a539cc6f1f46b22eb2a1)
(k 0x1414853d4d55942c3ae6e1f6567b95e92a730135c6a98a769af090a1a09da84a6aaea4a266aa35d52132a1554c52a4f70fa54b5e7b11)))
(k 0x1093ca152141555444286169ea72999d682c341aa85aca420ef9ca861aaeaca9e8aea43414961222e54b5555334a107d6b837c2c8b50c362299)))))
(b 100
(b 168
(k 0x1712eab4c14f72426aa7aac9f675a6423dae448ca5da1e578fb15)
(b 179
(k 0x1053b53d5349eaaa6da6aa6882aedd3111356aaa28595582bf410e336a847b14af5da16445af15)
(b 69
(k 0x222db2553d4547d06dc151571939415fa9096eeb1d20d4b7444e94fc7d82a2a57857c4517455fa7baec82a2a879267b85d9dd0b3ddd2d5)
(k 0xbb3ed053acd505727cf612d1e39b1421a7d9fb5c23c791f5d68592a88858a23156b86dc14e920b154e5190ca8a9323dcc5454fb110b65798afd5d8fd455131fc9d3dc3dd0e3fba49327dab5d))))
(b 90
(b 172
(k 0x1da579e41edeebb0e64c9d245a845e53d889415647d2674d3a542a89fa8a9c75d0f73b5d66b)
(b 176
(k 0x119494ff2867fb154110ba19ff0f0ffaea7a4ca2263a36d7)
(b 184
(k 0x2ba95a26fb3351b3f55113257a370b35c42e223b4f76aa36669ae7e9844ca32719fb431f6718a2328b64c91a3a4611e48b265aa7e83f4aac526576265aec7)
(k 0x3dcc7899fa87c051b3b44f56d76aba9aa9a7fc840f2b79aa6e356024c87fd34d57484ae7f792ce7fba55b46e7b1150c4489fbae025b9fe4c84ce34e39ea8642d793ac71ab2a6abb4346dd319))))
(b 210
(b 60
(b 172
(k 0x4aceb35d050b77d9d6444e95085382d741c6eb74a166b1f6829d709)
(b 168
(k 0x92ccc7bbecff27e8ca4ad707953bac24a796da7f05)
(b 148
(k 0x135404fd216a1a6663c947b8e6a1c644961682aab11)
(k 0x105ceabab6add4d1e41b7059ca9aed1057e9128da426d91aa69da50cd476a0aaaa6663842adeb620ab76d850bb69a2730746d3326420efba1d754d7ec944fdd699a223553392a2701))))
(b 70
(b 96
(k 0x86a22b73e8f280cfce312584a1a1774d71a644fa6a9784994c9923d197198ae9)
(b 108
(k 0x12c9f184ff15582a02429da18485849fe0916684b8c359d70d)
(k 0x264fd4348f31421a9f14a6a20b0d849f501099c45d2b9a428c8c2769b64ca369aa022ec7936e12710f23284357671748de459b64ca12e3)))
(b 50
(b 168
(k 0x1fec53b41f67a809125bb347bbed0d04ccf2c553bac21a7d9f9c6d708929d0a38a867f9b705)
(b 126
(k 0x80ab6474fc7d2dc10b7d92bf471a64ae8d63098eb9a32e9)
(k 0x31c7d234653ecd74150d08992a6aa6a02869250e30d4cd1b82bf417685999f67598a8790d6b932b70bb448c28096e6b8fd4151946d11404f286932e3)))
(b 168
(k 0xbb4054d36c4fe0a6d8c2a6adcc70c750a64285327da0a7598a26682aedb679)
(b 179
(k 0x20a888fab74f499284e3)
(b 58
(k 0x7104ce9b5553905234857eadc993fcc71054cd0b88a6a8c932e9)
(k 0x8ca2290d34db099a86229aa32e9125aac040f2a1748fa4c9fb0d014b8cc23c886a0b5f4ecb33456e4c8458a47d053749e47f19485265435d)))))))
(b 70
(b 162
(k 0xafaaaeb0d53565544e9404859256ba8687a0b5d0eb748e25b8719e4412dc3fcf28aa0a59b69ae550389febb3352610ebb5791a42a1e3fe0a24b0d52d955356d6b9ac42e32a8a4a82a2b1b)
(b 168
(k 0x86994e32847d4841aebba0a423e99b4d545051197da6a9091a9299adb0d74ca0a50a03151aeb6b1663a7a18e99316320d7899d78d5461aa187d4660b3f)
(b 174
(k 0x7d4153d11674a840ff0b50a7a82d7515105899d28a8829f4a14f515859ac2867a4f555748f31b14d39a0a4c9552667a7fa2a3c90b554ff1f5d2272793ec4f4fad70db5dc1442dd24ca861b81)
(b 144
(k 0x3a57650a1614c34fb1d72146cd71fe1d2bb284d7265419c98b1521a9ca2a74c1445636aaaa29ea828289ec54993a5d6236994f5af19)
(k 0x10d052a6a2a3a8de8d8754cd046261a9a85dc3501a0aca82adce9)))))
(b 60
(b 220
(b 162
(k 0x4952b15f0b434ff0af8aa329aa4a62bacd71256a99a6bc6d05)
(k 0x8aa254d10a998f22e30d495d66b85c673671e52f8a9f64be0ae34843acd7c48d731d0d3fc858c83ce860b0905a4ab2524b09539214c9d2266ff44d0750e2ad5))
(b 168
(k 0x15113f454f230a42add74bcd3413b82da50a63a9b2513f92a6aa682edb789a88fa4fe0b0d)
(b 212
(k 0x71c550d5c482cd54d46495aaa30a323ed334ae1a7fa2a0799ade60b1125e7d9aa3c9114cdae50e0a8390afd)
(k 0x223255bd5551155889faa8c342bdd2509af350a188a434d0aac45264593220afd35515465d21f6fd4469a5510b7ea0a90a328a88ae25112dcfd868af414a120a85c4475bf48aa2282b55d26b))))
(k 0x115b8a826b9da1e5413a60ae34850d089b898d465693ad3fa0844d046582c248b8d60d78a9ad125996e4c8829e49984b5407a892dc71534aa49505214d74650f35892a14ff50d058da1afd))))))))),
(b 123
(b 121
(b 105
(b 159
(k 0x16f1147444656733944f21e83a3a93a0a99a56859cb551097286f5160e50a174329e839f216a7ed3e5b0d13a259322044f17c3f5588eb945f1e53e27cf339d072248b19c3f0e6a1a64df1f)
(k 0x3fc7e16a11dc1d47787942f343447d1a488eefd3e479bb411f3fa3616a181fa348743d0b50d2b1ee67050de5081856b1d1648982a12969f2868989d5db07))
(b 106
(b 99
k0
(b 77
(k 0x254de4f1dc274ee4892a45bdc23b07828ee40a3c852841be0e919f295a664087d205ee3cd0b41c40a1af74164223a852052d285053de129f)
(k 0x11647886ab11d429023b8f25091e0ae8520c41a3c869f06f3dd1f55a0ee7)))
(k 0x8910b071fd234ac1ef1f4152b369ce3da1a3087b97c6f1ec4f45aac848f6869ce438f27e81fc6184ab5ca1ef0d444fd1852a2123b39c632250a93)))
(b 106
(b 163
(k 0x39c474b6849bd2d13ca70b1aadee3f8ea259421fd0207955a2c7f204a7067408fe6ca84deb346c8f)
(b 157
(k 0xba379ec8b1fc1ccde4b47f859ea418d90f63cc2d0784a3621f1f1ccf74ad1b73a7c2167b47cce08ec7c7e3a8ae3d9748fa04fe42c7f4f87f474446160ca84772350f22cdeb3)
(k 0x1fa9f41417556159ce13ef73f6666f9ec2193611e29a7c23e367b90d160f53e4f7a8a7e0868546d2b27e8dbdd169f19dce538f71bca10266a982a347e0b799c14a139cfd3e4de409fd671f)))
(b 146
k0
(b 100
(b 157
(k 0x65829da839fa8d08eb3d094460a4a9fabf2648f4549f)
(b 163
(k 0x2fa4c3b916ab37ce71262150546cf73b4938484f2adcebf1ee4580af2d82974fe7689e24d428387913d0755acc8f)
(k 0x41d66ab16c832851537c0fc2fc4b59e8eaccfd2ec144b4693e5088d2acf73f49310ca11333f60ab3224df39d171f)))
(b 105
(k 0x3dc23acf4551af305d859161bd563a99e498ce798f20de4f0de409fd0750c7c3fa5a1fca1499028387b97c4f5591d2ac774a493047d9f1d278e63ca84deff)
(k 0x6d4acf3065849e7051fd1537ce7027c250d254e950822dce9d89e6f558fe53bfc498871febf0ca9327cf31ee0a1fc1ce7f8fa4d0727dbeb7))))))
(b 147
(b 121
(b 99
(k 0x5ac364699a2a8d9f6b1bd52b24686a3647be48a891ca63685a3e47a3a59bf423ef58e893314a1216467d91f0911d42a1a7c9670715f94a568e8949cd5f49a3e84931314e331d1f284b17aa0f13)
(b 87
(k 0x21a713f4ad38c46c937c9ea7ea124dcf9454733650941e3a20e8148c751f289a4cab1ce1ab5)
(b 83
(k 0x10d48b1c4aa127eadd072847e923123a2c35154ed2742d8a83a56b12467d8eeb3)
(b 105
(k 0xe63ba043963a4b61af741cfd)
(k 0x22649c250b4550d1094283955b0942c950f94a90b0d38d26b741cc72840777aa063a256f93f5091dc90a3a93bdcf31397c9e684a3b1349a0eb50f58fa26af9fa8386f435074b5deab)))))
(b 97
(b 106
(b 95
(k 0x86cdd1b47c69096409131233bea31f46ca934c74475ea1e5fa54a1a42a0e23b3347d454f51579c3c8da6684a1e11d7a9be266f9e6859554e50f60d1b5163e93)
(b 79
(k 0x87a3443e2679a3e7f9c6869bc851dc50cff8e9e6839fa8490a3b9c68109993dea7c88ea2dfe8585947e4e79886bd5393e43bcde8fc762693)
(k 0x2049649a3e5893c7b07b8e88ebd50d425267ca0e8dc4c285023b8f28b926339663d51738c4b43cef426266f0f550a3a558ee24a50a1a391e4851dd023f51d43d0913327bfcf31e67aa1a7cc4d268f)))
(b 146
(k 0x929dc7f49cb323c49e1e83a127ca3b1f037b16128791e15b090a95696e9f23dfa2de0f3721e43d0b475174f91ef30a0c25634e5ea839e67c8b72b63b13)
(k 0x8fa8566f541cf94542266a9fc9f42d0d3d58a1fec52ccb10d9475257aa1a83a84ab2923a2ad8a50a542b5426a96e7993e8508f9fc7727c8f5588d93e83a1f5f0a7a1c9f62ca48f6a966fd)))
(b 157
(b 95
(b 106
(k 0x425151fc3dcd6498068dc8d5f22c85a2ab1823612d91ac958e92c37926429530f16345e8e95898c3d2b47666474b1859ee43d094552b27e49aa29dc763e73)
(k 0xa110f7aa5a0eb0f3f515514b136d5248b949d))
(k 0x24d6a2847a88fc74b73f4ff42d267b9c6b53faccb131cc5))
(b 163
(b 99
(b 106
(k 0x1f68d2ac8b0b38ea7a86a044f65250a12599b211334ca509364b38ea1a6f1455dd1d47cb32787796d1f19e263b91693)
(k 0x1aa6724c316128683aacd16fb03f8ce89ca5564354245894d8cc57d9aac72128aa728f9aa2ac9521c6abe4d947e529d))
(b 101
(k 0x15a8b23ca920c7713a37a0e4ac454ee49ad4914799c3f5226d91515419e5a8f9f24195b2933d3a2530d42425b279496645bf4a1638ad3d49138d0d4556a7f)
(k 0x7d98e8723a2664f31c16cde9d3ddbe45895a75f624ca13ec8b3551ebf2d43b87ba1c8f1bc47c753fa4dbe1269d50823e79bfa9245a2647a4d635a9f6b3)))
(b 175
(b 79
(b 101
(k 0x1eec70dc2d63e949ca989530f41c4e98e859f28a9c654a1a9a9aaef)
(k 0x6f7aa5687a6683ad42a5ee849ea23e8ea52a6bd442be50b4ad070936f8e537a129fbdd6a9f1aac527247447d6b0f7a90f11d7aaae48c7d3d56d297ba0eb3))
(b 117
k0
(b 85
(k 0x4fad63b094341a5395a94e959665597ef908fca6727288f93e55ad63af50df9ba4694ab66a9665f956f7)
(k 0x1f2df0a16388fc750923e2d8ee3488f9646f4991e58bd56a6aa9c1be3a8fa121428ea52a68eeb542c9d7a9b61cab50e5515521cb1d4256adf3d4db31dee9f))))
(b 85
(b 187
(k 0x1f68729d152fc9f474ef14e8b956598fe156b54e51b3ee1a24d1520cab4fbe44fa1a5a94e8ea2a9191efd)
(k 0x869fd072847e819d22f74750e77aac8f093849427c9f68390aa71de8ea2a838a9d452d46df210949ad5fa16b0d3d4e5424fd2adee9f))
(b 105
(k 0x24c794549131d4911d49bf4f921d0721a729565a9572749187942f7)
(k 0x21eb509dc3d8e126b50f75a9b70f21e4e96aac2b5ea7e9f25b9524989dc251d4dd453e5070ef859f2839ef3f11d7e9428aa767ca560e70d7bd456a9f))))))))
(b 99
(b 163
(b 126
(b 175
(k 0xa32224e63a839f28489cc44f95248ec1d1f94d8d2118afb1298ea723a95a42a1271a1e07f9992c812ad8b2d10588a3a6288e99eb52c4c547d471b)
(b 180
(k 0x8d15323ced318ee1229990637afc67279660cf291bc832b60e9d46c8b05d4890a4a9168d89dc452313b0723cb322d02b50b31fd2341d33314ad4096e4c91aa3)
(b 195
(k 0x678a9db534ccdd20aa488399ca94b43c946ed41653092b2408b1a0ea13398a45a0a549057d841653534de5b1122a96a1e348a37690a4f60ae3)
(k 0x1154a42a652a69665753d3a543112144f653093b42376362a0e879667d8de76be42ad1654ca346d2b374e34249e6288ad8d1b91833a845b22c692ad1e0b62c942339675348c414ee50966a323cdf4f))))
(b 105
(k 0x750cf518ee45a349331c374ee7198e48aac1bd39518ea5498e3292218e6528c8d48c75146409fc1bd3a3a9470794a8412d16269225089995c774081e4823ba04de47889d2d331bd26b5)
(b 84
(k 0x2c50509d8581f8ce4789f291fd522c5468d25282a2a9ca427aa3aa1252ab)
(b 63
(k 0x3143394645862aa46722df656a346f08b19c9d1fe52ab)
(k 0x37a3f534d4f551cc54ad3b48d072169191e7a98a959630ed051dc74a0a8491f4f99909445050795b505a2ca60e28441e0a62ca4f58996c5091323d6a7aa5673)))))
(b 121
(k 0x9dcaced4752144d050a12150558a24bba3a4fa76bc8b5988f93b52d63b5421e0a768278ceed949224cc994761ab3)
(b 175
(k 0x2d416d0a868df0547c5596a8fa6644a3a59942415f68b23a77942276ad38d1b4360aa3)
(k 0x23a7ca0abbb552142c890a4a75da7cacc5a8b62f9562ad121c7757d88291d66166fb2251d2acb58fa2c1073b82854c153b6a9da5091299858b544094287ace3ea3))))
(b 121
(b 105
(k 0x29c3c19e3a2b98f3b096b1d9b39a3b2b0f2cd98e7a831ca75387a0f0b)
(b 106
(k 0x21a570739dc750b25a11e3719e362b926ad8ef4b6170923a3ba12898e61df0d859ec426769580e77540c450574827c463a0ee398a75341c56a232b96847abe9193cef0cec747636d5)
(b 104
(k 0x42c251108514eb63d8ce771cc434f64b6267e8e66acac4aa5242c2c18e6722c594483cb1c751dc9d6a8e71b)
(k 0x2349d2543f8ce3b889cacbec708542c5f4a58e7292a0e9429021d53234b1d1d255aa3dab489))))
(b 175
(k 0x10535433839ad6363b9bc5a9aaadc7ca915fada3e23e672fd16ab01d2731ed0245ced6a11d549ce36df1364fd1f3cd670b5b3a4eabbbcfe1df1d5a53f4246391d5a92a58cb44770e9cbd4e70b)
(b 157
(k 0xa92123ba568dad42d5664da130b)
(k 0x276870b74e9672b224a922284a3a909124ec9b4748759c2cada362f8ce9d9124895b19c279231b475aa6c8ab10d5a9ec4347c54a3a8f8c74b62276a0ad5226568b)))))))⟩⟩,
⟨⟨(b 166
(b 210
(b 177
(k 0x7cc4ca3053c4d168d94a799a6bb4ac385f245b242f62683a36116ad2e67e226ad2e5be46d2b8a91b6dabc4294a27258ae4a50b15c9f67e3791b8a97e0eb1b44d03294a330db6c1)
(b 165
(b 97
(k 0x2947d2149659a16c108a9fcea52bfce507d5e966f1)
(k 0x29d0a5eaec734ac2ed4e7890e7698a64b34215268d9a66d9da52a566b99262bfc1a6bd569c27298aaf14a03aa1d52db5e89f62a1a509667284fd168c94ab1494516268c8b259b6dc2c1))
(b 171
(k 0x146d7042d1562c11a6609428989fb04b99d8e128d66a717260afc1a6ad5793edf1258695a15b2579a268cbc45781d5daf560a0e92a567f9e6db)
(b 153
(k 0x44d152ecf136c9f2269728c609e2899ac455fe83a4a03186a952f78a3e1e260d151560e267d09f95a3e4b9fe89883c55132fd833b)
(k 0x10d899febb4acc93c415b13539457f9e30715e83a2695a763f90e4b9924f845ab4a34dd194ac9727de335)))))
(b 198
(b 110
(k 0x27270a1a769667d99429e266f9f67b9e2851ae7b9e279a26a5)
(k 0xad11370a151910d6fa2a8ba169dada435e2a511356a320c17ba2ca71eef142889a2cb33c4c172d141cb177095a6f82b6273f7b9e2f9))
(b 146
(k 0x609f56d1d4ad1831511342bc460b6c182a7269b678a26598c5384a3304593e8f73c55b45)
(b 98
(k 0x1e65e9f4754e4c313ead4649ba2a6f9e24186b3b4e128d1981aa4568fa6b93e539829293a6d9e6b9)
(b 178
(k 0x2ba15ebd28d453a92e2ab6c85146b95c47ba0685a763693e2ec9f89889aa5e24b9ae2731348572ad)
(k 0x2e428abd698f760a766b93e305721fcdb2e626649d46d8a3625135c836e14b93c5150ff5da5a779a71356ce503))))))
(b 158
(b 210
(b 177
(b 115
(k 0x89a2c7d46cbf4e444d4e4d95e51ae42bc653b46d8cb6cf1454f9089a64e12f6328fa926d9f276a7226ef14fced868c52f62a95)
(k 0x7c92e64cdc435f25c9a6f347c8d88cc2da6708ee93966819726babc22d762bdf20955dabcc534cb93e633130d74a853a2caf5c9da25c774551b44cd73c5217ca6aeb))
(b 171
(b 178
(k 0x2f54d60b6c852bca32cd032b4214db57b4cf1166899e29da2a3b5be2bd1334d3b5269a950f657946669beb9)
(b 172
(k 0xea7b2b513394f12cd391b43c54259a74e10cd2bd727093a509be852eaa38ea2bd47a693a768851b46f37e7295)
(k 0x70a274d4e4f3274e50bd3762612789b1692909ca2754d79c551f1492bda6788b949cb33045e93291a55fe4e4b92ce3e728d7095579464fb4cb32e5e735)))
(k 0x10af13b6470d2325ea1a599e26e9c2ff04bc6c51d2ef186a3e25c2653b9ca2ac129cf189bbc8d94d4553d7fa869b860b7521384855353d89870ae47fa2657b14f14fc132c1334af4ab5e3303)))
(b 192
(b 90
(b 155
(k 0x975e966649ca75c3453e729ea2ef317622c7ba2ebd375820935daf59a75c64ff)
(b 165
(k 0x27b251173151557946299820f75eb04ff324b19f69fabd321ba8bbdd1719)
(k 0x57acc2f4af46dee324af2f51f464a3859232bdfed325cd704568a9936ce14fdee1395ea654d2bc7936e161d74525d1b4e5194fe2ec1)))
(b 146
(k 0x7888a85385193ccad275031e678946599c23858345)
(b 178
(k 0x819d53b3c43df0270845b4d5a4b9b48d10b17a85b05036d81d55e7bb4ccd35c9727d5b451035d93e6b8fe3c99a7b9f657966b9)
(k 0x172d33042b4c1a2a76938fa4e8c15c9ae6493f4940c518b2a29823686d78a06304ff3ecaf3dcd73c57285))))
(b 204
(b 90
(b 178
(k 0x3c43de2657b14a340c25d761834589916dd00da8b899ecdd3153b7b81ed82f7314d781b842e5d62648b1e4e1608c155cb9578c158d392e4d715aaf1c2973162717)
(b 172
(k 0x15f0bb4b4cef395494e41d7494e616729df2711b97a46f913d4296636992f107da7e91da51b4ddee8b869d14a121445d164b9b67313)
(k 0xb53ccad0f9629ba798184fac589d246d4e4853b4e10fb2e6926b9e28d9fe87a0651917025e7e7da36f7314d7b4a928bc4dc2799db25)))
(b 110
(k 0x4341f4f64595a6695f491b4a30fb524a73c61a9c856c9539524dd45e263acff44caf4e642850bb708e2b898a51890a2caf3eccd3dd5b19)
(b 160
(k 0x1c286ce4df3fd2343d1540d190eb86a6e6b982a0860bad1ba4a2615e75dc5132b63317)
(b 200
(k 0x40cad92a147545d154841b582709e690921215a651ad43cd2185a2e9b9c2e501c31336e25b6728ea429a609989b6c40d76e134cca08557b4c9f3c55b19)
(k 0x10d2d5132147bb5b25206a4a2672c84386723a886a437144c4540d6a76889a4292b04d34e4ad3c50b6d46412560a1b69429b60c0c4d32bb28d6a1c2c1062b6d7656c4ca3336326d)))))
(b 90
(b 172
(k 0x9fc94d342cdf46cb945d231179c847e4a919b68dda46064b4909936ce5ef133e445d2e4e51789992f1)
(k 0x176a4854d3f2ecad46c97b4bdcc570a731343ced3ccf137c9f9e235d5b4fcf13acc189a07173e417b258bad29e9e67c844e4ac53cd173e55da49cb15))
(b 160
(k 0x75b7ce543d152b65a92e8990a10b9d7298278c5d39)
(b 110
(k 0x8bc341f5824593a6fa7659d244f61681a1a2fca7899e285)
(k 0x2b4da70db43864a9c881c953936a151510a699e690a7651a3e9e85697a69c950d3cc9d28cdab5524e506d569c221ac14e4f142860974183033c5391c9b6bb28c8ba1a4e5e651b4d6a1e70b455cb45)))))))
(b 146
(b 160
(b 198
(k 0xad89bccc53840fb2d4fa6e9f9f62b442b0cb52bcbf89966e72567099a4596651c0c2bc977598689916909c23dd133c55b17)
(b 204
(k 0x13225328754dceb1d717b8a350d1741272f86a5a81b844b95e819f67b857952c573a72ad)
(k 0x4352f46d0744c95a2a83a267d2cc8aa428da0f3b15f868304aa7d2d49d2cd3b90c0c968fa3ae4286864c35c26184ace2c93152146c4bb0d3a176933155b17)))
(b 172
(b 210
(k 0x2d4305ce7da428192a459e67d58439d828383ecb26bb0606e14e44e5e257a066bab445de64ad1751cef42d233acad28cd778a0e27cd78198a9d)
(k 0x11704ade27dc09c2592cc2695ab89c2599b609d78dd5493ed14192c5819ce8989d28c85465614e5e295010b4573b05f61b6e72b4cd789e635d0f4841f52a8cac290cae074d))
(b 178
(b 165
(k 0x22e70a425094659d14c6842b854136cc528d21a282255e45ab4e14acd4a90b3709469091656860b8466ab4d72bcc554857ab430532e135cc922d2b4d)
(k 0x9aa2ef1089ab62e73982fb04c98a95468a2b15b6548515b6c1709453c4a922c0f1a2a56824f9a654c4d5af7))
(k 0x1213c541254b346cad44de70b41cc10b0cad3e7595a1cf135c473d853d9a93d44ce730682f71179ea4289a0f03))))
(b 142
(b 160
(b 194
(k 0x236869feef41d23089cbd16df2cc37e8a87a469682d63ef786d044dd1b8396a6e8e71ef1b41d274ae1a12eef27d45434b9234891b40ca97778657b9131b06d094895dab6274d)
(b 210
(k 0x2b5ce6fc4c60857c4dba9b89641d5a4e91a64c5c4ddae57889984b1276569198a7685fb9d2337d0344c8b9ce77a36c142c34869de6fa468ba061828995f0351d2f48c4fdbb1737d0b21)
(k 0x89c6d2b4b52f39d0345c11b5b899ce7fa4683d2427ef786a466f9baa4a2e27c48f322272d4ad4d3b4fb40ed2c4c34b945d2a13ef7485032564eb130d5ad0565)))
(b 172
(b 165
(k 0x1b69514560563193bd615e409589aedee6ba56306420cab94ae3276d3460a325794632858b054a089cfcdb7bb050b4ad2a5ad0441ca5254ff7685aaedae9197e62852ae65a97ec13fcd73ae5759)
(b 175
(b 210
(k 0xc19c92aff08542d171e50737e56fb3ac9f)
(k 0x2edb7797ba544282d5823b8ef55d2ef73fd2b4d23e7fa6a96ce44a8a52c51f1173936d2d2d44fd76ab8c52c59d96a3eae89fc7d4b3ed1b55c289626d98b2db4a55ef4148507))
(k 0x15975ae29aa9a83bec0957dd660eef032c6495a682163e8b4b4db2ecb5a0bdc42d829aa9a7797727)))
(k 0x14ac13ed4520e0953bd0bac9649f60a1e59c9421659505826fa6b190bb2969a9ba560215734d90da4265825c9be5f8eb03c9adb6b49164cb054a91891af4838dea6916c137d2b595464b03)))
(b 106
k0
(b 134
(k 0x14b0b3ed0f45d074e4e7292a2a4e52a060798193aa4a56830d1fe075d65830342cbb2e4fb3cd0d52c8442d35304b32e68a9d9fe83a4e0eb60ced1717a8da6f072ceb319)
(k 0x2b5610e76f9ef9d1ef0d4542be2e5198a369f683a1a7b87137541214bf06549c351b19aad73d34b31f683841dcec148cdfac9f2ed))))))),
(b 115
(b 72
(b 160
(b 172
(k 0x11b08da65ee4f9726bd6d4b3fc8d9ce25ce77b9773708f739929fa367dabc3f82045d479fea269a366d9f6978af3dcbb35c7d45eb713)
(k 0x13d245211495bc6c6b93e7b89e9d5132dcfb8daa6e127e122af23c9f09f9fbdc6f4766e7db9c3fd5e6ba364ba56166692651d4f626dd))
(b 164
(b 112
(k 0x25c2e5364bc345d0f48d0bb4bb74564fa3dc8fa5689a62b94db0d03)
(k 0x525133dd2b48408b594c5774de1a8191a44cc934c974fb845987d8994e4797657a3283b7444d86adab29e916b095e6e9fe4e61a8c84c6de2556c989727d464b7a667bab6a89875945e6ee7))
(b 142
(b 180
(k 0x9c9b68697696bfc4da1a8d88dce52d36d3ef708d5997703)
(k 0x2f6067d8fb989ff4d2b28da06989f73d089cddee7fa632d04e682bac4d02b4a4e15f0322d39115372b62295b3fe7297a5683c4eb23ee630d))
(k 0x4dd0740d154b521474fb226839f6579cf0d06d6e8f68795e8d97a0b247af50330c7b244990b38e91e4ba2657b75fe8b89fc4cc94ac4b9596191a81a36bd27deee9))))
(b 108
(b 112
(k 0x499f51d6ebfc0b359498f65794e45a3b031321ee5da646b2351725c21af72c91a539f68af5)
(b 92
(k 0x8bbd507086bedca7f8db593dc7aa1a7da06839a7451923f91b39d5e3d9165d83bc5c972ccbb8989330c751ecd346deef9)
(k 0x1865d27c226d73e91627c1f626931d4a72ec8b7c95edd3950709f3745d508b327c490b25d2a4e522cfa05949c0d1a6482cc0ca726c972a426e6b54a7cf6e1)))
(b 96
(b 142
(k 0x435032656326e80a167ba1a7fb9cd346c404ff374ef89ab692a5ca6a7a20f593dd1386952fb)
(k 0x4d64a268392e7dc35712267293186b0ae745cf522623aff23a89ab236c051b51503908ff12e97a3a77c4caf46ce786a0edd12e8baa6959de90a0e081aba56a0ab31340d454c529869ce99))
(b 112
(k 0x3a8c54d80a1a11104e9204a2802691ee47844d0d80a6cb15c9ae0f574a1a8112b5546d5672a9887392d730151526290f54ba1a4594e206e91ee44dd261a1a372e52b0750f39d2659)
(b 142
(k 0x7543439104778c249026df5f2538826911e4f8f65392ea924a72952a6a02c094d4052d46889c354d5554551cf943e4259)
(b 137
(k 0x89cbd710d2aca62a28b2a6d2444c89cad3b51d2f41d4d80889c05d2a2c84b910b6b9de53ae2a39730d)
(k 0x1131de97a270d49517524a7095c4ca9536924ad131742ca56a68d2878a742c5d3bd7349809ee15b80cacc33ee1a72b9ce9)))))))
(b 175
(b 102
(b 103
(b 80
(k 0x73c3473a17014b480c74e9096acc93858522cd424593225ab3264e2c729c248ce488a24594e47a2e6ea0ebb033c0d2b49838974bb0a5164794ebd)
(k 0x73afc992ec378434e2ff504406730b07f7fa171d4ad7e6397ab318e3f8d649a7cb704bbe4ea4888b25cbd808974c91a2f56e1669322c8d3de3ad3))
(b 131
(k 0x1ad868b2ac9f26c7f29c217013d49729d3ec72dca913e3f83da42819c37b07b80a075352481a1a7bcfc4fbcd16bb)
(b 159
(k 0x24c9b22d865e91eb306b3f9164b9de698e6156ef63a7c1270d7fa768d9453846f46d3f2f4f345d168593e2a49f3bd2ebb)
(k 0x11647aecff39c97025e7e9cab65fbe4bd739a6434971fc4b916489de3f9644ba023f9ba7fd54b70fe4b9fe72c75769313e0b33f8b6ff15c1bd7e4f8a5a444b3d99c1edfe4f9de975da56a1))))
(b 72
(b 110
(k 0x799f28e9a4539227a95e4fa0e9b853a6cf55ea07011ae5d88fa16ad99c8f151bbaeaadaed179c85399c7d2ec9f23ed22bcbb23ca727eb30d)
(b 160
(k 0x29b3955c34991ba27caf4351d25657a3b1b56dce8bafcd31ee79a2e48a568193d4e55b4ad512b6a8bde1ac915b4761a349ba27e977b86ea5c91579ae21a4bcfcb2c6cdb48486922a08f66ece532bb)
(b 180
(k 0xf330cd32f50315e869ee64870b250d4f9b67d8ea8d98612ec929cf769d642f606799ba4fcb440d1e3d9ba5390d4b859bcd2140d0737522236f341d3ebb)
(b 95
(k 0x79b24bb07383829896f341c4f55576958fea10f3649ceaf101a99ea4c986739ba81b5c2b6e1649769592d34cc32ede66e9cef7)
(b 125
(k 0x1fde6bb19d2b1929706f709ea8397a09d25d02b38696eaf26ca7)
(b 105
(b 172
(k 0x3ccff29c3fd768597a8dab6af4c4e715f2b08b5d93a4d8e66192ed727e96aa24ba96177394b502102bb30cc7aca36f7)
(k 0x8dba5011c280a5a90c0c4b95e5f8f3404f75d98edd090e05d2a6a7a3a4f33749953502f511739cf34ba56c3))
(k 0x142bb11e5e9caaf10757992385ee6ea1a176e16ba628b)))))))
(b 108
(k 0xc92ecd71dc2e97ee741c2e9eadd176548bb1f4ef41d030fc493dd3e6eb841dd927289f5d95e6988b9dc932bc3ba36bb34d2b39df299049a5dea57b022ce3aac8dabd)
(b 96
(b 142
(k 0x9cc3499404738ce4793ebf04d598d23e8fe3a87ba068b3fc973ccf6bb)
(k 0xe9027e02bb35dba479728389f739932125e2827aa8af340c760b89a779a69905cbcd764b992176f51350334cef4c91e948859ed592ecd32fcc92e51d23cef4f8b973c34a7))
(b 110
(k 0xc33f93ee73ccf537473a5e53a9a859df0d)
(k 0xf569af49f29c868618e6f927cef1fcf32c5ce819ba8397b2b0e1a089a549de4783dbbd7669986564815ebdc73986599e69094e649762e84f9a4bb1652d2cc812a44053e86b25c22ac9729d7ad7))))))
(b 163
(b 160
(b 102
(k 0x8f29cf721a1170d49966879eebb0b297a422fd1d265667d96eaf)
(b 108
(k 0x934caecc9192e72bcdd)
(k 0x256e7174a32ec5f976a6952e12460f6bb9b94e97a570d11b5d85d9ee9740d37325c280963324f754dce16663abcb96e8bb32464a5ea4a7a379baaf2e4f70b35792f6491e2cd2f2bcf75dce61a71)))
(b 125
(b 103
(k 0x4349910d4acb280a0eb19e62570dac8c92f4a341cf34063a5c9c456497514bd535c225e818094e0eabd8eab4b7)
(k 0x4b9c2a34ad072b4f715a9083ea4d7a5ca3a33a0e1593d97a592a41169b9ece31d19dc24e53d2f4e125de6bb051c74f738881264f35096ec9))
(k 0x83a3ca11c4bb3d425d5a619725f97a5396e64825ae16e9c50d324c30815646b174935e986ad0ad74a1abb59c7412b57af4bf325d26b976102af8688eafc4863a15eb7a2a2abd2a5c303)))
(b 157
(b 125
(k 0x2365e85eab50d2de1683abc2be169da467b89ca5caf19e36bb057a3a71859ee33a2e3ea6e27c97284b795a0ec9)
(b 160
(k 0x1866ba5caf29a86838a3c6f12f56abd7e5b84d2dd1d61b9c9188eacc8f3dce123ab19ee9743e366b8f6bb04fd6c977ba5615ee727c4fcad6ec9)
(b 180
(k 0x15a3daecb92bcc9085abd7a48a565c81c61691648909ca869c30b17f1b5d96eb309fc2d2b4b4e25097e83a365686746c2471b709ee971ed765c9869f)
(k 0x21e649c52b2b52f1925da1b0b30c0c39d93ee735cbb80ae4b7))))
(b 187
(b 103
(k 0x1a6c9081325312fcc75988f5c8ad2f5a7012dd0711e5998e5f9a6106a3649730315a164c74349f405ce6b9326996e05941a045d34cb726592f9)
(b 91
(k 0xbd2a51d34ca10bd8ebdc038afe929f2755b31c7f73863a7cb77b91e11e81649a6f9)
(k 0x15b649ee6b95af9404e92f427e926397a539423e95239cc323df269a068390d27c204d250c0c8f9ae98be592a3)))
(b 181
(b 147
(k 0x23ac9064cdd46499ee19286a3a5c9c4ad2dd1613264a1a4f9727157be4bd)
(k 0x4364e98ab55e8eaccb946cf923ca71c27cb24fb0af2e531474a927e0217586a367145cdd485f2d71668695e8d8fe7d8579733f5ea2ef7))
(b 193
(b 91
(k 0x40423e1a5b8fa6e992325ae1c5172b42ed325696e61c3549325ee48c7d2b4b730c933ddcef9)
(k 0x172f91eca72f49f0f990a5e5eb5c7cb2427df2619528e91e64a0ee734c22dae839723ba367b8b915a63a7a8e932348ee64972f9284b741dceaf))
(b 147
(k 0x32662b32468d8bf164995696ef92f4b9)
(k 0x8f10d3e5ae4b9eb23025dbaf95dc6cfb0a5be4bd4ba064f972699923bbdc3d5038693e7083887f0d2f4a9812637358768118c971bc7386ab4709eaa3599730b)))))))))⟩,
⟨(b 158
(b 152
(b 186
(k 0xa181a9a5fa22449e4915f53d1a43a8f62fd4d3e50a349122ea0ab71112a92ae936c514eb859fe81846e929574a9a99)
(k 0xef4ac95058dc0cf747c82c5c27f398fa7a7f9d2534892dce990a2e1137308942afcdb3a60b0b145495325b9d311))
(b 117
(b 92
(k 0x1162607f186930b46d0345d2aa711b37a8cef3dc4ee3292a1e93a6e46dfe8b9d62c64b4fd1b06d2592e42a7e26bb)
(k 0x1291195ea271556c6f53442cbb51ba4db28448626949d67fa6a297132f5353a5053fc44ce99da9b498583e512eb4dc31d1274c4e2ea7))
(b 112
(b 159
(k 0x25cb3465014f5150954c92e5b91e26e5bc451746515404ef49ad4b9)
(k 0x16a935052f4ecef2e5110b94e60281a2a8c84cad5392548f2e622779013bd0382cfc13653cec7d8596677a224a973351353a90a80a4a8c919878add1513404e98297317))
(b 177
(k 0xf942ce9254b91f2eb46419692948b242a32518b54641d357948a7256336346d425b4ae98e5d96eb6c4d1b9c8a2c652587821d2b434451f28444e9a63840d347b4aa36b515b9291689addee99)
(k 0x2e420b0b539dea6a14e9)))))
(b 152
(b 186
(b 98
(b 190
(k 0x133518a63da57031468e93307)
(k 0xe94041b74985bfd5b46c74c144960e7fa1e5ca0b3b0f29f93d46d3296892d752d6da020a385a54812651b74c0c40e7ea6ac2a4a0e14975bfd2540db62067b1769692ea3a928dbfdd31d))
(b 92
(k 0x7facd072dd2d075afd1b4b6067fa9a102594b54d14e3c99a5ba5b4583a153112d40a9a5352b40e8a41e62753a425698abe6753a5a9ba1e7f9d22ed3d4c52b08dde54f5dba5433fd374b60695)
(b 108
(k 0x1165511629cdb518fe751749b25cbf284819364b8829d4eb3fc3e51d3a97237c1d4e85)
(b 96
(b 148
(k 0x1d5033fc81a54f71145d)
(k 0xcf012cc23b4b83a1688a0625a5a828338de3a8d30745d1d9b83ac74957fa9c40cba11eff41433c04229022e9728ec1caa2b7012254d4742d31d1150392a3e9ba0b074f50abf))
(k 0x291548526c951374292a519649f2444fa0a8590a4a9fe7b8839fea780883a9ceb43cff42cf72169a79)))))
(b 98
(b 165
(k 0x49542a706b46e4b410814c9b696a3b210db5ba5b053a43892522546809423d9321432583a5731)
(k 0x27ceb1077584fb6ceb8592a4c9cf3b125759de73a03313dc7b9fe53a0e41e6203591e497f93f494e5313edb617990a5a4a8491d426a443d9cbfcfb4c5d31d))
(b 90
(b 174
(k 0x92a3b074acf904fa56a783a367c9e4f71a423e9f53c044dcbb4f9377ba167d8b4c952d4c60699098d6d2b81a6ee9)
(k 0x272a714e4f9b61b70b759d217644aee45d64db81c948094e92a92b488f749b71d3e43ae028d9124c9d277a1e7c850c051d224993a60731))
(b 194
(k 0x42cbd3acff234c724459a0e859d68b9fe9909da7d0183a0a28a758dea114e99244bd2dcdb5361619cb72f4db8ea1423ae95e932509454c50b404eb39cff0bd83c754e75)
(b 202
(k 0x1231d3ed073e4f741446d665c9f28e9d25bc442edfe85a1ea0a5a9a9ce779f27ba0a8501feb975a9c9b27ce14c63a829de7b8a6a64f93dc27c992c9eeb73a62275)
(b 210
(k 0xb4c6e06206a73bd1d839ee6dc94ff3e5011f280a167f85dabea728d171ac4957eada860721236909de6da2f052368ea5a7ca0285882a9d3736d4d4c4f93a6227f9ee75)
(k 0x14585afe0b4136cf7535353e442cb2819f3210ff5ea567ca831d)))))))
(b 166
(b 112
(k 0x8ba9cb31f48923c4b08ea150e539024492e49aa4a305d90a878c92651c0c23703aca0e9c9124b888c6ce94e5014d52d42c45e6e889468391f1d539ee75)
(b 142
(k 0x4051d22c3a90a81afc7d2d23290a5fa322ea72b74544553e94888a7c7d10b22ad28553aa44951d4053e8a8eaa5)
(b 117
(b 100
(k 0x3dca5311134988999d49409fe3da9c2065232ba51505522652111539d34932a6a23a394050a9f)
(k 0x2262e3aa9ce910a3aa527fa851536c3dca323c934a49b6da02129409d47f14465404a11e54e48a2ab9))
(b 167
(b 82
(k 0x25a85a7c9146c5496ebed144b4a94fa6e8bcd42a48978a025b822a857e4dd0b53ca4d08bf5851b4fc6fb4a4a80889d7db71d)
(k 0x7527c8e8114cebf94a7205d94afceaa1194bb04fa9cca269b6368ba3e88a07dae91429e3a988fa809127895652a912d4752280a940faa94648a1df15284b920489244c73a84c4fa6d9d54aa3))
(k 0x404faa946423637c0d4e45ab66da1485922949de2a4b747606a50ea95a6e14a752ccc78da3317)))))
(b 164
(b 186
(b 82
(k 0x14ec51e2639fe1ee4fcdd5b7c9de92b9ceb2060f7adc64ff4ade25189bc0d63475473fd4e0ce592853d5756d4ad254756a40d59474b926cc72d57f07)
(b 182
(k 0x50954b9294e93fcc72d4e7)
(b 62
(k 0xb5284ce5c5463d94b070a94a9124092e4d942c50f12a4ce9b96a7fa4ae7)
(k 0x204a9224c728517314e907d5496a528ea3c8772843eae51d51a2e1e4ff464a14949d9de8c99dce27ea90795ccc515464e931d8b5d))))
(b 151
(b 142
(k 0xaaa9ca52d492a7e90a722b2a1534ff5a939125aaa86630b282458a0c4d6a54a32f712a4597e3aa9a5e9524282c92b4d4ec14da683a856b1d)
(k 0xb8cc4a0a165caf44ee324fd3b4c63a9ba8e97c1c5c98a8391e509469c94a13753a14b58ec84f7))
(b 165
(b 142
(k 0xb4c953f2765294b27d4287cc452d428ea1f0714e5080fa9f509674152c7dafe5622298a863a4c61f1307327d6a52a32f7)
(k 0x10b0a1aea424763288c1cf144cf708ca9ce928e7616942a32a750a2e7bb14b5044626933dd6a549464293b2ed0729e32bd))
(b 95
(b 142
(k 0x41d0f504226a750a56879531149d1f0a189a0f1d142c1a5a0e72b47c9327313b4a9e87c2c23f375aa2645a32f7)
(k 0x89c85113bcf728c8ca22989de46531575212166f07050cc61637837a86268783cc650f49521b0939124a50a18ca2652a627114725c6f616328514783c866ee7))
(k 0x96a3ae10e17b98a5ea5e95a0e307138bce4ef07ba4c9b235c24a972ac853aec9528d7b11)))))
(b 160
(b 142
(k 0x2570344a9a88a9ca31035393e8897eb72cc22a9f40cfa4a88dca48d27d4953aa40fb4d2fe36889524088ea5461818f71c48123c7d2153e08aa4c9f214b34d44488a3a6926ceab5)
(b 147
(k 0x16f494c48c94614f19445521a488aa488c756a9123244a2ab08ea4acf747d2188a7c122695a9024d93e6392a969120ba932054d2e49f4b55329)
(b 117
(k 0x9f042c5d1246a9d112223494e42a520db429a4918eae4908ca8c92a42a622d2855356110a26a42a6ca44fc454ea9)
(b 167
(k 0x10b5911943d0a0f34d4c5731708d90b1954bdc575218999a98853a364f952db2dc912256128e931d15251a928e9129089fcf52d1ef4d46d215a4bf169a6c750b29)
(k 0x8ea145ca3a0eb29464db75c5c9508f8dcad0f)))))
(b 148
(b 117
(k 0x4749c8ea4a9d6132a794bfc9f1294646724c88a7ceb54942f703ded3114a855264a12055d9497a0a39fbac4f9431321d2b3de3303)
(k 0x257113eca142c44606759229c92e3a94252a36f708f1de3a8788a81a8c1fe3ac74f13be3629c93758a4c54195174ac8d1d637113ac23d53197b8166f79fa57112de95a1e7bc6606bd))
(b 151
k0
(b 176
(k 0x54bed2944ce74450f4742951d2d5293a952ff42c9f11143d264a58a8ea0f03)
(b 165
(k 0x254b71ee5b9528cd14bf4c53520e9faf2aca52c0a423a87bcfd6b3d0b5486f28ca631d)
(k 0x5356a992ecb72a44651350bed2d4748ea36ac95294a5aff1760a4adccb1b4a4954c97a599423a8498ce45c6c5081668b3749916752be0ea34a4c819ba5a77a7d6af7)))))))))),
(b 147
(b 121
(b 87
(b 172
(k 0x4c52728c52d967ba4626f277e9c71f2968da2691be43ee628ea27071c645a2a919faef)
(b 82
(k 0x226b53dcfb4650748cdf40441e3a80bf4cb)
(k 0x41d1357d7317c44bbc7aa368e88ebf5073e5013a84066a3941880a8d1371880ad4ef41c46e3a83a86fd424b27b93c848f27c926718ad3f4e33e69a8991b1a4659d4e32267a424a53f63b1f)))
(b 83
(b 167
(k 0x4ecab11f94a86b3)
(b 183
(k 0x50c55093f4a51422f884d44a1404a527a8c19709bb9f232d0d459be3e54393a4c47dea7d89e8694ab3)
(k 0x129455091628f94685bf4424ee4583f5271f3ccfb42d014349f3311f859de4c5f69d9e67ca0227e48acca322c93295fa7f)))
(b 89
(k 0x26280a127e9e6a33dd0d0b57ba4e7da3298a2a8e9277ec7c256527b95af9)
(b 85
(k 0xb0984849f680a0f3111280b1c7c9de83c3463bdc3bd567da0e2b896529ef1f)
(k 0x244ad3ece308acee463b8fd48e4e50cf538e2683a8d3f0fb86a3a809f28394a9fabe3f53f17481295012a240c3646b3)))))
(b 79
(b 106
(b 181
(b 172
(k 0xf92728ea8a4d93a90ab37f27d2714b7ca127eab35b1f24fcdc5354190a1313)
(k 0x29aa2a763ab65293d4a13f4e313b4193e2c84eeb3454a49f3ca427184f994e354841d149f484fb38db30926e26e835192659936558d34889d0e53933c937a83592c934f9c71d))
(b 175
(k 0x7cca4f5424a738c38e12ab4051d27c5b1a32ca3a6c90a949014dc2c27ee380a52799ea778e33d50d27e1333)
(b 163
(k 0x1dc9524f0b4744cd296994a2ba0c22c4b476ee3d81655329096ac8b2a28f73319da6a723c41996ab3dc94ac28685a365c67b9224a4933ecb2b3)
(k 0x2970b41cf90fd93a0e80a3a878fd4050d41d1d99cdc4d9de8ea027bcac34d464fa2a7c952f3))))
(b 101
(b 181
(k 0x4750d29cf91195ebec9329515063dd502529f6fd094b1e127e8fd869c6db)
(k 0xfb4541493e50794d4cf7c587eaf56636ca33f55b3de4e0f3299d886b1d074ed1d45516ff031dfedb949268c99e4294b13))
(b 96
(k 0x1c68ab6d012450d08692d29519663a99e4993e48b2ca9033beca928c9d7f88331c7919c9f28ca98f8c747d0d2a51516ca389a9c5198e0aaf545449d8f0d33e3e809528b)
(k 0x47e7ef538d01454fd0a330a4c868792127c91621271b1cbd98a9dfe1e4c579936424246d3849fa8ca9aa74550d24d271293ca9a32a1ab34ee3efb))))
(b 97
(b 95
(k 0x89b2d1536c1a51a4792a419264cc712cc8f2548342c7c9fa849071f259b652ad4df)
(b 87
(k 0x226f532d293fc8f9627197a6daac4a4968d95689886964831d666718a8a0d1b4363eb50857ca0254a1e8d9fa0fd83a12d38f856b4d018988e944cb19cab2269321dfedf)
(b 83
(k 0xff2db7cf350c3ccea4dcf35652999a86a11be8fa4632d15a197c55a3f07)
(k 0x116bdad5631fe8346c5f0931dd6a22d4246857418bf33137b1847cce3aad50b37cad38c79698be8dc1c3387a92b0b4a5424283e8f858e168fa664993c4cd26948b6548ce718bd6a2f8ff2b5bf13))))
(b 85
(b 95
(k 0xc71ee798e26585f9df332ae26b537c1c4259a47519c6b5a9266d90932c8538cfd19c892ad8f1f)
(b 87
(k 0x86c551f509b29d2a4792cc8f93683a468990a598837fb7c1e44b53a1a489c64d8fd3ed013cc3883e7d9c641bfd135f952b510d5f97a899524284ac34bd2c4792a5feab)
(b 99
(b 175
(k 0x94871bfe667c9eab516650a131f0b57185e33aac25a022529aa3a757f9362fa36df)
(k 0x4f7ea1b1f40459a3a5e871c24beff03f4ac835a85ea563f4655b7d8be3ed09027bf97a3f17e3f231457d9fa56a1a2f9c6aca3a1631d5f66d9a72912944a0cad38dff07))
(k 0x47c28646838caa78f27b859943231e6568fbecdf08da3e86b1dee839c63dc5f7f95aab))))
(b 157
(k 0x106bf2162cc834cc79285157da3a4f47cf7013cf2fb5fa3c04b8f98eb52a4bf36cce9f)
(b 67
(k 0x2849d24c5f41cb33dc47deeab0935a8f27e841856b537c4353c71bed7e254fd38d1f559528f34c47e969b8278fd1f9198e69aa62f8a7c2cdf47e2613794ad454e526dc7d472ac16e46a3bee0ea7)
(k 0x4f54afc5f2ad0723c4184f4dc24dbf1317d52478aa07927a4c8d1dc952141d5271323d6a0eb1d3e5593d51333c5f0a141e3ae323d3aa7)))))))
(b 99
(b 163
(b 106
(b 112
(k 0x26e34a3681883574b3090ea28c832cc74f54049503b9b9263391d1d5138db64dd)
(b 77
(k 0x84c551d23c2131558cfb1fc8c848848b2d34ecd93f92a7191f332669498e5892a4a5b234d1d19d493650d84884aa53d4750d71c4c84ab27ea3a0ce83434f944c814750594909719bb07)
(k 0x2dc4d0720c3e652849067aa1a6723c73414435b27e8b2849c6899ba47a941e471279461030724cce318e612c2060e3892a671cd1e434d91e4dd164feb3)))
(b 112
(k 0xa5466128e9fa6ca0c4751e7ea0a0ba4ac74fd3e4ad3288dc64a525481bf4f2df0fe07f32b7503296129a88dd35fa0ff1d19d5aab)
(b 97
(k 0x15aa91a4793651547c8491a3cb7c2a5a601fb3e1694c4c7f50a0e419211372b5a7134ec816f9ec6c8f20fe8110e4f12d42b3)
(b 94
(b 67
(k 0x58cb33ed09063449668f13b7d9668dc8cd30d985a3e8ea122cd3b425566fc4c252fb849066f8b3284df8e8f707)
(k 0x14285c0d0d364fb47c6537c2361207e7b2cc4f50996752ac2670955a166fb74526129a8a137e3a6ca1a8a92a3ed1f0ab89bbc23aab2e88307254d994b8c83845215126e91e528f683))
(b 100
(b 84
(k 0x11b02dbee262791e17cfb33a347322c195163d91a07f1323d0719cb639b7c0cf05679a63f8f245a84117071f8fe83)
(k 0x1c67f2847320c50906a49a66723c44dbe06784a265b18c4f22d1a4797c3ec670fb89a0a5b22d1a4189bc4d076f8899fd071e47322d427b))
(b 67
(k 0xfb0fc42df655d8c2fe3f46df659c8cdf2464c53b47d37526127ec1c8f8a1859b2142e37d88ab8dbe142893647943486aae5313)
(k 0x838be499e471a16558295c713509063c9fc5094a83838aac792f871bec38e0e2fb7cf5448899b2df2ad0d1e4f68b)))))))
(b 175
(k 0xa347423ec78a952a11e4435de71a128e8849eca327e66296b38fa36b50be3fa3e52aac69a2a869de8291571bec7192a5096e9491d4a51b26ce34595a14b2fc0d0515cad2131b1ece33993edf)
(b 181
(k 0x11eb517c7920c202fd51692bb9f2246fb514a527d062ccab2f5052949f8e843612fb41448df6e34dda67f020eeebd4a4b32951b9887eaf5f217cfb2948369887224bd17cab2963a8b)
(k 0x94ab699ad49dc14bd0a18aa0a419125e8bd3b4a555877b4d452b51b40d0d7d86740cdd20ce334dbf2b))))
(b 121
(b 179
(k 0x1df131e4f931c953f409eefb38b1868ce9e98e11e6529a71284a53cc2459e12839f21fb4d43c674f63e9184298b094f58e89)
(k 0x3e4c71422a996a39e656842b2ced2943398e919de8fa3adb8492b3b434658f24495a4aa3a7790d918a57ecac426528e92a7a8ef3d50f659fb0b))
(k 0xc706784966919fa5f96a5280be4f8d8cf09224a545c7c2fd5646cab8f9093bcdb8589fcec8b6fc4c4260a32e16919167e885c25014756af3))))⟩⟩⟩,
⟨⟨⟨(b 90
(b 164
(b 210
(b 141
(k 0x44d4b25d0b14e4b9a65295e5c8a725d7aeb13775bfce7)
(b 183
(k 0x92bad6114f1f097a8a3e21c4c1ef3f8985edc53f8f99ab0e7537043bdd5f3355a5485e986a25a99227ead324cd4684398572324bb2bca725d4b4f)
(k 0x379bbdc4b1517fd7c9b0eb4be9289a3e93a0699899e64a79bac34d296a4a3e8c99aaf9e69b94d44c2b50e5abdd0ba7cfc42d5a79abe81a6e26f4d57e2614f2d57d4152dd731)))
(b 202
(b 112
(k 0xf721673a565da0e47e265bdeead37c2bece5da0e7b8b5454df89b748a8d69f94e7b8afc4d4b6fa5aeb)
(b 98
(k 0x1c592af2a42bedf899ee97aec0f5122a87bcdceb224c240952c1)
(k 0x96ad4d329d15324325525cb7c8109789848aa2469022e906b56498a44cb339d725699a1912e54834d44a9648eb6096644d72668d444d1562966549be6498289)))
(b 178
(k 0x1133ac4dd6faeaca1774f5cea264c8d2d0bb9d9fe173a8ababba59cedf2568199a899d69b9034dd13aecc43dd7a97a6e75992172eb2f4cd4ac7bcde964fd2d5e47bd955d2f295afeb3d46274d)
(b 226
(k 0x7fcac29e7e95a5b1339cb3a561773f374914ad675f50355d3754e27411ce91a0e96a1625b514dd5763cafd4ca9aae96d062731)
(k 0x2c2a88bac92e4c125ce71414092673af437ec2a68408babd2ecc91a4515aa2a53d2b4942f656929e640e2673ad6a22e4bd051c0b325d113afa475118273a6e899927592654889a3cdf5da966389)))))
(b 176
(b 186
(k 0x4b55f83c4ccd5854f50d2b4dc45dce8d949535375052d89be50f42c2e4b236c692d489276260deb0d4592ff)
(b 202
(k 0x152c52ecb32e4324d2609ce52913070bb549825c966315ce4b592f92f4176698991285ace6096a165ce529661be7542cb55146120ceb46c9d5e89d4b46f29592ff)
(k 0xc1164bd0c13e62691a1e95a1679ac275859295fe83e243cd1250cafa06a6a766fc4d2b325233ac0eabd44976649825abfea22275f3e4f342e6283873be5073fd3d20ebd296c379)))
(b 160
(b 134
(k 0x12f5101ee6ea95d95e5a84baa5826697259d243dd8a2265921cb325c695da0e3fd1b27d8359)
(k 0x15a45175892e5610ff5d95e5996e2745d1d59260972ed2d437d525bb3a17661324c1a696a4ecb4435925d80eb795da2cb93269a0895dc6e6215f134accd39cff6f897534bb3051b2e44d6256b51))
(b 172
(b 134
(k 0x12ef70ff50576699669898a66e251f41c7baba8fa0f29)
(b 206
(k 0x57d763198a6fc4d2314d2ee82a5889d5ccd47e462edbe24ac152caf2756af716a4e992898ea0afcce26bb304af3269aff)
(b 230
(k 0x9d1be928c3594647558427e97bc8a5ae4b74dcff0ad30a96b2b0d341d712b0a4b31)
(k 0x52c95311595296ed2d349d1594e96a3aa9a14d89aecc129ce75c822eb2509225bae2a0d35895854b5d119a696ab8ac23242ce9a3493ab937eb345))))
(b 163
(k 0x1768b184bd3245baa253a5217244af4b7acd349d2921167b2bd7652852adcaf60972db)
(k 0xaf2b26d98264a52a59be8cc2d1722ca74c48593d2f5d67ba6e6ba566d91629d4b36d434ad3760c0c44898aeca75e8a96496711331465595358307))))))
(b 102
(b 111
(b 175
(k 0x252f9415314e4db252ff46430912859e6828b52954945d3f1499dd4e03411516d94a9883fea34dac8859f34d9ca530d1393fd2945a323fd6a529393e5b6f7)
(b 203
(k 0x449ee86bb49499a9bc0c75a3e5c99a9bc048d92e91a0ef91294e4b51d489a6a6e5ea32a4857a5c89525293dd032f4b96d94aff)
(b 189
(k 0x1433ac8349d0d48c9708b579d64bc6cac97e0f942ce4b9585794652952551a688556519525296d83dce55136c6f5a94aff)
(k 0xa9455053dd032d436dee5a91522d194e4897facc850b38a93e3795e4b94ea50454483fce242b4ca92167b9b69f4b97248d0b2d4405165fbfcdb225661fe98c04a736d4b59))))
(b 125
(k 0x3da5e265fbfc46d7a0594bb6cb922d151bcb314d5eafcb57f86daf54b85abc9f159919e681a0e6d9fe4057e5a87f92e6b57d3b159405fe81a2a8717e83a3d7aeb)
(b 112
(k 0x51a9452a3e519d66b9ee7784edd66bc04e72bc8b36c1962a593dd0eb908d8091240a2a6d84190eaf28c2ca9c973dceaa92d416b2d6b9ce3fd1951a0a1ce4b4ca40c048936d0eb3)
(k 0x7cc8cb927cef41c3dd6651a0e8b36ca71157fa064386f3fc972bdf27b91528cf93bca721d3ec52d42749f838da5990e02741df243abcef0837c9de538de2a4af2cd0eff3cdcebf))))
(b 108
(b 134
(k 0x3ad1943c182a575a524fc1c2f6329485654a6b3dd1b1652960a06ff044d4ac15d9468fa329493b0d09d4653e5497259a925e8c127c9746d4b05)
(b 106
(k 0x2944994a92845a960e8fb04b327421b3f46eb2a4a822e91ac489f4ea521134bb7483324df27d234fc166b2329cf1b9cbe4bd)
(b 204
(k 0xf9539be229168d4a5190a72e5160f68b6095e449ce6492e548579ff3925d1303d97e8b2c98a21b8160d64c97ca14182a7839925d9467f97a4b9e6a5)
(b 141
(k 0x46cf727d0d14b033fc5293a42c14215925d9fef9)
(k 0x64a7519284325166092e85082a9485467427c97e9c85260e819ee9d49441d1689ce51922827d4e4b9d69d464c33f08a06b41a7519224ca2a8c22b2ed428b922d4b23)))))
(b 96
(b 106
(b 164
(k 0x83d654160a94bf0a0a4722206a9c4d373fe4248cb325cff4dc85ac8a0c4d37194973ccff52aece7)
(k 0x408e471174755292ec10acc1cb952b4cb347ca31137fa72698ea758aa219829b95e928d34ba360ff9ca4a390a5414dd4abb))
(b 113
(k 0x4fce51f0ea42aecef176b32bc6d83a9b7294e5fe79a029720ee7)
(b 111
(k 0x8b07b1fe524b95edb1541212ca1c4fa24a9a68976d8da850972269a988de36875cbc40dbf134f63225ca71ed3144e5275107608374fec12449f5392e29c7f2bcff25dbe335b6a5)
(k 0x69a9aff1bcdb27d313bcb322ca51ce6f9b609d3db4d4eb9086c1d4a2e4a68ba9d9a6839dea545a5241c83a02829ce4b9d420e2586a028b92682a954ec1))))
(b 98
(b 115
(k 0xac9dadb0af41db68094ea6a7d152069f865525416d94e40d39505498aa0a3d20e45829bfc3541e2a7ba0a06b4941cf7415b675)
(k 0x3350e819bab334c37491599e67599a4294620aa33ad133cd3e3fcaf3ad133cc6554aec8b))
(b 112
(k 0x30436dd66eab265405050eb6d51a2cc65030db499a68191622b4934d035185dbfd0540d4e0bb0136d39454579767b8c1324af29e6e8dd255275)
(b 100
(b 111
(k 0x1b6558f67f8d679a36850ce8988cd35173dc64ca51620f4b3fd134bc97465056fa360ff76d2505135b675)
(k 0x20e752148b29c524a78a9f282a62aca524ea3242b14db2cc3282999caf415193a89a368ba4283e4f7a4a0a8c9d485565b6c1))
(k 0xd327cab0f96db1485)))))))),
(b 142
(b 180
(b 134
(k 0x7f95e349524baec9ea922073325eb2c1334c5)
(b 188
(k 0x1ef652d4e50b546cb256a6f79)
(b 200
(k 0xf747d4d4cd3d3951b0e55a94e66a36739e69d92e83cfc1773d2f5eedf)
(k 0x11b1597b9e73f48c50732a58a4d34df2d541b18cc974ad27ca71d4979fc045aa9a2c74d41cb25b9520a75dc0cb73053b314972a5073ce7f81))))
(b 159
(b 188
(b 250
(k 0x1656ea5280b1cb5435352f44a51bad8e22d6ca5ea645e529a6822e757936eb2176dd5150d10b3ed4ed24a4c72d4bdb29646ea524c83faec8b5697ab7)
(k 0x2a6cea7e86d6472ab21d491376ca9a93430b19a2af2a093754ed29e84feb6809c54d4dd794f4a9596b38d))
(b 164
(k 0x5a4df4ed3d48d0d10d7d926b1d3419d924f9766092f3f)
(b 204
(b 179
(k 0x132bb2c4b52a4b708d6097630dd4c515e669763c98a5bda4bd)
(k 0xdb3ecdd40d814dd296650d634a9352ccb1a9b8a5de537c0885c355340cd730537b4cfc4d6b6d0a3ec192eb296a26f6547ed236e5345))
(b 196
(k 0x1996dd8cfb2eac0cfd6556557034e2499ca88d1d4db508752a6ca27d2336d6f45)
(k 0x9fa466dd1535135674dd5267e8d82ed336948cdb1833369272e368a94adcb4a6aa583063e4ba4a9ada5799faae9b860a3e5da3769a2a530d)))))
(b 131
(b 164
(k 0xad4b5315345aa46a6a633729a98aeab49f637c0c42e62b28b4b1d4d2f56add)
(b 188
(k 0x13b54d1b315173fc1367d4f95a2ec9f9d9ba515793769a8bbcd29)
(b 204
(k 0x7fd8d332522628d5a5262ec0cf949c2d23fdd606ccb028592e79cfcafad2629fe5e9e71b0c18d96e6499a5698afb)
(k 0x2b3033cd1b3fd291039f9f21f31b24d29a2aa426b033767e91a6e56a528d8fb46cf30f33e9f62be9bb04cd2be073f3fd23a2adc3a98d46d6307d9b8bbafcfe067993f46df73d))))
(b 187
(k 0x126cd1314f6beb2a6aac83ea4e9b331336095e5e99b0739d2d42c4fbcc97324304979fa3694be425b5373857ad49f4dd9216a4fa634152d376099b01)
(b 117
(b 236
(k 0x4ee0234a2e6f0fb54a067d0a93e9428da068ba9cb70c1819f696a1adb)
(k 0xa5c2e629192f013ccfb3fc4b5fe2dd8273b6ca6a1a266ff7da7e4365aa729a3050b25cff39cfa5ba522bcb76d8ff4a47dd350345d2d2bea6c054f63))
(b 103
(k 0xff40c9a9768197aa90a2966be94a2e6da6ab7081ca4ce3752940d326f96f3d1078da96799f67f9428588da64591d531588f346cfb4bd34395e69496285a0f2d1659ba626e92f01)
(k 0x33aac97334b70fb4c96e8093e4bb04a908b81a02598f64b9e6bb)))))))
(b 158
(b 172
(b 159
(k 0x14548d37123caaeea8a9a12f235351bbad2411b4c95b418f8add154d0bb60cfe4a9bda4a7a6e609739ed642ed5b8db46c498a4ba2f39)
(k 0xbb04b9b5765255b515515671a9eb14b5183abaa2b3aa6aca3e60d4b3fca725d6685ab6358e929cb524c0f77756d6a539d2bb5095125ca78b859e364baed0b304bba16c545e9b39))
(b 112
(k 0x7f91a7eb7061ad6fa7b8b56756f254645aa321af512e41c5667bce70b01139be82368bdce73a9466cae905bb5cafd4a32bf93f7b9725a8082c147cfcb73ce733d)
(b 157
(k 0x99495494f4972e4ff14597a4aa4a9a5254d9ea7eaf16647a76a684ca853b535768bce4314bb569f29e9725b84caed495353d4ecc32e56ad7)
(b 137
(k 0x15a9715a4cabc2dd2ec52e450a92569ae132812b55e9d89eb6d2ebb1015a9d2a694d204e9595454c972c1)
(b 117
(k 0x15e61a02712dc3a5eead3042d3735f4434f51b60a640bb194b94e7c93229a6d175831709791a9a149b614d489f4db275861f4ad5b829ce6c12bd3349)
(k 0x15e4baecd7077324afa5a7631dae7c94e28b294954152539139b9d358299))))))
(b 146
(b 172
(k 0x2ecef3041775f798bb0ef5a962c125d1f1d0afccd2d6099277cace7)
(k 0xe979e14c31b679992579769696e74cd427dee57894bdcaf40d075d9ae56d0740d8299096ad5454fce945cd34d5ee579f681a0e539ae09745bdc8d9ae5792e48bccef41d76ad))
(b 164
(b 102
(k 0xc6d3448d24187524acaf2c923691957baca2c94f3917aac85ea9c9137e9217a8b164c38cae47fa568e861a5c24e1abb615ee0cef325c8b6b80ba195e8a221a0442e1a5e98c8d25d5eb5)
(b 106
(b 172
(k 0x14d6fd814c4a8a9b691414aed2c4a92aca7a2b32d3052b39d3d5044af534da8bdca6a569ea625da92b90a8e6ee6acaeeb4885cb42eca2931a4d3207123255b42ca73fcc61ec6d30d2f39)
(b 112
(k 0x60cacf735d1d06b8a4936084bb7d5e7bb7435cba9c89a175698e9720575cb04d729c971f4e2c3)
(k 0x7b4ad8257a72dd39cb934cc913e9b972bea568b8ba478d70c15ca728e926e76186bb04f72bd1d30dbb49)))
(k 0x29c5454d62a5a9894d5a672a4c342737d208520af74ea4a7a6a62bd1199b8ba39c61a9d171848b37e92819e61e6bb304a74e4e70faafcc61a304a719d234c4df1f40ce408a54e98b0d7ab9)))
(b 160
(b 102
(k 0x2729331425d4d6389761a8a5c98a5496e8ebdc0aca66730d63abc5e5999f8b93de8a8e90d474b929cc5a8826f4da88ffada7e56d4d54e970d3ce72bb)
(b 172
(b 110
(k 0x1835f53466a3ef70b55e6a29ea8aa49f44fd1b479e66294ebb45d29)
(k 0x95ad3514a42655e4998a5994f395145151b4aed227f1d1652b39cb71a4c3a886f324813048f24c9fab66f926c32a29fa968daee72b5139639864ad393158225d1b5a52752d4508f9b9fea5ce576db))
(b 92
(k 0xa2b1bad5a54d2ecaf4f44f5baa6ce41656a53a7a3886eaecf346e9ac70af4ad39a6986db)
(k 0x2d56f8536c1ed6e8e9921741a46a9c8bae7619761873d3cdb63898a3742d47d73b0c713cd4d1e4b75cd24c7))))
(b 157
(k 0xb4c6d814e4b30ad4fb0cd336c27d6a42d5ec716946c2831bb2a1b2d4ed3d5a82463686ad672ccaecc5)
(b 159
(k 0x27e6091e6192eb54d4c704fb1d7657b151b10d3f9ae4b8c34ac9729a9ca5b0d5aaf4b4a3a1865dcfe9a92a2e629699aa522ecbd45d3531463cae5aad)
(k 0xacb1c36d425797a45aed1b25a9991e8e8db6297a8db049c82f56b2d4f51d2b5356e816b1da6b6c11ebb304975a98e62ce61aff))))))))⟩,
⟨(b 102
(b 111
(b 175
(b 64
(k 0x2431b25cb10cd2be3678882926594b9af5f1f283cec86a0e7c9c329036a2de274a0682c5c4fb3a45a929289fc9523799e2f7)
(b 108
(k 0x3faa41ed3e9745caf2143c62e7baf28b)
(k 0x25d954a4f34ec8903d9e6a90f8f129d9a5996a2255e284b34ec6d3fd4cf715f19ca124ccd799664f94e2050b24c9535ca757883aa48f4eca11b4f73f8819ae9fe54f721a949eef11f27bced164b)))
(b 157
(k 0xb8c2cf13ad374ed173dc51a1a8da2a7ca0a7b90d48c27e9a50a2e59c2cf74bd650f41c534eb3c5f26ba2e9da0e919672f21a2ff4d45d3b85a6e59a0e13b7cc8ce92ce3721)
(b 151
(k 0x8b94b593dd0b41c44a167c9493c4a5839ef4b052e1a8b7ca072f22e8693781a9a74a1721)
(k 0xb386c0cf90f72969690874c14f7598a5be50551d0cf108ba95e287a467b95e6ba073712182a1e869ee3bd194ed438388c92f675cde2cd))))
(b 121
(b 155
(k 0x1ef2b28d3e53a963fa942b2f795a96971ee2beabbdd3e358de5396e459ae3fc4c9ba1a53a327ca0ee72264b93eb3)
(k 0x949524593e9d94a8991ea7074ace3689858cad0544d1945606879e6d7107455f28996679b9c08dcacf9aca5e2a87a766ba968186da5c7f1bc8f2bcd789916839f625a8ac4d4d2a5cef7))
(b 113
(b 103
(k 0x8f7da1689a0a79b4c0aea116c7f1cd12328be35aa4122f33f91a5a9b68cacc8b045c65f24fa0ee7)
(k 0x1e7132cca704f89de683a86959f6e747c12b94a2ef94350b41e4220e9f3c4933cc7f1b45b45ca18987322c8740c6d1fdf6eb))
(b 117
(k 0x73bcd3e53a8c9794e749aea59f6eb3dc184e78aa16549de6b8959cf157b9f68287ba7dd2539b697090a7cc253a966da0e1b72b29df61ee9f2a5ceaf)
(b 116
(b 99
(k 0x4bbc47d91683bad051177889d22c973ecb69da0b13)
(b 91
(k 0x1233ecdb0619595659bdd0522c55e26829d6799353e505226f726e56f1)
(k 0x1eeb33cc599d64581d6850a818a94e7b7a0a59a8d1378a3c1ef1375a7685895cbc4ec4cf72cde223eb528d0b36d073e5ce9f)))
(k 0x1166d8deeb29c0def78990ea584ae16db7dabcf1))))))
(b 90
(b 142
(b 134
(k 0x29703758a5a82f745cef3e50d42d3b4c52941e2651aec3debe9ba167ca1e86a62a0823e667b96694c4c8b81b04cd)
(k 0x17653aa4b32dc611522250d3e5174d274c504fa249d5b94a53952335373cd2508b9f8c3135dc8c2a69a6498a30cc43e652a0c54182f7928aca75254350764a06b5))
(b 172
(b 134
(k 0x11361a068f3ec52df6b39513ee269ba8695946c12dccd3150b060cc51e62c1ce70a74b88f5d9a65296266857e2673b229e8d28f4a4856096ef1)
(b 94
(k 0x53a3c972acb707dba5d6c5334b316a5988f91a5240cc3989f68b86f0a4b730d2923de2c9)
(k 0x534c32ac284a378aec06959c95e2afa9a30ad4c52c43045d309861766199a4d9c81656a4baecaf06d47942c109a6094e40b0ccd9298a18274a3c6d3156331)))
(b 157
(k 0x2ed230c37896b0f3ac6498a549625a9865ba748d064ac471314da1e827d12b14285d2dd6b4118a5899a59848cd4715d96a324714d58731)
(b 167
(k 0xeb1d6959869d495134646d1749ea2630d35316b294b6c618c3316e273a261865d95e5d334c1ae860a84c3314af2766b31)
(b 147
(k 0xc3899f70b226226f1a095e6691a45ae28a8cd30d3a13760957136dbdcef0c33693a988e2f9)
(k 0x13a95b244dd7653a5657a970346d0f42c649d63a5414dcdb334c17b89aa346d3345c5d291a36859ae9d304db818305ef032468ca2e9f94eeb335f6c5))))))
(b 108
(b 142
(k 0x4fa1ab541c2fd3e819669d18489236819665655146c892953f2308dc35f214abb324cd83829d128523466a96074d081a2d768292e7b98a5796640c7ba06a5174a91058da06a6966b8a3582db)
(b 134
(k 0x4bc4d372748b0839d51682a42959cea493aa32bc11afb609464b93ac5)
(b 94
(k 0x3ad16c90699c5d65f9520e2f74fbccb30ee8693e59986e70eb69a8c485d62997e64a467ba7ec5)
(k 0x1ce79d34890611e8710f45d5a98a1628b2d4612fc3ade681a1b4d42c84751463c4c92fcfb44d213050a62a2b0504d485d61164fdc4854851b1ede622c9f3047546dce8184b95e60c558a8d))))
(b 96
(b 115
(k 0x14a3c4da429470d0b5908fb24aa54866251c1c125a89b61a46a42e731478a4a51a42989d262c148296a14af79289a9c9039885a852a53de9ae1)
(b 117
(k 0x4a53a0e995a748d699ce709b6af0385ce6f36d5e9f0eb324e74292e24233a15d2989c22069d4154ea9)
(b 113
(k 0x3c49d0db429f707112788da4b8489c52b64836c2cfb75bcc42d0d799de7da0ee70bb369cee1)
(b 111
(k 0xda90c1c972bd050eb3690aa30b5484ba14a9f3c4a2d049136a0af30f6368de52879a067b2956a1170341ca3415372bdb6e1)
(k 0x8b214fb2949f10d798ceb32aca90d32347522d467394a1170342abc45d460baaf799ce9b9312744d25689b02b8a62f13ee1ab5)))))
(b 116
(k 0x36a8ca53cce72741e6f127d767394a4ea14b3)
(b 94
(k 0x2442cde6908ba9491e70b24d3214a91e64fa0e42906819d6bf023e06d31dd5e5384a5d25d23ce129d523ad293dc8523d3ec5)
(b 98
(k 0x9127caf10341d46738e2428ba3adc2c915e5499a42838a44851fce17986da7c2ea0af12cd46bb)
(b 100
(k 0xb35c4bf0959d721539ee2eb14db2ec2165fbcd03909ee73a5283874b24f72ed1346e0a789b6851ee0b27b9d444cf642b6cf35d8da46882a9cf362966e1)
(k 0x2bcf136c6d28c8b064a45e28198a908cd2ed053253e94a14b3))))))))),
(b 141
(b 187
(b 180
(k 0x1290e25f92a3b8ce970915aa524a92e46acca50596891232966bd)
(k 0x2cb215641597da0e9cb2e1b2f29d190cb86a333511563aa6658b7bed074652b2912e38874c85154b54b4f52a7c8acc865f1112d86a8a8a9a20698aab4955e912fd))
(b 167
(b 189
(k 0x48c44f903ad155345c347324286adb39045c36b294945888e67ed55130215975986a5b050408eab3b39a248848a536716a52dbd6152d53459471d)
(k 0x48be6a743424af894c3410e52518e75f5bc264d6afb46871d4c5113f484ab29ca1ab7aaaa6aa67e839dfc13265d7d53869d65e9092d4bd68d9e3b331224aa3b23))
(b 97
(k 0x38c34e91a489a23634845694244ce43a9662431d4aa228486f24c692248b19d5abd2528e96a4e52917cb597840c752acb)
(b 67
(k 0x15fbda9614565abf29a9c74a72b4fb0952d54b4a63a9c94ba9a6a53cdcfd)
(b 207
(b 180
(k 0x284a51fa5a94a508a12948d226b2492545eaba989025fd543997e2d8be0e6a52fc8199a9652d333584aaf4bf37c8417a6f4aa265090a5f96a3f)
(k 0x22df6cb48d292cd353f49ca46949f69ac544d62a4565258a1a90a5f13))
(k 0x4352912a2ee3a53cdc14ead346228ca1a90a2612acb2d4bd8eccc4454256a262f9128e92a05f6596a931a265b0689a3a730ac4b10cca2d54f2f))))))
(b 162
(b 151
(b 168
(k 0x97c6d2d454c52c4d94cd5748c8da669aa5a98aae97a4689)
(b 132
(k 0x9aa925cb50958a86da363a91a32bd32c2b31b96a5298a3289)
(b 176
(k 0x344224d65692a68af52928a95835d9e4ec9)
(k 0x26e97aaeafb062348d29096d3636939a283a5291a322cf3749d4b4cd5348d2f08997ca63a6502258b5908b5688e44af69a529921134b94a4607164c750d32da32b))))
(b 111
(k 0x84c6cc1c9d074bcb310da68a2e0e12a9ab259907565a2234a5435b2abccc5a94a29abd4248956a1a7a8cf15033a5d520ceb34c8f2429624a8672c4ad4bd1329)
(b 166
(k 0xa2a232d29eaca8b0d0a8ab4d199c74514b22b509548949a3338e9d28d046db659628e23396612b3aad5a2444a912784a56c1a1a979d55a97)
(k 0x93c6d332bf2b044af4d98d9a299a52869eb6712d86a368e9092f495294b30599592a93a5e2a0a3294b30d42529196750de3592e49a1253ab4d916696a3a64a124b81351b1d53539acb4666b5))))
(b 180
(b 151
(b 187
(k 0x255a2c92b4c548cdb32c4595a5e8eeb52fcac98a4494aa1)
(b 132
(k 0x192ad2148d2f43797a95465233146da9424d7a8492eb5)
(b 176
(k 0x4254f49d23133a7d4cc515f9c85ead52a949428494b67)
(b 66
(k 0x19f26a9b6c12fb5e4d53b398ae92fd0941c59e4ec7a0e978dea99165f98b4d062d3e7a18b675854d57d0742666a48a4a2cc553e5e48581525533166f770d650a1323)
(k 0x94ab4a1274cb1094a55a5497a509d4a527a94846469b6359429516a5f9d244a466585aa954291)))))
(b 111
(b 186
(k 0xc7c9d4b44c894dc2b4ca3a8ad4490b670755097e469523f90a4a92274b141dc6fa186b29ebe45ade22c8d214752448997c1c254ad1bca11d6260ceb52b5661ea4cd34db3a51353)
(b 176
(k 0x1a5139cab415ad94693250a12b52e2489a256a94344ce3494259a4e95)
(b 191
(k 0x18a4891a52aa6428cc5692a50a324d14a3289bc8d7736d5a27aaf59042b6c993a54ad907f528ee378d656848d9e0e8487e4b891d7de6b5)
(k 0xa5046b45b2b53d40e912ab9d418af5509523397a52994688ea33a548897e749b705))))
(b 106
(b 191
(k 0x509964aa8649c34598a24b9d4d92f4a994e3ba444991691953378b648d2e4894ead06b158ee5092a4594e3987e4b839aa61b22e56d1)
(k 0x4a52f2f4d14dc29f1589d4c41d09688ad5ea969489129d232544acb72964dbc27b2379a4e1c459958a12b60a97897b4464e5f2b63e5297))
(k 0x20e6fa1ca4a50ad9c98a48a8a7a8ce1949d4ae52688ad344f54aa5c4555a0db65ca4a550831652a12b52f05))))
(b 168
(b 117
(k 0x5dc64a11d4284ea4093a469b329414508eacb1235095a46a2abf1338ca5e133bbc645dd3d2f8da6e11aad2842b576509d652a7)
(b 99
(k 0x82cbd630b54bab2689133344d3706f5aa8c07599dc5768a856c8d4b4bdf707)
(k 0x1bd76ad3444cbad052941d6652ed05a4881565310d1436b298a2a6c84b99515264d9a2ddcf95a9c42d6527d942759da518a29469ead60b2f)))
(b 174
(b 111
(b 90
(k 0xee911f6a7a628aa7a9498a4cd3dacdc467)
(k 0x54d1ab52a46d0b262a9429e0e1f9223a9e60da989d58aa12629cab222c9719c8d0f3514b2915a9c414f334deee91835becb32948b44ea621d8a2b333554c54165ead))
(b 106
(b 90
(k 0x74ca5012f4fb4f4146668aa7a33a5a74dc40b74f99a7b2b)
(k 0x48acd2928513131565455086f22c973ed5b2f3069ea2a7d811d4783365152449719eee4b515514f94f467566a6710b65286f2349122d920518cf0d40b2d664992b1c4674b9b2a7))
(k 0xa5095ab5928d8ce974dc25d4e3880ea8197afca550997050673144a65a62a2a8d4bd5a0a99ad8d2d4f50d4a996134a71c495404994f44b9960c70d53a2a6db1542fb)))
(k 0x344a1465132b52927a90a5289ad52f56483aa690a5e4a4a562aec12aa35e8a562996eb))))))⟩⟩,
⟨⟨(b 125
(b 117
(k 0x4a4eb364bf32d094142557e5290e2c4a521d4ebb057369123190e52831aec8942d291fd4ea1)
(b 97
(k 0x86ad515224eb3a48491251515254fdb1a422b4a122672df0b2204951fd6a3c91223a8d1bcad24c4742e956faf4225429c9662f8f24852a06f19e1ab34f5092c4935a9facb)
(b 187
(k 0xb35accc32d430b4a4bf16a6597eeb04452a735e9394cd6644a9621d3352e42df)
(b 207
(b 141
(k 0x953e50d4d4f53f533273212b25a97a3a9fa52a731d)
(k 0x11d5ead4cb1112357a4e5430b07eaf66e91a5e86a42eb113486fe9baceaf833a24ad3587719d66111529dc3f5083f9dc89234931bc850b35a99c870fdb2bb))
(k 0x52d766fc4c22aad5d94b6fa128dd0d273ac1be999b99650a5e82899255274bd768d94f67)))))
(b 111
(b 179
(b 160
(k 0x23d154e4256228491262aa65b9b33d21244895224591dd4629d8b29)
(k 0x4f48b484fd09533ca5091157e97ed90959994f6dc955bd5f51a96338bf6289aa2d2144c5ecf52f294d9a983a673054d4950b556d167bcf6cf11))
(b 98
(k 0x1dc3f4861589e318fe9785b12c6b2ac6518c8354a3c74b14a31bc26311b8a3a6282bb1d88a433349d514f6b295)
(b 152
(k 0x2ad122f9c75942a2cb303aa24ad194e98ea1a85ce456952b39f26296f2905ed663a2970b94845e264295)
(b 89
(k 0x22e4f6522a1f842b64df458d613d675317a59a3ca7acea9a26b7a4e364b72b48999a121646b2b48949d09a585a965291bd2aa3)
(b 206
(b 71
(k 0x50c672426ca263594244967530b34846d4692aa3)
(k 0x17e672cc8f28c4251e518ea7e9128b3142cd212f4898ea1a950a9a4690a128d19cbf49cc5c9845c8dae8988e91ea9e25095552131422d1eb1998b359ca722d0e4b))
(k 0x88b3e727ea628ca528b19c47529ae9625fa6295))))))
(b 174
(b 179
(k 0x52c750915d9ea429c92abd1969798a5b8b75aca49ea1252c542b2a2cce9eb0ab6a9aaa32e7295840b3d5932d29295199ec145dd6aad86b2d48f1bd2a5493d2d423eeea6a2abd56d16d7)
(b 98
(k 0x4ad3311d4f56a53a0aadb3d15131a6850ce61a84a2a285592567a54b1c2c84ae66d92d5068594e3895a475315555d4d4ad0e938ce5214086fc750f485355350b4552abd0285d33342d02c5)
(b 215
(b 168
(k 0x9ed159f3359d59535574654b4dd15)
(k 0x6597f354753d3153715d6597e62ccca2a5285a565152b6f8df4f46f1be9eafd5b999aeb34544f6564f62a6ba16a58475bf89574ad4567224d5d2b4aea8a9aa7a952ba9ca8a5a95d9ea0666bd))
(b 89
(b 191
(k 0x27b212ccad424b7344bf33c29e953f5bead90655a0a67af453ca35e97e479969b99ebfaee1029533dbaa9dd4b5)
(k 0x129485394dd155bd0f57d5b1472f42c59dbec9ade6bcac0debd82a166b967531313f46f6b9965a91323ca342cb56f97f4b))
(k 0x17adf42d6754d051964a966cf12989a1ea9a1695a964ad2f52c59f131356cc59c94b42d534ad3956cc52fccf9081b2bd7ea34452744757a9aa8a9ea5217adf90a5485a6665b3eea81)))))
(b 160
(b 141
(k 0x2f45f85a92b434dd7a65c7513435092b289a13230a5ace8689ca41fb394f61f2b17a5b9964296a9c895af4cb2d63a848cb4acbf2de5321)
(k 0x37acc1bd0990a2632d12ab14d8995a6ca527ec543f5126899e8491e037cc52b1d2dd0916eb54544ae72ada8a8abf57ad7))
(b 132
(b 106
(k 0x24315589fa98af4cb10da59d284a428aa166b8c64c8deb31a2a5)
(b 141
(k 0xe356acd211fa90a1a84a32519093f52140898c552b4652152b1c9d2c40934e97c899490a84b2cb7098a9b1d455faaca3222ab14854abd)
(k 0x6f89a54a50cb94a2a90aa2529317ea330b1fa63a2a544a5465595ea5284a425b90965bac5e90259916b39a24794a9596ed7)))
(b 118
(b 168
(k 0xdf418cb591d4ab3ad1508b6b9d66fc64cf112549326294e65ca4b5)
(b 186
(k 0x3a4951d28aa25214f48110290825502df59874a051546d138f)
(k 0x8aa94ed3d51914a7a92a8c91b2b4a58a9db3548449a2a909ea76b2c2a6324094a74852c3ca8ccd5752ceb86a3627b1b24cad4c62a76b8c5161e8c82a656df5351b9a9334be1a152bd2ce2afd)))
(b 209
(b 97
(k 0x2cd0938c950fd2c91259a166f9565b92a2b54d255212c4b7424debd09cacd3d456c69092a19f05769facb)
(k 0x415592d5193f4bd29426b154757a9091306f8ea6abd33cce37cbd35d15344ed33ccb4787aaf52143519454ab33dba95))
(k 0x17a54bf4e32842f62a74a529ea42952dc94a425a9facb0815a98a448da4a9da52856c74b3264b7224225357e96e84a048e906909da5aa557a10544ca450b3cad48494a4295454b53f596a3)))))))),
(b 131
(b 118
(b 85
(k 0x15901fa868235852ab43f6cd4d2944411d62388be3591256888ab5b24acfc88942238e28495add)
(k 0x102b51320d6b526463408daa117ca90d64ca24bb14244a9c4f6228aa6aa6a02222994d501319b295))
(b 111
(k 0xb51ad311bc1bedd498565583c8ac672cd2959c9921437c5d3f98a54216722b42b566159430d2547523406d1a859f8c68b01a4973f458cea9)
(b 112
(k 0xb723a88a6a6eace952c4448afc453f37c4fca233b64dd45d2a84cc41d4938ea6a44a126c94a5b95aa9)
(k 0x53c461ab72a48b0735b9167c8f21163cc34734c622b32c42a5174d4673756759a544a8b30fc4ccc6a64296a02b4c90a952044f29d0d04aad42b0fce611a4485c9537ace7ecd))))
(b 171
(b 117
(b 71
(k 0x12b0d11c851113ed2a5688644ca473027a0622589766994e144a70ed2aa10406f295288da9c91a44976d9)
(k 0x4a5034b0ce9f33cb121452ac61f8fe39a66a71dc255564f94a4084f92c953eca729542e9))
(b 197
(b 215
(k 0xa14d505574e537d4d283153647292a509b31d0cb31e822f4c72a66a6ca9a9ec4472a9a69946668e66c98f19)
(k 0x3a66a869bd33063c8d194453e0fca334c63a5898a1ab3284d90d9c4a22cb37ce47a87e12acb4fa3231ace26224d4d7766d8b18cbb1774317a5dd9cde1ad872ec8c9ca67d9d8f34e971d))
(b 97
(k 0x8141406fa1aaea9eae7255cf5998b3c769674e2452d8eaba6214da5d9d234c5338ea0b212c42058e32c73214992d51133ca73a49aa2294b1f121298ab2d6363)
(b 207
(k 0xbba0c05110cf319caaca624c69688872b7cd94c54d90c7505141638f56c97629c676986cb2ca133cbd37a225dcdf4c69739)
(k 0x4e5431d36355c408e6319f6698d634dbe498435973994d2c52ec68aa9a98a5f67)))))
(b 179
(b 111
(b 100
(k 0x14a4ca3c11e63748ae55a0e6e97e21307459dcc51561cb1d4e5294c8435fa7e6706316cbe44916a7)
(k 0x11ac7224b70d63394ed31295389ab94f94551111529f1e889f329b19733353357d29395158e93d31dee952e69c8a141cad254e32dc8f29d0aa98a14a5093dd8e8b))
(k 0x19b534fcfb0cb729567d99a6ca14255f672aa43eea66e98a9fb1ca0a7a1f34329ca1d04b73353d94a5e335299c8e515f8aaad4b16d3d296a1b363b07))
(b 99
(b 203
(k 0x6591cb54cc9cb351d17e5998e3b91654b7cd327afb085498b67c98e0561aa843b45ca324cbfa3b2937d2a03d2fa4d160ba6316d52bb)
(b 211
(k 0x18a5d95333176572fcd318c458be5f8fe3b8ce6295222ebb2a4674fc54d9ccd259172a4c62dd8c12a85164962d8ee409a6498c66f2cc4fd8e90a6694a621030d43c634667307)
(b 235
(k 0x46a66498ae37a24e511d4aa94bd1294a8ae112a945d3f216c65191645d3f1fcdf34c851dd292a50999aecb3)
(k 0x1cc4a9633331c63d8c2aec54a9626f27299933669622d9be3343b2fca316d6337c1cd3))))
(b 203
(b 75
(b 113
(k 0x8655c1d514fd331291bec6a88458ecc390c6b18e7ebb0b13152afb)
(b 111
(k 0xc6fb11d5492aa5033a5556df14ab505d59831c74ab38d09529f69922c2566213f90c761a588425324a8f4e34298a6f)
(k 0xe54ccab3acfb0b57bb34e937c3a5d666a6299890c1cab6f9ca45b1c318dec5)))
(b 111
(k 0x3ec6f1564c8432ac5b2528ecc4b3379465a98e6fa541f6bfb1a7e6faa49ca3a8884cc5cb611abf2666e6f8a9a64bf314a937efed3)
(k 0x1bc255ee5091eab34cc5094c459662a4683bec23e0e6797a4a89554d7f28d8e0de40ba4d32fd8a094bed8a9cc350739596eb08ea257a5096a5992a20e72c751148596242f754ce32558edf)))
(b 117
(k 0x6cc34bb2fd09)
(b 111
(k 0xbf9fccc9ca1a58a2e90a626f18c2725507037a2d0a2594a588c6b398e5490745d7e0e2c7214b759ca94be1363)
(k 0x1ca84c1ceb3a451b34a94c45092a559f654afc3353eb1946999639f838e72df394eb2ae0ec7))))))))⟩,
⟨(b 160
(b 180
(b 106
(k 0x1734983a145d14e2e913534bf25ca76748b42a02dd049b7576ad3cc5c949204692a5136d9e62533744c653cc698093b21)
(b 178
(k 0x2e51f072dc5497e2a2f14fd72dd0a48d4855397ec50a76297e4048b5c842aedb6ad)
(b 186
(k 0x83d341d5464badd01254bf076d84ea1131cd35014292ab918a4b9524592a2e946b126ea6a627885cdc4b7535161fd7ead10a568ed41d1b52d3b4ac8f4b5175f9e29d)
(k 0x29cdb5496f210df5b8769d521314592dd5a54963595e42756e58a624aa9a5c821516b92248d154952fc9d2c5b749))))
(b 177
(b 186
(k 0x314b71216297249a373d4aced0932c4f72c8855b9da4ecb45c98a3152b2e55a2a45d3c52b086a49171b428bb2dddb4d)
(k 0x3b65aaea82224812d643592a4b94f4f5085969925b98a5c92b490b756a565c88b0c5b2aa4b5ae854964b796853b148b2dcf13dc2a51e53ae69b19))
(b 159
(k 0x232dd3b4972366d9da9faecc93ccc5)
(k 0x5cc05231bb130bf2e4a327c773b653073240bf56cacb52dcc92ee3212d4fe7719629da1715cab412d2cced5a4e85fcad6e5ca145757256ad42b602aa85fab49d76854cf4a7404854b58b2990c0d1b))))
(b 164
(b 180
(b 112
(k 0x952d52129ca93c5690afa5c8f6992a6297e4d94613f48da6ad3c4a943883a3d3b53ce45452a56aba10ed32e4865485aaecf137cba5386faa4a714e95a0e954b6d319)
(b 106
(k 0xa32ec69174dd11983a82949463c5e695a1441d7ead1874be6e6e95a89a0e146b9798d3210814f89dd45414c52a529465f85e4ea4a964175524a9a4a55d942e1)
(b 110
(k 0x2b6528b176f32551941c9f31433a465394b48531459e6a3)
(k 0x4f8254ce2aa2683aa54e30b142949530937494673cd5251865254f3484855a52907b429023a92a7b8ed94a32ad2c516bb0ea4593e5890abf))))
(b 165
(b 178
(k 0x22cbd58c1c507519425397ab909fa9cbf9da4694a96c53dc9896a13ec7568ad5f97b2b)
(k 0x5644acbb89d05270bd2d6b325056c4e562558a76cc49582e54ea32d4bf42e0e91ca41beb95298e549426295b4ac2e5da5498a63cde522fcb92ca5194e64cacbb5a97b21))
(b 171
(b 110
(k 0x3141da799da4ea310e7aa42bd)
(k 0x9caec4850a9c853b152b4e4dd4a97e1366ea465fb1cbb0bf9c92ac54fc4c1139cb1dba3d57af14a431d3e648975d88525d7e256674fc97324bb41ca35a89b2729fa56972a57ad3))
(k 0x1235eb4ca3374c941ced13b5197a13b43a8d2f8391e89ae421de664a324f9720b164b84bd314934ac4ad6a6e95a62a7e9f0c94a8a962a325ea5e26f7))))
(b 158
(b 175
(k 0x2fd3edd2e45367e4a8a6c85a65cb14bd3cc4e576314bb25d2a928a75cc5c1769f6e9233a58af7)
(k 0xd390bfc5ba7a4e49131cbf324b72d49caf4b9788569465bbb497091d2512c51425196ef313d4b976bd2d5a70b))
(b 152
(b 165
(k 0x5dcc485294385769894a4ec742eca3ac94a639725eada9ec840855cd751d4b4e95193a6482150253a629d2768b2e57e22492a627f892c2dd2a322ea5a2d7729)
(k 0x4f60f294853125215a5e97685254b7524a309d5f96f292e616989f6d304bafda6252ad25ca33144e4894596ebb324525465f9424aae4a57f9f68b84fa74a32f4954c4c9314b72ee0f1d))
(k 0x62bdc5e8ad13e5daa51762c0d213fc21552819e6649a62fc25a95bfe528c9267da72a95249f62821553213ed1342cf112d8ba83033ccf75257b1d))))),
⟨(b 172
(b 98
(k 0x5099e3bad49534c425024a94e7e9b25555345d0728d4b29dc6c7031a9c874aa164be0e0ee2b254432ac0ae7e4798c93a5946bb1b2379fa1be162848153a46c5)
(b 161
(k 0x8bccc17f10d8f174399a6b96a5b97e678ee62899c5d2772d6cbb34d0707edc48b32d299398a83847a1d073165f4b)
(b 168
(k 0x26b17add1483a8b2f34d4f0c7768ee6b9ca6896a102458ef5b35cd1a89a7330b5479a65f996918ceb398b4b0dec588b21c77634bbad98a7b8862db1d56d194bcf7a58b733c93688c722daf3f)
(k 0x1968711c1325785a8485b648f33c41d9647b44d71027193a63a3a6c85dbb4bf33d2a2ecc733d1d0c74299e4ab8ce50ded93696b21))))
(b 118
(b 178
(k 0x1be5095ad32fca7101535fa5f93217ee39ea542b73f53a4e91a5e27b3f859ae13f9ba2f5b48cd79a9ee4fd671dcc526696a9)
(b 196
(k 0x2557e6f9b32149d172629c94aa0a6a6b97e72c5529151ad8315cb4b29e4697a2b09)
(k 0x29c15a35d6ece6ca43153b52952c2a6b6b5a4694a2a6b94f090adbedfa838fb4bd0b8a9ae7689590a5222e8729d4b35e1331)))
(b 100
(b 178
(k 0x20f6b0779b8529f68741e2e97d6c8b87e83b44b1c2cd7021e0ebbad98ab5a16338e62cf0734c3f24da25f9af3f02da1c671ac8b5e89f9f669d9c672acb396c43a2d766793f5f89b99d8b4b)
(b 193
(k 0xb71767d0729c10ebb8aa436760cc54bd6b0ae55a0e908e645926d1072e8d674c555315738e8bb2664283d2cd7)
(b 190
(k 0x3ec52a429193f84d6d2f5ac4be0ed1052aeeab0b35c426422eabb34ccb344bf8ea4f4b)
(k 0x22f3f4cd734a51d49d0b0cb68b4c2fe4293a72e5076c2e5280871aecb74a6426ca0e72812b2376aeccb365072fe3a394954d62a2671752d2914e6b8ce8b98b2341d2f456133d))))
(b 112
k0
(b 190
(b 98
(k 0x12b0b3451734ccf15b83874c7696438a752c87404e915d0b4aaec74a2e3a4fd6ca12c5)
(b 84
(k 0x13f41c9f0ce858ee45aec3a69653942568ae4fb14d73444fe3a76a723eced42a12cb)
(k 0x10a6698b19474cb454565422f92a5ac84ed107b5b1610acb202ed1e4b5316b610abb2c4cf2d4cba59af091d2142bf32c58b16b6809da04aba501b8aab19a59aefb)))
(b 82
(b 168
(k 0x8ca4a6d475792d4bf13d72a3a92a049f11d68ab683a5e9490792a96cb)
(b 182
(k 0x9971916bb09572aaa2c8da40adcc52d4bf)
(k 0x4fc7f194151d41c9e8629dccd2dca734632aaa5282868aee3a06f8ecf596890acc95fa8087eaee321a2bb334c58ea943f60e2ce45a1cc52dc7741cd38c9aefb)))
(k 0x9fb952f42d294152114b3464284a2b3741c6898b1913f84a5e14f1d4543467e85b2ccf9ea4235cd132d1529e6e0c57ea2a6f9d253a5633674942dd025f9965a94b55))))))),
(b 106
(b 147
(k 0xf2ff3d44550694a3693a6309484214964f92a252853fd15574f210b296cbe4e312a3fcd91a4857c90224c7410c75214b17c9ee40a168389d31d07254a7a4e3bac5f70d)
(b 105
(k 0x92ff28d074f47f9025191d34451c2c9b69851a04d3244fb83c344eb643fe12859ea68a0a7b8ff41d0b3de1a79)
(k 0x10b3e529414f50951c8923a90b1d38c7b93a85a727187ba17595052958c340a4818689b349b23ca1653c243fdf28aa168494e248b21635742c7b86a53b1c7711719e16d310cf90a7849ee85c1e1afb)))
(b 121
(b 82
(k 0x31dd70944d0d3dd033eced47421afb81ab273a428ea0a8993e44c1c95)
(b 90
(k 0x44cfb1cd3140cc741c7b9cef91073de4242cf77d962584b13d5073ddcf0d)
(k 0x1f30d4550544cc7049c35f2639ea82884b1d053e69265131435f2639d4b11ce438868ca812760e275f2588339145f3c98e11f0731cf93a8730f4b131d1329)))
(b 101
(b 90
(k 0x41d0b4550322a7cbece707d8f62a7ca3b3122ac7121475f2448898abfc1f240ca6428aa36839d611eff21c711dc7b99df70d)
(b 122
(k 0x21a831c4930b186a746520a94a447da167b9ce79)
(k 0x204791c4869b2639126d87f90cf742ce7364c7a4994fb09d23cf2488d22f8848e4b1244690be418d6792dcaa13a5105a7b9e4692dcca1fe32c1c4f2c4353651329)))
(b 141
(b 82
(k 0x27b2113144c1c224939c82a27b39289393c91d3fc146d290c1c259263c9f71394be4839b2588b244a3a5b8ca23a6c944fb24cb721e5309256859fe4f5555a5414e60e439a305)
(b 90
(k 0xfb3b4f543d0b44cff1f31d0288f3890185d3fd120a88936563151ea73a0e7ba261a4f763929474f5245ff21)
(b 186
(k 0x122ff049478e6891224491e79082c7502569f2588392c49f3c9225531c124f98e8638b6490f51220e848e68f19cf2750ff4e9b240833acc5f1cd053c98e3fc731ee495543d1eec710d1265)
(k 0x9d1e4811ea23aff39d132b5f283a0a126f538cad27c8322c430b27b9fe8931e92650f9899da7aa62079a6a7b498a8f95243d2463a75))))
(b 151
(b 168
(k 0x274b11d48396244a14525fe929a68698e65149448b1144899498e2748f2dca72250a79)
(k 0x11e82c34f545517474d911d1cd31768658a90a1960a8921a6390a45417e529c8da6792b0d3cc4c45e0a8a8769e4ff3d51594881c1d1731cd31fea5ca61afb))
(b 81
(k 0x10b2183c7468c2d031fe58c2486a3695a2a42616212f9564957f8a0c34acc25154144c5fe8190b2983becd9)
(k 0x83a12819f2852067a9f2cf1f22b2f745e1a8aa542568686a264bd0d256162548f4acb322d138390d41dff29)))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x200020400300000000000000000000000000000000, 0x40000000000000000000000000000804c29da010084080000000000000000000000000) ∧
ClosedState 279 (0x10020400300080000000000000000000000000000, 0x40000000000000000000000000002004429da031004000000000000000000000000000)) ∧
(ClosedState 279 (0x10020400300000000000000000000000000000000, 0x40000000000000000000000000802824429da033084080000000000000000000000000) ∧
ClosedState 279 (0x20400301080000000000000000000000000000, 0x40000000000000000000000000002004429da030004480000000000000000000000000))) ∧
((ClosedState 279 (0x20400320000080000000000000000000000000, 0x40000000000000000000000000082804429da010004000000000000000000000000000) ∧
ClosedState 279 (0x80010020400300000000000000000000000000000000, 0x40000000000000000000000000002804429da031084080000000000000000000000000)) ∧
(ClosedState 279 (0x10020400300000080000000000000000000000000, 0x40000000000000000000000000002004429da031084000040000000000000000000000) ∧
ClosedState 279 (0x90020400300000000000000000000000000000000, 0x40000000000000000000000000002004429da031084080000000000000000000000000)))) ∧
(((ClosedState 279 (0x200020400300080400000000000000000000000000, 0x40000000000000000000000000000004469da010004000000000000000000000000000) ∧
ClosedState 279 (0x80000020400301000080000000000000000000000000, 0x40000000000000000000000000002004429da030004000000000000000000000000000)) ∧
(ClosedState 279 (0x80000200020400300000080000000000000000000000000, 0x40000000000000000000000000000804429da010084000000000000000000000000000) ∧
ClosedState 279 (0x10000a0400300004000000000000000000000000000, 0x40000000000000000000000000000004429da010080080000000000000000000000000))) ∧
((ClosedState 279 (0x20010340008000000000000000000000000000, 0x40000000000000000000000000010014c29ca0100c0000000000000000000000000000) ∧
ClosedState 279 (0x40000020010300000000000004000000000000000000, 0x40000000000000000000000000010014469ca050040400040000000000000000000000)) ∧
(ClosedState 279 (0x40020400300084000000000000000000000000000, 0x40000000000000000000000000000004429da010000000000000000000000000000000) ∧
(ClosedState 279 (0x20400b00004000000000000000000000000000, 0x40000000000000000000000000000004c29da010088080000000000000000000000000) ∧
ClosedState 279 (0x40000024010300000000000000000000000000000000, 0x40000000000000000000000000010014429ca050040400040000000000000000000000)))))) :=
⟨⟨⟨⟨(b 121
(b 111
(b 90
(b 159
(k 0xa5a163290a0288a3a8699c2ccced1)
(b 180
(b 179
(k 0x26373031d7e631319c870689b54a3457a6aa2743)
(k 0x6f8a5cc52943485539425991f1321c98a46868ceb1a964fc6f19e86b381bddf4383b44434a121573a690d68a5259883a954f5c4b3b45292cc24da294cfe630b))
(k 0x7729c6707719d8f1b129258de9186e9d8b8a7ca14fd634cc4066286a26a1c8d2907f29cc74b0fa2ca868ca7a5ba1a94942878589899c3c8ceb890b4d07d6394242ae33d2dc21e33438db14d1)))
(b 95
(b 179
(b 175
(k 0x23b4312d5f15ca7)
(b 199
(k 0x214c74741b4c67e84788e6324e3a6290643a94414dab89da42a3a689de5ac243b5deaf83398d0ed5)
(k 0x9e8ce848d122ece6aeec9e91941444cf4f919eaa8488c8ce7cb14ed63945213053e53510e6887e53cf6ce3b51d4f4a598dcc439aa84a7a18e6791abeb3844cf5f21dd23989a35b)))
(b 171
(k 0x6d9f8ce56eec3090a86d6c52a6690a3373166cf850acd1dae86756ae7430c6628ef132865285a92ca550a265182b28d26133b9a952144d8b31)
(k 0x18a4988925abf130ed4398a3ba6e91d6d433dc2160eb3a86af9aa096f791ae64e4c589cec23a4fdd973999ee9dace83850a7b072cc23a6383a9493a1ab6d1)))
(b 105
(k 0x37bdca10fc0de99286967703f3b8be918ff0b0992867e8392252b4427ea10fe160e2a1264670fd438391e87)
(b 98
k0
(b 85
(b 179
(k 0x7cc8c92a6227d9cd115592926113397c849d2cd121e627bd6c056258db3f499ee1325392c7e4784b338992846724d0f7314b8e91d1dddf13)
(k 0x21ddab390a9b9ee8ec1c6f1dc9308ea6293a591d05fa5a6ea9a7e932854e47a0e7ba77131124bc895690e138be5e96ad1))
(k 0x8ec34f74dd3b14e5186d4c96f1b21cd1))))))
(b 131
(b 105
(b 190
(b 175
(k 0x17ca50dec9a9767544fb5ec28b1143515c3aa35311d254de4f856a2c91254be09988e1ccf474e5515190b5c3b64bd11d88a54e73f)
(k 0x1094850b13f88cad2f49d1d52c445159d91e86a3b5314abd88ea43739faa6a581ceb258a971122e5733047d4c4f1bee62a7513ecce295513ee5723))
(b 172
(k 0xa5acc4c8727c8f4cc2f93e9991352ea6339ee47c44296b533e264fe467ebe4a99534fd23476263391ee5)
(b 73
(k 0x1735e50b52cf73e413f90dce776708ad4ca5364e5206ce1f84aa7c6f1ac1bf0e8cb9492a32849898ea6b6762e7f1319c2954e459025a8445328ea7d339f8b9a7dfb2b)
(k 0x1b6769f3dc47a7f231f288a0a9ea3a6c8f94465610f3b1bc8f3dc84a526ca3b133f6ce61))))
(b 95
(b 104
(b 98
(k 0x4c5063e95b3f2540be2bad8a71f49e30a264ab14418e23e8da3992b2b01f67b313f5b28aa0a266d91661a53)
(k 0x1b4406623e90a44a525ac84c74349f88cd9d232d533b9a1a33848d26c54fd1b59cb5adc241f6625392a214531cebe17c931cc95999124c884a149539417d164a9263ecc4db13))
(k 0x2048921a4a856cbf090fa45c4c6119d012658ead4841c42bf3f46ca71323ca20e31d1e4478e239b64c752932b5))
(b 85
(b 112
(k 0xea3296a8ed5419d6a53a26732b4444fa4495a2e2479a31148d3b4a92323c6f44db33115a3ea12448b26c9eec7)
(k 0x2466729c4acbe3f9ee3394aab04abed2604f2ca3d133dc7f1bd4ab5025a46a7278294575337a564387e21b130ac6d0a695aaa86a526cccc6720cbeb1))
(b 90
(b 190
(k 0x4cc17e665a8338beb12d646930532f87e2f4fe37a9cab1623796a559355347d265292251d2854e6cc4cb981e54e4cc44d91bd235e9568f)
(k 0x3794e4796a7ea2a6290b792b4ab2c40beb18982fda5531fd4e1f895af51e439567bd9c17d565a906438fe14d2c8febd17d4ec7))
(k 0x735396b133dc8f0fa31c8f568fe4e9325091356d5621aad0529fc5f2167e3ca46b7073888f27caf54e0ff1124d333e5232acf707dc46628f31d6a81)))))
(b 123
(b 105
(b 167
(k 0x12f62c6f475734cd4b43c673dc0c2a776898a850e296288faa1399ee1576f33cac869429fa2b43)
(k 0xd929a7c1fae6adaf73352cb3bdc6748c3967f4303f3f90e398ee33a0a2dd0d474957ba8612a39a84cb3f51d11d50b64a52b53f2b))
(b 112
(k 0x3b48b1ccf94c495052a869590e952d8d276a3d053dc29656409731fc538fe6cccc6f48cf750d2a93)
(b 106
(k 0x1ca83c751e8122c1ca8f8ea0e9f4fca723a2151d13d1e358fe379ee1fa713dc7d02798e3a3ca853ea5)
(k 0x43ccd071bc10b074ad16378c6a50f79584aece8b14d52a15433f60eab0e5998561f9ee13245a9485224770fe5693))))
(b 99
(b 180
(k 0x5ad2f46d4b0cf9ea4a14b33a848533cbd98dcc99a96102b52cd9e9fc4c5357a508a5af5be9487352d672b)
(b 187
(k 0x1fa693b4569664cace5b9622dcb12ceaa7310159962419327ca9b31094bf4d2509da284952ce9a65b1c3ecbe0b598a854a658b743c0e76958a85670d16e9492a7e9066a9024c99685)
(b 152
(k 0x12f040d9d6e6395b2532cf90879aaa55995a5ecc48696698a6f29)
(k 0x16ea532c58833ac62a5b840d556744d37808aca961a84a842234b98a8a8c91552e6e868575533ed054b33d63101bca669ea1b59898a5204b7254bd31ccb13250aceb70f))))
(b 187
(k 0xd52cca0a3a4c9965a9d38756c2958eb3a26658d55acdc1dd622956a8d9575f1ca5a8ce56a3a8396723)
(k 0x90d4cab2cc5a9662b6a5354b344c5995a62a26c72ba8607331d5ad50db58c25212acad8e6b333cec87a4616323ad8e61cece1535a9ce271b))))))
(b 175
(b 131
(b 85
(b 111
(b 197
(k 0x2b4cf25452e3a919324752352e1ab51424692a448ea6c84b568f51b5194f84f88c3717d32c7099a5a46079627d8ea1ca5f174fb10c4f3d9192547d62c626c64f8b1e24f71d4cc96a9)
(b 77
(k 0x98a469b8c23798e2318e7d95a428de4997c4cd314bd0d2a567b991d9182a74f8924da35d58758c5458e54d9e6e4b)
(k 0x9315256a621ba54552149f1bc52e363ec9892d1d264abbda1a2629aa3a86d2cb1cdc54a6286c8ea667)))
(b 118
(k 0x3d88c3719c265aa94a9a95aa69a8ca389b22530d3655a5f101264890ee82061b2a46ad2f9012a4996aa7c37d09498b21092fccd9e7a95a17c2b0592f9ecd53e884af4b14d4a135552a7)
(k 0xa52aca2ae64ea962f9624aa462125f2543f3e53b2c552b30b1988a5bdd234c425646b38954c53b399bc4c59e7c9b2131c3c451548cf54a97d664ec954742c9be3ea1239c442a52af953af49f)))
(b 73
(b 105
(k 0x8c92a53932528aea91bc1326f298ba27ad41ef114a9b25881ea548d2441edbe812f82ea640bd2a7b12cb113d4e3e44567698a3a952349d2c4d945cdebd)
(k 0x27e7d2123ead54d364a525454b14df33cb70e5548be2792a5887b2c4952758a1623daa58e3794a222a94ecb71e4b131c15f3cd762223a176f9ea9ea2a87a2e955e93ea7))
(b 111
(k 0x593dad4a526491988539ec932658e42a544fc2cf199fafe4b2d4433d9325594a2d82b314a52ac5ba586f8b729c89254e52b496529327b2ae6ea9)
(k 0x4ed2a7ca9c2d4f6469324094a4982b66ead96a812a47d55b1cb713e8a926378bd046dcc9687aa54ec5))))
(b 111
(b 97
(b 180
(b 179
(k 0x4c4952a437d324fa7e29c975f252549174b179a6aa28aacea5a8650898ddca5d9d4394a7aef)
(b 203
(k 0x17c5e9319cb342c21b4d2c9421ec5f4354e1bd0d33a542546136c9329494cc50d0a867e9a6dc349e9cb319098a77086ca5b61dd4a62a7ea9)
(k 0x2547b24c770fe458ae2148b2a5633d8ee2546113c851dcef48d277b1bc28729285de91aae9f8d66c9670b)))
(b 166
(k 0x9da7c8b46c23677afd0c5393f0d2cc25815ec67b5394a12ca78da16a9)
(b 194
(k 0x98a4c31d4e5495a98854ac7330a93ed6c266528ad9d438dbbd0b4ec5293e4994f2313146d26869664353136cb546c264de8524c3a9328d956c7294ee0334c8a2348ea771296d94a57315534b)
(k 0xef4a9dc2f15cb329c19c2f3d8aea914e378da0a71392c7719c2630b4ec522a9ea99a5256a36539bd2a246675d45f11d331dc77c6d3ec5))))
(b 85
(b 179
(k 0xa910c891b429b072658e19d52b391e1eaef2fd0b3924c5cd530513f33bdc19ca25e8c2063a599d5359d531d)
(b 99
(k 0x25aa48909363854b94854c4ad3dce4d52f40f7375484e4f8bf0509fccc961382f9ecb52f4ab09c932429897a11a771a4a15499e4bbd817d527b24e971d)
(k 0x31c85080a1288d8d428687b3548531dee98854ca5314f63b4b41458e2e33a0e2f9ea163509ed077785096a54ce6768ea6e1ecc71bc930a12ac7b6390a5496f390db548de49c769677)))
(b 100
(b 203
(k 0x2b4538f6c68ea5fd7e55b14e506b529b6728f6569a65397f3907b2acce3b97ef715134a7a5fa3234e527b94a0f6db16daf5dd3759d3f3dc2da6e9f9ddcb1d)
(k 0x3de465758cbf474c54dd0708398d1a2d85b05b99a3a728d24b48c8517cf65fa9c508a1396c66ea0a62ace9fa670b))
(k 0x53a541ed4242a76339668587b90a7b58ca74a926254a524ceeb50a1294935994e6283db14f7294851dc932fd2ac7))))
(b 171
k0
(b 117
k0
(b 99
(b 180
(k 0x16a55e5c5a96e5f97b331665ba362567352d3d43d7a6982153a509cd7edf)
(b 173
(k 0x4a5b6a31bc394e62d9473302b638b652cbf2f5874eccf58d5339b7cab)
(k 0x2b7253bcbf4bd4b4dc12986d6dca1ccbf2a4bd6fa2a6994152d7534e67390bf6f9aa99a6e509562d87d942c72dccb2f4df458bf4ccb511d4d2dcbd086b1ebe8c9f25b97adf16ce72b)))
(k 0xb3c6c15d6adf11cab0cec7))))))
(b 97
(b 83
k0
(b 111
(b 193
(k 0xa58de52a2a9094e7703d976c66d92a368dea1)
(b 179
(k 0x4ccf46f7698a558963494212a7eaf4d5264ab5499ca524c471aa3c837a942251d2648ed59284754a4782ab69f15f7cada52a4a84894b554b2950977a0a77)
(k 0x9ec74ce8c97b4b3bd254ec4a47d7789fcf64697966272794c51d2f6970b)))
(k 0x129b1ad40de5db18b7768eed5)))
(b 123
(k 0x7296c255ee3da0a448da5290a72aac4726683b7cd711a2d89e3282fa548f3f53148c4f6baf4529326f9ae4f8d71ed2152cbd37c52c1d233dcb38e872a7c27d4e8e9fa6ca947f20eb32f666b5)
(b 131
(k 0x2faa6963e646b3394872ac2a53388a767c90e0a92fd2d5515323465664447f474f952ca5ccc8ec8d4ebd27c1f4be9b95a10da5ccd6353a368ca4615aa513d88a028ca46d5364893f53ec7)
(k 0x2cd6acf2c4b739439562559064f50d20df65a8a6ad4df4a666c70a5d9e3a999f6bd15629488a3641a46d563811174ab58ed55f96ef7)))))),
(b 162
(b 179
(b 126
(b 100
(k 0x3cbdc871f463214194c253862984ce49a228d204328ce74a0a9ba3e9f)
(k 0x1769f03aa048d4788153a0e7b976bd2149b1023a94e0ea8f11d478de428fa592ed2611d2c9d4794f936b505d215ee5190e839168e94e46895a5d4347d3eb7))
(b 112
(b 74
(k 0xbb499eecd0af9ca86a2a1298b5c50d5eaf9438e95315097a5caf54e5a8e83ea346554a3f05)
(k 0x35d995a51514d96d451d36c8294653a2a5d962549b67d14d2c838ac6a23e8475025923e999cad450dae5d99a2654d8fa2a8d))
(b 168
(k 0x112bb05465ad74a49e72844c154e4c846d9d9ab109bbddcaa3a3a5788d1f4a782aa4a69ae94a0a92a3e4484ba7cb14951a66adc4795e4d926495054ba3e2eb513293211a8f2c4936694eb5)
(b 91
(b 189
(k 0x812a48d1d4b126456dde3aae624da27faec6f)
(k 0xbb0b74a912306b73e97615fb3adca932a7ca73348f11d264b16b8879952b60c60de6a4ada92d7dca5384ad525bd7e0a669644756e4c952d10d72c49947d1e519525b94e16c93345774b))
(k 0x4a58e47b5d1f29c2ca528a9154a48f5dcbc9f)))))
(b 167
(b 186
(k 0x3551d2242255e8e96e599aa829bc16f755a9ca6aa04a690a449aa7ba1257e3a8296f3f23eda9aa828b3414b5354b7a397e40a12b699b2d)
(k 0x54c14e50af5e9ce3bc550935445e0a37a8e5d99a8aa3a1ab5339e3e95a7c2a60aa5a12dd19a22a9b9bd2d0bd96c7ccd4156a6d952d1))
(b 159
(b 172
(k 0x3ca52b135cc72a44ad3f9ca1e47d0996a8a19ac91ece725d09206a2b5)
(b 95
(k 0x6ac757688cdd2b1aeac85bd15376aa4f1733450dae9bc3c2556a4b8a0c9d3f264db5461226f1d6a99a959cf1f)
(k 0x25b094442d57a6a9cf1f26e8e99a27f098fa56212b147539514d53aca50f1055e92aa8a527282bacd091d4166578fa056ad1)))
(b 163
(k 0x1432731d109258debb4ac4e4bb8ec7d1143c2bc932ccbd5a9931525a10d5a9964ea9a3e8a97a95b5cd5)
(b 187
(k 0x41592949d4d722a6b99a4ba8657c348792e12d8babec1b5d053352964a7e49849c7dce6da7c47d434b9664793e5783b8f6972648127d6ad1)
(k 0x10556d4b2a28fa628eabe11edd4265a58c3d1509f4a55193a7e4c5292dd254fe8b172f493a3a50c8527c436a6a1a5268a4e3e6295ee7))))))
(b 126
(b 95
(b 106
(b 179
(k 0x14917e4da6e5bc5c77abe9b96ef71525ba7aa6c2414d023a91e3cc443a9024a90b1d)
(b 159
(k 0x1cd534dcada3e9ba56a99272dd4d54d1d1ccb41a6be3996e809523ca1e77a4c748ea8896e80a3a81)
(k 0x849435255357c9b4de2ed70d78ba2294c4c82a129ba53070734aa0a94a6e83c7424e2e47d1795a3a83a26e7)))
(k 0x214a7224e70575da54e52fd49474a313aa687b9f49d9494e8f849afdcab70153e9ce25a7d1eee935c153290213b1d729261e4150ace74750aa9))
(b 74
(b 106
(k 0x29d494752d26c8aa2e7ba920ef998e9de84a22930694b93d3a48f5352615fa8a4c9d8e9371b02cd35268893a4b91ea4a5a236f723cff44dd2544611a49b2763b29)
(k 0x4c51522c7d31c8b9ce5ea9289a9cb31114254e0e93c904bf1a54939e5208f8da9e3a9d))
(b 179
(b 60
(b 106
(k 0x23e4a5b1a4631ac772a46f29c8b0afc25174a4e910b1d9288aa12aaaf298ab2a48947d18569a68792062293)
(k 0x3907bafd0a51902b739489234c7042d7e52a498e5e840c74c74a9caa712a3294e8e9ca42a221ee954388d394853dd26a9))
(k 0x9518e42a3aa73dc4788ec4c8f2927949ad4194b547912438fa4d9465d88ea34874462a2349345d374754ea9))
(k 0x8983a26a715553a869d1d226c8524cf29693a8e848622951f49b474aaa74d2b51217ba7e7d94e8a84ea151d8391d4562624d313953f0c244a0656a9))))
(b 108
(b 106
(b 95
(k 0x46c99029a2e736b9ee4c916c924c6f07d299eea3b9c458e606b8dbdd2b081959ce53264d24fd5f6ba1e3bd269720e498972edee878118e64dc5d1d43c4de928ebddae7b)
(b 123
(k 0x25659916bf2a4278fe958ee13c6f40a5cbb29caf1ce0e71f5e837ca4733dd1f5982e9fc6f4ba641dcff8e9ce87a0a9584c92f2d175ee7b)
(b 137
(k 0x11d89c7c3795e4b84ba34811ee3a276972bc7b88b5d07095a3a9789a0e5d95f29)
(b 158
(k 0x1ec97a6b5c25c50d261653246c95ae8793b093bd39139a0b9cff11f4fe26b789fc4e867fa0a8b9760bb131ec8546e9b1d)
(b 172
(k 0x7d92630844d2669a8a0294d344b91339d2696a3739226a2a728dc441399fc74fb83a36888546eaa6c75114e4ef3ee26534ef504af44509475ce4b)
(k 0x1272510c9944c335264d89e5794ebd11195a128e93f5da2e379e627890c454d425ee97))))))
(b 146
(b 168
(k 0x26a64bf0594c96223713539a23d57e0f58dd6d1f4de9a8513f869eac4889bd49f485375256246cf5a69f489a7e7397e56d3e689ee9d)
(k 0x27ce75650d29d3f46d4d4a413ab37aa522ca3668885a693f1d))
(b 186
(b 113
(k 0x95c15131bc8d41c95)
(b 99
(k 0x934ad0512e9d3fc25e367fa3456d138d9f657aa664a76959fe839a285)
(b 92
(k 0xf70974fa3e86a227bd6cff1414288b4fc4310a97184ca3dd3f3daec4ae1a84a7e83b34fb05d2ecfb1bd2a3292e1124bc6d1a113498f6bb1bc8d3ed0b4d)
(k 0x9bbdd0547d073eccd4acf51ee8d8971ec6515444dea7da148da6a0a8b))))
(b 90
(k 0x99474345327acf423551484f52cbec27ad14ca7e8e9eacd222a4a427a8b4c5d2107b114f532d7)
(b 82
(k 0x11a9929cf55041bd325389929d273d1ec21265ac9eed7117434b215ba3c6e12979cea0bec27f097a9a27ba3b05)
(k 0x2ec82a9a235054f622739f48d9764c9ae2127d23511474f53367e7d846aecfba683dcfa9909f3753d436233f39d1d113234ff5da0e6ba1b4d9c994bf))))))
(b 168
(b 106
(b 72
(b 172
(k 0x23a22a3e7da5b5950441ce5a39ae8eb12b6c84db20e7b9ae93a268fda48d9eea09aec4a1e5351b50e3b51)
(k 0x4f52d27eb6a9aa8a5b375f5054749693236d518e95e87a0ad13ec5c65a53a0a88a42a487529d119e93e25d32287053363b1b))
(b 78
(k 0x434f5534294b43d60b2f5942528127dee82926739eaef0978d9fe73a0ea7)
(b 134
(k 0x3dc351b27c1ef0d34682993d50510d9e9ea416371d)
(b 74
(k 0x9735ea27de251f444436a2a2a363bd335b2233f4b423693a89eaa49f74d)
(k 0x26461534496527dab6829a22d0ce30a1a1a53a6889327d1da6d451109d3493e1264d54826a3cbb56d332111f8e9ae82a9af5)))))
(b 146
(b 78
(k 0x14e9908dc3d4e7398a7ba754d2363d47927e7aaea3e2c93d4c853c6d0744e1ab110553a1a62a6ea9)
(k 0x86a14bf36c8d07586a652d47446e5a97a4e90a6e8e88ec1d5152d4346d7186a748695e23e6746d05539a26388dc742beb689a0aa74dd5265))
(b 186
(k 0x10a994c48d2a49d1f66393a3a89d82a9d1d08dc14c7539327b9ae8e994bf11b6293a829ee469ae638bb4c8fb414f7194851d49fb5d527d)
(k 0x7b9f66ba3a25e53a867d82a624149d08da65767d9aea932d243d5128f9521c5ae0a7a3c6cf57d8af2a47d3d4bf8283d5623892f3d47ca0b5c8d14e11b969c4f5588b229d5305b4a14cd))))
(b 174
(b 90
(b 106
(b 179
(k 0x2cabc9ea1e6ba5c9947474a3a9eaf54d)
(k 0xdd9ba5633b5d0d3448ea56b49ef1f1ae7ba572911f4a54d4f7628a95927d294688fb75294ac93b4d8c6ea569d95e73a3a13f1f25def3f21afb12b4b91f435ee899f6db))
(b 131
(k 0x8f9e48d4f5153fd79098bfd7a23b3f4f62690a2add3ec89abe9bafa7fa9b291294f5d27d92ea6a2a234654557b1b)
(k 0x2376302351e8bc6d5e62becf70bd2c6567b9668e95e099479eebd8db3444d8a4dd1f4a5ee8e9da8a9f614e692a45f2651d22a46af636bb)))
(b 78
(b 106
(k 0x1bc8f12686c4cbb344f71ce37a7c1ed4e499de38a5e4f894a4cf773d8c27dee898f74a46f73a1b3f3ec4f54d3a57a2183f3dc931bd1529cbb4b93f1b)
(k 0x27d76a92748aa7a4e84faa49935cb34349d32ce4fb2362ed3246c994557a1054baa4b12cc4159a469528a9aebda49ce7d9d44e962868b23c84ba4cf735d4d4c84ba0457e0b1b39c82bed5329))
(k 0xdd27d0d9ca74c712e5897a5da02a289ea0a9d2ecc7266727508f5e9ce6d89b9ece74f889acc974adba7d93d47c4f6273f36c6bbee1a21a5ea3a8f26c990829d51d479769727e36b5)))
(b 180
(b 90
(b 106
(b 182
(k 0xd24fa525e8a254866a7e4093f134c57930dd420439868d24b8974f8ce9d1518ac043460e8d889b961a9b9fedb)
(b 91
(k 0x2fd0d0ff47a26102590e469a1976f51ecb18d23d902dd07b2d8d27b87bc7d028db440e4a63d90a9f)
(b 195
(k 0xe53748d204db0cd649ce9f113a8ca48f90f44dae6dbd51b)
(b 221
(k 0x3d4b34ad1b235070814ea02e727c7f93e86902948bac9)
(k 0xa8b34f54951b404db51cbb454a8a52929d298a2a8db3a10d64d44f53951b2f69a47d373d60241d136d8bc44e2a9499293a3666a7aa3889b752b27d29434f546ea227ab33fd1b51db789)))))
(b 146
(k 0x86b6c61454e925c3aa1a6d8978daa499)
(k 0x1134a4dd344f53249f22a989fe8f86d9ec8daa26dc54e95493ebb1158d92e4ea3e86a52cd059d0d2b4ed136ea6e3a499456364ea5225290ba47507594c55515493ed7)))
(k 0x27cbb20a5e9b622a9f4e9ea4c994455fe4b94e66a620cad72349747ccd29e72454bb23446dd3394c46ba2b29549d485))
(b 84
(b 100
(k 0x3ec20e677d9de46d76a6a9cf735c9ca428d8754b4f744d218bba4e71f65792715)
(b 104
(k 0x1f49098e2e86e8cea71147d2651a4f9547d9ae4b86bc5cf71ea543ec6f5d9ae850fb8ba0a9fa0e7387d9df2b8a9ea75)
(k 0x9989aec06f5794eb3c6d135d92e958c4a624ca2aaf6bc5ce73dc3ecd78ba2a6692e9d)))
(b 204
(k 0x8abfc4b9f662962429271332425cfb2be56a3a0e37976628fb264592a4e952c974ac4bc6daf170ba8d833ad537899fe86bdced)
(b 60
(k 0xaf6baa44b4e95d91b5f50d54d85152d47d96a4cc941af17beada7b873cacaf3de1a8d8c53dcaf46c9735e5ab1)
(b 100
(k 0x18d4b4fb3a4af3b44b50d6b6eac487299d3a41098becceb09ae3ece73085a9766b99d6215f8935cea4edf44acd78ba2a769ef65)
(b 92
(k 0x22f3d434c71849e98e14c95612c475)
(k 0x8dc5c2d62e8dda5774fc3edce0414ead4b19584eb9cc5149da7bc35654b42fb259eb121f717454853fc5a95e769ef0d25d3a79113959ee286b531d653dcbb12e08ac62ee9))))))))))))⟩,
⟨(b 181
(b 85
(b 147
(b 119
(k 0x5461a88a7e96cac5457a728d14ad734fd3748d6b1d0a92d5be37884b46a2a69fa9185aa0e7e0bd84b7cab96bdc7ea2a2e6b52a4fb8897a9682df41388b2b52f4a90a94b6b6a736612d7)
(b 112
(k 0x88a367eb5c1fb1d8aa3695d4d8351d390d79fa9688a8a7da56969a29cc8d070d1baa7e96a36f7)
(k 0xada464fa5c7ba0e8895341cde9587ba7d531bea21faf7444b78dad44fe461af0959956838975bb3c0fd42ad4d52ad3e3790e3f884aa67ea7d231bdae59843cb4970569cc9b5aa5a44a7cd92adeec7)))
(b 159
(b 123
(b 106
(k 0x256b75faf4512ac19d564c95337a0e9596eb327c20c854f820adcde6ba5c32ac67e8e20ce6fa8a1222efd41d2b475014265ac9)
(k 0x8ba54ad55afc339328daf683aec4850a4ea0e9c9fa56adc24d76ac92e8290749c977ea36bd))
(b 119
(k 0x48ded0127d294fc549625e96e870b55d9666c9227e9565e92ad7091a7d5b9f91e33a2e282bf48e1a970ab8696a919ca5f93e4b89dafe532b)
(b 111
(k 0x4dc5e8ca0ce919d8809b4b7356b6872d4425526aa824897ad709fdcd37329222785ebbc4f244cf1b07291a767789919d0e16e2ee650fddf3f23c4f2fe3697)
(k 0x17c87033aacfa4b9120b244a02d5569b29f2cc3f5228d90ebd2dc05956cadaa5b90e0e29f20c86cac8f4ec4191f1b4b966bf))))
(b 131
(b 183
(k 0x9d31ccf474d53442cd3227f0925592809ea7d9aab50b8c267e8aa96ad9da80a5a7d9aabb111424fdb1a6e565eaa0922bd)
(b 111
(k 0x3d5290d125c24d53ed370bd7e9a284a8e9da531b)
(k 0x29e2284858e12889fa90a3d5368ad43f5094f94ec7146344346eb1b3d51e3788dc44d5364df33cfda9af458da28689524efd4a6a60e28f22495404d937c2d6028aa7e82c7676c9)))
(b 123
(b 187
(k 0x9732482902498c94b8dab703aa0e0a4093249af4b304bc749e479564c9752dc99254535fa4ac751164966b5)
(k 0x1115ac155324c5e926bb0b5a9af67290a96a2e1771749c8c8496a9c896bf541828ab2f44f54184992b54163b07))
(b 119
(k 0x16eed20afd153a5ad696c74d942429d3b25d2d8e85152b11505393d46aca5db2323a4fa2e6f966a296e6c8952dcb33661a17f753b5073ec7dc8d05546532b)
(k 0x23b41829dabd2cccf42423b41246968291d2f4835394d12e2ea97354bd76a6e3693782c4424b834b93925d2625f734dd2982bf44b8f52a55d4b60a33c2636bb))))))
(b 91
(b 159
(b 95
(b 113
(k 0x9574a828293a53264b70b7a2a8296c5c20c95ad96e7ea3a6ca773f20a4a96e23a4e906b556ce32b)
(k 0x3bc5596a77877c6dd2c7414b343cb3839e36731ac832b6749c56ab19b64292664b4446d6b56c919f93f779268ba4624da2bb))
(b 105
(k 0x17aad19c244e2a2a525bd6c2b50e86cace706539d2b43b4474873a7e95af55a3072739d2b68a1a3f05add44b62e994747eab691b9da26aa7ed7)
(b 90
(k 0x5061b51405294452139c86a22a0a529d1a25da7eb49fa5fa528dc9424ed15a93a6795258a8a56ba4102b56895a9f9da2fe36bd)
(k 0x48b1c09e835fa3a868939c5a2b52249b04f9290646c27b45615ea0ab71925f9a216368ad4bb4fc5bafd2b82929474fd2b5d22731b1d4ad3551d33d7aa9))))
(b 131
(b 183
(k 0x7aa55924f963689aab51636893eb705bbd4d167acc2ce5a4887d2dc95505eabd)
(b 119
(k 0x4752945d4b16bb1aeed127c43d3e94845cde732ada33b)
(k 0x3448d9a2bd2c4d53f42de1288a3a9f039a54b547847656b53f54b424bd689376308e9bd66639561671d424fd5e8bd1fa4f9b223a814aad4a908bd345b37adda343)))
(b 147
(k 0x11d049ade86d14ac9f13eadb1c4756a7e92a8da72bd)
(b 123
(k 0x176a927c9305b23d17b1927232cc5e91e9184757a812227ea3abf41499246932aec61032f3f45b2151d4b505648935983f63669324ad2ccb724d3f2b)
(k 0x21cbf4a54b2145f93f0924c9490a4f926ef3644084ac451733d3976a1e2468bd150d27d4d444fd4743397e4f9d282a472995b24b3)))))
(b 97
(b 131
(b 105
(k 0x424bda19bc8692a949fac927cbb143648956784f5eab723)
(k 0xcf3251d29cb72f48ea125b98e1fd594e4fd46c425eb235e8bd4ed928118e1fd4313d0f11d7ac8d7a2373749d7613b7ac75113f52948d92950c74a9ce7ea12918c946d095d96e9f))
(k 0x42506bd4741da9f77a0a83aec874ec4394e254768cf3b27c8739646c920e37aa25996e9690a63926e7))
(b 147
(k 0xb727cb324c9129cab13b6496635cd14acd51bcf74f9f649ad493892ad4ab5452d4f92559b1c2acd729d029592a7b926126ad474f534566bd)
(b 131
(k 0x9498d76a929c9d09da54ab3459249936539767dad43f55658d4e7b9761531d324bb2ae76bd)
(b 123
(k 0x2a44f5fcac9f3dcb32ec0bf24ec640b7e565d966bd025656bf426c64ed094fa4e029a7ea633a56f748d66b5)
(b 159
(k 0x56bf5771529497f3b4dc105bab06b3a7a90ad46d95a122133b4acfd254992248363a7c8f)
(k 0xb305ec76f616b09254b731c7e9be84af6c64753e23b0f59a9c3b6464f966b188ec45159da1e82897a3c8719d2727c87a3a889366f90e94ac64fd4cb18764f967230bf94a2291a0287cee56c9))))))))
(b 187
(b 91
(b 119
(b 186
(k 0x4354b4fc53e4276b1686c8cba8d10e668d2d575449b48ec6afc5d1516e9192afb)
(b 123
(k 0x12d45c5dfa8aad4bd41489022d0a728ef2d8ba0ab7365110acc5d115ba3a4b52343dfa6c9ee812b41598badcad6fa0aed)
(k 0x25f634edbe56c3c9d876ab45265afd16ea6b548b4f505a2c5cd94551147448d8b545be9e9ca93a2a45cb7459f70d)))
(b 159
(b 166
(k 0x514ad2d4cf13f6aafd2d2dc3f57a5ba5ad10e2629fa5696e68a7cdb0b56899e2a58a5f95f5ba7b1b)
(b 126
(k 0x2fd4559a4e16f4522d3f1710152dba2932194b1693c44445565e9525899e53c7d6296e1171762d7f1b)
(k 0x236fd3a4cf31446e8e8bafc446728d91146c993a517474498bab75f8b7544d9a9f1b6899eb509559a521168786a8a5696edf29e9398a5496229aab63816e8b96b452911d5a9fb1b8ba42e5)))
(b 123
(b 183
(k 0x4554e5fc44fd1aeb34a4e527cad11536ec696858cfb114093eb525a15996e35ae9ca424988172916949491fe96b7)
(b 95
(k 0x11772d653d4a505c69bab7454e9214b30d74090a1fa82a3a6b90c8ea14773a4ef8d9b6b5)
(k 0xdf2dd411052fcab2b6c6236850e942a22828632052722dae4a4fd3bd8d6a8f037ec65f5484090a9549cd90814a9dd051fd6a5684a62f634147f5bd0cb3)))
(b 131
(k 0x2ad7a86a525891659a3c3558a5aa1e589665ba7c53d456297a59a1a4585bb153f23)
(k 0x51d1545d0d37c22b1b434fb5fa3c7f1166798a09545a9f295f96e5e95a59c8c1fb1b6296a093454b2b5314771c4b73957e2367d09ec6d6abf48cad6a9629f)))))
(b 119
(b 161
(k 0x16b152830d14d6aa0e6ca2a74a0a5ba1b29)
(k 0x839aa9ead4e54550509f8b9ca8297e83a1a103173b6522d4e53dc9d414b768a2aab0ed4fe2286b5c1ab4548a3a9090688a468aa0e22e814dd239483965a40c5ced445a22d4ed4b61adf))
(b 123
(k 0x8ea750537cb335c919be839eebd08f8e93e869325e9ae20f0535d668d821aacf713d230fd8d9ae9f1fdceb5)
(b 131
(k 0x3f52358b1cb323cab0fd8da3a55966bd)
(k 0x28a5eb7d1d031e37755251d2a5aa5bbdcb333c48daa6f9f6559ee598df1fca73ed1b638fb3dc1f6853dd6a8f17d7e08e419aab52368895a1a5116a9b244b1cb724d3ee7)))))
(b 97
(b 199
(b 131
(b 183
(b 95
(k 0xa98492e7e92ac52d48496e7e92a44aecb30955d96a58b2431cbb3e8de8e9664a91d5a96ed5)
(k 0x4f2d43aa92939fa9caf4c9106a496e3c8ea1ab293397aa90a7a36bd3244e5d86b2526712e4e236b72d48aa367eaf49e950cf86a5a5d92a5e884aed0d2f67eb3))
(b 177
(k 0x23d5f2ecb7137204de5aa365b9773b033ca593271095b91e7e9372253d46d215d9dc5a9fa679765e886c744752a5bbd50f37acc1fac95a912212b55d87d3f58a154c55b8a93249531c892ddaa9f)
(k 0x5ec555f39c16ab76798e6297b090a59bd8e5ebf44c502379be354b537e3a5b856d8e9f254b32a6bd2ddfb0f)))
(b 147
(k 0x11527a72bd31c770a9729aa8ab14b3)
(k 0x3b46f949dd3b4dc3644f3399e255564c8de499092b4952dcef1bcfd225370a93ea3a5a9ded54f91d3f48ea12099adca5058b97c84bbd153bc6cb327625d1d43d153b64682966c9)))
(b 131
(b 183
(b 211
(k 0x639bd272ed1b43437a2a86a368b09cbd57a739064498a5ba1a2f4bb314b784820ccea92ec892dd016a93c3563662a226c8e24a96a7396e869929f)
(k 0x19ea92ec9f1aa10a54a7d8a4a88daa49568d761530939c712d4a7176956383aa6311424b54557a4f1766a9ce58a12152d5224b511b5aa54d92058e6793d4c5094557a67))
(k 0x19f1d424324bdb1854662bb4248115b4ab242ecde40a126498a5ba7e7672c5c23a4fb56c6739b25ba121835ec454d224d90b1d6daa3bc5c566b7094ed771b))
(b 147
(k 0xc909f62992838eee524cbd00dec9b1c8d8a49b54df)
(k 0x3bcf42473d8ea2a4260a5ea724f29c90a0a1564fb15aa8499c3f6726a88aa7c7762911424fd82d6c9d94e76ab6c943c649fa4fa125b98e3b882c6d3b5dc1cdf))))
k0))),
(b 146
(b 100
(b 151
(k 0x649d296bf51326e839e6859ee3dcdb1d4f38991382c74fb2369ea3e8e862a3b1b4547b9b91d899f62360b09)
(b 95
(k 0x4dd0543d2b39d1336d07109329de799fa83a368aa2250a0a6dc7c195ee94aa2499b68da130b)
(b 179
(k 0x21eaa97bf4fb4151320f153e41b526469630920e7ba4285a3a4dd1f84a2653896bf4c526d1129df6670fb369fa7b89ba4ca744e1275)
(k 0x42d0709bc44b689a3ef70f741efe89bec73a26445137b94225a8ebde12455073e5134244b626839ce8789ba4e12f7107bfa26fb949d505))))
(b 108
(b 82
(k 0x29c46d1d84a0e7da2682bacf90a73d9ced1)
(b 64
(k 0x3d56293849f51d26c8e9ea95444d1)
(b 73
(k 0x26f1146ceb3ec1f47b7b926878f262c2446e12f91ea849b688c4c4693e6d8aa2e8cb05)
(k 0x27c18a9f3c8f6439324a83ebd44f414eb51d0c8b0f5414fa27c990a76893231154fe248651f48d0b12651a329aa8892a3d45887a9c9f424f71a24f9ea93254f31f))))
(b 104
(b 148
(k 0x4a62688bdc07d90d550f3dd137a9d682c2c7d9ee82a2250a271b)
(b 92
(k 0x2fbdcfb41d0b3f41edeef91427aa1f150e63e87a4991b3d46724d8e7587729d0b09)
(k 0x22a7a9f21f285494a18483ec2495444e71b4759e9a46384a5ee9f142eb52612369f218a7593747def0941cf92169a88a0a4540fa9f73a6675a363ac25111b67a79)))
(b 96
(b 180
(k 0x234598e655124839ea599b42279d39a3eaa9e6754146a89285)
(k 0x10908ab9deaa6a227d9aa63833c7c754dd438490a7921692a22a68899d54d5b47aa3e42c951b4de12994141d4f7415ea878f7889d68d98ee9))
(b 99
(b 92
(k 0xfe339263d06ac74ce43cf31f0d2498ee6a9cc7e9f284b1c41dfa899de859f6759a21332fc94eb44e1285)
(k 0x1ed591fa8ea0e7aa1e96ca446e3a7ea0e88a3cd1092c6d1f4adfa85a262131b7c9093f51182862c25113d48da0e7ac750534823e36fd3e43ad8b09344f5414f211b94bf50f3e48dc15d28d))
(k 0x4f1e5263891e3994623ef73e50f286269267bbd50701f90f1f7b8de79926d14c98eb3))))))
(b 96
(b 90
(b 161
(k 0x54c542bf13889fe7697f293ace90bf8b98a769327bbd43c8899eeef4457e3383aafc9321c6794962097071cc8744ceb3deb30d)
(k 0x4351d3d4e928c9f07ad663e859d61ef0d474f589886aa4b12646f909b41ee8eafcea3395290a4a4fa2ad511d7a8ff86a7a58952799eee7))
(b 82
(b 168
(k 0x43aa47939c6d22420efb86912b1087548792a4ea5198e92912112fb58ca407586bed7e0f2a74c8a22747521d52448512256369)
(k 0x23b073ec893bc3ed528e8da589130539c2c62677a1673853bbcf72c48f22df70d))
(b 74
(b 186
(k 0x4cacc83071cc4f224873a47f2743ecce888628aa1a4eac424d4e4d8fe41cff42cf54ecc539c9e22b0b4453d43442e7688c24f7399e47ba1242d1d839ce62a3ea9)
(k 0x2a50b3d4e73dce93b444e0e7f90f0d3541e5666aa0e549db11))
(b 186
(b 66
(k 0x1763a539ea4c9cf1f0b6975554f5254690e4c8f286c1c548220e97ac2cc54497ec7)
(k 0x225630b274c529d1d39d0941c848b6c5509448b234a3e4267a76a22222a774851a24b38ea348e912748f24f8a696622d50f58a8b6ac612888a6c2d1174a7ac7))
(k 0x1ff114549f46ceb31c44d4e82a16f53b485a76749fe73a2a8e885c550d4760e4551d3d50d41454a0b1377994d5)))))
(b 126
(b 100
(b 95
(k 0x212f74141ac4d2251afd1a4276122731f42e0a759f23e51d515617e9941e5fa7c84b1e60a85)
(b 151
(k 0x2529d47487096bed0a2ea3a32c149912d5390e8e9323da1282a0efd)
(k 0x51e0f2d47d0b1f25d1377ba3e931ee95a26fb0d60d26b19c63478ae3b9324d8828cefd2152b439091129cbf4ef44412afb424654791f7b99d0b49c6c1ede6329267d90a21c8f90e8da154924e0ae3)))
(b 108
(k 0x24a53a15093e51109e439fa3793249a8c610429263a10b2926612928b4a0e8ea5a858292508d929131d7e9eeeb0a32aa3e9c8aac14f942473328328f23f235fa9f)
(b 99
(b 90
(k 0x98898c751f83a6eed3a5134550f2520eae34ed298e98a90a2aff11b8e84fc6e2e7f9ce535113a4891e652f9)
(b 92
(k 0x1e53aed111838f20f2ed849d422f072530976a4a8511d2e98e3c841e528bc944962e948f32d42926fd)
(b 86
(k 0x37c6d078b9cef93acff42c514f23290b094444b6124acfb47c49a2e33a3f1b7ca1e8589ea14894c4594b4c783896a151b3adff29042c6e4a8887f4486230887954617483ac3cc5214f2fd)
(k 0x4fbe4931d4308f232a727f8412250a14983924429fe7c9e4ea9d))))
(k 0x2741e53a3dd3263a3a7f9d4550ff7692682b8ca3))))
(b 121
(b 104
(b 82
(k 0x1eee717c514a444c89719ee4ce1a36a5b0512d9493244a5efd2267ba0e3dcce12c8b29cfb21dd64cc892653f09)
(k 0x2f9124e9327b90e7d1748b18a438be3ba1e7ba34931078d9d67b9d2fd1b43b916448f64e8894f90e7518a95a1e4f84fa1e7d899d68381f9cd0d4dc7b21a89a7a46a4c1ecce39a7dee95))
(b 108
(b 90
(k 0x44e3a7bbd5113ace309d3d9ce7d9ef0d)
(k 0xfea728c8724c1eed147d1b38d1341ceb328434ca229ec8d1d68da0e8724e529d068c25074392673884a1cef4c8849e50753875c252944d0704b3d8be89c154685))
(b 105
(k 0x3f869ece33d4148f2751fa949ea8d21c1d6268389a2a9fa434733f4797b90e99)
(k 0x4b2749524c234f24c90a8493ae721a428ea4a884bacf519d053451a5f0ca13e689de7598d1a7187a3a926398314e66f4a9094150a89))))
(b 151
(b 66
(b 99
(k 0x64c1e52ed44d151455660e9ca16a4a5b0508583a9e63a3efd07b83816d7f073fd92478bf1d10a20a85524f24698f09)
(k 0x3584b50b0543483a927ba771d43a741ee1a953f4425ee768738298a7ea7c838d6848476b24b3d8d24c882c4d0d31d1542cfd1078e90a82c253ea9))
(b 86
(b 162
(k 0x13c7b264213054796eb13a51527ca310963a2a04689324fb155439ee5a8faa462a12828494f6854165a8f9d202aa265f294263aa7)
(b 168
(k 0x47454962988794c5255383ca9ca927ca33149d2c6b2851f42156e969da236ed2c56d4b54e0792aa9c590a7af8d65198ea91a4b762853a163b29)
(k 0x2bf3d4d53942c14f52544292b0b12d549eaf722685a0e42cb726c9f28c42a9e0a8aca41ed461ed0a8a8ea454a73d52b1d)))
(b 76
(b 162
(k 0x10aa726c9f28c99254f716253a0a83a3e4cbec2c58a478ee5196e4ca0b09)
(b 186
(k 0x21af73fd07064d160e86853c5d1f7dbb414efb3247b4e8aa20f5f1632d2253b42c1515216538fa6296e2a815e76b702ab147d0726483a5a208ae4ca9d0a7a98e0a962932a72c48f3dceb09)
(k 0x9d1ac25391545653942d41868c4a4aa2a829cb8c2a62e9aa4a85a1b594b60a12d82aa4a32dc7b026d4666a726458d3a4cd040f6a326d6e4fa1641c69054b12054f5984a141db17869ee92a2a95)))
(k 0x36a8c9942a924f9fa0ff94c74851ecfd3152ab70b74291e44a1636932a49ea8a9fa3a92ab1084bb53a6387e9ff1d3b4fb4aa0a09d84ca4fb4950d44c21a4958a3a44c150aa7))))
(b 86
(b 161
(b 186
(k 0x3caa49b22c2772547dee8298af5214265ee4990a6283fdda959e4e944d4e42cf7324e944d527509547a0e899ee11b4aa3c5f5493a859361932b47d4e67)
(k 0xc53b485425052dcf70a78492a88a0b59047cae5a5b88f4147317d524d90753bf423ef77eab276a0af5))
(b 171
(b 186
(b 168
(k 0x82cecb13147f9da1472d2a60b7943d0747476a0a33946629fe87)
(k 0x74a9c873b41eb6d44a4a8ea0e9e8b328dd2888ff3f513445521ea8947482ba53d3b4ab8913a4f9d2339467aa0427b053dd0744c6c21ea7314797aa5688a0f31))
(b 158
(k 0x7e92a4cdb4ed4e45252ab729289a629cd344ac744a9fae9)
(k 0xa712c9b1cca310544a227e842c14a784a2b1b2cc4869a83a2645e0a7e84f9d4b72c4a33f61210932d24fd59b74255523d93e15931926891ed4e7e9360fd269e48741d1d3b566d1)))
(b 162
(k 0x68aa4a311224ca941da27baccb13249f03cac6362c5525b9a309)
(b 82
(k 0xf71744c2a49aac91b5b9630905d54c7405f33a7552539095b8d22cca4c9)
(k 0x1fea72cc13d3a7793e8e89cc5cef3445d47552651d2aa94e8e96e3151d2de864251d2cc652ddfe16f1d8f819d4e3f266c516c7b1ac17cce25a3f24d122da72999955329)))))
(b 186
(b 99
(k 0x26685a368290589a3e0ff42d160ee3107958afc16266721a1928541e568fa9e4998a899d4f5)
(k 0x38c951ec93075499da83acc10e7d4e91610b053dcc547926b118a82a561f4931dcb31ec9b11b82a3dc67b88f194fd31447a54db338316669326ceaa9))
(k 0x2a676e3829364c9da7c9623a884d04a91f4f71622b883d1dce7b85f4cd661a850933dc7b1d5521eaed434c553a54b313346e128b90583a562a4b139d07479ea5984996e59d3c1d55258d15eefd))))))))⟩⟩,
⟨⟨(b 151
(b 168
(b 179
(b 180
(k 0x11532cb508d5f9965ad9c2ce8d5da5d252f44f652729faa904fd827732a0e519b30d)
(k 0x21ab508fa7a0a5aac651cbc1957e8a9828698ee308f4b9718697a65a0e5194763d048cae28397a6384953286dc4a92f69e518cb2f4c72c68afd11a1b846a3ca92057e449b231d96c5))
(b 183
(k 0x54a3cc73cc265765aa62d13148e8bea78ed458d62182d916bb2fd1e0d4692fcb5275e60351cd2ced2358a97)
(b 175
(k 0x2631d504c52ce4a51d52e9e4754b9faae62a5d2f131508a163976869524798ac1)
(b 167
(k 0x56541474bbb573f19b98cbc3b8caa0d1c4c9528e9beb58e686858e83314f5375265e153194845296b314a68ed1050cc4e38ca529084c4eaa1194b54a549234a98ea4b4b)
(k 0x306b29887e25d8aab931035b251d2fed63b98a9721c465425491ec179ccc62cbcd1)))))
(b 162
(b 179
(b 132
(k 0x3c88a44a940eea5a591246a5e4990ebb23a1948d54a8a9296aaaaf4cb)
(b 87
(k 0xbb32cb121a4c95a4688d4552b54962fb086b04ca195529890aa512732ace6297e9706346822e92654ae4e24ead2346d1e46954aaabd)
(b 186
(k 0x13152d270ca9798a95a5c1de0eb3a9e54a629591293beca3)
(b 204
(k 0x56aec59254652d43895a5492a31477454b29708d6396262952890654ba2a5a98e5191abd)
(k 0x1d244d051d5644c94a5e9126508d438e64492e1124bcad153b97a93879bed15194bd49c1de8297359475f)))))
(b 187
(b 91
(k 0x2369a6c9a24797a3b959649be22cdf57e4f1914d57e4e91a8a7da5f1504db264e5f98a47c345e9e664ace3ba5ea5a471d)
(k 0xc74bcc50eea52fc479528ab063b84ac359663a46fb344b522a12a8d224df26c49d1e4d99552bd10da9ad626dbe94b060c76f94485194b53b8952353103bad63a85435a2c9))
(b 167
(k 0x14b514d94c4d15044bce67dabf25262329531d25f15)
(b 183
(k 0x23c18c6b2d54a5e9e6d1314fb10d62a4e8ea2a46a5ca3)
(k 0x3255952d2e43983191831528297aa692a2afb344548850d1b1aae6caa6325898e1fc6b21d5b19cc78a85a9f75b2948f08b64b44bb052b6ee2ab9b2649634b8688b4ccb3a1a33a3a92d2d2f27)))))
(b 180
(b 167
(b 187
(k 0x10a892d50d1cc26c8b688652d531234f33bb24bf)
(b 203
(k 0x6f952aa97f194c43294212ac92ed6b0d)
(k 0x282afa242a63bad54a44a5ea125457d925281cd6ac922c5f2253d1be7e24341564f3525194c4894f68e14b0d57d154b65e5eb44456beaaa8ea0a429e97b1b)))
(b 166
(k 0x5ecaf98297ace9fc4cf30a15295a5fa526297b1b32c3a52e45a2a5f9b66f9972b)
(k 0x4f5599fc8d2f4b8c11cd4b43467062d3ed6978997af50bf4b86f25e266fa5e939a2032d65da979184b97ebd958c93052b345232f56b01)))
(b 144
(b 167
(k 0x4e5454952152465a9660a375912b86a42454a94868ab19121972b52cc14162729)
(b 166
(k 0x12f134642d2fb52636054b04ea42ba4df32e272913f869f6514db8da2a4b99295832c6d966f9a32f)
(k 0x26371afc6c256532b56d238a8accbd2b51d411d465294a113155d592fe5689ca61afb1159788b4d5411bc978997e6f92b53d5b564873464701)))
(k 0xa9c342b66a4ba03134649513164a2619694c35014151528d6b97a9707050a5e1a12f4ba6a6cb7c8780a5265a568dc8cfb)))))
(b 167
(b 141
(b 187
(b 123
(k 0x11d4bc1d5fa4aaf42144f458ad22477254e62d8ce98a8ec9484a5)
(b 144
(k 0x1630d214750514291aa28ce56a268ea46c908d339163ba26a2b1c7ea5ea29237d96290a3abf)
(k 0x8a8e6889fa33ab51d085b797e569523998e28eb30c98ea2653d7cfb33ca44a54e658afafd6f51e3a9188f2de45ace7748c4329e5f0d)))
(k 0x1592531d4c521089515f2565c64f9dd154150d1f212f7c92ac99486b1ce120b67525485294bd1ccb58eb448e894a14e34c49cc354b31d4f13))
(b 111
(b 82
(k 0x11d30513364bf3f4509c66c9fa6b0da94a3a2f9fa6ca2ca7)
(k 0x4150908b5a8ce46a5223b154a522ad84ab44912b4d93f47eca47b310915a95a2228e90c6d4c94e4c4a74754a44ce34752b0d075194953f4ce0866b688651fc6b608752fc6359c8b4dd4ea9))
(b 161
(k 0x2524ad0cad0ea948add661a488a78995b114bc2b2718694b46e869795a79c252b0ce9595a988eafd24a46891ca4a195894d0d0d56ca710d97a472bac8afca626e3)
(b 106
(b 191
(k 0x1dcfd59cacc145d5348d0932c9521a59a9c2d8e659a12358de82a1aa190ad1)
(k 0x212d129c2571d79a86b3a5e4ae525383455b1d29ccb4a51782dbcfd1fa8294a8696689a475b084cc4c14ade69b9f2a298e8d8a1ace5286886a3b11214cb3f60b47))
(k 0x4749544d09465290e354a5a5152d7e895afcd13055550e3a11388afca732c65c754305)))))
(b 175
(b 111
(b 91
(b 179
(k 0x18b113d4fb3e5354bc2bef946c74458ce9f98b0923af3)
(b 67
(k 0x56cea570c62beb090d353a8915f90a7493258dec94a3a7a9f74b)
(b 235
(k 0x1ead94e501434f3414c50b25698aa5c24950718288f4fd5a629e6a5c441eaa78ba127cca4416f6629e6e3)
(k 0x5b2bad71738ec662e9c056c168b4125509212f531456c958bca4b39e6e3d3820341416c29aa3aad3a49503aa2e0b0d18b2908b47b8c9fa5ef517dec3d5674e62e62b7b4b))))
(b 179
(k 0x29cf522d0d3cc23df69c8a923e0b1108b23e0b090f5a98ce53a7e86a12234858291654de71d)
(k 0x47511222fb38cdf4241431d7a8ce3d61288952284a5264958680dd1ea5254a12648b71b041298bac5ea56a025284abec9322e1a849053ec8922d520f544a4d0aa7)))
(b 115
(k 0x8ea0286a85093cce53e411e658484756b0d2a488a3a94952e94544fe1a6f29d43050a7629054449960dc69593506795ace45a0b294442d8de45b8e2efb)
(b 91
(k 0xe28eab52f26c954acc522a8b9be82a5e15b01415c662dac3cd5a4da2e318d69498b231299598a84a2e315177d8e3829ea2be84a525b45ccea7)
(k 0xf537c45df61f2712b4e3414676fa672b2b67290d82a1219d0d215090ca56c15be2c66737d2b48c85025a155b45a62568ce37c5df6a7))))
(b 179
(b 111
(b 157
(k 0x2824a9c682a32fb14a7cc74d91197d94a7296a0b68722d5206b8ad9cfb60d3d58c1d67a7dc8d2f1122a529524a91298aeaac90a728bbcc4972a54f2a6a79326b7d9b2fd)
(b 162
(b 193
(k 0x890c53582a4d6db47a6243a941ae2a2791698af44c9524696309)
(k 0xd6bd22d2f0a7454998c9d223aa52c49586a4b67093688f24492e59cd144468d4cd91f8ee1d50929cd962894aef4b54cbd06b4bc249533868a945b12a6722c8504f458ca7548c1950a8aab51f4f))
(b 166
(k 0x50d3e1a7ca5a74c45434a41633d2a69e60a87090bd56a1253a2a5281d52ea16d9d31d0b1479224291a1651d5295a0ea9721c8b23ca521552e3)
(k 0x8ec35371525693d4de3a8684a5b34f888b52b4db4bca731612f922e12b174584258b6719c8f51d535dd23a18d619c2cace4586b47c445387e47c269efb))))
(b 115
(b 161
(b 87
(k 0x152e33f4953951121225667224757e94e8d052a2e1aaaa2a4c9299895274a86a1)
(k 0x8b8bcac4a4ce8ba126297c315fa848b1254b58b871c5d4277046b16ce56d672252b2d9364584597c9896c673e62ea7))
(k 0x1a25ebf509032a8ec1ab6a57e9e6e5224e33d52928425a8ea35fa2948d2a6127192f2d4a7214a93a54305))
(k 0x143090568cafd4f48d2552ebd042cadfa5e8e6a1a1a7a917849f27984f63a88c14f936495038a648129c4b4ee7523656fd111829fa4abcd2eb5)))
(b 183
(b 123
(b 157
(k 0x4aa5cc988a428ea7a8cb95014242ec9e23b11424e33f52f15)
(b 187
(k 0x324b65eb7c8ba22b512f0108ba5dcafd)
(k 0xa5c5c8f1478bc25151126496a09554b7ca12d53180955454e57e88eb7d294548d284e52d6133706b3f61a888df3d44bab2a5bf67e4243a9fa84aed4b4cd1f4f)))
(k 0x1175ad4f4248ba9ea750cf33ec10adf2d4ae459e6438245171738df680cac0d6f9a798a2b50143529252fd39494bec9f959ea36489314e51ca8a8c662cfb454d6ad27de697))
(b 187
(b 123
(b 157
(k 0x64b9471234a12cd83254e33f48ea2a74a6a15ae57e9c697)
(k 0x97454324975a8cb116c9214936fbe40c945ccd6a22ce50868a8ee64e521167799ad52e0e2431dc9b12a3b936c924dbefd14a64a665e966a18b63f459cea4fad4e33252f05))
(b 161
(k 0x86acc25e1a7eca415b2938e2aa09fa2b5291c49b0b2598ee4dbf42c5fa9586b7c0f2a72d4c62d497219e612a3cc348d25c911948913142b8d1717)
(k 0x2d6227ec5414e3372838a2c775a88b26ca718cb54bc5c86a0a1f8ae4d90d3e49b3b90e4a95a4b8cedf)))
(k 0x4c4c1404a9214973b54302da3493a19164294f05))))))),
(b 131
(b 108
(b 95
(k 0x4a4fa6f93a72a8c733544a8fa2527d25646729326aa5c48cf64dc97204f323a7b9326a9cd1f649ceb5)
(b 137
(k 0x4459e3ea82949bea307d43d664a89facd0967a524d98a97)
(b 158
(k 0x12f171295194d425296697a9917a09740c25294759e3c91a42a9c9d064d34972f62e668b4a52a0c9492d361233d3f19e812563a5dad410d409bd4649833c5e8145c7d4b9f64e90b23)
(k 0x334a706f40932a32348526c2b33f40a5ca925aa8a3aa6a7288896a8c97948c4a8c49b34971234bb24bb5a842a9cb326c31502a32ec970d))))
(b 90
(b 186
(b 111
(k 0x933ec895452d3951d2a4a59171b)
(k 0x204a34748b0734ca9696a3a9ba3e91b3450f125494d57c995887dd34972052d2a452eeaa6c756ac90979195653962c512e12134cf5513a4f5069a8a374d3656a969372049746d5f26d56c7))
(b 180
(k 0x25c5199a489524bacd3746c4fd23519168da2a6faec2f26f47c974881be76a8a2aa36e93d545157a94d45636bd23e3999aa6a2247e6e5e976549116e8a8af6364b9255d54d39589485eab5)
(b 174
(k 0xb58f8bb1649963a7c2f52e1d33d4fc996385069b534ee3edd3eca917daf9d28f867d755f5a69b1b)
(k 0xbd13f233751b594b35654d242aca5a8da6e459d291896ad549a68a9cb4755853737682f712d4fa4aa4aa2a29454de9ab29bb17090a44f55e89199a9f5a952d9))))
(b 126
(b 106
(k 0x8ea9cb32ec45ebe91a9273d1445d1d2454e3e9764d95654cdc0b2e9244ee8ea5a12697548748b34540ca43b98e558ce5e9771b0a3599365db748e8ee0ce39d7d234251128d8e5d8e29f)
(k 0x244b31292459273ac4852ec4a4e929d1d3751b4558a5989f0ce8b48c7f5daa413ebb2a51b7281d5ceb1204b0aa48594b1c102971d47329e920eaa72cd9ebd))
(b 132
(b 106
(k 0x731ed3e4ba9ca31c4ab0e75393ecd4744a51686a6e8d8a2cfd1b4faecbd)
(k 0x40ca4652744f894ba5235251554b1499027e92659fa3694aec1527521448e729f2457646c8524556c73341ea819c8a329c12eb34094e5da3654ce4eabd))
(b 168
(b 106
(k 0x869f499474592a56526c5461a1a5ea94a3696a4a8883a93e694b4792a4fa2a3371f5291ce869ea94d152d2ca9c12e8a8ea5a13773a9e3611da8d35417a89fd6541141a2d44814b61a71)
(k 0x652ad9e5d94666a6485314891416399e6698a12f1b3348527d4eb127eb288da24c931ccf5393f62aa446d1d3a92d474a92659ebd))
(b 174
(k 0x973aaf43ab1c9f4349ea3e4f92e8e95b46cfb2061ab50a76793a6297609f629955228ccf264ab204314caa9638dd1d4812a57a0dda094e4fc7c504a7348b238b1c3894e5993e5d99f0d2a56a7d)
(k 0x27253952519d49d5e9ca39cc92ec852ac9d0a74eb144c9763f9024598a54b1e5289)))))))
(b 111
(b 180
(b 91
(b 179
(k 0x14d4bc4a9b649d7c5465ea5a869ebbc236526a99e368ea4895222a594a932bf)
(k 0xb52449f0a0a557edd0a596c776e8afb25631d2a6d2e532d0694a8ea5e9524555a4c8b5545154f5053dcc51dd3e72b6c0c2ad4f9154fd5f2fd23bd8ad2d48b594df4f69693))
(b 179
(k 0x5a93e8692acd3cd43214a719c5aa1a368b53b916538994f4ef4dd0aa32f422a8d1dd464c94e0966529d29454774597ea9)
(b 99
(k 0x2a29513b5193e0eabd2d4ad2349f45c7c771514a922569326dc341ed6a5693e8517e569ca94aa211a7f1d48b4dc4dcff3f258569fdb6a9)
(k 0x11f22c912cc8527e6daa43a5526684abd4672456a5f9be6d9dc252a94dcfe4b54b48d466685692a693dcc513e8513fafa6e6da2a9197ea93384ca141d57918e5aa927ccd36cef3b))))
(b 159
(b 91
(k 0xc527e5a18a9f49a769fc8c376c69489f94cb71c53e6cafc4b53eadbbc5f8f6339b6b3a7e1b6ef2fdbb4b0d59f91e6e9b25b89ca976757dde7998b1b)
(k 0x1674dd2a7f04fc7e7eafa6e434ef2a4d54fe96673342fd6a5496e778669bc7f19cdb4fcdda593e7716a7986acdd4b0678fa6eadbbcb74597f1b))
(b 166
(k 0x27d6b09355112dc424ef4a48545a9c2dd16a190b1b0a788853ab6524f8ae8d8a74dd2914f1b84aa413f0937d114a52d15cfb36c2232f9fc6cbe282b71d4a92457e5052d36c9327dde97)
(b 194
(k 0x14d0f59eb066fadcb34ec429bed91326c95a5ba465ec7727c4c9124f96a56c6ca977ca486a523bd4b8d9b61325b9dd1f1292fa5e919de974998b11)
(k 0x4571aa91eab49aa7da1488b3c29daa77a36a091b4ed5b13e8dcf56588a540dea75192d5499a4f8a38d91b2347b27c9313e919ea4ad8d2f29)))))
(b 119
(b 91
(b 186
(k 0x25ab70d55a96e56c151757c52c373bd6a559d20951fd9d175fa2a56c75231234b52a4496e56886a55172b4b7a5bdc8eac6067c3c85393a5022ddf656cac1bd5a1f6ef48c815496e244b71657ec5)
(b 158
(k 0x8ec249553517314fb36539)
(b 172
(k 0x1ee5692b1f13f3652a5ba1e9c95adf3942d67e72857e7e95a8a7256c75153ecc5)
(k 0x23a95314454d254a0a4fab4cf214fb4e44a91143d054b454b14856a9b29c81dd6ad50b540a0a3badcef3153e06937bdcfb4ac54c14854e55b45))))
(b 99
(b 121
(k 0x3bcee56d64cf4252d102678e63ba7e969231d0ad6a91277a225ba5305)
(b 73
(k 0x276b5395174a52d16d391094ecf55ae3e94c147743d2b08514594d453f3ed2d958ad4261e152ad2449d21529224b78284aafca92f423c95258ba4890a0ce691dd02b58eb7cc5)
(k 0xad025c7c6919d5a81254c52cc4354995847e6f093560a9184ed4b5a9571f13e94a1adf26e3a8b)))
(b 75
(k 0x94d0cb131cbf2dcab08b559ca8e9328a85fca52f3551d195bea9095869ea3a9224798e55b344a53b56e124a53b335110cd4b56c6f2ad2a1166f3356e7d88f11d39a7c8b1746f3ecab1d5aab5)
(b 67
(b 187
(k 0x246fb11d2f5165684abdd66df27c2a51e9d9eeab)
(k 0x4253916a6f9526a956f716a5592a6f9671d0ad829ee8e8d5274c72f4a91fcbf214ab22dbe629057d8a8c15394fc9516645a7ef710f3a6a29ca2a9fc763f3b))
(k 0x2a4df3363a47cab2a6df1becd879f627c23e7f5a99aad26ca32260a04ab1d667347c8b2f4b72a4ab7b81f6734aad4b71f6a909545aac66a7c1053fb7c9b48d024f95654ab65657)))))
(b 147
(b 117
(k 0x4aa9c0fa568df294e52f15037ab54e5582a4cf29164ad17e8ac6d2e12937b1ca94fb540932c652a725d2a3b99e5b956cd)
(b 180
(k 0x3d63eb5049a5e2a2f2b54e5378f9376faf52927c1be955a9aa568ce5391a5e8b6549561cb3f4351b09d8aca52ebf1264ba363d49346cdf5b91f599565347347ccf26e934553f48d6acd)
(b 159
(b 121
(k 0x2dc4792a569168dad4c710247accb121a5996e8da5cab)
(k 0x7292e5aa04356d29195296a9a9f23e4b916ab28a55af4cf2dc4a59716a948dedf46ce6798ee2d956141a2a55094fd1b2dc2cf29a2a36d53652ebf))
(b 187
(k 0xbf56c9f12917d7345a2a5faac5894e4597a568fe559665bb7c4be3686a825b9ca888ab27c810d9a893e3be36bf2cc9333e5256a5c0ef1b3549153a1a56956478569ccb14dd0d48c8f49966cd)
(k 0xb2cd2fcab2cc2526f46ccd5a9024e966d9224bd0e54f9265eab4539ca8f9be5693eb7)))))
(b 159
(b 91
(b 179
(k 0x1aa63aace5415292dc255625bb353f156c50ef2556a9fabe8e83a68b673cd3f4f4b70a6d46be9fcadaabf)
(b 186
(k 0x256cd2d42b67296b1d1d2dc4fb145170e2969123c13cb6b5a76a5b749f16ec54aeae13f412825bd15390915ad2ecebf)
(b 137
(k 0x2cc13649af50f598a5c44b74252d43d7edf33cc51262fa1e5593e6294b4852b23a95cfc52682a6ab28ecb57ed5)
(k 0x292b3475392dcc50c5559665b8b7254d95fa7c4b5111f5653657e6698a19ab32dcc5568b5254cd314ad2dce54fd144ad7e27eb55ae3e8ea7a2c4b76699e62a970d))))
(k 0x2ac47c7346c779d91695ad4c505995c47234d59da3623f3b22d1b55b1c5993246cdb58a460ee814b55b0ef3b8e72b11d28c6d6acd))
(k 0xb0a0aad4344ad055fca45fc5c869caa4c246f9526797a55867d4d1b4359b1d))))))⟩,
⟨(b 162
(b 179
(b 112
(k 0xff50d791d41d56a44d44c704d1d6a2ad98e46a2c8e8e64595a3696e53c7522cf350d2e3072d5145851a6529d3954c1423eee20cb2256ff3cd5b3451745a9f15)
(b 147
(k 0x1dcb2a19ae40ad4a1a8ec7224a9314b710d264b75a98a549620d2ad14394a6296a24a763b942c5124c8aa9bd6ab196ecd)
(b 168
(k 0x1ca895154d51cd12b4a9544c52dd052fc20b173bac6369160ca8b5b4225530551e6e18e7728e45952a71b4d9a7aec6391a11ac72c53ecd)
(k 0xad35cb1234ab2dc2dd3ea883ba2471344ad2ddca19b5f2a60aa39fe0ee40ad46bb1cff5440caa994aecf351cbfa5a5c265a2668a7ca48b2b4a945cd11178a9a26d365772f))))
(b 163
(b 176
(k 0x1372a4591bcc92cca397a49a5a5698a68992e7)
(b 186
(k 0x12d0b35a9524096f392c496a728399226f39a5ac673aeb1d48c96844dd5511d64e9ba0f09)
(k 0x12b4351d0d15e84cb456663c3d091ba87a3a1935186c9c2a2bf7392e5992f8897a8385665b63107bbcbd4b2629697a3aace1e39ca92ecb32dc68af63adf)))
(b 167
(k 0xad27c346ca87a2ebc925475ca5da5e968774be0a39d2d8aa8e0b568dd41de3ab19774b0592e90296b9e534304a5cec7344c972a5a3460a39e2a66cdc37d3fc5ac66897a9699a27edf51ccd599b72b)
(b 159
(b 187
(k 0x4a5a297444948c739cc96f9566da970d1d28ea5b05)
(k 0x14721e91a12e52ed3f09faee872937d0504a696c72f4d113f52cdd849a273a5e9e2970934505314bd39e8727063a4e87346122a643d6cd164863c2529434bda5860e4ee5474b543529335cf37))
(b 147
(k 0x594452f14588a521533f4b489474d12ddca6682f67e974b50d3362b23)
(b 183
(k 0x16b0d21286a6e95b941bd5a5ba2a5e9524999ad151cbb0b3344cd25d4f5a844a05096384bb44c75eb5cdb)
(b 187
(b 134
k0
(b 119
(k 0x1172a4ad2141630d3b84152e7291a87d16c6599742bf39224b187854a4edf2acb52c4d78bcb45467282ac659912889e61a23aa1ad74a43aa4e96b7d058ba053f)
(k 0x2041023aa5c9f4bd6a4995a36952222d7415155eb44c72c489)))
(k 0x63a3a5ba2a98a5a589130f252688ea369625d97a204b72f56717))))))))
(b 108
(b 106
(b 91
(k 0x2646f689dcdd20c0e4d62a8de46841164d11bd0a1a26520c59234d2156d11bc8d324e28b0711bda29f2360f79fb250637ccf6e9ea4f91753c48e4a88cacff3cda281)
(b 163
(k 0x1bd164995a3190646af435424c94a4771266e9a24e91ab3)
(b 82
(k 0x3ec116996895a41b25090d463)
(k 0x8127d1b2cc39ca3409664d93a4fd0c46e221eae72b49f89a1e45d1b41c205927d9672baa89f11ce71dc45d32d1a19cc324e25193a4995a2e8431dc7f0649d1cc934c864a02111a264c45093ed030d))))
(b 141
(b 82
(k 0xad0817fa2e3689ed141cbb0c995a1a5d91d7fa0a7d9ee83a268b)
(k 0x5ea34152ad649a27f8bb2913e5693a0895ea355220e8337425e26ad345059ca1a344b322c81434ff949942753e0caa9435132055a66966e5))
(b 99
(k 0x2b42a6122c96665434ff3442a4c94699a599a32909d84a568b9a2e504b954cd408e2418b24596246820d2646b5c97374e5549fecf12e3b90682952689760bebb39ce53451685)
(b 92
(k 0xcf2ecfb33425d9e1a2774359a7f868b3c9f6b888964ad435f6650cf328622a8e68693a116972ad09324fb35c8142ca410acf7a95a07285134892b49d6893ee5)
(k 0x4ba04d127c3453e67b94bb214fb3fc124bd11455469a23688bbed050d1a6a461134d25e52bb42821a4bd3636bb4acd12527dc8ce73fd9e1a317554ad44ca9435ca8b)))))
(b 102
(b 146
(b 180
(k 0x41cc5334972268d91242aec2656a4bb44206de4b8dec9)
(k 0x4ad931746d073dc8992e68a562cc970c795c4d057b863c4c991a5274549773d0419273d0e2e869f650ca983a9e8d896912c72ec9750d0d89ca486a5a4494e45893d049746ca74c864a9cbf3155309))
(b 106
(b 80
(k 0xdf40439ce30d4b4a745c693a4d110d739ee8992b4bdfea394b164a77dacb11414326fa4ca5b2905986c2494a1264a265ea0b1d)
(k 0x5fb9c7398e510654998e9709c4991a3aaf4d10479164992e593a8ca09a751bcd14c9220e68d1bc7f18c9738acc692264b820d7e6916471739929f))
(b 186
(b 111
(k 0xfb3fa348711353a3a41a12752243dd13a792e3ec97225fe8b065438de4491d224a922ceab3)
(b 121
(k 0xe637a648d12d148ca8129d1b1149f)
(k 0xbf3244091a95a265998afb097b25f662a5cd121229ca9899f61d5661157f9667519439e5e41886429128129d8e4f9a22248120cc72149125ca70e643a5e3f92e35aa592df)))
(b 194
(k 0x4cacc25f1b44cff5d8b373993152267bc14899ee0838ac8d0da6a9e454994346920485a0a0a0e79bc8c40bfd4f2cb1341622df)
(b 202
(k 0x54afcfb2eccd4755122e64854b24e788a2612f138ec544ba228ea12226a73dd0954c1437e0a7d99a17a8b37ccd27cc94b9513edfe4087db24c537c0968b7da2a8eaed5265)
(k 0x5daa505474d131cc53249f))))))
(b 132
(b 106
(k 0x3fd7a9125c1bdce83a0c4cb444a6368498e4199a6881c5771b1bd2e04d558e2d120c41afc91739dc49849bfcbb335223fda2b312b5998e8d92e0de7125c83215a29f)
(b 82
(k 0x53aa4bf11a4f95641b1cd10679e98ebb31414e55b25521131744d8e7fa3646d135d98b29)
(b 186
(k 0x1135d9144191a378ba3494e5993e4589a0ab134251741d12c72641524525c6f3fd929d)
(k 0x40b1c9d4551b434912643795220d7a6898a66932454df044bdd9a8a9bec72ec8b434911566f92640916a92667265))))
(b 84
(b 186
(b 118
(b 167
(k 0xe540a648b20d1508b7f8ee89a56df2c645952a7)
(k 0x18991a369f9eea098a97c252b286919ae22e568d9ee1bee735d2b46eb7171533f8ea5392e9598a54a9a0cedf504991bc45ec6a70dec5ad89cb7e5f13))
(k 0x3344b89e669d49f31429c6f1149f649768504bc9adf29d073ed153a9564682ba14a75d8ff29d8aa90ce428e6aa9fe0b6675499a3fd8a9d))
(b 180
(k 0xe925c65314ff2144567272832aac755d96662aa49903fd496e9951a25c654154346c8123446cca4b91b393aaf4cd)
(k 0x5c4b8a0abd3a93b491052a5766893e4ca14cd31c22dea4e99a6293737c9936ca74858e549a2e5)))
(b 168
(b 66
(b 106
(k 0x344a740c34bd324ab1bc9b24c8527c710a740868a5d0d2ed164f9a49d081a193e3a9b6565494a5fe09ab3869e42ec8f215431d4732049f218979a26dc35665e992116bb0e2d127d2e99)
(k 0x37cbd1d4794354d214a731c20d9e649ca5d8bb20dbe68858652754351b2f483374d12ed4ea925e6b9562357a7d9ca12f47552755d99a1d52548d3f1fe86c451d0d14ba3642a1b4d67a64db))
(b 106
(b 172
(k 0x1694858911bbba3a40a5b59237115049794e66a82fb28673a2e2c51d899f67f9a351)
(k 0x20e739fe831d43b9062ca5a4093f370e74ca7a50626f528696aa242a627f902d10a6c76867fa5e22d4e4ca226399b1b))
(k 0x1052745f8a7324c511b22df66ba0b5958a14cd31c99045cb5624ea9a8e81c99b3d4cb3c86a9a4f9166385c67ac74ca5a8e88e9bc9929c53a470d46d3ae5)))
(b 106
(k 0x8a8ee37d8cb327d0d1ba9ea429caa6a28df5661a8118e4b9ae95a265661b3f0ff86a4689bec47821bed766394d11e9739d173dc8e9d2bd45886b351d4093f1b)
(k 0x1be9f31cbd26481244b15a4452aa5ea6225c9d334bb0bb9eb1d059ca1a750fb489320eb1b3767a82966cf)))))))),
(b 111
(b 85
(b 180
(b 106
(k 0x9a99624914041eab792e5e29f939da9689a4e86aa75125280aa72d1469ba96bd89b9d4ad244f6122bd44ea69315a2897a328f5435372b4f6db0ca28a2a3dd155ea8e849ab1b)
(b 100
(k 0x23656a5afd214ed36c46e42969b60d31b1ec4b0d23d8e4488f687a8a540972d469da4c9560ce8d41c8f8d9926513d8aa5a8da724b509224ed94a2275)
(k 0xb3bd4a6b710a49ab4db07b948da449aa469222347b24d5a3aa8d15013522157e84a2299e6895a0f6d14dd1b4552a7a859a449529cb7c6c972b4eabd)))
(b 159
(k 0x9bc45234b49bc9c9ea6e938b79ca5a7ec7c21b51baaf6a5a4e49e5a76ca44a626a58b5b1f4f51d4b4781f8cf4fbd85ac45093f539099779ab292decf1b)
(b 152
(k 0x94b554d434ad)
(b 131
(k 0x16ad9095ba9326c9aa418166a789266371149c4dd296ac24546128faa6a3a46354526462667298af636fd)
(b 194
(k 0x21a77a3691adc4c91256ca5151138d8569b4b715a99499071125a8da3e83a2291aa293a2afd)
(k 0x25ea349d3746d6722afd54c2dd6abaa928daa7293d486a5a3ed2d838de564a78d9ea2d5293643f091d1527bda2aa59ed2747))))))
(b 100
(b 67
(b 180
(k 0x44d270ad749a222b539b8a9cdd135d52794cb494bb422a959b95adb044dd329456be0e955b54974253d13255c4cdb2f69e938a4c54c551e6f1b)
(k 0x45636d5364fb1ee62c24db4e423692b488a9c8ea6d96b110a7c6d8a9ca96939b6fd3b4a4884b14d75d65aafa724c844d8a6bdfdf60f7adddc31b4962a727bd3d271ef1329e36225db29))
(b 97
(k 0x2529b81a15a4b7497b1d31409d8a6b932558ef1b04aba63aed)
(b 61
(k 0x62c6c7b1dc8dc9d0720e8eaa253e366dcdc4a509968ea7690921d391d4d58d9b67915152d398ea2a53cd50fcb536636e92f69ca5a8398a6b82ca3ca71d63713)
(b 91
(k 0x1331b324871ec7b97a7683dab483748fc10cf68d9fac5)
(k 0x2531d899af673dced3a42b69286a727ea3a41cc53eced089d44967693367949a2430db429db1f18a18a3d89cab264871d65abd87b6da0f37)))))
(b 105
(k 0x3dc23d6a569223da4ced17a3a95a3e8f23f9124398e558ee2523b9af2d3eced4899c33a5c9492a469227695aa3)
(b 75
(b 97
(k 0x1ae7b12a679224ca126f2ac1656a5b92a48a4cdb3b423acf4a96e5a91d2dcfd36509455331b)
(k 0x222449aa6742491109bda7652e268e844d7e4cadc6713d7bac6369705b2887492c6f154fb13cf65392623adb3a489a4cfb033c4cc6098561f8b649c6d2eb5))
(b 180
(k 0xb6ad0e4ed36c4551e6aa7a27a4e52d3b13d27456526fa8c0ff136492e8d9324992936d491266dcdcf6b50f65b95a5384f24d1b49d3b5192ebd)
(k 0x2526386a368544446e227e89746ca349e529db151311b7e851c6d211ed153ee2293b5c4ba1aed11b6a8b63fa524883da4c5b19d2d46d6a07e31c6c67314ed1ed2ef7))))))
(b 119
(b 161
(k 0x62c4647453bd0d4bd092469596aaa95a4289d25419d4e4792e89aa4e920d8b293d4ed)
(b 131
(b 186
(k 0x16eb509d5884ec754d4b5135aa542a296ad52a41a126c9128b12d4ba626c912849025baa453cce19e4eafa8691a564e91d48d46b3)
(k 0x25af71235a9068686f2acb72a66f110835896e54966132d15ac244a9527a9a26295612ad15996e242a8a541168f1ed2d4ad2a5b8b2d14356b1d10f40a5a11691a564aa4eb568891d6e1afd))
(b 126
(b 186
(k 0x5863ae96152356d02aaa57214547b8ab2b4b58e9665ba9a95d450723e47d4d28c978e9068a854c74ad2558a73a0f2d14b5fa0eed)
(k 0x11f1bc456775149c31ac27baf27ecb4ed1fa11e8328ca75a96e6787bad4bf454a74a8e93f4a70fda8ab552242f71bd2d3b51737))
(b 106
(b 186
(k 0x15b3958c175909bd1f4a8b2599529c83ad365a21589275031d081479660f68156a561567b5b9514b5274ad2af7)
(k 0x2769537c748487baeb114266e59a5a5b890a22f74e43a6729bbf425dfaa89564891e549664e837a2d374b52b1d6888ed44a94e463033bde22a8a5a95a04b3569eb1f))
(k 0x339a4c504abde2212b4d33e3a8487bcdcd17e837ab62a152b7244cf2ccc72743a54659ab44b98a25a8b7b902519da95a5652ab)))))
(b 123
(b 106
(b 105
(k 0x8b4cd4c93a5a94855b5c739bc978f8f695bdd07)
(b 91
(b 159
(k 0x12308b6ea571b07ea06ce4a8f6d70bfb3916379cf1f)
(k 0x47cfd44485236444fd6ba128787e4288fa74bd3f5274a5093fd8c479ae338b28e634c75d242ab65ed0cb1a3e37a5a8d91d3f4b72546f6b90b23))
(k 0x1fcbf3dc9923c772a43dc7773890bdd0723c633daac8e93909cf773a569797a5392d1bc8f3d9ae8b)))
(b 112
(k 0x1fa931523491615a7506f458e69549b7ced3dcb31235b9ee849fa12da9c7d274ad4345422ea627c8d095991ed7)
(k 0x9537c11eab4aa2a2c8e27ea5cd92b5090a90e6388fa45b5d0967acc215564e8fe379ae2468e90adf3f55b47c3f6c629e7b91b5d2eb7)))
(b 131
(b 117
(k 0x2469501067d919ee94a05134badc1d29d8e9fa2f4917b91eab2223b9fab11538a81edd2a6a629533cd98e894a45277ba1228c6a92a5ea3d0944c7b067194952765267a5e46a9)
(b 105
(k 0xb54a4953a4b709d749524ca631d0674a9467ac8c2045fa99b27ba260accf52a9cc75157aa128884e4bea9c7437e3a90bddbabd)
(b 101
(k 0x23711356267e883848908fb293f496a524890688b55097bb1c8f474b703eb7622a69be1fc8f2d63a848910a9a2d1f1b50d277e96ebd)
(b 112
(k 0x44d2a1bc8f8d9071149d4311b50d1e45a4e8984ac4c8da3d311fea71d045a3e368fbf42c68388a429ca4e48a26101aca55397aa5a16f8e9b34f425831fb2757e3723)
(k 0x1fc7d03fa5622589fa84883254d544e46c7212b7)))))
(b 99
(b 126
(b 186
(k 0x10763caccf3b420e34a757e5a96f1d0958aa427daa28d8ab47626c5)
(b 179
(k 0x4448b1bc62c8c7741d1308118d1e3b9524585ea3e8f1d)
(k 0x314a94b44b5026796262862a548b569675321e20ebd33c8b8e9fadd0bd8e98a17552838474ff6344cee23ab53b51617b5323d2344d073150337)))
(b 106
(k 0x12f2b24c4a60e8b2cd0f2731323a8482dd271147652cf2228ea3640a1e1171f1bc8f2cc56a2284c4d26bd)
(b 141
(k 0x11325c9d2cc8f252a9ac6748de9b91189b1c9cab212bb1d15fa3f53943cd289856a3d26bd)
(k 0x113126bd1dc44cba8d926c52cc3f58e5e85e9f449ace3e84889b1cbf2cd07224b794aac6ca12888292c52daa4bd2cc8b33e4689863c8ccf2747744c0f26313c772db14ed2ce52fb))))
(b 91
(b 159
(b 186
(k 0x534a92649163aac89274b12dc8d846c9eb52dece8f966419ce51d3b2ce56bf2b4b3a9ec5)
(k 0xb32b48ea3e56966bd11d4edba91a3e95afccf31421ebf4754d51d273f5114adba0fd5598aa4cb52148c1bab555cf636d5))
(k 0x12b33cb70b33d526bd3541de52979263ec3f2151d9184aca626bf04a49f231fd525597e24e26c5))
(b 117
(k 0x9daae2a919fcf744cbf)
(k 0x438eeb323e47847ea69328c696f90643af4b733cfb3541dc4890e56bdc952158e47a3a5b8914451d10245a72ad3d57aab23a838de559168a9f60d5589cc1f6733b92689966156771bcfb45ad51ebf))))))))⟩⟩⟩,
⟨⟨⟨(b 77
(b 180
(b 111
(b 163
(k 0x2f666a52554b1a41d2a53582ca4c992aa62459b7550932a8d684a72988a2c15154a5b64901c955091c49626a226a96e0ab134246dcdd31414b321)
(k 0xe944c8b4c44fe266b86b90ee64592c1c532429314ab44a18a535d09998691ab86a7e4b2dc23899095cdef37))
(k 0x85c4cf706b999ee266f757d4b3450b9f9b71127e7fa9695be5433aca1a7e2275f43d555ce66a58a59ddd7070eb3b83fcde68ccd0742d4ed3))
(b 168
(k 0x13344d4f27d4324cdb1d68685ce1ab134cbb4466621a88ccd15485ff050bb4990252a7e41d11999d67d962f70f97b91e999d64f8d6638afccd3f52c4fe6649cdc97bfd76d7)
(b 190
(k 0x99c2caf9fa6aa2226711355073bce444d07869f288cac12b13658ee478fa389aa83a230f024c96bb6a84caedc67c87dc447d404f54852ad7)
(b 80
(b 174
(k 0xfb23d1327c499ee6ba729913ed309f549fe27f8186a4a7da8b33)
(k 0x86a54a7565054047d3e5651c418f33809f294a0ed512583a7294a427a827e732943cfb554d13ddf282adc10b25838b6499d66ba0afd07d49a0e6ba0ae3))
(b 69
(k 0x99c14ff35caf9fea1a16219a76743c127297a9762ec8f4449527cd14fe674f0eb49a1e7b8a54fc5da229341cd32566737)
(b 58
(k 0x7eba499485011059ca4222a527e96f6d4f45d962639a64ca9a94a4227aa6a4bab3ed3f55623590699c6227e93224c9f15c995bbe4829ee34b2c7d8d249a22a1a1e1dc9343d8e1b7294854d445fe95)
(k 0x14543e667b934a53ec12b5199932691417ca027ea1a21b3f23e22d734c47a1e10d2c9533315e0a3493e4c92a152bb23c953fcf96b9a75d)))))))
(b 89
(b 126
(b 67
(k 0x85a7c0bd32548ae8e8d67c9a71315f4751b6b99a7dbdceb)
(b 57
(k 0x2bef723a88a63131bd0b4cd1b3acbf0d79ba964f9d64dc8b494e92fd0999b1cd3226ef)
(b 92
(k 0x1131bd1708146e22f73ac1baa68ba36bb)
(k 0x1668b93c6f1ac7d1cc1f5767b8c23f8e6758ac3de222de4a94a2a80855622e9495018b8484fe814451b5754534c2f95844626d74cc6f22ebb3ae3a5d15f5d92a07f5b964611d5017c9de85))))
(b 112
(k 0x11b1e4993bcb313d3a5555153188a82a6a02404a73be127d05dae9faa6a027ba7a0e6991bc511843d64a889ee7fa9a598ea544760a1e8c2849fe7792b3dd3344d4514d8ebfe2246d432edf2b7)
(b 105
(k 0xcf134acff05d899fe85d9d3315e04f9fb5cf7888f28983fcee2b5d8df4f06b899f25d9ee6385dd4dfe8b)
(b 98
(b 180
(k 0x1425d1ac7723699a3cf744c299fad3226ef4240feb72e8923083ba64493290a05571a3c5d214b2bb)
(k 0x284e9424994043c81e4a61d1754247a133106b71aa422abb4e5c680a62263337ea424fcd33be122730b3fd37155554ad09143313dd1b2a62259))
(b 56
(b 168
(k 0xef45c1f6267594cf723a77a3cb7)
(k 0xce3eb1c952bc8f04b47aecb73e4ef04a61a80ab2a6b1d65509f27790b5357359505454ef6587d2c4952ecef719a65b8ef38c1fcba778a63b8ce9532c492de3b13))
(k 0x7d12a3e9ee4a542c7424b723c25a7e8baec252952de36f9226a78f799a4e97a7ea5a1711256ef))))))
(b 105
(b 71
(b 167
(k 0x4cce41de7ea1c755b5cc475b70f0b22ce8122e1aa19f62785d254e6af)
(k 0x4cd05216af3e47743c0a673a9a16d709557a1e222992bcf92fd0f2561a0956b94d0f2bd0523ce71311d4aa224c9f247976ff))
(b 80
(k 0x1ddf63fcad3943d1d3350b4153307d95d4219bdc8f2224aa667bb5c07395b5cfb7c82aad725cfc578893342d8e0739f99b3342c674a4398ee88ae245bee0eaf)
(b 98
(k 0x1e5fa389420864e917072ec7931cee4b1fc6b1312848d14cee1dcaf31d163595c13c8b1cc8f8887923d76d7)
(b 92
(k 0x2bc2b35c7319cbf3dc339073dcd74ecf939976fb36c2ed5e6b97e09639c1cbb35cf97d9092edb677)
(k 0xaf254db1cc7723c22dee3b92b47bec254e63f916358ee20e7710722c7325496af3de7e255b6107258aeaf3ddf68d)))))
(b 98
(b 87
(b 180
(k 0x16f415fe98ccd3d454cd2a42866b75889a87ab5fe6695a7a66c1c66bbc2bc86a7a6e04b89cccd746c1b0c22c9bcb64f99abb)
(b 144
(k 0x579c441e1a81404d70c41dee99ca4a20eaf4e4d74452b869642060a3590aa9)
(k 0x2bc8186a429292d054548394e149764c9df093a4a912f2c9de8a9527d9ae988534b2ff102acc35554c4e3111259993254899c44ef86a2afd)))
(b 85
(k 0x5986a14445092c9dd311ac4c666839ee409f47ba0a77adc4250a1dcae8d6571bc9946d092c871c1d0941431e6624c44ef408af404d509f298bb11424ef98a84175420bb41194b7839ee6b9df1d)
(b 95
(k 0x508fa6e819b0753a84af35ce2329cc6f07f35d1d414838feaf389ac43032c7426e4f3a4d3399de815095218858b350a53)
(b 79
(k 0x7d2588a848e629d646b101508fa8688b31083a2271214535096e81077a8509539a24c8ba0998396c855dc74a9)
(k 0x214531330bd0a759cc41cb68e8829e50d4750a6f2ec03aa6459839dc8d2d90a0b2e3084a3b314283bc1c7140a848d194e612c41ce3475427ea145d2f4d1274d6af)))))
(b 126
(b 95
(k 0x109485054e51d1ac2546b33a5645899a851d298f2263014251d42d443dcd6458de1b84cc4d5f4746b2584c8d6a109995a3a9521479399df3f08b2597e29c6c35a0a42888a85053ace6d3)
(k 0x7dcacee99214f72a49d28446d0a142429a64b20e37a2275a0a7340a9c6b1ae4c85e8ea365f8c72651b3fdee2853344cde759768b))
(b 112
(k 0xd10345327319cb145c408de6b3dd5e951f4bb12aa7037c452a5384a9bce63ea122bceb35cbb7f9ee8b0fb468ea379026d8713dd058487cc6c811f6997e84aa046f265073bcbb36e3a8f)
(b 161
(b 87
(k 0x132731bc3b9421a92a298286e71b13d57c1cf9254f721a22bf16c59d55579d6bfa262671346d3b8293b6b850d04fd4ce564b)
(b 85
(k 0x107258baaf1bcf515c492227b90745d427e9c684a645301c55eb12054205eaf4a9fa7796e51)
(k 0x95a5439a56a72646f2ec3b833a9c992fc95a0e772587745c670813b91a53abe849ef072d84452929ce340a8440a648d0f783a7e17a2e4ac8d1bcbf1aa54e6af)))
(b 168
(b 49
(k 0x88a8502af2a42be0e8d9d6879ee6ba64531078ea0a7b9ae29a368b03ca647f508fa0ef50a047d299769f058ccc9637b0e8382da65b6548bb33533414a935e368f)
(k 0x530595890277a3aa136cd32ec8d2a441d420d6458ac732d3073886b2ecce1433f46cd329a7c12c6f4749f3dea28385d9f31d1e6362c5b68f))
(b 87
(k 0x94c3caf4e50520ae30c4d451b4a9b67c9771d)
(k 0x1c6c7214b11fccb096468ee5897e37a54b71f4bb07aac5075092a102a12563a7fa2c1cce235838a2c730e66e9ae7e8d9a611d458e6a1254ce103874cd1b2dd1d1ee42a548eb4ca69f)))))))))),
(b 104
(b 90
(b 172
(k 0x3dd29454fb0d67bb349ea2a94aac1d6771c467559596f90a66944174ee378e63390ab51ee8d8397d8eaa1)
(k 0x2169f3ec19e7a129339d3637f85599d53113ad251d67da0e6f894d8dff150e65a9565499af91257ba2a4a4cd3950b36515a18a17f885ba4e345662f5))
(b 82
(b 186
(k 0x3acbf46c6b27cada16a0aae6c94e4159a4b19a930b192f0e35a8afb157829f67fa0e729f220eeb3ecf9539b26f)
(k 0x37c24e336ce541c5361a82882c34eb3349f849b3890f27d96a859be9099a21aa738d3533507829f3591f6869426690d38cdf82a1741))
(b 74
(k 0x4351509a72c24f94b4396127c9be86d04396366f99a86a5b1125a4243a512f522cf93fc8fb1a1e7ba5666853a2c9b2250b3dd2b315f729)
(b 106
(k 0x3de1a509446939cc91aca704360e435565138a3c930513894e498d619c3b89e33944471cca709d3621a512ad1e79)
(k 0x3d5428922cab0ce9d1bc9304249a891a4791c53514f295058ee523c22dd6498e64783b97499508acc354123d052843fdf71108f5593a828b250ca4f2cf)))))
(b 117
(b 101
(k 0x8106b7b8a90ff409ac7f9de529d1b443542549b23c8ff4486b488ee47994222a9274ce0797dc446528d22cf044cc5ea7c9ee7f84a616fb3fc6b23cf9152869fef7364ce95)
(b 121
(k 0x10d425054449c9ea8490a8294e3d52a4b04b288be0870b3b8ea9f)
(b 151
(k 0x42465549d46931ca11d225b5931d3928cd986a3a84a041ea656390a3b9461ef0d4aa7c10b05425466c9092248563898a5292a3af53ed2d4552a6f)
(k 0x1932933c1bc5b1a9ee35a5488a2a27c851a49516ccf1cc5d1d47a94682a1a6ca226f85837c44c726cbf1adf6a1))))
(b 182
(b 106
(b 95
(k 0xa128c9518e692dc49244593643dca242d11869ce989c4a689a85)
(k 0x245164e9ee6f1cc8f034a54ce06f4ab24e748aac8509499d2a348b24896693072bd63a96a7a9284a8735741d2586848bfc216677bc362281))
(b 146
(k 0x54bdcf341d0542c215f259ca931dee88a0e82a7cfb11d4c52a23a955488ed4d294e4f951561494db42a4407ab0d0d314aa4af5)
(b 90
(k 0x1d2812651527c0677fca63a7d8204ce7aca49f46d0d7baace30f58e89f4348523dee71b34102ff4893e85a56839f63e50f3dd2d4452b41cfb869c6df)
(k 0x3361a7fa046f22433922ab14406755be52d41d3a10d4ec1c912856555d49364f92a65208185a858e6514683848c152955b3c1ff0d2449f6fa1621b07509c685))))
(b 234
(b 146
(b 100
(k 0x4acf4f94e5154150b14f09055d153f46dee7ca0b1d)
(b 118
(k 0xf74a494a829ec25454d4e9)
(b 82
(k 0x84ca4f7415354e4e942ca8a0a2ce49758f994c7545)
(b 199
(k 0x6f7a9227bb9c1471d7ac2d1b2527988ebdd092dcd9225ea839f6828f4475097387ab9dee829f623a74bd61673)
(k 0x8889ab511d408daad264db13588a3a9522446e22849f226ef757e3a750f79594e3d5ce7492924c9f85885ab4e74550933c84a3a82b6c9367)))))
(b 106
(b 89
(k 0x216a30d4b3424e7524949ee8e9be849667dbe43c886c2cff23d664a8d213886ce4ff574a311)
(b 80
(k 0x475eaa331cfb3dd494242b73986a13071ee7da0a0e3aeaeaff595452dd1d41e7311)
(k 0x1ea95244458926490a4892a6f05d478e322cf23493a2a27a9446938c6f4a86f48aac255ea7ca0a12b0b41ce79f841d164a9463624684a2224a0e5139cde9f0ff88853ca5f27d91b4f50d3ee0e75)))
(b 90
(k 0xa2ca5ee9999a79a0e1299ad753d7dc441d73f42d297b8f77da0f0d0aba88de545296f9b6889f6f90df7c9f6838df2adff1525e859ee929f68a839eaf6752474a3a6ccc4ff3e471b1e52f5)
(b 122
(k 0x3de227908f2a44d339c63888f4a5225baac869054a622488ea759eaa1)
(b 82
(k 0x109050bdcdb86b1d1d216aca3a84a52d90eb5a6129491d829f7070ca8ea823ca5ebca0a12739949f6f9)
(b 74
(k 0x8ebe5094450b2844354541e22a8a2a5451d7ca12df3ec444fb6f99a7a9397ca3a719d6508e33acfb454cd2860f29)
(b 66
(k 0x7abe47c95a7a8d96d9c6126a92258e82ca559042d8f0d7aa4a6fa528a9fe37ceb838bcb342ae1a4c93edf7ca0b39)
(k 0x1324e9427f1dc8698e8122c8f1e48908127ceb1cd3a4c81fcdf0d3fd5a3c842d430d3e4792258f39))))))))
(b 90
k0
(b 52
(b 146
(b 180
(k 0x3d64b414a4ad10b9ca66932251128a7aa728391288d8c28a733ae82aca53750752b4de1988e48a6e99a8a6f99a8387ba16732a5d73f17d9ca8298af2baab2889571b04a6ce737b9d64a55954a62db)
(k 0x15a38d951127a94a4a8aa6a1ee7d9ce23534243e55a9ea6a88adc4a51543cf341dce95917829b68d9f6304eb46ce743d0584a234113588a121d5eb0b))
(b 174
(k 0xff414205fe2a845569266dca44e5fe959f64359a7521a559f6988ea54b3c515ee7d98e9ea6214e8124c913ed1b5d5697f87fce424e7e7dda61ab5)
(b 160
(k 0x1ef390a0c367282a92df3eccf0adb199a8d854a75563a9f729)
(b 167
(k 0x1052be86a2a6d8ea9cc74cf45d694c4e74942b28575a62b4c24fb09d849b686a727d838ed33d4760b29)
(k 0x38c42cff9c9f6a0c34893cc94a2af50949d6c66dc24425d66da2a5a8eb9c836ccb29525157ab6505)))))
(b 146
(k 0x3dec2b51b4db12d88a16849d48ea4a84a523a9416dac2850f573a3a9987e5593e3d6168dd0c3e53274b1c42e2282a12a9)
(b 106
(k 0x28d75424390794984a5592242d348108163942488d242993251029698ee321a8ea5a71a1275075288d2508e26386165a9eaba99a3aff10b3ed9f0d31d0311)
(k 0xbec74c954a8a927a9b6829946d161335f2859d60997dc44a9454f9474f54265275032c26b27da0a7c871cb4fb41652850fb88a0a5190a2e8ca7c81e4cf0d24556cf)))))))))⟩,
⟨(b 118
(b 171
(b 148
(k 0x1595050f445991db33202296236328293a66aca629eda4e54a42aaad88a5286901989cb3f1c62d4a5569b272a5351)
(b 192
(k 0x14db9a62a7114812b5293943ee1a7e9cacb3647d9ca9ca2276a32df)
(k 0x119564235be5a942989075530697d3529021eb2b3869da80a4aa697a89e3413965943413f4e3869b28c8d980849c4d2f2b4892969a85098a8529869fa80ac4e5)))
(b 131
(b 162
(k 0x15afb294a711792a02951174091689)
(k 0x116891c4b52642d4e6319064f8471b43b09c4c682a5225168d95272a8414b0d2d50222652c350122516ad12944a7aa0a9a768a90bf3d496225aa329aa029514254a524481aca535404df2852aa7))
(b 151
(b 172
(k 0x749dd024f8be5f95a499326594f13142909c6659fa72a5e6d0a19a9962c36932e52729fa71bec2055a4a9424ca62539fa5a9caa5)
(k 0xa0a84ad365232cafd3b438d7f21395290df7195a6ca6aa29cb19))
(b 167
(b 186
(k 0x9ebeca92cc3356624a3ada5f6558ef0d364fd1fa20cfb29c77234c4b7df289)
(k 0x53a9488a66539966cb34fd20cab27ae50b4c34e3509967ebec5b63291afa98a8276a428885bd413ed43bf07559a8a9ce361a7288cde533295213969a041b2edf89564a70acda53986a42e33967adf))
(k 0x11b222a6a3612b1174a5291888a428146d96cd22cbf28289a9694825682b32f44f52a56a962227b114a54d226428cb7c80843a861ab2a428c912232bf2b66a8d99694bec08b44ca5f2e5)))))
(b 100
(b 146
(k 0x3752859d0b94ba4f77da7a90b1453a42508538ca7e943297dafc90956838ab899be419d6252e97da16cb)
(b 113
(k 0x19729c872f5135fcab3dd0520c29d2f949c67e9eefb2263697aeb)
(b 120
(k 0x10512a448daab34c1fad9368be449daeb2cc44c7e4396656b7c4360ea8a0a909fafb)
(b 112
(k 0x98be4ad3b539484b740535414a6a7a9aa626c8ca0cb795396e56a162164aa94754e5be74a0b110545f2d16f90e7d86ca05d655a36fd)
(k 0x6fbe427e45c45ae24c8b444875bb3cad3a4fd364b134ca5a160409e4654a5b24aaca58badd28d94ec5)))))
(b 82
(b 120
(k 0x102eb11d7299a50a0a9496b21102699260a23ac75ca839f31320c23aeb69890b94f934c8349a0e8900bb4ce645906588c6b99f25342390650d04e511641ca4fd83926fb)
(b 113
(k 0x28434c67759076f94f1320d2f0d3568a0c1cf73f5354a829e1b0719d42fb)
(k 0x1ca5f2acb508b394f948ca72d56e2894acf3f4d9071528992d52a3690e7e9be539020a77dad4df3f60ecd34c529ca0a54f90e55b6452b4cad3ec3715a509125286ee574895539f2c5)))
(b 73
(b 120
(k 0x127210fc9f68b3424e269096a68b7cd3097ce6224a9a69096b0b10d899daeb0fd255a67cbec19d121be5789a1642d3d7d9a2e5)
(b 113
(k 0xd383ccc830ae5990e58d9750c12ab3baa9689a429ed7c5d4bd44d3dcbcfe0edf119187a0a524ac35213e4fd83bec50916698da438a6b952a4f962eb)
(b 106
(b 112
(k 0x889c49923c932b4b13642b51ad30814cda2404812c5ae7da1695)
(k 0x1f2951449f2944792a85853a04a511a5727e0e749eeb30e34096e80962102b335e22749ca7cb3cd327ea888e4c4f96ba0a9984769a16d1))
(b 141
(k 0x41c909125285721cf716fb087a3a8b2a18ce56a97073e5663b926cd3ecd31b2599165b932498ea4495a42cad69962242f913d7ca3b11494e9464fd2c52abd)
(b 148
(k 0x36bace50eb9f94ea50952b5665884fdb30b52a36cd3ec85af4cf)
(b 162
(k 0x59adcfb314d32b4d104a90365545ae82a16bd)
(b 125
k0
(b 99
(k 0x83b34bd3441292eb360e6ba0ab30a533d664a98a8d95a72da4295662ccbd46d2a7295b4d02860ecf5997a15d88af429566cd3ace54a95b31)
(k 0x2cc95c9b34d12b51b294bd0959ea0e509a275a167da533139412abd6b9d6238f25087c9b4346224a9b27cacce566cfc4c52a599f650a0a5b9ca75a2cc5)))))))))
(b 172
(b 98
(k 0xfe5d1dc6c9c48f222599164190ecf2c495141408e23c90e4a96207f98acdb272b34ad216364d3254870ee8592ae574a464454ec5)
(b 105
(k 0x41d967da84bf4153320e5fb7c22d4268b5c52e7e7c840a2e0e4a9b213ed16997eb50e25391e3b8fe2e9b22be74a969fc44cf3645aab69f94b539bf074084c8f4651d50ecd)
(b 161
(k 0xa7274cb2c49933cbf3f4ad5ccb52dccd22cf905ba056a458c3d057f5f85369658d05554859707)
(b 70
(k 0x19682a8441d965b9165fbac485963a93a569a25bb7c5fb94d7)
(k 0x72adcb132c37da2758cb6690685a546f9ca66888a04936598a196931dc8b33c2d60e65ab23ca527c9b272a045a99667916629265fa545fb4ca313)))))
(b 55
(b 190
(k 0x21d4ae92fcd333d1322cb337cd10a1859621be89484fb4ab2cd7112389563c90645883b7c831014f6226cb5cfb4aaf44f4bd8896271a26909f27d8bd3ee02b5)
(k 0x14ae922c2dc8b46af4d30b33ee0ebf07594b2c8e8e222281364d35e996499c65bad4b793e68956999f65f9be8d8e53ed190fd5e9f6df838b532ce52bab99cae934e1743))
(b 46
(b 190
(b 167
(k 0xcf4ccf4d92dea5a867299f1d2c48599b01)
(k 0xe90cd8e9d297a02b391d406261a30f9ec449ea42899f652b942559a409965a872a54b5a8a365e8b3ba52f44d4b4853d4054ad905b99942898c54a5d67d97ad3))
(k 0x102fd34d052c4f70e97da3a9e9a2e52fd1b129929ca8c8fb52dfb07))
(k 0x1f658b2c5f98a58a843ed7e8d196ad0fb5092258b3c20dca509be599ae07758cfc59a051b3ec93669a25fa5413eb324d9a418ee459a668a9423b079f902499a68581c59a2cc44fd52962405f6b5)))))))),
(b 106
(b 132
(b 99
(k 0x2768b1f13e45a269f8ee11e42d849b2a4b14ccba7b0ff5e996fb24c1e6769897aa5)
(b 111
(k 0x23c632148322c21a369f02c9ed1b25a8cd30c2428ea3ca4c106a318a4a318a2548833f9260ff80a0ca324cf2a5)
(k 0x7107c754d95246b442868312d963d8e252a7c286bd25936559a23d8ba528a28f3ec93)))
(b 100
(k 0x1744107b5d94a8ea263c9a6591444d0c74d906478f21fc8f20ca55d8bb699942e976519a60babb28cd33d8f2a1)
(b 76
(k 0x4ec9f284a524ca30ea4f9463f91a459261ec7142d42bb35c19d06a589a7e8ee6b9a23f53b8d9268f13b52916518e631d31434ff0ffae90b3b12365ac4f6a7)
(b 172
(k 0xa1204a3184771d46531cbb34c585515d9466998e4e9c428576409627da3e2eda66914e639064793649a3e284a5214935d8a8c0d135152151893345a62368f29c7724d6259)
(b 164
(k 0x184292c730a4a5e9a6653f5312c44d2428e90a898fb4763e2ecb117662699c4a10c4b1e4223f253feb24fd513eca507b5d9465296359989a647d1334d2f4c4519ff1d4969259)
(k 0x42ca14bc710bb42943410853da9cfd05d839464f8a15d9672fcbb698a30772794669d0c5dcc447946bd07b5d94a499a64d98420e85286baa4c94b31d))))))
(b 100
(b 162
(k 0x10d53d294dd051a25893745202a291a5362a8d96d53d0d3cea29498982c744496286b3a69ae2a69f6cca3a94a025356d51cf3476a331)
(b 186
(b 85
(k 0x755dd846c934a12745dadcb108e994755d9627b1b20c2bb3290a4e99e5897c5d883b454b3199e5fd62909515b57f455754c4d92dd3d4767689)
(b 99
(k 0x13158d334142c279414b181d5d452751d364a2a629bc1d1f2a2a2a6658aea8fa0e8dc4c8283c98d0526c4e9ccae9daa8a36baa267d99d125188e9fc855d46126c838ea32d84b1274f73b)
(k 0x4199c9d44c44cea8e9124e82c9d4655f51d309631534c23a673fd764f85f4750e8588f26d1f68b7c4ed3a439c658a3e9ba263c93ebf)))
(b 178
(b 66
(k 0x41aec419ba8fa8b1526d1d11d4793edf04b3391e13f41ceda28d9ae4fa2c419763f8be2b93e8dafc26d8e83a3e0f6bb8ea665dd63535512a33f6751b5d676a7)
(k 0x34cb72254d1518e91a8a88a9de6250dc5450f26c8b24494246a0b5911a449428a89ee253b514a15c4d3475313a9345d8eab29421a74d8aa0aad))
(b 210
(k 0x8e9be892dc17d6e56afcc505dc74be3d912164f20be3daeccaa70a34597e98844b1c8705d9dc7ca353962cf34c10ebb308a2988f24f48b28c9f6fa0aa5)
(k 0x20cf5214c4ad144790ca27b1548d3b5a443976b4b7ea20d66230a0aa502c513515a67aa2841512a722d4519642b8828a8662cf)))))
(b 118
(b 99
(b 76
(k 0xce3da2f3b44ccb492153103944a3e268bbcec853296319042cf4ca1c93b1648ca15334c512269635916342a3efd0ea3d885224ce4996329)
(k 0x2268d1ec71294b12844a4be4294a1952986964bd05d3f8b639850b3c8d3f41ee764d994ce5290a89))
(b 95
(k 0x790f207941cecca52984774c419e323c90a98a528928485ab22368342e527690acb1016c912fd)
(k 0xeea32ac3645932d461016790ca550926448184cad337ccb3f5454da1c1fa8d6c9121e531454fd528b210ebf22542bb)))
(b 97
(b 99
(k 0x2b45b10344cc298a7a8d10a439e467a62869fe58882aec8b23479429ed1f19e03ababd)
(b 162
(k 0x46cc269d151f42cff35d6313e45d0b3b9167f9a643cc4cea9a808d75e90a0f48592817a1d4b35c3b9aea5b14c31d)
(b 120
(k 0x43ac4610673c8a29d13a5893e3b83090c9d2c50e552360be794150e4e9623f93e8521a5b962cf)
(b 141
(k 0x22c8f0fd6313c5746c9f44cd30e3a59fe6c90a7742c20dfe6790a58a3e87)
(k 0x3acc4a51cc27ebe6b9fe3b8ad52936439a60f633cecd726c5f0279da1c42d76418be4396e9f34e46611766b9423b90e3c8be5b959464cf4a61a0c2508e4711e4d998838aecad4a4a12ddfe8b)))))
(b 112
(b 181
(k 0x21cbf20c93080afd23454df329fa9b09dc057e458f20cabf5151d4eda689a3c418ce3c80cf1d3295b49282cf5a519ae9faa7)
(k 0x68a6c932ac21cfe9e9b24ecf258a9ccd04f23d364995a52962558fe7e9ae13b5fa6cfd294b12b50f431064998a13abf22cb14783c8ce459626790f3b40d4eff))
(b 94
(b 99
(k 0x793d9ff3b2922b2618ea266788ca3b3b7f92186c1c7f8ea05513475694294a86a32d901e68acb18d13484be9d82933b65994cf44d194494b1f)
(b 83
(b 180
(k 0xb7194a5624cb0a1afe0e8fa765b9127fca51513b8f8e66f8cb2dc890a665484c27fa2b49)
(k 0x195452146ca8b29434a496e42d648933c435363c9b244b4c20cc23990a5b9ff03021d0c736597e196ab2fe3e429fe4586514c8522d6f3b))
(b 123
(k 0x106bf9d9e51d22d0d2948e90245b0e4d93b9f91e52c1c930ab65a46d90795fab28c9268694ad3)
(k 0x4763ebf314770bf3c8ef3b4541e58a6f869c34b10739da3e699e57f1b0f2629b28ebfc1c96e44a3e0e33b22419cc59490acb2dcf206794a3eac90b1b464936c94a9f))))
(b 104
(k 0x2169335c224cb42a327ea7c6790a499fa87)
(k 0x65a7e76a7ca50a5459563c9124291b4f8c23fc1c4ed56528c242844ca5310c2a53f4854fa1a872b4930529b6623c83f912a52b529309fa21cfd224b724c2dd0e7ea950abb))))))))⟩⟩,
⟨⟨(b 163
(b 165
(b 152
(k 0x82c6ca51024291721474950e95683a4f644ab4994599a52858502992e52315b599122c90ae922d4729)
(k 0x25b053d44a63a82a5a1729114ea94658a5286da14a5204b5445465e9332104aca4a96297e4c96a4291652b84f7))
(b 180
(b 186
(k 0x5351536c08551ac2e9454db549f25a8b0c047f2cc912d4f956c840fea98296a5188f2147f28cb57cc1c4b69a112ad1d62a9cb84172ad36d1666ad25f9227494aed)
(b 102
(b 159
(k 0x2a28b455052d4db3a4ed)
(b 105
(k 0xa53b495)
(b 87
(k 0x10ea909cb90859097276a2c79bc513)
(b 69
(k 0x4e4b536ce93c414a838a9b67496b5f0b554a4e484e14594a8c9e289d3474a726dad28c9e25296b3b)
(k 0x22d4d46cf14dc16e9a5396aaf952518f657d1322cf108b33886259565192e3f8df3bc783db850546ced9396483)))))
(b 179
(k 0x2f428cb554c84954d44860ef90a96297a51967050a35cbb4535f25494ae1)
(k 0x13b3150541c592ccf94442158a52c842cd4ae114aed1a69a8854149152511799b62f4a3294315a69190869aa475295c337))))
(b 160
(k 0xa988a5a29a359490a46d1190b1446d2a6990a14da4c6d117bb8428d6e569224aa1eed3d507)
(b 155
(k 0x4dd05454bd)
(b 175
(k 0x1114146f20a70cdcf70f73a62282c6c41552429024aa1e7b9724ca0f290b95691e4c97a2cde6f5)
(k 0x1e70128d1541d051c282a367a851ca48b76c9c74a0e709da4856f3b5532f4f3097939e6f58583856a5c9dc54c14bd15253ab2438fe4cb162211180bccf53b5eed3))))))
(b 175
(b 91
(b 158
(k 0x9fa4c788f74150f6da7e3dcb33c5265fb7459bcc2d5267b9664a8b67ca0b17029a64ad36c812553ec5)
(b 166
(k 0x5fc468ae107d4fb15170b34993e62ab4a5152252b12a4a54d5e287a629fa2a5997e8ba22dd)
(k 0x2231b3c448ce94fe228abdcdd11756849bc48127d1116abf43dbb011ee49a42445e68ba6e8786d9a4852050f0855a93ef711d1656a5b8e256a22936e81f5529f1a4bf2058af9)))
(b 85
(b 157
(k 0x8d9dcb92b42fe231d48cf7)
(b 142
(k 0x7546d012b52940d3913f88a528b8eb053bc25b4b4fd37338672f53f52e36f7)
(k 0xb9475012370523674a027a9267894b46cf1414937baf4414de06f56bdd1da58932f5052154e23274ab44a55a9ca025cbd5e317)))
(b 79
(b 137
(k 0xa97c9563ba034b4142556a5f94a549724cc2c94a0a7ca022fe3a91880ad4912a499295eef1)
(b 158
(k 0x12abd0a74ab14d31dcb90b588bccf1)
(k 0x8162aa4f31c282a735329cf1264829ee7c94e859e609380c45053c474a0b0b3bea6ad053b148541df23c4bf829ee4c9d32902e4cead908677091d839ee4c8a72ac992fd8321653a97293dd8b03)))
(k 0x2442b874c74f78da4678a3c3a6228aa3a809f293077c6c7747880ab4f3384f94990541c12ab17c9ea3a93242b14e15382160ae12648f3dc7a836a64f98da628082c92a911f4751e48553b153ecd))))
(b 157
(b 155
(k 0x43d0b26a85a72919727ca5ef54144c61ea4a1683a8216b375554180848d7cb125cb72a458522a52ce0b1d)
(b 171
(k 0xa574aa4f52543a53b52852ba491455392fe3a5a9eab304755b153b5c28297e28a917a96ad3)
(b 179
(b 180
(k 0x665393b51516a549da708eb1141c1d5164b946ac94a5490b0503aac4ada48ad429665482a2ad2cc452a2a2e14856af9)
(k 0x1112e5053dca913941622a0a767b9d27aa6a91a0ed30b590a62a69ee15b49534792a487ad622f9))
(k 0x2768eb4cf90974ee3aadc8cb34cd0545c13788ab51648d6b69859c752e3b8a0c7d233b4e943ca288092aad2a497918a2be56a74933119dbdcf5))))
(b 121
(b 167
(k 0x4fc753b4453751501254e12967ba469bbe47ba168d94e1467cca5193dd2138511ada870307bcde32f1)
(b 155
(k 0x13f8ea07053d5394c5153dd01)
(b 159
(k 0x11b8abe4b92528f9727cbb4bd11b48df281932e1)
(b 171
(k 0x13e59a4e5cc1414b05384fa385054653f43e76295660ff0550c85265194953d222e14865303)
(k 0xa9629c31d2cd293d4629c20c532d2622454ed94a32f9051c16425cd5b62a8674862be5194151d708afa153b15b51a94b31b6a183a6627ca8eb72976c0cc9)))))
(b 181
(b 85
(k 0x3b5f25cc452340448d1b3397a8b8b3ab68da02ed414ada2280a36e1465151595ad5ab9c5d0ef7)
(k 0x12976bdc94c1cef374f5414a706eace0a569ee76972839eb0b0f941523888f55cd1d43ced414e948cef85a0ea3))
(b 97
(b 148
k0
(b 193
(k 0x56cef0129e0707384f54142963a11d4ac450f4148548d21105aca3a5cc5d197ca0f1b)
(k 0x28298a2f1b4ed0b92c0c12aed8dbd5151668ea1e43e164b86e77a0e9dc1443d1d48cce252b6c0c8b215214650f47491a1e77d2459a1f052d636f9)))
(k 0x17b1d0ad8e98a909498b90af9464f53a4ef3250108dc15196ea467aa1e9abc42028e9b7194fe0a2a62e8898a22c82a323d8b8c3db6dd315f2f7))))))),
(b 110
(b 147
(b 160
(k 0x2a30d0fb6091666947493b4232bf5793e3f98653ab53911b5461a8092f1fc391a4404fa49a373d06517a4880a3a8686632710fa8b8328cad27ba72b7)
(b 164
(b 102
(k 0x1166d1fca34a561262579fe89d642bd7a549e64599a8984fe571522d133fd2422dfe49d5e8999b19)
(k 0x28c9b154a76a561089a6e6e3cd31518fe8693f490cd304a39bc648ca1aa14a4988a3304ffac98e4c4a349cf3091aa95258a1a4fc4e927d))
(k 0x3ea531f1ee5494e5199b190a19b9f6a4a9e7ba523ea4f0d)))
(b 112
(b 99
(k 0x399171d434a930c6716c439fc1648f82a02a321a1828180a2e2c9c4db0a2c347182a02a6851c1cff4ac082c182c4e927d)
(k 0x8b11e3ea1a7f9eaa32c420ea324c8f3eb049d041c048d4781b8c30147486a028b569b6af))
(b 175
(b 102
(k 0x3faec5395b2dcf74d443145195da2c73053aa4be2c9b6458c22496e0930d474a2af)
(k 0x60a8a5ba7aa6b14f3a4a6a7d374a1060cfd8a9ca2e4f5ba79a6a2749f2ecaf45cf3a49c43053e579365094e0c14f8e253a6aa69f460a84b72758a0b13eb04af334bb2851f0d))
(b 161
(k 0x14962a9cf31e65b823e9ed33e55a8babc29e1a9fa0e5b9429aa2e8c846d4e71285dac1)
(k 0x7bb0453bfccd31452576f341c4dcff519163f93e1e70b1e686bfd760a382c54a722dae20a839f5171b4a160cbcaf)))))
(b 102
(b 100
(b 111
(k 0xff1b47f22c18aff699e68ea4e475ee9707bc750e7682be368b25ccd3fcdf82a0279af4314a17089729c9f82a3a6b83db85ef13)
(k 0x619fd13384e72fc5fa7c20f055e9a65f9f6629ce414c58999aa70f73360a539467c93e69a5c5f9f6708fb629ce7c90e4b8871348b2dc65314a717c831197fa167392e6b5e99aaf))
(b 125
(b 103
(k 0x4345f13228aed2b474c52dca7853afcb78c9f2fb2327fa567ca3a2270d404f342d1d5da5c08b38c050236c9721c3feae8b28cb2bd)
(k 0x1166398aff27c7321c8f28cbd07f9eebd15b82a3a7bc4d16bb0e1414c5899e620abb2b2c53cca17fa5697))
(b 95
(b 175
(k 0xd72fcaf04bd5cd63f8da66962c53e4b70e14b916538ce509aebb0621ef393a52d595028ca8a7c81b69a391bc814b5322032f3dc2f8a245abcef29cb2c7)
(k 0x5dbde3a63a5d072bca49b67c857964993dd8e5bb9d03))
(k 0x1d228abc44e0a7fa56639ee1d2c7434fb2653157d644ccf720aff41d7a7d8af3dcd7434e1476268b022dce4cabc9729d8e2bd7e39d86066c363691a2e79a5c49886a4c994598682a3b135d96ef9))))
(b 142
(b 96
(b 115
(k 0x13d2a458d7e989019f9f6e70a7a28fa4c9029ea3a98a5c44dde8c8de4c99a6d)
(k 0x977faa5311f4db1b415f39699ce83857b9c949ce9789afd032c4cd03ce8a8ebfd2e10d27e7280a3a971291ed2e3faa626bb))
(b 78
(k 0x8a99609a6b109ea6562f94c481164a2af47399212f133253d5d8ff49c6368b134d58a0d789be5073fcfb3dd016081668b7d5357a14589b2a9a8d54d39c4168aa6b044154d1ab2440d13a2cf652a9)
(k 0x182a74cbe49c97e9d08ea0672bd27d19)))
(b 118
(b 72
(k 0x4c916af46431481579465eb4cbb0977687d9d2a74c97648902c1057a761a0c153a7b592fce74644354e97abd32f9)
(k 0x815e93f032c47694e5892e4fb4c58a52ac932c105958839dde94d3532799daf9))
(b 134
(b 108
(k 0x1324fabca308b5794e498f651aa4e70a2bddda9ea26152936051d5e91d08754946539327aaf4e74f69203ec6d175ea0f053fd2b374e71c499aca52c1)
(k 0x3047d2a4bb3b4912fcc50fa5d8102acc14fac14754e4c9a60c12ecb30554a32bd39c652bc34d5e36952769cea1))
(k 0x1c502af3346493e36adcbd))))))⟩,
⟨(b 84
(b 111
(b 168
(k 0x8b27ca753d373ac53bfca90f2639fe42952478ce630fb428c27f90e0c2871e46d4c53e14a69e4c6d3ed52c51523c9f25790e7f9b6b1)
(b 161
(k 0x534d741ca5a528bbacf33dc23cc64595f1b)
(k 0x24b0307a8b9ee9ba4b1d20675c548e83ca14611ad3f5938c5788e319164382da1c8b8b8f61d4af47cbc475d635a066b88f8da169291f8b9c62bca93e54d12757c7461496534b)))
(b 131
(k 0x23e3d2c4bd1e4f9254c71fc31d36588e635aaa40abc1ca7c8da4aa4a3e8a8498ea12829c6a5)
(b 121
(k 0x21e371d40cb12548d8ea1e9d633abce310e8f8f242a629f)
(b 160
k0
(b 86
(k 0x15ea726cf717c7f21c9f24a309268e90253bac456da94a0692833a6caf29e9a80bed05)
(k 0xf54550903babda63192647c6c92c0d012dc49e2a63a368fa1220ea505d8fa0e9b424f727ca929c958e854d349f24e8f236653ccc74a47fa63093dcf2eb))))))
(b 108
(b 161
(k 0x12542bad093d5292bca91765895f0d12583a1a94c0ca4a36849de869093dd3345d76136eb2360f45)
(b 98
(k 0x66c7ca8ae679a4aa4a3e42aecef0808f50d5da067941c6dab2938bb719ae3ca06a4a7305)
(k 0x28aa494658bad1f06d8baeccd34493b9cf911f2c5ae3291b33529428229c4a32bc8124c65214a72a4f223b253fd4347ca94051b09)))
(b 76
(b 90
(k 0x24aa50afc94b2096fb478d6689ef0d2f44556a6ba3e758f635cbb435155288d92c61434c53ddf74d0d1988f6529762068f7da2f01)
(b 72
(k 0x3694653c24e73ec932bcb513e68a2aa50fb34d1e8c9ce36ac46882963ed13ad512d4fb9890a8bc04162af2d5f66890e369464f8a704547ac4b528d4d8484f9eebb1395db454b0d)
(b 60
(b 87
(k 0x11b2f50939c47e0292aba9aa2a236fb35ceb3fd05a293c3fe9af70b1848ff47e9a47e020fba6c5501549b727058bada67f96a779ce669ae51a3f0d)
(k 0x9328dd67727c7f2bc235ce7593e49863a154a5e8fea7))
(k 0xba91f0d105453e4a9595394944988ab9d1e3697a4398a22abb3154a4fd340f6a527c852a5763b826f4da2e252943457a1a54c9d1f4951f09))))
(b 100
(b 66
(k 0x14e754e42e94e3d9f6849a24f94a1f7073e51eb528a83a128e91e9ca3e29493424bd2bda6eb2123f91b10d455c6a53ed1ebb)
(k 0x11e412946b26c2e94e3b8ce79852c1d1e591343ac9334d0b848da738671dc8f405f68d115848fe4251e7da521f684c150a26aecbd))
(b 164
(b 86
(k 0x5e8a4813ec75a3e5d90240df64f926712127d9268f8da59)
(b 106
(k 0xc3272042e9f64092626c8523d4a592f45894e3453642a1a5d93e11f5da3cd32154a71262435f6928c20c2d13ac671357a95)
(k 0x47cb351068c552a518ee47b341d4525888fa95095948fc550d38892bb)))
(b 172
(b 60
(k 0x27266a3ea5254e731cd72c44d9de6993e49a3e589024251f2148147893bed2a20a8f47cd331d4ab5)
(b 72
(k 0x14abb35c49454b1030a94e7a88528ab3469836cda24a9576212bb58c1423ea2848f61628f29c957d93e11d47aed1f31cd32bd4ab5)
(k 0x7da144d2040879ba95764d9f211ea54095e650bb529025a96295)))
(b 60
(k 0x15e2f4614954a84861468da42946eb17a8f92ad739c308aca54a9a3c7b214a3529ce57b348395e4f94e498535de8f5e841f028524c41cea1ca4a93a3d4a1036f5352ab5)
(k 0x4244150a0d14ab353735d4922d2530a94e7047aec9f38ad4479333ad055253947d4a949ce42869bad1f334d7414bb0bbc0aca30aea09e75185755a95982a94e249)))))))),
⟨(b 97
(b 175
(b 99
(k 0x4a9d4814a51b414ad38c3483bb3d0540a36f5)
(k 0x40ad49b1c44f1fc8b37c04d7ab3d1602f40bd5010e3409fd6a6fa849f0c21ca4642a364094a6fab44762a91a2e859c616a69204797a9be0966727ce380a54b7))
(b 95
(k 0x1014ac54f307b66bf48b091bf48fc249566a6e8b9e73f13b3e51f849ce5b92b1b20a0c31d0f292a0a5938cb77ea76a5)
(b 87
(b 163
(k 0x23a676cc6d6abd1dcb308ebf5092b4a55e966df0fd474695e9663694a8b)
(k 0x7ea6ea1af447e02869f27997450e1e8fa1a7c8a72d60279a0a0f58faf5fa81059435fa6ca76549c6a50717c916869e68294e6f85dd7b4347dfb1b))
(b 79
(k 0x2630b4cd3f4bce747ca71318787ed0e167f9f277294a99c6849fa739e68b1fe5a902528e7204bd58ca57ea7f270ad5e9c6739f279819ef5b1c7d438494b3b)
(b 183
(k 0x203371fb4346c8d9168fa4e7c886cfd666708da557a43a5e3dbfc8085099cd92ccb729c9510d66bf6a27a9f210ef523ea1c254f9f871c050d3fcfd18b094ecf92dca7408a1254a78d93ca5)
(k 0x26f0146cf34142e94e29d0252a37092dc475029f9fe52a36fd))))))
(b 121
(b 162
(k 0x7968a9666a19ee8daac3ca4643a561f9eea189e2c51f50cf74a9127cacc405432152a236ab2cca54763e8f122448f22eb1d3e4b14367e1631f1e4c73e4225f31b8484ac750913d0d0c5939e54a9f)
(b 85
(k 0x10d819f6a12b48195b013e50509dd5523809ea82a1ae301c9c5a241966588589a479434c75094a5684fd3e8518ea53e4cf44c24203314a8d6438b3284ad25482a963f1d)
(k 0x12a84a1c1c4a58492a9f2b423c9f3aa129495a0ff0113c671cd3d31c794a9034154a11d8fa55091132930c5414267598ee718fe07984a3a7c92ce32c4a54f847503010713cc250540d0d3e51eb5)))
(b 85
(b 175
(k 0x33b1c5f25440c5f2b4f53eccf415095ea1a3bacca926c8493650a7ce323a7ca1a80a0a11282af4a9565294349f36612569c6a7)
(b 163
(k 0x31e0671ccd5347431dbaa9a3a52bdc225f23c962569c64094a4aa3c19e3a3da660f26cd449d2f8957b9f206cab4fd47496bd479c6b3)
(b 181
(b 95
(k 0x8ab9c2b6899f9a28dc242b60a7ea9501)
(b 159
(k 0x8eab42d6126c95a2f92a7eb448f)
(b 183
(k 0x3ec14ef527ab66e9c6339530925647aa67dc050d)
(k 0x4ec9b294fb52d0939cab10e6888097d669d868c053b46ca538ce74350553ccc414b32b57a46d564d80baa984cecdf39cfd0ba55ccc4760a809fb531058e9fa1533b84d8da28f))))
(k 0x4ec9f46c18f03999367d89e59921465154148526d0d4786cc851b2953e0d95ec04f93f4fb31e472b))))
(b 157
(k 0x1b27758cfe4794ab53144f44c7e94a89a3a4e90931c95474390d6a546d6a9f)
(b 163
(k 0x2743f63631c956f94a478fe1c633a3d6aab1cc254255be6748c8713cfb5e8953f4e31e4d95a94ab3)
(b 175
(k 0x4eb7c772d49f18e4a87a22ef546d1d2dcdf27845d2ac72f45e2553e71a9c4aa168498a5592913f5658e5ec24b72b495364fb38d4e7f)
(k 0x1756a9b2945a94a9f23c54c899da660958eaf4e33f6c67393e52a9cfb))))))),
(b 102
(b 175
(b 111
(b 100
(k 0x35c8d9ae57bcca745d073bc74c14a2a2ef7)
(k 0x74a4ca11f45b29c9923c7b3349f1b42f95e69a0a24d3e9713f6b88a7b9d2828914088296e7d204c346491a2874c14a13dcda0da70a1a829ee83e563a8b))
(k 0x12b04767ed759952cd3a4a7033656f74f8b607e73a7d2e45b0c08e9fd670b578dabf))
(b 125
(k 0x4153709748448d2f1b22d767da969d9eef3464a347d2b)
(b 165
(k 0x86acd0728c57a5f2b3a537)
(k 0x7bb3457a0a256c5334b37baa429afb739ae1e7215d91e0e145a56977b825e36bb4152b11595bdd0708abcd8a95b9d3e19a73bdc1fccd578af48cbf43d6357d4754d3b4bd7661bcd671d))))
(b 78
(b 115
(b 100
(k 0x997ba1698cad0512181a0b073ed1311396a8a8da0e0f73744e067d8a7df53f4b5374560ae1)
(b 108
(k 0x99ac94662a0f033d4f741420a2cc4c4570a42839cf45)
(b 96
(k 0x83cc57d39d4547d3744c491a52d18ae9414599ea819f6839922370541d0344d2b369cf0d)
(k 0x38bdca741c3dd03708b295a424f507089cc67abea6f03494f53ed32829d218a95c0d451b54715f9ac161ab1))))
(b 100
(k 0xf745c18a2eb25a6f344ce70f3315ee7da069941c44e0679c8428b05648779ee969e69ec4d769598ae1)
(k 0x2c425d42869ee4caecd739c829eec308699abb70a565190303314074a5d42bb799eed31055da3e7b9ce0d781a0ae123ce76694627ce724cc31870551d0f2dcc0a8a69bdde6b3)))
(b 108
(k 0x9f4b90d314fb1c50760a067993254b6c3cd8a599a64ca066689f39d161c2e7315521ce45932f73ed0707b9ed3d11d89acdc3033d5828d28c26626698b328e8a7383dde69f28ce78e853175529d)
(b 96
(b 115
(k 0x25d1d39d4d21a4ba9c534da99053a3ce139e3a1c3032fd5296898bece74ca34e9)
(k 0x1fcd32a413e4896686bcdce69afd030a3599d24f881c8552484e92a52b39c5991669c353ac9025c758e93286b8626bb))
(k 0x739e64f956519b4a707bb255e6689910d73afcd33a423b0d799ea81b25669d)))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x20010300000000000000000000000000000000, 0x40000000000000000000000000010014429ca010040000000000000000000000000000) :=
(b 126
(b 115
worker2.1.2.2.1
(b 151
worker2.2.2.2.1
(b 111
worker3.2.2.1.1
worker0.2.1.1.2)))
(b 174
(b 90
(b 175
worker2.2.1.1.2
worker1.1.2.2.2)
(b 106
worker2.1.2.1.2
(b 146
worker3.2.2.2.2.2
(b 74
worker3.2.2.1.2
worker0.1.2.1.2))))
(b 180
(b 146
worker2.2.1.2.1
(b 142
worker2.2.1.1.1
worker1.2.1.1.1))
(b 186
(b 102
worker0.2.2.1.1
worker1.1.1.1.1)
(b 108
worker2.1.2.1.1
(b 102
worker0.1.1.1.2
worker1.2.1.1.2))))))

private theorem closed1 : ClosedState 279 (0x20400300004000000000000000000000000000, 0x40000000000000000000000000000004429da010000000000000000000000000000000) :=
(b 115
(b 162
worker3.2.2.2.1
worker0.1.2.1.1)
(b 103
(b 162
worker0.2.1.2.2
(b 120
worker2.2.2.2.2.2
worker1.1.1.1.2))
(b 151
(b 168
worker3.2.1.2.2
worker0.1.2.2.2)
(b 111
worker0.1.1.2.2
(b 131
worker3.2.2.2.2.1
(b 123
worker0.2.2.1.2
worker2.1.2.2.2))))))

private theorem closed2 : ClosedState 279 (0x200020400300000000000000000000000000000000, 0x40000000000000000000000000000004429da010004000000000000000000000000000) :=
(b 115
(b 146
worker0.1.2.2.1
(b 106
worker3.2.1.1.1
(b 98
worker2.1.1.2.1
(b 90
worker1.2.1.2.2
worker2.1.1.1.2))))
(b 103
(b 163
worker2.2.2.1.1
(b 187
worker3.2.1.2.1
(b 175
worker2.2.2.1.2
(b 151
worker2.2.2.2.2.1
worker1.1.2.1.1))))
(b 151
worker1.1.2.1.2
(b 163
worker0.2.1.1.1
worker3.1.1.1.1))))

private theorem closed3 : ClosedState 279 (0x20400320000000000000000000000000000000, 0x40000000000000000000000000002004429da010004000000000000000000000000000) :=
(b 103
(b 171
worker1.1.2.2.1
(b 163
worker2.2.1.2.2
worker3.1.2.1.1))
(b 115
(b 96
worker1.2.2.2.1
worker1.1.1.2.1)
(b 151
worker0.1.1.2.1
(b 163
worker1.1.1.2.2
worker0.1.1.1.1))))

private theorem closed4 : ClosedState 279 (0x20400301000000000000000000000000000000, 0x40000000000000000000000000002004429da030004000000000000000000000000000) :=
(b 103
(b 175
worker3.2.1.1.2
(b 163
worker0.2.2.2.1
worker2.1.1.1.1))
(b 115
(b 106
worker0.2.2.2.2
worker3.1.1.2.2)
(b 151
worker1.2.1.2.1
(b 119
worker1.2.2.1.2
worker2.1.1.2.2))))

private theorem closed5 : ClosedState 279 (0x10020400300000000000000000000000000000000, 0x40000000000000000000000000002004429da031004000000000000000000000000000) :=
(b 115
worker3.1.1.1.2
(b 103
(b 90
worker0.2.1.2.1
worker3.1.2.2.1)
(b 163
worker3.1.2.2.2
(b 175
worker3.1.2.1.2
(b 121
worker1.2.2.1.1
(b 157
worker1.2.2.2.2
worker3.1.1.2.1))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3
  · exact close_prescribed hq (not_goal ha) closed4
  · exact close_prescribed hq (not_goal ha) closed5

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2.result
