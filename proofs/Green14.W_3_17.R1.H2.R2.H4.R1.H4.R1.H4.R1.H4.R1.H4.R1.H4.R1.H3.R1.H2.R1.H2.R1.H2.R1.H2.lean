import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2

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

private def cellTable : Nat := 0x21b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac552a14ea652a9146a250a813e9e4ea71369a4ca612692482391a8c44a210c8441a08fe7e3e9f0f67a3c9e0ee753a1cce471381bcdc6b351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d0642e160a8502612088401e0e068301609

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
private theorem worker0 : (((ClosedState 279 (0x80000060000200020000080000000000000000000000, 0x40000000000000000000000020000820028ca188480080002002000000000000000000) ∧
(ClosedState 279 (0x10064000200400000000000000000000000000000, 0x4000000000000000000000000080000003cfb180000000000000000000000000000000) ∧
ClosedState 279 (0x60000208080000000000000000000000000000, 0x4000000000000000000000000000092402cca582400000000000000000000000000000))) ∧
(ClosedState 279 (0x64000200400000000000000000000000000000, 0x4000000000000000000000000010412003cfb100000000000000000000000000000000) ∧
(ClosedState 279 (0x80000060000200020000000000000000000000000000, 0x40000000000000000000000020000820028ca188480080082002000000000000000000) ∧
ClosedState 279 (0x80060000200020000000000000000000000000000, 0x40000000000000000000000000000000028da598490080000000000000000000000000)))) ∧
((ClosedState 279 (0x400064000200400000000000000000000000000000, 0x4000000000000000000000000010012003cfb100000000000000000000000000000000) ∧
(ClosedState 279 (0x880060010200020080000000000000000000000000, 0x40000000000000000000000000000000028ca188480000000000000000000000000000) ∧
ClosedState 279 (0xa060000200020000000000000000000000000000, 0x400000000000000000000000000008080a8ca188c80080000000000000000000000000))) ∧
((ClosedState 279 (0x2060020200400000000000000000000000000000, 0x4000000000000000000000000000010003cdb100000000000000000000000000000000) ∧
ClosedState 279 (0x80060010200020000000080000000000000000000, 0x40000000000000000000000000000000028ca598490080082000000000000000000000)) ∧
(ClosedState 279 (0x260000a00000080000000000000000000000000, 0x40000000000000000000000000000000028ca108420004000000000000000000000000) ∧
ClosedState 279 (0x2060000200820000000000000000000000000000, 0x400000000000000000000000000008080a8ca188480080000000000000000000000000))))) :=
⟨⟨⟨(b 142
(b 111
(k 0x54cb99348c8e92a7375062a54e3b9323e0ce817890f51deca69e23fc304d14dd05ba8f898d5469d06322f6bf13587b7616146d986cf442e822836f3288e9abd9915a3b4460e3ee663ca0dbc85d7ca0d1ef6183152824a71f1917f60915afb46c63cc5da3aa0c650ba9c842686d0e647786d1b99472322c63b8f23ad1b1955a988ebfc87cd44b88f319b4205fea31a227c87b449a1653a3fc7f884da329fef72f2ee30451f5f536e953859a21c41c48ad12be2ecd2114e2c108a2f4d211ac1388da35c996f00e37442234afddc9d1ad4c01cda990e211e6922919468354eb0440859166692048a22add46b46c64bd0f07faa88923c6a20440b84e35305dc3d3e27e5e991da474fe58e8e43e2ad126c5ca0941bb919136d12ac98bb57e204a094d4dbb485a8c869418caedc219c78a8c4f8d18eaadb2ef)
(b 159
(k 0x16f136d921a2735d272ff2ede2bf25e505ba504a089ea2e8b26e72f11571531d3e4bc4f672f128245ecb155d8a8c54c7282bb86b8453515aa92525f73a0c649c897a7e8228c8bad5e234c6394d147359cb945a97b9acbdd253ca7c5c5db962b0f)
(k 0x4a4e924a374aa8cba0c65763461a74c84a099f33ef15d9418f85dd061b3d23a4748eaecb2c34869475dd048ec8e332f1638b8a8bc455a7c8e91722edd8aaec98915559775dc35c2544a6a747f91574b443949beae1b313322ce2e395175d91d7f810b94aad8c58d8f4f86c8e522472f4045593598a9a5f6470d7688d146ff0e9468dd7fd34be857a9ac9ba66a29ee58ab461e16463a7ca08e58ac3465c8adce8237472d0472c5686bb24648e86ff1763646edf45dc54fe5bca4e4e474f8cb04748ba966e94091d17ef1252ed1cac7282134a0b952957ba5a231c2357e731db4147463c566218e26577151a22ec53d7f2977c36462fc435b2b313e555cac7252b7915728f19e8812829f90aee32d3)))
(b 130
(b 107
(b 132
(k 0x33c52c3c3d9154b8453f9732134f21f374f884d3d1a65176818a311abb8a8bb8b8875f915828a521221f167b26f313268d87b743285d3cb2e4540fe8d1359ea311628e52af26ab33488d2a6c5997a19353250494c3494c2515316504a0e2ddb32941042a334315bdc3e9ed10a492426026a79746a53c57c94cbf877325f532694f32887e1c26eaa87d3ef70b)
(k 0x86b1ccf19e524a4a6d3e243233fc146392324341252b313194b1d3e42458e4653e17290e6216692f431a649a4c54a14b4f10e693286546b3c2626394a8e1a29f2912934859a7c8c6795394c2c4a6aa1a683195dbbc9a8a3424ce4d44c9313dafc4c66acb06892e46cf28e1a50494c349ada48488d86c8c40cd226d33195dbb4958bf76882a354613f1714e554654f95551c3453bb4486d27b0f64c430c2cae53c85a948d328594ea6d9e26c74cf67690ca310da4b3c50e464a44fa6c1e53737a4c5423647215d90b12e194fe9f29e53cca8d12191a1d6622ad9146e1884b672e366ab3917e21cb645cc610c21aaabf3d95551c342599e21c9684b86c5d47490b223c5248e7f5e85d4c92d293551bd1abb0f25250e524bb2b845216bd19ea5264f60ca8946a6dbaf9))
(b 159
(k 0xd9246c718ed12be57c6a328bba58aaa7c5567226e622a73982afca9acdb2f91762a6f94d98e1771990852d66f9296bb8a91519f512f654d76f94f51986881d5cbd89692d52def7f4f94bbc2e34b5794f0afabe96ef2be57e7240c81aee937b2a257e7227e932b262556de4c45dd2697537c88a915afabca5cbc6648ad2d5f538292d25653ef6a9cc4a68a7dec9bd4df3392564b67255efe5ee9e5ee5f352a7158795725f731124252da7dec44955a7d4e52e9)
(k 0x4fca57ec708b94894c36622048ae3e32bb14625c9889a9352ca2da2bf28e1a2830d28331243195dbb411ebb77be41955e4a458e9f0f2aad91feb3408bb33219653094344aca7a655e204ae9957659c3e6225c8aa2cb116ad928226218edf4187acca88b7d0672638654f56a5d4454cbb90ee53e1f519485fec66582abda2e91e63cc7ca8c6ea6642484f36c86cb765668941494504a0b3e32ff1299088f48682bb7788f1f24560add292136cf828cf252af3fc94d064250c4d86563d1c2bee65ee87052872984b45d303)))
(b 124
(b 147
(b 132
(k 0xf90ce4d60a868438ad2d2f26a4ddf3214f450d1e11a0ef4335aac47aedf309)
(b 146
(k 0x464a6c3455c542ad1a7f10da6b3c86cf44092d46c24614a486798df541259493990d21a8d9e94310d4fd2d9e1768184e041ef2664d5653cd5d0c5389f55d04c9cdd9e35b412470b9e96316627d4355d06424adad1a4bca3435b845d8bb14740c14a99775b310675588f5d8bb4bd0e12591564690b9e96528723287419081b442ab12e2ca8f98aee126f1821c4bfa589f22abf0fe454f6bb6787b0f6810f6c121abd08d3b87940aee1229f230d4a19341ed7f7b0f74b54d549e8a9a58b4d2d35256a5d0433d4e164c4a2d04a0aa436662a4d2e3228c3c9ed910a94fdd45488d4e8f34b8a8cf286626c7232922ac9f8a93781d06420ce7b11ac12f2bd08f21aee129b)
(k 0x282d9121a0c5491921818c7179a7967418ca2af123a4744fd06321c44f9192188abccde8d2ca14b73379fc4fa6e9613f41097bcd7e3c48d4fd54a0919aea6e4227ced67837c667a84aec6794d518bb9a8bb282a3282406971514b00755edcd5e70d)))
(b 107
(k 0x4f4ff11abb07fa4953c98bf27b35b1bb45588728717908bf9c4c9a1c77a488995be49e95d6892f21b3d9a89b17632cac5d8774dd25f21419ac249aad24557676854e4454c5e92f922e3667ae9c98fc90903788b30eeab26c6c8d91aa2c58e4248612ed6292119f4921339212ed1964b48b94f95d54b1d0c8a134cfa2e3f3d877469fe9b7c8b323ebf0875588b4db65d3511fe4ad9e4d61217487cbc8fc244d87751cf5d22ec85a6c4d8194f72b3bc24126453bc5df297)
(b 159
(k 0x95cf4a08a7993a0a7e324ac4fb467a6b2a64f64236656811a247d465743d93555d045aa6b4b2429931d3e7fd441a867d54ca2a61dd9e57d0379a59b726b7b2824e6122837fa5cac45ede2ce97536cbe428d1e5ed2d23e47f6625e6a54e2b4b15547c260a454c9c5c4bc24a8cbe1e5ec54c4c4ba6b5588f5dc2454c9b1726a2363e5168214a70cbbbfa9d2df2e9)
(b 155
(k 0xc51f23e58b8f0f9c59fe317631f34bc78f935ef32beffbda645db1c4d85d0fef362949121a4b3df2d9282296a35d82e94b79a8d8a28309133217ccaca0859c858a7fb44458a8d2e3e50435e4c52e0b731daff28247e972b35f3708b6cd464247ca88a8aadda23f4382a3c62b64b28a3a0be612e9)
(k 0x32be4548a97cabeb788ae4c8f994af5514baf9e24f5e73122e7890976b84108f308f852e67338931958b7bcca9953b79847cd7cbdcbcba0c4330d60da4549b8f7982ea6df29f0f9bd92f1abfc1dc6a8d4cc84388459c6aa22d1a1f34b06d0428b388993fd544585d408213fa7d56434ab25e1c4fe27e2ef35eb641fc35aa435aad3e1cc225028b116474fea35f9350867f2ac22e12a72cc3fb3c29cee4082ec2552a376b442eeaa54c5dde48fa2b5522a4551f31146d1358bf0434795cbc9a48495387cc447a3459b450222c45c5c346830f0d155c26a22f74123f4b21f2f45ca38a951c252ee9)))))
(b 136
(b 147
(k 0x26abb2c652c4dd8d7723163919217c9d31f12126b4b103551559794f8fcb4bc941a592390a6d77054042ca02262cf7cc741dd9e26ca583ded6c6cf7c92117d39d2c47847a36aa19f550b13fd04a7630e6264ae4093d47a6c26ec623437a6c469fe9623dde2acf19ecb57719121aa97161454da6962fd2e0d126b4b45afc90b2e522ac55bbcaad9498ca49e93da594bb4cd5762749494ba9aec90b2df251a9a3445f8533f9f27329a536aa25e83431a2a6ad59f0d)
(b 107
(k 0x3bcd118aaf997a9e4c1084d4c838aac44a758b7b1a23fd3217446a7444b458b630498d6461cc923143f9dcca28ca92cda247c53e0b3d232ef11e29ea368c27263f0f96788fa68eb1deff29a5fba4c555935067c8459bbec70d43e625cc84d8c82a12c519633dde51c34e968d44819499192bcf8a7a7467b46121642c88468d3ca497b7f9d26909a999796323c5289926c8c24d771905d5fb4434995de971464667a4664217eab34612344135a25f4ca7f1ff359795314384e3c86d7ca0d3ddf25)
(b 155
(k 0x52c5f98e52cc58ffb1c8cb18f9a5e3c7fded332121247c84ded5659662e90fe8495f90cac61c2aec7418c881102ab4c5d2317471418cd8c8c9932e8f3d7d2c98cad8a424a6aac8ecc4a18cf11341b1c65feef)
(k 0x2fc45b1c4c92d6399c5f863e2f3545a125be42504a0a2c94b85de51c3484be48c919639414a4ab28323424a084d91c5c3bc65debb21e43d1e3e4548a99690f3b8caaf5594b31da298ba48ba3219e6d0ccbdbfe6223d1a31ebf4ad462bc810da1175d9b42242ba362e35c991f06b36c5c264da434ba7308d8ba3c81b190da590d14986dfd2f2ab5f1c31d30a84d3ccb231d61966a2eca62ed1e8ecc45787f29c3b88b2e86740abca0a3d762047ca1c7fa9d9f1921a0c57e2fe622bc47bac196d2bf7faadde23c3f884abeaaab4c5d21cc8907eeb0ee21b354588b2122762eb109a1024d2eaa546e10e644acc2d8ab2ccfe4d4829fc44bad1f3988911277031a744e81518699649d14b3891484884dec3a1a70da5974949fe25e3d828a3e16126545afda2c5))))
(k 0xab13e10cd2650974fb845ebac4bba41e652ea33125e455c252db3190d14fca5defb09f948f24bcef328b79555f652efbd8be89fa8bbe970b252d3119305e2928d9868ef2c6c17f8c10c1232d178c84a58d979cac869392324666265146d10ca27cda21cbaab78bbd8a33df62972b18a235036919e9e93d87cc44c83fc158a81b45d226c8c8fb6c94b78c943eddf0d103a3ba477bfd8f01))))),
⟨(b 167
(b 115
(k 0x4846a82aaf5568f2dc59bec0e6855f8c522ad54d87dd6d0f598c9c7447b8556a9097c74fb598fb55b0c87b4c2168611f335e8d18792f48468acc328f2878d6e62ac3da749565847c3d7254ca1c846e961b293d87895a9ccdf6bb0c229e222cc4b6a6184a4dcd630714b97c450a2c453c456e50c5e8ab5487f162a9528a556ccdf6cf0f6a18815465e48c6569233eab330cfa9cb4546b65469b2f2d95314b40cbc4bd87510ca2f6bb3cd0d0a176792872111e2eea62a74b1635567ccdf65f43034daacccaa8aac5ea627eb19ecb61ea3)
(b 103
(k 0x4ed2cad12f61a8c45eee2043ca3d7623d8627a61cbcbb9e5475f16fbb8d5526569b95f2aa811aa55546db312566eeb1998ad1034b1635197c74b79671555494d4588b0b3249640c9e0d54f222a7946aa6ef371465dccf2d0795497751cae96594bbcb6ae2aa810dea90955d895518acd54acd9d52792aa52d5b1b7165573e54d966656c536bf3314614711d5846aa5ab4b97beca28ab4593a4465e126a91b2dd2cc6caae662a43cd7e0e6baf4909652ac88acd16d32de644afab72d28b2f838fb0c37dcb48ecbeae47423553670fb549475516e2cd7ab1998b12675511758cde7f0f)
(b 157
(k 0x30c56d0b431765f5870f0a55d99ebd2aa51451d561e514b6cde8685aa4c492f2ab37879c2c513f2495f119499c4db96499e1cb9895e3a9f3fa18cf708a927f2f0b3b494f9fcdc679730d76f54cb61e5345592648cefb51762756648d9f892324f456cdedf735eac445a1e41458c855626f674f487ac56617a4acdd9ed3)
(b 121
(k 0x1370b315a2dd52719f8c348b4c48b145b8cf4b76a34d1a4ccc3da45bcfd3a8c8bd126b717ad90ad2dceecf918b313abb68ac4678a9126773542766ecf5bb6c5e8894b467cce162442edb6b519ead618cf589a2fb)
(k 0x9bad423e86a928643f6a57c4dd1f0f46ac42351e2ecd95596667b4c33d4a1aab5232cf5e84654b5511167d2c87cdc5949bb3df70b548cf152a3167bb95f5e9b31f6a91f6bdb79c46188151a9c7dc656230caf95b2235f48ad488a8643eaa55616a9152294a9618cf5b98b2cafb5a867e257adb11e33cc223d3f3b89fdace3d7d1a2ac55aec5a91ac32dea97dac52b331337093348a5e48c67d2c70aaf2f628956987d24469983224d32c889409cf12baadbc42d76375964bda2790bb4392f59a35534b18610252ecabb489670e24f73e6cedf4b2173754ccdf648c9ba54918918e6de33d12bd588bd9c449d4450d760b377e39738bac416acf8bb4e7ead)))))
(b 147
(b 179
(k 0x42ca194f1494338aa4528d258461d6b4111a73d2d533f14620461cdd4a1e4b3b6d7a58945584a5c44b12233707938a129bd9d53070b22c3119f997a58bb29679ab85ac4436e334b4b6162ac545534b9ba846a919296e759cf213f5ac452d0e78cd2e1614311123571be73d2e6e1736ad0460d22446e696cfcbfccc9588d16711cb81b223c32226a9e6ef4b24222397a5cdd52ad32a41cda484de2aebb2c8db618d51aaa328a6a8c325b3f519eef242ca2a6f21b387b2be1ef3abb176374aebf27f4516652f2e374de2cd873717647632d54694527ea323ad5688ad29c46acc61976932c62debe166d5a58a32c2a9a09cc3d8b09ed7630d46db32a57ec35906faf8b3166c3b18b31462ed675f9fad6221cc49b0ca4937b19219faec3c91d8293f96a8d62b9)
(b 177
(k 0x5ad5926f3b2ee1aa5de6f558a8f34dc39d5377aca822a51926ee7153ab89b1475554ddc5dd922b5530b50d2c2c66e699552b25c66f0f16341548296a9bbd545deaa2a66f592ab3b0cf70d055a42c6f8b5bbcdc29755518cb9baa5433f15a2d45f95a33d6a3757b559b8bd5061612ac3589870b130f55b795b2ab6f9bd04658ddaa86ecdf2f5954cccac8d25dcacc653f39da62dc656ef430a387d54b7ac5522c458d65419ba170716652cb751945243574fcbbd2cf6102bba8ccca967f126455aa3333d51aa450546e5aa99f4fc8addd62b9)
(b 172
(k 0x1572b7591a659d534115a2c59a564b0d7cdbd94b49cf41448c317ecf39c6e9ce7914269446ae4fca08b19fe1ca58b127f11a0d9d5215babe2c5dac4b2e242a622222e751d0573332b62a449a55ce56e12518b3d65ba32a2e6da2b5bb5915a60d51848dd1cf09b693b9ee6d16454acccc254a5aaeb2a1055afe96b68dd42559abab4acc1dbe2eb5956c8391556b0c1534b56a0edd1ae5f62b3f678e50d28a9b7da55632dcf333161562b2312d7afe4b9ec62b6a999962b9058b4d562a5bb0735cce911c28b919e6514ab3becfe8337)
(k 0x2a62a6c259dba3575954d9e526d2374b0d4e962c4e716edf0b76aad4a28b359e2258b3c2c692356aa6b68623c9fc442dce60cf45498b759b542cc9c8d5c499cfab1b3aa6833310b16333a0aa6554b7cfcb89559fe1c838a1dbe7f772665553d9fae45984aaaede9d89eaae7ed312218743669425553d5cd5c5c9464f566324c5ae49faa5bb3787cb46696f55cd79d83eac54f141dfa9f87155878a9a088d17755446beb91564457a244739e55a127655057357998cf0cf618cf50d2cb5ccc59ae4d7166536a25345cb9e824e4a6d2c56cccd70bb49ae51b8b2822a30917359999aeb117151966a093367c466f1d))))
(b 159
(k 0x2e473d5415aa995c4462c97c45735f2f262c6dd560e324969ed55958a5d045a9070db3f4093f9dcbca5c8e222b46594b296cf39547550f62ab2951c1c6b92f8ba56d92dc518dd22ea3569cad11762ec5da8c522ec839ec6d8db2192f94a8d022dc5494b5dcbc4992345b3d5b11b692f57ca0d545496624cad67c4497831d0546d1a8a84aa95524648eaa8f252b7176979ee0e0b35c9edb21b7410db6aca45c95350cac36d723746ad07132357cb194d91a822e6bf2f88af455483cfc9f9535dc4652223532cf0712a445433f95b4c5084a552a1ab891152e7a5843aa67e2ac21d52b3152bb689450cfa2c8c5c57659ca60e27f41283291ba52e8323145142bb6e8b559852dbaada0cbc9594197b3e22e1)
(b 179
(k 0x27e5b93b88aa4a8a546c86c97d88a867eb92464f6ae43c0f3672caf472a866e164a1a850f5495f2f50f5cc1c9f8545473f1a3574dd4247446aec5cca25ce7e146d1a5aa488879b78e1a5cdd5a2fd672a60e0a388cfc4687b1463fb6df495d444a8db5197d50967a8a4c908add195795c7572e72f6708cf5e87b1b711176d11465b8a1888a1689a6ae284508b123a2c4f2a3a4b44146d1a88a1a1943b3c8450c1ca08b37094b0870f269cbab63b11548d10a3569a4bd20f0f5cb34346da366a647434dcc95cdc73c8c8e9a22ce22222dd70d2d5a28c88e3cb1d9c49ab488a972b16ad15c8c32dea59ba43d57490e73491d68c845991d6796d2a71d51c459a3845596d5e92d879237095c6cd4d3d39e0ec5)
(b 183
(k 0xad22a23642b924287cfc5b8b12a586065888b150add72b311a4855a24c95d256e126b161b3c9588d5089fc85b21e41e642912c4319418b88d4a84ac85bf3f5688f1662c59e4fe832b16f2914230cbfda5632183aacb38b95185ca8d67246858898f1434b2ceb96c85bac51116e37d435f0a190d441b59e2c8a10736badd534319ed343e7e33c54b743680f27bc4aeeb2a0c8451ca4678cf50845aec58b3d7b2383b6ca58a89cd724ec5cb7ca889370aa55a52cb3ae42e6dab39671a76317259e97574fd1a1bf3f5bd62ad90849ab48e91d24d5abb15add15aaf8954296d0b932d45425063aa3888b91662cc55a8efb6d17351172312bb90b4c2a656db71688c75b2e7)
(k 0xd7266d91a299cac54c1c47642282ad88840a860e14226e3b8b0b96d95f4986deb63b113866634c4855659976a12462b31d2ef4b243233b951116a951a126fab44993b59cae484f623aa988ae657571722e451aa6fa48d5a2e442957509415ccac5cccea22847988b46838a8d26b9af8ad1a24455aa97085da74366ee33d6e89107408850d591adc94c1e86a8aa4838dd2665de46a30ce48516485bf5f54542b92322e4b7c1e5b0f6d90f28633d62b70f633cb7b78d91762b59f6f58941a28b9799412b2cf88caca0888d0676445be54c52d5a54e86bf0d7a9a82b1162f32a624e83118bc8452ea695ca5a73f)))))),
(b 166
(b 144
(b 167
(k 0x10f1fe8f21e96acc2c947579435d9977fc84618af6a863a9caf30d9e2bc3cb3c216b6c30995d95161b1d7e2fc4ad4d8b5715e1958613e7d13a51d32b36788508567d0c3564247abc5a4b22ec4beb6c390b1d7e16624d1f5117ec762d2c5b69252431d9f69c58cfad864d6488bc433e1e1638b63da421d9e31d7e0cf63afc478ef63abeaa31e5ba92a8bd15e3e461c3c30eaaf14c8f147e5c2483770699aa9772efbfb4d0d0233c478f943abc2659e33de22fc5b62aaf63da4588ef788f123f5963d56cf33)
(k 0x1251e23c47891d2aa5563ba92a83eeacaa90fbfa878f40ace9988911149397112aa641a59e474c5d54b4aaa2fe5b932aa4b53296aad9d8e444b48f1aad9ca98cf5e8cf7896163e5c67881aad0c678cf61c75df331476384c959cbe3cb6d1eaa354fd2a62bd7ec77f8bf28a6a6675587cfc5f865296f9296c5619472cf632e75728e2bd8b4b19e1bac3266cfaa8c355c6795561cce3a33c618cfcb9e71d50e963e457db6ce991338ea3e223e4bf14b29679296995094759951ab8b3a066613aa762b3c998af15ef3a59338e94b1e71d17e8562b0dde354929663153ecf23a23c4ac758ac37e87eb24798a13cd1e5653e107612ab215faec778498893f133accb53e51c1b67e995fb3c908c5ab9256c462c85570372acce8e11ec5488a1172bb10a5fb14b3ccddeaf26617da3c857e2cd3323b5779b0d8f2f))
(b 140
(b 112
(b 178
(k 0x2c4a3bed032a67dc3c7e8b1a98c5889c359911abcbc8798d5c925a3aaf3f22235355574b4c468e55c2b297a9d1df6444a3d64bbcc67f3326654c4ad86aa5a44bdb4a5dcc15399aed2f618890318733989631b)
(k 0x51cb3c94a3d3cb3b14b39458891ba1d5c3544dc1947588b15092f25eaf79cfc9f9793d93f11f47316ce2856257623632ee47cb0abece534a6d8623331625f43992c5ba6eba25c5393361a6c5354e4ba1e2246c4ba1e3e3545092f79a1c0e2790aea1aea6d1e51ca3cfc5ca8e3bd8b2f18b03048d9e4b0b094d1cba48c50d1df7330b9b39672b84e8e42c9e4cfa1951889631b57d2ca793126347858aec0d4f9188f8c588cc41be874b8d8c312e30e628f0d21a6f228b1ba18c31877d98abd1f2fa252afa39871199da42ec4aa5eba18a8714e4cc1eeb32f5da5c4bd2e1769799b0e2254c1768723a5e3e2ef2314797e1c8591191967c3b149f8a197b7c2c94750d3c918974fc2952f4b2c93f90c6c5d8755c9212b82665f6746e4627443a54a3a85de20d864444ccfc1e4471b48ccd5f55))
(b 120
(k 0x2643da6c9990620c1f6226ea6576106bb1fb6958a5c25d7a47df6909330cecf2664cd769788a9c9991f0bb7dd0de648c1f492a97c89929a27f337ca0c17e22a76783ebe5113749b4badc3ec4dcfe463f4a0bbe5e48e364bc196971b0b7c8e8afb16991c444cbf4b246c7789b7d9ec4d9f229d2f110f208ceeb7999414cc928a3df54e46d253bb3e42af1f225d362dc8f8f9b4aec9f84295cf2af26629c7e95c4d9ed5e26d6e4e46c4f7410d3695da5ece2672f4fc59e965a666fb283212d25742b8af99da52f1ba1899a5c2bd34a723a08c9eda52ebb8881de97a3c8c2ed2f2f06591cfca28659fc6d628f)
(b 124
(k 0x47c5dbe428a875dc6c29d7a0a5acd4d863cc99a9c3da069704ecccf6875dbec30d0e266f221c61d8531143415d8c51f7330995da664bd8aa78ec444744cbcd7615597bccabc4586fd2b21beba33e9a5067a4f6628f85f54e50d045da6ca2bf491861bce5e28ebb99c7622b7)
(b 110
(k 0x12f24651c7c98b5797bbca392f1698ea9df24bc8eacd8a43c87cc44d8aabceae59cbd771128653e4642eae4749193f87aed1e2872559bec4468e53cabcfc58d1e461bc3cd07571113d94b58ace5efd28e8184cc765e4959e25e6910f1162c842c65a23e22948452427b19e23c53997064a68f1108f4bac4c5a58a5a7496a547e8a7949945da52445fb4715181d6c2ce22c5abc6cae8b3d4e5e5567e11eb7909212aa1ee528715341a542a55ef37d96114e5bca6362dca714eb314e7b097b0947b48b75a5129b10624431a9f3b1d0f625d664751e0df6905da3c75064daee2333)
(k 0x3d99188af490aec5d8b3136b10febb778b37d895236514a3d2e46b17e815d7a2158a9b2821563a598874daee229726640d6615c929de4221c81a6c90ca4819238e883949edf62ec5d91d0c6bb7da0c408672648da14ae9b88892d04a5c6c50ccc90da44087b0f7213b89d41843a6566bb2864965e2ab4799c75de14b58aec88b14a3c3c58c8ca3859c46471b7eabc4c5765164215c4dd545dd0c8dac5de26c64aedf626c48f52bb1624bca3c8ca3cccaf1d88a9c43887538f64941d94188a0cb4a9e524a4b10554189724c463a47420d5eb1445fab7)))))
(b 146
(b 124
(k 0x27c90b0c48646bb1864fd2130e864bd429927e25e66354ce4ccac9369f246c95e8a729333137216192d2844385650e553dccc3cc8576fb)
(b 120
(k 0x11516225d7a2a4bd5f941236593321de933357bbc678875d8cf266a95f9411394d96467ccd5efb272136afa099f1123a162833999e26c272a999a0e824fe2ab72667d823059667c17d9ce72a883195c2be8eef06357bee828f)
(k 0x50bec5f8e62653650c889dc4ea0d5f211f625f33889039885590c742eede3ec52df7459194327eef998a8a9c2dd42a48af15242d42778fb55e36bf2ded27b0f62dd4e2dc88bed06bb21e4cc99d0dde42ca3c0c10f12bf7d9412ee229b988af2c28310ea70b12ded227c2aadcb0ad2af41961287412064c45866743a39338dda57e7b2222374b17f69099b4a1e865e93327f237daec918a913377d1ca9c6e86524aba64624ae7ba88a3cccb3c8df69b9094714e5528f251175f96158a0650cb197a6426cb6a9c2aade668193314f7d97c44589438b8cbabc58a9e6629cb1ac65eef24651c51c93551864dade76eaf1199bee3acf)))
(b 137
(b 116
(k 0x494948894eb0e63eaf33141a1a529287ddbca188ea5cae50d7eb6d7450c964659c44a6caaace5845fca72ec7166639115096782db45560a5f6624c6222ab6d132bf94bec17755578b0a0c29a9c65d32bb88c74b7911a089994a3b4399d1c92947a985ed06ae55c55d32ff28f25a1c0c509411b790e1ec620c9f1632559cf20cb8711dc2d1cae951a094392d2d326155d506ae59c51d8f212874128618f47c4ca4bb85ddfe8f1d9996713b03252870a78ec458b2f0a14a9774492332f330a197962999a68f3f17a4c52a3ec3ed0d324a58a4842552e2c64ac712992842aff2e1e6b74312133e09918bf948b34ebec948adafcb6abe4351a59832a35b163439f91528e1dc3b8795fd9f12bd3124a72e05295b3b1c988bb888b34e8a09e57afb2ce2f43eafc9eac6d225eaaa0d0e671b)
(k 0xcb176fd14b2b623e971b17daaacf33579e45b8b34943ee83335791d246fb2ce9126681aa576f31218d899099a8c6c3ad1e823ee2a2431f23c8f9cd5215432abcb11f6a95dafc4c91dc391d23b2325e91ae89f945a3d8e4a4a5fe25e4fe3eaf454b48c7a5ca63647c3eec22fd8f291671d18e2f4aab1e3f0515e9fc566697))
(k 0x2dc9293f1f7333a94f48abc5493f4c8991233f7e8a724699a6491a66a97daec6389f1371123afd13e55d4256532c797848e86999f855543232fa59ceb337d831e5ebb6495518ab324623abb97d5ca99537dccd86dd)))))
(k 0x13346c97c0c28c4751f51a9c2bb5351b0cde28f7d2661be5ec32462fb0b99ade2218747085a3a8d9614b11103ae863a1e22b7051e06993785dd1e22a767bc4478c91d4658a35ba445bb15e24bd3308562adc63a7d9e13247e722858f112064bc42b3e228fa9c8193da392f538446ca9963a3c91941a19417da2a31e2e4d6069f5dbcc9c88f4a8cf1eea35389b1461e636c9146cf5e8a3136a95c888a9c5487b53d448d847a1e221bd46f1096a74f640d36fb618a92969f12fa1a9c6187b33d4e2cb114f8714ebec12d7a4b4f66187b4f9031ff1b11b5ed4c3c877428b93ecbc1e54e5f5729d43a8c4d9332735d1f74b2e50e0ecb94f8430a43294542d9caba0442a2e48e06f353a64a38bd2649db392f07b5e969259533984384d9c7dbcd4e20452e376738a3d76f9))⟩⟩,
⟨(b 130
(b 164
(k 0x36495cdca18a36cb6c13749678b129eb3a68d5256525ab375c86dabce185969143a4b3cb3126282b95782455f375ab567ee31722c6be0b1c2d455e3342ed1eb15e86da741c66f3f0cfafb36862a46a8b151b35c31b21623c50c2e5615b450fa56d24a6d7cd30a19ab13b33a4ac646cd11a52451d7d62b98d8d3176b9292526be69ac5b22c4a4b3cb32922a5aa205674d13633d9a13730a756a2356e23452a748159cfc53d670b16a355462848d59ae5c727)
(k 0x123213291471b172335c6173371f72b19ae30fb499470b16e8599b0f9c9092aaa8c6e53271c64f42ce72af16259cf22d57341272d9919590b5acdd453aea28c66aaf133d2eb298d90b1aa2ae8a5a4a4ca55b1b17211e9b2ad6a64b8c2ad9a23d3d19b4552423e06a4ce55e156524aece536575ab235abec2d6364e5563345695566bee468586b10e2d5aa691567b1f6b15ca8c3593d16f5cce5460d7751133955b664e45c858b90f6ab878f3206a90894dad4938a50cab1669555ca8e46fb064acc5aaae1ee32463d87b949170e63ee4739217295190f0b99cabd56d196c14af9c5a291b8795d07d9e56349919692d25d557410abba969bcd149f9698b9752d2be9696cd064685d264e34c2ad661570f93b8e5acf))
(b 175
(b 127
(b 124
(b 184
(k 0x2d4568715ac54aaa3e14f5ac56eaa90336a35f26f3f87cf4568ad5aa3e62e1f2f1722fd462fd520adb3b147b29e59e5e8d6184bd5b5d25e35783675a96709bbca34a79ec61a4db309)
(k 0x4f41eef30b1522aed22a5ab1f0f653c3dea6d232c6ca2c2d5167bbc87b33aa32a5ab0919e42487de536558ab1a121ad452e36a92ba46c6b5662957e7bb4b3e8a2cc8daac61b567a59caaaacae88f61b563f05155c89552ab511552135151e14a18a933d76f2515552aa59f0a59d55ae9b36916a4ac43d3465d7415d6b5551846ad45aa95b3794d8b50b69b2966b68228eaaa916616db25543bde546cf558ad1672b8fb469c2a911a294a5a369e2367eb56ac54a58ab1ed9e3865e4fc2af533d1872f8790f2f32f8592d2ab1b25e30c9ed9ebf0f8282ae0a8d19751b22cf16a5759e54d9cbeb022e6d33d2962f6b5afcbe3e2bb550a1aa82953655d559f7516a2d53621d4154d9c5c8ab628a11433f5a8c51f68d61d2e2b49))
(b 116
(b 168
(k 0x2b47faeab314628e1228eeab115a2b59a46c2be345b87b519deea46e5a33451ac6a245462a6c45432af29c8722abf2dca499f1d8574d9753dac6d29d2de7f94dbb85194c32f1b29d36ea4555533f4d36b750865257153cb6d2ab046d25362fc5d76b49b491510ecd26cadae8432ba51a9c93968a7087a58a45a84316a69cd88da5e9c8495d8a8a3badcea2c3)
(k 0x5d48585167e8d6c4feb330c10257057ba881c2d16161452b941c2dd6d29b13629c87ac67e0775aa6e1626d874936212d3d8856c9acb88772bd16ea5141634187dd6922d35550458cb712ab29a556ba5545af0429e144ed76a22ded2644aeb0c1fda451851a953a6188d16a616a2a32aad985de5365d457cfcaa8b107f58a6ed22d42c6ab7516b4b9fa74578af11ab5aa8b5b3c2c3a93f0d6a94394b4997558b0e922974d27f5530a14eab7528a0a775aae24a181faa95509bb3d04ce29a5b6c96f692961dc46846ddf926b15515a6eea136b10d6af27e416ea77b4d255715))
(b 156
(k 0x8d0d997ce4a5ca454846d2d72365871d15225f558e8a99489494c7710ea9bb853296424c2cbe3b512a6336ef396193d27b3916784ca61652c9e973978c314ab5a5d245a953399fa8c4bcf62357e14b3fcfd4614cb9aaa2cc8fafe973f21e235f6b9548a315151dd451c544f51f3961b545f8a1649670d34b5a887afc8790f399154ead67e284b3acc384e2648fb0ae1c4fe9e9d4b39395187fa4a1c4ea34d211f4b52ad61610c34c545d62a42e72a30934788d2ce7b0d2a39ceb4849699696994e1454a2a4f54e49d25869b0c3a78c37d8b59f8aab242759a572c4968c39fa367a1dc9cb6442967388ad46b0e5e294c285ba4a7ab3b240aa57a4b0d36474a59776497355169be969296146cdbadc497d2469cfeaa1e50fb395c968a35f9552534b9fa34d7ac552ab)
(b 164
(k 0x3558b13fa7de42755eb12f64fd4a5545acfee62d73f9b9555c9494dc5ee7e6153a4fe57555597318558cdd66a913a2344ead5aa50d562d447aac2ad5e1856a64d04558b358cdc3251a2cd6b5f4d8879f464c5adef5eab0fa0cd3c9f5564fd73411562ad1a4cd625ac30c3e7f3754d9c536bab48b4943a6de5365e6525d4c9b0c5d6f34d8e8469850b0e6b908d50e7ea90ad46b0ca788710e519fad5aa2d4aad245f850ec59a2d67ea927eb7155b8967af96723775a78a49cdf62cf4d1b3552d3499fa35574b16a2d69a2d5724ad8709)
(k 0x9d0a1dc6d2235862c69aa92062d47fa069a29aff5595d207512a48d619734b29a546372f27e5a6062d6165a4a8bfc28b4327f4fa5c6c2ced71c2b5a0c2e522dc2e7412e72f349675bad42d6171f13f5a8a31559faa6ea5265f0f9c97129ea30ceab547391067069a3840f767ba97e3855ab58590f5cd06124bc8dae4598a8b2e9a5d5565caa4206a34ead44991ba8b0e3ad5)))))
(b 122
(k 0x6945c9ec3ed578908b519530f74555de45ca93050abaa9f6235ce28c508aeab628bb11aab5cc54919674d9551725555b0b978a516a2f686a111a2aecec50a3b39679bae61339)
(b 167
(k 0x5a466a3c23dab3d1f62b5762a47db3ed3451925192a568bb0c996a3c62870a1e5aa3668bb12fb7a3ea35c8a97dd24a28adb48afa26923145d8cf15279146c52bd5459cf343292e16693f2b5722a456b3cb3c8ca2d2df715)
(k 0x2d438b148b94184852ad5525e42d6f269292e162a245a8b5156c9858a9818a922b55272e162a843f89ece61652e2a1a62e1ee12b90d24fc2484154a86164e5051464de97152ce2fcf6355c3097391f08f84d04b3ce606ad136524b3d7552153779696d9e8f3678a925f492ee594a4b3e8a5567b052aa40c55d0466a6ece5567a2f4a2aa65f39858d51565dcb42e2ab64d14ae8bd5488d1428f2a6a35d8a911ab9156a8a85933917a28d7212a235721bd42ab64d0612079aaddcaad047385dab42ad721a55a7912356a3553671662ad7e116bf738a961851aad9215ad55d8b92babb1cec3a4d2c4589cd0ca1943a29c75e4e65611ec9172a3a0c245e8ab668a4b25422fd5a2f29b15b4951b3e2afb))))
(b 124
(k 0xff1498594355a845587b53946e128650d364f5562cc499acb49ec6792b549c99eaae823144a8db3dad4678cf6686b54aac2a449b0cd6b9a48cd1495389db154624d72c325e4ee7eb527e4dea2a99cc3ca5951498d1878cf2a5c31b)
(k 0x11b2b64deaf712bab8d34948fe3fcb640d3a5185588d68aa706b72361537729e9d7f85c88d68c6d5f4b29a34487b0cda2c6a62c31b57cbc3d861edc54ae45dd3f9ece5462744ecfc4f54e4be72c34d87da5419da66067f3d2ae5f4d630de72f5586d93f4d8d35595b1375130e5f0f8581ad6b2f4a4b315257e96ab8f94f2a651e1edb2b74b151bd9525458653c5caa4615e6c318777a48c5d2ea72f8ec1429e922fc53a6c4e87353d242c702ab878b10a7b4853d442c6374d14f69aea969d1ae178b1218c5136a9076b14986309e12f326712631a8d4ec3152219261ff4d4a84313693a58672922c6e22b16e2c692ff53aae3acf)))),
⟨(b 99
(b 130
(k 0x811db193c6124438d6f6b19e42c90922b4d1f323466de19ee93b72e6503e51f631a923119b5be4ca8d0924c4afd051e2d5a22df472935f9194111a28d6a8116a1db31a0a3cd10b23cd664b68a53c50692578c807149829472e8af5ac8c468ed7996b414792d688d726074799415a876d069a8f0797c85579c66f617baacc498dcc67898defb64b727471da23ceda68ed8ce5c21a8faa9735ee83af1fe0b5b9ba5a22ce336f18e1d331579315194d2eb3167e3c76941a68ed18e3e5dbab98d7cd59491e7c3b38c5eee8e2e747d79214f4e1d9ede164b4a3cb7d1426cb6b3a78d90356da43136b3c5be6bf233292357c8288dc7e5c91868b3f1f47081919eab5466971b1d24551e3e48abce3241460be467905297ab74ad47c9218dbce4703)
(k 0xeb242f330475905749e7011aa1ab193044d85bc7586c559923464c163bd47c91923e9a154f20f61e2cd1a43440ba487be4ca12d6196b68dbcb9d7c2bd86a38ff5a91a798b7102688d54797c679c49088fa094f7fa9c90b1c3b9313d7f898a6dd37b0c72c84dcb47fd7e7a1875f90ace658d8b3d04908b75a91b29b2ba3be48496390bfc848af5a909a3ba6060c140abc45adc2de621b43ba8c9e9418bb842d8b54594757cdacf6887323e54cc6a361a9c46ce28c937b3851a9d9e28d638bacd8aed))
(b 107
(b 111
(k 0x23226a9b68bc49889b68ba413f1528de2538d10a3a0ba566f51219899e2f56e1469d0bed10fe465dee113a48cae526622124d0b65502a8b68b3d4e1cc2dd16252770ae8151b4445a1ab38aacd64277cc4408d1b18af32c8d7e48c47adc28e36a688b4366259c3558e468ccf4518a4cc48fb454ecf23a3fc67b461a8cbbd66ed1f2425da5e921116cf15181c24f526af109b878637890d242ed3bbe54e16d211370123a195f28f0fe10d1eed0572d9da771028b518f90aa28c34be4e216d1a3fcf47cc5ccf10e5ec378d42b9352e3b426be51e9b47566dd)
(b 161
(k 0x11510263c4c682a3598c786935282e51cb4d09b5189972b460225c5f826a6d2ea36eba47485926ee926f15415360b385ba67233e1a2a44c61a3da9c1a94947a8c9ead245e1ab30f65e897408b346a6dbaf90bf59846acdd242d8e28c4da5c8d6ebd4345461a2a3c8840d04a09ba3fcaa9d4d0ba69aa31a25069ec7cd44e9ba506323274198be6ce5041d682434aa9d4e9a6a8c4e8a7d05a250663352562c74f57e62f97289d126dd14e2566751b4612ed)
(b 81
(b 205
(k 0x86cf457835137016786aa2af9598cf102f974b94385ca43632c703508f2590e23d36b37cb7481909749fe3753731f672076910981b9457a04d11fe31e134fdf881232688cb4fcb92306751b46deed)
(k 0x1db4f08f728a96e86965dda0b6f9152dd05d6a89d3bbb646171da3b4ba3d73e0baf905da7bb77e39434bb6de25cc7166f52124f47eed10b217bbb58ed9bb97560ef136f9a2b3c918cf85ba442df2b302bc1616c70a9136b37cb74a998b91bb4918c5daf7eb79ea48d8e47ca7c24a7c35da53c3fd67bf6ee4f863510d1d2ed518ed579014d923202b7246af29e9b31c7cb75aa3e448dd2ed274c626cc6bb4679015f82d885da3e5baa340903246312e6490f5408ea8692c829053b6826ad0591ba49b93791937a191b15e42ed645686e5dfbe5663d486901678e91d3295988296d36e519e2fea23d5c2828f58cb1d3e65))
(k 0x69212bbbb4678b1935da81163728f91668176c64b189bd8c69c989b10e4d57ea340b744f8e91d39f10ec78089f25221b01c7bbc15f6982ba5ca0d44089b4fafc72b85ea6e8af29ed10d133adc7489712ed1598d11c26751a05da4dc74a048690167874d148aacc2dafc77b3ca188fa78f9b3c1646282cf688b38c90d70b9433e46c706a3444fc8d7e70bd4538e10862cf82f951b76de651ba42cabf6cca50ef633c68ba4c72aef514edd0ff5b891a4cba68bb69e3b4353962d12e4148c9653e651ba918ed6886aabc72a7ccb4f2463bcddb1cdede3a468bd47c8a725290a7d9e34410c8ce7c2dd2e511b9499f8cb1c3e552dd2be5dc165bc42247099bbb75679))))
(b 155
(b 124
(k 0x3528747071bd8f913a50c9b1b5fbcc2c92390a8250d672434b8d8ed7f88b3822917e43365d2b513652c5ab3c4f841538bf13aa71369fe0c853226c848ed6784dbce972b2f23bc85461f2b56c92111a9b74b1459de62d47cc845a88179c6d462348594b40ad5d2a9)
(k 0xf32824c44ca7c486c630dde2de56c57889974afc518c77488d09a3924246d46778b574a05375492b35650c9a1ff5f1ab4dd9ef631ec6b517e1344ddee36f32beb587fb1ec68d4c88d484a0d9c61923b385d90a56a309a48d4617f3190a642350267967599315fba45f881a68e18c89b1fea329c4c498e4f17c328e51dfe556cf7b15e5466eb3d8c98931c9cad86ef13a27490a3cc37f9c32cfab233634689d0ef329546b2836798add8aed1da3b51e2d4b7c6e468c88d2334711a6ac57bcc4367247371aa3cd4652dde535d28142d523cc4696e4556b4d11a1416aabde6505631ab4b5ac64d5c2d32e5))
(b 111
(b 195
(k 0x27c98a8ca723a4b498c758623731345d2b311e0f468a3d4622d7e1945d2631b136d15991b06a30ca33589b11aa347ad43d636a72360ce624695f68acce21c41dd32b523a28e5621f6774accc2dd0e9166f52b9531a23461242470c6f86652ce28cb32b8b516e65468a370807462a768e4c5b91b7091d14f0968dece21745789db38d18ba12bf146b50a3b391d68acd02ed)
(k 0x474578f128c91ba602bf1462f461abd363447f9416893566ed05049af5598550cf9691ba0acd4659c32c6cd15ab741353621f31748d1136a315ee923a30d7e1a29b74acdea3c422de2a308e9d2f44c87f5189367ad47c887a6dea13731235d243c7a8644d935a2b36e8c30658da6ca2895dbe7a13413532ff3464215e078bafcb384debc3b329670ab731a31726acdda41468ba46c93d43d4626c5389b90a64436964363690a8c4db65f222c43926b32029b27a21e1ea374b747489b21ea76e87fc74345373d1bb0f59bd459ee62377d918b503d5aa9c46dba61a8c5a91b5388f51877b0d6646d9e5b8c31a2b314ea31a2b78b8d726344a088dd078773167c9d4c9a06ed06373d0d321186ef186b7242d1bd8cf1a28b116c319eb51a223ac377acc544204af3d6e91f61a8c4da3a4961ab732bb4e35f))
(k 0x43c3c90f5bb9487bd487895c3ede81021468f90caed9b8639b48d4c8bf21ac7059ad5ea166f921f3148dd2e508f7490963bb43556652d8e18ef51522356ae92de4c61eb37290f1a2bf2f645ceab52a41d50e2a5a2b3769c69e3bc9ead4a5bcc9ea2e77bb4435463c60224c8da6454bd4a3146d176afc828ca3b51a504a090c8b246af5a8ed16b76882d0432abdd2b51d21956645c96c6ddb470af748a0b45670fa783d17e1a2315adec3a5da235aa0e2b5518745f86cc655e46cff3456665b7b9502d3))))),
(b 142
(b 91
(b 132
(k 0x4f66a971161c53b0f18aab0e24b61e23d3a5a456e1e7f5593385aec8388bc9e8e3de6641e1eaf1155596925e9b3deba2ac4cd8b5d3893d0ab4c8e6c522f0b4a93512f62cc50b9384c65ec513162d660ebf)
(b 126
(k 0x2ac53a8c55546712469b434459564c51d4d949475764d4a306d629c4a09e13589a9bea20dac5c098c62a6dfa1cc9baee1b2f0e61c45dc75462ec9796f9ab05e3171363f6a248c9ba090714e69a2cab988ab246bb8a8ab27a4ce3efd0c120eb160483a6d8b3148d46f7)
(k 0xab119ccaec988c18ca6c2aeb2555764663a5848cd651d4c5372f18a3ee8f2128f170a34c9195d983133629c45dc6536141a8a8c51c74608811469562a32fd2162044e86f51a347f1567162bc65e49c4c8bb5fd1c4c66ef32862bd6610c38d54a3af57650dfb19908f318b0d182fd18242e8ef18bb2c5893d455564f56641c8cc85e231428d630d058c35562c5e32f16626ec555c84e2434b305da3bc62e3045be5e5f1822ad8a7126628e7b2709fac8c5048a3892976def1286acc54de2ccacbc5131923a4cc98cbde3074d838ac50722c62907a38a7c1e62ab1a621aab56c41e673162a8deed9)))
(b 106
(b 119
(k 0x43c25596b327a52e3a465598a8a0c643db0e42bb0ff4594b28f215dbc4195166c8af11abb107a3a8d86f7)
(b 111
(k 0x3115e2327f78b7c61c9c208df0f16f9072e0e64918947062c193a345187f5784dcd44d9fc93a8d828107f789822bd1a591664c5461e2bb21e4c65e18aac93a8d321cc5dc9c3c459b0c7f0f4685595f4da04ad95b8da8d7a712d249e6a24ee98a8c32831914b8a881a3cc5e228c53d15999158c8a335bc6b21bc0d68d4dbc63a202e986857b0ce92cca37ba24748b307361aed011f8ab13d878b3988b3242bb8eb0c5195b87ba4b61fc0d4ea46ce2a35e8a3708b3082464a387318cc60e1e5322b33138a6c238618feb21e53ebb0f21243ca64369c4389cc62242a325f312daade295)
(k 0x10f186236318aaac6187190aec5b9355dbc45791f0e2c39e8acc7e1ee928249c93cd46c8fa38c55564bc979278aa42cb5d88b2d64c62a45546e17b90d13193aad662ac879c44c66a2629b2ae6664e1f277493522ab74bc4c60f592b70f3842dad6137338ac65e2c1)))
(b 100
(k 0x2dc6aa34b5186186658dbcc9ec3c7d927468d56c9351246a964891d28d8791f2364be664561ed9266e95588cd048eb65e6c101c4e63f6191b8c891b547e86a9648ac9cca16424cdc3bc6ce2365130f4b893bc47d8930f4cd5646c8d8fb8eb65e6b111f6a838ac458adcf7878893dc53e7a715ab4c2d94623c34602625469ba0a3e34487a3d762ec98a255e788af11b15e43468d32c707489944769e3f4af24f0f8d91d24f0f68a248e91d4b91d28e16d1b0f34e364c469bdc87a3492951314a9313390127ad38f86f7e84696e5e24415cfe3dcdf5d162a3031a5c7e434b68d879c5862344092f48c1c978fd396910ce818d855bc4929514628d6a232bd4a88cd0498bf522469c596c5)
(k 0x16c62cd49893318b0f518be9dd56fd21e11afd16e16e6548aad8af1071628ab7e90f2c5ee27ac55d90d23a97162f32662b26fa88bd11ad39e97623c972624c4af3d868974f5eec551890bec1c4de16d361fc989c556c578b0c5193d182ab0636294d26f518b8a6cdc2348b92ea2546824f9ea8c27e824f4c5cc58a9b7e8c51faab13e2172f9eaee1a22c998afa8bf462a6341141628af7ea8dee31455ac44c5f662a348e8915d871608ab58cbc474bb62c5c9885d4f9f61231915e2be233162a6de2e121a46682504f39091d3c491d04798bb8cc85222ec8c91fa5a348690d51cf4b71f63f56b21698711a65a94128d2f0f0eeab1ee0ca9125efda08df7891d51b847e88d78c6562d5))))
(b 157
(b 132
(k 0x98df49b06dacccca8822abcbd9b65e1b643472861266e53cbdd1d122843b9232899350cf4408cf272c3448a1cc543474cc0c307473c959bb89cabe1648cbbc3c858c1cc52b474cbec5792fd092724e2865fa19e94f87893a868e40418d36a30aa9c55628536d90a155c7c4bd4628c2b9cc2ba753626439a5556f12824b5e24e61ebb11a20440a34ca3dd12af9889d25ef12f4a892dac8719cc3c44abd864bc9789bacd444a93957d1e162bc9d27a3c5367ba24a7a4e0ef279e9c646c5)
(k 0x13e26ac1143475dc8450851a34b79c89928331133190c65056f394583c8aca3d32a1099acb05363043e89b50a65561e44d9470b26626e3253c4ad1df6262811426d0a19f68f1981a644cb4c4ca3256616c15d84915999b05be27450a4c2baac4a8a1228a170a6c44921083592cf47063a8cbe6256493c8440cbe162042bd434791a8c9b94f11a57ac857cc65ec112a51c608f3594d96308185d1e422042aa54919c65e992b249e8e4ce46566162ae32b762bc42885db0e8e2ed422044caec8c92350a7d8225451a7c51d32bb6993112d68a8c4bd474c9470e2532dc9792da3a8e6215ca3a644cabe46f10c62042bd17ad1022051615e654985d55d556b0a14593d40a6e624e646d90de102a3328d90de99102a3448991518dc3c5661f2f38b0d8af7))
(k 0x10d0b36c8fb67bcc5b9363fd3226289609311551373162b64b4b066a4cc4cc8c2dd8b69099a9c99c658a9b88bc4345824dc4dcf491ccd8a2044099450c0c4e8b4a6d1250b14818a128d8a71a594727a9911e9ec0cb39311027199b0460889af85194b57a3462cca1e55e9b1d8ab22e811469b38b16724f40a67a4f4b3c3c1dd1e6240d0f68a6c46e7b0d0fa1f67a032c14c851a658a4f542ab9388f2843c8ab4cbec5591b2aeb62ac1e4e29b98b152ae9)))⟩⟩⟩,
⟨⟨(b 124
(b 184
(k 0x4bc39c978a16daecc93d9331734b176dba4bec40e4648d1a6665ed110f5a92f19f32b88c3126dba4b8c153417da565e4b0d14c485d9cdf7551062edf74b97c44878b97d9332ce2e5f72f468c53ed36d9)
(k 0x2146acacaa951189a5d564e2f22b5ab5d91beca2b44aa9276a94b55b8c938e3558c94db64156b9a288d11b5d6a8ad7395d6f881a6cb3678b94b426e9727648670a115a93679ec45de410f27678b8c9d52ab15666493d7552d5718a11435125f0f246fb6892f5e47d98a9b18a49dc62e485b25f6ab6c83db344d8e726e5f791f650d0f3ee5e1f624d5aa999b5623412162a5ce3145eb363652c73c8e2249c2864ec508d93b9db2335a2335b633c5c94554d2ca995361854a4c4db3c26cf621d5ac30cf56aeeaa33cad1aab9a0ccc5d8c3799932d17260d9e2e454ccece46c66ae46683cb555aa9a5c8c5696f548bb32445a82f31934554e963259f277d8fb16b4b0934584f55aa449893284fb55b3cdb17222d6a33d5a5b4d554b0dc749))
(b 116
(b 168
(k 0x12f127978a1c9ea703142db18b2b276176ad15b23818a10c6cd03c9ed9aad97c44ac8ff9d8b19599f0b1b994d16f56dc4c3d25ff3b32e6769e5559a14f6958858b3458ab6c3331425cca8a95632ba39512aa2945fec52630d4f3b818832a2204a5d1c66d04ffb12865c6ba61682a719a5a65b890aee7e5a54d9b4d9392d046a1453ac476ad162958aa906bb5197b8ca5844924718cd38c71aa4ab9315258491ac4b1c468e446ae8114be08bfacab666153a5afcbbac65652c588b150d4452d522a5c6ad97856d2c8d15dc88ada692fa8ac4d5953a595197d564efb)
(k 0xb119a2472758c6c918ab292b19fadcb394b628a16db6455949a59499f93f8f8ad959451262d50f555a4bb1b2ab2a6335922b4bda259158d264efb24e2dc999aeb20fecd27eb7127e092749893832ac67e3f579a95b9ac5ba2e9255493ab4cd4fc358cdb4d2556e3))
(b 164
(b 96
(k 0x236ff29e1a5d8c9e7e2b4a4c9df74b1a23edc611e2be92e31a22925371d9c8791b699f7599f8c4d542255e7d9598da3d7e49c93927b3b8c23c47d2e46fb66aa49395a315b24e493d043351f4b7da6c59e7e24ed57d8becfca5b4c59dc646c8acd127a093f46bee8648c9cbeda22848db3457cfdfeb7)
(k 0x4fc9fb4c94b6c958b7346f687c2c9f8ad266cda192969c6c548e59197927e2dd9b49a5c9c2fe564fc64d2e465545fd2e4efb24e8589388d57ae4b1143918b193a3e3639da236c43d1e224cb08d9fae526a9186b511a7f88f23696292b972835d25b6af7195527f2b1492929b9397b2929b47e823341f4ad9faa647672724e45dc9d5a2fca4ec42fe64a895147846ab693272872b19a95ce55233465ab5374b1238fb6df64ac66c6c4e5fe2cae3a1abcbd27e4cdff0f27233646fb2862933fa0949292531ce9ba5c9d6ed523648df6698a0becb8b8c718e74584688d4393f37aa5aa94adc236829bb38a0c9d3f728b0ca426f121c6730cefb6ad7466943939417d92969adc5d8e39cb6696b3))
(b 120
(b 188
(k 0x4e485c3c5269b270b79990f9f93316799d1d3f7389523ae7286cd9788f23ab4ab418e86cd81899c3e171128614358add221cc6b93344af425ecb48ab41588f729395bae4478794db355e216216b739ab5be08d33a4c49d7261c11a67c3ae421cd6b799a2433a6c5b89cadccb398b0ae52659ab4559614e4e641966cd5490b246ad35c3387916689b38b3a4617332b22b65eb927e136630c8ad29a9bbd86759c9d6a26ca5ae466a972764bec54923318af1523ee3a1395bb9d5e63568af5c883152e7272af66b443586b459564e56e2ad962babf1439cadce621f394182db2c6699d6621f3f32d2632c9c98c9320646d2c2c57e1cd522fd1b2f17e524c18ac94eb4e618547afcc6db11ea4b944793f5688f39add5e22c22cd6b727eab07b56abc1f6b79c93f16eafb09cc448855fa0c3942a55b2f35acd6ae3)
(k 0xa4ccd232aa95ab454b8c97c445c8b9ac959569598895971c745790a3fdc7290e63469227eaf5b969176e512faad645d8bb49e64a38d191d2491965296fb39ade7256458cbc2bd7ee30b1998a971a0e3b611762a56e5b62221e3ecc09ad52b79c8bb0cf85086b725f118eacc7194715b032b2e39d8d12b2fb2bae3978fb938930db49d246154d398b949c46522bc1592f25759e0a3c95d2452e52acc467351))
(k 0x15399bec36d7293dc496927418b79c93317f274ac5657efbc091112f5fbec9792f7dab6c29314a53e563ecd4b8e66111bfd1c6894f95b9c699539585353c274fecd71c9c124fe50db2504545533b88c0c959479995d918cd16e62d1b2715333a0bee9650493d74d14ae2e31466d743188b5495da9b8c56cacc285890c56aeeba2be82576a2fb172504a9d464e49c16d4b5171b645698a5c9410c6ad718bb282af66c465eb3))))),
⟨(b 175
(k 0xd6d5cc5d1ca0c9499d24a8957a08f3a3c84a691dbf95726749c5cbc4cce25ef762bc3cdfc7995f46a64ae991af919a3ac71655d477fcf4dd949d58499234c9357da348c8594d9791473d86ac7174b141e096528f41267611338b2d263d0357165d393116aab38dfe7a47c8d2f6b5283479088eccc1c56b7f9798b24630f1e546d63ceac63d03332f64cad697432624f443d958630dd65263e28e825343d67b2129a5366b31524d5ad751c699914e80b744d662bf3d45ad6a9ad45561fc4d5f68d1f6b5166c52836f929612625a96151d0422438a8d37495461f67)
(b 125
(k 0x1a32a3675bc988794087126b670af40cc58b5716206d58eedfe3148eac71628331b3d1ca3afe55f170728e688795892128f251ba64e7a5464b35b38b19bd2ca08bd8b728e2cf662c30d5f679889edecacc04146f6af58ccc9e9671bb4b9a8791121550224d637b2427d798b396726eacc5941b386d5888e955037ba39ab0939e8843f8a75b9448089b4995e8118b1137b2aac6674314340840d5c51d04a0c9531b393107d1887538d9cb15b9252833712731728751312ceffbda0440ac65f0f)
(b 85
(b 225
(k 0x21c368a43caecad914029a59651a130b221e8d15f471b85bc3c4c88c4c9345fa4c87abcfe315460ea891432ca358669884315364051a1ec62adc6e0f6650ce25cb28d618adabc57ca1d6d32565f68d3693711af7698c48082bd367f298993ec5babc4b6b2c7988c30c346bec28e6d4cabc21b1e422dc9a8944d9595f9fd2625c8088b638a1a355e6d16e15e8746b0dd22bc30d166718e752ecc551944a5875144289361e1d32d63937699f691)
(k 0x28f431022bd1f9b91f3d8758abcdd6e874b16e1d4f22ec5bcd443deec3188af147990c44c8bb5193445408570eb0f2b6fb1eac748d9cab97ba18ab89bbdd0ca08e5ba8eb908af2af439e8c794410cddee2f743acd6caa43c8790fab89eaec90abf1f5b27a76f4656f375f4697524b7b28f4328243e4a282bb3acbddf6625a66f5b27a4f5364d4bacc57f33b393d266f7267af2ae4cc92d6f1f4328631e4a506665466b672b65650e2bdef37a5f1c4c4bda4367a38af2633d2637f99933a591f2cf3304db3d2e6e57cc09316189b33865136515d8b2b517b9897ba093175d1c9e8afba97e4f6a3331b39899bafc3e879f))
(b 75
(k 0x2f37b26347386abd0cb78f70a35d92d15f21c9996b7bb2622fef7ab93d9989ec7c80d050fad84d09b5b2b33343e867109998898a6c9a4d499cf60256cada6df61ef511d2bf1d69b49865123a08ac329fc5fb9426935228a332a6d5f673764d48089b57cf6ce47c57923b7d06b64cc8fd6c80ad6874b28e4cefe3fec22cf3312639472d9d5f47988e954475c04b395f99951a5abcc9a96fb9e93d13731484485e610f3380933878fcd590f618c44044dc3cfe2658630d464d15999a42c0a021fd3693131b087a9fe824c6a251e4251abe879f25e4c5861234bd044f6cf33808a887d2f64dadcbd338795b2469b356bd8d116b31adcf4d5d2df656c3deb7332932d0bb3fcc43de4651cf5262b72d147332636725a43e62e52621469b2a2c3adcbc3e84dd6ef63dc5aa3ca399898d7e473d12fad8bf9ed2d5f77)
(b 65
(k 0x18f330625ec237035fe3871bf88d2a2c70aaaf4cd6c468e9394035f6665aeff372465649e9c4af95932a36b6fb26e5ec97d0ca1ac45a67a41eeeaba37564f4bdabd8a27b7bb781e8fb468c59318a144c5d593457d1a1a62ad5e7da3756650bf8acd040e514cdeeb6264c99bb156f6b1a38f71630128e5657ec711a2648d2892f58abe678b)
(k 0x4b480d04a0abca592421c3ea2ca221ce2a30f23ecc738ad426cea26c43ad4e20af59cdc39cf4a596b9bda51ac32465ad8e1321951ac324609275194579f6b6474578869617e78ab159998215a9d4619f4919e4374a5c74c69926846d656b2cf2324a2ce6f4b7d84cbdd5756c4c821b3cce1e2cc37532c30ea4c84d9d4b3a3410ac45f891a0a647f0f04d1b9234684d3f8dd61c042356612f939684bb0c61a757ec709b45858cd445a346e43ca090c7311ab33f84da6410e6250dd28d61abca084c7568b137c9a36b226f93909212cb37177412cf35a5bec588e25fcea2b656e97c746b4f1659)))))),
(b 91
(b 142
(k 0x1191461673d9b93d2a2cba08a3aac346c89c93398c8dc2fd16f46a8e48c5dd05474f94f13648e9e9f123aa9274daedc226c54497cf64f554dd8a12f51c9c3133da7a5f239992f25ed9031edf59998bb2b26b5465f558cbc4ac8a0a8e665068ee9)
(b 112
(k 0x24e49d1a7ea433326e4dd22494bbccce5d5e47291364ce43471479682cd2c82c8cb7c9e1a4b498d2e4a12d67adf0551e9eef1125f936a89760b3753f493d469ef11de47c9182877cbca9c9e524c666555111154f2522525b5f8cf0b6af96a568ee9)
(b 130
(k 0x51c21a739096729033c8d37050b24960a246c18684365abd94b3c82905a792929f05928fd2332128f295d94b12d5f97643081a5a6c93d54abca61aef30249cb4c8d3648cac95f91a6ca48ccd554729828c11469b17a09f91b0536cf09b4c9319a89347896cc4f60f6c151aee1af925212329968cf1b29b03fd2ea26c89b7cd644bea21e44ccff2faa851f3b6d96ca57e14992b3c49d3e224bf0fe51e5f51aa92f2db4796ca55e2ab2724a9b252afcb576e9)
(b 132
(k 0x15925299d5494cdc9994740d2cac8afa39218692b2fe2a6675528f2d15337948d192dbc5467214151d464b4f29628e566221ecc62bd1a8115e4a6a6a911a4ce822668daa9b6da2434752c3fd046b7898b28e54eb34b24b412f24a7172d18b94d56a32f036dfeb223ea306d92cbca5cae0a25a5664b4b7c92d1112b35540c868f5f2ea19996cbf42505f225f294b4a7d047cd7ddf27)
(k 0x4345d8beaee1ae121a25b0dc08869b5361776f94b3ca58acc15515599e5544d537411670d136cf4f89b515290aacd60b0d25e4a9372fb559388d40c8576eb094acdde6589b6c894bac549969b829512b381146514bfd46629b67be4558abaa9232328d445365fe5226cb787f558871a27f4d87f0868d14454975175124e23490975de2353226db256445a6c97ca5466b09d13a5d4d8a928b2f2b2445374b2524acfe22d521ac574dd554622c97a6d32816282192975a6caaaac9496f26b4fa088fa58ef242abaa8048124201453778ab4c843479ad3e49c989b424c849385d2426d4c89b5189b479ac51aaa294a32b28f4da0576f1)))))
(b 107
(k 0x18e8d1834792323333abd3c7c8eb052f13947cb74c746b7c598f51e2bf578bf708aacf6ae8132e31c423e4d23e499e5d4a26c4db74788f1908759de66bf16b9492399b1c778c5308f13776b13e9b18acd1a3e5333c8dd1e24ce5e90afc27d7eb340c9c73e46394a094d27b5fe38f9a7dacafd4e4e4bc4bc539f2475719f5f90d709f327cb977103232bf2f4dc91d3c709299bd5f06374bd84cbd2d6410accb4520a6d79f1baedd3c8d8aabe5ca2a4f15f98f5715525ebb5f9557cc9e667d0aa37cabc9c79cb8df2bf1b1532313627c2ce0af9df929494dfc34678b36ebe71f270b375957272b37cd3d1a1219bbc459bd45188d59a42dd628cf081c7bc429d8a2a4a9cf5597cb74acb1c8c8bfacbd66689)
(k 0x1f2f13d45eb9427d7e15ebf46837bc4512328d44a0493935112464c2af19e1f66727728931338cbc45592399c9dba1448d24e999f44d96f23e91a25e21f478a34556a733939857f4f2aa19e23d56f16e8ab7a99711a611d21ade241267272557f2f1e21665e224a5a0491598b30eea92968926a47de2939790ae54d5493a34e1b7a049e92655c89789c22557a9124e244156614c964aa8a3a5a55e2195d32f6e8b3274ac859bc51a466968927a22c7492378a6c18a35122242255e1466578a347ab86de812de0b393a34149739392a8132cbd7ec5)))⟩⟩,
⟨⟨(b 116
(b 168
(k 0x1190a19992d142fd52b8c50856e4e06c524e286bed324e202ab1a6f2284afa768627494c0e22cd206255253f66edb20628462ab4255a6254d2cda394f14f56e2c52d0e4ee7)
(b 152
(k 0x25251e46bd15e4a5422bd4ae329e236464a66ec524657ce22544f98448ec6a19fb4ca18ceea66e8f9259090b91a3212aa509f85a849ba7ebd94b6cb686d17695698955698ae715ea389551da6cd)
(b 176
(k 0x8c9a464869a094734f6f91c2c858952330352b8ca392393838af4a5ab485a865e13ea72f4a5ab4ada8606c52462af23938bd0a55e92a611231c92393a867ed31033c90b316b3c8e4e1f493c8c6be4ead15aa50ad52a55a629621647631679e859cdc9d8ae716646d372374313646e5a9fb1c36b4d4a2c6a7628d324b0b33f3f5089f26c428259e54a7125485a857adb0bd8caf249c5092393de420325a089d91d9cf623741246bd1239fb4ca08b3c8e93274f8c917b0317b2f18b23889470d2ad27686cd)
(k 0x1a4a38c92c95b4dc2c8c8bf2ad4ae319249451ab65e09dada7e06c512a2230b50b4c8189b8d85266ea514abd61862cde4625ea11a656d8e9509f3c942bd85b6c8dad213ea1c6c50ee6a5d1e3218a9b61893d25119192728f790d3ad95f92a7c8dd0d56cd24e49c96b4c69bc893b151a42c80b14cfb4e222aed349e86e7))))
(b 152
(k 0x1e453d924759ae318e4dc8124627e833f6992f669211c72f197918dba1cfc96a8e2c755978d325b6d9fc2d432919a2e4b6b365e1528d1235989550b4e7f1912db691da794f23ae3a38a3166bd28eaf09f4eb1e5e09b4892f96ca66ec50a35cabe47c55c8519579452522ac34de643472f21a455a7c94d9e4b3f698a3242658695baa4578a95bab45192125ab328e52b9a19334a42ce5254cc0ca5472d28f4f8eb9c948d35d85db4c5dd85061235db4c57b8c5792340b1546e1)
(b 120
(k 0xf92b6bf1022b6710fb1917eab81aa4528af2a4a0af5f22bc2151aa95fb6c84894c6d7632d29518790818d85154ccd5e15f2f17b1b2462cf23a0c9df246c9524e484ae1e68638e229d24ea95fb345fada554bf93a8632e3a12aaf216a56d8a915e215534311a28d4a1e647271115dc74e15694b286ad2867924727073579a4b39679194323ab712651d2aaf34aa59ae7)
(b 112
(k 0x53c62d1d191422adc6e127e6d891146e323ed3559c209f81a7422a06a36288b16f1f1762eec2830bb1fa669323e39576b30b31ca8b938daa350ca45c89f28f2d858d34cd5636c9b10350ab63217a56b6450abc4eca4a340d8b21)
(k 0x49c66c6c9bb6c9bb4c668db13acd5c8db54afca1832a45a651c5793393d5465e374366aac8591b57db68d0b248db634e4e56e0623497c64a992f5e92f93ca616a107bbe8811a42bcaacbefab9af95f2174b14a4b4f6504506b22ae8a5715269aa85fa2d4188d1da642c5ca34929a43b8a114a81cb8a90f6ad8597d34d564e5e4afe9c36e5c528695c881afd1c62d7236d53572524a68327a1b9cad93350855d1e3234dc24cc4d8154d3412caaf1029d66846b644e6e71114a2a70f4356890d665b4715a366e219b79a098bb28cd4b653277390309d81c9c45a66ab15b1924e51ef24a494cde22c525aa79ab938d30b9cbc9cf6514a6a8c93ca493c0e86e723e39c56b2d4646c51b4c73c7d5e5db85671d))))),
(b 119
(k 0x83c6c4c9a2b518aa788b68a8c6a931116d114631586711468d9e893848d126ed507b9bb0e4216a22d8ad18ba9c315a2344e229457d344debb1f7b862b0e2eb3)
(b 99
(k 0x16f3109aba55e2de9a5bdfa385a25f1c23c45b89e975d2af12ecf98862abdfaa6c1c266dfa68935b9c446d5e67c6415f3d6a8730f59eb8432ade621e2f5242d52dccf8c836cf45191a4c5361c62ee12ddfa28c3bb5451836c9d8a404b6cf13622ec545917218389b4e649c8bb7d46e1688eb0af90b5498a427b1321c636689cc1189eb7cb61b55ea361a9c478923f6ce3f4478f47eb14e249c93cc467c645bbf58230c5b9b41958a999c4a7933a1c64186712f74303d53cce7b278d90f117470eec56889111e9b0b2cf0fef711a505d2488c31872762cf60eb3)
(b 107
(k 0x4d480a4ed11a2b71359095b4788d91abc67881808a311a28d8b2718b073b9e29d12e23d4627449e1e8b18abd5b89d262205a3271a3075f88109b230ca0d6472717f071ab1957a6c988d1388bf2624c603c117f2593a3228c3783fc3c12d3a4d51e68c068234438afc5ea3d37675b89b47c53602a33f4499318088d4dbac4d90746abe7a1dc5e92780a5c5bafd9e24cbd2bdeeb3075189be13590cc490bac3b96993b3c31b858a18c15d9e774c8a7a445188f9ac9c9ac0d6e4d57a16428c2ab3cef272c629194c59096f90993c3da2a7)
(b 111
(k 0x1333133c48438a2cfd61ad48d8e976e4e282e18c9930ba2f37ca7a060eaf08d578c3319165eadc319162bc8eb44e60da990d18098d462640e26d9ebf445a3c45cda13d16d12b645da245dfaa37089b11e931fa405a2a35b9230ae99262b7132fd0b5189492da3a4f602d167a9c988712dc478a361a66421471f1322664eaf74824f3178a6ca37a95d1867113a28e4628d86a71865b9312637b14f98c8e7a48e43278d8991d251e4cce88d9a8f1a7c8c5b8b713a99788996189911a8f57cc60e272770ee990c62c71739a9c29cb69b2462068e082a7af91f2bf4193a8da2bf0af7e8c3186f5122e917afd3889320209aa34091d2be93a79c461a9d191317f8a3186b7b399f278d8bf19e2de7b311461c18d9967a8d15ef7838bf1871d14677165618a767c05a2b3)
(k 0x2dc61bfc618c3a8847902af09a2d55ec34d89d28727103075fc6c578c32435b09d3ba357ee9)))))⟩,
⟨(b 154
(k 0x1b4b315691a7f0d2671d1b28e8608835bca45bc75aaeb2ce9b894c3491a6d75233594f451ae228e9a22c98967b8c3e5222ecda09d6b79f9372aeb727a56c3460875cc56f1314628e83179a8bf55c4a516cb77bb47596a283394b8ef16b2121b692aeab0f216f3327e4d369216fa6db228cb3ccc8a9172a5af3717e17f3b45db33f608b3b64536eeb715189a7f1722a455523062f2326a276b2459650ab6ccfe2b212962a66645c646b6b789848aacbed66af1f6a94723ea3d2c48db3571375bc4da6e9)
(b 136
(k 0x28ed52ce32cd70d560d8e6e2cc47b546ab367f0d26e11ed59fc5c518b39b85ba55d609b3fa8dab131963f67e4fe2e1faa34cc60cc6261967f2526ebf49fbe451c2642197290fd9895990c4c32d77190cd90c268633497c8c918bb17f299f9832c632e7f29197219b8cd97c3452e6e17ecd3567f17196125be50c5fd859a3adab139aa4c9f8a38996313ebb6b86712a8b252b727e4d49fc35d643445a648bcfe6efd25ec165a846189966a2652c66ccc56d1c51e5ea5c4c6a897b549a4c4a3284935bd5e6a4ec2fd9a1a58630cb56a866b06df2f1167c8d55189961d5e4225496b2ddf1d26e2ceaeb386aacc65a2c5fa5c4ed66eb25e6aa8c949196e8eb98b0e7e44c99cdc59c66cbe27351860e6979fdaa0eb2f51cfd8228c2665e45e7ecd13227f2d75a522cd572cf3322f3f9bb2dfb0f)
(k 0x354a1cfc4765e4d5ab0d2c223f213f5ab131aa304a8b55ee3044593387b643066a4d5b2eb0d59a9a6e925299893a88e95091587cfe1a30c49ccc4c9351aaad499422b43c95b6369cdc6a8f7116e9499433f908a112e2b33f5d8775f8bfc5cd49bb4c5d8bb22ed99b887b657e485aaf721e117163f459e678b36bae26d71b2266c11315d9338a8bf8fc4dd23045fba4564aca1df3211ef1925e4264210e23ec18b99b137bd0d265b511176d70bfcba5e2fe2658cb188b7bc4d3f1097ca27511d3439bb054250491b0cabd744ce8afd8e92f13d97bf489b661edd))),
(b 91
(k 0x732537f21a316defd1ee5fddb2317e7aa122c49e85057ef72bc8c7abf422d7eabb1914436c63b4769fd563b5fa1dafd1f2bf2ace26d1da2ae9a2ace78afa5884a9b1443c55a44c532dfe621947a8f5d796f32a44c57ea542ad962bd7e316dea917e48dda2cc91afce25d552344f931c629559885dd5646ed908bb1a27cafc43d3ec78496f07a9906ac529a37f6398876d747085d5fb16477f0bf2de3d55d0dde2bc408bbaa8af2a70f9b9623e4948a587ba4dfc36ff3110d76894acc54abdd2d10ed2832986c8dcb2713d9193d484cf95f93bbd7e51d8e3f44a57649e1aef252f91f20779babe52e97283bca478afd530b)
(k 0x39d9d6f0f21e53200ebd449834acdd1b24e49dca1f43e68e65598790cb1b24f0b5f8559e4519b349c76a3c95578f95db944750f768ed628f918af512a1e91d87bb63685acc8e9565fe46315a230aaf4643dd13231eed18d92185afede8112e3854e3176f2cea72fea5a5431566a9769531534bdbcaac3dca21ef7638bb1964bacc3137fb18bb21ec30a6ab186af9952a10f48ede32d9c5bd2af759bb48793147941918b7aec5db85fae5186195763b5563961ec79b8b30b37cb94c785a44938eda38811db27328d50e22a6361092cb0e4eed1f2e5538c528e59316651da23d8a3e96332cdc628c52833d7694772c9d6658d1b1561d30976c9d8eb1))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : (((ClosedState 279 (0x80060010200020080000000000000000000000000, 0x400000000000000000000000000080000a8ca188480000000000000000000000000000) ∧
(ClosedState 279 (0x80060010200020000000000000000000000000000, 0x40000000000000000000000000000000028ca598490080082080000000000000000000) ∧
ClosedState 279 (0x80010064000200400000000000000000000000000000, 0x4000000000000000000000000000000003cfb100000000000000000000000000000000))) ∧
(ClosedState 279 (0x10060020200400000000000000000000000000000, 0x4000000000000000000000000080000003cdb100000000000000000000000000000000) ∧
(ClosedState 279 (0x2060000200020000000000000000000000000000, 0x400000000000000000000000000088880a8ca188c80080000000000000000000000000) ∧
ClosedState 279 (0x2860000200020000000000000000000000000000, 0x400000000000000000000000000008000a8ca188480080000000000000000000000000)))) ∧
((ClosedState 279 (0x460020200400000000000000000000000000000, 0x4000000000000000000000000000012003cdb100000000000000000000000000000000) ∧
(ClosedState 279 (0x10064000280400000000000000000000000000000, 0x4000000000000000000000000080000003cfb100000000000000000000000000000000) ∧
ClosedState 279 (0x80060010200020000080000000000000000000000, 0x40000000000000000000000000000000028ca598490080000000000000000000000000))) ∧
(ClosedState 279 (0x80060010200020000002000000000000000000000, 0x40000000000000000000000000000000028ca598490080080000000000000000000000) ∧
(ClosedState 279 (0x60400208080000000000000000000000000000, 0x40000000000000000000000000000000028ca182400000000000000000000000000000) ∧
ClosedState 279 (0x60000200020000000000000000000000000000, 0x40000000000000000000000020800820028ca188480080000000000000000000000000))))) :=
⟨⟨⟨(b 117
(b 119
(k 0x434379f42ee4e8d24e750da51e2e15cad94bdfa2c508bbad88ba1964a19b49ac5f8e510e9508451467d489230a36aa4455aece928e5c1c61a56cea14259296911b45ac5ca37f0977497622d22b1)
(k 0x32c65a5c65bac62c7c6f96ea312224b7720f2f50d0241c32dec40865c9d1d436f9972df8b17664e4a545ff67939970c13ad9c939643ab7c22c5d9fcca4c89aaed2e1769751a049b0f06217f651badf22e72891acd022bf17368dd6f923411671f4b8988e73575893ba54d11e496bf3547c4d9495b8b7a690f296df9aa3e4d51c045187f0319ee2c8f8653fb7d4e28c6ea5c7f9fc9082598e1a204451359e9958a51dfe8b0979a8870c649696653f89e99546df5f8a30ff31cd4e97289b1179aa4a2d5fe1997ad8d228b16a4c64a81658730b565a2c970caa31467f59a848f9311d31fb186d11ebb07597bfd253a4df9686d0b333c94a3bfc45ba451b7d122ec2edd31f2dc9891f748bb59a5dea3ac50a2c39a5c9aaec3aa8d7ec7))
(b 157
(b 189
(k 0x57cf43d92746880e2c98cf7329b31628d577508d8f909dfb74618c34d8977a8a316f41484a089b136c3c5cc4cf251461b497c3c790da4aa345094665b1846b2c57cf4408af36a3d3624b197a8a0dac60a6d7e17e996eaec97a3e0af589b44bcdb973c8b5abcb284357b0d1a2bcd328c5fd65425aca323e92b0c4998b5ed666628385163becc68ee9)
(b 183
(k 0x12f16eb116e51cabcd55f3110fb39319ab26314a3942dfa59bf12f9ab148ed1ec75d2ee938ace164256662e91224bf5659462f4c97e5eae49eee55d93879312620db65c59316fd5d672b377c18b70e6bb0899891ba71464c68e6990c2fce6ab2d298a7a9118398d66c741169ac98bc98dfc19410a1acd94c5c3ca6967ace0eee2ca26ed38b14377a5869e6b510d3b4d0465d7e34e7b59b1c9461a9a59e82357672d21ef0fbbcc6b22f47bc768f33)
(b 225
(k 0x1394f4292c5cb846c9683631d2b19012c8711157b671674d85bd04ce1432116257d1b3d5d88fcf4a0c25d20c4eb9e58b271964f463afc1c836a853249d63415d8a8b1c284b35974891262a12c5be2b3312f4b1a84c7928f1135b19575ff62730f226b31ab8bdb3d658b2f12a58c7a3a43fa844ab4cb2114509649548997122791315fa85be0f301262f1062a12bd8b4b151cb8cba55be26c46804b21be42478d64da1452a234848f1ac9b44da54039724b27b587908dc7c9c8789b0096430a541327161af491b385ea241ea647b9b4a88212c8b736a36ef33)
(k 0x263831a637d422ee6a2867b4b2624c74f2f27b272ae4c6964c65e4be4ec52aa52e629eccc52e4a2838526b1d2be316c73d14b80a3a24777a4a7b794686fcd48ccf54724a9eccc9ec9d2f589232673d17e2f67b257b94126a52e7a9789eac6677d2829393da594b9795f3ac5ae475999e64506462258a14baca35762d68d1ef5999d86ab9727a4f64e10fb0d54999394ce4631c292524e6c4a3c86aa1369998a4a2f451abe7b7d398bd18b2716e69c93eae7a91ccc9c8f19893199d1d122632f24630c4f587331fc04918bf27adf256669317658e5e23e66f111e58e46354dd2fe66bdac8e917ebb244919e497c3c98d1ca8ccd8e24c37d7e246825066755495d767))))
(b 107
(b 75
(k 0x1d72f13611a979a8654cd22518972b21fe2f9a9fc97a44395aaa326c3c5592e3a43fe4f354d89b51c0426d56658a35fbc4558a3166eb07155aed1e235964d421aece94b9230fa7f87199cd43dd76e95fa4ca1a821a3afe5dd2526664bcb1c8c3a6aa58ecf33267433fe6a2665506f5d93455994fe0fabf19546af)
(k 0x7d065449433e8252d66546cd474c8c2849a234ca9114259e5e4064650c4689191e5c92846d0dd2135fe48d9c468499e492a343fd56a11b8d52487d518b716e9331c72a852337b191490937243639a87f1167919722aee7d1ee31c8a14245b1a45561fc65a44f613422d57673a9ab123b387fab93443c4ee5e6b3306f6a92f8787f50d8c3fddd325919b3c87f88d55cd756524506ab35292434966628c2dcea2ab6346cd61e1e47f8b419c624d48a15f3332a349a85a2256b092ff4682f2e114879d490a1e506667f0ca59f266aec65bed7359b855cccc587fb3c3c48cea43c928d4cc9c50899a472e0fb0f08a448499e4b7914fb4316f33b385b8a13da441781de59e4550a13d9945b87f15eb7a09f459cb7814b7ecec6750b73e9166edf))
(b 87
(b 132
(k 0xb716e310a32661bac58f96137a2c62a3d8608b288cd6e3dc3da8d7ebd0522fe462549223ebf518b748a4c7a84bafeb210e11f5997afc9788daccb58625c4ba748b9a88f848511237bccc23d761b52e187672446dc588718697bea363ec717e2482351ebb0229736896afd46a11021d44a9ce6a0bc3994d862054658cdbd7c50d1cda4b49992fbe963918969568e6d0a22de8e2731f46b0c8fa8c90ac64858e45cbdc25124248d26f4796f6c86146314aa52d1b1f1432886d46c8c5d8bb2cf8bafcd4918b8cc5864b6124b4988466b47c688109b4b68247dee6d28d56af)
(b 152
(k 0x10f137878a5a36ba911c1a18b1289315a93750c96b1c9195f36abc48cdaa1468b1cbe1ebb0ab1362d662cb509432ef3787c344aac6286ae121c7a56861424d97bfc5788bbfc50d8e5e123172cf639bb1486909aaa7abe92fc592fb086ed0c0a65f613176e2a34934731bb89108d97d8c32e1e2ad5e5ea6c5ba24ddb3931397bf2ce9109bace3e6f33)
(b 172
(k 0x3fdd726e616d62f6556c7271e662d2c86d5e6a49c93aec4d6c6c59196352c4acdeb38f12a52f6e0fe60cacb14da0f4bcb17bf8bab89298b63b39672863fd4248d1bbf0c6c593cbc236ae1435724eb556d764bca5c8cc5959ab8c5cbecf310e22bcda8d62d7c2f66e2d47fb14a084dcdec75b269673e88ba4e96911e21d430cb29b3d463afe4a24ca093426af5221868b102af1862bd16331562bd86f7628bf1261fd5ef70af8cac57747)
(k 0x4cc1c58aff0dab10bfb38bfa38bf22d8b310674d845bc4a68d1ca2ed5e1d457aee5a30ea243d1224c2ed461d446bfc4b86f72aeec63fea25322e890ea235315d9314bdfebf9ab1c13546235e24de6230c15cc6f118673136af2ce47deea36291d17baccb49b826d878ba3cc4579438e98315f7b98cbcb3a2e62e5f357f88b18f1f18e8fa8c2354e23536638a3c5d9631410a356ef19291d0e7350b7a6a8e1a35439b2c4b87549516bf2dc5b9423157aa316e1cc5f8a35b90f822de1eaf05bd8c9a2dd7a91a08672bcac98c3f87f579cc4a90f2691f63a8c3fb74a193525b594d9372cb3524b478b92523296d854925a4b4ff4197bc576f5))))
(b 67
(b 217
(k 0x12706dc095718b27cca6c7f8ff93afc7fcb44b6863164e2be8125edf1862edbb2751c8458aa22666fdfe5a3fc7fcd57ec712e102971b88f11ea10a118f33d3a5cda5049aa3e9317728af469e5e2fe4ea1519a634c5fccc6531586e92864cefe5fd670c35ed0e7a50cda5ddfefd)
(b 237
(k 0x1091418b9ab1e68106ac5af851ad8f11e2f51eac70c5c9af6cf232ce17b5b18a206ee29b83b3937560175b21f673ecbcd38c7e2c40d9f5669c43ecfab3ed0c448b79a951187655045ecd5d333)
(k 0x16b1ababb172335eb7cbc7a8f5eda475b24e49ed643c97d6c9a56cca60c93c3f27370ff9397f24a49e1a3d3fce926adfd5890c9ccb4326e14251234c5c58a11ea8d11ac5938a32b6e93f5024bc5bcc426d0dbf4b24e404a8cd58e42492909acd7450f4f357493127b8b21eff50c36cddfb3323e49d263cd7a3c44dc9c98917b493d5fcd56e1668f9519aa5c40a8c908bf9a8978fa4c8484ce6abf518c561af5d24d45dcf465bc44d899a6efe267439eaf50f7e8b3166234a5dbd17351ab1f18ac323e2de82a33063fc9a25f1749c92d0f564dcb7c9f264dd432836f17d8f91f9289ba0ad696f112fd592f93c3c3ce4661848bcc92c3d46bd7a91f08f1a8a4c9f32892d24cc4bba4ae2a335939337fafca689287980c5e6a25e6211ac317649d1a878fbd58f67)))
(b 207
(b 47
(k 0xdf1be931416a89317e4993187d8e6ab71fe2dc90bfd2687bf4598e55190926abb47c93afd26e916e2cc59c7c39b0c5ba8e0250c3d8bf47c8423cf262c5c558753d81747a3423e4a1ee82b778bd48f94d1619a89798b9475c7ec63fc4956f2728e2d52251dff1712e3fdca9537d1223f0123ef712e47d0e8d2ddea12a2d0f29d12a25cb28d0e649d2625d6e274b6a551a211d26f9857ec7)
(k 0xab0fe10f2abd68e9517a9d18e3d4c7bba34518a31568b17a973e82f57e7518e594e8550ea2f6e95f8618a47bc3deb4718b5f4a92718b5f468e499874c9eee2dc62b7c629ab0bc5c3aaf68e2f451b16be8922e45c2e3d64e3142bd8f4716e1d363b68b74ecd46e4d41768d78bd4fe31c7ad8d6a790fe2f54631e6616e51bd421d12c7928ab2bc61bf431a8c1d5ea2822f9aadc44b1dfe2dc3d96e2758f35266c36f9352ac1babc8b8294a97aa310e0e57ac374984928c724eaf748b7628458dc45a347a9ec394ce1563706e8d57ba4228794e82aa5c44abc48ca65946b1c93862a6c46ba6c611ac55fade6a21c999ec44adc4eb144d5ea0c6bf6395734eaf74a35863d4b8b1d6a310b23e87f468b71fcf224ec34483cba58eb1))
(k 0x50d04a3b7c49855d05e24b499839a1d8c5894796b7c7fc9e6ab71762c65a4251237c4495596b94a8c266a49cbfafe42c712a1ec61a3cc652c6fd0cb13f84ad1dee28ef11e2a35bbd47f8cfbfc5bb7e86fd))))))),
⟨(b 106
(b 119
(k 0x1642c8f228c3ab44e2b50d15388f092a331e5d1272c8369442ce2d4ed10a72cbecca1cc619317a9413168b68a9c4594f7daac1771f61a8ce28d06d68818ecabb6188b2ec9195c2360641cdaab14badaca2351687b0ca58c5368358bb44e299)
(b 111
(k 0x23c93a8c5787f2625793a6c579230bb6724e99923a5c6c2ec1c0ef2757b0438546d1208c32cc51a9c920523a4baaf20e0a48dc1f42a340a342e88d0df215b878975277a849748772963b146a70a345c9e3653d2730ca5893906ce3a69f3183883931939dd829d1a259c4de5c49cee9d609643f9660cabb4d92756d4622c59a4c68a9c4095f70a8d1a2ec93cbca58bb18875c8cc393c6c790aa1a2559394b8b8bb40893a0464d4e3524f3336d7d3228c8385751a04919e57a71)
(k 0x1e45f6962ac0d51ac3a78c416a07bba049baf4bb88ddde96592422ac2ca74ee5e818a6ca5d7ca5c6c67d1d027d17664c03dec46877add2e36077a5d6dd28395b237270d4b2564286299c8afc18af46ba4ad847904ee56d02146af61c6cfb0311e2d7310bf5d102298d8a1a1e811764f566528774e9264e2bc93a94f22f6b315150e4e8111e3a4b38bba18649e8cb9743c4270b33939242287f26b275588b919e44e89d93a060c4f131859e663d40a64fa2868d286ad881b3907146ab274731b2de48c9accc84c3c93271233b9676f9e4e207f3b93640c939fd16ab01fcee40d16ab93a0453e1e267278da749381da04caa513a19e77ad87f87a64b2c1)))
(b 100
(b 119
(k 0x34431562711867d0f691023d767d588b1488b52de2974962ac432a44e33d1463452e21c1c516b10fe916190757bdc6898b17)
(b 111
(k 0xbd0fe23d5e8d03babd3611e411a2815a82da3c3ba8c499b56246c3114e29c60a3e4e5b3c451868a8e0232c8f2d92646c8cb055fc116e2bd82688819399aaed1e774690316e80b1e5d23a40e031b23a2de02c10bb3b8b7788c380c1d22651ea26d1e4c461bd4fd12761b456a16f4f1a209b2d9949ad2e9e8bd7c48e7a48e5e6ecc994fddc8c2edacca53cc9d9d5f9995f2471ba5c9d1a46c83cdc32ccc3693d1271ba7dec30de23acc9c6c3a23ca7ccc8dd2d021274f36a2f5f2ce186b70b6d1af89696799cf4a6d2e3662c98893a6dec53d2e5f27588f106224d1d9887e97d1a24def4f07ed9c9b17488913dd7a71)
(b 99
(k 0x3a4a78c181a4440e867114b7493d43447e96e932877156e9047c1d7647c3bcbdd26507da3756711cc9c48845a5aee52e0652e4e43c49e66e911ebb3883f176771f617cb617cee6504a1dcca49ca5927a1a35d20fc5b1e9c4731b10f3893d52df643c6560891197929944d5370f18733838f512f47c1cbbbec9e9039789767b04d19386529e59f270f24f6b1074d8d5d9e7b4321e39e5de1f4927b43c58cf29b2f26b3d93ccc7d861a3f56cbade6acbe85b6198b9ae5cca26a7799d2e363d447c6c4783fa3df6651d22ed1f0726a16d7667b468e59)
(k 0x1eca5931b19312968d2ccdc8c94f5ba7a194a7a36971b0f74b8f748907286714686517a7d2c8f32668d1f62de061038392d1a24ad519e772bd026511a084fa50ce2bb846bac4884bb56ba839944bca1cf4ee4f4b64cd2671408a4202eb559430cb5b2873343caf4096636274469947128650d673e93316b46e5c5dd0cca8107ad9e6633c5dcf51a4919e2ed3632e654cc50e672f2673d12ecf4090f26b334e9664ec1))))
(b 88
(b 111
(b 67
(k 0x4d16a26636474b633cb2cd4ee384a6adde20636561d3c5892d176d58c46a2d5932689ae3ca0b46971704d3456e3042de962dcc33294b68d7d1a17446d6e97dec2de624d5a35f58b7c13565b853232d82236e1589568129a1628b27a305a2bb9a865aecfe29c2dadc5b91b5da6440b064623d4628c47adccf5a91b2ca8b25a5a898e2d1b2f61c9c6188f0e6c31a83a8c32a95c83b850220e45488b73f56abd)
(k 0x8f15eb13045d9e42ea5e156061dc622f5829918f688af40a34a7861c04afcb847d8e4e23d7a9d11e16e5d0af3b9195b87f60ac4f21032f8a3939045b8a3538f5939742b8b753c6c2d8b7188b72068f58c1c1468f3bb053a40c5b903296df077bcc9f1e3f47ed9cd1af8c316f031bb26b8ba5b7c578b74588b61c9e36410ba838770e636b10af3b9072f9238c8af05b177233b9064ec146860a2c61c1c6889bade0e2ed823117618de22ed160c5874f16e0eeb7838b760c0c3782fadcba6887760b7d222c45d8bb2e8af1776183a3c57a8c70b4423d7624ebb57b050265))
(b 87
(k 0x48c5730e7b3070f091468e9a3beca18ab2897746c0c2acaa2ec67ccc1842f47c99a2b10819385e9cca3a075e2ac18bc42a9b447af451e4e81a0881438811e43b9bf36c6cbed1ca3a463221c7496c50662191222451ed785168c1c1fe1aa70bd2366d5dc65622f45e903070bd18a9c409a217b332cf0fa0c9c338f10aebd5d8bd48c65821d423e420d60ebb19e33dbb579871b12757ba6067d0ab1e97746cb217b2d17a8f5d8352b621e4da7c6c9e86795961cc69e20f412b73d91ddca78add3c9a83d5cbb835c983583cdc3791b307772c91b40d2cb59232efab4691b7997b5ac9df630c30d6a2d6b72141c5188b5d93109a22ccf656199f1b3a60671)
(b 99
(k 0x3fc6786557ba423cde41c8cb44ca2068d43ce2bb15e0f437aee4e0660e1c25f1be150be3d0da83aecca0ee9d0eed50fecf38404f21cf4ee2886f3295987aece31b1564e874c9d1e3843f55ee91f61b8da3d14e0be635ba443f85791f31838938caecca1fc6a85bc6c5eff08f5bba49a86d13b358db7c2625b278fe16d1ebb389e47083faeeba33e02384aeaed1e33d31131beba55e23c688d132d1c748f51768f9b898aec479745dba49ab468f0706a1d25d839477d85ddf46acd58211f4768c9c5250475b54cf2f8e10cad15389d2624d5fa49557373264cece52d8b31787a19f71b23625c37aeefa1a38b2374b9a88f8194d1aa8fb5c9ce259)
(k 0xbb1c4c58a438a0e19c38b0d4e2057651d7a5906d7096a08a655b9075d9e44687d20927059f62bc26aec2443fcd5aa2bcb3c9d76650a36a93321f4321f5b5d9c5023542f85d9de0e8d09ed3e0ea50bbaea048790f0e891228a696f9a9de062ddbe14ad51febb409c4722067d0bb4090952e5ca796b1ff3540ccc5da9e59cff0f1562ad3a1aa57aad024cc539954b1b02538857914fa40d4b372c8a52ee452cf272cedf1225917624ce624645559f42e9562dcfa1963f9154a6515e19f190b63f9772732a04f2c1))))
(b 61
(k 0x14b1c436c848fa343cadc1e87aa466e1b49111adf8d88f16e13d1edf16e913c8af25cd51ea5d0af0c673619216aa3c51d22d12cac44e877318df9b85232c3fa4478a9439ac4cf2c87705948a2c58b7cf2c116e23c81c6cd13a893a2ce228c38b448f1461b56e935886d1263447ea8c8f0da71978733f91f7bb840e31d26b0ccb051c366a0bf317896349add2247451c046098b7a96ef119e4056e77146af4e8fd0627116e53dfa7ad9c3d5e233f0a406b3071be4d69e1c65e1764ed11861c46262cb132e312a35f6f8afd6c18d3cda5d6063830d2c4c59c64f1b46b143ee6e3c8c55883f99cd1528d12b3092823548a7f0da71489210c3a586da1891176590b2c5c5b4430e96fb18650ca7d6e7a56e4253cc5c9d03a5c6d1ad3)
(b 73
(k 0x3db0c235761b56e53c2dcef270ee590aa6d0f6bd4cbec9993324848b2c3b9266e43cad8a636031adb3c2dceef121ebd4c845aac932f4993cb0430d322a2cf08240d9f1b2363459f0d2c8b711b86e4ca3b4522b10d14889111abb3b95b27a7f26e244f32117d5d94f8da35ea2c484af439b0e1ad3)
(b 67
(k 0xb11629934c47921618eb2486dad9a2c5132629371f65358b231f75b1a63fd324d58b93084d564e4269f7b1a893b04992c4978bbac8bdb7b160e2f4b120ec5998a30eb988aab3c7ea8c9f3d0b7a69fc5188d908991fab167c7c244e62659ecbba93509965aac60a746992162b441833d708ff65bf6a27729650cb7177211874b4c893b85253fc3cb7d622c448cdc458e679608c3282bb0fe22e63488709b532731c23851e24586a3628bb177072b28d484628c3a789111b31a34b34b69bd49b92133d4b08da5b0d324cc8bddc4bcb3271f7371567e9871b588590bd2ccdd820ee3459f2724c24e6a5bc9ea3dfae10eecb0b79ac0449cb6c30b598986bd6291716fb58b7dad0fc98d417abb9edec7e941458d16a88d61d2da70d)
(k 0x9107361a643da341cd86d10c581a743187f988bb7891b11abb908b116215f851cd8a99679dc588c51c2911a2384e6b13f9ee124a5bec31b151af5))))))),
(b 122
(b 99
(k 0x13d06b11a23ba83891b75398fb1f74d31d04e09652dc84a094d8ba13150b69b232534e65f8350fe811bd365240befba08fba4dd44691d4ddf74d55b3c31a3a2bf7d22e5f64775a487f0c53fdb42ae2b7d1055c9cf75a085ce249f9fe7a54c63613955ecc99c8b93941ecd28118cbc915a496f9e8b98bd7c5258b2325f1d02a618b89fcee72cde9aa30f628682254a10957195621af8b9242ab476664748e9bc979ed4a29a8d464519cc33aace731acc8b897b9d465f60a67953123a4d96424be721218dd7e7abb)
(k 0xb925e6116a255c61fc84a5572fb172e71f62cd364ed6e72a84a68a7d0482cf6fa504bb985a0beca5a833f283219b8a4ad4c51c6b90c34f1721aea7cdc2cefb5f7190569a845684dd5abba9b9cb594a425923254229aa0cdd72fbc5a342756e325661735f16aa5172b72a64f6725f69252e9ac5519492fc8e95f9e8aba4b8c8b9395f96e3255659d4d1a5d46ed34ba8e36ed244d8b951d44f7790b95a8856285bcaf41317395f8a30695187155b16a62b55f034a75722ac5aa355ae709bb49ae5e88d0f2a35cbee6e2ac469a45ab145aae497a74b786197ab5c76715652840ad54225f4d16e2956a29566205934129a5d6ee534c337719370b54088a93d42ab0a155acda743))
(b 92
(b 99
(k 0xad09367b8cb687d50eaa5567b1b07db1becaa8aac6eee46d92b91f60be551f4f32d81c50a46d12570fa93678ad1f424c82e325efb468cd0cd35d249ea1c2aaac4486daf88d47a4d8ac3292314a111eab668b5152292cfd79f45aa94b7977308b3c793354cdc468476796b5f2e5c6213711e43ce2464d4c6193755b3c96cbc2190716a8f2e7822a4c955d05f65d4b8d245262e526ce0c955953a495eeb551568ab122df17c0aa35f12fb7c76374d29e4be9a53ea610f8bc6cb794acf54eaa33ca92a6fb9b8a4b3c2db67a48b552b8c55b368241c968cf6186d5ab8ce096d8b8cfaa96d9ec6ebf3f2924be0e484629ab19f335bcb655543076694325b4f0b3bcd9f4d2ce5dd3a1f59f498dc8c42844ad682484bbb0cb9339772e4f21e4a12e4ad97846aec90ae53ae7)
(b 81
(k 0x13f15aa11923250220440a9434ad6be252c950853536b530e5e2044a90ab52922054aa92867ee315a1679d889b5a8337548e31569fcdc4a9a56a19ee364bec5d8fb568ad5ab9c42dc6408a9c6e9e2565e1bacf509cec5)
(b 189
(k 0x2ac61ab49993b19f4d15741b7aa4215ba4de7ea125e1f5425d45acb467d55ba2dc50b2434ad69a3cd861cb2f2cf379fb8c568bf5483eaae66325e613a394bc34aa54207d5daacb7c8cf2cd)
(b 198
(k 0x1433d19a2ad52bf12a2ee7d43d52bb1ce295f659c3ab5438aac38a95c6b512bbb8b3a1cab0f2935489d505ca8bae4a983b93d38aadc65e60ec518a10ee35a94112ba0dbd294dc558cd839b3958817da3775549152eea9cac508bb3caa6fba588dc14e0d4455e044ad93419e8812decd15f6295f508b973cae2e2d4648a55ab8c5aa845695f8db1410ec352956cd6795c5087da85761e6a5618a91ca2836f549e57220450c2c59d0ee30875c96785bed6a2e47dad422d728394195aa449c5dce1732b152a157ccd39d8a6916a2a6fb26e962d62e2e5ca7b)
(k 0x3cb8c24ae46188916e95559493cb344bc864da2ea1109568ad15a4dea36d16b499094983b9c1456a28616212b57d921668a4cbd0903fa96a3217382dc56b8d4acf1422dcf2a9142b927e4febe4be16535f6b524252495ddd724f4afd25ba4f507a6b1416a812ee671e52fb7a96a9b9cd3790c239d120e230d1240b9d5a4dc569c48938d5252c40c1c206be485ce890c3b9b8d8a21c65ab4fb16f62a159a3543ba1c811417daac56a4d721e46694173aa48dae4859411aae7448fb5249fb55722745c93fafa1dc6b515a5055f9799a4aca4c1dcec53485b1862747973ab45fae47d8a0bed721e457cd2610d27171ad4f767)))))
(b 102
(k 0x92b51363ed52731622cb3f2cf4d54813a77719cd6b1526e302a97d8953259a3345acfda645432d52e319a50b4c8a22c2836b9baa4282a19fb4d1a32c718319ad923345fa2da7413daac6288966899a356259c99d0c978fb9ba34a69334eac5522ac285561c5727b172b169acc698d3b882c637498a965253692cb2390aec9f89db38711c6bccfcc5a843993755bed1a46471cfc9f8956693f1148d71aac50a7686237532362be1de929311abb9f8e2d063226e0cd273fa69cc498933598a548934a8735993d1774905f4d3ba7562cf)
(b 127
(b 116
(k 0x30c29a8d37acc8a857a088da6aac558931268aaaeaa22c56a4cda8b58a8c96e926aba0861a348e88da0aac64a4e9a670d659d0e5548edd42373f4d558a6ac4c311a1aeea0cc3251b9f59e9aab061d7d629333dc44989ed7f2621c2c7129d27aabb482cd05ba08d58d7e7f2116a153b5438576d53f42c2bd3446b0d3630cb9ab43897d0b6a1f623f0ae7e1f632a6ac526096570144be9a2c4ddb98a6cddf61908d6494d5749)
(k 0x53c2951f3f2bf0b324a09694eaa446926c31712e329ba9499c8b927ad31c252972b50e6234ce9eb26821675caa4a4b25265042e4a7550fa23e6e2d537678a969282b9162a92eab5195bab0c50686c990aac2355a24d622ac82926c315649ae4bf549150aca689da091555ae2670730c751283054d9ed6ad517e235560bf75156cb2ce1cd1ab916747afd524bc509ec3092f38aad6a4bc25e8f46ab43588f49aa586dd2824b43fd04c3978672822a5376726622cb399d6b2fc293728367b883fd444f5165d51555858cdd3b690a1b2682dd049d46bec30b5afcfe42b3))
(b 147
(b 116
(k 0xab2aac923232449ac479962aba088d1864dd56b1a699c8e86b0cea71629319211b7533aae822ac4098614ab14988d2869bac55667a6dc45e859c32b516a2968943aa443a866e295e62846e873559c5925f4a6a0413755b7c6453b0ca0873568a10b6234be7d4753733aad634919222b41588c96e89bac5862cab3d067f21)
(k 0xab11a4f4a4cddba23566b90ada59622c642374a5a1252e365262b7713d4794ba494990d94f222b371659dc85164246ab96a6292d52935397aec594e22b5123cd9a4249fa35725dc96cbd62c3282485762e418c44b8683375587b22a1ef5a456929b6a8979ec39e832159ad490921157490ab3c8aba0dbd6252ca0d34a0d54aa94c556de2eaaba0dc424c17293beddeaa24c58aae8349143a096717341b7a3daa53423e2a23ea22cc5571b1533ddc8a8dda6a2c12aab5a8b52ccd3419baa450840d04ce282ab478b9173973cca0a344d88f2184daaccea1a59412361bbada0a3e7a11e7929a6715250d42dd13d2866b2de8155d06125249e8ab5c96b6ed0642c9))
(b 157
(k 0x29b290aec32ce2ec8a2ecd2cd18a235665fb9c9b850aacaed3155548b3282cf16630c55d359f71338ab0eebb19e46ee646a4e92126c32ccbaaac91aee42b10b3506524a46ed342cd5239d63413393f39449c2458a5a2c69acfb89232a6dd1a74107f2e661234919dd62cfa495326f4926f4390ab45f8a9648b139c629b39baa416c58c26825d642c955866b2466a6ea96e8a4ae29313db7c149ec857652497cf45c90b64d05aa8f176354a0ac6925254126ece415ca5061250c978b9b2d24a1d06427b)
(k 0xab176d30ee24c1ab123b87946aecfa484c4aed2ab11aa37454ed55637576cd11564838ac490e2c9ebcd7627445d26bb2cea96aae46990234ca9c2d4217293156a119ec55887706aa926e626a74b4f4a9c25ce52445ae479917ce9a73f2972f2aa2ee52cd11a22a8f1725be2b495d89fd549fdc43b93f54c49dbee62ff6791d259eb18d93f25ec5252d312a505e62cc5d9ee52cd0bfa58ab9b8b929379253671721e6cf373d93d176f32935331ea0aa73746b9c5c966275ce5258629c5395c9314e5a62aab6794320a596fb495dac642ad)))))))⟩⟩,
⟨(b 127
(b 179
(k 0x129126cf1618c852a7d9ec72b64eccfcaa7b43166e118e30d7256c50cfc51d34a6b0c55bf66654459b0e7a2145ca4c90a85f2156a518eb518ec5334368859c5362ad0a1cb259fa859e2cc88b3dc35f29e18b17b393f1462e6cf51499172338b27aafa7c59c454253438aacfd2de45d4319142b9a1894ad449b3dc3412724795b558a3146f95c862b64b79779c972f9618a8ce4a8b1461b3e9a0576dacc59be446b0c54e86a8b3e331d)
(b 187
(k 0x57c2a455a857e50d6b21173708a17fca459e832b25a33dfe33cee16ecf2d51a1870134c55a8450ad54695282116ab0a14db3ca1942a35ab945cc505e6a39585f8a350bfe53390b39692d3fc678a17fed4c22cc7fd442456ae1177266a97fd0c5bb4d1a3fc46a4c4a56ae11fe2dc92ab59ea1b9c645b89d19eb36d8d9156cf28d4a33d154b499d7d6ac720234d7e1a56a2dc875094113aa113abf49861a4c50e52275fea1598a32530107f9f55250d46a11f250546931293285546902d3558ab0c37fc64bfbcc96ca58eb9)
(k 0xa0a44b7d4c172aba8652afcec5089ca2aa14b434d2b41b793d3873b16a625429512a81afcac96879948fd19e287411cb69558d331d862ac6f2da7f29a9f395fb294b62e4943242aeaa9194c5e16838a1a8c63b3ca98f95595361c74598c751833f12545475564855a84c77f94d6dca42845fd445fb84c77f8a1d34fdafc5666142f92aa771664a5576915f4ed6c50d924cebec395d3c798f3ab98b2bf5b9e93da18aad04517675b19e506ab4f2ae41ed253cadd5e83439489ea8c66b3c28eee4f59f5b20e5a78234e7b4f968a519ec914151ae4cf943bfa444a93d40d7c386df4f2322759e4658acd958a91236f16a1c52a2e42ad737740d7c2e63a2e50231d2a47552db31250d468eb36671b)))
(b 167
(b 115
(k 0x30c8a91d2aa93202fb51ccc1152650603292fa3f98613a935d97d10a554bcbe9e449a7546bf1661e68650ca5cbcaacce3a099ae546797d8c90f22ce669d5e9a6f922222a9f27a534536ce79a8a4c918b79e82fd0667012231d51b14a28a72ac61a8ca297e202c55195eaa2b456e7a22ca4c9a18bf0f2a3192556522674d51c5430e422534d51cf53e46449a742b6965048ccbc5eccf5657102536b6267418c95961cf622cf)
(b 103
(k 0x3ec99899c44ca4bd1af927e235f222d86f3202253433b8957dad430c88a2d92c51337d91d1a6652ae3ee669fa35f250c5dd03331273f798409f7335a84cd2afb15a4aa4d7ebb22a4cd6a629550f6b59488b2ede6c725210333328414a4b79f73d5a8bbcccaf93380cf4a5ca58a5548aa3a6244599c8bcbc45b16be9312a5dcaa9e69651666fb7c836d0c97bec97821222514aa4d7ea32ee594aa901a0d5caa894c046caf6833320212b4bb29510a951c06836f488f32433d17a28eef331554066741af851ccdf64a4949298a8935dd9491ddc94d067e1f2a327e572de4febf3d4a65eab)
(k 0x28c52a34a92aa45d1ad32222ceb5489111f6b517ea9088b3f12bd6d870ddc3886491d51ddd035f17a50552fb44ccc9f92d0cf90d2c2057650553337d891d3c46895489f75729e2476f46cfda618f4f25e4569f4b62ab4679435f8b3b3d7a42d52154b792932a2c8cd044ab3da61a67153d8b07)))
(b 159
(b 157
(k 0x59e832913d6793d96849cf6434b0cf948a38891124ebe59cb0cb49ed7d7a3658e19f2d70cbc6d851a04518b949d7cc4a8a62682bd7c9571725fd4236cbfa8712bd29ac728ab3b4e522cc49d7cb28a3a099ed3739391f2b3296136a1a2b3dc323)
(b 103
(k 0x12b4bc9d8afafcb2d8c4e96b3f8a82857f4ba08b597cf4978b316a96aee824ec5fcae2b1922e52c558d1a5d065628455af6462bea11f6446bea8d8c51d2e5ef918e2f448edf6d277515094d1465bda74517a59da741123571896394169cec2f68a5065b2fb1897bfcbd31c96b4ca0d467f29)
(b 187
(k 0x2445aaa45fb4c5a86aad52211aa52d5b63e494b855228c948715d98e5fa35a69508ad559e33ea646470aec5dbe446b3d2a364a8be490c554127a6c8ff5bb3d7e2d4a6d442d62b3d22a3465ef951833ca3bcdecb6ad2db0915cdc3411a25cd6a5195b12b531fb7b54bfe52a1)
(k 0x14f25a911cf3b0f918e1536f2bca5425bdcf2324645493738595fc62d3c48dcf6f6994117f9709f928bb96b9c96dbdf616a27d7ecf13e4857eab12abb25a5849ec467654cc54085fc55524544f8bb7fe2488bed2b9712a4557e222f924315cb9262d4888a6c472eb311190afd9e1fecf638c91264f75b115d964366225f9262dcbf5598e3842ec45766f1215cd560ef2312b155d92b0ef2367d54638a918f454384959e571194fc55922dc38c84d95f8a8b3cf988a6c958811565fb9cbea9b5102a657978aa82a6cf49d897c4502f921854d44445f6f94da8d434b))))
(b 147
(k 0x39c73ab46927a39ee6506b656c6185d9bca2d9e8319167a0cf4b085dd0622e7b18a30a396d84bf9f8bf1f2570872b6bf3db9e96b916a53da60d2a908b5f8bbaa5934b508c92a628e7abf0fdabbcc44b3d9a0654fb9c5995551d142ae96c922a5d89f142794bd46bf2ee2eca3ac8bb28e125a5fa2ac51d2d3fa0bcd732b19a19ec319e334b5a0c6512464248c34ab3439cf23e91148ab4afaf6ae2a6bb2a6507869105aa7d2ca0b6cac94fa9872aec5d87d72dbe82384b52adfb8714654c166d57c8bea5577418cd9d523642eeb28b1762ee4259d94798ab51a22fd14659cbf286a3b0a8a242bb16ac388cbc8888d6c926234aa85aa44df11142f35d8afbccb3cf488be54650c90bcd4555d057333)
(b 179
(k 0xa112abd17a16ea350b342f59a2f451b3442b9eae791462ed7e146935589d2861ecdaa323a102bb50c645084aa85664a4a1cf546b51421110da7bbca8546f90ee498770fa9351afdb636cb30d2a3090c4576445475f1b75114628e22446da282a3a8a4c5d92d51a231d73ae44e929678d91b223dfa4332f29648430daff51894b3c67b249d8ff40a8e965bc5097740bfc63911919517fd5ca297e8896f51d2d5a16659088ab59ee10b2c719ea0a46bd8385ebf417b53438a1136bd142852be9388b3c5f93d1ff5149865344689a41fc7a4a4daff5096f0d379296d114f118ea8d9a142d92a2fd0c364acc4f87fd447f9b54236e3aa306d13f2951b1d72c5)
(b 187
(b 119
(k 0x50c95b9c8d19a19eb738476e474350974739b530865252a15c95f2e51a950f66d91746838aec909218aa2d532aa55573415588bab445a856623492a7c95c844fadd9ebf11a4ac67afe7a2ac5f891aacaf551a4bc9ec9189567a7c8d54dce284334a191b3d5350652a319e36c2e6ab4190840b3e5a254509414aa8c3e8fd2cf414aae6561fc5caed7724227d6651bf42fd764a5474133e46f3)
(k 0x53e5c4052268895568955ad9c28acf5712a504fd518bf2563f5fe8524ea2354b309596aecbf70915186ab14da9a82a380aa459941519610d39d59ebe71c34e5c5044228cd228dfb6d15651d45424a459e52b322e4a53a55682a380ae44a54218f33133598bfbba84bd448f908d59ca4bf11ad5202950cbca542a3548b30a159a5425443a856663ca46194349917638a188d49db576f3126bf1ce5f8951527d2826d0da9d50a8d72db))
(k 0x792e227f3e69ca2e1567b7c8c17f2bcb8aaafc5fcec5fcada6a11520faa9bd8d32ce5f14227da74b918a1326d30f24758a1e5a74b95b348e8b3568a3509674a8a93c89f2b58b3318b0722240480ae6425fc88d445b552129bedb572a11537f89388888cb6530118ae199866b4d4d3e4d528a406521f32110161a8c7cacf128b1715d9295995590d94c49112aaa31724a547976988899555a8e034120e59c4458b6316f69d3d5a15abf50842b159acf9185fd3d332a22cd420faa169b34a887d699291469f13b1149ae65757))))))),
⟨(b 111
(b 179
(b 124
(k 0xa3571828d16659d57228f5a78f16fa445992bb78c10af95282f5aba046093a28c31a35032714e5e8f522260a6c60a3d3a1fc3c4fe510c228319bba469b23d32468ab11e60899558c35ea6c96acd025925a2648fba49e91caa9557895530d232ca9c8c9191031148cb29bab89392d4d9538cbc6422b2991321cd02a326a48c5eeb4de22cbcc8c9396c93a8c91aa88d61a9ca0a422645e8c64642461c8e4e9b7690517b5125b0f14691c9ca8891d557a48c91eb46393bb44b61ef5478ed2f2f12830f05d2e68d91c9cbd599c49690f519194c8d92433722249c4fd1e4227e67552b3411472d7892b23c2f4e69928d27768439c3191871c6830f49dea95)
(b 106
(k 0xa45998627e632724ec10260a73e1c2c3ab9233064e9d2de3c6ae3c64e55c3c73f97166998edb18ed91c9d1a811e23464e30c4d5765992e311de3c586414b7bb4b3bc6472746868d440d461b45763102e9ac7695546814c877061e15d30f07f1da81988a36196791bc5521ac26663cb0ae3b5337711f231462476703a057a711ea3b41cd86d7927329c41c6ce3b64e8198861bc632952aa23f55a8a4a274be8f13995c99242545d2af10f7489b9a9df411da3b6ae51e1e51c82c9e435512576925a8a1f3742662565350e6829fc18d02a323e1acac9fd028288d2b24a4fe8174921769ef5523e1ff2a4c8a3ba55f4b1027b831a054711fbc9fdd32d425a2264f5159789fc78bbe3228cb6b646cbbc0a2a34097a4f457f549ec966a5064eed0c6a796f939270ba1142b974598f5460f533d540bc646a1)
(b 136
(k 0x28a6433d830d099274e6f5156346de32ce61fc16ac4c3868709cd277a9c4288f12a33d48b0e1e26fa44e232ec12c834a764e65102c38c127a912b281ab8b116281938fd54448d76f132e2beaa2c61a65e46e108f4c85795c91b8502bd1861766223461a0647272c8cb123aebc453a46e1122bb8cb409572ae5d27a4591af49aaaa30e126c56f1970591c9ce29b11f9a95e2f4bec9cafa08b7c966e234c38d8a6e4e7120a5f446a064e6591acc8fafa496ee4969a2663253477c655e1fcf52628f242af262cba09191d2af0918c91f7eaeccbaa892cc49593192bf66e28c7eec42edbe1229c82b2c4f6c628d36e1195b7abc3989b8298bb7c9e46a111a2de12aa8a1434aac7c84c9e9a1cc23ce74b24b4155662265410c395d563295)
(k 0xf71faa32ec8caf644455d5666f12aa262f11eea3232ab6c90d1469b2aaab658fd2b2e15d90f1567f156a32edd2a125221e637e90f2932d6188f52cb7d04a494961cb5d2b3))))
(b 124
(k 0x1351da596aa5ce832108d5dc24a0aa44e82ea356621e8f548bb0cf599849189953956790ba12a132b8932285392e5d68aa4e22ad4159c558b7afddb091a222aa5034f26a0775fcd434d041cc5d96ca3aa8bb91cf468b3c1ba4611cfe1c43ba254709768aadbc90cf49e9212ddac47e42a37895514e5908dc5a3c9886546acced11e54dd45985598b3c4489b2c90d2a3314795576c249593798c85f2c1)
(b 106
(k 0x28e8d06544c8c44b444788b919863b53a3a4c328a235db2344923262416473d1a3092a5023bc59b0cd148c458a346984788ed98845919e42a8c29ae62a938d3c84909a38f1242a921f3d316ef4271e21347bf8efbb853d1aa33e4b794f5be7a22612ed31622efe4369eef9188d1e32128f0968a84aa8ed2aa4dea72124aef426623b428eaa4d5e32114709689210ca19429be88920a6540bb646c1)
(k 0xf1146475e25da844c63ab316fa0941b392d50ba49e8af0af46964714d8ab4a851a243b89d152992c92544a6c5b8cf538735992a2dd1224ab330853a3468adcf259c61b45527109d27aaf918afa0a124252a4f432bbd412631d59a069e24c47a743ba64928d167a244e92165857081659cd05988bb68877040aef0a65469129b0815d8691a2b744acd820d15b9c423e6251da2475093c481328b7304cf38a6c4691d11e61304e24f4cab316e2ce9a0aac10ab476898f61a25622bcaa8a0a3e46cb1315d9472dee191cf42ed1e51c398afc293db7b8646ef0a370c243993a3be621cc8968b3d42ed))))
(b 146
(k 0xcfd044256f4d2aa21377a194175aac4d865c594fbc8bbaac8c53a862dd133120a2829b6790f59840c9458b3e9a3b44d9470d19e5bdab4105dac66f211365069e5a6930591969112ed2d64cc529626527536cf24a29f254dacc4d8a48a1aa9953e4a68648e5abb98b944099d26aa097982d3c8288976d56464ac4d83ca6f3f370ca27cf37f2ca1429d0f265df844a761f4f1215da0662bf0c2424479a502102554496f15221d4e3c5365917a893c89d10255152294f250d3a097cfd0d32425022a51259999ad6049b0f21ed4a4b53a385025929e2757a40a261e43c4cc3be7cb228677bf9430ef559b8a734a946aa244868228e124853681328c0937d592459899d3c926504351872d3d664da251add)
(b 90
(k 0xa11a225c44ca646eb13568bc49189097794c8d9e33d66485762ed2125a4ce46cf77b949085908a8d262a12628977b1c9893d2532321f41869e2f5)
(b 104
(k 0x1db2114190cf46eb94cb8b31092ca6cf50f2bf6885f8659ebb5ba29f0f0b72f3c663351ba167312fa11e594090f72d046ec25da7f17e2fd5643c46995ba43e62a311a195026390d17f29728650e28d0a10d28d3b8349dc537d26e264b79a65e29e7784a5c5e879528d20d22127b4f46b944794f9991a3acca81769332aaed07376cf5eb231daa79bf4694f2137f9999732ea54ccbf8dfbb72e2669ea129e29e4905a3470a064628556ef)
(k 0x19f2326255bbc1a4349658e2cc9890399448991328d4dbb498905ba9234db94639419191d98bd49a8a72472f14353c25da7a9cadd1564bd8e4f566196a15184bd048e97da0a52376127f29e705ca5565223468d249b9bfa7cc59e53c67d3613230e65044bcc7763747f9e87f90931978a717e9311e25eaadd84cd49e8cf0feb7a694d728d108daab747aa376853b44559fc0c6e568cd433e9a32c67d3555768b35f8a11370529ecf72c8dd6264a48cf7f11a70d3c6791f4d0cf34849b3e9f31204535da5faaddf0d17e504988cfa0a127f0d11a267a0cd4a68d109b5bd34cea3768677a86753499cc5df25))))),
(b 124
(b 111
(k 0x2cc5384c23d662915153904518809a5690992320a34478ae20a04a88a70d74f1774720a749796f9587ba8c8f0988f2576fb491923f872336f2b88d945324c447c7480cb49ac6c265e20c5db2b20a54a3876a9c56408a70aeb3468385f28f4a88f1f22b2564115d524ac8ecdc14f21788f78ed1ca794f958b2d8e6e23b65a3edd32590a7b994b8d8bd919231db370ed8da47952b95114ebd182b3b48a306a0c4aa9d17ec1136485ee234a3955daa72564ae6ebd4ca24a08b3a88a0941a8c85e248ca4b3c9c967b4c249b941a4c85f22ce8f2c625e73b9ad68d1568118222c9d549513a51a2ac3ba9d325926e59ef21ce56950d228d1a6785397951d56122cca72f2a3b3a25db27)
(k 0x1231bf2f1022069e1972f1b1363e4cb371f265ccb270815191b38f271ea24919123e47c924899b8d5a24bb93a347c94bcf84dbe6ae4643b63e8cd0ccb997ab8ed1c2f9b3c8c37dda48df3371d248cc5dac13bbf84d0df3274691b081558815d8a480a345d92d7c87caac78aec768cf5e8a1be478aed7e41cf92f23743ab9f4465e27c81fbc4c35384d33f1b2132747556591d23a53a4853e3e54e5ed7a89a3a64243377c89ac6c9093591be6de2f450f6e5b166970ee8c8597caac748f914afc7689b7c93ecfa38f72445997ee912611f97788abc7e862865911faadac25d1f7393be51aa9))
(b 112
(k 0x11b1da692de911562af061a6de7d24a9d09248cd248cc3cdc9b9377bc6c34c9cca8d29e1a494cdc76d3d1a890a24dc8c86967d1cca1249b9f4520c4a1e5c98a52708c3c6ddb372324c496a7cc3c6c98ba59e0d2dbc6c4ea45db472c832894c272e1968ee9938ed091b3cb3ab232242af7694b4659f4744ac44a5d23a4b390491d5c74c9c4e8af559232acf1949c28c82746a7776964558e95fa543b5864e9279192759c92cdf5689468bb25ae112d8eb3ca5922475be2fd76ed2d6f1212344a5cc59e49d564dd7ee9a3a648f8652ed1b76b4c98a3224737177471e319a795111da3a6eed6f9273de4a23f2752c98cdc203319097f470af8fbb4b48af9897712557b44ba94357cc6122ac33e23319bca5d2a1)
(b 130
(k 0x1271f22cef9a1997357431134b8d8f993a349087b7b92776894c6dd3471217b92b26f2124b2974a8459a522bdee4f440d049acdc84c9ddb4d1aa213272cc92be4938b14db3c508a1aaafdd255451d66f9142bf385eed127a70880ac5d265c1655f3732f272242266e4a64ec1112938a2a97c889144aa937237272028946b045db4dda57cab89f9b8bb9e8bb949c2f717e5564e3052207360cdcb7c9d76ed50c8c28682505aa51e42166d57c9470bba0d0d212ab2f48ddb19)
(b 106
(b 111
(k 0x3a47308213d909573e2cf7b93cc5191be304ee04f0e24c78adc49ba476a3c821dcf916ef1938312bc9e84c05fb641060bc6427488dcc5db27468572324ae624130b274a878b04e9104909f2235da74c9d026504ea8c990fed104ea8c31b44c2510d1246a3359948c829be86135a34345162bc57c8c91cbd4653d32817884de42f10a3384c7237b98526f595bcac881469577718226c469cd1f31769370814dd649ea4e732aaab23e28f59a0b45d2a123a4dc9b8afa3c86628c89928c4eade4648d660aea313629e6546c8c3bc39a3453d02556a29b4788b5bcc5da52ca58634d94bce937508afa7cc42bcca46c8dd215ea323a14321a3cc47689d31c8dee89)
(k 0x1c47688114c6c4089f0cb9724c9c8c8811db4f1f33746a24389237c9270f957b0c9f0e93f9dc0dabb788cf3b9c48ca543d817918b594bbbcc4c5c8f5689468290b5c6c53314642bde2679318d8c31864c64e21052815d8414f9f44083d19f197c8c34f9211418dcc5d289a3a64578af4699e51dee2eb1916f7895e512723b84eca5e28d7c85f2248cd1d3e235930e22ac90a268e49d1b312de65d1b2374aa48d8511e8bb32b4c8c93910233c55a2d33412474f789237b8ab14729232266469b099919b2f72621323d53c57cde46ed2461322654b314db3df248c9b9bf263771cc9c76b4c278a3bc66258cd1bb6463bca3881a7bc632995d8cf1da496f927159a395d22357a08a38f4a7a669654493c866f3124250f7e23e774cb45d2a1))
(b 91
(k 0x9d74abca3a4e4de4257462d2caccde4648c8c9944ba742bd7665a0474aaf329b24e47c8fa76d247527a693d143a393d62cbe322bc4c832a9dc2c50e647d462051e53d32bb91d8ca18f125248e9aa3708af2425565e34e871926e26d3223da7235d93113a1ee321ee46af6788b11ebb176cf1312985d90a6d97751318f897ddc84c9d212cdd23a498a759f51)
(b 88
(k 0x11932e38c6c2c865cb94da3c9c32943df8655345bc668e8929e2368646e6e1664e3556f44b041355649cfa448890771d28d96d5e812a2ab112b114861dd4a1d5c5ee3689289270b39724e49ce2250520e63117743388312c83144ddd1a991754c9217491b0f7230c344d1ca2a92464bc8da448da373e2dc154c69d29e8d2085b90447ac459ce646ed61cec68d33659e368193937247b726e266479726e4d23a23458a042e91c919cf62236df272c92723b69237314652a4c4909a5948b4c76624667b732634f2e646e9a48587374ac8491d98937a6c9c6188d2e767939675ec8d12c5)
(k 0x22455d44108c3a88a344a648d8c3448c3186895bd5251112248ab4ca345d99454951558ab5196330e939944ad3a895bb1437d8618b474e8990b22a6de51024dd5328d14615967a64b2c53b95109215ec32cac4469223495e24787123c3a4447a5491a3482254b258c8da34b1a564ec518ad332899246311634311ba182cd44f99beac28dbc8c8a98d967186b16f923472ce464aa4ddc21556e1bc33a8d86c544a9ca593923731919238f9318c83d26e8d24eb134c2051a2c4b24652ac5b18a5b149e8c39ba631b0ef61c76a234c9b89baa5238d8af74a349889158d1ca0a3a16e236c73d15ef791b1512b3)))))))⟩⟩⟩,
⟨⟨(b 116
(b 168
(k 0x1371cf4f18b0313b4dd12fb1119194731606a12be17a4454230d2b476d82268ead73844af491ab5f7331025563240cc9156919558ca25f651cad2522aede6499781a858a2b44aa042ad46a169889112224225867bc5aaa70879ace86ad1e62355ac573c9c1e6224cd4f739117d9172df438194308153d1c5e8ff4adbc88cce3629b874b448d57410536df4755de4498c95e92155d54ff12155881648ab51d0e4ecd0ea52d5a1924aee3475795b25b4f29e8133494c0ca894fc9903a5cac6dcdc408ad15a66d1ed3274e893cdca8d3c49ceea107b4d9514592b0328649d8a811fe51e4ecd558ab26edb156cd0857f96346b1436d1a1c556b508da7ab5860a18bd44c387b8bb34928a530ead9dc0ca196956c9e32e3)
(b 176
(k 0x27b3f27f5727f272964de4e8193744942c526640d12444889668e2d34b4f4b8d3e4e49c4449262e4e719b9372335725b2711156a258ae72364dce72869639c5f91f56d3ca7a864e2244dcc2ad14a4deb6951238aa867ed31fe51c4dd6a53d6e95998b71cea5c8c69cfd42db25646c93a848db6ca7a8250ed3034e85463f4f24250ed303558c518b03286db618db2362b6870349e322e2ad31c5291950afc81943ad8a51b69fb888ca7d42b515a46430a75164653e2ad2a36ade7ee327e2ac55ebcfa4452b2d31bb9893c659246d696d8b4c6c5c6872796893c6c4564212d6e17d469f2367b18a8dc46462dd4f17b4ac6ca78a1a1c9dfecd)
(b 164
(k 0xad192a32d2b70bf2dd2614319236285a73f1cf33232e3ac9231c73f17f27bca2c2fece27ecd2c3338d8e79b94113a73da473de64e24dc69b26656c9bccd3a40c57b8e32c72062851273863a55a62b464c9d8a15581c8499a8d9a31c9b93790d449f8cda195595c6490cf5c6ab)
(b 96
(k 0x127206232ad3cd12fb39c798a51cf374ab4c4f9559995a50b145191f7989b2aa7d0ab5f818811e44ac6d92cd2823245559b19a394119a818d89ea06be5044f6969f2829ed56069b8ad30eb526e8926e51334812867ee3)
(k 0xcd206a12329f13eb512a2864614adb73856cfc36e8ea18cafc6d99a2d5c6c3137aa98640c61b8c4eb34a15789512aa50e78f8cd49e32a15fda446b522b8bd2fc5fab5262b45a87f50afcf634c6dccc2d67ea1142738e76991962ab481a7e2b586e3ac8ad4cc348f369cfc8f8a1818c573c9c9f95f61b8ef28b0ae5f78244551143653d9112062bf8bbe9ec889bc8ca7ec25842595c7f8d92337da1a4c19d548c8a3b34ea466b624ecd509eed21558cafc9bb14399ce6187d8cd84668bd1c6bf3a9920aebf50a4c7399a71866c6eb61f6bf509eeb239c40d422559b4711791b144e8959fb8c738efcfe0727bca6c465f64ddb649e0656cc3207197190328e79b6c27d2ad30db13ea157b8e7ec7)))))
(b 112
(k 0x2ac55b0c798b0ccd86831b230cafb88c345acc7994d70a8c698f36293f9992708baacfd038c93f13f8ca345cb14509659faad5e40ce34cd862ac93903568beb8e7f198fc84225f6275c640c81a932723650cc3d548dbfdc681cfe32284afc6c8cb6e671515622d6a4896314b4f14222d6b3f30dc622ca788b50a8d8a2b4911234592771a845953f3f6989ba7e9d236c36d8a11c67315aad94b8ca7e8b2964fd56a330e0729)
(b 164
(b 96
(b 122
(k 0x12746c93bed0313f2bb8c81b14938a3b78bcc9e061736f9bb9c6289bae5cf33)
(b 92
(k 0x2841adc638d924e57f6f26e2e466949c49e4257368b2fa5f57e48d9b41b7b9c9b8ad27e3269ae37091b6297351246669c6236b59fcf4ba985a892718b3712739e6d3a54449e9267c4927a9ca49e95f62857a7c5253f276694f13b7d09556cddcf33)
(k 0x4745c8b356cdc4fd2ae113f71c644accc7189b93937207df9f99b29192173856b43249ce72972917333be899b24939e471d4c9da68c98f9192ea530b99bf145c8b571859c9d5a4dc9ba24718b99bab433651c61c6e115c7d1622468b346694d5e12ab52e466d4c4ddce52e4f2933d24c29372ab41e28d12f21534304a664ddcf4124f531ce49c9e9dbe8a4c9d330ff26e9d5fb9e3e39cbf27f292823ff0a39eea4deaa4f27e46d37a889bae4aac9ce3699032ab2717249dcf3756d94939654ce6e546071f4584a96556b9c9fb8c4fdfe2b66f29233033393719a3363638e7e505f681c649f9892f2fb5fcf466ccd5f21141439410f82fc6529a6903207198f89554d0338c9c89d3c8a9a9ca4ce4f4baca4468a99499c46c7d16103a1c655eb7)))
(k 0x4ac2dd7e81cfd3328327266466824cea24cc3ee32a93147d9cf27bca6c5be4634d539f93f818bcd064e3144a84b56b9c9fae66f39133266a373888cce365bc51b8464866b26831993862ae4998ad93832a0d72e79bd24998a915259572e734e7e22c9fc8c315174b8d967819650a14ea9e05d4eb9e934b9393f16e4fcb2c9d16e706773ae66f291722e6522a3113458a24ea317593ca4a1cddce4cc3394d51c9dc31d))
(k 0x2072914791a6ee71f631606a128e4a6369bae47991131b29a3850ec32918b4f1c337738b91e779445f62ef438dccca68b950c5ca35e630e665c4578876194628f0e89282366ca9b1562d51a5d686ad11fbccb5ce1745ad351f708ad5c47db64d5903b1d34648d957d06322e4519a6a11a30315a524bcd2d530a9a2f5b43ba95396b9e532728e5064e49e3e31490aad8631493b9c888f6f35788101793ca546cd)))),
⟨(b 179
(b 116
(k 0x444df9acafd9d5119a1a56a5dd622ad4a14add10ec310eab162932fdbc58849b0cddbf8931ac8e911b7cec90d44da26f2b57d119ea54858dd292c3be9212c6cf071564fd62e52ce2ce225fe869695329b3b5463b19)
(b 95
(k 0xc308f16e73a09418282373ab949b549c99629857398b7499678288edd642ab21e27e7330e864fc13e72c346856ce494ae5a210ab558a8c55967157ad2c8b512da1afd0a50c88d067e42586dd286464235ba446329111aa5142b9a097f2fe4115195b563a4e4a1dbc50c1e6eb3)
(k 0x4fcb9172b116e9b0aeab1415fb742c6a64fc8cac56e28450ac48d5cacc9089cced663744293945a8c254e5558b911a9551eacae42cb791d358a4ce43dae6a22c5ca23b519dacea30e21a52a346724463243d72b31464e5c2dd3690526c9d9813b85cc3cda2352aa311623546dd0635186ed7e22b39e87f1393d99c21c44bf2821ce162cd3a9b23acc8dd0caac9c8e6b71819589cd263aa36aad45be6e12b37a893d1578141c59ae4b0c65f6275052f24e692a6a8ca68a39eaccafd461e2662e45a9b516b32a2236c2546725469aa38e967274519072542a9c6be53d1e23c369c4afa5666b11462bf67388b346ae526c3)))
(b 167
(k 0x33c8516a50d530f1aa518cfa454f958cf0b1c496549d0c4fe0a535462c59f0f13f54b86675513f107b0a068632458c3db31728117250d0250d6377336665444a96fbbcf6575f19a595b62559e2acc4b3eb254c6bd0e421662a54775326cf95c74a988d27ab1678db17535e0454a4c9eacc4f49eac4d6cf3761e484aa94d5ca8c6bb3e3a2c459aacb9858cfd1acf69859aac9e89372b3dc32d061a4ebe2d5c254488c7543384d345899a9f8b186b1a99330856ad446d8e59fd0ce14e8db1522a6a2a315f9eaccdd878b10c358964598d741d634f27e2c5ca30c39ac5ae50e0ea91439f8b56d91511aab58a559f37)
(b 183
(b 116
(k 0xab4aa35531474959c58851086a1186b112658aa4266b51b6ee37552710a1548ab69a56de32455ac5ca2c60f2b16e284a1cfd3a5d45f94958a4d8612624d536f6e9152eb431268aac557212be24e422de5360eb187855b4e865c50f70cb4a6828e934d13358a4d86535571d)
(k 0x16113d9dacc5363aa3374a19c24e5f669c5450d922acb1618b7166c91362c51ac333d4c2ac55acd422ae3a157211ba8507b51a8459b846ac756a2345b86b55a5428642b33959242c3d8935bae45b88d4a84372aada6332dd242cc96eab0b35c9ba3ed1d2ff432cee15599d534128654455b8455b4c54a84fb958d327a50d6eb3286a3948a922ab528c88cfc1f76746975a1aac5a93f54b747d8b949b0e422342baae3a8b16256553909119497516aa30db6a99254a4c85a894516a1273354ca4b8cb42a5af21a181cd36b5708589415b94190acc36e72a38ea746b8b3a8d8b368b7e2d2a5654917367548a91155a93f115535516a4f566e11862e6ee5667eb1959a1157712a6a3139468e154b765a24ca68b1b88dba8a8cb88b15bace3b0f))
(b 159
(k 0x67d051513fa0ca494cb42d5f616afb678912ef6f19f3f16afba0a5a2cc5a9c42d5429b01c62b77b7b3ce52debf2b)
(b 187
(k 0xafde46d9cb430cfafd54548cfacd246e8b333381302a39ccf48a99e3ec49c44465f76738682584a0b747db3eaa33b0f21f43969432cea1c84beace28e8715afccca48cfac9672b33d2b29b146e51498a91552b3eaa484c1a54acce46795151b94455b224c68a8552b9a093d16b3916e1a56ae50a1369c39dae45a9159da56bf2b)
(k 0xdd4b46b91e33d566886db55722cc61d6d554f45c56e72a7b4396c3ca68a1d7d86555522ac84b3c2e55341908ab14654ae45c8612aaa9b78b117355afb0e3a564505b61662c55741b3aa45495952b3e33332b22078e2b73e2e6764ec8c9e4d3282507b643d412b941a19c258aa6de2e433d626e89dac573851735baf8dd0dd529a4af8c0dbcdda0d0c478a955b846e8c3518c367d543887d559598c8c35cac6ef2b153aa8b3d7e2a5645d677492b25d59f538ea5255543838acaa48ab3c456dead8916e9a341282564da2dea72d282505524659e2aeb31d0d1519bb0925a6e8b5add7e574f)))))),
(b 147
(k 0xace2c4d67b4f21b4b1d22ed3653d9e2ec748bb908e9377251d38ba59fc2f8bb8c8c1aee0e65d771678ba5a6c9e85f9ee4acf2cd1ca594b14ba7e2c67d8cca4f54bbb94312b8309ada7174b06355d8c929594882e58f563a55e3f67b930fe4f5222ee8f5b0fe4c68e2341b57731acddcb22545dafd212634b0adaed1b3d073b49facf24cdc9193717f47678ce2c49e9c4a3c848cb3c36a34368e635a6d479029b5d97b286a7176952ef4b8688f17e11a4dd651ebb29652d1aaf1facf74a64534b1d1e4a042bb1a22634726335dd84934f3546d8c2e37da097ba3d0ca1875eeec7239e8bb177351a25dd1c46c8e422ec3c8ebc7cd44dc8cb18e95f4e6544bb75d1e9727)
(b 107
(k 0x1432fa4c6b24266a91d3c4694311b4faba24a7877bb957819232c7834bcb233c65cbd7a992be56c8388d5666b97b186fd5c3fdec5ed6c604feb78658386579ab763978630579ea6c31bdc65b3c4e83920e630726f329fcac90708a56535abdee7a4d5ea7125a1a8719193db197d263033073517f5948e0e8da7b147f97797987cb92f14ddd99f632ae6459e4d446da4c788dafcc67a58cafcc65e5e55f2821767b6f91e2c4692fbdbfd8a48c3b94d5194d11b319a94191cf4b785dcd4ef09a7c9c5d95ba68bb88dc1c1c24d0c488499ad8c2ee435b29220ecfb48f132dea37d5e4864e651033991f28735908bf35abbaca3e622fc97ab2f5286426c74928658c53c0eb72112f87ac7352b22fe822fe4a4c5bf075585ed6c8493dbed8cb196f0492cb2e422be1264e7b351c2a309baed6453b3dfb37)
(b 117
(k 0xa3938a7a3b3c5389774acc435564f486a45c218d7e2fcee22ee959b4c2e92f9390d4c49a9cc3fa8d4e4243f935be935759cc18dd624eeb9092724e42444eb4b24d9598b98c31825389ce6a8b0ca1365d4587322497a35be23f2711f13c1d02a35f87f28e892420c65fa49dc8ba2c1ccca75ac59e28c7a88d51c7c4bd46e90872f8893fb3d66c5)
(b 157
(k 0xbb15e3a4b211e495d9316fcdc988cf6f8badf4beda5d34728633c2ed1e599b846d8d5d246a315e20556e9938235d331448af17eab06a2868f4d97ebb4cc0c928f5126710de48d7e9908fb1ac5762aca1abdd2d329a4d42ce0c9a8c429dc291135d3c0e9e3dc4693517f59c1cc49ebf54d9b8bc9cdaf65cc1cdc2e93dd393149dafc59599bd8d6f979d72de3965c8ca636305d3633798e0e8e23c4091f2fdd24dc399745dd651f3119719a58d3d8cb7a9627abf14755b1e5ccb92724f3d0c74132f49b188fa5e2c5560633de29387370d3e46c5)
(k 0x25f632c6d318a48e42a31a615ec5989fae919e2c45dbddea4bc51a6c98c8423d8afd0a5cc58a3f5a640c631376993ba4bb7b18a06d5fb16b647d7527a9b1a72d162971562066281afdd24dc86c5c8b89bcbeb6c512d9e851ab98b1a625ad39ed3d8b7b7e8a7c8d572b6c51375d95f15655dff831fb5b62e3dea7110212f57b15c2658adb144bde3195d8c52ec628ff81aac5792d5d88b0959aafc38936bb4791f23ebf25a14d5ebb5598f51c7fc0d033115e47d962bc34c961fd5ef511e9b5dc64a081a9b4f70928d62c8e4245c9ebd465c34a5ac401eb60db2f0eb5dc5c6a29c36a36c612446d3cafcbc65c5d2ac57e8d312ebf12aaf11e5648f5f84ad041b64e34d2a7315bbd98a8157cc44c5a6fd2120da35469360d54b3f8f55d895063035faadd299)))))⟩⟩,
⟨(b 147
(k 0x30cb49197aaec51afc988bf282ab0e2bb282af46d2c988c32363674314d6c5d9e443ad4e24651b0610b249a7d8c318ab2d4921c4cb43131a7d6d1b3d1865548a30cf630c5faee620f5a5859adaec56cb2c346c8439a4286838b0c61adcce144b207155d6dd24b44dbf44dc657655c4dc6c578aba0d1c26e8630c618d6365068e511761c706791370f18626d76b5989432b62ed6a30cff3d28e51c5246c61cc61e4f56a9b2b83394461d2cf64348698d5dcf5c243c93d8c1c6f34318331813a5ebca788defe97930c35388f5b97e49ca0d2c9bad4a19419be0d764932e4b447eb343c3aae14f18aee6e2f266e62490a330e422322508229ace2e375b46a642eece52c8dd6c7f9e8a59c64256c3390f3d9643d9e5360f3210248eba3d8d4b3ccc56e91)
(b 119
(k 0x14b176f718b213f49e90fc78a3908c3186b323e25abb47aadd209398cf49eb144f465c866f8f7e9c49e931398bb8c8c561955286ab17e1cd7610d5f3115f19024e3d1ac390846b2c7515645d96c522e485ea96aedfa2ac5ebd4628ab8788f46b0c242553dc522f2312251aaf74a649b8a3b0c87cc5d24944cc6426707315d898aed7f48898d2c2fe62632c64de964962c1c3d8c51769918630c6195eb67118638d0e7a5fc1c5322be6fcd1777926e2656b4390849141a792d15741c599398d6cab957c99972cb37b58f5099e3b1737187311322bcb6b62d36b30f5ba1d649896b9b857d6e87211932a90316a210cac52495115f972c8bf232bb30c9bbf4e34b468b3262bf2bc4594d17f31878b328e3e57b0def1b)
(b 111
(b 167
(k 0x20e5a6d7311fe57f26b48b7a69470c39ef045de36623fcb58b767cc4ef2712fa68cfad85b468bf092c37b88f2dc2dd167719e4d98c74868a3a890dc08ab19e2fcc75119e3fcf716cb6d62cc51afcde2dd363f5d29318630c61a8ccf7f851a3c6fb0d1b01)
(b 157
(k 0xf111e5bcc45b8c3cba3451b841fc8caedea1fc55c0d321fa24463315b8e151de4468e17e97b0335ba242654e4797e739898ca58b317e5591f0a33cbfac9352cf4b27b471315397f7d131cdcdce649)
(k 0x12129e3f5fe7badc748795b8f50a326a24422dc0b56e1d51e631fa1e53b5f209632d2bf27a51c845bbf49a8cf80ba44c56e9a8a3808a370bd4936718653497b0649ed6a5cc4ad92f137359892761c856e004b3ecc4bece70855bc6635f0c3afb1f2717957e66bd7a91f2beb4aac938b79acc493b0dd212455cd453e6226ecf5f22e32e6659ebe62c59e6333bdbc4afaf66cc97d7d22e1131afa5e59e6ebd7e9c45591a2ac75a3e6230c61a6c61aec29dc273186a37a88f23a7bb0d190b5408ab17ac30e6bbb285e9cd9e0e6217592f8fcc6422dc98d6c98aacc37484919626d6f5f1762ad9632d6ef12bebd25e2cf4fc6b85fa99)))
(k 0x1f467924678c35f967578845e8a083d5e2361b5da04988af0aba1c7dd2484618bf57cc6375b262908bcc848e85557cc63617598ba457857cc55661c6e8e512f20c72e3a43bc6d83248578af8fd0c808a5d7d5f1bada349b8bb5b95f071b3decb394338d6c5fd2e36b5)))),
⟨(b 106
(k 0x1511125c8bd64b948e852e531b15549b15bec3041abca394718b2f28fc114841d1c24d332f2ec7586b30ba4cd2612d462bd922243da644cc749790a3fc9cb155ea32362651d10e5e23b438f9133fc45632556531b4cd5e9361bdc508a110f1f648790b7989cc4653f150e62d329988b98abbc418ff39a3a4d449ca42d9ce62df4b91f23f3148c8f86d1267d6fae50b5189f08953a543d8a34fae43992f5ca164c4c189fadca439cce36a513e2671f8da8eb112e419134ce5e4763e9961899b0cf71321ce3e3166b311864942368717d84e65d41fe7b4c98e622950651ca4918615c833398b11f8df17256d4b1b13f3acccf71557b1c588939c952d5)
(b 111
(b 110
(k 0xb71338ec4490823999338dca48391b7891d7b92911d5bbf4a9bdd2a45c21626f779a4c4756e2443aaa499adea645c53c4de62ca7465f1d88b74488a5c6c7fa64ba4bc4cdeeaf2362665f1d8891d093132260da998ecbde6b306b7e92f2166a16f96bf439c35294991111197ca489bf5e21671b106839299cbf44e90794bdd5e54c4465b4725225c41a16ae90cbc4468f1325e4ecce3aa3)
(k 0x23c4a84ac6d46fd2524463a3cdfa4bddeb328e20e224748991ba8bf54652d332971b94bc4438875c92953885a1ccb1bd4629c4e89f173453c89f439e6971458d89d5ca8dde226fd262730e62752e53546a728e25d3a0da8751ae5be25f11167470f3312522148cbcc42ca662730ca284a29468516691978918d87389bf4a2931262a342c2c264ca46d46b908b9514cec25b518a34562227c5ed4254e672f2671b94a755ec71115385bc755251c63951ab91da5c6c8892fa3c4c6386f8eccd46dd))
(b 141
(k 0x971722e52ec711d5989f245ba28c9763b2426489ae58edf2624be32504bda0e264647ec559646488cc44c667152629a917949231324c68f338a9cc2668efd27e1d626b963abc86929a386e96586cfe46106c75754f1155cb7c2cecb0d89863d5d4f132465eedf978b11669155c868599ec9c96dba23a93166af7b89a91d6fa5c3dabd8e9922a978dd7daa666c3)
(k 0x46c832c3112c449bf478acc948af16e5a5721655f293c9530e60b2af78967292965a653154393f08e16ec3789698accc788a393f8aabc52b0ec3134a857ca55112594acc598a794cc48d8afa59299199789c5592c70fa2a5e213ec764b745448dace522c2b711d7e851d1ebda0acd922372324a46d7aef0833daa4b4ac5e2d515e20c40a8cb713ab36593f2244765f57117a791d15f2323a73222454f29d99d1d8e5447eb2c43887275de19c2ba5c73648736f899253572c62447999d1d0b0f2456663dca3ac64a455be7f9cc8a9253c9292668744a755ec72221fab364b7632a1)))),
(b 159
(k 0x5548aa542cd4491b84a99d30513e54eee4ac646c92d12bafe0421d54a9c5c4aaaa29e2f7d7c909166d92a71f2a73513582d1c3163f510bb5f897a8d8af1908811767b07b1c35154b442ad3ed90d6c71b254c21e5c6f1329b7dbe632dd0bb5fa5a4161a2bc4b65e1371967c945f68e27b2196890cbe32bb059678989658e5544a98340b8451cf497c65770d778a4c15191de28c98b65355fc35f22ec3d9cf5dabd2d26231c5a57e2655f5b17d5fd46422bcacd1e5acf2b23655e4ae1a28eaf96c14a495f92be5d2e5)
(b 147
(k 0xf2ef22b37132496469b8a928ee92866fc0c13b1574cdc6cc8d7f012564665e598f25dc2ed032b09f8ccbd234c869256f91f274c8501a389b25e27d36aac650d3a501548a917e8191578d544557ee91be32f15219157c9d30d1e7019bb748687ec36561226f10228e1b2b2fb0334852aae8130e134bbd6cb24645d8fb7740cbc5d8812cc8ca789182540aeeef034c92118b96c8c91c040b2bbbb8cf15e452c681918aae1c9119f2597c6457a3a506324c65703a391917e57c8d524c47cc74978f9566eea7969124267175b0ab3fddcb226498d4c94cbd2a2536954c366eed)
(k 0x26a050d2a651c78e55a24cc6454e5a2bc345c32d1af4cc860a29ad10bf68925205de57246135de234fe51a661a2bcc595bb188f40bbe32ed22e485ca04cb2ddafd868f1808ed070a55daab11776bf656092fd31c86c043f5dae5a9b4c315e245c98a72315572b748ef256e96385da644ccd45189bd6cdbc8d33212f68b92f15e2bf1f3190ba45d891aee7a3155e404578af98c85d24b4d36392d146f914adf315332b1394c92f62a3a3155b2632b9089915ec550e32ef76895c849082ee572147d6c8bd346985dc7c8c2664250c4caeddf197285718a464ae3162a5d2337b18a31e4218af31d23a58b218acac5d91128f217c89bc8476aedbe25e63e2e64c7ce3e6f211e72b6289795163e6f2174a65bb03)))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : (((ClosedState 279 (0x80060000200030000000000000000000000000000, 0x40000000000000000000000000000000028ca598480080000000000000000000000000) ∧
(ClosedState 279 (0x80060000200020080000000000000000000000000, 0x4000000000000000000000000000400002ada188480000000000000000000000000000) ∧
ClosedState 279 (0x2000000060000200020000000000000000000000000000, 0x40000000000000000000000000000820028ca188480080000000000000000000000000))) ∧
(ClosedState 279 (0x80060000600020000000000000000000000000000, 0x40000000000000000000000000000000028ca198480080000000000000000000000000) ∧
(ClosedState 279 (0x80010060020200400000000000000000000000000000, 0x4000000000000000000000000000000003cdb100000000000000000000000000000000) ∧
ClosedState 279 (0x80060000208080000000000000000000000000000, 0x4000000000000000000000000000002002cca582400000000000000000000000000000)))) ∧
((ClosedState 279 (0x802060000200020000000000000000000000000000, 0x400000000000000000000000000008880a8ca188c80080000000000000000000000000) ∧
(ClosedState 279 (0x80000060000200020000002000000000000000000000, 0x40000000000000000000000020000820028ca188480080000000000000000000000000) ∧
ClosedState 279 (0x10000064000210400000000000000000000000000000, 0x4000000000000000000000000000010003cfb100000000000000000000000000000000))) ∧
(ClosedState 279 (0x400060020200500000000000000000000000000000, 0x4000000000000000000000000000012403cdb100000000000000000000000000000000) ∧
(ClosedState 279 (0x480060000200020080000000000000000000000000, 0x4000000000000000000000000000000002ada188480000000000000000000000000000) ∧
ClosedState 279 (0x80068010200020080000000000000000000000000, 0x40000000000000000000000000008000028ca188480000000000000000000000000000))))) :=
⟨⟨⟨(b 119
(b 161
(k 0x11b1761cc98d6cadcb63607151b0dea2ecb4aadd29518f98a8f6329e11474bd6b2b7151928c326f1f1a22b32555cb4a88ab96cc5d30923a514a78a8b0d2b430fab18c34ad1e4a20e95316adc6c6bd2b4730e1c7464347715e892fef6265a262ca88995fdee374f9894f17e64c60e9fcb4c925839871fa076d38b64c448bf47ce35b8da566ef7)
(k 0x95263592dc46847a7ecaf117634431b0d5e3cbdc47e6251c929cc57cc69624f1523e1ce2b315b92529f311f72d2464ab1f4b05d9c4ee30d7f210e248533171222c4fa27d12b7788f512abf2ca67015cdabb4c9e49ca5afd14249496c6ce650e425bc5243ec6e4b438a97d1ea5ee371598abca785fc868653cadc6e624c4adc6e5b1f7bc648f91f9a88726f639295b1f69558e6253c5da64a7b465a0d4ad9f49695ba1a56362bc47ce229d4446d86579011a31f3891b4abd45187dcc57654636bfa58770ee5b6a2b1a3c7ecb42c8d11a261a3576bf2b62ec53c6d1aaf90896aec4c48daad2e052b31468d61c7c4ca3e5d923089a389546cc455cb636af7b94324b8f12a2fd7615ec3749fa991427492d5db462e30c34642bb11f51c945d88f4b8bb618f757ba612ed))
(b 99
(b 79
(k 0x1b2a116b331256c8cef32062bc9999c7bc6cb2868af74b3c67921758f757bb48d8a31226d7bb8475917799da284b52ce0ded990a12f3212e105990bb6628f0672c88d06f14e5b7bccd6a45c248bc5dece7f899bde365915e2bcb61cc90abd1ae90fa1be0e91768ed21a146678d9094fbddc2c329e262f51ef1b7093725b1b7688ddee1e2b3371eb672ce2d6ee5dc3b4f2ce236f759eee6d1eebd99bf4b38e91cc36857758af13e5774ccd9e09fe5a642b89f33d9c1bce62f59f1b79c8c4d8af7b8af468d9679211e69b08d618bdcc69ef733e362b33151c51def3324223457d1c67d3def1b339212b2f5236998afa3bddfe242f120ea10da4b5fa0f33114b4778b3d3e2cf1f16eed2ceb548c642d85b7089f0a59e4b41668f6f2898b316076f74f19f278782ea2d4258c0ea94a78d4339b56ad1)
(b 91
(k 0x1d29b274492124dbec53e470719e18bbba6c4da3cba0d45459f7b131679199083546d8cc5d2df658c4e89fc192d46d3e0e1ea8b68964678ab9790d909092a3212462329ba3d2df627d21267092472f8383d4ba3d4b28b68c9c96a4a33dd269d479982cc3c6790d55d8c4dd2df73711a16a593189b21b2324640d1a730b2fd06a464ba8f458731e28f5e88b1b29b15eff1c20af1957aec79c3439ba4da0f3190f2bd0f27d19e4cc7d13679558926d4f9a299)
(b 67
(k 0x1aa8f11e9b1b2f52666709b1aaec5b91ee92be5ec79d8e5e57e9e5ecbdd7e6614b28e0c0d69ea5ad50f1862d47ed7c74decda3a57b33bb8b50430f26687ba4888ed7aaeece9925a53632545193c8cf1825923448e3279b78efbb4b78f58caec67c34bdbfd6a62c97d8c67d3c7a8c374d9e1e52cbd964bdc35e63b47994c9b43447ba44bf16f599c9c6c8bb7088f3fca5aece9768fb167c99f61e72c36849d39512b2f5bbd9c2cb0667371dba794fb78e1059b3bcc6a49c93e4c93927b79f6d649cace2e1e2cf27a192f0f34da6a3ce5b4f16a165e743bd9431da4451bab1197aad42cdbe9656497d0c56586bdddcaca860cfb3bb9b45de5e454becc6cf2712f79855b64ae946877baf6671b)
(b 73
(b 71
(k 0x2663d57ba38394c8f78dd3c425b28cc9c4f8cf0a8e92d8fd13e0f536ab369171334f14b8ac9c1f69f559b427af07a99e4a3c447a3659262bb3a4b63f4338f34f8cf74aacdb772362ee4e1230746c8a13e433ccb28ba74368af17af70b8bb13e1accd9e33ca3bc48abd6324c439bdcf57096724afb376b3c6de723)
(k 0x1772462ede62ed9c2ed1a48e67071e633c23de6bba3beca3b44768fb46848dd6c1998c1879e606cc9d9c65f0e59d2dc98cbd3e464ec1c4f8f32124da3e4a27c76a3c9d5dbec7088f7689b67b468e4ccb1933a3e4c9d21f67326c10b1b3e8efb9b9645e8f7878f70ce3d0ce6f7989176967131a7bddc2246675dca38f391c9cbd2e3036794b122338910ed3c094ee02d872724703468771ef0f1234d89d7bbcc98898d3deee109d7bbb47989b458f34f891bcd3acf29e35727918afc990302ec3bba34b31b2320de910debb2ac75b8413f2d5db3e8e3d47a9377baac368772dbb4368e92da1acf9991921ac31dc618bb2a9651a2ec2a82c566ee5dd3a5919ebd8786d186293473264ceef1b3993a5909e26cde5791ebb055518572beab368594ea7de699))
(k 0xf71361e53a3dd230f0b65992d26cf5988f72464b68f0974ccc2be4284884c7c84a3ea211f09b19eaed25a244c63b48790f3cbde62e124e21c43ccc513683da6c1a933369dd3221e774e84e91b53a1c74a6cf2cf29e50d223d497c8c40c9291a66ce21f252b3339b96319f4f1773313167ba68e5bd9332e4b426084924b6478b32f038d8818cf248f1c9aac7ac8c618cfa3a764e8d)))))
(b 107
(b 79
(k 0x6311e1ccc6a128c8c90f25b1978a7c4f8f513af18791511a16e66f18c839c8c9d798f11d30f11b192624ce3227e46f3b3a6c28dc2385d614733769d3092861e4a10ee2bdbe8d7697b0b3432cf232c627eb60753b3779c845e89f286b1bcc5ebb53a58c51b85fa50cacd3e3223423566ed1438d89fa7bce46f72a247ca1bc63206b5721b3779c5c8ca462f45e8874e9664a03d4c9dc7baf6360e6f386815cf15fa75d25344e88c95cb75940c99821e67151ed3ae92624b63291bdc9985791bcd3ecf)
(b 67
(k 0x2f4ac95998a6a91d3c3e88a94f4891557672ee3d57a0f35b3cd0f0bd97ccc8db38f31aaf70facf0628da7c6c3a901156bf3568f468751e49193355a34163a446d9d0945e9f27133798cf0fa2472617ef14ec3cc99334ebccb18bd1a89111e87136bd266a5c9aee4ea84b23c41f5da8d2c6f329f0f0ee2959e3561333248a111a234b61d2458aaacada4484a94f337)
(b 91
(k 0x1171235ee5cfb2626f9351ef23c1a2f4f26608f2dd641b9744da4726bb87b8d44399d3a10f59bdc39b3c2ec5c5f96617f596f93e8d11a7d248731ea492448bcd4268df24963adc54f3371162ae6e11a9fa783e98e062ef198b845a3c4d9ec4d9ccb245c4dc8c3ebf4869cc4da3d7a990f21251a3a6122664248cbbe5e5e8bc9ca89c25663242484a341ea9fac87497c9c78af6670b)
(k 0x60c33cb733132a52361247a426669119e11eed87a742969e21e295db599b9e44992243c918f5108cfa7ccc228213ed4f5590f5ec6c679832cf9317b5b2761f372c83547755a347ba66354999336faac47acd1b372488f0cf43a9c2b90eaf12792891318868c68d115aa2bc9289374914ee1ee555e88d1e25b0933511a9135f156faacf209d74ccc1dcea6313659e1e2ed1b4f32e35675469092472f9991587c9c46dda1dd1b030aa26c81cbc97b3c7a3c50933e663c54f87965170f74baf53256cf509b9892e26d7e5ac78d3ccbb7d1b33386167d))))
(b 147
(b 91
(k 0x3d48ca3c478e94faac2ec37b7e6e22cb2bf22a798bb13abfa384fd1c4faacf22fc1caf53249478c66169b26e51e4ea8824bac8ed6457c8c74c557e86879d6493c8c465e3474dd2c8a8fd7594726f3174c249392322a91bc5e62edda5546f9e20e66311a9d74afc96bb68f2113e48ca63a488aecdf262545e29f4d82ca2c3ea7c85ba57e2ae1acf)
(k 0x176ed0c24c42e28e0c61c3c678cf4f8cf04d77472965ae6e0f4ad9e4aca350fa79971237691918a3467bcc0994b05d1e4e16ca792424849b58491e63191ddc4e97e578555dd1cb221f1b0aa790f227cab475e8f5075d5d9e43447aede633e3239369f4369bf2b65ed7f0e53cb19866e272e90b5bdc952d16367cdca794974c8c468b34bbb8a5bb4a5bce4e09a770b23697b5ed642a32776c8456e9f4b8d9c4578af749212428d758dfd1c8a8a3c9696f58c8bf1867b176b7061d2e3647c47d65768d7689f7093715630d7e5b95f1d2465774709f24d3cc5c6d1b591870987a5426e861b29b16f1f9892d0e2b529e388fa8d7898b1e228f2d1569faca6cb1931b383cd8ce22ac789e52ab72a224aab74c261e262eb708b51479698c9b8bb3ea343b9317a92196addda91))
(b 155
(k 0xd11ee4b60f4f1d23465e3475f270cf5f8ba1d2cf3b60f370ba15f4f1d33783a24619764bc4689b47a7c2bd367057ebb8c8af15eff156226329f13a53e3215e8ebb678ab32e9d15d37a37312364bea2e115e165a20c67d4e9c20dad117e237ad96cc59f477b8af22461afc4695b908bf679645f92d67889579319a92d2428961bfc2acfab189d96a44578a1c8c8fcc4a3b0e5a56c90b0c2598d57cc57ebb7692f0956188f36abc9d1a23457e27455877143ab57a6c2bd3a5243bc8557632d21de421dc9b0aeaf98afeb621c46abc928289dd5ed10fa4f88d8faaea2cf26215f351771fb188f08fb0abea233cbb10ec319e4e63e2ee6aaf5fbb5d21574719f7726e4bc44a76bab5a7c6789d156cf2c83984d6792d1256c76a74af15f3bb3cfb1b0bfbc84ea7c4eb0c4ed8c9b3eaede699)
(k 0x12117e5659e5d11a2fd9e13f1926b334d9198ba648c8aaafca5ab29b99c1ca895170855662bfa393599bac5f9190b275d7b334d93111b7749c98a565e3462ef511a4548388d4ad1d7e2fc5f96ca88495f89f96d1c4fc559ee9)))))),
⟨(b 161
(b 142
(b 175
(k 0x614c591f7f85edfe62da33d14611ba19ad9e82dd2924965ef10a08713aa6ecf1526e2a2d94d4c2d07164f6c70d)
(k 0x16931741167b4a835b2b743282354b791badf1cc7997ace2c22ac1cb8a35042dd8f152a2f1b3d8e862b2a315e28db26ad04545b31d09258d3268c542deb2f1a3c948e8dd23a9b21b3d396861bb3da3cd45b91b2873d176e56e8d3099a1d5dfa78cb4ed925c18fd282dd23646dba46e824d236505826523655e8307c589b3b659e867d2cf931bb075e94324b673271b23b076f98b21afb31e62dee5051b1b23b4731f831564773e5051a565f76f15d7b8d51371528ef7928a09818fbde37674acdc6287ecd6ce50c7ed9c61a824346ad06b618b356e8c513a59e369112ec37ee2c375b27891da38995a87161ddcb215b6093dbde5c9ec6c49432bfef68696756e37772aa69e86332fdb3d8d0218a513176306b67091a0c1cad8517e943cfc6d2a2eca08a19c5470d24af12925ed419a9438eb75bf2f))
(b 144
(k 0x1312a31b051d9e62c52babb1676ca5e4c451ef659e675123646e66bf11b9bc343984bbfcac949a3ccea28689f186635fe2cb3947988a3a6451db3679990797d8cb22aefd146bf28f7b12e25ea23fd7f670a392c1c267c7a8969267552b75126e315fc6d2a46c5364a15e369721a28e36bf5eb1c97963137311159293d136bf98d75b22cf632ba59cb3d8e673127a4c5372f7e97527a2566f0d27a1033d5a8a1c35334b967063639644caf451a057f3116a5057f258db94978319989f18662db32f47e9212258d8b3d475fa4bc4bd8b4127b33839330c799cdc505578b146366d25de5e147578f96799a04518c35faf636dd)
(k 0x5446c97b28f6317f679a8a3b96373125e5463631e0f1d0aba658e15963cd6ba186c78dc344d65e16abb989352c24b6869b8e75124ca1acc3895e58d333163bf446cb283bec6e89f20f2d638fb5f896c1c7d91c969f6bf24e18f831075dafe622d64b674d95d11b0110780afd6e3f461b644d8c3468a4cb556c72861875d988ff6cafe5ef1)))
(b 111
(b 142
(k 0x11d0978e9cc47c38b0e3a30dfab322259897b661a4bc57b0dfaa315e6f8928d18a8fed923e5acfedd3a64225b571b34b8b89bb65ee1424d5e2d923e27d46dd15ee997aac399462bc6e965618ed6628d6523a1d62a6f142970af8dacc1354606f8ac955ee91b2b28a15fbc53616e9912f318994db641fe62bf17f1d2ca136d95791b6fc542453646cfe624f2486ca3fe5edd2ca1629b57ba5563a44ca849091b8aabcb68996597f1d2ca4b60e13f654cbc576374a0934748996ca846caf45192f0e7314952d748810eea36cabdef471461463a576dd9a8fd136f71fa26ef61fa6d4c85dd048bbf4e2dd26a23d76e9508e914628dba9b2370d1320daa38dbdcfd5e851d050d14655b76033d)
(b 124
(k 0x45c23e9940d7c28e8e51c519ddb27ec74a88d9bd8889337e9b53245c51a05a2a10734f88b558e210217e81afc6c6c95f8d9c54655c838afdee5e91cf4518736186b0e69f6cd1c1fc9a48cc0c6cda2bf3d2accd32bd0a8c5c8e284459de7a20440af5ee544b2aa29e9dc4f5a2a14d8a30e2914044386d45a855623459cf44d4be11b358f9b2771b23463ea115659e2e28c2054741565154dc052e1cc4be1a9712ebb1a24bc2a88197cf4e22f5eea35f857274408910be8b1175138a8c2ab1f16711238f75f88d96a4d86e9151838871236713618c97c9ea24de8f076c92709a911319a9639084d7e97983cbc90883c06829791122201f262fec72117b07b2d1c888910aabd1fa6dc58eb334c8ab25e9914608c8755936d91470726f1114610f2f23bf4e2f1)
(k 0x1c4578815eb64a38abb69230f3475e92351e4e56438a8ea2e926a4dc4ccbc9ac9e6228e1618baccc523998a3079b1ead270e6af102204aa99a3bc446c1fa268247d1e22c46d0446c5496c7d6e1ac38a6c9e8894da8d7e262116998898b589a29b6c868c5c8d846f12379a868a05462649ec6e2a9b5784688b04b315bba5d6156b70a0c8c9a9e57e9b2ca45c9cadd7e444352cf074dd1c26498b6536297118bd45e301)))
(b 181
(b 101
(k 0x1c49884dd6731d44e2c7087638af0d43a9c536f114613e997e8979dc4c92478d9db21c438dec4cc444d95ed97288d11a5ed3225c3b8755792e99bb9642ace21d43addd326d075dec929563bdc4994317eaf7289911a6d05113a558f1b)
(b 106
(b 144
(k 0x9918ee50ab0ea996397b6714663c5d8ea99639a722ac725e56472cf6ee1568e99bd8bd17a4552657b943c6463c497d66725664a5563e5162ac7b3ba46c8dd8492f78969146dd8f8e5a0c443b96f5e881282bd132af728b2cc4a3cb4989b1e5a5f5947ca8c558f1b0a3499b3128a3146af3291a2a8af32e13397b5891cbecf8b13e5455e50ddcda3a45ae36a3cc52a4c4a3ab248e82e90c3c5a7d7b07)
(b 140
(k 0x5bc04388ccd64a089998a6ece2dc4c6b2990e24e65f7b15dac92f357599c8752468d8a8b78fd9d8ee9038d558e16e15d362c62764f5546b1ecea1cd4a594b6e94b05f2f63c44468313684cd650248c93cbc50686b710b2833136d65d22dc4dcc5be1b41b50e30cc72f0da564aac8d0e2b26da0a6ca0add3f07)
(k 0x23698b1c498ab5e915808c34e463861b1d33592b3412a25de721766d132c3639c65e65c4558e9549ca0a0441e725da833d26a10d861b44d646779c8c786a832f0ab8099706363132951325dcada1c62094e26d638839b543594686d1259ccd41c4da5a66a1b5d7590eaa58a1d96b3152461ce6a1b436b66825193d133318a8d9282a311badc5499acc046c8aba08eb18b508c7759b53dacc1d362b2bd2825055645455d06720da9bac93586c045ea3e1cc36c552e1c5d6c75b8469c4b391b5ea75411269c86ec6eb221c5ea74218bd4ed94c18a959a0a5c4c88d22a93388468dc46c553a264aca4e82bb0e28a89dac89ba0a8c27532265421470d25e7b5eb649aa620bd76365414d931638354557b247359cabdcae9)))
(k 0x26b0d1b21dd6e4d536f10923886d2b27717b2d4356e49ca5959b3c8ca08af8395905718d9e3623c47b65320f2d92eeeb389b536e90d94d871136d9319514990d599099895906daccb49aa5c236a31f2a2af11e2bd0e23ce3092c686c55d24bc57d4446cb4406ce41c5e685b22873538a6de21b3452d227e8bab2ceb4d8c0da751157e94db2454c6a6d5f5132ebd8fd2aaaf0daeb8391f316fd0daeb8dcb4595b30d7bb1c51822ca2bd59db227e0e1ee991b2c711ac10214f86c9b7170778845a342f93d4998e10e4980a5c458f750b65d2dd)))
(b 106
(b 191
(b 140
(k 0x1447587ba54a1a344212a8727c5bd04a08846b671b2bd887157414f83506b6322e505ea1d58e957f96510e10deec70871a959a0bd5763dc368d463d8c4855e75a55d2991ee11e43a08a11373cddcbd15e951238896798a0458e4242e465043cbde626d49dd24dc3ac4e4c4da815d92f0db212629b2ddbf07)
(b 132
(k 0x75b1c4aabcbd12a4912a938955797b0734418e0e990f22544aa65760f6996184b92a6d7589b80836a343686d46c6c1b5ca3ab443d89536a655e2242bda28d0af8da5436a64ee5ecbdc6c4ac1d260ee99132371e57a5118628cacaedca49e0e2ae022344bbac1252a791123a8eb3c8e69d639210f68d0b250d2af71a2264f6e5578731127b072751e57a210aa0fe0246c5dc1d2626c1ea64176f5b397b7bc6c559765867265def07578af15f075ea0410cca20440916f62545d8f718e35578c7759b5321b5210f23acda9b26ef716336a360ea1)
(k 0x2bc578af8aaec8d92f5186c95c57c966237f2513abb37e2ac70f5242c73184cb0c63bd5413a849642c34f95d24a5ee62f57f8c715e1e58e950b2bd1a6194da71cc5d0d2a67c90e2d7a511b21d55e818d8d31462bd32e5242133212c83aa743b954b39e52a10c34642256365136b1d76f715e2860e24c5dc844f977077b91b132b38f714637312d62563655c24d2af75d8d16fc858eeb)))
(k 0x131176c32422ed46e5182234c1b460eeb1b24bd46396b213f233587311bb48acc49ac6eb6457ce715126c31b26866aa38686d20e733643048dc7ce2a32bd562846c86d7594157c8c578af094c6102971b9413ccd49191b578bd0b3cc712af72c547d95e5e942a34d89f09d4f92a8d07d4b871558791026d4f836bd51aa113e2ace22353a7724645424c8caccd5ca9308d0da9972abd76e903d6c899748f536475aeca30862052e20546e9508b511b72a8c83b042eca372986e949898a46e92362ee4222a9b282a374b955e365a648c205b22065e28ece236a306a3d38d6c51a84389e57af7))
(k 0xd52aa26536fd1763445da6542498d16989b0ead10fd4da655ef740440886a654226526dd1462856610c559370d136f76c9861dca09cc6c91f3f8d933acc868811fa33a1941889eea36a90123f270eebb13e22d3280d044864e80c6dbaf5))))),
(b 159
(b 130
(b 91
(b 107
(k 0xf52f6f913e43dd2491237a92dbde7c9b87af2f262650fc1a344d6524d5f24b5ea62c0f37f94a7cc991524a35d21d26e61caae2c99469771d3092535530b23cf95597c9c1840ee7b2b25774974519552e9f50e3e4cfa5ae94684b57ee94faa44359e484cf5d9054d8b3292cf0de54eaadd0fa2a4f69b7c88ab85eabd)
(k 0x63bac365d74f17a2aae9cf894ba45154890d1e9627cff10f552a44f9b2f928e486aaf5b78f915122a9f438877fba496bd69e53c7a89f1468774cb457c2493d2e5e5d0e9aa92149d093ff9a24ae9a5874afc2a452d2bc774c54c58e9aaca6fe55494bac49d3e2a61249eaa306bf2a5fee9127aa9ad8abd69e3a47a893887c5975d355253090a974d2e5f53177eb96da389b97796ba7064d4a9d1cf9a59752ea77253514b451eaaae959a994b9aafc55cac96d7e96aec6e90f5f896da4aba6d5e6cbe45da2af5a78949dcb6cb4bf8879695931735a5afc3686d2da352daec74bd65e9915254f0631e1222347969352d3473e69621cf5096de4a4cddd29f14667c5faa5d355386df2b))
(k 0x1b733e415bd2f244749671d3531ea81a7897978e929eb3c8c7c8c770cdc7c8f920abf74d558327))
(b 142
(k 0x2cdba8109930d3c8d85ed4ca5dfd4f40840a64a9bc65e951022fe5e37487ba4ac96f59c6a37532146372f10f8da452a1ec5a90f5fa04356323a461919789857e455c34f44aa4598bfc298e25c598e94bc3c28c49e7a9b6eb1454b844e4a0c9dd22ce9b1375978afc3792329f594db1d12c121a2a755788a0c9ca0964a9d55ba5044ac55d213c968fdaaf2caad4c74b043f5322ba59268f18c9552cb2bb793109f63d3d829b1362acf165835bc57e2ab2b53c8cb05ba4e5d2a9ac90d364918b30b54fa6db226c8c9acacce57e26d76f115248d27bf91913323a7adea9b767a49c9a83fb4ae94aa4f7f0fdaa91914154a54aaaf4e5c9ea6504566f29f2da60eb267e8f5595dbe423a449edeff2ee50490a8259d69274b463bfcadd053629eff749513175baaa64aa8fd3a5525de4ec118b9289cc9c5678f21aad4e5ea1)
(k 0x49c93bac25d3e14b9a959aad4dd6a11222a44ad5393b6511508cf17a33ebd44c642a6fe2a4a4b3c9cc2453c9646a6d13276092f256890fd2452aa928226ceeaa64e33cbf909213eb045550263941958c7609532a6a09bc52c10dbea6366562a583550c718e994fa6e424ac9786c9aea755183418ca85e225416cb7a049593aa4032a993b0452e2a09abf31c40cd551909152eaa9115b296fa08f9a9c254b26b2f93a85d2dd)))
(b 167
(b 85
(k 0xbb10f59b0cab1673126259bf45597f0128230cd230cfd4687725a9398bb42ecfe3a57e0fc38cf4348554fc84598b3518b338a6dea48493cc41dd1e8d769670f2bf0d226dea2f2bd7bb74a0967348b5186a3469eeedb7a049091d518a332c8e90f1526961accdb89baf941b7b75ea4d4aface6916ef716f3176a44266ae2df2d24d272b71d7691d11de79c43499f8edbc8ec9deb2f)
(b 79
(b 99
(k 0xa314657d36e124238682d512e63c8d8c9e649d8ab31fa5bd0254a324f64e5bc57bf45b941a68e17e9c46790f00eaf35ec1a0c653615ec306dbbbf498ebc87dbc478df7e9af60d04ae95125d871d1fa2fafd30dbf5f53bb43063ad194b959979b83f56b0d23aedc794b1db672325523259d8691dbf164647ac8c768eb329868c96791e3c918ef5661a8085976a337736891b3d6718f7ad2e4e3cc7abdc868f579bbc7eb3d7ac7)
(k 0xb72f47b8eb146f55f8e90f761acc47afdda26c9f14193a8dba811d228c4db0c51931146f740afc47887a0586b37a89337d272443dd462bd361dd66817685e96793893ace96816ed7c679d211ab32aae9232d57a8811522a424d02b326d74598a319e5be7ab3409c45bc6459efa8e98b2df6791c9c918b26f952a7768a308d12ebd7a8bd406ce9b1e62bddb211da277163b64e455015eb3d8e1daa710ea30a77692d7cc84518814b8977485395dda262bd7ca6c538b3af4817cb3c8e8937692d26e9b24f557c88174aa5bac1))
(k 0x13d2a31d040badca54deb55246395c24f4a0c3490bd48a96b91b966231c72bac55bd6ab7f081729db2b1217697f28d15a094d1ca81aad0c07140cc5ca10fbebb4f5a095733f5527a0e594d573fcb91d9c7592319eeb3ce1a0a321bcca683e4ef5f98a335552c556de3a479eaeff23728bb31cd7a3448d8ee110d63aadea50c86d7c5d8b7bea6a51d04908ab97c75dab1)))
(b 175
(b 107
(b 91
(k 0x29a087be1a6fe48e9eef24248c194d37f778748fd7f010d986a2a2aeee18f0d98863bbe32454b7e5c5f58e3f0ef63a5e46f51d2292f99e905679698493d032f91462867f1768d26dea235970f37f7c8a6fa1096cba4426722139f4dbe6a21dc7ae7c74aa49acbd2edd1ea53dde4de2a5fc59cdc848b346d3cca176f94790d0f64398f2934f46be53a17ea3283153d43c99feb87b079cfcdd7a2427b438a934818cc53265c4dcdc416134f46be5ba26434e5ccb9497cd563221b550eeef0163d4d38b10d778c5e3e9258c17972924c612435f2504a4c55eb37094a7e2a4c5350b3498695d82d3e46e5)
(b 79
(k 0x20b6722b31137190ef67891b3ca6a3259e46ef80b1c9a8205df0d1de33d0309a6921121b59fc90be4a0bbe624ad2924229dde7cd545bd6f41282ff53e3214977e3cb7e2c849091fcdca4d3c486124648cacc84b1c84aff836791bb42061a3b4a7c566218ef1167412871d18eff53e32234aaaceed102456cebf91bd48a8206df41879b227440a8c4e8f953941519fc3fe1e9b9e85f89ba6df2b30f93ba9c3ba8e422fcf10a72aaa3868bd4dbe59e1fc24e56a326a29d3a355462f536f91f24dba6124242e8233ae7c24c2da36aa878844384233d7a1ecea46cdc4b91a62caa924eb4f05d018973a81946a0552dd)
(b 142
(k 0x48c59aaca7c645891a3b5c2732aa55476cc6fe24355b3874c05152ece59b94d0b386c8e9f85262466aa4c63a4c48ad9e46c711d989a74bca0c74bd8e5b5d563343)
(k 0xab759d49896791ba4779633b905a88773e44ec043be828f8688b59c4b919426ce2ab194270e7720b5116e29ecfa49092d341959239aa430d5390927a505f24eda47792b84d3433e1a82cc4bfa6ea7acf2332e2ab9fa18f948ecea7c65362570926a4eda4909df312aacba6e3be9e2aecf235fbb42fdd22cdde4248c92384d8c2761351116bf7693517ee917e2fe9eef86b1c769f21f35511f1519e545da74c2465e829b8efa1c369a54c53ea7552be3beff412ab051d30f21a5fd36166ef9bc542ed7e4d98f099896f38638486d57577f24258e2a72e1b3721aa48b1dbc77e4fb74f20a484a0c545fc179767919492462bdde7cd54a489bb389ba1d0632e5))))
(k 0x224788d93a448de248dd27144d7c6c8d995875c3478c65dea11864742069e9b789317494e0b19b85d8eb0d664ac4544db0ebebf10216731af9c45fcbd2a3643648eafe32f1262b32624bd96137556caac97aeebb262e950bd43c831c789ac3521af98f2bf2b1fea7a65029787115eef2ce4c65643486bfd6738d7c9aa134f2628c986b144bb4678a35f56faf831a99470ff52c822ad7d323d65e17467ad450451d5656554ff1219893f2baf8bf132b5a7a0512404a317ed922a26d4615db2f31538a98f22b2b54e4243e7a23a9997bd436612424d24544bc266231e5d46ba542dd))
(k 0x26448532f724a59d19179849baa32b699909672aa3521a56ea6bd89bb39c470a65faed0ab40847a063a2dcb7bc43ba8c6a3748ee7c788872c877c394532435352228cbc41a5fb1d2cf0f38bd47b911146f3a983548448e42f72960fe6d8cbcd324e5d2609531d28f1feab2734d08d8e92912a1375d38c75c26cbf44e63a88b743f5ba1e6218e8f11523f4da3c4feddaa8b31debba0c65eaa1))))⟩⟩,
⟨(b 119
(b 136
(k 0xb11770721ea08930a6995d875112113414cba446c6d5e7317648636141a1c6e9a504aa893b2a82bb0775d8898dabe628f24256446d043d8a7a251aaf8d9af073970215ddfe0f231762ec90a642bd131b478772bd8f190b5538995f889598b30896a91b59d052e49c87cd48b8e9225665fd054619ca0afe12d12621174114ebd65889639310cb6308d98909589dc506364f6421327398c34265272d5d899246176999888996ba4969122652b1b5793158c46e9e89282244958dcb566fd)
(k 0x4341ceaabb176b31764558e9eafca4923302505631528250c9651ec228693215d857c942be2b3163897177216ac6491a6248c91c5576504a36ab848ca1a14351cb5fa287198ac3c26576132af4492a65d6628c688bb98d544694f9185968d1d7e46d3117ed109ea8e62fd7082cc551b12a1968662e8e303431166e2fc5ed12fd17bba8d15fc6e9e5ecaeb64bfc1ec731878b311b9892513331b2aec989474c4a3c8dea18e31e4656e62af8d94390c5446c50d3e4696bf632f711a2dc26542af132bb39947133432362def74f2373709798d6d1e2369516696a85fa49c44a8449cb64b85946abda2e9))
(b 99
(b 79
(k 0x15ef715ea32424c68e28493cc4a1bf4235263b89b57c8c5081ba6d5e4085d59e4652426e4ea110e7731da34774b3c455a228c51cc5eae10b2504436d71b478b318eeb0cacf1d233c4dba682af9895f1d36317b5a97750d3c8dd0c9a867c5cb231c49d46cf74941488e16fd1da245c9696fbdd3c9ba37437ebb4a3876dee3646c93bb51e3044cd0cb3d2cd3c9c126f7470b215e65a38bd18f4fb596b23c57996871b988cf37622ac718e8f3e8cf32c6cc191bcc6a8535355e2cdb222c3bbcc5791ba591b91bde2a4b446c8dfa1ecb598ba19659f19)
(b 91
(k 0x31c769317497498c1c2edea22af53a4ba64c2cdea136af74dec4dd2da225b4f8396431c519c5e631c5d975ea74851dd2cf14776997748e4768c9bb4a5ba68e59689472c6ed83c9c51dda2ed1e1653a3b5fb371ea2ec5dbb4e94794f0e999dddfa27ca5ad5a299)
(b 61
(k 0x7b24e2be3651bcc2f9761e4ba9643bc6d5eed06751b84769477489713112e775d94107f3157bb44548aabd76f30fe3a481d0cee28e40e86e95793380b3c3dd4648c33a8c5da0b8636246e91315d85d09dc5c6c1edda48dd327679dc49c2e9b3472b2366671b67c044dc8dccc41e864c6f747678c112798ba5daaf0bb7ab84b21dc8cad460bcc3a4d8a4d7605b2eba55eed14774893af89985da39694e90791ba6020ee98ba64ecf1317ab84f29b1ee382f7146fd7092115f311fa9328dda3f475b459ea7090925e612ebb1772576867bb6023b526b3)
(b 73
(k 0xc73dc468c126b331fb371a3472c896b1caf16631d764c55e598d84eaec478592dccc4e9442ed1e8d4c898a1a24d368f1762dd362458e9d3cbb4869476389b13649ca3c0e3626e1a591662bd8ebb7688721a2367a48c4cbf49d998f29b74b3c102fd4d857d04bb1a2a3768af176634c45dc5440a8deae111e59ce25343c87198d3c53d3b4708a91586a3e4e2f4578e5033318e23c37a74734311e3d42ca6e2a50e4233e1a7bc8e3626cc9a3c2ca7532f3)
(k 0xb309d1fa287474e85168a6dd2cf384262fd2869d638e91d2bb47aea2330126ea3d0ca3af44e94798c9d36ed06a23d8e0b491a3c79a75362c72f12f13b5f5eccc978e999d9c5e8bd99ddd3241c478e183c8cb796f12d63bce9f7b0cf79d0c4e9432bf773689b408bb2be0e6869b29dbe07a59146f313acf146b55ecce3650cc98e11157aaf666fd2869d9b8b5bb450dda8ca34708d176a336f2468c8c7709192329b0a34ec35db330bb31dea11f312f6d176ad4769156394392933246cf33828e62c786bce4e71)))))
(b 107
(b 91
(k 0x48c8be5c9a935988f791d3caf8e90cfacc9446cc49ec8e9e45cbd90f1ca2e1fa49262e946d3eae8919e0b3157a92321b35769351355ee1ed1748eb92346bb470c54e9cbc9c28dda10390bceb622a8f50c22af3b1d94b1e0ca7c3c58e875b0e93f8f5ac9498acce6250c98b844d4ae2367aed0e922b312cc3c63e2b337e8e919f3d2af0f0bb32bcc938bd2cccd3b372b20d52f5e88d938352c87aaed158c95b0b6390e99b8c41ceb25945dfa22af311abb4784f8c28d0e9679f49894a5968a646793d22b1908aa7e9f337a846cd418d6dd30b)
(b 79
(b 141
(k 0x990ca8122a4545de63ab26af42425ae623913a1357a9926a4d7464c6b6818dd5c8d838a04ba204aa59ec66bc908df98a3c5ee371909b9890daba049a204cb430af21e5a687258d99315e4558e9f0c751b866221b1b18f319ad3c638e13292528721087e4e374d0b35ecc51e0bd47d8d3b370bdab864ccaafa789c93da094103af49a89f5ee4ecf23)
(k 0x3b88d57ba491bdc10191a7c46a8dd227c4fa867702ebdadb3c468d511ab322a45662c77ac64a1840c072e14ebd3c8b316e1474959c0477166c734e5ac80c8c32d0e364c5be2043176f9ac8c91bf5d2af4688d262425d223682af07abdadbb47688b4f86fbb55e3b476a3476dbc98d6d46e12ce2649897a81ad85933e81262207563a6c767a18e9146992b31b2af3502d748196eae9b18e961d322b214775beb337b8dcc69e1463174f29f319abb4194afe4d4650458e6b8b2ea13f174f98ba64e33c47d34a198b24fabb3cc4fd3265ed6e6f0f))
(b 61
(k 0xe11029b1eea72bc4682913e59109012cf0f28626dbe8d1c92f12d9190f16b468a667972463b47ebd6676709b7989b5f9c259e1f5b2f65ac7b90f14d9f6643c6a8a48793199d9c2fd5f6b17d99def3f4340931263351e6768fa4f4adbb491e5d1aaf14628d1e2454ee12ce28d07989319ac3e9f1b20223d4343d1a3b45f93d9a9dc53b84999bf0f2489f10e7d1ee43d1ea517e2b6bf53e1e9d2c870a444c60e6fc3cf33716635425c92ed21ee93e91911ed50de3c9235fbb498ba4423d4e90e13e87746e5c28ddb0f1da0f6ed3e92352964998fa79a7886bb443ddb319b96b0bb4dd9c5fd0c1d29f5f923266ed4d85b3b5665909f5f9314d9e5032722a3b9279a88d4655e4c5c30b)
(b 73
(k 0x11917e20446e8699768205471b7088110e46ddac71daaf26228e36e11ed6c9890d1971b263372c20b6bb9887b51a65da0814d9645389b74a659e124439644e89d6382e995f8a0a9c4ca8c538c751bd5c33324e1072e2ccaf4088f18e4054727248c718f19858bb0d17690b99a33270bb47c0d174ca345e96e3a439afc5da3d5e3dc2f61a2f646ed5384d42dc9d768d2643b15e8f4d9e499849a7aae09474a862fd036303597af4ad93526a2fdd331b3d3d32131998f72b35fa1a04ed9b340d6c2fa99bdd3e365544c5db672623a50258d3b4f9384dd9d5b3264c8f224bf44c4c9cd5da8f2766f0f)
(k 0x4b47bc64e111e4c70e294a1a0487a6536ed13275b3c108a5a78ed9b9e4286ed408031663db788110367878a30e94689db38b340ccc749023b6cf0f2490f17a40d3a48c998e51b6721e43c79a4463a34734f1ea2357e17e29598a1ccc1ca343bbcc0e5470f4da063612499bf476a3c1e90f4b82ca9dc256d3179a44478c721e8f24a349999e2f61e2c64979a766e21e1cc48e4ebb46a6c24727a7a94f271)))))
(k 0x10d25f211075db3c8ca6228e1a53c4fd1c491769918ed18a9157ebd44d62a4e65e5ec5ee72d9177591a31525e4c43fb455e4ecd68e5ec456f73315e4c4b4a43cf5f8afba84c55f7b96d1d9ee90bdafdd22f6af1d3074499728650d7ee993a6e26c928bf8da42c7075449194db54adb3c5d921ad857c6e9a19f4948632ed15e2ed3a385a2f7092d25361ec44b1d3a2bdda2bcc71136928615e9b9ea8ed15fba53303)))),
⟨(b 116
(b 147
(k 0x295530a5aad5a7394b66bcc508a3aaafc929252b95524854d7b5585901558a5895024659ac9)
(b 131
(k 0x8d09f61a54235862acdab358a54ca69f54b14fb8a932356bcc5692d1763fb895590ca4102ad4f8cd0714fab586334aa94b4495c8d0da5555a9f25a6962a8c568a3aa8a7ab456a8d3ebf)
(b 115
(k 0x5e479867558c950d0c286969f16e2de52ff16627c53a1c798bb948fee230e4227c735be245683fd5ac5408c54e856b149f618c91534495c23bfc69a7d56a3)
(k 0x54c52afca89492bf572f74f2ab4bbe9234acaadeede50451d56a6c925a5ed536497b7f94f91ca4b388d23b2f06a30f1242d475f348c30c72f09f5b9420a33f204a1d79f42894f408a6acd42ff5695f21611b4f38aac59846afe1649492a3556a111a284364d68d55a059202490d430b2043c88595d4240e7c8c855c1ce215693509028d0a22acb7c2ce22cd02a352b8c528ad3c87d040b0d3e957987d0a54acfc919c452a051a27c3fcdab716e7918e95166a32860fd3e42c24e52735bafd42d310a48d12568ab11a8121653451b250289af9331e74b41ce3a79232dead0c334b8e5e52cb6c8c468694ed4c1033b7fb8c29c6c95efa4086d55b243b8ff408c9859299188955a8d42c5))))
(b 92
(b 176
(k 0x53cb8a84a593daab9ca790b5093fb894f172cd3c95518b2319b4bc788bae4556e34b73863cc2a117962b344e6aa554b8d3e96e7cda746194b62923206de52c69c8c5fe16790f21b71e9d508bcb14688c5a68abd54b8d3c5fd9e4679668d12c28aae35519b23171d7845dee9e176cf4b73e247394f27f71068a875f6196869d3ca6b34b8b9eaa284b8b9e975327e5ee165458a50cb1d3c55d635c567791721733f508b97398b61968a1d86972f0d10f6ab668ad116b97394f13a50d42431a2176162b449afdce24c7b5cf04b3cfc5c827d5480a7ce232542abd68d129a2feaa39da24321628572176615724373f04b3967a7cfc498c97c9395f8bdd0e024faacfb41)
(b 146
(k 0x13b13b3cd355f2166acbc568e762d4c8b9938e855b348ba845ab9e92142cda793917590d2452ea6d08a5a8d352dbc9ec8b8f32a37da793f9e8a12bee31c6f32924e63b53bc8c50c2e3192a1c5a349e953a68b92a6c5af8a9d249ed369615e4606944ad45688144b142b4aecd0d2b9a0d9c3c93f508a6ccc55a8479669511719fcb421d05c7432de3562a53462c8c2deb97d9ce1f59b773c95f2be31462e6edf15458bcd34a8b17154e8cd156c51922ad9a2ad8b7119a022ab62c56a62e45d0935f834b9d6a1ecb7a2573c11725bd6b3f0b5bd93d64aae8355)
(b 186
(k 0xe745d7c4fe5f7d2de25ec5be9bd2a2314bda86c29d236545662f6e7b0cbebe544c4d86962741c53b61aad344e859d8b61bbc244e8d1739ad3cc68afce72196713a23d8a2d5734d08659d7f0b19a5ed42d12aa3cf162e6debe8bf086871729fb0b9f8234428572b502731b1434b9db259c528a164e2cba9adc0977bd9012024069b55cadbc5f8a164df55741)
(k 0x63418eda55d049dc24beb0c2ac97c5d7258586d91679795fb19619d93b3269632497d2cb3d7ea74d21259e9a57e92536aa424b8d345cd54af94d173010cd05564041f69f410f3555f92f2a65865e5571a5c65a116c3086b56c96c849099c89daaafef25c445b0c5deab1533abed050931613f53bc8d8cbec252ca9d7ecf4da8b9c5c854ec34d08630db2454d0955b0d348f7918657e9b51629551b379153b3d45ce404a7adea9aa34d143bbc544f901a1839c336faad055654c496a751287411cf555fccc27d1627c3fd84086794f96c3c8c54e8a5d4ee2ab1438ed469a39c5c8e730ab9e09679fdbca1943808e7aa8218c933db4338c9cac0410eab7d0c52187dbd8cd64d36deab13909e371727fb687fbe91d2df43a6d4682f3))))
(b 100
(k 0x469ec3169f0114b90cf49f8ff0ffb6921bce7cee1dce74686f27e8d0a6a12867b5c9fc64864d04e616ca7ca60248494add7e2dc99a74b28a15b9fc2b99e9b150817d933228551722825b2a98933b4cb39211fc62b51422e5ce2e56a8b1c65ca74f61f6b5708a916a8b0f35ca751af9165a18a0c8e52505499e81ea4ca9a349fd065a13d909dd7e4b49492dd09eca1c85f2bb18a2b5ce31c66974669cfa71ce3fd8a35c4855ccc56b9cc53087c943799bd7225a7b2cad17d92927a406e25c42ba6d24459015c9ec80a7b2131d1ac316a2e5cea98b511afb14b7da859234c3eda2e75f8b9081649728d071afad45c88d27eb9a0979afa85c6d9)
(b 104
(k 0x8d12a5868223496a56a6fb11a3e52a2a57e3fc456aa771528d948a916af309ed0632c97da84364d2509150ef890fafb1e62054a3ce468d568570a54a8fbc48933bd54a0b849d88f6a9219492da9a3552295a2e717e2565257f5612a255028db78a0a34a0a5446afc9088da9855a568329509892ab5325b29126bf738950504fe8b46a85e6d31f224d42505ce2ca43232125e7417d8bf17f6f252a184b3499965738b5282366ca8d8c8d91f25567b2111f1527a2747e3fc4ea351e0fea53da4d7e29c46a845067aab11af96488709d5093f5fa4ca5a8613abfaac84aac5424d7e9f89355d06525241eca5d0ecb61055d56cb2114a59c5fd567e1268f55d05e6b9)
(b 112
(k 0x48c91c04a8c2434d5622d6a2e5e6c31c65458a1ce32d912313f5550a6611945b4e52708afb8d8b15)
(k 0xf3334b797a1f71511ef95faa466b2490952e72822a5f60a498df29b7384e9a5c6b508d5492f24dcec3155468e694949619090c9478b72a8e62193af930ee20c6c90f72929249b0c3264a54c7db24e6d9a893d1539290d7115392b6457d1af915192c247c93d5393dbaa0329908e51733d29f0116f69854b368624dc21ec29d545ab8543cf8bf1a6c9468b5142c97d8930e635f55188738b87346b4caaaa4b511a0e693aab2572f9192354a68c54db26de18b751934da98bada4bab9e53091921ecd61425319353172e3a69519ca02d9a08bf04dd946654caa14e820cd3a38c2dd7ed32861b4aa50ea619b43a0b249096e9d2d870a3c86f909d7c8a9b2454d1a19a49ad203532fb413e6422534d29ef95b9cc556e29096e6b53e4a6022e45bafc5bca5f28b0d55b9555c85cbe652671192fce3a094b11ad3142c5a9b662aab)))))),
(b 141
(b 147
(k 0x187471aa5dd42791661aa95578c715e870e6b355d9e8906541841b3e8652eae2eceb282dd1771d283252d6506633f0ca2eced934249967e21432a7d2513f6ed069723bb88308367ccc98c944da7c4f8bf04990cfd0264e4610721242c74798623d7709f63d944853ecf13fa5d05babba3a644ab1ebb8f117732b0c4c86ed057b1d74327f773eaec923ac564a5c8cebccceabb28cf2b9)
(b 112
(k 0x98851a3e8e890df3eae4369236496230c794a8789d4df5c89f192890dab124d9c8c8c9508af4a974a78cfb38af246791a6ae29441a3d2312ac33768e13e327471bb2f25f231a8df1432fa5aec8c8a13991eaf62a1437478a3c9189ab753e24711479e4aa9ee4d48f16547c45bb2f43d7651c9accc31b3388a4b2f43d864cc999315dbc44cceb4912378c8535579ab3134b25f1115e316927313e29d76dd12386883a4b0d9e991062e437a64b299ca3c3ca395d4f8a399cbd862224e4a3574c3cc65e3de1e99042248eab95d84ac9430dee9928e892e55e2e5be214092a52634739a2416e6692a1a91a659f3f)
(k 0x2e4bb0c39cbc45db544fb743761a4354327d32374f15ccfc588af1bacf4498a5c94717ea3873b3cc4478a134cfd23176dd0bb077233750ac512a56d672949228e7d9fae5462e451bdcb310610aa711e8398853cd67e59e4647572bb0af2ba8f5dbc45c8a39a51e64946102bb24ab957b5452d1e03442d0d3e27d4627d92dd0afa39474089f176bf0bb53abe622bca3d0e4613f4313f4b6eb3d332112f8e9353dca391d147358688ecc49ec8e42bb15e28e1ab3758bb1661728357576eb2624c70e097cfcaa999985c9248562b0de2324538837889aa9e3a29cc5428a31475710ac550972bb0a3855c68559fccd0d4c90ac36e8dd18aa31022ddba20d86246831315da9de250461a560218aa757a64578874f8c36f93148e1a24683246a75d8af62a159f11)))
(b 144
(b 116
(k 0x13d0bf40d748e8a74ecb453b74868c35983525b0353829e62815f8a76e8af21ec9155aeaa210b5987afe32991322ce4253229d0a9d4f90318a4bd329d57903618a325a4655f8b22a3269d4f9332669561d849987910ac38cafcad95125b4798c0e365644fcc52d2ae4c925a3df445633459fb1ca189fd768e31c4c91daeaed1b2c6c58ca3e374acc665a2bc44b0c31d192d8fe2bd1d61a64a695d61a8e671118e31e328f9510beb3989472d751968becc463acca3c64b591ba3cb55e2cc98b1d86fd)
(k 0x53c6e828ebab375c6c46cb0df55ec71764fc9fa643255f476384968eaf22a5670eab8a72228f162afa3aee32a122243c44486af25a4f6424ce2215f2d7eaedd62bc57947a5c0ca31664c6064790f51c6c90bf42be5e6366711618a311e20d464662227606bb2661214e92142d1e22274478854ed1e06af63b148e9861e4a889faee8eeb23a4968ec34c91519398bac8e90a1726d579852b35d87b0c3f90f036ae68eaf7589343c850daaf61a3c9094315e4b63b4715f3326286c3dd6a38d8b914628d0ac38890f25e484509268e586b25663e1e4439262b1916228cf23a8a321e9936ae4be8a34793f00e992548a9d572af0f22ecaec927e4fca22ec98c6e8e45457c6e665641a9b13e8a38d50b1b87b0d8ebf))
(b 134
(b 116
(k 0x1770f21f0d11d1ce62215864b491d0491c3461c745392d868838ecc5322a230e1f0d29a20e5b1d51c6ca389fa8a3a2844ff2f5116629d76286655fd6c14ebb968bb5f93f4731532159c3a7a2ee8f435bc842664257686216a280880d1e3a86c445284fc856e26c90b556620caccc51d5f8bf14214e99a3c8576fb)
(k 0x107312630d4d4495062b3479c9335c9aa354b6aee3afb27e4bc4fd07774c85dcb420d76b3a392f1474ea0d72fd26247459bf5723554e4b4a294728f311725dd565afd04eaee5b1d17632d46969431634d37cadaec42b0e5e29aa399c35071b1722431d7891d21b35099bc65b111462631d4797923a834c9359ec85762bcf11330d5988ea8c8693d51adc9eabc3782ecb53d10b0f41aec22487a64dab37eb141721e637434c8a31422f73957a644cbee8e4c44c836a3d731b14e50573218e85b042a558aa327eb714b4ac861abf))
(b 111
(k 0x2e46e837a5c42b2d8ea315e518cf5b89d0f29916e4c55e8509d9a89d57d9d8e31c428993cabdfa1bc658d0da499de58e32c8087957b1ece57057b1e5a10ac765cc44abfe3745262a38cb186af908dd54546243475b8a333c4c94742abc2bea29d63c0c988639bcb3c8c4c58f4b8c824a5caf04acbf2e25586b711230d2aa31421b480d9ec619497b0c4dcc6f699142216c72c7194b97a31c97921bde856e46459e4648c76c757a168e2ec6e9e42ed9e6358659d3a990c34ea8c254aa2e4f2262574eb1e6711)
(b 116
(k 0x51ca3c6c50857a3aec3c94f588b125a246b18ca5c90896c6e32af3dbf419d7a51ca3d14be8d526711a383ca2488c6e4719578a55393361bec3f8b38880693c41ac6324444aa94a3ac58626c3549b8d8b35dc655e514ad9313f898aef162bb5b2634781c6c5794540eb61772da3c841e686a892330e124cabba38155774723ac399c454e9910e0a18cc457648c8dc0d7a51d4a21c4294743aecb117703538572ae2ee8e6d0f246e3224a57a3a67231322763703578af04928c0c276671128eb161b1c2852e154809953227e654a86fa544469a8315ebb27e20e6215ebb8c8998791b1a457cc44ac468e4445dd9c4ac2c4ac6e660bd0893106892f6a10f220c808a3aee224928e79328fd648da99132465fa4cd8695c3911266670f6df0d5aea62354f6125622cb3388c6d4ab7)
(k 0x9928a791921fe22a713a25a8f5d8a3a644ca9d922647dc54485925893388d1d5ec71155798646c1ed5e7913a873768a16957b1e064bc51d32bb2d3332360f343988819e65e51c3cc6e465a4b3c8e66c78888ec45621e499af44751ebb047aedf626c4d9154ab1c91a3e36af2825042668ebb9196948e67116aa5c988995c883a38b13544c915132a3a29aa58b1e7e31ca3cb41aa975dcbdfa494bbe1c41ae416745519ab477d92d0bb63857b2d474524ad51fe2cd3231c4ceb279166a3a29252b3196a9192c2c358a5e370f))))))⟩⟩⟩,
⟨⟨(b 99
(b 112
(k 0x3b6f26648d1a890dadb937041cbd2c3b666266c31b41b4caaf46a271e11b4b23276e1e5e33c1adcc999dc5366eed2ce77f2e8db79644692d1c81311e468e49aa5a33e4648c27ea2a384cf27db784e8c4c488f7696926eed3c8ed2324146e5c33c20e5e5b4726a2a3699bc3c43e6e4166a69ca3dee5b6f2c9514147a8a325b7b7bb84233477b94791b3c9abb5134f2665bcb7a8e1736f0f08a792c87306acf44af4988e114791b3dd641497aacb3898995ca51e5acf749db27)
(b 130
(b 79
(k 0xf9286d11c249dda8f31e1569e1543b5d2fd1c2d1b79443a52e505da52c2bdf34f2472719edfb78ed0ae23dd2545274f1da48d9f27a399459e4e1fa5366fcb0ed93b44355f21959f23b793124e7732e9323251cca41646af19ee1a79e4748af76d5257ca932e59c586510233cb2479daaf1dae1a788f1d6679ab7cc8e4e232af33dbe8d)
(k 0x8d1538711a0828f548135e879a7dbc7c89b136d13c853df32346c9c4d88d1b70e62c1a8e96f94e3a4267916669b784d92367bac48499c364628f2398be433c4c5f2794dba45dbb64e6520a5045560a106822a70eaf6a9195d9192a2631da2bdc293cc4969279887eabddae9282464a3d5451edf4157c14a09fa29e79688df36f4f0d991c9cca51ca3d3c5ee1c60c9d3acf4d9311ee4c5daaf1fad51fa68b3d4e1378f29e48d7b4709b9399447a3566590b21a4ca3f426d7623dbe0313648e4e0e50226dbe659992316e5da3c9394f247273295f4ea6cf220448f175f29f432623173391c9d1a71))
(k 0xab1ee266f7988711faf751b8428e1ed5186164e230d122247e9651a2f6321c4749dd56404c362acc5ec656289118a1d448da30c2aa25525064e10457cca53e828e9c47e92161a8229ec38ea25be71cb7887cc66ea0a978b18632ec318861cde1edf2960834b28289cb935b78dbcde1f4f49cb224e33d536f18a3164e650fd5b8998e49a9e50f6f9375d8b723b7b49d8a43df2712629b931708d16796e6aa245783f5c280d2d1dcb86d2974fa189adbc559fb374761e25f35939653620454d3d8749c62a3ac399443e6e49e027c8999257624c61aa4b7a04b4c9d8a7110f4790fa7847ba493c068233e3a8928239610aa68e0da2978f99e2cca081a59dd1a504cf186f724f2f8796566ed)))
(b 107
(b 146
(k 0x26c59aaca7881af9491373d93c8c2757621d9e25acf0ca40a8d1228caaaed1e48c5b9ee76cc496b3c57c15361944c53737242235ef2d59b94999579895f9e927a79272663debf4924e18b0fcfcc470d3e5a14ef71ee7d26a890937b89717bd998a6e6e2625914689054c14719e95f1469772a3c548bdb78a9999f6aadd0af328af3e90f2bc3a53c6ed547bd0d0243caf549352632d5564ebf)
(b 134
(k 0x13325b6b1aa2ce822eb3d2ab3391c148e89b27b695366a486d64dc449644f6be810b346c9c93b2e226df4f91bb4559334897929e8d11b3391b1c3f8ed242bb9a96bbb8711321e69f27145909333575f9e871a7a0646bf)
(b 136
(k 0x15f750d16792915168b3cff6b25249e9aa3244998dd7bcd44b9732ec5ce528e9345d9a64e25c5fa6cb387a0210331579330bb728815f95712ea9286810bf4ba3f4f3fc3eb255c55cbeb76e72f18babdbc1a327b9d7c5ee625ecc2d5e1e346df4f9a844b44a69331eec526c746a8993e94d3894f44c3c688dda1c04868fd4493d24f732038b177436e9a4af5199f16f55ee68ed3d23410fa2a6de2349e90fcf90fb7d3c879352598aa93893118bb7874ac8f751b7c23d1aa944931156266fa7f2dea7a441ef6fc9cd4b33707d9b9332de5be678b2c96b089d5d7d022349bebccb88d9bdbd5267c5f97f40c84a4b943888dafcf64e55cc5c9c9e93d93e5c548713967d3c89b2251b6f24e2051224f3538b169f23)
(k 0xb31661469b2cd2f0f2ae44b848c8a72cd8a5042acfb3726e12f694dcd61e4f49a8bd519f5c2dd2ae3859e1672d8c84fa44545565469f3587b1c224fa188b32467d40952bf2621f5ee658972825354622448a6c47a8d1b0f047bf546e1728989470d5f91915611b4f39d44b78e5948898788999a8c53d1b31638c71463f51b0f2acbf315665649abdca0c64549197baac2473d7e87d7bb84989319e93154871978b37bb15baf5))))
(k 0x43c87acc46a3a50498c3dd255deebf2462a47495eaa152f910f7c9ac54ace6247426acdee70b749b88d07746c8e4e0cc264fef70c318a363a30c46a9dc2ed1863d4a09a2e915e8ebdd7e4b4b3c9c9a8959ebd496be42f5354abdcb3aa5ba246d11665cd1a59d52712ce28e96957694b1ea4b4d115e5d64f31749312cdeebf0ca0e2bb17ef7136a9358ab08aa94793123af759b745789abde3a15ee90a3469c493a264649491cd696eda7a04a78c3202e9599b31337b882aba54249534a9c4b39014a85d548c5a544d5ebad5edbc878891526bab89bc3d1e12b0f59d3dba4d4db9148ed5c59a047b91d3848eace9e7123a8923a9576a444896f408b39389aa8cbf24ef5126ed4a98b1c2a712717b317491909b49b0deebf1739e93187896af4e1147357b93112eb37ab744997714f4b708dd0c65b93bb4e32f))),
⟨(b 147
(b 91
(k 0x1293a474c04749698fa3a3bc4a57e6fc39cbd77315361a2c64f4aacbe5abb25f0d8cbb4748a3c64a0c367a0e319908a38bba08bbaac665ef50ce1243099ce08f95f9767f1d2a9a589d2323b61b419e874965aaaecf91f23e74f41908ab0f64157a0d6430d66f10ee95581e60b535dbe612032219c12caee5edd)
(k 0xe91562fcf246459d2d1a3a56af50f92ff7b9892fa18731f23e632ab26a4968e52df29d3c86192d80bbc61c642a98737ea509919386ab0aac3c9852b0c19d868ce5c934b2de1870dd788ce1c93434691b30e671191a4cf7b5abb4a092fa187b1d252c25c5b437caacf21d44b556e921a3b5d353212505f34346b747490314198c6ca093196941b1c65da4642ee325b2ac5db84a1afdea6ec2aafc00aacddb85ba31c539475fbd45048dd1e624346bef27511ba3aee32ed152296f9cb87cdeccbd2e36424b1947bdeaceadd3c843202c7147d78c346696466c6f52c646cc3d8c789de759d270b2e3e87d0fa4bdfac613d7886b0c1298f01c943391b5d919b1e5c9216726ed25e353af70e96282ed07e1fcd6bbb19af30f9ba1b751a48501202c72364be9e53e564652fa1803efd2fb1bb56a99))
(b 155
(k 0xe9142505e251ca3cc5d2bf2365edaf109670d31b5a91b26f6b11e46dd3434691b236811026506a3a4e266cb3d0e368d69881296386d607237431ff63176204b225a4b5037b8d82d32640dedfeb52961d43a8c6c62fcb4d44b3d0d632a2a582aea31ba1ac7ab24a35324d484ba496881b191d0ff8cd8f2eef2632b5084e8c48fba4464b2cc642990ffb384cf1c18d9ed6546971b1096188ea66632b62bb4a38ff5a95248542484bd8a395a645ab658a18b0918a23446b14b288fbd8c5b5bfd3321081bd94b5496762c6dda47ca0c244dd522d6ff2632b4cc84908295494b62c6c6292115709339212434967b65f241482a345594382829a396306b55ded4b5aa644adda5d552414328e3bfa58a1a3e12a122a36712154b3cdc33d2d09b288d1db558f91ba0b15d2dd)
(b 119
(k 0xa3142ef1d22630f86b1c2cfbf46886d2e9a194a99218fa358654c74b16620655786561ba443498efd1aef2123bd1a62c4b5d3cb64c099e4a5909e591bc9ad41c91b469977e4c42bba58a25709879c69e29e4c4a5d3d6f478af51c6c46909a687b2ce8d61a62e9156a795f32861adf4f46bbd02212af31c8b8bb86bbc11aaf74d34282ef86cc46396f77c6542ed1864f6621da8d152b51db0f27a23e9a5bc46b1586176c58c93d879c69e242bb15e46e9a53e6253e3287bb49096f328a0d9d8a87acd023a45990b5dcf450e33212622ee322a6e185bbd42f5)
(b 111
(b 91
(k 0xe91564ad462adb21a451c841c556d97c838e4c5d87151a0487e3c1fd774706995aa498a5dd2dd1ba3fc82cc4a390851b75d2ed09f3f9523a46e89d5190b1ac5c3f90bb7c84aa855d54432fa991f2bf3d2bf1704726cbd3254c64e7b5f2a6a918fb1cbce2f5)
(b 179
(k 0x3c4b32a615532485e2dd2f65354645d211ff1b4cbb4a591b5b9211ff1b98a322641def71b3c5ba43c8dd2c8c86d156c300d4dea71)
(b 75
(k 0x146f11b227cd9af8ab1669090f55636a308f8d95595b648d84dafa65f24244da133115755234559211994122f532b8a3348d946d7c424ce54cf36f74b7474898c555611f5f5189b23ab524243d1ebb1363fce2ab6e94116787d3c8f91f38917a994187d7d66f522e486f6c78f51177f9d290d7d3228d6f18647d46574c6563fc908afc85fe4d45fd06cf7b0af2b15627587171321ba47d8767afd2e36ed)
(k 0xd71b079559263ba1ee90b73c8772cf310ca8d8dbb46e88f988dd1f81fb74ee2edc2f50c37887faac2ae362dea7312ce30e42486a7af21a3a42fe428f9891b22e6d1fef928d562a7212cf1b61e4c6194630c4aecb315b995da0b434e4c5591f76d349ecc5ea484aa8f57f9cc34dbc8ec14958ae01dff1b07fbb6425be2faf262415b2455d27a93d1f3311daf1bfe368b8f911ae927af587e4c768a38d91b7a8ab6c995bb5f))))
(k 0x43c87a3443d66f51bb2f22a2a2cf7792975867d7c2a7214cbc4bd915a997b23f2b213537c9172a70987ba5ba264b7cacb7abf7b18d17719aad4deaa1))))),
(b 175
(b 153
(k 0x4bca48a323695af94297b14156bb51b34848ab8f96f2df6952636e32cb03)
(b 189
(k 0x30c5da84a58cfbe8adb794ba29159baa44a94750b24558a151923116bf247454dd52294a2c8c8c971a2d2c8acdd5ae724628ea646c5dc243dd2e8a798a114aa316b19aad92cd2922fc66b260e52464aae2a5acbc9498ad04bccbe962866ee3)
(k 0x1152ca54e2b4b5044395314b411c75f4d8d4a8c81954afd44f3459772b4f4292a362c5c2d8ea22d0a4cce7146c55485b10e61a2c66aacbb56937206a910356b145db357a28c1bdf68b0da15552ab5c8a32b4b9156e35a851b14448c35696c718795c8b9548a35aa2c668cd5481ab155a3cd7a22481b8d6a9b0b9a5aecd36728e22e61b3432646fb39e921770919f039b8e3176cd156b91122b572e72d6ce2b4568c97d9411935f7195f5c8b973cac918bb8296f83d24519cf17bc9ec6c88ba8d425265e2b48b8adb3d144155af315a848a38bcddce1724fd6b5f20f3d14b9f8b5afd240e98b508b59fcddc63134b17648d934920b3d176839672d62b6cf658acddf68d)))
(b 147
(b 104
(k 0x12d2af432d64468e2e6bf3309ece482ccecea3c8c4a95b37167998cda18d19ec6c05754d2d5a2233b3444566ead5c93d26f598382a87940c1c2c86354ab44de12b91731bc4a2c3c8952e51b237373d92312a41d1737469a36517a1655239d2a2349b83dcdcae1e6fe911112cb9d5a2b434d5ca5aa537509052c2bf31737051a85b7115ccbc15ccd20e712b5521ec88aa49fcdd42cf)
(k 0x3ca7ea91bea312625e875488d598a95e8a96496c4e54625484a844dd12ad142bd6f8b3282b9648550b9468b9accbc52a6edf61861a245ea849b94bac926ad15aa311b52acd9e7b0a55a59e126e71c665e6ea12d246aa57e28456b3ca95e81920e592673f23224e128386f2833f88b9d722244dcbf3d897de6222951ab92224394726ee310eb946ab5868b0d2455696f8cd11a1b4f60f6c9b4af2cf598cf0e346ab42b91143a5ea9618a91072c9ec66953115ea6c548b5c1d9237cad20e56883cdd7a1b499aa573672b82bafc4486d59b3ca18b97991b40b2428d5a22d72e73d8a9146bf0f2b908183b251a0eeb91c62cf0714b25a2ab))
(b 105
(k 0x111223071535082a4f28510a2ecf73783b6c88884d1d7651ccf6db34668afc1ccdb38952a6cda1c6c8b91154888ab59a4ac57e234716754cde0f03)
(b 91
(k 0x851522a41ed6ab951cfc5d96d15212572a36d949293113fd8b2f1464465e44444ab6ae2fca1ab68e44457ca0c467ea35cb9c548b5889971533f5691197917153a597d9fc45b737296344979739fc44504d317ab8bf1a35fa384dd44cd62888d2e6f0316a2d45aeb4de1562a75b2f12a33ca9cbcdd0a16a44572526328b2324bcb4d06227fdb4678d15ad7c5a91f54d0e7e57c64ce49b9c536e3)
(k 0x2a42369630e0625e18cb61c5174b62ab48da5e4466e16b37a48a526eb53d8c511ab510e5aa54a74db8c51a224469214ac33db349f85aa8db628e28c958d8d154aed9a20426d9252d52b3156bf25e52e362567eb5718aba8e2a66ead16a1660edb28e41dce08679978add1636cd0cd678468b64bd56a95f8ad152db15a8d619410832f5ab8d0b4316633d5a316c318aad1c6b9ac8c3196ad30644516b9a48559bc39dfea513626d6655b143d93f51ae6be2fc1655ae715a2059254b8e8693)))))⟩⟩,
⟨(b 115
(b 168
(k 0x45c2df173dd548bd0c15e93718c591963283775b56199c44a289b2b34188a561e666fb24a51e2f031b62ad5a0a6ad24adb2962bcf28116e2dd2a5cd5a69a38ad09340c458b2f24a5be9a7c8939684995c5da1c5e9ec7caaeaa4b4b7d35fe534968877ce249188164d1c56d768727)
(b 152
(k 0x4449f8d43086910711a3a84a3a7e14e29d575597d449184ad1e5ebd27ed304fd1c53c4646fb)
(k 0x27c93ed4fb0af266bd8d8577d89f6145fda4648afaa8b34fd264e9b1f65764ebb133c4985938a17daac27f122b526538a1d747fbe4508575e83f49afcbe84290f12596929f0b0b6e8e2b3237dc45362fca2abca0c445fbe4a1947b08bd07ebf498bd92da4516366264e46df64468f4909f4989f568b0a4aa15fd64f62044ea1c49d427b22249dca1055a222a169a4d7652ca58a164d0c4555f5524e4957a698c97d85757a7ca18a19fa4eff55c842ee2240dfe1664b1fe558bf3da84539111ed7e93a888713a9327e4cd53a3a86864fcabcbc96a06225b691d1c91a2b1b5e94b1434316d50bfc539c115749a68bb7294d0f6112ad3e24c615fe24324536da7b17e9faa87da1d1e4e4ac8d8a113e3393d2c9fc8cc492756bfda729)))
(b 127
(k 0x5312d57b2446cca46d92a528e13b8e98dfe3e83d52ab4b7a5255656999512dec92a2ff8b88b23a27e52ad28610343a58aaa534b252ffbf8649fe53b7d4440cb64e5043fea32925649e536f85a846393b948ff18a0bfc9d454317a384aca636db2765564e2bc50a2c2bd3eab2b36d49ca8b1e4252d43014dff7d4f89388d4451cd2d0d42ad13e29526bf0fe12d4e50c61d552650ec32d9493b22f8715d3f95f5115e2b3119d8afa1ab4a383fdc6772d8ec0ca19555598e29b4114ba2ab43d845d55425cd26bf17b8b93bad86db9cb6522bc5798755a97510a53689296db9dc55f2d7e8af18b3b18725166554b7a35b62bd8b5107d3098a34ab63b2f16e1175da4949558ff15f556393b16aab16b5912a22f87aa9fec79092724f4124e56dc203e874b0e1568a52dab70dabf50bfe52284aa8b37fa9450ab44beaab534dfb3f)
(b 175
(k 0xbf23b0322abd30eb52525554a54d924edfe469412bb5513b7faab2128e28effaa9a51037b4fe87292ca554a8d0db2204278ff7196c760658464d242b683432ba26e921258f5510e52e0652d7e2869b2a35564c841ed922b6ab1d7da842eeaa2fc5faee2a4fe52287038eb9c4a852a367e27c3ea94c5ace95738c716e10a9f59a1c9505194afd42d3296475fe13f294b455a6d0e2ac4fa6c4dcb59228429cf2e72aa4a716b3c0d12234aa8c74f93b1171d7fc0d5ac5)
(k 0x4ec6d92ba3b9c948c39e68e44432b258b2f2c6fb24a958ff12a25edb2ce5d5524a445029b90c2c8e862c76aa4bc85c853655e53032fe48c94cec95738ff81879293557d90b2532f1295f90b4ab9c8e8c72ff1d6296d50caac2d43032c61e62227d7e4be06fba5ab4ab8ff2ab21a38ad15b206ad7fca61651c81ad45fab5f6225ce5047ed4cacafc51dff2931e61d2916affa399f8da55b64a4599295fa848b9c22ab174b51a9569cfc4492325264a865e55c2ce355e8bf17b1d17a58d0329508c718f2934b1d4ad1ca397744cfc94c6db6284ad315ce474a3a845eab5f733)))),
⟨(b 140
(b 112
(k 0x8d21624e751475799c6d469212aa58d3696a349687b4da86ba9f033d544886798a6d2d4f92d2436b4786d107a394736dad5e5091f5a86b09b988af15e7725a342586d4da7c1de4222ed6875faec5a8af3b95107155b6449e8624696fb4d87129aa8a96af7a92f96c944f9155b898c1d5626d42df132ae9232eebccbe2214baae5c97d0e0e26c2c7114d89f6ea3488ad43aafecf33)
(k 0x40a6426d329f06220451f7e9936aec3689f4db7c468a72e29f2ac4fafc97b143157e2878d09b1edf53f2112fbc9239988da0c4532444ab9b40fa354fa65fa2349c943bcaec9089b24e8d4fd05f66083fafc22e429f08b27e422662eab08a3d907142994fa6db2dd18a22c5b8454daaece26ca58999b6cf3113155d0e0e364a3a2ca0c8ca0cce230111a1fd6637d560ceab1329b23e8b4f84fa842d53e9b2864c5be5644dcc64aab6c89b136c5619792824c5be9b1316faad7e26c4daba9114d55c9497b7daa59c2d6cf232b32f1ba1c490bed2323d1a1c56a2b32f09fa0c857f4311a735654c95983d1c9387ba095597863d1b43286b538d2d76f5))
(b 144
(k 0x931ec5989b0b757a1f1b262ff262c52ed86f515646c8fadce62cc5993398c7c46e47154b873133888ff8fa5c8fad44991b8f91599afd864544c62b2528eff2925252a3f7171b131619638accd5e6acae89f29828a5cef63286f50af98cb451e365c52627cab9dc9390857c6e2abf5db1c8d818e9fa4c9498a871b4ce2a48c97921a1c6cba9678a8a1c6d67337e88d29228499893a19ddfa712364851a09e9549962c725e498fd50915578f587a644689950b0576e517d7a8732af0f097aad0e362cc46a1c3986d27a9cab8c72c8c74898a970f618e974ca7dfa46c8d9ec3157a9913e4be361d41ceca47eb29999b1d86dd)
(k 0x23492aa259492cbd664bc3564abba0c745d8c58bba0cbd2339957282506872329650e372f59bf46c96923e2f0e72563cc4a0850566cb7e91f16afd505aa5ac5b51b5949ca3c74a08bf72abc46d1ad328ea147d772117a27d8e286ab24f492b217c8da6f173114326c75b225b491577d8f91f11b8fcf4a1cb52f7e92d1433d23e5665b4923e939432125b1d5d897b14524fe4f4c5cbcb3c9c9b0f0713d893951b1b4465a643fded1647d76024c49bd36a12f682dd23631ec252ca3c8523a08bb2de8f0bb508abd28bb2ad1f2116f40c8e8651d0b17618f99a4d9ca0a365aca5d9cbcc841ded6e55dd0e4e5a48fb1c4d89b63e66631523a46e6223abb1225085dcf448a6d2f416e8b752ccf8d9a0c8ca4cc4a48d9a09435b99711b63a3697278a86ac6c5ac5af375947e86bb13d6ed0642fb))),
(b 193
(k 0x124124e6acddcd3242232f127249e423ae62592de819195d2638d0e249ed6ab9a87ac84126bb31ac857a34dd246486b2f526e82bb2ca58dfa5bc90b4e8217731ac96318b55e3c98d7e6ae90d3a08bf17e73283430fd90b82299a937acc34dfabe5bd371762f28d2ce5d67b193508b6324659ccb86f1e63da659c5881263231474d3c43d4ce3d5a62054741bb96b534cb89dc7cd64f2518630cfe26d1e484b3d059611a0528d2c85b91c9ebac8b3528206546c94b2235a7c70f39a856efb9ba0d9c60e4b37b19352c68d55c356fb67408639ec5bcc52a91)
(b 175
(k 0x1d4b18e9918a3a6875a0a6c8f94317f1f2baabcd5765561a5be4a1fcb1ad48cdacb1c8c55e92a1aac65c9683210f2262235825a4f2bb53492c7c15ebbbe96b41b1896eed6791820e48f563da0aee873d)
(b 173
(k 0x13d16f416dcac93d5d8b733359a0ddc9e9772ee815d8c1cd43c86d46cf5d24f64b5f10343131e19412726ee7a59bb8ade7c51dd49eafcc9a6d022dc9b5ed9cac93659e9a4b69215e2f37659d235d1472516e2355e2bc8a59ba67a2ab8334d6f2ba293bb9e95b5bddc8f96e5548f96f2ca367b9711a1e4b21e4ea26c5ba349ee5c23eb35b0cab548d9e8363)
(k 0x484af846a5643c72deb1abe176951195dd8e828f9215b98f0da3dac99f2de953561fb5f46d8e7ba7163a0ab2256420bb4ac861a234590b36374d5c2358226c57c85b318f40d8c4da5576304a6e3cd1a564b6728212b0f9285f95d2d18657577312c65757647e823761a50445afc47b0e4a8dac92d13596c345beb325262e91ea8e8488c457dd663415b85461b6316fb1dac609c1369657a9ab592c62bdd31f2d625706b18d311a91add0642574bbd041e51e1945bda577e0ac4b49692837792d9ca0d54a0959c1c1c8fd6e7b37))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : (((ClosedState 279 (0x80060000210020000000000000000000000000000, 0x40000000000000000000000000000000028ca188480080000000000000000000000000) ∧
(ClosedState 279 (0x10000064000200400000000000000000000000000000, 0x4000000000000000000000000000010003cfb110000000000000000000000000000000) ∧
ClosedState 279 (0x400060020200400000000000000000000000000000, 0x4000000000000000000000000000012403cdb100100000000000000000000000000000))) ∧
(ClosedState 279 (0x80000060000200020000000002000000000000000000, 0x40000000000000000000000020000820028ca188480080002000000000000000000000) ∧
(ClosedState 279 (0x2068000200020000000000000000000000000000, 0x40000000000000000000000000000800028ca188480080000000000000000000000000) ∧
ClosedState 279 (0x2064000200400000000000000000000000000000, 0x4000000000000000000000000010010003cfb100000000000000000000000000000000)))) ∧
((ClosedState 279 (0x60020200400000000000000000000000000000, 0x4000000000000000000000000000412403cdb100000000000000000000000000000000) ∧
(ClosedState 279 (0x2060000208080000000000000000000000000000, 0x4000000000000000000000000000000002cca582400000000000000000000000000000) ∧
ClosedState 279 (0x60000608080000000000000000000000000000, 0x4000000000000000000000000000000002cca182400000000000000000000000000000))) ∧
(ClosedState 279 (0x10060000208080000000000000000000000000000, 0x4000000000000000000000000000082402cca582400000000000000000000000000000) ∧
(ClosedState 279 (0x80060200200020080000000000000000000000000, 0x40000000000000000000000000000000028da188480000000000000000000000000000) ∧
ClosedState 279 (0x460000208080000000000000000000000000000, 0x4000000000000000000000000000082002cca582400000000000000000000000000000))))) :=
⟨⟨⟨(b 111
(b 91
(b 67
(k 0x15709a57f270f09a27b591836f37f4f24f5fc9c5c49c6a32717ab917b79351ee65a7c8c369375e98f2bf4fc98488bdc9cdc9a1b49be4ccb5b25a4b535a793d91888bc4c3bd48783fb46a2ad95926ba79ee04265e261deb1934f6f978e929c64e7bdf11a45d4fcb9b897bd498ba47992fe5a6497b449a851cf465166d17a86574b064f6325aa493174a6a61c9ae2cff1b436d6e5e1464866aed1319aba64f7b24e4f4aab64c2c449eba71e174458d5321cc598bf4592e310e649245a34b)
(k 0x12107f51a9c6cd2c9092f14f212c6fd518f76c94b13798c9dd229c7ad3c81c9c9092774d2c939273170332927859191ff2740cbef65d2be45c46eac36dec5eccc762f46d2685d2c626681c789fbdcbc3ce43171ea8d93826ac66d0b240cba390889fcda56c9a51e663d6f72f236321343f6fe679b4399232e88f222732b6f336cbc36b9a79c5c45c2d9bc4b368518d6628d5389f0e99380740974c7a3696990d98c8d9458ee49d3e1fcf712ef50fe9f5991f08d9cba451bdd7e22e8b33c22f168d1122266a7f0732427f2c8def70d09fe3ef553b4456c8bd5c6a0ba25cb2354cc70994762249a4dc219032e83fcc4b38301b3289898c4e9fcb32f11317538c9c5c3fd6ca49317ad3c46cce321742e9553284519421e425deb8742c8b1d54cb2f08b171962283b1d27732a364ec1))
(b 67
(b 101
(k 0x13d264137319ea3c5594b9891255536d91465a44dcd6632108f8d91da5c446581de6230dc28f8d8ab24e11b27bea9da24dc6591b4bd1ee17ebb4679b20fea370846ef74f87897a9d7af71461639ba9dfa244319e4896cbc44793126c9a5076647c8fcf48bcd50fa795f0cb6b9388ed8c68c9e5e11b8fcd459d052f0f23463e97c9e96f5)
(b 105
(k 0x57c9ed8cd58f3262f71d33dbdc6cc9879c6c4496740d7ef61c35fb1835b5c9c4c8a308bcb11e72d322d16628dbe81b1899133af2de1345181cdfb3a06f72f2de0b75658e8a21e43d3d22a4727372ce045b39ef3db18910f44d9160f2331e1573d08a29e62f3302e90a7afbde365e44cd7e5e29c51a6e2ec479b65e991a874a6457e823a67b1bbd8912df2fb1860a47275b)
(b 87
(k 0x52c36c6c1de4f2f0189d57e01c55408b210c071341aafcdaab0c39e91b7085fd65e2bb0de8b87f2c8f347c9ebf5860fe4d246790fecf0fe5196348c7cee57c8ddecb18cf6ac9ed8ebe46ef625e5f1571f938d4af95b979938d934daa7)
(k 0xf711e7baac2283fbd5661359ebd5769b13dbd897deeae4beb645470bd4498f7879c33da7979544c98edbdcf4a7c3e4ea3126409352de6daf8750e19384d11e0f1ee3da7a05823d42d8f73ba5c8097e01d1e23cea2224d43a8c9359860cc4d10ea1dc68c9cb6618c4af95f26c5c988ff346aea5b7c3469e3464e1ee938d9b54e89091c9cacc3e7a25e5a1dc76a975f1ea1872f838d1a5c9c96c3d664f4e0cbc749e230526445c35f25e59d4f83c3d4659c4f344c59419bbd48898f7e8ed688d1a5d7c5bda22972f7ac9ca79372b34f83c3d4e8d14640566559678789bbd453aec45aac32deab3188c111f3b861bde1e22c78bf447c8f94b9a8f4eef518a9c45aac2624d2291f7bace9e2ccb58ab29f166524697d8c538a797934da43cc591db190fa7967a5a9dbe91))))
(b 79
(b 94
(k 0x18c90c5c5f989213959e935ed8a3243091a31f3bc9c67c741558251a4c45d46e12f481855369412671f133afbf53224c91af5825043f4dae13170f68bdc88a0e484234888c4da3522e99a7532206cf3dc51c5d82f112646d1e4745ea7481c7d32f30b60b6350b6638b92127aed3f92710fc79044c8c51a25afd1414babf1f7b91d29a45e5a9a93598bc4c328d36f5)
(k 0x23c2689b439273f91e811d27722c8497b90a724860e79939748777b9211eed922ec1788f10774b1c21b5263a4ef391e657dda45dd3271e27bc1d4622c4cbcc83bdd3ebf1862fe222fdee0674cb0d3624ed92ce3511f1b09a33cda9919e265ef074faf459c9ed2ebe4893510f4d9d3270cf198d91d297011dc40c3da225c4d832a6dea2fddb274e58220451c51cc5ea1829b3f83146cf446d2d2133c7a97951bde0eb314636493a3c93a8e361271f22c7e9b29b1eaa333d323644dbd5a2b5))
(k 0x8f1661568fcb97a8109baadea304439373fbd54e17af547a742acfe51c28af45eb05361ccac92fbf93a7f05b269313f83d4e9dd4e9913e25e5a1dd1e0b6f529ef10623846a4744cbc53b973825bcef271a30f5383fbd44b8c5668d11e23c4257f2751841cb649d46f524e53dda8f4d88f0a33453646d1e751462ad1e815a87f0ba4046cbc5563457651878aad829b2023a63629e0c502f58388f60acc4d8d10ee7f23ef78e89b0feed146f7709094989b28c1bd36c178a9d222ec2086325ef11e2f76c9074789374afc519272d84178a9c18de20ab19f3176914eec14e8e90a77e8a3768b30baa77a9d3672b240c2e1225d11ebb1cf48acdea7490325e81518e911e51f064f071365f8775991f0b71d0dae10832753b44459275d8f15188f4d88f59b051a65))))
(b 147
(b 91
(k 0x48c2ede6c7133191324dd8e366720d933aac4faee329b123a795929e99aba163a68e2829f0bda0aee4e9bcf4938a0c9d472c8a0cdc9a8d3a36832751eaa51cbcaec79b7d3631dd32114e5d97d17a90d1d232433729e5dc9de2cf26e48e161e48a42c74d1d024d43c89b78a7c1e5e627e82a3aec5fba64e2fcaabcc8c9e6796fd2d09)
(b 87
(k 0x1bf119a78a38309b768bb67d1c1e7374f8cf1e45f8cf4fa369e51c67d3c79a8e27e477719e46de627d77a3aec4659ebf2c6c12c92119f47136f34094723227d9e58de62c7192eef3558e4da2fc78b3c48490decaa27d9ef35e9f4205da46ebe1670e156ed19f871e83e94b2bbb4424dae1149630a451c194f0bb1a9b4b5c9cbd3c8ed186bf0ea5920e6d469370f32709155d0433f162be7d2b77b5e93d93c6de671)
(k 0x790778d88cc6c5591bcbadf27408ed4e8939d51a6511a194b3c3cb211ebb2349b29cf24661629c465da9b484cf8d9f49b937d59ab288ed4697d0d14dbb68e27a59e6e9b878df05dbd6324d54f3d1678793d119b1d9e8e56cacbce360baab3ca169b17a26d5614ba0a6de7211665d8b3176599b84529cf2466168d3e919282a71574b1da31c84858f112e8f1c267365561a31960a6c538672c91985a34ca0da6515b2c9c22f5e653e1f372b6156592f5e64f61f1b38a1291)))
(b 107
(b 136
(b 175
(k 0x59e66812ce2fc9eacd1a49136792d646c522f6a53c9c4328b34b90f4cd362f4f24f4cbc8d4a43d3a5912f47a64a687f11aa39e88d908a721ea38491b67a2497963cb8ddd8e6e4247496f9acf69ea1)
(k 0x65c4889b3283b1c5434f136811195bcfa1c5361f4bd53d9c51846e5d0291893285330e283a369e50c1c90f388879c51b4fab848ce2b3242a313349a9ece8928656c5e964998a7ad933a7ddc2f6b629c5ec6667673e88d1462f54f33448631771950a64878913c91214a2f4fa592065e95b1f7b643f2781388a33a47bd2447c86721245ea2499b7656ce21e4892679a351423fd262257a4f2667a91f9089b9acc54e17b6353c9eaec9eb7d3383cdca7881d5840c7d3dad8931467d2b621f671c90fa787d9b9c6de4dca09011c33d32e5c9bdbc9b935a7c3c4c93d40cce0e1364ce86973863240c05e5c122ab2ccdc329358791227a453cd3c81a654f1b))
(b 132
(k 0x12711bb79f4a104b3b9422f8a19c8a50774ca85ca2ec5dcd45088132a8e4e17c97c9c97b1c3e9272173550b9666bf29e31c98a6c2fe6289b38a1142ab0e2a512fb7b7c99d3c98af66e2944daac9793538dbcc71465fb96362e34926e3969e08946a5ecf350e5598491489b26ae544a8c98931a09674dc564f0f)
(k 0x12f26a10d1a2b3074daacb38715f91546c64839674682ccde5f0f1425bd4626a20546bb0c69197b845d8bb0e2ffac8bf142ff81b3c9387f978973c5154d87d49d1a4c4771218da6626e62ab1762ee3a2ed8e4b5e22264e8d1590f239ab8bb4c82baee16a18c8591ff3d22a9b146244204fadfa18a3225fe68a5c3fe6ea10fa37e6e2cea34488993a361e1163fa9c1c682a30a7a0aec245423f54e46c8dd048dbf5464d45389950d05155db942ed422448a14b37142992c8ab40cbc5087d11aa15dc5dc2f50814493714653b845388951a324de1f4f488b7a22cf868991c287cddfe2468b11629d9e246cf5f92c5e8e1126cfad88187cc49e87a2fc20452e1ad96f87a8e36f7)))
(k 0x33c99bd467897c65ea2fdd25d23251cbdc6576485fe28f111fa466232f998bb2d4bd9655dc644f6322ee5f337a94b1b225f355fccdd2991175a9d2d10b34489bbfc74decba3fd27389a244483b84558ab70890a7c618cf504fa1f4b31b5f91b5a943472422ecfa27e0e2d4538a163a0e9f2222fe8ebb678a713e27ed616577077090713f6b504a39319094188aee32f1282235761d4bcaecaba6e2864eff9089b2434b1865d87767d1c23d3649d12b58dbb4459111ca4d6227d5d9db28e2aecf21a08c72879f136bd0aa19ec71aafc4857a2d7262cf4326e0cf4dcc4b3cdd41d5d6c9a274a0c9d5b13b43bd9c4c9967a38e518e33d373118f21ad8a0d6e4629c38b3ce5a19f636f30c74e8b2235425b48091f1430947aac8faf44e6b64688fce542bf76ba53303)))),
⟨(b 104
(b 157
(b 175
(k 0x4dc9b937c2b0ca998baf9539bda4c58a9ac6cee72ba5be8e26ebe51ec63651a33539b38b3ca4a398bb38cdafac692284b3bee6f23)
(b 119
(k 0x14b73c0ca5abe4448895facb9cb5dbdf743119b7a22444626beaf163652975373d1c588336b75fa1c6ccb8650a1b1ac5562c5721c58737)
(b 147
(k 0x464a48ad19a58e667b232472f50ca5943c395b2b76f393391499196ba5ccc84d0ece4b4888e7c3d2e5ea91629c8b147d599996323f2d19b394ac88ccebe4e488d265eb911184a56566861cf4b97d5cb2989a493d19b49be8d1162ad2fc3455acdb095b81854c8c5e8b7d2d5252e06ad2debf25f2d067d0ed21e646cdca84bd231119eb1142c90b1688b1739a456e0691a3279b18add7c8b5948ccbccfacd1c548ad558b3af450ab459f2aa92722be7a61692b1918ad618389e4b1d9c488b13cab57337)
(k 0x73d1c56e8f031631b147848a3c8ca392d2b5522af2350c0c918b18d8b0c8e6edb0f259e36cdc4af4755ce36c58d9cadd1cf22c414832ac4f2db9b8bd162db1623455ecd8d92f15646cf646da2af24d735f28e21457a041cd7c66ac63646c54b0c668a9a5c65b6166ad0db50929569e4b0959a5acf2f14a2a70eafd1dcf43))))
(b 121
(b 147
(k 0x1371722866f1140ca5879162b999a36939930f21e606e79bab46996a4dc88b9d2a4dd62296810f6af5cafc5a8e766cf223d5e2c59e9b1ce40c68c6d5e40e3f2d222254a1895888ad58c566e57c8b162cf2ce2b3119bc7e073f)
(k 0xad15a2b5873711f888a1798ada98b796abe588b193858ab421d5a2e563171498f959a9c466f3f2862bd72162d9698509239fc651d276344ad919e456ae4d3ab91123a346bf1748e8e2a49fb4ca9ace2548aa367eb714222da68eb644a8c313f18aa6228a8a98eab66e1538bcfc10f799f8b15fb646be528e88123367a5a6ead93b9c939475693f13fbcd1c8ec9c2b6469fcdd424fc8f17a48c8ecde222753f3493f7fab4889279fadd522fd2d13b8cab4548a1b98ad65cfda651d7b12356c9c4a56ea3cfd6251c5b552af68c0c4fe862a6538e9474dc54cfd0a45c2f68e791422f4f337142a95bb6c919a257c56a4446cfda62b457cfd722a4a1a7457a865ea3db65eca3dbc2b647272e4a4854b4cafc9d1a5ccfd631b))
(b 166
(k 0x2aee72c651dce51df658c88cbc4dc0c2fd52fba5a84a58a91275dab91d1668e56523095978a93c8bf25f11a3d2c979338ed5df63fd672cf470a98b87dcbe3b5781903698b0d2e36ad11d5688eab68e2b65e2be3648c9997d9792f2992b12b2f56d2df6b923a2dc91b9e8e52e0651ca1ce4a5911919430bef04f311a3ccdf628f4352cca82f47947689e62e454ec2586864e5634756c765e2972916333145579696d9fe9984b28a25596af3ee97438db348191b7f856aa465aae2b6362b572afb6856b9c6dd5c2bd9b1ba18585532f10356a8e52573237d9492cebc9a456a34a990357c45a73f13f14791ab59a5cc91de46592394db497af2334498cd31ab4bede6475d31252e5369a1a56514bc8adc4ca48dd4c33712334c9c5a8a624b794c8c4a59affa48fb17356973c5d1d532661768e51d53a1d745bc873dd263b27)
(k 0x56c6c56b348d858c6c34e6f035690307356c6d9aab20649d421e53316252e12fb2af0356947292a1c9cfb1479395ff09478b8ab9ea871b66c8c1568f0955593a7b8d915256675b26e93856abc61cef278d8b12462b5e65194958c25f6b92862c5a651cb91b6cd19e2c52ad38b95313769a922db4993ac454d2a146a766d0e363341ed5650de44992754bfc60e6e54e7a286e6519f6a3ac6073f))))
(b 116
(b 96
(k 0xe31421ddc7631f62a5c69b1f6266b18c91940dc6890d3b3a5e17a897d94230c3eccc099e48ca2562ad146ab8e34d8b11f71943858c648db8d12cd2363fe4e234719677d9545a68ead34e0f7518a3fd9a38d621c7191622c6325b8e8b50e6b111ab7116ad6988127ed3236b1428b11c68511ab7508b50575ad0c2d5c664a3440867468cd439121e50ab17da9c4495f628b72329fb8c19bee861c6c3468e52329fb8dfe4b4c9b8c9394115b8928f4983c8c4487356c64af95fcc882b8e933f58a4c52e4e2b4a4ac5f61c4af8fba496fa1da49e94913b69dbcbe57ca294bacd0d2b3f13f7fc6458a565a66e0cf41a1c9dc715)
(b 168
(k 0xdb2075b26e2c6372330c81bec8d8c9cee069790919a50d631b1ae96c0cc4949bac9d37b48b121c4489d147893d90cc288b26eba4beca23451ac6ea5728e545620ec236b25b37a9c4a8547278b5486d293052764ef1622692226679358a4d86e32de2c68236449adc62c56d8666fb19f5896f2ff65287693276199b8e8e2b456622e31739dd0606204a5ab43d8589fd5acd0cd58a760f6b1a8b8e5e24c8d0adb998bae95da083ddbe92a8ac49dbfc669493135d32b5171d0e4f19)
(b 88
(k 0x6d9032972fa8b8c6293707ba0c9cbfc6d621632716307669b638e076920640df65e54b2a62c6b34314a41693272862c6f214f75456d257c8ac9c8aabe928114e15e92445267371cfc818a92375f28e194f22c552fb0e66266e0aeb1a4c9e0f230866a4660369238e0a6a50e41c5ab8c8388d71dd4f621cd713a20b4354b8d26c328a3ec963ec7d8bf6688958e24f62c4db28afb1ff5949893127a9162499ee9319)
(b 80
(k 0x10307b81da4819076d8e57dc8c81ac21f63dd0561ac849a06931922a2550e3142eab4ae224f629526c314e2dec22dcf650c16fa5ba92cba9ec455c761b491f1430314afb23ed336ef23ec3ed6ac3232b7a486dadc5f89d5bd65273f)
(k 0x4bc2b8db53893ac56f690ae4bd8a41db60af27146e566824e0ab10aee57dc8c399463643fec64164ee33952635c931cacd5789514e49d3ae35bcfc568c38b2bee4661682b1498c48aeb153893e14c2cfd6f1916228d06438bec1c3fe7e4ff524fc9ff144e29e0ae349b0c718bf16293398e34e8ff14228696bf0dac4a962b5fe938c8fb0bf838c4d7dc6936184ec1c71c648cadc46d3aad866b964649ca28fbb0abe327f20e2c4a2c6483dd55e571462bf12c3093c1d6246c5ebee322549386d6b9ca8cac67e1a70707e2c55ee361a4e9225458c8ca3c6483866ac55e46d6e9d1196693f5092a41cc31c6b74e90c719492937d578e35f919274c31c156e32bfc495c528fb5088110571a84a52567e23743287618c8b70a14696e2055ee324ecd4e9fed27b)))))
(b 156
(b 88
(k 0xa90d249d8a48e36ad186fb2be51eae50e5e0b1afabe3659c94d2464d7e4e5a454945a3abd2f7dc1c5a899ad4a3d0d3a2d464a76b624e9d162a99f85595197a144ea9c2cf5f93ce450d3ab2a4d86e3)
(k 0x7325a47ec24b54fb925b8915e2cb0715ed1398c316561e243735f2becab69ccf65944bdc75f207232dce49c87b1866771868c0ca9ac414e595278961b8cb71d1a651e8634497d0c9ec9e96346472918a30c96b8f121c6c33154e31453b0d262c4c90af58ae44992771b0cb53d8fb167afd6ca9b9cae8d6d860f234fe7248c72abc7393f71d0c9f8af91c9e522c451d3a5465ec38ea8c538b50a35cabcdf7d8b969a06086b115e275a2625473929d9a25eaf25efb19a938c98d851d15724aca9d9d4369d7c2c6de15f1b94c8ca98c4d1df697cb60e4fc30ecafb0e495ecf271f647e7f4311a40d2716b3fb3866a05692a73fa192727f1f4bd6268d7c2b72f7d8c4e84a9da6872d272978a9d2479cbeda5265a1632724f39b2c75c6ab))
(b 100
(b 168
(k 0x9bc5c2b4f65889d888629533b68c0c619a250622fb286275631b0b52df2b819332a75d2a77527765619110865454e444a1e0c9d9b526c3236175b9c0e762b65ed12af0a2bc16a6d88a748d97188b0c4ac57cee064ee5ed12ac8dbfeb6584a18b19ba77710b150e3789286a3a762f235da33bb2a2ed2e326615195afc99d845296f286cd99b8e8e15f61267232af417d9792af232ae1a434dfdc65cf6e5454b3b819432e2625175308d086b1a38cb9dd945787bb2971a9d446491a19b9dbc8a7588aeb8c65b9e87419385b24e5c9275682d98cc3afc619635171e2c568ada58ad1635171a945684971ccc6196f57941a1b365f19)
(k 0xb71627393f8c98c0f93f8ca4c718a1953afb8e7e6692c9bb124445d66e5d67e7dd86d2142e31a7471c6fb31657dc727bc95d595268b14393861c9f124de7238c73232505cf89e08e323271e2526324d715f9586361b8ef29b116464719519bea49615eff29650e7f1b28737b091b46430e6ee349ca434ca2bee8657caf95f468a90cad358cdc9f9199c989a28d1a09472977db4d0dc6ab))
(k 0x286cd1a73f0c9918b1019d056ecda1c9c27eb1a1a36514326834393a56fb2861032b34caf99b7fd0e7e1fe46697438d8b17d8b527e4febe8d282b14ac649698c93fa5d0e4e2c4bab0ac31623fc49eeab16993baf8b511b672cab17d89d2824ea544eaa68769286194a1aa4cac9c5250c951632711aa969cfe6ee3))))),
(b 152
(b 147
(k 0x5dc546aeb917779cfc325561922a5434bbcaaacd15688955a28a925ab9192cb8c9bb945a3a86961774713e59d92ab2825de96f3668a105d88d15ddc0c6eeaf5cbcc54b567f2328e1667e2855a31c73d141b4b5b1b245a8a0cb577115ccbc4883151d5a2257a27c509e59a5bc59d233f1362567ea116a2de9691a249f93fa08d590966ad33552554505665dbcca0d14a094159c457333)
(k 0x121179a5cad332464a48ea8a4e622b3246bb5c917668ad143172972b2223555e315c22e6873373933096b1dfea118adb142cd71d1ca89213cc7fa555e15333708bb176695092d11abb5c8c73342a6ba2568ea11e64a4a13cd8eb96d84a972f315654ce6496831717fa188d2c343949170af40ae44fb35e72369863cb4a399d8f8aba0c5c2e55e18e1b5b6af4694314ac7509c2ff71cfc568c71434b6d8690a39e55e52d5751106bd0a134c759a2bc5088d222a15988712a8d63b6c8e91157966e75c9232b6c918e2cca62aec9a8a5ab926655966ad1e65453624566cd62856b2c65b3457ad45c8b92f6c5a88c356850dfd9aab0d215787486aaa594315f559f8af96b1c88863d2ca5d46b6246ce1432da18c503ddc5b72d11a28687518eacdc72f))
(b 164
(b 175
(b 198
(k 0x27e8d34c9f93f5fae44d9454a852a555a34c935fb9c649b19f9294d87da357ea10e75cb34628ad5c95130f9f2168d242544b7d8ca6b9508bf0a6e39f857d44628a1649846295125e24cb818bf2bc1f55ecb252b9102c966aac5a8b51ab7c879b7856aed1a5aaa5f615ecb718c9196af08f7ceac1f5976f668732b459d36b50cd3e88f56aedced50617188916f85e1d42234578d55aa24a8849c3a85f6c7)
(k 0x2cc172ab7d9639f9cf67065d8ef21936b2f3631b2337136755847aa5ab250fb2c789e084345866c0c66afd762e4c3992cd19afb14a28593035596f15afb14ae70c93cb35ab4315a58d0a12b5319ac94d9619fd246889f9f9ab15ab50b5e0b9ece284c598b688fbb3aac9fb1c23dced5928fb38caeb5553958b516abb1f6355ce3eca2b9caf6718a31d42355ced12526292915ea1598b2a85569f3869246c648bf6a8bb30eab99b349f95d54c0c1a64bc48d35c903aea8461d92fb25232d7e22c5bc0c6c969aeafd663445bad4cd2ba7dab5aae7a1d2ca29635096773967668e71ced59f96f17272d1a4fd42fb252146decd19a30eb3a58bf27ed556b9e8723))
(b 187
(k 0x40c5faa42bdfe586468b242287215f8ff7191f81ce43fdc7492ce46cb3d445ca2f3634eca2a6a72915e2843092b03548af668af5c8a110a2355e2bd435116a4cd264e55e20457bfd434315e23d6ae17197919646d735510b5fd2c32e0b5fc8da648495d2caca8b237daac282957d9a50977b20743103908af91bed523363646c57d0c235524abed722e456942246b946afc4e54b11f4185a552969aec5a90b12adb54854ab5ce42c8588d91ab5f61f6a90af8daac34b9d9a50c5aa142ad965cd6a46abce171b544a8b58190b7d8a16d8a123745117295c850d55a628650d12b5142142b957bfc8f8a1578955ad55c6c7)
(k 0x2e46ab34bb95566dbc554a0d9d922ec54879bbab4598bf64ae69632464acc64aec52d52d566c8c57967163b3b3422494afc55ab6f6e3a1c0c36e3e958db5c8a52de892fca88a97d8fb63ae4908c4a7c7f9bc95d55566b49dd558e2fd76a116f90aaaad24a9592556a6e970b25295895a07512524a4a63ed122ed7eb9102152bf7d92981ab69625723246a0d6c4ad5e2ec4faadf617eaf69d2c5d9511a7972a35b559830cb5b1e4e3c3d0d9b1b1226d8f924ca1af59b33)))
(b 120
(b 115
(k 0x4eafca0aac54adc5488ea748e9337d8cb93aa682136bda8843197414747dce566f91661674d23e739c893e86421cc56a4c3986949a3c4fea240c7988f55c9f12352722a44a9a489738d12a3111ed7e344938d5574725e4bd2779890da5ce2dd56cb1121e666938b99e5e608f5495d56fba0abc9c92717e9320ec22c2f95992723a97d6446eda1e6cb2ab4793d964250c3ec52a92865fc6c40841a3c7212af31a3472487d548a934c9e82bb)
(b 127
(k 0xad2a4a893fa0ad465a7249e821973f16abf94a2c5997e4756e49c49cfd520d3275abe4a888fd4431e9ab39c8a732e422243d96956b2c5488d2a5b6bf0c636e8e36c6d9cd1ab5a0abc2ad5e4fd1a40c57b6d3a2fc106db9cd448f9b7215a92f0a731c855ac3)
(k 0x2522d6833f0523c851186b544857d1c398b393ad55b032824fc6191f06999d067ea94a88d2fc90b0cd11417c8af208f948af4c393f4a9412422be838793ad51224e932665a8b3578735dce4458a9ac8b58fc84489272873327f1f548bd2662267e2f6ae91578b527e8d2ae42e7e915dd055afb141a385babc506cefb5496f2824a5765faa4909435b9436191f6884fef7410afa0e1ca52a24fca3e2e82496434b5aa264e52c40826f834111fc3c84d3271474d89b0d351938e124b672a3552cf4b3fe7ea94a8b516a24d7e8b1415fabc8eb0c7d923a396481846c8eae11aaf2aafb0ea939f83ea87471c791bee66a915e2bce63ed615b9e43ecf64a6af0b1662ec5dc96822bc92b0c50d02bb90c9d5ae70fb618b7578932fd7a51d3a3ec5496990b0c2a446da5365a512af282555864843eeab4157cfd2adb)))
(b 112
(k 0x2d497ae45ab8c5692f558a12b52623493dc566d90c62cda1a6897b8c3ee9b27b8abc4bd7293aec6d8955c8af698ad34c568f39fae6b254c64ae443b6c36d5ee36195112362c9d0b244a3b6c52db63cd8a195c72f2962b5ff0324e58446b4c46b6d2a22452bfc564b889fbe886c35571a073f6c8b92068910311327509432074b71d44316a6ad093aacfe3f2111b4a97f07b5ccbca5c0cdb4fd3a2e59224c206a1a5b942473f5cb2c699225465e52e069fc7d1647c0da8d97b8c30b4c5c84f8738fae51adb61883166a99bc5688d5cb943cd2f5cb2d7729)
(b 104
(b 172
(b 115
(k 0x189282fb20661df6a92da2bd264463a505f6b90d22b47395956c463a0d2a17d893246f92a68725f29324bfa1d1ca088710f2b0a195d1dce165aac5e7ed31fe4a686192af193433ed56275251fed35fc6c8b91d28779ae953a48f9619230bb793445591d21d54ffb294b126b951c97b2e52284928cbbc9ec2fd961cd4249879ae5575510e1a54228593433468327)
(k 0x11a5faa47d9032aa2bdff3f5488d0ca24dce24d1b552ab2769a54a5864c9f0e32f330fb64c9d0b296d3b190b217271fe36e96d35f9031f62551b971b7571ff0b11a505f72751c939639181e653aaa34aed39fa84858bf06993c0c9397f0b508a111b3f17efb16b0354881a4ca5d1d0b12621cf62951b2773846c9c65eaee7246fb17e2551b3f69ab4798d3a3a5e34e161f6813245064ef3299450d33395520a545788d15f55a0bce7e2bc205f64106388a1c1f711bc8c69512a50493c8df649cabbee36f3569271b6a111a4be36195b6af156285260e64fd16a146b4c133b7a7f59459272aa9597bed7eb9))
(k 0x66ae42831199ca4a089b166ad999332df1166b9c66947b1a562b46691154d1e66fb14236c4ab34d252ca0d8cad335732f28e2a59b032ca4bd6328ecdb894925b290a614c6296dc4949b3614994914994e044a4f7712c6d95995d053ae9436cab4818ad7398754a6ca985d107c1aeb368327))
(k 0xff2972d15a45ea296a8457b34668cd2c33394b9c948a1d055e38db2db19a252db5c856b0c79abd8a36c6d9715788d6cd4479b346744ea84c5bfab5c72f2c6145b1ae6de2b68e959419995197becb296f578a9276c5a587f30ca0abc55b65c7032da54e5a4b497db7b64588b19238d3a459ec66bfc7388166d0df22255d2a2236baf907fb8cb4338ab3dd3586524a8be4a487b0a771edd347cd055e204d314303102e70b2a36a244bedb327))))))⟩⟩,
⟨(b 130
(b 107
(b 161
(k 0x3549bc3470c548d8a3be89d26e5ee9e5565f319abb4af865177b3283150bb40cd6624a4a7cd51585ba4a790d26c67d5451ba69a456324b5152a705858a0d9c6c93774d7c74899bdd3e62f9)
(b 91
(k 0xed1962657e415363b412d32ef67843ca58e2161129968bbd470d14f4693a3b66221b2985834a3439a644c9ee32bb29e53c5259e5791898b3e322cc8aaee1626d3af925215c81d5431a6496a361643467cf48490b81c1486bb48a92d5f826a8d5e59ca5a2e9)
(b 81
(k 0x10d1c228df281051c36c61966e206ce20687312be58ece3a69e1339fa1b44828892afcba194fb18c2d3f272329e414f9b5905a9c2cb99678c9574de468596b2322ee362a65ba0d9c206369687cc66ab431a25885d8a503731d296c2c58973ab8af2c68723282246ef7c97786cdf3e5ac3e4ca688526366991dcc91cdced8e93a859936f918c2ebfab286233431e923171a6cb42edc341b58d10bba0c66a62473d0e1a0d0e36132ef216e92871b8190d10d44a0476b443e61a5262a6663723292092bb7a9497cc669f970a386867c35023bc3ad04bb19e64ddb1b1abb99cba79aba183cafecee9918598e951a244b8d547923599a5a2204578cf868695dbb6336f)
(k 0x591d6204a0ac5db1b19e5b8ed519630d17e48dda33c34d0632bb20a3b69a0d244a8da22fe16e92aa286ed40941112ef8c8ed21a5911e69688e11c2811de2c60a1639f2c664cb234d9df270c8c679de1629b74b441088f0ee9b7cc64cb6f12d768cf2c62c66eed86838bb5195d9291a2cf1a2ed7492342c919318c9cf85e7df214e871c3918bbaa95c479a454932e111e41646b11da74b472e26c76a3c439c25cece09b8dbe563230ed58b46de79))))
(b 99
(k 0x82dbc82a1aed29af91da51f3eb7c640d5e6486f61768f4ca56748a168c0c28dd23a447965da3a4f91a2ed1a248df265b7905384bf89d329f2cf07aa58a319e590cabb96bb68e48c91bac75c145db844796f5dbe433cb223d767cbb4f223c16697191d3232d664e46a3d3c988f9b9973a3d7c415d36f468a313acf29a5ce62c711963aec4d863598995d9462cced232bb47d045365228c5cd9f5f98cb46784c56643467aa7b74f57f26a190d0735fd5c8de71b)
(k 0x4ac8d17e2a70f30d3d2f29e928ef28e1a455293ac8abd5764348289b59b64ef7c91512ba893151a2b0f0af5194fa9ca47796f3134fbd839a7c9bd7e5615f4b136bb5bc98d3ea6f974a845991b518ed5b88dacdde535d24648cbe4cb8af478bf688f95ae168d236a691b1db41282bb8cbcd3231c85a6461d764a616ef105c3ba492859d05d2d150c0c8785d10bdfd4c54bbd1a2342dc68a9d1b4f3894f15f6f23617e99a38f4748bb176e9a7c3c338e90f557aed1e2ed7e8d408e912376eac46dbe062fc51929aa95563c34f918e3d451bb476b1c8cc86aa3d428e82ef94aec4688489987d3e621533dabc57c14a9ca454e9f0f858a314fdfca4b368ba542d3)))
(b 142
(b 107
(k 0xc72fa46e52ab25226d02bf17650e3646ece4665e1030d77bb477b84658e16382dd968b5f8ab283230e7197691514365bb429d5625ddb0d09b76ba459dda4baef56791e22cc48dd2bf948ef0bb40afdc226eb3404989676ae471b7686718e59aec2ce1a31cfb4bd77ab8ca349e8ab7087e4a4948f6a24ba4a27a2f632295d95174a84559252ab0d3a5464de6a31e2a25e68546e92cf1585a330f)
(k 0xab29c91919468434cf172632f79b1c4d8c753b845394612f8e9658626d76ed0e243c0c8af63a343a8b711687a9d1a711121c451a357e81a78c30cab3232c75885dbb4baaa468a3321176af8dfca494c569eef50b4c4090f2f74f548a7cf44db848cc54c713f2511570c34788f19eaec97ba5430b2ee456324545dbb4f231c456328d22a4d5da79cb88d93e5dc668e46c9192f51891d2e2ac779897136351365f485dac8dc8c2fab1196a93609f94d2d8e27d7e8d1762ed4e2ed7e4bd8ef31765063602390c654e232bb5f9154bd8f474c8a71d227c2ebf14e1157f972465396b22b4b32f235fa343b6823b6374721a0ce9b76966465aaf3548e905dd1e332f23e3c63250e1b3d17e16391b2d7674c8542fb))
(b 136
(b 119
(k 0xa9045468d12645faa69e7123613147c6c4cb457e811218d83db78c717e991020c6cf1b46c0c1967a1654e6ac43c8447c258eb1119908a7c8c2361abb779d208b5fc35a2a1)
(b 107
(b 161
(k 0x4c42fdf39124a29f4d988f9be8aad3d465fd551562c77f98d066b6717f9a8e94ae9b09342205555366b2f)
(b 91
(k 0x1192461dda27c89d13a1dd56bb37e5ef2f0d14df44c8e91270d678d18488ca4dde54a5c4255650459a3459bbc58ddf4313a65da3533b72b86d441ec7cd0d563be623bda325)
(b 211
(k 0x50c84e4ca18a196536811f23ee0659e36ab176283677c9df191024245d9559a96c4dbbcb225cd2d12e648f265dc59c8c10b4481448a1b448dc8c91b1cd23bc17eab25acd528d0b17c8ef1f3191f64dddeabbb82908fcca8297387679185915616d762ddf658a6da279)
(b 81
(k 0x46c68f0c779557d8ab9b941b3dac435f64269f6321220481acf77558ef14f86dada2206fbb1d0c908415a39f72e8659ec61334fc9c8cb5821c368261e462ac90daccec8e6e4148cb4454877249145d919a0dac4660763b390311b2aabb4f4a0a4721cfdac25f0d2ab19cfe1c26e8367a190346c207418dcc49791b40c8c8db447c8c75dc66e7ab0b37c84b408a0afc80acc5dc0c6aecf1b5589b176b36894327b6b2cf1b11b59d3e4619c3b86959aee3397)
(k 0x2dc5bc8c8489b3f892ab16659d6e1483fa6eab2c914cc859b58598d84515659a7b442ed1e2068f1491944ac4678b31760fcb5a3c529b2c89b44a045991b81891aee5e692ce4d69a332bf474a0c6e622648da6da246c1579922a5e46344fb25f7359e321629b2fa1966a425f2474a0c35deab1321fcef4db4453497d24b1d3d2e26cb1d9e832313626cb2137235d89b7cc672e79)))))
(b 147
(k 0x16b23648ed61765c9882a66d8ca6d7626aa7869438dbcc5d92353870abc5d87b57a3c8d892c65765715e2ef76811aaab4d91b237235fd1c82919177032c83e5569b6a879abc8c89781826ab3ba345394b14ee125ec7136cf8d9210a767c651b7c855a6dd24b425b193bb1c82898d04718d829abca0a3cf98ca6d762dc1fd762ddf29b1f2a786ac4968b123c7caad3613111a6c46e62bf14955233252a233c57aad3648d7f1b14652e6b0d79873196385569b13abf3c814cb447c3486a9c409431d74b559052071b91afd1aa923247c3bc65f24f45fc84126465551f968a0d55314dc143384bb3c339dec62bd3623446cbcef96c657647dd233c679fc6792f5dbbca313194be4688b1bbe63355361aa1)
(k 0x5348bb0c6797d9796423edef916643cb7da43cb466a535461668f4118e1e67113ab39e8c33462e5f4c397cb43a6be0cac3326104618e4ca3cd3f2ea3d2c52dde7c86910229156f328659e968d8d9231debf7485f884959d490be4052bf10c6c95963242bf5d8b3d7c91d0e36f335e46eee0c64652c8f9ab8dd9e8670c3bddca182523777b3eac5463620e5ed623ec3042e9b1a353252ca5b1c8db2e46ca8cae8ef911b8c8a359896dc58ebb2364272ee95885fb1c61e32ef3e450d7e98ba54303))))
(k 0xe916ed321233c87bac8b92d67bce36b11563cd620434f8436cbbd42fb129918bf7492d19ebf23ddec128e2c5a648433eba9f46ce981886bcc90870c35e674ac4435dea17d882ba4ef608f114279899233417889974c0c789213be1a1562a4436f8d89b2d2ab2bf232061dda2988b7a6e473d1570f74b0491955829478e9de4f8cf928cf8694b2473d74bed7f01)))),
⟨(b 124
(b 95
(k 0x16728e4b61e6ef5e51c7ca349bc3c27871432567b234276f0797cc9c979378793711b471f30f32e1569ba388d878a70e4848cb7ced12b8785714aaaf911ae9b79f467895b792325c78868dbdf25053eab099166877cb3e8e4b454d86ed18719137908b39182aaae4ef933d1a13eab13790847aae4e2df6725e46f93c8bbd0c27af996a3b471da27af996a57371eb2f59e1e591377c9434dede2fc9b927b38bbc9c68c8edef93c92f2877725a4add33759e1e71)
(b 87
(k 0x24248cb2f92464652a49d83389e4818bbc0c49cbb9b5763e557bf20648cbbc9d762537ce22eef924e0c4924660623c48cdeed55e5e1ad22bb00bc0e4e4665e23c0ba5e46ab2c95732f2712fc392f9384c52df30b4aa348e9be1076e2c721c39879382fcd6bb1c24a829558bb5f8295ee1ca08bb90a3b573e8971daa70de7c92f7087f4b80314e3e85d9e5f496da47cc847cd5d1abb1da27d9ebd21261e324251d819219baacb347)
(k 0x10f123b7cdd0b08d939370f22476b6fd1b277c87ccddbe653061772f3c870dbc709e45d8a77ca9487a766e26c408f986994136817c9e64e591da4be1e484465db2f2d214eedc1c8ca092f87d5cf22ac9093132e0c908acc8cb28d27ae109e9ae465a43c8a642f925a46a129e859cb65eb3c3e6e26e592aeb3242511e42092f2ca3616194412c64bcfa4249b4ad5c639194d98d2aaed978ab84833be4bfbb642223631217ccdc3e53a60e5f2d243094776e4bcd1d0474c251dab9668e91)))
(b 106
(b 91
(k 0x3d4678ed33ea67acc453d7723296466fa4c66a52df2204a7a7c1a29b7894b67b7c908cf8cbe4e9a38a518b52914bd37c928dfbbaae6e27c7894b7cd1e4679242969219ba3a84909bb89f6894732f4f13a7c92f4f9e6472709f40874c0c5e9514a8f981a3ca790fbb94fa3aae81988bb9557cbc6323c48184dd1c12d3d02bb19ef991a644f94724b377492d7c8408ab7cbc4a388da58f99bba44791f1029774a7e6209b47bc6323d4a7be646a90aace4ac95991d3de26780b1361251a3d4fa484f245252950994d94b8294790a05764de1a364a912b2732378d2c9bb3df251ca3cbc5968e51e5f5512f2a652a3cdc978a9a3d2dd30b)
(k 0x1032f0933713e27f5623617271277c8f124e9b409e46790f9b96f0559dd77273c92312f93e5e167d10206147e1d57989878c87906a8d8592312781919cba341e43d7889524e815d83d24e794fd1cc3c3cfa3e498ba4939e49b903128bb4aa34a7881bb8959b85d9d2c3abc3ce2990fa43d323b47cc34879a33caec9f4ab4c4d92776a1a42dbe1cc399472cf9f1487993cc428c2dd248cb3a350f123a3959878e92628d24226df34714e1ca79231f3bf468f9a3c9c4b5d23c63213e52d1ae99188d252e985dbcfa53c86cdd6f13760e625bc2de7322ba646791be12c9b95df22ad552ef2d74c3ce2a9))
(b 112
(b 91
(k 0x10b2c642ea22065f2177d252af9b8d142e5a24aed91cbc4a64a2eeaa40d47968f591847aecab9a45888f5dd1c4a5eb3742eb2216e99090d29e6b1bf5121725a5a34909472a32d1572974c249189f1d292d8cca10ee9a8a1acf21e27652156df21ee92ee8e4dca7d1c68a44329b4f22bc8f1d6ab4c947938e985a469b)
(b 119
(k 0x10914a6516987a5556e90c6ed)
(b 83
(k 0x19442c92235338728e414f285904a594f91923db90fc39233b47aa6226ed30f9b94b297ab11b8316787858992468e9199098396a34558154ea029b4243a6b2234c63c53684a4387a396432a6e4668e26cb71870914d9bcbe1f57)
(k 0x8d0929f26edf2467921a1e48592791a35764bdbe7d26229f834e855dbcfa0b73726f233c964559573c93724fbb147749478c84cc3c2d1a23474d5e1e24f031234f92346e5c67a324653e3d4c3cb5774725e04cc39045dd5eb251c3cfa26c81b3c16cda4b52e1b54e24648e0ae9578c30da1bd863b6472f0aa4940d768d19e4a556096ca556e94f867abc98aadbe33c23c529b2332d5dd1c468bd25aab2d8af232bba39092af2f61c3cb2990f25ae8e2ded113f4793959123929874c897ead2393a3498a4626f5924b23b396b939e46798788987968f14f867c845596367c8dd3472c92312346d1c1b59f37084aad1a48d9f2720a48d9e156e9b5a7c879877696f3c8ed93c9493c34cab1))))
(b 136
(b 91
(k 0x17d0d165d05234849183d682bb9e8ab21a5dd774148e5e2bc5daee4c66f631d35126f0da59fc9785561abb296b3ab865aac7ac8e6e2ed2121b2f939c4a592f06d5dddd320490e6f591aee6e48cb194191cf474c864e8d24248497c8d7664c92aac98c8c65858a3c47a05774719612347aee7a534aec8e5f272c85888f40aecf24643e55e73035cc5768f1963e40e811f2ab4ca6ca0894c354b476ae4668e4c51d9385d14e579ce6e26c3b9314dbe44d89bbbc9646cf15e1f2cb19653a881edf2cb3a4d14d868a86cb869eaa9)
(b 85
(k 0x1e49886538cf45068f210a261e1e2dcf22dd1a25f0f16e7924a8d338511f3470928d2c9472ae13731a79e4a190d09a35769924a3b8ab26ec3868879278684f5e24b0f12786a34922dc7cc3ccb9453aa926e2dc25ec39b997064bc165373726ea9878a5c74c3c668e91)
(b 100
(k 0x34c488f92c7411363d55323474b347097a44b26989b4bd1d0c392cdd530f21a48e6e304a9938c32443b9417a88f86aa4b216481ac4e28d24e49c9899793a8e595887a974490e26909b2cd1d22245a665)
(k 0xc3186910ce48cb77c92211a915d9dc5b8ab2e83fd1c58aa4e69285bbc478a3576f515229e30e6ea929a2a6832f8787311ebb3e4cf3c84912f2ca649ba44a946c34495164dc2358659589a653ccb0732cb0cb748994328bb0caab19640d5632c98aed7b4728233e6e1038caece9a3ac4908879f66ec12c8d114a651646aa041c64e50c32cdcdbd1cb78bbb59317ca8f272cac49188f204a3b4576344abd3cab9b56e913c86d30e939cc2088d93a3c36aac8102baee3223e4607abb40986242f95591d24387288c32832f879230f6c315eab46964478c311ebd2061e2ac47aec5393d5db0d1a714c8cf2df0f13a7919698a464c51e2c5562474761892c3d3a1e54768964918b13c84c66ec3879c5529b))))
(k 0x2346192f0f035bc586ab21a1fca5a6c47cbde2e113e549471aa971868d8c8c326e54a342c92554aae1eb327a2465065ef18c90f25ea9658ab2b2137196f92d25a1fed33d1032f1029b5dbc5c22ac96d34598ab57ca5d2a1))))),
(b 176
(b 156
(k 0x1fc97acc42aac59a4c59d5a2bdc29b10624e34d5246ab4db5d8c30feaf0baa15524fd1aab29dc456893dc4a1a343b94396aa55642cb6e65665d49793fb3c9c91e6536670db968db07639d1aad1f8b12cf2f1a2a924e8d3955625b45247755ece150d3749246157495054b2932d9792715f0b39d3621799728bb6d9a67b15212f96c2c4bcdb9cdb55e39466cbd2d2374b1cf23708b125b1fa18b892fb6d151f0cd0b3d8e5f39152325577585d542df2faaa3f2d2fa5049fd9d5259cb19d5bad567b233964ea3)
(k 0x2ec3357654d0c39c8faa50b271762a452d3aaf11a4e5625edb42de3227f1b5885bc655343384e76105fd0d522744fc1ecfe3bb49434d9551b60ed6f6d9cabc42d7e66af45b8e70f65bda6ea2a6732739d04669030f6cd578cd5d857d05ce32cabc9c3f8cd11ae7b8a22af54acc71879668cd5c8cb5d4cdce6da36c8db353f39e864f49ec25375045d6e355938bb07f57b35c2a30dba08db16261b8c52919589395c9ed7e2e43dac457b8c5cb6ec626eb1286a92e67e24eb920673aa55a93))
(b 156
(b 170
(k 0xdd1ba42f32618b157b3c618bf17e719edbb592460b7814986b538b11ec25e8f35cb546324479adbb492a64295356856abb531f94312b5325a24f230cac4c9a489fd549fdc493959999799fd744690b6790b6d96197cb4f62ba873249e8e7a190b96d844b693534792d52cb0cbca98b935b6c18d633d51aec28d522a493bec3d9637de659229cc92965a65aa91ba35b3c5a67ad3718b160473cbc284f65a562cf11b588c971a36a6ab1555594b1f7993d893cf5615051e2b46194ca0a0d465c71a19b3d4fc578af9edc4599ec1fe7a1fe7e8fb494b13f9394134f3f7daa49fb6ebad5)
(b 167
(k 0x5deb4a1da4b4977a1d2c559775cd7c8590f2bc87aeeaa58467d26bf2f0b9b38b95a6ab2727e4febe43c6ee24c4da4a1d2cc4ad35f998bada4516d355938d11635f15abd18a2bad527ebada459d9b8958c9e473d)
(b 173
(k 0x584498c950c2cafaf497a16e114652d76326ee394a4d2d5e5865efb2d2aa947a4c9c6a9491b769b68b0b3c4daa4a4a8ca4840d2d5652cbad9d36c913652d925d42ba6d52d57d92d2eaab193492ce52563692d22d22c536a9bab564f412ce1035f2de66c9c558a91728db38ab68bed923132f0cda096f5488d5c94915769a3becb787126ed25d4c5b269327589992f46882bcf2b94696d58becb688f28d63276acf4af93d15f677d88d17adb07ea96a97716236d721664b54d9c56d7e152d5b38b9afc2c588bf54a7b2715a57ece554aad9dab2fc58a30cdb28afbb8a331767978d5292bb2eea354bec6d8a3bba5f5f386c339)
(k 0x1391720c556d4c4e5525257745aa9395265b2f055b26aa2cc4d8696a88d55aa6ce292a91676ad165e193679e9690f7791536767d044fdf64e6be4f45a67ae325e1a6ab4fe8a30e7b551361ed9a2c70a9fd064e152cd27ab12de5be8e38cc9945b4d1e7a6d9cafb145548a96d8bb28a7b69cfc5beaa27eb14ad9e2adca316b19ec9c718e5aacbe5b0f))))
(b 116
(k 0x1592b26b17a24c1a0cd669b17a335c62f5b67b24e17a7b6698aab17666e468c92f858a9cb4a317b116687725ac3718a92163ed52c30a53daf5b647c4aaf4ab2b58b49)
(b 124
(b 184
(k 0x81cb450ebe43e5b3d246a3866d0e4f092564fe3f591ce2957623d52db13a2758a56451c257228db649c9ba355243c49e139b21e40e4f2d2335927edb2ae4c819591b32f1734b7d8dba195f1f6754eae6ce67545cbedb72f888e11c7438f90928697d4d0393a04738bd1f62f48f9b1522e446aa5f6db979031522fc54d065efb297438c8bd14b5490371d0e3e2a41535b7de6c335522a57adb9185cccc668cdcb8aac0d8a215cf9b26f4393d9ca392dc49117085fb9c969ce554d11aa8d54c8c6ab3652e33117d87dc66864bc73b5484d4ca1c0c3ccde4ead)
(k 0x11f0b3c657e49d0c5495d08b5cc8e22088b5572a925ac98cbec888df4d826e7142c0c88bed52355b6bd28e2e65e4b4b3152bd1374fd52b97d854bed9a26c8fb55b70f2d253c2879d54b54459461edb2c0de49e8c9a1da6121ec2a7178907b64de65b2717a2edc242e4e62d61918c9244b92a664b3461b8cc51439bb6e1e49ca58ab54b34c52a62b4a96ab9c4be4ee31436a946db8f9771417d9cc6693d54e6c5c9415488b5eb6c7d8a96d95a37d7a2b4aeaa43da9454a150f08d54a4cbd6198a2a41fb6c6d8c31671a636ab772978b5dcbc738db50e5f1f8893311a5ec8c9f8bd152fbaa8a3bee5b592b259e463ee874b17248d2d618855db6e3349))
(b 188
(k 0x32c5ca4cb3857afc55d5ee7d78a959e047395b450af73947859479fce49f89d718af73a1f2b0a3d68ad5b8db5e85c8baaf08d5696766aa454b6df624c5a7121378954bee23232169f8e51629b1cedb1728b11e32d36173a75699d2fb619faa5f63ecc49610b388ab5f65556787885166ad33686a90ad7db7cc4985888cda7999aa8669b456ee686af9785bae457b9c4db244d8b75688f66aa456af647192863342b55eb92661628366aa5f650d5719a33686a98185a6ea652a5c633466bec91b6e160b70cadb57ae4ba8598bdf664e1ea99fc7c4189eb36d21376933a3369e32ed2e7848e72ab9b1ce39d3642d5246d9ccdcbd09169316e784d0e7327)
(k 0x5687c5d8fc2e5f6671598c8db91a3c39eb215baf97c44618939c57648c47afd5240c30e13271531f1532315edb49dc4aa897d56662fca1b6c85d2e3e2a45c88d5888d27e23d9afb549cc528469155e3ed52db91d84328b93b8b14d927569231cf2724e48dce51d9bb12e92f19a2bdf7230cd7dc7c4d9536695b2719b0f3991fa18cd0831f6da8c5d9a151854c8c8f88d91ec4ba2745ca3457a6cb724656e3e9397157a1ea939881d2e86b3))))))⟩⟩⟩,
⟨⟨(b 130
(b 172
(k 0x146bb17266c245c90b1969fb1da6668b924e49cf6cd5d82fea35cbf445843b08aac2e728ab1c4fda624ead4fe16bb50ca44a58e5945cc249bbf53d7d93d8193f31c93b54ab286fd71ad49389fb55f6424348ab93aed9a2adc62bc5699a49ca1cfe36bb5cbcc7188d12ad313784bec28e3646d7acd5dbe4888ab818f315b039389d30e56cfcaabec1a6be938af30f27649230aacbd8f5110363d1c91ca55b0b5084a90b93a845191231d5a1666522a205768d4acfda62aca5acc1ed3a5583888d50c2c2ad430359a94448c75792f7eb247e90bb088d8aab44f93f40d3a7e90355ad5c61ecad1264567e4453abd13a48c9d49aecfd1c649457d163624cbb81aad9acf)
(k 0x172b524eab25f170ab508c996c2c418a181c24888ab8d8a945c998fb70c24928b51f2cd84d04818a927eb57191b212ab66ca64ed50c993856c9cd31275eb3636818bd142d327f5715ae31a632454d4b5548d432785b3c509572da5b75f3f858b6cfd2319b11678e13342e56afb2830999bf4468811722c6c748cdc2358e13ab311ec7a6856b85fb4f0612ef435a854cde8218446a44b9af9ff3f718cf2862759f1b668a12062874b1674950ca4448b52cdc62ed725099af927e2ec94b1d421f45da86062b4274eec7718ad69b845190b818a511aad1421c51ab571881246a16994913e9d66b3e4f15))
(b 178
(b 152
(k 0x48c745390b2f24dcaacbea31d51857c444df331d599332161b63b5163b149b89b0c5a8a8c3dacc52a67470b658e87378e8bcb6e22f324242cbcc754613b85a849b8b597c75660df0b217914758f2915a51c46a8f3308d598629b54e31c46a9d5f2f0a7b196f1ef162be87378e8af26ea7888d30a5a5abc92b1c8891f97d4463ca616cf)
(k 0x94d4c3dabc9387f949f29d1f24be52b91e61474da894f1ff1b7c97994b0c42c85c7d8a5341f1bc47b863a2dc5cc244f8b39fa1627d72a330e52c7093e291115ec34fca8c2d3628485e04698b0acede9515b7fd2cf640c5ab0caf892abea30b6391b2376912649c49e2e7518e49cbf0a50eb6c322e8dd348f856bfe373f1422dea14a86d34d4e5a4b7a7e2869eff63853d2b6b13f56d8c254a7a85fe52dee4f0b9489b236a71477facc16dfeaf0ee3e54dae94fa58a3c0cafd364e9d15e29c49b353a0af9051aa76289b11aaf1b62258aa75a91129e53e5e8d56b0e3acf))
(b 172
(b 152
(k 0x2848e8cb18aaf6dc5c8a836a3462ccc8ebcc8bca5226748eb3c8e9174fb15b73715e8f9552825e4a0d56a215755b6bce2f3f2a22aeaa554ad9feda4cd9658c1feaacfaecbc48a825565e2bf370afde52b3f2968b95f9b8a594baaabe5f516793f2f2c717d4fa86530b)
(b 116
(k 0x2bf2f0afa8895c5c6c9292bc9951b199d28697030afd45427f8db17e1ed5ecd8d93d0f74781da4408c9668cd7f95552cff819151438aa847f9518da046cc0ca187b57b36d2ab15a4445a9c6be13a50d6b1b6d8a745d2711d56eaa4f5fea1c6d9a1b55b30b1b978af2b69d156c511d9d8dba395ba5ad493ab606c330e2d5b69b95124f47a084f8c7aaa54a1c9c57865a1b363657c4192b9398f790ab57d56062bc49e8649d1a9d27a49cae31d1aab8a8ab2669d2a293ab446a942fe2aa131dff3f2fa2977940857da6da2fb5510357c958e255a631c7b12aab0f6bf17e4f8bf292af3d87714e9f5588d0f67718ba9a7d8f7d292595166387755db49f8aba0863d56971f26f11a892713f508b593a2c2055e40e4e45d42ab9e911222324ffb6a849bb4caab1c9e851d4d63aa93d7fc9e530b)
(k 0x11119a25f115c956f92663352f7cb0c4992924f695c8b50ada1a349489d5fbfe7e4dc57d8b3d4a6162839d1692970ba88af9fbfcb495f9e893b2e53551372df27be933c293d27aaf09dbee6c3ed4c99c7e7f4355c544e8a31522a55ecb5590b2a4334a19c4fe49d5e9d5f8af081cf55e4fe4e9d42d6a36c54aac9f91f42a3a57ad586d523649ca1c555627c4e9558faac4beaab5948af2075b206ab175a3897d1cee23e9d364236d2afa8ae4bea124be3e546530b6293f1559fc6c9bc25e6c7)))
(b 164
(k 0x14d11a9d166810c75788d6caac5597222dab19b4b17223e2855e775595eaa204d21035f1034f46b145596a65c549635cdbc4eb149fad42d59e26c6488f4ddd49f88f66da49f93f5ace55657aa830cfc28616cf3481539766aac508a15acfe8650c556166766f5f0fa316c74f29e54eaa5ae6ea1cfd1af911619aab4e97217f558594b9f87516755d945bd562758b532aa55482cfa6ca46688daf95f0c228450b26860a120536c946da5564dca5d0e9a156a15cccc5094d1422ad6b6929a3e557753b94d16b0b23c40d923baaea253ca15689491e28546ab5f85698428dbc5198ea10b5cdcc250ad67ee1)
(k 0x1729f1968b2ea556a31f13f0930c8fcfc5aa3e216bf29eb58491f2370327317051b856b0b1c22756b09a0840a9442d562354a4259a9d2062dd56a6a7ea90e654b0c59e5edb8a5b494ba7ad652d527e2934d7f93d25f5529ac308d7fcfc3f8cd5593f18b4b7f83eab687698d8669426193d40d362e2ac52cfc545562857e287362fd4b552ea316762de7eff2c73785b3c6a894bfd6623f03206ad3359e334628a159ab440dc262d44f318a295c27c9aa5c42a3797facc8babc315fead67a0462a3e9a33c81c7c56b64f919e9c8b32de19b8b8db3eea28c3362e50b3ea34d252535f26c8b514d7fd8c8ddd41dd5f510f21ed5ecd67da5562be8d1aa315662d59e9b0ff59881da59ead16955aba3fd66cd61884a843b8ffa8acd731d))))),
⟨(b 144
(b 111
(k 0x4bc2233326656632bf5d851cbc9ac0d5ec71468c8852262165ebd43d3e4655ecf1462bd7e10b51948a891dadcc4adcd6062fc243554c86548abcaa8af90a165e24c5792f146af5fa1626c3)
(b 91
(k 0xfd0bb11ebf9f91910a892322fca894396c65332f15e1b57e5bd124b5533f678a315e32498aeeb251a658f77)
(k 0x35454e36af1760ff5f14aa359bac968819093f15e8f26b1b153196a9ba1470f61be45c87913398a6436ae6b28488f57885282506367cabc9f9438c8479b572bb6a828e671b0a38d92d2832547cfc4cd5e13f5eccc494db0f51ae5d64fc59893cb84995f2f998491662ee277787a6487857a4c36c3e5eb925ea923a4a47ccc49ec855e2bcaee5e5e54454abe66474898bbaacc429c975187c6d86bf23228c8cac6262b699c4c4ce7e53c28eb33389ddd120a78cc4cbb913818af226790d646627979795f2ef979f9948989fc4eef0f37e196ee54e7e2cf19212c397ccd3213361c250325b3f549412534b1fb2d15e29e5a18f0309953c94adcb4b3690bf12b5b988dd9e898d663260e5b1315219451c3d4a65d0f4cacc4c8995f8af2633f39853da44cc4e326e94610ea52529923a9561cce36cf)))
(b 134
(b 116
(k 0x52482b5480ca492c349f9051417dd6d324144cc84998b13c93273b3901266b12664ccaebd8dc8c9f89f23a29cb3bb9949792fbbc3d3256d0f0757dccd524a4a8c342ca145ce530108586c3ca1c7636c310a484a9a2490aa5f648ca2d6c30947335e8b7252909ec86a8d430b)
(b 156
(k 0x2e49f90b90aec509014bacc7d899a94c9a3c59bf490b0e364d49ac8ca2ca521858c3242bb202b32962067e50616bfbc9ec254afc967e5042fd5e578d84cc6c5ccfd6f1e85d1721ed527515e95998fd0d2b90b9afaec5cafcf3670f67c86b23a45090c6e1a7b1462cf232831b2b8fb14648e831b26b0b3da6d7e24c9f91b99c3491ce43f63745246286162fe5e56c3dcce37215d8971f623d52bb27e48e36af1463e55eb96ad54548651e572152266a392e5d679f86d65c5124679092a3d69a7c3cb3cce36b1)
(k 0x1770fd59c2c97896c6ca14757620d13083c1cbc5465a4bc6dfa29c7e8a35ca0daa5acd513f96a72494c5cb5fa3f6528327ea159c3c998b99185ccf6b6266a185885acc1ef2a28d6628c51c2d262a543330a3aa93f979558dc3e1a2a438ae499c363abf23646d7a55497cb61e42d424a441d8446e1e60646a32ce619351f767918fb5cc85764a49193f2cf252cf2347ce443d5211f1b51c35aaf9)))
(b 146
(b 120
(k 0x12527243c6ea5c9cabcb36921641485d4485ce57e3ec41a8e1a2a4869cccf15e26df7418c8a96eccc2b93f408a317eaf5c85faf488abe16544a0b3e33450f220d6e2157e3ecef4b839add922a54628c58906555473908151b745891baac1576514a2a334113f3190b032a93990b28250632734b844c0d0b32919232fb247033cce55e8f)
(k 0xdf30c9497e17f3151c14518bf828c526b03266fb90aec137356291f123bbbec88c3d864c491bed9227d7a1e43ca149792f350bbc8cf2fb2664bd8a12c91a1c40a9cbea7cf2bd2c24cd0e8896964c3d76dd1455f90b2a31b266314b7564d651576a73121dcf629d771925a1ed76bf25a4b4a0c666614e57b496948e8a9b98887177690a97dccdba29b11217312332d266286232f2165dd432314587c6e1a2bcb38a991bec5486524699b391948ca8cc58b2f18a254afa168659c6ea6d7a56c1e56296cc459ebf2357c6e42cf))
(k 0x12f23f1b0f29f83daf44c9193cabc3cac637052362648d9d55e1957646c2b9d48554afca0931b39431438c86599ddc998c73cd9c919514c93150911247454850ac5979312bf679f8a309228c91a7cf2bd02ec64f2b110a4a4ca2b70114b32d0e3228d8625b7b15f1d98a64ad9313293361a5636cf)))),
(b 146
(b 102
(k 0xbd266fb13125f23d293f4c682731430b2329f8585464a49fbae62731472d8691b1421e52246e7e46e627309620d5f19073b48b157a3e42bb266466723ee1a4a5061370d51891c1c7dc668250e2ad5)
(b 147
(k 0x42c5488da644a65a7b5787b1392d8693589d27e57e47213dabd47051334b87b20abf5492928242e5228e37332531957b5451923237333cb74519199c887cb4a4c65ba4646ac6cc491b147334eca61a3cc8d87b0f6992669fc49e427c98a6636eb0f62850a2fd32af21227c1ccf2eb8d87b81a7642bb)
(k 0x11957ccc98a332f14228f1757cfc5da0c9ab74a190926305999238b8bb2e450a6448cabcc5770908526299a497f05978dd26b238190d13abb12982abe7ea31aa20c7b8bd86cc439c85762ec20cf620def2157887c641ce42a1933266f72e28387aec414b4aec8abde6640c8cafc18c6a7990abd320d55d9e43566a7712d5d88695396aeef61064b496cc4f2bb0ebaab5666bd10d968b92bf3199c3cc49aa555ee4ce5a4a45c8bf98bde42af51c6c50885bac3dc154628dee1ac0b71bb4a6c5dd42479211528f4193f51bdd5e192bd123828f64c892c151eaf10b5ea8daa1bdba4c4286624667e4fe1e990a19a86d87aa4999212166a20c98891adc855e1bc518853891e795e8dd21b3187c6c86c2d7707)))
(b 141
(k 0x13f999197babca389ae3c27f419ad1e262633542461cf71997a06bb10240c89cc4b3c8c97cfd764256226497a85ba2ed7227ef72e55ea317224743247352433f5d83992157cd45c92f908bb9fd0daa133356eadc868b9266a9091a092f54a145c82db76662473186cd427f2197913bb89f9356ea66ae37552a143d77111aa48491a6c91895119549d666d55787921e5dc9f87d98d1e262335799a64a19219186ec345bc37d9eb31999aa48991950666111339bceab95dbec4c84be6309589150f244d2eb96f88f085919e47d87dc4cf2a12424ce6216c98cd436c251e1bc8ba6679098d66272f6e96521e37caacc65f592b303456329928e226f7266fb3e8993aae5761cc4ad5c1a923509e44d51e51e7e5ae468922a466624cc9fb7c3daece6414bb47a644c8759f9337dae55ec7)
(b 144
(k 0x7e9410f6a38d87b54932bb28e226eb8dabc26463d648893f90d1c7ec55764bc2eecb4727f155789929e4665e2ee7f772624d58e88d1e1e41c2833f88a0ebb94a8499a1e27ea19088588941143198397d3122aa35a392f5896550c6436ae58e2048ca84989fd9244c1ed771b41dd61ec8a899c54f6262932e642990ca5c913988995db1d5e4841b5331b14250dd620d5f3f21e4364243c499f576204ff57ae546bf)
(b 134
(k 0x5048692313b479085ec861642e0ebb1464c56e5085ba8c8593da3aec988935d8bc9475dcb5469712d51898a8d5e2aa1b44ed1ee32d0bcd1e5b315da0dfa4a49ca5dab0f24628ea17d881126b951849893a3a053243c8d92120e4120e66a386afcab921839332671b07b24a8f57c1c94bf536084452367b32c4897e50906af2c54648c47ccc28e360ea247213dc6d5e3ec51c6d722668f589e490a0dab05)
(k 0x28413f96a8e1efd1024fe5226e0abf25242c52a5d7ec70a19494d07350ca50640c3da8c81947410c64ccf7294d882c842b8f698d344e83dc152e112a54183da1d7e2667950ca58e4a489c64a08a34fc3c82c6dfa15c752531b20a464ea41636970f6bf6aabc5062237499d05aa4e5312672910d1fb119693f282a39884fd330d4ce528387953243590de8594199d1ca0c8c9888306fa0b765a15254e8f2d51c3ca593f5491926723a389dab89fde451c933385ca54214790a14a38a39e642a121e2b25515f218ca644b8a3878793aae57ebb)))))⟩⟩,
⟨(b 147
(k 0x494989f2b7d3c5c85dcb5f33f09d518552b2504eabb1195d96561be5ba43c3ebcc4ebbc878a0c670e3e6cea96a8f3186c79244e85527436486be3af213cd5c4ed9c619197caa59f3319e5ac47e0ca15492da586aaa4a0b3e670b0ca9095b17f7b9884a54e999985fb3daa20c4eaec5484b592795d899a7586dd2962ee6a59c23d769d99b5456d32136bf0f2a7bd945908d515fc6c454599b3df31b)
(b 167
(b 146
(k 0x98d5c16e650f2a3ab8ef7bd6c3592167b1456d4e2ec53a7496b0c628d3b0eb731bd861121ada8c51b2e96262bb146c313acb13ad526252d46cf9996c5b8cf5f8a52b2a916e95288c3262bb19eb7328a8f6c2fc4caee87ab1ab989ab4edec54835a65774b3c951186952a2388cf0e6bf4adeca8d2d8a8528aaa945968adcc6d25f53526a28abb27aa398d6c516be57ea32f1622c5062c54f3fbd94364c53716a72ab1917ec99558c9775c8fe670f2ba55cda2053615d761e497dec1728f51ccdaa4441f6baa3325ba0faa313e4d88151d5c27e325b8812ab8151ccd9ebd)
(k 0xa32b62c6a2262992c5262a2a78e8c313358a7cbf638570f20fe4a956669f5eb3c618838792121ec713daf93187b0d7e25ac7133c98a70aac7ccb24d50c799c459ef717a3557623c58c75062ec2cd2656d0a4744d6b67b07149cc547051be5d9955185d8e8c95eccd7e214bd17f0517a1e50a1e53251d44a187d5194b2cf4317f514298d8e8575ed6c889311aaa34997b336795126a57ea293131d5af4adc749892f828bed6d2123b2fa8a6a4d6537b26a1357bd45268ed2ccb82ba74c6a5526255695eccd8a4c4aed1453cd4be8d0f06ba94a6b4f1812635dafcbc64d762a566555464c498da5551625ee632d4199325aa367cfcc58d528683518b95bcce1eeb))
(b 159
(k 0x4fc91923509575ec4450899cd57a52cb3d06a24fc949317ccd56e28c9fb3c5eb14999519fa86225edfaeb)
(b 187
(k 0xb72f47ca44518bb368fd48a8418ea32466648c4cd435f14291ab8f31e6a13fc5b851bbd8f330b767c3eee8917e4bc99b1d9e4ce1e2ba6ac8cdf18ec316e5345b6bb236393187b3de64bc262bf484b767a850f7c95b1dba1a2ef309233c7ca8e5e28c51d5e46a116630f935bc3dd6991628290f3bc24e42eb5f88318e731be7f12663aec3e92d87a8de62edf2b928645d7e16ecf0b7929faeb509551aa30cfd75ade1ea9)
(k 0x27d3518629c8eb0d9f112672118a5c8b910aa314b61a66b6414bed2e6259e4641450a64b79a94b0bb338892918b0f7ebacb393129630ef656ca90ae256ba15e96c54285caf6cea31ba3166248eae2fec518797a59239994b0bfabc76b6999085f58aa32978f2f64929655c61cccb62677d348bb28652d02cf50a64a596fcb91d2e6815f6ae852f655d0a2eca0b3d7b6788be4475f25342e576f91f2a124628d322f572bf252618b911f315d96f2b64d1877b4cca8d2d46c5758c5638479e43cc14bf6a899d045e951246bd3cd5c286ee2846ae8a1956777a58cbd7eae2fc50a8e66991261cc5b9b5424453a1ac35a8443aed0a1347eded335eb159eef))))),
⟨(b 112
(b 167
(k 0x93c54b70dd26b31454b7235eb5917637cb3c9c4d8995faec5fbac5fabc5364ea398849cd44ccc449d942cafe1a5245ee67430973caf4a1b7e2ae517e37e2a27c8689d5fb957657846afdd72126e11ac32b251dd625d878b2c84ec557af7)
(k 0x16445cea9909222cb28d316890923062a7926a2340c65f4eafc9a9e5e257e2b5d0b1a3a4e57c58c9ce26dd2712790a7c9a88b0e69da3aee594c94332737608b1cdc4c6ef4b49df7252ce14c3cefe6e4d460d0c60c8c6ed1c988fb9b9391f73191ddca39319b8f5929679a91528e9990d8cb209231382aca4a993062e2c4c698f90a649a95faed9caea2afb93aecb189b93b462bebd45c1a965a5b97270c32ca4f774c9372ef4b49df6164268e59bd8c9bc5d830d22a3966a5656728e566923766b8b099a38c3a4ddcb259445a65675e91552c91d9c8aa9626ecf3593ccc98957a199799a8e0c430a24909e41e53e4253a49b384d9e4ab9d582286510939891590d9ce2df))
(b 124
(k 0x5440e317b395c504e33d0c22fc9247cdf38c840e30f9e88a4f48e934931439ec3d0209a8117e7d5e862cf444884aaa064f1b0233d8a36f83124f0f2f4269173ba0249b3893d951f29621e86df12787b47413891f13d16738936830f0bb2871f90a7a7b9dc8f86f459861f437a0546bd8dbd45e89b629762ec51ef75917a91a086713361a74989239a8c399a2cbb29613e1dd7ef799c7c5ed062258c2fd16c522b0d08b78aec4f8bd48d04a0c7e4262c9985526a0409a713bc9c4d871618a3378c32b27f0e28b5faf636991354d8799084dec68d0b24d5022fc9aa7e4f795d92713598ab28d24f3d2d62eeb249e2b218684dd232122a5dbd49e88148a5c3c8914f54b3f8bb964ba9115d99d1a1e433a45369fa087125b590fe195462f4a1c9ce33d2d60f27b8a941519275dc8636fb)
(k 0x6fafc8b93565b04b499627cacb0d371116eeb11a4dd3322f356090d7db54306422bc37a2c8d8a13f83349d1657aae2a46493d9450d053517f0d2361f721b191993c55762dca6cf48d90f86acc938fb8eaec8788b27aa35e89f57bdd8629b3d26a8fc745d9378fbdc6596dac88d8fc84599164657623c9e8df37934bd51d05aaf507b7a826d5e818d8771be2c64ef526a136af40b045786f29937182493b91926ea1282af7a84e94357b0457a657f215d9211271b26227cee45d42c123622e4d27a655b89b21ec107d5ec6d7ea3869590ef430bb4c94360a845198b146818dc3c5f84fafd46bd16e1d532246bb6095522b4313dcfecca0ddcbd8dabdee176772ce0cc5191b229968628c4cabdee1773523645582af46cf47a8bb908938d9bc5d8c13331b8ac65aae5))),
(b 140
(k 0x16312226cc78afb3d8d8b111112536f2536362bbc5563259ca18af33eab19778cf18630d9f890b3c8d9f29197491234b955578af48b1cd588ccc9692d2333388c3c8893326675578c76f8b32dd220f71123e4545cca61e8cadcbb8953cd11998b9878877fb1d2e222eb16ecb12234aee4c90fa3b1d422cc6aabc8526721232ef1fe4647fa9e52465aab71622543ad1e666f9fec767cfc8881a8b727b11b1b16470315e37c55666af638aab1c5b83dcb5866e9291873363c3c5153f2ce2beab3363c652e2044aaf4b12228527e14e9b618a75989b2b6356671914a9557a644a895163191d8953d8736aadc1e6864b68e4a41ed872dbd92928e959f91117a792aa9599b1d9e37461a6d2928ec722233d364458e94d5c75899aa92316e9b15e21d3ac788ccd8b1b)
(b 134
(k 0x1df331631b236c3172172f39f9330a191a433f2c648e66fb1631b82acc9193318b1d23a4ce53110a791a6721a39312672126729266485330d9f8a71369f08ed1ceb337d92114e4860a9b13f9089991c34999415a54e30d694aca4889934ac7636cf14e4c899908757d854bede626486add9ed5)
(k 0x1e4aba6499c8c466829294135664d8b6f24a14f1162d8e464144c45fd66329b2421625782b1c50623292220c798dfc4c8a1bfc44eb1d99d1c31e324c6870312a48c2c6ef3344894cce8f3f0c32b69d2b6959089d2b699948c7252972bc15d8aa718a8114390832a9ca3a5652c3bd8bf2c67e5344dc648298e8ed84276b6456334523b111a54cca6671b11d1673c85533bee664cd9211d88d1c2dbec63b25ba48c77d0c99862c3d2312e48ca733888a73752390861cccb789999c8ddf472622a64631c538c3ab91d0758eb1e8e991862dcbea999bec1f65056e27d8f4718f77448b70b64364661a9c9521e1ce6627c82cce46c74ccfd9ef3)))⟩⟩⟩⟩

private theorem closedAll :
    ClosedState 279 (0x80060000200020000000000000000000000000000, 0x40000000000000000000000000000000028ca188480000000000000000000000000000) ∧
    ClosedState 279 (0x60000200020000000000000000000000000000, 0x40000000000000000000000000000800028ca188480080000000000000000000000000) ∧
    ClosedState 279 (0x64000200400000000000000000000000000000, 0x4000000000000000000000000000000003cfb100000000000000000000000000000000) ∧
    ClosedState 279 (0x60020200400000000000000000000000000000, 0x4000000000000000000000000000000003cdb100000000000000000000000000000000) ∧
    ClosedState 279 (0x60000208080000000000000000000000000000, 0x40000000000000000000000000000000028ca182400000000000000000000000000000) ∧
    ClosedState 279 (0x260000a00000080000000000000000000000000, 0x40000000000000000000000000000000028ca108420004000000000000000000000000) :=
⟨(b 103
(b 136
(b 167
worker0.2.1.2.1
(b 147
worker2.2.2.2.2
worker1.1.1.1))
(b 141
worker3.2.2.2.1
(b 166
worker2.2.2.2.1
worker2.1.1.2.1)))
(b 124
worker3.1.1.1
(b 130
worker2.1.2.1
(b 112
worker2.1.1.1
(b 136
(b 91
worker1.2.1.2.2
(b 85
worker1.2.2.1
(b 79
worker0.2.2.1.2
worker1.1.1.2.1)))
worker0.1.2.2.2))))),
(b 157
(b 147
worker3.1.2.2.1
(b 155
worker1.1.2.2.2
(b 119
worker0.2.2.2.2
(b 159
worker0.2.1.2.2
(b 167
worker2.2.1.1
worker1.1.2.2.1)))))
(b 181
worker2.1.1.2.2
(b 175
(b 85
worker2.2.1.2.1
(b 73
worker3.1.2.1
(b 91
worker0.1.1.1
worker0.1.2.2.1)))
worker1.2.2.2.2))),
(b 160
(b 175
worker1.1.1.2.2
(b 127
worker1.2.1.2.1
worker0.1.1.2.1))
(b 172
(b 124
worker2.2.1.2.2
worker3.1.1.2.1)
(b 157
worker3.1.2.2.2
(b 166
worker0.2.1.1
worker0.1.2.1)))),
(b 160
(b 175
worker2.1.2.2.1
worker1.1.2.1)
(b 157
worker0.2.2.1.1
(b 154
worker1.2.1.1
(b 166
(b 116
worker2.2.2.1
worker3.1.1.2.2)
worker3.2.1.1)))),
(b 142
worker1.2.2.2.1
(b 130
worker3.2.1.2.2
(b 157
worker3.2.1.2.1
(b 163
worker2.1.2.2.2
(b 154
worker3.2.2.2.2
(b 160
worker3.2.2.1
worker0.1.1.2.2)))))),
worker0.2.2.2.1⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2.result
