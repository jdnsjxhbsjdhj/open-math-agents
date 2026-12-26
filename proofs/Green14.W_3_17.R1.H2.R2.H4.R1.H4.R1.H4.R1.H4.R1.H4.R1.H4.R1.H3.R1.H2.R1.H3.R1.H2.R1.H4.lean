import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4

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

private def cellTable : Nat := 0x2110681c0a00ff7f3f5f8fb7d3e1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab156a853a994aa451a8942a04fa793a9c4da653093492411a8943211067e3e9ecf4793c1dcec753a1cce471381bcdc6c351a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d06430170b054240d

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
private theorem worker0 : ((((ClosedState 279 (0x80020000300010000000000000000000000000000, 0x40000000000000000000000000000124d2dda010480000000000000000000000000000) ∧
ClosedState 279 (0x80021000300080000000000000000000000000000, 0x40000000000000000000000000000124d2dda010000000000000000000000000000000)) ∧
(ClosedState 279 (0x2020000300400000000000000000000000000000, 0x40000000000000000000000000000104d2dda010080400000000000000000000000000) ∧
ClosedState 279 (0x80020000300080000000000000000000000000000, 0x40000000000000000000000000000124d3dda010000000000000000000000000000000))) ∧
((ClosedState 279 (0x400024000300080000000000000000000000000000, 0x40000000000000000000000000000924d2dfe010010000000000000000000000000000) ∧
ClosedState 279 (0x10020000300400080000000000000000000000000, 0x40000000000000000000000000000024dadda012080000000000000000000000000000)) ∧
(ClosedState 279 (0x10000000a4000300000400000000000000000000000000, 0x4000000000000000000000000000000453dfa010400010000000000000000000000000) ∧
ClosedState 279 (0x80020000300000000000000000000000000000000, 0x40000000000000000000000000000124d2dda010490000000000000000000000000000)))) ∧
(((ClosedState 279 (0x10020001302000000000000000000000000000000, 0x40000000000000000000000000000024d6dde010080000000000000000000000000000) ∧
ClosedState 279 (0x1000002024000300080000000000000000000000000000, 0x40000000000000000000000000100004d2dda010000000000000000000000000000000)) ∧
(ClosedState 279 (0x90020000300000000000000000000000000000000, 0x40000000000000000000000000000024d2dda012480000000000000000000000000000) ∧
ClosedState 279 (0x80010020000300400000000000000000000000000000, 0x40000000000000000000000000000824d2dda012080080000000000000000000000000))) ∧
((ClosedState 279 (0x400020000300080000000000000000000000000000, 0x40000000000000000000000000000924d6dfe010010000000000000000000000000000) ∧
ClosedState 279 (0x10020000302000000000000000000000000000000, 0x40000000000000000000000000000024d6ddf010080000000000000000000000000000)) ∧
(ClosedState 279 (0x400020004300090000000000000000000000000000, 0x40000000000000000000000000000924d2dfa010000000000000000000000000000000) ∧
ClosedState 279 (0x12020000300400000000000000000000000000000, 0x40000000000000000000000000000004d2dda010080400000000000000000000000000))))) :=
⟨⟨⟨⟨(b 162
(b 134
(b 155
(b 111
(k 0xa351cfd2148fa5644a0297a3a7fa367909ebf54d4291251a0e60c44538a6c54db3da0e16f60cac649b6a1c54ce5181eedf09455274bd1d495012fdfa9d)
(b 91
(k 0x1129d46cd133d071fcc1029a357e3fa232b0c14ec9d2c8d217c9d448f2fd)
(k 0x8a96627c8728cbf2ccab7e83dbf48d28cab22ab36da7420ab32345395a4a88a2a648fe558a6a4b23405a23480e68942c8c8b1a43f9e45057eff05f8e473a1a75b61572351d111fc693fc8b275faa1)))
(b 125
(b 111
(k 0x2568b9e4855f4912a4a7122a58c20c233a8c9327e2617c671860a4354f47077aa48589a0a8a9da3a9f62bf2b40d6346c759e9ff11)
(k 0x3ca742752386a06a3a2e8aa44db3bc8185f20d031952b3f5224e8d28b96214c8313d9193a8293ea7455b6a9))
(b 165
(b 111
(b 80
(k 0x256791153c8c298a87475f51d34431315305094653138e568e9a22127744d1947467345fa9d)
(k 0xd2fd9ea746724d112ac6329c7f38c2745adfa671c8ca498fe5394388c5407232bf6d2455b6a28fe888238f47f445126aa8cc1))
(k 0xfd3b9e4919464e84eafcf659cad1b2565f8d2929564ea1a64a2449646b5a260d29da585593a5995a86db))
(b 110
(k 0x17dfa91aa4d11e51145c9d2fc51e828894a3c911275171e57e1e49d48dfaa132422461275423ca2e778419faab549931f)
(b 185
(k 0x4154ae10fd7293a3c8fe6aa84244ca919126aaa41e475b593d4bca72fc3fc168e0eefd38d3a089438ff3d4146f2fe22b5)
(k 0x855a97e7932436dfa70942ada7444ca64894e5f9a32320a9e97e8b9fb11029a25525088b9aa86aa4a13e94e5f88929cd53bd3d444bf414fd36d6b47))))))
(b 132
(b 110
(b 131
(b 97
(k 0xc34922676a0aa92fc1de0a5f9e4145118df05a4a1aa588702298692af45c734346f899da282e747c4b4f5291857e89)
(k 0x44abcab3049f01f448fa828a4a4715414f6474fb4f8ab1951716c831f626a9))
(b 116
(k 0x20b2b1ca02a4a1a9d4fc13e94a34f242912cd4f4a0a5222a8ea24794a68612e2ea1)
(b 106
(b 103
(k 0x6547aaccf1cc7f21c6151c8e9127da7c4751e228c2508a3a254b3ecfa8ba341148d3e8a22e8daa98c24762e3fa7f13)
(k 0x11347505425014fc09d3ec4ca70d11ecd4f48520294a8ea5a7a12b8dc151a7f836a1a95a247d45c7f89a84cf))
(k 0x11b3d474812742468aa5284a028973a3a8893d4548d33d110949f62a88a1afb47552db))))
(b 106
(b 125
(k 0x33ad42369a43a449d08ca3445144694792284847a52cd4393ea9)
(b 105
(k 0x5382a341bd1a4891654c245f8ea34839aa4851a509061a499d1746ca411d163493d09c6746c64348de4597e0d2cd234bf2265287)
(b 155
(k 0x11a6713fa6a4a23b799ec248f084a34a68a84691d1e14d2e47d46a241f51ab5334cf490b92148e3386d8ce892d51a1129d2d5a729)
(k 0x1a656a923413f2944a7a46b4c66810ed3558d32915688a3a43c65528f))))
(b 98
(b 190
(b 116
(k 0x2da47215091fc5ab3cc1)
(k 0x899461a6b5304a97d99b5d33c2a59a8993a30a928f2a6a8b2b40d5d475f60b53dbed168702a5a634bec912d57609667558fe34c0ced32d49d7d8b545c54790856993a81993054048f49))
(b 165
(k 0x33c35034ac19e5686c747f59505444414d32a53b36d2f49d1b5951f44d1940cc9434ce44e2349)
(k 0x2d487244db4151925e82c7c0878aad491468bf6093a3f952cf28209fc8d2b69c150d404ce43a3a5f8a0d250d2fe12e7)))
(b 100
k0
(b 114
(b 105
(k 0x1851a34b6ce71074e8692047b5495f1d54b2251ab52222528d33a1237a0a1b947439da13d439db1541525464292473d8ce8c9561350e3aca516d3)
(k 0x69a2a854347b09d42894a1c85274736d84a50e7b22c8f4651169a1aa90a690ab54e92258b9c27522cf))
(k 0x5260f6d504ab192a1a8e9fa2e55c5417f49b6c1511))))))
(b 141
(b 125
(b 103
(k 0x52d4e47d1cff1e4a5a0a9ea4e95a527f9667da2aaf27c12b8292c87538e64790658a744795a599065893e0a7252148d12b25c14b120d4f23)
(k 0x538b32b093669227e9da08bc8d9a8d4f9a2793fcef03392b77a967f8eaa74292208d3bd4e8a92631a14454ea915793e13f2b4bc8f3fcef3cad4b3))
(b 155
(b 111
(b 97
(k 0xeb1529d2527c2867b1c8478de5391cd3072fc3ed13338f64788f19c4993a3422c9a248ea838d222aed29e4ed3)
(k 0x46cad134448b245274bc8951c4ac3d4bcea51d2f41d6d49e967f9e43da269f94e113134bdfa5f8afc9d4b51d3f4688894e3f95e55cada685))
(b 97
(k 0x791a48f2cc8ea10478f34b83a4695b4c8a8d2828494f6fd1c97e1a48731827e570529c632ac873b46914e4f90ebf69829abc8f28c49468a7c549f12d84a0e7fa1a80afc8d44d6689)
(b 167
(k 0x2b57e5399a8920e538fe8e96688859afe46a1)
(k 0x692acc90e4b92446112407273428da3a8d2a10a1848fe6991a569e444c4951c8ea4a8acad0584a969d82cd7f1d4947f0a19756794a231506d46c14914782164659c4c8b1a49f2355689))))
(b 165
(b 111
(b 179
(k 0x51cc9147a595ea18fe854448d252468e67e93e9d)
(b 191
(k 0x1295ad0a979d54720a57a4a8ea24414d2968c68e8829a47b4b51a9d)
(k 0x1fb254f50d5cd3150cb9c544355216d92c15fa76a52a183913d7e91ea49a4af27d295cc4a6cf438acecb983d9a5295ce763249d4be96a994da1c1cd3)))
(b 103
(k 0x11557aad1148c29e893d8724684fca48f34a7495882cad5b4e8c2af895aad315254391c24224f647a5288a121c87b2bc9f2b48f4e9294249d2ac9f28c8f29e4725)
(b 131
(k 0x1e4cd56c4ad0a8952c611a484a9609255dad4f49512ad)
(k 0x36aacb28d0c946a4a5595e890a1c4e46226ab1fa9d124919e469ad823cd35d53d231e44ea0e4691e3fc969628f4b4247508955893230b234a3a598ea9d41656a1))))
(b 180
(b 105
(b 179
(k 0x48c9d0aba5b4cef2442d7235595ea09fe0ded318c871a53a77a241a4ce4593ab5)
(k 0x13d2356a48aecb323cd10b57e91e2132ba49570512b45c9147834cd2549ec914ed3a5583aaec7b2bc52cea8d5abb4698b342494a3d4b21d12779fe3c96abf))
(b 111
k0
(b 110
(b 87
(k 0xbf44da637a74ab0af55992458c2a397427cca4793a55a146688bd6d6b4ad2351c1faa929c248f3d91a29ea09ff674eca35f834d3b5749d4b3fe2649)
(k 0x2fd0a2c9fe4fa84d304e91cf6429064695647aa45d))
(k 0x3fdfaa121c2459a48d529f27408aa14497ed1))))
(b 105
(k 0x899ccb50e68ed14a3404a194ea582d70ed352e2670c9484a0e4696a14e9d22c8f698f2bf08f54a4a4e9567ea2622cab52c892bc1ded6a5a75a705)
(k 0x275fea10ce418e64ea8e5bd1d3fd015fa2420e5a51a8ea9))))))
k0)))
(b 158
(b 132
(b 178
(b 110
(k 0x142799cc4b4251334c287024ba12bf)
(b 90
(k 0x11b2942cfb1f66dcd4f333c4bafc8da5211396b4d3b7da3e67a7e999822fccf77c342a5b669a366492934cdb9a97f15)
(k 0xdb1fc9715294a1a488db2c5a608d8d9b64b2fd0d53869234db4bab4a135c4892e609527788d96b1536c9d2a54ecf)))
(b 90
(b 196
(k 0x46ab4912a50b1fc1a5a654ca44fe0693a66679ce1cf2db482ddb4ab69d2d17e5592269b9d678a9df610e789a7e83a06699de85d042ae2a3f982549de599764547b44c6f20d0d2eda751)
(b 202
(k 0x5253d576068dca45fc14ef1298196673cb442ca94ead283a669f982599df0d)
(k 0x4557f2d0db469523fa1681d2456a8e548e6292d3324734590e5fa1a11556b6d0d40c4b9f2bf244f22ccd340c7cac2aea1a5f92e5dc553b29)))
(b 114
(k 0xa92929e8b8a1d6146e2a214a908aa148d69952ad384c5244cf40cc194a2d0d22a73a520d2b5569222459e9d03daa50a1deb5679125892e08e852a50d2442528d458d248b4d5b35)
(k 0x435054b51521cd72cc22a9d699925699e3990e6b96a48cd441ca72353573a3e6b9826790334c732856677d0433a8259ae2a88b3545718a8a15055133c912a66a7f))))
(b 180
(b 141
(b 90
(b 172
(k 0x2244695a2ead4ef33cab244a9)
(k 0x5ac9d2bc3cdc2658a493a5321d0d2fcafa5851ebacc94c87436332913b8da5699850a34b3709e66797f1119a5a9423c912112ad285c2559524883491c5d24c79b4d132263335))
(b 125
(k 0xf28d2b49d046d357668a44a9)
(b 105
(k 0x88c24378226b523bf5064992e84b2c4d59658abc2247b2453a378f23195677b44246124e818e6a3aa15112a4912756abb)
(k 0x2270905dbf65a94aaa8ca2257ad426ab15a8f28499a69952449ec22542284d72bcbb5a83d906cb1acaf14c46aed3ae705fcd5112a6124191a0dea11acd32a53ab3))))
(b 134
(k 0x5ace705dad60aaf51d354441c2af489569a9624b8f27793a54b3c67)
(b 137
(b 90
(k 0x2ae9d45c9113b5b4a6af40c2ab1b45da6488236aad3284a93e55e71c4409d34ab4bb2bcef6992268cd505)
(k 0x1069d699faad2cc10ad33f55a509ce86a9c0a69d2848b2447956956329ded10a95693abb02a4f69d22ca112479234bb4cd5a39c358f673831a9c4946ab61259956af))
k0)))
(b 174
(b 110
(k 0x25a7c9cc688891ccd123ca96d9a7352fd05)
(b 90
(k 0x3bdb70534d7d4355d4f52d20e7795215a549ce4eb65a660cd51d)
(k 0x1ee6b1b698f248b644acdb8e85d95a33b642edb2579ee6a5fbecd707b6586dabd2d444bb468bb60835a5cb1344bb29da6e7058cd60a11b82a34ef385b6cf)))
(b 192
(b 141
(b 125
(k 0x234a921c8b2749146cef25c5aa22569de4eaec792ccd1)
(k 0x45aeca921c971dc8332c274a74c47f5a92e558b52b4d31ed76fb344234c922c9132ca12ed6a41c971a6468f6a70d2bb4e95668b9c5593ab3))
(k 0x69a3e59899b44cd2a4d37d9ced9))
(k 0x15273a229ab6d0b35c23e1afb111869c29e94f829f6718a5b6d0b33cd79a86da1aad33ce3aeaec6c99e888ce4795aa8a16599f2699ce0f669becb333c81244892d4ef35c4eb866ad1)))))
(b 134
(b 168
(b 110
(b 99
(k 0x109354ff0fd52a6a989a2792fc3ba742fdc28c9fa9a829c25192acfd2760a68abc0e72b6c9065fa667193a8c8b3a9caf44cd96a8e729e0a1f5052fd3344dff11)
(k 0x2225397e40a0aa52bc3e8949ced54e855c554a7e9a2609928915e418e608ba346157b54ff20c9d3e94ea9))
(b 125
(k 0x1e4222a72bdc2234c182a26913bc0e348a9e22339fa6091a3c882b053e123050ea8c9aa8d3fd5eb51118983993eb5829112bc5f244c127d4ea9)
(b 103
k0
(b 147
k0
(b 155
(k 0x4fd43053649d017e62a4ad4c982aa212b7fa16231510533b0427479508af2251519c0fa75578ce4ead4c182a22fd)
(k 0x4c43d95efd1fcc138d11262309fa7198264898d0cfd4e888c14bb5c5095a5514a48d2742bd564ebf44eb8d0ab5))))))
(b 132
k0
(b 166
(b 180
(b 114
(k 0x20a8d42ad448dce91294a9)
(k 0x830de5996257aa49f17cd1109378be888fe4f857afe6615ee75050b28c7f4449f6da84518fe339f61f93a2f8534f846ac4e73ed5e88ad415ea1598de429f61bcfb41946226b32fda289))
(b 174
(k 0x1666b474b10779199e51c9444dce6794658cd53d2ec4e9f667946598e7634a32cd294f85094c2ad66892a4ef57824e857dad57705)
(k 0x4ead5f6739225dd44ef0a338df64485463a92946fb39d4248b44a9)))
(k 0x798cad42a60668b3ca32cc79962778be5491264888a94c933c9d5397605f21d4f114a5414d44450e448fe778a69aa8d6a28270acc8533da315))))
(b 122
k0
(b 152
(k 0x11f3eda647c23d7f155462294859c7cbb7e840bed1523c22b1b4a49d6986f4a50150ab5a2d9)
(b 174
(b 110
(k 0x3c942bf5444345f5393e5093a0eea10e796a2e4fa75232b45f5f953410a15f9b71117e708f20eebf1bc61234ab509a6549de08550c5d9aaf)
(k 0x1a667a14a942d052451127429da648b9c4a6866c8b5234893388d14b4690e6c94235ca4630c65f916668d3234a945c916cc555a778ab2455b48ca8bbc2a541459225f91797c559eaf))
(k 0xaf1526c8d282a462528b1b2af48da648ab43bd6acf10a8288ad9d4e8c87d04795d5e79b3505234db0855091a779a64493abf59c44e7))))))),
(b 162
(b 106
(b 166
(k 0x20a3fca4fb47cc54f4b54045f98a51909315272ad51406565890149ca327d6a753fc11f3bd042d6268b99d570571ec9fa8a4f2b3fd4622f6d3fd7e49d295251312794c260a89)
(b 103
(k 0x2348919d01314e11fc9f095cc5259493ea4c14b127a252b53b55a809c24fa4cb3)
(b 110
(k 0x27e12792d4c923c0ae7aa6a5217e9f8e90a13f41474c982a24ff)
(b 131
(k 0x6923d1d22c9f49d01214910ea7912242b1409a9323d5a4fad422e9376a0a1f72549d0129633c5d059485ee832b4951d48d170c995c9e1289)
(b 89
(k 0x10d40d171b23a88bab505a59e4c90e16c9263a90930c8f3c83aab55149c94a12e1404932b093268ce808b6cfd2f414fb47d013aad48696a64849ce74147523534ab494c995891ca62e89)
(k 0x252933fc24d6a479fe7512b84a4a949fe890f255a4a849ff2311794a4a1871340cc9484bf49494c5cff988828e6c312542993293fe7e7f))))))
(b 118
(b 116
(k 0xeea32cc7f2148d053478d641a74469063d93a7e90aad1fa738fe1d4b51fcc51e63e9f)
(k 0xfe719cc9f48427b5f95c350545cc515a5593e4acc11d4c527d46fd04ea0ca31ee42274b328c7380822c8675568aead2650c151c84a93f46094641a4a829fb012b53eb5))
(b 110
(k 0x909a65f9928b9171d0e184941485014a5494356a8b82267a8fd04b55351d64a8c2429f5aa12479564ea06649c286c14226a32a428d12b52fc9f93850c7c9d2fc27a89274755aa2ea3809fefd)
(b 98
(k 0x10d8f8eea4a125fa8c5aa1a8ba4a8197e84c4419d0d95a0654823f79a499da63fc148297e15584cad3149df620c6295658a2e9112b299cca12fc1626780abaa0942b58f9fefd)
(k 0x2fdc654c442d50555a2e86a42449064e91e8e98e549165f8e11c4c92d49591a7196a911fca95180ce751dd22b11fcbf1123789ea264e3fa8c8b31dfad7)))))
(b 166
(b 152
(b 134
(k 0x27e221471147e6a8b9e7331468289d2d4ff9ac84fb266619662ca734153f01)
(k 0x226fb48413f578e93f88a033313668966b947c243174fa6289a7a7fa0a61b1c3cd014c551379554164241501344ff29))
(b 137
(b 106
(b 175
(k 0x1555fc774f54113d52e12ad3fc0aa94e576f4c52952e1272a2e8903ad55465f8e68a85edff2f82a2f21)
(b 105
(k 0x3ac840899ad1e260af154155128f3595c2495b1e9ebfc52df2b4aaa8aa567faf717)
(k 0x23f0512b448d63a943150ae51a823f8d621a767ca0a911cc32922558ea1475ee56a5a27094851f3ece5449867fcd477)))
(k 0x4d44acb9489362b4bf26c7f94b0ca10bf26d0a50accc70a390a0210ba8912a30a8c54fe90aad0948b5c21713698f234a627c9fe508e64892b455514d47328dae9f))
(b 117
(b 134
(k 0x454ab24473133aa92e55cb58aa7eff2c4285333449f2450627d6284854623331dd3f02f9ec85093984b9ec9f14cab2462b410ab7996a3f922202b5123214fcfb4553f05)
(k 0x1669d2ac9726cd106f618ee13348840ccd155aa0a4d4f9670d094cacb3468f68992e7f8f3688b5135111cd0b25e8aa1a9fbfd3ea109d68840a0ca33e51308adad1285b4d3f4f992c7))
(b 167
(b 82
(b 134
(k 0x4ad1d5552f48d1345d114153f02a9ed12428ca3a95749d3f1d56a5fa66282894fc97274a14cda315)
(k 0x22a9f4fc694f5132c215797d55350eb3d909ca2ab1d99a7e121b6a9b3b0f3c8cf5335040ab1359a7e3290a628eb618aabc57a263497e195333cd131a4bf4fd3ec7))
(b 87
(b 106
(b 180
(k 0x29b2b4f4b0cd5232669ea6a27b6f35d4d0eb614d4876916f9ea763ce6755089cd6c2b7c1459e4e24e555bde6bba2f41)
(k 0x2af134c4505f22df414c55182c9d0d45ce50abcae0a2af2f52eab210c55faae85aa29aa962fe4f3d12b59d0a93aee97aae1294733))
(k 0xf35ca6c86886afcf399886a8c9731e2ad10a3689425fa0a9f25e93a62a5851d352f41642282a359d2b3ce665049727e2ad7))
(k 0x89c34c70f68aa665aaa2328eed707163a665f96a9f)))
(b 97
(k 0x2d4b32842d47fa0a62d731d0d2c25a8ee868a69f)
(b 106
(b 174
(k 0xa7b5d2f59d6d3e555129a0a5e91a6a98c4d490b0c9e8ea0a967da921e7153ed0b48541b78b6d1d3552e532b)
(k 0x95c55294ed514bd235054b0d78fc845062abca5244ea290c9c55e3e959f6a593b29eaba0279cad1352e2a0428e6e71f08551ed72b2831309dbcee72993ad485879dcd298fa46a58a7ca51f93a1ae5))
(k 0x16a852e42d5464892ed70d63f94663ac248956348ee42942869ca9f)))))))
(b 134
(b 172
(b 106
(b 87
(b 180
(k 0x85a829790ab3ad46942491524c916b44e8285a8ea4a428fa46f329e94956a4a229084faaf217f8a95a54955d1d849932b)
(k 0x54ca424f2b4d4475a91f3148c386529aa1664a9279c2409184c2e62a692b5048f3fcab59a4721))
(k 0x3fd4248616d92a5273cd0109142c9f29a5247854c55e64a5318085a9d49f2443fe2a80a52489c6429312e429fea395212eff4252f2a62a12198a8616e1))
(b 111
(k 0x127111bcb328cc3131238be7f13544a168f040b047f98a0654a7e8aa22a09e621244d0c7f9aa1a9f040b04754f91527c7b11c572a5465998721)
(k 0x10947d2948c81a2a8690d30d2590a12365153ccc143616911564e8d2a588ad0509449014555223d25424ab0c184c8616c9)))
(b 152
(k 0xb50e698ccd494a4fb3b4324b551829a7c97275a22fc55010a399a024fa2e0a88ea734fccc934556b11029ac62210399a4a8b9ff350c99aa3b1524cb14b93b32473275173fc454ea44ad54721)
(b 167
(b 178
(k 0x5152b60d5d3f2565a842ad4979f93b3309f6894610b95a24a1214971d55f15)
(b 174
(k 0x34422573a0926798e654a8c4853ac305747899a2b1d2a43ce2a5195341448a6aa5231d526af)
(k 0x1412d2b2a62029abd12b330683332a424f35486164bacb0139c11f415184cde695a9a9aa248f2155e498ff15)))
(b 147
(b 106
(k 0xa6c85031125192658a6b1123e05747a366685a2e54c342627f39c044ae62598959cc854752f4493d5353585849cf55309121508ca15d2b24c21a6aab4488ea253348535042d465786d051f15)
(k 0x1092a5011fc4ae1227cb128d1525e061569727c8b08f9495b42d2ba0a22a386a44494e64b93a8a9660b344c347f51b4411f298688a8df0d282849668ac847751a62618febf))
(b 137
(k 0x1232347f25d0b454505466192e456170d08f5192e3f9864ea1280afc4488a913114f8963384ad13151fd225991523d21434b31acb185abca9)
(k 0x24e22d1324a9454f304fa8522117111bcb36484850d41b0cb124d1d455095a8fe1153f9271125da341))))))
(b 158
(b 152
(k 0x4bca4fb0b0a2cb32fd1e6892626a90a3d2e63c5503206c308ba2a90ca50347895a84b940d2f11)
(b 147
(b 106
(k 0x44488a6294a2e54c0d1d5a4505f285aaa5fa2e49c844a6568b96612659a3e1b3329a858bf59952988b124e7b09047c74a62246521884a2f1d25d112b9564a4ab45cfe10944a425723d2715)
(k 0x9498e3fa3c732c4ab2fcb30b386a42638549ccbf94896a3c931fd118aa5c12990c0d11425175090a5c98ec3))
(k 0x64c84d14449121661a4e6992224da34126c45d368696626a8692694a5da622a8926a8aa44a92566992634a2a4d89354ab420657ad890cad1545cf64f57d5548f4453512b84a434146c2d5ed9)))
(b 126
(b 152
(k 0x20661a84b931c4b889d845849e3f9264bc762a39aa2a3a3f21050517218984ba3c4f1fd312ce2a61a0329)
(b 167
(b 178
(k 0x2173156d6748c4aeae5cc5424d428a97286cfd17)
(b 174
(k 0x44b9d2f35166859820a1d86aaf38ac75310a124c9f60873a8d662bd354fe2b41)
(k 0x202a0986349270b45495c751716199a829f8c142c93060ccd2351d053f30e1a5840ab574fcc186d049d1fd358a9f321)))
(b 147
(b 178
(k 0x2b95e9b284750eaa325c9d085a84ae4ea4c5050ba2a5686a669f)
(k 0xaf42c0ea8f4754698a6a4b89b22c97274b328e530d0975c946498f924c5051249c555e2bcb326c9356d310aaae536499668f4965309))
(k 0x27d2d4c51d4549312d24e4298ca47f05a9fd464b8a34f89724c2253ea3848226d2a325c5f4761b41044ad54948d466193a4d92e40844a46e75150d21650a2a2a2b5225ce40d053f11))))
(b 118
(b 186
(b 117
(k 0x7f93695a848127413f2b868f23da444f84acea48a7c8d73a520ea9f22ca350936b52a4c7)
(b 147
(k 0x142b33cd45214b931c692a43a823de6f914c7b27cbf3fabc88a0a5c8414aec51ed492ce529b)
(k 0x1d53eb50ea4fa025f9f2af2a4f331c1a61a5a8e72ce0a96a824364654a744794605786ab47723d225993a4f8fe06956a1682a3491579520f234d545710b57c149f1fc86aa536d9)))
(b 178
(k 0x15117b050348d0538c1432b514ff4b505609524284fa85c6b545c0eae3479068590a4b93e4e9fe3fafc4fcfe54a0aaf2d22760a2c33371a3a0af032149f70a169b)
(k 0x2fd05085a6c6f5693a559524f821d05052cc8593e9b15aa957b6417e9b949727993e26a6b1d50557b84505ce79851d04f326e1a3b98ec1)))
(b 174
(b 106
(b 147
(b 190
(b 161
(k 0x53e9ac504d44d6c4493628289598e72b)
(k 0x256971cc8f1ac934c47ca82829262b824ec3152352308917886b3166571ce576d12fb3a429a82832f86a259254a162a60625e7125c930f6268ca25f152b88a891cc4b8ae8d216575b))
(b 180
(k 0x88cad3d4d53308895e5699ab4750526833379a2e2931d4152f2ccc995a24504a0ccd5924d0551de698a4697827caf1d09f4b99285c144395d848ba5e4fa6b0d)
(k 0x23b2bbea1a9b4c5410c91a6b64753195a343e535959feb313195c2ca9131be9261934d1cc9342d1a555355480eb2b51a253559cf505)))
(b 137
(b 175
(k 0xa5b4d034cc9115b17414449524da067d9662ce672b20a3a96721)
(b 105
(k 0x1cc9b4749724c2b9e44562e8916f44a3a20a7325c4b8e6491948946cacff0928285e218829cd26a9)
(k 0x256892848b25c45c79236b60eabd9368aa248d95a44ff2a418e4d4690a8289b7f8d64987726cf24d45be0a2ab1d8acad214cd17448893ed529f)))
(b 167
(k 0x136599532128299a2b0d09f59a2a54a1697cac4f5669993d53543414b9d050d8aa6af30958e2892b62a90a462a31d4853686895c550d4855293)
(b 87
(k 0x2ce2685a633548c4961691a932126a2839b93a4a90af6f32de63a469884bda5ce6482ceda79da5234c65285844ec35752d49324f315589a8679a6a2169264dbe2b2b)
(k 0x92cc52944c22b6db0af2988914fcac85a52f3)))))
(k 0x7cb841b3012748f3857e8a962799929727c07b5ab9d825f9362fd3526cb970a8c2db219493534d2117cc97397305))
k0)))))))⟩,
⟨(b 155
(b 144
(b 111
(b 178
(b 96
(k 0xe23a8ce518f4992748d2141ad223890a19c3f114853a93a530b59d48a8d9ee49d0a40a0e69101349024f97e7f)
(k 0x2449d1fc9f1224c93a19cad4688314cfe31cc48f28c27cce48839c04910e629a7d326884ccad46c11338195abdada51a1707))
(b 97
(k 0x6ac243d60e4a602a0a16b592949ddb033e5050c18da5e838de949da47c3420a9f26ea285a4edf)
(b 88
(k 0x11b43527355334e5253e456a0686a4ef524e9893ea0a16869a309)
(k 0x48bd5090eaa32cca73441d54646ab20f629ab2914f91e553b480a0a89a1668a7227b3f44e127c8216025394648bd4f926c6a94e5193e4893682c268e29cc141cad4c4b320a6fa129f23eb267))))
(b 91
(b 178
(b 191
(k 0x28d4d48c46be49f495051fc13465255465cb04bf0d6828e2349963f94e4c93e9b)
(k 0x2670744cc149d2317b4d88238a0e26d0781b14192f95397e29d3150523869be82c6c3e54e5197e236608c6a786a4a6f8a1a6d255054f46e070b))
(b 187
(k 0x132df46d073e50b051d55a26aa3a92933092126c95668a170d)
(b 97
(k 0xa6a6280a0a7a93f033e460a0e85c3446e9a94a4a93a1e8688dc1616df)
(k 0x46ab4a71547f30437d0d7aa1241cd15598a8593e5f87cbb50942cf70aac55390529c1f1547f23ccb27d374714382a2683a1642c9b3d6064f882c1ced6f9a20f59fa349f23c9b41e1a8b))))
(b 95
(b 121
(k 0x136a72070b4ccd530429dea3f8a788c04b310d83a5659936ad)
(k 0x2571116614f1127c8b1247f4aced4dc0d23274167411fcce4e895c8dea1fe22bf09f86a1691a4a2631346d074952b43c8b257237a899c1c98c0d278884fdc25f2b44109d569a48893e45a6e0adf))
(k 0x60b7c69325032b4b34fc1555629c37ea69fa0651a6cbf4a99225288c1cdf4948890a9b49c26d927ac8d5a292c91fd23434872ac2066923e229899606988c0d056fa6d3ac5))))
(b 146
(b 162
(b 172
(k 0x28ab514cbb27429d824e976989a6e10b4b865697a0e878acb06365aa444c5325a8ce8d91aad04eb4e1e9da6e97a36c5)
(b 176
(k 0x55bb42764e56a2d23126489065198aa728a89a4a399265188328d3e99)
(k 0xa2cf53a5fc0c34b07074bc918c5264b5a0a530f05351916568b7a64b54e92a918ff130a72649f49cc52d68a7e845bf55a244993142758ad306362c8e1f1d)))
(k 0x915db04ed0a75456b26c8b8298f0f3f5114cd274e4d10a7a2a4a639a25d97e768bb5448319cad116d113ac728c13ad3a294663a9e1a46c46cce48aecb542cad3148b4460b03))
(b 162
(b 131
(k 0x82a04c5214d52fc819aa5fa0288a0a86a4687a569d364b306722d3e3b4bf49cd94e91e42ad428f074464a8e95387a7622282a3b6b1b49555d0f434bf95883c94d59194b165572564e99)
(b 111
(b 137
(k 0x1de4e9920c8f28c7106746966518e2551539791b808b29d2b42b5315ca7e91)
(k 0x6710d4f846a1c7148a0e09f95b0444eb281d348dad73f41cce992fc868a3cad4b5bd375fd6b4bd328397e82a744c53faca4e838fe8b))
(b 126
k0
(b 91
(k 0xbdc4d031a4fd103bd9fa91a7e83a64e104eb04d78195986a225fa0e91c6c22dfa5f855dfaad28cbf2e5b2919c260860a8cad21b2310d4c9162997e9d6acacc5)
(k 0x8b56b248109d27e0656895c8cd75f8d2414d544d0740cc5649c299)))))
(b 158
(b 132
(b 176
(k 0x1474cc6d2949cbb2068da4e2451e9d)
(k 0x82a3c15ac5264c18db2527098c2e5683a269993d848c180a4eb512b8084cad498a0a9491e9d8795984b4c9493a5a85f9769d5953d19e02a2825e826b9772b4dc9fca4a393a62ad65acc60b03))
(k 0x1114a68ae14754ed32d4fd5450d46cd10a0a9d1d6996a819a25fc2424f314e9c2ac99286a8e6b9fa5f9a301))
(k 0x64c149b2fc2633948c5361a59c9cc184be4829222651180bf4d1)))))
(b 175
(b 146
(b 156
(k 0xef5aa0e4ea0a3758aad24a94a2282aa52334c8193a566323bd0348cdd44d3d86896d360a19e222230348e5299)
(b 144
(k 0x1052aca7214a310346d36c5234253333490a518e2b548c8d90a6b881a4b6588a4651aa4c7)
(k 0x43d1106bc0d594da272d28d251325a9da54a7a88a465182a58e934e4a377c34a393a1729b2d4a943d0734e5b05)))
(b 144
(b 103
(b 178
(k 0x14d51537494d20fe9b6b94703286a2a6ee90d53dc43489469185154e6a9a6070d)
(k 0x4c606d731c4660674a8298a565a9920989fe06d7324505db0d46e8e948949af171eef31aee9434c7ac99c4796a64a1a6b98e29ad74a5d29d12974a12649e723))
(b 111
(k 0x1c42660f111848ba74e940c40d362d9ee3ac6c9120e9891e2b4c125b0716e2259c3426e9a46c48bde6285)
(k 0x48c726d3dd5a51a363fa0e609314ac2fd6688888b5c954dc0cc141ca0a1294a22e94cb843881a54e42c450932d4d1dc0d2f756cc5362230d83886a44c91c44461b033ce46c5)))
(b 156
(b 134
(k 0xef41d055693ae11238198259ab2828496828ca2c8ca832377a6440e7a566464e8bb4253909191a8e4ed4413b19b2a3e26235591cd6b2760aa9)
(k 0x49c25525990b132fc911371a5524293a63916598ee991513795a5493e639666585a9a48f435372cc47ab2bf2b42e5294c95a59c4e22d5))
(b 158
(b 131
(k 0x88a0253ca50d42486aec86a3cb3151939a29997680a1440e8287a1280976c7)
(k 0x274a9434f7206e1315111326285cc0cf708f8db150d4da0e60966385174345260aa2a1a94c0d524251b2150d24d2910d6095a5990a9d056ebb039ea13115ab54d1))
(k 0x222873660664a65052fc799a663a52434b921434d1ebf2ccd988be4d1)))))
(b 125
(b 147
(b 95
(k 0x80a6c4d8bf1c45ca6dba60c0c206ab60a1e80a1277a22e909b88a524593a9184eb047f0bb91c4d177a824b044722c9f2760a77b7cf9)
(b 91
(k 0x5cc0cf344d233dd0122226ce982a5e4e8c180a467c82760ac125f234a5117a9ef2b034a9cfe6f84e93e88b7cf960882b7d093e4f7275371b)
(k 0x13b6fa6c594fd173a5235ac26c9227d825993a7ba467c84e925eb2b04dc05ae7a9a2092c148ca32b5be7cc6c82bbc26cdf415013b4d13e53a3890a749dec5)))
(b 119
(b 163
k0
(b 144
(b 187
(k 0x2454e428e30f07f54a6c25291539567709b408da548e2ad)
(k 0x2a42a54ea39c64593a3ba44ff03b8c46d2654e21b475681ddfb374ed5b51d4338c4dc6d0d4e87f51c5b1acad0c44a4a723cd241a755303))
(k 0x4cbbc132a791bd511414e90919dc995388b1255a0a8c35029b3f4bb4a53a111539a55303)))
(b 103
(b 146
(k 0x29d473f4e944474a2253919444ca79891d454387882bcd4327c914d9de20aa75ac43a74d74455b03)
(k 0x26cef749eb133b50548cf3041a1e264da0237873515da7481cd8256d1e0b03119749e67e8d73d441509434d63fa3680d1ca74a42b5224dc8c3f94e4d93e80c441eaad43a7606dd))
(k 0xa74f9ae88d453340491))))
(b 120
(b 103
(b 205
(b 131
(k 0x74c64d54250323c86a0a7689f84c9cf312541e2682a4e76a3a819366a9f2e1)
(k 0xe94fc4cfd03ea7dfaf7374f30613691a4c89f26c613e95a3a5ba4e89f404ed2b49b6a84ec64ef13aad3cdbf0320a3e93620b274950127689c652374896bb51d1f5293cd23495bee1))
(b 190
(k 0xd37ab549b3a4df1266f93e47b84375fa749bea19363a4ad818a5ba4c97089f37c831d27ab85a69d1137aa06868de849c67c9fa538e12b5bb23)
(k 0x14174b5cd3435011d3091aa8188f6993aed0fefd101649d279882ba5c25649d20d2369bd413a9b2b6067f9fadf)))
(b 95
(b 147
(k 0x475257a9f282a02d326c35e0ab5a1e91a4a7ca028389f3d52535c694a53ae9091ba49d819de8b892a74ed4752383a1edf)
(k 0x31919169f4047a8ea4a8b22069d48e3221a7aa0d05354e34f9d23d602d33fcad))
(k 0xe928ca76fb0441dc268a4e3a9ee13d6fc4ca74ccd5404d29d)))
(b 190
(b 105
(b 147
(b 103
(k 0x6921d17325aaed22e1a5230d31125d052760648de6dd3e43d5116e976359929cb7c88932878d28ba0a37503444f527626e9)
(k 0xdf3141a50e64841c0d076f9ae1eadd749c42fd32b346c2073d41551514d7768adb7dd284a027c9111a54b11e88a64f74ec9d08f3393a42a46659032151788b15ba9b))
(b 119
(b 144
(b 187
(k 0x324bf3a4d141c870f343aa43b90aa58c284a6c3d592959c4324e24d9521dc7324aa703)
(k 0xb596c1c45a2283b8d2b09d64aa41dc6993a129b1daa3a224584592467388889a4774acb94d823dd239906691ed5303))
(k 0x275fa88c0d432a51b0549a4e38d9ea8697e748f93a4bf91834bb49b2fe06d5))
(b 111
(b 163
(k 0x17f6d3e50110e469222632751d2b41d133388f4587c91e694e8a9c5d5149d3f44e22dd)
(b 171
(k 0x1072a4a68d24d8624c8ea47b748146c1fa8da0ef56c840a0ef56e8751c4616fa2c0d546ae522308dd838b65984091add184df54c4427cd53760e2c8511a5529d)
(k 0x116d50a9184916e9d2212dd564e9339c64f9be428e906184b74df214f546e2209285164811441ead55ca442e4856eab638a0e6145821d5237936479a46122c83244711dc592153b13)))
(b 103
(b 171
(k 0x1274ca0a605da0d2ed4e94e14c20686ed40622d506f35b7d23043bd68e938d2749ae0d2ada449b35c8d21e226f8749a53add)
(k 0x47ba51b404d91113490e4da1a6c9273f52b4349d444c9163889e64e9fa696ebdcdf))
k0))))
(b 111
(k 0xf533906428ea80b749f34c2a499339ee518a93dc754e83d4f69d444f728e020e6bf4353ed5)
(b 103
(k 0xe16ed5c70ba5031056e9d241c050f020dea87819fe8ba1a3a423d6e41bd50d27da6d5)
(k 0x15769a1e99a067ba3664924404f527c836a839bd4dd1017aafcd71165c90a918ee7a8f5444c21dd3ae970a64ff))))
(k 0x236f33a4d310974a3681a22699da7c9727ea64215da80a8e459f2749fa11ab9366224f93ab5)))))),
(b 134
(b 162
(b 166
(b 100
(b 126
(k 0xf2812d43ba765aa74ff3bc242b57d9d4204bf8aa3e89)
(b 189
(k 0xb120cb533420a9d9584ec14451744d2056a7f9dc506d65a81ee7a77828c7929fe89)
(k 0x1bc8309d8290e8e8f23997e44922770899286f48aba5321a7d99a14c8920d926c8ea1dd6a1b2770a6892d4b13bd23511153f912418831dd2219d6b19)))
(b 98
(b 180
(k 0x16acd3049d414893643a9127f94c5a99a6c9a21da3a63a0a418ff49d25244a67f2a27d9768296224b13504fb1a4a6b7)
(k 0x1213ed5139d54c7122718fb1bcea3ed6e4eaaab11163053b1a48947ca93bcff29817d128b21d8e6cc946356a298a6ad45393aca4fd2509294d23478098f05))
(b 97
(k 0x3b9ed6a451fc872acb120c3456616b25044c7ed315324914156e908e66f31cc31923990668a2cd90b720d12239a29098ebf)
(b 99
(k 0x66c94e6755447f4651522c18f2539b441b3253996a61c042972b2d475545573ba028a9fe27a39afd41454ab3fd12b7)
(k 0x24ab72d47b545150454be58add01414b3378a6669b2a931cc322c24f05469124181fd9ab5366028c8162b5364ce3fb34bb20c8b30d22ab344bf)))))
(b 172
(b 111
(b 112
(k 0x468d2749329aa4a067b4fcbf0fea303b916562f8775f94686cf41f7492fe5715)
(k 0x11f4543053e5f8ce3a9134301153a73224ce5fa063a9922fd1f9fa2a2827b456432708fd1656a389f9fa428ac050d))
(k 0x43460a1a4fa46a6a432b594e7454893bc1128f49d2259962112a32851f455c21ad6e80afca927a256e7455274f89f8094914255a133d594fb17d1f4556ec9))
(b 184
(b 116
(k 0x598ee3d91e63916a14547f08abfd424799a1e4ee5a82bc548d2cc7f44a8cb1)
(b 126
(k 0x8acaced0929fe565aa76fb2252108fcad3a8b)
(b 111
(k 0x515832b3b5214541fd3e48a2acd4fd01)
(k 0x2571f2c449df650a3e095926bf3d48953034551704fa2c892a4a618e7f49a1a9083fd829f244b3274a92249323cc7404e62ba86a24b71fc753fc7748546c9))))
(b 178
(b 180
(k 0x4fb24bf127649a2a32a42757e8b9f6b7)
(b 200
(k 0x1472b0e1a096e91877a434148c0d1f4fc2756ebf16241acaa09523394617f2b5ba32b505320d565f946c9)
(k 0x2427397f0143545089b260290a8a5f889d44a92ccb52fd3b3b61b1f3ec908fb504b74fca65a9527786496e68c4cfba8877a42d14ad03324b52a54725)))
(b 118
(k 0x10d2d4873bd3f4ad1738d01050cf49d92afca9)
(b 112
(k 0x6f51c954945c05d915f6b53b6568b889a75a3154253f22c24a2658946769de45c3429268c4c9ec0d172fe4a0911be3f13162ed22d252fe1a84889c34c95244eafcef45cbb8ad0501)
(k 0x57e3ee39099a5ac0d1349d514251509f89a4ea4a42c9047c85c29eafca889ecad514898e7796a5fc3447e2681a4277913868154bf4494e2ad1)))))))
(b 168
(b 172
(b 106
(b 87
(k 0x4c4b52ed2911cab494ff21214f84ca5494bd1f465fa7f9de98a4a6b095bf4a64b8fe5d9260e52b08c6b19ccd2ec6f5a8afd5cf34d53f7fa4315)
(k 0x4a40de8d588d64f9152a4fd235425dadc9704890a6b2365690a06e10b1988ef0eab59e95217c4c5212fad2b51ac3b8aa5293))
(b 111
(b 98
(k 0x930fd3d8d62fadc4312660a52359cc939263b83a9dd694d5824499c7f0897e96e548fe39a42149ab9dd3b50c735153f0e721609fe53)
(k 0xcf1103da45115b84d5626740c5b1cd214997cc32ccc12740eeb7299524e9567f11a448f649a06bb))
(b 116
(k 0xb33f4e6a10de9d2dc7f)
(b 121
(k 0x2ad265f09fcc5fe928ee7f03fb1c774a64a0eeb7849297fa2a9f)
(k 0x27729424b347d2104f6d6895da42fd38c454c19590b2acb12ee06778ab12b55d2f49ef2b2a528aa7d2130c1827b4f99abb2c5fa91)))))
(b 137
(k 0x50cac306222bf2b2ae068b98691224ff0734696e4ea2a618febf1664fa1655a2a0c14fa2a4ea443992e4397ea195bf4a9)
(b 167
(k 0x1263992e71c84af14385a2a98a6a9fc4c399152cca96496a2a442913152cca157b348895e3f858a748924c24ce25ba8662bf)
(b 147
(k 0x973995f2108bc44d68ab351d2dc2766a5ba3abf)
(b 116
k0
(b 152
(k 0x1a23796f2940d1730cb509e8a7135aa066485aa7d9a8ac44106c15087dc9535484cd4f88349521106fb4e89d1f7214651145d334bc7533562fd)
(k 0x2ae2afd24c0c17ea7c892be5611315274b1284af24d6a90beccd)))))))
(b 152
(b 180
(k 0x5051d2dc4b96e4fa42911524b9223f96e82bcc225468293a1bd3550497444cd418d62fb2427c8f1d46f1fcb1519760ed4eaec532c45f3ed6eb512194a3a5a93a7d9da2ed29504973ed6ed1)
(b 186
(k 0x47a7cd127412351889a279ac52924cc716c4a4bb23d3e50a2c81935689fa1a28b4186f58a5c6481ccea9ac0cfb4a4fd418799bd620229d4d9a0c0d1ea3)
(k 0xd104fad5faa291e5d85456f1927d5d13e92976fd68bed114fd173cce11059883352311474d946525a88cd639de1229f2a57613efb3b5a303)))
(b 166
(b 180
(b 112
(b 114
(k 0x16a7b1bc895790e8d0d9438caa92043a90e42a7c0cad93ed13439a29d091c150b299123a9da91)
(k 0x504af27c2a283344de4f95e2f8912bc7f28cab2045f1229f29d5ca097f33057c15624189f91bbc27e0a489f68897e0914e9bd062f8fe13a6f2fda289))
(b 137
(k 0x2ee7f35a0ad248a1c6b17d1911785abcbf)
(b 117
(k 0x58a76826f2acff46505044c4c83689fe5490e488d62f98e5d956829fc4148a379a297)
(k 0xbb0dc5a9521ec16b89c9d2b5554935c255e3f98e4e9464b96290c14106bf909761414fc14bb344a320c6725c5192e638d65d95ecd15ebf448ab97e89195332ed051424f952429763ab34feff))))
(b 174
(b 172
(b 175
(k 0x3ba5e90dbca6c9cbb2e693a423a9b260a07471735bf1aba8be63a06589de5dd3c739feb9a9e94a2681d2c50626b09769a93d94a4211260d25354f65757)
(k 0x63a7cb10533ed3e9e82832bc6a7c08b2b48d2944abcd61bd3d245355889f4f54d5dadc9ea269fa8ef30a5cc5f66385acc4a7aecc733521948bb3045cd5e98ac2892767b27))
(k 0x15d1ad0d2c4bb2a4ef5451d031e828b2c66a92b042fd5599aa22972f4fd559284eb44750a3a08de892fcb10b197a265fade6aff085964c79a97ed9))
(k 0x2ecc13644cda204fc953a5db45512c4af226326cbec3464aa5aa21254592ed1244b160bbd0524a504ab25d06639196c94658a3aa5a464e8b52449d3648982c84ff)))
(b 172
(k 0x10b98c0cbb31c15e9ac9e7a20731859ce7782be6277922649833d28a60c2cc795c240895fa5d1e5d9352c48f2fd6a24c752069590a97952bb324a1075498622574f234971d4c944a3d5f15)
(b 147
(b 180
(k 0x1a3111fcbf4848e9694a490a771d59d1ea696eaf)
(k 0x2a268c450b0a97995e42c93478ee68c842c4a9224ef57aa23b97e68c2415e8d84847afc9390a8a63c74a0a224b962778a0c25213bd5e162bb3456f0d))
(k 0x833bd092d4c72c4d116e28286c1e068ea167d885adc872448f8a952d9)))))))
(b 137
(b 162
(b 106
(b 103
(k 0x53ab99a08595a2f154151239a7cb123c11b178aa0ae10509a48589a3e10aff30c8f9f814d1a44c24ff30c10612618d27fa148f95821257a5c551f4962ead)
(b 166
(k 0x20a8923e7fa57150898284ad9a9da262a911cc4ad4b55e3a5d8ff2ac912ee2b192264745091639aa309506568fa761099f9e4894664a495158b93f45dfead)
(b 184
(k 0x13d58a34790959353d3851a77335153fcb3048926567fa844acd28b8927da2a9d9a6ad23e909fe015d1b1584a7d19166ff1ce568688d2ce2e89)
(b 85
(k 0x9f4340ee8ca247992b4cb327e0b34fd04912b656a8c14ff12f44a7e8ba3e45a0a20b0945e562cdff15)
(k 0x12b94ab50d13e8690d4fd178a85091b2b4349f1319ea528fab51739d040a1a6922698aa0a12315414f2494ad93e70a568cc54b31cd05449ff2f)))))
(b 166
(b 98
(b 168
(k 0x27f172a4496268b82ad22898fd6c2db47545868b9572b)
(k 0x88b4c6745cff20cc31a44adf6949cc4a64a8fa8e3fe2b190a641aca474871e4a951869c7e0a7f84ae13690ccab3fc4328cad04899ca6cd20e2b51))
(k 0xbdcacb92ac59122244874055195a76ad464693fca91862ad171e48baa44e9572b809feb3116438e64e843595051a4734955abb))
(b 116
(k 0x5051d51a928720b091c2aba128ea0329084c44e60897fa8c9d2c48f22c8520e8212baba7e3ab313e418ee41d0308d8ea0ea090a2ccacff45d5ac3)
(b 131
(b 118
(k 0x13d274514a65da420e72b4864a80a0a9f2cc41a32a8a02a9)
(k 0xe6bb2a48f2acb34642a62a3f84f65a80aecb310194a4a9f39c441fce6439631d092a1273569664e9224ac1ad524489b491e51d4853f05))
(k 0x3cca53d1865193e34d043c96634c742528fa09da234304f2a338c9d2ac9f45d8644a44a9)))))
(b 158
(b 171
(b 175
(k 0x8aabcb91155b1154893a7e9ecd30794d898a44ad34d1e619fa1dc9b3f53a691334ae1a8aa1263a823e4c78ba0a8d)
(b 191
(k 0x1414d549414b74a4fd4548aade4eb1eb3886ccebe8d18ee3)
(k 0x13d8bc854542515090d94fd9ea5212f212dd0d4548bbf4adca4d34b232909f699a528a88f2bc9b31c99ca5214541ce525898e8aa74d33b)))
(b 180
(k 0x8794c5c14ba7ca4915ba3cab1fc9b2cc235365b895d250b849fa235553f4b78b9354bd194149aa3282c2c416169aadd1eaf)
(k 0x13547ccc91094a1a8f57c854509aa3d5e858c37e88d699c6fb1354362e20a9aa1b2b514c76988ba5677049cae6abe8aea2a325ba1a82a3c2b6d3349520b7ad9a4911247b31ca946ac55f09)))
(k 0x40cbb31d2909b6391e5da22c30284d701949725d8872b4c3404495f6a8a42809129f2858efd)))
k0))⟩⟩,
⟨⟨(b 162
(b 100
(b 168
(b 179
(k 0x58a34a9284992d414d3e3d932378b5264ee2ac6f43b043ba763998e0e6774c9425aa749e90e6495d21d699dacaac8ce8ea2e89)
(k 0x25e869bd1545d374748923e5fa3a0c94ca565a91250c7e0a0ea6f2ad1d3bd3797b9cdd040d1e0a9d8999e91f6ea2f03))
(b 87
(b 144
(k 0x27b193cc5ae9a86a0ab2c9cc52aeff)
(k 0x4ca1c5727c6706615793c74fe8c83fe3a674f9563ec8aa324564f134394c4247f899164c9561331d2ad0e5f0538294b4f5495555153612ae84fcbd562a32f44d3b4fd2748d5d13b9ed5e3a77))
(b 159
(k 0xf3638be4c8f260aa31d4246f434456963167aa388aa2d511be5e75)
(b 105
(k 0x40c1dc871bc727fa7515234a9184e7)
(k 0x67244e74ec4fbfc3fd8aab92281831e3a6eaf7138c994f31034250593a1a6ea7a558cf8caa224f034bc4ae7a92a5e38a741d63a4c97e7993e559fc44e7a7d9ba72a5ec1bd8275223f9ff133ceae77)))))
(b 108
(b 82
(k 0xfb374f3464c51ec6e8f7050cd488ea2274d8c98a77cf5252ae246a6b34ab7992262a33150cd4163e899ba63889a453b1d4332ac6f9e889c162b01)
(b 76
(k 0x5342ae9294d3e9e99a56c9c4f53a97a0e8fc04f30609dd32669769113e81a568985da570352d1393a4679c1517)
(k 0x11a430fb24a06779ff4d404bf334dd1254559a6ea443588d1e495244a629a7755d074bcf705)))
(b 116
(b 82
(k 0x71095899fef31cac51323a8f68ac04b524e9d094a3a47638bcc755937501454a69f)
(k 0xeb6d23ab46b30c40cd24ca966286b779fe1019398a79ced2f48c4ecd6918f70524a80c5c1d8ee4051d29a2a9144abc9d092e551d2989490cd663811c7556912c741516399869f))
(b 172
(b 98
(b 60
(b 87
(k 0x89c5d5134d4b39c57a4e339cf3b12993833cbd3b41ea323)
(k 0x39c135ce30626a589d52d6d91a6419ea24ea2a5daae3fa4e60a4679cec24b034e89a91b1454e0262af697aae79847e0275668335f74d47d694949d5064f2b))
(k 0x2847da5a73a3e2126b11c5f08ea2675948b0849adce7da3e5da46449ec24e6b33889a25161b8fe66c5419cf61ec8b314f35d99a067a8b9cf349d0352cd729))
(b 106
(k 0x4ad1a5352cf30a6c50e26e92a458234053d48cee47d0348d3b1c54b35893d2cc54bc4964e809e64aa0eaba5f2b299d42452b9798aa59ce4f4672b4913148fc9cf39d894a7b273ce4689)
(k 0xad09933833a74c513b3aa26ad3cd16bb1fca10ad1ae7a949e644aa22f829a7414cea62a2c9e95a799ccee8a8de274ad405494a4c511a199164c8be5a8e6773ccce1616699c44e03154a54b314feab)))
(b 180
(b 88
(b 114
(k 0x3aa8e62db49109177a46334ff2767669c651709d9d8d236912699228bc9cf3)
(k 0x15f6d23a7c6f17d1d11923a4e79a2e1b8be338ef3f90ec72ac52cea8eb02848335133b1fd472751714d44c247f99b1d4bd3e022ced172455e798be8921d5653))
(b 106
(b 60
(b 82
(k 0x8a79d342253e3692a48de6506039509f1d59a91db45e59b1d)
(k 0xfb4bca6a764ca96cd3fc25e91494de9ea9211348a2ea5a7b95021ea357ca8ce9ecec861235760447b28a8cbd4b4f63a0cd4f9e6c1a7aff39cef0ad6492279c4cfb07dcad13a8cbe9a89))
(k 0x1bc0993d8de89245763f88e4a95a430911592a06189a241b4ea80a64910ab4493e3f92237b34866b))
(k 0x2b4c706d21d7648aac37889c9cad404ef2246f3fc5db34868e8a5935233fc53512a3a469dc4c3491248b34a69f08624ecd44d3b1615354b66c74a69798e0cda6cf46f0cd567f)))
(b 188
(b 60
(b 98
(k 0x45aed6948d951bd1d424c13348908b5d9123791d2ee27651138ca1244d69336db29)
(k 0x25275224952649d43986c7089916871cd3abb1bc62a4e80a96465274bc4ee073d1bc81bed01129959229d932cd3a89ec056b52d2f48d1945d12af))
(k 0x1298488e668deaf1fd6517c9f09930cf60ea3f22444a5a7b4599a37aec256756697652cbb2249d5684f4da871fcc3809224a53e73))
(k 0xad4a51d4f48bbcc13ecd4f4c38f97701)))))))
(b 117
(b 120
(k 0x25a777d9327327d1511380a0621a3a13e998aa326e880964533cc75589fc37513939e68093213edd40487a085f1fc7519c9f1dc2fa643f93e33b7632a3)
(b 155
(b 168
(k 0x1cd32910a68a9627f0e6c30a9c4ceea3226519620b3154b4897dcec27a53a396b0912048d1d63e89d4d6a1f6591b49555e564481662637206898ee8fcf67705)
(k 0xbb2c48983fd77294b5154ee0a8ea7c132a355c913b8e6558ce122519dd628acd455e2a399464d92b4ed375a5237d9db27))
(b 99
(k 0x9b1011ed2e2449f08d370511380a4a8a9ba53053809ba919327f9cc1fdba3ba12818ea4c9fea3)
(b 176
(k 0x202439cd15414c326c89a5c9110129ac41ff510ace64bcfb375133398682a7c1bd626e84faab0925f01464fb414eea3)
(b 78
(k 0x406273506e9fc7b9e8a636922b1097849f64fa464da8e8f9ba12b55cf56b80c14425f6829e68caa2276893bc6f1d50380922a310382a5a4d84bdff05496126e8dd48ce53fc9b40d4729)
(k 0x82a2a9b1153d8a66187fc152d39aecdd))))))
(b 167
(b 180
(b 82
(b 120
(k 0x29b692fcf35855718a79c750b1359c93289946ab0f327d9a4494251a66dd)
(k 0x665614650b3148c8cd19d3b314e555e4e2fa469c853572cd4e54f48d29798abc151322682d85292fe169b16a4f8753149f50927314f355c1d48e62a468b9e6297179ccdc27cae3ad855edd))
(b 87
(b 100
(k 0x2a98e4dabc8725c5f)
(b 172
(k 0x47508ce5da7d291bcab0b09ad175c9ce50a525da5c5553685a8224f6b52cbb4fcc6adeb6ad33ba680f66f8f48c5542c42e6e6d3ceaeaf)
(b 73
(k 0x11c6710d365d8d69f2ac8709b2988726c6727c865f8ab22c9f264bf35a32af)
(k 0x19a6709f19a2cab21c9714cbf29a15e33954752b4b9326764906f1ad5e3390e5fa224b8bf544cd0474fc9c09487b7bcd0b3169b17))))
(k 0x9d9368ba2cdd4146f01a552ada6aae9722682855e1a63ced294151745aeca3)))
(b 144
(b 195
(k 0x4f9b479a5ea308eabd8a2ae959b61663a329784fb1ca3284f319e6a7f)
(b 175
(k 0x1a4cf37272969fca12a4e5093cde9a8baaa4dd094b50d3960a1b52f424e551a24083373b98e5196a25b0528d3531d1218e694ac9ca84f32d4ff57)
(k 0x8babc9d55535103a095a3aa32a32c40673ba8e4e96a723a9428ca6a7f)))
(b 174
(k 0x2fe5aaaae26d26a25a9f274975f97697ca4b127a4ea8c4bcea569e673849d134d395232ed2b54d4f2de7286d1549d509635785853e468914f93a9662cbe5305)
(k 0x13d589fcbb082c2cc54a49d96a1a8c94627d624b49d63aa206782a2576e5063cb57e8297703))))
(b 172
(b 87
(b 180
(b 106
(k 0x1018b9cf2b14db9aaeb5c4c4063e9a99a2af694062662a4f3b2ae9a8ea8c98a79c8c9b823a136f52cf25daae173425794ed6b35d5d639e855ec2a6c4d3d29accb0284aa25dcde4f0b)
(b 155
(k 0x23e97c054b315234d45be563cafe9e9770b)
(k 0xb5c4c27ec23f97654c2ccd48c216299fd362f8de3749b4b946a10be2e666a2e97d85353154b4bae48ea121ec695d9ba5f9564ed230abc4e4f0b4b94729)))
(b 144
(k 0x3ed2933480aa293a53131f6a8aaea5a3e96c8c5466ea59cabfac696a1a948949dca12beae2a3571565a93651cdc58682a8a52958a0c4d0d4aeaeaf33e4f0b)
(b 168
(k 0x15f51334a113b9e9929385ae7b1750c4cfb035dbd3d57a5eabafa1173b93e4bd854f5084f4fe5795251a857f2629e8bf9a4c9acacaa7c9e6f0b15747d37509ca23f514fca355e764ae5ee7)
(b 174
(k 0x4bd5e50a531352ce72964a64e4898b230e597a9e9e83599ca92ee969581df273d26cbb5bc9fab844edf4d52d512ed2912989a4a95a6a9ed5e4f0b)
(k 0x24f0b0e657b951339c239ce508abc2dca137859ad772d)))))
(b 78
(b 168
(b 155
(k 0x2653744d2f1039b942b1a2697a9f0b206379f651ceca98a38eab153ca1b5a5f2b)
(k 0x12b0b6cb5579e8a6b09470b2760d3034ad6b315272d67aa39f62a72d32697d440e6d72706995872899ba93d5e1737))
(b 174
(k 0x47c62ad70355d272d65ac4d2f48c55d5a93cac28ed695a5e949ca4bce55d84f6db295251328c244724695334cdeaf0b)
(k 0x739ad0b49d2309781ac51330ca326c5ae6e73aa6ab9ca69a46628c6aeced494a14a4e581cb447e068986364f374a464896cdcd22aa26519224cd5e16dd)))
(b 114
(k 0x217153ec9391525c73246167295181ca52306b93a5b0d0c57da1611fa6d4525818a7c2d518a89e9acab18cb145602e7)
(b 96
(k 0xc512262a848519d2343440cc52d60284a2ae7127428fe8a8ce379815452d73a1212e474546f544910bd0950a1b0b)
(k 0xa12ae89a4e69a969da4681942dd39c8a8de3fac408eb13f90b2852e339464f89f25c053b0cacfe8aac5cf01)))))
(k 0x939475d2c463a06299ca9d97694cb55102c942639fd6228450606ab9dd3727d0d19d46dd18e6981428751b1e2686c0442d36428ce4393e86a02588264feab3758e127949a50d245232157715))))),
(b 131
(b 137
(b 162
(k 0x8f15d899ee92c65014149309ed1d17216267da4a7ea1a87913484993f4854367683)
(k 0x10b2bcb52dc8311991a1649a1a5a9068995efb09585885964af16c9347a2602aa3e1e934340f74b859f69dac62096a3eb6d07210fa2bc851ec933592242d3510b9aa4cf94651f0909b964932d61701))
(b 132
(b 175
(k 0x26e9943c29669525134c84544d817dc65051f652ccb3da2650c248ca1263a0250a8a09a974f74b26337435118d94987bb40f73d87a925a93a8cade8994282823cd26513c429b64991e7b44e9721)
(b 187
(k 0x41d6e42a192a82a3e6121420c9189942530a5d0e266da1a63942429f4478879ec9321483628fa9a91345e329911e1f48f62a928990621d378ca6a0598ca3c8344c0f77b2ca26a59f686fb)
(b 179
(k 0x598cd1d170873de528ba7e98a76f5099094ca7d93b094fb3728e043bd51e4ca123ea4347135a3bece98c82351e43bd56f4b16a639424181847d10d1d1f4787aa0d329d080c7dea84a429aa330f)
(b 183
(b 67
(k 0xbb2543d58e2b8d2831ac2edda90921415094c5ea7b02ed2cd24c91a719f61c7474bc83486328f)
(k 0x8f1ec879f61c7194247b4869682842bed09485114166e5309520e7211aa3cddea0cac51a6964e8c52451e99))
(k 0x484c2f536d374354b3a44781a50680bd47f11c5f11a328da349228f4c96a35c3c9093d7a9da2c91e7d85bbee96f7)))))
(b 162
(k 0x1328ba0c7d41d0513d41a0b1b3dcfb0638c9262754345d07131052ddb61ecc523d1924cdf7da264c83d9befb2650723)
(b 177
(k 0x106db31c24d8f390bb3d9be6b106a109350c7f7d9c64e9da8f)
(k 0x216cb035a149d9b8a18298f0152cbb12141a1623ce90fa5d90674cdc8d84450a94ba47b7dc8d6e17c4eba51b52d2114b49b1cbb82876a0a7dc6d1f50cf33f53b45dc6db)))))
(b 163
(b 141
(b 186
(b 132
(k 0x3ea7eff5fc8d48c4693b49d2f51d17b4a867d87b91c650d13b8ca8693a974942c434ff41a175b)
(b 137
(k 0x4654ef51f4591c482a4a0f7358cab6a59268f03d51f65b6a8648e92a5a6a42eb63d54b4664a83)
(k 0x20eca9d03ea454f234952752c4791952cf348d4e4bd0b49d234ec1448e7a98a4aada96f50cf41a0a92882bcd014d46314283514fe2328f284f5405262b49d1541ee0a49906851f54eff)))
(b 162
(k 0x4a53149d014151912f8ca470d13d8ea5298a0a2be4a29e1a47)
(k 0x10511b8c9ae93b54d93fd3126288c0424f11435aa7f85260b11808d98491c364fb11f092751b8ca227fc2c6aa12919fe0fb30a3c972bc3ea9c7f24e32c7)))
(b 132
(b 111
(k 0xba85c25013fc94a5ef50d78ca2685c34c110b849763e9da3fcd420d491a461b49827f94b106a59fe498fe4898369276260ada5da4ff106c106152ed29f9fea1bd4f721)
(k 0x1110faf5424f9227211a50b0ef8ca12569ea07d8c9ea670c2ad42c913662e0e287234a71f47f24e42af))
(k 0x1770523d0d3cc8331c0c25f436269fa7a29a0af5047abe12494af7a8fa4194a7da020b67d244b94348324ca72b45387cc65050cd1e49abe42d9)))
(b 159
(b 187
(b 141
(b 102
(k 0x4846b04ba495e86a4a88a8a90a3c3ed027d10491145a4a3249ae2416426fa4a7ece490a86485374955a8ca3ef5)
(k 0x5b9f46f11e262d58c9d292a927fa727ea22909befb1768495e7498e909192dd0b1ec914851e26eb77ac141f6128595a909062171912114cc249c24ff435254451ed9))
(b 146
(k 0x3ec994998e831f4bb1194998a3ebd4cb0419f52131cf58c8f51f58a85922a7)
(k 0x837ea129aa1b131bd0511960ba4af03d60b0d48a9685a5e7d82ca5397abaa5aea82a73190a71174b54a748488a12539fa9c9069a89bae4932bca72b642d9)))
(b 179
(b 137
(k 0x9bc2d0d35cf54451940441a8e4953754e025ba6a8594e84bf4435067aa1721)
(k 0x21af530a967fadc8f43c132fd97a8e5aa1ac138c930ff9794ea59061074760a1e0618ba0c51d46185065f1250d7aa16df21a1827d4361215e47a96a1a7ee98ca227a951465354c50b52cff4462ed5))
(b 91
(b 137
(k 0x4050743d2123e90c2c4291e23e42389332f1012330b41d3b6d83d63e5f11f0b90d0c88a328393985a1e9a892a3cf536d374364353)
(k 0x7a8ba90c5d0b14347e8e415391f5212662eb5a1604cc16727aa4317a986db143590aa9a04692650906b9f6de7aa434342e5f370f537d3253c3c3e87e9bf2f51d0d4850b4c94ec1))
(b 203
(b 137
(k 0x7124d6b212bc7d35d3f092c05097a9fe839f64251948616db)
(k 0x659ab374854b3d50507db6cf543ce94166e14edf7fa04510fb74853a4cff484c7121a3bd5be2726f9eaa70b79b9eb2f445213fdb661))
(b 211
(b 83
(k 0x22edb3ed0d5cc3edbe5686dab4692d4fb308fa6acdd1b1be56c3c749016f9b611edb5698aff04ccbdbea396ec10f58ca2287a1a5691e3d48f2b642d9)
(k 0x6185a5ed538ccb3d4df48437d329798b0f11982a42979ea6295aff0d6479aa8c9ead9))
(k 0x23ed93f4e90ff9095a7db7c37d219b9b3471018fa1e1b2db3f47eb5c8f1f6e98ca225bcbc29e1a878ad35cf5444c2809d22b5211f4997f96f17))))))
(b 167
(b 141
(b 187
(b 186
(k 0x20d57164f524f4346d3901ee9b2746d075b15a93a73370fe53a4e37a72cf0429f4fe93a72f3)
(k 0x49c24e857aa72a71c4611bd4531ce924e749be67c150b0e98c91e639aa9aa8a50894aa653465437abecd9))
(b 99
(k 0x29c8a8506fa1ab64295b210fd539d21066127447a4d014143690aa7356430b)
(k 0x121938d6ad23c7d24283a3a8ca1e9ca4e539b21216c9aa9cab62e48452eee8b9d2a69848585d0c5a8485ea35ab5027d8b23e84e6030542cd93d41bd264e9aa6c9ea3ec84e353)))
(b 132
(b 156
(k 0x4ca272712789ca5014d53942cfb4142be0a22f3f899f697c643e8613493222a5e9192f50d019b841c8d4d52d352b501584a18fa4cc5e2721)
(k 0x42c2855e9c829b314650f13285ea87c5cfb044e4ef55aa367d94b0d15a3891e3e88d9ec858b2629c40618c9ec712cc4d4a419025087b204ad214a10f58090685c4d6b21))
(b 146
(b 168
(k 0x8bce454e723ea04c142c2427da189cbec99a9a0a6b9c4b2ab690a7e60a6a7da631315390a264d52128ca74f5052b62ea1)
(b 156
(k 0xfb304ad0998ca530f515390833f98e498c2217134bd37314e24c95b21)
(k 0x20d4531cad09ca0cc1408e289c3ca11464997627261304a10a1ce676508931fe46fb41c845198a49844e330f1f491a2eba98b212b506f5)))
(b 137
(k 0x127137dad4af29cfd0fd56a1a08750d6a57ab5632155b8b8e297bd4227175ac0523)
(k 0x3ea0dfa86bd5014d4c7414f32bc405424c9ea8ca460a6bb4e4938288714c611f46f1235da8a7f24d0b40626e9)))))
(b 175
(b 111
(b 137
(k 0x1b6909ec479266b90e71234424d64194e47a426086b46a446903550f3524c8f84a227e94b90a1b13)
(b 132
(k 0x30a44d72853729c69076985214e4f650d0c2850e498f63fa6e809f69381fdd2909c582126711ed3b13)
(k 0xbb4eb6d093a513126a588f284db4ec14cb304415264e996608c12dcdf3ee2634cdc56c69508fe538c248874a4cdb2948d35e870f)))
(k 0x196e9415232ec830de4788f82842a848f4156e272614141a51ea10fe4a9232353b6c2429174830a2e7b5292129c691140fb47c64f650985b6d5))
(b 179
(b 132
(b 181
(k 0x1211aa966127537121809231f1093da96499425d0f53d8d20d2f54395ead)
(k 0xa8c34f54650107148a025683d9853b21119388fe86a3680a4e6ca629f85ddbc693645f2bc7f9a850a1c812ccad2346910130922499ec7f0c22d9024994234a0e43470b7849ea93a026ca1f2f))
(b 137
(k 0x21c8f5698d2f24ca721a043d1d06fd29aa28ba92a0a51c5d5af50877aa5e9a927011067a816d5af58b8a620cf54051952e8f21)
(k 0x14ea19bc04bb4854b09d9ba9660a5f0f20256906a18809eca3514bb2b68e4054397bd443dd25d96e6093527493306020fe831ecb7414a324dead7)))
(b 187
(b 141
(k 0x7a9f4435ea849d3050aa3891e5694a0a6d52dc934283db54853ebec33e1e82847bed371f55b6a9e7210f63090218491284da0a5a059eadc5d1f3ec14d027b254aa184faa7)
(k 0x832f8d674c3cfb2ec7d0f5244713d8911f5d271a1ad5))
(k 0x2150d122879daa1a4282aa63ea961f6a39ece32b4c2db274f3284147698090628d052448328448942adc3d4edf))))))))⟩,
⟨(b 172
(b 102
(b 125
(k 0x753cd23091aa606c539c3096a549d6498f642b34938ea9baae85a361750b4ddaa19b274dd4346e4691)
(b 95
(k 0x2ec912fd1314995a630b09fd846773a323250b594a1898ea489a7012aec5)
(b 85
(k 0x2d4b90f4cd0b52a5f64e99c5a99a7523691)
(b 90
(k 0x244eb3154518a66b24a4812e6efba2ada6ba6248aa51d05ad26ae6aa330b)
(k 0x5a93b01122c51235498a2a51b509760baa9668a8af3375c53142cd3534d73f454a3685a9a469a7497d8a4c6d43335ce7b)))))
(b 90
(b 182
(k 0x9edbc5ae5681d153f2ca4499aa8a925d9aa35ed34329685a92a2a8e515d69d9931b)
(b 158
(k 0x7f5b5430eb5eac664a8689c9d3759444d1275a7a8eac695bcc55e52a594b98976c085ad5cbba4a8f0b)
(b 190
(k 0x286fb3fd130e24ea443f9d60ebab99b839bb142d6868ea46a298a89a96f329295ada2da8955d49594d55449da1a370b)
(k 0xa89d49119c4b044a46a262da462a163cd128d8759d5230895492e5da3b433551b112879ab0b33d24488a92450b354e72769249a36d7))))
(b 114
(k 0x9bbf5f6890e21fa36af5432151291bcc39d3ac535425d2675844a2ddaa49ae7e93a25daa910a94291a389221198092e6ba1694a65aa3d8549ec8d35cbf16c3597e198f6fd449d667)
(b 132
(k 0x286b548ca934c35e164ba024885253eb52fccee724e85a3680a325492a58846e926749d195aa645a99a8c91a5489f3cdaecf)
(b 96
(k 0x2d2bd314286b0a26a262ad217a894b8bd5b4cd3cc75b149d23ca5010ce4b90150d4d23c6442dce2497a42d424b916ed062db69a8e87575aa239c5a6569d98311c2f9ba529fa968f9d6bd4493afd)
(b 108
(k 0x4045b51449dd64981d526bd9b9a685bb44049d1fcdefd2d28ca7aa0a92a893a970ea23ad2d7)
(b 72
(k 0x10b98a7a9bbb51150425f0223d25512d2a8a8217a759da8f1916d9ea767385857ab6a266efd0a94c54319e52b5a36a6a022b8c5325daa096d24e2d95613e473ceda33d5c4f62693a83017ebd4d7)
(k 0x2548911b7598b294051d3246299211a89255655e99eed2ae093d5d12455e99e4a98a1fc9f2ad9afd))))))))
(b 132
(b 190
(k 0xafc2ceb33cc746421d8e48a323a8e2a182ae32c92ed0f31ce733bd4a18b2b1ce74f8e250cc92fcb585a32ff1325a8ea669522ed3185835b249735d3efb)
(b 208
(k 0x57c4899e8193d49523464cf4de1663bbc12f8ca6626668ea4298ef5033c2e729396a8c952ff1273399ab4a5e5494e132bb33632fb030922751e4715a90a113395a4856391af3)
(b 184
(k 0x1430abdc5493f9230b35d2727263a925abcc19dce9b82da644dd9a4e90a4c99d0f25e922c2ff22f379cc04f5)
(b 178
(k 0x29d923896a6bbec4ba166b8b693a643aa6e9c9d68188e4fa1619b5f245aecf)
(k 0x2875f3ac2bf0b5d8ea4f99e66a8663bbc4cbd4f304390d4937a320635390e995d89933c6d45d2e127a496a92a6466b3c53b1cb701)))))
(b 162
(b 166
(b 208
(b 114
(k 0x1271ac8722cfb29cc5)
(b 123
(k 0x15f464ef4bc6390a53b149118e9badead9f6b199ea5a8ef31f650abea5823a7cf321d125894e0d6ab22c6f1fc6329c2feff4dd7a4299ea4abe532c4eb27)
(k 0x62becf30c72f53e799235729c89abe1324311e4e7d8ab31de68c8ce5392214b36adabd3ed2f254a68915724656a398a3165e8ca76ef)))
(b 168
(k 0x1d65e9143d4708989942489562acfe2932743c8699313284b75f4745ea5e668cd87889324b52f6273b)
(b 213
(k 0x1b486891fc9d01ea559a5093b5e9a67503aaf4c72c72a3342386621b1ccf2acbdb68898ea7c0494ad7c8944ca1638952257af30955e8fe6784dd7acd35972224f35d93a5396291)
(k 0x58cf36693e94a76779bc52ed2949df6d044af6761569f4659a77976604cd31cbbaf92743cef19a78aacb122c5b112bb475232f))))
(b 190
(b 114
(k 0x113234643350c933ec8b2a42869338bccc5)
(b 60
(k 0x898993ec93ccb92440c989e354b449423aaf439e4e799a63ecf327ce248b344bd1d3f9d6239a6c5)
(k 0x951949f2747d2843cc868921c2ac668ea8a2d926127651ec8b2fc576684b1d46716c9144a3c3350e2397e3388916d87b35452fcc938887db531515526b)))
(b 208
(k 0x326da433cc62b02a28bd79922b694cbb093b24a655d24c762444e5eed2c469a8648a26a49e60fec5214cf669dea717a2d24719c535594e0a6fba29620da9915297a1a912f57719)
(b 184
(k 0x179315713cd994041fca731e02629e6ed)
(b 158
k0
(b 160
(k 0x22602bd3146331c932ecb112780a7648d242927f93b12a1891d24a94bd3b628cd624895e5312ed22a71634debea3a46b88fea4a4a25eb291d312ee7719)
(k 0xca96c80866a445b2985e5d9a64f96263a1c868629fd31244bbc49423aa8acca9219c91b284ce55492d916a7)))))))
(b 102
(b 91
(k 0xdac51198f9ce85087b14b58580d2632db14532fde28f0da8c8ea5f885c6c6d759521b4bb2a51b91a644ddfa24efd3cd1b91a0655c53515032229b4ccbb2067ea6ecd75a02cf)
(b 208
(k 0x43537858eaef255172154349c6495293a166bbec2a5f66799af3054d14cd7882a5e65b3ed0b638799fd0b428b7c2d5131532ff21619afb6b932338235f723a287b19d7719)
(b 181
(k 0x75c0cf3075c0d8a165a2b1e02459e74107fc0e72a19a650c74799fe50862c451b50e46f1)
(b 82
(b 184
(k 0x1fa75185b0aaaa4aaf0b0e79bc045a99a8fac250bcc4cdfe8199a73a1e3e942c5)
(b 160
(k 0x85ce54151451602629e685a930f0f366916eb10b5f82eb3489798bf14c7d62c8c188c6589726299b19)
(k 0x246fb3cd0b0f364a16ff216eb0efcaa4e80a62859ae459e7414644df2a18f6d3cd0b2da0245a32fd)))
(b 73
(k 0x39dfa89284ff464ef50c9da329ba1e63a3b011377eae242a6644a8ea0a3af30a978a228e8f2819ce5084c90c7ea4644a2673d94a122c4cd3250bc6bf0b0f25493213781aa55f77942c5)
(b 64
(b 217
(b 166
(k 0x549ec8b21c9d234791d4224a97599a5dad23c9a448d194c8ea3c99aef021b1eda95)
(k 0xbb0f235333fc48e5ea1c6425e1e7f8526465d85a5e265d7110ff63a027383acbc952a532226992a48d39cce679e741))
(k 0x1274056f1e543464d327489234ef))
(k 0x80a6519234d3334ef)))))))
(b 157
(b 182
(k 0x5b2ed1b1b47f4ec97976fd23c86a728d84990e388f645a446d19d76f12168d9369297a9790d22d2f46d7729)
(b 82
(b 198
(k 0x8b19a11d7e90c8b4d8c6479e23c562c50fd3c4ba389624890a26f114a5452257a67bcc43d3355cc78e8d6989630b)
(k 0x16d7ea5278da51d1da7e8bc8b045bf511b69e6b0ae27896255a62a4a3a8591c42e3ad185863a754c5dab483cc5711d0b19e46528f))
(b 72
(b 190
(k 0xc531d2724d0b5b43cce24d9224bd547892e23abe4f87faa58a44cc7515e769)
(k 0xafce51709ba1a875d92f41524b49da339e608548d8b698b843da4ed4c50b5554948bc449eda799762a297087a8aed22fd))
(b 92
(k 0x79a3cbb11d3397622e8f2f49179ce49f25c4da162af0b4793f29)
(k 0x1126731c872c43ccff949812edfa8896212ebd31c890ff3cccebb14e820b6b14a4bbb490c8f129639625d82da7c85aecb1314f314c91a091e1164f93ac726c8f314bb0f1a29365da46d257)))))
(b 167
(b 82
(b 198
(k 0xa090c18b1d42c66339ae379329b24cbf087c2e3a23926b4b126ba328f05bb6a8aa0a3a18afd475411bc86c70c542a16605fab1)
(k 0x35e3a9b2aa16d9b962475569a94bf4a6c654140488a5204726c3314edb4d2ad292c5fa6ba836905b5168ed0d45466528f))
(b 92
(k 0x13b35d1923c6726cbb45c504da506768ba9a1ce6d85a3a4fce419e863695206f9c88f654753729)
(b 87
(k 0xfd0f3b497e2da825740433a824f8a623939554f35da021b4bb31ed2432224b9e2a69ae2eca9624975a4c95065224f3b42c6d079af6d2639774d7e9ac28abda6a024a54d5d91f19)
(k 0x2a5273149f404711ce4c8e263d540cea9638a6589ce508e34118e629524793e38da44fa1719))))
(b 177
(b 92
(k 0x15f7391e79c45414644790b9ca829d9768c9394046714d1948bc423dda799e329)
(k 0xfec53b50347541097b9d1d9c9db0146448cd34c8fe8f8e2859f642922fd17e8096ab49a618d2f2a58a5885dcbd2244e32f1))
(k 0x202f126d4d33d0342c89a169c9daa1a3681a020b7231b5f6bb)))))))),
(b 134
(b 100
(b 162
(b 126
(k 0x22aa12cc539f690a8a1fc9d1d42e8ce30a2471204fb8a9ceb5)
(k 0x112a947cfb39c752749105d2cd123a93a5649d4440e6225593b1f4898e91d444485251e671d45329d6b48e2a8890a2d6b57d93a5083aa223914195a427ea263f270c77eab28885abf5f653a4319))
(b 152
(k 0x44b941354fc550363863984d590a224d94ea93ec9106ac448326c9f2763e7d80eb116e9371f1dca727d5913afb9081bceb211fc9f13e279ba4d921378ff351213a89e238fe798391754e4fc462ab5)
(b 166
(k 0xf71568ad427e128a83f8eeb54e95657c14859a2638fe334b527414d6a20d9a8297e891d62aff)
(k 0xa901d612af23d218a91a919523f82bf1f8aad4a948e22d508acd4b31fd6a15f1547de6444ab489f61414c48f1fceab5284a92461705))))
(b 110
(b 103
(k 0x1fa7f8a94e85bfc10b57916dd27d011cd12375014ea3e53c152304ec160241a06107354862ae32229e9118aa0af5)
(b 111
(k 0x11529c266733fe0227b1f455eb113740fe9d3fcf52ae2a4dbf4344ff4eabc29ca639a6a1dc7f29d3a6e95647823ca6358fedd27d5f05)
(k 0x19c734690a45bd4493fc7a91e848e64d92e5384ae5288c041252e9a95f15424f57fa24e7)))
(b 120
(b 103
(b 166
(k 0x814bc144b9123d9364188145b046138c454834ba02339ea9d06693a7ac54dd21906918a645a4a7f)
(k 0xe6f50e380a32a09ba918087213ea828ca3e77a06e33366a9709f7aa528b0224439ac05414b91e3fafa4847323c9f4e84ec2c9f45a4705))
(k 0x19cfe53b342b27aa466eaacfe5f82760a7fafd234b81ea532cb0516a1))
(b 155
(b 111
(k 0x4241f4fe6ac0419d82fd3b40cf013f4fe39bd44d50127cfe27445642849fa8da7e7527d5f05)
(k 0x82cd419d236a847c75ea913f4ff274bf304af09d85a027a88f3d4732027a9fe479fd5615790c2d0127cf546cff1fc8f6084ec049f3455ea1))
(k 0x94b74c1424112b557a6a6093a6a84c4f3448eaaf2adbb05464ff0895788caacc10b23d93e47c14e35084454e3d9fa7f1ea6723c416023d9da7eabd6afb)))))
(b 144
(b 106
(b 147
(b 110
(k 0x8aa1256a0aa94ad0b09ac5d21769ca65a027aa0a079ca6df2b214194494d6573342c55666a69a25bcd194a869ad6e1289)
(k 0x8d1a4a9485111351ecbf4493699953310f690a2214324c3f1ed1262c56127aa8c212751ed8a12b8a8d3094fd1f388ed212694447b549eaad046afcf90d3152adda829a2c7))
(b 162
(b 119
(k 0x45c494ae2389d224479121a52645b4e52ad1fc292a32b8d25f891a3e4afb1258fa5e8da46e7)
(k 0x11f11afb1a4225462d4692cdce509530131c47d2545c24f6f89ca53d2fd122cd6a7399a5091308bb54b7a4e2645ca4c72cd520e29323c893f4a920e5493b49c89d2d5b69a7e7eca4d2ad))
(b 172
(b 174
(b 175
(k 0x16a1c9434b314a1a6234e4a286269d127698d25a9d424efd89a9eaca4a4c6560f347c568689)
(k 0x12b44bcca3314584694c525a598a9fa46296f350d3f95ab42deb51a5432a5e62de98a934b069448ea69a872b48d5a62a3715256257252d4695694962bec2b56a5093a46a26e7))
(k 0xad599ce888c5214b31c4a928489494f30f6a18d2299aa59ab652cb2521d4b32b4693156a639567282d4f689c9ca5859f6fd))
(b 132
(k 0x93a028aca41d48956c440ea46c55460a4cd56a757394254889043a862a449c53f0ea9b48c0df4b0a53a2492b49d3d3ed4b44b4c448710a7134391634aa55b09)
(b 122
(b 105
(k 0xaaca4b107b24d6b150931a4e212594a6a8a9a5a659839b4d122529d21c8954c244a53a548734494238c8c2249325c731dda65096a598949ec2ea24971cd5341)
(k 0x11d2152344410a9b2858aa583ac554b5ab9c24284ad4a948d418a88d7ca02b3))
(k 0x143848c254b4cd12847d8226530956b14e7))))))
(b 178
(b 100
(k 0x2a55a18a891947f2b63ef54553339d0b384d5090a5b1352523225826293370b4497)
(b 105
(k 0x17ed522c149a2bd529494e345516a7344126d33d51326ce148c892a423da63888295d367aca4e339b2c115964e9a63a9c6448509a6cb384e313475224d297)
(k 0x5acb523344449060a745b2c7f2fd8a68844d6acb29ca9224d1262e185a3c559da1a4b51fca122c93304486b69aaac9b6592e182d13d50548d4ee7)))
(b 166
(b 162
(k 0x893ed272144e96a339226995234a0a5fab4c711f8ba125599a8093a1072928c9d3ed6ab3)
(k 0x14671b449689d5a95266a4615289274ad3358e86accdb033b1e82969c62827f4b4e345837c14a131c5198e7f3153a112628fe48ca4db284c72a646a7))
(b 162
(k 0x202e731c2cd5a0a4c9d6683356527398e70a2c731295688f53949598fe63c14549128b84eafd1738d8a0eb495a891b84b5274e72a566a3)
(b 122
(b 190
(b 88
(k 0x2429893683ad4a934c0d30b3456a549052141a5528f2958afb023cfe69559824557f525135ab9c1f285449020cc53344835a952b3)
(k 0x1dd5a9b23ca909d599564da465490e68a6a7f19c47982549230ea24912828b291b4ce10654eaa49b5696697))
(k 0x1646934ca5304b3224a912e16ae72cd1f2b4fb045cd56a4bc55da7188f0e64998297494b12ce131d4c439d5a3b8e759a4a13147c2c95a269192ee72ce1305))
(b 158
(k 0x38452d565994ea09828e9a28b1cce324211ee109d47916d59486aca55939e821668fa52e1504e308f304a1739527d84d2247556b566a97)
(k 0x519125ab04226664ba1a10a8916ca919cbf25e52e147485a36256a193b2112c9b949f616a9d73c1438e3a4b9c2048b9d012858286a8e8211651a463fb04c523c22566e10ad4998e59b8e52d1)))))))
(b 132
(b 158
(b 178
(k 0x14eb5069539528c845a9c852aca9284c185a3c498ce4593634d2947d3f4140c2a14da2d1e55846e164544cfb2244a4d29d9e71538d2ead)
(b 172
(k 0xb12b47b08aa2d6a13b155698254956cb3d4a731cac8858ff159aa1a5f8e677854c6caca6a5fc54f53bd168f)
(b 94
(k 0x25a8a9966710b479c2659828c9c68b1fc549a67098a718fe0fb839a48d47a74669627d859314b134ce1204912249d304bf479423d91508937b4c8b26ca90694e8decb38d5b35)
(k 0x284ad0f9539824d952408c52a4c155a3cb5))))
(b 162
(b 106
(b 105
(b 103
(k 0x11c8b1a4ac8d20d24709c5b15e52930532b811d1d8a94d41089298d3298991687)
(k 0x274238aa1c8f1d48522d3f48c891131a56a83942919c411543a7475214d216d8aa4a8f94c6f4153d1851238916d3))
(k 0x893ed1d1a44f5525184751ea9534b57dc64e71d45262a949425490a16a75285cf010a33e8d2668524a6d30174fecd8aa8c8d449de509521a41f652a91b44d274d32148d2524686637a258e9f))
(b 98
(b 100
(k 0x8b3fa128ca1d0552421e9284d0419d1fa4c446696a5498e21ccd22519204c52a63e117491024898a44a1ca94662b5918a0c12c9f47f204891d43aa2d6a488ac99d111cc8b5255329)
(k 0xab3fa148e99c8f31c39c8543919638fe47a22a4a0a1c6a4ab47381953a44aa4ab38d5a6097f6d31d2514956c66528b))
(k 0x4f58a73a2cad24c872c47d8ce88a32156a1067ac95645aa652a3)))
(k 0xb507fa1c9b6694f292250542cbf0ff50b9c8d08b54a465faaa4684499e822529f82b1c21e428891e8c89f23ca714ead948ce44425ca756ca48b1ddc6cb)))
(b 131
k0
(b 162
(b 155
(k 0x14b244ad2749f95a66bfc95aa280a5e8993a0cefd445052bd3eb5)
(b 165
(k 0x25e95ad52512b849132752b5a90250a7c1029f54a4a3481a6bf3b4ad6a55ab4d1)
(b 180
(k 0x54bf49d089669528b07d4f93a5491aaf021d5ee1449025496a48817512cd204a94f8a1225a2a309f44d4633889204b5115254597e49447c4cbf22d5ead)
(k 0xa3234a91cc9f3fd1356cbf22623a0a389c234a4a518a7106828e69f28c695497ead))))
(b 147
(k 0x47a2f2941511424aea2e558446124ba2444a74ab56ca95984e9a50922cab2055b15)
(k 0x2369e8b51a48d44e2a9d15e53af249a12fb1f6969624891d4451b425ce296a11163395eb58ab2c8a9625794e6384ec5509224c729cbf44d5b05)))))))⟩⟩⟩,
⟨⟨⟨(b 122
(b 106
(b 103
(k 0x229c6269302d8e2538994e872847925c7d22c8d)
(b 131
(k 0x469c44291634a8467090a1c973881bd3b1321497414d2ad0ad43a7a8894a19cf37d92e90a0a3b82855b093d52119cde4651689)
(k 0x58a34712b444ce253a4e358fa7290a56a24e70898def78a9ce3491a06342a12532346970a848987ba741bdee9322ca78aa0e77829c8b19cea8cbdd1ab5)))
(b 105
(b 131
(b 94
(k 0xfb34d2ca12971b11b8b9ee9483dc54e982a267d91445d8a42cd24489abb42cc86366f)
(b 86
(k 0x7b9a696379291be3685c4c46cd28591254a628481ba3e52fb)
(k 0xd2ed4e9ec06e7b17c9184a5244942a30d29084a4d26728df63788aca40b75d94a6f1b485da8f1191ecf37d8370698595244c262622b3746c63485da93)))
(b 103
(b 71
(k 0xb68c31b2370b54d273ec4862e9fa4ef70f7479024990e7dbfc1d25b1cd261862dbfd1e08e2d94d4d439221152f13)
(k 0x9b829d1f213b5093d8e64392223c877a92e5b021c5b408f713299da3092ea107b915f6309da1db3529c531cc87112388da308e72106d22c5ce925e2693))
(k 0x1eb490e7a4876a4c8f4848718a909ce978a88dc84f539c4854e7aa32c59198c4556a70824df679c8d8a20ae725cfb3b4692427d9da93859c421c975094e488973eca76296ae3)))
(b 111
(b 102
(k 0x10b5086789854c25ee73884a42a938cb67b0a9a35ee85244ef)
(k 0x50c4ca9484850f648a264091a5090e54ac41437bc550a89a16216593d4e20b71b5483dcb27114c77214c545c91509de8b18a4890a3dc75315133cce2779521f719405113a4ef3d5174a4ce93))
(b 103
(b 99
(k 0x8729c4c61175053b4a722c06976a26e12458611b2e8da69204713a48762a3c46d19404e962845d16539d2c5848298f716ca31b54e2386922d2e3eb1642899da7b)
(b 92
(k 0xc57d94e8f14e309c21792e33916489da7b2341f7353391238922709d313)
(k 0x121539ec8908c9ee6a8ea0aa087d9ed139091a8f04bc6d4e3e8f7090bddc285a327da0b1b44c9147982691c40fa875191605b618d3190699490e61b151ef5)))
(b 108
(k 0x29439d463c90b405214e9ded3214a70919c4a54291e53b14848b29098a0ba872048d1f54676a84628908cf0b0cf1b3147376a32438e72354e91)
(k 0x2247524e3685b4ce71f4ff28428c8f42c8569885a85c27f88b23d8aa51225091b12e3d9cea48aa51a53150f70721234b8cef6291aa7))))))
(b 118
(b 162
(b 179
(b 103
(k 0x132672b4af11933a3c4651e80922508e213f29bfd5a870c277902498a60c3174c851c84d3534993bd0e83)
(k 0x13ab769c6ca32b4ff0af4c60247906509fe93922990675192246902184912047111c184d283485325b95ab5))
(k 0x45d7e71c8c23d8a8c847a94992bc1a542bf8db4cb5047cc2a92d51a83ab6628c55f9c6f705ac063e404b728e36569851a60ee72464c9021175fdb47d4854223cfb26552ff12352a5e5a95e5f96eef))
(b 186
(b 103
(b 90
(k 0x2932352d3707b30bfc7fa923ecf64994646bdc8888ab3a6e518f6e11198d9c313)
(k 0x1422996a871f4a70e293234638d2468694c90e49a0c2988724c8d1f49e18e8d2fa8c0b687298ff3e87d184692f94e7b))
(b 131
(k 0x13252b041d4918da164ca3cc520c8d88f1bc8324ea209e852bdce4693251a847d)
(k 0x16b0b385133ec3151e4c862d0c9939d5a3e8f746d0b3fce7265135082ff02c524499395133dce3230a13dd6a2ca464ca344c814d26a3264692856a4794ac1)))
(b 178
(b 90
(k 0x18a91a26fb4e4f749ca12467f9326281a53ab7294af24ca969c6c31692ad8e2699e6e10915f830a9d32498a57088d44d52ef)
(b 106
(k 0x1c2790f34991a898d6b510525a84d3)
(b 99
(k 0x10945907492fc974349304ba14ae3a4bf458d6348fc3862e859ee7fa366f)
(k 0x53b14b534c29d32829da1f8de6917c8b045b155a3e97e46b6c3855a5a94e4694669a145a8de0b589beca7226ef86811e26b57497e93))))
(b 194
(b 174
(k 0x46adca35c4315270d07d5198e4996e568ee3da1c2654e518709c55a9389bc4cef42d6a39d0b384d3509bc779c2859a6182a5ad4e18d8b52b4a329dce5f0a6508d64591a778a170952498faaf)
(k 0xeec0cd487544a7434aea6e8989bbed1342ce59a9c286a3c1dcf6639c689a6e1a71b2a4991f4e1ae97c898d2779c246abc226b542e02939b68b9f60bed33850b4dc6f5c47da1637cd4bf45e36ed))
(b 106
(k 0x2271729c990998991aef1ee699c21328999ce177c74539f65abe43e54d4dd6a549de85a461d5391ada67089934c69234a93854309)
(b 90
(k 0x1f6d349c2b35186a8a949f31b107629c22265528c18ef7b4a46fb3a5522b2fb44ce5384e945d0b28499295a6264a52267b8d649a1aa9245df19)
(k 0x86c6c6293256946938a5d35375a92338cd345d4309)))))))
(b 158
(b 90
(b 163
(b 103
(k 0x94d452725e18f4b42ea2a2a231511a22b5d436a2a0a8a5466b1b27a4b9023091b21)
(k 0x2b5a6fb086cf5354842274b4654f34ab5176994f1b284908ad52ca74851258825e6b5185894add352b545446364bd294d58b15))
(b 147
(k 0x8dc15174c446e2e85a3290a2294a26d31c445cf3a5ab648886c5d298dad6086a74cf5146e171511346d2ec0a6285a427c922a9)
(b 155
(k 0x13585a5e48ab6b5a53150c182a1a85a6256c6d21)
(k 0xc2ad3350545ce5484a1244a90a15b98a8ba628c92279a6e409828987ca52b7245113ec991228ba6ead3045b294b12a5a71b14238a0e4c49145c4bab288a831b485a6899530b))))
(b 94
(b 155
(k 0x26e89a0e97a826f23e8994985a3731137489ef21)
(b 163
(k 0x18f21444b12dca12b413d37b4c715694e62893b1c7b4455260d4477)
(b 147
(k 0x2a696b5c4d1147d2f15382a6294c6c2a26f69a1a88a42a69530b111a8a62262b748511294b16988546888ab55317)
(k 0x2b499284b724466aa48b98a489522b51102b5226fa8c5ca94a52169c6c45d4211537cdc545231b4e4c7435213eda70b))))
(b 194
(k 0xc52dc6d39d29244432368ba16899224f)
(k 0x3864e8da344351393a6ea4a2f150a9c4cf72fa8a7ca32869ce31a17414a48a95a85a3654a2670c44e309e54a26718de62a16738861c2a93145495a62bdd0b39cb721))))
(b 106
(b 174
(b 159
(k 0x2955b10a52a9654885a9d32691328ba0a669eebf28c548ce3696a3e81ea6d8c99d325bc4c53a021cf3534cf73aa8654a462df2f44ce728cf7215177096e8d)
(b 103
(k 0x1132650b0711b4898993222f13224694dd0ead0451a55a5291ae1)
(b 131
(b 95
(k 0x1b489184711bc6b42c771d51940421d5a89a0317)
(b 87
(k 0x3cce148c51ab6a5c4c28ed682a471b1e656a26669c3170ea3791a5f9eaf7)
(k 0x21c493346124c75024ca6ad3892e3a94b0b2468597e509e6499e442a2eb58ea7b8c206f23d2cc71acb14e8f22fd423b863c6d1a69)))
(b 89
(k 0x44cce4cb9c414a71f48b44d6a44bdd232965894251ad63b8ce3eab6388491c512e1)
(k 0x89334b50f7429a434891a64551d59a7b889a1c751556b07044ebe997396a8ca023aab644c69709e616a6944d237b843ad51348d312661671)))))
(b 182
(k 0x54d5f69a9b133fc47626f748c1536d899ef1719a4ca5e1331d4c626ef)
(b 168
(k 0x8e139414f5394384cb9d173be936d03be935f4162646e5331)
(k 0xa9234871d452475478d321467469de3788f224b543adc548ce89833d24274c489ada7b9fe8da4e4794883c54ff2a441d327ba36292f75355244c4d0ead))))
k0)))),
(b 100
(b 144
(k 0x18eff40ce725d112e5692bd0d5248898e2228131dfe79a1607f5aa04891649549a5e86b4463a52a6ad29aa228c972089a2653574cc4cda22f95b4d4bd27091fe4f98e8ca523fa6681972fd)
(b 179
(b 92
(k 0x8f08923ca663a672911f0925c2056a2ae4d38a4e7f91e9792a184c941d12d1)
(k 0x169a29ce892c4fd4252926c7f23c44abd1907144ad2379413f5193fb1c12947a9a9f9596a27dde79a4e569090955791e6704088a5b29a1c516ae78a9a27b4d59d378eb4512f5))
(b 116
(k 0x3f41d53e318de3f9fac71fa9b17c970331bcce4b83ca4cb94d529849ea8f1127391a3d8f23fa523bdea0eab52547911177a0e7fa2526d1)
(b 193
(k 0x4dd12a2c8c3f5624493668b9c1952bb491268b8431d325accc4258ea2a6e5c926688fd464e1345eaef)
(k 0x47509246f544488a3ca0a1a7ab441950e338be3f9fa2987f4d89495d1e23b091fd31504f50939aa830768d2c3f8be21d8e5c96218e874a49b19c3d61237936fda592e99)))))
(b 82
(b 190
(b 96
(b 88
(k 0x15e470cd311bcdd0339c9a26923a1e661174c523922348deb9)
(k 0x4e5fadd25ced081b148e4f92b3fe9e3ce463ce7285d348f0f31788e89a32489c28598aa5a5e18af36e97f653443fde6af92270a163cd0b478adbce72629a31d))
(b 123
(k 0x49dfa44de681d6c24ef589d2c8c9e673a064fad4238ea7491e8ca4eff)
(b 87
(k 0x3d55e379fe2392e432ac8f0dd859ce7f8d6708ce6293e6892e330f34693e459724c93a919fe5a94c0b69f7a8af859c2629febf)
(k 0x9f0bc71638558cc99479a3332d46e9a2749fe8591e2168f374e1314d127c661a29f3fd0b23cc55f9942164c8b662a3cb55793a688abc753e53))))
(b 166
(k 0x79ae7328ea329b25c9f048e65369ab9c239e610d8a3fc44b15ba8ca6a58abc2c31d669329a98a335ba17cc643826c8e9f5f962c70299bd124f5de8e893c4d192c59af5)
(b 178
(b 155
(k 0xb1bb53d85cacb559d2341d2f3340cdc1a7d5b384c542e6f03)
(k 0x1db033fd0b099c0ddb61089469de4d99a92ae47990eb4a929e93297903769bb45066d6dc23b4cd66d8b4acdd28ad1819e26284da4eabbb6161ba9b21c97345ff37))
(b 184
(k 0x73c1c97099a3ce785bb43b4dd579562392624d8e778be0dd9b98e5c9cf0b3153643ce44dc534f97276b44f5)
(k 0x4e51913981ac50b22c533747fad28c91e85a926e88f768e741d2f353d54d23283843bd4d18997e76814d12ed31cbf34616f1)))))
(b 190
(b 88
(b 96
(b 72
(k 0x296e15a52b3fd0b05d5489a42895b754b3150b5ca0e25087348ce384f319d722392415e5cc24ae91)
(k 0x8e3089427d122586c5313a0dc643493a438de2f04f25c474490e4321207a89094611951e1a88e57))
(b 103
(k 0x15e6692a329ea5691c2259257b1c194570dd5e338d24384f8baaf21d9a6b0ad4e84509449448d266a3c2150e328c24e8cebb)
(b 54
(b 92
(k 0xe2d12ed2b1e4cd3fc3cd5e68a24992162095a8391241d0b49d767f99ab5)
(b 87
(k 0x27c3cd9aaf2b44d124d12fc852e45a9a6648822597e5b)
(k 0xcd1332ee5662a16558a5a1637569fe6685a55e43464f55a9d42b58e4a91e5a9133fd0342d769d10e2d2bf2d53e4a9724b84f9c4b52655e6b)))
(b 75
(k 0x48a24b52b49d24c3706e43b1cdd25c10f4b84a622b52e6e9ac4f92e1b99a8f09344d5a05e6f4247516a934f91e4bb4468a1629819a156a629fe5782355e373448652d0b3fc9721d26bb)
(k 0x688ca178a69f13e8f24c972ac9509f24d6a448cebb2ae4a870b1cca13331e129f358931acb5568a59946b113358ea81a16b55da34cd)))))
(b 94
(b 92
(k 0xcd3a437512669acff15ad105976932bb)
(b 72
(k 0x990c937c4cad26c535e6207694cc752b486dd1277ea329aa0e4c93e7984fd35fecd)
(k 0x2da64dd0ec4b2ac9b0cd3d8b62b8dea08cc449366891ebf023a25ba33413124c5245363a95a2a5131eced26d76688de43)))
(b 106
(b 72
(k 0x4c99c4727c6f0bb1ba1c06e37da50e6ea728ce543fce16692297bc4bf2262af2352d13b4a33351123a8334de9121c19d7e8923caa12a931d49f1bce213ecd1bd525b)
(b 92
(k 0x67424ad0a591eca9b3b416b277699a4c8f6bb0669d44a0c3651c47b1e5451b89acc5091e71d3385499ce12da3c479574e53385a2286a12dd)
(b 87
(k 0x464a62f2ca91bd5350ce299ba2393643136379ba1ea6f44c8f2997e911762b9d27688e298574786f6e97e44dea5b)
(k 0x8723c9b1364692a4795cf512b9791e10b47c65da217576e85aa1c95244996697e75))))
(k 0x1137a86b668de9ca7c66aaa5f8de8ca6caba5e43aca49ccd21c7b0cc6fa6a6abb3742d926123131eca93fd766387ac4cff3b414d564c9265b4797ef1))))
(b 91
(b 106
(b 72
(k 0x27283a5f5b10344d9a97bbd0b1768b3743cd9a9ea5f1112e8990e85bc44365e45a0e3bd9a5f9bb350b945a2644d2345d336692b48c14f2aef4cd2722e5efd)
(b 92
(k 0x29bb4bb3749b119299ba4dcbc26e3944dde449bacd)
(k 0x162ef42c8384951eef2c65e7696a40d9a6ea167526c1ea2922cdd1987b3d48b26c860ed7e1517e95c8f50519095898625c91666a0e76bd4a689)))
(b 94
(k 0x6f2fccd1236697eb93f4dd05fc251295a164cb9c66a26379da44926859ba19ab123cd13766b0d)
(k 0x12f4fbd49b39c872e43b51e3f4cd10b24c9eed5d9a25fbc439d76478b6688d24d835a6d7212f77a46fd23cd17a827ce25ab44872ed268b)))
(b 181
(b 106
(b 87
(k 0x4246299afd2a52525c8741ced0674b84fbfcef3867227d11849ea6293342dda5b)
(k 0x4a91e2f11a5492a47a126e95c9b08f254ed709e64f8a63b53621c6f3755a45976933f4b4a8243a72978cd21de24bd39424bf22cdd9a88b3cdfa6b))
(k 0x13cbb21c6b3d427d0d2acf533bf4d1176688c7584b950456a4cf58e868a4c8f26e2219af52ec8749d0d2e5fa8b17e76a5e66889334ad2ed260ce9b24c4c99a569acd15c9093b5413f52f4961a97))
(b 64
(b 208
(k 0x1398898e7aa7c589135d98e6697e499daf10f34499a24d0b2ecff334f3375039b844a7ccd2edce2d30944ccd3b61a97)
(b 106
(k 0x11e4a95cf50953c8d25a9524c97693066aa48b1e682133091e66a2a48b889ac266993feae979de26eef66885b4d2b3ccff4a9d43b61697909465133b66a7a9394350b44cf53768224ce93762289)
(k 0x4de12b0a5d49505194e4ed1e67fa06669dea2c44f51fe859768996a68a5ef1)))
(k 0x872ac39cd617713334ef7a9ba27d8e5f9726709f4da1a5da32b09a2127899de979e6fd345ea0ce3a8d69f2eca921d8e5ca2c0f34da25fe779c21acb126cbb73a3213566ac4893bd19344bb26e1a97)))))))⟩,
⟨(b 134
(b 111
(b 85
(b 180
(b 66
(k 0x1ea7f28463444af244799dea726aa594e8bacea3a5ea9)
(k 0x4354e238cef505fd8622a09418686e9a9a26f1354694e68a1a54aec524d1b4a165f926354bb9a9ca449fc03b37a35aa2e8c63aa267f9ca44926af))
(k 0x1eb4b4043d4de53a263e9daa59fc45dea1056dbd5013f8c7310bb84a8a7f882cc60221b0544d171f4d57aaa4e50f5516267db8c89a5e7d9c6829aa27f474bd094453b50d05495eaef))
(b 100
(k 0x8693e2a54a9c37b54d10a18a906a288aa1c756a8ee7f030c5c6383a7e147869855f4bdde0fa44c3552718fb2a4794fcfef5)
(b 80
(b 97
(k 0x11510724a86989ce8fa7af54a535504af)
(k 0x7f29489234af1412be2a989ea76a9c930f2449261fcc1344f53ed4a6a8999fcc15098457ce3508fe4698291017d76898288e53a2e419427f9824bdea024a24fabb3d5aaa9))
(k 0x17e9d2ac18cfa498f212f3a87546c547ab04e34888d404f505d43a9d52cf))))
(b 103
(b 141
(b 162
(k 0x414a71f46107d4e94e929238290e1070d49515a591c48e0a3ea3a88a0e8b9cc97892c150a5188a3091653a24ff)
(k 0x13b82a244c5116ca0c1fd1a3d912439062fb5410ed523946448f649e16a710593a1684a2abb))
(k 0x617a9f5011768a94252c7d285aaaf2f653a3677976418a89bca521e2a123131bc8b1f5eb0d1121238895ea73b50b8a98224e5f2eca130602f3))
(b 99
(b 85
(k 0x1ea8921648a7e8b9fe3e9e7150bee306f8aa12808a1b6d3f45dea1aa792245f3455eb305f8aa2e56cff42ca76d879c550b689fc8d)
(b 110
(k 0x424e636bcc5f03ec5daa84abcf52021f511504d96aa622f8ee7aafc0fb4ed0d122e8b224a16db12f8d8e68590b368ba1f53a409154047d20cf20da7d29c9d080a2b497aafd12d1)
(b 100
(k 0x11a79a45171cc29ca684a2ebf0891fdea84a2a46b6c8394e5fa226c9f6d1)
(k 0x296f51158093148d157aa1246b6d413cc26349455412353d7aafc6d94e46912af2a27aa32a08e70893f8bf51274af42e2ad1))))
(k 0x1410d2318de4395648d1a222f54251559b6cc1091c549d225b6608a52fc3ba8d171a20fee51ccd9528be57a15de91))))
(b 141
(b 162
(b 110
(b 103
(k 0x224a320c613544f60e98a324251945e927b106b18e6cf14348df66694e8d)
(k 0x27a3d99aff27ab691a7d99a11731d1585594d523466c569206dad8c27fa841ee469490a3989236ab4308da398f631a757e89))
(b 102
(k 0x10a34a8491070a36f2790674fcfe3184699e0eb523a17e7f5266255a12a29060f6e72b4c6891125abbc468de34a3223aa35256520d191519190f2523898a4a8c9eca3a3512a9)
(b 126
(k 0x495427b0fe77cbc0dead28ca527512bf33cfb)
(b 106
(b 182
(k 0x1f6a9335313bcd30a966a867d94b699df25)
(b 206
(k 0xcd105468c6699564ead4a126223a2a92aa44c5095fa8a92866916478a8ce0ce23c8d2f495092ae0a89)
(k 0x4f5252fc3fd7ea2a0a277052fd1d2ae7a2028a91e4a0a705112bf496632917997ada33cbf45e6309)))
(k 0x3bc469f697a0ab533ccd131828964f4fb4650e86a12a9)))))
(b 126
(k 0x17ead919da893bc8c84ce32ef48d076c9da67a449d085c65113b4c61197f9ecfb48ca3214fe2fd0b3fd113b566a107dc94b38c847c64bf13b77a52d956a127680d319a59131546d3ad3)
(b 158
(b 180
(b 90
(k 0x34aa4b53ccbf14b5096a5d24454a928b9428697e5abe42149d34a2e54922d30a1c655e6aab643a1a0ced5a49e61c3614c54356d3b52d7e89)
(k 0x222b3355512c45496a448a669abc1a55a48847354d34156a1713dd2d52bb))
(b 174
(k 0x6cc1d312251b09d8dacc23e32d30399f2af4d4d66a9761f2e1414893cd4956d1ea9)
(k 0x10d45d314650734c296d38daba43505575527da0ebb12954a662d50508f509530793a2e2324293a88962d31e4b52447f2ccb89f2a08fe88aa636d5)))
(b 174
(b 114
(k 0x246328d3e424632d3384cd48c3d9c27c93aada46a9)
(b 106
(b 103
(k 0x53a7a7dc65413cc97a4f0556c3be3698a4ea1a2ee133ca4ab62b91a5399f2308f2ba165687ca328f3d95b42c7d29d1ad9)
(k 0x5facd426cc2ccd1236ca1646a3679046a46b3afcfb4be868d89eaccd38b9568ca0a890d534ca655a2e9899eb522a468fa449a62257ead99eef))
(k 0x1b2d30bf9184e9787a42d113355b8b95677a243e54ea09aa21511504a12f8ba88c6b0cd454551ea9)))
(b 178
(k 0x16b1933ca5334a72742354e4b99a43a44576325290e53aa454a921f6a96a97e1f4a14c527809a61ded948cff2862ab3)
(k 0x469de691de7d82bd1a8521e2ab5236669227794a2b525295f6d310b3d83dc150b8d84691e4e1713da2ccd4162a52d6d4948722a859edf6a9))))))
(b 132
(b 162
(b 131
(k 0x429ee52a946491424b1434bc89eab50e3b91e0a947a36322fd0544d4523e6f42692af030c4d523d97e6081be8686a251b45d3ab3)
(k 0x6d23a256634a848f244872d452e925aa3222729545451238999a97922348f25ad255f1710e1de84a1c45e47491a49ec655e226a9285670d))
(b 158
(b 131
(k 0x94aec3e6520ada5ca57659c55114241ec21736ad2c4c1245764ea22a096615dcd9228bab4a92524ba22a0a751f1b)
(k 0x8aab48f0a18aa3648a125d982f308aa3d1a598fea0a12bf10d37810f1542a35071fc9d5d982b5))
(b 174
(b 106
(b 110
(k 0x11a56aa4d3117698fa77a24cd03ba257e6c81cd251144e2ea1)
(k 0x1a5111177c9175aa16630bf48bbc70869509226790514ca71f51341d6a77a342262e0e6ad19d354351a15ad91f4a744d0ea91154e95235962091aa48e8d22687464911ad5ad3))
(k 0x2257e869bca9054c6d6a25ca9699ce244a934e1abb))
(k 0x4550d2441a55a89b4cef45cf308da34b5698fb5493a8b9227799eaf10d949e68ca261a64b94e8d57850d2428636bf17d0d11a5493a22f69508be152ef3cd1547abd6711))))
(b 137
(b 126
(k 0x853bd092741de7d42855cd3153953a7d884a1661204694ec9d3ed2956a0273b4cc10a2cee2a80a1248c54d0a86a27114d5151ec2b5723d91e86c64a377a4456e2a7c9f634a664cd297f9c2a1)
(b 174
(b 106
(k 0x3ba74a1235454cccd1425994a286b61dca56991a792445eda68bc2c2461a14756c4d2f69bbc5894e17b69a3c8d1f48529848c6d698fa42a3d9a858bda3d4b4353f2344a56da5af717569dea9)
(k 0x142cd3b4cb023e1654a1566296691dd96d3))
(k 0x1533f13a4990a73a02588eecb29cef4340a956abc45d3b4790685b4d332962aed)))
k0)))),
(b 91
(b 147
(b 131
(b 99
(k 0x1214146922ced23c255574268a9b8d297c4c11e6f84873b5642bf)
(k 0x1850a9c86a3ba94ab28c832749502ca94f64a9ac15ebf4e91b5292a8f036a655e484af44d4a5f96ed1146ab8da4a851c84998da5e9b8d2c1))
(b 117
(k 0x1ce90b4535)
(b 159
(k 0xaea2e6f94e749ac992fd210713787b5297e0af2156849b7d3253ce41ecb94dd2f6d97e8f0a56ca26908ae3f97e5b94ed1)
(b 187
(k 0x73cbcab365132fc5cb449905fb55ce98a2665a332113784a327497e6f889a3ca1394ab46642232db485a2630b96c9d282a265f94e5d9aa15cbf4c4cf0d59ea8ab0aaee72651928eabc4e427f)
(k 0x272df514d5172938b272943211266da1293a8a6a97e0a6a5284af2fe4271)))))
(b 131
(b 132
(k 0x1213daecb2a5274a3090a755e5194a76a3c39d4652889a952634b0437946459262430f4248523d7e23ddaa1)
(k 0x21e6faeca110535a748f3449ba0ab732cc10a5485a2a28a5306020eea52fcab24e12d9))
(b 159
(b 137
(k 0x4648f394a709ad75fb010db88a1a8c8ce49ce44796a57ae2ae9fa5f9270915e7e891be4bf435454ce2292a6e8cb4447850e0a8c9968f20ca7b6a1a2d483499a321)
(k 0x1aebb9cc14e523cd1484df43c9ca1e9ba3282a12a70b54cb04cb08fafa4657d2344e32848a8a3d314266e879194dcd7294b543e7243582d5))
(b 111
(b 117
(k 0x14cd707a749a290a64a72343fa42499466a94ed9)
(k 0x80cd4db484d93943664e90a326586dae5374bdaa729c42ab01425b25b94e65bf41c4a73a4bb829b30713a539be938fd87996509ca688425b687964e54bd07485b28d))
(b 155
(b 117
(k 0x53b6521)
(b 187
(k 0x9e9b6a2a9ccb23cbb4c4fd35cd9394d508f3197e7e94e899d268c24509be38a0a47a4e24db27299655c572daaba26711edab21)
(k 0x1215dc148286b2dca7355b672a3686cc42a2df80c1c36c9ca4f016c94268976729d290996fd)))
(k 0x53c3c142a73f4c63f9a28391e38b6c1a642284951fe468da2e79a1ad5))))))
(b 131
(b 97
(b 90
(b 186
(k 0x1065fb8432b023da26933a4c111a92a271932c39d1b3d8d25fa26d5)
(k 0x4e48b1907b7698e6897f1b05fd7622639a30f44c26f5944e226899692ba4465f2359965b93549946748db1376dd54e95f9333862709))
(b 126
(k 0x1c27f132769b3553a5370996f95e519063f9db192fcb7)
(b 99
(k 0x227493a4db4848322cdf31ced2fc3b6aa2a3114857e222e989b5444d373792687937768873a4835f8559dc525c26f32c7f3b60b01)
(b 117
(k 0x1ac4c5da88b550d1dcc70fe6390721)
(b 72
(k 0x1aaed4e51137c0e34b6fa22e90ed6fa726a96682c04126b55255d989fa439d2b08605b2d51313d8d29ba27053b49357a2309)
(k 0x7731c25eaf6aa364ac24833f4ed0aba36d537c77364cb5aa0a7092b211c2126df415213b96a4196e1ed31445ab39))))))
(b 85
(b 147
(b 99
(k 0x6ace51b2d69bc24ed37c26f1197a0b01057a4c840ef4584865c2602639a2a58afb2e4313)
(k 0x24252ca3c84c2495b276947899645d85dc8509254e91fcafa58831dcb3295250d2bb1ee7226ebb1fda299))
(k 0x7da84bb52c0b3215d96e50c14df050aadd2cb0ee4043111e90926809654a4192ad90b2485390d41213daed111fd6a594c92e3580c2591de96359ed4a4a91e0cb82db4bf0bf4de36ed44542d5))
(b 73
(b 99
(k 0x26f0947a02b748519414df32c8497ea58ea44e427685fc44ed4861ed5304458de3a926348809fcab24d325b847adced227213457ee1)
(k 0xe12cc8d23cbb4346924c23d5e498c724cd101de0b0924cc79c9a2232f924d1eaf28dc217e590bb1de7247a22af28daa992dcc5))
(b 99
(k 0x8f0992fc93849da1478190b54df08094cb290a2e57d370051715c694a82fe1290a02951365ee1)
(k 0x49c052aa308f7084a88e49ce4255c249a3d5e518e14858268a64c52dc23d26344d540546b5212a2a1a5786c9dc6b464b7355b64850506b57b64c13558ea5)))))
(b 111
(b 97
(b 132
(k 0x359ec21313484b297a1a3d9c45790e3f85fa1d421212ca1c71898379ad213dacc76a6223a72939ce50a23070d274a223f91b90a1ac1)
(b 146
(k 0x4868697a4e8dcc4e92a6359ce6daba9c942286028dc1cd13f50f)
(b 137
(k 0x1a333053b9c93729b697c844cce746a261439aa3d667ec241c4b272a0e6896701)
(k 0x105478d70926260a2e7ec05190fe7fa0a227073f63260ba412149d361e8ca5e53a0a232fb2fca7416622335729dfa41519554a74460edb))))
(b 85
(k 0xa1bfd052842fcfe46a9c2dd767f9d2478e250b5ccb093c05fe21e8d3bd4e749a2df0e790926508fb4bd4338921294ed2647f1ac67598a1985ded5)
(b 99
(k 0x1c4c11fcb304f389663fb5469)
(k 0x126d5294d93048d23c7f32c354f65986a90ea522ce24791b43232243317f966469ae658989c4a3534ef2cdaa60ccc29dfa499de485aa5999646857d5b094052f3949328e9ba5e90bbdb2e7))))
(b 99
(b 141
(b 147
(k 0x11ebf4447f37cada7b214951904eafce24294f31121214deb3)
(b 167
(k 0x1578ca22fb2029aa7a9289d8ca23072cc829aa53cc4fd0713c94e4e9667e8713f47f2ceaf21)
(k 0x1e42ce127ea62b71fccf24c4252191a9a53c3c17323909ae98b5418c7f37e4625f2198a0f05029e42634790a38926c5)))
(k 0x3f4d25f9e6ff032cf2e94383cc5c753cd5e22f094846941d113cd7e2cc851fcd73cd131a44952b54d1123879d2127013a523484a53cd1743cfd7f8369c452c8c8545dc2df))
(b 119
(b 141
(k 0x11e3928a9c06190a4e14873233f4691054ead1c43f9ce5b8e2829aa0ad31a9c951fc8f1aa71919e46a9de5b9ce0c2bb484d51267137e46689fa85)
(k 0x29d213bcbb344e922e909d27988520e614344110a713bd4ad5))
(b 95
(b 147
(k 0x2fc5949cd11016f8539b429d0a92b7cbf3a4d5779a4712cc23c7f5788d9ab39779ca68c5c4e636939a2349ca2cce546c7f4e9721ca7f164b342a94c1)
(k 0x29ca50a528882d945c1862e91a2238a26d5304165be6893a2030743d0510590a1e8095ad915ed5304d2e7))
(k 0x40429e4663a2e478e259a74e906f9a51746c8e479d214e5f8d2a58d6ef1c5b6ad3442fc5955ce538a362fd6634829dbf3952cd93455777a94c1)))))))⟩⟩,
⟨⟨(b 162
(b 98
(b 185
(k 0x2731743d1156d532754713aa3c0d4b55d2f093a653bb592a66a1ea5aae97897a45472d69cac697a97173cd2755d1313117b297e39a1e28c19b7b898e75143d3f8898682ac212313aba5f23)
(k 0x23aa9a2eff2ae8b93a1232f44c4d0309166c8c1227595a4616a7531e061832b1ad4b19e9d4ecad2d50113a8ba0a849065fa26274705ad368eaba764e58328c891274e6d684d34576a33b89a5efb))
(b 106
(b 87
(k 0x9cbcd2795c5d574bd0f4f4c53ed4b1e68bc8ca896a808ce56a4ea5819e0279c7e2e14782923274f474a9aabab55528eabbce131315779a4e91a5eff)
(k 0x2f32730cb516af33fc8b9fec5256b5a2279aae7da1e8f8c355e46978954bdfe75))
(b 118
(k 0x1470f2568ca2239a6e5f8a39d49d17e518e73780c0cf3048c9d013cd825f8d62d519245013f95a0fee928c831dd3b13041afca34bc5f2d67aff)
(b 100
(k 0x1011dc3b90211fa0c4d123a93a91b24ff08966a5e7f8ea1027f334449063fc4e02b5)
(k 0xb1465012d42751287a32e93cc2d60305232419e6106895aa2cff2fc589065fa2e7f99e162ab3fe3234cbf3fde616a832acbf506027f)))))
(b 106
(b 167
(b 82
(b 175
(b 212
(k 0x43d334c4e554454d2a979cb2122ea795272a5e4be66454b187ce44be6e91a769aaef57)
(k 0x16f11587cdd2156c90a2aabbcd331174566e3497e121b2d3451cd455e4305257154f9949c9d29ea2a87a6a9986d41515156ae729ec5356193a668a88ad86af13))
(k 0x123628ce9a9b5571d5272c288a8289cbcf306797aa290a2289a2e0eb4d585e60e69914c97a8da25547b2fd8b3d0653aa2e26f5793a462a4c729b373958a798798e6c315))
(b 172
(k 0x49ce555d3548d395844de4e72a9e90a960f342dbc6d45d4b53c7b9c8b0c9d3953ca0d45550aadbd3f21978b0cad7348c7b4bc48ef6c7c4eaf0b)
(k 0x5729966a08ce89c2c49e56998abcad331d25fcf4da0ab2b127218d6869b4b55062b3b1155aa5e2d70b44d15a09e62af0b4cd232672faaa8c93a426294b55672888a8dad1116da593f3949e2b17)))
(b 175
(k 0x394913244bf4226f0952d57b989cc254145e56629e5130abc4d41b0afebca2e72a9ee92c27c8b598b2214180d855795a1a1b5092d4c99b8a0d8517545572d62727)
(k 0x1274a5cb1f43c5a92f3ce12a7a1ea09018bcac7da5e2db275ec9172aae8bc8c27e2a8f92212754d1d6a28f2754501a0a2e4a5515bd354bc4c9929cc9d7b4061313)))
(b 98
(b 120
(b 167
(k 0x8aced6b4bd1730c0cb6185a321eca1a8a62589fc74986858a67ca2a4d4f92c3153f90b4bd468bb444552e2741ae2a29995134c4febf)
(b 117
(k 0x30e0a689a4958465d28b1fc4f19cd30b48ca3154f3051c26d682a76878ca07f34a7616156694cc9942626d3)
(b 97
(k 0x1533297e279d23da2e82c2c8cc0c8f91985a069188fc14f651899b8d0342ed6d30518da8969a2e5486e8283a6a29ab8d0f45485a2aa8c14d313)
(k 0x44ed684a463db4c22497395a610f99a04fe5193340d238b986147091ac7f30d3589b8d0b))))
(b 176
(k 0x45c9716a3ba8caa92289c150143c0ef334eda654d3b4162665455d230544501858abc2d33214777fa74466e20ee739d92e1a4836189ca4f0b8282d62ab494c5accc85c04266668592a7f9dd46c1)
(b 99
(b 82
(k 0x918a67296a8bb8d1542c51ce69792f8aa662ca534d4f941495a26e91ec26469b29d2598f75385b041cd36588551cca655d23998aa93cb324313121829ee16053b0c2d6b45e2aff)
(k 0x6d3ed1347d05245170928b92227a243992236a2a4b8732446d057b2a5a530acb31ed15122899163d92e9bc16160f699a2c1b6167313c4915497455fec1))
(k 0xa6698bf052fc4f1d4971ccc3059c5d7e1130569a74669c6699066897e398d214c73139a89618aa6dfe7f1412249726e0a2824e99ce614cbf19d051a49b1ccfe1029d3fc7517c892fd4677))))
(b 82
(b 120
(k 0x693cca91649d20c3d982718c355dfe10f469329d1025fbfd46d1)
(b 99
(b 126
(k 0x43cc540c4dc72468d21a63291a270b1414496a0d29d08a2c93234b3e16c11067c8c674b8c2cd2a8890f456d69993345422c2eae02aacef6cf3147542d331a65eff)
(k 0xe909b82862a6c911d5011dc7e4189b1d4a625e6944c9d38c8314e52c3454b128c4862655dfe81a66b3))
(k 0x42d5241b0c970bf71a162099a21f0b3cdfe69acc3a9fe76893a170520ca33fc3fd464eb44f312abf59986770d120d665592e8284d95241a06c3349460334e9e655906b31ccbf26c9730cef29)))
(b 118
(b 117
(k 0x243291dca3097ad469419e648a84c71361dc4c8eaa11ee7a638d1284f399bfc1bd0d489365a98e0e6992acb52cc6f1d42347289a44f350846aac8b0be558de17d06a131cd30b)
(b 97
(k 0x8b20c974342329b42942518a326cee0835192e3ba844d62685ca47b9093c25d4234894c2d231a50d489a228c835a9bcc7)
(k 0x9b4a626851134d9fe27ae4751163146b1d47e2789728c9b2f89accd0114d512ccde94a84c7)))
(b 110
(b 186
(k 0x26f050a0b4d37609fe2fa8c41512279fe8510b829063a85920c75344419a23abfd46a110534512b9)
(b 74
(k 0x8bae43cd3642c147728442cee33aa2809a250a7479a264d9fe80a0a2653126cff3b841a8d42c11015faa24d9a2e3)
(k 0x69a74a32150d2e4a1034d4682b06820ab8eeff51a0b41868ab9fed11d5427190a4b9725f)))
(b 172
k0
(b 126
(k 0xde7fa84ad222aa8863592171a329b1290e6e3445191d5425687f8d2a14ea5c10d97d04be90a226388798e4f4e8485314c8ea772341cd1a3d87e19f2f1edfea105f4cb1d82a3)
(k 0x12985c3d3b2146491242949a68198ee3))))))))),
(b 141
(b 162
(b 163
(k 0x97a9cad1077fa84b31c4813344691e56877ab55e428e268870d6c3fede77afd668913f83a5e59a4e14f2745d1ab50b3228d2929264491a7d822ab4692354ea9)
(b 167
(b 187
(k 0x36bbc891648156b1441cad3467a7da428ba844491e51ab6a92cc2156ecd)
(k 0x2fd424ca1a8aa628c90254a433f16b59a0e92952409c3270e1c18e1454b3b5aa629d53370e329c8150952494a74844969624aa4bf708b356d9b17))
(b 159
(b 187
(k 0x6d56dac7955c2e96656a2471105a3858d265e2caae910439455a4891aa9)
(k 0xa9c954b030cf6d6a3ae6c19c2a5c7cbf41521149495c2b5a0f1709139c9958cb5af9120fac539c791c434aa4bf2cdc32f))
(b 155
(k 0xeb7b31414eb5315fa59dad151fb4b384495535cd2f3a925315154be964ec1c61868a2cab20c8724c8f2444dcc6a7629664690323)
(k 0x5ad6e892445ad120e29361a2e488a3689253ec2260e54ab4bf53b142069611aa5c7c82a96ad54a5ee1264b5)))))
(b 126
(b 147
(k 0x1127b2ac912dcb11223e916578f65ba224b962ef274224b784a16a59628d090cdc8d1bd12559da47acce311b18d123c87945c612849146a4a3487c94646a4a8908d4291e91779fe629c6a7)
(b 167
(k 0x31c8d072248138d5ac507b539fa4862a3e9c6a11fa8a9de71a64b3)
(k 0x31499494893ddde0e4e71d47928445184f7224518ea44906228ce3c8fa508fd484f6c591a9c539ce3191a48cf750912b7090c25de7d942e3)))
(b 118
(b 147
(k 0x41498c050b3a45f84c60aad77a6e1ec9310585a3ca35496671c24849d24996651a4a71c4446d0b91847b15de598419fe8298420e4a828fa3d95d5b125479063da4c47892a3d273da9d5321)
(b 167
(k 0x285f68ca02a720cfd31ce90a7628419bc611233da9c591f552598eb21)
(b 152
(k 0x152a7)
(b 172
(k 0x1094851b08f5496a46a0f0b2041532798a7e8da0e91bdc2863e8da4683b9c23d8a5b848d7c48c8d2552d4eef)
(k 0x7eb9c425424e521284121459855a0db21508fac553c8c11eb590a12809d25b98a778ef28449aa41ed52c52454f19)))))
(b 158
(b 152
k0
(b 147
(k 0x22aa9153272c4a708f5ad1a5995e62905425372350154c5ce70b145d1a569564895e1ed5b091ad8f69ba3c8d54854a3456a6e46c5d671b)
(k 0xa588d39e3654c151950d17126909625498e44a362d4b746e2a0b78ad2ca74248ac6e0af7)))
(b 110
(b 147
(k 0xcd1178da161dc50d7e198e68f1adee14e5f51a24204d66687b95c6b1cd1e518f728d4ea9242979ee40822c5cf728d52668ef2a44942d1b11)
(k 0x17ea744b343dc9d5a93266a365bc65371dea0a42e339c93a2a9099a14f4310166afcb188a32ff))
(b 106
(b 174
(b 147
(k 0x48ca6a19c4f745d1b0da2b68f24ca30fa47afd123cbbc1f48724d1e38882a3c9320a6b14782a86ada9cf6a9142ab9de11e538dab67ba8606dadc2c714483d94d1750d528d)
(k 0x23686779524c98a66c642dd4216ebf448e2469524ec8c46dce66898c2cab7ba2e14238b16461527b234e7265df05))
(k 0x142c5274cd39c2666650a2a9099aff))
(k 0x122ef28484b9d072a4cd24e929ce66bfce31174858a122b12a5de6695723)))))))
(b 122
(b 179
(b 162
(k 0x56dac125a3ab4daef048ab6bb1b0534791249966458faa9)
(b 174
(k 0x1265790a0a6e92b50145d212435750c2c1c526ef4a42ded64795a74966890a34bd1e5884892489286d71b087588e64986928493479d2a9)
(k 0x516228a9db0b46c42d26509865592245d52518a38dc0529)))
(b 186
(k 0xa12ac772cc3babc9722ca3094a8e368a9de8b828d527cca47b244e98488da46168f)
(k 0x424ab2c4a322e3691a2e85cf48d8de748429dc8f4a4a32a4912368908d57bbc30ca38d9f61245cbc55d2f84a02799374450b23b014fd538b84f61288c5cc38da52ed)))
(b 118
(b 162
(k 0x8bc8cef24a8297f1b034a756b8d94a21c83548e313)
(b 186
(k 0x14d42e90a58d9428c88fc6e0a304a1859dca92bc46e0a859263ea2654b1c185562f9f285a0c0a9348e35b4990a779f28f)
(k 0x50d14c723d394ccef20a9890e2f946578ee4197f011d249982509465783795e8dc149328cbf3b89a8fb2f0a61a4a9499df133b4f90691e5424e9263295e77afd1f09)))
(b 110
(b 162
(k 0xa3a2552afc4cbf47d2339cab3bc3355244a6e45888aa62717)
(k 0x10b46c773ccb123d2111586a0290c5c8288e2f8b65883ca74893b82a4d705394f945445334bf5782dd0b29434af2fce74782367d9095e379dcb151c2420aaf404e935873479467396311))
(b 106
(b 174
(b 181
(k 0x2245093a35912a6a66669ec932429999a868d68f0613d8ee508a243854a1c9323cd217e88c6d6b44d12ad1132988a66a027aa0a2930544c4535854e0a49224ee85)
(b 172
(k 0x11aef2a4891dc54c8c2b4d24b94a549421dc6942a26469131b23e16f29d265e569530b)
(k 0x1da6950c2268655c4cef11589844c4c9724cd65f83da4c77235634d1120aebf24d152251e379ea1552ba3d1521cf924ca7290614799a858236268f2c5de246309de8f33512a3)))
(k 0x80dad2f07b58a528091f1b2369ca2a508a690898c04ee47c2c2358e8588f9087b80c5c203298da6ea4a32779372fd3147e2e0da892a48bc650546c51e36a5952ab8ee8bca626f5))
(k 0x1cd5a97a368bc25210de85b1c44d5a8d922b1089a256e9494a58abe13784a461654852e2b0d44415b1b5b96285a9654c2449c862e8f404f5))))))⟩,
⟨(b 180
(b 116
(k 0x10e6d2449710b45cff5090e44844a0d57165014e92e519bc950d17f9fc48d2a449427fa02af0839d9668b946254fef5)
(b 172
(b 114
(k 0x45234631d4ad214810f629a7c6f2c47f2544bd0929a449d)
(k 0xa3122b4ac214c912f9929f25c47031a156a14ca127c5ad6129a028925cd616a9130231a34953fc9710b299424b93e809bd62af1fc15664d5ca617d014bd6af5))
(b 158
(k 0x10f50ad4873450613b3b589bc97151509fc2456a3295a8792a44abc1bd6a2073b4a517438fe08740ced292751787822ad4812a49d2ac1b8de308ca5351731a1e6ebb)
(b 165
(k 0x2ac888fe4f9eaa3157a893e4bd0b5dca49b9ce2d6b595840d1dde878b9ad52b2ee174d11258946569927a9a216b5da1d3a578ab27c8128cb12bc9d3d56b3b)
(b 179
(b 74
(k 0x97a84a91b49d1062f9426892e2046d58d352302fad497438592d53a4f8a613a872d5133b0654394264a8c28582298be13b5751d2f9b8abc264691)
(k 0x895da1c7b02aaa50e83344971fc3f96aa305f2bd2255906949461427b3f817caa911b47f584a34a53e53))
(k 0x2ed010b57a8ea4893b45cb32454f1d66e91bbd2743c5ce2e4e9921fd6a0bf3720c5318d22919470b))))))
(b 168
(b 172
(b 175
(k 0x244f65f25c9d1bc584ce07795cc5252996694a7c49cf64489ea8531494d6818b0cf562af07b4893e5893abb)
(b 159
(k 0x2d535494fb4b51945c8ba6a848af1d5633d)
(k 0x1436b3d9669dc7c1cc5958e565483da849d5a858613470c13d6ae93dad133d0b0c5ca99ea56102a94ae8f033ec4e8a14dcf53065658a062a70720e4e9f76b2844f9eb2f40d6ae7)))
(b 116
(k 0x4ed450f1fcaf09d446a25992e98824a555e3b9a23fcdc4ea2ef5)
(b 179
(k 0x2673551c6d54d0b2c44ce6a26b952c66e8c9ea92a4455a664e95138d0f4ccc19a9ea204a92546d245622f6f592cec0bf612c4ef2a5119ba327aa4b17)
(k 0x16b1f11758a4a9ac2cef3d409d9e9bd069895e49d0b4ecef4b50338e6a085d44de48cf50d475354c562ed085c96e227cb52ac9d49676fb))))
(b 162
(b 172
(b 200
(k 0x16a7717c274a33b8ec0ae4aab9772d16a739224aa7655a4656a06779ac2ad9244d254be126794c0f6488e6771bc671a45fbd9e6b1)
(k 0x979537b8fc4d033ec47d225aa4a2d71348c2567751aaf252751fbda5ee7))
(b 188
(k 0x24439cee9788f93a44ded47898ab96b1340df6a32228fa0e939f6918a9a44a349c2e5173b81a322d7274ed4d21ca3246b192239897a447f17d3b44a9b7b89cf4ff)
(k 0x12b7dd34914ecff45c05386b3c426eaa0abb3d899ce226b522523575034edf6a322c739fe9d9224ea1a15751c25412767a3fa2ebf)))
(b 174
(b 172
(b 114
(k 0x29a7cd78d2c4a6a2660a4e73a965556d85cf4234d660ca503)
(b 106
(k 0x91284779fe950a494eae59a82a6a7a3d8ce8901be7a8d2449f298ceb1)
(k 0x1dcb139c554f6299630b4acff3bd030b13d9165997c08e5a24f2f204a639876122bc94c2d4ce94d056135840ad412357859cf79505629f)))
(b 116
(k 0x891572981deaf2d53682b0a4a889bc954c494922af)
(k 0x1c7131295d8c63787696cd4fb13e9e8bb2bc6f27ca689c9477ae20f73d5c4de8b8a648ac416a7719c7314c897d8b521c3ed023a8e64e8f2b1234a1244dea3)))
(b 126
(k 0x4e9247f2d4a314667a52ff45c13b515fc2c17eb53fe0e176b12bc7f768a5ca4bf28e4b03058cd51a4b88b929465fbbc4699e5aa5a5f8bb4e817ad546296af5e53d28e4afb)
(b 116
k0
(b 114
(k 0x575553fd2948cb142d2d4141cd82aa92244e4a14d2d58a0aef1352c47376a0e45a5214e4a82c0c13f0521e5afb)
(k 0x1ec877da7c125713ed116056a6f2440285473589a1636c3d173783790ea32bc6d7d92351)))))))),
(b 131
(b 162
(b 103
(k 0x4ee1e9950ce14142650647a961f56e42947020d324394eaee937d17123265d214c8541d15c313)
(k 0x24a966290a5aadc22ee131676ab3bcd92ecb305fc1d1355e76739de92a6e91828b2555c4d052fdc299))
(b 174
(k 0x18a8f1ac62aac711f459304b33bc3bd1e3ea8c24daa859ce42ad4bb0709f5aa559821ed7647a640dee90e9899ac932d50a1d293479768698ea9)
(b 168
(k 0x98d747d305392ec1775349a6e73c44d1)
(k 0x26672a2c2d051766a92637d8eef126054a3cbb94a2299bb5aa3b8e768855932df23cbb63c3c2d5054a45a9570d6f897a64e144d3323d058c844d329ca4d0d48d3325e89a6685889fae9))))
(b 147
(b 146
(k 0xc12acbb2e4a33bcad0ef7a9393461682a4487b14296ef859d23fa0a6091b246208d248c4dea99041cf6725d824b694194655a0a5d927137aa2224a82bd50b4e52343dd2a9)
(k 0x21288a92a9212bf03eaa61287a0282a7a9cba4f3))
(b 111
(b 132
(b 162
(k 0x10d3bd173152741c0faa386821d234d4c8e211a54d355b13)
(k 0x46c21b0b8da26ed3a4ef4e4272918ba1a43531739d27982dab4e92dc4704692691a688f270a98bc2cf389c245250d77a16749e693885ba50d46ca4a1b273ce2711))
(b 146
(k 0xd13151342c3153342c9144d4eef49c435077782361b2741c914ddce13267464852a47106353906ad344a389bd441e1699a4e9ba5e54835926a9264c141e26e9)
(k 0x10d3f50154d0b08f5f92617b4e9dd45051bf52721d45a6ab5ea85a6713122849fa051d36a3137abbcff)))
(b 119
(k 0xa912286a9273b24f5123479da849eabf152e93cc43cbb92abaa29ce689469397e828ef7489939cef46c51a1a489ce8da9cbf415eadf)
(b 103
(b 159
(k 0x1af0b008f98b562692a775142d3948c35014653f08ccbd065da4a9ca125398e80bf5431138883ea267f0938c9228f1bdaee9071a18831acad3047d0a324ea2a1bd4bb89820e7365495452454edf)
(k 0x132d505464e8cc4d0511f396b8ad6fba4fd))
(b 95
(k 0x354fd3a5012b48736449864a0d0b539d2df2fc3d5aa559765694e9108d3f5224fcd75f9b285a020f583b5501648bb1135595a7e9465fa0a83bd4c742dbee7)
(k 0x14d89bd50915a5da1a6a9925fa7e539a31b36420cd15c87ab64c9304df345465d94e212b6a0a339766b2fca7099c45a284a7e7eb655aef)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x2020000300000000000000000000000000000000, 0x40000000000000000000000000000004d2dda010480400000000000000000000000000) ∧
ClosedState 279 (0xa0001300000000000000000000000000000000, 0x4000000000000000000000000000044457dfe010000000000000000000000000000000)) ∧
(ClosedState 279 (0x10020004300080000000000000000000000000000, 0x40000000000000000000000000000024d6dda010000000000000000000000000000000) ∧
ClosedState 279 (0x10020000300400000000000000000000000000000, 0x40000000000000000000000000800824d2dda012080080000000000000000000000000))) ∧
((ClosedState 279 (0x24000300000000000000000000000000000000, 0x40000000000000000000000000004924d2dda010000000000000000000000000000000) ∧
ClosedState 279 (0x400020004300080000000000000000000000000000, 0x40000000000000000000000000000924d2dfa010210000000000000000000000000000)) ∧
(ClosedState 279 (0x20000300000000000000000000000000000000, 0x40000000000000000000000000004924d6dde010000000000000000000000000000000) ∧
ClosedState 279 (0xa0000300000000000000000000000000000000, 0x4000000000000000000000000000040457dff010000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x80021000300400000000000000000000000000000, 0x40000000000000000000000000000124d2dda010080000000000000000000000000000) ∧
ClosedState 279 (0x40a0001300000000000000000000000000000000, 0x4000000000000000000000000000040457dfe010000000000000000000000000000000)) ∧
(ClosedState 279 (0x2024000300000400000000000000000000000000, 0x40000000000000000000000010000004d3dda010080000000000000000000000000000) ∧
ClosedState 279 (0x400a0001300000400000000000000000000000000, 0x4000000000000000000000000000000457dfe010400000000000000000000000000000))) ∧
((ClosedState 279 (0x10020000300000080000000000000000000000000, 0x40000000000000000000000000000824d2dda012480000000000000000000000000000) ∧
ClosedState 279 (0x400a0001300400000000000000000000000000000, 0x4000000000000000000000000000000457dfe010000000000000000000000000000000)) ∧
(ClosedState 279 (0x10028000300400080000000000000000000000000, 0x40000000000000000000000000000024d2dda012080000000000000000000000000000) ∧
(ClosedState 279 (0x10020000300080000000000000000000000000000, 0x40000000000000000000000000000024d6dde010000000000000000000000000000000) ∧
ClosedState 279 (0x400020000300090000000000000000000000000000, 0x40000000000000000000000000000924d2dfe010000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 112
(b 134
(b 103
(k 0x1aa43967033fd0909176c2cf528c0a77aa45ee04a60311539da9a9aa45a1c44dea28a829ab1128d2922d2353a4606cf1ea48a12809aa539fef1)
(b 91
(b 155
(k 0x2630341cc111168bc427e0668a23011fc789925fa56424c946a0a2a982306063fbd409dbdc94f12fdea58a6609d95c750341d11808d922612fd)
(k 0x7942ca30a73b61a9aa2691a2e799a284a0a3f84f657454152528deacf26a888538fa68a8c1eb3d289fa86a0a6ca264157649ab5e2ef))
(k 0x275669fa4af53fd35424ed3c47f094cfde280b4482a4a96a4e4397e5192a569a207d89a748b41612fd0435a2f50f54ea250567a66859ce5f95a275033b511414f3344f53cb84c9)))
(b 132
(b 162
(b 110
(k 0x2e29d2547f0fa439eea945cf33bc3c8f12b57e9d8e63e9de819d23a552cd0925584a51e3b9ce790ee829ee17ef74292b4a5ce894e9de6688927c854dd3d3c4ed02d9f4652265278c4d52d3)
(b 98
(b 155
(k 0x21a676247f11595c151d2fc0a6c54ceb595a025fa128e83ea3c5319d0586d642567d5aa06455073251b48d1340e922b2474257f29)
(k 0xa3ad50d24407f94afd8a2571540c67204ef2d67b923135a952117a8bbd2921489244a966b3cd3))
(k 0x17f054f50d4e956e7335112b4a911654a5281a0a22a62aad9e779a6226a946d0d3bde22350309d8a8feb5314d373aeca3)))
(b 158
(b 155
(b 114
(k 0x19e46a063f98291056c55167893ab5122d3)
(b 90
(k 0x4151b454f918246a0ec943c4b60a94a2a4559248c34455224e99a62c0c4ea1e859e225a9d3c55942e2ad3)
(k 0x434b32253ad3244a72d4599226481bc773d94e43a75a65acc49f94e5a9a6488a7819927f)))
(b 90
(b 131
(k 0x9d8aa0687a8e59a230d10d2a5c25990b14b4e9a4818aa0729)
(k 0x304f32a479859afc914c4a98d992cd09167a16889292453142d1154c0c17eb38da0e8285cafc9116c7d324858a95213a6940c912a4c994843aa45facc94a6aacaa2489531541e1ae1))
(k 0x7f25cbb0875d8fe5aa142362294a1a444cd4b952222f7384a940d76ad0858c646a9e2243952122439c2a73cca93fa1a2447f0a742ad4c138576cf19a88a06548e622a7f3857e8681f4df37435a6b3)))
(b 174
(k 0x27dce89a167fafcf33dc0fa9f4ab3487204ef40c4a4fa81aa4112f142ce74e952d31152b56a738b5434773cce734de2bb)
(k 0xf116a789d26c8fa79a14d316c3847354894ba59a4e8b67ba060e994a15a68dacc69))))
(b 125
k0
(b 137
(b 160
(b 131
(k 0x2134b42d333a50133411f2942d3a5594673ad408584d1596a9)
(k 0x3449b9fa53889a22a2a1a9bab5a2ef3b409189ae4934346977a2e85aa410aef2b4a959922444fd6591e76b34899fa77a22849da227094a4776591132c7f23dceb5))
(b 155
(k 0x10134479204cd46d0d3f48491e7e9a63f85da74792b446a462ab5)
(k 0x1a715084b45de948659da48c555271a66858819d2889965dc54a93e4e33f46891e5d95265ca56aad0ff2b5d2769a60cd94972e954a1699acca3)))
(b 160
(b 162
(k 0x33623234ecbf4153710921cb35491a4493b13)
(k 0x37a34b317e1234aa4e724cb128c7f21c7725c0454d35b94a3d52519d2809ce588eecb043eb7294eb4422e9d24509479a259a025d90a12684a3c43672bb2c552ed))
(k 0x25315434e9424cb21a4e8ee809f209295a769d2accd29a9da2e10b0945e52a97aa1699acc1651a449226281de065991305069a1a0e44a9d3a6688f29d3306f84a227a8894cd0947a029d76b9ca3))))))
(b 160
(b 146
(b 159
(b 100
(k 0x91bd4c735c63afcb108d86a227fa0ea1a666b98e85a9c282a7524fd4662a688a92658e6b892b847146489344b5265eb13)
(b 91
(k 0x22a54a5c3d626689aeab113388fa3dac4bf10da891e858ba5895aa7)
(k 0x99162972d4892fc265568d98e6697e4b96229cb131d525b0991c4cd5591342c995498a44813347a6a871341d33569b453853b34e12255a4b9a23e91a6996262925514f546cc735d5317)))
(b 162
(k 0x45d0539ccd34c4c95262c8cb524683a0a1465395256c35c241cb166c6c0c151a44cd8d8ab29d32389122b51b28d075ac893356a69823d96e1334832c4a32ad5313)
(b 180
(b 155
(k 0x76ac4d110b46cca99aacbf3341da82a3d39318e2949fa68ab41230bab88db168a0d28998d5a9999aa7)
(b 183
(k 0x25221d413b4674a45195ad15ac4d0b0a72db14ada8aa3a1644834c2d134155a99b843cd565452e6385b2454ecd)
(k 0x54bfce12165490b6992291856c2dc229d2966a4c15ae1a599a2b48723c54a9cd189c3444d527095a859a2c7)))
(k 0x235a30d4142361a998772050b8da229c99a5495ab108946952c70829dccd58899c2cc5334b55597e41d5a31c9735ccd42d52e9))))
(b 134
(b 103
(k 0x49c24e92ccab056a4e12869eb1b40449d5a26a74b551e37a8288bfd0b125838ad50c918d8569462e8582655b513f5353fd4342e4652d2355d1946d43093479ab3545e26ef)
(b 123
(k 0x1ea9aa4e99404bf22424693a367520d174c946b3123424e93fd324991e83a0229a6323ca38d9c6504a7282972443a4d69310545926f52128f28ddead)
(k 0x11392a626d28d354fd174cc8ba6689c6c424ad5f92e4c8899ac7d5598212631ab4c12fca353a4451a027a92342cd54e53f4cd012029ac6d32e7)))
(b 126
k0
(b 166
k0
(b 132
(b 122
(k 0x245da469de4098ab14a483a4670922ad08d9ed3a253133b52610b899ed4eb50e12450544e3669a4677a1626aed4a48b29d2644deaa9)
(k 0x98ab52945d1b49d1123686a168baa450626989ce245114c63694a9c24f0d548b0c34c534c45e1b0b216e78a848a2f514fd074c486a2e9aaa4c18da3cf5))
(k 0x47c4ced25c45ced47aa4bf274a308bbd55277a16b3))))))
(b 155
(b 146
(b 180
(b 105
(k 0x53a6491069318e22230526a6d4c84fa651b334f22670746d22970e233a225390268a8c7fa0e8299a88882d2535445393f4d13189aa5cd1444e28b)
(b 100
(k 0x4d4652047f2d4c542ca734494a2270a462d511689fa6294c0e30b5a922829c21565aa97091fcff23e6ad5)
(b 111
(k 0x123134144d60a85a26b59fa669fc0cf2923c534f9336898a2ae9f344a7196168b)
(k 0x11b4441aaed9aa5c8727cc5344fd099b59454ce22236d582a9ccd22c338e24e98a21735275112171b48d3341d220674fa4646b548b445321163fa7d9aab))))
(b 174
(b 100
(k 0x83ad4ff42cd331442d32629a2a19032307723522409331b)
(k 0x1331348d1b23ccd2fcc108d5598256c7414cab489324f94e56c44b524a5895a33bf44f891264532b4cd0b58392e8da16d5515567e97f290918d96a1c4d38598a7f95b05))
(k 0x1322532d434cd4cc4c96a85c44a36ec1c15699838fe25cdd5897e5398a6096a4f826a993fcfc3753258c1d510a348b0637053f4918fe4595a83892c4d077e8994ac9141d1b10745a36ad8298af5)))
(b 144
(b 178
(b 111
(k 0x1fd368aa3cf51094d9163f8d28a90722c7f33b2ca30914694e8a95a47849b0457518fed1)
(k 0xfe8f48ac4972646285348c9b23d07455224053266aac12660b44a748a8c388e651a2a4b932314994d9434ce0ead))
(b 172
(k 0x8f42cb513122d1b8494e5992ecb28c7f1165392262bd42655683a5685982d7)
(b 100
(k 0x80ad4d71a2479ae132b3234c1a094e62c251d11d59a2683a9a91a52f5)
(k 0x137355aa82ed40cd70b57695a989ae1355ab2cd126c47a9cf5136ad264869f29a9067aace528b0d52b51d40423d224c93aa09825997e58cd5da688ada3691334992ce1297))))
(b 134
(k 0x4a423d571b44d1120b094744f882c255a3f9666093a5faa24192268bf4a308894d514c83f5028b3349119ca356bd43f55a3fa22039acd3f0511b4ea6a7f19c55bf495a6220b034ad667ec453301)
(b 166
k0
(b 126
k0
(b 162
(k 0x82cec88a0b2b33428d9619a45c7489a8d0d0b5a4c14ad2fd3ed5)
(b 110
k0
(b 98
k0
(b 100
k0
(b 158
(b 132
(k 0x55b2d31384ad11556a5a869c28088d264f742cbf31507405090993d8d2ad3066a971154c84ead4a72acad65a622642b0fd291ec1be6283ab4c74b9152c4bf29c9d3144c922569164ec6d1f05)
(k 0x4bc252b))
(k 0x105)))))))))))
(b 120
(b 103
(b 146
(b 166
(k 0x21269a7c22644a47154fb34ad28c4d53d89a46ef)
(k 0x4fbfcf54a5193bd0b0ff8a9ea3fcfe8ba12a18425fe44a468da169f374f523cd338444dd279a0e859fe528b22a77a16226ff849ba7a894a1af5709a6a3))
(b 134
(b 175
(k 0x12594a2cdd3b4425ee81c14a3)
(b 190
(k 0x829f2b5d313048cfe9f74a4e47a364195a80b340ff01b78e284ab645bdc136e93fa02378e25691f03)
(k 0xcefd5046f4249aa0a8f08328dfa39a0af51353f626474ef20a7e9de748fd8495b1340427e0a86a6b1b6687f28d093f44253e56c160747)))
(k 0xcda091e53b740e14151e976a916599fa37bb49f14e0fecd384d3598e6519aa1d3293851d3f53ef5)))
(b 95
(k 0x859fa9a9468db5c1c546188f256916df02ca8c7f42ca76fb4c849da6a9ea4f8ff23ca707f2193e80aac4fa8cad22dae26a7f2b5292fc791cdbecd)
(k 0x1127ac75354a4b3345051be518920ea4fc24731fd663885052e3f5167fb5c1d52945b7ca356b347a9126a845556519de4ebf48941c8b42dbed3)))
(b 175
(b 134
(k 0x8b2ae9aa229928cf7035652ed819be23c266528b2cdd211eef40cb329d01829464248f08f6a8ff0337dbaa9)
(b 146
(b 100
(k 0x8dbbd050ef468ee989a654c2427aef4ccd5584b69ba52144e134c9149a2315)
(b 105
(k 0x1a47141c25e1a45a3aef3143b5c26e9624c94e0651b52e45b847150c29d2e589ba9114526a9)
(k 0x222b10ef8da6a5f96291225054a448ad420a949a5aa44dde49912a91114a5053751546d5620e7f46cef5a97e99)))
(b 144
(k 0x2a4a72644552e83a82988e14349388a3c849464793a23c24d3aa35a9824692e3f9c2d1098ca4d28ea0a4b8b63b84d652a93145b4147756b2c1e5165494638932b3)
(k 0xee0febf19644535264c54352ead1dc08b65a1b298a92682a061c2a90cb8a98298a44998d8ee8f6a96a59bb4e9))))
(b 180
(b 162
(k 0x19a7f066bf48b55819e53135aa7cbf0cd48cef7ea9c0e1548e27eb7cc5459de7b8b6ad105334cb848a39164ca7d0e27c89344ad0fd91b14a911d89a468dbbc21e268ea525fa0ae16fa8cb3)
(b 92
(k 0x3dce256ad41519aab52e47bb4d327ccb3a40fe695594e08dc25057083888e39135a89a53b66a5c549fe3a96a4c9028b5683460e40c4ca9112e1264d3113689fe8491e88bbd46df)
(b 176
(k 0x1bf09344a704cb55da74a9a8ca624fa82089a655a4f91a6ecd5be539a29709aad51e379aa48d0911377a128ccd43be26919c26994e4d6fa8c7ba463bccd4d48b2243beae62a8c19b4789ab5befd)
(k 0x19d56c1a56df0ce19ae13dcc53fd2ead34c1c333346123482b59a7bb55112d4e12cdda6580ff3555b34ef3fc829055597e5396cc5066cd529275114bab412261206266289aa4505225c2a36f9f31b))))
(b 110
(b 190
(b 134
(k 0x2268974884a02dd7ba06a90bf4d4a3415ba26a7f27d058089722cad1e4a906b4c9fdd2cd)
(k 0x4ebb511405174cc0ee9d2b502146f54251210651bd50122552999322125b2247f23c84932559d25f91ef56683368ef508b41947134cd353dcf95ab74ff))
(k 0xcd26480840bf429ae97ea3a39a129928c425fa889d28966b5cb53e4d3))
(b 146
(k 0x46cf583b34a32452b3fcc53847a926a59fa829966e81ac9370c251b23cc53fcd74b946a9)
(b 134
(k 0x1278991ee9093478de4f8ae3088b53c0c19ea25194e25ca388884a2cfd4f8a93b51ecd)
(k 0xe14c4cb4b8414d2a947bb422d3e28c1cd9a89a0a74a7c6954bd4e32261354bc448b5053138cfd7686f24c8f688549fa5197ea77a89b3140e70934a0682aa596dd)))))))))),
(b 178
(b 110
(b 106
(b 164
(b 98
(k 0x7fa84712a49908f9cc5350a34472242667d338fe4d856219ee50808e667d26c1717ce625f29274eb45d053dcd6b5)
(b 112
(k 0x1512a47f234f7214a534c9d0858f9ee6993a8f05be2e7b88cc289085358fe4786f1fd1aa1)
(b 70
(k 0x1ee8d12a5a8511c51a5f27411b155a89b9e695274d619e95234fa4cd4411b335a99a548416a2cd4a8ff39)
(k 0x47ca530bcca92d49d26423e2da559a449964683dd1b3350ccd5a90b455193cc7ba523fc054275))))
(b 160
(b 112
(k 0x7d308ccf711c2e952cd1bc9734c2264798a3a9d8453792e08e7319c6f46a249ca62829ee4aa3a4ba26a1)
(b 70
(k 0x7d0a38e92a4b97c0d697669125aa3b3906b4b96a47)
(k 0xe52a47b342257e398633e89d2549735c044a942272c09bd4906f9c88e359433180835a54b52148d79a3216d1e4b02db354a4693a6788a97ecd33d2a0b6231fd4275)))
(k 0x1330f5134650349d0b2a44066e86a268f8cd2351333e32226b52561667284549428999e859f6b70b5334de38a06509013ec5f33d1f98a529f)))
(b 112
(b 99
(k 0xa8c6cdb0b7151fd0b2563fa1687a668ba2681ba4ff23e4e92a479866d9ee1cc7d1bd3906f25c562e23d3929cfef1)
(b 141
(k 0x1ee9d03fc8de27caa53340d13)
(b 85
(k 0xa92dc9cef4e50108d93a725293b1b17e3fa6f150616791a52917415372355213b5fa253a5249d7bbc4275a62c91e3092a23e9566902e9)
(k 0x5497c8d294bf117449464191e6694e60a0211acd2049d294b70d))))
(b 100
(b 152
(k 0x20cc1164814548a8539f51511c5f809de79a147f902779e2db40c87a6a4d9fe3ea32818acc85494f51525e02a1)
(k 0x2aa5f20d1948460a3244c4d3ee4ec09e690c3529040c059e93b6c1bd6a0c2b53347125833e865f1ccb20aecd41a144fde62394e3e90626f595741be6f494a5334c53d80a32a1))
(b 118
(b 99
(k 0x4fe0ca942cff13e85be4f707f8592e3abc4f30bf4b825ba5213f88e1f4a942d061599cb8d0b0e33fca53d484e701)
(k 0x41a6652e93c449dd2eb0b539c042fcbe909c6478404be7f20df223d134061a5b1f6809e2202fb2046742c9f38d52db))
(b 64
(k 0xf947c67454fb4151942c2925f20e4e39a1a9089ccde168990d46d3f3bd0f4e632f11373f8416428bcdd1978a161f3214d54912cbb94a1b01)
(b 99
(k 0xf947cf10351cc71809fd1942c97)
(b 141
(k 0x53906f1044c059e4a53e8591a7309f38a46409c6206027ba067f)
(k 0x27c4f8da8b9e2829ee7785d84b291b4f733cef80a16730e917d0b33838d0ce33dd354193e1ac7346c338be399062ccdc9f12e027f))))))))
(b 118
(b 160
(b 90
(b 103
(k 0x1f690a1ec544ccb4c4b72367da6f43069a4a6271c9c48e9246ce99bc2c9390d8d9f69fa7a1f74938d13aea1f19)
(k 0xb734a745b36c93077a64d26d9024991aa7049afd8a409e6898db489a6a50a4c2cbb4c4754c93a9385d866992fd2279abc48dd252551314f349d312deae8c898c2cc920d26a1))
(b 95
(k 0x17654c345da4c4055e34a6e7d0a78697e1f9163f9012fd19498472451957ce42f9063492e5d9163f937464e349b044dc8d918d2719021529d48cc138e27270ea628c28da32648989fc6f25e02a1)
(b 75
(k 0xfa812746da946f234b52fc8b28c44eba232a511960aa53974862d6d43406425fa4c244fa4a91a3a88eaf0adb161e8984dcbf9cd5581485134ce161ff3f25f3146497c4c24d5298cde02a1)
(k 0x20552a720c472d42a5b67d34c2349386b041e5263a8fa37a84af))))
(b 200
k0
(b 165
(k 0x4dd03304d348cbf5249f0d393a469b982f90d35291a4e9020b69aa4d295249f54885abcc52051b48d432a5377ca3ca3)
(k 0xf306941854c0d264f903579423bd230a15fa36614dc1fd42b5495f2304adcdd1953d4321a4893e8995eef34c284c292a66579254354577a4e65a6e48d378dbe4ff3cd1e51c2d05))))
(b 114
(b 160
(b 106
(k 0x14e9c92c972a44badc264a737ac2548ae673cc678e23391a548a919e52988351ee8d3bca953871264692148f2c46b19d2e910aebbccf4dc954c88d96e6725cb112c8b469e719)
(k 0x2448123cc52942052e2b92253a146f1028d88ca8648a048d3dd0b295b6ada2621a9726e38a272942c46d1e38c64a7348a1c8cf7091c846794a1b5b0694088d29d2269cdce342aa493))
(b 125
(k 0xd29d3a453a2a74a145b36c91033c2d19404b57c8e27996e12a468ce38be50540522af25ce3)
(b 95
(k 0x694bba4a7454e308d36c697ca02214db7499c165939f6a699c5269a94c2d197c81ae9267466024ba0aaf)
(k 0xa72bc0fef9338d68aa0213791c9d15406527baa4b125c06945becb71cd521528599d154e55e0918ca52a927420b1913742a63295495efb74a3ce3))))
(b 160
(k 0x2c4a70694b9621374a4d2c547a362528f15c4729d0aa91295494224c7360a8c5394648a92948ae4b81ad2297047b7c64b142cf33883eaa4b52246b29cceaf)
(k 0xe9252428ce3f8e6748a75792efb38ca3)))))
(b 182
(b 118
(b 160
(b 114
(b 95
(k 0x5347b2350d0ef9795260a4e7dcdce32ba549c69386938c9d47887275831b)
(k 0x1854a87234812164695e9ba262d9c6a924c1b6914a54a11e614a448e169ba42879227bb6ce3549267b062a5e615292e234e34e9821f67b43caf44d294355271))
(b 103
(b 90
(k 0x52e72ef0ab214fd133270f4dca338d27286262919edb669a527ba1a57bec4c6164dce31ed132d87b4b8575f67b1a5134182da347b38df31b)
(k 0x438f6db24c20cf6508e23ea1a34893a369b96d0d2fc84538e2348d614c69508facb0f9438d6af))
(b 92
(k 0xb51bd748715d52a3d39434e929c5191e5392e3d96a41c841c56aaf)
(b 224
(k 0x183210c28f42cb64892a4ba631b121529665ab6c32d0e4ba621787e1c70f1450b47a8434d32598e246835acc7123d2310150b4cb6af)
(k 0x9d32caf2649514e578b650a1ac0886a3d065b9377c8cb4c50d21b214ba5e7d)))))
(b 164
(b 110
(k 0x10d4c49b2d4cb2a49f48419d323e93e4695247abc23cb280a424d96e4193ea1)
(k 0x236bb4947b27ca124a778eeb7a6e86a521a77106916ee2a92ed318da3c4bcee3ea524d9524f8e286854abd231dd0d0ee57953294151efb))
(b 156
(k 0x3bc295de4d98226e92bbd5250a5e8f34c243594a65e38cbb1b697a4aa92dc9f2bd1efb1f650a02b6ab286a0a3b95eb3)
(k 0x40d1e80acc1dca327ca72666205b8da94c52741273598929514b64baa51e2649323c338f64fcd576fb))))
(b 114
(b 106
(b 160
(k 0x10b1b3392297a643bd320624ac4d227b9c443d1b067428db3712f35c4d32d3226029a1523373dd0e1a4a6c4d174caa4f30a92156e152309a653274b5224ce389e61dd394546d1f4710974cac5228d)
(k 0x1430919fb3c4148f7d94a2174d4bd17415232527da0a809228d4c9e609146d348b4a51523d9ef9))
(b 112
(b 160
(k 0x2442a52269a14408a91a5ee529a605f438ae850c13d9dd231b03daa5ee918a93bd3733d2348b6c4084ba348f33d22979a68b88d9f677a35ef0d)
(k 0x50ee3050775269a19e1acf21c8f10a67a0297a1ae9))
(b 160
(b 64
(k 0x1ec43d39454f749d231eea6c84f6535c6db44c44d320d2f74a51e9388953487042c9dee82dc50b20aa6c84f71b3a50d252919d247891bed0143d023a48f69891c9c8f48a2737)
(b 85
(k 0x8d1a45717c6d1ec8324474a1aa6a52438f68b90d21dee0439ac43372247b3a52267)
(k 0x44cfb43ce943423ccea6a52129ef1b0911c4ae598489ec71458f72452342d0f4b83ee466d1179ba1e911273dbdcff3a4cedb)))
(k 0x12936a5d0b3e51724541534f743421afb3393722c6974a2a4bc1501))))
(b 160
(b 106
(k 0xa98bc04331d4911c5433bc1f4675985499c9138a171322ef30b1244e23e942699a42994e2392e3b8fa5985a91c7d339528d)
(b 103
(k 0x534a3235131212d9d2a125c3da1e46a27291314bdf6878d277942244a325ca144e0337159429223392e0b248a275911a28ef7204913d9a689db4b67c823ac48f4c4f925cd31b)
(k 0x33c056293294a7284565124b9625990a15987a2e875098a1f6d32450b1c45329d26a3)))
(k 0x137294796aa6a828b2cc34e5211ab52849d2a56648abc2cd523ed5ea0ba4a3))))
(b 122
(b 190
(b 160
(b 168
(k 0xa1aa48d2ed1d6442853d8ba3b5b0c187d24d3142698a9d7569548a925cbb60cdc46a0a9ba3b31)
(k 0x1273051738c9aa0b1324669a62fb3fc30d224b976579572cce33348105da1c9147e9aa9938a125ca730ca6a3e4850a56d3734aa58b0f))
(b 164
(b 106
(k 0x49c80a1648a4e33b9cd30809fcd35095b2063e8ce35a7d5252b1c8d053468ea0ff5b80a42b3)
(k 0x4da14a529c8d84b19c737d94e90827d2181a368595c4b19d8e8096643aa4399367d9ce90a0205b80a1c7326d66c3))
(k 0x1f6c5474f702862ea94b848512c1285171f54701)))
(b 160
(b 118
(k 0x5ac2ca3294911a4971f4af29c1ee168d92257aa41530f4894e7990b89966097899c46f2ce02a1)
(b 94
(k 0x609d49107152abc9d324a7314bb18285942143173dd8a0baa14895ea9)
(b 110
(k 0x7b1cd0123650a267f112549ce10f0b4047d50a8c4064e4047f5091aaf)
(k 0xb115950850c3d0160a8cbb244515138582163f0f488b4a8e02a90a1524a9808b148abc51a46719222370b18ec540448abd52a7))))
(k 0x1ee02a92bc080bed1f63aa4e74b8c72bd67055342a61673a021cf014151359b0c1645b3dc9f1cd8e2033347cfb475895654645992e318e64863c049f2455e1e680acd86f9)))
(b 160
(b 103
(b 84
(k 0x91c2d132268b9f3373ec86942639665a8f6519f6ff24ea6a6a5989bcd55b49ef2858a69ecb3264c71c4ada9a69b695748d2f536930f)
(k 0x21e1e57247132468d9263487a7b0ae89a62828991eca31c66ea4c041a51e5d94e3e93243848e0aa5a1eadb6c694dcf6c52028f8c291a4e8598249a2623c71097aba5f5b2ed0b47e1e91))
(b 175
(k 0x1435a9c4e72851352c1c54a5d9e689c8c0a2a1578f647b4c5292a4e93289acc3ce365d93d1ed791a4f31ce50d26aec1)
(b 94
(k 0x4c5327f28c930a11d8fa8098e86926a500ee1e7f5091e4a850c04fa60acc4c98a489066991abb)
(k 0x43d1b20d4309d89af24dca146e63013145649587a2680a2e4d5134063655cc53dd4346c306bf01a99845261e7fa8662a032f0a39a9e6263138098ac9))))
(b 100
k0
(b 164
(k 0x10d041a86024c9524f880cbcf746d4346850cbd274a54347cf33ed6ab349413f03a192940d4180893c15015064a79b1c81a4ea095950602e7)
(b 110
(k 0xff27d6d2a54344c226a127dff0b0b294cde5648d44c9f4d53f39850d950701)
(k 0x85a7d4b202a13ed390c17da0a508a90b573a524aa5ec148caf4e4a185a640a987e05f68695e509ce48a7e89a3c7fa025d847a94935495e3781f552bb284c11bd3ec7))))))))⟩,
⟨(b 162
(b 126
(b 100
(b 159
(k 0xc92652345c246aebf454204aa4c9228b993131323a8c9449172f)
(b 179
(k 0x1417e9dc11cee328e638a2a9d21c4fc71285fe154655a9fc325021288a246532fc990aab3a085367886992871fe2a89)
(k 0x13b43cb508abf4ea991850722c0ab3f449167d8fef745c4750d59a4a8b92f495577e9178a8891fd1522e7eff)))
(b 116
(k 0x8b244b3224752d47f8e6246913dd6e45a8499117458e64190e489ee9d0a24c88aad53a7b9de7f)
(b 95
(k 0x7f1134e841ad4fe91aec730e93f82f9fce636a2ab3)
(k 0x125454c73ec54df67b96691a74ef254ad0fe4882d5667f14d17245420449bd06b716c731fc1bce6b331d3b130f25991212574bfc7348d453dc834e922778ef4ed133a55a8b))))
(b 156
(b 179
(k 0x5557d3b2242a35392a5e7ea769891207f5aa776924cc38ca0c1fa8955932910fd4495261926ad)
(k 0x4ed2256887b64bf13b8aa64ad93b9d1945c4365e649fa4bd3b8ca629185fc9487a8aa0a629cc9d0d12f5ac650617e7145d232a55aff))
(b 116
(b 105
(k 0x20f3f13b44a0e27677164692d5537ec4d4309dc4dfa9fc8d1722a9fa0e4954b0da4ed5dfa49bfc45c7528a6e4493b8a8429853f32526ef)
(b 112
(k 0x1e4891fc5f2cc65274ef2d43dd1259a2e7f8fe77a0c1d87ea247924cb31579ea4a49bbd463f91a3dd2344cff2d54277)
(k 0x1ee774355743ccd54c225ee8b8a1275174ecf793a0cef1122247124d1512f3abbc8d519323f9064ea441fd668b9224987b89f3f3fcc33f54220d3b01)))
(b 121
(b 100
(k 0x126772d28993a49c9c8f0ea3b927190229dc53899de82926b71ce77893225571c4a9898eaad)
(k 0x838096ca9274c72b48723c17d324e9224790e548754590139aac05f82c05568b90648aba93125245161069d454937b8284daff224913be2622677cfcf7524b348e0ab7))
(b 166
(b 91
(k 0x4bd1541d2312344a76aa83faae2a22aab30cbb0895596f3b4183bad48951c4c14d4666932ef)
(b 111
(k 0x16e6f1567f0cc771ecb316eaaa2e7330c186d97f9de13b3b1fc9913ac3899f68306f5ba3224f69184ad3ec9939cef4199aa3)
(k 0x1773b8990d6d3bc54d3b89c042f8a71509da74615b89e1b932559275453d61a0c1dcde5687f9564ea3)))
(b 111
(k 0xa9a0d2f2dcef334519064899a56c4c1bd6ef70836c946398c25d9263fd9a4ca0a08d5b9230520ccd778ab28cb72ec5b952489cc264fe5b93a18552830a12c906568a9154732147f2fa4e2717)
(k 0xa8c4cb72641bd6eef)))))))
(b 156
(b 167
(b 82
(b 126
(k 0x44cfb2fc95141459fa9d1178ca2699a7e8aa5291a820eb3b4e52997a6497)
(b 84
(k 0x1f689c2c499324299a4493a54ad4a09665d9cc9713abf)
(k 0x12b395452950466aa4972fc82a624b91e5d9fa8aa4e85822c898596aab11e5aa849525e325f92c20eb593a7291a521e72987831ecb5f25cfd8a92f1555f8c9155444cd397dc65013f61675)))
(b 106
(b 92
(k 0x2732341482844b35058a9f620b3944d0b4a6023d038c9e0e20a898ca1694838cec6d535293ccc98a9d428285c54a69c80dd2e369c45b3591ead)
(k 0x35ab51923c48e72454a91ae529aa0268a169788f1ad0b2b4d1a08228366b13b8aa8253364a94bc9717654a2e321158ccecc952d0b48c9da164ed0b8a93591ce5294be0a89))
(b 114
(k 0x6123c9922cd1152459325992ac11829493256a4c265a2498b643860bece62aad124d41415169d)
(k 0x25d5a1dd263596680a32404a924c4bab5192fcc45c4b68b8932a5159498682825e0a499d6621565b1329714cd924cc322e321162d9a45fa0b0b21cb520a7331e828f))))
(b 137
(k 0x48cec848809fcad244af4ee3e2d5234be1ee72a5330694b9225a9662a4832fc9724c44a44fe2d4892a51e0fe892b4a949c4723d5f13)
(b 172
(b 175
(b 202
(k 0xc14544e9825a8e6549de49a3c3a96a7997e2ed227f1438aa0e9c89dc65073bd12af)
(k 0x898c98249dc4466c2489fcc30c148e128aab2bb25c6067aa1ac2161abc554b8ca8a123aa8f6ad2328aa46891fc9140672af))
(k 0x9dabc4be2a202b54ed152b63ea5852e633591b9ca913b9fa12948a92528ca25015847f57839a44a92b57618299274a92b48acee62a5c4c98883c550f44e6a808892445f2ec3aa7ea0aa6af52e32ef))
(b 117
(b 179
(k 0x9aaa280a467f04eb46a697a46bb3cd312450b05b4498654a622ad2f24d0b274992a4fe224992a4915d92f19)
(k 0x5dc3d234249140443d2f7e9168495286a0e7da0248bbc0ff2f8c8464d2ab2a4c94592e6194113b8ca4ea59a425f193fad4c94c9230b))
(b 177
(k 0x14b13b7eaa24785a984995dc4d1748c3485abf5414c9415f9f70b14d9397647a2e9793b3bca945d2f42e3215f234bcb54ee5242cbb16cef0758a9fca123d3b4a68293)
(k 0x694c48f2d44c8d248aec999f661a824583fb45155d9230b))))))
(b 180
(b 106
(b 112
(k 0x45d7f3744d190f779a2e9aa169dc1418d6a226b5415224b9fe778fe08eab415124392a6b0de488be0ff1345cf748cff5084bd1a6f4492a4bb443bd0b08d1a3f91208522ad47f1d4694992a438d6bb)
(b 137
(k 0x5acd5122450d45d3385a3cfd)
(b 167
(k 0x23c2730b47bccfd0a17db4420abb3266a5face8b8bb44cfb2b4612fde69310166829b44fd8988599335829f6b397e0f747b34931bc505ef13272bf534a328264a165dc15e689)
(k 0x5f5acd485bcc2630b8b898c04f739d1348c919a82d5770b7988532549262096b5479464b8fe2d976379233514c6b1eeb2a825a952648464f6b0a3e16f344c14d1))))
(b 114
(b 126
(k 0x3fc087139aa2e7fa74ad14c76a265692ab7)
(b 111
(k 0x93ac849d7d05a0a53353cd0d0e30cd3aa4c7b3b66a8693cfd043d325f2744b2a4cd9a90e799fa7f0fb7e8de298372b4a93dd068ba0a09d1bcd487498feb7)
(k 0xa0a523f9e6fd4d50d4fd17226869824ca32669c682a2e79a4493)))
(b 90
(b 161
(k 0x48e87132b682952f70a1b24bf94a3212e5f94689a0bfc43d0544a8a29a66569470b)
(b 126
(k 0x18cfe9916d512746f3b4532fca3099318de2994616a9d5f92341)
(k 0x2da2e3f94646475274913052938d05112669fe6ab525c12335a0844a44753fc9351a2e2449d4b85aa0c913fafc2829a93d82449260cdb0cd55d435fe8b82169725d2442d2e3a98249a533545e0ac9)))
(b 82
(b 126
(b 202
(k 0x9f9fa992dca314c265665b92e0d30f154535090a4893b1304acfdfe5a93abf)
(k 0x264a314cfb3b4ef2fc11d46299224a92eb710b7fa469796e76c44215068593a6386f2649d4b8a62649d519da5f8bf25418e26a13bcb525d6f61))
(k 0x14920cb096e3652f4c513544b73b506a0cd4531ee41a2685bccc720210b44ced3355659a0d6a9181adb2ab14d2325d22fd0f35196e5a917274fd48c15d2ab7364f3418a6bf))
(b 66
(k 0x917e92eb716ce31262445aa4c8125487434a95b98e8b96608182b24914bcc4ab082bcd1217eff4fd266c9fa689c63f5174fcf334420d4249afd6f11)
(b 74
(b 126
(k 0x4ea5e265fd0410c913d8aa469de318434b8f72b4914bc970ad4894241c4e82b7)
(k 0x1132747b2cc9709764ace3490e85a9225de68ba1ac714c26ae31b2439227189d649e74144546434bf3f4f34e50b1231111c2461a5fa228b891a451728ca93fcef7ed456e83))
(k 0xbf2badc4b38cd94143711c5b14cab24c6b041bdd2e4896a20c975fa2e1922f11c6b88a121067d9da4badc996893cb3)))))))
(b 168
(b 172
(b 106
(k 0x22e7fa763faa65f2249ac2ce713f08d6a4c5fe85898cd42344c9c1527b42d6e3a8f344a8477a927989339d13224f74ee7e6b)
(k 0x4a4ff44c911669885b8ef6149c6b3f986378839de93274231ad7660ad412e932fb2416a9f89325d429ca77313bcbe638debf))
(b 167
(k 0x24c265619ca529383fc5ca14c527305299aad51909354a2e59982c922e7da3a8ca26f303fc45294ca327db448b9a29fa4e508934d4771fe62bf)
(b 137
(k 0x7f8fad4bf1fa122b72a49330c509fd6b1301fd32c35a90e4997e8bc2cf7)
(b 177
(k 0x27e994bc79a761615bcec8330dfa5fc4ccd45c4beaa5fa6a8b952769270b)
(k 0x2fd0b2cd314fd172a497bbcf33ec16676599de98a7e54840a44ef2a47f5a993130993f9a2889de5d9f66487f244932ecc9899e6c1113609267b99a5da4a6895f19)))))
(b 174
(b 175
(k 0x68a6a799cd19245173f4af28cbf08f5a95ed90a0d15a27b9e68ba627e87e9bd7e3f5465dadc2a62e60ae24397e489922e28f4c45f2ecaf9aa4c48d1e14b5acdd0f55d2748e6a2bcb723e2e609e705)
(b 159
(k 0x23e0ab5057cd60ac91cd0d3f471b44bf0af35922649fa518a36897eb7)
(b 163
(k 0x17e8cc14d9093c156a912a40a6a256b2782bccd1017d9331508de5f9a25195e5d952b7)
(b 179
(k 0x8f10f5494644bccfd2fcaf0e36490738d6a7e82be0a8f54ab411ee33656a7e98291182285372eca95a88e4d45f4446f0fd97aecaf44adc2456e71932518398c6afadc5b28d12d1)
(k 0x3249113f5ba4e9a8b32fe1e7ea0e05b4b26646e73cd33)))))
(b 159
(k 0xbf3123cfd06b5450d57aba4353516e1fe8cc166a86923395a9822ddfabb2fc2d4894c84656a8b9fc9fc45460e6b36095a176ad7197e11a218c6ad2247320d352fc972227d97ea0a8d6ed1)
(b 177
(b 126
(b 167
(k 0x52d13139a5a2cfb1bc5338c45a5288a2f450abd4d7b59cfe8bc9417739459fa0ff1938cfd4ca533513f5a4fe22299575fa7da0ea309a9fdfa59a4a9ca52bf)
(k 0x1231a4b53049916e5d91e4bad64a95a5787f4c9462be7f4a56b2dca30694ecbd6a1464aadce317b2c93234a7677131555153a51a46133573f4f34d5830b))
(k 0x76a3c7f21cfd1235093a858fe7eafc44d0e8ba16868933350513957c2c2dcc139aa5e60fda5d5420dfb3512779a6b451134e932299275d19a4ca16549ce82ce56abb))
(k 0x718fef32fd0d3f43fe0e59844abde6439fa71982bb0b55185dc2d37273234ed6e42d233dd82176fd718a341c9bc44f3434c138cbb495fed1)))))))),
(b 97
(b 131
(b 199
(b 168
(b 81
(k 0x4a4f583b546936c85082cbdbf1b)
(k 0x88a42d507f21cbf6a906f51be899ea4188a106c12bd32688de5f99c38852985ea72a72378a9bd5325ba4c3556aed07ac5e4223e429dc5262e8fa626b1be0a389da214498997ee1))
(b 162
(b 112
(k 0xfad54141a51e41afc3d8d27090b13)
(k 0x6b2bc7123c472d483a0cb30d98f8fa38887d45325f8419a2995bd5b45ce747cc5236e12ccc35323e62a2e8ca26689068508cb561e8b90623c673448389c7468906fd))
(b 177
(k 0x63b7d212326fa42c13b4e10492bcd230a423888cabc974c96a8f0834c9c2349da7497ed1)
(k 0x13394c1c8688f465054a4cb076d451f114e5aa6fc6c1bf194960e948a2b7d1989ba4fd11b7091e689fa8ba2721))))
(b 187
(b 95
(k 0x6f9eaab0f58c83795f09304df3d5c27e8df384f5689dc185c252a327aa365992e8f156689467e9aa7d)
(k 0x84b94386127e9ea435053f50994a0e2128f20cf66fd2c23cc2998fa6887d2050a50833b543d97ee120d35464ab07b908fa9797ed124c6c10f29afd214792a6f9063e829afc7b2547d6ab1513))
(b 181
(b 183
(k 0x47c45091dcd13d521034a45aa70ccc0d2d5384f5a9a0211e419c2d53d501309a285122689065aa0299)
(k 0x7aad5011538091e879ea4c92117e349330949696e103cb8696809224c90611ebf20d8a688214d6479a3094056b33))
(b 183
(b 91
(k 0x305c2689dc951f4a10c151932d50f689a227c97e90a1a8f)
(b 67
(k 0x531dcdb31cdf08323dc32110d5b8ee3598a6096a4192ad50a6359063e92ab7c0456e1eb7a8e8690ad1)
(k 0x816aadcc748420a7d6f943011d4d11316a9a223c77848a36f86956c8f90a22e10ea4288f37cd214902385322a28cb54265830131c8f3441f27723cd2e11f49353)))
(k 0xf34b56dc25ab948c9d280c1c2851e359a2a5837cd6e71fd4323cd11a4615a81a51ee139d4b2d4c14cc3c8cab6849a23a57b5143890aadc05333956b13)))))
(b 147
(b 187
(k 0x475be8120a6f9a22c9425fc6c7aa4273a12729f2888bf484df8d9e41554e6a94a3eb148b97e3f9b26885164aaba0b1346cae9a30f445be99)
(b 181
(k 0x132ff4eccf2fd1b0af2fcf28d93289902b30bb8794a8497e689eae3)
(k 0x3049147d1b1e4b349ce30d30f31438db662902ff03fc6d7e10123a42a71c4c76f9a274853cd30144c348e224bfd8271887b8db72f)))
(b 155
(b 187
(k 0x1bf21264711e48135ca10fe7fb6cd924e3ca1299a1e7289237cfd4ece54c8a1c85654d5092dd0d8d98a91)
(b 193
(k 0x80882df314d52fc55284db24e8da9a7e9b282a1e83a443d61a1bf01485053fe62749b6405213d4d923d660f56f8926ac9d353147924501838f5404ed2edfab5)
(k 0x34bd60edf484fd364bf22698a228ea1a99a4e8d96e838bb7ea44c5)))
(b 119
(k 0x7196a50923171093d5c69aafc871eadf434d1484ff0fa11f171ec852547d1fd7e4384861ea724224b0f414a6f53f4e92edbf23)
(b 111
(b 179
(b 199
(k 0xd1354e921e7487e9ec477a9a34d404879f6a1a5e166028d86fb267e964454bd1b7a9a3372628ea8630966229b27ec8474a8a5da42e5)
(k 0x2b4e940448b9533264fd21443e0e41cd737d31b19a27e9b213283244a12ec851c4d937cd1a6891424b33f4bb3455723e7fc0486c6d0f9b8f53655b72cbd21))
(k 0x594cc43c8e0bf6dbd5013a68690a667107491ce250a672f36517))
(k 0xaf3d47d31c1c55ba990a8bb7c69404a195a0f59494e74cf4a99a2539be74bed051575f99e7e94f2191a02db))))))
(b 91
(b 187
(b 159
(b 137
(k 0x15188a6253c345ba1a7295e8ea5f093f4608fa5385fdb42b1849747c8426aaf7e85fd44f984a1e2868cdb5134364211af9215252e5132fe22d1)
(b 132
(k 0x21af5444b729c8691925d32a1a6e4e4f54dce5429cf0510d30a224ba329aa3b132126d9eb2f)
(k 0x344a72425f890a947147e26f53a420d5a97a1229e42465374844364a9bbd4e91f60adb16e5f95a97932829d247982d7)))
(b 119
(b 132
(k 0x134fe308e28f1ac9528c90a9cb71f418d1e38863214871bd7e498faa1)
(k 0x5fa0a97a42f546cbb434fd32ce90a11c47d7a873bd5091f65e74838c3e421ea531f47f3a4714848f82831a8d253cd2107d088ea5092a7e83ec6d2f2a8c236b3d4edb))
(b 147
(b 95
(k 0x10f45d0910f9c91e689ea0e3a3c6cad1c4c12e6a6613949ca2289a131d2128da6e73972970751fc7d579a26f9ea55cbc3d5a63e8fe6a82995e55b4d764194e85)
(k 0x1c54a6d9ce3c9a65ba2f3b0a73d67a848c7c75113e509304ad33e424253537d218293734ce32fe5f1b))
(k 0xe901cab676f5304d13950f29d093647a9465595a539a21fb096c98299042c3e42979ae84a1a688a7485b71b14a05db548f30a94bf254c11f6366c82bdb25d9dc931f48323ce9424f52ad32d3))))
(b 193
(b 159
(b 132
(k 0x137414295a6748e535d0f3e55e6dc6434d82578fa06f579f46b3066e7cc24699827cc445c9325f94af5)
(b 137
(k 0x232e50775797e4998309444a721e7e88cc252528d5e11eb92bcd388b44133576894d6d823287518e35760dfaf511e2bce5052dbce782a128f20cab306da7a8af3d4d1305c2146774994f21)
(k 0x5f926f52dca732ce308f5b94e719963f4db28c49b7cb729deb371377a996539a30f07d5186fad45f4c91e4594ec10a37aa124197e749a2609a642855b4cf54c91e5b94ee1)))
(b 147
(k 0x1dc8f699563e9723894653a64e3284c12029fa627181ca14c138cbf1ec690775795699699b71b)
(b 131
(k 0x8081b54333124d187a6e72b14d91a4c144c72982388d5364c138c8543666898fa73a649ba1e6d9764789906b428ee47a94af26e378319350aa16a9a31b)
(k 0x87b7cc136435532af90a6ca1f4d1c40d5821c8849c51a3290b37182e526e98a426f8aac5121a6a627e889a377357dea1be90cc4fd36d5b9b8242a37e91ab5265b2838242b59f9fc7141e1ee7))))
(b 147
(k 0x23cd2a529cb728413d88b5531416367a932e32123b91e7a82a7099ea95254dcbf8d8d23ca764ab4c4aa3601c9ee0adb1eb132fc8b5689bc6d1354d32ef)
(b 159
(b 197
(k 0xa71853922c7d2fd213f453ccc1855a628fb5334c3d50a999a6a994e9913272a128f95b13)
(k 0x1537aa0b07164d52628c9aee5255331aa99a3271aa60b9a9ce4e54fd35829a60f5a69cad789d7d212326fa4a56ab70f))
(k 0xc2e31fd0124ce926ed523415afd47d1d7a9aa84b641430f4dcf571b144dd0f4ed8a23d3320cbb4c8b2414992fce30a16acdc284996a9ea5bc3e36d3)))))
(b 85
(b 187
(b 119
(b 132
(k 0x11e3eafc6f1fc871164397ead24c992eca32e4389423f8e3478d641521708f6498909ece35d877afcb94bce33cc7f45cfaa5)
(b 141
(k 0xe4935fa5e8f1ec8895ee920c8ca22d137c7f0fb49a5e709c6126af3a4df82aec928f6978fa0a55d9272556d2f7d99e51897abe0a174b71fc935fbd4879c282a32177052fc833f8bb1ec8323d2721)
(k 0x7b8494c4be122960abb1d29092a3e906688a55db7cef2fcad)))
(b 131
(b 95
(k 0x2c8ce4a942418fa49977190bb3d5218282bcee7b4dce3346121063f92a49bd451696498fe9fa42e54be26e1)
(k 0x164e13b9aa498e53e9e42ed02708fa1ab2128f053ecb31b44c053a4b860a3e9f6ad87d414fb8da26a1))
(b 147
(k 0x14e5f46e0a67b6cdf3a45910529e366ca261b6d952ca74851377a9482a2e68a841de81569e6439b23e9d24c511424f93d54a689be7903f904a15794e688d51fcfa7192144d2538d1b3954a99)
(k 0x1054edf24cbb35414a590a76f9f6321047f38da2ef0df8d99e1d27f35c485e6d52dcad33c093c76db3d7a9d282879d0ccf90b6dfea1))))
(b 147
(b 131
(b 95
(k 0x26e82a023fa267a89b6b1ea4a8b2689423bd4c849768da020bba5c15ca688bb4947720dea61)
(k 0x1ca79829dc52d1b829da6c9648f16b82a8469014e436522d762f9a26a9064794620a22d4d4b50b1513))
(b 159
(k 0x52c52cf523d49409bead4bca513982a5e6f9a2528fac53551314e6a8fa529a299)
(k 0x6d94aa146c6905094dbe6a9d24197668a64954ec242f31149ba647b6aaccc5212509ea7f9e60f2629327fb54813d4e5529a2e3)))
(b 131
(k 0x1eadb1351b4dce332c1e4ef2d4264631b50c9a1431b4ecc5088dae029da36628b2999b880a7699314b550c4154a4cc6cc243519484f34e5293d42ed6e14a5dc6ca16292b09a5b541dd32d9)
(k 0xf52ece94049302fd4287b54d171b1429640d0d132cd31484fd5a83a60241a1e909fc484fe53b6c38cf59ca5298a3288a42d550bfc2324c9854b6aa6e3d4e32dcdf898315b70524cdf40bbcd9))))
(b 147
(b 105
(k 0x26f09484f5090a3c6b405b66386da0d25414bf7abbc1eab744497355b65298ee31218d9b2b3)
(k 0x2cd47a5a027fa3e67a84ef31438cb33bd3130a3a848f61ecc74b96ea512e4153f1f4d12fd23069538eea5284fe1eb012bcc7355de212bf365667184252b534cc52cee639064794375365a699))
(b 131
(k 0x18ea524c8d4ccc525452daa49a8418483315aa6894299)
(k 0xb9b8c0a5b2c6cc26f829d4b56985b65bc8c3072352d6f62ab667932355014856f23cc72cc405be991aaad1213fb3d42ff133539ae1ca40c6429d07232b5325bbbcd9))))))⟩⟩,
⟨⟨(b 155
(b 187
(b 119
(b 102
(k 0x3d83d9fca63e8ee9d1b4455161ecfe488aa3b8faa127c1eeda8aaae22b491eca108a94e931b494fe99)
(k 0x472bc578fe4f92e0e2976aa840229fdaa854b8aeb115e5593e31a128f11b3f9625197e5597a3893a1464fa142fe865e8fea12adc208f4c9fca3134551d4911f6ae77))
(b 147
(b 79
(k 0x12e715fa844552e8da12af07f47aa284823daa2b4b8f6b130c2fdaaa2a42a7)
(b 63
(k 0x5fd2125a46d5c3b85a6127735686538a32aca723cbdabcac236aebf90255cec25ca727d4f4893a55846a8c7b2ad431b)
(k 0x28c8f0af9face3da8423eae1cab123d224e86aa8ee552c52642156135757d430b)))
(b 175
(b 213
(k 0x2c4ee53a44388ba4687214e5d23445424b2a125a72a4274a1299)
(k 0x4b4a6a370925a50b6d1511546d22107a59ca8ddb4a1a3715508a8aad4942532d51423897a4c9434ae8e0931fd424cb951ba791b52e5f21))
(b 98
(k 0x182bd08d9fcc14892b1ed42478a1a76772848f5e9641dd7a5391e7908e7a8d614d4e424f528d45484a73b82ae2a7f28d512fc518be358a639b04a76a91e99)
(k 0x132772ac14f43ab9560f68ad0e566d83ba8d323c87f2ac29d7e55d0cc30d54bd44c18da44ff)))))
(b 175
(b 180
(b 102
(k 0x52752acad1e4a1296a7a6ea4a0255a8656a5650d2f90a74989575c66e95a869da5eaf)
(b 94
(k 0x17e50cd49922c50abc13b0158af44de36aba86838595e9434dd1b41c35ce35758e6aad)
(k 0xaf50b54932f4ad274284ab3f95e4995aed28c1c55e4f91e6dabe0af38ad491234bdabc243547f5a95a1ec753547f1493aa3d5ed7)))
(b 173
(b 186
(k 0x116a123cad374b109ab956a56962752f45b5cabda8eb1a74b2ada65aaea397a0b2a72b4b127eb34b)
(k 0x44c9496213349545416ac6c4ba964a5513b9621fd4e47853ad4992b4a12f6af2d0389d52629d324695a5e9fe509414b5511dd1b28c933b53b01))
(b 131
(k 0xad25f0150ca72a6c9a870912fb7c84286d584a527694e979c274853a137f90d2c2bd3d28cee15e7b214a35389d28d62264852449328c8b29d5b1b)
(k 0x2aee94b4af8ea8d93b0912142686979c214f432bca32c72f809210a780a132544dcb31))))
(b 173
(b 168
(k 0x3049d17a4e95ea88a9a74a71e4af4bcf60eac118c9d1f47f51ad41f499518a35a9ae57962668f250c6c4ca3a97bfd1517a4c8f25895a579967f851c6d3b3b)
(b 105
(k 0x13590d2d1f50d290239d5325e8f27f93a699973b)
(b 98
(k 0x11f212c428d294c96ad51af151ca479d22dae546cff90a968ad0c14d864b83ba5d7a8a91f51)
(k 0x11eab28cbd0ee518f647a64d71534798645a2a51ad435d353a4f5455515a8a8ac4f5456762a2b129ca8a6a29d1e3691))))
(b 180
(b 199
(b 102
(k 0x18a72a4280a5e65a7557286809c22b58aa8abc316868dad266aaf11)
(b 94
(k 0xbe6a93a608d66691647aac202713eabc55cd647af419abd44502a493a90aaeb10a1a767a708ea49871ab996ad)
(k 0x15f57274ad091275624c91e5f97a4595a2b46b3148f3855eed28c15a99579224e90260a02d7)))
(b 193
(k 0x2da9f058cd4e13f8e15797aa598aed28c406568da96d70bd316c6708162e146933352bc9d31636a5a5c2d60210ae13c8c20fe9d4885a6369d62a86a7)
(k 0x53e6d630a7a1a96849ae9ac7c15abd38697134fc50e52262d75e5299ba9684bfc1e6026a97a56860af4752b6ae27c932b48f3847529c79669232b)))
(b 117
(b 183
(k 0x20499444e10a71dd469101dd469923e6a50a8611ea17081d546b50979e8f61ed463994299808589ec5323c2f8b49ec7518cee94ab26194e8891e404a632a8d2347)
(b 167
(k 0x13eb52753b265110815aa7701284e1)
(k 0xb5045aba960266027fa99235713a488fa3ad0d6b1f040a653e4a50130ca32ae72a456b1338455c814c9c2202912663e265f73b09f70b262f55309f5ea23571b6029a8275f6bd246872b)))
(b 131
(b 183
(k 0x265aaaf24470a02a8a9d290753166e122a72c49f4ea960d29d244ab70d1cad055a147b28cee0e19e9a427ae5264f6c55383ea8d6206957bd497384812c55b3b)
(k 0x14ec514b58932bd95a2c82b53a50d0c591f58b1f0e1a199a7d95b2b))
(b 194
(b 82
(k 0x3b5627f94e90b84b512139450d5df6c511357af258a76629fe5e85aa9cd725cc3314ff3d81656a50a9d4701)
(k 0x2969730c91384c513a4b98a3cac4898ea3360272a5ea19c262abc9d8754ac9d2d602a5857cad1370a34ff))
(b 105
k0
(b 201
(k 0xea9f2d45957c4ca768dc0425e6a578f25eb84132753fcbd9a9ea508b54ad3b46cacbfe022649d8f25a8fb1b2f4a162830c6c794ed2b44cff205c27f)
(k 0x8d96335374f51655f52c1d6a29f4ac1de3676a12e1))))))))))
(b 165
(b 131
(b 175
(k 0x12ead2c4297094a47749d1b5694290a4c11715428ee529525895ed515957c9a28646568ad1ee9610a691e66ea7)
(b 187
(k 0x42aacb12f41eabd44942518f25492b304a74ca7c28686409528d94346c7d3b853d0ca11471b4bca520512c5)
(k 0x9b96460a86a5a6f533148918a44a12a59832f024a64a94f98aa490a27c9918434ab485a384fa8c7b214ad24ca9a9c6d5f)))
(b 187
(b 119
(b 103
(k 0x30a3ca73d4af28c23cfea12f471)
(b 82
(k 0x12125cb136d1930c4495e6da36a704eaf6aea190a8d847aad0213e534a4a23e9dc1f4ee2993750c7b206426d85191e454949f1eeaea1)
(k 0x28c9729c44986284af28cc33b88da748907ba19168d8faa15398c09722a15565298657823d15a1abd1271)))
(b 115
(k 0xabaacee0eebf4495e49c2c2adfe519624b982126a12a512f30b1668be2991e6087f1e4ee2c87a9fc8123537515129f)
(k 0x609627b23c2872185850d1f213a4a92c43f8ee53953457981dd0a7f304a923d3ea1050912ff24d2b2048d1c5e64293222a7f2347923c7b2a53ecd)))
(b 175
(b 115
(k 0x9325c7f4848912e4e8ee6b9013f95e2a5011dd27310ee869ae479fe94a962968d4352944c1c57a3206949ab4655bd014852e04ba251e74d5d2194846a24ad28d09485af15)
(k 0xa7071164991e6b88acdcd724d3b432344c55e3ba9a54b149907b7f91a4e8ff09d3da02a9224939894b3fd2750d3551e0e23d8f0ad4e94e44abcb1cd54709d56a0290d0e2aa1))
(b 167
(b 115
(k 0x2c423d3e50962a940527090d4d264495a80c1c25e76112974a5094fb046ba528ca1315)
(k 0xa9454693ccd708a9fd6a4ed372b54b57c51a124bd0cc34bd528141c17612b1a4e3f8a1c852b4252d4c5370972bcf651c042a53aad3cea6a12768391e1af3b2be2a7995a1ed3b2b552cd))
(k 0x22b47119a6a02568e33723c277152a53e53a24464a73092e08f30a04a154ae613e9bc54a926ead23d9aa9c6cc1)))))
(b 175
(b 156
(b 180
(k 0x44a3c11eae90942769fcb12b44a57a14f84af49944a32509b628709464ed569c2af022d7b29448934a4e135d5a385b697)
(b 131
(k 0x26f0902cdbd2756a5c7f30d29)
(k 0x2bc2beae44af41ed5a58a7a4caa48991e5484ca8693bfc9d50850a754b4348914193921a595ed75ec1d2921a509526293209783a863fc85094a412677a99ae44d5d7b23)))
(b 158
(k 0x34ce12f608954abc9750d5398a366a857a3658a4ead2f5a70955ce5107a0a929eaa22a7512bd3d98c042851e9ba524995a274c523ce14a458a52bd4b8a1932a72c4e12240aabdab95a70a3d5f15)
(k 0xb583c8435653154244257a8394e42a2a4cc040499ad5aa984a4217ae5919aa15e6b922b514347aae6aa8ea148c252ad4852658d5722c7f27ca34dd12bd8abccd3)))
(b 115
(b 167
(k 0x15e4bba50904f946e560891a7d2f11ea1a96a90d79792ec174a0f2911e2381ad12af8483fb95234ee529b89f3cd6f4dd3b05b448d7292b52e13b25e86e9405af15)
(b 179
(b 162
(k 0x2d489544a6a468abcc35e2a5195f01023abd526991283ab4224a651ab2224c134d1541e529f)
(k 0x12647c54e508fa2612044d86bf578aa4ef30b58a9522d4911dcad25d3a16b296089dabc9113b6b8a5c253b94a8a9f44ba4142ed549ae3b96a12e899e89da4c8927cd78a94701))
(b 187
(k 0x12123e52a2a2a57b842a6a657a7a6b8e552ca994a2a62ba420f2935d3e7998a70a12f5)
(k 0x1dced01a68e0eaaf23d6a375131579a0e0769fde71541d297a9a72b3a43d6623b4f554a7e3d54b50d3b25e2a7292b152a1c7d274a43362e62c55e6e1))))
(b 180
(b 100
(k 0x3cd132654b2a5174ece540543113539ca51d2b4a48979b8450d427098a4c9028ba76919ae54bfcd3)
(b 105
(b 94
(k 0x70a2ef34ece902a6974776c4d073141ec637089ac5d514eda71b054d0e6aff)
(k 0x13ef5066cadeaa73a4ff14e95a0e79a8613b76c5dc26b83dd2c992d54360c890ed1c4475a9a644cee26213470a742952509323c91647912ed35d018d88baa5feaf))
(k 0xfecd95c5c51e4e80816a7f669d4c576a471b3a4808fe4f9014e89f4593b57a4713011d5ecd72942849aeff)))
(b 167
k0
(b 185
(k 0x8db343a4f58998a0a189a92ed142f31294fbd5c2a90770acc6ca6af7ab4c2a52370880c6d2f315230a3c6e7e6093a2264657b85077a9a6a3)
(k 0x2aeb49d31327707314024ea71b29abcab7a92e6e9d2d3)))))))),
(b 97
(b 175
(b 172
(b 114
(k 0xceab1fc911228b2c422dd2808d64896273)
(b 186
(k 0x12e23ba53e7b1bc9107b4b9466e96277)
(b 78
(k 0x16a33922558e66191659c240f6454fba427f1a978f63783d946df1bcc9ab8fe87966dd31c2629f2acce63a7a5096701)
(k 0xc0ba52d2c4ad25a56a2a9786fa24b52449faba1edd07f55a623793f0106b2c4de0d6892c4ad28c7343d3f09))))
(b 177
(b 100
(k 0x256d12d4b11621f74d2652f6890f2d16a9790e37c542aa2297aaedd)
(b 118
(k 0x4f40fedd22cd25096a35ba4749babf)
(b 82
(k 0x14f80906d131c5467a979f64597e6753553da2e917608856689065f894a666b151a239a528b97edd)
(k 0x6945cbf2d53b0c4a90b196a2a176e9454bfa6a029a874c84d1374bf4d652370bf5890e176e9458d1504b14046b374e66d))))
(b 168
k0
(b 182
(b 180
(k 0x48aec9715720cfb115122d5767f4841badf6496a68a42a3)
(k 0xabcb5a2a320c245629092127c7f37c2d4fe909bf5751b74bb2a2239ba1dc47345252a33341c52cdd21a6a45d5cfe116d15d89122e42e9))
(k 0x13505acbd465fcb4b108e3584a6c247544fe11ca5aed163097e22c4587ea155cb190ba4242a9a68a6caeae99c5414196cbd09bd95a888c2aab2f90a2a998c354c55534a31463f91241ad6aedd)))))
(b 167
(b 180
(k 0x12748d5741417f2b37cc993a1e5aa4a0892ad9c224ce6920c752d6af3b16fa6a42878dd2ed214964f17)
(b 195
(k 0x20f6774ced2928c748a31fda25d906359624c8816ed4c1473584976283274d5197488cad49f6e83fba4b14951d1cd350755aa8da32f)
(k 0x3a49f2c4bb4842d737849d29793b4be4ee743c08b44c652197a6a5682ee0b2f4864e1d34b345212fe1f29)))
(b 179
(b 162
(b 168
(k 0x2a52b1cd373244f60a5fa4a39cbd150bf959325ad1c5ee3f170ab8a9869298e599625f8e73b)
(b 189
(k 0x3a5252b44cad691aa695a8c4896a3497ec31476496274a4aa9d34b58ad5ae8ea9c1517)
(b 182
(k 0x24ac715764a8c7b244b120cb5086359063d8ce5884ca44b551cf4534ce488ff15)
(k 0x29b152447f20cc31be5696a4186548a8c732fc4bd3b5893e489168ba4a5f8e60819d964892fc0cb2f5a92239a6546d1))))
(b 182
(b 180
(k 0x4bb24554acb120cd12d4bb24419dbe68906a3192688b25a9065d9227f)
(k 0x7f1dd46d120d0f4d458c850549cbb27a9290648a76319a258c041928951a6a58a0a1ec9f5a95290b749092ea88b32ac8311cfe0fe459a49120cb55d84330cdd4d5052d623a2d3ee9))
(b 172
(k 0x97c24dd3a54b43c213294f8ee589296e8b5b74b18a98e2252b4544fad4551bd772712b9e8a1a398e5993e8aa2e27ab149d47375150776fa86d61bf153767701)
(b 152
(k 0x399469f2b4c3099a0dba5dcd44862e588da489769a8fe61c041bd62459663a4831cd3e09f74cccfb43cfed1)
(k 0x15116a9a9866ea561552b68cbd0113da683fcf66a80a4e2d3355552750653530595aa96aea826e9414ad53282694cda33b)))))
(k 0x1094552112b58a5e44a3e5096a83c05232a28396a41922978a99a52b2d49124a8acbcbf938266a695a5f1f56c245274ca0a5fcee02f5))))
(b 152
(b 167
(k 0x1a30f97ba56d4b5214d4f333cb13750307f4a5d25184fba4a14bd2109f9db766a5894d7995a25f2941d033752168cccf5)
(b 171
(b 77
(k 0xada6661902a39e413e9b946813cceccf24a749229199e64a641667f4c9424147f4f946b5)
(k 0x9933c048b30c6191639a7cad101589764593e9141413ee92ee324893531cbb246a220f33688b52445aa2f0f809fc24b21465065d8ce25da216a99254972860228d5a61))
(b 179
(b 87
(k 0x28e9d92251ccc4a53e39947250873a49fa891639a0292a0b0903fa8c9f6e88e359a25d8e6b5)
(b 67
(k 0x20264a64692b4799d284a1e2b6a180aa4bb15726502549426890a5d90eb5)
(k 0x2049124a6193e8b8912049524cac4f92e690b18b89139a0a92a4687a6427d3248986b52661325accdba5d8aba1e68a7ca91649145d252edd22af195450f7a9332cca10819bad4a9496027f)))
(k 0x20af343c519d280a1e7f4244f9e65a8e64194248a24648e67992323))))
(b 162
(b 82
(b 100
(b 126
(k 0x16b133fc2d65e8b9ff152967f8812652d3b8b4c4cff4488d264811c5df25)
(k 0x45cff1ccb52263b99a6e99e8b9fe29c64155127f877225925f8e64b4dd5a907270669134d95a769194d7f85fc553d7796af3))
(b 98
(b 180
(k 0xdf2d499244666b344284656396a0c94ca24b516a43922cd3590c7d9328309192a2e64a0a227014bd233cd4b3bdbe4edfe53)
(k 0x5389c74835952d25e54632a4a82a6a1e7dba44189bb9d1348d4b3bcff29843a968994cfb63c94899f6585ce87844c050339d3b4ad0f8f9de91a9705))
(b 104
(k 0x106431fcf46713d8c922418e692ba4c7066a0267b089ea44f331e3ea5c143a9f63cc671d59a748664894d4183ac04913ce0b15)
(k 0x10161afc33a2a3a906618591d57e20a5f906b5204ff45c808ea419cd669922cc7105399d24598e1cd1f41aa4929062267345ccd39d233fd66a1))))
(b 181
k0
(b 87
(b 100
(b 187
(k 0xab15324ad2fc55a44cf1cc6fc643fd925f8e69f92282c9d2509f94d02679325f8e664922d1087679fef3)
(b 193
(k 0x8ac4c831de89c647539cff0559e90e229cea5a767fc9c33e3a84a8273a5a929fed1)
(k 0x19aff3bc43a3a6ea128fa4b13032a7ce73be5624eab575413ccab9e668c2456c962683d1c3996a08ab545525899ce053a8c4dbe3351939dff3b)))
(b 172
(k 0x2a46fa2667a129f3bd23101298ee5d889bcd2f48d667327691a268f9ce8b)
(k 0x97a7c8716a83166732ac8b16a5684390ce94f91616b27154f339cecbf029c553e5990e419561e6ab2a483344e66d19a458a68a97e91)))
(b 167
(k 0x9912168a4e668a349e5ee705aa667715)
(b 159
(k 0x91a2d2f09f929628a96b3b2fd4d02ae3ecd1ccce9197e45a4480c1443646b589ec8d1992a9a16b1597a0aa3)
(k 0x83a4e91a0a518b32acb1254c32b48b28e764887ddac61a0a51cbccd5ab9cf343ca396a51c6d28d23ada0e16b47266d628e96202cd22c9928cfb414489ce459467dc967703))))))
(b 108
k0
(b 167
(b 82
(b 180
(k 0xca88c5ea268a7d190aaa8a466899299a6e1065a92b3b9a9d41129f2ec75254830ce41b34156ce5ad5e7692ac220cbb4962e91c9c106cda6bcc1078d3769a15edd1a4f32fd4b44cb5aba670b)
(b 144
(k 0xabcb4cd40c5347752c56e5f2d196f60df96a24a92d465286ae55d194b5314461f0b2ae428bac754d4b45a91250cd65f33)
(b 156
(k 0x44e529aa7d0540c09fa5cbe5299aca44c649d89accd2997a2e5fa0b270a8cb53544d259384c91c894a5512e6962669f22d134150f50c2c4952f4d53e42c43e52858e692a6b2f4c97ed1)
(k 0x4bd0363a3b510bf81aea2a33340d299aa3ad112f6885fc1e0685a9677cb505))))
(b 100
(b 144
(k 0x1b54d057a9a4585bcd3307ab544426b3b4454d5ae2a48d274ad4f43d2d8595434682a8a562aa6fccc5527d6b2f)
(k 0xc70b5858aa6498f09574ef00be82874197e889be57c5484a424255d5d44be83219a97e8e89f43c61264bf9680be772127e2ad1))
(b 172
(b 180
(k 0x2ecf6df25cbf2ad610ce859e69f81ea478f42c466769a95442cd66dababcc9)
(k 0xce578e7092ee4e73cbd575956f3bcdd02beaf614ad4f9389fa5a5a14b93cbd6f53c9aa9696d5dba5d819e5f4d24f4f06797d2d550534f966399565094d4d54157d5e130b))
(k 0xd72766a66c91922b46719ac93462a979e73b48ce724a9aa1e96a421932f095d219a494962b292428499e25ea5ba54d135578e6dd8589297f09085d2e5e93ba65214d19c866b1bc8718cbf20e2a6d))))
(b 175
(b 174
(b 213
(k 0x16a2aa7ca92cc1b556732fcc924413e5f6f8e6349228b01e8bc9f6fa42a31416054b74833d052f535214d4a3a6b2b6e976055b09232f1ceb9a56228724c9b4d6af)
(k 0xaaa4aaf64d49033c068ea7a97612de36a4ea5972a7d34599564f89f51a964ad0f4545ee9b2752d5f6b127536e6b59495347322ca32a6de0ab27a7854ad6972f))
(b 144
(k 0x2ae54ad6af1fd411dc559464fb3cc912f5793e909460675493f7328c9944eaeb50a38aa02a795296a9652e5e12f1519d354a47b1358aa8eaedf)
(b 180
(k 0x1bebb25cab0915596a4fa827f48414cbe1b47f558aebca42a097625e6b6fabca3)
(k 0x43c9084a48eaf2ac5f484cf9397619d4f1ccc9a5ba52537c2bd4239829a84676f9769099e5a93d2d52505355d1c1156a9a99e92d5c2acd25aa564b99e4cd3e4f01))))
(b 187
(k 0x3a4ad52cdd0e9a5942639bb3522684c9cf3)
(b 179
(k 0x5adbb2723e9dad616b5ac9ca1a3c0449e7a4f9922bc9f4d4156d62e73d5ad6957c9ca3a3c250f029a455e04580abd615a9e60feb56785355f47848b5d85192b4913cd35a09354056b52dbf15)
(k 0x165f66eced09464913cc49ce22ad1515eb5ac309505e683a9747212a584bec29aad52b424f38abbc2573b5b5358aa8e84a96e7)))))))))⟩,
⟨(b 144
(b 118
(b 155
(b 147
(k 0x15ec529cab06955b0490931204913d8fe2ba265591b88a6c23f214acf28d90a38a26b3)
(b 119
(k 0x9d28c8f4fc1967b28a6cab29c296ad909ea8881eeda56947214a5254ec1c14321a488f2bcab1fc9b29eda136ad266af23)
(b 91
(k 0x9a9b4fd072345254e559d42d60e89a5e9da369d10b56a363fa572311b1e8fe298d2c1)
(b 105
(k 0x4da04a126447d3a89a7685a56b303d9970b28aae9dc1c12129db5574c8f323)
(k 0x5191eb54acb34ec95860c845f444734c9360f29b28c9d3051115390a227f1cd6b0148c9a895c8cb32a73184820e754edb447c957f48e430b)))))
(b 147
(k 0x52636f93cc9182054af346d66628d29294671a26206f344c69314e356ca463850e52f33c93a3894251922204a3628f58dc7c91a630b)
(b 119
(k 0x1293d4a33cce346c4dc9d548f671a362a4af15ea72151125632e6a79842b2e9274ca4f591bec3ecf672a9a253353e50d2bce991a0e909e70b)
(k 0x286ad07b205112655a79bec3d9f24c91a749e70b24501152798ea269ea8087aab626509220b384ba4f94649b9f650a26809cb313ce16b5))))
(b 122
(b 155
(b 111
(k 0x48a6d39049abce2609564782291640cdc7b4d923090f6a703c9ed5e89a022d8fa4090a478feb3)
(k 0x1660e2af8595653a741ee162c94e47a84274691b4851cc8f858f2ad0f658a26349568d8fe539829104a4ff3755814d3a575055e5884dab41dd3a0a67b11536af2448f22e125254ec5))
(b 175
(k 0x38ab457854c247741ca7568fe15271244a129d1ec52cc2bcfb848948dc8b4790a488ae8994e0469e68689912af59ad40f6799d2b7ab6126aa42599f28da02d3)
(k 0x25d1f152f3404e33e52b3d495a064b96a62ca409b79a36af5a854bccf546da6b3054abd5a2c90250848e5644ab4e569a368083dc6c4595e3fc0c579aa8c94e4448f284db84c8d8afb)))
(b 162
(b 110
(k 0x2825795266ab4bd28c7f0e74e89d57a2e89c04a3a268fa0691bcc39e368988928c8d44d173ce3e54884a26af3a45b2754953c8128e52e1)
(b 102
(k 0x18a56c7cd321499152c7091c958a69bec4c9227095a5591e0fe8f28d8ae7)
(k 0x11ee728d39544f33ec315f6479464c4c57398f0940455e62404e10fec544d1b3ccee0d2e748d0334ce123484bcd1323879cecb54ad1b40441dce569a67d97ac5384af29)))
(b 174
(b 106
(b 155
(b 147
(k 0x2632342d1546cb32f52b1a44aeaebfa368d09b62a0650e567299a1e5478d8d3490d313)
(k 0x89a5659c04266a659a463c8d2ad46caba026a94e468a192d3a55d2b50d373a4eb0b085cc4d34fd5347d1b49842da74346d3a2751b524451b55729e46c5))
(b 175
(k 0x499528994c89acc50d039b85856b4344ca179c54e118a7c8f62b9d246a26709672314329d5a809aa919f23a93a70b4c287039b94e9591224ea9495f2b6a26729c331)
(k 0x3166ead48c8da3e568ea62a2e9198e5ebe51339501152297130cd70cacb53165208995accd38f8a1a970334ce13142f6af2b45e2af32462bf432652b8189ba4d2b13a97aaea1853cde932362a02fb)))
(k 0x1131dccd04b3a516256f32164329116c7242459cb1b08d858754e8be4795a5390b07995a17214c48f44dc2e7))
k0))))
(b 132
(b 158
(b 155
(b 90
(k 0x89bbd1b42d074c4c102274724a856e5526ca72b4505566094e6290a569364084dab5328b18a1229b1fd6250a0e216a12356e4555a7908da350b5b9c22ef1b42d3148853c1cbf629329d)
(b 122
(k 0x1ec9d26c852c4a70b13da45013148991642aac970f63ca2aad)
(b 94
(k 0x22a850859550a4c8f24fd1526a609371b41d0d4b4ef1231337d443f9564e9425b95aaca6b411155895a4c98e276ad29cf614e7b2662731)
(k 0x3793a8b1fca10f69b08530c79379362d97145818a9921923471329d22cfea7))))
(b 120
(k 0x52438552538de45b0cbf16c732ac770bf2368e3795a4e83bafcad0e1294752b68e5f1be629708aa847330dc212c4c53a5291aac90245b855255a3cf5)
(b 175
(k 0x6f2645f10d37a82971dc2754e3b9427f08db4d2ecb0988c58a2a31b4c4a9488a4c6dc24553126ce12a4c150a268f)
(k 0x14e9122cc50915fa7662a5cb51522851e379ea539968388da5ca722d073d440e628f9486294e8b27681a2634d1759d3b136cb8da5e2aad))))
(b 162
(b 118
(b 155
(k 0x51a6662af22c8f13a469165fadc41c3d4591ead08d508ef4795a2d58231499204791fe469f)
(k 0x27e06a924651a26578ff1f34cef1321033eaa4994f91e45946779e656b1c49527819231fd8a5b9e68d96afb))
(b 106
(b 190
(k 0x15a5ac0c4ca023aa4e5b82a6be8b0a4b1ca3239fc774fb341335798a4683a3620e992849d23602e70999da4e48cc72ad094f96e13e2ba255ad3)
(k 0x50952c719a7d9312dd235e49f73a7277454699f609f45aa4f36394677889c6d574bd238a8cd5451b2ddcf09))
(b 98
(b 190
(k 0x34cb697e908e71b13256c4c459f63c95a88c0c23d6e6083ba8d3a15fac91d1656956e72563c95a2b5324495624247549592dc7f28d8b23)
(k 0x639fc28eb248886398fe3ca7245b9cad3ed15044ebf498aaa263a06698a30e651d644f739f709))
(k 0x2acad1234a58a73a8c77))))
(b 122
(k 0x1528f47cd3071549a648c2ca7050e12a147d0323d5ae939501091a14a76295e748f65abecef0ab9495e538a12b48f4f838a5c7b1035695f0923dd2e7454a3)
(b 118
(b 164
(b 155
(k 0x2b4f7311434d9de9f46c6293e5f95e5688f60539396465a98321)
(k 0x859ec8f48490a1a57a065abec0ff50a069b56854c6cfb478fe3d92385ca417e7e699de989163d8ef84a821a68d4a4ff3ed2547e42c7))
(k 0x1524cc6529424b51bc23d8a5a9a6fb027d3647b16465a8692bc9754ab415f1f48ea20a64fa849b3046f15e8f90b9c4f9ce295c277847c64c0a122991e46a7c731fd52c7))
(k 0x2527da64e910b4d848dfe70a0669ca55129df2ad40494a3e919fe859de11aa893e5304fd0d368dca5f2e719a54866a6ce73bd3e569e6858cd1c41ad3ea9234858ded33bdf2c728d15)))))
(b 141
(b 158
(b 155
(b 174
(k 0x5ed0346cafa3689bbd15)
(b 202
(k 0xee71284ad4b53918a6195af50ef42a9c57b1c4fd073152b7aa8a9c897a26f577a068d98e8f)
(k 0x20f1f46d3711ea59de95a068db0d131368184ecee2a62a7e08f2beef158d888cbd2b385de1e4b52bd4b30ca12ac9da760f4f)))
(b 120
(k 0x9d579ecab1bc932048d23e06a90754bb3445d524e95a1029b2b4a76191655845d134922e8d2ac7144d5ee1)
(k 0x11b3bcb544c0f2a745cc54a606102a94ad1b4ed29054c5d2f1570a0e5a8386368f44ddead)))
(b 162
(b 155
(b 118
(k 0x2aec538c8c8127491234b527c4f96a469229dc1c2af234896aef)
(b 102
(k 0x8d314991234895a4cbbc9d334b518a489562653a1d54b5aa4707)
(k 0x16e774241e49daca8e92a469c88d11c9931440ad6522fcef2d6129f05ac1e52a0a4a26e92956c52b48d2744065e94ad4ee246713be12af)))
(k 0xa6a944c187079189f70a765aa261498399a54c8c27d52e144cb551c7c95c54426562469f819861863890b234ed0762becef))
(b 156
(b 118
(k 0x2167f96a48a26779c28f0a1859525aa2623dde2af0b70ab427d52c710991a0e9aa829ca5e20e8f14cad3be4263a52e7)
(k 0x18b2347c77c4d2745d2f326549de39d232a6ae97c2c285f6899de20ea144d23858af4e456a5c456167fa2677c25cecb))
(k 0x252ad5096aff40cef02a69b88a46ff9484dc6427d52a3a5e5ac25017d9034258ec3))))
(b 162
(b 110
(k 0x46d5e3f9ca892048fa2cc3081a3a3e948f26188fa2473216129f2ac739ca54a268f93b184a944e369d)
(k 0x1095b9869f142af2fcb1034b0e36a707794a2a116ab53a2e2528ac248dc5c8b57ab45483b6369d57a4a5588ba2c9d3954e11f92c851b4ad133bd86c7))
(b 158
(b 155
(k 0x51c97c2c2754e569671b01a6769d8da165691aaf444ef)
(b 120
(k 0x276273129c3c9027293a970434d9264e92e45b0c4283bd251340d3a779e64491a0989eed34742d018b84ee2a3ca75caaf)
(k 0x46d0b212508da5488dc243dc5c752262aaf22d292044c50b4a4f6454e58990279accc3)))
(k 0x14747c42dce10a94b9c2a4fe8fa4277a16c761a22e93e4af)))))),
(b 158
(b 112
(b 125
(b 91
(k 0x18c4de063f9fa7189bc0e0abb2067e9c6d10a8c154e13b053e4551fd772d0a744cde57c048ca2e89a0286ba40d1318a737579064dcaf18411b372ca74955d89bcf51e4492f15)
(b 103
(k 0x1170b1828f98b9d280b344b54ef70f9539623f90e3292a8a882ac51f03)
(k 0x97115af8598e62e9521445e969b847c0c97308f28d23e8ba06c5105479ee38cef23cab4288d954af468f2b527429c8f6692a4e880cdd154148f89a8689)))
(b 155
(b 180
(k 0x2ed0aab4cc2866e5dbc42ad76b51222927522cc92860aaea668f)
(k 0x11ee98fc151b3e51d1d2809e33140d115344156a4e9e2187014b4bb3d901344ce2a30547a34509564ea667b84ecb47b93a06619e2fd10f30d42b3))
(b 160
(b 177
(k 0x2155b3f456d0aa12cd150ba3d9668b89fc5d154e411a9158a0253ced0acd1fa3fa720e6b1719664de2b33)
(k 0x45d114355b2cd3738c4fe0a869a29896671c6cfd26e8da3293c045c522828a4c15374cd438f9c64dca1335434ce2e17193a6a99c65ef15))
(k 0x11e7ea06a1334a7274a930d0108f50a2666a663fc54f7))))
(b 172
(b 125
(k 0x244972748924e819036291e7ba0248a9c819c680972628ea1fb272a4c51373f60647a454ec302a633474a6060ea912a48d93a3677854c0c9146d3aaf)
(k 0x40d132a4c92ec2a50266932206548de813249d112af32e02504af62b1c2ecb13dea20f746abce309bd154e5d98ea99388dcfe022bd1b324f78abc474a6a64a2a578a0c4c4e61e95a368aabe02e7))
(b 152
(k 0x9d3c426b151cd4d47e069498e8783a652b331dfa18f2945c5dac64ba44fd78aa422ea980a1e8896a509a25391e78976c3)
(b 122
(k 0x9b57c05030c380a228ea5afd18ac7234ef23c2bd015a93a899421139aa844dd43012748f51586b3)
(b 177
(k 0x4854e8aa0259976f131c8aa0622a8c91a932fcc5789a27e96663abd290a92ed01344bf78a624d9d27e98e59b0c8095261a660e2af63850abd037384dd5b549c49109157ccce72fde29d)
(k 0x549fd330fd7c87cc85012c4f754bc4c30445530d4195e809fa4447f3f43be8278a9a949faaf7cb3d132063dd034cd668998605aa162a8ba36f71f33326537788b323c3ddfa54abca6a6a74b0d9e9d))))))
(b 152
(b 166
(b 100
(k 0x2ce229e98e4fd44c326ccb0cb819864fa232d099c44ff2c56662875244929fec51f54e2528331d3f2114282a0688a4a93a2701)
(b 118
(k 0x59a6d5114d2d29d01344bb1234092229cbb3144dd36a92ce06cf02a6073180854c145344d252553e68b1cf1)
(b 112
(k 0xa14ccb50b187bc43fce95095253a02b302a4f703539667d9d2809a2cf)
(b 103
(k 0x1ecf126428ec581a4680922cf03fc158a80b1c40df67fa3e5aa7c4e9fe7d82c5230f78aec4866a58a0663a7216e0274887a7e524652740d393fc7fba481c04feb3)
(k 0x1333d96a539e2fb0ff6693278a468193a0ff1320cb109d81a26d140502b3)))))
(b 118
(k 0xf187a0a5198f2944d033a42ede2689d2809664fa3e1a29b515013a44d6629f28a82a6a16c977493e8f04dae58a4e8e2273353a55268aedf7190e27f9014f49b4a527679764790f78a668f9d311)
(b 126
(k 0x7d9fe3ab3284a725c3ed4298a2a285e27fa82b7)
(b 122
(k 0x444fb2c5012dc14f213fe22779f682a629698e808286ff59c8420d67014b652a3)
(b 114
(k 0x6725c589f68a8fb245f212348ce54d4d60af140c2d5f60b19c92643dc53543d5d789d2b70b77c9fe4c84e50ef9414829072109143a0aaeadde311)
(b 168
(k 0x81a8d1725c2da768b8a1a04b51c4a133547151436493a14f41aa6ff50d175192f29)
(k 0x28c28d5541a7219254a0c224a141add598a962ff3bce9143909fe959d2999de8da2e4e80ae3990a528329d462853329d6ef9)))))))
(b 160
(b 126
(b 112
(k 0x7f464fd092e728c77bdc044bf6471567a367787cc553f3f4ef8ca1e9121e0f9b89fe2a80828dcf23464ff10f73a327fa6eb31a622ad859c449b8d29291a5c90a8c9fdfaa1)
(b 167
(k 0x2cd42a3264b925cc916664a247101ecdaa125414e4a398f69933d5e11550b14b32fc89205467f090942a345566448d29297e4c8a31ed25265fa8c99e9d)
(k 0x222b32ed2507164840b3c995d8468f6f959c64276228f922579cea0a4a0a385c8428e6e5f92147ccf4dcbfa4840bed4533e4b11919f206347b0c7c962678c6af2ce32a7)))
(b 166
(b 112
(b 114
(k 0x7f4a94ac5234a9097c8cf646a6e26f1567a44c3)
(k 0xff15335390a14dec2418ee9dba43a622c32c4254cd749620f6a14e501334334a650c54a93f88a9ec774050f18cf92c522af051be4915881fd4248cde02a7))
(b 102
(k 0x15f28c55d424099b2721a51a6290aaa41a4b2316251c3d010c992a024895e284cd204915898719)
(k 0x1d261cbcbb12f90a6e57a028a96299bed271865d9024894251a2a58c3ce722a638465d2c3454b10d2bb4e8b131d250839a9f292a3321091aa616e926e5d92542c57e6ec55551957c54feff)))
(b 118
(b 182
(b 156
(k 0x275667f24c8f1527fcfcbb0b754bbc4e9668888d25d254797723)
(k 0x7b16c9713754a6301038a75060934b906cf53905105988fea94fc1c5062da7e82a4d253bd1f2108db293a9a8a72746b2de0a33cc51fcb520443d227149aecb3))
(b 186
(b 172
(k 0x10b10ba4a6f2349d3f40424d01274e21d4914798e246c542ca12454f3118a8093a918f65d92248d0142c91a454ea9)
(k 0x93c34a29ce86a870b1522a5234954e2168d0715090291aa52659c3d010a18594e1430b3a5253f8418de7125c872cc7b28c8f11e2b72728506931252b94667a9d52ff))
(k 0x13759952e924e80a4c49d2374c141ae625dbfc9397682a1e7fa469c828646b32453350d3f3bdd2b720a98a022a61ea69de7f82a64a2a49146d1421727a29decf2fe46a7)))
(b 114
(b 182
(b 112
(k 0x2558a7f2945a90a248c28d27491a2e9b88d1ee0a1ed157baa493a6e5488dc2d37918af9edde8792342d5f33cf74bd434de2a91)
(k 0x132539fc8d244309de468e29308a99d0a859f623683485054e54e48aa42451a11b42a4685a3471265529d))
(k 0x264717fb144997ea704cb14a71a5fe82aa44dd43549229d048a1d39469fe2466e14e9125c952759eb7))
(k 0x8f43c22abf2f8fe3591e58a32ff24e85a1e7fa028c9f25fa9c4b92a919fe061749fca73dd520ff0139d3923c48e929b9cee928cf729d12137739fc48ca3173dd42b7)))))
(b 122
(b 166
(k 0x38abcb748ccd204c3055e16af9e93e5d90a27c85284ab2989d2bcab244ce2849d2048926c97244b92ecf6e714a508814e96a0fa25f2141a84a52ac9d61acc4958ac7)
(k 0x31d8a7da0248abc8f2cc216b37f9f677922c30b977848cf67f1dec31c5f614361becff4047b44caf59c641725bbbd314fd1e57857cc5ce30d0b3e501050b0df68fa1699a2f3744d6711))
(b 166
(b 112
(b 110
(k 0x11330cab274cf4cce71fe8ab344451343d19619fe8aa624e956a1)
(k 0x3fa84cd0ab4947b2355e4b90144c91079238e67b2748d4fb9cc308aa44b15d95203bd5c7f48cdd05314b5464a92148d2755e20ab54cd13274a9044cecff8a8ce88b34a8a2a8f91a54a453ecf))
(b 97
(k 0x10b264e72c5333eccf10548d13639425a922af10b63a267d9ce67aec1fd0f9aa3215a9e89acc42e2682a1e7d882a7d8e8c91349d0b3fd9ec3)
(k 0x10b7395663abc859521d4cd44d195799e113a8a529f43d1916657cc92a4b32c4ab4d53e419764ba331506d32532509862af2354c2cfeff)))
(b 118
(b 182
(k 0x2869d2e5f7232453344cff4fc20c6b26c8f54b3c12f50902fb4e847beca15b93eb3)
(k 0x48c479ce8f99e48943052cc2169347840a46a96390b2749f5999eff0b5415ce6795277a161f6b333c914cd6f11))
(k 0x3ed0f1378ba027da1eb73bd2302ccfb54a74938c86723c9733c2356a66a5e54c656ebb)))))))⟩⟩⟩,
⟨⟨⟨(b 103
(b 165
(b 162
(k 0x88a0d270f62e95e4384390c6139ab4c720a8193a6daa6ae9317ea2253a26869829f)
(b 178
(k 0x36d2d32c2153b0544c41a165293ed9304326926d93f23)
(k 0x135858e7050e33660e89a16ed305232969a9b69694e135a4a7aaf4347b6a98e51982262db42d3550d2931c27db260cae0b090839695e7193e3f94e60862d248d38d2b0c74ea7e0afd)))
(b 175
(b 178
(k 0x242d91224794a64a62519fb4110989a02ff3044d525354d24fa26215472d)
(b 97
(k 0x9a87b23c6931c9b829072101a606ad84a026da1a10e3d8c641ab48f90d6c51e0a84a3a087b0ab4868ba1b310969ed5a598ad4853126c9f82bf4c1)
(b 106
(k 0x1ccff1fe59b2ca73f44264a7cb6410f0956b545e48f4956d6148590ac2a087f32c9b1aca7566621fdfb05)
(k 0x36d294850735ced3cd314340734b57e42a08fe53834c0dc27e89b12156a1282b6d1b295b34730452d076aa5a82a62425fe3249b35ca5709fa1fa48ab48f46ca56c852b1d8335))))
(b 120
(k 0x7ec84e127467514db2bc4e9eaad105569e60fef33f4a5609c6242f9415c329105578fe71814a654f9b633c14e31f4834e8fd6082bc9f4e8fa929e72145dc347)
(b 105
(b 97
(k 0x22a1c8126cb536c3e55e4d90a5a90e649ece30f92d8a6889ea71a0a1aa7b05390a1c8669)
(b 137
(k 0x13643444790793791e1ee4288b6ca59222e8f2349c2af)
(b 147
(k 0x102c9122438f63c90303174c595f17)
(k 0x46abdaa4309095e4317489c5daa3cd0324450b243c8bb176590a0af7c8454f231a457a268194e4d5033cd9664a227184795ed52a6f566ce3079659ea57d2d118b857c5d033cce33d4c936e4661))))
(k 0x404831aa5791cf30f3829aa5797423d966abe41edc23fa6a1f5aa518861550721)))))
(b 111
(b 110
(b 97
(b 175
(k 0x8d41d294352d3fc82a4276a5b311fefd)
(k 0x57c243e5aa71a0a7e8f9424fd20a7fc866a869d4f51053d97e899217a9fa71ab4505fa03b8fb0ad590a129887f7aa667fc04415ce83a627f9c67ca1a7e9ea9f))
(b 117
(k 0x3d41e5e620dea33a8c811fce72349b35c1568e40895c0495bcc95c2cf246a846b94208190c75ce9f)
(b 167
(k 0x4fa12552e4ad2428504fc24f2429fa719ae57a1b33135909fb0b)
(b 77
(k 0x10915ef911a42c1494a0a7688ea7d412150b4a6120c2a11548526c9f1464d90aaf90b54fd09f7e90a8db8c20321434fd5acf2294a327e8e4595ef5)
(k 0x6aa14e31e50b10c799ea719aa391e67ca168ea128089b829ea0f5a3a0c8719c852bc9b42cad6a880ca4ad3d5c661)))))
(b 155
(b 117
(k 0x1cc1cd3641942539d4282339cc7f4f936811164d87551b24439164f8f607b1327d4627c7f344f533a449a8f63887a3f93e299469d)
(b 173
(k 0x484216ed90a4e97a4a8eb550d44447612ff13aab946479167da23052442429d1cea63a9224a4679795a2b592f5)
(b 194
(k 0xb2a0ccb1cd3528c9b14ea587a934fe09f95bd49b444d73a8424873552497c850d59c9b4ec143c8ea0f29f28485444fe51a4a53890cbd274cd3aff)
(k 0x1050f2538ff4b61d7326ccb04fd2e121cd0d7a99624a4fbd529079a5c84d7829d404f9c4852ac84feff))))
(b 165
(b 117
(k 0xf51eaa32048d29c9d26ca1)
(k 0x20f1152c4ea96d51fc9b57cfd1113a8a72356d4ac7f4949f35e6255ca77ec142753e56a56155532752f3252b838ad7ebd435cf53f4ea0eafd42992137012b4a323cf5308d73b4fd3d53ae3))
(b 175
(k 0x7fb2c8d18c9b1fca74b43d93611b2126d1e869ae33c14a309d3fe228289d15e4ea530535d0d909db0709f4e87b29caf1c4857f8fefd0755093ec1)
(b 167
k0
(b 105
(k 0x14e0aaf4343c89a46922338719cd213093e27d3af50f5989fa838c20733aa3495a969b658349d43093646c1daa11cd532cf54e8f552c3e50aa59d43d6e69998445d1e7aa75c729)
(k 0x13f2109f41e42f54cd3f4049b29c4f936d50479d5ae80a364f8566024f9f5eae309f16e1a509fa7184fd0deac1)))))))
(b 119
(b 105
(b 96
(b 147
(k 0x446a6828f321065be612809c68290345c69174f988830c8d07355172747ca228295e4329)
(k 0x1e57338c6a99642929719d40eaaf65842b54f2338ba53893233fc48d093b5aa9895e7f9c64cd093cc91c84ed65984042b26c7114248e1c71139d1f40df27e9da444cb8581a60a5157cff48e429d))
(k 0x649d4a51292ba2ca31ec9f07764a06688d257a74275ea7fbf481214829967f9ea275fa428739eac921cd13ce467098c7a81ce2f113ccfd1114590a39b24d19493ee3))
(b 100
(k 0x3f47ea0a7a97240a9cff11191a627e84857f1f7a9fe4fa742bd36889ea91b84d5256e3)
(k 0x50bfccb29cd556c3d652579365c8f529cd526ce34787e997053d4e32fcd542bec142bf244c64f95657827ea14297eaf29cfe689094450d03fe425157c14d53b536e7)))
(b 99
(b 175
(b 117
(k 0x46b24a51e41e54a4eacd112440b28d64941489a23a8f2a3)
(b 166
(k 0xb344c4f5354ea122765a99a2298a5e95bfca7)
(b 194
(k 0x468d26d9224f9ae89a57054b51129c14b059097ea09a21fe5686a2eff3b424642648729a9fe41c7131cd21d4c92154595a2ee1)
(k 0x84b54ed4d511088946429abfca322290a5651b8490aee8493570a5a82851a0aaf4282fe82d54b5293b50510995b84f22fcf9434ed4eacc1b711969da2fd4b435111fccb0914ea4aa3a5670c164307))))
(b 167
(b 155
(k 0x26abf3442a8d283af699a46a09a32126a429366882ef055055f21434f52acfc52d43909212a25557e4699a3a07f90cfd0a4eb6c23a9f2fc974bcd72a83a8fe9f42a22569a32b)
(k 0x90bcc4e9e69a9064f95a1e4254bc751f4908f280a4657a1480a7567333d511))
(b 183
(k 0x851224793e68b9d013cce130446890a34d144cf3609c67da8c0a5689e7216093a2430570b1c20a719d49f9a8753047980842b2d23798bf5dc794bc1247f948a3c0d7d5663e5545c9d1e68ba15c2b3)
(b 191
(b 79
(b 117
(k 0x5579906b31d4fb)
(k 0x2ab9c85134c72427d9ce6384d56d2c115667390a7d9025c88156c8c39d667d9fa51d5a14e294cc53404d1429227512159a46838fe7194615aa56380d28c4914c8f31c852b63ee1))
(b 55
(k 0x59b2cd51966a95b4b0b34f95a799a2639f723071b255a2a880a15034256620b2163b84445925998ec1)
(k 0xad060b548d739f6539c6c931ce11fcb31d4a38b328e3e48c7f1d54b305ce4d5017d9544054e3f9965989a6a8b3709f613ef54847f32ca738646850c95685573a6669)))
(b 79
(b 215
(k 0x7cacce7084c1dce17f414a47d3b56688b54a705fc856673bd4fb31c2bf1f81a22252ad4c5113d50128e2ee305d4f9225c9a27995a2b4a32cceb2314a5198ec1)
(k 0x17445de67197e174f9486664facc690d15295a4fb1ca1bec4867e839216d9a2e7))
(k 0x26c3255a4fa1a68b9ce1090c1dc2c73f4e3))))))
(b 91
(b 155
(k 0xd29b17b90a7e95a370525646a0ef510d9593185a669d972d910956a0e899f282a1a1b3094450529cf527ce59584daae372310d4241d47b213d49f2823db4546c1)
(k 0x60ca5111075298290bd4af0408e24918e561214d99283cacd2ad15a1dcaf1ec8535e6225252a3cad839830b))
(b 79
(b 105
(k 0xbf8fbd427d369f83e6674141566af3cc4ae0e7995e256bf40cf345d0b598af3cc77494bf12b9fa166938d3729)
(k 0x10729ca32fc1053dabe427aa166b87d5faccc10f5719828581c60f2105f82b04e36388b11799a7645d1f5dd473e6367f98463a5c4a60a809f2852068b93e5fc2d66a5))
(k 0x8fa56214b926cc12744a4f699b26367facc19281c7e4268a668b9fec70d24d9fead))))))),
(b 118
(b 155
(b 168
(k 0x3fa648991a5d8e25096f3104ec9d4ed30934c9064692a5b92e50b041fd6a0fe45234bf4c869b052a4b89513c7f32c25e6f212fd42b3)
(b 171
(k 0x4d4b72ecf9434c542d271965d94f29166a6a6b2104cd261642e0a6283dc866a89a7b31)
(k 0x16693a260a159d449b484d385ba44d51a2caa5a7a9acc50d4854185a26182a0add0b0a15b92253d44bb82c6c8594d286524aab28696662a825ba62544b334d4d6045bb04526165bcc60b0f)))
(b 120
(b 103
(k 0x98a4e86a1e90aa28304bdc4f65993a4a902538ce24ebb4850649c045151e2590398a029088f2cca51ed01a89414c5212861f0b)
(k 0x8f8593ac149ca7204bb08f85843c2c6f1cc751850338d665da64f304c6367b44d2143e1612f3124ebb484c1808ef79a945451b79a62909062424b43d3129e16167211cc7138e02a1))
(b 110
(b 99
(b 175
(k 0x21e4518c6d26487174b51d44c52947afc27537a8a02a0a63133cd21)
(k 0x434754450510f8988f9549d51d2f3ac9c1851e3aa4227c6440e3e87a3226f1f88a1a08d9bc7e26b722299a42f30869bc7f4dea2788399064bcce4301))
(k 0x951644aa047520c8d1e4859064aaa489a0647a1699047afd324e90211a89a4e5f1bd0128b213cc899e68f2dc343dd6a8192a8087147cf1435113dd52db))
(b 160
(b 183
(b 95
(k 0x14e54d749109d89c9cb50fea11634ccd26991a9b96a509c6c1)
(k 0x9097698aa4b52449d38c1a52269b048594a7191a3c94e408609a53f235311fc88b8d4220b47435214dd110819b9231f26f0b38d528f))
(b 177
(k 0x25d1ea724ec1838a46b6a5aa4304a934e4288a525fa4c6293a5a87154b6c2a4d35d84a4d2a947a670d07f3086f1fc4bd8a85c850138a2e13356ebb11434515c6238ff2942c2b76d54c851ea1)
(k 0xe331a9c4d174a5262424cc4d426dc050d)))
(b 90
(k 0x5b77a9cc124c5de3694a6269a948992687a363da061f8a5a4f294dcef4653148424582a5a6f1b040eb7299ea0b0f34aa415b60aa4d25fa624459f56d319ba0a4dc54a7a693ccbf87a26a1)
(k 0x176a90a769937272d4ef46c56c9394a1a5aa6e8dc0c4d6369b92612989a06499a53746d5244d6ac11363f982a1))))))
(b 112
(b 90
(b 155
(b 172
(k 0x1511fd2d4f53544c46e6ab34ac2272d748546d689a843da4636c10b5ba5429aa93310ac8b64b08d31a48aba855116c50d5744ac69f93f9bd866b15)
(k 0x1313e5352be9d9ee96c342be913c6167ba7612d585ee975b5594c66b15))
(b 176
(k 0x2a31b40d110a98fa368b90289912ef4cc2a52281a36244a977c2c54982244a944e36939b6f113a44d424a9529eb0240acc4bec269d6715648d453b9a8a8aae913353d4bc81285814eeb315)
(b 141
(k 0x1112459ef926277c151343c829ee59a6698bc4899f22a5ee87a2299a066294315)
(b 183
(b 172
(k 0x8eda6942cb4a7e3f9de8fa161512db3c238acd4b302cd53519f9de730b3a899e85a2abf)
(k 0x4d47c8a4be53588a76cf4c44d6330b1227bac27c9424b6231526e8b8fe4d5ee9da2687a82276693de22f1))
(k 0x48c2d0544c8140c445e27ca0643d3f3c51340e0a969ee13582d4511244415e28b9ee9ad862aa1)))))
(b 110
(b 82
(k 0x8517e4290252912609a71b09aafd2a55a6253b9cdb08921e3640db63eaa498aa2b8a224151142dd28a9310ee98a6f01455614466aa1)
(k 0x1053ba74a90778292ea6a84a722e609130873ba1a53a048aa1a8da2e7b9b6894e8544e69bc144de8289c5cf72ad426f15129e3626693d458129d03868f76d89bd458117ea721699c4d4311))
(b 125
(b 114
(k 0x21d3b1536c46a2a3f8c2b50ab8aa364a94e778fe4292e8910d5a84b9a48d4ea042767a8d8f6788fe21c8d29c8536d0d25c215567f8a8299dd8291)
(k 0x37cd6a315305112fd0d14982a9a86a823e51b455311be2223705444ef40c12e362da9a88c54fea7))
(b 155
(k 0x8aa1a609d25c4f14354e439bc26a7b455420b65fc54f15054e7f11aa69223f8f6609a6bb)
(k 0x2373129cdb21c1372eaa4772d63623ea96daec4362a8888aa5d0b4dd1143cfe4395246c43aa5333dd0d26ed30a94392e378f63fc557685)))))
(b 103
(b 160
(b 177
(b 114
(k 0x1a5a680ca51944d2742c4a55b478e297a4e8fa168892913c7f4dd0a91)
(b 122
(k 0xa6c654944439d1497096145479175b47c9362a3280ca41a6da3fa168b834b152f21)
(k 0x31d1121c316526696663a5c8894e5890b599fc19d8e48a16296e322e0a7976c6a99a48794d6d0b47d05629668f)))
(b 183
(b 91
(k 0x1329747b048529ccd2d42650b47810cdcd28f9c66d91a32ceb2348942aeccf)
(k 0x7cc64176d385a026592e33a23174351305f5392e9aa1644d1e39a024057705065a248f52c692ee4e28e8d44d1f33c698cbdc197052f90e4185d21537224998089bb4e167f))
(k 0x14314b7bc9d39434c51ee09bcd62ebb2d51f48823ec6a5c5d8a21aeb50c81284a8c4c449825da96f7938eb49d4b1770d15143cde171532c49e0a3f9d65da5e948cb1fc9731c9baee2f01)))
(b 172
(b 120
(k 0x202939168797cc50e622c7362a6e80a4e89aec4b085d44ce39afab3a1e21e81ca5174b4734c51f1d281b3d8a8f236938964598a39a3e898730ce3dd244b49d1385936cb)
(b 125
(k 0x2c54e4b98267244c54c442e36489fc49d67184853391540cdb1858a469668f)
(k 0x4dc5f48aec673140d329215763051b4353744cb1214a13244556d2850334b14509decb47c2c1fc5b3d8e685942093c7cce85a166e86a26b3)))
(b 178
(k 0x2ec8f9c69ba7a8aacd19314316065396a589663980d606c5545154bb3c0819fd1b5d9a4cf44ca74c848cdd0f4349344ca8926a2a6f5f284ada068aa6e65a36484e95151587ca51e285670b)
(b 190
(b 94
(b 175
(k 0x75c9d1b4854b0c713dd23fa628a9662be6944d766115b47a4293a36033a3cb62326e2b5113d2ec994051534874a3d8e59c3c242c72ce7acb)
(k 0x46d15484176c741806a69ada2a9899ec76292303176177494c4730cb3e8e239d6ce36399f01))
(k 0x629ef1501963534b148163933034d51918a55840c35184d33d5d99e5a94e338a2d6d3531d970b))
(k 0x2c6819671508d819eecf0d24c99e5992650c2ccb)))))
(b 160
(k 0x115478be398ce3d8eebf22c9321ccb023d1a42a5c9321e2a8d942b12d43393116c6d4a488bdd138a9c6a7)
(b 94
(k 0x9ac0ca144462869c147144d32448c1509970b0a1858bf404a1829eec72c40991a4eaab9a98a265013153182942e7)
(k 0x10b55a3ca744cf701c4a147ca6171131c3d9562022c98a9922d4e588e6638e70a185917154c4ef31c733cd1f05))))))⟩,
⟨(b 160
(b 162
(b 147
(k 0x14b14658c6c152bb33d1a38cbc30e4f0534c3366286834eaeb5a64ef9199250c8b324c3414b14355313)
(b 119
(k 0x39e4b0d4643364a8c9325f9ce949fa54a770f41450d0d77a631b27a089489fcd3928e27e8fd29e1a74a3323)
(b 91
(k 0x8923654a627e82a5624c9748991b3483ab691a86878a1c1cb18db9c069a1a4b3b66952d32868c8b622671498665183357719514a75897eef)
(k 0x9299a33c351743d05091c946766acea1a5e89c64a904962eef4c4fd6696a24a94c1d0f4e53750d0d475273f5ce09364b348914b64aa626ad))))
(b 156
(b 159
(k 0x6b61a832510744cd6658ff3110f11125839fe88a17391723e8992465e6286bce47d2c52533d9a247514f5352c62719)
(k 0x52e53134653342d3948c21b4b91b141e73f4ee328b8a5ca5198988ca44f34a54b13935b1646cd12986a3285a722968d9890d44c8ca530f42c85ce552e1))
(b 159
(b 108
(k 0x1fb3119a63c653d29c4884cb154e56a6b4512205b489ad32498fe21e913fd11434fd66886b842da454f39)
(k 0x2c635a6e9292651d147d3850b11d752fc465261197eba814d23253581233598a4eba09192a4e72bb0bf1aea27ea32c7))
(b 147
(k 0xc72310b4997e34e0aa2aeca915191a528c9a654b1c1528d4dd1349e1a69a1621ca7888a742d0598834e1e82d4632b110d9a9764994e98a2228a8cc3d312628bc356339)
(b 108
(k 0x1a5a65aa16752a448d52c504e4b65d3163673a267e87ea33514e5a65aa1691)
(k 0x1124896a89d14e704694d454d4a9a5935ae9fa8c8479ca4ebb0a593a75698a9264852252766854ca4ed4e46b29d193f58ac7))))))
(b 155
(b 174
(b 172
(k 0x1a4c592a8644a6a9b9fe5ed5123535225438dcfd132450b087b164a66a7e9ab4c0d34b40d373fd435691370834d0d253fd8a48847c9454c8f92d2cb143e1731)
(b 196
(k 0x751599192676a2666abe658d66d03766b1a358e65f8ee21aeab499655c8d4e47d34d076aca418e993e91e5a9a6a30cb588d348d0746cd66a96a91)
(b 184
(k 0x92a6ebe83a46859a6629235f9b426e4a2997f29125298a75fa441dc8b23d3d1f422646bfaa92665841e969ee157550c9b53a8c3352550d0734cda19ad341e5226d674f4d35183ec8d22d5)
(k 0x49c5190f50d276a9268997f294cd0742d1b48d110d39eabe0db27224c515993a442564e62a8d237eae210d5f13f8da96ad565431438da446993635b1410eba9c9aa81c2e5325))))
(b 162
(b 172
(k 0xceb52640f307a8b340b707a8a453112baba869f912318a5c4dfa27f2946c91224b583ab444844c4e628e9a6e1044c6e7a94848ad70f988494db0f4fda69b9fac5)
(b 184
(k 0x2361aad2252344c34e0689b34a1a7e9ea5e9ca36b5838b14894e6470f21a9892291a26d5)
(k 0x21f290992982db4d2346d1341e8243d3148d1b44d0794866b14ad2549124f1348d077ec9431cad544c5a08ad25eabc9ccd315fb0d)))
(b 171
(k 0x1366398a5dc94496822ae7289a7a76855ce6530d0cd54536469223f9a67ec1511)
(k 0x12983c349a852e52acaa2149a8a3d414a60e48b560b1b4444a5358684dcc507224d324427f4b5453227d6a69a1648b560a88c3d333f527))))
(b 175
(b 156
(k 0x48c21303549c25aab329465112fd0709cc452244a1a91a1294852e530923c30d5a94ce5531309cc265286a32aca6a8884eeaf19133acaa29c98725425de1633344c61a1b392fd4b83a6505)
(b 174
(b 172
(k 0x1534954b2a4549c238d3cc93542a697431aaa794693a86d346d57)
(b 196
(k 0x54b8452d5289ca4b528d171468b97eef1da55c6d45d3248946d3)
(k 0x70ca4ef34ca315d9e97eac95248cb52a4d344e5325077c0ce19e8206a9adb54934653291848c0ce10a39ebbc25546d348d4e7697f1d)))
(b 172
(k 0x81aed0f604b134d27)
(k 0x11e9aa4b3924a1394cae4b55751b9ea525fa269ab54c75445d9aa24b392ecb14c426672d548e068992546c4d5aaa59469ed45031255389ad6575494431ccb14f53245ce5df0d))))
(b 125
(b 159
(b 123
(k 0x10d46d131137aa6a3851d2b5351d49f86a327ed4440cfd7aa1a9aa22849394462f3d)
(k 0x18a611a4713847909ea3288c0d17384da4f4854ce3689aae9910353a260c6a73a6a29a836a9cad50c6744e7aa9))
(b 147
(k 0x84a4499236428fe4686d13646cf230c15333f11b81846d33034248ba0705bc8793166eb1cc440d3246e12236f586a5323)
(b 171
(b 103
(b 203
(k 0x4a4136e91946b94b34a70e93f916538916acf4ed165a29d25893e6a91705)
(k 0xcaa718a79922a09fa88a3214ec5464913f4673ce7a76847c65093cd293a4d55460a6909b928a2a9ccd23d8a5893e6a819c943554e309173d56c5c445d28ea0a53962638a2a9d39629aa7f))
(k 0x15b569b523154753f48c922991294da0a9f9fab51849d15a2a89b48d3a3882ea6d4307a9fe4a829d2cd48b148d))
(b 123
(k 0xf57ea441fc8e478d62452945deaa9272123253150d1e4997aa32143b8ab71d4cd2945e1288c8c9ea4a79a2286891445291d46384a6a0eb3f1fe0b1b)
(k 0xf57ea440cae93faa461029e3b7b52d29848a5c94717a84d613234450d8d962829d2c5)))))
(b 120
(b 190
(b 103
(k 0xaa95e127e9c23cdea7f9cc4c810e12cd22d3e70b5413935b35237fa1e70852dfe7aa7d192b48bb862609935b351322e06e9)
(k 0x41c7aa647940c212994fa32819c276b4d1b3fc27cf2246e97f9091c50756891bd5093a4e14487910c891acad23683a067f9d4e14cb342129936a06125849eb2340d9a5f9da97a36c5))
(b 200
(k 0x7fcd525081b14cd34d1944e3a70bd4ed15277a6a8b87ab854661c342a60677946389fe999a6334a345d1b9ac2424a99425a656952339e649d1d4251919cf345cb166892bd50940ca92c58afd)
(k 0xef34c9d38448e128193ac522669a1241d1377a36629c219b0d3f606991ea7ea36849a67086a8ff1d81aa44d4793a4891fc85669c27787ebbd03474ed3fc4f9fa25eabbbe6b093853333)))
(b 103
(b 171
(k 0x424868ece50d2ec84c1447884ce4d65dba42b64c9a54bafa26829c20d243b34b941686d5)
(k 0x1ac849ead58db34c54ace901a51ecd8489cbfdd2126c911cb57a977130d51ad39416122268f749053a5eae1))
(k 0x1a57283c0c23c4c46c614d9eac5046a6489988f22fc913d4798398ae11137aa0e848f248a7e3ba0620a6b7e91e0e981ddd4b31444daa1a86d8191e829c248c2536cd))))))),
(b 110
(b 112
(b 99
(k 0x429fc0d1ee3cc8d114fe8bc0445cde1131f184ee3c4fa398229f4a5254a9184ff13)
(b 87
(k 0x8b138aa741ef6f5499a2497434d3a669ee850614694a66d1ca19ee9f91a19a452347252905294491fd3908a3ba76271f1498992a97a8666b9cfb)
(k 0x47c4ae020935f45c51214793ac46039249ce451fceb16c3a8731f1ea5513234a505d3dc5f1ac5b2743d1851347887214988b68fa6e7c9fc794a95144c308ba1d9ee39a349f3ecfaa9)))
(b 98
(b 184
(k 0x224ba7731c571c43b19c1c4a23388e2b8bea301d9f44d5a83b38952509cc4c8e2548670cc6d4488e4694253)
(b 164
(k 0xb522e39d057d27f4d14373c14334a6334eb264a93591a42822932b51fc8d134a114ce729)
(k 0x105449ac3f88e80a46258ee518663988511c1e9ac669cc7114ca982cc4aaa2aa4a0286880c5cf71cc7fa091343531a68a4a7531284b51ce0a6f)))
(b 161
(k 0xce1ea24751b4851e48f024d051d0e2eb47d9a95234a38da8090aa1)
(b 168
(b 184
(k 0xfe3bda55169d394a45f90e46db4cf255191422b9564699e75132389525a92a669ce678f4466baa8838a348914c9533499b699915ccf236aa67)
(b 190
(k 0x4b1ac1cc7f1dd7e65cc41e96ccf19c570fe358ee438ae2d8ce46be454a0a518ae4291aab)
(b 160
(k 0x1126b18c732268ca425b1fd8125e8aa92a0a7a9c9bc12e2a22836a64891fe263599e5191b31)
(k 0x6f2ad3d02b378e667ada7b9f28b95612a3d27475234b74128c2ae7a04b19e2aab11ce71be929c837d04eb2a49d1de6305))))
(b 182
(k 0x214cf4748d1297c96a4e91a4ca26788872545b44c8d2255208d8990ab5334992263a67)
(k 0x11d1cc892640e52a4c9a63d1ee66a142fd9a4cbac1d657125054759a4e91a11a730f4855a95613773c6d3205b25a547d2d4890fa8d5499ca1))))))
(b 182
(b 125
(k 0x23ecd3dc9796a2466d4c9ee42897aed3147522712740f3737ba862d9329193a368c2056711dcb50a6b7475224aa34122b54991e1ac8f16c53438a8aac5b0ff42ad447234cea9)
(b 160
(b 89
(k 0x475222d9c447264b12a41ef1d778963ab243dd1347a6248adc1c522478f726471244d3534b733926bb)
(k 0x8b838b34d33bc42c6c49d0af751cd291db42eda6489525a9925bcdc2a576091549921e96b6f388712a51b0f517254b54c96f13))
(b 165
(k 0x33bdc475257bb4d2328d314542d62a469325d9525bd34a1a464c83269a672d51a0ee85264bb6983491e469324f99d5329)
(k 0x24711435310c946cce5a844e5e5a8b64296267226c9a683365e710e2c92648d51c54b7))))
(b 190
(b 168
(b 194
(k 0x18e4ca7a739466791ccb236be8868e9963983d12d8e206879c54687)
(b 131
(k 0x5b439e2990c98d99a38a1e5db9c4753e398ae2925b4dd1d43c8ba3ac0957254f50ec7)
(k 0x15d6a46976e731c7391a6d9ee7133c24a33a7d49639264393213ec721d9ea9033e46da19c472aca35651d4f81c5cef91524c98f6d3c4a34384492c5b27c571462d952870f95a9766399e9315)))
(b 98
(b 54
(k 0x8acbcd322452b34a1050c55326698e69b24123928967f6396aa90999199a509ce678f75a851b251a1dda621ec754c9c3350a4556a0213c9ac6533c8512cb55491b43)
(b 164
(k 0x264a12d473a350350c91334224531ad8e67aa450e2a8f98e75a5e88a0671)
(k 0x28e4a38a2a6991a54cc463992658d6469520e2679fc8539c8d28cd32b8a94556d5349934d5d554e933aac1fc66389a61c4a3264cf1deae0ef3165969535154fcd30716391a69a2a44db4cf1d)))
(b 91
(k 0x10ab52fc992469884e3390ecf19a89a4665891b3ce73dceb47d1140e86710b51c4ce43942236e75448550cee8d0f1439965d99ad30ae5d91a1948723c9567932a9)
(k 0xcd284b539c43d8ed332c15d9a2ed32225a6678265931340d2350c951a47933cd34699610ac743ccd32c4ca34cf2d55267))))
(b 86
(b 214
(b 180
(k 0x1a71d0f5133aca95b44b236a69ee97a8651a444bd46a0aa293ada42a86549d6b2829d352728cf750cc78ea7c0cda6cf51b3e5438ebcc899ce63a629e94701054ad4cd678ce6991216d1eb7)
(k 0x10d51a7c912dd0123c9908d4c67a4f9f20674f9228d869a627b4180b9c0a35ac4cf745e3a44d2711a54a44f728cf3869654f53128e02cf086a7e3a988ea749f24c51d3be02c7))
(b 206
(b 160
(k 0x2fc6f5147543d6d28a98952239a6b704c9b4f72a52f89a2f01)
(k 0x4345b4049eb9d313e41ce02458c6338b6c72aeb2a860b63d24531606023a9164f87b99ccf5b95679c54869f64c96e24e912ddce21af36385a98f4104cc4e4ec95b4bb2a416d9e31ade2b4d))
(b 198
(k 0x918e99c8f0b611e9119e3a3fb3d01069bce3a80a62c710187a1a5b9a6a1a46f1)
(b 184
(k 0x43489053518969f34cfb054c4d9e429e28a9f6b731c869528b8fe8aada7fa4a9f9a7270952858e48bcc14ea20a3abc54cf3c66292acb01)
(b 160
(k 0xa90a1a5f318992f86a447511298922b702744ccb98a7b01)
(k 0xa6912dc6727c4f62680b9c16e02c70de5b976b2916434b71519e81a428da2e7d95139c533eca331e1a2d5130de912ec44cba42adcc73ce2b4d))))))
(b 198
(b 160
(k 0x4fc263053badd6d5542a5172ba63011769890a679452ecce8e95247cbb434eb2b96e91)
(b 120
(k 0x254a52848eaa4275a6549963799d31)
(k 0x9f1514c8ae47a444740417927e7e7f5a996919926999a6709e9fc8f488b711d47a9a91404ee5493e238404b566bbd2323c85246992864ca349d111158e275a445b93e48aa4cecf)))
(b 206
(b 70
(b 180
(k 0x10a5492275a645353ec72c43adce898e230952b50ab548ea759e24794648b3422727a09ee4f94612746c4cf31c69ac9046a7c757399a4a952b7)
(b 172
(k 0x4fc0e75aa356e809324898f1b13f7398e549f72b14354aa231da679c7c2349f549226693323)
(k 0x49ecaadb1a9e9e3410a957d6e11b4d34e4e48aa279a030d0d349d237d8ef2a4911fd4d11b50cf75aa34a367848d234534ca9265e311)))
(k 0x21a8f33d4d28cfb3cd1f4041ee8d23d6e7d94679cf55119208d47adc9f28dce4c9f679a030512f4350548891cc56e04738cc602f1))
(k 0x19a93a8cf3244b74048f2642f2b75060a2446718c714061a7c8b74fd2f3dccb50d018e8b7089add1b3d48caba7ccb28e62e70b74693e80893a34ef50cf34063a2269127ca340662cf)))))))⟩⟩,
⟨⟨(b 134
(b 159
(b 91
(k 0xf537a0c7d3542470544e8e8f91f48d157e9b28b87eaee167b2724d5233f5178a912184897aab414ef591a6e2c87ec55b28b8fa85)
(k 0x42ca34bcb54147ea7686a1e26eb58b912a1a0429e7252a1a7e9ea11305254832b4d928c1fc8e8ba0a51a9db7231763f94622b0b869ea9f8f528d157e8409f47fa96a2a6ef542e2f13))
(b 167
(k 0x36d4282946a706ca85056d8c23e96a40b54fd44c1fb5789942538439aad929d059182becea5ab298a9ca18bc5489a16979b617c6120c6f21ca7204bb44e2f011fa02eab626508fa97ad62e919b6f5)
(b 179
(b 162
(k 0xbe911232f4fca754c2fa1b3b35505125a593a1f4852045d184a33566f17)
(k 0x86a1ed507d828a60fb3528daa60c24a1127828b28b9b26a8fe1172f9ed4260c044d50924a0a9fa1a177351bca13f4af131415225fa38184671bd122e88f352af0d9d84d576675250d3ce1715))
(k 0x42a9d432ed3b124a31fc6c9066a9765382fc15373662a5098291))))
(b 141
(b 114
(b 80
(b 91
(k 0x91c1426b2f278611f4cd2b90f0921677bf446c926686945dc2ed)
(k 0x3fc22b3b3e63239b35093f452e0e22e9bbb63697a1611576cee1e7db4cef1aa7c9ea217050e71756e12e1107496529c898c15178483ee7297925177e94e0cd2491cfb185370c253c2e3323))
(b 85
(k 0x19a85a444163685b4c9d3bcff20a1e72945d2f21ca788a1643d172361211b053cc4367694c3ddae10fa5587e228913f4de2887dca53f22c914394e20a8bb4ca71fd0b244488e636b351b23)
(k 0x36a5e8ba166912c611449115c1be6e7a8328da7db4e3276aac8f9de7d9da4ed171b50969887bb5c285a343865e9f86f48a167da1c1b64a769a6459f612230d1c3b4c2a58539a46f19c6b70c5d1aad)))
(b 110
(b 131
(k 0x1151f4839da1651c043fa76b0a62e90fed50d935a52368fa51c240f673849d23fa329d9da8f1f69da2ef5)
(b 147
(k 0xa0c3d1743425f01a1a16539fe20ca7234475189311236262e92bd49444498b83ea9d470923e7fa5ef5)
(k 0xf51b52f4ec11ed929c7fb89ea3d54624a768bc8c3ecf5a19428b9fa6cbfc67a368b9eaada96a9a5ea3898ba43a62e51c243dab671844a9d9e28c7346bd646cd)))
(b 106
(b 174
(b 187
(k 0x19a24c5cfb03da3db26d4bccf29c26eef6c99e3e99a53a44bca62b3ae6b0a9e3166eaa9a68f8d32250b23e9305)
(k 0xa3a4505091a1bbc779e697ab687856cdd1547cef4c62ee133c23db2458da538359bc8f29d227d869ce52f55d372460b0b))
(b 162
(k 0x13133c5d4334ccd41d0f3eccf13166bfc21c8a478ce568854692253814dfb1d1bca745d053d8a72548d21c913f59f23)
(k 0x42c284de69922b133448dde509fe66ba44783291eb16998a5389894f013e45323c21e67589e71570bb4d5)))
(b 102
(k 0x910f9a8a2298b847f01bd470b489fe6683f8deb142646fd1198ba869d8ef3fd254bd4770a0a05f2249137b3c28d9a869fa8d146a4a2e8caba3bdfa7b1061854658a2e3fa1e46f5)
(k 0x4549e86a42a2a8f8e6848912ae2ee141c12676978ab8b8fe848709a4ab1bd0d05c5721d231b3ccfb)))))
(b 131
(b 162
(b 181
(k 0x1492ccd52ec8b0672cdc2cd464fd21c84aa222323a4a1a8ea529893f19d095bca11a47b6aa4b13)
(b 199
(k 0x10541cb343d1921c11a65d24ce0d2ad2ecd522c7d43a32113493549d23c8359c4cfd)
(k 0x1059496648c6c32d226a86aabe523f8948f47f59a327ec4c11e3694c7b1bc8394887489562931343d193f4fe0cebb2ce0b23)))
(b 106
(b 174
(b 181
(k 0x474690ed5092438de3c922414f6298115425352cd516b56a96d9429ac6ca264886c95cf6498ce66ac429a2a4996228b1342db28ca1e8f)
(k 0x1134dd0b3b553053355b2439263d8df290533d9231ac854bdb28591e76a442267b70a3e4291a9ba7e8787b23485919f67987b2361705))
(k 0x574a48f21d766c8734541151e42a6e4eb55671122a7da36828a680c6422e8f414d99c87ca3c6b1bcbb8a835ac6027dbb4fd))
(b 114
(b 166
k0
(b 85
(k 0x7dcdd091294dc871fc898dbb47d0cd4167219a571bc878484e66f1744c5b62e3fa5286a0a07c7f9cc6ddae1)
(k 0x87bb451d174dddb1b3ed09047b361245cad5c48b95b0d769168284be1e8ba268f22e52e1)))
(b 122
(b 174
(k 0x2372902fc5db2932cca312245ccd3654519a6cca51e809d2854142825f3a5c285aa69a89a8dee18b9fa82a52a1)
(k 0x11b0a488e228c83492c9394963153f411d4270a369492701091bf5454ec696c926e9))
(b 110
(k 0x141105749466c8a36ac45191fced3f48311770a2a74a3c43d1e0d647b8443cae89b5622405fa17c6d4a50f3550528e12a1)
(k 0x21e073aa9271784a52e110d9da1614249a5298a22e18bc54fb0552861e8aa0e42a1628e42cec1a6da88c5c7f8d9f6d5))))))
(b 132
(b 106
(k 0x44c6911a22645474f92756667a9253c4421dfe2ed3143626a4bd43be0a9490e5aa164352219f23045ab66e3494e44a16e156c21d669b8e62ea17138b99b09)
(k 0x14f0d21cf50fa86905142479de8599b114642359af574acc4a6260c2f5215234de2e48846646854c4465fef57486921ced234a529e1abb))
(b 106
(b 174
(k 0x47c5c7b0a1cdc695699a87ab6e1414b510d9492f4895a82839b35378bc4c2452f749fa86bbc1c3158b9fb0b)
(k 0x384ef5442771353a169199a47c554502fb84cd5990e9491e9c8284df133bcab11dfae9))
(k 0x4ed0b09142a52174ff5099a5cbf4a53a48090e5281de87a2f117099a85089c44e6a13fdd2b308bc250142d6a778a2a1ca2973093f5193fc7ea4684a85d2cb)))))),
(b 155
(b 112
(k 0x5aa8c7f184b31a4d331479204950d29191a4048f6996640a744c626698fe929225193144d66a1)
(b 98
(k 0x39a068da26b6ca5312baaca4225273566dac29f243d295051b6152198c0498982252b53f92b25083599f25d88fac98e51c344356d3ac8e0f2af1cc951350d23e622d5237c839c84e94357705)
(b 168
(k 0x2343d846c7ac11c52f4c8aa46ad495284bf34c25499699424881cce29924c952449d23662af04c5325360a4a4a91aa30711dd3a0e63d0cc7f1dcbf235321847350898c4c793fd273ad2ab3)
(k 0x8f98906868e61d7052d6869113a408234ceaf304a31cc0f52a3aacd323c9a6114af11346d8240a5e46a64a35a96513c75245432721a5a946c5))))
(b 165
(b 103
(b 203
(k 0x24b054bc8d6051108d8ca4a4fdac11ee38ca0a4153e4e99412dc62b9464e9265298a29af94c559415215b53f2912182a368fa467f8aecc4bb21d25514f94a6327b)
(b 182
(k 0x4a4f744421d074d137b49c698a8a40e9b6f0874c926479ee4f8ae96cf759)
(k 0x20729234e3485314352507b9893a529668894643a1ab712347946718a6c95053db14a3a9a88aa248c8392840a47059887ccdd4f38d255755920b6d546529f)))
(b 95
(k 0x48c730e3948c23d93b533146d2321fce31c4c594906c90566335338a472f)
(k 0x13eb3324d33143883996543184b769a5e04fa76a63f93c611ccc93cc1dd66b740a94819e27b84c53e7359946304b35dc3d4bc8d0e230a7686b5)))
(b 160
(b 103
(b 84
(k 0x7188a033721c5b66ea1c8424f2187a368f9d33d26e388d246a8e8fc653124e34932228ae13291555535366f0d2a28ca8ea6a8a9e898c9e1a9488cd1c7150d1f90898c35294648ca9aa1c850f13)
(b 114
(k 0x7f05b1c63280a1cb72048d0c22c98a2d8ce7196e4693143511081c991b1925a3cc723287a5e7fa2e91a4e8fae215b62c3d0190a0a7b)
(b 194
(k 0x11b45d0d56c9138d1f05d4393a8c8174c68702ca338d2221d475ba3f13)
(k 0x227292dc88c9d2147c27a8f6289380a3e8696e4746489a8a9ca1a21e86cdd4347d8a21d2144e022046744c535468711333a6e8f38c9fa6e8fa8e90db6325b))))
(b 112
(k 0x7b15d80aa286a7288a0c509463491a3dd14bb047afd424894a24513254f65750d44d4731)
(b 157
(k 0x235469134c8131444d234c4b32064e389a68098a99)
(b 121
(k 0x20e26992fc8d22c8f2468da26a5038cc602af04ca0e264091aa3)
(b 193
(k 0x834c491444c547d2143422671508a31c522030cc62701284914c98a8fd5d19122388ce1e9068f98a0ef8cc4cbf1fca148ce34ca4c2454a404c538889c64451ec8d38d32bb)
(b 67
(k 0x47d0522662cc51b20d21090a0e7b0109da6547b6a6257844e7691a65475da3f1913d87a3ea18ff46d314841c6629fc4d4780a1a1071338d5910f4ca36a3a3f6d0718991a71aee3353)
(k 0x51a748120cbb23c932bc4c6028c906348fea1)))))))
(b 120
(b 103
(k 0x23c9328ca3a7a92a9a2f8e651a1ea8a1a830fe49946a8ab641a4271a4a1025b1134c902529c4f72868f0120a98a1a1f2af3a652a694641aa24951744d5128d0f4347cc163e9f)
(b 95
(k 0x204d320d1328487a5e4a5d664aa251a7c18487898f69293e05b43a95c60e73128c8720e7a0e6af2cc9f01e96da660a06874865301)
(k 0x612041c5a641a4e9d51ca315b80871c049f2263a93f470e2939e71f408d23ca944fa8e388b29ea2641a3e28f237987f0e28728c9f24c83131439063fd1e02a1)))
(b 110
(b 185
(k 0x950f95296e3993e811c44f87a3093a97ad4830e641a5e8c8c2991273f856309e61cc7f5ba841ec677ca6225ada89839a34812545b20a7b5b846be53e115131547b27c5086250cc22aa3506a9)
(b 95
(k 0xf9087338b63a8e62266771c9c979522dc6421ca63b896519065f838be45311c7720ce701)
(k 0x27602712024fa048d20c7905b808e6519024187111c834fad42268393821eb66112138a8e8b9ce028ca843ea327c8fe1f22d9f43fa84951f22d9c6023e53e1c44b0c48716d06a9)))
(k 0x28aef494e34652127c1cd3e62a329796f3120c4dd2286a8a2da320f6c590882cc53e39846a1a574c51927d06a9))))))⟩,
⟨(b 146
(b 102
(k 0x2027b2643d4435945f48cf7051328298c2ee993481a6ca1d42a0cc7284228f61743fe728544caa4c8978f2f5444070f642a2287ce4d24894293083508f64090148cfa4287b214bea3)
(b 84
(b 95
(k 0xfec724cb91217fa2685a2e92849c855d879a48b93d4fd17243234a626f5)
(b 81
(k 0x3bd21215112851b3a4db31c46cf6429de799fe5098e2d3478b93d28c7131e5f01)
(k 0x2169dc043da26639420d38f45dea74a7221c7b1a422765125ea9c94285dd4a194663926388fe85d6e426128a44ca180a9626f019c9760712ca4c214fea152e426f)))
(b 120
(k 0x1d299559fc4ca8c6b49415ce23f90a35871284de93)
(k 0x18542a313f82a6e9ea5e928862f8fa6b2640b67d518d682926f54e42147f265564b897932954986f264be5689c8e3011e70543cad05f48ce25095b1335ba4185d23d8d60c13d6ea7b2160abb))))
(b 141
(b 186
(b 215
(k 0xa71f50151d094bc7147d23093b549376a725388f29cf39194211f374965f0f11e92834a4cde518352e49323ca32454f0b)
(b 175
(k 0x2633b52c47e764785fe973b8c9fe7b28c9da3282a9651d2458d4b53466c5aaf25)
(b 85
(b 188
(k 0x20cf65595c419fc8723c47a4c284a641926a7)
(k 0xfaa5c5d273dd2f43c7fa1e14e5f1fc52e0abb20c8fc3ca3b69ed4714b8ba7693a3e74906518cbcee1f4909abdcfe51926879051f48f2729352c34a9e76f3))
(k 0x10f3fd3707b8ba0a87a4f1f1ea6ca468d8184f6408748f21c7fa96d91be2e3fd3f24aa5c5cf37bab43dcf68b91746e6e9387abbd4b46e4a47cf752de747))))
(b 162
(k 0x12528c1ed2651a4aa721c2fa227f9ee1465f21c8f8b95e84b643de628fc14e9)
(b 178
(k 0x15d6c94682c04932ed25028e0349408c63491e9c95e49a9c17caf9b8b325c692048329ca311f87a168fa4b5479a5e9ba16e9)
(b 174
(k 0xa4935524f67494649ab671d344162eada3e3ea46879b2d33cc07b6acbe62749265394614ea324ce9479773708f97a62ad94e08f8ca3e93c1493354f621e6f184a79b9470b)
(k 0x42d1e3eb54e92ec3f91e1acaf3a57680a6305085a3caf6a90692a0aa702764b47a32d55150587a6a988a14c602ed)))))
(b 131
(b 162
(b 179
(b 181
(k 0x2032520d4b24b210a6418be5994345)
(k 0x74d5c854953748490aaeb7a6e9f80399094ef6bfa96b7c7c88cfd0b3b5ac3a4fa1075d1f420dd345298d6638185d3235d9420ca3ed6ca2a4a533649da0e4347))
(k 0x90c148312521643173a4d9))
(b 186
(b 85
(k 0x11724c35576639074b092a64fe37ce4519963f9aaa11063fa8e82a5e6a9f44a47f2993a499aa8f)
(k 0x478d31b10b478fac72bc14d1e3f906228faa121e85b64254838d8954995e638c73e830a52cb31caf1fc368d22a8c289a4d1e2168f02f24d1e6f1f5435b))
(b 174
(k 0x1aa9315e196932bcd5429ac3d8d242a72214d6ae9d2bb0378bf4528cd5429f41bc7d598d611501354a329926a10ca49976748d68b885cbc991acd94d61e8f)
(b 168
(k 0x8524caf0ed1bd0a419766b236978b68caa634a527d31c10b1b978ed859e68f8fa08742c4626a1)
(k 0x20abb5151104c4d29aa6eed85a26d51f48b84cc44bb31d05859e73914544d2585a5279ba45da725098e1b3112ece9284c70a4ca6b685bb51f0f)))))
(b 161
k0
(b 156
(k 0x1094f44dd1e84a223fa6505085d354934834c3eb652e6f2102da1d5e479264b906638fe5da5256d2748c8f4ed0b9082bcd67120c7d23e2313)
(b 106
(b 186
(k 0xf94c90aa707b8281ee5e9194df289a3c22e991f5372292607d4c9b4871c62621ca1254932b850a1c5b24c0a79113a62439262da3cd2d5)
(k 0x359ea3ed1418e85e4e322126b2648f21e921330932d111fc9323e6e2232742626d5))
(k 0x8d90a5190e47a164988f63b54f50495465f7a8318e234ae42dbd529478711f4a321c286b92c8fa428fe3892a7b24c42c7b9da8e91a2e8d90b89a3dab21))))))),
⟨(b 137
(b 106
(b 174
(b 175
(k 0x2349116a91a26adc84a9091a0bf4568d6499228a832dec752d4ad264a958897decb743cad4cd1ed32aa54852e9aa950cfd56a0a8a858a3522938c9cdd151339bcc4999665495a7e9338ad856f17)
(b 147
(k 0x2428791b2f57d3749d1f244235332316b4486d1e4693dd3348c9946a2a044a36876b030d0d5a58913371a55317)
(b 112
(k 0x44c0ee8d8ba26f743ccd3f4e722e699ce1dd171aca12b434d1e50d6dee7907b3691a22ead52c6b43ccd89846d257b3355b44deea91074bc552455f899ceb5)
(k 0x44bdd2356ce72d408dbbad71741dee739fabda465a8235ef171ac694dc27f5123527184fd8bc4d52ad069cbe260f7234c8f20d347bdca89fa738ee89266b646846cbd6a91))))
(b 162
(b 147
(k 0x149869cf2f1499d952ada2b1f4dd190b6cfd2f2fe4286bfca4a2a215669b93262d6b50d1a524034dd5317)
(b 105
(k 0x877f872fd026c5e965aa3450d1234842d2deeabb4c469fe89844ae3138b90a6197b34d17465eea9)
(k 0x434fd45483a4e97926989668aa86ff34cf707ec550f73a2e8fa0e1fa871a4d347e264bd1d4648d7ba44a9)))
(b 156
(k 0xb70b5285fe0ee8d25c44e2ea15b9121ff1756889aad2348bf4e1)
(b 180
(k 0x13f0d342d1a8b891264b5057b8a323fa2e82c2ca9588b716ef7384a905b69cec4e62e86a9290c2d1eed1ac6695afd)
(k 0x152429263a91aa295a48b0c4c616499f2ed11e8c872c2ce1485da42c7fa1693c3ce57eb1c2428d858990489d67697a2f0f395a6b1)))))
(b 118
(b 111
(b 162
(k 0x24b534dd432b50f4eca907b519254852f21d0d4197eff117b68405cb533f53a979024052611a43a0ca324d5313)
(k 0x24c2a51349a0ca3244ad41519024d1f45859fa54c244853a9487ecc5211fa7f739522a7211ad111fd2701))
(k 0x56bd440626226a97aa4685a0cf9085bf50660a2e913850923c56a1242d094788ba767fab5ea49afc2ca1e848d6728ea7a844d26a931c2aea1ced52f53b4e5419220f554a0c7724ca344602d3))
(b 110
(b 111
(k 0x7ea1a7744c909fa849fea14a449dfa8483f5564e9fc5b28e021da7f3f50985b9c2fdfe25e892a45927626669a623efd3fd4334d170a98b9fa44822a24a951c4e02f5)
(b 131
(k 0x264830b2419528093a4ca14266024191e5b946770a946501448f23a91e4e932f5)
(k 0x89a0d1511351bd5091193862e73aa67aa769196e7f8f6213134a4e123c4fe26709ce4ca77113fc2771f70a2e89bd4e6e9089405153fcb142e223b8a123d0b8481e4e6a149c8d23c9d11251b85eabf)))
(k 0x20d22fd117848466825f4c511091879ef2158912d304562f0b4856a7b90d41cfb0fb5bbdcc739c2dc915895a54c3c4e521455624bd1784c2da670a3cf5))))
k0),
k0⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x400a0004300000000000000000000000000000000, 0x4000000000000000000000000000000457dfa010010000000000000000000000000000) ∧
ClosedState 279 (0x400020000302000000000000000000000000000000, 0x40000000000000000000000000000924d2dda010080000000000000000000000000000)) ∧
(ClosedState 279 (0x2020000300080000000000000000000000000000, 0x40000000000000000000000000000004d6dde010000000000000000000000000000000) ∧
ClosedState 279 (0x10020000300000000000000000000000000000000, 0x40000000000000000000000000000824d2dda012480080000000000000000000000000))) ∧
((ClosedState 279 (0x100a0004300000000000000000000000000000000, 0x4000000000000000000000000000440457dfa010000000000000000000000000000000) ∧
ClosedState 279 (0x400a0000300000000000000000000000000000000, 0x4000000000000000000000000000000457dff010000010000000000000000000000000)) ∧
(ClosedState 279 (0x2020004300080000000000000000000000000000, 0x40000000000000000000000000000004d6dda010000000000000000000000000000000) ∧
ClosedState 279 (0xa4000300000000000000000000000000000000, 0x4000000000000000000000000000000453dfa010480410000000000000000000000000)))) ∧
(((ClosedState 279 (0x80020000300400000000000000000000000000000, 0x40000000000000000000000000000124d3dda010080000000000000000000000000000) ∧
ClosedState 279 (0x1000002024000300000400000000000000000000000000, 0x40000000000000000000000000000004d3dda010080000000000000000000000000000)) ∧
(ClosedState 279 (0x400a0001300000000000000000000000000000000, 0x4000000000000000000000000000000457dfe010400400000000000000000000000000) ∧
ClosedState 279 (0xa4000300080000000000000000000000000000, 0x4000000000000000000000000000000453dfa010400410000000000000000000000000))) ∧
((ClosedState 279 (0x400a4000300000010000000000000000000000000, 0x4000000000000000000000000000000453dfa010000000000000000000000000000000) ∧
ClosedState 279 (0x400020004300280000000000000000000000000000, 0x40000000000000000000000000000924d2dfa010010000000000000000000000000000)) ∧
(ClosedState 279 (0xa4000300000400000000000000000000000000, 0x4000000000000000000000001000000453dfa010400010000000000000000000000000) ∧
ClosedState 279 (0x10002024000300080000000000000000000000000000, 0x40000000000000000000000000000004d2dda010000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 118
(b 182
(b 160
(b 156
(k 0xa93f5230a997a8e93a769c96691d8d430fd97a46a1a2737)
(k 0x23c2f952834dca316654b54bb24c4e9464989319cbb294b31234de26a96ad7448d3a549460a9aaa0c9148cb36ac341dd46358779f5252a506fd))
(k 0x106a92ec934854d0e94f94617ca33f47eba6a2498b2a0ce928c51bf67acf354575374f54649aaa96a8a909fa74c7c2432d1c523a69d24bd713a523535c63f966494ab27c6b1ec7f3a5fafb))
(b 161
(k 0x28d3d8f99f11484fb23e88a427f97e7e9f72d11f7e9aa77a4654c34284cfa5893af52d44ccf2a5239e840a94bd285f62853f2d450aa49148e3f05)
(b 189
(b 103
(k 0x106c71ecb32640992dc35063d90ef123c4197a9e9254158e1d6913a4fd789fc2f506638ce67a4c23cc7354ce3d838932f133d069d)
(b 91
(k 0x1c47391aa6d04f12752f25f23038aede2eb38c5d9ce2ad9e3b9323d906a891f275462af132ede2fd)
(b 115
(k 0x3ac9d09e748e6829fc3a8a69d4e627b0f75a3420b3d75a829093ab3242358fe2af05435250eeeb3a53f3a976fd)
(b 99
(k 0x398da7503428df6638fe4c50d3f4837893d13)
(b 111
(k 0x753ecf139c9303d3983f5023d4bcc93fa643ba8c3c6267d8fd445ce9d)
(k 0x3eceaa50599c4ce3d99e41a462edce9d07ea0cfe5d94a519c6499034fce71c4738e2eb1ecea1068139cb331c8f1f444d923497e369c53a99))))))
(b 98
(b 210
(k 0x299cc9d1ac275070d1fc3f9c67788651a1a9193a54a9b2510f929fae911131e3e599f6749ced5)
(b 203
(k 0x25b1f3a47397a4798ea39f7252424e99e5ea3e48547549d705)
(k 0x7ba1b2b2af1345d032468792f1961a7fa069ca22142ab2f64afb22688a42748d58685ed964a4860a20b0f4346748c5e8e29d54814cea992a4e928c917ec7c3f662146ab1fe4ae7)))
(b 91
(b 210
(k 0x1530d1dcfd274435fa719debd5342227f92b9c419c6559464eb3c979527e86138cef354eb1232e9c69baa6267b843a6ea93f61af1)
(k 0x8388a0a5ea8c20a8f549263a9464eb3c41556e7088aadd64452354a5ef1))
(k 0x752548124c44e629d2e491acaa697a59a2251843c45e2a9))))))
(b 100
(b 166
(b 126
(b 87
(b 180
(k 0x284075272793e102c93f8cebd48c3c4f6248ae89aba1159e4e9563cacc16e262281d39d1f9791951d254fdeeb5)
(k 0x51d1f5e96a9e98f1d15788a3e87a460bd08eea63d5d118ea4ea693f55632f13dcab9565a99e5e8ab2fe3f25))
(b 97
(k 0x17acf3b91f87a566da431d0ee8faaf2511d7fa269da9a8c96a63bc497a1e93a3e2bb374862695a4663cf4b484a8b30f20d7a3c8e248902919b67b91348cf75364315)
(b 82
(k 0x554ff545315353d33cbf2ae67831ca1abc75275351925e93c55e2968bd9de81254a192af41dd194f47677a1e1430f3dd258aa5ab5)
(k 0x16655a64419663b8f6a133c912c419e2a8ca9a47d15465e298a7a15c8b1cc3f1de4abd11978a3e98a429e881da4ef92a5a3bc329028793c672462ab5))))
(b 161
(k 0x13d4754f08963d350d4b51157444a4266a46ff13b7da4e96a7a8fad42257a5aa5a6396248a46cf)
(b 182
(k 0xef0494cb693f92f47cf177a5a90ad48a93e2b896489d6bd14ccf11f3c4fa959725e8751753fa5ab52acb96783fad4b92f64a7702d8ce9f1dd2515d6ab1)
(b 189
(b 87
(k 0x673fad496a0a92af4bf17a5599e4885e9d64aa79d6530229256a7fa9e83106548fe0aa3a872875597ec7)
(k 0xcd2ea33a5a772851517a5aa0c2f506589226d839922bd2ccb12d4ee9d0b143d7a4552136d063e92a31ca124ab59fe9f9d6bd299220833fa5ab52fca12444963e869e275a5a9eaf4ee75))
(k 0x55b249d13ab12444fd31c1a5a1def7204b18a9522699eb517a29962224b53b911055d7b753b9631d38cc713a5e9623a98f0d044b1d56ae99e599623dd132c56a66c553f51)))))
(b 178
(b 126
(b 180
(k 0x1434dc2d5cea19224490291962184892457b2f2569b8b518332912bd286aa918a1bfd1f4bd2b48ec29ec745097e4e956588e74ed5b112909df435aa144bd3baaab69587bad56339ca1b5a369194ec9)
(b 110
(k 0xa2a24fb2c4db484554e6aea92a690a64a3a758326ae8318c732fd85448ef1fca707311a26c1a268af1)
(k 0x43cc90928ca44af4853f99e759933f2c48f9e264963231120e2649d4bf29de24095667962ef)))
(b 84
(b 115
(k 0x75bbe0cc9152c1a252127461093a269a599deeb)
(k 0xc28939962a92641fc8155b24792842054e4c8fe50ae49111959a4a9eb0a90ab6868a1c7d3d71a5a1854354d2f324857783291277b3d5b14344a8aada7e87a6f1f549ce243273cc909deb2d0e2ab5))
(b 108
(k 0x8aa1c4f8e679a7a7da2ad52441667d4f9229d22a779155ea5e739d607393a04991f51921d9e75)
(b 102
(k 0x1f433d720baa93ed6af33244647f3bd6a4c9ce509d42d62a7199a469ce5499e91)
(b 132
(k 0x19c1198f93e7d6693a4cacca5284910ea1def3164552cc7137a3207349c7cfb2053e54847e32ef33d2750d5b13a44accfb24e48c54ce27cf35c4feb5)
(k 0xcd24cc92fcb327c21d7a5997e7f17e8a95667966649d48a9921154fa4e875e9c6548ce24e7359a3289))))))
(b 184
(b 126
(b 110
(k 0x19cee391ec2c4ee3da2a9d4845315d514ce398f629a24a705136d571d99e44a1e2f27882e8a5e5615a44343d4d14e2a7f)
(k 0x142bd24424ccab511f2bb12278ce64a2489a467f9e21427ba86ff2ac90ad4c98a9627105ea861e649628d22a5ed3f43c3dccb155a8a663a5a5d45331d2d53492a2e899133f28a87aae44c557a7f))
(b 161
(k 0x1234f4286b55997b91b3d3f2f289aba8ba1b1f43d1b0bd7f84865ae31fe9a8d8a791becabac209bbff334d55d43438b55f8bd5645ad0d2345e4315)
(b 182
(k 0x594d503759a6291d754d2c4989ee58a9aa2a470d)
(b 189
(k 0xab2fc8d38c2fc3e1bacc8a966bd17e638e67f0bd2d49e0ab1538c8d1cd0dac966354fe9f22a5897a91166b896a5e9621568f31cb14394d48e1a67)
(k 0x355591ccb1434c70c75e8e67f17a5f844a26878a8a948e1a910b56a9122d4cd2a50e31ccf2ccbd90810ed58a8e2b522abd48c82a2abf2e52343)))))
(b 172
(b 161
(k 0x3bd152a54f28a59a429f9de9e8b597e90a162a75d0c1fd8e7da425897a8b8b54862b4d)
(b 189
(k 0xbd1fcb51cd231450f8feb34544c56a5ea2a91152a6a6259a2a3fa7c31d522cb31534e658a2a67)
(k 0x24ab52f565484448fe3ba42c93ac494a66a89d589cc31cb5549625e835692b52f4a9399d62cb152c4a933cb92f52343)))
(b 182
(k 0x893bc533545656a5994e0d5339665389eb52e4bd1bd741fe1e3b99a449d6648ce1deb56a8a913cc9564678ad24236ef2a48f5a8d519d66919725ec3443cbd3f9de759126483bc9f2f2b2c98aa46d1)
(b 126
(k 0x17b0f48c71234c90f75aa465985e9d49d2acbf244a70fe77ad418f2259a6ea1a4a8fa265e274204b389a3e8929d1b48d9315)
(k 0x26e97ad4bf48c2f523354b34f467899492143721cbf8ad0d0f0514d50fab33189a1e0c933d642171233ab3492fe2a19315244eb29d2319c2f4eab335431cce53aa61b27)))))))
(b 115
(b 160
(b 126
(k 0x1125fa848d45491254bb1197e85fa262a8ea4a3998e9d09e9fe22748255067f8ca8a8e82ed3a50c451d1dc8939844841d05695854d4aa924c9fe2ab3)
(b 91
(k 0x1267707ec9c7e9cd3abb224ef0754791a2f8e6779d61578fa249d7e81ace7113a42fc5505474feab)
(b 84
(k 0xfeab4c4b31564ec54eb0559b5fa7b86e5493a2ac992848d2a49e2cca92d87ea2aab16c9d3aca93fc9c16d6606d3dcbeab2785dba4a91a48a956509325497c933f86f19)
(k 0x126a127e21c7f3f62a8291639aac2fcb6748cd224e67ea2ab30748ea7f23d563d916298ee5d85f2ed2719))))
(b 166
(b 82
(b 188
(k 0x22a5f09fa3f83454a6c6a3275a7c8b0d14fb1cbf)
(b 180
(k 0x27ccf3449517ca120cbb04e9ed66504331ec470ec834fad4bf13779a4e63893a1f4d4fd574f97e5dbfc2f833cf4c71d4165123a97c8648976748b586d06ab)
(k 0x344e320cbf27a89a9aaba0687a8263ba48f9573ecc7156ab8a6bc98e5fcf64f05)))
(b 76
(k 0x992ac9f1273a93e6d49413eb5494953a9125586d4ecec929a24eaa286a7af7162819d686871449c64ea448ea428f892c7c9f2cc3da74eb04499cf71d6822ac752c4eb276d692cf64f05)
(b 88
(k 0x20a9d5748320a74aac449024e9a248a33252fcff)
(b 172
(k 0x892ac27d6a1dcbb4e8913ad5727)
(k 0x13b0d21e93a328fba4f7474ab16a086b514135876488be29a253e1226b20cd11ecb34e853486493dd571529a2ac9908fb35569133cff254ea245273dd1908c9de7a8aa1f4d31d3ab1)))))
(b 172
(b 161
(k 0x5044f95675912549266727e599528f92677a2e730abb88e6524734563ea097e7f)
(b 189
(k 0x2829f046a7e623aa7e6256688952734545add22f84ea353f4c4e6112b5549d60d6b33a51f456828b99c4fe3e5498e7d93e2449f3997e10f42ba62a7f)
(k 0x1633f45422ab5339d66493151d174951f484fb39817cce8523ea9474eb075b9cfb989ce869f)))
(b 178
(b 76
(k 0x127544a94fcef38c59a1a929de59491554b357467719271f39c1d5225595220d663f97e5d93a4983fc95a33d)
(k 0x54a4cbf38cb31de4997e599c6a688e9268713abf534bb0a1299065552677976d18a9fcb1))
(k 0xd1274c70a663a4cbf0688e68b9fe534fa7a9698e4591ea295618e730ee2998ed123d2614221a7c284a614d50c3d264a8ca63b448f2ae2a1d4952748f31c915f9fcb1)))))
(b 103
(b 160
(b 91
(k 0x388fe3d97c8323c8519cd52e448e0a98a728ca36889fa8680fe73be91b233f4258f68929e4ebb)
(b 182
(k 0xe947aec1eebb2790d3f4b329cb6832ac930d5259d250d171b45b59883559164999c17ccf41976298b3749267f)
(b 189
(k 0xc78b88992cfd48cfe3d1ccb8a2e638388f64caecb333e9a7b96c1068907ba256a4a906d53f56629b154150d45cf763874c3c893dc733f46d45c455fa41a0a7f1138796a7bb557667)
(k 0x1490932cc7a2d976a0c4c5c56aa697247d237bc451b176989498aa729298e6a9d317))))
(b 120
(k 0x45c5067a259122250f22c7f287254f8c21cc614f51f45d0f455e7055448303da24f3339624590692816d13153a4ab1ed2522c834f84fc141959250a47151072517ccf1ccfefd)
(b 125
(k 0x2acb306aaacb93f8355067316d1559927112c427cfe3991e499e653972112f32349d184a7599630507997c9f599225c962fd)
(k 0x13afd325192c4b905aa0c9d27d17888837e9d21ccf32ac6129c9d8283f68236a24ab45cd54451d16c10711a494d20d413dc812749f14dfa6a9fe2ab3))))
(b 110
(k 0x4cb45453ccbf22d1927c2ae3e8a840c55452fcff110b58a9fe16a7f8be668f23ac553e4594a0ff15559154ebf447e8207f408e7414f9e7051453a515204ce66916539060f777a0e322249929da2f1)
(b 104
(k 0x264e71cc8f31c4553f053bc1155ab9cce428ee418e71dc8331cfe50916fd0e27b99a1ef1544cfd33847c54673a4938c8a12645b3dda2f1)
(k 0xf77894e4e9432700d674b9ccefd4f94e828e64788324de2b5))))))),
(b 146
(b 155
(b 162
(b 168
(b 179
(k 0x28d225399a2a9434702be99539225694715b599c0c699af99aaf17b12fb1d7d32509229d)
(k 0xa33bd1d4dc3165e3a8c22fd2f778f21518acbcb130d75083ca962579873d5648eafc9ea6e4fa4a5fa8ed6265472bccd5644c99c4f98a40a8e771f13d8fa4a51a5e5f9155463a27e0b2b))
(b 119
(k 0x51a768fdac6d4fce53bc5ae4b231b68aa46495df2f)
(b 105
(k 0x22e531520d5130c45aa28a8ce48883a653b3b28c9d9fe958b5c963e8288b276275f)
(k 0x454ce618f2a71dc872c409955c14a1299065884cc951d638b54151d518ce0ce992d47922caf274ff05599cd65894ecd8a8bf0ff2bd32488f26093b1530c2690b052c6a29f))))
(b 102
(b 168
(k 0x55e4b1332d0b45428d8a4898222a6732d6a668f33709d9ec6760cb49596a4898a3c866dbce555e7613ab52646d13aa14545be5a8a9e61705)
(b 180
(k 0x16948c8ccd00fe4d4c8da42943232d49d22cff1e53e3299b5f13b3691651922ad1de7f95a519ca7da3e9792282b1412323264adaba223289792323779ff0b)
(k 0x835f95a638c6aaa1a6dce4b128cfb4142be53929221df25518266af0b3152b2b60a33c240fe998598a45833c8d225689dab47f050d5cf656c2e0b2d)))
(b 117
(k 0xb110986a0a96aa258877c8d118aa7c8a9065887da8c5a9467fc24ee32841b94b5244b177cd44c9de2bf2d95a0a4e81fd465598676ad451a0e96a64bf3bed6414b14467701)
(b 122
(k 0x3491689aad0657c54226919b98644d463d90e4b95f01414202a13f8b64095643906455225684060aa12049144d46b1)
(k 0x22a992bcb12fd052d50b16226b6b42d2d48e129c9067d96b4ed053952f48e2a1ca8a9430b072cf4ef3b4ae029d)))))
(b 120
(b 167
(k 0x13f33044a731589a466d9dea917e72a6a152898aa844f57e132e59a95a116af29c8545cb148d352b4ab21c831529397e589068c8a92acb120cbf9a9fe2acd)
(b 123
(b 196
k0
(b 84
k0
(b 162
(k 0x2a4cf15116338ea4c9de428c643abcb105790a472246b2ac878a9622fc235524c9164290e3a957152da9c2468d5593e92846a9c9f5f9232a4a127d627f)
(k 0x80a2a7f22d250b192aca9ea1a8e8549e65b2ac7549d194362b23))))
(b 131
(b 162
(k 0x227013ed274acad27a8fa8e7d916569df2548c2029d226268b857a9c8b77a4715)
(k 0x157406de93c4ce548d0b1592c6027790192a166e84ecd27796ca38a83cac489454a991a9c0f2a78aa469a8264ff3527515295234184e9fc795883ba029913a33a828911a4cbbd46c1))
(k 0x4549aa32c10af1fc834c916f51e52d08d538fe4181dd463f8f2c1224750514fa4aa74cc8c71))))
(b 100
(b 162
(k 0x49512fb0893394e4e8a9204ff13142ff04f6be44c4e024595e92892cbe464bc51d524889197c4d3b1c44f58a2a29f3165eabc8e2aef)
(b 180
(k 0x20e2691a741350650b045f07da26d35090a949b648a464495277b2c28626ff04dca6d33bcb557877a34c544cff86836b147fccca955d0150a9cd7)
(b 168
(k 0xc14cdf7370fb34ca99bc4cef0c55092254850abcdb829126ea1b0b)
(k 0x7da9c1a6af659828ea1a77a6a2c4fb4a52b1423b9630b829ff091134e836e5f2362982091b0512fb55cad42c60a6f3369952dd))))
(b 105
(b 167
(k 0x44c0d34d54a22b1902054abe274d508af10e428d233a9cb120d9b15)
(b 162
(k 0x459f63acad3b47ca102ae9a9f41537496560cf179d962d3152948a67d9de668ce0daaf51cef274a93348313a44a2e2b13)
(k 0x89b7419b159b9b6a72c42be2a66853ad51f2262662a527d8d322c912848985c14ef10a579a65087b5880d71769abca12c4833bcdb8aa52cb)))
(b 165
(b 95
(k 0x4552320d2d11591b05352fc9d12344a17050cd4ad478a97e82a5e9d98a113154155149c6720d5746646f5)
(k 0x112f542d13205331054495685a6620d0553b4c276894adea80a324196a33b34ef13a09f4ec66269d91296a66142a742d334a49d6298248dde4141fd62415234554f374a5a67b))
(b 180
(b 102
(k 0xfe66c8c91a167f88c99d01316deaf23255d25336468bc3413a5a95ea3c4e0207f89a767fa96a399c1fd57231e59a6288999c791fd012bd19315def5)
(b 162
(k 0x48c7f44c831bc9d2fc8b21c22d126093a41814ddeab919fe9f066a7d0134c865f9fe123afbbc13f13425127fa96918ff3ab34a6af)
(k 0x2264eabcab48c13566aad06ff2fc10733435131fdde699fe94942c1)))
(k 0x5093a6ea03051092860a869fe143056da9cef)))))))
(b 134
(b 155
(b 112
(b 111
(k 0x88a0c3d67a56c944749d4d4ee29a8ced15e4fa1251a5a7ac148981fcad9bbec9128ed676a16828af27c9d28e5f15)
(k 0x2063927d152ac9d28c9b877518ba4f9ca4ebd496885cb51117caf27e12a89060a6519cb2b3fdea06f56a04e542c9d3fe2a2bc7f27cf527602a1))
(b 117
(b 111
(k 0xee9d30c531c47b344b32ac9b082a453e419362229944c83b5874a6505456167f10b3fa6a1fce914d564393a4d913405354f92267)
(k 0xe9aba02c3274404fe299a241a041fe2a80a3a4e916e5106888ce2f9ea25c7d1dc8314c8b4f89b40525414e93faac266023093e4597e4e92e68a8491))
(b 162
(b 97
(k 0x1dd6a48a7c2565b8aa4a8397e51a0aad4842d6995598e5997f01)
(k 0x22c9f95a6696a9f3448724412f48d33153392382a4a61aac5a9a27fa769195a48a8c28c9f1e56a4698e4894261810cd62aa2241c54e94152548c8b5597e7f))
(k 0x495a285a64b509985a4ae90a8a6a9b2051148d0b345325ac542861615ebf4d6124bc834ec7d90831c83a69ca9926c7f8a84fcb52131c4fc54fb4244be169dc060a9d))))
(b 123
(b 152
(k 0x7499c8726c8b1fcb507f95a22639fe56a8c0feb59aa4229848dcb033fd21749ea82a121125ab7509184ff26d46b3)
(b 162
(b 100
(k 0x1e6ab4652539433ad4ff0ffb5a268c9e689244ad)
(k 0x809fc19d5111e2a828eaab14ca922cbf2144fab41234694231a0a749fd569294a5690e4597ec709196e2a459174149f4045316b95a229da46898f3152fcfeb3))
(b 105
k0
(b 167
(k 0x26a44ba50908b54a665195650b1c0ce9b5781269a9b59a0a2d90620d4663820d66a926ca12155948caf4444d8a8a7ce95798e4193749646ac819d374d4ed230ec2f31e6a88a64ff15)
(k 0x20289accc73ed254ed23)))))
(b 159
(b 91
(k 0x11528c559465b95af54cd0509b5a986c1)
(k 0x1a2a3304f5394ad1c50309f1fdea81a467f892994832ad82a920689a46828448c31340cad7aa162aa80cbce50c50b27654a8e61a3f0341442e5e54c4c8583faac85b0eaa3da2654c8d8299))
(b 167
(b 99
(k 0x24307344e912f99a4256b1d0503955e9b4ca4254a665fa0a5b89d204a956c54848839097e63a268289d1bc9f2bca098e7f7485fa276b395054862b0b)
(k 0x9d9795b3308999ca3a68b3154150725e89c2ce505358f1374a46518c148e167aa0604ea06c7210994e8fe92947134162aa9))
(b 111
(b 175
(k 0x3a4993748328c914849b28444ca17d83a46b4f8b24da451328532c103d946a17dadc4c96e57822553091dcb71fce989a0705)
(b 179
(b 100
(k 0x1ba8a96f194147d9ba8893ae325e0fa33bed59445028392f4e952f5)
(k 0x454e9c67b0ce7a93a449c64d95e99244a94142dd02548612a49f41d3aad0408c2c11fd324d9528295e1153d8fa451fca94153ab3))
(k 0x27c6193ec13d50507f8091a4fa424da0ab32bcb723e7a9115ba0aa3)))
(k 0xa32cc4f4b3809fd294550b136859861fd210f51fd864fa4b0122d8ec1))))))
(b 144
(b 175
(b 117
(k 0x44c265463da8467244b30694c98e559da0e29d4a465405212950d59b4ca9)
(b 102
(k 0xa33e51520650a666998e7f20637922899a6142b534e82284d344e62206a944ca157c15110991dcad4e95627529434db2ad8a7295323)
(k 0x109252266b52a4a13fa2a5892e51a2228ca92cc7725c549a66294289abe0a9d)))
(b 171
(b 162
(k 0x1f6a72bccd2a44a69a9ba3e5784c952834154ead061ab552c72324196a1169d204cd1e4b5569172bc9d2a602b3)
(k 0xc3414b30c754a0a7f345234446f18aaf26e8fa2a5995a28db688891b155e2b4a963a9c3f9b659a3e0fea9484ad6396ae3))
(b 131
(b 106
(k 0xa315ce53ccc51fc2a58e8a92745676959f70510956a7680a5655962f5)
(b 110
(k 0x253234251301fe5323264c7729565295a54a9c1dd5626e99126661036b48c7995a76c108ccce6256a42639372148931c793f9529d0993f9021e46722d238ba120b6ad4053af5)
(k 0x2742acfe82a2a0892ba8477519ea1eb0745d154ccab444a32a55a394753cc892b58ea7)))
(b 123
(k 0x45de691acc9908989a52146812d4fee32b449d124c8a6bcd2341d014ec2a4b53f8af19d174048b44a47135995af5)
(b 120
k0
(b 119
(k 0xad7a8f69d1d47f454e33444e8a31ec5730df66da2e55a2a1130745cab445152a55aa7)
(k 0xa304ec7d46608fe74b0c67415150f57da2a5487aa1d1151a9c2a55aaf0af56a32538817198215aa94bc225d23094628dadeab3)))))))
(b 155
(b 162
(b 98
(b 187
(k 0x1fc9114475234ad1e49d3fc81)
(k 0x1ff29494a5c7d0744c910623c9de61a4a4e9232f23e5893aa68b6c4529749fe8492f4dcff52d13928669d52f3ecb73bc9d3fe2b6b0334ea99558ae32922164914e9873b))
(b 102
(k 0x274ff30c244ce7fac413780dac915aa127fa8c227418095a9b98b050b5c067a5698a13a5b4ca4616a6293237d054725)
(b 100
(k 0xea61996c5274812648d245130c39ba4a4e89d89c045594240932d1)
(k 0x8996e45ab4b11bc8d19c7f34465819cfacb30d225a99a4090e468fe4eaac990689bcab5091a2d47f2ac9d4c99aaf03fc0532b3))))
(b 156
(b 122
(k 0x7d48aac9d26caf2040fac5b5a5e409fe48c9d204f6a106f5b8fe1ed363395a5590214d3e4bd1348ad4b3)
(k 0x91c1d2f15e276992d53e6295a4b986ff0ab1ed424e922468c33fc673349d234914f966b7))
(k 0x25ab53454126e4e8979fc9141d6a7ca82cb30c50a5a77a728196263a2b05)))
(b 167
(b 175
(k 0x32d1356a84a931cb3)
(k 0x91a66e340d135ac3ca46b5a84486467495e7aa06a90e366a469aa06899113a50799acc1855b919322ace34f59a81a66c7142226a156a06998f65a98e5996b4c857a4b270994d5d251a7c972dd9b15))
(b 175
(k 0x89a7d3ab52844de265098a829de48b2ca9)
(b 159
(k 0x12254c0d2f062aa5467498f233ed33)
(b 171
(k 0x7559a64102f529c6d569323fa2ac52dc9d1054553a11aa3274991fc4063eb37a840accc327c186535693e518fefb264538fe908c32753e9eb1dc6a9)
(b 179
(k 0x9f3fbd4690a384a4a8a9329d98e40a24911669b8b33b5152b49165946a094e20c8b2dc4fa8c9d06140ab49171a0a1028918480906b32b54b067b5bec2d67f4c94656c549d7aad523)
(k 0xa32ac8110547cab8390274a668a88adaca9107568fa54b0c2c46165a04897db14c7))))))))))⟩,
⟨(b 144
(b 106
(b 166
(b 163
(b 87
(b 195
(k 0x8ae84475e622ef34d682768b7bcd695862b5b17d8e84badef38aa22ff079c5535b0a528b9f32b)
(k 0x45c2b73d97a2ea7aae98c25233fc3fd468ba8e9496a7cc9c56e5e25f5b52e2e9aa4695991555054ad4b5596b10593cad3d4356a16f93a973d4d5ff15))
(k 0xff91952ad0e227c973c88aa6cad4cd0a3e4b5489ac4cd1a62952234919ea223c9fe244ff2d48d8a9fc4255a489562458a22a8b7f92f49d2b08f15115cfccd6a75))
(b 167
(k 0x3fafd17212a34d51140c978ea6192f444fe5cccd0508921879d051151a6a3589cb14f35053549cfe0f3a0aa295ada9ca7f574d60b15)
(b 179
(k 0x335327f254ad0ce4f95aa92443450a4695a48ad44d6663f89795cab44495518e6156f34cd352452b52e522c31524e94c254b82849e5f3d52e2e89)
(k 0x8960d29244f3558e627b112262e61c8c9e96a959529a98a6185ac5494cad3130c9a946398c32d4733fcf6021351ce7a7f4a5db03))))
(b 174
(b 103
(b 92
(k 0x23c753f2828bc55234c49b93e85c14629e66691280844d6b5b4c52356931434f344ccf29)
(b 72
(k 0x186e926e19c9f45e8315494599ee8598e4fa1e7ccd442cf99ba6a399d22d2c59293589842dcd4340d1379ca4207313cd1394a162c3134c5373fd038aa9305)
(k 0x2b4087291cd0542c69709849f0432d8799ec8d3d5ee748219ec732ac6f174f58b93e3ccff42cf7385435ecc945e0a89)))
(b 110
(b 87
(k 0x11522679a17292fd1d10d3ce821fef34362a2da6b554bf9abdc4a6aa2d2652d66a799ea30e3b13c7727c451d4434aa3dde68b87bd9cce2fa0a8c44de698a5ea1a6ea4a2f05)
(k 0x11d3e535454e928d050c34d4d6ff13570a0a329153e4a321705474ae791ee3c93e6c87bbfd0342ca34bceab50949d48a8b99a40d0b44e0a5c94699))
(b 180
(b 172
(k 0x1fe9fbcd0b4e5294d51752c11331abc4d2f5243cdfe85a0737)
(b 202
(k 0xcd1491793e2b7174352344d492ba24568f255e164a93244c51a2e574496a8d21697a5251827e1b5b5854944dee71)
(k 0x7ba3a8b94c395c559089a25231d4733516a5853135881d850d2bca4266f779a928b8869bd3122cab95d3994ab3552665696a48a2e669365b531097b0a635526e5293)))
(b 96
(k 0x13d15c26243948ae4f9ee6194658da50b3e4518f74c48f28e6a91ab22b9860868b48d791bc5794d542ba3a76af288a164fa6239a4c7385b6528b44d393266305)
(b 89
(k 0x24b030b53aa6673bdc949c2999264d6163dd1744c8c9ea229a9228b9862d5875b55394a0a3dd3554e1731)
(k 0x13d13ea330c7ba069ba4a85a27290eb050b589a067fa1693089949222458a50e16619ff23))))))
(b 162
(b 190
(k 0x87956918f389a034113182a1e9196689b0c50e0682a9687a26988893164725046ab5523a96679ad43167e95a26989253154b524f99187c99d6717)
(k 0x92b9ced1fcb516b310ee55a4b231012fcf9a0a0ab312524f0d44d0f445ce9198a2d5313149948cb30e6a99eb0d17))
(b 158
(b 180
(k 0x10b48c751124d034d47ba5688a5281a6a25689234993fccc4884344529224feab07bc753949ad29a885bccd14bd2744d034dc753fad426d16b4823e5298a2cfe8885542f94a169ce44af17)
(k 0x21926819ee216b514594a3d393f98626a7f3e4934e4f730c26a9c9ff22206c943527294dd6c2168f5f92943d177cacc2530f479ee89a3a9a894c0d134d5015a8859cd03618f94a62f31))
(b 178
(b 118
(k 0xea8d15c9b13d5068ab49318297e6b2529ea16b2a02829d24c5454e5294fca97c84ac2d7e7f)
(k 0x1474148d1526c8d1454d9464695c236662b96a7f881ad4ff8aa4c2b8d21c49523d2608a8f4681cc7e51ccc5ac553e7f))
(k 0x711cce9434913e48aa029aa3a999f2f71f2c345c7b8e6126f742c7f1157bbe51e8090b3e58642c8a92686bdd1340d6b29))))))
(b 118
(b 162
(b 111
(k 0x51c0ca920646a2654ab49923cb327c2ce028684fb04ad95a5e5fa26e7)
(k 0xe127cad13e4c88f27d521c2ab11e3faa48b27cd259ba4e715b7e93e146fd1a4e1164c11fcc5264255ce9f95a4428d1a4e9324f8fe05b95a5566bf))
(b 178
(b 155
(k 0x26c28d82358fe7fb450518286a8a68a0ab542415b0b2d53128d054687f254b92053703)
(b 113
(k 0x62ab4a3264a905794854dbce1414d69b)
(k 0xad106479c6e922c91344bf1c27ba9e0a93f8fc5738eca42d169ca6c1ff453e62e85885a7da22347f4fd2338d7e8282a616f9749fa8528cada5689a4e918549a5230e69b27e06202c148ca926e170d)))
(b 194
(b 176
(k 0x519bc9f23c9b10b51c644197e399ad05)
(k 0xb925289882a53098193e3fa569b2068490aa2a02b51ee819727fa3a7ca02bf07cd15294750f42a023b9365c946d104d9ad7224f6528d533e5051527f9493efd))
(b 98
(k 0x63a8268ba49b4349140cb5071d34f9638a6399468282cd7f4173c24256e93fd8efd)
(b 90
(k 0x1370d3e421ab35f8e6859f2ed4950505fd56524d9d2a88e935854ba4bf2d4b342cd1a0a4a1d3298284a6266931dc7091034d9a29196a869f27f90d8598f19)
(b 82
(k 0x11d4642d4d25f937294e47731c0ef2794a02a898a4893663bf4d1)
(k 0x2fcb54144b9465cbf4d110da88ad2d4b313a4bafe1217e3bcf420cd23b87380ca4b97e8ad6898e0fd4ca0c972448b254771379e9ce8ca8cc72fd049b)))))))
(b 126
(b 100
(b 178
(k 0xc117e4f91a408ae4d0244eb414b62a42d1a4d982256891d43c92a448fc8d3fb9c4a9027f8be60879204755a95a0ff8095b3727d134ac3fd0295aa73338898bdd1293)
(b 166
(k 0x44bde2a80d053113744cfe7fa1a4f9dc283173fcfe7b8195fe89274771d53ec7)
(b 190
(k 0x1137b898c251a8c9368f2163b9f27398e8c9fcb3)
(b 202
(k 0x39d0f4ad53464978ff4050342e630d31c3feae22691d5d2f44a02304952b48f26a70adea5a1e93af68973923454435124697c4cce2448f246a7d261e51513d8f09)
(k 0x135044a358e11538b1d3e2fa1b094047f084d55cf31)))))
(b 178
(b 98
(k 0x2167f679ee47a144c666a892e2991647a4c3049b3985abe4ff40cfe47b9c5b4859b8b4a6a81a827f24dcf15)
(k 0x7f03893a4699d16164533f87e2f91e93254235d24ea5c0ceb9be9151ccae4eb2218ab94992e8c8fe9b))
(b 166
(k 0x19d3622aad4b9bc4a96a7f31c7b92e3f845bdc225fe8ba56878a67f638e69f)
(k 0xed27c127092ce8298a1a4349338c4f22a4d9c68f1fe528b13e4d46f2e2a8a7e120ad8ac2501534f7304e3a088aab48f948fe97))))
(b 110
(b 162
(k 0x3fc4cf74743ce2681a56809f32939c8b9fa0e167a2e892749951afd0523228d27414f739d128183fa7d034a4f739d9a25681a8d0545e02b5)
(b 166
(k 0x7fbcd2727d2b03fa256a7993e2f89f4da150113291a2695a1a264a326e527f9dc4c512b9)
(k 0x10d3249b17e94a5c5b11d2d5ce2fa2e799fc2b6e198a3a09f738b6bf26d292e52e1364f99c5f324973a60a112bf008d13355a93664b9cf34a44f83cd125f09f268beb5326828e9370d2e54709)))
(b 98
(b 166
(k 0x14d33ccca3545150b55185aa8c8b25e2a9c8ee82c34828730a6518e71348ea2f510589a5699a2e272ff2c4fe1ee891d47708933a8c2a2ff8aa6a899fd7ec7)
(k 0x95b0439e5684a2e7bad4f31fc0cea3c4d2b82ba4bf))
(k 0x1fe2a718e62fcf33d48b8ea1a1038a8e67f03f514933fa6ce307f859ee48afd0d889153f49b1fc9aa2a8f2fc8b9223f9064998e47a525fd0494936418e743562478e35f9262fc938ac452eed))))))
(b 147
k0
(b 162
(b 191
(b 118
(k 0x105071aba3a9c9660736997f9180ca50d1a681a3a7ea2650e0a598918687ea7cab244a3264b380b9c20e913b96aa28f72fd7b21cb5164a956a8620aab21d3141ca92ce033d)
(b 106
(k 0x5163a82a2aab2b43dd4b949277e9298cc94a8c5c229528aa0eb5)
(k 0x4140e7477e96a55cad40652bb28c7e892c451d12541602fd73a2e1eefd21e2a105a0ecd9155c08f45b4f23254e51794a7d3d22a82a2e4f91e2757e445054a4e6518b5b9d2713431203072a56ab3)))
(b 171
(b 190
(k 0x15b094f91e519667949c335434fd2d012ec4fef29bb4a167274dd9aa5a4a4060eb5)
(k 0x13f4dd4309f56e7ea595aa1c9419b114756aa0c9c0f2af5689993a32809662333f4dccd4043360aa0a9b275aa873d))
(b 179
(b 111
(k 0x33424b4b5256d94a7c835ec97ad6bdc641d29f44a8a2c9020818bca4831c4595d89f66c9c52d1a3899a5356b56ca6d2d528aa0ead)
(k 0xeeaf21c7f22cb124c8f20c4f9228a966a58af1fa8aa7d7b574f1698b1a7d275ee2e86a24748a5ba4f15ee2e8681253e891648330da6a9))
(k 0x445092fcb5061a356abdc348493a519224c8a34951d25e66c55095abf456e7e69952bda86a5a1a24b1562d6b5ee2ef7))))
(b 156
(b 166
(b 106
(k 0xb727278a96938ce8a93e95c5d354644565615b3d89aa681c1416a9f52e2627f5149dfe958cd81ca42d60697a4e91a5691)
(k 0x224415234ad3e8195a8bb1c3b94b49d2355cabcac4e515a8a4eff1419895684a57034f9274bd5748d2b40d254057729))
(b 174
(k 0x3fd3e88ca431e6624eff09f5a9a7132870394aecf11222656b41cb9235438191254a0a4f46695293a5f297f894a671713e2af0544a0eb540cada4626af)
(k 0x1d4f646abc8551d0d1039585ac9d03495ff2920695a1a8982655f0359c44f1)))
(b 158
(b 171
(b 106
(k 0x2c50b2d5172ed2910998a4e959ce94c150d08f56a564c8cd5aa1715)
(b 111
(k 0x126c32c49b1378298699a2e16f1594a168f0cd205ce868ad2347541526bb)
(k 0x12925cbb204c32cc42c594e91a12e61ab4d2408f22c53287266848ee6191542d1e91058a5c7f1c8b94a4c3349027e97620a8f2ec7f4c8f29b)))
(b 180
(k 0x7f23cf70a95b966d324447a1a489363f96699c2c39cb35a9362dcf74151f2b1228b8a5c5d5b244894cdee9b84796b35465274ce56435332562a5338b92269a346111e3f8ea8296222922b539e16af)
(k 0x4da4e7ba665ac5c2de2ea1a6a7b94b4cd2726a8ba0b3785b4d0d039d76b59388e2c9621275dad449966d34361701)))
(k 0x16a61a4cc72cc61bc4914149b2fd0d4a4af3e4445159395e9c9c681bf4415fa8b97e9996a2ecc7818d323cb5056c4d0b5a9fac316a99a46569222971734d35415192462645c452e4a985abde309)))))),
(b 175
(b 91
(b 134
(b 159
(k 0x8a912af2ed3145c9706cae4bb52a14a711537a8c20adb9ca1a7e818e229ad04bb6882fcd4fd45e2aad)
(b 111
(k 0x4e441d427ec04d1394c10538ef3146c24d509ac149e13caf29d1a799fa1e6313f982141849bc1d51735abcd91fc4dcde6c97cc715)
(k 0x4d4db4c50146d070a0cd5a25fc54e5304346ae569b65d9ca505574d53b4be2afd)))
(b 158
(b 131
(k 0x1769c9a2868b2e11174bdc2047a84dae1164859b9cf0908f569aa5daaf15047c7533368509b66e5247b97c3c358f62c8ca509063b90a1ecbf4790f1dcbb688a525c6f1fc4c53a37a8288a3dab1b)
(k 0x3f4709ce86c542ee1a3f96a79b5507))
(b 166
(k 0x109344454d13d91648d76589472f25c2f9067ca4a9c9de58a9c15a53ce5de93868ab4af1de12135a0b44b580868ab4b5404d320e2ad9)
(b 126
(k 0x2846f22c465de70ab6839a6ac83db4cef97b6c2beb948cd3289825aa0e05984b4c54e32a291386a6a3da4aefa08b9424d3305c22730909bcd50d8cbbce72d4385b673ac2aea869bc462ad9)
(b 174
(b 117
k0
(b 131
(k 0x1dc8f2c5051378d8daa1a5e8991ebb2fc978a623cd55f8c20d6ad2842850b2f50e0a2b5b2af)
(k 0x233154dd614c60adb29d1314982a6a46a6245c553146cb9cb53cc8d8a89b9154156d3d94e46b6ce92fdde89abccb)))
(k 0x2726aa9d130c5829aa26f233548b29dde6091569a2719162cb))))))
(b 131
(b 97
(b 126
(k 0x46dc2ed1b657a0e8dc5ccb44430a8c435da6c884a3c7b6da026d)
(k 0x36a3d091dd054640a159b5662a8a1e809829ca2a889620d31b2aeafc550f42484a368ac5d1eed3f42669ca02508eee1769fa06147dc52f355130771ee5e8daa65995aa1c1612af28c99a12cb))
(b 85
(b 99
(k 0x1572f22c15c2b8a86af5045f23d111fcfd32c25f236db446a8fe479a2ed)
(k 0x8291eaf11b308b213982985135d996a50ed709dea1884c15178d9a223caf20a76aecfd32cd13488b17c8f444d132cb2ad10535576b5))
(b 73
(k 0x126bb3b4b332cd110970a3c11efb6d8ee49964499da57996266ed46509479fa689a48d28c790f67e814b6d66899096590f4250123dda2325fa3ce13b4879faa09ed0168a84c5)
(k 0x8f294a325ced2ccc53042ce2e82946a1))))
(b 111
(b 85
(k 0x779aa73aec97bf4cb344ed44c2edf684a0228661779ca4689ac153b4bd174cc0c5e682a2f433962ad7)
(k 0x14649b5c0fea36b95e4698247ccc14a7f6ba846c94629ca36b996849da6a84be62db32e0ae70d713c8b95aaf28d1132cbb23ce78a88ca0aa08ce51976d734511838d728ce77e9829d))
(b 99
(b 141
(k 0xdae750d3145c919c2379feada0e8c9113fa2ed114384a627f939404e7838bf39e2ad722a2867fafd314f52f3ecda3f9c28bacc07f3dcbd3d36946212a32154e8b9f6fd)
(k 0x15e76afd0d3a4a53cc7f4651111579ae2a9a1a7e9ce1717f9b4f345da28494ad7))
(b 119
(k 0x1cebf294030c8e3284a157653879214897eb6ccb)
(b 147
(k 0x25edb5794e529d30912f5397ed12eccb3b4082bbd5a8aa5edb2ccd91a4a557917768fe8888ab6da26099679)
(k 0xfeed6aafcfd34448cda8aa62445156ba0a1432cd1536afc8ac153d4c6123f897b4501455fadb)))))))
(b 181
(b 131
(b 85
(b 162
(k 0x4262abf385591434496aa5a6e6597677a4a8dc145095e4892692b341676b44a967799b13)
(b 114
(k 0x2766944c4916488bbc812120f35bdc24952c8938dda949a31b01851aed2ca2677a944e60a7691e8a8b2c508dab5aaa591230ad4919c2cd)
(b 126
(k 0xe14ec849b68908984c6d013bcb5)
(b 174
(k 0x1c2889bc975448704e636ad2cdc25f9b28f11b56a5e3499aa58f2629b2cb3f40dea10de891b4cd1e4ef2d5aa236e10a170914e51b513364b535829a2ae14792313782c6d133bccd2d4eeaf)
(k 0xd59c88dc15018a8b2669de4799711025dc28f4461a3f9f223688a3e2a989968095eed464fd)))))
(b 91
(b 105
(k 0x2bd113d4cb3f4d283ced4316484a224ba327e996ef3444b82bd9a7ab84bb25e1243847b55090af2492e988c671d742852e579965dc548792e9895f39769a31b)
(k 0x26209277b848984996af0a1578ee65b4452aecd508fabdc2f528c0aacd8493a88866b85ea658ba43cdb424e10249ed3a328bb1b769b28f))
(b 114
k0
(b 97
(b 105
(k 0x23cf50af9da24492d50934411eb35f834a3d012c5111ddda459a31b32c81)
(b 55
(k 0x20ed95a9ca62ccd2344c38501979ca688e57acec11ebf848bf7a8356627b155b6ab671a6e87a3d01769971b)
(k 0x7aced43276e52d4db06acedda689eb1b296449ea80ab66296b1f0d157857a25665a8599a2bf10d3c91262a365aa12ed479467e99733)))
(k 0x424b1234a525cb328c1dab3999c24248f3d4cb4ce968096aa1)))))
(b 147
(b 91
(k 0x8ab6dda9895e7a9a33b42445612718694c44795e98a231538dda7ac6c5dbbccb)
(b 79
(k 0x5450d08fa88ff1538cd13fd015c4af4c4cb236a898aa5a462f9de689962354b2c26a9121de36b326eef33cc557c243b5b69b9a29f9963f8424e69bb5566719fe77c444c4a75fa0aa58ba6899af5)
(k 0xff088cedb65789291a26689fe5d9ea89204c50578e4db8d9fe7a8b277884b6cf52bc7d1a4a52ec479aa5297657bb4d1448b12ecaf3d58a4099685)))
(b 123
(b 141
(k 0x2440c6a7678f23dc8d33234b33fc76a0a3d4fd25ca71a5fe84a6619eff22418c4757b14a72364685)
(k 0x212af3a53b196ff245131a4b50ef42857a841bd7e3c8e7115991a3f91e48848a3d114c5137684aacd4944ccf1bc7b234917ab54bb))
(b 119
(k 0x2452342aeca728457850a868da5eaf429da21e9bc6cfd3d4a707b5da7b2348b6ccb)
(b 159
(k 0x454cc53a04af42946d70919446956a5ead87c9ea5da149729daa65889b95872b42050a5c95a8ac8c44d0a8a9763d85da051356cddae91)
(b 111
(k 0x56b5cfd33c9d1ae509028507b6ba3e7283bc1cd5248d55691e25e40bd50128471b950a2bce9404e50bb2ca0e0cf1c964817a8a2b8dcad73552313)
(k 0x1151743c8db7aac24799698a226ad6c35e2a7e9ea49ab41d2fdb69c66596617ef53a51b32cfa17ed73f62a85)))))))
(b 187
(b 91
(b 159
(b 134
(k 0x12f4ccb91a2529ea5da14a73054739c21341445a2227252fc93515ea9ca0a36d353f62aad)
(k 0x14f117ab6cbf3a49732c9b84dd5ae944c7b579ea5d94e0ad9babca738db70921211b110855c82be876d56b0686c25b2d113956868abca73950a0ad5cb44a7739254dc8d29db6fd))
(b 119
(k 0x853d4479ea7e92e415114243725cfd1112ba127eb35764380fd4498dea84a36cf53b6ccb)
(b 183
(k 0x109354bf1a26db5c2132f435056d97ee10af849aacd3cc464ad5d8877a8bb3352f848a3afd3339c852b5a2d3)
(b 87
(k 0x53bd53b3543f62a9e94e9da0a88a126a89d4253536d2f414898aa97c54c11fce56bb9d6b0f56db841ec875792e10f1384852b85a28c9fad3)
(k 0x4bdb6a1aba66749aae7212cd06dd5d272caf6729aa74a661eadb66868c45c23d5a73b)))))
(b 85
(b 131
(b 119
(k 0x20b096dabc973f43fa5255a123d9fa4baecd5)
(k 0x52ca3212ada84cd164222849b4f5b58b268909344849ea68dad425293a22650bd509274d17299a892123fa7650cb31fc9732d1982882c249eaeccb344345b6fb9499b1b))
(b 119
(k 0x494477a9054a4d62f96247abc798614bc9ca12948e7053eccd6daeccb)
(b 123
(k 0x10d32c9cbf50907d248f23bcff6a912af3d4538f5285664b9fa46b6cbb)
(k 0x84afcd73447d12a29d463d60a3fb6c2531b3a4d76a80db4b44cbdb63ccfd1297a9156c8fe455f682b6dfe89a84810f26ca126d9427a8599ab3d4bc2cde70544a26e1))))
(b 131
(k 0x8952cb346d114ed190eecb44cc53f4252bf32ca644d0546c79a198a55bd48da761b8da518f2d1)
(k 0x3ecd71f67a9466c9fa53b6ce94141fef552db62129aa1a3eb546aa2a7e894afe1217e6d41411b433692aa77ab6d12e7212508889eadb44a2640b84c5))))
(b 193
(b 91
(b 159
(b 85
(k 0x3e4d34dce144c84a32bb1b6f5172d129c29cd66dbf44de128aa32889b2829aa6d8bed7)
(b 90
(k 0xaf09acddb2659a309444f50416127b15d5e68b6ce729cd5)
(k 0xd3344a53f5193d4db25c4dcbb6b9377aa1e6c89aad5a274962709a61ac754cc351f48b224359123e9623b92612af0f55a94e2f8fd689a64b996a3)))
(b 183
(k 0xe7154cd18c7f018e27355ab5c4697ee1304c538c15ecf23cbb1fcb5314cd8a8cf334c571b6c0a1b79ecbb566128c90e1767b1594e8d250a1a8f769965187b2943489d0af849ec927390ae1465a2d3)
(b 155
(k 0x7eb6dea3fa1e83a25374cce134c1fb274cd3b3b5ac455766a9a67eb1493a7e878af29cbb3451132cf58a8d783893bd4d944dfab5)
(k 0xdb1ee6634c89709fa51a8642c3d1f394b50429aa896999e0aa8f3540c6898a87f3f66e4ea0e6c982d72356b13))))
(b 131
(k 0x57ab6599a262ca54b414cb28c267293556b1303bdbcb382876a3cb340443dc237b465265c6c8d887b550141d5144513769d2659fa10d47a2257ccd1f215a33b)
(k 0xa33f4d9142424fd28c28d3b7eb5cc189ad4d536c1a5b61f4d53a456deaa5a1e59a3682b6d127f88abb4bb28c51bf4cb5ab9cc52120d31b284796d9d21e5a25d9eae1)))
(b 131
(b 183
(k 0x35425daa0886f589ca3e88e41a2215144492d543d1eed25259a0af5049709ea8f95a42b44cb)
(k 0xa2c1422a8f225da25243a3259abc77344857a96b1304551eabbb4f534a868f90259c3cfd32c22a6da3d0d39ce52bdda7e99608f349d26db65a28086936deb07))
(k 0x1f699b5cd93f468a2a749ca6a82b5fa5946cc11130726ae56bc4cc51ea5f9d257a1a2ccff49c7a94e7e96646c1db618cdb45455354d9234c14898ae711547a229894e74887b6da25d9eae1))))))⟩⟩,
⟨⟨(b 180
(b 112
(b 114
(b 91
(k 0x4dd0513982a224166e5f03faa66a5790ed508d9bc3417e228caba9aaa2a0a1b23)
(k 0x829ecaf29c7f254ab24c3dcf64ea041fd565394a4391a4e83d9245394a49a149d7b8428fea740ad44a8de328d2449563590e4188321d3a3daf417b3948e2e0d59a9ee0a28f1921cbd505237ba1aa9))
(b 178
(b 126
(k 0x3faf4a34cc814ec47d425c9032326651a7e8ba4a9dbfc910953f94253850d54b52f551525469d92337)
(k 0x892849114297048b3d5e529427f20467046a31376ad49438488fd7e378feae854a54912aca1294be8303d2f93a5490e779120be892047f598f70897ba6e9197d0f4cc87428bf21d46a7))
(b 106
(k 0x7b8ba847d224f72469127497254246f74890e7787b8de3c8d62f94d0a1427f2e42860aa90a9a2912f7274f6a724c5387bb3d6a3584eaccf739d1210b171fd420f71f4c6cf234952a522d5)
(b 194
(b 66
(k 0x1fd535721c9125c2256654942488a922497285ee830855a87f509ce0fe7b215ee4887bc14854348724502a7)
(k 0x470ce5192e52a0ca92cca114c6b05d3e906439221026325d463ca9c226a55a9424892a4197e16abf14355e0a9ba174946d4e7f))
(b 202
(k 0x1134492285a0a9d07b68a845324c6aa0a48a9ca9059cd45e9c90e2987bad4cf2cca15387ba9c1ef065990aa1688d67f)
(k 0x5292cbf17c28d42469da4892ed112e489aa41a767b8ce5185fa9c4b17c286324b946d161443e72939f67b8a991a27494d4ff51))))))
(b 106
(b 132
(b 91
(k 0x42cfe468c4469b44690e25aa495062478da5090a4492a1e695389eebf0e22647118842bdd2f2370b3188754ad44cde68da5e93a625cc898fa86cd)
(b 161
(k 0xc46d3894650b2495294852cccf2ec3f8a08f4974752a238999c4a344b341c5413dd194994243823a151ab5)
(k 0x142b32242556642b34993244c85dd05515a8d24aa92549928891f6699c286b5c59126494607149ad4952a48d264bb33c641d4996494a4e8fe6796650a2e5d9522647f08a752149345d6b0b)))
(b 102
(b 91
(k 0x335053cd574dcbf3bd0b224bb1ee669523193b23)
(k 0x28ca12a5050535091264a320c2635a99e4647f2159a750f72e5524297e679769983a94c855a9468788f2d4bf214a35087f224cf05051ea92e9eca366bcc0eb415a9466484cc64a13dcc6d1))
(b 172
(b 114
(k 0x24d6a3d2342a5123093a8599c54a7249a464ea1691)
(k 0xa1d053942c9cc645493a262755941d6874193a724dc26ec994a72bbaca2878547e8289798cd272b0aee669929fa362878d46e82898c89bce5194c455d394c52344d26168f))
(b 167
(k 0x54d0d1f29125479774113333a769fa46a6c64142e9224bbaf946a6a2f0b03fca5128c9293dd61a0844d043faa576f30892b8e2298c63a888c2c2991e1e9125c92a4ed04fed1)
(k 0x36c894ccf7112d1126bb07f448e2508d65aa320cd3aa3cbd2ed0b1397697666bcd270f)))))
(b 100
(b 178
(k 0x79906b52f4b921cc92450b2fc20cb332446488ae1d49142d7ea704de3affaa85995cb553992d1)
(b 194
(k 0x5eb8c9346505166d50ea4990e41a9c3fd068594e10f0b6aa327f07f9d56a5c9925fa161927542e0a8682261a77ad4b98c9aa8f)
(k 0x2164ba92d120a3aa467f9924ea1e08964cd55d8c926859a28f3542a56a4e98e0e38e9522b93a8c9932919d0b25d1e3fd0f4d4bf48c53c650b3f9ab51)))
(b 103
(b 82
(b 156
(k 0x91d0d4d41bfc4de0b191579cc2c91)
(k 0x10543d232ccd531c5985986761479aa07d59bfd0f216d55dcd5110859ec535d9425c97a87029a9cd55a98e4397616a63d8483544d5091199fe25a46879066aaee6a5f))
(b 114
(b 70
(k 0x7a239aa260a7b20d0d21c57119869562590e82a74a08302898ca522fcd44b3d9435050b43a22d5)
(k 0x2b2989da94a82749ec869c6832ac6f29caca728c89ab550d4be524390d2454d42d0f3a505a0a225b))
(b 90
(k 0x464976138ca74c5172749320c12d1241a5c2168cc1512a893a539064349d416824996cd505f4150f126d52758e5a99c91)
(k 0x4197c24cbe8293a6aa5c872ac2ccde2f92220c8544499334c92cc9e4b98ea7))))
(b 115
(b 82
(b 167
(k 0x4b42c55d424796a752fcbb26a4b89cafe8288a0c888afa84bb256822af0f2752ed1)
(k 0xf72ec10735a0976a8897a7557859024a51368c3c913cc3a9225d8bf286aba1f3549d3185c142ee6a4b90e4889caed4125da2e3))
(b 94
(k 0x17d0668bfc88b8c93245051190632f97f051ac5b449c6689228f)
(k 0x50427682719268f4442460a7f92a5989320c874eaec28288aac9938dfe0a187a3d112ed26488216bfa0a328f13541926bb4453a4f)))
(k 0xb68f4eaccab24ca1294bf046a5c9d5992655a23050a147b54e3082accf7278b63dc5a96d050dc4310685a0a0f746a3de66893e821eeb325e22a7))))))
(b 156
(b 182
(b 106
(k 0x935ecbc44d0d231c495123449f6cd26277a466684ed8d0b3344156aa8aba89a199c1730b77ad298a4e9fa44225d69193a7da1ed1)
(b 114
(k 0x9d68accc33bc9122ea8a7e93847c15128789fc150f247271f4fea9)
(k 0x17d529cacc3bd7a5a844aa4973556633885aa49d1d53f24d868f14b7fa0a93a1e112ab24c972a49cc2d7a584a93bd2f272a8c2d867f)))
(b 172
(k 0x13957cc51f08f98a733550477a46a0c2c91a52b8976ac8579225ed368259850d1ab5aae75244bb1125a92648aa66327)
(b 177
(k 0x5357a7f1523a91e2bd4d5040b2a9a6aec8f9384eaecaf56d3f25d4148da329)
(k 0x2ed514c5414e454a462a5234e454cc64ed505c95f3952cbd92a2e99a4e3bdaa9ac2cfb08f5055259849e265dacc21b4d93a72a94fe522ccbd28407f5da0d53172bc7543662ff))))
(b 132
(b 159
(b 182
(b 106
(k 0x3a91c93574670f73a8ce97a727d0e25a86d4c9ee1c499489ac1eec93394a3a875669668f)
(k 0x5a946b30835496a5185461649aa51ec30a34492254a829aa969cadc1230b528991f4a72cc85a72aea1e7b21686a3d52bb))
(b 178
(k 0x91a86afd745a9523396667add0b0bb2bcb509957a450f8588fc8d6f39)
(k 0x8daa57751324b7414a192285a1e9aa2e11e9147ccd86ce49c854a6a912dd3986a5e3aa3ea19f6151549328f5351b099918e22e32354891b0d5f2fcb748ce61731)))
(b 177
(b 103
(k 0x8f4cca416a5dc4c8194a728891f2bd9b271c4a11135daa2a0a2257c64889770b07f5994689902b7)
(k 0xe3939ce22b5081529664652f5a9195447f50a16c31239383894a3abcc67464b52159a8581b45ef350abc1fe461fc444fe8bacd511ed42b7))
(b 165
(k 0x4342874d5790266c64b71fc6495e575272750b465665b84ec9c9991c4454e4e64a4666aa2578286b33eb0ca719aaf2ee321332350caf8594307d4e94e52a056f31)
(b 183
(b 178
(k 0x2a6a2a3185a6aaa246cf4fea2989c7270a398aaa799d614e4cc351991a8271a875d1235ba9a86a6214f23554eb599c739)
(b 175
(k 0xaf535411fd511793fa3323051ad4fe272e74c830d45522a27f45d422bc93aa4b52849d154a35bd2331)
(b 176
(k 0x911194790e5392e57aa4a32dc2be82b3081cba2699aa24ca468c84caa4a323d2331)
(k 0x28327284b72453f15224f699496e286af2ed359c8599532714259952b7a0823e6abb08d226d23aabe33053cd31))))
(k 0x10aa127489264911117ba348110a4e9125291aa190323039cfea1859fe4cacce309d7ba1648a6e26f0b43646a1844d34a1205433ddfea9)))))
(b 126
(b 177
(b 115
(k 0x2de228ca6a8d0a0a76525181ad765b9cc8388acd251194184ec454da2aa25fa4a0a128c45194d43b092a856e9ad04bb9f9de7f03fade4a94976e3)
(k 0x286229d59972730b953c941428bacc814ee228c97e9aa4ab703fabe524091e3029fadc2868a4094e419324aaccb53be22a3))
(k 0x8d2256e939ef23232ff4fce31290a7a893b112ee46b4a9a0eea3534bb8c91971bec16e75a24992f6229b844922b72f45762257a8c998c9c6ef))
(b 120
(k 0x41442e629c976a0828d53315060a7194f2703fc2e62539c65dbec9a8a98590b82bbc798a942c759caba339467681ce52a92750b5d8518de92b8cbb1ac30b2794a925f9fca7a8894aa6830f)
(b 114
(b 177
(k 0xaaca42972979841d35054d50d38e4e5bd15190e686a22498935ba322f66a5fd74aaa52216af82aba9aa1a8c8bd2744ea3261aa4a738cb74197f39)
(b 159
(k 0xaea0ceb29d3538cbf24d05088aa4c34195eba97e9a89aaa450e369ba2e91a447308c88eea3599e5eade0b39)
(k 0x46423523055750d2cce313a5a8fe8594a2c8d2389fe669024c9667181fdfe5ba0c5b93b0538d5327059bfe8a49841c2d054e94e7185a902529ef3148d6efb)))
(b 198
(k 0x832ccb536c1bcb688b2491077a225f1bd4182886419225f87d8f6633fadc48d7e49952488fe414fb26491334919524cc3cc60eb23334912dddeaf)
(k 0x87a4e4f0a641a4e7f1314449e77b242ccb57d9de4899287a8c3a9f68da1e284fb799de3bd22af06357a0a1df0542d1b0a18290640946fb98891414531fc852a4285b6a33be22b7)))))))),
(b 118
(b 125
(b 103
(b 84
(k 0x2064111720a9640ae68f8e44f4daff1c47da0643a1a38a7414f0d788fe1fc533c64a90c8c223537d9ee809fe9fa9a778a5bdd438b853e5b5151d0d47d298188692c5f21c734864661)
(k 0x2dc732ac7124c910531ed6e48c8c3a62286a06318e648a0a8f1220b7919ec812448f9288d0534f92a3f91c8f82886a048d24526a7))
(b 91
(b 187
(k 0x909e29310d3193a5583fa0d6e3895e39d14fd0b75594e41a224793e38c9414c952edfa1eefd5b97305)
(k 0x227112825ba7e5795639a352f0bba093e5389d5b8e731206e306353a4a5b93e398e92757626f0327b13434f729d56fd))
(k 0x1232ac9f1247108d254c27e8fe5993e38d2344cfd4a5050534f9a2338c641a9cb34e98a39a0479)))
(b 155
(b 110
(k 0xe902aadd06748e64f8eaa1)
(b 166
(k 0xeaa12d48120c8d2ec415565da749518a5a8b6419767b)
(k 0x9d2842dcf1479d2123451ee4a4fa0211f055554519cf1989fc0e657a4c7f5a92a1b44f324cb184755089f4c49150d014e9c419c7f5a8c2508a139901649232d47b19d6e8d)))
(b 110
(k 0x8096abf0e7452ac88a32948ea5aa264fba41847f919ee818e25a823f55749fccb2dd1311f28a26615090283)
(b 160
(b 75
(k 0x932ac25ec5309faa53243f6467fa1e498ff30992a11f693a867b8adc86469d121ada868fa468c90f27523929c6119749fc8309162a8680a4e6ea9)
(k 0x811849138cc92dc9d1193fab65f9c61230546662a11254890698a42629f6a187da0d258caa4246a53087a3c95e5b91a4a93a7e887a94fd488125a1a0df71941491405527b))
(k 0xa1c948d414b71298cb8c515658ca5298ab282aa42753e3f4a56291a3887ec656a5b8535072d0afc7f0287a32a1c944dcb73148e9ea3e95c15527b)))))
(b 112
(b 125
(b 91
(b 187
(k 0x1150d64f8be4a84ac5576fd0d68723c3c5fa7720c535932262a88a06d11e2929063fa267e91e0531c8ba7f2347898e0aa7)
(k 0xfdbda5e98a9e54a8ea1bdc456867eae71f1528aa1a112a938cf9456e214e8d19c5c1faaf3d94f17ea247952234fd9ec0c4693a2a912318fe4789d17e2b13))
(b 103
(b 163
(k 0x13d39ac48ca3ced2cc83105238c2438ca4f91aa7)
(b 187
(k 0x4e5250dd151255393e439665b02a8c27b2354e358f23991f0508a12b25414891cc834548d2899a3c8a7234c27f)
(k 0x11f16633c5cfb11f889fe93a3a25efb22b1f49cfe14f4b828a6a9c8f3b4af21cb33c5158bb3488a8693a8e11b4782a3e166a70643091a4e99e2f03)))
(b 87
(k 0x89a545353e4a93a5b09f46a464ec14166959193a0b34a88b5151e2622a9f2aca766c5c456267e9561553e4784a94d2d18c66c14f920d4e7f)
(b 97
k0
(b 111
(k 0x3f9ee9f04553e53b34fe779157b9d51744c21d264bcf73bd4e851ee93a3ea18ea9ba268d)
(k 0x9307e96cffaf830d7d1f29e4642a56818b31dc872147b29c691e62e9527c2468fa2ea73093e498f28d12373a2e14f23124cd214e7081c8c41539fc794a8c2c5))))))
(b 110
(b 99
(k 0xa0c4cff2748f3c408aab8a9f62fde2f722225a2aad892a38ff4547b4051178c5c43de2a39f68b9fe22f477ca261e38323c44c8a3d97c535362a7f)
(b 103
(k 0x9d2ac11a8fa29fe3c4ff8a9f27f23e47d9aa38c27ca07170f13d91a399f6f7)
(k 0x16ca72e43fe7628a2e43d174bd3747cab24a547327c22b133c572528ab172429ceff53d1f0e9a4a2a4197ef13f93a22a4951d1f8b8bf45d0d3ed1944c3fcab5291a4f9694ec55ee89)))
(b 155
(b 166
(k 0x15155c14ff3c448a7a788ff2524e97a769f9e2a59ff1504fac5135a98a4484f9ee97ad4953362a671135a9fe7889d2d62a5b47d27d574564a7b)
(b 89
(k 0x3d9eeb5284531ee9d27c732acd113a6683a53f4929d6a399a22499c3390eac850a2b054ed0d445da3c94e8f)
(k 0x2927b13a3189d2450e689431512a448ab3c542489254c5151123a90a675a82fe4aa73c4e93b4b6a9291a4a5597f053e5114551e7f)))
(b 160
(b 90
(k 0x7b8ee66922af091549ee872841d33f4c4ef5796d2ee2a4196319091419de3f91a2e8989fd7e2628d4dd252fe0aa7)
(b 85
(k 0x3dc8d5e7f1250528417e7f6694287a5ea721cd107b91a5e30a865d82b6513fabc8d66c5c29d9a549dea1853aa52f56d431ce4691033c547721d5e285a22327b1237791b252fd4ef7)
(k 0x2328d3bca94548724afd1fa9ca0a7baec448289fcf75092a4eb442ea328f854c062e24b197b8226ae4ec8c5d3de0aa7)))
(b 90
(k 0x48d034ec236760a757c74fecd2844966254c1448e0a8aa32f7)
(k 0x22556f73fc9d2a4a148c24a7f6694282905495eea708c9fe9a7e8e6919a2249421531d48dfe15ea90a992a2af74e90f4550549454d0c92bdd6a7b))))))
(b 106
(b 160
(b 91
(b 166
(k 0x9bba55b47ce7494cf3bc24a7f62a3323)
(k 0x689d429d8b2347450cf78a856e1ecd46646689c45e63a4299a7ba3298892a331547d494c491b3e5e7f25e91a3e9bbbc428da5ca348ba1e339122924295c87464cf29e46a9))
(b 119
(b 82
(k 0x1ed4acd39c71264a111997a6249a9a7797e25efb9199e611424c962fd0ca3888a8f93267aa48fa32aaa6211c63514b1a49173fd0f928589427b9197e85)
(k 0xe28f264a113250bf491bbc262633f4f67797e67932a7048caf25549de334a943d23389ce93))
(b 126
(k 0x1ce99274631e41862a4493a6491a92a84b1)
(b 168
(k 0x3348927e98829ca62a2fd1559bfd050895c94210aa9254893f59b0f3bc1668566c5c539428c92625eb53a85fbfd3d4954346512f7)
(k 0x46aec891157bad4b141429d0a44b34990e21e8fe559cea18454feb33f5254c543669d450ccd749627b8f72252f3362a4c83de2a49ad41ec853fb34952c4eb19)))))
(b 125
(b 91
(k 0x54c5d1f10354a0a8991a3a4a71adfb374543a463414fe49a263891a8a9847ea2a9d12f7e9ce8fa6e819d419a7f1c4fd9281fea2cd4a4a982a7a3149317cb92548f11fc9b362b23)
(b 119
(k 0x3f9d4fd2650345cef48c7d1153f9de73a5e8b81fd1f3f4a50591a1423d2642a465887f1b54e949faa9)
(k 0xfd464ff48d0345cb914e468e20f2fd4f9433fd2747c07a7f4f91e429fecd3bc4565ea1bdceab53449d24e388c28093e688ea1de7e9b46181a647c94e4ea0a11b03274f780a464983f9953ea9)))
(b 155
(b 180
(k 0xfe48b14cd284891371fd8a6693e44aac0cd429fd8a4a894b14b3508b92cd12ff1eea190a97891174c92347ba86853f8afc9d1f114f70fd92a3eb9cbc7ba5f433aad45aa02a1a4e489769d)
(b 110
(k 0x2229f11d2fdfe55c04d1)
(b 166
(k 0x58c453d2ad75595551cd012264898b0502faae7a156752456d27cd129aae314f725)
(k 0x1050ff7c9d25060a929114951d416467134420ab587a3e7fa2688a463e4b15e5232fe3a4e5514451d404d11ed4d246489a280ca64a7f0895c93a3dd435a91e8d))))
(b 165
(b 126
(k 0x4744a64aa6a2a3fa85432e4f7)
(k 0x7cca41ed6b4d455233dc8d3fc2d687251f28aa0a22a713dd6a5583fa15432a4fd92a7c7e88acbd1d32c93414fd3888f548ff4c42159b1548c1ee9a8aa228e85ca528f21647253f4fec5))
(b 110
(k 0x11d2ac8f504f945c3fe028b9565a91e35a323393e4647513139a7dd20cd8093eff284264cf037cca4669421129927c852a4a17f91e224992a47128556132898453a286751fd134049d23d6b15)
(k 0x2d4a13fc3fcb53393e4e8b54889d68c4d17))))))
(b 103
(b 110
(b 82
(b 168
(k 0x8ec54a4a6ef1)
(k 0x222e9474f92341ca867fa467bc54474f13a48ebe6e21d2f14764605394be5153f4cf1e2e933c642871f889f67e88a38c8d116525b45738c4549c717888898441224ff40c7167a0c749f24199e9f))
(k 0x893ec4f907294f441a3a7b83999c71a0c45456528b12974962274b68091639956fd1fe539121238b9ee832c4e92ae4e06d418b66722d293a6320737ba2602f1))
(b 160
(b 102
(k 0x10e833349110226e9120d9e478f62874541519244ceb503fe86cf41ae4c92ec992b612382bec7f45cf64dd322049104392317368aa40c8d9ec5)
(k 0x831fa43932238af271847b0878a9c6c5286419c612cfd55491ba4ff19))
(k 0x20d4eb53fd2524cb12ae322528f2ed113f58a828ff2ecfd2ac4bc8f40ad4733253efb0898298a7696205b7eac4914a4f913e1fc9123c81628be93a025cc149320d4ecf)))
(b 110
(b 160
(k 0x404cd2049907ba7502d1)
(k 0x1133443de2b191a253855a347d9ce38a748320289a64bf3fc744493a6889d39892368455fe8939c8f1c4cd10273a26b53fc44112814c89f1d241a2a7f3dd6a0b6b14e9152d4993a556fd))
(k 0x16a7f4fc4cbf0fd34556629967f97e4796a2468553bec27457dfa7bad473315054f897ad54e478949fd1514e3388ad44674fbf5565fb9c7e93a509ee58862a84cd3dc675396af1))))))⟩,
⟨(b 156
(b 190
(b 175
(k 0x272af5caaf2304fd0d164c92ec11574793e4c976b313955eb6bb976a6a46207254e5572ecaf4583fd0c974e54d6eaa505)
(b 167
(b 98
(k 0x12f296999129aa068ca4e80a654314381a6611254d7cbb0b4ce50343a59fa27f330b6892ee5e8b08e9ca4e81b64b3a7e9791281a0293a627ec143595e4ba0a7e84c92a7f2a606cd)
(k 0x25c668962acce9c84c9cc692fd063a9a27f089559528f2b4459fa3fa06689661528b33505255013995abb038aec6bc792a478a9496f227e8f3454b49d12af))
(b 191
(k 0xc13cc2ed8227f573054b47a730545c1a357999e682a731348c91a7e80ac6a3a72afaee0d254a2e8703)
(b 207
(k 0x13591a4e99c250f0c9939a20fd44a2f09045b050f38cfd849a5514fc4c4f89f505512be4ab0854a8a65334b32bc754ccbba19a303)
(k 0x79d5cb224ec94495e66c4c13279c25c2a1a4e78a2e7e927048c26ae93a6664a24389122a9928b8fea989a025049f095808b25c91e992ec19b4331cfe5791e5697680aa6075b)))))
(b 172
(b 175
(k 0x2ae7f34ce419f394f8bf4d2ecaf464465179ca7aa0a5aef11a8c847dc4610c2af9c9625da9707)
(b 160
(k 0x8bce55f194d4a1a6a97a62262779397660bfc4c52784c4d0f3d54b)
(b 167
k0
(b 200
(k 0x83d2d2723d31264153398ba4e98c0cf52241e689b5887c9cad549231313f8c9418799e2bd391fd4b8ba06ef117b082c5c31798b0224ec37a823e1ee149e832b)
(k 0x89ce52752d313bd2d4bce141c679fa5d95e7aa832b)))))
(b 160
(b 179
(k 0x1514d499a5e9ea6a2448957c254949434666a8a469395242d332252757c645354b2247f4195a48bd41dead49e2eaf912225227aa9731)
(k 0xeb4b20e87a5e4bc998ca022a339425354648f4bd4b3462eef11798aa291a1a68a4e7ea8222e8b33632ff08bcf672b8a92a8a4693a9684a824957e5dc2cf5))
(b 118
(b 175
(k 0x4ca9b2552565374579329e9bb192fc9291677ab28ca128387f5f8a1a7caf535bb41)
(k 0x4fc4c0e6c14bd3e992ccaf0849c4fd3be2681a0f472fc7ea268c8a6c251340cbf7f88cc4cbf778a8bf54113f1938533331c20fd45bd6565f91e5983f4a656c4d525794d40cfd244af405333d))
(b 166
(k 0xff09f33a56679771313589a4e91a327f893c4d034951914d27626d1999fc2af3333d4749d2589a06838a6a4b1333e569110799a5656a4e80a4a202939fc913441326735abcad9e9ff17)
(k 0x11f0b3fd3d8cdc55121613f0342e3296a1f414c440d13afa16498934653d365318b821699479a3193f90d42c3999e9993e41e171710d77a0e44a5641e16912167fa7287a62839a27fa0abd4d))))))
(b 162
(b 160
(b 159
(k 0x28e2697a444954656a0e88a02bf122899524ca0ac908989a6e56b444fe4a48a0aa29328ca029c952979a317)
(k 0x13f52d074bd0f264c9122668f24ca969f9a32345ca90b72a592146b70a928d0f27464276b6917e851bf4911a5a313))
(b 155
(k 0x304ad2acb12dca32cd07444257054453e4893a0b32b5b94656a0ec9123518c35996e4eafc28e12d126e9ea0e80ad6a5a268296d2dcc728d6b24f4b928a32fc2994656ada80c942def6a5c1656fd)
(b 200
(b 166
(b 159
(k 0x25f0912b406f68195a91a268cc9541344cf)
(k 0x39a8c15b93c9532a5c0c2c52256946156911e705097956f679a8d1216b93bcc693255313093a8d9248a0224b2754bdc67aaa588abbce0a68a025f851bccad40487619035b44156e56c9d574064b2b))
(b 118
(k 0x21d5a5493280c0c4151348ce6f31015995abf)
(b 172
(k 0x24a4cc0c536569f922f30b795a96899dec91ee4ea12838b7425debf)
(b 100
(k 0x79a06b8a568697e68c74225e648932a98896497e688c91cd252fcd195841b250d2fcd177c4477a56384ad3be06a4a4e2467344d2b79844c4cef4acf741d9212b83b84f32b57e10289385033bda341)
(k 0x206c722d0d344bf05f9297e256913ccbf3bcd117eb339879aacbf3fc448e864c94b18897eac8feb7)))))
(k 0xc3818fe9f2ccb1344b71eeaabf41e689246261e689669ba77a8c4351d51a9a84a067b892aac992fd097e8993cd861de7ec9495bcd4382895a44619225196e7ea0b030a989a06f312b89b459f47))))
(b 168
(b 106
(b 172
(k 0x27a59885c5de25f1ec42e7a5dc9d2914c2652a7f9de85c0c2ad6685b74584b394a7a85894bfccf4f4f142662206997ea0e27b1740d0b4adde6b07ec267ab29ce3bc8d2a50b679feb1)
(b 108
(k 0xef489d5170cd4291a4cb3c2356e73)
(b 72
(k 0x9308bd56b6499de3f922cd42c63073778fe31a642dd2a39986bf)
(k 0x113275a4399fc63464bf0f123a0638a4cb70549fc8939932117669db3949aec1da7f3992677b449a85e0fd449ccbf3f84a5127349966dd))))
(b 116
(k 0x48adc9d2ccb12524b9fa17d8678cc41d5fa5696e7f93a619e220c9759c44186951ccf134489275667f)
(b 126
(k 0x23a932c458bf497445293c53d)
(b 121
(k 0x20ab30ab66926049cf59a5f4b90e5bc443fca92756649a4a132c73751120d565b9fc304e620cfd1ace76696e24b2b51c22c2ccd1fa7fca60a9f)
(b 91
(k 0x1295b9872b3bc94a225bc2cf309f99956c1a523c99a778c30a6162c4812e533033c4099ac4cecd2ee06739129782c6233d77a0a264d949ced13edd4bc9eac656fd)
(k 0x7ea7ced1125492acd27a1febb1ac89949e30515225c11b1199a52d9099888ff3d0bb948feed819e21527339cef4ac1cd9a9ec949eac5fa87))))))
(b 144
(b 106
(b 172
(k 0x4fd2b2cc4adc24495279a4f293fc5151e56a1f0b)
(b 166
(k 0x12944a8d1711349d12f71fd2b30cff1fe4d43dde6a324512568d733)
(k 0x1fe06c0ca45a6070d4e4ff494498858bc9315d1a549fe1330342cff3fc4448d12859269f8793dce11ef0b26428e6a89469fe0f351a249942c0cea344cd56610b79a2e934d55309)))
(b 166
(b 195
(k 0x1353ccbf274b12b417d62959563fa44d10ff3aa621ee893fd2b46622112d1324991d47120cfea31fe28d12679824e8d6489322f9623483fcd51d1ace69f)
(k 0x545291290739ec9c91a0a2e2fa628899e28d273cc918493f131a2135a0c4d3144505939224fbdc51bfc2c4a32b67a5493f03))
(b 178
(k 0x42c48e169599a07358ccdc7033047f2241ee834d5564e95a2573340d0b51a0ac90a346a16568febf07fd14934f899a4c4f8c63a903234fc85a3425606449fd46d1)
(b 172
(k 0x4c5031414a4e6f345ce7095a3e527394d4c616c9)
(k 0x7399d05493251744d394650f4a421ef394a1668bb4bf0b4ca47328ea2989fe0bf949db0342d3943e830d09d5f8e69a871922f315244b24448de59afc9f14d449269888d2247147b454709)))))
(b 174
(b 166
(b 172
(k 0x1e66b3dd03578ef3d31cbb27cff0a5bdcbb7f98e81ca426aaf7f9eee7)
(k 0xa89acd112945aaaa08c657a5b3509eadcd694c944a64a3ba82889a2bf31c27cb73b8aa798e648a065f95e15e45a249f2fd2d2dda2a30a344c4945cde488f76684d4ce914c97eb1))
(b 160
(b 126
(k 0x8b5b9666327423e82bf023e27412bd125ba5ea3)
(k 0x28d131314d21e2648a6651bcc3bd463595663952217051cd1324d1ec9044ab4f322f0b1cc914796e10577c5cf335abca098e1d4ef42c8d2ccf34796ebf))
(k 0x1872d0b157a0e999ce88c740bd6e5d91e2c5074c4e72455f35040d1aaf98992a69e6739830512227ab188a328e96e82820aff47a2273799923fcb7475a2e3)))
(b 171
(b 166
(k 0x56ea2911bc9f2bcf70b199a52aa95e3985bca52d92aeca31514f97e5db1c4f4e67699e7fb4505)
(k 0xd1029a7c8f99c74c32ec66a5a5196e9c84cc4d7711414c728238d2d2eca95162285854cb6526895e252bb4cd455a4e31dcd12bd319a857a5a5dcc4e331e0aed))
(b 159
(k 0xd10669ad51578a6ba95163906aea8a5f8af1194590297a8cbf68bc52d2c42466a92892a7d8e4b5625fa7a0813fa8caf2449f2c4f768a0afd)
(k 0x25a85cd5453dd273cc95a2f0525285a4e639a30d1a20b139bccbf34482c2dda73856d5285bcc51ad673a964e616d1788c7334a32bcbf0a6cce5627495a8cbf44b45054b5fb0f)))))))),
(b 103
(b 160
(b 168
(b 172
(k 0x4717cfeed15c6710a8caec2c5265c94297121a9a364ba623385096ccf19c58a166ea7)
(b 181
(k 0xa2a1596b12e4bb31c6725d3919aa1a26adbfc539626598e465393399ef5)
(k 0xc74650b0932c5964b94e162cb25ca787a44ff16a5099a6092e49996214f5274c13ed193fd625c83fd273911331a9d8e7f)))
(b 162
(b 119
(k 0x86348f6bb18d252c50516282b2c23f0548c83339222b7173ed2f4650f47c912da9c879568c9fa63a4a4650f45ccf215627f)
(k 0x94c4d1529cfb0b119d4e399561765b21d1f45cb1a1a445c4915d8c63fa4a32d7145d291fd261438aa2ebb29ccf3247f2e50615cbb20d1721d6319))
(b 180
(b 102
(b 91
(k 0xcf3048f33434942c52ecd7)
(k 0x629b50f42d1925c18b374b8cf052463389ba850d6290628eef55d135bd63414a145e161134ad353745c4fd2a8dc8de61e71119c8331519a196c5099e6098e163132e523305e666834b1d8a7f))
(b 82
(k 0x142c125cb91ae5ca867692e629828f3343b68a50a86858fb8c98ab10fd34a16919aea1833672ff48cc1485e6c7)
(b 92
(k 0x12979a6a63a168f17cb125c91)
(k 0x16c832c4cd31c899722ad174298e85a0abb082ae46331d1e0e36914394a2eff35c214b62327b6b92f055da2443d1e5882da0d4335d05246a1c65769d03dc4d76233294151e50886a44a14b98ec1))))
(b 177
(b 120
(k 0x4e50b60c833f46708fa289aa3cab419261fc8f49421a4de729)
(k 0x1fc609268b9223160a8ca3c414c64990662a2ea706b4790a23c2db049d29d066b8a2a3cc182aec13947bccfe6287f429328c88f24d0d1c5372846590e53a1522b1))
(k 0x18a60a6e65c450b2ec538da3fa52ff0cd3fa525dc649b91e26e91a872153a523392e4dcf35dc144998a419222a30d60a2e4d4a742cb1514c73f51175822f654954f3957521053ce4b63fac632ef)))))
(b 120
(b 166
(b 82
(k 0x1172510c735350f474139afa0cb1879df3505f559ae0ba81a7b6d3cd8135cab1c4810ab1b9fe859af1310f3352f55eda559af23219622644327cc11a4a123a9aa02ab3350715)
(b 64
(k 0x27d3987a03352c44f94f2504313a835347b5d85b5fe6b15c5061e75a469d071b4b042bf134a48147d2321bd53e26f1d27c1a443b69df5f09bbbeda7f8f6335e685d354f15)
(k 0x1ad6540e527aa0c20cce358da4498253a3a6bc54cb494b1)))
(b 184
(k 0x2730f03cecf178aa9ced32cd72067fa86799267690685ca4316ce85a067796159d4935ca779887a4cd54549f7a8878af8351d0b5241ff398aa1692a9e027f)
(k 0x1dac53cd3549409f1feda476aa5a499da27d0b759e60bb0f50cbb535ff1508a8d30f629e613e3fdb64af535ccb)))
(b 125
(b 172
(b 108
(k 0xb6629fc8a98a97)
(b 102
(k 0x4b50133a4c850677a9aaa2a025b35c90a3285a0680ae43d4f648a02c107d98dea6aa4280a2ac5)
(k 0x5b5abd460a5cd724cb922c8a9825c93e5aa3c0ff0362972799da7e83f92d193f46f27c978aa029b)))
(b 166
(k 0x60a6ca70b94d8b957d4d244cd539af154d42d8feb1)
(b 94
(k 0x14e47a4311475351827d862c3606909ae8d962d51aa49a36207115c9ae3ed0d304b93ce53150915ca3686a2f01)
(k 0x2e5294343b653033ecf5304b108aae4933ec9d4da421e7153ec73588fb079ae4c13acff15538852d493304b16ac4501))))
(b 165
(b 172
(b 70
(b 114
(k 0x11511b8a9a5014b4990fc44932b9087d5d8a79bd50d1159199a96aa6479ea26f150d4b532e8685)
(k 0x2d5aa60a7c932e4cb06696e2a6aa0210b373168a1437a9ee62204c548ccd96a9c9721e4d9ea6aa3666834a1ec5464b512662b362a8f))
(b 90
(k 0x11526cc13f9764f91c348798cd313faa2ac93ea728a589166a9771914279817662d52849d4358a97)
(b 80
(k 0xabca58a49a027a9fc8b0b6ca4fe2da7c3d5fabb0f57ea6296a8aac8a496d592153113e79bd4455e662d14fea704ec05436292697)
(k 0x53964c50bb94a7c930b1239962f8ae3793e4a4fd5d8334fe5dc554e85))))
(b 190
(b 132
(k 0x2ad2513e0dc695da4a6496a98c54214fe0fe34b151f1143411540d8a692ed1e4193e6092697)
(k 0x1cd0a49a6c13796cd523496228f10abb24af51065588f224fd5d9366084796d2e4983150a9b09bbfd568f3d4ff15))
(k 0x22a36c34a14049304861a8aa8a5baf93242a9a4053d10f62933153545a66a92a7a9c89bd6d4357d358a9aa18aa74668a8f3fc44f50853385354e4e98315404cb435352d858a14cb305352e4fefd)))
(b 175
(b 90
(b 172
(k 0x2ec55d6a5097275a362a29b2ed0f1035c96b3776c5523)
(k 0x22a911fd2143ccb06925d8a9a862916d540cff2e4f38a92692a1b290a71235c9fe7f324938a9ab1d09396a4a9a881b14ef6a85cc8cd53fc6aa1eabcde2b11))
(k 0x29c10f34bb652809fa6b91b454d782aec7f033a9e0648976b932493))
(b 119
(k 0x10d2527e8b190d3e92bd4ff40cb9)
(k 0x3fcf54043fd1981ae4912c47a9d64e92e8086ac048b4649729cd748e0a0f589bac35d3e9d404917eaec4660a106fd0837ea7cb627d013f4fe21afd1ec2da7d22c1)))))))
(b 172
(b 180
(b 94
(k 0x3342c5026a99a85304890a18da42808d644a643558a4499a50a3c23ca72849f6a82158ad53348f589822c4a1132a73354330602e7)
(b 102
(k 0xa2c9d3755d434848dd04335ceabbf4a18f6ab91e8d99a8b0b0a6646aba364796a28a863cc9f6698a898a1ad44dd0a8da27011014c99aa1a7c2fd32a1b15ce7f)
(k 0x4048b464d70ab6a9262d93e5a9124e98258a3c0f6d75a91e4988da6545076a84d74c90aa1b5465484cd09bb16528ca168f5584eb9ca1335627f)))
(b 165
(b 102
(k 0x42a0260a8aa19a65b23c3ce46609a662a5c4692146d4d4b4d755c0b2a146ef3453d8a13351e7f)
(k 0x971aa608fe7a93a4fafc4f91eb50ee42a426b92e498a1a154d305aa46d57184933051eab023cfe8cd2559090a050a979187b6989d7e982b1))
(k 0xf647cd448e36628ab94ec5545ce79bd50b069b2ca7264732153111360a5de23f88dbb4b51faab1ccbf27c2268d9fcf642a9c14f1b285827e8e258a5dcf01)))
(b 160
(b 190
(k 0xd10d189a3249bd49731c3d57e0de9d23c6b24c20d824e9266725d5715)
(b 73
(k 0x11a4bac460942659024293222b4d31557475010cf137aaac89115182919ea1a2c18aa84b6339de10129c54bf4c8e73bd8aa7)
(b 64
(b 208
(k 0x9d68c551932c93046c4deab12fc2c632868ce899fa66846ddf2355cf33f51350c26626a299c79b362aa7)
(k 0x938ca4afb4342c61a92bd54531c7d849aacb1899fe85c044351e5090e7a9a2a298e6b855d429ca8aa096473d0d131134c91273cbc5291246b354f15))
(k 0xea43962f53fcc132cbf))))
(b 166
(b 120
(k 0xab21ca12c4449827f99a369d69f049d1255abe859e715404b12da9c4757e9a855c4e0205b5fa9c809423fd9aab8a9fc8b)
(b 180
(k 0x997aa7cc1274a525c20d820ef4fa64853eccd7a9d6ab04ea149773ac47a86d1132da470d1fc778622c8daf54c8f6016d3357336be9f0ff0142dcea7)
(k 0x20cc13d60233b9c202cb4666e6ba1a495eafb3bd29)))
(b 178
(b 165
(b 82
(k 0x11920d39354d114c2adab2929c9aa5a9c9a26724a9a9ce509269c869494a14d4d519cbf23268a4e5a8f16a6689bb9ccd2d4d77f98250858a14a14a4d70ab53d364715)
(k 0x22a58916538e6608e70dca733cec29cd5559826d07360a2a5f819e2aab2d5ab29))
(k 0x1aa8da029901fe66ff3bceb4c9e7152c41067f5596a85819d4ec14dccb80962e7))
(b 190
(k 0x8ca1a60becc742c2873749dfe23c339a2499ea388d64191eb51f67a90668926388fb3fd1e79aacc7458264d3335aaab3b4ff3cd2f15)
(b 184
(k 0x3fd3b534ef3d4c7080c6cf51edce073b4d567f97f016391e9ea3e0a7639ce31cc19b9a30114323cc7539ae4c9a2ff3b416173c054e6bbd62a7f)
(k 0x1aafb0d573a17013fd191322ad516aa32759fe08f86aae76404eb304ff285cf15))))))))⟩⟩⟩,
⟨⟨⟨(b 162
(b 155
(b 131
(k 0xb248a7cc5045b550d404bf4f91d4950553ad4c90911c483494925fa9657d2752c713c94b46d273488f6285bc14a749d0114136cd641afd6a9d)
(b 141
(b 111
(k 0x12144d0d4952712b3aa267fcfc20e2682a4efd14b89a5254e4e97a8707)
(k 0x13a5956d2f365135ac14e463f8d289a4e274751e511222648f21c8ea4e8aa86893239591d49491a4a8eafc48e4e9fc85fea1))
(b 132
(b 111
(k 0x13f05305254f4ed22d0d16d82a1b0713eaca2676860c15594747f3fd173f)
(k 0x274bf23a82a028681548591cad071a4628f22a96642cfd0d5f86298c691fd92a1204c1090c165620a793167e6091b48e1a91))
(k 0x12b484406564fb24791822fc9d48501306563ca369113d7ea2680a7e90880a757e76ad43f55a069568f651bf48d3049f95b64c5))))
(b 165
(b 103
(b 132
(b 176
(k 0x4693e652e5134ed25304d9)
(k 0x36438e5288a3b5d2868c93e84a3adb4144fa7aac95e13f098282753f693652356cc138c7f8ecac4ee3a13b4357d1938e7a2bf23275432be4b0316d82a3a274c59ea3321))
(b 141
(k 0x83add1127c90c650910651c341cd6f1d0419ce5a8693e27e334516e27e5686abe9099e9ec1436656a3a5e88a864f84f94cb720d194e8418a64e8ff814a4a72ad1950e4725)
(k 0xa195e9f46492bf483105a1a3241b4d0d)))
(b 119
(k 0x69a7c8f2b4c94347f38ca3)
(b 111
(b 126
k0
(b 132
(k 0x752ccc120471027cfa11608c2a1a8cad234852bc7f0475993e2dd43839c69d)
(k 0x51bf6d23d1fd5950c86aec82a1a8ca874509d4fab28cc8457d3e1fb254ad1d4c56e297258c8b72ccd34651325ea5ab2b5a2695c1e5a13b0749686db)))
(k 0x4845159290cad0d2fd43123ad8fe8385463a8cc8c9d415072ce56a1b6c538c4a144946c6114792a96b2a8a7952992d34ecd5))))
(b 125
(b 119
k0
(b 141
(b 103
(k 0x39a4291a0c934952f0534e91f0513a869de8895e7ea0a05f298f651d1c63908ac92d05107214f646a7)
(k 0x23ddead2152956d3d2ccb905994d3a398fe2c8ea3482fce32b3c8c27e891c4cbf56cfd123939fb3d7fa8491))
(k 0x202a13842a4fd60a468ba1a309da91)))
(b 120
(b 131
(k 0x4168e32902398e2338c22495b80a32a53549092682834a7d196a9069d202909da22719404ed43506829214753ea9)
(b 126
k0
(b 103
(k 0x8cc947928c23e0a5193aa524c4993a41a46c90fa4090620d3e49a0a15a8d23a9f46469579dad5)
(k 0x9d030bbe4215b03027ce28fc15aeaca529ea3b213ca94c910512c5927c85529924e9161da45992870794f91a34abdaaa1))))
(b 185
(b 100
(b 137
(k 0x5fb8cef304810f21fa89cc5034351110d60c74ab215de419ae4ea442f6889f4911c5fa56a2e0fa9f4054aa9)
(k 0x20a4eb840e6b795a848308330aa413b133b97e3aa0a1fa9d90ad409f898fa91aa59210d54984ef48916578a2a7a7d38d5909fd8cc26093f13159609ae4e91683c856ad5))
(b 105
(k 0xe72395a84908c248aa41c53a309024292246a7eb51015fa0657902073928f65f90631bbd2210a48abd52d9)
(k 0xa63ba94c117e8da84ef101384833eaa4810a13e97e2fd3a4fad427e025f906d30d34e95e3049d1d4672bc9f5a9de2d49d27d2311d80abd52d5)))
(b 105
(b 137
(k 0x4ad7e38a4a839c6790a2a1ca327d256d8469cc7b1ad5e47922a9)
(b 132
(k 0x4148d44cc938ced1434fc69258ff30a4a46a96bf13ec509d5991692a26768c222e8b21c9f71ad42467382a2e4387fdb50141642a9)
(k 0x22c810b3274795f93e898d2a5a848d13a30a627ea265997e46ad49109f538e611a7327e0aa9)))
(k 0x399a611f055490ad9080bfd421465fcb49d5a811aad9f4e74528d52db0491c53a0fa9f0614193e5ba2ebf509724091a17f3d404e3234af17e8293a9f5a893a033d4750538d134649f11d4fabd52d5)))))))
(b 158
(b 132
(b 105
(b 103
(k 0x206e132cd911e8196a790adca5c246c44349023d90a63a1a5a9b69d)
(k 0x73ad49aa7e13a9fb14a1103949e51e15f62d6e229b17e648c21d4695a8bf2d4712169b3c91b0707927542439b640888a6c9d5aacc8fa526296a7d98ee3))
(b 110
(k 0x3c90a2a8ce90ad4c125c23cc71c4f60d6855a8fa2c9c240a74485b66396a8989091e88b6d1a71aa420d6aa39c216a888c50a3cd4b2567517ee139caa5485d3cc75304e33c81d51ebf2d4e344d3aa1)
(b 120
(k 0x13653a849d119a38e34b49b4150d478e15057d1e52742e42a9)
(b 155
(k 0x25da64d9f213ab5304a182c6cfb12726d6a539430910742e7a07b4ead66b21)
(k 0x8c9a50369a74b92849b1228d99293a426989d44606a9135484854f4db2e4d7444e35aa1a4b890b6c5461b595c4e35f469a3271ca423d1b1125204694a3464c4cb947841cb51938d293dcd552fb)))))
(b 147
(k 0x26ea25dcd426e4215b8191edb548c684a668f8e2779c650ab44d64284accd113181902508f25988f205de7198262b3c2b6a941d1796a1617ca9324f32be0a509f2c7)
(b 137
(b 103
(k 0x4851f026e6b094794e419770b0db56a168c9c608390a127b5252938e6afb)
(k 0x31c8128e0f7357d966176614845712f7797690a3616a539c73847a8b094861641a741a290a1a469aeef8590b73a526da5a91))
(b 152
k0
(b 141
(k 0x29684cd4a7545293ec34d0d53976679a284a4211390beccf9ac641fcad31d064982a5765f942fb33d6e5986b2843ed4283244d324ca765cb42a4bb96a8a4da1246dce6982755e4692679aa58f05)
(k 0x1df3531c08f60c2e13053ecb7))))))
(b 152
(b 134
(k 0x444f35999248952d51265099e8884b9427327c9b415665dc042e6061650127d426493a26b032527e823ec99acc60b013bd52c7)
(b 125
k0
(b 120
(k 0x13b0138426afb649b2529e6688779f64fa025da06a3a94d525cc91714693ea969c640bf012ed4afd)
(k 0x8db4e3f0138413d59a84853e55924e228ea8a5c859c4426d4e5fab4d323ce594b54bb3445a9a22ecd905942a5613548daa8f1f552778f2649826296a3bb4e32829fa5c942fb))))
(b 164
(b 190
(b 186
(k 0xaf01384870af5491a9f21262a022d64ee702fece791f52b5084fabd52143012bd6ab308f1c542438d26498a488c5385362451a49d6a24f0352cd95b552ad)
(k 0x2cd5e45cbce72b427e12cc8cb4fd112cd366984ad5b094650b3855e86a930513a7092254b645691e63a9215f0331d363da9c0734fa84c52d51142e12bf))
(b 186
(k 0x4da75112d4af09d2a51a1831b5a818682794ac9d0755093a4fad4e199acc27c8d1a4f3509928f9a62829d24a4fd1d52c709fab5426996a48e4e5947b09da08f2b331e02e7)
(k 0xaf2a5332cc919671f3bc2a51b4b4e14798281c2c7385fa7413f335fa849b2a5662a42a64aa0abcbb63c240a184acd7e6ca0b11)))
(b 134
(b 168
(b 147
(k 0x28642c12bc793bc40e628c98250a0a5d852c0ca38f2c106160a84d527642c72fc4d8f207d818a6795295e4285295e7d5493a5f839abd111bc594ae6ac8417e223ba630510b90afd42b3)
(b 172
(k 0x2cd3a304e70533eaccfd17d3e429765792681ad4093988fe2fcd4fd027b04f6398de2f927212ed8ea9029cc4c17399e1264fc858e304af2741ae13110536ac8566a1)
(b 137
(k 0x48491)
(b 167
(k 0x3ea7ce70c74d8ac98321243114c4af1fc9d59a840934ec865244e16a9)
(k 0x16949490b04932dc3056a7e9defb1ce9f87d2748d1e4612140e6c19097e5793a3fad28c8faa125d66639de27a613052942d52d5)))))
(k 0x8c982489b282c844d4c1509461769d284cf28e0a6cc24a920a50827e0a8cc85411f48b608d63f9b2c7))
k0))))),
(b 91
(b 123
(b 95
(k 0xd33b0e5232a5331c4227518da06a7a7691a665d087d3e768b9aa708fd998ca918b7aae654cc7113626d30d326ca63f85319c6512daa09a9716c651bcd69f)
(b 125
(k 0x316df3745c2c6a71c46b45d8b234cc0d69fc5b371307f62a46b193e34a273b38429cde3d926318eaa382d60b6d545359b89b1ad3e26b57495475dd3b07f1c98b67414bb1b)
(b 105
(k 0x77a36690398da0699a768995223b1b4ed133bd353f4d2458e33711b348f22b7394dd134653557dde5d)
(k 0x58cef46d3356c8921a44b16b9a66919a6ada26850ef83ab6919e699a267129c77a4679ade83a8e99935464ef89a4e23ced2c5198d94e5d))))
(b 119
(b 193
(k 0x236f133d2b0718793644c8c7aa0a7eb9c10932ef)
(k 0x73b2611e38c2d23ab853818a7779b4206ed479327785be06cf3bc9953aa4206ed479ce4cae4212bf1fd1e4d879c450b474ef3c54e5d8f1444b1cd547768aba3d452ec9b51e0b1b))
(b 111
(b 175
(k 0x13284c6d3939ca94d494a12b7aea53ac3050479d6ae9b8622ad72a7952ed41c2a6df13)
(k 0x4d53d29d8327c990ad9b9528393f0309bc25115052927e365ca0e24f5b4cd374d65ee707f0e4632347104a0e7795313))
(b 159
(k 0xad282af997132551b22d1d4452f4d4a323d3d0a63e9464790b4cae42131b25d0727d325192a7e95abf)
(b 155
(k 0x17536ad1f4b1063539da7e95a359624a92e14d1b25612bf10b8da4e4492abb2a23c8621363f95d124c85fa3cb12ec9b224711363591eed26616b9)
(k 0x35ab4cf1f67ab92c414e5fcdd5a38884c6d9e4c84aa9d1b26c8f33e164f91209b6795b1b0c489414a926423d7e2768f4253976c2d72e12ec89a669291a5499653912d3))))))
(b 123
(b 105
(b 73
(k 0x819a53343d273bc1a5363f48e3886293a2e77de5130993a8f643916629524ce2e77b1c22e617f98a70a6673a269d9de306ff4cd4b415274ed17385133bcd337)
(b 172
(k 0xd27522c34a14649c49f1198da969da4e83a2e4f9e44990a4593e4b8ba4aaa40c29d9ad163490a3c8525aa79109299d63647)
(b 181
(k 0x654590e278ce12aa4208c1ced6b56cd299a144284a6110756cc566d935cd6b4eece4f5375cd3b4d5de135459e28ed9e3626b073f66679)
(k 0x792a4c940c64a06ef0873c672a492e479eab49da8c849ce48f9a9a40e2d54590a4790e4983ca6c872649f2989d9c4751e49518423d2617443254d645aa46f29))))
(b 95
(b 98
(k 0x162792249b054995162129b338e2298ded50869a829b24b60f24719e0a6b0ab638d6378b62983eaa5811237ea720d621b54539491688db44a5496a9fa29c748e7f)
(b 147
(k 0x10d414f2c7b3c6941d0f44c91a24a910f78a0ec7089cbea282ace73a1ed3)
(b 119
(k 0x6d064410c729cda1fcea268cb032d43fa24358ea2190a44a0ad3)
(k 0x559fd294149fa2e5a9a614efd64c9c4eda691a527fa0a36852cd23db9cef12e9c9fa76ceccf48e6a10336dad233bc1e4d23d99e3f8da55cee3275))))
(b 85
(k 0x69225192d441636753bca9023bfd092258e82a7c3495269a2ee111b82ace70a46699de36841536552d4693f84b9526b1fd231844da262ec5)
(b 125
(k 0x13b18a4f9de790c4f3184b91b42267f46d2379a32778aa36a2e04590cd30348c6f082c0cd26b047818da7f1e4611c58aa9)
(b 155
(k 0x11b09f949c2793fcb906d33a2425275938414f23e99d3eb54ec3f8ea1fc93a7e8d955051d43d1e4250d26d44972c5)
(b 120
(k 0x174155fe3896d331b44f98a7f45c3fd1b2ea461297fa36f330899a24da8b9333ca543f87f23c6925517799162b68f22dc21fc8f1a46d40d1726d8a0d644ca426a47464fd2e8e27f45d3ea9)
(k 0x12e44aa42a5c25c96a3c98a3a91212991a36f34ec752ea3c1fe7f4a5e677a765a98a3a9a611394ba4f5227051fd1271)))))))
(b 119
(b 187
(k 0x36952a71fd2f1d49b1e4b91de2997e8521673a7ab3946978a342ce71b54e1fd2945cef3f52f5fa2429dde9d9369495625ed332512388d643c053bcc9192891c4fe1122e8db832e62e99)
(b 155
(k 0x1053fd0b0ad81a7e7f9b52712585a76b90712a9321048936973572169da3a9a8d2949564d84fe928b2ac4dcde0a2729b4fc3ad5d69324ff1b1297a9fa03fa7462828f3695a9a72f)
(b 171
(k 0x21675318fe9d13256a0a8b8a75c9e47114e5c93a829da216ef34c7f1c5326d03fd95da21c8f194ad4154e222074ca1a0693597479154a708f53a524c99516a9)
(k 0x87aa5574bd051c45ad2f4c8e2abcac1b53242bbc23d3a429164ca7a539de82c2cb5a96959725183cab4992a4852247f4a6369d8b3c250f978516572f224ad13e44c6e0ae1))))
(b 147
(b 95
(k 0x85c6c91a166d0613f91234846c0e16b907f30a123693346e165a54910597c2483ca50b48c8ebf34c839e29c9da8ba6a8c87941d95516524e4ed3d5078e956c7)
(b 103
(k 0xe253b2c8794e89a0a8f0d2899da4597282ab407f8ece62697822edb693a65213921c74f116c6f539173c4ab4a5dac7)
(b 87
(k 0x23c6d254a31568595ac74cc712142351e998e256b2439eb6858799fd0542a76b9)
(k 0xdac921614cc751d0b33c9b1c53a7790a4a852dda45a0a5f9b42cf1763a0b074ec22e2e519094a57e349922360b1b569e4b9))))
(b 131
(b 175
(k 0x2a54e4a8da94b1ca3414ab952c92ec778da94882389aa1da753552929d8e494ed44d7682a649494682952b5)
(k 0xed3c4a308f64a650505a9165e4ac9c939927791226678914e75a89d9a4ef2350509d4cc8b2712f46a4a94a0aa4c65327506f979166498e12923a327e8fd35b1cb5415329f))
(b 111
(b 179
(k 0x22985273cca90379a55251ab4448aa34a763887f54a7c26d3a3891a55d6f39e0e428479a4ef1fd530b)
(b 155
(k 0x8e7907522973275443105466f1b55d2b57d3582946ad24e3fabe2931b41d2f82a7c3f9329e9461547f53b025588f7689ec6d072da84d5e0b0b)
(k 0x4bc18546afa76ff4a49f0c2518e2b7a369da5211e7f76a0f0b20a4f99e5486259ca9274613bca35688dc4447ca4a95951d0a947a366ac161703)))
(b 103
(k 0x42cff0afa529f6383fce5e60dac94a616324695699f1345d0504fc4ced29c996399e8283b4972921f054449f8596f1b51d4a4953b40f71d5390e379db1702eae4618ba2c45c155b03)
(b 95
(b 155
(k 0x7f1b4b92fcbb3243260aab9724a8349753b4ad0336912ad0d62992a44823bf58e588e24da7c0e2ed9586aae54f2ee0615b0755d4f105930b)
(k 0x48d923ac64494da64a269dab418f3528abe38a068ca7c55d9281a2283a370b))
(k 0x2d8da3f92abf42c1fe4eb91d4bb)))))))))⟩,
⟨(b 112
(b 110
(b 99
(k 0xf6a551d0d2e24b29a299563da02e707b82a2e4151d4c44b254ab45e271f14622749465314462ef10f123f053e53da4a22a694d445d220a7b3c53d44c88a0b1f39a3a7f)
(b 103
(b 82
(k 0x5118406a7d4688a4a913678c42559e3ea9a5b0fc4a82fa547d2ac621cc872da7a8e9125d0ab3dc3d2299a4685f23c832890285)
(b 64
(k 0x3591513234176828f14982bec832821493e974ab829f286a3a1f6268cc7c2593a4283db35134a902cf)
(k 0x42c54f11851f44467073469021f956154730fd1e4e92a08e7317c7b42c14a2a3a5590611e1f20c8d2ad0af711f2f90e4a82399cab21cfa3d84517c6144d06a3)))
(b 87
(b 97
(k 0x20547231856345c22e8522902d322a1f7491c9053da3a80bdc535152488dd06028f8f61ed4182b9c2d6afaaeb7c7d4d2481ce0a1f1dc610cea36794547459def414c5cf13)
(b 101
(k 0x47e0a7b4051145c490493f9e22763f9246145e3f13)
(k 0x3fa8c34c8a226455590e11328914414fee751a86474ab44c5d7bb051f2141fc5f6690e1fc4b11766a463f97c870c26d863136782159a232bf1321c550f63e2470552cdb21d2f47d1328dce95)))
(b 123
(k 0x9f1462a8f27d1cc8f1ec851dc1fd7e73875c9d234ed172150f4dc8a1f47728c671fc851e47ba582fa3c671dc9f22275a027fb090e2ad811ec858f8a4a3f054e50d4444790e3f97e3dc54b695)
(k 0xf6850e73b91e9d45c831fc428c243a263e8492549f1fc7723f13215015294d0378f682770b6952ad3a81)))))
(b 98
(b 155
(b 86
(k 0x1ec1ee3fd262a9295648a1b410771d28c47546a68f60d35d924c123455a8c4700b338f6359fe2b59)
(k 0x60d342ee767b811aed6d14cf91be9a8fc541a6c14fe360fac591a3e224b51bd9506934c46bb17e2b0518da0a9a338fe07b80cc44054da4c1493a3648aae97aa28994680c36b277))
(b 125
(k 0x2b21bc8d1d4441f56a103053351a549ee3f8f728c7f23e2a48d91a56a6c16926722a98a825d87f434a3406b22d2a33dc915447f4563a871493e6828ca623f851c34911feb20dd173dc911fe3a77)
(k 0x156a907d2390f1d1fc774c5250675584744c5120466a1c91aca228ec54a683d860a463f9ec65234d382a1a6721ca3a4a6229a2767b21e2b493e5114c51d436b210254a8c19e9a91bdcd38cbed39)))
(b 100
k0
(b 90
(k 0x22a60a1cc5214952c4d30f143a4481048a1de28286ea90a98b8a9a0a629eaca3f9ee45d153dd3d22a9144e223048d2049111a9e95640aa60a277155053d27a5893aa088d45662959570534dceed)
(b 125
(k 0x13d22487314b11a4612043f90e910de3191a398d27b88d40a0a0f1299dd229d)
(k 0x1152a51934ca522a52a327b03bba51a2a4913dcd34384c51954a1cb13dbc45590e4a8870acc4d0e29a8d1a4c1a499d313b53ae7))))))
(b 100
(b 110
(b 184
(b 168
(k 0x533fa6287595550dc5f0ce398be88b228c89b94d434648120c6e98d74888abc55a35f5313c575624fe67aca5965321)
(b 161
(k 0x5ad1acd44ccf3053f254853aca1)
(k 0x2fa1a671fc0dd521c4575a90e528a989847f327317d214a53f430fe9f9555c50d4190e26f711ccce4f886b9dd6041ad4af2194c9c0cf418deba20e1a3ba261c7292a46733c94c4d0e19a3944cbf19)))
(b 190
(k 0x112b53ac75215211cd310a955a6225c6490896087bad2473576622d8cf0108eae8e69f0a1a42615a94a0a1b8c6e25ad5527592f50ceb2a50e2273d45c9f13129c041e4615ad0ce683)
(b 178
(k 0x4f90a398ce8081ccfe42ad45f3049928495c09bc224be3f9e63a9d642aac0fa39c9cce428ea19e33450a1ad53d39a3e50a3233d0a47d214dc214ae30a26cf549d683)
(k 0x22f21434674544870223799486628bc0419e33985060f8b6b8c6423e6144c6749ca9a2a027593e0e67f49c45693012a66305))))
(b 98
(b 190
(b 104
(k 0x3024b08c3f8da408e34906d1c496119965707d8aa3aaa99c771158e8c0d456992a32215014569287)
(k 0x18e57071316929091d1d0e2871cc670e2548325c6548cf5923906198a9115409438e91c570cc7719c7320cfeb51011c50e2035923843c050648a42398670dd21099268e254a1c9132c738e92ac1))
(b 184
(k 0xe6e7027b04a6495568ba2a0c542ac4c72a3254c4fe19b15645614c4c52ad0d31c225ce4c8e248b04a9aca1c21d5210360d34e34c5237d9de2972f50e3f19)
(k 0x33b046f11d151531120d651f641a3f191152a519a48608ee55a2b49829c680a4298d6487)))
(k 0x2a501242226c13bd698ea2e92a1cab23e011cf6a9acb051d78957190ce1494788a928f6c554a028c906c2a9a9891a718a196c8314d1918a8ca02a1a2673922872ad8329)))
(b 103
(b 160
(b 110
(b 168
(k 0x21e6f2909ebdd0e8299c8da868ba527301e9ea6ea493144d37524ba7f)
(k 0x1111f4673fc4a8b64698444e52888da878f744cfe8685aa04ff5553d43ccd2234943443a1a16e931333c9c23b75b8a222ec6d11d1d1ec0d96ccf19))
(b 114
(b 86
(k 0x21f2912920e267faf29ed0d314e50d0cea0a9ab8819ca691ac83d99cf72448547e53270c2ca67a8aa6289c044287b4dc9138d132d8e22d2913dd29043428f689d34cf19)
(k 0x2023f0489ec734fd01908b69ed3d1c44b23d9103dc3e4274b14cb4065257073614e99499d0d0832d90a239713dd293a4f63587b45a1a0f789a3c8d286e938d4d434cf19))
(k 0x8f1ecb6c50949a50547a263d83e8e99d312c47324c4705b1ecce47a524896319404908a2b151350e529884796d1d8ca0287)))
(b 172
(b 110
(k 0x4b2648933cb504b17d6a39a3403712e93153fa526785d99d3d39c043e6925d91f39a623fa3a9f)
(k 0xd2c70d27d99ec52351e3d99c911cc7f0ae32ce94350149cce489dabb0fe1217d9d2470990e923b1e925a9fe52678e63e45a9f665a5260a2a06f1547d767c847ea2ab32cbb534f963d24ce9f))
(b 178
(k 0x3398a80aec9f2325d8fe314cb464ce3983750c731b4f71fd3efb0339cd6a76962cf0678085291b43405060a67cca51d4f8e93e51d0c293a0d3d44c8ea7c5b041b8ce68aa3b013fa32b3)
(b 184
(k 0x2da93a32242cb19d3e4ca872921c7f1cccf067c9d0646a262d53e22b9980acc91)
(k 0x874fa2638a328daec3e58a558524d26721c8d4dd76418c55b48d32d2510eab1fcb5149929765ad0d3efb13d32d253a58a1d31743c6732d3ec7)))))
(k 0x19d560e319295e2509cecb264bf31c7f22a828a8a1c8b415ce63839c995596a63a2c156e721cbf4c8ce639fe529f)))),
(b 172
(b 180
(b 94
(b 114
(k 0x4a53a6934c9b17ceb3049108950d3e4e98a85916e7)
(b 96
(k 0x1728908cc12745c90a5092233d846293a42942488cf29)
(k 0x324a8a848524cb90a1654fd0fb739428ba7f6149d123897c6684b18ca139c8d2fc232a5126093a8f048d5c85205ce6b83a5c83aa4c6b234916694212b73a745e66e9330602b1)))
(b 82
(b 96
(k 0x14d42ceb17249898c2d454dd429390a9dbb46290a8588b759e72914dcc97226f4d52d3f49d47b0a52fd)
(k 0x39ec2a4a32238ceab0896ba02668ce5f8fd0fd509ce9dd5d0144d434f9da49bd52114576aae318515daf3449260eac93ad9a9097e8f29a2d849ceaeb28449cea79b24a942dda4046f3d4a1535fab1))
(b 70
(b 114
(k 0x5149d04fa151247956858c275d24c11121174d1edeafd11234a8642ca41fa6b2753e54956d7)
(k 0x334738abbf52b50d1d5242fc046512b7ea868fb35ea9f2fc1d5da5f93e24ceb2a59a474ab26461274a90a94fb5eae8f044b9d3e5c9654993a9b))
(k 0x1ae94aec4a5da8ca3c44a524d8ae0e74da2475478d68c926126373d51904fad48f295043d69a94bf5768b))))
(b 168
(b 94
(k 0x24ca92848d26c24d760899dcfe93bc49b545433124e42ce71f693a16a8cdd3a5cbf444de2a89f60f7133fd5150a8ea1a0627e453fd373ed2b16422aca64c4dcec1)
(k 0x4ea4efd01125344d56fd27ce67724d19024f377ea74ee3d89d4d9125f8f5304d34fd274653e5c95298926670f1238ce4c5da7a89eaad3f4c4ee03bc9ef3372e54739cf507717d5637a625fcf5fa7f))
(b 162
(b 98
(k 0x1523fb5c77304d35a4305769fad29299aabca4227294fd3b4deae96a4a5452504ed2e3e609d6a3d5e4efd)
(k 0x8f09d2451679a86bb3147f03f4e689305e64898a4792923cc53f8c54a51f12d3048d9eaa294a7e69a8b2733aac1d5ae3ccfd1ecfea89e247976b1))
(b 171
(k 0x27c973b5212a411c6794a62a88ee315da85867495fa13efb90a6c2d33d5452e76a8a8c9ae90ac4a6896bb543485454e9522326724582bb)
(k 0x15260cb49f514b489d49dfa4789d3f5693052e0ee949fc9790a8a9b2327eab2a8a8a6b92eb1052dfa9f2a48f44854a7d5742c9b50cc52c48f4e85499d82bb)))))
(b 162
(b 166
(b 108
(k 0x10da6aec0cd2ee9b2786a4a81a3e730a110e2a7898aac89ec551327d567f)
(b 116
(k 0x7f11d22c8e358de3ba7ca1)
(b 180
(b 98
(b 82
(k 0x2b10c8b31d1d3bd0104d2869a6b9295863a53)
(k 0x97e545264e97ca46b1574499a49e033b06b2386b5da3a558de2f8cd1bcab2ec5dadab09568eb1b2729d3429a6b2ac8e4e844d5e3a3781a4a675d34891b5768b))
(k 0x244874e8f6bb24e0534eaeccd33a022f8de45844cf4cd404feab))
(k 0x23b510fe458b0c74d71cd3e218de3bc94bb))))
(b 160
(b 108
(k 0xef0d0c143c04c509321c9e3bc6413c6f8a8ea698d6399ded1142439fe629f63a8ee9c85496e327f)
(k 0x1fc732ecab2a41c51647932548f66382d9fe9394cbb23c7f0534e27593b5d4955c541a3134056abf043aac771fe4e2aaab8c82fa1e0293))
(b 108
k0
(b 184
(k 0x2068d34cc73bca923c4f9fe439db1522639956a282862673b1d1f23c8c9a2ab9e729498ef5f9574a513404ed0a180aae639ae5fb462a7f)
(k 0xd34b4ab2ed31554a92fc225422db57495434bd214f99a1fd56548930eb38a74ff1848934ca95dc553d)))))
(b 157
(b 180
(b 82
(b 166
(k 0xc55c93e9ca3a45a6d6114c6b17c26d8a2729f79a4e13e47558c6588eac7)
(b 190
(k 0x12aff4fb44cd1ac26ae724d565f92e8f0ff10f2218ab91a46f4c5169b)
(k 0xa492e8f3fd39504d15150313659d8e819da73a8b1d1fe2c6f30cd799369340c8b9b83b5625f22d39266d15c82dc0d0b4bd2b49dcf11)))
(b 94
(k 0x73ac5354345562278a8286c5d1d3f5710abbc61a49a3a889ce44936910bb4f9565497e218ca66824a2d3729)
(b 88
(k 0xbb4e473c45411374fb4519093c34915dbf42a4d1b68a947a6227c6b4c5365586f2247b1c45b19c21536389526b16a69a4d7729)
(k 0x23227a4c7b11c5f4a4c71ac4348f2d98e58a1c18f1d21c6450d4669a9a92242aecce58bf4d1))))
(k 0xa9c9562f14b45cbf4d7514c74743f4f19c92e9698f0d12692a3a03fafc9347825247aa9cd252fd372d07325e5ab188827e4a9b2c5fb03))
(b 167
(b 180
(b 82
(b 166
(k 0x13f6d444156cd219622f823ca4c5214c74e51942d374d0155e63a91d8f57)
(b 190
(k 0xeac722c4325c9f2fc6b14c25cc94f9428ea8ad110b9ca8649a22b492e9b)
(k 0x2aee7284d713947a8243962505a29dbc4585563ccbf27e7226a9f0757394299da52e13350a5c9bd15314ecb942da20a69f6bc446b91e2173745d43405334ee721929f15749a2ea168c7519)))
(b 94
(k 0x2d3115451909d739fa225ae0812fcd489499733b4749aa2249c5c24d028893729)
(k 0x504bb10c7b464d12fc10f014a47a932c411294aecbf2ac23a6d44a6ccefd047949760da96ad29b1c53516d414653e23a9b6888ca3c22a6a8c98abb252d14e89db45268b)))
(b 168
(k 0x39b050ef10454e9529fa624da5c162d188a82298ce4997e3d98e182859cf792b6c78e94542d1d3451744d192fde27f)
(k 0x24260a52f126d2d0399fd369a92e5f87f588c168c441294f98a4a49b68a2f2d4862249dfb03)))
(b 117
(b 166
(k 0x49d3531c92896a4541555113998f014642770140e6e202538698eb109b13cd209d93922bb26c6d2c5ce5098e0c72caacb127d2925cff15)
(b 160
(k 0x127444162754994254a1afb03baacd1899e658a5e24e325d88c9dc22a4996d5648a1c27526489427f254d10755096213a591d526972a66f01)
(b 178
(k 0x12b1a212e68cb541455ce8cc0cef43426cd1284a90e73fa5e5a26c2c65e8a9527f286979bbec2c4e66893e3388aa8296b9c3462a934ba3301)
(k 0xe71dcd163a2a4da330107dc565276a828e8932261273b2457d4b48a9fe6eaacd41cf152466b414660297))))
(k 0x1770d78a06067949aebb2c4974bdfb155144d62a4d9761aebb2c47f1dc93a68177634956b17743b49af1594a8afb113589268ba2b01))))))⟩⟩,
⟨⟨(b 166
(b 168
(b 180
(k 0x1632d250ac69ea932b15f95a770f39c57dce55ac2b297a8ec9c30506c08fe21c5f525565389bd5d3b4fe3b13)
(b 155
(k 0x4ac952f4c52b13dcaab297a1a27a5ed5d272755d4de63130adcde4e89a5e95c74ab)
(k 0x17e0b31495194dd2f2ac89a3aaca62a4a4ab2a1a81956c711d81a7a27a335951d89a1a92b3c97ab28ca768e9de5ea9298a4a13b8edd5615253129298a8e9ec9626f1)))
(b 213
(b 161
(k 0x112d79ec14c743d290a5304918985d22542284ef2257b150305dea9226260c98fcf53751d421dca13049fa6e9da257b1d)
(b 189
(b 87
(k 0x20e26f1475290e24c9925fc545fc7ccf04f4ab132ad825fb9c31e1a8a89ebfd2b8e88aa1c5f55942bd)
(b 60
(k 0x38a746d1d49198667a04e70bf899868f99e58a443f886a7cde989ae5582562a6f4c47fc74ab3aaf421d824885ecdd49494d739ceaa1)
(k 0x40b1c9525241a7a8aa8491122509568e83ac151d274b14957a77)))
(k 0x8aa04c12a491565054a45e844b5d2320e2a40a52828c72f4c13fc7717c838e85d626f147d050d7298bf152c52351)))
(b 188
(k 0x40cfe5eb14d7107190c58e9224f84764f8927d7a8c9061d45357d19254c516c3fa0ed2770bd8c92a12a8335d1d03ab5f06bd93a2458e2a819232f4cf8ca8eef)
(b 193
(b 180
(k 0xa8c4d4b1514f98b6312741922a897a892c69593eaaa1a9ba320bf5157e270f119a6a2607591a7c912d4a7314bda8aaaef)
(k 0x1ae9120cef4c4b1962a684f6c683566eb194a44f64eaeaaa628f187c345e98a3b85edd6a263a4f1d))
(k 0x113a8c55190cf8e88edd5055a4ab2564e94a56771196362a94a628e839e3a5344d052638d255692ac31d571593a248ca5626f133cd6352d194ee2aef)))))
(b 184
(b 126
(b 180
(b 179
(k 0x53459d1260d44aee14306aea8aba33860d5ecb31171d8cf490a0287844942c12f4c9206ae5aa3761)
(k 0x4dd2b809fea1093c066e9fa969da2e77a628fa9a97af4b0a1f234f42f4557f9829196a59490a96ab93ab7bfd1f389df43))
(b 117
(k 0x55d135152b0ed03206898298be1d9fc5719e7ac7157509fe81a1f29097a661e12338d5dfe8d93f46d474bc5093a489135789bc4a192a8da0213a19d9523898f2cf)
(k 0x55c48eae46a8b1346d174fd0343d01048eae99514cf3157e4fd6aa6a02508bdd5d4509b0149cff5e9fc2f57f47d2350c9a226f1a983fad48931cbd9e8f2ef)))
(b 182
(k 0x26e97a4aaaa8691a62f15954551d29077514a7a6aee98a7e22681b05aa80891a875154d174dd4b77b3d1f)
(b 134
(k 0x159244bd4541c56a2a9229897e3aa465cd0c5e8ce3f98e64a7e4697e91c9c5e98ead9fe91a1e0bd7f993570895e9ab4348d0f46e2af3)
(b 190
(k 0x1cf0f3fd031134fa9a9294d4550e988ef510ffa6a7e8ac9cad8eea6a36f305355eca908ee9f91698952454c733d134c4cb07189a064eb05ab43)
(b 102
(b 214
(k 0x2849111367bcc47e0a879dec51de89a7e98898a4e9bb05cf01)
(b 238
(k 0x1018a9cf6150c454fea1a7483244ef1de93a871f11fb9a06919ce1152ed153155d21534c733cfe2071f33ddec5)
(k 0xfec150c912fcef26e5f9e27383fdecef67b1448d438aa3ef30e7cf93750e2a11ae751cff01)))
(k 0xa2a24c53cc9f131306ea44d43a2a3c4693e629e66794c3053e629e6c70e760a86a8a3e98952d50b2b9d827797598a8b01))))))
(b 190
(b 180
(b 126
(k 0xc127c21e267faac671fcab8b4c4cfe8795733cc407f19d3a89157228b25aa1e2745)
(b 86
(k 0x5a433b1397a6e759e6ab15793a326aaf2a1cc425f131ec1675d143ce8637906aba1e90a2f65)
(k 0x182533540de8fa28a2c65065727cab21e2928f5355641a36a19122af27315439885ea3cb931444eaec92d68a67)))
(b 172
(k 0x12355d0d575a454aae6092293ad3450a6a19862af274947f3b9ab31)
(b 188
(k 0x16921c7710e3aca987aae10fc4b1519b4a0c48eae879f68fa2e2a4eb8187f8cd144392287abe45d8a3f865da51743da331)
(k 0x23697c9c899534318254c642a3374661e93a468fa867fa2e53491304830a2b2582ba8fe41b44a946626f1))))
(b 172
(b 134
(k 0x7f454a908faa56a619725e8ff431533ba463185a9dcfe5391a589aa3262b2723e919aa08942d0cc93562af3)
(b 118
(k 0x5360a02ab2269198ab4a7e8091b452a412a713b860c94a66794e46952227532a60331)
(b 102
(k 0xf3491278aa9aa193750d23a48a199e853c4e7314c93ed1f2a71345089d8602a18ce488eb2a47f62cc44c6024898aa69011bd1f4c55359)
(k 0x48d8255a2a246c54568a8da625dd1580847ceac5131ab9e6808ce7f0c9739e6a198ac127cef49))))
(b 160
(b 168
(b 194
(k 0x14e8ccbd2549cff15332586a48fe33a3253c4d59)
(k 0x1134fcef186ac9de54c6d2708755c843f956ac8a4cbd134ddde0fe8354c641fe9260952c0877cbd532a47f1bed32514ea3a768c992339a2938a2b456907f41c665f15))
(b 182
(k 0x20d82aada543097c4eeb3f01c65f13babbd31077564d7ba9634d48c879ae9189da5ea9c4ed2a6c9490a76344d7a6a1e9890f44c89bbd4348d4d2baa6c865f15)
(b 180
(k 0x20d454c54319cc515c16d22418c254877aa5795258a64a9cc49223095264b5c49d56123abc4e8a6ba768da8662525575615554d16c5a626d716989d165ed1)
(b 176
(k 0x1874d14561963235653b0c32366230e46538c356583270ef2a54ec5)
(k 0x31293c4c53b1455d4d89891d5e8a97b442f72f2a4830c92453dc298930e8a90ad3278998b3124e539866b8c3548a7305063f8c31fcd708397992c4a8b69535a2314c349ca2b44d7879f725)))))
(b 208
(k 0x1453bd1961a7a639a28b9f72508d5e569439de0ef452ac2f3bcc761891d14fb4f6330d13e8c9aaa498e5888cd148953c54d7)
(k 0xa297c4f4e797a2f010a7989de639060d177a4287cc414d0dab9de8ba1e83928c74bc8d2a4ef45e0365))))))),
(b 172
(b 98
(b 76
(k 0x5dc2cdd3d4e71dcfb40cef0da77a1e948504f694c2cf33beaf091ce94a4e2567b2452541d29859e72115789a429ba528f890c0d072a4efa39f697898922774846d33ca92ee1701)
(b 88
(k 0x1575dc2cff39c4717cdd14cfb43d033bc328d62988594c6b4889614111b1cbb19c30e165334829b0d092fba4f5)
(b 70
(k 0x10f224532466e9ea849ce7d8ee9691380a06df0f5405098986d85a0677a4408c8e558862f8229dcaba5e22c245f3583acbd0b1bc71274915885e662a4ac2a7c05693a4473745f454a6b5)
(k 0xe95e4be8094cb305d9ac533d4ef489eca931c404ee358be6f92258a5c1edba63894ba4dd238c77a8c73b84556aa09bf691615a9dc122e732602f552ca67f))))
(b 175
(k 0x1bc7325c912ac22a23aadd2298ee988559925ad8602a09227f05497ce64e922156c94bc841cd1a549123d9e622d22bb)
(b 168
(k 0x770559dcdf5a976673bcc92446f0de55a2661a5e9da629084cbd566274ab40cef2a576730b5d85560a6772ad6a489be7f0772c5be98a4297)
(k 0x242732d4df1dcbb0e6911bc8b044cbd6a87a069da46455fe13248913135da43271d25d9fe3d9de4b8ee7d98e90a0658c6444ea67fa46f3))))
(b 108
(k 0xb54acff080a649f3d54d3cd194d4951b86f1252e44cfb38c6f4d5514bcdd485413cd0b39cec3792b44cff3bca942ce66d0811a50b3be267692e0734e89d858f6779641d44da3a041d5de85cbd3291)
(b 76
(b 212
(b 168
(k 0x14744d2f5c481a267d8da5da5f3b42c41a42378f5899c6c3)
(k 0x21f3554444e6aae87635c252f226f527a25f355ee2684a0648897a7d415446192321859f6e907fba4fe88a42369764b9220993facc9106d1185e1d9ec899f681a432907ac74fe369de8594d3ed1))
(b 196
(k 0x545fe30ba46f1dcbb40cc712f4dd3301054c2dfe9ba463ba02dd074a67066e98e0ec833a4c710b97b75874121e74a0627e02638a0c4e42e3)
(b 156
(k 0x2274d4c9ba90a7c226995997614d89d5d2f3bd254fb44a09fe878c348c912d54b3fe2681c9c90c044a53e9089927cbb4942ecda48c86830b)
(k 0x2270150444e02f552d3340cef3fd2324268a12858fe1cf533452f3ed1331dea77861bd52f38d133ee0325))))
(b 84
(b 118
(k 0x1433d0a69f22c404a61419ac85013d4c27d93e0a6a917c4f4c8de872165da44b31074bd1350827c04dd3a4979fcf54c9291ed3a2272942d52b5)
(b 88
(k 0x948feab13a408da1de6d1fd56c9102124298da63a053e3f92a2653a2b942d113291)
(k 0x48a267da742d4924aacc3d4bb9d8daab31c4e80dd02c9195326e92297099254a97f8514e84546ec94d4a93b4dd224555589923446aac8941c9127444cb21d4551946997829c2dba9f2a56a7f)))
(b 156
(b 88
(b 175
(k 0x8ca7cc342494a123fd052d05f559555053e54c844e9a22a65953d072a52f349414b522bb)
(k 0x14163976488be9f089899fe87a0606973d4d1f3fd772713a6484faee52779228f9f7191764e92277a76a0863d353b109a693a7b2829294cff0bb7fa4629a1e81ca53ed1))
(b 82
(k 0x1ada21d89680accc711222487aa22a289a09ad01495321ba6a0ca8784dba9f2ec198ce4fa0208f194b5290ecbb0983b2ec8927c5f9aaac4656a43952654995057d4b4fb495010ff89a03654f97653)
(k 0x8595680a1c5f1ecb3344911ac0434394e264c8ff0535365222a4997a0299252a68dafb122a6b74ce9f0949ad3e908be409865592297)))
(b 180
(b 82
(k 0x688bcb50ec5f2acdf3d4bb13b374d66f9221d85e7a817a7c976889d2acdf3458e156875d90c47d6a50859626f52d52f3751d10289913ab86597b453e4a9524397653)
(k 0x2ec8704888a030ccd62f8de6e84bdea911b4bb4752929a7c102fb9d93a4ca521b50eab09f688662f90e489be97))
(k 0x27a558489ea80a7ca11dcab2998e202345013bd0b4b4a39f6f54f952532acbb3f891068996521ea85a1c3ed02679ead14a4a69f2a4ab4592f25)))))))⟩,
⟨(b 168
(b 172
(b 160
(k 0xa9a78ea3891929d424b9933f27a8ca2ea4a267aa4ad303ba84f5899f6858b4a8eb89c47f29e4f31)
(b 155
(k 0x27b1b474671c49b4942561e23a7b19cbb8db4c25e7a4f5493d93d544cf3127e92a6e858aba24a15a49d899f6fd)
(b 165
(k 0x1378c8ce3da4ad327a8c8cea4cc40a950d8e6e2cb375bd3195a8e9d93d5651954d3193aa2fd)
(k 0x3fbf43d6262c2fd2364e8ba24b134c9397aa8a7a4ad312a6b2a7a5ec9d47545377ec2c28f314de0689ade93a1628e7542d137ea36cf))))
(b 160
(b 162
(k 0x1a67ea5e9da930f3fd1b05fcc492055ebe8924c95fa498ce53c4c13b2394e4a58c642ca872a47729d49928ef4953f19e7317)
(k 0x509dd4129d2514e9314176a928888eb13f422ea75491a498505dab14e5a627ab14e5fb0f26222ea99caca5f962ff137928a93bc913f562aaa626997719))
(b 120
(b 166
(k 0x15f32c0b6e792a1a87a3af5)
(k 0x12a44a7f5f5a41ea50c3cb6b8b4c714c421dea588fa3b94f3b0a7549ea9c94244c5cb48ee0df3f9c837b55252c545539fc29e1e2fdea14e989fc6721c3f9ea50b4cef6a9ff1d))
(b 155
(k 0x19d3d5944f4676aa4ad34449b1229fa623fc749ea1a2c557898ce8e996fd)
(k 0x7eafcff2c49314956e829ca62d50d59eaca1ed197ebec0fd89bd67a8c9268eaf43bcb6549224e9172a51d275312453d27afd7a895234a91c4914c477a6311475aacf)))))
(b 162
(b 172
(b 166
(k 0x4ac256bd3a9125d93a4a93258c9c4c8f627b275a57a67c940cd38d453e07522a9658af64e089ca5123faf4913ede757)
(b 190
(k 0xabb143ae4e87a268f85b58b570d5489f74338cc51b234f318a92abe79a4e1c6868dc8c5e98a5d9224f9aaa90bd4f98a87a8a28731514ee5d9aad3)
(b 158
(k 0x8d98c9c79a4e46b3c4c61ee7)
(k 0x48eaea19e64f9a61c6a278891c7d134ac28afb918fe54a625da7f4335448e7f4d2a31b33d242a58a3f8a614d3daa5277d91a69855e46c57382a646c549527235e2a7))))
(b 160
(k 0x9cc350f3025fa3a588cefd4a51b45d130a79290e589494a61e8ea7218cb1868899c51f494b17ea444961a2c62e94858bf5292da779a654c961ec50ea2d99e12f244a76549526318caa456319)
(b 184
(b 120
(k 0xfebf224d519c545aa4a5fa9f2a4ef21e7791f448c66a952f31fa53a4ac5)
(k 0x1cceb1d4449268ca3cabab255e5276a325315d47aa29e8cd3f519314a694917245515e5190a7a8d3529a288cc354349cf327daacf0e64997e2461e234d350daae7))
(b 188
(k 0x534e453b1d3d5242a26f2998e539f6a493d8cd34112bd378911bc753167a3da620cd8191c5b63bf4299fa3b8bd31cfd1656a9e63aa322190f6291eda0ef2355e623ec913168b29)
(k 0x113033a34cf93ca4fb02ad334d1d5f71931cf30cf3f6a29e9f663a3209f97bec24ed5469fae751424e32a88e6589fa4fb3cc509f6ab1e9b0d)))))
(b 132
(b 172
(k 0x40d0b046d235191a06989a633b9d193fd271238c8963aa869892342d52b49a6668992a4d34fbecf3)
(k 0x11b40c35d1d23d25779e70b4a4ff1298ca1611f1942e7a93bec4e58e67a360d733cda8da64a927ccd31c8f778859b433a16649526698f4d15269a4e66ca5f70d))
(b 172
(k 0xa7d0d0f2252726e98a9a7e9a6a48a9629e6fb12e87a463bab27ea4e152a73f5f65dac448d4e0a93ad4ecf81a5293a3650c8949cb134cf308d8c9366999229abb07b91a62c514391bccd354a9df745)
(b 160
(b 177
(k 0x4946306379a4f45544fd25249aec1e72949e8a272fd1fd7e0fec51c4ef2a64ac703fbce72a2a2e8c87f2a5193bc7134d8a273233f49734c2a61a69d1522b1)
(k 0x28a7f88a4a469faa74345dc6529162a2922498b18c8b13f519012257b6ac6730b75996ef))
(k 0x23253a3c5899653a2632cfb16cef63a32fd43c0e753c0d0b3fd0f9c87597efd3bd8f1d1de859fe7da1e8c919515761de7da3248d14e742d4e1d7033bd0b27cff63863d04fb10b75bbcfd43d630d)))))),
(b 180
(b 190
(b 191
(k 0x4fdad52cf551426e9ea3a97691934da96baa0e9794f52ed2189b1bb68a8f15283a5ebb0bb5a626caa228589f39cad46489a6b0b3151f57)
(k 0xb53b54b9bc0c7984253f2f06545d5d355ab365949fa5c4c9fa0eff0bba5aa293a0e2e7373a51352422d5ebb0c99b9e6899d28caaa44d4fa4a3eaf0b))
(b 155
(k 0x3feaf3f067afc4cc516a2a2b5bfd4b569224fd0362a6b3716b2f26252d4d5ae6ea0a5a83a6a12a84cdc44cd47f506af0b11e0894fd5d0b3849b2b52e4d5fa978526af0b3854552d3553ddb2b)
(b 106
(b 191
(k 0x293113d56941cfd4bd654c5350897ea9206729a3cbb76d8519047d94b576a5f45)
(k 0x232ed3852f34c2b4f3b5a6a93a9664c4cc52de9f92e1124ba327ec9c5c612075c1bcd517ea6b3759d3faba0eff1354c5494797683a9e8c9274d4524eab8a269acdeaf0b))
(b 162
(k 0x41c59d3e5693254866c9cf32b56a1fb27a5c4c1768b7e9da3f9c32b)
(b 113
(k 0x235264499c2992b3fd0b4d9fc17e16569620d6233852b40d3697)
(b 197
(k 0x8927c7f25ca9314cd0533f47fa692eff2de5db264bc2c12babafe979531342e3266a22a59fe2af1340c29bfc9b2ee1222c8f19c9b25dda93)
(k 0x44d2b4bd093840beed15cfe46447cad353854b3397693)))))))
(b 174
(b 175
(k 0xbb9be4ced177430ee519262d9165d82af3d3266e392e5434b9ae137aba34b953cd32a5432ecd733d352915393a9ea58a9a9e9b5c88d1d48b53ed65494b1925ddbd5f2249b53e8731)
(b 155
(k 0x4a445a6ea89fea3a9ebd9224fd8a70894d2c7934cc1a1c0ca5af69a92313)
(b 190
(k 0x62e7e93a8ea593f1d6870308b5a936cd8a1ab696609a71304fee72797a6e60a962628b2de81aa47530686ff)
(b 200
(k 0x93d343f64e136abc9e6e54bfcc134c22d6a5191e5492e6b8ada595e0eefd2a4244724d9a6469526b04dcef4d4bdfa549a689bdc4c5492e479ea29a955aced2e5433b9433847534d7b3f55f03)
(k 0x97a6d45430a699d3e4b95ea391713384c5)))))
(b 162
(b 191
(k 0x384306ae9f94770a8669b9d2703bcc6ae97952a49a676829b0ca32c69a15e3928c5595e5350cb1b486369a5cc9cf318d9396273d5d2f315fb3d24a9fa0eb185a60ee13cd4b316af29)
(b 179
(k 0x97a653f510fdabaa2449533d51cf12b5290773356b5eea25ed5a798a6bf52993ad41fb514f8692a48f27c9323507569a74b)
(k 0xabc949fad727474f34dd172861fa9ecfe4a67aa2a3a1a768b5bb57b3354393a2e13fb6c965303)))
(b 156
(b 190
(k 0x6351ea5cac26cc19fbfca9334d3286aba4e5a697132569896a86ac289b167fa4ea5c0d0b)
(k 0x8cc0d514bd2d45d4b0753867ea5898c9d4b89a0e69bc4a2889a07195797254d134352e49ce152d034ad1334cee52d0308d9898281cad136bcf421b51939529aa9269847a965ca1b2d83a330b))
(b 144
(k 0x29a9fb9d0b1dd2930d313f40ef4d85a7e609fb2715192952544971fcb91de9a0cf4d99c7735c1373735d870b9884dd8aa5a1693a8eb08ef3114395b165aa973f949fb03)
(b 171
(b 114
(k 0x73d249335d4528b293f4a9025d1ae7a98c6498e6479fe338b657a4e6695351)
(k 0x5a4a94c4ad0fd5ca1612ead2450b27cfd738a962d0b434ed52e529b04bcc5da1dced51ce7a2a9a7ea161378cdb5274c5431bced335453f6a2b1))
(k 0x151a5ac49b42c73a169390b4a4c14ad0d49d3625d6209f60cad0729298c2d4320e85ca51f2d)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x2020000300000400000000000000000000000000, 0x40000000000000000000000000000004d7dda010080000000000000000000000000000) ∧
ClosedState 279 (0xa4000300000010000000000000000000000000, 0x4000000000000000000000000000040453dfa010000000000000000000000000000000)) ∧
(ClosedState 279 (0x2021000300000400000000000000000000000000, 0x40000000000000000000000000000004d2dda010080000000000000000000000000000) ∧
ClosedState 279 (0x400a0004300010000000000000000000000000000, 0x4000000000000000000000000000000457dfa010000000000000000000000000000000))) ∧
((ClosedState 279 (0x400020020300080000000000000000000000000000, 0x40000000000000000000000000000924d2dda010000000000000000000000000000000) ∧
ClosedState 279 (0x10024000302000000000000000000000000000000, 0x40000000000000000000000000000024d2dda010080000000000000000000000000000)) ∧
(ClosedState 279 (0x10024000300080000000000000000000000000000, 0x40000000000000000000000000000024d2dda010000000000000000000000000000000) ∧
ClosedState 279 (0xa0004300000000000000000000000000000000, 0x4000000000000000000000000000450457dfa010000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x2024000300080000000000000000000000000000, 0x40000000000000000000000010100004d2dda010000000000000000000000000000000) ∧
ClosedState 279 (0x4000a0004300000000000000000000000000000000, 0x4000000000000000000000000000040457dfa010000000000000000000000000000000)) ∧
(ClosedState 279 (0x10020004302000000000000000000000000000000, 0x40000000000000000000000000000024d6dda010080000000000000000000000000000) ∧
ClosedState 279 (0x400020000300000000000000000000000000000000, 0x40000000000000000000000000000924d2dda012080000000000000000000000000000))) ∧
((ClosedState 279 (0xa4000300400000000000000000000000000000, 0x4000000000000000000000000000000453dfa010000010000000000000000000000000) ∧
ClosedState 279 (0x20004300000000000000000000000000000000, 0x40000000000000000000000000004924d6dda010000000000000000000000000000000)) ∧
(ClosedState 279 (0x400a0000300000010000000000000000000000000, 0x4000000000000000000000000000000457dff010000000000000000000000000000000) ∧
ClosedState 279 (0x90020000300400000000000000000000000000000, 0x40000000000000000000000000000024d2dda012080080000000000000000000000000))))) :=
⟨⟨⟨⟨(b 134
(b 160
(b 123
(b 168
(k 0x12aef2a4852645995238c9c910fe499ce8d8ea46d22549f441d264a8738b922799fa6b26679882aa67e1f6367e9ce89)
(b 156
(k 0xad48c2548979932471079da5e92a1a94a668b9e67d07f9c55a3a912a58f24293211338bbd226b)
(k 0x11a8aef3cc13291779523991249aec5487f1e475264892a486a46364e5051d5ded514e4994682824d929ca4ead1f49145cf36a8750915f92651a0a5d45c733cc2a5e6488e2999ce82a251f09)))
(b 159
(b 91
(k 0x12f6a849a6576a197e5b9f42268bd44fd4950540572415765b9aca7105749869c84e61ad5035c4d2fa8ba5725457e8f0e92b47122572d1)
(k 0x2031742c71324272a756a17231f447a17132725690b2b4c950c71478fa80aa4d1))
(k 0x44daaad404711f54b1664c9224a8fa5d9927e84cafe029cb9cd1)))
(b 155
(b 168
(k 0x819855a3cb34713f4852349d11b9ba165fa4417efd4e99a890c39597666a6a0ab36c0c66a36c925293a1e8db54894267e30c6b2fc1ad7ed526d095983fc9c415566b2c489275097ea64d1)
(k 0x81aec26e6a82a629ec241329b1e4892dc9184976fd344d5))
(b 175
(b 156
(k 0x14192ae44889ca0e914a55ae133cb3091c26ae12291a4a9aa066d27281a2e35ae5de9912211eef186a5c0d325154b1df394f50d4ed274962609cc65de8f49d0382962a9)
(k 0x51461883aee72e126cf70a981a8a4da3b090829ac7933dc25f90a59881a9d272c4ed1c4b3549122630335553435352fcc945d3313d9ca228dbbcb34cc04d1))
(b 125
(b 103
(k 0x9493647404ef29c8f3b4fd3dc77a0a14ef73bc712652b809dab11374354e3cc67414d526a30a0aad7493e2c4d511a1ab2914d0e3da9c9b1cc71809fb03)
(b 123
(k 0x1de4d94f013a41c5d21c903184d2237013a4f247ab41e4693b536749fa912063bd133849143d037492940c9145e0291889a06e92070148d0f425fa99)
(k 0x46c20ab3809e5092e4ef131829da4d858a6d1b2e60210581a267ea226d55d1b77a4699)))
(b 100
k0
(b 110
(b 126
k0
(b 156
(k 0x1fdfa99424e12247f95a448185865ca6489081a650929aa5c2132e14ed0308984a2e81aa425602429321755256bfd9b29)
(k 0x33404693ef7549f5aa9997e20699b546b4c835afd29414444f213b4c9f4ad46c7194912d566c048f)))
(k 0x44c329d221d0522daa84c0c9c9072a4718093647a1220aa940d3974b84fd04726c3b196021fe6b74843c0ce91ad114353148c71415076a91ecd)))))))
(b 132
(b 162
(b 155
(b 91
(k 0x1dd1a2ac6c27d6a9da46105ac8a68d8dc347f1318d973032244be8282a527b827ce27721e62448c617299919590e22b90f298acacd3)
(b 111
(b 163
(k 0xb380cfe0b2b49d1325e297295665693c5507)
(k 0xff1b49c452e52f08559a7e6996e56859a0b1b28f071672fcd8c419b013f95a51a5e1669d27c33adcad82dac1332983a2695a5e93d4c27b033f86cc6d0794a5e237034fd2f41e0a79))
(b 95
(b 168
(k 0x13f5ed0f5aca4c6d2909ec968294a3a98c0c3ca7a8e858cfd3127e0b2b)
(k 0x59c351540c48ce28d9660b67995a064ed054a60ead2627ca4a22b2b41d0940e5246d0d1c50334ccd8e8b6c0d3f4ad7b5460a9f))
(k 0x21c9d2148d255274ad1b10552d3a15a93c3459c0d9a79166404ad2dc83a37058685bafda61669d2dc4eca53916e568afab54355d67059599a89))))
(b 131
(b 160
(k 0x38c1c2a6266696ab73bc22699ab9de9c96e1c68680a4475)
(b 120
(k 0x38c048d06782a741c53a793cc27d3aa38ba893bc44d2a2153e4791a45aa48e8ea9caa225a0a8392745d2b1c4ef40e0299)
(k 0x13f2949c3352280a2eb5a0e8748d09101a093e5b84acad374c60a13e892545d21c8f2fc7107780a12438e22d8cea5a2699949e6b3)))
(b 123
(b 190
(k 0x63a7c54ab48f2269905690e4faa5232662688ba448e865a9ee83827d66f941c5490a67d0e37170b34c9463f8ba3491e6399e919222449f31c99051438ca3c8ba45ab55303)
(b 180
(k 0x46d3b28d053bcf70a34050e40566545e25b91b426b30d292338ae282f94dd315992f262b6a6f1b3de131713d5054956636a5a4af3)
(b 160
(k 0x2a28bc6d2f49c2de1b2341d0150c126a9569124c90948a7713)
(k 0x84c35252071d0b32a55b3d3cc22e79599224c82463697c353143c1b6271750c43a8703548799e4a945c9f08786a6543919174e51d4c54744d2340d3d50ddecf))))
(b 111
(k 0x389322530167947033c52f41d1509f2b62a235663482ce0b2b45d2967bdc2662a678e212294a647133ca94f96e0c3072cc8d244398c2458e2a9569e713)
(b 159
(k 0x45b1cb744c27d8e91a64f10426268ba22a4a7297bc6a280a8691)
(k 0x366568991311a6c8d24fcae5220ab74749f45d668689ea3424b1794a7d0163882cad176790531d1307d6391e24c8f21c8d52d5a4599f292869396e3c926388fa4590e3fa02559233d819e2a9))))))
(b 174
(b 160
(b 131
(b 108
(k 0x89a44b523422ee142c753694621cbf55c14eb6cd48a64a9)
(k 0xa1a74f33849942ca90696691a0c675384934c96e2169d117399c29924ca9239e7392441494cce62e88a46adade12b0b24626799ac44cef48a2e3a92f265137096a22757799494461715))
(b 159
(b 91
(k 0x3eae4266bf54d726683ea5eb9ad87da1a14226e95c99a349c45fa1e8ba6697a168989cc5cb522e9aaf2b0ac66e99)
(k 0x404b51c485c8c5bc4d430d282a023a9322d8da89946cd06d4c912649523e9865185fa648533ccd2262ee1))
(b 147
(b 103
(k 0x9991a3689c3491a6e859271f62682ba4a48a72666e44a2717)
(k 0x11a34a454b42c56859d5b1b2551a6599266a16388bf599e4598d62376744d2f45e2a938fa8911b348e21228d91848cbd358a96611b372548942c6d3362e99))
(b 155
(k 0x21a892b51b1a47132434992bdabea98ea8088d93a650b1358da929ba166ca2683ad42470d4d63644a165a8e291)
(k 0x4cc910e9549228da6a5b9e685c4d07091ad93254a86126a92648924626839e60adc5cd2a92cd1341cf310d5ba6256a6a898b379c5636cd)))))
(b 156
(b 175
(k 0x9948cb3093ab6264ca0659a46a92fd05125a5a269ea0aef)
(b 190
(k 0x4c9f45496e4893256a73134cd2709b5a829ab463d5b432652754c0c272b366a0608b92b1cb7272ad4055293bfc2275b1c48554854cdc9f26c8d4c4cf4c912e1)
(k 0x1134453502453eb526626265c220b3d81882cc5254cd3d77b3c4f60682a5e93912919fec7)))
(b 190
(k 0x52c73932454bf2b50152d276692252d5b69cfce110749eb6918b0c9e96272a5b34f748dff0d42c42dee919225aa362b76d0a8db6b6a5c54cf1f59b17)
(k 0x133171de7b92270a46cf51c7b9a6c7132265495651169893d062e79c2c63a3693a4659a6286b9c4fe468ba5e25ee13bd0b45ca49e693a4697a1af7a08f746d233fcef42e2315))))
(b 178
(b 160
(b 131
(k 0x292ef0998797659ad24ba3d29404b112342eb69b9e73924699a1715)
(k 0x24f1346c910714c838d45225896ea1bbcf30455fe3ca54a9264cf59a92899decd079ae51267a16348f21670d24c69234a754889c34b330d32e1))
(b 100
k0
(k 0x95b84077a651f5961c2c19d32cf0b57b9de0cf61699c315334385325f91282952859ee4a51754d054e4f31c4ef66acc44dc256616669de6784ca6689b84cf42c9ca0685ad491a268196a77b3566e9)))
(k 0x66ab4c923680ad4d3244e119a64a56699c229c951ac9f26c8d1fc712447d22c39d4f2b8abe503))))
(b 125
k0
(b 137
(b 162
(b 155
(k 0xf2b52649d1126696a4accd8a9626725692a0a2753261866c151546d6a7ca7c2ec891e56ad1112428494b381b34f74acf26193a20b1b2756aad2564e972819325a56a46af67b9a691)
(b 105
(k 0x272695496646972489de8dc4c56e0e8d91b0313f4ac791a62af750cc70fd81849606fd3a51b949de1ef0d2b6a5c5d278a8913bde2cd)
(k 0x3bd9a9134451d6a549292d51b2159a819deb30ca668d281a36a391a77b1c48a2e2d454a76bda44b3214d189a96086c4cba97a44d177bc4237156684658f2b153273c49145da64a60699)))
(b 156
(b 123
(b 105
(k 0xff3c491445291039296a78891bfd0344d3b8abf444d338aa468b863d6d43245234ce0709)
(k 0x13f354653348c42522548ce3d8ea8c9327fbc42653e3c996339124cc998cb1c0ff8a9f4511e5174cd6e5a9124c8ea252ff45d034cd3eb3))
(k 0x91ab49f1134288c9d4ad4c9a244899a470926444dfa68a2226ead215074cc8956d2f84932f148bbc0f691899fe41d3281899c4c7527d66266911128393a272692349154c4c2462a83c0d5ab5))
(b 160
(b 174
(b 131
(k 0x44c7548d432a40da8f44d525aa6677adc4e912d1089a3d9a44a664ca444cef68b922a19525a9df0b)
(k 0x4cc55d5a9992285c4c9952c5a8d14d50b24d152c4a4c4cbf4349948a0aef1122528d44d6a9fa16e7054d6cef918d27396a4ca6622ea92d48924626cd))
(b 180
(k 0xb1a451752c611e4894cc9907fc650b689da7e952b507ead64e1a3274ec9144a4685a66e710776a324483dc1c793bc9542da248952d309fa54997e96248891a4e4ca268c922fd5391ecd)
(k 0x232c7444b10a344d6a20ead0b15c9471948b4531)))
(b 180
(b 111
(k 0x1229a9670302459a9ac0e6e9dac6a5a5699ab44166a3fa4e49d22e7103828fe8b9a61fc9d99826a6d07489530b)
(k 0xba47c5cb340c84932558d23c93a112b94cd22e711e548a2c2ce74ccb72a4992253a48b4c4d4912ae069388d91ead2462ecd))
(k 0xc79cc2ccd2e4ad2448597668a6659ad442e0aa290b9aa6434cf7639033dcb34cc9ca2e9ea6aa2a3ad385885c751b415310ada464e829ee8dcd5cf09)))))
(b 160
(b 95
(b 162
(k 0x5fa2f094445264688a6e94c4d1541501)
(k 0x22688a0a61a52bb06b87a0221ebb9ca9689847c2d134bc958abb420a7724e72093619849d22e2997e06b5b499b4914780691b9b476935884de2e82aecd709))
(b 103
(k 0x2266d06d43d1ea38653d626b78d50545c272bb4554576a969ea0b0b21244a021ad8e47835a2c535d90948c7b1159a85)
(b 123
(k 0x4bc69071214d21c884d2cf2950adc25de9990a8a9ea3ca441c5764298e8c847a1612226857a9ce89)
(k 0x34c2d433bd170e289097a162e898c25fa8e73ab638842c4c6f414bf44901254d113b5897e89d5e169d11e0dabf3b5128ca0a8b8ed4bd0548d0ac5))))
(b 162
(b 155
(k 0x4cc450930d29335034048099b1d41c41d1266c542d69995a869da0f05)
(k 0x89404a91524293a44d2b45cef48cab4ca771508aa3d528b8e2468a3c14f9405154e91527b1d30d1948d3919a83aae80ca532c7))
(b 180
(k 0x2171d6399a4a9131739d3324429932a2a1e3292a448e242936599a21a5174a58e9d19a36883a174f2565221e994cd678ba768f)
(k 0x2652912a212c32c5014c90a5da726889ac24d14a53d4351f0b11e5d90f4e4b180849df2c324505849a2e707380a8a949f26181b6769d264c30f9aea728f8e8a2a75172360ac7)))))))),
(b 168
(b 172
(b 180
(b 102
(k 0x1494dd613f4162e795a768d850b04b13166e9744c6f49c4fd61a4ae2bca42a89fe93c74207374fec257a8e62cc45857f5463a285527da8e07fb0ad4b1428a150d9345)
(k 0x3f4675249f15cd52bcb10e726ca1609125248546ca16a926112bf39cc92acb12e4be97))
(b 166
(k 0x4dc5a51950a4a256a154d312064efb544cf40c17e9258a2654d6392a62a8a064f4af51d5927a9aa62b28a7accde4f0b26285a567dad24fd2b4d5311316094e9b9635747626e7)
(b 194
(b 78
(k 0x59898fa50bc4a9a869da56fb43d030ff908a9c0e4a95860d256989b9ca3a9ea4a6eb78aacdd6193a870b)
(k 0x6730ca1242509365c85ea4cb92f90a972bca999eb7a4e429e289853e076154d4344e1607f60d84c525d0b5bdcea7))
(b 117
(k 0x14e89b3c44d4224e9752537514eef125638a86257534dd436997afb08eddd213b8accdcff445255a52b44d4e29277314912c4484ee588fa53da48926d2ee7)
(k 0x2fa84b10779e83aac42a4bea13247778a0626ea143cff40dcf3f0fb42d27538ee5597a3e885a9d62d3)))))
(b 182
(b 160
(k 0x4cdf650ae4ff44cd313f4ccd34f4a94c54290927532748904565f7353a1e69897b4d3aa384552269cbd470ba69a27534c5831b27aac92e29cc19284ba9cc14ed59476ea49a6251d515247ecee2b37)
(b 180
(k 0x868bc5472aa72249d2acaf)
(b 165
(k 0x2e58269d9531286292d350d6397a8a988a2b4d3133c9f99869d15319bc4454e569ea1e99972564b154c286b2419565ed966efd)
(k 0x267113f53745d474748e9fa5ca22589524e888a3b0346d13609aacf))))
(b 167
(b 180
(k 0x28b114ed65049cde429887f4d4933553db4aa286a5c670516d2aacdd2b4ce2298a7650d31555515163aa70934b9e21555b5263f94f37514578898e18f21514a2a863ad1)
(b 194
(k 0x1cf3547439cc388a3a8585ec450b68a668194f37099a4da293ad26198253a06bf049b0ca7788a7859ab13)
(k 0xa2a42f10285f75b88a162863a9b544588fb3c4c329d0b5098e81aa4869e22d3139a9ce27a99a8545434b909ba5e4264b9e2229d37179566ef3315990b9e3ac1)))
(b 177
(b 166
(k 0xc15a55931d152ac31d82c096211378a3a98b04ee2f9fc638831fe7a99a228ea62cb2aa9898e8e84752aa12e4c78aa1aa7)
(b 214
(k 0x2d5268730cb118e73b040db3356d3d0e64bb9cfb4bd8213160b9d2685b4450ab69f9529888ea849934d2f244a960962a7)
(b 178
(k 0x30c4c50e4b8ff6924c5f354958c10855868b155e51d3ed0b9ba66234c12a50b34c7f4769223662a705ac5526409a61f699b050b02b97d4eb4927155084de8aa7145a4a6e29c234bb0460cc5ced1)
(k 0x4f461a4a0fe53c94cba4a76f14c4304aba49266590e61873cc4ab456d28b87da1673cc4cb68cd46087f5390e6889bc2d13294e754d2756e931d))))
(b 132
(b 178
(k 0x38a4cc92c4c52846716aacad29898aa7)
(k 0x115262608c11ce63aac6f28483b496287060b1d0ba49dc3f956548e744d1b60a5c0e73f94cee8aab2242e74b8a94548d49c9d539155e5270a73ca4f5919c77093b05ce0b69717caf8ad266f1d))
(b 122
(k 0x42c5267a92a1642e62f11a673a268ba166396335131789ce93ab677a171d18639c973c6d2a496245c6326c8d286c1538244c973b05a3112d2888e74450b9aaba81aaa98a4a0efb2b1e3afd)
(b 102
(k 0x9d11ba3aa6f121a097b4db59549e2aacbf428626ad8a4c6c6d165ce99c744ce067d9a689830a84b50de3aa45cf11)
(b 166
(k 0x3bc9444e1a10e831bc2f31c9b8ada51d44439eaaa4ab29aa7a22b2740d13b48999cf1d4f4ee7f)
(b 178
(k 0x106aa9864309541ab2438a6570b4a0d2e7f19c932267da3625c6102bda6ca6d0fec97386d3ecc94cd454551d49a5ed1)
(k 0xb28af695549309dda64298a8a92aaa49a92f113161b1233a92ac92e1a673c6d153fcd43b819dce8a9fc97a490eac92646d136a5533cd9549da31d))))))))))
(b 180
(b 102
(b 166
(b 159
(k 0x435234644bea2b4a32a4840eda5ba6cdd11)
(k 0x55d6f091979433720c81037d364e8c98b0d10b37a3a62b9c508285e7555366e107697398e4cca142cc5b0a327f18a5c95e868c52e46f2d8bf3152e63850afcc1314b939e3a95))
(b 178
(b 161
(k 0x46c2e6c6a29fe95a168da848105cc8542549028d912778c13acc958c85224815368b2305ddfe8fad4c2608c14886aad50343)
(b 119
(k 0x2861e82d14eb5bc15d4275cdcff24697a76a190f26c652566e999fee7)
(k 0x20641b04b52147516a7d98282c9cc93bceb073bfd232e6862f2b0d5d6f605999b84de46f1355333be930b16a789de7d850cdd2f474eb60992588205aeb5305fed1)))
(b 172
(b 203
(k 0x1694dcff3cc42a16b931431285799226498b4528a45ac298b9c0eb195a92254a42d7)
(k 0x465614843fec2b4844de633dbc7f8caf34512a3fb5c5c83fc847da174925d69508f36b87f73d5c35c973c63273ac31b))
(b 160
(b 182
(k 0x12f10d5c9428353433ada57a66a196c5ca1a9710b4bc815a9725492ed7)
(b 206
(k 0x73d5c1cf273eeae929576bc8d453041d74591ad70f)
(k 0x28aff345795b56943d4d4352510d489fea18eb3fd6943e268d8449df3743d131577fad3450efc4c343bd5e4bb5e47510c55a61a44d577f9af31)))
(k 0x91bbcd328503244c511985bcc85bfc2af4948d0f85a06738c4aaf5d594b2aaf315ad5553493aae89d457116a99992338ea93982305a262d85ff1d)))))
(b 132
(b 134
(k 0x4d49e948ceab1fcb12bc1c512414fb265567f90b3bd52c924442cde4f8ce818814845490b43445fe13f215449b79951778feb5)
(b 94
(k 0x1d4592c4a133c0e33742911508be86b143cd2620a7996e36779578684fc156973827d56a198afb3ac913fe52c1)
(k 0x62c145b1568eb1c64abc7d93e62a1cf308f2d9e65788da1d4327caf7da0615e85829ff194446288f27d0b7583050e4fd0c531fc4693e38a92ab7d83393e62a1caf0879b8a94f8f743445ff29)))
(b 172
(b 96
(k 0x8fa1c742d55e7999c42c65690fe37bf46090a73a361fd7297)
(b 90
(b 134
(k 0x4847f2743ce523f93a48d5d1b07f50d7e0717d8eb4346c7f2a56a678c91d4970554b95230d5d7a89)
(k 0x39e8aeb43cb92a42f6c2629575963a43c16a892f5275739c225d654d14cf290ff4c68655c64608852acbd44a1e6297297))
(k 0x7f32a5c90b5d45)))
(b 182
(b 166
(k 0x3fa0d2935c25d364e9ae8798299cbd4d)
(b 160
(k 0x7f16c2e6363f9428350caf35c87a4a8da6299a6a9da7e44e86a3a928f53485a5250a36d1)
(k 0x8da865e9425ca1aa2a9afb1a2ff3acf32bc225f67f825d42c13acf33fcd74d9453cca193a97a1efb11344bfd1e192ff3ed0f315a329)))
(b 157
(b 126
(k 0x4444340d4d46c8508eca5452ac83639ce08d60a6ee710c8588d5409f7fb9e2297a3aa691d63a367f1fe2aeff22622879de93)
(b 166
(k 0x314af27c4f8de4d858c352e1ce9f2c4952a5372d4b941957692d2178c50bd06578be58ac21d52727cc55a42fa4a38a0d8e7f)
(k 0x7f0ae29ac725c43f224ba3cff4954487086a5de24f95ea6a223fa06a4da49306720c9baa9fe43862a6d273fcc727ed24983ce1e7f40d0b11179a4d1f29)))
(b 167
(b 82
(b 222
(k 0x97abcd46492e4da47290c527d2e68a8b1153494a6a6293efd)
(k 0x584d718e26d455d4c75364264ac2298408ea2bd0c973149347ca429a9bccbf4b0aae78a6a23ab5949aea2a621431d39c9723a64b5e22d1))
(b 92
(k 0x6b9bc5719c59652aba3d1125c5f0974c63a30a1664a8ab4ae20675a8e2609546d2549d948714740e36530ad4ab25c50b045090244b2622d1)
(k 0x2249b1bc2f19caf0894f906d714335ca18ea52309924bb446b841a1d1307ecd58268a529f2bc4a5a24da9ad721820d134331420d4d9398afd344af69)))
(b 177
(b 92
(k 0x6779a3d6935cef14c5f25c5a9e660a6a77a3ad1)
(k 0x68cbcfb594e74d51d42d0318eaabf43465e88a3a73812e8f78da4f394a6a2aec7554a17eb044ba4a979693449d889ae4bc852a4f34750b40e5226cb493ac735dfa7f))
(b 166
(k 0x2aee7135aba4ab0937694a5511362ae9b939e6aa93ea8862a6c871fcab2ae4a956298de284c53fa0ed337)
(k 0x3eed3354bd4d090b45f678868a85e697c441434ba6d217d9e264a5e79ca51d0f12ba92136a4bed0d4ba3a49a060894b9524d8a6fb435039483ed4277c44f140da323)))))))))
(b 132
(b 172
(b 165
(k 0x4c8e244952c921654ad46733c39d629893669952c51198d9ce4fab246ce750cf319cc54b952c1)
(k 0x2d50b40ccf49d1b30521090a5eae94a626596a3144852240d0e066b8048a7ed2c19aa5ca719d0b2d4d78db9cff))
(b 178
(k 0x47d03314c124667a668198a2bcd743d1b85982ef3fc2475d5a65215c24d1ec12c4b52be3207149a6ac1314854b840ad4b13154e3bd031c521325aefb)
(k 0x3bc752581ca51b23225cab304671de6a85853564ab2a434d8297949aefb15167a168da3211ba8d6531465690b4a1eb298d5e6a0d7accd4a742cb10c98f9f6a8c669aef)))
(b 186
(b 172
(b 165
(k 0xa198b310935cc8c13f433bb045c8ea939e6608c3564532d47f34cb2143232a58aa71e65c97a609032a4855652762a6c3b8429532334d4e4f8fe0abb14ff234b9aeb1)
(k 0x54d8269a46f112555d8a85b9c14e4dd0d4d73c0cd7))
(b 160
(b 177
(k 0x2646594f232d4710d153962ef34c2d51e930d18d91b60ea649873c6e3a4b838933530d1bec749329c4192249a5eae2b6d33ed2324e5ec10a1658fe8c962429124998663888cdd1354d234bd4ea9)
(k 0xa2a9d594a56946cd13bd4b4348690d1831b50c8dc9458d35317d9271944c48d3754a62b48fe8c9a2ff))
(k 0x25c20cc5609a668becf327a26b377da3ea29e70f4752310f60a3aff232609f688a52879ce12960a7ca73150b465ff0d)))
(b 126
(b 160
(k 0x4dd42aec448d8ef192ea8599675a22ef514468fe4e98a5a8b5778cb2c52530da608d99c6d131124ca26c7244a4aa6928e64b8aed86529ab9c1864a1da32ab9615752e39836d5d1b1fc998ea85830f)
(k 0x24673acb0f33d294ccff4d53d5750b3ac51526ef46c24d8265a3248c9743d2f216d221ec19a9fea6a7afb))
(b 120
(b 166
(k 0x10d3acfb12581a9c9d24a81ad2cb1fcff1518e88308355c7f609433535ed30f)
(k 0x197253ec29d2fa4942b09ae44ea2baa4e29c3058b6934ca930cd792879aa465a855d49c5a64a89b06530f3fc24cff9b878b04934c61e91a3675861b05de818315df5143d6935d4f0d))
(b 108
(k 0x2322b2a74349787bc49ba1a9abf4d740c1fb0fc0ada4ba064dc1414f514d61e8c96907f548ae43c64d7091a14a97da1e739d669a9e2221e771f6549a6a735e0b45)
(k 0x232c38fa8e99bbce73ec93a66779e68782a58a42c8d0f43460a1a8194269c65277d9ff1126e73a1e8da3e0ea85324c5304d312379aa5f7050c16495218aa90912bb05271fe1e222a8c35def1))))))))⟩,
⟨(b 155
(b 91
(b 96
(b 178
(k 0x993e4cb34442512b927d352c4454ae9aa4ac509f2987a5c91ab5)
(k 0x18ad11058aa1a62a7261b7d35172589f20f6b59a98a61bb4d711262a165a85ca1a5ad6d490935c996df4fe3a619f24960a10cb5354b92266b09))
(b 89
(k 0x7730cad42c652c49d344b90653550b1893e27e31455f21a30749d3f5a47ba3683c24a6b5)
(b 82
(k 0xcb9897e44a75234fcd111b7a9a29a923415bec54ac8993e92a2242c313dc9f8a84fcd60eb5)
(b 75
(k 0x62c3d113dcf942c5ed124ca17091325a8c52d53e0b549c351285c1c92a162e909174893d9f21accb314d22d4c34f9af31089849968598a3493e256b941d1342d6b15)
(k 0x3150b0a6b508f5f96a809be8943c11b84b7cd1449722121895c7b3e414d469f5a92b15)))))
(b 111
(b 180
(b 163
(k 0x2266a62bb50142d054341a55a62a4e85c249f08994a0264a22226a4ca535428f2d1)
(b 172
(k 0x29c4dd5a53a16df4053927cb31358da2655e1709)
(k 0x85ce66a4fa826888d0c4f914c9f889fd09282216d55061280a5e27a5752622a31272391b40d332b52b18a6e41d3549cf9267013142669346a929bb44f206922d5e1729)))
(b 173
(k 0x809f48d1357b9d50b09f61a52628fe7b8849a47f3b66a85a744fa0a889a2156f74166a85846d4d0b9495488a6a84851e079b4fd3394a1679)
(b 110
(k 0x1ab0d44d2932cd142c4d6524d52742c9f4752951987093b446dda868d13dca330d4184be47a9358da5e89a1705)
(b 194
(b 82
(k 0x1033e44d63699c45050ce3da6e9aa4a4693f01)
(k 0x1ec852648912922c8a3d9d430dee1e9166927c426368ea1a81a0a89a1641467564537ba349784eb0d05336a64bd27345333ca16425272233324e99b45ee71))
(k 0xed1f23fa163ca6b1111181a0286a6a85ca423a949fe024a4f726e1a236df27e0a6889ac14a34a47ba3431344ad27c7149e133f)))))
(b 119
(b 96
(k 0x21a7cca4ff4551d41420b0d619569aa2a7fc452502bcdd463d9869287954d3f4d50d9493e348a1cc60b09212948fe6192550d2f46c5267f15829dadf)
(b 82
(k 0x94bd53b033b5352148911b82a068891214eff40e2a91b7cd1)
(b 75
(k 0x93a1ab50f334cb2249a98692a76213034965282c1c208aa448d264c54286ad226127aa2a9fa1f23)
(k 0x26a874941d61299414932e42b65287a02828ee9aa749aa243b818f0786c24f537d054c5125c95485))))
(b 95
(b 118
(k 0x4a52b32464a169383b9b4a73549b1c6561013fc94a346cd581cc43d65664c8c4290d4150940cff368e22570140d274a893a16373f1292b60686a024fa1707)
(b 121
(k 0x455110d292a6e91c247f35c3562a84af638a070b2568d9da4ea1288a164260f0120e389071c4d51a49b3693aad)
(b 110
(k 0x26b033d50535c81a1a4f9ae9aa0ad53fcab14620a7e1471b1b60709)
(k 0x92bd515081a34db0941438a2a91a0e46a560c28d6fae4d72129484adaa44ca4a72755f28d1a454f5405113fafc4981a4dadf4d53b35d2928d363883a9b4bf10570a2a4fb7cfecd))))
(b 87
(k 0x11111e6b9a288a2a1677b91a51a747baceb93361282cd4599a27691a5f92a568d2668369ee9d252b93361288c34839469386d5c92a82a165699adf1663b5114142516c3d0d1389666d5c8fe2a98f2b)
(b 123
(k 0x9f8e4510558a9a47127c1d606428e212630c1c4fd1136a6cd2ad2e437d0127d051d44153e93c0d3b4a92937d11414f71159d882c25662bc0d5a79)
(k 0x23709355332564da2a5990583ab44152364a0e81a169d98e9d)))))))
(b 175
(b 103
(b 174
(b 171
(k 0x24b114d505092a636f299661174ba1a2ead0a1c953d56b5523)
(k 0x22b714a505252709229ea8288a46bda4aa1ba4f711394ae6a195b2d5ee91cd452d1350d5a8d858652f750c1a56b13aba1ebdbcc9889eded317b93589a8717))
(b 178
(k 0x4dc0cc5094c0d966fa72749222448723586ad1037696a489033a5864ba268f)
(b 158
(k 0x589f34116293a1e80c7440e8a80aaa9c9f263967292065a99659cd44e5be5a956161948cc5324d1f15)
(k 0x4ae0a81a2ead0d5989ee1ab31404e961a72d731c55e5291a629aa3a82a1e6aa36226a721c914d50511e5a98e65ca4973562adf))))
(b 111
(b 173
(k 0x10d344c326a99a26ed3dc2a6c323cf728e671141455cf745a0238a262ee92aa72b2236d223135ce6729)
(b 180
(k 0x51aae46a0a27455236264291426d336fa6a8b9669ca0b1b1c40d3294c70e9aa8284a2226b09b691a4d60af7)
(k 0x30b0c4948f48a5251c6c712367bab676a829cacc1369961946264a32cd3354c264fe918d8e22127b1a456a350544def31)))
(b 119
(b 173
(k 0x48c6d394ad173a511)
(b 180
(k 0x10f24503515015ac48a8a449e642a031b2b5571177693584a828895af7)
(k 0x10937d231b1144a6127ca1a80bdc714e440c91479463dc914949f115360ad64d0c9126469114e33112238992959e6818ff23)))
(b 147
(b 95
(k 0x11545c7f2cc3f873455072cc6537c917686945c9584afd0544412a9bad92b40e462066d254df45e6282882b7e0ec3)
(k 0x94c8c4256634a629d1c4a321495083c5d2b658d25f90959992ad21a3495a22aed8b9d29592b4c4f72cd232135b22b1364a2456d07235964e97e91))
k0))))
(b 180
(b 95
(b 147
(k 0x26f1740c912ad1120a2526691cb927d1129cc7839dadf24620e89e3d3740e52b5a66af9222373727cbf8ba0b09)
(b 123
(b 166
(k 0xeaff3650544c4896aaaa82919018ba0a45c6d7f9ac0d26d5596a899227f)
(k 0x2450513527c8e44a5c7f09f33ce431e07292cc2ae068ba026fa26ed046e0b351b4ea6ca2e6293e5492206954ab5170719bb148da452615b1346c7540d1722e51a7c38a45ab09))
(k 0x5acb941c710c4912a5231aa64a025998e4f922107488c51b4dd015ac0c112fd1c64615223de49f4dcab1367f31e06c5)))
(b 119
(b 105
(k 0x9fc25173850756d634ed2b04591cda1c49b414f20d68b23c871c46d21a6954c0c7ea524a51784c8c22ea71d5fa82a220ae8b27d3622e8b2748f1a552f7)
(k 0xb50574da144da44e133416d2b8fe82bdce1334df429230addbe2e8dbdcdf3253b2ea240db23449728399a7101a6128b3b552438fe7e8ea4e8214aacd1c52b2128ba1a95bdced38512c7))
(b 111
(b 105
(b 163
(k 0x5720a144d244378ae711ec0434591eda7511218a349f03f486470a89a90eda4a60a69)
(k 0x4dc8f0545c874cd3b41d2b122117110ae3d922498ea468d32928eda0a33c9236f1a5be2131182c0c1c65283a766692208e34ca40d337226af052455313))
(b 100
(k 0x9f819f49d224751124fbdc112f71099a4f9be344fd4d5011d4c3330757ba140e5ee89936911094a60e13e849d51309f7ea8294b4447445ee9b97271)
(k 0x79c26527f93ecd0fd808ea4fc0c346523f87f4fa7713044cd52b44e4e08982c24cb3b4415126aa15e6808949ec8f6883ac253ef7)))
(b 123
(b 105
(b 167
(k 0x2768ba2282b7c26ef340cc21e90a4146d5486d34c240d2613a90e5493efd)
(k 0x13642d2c7123d6b2442063941cf73f47e9a505a5845dfaa095ccb09adb612d54e48f37eb67904a48e653b52692996126691b49145d3b415be91824e126927d1145daaa9))
(b 103
(k 0x4a912f33840ba6b7ea7c8f035a7dfa02f7f975e6709aa0cacb3849f84acc91)
(k 0x711e4154d2519663890a0fec71c4a337c85445fe70a5484a443ccba212911c4874cd115190a0e2f326664c25172156689)))
(b 103
(b 105
(k 0x32cfd07ebfde6069a5c25929585d22cfd31d631a62ef737c91113849da5998e5c91e88b840f6391880c696653fcba4f91a6384251165b54c73492b03)
(k 0x81bb51315676b84ff3f49f11210d5749dee95ac68da46a2a1e38a0620edf70b1c91))
(k 0x68ccd66648f741cc740d234dd3b569e4b9059ca5a25f9721ef5b28d6b84a226f8df234b33b55a89))))))
(b 120
(b 103
(b 190
(k 0xfd40c710b4c25ee8ba7695a3691a1e81bcc9908b7ba46468d29584ea645d1a48d819d2ad0cd37c734587e9ed3a558cd47b14226e97a9868b9dae1)
(k 0x21ab149535162a09133dccb9ac240f7033dd5a7998afd1273cd49829da7ca6a6f92740cad315fa9292746d2326a869e692bde1347))
(b 119
(k 0x43cf994a3a86c8c1175693af5344cb94a1a8ec1d053b4918fea3a528b93a15a9d81893a7a892b5eefd)
(k 0x45d5aa3a6616685324ad41d334482ce36f50f594c1d32e106fca4fe86996246ad26612829da1568bbd4ed4cc225e69a9d2829324fc24ff5987b9fead414a31fcf31e6892468993e3fa65facd)))
(b 110
(b 190
(b 111
(k 0x858ba6a8193268c6d2b4dce94144155a809a244946317094ccf346c0f31799cadf2f707ecdd5a6883d3cce91843a4c27bb451313)
(b 123
(k 0x2fcae6aa76ad3851b02b9d59248d3346de66aa2411f092ae0a40daa8b9d2a90ea568ca809c24250344daa99)
(k 0x7c9126a884c14d556846b54652548f2760674aa42fd5a99a768d864bdd1b4ad125c832a3c7d1c4f935495225522a681a2f093d50121af9414e94ad32e1)))
(b 111
(k 0x1398b89ba249f519f2a0bf446e2e4d4393fdee1ed693549f15c19d124f9f34151c24ed)
(k 0x26a1931b1128bcd5533ccc3849d2e11f20f98ba6451a247997e51c74225728d94735849d21326b28d171fdfacd)))
(b 103
(b 171
(b 71
(k 0x13a2f2d4df1d2399264b94e82c34cb0ca5aa56b3a122e89fd0e96b1a221cc8d1e48f19a5d246b6d5)
(k 0x45994791ec5d125356de2e91a4993a126b5276da66e0a530174f665649166f90e5c91b4310966a543b696264652343994445976b6629fb17))
(b 179
(k 0x5a5e74b3d48bc9c3a59261a466aa2e83a1a82b848b8e665842517329beb1d6d0748d266c8369a4951c45d264916ab34245721c8e205a892891a328abc254b4d52734ac6b5)
(k 0x4259274a568b9fa79c8c42646868d2b1a0ea1a6e48e2ea5b84b5080cae22839fa86834b250d494f384839ac62f3f62ef7)))
(b 119
(k 0x2b7095250524c40deb252fc48d3a2748b7b99afd049d0d92168d2799be5a9c41a479818c22e5074949d918ada470940d9a24a61214793cc849a5ee9b)
(b 111
(k 0x8f5b038cc4c31349d2b2441848eb18d23c9355b47939a26449f30709939a26389fa838d2cd55c838ea4da2626638c1cfd10a9b34895c5c6949d0744d1af7)
(k 0xa1cfd1741d1a4d992489865ca76ad84adbe649c48d4489b52d2b234bf4cb8427e6d4da0e649221a523075818721d53638d6ce13c824ce66a9c291a6c7144d32cd))))))))),
(b 115
(b 180
(b 66
(b 87
(k 0x33e0a7fa4a9f2847f24c3fcb5205eeaf8fe82aa4912b2419ee499593f4a6828feab)
(k 0x14b32a5491284ab0915883fc7a414a8ab1fd43450814f90a418a6a0c85509173c4a12052b0f0b14995232840ad5224bd4d4952aef))
(b 92
(k 0xea832fc3a9423fb44bb)
(b 222
(k 0xf519566704b224d6112674090a3aa7cbf2cc235621fa9f2a5ee2da0a20d4628d226f16aa69ee92a3a8b854a0cbb2c68220c6b194a32c5fa870364187635896299224397e7f)
(b 53
(k 0x10eb106b5a92aef1fc53284249a22997e15546828533fa2427c87218f629aca589524aa1abb)
(k 0xef4f9aca31fc530fe43a544293a0ff575092213e651bc2914d021ec8727c6b204751fd2a062a327cb50b943aac1fca6811bc9d2a51383)))))
(b 172
(b 166
(k 0x1135e67a9bad5574ad1f52423e892549dab9eecf4b40f6588de5dc9d2b9e87be35752c4538fa5b4124ea59d62ae939dc6f518a5aae531ad691693bc9d2d5b67b25)
(b 159
(k 0x4097c890afcace73d05f92bc4bf)
(b 110
(k 0x8997d9e8f9e211a828928517274bf04ed04e65fa2e77)
(k 0x27e3f490ab9eac28f9473f2fc33976989e28ba3e87926b497e0ce4b1cd0f2ecbf9fa3411abb399424488e5a93e3f87323e988bab4956892554d2c4bea9))))
(b 188
(b 159
(k 0x8b9475111129aca899471f14181a1e28cb11565f346233d11a4492648a6e87820475bda0c895192af1)
(b 166
(k 0x9f47d691dc8caae1584ec4cee1dd3b55c7f29cf4488a64a9524ea96f106f4193e4490e5a58340c5152ceb4ac86d5ceea3)
(k 0xcaa314c933c4a69dc20c6f279625188928d0e4993e21f113c4bee31e2588a62e2f1534bea902fa4ca9789a25f85620c8929a399dd46204a92549f0e63aa84a67f)))
(b 160
(b 100
(k 0x299fd12d124cef194b521c952927ea3298a0c988fe77a321758ea5e9da3f577e92677)
(k 0x9d2a4549fd3b244e34c4095527783fa6286ddd3b2449d38e8a8302faa4e3a29de87a32933f4449fa778febf))
(b 184
(k 0x2cd56533445f05ab8cbe29a4c4eafc32912468449cc811fca60a6aaf7567abafd1cc7f4b5452fc933ba8c194a93393e4391a234ee87a2eb1)
(b 176
(k 0x43aa4b329a4e883549424a923455d44eafcfd152469fa7f922b1179328a644833d34b31bcaebf50610ecf2d4b33fd173dceea3)
(k 0xaecbd135051f3f50345c23eb1b2c44504fe8ca060a341a1cbf88877c4e2e7f851cf51947dfb2d)))))))
(b 125
(b 91
(b 180
(b 187
(k 0x3197c1ad3ebb36c274a91fd4120a368314e438fe4fa541fc7546c6217c8554814ed22fcbd2a5c93a89)
(k 0x43aad654345327ca71ee8da3e6d96a7507557e8a196ae6d840d15579b93e5f0de3f8fa868592550e1567f27cbed505fa1ac621c57dfa82a9a4297c4924e2653541445051fe3689))
(b 166
(k 0x6b10c891cc89891a547f929ee53344631dc0a5034b4ee3796a44a8cbb)
(b 103
(k 0x1126308c4144624698a1af1113054968a5f1111fa1a2f83d788f68306f2247325646418614948340c952f8449065f8694c1ecbe419e28692a0bab52550ed5)
(k 0x3fa89068aa7254869e2774145f053539468908293f2329a7a14982a9c9320cd54c5e23d9fc20d3a5194e298a327daa3b86b29c2946cd50534f9dd0591a3428e22e3))))
(b 103
(b 87
(k 0x5f184ff28c8758c0bf113fa2a43a1a3083097c733f4671fd158282a94495114851754723282b2a3a9ea4a23f4921cfe7e86a9ccac8b630a2a7eaae5f2760a1cd1f21d4713)
(b 84
(k 0x3386ef710c5f154a316c7f444123b2bc61a818c296a2a8991c4384240cdc3c62618659d04ab14e1a4f62273087898be3ad1329c4f17cb386913524b34362b4d)
(k 0x21c1ec814997c8d0d5398c2438a224a73144851fa7b1e4872f8d29520a519ee349024e9265350eb110a408533fa2a1186e868494a685204be22a472c54536c631750ea7)))
(b 111
(b 100
(k 0xf70ff3ba6e1c859309f439cfe7ea367786157d2f7b9d4979ce188454ffa34f5113f5ee85115a188d9462618a2489a2a7181b994893fa2e113132273740dde81)
(k 0xf70494490a309ee0ea492254340d1aab1ee468893f8853c60a1024297c8d2ed1b8aa9c0928d338f63fa4a50d1b4bd171433cbdcf31172a9ee3fa062a9f))
(b 87
(b 100
(k 0x204114a74ec8d051f488a2a82b9c1ddfa8a8fa2049559a7e778ff13)
(k 0x18c4516421e26954948d204b91cc8a8113a69250f154953a4993e5b29c454c24a9066a93e7f1135594e73913454fd48d3a4993f05))
(k 0x214610c40c2771f4e618a9a2e94e3290ea3089d7c3d2154b40c7210e3d3a8b31df174bd0330a5419d76a5a36899aa0fd3b9f51b1066e4553e4383baccbb176fd38ce69d)))))
(b 155
(b 99
(b 110
(k 0x131a2bc4bf3f5413554d0a4b45e2558bea69fe6ac549d30c2f8e6539562062705)
(b 80
(k 0x11548cff204732746d9eeabbf4d504c4e6d55154d82a3a55d138aa5a7f)
(k 0x4fc914448d29d0f05fa69ef15222899aa2f6532060a1148117e2a7f048c55134fd4d4752d4c4c6498a7468e6081899dc471bd2d455fa23481534ab354409ccfea3)))
(b 111
(b 180
(k 0x14d2ac4d413f52d345431fc5d94e3f922409aa2fa1410cd51fd3e419261fa83354874153a5899c1d5a2879b62c8fa408fe1fdaaa3)
(k 0x2a28519d3123a4154d4766288a5aa313d5351d4b53182a06929e28d07b4e93e2268e9dcdb51976fd))
(k 0x20a771153e8ee469052edfa8790e0ee632cce6154fd4888e4c467414a32fc1550e14143d9d4d3dcf648c548507b8a94682a9e48bf439a628ea2a889fab344a747f)))
(b 165
(b 99
(k 0x299fc8a8fe879123b9c6a330cfd02f9fd470494a7eacc4556a29315464fd78a56969fe7b)
(b 83
(b 100
(k 0x3b94c72328faa50b1398fab9344a70fd3b90653a74072fd3ba2a6aa1eb513a07f9294d236490e2aa865a94e89)
(k 0x82ad6732e446a9c6527c448fd38c3dd1315529261dc893f523344734e9727b1154494e3e93e6a83d9f43b1aca74553a68992b3))
(b 111
(k 0x4e94652a074308d109471157ea632f1157ea1ac5ced271c9274c50540d1f44686f7)
(k 0x7f294414613d9723f947233f4c90464fe10915464612368634bc54a958455728528d566a83dbf40e686b34948d28d3af7))))
(b 160
(b 85
(b 163
(b 87
(k 0x48ee73f52d3b525413fd2f46491a830d19c5863eb5ac6b3a9e7fc445be5ea3aa25c5499396917c939fc4c5068e3fa3e0bf474fd67918cf15)
(b 76
(k 0x113495411239fa8b054346713f50976939c65a9df11)
(k 0x143233fca95bc97a4e8e9fe88a1a23f233fd6f2467fc9cba4950d35527414b0c54bb23de4455464693f48d1544d42649724e88748c5f1755363)))
(b 91
(k 0x4dd52aeac7134553f49ceb36c719526dc8c54ae69192a0bea93bd37456871f)
(b 99
(k 0x227251aa878f63ba46a32270514e40a5eb5a2717)
(k 0x11f45c51a863f828c5c5c4be399fcbb54c8c28c8a1fca5274a3449264a8d2515050a2dc4be449fc28a8d0f2ed531303ba8ea682a6e91a2e13a772a49528ce681))))
(b 100
(b 185
(b 87
(k 0x212af23444390ef86a7ea4bdc529534328aaba5e9fa8e4c5154957158493af957a4a8713)
(k 0x143254a71f47b8c2a18eab52753707739a6e379a28a94e29a46910f62e91a0a9bda2a5dad8fe1bc831ec7f0ee7328824ca65d1ec7f1f626a1))
(b 65
(k 0x2461b1b49cff43c87a8a9fa7a7ea6293a8ea11025491715542488aba86b646e8f23077285024a9226a91b21c4538d125848754c4c32646b7a328ea3698a762bf1348e8e26345475274962ef7)
(b 205
(k 0x898a28329c650757b8a2b51dc2d5de4dcee8994e32a040e56a2995253a44455ee89a8419c635261a7ea32a183b9f46589871c4cef14af73f49289)
(k 0x12f27497a4479234a52e5372544c63677a2a9ba040a248a0d52248ee4aa265a888bfd1743cfd12a46925435b))))
(b 110
(b 99
(k 0x1847330c770ef0543cd528a468c29ca2a878ef17115ad9aa89a0a7f)
(k 0x4aae48d29c398be53839a350f3f506a92748fa764e84230ac6a188da94a950c9d8280bb4555ae428892338be2ea94c92741cd155299254c7dee89))
(b 185
(k 0x22af71fca707ba962a3f9fa46ad4951497bae261a2e7ea868caa42a5124a96a4e817d52898aa6e7ea4444cfe2fa1e3b9a28c9faa1)
(k 0x142ff3dc48dee8d9428ca2e1523d15491286267ed1c9d2268da327ea1e1ee894eab6262f73f5424907f4155250891c16728c89dc550f4163615154c4ca51475494b15465ee5d)))))
(b 110
(b 180
(b 83
(k 0x524fa37224a09070d044a9706fd29c8507f539920f65d5093ad10a12e90a449aa5f)
(k 0xbe833fc184fa3fb54a72743549d919fe1564928c28ca29d8984297cb93244906724a74a57ba244285f1ac2f9fc855593a22637445aaa1))
(k 0x1ec185aa519ee7d21439a1a30a0c9d29c5060aa7aba3f94650d234344ec4c7f6aa245155608982aac7f1449d898f64147b0fa4a8ff132adaaa1))
(b 185
(b 99
(k 0x1fa771bc7507b898ea3f91a37cdc3f4ee890abbf4ee538de5d06f2988e3f8ee73)
(b 91
(k 0x1c9dc9520c8923644a747b9fa77926b51063793e4494ea9)
(b 111
(k 0x2a63a7ec0c1129f4bc5d2a4a22bf2f46c7750cc3130fd3b8a51d5dea29aa5493a24a8abf54341512f7)
(k 0x274a32309d288ee2e957131aa529154ebdc1ce46558559cd06a7962539120e6612c47ba268920daaa9))))
(b 99
(k 0x14eba631aa299bcfd16a6a9567f)
(b 83
(k 0x893dcef14d1f5aa41a466894e2989232513470fe4fa147f83fb251244daa8ba1e5d)
(k 0x1aa2ebdc8548c3fcba558873dc851fdaa892742245d2a47f27485898ea18844974ef354750891d45da6d1c3f90e37a15eeb503abbc8336d6a2993a91819562871bdaa91))))))))))⟩⟩,
⟨⟨(b 175
(b 144
(b 106
(b 172
(k 0xa0c9d2b127a0a2a95a6a1dc9b225173fe726d48449d094da1e24eb544a42a947c0eab5938b0a9b27546f65855553d2758e425861f2f11fa991290ac286a2ae5)
(b 212
(k 0x8bcbc4569a97be4e52128aa427294cad089369cabf044cbe42879364695aa3)
(k 0x9111545cda4897e6b30ca3044dac8a979526196a7284fa6c559ca899a9227f021a34f928cee9096a9a82d64ea31a52b4a41d43997a45174495b41)))
(b 134
(k 0x112a3036aad123b8939dc51c852d4265e912b4a907f264a9809120a66720c734f95a2432f51ad50f)
(k 0x12910528c732d4bf94851c049b86b0c09d82b4cee448be9096ab331c428d24c8f22c95a4482fc65bdd350f4858e5a922729529f)))
(b 134
(b 180
(k 0xbb8bcbd4d485012fc368d6af0ab80a122fa429116e1b81eccebb829052a459404fe9492251a42b5)
(b 168
(k 0xabaaa443fa52b52750949c4b6d693c5c40e6a27b6596a4a123032feaac302f99d3e05dd651a3d9224cc9c0bf6b938d63da4281a7d6a4b97f05)
(k 0x106bb40d0d0b540d772d1dd2518249606a5c84a693d9289f14197a9b273050343d21152bb8298f09)))
(b 180
(k 0x2ac7f57a6c39d16549ca559362d4e557aecc7)
(k 0x55a6ec2af2cc7f9cc148326e94a4e869ca4dce59a8e54e60abb0d25dc8495a6a1063db0c97aa883595353fa525b89b30c9ba5d274a4c70a9a9f295aaee0b01))))
(b 167
(b 180
(b 181
(k 0xd7a229c96e9f0d7a5b2688a7e9cab52502beb6b94fe9a66a5327)
(b 199
(b 134
(k 0x43cad0da3f94689051d450e5a8fe4f93a8326a9fc45250af36841aa49d34a7e3f94628c9d1fd6b57)
(k 0x10ec704fea36d7383fdb58e9f2d4b308b3485b67e93a1c9d52d672d53ef5434b90a9359762f83a9fd6a4649f4d88cbd5670ab272d53f4485c9538f2155aaf))
(k 0x55c2c2af82a533f2ed27)))
(b 190
(b 156
(k 0x27e978ce3aabcbb35ca9a06a5c64e50899792e4d93a5ba4256c9ca9a6a95a7e91a2e81833c5c849f233a632f2ed2b53d23a88635672aa7e5acbd2340e4e9f)
(k 0x18f274b487aec0878cc7546b688bab64af53e49b))
(b 155
(k 0x13f9da7d2b2732382ba497bd50304ec0e7727)
(k 0x9b0ea51aaa3fabd191134e8ea59881a4e44ced0545d13284459365091242ab55ee9087898af9296728cb527429aaf749472f93845b0ca349c8556bd4b7))))
(b 155
(b 168
(b 193
(k 0x917aa2492a3e61cace50ea0f428d297a9423fc7ec69f9ca488adbd53528e4eb5)
(b 205
(k 0x9109bb5c7cfb44c8e9052ecc32445526cb32849d2fc3ab5ca38fab67d840bd626b5089938424f54fc14abb0cb218839ba4b5669732b)
(k 0x40c1b64e13e818f946991a4fb44c13b2720cace5055468c3204b74f93213e5549c7526c993f8815dcd7488815190347d3ab5)))
(b 189
(b 199
(k 0x22b1f5753d1cd1d40d3530d0d11f579ae74a2b2513f4f95e48936e507781a2a35a5e72869c5491449155d9369d)
(k 0x92c0d5b4ac9d52c1294f946812aaae7293ab50db23095c9541434e52edea4d92b2d513748aba9ae930c6d4ac55d6a2c942b4a424da46134702d5ae7ad6e2a8684a56b15a5a272f))
(b 196
(k 0x31c95a765a9db154e4fb39430e429b1ad09089a0d563595a6396e4d8b52448919c652dcad4255e12992c4d114b51548ce54254116b8fa565aa0697a2684c153ee9)
(b 210
(b 156
(k 0x25c2bd424b95a1a5131ecab1fd76b710388a2691a5e16b134265240d13424da2831f40d133f91317b9d96b4bd6aa0c7d0982a7c95a269fa5e7282d5029f4bc13b29c153ee58fa0691)
(k 0x20c9f15e4ec9daaf1f4f95b054bced26cbb35c2d4912de5e09da0922d7396764dc54f9))
(k 0x8fc95eab548d1552c27c97748c327dea57cec0ef23849da819ca22a9f2bca11094955e27705495094f9dcad22a07b4f9649d9d8febb4a5d2b7)))))
(b 171
(b 199
(b 180
(k 0xc772aec87374ed4dcb30f2468ea4895aaf2e402f51c45065d93e4664ad7)
(b 190
(k 0x92946f54149b1197295a93ba4dd13696872ba49b5d8d69ca42639bb3520e928d6639d2729ba909369d)
(b 200
(k 0x61a45ba63ae42a2e95595a49642d7119668da245ba4da42638972448d21d5a5babc9d03db1dd29baaa89a4a71846ad4af2b5aebb0bb9294608736dae4e10ea34898f56892aec912b53af5)
(k 0x33bd45ac9d212dd2526c749366397735083ad6ee9ba9e92ab42b527495ea9b9369d))))
(b 181
(b 111
(b 190
(k 0x1530e98c90256d2c914fd0141c8396e1af652cca18095a45d6d2715e4f9aeb685199dea22c6f1548d2b5776b)
(k 0x7aa6481404a135c48942579ea56d6c202996b97627267465ea50dac2b55e9b9865d8e92ed010bb4693250daca36bcf4404af66b1715))
(b 95
(k 0x654fba4834dd153b4bb35c718ca6ba6e4e841bb4bb35caf9e8e928e53190ed35e7b2710e8faee93ac6a793d13e329ae4e89b1f49d4fb593f4dc1feda5dcf49dada2b01)
(k 0x50b36a2915ed2126c5cc9c28ca19e93e7aa2b0109f99a872b8e63491a329864f8b224a25194a338c7330d72ad09b409425c857cf5155ac212055a698b72848326c466529f1da66ad683ab4d34b)))
(b 211
(b 111
(b 190
(k 0x80d6c5dc8e2a91a4db349d1257ac1c4e5014fa04e508b4c966069458951a388fe4d8af27c9b2a93abb)
(k 0x12744ca34dc8130d0509128dae4ea6e50844dd2cd5781ea64ad1549d5dcf40eba5276b60f53289942729031f))
(k 0x2532527ce530cad081bb880b0ce547cad27d27ad9e42e84a6183aaac9b07583b0cc11e8a09570f4954f3ed273689f20cc72ed3a99))
(k 0x30c30dae9ba2a729375b34c26b29416121ae911b5562a2d761cac81274bb09b2853e618ee5d88cb94af2ecdd948731b5ae99))))
(b 179
(b 111
(b 162
(b 98
(k 0x5ad3b4ad27080d462e9dc7d2513b7497e80a4a51d1d054bc1d309a89c68ea4b2914197a769290315)
(b 105
(k 0x872ec8b1bc8d204732fcab2bc135162355e4e922439ae4197e2bc8720d8666840b5d4747)
(k 0x4bccd2042d74d3368e4e9229288292241cf65e8bc9c55a4a19d4694a2e8a923190a3ace0a419225f841a75862248330c8151a2b01)))
(b 134
(b 180
(k 0x12555c416ae4092251a4b471fc4f946488be5d8fe50cbd01)
(k 0x14d5dc164ea8a6b09484830abc849f51d2f1fea219a91274894164edd09d449424895e568534928bd45051fd354fba45ad2261aa23f9f627c9d284912068e27a9d58d3f49e2f01))
(k 0xabc2469a8a4e3fa7c22d3e568ee2caedd2909bb290734684bd1ae91fd3e4ea84c343497952448fe50893a2a8925284a353e2248d56851e2acd488890898aa7ca322ca113e4599aad05d66a45baaf)))
(b 103
(b 181
(k 0x2f694bd509375272ba7aa72a5857ab501484bb52e7a0b293a7d192b652e9)
(b 118
(k 0x15394a6cf534c59080a1dea83)
(k 0x56bd4b72cc9726c4a5d29a9a615edd2a65c95e414aa429a6e9b59468aaac35e2a698be6e95f4104fca4af7487334caf7aa03251471b69a0d356d1ca3cd52f49e525ec9b34c57a7e4d93e69d1e0b09)))
(b 87
(b 181
(k 0x12993a3280b74bb1512bd3e50a4e5c9665d92794ba42b5d2163b5a969f8f9669489f4a64ef5)
(b 199
(k 0x5444ad5d749197aa2aab15a87a2a9fd042bd29748456ae9f2b5eb25)
(b 205
(k 0x15763c3d5564e87a9246d4f9225195ed34fc3a5055054b48535455563d49d27caf929ba15e914053524e80c16132b)
(k 0x49d5b4258f08355a3e82a4a84ded150f580a528aa132b4fc5add24ea4a2ac9f7a81356edee7aaf27e121949f35e2a91))))
(b 71
(k 0x252809f690a2b250919e859244a12bc97a3c2415a719ea5ec32029cac71729a61a4a253095052509d5693ec3a384f95a419365dd962f4b122204e93ed154f8c351d17568ad2ed7b374fb26d3b3b)
(k 0x3eef6552b42adea879d23ba2a9104895af53751549c6d38a968bad65c97b49cad08da393a915084062ea125c651c4b930cad34c30d179ea2a51d3e91109aba468b87aded0149ed68aa74b32b)))))
(b 187
(k 0x2453295ad67da4a8aaac1ce5636a0a48c248113e949ae6ea1e35e2a93c5c18e794f94257922048c650a9f4cb945d95e1cb19374af4dcee41a2a8681b4f6248e54acb23ca7d8ed3)
(b 191
(b 123
(b 181
(k 0x84a2a8782babc652ac737a96f6d21f1904fd55ea969068782855ead17b3293994a7c47d5e9174828daead1fc7aa44b78ad445ed429c9ea1eb490f59cd453750473b1c044f602849227aad727)
(k 0x49c653a427ea292a6a4ed3587a4e1ea89165257daad15202839f7090ad405ea8489ebd51535c9ecbd095ae1e93882bd56f454d749d0128c465ea93a028ad1df6b5))
(k 0x2128aa028543c6ea1a7741c5adf65da4a849865193a8bb1c8baaeb5a1297a0eaf092c6527425f69da028f85a95a93aa35351caf8384065254d8cad49e2ef5))
(b 177
(k 0x1151577495e3b98e6eca53538d1f09f2056a59932ae922ab8da5792761a2ef5)
(k 0x1511dd7b484bb232113155ed3e909065dbd4b7090cdd0d6e97654527455eb1755c20a9f1d292a5aa8c64ad1692aa5256c9deb07))))))))),
(b 147
(b 103
(b 102
(b 100
(k 0xca6f1f47b0cac506f438ca448fa284f65d10b19d4163ab68d)
(k 0xb6b118c8b19c9720c9129a31842cda6749b1c42e9a80880a4d86494b14545d5162e11b80d1d155144c60290c7d0b829ec478499ec83368ba449164398648867414c3244d2ad))
(b 90
(k 0x4728cff42c88a7204ef532c9394d6c973b445616489ea2af13949ac2b28751ae29c9da948db644ef2b5253347ac4e2f0d06d9ae2a2b88e769628690d909eb05)
(b 120
(k 0x339f46f0ff4e8de0e313499dac33348b)
(b 108
(k 0x10e6f3b4914143355a82a5ca3)
(k 0x11340546871ec8b25c931262f8f63e91656ba44499620aad3352e459566185e4f6973b46732cab21c42ce2c38082b4ae33abcc37a9ac309564b87add469114ff56d0b1ac6f619264599a83)))))
(b 159
(b 102
(b 91
(k 0x5d7395c933d4db21442a344bcb68b962690ba1c88d368d24399b13)
(k 0xda628c245ab433a350b1d47d2144bcad85a9a9297e6094a428b1295012b511434ff8b88da9485619e4a305b5f95a4287fbd48f4352322b0b4454689))
(b 100
(k 0x30a34c52948b3d4bf1f41f626869a28591e5f836c4cbf7a962912925f92e909a289)
(b 105
(k 0x3cafe2f1b1b497244244da618e244a871311f48849abc8b24492a5e2ecd)
(k 0xcd4ba3444d0a5f8f643a44cb071688fa47a92628ea6088a6684bb34a4c4c8b42d1aab22423cf23898a3e889c553d24c531eabf4498666abc5f84bafcc321636aba2622f1f25c9166a86a5))))
(b 175
(b 131
(k 0x10580abce94552128c2860247a2a0eea1456422ca72ab0899bcda8d89bc55da9c916ad25eaca329c9174c539455dab1)
(b 180
(k 0x11b2155ad6592bcad22424d7e899da44ca155a9611246cdd4e689b445ddaa5a0b1b08d558e2519632f)
(k 0x157214e4af3a40f25b539a24bac422ec753922508e25685fa44c32bca780a4331090d24a699a369c8a7245393a556146a744da323)))
(b 167
(k 0xa71a29097e66a722246d53d7c26ea75690a5fc5d194142fe8666844abcbf336d6550a756ce750b052f)
(b 183
(b 131
(k 0x57ca4b10a33ba2e4b95b0d30d11113439da578ed1f587011015798655ab23792f05)
(b 117
(k 0xab29c8f25cb128c3982e9dd464092e3c8f6a11623382cb9c751013b9a2a2a4239518f691)
(b 89
(k 0x12f0123c2154e4798e14ea34146945d12af3440e54214ca7488d23c99a0d32f5660a2236d515594c62eb121a50a2e808d26684ba3e0a22a6721c5d21433a9d22ab)
(k 0x1374450508f8296229ca12054666856c5ca35fc5a68e97a9b1356cbf3cd1114789c14c715))))
(k 0x8d434ad8b8469daa3e6d1750d5789882a752329c47d1b173ccc1294ad3cd2c8ba22ad8336b6af29d23244d145cad89a0a8920282a6279869a0b434cd315ae2e93850e43052251743646c5))))))
(b 167
(b 103
(b 105
(k 0xa1beccd29c22b37a1a36809ea77c4c22b3789ac6a7c2c24e0a4e98651937484c24c9165386b3d4a7275675bd4b2c4ef89d4c4554e458a24dc90a2d3d35d424c8f36693f405213d4ef52e2717)
(b 175
(k 0x14ea14548931c286a345d4263c8499)
(b 95
(k 0x11311b89a0cdb3344be2701164c5)
(b 165
(k 0x11b4dd11464888f3404a356e36838a1a0cf34053789d4ccd1434198b2f07b418b21ea6e50d45334894dd397998b23)
(k 0x8a4094237ab63099a4929c22b134851b48de6629ea778498c27b2247d336025d)))))
(b 117
(k 0x7913f73a6653a4689818bbd46992c4a5274890927d913808f25f9193d4e948410e3d975463692701a9868946fb2651341646a1)
(b 159
(k 0x13929d5b174cc754bca31f5131e41e553a1a26518a34cd139799ab548c9182270133d7ca32b5170eb23499a2267074bc97c4d1545ccd236899ae5fc8d4e99132a1933518928995a8b8da89)
(b 166
(k 0xb12326295a8999af516b29d395096a7384ca259a88a4715)
(b 173
(k 0x129b5ab52f2acd10619990142d2f73ad4a548c890ad29e2e3a96a3ea4645d2344b34106a724ca5d6cd22a6ad345173da461168724c28d2645ab5ae15a8954c9311249a2b0b48d7ea1)
(b 180
(b 61
(k 0x8991902c510289a16b52941867e146a732ed650d2144d27859e6085a2bccbf91a840b594a3c974484494a5b2154ecd)
(b 123
(k 0x676b9e693030ccd274e6be2b62e2c646a7)
(k 0x267373cc4ca6644c8c4dd4e4c9ae40b9d130a30a733a0a51a3343afad44ba86b5a468988dc4e329c851a74972bdae1966d6894302ebcd45a1ad64496c44a8c4cd16899b54ea1)))
(k 0x992bce72667a912c5344b10fa558768b8a22ad26a1)))))))
(b 162
(b 159
(b 179
(b 91
(k 0x25f1f51932c12d4ab0ab28ca9a8c8cad2c42ae872c4da90a3e21d1f2c65f5f)
(k 0x8ba5e8357cb1132b9860a8e8e9fa5e8b829e5e992d4cdaf8b4abca529ca944c0523146448b54bcab4c8e25894ad106136a2e51912099989b6bead))
(k 0x27abfaae69b065499b0143423f47435826999b1b52c52e629297e66c1c456be8c88fd7d07494e756d2262cbc4c55f4891297892ab4672459b171258c84cb5d19494c58697f23))
(b 155
(b 183
(k 0x14f57314c32b458a2ad128c4f52f51a3ab898682828e7a9b9ae5aa4a33b068f01)
(k 0x4343f65eab99a146994dc93495152fccdb5c0414f0562c8c568131b1c06d6a717b29c8ac127532ad8236d7012454b274c15ac4c4a6d68fa5e202c14bd6a4eab624ad1a5a4707))
(b 179
(b 111
(b 126
(k 0x41b0c8b14e45c54b12d65382ea6471244896093aa3)
(k 0x12745454a32d293956831478da5e44a0eaf99a484cd55a4420d863394612651a9cb1ac885414a355c0441d2230abe408e2a98b58d29322552ad))
(k 0x15248aad1b224af2c42beaf4c9530101893293a58935488caa69d8d88f90f6b44ab419c69a5a46489521012da9656a64a953a3624e6729ca944b34d1))
(k 0x122558eacd3ecd115223e9ba93151c4812a5197db1415aa99baa6ada464497e157272bd01464912a4b10a92d8ce80a32a76698222eaf414ab30c24b5361c04b11297da6e92c65a71b))))
(b 172
(b 183
(b 168
(k 0x282e7335274fca9224c54dc7395e8c99625d5151541539af1507755962a294644ab2d315344cee122a728c7b35dcec1)
(k 0x14246a9d3f1dd071234895262ac4c134c2b52e6590b39cd733523445710cda3ca5454788ccfd3750d451376299a97d454144d4f15))
(b 175
(k 0x1312a57541cd349c50e460a49de96b5838559dcad69ba4508539ce9d49cd783a6e5498a24aa1485a644c045b55e9891237847ab4b1224db4b89323c896b8b52bc5c6ae98b9ca935d4f15)
(k 0xa5ba51534c2c4893a5f63eca72c642c536c304cd489520a7cdb362a589a62a4618ee559ae4493753ad603131072b54b315d2246a71d4ad41d134bc918a82aec1a9a871f44d374552f31602e7)))
(b 122
(b 159
(k 0x145404912c497a32899a614ec5a5a46af02454ea380a1625f1549632246471b0a74894660a26a5a46e7)
(b 155
(k 0x42c41e9689848a27372972157d2f85c5489a3660889a44a346c2d522c134e6f01)
(b 131
(k 0x508b6b11b4c34a444d0e8d851ab50742d1f151dc15a8f8594a5496249a0ee913754a66146fb3b54185a32232a33b63701)
(k 0xfb4551b3a457e0285a4274885bee9609361c0448c548f2c66f1307da862a549d290822aa151a52fb3f48991822d43151015391ea924636c5))))
(b 117
(b 159
(b 182
(k 0x9389aa4890fb4bd1a52b4c2367d51a4448ebe14e613a4792a58646d534890124c1dd06c74354699)
(k 0x4caaca725c439a6449072368998f0157d1f4bc44e0e8fa5ed14c952a31321a3134852f47d4658886a64e747d4e9113586a264f5213f52323))
(b 155
(k 0x55e274146ce9133b5814f59b5c7d3341d6a3487d0a3a394e912751d20577053d65214453d51d063701)
(k 0x83464d11223da9cb123cab26e7d8ee909260bad12648929c9380a8c51a0e74899c65f64883ba660258820d471945446586a092258c048f25e36d3)))
(b 182
(b 102
(b 159
(k 0xa9bec0c2834c96a449464696292ccc54a4a4498a4362a58c8c57e2a92906439a258c4c45e728a962cd1239c94628d628aa2691)
(k 0x22a5b244a909ba8d5f80857e6e8d96c918ac4c859429987d9b663919fac51f68db3517))
(k 0x187013452f57ca5c54c548c287153a4c34851b5a9530b10b8aa025196291a2ed3))
(k 0xa0a430b36d1b50c112f37da3648932cd0913eca985a8a7e829becfd39e2a8ba1ac5151929f6a4a6290a728ba22a1a267e8c3036b9d3254ce4a309796d328dc54b124a9097e8aa1a6ba2654a4616ef))))))))⟩,
⟨(b 147
(b 175
(b 180
(k 0x80bb5214bc173213b69e9dade16247bb66e9388f2c4d197a4424dda828454bd2e68b245f90ebc88f555daa4a0a909a317)
(b 159
(k 0x74a7292ab268a2cb14044f5014962eaba5e48a6425d39589864798e68afc53d5251a2e979a321)
(b 187
(k 0x1a34b2ecc341519162a59764c65f3927286a32ab92f55dcf21)
(k 0xed93d4cc94bd174641dd62689768bce431cc9abc844be72809da55cbb23e4282aa42c6669ea5e18f550bbb2ac53d1ad259c8c790a0a162915c4c31aca14f5210a18fc160331))))
(b 167
(b 116
(k 0x3d53945d593453f25d274a50508f57894da5015352f15)
(b 161
(k 0x1394fc54c85374ccc149d1d04bca62e9ba728c9a315)
(b 197
(k 0x54c3455a6a8a8a62ac9730c531152645547212728a91e3ba3aac9864ba225d9a28b)
(b 215
(k 0x276a945511474669ec9908acfebe54aae18e90aa51197a4e69)
(b 80
(k 0x4c515082aeea66899251c64485014cd2f53632939a29ca5257d3f3262a1eaaf4552906b579eaa95162f6d)
(k 0x41482890c14cd9f9fcb1156c122c277213348b8ca5288a3a126c325c8722e2ea927694a326890f15))))))
(b 181
(b 103
(k 0x11557a42a2c15392c4bb25e9c8545d29792a6e76c344bd0ef531c1fdda378d65d8a14b8ed2650f01)
(k 0x90c14415da43a9618b014ed0d52d2e68c5499242232e9262f525d158289928515809fc406a64156b25d2f9d85dcbd05156cd5ac95a5a3425c9913d4ca6f2f48457b360211a99334974de1aef))
(b 161
(k 0x27699bb52127654a2a15ecd454531bc8b344b14f54591c4454a7e8a88aca4772c4bb5164705)
(b 159
(k 0x2fd226689fc6492a33534dc2fd5e4ca44c997c0466867c651155d2591a7690a6f0d)
(k 0x97155a6ab68d4c4c14442669619a8d9d97e8a98b1f4dc147212661a1dc234eef523c972245251e61c85158297723))))))
(b 162
(b 179
(b 126
(b 100
(k 0x3d9c43be3a0aaef0c993a368209e6115c5f8aa240738fa663a2d8476ae97e151541d0ec10d730a5eac8abcfd234563a7f)
(k 0x97942992b4911ccc125422d6a438ee39846a2c735da74276692353a489027f90e4a932b1))
(b 105
(b 87
(k 0x51d2c8712269ace42a7e839533b045ca4871cda75f1763b9de9f90e939fb17)
(k 0x94aa47f9de54a3210e53531ae3690a94a333b1de54a8b1711a3b90e1ddde6bd7c3f5fe1fa6941cb59d9928b843aed52af9a69d))
(b 91
(k 0x2c4c113a609fa3f964cd0774e8b117d82358fe66a64304b246a2a66a867e93a83ad40bf01af85a9635f49aa251843a8d5f60bbc17eaf7e9268c8509ecee0fd1fd9aab28dae3f49328d0e89)
(b 168
(b 63
(k 0x49a14a320495274990aa699320ff153056b5f07f9ba86a49fa9293b171264c97b28d124283f4677b5bd3b3b)
(k 0x43aec3f8e6ab043b2512af2fc17c5343986a327657828ef68924cee192a3274b52a4af2c50e2f65aa75863d))
(k 0x9d5d90e3fc544e9324291213babaac7b4fd52e90b6b105472ab127ab261a528aa762c4a92d53bb2a3a930aa4496a49a2aa3)))))
(b 167
(b 116
(k 0xa0a63073f5574f5234843b9de7e98a919a31d157689fb15)
(b 134
(k 0x4be1a7ec9d2345c405331d1d297a764bd4666a9ab2c64334eb15)
(b 197
(k 0x80c84c5345294352748cfb1a291abea5a2e7da5315)
(k 0x4841faafdae4ea9ab690a8622b274053f55cd12b4fb9da2e6948d2f1318394390a9a22ab124ce911ca38c890a8eb61d258c65153f4d130c8b476da7b))))
(b 159
(b 181
(k 0xafa6e5fc04c524457e02a5a6e48a4cd148c22ca3b48f2909a247856bf57e89)
(k 0x9e97e669930119a86aae8ca2b5f11566a425f98b2306bc55252c6322327b2fd3d66d5b52515494a9b0461a76bd946a9cde032f24ab5957464999d8911d65f07))
(b 187
(k 0x10719a2c4cd7dace9ea5e90c6505093b360e82a2eafaf6a1a32910a386b442edf67e8fe454fd45d0d41512c5)
(b 165
k0
(b 155
(b 173
(k 0x52c93a968fd4d7750d5b22441602a59324e8669d4891564e48cec27675938896899aa8844dce032f)
(k 0x25f4b56d3b47492a7680bf47f304112bf7e8fd97a8715296bfa2a82a8604fc8b7ba9a64bf334794bc54d326697e97ad48912660a2a7ea5e66cee031f))
(k 0x2328bd2d01435154f51f48505)))))))
(b 167
(b 180
(b 82
(k 0x26643984a33f425ebe232ab22ea928c5851e9779a4e8e8abc66167e92c57e7e9d9fa3f533335e61af0b204cd3f56a7511979a524b97e7eb1450889b5d464ea2e58889d05294852ed1)
(b 92
(b 105
(k 0x478ca52af13b90a262b8d279a1c214c63bc9e3895221946d726eb3a7e6494679a5297)
(k 0xaf4a4a928c16a5baf85a96c979d8890fba1a9b2342d574cd5f2d5e6518f44ba32949293d89dc85059b8b528d833eccd7997e0d62dc14bb60c6f25cfb3ccbf28dae75))
(b 87
(b 100
(k 0x2aa8f17d194040aa61a09164c97ed1)
(b 94
(k 0x79893293251717cd111e8098a3a9766896cbf1352fac273a6e94864ca535584e74797705)
(k 0xa913c7b0c68f1ad0505b4784343a2ea0a0a37aacfd0bb6891e8b2fc0f3949b4ae2165322e32a09fa3789de04fd3587491ed74a60aaf)))
(k 0x51bec974142ed16146d14a4b5478c728c431ad0e15aa14ed2959c2b697174ba74af))))
(b 168
(b 82
(k 0xab0ea8392f1d6632709955b04c52a454898c15214dd4528d3525842cd2a9cc4c141cea62a844dd274ba22629058ca2e17a26b1126909525899a379326297f390b14b9324e9215055951546d1)
(b 117
(k 0x126c3113a9a7688a6efb1865a94664a64274a9618509552f05)
(k 0x25cb12ec4baa48734435855ced0525cbf28e0e09768cfd177784725d528907561962508da519054ed1d2768296a64c9d1783843ab445d42970d6c335d5213b8c9ad172c5de93)))
(b 156
(b 82
(k 0x15319484955140a154bce421570b25e32a2a629392c565274a60a20f0b4bd214ecb58c9d463a52d1)
(b 92
(k 0x1294499aa949c4e632948bd1703bc9e0a86a527989da0b5310544abed74a4c33ce3275093c160e89a4294890a5d52ad)
(k 0x4c485a466895ad71ecbf485132266baa441d563b90ea09a224f075da521af314a43b97623c655e2473b57d2f53531485174a52e2aef335d2954a244790e4b9a2c1)))
(b 159
(k 0x1af193151744cbf28d4554463845d774d4e5265fab4081abc4c991d521519725f962d1)
(k 0x2a4934a47f30545129839e660a1a1863fa4e32c71820773fc85071e719304ea6295a54ac42d52658875918a98e2752b60e275520d32f60aec275465f902479324b851a858256976d1)))))
(b 117
(b 159
(k 0x235924b956498da4a90224d2254a47131158085aa4c8f1b48930c9baa6a38c952fb1074052f12ed135e82077518fe43b1cb5434910c955b5e3299)
(b 179
(b 168
(k 0x4bea2c74f5334fc63cec0b53b9a2a3648c79d85ab24bb3449707f688ee4992ea1afa5f410a96b9425a9930501e9a6766486b5492209d229f6649dca13456b37)
(k 0x16b193cca92ec548b25d92e21ab14883da8cbb23c7f68c54829525092293a96688abd4d2925ca131cc94be32e9))
(k 0x99c054b48c49932559764b9a2fb11f2460a689da16b82c7d2780b9cf3)))
(b 159
k0
(b 172
(b 180
(b 175
(k 0x8f2ec4c512808be12757a4ce75dbb44066a9391e90899404e72ed27449d2970fe358abd24932f88e0bacd69298a251e50576d7)
(b 187
(k 0x3cd125db5ca93143cd9a253134dd6117c49aece71e66ba6e739ad1297)
(k 0x12f5747e76b584bcd65e62b9c28297ad54baf9652467607f5ad952f4e894a3cb2a5eaf17c47a5e2fb5c2f95a7992294a5e972851264c4d17)))
(b 168
(k 0x10758b9c1fd6a4e850a7552839a61314b9ae6b4fcb5a851313127a08524ef57544bb39d3a449ae2c42a71f49a7b634846b9864b97257a6f27989a70b)
(b 156
(k 0x11f9ab9c9793a4ca7654a961af27284af25d4b44c4cc504851ac335d49a6864d5cfb0bba0c9d2f5260f0b0914c93a287195261679a4e5498a28aa5b5d2949ca5aa294a1a93a5d1323)
(k 0x1572ed2e5791261c2d3b34c246b1859a69dc8545))))
(b 175
(k 0x5da4cd10a8d36a67e9925aac4a89a2a330c277574e4bba9ade869ae13babd2cfb83ba4479a26b92e5d9223f886a5cc72ec9128c7f18f7db5eaf15)
(k 0x2968bb4c242b12cabe91857e62fb4bd2374a7655d5f35d234be2a16958a6249decd34560313)))))))),
(b 156
(b 172
(b 175
(b 103
(b 90
(k 0x4849ba264e65aa5a2e90bbcd543c55c674492e49a1e57c54096d5be972bc98646a1f23)
(k 0xc0a7d27504d540ca12325f1665a95e6aa83392c41858e5a8b34552344963210fe4e8c21851246a4681922bb))
(b 180
(k 0xb509f94a824ba422f85ad5cbb43d172ae9cd04febd1da9c9294e52baba329088d112b5244bba1972af)
(k 0x49e7b412bd394844e55ea69925097ab31fea682752147a7299ab972a1c8c9c95e91a42529225c853e328bce5574857aef)))
(b 98
(b 203
(b 115
(k 0x4a6736112794cfd21535411218fa267fa2ee309d938caa3849dfe895a65289a2e73cc4324fe1fd12ab976908894b816e733b49e8315)
(k 0x16a932449d2241cd66a0b0ceb25c8516a0897dbfcc35991a47b243fce24691e4283fad59ea9))
(b 198
(k 0x11744ceb48c4ae3291a4efb246e70a97fa46959ce86a272900899dd7d2e2daf5fe679625a817a89afbfccf2755f15)
(b 182
k0
(b 213
(k 0xa5c7d15324e70af5a9927392e479766383f92f1549c7323cc93ad7b3105ebfe2a152b539e3e77d048f90f98a7e91a26738b55062a1870f48e6a2f51333d1548e4f29)
(k 0x8fd2d3507fbed7a54c9c49e3e7d9cf21455490774563e639765895341)))))
(b 182
(k 0x17ab328eaf2c54125c2bdfea0c5442a3e5793a64a8e6184ba24c37d82a56a67244c327489678af1769fa628aa828bd8c38d0a7592e54a8219d418aa2438e3e8ac857b43)
(b 189
(k 0x1293251547cfb1295996aaf33c50e2a9c9da948af2d49d22ceb25e62bd0ed4551e5da46a68732bc970bb8b96a33d12a93ae6215757a9a5daf4c717b154fce3a099c1fd7a8a92e7595291)
(k 0x1872148d15262a1a06a388f505318faf447c973ad7a5488d30ce712e4493abd2a4eba1a4691)))))
(b 118
(b 175
(b 132
(k 0x40d23246a12ec91274a50a547bbc52a429a8da8c93a50acc16493639062e8a6338835994213977d94ed4b5352a22e8ca52a472948477c951ea9)
(b 157
(k 0x995ec94b94a54d2cc9d07347848ddea6c949cca4fe4e976a9)
(k 0x8f77a5b410a14d953294d51909b3ee9a91a742729994894a8493276465e9211fd1959850a1c8f11e9ca469314552d399491e9aa1e7f46552ff)))
(b 167
(b 190
(k 0x1fd668326d2338c59859d34e34c9415097a21eb324d53272c7190a6a6d325a97a2d52f50c952f435a747559887af499285177187f1c4bd2748f2cc9933d529f)
(k 0x21f414345999e73c84fb12f5997b19))
(k 0x5a4e34861e16650cbc266cb232f632fb3ad1744c27d3d39cc7a09aa76aca9184fe86eb4d4b348c50d3e939ce4893291b5652868a916571a525daf44d84da44992a5d6cf3ee3303)))
(b 106
(b 190
(b 167
(b 126
(k 0x2f450e1698a7e458e6bea8a7f1129c93a97a3287acd23)
(k 0xbd42c44a4e5a92b4d1155497a36a063ea4e4ad0ccd093a557a4e992509365a99a7517a0bd9fc954d3f89c99e4754a460da992d4cd4547133ca94d8431fc2e8da4a9ac75275669f))
(k 0x934653148c86a169199ad53b45e8929fca942c992cc1c57a66952cf75850d9e9f42c67245ab03))
(b 202
(k 0x494d54359e73a2b030cf3f9ce1d42f4932d93a7145c55da293a32a18cea69fca98abfc23d0391a9a1398ca2eeb2d49343d217782f4a1d5acac1a9a8bbfe2b0b)
(k 0x3542f642217154c4d54953eff3b467244d1)))
(b 190
(b 94
(b 115
(k 0xd187a7d033accd225395448f4850b133479521c7152a50f334a11acb34f8835a42f22ad143c6b23cfeff)
(k 0x1327f23c4552f50ccd7faccbf294a108f599926a81fce29f40c485fe0ab036a9130b6399aa9))
(b 103
(k 0xd54f91e30a62b49770343c9d38d19434598bb63a423ea7224ac726cbb49d0f8584e912bd2cc498fe8791ec71f53eff)
(k 0x274997facd0b284a52fc1257f9c6620ff4fc0c9d44cfb43cbb534fe8581ad3e3f91e5dbfd0359892a7d134e521285c6bd)))
(k 0x2f5d74117a063aa4fe71c968259a2aa8c0d314841578a9fd215499a58a6673890a2f1542c31e4a98aa27f5ebfced)))))
(b 152
(b 165
(b 172
(k 0x29d6a8cd148f3cd2949cb131c9f1cc23d7a8c93e5d84fa9cb15ba4f39058a5d7a0b1a1a4f4f3cca1962a6a4eff51a4b21)
(b 184
(k 0x8a9ecb309f4941fe6693545211cda2bd354b11154fa3258893ad4cd4b4b92f642a30a798a2ab7)
(k 0x815dcec534bb58a8a92a2a2ec2ba9f5296ad561c65212aa09f96d9423d86d551632398fe2424307520c9f5a97a4ba5e4be4263a8e2b29)))
(b 180
(b 112
(b 125
(k 0xbb4451758d33245230a0cddde5dc0c346825d91282a460a341d5ca758d0348e22ff14e0beb52a49188a82245766893af7)
(b 115
(k 0x6e43d045f0aebfcbe43c444f9e6a49fe1ee7fa1f112fac40feb550aa24e8be98b4505021cc69d7b9fe13aff27e7282926222ff3dcb5414bebb)
(k 0x3fe82a12a4a525ca74149d1ee21cb13ccff2ba43a9e22a327cbb)))
(b 100
(b 161
(b 178
(k 0x9b2ccbd324a72c42875f4de3eb19fe9fa1e8da2e588a1a14c91849153ad4324854dc9127d6a529424b962d5)
(k 0x13309b55d813faba9993e2caa8984a92e4bd47ca4d5286478c7324d55848f5de6a12354992f74ce524cc60e4f434fd7751c50dfe99d5e3b21))
(b 167
(k 0x13eaeac24dca45663aaf906286b52a4c994c8426d214196253c4427d5723e622a283888b323c8344e4335)
(b 163
(b 186
(k 0x584ea82d0c48aeeafa4664c440eab52f4c9a1ca5190ea5a9924d98e5c96735)
(k 0x23d050754798e16b354f84db3c9f576a3291356394e778a6669724d84d50a8e93eb52e51f3115150d064493e325aa2d5434d89d3566b11))
(k 0x24282cd551))))
(b 94
(b 115
(k 0x17d6290a0a9f2451913e41a22479628ebcc0969f7f843e22abbfcf7505066793a096632451f3509f043d06814fca5fe08949a7d1d4d5ee589ded1)
(k 0x7b932479e63fd210ffb3cd48f33d255058e6aaa417e6a4d89abfd06479aab3344b1))
(k 0xa93fc9d02face8359922539326493e4e816ab3325419aa0d7a0beb309f09fabbfd455e9324794e5ca1e76a06d13549b8e98e0f314d665dd242d4c75499247cd60a7f))))
(b 171
(b 115
(k 0x266f72c5051a25d96e5894682c64c73b41844991e51a5c91344bb9aa3a82c849e946090d05225bcf44852e338ed28cf74e52139ccd6220cb727d7711)
(b 125
(k 0x910c211a83889864a93282a3a93922a318e51848572832c6228e9868289b2d4c348aa4d10a754a8a6892a48976b7)
(k 0x26b210d59092e61a828ea7214ea330c9745ceb889a282acc28ea093ea99098676b1cb7)))
(b 172
(k 0x13d05daf67a6da1f394d5274a44a6726d9de8db1d1f15294a3f21)
(b 167
(k 0x2cd0f2f450a665ea5b11494c714626a5e98ea91526397aa3344c994a828e99f21)
(k 0x1cd7a519aa918a32f59e61bbc22f2990a226a9869996e4848f47533344c309790ca57b0f1253564216a2d5665d992d50b18f9aa94a6693c86225ba3af7))))))
(b 172
(b 180
(b 106
(k 0x915ea24671d4b7126449ce488ea4c93746d431c4ef2ed5785ad4152bb5e94e5093a66a871710b53a6e3aa4e4893acf)
(k 0x16abd0a723cc95a93a4d57a5ca62164a95d97e7f017d7aab44a226aa6297098a9c373f89e9a92e378ce889625e97eb7))
(b 159
(k 0x8da5a79b3c8f1d491264c7054b1e8a2ecd50918ba3e72a1aaea5a370b)
(k 0x9acfc354a79fb3c712c49923cbd42cc709eaddaa5891e5ea1e5da528590b63aa457833d4f452dc8f31c5499e5b9ce63b5606132509ce5e98f0b87a5b31)))
(b 177
(k 0x3ce52a922286a3a94a9a68a62bd39c153216194d485318e9de5bc2c2ad2e3463aa691d22e5391e3a93a50c2d5e2eca14447539c492050d5b9ab15)
(b 132
(k 0xbb85aa42ae2a454a985a62779227b96297085c54bf3f92e5893a42c448198e4f51b26aef535274861696b0cf30f788a26544bb86a16989ce21d3504dd2244aac9d5d9529883fcd622cf19e2ab7)
(k 0x11177cb54d4c54134425b0d77a6254b3d1d39d0b176889e6a69ce868bb2165d9de3fa06bd10285a723aa1acf9bc5430d9e5b867aa66a85a1a63bacf7))))))⟩⟩⟩,
⟨⟨⟨(b 174
(b 100
(b 144
(b 208
(k 0x890489a35544962d7089338aec714c5f26c44dfa4a4c126cfdaa90b8c9dcb91133ba0691bd41c55a4a89e378be4b888a7c9726e99a52674482f98cee93)
(k 0x27b2f0e150eaa868e27e9827a952b0a5f2924d19444556164d9822675591a7e739fb1d0a9a18948ef234ccfdaba2685a2244d3342e3335))
(b 196
(b 92
(k 0xef31c8f1dc22d8e0b2993b91f4b0d131e672f083ab44b91689689073bd3350d1e939824ccef305455ecef13)
(k 0x2257ec749c993045f1bc60a264597e119a22fd6922d1363a5e0579d6d22f90e995890c2a51347962609a319))
(b 184
(k 0x1332667a8ee11a54b258e19d7d4dd2c4dcf531dde172e14d9533d091bd5122aafd24c63465073b8c14da6444a0e469a231dde7e8574d84ddded141d451dd263bdeabf)
(k 0x9ec4e4e9ba46aabf44d8ee97a26479a249ca51951439d1ea6889c9d034bd2351d337e9c249a1626c4da0689982570a5c4cc13ba4c2475b3ba964798ef594a3325))))
(b 190
(b 88
(b 103
(k 0x26a6b2257526cf540cdd1764d98e47c944eaaa858ce26c8f2b8af26d6935ba431d9a3583731d5a93)
(b 96
(k 0x4dc572350b5b49f3cc0d6b927c3f10c571de5abf374479123854b44cad2d4f32af0b35c9408f70d545e3393e2d3253854d013478ce4fd54d6e9)
(k 0x3fcc549c21cd4f30ad7f96a929c3073a4a5a16298e13149f42e4a7f881d2d133fd0b4fdd214b89a24b522698c2c83bfd26711c24f9a2498f2568aba7ce70c50740d6a0935ad5c954c6168d)))
(b 76
(b 192
(k 0x15533a3c6b4d4d1374bf0ee6e848eaedd41e6ac299a5d9365fa5c3366afd)
(k 0x52d5a28a9f2a49b4c97626a54a5caf15dba3799b7d113888a94c97e11ea96693624654a5dba9315ef51574ba222969740cfd26d9b55))
(b 94
(k 0x19a9b264c542c89aaa6b05b6e86ed559119a6ea264fda486157add54995a4bec4d2f35ba52d0dd4b4864d8ae47afc11d9a359328597e6895a54854a24ad335ba93)
(b 106
(b 92
(k 0x11d9ae910321a5e4ca9685c94bf1551ed1f1d152107aea3d4b6697f350a911c8942d23ada62dd)
(k 0xa95546b2d9367aba41aeab3547441e6a2d30d113abc8c75748471d50342c8395262a166b26e4a43))
(k 0xd735)))))
(b 208
(b 94
(k 0x1cf1d0863592d73cd4e917d859ce7b4345f458a6e932e50d9aa3351035c34e79aa4a19ae75897e748f73d)
(k 0x499564d99c24da29e9360a62dd558e24ce914d3d88a2c26755338f6929332fd17639622aa732fcb19ebf551))
(b 181
(k 0x2870b434478c215a8f11c6749889ce52f4f5435450b359baaf26ead9529f9a683c7458a8a74889a4e6a4b5553bd459ec449eaaafd)
(b 91
(b 166
(k 0x49d513752f4d451e26819de44e5e33a6b3d)
(k 0x12344d2f41cbf374cd06b919a677a16449baaf13d4da0e91926374992fd2e0a7252fc9b24cdd57c74aaa5a3a53539d5533857cccb53741367396a4a9aa0ee7478b10439cd62458cf2d4d5552be7b11))
(k 0x9fcbd434952727e27b2f779831d13d7795260c450b))))))
(b 162
(b 179
(b 190
(b 207
(k 0xe914d92a3ac2ad2a8a46939fa9f28c2253e5ab4451a4acf88ec2ad2ad839c94a3549faad)
(k 0x5165e2c95a939026689d24d6313a45ba4a354a478b0ad9288b74a5a2bc9349cd124aa338828d3e8940cb528ad1113274ed6c57d52b1a8a29a8b1cc932fd95514a34f4dd476af2b))
(b 160
(k 0x28d434dd272d421caf266b658a325d99a08993cbd075a8932bd234dcb157dde9152c52d527e96a83aae48851d45de61ab423aa2a25465f962d1)
(b 200
(k 0x245e6b12acad22c2c5faaf19c2355a4c95654b0cd11315a68261a321af57544c3465458e80eedda6c9d1d3cd254bdfaa3)
(k 0x73125a0a3a54a8ce92fc9323cb12bccd12551a9a24ac72a54b2d4ad3bd86534a37e8772d4ef31c48b34ad8ed1c2350d5450748d394c5865795a68a5a2b63a29695c94b55b551475fae7))))
(b 171
(b 190
(k 0x18abfb6c94ab28c22e4a548de7ea727697e83ab42064a76aec28dba15edd28e4a9ca0e76d1491879d6d52838eacd)
(k 0x51a1e4aa69da93a7296a2f4121ab2932a287328d456e9da5fb0c534e730c9192a32519ba8bbf473a8a9287f6697e05357c943fafd4d1a23ba86a2a8e7b1d))
(b 173
(k 0x52d86a39de95a4657c9531464fd14b56a5e689ce91a86f14b4276b695946a19e329)
(b 190
k0
(b 176
(k 0xc17884598651a3437962fd305ce66c9c33672ef28e09949b0ca324afd738c328cfd4dccf35e7b2b0fd3c65e929192c51da68e9495868b9514f48b37470af68ccbd4723)
(k 0x2731748de28ebbd5b51d513cd2739d2b))))))
(b 156
(b 190
(b 171
(b 88
(k 0x56cc45ca35432eca1b4ccd077aa92e23d696ea725da6c32ad256976a9)
(k 0x5db850b4f49b04cd355b50d86465524bc4c4b8b950c9b3fafc24d5e4ba86a6850d5f453f8c31fcaf1dd0d24d36dd048cd6af5483ceef5b2d54b464fecd))
(k 0x19b233cc55d6a86c4d334ac37672b7a6691c2cd328652d0b4e53697a6238a1a8c89fc5d434bd526085364e9ca6c1ad0ba596a4491ea93452330626ff))
(b 160
(b 179
(k 0x61d4617254c527049d45de85a4e913ccd10abb5d5377a4f19)
(k 0x88b35174bd31494465228b97e569a269a467fa970709ca652f3355b8ba4e7f9414655191c3415e54d2d279284ce73171fc4e5874b49d32918974457f0b))
(b 178
(k 0x1134acef0dd4999a89857a64cd2fd133460f33434272af89a1a435ba5f9730b)
(b 118
(k 0x385332b44f69b0305cd4eb240d1363a7a6ec2c3fe7a89a0eac8376675985c6433a725455949d3242e266e9039ea5f0d)
(k 0x1ae8c9bb0b3fc42dae9a8fe9c89cc5e1a9883fa7b033fd0b09cc1e669ecd632af)))))
(b 144
(b 166
(k 0x1353fc9582c62e86bfc1fd629a8ce1373bd3547139e85aa8d2394c9c9e82fd8e949dcb9a6a230309f49cad5f8a0c4d1d51a228c8799fd19588a344c914a66b33)
(b 178
(b 171
(k 0x4a47f27c8f0cd3f9364eafc6312e3fac4a903fcb54d999364954d94a4c24d5a3f8cab49368ca8c4d86b3452924cd73996207149cc49b2a546146d14f5192d32948ca935cff45)
(k 0x5341fdce0d151d14b1464bf4d666ff4a50d))
(k 0x14d49ca493a668c89355d394ce530b14661a5a768c304da5ea23b9db2928e070d)))
(b 171
(b 176
(k 0x2c672688b7114754d49476a269ea5a9282ed26ed44c8b4958ec315163ad28ca8c25e5a63a4a299466892d4e5255dad329)
(b 184
(k 0xbf68d14fd17ec74e53d)
(k 0x1769493639b0c9745cbf2c47f13d399da5d98efd13d39a520cf393b52624cbf688e7252bf0abb2a4d1e6b82bee776a9a5f9fc9758c445a5625b4bb4cd294642ee5ac728dfb25)))
(b 159
(b 176
(k 0x51b45254e52d0d151cf48ba5a6194678a7a1ae4fd2cc36386babcfd4649728d6299116589364b91e4993e48b345464a4996296a72574c74b48f2c430cd73928e1608ed4512a32c5354e5a313)
(b 166
(k 0x15d4e462ac45a64a8ea26146c12c632c7)
(k 0x3451345cb1056d45392c64a18f5123cb14e6328ea8a465a30714b576265f9a29e962494994f6730b05ca6d3d214d796857c1d0b35d3d5894678824e6aa32e50b4f5a311)))
(k 0x66cb49ca6276a3a68a7a94a3288a5b0b0566528f969a24a5334e54531cb17697ea5c1c135adcb52b345252c54552e0e9384caeccd3b458a1645ce4d1789470d))))))),
(b 112
(b 180
(b 114
(b 115
(k 0x7ba748123491254555dcf351c3de332f0f74fa0a3f87fcec7f4a81ccdd225f13e112453dd560c6b54e9e2fb04ea0489234f72484ea0d230d)
(k 0x928d5aa46558f6e729491254a90814e94a9192a5492339d22829ee8504927d1213a9f409ee3f87bc8c59275572049543522cf))
(b 126
(b 178
(k 0x44922972cca15343fd425796a4892e7f0814192a27eb3448571789edad355442070650d554d3f922a3)
(k 0x25c59946a1194b924429b0f4e9226782d57a40a8c1ed6aa1244fe55d4429abd4e9427b9662ae31a84973f95741142228fe44aae11297275ee5c92a26e91cbc9555d22af))
(b 108
(k 0x25cbd0a35aa8228d4254ad221ebd3dc14d6936d6a4e99ea3a89bc9110f3fc918897c1ed1a429424890525c952457aaf08d1ec8139d6a4a90a5095110a3a8f64710a3a9025f5e84e8bd5117d229f)
(b 178
(k 0x39cb32a4812842f4b511d46549bc2d5465e851ad4a13c6a27f2445e979205254f4f151a822f0ff3f9ee738aba250f2557a4890a5f)
(k 0x43c929d2a41d4815a9527f9424893aa3054ad57a50a267ba464d54d7f9221579bcbde27f0bda694248952284bd2acff41)))))
(b 126
(b 100
(k 0x9ea0c43e7a43e6a29d752508187cb415e7a2f0d1c753d20d35a8a4a284ef3eeea204a12250336e5a7f)
(k 0xa138d1d4b49d36cef40c5b0febf244f705361ebd39ccf249ee48ac4739de5e99e1fc913de0678a5a13a59d34851fd0b3c61f35282bc9e2739f688a5b25))
(b 114
(k 0x244bd17b0f39ccf4cc5ebed0313d4357a4e99eb109567a4e87a164282c55d8792503244f75ecd50507b8296213b052c4871fc952457a529532d)
(k 0x29abd0811790e85a8d41414911ec7710217a553d92209d2a9dd4688a7c28e5a679ee48a6619f1147d0b39e062844a9024693abd16ca92161e4352f55d1143c21f4d51a222d8be7ba05f751))))
(b 97
(b 180
(b 182
(b 114
(k 0x27d32672c49b18c831fcfb33c42e1a899f72f2cd2316b2ccce7d99ef7)
(k 0x535ad20c3f51b4421f515e96a534e9599fc2a2b55182667f3db446b5e9565483dd6a5ea8c9158a7c9b09b519924c88e6796628c42d4244a9a7b33c71254992c5a2af))
(b 172
(k 0x24e85b1c6f2c485abc9109ab1d41b4a7c589eea0a9a57c84b5a162f53e7da4657922bb)
(b 91
k0
(b 177
(b 115
(k 0x2ed0b28c9f13baaa7a97a8294a26d11a2518544ff6b44d81a6aaa2b03fb1e4e5892e518a697e7f1bcbb25da3692d637b0210d76b0a4288868d3483444bb3fa8335)
(k 0x48d525b1b50b344899425493e4098f4d4ec5a952639fc3896a4196244c3f8f6a126663a05a2a3))
(b 213
(k 0x89a643fb1cd133c18f0ba893e41a420fec72cda2a30a89953e27c7f68a425d9411fc652ee6abd)
(k 0x2d70b54535044bde769aa9a3de9628535206675f1512ecfe57a42d18b0bde8207f639625e8d641d353b2bc90ac2a8a8289bdcbbb4a5b27))))))
(b 156
(b 175
(b 213
(k 0x30d332523fa9e95925485febd44c9148c2c552488474852b6044f64ebb5ea2705)
(k 0x95c3c4157a90a3e48a268ca4692a677f24e76aa228236af61e92a3299dac1770543d7a588831fd4289a46a91359385ed2cb1908b6d465a121b9a85633452387868af4af2ccbb2c49130e332f))
(b 182
(k 0xfb3c41ed6a7d9860ab48b0d9e509621fc8927cbb484c359845aec6b30d332852111c1dcfe4588e33a6a9f2c57b2f)
(b 177
(b 115
(k 0x1294f66b4b284b126a164c34ee3e789139e8a8d5c672a433aee532703dcf4fe96a6a22c4f27c4ce6278a7a7fa688b13c9f1ec53576a0ad29aa7ab098e7f25e52d1)
(k 0x2843c6269993240c9c2cd864ca7c833ec28942d1))
(k 0x1aeba9f15597aae16fa6af5d6afa6ed1484bea6a14d3fcccf1758c74a5c690a472714b4d63e1773d31c7748425642b591250a2648c7cb5bee4f05))))
(b 177
(b 126
(k 0x1163faec732cc1fe5abf14d24a7ab105899e9a3984fa0e52151a6a0cff352bc8e8fe2a3574854d4ceaa8c855e4355465110289d57a509027f9a8a12d4ab90297b02279334f62290af65aa3)
(k 0x2aea34a66abd3ec49cfb96a6c6b02f506a5abb352c8d65faed052a210508ce2a90d2bd4ce4e20ca3415425f8d6c710b5994626a37544971cc4fc150b09f5aa8d7ab1))
(b 165
(k 0x772ed690a6c9d3f2138c2f40ef2d5e8faa326da2242c930c99a42bd418c6598bd5d84ccbd4f93657a8cbb58a0b19)
(k 0x559eec72ece32c49ec14e746485aaa162b331e6a1630b829c68cc84519ce18f5785a5f2d)))))
(b 152
(b 156
(k 0x44d8e9f2a254a0687a3e9ea0a8c89393e7f4658690accb92c4bb33c9109ea2694b45664ba0a81a4248a325882aed199c4c39a6a61a5e7fc3d2540d3ebd)
(b 186
(k 0x92aa4b52c4fb33c1ef033998e1a2b322c9749506829761230325d62bd0ab9d4775a9725e8ff6399e1f67bad562a3)
(k 0x13e8799cfb10f4fa8ccfa8ac47f25ca9324c3051a8531a8a06a0935414a32c4a94fb1c0f187cd50658a0a7d986bb013ef781ccd1355c892ed2d0739a9627f9e30f5e9b6d1)))
(b 157
(b 156
(k 0x193132a505186c724525048ae4a94c535898b0abe3292bc50311961a0a81952cf18609f346674d0d14fca505879fe044a7d3d4d666d1054d34ff274162692a06252d13c4bb414c32c632bd)
(k 0x465e29aaec44cf15eb4525414b109aaa58eaea5a589a21a33560cb108931de241aba96962a30c778a5a5dca4c34157b0f028e672d26d5d2ee228298e27e4b03))
(b 167
(b 82
(b 180
(b 121
(k 0x4dc20543332644c942db17a419a22ca662cc5064ebd2153f7ba2427d7a599d20cb4d2ad815052563b34175522d4a92054610254d35329b)
(b 115
(k 0x68a249520c4c9564192a4b97c93aae79a82aa93eb0844a8c9568acc3dda2abaee4fc0d1b5e642a843350a33557508da4a8ca75)
(b 103
(k 0x26d46b929a7485eb310a8593e15f2f93641a5291e452da8a82c72269190a7ba16bb)
(k 0x752d4892e42334d5d9669193e3aa6468a84173915a536024a853641ae4b51d4bf2cc53a88a1204892bc95264c72fda2a3))))
(b 156
(b 175
(k 0x890abb0d2593a64972e497a9635a1e68889346aebd2aea886a918b2a915296a820bd22c9d4b4ce5ea1)
(k 0x151127999519ac4d235052d40c0bdb0c9e9a8190f68ca4e741413ecf04fd2d7b2916d3597844af4c32a5e319))
(k 0x11d093b1c9b36cc928c7d286a3352fd5549503078cbd7a5095e6da060a6e733d2792aead141443d3351a525499e739762a31131e072d)))
(b 180
(b 100
(k 0x15d5e9b13cc7151638a65988e9f15555c9e5985e90d3e0f6c91b55e96855e769bd5622d1)
(b 106
(k 0xd74d19d054642f4d62d8a69f132bb3ccf7035d3566739597ba6c5a4a63da32948b6d1)
(k 0x4f97a5d98e5f99cab2e485254a11e45b1ee4185f16d3e439564daa41565f63906889a24142f906f73457a5f97297)))
(k 0x24e8554b1cb3324d12bc26abb5e98e579514b52131d465fc3c94919325e25498e15ea14ccd14b5578599e73a0a46449e16689b53528452e3293a6a85ca485c157ae9)))
(k 0xfb48427e4a28d212a55667b1caf14142d4f46696166a90bb67a8223eab4aed6a590289af64ee917657922152bd5e49f5a992909460bebd16ca325d9e2a41fd524f922bb3268315))))))⟩,
⟨(b 159
(b 91
(b 162
(b 187
(k 0xa3a9d8347d2f2fda10a35f95a514144be2282b9c28ea31c9ce8f8e23954a548b59b55b1315628cab0b6a72b4a9a89a299)
(k 0x2a72504cd7d5b98c5c893044382a51280d1c1c54656d7ca598c4c54d474661a9fc6c3dcc2c199a898a73048944ed619aab29c99afa2f1f10a24c8f1131ca8c6714e5aa66be528a7609532f))
(b 117
(k 0x97529269914c8b2dcbf504a70d54154a11529d05194154e8f)
(b 187
(k 0x15ab72fca32aca91115055a5193272a62a71150c7412a54e8f)
(k 0x17c23e1a88946a73a424c6b1de024e5155389ac554151539479d3051468aa22425393451553b8c1d5462f8519d55f29e6272a7229cbf294a98891ed5))))
(b 95
(b 187
(k 0x4c48f0677a9aa419528883388cc3479133fc7557c642c8b63694682c2c5791e7a91271ab4166a37ab441b475466925195e418af16ca90874795e889b55a494af28da2a7)
(b 179
(k 0xa4a6ad5454e90f58c9827ea8288a0cae9827294e2a47319c897ac0429e96479ea44ab40c2f551b442aeaf3054b6aa0b0b)
(k 0x232ab9c67f98272880b5430e5e8bc64e32b4c238ccc8fa1288a667faa624b0516ad585b9c539ea6aa5e80a368f84d60b2f3d51f38cea1aa53c5dfecd)))
(b 103
(b 102
(k 0x1eb0128ca591e60c2caf0f6898d2449ea4382897c872bd1543646ad)
(k 0x63c641ee32d54050542cad3fc1c501309fe52cff44d2323cf556a1693029c2cad829ea146ad4050b1f48f89a240619aa0e2682a02c1))
(b 111
(b 102
(k 0x3ac24792b4282f742adc47a828c8837a96c8c89ca3c854560a6aabc18512229663d9260618ca16f739ceaa3)
(k 0x1ea8f2bcff38cd52148720cc32dcad1ea47a0a568f74651711523e6aa9a2e9fa265bc155e61a4c4560a8983ea4c8711daa7181156f134bc6f1d5057a99aa3))
(k 0x53c649325ce328cd5101539aa479ea33906a515671883454a9a463092e86c148aa22479eb175394610957a6a47c142634f8ba7eff1c4e33d40e66b2349ab489)))))
(b 123
(b 167
(b 103
(k 0x579ed125d79c5449c04e935483106990a73d9aa809d27a916ad)
(k 0x41a84a32d4811d4932644c8eaab047a24858a9f674a024cabce3051a9d32478fa15e8f3a50129ca33d512b3098c5d3541cc6599c69f88f38cf5919faad))
(b 162
(k 0x54d0123e08dafad54b9781d556b52a64ef709153926548a919e9628d012451313075464a386c6c2657e558998ca268b8a32aca72a52214e8ba647928d5b23)
(b 132
(k 0x8da948f1e523264911238da0248a8422f07264c6389c6ad28c2126f518beb510d8d89e2f9d284a0288aa43cc75294852b5172662a1d51b1f4a12947983833a249991849ab552af)
(b 152
(k 0x49b1c45622a7)
(b 172
(k 0x56d2cb546d111353a62a849152a602af2321197ba368f8a9222a51b809d28911549d135a9ce9188abccada58ad4550150636a7)
(k 0x236a9494a32a29887b98d5f151437d9ca2b4a3849563cd5150ca1c45170a979932af2ae2b23))))))
(b 155
(b 162
(k 0x296db7fadd1346c15b518da45012a282a026885baaca33e85696ca34554eb52463f5134fd530afd5d11c29fb2356a5e8d8559876b14e7ea7f133fd1b80909444ff44d1b305a299)
(b 132
(k 0x11b46a0a2dca725c4d56a56a17418a9bc3054272852616bf8a9d251a3d0114252d1b23d5a608619468a9265393c995acc41c50e3496e46846c7d1314e89a5f1546d6a13129ab50123532af)
(b 167
(k 0x2730b4151d4451b2025697e2675f48cfd4fd325b94f15)
(b 172
(k 0x11b4695a899822ac932dca72ccaf85c2423d6a8da462aea4a3ca785c54a193aa58af2753985982e910b5b9325992e2d6228d91520e8aad53f46d5f01)
(k 0x22b0b46c08d91a84b584891809ca2af0b46d231b4a34454b4a4f78aadc0a70b394e9405421daab29cb75a853c2cd144461c0532c1)))))
(b 163
(b 103
(b 162
(k 0x4bedf192253f29c1834989a9697a3e8294f27049b1e264394f01)
(k 0x85b1c5451942d1e6dc6c8c844c9d0b4c51b4bd3f50e0a2bdaaada4709049b1cca0a68f609b657849b1ca32bc8314d4342ced44840b1caf6a8113132ebcc832af0b3554f1514e07363cc511829ab01))
(b 111
(b 162
(k 0xde5991e9d24c515013eaac49c7a5b8ea558449f5a249a8c1a2895196e6da02a7)
(b 132
(k 0xa141ca329c44d0944546143389d46744d5f1538cc1)
(k 0xb734424e322cd1b44d0b156c182c24e53fc57859cc60a5bc04e306f718be55a2282818632a33051e1f4ff05344a025bc155e5255717c82c45014cc8f063518f642d041ee327fa2642abd4f15)))
(b 167
(k 0x5fbd51b4045797e5bd3f28e2640a6715)
(k 0x1f7193d41a62a7a88bd6e4611e391745960c6c851c48a9155ba02389262bdaa0a639354d160c2ce31237992241a1263a028c9ea719a21464298c3450ae3234af5b85b94d8289))))
(b 167
(b 99
(b 103
(k 0x29cdb3a4d546cc73d50108f24c6f82834b54891848b1b626ad)
(b 180
(k 0xb5c4cbf41517226af9d28ba0299934fd326a19f689a668dbcc28d32828f2999fa8ba043eca6558af829325f9fa68a2f23)
(k 0x1b7071447d24ce3504c13f423d7e499825598657ba4126bf2dcaf30e630102ed6d6e4c9f6978a368824e26e33ed072fcfd56a02f5)))
(b 103
(k 0x6956c8d89fbd55a79a2a80a8697a052742c4548a91f0556a16979eb2311e08956c9dd2a59e660a1653822636f33a4fd24f0b48d3f8aa220a3a6c9c52e2e9bab5ea4d5172bc894460313)
(k 0xa385c1c9903ed3ab338d07a1a5e7e98411f1542d530e88a8dc4c55860aac3d345328b96e226f53ed2f23cd554d4681)))
(b 179
(b 162
(b 91
(k 0x4cb8d1b11b2e9329ba5e5598c7105d43aa41855a5498281)
(k 0xce893049d2dc345465596e492b41128112546539266095b6b1c65b982395071c53b5315a4c89bd348954d014094b839017285bd8e5e8d98428d061468924d5a47956a9))
(b 132
(k 0xad2dca71bd4124d1104255287205119887e14138c551137a8c389522a512508faaf)
(b 117
(k 0x2cd1117c48a9c832acd11152da0a48a3ce9)
(k 0x2062a80bf5310af8a8748d67b24d154c4774048344449a2a8f4e831c549153c64478a942cf384a7e83a3648854a63278096e113352dca74fcf33a62b0522a1e67754d1734612e3))))
(k 0x4544554e61b04fb50d4b0a357922479d24cc6441ca3289526093228c9938b54262632a4c148823caf3d91b731a499508379c48f29cd54068705))))))),
(b 175
(b 144
(b 103
(b 97
(k 0x48cf689ab4c714291be50306f2cd42638db918b2a9aff89ba41fc830b8509fc6b27caf598db40d8e4d86da0d033dcd41fca64f98e8991a4b8c64d8db1c51340cf705)
(k 0x43c7144c9b36c36d2a639372344408756b5d115a87fab5b64155e42b6490a1e4d96a3d922c140c0f242c147e0db82c8cf68898e1236da44791ed46a7))
(b 111
(b 97
(b 213
(k 0x7b36caf4a50d28c4ca45054dc3fa1a6d8d28294657c4c21c8a468d2a1)
(k 0x1ec71244a33fd2d28415ed94890a348c223257c1c851646989813ceaa32cd436d40d3313256a42ed059ab4a32ca661475d284532147b97953405cb41))
(k 0x12b3fd42b30ea60a8cad0d760828dcad7222db22c4cabdb250a444d9fe85))
(b 137
k0
(b 119
(k 0x143331034c9b64a8d25294212382b3c44523218f257a8d22a710f5799e4d95a428d29b8691de0610ebf1a4850774ab3c7f50a7471)
(k 0x1a4b329c3ce6a5794e88a14a322cc10a0cccfe63946569b6294c129ca3ab99e790ad4396617f394bd218b8ea0a2ad5042ccb2cf6d8ad14d3d4bd134cc7f1c4d29d)))))
(b 134
(b 103
(k 0x74a745db6505184b7404910c71fdfea140c26e060a691404195229b1214052d48e06834c83fa6c9f2958ec1)
(b 111
(b 97
(k 0x20c489432d4346b2ed254140a151cb4b73b957494d6729365fc244f5061ee0a8796e50967011297f95a82982508771fd66e9)
(k 0x60cd60274a64ad4652d414b71069696f110fe8528caf101569827493613f0120c90a5a9b6c94679))
(b 99
(k 0xabadd21034d8cb782983013944853a63828d0e9d216122cc79214c1252639669d74bfd03)
(k 0x10339d012ed054b4853fc1a5d29d3044056e90a8291a0a414992dd8220684b65234b5050bb3d8a673b05de91))))
(b 146
(b 102
(b 172
(k 0xa9244206fb6da1b2d214a3394e7284284f29b9ce091b1cc4bb49d5e40ca31ec6b3956f49d3b01)
(k 0x16d0d4b48b0a1b2afcc720680aba63a32152fb33ca126469b1e5b2501bd234122281c3d3180aa2a3))
(k 0x92ce492a6a39c5f8283c97d47013fcc71dd512ec284a99685aa06489cf05575394957626b0f6394626e3da0ca308e359ce559760a350cad6f5442555cbb3bc150d31e029d))
(b 137
(k 0x699f75d49d0f0bb9ad441ce7bb6a532109120dce42821b9d3a548d34a50309b988f682b9e6b01)
(k 0x42a84235226795248cfb5e48b1172942837952a159adc2bd0a489f609b36a849156820e26a121566cb1132455a90a5ea58c27d90a6399e548599ada61666d145412546912f55b3d072a5429d)))))
(b 103
(b 187
(b 165
(k 0x53aa2719258ca6a24a395bb6ce949c29d367a84f8a6a72144950a7f2ace96db1513135639b6ef3640fa6394e51b8c836d80a63594e8520e4a59b6dead3)
(b 120
(k 0xfadb374495be6e8a756a0b033cd13029d3ee36db4c6094eef)
(k 0x819baa73fcd72ccd934c40d4e569be6b9b26996674c7c146a737db66b82a3036dc14994bd217a9051ccf34f47194e7a93ac540dbacf)))
(b 171
(b 205
(b 120
(k 0x374263012ecc23593ee308d27ca36da9c809c6c2aea6e8c67c9d29aa7413d6fa0d0528602c1)
(k 0x6dc041bdc67aa5236d3a65ab4993745ba526eacc1eb656d9c636cf54dd39829d2fb3044d89b946db5396e6b9420a76d9ea57c14e94e87ac0582cf))
(b 181
(k 0x4e966990834f53a6f9aead0a714ea5ab4f2599324ec7d1108737cdb4e9c65b9fecf)
(k 0x26a4ec05192b41054d58f91154af2489d599469cca511088c3dc65380d27b82b6d3a60b3c315b630892bd53a63982fb)))
(b 179
(b 205
(k 0x364106f56c94e3093a80ab4bb484533a4405b27aa42b334c465ba7aa4a69a42809d2fb33cc70f56f9012b5b26596e59a0a749f6ef)
(k 0xe94d4879fe5695e67cf46c843d8ed73753a698e99aa13293bc445ea749469a9de6998f1f26a4e95efb))
(k 0xa78bb3c31c91366c71f063cd5be38bec1e656d4dba0e9a9a7add29d63679171b687a43534bc97a8652ff0bb7d98e8789f414b3364e928e76d3))))
(b 97
(b 155
(b 187
(k 0x74a4521414af2fc9b09972b7c1d2a13c8b2db364c5)
(b 193
(k 0x52e0ae939527105359ca6ca4f013fd390d94f9b60dba0977253a64e628a0ad53b36ca133cc5132b7cae02f5)
(k 0x9cb7cfb484132a332dbe2c6609cadf8296f011fe82ba42f71f40d1348483c9c41c068220299204d3254e59598a13d6f90674a6576f5)))
(b 131
(k 0x2766cc7d332644289283a5e87a2eada3e919014bd1751d233c90623f2b5ad4752d030837aa0687a6a71a0a74cec20dbf234ca66c7)
(b 119
(k 0x24a67bd53928c5da3e7d82ee47254159f03394ff4044cd4247c94aa69db3c494cc993ecaf51e064285693e3dc7c7d215410a1178a68792256a063bb3e46dd)
(b 111
(b 179
(k 0x4cc2b4c25093299a0f6b36c9112147d6b568e242a668382cab4f5405661b2ad3d535404d113e6d9eb077dcec3d4b38fa66429332f)
(k 0x3753b4a441cdd45d5a0517aab63e999ca0f56cc1cbb164e54ddf703))
(k 0x242db48cb34ccdd4bc3453d2b5ba6b8d2c715a1ba9b9d6469383467a90b750f49e5ecf)))))
(b 91
(b 155
(b 187
(k 0xc195c245bba4a7344c5105569be5d882aed329098a0a6790e2978c253b15b6f503dc14a337dea749ae609b2ef)
(k 0x394cb3a4b735ca8aae939de285ae88893b14b53bdb6f509ab9602202ef202418f638a226bad5ead9))
(k 0xf54bcdb4cd3b4ac0ba3ab7646c51b6d335c2472f35cd97abbc7a845b6caf89a666b89ba9d23365de50a56ad0f543c7a9254dc9f18d4e97b6d2104da554e97b7646cf))
(b 85
(b 187
(k 0x27cef1fc751b60799fe66dd37ce73d52926cad2729ea66db7fa84d90fb295b614ebb3d532d30bb7d814df72505acfa7394e4a67c15ea90865becb7749461dc9b4e4bb6f86dbd4e32b5bac5)
(k 0x28cb31fccb0ad9496aff2dc99bbcd90596c94659b4cc5))
(k 0x3752914b8fa66679fec5364b32d40d92ced71f5a8adb64ff3155a4cc0cef31c202992858ed3))))))⟩⟩,
⟨⟨(b 120
(b 162
(b 188
(k 0x10f651fd29504fd6047e91680cc4d7094aca5b536da7ea7c8094a732a42762687853b466227dae93182305013c552879deb38ba83)
(k 0x60c0413ae73c6024fa520a8cb53e87aa48b21c75254b9286ca830a179a1a93a1e549a27894151d653c4a94c60293))
(b 168
(b 117
(b 196
(k 0x21f5521c7f494a0844cc22f508e2218fa3c93a4f8a3c4d0f54a0c0e6a1559a6988f25e889d1d5293)
(k 0x126734dc5b10d4712d559a65e8714955524d0d4865e53d9420e1e90bc496a4afd07f5594a2994e4f86621844ce6ab27ca7294792a49d49821952992caa116d2521c9d27d0741))
(k 0x2a4d3419a29d2ca9a93aa0902505355095278a4c989354fd31514533faca3a936143412162ca0638aa49b4994eff))
(b 176
(k 0x49bec39a06789d6539a6919fb273bc48cef2a5d70b04e952831d4993be1e27c549fa9ca5a7da0d8335)
(k 0x20d0f2a4a73bc12694a84992a4152c124d0631cd4ab906499532587bc413b2740d0689a167782853a0c32f28481255392e5065dc3e6afd))))
(b 160
(b 162
(b 84
(b 103
(k 0x465011ed1f3ec4951f8c93a62a64233539ba4a97a46a19454964271)
(k 0x912d448cce3d9fa4848111ce269a74b925455aca7ea849da468b9de1fc9d1478c98a8f93a61a990155d1b47c9d6490f34dd63bc7f304710efb2a8b219788cc0477c953947dfa99))
(b 92
(k 0xeb113aba1a87a4a9084f59482a2686bad213268b272a42ec76262a1a5e48d94a6338d7190a14e6ca6497ec2952a2a0a192535158192819d931346e6301)
(b 116
(k 0x77a9d0105348889cc602689fc8b)
(k 0x12789cc46261a2da9cd102a6036d5388b2f4132478092262abcb90fe239fac0a8aa7299af252ecab03aa64bd28491938c26494e5483fa84ab29cbb12353aa58a2ae8da429d43d1749e0305))))
(b 168
(b 172
(k 0x1c56f24c7d49c0e2971f6de1fc935094e2169d1ac753fca7514c993cc424d425db4c49dfe9b824d433789a7643d13739721133ba6636c1)
(b 167
(k 0x50cc4bf4d521514285269097273b0426e714197aa9)
(k 0x4c4e290a4c226a146d0628a9c94f114d52149a4ac114e1424ea6471419965782a6ef90b055958cd34fd5d5552746d3149c64152a792851556c12d4a92e50634d3949527444a949c3cbf)))
(b 126
(k 0x28532838c9fefb0f612591a9c20e525c9ce5092ec14c9a70f)
(b 114
(k 0x991c61e779fe226ef089c64914c9a70f60a0c60a1e93a8a8dc148ca1a7d9822733549d45879fe829e693)
(k 0x126a91524ec3cb93bc06155d4d324993a6492e1354cc3ccf54b048c84ca172347cc5245de7fa1a17e85a467ea653787854c3d27a28a908387a0a91a8a629269923292a6ebaa8a62a0a739ee42a7)))))
(b 115
(b 162
(b 172
(k 0x2a49f329aca13052109f7e9324993a609a65594c1513a8ceaf9893a809ae2649d23493559dc40982468c27e95222c7724d3abb)
(k 0x4067b0d47d174a5650febf2742831f818a189a2e2edfe6b8e780a1a933f4399454a4d6459267784e9ed293b83aa5499274505827ea84a725))
(b 168
(b 117
(k 0x9bd445308d2a49f86888d5535509cd1909baacee4da8a07b90a7473445cf0507b13c73a092e97a2212e9f26c7311cbbb295293)
(k 0x4de4e50829a852714226f513b8f6fd5a4a934d3b05152099d6eca9b4993119c1d4e65fcf4a91ecfeff))
(b 172
(k 0x54b154327d0b0a14e9264fbec28493305f7210ee609260c148a4ca907724e9a949527ea7606bb)
(k 0x544bb24cd10733465a92a8a4e89b3061a495358c9fafb05368abb86a7a2842a4bf8893149a6cfd126bb1de5b03))))
(b 125
(b 162
(b 103
(k 0x105a2a422da9d011de80a829e8e694a4283)
(k 0x2472996a7a9d4147b254fd1cc0ee9d4c8d64a8a29dd225d926af2e4186460ef75d45274bd1f0a3231de81985324a86d234fd1fc5528a82a9a7ea75026551f20d22a7))
(b 168
(k 0x12654a9c9b3f41cefd4e9530520a4c9265c8e6388f24f820d22b94351324d52c1)
(b 172
(k 0x11d2114540a42054c7e9a489ce90a4f4525d0b81a9c579f6123513ed3a4f926bb)
(k 0x10309b24c8386a7a76a4a7ebad2134420d527d9de4f9a2799fac1085a4cf3969da0a2c46caa6c0ca2aca62aa2ef869faa7))))
(b 155
(b 168
(b 117
(k 0xa6a1254bb24c1a48d55849b256a5399c4e91a4a9227b0e67f9262ae6a648898f69327d35236189a69093e3da0c2997273a092b43d314452512b4f6ef1b44e0a99)
(k 0x16a4e9c4a726c12653b4eca988e6093b2a7a9b8889d24c532fc7328682262939ac3c0ce831ecbf49682b283dc95faf51453f9264bd365fa6aff13a44d2b46dea2269b94f3181875264931fd4305))
(b 162
(k 0x20c29e8a49907273149f142106b524d325794e262af29cc129843dd67ea9cf7250e25594e2422991cd74f97626e3d94f312549f485452acbb3f58b05)
(k 0x674961e81b44ed051536eb1324fb06067dc34fd013ac52460660d45765084dd452914e609ee4305)))
(b 165
(b 80
(k 0xaf2ca6084c5275987a327ec04d74a428b2981a5e7ebd42a52654d21119a69a693d154e2a63b95f3180862abd764c5453f460aec29d8aa97a9af05)
(b 172
(k 0x4b51aa2a9cc127c274c133aec29cbb4fa8a98a7af50a75092701)
(k 0x49b4622539254d49d24e030f1355fbfc2857e9ea1a80a6a929fa203254d49f60cb413b0d4a49f35d06498a720e4b192caa2829c8cfd1fe4af5)))
(k 0x50bfd0504e5269b8897629dfb033b4d148414f119697668a6aef0d346e1e50824d433134d1b82a1b01))))))),
(b 155
(b 168
(b 106
(k 0xff0369fcfa3895a53a64b32349d2f4468ea778fa7fa0e4e8751fc8d275073d8266aed524c9d3fe2a59ad44f6627f8a7d5e2a3da12a1)
(b 82
(b 97
(k 0x1565398e5992c1dd7a5a9cc98ba4bf)
(k 0x8593eb5063a855629c9f5ad1c913fc31d565aa6259cd40f69f5a96e5f9e41dd3e4a5563284fc7cab2cd355a925455297faf460986207312ccef455355a88a97dff11))
(b 98
(k 0x13577b54bd454454bd5a94246adcb30b33588e8aa74a703e9ccb314d6a166299cc5b4c87b15729a52734257ac1)
(k 0x50adc9913556a5ca709d559665388aaacad30460a74bd2cd2e5ac842f4e64994e598265574727586f504cb056649a2a53835c54c12cd2f11))))
(b 175
(b 156
(k 0x47d84ff35509059c264623e528aa7c2b61276877a4cd59cabc2d4a12460ea695e11e7f2b62a94d0453e2a91aae6a82ca84992458277847ad44fa84aba460f21)
(k 0x212989dec1535072bc4eaf2849aa81a6b151312f8e6a088a9aa8f304a0a627f9a83ac552b40d5e1547148cbd26491234b31432c87b2460e97a742cc972cb0642dd))
(b 112
(k 0x3550946d153bc7702faad7a518fa3c93a0a391a5f2b46d4253873525155a966f5)
(b 105
(k 0xb33a5073d52b0eaef3fc264e2499de7a9864091541d3a7fcec25caf6a9269593b4acfb44e2a9fa0629d664ad133a475779ff5f2424c94e4995e284ef2650755dd28d845cfc9129c9328deb23)
(b 98
(k 0x1332bab96a66a06730c19296a478d64e9ab49094bfcef5e9422ae97c7d135a8b5235152cca09fd130779b57a5ab05299a8409823293abd244ef0fe5e83a9fc9d1e4f647922b5a1ba4a7)
(k 0x9d08f1fe82ab08f4cabca3093579aa4bdba20ee93351e2f8eeb50b551a568d9827781fdaaab28c773066a9129cf5))))))
(b 115
(b 167
(b 180
(k 0x50c17ec24b93e16af357a43014248f13b4f89da86891d50723d5e19a9d8a69f48d0b3fba4a3)
(b 165
(k 0xa31e65695e24c2e33949a427b1956108960ca53ee92dd2b4249783fd84f3a1a6e284c190897d56560774f902c12cce341ea701)
(k 0x242c148d071dcb32bd011c60736088e1128b54a7caf2cc4fd829195a8f075b0823cfd2740d394f91e7f74ca4ef)))
(b 159
(b 90
(k 0x225132642668239044c555e608feed22af5)
(k 0x5a909496168b85f24c7f2ac971de7b0118257884abd419e9f6e91464f9563fb1c2223faae7a4f946f507f1ac5f5591251857ce45f2dd2f4d52111d093d56b15))
(b 175
(b 156
(k 0x25c3f50408e9dab9528a9263ba7cb32d48392e54a2a29e8b25d8249a3c243155aa4611e84a26a7c554d48d128babc91a0e8a847a2515a08ee8ba027f)
(k 0x1290ababd218a98255a46f34c42128947bb4b72743fa928ba428492b275253b66301))
(b 171
(k 0xa1a34ad0772b50247cec769ea80cacc10ea60a0271a12479da990fe4fa5227cf524d9a47946578a319a5691580a42931dcb323cc12de86b5137808c215ab51c46152c8f27d2349832a7c9723d82a9)
(b 179
(k 0xb5455baf331d2545c12f1127dc657a2b012f6a5849a7c27d52af84a2ae903fd7d3e8084faa48948d3f4ed4b2d63e5b860a82b72b5092a67a5062af5)
(k 0x9f8bba4f50934547f3b4e3799f62d5254251780a463cd1548d073edeb2b))))))
(b 159
(b 175
(k 0x47b04894042bd12818ea60ad44051352cda97a6a38aae1de46990ee748a653a2a3a5351e5234794691)
(b 165
(k 0x226034348c9f0ff30abe9191ecd)
(b 180
(k 0x22ecd154485563f91e5a94684d1cb70ab25cff809e65ba8651c444b9564f9664496e5696a1fd1e51cd4525eb23152538e244a86101a1ab4a323ca72656a6a84991ead1fc9f28cd566a46af)
(k 0x80cc48f3d427ebe8189a95a612252350c8f5485593e56bd50350d3523d9b47))))
(b 123
(b 165
(k 0x5ab8d1b2242bd6a269ea9b9c72b257231668aab24594391a22ff)
(b 180
(k 0x4852ef34d4e3404e93fd1127c4447995a268d97e23e6a919fe3fd23749fc14ea9569baa095684a02748ad3cdfe519aaaf)
(b 185
(k 0x109207014ed1b23cd53741fd036395ee9131898f28da2283bd4a59ea819e723)
(k 0x2027f3d4ad26291a4276a56212a9799c6a0a361570148d1310954bccad7ad1cff0a93f92109ca25fee95994e479da404e93fce35694729))))
(b 111
(b 175
(k 0x2255e7dc553141cc1274608e257a2a90c042068f1c55e3f9aaed09f3f91e13ec32ce0e8a87544c891fc852349923d032855ee9)
(k 0x4555ead21415ea13d91e4fa2a59a22fb28c991d2798e92a4f54bd0146e3e1e6af4d4ff3a62b131525196646a363f902479323a4b72cc8f264a38a890afa57d0d1146df703))
(b 167
(k 0x8f2e932e922523047a2caf74ab4a728c638af5694e4793251c5411e4b89a030b01855aa974854ab5238a96e13e56ba4c710795a8697a2257c048f455f613ea941d212fb01425154947785946a1)
(k 0x22b0128c1d2d54f87f24c9f29e02c7030a9c8b769ea7193e2bd2545c8f20526ad08f9888f305d2499e66ea030b)))))))⟩,
⟨(b 126
(b 180
(b 112
(k 0x1124a97cc92349d1e40c70122a26468fe3d93aa1)
(k 0x9913a4c89d508babf3f4ab2bc1853a3890a3f485185127b889bfc852ac9d1067fbf542b32440e291184ea24afd185424083fac4a12ad0ac50897f9424e92544d0213a7128556c9))
(b 125
(k 0x2657e5896e7f244408f24c9228d05940d132563a2271d275127c91ab324a4091291a3e88840d3a81224918ebf4ef)
(b 160
(k 0xcf0f49492b0223e92d5c8da2ab25fc44508ff9ba3e46a4a7795791a871d)
(k 0x40d3230c741d55689aae4ea8481a2e8988bc4cff50d2b1148d8ea04222f94950248d0343d42fb0f940dfe87a264455724cfd4c47d92b9c30eae8ba224c51124649c74b74a4abbf64b1f))))
(b 168
(b 180
(b 110
(k 0x2c9fc7511d60ca97f93a5588a5b8897e94c1856a408e244cfd4494283286679ee55a2e112bf48473d25e289828489b5aadfa5f)
(k 0x19c1c65258a1c5f26ea49ee89912fd12964a925b9de829370895bc4d0f275fa9f))
(b 155
(k 0x1fcf749cff44cc3064abe0a8e9965b88d61cc4485493e6228695698819cfeff50d2b13f4ab3cb50a62f8ceab8eacc24b7f9ba8e7b9374f5494964e9faae18655d742454e44b3c55c9626fd)
(b 160
(k 0xef30ca94c4fd09bbbe4a90a9247662879faa72aaa2943445494a5219ba7a77a62b3)
(b 125
(k 0x262fd2a4af4f43f52254b0d1d4a44c55271a5240d134ddfa45d134dcfd3dc40d5240d1ddea7077cae22a3a068b92f4fd4740d5b50e3a40ccd20652b3)
(k 0x9eaad1150cf7474b52b68ea6271952ff0faa195295a9317)))))
(b 112
(b 110
(k 0xaf9e2950614192a4294ea92743fe3a7ea1a55a2a0bf157b8957387fc56268911d899864a8fe8b9314351178817e26ab275173c62aa1)
(b 118
(k 0x15311534e33f48308343a7a17c833be8a4fc3420d52469fa7d9432d0a18f99e3b88e7d8b60a943c7d0673c943dd4d3c51f5496a899ce18c8d45c7744d4248d172071f50d1339c8d43d2331)
(b 102
(k 0xb52a48f11e54c7c9d2342d4fe4e91ae70bf8e8a9929faae892c14fd446922470d45cff3f662f1098a347530846b35123e9724e98a0aa8923487215520ba2a9bc872247d12a7523522cf)
(k 0x891fc8d1e43f9dc9132c54996bca2a8e8cd435172c5134b4cbaca1c495567d9ce4e9fe246cf47cab1ce7da3e48cb439d5689a8e7dc9411dce899ee66a4b154fbf4f1))))
(b 119
(b 102
(k 0x12f4c51d061679ce979f6789fcc912548932ef4a4476ae678c2949f697992e30cf7fa4e94a5e7da3efd01ed871f204aa4dc6124481328da24421c91919b4fb4348320440a06a999a7f9559ea9)
(k 0x39c753b9e267a2aaf24ccb038c74cf1798ec54f157a1ce32a4097c54fe5711d5e4190e2a952659c72925e3399e4bccf4945aa7c832acfe549c665bf40eaa1388c2779c65a92a1c552419fac3))
(b 189
(b 110
(k 0x129454a93f40e29d6496a0c97f94d125388d22552670679bd025a94208d56750497f8a18fe712056a50a2e6199e83)
(k 0x788ef491c62be2a7897e67a1c3a93e324fe469c667997290b58f99a2647533ccd2455e41855c9596fd2a40fe672a56a659925f85a9d4a92459ea7050d4e626791a6490647ccf4b5fa33d52c3))
(b 203
(k 0x88a9eb532c3091120513294711d56a222a72251d1c552b30575493a5a8e2c3129449026188ac449d5a840ad5529f05ac463e8aa5267972107112a58691)
(b 210
(k 0x525152d4cf2a448e2a7ca9ab313ac30b1969233362a61bf4325124c93a558f26196a22ab509d55b24854088954ca48f95e3dd1f44d6a559961f4a91527eb3d136197291)
(k 0x115415592a4b325eac9663992254c447392254b0c86a5a92840d5e3e4152d679522b2b5334832ae2afd0895f9fa5996a8a88aa04cd225922255329)))))))),
(b 131
(b 97
(b 162
(k 0x41ad423f015a9223cd4c232af6a9071d344c5080c7d6aa58d28d98a8510943a1a6d852d1f1d425254c4b55fa0ab7)
(k 0x26a94885a3e2214789a3e32d53940fb116ac053100d2775bd2d1348db28ca0a3026b1f511305aa5fc241e5a247885b6e328d98a5a906609968283ec041ed6a47c2c91315ab21))
(b 119
k0
(b 101
(k 0xbb24c91bd50b14b90a12639ea9d889c2447a972185830a3d0124a8ca6a97b442bd0d89a3a3dc24466da808fb21061216268cbd5ded9)
(k 0x121779025b98491222908d531cf219688b5522a3090d2caf4a5193048d3d5aab5))))
(b 111
(b 132
(b 186
(k 0x911fc1eaa59d51a8528c214fa5695e11c7d1bd3a3f827476870c2832267f50acc4e8f64992246916508fec1)
(b 162
(k 0x24ebf4bd1d3fd1146d1f44d190612ea3e97c5c2de7a5fa5f0d)
(k 0x76c14fb49d173e54542d1d5450d525013bc2bd667797671c649f9f6809de28d820859f9d4c193c44285667ca5e4e8f94654b83a167798309)))
(b 126
k0
(b 141
(k 0x10929d212ccef01fe033193a36778ef84852e16939273190c14216424040c275478e250c866259a0eff20ea5a7ab6a0a7d9ae9789329cfb3be4a2867f2ccef9084293b6d0c2428e2809de932b57ef5)
(k 0x1199ac24ff0a19a9fe59a3260c04e30b7214ee202bf28e2e4e8b786976f5))))
(b 91
(b 132
(k 0x13b90c8ce3304908fead91a7192160a2f1b1ea71b150b07aa8e1a6da2e4b94eef)
(b 119
k0
(b 159
(b 137
(k 0x1ca85a5f0913f89a5ef540423e328695a2145d42ca348d132fe221259fc4d1f7ab443d54a5688c9ea38a46a5063479eaad304ab20eda53868abcf5305c23d4c1498fb21)
(k 0xa50db52a42f532ce334492a425294ee12fcc1))
(k 0x3d420b3f3f8f591a2660a1b3b034643236da627a9831b41c15b70c84d729c8d3066283c2ce3))))
(b 99
(b 141
(k 0x90c14838f2f544501425193845453193892cf423b3d2390abf7aa6622eb356cadabea1861ab94f23092a14fe59cfe42ff1aa90ab620b2142519989a253a0f0b)
(k 0x202f3042cfdeabf2bc76830accc19088bbfcfa34842bcce1117709e47d0f275234a59a41862e83c2d5e1f285c249fa4e80c449489ebfc699fa1a62bd450dfe629ce468d3215fb54d1))
(b 155
k0
(b 134
k0
(b 119
(k 0x3d4b729cf3)
(b 79
(k 0xdb31abc710f55fa2e1213d48eef6dab4e33ccd13041eb256da9284a2e638b2bbca73043d5de6097c7522d232ce4227ef54250b3457e799c6a5)
(k 0x48e42a53fd1735452966a58929727f2b49d7f8a5445192e5dedb)))))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0xa0000300000000000000000000000000000000, 0x4000000000000000000000000000000453dfa010000000000000000000000000000000) :=
(b 146
(b 100
(b 162
worker2.2.2.1.1
worker3.1.1.1.2)
(b 118
worker3.2.2.1.1
(b 106
(b 180
worker0.1.2.2.1
worker2.2.2.2.1)
(b 115
worker2.2.1.2.2
worker2.1.2.2.2))))
(b 134
(b 162
(b 112
worker3.1.1.2.2
worker2.1.1.1.1)
(b 166
worker3.2.1.1.2
(b 160
worker2.1.2.1.1
worker3.1.2.2.2)))
(b 132
(b 162
(b 118
worker1.2.2.1.2
(b 106
worker1.2.1.2.2
worker2.2.1.2.1))
(b 158
worker1.2.1.1.2
worker1.1.1.1.2))
(b 162
(b 100
worker3.2.2.2.1
worker2.1.2.1.2)
worker1.1.2.2.2))))

private theorem closed1 : ClosedState 279 (0x20000300000000000000000000000000000000, 0x40000000000000000000000000000004d2dda010000000000000000000000000000000) :=
(b 157
(b 115
(b 146
(b 172
worker2.2.2.2.2
(b 180
worker0.2.1.1.2
worker3.2.1.1.1))
(b 134
worker2.1.2.2.1
worker2.1.1.2.1))
(b 106
(b 144
worker3.1.1.2.1
(b 146
(b 180
worker2.2.1.1.2
worker1.2.1.2.1)
worker3.1.1.1.1))
(b 118
(b 160
worker0.2.2.2.2
worker0.1.1.2.1)
worker1.1.1.1.1)))
(b 160
(b 115
(b 146
worker3.1.2.2.1
(b 134
worker1.1.1.2.1
worker1.2.2.2.2.1))
(b 121
(b 146
worker3.1.2.1.2
(b 134
worker3.2.1.2.1
(b 132
worker0.2.1.1.1
worker0.2.2.1.2)))
(b 118
(b 103
(b 147
worker1.2.2.2.1
worker0.1.2.1.2)
(b 163
worker3.2.2.2.2
(b 175
worker0.2.1.2.2
worker1.1.1.2.2)))
(b 163
worker0.2.1.2.1
(b 103
worker1.2.2.1.1
worker2.1.1.2.2)))))
(b 163
(b 115
(b 144
worker0.1.1.1.2
worker0.1.1.2.2)
(b 118
(b 144
worker1.2.1.1.1
worker2.2.1.1.1)
(b 112
worker0.1.1.1.1
worker0.1.2.2.2)))
(b 166
(b 115
(b 137
worker3.1.2.1.1
(b 134
(b 112
worker0.2.2.2.1
(b 117
worker2.2.2.1.2
worker1.1.2.1.2))
(b 112
worker1.2.2.2.2.2
(b 146
worker0.1.2.1.1
worker0.2.2.1.1))))
(b 121
worker2.1.1.1.2
worker3.2.1.2.2))
(b 146
worker1.1.2.1.1
(b 134
worker3.2.2.1.2
worker1.1.2.2.1))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4.result
