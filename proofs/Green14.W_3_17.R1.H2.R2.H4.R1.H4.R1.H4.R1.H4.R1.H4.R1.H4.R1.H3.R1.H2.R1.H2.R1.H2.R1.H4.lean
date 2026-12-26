import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4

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

private def cellTable : Nat := 0x2190b85426110782c12070280c01fefe7ebf1f6fa7cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56ab154a853a994aa451a8942a04fa793a9c4da69329849a49208e46a3112884321106823f9f8fa7c3d9e8f2783b9d4e873391c4e06f371acd4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c150a04c24110803c1c0d0602c1408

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
private theorem worker0 : (((ClosedState 279 (0x100060400200400000000000000000000000000000, 0x40000000000000000000000000000000038db110000000000000000000000000000000) ∧
(ClosedState 279 (0x80061000200400000000000000000000000000000, 0x40000000000000000000000000000000028db104104000000000000000000000000000) ∧
ClosedState 279 (0x60001280020400000000000000000000000000, 0x40000000000000000000000000000800028ca108400000000000000000000000000000))) ∧
(ClosedState 279 (0x61000200400000000000000000000000000000, 0x40000000000000000000000000000808028db188880000000000000000000000000000) ∧
(ClosedState 279 (0x160400200400000000000000000000000000000, 0x40000000000000000000000000001000038db110000000000000000000000000000000) ∧
ClosedState 279 (0x68010200400080000000000000000000000000, 0x40000000000000000000000000000000028cb100080000000000000000000000000000)))) ∧
((ClosedState 279 (0x60100288010000000000000000000000000000, 0x40000000000000000000000000000000028cb100400000000000000000000000000000) ∧
(ClosedState 279 (0x60400210400000000000000000000000000000, 0x40000000000000000000000000000000038db100000000000000000000000000000000) ∧
ClosedState 279 (0x2000000060010200400000000000000000000000000000, 0x40000000000000000000000000800820028cb100080080000000000000000000000000))) ∧
(ClosedState 279 (0x60001288010000000000000000000000000000, 0x40000000000000000000000000000000028ca100400000000000000000000000000000) ∧
(ClosedState 279 (0x60400201400000000000000000000000000000, 0x40000000000000000000000000001001038db110000000000000000000000000000000) ∧
ClosedState 279 (0x60400200410000000000000000000000000000, 0x40000000000000000000000000001001038db111000000000000000000000000000000))))) :=
⟨⟨⟨(b 96
(b 163
(k 0x2f45e94391c4c4c8bd9dbac659cf3718e59891ae493bfc5988b71ad5ca2c4a4dac2cd6ae79b929257492533b75d3c9592bb48b5c08dd9492bac913a88cb4dd2ba48b52d6c92925ec59b9e9b370b9a4bae9e4a4948c761d2ceb146758dd5a9cf37aea7c5f6a21d69a4dc1d57aeb248bd1cf2b17b4b08f5ccdc48e76eb48847b0c59b9daabb0ddac969c69b1ae96329b2b202685ba40433acf0291d5592604b4b3c67a9caa955a3cec958a56a95d2938da3b0dd725)
(b 127
(b 198
(k 0xcf19e231865cda45a65696d4461867986cdb487520acda8a3c678cf19e23c0889cad2da8a9c498ad82905799ac10a5161b1c9e84ab6e4a47c53e3f2d2489125a9f3cc95a3ead5083d92495c9442a7c68bcd922d4f325a9f0bd249797294389ab65eb30ea2469629626dd)
(k 0x1372562d66f6b1aa4be9651e6f251661b6b3a3aec4dc42cadcaf316a51c64cac8f8dd9588fa3d55b650d3d2fb2b1235c8bbae6d26049eacee72f7292b061c96d32f15559ca6965f4a3c7ca3cac5d8b7958bb97d0c6188f8294960567539689111f1235359ad4a58b3a9b945b5a29585cacd0131b6da9d1e6f4f0aead66e2d33d1bb498d8c6d3c96a0a9e92da4c6c2cd865b59e4a5ba51c5ad764737a9896da4a3d5496d24a3cde3e7f937149a58c72a6b3b4c6c5556acbd3cf395c8441463c4d2a7f8ad14a75226953fc508a5a5921287559ba27a122644dff6b488a13ccdd26e89937c4937a893780b342559ac7a3889030a855ab31fe30d2e40512122ad59b1d6a46c4391ec315a2c43aab59ef30958d9231228f3a8b30ea1714b0156b35cb3b))
(b 115
(k 0x4f495c4c5469f372562ab2ba590f2b32b9e88fc9e6ec333244ed225d8e31d462b4cca9d9e29ab51255a925aada4aaca4958c3569e7595986b226c70a6cde56b3828a793daca4ea7a8dcc556562372bb193d2272b19325ac8b5da495d64a5b244be9652e36e521f37a7d5c75847c75c6dcb4f978e517a1caad61bae865cd5517353bacbc8cdacc4e5658c5563f4f2aaa6cae6f812a239489a8c30dd6231ca3b16a46dcb51538932d64af02c35f8930b5dcdd6cf358c327b1b4949be1c8791f56a842376353e56c959d244f6b233e9ea18c3a593728f210ad59d6417ecfa39ca49490ab4bb59d3e3e534b4d1c8dd4cb9dac1f4b4b0e8e60546325674f029a3c846695131829e3623619250d6ad678c9366ad59d66572d)
(b 147
(k 0x14924b3b44c5a973528bdb1891af51314ae59dd0ca4a4225f699da96535cb2b0b15a8a316a8d264c08c3a49051767d9dac45aa9224447da676bd758cd2aa4ae86ad72d3c4893b2f91f04f5fcecea2d5badb)
(b 131
(b 183
(k 0x8919eda8c751ab42b45adced633c53b26560b495a0a30dcaada1a645685bab6869ba94a39259eae61d448d5448c842ed1ce5a789f14ef317f252ee56b109958943568c35ab6c23c91a5e5611f2b302a78292b1bb552d3050ea44d5a415e65bac87d0a75d9e67107299176b1a385ba3c9193f82a2c829f522254915a86ea9546bd)
(k 0x93cdc91925b4863ecc3eb76b32b14a296a231e0a554828f36ed649392795d454e2273d4a49298e44dbb5929e24ead0e2bd47905242896384914b2f17a755fda5877326e566565657a4a4a1d748794795ac7550ada191117e2331add95d658615b3711a29d7b4305fd6451d34ee28d4e1431b2ab4f6ecad6b8110f6d8a3c96862c651e9f5343e6e2dc1dec4b59ac5f89935e05510fa2954289b765749067cdd05a7897d3c82c9e9649e862a28b11f8d28e19e6b5bda4aa8a9dd4618c35ba3ed22d76fa48912d71ba8d3c2b4cf28ec3b4c8464823f62236186b14fb33259e1625e4c7b3a8d66572d))
(k 0x8d1554294a44c63d4ca52dd64bd9493a94aa30bd52b5459836d665914acd8d94b6264a56ad46d93b2c76b9b8a39592d1ca96ac4408b1a59512874f14b40c9e5b2b2c69788d2a2a4dce765ccb9d76433714224495b25664ec48d54ab8915986780d2dbadb5a848acca7b24a184ad556adb14f488db4a8bf5a867afe872d5ec7c6a8593a8cd4292a44c51cdc8988da9ae72b08161b6d5a12ab31874b166db1492eec7135e93b19a2a32f8db94acc4c95af430d674324b3736d4b0f))))))
(b 112
(k 0x2ec5d8bb3ac5ca528624f371be4557a3ce56d752cb47f93717a4f247218b93e12d6bac74321f2b1435a8cd5ec5d764ac4ee56a58dc4ca9896c7d675e9211bea11bf0f9b8b516aa1155a9c3cd5958b32ab494acaecfc8f95559cec2ee03378bb248a94f7f8dd092b312e2cd76a13fd6a256b516add648b51fe5f9435996b4f05aa44f651aedae12a6f16a2241771546d0c8d8bb4cc7d42b36fb6c2dd722feba3245fc3e36295e6e5)
(b 104
(b 126
(k 0x33c56c3c4564eff08547a46eb25a35ee648c918b67a2d50e4eca794f91baca78aec4e5e24646d713d56a470f4cd0c8a867cee5a524a53ce8653d6a53e1f3718650c22a7721686ad6b87546e1e7fb6c488d78f8ad878ad142a77594f7f9432e67fab42850a292b71e7454cbac75a959e3fc50ad43ba95663ae472b15248d624a9235a893c7c91a5453bac59ad52317)
(b 176
(k 0xa7b0c61d0c59ad423e4e12f2712eb52774361889d0e2a294b124ebb59b5c538b54ba262854ad11ae6c64245890ab3b14b94b17b3b276d7137a5c84a1c4cb48be44d6e1c1a3d3cda8a7d9d65432b6789bd9c9bd2c2657693d0e2aeb)
(b 106
(k 0x56c4c6b94b7f9aa29497bfd6a45c48a944a626ff2b32b14ed70fe545481f4894e246ff26ea54193f7d13e15a9327d6a14f75a0d5253c95bfc6ba9f1748c84a39aa2c47fab445e96bd0ffa591387a952229452f144f9134390c56891418eb4fc843b877a19aa5eacd6a6715a49456b5cb9925becadd619c53eb25a64b7da5a6e15b6b8989f13fc913e43da4568ad758915ea0e42cf24a2f5ba4ac8bc850635c47bfc1a25141c85d69b8bd1a31b28641ab6268b1fe2c54a3ac8a9e610ab348a6479a95ae3cc9b9258aa6479a95a25a48a858da68eeb2362c5234b0eb135e8d113eeb2d2a7b5d6a97)
(k 0xa522eb52e64c8dda78dd95a462ec6b867959915292edd34a93292284acd15324859153b3c5a9472ca99afc8cb385ed8e8651e6f1543883302a70d7a1c54b2923b087b6e965678a1af62a87be92b2574926e53ca1e8495dac2c733479d85e8bd9dd0c90cdc5bcad6b2312e50cdad346e4deca932565ae7651c370a151657652564aed6a3ced32cfb4bac43d065759e25c8b93d9dc8c4c9379db3c45e6e598bb6793b918ded23ac758d752d0c91b44b5c5c52cacbe3fc5aed2564b5cee5f43056a65d7372d65ae9233e772b14d9196b4f9732d33b5dc5d0f1323e5a5d6494b2df49594f7fa45474c891bac5d8dd1bd2233eb2870977584b5883aa45ae33c7fa44fa28f2337da67643c50daf9123e4ed2175892a95fe878a8c890c7f8bd3fc59c7c93b5f0e2cc9711f56aee8a35cea50a1d6adb))))
(b 100
(b 126
(k 0xc914e33d1eeb0771aa8573acc1792b44453e5b4d2f86a867ae69f7d4785b90ab49d8c99b93721e99a190f29f437388f1cf4d10547cb429dd72195bcc344b93ae9e11ea5a18becb435d3475c86571b)
(b 176
(k 0x8a8b3b9cdc2cc0e4aefa31d2e50c8fb7d7217a4158f1f2a32b6486bd4ca9c143594d508a3c1448d451f2b75d3c5285ea94a7d2dbe415d68f8eb1d651c9fad2a613ea37d53657271924149bd45d62cc89b1c20bb9b48bda8bad2e28495dac2954347b28e729463b24528a8d1d1eeba6cec53dd64548ad3e961d7379d84de4ec3172bd8f94f091b4e4451c49f1b4fb4c165721)
(b 106
(k 0x44c6a9291d7550fdf45992918f37b2859cdc5299c2366e97b696d2ca2574bb4c949586facccf45bea7c5a4c0d166e8994318e2fa5b75a1f374c892da4b4d24c0d544bcde9e594a7da4d88d5c0d16571116a47c958b5a7d2e4e5a48f2f36525637e6f616392b11b46a5747758a5c5c1d65b46cadab21)
(k 0xad296284486cb1f1670f4cb7c8a890c05162a72b0b363c8522e720a8b97da791753e4231c2fdf5212374d958c71aa5f29e55cb2a2c446a873166919bd8f2117d929258bc06aa22ecd2570f105a68aae851590b1c59a43019bb24a68b9df68a908a1cbc4850f790be2f45ede522cd5d8e715a97d0ca1a1f3717a58cea5acacb497717b58e722223c5e8c764d36c72b8dc4c439692564868e733746ea8c9b89f5089fa292b9192b22e9190d953240445d342655a2657a6d106202ad16b5e87367a3d3231cde9118e4057b470be376227154d80a8e76594b296551d549f1070129e2c71e20cc4d568f2114221cdd0d64850ecf28ee77d5386924248ed24b25619e024ae427324629abb8092b90a1d6aeb))))
(b 152
(k 0x166b5039d8642e722e2ccb1e345ac866ec919251d3226eb37385ccdc2cf231f5ab6ca18a1ae5ce0875adac5dc862f13242326764dd6aeb1722ce262869bc4c50e262b2a37597efa45c8bc84908bb9bb24dc9632a26328efa90bac8b8bb9b8a3c8c4d0e50d1726e45e43131265196a1472f5e96567bac929252433b739258b8b3123219bb26aa2d49bd2443d0d1715248d6a2cd9a146ad146eb166e75c87525f510af5967d3c9d95591cf5caa7)
(k 0x2e45ccdc5cc4c508a89ec67a966e594dd1d689d44bf7d18e13c2a24f3e8dd7a2d49daf6262cb7b11e4aecaeb237135c89bd4cc0cad5f19f0f226bd2b2c711722f2b4891b5ad4593552764ad13c09471d655d932b44c53efa2ed2e63a89273ad9e2e464851af5d73b82cb46e94f0972da44b2877aa955a2a8f020bc89f148d8dc96a5c75d9692214a32263759412f4205e5b41a5eb2c3)))))),
⟨(b 104
(b 103
(k 0x13152c7474c4c4189761969232c389be443943928b37b8c3899312bf25262db26337187132eb1d858b914598b6c43c4c21c8ad0d4a16a6959c76027f28235d863b8a52170d1862d5ae3e54a262c359d150e5d4cc8f941d14a2c352e47cdb1f230e3ef7167414064a47459be429838b0d671f8ca4c4b88559af6496865ed72495b62577b4666e48426c9c92acdee25cb4967258eac45c95d4acf622a6d90848c048c9194382163f254788749b0d662c22556b4b10f332332b89b548c81989948d0c29cc63a3e6265a5eecb)
(b 119
(k 0x13118647c43d0485a4adb23f1349d7ca08b4c95b672a274316223df229442d634161847be5ca23ca0d0c529455ac2d156dc9c8c9139da4a2648ad2e630114d9397524f65ae830d671f8c8911668f2863356661da64a52416a91a1c953180a2b1d)
(b 115
(k 0x1492924ac4494785a2b4b52c74c787da4ab6366568fc4c45845a852642d7b578b509aa105a8910e5da19198e92528e89c7c89cac9591f89ad5aac322a49686f7)
(k 0x28b155ec95c9c4968b430c1a08cb9b925579331975d8e9331973780919129494ee989692d2db65d0c4c893529256da630124a988db34b549293180898c049a266d63e452c047b88ae6d4acba1898c044c59727858349316dc85136a974dd90122669b59370cb6dc9c61a631d859f696227215ec9ba27439d84971b451f2af1ca28a9f6d91989b54bdc7656394a1c4ca18b3a08b39b8e97b8a2be5ca40626394a9c4e3a6924e49e824ae3a32cc1a152b3066e23b5d899d49b8b0d148cd05ca7b92b8eac49ba262cc618e4aea463a122245671d80a663eb510e44c5c9a68a57493d1460a3a898a94318644ebb1d85830686db13e29575aea331d65898d2c52890d253e1768698c7490c4e02df))))
(b 98
(b 164
(b 172
(k 0x95d647392b6a8a1d6527a1165cd9a16189fb5458af46a93b8091fafe86aac91862c64e192b909361af5aa1274fa1d04a38635a477e8f65748a918f1a3658fd1d3fc09752aad517ab113faab9e831d)
(k 0x24e356575932355253752ca25759bc92baaa4c909515e65230e4e186d5337519591f4fc38751a5ca46a94dd293ba8caeaac92aa40421e02325271f9d87c9a64e2c4a5be4bab9c68847b9eaad595b94a296b9da9a226421aab51ab4d95c4c3e68a5a4a1873dedf39130b01aa94319769172e9a68f9277430bb16a935cc7cb12aa40458b94c2abf86176b92bd26e7a8cdc61823daeb9324bcb0d265d423d275150dce3644990d276ad045a844ad44fb3596504a5975a0a9aaaca4b28b2f0e963669b2b32224e83378f92714b650bb94b64c3a19432fa5fecb5149e020c6931977533abb2825a4bdd96a33729a5d5a2aacadcf1d))
(b 188
(b 76
(k 0xe507768bdc7c8a149b0c1c5ceb9294d50d59288fb45ca4ec5ab5e2635d73a30fe3b9311ee2e5cf854990b176c0c957b5796b16b1f1870b9385dbdc7cb0c30e52e7456861dc42c92e5c92d7d9307113348e50e2c968ad45a832975a2c31420bad12159219572e76a9712ff814553180d2c7b81c66ee75c86ad8cb516330981af9a34ab9d92142f915ee70e72ea4c64b55869126e8a8aaa4ca6d7dce5c53180c347c8c3858c31bf43038b7d870b12561892b0f42286c338c7d262d49dc4ca1bdd763dc64a826907149b0dce2541735949b0daabd)
(b 84
(k 0x11330a9f4f47ca2b550992858647e275f085ad5862459327131688a7c548acf5874318590898b0c898589f49468a4dce34576af15e2559224a8361831b9c619b7aaa4c466243e6f6932ecb1c39d2bd)
(k 0xc314a24d9224d868f2aa17e8242c49995869f19257f022f4a62244ceea9361abc52d863545ebdcaab246ab0d1e354345aac3126f72be2175606839b571a48b253e1269f0bd93bdcfe1fcbca4c49aaac917af718741578dc738d50febd488bd4a8d12aa2ab89928719eb0d26504325265ce02186e74557b55192405ca2f48aa4d873d19a5c99224cd509323af5872547893b0c5c864d7d86932aa605cb0112a528b5618e75c85b48883a1485a5592d54f9890bdba8e76a898b0e167f0b9ba9436a861859791a25cef252eab292ab318fa4c2f5861fe162f45eb0dce0e2c36ac945e93773981193719dc055e67127309151ab25a08a1a7cbd7b8589cc39d54e797d3997fb4893c9682203c5aaa7d92189bcca480cf62611f98a7dca624859fc4ecff011ab251ee9daed5e77)))
(b 152
(k 0x26644e769bc84a894bb88b98dcf45a97552ee22d4bab9f024867e9ec745a91515ee78e91d0e2cb64cc49e8cb1a35119727115ac89fa8cdc646673d8e91526f3d17250f026063f1d172112cb649156063b31aa9dc909211719ed2d922f321729912df514f4348b54f94b68ccca6c9e3a37c908d59e8d59888eccc9bc86ca4c702b517a126b95a93165cec9b93d869712a33f394d0cde424f4ace063ae714a485722e49b93b30d2c9ba559315aaa1c3997a6149e9cc1ce42669319d93f1134b8ad55924862632c9e9855d69a4cea24feab1529a52d51c2899df498846aa2ab33bab9ca6b663ab72621cf3f23f3baa832c6f591b23275933365999559fdc4aa955af8d92aae7a3891a1e063b25)
(k 0x49c93cf493dd45d95f08f3149927193313bd946a975131a6a4c5bebebd1ca534ced5738bdd7e2b551964762a45494e7472cc473a2b1da691522a4709943b1b4d33aa191d8a833a1c649732c6e74574a5f23a65dcb8da6a5f0a50c908fcce91d8a89391599c744f850ceb25ce8acf49e93d3986b27b15a093d729431a224686e716268c563ab7ba99116247e6226446a96871d21aafa6e437222ec38b2d158ea7c7c88fcdca192b8fbde6224ca1b2c45727a537a13c95aefaa5f22a1a2b55d873659dc8aa3e3a870f70d6e59897d26693c54469371aceecb8eadeca2d4c48b7bab9c3ba86ba9aa2bf3117b9d08ead4cf758fa4cba84c85af55ee41d932908d94c763e14b7bca686cb16a2bf1257e3e286f711e530b533e7652f916a3267a9d9799bc56ab51))))
(b 119
(k 0x1291962bdce7d24a2ed0e4955f451f313075619b100761da45963b1f588cdd7c8ec7c24587435d85ea5c5dabc8e94357b0dce544295ca0a6a349b0df28f28649492b2ce78e92618c9324b41579ac396a632ca8abcc7ade42514afb6caf91fa3c764a9e88ed0c50e3a2c4b3ba63223b435bd24cd16f159392511226506b70b54396f5510e1dd5e12ab55bb6c6890e5448a94bca9ac835bc76630128a32d13a8897226775e81ddb70b938c4cad75578b549e030d)
(b 113
(k 0xc34748ec9413e83a88755ebe42dc57af54ad5121a89378e9cae717a74b2c23d7a5d827d92a5192e56a8bd395ce65c343b8609dd6a4544c4becb7385f2a39110daacc55e2345bb9c98af498c84c103a9c57aa58e8ab0ab2aab73a91ea513e5566251b059216f21068c74e7332433b2073d2d69dc66262d45c8b5a893d74a7cab0fe1ddcea32bdcb01)
(b 158
(k 0x930d68c864c1ceea6b544789fa28a34ac4fd5499a62cb3b8b0cae3224d0e505330a0b26576b70b9c608895150e305c2296aa63597150e1a2864b94b5aa8bd9b8e19388739210ec92f8c93bd566301)
(b 152
(k 0xa31b6264fb4b47c8fcec998c19b93724e2d64d9bded1a54c4c7024d2664566e21e7b6b13e46cd227cba1c51ad50d289a5a764cc46676e528b132424676e4853260d83378fad44ded654d6216190a3c20e42556626f9d9491559dd4444cc49d843a24bea3043d24be1dc762bcd693112226c21128727922834c893242af0be9f1caa35a94b16f2132c38d562ac926e36cf63554a20cd923f3b8988b1169365af42be3249454d6270c744f546498a8ccd318e9b62671d1b73141d55124dc5ba3c5bd44578e12fcc426eb735c5435aa2931315b8ab8e8b70db619ba0e420ef370bee90bf1510e4ee32930ee9291d5bcc5961071d11d51b84771d25552657c65cae7)
(k 0x3e52526f6117623eb565853929517c893739f45887b73996116cb13b6594d26a12c3131760f9a2aed0e3549291c44d6af94f8bd44d6e8317a41e3e295aa475762f5f227c5eb0ce9276556560f6a19bd454173a3c4f89bd7ce64ac3dadcba9378f921b09497c9cea22c31d4988ead49bb9dd247e826b))))))),
(b 178
(b 147
(k 0x284ae8ad92c2c9597984c8c9c8afa9e5b110fa094c5995425054a4f49aa9435b38638c750cccba13b8b2ff3d27a28ee65118f51ef652e6b0b5693526b4b42c4c929092572d99a9f0f)
(b 179
(k 0x15515565b1c456fe2761660ece27656274c1a0460ee7678d91f14194c2ea6d52465545994f81226b92273922a4ad4b4b6a8889ec53c8ca58ad96acca5bd57a27b392b32d25a2272de19bc8994796e048da27554a58f892ba606464b6223035515daadd636574e113ad58992b2aa2465b812275d8fa2a32c42d5fad555291ea08b5c86548a7596604acd552e751472225d4e88b489558f7b27232e464a5474e6225fcbfaf67114f2ed4c59ab63e2fead0394ed9e268ad7c63871529664b465d76fe1c6c6197812b32d2a625f3225f075daa8ae97626554489751b26f539c92d4e6570f)
(b 195
(k 0x9a97baea946592b8188529f5585c8c9795dab97f96a73112561f6b72727b1a6cb14faacacea244324913ad55392f23ee164b448d7e9eb329e28b41b6a6b2b42c7c429676a92d357122ae51b68a514a81bdc6c859594b91b9c96395891d3cbfd74a7ce54a4ad7f4dd8b0f)
(k 0x217251222f60a3546adb43569f5f2be4dc6a2a7363eeff7b598979d6271f2fa2f5d26994ba08918dcac9594524b2d598ef9c92f89c3cae8555689b9f49b9c4a7c6e1e42c4bd0b1510b13a592d14f91dd43b90f7ed153931f4b9595f2277b2ae9c9b7bdcac216274b24aae8d59cc3ee6a50c24d4b994f87dec92187bdcece227c6ab4c8790f20ba6560a1aed9c91c7c698f5a0a9f2b3a94f22b371df0b2beb3c4c74891b98a0af49aba6fe24448dee6e5ee162cc22d662cef75fa7c7c859138f8598d69f0f141ac869a965e34c6768b41bba1f2b42d8c57e6e2cce114e709d6e64d5d21545993753a157a6597326e62d37c79744e623672262bd022f66ead17b1b9d91b16fbcabc7eb847ecd656113d1a14d1cae1ec5))))
(b 193
(b 75
(k 0xb322b2d02db195784a1654c5ed2e325eca594bb18b352c1e2a41485d4e472f15a2960e093b9ace971b2c662496be4b1c95664b8512522729faf87597d8c59dce0b1f09aace522464620c69c264a2cdf30f2722cec62e6b32b57ba591f87859c8c9a93574c66a73720e5a45eb2427c77b4a44b254d351ff0f69826afd8c9dc3246b0f2a71f59959155ace3482907acbc483cb6472b)
(k 0x26f1947c1925b66f1995a3e2533785d4c9284ed4c94ab6162b63e4b469ba62a4e4bfded538791f2ab0f95ccc5996b9192323eb328465c3c43d1a43d5218f334e944234c19d65e3261f6392896a5c92b849698791deca394791cd61647c7094b50cbc50c944565f3515d3dc8e0a1143c994709d4b5a1e91065d9d2cc995c1c489351a64ad8f091662cd8e57d430792856d2d472972f2d22a65a32e972b8c892b4c32cae1eff0418b33dca6164a61e42c4a450cd61649b393d14e26b550d6470ba983dc8c1de5e32543252130f8396d232e126a20f3d91883c8e4a4ee32af21626e46a31532a73585a455a48c9d891a5c145e9ab2543e364d5091059c8e183c8cc1830b57271b28e5166a54dab192ae166654f8b7578a365c3e56a5))
(b 188
(b 175
(k 0x2946c50ad314ba9c6c778ef4b8d559c948c8a597c8ca95aa2cd7a3f5558791f23f4b1371323e466eebd2165e6323a62735139aa9339b93989c3f1a43c1fed24d5fa7726a18c40a74949fc4991f9a96b87a14b64bacc4284098a915991b2365b52a6cb58a5035aa83b6a7cc496394909267132374b6a9190bfdd267137081fb774fdacbbccc51aee1f3d0a7388a782847599251371b44dc21d42a60a8524653a95aa173139abc4b6853c6eee0a78fdcc89ccce291fbbc1daa18a3f6ef6b16b83c961e0bf1f227799acb4a5a0e4e49b8b348b15070fa22ca209502117973095348a955a2b44898352a0d6e17c529bd555184bc3c9ac6491973899131c37326b53bcab4b682b5396d41d042ceda2461f2510fa9c6d0aaf)
(k 0x4ce2b4b16646e464ce2652ca5c4d0f7ccf47488cba58a44ee61c48fa16c63a667370e22e71f4290f8d88fd8e0e65d031c22b6971917aa5c6c58e5f071a663e6f0f52887a144ced652d0b3d0eee915e194e247d0abd598bd26665e5f072c22e57a4de7b0f7ac948794b21f1f4297b12fa5a16c628e59ca6a62b4a0d743d492830b35ba9c0bdb8e05664d4aec3d4a71998b311f429ea28d2325f2528f2952b547acd4e183c2c8590b5293d1ea4d4e228d5aa5226c59d897af43ad7c929a324a713ad8cb6b163e47c8fdcca58af97c2c8dcf60f05))
(b 153
(k 0x711134ecac889199b869a46575312d8f88fa4489d2e5652ca584948cac91cdec64448ccdcb99239bcaea6852222a62466a54e1e4e623378c905918a115ead26f0f9287d52e3643c96c4ca0a374b10f1ab13748bd8dce49cc8e56a50490ad469441d451cbebc5084952d9e76414216e7258f9190eaad2475343e6e4dc9693d91bf426a750a285968a591a9c9aa1f3995b14b9939ad9259e9353374116748c9448c3c3492552c8e5707)
(b 198
(b 175
(k 0x89851a5c64aac8c5986f9a8b3232a557cb47a829e7b5713d42ce61e4d5138c90926f232e71356dac42459cb69221f496a8bcc4cbcc7d1921e8cc1e6ad32aa5563e5ece19186f969939e98d7896f0a7c6ce622223392c6f54fd041dc83ace5a2cc5189759e257a1ec5993db1a1420d0aa510621567076a9090b7ce5232d18a2ce7337878b4c1c3fbbe6a708a30fe9d15a41d22b31669763c942bd8e84967838c713957c24a3c1e461393d9d63e27a5de5a22b1c3271f358989ecb485e3c53d5c273b1c7cde1f331119c9132968314aa72f2d32cb396a99d09b96c44bcc7e6a2c629eaf3d157528bf9254e4f60f2d1fa44cee6365a27b1353ce61ee9)
(k 0x11923221463cce2678cf48c93b919558fc14879139a93b0d3bdbfc42d8c3a65b5397963173a9b149c939b9a163f110d21a6663173338881316a51032f2e71f22b33569732ae1a6b71f428af98d4b2e7333ba50502c59410eaffcbcbe0e19632d8f09247072663c6c73bb3c94a08fb4ce2a4ce3e3fd5d08515b33a5bd4848ada5bbe4a24ac7196419135386f519350bd48894fe1073357de47f883999f48f933bda6aa910b0f9692f11f9ad041c5e29690703b539eeab3391c2c9d884c949cc3e6643c48e124e63e4f61f333896331333b38bd16689cec8a8610c28b0c2af9da9470915afccd5a26b250b39291356c7c16725b9c3d0a56c9c8c3c3e5b110ad9ac8ea737))
(b 107
(k 0x7cd4c8d8a556915eea044b6e68c919a491b92a0baf113c78a52a6a1204922bc818d90526b1356e5c2f5021234646a69509111ea67236b73a43ba8d4b6717a46456c4c5696c87a8f1e2068e2066b2b22a5ae325743dc656722b7b2e919a9851aa65628c45abc89a8445af55b37)
(k 0x1131725089367137919c45c9139acac918a17d88cb2d2b9ad4c2b6e656fba46cc5d1c51ee6a48ad929d75e2e5470b1a5e2275b38a9274a5ab44e97b3ac4e173315d948d392a4643e3215a8b2223a67a7724ad303bab4de1fa814d896c3ce3b351899ebc999332177b24a568d9042855b37a38e124b1925b0b7d8711a642d67550ad0b6715ea1e9b23269ba62a2e4aad8c8889cc446b53102491d2275a64653e3a8c92ab0b999c451cac40891a055ead9aa943a8c74e913568b914242d5a5bb598b3177b11356ebc8cd9c95c2e8e15a9314a2b542af126a90b33d85142d5a9d9a911222446178114a44c96c2d5a7711356a2c89a7d46ff)))))))⟩⟩,
⟨(b 111
(b 175
(b 91
(k 0x60c4b85747b0ca8bdc968a2b0c58c9450bcdfaad1961632d928b77991b25b13187197c99716ec3112b585acc419961c55e4b84bc2c4ba3c41b858622532495eedd21644493c2d6ad3)
(b 99
(k 0x5787593c2c8e8cb2bcd546ae46a91f7c8cb17a1ec579c6a2f94689117a32d422b443a85aa5d85acc51955498850fd42d44588db4296d4ca845890b42b553e24c7ca34991517ca255e5b551163274bb74285622cd1a1f203532895b9111334c8af90be489b745092744c2d2ec7155ba9762cd9618f4d2ec46b2c2355edd888992bc44b1c3a8890f6a158c9e16d3)
(k 0xf9172dd172162c36e8d559af4478996e92d599a7031ee36e4a6e8a2e6e17271196e92dc98998f91128b0b9390d1871132c70c7ca8be4a89f223f4f70a3a4b4dd93ac46eb6c618a124eb19dc2cca2b46a98e514638c456b548b7718e47c8fb4c6ed14634f2164990b63844dba6770cec3e847d627d6990ba2c9ceb531426d8c315e3dd8edb142185668d428dd0b9888d54ecfa2248fb1d868d3ad8c588bd163278591d24a2f6167d968c7166355ba53d8e31cb9b764eb11623cd4228460a3dba25d8ebd6185723e31e3a6d23b277b8dd1f2c706221c6e94f5c89363f54aa3d23a3746262cb3531c53333)))
(b 179
(b 157
(k 0x33466e0c8e8c393d04873e44494a199293385d10aa510abd5a892abc58a5c1dd2e4ed6e4b7963328224ac723f456199c4c4ba3557a52ad6e2b3132bb8a0ab2dd31d7a26496933714a9591746ea646ea945666ea09d59a1667d0eac322a3743ea857a282573a8c3588cd52dc64ec124a265422d5664752769b2c80898c7c529415ac9da61a4a9c749e94d98c9d66e525a56c4c98f5edac96ddd6754e8a57459dd44fd16b254494d24a9d867713)
(k 0x11540c88b84438a8bcd671d2d631cddab8b0a563e22701242c71a663c446387169c74ea202cd22a34c35b363af352cdc908dd2072728220d734f4cb6e8939f5a64858f5b1572a3556e8ab9f4b5698b563d3e220e1aeb74a7acc4de42c77c8c70c7ac9b4ae8b380c9c59959cf87dbb8552c8b393d6c455a663833b0d674f8eac48f8b112e8325a23d9b01172fd2423cd2ec7196187252ddaa58ace3a3cc518a0b0d1e3055e24d96dd121708f34bb1e2248451996dd11b6a88ab56ce47e9eb30994bb1df2bd))
(k 0x2143395518ef9476a62e6d35ad3c2cc70d164a256622cc8c9554b9965b567732f763a7af493927182cd468cd4c8b35e8cb1c27b0c788af488896dacf7127b5896b071e71468ad304cb4cdcd2a1d5732c4c784924e71bd85db2c4cc86e68d19abd5a8b91ba85223252761d4e257d82232b32d470b3463c550a8db1cdc66f6e72927599276086925a4b4eac1276990ea32d33734a921186b30c7dba64ad5a94505569842ad567311a6266da117460ca2cd2a69b990120231ec771edb133aceea70b)))
(b 103
(b 99
(k 0x18f13363a5cc797795acc50df24ed0b0e3371ba4b57f2b48c4c988956e9135f8c7b2c1ed224a9fc8ea4d66af0cb28b2b5f8e90af498875dd0c57cad663e439cad8ef7181958994190b3d83aa5e262fdba0f72326f126f950a5d8e0832c887389fca29218ca4d66c30a14b8508fe1f5632b23b135f9256e99a494d51552ab4d257438ea4c43aed66fd)
(b 187
(k 0x132bf0da8a8bb4cacc59b2cb9caca28afb64aa454e92030b2ab119d89dcb50f131e628676b191d2aad909758a656652d2d958a68bf6cc4626fd15a5f9662fc89ace76af1f2405c64b432e771124f1d1432b638f92f74728b2b0ab1323acb5f8c70875d89948954265769510e3fa14348bb0b2912a92a42ba495842d1e4f1d59bdc6e8dd958fd1ee2c4852c92b50afc194f32567550b1d2e2847988547b1c5088547b75824b62651449be424d7f1d25a0ff817c83fda48cd94b2dd63bb3093578713f84cc752f834ec92a5a496eaa291d8ca1566c3)
(k 0x12b2d2374fafd13b85c4c95bdc7e8dd31e23372aa3de56b9166455fa1bb37579451ba7d23c4b981929f2b3618f31f35b1457ccadee3f42fdee7ec943f683111624c5262cd2e31d831d2aa3f457be44c5264bd631d5987ccbe434f0dd578dd618cd4b8b123223d631d5994590cdc5f9babd8c3172f71f32d4792d186645631d1baf9598bf186dda2caee68524a1e6859b8858591d24a98bf4636aa44499305ee578cb5c9691838d51e3b372764b4b1b05fb0bc192d1664de9eb91376093159bf442bdc5895b25eaa265962bcc6cdd831d17313b9a54a787526255d990a5149dd5495a1e261ba954ec3e59a59cb55e4743d9661c5973723a475b21365b2b5c84bbe458cdc3a9824b50b14537cdcab831ab6b25a25d7e475662cc9763a153b6193122b1125ab723b650d56cb8490c94408a7c75866c8e996d5459cedfb33)))
(b 157
(k 0x1431322cea6cb17e50d6637419d44b71ba63e032525652d8259d166e2fc2e27f2eacc63cae5aaf22296891ba8bf25ac75b94b10ef944543a2c4ca2ac650ca5d16564762621ca29f566495ba4852d25775242b713326c958ec32221dcc2a5eba25c49f1eb712e8396a0217f6559b9493a3a29abf302b398a5a27711ba859cc45f9deca4acbad056e58ca6cae4afd1379091da984ce0c4de4245c58ad1a4b105922a66e62b472a447192160cdc4ce23133a89da6462e9e7b282b12271115365953b79fa5ce4e70e97312e913226992c631d5d9db8c49e9ac109193d4e8658c7ea84a8abcc714d96931a5c9e56d3)
(b 175
(k 0x9310a5ee3224dfab915e1728507131abdf22e4cb0e2bb8eacc4b83e98d5edd0ee32d5e2ee3ad31fa3f4d62e5663f62669b1c5d8cb176968bb7e861d66331d2324b6a25164ef959893be42ee4f4525a8ec643a853ab976fd5f9131f2f72aafd6e8853f45cd972724e2b5771d698a5b0c88bdc7ec4c4ba44d363a045c8b9698b9c68a8954f61a74329ec74888c94b59b0c599735123253e5a52e42c77c8a6e2c245662eafd3171949d6449c0c2a5224cd734f8ea643e8b7c74c6848ba68b27145b9c645854250eaefd5f8fd2a2851faaf2eea12a2c7859b9c9c1f4bba4506544a8a464e2e7597ec75a64dc93bdc449193588969a458eb1)
(k 0x232d310a4493365c747c9198e9c65051169b945ba4a34c659334897369b947bb049db8e2224448b1c8524f531a6c10e5a7b8e3a4742ce96c318288b4caabf45c469e6f96555c6692b262efef71521531d19647567d3b88d3093abacc69b2f369113b7c8b7e5e23134cd0ca7893e34a1a558234c34e235d23b1931dc64853b31e2d7b7151c6e0c2b8b2b228ac1487165ae9e44e767511d658c35983ab2c47526b3c798b6083e5664057269edcda24c7cc855b732ba514c1d6766564e3c58cb1f3139dd0d32176ad46457b746598f2837b197cf48b1ad3226c71a6e32025457225c57b2dba31f4b0874898c57a648cb2d66718b324459b0c65ae58ef91fa4059aa18fd1678b336b2182cb938e319773a7c751b37))))),
⟨(b 172
(b 176
(k 0x11f23f6517e1fc53d943fafe3eb31d65e4538a76be0622604c12b2d71a3550af15e815ed1e3ecf31eaccc4a38aad7c5fd1e3e2967651e8723)
(b 121
(k 0xa56ec6c8db7c39e374329619eaf15f438dbac5e9271af4b2af452ab4f1933751d2a2be8633dbe131a5afc5f966af5ac7c5f8af5997d6b8bfb2955739b30f)
(k 0x8728e4c642e71664449893b67c85ce19e565a3212b2c18f84f5677f87abc2e5794181f679652e68314618c6eb33021bb3d4e4cc91de459b3d5e19f1710eb30be4c50e33c20d678117b31aaa9c90a7c33eaa4a5662d642afa58cd2e6a510eb319e3753243c8487cf66ec916a6f8d729653dcf1ba18b2acc8db7cd79d85a992e715559b46661662fdae5656a9924264cdc35ca5c85475c966e71ae46eb62b2d751e86bd8fbdc9d85ecbc59d7b3b5293b6b94f2d65657a53e9652ca398115eb35aaf6c7432aa62d7a5556917f6752cee3634448a6468a6ea52fad78785ba0cbe8b357afc5fd942fd2651e625f428f81aadcd9ea72b2286a5b88afa38d0adeab3b8b92f2973317a37497cc69663e774f0b1a79475ea66246775b26232436e3eb24c56a53e6619f59ad9699dcdc988a7b28a5cfc5ed1e92163a19dc5e42eb)))
(b 100
(b 176
(k 0x674d2aa5569f8d0feaa85c945b194a0caae44949213987731a6f143a6a0c2fd0e859ff02b317dad96b2e67532e6e2bcaac445e53313a195517a57c7c6f8e7578d175c869e2cfb11ae44dd64ed93811ae485d76985b3c51e765cc68dd441d56663ae162bfb93034d18e5de1e265b43459f5f31f5317e81c863f3111317b1f5c9e61765f06f956b8d71478597c85e14658cb89e548da3e1cc8fa3f2b55678d7172535ae5f23e89e141be548f9b2cad550644c9bca44181c32f1e32f8fd6afa42e9acf29e859fd675111f10ba6cce624c6862b7212534d17f7513b758ebbf91f6be569e53c5469f1f50eab23)
(b 196
(k 0xce2cce66f10e6e863cdec2832c217ed25994f41b3c3428328acf14e3cce62f507519988333e5f110de7245cf433341a3e47c5988363a6e29dd7338b8cf0a2831cc8907f41b1c41ad627311a247e863ddd64853f1e60b78599cc592243a9242f316aad12157d3e6f23)
(k 0x11717337131a5b248dbdc90859ca439f0a4cf0f318986f242a77596d2534d9b94b1ef4326f11179a2c8475a9f3148efa5f083d2971a28baa3c2261beeb4933accd89ba17ae759e948994b29f4975df652544899131be144a6eb9522644d066c489ace53a5089a0e937d98859cc549192525d77d909cc2ecd2cce2e54420d7f33898e7322738a8df4b1e9636f71a55ebacb18adb985ed0efb0b2664cd7a2c7a5689a5988d2cce17134de5246c7bbad379194f4c4c893bb09b1106b3a494d1a2f798e145f8bfb0d1642871464de4e31c7594f9ba0c2d51b5fb745c95775b3e4250c7b91753e76eb2433791da4bca92a894d0f62e4e75117add949693764250ca8bad37918cd292b90bebb1d74f31e62af)))
(b 92
(b 196
(k 0x31cacacc68d4454676546272f3a2c89c9b8981678c917239d931b1723267651e6f1fa8c446791b2366f2862599129f95c691b59506a31ae898cb1cb4f8f94f8db3f0251c6fceca29436f8b93969f1f0d1a293b56c4c688d1a7c6ea32d1225fc2668e4f6b2e7998bd878b508957ab454d5fd0937acccc68b7d4f8f95f276af8e7a3ab333172df8bcc4cc8675984ff93494181b089e493e624c4578c9318ec5694c2e662830d1a79794cacd9f211ce20e2e45c56c7d5e39c50e3eb9206a5969212871f7b93745c5693341b442d69e2d62eb932dca47c8dcf45960658e3f372d610785b2933989659b91b9fc5d9323)
(b 176
(k 0x8329e2a74f09e83c0acc41cc53d23e5ce663ce862be9e44e6263c88d1cadb96775129e56d9653dca53e468d8e58595b4c62640c99c4d799e95129f5b15172cdc99cc4b593d16bc7cde67131663969f1bace54ac9439493129f511ae892fe6546e1c4feb319ee58f8cf19e6049dd44fed78895b2862ce3ebcaec568a1de6a36b185a88712b2d1c080f6a448acc545663270237ca9b3338997915bbcf06434509e35d4616647e43791298588388ec4858d76586b90e459e5e459d3d1b29e53e3f0b28628d9711c08a7c7c5291f6b99711a890b0cb8f8d172d3c9dcf64765)
(k 0x4849895194c4c9895990bac9195990a9648572444acc85d76522e485ee4a4aecc62642c65d0c9bc443586f59c842b853ca8d76e6cfc2cc5232fdf49486b70329d290b10f94cc6fa4a642484a893d8d8d190bdcb9a1e09f638d8bf8b84cd7f312ce42eb26613c9dc2e5220e629ec4f0a2cca1bacb8c2d372533d1072127a51c59b266f23b2a1c4c652151498a394c4eba24e422971b1cda8856a4e63139e846d6ab3121739318fbdc8b9294c54a4a5662ce42eb0b62ce42696525467a2e6931ce9118e598b3a8cce6313c2abc2b6263442cea25465f858d99122e13fcc9b199d96b2cf28a4ec966149996f9be64d62f34532a3267630aeb99ec507619089bd7428ebf3d2862fc8bd4487cf6bf85117998d19e9ee2b4a795ab59bd9646e5)))
(b 188
(k 0x4844188333da429f214991721edb34b13605664cdba524b8ad43ad6bb91e77d98a1c6b91f988b930b1367cb48b856c459e60566e524233c6e8cf5995c8b92989a4287d291f486d22e4c12234712a19f6b75851ae5cf134865a4848f8bf88e0441d8447cef5172a7c4992125b515d99ed9)
(b 196
(k 0x1ccca93c2e4e653c9bf16468b0b396a3c2656a48c91cf54619ebd4791f11f6fb6c44b25666722616b51988c955c99ad64612e5a22f6590a1c6e815b238daccde2cea24c46e93ba8c6c81a1f239e95127a30333a8c4459873d3d9e1971fc88a3c7c8fc0c8fceea32d26633ea22b5673119a2d57257459de45cd453d8d8a9c7c1ed72e71cf1748873ae419d755a53de7233b92324231c4aace466f2ba4ec6ed26223347bf56475125e2b48bace62cf2a231e6240c66c3e473d33abc4dd8e26751888b996819ae45ab2c6db1c6da0e46d9)
(k 0xc91236597c12e4769056afe46e51ca15b6d176cb42c65c6d9e1423253e176b965c7d662ecd9216192b38fa7ea2394d9081ae63ecb91cb494b5a525ad279231ba36cc959ca4ce4a642374458b698d44919bc73a1e4b6273d17a28d313b96b17a42d9333192bb286f3599bb295787ba5b234a5b2226b32273d1664eec32115f2d26636f69759ee47e5b2322e909b635c9d88ba5cce261e6eb2b31f96cc4dd5f82d63f630b58dd8db6ec7431ae57e3f4f1b70b4dd3d0db0d775d3d175f9473648bb2e6f232d231c99a0ec20b975afc2e57f37918c91b66f0ada4492bf27d672129e5645de049bd463e8d93b11f5fd3e462fc9986b8b975afe9f2390cb6ca87)))))),
(b 92
(b 99
(k 0x2c497916690fa31cd221075639762cdd2491022c8a33ecac2c88312ac7117bd9333fb34d734841ccd4a0b2bf3ea144bef63a8a322c1a516b3a0c20d7e759993722e4066f8f0b3c4cad6792854616eb25eb35d824acdd271)
(b 110
(k 0x9311e5b0e27f15a2b4239d4da4ccb615a550b723428b33fb643a8e13885b0e25ec927508ead2b27f15a24ce3472a87ea465b34a2c898eb12a5ecea699d95d25323619eea3)
(b 187
(k 0x47c451748c51891a3cce0d2b310145ae5d25dd9c929599792784a1e4c6268ba473f2665ce1e444117027bafc1a52eb32c917117a2a4648d67632120eb2514ccd723cc34acd2a4bd2549c7bc8dae8538e4cefe5666e6aee64a48bc9493acc2ce4b0144c9dc8cb29652b345d596587ccece2771145c9dc4d23bd9c49990fa88b9c450ba2a472b33e3595121efd9992511759172d528e8a213258093b9193b15d9b95fd59479dcc626ad)
(b 198
(k 0x745f9232475d24e8c918a3a28bfaea6499cac9f895d05b249499cfc99c04a91fce230c12f6349d0466ccd0a2a341519d49b945959271672548ca2871ee923d5cae1e54642f3166167278790128b2f28b2b889011174528ab38b92f89ba41adfa429311d34529f011115fbf495c8d161e49b925494b92b48c7093ba886d46ad)
(k 0x6915e992e6852624f4c7cc5fa2e446accb8bf45dcc68a31f25918f320ce9a89fc5162e59e7a45e7e56e66266cd4c58ba7888ae487cc52321f5195b54918b3a295d22ed9368991d27fb591722f5114115e93a896621433abdd34522f23a380e9c52b6a8af152495b23f491a5ed66d30224c57ba68a24e024f5663e5411263cdd311a8842a5e4747071599fc5769e56e8e5c67a53e820d27110b731d2d9a2b548f852563650a4fc91a827124642e8a247250da142a9814591142929a885d9c602372f625711a28b380917919268e1672508b24a3ca38b31ea1420c4e5d9c447de6e93f90b23f4f27a0dc9c2e68b2b6a8e13032957494c04a0d44798c392c8d476f)))))
(b 110
(b 172
(k 0x9108e47a2c405527f0a31fc92504506d28f4cc5f94141c8c28cfe43c05173b12651933708495f845a0cfe20d6622c3aa44a347b0c5592b4584cae43faad22cd27e11616522eb99843aac2189ded4fe8306745afe460b2489fd664dc26e713f9a459a44488d28780ad44190f11ec399941598e102f751161fd06471c28fb487505f7905e5648e1fd1eab9186b10e15d073323c49c8ebad9)
(k 0x1291b3231475d091b4a422831791a3d012265062e4a513181a6cce2215189cce6243c5a8f961e048bb648bbde46770b315723a6891908755a91f29f1d485ee6c88b11f9dab448acc23a9199ad6ca8726e2c64e40498acc59a0283a78832621d459a4702b50915c98f55b341575591b641237591b0e66564b2d75c517f9d0ee49ed74d0a32b86b5fdd6824a498b3448506d956c24a88ad2bb2715b2b1472f15d6ccce3a44c30d6333988246eb33095a466675a0a42e1))
(b 98
(b 188
(k 0x1bc57a4c4887116a83999fc578453e4479a48d3f8731062acb6b10b6932022559e28c1ea3c499c506559fc5d8cf3f8219889346abc6f250acbcd320b6f70d2d94887d1e6591468324a3dcd9d9a76913f89149943286f724ed9589dc1c51a11abb08d3fd24fa0dacf11abb4c8489cc7f1321bd46bb7b8bb5aa1c90848d645d88d57921125233b3e8bb2ce9115ee911f799674aa8c1f5e6c17b857a4c47a459a20cbb5bc2bd469535d6a57)
(k 0x4f49e9f42ecde1240e2ee5f3b0f3a8bdc47576b52262fe3a4f69a908bb4bca4c7485ab63ce5e2d5498ed347997721baa5c9891f90849ad8f711a99176b58e82d5fb3124e2fed26349881746dd420cfe8fa8c752f6511f7c891588cd1323f891d0ad65ac7dfa1dc366be7f1b250485d64b3d370e21f17ce8d9a1924be8956c8499dd6d2f19a1432cdf62e3344bb66b31d9190f17e3dd9f592773d157490498b91f8ed96032505e535063033130359928c356927a094324b315a57e494589674c4fb492b249e9ef729ecd14f98ad60309))
(b 104
(k 0x6144bd1c4c51619e8a91049a45162635d4bd642b59e15e48ccf45385222b4af106a9222970ea3b8754b9c2246670a6afa2a44fa1732532c919ac06a8348ac454845929c4a28917c8a97083b85533a4562ad4589715f6b3021368a91049488489dc1dd2325458f34bd65333b1221c5c220c4987347a454a51c9589524ce2d509338893b7a455e4c52e122a523b594cb3457891d1cce0e7410a64988f58c8d222e2b128a51647411622571d11d91873a2d0522852650628b4347c495271179877282971622c52f691322bd264751f58d15d2f727a27a854b8938491f15a3551e1ab833330999d744b84b9d52223dab699284587c2dabc22cea6707548a5c4950b0991b0c49883a28989f52e1d4d706758857548754ba0c6aa550a1dc9320d321d43aa1c488ea8b20ce2b5)
(b 146
(k 0x4ec9924a4841233b1ac96225963a8f12e4bcfa33ca2abc60a5d259d8aca5d321dc92abd861fc3ea5ca0945929dd6ad704c866576926b4b843dacd90991628b3587db5a5cda1c2af15e23576871b24182b9751e971dc3bb0d2238470b65aaad11e1fe2223c889fc8e2acd9246c33b88b09138cec993650eb90e23f860aac9e91123abe4a15a48abdc24bc9193b92c2c55c7457c7d133b852cac23c9c4c88b95c7c8fc8c9dc4d2ecd)
(k 0x335aaab21228c5591e4a19c19d5725a29fc16aa33aa1c9295d4c9d61fd9a56a5c6c813a143f858d1546565333b1564ac48d0d464cbdc61b657228c4bb6428e873b568ab2aa25d859292b569e6470d55284a9fd5e5d1562b52e2e58759106244e2b5669dc909b20d75d4b88be3cf7aa8d915f5d19b4119a50e76f3a2823c3c2ab0f55e74eb27ac30b1b39438bcec8f95950d72f72765046ad1d3bb78c3acb364a8f1119d94653d321475d22c992273b4795520c4be1e4764e7d14659c92051c3e4b673892560cec122a94792551bdc53e3e53d259d94f97a644c9313b88741ad5ae49cac93110ea3a1a2c44dd73b2ca9956843cdc41a2c45aaa4c451d14ee59c1dd4675a2e4a106ab086a343cec246b29924ef75c8ad93192925c1abc15e7f929ac65892d6c678bd5e4455677122e123a496aa24acf888ad70a3d9b01))))))⟩⟩⟩,
⟨⟨(b 178
(b 111
(k 0xfb47453b142448b38af489a3a2ae4d0b6692ae136db3da858a1f44d9554b4e2a15ea8c26883a449b3148da9dc223a7b0f2424f65b1228b20a1af427d9059a99c268630c65f3e88b914daa350aac9b93712b1f23e28c999c6964cde64ce0e5b8e81bcce891a48f92d9d91fb7913a59c496a9cb391f34a54acbce0247444cadc7ce38111d8fbcc9991596c1d421f450a2c8fa457ab3)
(b 90
(k 0x2845e93750d54a50696388fcd566122c514247e02b3142c711880b148facc3f96ac73995116ac71012af35628a111254d22c563d54bef72aa0bf55498b312222455d225faab158e44ca888b0beab6390718e2359d5542db0b3508b326f152ba2ceca1c7af1f46dee6c49a94b3e9359b8a5a6e545ed76269b27644edea98afbde3f2d1221a4c0b6c55a4542306246af5d113076295d2dc2db1536314a997c999cc5098a9108dab8a155b6c5ea6d8e23f552af6517a23e71352f323e9510d7caa95508b6548cccb294b287d794dd49bb344ce52a559c7454d8a54ce21376523f290f341d67353491322e5763efb23a5763f298091707b2f84562d748fbcc6dc1d4218c9d0634693ab311f7b881a588b898ab99ad44691259d222270604f3aa843290746a46aec5639c2d3)
(k 0x1cc4d86755c748dc2480899d849b266b38ed4c4d95d1674b0fe2cd22c78e94b27e9189854db47face2e31489a9c50aac2e8a15ba6c1cd562ae122ac99bdc9ac762e1762613aab8ab1cf218eb71222f1369d0e68a8a52cb438eacd2b3718a315421cc7bd545a99962c7441e3b094988984f8ea4c0e6b72ed1c558ab48cd414ef73986b24526b56391317a374246c75b4717b353ed362971712a1ad221cd6b132aa4ceca2cb579a86bbac7567290e224c24d6a55b1ca5965af9559994f2be99baace3a2845a86b53a4c5e891508a9c745d5ab1c0de6a8e8732a71d35acdee12ab312254caac1d66a114b59ad5b62dc7989127accd10b745b147d838c74fe2647148af45996d296b38eaa5362ae9b18e18e5d22aac358b5348d1638c750acda71f)))
(b 166
(b 198
(k 0x7b0dd8faf443b1c9ba2c828a1268c54a87f09d8eab2662452a2846888b4c9e622c46a458e6b2921ff533493fa19a2959b9351a3370a94c88768d7c9add43587f4a90f491222458f338f93317d4e97d3d96cbe8389ef161c4a5a55a2730ee1ec8fbcd1926f4b1b937b2a2d92b310e315e631462a358e4a85b10ec70e24daf49f863d5ea6c51d863cdc4ac8d1647c2d93754cd24d4a99a48faf4e34b0b29bcd29527e26e3e4fe6ef3137a193746b1d66a3)
(b 208
(k 0x13514b8b9074ad4ca991b92915968bb22e62e96a9ace6ac90d14c923292b3968a915662d6a5d9dc31ca5ad71657d525dace6b1f18e31ca9a55662644a974db1cc174db4aacc4a957a98a9a57622cdb654d8e8dc5855974165b6b323e2c8b346b1ef228445516c723225b5b296734a88763acda337)
(k 0x50c639554dadc385a650d42bb0dd5e85ad752609eb7639155d8a18abaacd446a872923254ebb37ca88a8ab64cd468ca437632285764d58f37c09dc654aec7e66654aea4ca1c14caa8e521475d151cab1e6e91a2cba94b5195517f8cd4c92971aad2c8ca9743949252bf5528f492ca265a3432cb338f84d60f5320f3f07dc5d2d9250cb5c644d686c79bacca18c72469b5b8c711a9b13632546a15d85b0b69131c247195ea6c549295a863cdc6cca7529314a2a536294c950aec4a89ad5f02ab3b84563f3318e31ea22cb9151a0b290e62358f371e7234591b152a3112c91a3372bf1f31621e2e5ae6e63e3f192f6266664cd929b89906e898fbcc23eb56988d6d9532a68d48b1c21c8d22457eaa9164c1c9b8d14d87b48953648d1266a152a55674f)))
(b 154
(k 0x11322644d3e48c9ac5c69c6c9ac4edea31ee9194b1eea38b9398dd4c9695324659e5b3b508a37089da7d7ac92cea3a9e5a44fd7cb3c4c5e8d363d2e2e45cb3d7c89a5b359d869c5e872925a34e764e4afca4a7cb53e2d5a244dc2136bd2f7130a15ab4e871f)
(b 163
(k 0xb518e376323766a8acdc4991526a934f8dd27293aa893284e5a668670c7c399551b3612ab51498a92d5bb2907d5e85f13e5b13d63a1d8a26b61273251538fa7263125c0a2d42a3146439358a8baa1c99d26522864a4ecaaca428457378cacc9ea460762f53735b08791663ca1c5e97b24a7e919b94314263d23358f93719a5d68ca394763a9638d9c1cd6ad194c4c5994f203531436145438c8c70ac32551863acc50e6b151ba41d672548e3e31c2f859a858f3548e6e16add0e2a32c2c720e5558eb394b4c5989328c63aac518aa9b58e21e3247e0eb35087f2ac41e3e41d12b328627d2221d42a36284fa4c38acc51a856adb1362aa21d42a36287114621c46517553d93edd038b771e9b5e8e11464fa857626426b4cc505f9ca0ea155848b6c554b68909123697012670f0e2bd08e53816cf67d8c9331135f83a8566c9)
(k 0x1152cf0f20e0696296ce1b78c70e1a5c566e48c5ab745aa8c5a95241d42b38f8b70b1e4516a321e52e3e4d60eb394b4c51a324a63628451d845656add10e13eda2f63663ce2b38fbdc8390755826b078fa8494c056618aa30c6afacd8edb22a48d4234c8d95f87c8c91c55562f45db4cac91b80b145d91527e1c67781319161c6b2a15190f2322368fa585b22eaabd6e88ccec9fd7ca594f838d18fcd48ca3e1c636bd277011e646ca7cd483cceaa4666e1a35996c3d66c9))))),
⟨(b 126
(k 0x1213444055a1633d163212430153b249192727b2322b191438cc055a48c41a651513d8a9159093da88912571b12747ab63248602a7759010ea4cc99a666e27c91c865629f218ba9d924f5215445686313d3aa8d1e46c51d148dcf54e2c26f2ba90a9d07232421d6470111e2429153835c1456a4d5f1973ae45291914b0f10624521127015393ee7099c854f175c856c058229e68c6c53c8c52917488a4b3d5a53c73c6c73ab54f1957b340a7155890f246a093e50506b17593322a5cbac4568a48e830f5294323e22dd64f445d3e1eb11164c49dc8e864cc9dd0c4c6874f87931267157fa649889991cad5abf)
(b 131
(b 162
(k 0x5645e93e2ec99a1d559e8bb17a08d7687556434524a33c58b24bb9b9a225e8f5ec645e9553b92e4f5772313e48e4a22f232eb4113156a1e9a48c99c4e7a90b1c9087fc968ac88c71a22b66f191fe6066608d7745267214388b5d489c8e82bf)
(b 92
(k 0xbd28e8917daec4c504176a58b85389df6634528a5164e504515472f14731898bd22617af79593baad45018dcf4c08afae8cf808b113b4493ba39d44ee8f4f1ba2be82bd31a2beea5068b2b8b8c72fb454061e82c941baaa17c2fb748088747b3c9ea8efa20aad24a5dd1c416e7591729128d5f1910610e5641bdf507312b22e6aacf808cf10f618c9050bf7da298e57464df41febb550bd3aabdbb21)
(k 0x80c9443c82c2ea643e572317a6397e52e032124249443c857e2424859283236898b4d2e43013749291391945958beab642bf1139891b44e7a43e4a3244bab642c74cd5c5064a20e422f445c5d3d08b8bc85ba294aac94aac6c17b5d98c4cb09472bb7d988bd6ec8602604aab752714d89cdc6e8af4f959d68dd9e9692aadda6cacac91b6ec8633491252d7235688cab444ed6c99b8c717f1918ec9958958b845d0c6fadc46e86bf52882a8c8c94780aec5061e26642bf122414aac64b4c84dec75894f12b8b8a3122af8cdac82ac490955808bf1baaf15ea38ca2c9090527b2bb5880c8caac66862470558a657b3b24253d1b243175c83f92141aec48656b90fe3b88dee51ebd9191324625723828b98d8bd89d34b094791887aec858e2944992b91c5c5ec4c8b92b91c857e494688bdada6f210bd98c4e02f7)))
(b 111
(b 110
(k 0x5f4958b6da64a9f11782a2a22f138c969087d06478d2669192395dd45060b5d1139b8bec4c91d56571937d34588c12275543933538a74b8ad12bb2a4cb2a9c53a5cbe1631ecac99c4d3f3d27a8b84ccdd824648b85f99cc627012566f8cd8b895dcc399b6fa27c509cc9712ea7ac8b1126cd29e064ee2b21)
(k 0x20c4f837adc4ae269f41c645baba5567a1456792e4256451c8d5ea714a25439ceaa55b8a314aa75e856cdd830114622f133b8df1134fb9c554eb2b10627dce4dd9b172be325f47749e555124ce273d24628e32af1228a917a285dc564721538a324313242bd22690cdc92867a9e424c62660c5e02b90be608a09dc959bc5e98301519631625f5744bc854e1d489a8c27b4f3e9334c91951917a0ac53e44c216564ed4a5062f1b1195188590a7c5e895c0c81d8d0a23e994a8a35294113ea115d66da5238bc9451889a8e7a90ccd5edd))
(b 141
(k 0xe33744c890cad4abf29ec7242406861dc41b3420d6eb91b248e42a72ba21e9ac70af91a82bf8b941282c77faf444e624ae2e516a23648ba44b5922a7106a3121438a33b890a1d4ebb1224854eaf91913486022dc99a4492abc46e7aa36e85f08bc8e9a90a448d93148522bd13e48c91cac99c852258d46b963b9c4862e25657a9d9a127412d723177155f84f666a963b442962ea89432ab17282bd2431f9194b2431b2431f80882a8499a2e47d32b92a47f823adca790af58edf)
(b 161
(k 0x954cd432865145ae8b434c899958a2afc9ec8c5d9438dc64989439bc054a2fd1b2548da945d9198d923a0d0c4567b335ec3c336624ec5393163c8666242a75d8d92474da0c5c52aa2669212825042f522872faa515aafaecc42c3a543c557e21c988ad43c858e6e9218cbfc8d933488a75790120aa713e4663646e0246c99a648ccad22b727a2b51b8cabd9a17cc191f4a95d12b6ba1a674513799c84a6a664ad3e0eaa725577632e624687ae937b58d59996b95a83175c897146ad2564cca35e93b2865524295262ff56a444f8becc5222829ed8d46b963b9c5382e74943a9d764048cabd9a2ec20349988a5418d9919458aa1c98a46af5f98ed1)
(k 0x1191a224632cd24a2464252982dd1fe5a45dc8da25655abf1435d89924ea55688bc64406a6998c3aa74f8bc8432923177198bcac2ee32a573856d0ca3c7ca39a491923122c790b9c50d5a465cea56f87b14e514da1834556895d1495c8d4b0f0a73a85fb34a2a9d7b171b22964648d4edf2ba3645291757a3c9ea9e4627c4fa8caf6e891a2448b644f656a363b9e82b9)))))),
(b 147
(b 95
(b 79
(k 0x244b50eac311dae92316545c76b22d642c72422ed562d63a3f45dad4c3d9a0421e2e6d62aec7c5926b255c90d2c92daceec7d6a951762ecacd5d164c8b953891cc58621c63dcd4b101a2c7d6aa918e514a5c3e4a5cc5a6ab2989859cc4d31a655e62c724b011a7458f969909512c34312563c7d0191cec8e909b58c3879019d82f96145a3ac74889db1c69b0d4727)
(k 0x474538c314e34d874f288d340493a3b5d0a27b0adcc62d022028b7289dae453b1d222d22249d3b55836d64a2a2e3b430b29d8a718ed92033b368b97294675123a28952b3b308ed66674fcda3e16b139d8b1157ac922bf15ec31225168ebb13eb909a5acdac70da2c9015dad4117575f8bf093679455d8de8e17f1d728bf48826a2c916388116461202bb5a8b71618ee121329296406bb2516b1f1fb2121231d3e7095d0db8b58c7424d165787ed1d9e5c9475d8bb5ad16e613b4592ebf0ee1fb4f1d73b1bd1c2a44b276555f89f5c9b43b2bf8eb9422eb2c709f8e85f27677638b980ad4ea99))
(b 99
(k 0x47491a3adb2b22c6d3888d39494144e46254608c1c5d163a8d11a50c5d95969a345f8bb59899388d346e2d4f8e8c7162d3426422ecb9ece274b1258092f6989930325a28c11769989a433b27631c34d728d4298f1b79dc048094503b9642b8f1e9b746acc2ee8a578b918f5d8f44d80afc419253ab1d331f)
(b 105
(k 0xbf1b636f465acea2c6b67d0fe1dc43acc16b1d330f24a24e0220325202f30aebb599090d947c94ae88bb5a7cf363861a7c3cd3e186a911d29a7cb32dd6490a3a7f0fab1894c3e7693a8da68d)
(k 0x4ec5161e44451622759da640ea6d6c851cec3ea3e1fb498788f94588dae762d2ca5661e27c88901aa9dca2a0257e47259d9d532952ce244bb4c96b23e990c7b590923ea742916c622c5dd94a292559a46d94a84fb64a4d64215b27f0f6bb18e91938a5c3ca087f69d4c27eb23c95e5d98f0dec7489c4928b324b2357891c958e1179380a66768d17631da69f86991d0aa91465164e17314a14ea4856b17f0f21f3b3e88ee2c4c888b1db35b4ecdda96406762ed3bad9f4a1927a991d2b333167454ca7f0f18e2fd331f4a8eb19625d76b317662cda2164e26676b923a4ec88886a69f90ad3132497164a91f122d9938999db1d1ab1))))
(b 131
(k 0x16ab312986c8440e424859287a9c918ad15ab5898ad59c048789d923b5ab62690be4aa903909035cbcc879131e6c3166a3887c9606bb568b1cbc8ed1c86c85724b41e4c2b320721649132c72f0b1c961b4b2268ed0d6a8d12e4b62623a23532b392898c4df221ebb23b471765ac4e02db09db262230e1e4742d64a56e067ba390315b3b49c979592e3031fe4b0f24b231a62fe4a52c1fc5a2ed1bc550efe2645f9f68f1d598ad16a3f63a436074b0c33f87b81d6ca3cee42b1)
(b 159
(k 0x1030d365d4c638b349c42c0d63332e631d32950f91f3277291f1ca226a34685fb9563734a9133e6a66cc22c0cdd8c1b99013aac6664b4accec6192d808c77c8c7539035da34728e59d92581ac686ad)
(k 0xd3242a7222f90ea48dcb010ea206755cb2c3058e2030d1662ceaf1d369511671da7921818e53064eb119a29dca26436d67734a89f0ab59a14db19699b18ad242999998b27612ebb5f8bb598930b39dd0c1657e7524dec3a8a7a857662c80dcca2d0d26ad10a40459a02ad10e40556e39d951141bfacc66c4c65865acf1ea097b97cc432d8e4c6033b10b21b9859cec504599c46395549a02ad9ddec63b8e8654501141c099a2bd72505a62829163dec4059a1679b63b8ec68d29e53f6e1d4a3a5c5ce9e61b9457c85c6b113b6986dc192109acbb1921544a3c042b48eaed6690e2c8a53c4057e1358ecb27713484a8a0263d8cea28a935fc80d8ca69019dc4c84931c7b2c56c86e6203b74844852a40677732036346a656b1f))))⟩⟩,
⟨(b 110
(k 0x2049fa2445d4671146c513d51862a8e22a111a4c56a2ac2ce2ec51378bad6ce2348badc8b85999ad4ba50c5acc44c56b119f967072b726263e16b538a4424ce25858a85a6c8f92d2b311a88b71170b918a10932fadc94ad4ab98c245e64622e6221c458fe18d0f252521fd1b315986313b170a9a44cf31559370c76d07661d6648d175526a236c245523aac5ca5971aa9372cf4b313333494b6a6872526e4b445cdd47110b69bc661bd760cd6611d464fca69bca34b88955cc56a4c440a3c972c292897889179b8d24fe62a308951aad8ad31122252e1a4349c989a24125129151892a45661c43b87f49a34489133f91738a742385d89a8d9a1c4348575173338a749b11626e5948acd7a27422d261256622e493ba4432a042094b9f9131aa2424869458b312933a2d3a52ca59879ac4d4622f3125b33217134b9c56ac3)
(b 116
(k 0xb517c26d2c8895f1528b929c454446c15762d4c3a947b6194b24a7b16d8b917829c44f8a91334b9294b82c1d665554b2ab1322483b144d93b548f65658151b0c6492586919b6a62bb20a0ca9924b4b2f91321699e0489d2c89d0ce22672583a32b334cd48293f20b355448b51881a8c2ae6a49098cde2e28e2353268bb24a434b3989ec20ab38b917929259fa8c5184f5da66964b445e6b4b14312c4c50d6a9192986923829239283bc144a697318b93188aec92933899431f73f27f134ce2e4a50520a9995594a63172764a62f25a5acce248c4592511b1738949494f6b38c8c58abaaacc3dcccaaca459c8cc58a4aceaa1a44c8d22ab3f38acebe065afcfedb2522f0583a848d8a89953230c94aec665422aec5248ba28e364dae83da4ab38c859cd45995586cce0f0f)
(b 98
(b 161
(k 0x48c294e2295b32f8b6c65922544a974a58a5cc54a297315a9c4d3352764d4be1eb31a5923193314aa4c52844cfc52a56630f0f64e45922e4dc327d10967151988774b2f719069aaa0a952496726b4321a27a5d6ab51123392f94396cc4aa81de6b679c9438cc5ce2a1)
(k 0x4642f6aa27ea1a1c944ac2c2967f5e8a34acc447e4a47e16838b89c491c5c3d9174c83dc5f0ead89183cd4ee55445ce25f15598d2c8294b98a55074993920e41d22c58784a51b3b2764dc1c48767469194f8afcec4ac1eaa23fa3a1c949f894c7f2243c9cc7eaa43ca5c7e5b312324e6da4ec8cbd49dce53e1b68652e622bf070da27ce2434f739aac5d42db23224b4b3d93b2634b27647d1f5511f2d23337348a52aa950ce892322e94f83a461e10d8bc1c3da55262748ca457a4b443a5483907b694b2bf07aa9394dc1252a4395f2fd564a5f555989ed42293792ce52cee47c99e2c99d9d422ce695ec944d4be96cc4a588cd2cb393faacd41cd7d424c57b1738b243d8c9388c9839250fa22ca5b24e2bd26f0f2aa2d3173bcd67217d0717ad921671969051537dcd44893f38af49fc3e32c3))
(k 0x24c8badcaab24b393f0e35d4662f130c72d2270914617eaa28e5a84cc4436328992d10950bd50d5583492422ea19c93120e4b662a17a92586b6d4659c5199228e2717213054d85eaa52307b5492d51a6d86c516e1252252a123a4389359ca3296a6d86cd)))),
⟨(b 110
(b 172
(k 0x12310591b9c2d60b3726e52dce265be4ac20ceb1f2eb2d23f372ea10f1f50d2d6a5dc5ad2c82a4491bfd5a47c8fa844bda44bc8c50a3c142978fcb425d434b5eb0c41887828ff2070567d1e17b411828750861d2e6620c5791ca0905739a78ba1e46b912e50d4247cb4dcc8fd8cbad0d23738a18788f105439694bab44fae45e9234ba85be2c482a3c58c8dfedb)
(k 0x141256c315ba8d5457e3e4af0aa6aea55454bdc608a15eb6cafa8a5c5e8918993357927baa9c99897568bacac556671b0b5122ad9d9554b95d53c4caa9055550e44d4f23739151b72717225d87236fcf48b8a94186db9d1e23d5e3dc8ba6f5d23e4fdb76915a2bc57da51e45c2d62e832762d66f05aed542b54223ead6d86fa85ef754394f36c5ebdc418db4988d236e7266bd37d87691861bf372f6ab234b887246f716aaf53c84a7889afe862ab1399955123aaa1c9594f5e97585a5ca75a89f1234155f552aa1725f959659094d2865d55b238282455b3b89a1c91856abe0aa729a5357a4dd6a97738c315b5516a1ad5a2e542872462b5b61fca1ad5869729dbf2d))
(b 104
(k 0x113137a1a649eac4a1b6c6d8a1b6e5636c6dc44a28b991cf5ca4553d8994527723125a1cdc4ccac445cab11aa5792161c2dfead2d2296998a937246e585895c2db6247438989312ec3186af21624a97257456dc9c9694b227452532d4c925253456dd0e3e2826192772d162eb516a51450e46ff24a49c3aa0d2ec3a089712b92891abe431f123a09450718fda64aff6d8a3d0c9192ba2a43171062834592859e872524b1f91bfdee1871157490c8c8f8ff5696912ec39990b24717a0d1626266cf095488ea41a5c293336788361945a0cac9996d9196d8ac8442e66a1c4e5abd24648e7a22ba522f41a29299688929619e4e972dc9294b448f34ba844995945ab5862543ea643eac420d4ebd7b84952e494f72d0754bb0c92925b4a4c15a9792c8d5ed1)
(b 92
(k 0x96af45096e58945283171be12f458bb8d7af71ce3460a257131a206328b44e3899059bc444ad9a67a0b2da89551ee5565a9298c9391abc24cad13728b2ba89518bad59ae50bd898ff8a8df0b5aacdc9592bbd92b50a674125658c57c5dce45d7b1388843d7457d54b1963738bd6fcf449dee17a83a0c964602346cdc22aff9b8e70dabd89e9427b159b8bd89df456a2a43cc6678879135e9b507550479590f0ea130275541d049e93d29906e5a292b286bd17a48c89d44c650c99af5064860ae737e5ab9)
(k 0x4144390592ae456915105baa1c82c9572e70ad618aac7c90af572df11f1caad618d1668871b69f1435baf48290516aa14389f3b91112b135bb9c2de0a21e42df5ca0c47d860df61d555a12ab724a554eeaf6686aad461a5c89aeca298650deebd28a4f5fe6f8bb8b9135e9ddc625b2119761d55451fe3fe0b2515a12ad515a5e96ac34384cbfc50b9c43945a092b96af56e831ce2beaa43eca4144adce81c7c5bb7e5a37cad08ca792d958ccb6a5a8311272b0c4f6262c656bba29dd7323)))),
(k 0x1132265f05ebdcc931d542aa7131abc5788fb7c25ce6bd7b81ceab51899b6c72fc99857ade6e46db62bc8ba3713099a9c6e1dc8d86799a9d5ec936eaadd13357899ad43a8b35eb7c6fb6d8e5943255e971665d50e5856e37cbaad56115f054bb1c438f76e8bd67afed24a46a8bdba9152cb0563a1c5e82dabdba10eb52bd8ea7ae8c7177134dc21d4236d8e3255f55396472128649d4e48c59663435f85da1d6646c9b8999d65685a458e2e4b5851a9d5e554d9d3d73332362ce9eb517627713488f779d0d7a4ac79a845e84cea2bd79a9cab82ed0eb59590b12aa510ebd99acd922f4b2d0c5aaa648e874f19250d4af311e23d7a2cd653baedae284508d74bdd49394352adc555ae919dc9391523ef70e2c95ea9c4554a1a64e26ea507151b6d4235c6b9dc6badca75eacca18b3cec8ad0d7a6db1dbf2d)⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : (((ClosedState 279 (0x60000288100000000000000000000000000000, 0x40000000000000000000000000004104028ca100410000000000000000000000000000) ∧
(ClosedState 279 (0x60010200400080000000000000000000000000, 0x400000000000000000000000000008000a8cb900080000000000000000000000000000) ∧
ClosedState 279 (0x60000288000000000000000000000000000000, 0x40000000000000000000000000000000029cb111510000000000000000000000000000))) ∧
(ClosedState 279 (0x60000289000000000000000000000000000000, 0x40000000000000000000000000000000028ca100510000000000000000000000000000) ∧
(ClosedState 279 (0x10060400200400000000000000000000000000000, 0x40000000000000000000000000001001038db111010000000000000000000000000000) ∧
ClosedState 279 (0x60100288000000000000000000000000000000, 0x40000000000000000000000000000000028cb111510000000000000000000000000000)))) ∧
((ClosedState 279 (0x80061000200500000000000000000000000000000, 0x40000000000000000000000000000000028db100000000000000000000000000000000) ∧
(ClosedState 279 (0x61000200480000000000000000000000000000, 0x40000000000000000000000000000808028db188800000000000000000000000000000) ∧
ClosedState 279 (0x80061000204400000000000000000000000000000, 0x40000000000000000000000000000000028db100104000000000000000000000000000))) ∧
(ClosedState 279 (0x10060000288100000000000000000000000000000, 0x40000000000000000000000000004004028ca100410000000000000000000000000000) ∧
(ClosedState 279 (0x60010a00400080000000000000000000000000, 0x400000000000000000000000000000000a8cb100080000000000000000000000000000) ∧
ClosedState 279 (0x460000288100000000000000000000000000000, 0x40000000000000000000000000004000028ca100410000000000000000000000000000))))) :=
⟨⟨⟨(b 178
(b 124
(k 0x11b1731f51c8d935133638fa5c5c8ad8f9612ad93131325d9354555645e6e574aeaae3f212c228e2aa395518a586ab1f4b94b5291f115c0aae42fb1015b897121649013fadc3fab58e0d69724a4966e1163e24667b0c8464d344182f8f86b8abed560fa45573635745694d5b9fc5c8458b94d08eb98abec568995c8b92645c9d56f0151bd458e1e53425e17553d5479289f2b74d3ec4d6ba7d8a6d56c6971162e54611556f58f9350ff6d172585569f0b96388555d3626fd)
(b 152
(k 0x33c48652b31139986361459a6456b6e3e217292071510359c85e64842e5671f11559b24548c53a8c6a37a8b918a830e2142b54194b1b717217134b8b594acdda9f1461ee8e2ab2359933908b310994ccc50ca3132522b62659c7dee48c8b8b90d6998f88385acc1769f217d92107f63c7c3ed36c92c6584c61ec8fc4cea45d1f4ca8deab7)
(b 110
(b 88
(k 0x4b49a9257ed542ae6a1fc1786f359463fcd5fa225df1328e198c54096d44c779097ec96c6970be172f310a4888335a9a6262a5f07e0c6ab539b49e3f4fe2c2531ac7f4bc849695525321545e625c519ac7f12f251561fd2f217eacc8a891243152786b1666d4b88fd8cfe22b6315a1ad575d4b546f5)
(k 0x25cb31121d44f4b92537d748985a9d52e20d672d1064a54e3bc3f8b592bf52f2122a25dea112146fdaacd484c94570452788559a4a245ea28431bd431a2497769be9a5f436966455ea670e6970b333835c7d2e4544cd231316a8918697769bc428aabb4da21eed4492e214f75993e5a1cc2dafd92975539556797cb09151f9152a6a7aa8a12974d1225851a6bb699c92961338a71f91f1fb252f96d0b32a659ce8bcd6970ce1cc4bd345e19ca39ccaae754e2cf3510a2b52221359a18a93e42ab25a1b43fadb357794d25af7598b531b4d16a7f7a93714f9f97c48acc1ad0a285063fbdc13e2a3fbd642b7))
(b 159
(k 0xf3227352261d4e230e4a1b6c3b69fc598fd0ce4d22628572599bd565bcf35bd345f56628c4bacc35aad097e955778970895598161d5436d7221557132c644c9ad8eda28ca89fefab376a7c818ab7690313352bcc5284555bb6aa2146db0c5cbbe261c5672d)
(b 89
(k 0x8fa5c6f0993f859bd54b23f639a967a1d3459897b0db47ec848f929898db2e41986323e7b76ad5de2d5366792124a631fa2d5da990fedb59a7c4d8915991f0db77c4d213c91325a90bcc90bee062cca891579d34545eafb51adc13e6a08cb1db5091762aa89e15fb353d48993564972ed14651ca9cd4a326a47c287e99db6146f5a19125fa6884842b25db13192f51fa215dab34f9131eb1f1eac940c338ad278b937bb4a39690d28e3d6c276c5c5c88b9348a3d6aa58ced2c6a759c7c59c55f62e4452cc428852296d9b8fb949e457ce65b53ec9079c7ebf031b6227814f925398db338470dadb5dbf642ab)
(k 0xa328ebb216b32c26d867d54859beba2162ce3e7f7d8712c27b1fa9790b0c5286fa68b37d87f90adc8f8cf20ea318ec22e48facd3228ced252fd6d88fbcc4a566fd85a7c56899598c918a29d93211fa9f55921237531f7172431f5b8b30db5195a3354f59a7ca391f7da425453e6dadc8f91312f5d22efb1377dc86c241e9e28db6c323e326964848ba3efb5390330618a89adc7dfa22e5fe3efb1fb2183aae6a0fb55b445985fb6aba96917167157db0c4f947146f5a691f44e5a45d1f7dadc8989fb08c31fa9f6d9031eafb55b168685))))))
(b 172
(b 124
(k 0x46ca2a242ee3f4728a45d46ff2c247d872116e0e6b7a089f8a89bc85765b4484d71548d562e4d6adc5b8a94c8b93a957319fcb084fbe87b3a8a9282b94ca7c8f2ad46f518e1867d45943a2a1a29444ab452a2c62831ab452aad8663a3eda21625e8ac30fea30a36386f2bf0b61a2c42516abae8a303356b1c458b9a2aae9a2e44589ac7d0b44d544290b5698e5cd1ca288b26b6d8fbd4a53fd3efd)
(b 152
(k 0x8721621e8210f736489981acc4ca162b30faa90ba3a8c90859cce524ed463745c532b3167218fbdc43863a09210b94c99297242b76e8b712287132265725e58f1f29e47e9329598b0adcb08879c53e1c4f69721e4fca546f5)
(b 159
(k 0x8f0feb317227d9231e6d5056610b4f52d8c2957267923559450e2a56198e47ca2851a671a0b745bea7c28d326050e55d34d959d541c4fe2e4a324621586a5b1827d72a309f6281c5738f4b87152b0eaa1ecb8d343db6483b0217e8a2cb55b1a7c43956aacb566ed135b6884d9d4a2dc13e7551ae42fb0c28227e2a875c95623cb2a7d868928232f3725aa361a5eaaef29e5bc55ae68a506522a499ae66e27d232ceb314a41d5228d72c376bfc353295187f5989712f9725a646521ed2eb918ac7115a092951aec5b4deb34383a9a451bbc28ebe5069edd31c518a31479743b149b8974384bc1e9e50532b34f97d122c918f370dd77d144ca5a5169aa3167295b8cd29aa31de4d6463656755122b3cb48a95d9acdd56f5)
(b 110
(b 168
(k 0x12922a67bccaf95fbca526a4afdc494d847ede4461fb351fb3f3881fef2fd586da8716619f69276554b7797e9a98a96db0a7c9a91a3f5a2302b31298f9999f981a599e47ce6fdb693384aac9496935617d5621e525b15ddda5dfac3)
(k 0x2aceae042bd6418e3e5586361db437a2c688466da0f7ea7c6a439db50e09eb24ce1a28d1647c3463e03e32fd4fd543b61a585164355643476db45aa2d8628c5cbcc30d16fd4fa5c2f96d3f8ab6c90b2c7814f97108756b0c458bcad4be464fe55d343f963a68631e90b3886316cc09feda9f7e8972da7f12f2d031d95792f96d3fa1c96aaddab30e265c83d3c69276db4dd42454518fd4f8d49d9c48acfc61a67075c9432169ba34b70a285a6ec32ac9b94b217377ea7d5a26ead04fab66efd68bfc4569a5b4a7979d4ab25e6db1f167172531b4550e36436566366b2570d959db5564d48be056123625f22b326b412da5b60efd0fdc4c553ef5))
(b 180
(b 168
(k 0x13b1675f2763bcb4c56973720e678b0a5dba36cc7bdd871f40c5d8cf598b312eb53d8b516b6153c4e9074bb6d8647c8a955b0b02cf4f8c0a7cb6955b0883db702771a14fa1556fd)
(k 0x1230ee4ddfea3b0c618877eacc278bb3d8db1fe776187719e7b0cf2aa4f7eaac3d90a21ceec337d74519911fabb302a33d8b3bc8a521a7b778dd4b8aab3c7e8b3679ec7fadcfe14abb0c63d6f23cd6e09e993daccde5b4b322a143e4e05fa7709e2b6862c231677c0bf4b33d85dbf5a26f55d3467887518ab7e83baecaab3c508aa9de46ab09e14afd3bb0eda2acc3ac93b1463f5565f5875513761bfe1a8f21660452e2afd375124ed0b528a7c5c68436ed36d7ec7c9dc2d662129723eb314a2163e5b60e84bf42ce2aedb18b923ef7216f32ba859a107b94db63efda38429635b5fac321658e2a41f02b37f8b90c5839298fa8c6d93f838db8faccb6aadea9f))
(b 187
(k 0xa9156a5147b6ab4478ff3895ab716e265a240d4a2ad5ab323209151bd50e3d5b63f4a688f03a7d56c52d227f63d4855bceb25e47eaae8a26f655a42ad4667d153e3fccf2ccdd212fd1ba7e8fd91a3c5b91f36d867fb687b0f6bb1813d8ef5ba8c646523b6967eacc7eb3d2336246f0228b157e8ff91aae9a2e428c66871765199e7b0a23fd0ec322a28c91bf4f628e9667aaeba1457ac54a2ae31f969dcd18b368917b39674fcadcb8b33d467dc427dfb4716d7e955a58b5599375d9725bea440ee24fec7974c8a52073f10ead166d1a794723fa359d3f6d85c89f14b5d7ec54629a3569a31f42556a1)
(k 0x1077aa8c4ba2c51b247a9554b8a322ae49b8679fe9a1fe42b310e568a728d723d58528eed5d87f10f4f06d28e9a99599ec47dea47d6647e42b70db6286323efd778ad6791f6e9971a21fd5a0f50b1f45d669f14606d4ce3e3e68448ace0e2ce1a818fd90a1252aac47e5228e878c88f8b939a7dde21c47d729f242b76e879add9e11fa3a64b75d89f23e7b1197e98ca389776a6447dfadb0fd8fab213c42a7c8fc852245c68c7d6a65c429b77915a6311f27f977e9ecfe8759859c5c9188559c7c47d670740c9d8ad147569ec51d0b553463e83bf5576d)))))))
(b 157
(k 0x2d42d91f79acc4a5670f1e7011662d4fb1670f0b3c8b0229cde5b51e5b53e2cdda47c59bb65a4dc4891564bce42c7aaaac598b38091f25aa513e554d263a0321799de7fadc37915aa97d2535d166fb4b443c84d24849497d9aa5a90d558e4d46cca52d1b24ee6a5165b5587b0c5566a4dc56b0e4227c31adaa0c7cb6c8dfae1)
(b 124
(k 0x135044e066a28e474724629d87210a35c92e284a7aceb9a388713eab46455c8e26465fe1731f156c990bdc5588704eb26964d4acc866eab8a93729ac88bba788f55cd5464dc2faae46f5)
(k 0xef282c50f59aad49b8f7cbae63fe9e285323d5b6b31079a8fb26af5161acc85428795d2a24d62b213922859245464a9e6af729a3654d948b39a8a1c8d358abd4584b394adaa198129aa39abec1ec59b254223d8eedaaaac8c96d9aa025981fe6af789827e6af77f9457a8a8bdd01908a129a4f94d59cd45f63e4de2a53652f53bc334439ec9aaad66fb2a21573523e94b1def21aa91913f35404b689f465ef1310a10729639f72105ccd490a85eeff14599850df6a39193726ec79094d18f2194bd6c2b70fb548db9b8fb918ee5745d89726eff3fdb443c8455a5209a429fc1ecff7d10b5d28b214389f51bdc5496dae8a3166854fbb44389710f21b08afd845152e2aedb4710eb32c35542bee6a1fc0c687b68878c842c7e42f71b23658aed6387f0ff54bb61ec3))))),
⟨(b 119
(b 187
(b 92
(k 0xe30919d51e6928ea51723485304956ae423e36693a88f21d2a1a448eb2492b27952a2c5c82485bb59a52a1a54a2471b256e93a88756abc56aa43c8797b8ad2054a16c1b516092e74f166395c8a5166291234b9148fbdcd28507961895d16e64ac578669610a8110e5fe471b7b8872031b8986f059d16026522680a46755ca8c1d50e24ae321474b863a622a0c6cd2b5)
(b 99
(k 0xa32469715e21d47012221672d1074f8592512a36d4a525231b809fc3b90b1071f409522471f48a4c46e024b6462041dc4a9159b2c5186763848d157e28ceeb1)
(k 0x1fc771669714d3b85195ed62cdf7450ea1d5854b875b29011f72daa8772cc858b380dac88d6459bee8b3b2624c68a49c74c94419255fcc602495fa1acbaa4ac724afd25246e4b0124a7ed1441901438afc3e4a44e8b239d89728a2fdf224747809d487ac43b8a54187755887639fc25e46cb96a2c7d8918d8bf1662a5c71f25b137c849d0a609672511e578915288f598a29e4c19d49351c6e0225f6914745085a7a5e10e215679b24b47939592d72ba2c74117593487559c2468fcb945b39a5231b1692374542c7de624a1d6368f102bf122b365bdc5f877518bf4b92d24b2342cfe15e9115a6507a1fd22a57991f17e10ab33f8a347c949199c28cea7710a97498a325c8f07fc39235c9d562c3)))
(b 99
(k 0x40480c959310192ac41f5c72f22259e5a2cf459498990859e264b0b0999d91b6d899296851221a5324ec58d2dc7931d2155c773a7c7c7e8995f842cc56659ca2c4488bec6dc942ceca93858a3226c723eb3312bf7c8b318e5723f313e5961248f90d2b9f21f6228112f3eaa54f2b)
(b 91
(k 0x2cc3f96ca32e622cfe265465cd236729e7525a496c70b4bc7c8c334ef93a983236f714f7397891a445386c61a5d11147cb756131325652e47496c45524719a29e2224428a6586af4a5e625b8325b6721a96c44b495928f2dc1b0e172b1f28091b14e5cceb593ee5e3ec7d99c51cfe15d468306a752b6173b)
(k 0x10b29e389c71f1e6306173b21614e81b98817b848d46a75c8af48cac4c965618f32530ba492f222f914ef31870b958b915e51d4e61e0452e4a12299282a7a794b8589195d9451de62460228c5cc6d4f490fb9889128afb95bde3e2cf4f24e7524e4969ef34bcb58acd165e1d4516d7117c86721c86a9c989678e897868978891c4350e53e4426622af79caca78c7172a726257e9fb35188125ab929e91b594f256f30c359a4df71fb9a14a59494fc97acb4f14993965a7c2f061fc489632709158d3ee6203732027cdac88cbc4c8918d8f90d249523632421672587dcece60e9ef318261cfe495b64944c8aa7f3ec56a46e6b1159b38a3889214b4a5c97070b9d8551a4db1630b1222669e859b76329e16291568e22450a4cdce3e95))))
(b 167
(b 99
(k 0xcd28abf0eec710650e36a714ba792d5d8a7898bb29e8988d95a9d9a2ac959fc771268724628450cacea4accea7638710c74983e9c54f2b5f9b49b9871472d1761a50674d454e10a93092125c61a50aa7668e3085418857ea4c919d220d0aa75fa5c9194326453ba433c8d7e4ac286567524725123a1c6c92bec8490e1bd2644cee9163b2c9284b9a48da85061c490c2df621450b1c619c522748c324ae92861f891428654ca0c428874ca54ba841b2899aabf448b1d26494babeca8ade4a87763a44e96587110620c8e1fcaf2518b4a8471326f0df0138a1c20d32975d8fd1fb4328a1a687250d238c7e3247f11a5b3886942a0c958552ea4311d510fe6f38aec248a13895e234fa2834334ba54eb3)
(b 187
(k 0x5145957251d7e4b6928b1423e572d917e58d8ef7055b99452c77f25b4f5ca9c2b5aaafa9a2fca9262ad103206ad45a9caa31c514e25494548ab481a9e7651c5c850b1d4f1b206356e63f45c9d45ca9e76ad36c4c40eaa1154e2a47ba8496a46a77994728e40cea51d0aa7718850b156a2c95885a3bdc91a06a75fa5c479015088f718951eea1212a925a49676a36392d17598a468b3dd7e252933a425dd246e474712345b544cceaa353b2c2b4da2bc971762ed4e7bd1c0e27f928ad4bbec588713f8932772358db251c47c6dee912a93b13b22ecc9dd1c8da77031b246dee0e32512eb19dbecca0c1a8defa114e711b2ad4a88f1229328ab11632d0fb28e9158b6448848dcd26c32ea16f42818f7a3a9d0ab3)
(b 179
(b 175
(k 0x484c2accb5847c28e6bf242fd1c240ea21c34515594d448ea72f6598e15f9557ec6ca38a7e05517c9812f7a5618bbd6ce1d966232c9ba9ca3e94a3d46ab2d2265c8b9188990a1bda2caa4dd0a1f763648052c349ded22c7)
(k 0x1dd162e34bcb9977c392189e3c4cd7c56899af97713313c7954d786929a998984cd36be24497901a6c4cc0d7cdbb324215566c923b6b2c624b031f7635997f2a3772ab5f90a145ee9a556be28f2d2024070a1777196ace8a223472124068e732825768ec7b18e12c2586474790cdc5f8a4dc49bd1d6644c89d1e762a29725313196599cc49566c7b1c2c949923e6762b496a9d0a3f47ea9c53b1cda4ec5fbf45f92318a9c79a42aacb52e31c5c90f63e3c4794e4b57e63a649685563b8d961242e5326d324638b91e136e3cba31dc62fc96ba5094c95a550af9771e95097dcc63c256225e5d4992d53a15674f))
(k 0x2fcc717233463a86b628453ae69f1b1f631e2631d967123646ce228f2529f1b5389bb2d8ee31720a3a2c6d4e5ad7e1aca0c8c4889136a851363cac7e94f28ac31f73126e4b663712064c69f55598ad262a711ec71257dace425a431e061f54e6d17e1f54e97172538a728d144947dcc5264bdf2b3958b9236a70a747b1c6391b538ab246a736c844994711f6f2471b53a5c9884bb3498bdc7cb0cfe4c47bc6cbbb1c7d91d2651c23a0ca3ba54eb3b1a1453d9a31df62b45fd8d2e4dc98858cddf77126210b6b9bd549d9377d8711f36b07358a445166efbb894f3eeab732161ef318d8f7146a7428a34cd8d662634f2b64ee6e7118e2cdf69926225af958e9f1b658991b71b2626d90f1333b15b6b9bdce2695))))
(b 159
(b 91
(k 0x4c46a8a1cc447d25e6ad11e32c3ba8e5ab934e4ae5e2b6164adaa2ccc2e0c59dcc518adc1ae72d799f4a587f17e6721c658bf338f9438bf4bd945f93195cb5e629ef385a645f8b3858830ae8f2462cc7fa287f969dc24d22bf25de64ac8b21aa36ab0c50e8a1d22853238bcc57df4fe40422c261724142bcc34ba457ab6b2257732cf2d0ad25733799d4328719988156d0e061a48dbcc3cab5aaa7)
(b 187
(k 0x1132b3232b345276234988b332e0775439133045dace8a3cd2f2d0935f9677992d5c8b9292ad25a6392d5f90e262ec79b1d8240d2e2849192596b1d968b1aa32dc632d7228454b2d8e32ca2aed66d9079da58e10e2623d2e10a910e225c57d14aaf359b0c568ad26685266755c9330ad6ae74bb18e08a55569b62648c81d552b44d2e162691e61c497ac8e3819541c4b9c6c3a2499446d5e58d469529e2bee22361d0b32fbf840c94919a6c695a156628c4a8933f2672b0ea7483ac9666e314691c6d96a7)
(b 83
(k 0xfd15953bcc2166953d8c4b5e631c9dc8cfe29daa51891032d54dc265634f06b0b998510a779d9c588a780c6c51a646a962e3b98799a4799ab4f14e29dab6742ec6cb3064eec65144064b3b2b29915e5acb63f87d0b66951a9de625ed910a7d12e5b245622cf6385acc568bb9794b1f45b5884cacc4ccfa50d9de63cca5ccd6385b04ad937979ab13)
(k 0x1c4a127ee3146618a96cb1c7994f65ae46392b2895b1732b6591b4ba9c95a5e122b38592b12bacd25e64bc53a5c1fd8ec1059099a5959b18454e2642be56a77994b2934f24b3749c3ecbd62b3b9a14458a7173253a8a714eb96a8a7859671427d14eb97992f14e42e56bf25a262475397ef34b8752d6f94bcd5898ad0c90cbcc858c958b1d82087808a15fbcc0ce992aae45088b4c8a14889151b1c7984cd64d52a8ca1f32b3aa9d9625b3114ecb12ef90ba29d0a6ad4f1694fbbc94488991f491b385d0a2c96b226523671862bd4e2bd332b2a893256516e6a742bcc6ccbc5395924b3b2b32d3b8d930e1228b492572d51c2d6733))))
(k 0xcb065c05172d14ac3103388a34b91b6597390a9caa8f92ced514e46c53d9ce20d51ef32bb0b5288f1676aa9e4240582cd11e538a223c4ca9d96b914e29cda306b160b1c4284a901b3c6d1d79a5e23c84a15622d458ed4a31230932e16b310a6591b7c81b6c6cd222bb32c29d72f93a85c91b2365ae1b734294aa719621ab353ad65e30c5a87799b34c78588f11a2c64c6666d42a9c434dab96a8c729c53853d16365961a14e5107153acee68525a4c59a285860e27d2625f6228553ccc4b91e2bd6619c1c96cac9454e1ee8f50a95e72b)))),
(b 144
(b 122
(k 0x970d228c2e89b4c9de6f35222fd10e4344391c4fa5d461271f042c5d0ea323e2164a1748ca162e9f7b8972524862228c83a164a9f7eb1411785a253e41c92a5d0e43492a5c9083dc8526a712e45cf6132973b926485424f6029f5c88f1f20e33b5283dd2e42a723e0f48f92599ce4f652a7d7a25d0b2421277f8ba7c34937b19352c7010a1218a301de4d48ceaa10f912ab0110abd23ea14f88713e43cd4bd3dc9490890a7e9e9e89b5e92504e57ee31743be566c90a7548b311959ba48588fd4dd245c85c7ce2972c61c5522a566872164f5668f24222444a5d9247c858634490b4f90b4793d53b24875984f21d5250d4a859a8671668f0a942848c84224cf3564a9c64864c5e4245e3e9708f59a1d262149293314e8f3dc84bd90a42ca1d54aa9177c96792d2ce2b32321c54e2671147a957ac3)
(b 130
(k 0x4e42633796a94c523e465419a8a5968a71554f82666f1f8598b8ccd5fa23428e5d4892d5cade3a0a934c5d2d10a1a6628c843ca44f90f452a7198bbdc349291550b6698fcd616fd0b98f88cc7d332b2fd43c758a4648ccb4928a10a7a864a87163929a63e47cdc8879a8a6a1e87378c851e9e1fee31f2e3374ce3afd1324de3a1f49a935a28638ca1e2ef768acc528ef5698a24477c5c68e4b19598fd232cd0b98bbbc2eb142256a1c52247e161fe2e2eb178cacc668b7779455393729d0b14f1717f8bc6566859a91914e7b0ba47dde9714e10c9a9fc3ea9e3e0fe5d8cacd7a51c99ae47eb142e82159b1f8c9555d4495fb194b8a925a6943ace3ac3)
(k 0x11725aa51318bb6c98896c7cda44498c9498c5d2e4c54a4542f63f25282172930d2bdaac5d66c913792853aa62e059cdcff172962ce3e4ce0f250878f8a19b58fa9e6258cb1d7cb6d1ca1c4490c1e4a51c43acc75e8ea78ba166a4c498d2c8f8b38ba433713b85897192b38b9292c3318f85ca5ca73628790a475f14b8bd0d2649459a6a2e44eace4a8f0e21c64a484f68710a4868e2154a2748fa1566a707d5c88bae4ba29c4d94f1f42a5d7ac3)))
(b 100
(b 134
(b 160
(k 0xc31064c52a5cb6c6497d5d5552db356da124245b63ec926e55462cde1e2663e0a387cfe86db36ce4929550b943b0e6e172c308561cdc28e736926a30e4b556d85166b1f848a4b3ca898c5c98ec32062e68f3196a5c61aaa50e1224aa16da3650c4cd9af313b56ce44887536c87c2d9e952e65aa50c31876d968b28d2b250e5b5864e6ab2919f2d9d8b0b1c9f85ab1ee685cee661a22f50b350b5aa935438ad61cecb0935439926d8b561db63e31c6689363a4463ae45cb6c29d9e4a55163a1c949615b4779ab0e2e18c48a4c8f8c79986db3e864cc6dd0cbf7d2669d8b9a1cb4a396d2c365639619ab0e6313)
(k 0xc387c4c4dd1e3fd3d9496d969395f63f0b13e4f4c1a7e727f8a51939514a8b23f4d1873d05b67a7ec623f4126b37554a5a942e45cb0e6effb6c944ee264a65a277138f94519a26e3f131661e6725563edb13d36c42dfe6a5552e5049ad567202ed55673589b262e33c9489fa2a5ab919e376528fc248f963639292ab1f67b6c3b8c621ea55191b17a45db75559b264a43c2e65f6970367850d9c8fc2c286ce2b616c723e23f0b4ab3522254cd4dc4c4a96789ae42e8795091f5691f0bf134a8ad23e6d08b8192d3facca0a5d8e2731712258d2f1f62b6c9d92d25b3f8782d1b6b32fb398b9551b6b38f98b6bc9e8795edfc52e6b6709aa6e96db89b266301))
(b 130
(k 0x1133fc26a8525b1d598b3618bd0b33fb0ca6c749c86699d672d7cc640cd59c75f301)
(b 122
(k 0x13d166446431d1254b866c46430914a4d63223b452667b88b0c4cd9a808c50990bf7d29f5563c866e4dc9bd342aa915994b0114b1126e40c4dc9b334894b123335cc863a27c8ec442885f29e93233359b93f22333297458ec8586f913e085a3c5c8fc758a3158644d8e848a523ef912b1d12e5164a54c48d163ac531e024941d6ab614f499c748fa3a16b377cb1c8ea6e949618fb0e42f7)
(k 0xa11ee7b193212e62963a25b210da2554b016491d23aa561b345e9378c84ac049694728f338092d90a463a474358a54a92d43c65ee29f2d0915ec84244e652c37a563b0164acc13e7232496dd4278b943a3d665b421e9ab26ab310da45d3f392aa4b57225448c7dee2444cd231d64ace024cc6192d30eda2f53e9724a96a66ff88839da4a5aa64394bbe9840ff23b48464ff69aaa545f66f2d24a4c6fa22b25b49152473524627075b4984b4a566e5b57d26e9dc545991791cd6aa47cbe91f8ad3c8acde5ac926227735649472fb318f96914b8aa6a6122a6ec4625b1fb6a566e88bdc32464cfe2e4042e69f5322ac9998479b9034de5b1d23a23b4b29f2d14f9a8919f89d1fe91998b75620652e3f4f27f1d27248c8ecb6ca4764a48e6a2ce333730b0e42c7))))
(b 152
(b 122
(k 0x166c90b364899b14c78ebdce92a62644995543ae58e3dd9e09ca3146c509a9c50e21e3ab364be47f84bb15f24859228e90b14aa99e2e593257ba269f)
(k 0x11308789b447cb148fb6c6484b542bd8889124c64bcc48899378c91cd2d2e31d5eacdf2226ad7483b24a7126cf3226ad04b623397bb147bb4a644be19e5a2946dd146dc95deb34f89f0a2c912d4c8994facd4ecf1119893d4392117a932ab11649912c24d5271132244c5eb26aa2e4df314b8a7131aa8a0ace4adb26228e4ab9217094f8c5146464db3910f211061be5ab322e5563e96851c6d1126a4d6631f7b8888b381c6c59a5a167439a96326b5598c7db627c489714393d49ae452cf25648fcc6aa47ec6263559993190af49691f6d9714391b9eacd92303651612674119e3bac8c90b51dc7e63552624b63e564a7d4e66b31539f8c999c863a971599ca3225e3e25e229083ca5c24e42c510e43e7ab364a9df2c7))
(b 156
(k 0x1292623fc4c5cbdc96bfc4289711f5e945498b992d64b624a894891f24b4343cfe5abbc6289ac7c4d63f110ad5e92162c95fa494929b4888a15ea45decf2223fd219289b8919cc447fa0b2520a172ff92dac61939829631398fdf461d664a851262463e4dc4cd22fd92d5444572245872977b1c6390f6184fb1c58d3f3592863d8e224f458c94c85fb25096324c647c8988799c85fa565271113e23e3e47e425649bcf444a7c48c864a1358fe04192978fd649cd142f63f2188b0c4d5864961630cbec8622cf7793321f3d04f48587252264e5a93b916a2863bf643116e8490fe7709177c3c24af4888a5b1911899ff351259ea2266b7461b3dd2a7)
(b 110
(k 0x2648713b8f864af49eb0e4217c8979b744492d7f92e9084fb14aac8592097c09648f0813ba42c561be461935ac8aeb0e4225c98c8490b0e6e55458d269727f252a62bf253266617b5f4de3f217e931126c9244999559491f90831e066a871a22f8ea277612ab1f64b0e26ef)
(k 0x12123668c4c9abf4439819a88723f59879215e9432c6566724d68f1f0bd8fc85fa4e40f693afc843a97a970853ca966e3241dd1212f17accd49888524d0c3998fac8f21c4eabd89b0c226f76299a28afd1337ea8a77cd48998a1f489b1489bbe6a850fd3d943528ad7f92ebd1230f61ba43f52627c24271498a14cae48d8f61ce4247c9fbbe2652af592232e914b431929308f248a523e40ddf1338af4a0c3c9093723efdbd91e2968a3fe262f4a1c4dde8561b747ea1e285922427521c485f2936282b66eef1de1fb1f9a913a1a14225de7ec3d86cf))))))⟩⟩,
⟨(b 106
(b 98
(k 0x1451232523a4764afb0fa47442c95ee5141c57b257d8aa99d1905ba2c94499379295f8ebecbb1f2322b68a286ad929252331d7dc0c9681de535512efb0879deab2d2262a61f45859230af891364992d8a819cff893bd544f6aa6c65a973621a4ce5e4198912d99ccaa5d264f62b4527b198ebf423ead85831cdc28ab4429dc93a18713149e88955c94388aaa455b0b638a91feb9878572369d13a5912eb90858f8fd8583ece62e5ec56d0e329122e459254f83fdc48b4e945499c57aed)
(b 110
(k 0x1c43f8e29d17aab0fe1daf94881fd131d4d8ff10e194f2894f90d0ca3fa24628c53288f2ea452e3f4708837f92f331fa8f1117ec4d3ab91261dcaea1cfd2883f8e41fc9988e3a4cd225d122266fdaaa42870ab92a16ed4493726f570fd8e92d7693788ccc3b64b237f9112064850ef9829112220ff598ebf49e92dac95988bb626ad26621e0a48419c0c96a1d2e21c89799130938ea248595d2c3218ea5dfa4cd0b2171326e49476227173ba5ddab5)
(b 122
(k 0x27c3f58a18a7b226862b33315999a24a291144d1d050977ec863a87aa43c87b14544a1c9d119899fe9b28a4851f28a872d8872265d48a5e3a44e1eb908cc4caaa5c4bc85fa1457ec7686b51fa2889f23a9d89a0a465febd)
(k 0x4b84ccbaa9a3c7423e864cd232225157a70a871323e2771f88a252128a24c549dcba22b4528a999deaa2d65d0a3590bf4b087acd0d1f8984dd333b92d43d65fe0be9390c75faad1162b526225522b44b62225e6eed8c88910f889c31910543a1e25d7b2d41890be444a7cb547897869391db131c2972241125da3c753643c2f45eccf1e4dd0a5a85ea5d3e48470a0c4997d5b11097548975e92370a1f0b26615a871ee8e26c8589883aa52e17e431d7eb143889f0f6a92e8910f2ff10e89568ad0ba9713a21c6a3d8f94ba0c89a6e12ef98fa3c8984ebfc4e4ba9788bf57a273173ec4dbb48fbf5c225b111fb15878ad2da918893de8a9b116484144ee89549134e96128b1326eff4d8770c67f4bbf63ab9))))
(b 110
(b 146
(k 0x1232529f246e112e504628aad46273b8f95545666232a114e8925e5a159c3c7d3d2aaa895189cec3fe273f21224d2e11d0e2c29153cce431112e50e7a4dc56a35ea50c59c0d598c9212669b11ab3aa89788947243110b3908cf5527a4449ed5642972aa555664f6da51e42f54992d2a669623210b546a5c9b89bab51a4ce86f52b24f4fe4f62a1357a285134cd724856b554389727a26e8712297acab4acae5c31d)
(b 141
(k 0x3d41a66f3d0a15e98f8fb84a99218b923404a38ad9bc863ef913f568aaccea6424970ad70bd449c84b39b84cd27559492d3e5433863f1d2422ab17276486ab4794c142850e2769727c4ca9c1b53225e7ea15e90513a46543475d89692149cec9dc7c123914bcdd5a2848eaf49493b90a1a27721baa0296a1c82a7d7311)
(b 121
(k 0x21c22c6327e8247d6725116235662c26313746acd56287372432949c74a98569668b94849a842bace3f0517a2b49cd94ee3fd0e4049cc6c19e3f2d25b1d4b91b0f254d2b1d28227e7296c7dea25c27055c7e0a6313967a7e4a254a5c0c5567653e5b1f1262b59e5a62a91cde42f9)
(k 0x25c50915568935abd450bfcaa8ad4b93390893599330b38bca44ce9e57cd224e871f0634697a4855659cddea54cc589390a5c4b9332b3377a94f4cdfe4dc9ba4e42ad12ebd12e54dea26ea12c33390aadf29110e38470aae2e126ad15186ad4318c5286ad2068249a46224f4948e19bc74cb9554389f13e8794c15eb1315a2ae72544566be9190923123251264cd0f1176929157377a94323e8782c24709da505f22231d18c768ee1dd214bbe42431f7cb8532484ac9a3bc8ddaabd447e822849734aab251158bb844ba4250450863a8c4ddb112aa19d430525a417024b4ee4cc99c74aacb47fcdeb22c33790be50e2cc598b3aa914e122a48cc62c291cde42f95593710e2731f28f2982850cde4af53465be6e96be53eb9))))
(b 115
(k 0x1091298e8ba23a9343bd488899bd63afd23a10efd10e9b0f543913a19dc7f83f4bf1d7aa4ce156aec4badc798950ba5b52a9307f9b9edea2acff89919474474fb2913728a8094549cce3a957b91f3131906983a1f0b28a26c774c9194a490cccf617c7d8b4cf6ca77143a7bd42d9293b82d9a4cf4549c75fab3)
(b 114
(k 0x4747b8f324a8ebdd42dd125132fd22aa96eaec222634b9114f821e22fd6eaf4798ad222a70a153a1c23e8f508a3ab52ebd1d243926b68a7a1843a0d7a9f7b91f048ab52e1a443a84908a14baf53f110ad4bc75fac50955b8264e64b4d60f627d56a14ac94464f65149f1d7b8a29bdfab3)
(b 103
(b 98
(k 0x713fc3d9378cc749291d176520f7050e31d8f9fe4144fc9445d224947b1dce4526aa8587f9287b829c4348e93d8a14fc65dadb1224743d97448bd63e4b4d64b44cc7c4e9414fc950576ae4969438b98b12248e8f5592a3a50c92ca44665a4664b37474d6f712251494cf53e4a51f31221f6b4f82b6d789aa95558e87197494527a770ff7929b552964fd33aa838a8450a5c34a66866f1220ee91aaa4cb6aaa564ee8c9ee3afd)
(k 0x4bc7c7f92e9f2ec458714f87f5d9fa24c35891ae8299c90541aac7baed5a12624c4f9f5ef1753bd4245f20ec96a0c2468f194f850ce45089f1b87b3fbdd760ad9f5373cbdd4e2b421626a722624450c4e2244e169f25dfac523e4e53e27c8d8c6404e646deea716f2325a4e44bcb56e46c11b4e834db414b54e837c8831f24b6723ec9b9ae3244c8fa33377ea7c3d91711649226711439cc6c993687e9edf6a77492d13e47df23e47cd1482bb67291a3c89aa24151e25b0510f1d299671764605d219559b9e506f50874589bc5cad1597cc6cf2a743556b914e2dd221ecff1fe24af923ef5a088722ef59ba7c1cc4fa2c889ee8243a9d728493d232e90a78f853ad6431107b50c75fadd))
(b 166
(k 0x1b68d0b554a1c7a9457ea4c548974691f2aa51d2e1c239252697aa27770f599d850e2da41e8af5499171eb595b4f69b232374b6d1d2e2562690adc358a29a5fa3d4461a4ca10748a4d1a2456e2dcf31376dbd490bf4f6b3)
(k 0x26ca1a7c22df23cc8920297136f54150e0ecf5136e11f30f4fd044453e1d47cba474adc7aa1d424fe1e27c8770cdc9e93d43a0a1429f1235b94374c5c4293e5dc4459c15db130b713e9b76c244389b5b843a9c4b966b7166255114f96e2a49b29d0e77a187b0a9e14eab710a9e9050d29574a7c4f8694d94e87509371064f54e4f673172530508741c45264845bd0c12edd5bc944bc4602f716a2d6327a87b16b17056c7d6a2e63687be53610a74bb56e43c8293721a7b769217ca84935d91740446c3c9359b6d0b21e4650f4f926107a3ca48ac3c47d52e18589d90f1f12f2123e0e9acc7d2150a1e29ca2c85269f11950aee22fd))))))),
⟨(b 92
(b 176
(k 0x564567a220cdab229751852bad9f8115b9d9e1a1c548f943818979dd442957a688b534457af63e33ca1d04516e75173d1c5e8a1af63e5e45ac7d3350dce1cf03688a0a5caad6428d7b3b75c4c53d7a938c3a990b1ee2cf0b52af6763445d4a8d164e89d6ca7cedd655c9db8d130a3a98bf8ad1686d729e31dce57c57eb7277594303f64af4a2c9c5cd7a2f56b4f8f8c718f1f1862f54ad729e52856d6d7aeb9dc14b29451062bef3592864cdd765c098d25cb2e4412f53a283faf4a3b2e05865545ae8b8124e29ed11468124aa575d659e2a78114255e9e6068b658297d28b6b2bcc0ab25968aeb29f430a1c2933b2b1e82504a0a67812aa266c9b2d3cbcae62ded655ecb3b49cb5a762e68e25e821842d50a33dd7c550ecb45141bd8a55087f1e697a2d66a32b)
(b 188
(k 0x2e45c92653242dd090e96e3050fe16b33c7ab3812ba4164a1ff03152d64de3e4ee57513625af12414225d66e9fc1fcce4bdac44ebf47b886725c93bdc294d3370ce14ab299c6ba5c77998a81fd9ea56648992144c93cdf6225e0a83ac90f21e759fc898eb82848bddae0ff532e25b4bdac6791320a833f92f59067edaca12d2ea3c0b0cd88016ea0a1ba8b5f9b541913a89513023032b75a1e5fd3317b1fa8f14ce5449bc7cd8851b75d66040be475ca2cbba8caeca1a4acec4618c33be04c0a0c998eb95d452f41)
(b 194
(b 96
(k 0x2577d23e53e56f7129568b999c4c948b59991f11bbecadee2772b2762e729d2cce262772b2e32923e17f81b265651c9ddc652630ce40d26dd41683851032593ba38b5b24b9cee36505371222f56b3b8f93b0999de146d66668dcc7baf4325134f948710eec711e8b2762e49e26793277576694f267632fb812273b8d98c6494f58e3619c506e65b66a4c56b3e5755)
(k 0x4acb1b2419d22eb0b9c2c4c2e69e6344ad43857ba264ac938b995bac67cdc95c4cbf7d08395b1a4ac89a537d0be3245d99364cac2fca75a4f22e44c25ccd92672663dc25b265697c28b92373b13753cfb2917a58dd664cccb191fa7882ae458efe7dbd8b918d5c93c27aec975091799caecb411ee649979b8c913bad9d45a91764dcc5c992bd4f54f9993b19250d3b3ae14a196b8b8c99ddcc8da763de86bd1ae35d7264d3e52141c0b24c98b599c5c949658d9032d6836316a313577596555d921ae8f7bd3c48841a85922b56b89cee5755))
(k 0x8acf4929258ad548a8eb122671067f6191f2b4b8a4c3ff02c3578af10765a095524c89a8c484fe1fcbf051559093d454fec3133b2d049e889d65865052582abd8f5d105578c32924cebaafb992915f492af3dbe98107faeb0c8f8eb9096fa52e32520aaf9b85c8a557d745267e4ace4cceea2e4146234792199af6bac0bac8f8af508eb1d72bab8a3112672064ad46af99b26aa033abeea6363755899251d7570b922f132deb4ab93c9589317a8b17aa3b191fa7d9444f0a294abe149e554618bdaaf6cce55495e96fa55c2fd16519dc27b1eca12c5f9dca3494d08df5557e049d88327aafaa91f1ff29b2d7682dd))))
(b 104
(b 188
(k 0x12e2ec7b9dc6f7112224e915a84c8bd5abac6edd11210f9b9fc878b57599d4a13eeb1d7251d6b790892bdc7bb3c3f8997ba45ae2b448d748bcce2635c5ae4e2f5e77128e35d2235db18a8ec959256be04495ae678b51eed7c0a0d2ec312e12c970d748da4762b4a643c95bac56b5f621dc3b8dc4f99c7f1ae97c08912574307f48e050623c531ac2e61e256ad758916b907b104e2b8573f84cab53e2656d4be059e56ca1a95171ae49c56c3d634f1633d1432870f99a6453e3edb8ab94acaca2f4758835eb5d2e35c45d942449daf5ae97c0981302494feb705eb5c6bbaf0297678adb9493981a1b5e2b2d1a25087fcadaa4ed2d4bc8aa173318622c6bad5bb2b7588b25c8a88b72bfc7293b6b8a595a461e16a8329a498b54196c605fe3fd068b0d61a58636d811ee6d8dc47eeec341a5d7b41)
(b 100
(k 0x2d4a097c5056ac30b5a0b1ca38a55a9174889112795a26b56e97721e9112295c9420dfe16b254bd0587691ae3946ba5c1c9fd8647ccadb4bc92bc0d959e35e2b2d)
(k 0x18116add2533d2539116a4ad814586e9ec6ea2cbbaed048fb9461a3630c1fdbb4d26741958bb8fda4458a53f883a08e58acb461933257650d63dc95d96829329e4cc05e1490d967a35e9223f59117999338fd9682c3b48c0d6c488d75ee14718c76b9b11ae1d70b4102de14ea835eb0cac94fb2c54c094f456ca2b475d96b260692cf96a5cc0926256eb6e87f94311ebd52a435d0a7bfeba6dd7c6b87f5ebdc14f4cb8dfe6ecdd8612e3dd5f7129235d6add0b5419212d897ad429aa49ba94fe23c7f99c959717f9dd5e0db8fad4d7067939332d85b41af52ec3b496527e296af811ae3fc6ac5e7e186670912d5869718624d6aaf8fda6821a2c327649e3ea1b5cc096932b5961943a0cae5b25)))
(b 100
(b 122
(k 0xa12cb690ee31ce61dcb78d2cb4525617b559992f29b2ba2ae4669211232b7384c88f52b7c41ad586294b4bfd5f3725628c23d957a4cc5eb1e765ac28656d5618c31576398d99a8b2b2670b24ea28c799af56aeb23e18e991072b5a89131ba918f731732b739ae4ec2d6823aa9473ae4506562e666912bd7b13)
(k 0x16d12f690737595529f695ec1435c544b897b4b0c1d94935b3c6f8bee95d61be7f6bd446b8b9256325ae4ad73514286b68ad793885a45424ec82d3ca7a6489c2c5051e23e772b759411d6371d69701e504afc14359a500eb4a1df46e3ad2e2f08f6b897d154a2ab5129f057585d266515c9fd7a8314d8283325e55e574d16b252ea63490c164ac3086077ca96cd8a5d8623cbe9a1ca8c39296d06654bee34970b599d94e741b49550914b8ccb2e442f837c692b3785f41995267654bd044cecb150ea50d325d447d065625c5c9fd7b05968970d625c67050be2f482a474aaa81baf4448df2fa44fe5d417d23552cb2d4ba0c5f4c6f55325052e8a8d714fc4d565a1412fa5cc58f2646672bb29cea2c7))
(k 0x82c9492b9c33c9dc164aeb14fbca824aea24bd2d82877504c0957968e716b1f11effb4c164a6145ada492cb4c286fa09cc9e8b5928d12eec996896e56eac34bb1c2d6524ad9a28d92254aec157a4acd0c7c6693b7f8cf330eb94a44649517397a4ed4b1b1cef33b9411cf6923f5d256556ea4cc52baebb290c9192e7ae8b52bb3b75c164add)))),
(b 122
(b 111
(k 0x166a71764d54ebd10f9e917808b91f64dd8aa3132bb20252c9e28cde47acc0bd9ac5e963ee67673482ce6afb3d841e6a23e1eb34687dc04a7202c726a80aceaa870b614c5da3428d666f14609f7959c050f1d16627a4f438bd47c14519375993d2f4203295c88ec3e7aa31799b91d3791d80acd0e2f54ef926e2844caf4f229cbdc79552ab3543c5ae6b379e91722e22e55e0e87cb8b3a79179ecd4509724dd8ac723647cc7ced730110a46c4050faf20367a0c3c8787d0f37da589d466aa2e42286d3c99433a850e4dcaf8e55559e824cd1f7eaf64a46ca7c7c8f8672491751d2c4c9191331f4891751cddf223ea11398f8919daf417b4b8bcd60a9f)
(k 0x11f08fc05464f57a28d6e23f494fc94929211427f5b854c5ca12f53f3712628e7a4644f542b95b8a31468d202b728647e6a80a7e4a27e0af723e27c5c97c9ec662f134248389ba153efd1724a56e2de7a2cc51d643f67b453f8b790c744cd0e26c9ebdcaaae56e6049ed3c4b87f0fec5146bd43d649bdb5218e8b712e2830143ae445bf64a17a31572878285ad3c5a9215ba448f84f9bae5f221c92955122c59ba26b91722ee0af711f5090762bf53ec71053e48790f4fc9426a28d265d8b9174ccdd722447b146599fc8b8b928b559e89190ade3a31c5dc75facd))
(b 110
(b 88
(b 154
(k 0x3b11f3cd432d1422fb298dbdc45662b089ddae522c32922b318fc4c4e63f09131ad891af831a869e52e3629ea18b8a9c7c8da8d352c7159d8bf931b3d2e26c9)
(b 178
(k 0xb72e445ebedb1462accec9146405724f59209f1503327a67aea8cbf5527a26a0f4944f66713456c640d045184f488a7c7c54e366863ea314f909659bc54ce47d032d2264d66e94c249fa4a8496d1466f17baea5c51833db66a574feab343298f9352db890bd116dbb1a7a7f0ea146ff6da7a2457a9327aa726a26b632d92e33848e1cff6189bf4899164a48988f8618998d93352d90125218ecb1f0e249c4d223243a8b6798a8255071f15655e7a8fbf4fe9b)
(k 0x4549ca8cb6adc6493710e20335c8ef546325673d0b30eb6f9b94122a2465aa0d3c146998f82bcb5212976d8acdc2fa9717648b32722ce5a4de831f2731b0d7151265b62b216dbe48a937968bb11737a08630ad518a3838a38bd7c8fc85b64d4af98d2392d8095722ec5297014cf22b08bba0a8c0789716d33e450e25e82b3141c6c55920ce911fcb6cdc1573bc6c54506fa28e76555611576da396d9a8a7df6531f1412db358fc1dfb25)))
(b 100
(k 0x40494c843fd549092949aa2325673d27a4565a8b88acb6da2676110e8d12a4a48acdd0e45592d190c7431864d9e4222c319ce8222c45b6c4b96b2db2425b711fa44968b99b9fd661934d8ac945b65a4de424d88fcb42ce5a2ce43375c8be859d3e2b2d3422559b2d33b8ac8592f912a45c4a6cf0123b211fc3f91d0d3134a93d22f016487f4063f8f4887329a9b1ac80880a0d3695a387f2da72c99a6e5a1fe43370fe2aa4fa6a431f32a5965a90a9ac98a8731ac3491d454bb1f11d34a556b31)
(b 76
(b 142
(k 0x11f13d59cdc599812f91b9e93d80b2418e6e5663edb0c646c9bc55926045093d64ace9e26fa139733accb4c095759877aea7a80a2e54c4bc048089bcb5227facc74b8a2a495b62cc598bb8ab248bae66e4de5a5c45c5665c62b3713341d863b21)
(k 0x5749087f59961226b35b4b0c85273d133aa849a2e2e456b222ca89519bd64fe6f4ab8bb26e7f59d3c9b899933a1bf73b599e859979346b333809811a2bcacc599577e8fd35a2a5e6035996935166bcb3a156d18acb48ac049b98b4693768cf6da51c2ccdc5dccc3260e246a6252ada58b0d4d159ba3455e261cc94d2cabd866658515132bb9bb46431d24247ce24f5164deda4b459cdc9b88dc7cb3cdc8b43252584a1d063e59e6e695c8bb2427313dbb84bc05229aacc485df1508ba684d379592aab380a8d9222b612b228516a3101a098c3f93dba87f31accbcc85b66a431f3b8fa334d20e4d7533d23a456772d08ca2c45accdf6d28e41d1a26b1f4cda3217ec94279299d8779a8a1928c928ea1ca4ab92989cd4a0889e0652227179a97e9a22c9ad34fe4ec92ea41fcc6b324b6d9e94314392db48f9438acee5b05))
(b 92
(k 0xa35746165225e3f010df210244defd3aea389a2f3d16617c47cf2f70d70926a2562644c378b633a447167a7390bf439837c4d21488484ce6f9ab26622cc64bf64aab0be1beba5060228c559314cc7e5a4b642f9)
(b 72
(k 0xaead2044d87151af45cacc1219bb6d5a8d16619e624542290931cc4f225b1d091228833c92d35967318f99d1a22cc2ce9edb2bc949995d155cecce3a6852d266abc849ad345aace3e2c227187b0cf4d8943ced745cc8228735ced3627317e92d2b26324a7708a1025549e99d42456d9733151aacab96628ed115346cde424053d8b89717509f5d8e855d76ab1f07156966950be55db64f4e619c9ec063aa32ca0fc99cf49a9338e9be422ae6f135aad7437d344ee9a4d4bcd96873d89855eca6f26b4d12f5d8fbf662931a20ae772ba44e5b315192d2aa2bedb96cc63f05055c7caecde624cc80cc495132285562356737488519575589559cdc3586f908ad508b30e2a15ec7db64b498a5b1f0954ccdd72f9)
(k 0x1e69926e4dc8fe8d7b311b65a90f59a34648b323f3196913193251a31f27b1d2a68fcb4df051251473da189b059358fd28e9a5f0ab9596494c2bbf4726f9886711d9e9bd661accc86f35cc498d845349ed849ddd44966a092c3531792546bf642ab0e62d6821be6e405462cc37c4cc28ba8acdf217e86352331147012c267455cdf317ec863a1be0a2ce912d49dc844ce631d286792821bdfa2363a47752a39ea4c9e81fc7c4f55b374893726a96c7c2555a4b63f216d90113c7915650cdea30de955c91b1566f2364c63b3d08ed057a47567012a64d5598f8678d8bb8ccb425a3f1666facc8592f9))))))
(k 0x11325b254148793d9a8d1558bd82b249e9612473d247556d92317afb4f49cc05924dc4fa6ec525aa514621686db1668f8b38a9411159bd349dcb61e55541282aaa8e02c992894c4ca394ad112ac525246d2a17e3edb12d8a8bd4284d9171580b2662b7)))⟩⟩⟩,
⟨⟨(b 127
(b 166
(k 0x1a1173152ee16755bad449f8c2c7c90955388afd35674b808cb15faa8d7b2a8c5548a832be28786554beb3a895f2ec5190b2c2bb38b2cafd54a5961a9c8541aecc4d0941ba919a394d151a68b7baa8c43aedae52c98d464250c51cc596554a898fb4d34aa953a1dd567291a2584a8c0519728a30bb13303aecc5964648ce342865fa6acb4b598b35a48acfcb0d7643371ca50eaa293512eb6117559961aae05061a2df1322cd12c92ea264d144ad69632c80e1454663210832ce0246ec3551591465d2aa71bd9779fdd57260497283472c3210c7cc4e2cbaecccb080ee469ac0831d84a4b0e325449f91499955a8ac4518afa8b842a76fa5b44a094b1a9418f8b35cb0eeb2b)
(b 152
(k 0x7b1731b2aa2e66e2ce671515165965598b32ab1f9dc645488ccdcb4a0d1527f515b955332734555627f553755e64465d44a8de567211321c56a099389cc6da0d6e0bf55296cb518b50beb951c648531194b359072111258caacccd2d2cc8c34e2cb558d71371434b659af035799d133851964878b512be52e174d2be63ee626438a8596106a155d556731)
(b 124
(k 0x8ad8ce547c86cdc72b0a3245cb9556396173126226ec34c63e173458ac84518bb509a24c4bab0c36aed525bd6253575111a69c42e94f244fa555413ad4d732b)
(k 0x58c20e5658a8c225524af8a486523dadca68cda0929baacc4a58640d762a5124c4bb4b8bb053aec544a6eb6109761b764222b2116f293022aebb316592102ed3653852c60f6b965d5442f0331598649795ccac48883448b51fcf6b72320ea919595f90aec95a5c9590d4393322b370f72bc28999892baaacc3a9853d845cde224dc959199bc472e167290e3314dd1acba8a842b92b17595a8c32eea31c84398b995c4439c66a24ac4cc84518b932c4442c65ba32d7911a32eab2923e556a319598518b36eca682167452f65eeba196b32ff2ba8c7e62af22a52ca3b6c59b2c65d84346331f9b89928f15998c32a22656a61a8e8910ed710e122a1c2975aaacc2d5421c552cb9495d10a9928edb1325795d50b2e6343))))
(b 122
(k 0x12723343179c68a3112b12968db583acac972aab30f61ef2e466f2a11778f88da5abea20cb55697292273ba189da34aac7c8accca58710f6b3aac8602614a59418fd8c88cae4eb51821f48d1331f216a24a51f11b4ba192122b338088d93b7c5291f4690d4c87520f1f578b514ab3179208cb4690e20d322c51ea114b8fabea22e485abc4366eb1295c2484588a33a94b4ca3e2be433724333809370cb469153ad8ca0cae4ec9)
(b 152
(k 0xb08d1a8ccc54455702a399d24a8951aa865da42768d5ad44534eb619b94993c64608c720ec217389ad6a25456610e992d45aace66524ba8d7aee04b393c745a9d99d8b531f370abaacece6334b2cfc66ceea219b333333b59c84ad94b649552c22ceab219d8d12b651e3e525931d2862cda34b998d73035d23b4d1926bd264e292cb16321554234feb317649d462ed0e32d66c916663b466f152aa52d824549da656e297155f9552ab15599272a69b866cceab1f11a53444d4f8a2c75338b552932143973819552c74d2e75959d2c9090ba591faaced6a56c66c7c8a921303c54388959d2da222410ea38ab04a5a9228e2a69676cb053142a3658b70bea344d541c556296b7438b741c841c5964ed12b3648872ab5329a5fea7731433889959c54a1953aad24ae91fa5cedaf31)
(b 112
(k 0x2c43b8d71658f92146ad58e2a446ad55e21c49d6a4ee571118f2116b1931d4450e922dca594b07188e5ea2b50b5a6b2542253431114656b511af81578b10919db7c8c88d2eb559493788ad58e35ca1d244a686046e364f65333611739bd469ab511acd8ea8cb49378c8b54369a57c4a6a31f25343aa8cd0ba2bd1ab58eacc5091d192a11aeafae8f709a14c77a8c7452e166f84164a869a2cb1d10f272ba2857270e9654e4e6f92b26592265af518f86bd94a5e044ee6e4ed4a2d5be2bdaf5da1cc42994bc0955a8838a8c52c1c8fd0c99a6f51508872979960490cfca1871162c9aecccb2cde3a52ca585b518b538d74b2a92c288d88d44a4c364e3043aaa490a349b9559d91ab51219fb5d8f15)
(b 102
(k 0x36c166af3eb4495ad4476264c42fd4642c92624c63ad720e4744ae2244533515842655dc8cc5922cb1d6892b2a2a1226546571d5ac7c9086066235ea36393921112a5112d1709472bb2124ed70d1a8ace3b150e2235664ee264ec8dd2ca5c1d4a1dc2ce628d22b1f6892929727262af1862cb315ac75af43)
(k 0x2648f8a8d54aec767f212ba57d4223f5f2bb818e90d70cc44c899a587d28e51ec34b6894b5a8b1d7d1d64ccc5594b6f8b3648a0d0daf272863843eb05be4c4a5dac4c90750c7c98cada230430e4ea518e996b9312963b93b2439d57d4448696c7115a5c9c90c756a31c3eb04529674c915608a561b5c2846bc75864762ad10af4c9278ab246b94b276afa892116194d058e4ad4b93913286d72634b8ead5130b1a224f2b5a91d49d07648e510d93d0493c75ae264938baa463ac324f0718e2a35524f2b7ba7683b241fd465060ed12624dca0ded8e5fc8cd56864c4bad064e4acae848a0eeb412822354765256c38e88d26e0cd06b71069712ba6846d94aea3a8ad63e35ca88c7aa9276be0c8399249dae5b07d0fac96094a28e5ce7e66e9f276bd040cf85a08c7aa8678eace2ab1)))))),
⟨(b 175
(b 110
(k 0x2dc9291625d6a14646566f94965aaf3023f8b5588a59171d79b4c498af2ae975a8a7c74598574bbe65ac92ea29e970bd17b4fa589764bcc2355e53e32d58e8a0c34a0b4cacc961624b4b0aae052f2d05ea5eb3197cb0c2f69e888b75884bcb5f2f7)
(b 116
(k 0x1810fb6f464ab94d2e628ecb1d5aa5b1f2862cc4654ba7929c09fa4d2ca4c6ae50e5a778e91d1139795145d5c4ca87493ddc2bb286c688914a8b176262bb0d6b3c68abaeec22ec5dd3e969929e30481a949a15d42c38ebcc94a5a52c7eddc5a8b522d8c44aa5422a38b296a957931296b2a65c30b)
(k 0x2f464987191870d043c75863055e5bbf44763213eb51e647526c328a21db2bb0c998adca29e642d76af385faad0fd5d8bb8f92d8986ab96325943bdd4a58214c298a4d41618c39b8a0c36274512e5950e2bd335114186a4afd15e21c2b3254f90f776a97b2d8593d262f72164a62644d2f4512e544648bd89e04e20d5bbe05065445ec7e972d151a592e30313578e54c83555f5996856d0c57994bd61c65f25943baec3cdef7524a2bc41adc52e4a876a897495772d0d91b2f3aa94d92bf4a398ba586ac7d7a324499945daf45dd2e9f198eacca28f92965a216bd21b410b56a97a2f48fd14a7c65f34b1115ecdd8652c5d587591663cd4a495872d8e8b707157929a5d14565f31989925223457b90b14b750216b34b8fc64b694d2af218e963a1c95fabf)))
(b 167
(b 116
(k 0x4b4b98b19bae2c12de3cee755394ad855c5455a0ca1ace022ac3352eb3798b308a9758d64b7a5257ca1dce5b031621f5122c46196a2dd9289aa854ac494dc48a9533f89958d55662d4296895ac05cb4f2822c35d90a6631c5b6bb5718f73948fd0ea508c344e5c79ca45aac4afa970198822ea34f10190901afcc65b0b12e2ba97162891314c8af7eaeeae2159a619312631d1514bbcc99bf4908c944b1e2b11)
(b 146
(k 0x1592aa5569e2ccaad651256d831d2c62fe9e859472cb598eccc4756616765ac85ec46c690cdc5ea3a58d7e284b35b849dcce9aa9c3311422b42054347448cd17f316094f2e32d176cd2c6554a3c0e3ac307fa6ad56651c63d5e4325)
(b 126
(k 0x12d15f190af80b348c8b71444b98ca1a1df216f2d2ca2dea331858b5041a4d6b512024b96f2d12da7c663ab3)
(b 111
(k 0x464a793708f554b85accd379090b89b1c9685dcc6e69b9512824652755a794b16b3128a1135596d3c43843c569f377c88918e29745226ee2ed7ab51aaa7cb46aa5616b3)
(k 0x4b4a192d8592d8eacc5b8b0c2e8abf26244d8e23b4b38c47696465f24dd76b3166c74c8a5893b9cdc89b8c92892c748e8ee96474e28cacc44e3ac75a9112328091924b0b59cdc898929fd671d6692509763d4489a8d3117625602e92022564a494438876ac74a2c2cfe42c8cc74b8c95762b287494438992eb4f30d55f2b396abc508a19691d4659a3e45ecdc568b73d8daa852f47216494b4be6962166f2112ea2c4d7e4c498d145e893302252c76b11285afc9424a97a5925b4925127378c87f232af96be4ac9256a955b48d5282938cc75665549284d9b95723896d56669726e99c84c085be065a354a7a247f2e2938e9210afbac9616b312d4bc4d8ec3)))))
(b 111
(k 0x4950b1862be02f316e22ae1112b7908b789925115b1a42f942d2ec712d9892d8d92d1aa878a8b51872510f158588714a350e35910138cc4798b76ad3e3ab3112525e626490c554f8e83114f8e9b616d3)
(b 103
(k 0x85acc3b8975f8cd0955dcb566af113388bf418a2a4d663cc96be4bf63b0c368b78e98242e264941ac54e90935ac2d66fd)
(b 95
(k 0x69a04a3c2c4b91d2870b598f9909cb3735e446fe5fc61953a3c2e962c44857633616af216d33966e2d216242d3ae86ae2d0ba59251ab151670b7e9f43547a202a1aec45ac50228c8b17e994a83b95f80aec3eac43eb54da4460666a948a8d51ab598e92f8889eaccbf15ec77c894e6d5310129743cdd14ba8b3a2d661713)
(k 0x2c6d31a7152172521a455a711069b071a59c7457897243258e8bf66858c756645458d851169a1a44c89a431d202cd176305e61f56245622d3079bddf23f4908f327dde3ab316221d662957ee31667e9210b190c75eec7434db5b17e2ef1d4486994f29e7f5ac7602215e6254898b5b98c79eddc9eb3490d3df234c495fab3069c5466e363aa512a2d715bb8d366d1ca7b94a2c4e160b5908f7898b37291352be47ec944bf2a03eb5c59431aa266038b1e737ac88ae2c5db36625542d602d317635566a53969f1d29e898acc7459b8c92afdfa62dca475a70b434da23a6d21639262d535e4752585ddc3563a85d3c8e94f50bcc9894720313858d52270bc5921a7afc79967bb92f10af3a794f85b4c22625b598e9fe1623a9979b34fb4b)))))),
(b 124
(k 0x12b296c30a2454ea5087522a34a8d7227c43a8d7610f6313d43a358648492925c68e49092107d95c951b4b16b3ac355e1d49baec92abcb9b0d4a2672b2438d24e49dee4f6ab7712b9bc3562c926e4ac4488910e5f24a4ae82833d8959f4e2a96187b12ea92bd9a2244af1297256bb12e41e560e642af2aab16489f30e4ad767b11249656a35cb9c5292b19a0e62a52a56c912ba4c4d4625490944a5578af106a908b378438988722d82a114347a9586bd)
(b 172
(b 141
(k 0x47c5c88d59a4ca28b3a5abc83a945c8c6d2c5fe974549b7c52d925144cccc65d2d42e736252e662ceea1831f2ab4bb4a8b430f6326e2a394b145b5ad65727)
(b 121
(k 0x30ca5ad5972963260e30dae52c5ca85ce14b455ed7ca0861d2e8a30c52e36b51af07b4c9cb182d4d6d7196e72f6d2294a4d2e8b43286516e617b552aab11929fa4889172d732c5ca7dcf01)
(k 0x17eb50f62cd5e59c6ba657e39d3f5f16a334c0c1d663368b2725617aa5d291f18257b5c18345ac8a923ebf166af388af47af6be17b192e369a192b0a547b5c598b3438b3578a50d2af47af64e1c459af4508a55ee9421542225ae21dbe2cc5987160a1c1c68eaf28259a3d7b5f175598accae8ab4c9c5e945a7a3e555bf43a5b0c95907598c311aaf22a284b9a4d868fa588acfc8fd04618b54f88d5785292b46b0d1f4bd293f2c62f7033330223c47acd7a696c34523213e27ec71f4ff1a26507b48cd182bda2d045291f42cfa2f45eabd9a22ab3738a0d9cf94c8bd057a1d128d1331f61d2ebe5259b2b246d872b2e25d4b1a876252cbbc1c4fad44b84733b0ed2a2d064e484c0cec2bf1b4927e27ec22cf3b5ed5602c9)))
(b 164
(k 0x34270692636c3294aca4c9c90865e3443d16529390728b49958a8d2ca2c84c4aa32b2ee2f6bf3b24301aab248095531aa1948c31875595a4edb15e27caf15f8d2c660a845aeab4510e2bc9f5c9752877961ace5230d4993d049d97a25dce234a8b2c8fb7c4396ba4af4598b34389f2028b65b9d724ec2ab1f23d1490851d259701648c12e6b52ba5e6aab9979c6cec5e945167514cb9c242bd808bd3e71b495783ad7ca4be4afc7c59d0c142c9afd8587372029d857d24b98d516b6ba4d2c5ad7b470bd2896b7ccee521d43d8cba5a34df13bc9aa2c92c21ded6a1af66e5cca8abc62692545939daf45ab565713)
(b 188
(k 0x27c64d54938f75fd04498a54285e9fd1e0e2854fb0c6b8bd12a30dafaf2d894d2c948d79daf4e235c8fd2e5657527a0abc899662cd862cce733442b0c4a972c94f8a91322cd3eb535c4c89961af57e33439d7b212565056a435928923e1c4b6487069591fa0b5c17a6f948bd1929fc29212f6aab35799c398c91cd462aac959852ad452b345aaec898d595966c94f915256db3dd7e283290b9ebd2b94d544ece25cc6bced673d1439da8311579dc3267a24ec9398b0d46aa32423f7190a4d43293276191f2864accb3d4355ea0a5c2e65244c6db9c47d72d7d18a7d7cb5c9d432f341060e3ed65ae933d2ab15a592b406c2555335ec9bc061a2272914394cec59b9caac542a42da8582276af0ce9359b0d7a87)
(k 0x50493d350d22a5ae4e57a873d2b22847cabebf2127a28650d873d998c31ef0d1b650586535933d938b3186a12beaf2c35190dd45c92b6a86dc86022cc648b361af51e2beb913727edb90c0451af5962565766711196598cd071b5ad489af6f633466af6be2e4a5b245ab5c5a99abda8a8729202326ee264a491f9dc069647c73dd49dc0499d757b2157823192b32564ad662d59a1469327b015ca7c3989499cc1498f714adf126c9598db14280ae49592b60a9516cb0cd5e82f75f339e9c126ee0dec2f59b5f1bbdca6f5150e52266b523ecda0abcee4f44cd495edec3b9a51075d94d7c8d8a4dcc771a55c94960946535150d152764de7a4de2b014391b2bb2122629441e1ac999d7c1ed6164895d867a2162b5150d2f55)))))⟩⟩,
⟨(b 147
(k 0x584348db1ddfb3543c3a919232ed0f6fd6da8451b84528ad4290d12efd10ea710b199a91910b92bf5c22a485a9499bf61ec31764ec4b4a20e4792866e871b3949337ec2d5ac718631c4ed3f61319672cf3b277532e73f4dcea23397072456ce9b8d40ea914f89dbdd46529524913f898759d961999c44a6269bab50e28cb093f9093f92bf5b6b915a21f2e4d4a1c5c3aceec24edb6b7)
(b 168
(k 0x9733c9d9378fabe47d3bcba642edfb610b92eddedb2a2850f6176fd17647d8667a1f2e3ecbb10a7b8697db0c4ccd2cfb085ab0c4b9debb6da17352c215b1f22abb7bb842654e29c9bc550e22ab94f897216a7618ad23e2f3559d82d998a8cee7e8712e4dcb6538975ca7c538b54bb0dfa544b095b98c7cb09515868e5866b3b7b9370b798d4caf95fb0ccde6c7)
(b 161
(k 0x14a4d4ae9edb6a107110669e48715089f1064b6a287628a15d84ed0f015ca8c9d97910bbcd048f91fbc8a731d4499d850ec70ee61d199a88b31aa30bea726ead63b0c5b8a7c79359889ae4e8e5ae6e5846dcc498ac2a6b1cac97526e75c294d6d8a707636e7f17b0cd67615a850ada88b6d466e5665a21662c78f90b129b1d84534c73106363887c2cd66629c51e624d44598150cc4c76116314f37a89611a3819aa1c8d8276c761988c34c66adba1bbca08b5d866a36c50cde762c3812e6384e19be173b18e605733198118a856dd0e622845b72eb51225d11258542d13425568e5866a13f3bb6937aca62ad15a858fbf4a89619a9731011ca9a871d67633c628c5283635ccc7314b6862b4a8cd463e142b6be50e6232ead9dd863ef7)
(b 91
(k 0x1355d93526b8979a9a85cdd1b25a4a66e214b6ca501a397b26ab92dcc3aa9291a22e532b99b737b1d0c58f0258c5c9de6a20caa8db9b8db96bbcfb125aabf54270a033b2864b66e456764b4c3aa894d9c7ecec98cfec70f1863f5c25b8b8c3cafd84c6554c2d0cb0a84aac3ce14050e1dc1419aa8ec6f317628f3592bf4fb4c955129b1c3c76c061733)
(b 189
(k 0x1da5113e27c809014198e8751b1418d160fb3ba8d0e116f34fae4538a71eea3318772b2c743ad4b08fd13e691ba779a8a315b5b2fa76a2d8e0cead10aa970b0c4385098d4611651a1c428ad50a7d8a13ea35c87713231a84e15d8496c28b10f591615ca7c76cc58e1766903bd866b431eee108b5a88b5cb1d86970aed8546619357e92924a42e53631617e937a8cec6d8ad2664ca84949de8670a03a94588b276216c74314351147354053e2dc799355cbbccf106232637b92979aec4666ac32764fe4a2d492b0c50aee3efdb68f7316fd36f372bb25ac93f1ee42d4467c06627b)
(k 0x4ec4d6fe4ee87372be0c7ad4e2fd9d8b395f4cbf6662db439b8ed276fd22d6d9fc94b0a162ec51b146dad46a31c9aae4639ee1ef359bad5324dda242c7c6d9450ee8324afd142cf438a9106215faa34f8876487721a6bcee87a028721ea71fa7790f459356ea7d721a47da1ca75a8b52b228ce49d57256d5a1d56a871729f639c910f430ed4fc3c23f85adcd58624afd216314eaa3152cf16a20dde20d8e12c13703491014fe44c0d85462a59e8705ab1c92a2dfa6f1fa538fd568fb09aa35c8a31de8b5a9ec4cf0e5a887a18a929c4b6b2ed879619ab0d2f55)))))),
⟨(b 137
(k 0xbf17f492ab3b11611f1ea3887b5cb451a5a4b6164a464cb6362854586a9c95843a2c4cabc80a8e9215a751567f0fa15d0ea39682657eaf0eea3618990d34315e51c367628c54cac4b686266570b1330d46d4ed71fa57847a658e514a39514c4fe512625152d9593199a766d53c84ad8a32b6991288f096ca51ec329c3b845a3d861a54f9b1e88f1f45fa644c92b2028f45a9cdaa50a3a28570a386cecfa23a51642bb15f251dd32618bb102af236a353acc589233627d9694e1630d0fe20cae3792545cb4446062c4fec3059dbe1a5c425bf65aa74781f54b2d25aa75193f26f4b0aa574db330b2d648f2b26663e572d019636c324ced3297)
(b 157
(k 0x51c63a8c929fc9982ce4b172d7339e8a32675da0890a5c59c968e2ccb4b5c3f8a391c36a7a2e3c5d68e2ccfe28e51e9725167371665ae8f3321b2b4c95d2b30922e5764a51643472522874595a8d4f6512e2c6ba4968e10f0151a12564579162b52e266d636d1c9592b21ab2a353d245385dc3495a9cda2c441c34fd1faa74b89714e2468a7712341d1c418b148c2566d92561fd9f52d334aeb251489acc539893fb5c246b32bb594315999c4c29eb32b519450a7bad24d1cbe8f2d0a3b0d3259e3a2ce424945f87153a946394f131224997653ace664a449c8c5d9c4ae8b3b1a26e3a18834950d24a2feca93166bb0fa1bd422671138a9e56b5)
(b 152
(k 0x2ec41cccad8af35945286e15dd248b8ad3aa5e2b4988de43a1ceca1ad44595b818533f81d677371818d805cc55b43369452b64ded64d23628d5a2b507431472f21a9c8d9039996a45c8be4cea20c5c8bb41cec49856a0d1646d76a71764454eb5a193b176a72362869eb597a9416b438d94512db3934b59d4b391356a3743132b19d94f2377b97b5c3b86bac4fa20d6a4ec5ddad3220c8b91e4caed4eb3)
(b 142
(k 0x4ac959554ba3c5a8b552945959274bafcc72ba25ca33a851d955a50495d4506a716a49425d86bfb496b256754be5a16b4391c6c9585154f2b26628b2d95936d656c20ed72b3a95d9793328b110d753cc4c0c8c29ed72da1c4c588b328a8b17e999d95d09792c8c5fd158614628cea4a577450ea5dd454f17)
(k 0x22e6bdf48bc0caa897369456b895b5c736b2d664c869a7a2946421c54a2ab2d4b9456b9d45696a1b6566b88b9fae34b9674328a4ae4a2966628cce256fd418838493f899371c4293ad37a52526d72b8694b27629b1335eba2cdfb432de2ab3ba2cae372f22220e422ce1a11ec718ea7106435fa45e4620c4cc345ac8e8e90a5cb4917479834c95ad70594b83d3f84ab6522b392ac49b870cde1a4b63a8d823d870d958d93562848eae89796a0c3f92efd058bf52e8f14786931368fd4ba42a712b469319789758ace4a16aa72372b2369714627698a9e5b1312e4b4de6c88d1467953ace86bb))))),
(b 124
(k 0xbed553eb926a47c4fa8e4ac724abb23215b1b27687a2925133312ba8f26a9f518b9131a3aecc388915262a32ed92f7)
(b 110
(k 0x12916a21cfe4791f23f5f23f4b4fc9494c2454e46858c9132b9296b58fcb4a3947a5894d1c42cc63e22a59d22c928f299dc84968a3c963f1127632f8f13f7d8fa122ac43887ae9fc55a3e6a50c89cd44bcc6221566f1119d9dc81a7ca090a446d613eab6d08a9be3f319694b51c42cb4a5a0f351558f8ab64cee42ef25252e360c93793f5d46494c84a895198c462e1ad1914391cb4b0c845d961b1c4676f722a28cae89fb6c7e4a1fe6a454555469f988d92c253cf29f94913177bf94b17779a7c7e5af5)
(b 89
(k 0x94cd4c591930f5d2bb4157c55d56a62a75da78b52062ad92ef0ab478b54fbb6962ae462bf5d111aed1d4f52e522baed98c5c586ce21d194a531a5c4c5d8bba292117296a434554d0e54c4b5ea92d754623445572871233ceceab2659255455d2d3113f2929f19495237689f0ef4b95151a1c5c95d5db6c76a66233b0d12b92159888a65762aca9c1c32a65725744c556b9167072762ee9683bbca0919166b99d8b5948b398bb4244a79b4b96498b598ab5dbceda4b426d559dbb4988bb96bcea31f246215e668852894b326ab52e5322e42e63e57e06990c5aea323de763665259e4a87cb851ae51923f3b13f290c628d5723b0861296b30a5a5aec36ae69f43)
(k 0x4444fa23292365151e1e71bb68870beabae89988c947988fb69b3232765169f2d18716d91a235f2535515379915a2cb54b9d92389911222b79c4438a37bd745188728deeb91ba27d46266065b45aa7ddb4b8b945252b695b96929aad1c5da8f4b8397f099ec84fd77265860e61462b6c57ef761a98b52a5852dac284793f79cba642d50edba5c5c6d8dba5c4c314ba2ed320c56ec5ec34325a25a710e28aa4b974395d44ec20e29d2bab528ab96d92d25abb25ab34ccec96a8e574aed1c27d873b76c2cd33511f2ce622a4ab2cc8c8aba3b14648a961d2c768c5a98c9a58c5a3c1c558b38bc4e6a3dc54a1cab2cc54863b9ac255b168685))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : (((ClosedState 279 (0x60010200400000000000000000000000000000, 0x40000000000000000000000020800820028cb102080080000000000000000000000000) ∧
(ClosedState 279 (0x80000060010200400000000000000000000000000000, 0x40000000000000000000000000000800028cb100080080080000000000000000000000) ∧
ClosedState 279 (0x60400200400000000000000000000000000000, 0x40000000000000000000000000001101038db111010000000000000000000000000000))) ∧
(ClosedState 279 (0x61000280500000000000000000000000000000, 0x40000000000000000000000000000800028db100000000000000000000000000000000) ∧
(ClosedState 279 (0x61000280400000000000000000000000000000, 0x40000000000000000000000000000800028db100100004000000000000000000000000) ∧
ClosedState 279 (0x80060010200400000000000000000000000000000, 0x40000000000000000000000000000000028cb100080088000000000000000000000000)))) ∧
((ClosedState 279 (0x61000280400004000000000000000000000000, 0x40000000000000000000000000000800028db100100000000000000000000000000000) ∧
(ClosedState 279 (0x400060000288100000000000000000000000000000, 0x40000000000000000000000000000000028ca100410000000000000000000000000000) ∧
ClosedState 279 (0x80000060010200400000080000000000000000000000, 0x40000000000000000000000000000800028cb100080080000000000000000000000000))) ∧
(ClosedState 279 (0x80060001280020400000000000000000000000000, 0x40000000000000000000000000000000028ca108400000000000000000000000000000) ∧
(ClosedState 279 (0x80060010200400080000000000000000000000000, 0x400000000000000000000000000000000a8cb900080000000000000000000000000000) ∧
ClosedState 279 (0x80061000200404000000000000000000000000000, 0x40000000000000000000000000000000028db100100000000000000000000000000000))))) :=
⟨⟨⟨(b 187
(b 91
(b 159
(k 0xad28ae50b9588b95fd5b0303bba5823f55a146f3699236b843a8c106ced328a566473b15a2b430cfe072d5ca2c678d36093115a69c8c5f64659e8b255c859a142164a4b4a0c8eaaa317ead15258c7258efec1798b8afc599fc2fe4625da659d645ca8c96c0d622468f14628e06d3658d316369eccb4843ae65b035dc1c9683969ac22475917e3cdae81172a90d3928bb96c0cea3cc5dbf47c90392afc56ace7a494494fe266b1c0b4d453f440c8e9ec317e354a632c9235c4bafc3f8fd48d16b92ecf635ccb1072831b369033fae51e284c31ca3f4b1df50325ae536ae50a3887512d7288148afc29e2c4726d45ae48988181aed5aa7)
(b 119
(k 0x12d1ca20281a391b3e492a36f37b93b8391b123a3a5c46c3a9153afc29f1b29e48e768b8092f839270e9938f480ceca79ca8553ae479885246b1c9c589137ccecea41c9dc6c97c4e7a46c3f91b4896325146f3a7b0c5f91d698918acc323ad392891a2422a148124611d7e1028569c954e53c9287569cbc9dc4c918c3c96771b809137cad4579691230112580acdee54e5a1231b538d312580a471b9d83d21248da747166a33ee0e29ed311b2fc0446e767724d6acb)
(b 155
(k 0x14716258e5f1b0aad15e72349c69879bf93324b030d3c5c6d6232ce3022dfda6c146d6c53c28dfe6d99a061b53125f4517e2fcbbf15a75966caf98bac8f346dfcb48d3acd545a8b536d8e4a2c481ccc65941b1c96374b1fa5a67a60469da4ab8c3ad6ba24ed22c68b7114657e8aff1d22cd97552d265dfaa2d8e4a2d449572ff24acb29e34d96b191ceca2a7a79909939451262ce6262e4eff19ba38d381aee3a20424d76b329e3ceb22edf619eb12be3ae76bb81dc4a7d542feb2ff92836b0492a9c40840d671628e76ff11d36ac646ad)
(k 0xc315234e36b50da27b715a8b5848b52e37f8ed2d5b2064b444eaebb4591b116d52e2bf29e53c809b6e2bb26313539470eb0361ab4b194515a434c702516aa166b524b3d8090191853dcc97d3c8d9562c69f550db63888f926301081cc72ebb89cec4692718259d6b1d15313a5893ae420626a724ec3568d312b2f55c97d1469d447e8bfae8d3978ad91c4e76ff))))
(b 131
(k 0xad16b5513b2dbfc3a88b3f8c75ab5c49ed61d6761d49e96ba7c95ae56c8c838ff6b898b1c56d3e4a15b0791c249d8c7559337f8fd16aab27e756bc4440d1a41efe5ac92acc5d92d4bab68e25493893dae0e8d18e2ee0ead7f88b1ff072d5af1d)
(b 119
(k 0x1271745ab8c474b70723e6d64a4fc46b045fc1dfe24f11a3dd45f85b6990f598b521ec180d249f9c64960efd18246d4e4f586968928b4a7c6d6b4b07f40825c38d309b9b3690712783975fe2bc65a5c22aa4ca25c61a3cea2a483e6c498dd493f56a4a9a4478cb6382cd4d526791f1bc65a9c9db0cca11f572a651e7653b1cbf2aea7a4e1dd02c333cea15b0f7f8e318ea48bf3160ae761d23aa971c7cc38abe2cb24ac6d6a910da1672d146a73288db0c308a70e9ff2715a14e1d147458dcec5191b539b4ea22ca32282dabc699fc3aa8c519b60eb9)
(k 0x40c46dca14512f2d5fb96e6550338a736afdca910ea5c4da21736b9336305f6a39592ab03a5903177475cc1c41d8e9d817f7da5a3a91c1cda3048ec1c83e6c53a4459e0eb98793b24e1730fe19945ca54b388b8ed2c576b2156b9a29258e87b99d3b9393b1166d24ef791c1d1a52c6cc3c2ac1c9dca46ca0f2713b0db075cc8ca289123e4e1c2c74594b83c755aff2ce5ee5e51676247870bf7f85fd645fd3e4a8dd2e0e21469b8c429033a86774a2441e9e71848d3d7e63d1c3a85b748a7a087561b944b95341da619533246136a77563b2e3eb5))))
(b 193
(b 91
(b 147
(k 0x99b344292119b1d99925839f44957e2fe024bc669b45a8cdb3974998e8b52bf250b35ac760f4b080c96121c2993363a30c98c764e49493e2e0ead0e169a42604d30d3978b575d7494d4475bf6233b20e7594520f255981ee0f256994e29daa1b459b3c23aec7eb0d5b0f)
(b 159
(k 0x32465d34a4c049891b538a7a695946c99c1c4f8c32ea365f459a8d0383f864ab123611f71838a35d8ad5391b6b8c09296bafe0229c8dc1c5765d5c808cb2e8b1276b92b2a71aec38d90124e5654f49428acae465b5d322af1b08f1b459a8d637d1722472558d6453b960f2f1964944fb4c5d8d3659f6922fc2eae53244481e6c93a475915a9f5394517228c98b25a65fc9451c8e0e4f497c4469ca498c8c2d8b1c360651c9586f31fa2e42e6027da48f31fa8f6189f106492e61edd71b1922028b5cab54ed5)
(k 0x58dfd1d132cb23a215662659b2f2ae4755ad514eaba063363af321a65a4a24b0d498b52ae55e7b1b25e2a32dabc4602d71624b60230de625ad506dbf8b1c5851dfe02176a76accd5a355032433f163272423550399a4e186b1979f49295397b5eb64345ac75031ab272ae25b5780861975ab1b0da4c69246eae96cbe9651c568e3c98b5aba9c64e22b10b55c971819578d8d72af7188c04406220a75ac46f6445c655453b5e372f9dbac989658e8b524ec94ec3254e1d7559d9af931d6326bf7f32e2246becd4e708e18ed5c8195915a2d5ae62eb71b40e3a75a4e55c8196aeb9dac64a49c5db2457cec7e8aabf6a22bb3b8d8aecee46514c993cc42d5d63ae762b35f6485aa9daf2597947172929598ed2c90ab4979039e98b928b3147338eb25e707)))
(b 131
(k 0x4bc9d93bcba1f2521f232965ee6620297c4676892768493b8389994431e122457f7115a18e5b42dfe1e41c63931acc3c4bcee4656c87e2c999070ff0f92dc63a93acc4365e41ed64744963b3341d5a30e2b607259dd1c3e45db566649c93899c5af73325f0764863c9441e4a3552f619f493853b5456c9ad8b50fe63daa24d6a5d2b6963e42ead5479dc849493392911908b51a72116b1da590724297d6c908aeafe233b3e93b425210bb1d41d5a244a320e4ed226aafc699fac3131949078e8d308fa5da442cce4ac787bfc8e973a995b263533fe4e15b254849298d9685abfd2fb98ad264eb119d97323a92d64928993a8992ea44459327f2e6264ba2e4eaa3878bf0eb2f17e25eb218e8b3f93b5ac960ed7)
(b 147
(k 0x80a3a7d2022831f8eb4c368c5c1e964ce3ec716a30f119d93b7b8999b60e4cd0132d4e4048fe2c2164a264a2c1e3b5b0cf92a125d59883d2cb291d83907ad9079d97420e960bb8f48c7c496970f63a542fd2230c8fced671a8d312787b0cb52e93b16a2d4c748c7ce186d8f87da5c3d329f91d0bb2724a4c4d38726228abf8e8b58bfacc9cb4a8b0f92dce0ed710241c4048fc74da15b98d918f072e91d14ed5168cf28cd51a641d7e2659e1511d728b46a974679d4fa41cc590fb99b4116e15fb9453b54aa44444c7ca2c3c5d09992b1c6cc7522ad)
(b 119
(k 0xa49741f62287cec808998f94931e2a4fa990aaad87dcc63897c4602133a124efb0a94c9740553230e4f731f228af993853be6024b63a752b634b362b463956e6958f85d12247ceac905d9391128b318fdce1f5311b6391b80865192750913a8e30ee5d62c6e38e42474649d4cb931322db4dd9dce3eb523a28f27276476a65061f318f91b24f0f30edd893ae493e1f1649ee731978bf0c98dc74c5864e76d7272d65f445dad7228d9217e25da65151e5d11ec7b9c3e4b07)
(k 0xbf17e8512345a54b9ccc72a5c638ca56d0a2452ab323a47642484b8c763e1f487d5470c864b07125598539f4d3131a4ace3e3e4f315a23ab342869b2ceb1fa99512f68906ad46ae25b7b81c84478f9538a779b94918a779881cc5a6cb24e47ea249485878578eace6634c496e68911f1472f9899749c51c3d1d92acc639257d93123b2524b1f81c84538a77991d69966cb83b249091d69841a6453b8c42afc998c990b1c0aa678b326a39937196f35f5d52da662c34ccc2fc858e5d2666580dcfabf7188eb2da64858f738f8d32472f24262f2e4863b2517e12f1d2e8c73ac7e0eb5)))))
(b 131
(k 0x425213e4127c3df490a0f8d638ad179b4b1d0611ec34b97f2510991921b99f241c42aa483a8f2724283cec9d93f908ada3c0e4a2832f4ec2a65e1533f9d93f93dce227512d8093f243331922fd223fcec555170351e4a9912f6b93b35c7f895599076bb1c599aec92ee4aab12e41c61c3486ceca3c0e4a41c86d1e4e43c30e0e494a73b91851e1a3559240d8f259088394786c947ec85773d2e24968e1fb25909077f8916b8d7206971474b8916b954598b33e85b6baa57e484d7648ff2421fd672538496b4c93a5d771d)
(b 147
(k 0x12f23b330d387aa4838853e9b41f61e2ee3a23f0f29de60a93ec95a641c87d2d8e8d24a4765ed72629f90130ebbc7463c86668f93197a54928c79089525ed7888f309192a561f3b)
(k 0x1548da4ea9a14d992711f732a8b348a54a5903508bf0537b268cb206bf196d329c93bccfa46d0324b3b1cb27568b31e67d22c5fa9d2aa518e49c2ce425260773428e52e6852962065156a961e29c569b450493c0da60b321639d45acaccbc7c9677736886b0d4981a1431df6166ad12645b1c99368b39d8b3938b327a49556ad2c231e7b1b18e998195447566cf99b24c385b64835b9973bb8c79b42b6e78311d968d24c448956e7534a91b1f3012d2c388d9a7064bca4c050d486e6952a22c23a623839382ce4b1b80a9676d7262475ae1b49da4e7d52c9d93b9e8acc845fc0e3a1673b878cdc8481cee4ea52364ed8e46c51e0d3b3376b93b5e4a1427d123b683fc6caed1c2a68e558e8c5c6e1ea5799271277d94b81927a3ab63f07))))),
⟨(b 111
(b 121
(k 0x2ec32e0e24d6ad71761771f24acb838af06d50a4d6ab320ec7)
(b 79
(b 155
(k 0x6d24642470d1487ac73d1319ed461aa71fa2bd6643da62e30d282fd24f231462e5c23856563ddc63abd4f251f617563e5e82494a883993d054e40c70a65771f1f63172f8685b25ea169b2c3365e4ec81dbcb5cbc878cd97a07971c96b0a3b1cbc9dd5ca262c4b97dc58d398d6429e63655aefe5656308550c0c639518eb34bd8b387ceecef3)
(k 0x29d970b98f8fd24ad3cbb848f8d30b98f8e72e34e6f2736e29da64bd730f11e5fd4eaf1563344fb0de65edf22ad4ec719ad518e28a612071f19b2f53945236b37c8599c4b3c9c7bb35e62e5aa334bf9593a949b58a4daca2c6e3e6265ea70a7a88cd14f6563be40a31b388b3b288dd548ba499af314e29d72d5b1a144292733431ed65ae4ea72ee3e24eb921a69995963848db1df231c61a15ab532c617373369635d8d324e4a4daa79291146df24dc9bb0c246d62cd8c38889519232728a516ae888c5d261a525160ce5a6d7981d51ec34b4514be0c6ee43446e534555cda93a9daaeb1762cd9616b8fa9c66a4ea229c47cb2b35786d2772f12338c7c29cdaf9638b914ebb14ef97592328aa706338b3491b1daab5))
(k 0x13b142cd09f60a149395966ccc448f996bac499235692715ae144c1c488c719aa149886d2daab50b21faeb1d6d725ac704499cdaa7bb89127a54e8229e8ac314f494b64e1b427e1ad510ac115691668bb9d825c29d267b1f28566d4449b1d6a7511e335fa30c56e458e4ec5a86766a4e162b451b84eb146948c715ae1578af1b5d72532e28ca7dac42c0ea22bc90c0dc31f1c2b1963429632c75143e0f2f5390f1a634e1f6310f928ab3325e40dc287c1c2a27b69ad49087b1a6b592bad7628c75cb487857d450a21487ae66615f114b4a9d15d6a714e11c919dc5aa1ca7e28c157b1df214eaf19e12da89ee46b90a387b4d9699)))
(b 119
(b 157
(k 0x41c28ec67512e55a1421c24e0edba19272225ad86a375ab4838a5d0c5fbad02a90852236d28b0f3e8bf1667b17ef9316216c6c375a643f622444264f64469a336ce93216a230c7cd2c69c4d8e2d74552c6592349b6e8648c5fd1456d045aed32525f0d2864485353b4dd6b5)
(b 121
(k 0x41c3dad4608eb5f8ad5992d5c8bf5abe4578b921b074c89124c3babc4cc756acb)
(b 85
(k 0xa723eaf14634d22c71f23e5730f18653863b4d9643c53b1df221ec30a761b1de62e497a9caa91a98b2c488c77bbcc63be4eb532e64bca8c7d4e46c63d4c88888b1ec6f715e7d798b32e70f7ca145c84365e7d6591d28ef78fc1c6197243439b4c63914579ed9644df2b50af6187b0a78891ac72622bc54a4622bf15e29cb63f8a728b0d51b0de60ebb35142ced2918c3122bfa2c3c5ac4df2eb)
(k 0x51483ae459b3454b1c46d72334548a943d0ceb9285aca2b9113511874308554b1e3ea7039429d6f310a54d1193911a19d628c53aa58ef912248d5e2e59a08552cb1660977995153a152241c65b3c758a71eef942afc8f92d378d37ba0e28cb8a454ec75487547c63d2c70d8e33cb9b1e863e414d0c53dcd0a9119e3e48888b63bcd2251467bcd46eb56913608fd10abf123a6b1c52d8e31c371d685978cd1ef4322250662c78fa9c545ee29e8a283438f8c718efb89be4698fb23ad324498f6d8e2a27b49b2d6a81))))
(b 131
(b 99
(k 0x1b438b4c5985d698b320ebf0bec749899b0d2f282b3dbd123f438851c74fed3296bf7f94b25ec77c9132cc299257eafc41896444b2ca5465d662d35394b29617ce241afc1eb1ca76aa04436462b4a2a7c50be42c90b569653da4d7e4a451bfda628450bf44b89143acc4b90e388f6bf14650cf6d35db6c1dd86134fe4485d093848c392b1c11ed22cafdfe34c4364b8b30c5fa6e9f4c57615aa1173457ca64225664390d0e254b4e5e56491d04516432523a474fe53b4dfe31df24348d8af8486d3b923928ad43b1ca76a86d21a15e4a41d2eb324a11e3689a9cb188ed0d072c9433688954b4d768d)
(b 101
(k 0x2b46d10fa78daa70fe9d88a2442988b7e96651a7c53a4a7b1b31136bcc4290f3a862b18a72930f46cdaf92b251448c94a3ccd6bc58a2c4676ff17643443c8daa29c5db545994e91b18911865660f253e459a9c23e8a41d66bb28a63e46d5938ff35415512214b61fc6190d53b54437f1761ff731ab7f928d586944accdd52564a2d04a2c946853e495669689f2a60e2453231d16f3166f918b55b54869457e892bf51e1eca2c9566bb1b2516822cf318795190945928a1ac7458d88f0c6a11e6b386a9cda8d083d0e4a2930f7c9231b28b24b2d6a827e8a1e9b5fedb)
(k 0x2fc92889216d3287253691abb28649492a65e64944bcb5f249c20516ff25af911625d32f31faa716b45883a04ea42d262b3817c96b2b233ed69979881539b43fd334721624c93c2c2fa04516de997c92d14530a65e63f54e915f84caa479a2c1bd1c6c86d4c86b0d69979870b66164b5f21168153a448386f7c88d53a8d8e2fc3f516ff0aef30ae3bc2ca714e42c934718e19e894087119f271a6a91a6a2a0616a36196b3174721aa312d14f457ca621f36b4c4da46c86b8492b0d31a3a645f88b439b1499433d896a45f234e62db24e21b252486caccd3236a74891d51a3576ad1524950620e1a0daa106d50c354e5148485fa2d244097724edb5692554cb4a75f925112750da8d1bc33a2c35a9c3a8870ce936d893da52346846da46dd5d1665e5a53ab58e1f43ac2c53a34418818588f21a77468bb53a8586d5)))
(b 99
(b 155
(k 0x81c745063a1658e58ccd063955524bd9a21cb8acc9438b4efe226cf4b0ff3a8c78fa7e2b424e862cd8faf1c8639b503bf943b3ae42c8395c9a64759af71fe2bef632ea21ff318e9551965157e2eda71dd792149492d0c428a78688592cbca8885978b6cc469d0e82a3c7c66945598855f88569bfe9629c928bba18cb0e2ffc59412ee3eb30b3c7444d0e8abf10a32d42d323ec77ba042c8bf17e936595729eff1685d95165accc77b8cb2c62169f1f0daff5ca64b68a113ea92da61a868118699a5c2c5c8b923a42e86bf49886acc50b4d962fc5f94524b4359a4c8ea8576db)
(b 147
(k 0x11d334475822bc46c75724759afd286514a2abe3e8484f9c4a18af5bce22ee96419fa81176992ee1fd72659768d8eacc3a94528b0ba194f1b65061745153236a89317312765a2820caf45c089f24ca7da6967ea04a794f98a663abf28a52e860becda88bf6a8a8b350b3a88fae51aa707540a3e29c7728b0ba1842a7ca68fd3f89f2b8fd0ef4ba1821bf4bb88a04908752b8a962cfe485965da363ad30ea0ff7529e7723a87223254c8592b3252ca9d91d90b4d1ac7)
(b 121
(k 0x1231faad126245965443f52ea15dacc25d4247596165b1da4a1d15261ec3dab4a2a7c56a4daabf14650cfe2647e9ec26c7576d3)
(k 0xd518f21106514fd34ea2a19132264d4858e750ee177510bb1f6cb38e04b68bba28bba8d2d665a46acb46a91d2bcb9b54e2355078129e25292d8ed22ec4fb5442a4e8b4b5f91d1962b5774b698bf14234ca2afc7a56d0c41b544459a166e534c7a3e8af56d454e50c6695aaba4c698cdbd842afe86a77e8413dc59a451312252c8a49869a9d1214ed32456629b1b2a333898f423a1224cce2ad0e2e6755397505744a9da66d1124c62648ab58e811aa20e462b4bb7e9232d674a4caf28ad528b43539212623f5f62e68b43172af14549c7566262263b3a8a15a64dc4991d929f6b348cb1c4c2692965b4d8e8d28a17f4b176b93f5423f45dacc5c90ad3a88a28bb69cc469c463a58d4f12687123aac244499721aaa94c944a66285b4d8e99))))
(b 95
(b 147
(k 0xc724f4b1075f9f4a28c766a446386aaa4b7c9c668d5549479d96b93dccfa1b4a8cec61c9e6e7518e18f37c58c70d6d320e6f1f4092875c8e135576a72b2c354870daca5863b6473af2461a68b48e5c30eb3379392321e43f8e511722ed239728a4961f379da3459945579112ae0869f3117e9f8e95909136d3e1e5649da8abf7088b1c248f2e3845acd64d2f8989c26b8ea458e990bfa39273171d28ae5168a30e60151622e8e728bb3694693262518cf11ebf72abcfa47c84c9c2e7455fc3c5f8d988c766e036af166cd1fac310a5bc84943a2d5e1e29d5e30e4e8eafd2281)
(k 0x9111af30eb0b11a31cca44cea244b9a65e61d43e4be42a46166ad4c2e45c8e57f468a70da6544d025244b6d6bb29ed56dd0c818912ec5389163be50267c40d649b959b9c9e17330fa5c9475ac9918e810b98194b2d6b9468c717e2d1f50240db6938f931384c59c325172127030da4b6070f6dd0d762fe7d085bfae4c18bfc0caa0eecf3e8c72bd729917e5558e51ca3a145a2bc53aecfa817988535e1b5c27d2b2566ee3868f4b12da1b6e1707))
(k 0x3ebccb58fd7490f798af5d87f0ca9f1ee564fea924e49c9a41dc2a369887152d363b0434e3a28aa76a883907a2dac838918e8d907343062a73b9aa41d8f8b0f243d4f77369431876f18631da62154e5651d35469b1c437f1a623d4e30d8e5114f37548d32874524b07145928d3488a72a2d32df25ac92372c3e765144260e4c567a2d043f63ae920e41dfa41e4652cc596bb3a0e8b2503fa0c8ed964a90b4e4eb9)))))),
(b 104
(b 172
(b 176
(k 0xa5127ad8b114adb9d8b50ea975e86dad458af57f59bac36ed62f696a1945978bd286a509756a8edb9db5c6bc0c2964e5acd88c3599a767969a0cadd71b0dba197f1434ad1cb9947a1cad7a4dcbd2fe38e8f43181a498159a46292c3a0cad6a142971fc5ead467927958c359abda31f)
(b 186
(k 0xc323e5b117142b6c7d869722eaf2aec68c0cfc75e362e31b4b8799d2bf8d8fb74a597d9592b68927296993342454a6b82f51f274bb0e1e05eae73b270d561ed45c9ba2e5877d40e2e13c4c8c15ab6c5ebdc4babc5a897292b56b847e8dfec316f2b8fda45a94b2972b57dee01c97618974ec33b0dd633453bacdb2fa5652ec3879db6545a95f7b82dd7d86978f98d31bb10b6dae062b4517a35e7649c3bcedfe958afd149597d5e8afe35aec30bd528c79597d6bbaccd91550dae2d656b98b93b2645e9ae40d4ac322a4554adb2ce35e9e60686b9878b543c8b8af688d187e341b763b594f5adb63f23)
(b 106
(k 0x35cb1c3cff21e215ae25ca1b5d6a7fda466d4a606762f6565645f17a9735c3e8996b9699593f48d5d0ce3ad157a7f3562e25ca29c524d649d8b99997d918a7a29fc7fb561e4846be6499b1c5383bcc8bd59d14458bdafc8e2aeb07a4ac7fc54ae84da2c5d7a514a1c9dae50c7f94742af4939475ead63ef717a486564ada265c759436b96a991a21fdd66acaca1897588dd6aaf62e154852b4598971ba9142af410b21ac8853fb443fc9a374b68976eda642b58f8d51aa52d8cbe91748b5c6d8914cbfe1e564c497dcc86763d74ca9211a236dd65ea5f125642f8d7338d13fe256607f59df4b696d1da5f33458ad2c9d890ab68a818a11fead12790ad63e17cb328656656a5091568af58bfe1f37)
(b 96
(k 0x3dbac11dff9d0f74b8975a9ac2d66e98d74ce852bdcd63ac8fbff022ae2961eeb1f4cd17d95bded2cf1d62661ec4895c6c66c3cc20cc3361f813b85ae74db1595abde3eb31431673745d6a354528a514ab595859a657b1b14f0f75b745a93b6d8b59b8af96f2577d2d2b5a6c5def23)
(k 0x14220d7a8dbdc5987d6e9579183ddd53d296998a91521eb99b8ff1d61f53248e57177b86bc9c2ce2b0f6d97c8794a24cc0b749594d8b92117b716062b4527614c99bfc5ec862b5d14a3461e2934735e2e2eab8d143387fb1a8e7fd762a45c9ba2f4590ee4419490d7176796622dba2d64656c58ca65162ea526eff13121e61d2ace2b7d7591f0ebabd74be95f8f8a3c9d0f27eff8ad144568a9b90fbec8db645c8fa0c346962857b152e25f4bee045f59f718b95b22e50da34b1438baf62b451d6dd24e286bd8b91747f73237ba1c5a8d710a871ff3b0ad276a587a64918a1c7d0eb56d9172568798f8ba4245d062d717919ba99106b522e52c95ceca2a9e9dc3c6e9653f923174853214b433032b5aa1dd64aca1bfca1b5c9597a4ae362f63e16f17418a78bda1c5e4616aeb6e92def69)))))
(b 188
(k 0x2b4b89178a8f7dc8dbb48ad61a4caea9e36d151b70b6b91f689ff270e58bb54526ba3cdee2b5b645c8fd3c68ab5336189985ab0e9f1f96af4798599799692db4c2d9e12c858b4c2d329d94f9695939692cf16a5753e99b0f624dcbfc5ee25a416b0b4fb0ec22cb0b918ad2fa5f26e21e169dbcc9ba7b3317d0a7b1a4d762aeb)
(b 100
(k 0x13318617c4fb0f1add1223ad5a26ec799a37232f26472a04c9b87f2e6b5759172664b7ba0c9d8b57b8b516b9525b741be76cf0a3e3c75cee9e23f7599b0ec22374b47c4ae963de4f85a48bd2460ceebe088d89091bcb1ecb691e631cd729ebd8f93323ec3688a7c2c8dd248db22b30cf8db0c8dc8cab8d58dcc5d72d)
(b 92
(k 0x5f4c3159c2abc2f97dc8857619ca17ba543844abc85b949f17a16a3ebac57af4c7b98c7216eb48a1f2a34475d3c9492f75c2cb0c5c28696107591077d759cb31c2d7426472c2eba30c30eba27c28af22620c9fc562e2f463906eb98d750e4c67b7514fc393daf93d17717898b55966f232562bc63cada231dae4544bb0d7a15b0b2b242e92cf2fa2c70abacc49b95dadc55d72d)
(k 0x13126ec32671511750b32284618ef624c507a526e4dc85baf629336ac70fe28eeb5987d6780f17a491267515a5f28587691d62446dd7d374987f63c8c35d7a45479f048ae95d663cb44ce2647c9993396af45db6e6216b1f0db8faf43de66d1a794b296a388b3fe62eb1233b0b59d8d19694f98c7e1636c357225ee46356632d3dcbcbae563dceb1523ad234f0d5758755accc455d6bb8bdd44df7230dba45c3ae928710e4cd873db4853d7a2f6631f22aeb96846e92af22e2cd6a899496d93d27b8f2c3477b8eb24e32e858fd3d3361da451dd62d4a7d1dee4cd872332235c6bb3ed251d652574d2b76d91857c7e632dc293d1b65f18e5a5d631dee872267babcac88fd2d2210f174f666c31851b76d8f8f385879da65629f1f98cb6ea97)))))
(b 176
(k 0x5b2f26b04715332292eb35b3ca4b0c5ec8cd885ed3d2932b4936242eea35d91ca8d5aada59e2f4958bada69e28b2bbcbac8597adf828df8a85e8cc5e466eb91a3c7594f24f2bbc8d52d2516922326e516f22f6925b29ea4db45ea5253d0bb4979a4f059e4aca7da493a848f94f95af4d5157b2955949374aef20f62469f2b17b5bb4bae0a4cc5ca84d5296596ae89a66eb98868c7c6bded6d172a135453ea65a4ccf6e5664eb6eb91a0c6f92b428ad37d4221c58d3cbe98982cad0b7592b21641656eb15ad129ee76a8d71aa3fa3d7ab31554b9950df8d30b65b48990432463f4f2ab2bbc854cb2eb23e5f4bbb54bad4dd74f17adf25647e9e4edbe5d49de554dd4c8c52dbe594f395e249d8b58f83fbaca7ad65779829053126a66e4de976512f338a8b31bcbac14999b53fa0c578970fe835995516b6599e2662c7)
(b 188
(k 0x1051d62f437baf1e912d459b54aac5482b94598d50d7a3bad86246d2415ca3f22a1a2c39390b09146d1cb5758735e88f6a8972d230ef7afaf461c9cd51861aec36e8c322f7d35566eb1ff042f8e52e355478e52f472c9c829b11dbad4e44c29ee2b0b0c5c8df61da5ba5b1061ab1718771455665546fb0dbb89)
(k 0x454758f741d8410f0595df4379614193fbc91592898e2667552e223d33b0b0caf05fc4897b8847e24d0dc5256188f0eb47e8447848823ad4df95c69cc56933ba87f47b0ec21865f1ee911877d2eb47354b582da449dee579051ab651277bf54be342970fe4b6545f60b254786196c57ca46188fd3e6e58667951ee4fc2d6372b75a6f6516d619491336975c971a37c8b895d869e79a4a99baca59338bbdd13bab746195f72899c5d2b15e15e4729f0a45eeb4f7b90b8999513bba91f61b48c6d84afa9e6e21c5e4bec3186a12da4dc99d3d2b638875ebdc23896438c7618c8d7c4ad337d2fbace5b293711f9ba4489cfc20dd620c5ea3ca72d97908e25ca3de4be53cffbd05bbca9c2f5ee8f638c72f28f57dec133376f863c5e6631e9f5f08f9bdb6ab23))))⟩⟩,
⟨(b 166
(b 179
(k 0x5295359dc4636a3112be56c80d2ee32d1865c50632d660db471a34321854cacbbacc5dd67c3378bbcac5bacd63651993f9ca28c606ee4a71a25ee27165d74598fdc485ad5d9651caed7e022dc5ba24aec6cb5b0d544acd64acd5d55060d1b8ad52e57854cacaa91e55516a517541a5d861a2b52eaaa9c566555975926230eea546c216e56517312ea55a0c9b95998ace022a4aeb7c1a6ff779f8add4412f51689b448aa4815888b1512eb615ba0caeb0ccfbf47e9518094bbaaceab2133aba8b33035faaaba3662e4aaa577b068c92e8c96899f8e30c64ac4588b970a642858659b46b25dcaecc428f02c31425749a57de660e96d196836aa4b08a56f8b336b468621cb085f5d702aea0c4c844935a34b2e56b4f)
(b 187
(k 0xb315b773162a7362ceab4b0b3728c3cf8e5296d1bb96123e9118665d2d532b16a2ce9737151b8955448bb23255696a559833302a36594d47c5fd77bad2cc897348ac25fe975195852aec5da8c52d4452852e9b71baacc2e34b54b0e5a19352dc42b6e251ef7cf5849fd2e6f0315159951888fd19652d666e65751a69033f4658bb59d46ca40c35eca2a6e2bb0d7b2d7e5a4bc6bdc4e50d75db2ebb3118b257755a8fd232b3a68b7256b1798b50a58191fbda1426a6452cfc2b8b50554295e9670c2ad2d4b2b54897a9452987256a5dc9945d54b7712b3cd8497975aa8fd3077595d2da34f)
(b 175
(k 0x26440ac41c52261aa41d6ea2ef5529f6119741d6726586e629f751c2c30a7dd60755306535fb31a59592970353c5b65e40d4fba9550a731b0e0cba94d8ddcea230c88d66324c453de75596a94ea88328f825dc506eb0314a504af4faa94b29f932e4a7c7ca0a8c54dcd8629b598892125efd09abb1fb4d98ad44885fea23f6af31d99a323f612aa4297f5ad2e064b69e2632d16b572634bbbd4cb799f368b9d1e062969e5bcb9973d9a049baa44dea3030a1649755283baed7527d3f1a4c4bad3d1f31a4c494a0d6e20d2e35d47512a319b097514fc0d5cc094d38cb6ee4c44cd5cabe5c4c937ac859ecaa4ac839cb8a6d657540ddc5292dc49512ab81b092f0ef83bad3e96d1)
(b 167
(k 0x51c2ce830305ad2dae555674f2ba2e56a1cb5318635c6bd2d66d1accbca394b1875b16755ac9c154459c54ccb0e9f2d28e21459b46b2162b3059e35cad1a7cdc4093718b56d2c52f1e2055b735a95d085a5acdbe2beb35c4aeb9408b5d956e6af88116b4fa5b5da23f452ee2b315d4cb2c2c6bae52a213f46a594f48b5ea731)
(b 195
(k 0x2b45d642912bb611334b29e4a67e564a5b465a57448d5c6b8d7aed86631b1065bc688de5de034b98c2ca795a5645693cace7c8ce2c68b354fb0868c8456959528d75a8b38b2622eb2168b36972f0cd809576f8b2c850b20701f191932ce5486c226459b4496859a16b2cd1864054a4056b0328e535665864265b7e9737)
(k 0x14f206c3206c926e5fe5ecd2e62b48da7f8326e56496d3f82856192f20737708c1cbeaa4b44fe061c497a155240e0e62a526e4b4b9cbca7cdd864a490cfcd1cbeaa584bb8adc5a9f2f0add1c2c296064fc85c1cde62b51c24c76e25c4bc855a14ac3429294849bc0e7edf2aa55e4229f29969b1167010696bad4a7cb616554b9e14aadbcaaad4578d76197316b8b59d645a8b340929bb9550c3cba159a46c34ad717211ae5565a56cb0827362856b4f9796d2b2a526220eb2e52b3472ba406b2202a90bf4f5a85796c866ed1))))))
(b 175
(b 124
(k 0x2c4f71c56f266b92961874ba288b2836d535fb1f1724c42a4e3737b8a2e254d7e8aca466e2e45cb7683112c215ac3a28bb16e2ed534b15eb9a8c846e975558b910ea96196f29298d2d770d)
(b 96
(k 0x2ec5dcc4a09b1a8cb494c2c3768a516625557b96c6c7ea925d468bf447dfa2eb4768d46da2ccddaa9551ae2e71fa5d442eea2fd98c842b8a5aecc632c3daed66484565622be25fa215bb1916e2d6ea5645cd4448aa25f66389358f70a92873ba8bf5761633dd45962e481ee423f32915ddbb11)
(k 0x40c86a2232f1b2f30d51ad41ec94b44fe2c5bab30a5989318f87b2aa57041a478a7f908b1e26321ae22b70ae585a223f8523eb79885be462259cd1524b18cb8c97586d54b18b57b93b9bc472e1fc39aec2b92d5d8b3222bb16e44819218f8f316efd888a3868cb276b1aee327b16628e22ddbc87113154a145c86db0d0b530aac8498bf63e20c4dd76fd0f6b98887725f31177810eefd17559ae61a52c9bc7c5dae459b2e32b50b726ebb888b38b398d2c5abf61a58445ae4cb8ca94ba8c9b08fe65c1c61837b0ca7d2c7ed34862dcae296b53fb46daa1266524a29de5210afd1765ccbbd2eeb290a5c0eea54d772d8f8db0caf716e64576fd14a28a434b996544fd5b94528a64662fd5d9dc7e8fd5b97561a16222dc38b0c6eacc5a93f4b42ec96fd529b65dc5dc7ccba5a863343)))
(b 157
(k 0x47c88dac9d9970aca458d4a4b4b1c7da2524a3ca60f5f2924df5a4865e32f218f89bad46d9375ad4ca9b4459c1e536d2824c65a14137c7e224dc9d8b398b5e422db515044cb746896d83ace52af29634456d4ca5dbd6657dae20e5a4ed47131aeb2cd70b7d4ebeb3948b55e496d9c9bb44b1aa62bca8adcd89b5b8ace973190c044ba22263118f9370879740642e1)
(b 160
(k 0x972e2bb2a6852662ee5ee11462e4d64c5766eabc8f963978979990a3f45073a6b2ecdd578971aebb286850bb2c52ee125e908bb8c91fa0abcc77316e65c5d8dfafceca0c7c5dccd424bc52cec90ccd1f7094114add5789114a73cf635d22b50f6bba1a649f9219b8a50a5948a8dd642a19d96316ee7cde86db0f61ed326054a2d44c438d456a8b0c6970b6b7143aea8d424642e4f67337481a8caecc55ecb)
(b 162
(k 0x8fb44a795dc295d65cccb1871c1885a08776588529f2d59d0c4c981296294e26b5b9992667116acb5188b14b52914484a5b2ca6715588fd5432ee22b054dc6961dd22b70b927d647f59c044b94b29661557832289fa955538899e0682e1)
(k 0xb317653d662ab5f65a846593b29b3359c04aa8afa896d3dc4cc5bc1ec355708cb132d71cb73a1c6c659077ea5e58542a884bd855170853d6b890b348972322abae86b0a91dec453eaab3a5cdc2af7615683ce8a8adec33b15e25b5110d6e1c4aa9e6532b26b558ab41855d54acb2d673380c844b98fa894b808ad1637b8972aa7bafdfc57cdc64854d737faf8a1a0a6f612061ca53172d757903708d780dccea50caab8410b217ed446bc04aa8bb5498f5096b0329b412a62e6022bc50aecacc047eb3a78afd3c5aa5c7086b53d5e80c84808a7ad55ed72a23f47055f893597617c2fd2c99ae45ab5e02b34c8a129a0bdfae51c32108bae95544c04a18b980acd5628c51abc50d0c575ee2d6aa2ccee1477950d4414353598b95b85d16b535184316a35c5f572970326e2d6962d572b34cc05971f)))))),
⟨(b 122
(b 106
(k 0x9707d52b84a994b5a8b5a189752a844b9434489f256a9152af2c84492512b1d8bdbdc64ae43abc225524ad4ae125cfa1bca51538596395895d8e3e9750a14466561432b54843525b6a852e27675257330fa9724aa522292a85c27b25628a2f642af338af438a1cad2e2f499a0e52d4aaf179588a514ad75ed0e4a2249ba844490d41e56b120e888bd95a95c28f)
(b 101
(k 0x12b24b012ec8887b8cabe4ac3f64a0eb2b1257edb6327b0a64949588bb6c64f61fce2a5508a50b49ee432580a7c22c80a7e3227c45a86560ce938891f2849989980a2e4acb1296591f839258d92b2566bd162241c9599e420953edb47cc0632af24a46d1228d4a32492aec9babe421ec838a2d861a9f20eaf1a592a8e56e1)
(k 0x1520676b8a5a5c95b6990ca147b6c95321219991952a64a9a166ecd0a7d2e4a5552e41c85ca492c6c42c654a1132512a9965933006a55f34b06692af9a5a1492a3e4228c81d2ca50b29914aa195b244187b0f6435092b243514b89713224e56895790124a35cee2323750b6c3b8a192bdc12a406972526f194cabd96b526641c8fbe52e44571529250caaf25e4225c5091e2852f5110625dfa83b844669e20e8f32aeeaf95ac4aa91b2872514395a1c478a514a8f95850a1d96c95187ea3c74a1623e428d87d8ca94ba91f9287d8c885d2c42cadb6d71434a992cb57af44b92b588d75287b14a15eca294b49ee4a1cc928a507bf6329f2a245686b4a5d4224afd1b65154a875e88fbf417e560eaa14ba64888d71af4392a3d5e25725121888a59589557cdc95bddc2bb)))
(b 119
(b 152
(k 0x2aabd1ee4757a3e5728710e19c878e8779891d17ae923f3192a32af1ee4c5438eb2c9890b4ed4a5c868aa71b2625cc7d438e9252631f12b3b7b8a9c6db6b7)
(b 158
(k 0x1210faa290b512965ec7ed1656bd)
(b 164
(k 0x32c8523e24c5a92d5dbf447b0e5630e4aaf222928af2c67d28ab18c352a3e56bd12b2c8fd1775724a4955e344db5dd14ee2bc57b4495b6ce5358db15a2465696842cadb6bd10a36d7a49429cad4ac347d0c4b857d5cee32cd6554245cac3478abcb410b7ba58b9a9cbca18fa346ae10b4347cae9e08f96c7e071d)
(k 0x2f452a3abb14d5e8bd08f578ea5ca8adcafaa224a46e56a547d7a3e49dc947cc568614fa5d54c30c3abd4cb4d0e3a8f22223c4ae3e4ae22445a277a188728a97499314bc92cec8ad0c50ca1a3ca2d46232b28612ab7c68a1c96d31f5e9454c41ae631f2ae4785ecbcbacad2e4bcbb8a55ea832ba2c449793b0bf4120f8d13b98d5c9594785a0f45b6815ad1a5c2c9fc1ebe5144eed31f41e872557850ed34f1431775792a1c5d8a514b2b177533e8d69716a2bd2a2bd523dc97da4b232b7b262470b13469f752578d35adc5d955958b9a992ba1a3e3afd))))
(b 113
(k 0x494648c93d97b253332854ab7099cc57a2dcd10a1688a142b0caacc63a9716e4866e47d21858b7133b8d563a2bc83a942952f4792a3c4794188865b564a30cb6af45e95f519b92f15f1f2b232e3e9bd4e3b1913e30e424852d30d2e17311729970d0a646d4a2ac55a94b994a4348ac86664c6a6b923214e42af9b8af08fa29155ba9498c865a4dc9bb2c5b85b332715293165ccc98c7e3a196b92bdcb0110a1aca7a856e46442c955e0bf2508592abc968732848e35a51214d6b790870abdca4845ec7c51d0a15e85b9a545e8b717b1f42d8c215558f951122af88a1642ca6cbcb0cde3b5315e92c1d2e44519233472322463b3722a8e8e90af50c766e474a3c96174b24b0715e24b5550ced4afd)
(b 101
(b 152
(k 0x2f48e925a7a54c5925a7ad4a79298ed4ca39210a2adc1827d5383528955a91d03b1923a2de4295a9cdc708d938ee1a79472aa16e9e8916ecb988958d8988e18ed1e2a332474d7610a95b8bf311c238663511552a37d5b838ade628390a1b3325a5864220c8aba66e5542be4a20d6f2198cec486c2a394f7c92d2b3338e983196b515a5ceb3339b8b71075512526677aab2e631f)
(b 158
(k 0xa12aa33a7ca2b84708e19b8e19d8bd35e77176e199c44a29554389f1465543dbf53e771468711e2c6556769f3b90e93a89335e8c308fa299c53dca776a8a0b54505ab6b13d3b897a7e8a5451f610be17c548bc7f61dd452aedc32b)
(k 0x262d54846ac6c153076ac9461890ccd6f1d1538fa6e54c4cd7b1b1ab079584ce8ed520f2b928c31874f16f218ea3c5b95514a11ed590cfc90ccd2b929552ab2d0ce395c254c4aec3330fea15bcc4aa955448ada393395c963e51470cec6a9c3338a8e124a8f1bea12434554c708951b6e6385324867a7497b3328e17ab7908b772c7c5baa22c745579630eaaf708b75ecae224dca994fbf9315288708947a5ab790ccc98c7c0daa15445bcb54a29eb729f5599cae3afd1964ecb0d8c51d3e65db5425e896c7c2646fd2d43377c93726f5306bb6955a8cee222345da94cb2bc65af44fe0ed592841c1d8d0d54f95f453022ec93a88a8a7c52add0654c4eccab57ea8454dfa32c549eea26a89f4985aced5e6b13ea986aadd4a2ab5183a3e564bcaad2c65c7c5acae3b19)))
(b 95
(k 0x25447af4a38bb8c94314297142b70a141aee5aa506ba891d80abce506cc95424742968ea18c93714a2963a4fd5f2d4798986b0c4dd424ad5e0e73129435835aa64247e06d55b892d1492cec438a15b898c4499c94f64448ecc446607434bd1c8c919a29312322a68b51498a527697508a54c63a54488d14a2cc55f2b09e1cd1e4dc2fa4d2e24ad543892cfc8ecb55f215d857c446fc943864a2631f8e9252bf0b133bfc746dd0e8e891c21b6a110e515c24955e5344843a8492abc52eeee12f95924b034ed1f2b10e496be24a5f2dc99a3e3a5d4b6c955f2105f70881578852868b27eaf47a95864c497d2c286233b0db47a8b4323e68e5f33286566665143bd0cacccd2f2b25647d2a1edbe25c4bac667210498a12bd552e2993b09750d5460d432b2ab333b92b12e1cd235526e8547a957afd)
(k 0x8ec542957ac31f2958bd928bd8595190885186d11222957b2b8ea0c55892cad5e21ca2cac3aa5c95a95860ae6d12b2392514b2b478a54ca5d7a1dc51cca52a5d761d4a1af46cb44a18bda8a962f666a55bbf44b8fd578a9256d111ea561895ac5764745d91d61cad922dca192b37a5c9ba957a65c64989199b9319d9370ab2ed922ab8961db452af6570d156658cb5e86fa956f01)))))),
(b 111
(b 152
(k 0x34d3d27a5c67f2522252cb8cfe4a28e7a2a35528b0d0b199cf432d26c08d7b893d59c946b8cb0e289469625297d1970327b594ccc6e6a713d538c0ccd562bdae4f438ccc38abd4a4cc9b90b9989359266e5608c109f9b98442c7c42c2d66cd1325295f13248e8485d65ae46dca34c60967710d3e7826c9419b4d4659c4cc7d22d721ae5d88b30a759dc45664ad73972e5ac81ac4a516216248f432551b5c9188d9c572e5338b10b192a62b92ccb295191b4d973b)
(b 116
(k 0x284a7166f71633b0a14c84bc8c9190f4588951ae44bacd4e5e438657411073114ab30d21361e3032b70a8d7628ca2d64a7c8c8ed053b1232da9c20f42993dd63251422cc21566692a6752654e28444b85762cc7ba1435d8e99276a0c1d631f1662cece21e486a2bb3d8c17093e2477d155630b)
(b 98
(k 0x21c38a9c5199628c91a354e14f453091d0a316c7a2fb4f3494aa74492328bb107783df4a732d63251f61632563858a0e4643e8af914e29e4ab49652ea29eab21a894d2c7259191d2bf63a2c7c53897ba8a7b28c329b0d28323928448afd8a3e8b0b)
(k 0x6ab0c4954632e7647e0eb910e0b151a772547b5c4788f284c7aacaf6ab3423e560cbb59ab255c8af12eb1276cb6b8bb1ca49656d566c34658a1cf836bacd599851ae48f89fc6a3c67d76a11ca535aa2663e858b16594733a88d50ceeb2d66a887be4beb578a3555f2b0586cab96ac84468d566b948590b6aa948f9594c857c950b51b5e8a2c7593948f91b52b546692b92a3e6aae4518c38794d93b5ccb91a9c6b8751f7215c8d7558c118224a7561a261627c7bae451b0c60851d5512af7c9211c27713248e0e11e371ae7761c94929039099d62594468a12fb0daa0ea23ec6af05b6199c578afcb88d33cac33c84ac91f47b5d4ec7))))
(b 119
(b 113
(k 0xaf4045489557b1c23d4a2455e2e480afc5fabccf4514d638931feb34068a771013a8529d47fa64528b3578de8e2bc59c9c6788d59c0455899a3b1cfe31df64ec612bf1f18e56532ff48c944989385857e4b237fa5c5987541ebe2fc85aa40da464e24f251ecac941afa655e54c59a651b80844ceaaf29e2652b3aa458ea7)
(b 106
(k 0x1d4aca5c912e4448916397d7595987a643acaa9da1e0dca7c3d32b12821d44cac543a2925ae891639551235d2fb2591be4539432865ce4e755889114f9731e50459a45275f4cc7c519412462458e75588d36095d43c1364ac74cbfc3e99b282558387d7187d0fa756087509a9312557b1c12bac9d865a5c3d32484a2c8c4bc347d923ac8afd15132512744b4d4b0b)
(b 155
(k 0x1a73114b230afbe8a5a195f18e276755cd654e14fa295993c6ca0cfc12d0c5be873b58c94639432e891afd4a2bca39a53250d8266c9ed1c92ced630b1b61a55216649646935c9432a33b1f7411238ed1d631f)
(b 183
(k 0x1252cc47c932170f4c8554874cc042364ab314a47d32a7578a5c3c34d662ce4b0158b2c488fa54848c6a8b1018d9eca18f948b8d6224426a5c3aabc929457fa170f1c51f291928d398c047cbad32bf2aa32e4a55475317238091b24b4d1322ce37015895d14f231a634e470128a3434545c968629d41262e92b257d329fc942461e36d46d37f99710145884711660eaa380a663eb90a229cd234c8d8cb1965f1d522a71553390192a2d622bc22eb22cd5e51c942355e8721a09a652467548a9c146b38f89158b4d32c72023e726404c7892c054675146d37f87b858504ebb134d62c1)
(k 0x262bf26232da624d671d1255990b69c3c36bac678cf5f8cf5987b9ec043f8a31b90e252b169b1c80886abd66202a3588a51fe54cea4910f3acac3a8652be75518ff48a65722945661e80a657e5fc8588b06ac45188d1d52299638b10d23ad22405160fc40716991a6496027551ae4aea02bf1522c51626423d22b151b1ecaa7)))))
(b 131
(k 0x10b04fa664abb20ea50ea46848a9c839439daec5da86265f285b0d4ae32ba11a93a288f529664ec95945539478690759c95760345fc94a288b4685994745b2a9c918a353b0df2297250894690fb2a9c4c9662d689aa923a3cee02b90aa1479b0a192d1d0a30c2ce4a41c80d2e8e5507561a14554367434792dad1a216c312729e4b4714f212b77b0bf928c34494759dacfa10b2525c61a961e1f450e4aa504d31e4b5539622d4a2fc2ecf6e33ed1c6394792c8676b12025882468ab9145b0aed1a4ac33a349585146aecbf112c7b288311b0d12b53ae49182fd34a995a26c76c8a11430f0ba850a19590f9194ea51062573d24b6186925639452562d53a3586d5)
(b 91
(k 0x5994769cc48e95d2cad3988d391b2c428b1468e1166b128a2c5a659d0cda22429cdaacd0c2ce3ab1a58e19598b256e12062ceab439dc94505624cc91d0cda1b53d496964ce762a36795c2c9293223480ceca8cad4e1d43ac964625cad92795c9495a9c3893b3ec059a4946d2b236d2c6364a4a6d23868a5160219a9191cec4964e27ca7b8448c9e8a476472b5f96519aa7256122cda09d229d77452561f68a1f64e4ec66d16972559895c9ca728e2147f1969110b4795b34c38a3928713b92b70ceda6ff17e5c8b11624cafc58acc4595927ed37fa86b99d8356462ee8ab92161d5fed36188dafca19451070148d165dae43f901203733db554f0f)
(k 0x36c5067649646b113e494bac1143a5891b29439d93b549593dd826aafc25d9e32d22265762ed5243ca2ced82b311fb5925246c72466046eb36c87d1331f7b9252cfaf06763923a2d041bacca289f0fb67b5a1e76b913e4c4496476b52cfa504b5945c7941a79a4998f8bf24b231253f8559a522c740676cd19632cb9b0da61554134c4ca458e494bb20228e8ae92b25bcfe518e91d87d938e2d303228e4a4053e52cc369b1d8236495b0daa276ab0ce47ca1cecee2ad072510e1c457a2c999293bb2c04748bb4385dd164ab328248cee3650e2ac51e768b92b1c5d8b3a083ad94b8cf5d244eba1665ce4b71177312ce2ee4e2bebf412e64ac95ca6a247ebe5ce4e4ee86e9a291f071b9c960222c19d172524646a70de27d1624b277b842aa4a1a2d4e0fe8b61b4d728d)))))⟩⟩⟩,
⟨⟨(b 166
(b 164
(k 0x68cb997368d653f2db371a29bd4caa8b6b468e51c81b7c3468f4f9494717654eeb4f96868dcc346f74f9797b5b66f1f296286f62a72d8f868d1cbadec94e8c9bd4d3f5060630c5ea972facd0c52cb2a968629a65688a51b149b0c61d0c5789715ea9a5b46b32b)
(b 152
(k 0x2861fe4333181998af65cc423d62122cba183455ea1cb4a18c0d0eb333aa9dc969592b355998afa59711a34f34759a1c94566864dc4de42d10a565d0eca484a1c0d1f1711a381accceaa8726ebb9551539bcc49bb469653c39953aacc63e5542a785b895baacc666146cb3dc98a4686b7)
(b 194
(k 0x62cc8cc498db4578a5122990fe9365d54a192bb69339e813dd468a87031636d25a4b67b31c292f0515e9ca93aaa5c3460619440d2c5dd0ca5a36ca2679d132cbaaa1ca192b689a525f753f8d137d31a685d5a34f8a94f0fe244ef3150d96b7)
(k 0x4dc9bd0caa95598cacba92fa696d9e9692cb219294f50cb48cdac943a7cbeaa2dc4bd56634b16a30c606ef55959599b8af95fa7d0cb6d1e4a534a6d56631f2564f56e50e4a4ac97d0eab3f159b29431ee51d6321928ace9450d59c49fd25aaccc4894319359478d15782ab4f68abcaca3c8e50ca7c944551e50e9a68d54ee3234d2577522a606eb550bdd357a1af4f6885ab0ca7b46965d55599981a1e1c0b53fdd5865366240d2b24b33aaa86711032634bb8931a694d296d1ba852da27faad4d2e5c4a1c0c536866069e6745c6eed1acc949992b29f4b6885f24b03a1d94a7ab253cfe47e2a3f69b554394324aad2561faa5a1dd450e4a346b6186a9256d1bad3c6c4fe5562b2115b8a94dd8cc56f2d))))
(b 172
(b 152
(k 0x181242af29659c55833dc50e719da6755099d56425f498d5592243310374ad655f3728a2b237a58aba54acd2cac971aa8b957cce4221498f3499899b8933d1a37558fbdca58b2a1cd1d6451ef268dc63e296372d)
(b 187
(k 0xdd2be57da28c8bb838c0dc4d7207190da2dd530752cb48a94f141a7d8c96d1cc629f554dcdd34319107afcb50e50423e3f4b95858e8b1f12f195eb0c658d10a33389579af68a1dc8dda49591b5ed1438cb63e4b42f6e3458abdc1a6069f9ae16b67344bdb1967a394d0bb52e065628ed127674d7a2f7961eda3711a29d896e168fa32832b8f850a1c6aadc35aec516e2b1af4d18a8a114aaf9945785554b9e7b15a254d21a552504a952ddcb1d2e0efd)
(b 117
(k 0x1b1256c914b410fe42d3e29485478b5152d10c2854388f0868712a4786119d0e21d5f4b6484736461a3c5ca1c43abe8345171af897c54c190bb9d1e962948591952e0c5794b5290bd2b465651cc4c54afc7e664ccaf9779fdc45068b2b52e0f2d2325144289568d8e1668cb3ddcb3d8c59e7f4b262b1cbe0e21caac1cc4c2e662ab311223450e58d1f41133a7d1e3efd)
(k 0xdf2762c745ccd2ca5c2caa9699b8fd30e9652cfd95c64aa9415c92b7b86361868b7cab94b43ad5fb1f097a08a97ec1c0de9617ca0e34b49d5a0bf452d6a505a3458f868b0e3632430bf60e4ecd0d2c94cdc9dbf632af2c630e964dc969477ed9e661c464b463e52c6364227e8a62696fd32f2d838ad14b3b484568cd428bbbf496d2da31f27e3d921a5c1d5f5f10e2bc57d2dfa37c7e8b5a5c5461931a0941d894b5ac7cc1c6e8a14b658a595b24fd8c86c847478854bb0d190832190b29b1f3fbf4a395521775a5821a965628f1f99cb71264c96cecc0ccc514cbcb76e1fc7ca64adc285d2c6fdc7c7ebebd))))
(b 164
(k 0x17917743176bd28696a94aa8bb545425e95180ae429b4b68b945a93b6485acbdca354e1d465a564aa8d597b948f8bd9dcb6862bca893b3d9534890127751b9a1ca2a76990aaabef663ea34f9bbe4a28815d425edadd1aaf9ac943949512f4a8889acd3c658971b99117b8913f5190989197753034d5294d47d55925b5431a35134221c6aabcc89874306f6dac852b46a34b1a16aaa2159e1986ea6069a484e0dd4e91aa50eb3a11a35149d55ca5340d593292aa323292ab7bbcabc618a5aaaf4478af5d94f4ec49d8d4b519b8c8d3c50e9a9de0414b916ad6452959a69215dd465a6045dde4a38afc4db4a197b08e11d3e43db425f0b894996d06f57a4eeb5917a366eb551764394fa19792dabb5ed35fb2b)
(b 157
(k 0xaf15f3729623f4bc28af988c4c85379eb0c95bf48a872a7e5a4c4c9252af22afda29dc8a9019086aa05514065a4848fde45aa7c404ce3265a4dc90d2d5e7eb446a915c2af2c3a2a1c2bd9a6be8a4aece1425b512c9688fd2a32d0af8fd166247cbdabc49af58697085396a217190e15319693729602b7)
(b 175
(k 0x5d457aaa35697452aa555fb312a65e41fdd45e959ba943a6d54ee2ec998bd5dad50e54c5e9316a8cd6f2d0aac7dfa262d5968d50876ac7e8a193552aa872eab7a8c844c56e3e452b2eaa4f5ba1dc5c8b9499bb5528650e9e50d7b4ba294d189aaaf6af2aa53d0e2956ed52d6296f22969abd96c6c6594b2aefd3b8a5e252e774aa8cb43b2443ae6a23ccbab0c4bbf4c4ae447a957a3129f1975512d4f9ddab0d)
(k 0x554a2c04809532ab3d968bd1bac328b4f0a94397b2a6b91bb438b95be042fd469e53e6f2d8f8acc044b8872aab780a8a2de5b4f4f6422ab3729e27ac3a592faa96d1ef439bd14a793da88975e9aa18745a1cb62af917a3dc4c9335c8f709f9be96972117216acb7b8cb64c7e0224ca79fd1b186504e530e3e8da7e8a1331f32c99864b2e362bc68b2432d935116b2d3f63e3262b550bb379558d92d25b152aa72c7d3f453b93d23f5123e2ed5e2b57b2d17a635fa2d65a47c8fbe6a3551437b92d095afb9426576af30e3e4b450da2c38ad152e3247b9cc9eb945f69a0ce3e1fe424f44cdaa4ce877d8acb4b692d3f92d90bf4aa97d969911335cd54becb642193710bd64d552d8fc056f31)))))),
⟨(b 144
(b 98
(k 0xb50f626b6b3fa9b372d61ec7fc488740cb8db531a692d263c58a94d2632d26f039fd2cbf9192634b8194b2433f649510d7759488aae48ad2e6f172a64a45b8b74cde4d255435d043fcd43fcdcf62972915b7ecd4a7cb4a3947429198bcdda2122968919b9fc51cba6915285619512beb90b531971afd2ca6bf6631f2eaaa9312eb55e39472ab31c295510f214c65a53c66404acbcd362a30126ed12033130c54cff555acccaf9752aafd998a515f9495f1ae4d7b186ad25a2b6ff4b818fd28ea9a4444d7c6897f56d2e3e4643f6ff3515956d2e6f43)
(k 0x14310331ad49b92da5a8656666ab0ae4dcc644662c313309e8941915116977e9810875a96e83455365848b6a49ae04708cd3d9335bcc54610c519fc2c9814595398a24a18ace0666a5455875515628cab4b8870f61ee62a30d650662ab5c8830b9a7a8c98931519ed6e146893026059d319232479d45943989fc4187f5c96d27f59568439313fab445aa498a8d122a49fae52e5654b612b31561d1c218777e9378a86b0632dab721d8515989164dc4550eb51375bb253647cb526eb91290ef5dca9615c935c0c5c6042bd5c9a14ab523eb93d9c22d4b2a6d6f3151bd45869610d31266384d761419337e9178a8b0cdc20ec24fe074b2531712e2078eac929969535accd8721))
(b 137
(b 168
(k 0x1290b964cfca78b9838cbd14a3ca6364fc1fa5fcdb466f4b2522d56e4a5564a4ab14794f5c7e2cc5aadc94aaf1225c59a1c64adc929752baaeab33)
(k 0x7f16e4c498c0c7f2d16b014448796d252d992821e53438091f296a19438cd349488961a32d926701bfacc28d7228aa9222a36192d28ad95585ad145c9bc445467b2621feda2a5b249454c7e5a88b0c10e5aab4b864cfc81d0c9f896d16374b1924b68aacccd4a23f3523e50cdfc7e6b4d28ad92070159d549aa0e1bb358f89712ec30c3929ec2acba42925639beba42c497166a66f1f2334320f5ba69370d18fc94346664cd2e2dc45b0d67456c93716e25d8650d47a99688dd0e024dc28461a96074313f52a633388d1c31dfa3f55625c873f8b51764a5667b0b5a7a1c8a86b59aadb22dc928d98aaac94923a2aec3fa8e5a2b2a346e02f523e52c28e4b452871f2523260e4a63e40e866fae8ada8e30e9f1f099d18d18fd0e5b05))
(b 146
(b 168
(k 0x555352ff2929a556a6176db0f68732e4c58eab0915c952c383cfc948e25553515731c7a9a4a5a25b5ff130adacab63fc948c52f2594a6ae4d67e8da990324ab529a92acc4a5664a432176b516ac7c5a1c689255aaac92887ac8ab6381996443ab56ac3a5cdc928b51f89498f5ab0f1218f251ec3f86744989ac9255ab0c92aaeab33)
(b 160
(k 0x25d6d16ba1d1451d7628c35a5eb23fe8b371022ab47c2a861bd6b3313fa1a8f31)
(b 120
(k 0x1662ce9f2928e26607370879b9374b86f5994f5dbd42356a235764dcbb4389d13b13246b31662a6dd99a5d8745)
(k 0xb3167534fc4696b16b575d4dc88d37ec4f62ae7b438636386f0b34696a7b5d913112465669109e41d669d2aaa926e87a9587350898f8ff0f71fa3c945196d2da4f4c57631cac8ec4bd148ca2d0e29456b1dc23634719e294d8cc5c335116a2947b6c9444889cdd1719618ad119087c7bd55a8b08b5a8469ad8e97172464a2912464f67f5688b26e1fd5aff5484f159709fc27cd54a1fd2ec3027db64a15e8a3d662ab30248d163fc8191fb6d1e4a53c46db4b69de6a2647fd0e8a50e62bb37d748c88c9253dace061772526a16b19599ec5daaeda5a68a9891926a5c64ab31665c5459294514389c64aab3e6a87172e13f94f2aa4977a2ab3511f8cef69eb30b39b9479298b157559adb4918cf19eb39ad643868ea1d146352e0bd5670cc4df4d))))
(k 0x115116ab115568675ab1c639455d8a51c25703bac897989ed464dc9bd64385464157745439fca98c79b85dd14878839ba36f226c4dc5492a8ca98b914b5af6e8a7faa8599ac5994ba2aec5450e2ce2a4f151439fda257d3317345a184f09e6b06f55c547f98cb44ce46266e1988e1262b721ea646c5bc5c5bccd925745bb745bab2a325ac7152a5933639251332d5cacc4b8c74d8b75189759cc63e1467b18e5956651d3e53011722d5668284caec94accf65645c98c8ad1435acd562e45b60a31b1c9b92da7937b6a8abb43b645a87f5b97519297192630b535a0c2b8c79bc55564dd7116b510c79bc55764dc5aaddba31c55ca45bb249a88da9883b468a20e6e94a1d6721)))),
(b 119
(k 0x11134c87d3c5aba42156b0d11e86c6ca38c310275d393b2d5d62fe30eaf59878910feb9172b5a1c947d866abc7a29c5fb3453b2466ad6222d56316a812bcacc3c9d8d3a4983a58a3a087fa2c9d8625abf1465ab4e870b23a1cca2c455e43443d224b48eb34af6712649d9a5394196c44237457bd0c515321ad4f315f8a9a048dabca7bac51889128812a8812cb0da9c9c51851c944b51e7f29d030f6194f18654cf248c9c4791d729674887157b3592f30b3518a32bc2be9b67468af43eaa4b52315f0d16a2d4eed3988b5544a3cb42451f231164c4a7c756ad3a1b2ca88c3286bf858a787893afcc1c2c619455fc3de62872d14e2457e4ee470f928a8c2df6f9)
(b 111
(k 0x1112172511e48d1640d8653e0e29f551fa8b10386c1ca79811692394b0cf75089129e1d15a306ada89b46a842d45430308e2b68a1851e919432753bccac8e121b519790d10b2712742a4e164b5f22147b90b271571d206af79842a7c55a0c1e66186a3c1dc459855a468672e6ad42a9daacd2ae29d7f55c5da264a43df220cbb97945494a2bdc9290357b0c2be4acd21e5548e48527c886d3d85b57a9de610c29d9a24e4e8585acc708e15d967554abcc59655c44556a704587c1c60b35e628421c9e16d3)
(b 159
(k 0x40ceb127308bb83acc495323fe0ebf099369071077f89979d645160ee55f893d9485cec798cb24ec33fdf43b8a924e7f1b5e626597590e21f4b2963949b5e61f64ea369b04938fd19e6d17e8135e1d587277f8c31455fe05f241c81945839034cafc48a4e49606c3799271c2a31070872da1c0d76ad29e3ccaf2069728a915f9435da9c4b54e23d862e6a732c5087d23d4ec379b545da86514acb4dfe024928d31a61b27e4724a9f04bfca78419ec5382702d593886dccbec1c658a0885b3a9e8b53d0c9f839bb879b3883dde66ff083cfec62cb8bb389f07b519654fc1e9ef328a1eeca23e924965ad5369231ab2d1fe3569ec320e7d548f91afbb8bba7d0c8692596b54c1899266c32aa58e4b07a7bce06b9)
(b 131
(k 0x2448dbe49db3c7f82457e711a6a3c08d394aec2486d51d2e1457ca65221272524ab3678cf51c69a8d8627671276612764913b14e1d21a4485a8ca3b2e50e7e2fc98a9e526d5dab44a444e62ad538850ee4fe4e8f1424790d42a9d86d514622d2392899999f22644b4da8b186a9798bf086c97034710d3d9fc59a8d761dd2314f92cb5aa0f4869298d9b449a5a554acc45fa8b07923685a288f86b554eb9092acdfe27e1a2149999d4e21ab96191b122931021f4e2a75f94508aa108751acc1ee361f4e2bf1519490b1b4f6a75d8a1e0438a24a5871103073fbfc2684d132a91b5062a60e2864d09a46f166d38aec388319c51a98a9da6b5)
(b 155
(k 0x2bcb915e34e86b515924648eb3433351624c50afc9dc8d6b252ca40ca2e2c9dc9c5a68343276e192850ae65ebb1a69290d5465e48cbf2cc92b4e86cb24224f252b48eb35fa53c5dc7493c249396750e8b255985068e24dd250527848b592d157e554aaab42b347848cdaaccc566872591925246852829099791c9c5a85fd66871d0c3acb85a6ff13b938e909f42b36ce2b586506870b17258d82304aa96653a4c1dc3da9d7285a8886b3466c8d5e2ce4be9eb9167cd8b997a0725a193f2ca9f13e15e5766d9c595a634e8b3117e206b9b28b9a2d0e3af3)
(k 0x49ca797e19a8553a43451aa50c7bc9e6651ca1d664b2325228b27a097328b673564a748cd69c2c595435c8cd276b9a88a72664eea2b915ecd7e9571fb6914e2d68670d157e29c5ad0ce169c442adee4c59a2d44950acd7e8a2ae4989f43ba641b572b510615ece10b454fb35663841b454ae68a93bdc41883a7883a0857d15e69286090b454fb34b48bb1774ba2ad57e3f4c5d245662214c7f4fb343b88db3981889331534b29b45a1943a7ad5a71d))))))⟩⟩,
⟨(b 161
(k 0x4cc4f6963ea844f53a18ea19d8b5d766e2855f26b972d737a58a313e34d9622dd2a10d21976b9ba44a585098ecb9ba771e5d1422bacb2e875102c507d3a8ba9106a0d6d68d2768e28465976960facb142c50c9858ba9118e28ec231c6a9d99d9c349291d335bf891b395d47ebe504506d7355666e8515e214a0e6ca5e3c9c89cd9eaa4668b6b488a70a740abc9a85fa0b1c48b553b2b)
(b 181
(b 175
(k 0x273413224e55e2bd2e114f64f4a2cd478b1c42abd661f463975960f6693aa44519352730f3e87b4294514eaf3aaa42cc6a0c68e64c9c8af63ccca7d2cba18eaf3aa744a66629e46123592aa4a67b6b2db419c8b5d2448d3e322be8abd)
(k 0xa109d0f7a950b2c8cba434af43d98e634b1dfcb1d863227e724d4136db5d2c26297fb1c64244aa465434b1673910d4c5798f5e919152753a4bda395d4e49a947c78773dc644e8a148b1d961ec8319643d5374c6443d23390fe55506c7598c73bb3513d63935aedec8c919ae969a5d4dea5d0a79a8aecc52e22d662cd9632c46acc599947a90b5985565e6caf8b7216451d6a7634889ebd449acc70b2c754e90f21e7d1d5521bc4d9194eb2c3c899a741aa7f1ef50354eacd7a712a65147dd74afc7cb1c652e4640a76e28aaf2a7191fd3ca2c2c465f6bd28a5b632e927248ef6dbcf56634c91a32fb2be3ec9f9ad75ea85))
(b 191
(b 93
(k 0x4529e5d0d2bf97f2e885d4e0e8d15e5092b0e912dfcd21ff35859f4cb92b108fb3a469caefe3d6164acace6c59d7e9e85)
(k 0x12f4521612838a7caa7d13625e8a1a4fa7785393e5b0b29359a1418eb3228b30b3948ef1d91ba39557a2f6490932b0bb9713583a570b04a51d266ff2e69328af29f4525625cd250616ef34c6a90bd283f96c7fd3ef218c9ec2c184c74fb194f0c33d49acd0a1745e8bd4f935598cb1963957d9c51d7a51e6b0b3ea44638bd388393d883106b31662155e3d8eef20f6b316735196c70f232ce2bd384ce1e45ecac129c416a16c64cc7ad144d8e2ef09f3894f48acd260e4fa9d27a3d4c631c27deb35859d26588524c48b1d668d0fa1849a9f457cd208522652485bacc4a45191736cb0916598fa7bfcba2443c97f1eb36650f665a74c9838e91d24d6fe210c647cb5cd6c74f17b988ff9ac2d0aa1))
(b 186
(k 0x3249caa457907afada9591114f5928f6d9c9ec4ada6574aeb4d4e53c53cae728cc14579a62f5de6945edb6728c84f27b5d07548875c7abd8e972460eaafd8c4d5367da9af695bfc538bd127350e6c7788a70a79aa8453b54bd7d8a1354bd17a356a64d69eafa153e28441a4441eda20ebe8506348b1d5eb3)
(k 0xd5167a3d842cec6e914e8389adb6bb4f0be2eb2914335838e2cb2164ad0a19c91acc3a94f42aa5aa29c42d3ca7cae1e5743d9d483c2c269352475f83b2d422440e2350e37f99af434cf4a9c2c27dea245061ed36515235389107e8d13d27a15674f13e4ce36a7cad93552624c6da4cdaa2ee6a41d6629c9591f14f2b42c14af8959c66a29d5eb3a2899853a749ac169e959ec38b2c5e883d3c38cf6be34e6ab39188314253c65e1e6a285aa5ea6cac922247122672b6aa9c3891bb6a6ab39c92317c4e88b1229d5e87550b2cb29790ff2308e939e93526b332ab1b27b252c92541acd8ef1))))),
⟨(b 92
(b 98
(k 0x652c4a18c3145bcdd47bc8c48cb6472ac979290116b0b86964428c923a36282710e2391f30b5a9230e2a117d92d1686830b580945a19418fba45164a859318f92516392d1686bb)
(k 0xb930a83107751775123e46dab232d61c6025163e1c5aa38c8fa646c81c5a9315d94574a2c87131722fd320eab57185a9f43a91b6a9118fae4b5a3ec795820dab4523e2eea2e324ac7909b45cab23e56a19aaf2ff1b12b0cd57dfc5ce9e4b592feb53a8e910a670d2082672826942b348d83bd04d23cb8daa19c59d6a692b2f92b2c385885131ae8d509252cd2b5c08792b2697b8959db8c45ae686a510a3664a2d42156b518f92524ad93e414781a1d043a875a094328275418f95d9d351719255050d0b62156b235fa5c04331299462ab230991aa9529cc49da4cce48c918533acc64a14b311b3238d8711465712628dab312c61a21ab90a645cc5d2cb21618157c946dbe89dc8c04a99928e93aabc4caa4248758da2e8e61c752031b282e9ac94b116b916230e167d518a3085e051f719a446caa3eac56ad7))
(b 98
(k 0x16724e1fcd22d4af01145a79272ab333434b5164af92ea496ca9d93309149bdc929233fb0df2494928959628af7051a1ce2b52a24ee8a255dd0c668715a848b3491969928fb0e291a29fdf225c6bad40ddb216a994ba0c3b85ac968afb1322b83338a44e949863c95964c49894347d15771f2ca2464a3368a4cc6cc944193b3b8af92de42d50e5becebb348c116a6f28ad9a19217c89ec8c15d234524a5168e20cee9361c2ca18d9143a2a028f2fa1fd866c95e4a50c488f741d5448d14ee3642cb8d2eb1)
(b 110
(k 0xef550db212571316a48d22d72ea306ba0cd33d564628e2252c5ab5c2d6d6c19288f16a8790be4619823050e3e49ec4dc30b16a1164716a671315aa1dae22c5956a8760c045a64a40447c9477608c308fc1901aa99c478f9aa9ddaeb109354873519231b2933b88d2630d11a4ce63654393b10f6528628c5aa1ce2285168d1326cac64acb)
(b 104
(k 0x1030716bcec6bad4368a96b94352857a9457cec23d4ac308752ad4eaf928651e162d63e22cb53b8570fb4cbe50e122f92d45a9b4458994896ad792a4c89b54498911233b4791d4cac442a1638ca0b5d625342642c51ec392da5f2971223a5854b9690ae87b29652c64acb)
(k 0x13b2841fc61b554a2c492943aaa9af94ba0c8f897859276a8494ff0b11faab2c8992752b54ee10b61a9492a5d06cd0a57c841a959d6a87765ae4c78a2d0e7628a7f1f29716a57e772541b5c438b53b88f19acb2c64a504a2cdc41cec47897348976194770b341fcd249586d78592516ae312547b35ab0d24a28d2a2950632d3217621c929fd4a835a8b124620e6381133652aa514558b5c1c94e2245f24c4b2c950f3b6b8b10cb389bc604e228d068b196b2a657240c4a89140d563e4859c55ea5095156713ab041fc9dabce2d708f27aafaab2d9b01))))),
(b 111
(k 0x5a46e915b1858b750133d5407a39112c3b4c944c8b383875668b32428961c648392b589aa4a5ba336024544463e4ee2b553b9691624526459b3449c54162b3339ba16267b4b0e4a5049da6e2779f49c7d0119ad58ca3c9e9f21f34b23b0133859be49dc06325044496a11ddc669814c8990ae8961d2e4aaf22a23435e3e9920230e26757c88f0cd59a45aa40457b5c48acd6258459cecf711ab529627a6439c544f84612d22c344adc4f89f037a3582a36e913282c10bec349867304b70d2c3448673046ec84285872b58b845a93d2eb6149586634506c7332ce2a41caeb0c899252831959892b0e671f23e1c66647d67154993b444c3c94267559098192a83751264ce2b5122658587197c96347c8ab047c9639e8b4d2e4aaf1861a4b0c7d3247c44cccea46ad5ba97)
(b 119
(k 0x2ab1f16a2cd1a0ee9958c745885563f3b89abc496162f457a644886723291a0ac51e1fc2ab1f4ba4d6647e26c318624aaf4c8991ba49e4a586328f40562db)
(b 103
(k 0x10b1d4aaa4c88943aab2c349438091f4984bad42ea99a1a359632c4cacd631d12e24f117c8b3589111667365bdc5888acdc6d90866c06260f224ad947ac5661b2b324c3a873469628b65ae4859ba30562db142232a347a264945887f928938ca3d664f459c9450850cf450c9616266a18fa4c1434bbabe52ec3)
(k 0xa11961271f54c743a889955349331f54bdc2354613224d671f23552c32962245b93542db132226762149da2450512899d44cc66998fae4859014688d14359dc499d563e2c65650ca1b2c46c050b2224056e4deab1f8997314b51e3cbf242266562de3e4a490c7d1b131431331f2028d9dcdd5e12b269dc3b91326741889257c9d42cd5e6926e554ee11647526cb8ca4a8d5c94b11247d2f3314b4495d2960eb630eb5526c7d2ea105d8f88946acc9096e4863313618f91a4a19741366e4dc58dde671f1ba5d63e23f513a8a158cadeeb51aa25c11f99aa465e3ea14ba4c2dd42d528e25e825051a15c92acd33a588d95a2689618b314b90be5eed1))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : (((ClosedState 279 (0x60001280020000000000000000000000000000, 0x40000000000000000000000000000000028ca108400404000000000000000000000000) ∧
ClosedState 279 (0x60001288000000000000000000000000000000, 0x40000000000000000000000000000000028ca111510000000000000000000000000000)) ∧
(ClosedState 279 (0x60001280020004000000000000000000000000, 0x40000000000000000000000000000000028ca108400400000000000000000000000000) ∧
(ClosedState 279 (0x60000298000000000000000000000000000000, 0x40000000000000000000000000000000028ca101510000000000000000000000000000) ∧
ClosedState 279 (0x2060010200400000000000000000000000000000, 0x40000000000000000000000000800800028cb100080080000000000000000000000000)))) ∧
((ClosedState 279 (0x60000288010000000000000000000000000000, 0x40000000000000000000000000000000029cb100400000000000000000000000000000) ∧
(ClosedState 279 (0x61000200c00000000000000000000000000000, 0x40000000000000000000000000000808028db188000000000000000000000000000000) ∧
ClosedState 279 (0x80060010200400008000000000000000000000000, 0x40000000000000000000000000000000028cb100080080000000000000000000000000))) ∧
(ClosedState 279 (0x61000208400000000000000000000000000000, 0x40000000000000000000000000000808028db180000000000000000000000000000000) ∧
(ClosedState 279 (0x60010202400000000000000000000000000000, 0x40000000000000000000000020800820028cb100080080000000000000000000000000) ∧
ClosedState 279 (0x861000200400000000000000000000000000000, 0x40000000000000000000000000000800028db180000000000000000000000000000000))))) :=
⟨⟨⟨(b 110
(b 96
(k 0x632ce5715a24456c4dae44dff310de4c6822a2bb122245ae245ff41319591224b51c448b88bd05fe17713289a90df312fbe43aaaa5e4bccec18e83173496d0858190741888757c8ff25c1fdfe4d50a22cca990973a90342a845d8753188998c34c2d069512d418837a86f10a832f92e9198adc5d881875acc8cd26062240c39a544e9642d83b95d3a750aa25751117290ca4b4426f318692f26f51a4662cb)
(b 101
(k 0x44c44e673719656499c34d22474f2473320e24e670d70cac658b721a993484c9968f266977087512b731970746c944aaa64aca0cbdfe50446e26b1a55532a224e82ff283339d9131275328226a9b49cce1b111262451e2571fa7be45b9096592d1ff23296b1896de5ff1314632e5b3337845b2cef196576e63a9417fc4cd28975e97549849a759733aa8ff2824a89d132ad7fc4c32d3b339491f54c9dbfc4a8975e89712e6749cce0331)
(b 95
(k 0x932467084c4bf2b222ff49a449894b7f90b16e4ccacbfd27110eef94dc4c399319e88d0e7315b895bfc9b70bf48689198898d2c83a45ae4c460e969512b49cce2644cacc449589989cc5fef1)
(b 100
(k 0x78c8c7ca6c509cc4b8738d87ea4d7611e47d427329e93489610bb4d91348a4c4dbf4776d11112af15d9171ea956491312b36a26e1283114898c468fd3484bd3c46c55922d7132271b0f3334d8f529e6d3fccb48a2c9280db134c92abb78933142cb3fc95923a99fe54ca7bfc50a026d99c243feaefd1790db41b19017f8959b667134888d1017a93389a44419133a9138ba640d33336a54969131270148a5d9331)
(k 0x26495a4c18d32f911a0df1749a44989137c88f22f1349b2498bf41ce625e489cc4de479134990722f1346bc428e222670d0752fcc52211c4890d34a4c48850a45273178b2c8688f25697256ff0da8898c5092d4cca7a554628662cb0a198a4d22236285233304da44eb2b13648cd20a148a7662cb24a45d7648c98cac58e8f1748bfcd778891256495fee17e8752672b0e62762a456224c526973d592bd)))))
(b 102
(b 96
(k 0x41a8434863262fd3a9673c824cc4859a5069502fa6cc60bf3d0df317e85f0d29541a4482942196754d88bc14fa26d2a122ff20b1712a4ac48c168a41e064962f67348d31a68b8889698ca70bef57c8f51de3fd37410fb0506b92bf53e4ac4bd4c538fd1b85f29f0f48bfc89a542f89121e5f7793953c5e629909b8296d5e83aa0d6e465268f1267d953819050de990be0cdde12a5141adc3fdfa939896d247317cab43f6da27c829257edb68e3f4919bc8bc643bc14a996d8b875102c59dd1c9241c8395482a32919d44ae0a466824964717489f6264b6cad5327291c5c92c1c5eb160629c65b4c4192d7dc8c94913226377f92962bf6627b)
(b 103
(k 0x9922e3ee63390db2b282f512212a91a0c147face27e229689f4b482d153632e1a4cca8c1498a5cafbfd4ef121627e3e0f625d3f251af314a8f51e24fcad8a42c98cbc789454fcadfefd)
(b 159
(k 0x2449a849cac4c862d46578f4d66ec91324c6571322228c8bcc596d31d21472b9e87485f49cf4898c595a7e62fd)
(b 82
(k 0x652224d68e26522752224f888cd51f412624c424cae6a255464cc1f5331722e26662ff4896304b17222ff15a954dc4c1d6262665644cda504998998bc4ca0c166ac926a1bd2236899d461af109f9496e2273513f2b789231ff13257199e91f14794d4c9505f9ebfe62fd)
(k 0x226a723c89a6c4c5fa4ce26951465b536cb06a32ea64360e8d1e241489c5c9e3f469c5c63b68f911e78c168a1471186913226415a7171faff98a644169621b415c9057884914b8ba6462cae2631495c1c37bfdfa9f0f634d5259d363f44d8d4888c98b9c4ad20b07468b389c996571324a89bf53e772ce18ca2a0c41cc5e2217671fe3fea7317e864913226698bd9c78d4c7a8f182c1d1a1946493b62913193331ad9c7a87b789197ed4c92905649257ec1d3e24498a968c90583b4c34cc6f1658ff1172f90c7f98dd388392bc4989039d8cba995f2324c4afc44ca52c2fcd4fa438b93583b4c3690583b24859134a9418389f0fb317fbf532a1)))))
(b 100
(b 178
(k 0x25cc0913d09139e848c4ea2a31ae26713cca4c6b9335c8b92829f172fb5191f27313226a523e4ce26b9749ac1fd4a44c89ce4e6544f9458ff1fe4ccda3a50b131feb95191313389d4445e8e80c8d26a715e15ea515e9f17246d5efb22a4ce362162680a2e9151885113c1abc89ae526f51e229a44dd244ebe70bc68a44c8fbc6a2226af14fa694f7cbc64635437db46a91312709ceadaaf3edea2bc57d3c578a56acac428af236a51f842b545ee363f9588794b42a961643d32a322629499c4daa4ae1ee996a0ca9923848ff4a523859531ae95ae648ec68514295256c58f8becac9692b62ba61e21457947410b6d2d0a6a89f2ff3d87ba626fd1019c90650442d2a43d06918991324d7217c8b1228324d924e44cd722b52a93113c094795a165cc48cad0bb694f87abe83579230f695c7d1343dfaef)
(b 188
(k 0x912b47889f95d3c9e90b57c94246ff1783fd8452a84af41bbc4f8af41955708919e89110c78a0c4a53efd22615e833861678a7bc1259233833d1139ca464e682e13191725646de2e122e4ad0a7f820a2d4a9fb0915a4a6c4d9232ab4115f17155999c32b489558d8af4186acb441abe4a1c4928af779fa5f15e2570b7e9ac7ea0d3ea31fe5b4b6cbc56c8ed644e662ab13a09670d2426da46e7b550af4d93d7eb842c8858985ec3dfa9f95852e83138b8a8a9c6d0fd4fa671310b949418bbfca088d56a36d778a4c528c64b51e28c116696abc43689acae26911063c516a55391f45e0210b4fca5fa44c4de266912b849139e89bc4cd35512d85a349b885066912fa7d36e921e23c91a444ad3e9b898930bf4d649152269b226a396917113959238ba0de2f9)
(b 88
(k 0x44e6acacac7f857d042fc694f08395d05153a4be20c8b9612275139a2a9b226e9478832a216ce6165069b226e953ce49b91f09b89c448dbc48fcde76818f127226e83138bc04295464dd7215f0b40ca0c5e2642e12ef15e24ab94269e2be2ef507d8fbb6c2c3fe174f9490f26b131139cc0c26a6b87d3e561ea2f17e4afd)
(k 0x1112c22bdf3233f488bbc53ba4818ef8b89ebbc4dcb50124a48e2e69b39251fb5122723227014e5c2283174b4819154993951c048abbe2245c9dc94928f18baf2690f14da4a7b22ee11138baa29689b5191377c4702632263f4d624494bf52649448a4dde4545688f74ce494bf44dd5a74cb5364b4a8a5a3f4af77a0ca887505d011f32d399137ea6ca89ea2460229f297ea4c788839686b8093b25a8324dfa214914dba476404a0bf492a828487b7ebbc95a5a3494162cf622f397092d13b9cd04fb88a6c8bba4c76d22a4e52320315aa91108fa7b2428e723d506af9b92b3061514dc46771b19660e168bccce98991710771253011aa2bf4faa8a79e94f80c8de2404928f59195ce18491f2534f1f7372473d29f2b2761ed5e70c95fa8b))))
(b 112
(k 0x2324661e22d22e920a9b1a624535232a1748f6a91132d89b131263552fb4c9895995c253744e1e44c8b845aeb4d42a309d4d87121ee922259d366308f0d4c54627c4aa8c27e7212b4b86a3c8d926f525612b4faca1a9b84845c349321a46c38c8ece4acd29b78af4554a64c498a7ce61a425627314993712305069d7c98a7cbe7322e27c3ab4e0a9b0d6934c87707634d8a2725f2275d298d391bbc4da4cf622c45c6cfb1051bcfb988174fbd43293145cbe4160ed351abc4f87aabe6244469cc41c66689b5452af495abd1653c98c6c4c5ea9f4cc4e9092126b388378a9aacad1f0d498790b68f21a23c9590d8886f98b4daa8b21a972564ad1e44e32937489f20e9121a435c24f89f9b88698e2246e0a8f2664aeb208f49cae1a7121a25ece16d3e46886a3d3388ba536b9)
(b 116
(k 0x3a422e20e631374a8c459054d88b25622d22a77482dc3c87cad46a507b52842a2e56284958495085092522a52a5d20f683414630ca1a5229a97742cad469f0a151851c054a44d05227371d44bcad3ead25625cfd4584ea948393389a0a20c1a65680a2d4a9f266977488f13b114d445c044798c3ba643e8e93b821d561e295aa4ce029f51ae442eda28e2228e0a1bc18e831122e398352da7b4d84d94b31a1498c5d47054c919216afc944296d94cc4398531ec7310a8398885945959f60aef0c61f60a9b0724c4556a23f95885318ad296164ca8d3eaf)
(k 0xc919245de207b62a7dfa8b0a24f9113d83ba744e9ec2464b78a1442a657a3f47885189b155a9b24c528265225f0ca97295261e47512b8392b529c448a6536b924a4ac9bde95d9193180963256a53fdfa2f44f9944b94589a55070714f871cb83b9be4613f2b7e84ccad3680a9572a310553889a952341959227310ea46d321231356848c4d0b4522e2b60a4dc95d644ccc54a3dc8c568ad418a0a9cbe116a75284fc4cf7194988114b2309521626a7519131320eb1fa093e5b489d155b2b35a48c81c4d0b3123e5ae56526324ac95a642c9ec8592a2c8590b899253d8471066f52a8dfa1d49aa4c42a7c3a881a152624d322b456a4c9928c4c5e8b9c4d3251448d3cb68b9a29678cd04c62f52f1332b458854fc14516568bbfc31945478fd569029717a123813f523464c647c31a0b39257194f9ed36af)))))),
(b 110
(b 160
(k 0x2b29726e127558f9a99992998a44262915b851a3c18e6e992664ce6e872c24b662b7282937f88b0ea87449412829925aa0a1c98adcb1a4d2eb915a629370bd9bbbcb1842a466ec52c64594798ccd2e2f49693156ccdfec308f5c88fa669123e26f1f48d8d2e2f4f92664badc4bb0e72c916a0ee49216ad3248fae64a6c2283319eae52660485d04a8a4c2462e4cce76114e29c4bd06c2122a7272739e856cce17315b93312e47ef27325a2f98c1cc962d4b732ea131d04544ee47cea174adc392d5095145a8c3b8972670da0886ca6a2932320b73b949812530d3036399d850e1c49a9334899a20431a458aa713d1129762a8c9da743a85d4b88cd0d330e3634eae4096669b845a4526b508b4396d3b9312528742d261e53d2770b9bab58713)
(b 142
(k 0x5b4aec7c8a8b6ace3e53c59a66333717f4dc91d3e3e2974f8dcb48caba46499ace7a53c8ca5cff09bd563e4de2ab329f2396b0c9a9152328a93e7a2ad3d3793326e0937b54e9f1f1671946e5ac9)
(b 178
(b 106
(k 0x11caadd459a2675487a9c37ca5fa55450d4e5866b1391a721fc459153facc97bacf44b8aaa5cb08ad8589f94c2fcd67a22557133fd748787fc2c3faac2742fab4a2a7898ad2ac6f0dea7448b724647ef22461e7f16e449154282d90b41859559fd226709155ad5662044ee162ab1f27713dd99c8fa273713f81c3d2f2d)
(k 0xa72aa2030b5685c53c249e84f0bf4d4b91314e25d6a34d34de2cc56d74fefd2022cc89884fe2da05e7a58603131b180d04deb905f2f54ec9192324649154e19c6493c0b233aa89e979692d1424cc50c4c8a910f53184625b1322ae44b87e98deac9378992faa125a5a96750859c7c50c4dfa84a4450966b93faac928ff9188506ead2665cd432e74bee9a4a692db98ea43c50d2caa87136cce7a285576713396cdc7f8afd463e2c2ad99c2e2620ca09bd6d09cef6273d282554aa897a0d84a0899d54cf3d89c0489913a3848ace2a19c9a20c41acc9d095598d27fbecb57220c8ba5c7a9bc2ce2655491c4c53ce4be7acf4282b3ce91f21713c786dbe8b39a94b127418ac049c90f13389df52221eb38acb592b7))
(b 172
(k 0x1cc8498c3f8334785f08d0da3d92b310d9b8b316633a18b350437cb49692d59d54d22849490dbc97c19a3c86d745e6e253e872d1ea2c65f59cf4509554492d7a84298cbc9fd676d7e8734549691eb3648ad0c74184a1c1434b3f844c350e0cc47eab6d4890d8488f21221a8faa9157225c2bacd92ab12e166979e88b2bab6bfcaca5c5e5fa3bc8fbf49bc66da03aab08ad54b667464b596accfe2b451bfcb4a5cdec3)
(k 0x9492364acc56c4c468ad424124fe47d6b13226c9aaaac235661a496db626b72aa4cc1fd5a5ef033b20e2b4df599692310ab1a2a4ee5215b3b96accbd8b594a67139eb0c4685d5a891d34b0a161d5364a50f552da22e465a48759cf56e1428f2aab711b3d55846833aaacc4b87159913b095510146ace7ab709ac351eab6491326f192ab5d2662667f25c4597e2628c48ce2b544885126690c92f9c499913919133fa448959cf58717)))))
(b 106
(b 159
(k 0x4b4528acd5622a7099a44e2429393d9097f931898a7386516f6a7a141365a4b666711471b52b34b38fd519551125b244b5adc4b6aaa34b8a728c50e5a7152923246a37f83f67a711472d89ae44f8db1ee725b44fce5193f488cb52e20c96a9cb3cde26c52aa9289acde324dc53929c6d5442c946d8565935542d149bc653e2e49f894c2d0a38bf438a3642ce44fe6f1941e7a1528510e3fab2912aa5b8ab23e917489727aa742cc483891749434dd0b251352b337428a526b3b38c2e5ab3)
(b 103
(k 0x4d09e710f23d90b7f87fc2c9cc449f77ab48c8749ddfa3a491c1536445deb92223f50a444f627c4fa6e0ac528e4448dae54a2152e01d7eab49ec5dfea70fd428873892511f20b2538d143f64a1ee6f1911ba59157e93b247438ccf4fe1643f93c48ba43f8431fd228514e4954323f0b3f9c65a097a5a142b63ea58ad8ca44b908650c8accc7ec7c99c5cfe27b31539c5f61944650ae92e48f91942a448c919c387f0ce19cfe42d265b0feb5a288bdfc53c7d197d9c53eb3)
(b 187
(k 0x1c48f838aa62e9b06923e855487f24ca591b288773191374a943f923063bccd4d2b522e4d41228aa4e2b32464f62647c98c4c52cdcdb779370be510e287599231ec488db969239eaccff44c9ec1489c44ee4f444e7a44db6ef15d89bf526ad0be2cd0e1fc3fd742966291cf494c452641411ccc5691196c4c8dacd233bae48988d598b3223372da88c4c89cb4ee123372727b028a468213e919bacc9ec1488853c4453cb74212283222a7ba8889e44d9a6be1d33d7ec4d0ac5)
(b 180
(k 0x14a850a69f1c49e9132630b2f883bfca29139897d0aad26e44cd2c50d2b922685a4a44e7a4dc56c4c42e26fd48d2d66844dd3195c93d13f19629dc7f93d899139b8a51fef9227172473d12352a270b10b4fc159a20b455c89ec4c89c158a9b1462258a226875c87f4d85f09ead26d0a15b134143fc5d114988bdb49cc44eeef03f6273d98913a282269f9bba491cf42b3b389c44ee1deff294a59378f89d2d6c58bc4d0aa728a7e92583889c5c3dcde3217f42d2c8bc1c5d6971326241e4afd0853b9071dc53a14be262fd3fc8c21e2e2271710b373fc667a214898855590731b0b94bf41a49bc4dd25592985d14b68db0fae9296858b885a788510b6d9bc653e4cd45494438aabf4d258d0b1f10a0d24f50b7f77c5d232f221e6e3e4a58659bdfd0b197d842c7c8f94f8cbe44ece23b95942c2e5ab3)
(k 0x51c3f6664fdde516da4feba4f6531315d858a715b5d98c7c4e9456693321652e7b4559c5c9496198c44568cd262ad2e4a714e3face7a2cdf723)))))
(b 113
(b 102
(k 0x27c598a1166374f88f499054c84cc7cdac90f227d3244c8986fa0cd489a8d26b91264d43d91f4fcddd244ce91ad8fa7e621dc4fa864afd)
(b 100
(k 0x266e948d1146c9dc2c4ac3c14662124d21fd424f4ff42937878a10e4998b3a59a5112964e4d31711f43d0b3726a4ce030b4891f14b42c5c4cd2b0b4dc4c3f83fa9dd220c4cd4e934891f123334dd370923e3ee622cc2270b59a166a4b49eacc4c90b53d669114f59cd61e4c44fa6c23616b38093514e9125c4f62a4042fcf522b349b244d9370be4f6ab31445264f489cecbd89499533370b34fd3e1e22d6d17f59d4f99859cdb33899138fcc602b9)
(k 0x125232929a4429552972d26afd3fcc50512d42be4648857c90b22e4d6971327687bf5d28d14e27af95c89e9ddfa991fa3fabe53c44cfea52666a87a027b24aa090121e1250a26e851fd3c2e8a5c5c8acdd0b3d129a8c2d9226c9ac142fcc45084da16fb371379a98c2b66a5089ad2d0b3d42e2647c8c8214cf4f92db4859378f9139890b928a11438b8ccd48c9298591f98c3dfa9f20a4566e18c80c2c1954e404e33d6490b2dae9131a5cf6264a49e93d87c2ca79139ecc5fa93)))
(b 111
(b 98
(b 152
(k 0xa727c23e59e6691aa88746adc9e88bd556f0b22617d4e45c24e6b3d13f28af44a91f48b6c2a78f48c2d6e1cc9e88585d5439d053f31)
(b 88
(k 0x13d227314dc3f64a2448d16c4499cd242c3298a910b68942cd482834a16be23c98a16a2215fa9317216d125d88942897ac87b26e858a87d36c42a735544cfd48c3c428913e87a9f572bd20e2ace64650e29c92c1cb38a7559b73923e92bf47c94f82c64f613c18cdca71374683b319841ce9229c5617cc6492243f47dd7e9e8995f8b9199b8e50aa1)
(k 0x8754498c3c6d10e2624c4cf295bcd44392623453a2e9320a873885b13948c3c98a4d6e3e492a1c98aac44a4c928aac5ca0cc5225462a2ab17127239aadc9f3d03fa4885558f52935510aab21eb7928a717ab7989191561c57b1f46df32d26a42d565e67a1a47b0eeab1072aaef43cd42dcd255486bd928850e293126971ea96ade624ec5b8a1558715ec7c9bc64aac5df2fb1b61a57aa495643c96ade161ec554d2872ac1b66948823a450e21cf62e5570f10e2dcae21cd22ce713daf64a11a08748c5cd33507b4eaf60a8f)))
(k 0x11f1debd17b6b11e528989c6261fa771fa9f7a889bbe0b3520224cc0c4424d01489f73112647e028793592887a94b3c4e22952269b779311230f2273511a2629777c058a40449a5cf526a2cf0198c4d72b7))
(b 100
(k 0x20ca0883b68838885f9889b888d062f3f59c50d0b1b41cdb3923e4b62217e4a17c41cb496c06629723e17e628ba0ef527e41a0e569014aacc7ac249c9679696727b352722ce6b018b92d0eb0114e21506e92ce2bee942acc5994380b6e621a49fa8e2313096cc546284f90a350cc5ea1222ad0640517318991b21f2510628e03314b86905198a4566b9)
(k 0x1dc7aa7c2853e27cb68ab4fa3c4651e7b9c8a30f6a12f52e26e0adb20e7489f98bf42493f0878291925a8788d0cee23ca19ec36e8767222ad50a1f1325a10f96c950e0febd5590109243cfb374f92917b1909f48c7c839370d3434281ed5a915ec9421448af63e26e8587cc5fa1fd050854893112337be9558085f3187d12277133b39a4859ea7c25b3774a1c42aae260fe7b117a9a7ca9c1c20d2213e4951a5f24b079a9dc4c67e3e87c9314fcfd2241d1b46c3c7e85d43d725693f092fd48af49c85f98c05b6b3))))))⟩,
⟨(b 142
(k 0x2dcaf2664f4488a742af5f619453e3e53e2e95a153e2944fa155f4b14d9994f142fb085a7a569f64842c5c41850c5e329f232a521e4654a2325f8ba655f3723627d364e442c655e4c463c5d3246c41a7cbeabc57917b58a58d95199d365627dd215b2b58cb985f29c51a7cb49fdd22155aa511ac53fc4d93f339ec4c8f91f57a262bea614ebd628c90455caf6664d5fe266bd2470315b1324b193a48190a52daa2155f1b52cb45e85edcc9c85edcdf74f4292b122bd998a7a15059188527b338994f2575317aa5277338d9690fb989319ad1453d0614ebd7dc8c4f94f41ce62ef1)
(b 178
(b 163
(k 0x21441a7c7db2c4c9394f99b2825d15f81a652b2568548c4c9992527a5f69afb918a99fe1a51c638775ee26724f4a12073508ebd2be8a2648689cdb5d29722648cf602f10915e959499594f96ec90837896f29d4b4c85094b4ececa5d153e08d7dd2d96d3)
(b 147
(k 0x2dcb914f499734f94f87894a7e1afd3c424e8210b4131842abc7e92957a7e16244af252bb0bb414353235ca5a659713)
(b 179
(k 0xe921620cf78122b4b2564e53e31d962b443d6ea7197394054b1308a20d4a2f5d22459643c80d053e50526b910618e5f0cb014892d929014989c9ed3ec90b95189f3d87b31d9649abc928acd344bc053e2534b65b4c63af6af95f8692d29b510ad5ed7e3e31e362b44bc7e02f1)
(b 107
(k 0x95b24748a5c0a0c4059210b1b5788512f0d78ce45b94a10b2b648917895ea723e578569370b269429231f5e83f8914f95996ba61efd)
(b 195
(k 0x17c48adc8d94f8f91f85a7c47dd24b485bed6e43ca6c7d3efd0ad7e8a14fabc4b63e4c8a58977ec7ca6c6d3ed3246122e9091d1a642f79548d3e3e2be36f114f7e9451974b26a32dab2b8690d1fb0b91891bf4d31af2d8793925b576dc96d3e36a5)
(k 0x4bcbb96d97c4c2f56e4fa2646c3dbeccda7d92235a627c81a4d5e26429a215ebec4cc0de31f12f25b6da09a685899898932069f868ad0fa998dcac5e83f698d33d841bf56e46d264dc9cc4c86bf53f0f1a389891049dbaf448ba457c2c0d76e9788dafd3c699357889357a663e3071f283139584fbf43d853dfd3ed387d8c97a6e3f69e4dc8df0c4cb5c9bdec30ab67626496a1410bb18ac944189d2153313a58af15a3f6f6a5856563a485ca48192d6ac345cc6c9b90130351e19136b89cf3d5a23628e2751bdcec94925858215a78389d2cbd8999d8bda166e4be565ee364e69f0fb99373471322a42ce234d333b08589cac4c97b9797f958b9252fda7c3ec6a5))))))
(b 88
(b 136
(k 0x4e451442c16731f17b1b21a2db1b322bd9cc5ca88a8abe821918baf6722aa499861b2b27220f0b8f8fb20e2dde438c1482b4cb2c043ea9eb2ce62f3515e2bcc63ed7a3ee6b25)
(b 146
(k 0x10a58ea71947c8789eac6a5226ff41e528fc2c8c96d879299a97d1eb6d2734d21a94cd46496dbc935cec6692434a4a530f23e94cd6aa5b5351723a6aa0caa3bcc3e7b2b1fe2530b2771957d5e4aca110a975e90d3ee6b25)
(b 161
(k 0xa8cac99a164662ecb15a5150a8593b2720bf0d32cd4a8883b6d1442c66564a448967a3967a0c662ee910a3a43a6e65b4cc87b144e6068595a164662f3d0c2515262db2bb18ad0c92493d42d2c4886129c8342cad4a26a42cad8a4e45ae3259e73351459acae2f05)
(k 0x45d4b032cae1f390ca284ba568654c8959950b1920c94852c6e563546ac1e4a256650e251a966eb922a2f62e1ec9c979a2a165653c8faf48a95594c2c5048c9ecb62d6aaa825b42cae922349589cd55418ba167a26b2b25658ce64acbe2155f4b12e4ad075506a2ce85b18d595d064a2f457bd4464c24e63e7b173978859869635656244b9b563e8582b242963216d194a494d54b18855ccc613a7b6596326b414cd2447e322c6712ca3314b48c666a20e912fe8594ba62e3a5792da332833328b1f267150e216eab298594b0214b65f9bd248c8851194296e6a2461ee929243dd2a0991a8d56561ab81145838713036d19ca42669719132266f22b3413d842b54c6832aa1c6be122a1b6a5e4a0ca7b0c6852326a84690b4b9a8ec7f84accb358b9f60ad3))))
(b 79
(k 0x11b23f371e23c6e621f735287eca45693d94a96a64b52328b2913578c7e0f0b1d22cf4bb193543d4a47ca7d7c8f96397cd44bde2c71a61ee5b0f8398b2523e29f079a8a55088f1933d23ef142c1474874cf42eb2d2227a931f6136599eadd9243c4d542e90e21ec3b26f190330750b2da64f56d24c91883929259eb1c91a7b0113992882a64bc9c5a632c52e16d32f3457d8a2b5d392734b74cd5e317)
(b 70
(k 0x1fb2b29a3251e17b4f968ad0fe4b54b4f8585f8bd542862e4dc8caec8bbed5e1148b94bb791738848eca16ecf17839178ca7432a642f865839378c89d85a85a6cb10d94887a965a29443e5b2913396c4c42c7c628b3db54b199b88c9fc8c9538785b6a9195ecb4cb959012329b26a4cb4e2ee921a45c65d7d4255539578a0c5c53de43380883a448f869c5c67650cb1af238bbee6af10d72394241c20ccdaa1fc2771919de61e294969dc20d4a8f648852db2d27653e5a7726a47d7a7f7e8631432d21e51eda7f25a991176a8474c907488992970750b2da632c238cb7dcd5e21fa83b4c46d4a62e0e8bbec9b94729f374b6da5661f1914625b2b3ba0d5f2517a2955e14152abe2641c4641ea56989cabc69cd5e305)
(b 196
(b 52
(k 0x2b457a3c488ad1231f478ad4baf45468e2bef215f07a4a641fd5a17b2b2a24aef3453234f2271748892cb44c8d595de506b725a0e3599992d8d90b2a2f1868712f30769b2c969012f5e2265a689ba4348d352c1457953228af1061c522f1106c98b92b236246465163ef1122c9838309fd4a93)
(k 0x8f10a2f51e2147e29c4290143c7e8f21e0ce2646d0fa7a1a7f74a947887d29e9124a8f528a318e9140b2c122bd2928595889a95d22b42a495a460e5d1422f51e28d0a43d06a5a785d8badc32e6641c7d7e89722ea91f442923b19969178830bf4cb528489c572122711e28364a4c4797a24a8f21abd2647e23efd22610643cb72d1f94d6990f4a452e57133f94ea5086997484188b74a948592d9291f26f1374d142465703227175b848adc5792b1331f48d050d089cacc22163ee94990b43c60e4b4b21e0fe195179386cac34e575314a47d13ac913152b986ccc9db14929332532b86c1d9669))
(b 61
(k 0xc914ad314a5720e8b97a11e4ecff6d2321fe573d52ba49289131e712157a00dea6fb4722f1f22ee94cbc4478fd748749dcaf9e93310b1f2462ee6a9ec5de29311fa293d788a8c4e5643c265074514b0392878c4e2eb724a5c90d1ae91152e92e44cabe5a24486cae26204528949c4ca9120aa10a532a65a647c86c8c83c95e2cb0614290d28f175e9532570707da3c5d32214868778baf4c890b9493b1070d41e4a4ac48cde324ae26a574842c4c9abc46988f74a960a2574521642e8a41e0725227175b8af1358b88391bc4429075dcf44654a2450ae9498629f4868d55195ea51fe9993308f2b0b737868a581a4441caf20e9152a859767)
(k 0x2bc63c4c89a841dd1e45caf6589cc5dd2bd0ff9e8514e3171232378a4c38838d14da50adc4e8389f438cdc3ec4c4a17642e4af17f8af8388baf4af2aa6451871196434041c656d74885b92b6596cce142cb69906a5)))))))),
⟨(b 107
(b 146
(k 0x9b11e17eda142ab4fc951d2da6794f1123e13555c7e1630c1f7321f4beab9291f8e861aa4af8853e90b48ab463a7caa8ad929458e89f42aae8e8913e888539f429e9b559885d0bd3ea14ad29b079293313398a8b478ea5c9996313f5911f6d8f91f9890720e22c2f550b6851573d10afb15ab591f42a7e4a114cf23ea788ce45694e16ca69fc5b54dc0aaafb55867919190be2453ec72da192858f91f83aae4a21caea8aab8ebd42e6620ba4ccc0d0d8f31b391d19b14f4740cc45e87f55a47672be2aece9ba3b0f111a1937dbc7d0a57c9b8afa4663432220fe9b98ceca396b4493148ccd5b13)
(k 0x25428c7c9c91f4b96190cdc0ab8bce53e21c1d526a712e484a2b7242abaa91710a45ee6556c22167b219bb245b8b7a38b72f8ad16f0190c744b88da5e8245c538bb4f9562452f4113d5b91555d559225c7f12e4666f1161911237318491b30b1f27ebb14ec310e27d562ad0627aa76189b91c5c23453856944a097d6e9112eb927ac3638539fd573189a0aed09b5b8b705bc7d2ec912ec3a084da5e3afb2a62637f8f8bb47c24e7a08b17559e49fa1e6e2aca1a54a686b0fe9b98cdc1fe625cc7c87899370673a90e9f1f24c47ca1d8ea70c6988757c9314dadc8b89ba7e2abb262454989ceaa24359247350b94f8bf159baad92484bd136ad12163adc45642bb27a2e5f621c55c7254e6ec990aae3af5))
(b 110
(b 146
(k 0x14d4f4aa94d15b6d8994184c7cb694744c8cae9612f6ab9fd6d1734d7a85091cab87fbe9891feda9f2c21361d4ff619a8ad76d74a58a3d2c50ceec2286ae2b44d5eaa115a5fa1cf41fd361c54214e91558755c89b56d362641c43e7a1fe9b55276584b09beba4ee7a50e9b1391cc4569722b44fae468aaeaa2673521b8d29f4d11e266655e9075cd8d474b89f1334fc54348a14fc7c5cc1dea2f46b26e8f156a115a2c7375eccdff2524a5d6b23d49add66260492a2c8c85ecddeb59143898a989b9aec5eb313f95740cbacc499d667a6544bd6422c5e9be265552f31a6c745c8b98f8b9a396927ea113792ccc48b0c9b91d99ab5fe4fcc4a8c8e91d4bae447e7625c5f98ab4c08b0b0d4198a9e2711)
(b 141
(k 0x287131ea48e7b1730e17b01509338a9018d901919138e9330d251ce61a536a0c4c99c5499be49ac14458d19093389c752b6104f69f558e8b98d8bdae62f5322a4ce7a48c8ac853b12199c6c52ece226ff139891b18d9acee0a44c55ce321267538e8894eca6d4c4c5425ae274b14244b17338bb249c9592fe7511217d5a17d42ab24257e661760299056e2e26174aad6602bd98842aacc90e248ea6b9113bdaf62e2b29acc4a9953aa8bdacc04a3d363b1f26609b56bd63e2f6bd17a9ea862e14dac95798d763a91a324cc4cc8eda62a47e46472c22af1f988ab919875d0a22654256a56433728e9da6e50e369887726f47143398fa3a4ec9bc7d7b23f699089ad048f8ff98d1c50cfc2557228450d8d7b43236648b75c94229a8756cee2711)
(b 140
(k 0x56451cc4519bd3d17b0115a54ec24c45e9fd3d153aec866e912621766e1fd2a1424c4e2bd518ab266a316e215421e57a29b6d0c7574755b374888ec7c509178ecdd0f1323e47417b7b3cc5c36c7e6e12f1f0978fc760228c9a8752ba7f98c7c908a6cc4464c6db3789ae48b8a1988a15c94113731262b911545ade9a4c4b68bd9893e7a2549291c439319b9ac8b9378ca2aa106b45663134f9310e7594d4b49692e2879b9378ec564228c5b88b13eb951c9444c8fd057a0e6b78acc4439330cf4b2fb3f5e9315bc7602c9)
(k 0x50cc44ddfe40c56cde42912aa48c99d55129083791e4fa8c47c7e8228c8fa5c4a86d50a662645b9445f91c866eb910e2b226e630158d2e296a0a7c46d2f019c85da7e0a40c40d77695f480873d289ba86fa12ebb22ab7b4d2ca9afaac8ab9a8598ad548b8abae95399c7642c9262a091711f552673764931848a5b0c23e82b9325124c45663f410da49522c9237092222746a223332cb0d2e4cc8cc25fe25c8ba6c51b0cae9312661c66291216955b88d5d956c913d989365d88f55a8465e3e0fe952ba28602932ae62b923647e1617c55941266ff85a4417ebac398ab626ed))))
(b 113
(k 0xa5107212422968a4544dc7e7248646fb22a2762e2fb159ba264c48ace498a0d23aa8838ebd48589f8fa26fd12a2449327a48e169b76931155678e7211018989ac5d36ed09f9c8a591bec459551f6735588dd34f92273145d46f564890891242c95588bbed46f54647ca6e3a84adca089f2653625c9149899242c92474147490913769ea931229b5b8fd1377a880a556e12741529fa5116e44c5bd05ea7e98c3789ed15ea506025053620f257ea64809017c9fa3ed017ac754648c4dcc5174748e84793d179c8a790be48b88f48eaa4c4bd86b179b917899218ebd4928978fa26fd55ae452936486468690b12e9ca9c4de229ec644f62723768ff0f6ad21624a7b9b911092bee8e7b8f9f48f9fe4754b5727745263231452773d9893b88c4dfac3)
(b 101
(b 111
(k 0x3da429906d4ca6c2d8634b9134891e1d4f60aa974ca4c3d4e64b9232fa6d1317aa453509798bed3629c7b22b1325d26b724a24afdaa88d9f4971f27b0da8f9c88f898f73e6424c43391539c84538675091791bec3985da282199d4289a7c7e923087158ba3deaab17d7a8ed20af59a8f70be4fbd62abb246564a5ce6022ba48e4a8f22613e733d27247c444493b9c899d9e27017b9311374511d1331f80a5c8889b8fce5f64948e84fc95135511f92ce459e63137e88716f310059157a21d7531f41a69bc91838c7e4a8e8a2a1e2efb13f2733b9291f8e9171331f98c048794f8da2e5360a5591743a3c3e88f93b8d8471e244bf94ba79f4a9cdc8a227310e725a0a7deaa3)
(k 0x4b86351a3c3f88bc4d4e45c9cc951f451520cf1147c64a787f51851d763f230978fa424d8a39191786beca29118ca46ed16d88a7228b250ff1d1523791d7d87f47d55394487b1f6a9222a32869d87724a8e9c6667f13a8f5291128a4ce0f2514538c752e1fc8fc449e8ad15b43a2c7626fd))
(k 0x11d1374d23a4754a7f147111112e94a8f24a9f2662451e5651124b6da394f14f489448fcc417e671d2670b22a53e3e988a7cce3a1f62254e17472da17e7a2e72588ce51211230733a1c9499c754a4dc4eccc4deda8f2964f667151339ec74a7c65fe1749dc2c9a8a337cc426a5f0bfc598cf44d4bf6d26e28f31a193199a3e1471f9dc4626c315a4d890c75764fc8fbf48b9c4438989253b9cdf6242732f92522f594783f64b1f107170e7154faac5188a9ce421b53ebb24653e364de4248c264e6286b2a313efd9292107355d44aa93723043d2c89cf4e2a38b87309939a8c133635191b4daf49091f23efd7daae6244a9d92f5))))),
(b 119
(b 187
(k 0x10712349891b954ebf2761f74594887a064669c42d8e4ec311622c518a561945458d6ce4b4a7c8e0e22c619fdc6b114e4ec63a2ca7bd97323a919a49da960ea925a3372711dac9b4fb29e4a677475f94742445b4c51a9d8e24f592523ee5a91a8c53a1586ad20e96859a4eca4b5234b94b24633cda44d46ad25ae9166fba2a121d489a0493ab493ac445aa5a6c129e2549dc465a53d2f8e94d29f3b8f8e340434834cb69e5a6c6d33362b74634ece34ee345948eb20e41ceb411b6ad0ebb3a8ab1b4e46b5)
(b 183
(k 0x690af34894248a34488904b043064e14f1196a42222c12b36792853ca492e2c94d9c56901579015f98e5054f1121e2b60263be46785b1e7a9ac8c724ac13f9f672ac6e62a456cd29959c6d9013ab06c6952262b463b4e5228e4e52c698ada5b1ca2c9e4a90bfc30ebe0eac3169514ee28eba93157afb1e4a34cc48c3afc963e4965a2243daa43dab48f90d28ab3b4a5aa0ac64f071662527d17389a4ea21d4888995894d3a83ac84c4ca4d2d31460ea22cd2d3cbc958e1f5134bc8987596c7c3e55a445a7290bfc09575898188c9602b524a5165216b21a891128b2121b2928b25579131a689cb4b38a369ca45696251c5fd66cf2580888d646994134cadb9cb61e44459869cb5637318623c65ba461a8ece491462c68b07077b9ab64ea5)
(b 167
(k 0x61b24a587dab42669e5ae4fb72be5264f8fb9a544a87551c2d4cd8ca294924b45af87da6492de4a78c993ac68257e8f0724a52ec6165cd98f324eb931c638f6642dce9eb5)
(b 155
(k 0x34c6195196c84a08b3cf6ea2b741a292d69c8cac94f918b5264af96375a9586514638fb57c84b9c95632f0cb5492f125a48a39e8a3a0de4f62fc8514ac9b38519d43aab44f4acd150a66e82a56194f1259e969a2d64c5983516e6316ff2fb83a793d2e745b5cbcac8cdbeee6514a7c94cdbecdbb5d056327)
(k 0x588a918699b1c952d08592a5b4f0bb2f06a2a50a30ca6b52a356c9c9e94f9698b8e8c0d8cb1947c59ec2d71656ac4a38a0b4d6b6728a2d69e112b5b1b0e4a29451586ad93d2c698cda298753d5930345a593d908d314f452ba3368b4f948b524b63919250d38ed248e8b1bddce5e34c56a9c3fb34a595ac393bfcd99b3ac8a2b0ec62c4d9d165a2fc30ed745165132d3ab8bf30e8b291d62958723a794520218699a2dcc5ccea5ae8b2d978a319618469a8d827d18e2949256a9c589595287956b0cb58752cea5c194b1634118745b9cb64f0f)))))
(b 111
(k 0xe50a765d4c5695359a54568b9cb64e2cd2aa50b35884ca152a253210a8b1e433ba993715b3b1337318e755ac7c1a93b699811f2851f301668cd2b62154a692122d4ba14e855283d9948558dc5662c4639d4b28e19dafa6d0ea25de625c809dd09c6d64474da93beca36092d10aa721a182e180849d872353b34ba8b14b88553a12b37292d29c2d646d316a62c4249cbab365ccc8e88fd7c92cbc8e8c723f5f92dc566564acccc51cbd3b0fb58c9d820f725276f3246d3658a725ab37292f1873d0d2224ba18efb21e5c79945599bc6389359a144b459cedf6b190c1c41d4254c839dd091125d122b1b889124f5325f070ba588b5368b16ad2e42eb)
(b 131
(b 159
(k 0xa912a246c3428954c8bab124a516522c64e55ca2cdc51ccc61c9cea2fcbaad0c358ac69716214ebb246c37fac6a51324cc61d15639294f91a5e15ab193a5ab3)
(k 0x29eb894f0ff277fac42cd13a9947c5881b9ad41ec48bfd6244daa2c497899a3c94255632149d7614ea938c7f94f29e20d5323a3947908d593ac5875b1256394a2fdaa51cc5c95215a8b326629ebb4fa86b51662f2e362cc5d9d6b251662ed6b2136d2c4a57648cacc9499a128ea4b715982656abf2a616abfaccccb998b16b45a58a7d6667252ba29ea2a2ca4a193750eb3237f8c716b450b5c5d3c5a945a7cdca2cb4708c5ad6b214ac3a2907a7c8c599fe5a87fd14b5e7cda52d526cc99bfc514cf5ba7c948494f588ff61909a1ca68e5649ec8caccb4a494586ca46395da28a7accce2631c63b64a1c1d4924ac39397b137b999b1638ba3d4d07058a464e2c2c7a3d6c4f7162d58658d2e42ad))
(b 159
(k 0x32cbf122c7354594eac116349d8252c928924b4da4b5ca7d1f29930d7e2143eb6d6614593b044f88b36df458c26c9d82a3245a6539aaa514a30c61895a2dac679875917656586a5b89432862672daca766d28d821a745166526b33318e2ce8b252a25469e2468b2948c7c986295460c392dcd226ac9dfead)
(b 147
(b 95
(k 0xabafcc72ca2d5a74f1622ff1625462e228117e4f9d4b1b598ba58b5a1d149e8b3b28d92c29f3846cac543a28931075fd0c6cac4e1acccc19b33638a0d2c70cce9e6946c8bf4fc7483b8459d7e8a2cce12662c696c79dc9457925638d32af5d1a751a78c0afe8b290933e8c32e7371267d4095f28b7b3a861a154a504a2cf452a9c70aecc733434d16c3489451c2d30eac7518cd266c76ac9ca89515989dda58e69c846191d2d727998c39ba8e42483c9c5f8915ad168723)
(k 0xcd13241d7e4bd9a950b516ba5a2a6e978cd1aaa513e6aad64a34e4234c8e89f42b344c8c7838831aa9f66a54515269796712745928c790ad4bb4b182141939bb0eafd9a29ed528ea7c756a49c59e3a59e4a93acc52a5e181a2c764a93afcb992752b4e962fc58b4c41b34609575f8c0afd9a95ad9f492929183275f8696382464ebf24ac7668c1252cd24ab319a304eed35292950c94a4a242d32eb1d6b3b))
(k 0x1930a16986959a64ad1459b9379d933c793b7195a26ec72a2444a3c96033b18e1a49a2450a4ec999b5c65b6a763dd9143555a29ca8c848528a2263d9dd4d021f56247444cdb01226c7215337319a54d423f451e6e89a9cbb316d3a88ad8e8698cc892a61a7519dc4c539235fb96021a48917969c4d8e7537628ecb0d396c84a584da7b173bc998b30e2ce3b4f998cbc4c9994518e32ebb979de3ee648450736b9d3ca891163ceea65d27653e8e51626514a3ca489ceea6186e52771371d0c54e4e2c4b1d0cda2cca1c746196321a596118327163219d91d147a2a5a928d331c53d46434b1633b2f253e8e2a29f3a951c58a3cb6871f5a91d2be48c9dc96e2b31596364a38492dc5419995f9d95f93b04a795d163454f45dcb63a384a1943b5d7e47471271a71f7d8c35a8e11c285276b1a3c855b07))))))⟩⟩⟩,
⟨⟨(b 144
(b 166
(k 0x2944d63e8ca6c13191a6d6ecd0ee2dcc0a8e0247e32c51819898a3cd15193235594316e4cc9b871a5934a59a56a8b22e286c513f508a15a97c999c6ba55de636c29512b5a5cc54626c2949a3eb442269e5744fc0981246629294489d4dd7662a314b8b8a5a1894aa490ad6667161b4c9a9312a755998bfa867e47c8fcce864fd372b24c65224e6f33077aca6a5d499d56a251c5497444b441f7169969c7de61accd9cc52d0c649dc999435b929aaa1c5d6529b8c926687ac9334491f2a7330d3375a828d425f0e375a1b4c4cd924a6064c63f01a591f4d4aa8a19a56f51192496aa47c68981aaccd0e2956f014a8a197443d4cc5b249a81bc5e7e17c9aa9448dd687032ea50e4a1537f9ac7c4c94316b512f8a8e6f1e50d4a2a65d66cde32b3)
(b 116
(k 0x554aa8a197c38d5567351155587b11ac90714395621b4b3dd55664a468863a1d842ae6a86d5546a116a52d4652c17e6a64466464f75559c04246a361b849084bd74aea6e3e3146298164aacc086764accaa95f2974d50e2e1335ad763e8aa8d421429924613556a3708a73148a8a5ade2e266b58fa8c91a2e5191781933949551165f142a78face03312be2ce2e2ce422ce5228d210ee41eab292f29883bdbeab1f1665bcd3379a853b2466a8dc30b14e604a89294cf02868a798a84e15189713151b858711)
(k 0xdd11f5eacc2957a375363354e21c43a4c48af567372964c53626d4227c296a1249ec4d9195087d52d4e991558b9c453b0dba3448fdb49c9179a9675e96722ed180c941cd4e4064b3127228c756727b508715e91f808b70735bc066224444854bd146464f624ce2a18b88923e498893bcd49ca3f012f6175517a2a70b34919119278672f9ec23a8d433759839acc2cc924e51247cd221d42a362b2451850c454e4d9174e492c048bc3450c658a30c518b550c5d376e8a50931f1559493514e1c6ab018fcc456e024de32287371535f1c63f253222644c94350d2cbe21cb3d2c649dc43a4ce221d4e3444c8999ba86331759bdc4c53624db243546db)))
(b 137
(b 116
(b 160
(k 0x48490aa43bad45a880ad6c62de622d606a312e40d465b94326333263375ab1c519059092998aecac98111fb19a66a4663a252a38789bad58ec3)
(b 166
(k 0x159091838ab2b2a32ce66c927e51e0e2d53116721167359991b53e9651e86b5ca49a8992860e4fe9628426696b5236c50e230c9facd7333635c992da5a96870318d96961908a10a3cd8a1a3b46960f2d126a99a1cdc4de6a266cd1522456b7b2e95b262a1262a98385a8b559a85a22cc9a9359bdb531565331f)
(k 0x15f2f2324b693d57230ee1531f5bb7441d22458a9116991a2a18f8a51435f81868c7e6e4ec68a843dc3c83cd592b314a50cee878b563b0c8392350894c7d8e25e024ed294b4c098159d561ea320e2cc59aa63e2cc8d8969ae3eb526e20606c56393741c4de43030c66648a57c55d5606495671f508b309992c7cafca494a8c9293f96c0e1e18f210b394c3e03310b3909518f86edb65247c2ce3f6d1672125228d933b34846a445ab449b95394b158e32459ca6024ec28d922cd33291331f87c2c96848ebe96c7c8c8b590ced4247c2d653210b5a5c944ee522d63f2d6394b252285933b50e6b05)))
(k 0x4cecac7069818999bacc5d92d5b8bb176b38ca6c5090b4dd8a24c49a1d6b091664dd1f8e8a188bdc21c3b9671d5a84b63f1d54b0c3c91f82853c466e24c1a48fd2d379a942b314629649489675093b38af5922474316b1b23626a698f93599a872526a47e9e4a464d66670b1422d53217a9985cdc63d1f5e9330b7c0c7c99c86c7118487750cb3a85057b89b17b1940c508bd16ac32969e7716e252a9618b516f7923f5526e91b0cef6d232425265490923e975a8a929586555475927e2969e1c6b226e91b68d99e88f9dcad937a791fb6ab38d13364dd66a41cbdd0ca7c7e32b344464955a58c916f1199c863add))
(b 141
(b 116
(k 0x2bac53749b05f1c546c320a23f3123e8291f92d2cbe44ce2b346460652968c3888c522eb726c9b8875ab0c8f8c938acc92aae6a7716e3444eb256646d0d5195123f2926c44e528face624c55d10ea72767188c044c89924aa36491f28d52325562247161b84458518d58a28d761ec9289a91662a32f8bb192b30b398a0222e4aa30d2438a35b8a35d931133252a705598ec438a35d96e4da58dd11a4dca8c7e224462e2664aa323e8b89992acd4e2cc51d378bd4d3f17659a663244c89a8c9dc1459a772516a16753495464d593172864ed771138a84a79519b8b38f95133ac32ace12a36151915a68b0cde324de4228c68b0e521e4424e7292a631b17143139aa02a3034b16a64cc7e6254c872264ee43298286526e22ab76da7448831a8d76a10a254d220eaa350b148b88b2a34da19171331f2a3439bad622c7)
(b 122
(k 0x21c89ca44a5269e8a311e4a5660e2b33baa454b14598c75b8fa1dcc543a846187159b266a21cc331c94887aaa8633171438f8b5136c3ae8c512194ad58e2a45aca4abc7e331d16eb794b46c9fcccbcceca6d0e522843887150acc53b0d921399ae3c28eb559a663f2529647ca9c65d21865f29c3dc648bd0cee132a922ee9498b50b3a58ec8f8878ba9c5548e4fc65422858e30c61b1ca38b69dea62ba536f67b8bc663b37)
(k 0x1433919e2f5871908750926a726a26c5f968771470d26e7236421d42444433f08bb66ce4946d4e2dc1e676bd0692223ccdea6a147632e91479294323251e4b2911d16d86a864b373591f17b0d10e22f0d949519b9318fcd44dc9aca61a143378fa3b2d23a4d48ee3cbc97e6e2850e45c50cdc3dc763f1974acc8c89d618bd2ccc38e909828a71b69d2a6c514ea18882f87528d76a12c21873b276a18888119498a863e146792641a49221d32a19baf5c2c7)))
(k 0xb6c748eaf414f3554b0c879864b49692d1d92d4acde3a0a196cfc34a8c52ca626b3)))),
⟨(b 175
(b 166
(k 0x2ab750c359955a8b1c30b59b98c2d66aefd16a5d5865951e3445aa865cda359abc64a8aae12353122325a6b58f92d286b32875792ac49697a4c8acb0c3074f61c64a485761b4c928a6adda72d528489942f566f733e598c369a96862bc8197b7317af707d96a942a899a7d2da2f31654394d10f85262b72af257e9535245293124f4d3bad4dcb0da654c618b7166a35ad3e3259c69b44b294b68c7c68c94a997b296d3938bdd1e9f4396aec5b9434c8875a8b716a2d56775638b32943e96655e9e93ad6322bc3e83eabd6aa30995aacda6cb)
(b 187
(k 0x3f4a58bb7ed14a59257eba414a2457abb7e92f2772d2e630d4a13383a5b95f230c96a14428d61bb4ba29a6b56dc64968912e660e96c32a64952d598bbca68af77cc7c698a2b7465b4eaa36c69e0447b0c2c4a8aeee73b16a2c454ad523577ea8254423ea3572ea2bca9798af5db4cc09a65ddfaaad15ef1125a3f4a2cb54a514a2cb5b660c96896d36ef27a5c2ca8a7a17ab517ac31f3118c865091d99268116aa92de2d76621ed6bda29452328de7c4c8815e923970b565d5c96dbe7713)
(b 173
(k 0xa516b1f2930b16392975b99458f8d386d048595314b0b618bd32e5cc44b4eef0b5ad2c928a6b4c5fd1622f7085b0df23cc9dc2c799992ccd385e0d4a2e629a77698b1a2c2c1f61629566f95a81728f8fbe6a72d)
(k 0xbb089ad5f2b30b588949868b58c9ba2d5669711988b2c52a3c6e8816094625af95988cbe56e69a14302bf1418fbf6223a4ab9b3a2c45ba59a1a58cb1ad444d534928b3b858dd16b1f1ee55d96515e62af3b6ec44b187d549412e7cf9dc2ea244c4354a3dde630c52ad5bb112c6215524b4899d6770bbdabc8c9192172dc48dda88969fb1925f0d25b0bbd8bb21a2ec5dabdfa7721a4352e830c38890edd11f7c9ee37485db6824965abfa283fb0c296172d3dd663f47b9191871fb9a14968f979896e2616a5478f90aa5ee779325e8f8a8cb49dc65457c99385ad4545f22d616d189af464957152f705baa5ee30df258e177342861c6464c84ab9ee4ee2711a9830d671f0811a6f7ab8dd2a31f89c44698acb0e96566270b5a8b12ae30c90b4e174b44c7cbdda2c7))))
(b 187
(b 157
(k 0x30c57ebad314aa28c314ad38acbcae880e6c1324441a62d6b8369ae35d98c74a089d8d1afb4cabbf6631f2f6374d631d1e5d566476024568a3042b696b516a66d5aa569c9c6191d2e6dbba8bda296b14b3b14a9918ec30ad6dad5a72928e3371d5b957b299b5dda65f45a973166a55b98369ea46165247eca1415aea5a79ba78fd10f290d371c7e7636cb28dbb4a3c5c56f0116252acc60983336ad52b4e4e47cda95f71cecd88d3c091f988bf8a9fb9b30a4f5662f31f43dc68b2d22224c52dec308d352b8e764468a5d63a5063e38c66ebe5e6d6bd3462b63e177b571cee5b13)
(b 166
(k 0xb120355162d31623cd87194f4a59499795f2d2f7166c38fc94aa9652af69929b325b9b57c71a53538f85bdecae844e6c20dcd6a575eee3233610fdaed2e5f4f2ca596a255c55e37657e8e396a02454a8c445a95fab8afc7e2b5d534ae848ac63f654b5a73120220315568cdc656a2d4798ad5d8b765b4ca592d2caf72d50e8cc04798b5658a35dacd4a46459a5c30ea65aa45622fcbdc6463925968bb8ca3c2ddb62caf70d2b543a33010f7498f75d8395aacd7b27)
(b 160
(k 0x16923e13b4cc6c8fdccd22f4abcec5ecc4b48afabc7d2222b454ec9dcc4618bba2cbd4afd18616b1f2657ee5145929451762ee62fd0dd61a53698d8bb0dd5fad4e593b6c938bd61aba36c49af68a4553b1773117b2f47dfa2bc93a5c5eadd8ef72622d45d6771f2ab155886b798b12c6db5d8b113148a64a565b4ca69412a7511bb455d5323e45a8f7398dd578bf61af65f13)
(k 0x28aaf16b1b13b808b3af52f1624c56b1b13255d6b1f7e8c33462d6cf3b2aa52e023746ed568a4049d8b55f85fd175e32eaedd0bf58b0ed252c5ad5c2d577457ec6c7e893186bfa2c55b7252ba515277b8bf6d89dd7ca2a3e5a2952724e2f52752cb44cb945164a4545fb0c66e8ab593b6e3223c4297a215a34b0c2d157b2d2ea4b4c360898a1dc668d312a7454cbdce58f9410b58c90117b199d8990c38caf68b2f2a2534c0d7d7a2fcdb264d1af6bd9dcb626f9))))
(b 183
(k 0x7cdacb18f90eb93529110c77ea548d92788a95635b1f218f114a83a951b9c456a5ccb55e97b1a793222e952d3cab95765a2a9895f162bd23327162c77c96924e9509547f3c4552b6b32f9318f5792b6c518bd17a17ab7a8a645eb8c44cea2c5b61d4e2324a5abcc74c8c771dcc71d8d2a32c6d89761d7c446265d4d32a345909132ead394967166bb9695f92abcc99317ea2660e5abd1296985ce4b674c65a5152d89c049694b16f2d19345b991125ab19413332d516e76724857afc9356c9d4a44cb3b4c4a5a649437627112c5310e36757913262fd5edb44c975145909318f9ad5e11169a658e227815ed444c8a6cc65a27a8789c04408d31a68107d51ac46d92d4b86eabd4a49b3c9d6b0b)
(k 0x11d15e48a54475864748ea6463cb4ea4a92d0eb533863e6a62fd32245c7735ad3c7b8f71f23f6224c63b7342925127b5b071d4a8c3141187a338d0b731f22e6af8ead69ebd2be2032d988bd18f4f166872a2e57c8fd262d318f1388859cb415697312824b424e972fac90116efd162102550d2b55db4e63730b361896bf50e2e7012622ee5a6516a2a5774b16ae357858a64264d222696b569d3e3ad10cd5493226592265862bf312f2636632d15e336ae55d3249464cc4d8be457ac65b734a9570e260b0ec634ca7b0c7e9412974561c945499ba78c3a58a2b0ebf3128a66cbf889cdd7e622644a8694c83354f2e9f2d68840d8c346af731418e96b23b739692d939a42669ec925b1328a93979141a7b465a4042a4699a5a37717b8398d2d6b0b)))),
(b 152
(b 204
(k 0x5e4a5961aad34a29739da6f11162196d311a872b227dd2236a2b39bc743a4cc99c87286b399cf4c795535b4741853eb4bf23e31cc3d74b4dbe7651dae93b891f4fd4bb0843dac50ec6d72174b748a306e303a1d69fc2b82cb88bb10a7fc08b1e048ed0f5a832fd6725)
(b 183
(k 0xa7c8cb08e929b5dcb82dc7d33312a24c69a286719e8a8c7ca1c8f0aa72a28698b30f439197316129b5d89c7c5d6274398b4c22333a69b51fecb4f66355162586365463f450b3a2a9e4f4638936babeba17f592625c55f5db9857d7455d6561a596115ebf35f3db48992c25b067c0aaeab25)
(k 0x5548fb4d4729f251933328e51c91dad1b37192494a6cde3e6be3ccea3e5c4b5d1464c4458c76662c67a17574d2c2cd7634cbfa9443aee963057b99d34aa88d5291f6bd4c189b31a5bcd1575a5d1e624fc2ce67590c7acac252ed6297b36bd1e4b731d25ac8f8b3a5d1cbdb4e3a2f36b1558fc44ba8a5d1e8b1d998aac7ca7838aa6d315552c6daf432ba54eab37918d32a3752a2bb2c343177372973316610ea56b9c56554e5fe8aaad4c50da653499d546996143ae375a5d1e622e2d7297450fa2cef22bd7f5913e2968dc5a86246d7aa8b3bc8daae5ad1661ddaf7d419b52b2af5fd1e4b81)))
(b 110
(b 116
(k 0xd71467511250d668d12218d1224448a1cab349211c6b346c7c4cd46474fe2829126689157218fac4b293122965123a1d5453947313a84d2e65d74e62ed74d1164dc9a4ad131f26e5974252eeb4346846a8d62cb071538a3252919d990cec42c7c546232b3a859e764d24a485161fe3b4b468328dd62ff12333aea50c1fd46b1a69471634d928c3546430b)
(k 0x4ac234be44b54a0bfc3fbe4b11379193721b234692358b2c918b348e9a54495c44a1c8df22468d4adaa505fe15d89ca499cc4a19479995148c8e3e770aea4e3e4cd967c92324c9094da088fcc490be66675131498897c92365a450dbaa1c5060e48495d844a547815069635450e96599985f242893043a85b5894b85b5dc60eb2b0ea89262cb508af07a7f17546b2c348859fc120ee8d1ea4c1fd2657598a1b5ca182ad671f23ad734e6c95a76b92ba51e3f8723ac991c9431892c1e161671f282d74350e35c4897c92c1cc9558890d792b8c5cd1224597330aec7e67130da19787196449349b9b63e959ae64c8cea164283256bb8c65a848f9926bc8d621929bd54e30e247d22b344d1aa7))
(b 117
(k 0x32c1d556b903f8a592aad721dd9a8324a27d0671867302775cc347493336885668b91b696215925145c8e3a88b991c7c389335cb24d208ee544c52c8c2ceff1092bb58938da2623e831079d91ae42968ae346962a70a13888558929197252e8a7227310d32508741c8e3e0bab90bb4fb6e56bf)
(b 166
(k 0x8725c988b3c9572771234994d13348eba97ba89717647e664c48fccd2f5db292326220d6257077a6a4c29aee8a3a424c774528650dd36920c35d632392afc4f6a22e74d23e5457697ba8bb00b23a1c4fda6ca32ca391fa1c8e4a5046bd356524a21452ba5265acfeff06ba4ecf0b1514394d5fa7abba2acca182dd2cfe28c8f8b33fa7c2698ba5a346bd0dfe25c92aac859fe0fadb6ba8d6247caea9b2305345ba43892915214ba6914e2234fb6526931287812cb0750a8c509512dacd9650c46aa2835044ccc4efad2136a20d27d12526aa702a3165518714689950acd76d3)
(b 187
(k 0x9d93465892b2d1a32e3eb923e6b88fa8d72830a5ccc369ae35cea2154a2151b4523e2eb3b35cea5287124b752951b235ca9c7d8ff0a6a0d73252ee8a2345ca444994f539868391acc94832f034b1af1f9293327626707baacb312673d2662968371893b4c96ba0ef812b26065298d2c5a64b3b2525fea71fa28b32eb53266f724b071b683b5c49448dd4f61b8750ee8352cee46bf1621b725368e31c7251965d8f8d70e33b23e6b94f1f826c95b628d56b115d29b759893b91b2d0b3b8ff1624a5ff4b28e54d3353c7d0ad3)
(k 0xf91f2b917246c46be4a0c7e46a70974995d0eb457f9237cafc14f238f89f7facc59c34499c624572554aaa5d0633495b5c85d361a3244983d42c7c498cb216285223d95913126214465092b898f63e24d92752163fc9a2143abe592a51d247d0a8d11a234959d491dadf224cb5a34a2cadfe5bc282a1dadfca9e5ca3cdc88d3c9990738aa641e9e749a43a55e8d8fae451841e467b49b5c8f83d9132691b1f66b8d4e29ca2be44f9d251576ff27a67490ceeea4ac95dad3ba2acb0b2f2999459195559662556831f599211ee4ad9a2e68390a9ca59378f87595bfc58a622476b2cf2b858b928e4c6a75d2574b14f9d2aa57663658fa85a751))))))⟩⟩,
⟨(b 157
(b 183
(k 0x2dc2dd8e385fa1d4639c45991528e446266f6397435d8e9969849cea7161aa4948c3499211af670fa711b65d93913808fd1aec32425e65a44cea44d9650d12d363ad4a19b644d8e12540a4c7eb8586404e1332c769ab4968fd3743eacc26911c087194b4c24b5c7cab64e1b72732c4bb0d261f49893169cb602a5093d4cba2ac404fab3488b34a92d092c3529132be8997480a955a31c63b5d32c9302263676b8bf3a8b312e21d67410b30fad73fcb5862cd92295b614a1c6c6b323e57e4ad77e9110e126dec619c4a1b8c43ab626bd)
(b 167
(k 0x1130d78e94163b4c6393160bf47e9316987718f1d202c91aefdaba6463ae28993117f652af257e8a1c743463a4dd8f5769ad459929899651c31d7eb64ba89bd66ba34d11a0a5255d47908b31fb5d2bad3988b32836924edd266fd9289f0859bafca0accd3a2b0c8e8d716a5d4feb37e8b328a571ae2f5662d58e971e64c4feb724e51d8f2561913132d72cd9249c598b393a03794743497180cc5a72d)
(k 0x6d8b37ec9c49d671d1672d44c1677193d6c698fd16ec334d66337151e72d529312d3294b68e89ab434eba4762a1875f948694764e51434b4ca3877bb87f5e8bf71a965a38e26d705d518c36891d49d6a66c52b04658c35291d49d827dad8c117ea52f6a1c4cf917e5fc5ae2b477e87ed1626935685f96559b2c80a5aa526e25d8e4741c56a7f598a56eb0c638bf5296b28a7f59bf44b88eaccacb1cfe31d966ec4d7a15ac1302a52cc89a5a6f15a599f429454cce93598a56eb0c6ea659333)))
(b 142
(k 0x17524edd0b379a9e1ef01689579b9b72114f93943286bd5449b94f939e1a1cb566494969b73b17b3363c546d943a58db0b9b689736c59b0d8e36e8665d2e6e50c61cdcdb9dc6448893a58dd25ac718ec37b8ad0b363bdc63b0c639199098b59ae66e1674b166c9166f711e59859b0d72265934f25a24d6640496b1c50932b37bd0d7a29f2d1264cc96accb763b0da31f)
(b 166
(b 167
(k 0x2ccf316669b2c6388912e93598d3126c36b8d73dcb2b4d9634d834329e286913f84b6aa972cde6494aa90159a1c92afcae9317ba5d26142c718f5aafc26686b365af452de6498f31e6262fd49acc33a8634cc33269e89aa8c30fa89a38d32b22fd273760a26d1)
(k 0x2c255ecb3724a8927e262db93c045e8d32fdb645459d5cc5a7c55ed3672af319bb2c968b3182a12cf5b14b4f939652af2d17abf12d508c1abb1c92965b4915a8accb39474699b4c8b6b0496c85a2d39bbcc5ee4e34cdb44d120b55fa94528a58935ea96e22ccbd6bc9c56c4e0249c818db4b0914c859c0d4aad0a14b94b59af4488b352b5de631c9bb4cb312b6b24f5b14a166a5818c726ed314ab346d2c2ce4ed71c61c58e0e29124ef75f98b24f751ae57ce2a559af59743052afc1caceca29464977ad94ba7b451215abf2874f0a5368a5499212ef4307d59d9d4f44b4421e861668749af60250c4c94f3e87dada94608fa17ea5186295667da5b442ce2a1eeb352b245c98e16f155f966bd798c72b7432861f57e2875b59a94123015f87163af59733))
(k 0x32c99c051f17a4659617add8a8dd8fcdc6d863b6c515b7271c218e896dcec7eccc598e17ea5b433762a50c65b6e322e4a18f75e9a2e98fc947e899bf68649ca18bbb45fb33449191eec71b649c4ee535145531a1b4d96142bd11a4dd4a23c65dad7b3b17e23d862f6261868d69d0dba5ac5c9157e89761af4569197e8c36994517b377bd0de6122c33dc6098d4989f6e8d365cdc4ddee25d865045052ec7056ccc4ca852efd4986baa451a3dba3dd96bd12631cbf7e8f369b463f11)))),
⟨(b 147
(k 0x65c59c24add7c31e4b2117ea28acb4d4556c7e959638b969a34698519b57253d62514a0b4d6ad7928751635cc9465b4c52d6cba85ad044bd664a565a6d791d0c9094934e522cc4594b4cd5c5dad6631328a89859d4a6d1aeacda45c90746d8c6096340818c1c69a96ef4b28a41d622fc83a054b4f92863d3ca78b980d26521ae5654b25282d991c3cba888b1e5234cb89a75d1fb4517e578bf0afa2accb1b4e862c4b91a6b5758b4d858f071a683852acc51b5e8b0f9290729a5760ed311a6b8b12865b564b0a8ca1ad60f2591892c1c4c60ec790cecbf9733173b5c865acc4c566bf1965060e41e76b10d39dae5ae35c24a8f2776f58b1c4ed62bf1d2b94a8fd13b5da4ab3282889758e97f9290128a4c60299a7afca0b4d6b1f)
(b 131
(k 0x59b6457cec23d1641d121fd6641e42c721e35e4e41e761333b488a3a5e06bf17eb515a598d3a389716594b4cb1d163615a98cee262cc8d8b1a34b1a5e0f6b0ada3856c9e075b16bb1d2c50d4a2944b93152dc60e2b458ace1a2c6433b2c62e5670f92aec5159e938a5afd2d1255fcee3646c5655abf236b525abb898b359463b273b87be4879311aebf23699ab8bb0b35dc948194389cc69216c6b9728b226cf143818d389aee5a0b35dd2cd728703177135ac04898b92fc9891363d5d161565da945fc4d219692115b90b1cbb6c87b40c5fc4d6ad5)
(b 155
(k 0x14549c69ae31d21f2d18e4842cd5f1b988d38e9271a71d4b435eaa276b569c8e86cb0b32d5ae2d6f234cc71a6b30b93396767468c7aa86bc3e6240d0f1a73b14ad70ee34d66b5a18d72b73b12a35e361af4f116fd9de5c9082d75bd7d3e371d1459d8a0b5ca5a969f0f0c9658acd6d3b11e5ce821f5676b6b99b4ee432717e43c81ced4a53c0c30352dc460d555a2af592365161f4f11e2cedf3b2d7276bd0d6248453e3a1426dad8b39d98f17e50da70387a9423e064f546c92061669358a6228cc114a24d6771a1ab57725058dce4a4858e31c8192628d76b34855a43c49d625b29f1d0b1b59fc598a988fa0d3c3ac9ca1ced62a36b8a117eaf4942a6d7a7c7459972588bf127635d8b334d97435a9cb1f)
(b 159
(k 0x32cc11f22e45255f633a90142a641653253c7ccecea4ee86b11ca52498c043a93b63be4bb1cad5a9858b5c80c4c67ed62ec5dc4e072d17644e06d90b1818b1177133acee86ad29e4b4a7ab5633a8b142b24929251a622e4b4915380cb6fe49472c9c8b24e2ef4b92cb41f456f3cb3e0e4b3b58901172ad6a834ece2ed5b031fa5dc928ad3573f36d2456ced726ba2e86a5)
(b 167
(k 0xb11faad29e15b6b4aacc5f8995c8cf126ad0feb929225e5ab117e28d722931d4ec5251727589d6a62bc16d562cd46990c77c89949ab4968adb989723a8ba9932b14a92d18f1b11b58ae4ab8e59694725676ada1b5c1aed310169d5e624073e60c475a753818d311480a36c651cbad04474a3a84b663dafbb13bba9312eb1d23ad7ddd4c659016b83dc051d5f8d71af1d699d69e11bab82863757b1cc71617eaf125968d32262ed674d1a75398c0444626d5b996f14f50ae49d975a7afc8184baed7e50566710cb919ae40480aed662536520632ec65a5d3255157e3f43692351a85a71b13b5c8cb196b91725dacc50b4c7a1c449a44bad3c69a0465a540d6bd4c53dae35cb97c8fd2ca5146e269657eafd2648daa24c52d27711674710e4ee8b135dab686b5)
(k 0x5ccab90d9e89992b2cf912317f572d63649c2c4db570af60bdd2d12624e4a24e4689ad6024245ac4c989659d8b37b9012af235ac6d9649c98c4df343)))))),
(b 157
(b 116
(k 0x1452f32d2831f2da5b6be96ca41974b5a963528371970d2d3214a6da43452cb4b3c845993b528f368ca6bea128a3746edb6529092d0a5bd9fccb98abc58a2a57e425246dda6523f68a51454d0cad98da7839a2de42ed87499692b182146436ba56b1a092d5066327276264b6da652586826244be165ac72964868a3f490d2e62e1)
(b 176
(k 0x2ec958f3a4a3c8a8731fd86bf2562ff0a98abc518bb5f915598b3c89439893e167159e9412522feeb7924e8acf68a771fa225662fcfe0d73bc9d76295430a559b54b88b8e1566af15e7f21a1aab3c28c998c568a8731251e622e3159e95f2a2a110a325666257f270d634566af0ae15e2ac7c29414ac7e8a1418fd5f97163e148acf6ea9716622b479d8b36352b292e593a4222b670fd508c959d9662b732e564addc4bb8b316741a2cadaa52c47eff451934f14b3b1123455ed7af94115a6498256d4b711861627db4883046c6afe8a29452ac566d72e2a08b32f377accae4f25)
(k 0x37486cf4868d7638d75bdd46b88f939275f86b9a4195af5f63c94d2892acebe14b251ae3993d142a91f268b33e8d29f48fb1d6a4ad4a24ab305ac756d2c196b3998afd164a32c59d1459ced319090d28a65e4377958b30a5939270cb4592dc4af8af9d86912e61d1eb10cea593b5c374b6d16ee28ab3266dd93cae82c928a4eca2c9c9dc94494a2c9dae49ca2c3657412563564b4b5f84f4ef27297212761928f2d39f93c95ba4846b95190adca0a565a676326972563b6cba96d2cca0b5e8a515c2524b18c995cf495cc64e2d45168ead16e25e8ad7145608a1d968f332922b68b278a9410fb658f91527b5f2be2932724f1f2bf4bc6b04324b3d064e5b46fd7ca59ddc43a8c16f95f6893b52d8c8f91f11f9da4ebe53cabad33b63b5ca29279dcae4afd1fa2fc5fd763e504a0cae1a2fe42e5)))
(k 0x98c7c97b5447cb19092152b746a88d162d7a184b56eb18f9278a86ab948c8bf7b8b15cc7e56e92ea34450d5aa53045ccadfa2aeaf17299276b116da793395a95ba2c4345762c57e4ac5ad0dbaf71a235cd78bbb3cae4e2bc1134552afe862832b28a2cea157b45ab2d24e167632dc6b93158afe8628447cb5166bb6aa1c47daa5291b6babda24ec68d0c96c9e56fd7483eac4c78b147ae42d2bba1895b55731914a57c58c9c5bb545dd0d5a23c49d7daefd1aa256fd14b95ec54227635ebe7d1aa28256e77273e92b50bf71a2775f1435abf6ae53d2b2be57e8635cd511ddcafd848a9ab4ba2afca58c9af8a516b2b6a94b2eed71828f0bb895af69a18a518229458e83b9329491af43bbda64edd179589271933f50d4b2c8cb961b6cfcb0cec95d2c6bd7c6bd0eae30444ac4df28232f6158b5d1e162c950b1db725))⟩⟩⟩⟩

private theorem closedAll :
    ClosedState 279 (0x60000288000000000000000000000000000000, 0x40000000000000000000000000000000028ca100400000000000000000000000000000) ∧
    ClosedState 279 (0x60010200400000000000000000000000000000, 0x40000000000000000000000000000000028cb100080000000000000000000000000000) ∧
    ClosedState 279 (0x61000200400000000000000000000000000000, 0x40000000000000000000000000000000028db100000000000000000000000000000000) ∧
    ClosedState 279 (0x60400200400000000000000000000000000000, 0x40000000000000000000000000000000038db100000000000000000000000000000000) ∧
    ClosedState 279 (0x60001280020000000000000000000000000000, 0x40000000000000000000000000000000028ca108400000000000000000000000000000) :=
⟨(b 112
(b 132
worker0.2.2.1
(b 140
worker0.2.1.1
worker3.2.1.1))
(b 116
(b 166
worker2.2.1.2.1
(b 154
worker1.2.2.2.2
(b 160
worker1.2.2.1
worker1.1.1.1)))
(b 120
worker1.1.2.1
(b 124
worker3.1.2.2.1
(b 132
worker3.1.1.2
(b 140
worker1.1.2.2.2
worker1.1.1.2.2)))))),
(b 103
(b 147
worker0.1.2.2.2
(b 131
worker1.2.2.2.1
(b 163
worker2.2.2.2.1
worker1.1.1.2.1)))
(b 163
(b 99
worker3.2.1.2.2
worker2.1.2.2.2)
(b 175
(b 91
worker2.2.1.2.2
worker2.1.1.2.1)
(b 157
worker3.1.2.2.2
(b 181
worker0.2.1.2.2
(b 121
worker3.2.2.2.1
worker2.1.1.1)))))),
(b 163
(b 116
worker1.2.1.1
(b 110
worker2.2.2.2.2
(b 122
worker1.2.1.2.2
worker0.1.1.2.1)))
(b 127
(b 116
worker2.1.2.1
(b 98
worker2.2.1.1
worker2.1.2.2.1))
(b 155
worker3.2.2.2.2
(b 123
worker3.2.2.1
(b 119
worker3.2.1.2.1
(b 115
worker1.2.1.2.1
worker0.1.2.1)))))),
(b 124
worker0.2.1.2.1
(b 164
worker0.1.1.1
(b 152
worker0.1.2.2.1
(b 120
worker0.2.2.2.1
(b 112
worker0.2.2.2.2
(b 160
worker1.1.2.2.1
worker2.1.1.2.2)))))),
(b 106
(b 163
worker2.2.2.1
worker0.1.1.2.2)
(b 98
worker3.1.2.1
worker3.1.1.1))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4.result
