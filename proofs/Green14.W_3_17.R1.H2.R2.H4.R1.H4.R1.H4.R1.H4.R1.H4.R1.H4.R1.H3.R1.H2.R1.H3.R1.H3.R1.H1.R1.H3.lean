import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3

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

private def cellTable : Nat := 0x209007fbf9fafc7dbe9f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572ad54a853a994aa451a813e9e4ea71369a4c25d269248a3d1c8d4421d0c8441a08fa7c3d9e8f2783b9d4e672389c0de6e369b0d66933998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f870361a0c8602c11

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
private theorem worker0 : (((ClosedState 279 (0x2040040180040000000000000000000000000000, 0x40000000000000000000000008020286001a4050002000000000000000000000000000) ∧
(ClosedState 279 (0x800040240180000000000000000000000000000000, 0x40000000000000000000000000022222021a0040800000000000000000000000000000) ∧
ClosedState 279 (0x40000240040180000000000000000000000000000000, 0x40000000000000000000000000021284001a4050800000000000000000000000000000))) ∧
((ClosedState 279 (0x800002040040180000000400000000000000000000000, 0x40000000000000000000000000020206001a0050000000000000000000000000000000) ∧
ClosedState 279 (0x800002040040190000000000000000000000000000000, 0x40000000000000000000000000020206001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0xa040040180000000000000000000000000000000, 0x40000000000000000000000008020202001a0040002000000000000000000000000000) ∧
ClosedState 279 (0x240040180800000000000000000000000000000, 0x40000000000000000000000000025204001a0040000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x800010042040180000000000000000000000000000000, 0x4000000000000000000000000002c222001a0040000000000000000000000000000000) ∧
ClosedState 279 (0x800002040040180000000000000000000000000000000, 0x40000000000000000000000000020206001a0050042000400000000000000000000000)) ∧
(ClosedState 279 (0x200042040180000000000000000000000000000000, 0x400000000000000000000000080282a2001a0040000000000000000000000000000000) ∧
ClosedState 279 (0x800002440040180000000000000000000000000000000, 0x40000000000000000000000000020202001a0040000000000000000000000000000000))) ∧
((ClosedState 279 (0x2840040180002000000000000000000000000000, 0x40000000000000000000000008020202001a0040000000000000000000000000000000) ∧
ClosedState 279 (0x800080040240180000000000000000000000000000000, 0x4000000000000000000000000002a222021a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000400401a0000000000200000000000000000000, 0x40000000000000000000000000020222021a0042020202000000000000000000000000) ∧
ClosedState 279 (0x800001042040180000000000000000000000000000000, 0x4000000000000000000000000002c322001a0040000000000000000000000000000000))))) :=
⟨⟨⟨(b 189
(b 167
(b 113
(k 0xe74f47cbf3cc0de9d6390e2a8fac505d399e65f9164788d53c8f37b3c478fa1eaa3399b25f90eed)
(b 105
(k 0xe553ca33b4d121c20487518e634b14f3)
(b 81
(k 0x8f5e53d204b50769d46f205464396ac517ea282da3c81518ee8a96a63d3c43d0b51b74f32cd25051bb57e8a9156e9e692966494c7374de8b)
(k 0x63a2c3d97e479ba3746f3ccbf45c546796a4391b7e8a7a3da228dba63))))
(b 155
(b 188
(k 0xf31d53d1e67eaa7074dc7f8d2c527a798de479067e95ecf0e65095e2dec53cd25838529cc6921c20ce6c71133b9b234c540f3433babe9ef5)
(k 0x314f537489a0e7aa166eca4fd226859ea79a765797e629bb0d0a7cfcc785a96869faff0a79e6267a892bd616d9))
(b 146
(b 95
(k 0x6f17636f53752b14f4164257a8a8abb4fb2cc2027a9ff4f95a26599ba8d07dc865624a763c9caad0e57da2687a167f9fa81)
(k 0x255ea6e902c7046cbaf522d3a769024895a832cca11acbf11b3f4fb3b53aaf11b7a9f622d39224af2357e3d5baa3))
(b 170
(k 0xbf8a9dc9121ccf1ac34506399e6a31ea2d90e7292267820e5acf7fa3c2459e729ea43abc40a0a2170d419fe3495e398399a4af9283490cb51ccff08d3babde6c7)
(k 0x3995ef3274ef204fd3fc859461468b20caf8db14869de63a4a7e8459dc5b7997e40846d5ea7906cf41c812b5fe29f0b3452b4842bde6fd435dadf)))))
(b 199
(b 160
(b 167
(k 0x7cc550d4bcf547c1ce8a509024a868ab4a121cbfaa95e17f45284d180874a2df30b)
(b 158
(k 0x366b67c9fe792851f051c364e8fa2421cd2a50f98898e90a2a79841cb545485fb2b10e7c97e8a8de6b9864194208340cad5b0b)
(k 0x2031b434a330d0b4b52112fa7c144e5469698690bf425a8f30c832bd397ea2a156af20cd131e02df)))
(b 196
(b 170
(b 88
(k 0x51aac771b2a79d2a09fe34842e2aad55a0c9cb0cbf)
(k 0x6cab4cf1d54115aa08ea7a855d148da79529d1ae578e6bf1a41562a639b2a2848ca4ab578d25491edd252578d2639fe50986e90a34595e618d2f3))
(k 0x1010af869fa55b7cf504be2b11485ea40b643e62263a428a8c711555a0c8714c8f2bcbf35e02106ff2bcc32ac8f7e9e6e9))
(b 151
(k 0x106693d5c7133a50f1069095e71be5153cc435ca2ad152bcf58594a349b20aa85ab6592946989bec4581cdca9db3e1e8a81ccaaad2d4f918c7cabe16f7)
(b 88
(k 0x3dce943cfb50ccf37c44da2679f73b0fd87851c34cf43df661b943fd5a6c83bab5f66386cc86020cf8796cab285ef0b)
(b 79
(b 165
(k 0x8dbdce31eac30775859e7ac54af)
(b 214
(k 0x1f274c351b0a31dd5a4ac2c15b4533e2aff2a511)
(k 0xfb22a7e9f63ac4d0f4dcf915e7db3cf70fd3dcaa72a36c502864b13718a17d9ee286367cbd415ebf7e9f27b87bc2d114551b3e58a8fcf45f91346cc543dfa889d2236c57b95373)))
(b 205
(k 0xe97f8ea8d9ee3912c2fdee719064e9e63b956ad3947b9e61ee9d5794241b3c4bdee749be8d9f2799cac5)
(b 184
k0
(b 214
(k 0x1116ca16f53fcf947c690774e9465151e79ab446d0b7ba3e6c9f60a385bdc771a47db64e35688aa16f7047c2d1b4595efb285053659e3ed230d23c9ee7990e50c6ce53e5ea5d)
(k 0xe57ba1e34b14fb3641be8f2949528ca623d423fcfb3dd5e1fe7dc9506cf2c68d8f2ada2a509ca7c9e6f5)))))))))
(b 184
(b 89
(b 76
(k 0x6dbec2cdc6779fe63a2a95902276731d5f72543c296fd719f68ab741433b1e871bfcf93999ae9)
(b 84
(k 0xed114cf374fd3645935cb341cf5016b649643ab416da27e82e45b2b3f4496c9ba81)
(b 68
(k 0xef40aad4247864f9374d9054e6afb1a25cc0511414ff3f502678eb2b0559d53a469d22a8fa31c0829d2b6a650bec7d3fd033b)
(k 0x29e469ba7113f74a5a8aa4e7da04651f4752e49113a859da4093f27481568fa8792a49))))
(b 209
(b 95
(k 0x2b5f6593f50b404ed30c9521e56a9436516688ee5798679)
(b 113
(k 0x3b47b22c910639dd163f556398f27a9226e9d43f5e63997e6d9ba8d)
(b 107
(k 0x3f5a28095639afc9125411a59958f28092a56bccdd)
(k 0x1d252a2cb51b20f2fd1567eafc773cca53a5166eb8c1ad3e4e92a11ae91cc952748d92a3c86f94c711bc9552bcc8145b1cd704aaad027a91a799d2c3))))
(b 79
(b 185
(k 0x71a34f93a5073bc69204ed37423cea469023483a902591a556fb24ab8a56a593a6ea82f5097a2cee8d8e67f96a76986f3)
(b 191
(k 0x92a94c31e6732d44d4f37191e49586a135c4593a469595091eaf)
(k 0x61a4f0d444a33cd1b23cfd07dc94b5949b6ba88b2bdfa77b1c57852abcc328ca18686cabdfb39079a847386a7aa0842f029cc3445bf64ae3)))
(b 69
(k 0x15ad9204fd46cf533cdd0a6508e679a0aa31297996a4e902479fa3989fa72e946e0a6eb1c7e9394fd1b829b63597e838e61a50720542e303bcb234a85b2274e95592221c9d23d5d7e9e6c3)
(b 59
(k 0x4147328c6b38c409e6478a635a841cd11a0a1a749e6c3080aacea24280cad1a76abc2fc72768ab409e63498e235bb1508d2556a359560d6ab36479508871e4911fe6ca355e1c6fd3a4f53658759)
(k 0xef0d79a0e55becdf364e32cced115519c6bf12b459424e91a56ba40eafb57a6a71a0add))))))
(b 174
(b 89
(k 0x22b0b11e7d95a71a37413b4691fa3291e4ad028395b25122c5096c2da27e98e6c82ca048931e563e8d2e9)
(b 209
(k 0x736cab46937c33d4a8fced073b41055a679ea718ab80c2c4e5ea629e687a0283c6c43d468d846abc812b5f6235d32b)
(b 79
(k 0x205b2c33a4fd087bce52ba9b6c7092abdfa8694339142e32168dad6409e69298e7e9d2f70db42da26c9c6639e68d88b23cab6789cca5413cdeb15)
(b 69
(k 0x1e674a72c71ccd728482942e34948da4a2b4a93cd1b9a9ea50bdc810a32994210185b44fd479567198f2d095b651a6292240956c3)
(b 59
(k 0x2bd7e7998a40c9c2fdee9cc8c4e5ea9e98b1b2727498f2b08f2ea7a409e676c5416abf9d9e676902928af286163ece931cf343e5759)
(k 0x55c2d254ac4ad1a52952e90c72add2719eec5043e56a54595e3f942f3))))))
(b 89
(b 160
(k 0x1b2ad5d4f91a4dd0e9ada166fbf51b39507)
(k 0x5053b4152b0c5558ab56a0f0b11210b74aad022e91a678d28dc041a556a79868fa36839ca95be42c9ca3499e8da861caab2b48f495412460efb102958d243d0b3959e23eab3655a1ca9d3760efd))
(b 79
(b 167
(k 0x18a568d28799f4b0dd769f28799f3b0e976a9428f1f3ce1a7ea1e61b94314adaa9f26399e8792a15f892adbb0b1e67ea4a8399f1b)
(k 0x61a0ea13ccc7454693b455a2a349da61be4d946c494ab46d8e718ed3655e6bbf417346cae1a55a361ca772ad2b46e0efb))
(b 69
(b 125
(k 0x8398ae51a48d3645991e5192b41c813b50efd)
(b 107
(k 0x10b3f4e2528f28b23c912248702314d4545c145690e730ed6c99ea1)
(k 0x80c2d0743d053ed1b1fa20efb37e6a39a1e3ed1b82b1c33e16509026291b2860ee320213e319e6359567123cfb9aa3614e4a10fa2ad52d39868a3cfd6b8729ad42f7)))
(b 209
(b 49
(k 0x954acb31a4414cf7da167ba34395ee858d255ab487a5680c1c4e5ee1a60283a36ed)
(k 0x39a8d051e50746d0b0df7ea0a7dcac5d5ee349870f1da7db6c3b51b389f66f92255c0419ef71a61e7d9b68da0e3ccfb3f6568088f28cf33dd017695647))
(b 59
(k 0x7eb65154dd1b1a4a115eab0b59abdc959fac326a799ba7c9faed079abd373b8ad1a481558fd6c81ee6ab528cdd21c811acd77b843bf4d9394696183cdef35454af0e9509a27e9e6a3375db59)
(k 0x79cac42dee3b8d2cf0fb3ce9e6eab4b30ab74946375eec50f76293a6e9e707095be501748891a4e542c2a66a50a1deeed)))))))))),
⟨(b 124
(b 105
(b 179
(k 0x29e632b4a2d245f4342b647074dc7b06597a664b93585a3621c9d23e3af509e438ca08997994be4591f01)
(k 0x48bbd3110132a66488ae123354755577831a448d1a44b4ba3c77a628ca8a2328719e3a48a7412f2d1548d2b96a8e94a3d819d12b54e92d43545464bd294ef20243c74cb17))
(b 112
(b 73
(k 0x44afd352750520476a0a83a6a5f9de8f21677a0f09)
(k 0x10ba8b751735a5c9d42415c7b4d88e22c4b1ec3b5551e43c145f09d4d86f5151e0f68f20e9b8483768a84a6c258f61da3e0a4b88b2fc29e8b45dda7a9636ea0291a1a971167aa0e4dc262a53))
(b 108
(k 0x1352b8f24794c06e7b27c4321c4f8286e9dd091e487464c63583ecd68f4992f1d0ef276668ca2e869358484dc144325c8722d151ad456ec3c8a83dc54b523c973ec87298d623d2701)
(b 111
(k 0x4250523277a2e868538492e4e935455bb0f085afca6849864260aaa92e25d098a92635be445d2635876238ee4e92e408be21697a2a9925e1301)
(b 114
(k 0xeeb51ec873f48b08f31a0a4e90e80a7c14e02970be40a1e46c875f93a11b4494c8f17e0293)
(k 0x27a4c4389f05514f545480a2a3186649a7c9711e4990e24cbf25d094560235a641dd3545602319364ba8a19a1e9c87b175014549726c337c926202934150e9d))))))
(b 114
(b 105
(b 160
(k 0x57554653a50b11288a6a51b15013c4812167488952c8139426e4d44c2c7962a673127456a6610f5528d3a4f8f63481a5128718c6f1ac791ec8f629031d)
(b 166
(k 0x11b42cff12d7f8a23289531ca31948f2b63a4eccc693c41e51e26234a4d1d4491d24d193c4fac50698da9678a16475192b4690ed153d897c6ce53c61b09)
(b 178
(k 0x5542061656ccd0346c650fa10b3ecc512408f27fb149d2064695a9d90309)
(k 0x1ca80c250b4cce9080c7d19436127fa06ad2aa478ca1489a358be1f61210309224a54cc1f48120c2dde294f125c204828d90e3dc74278be518cb3123640c261ac5))))
(b 97
(b 189
(b 130
(k 0xa3a5a7711e26a0286c6c359da8692e88a32c3073204ba3d4ed358359d48143912a3)
(b 166
(k 0x46c2530b46c8747d3c3d8ce619fa7793a5146b1ca8d9448947ccc8d9123e8b2518f2788d2bf20672a16dd)
(k 0xe51a45fa6e4f84fc64d634a3647b3d01051c0d3e3492780a6e88a1623e99d0e0a137a39ec6940636ed)))
(b 175
(k 0x53c4489a94c8f988d64bafcf113146d2744af278b14fb)
(k 0x20f3115986a228fa626ea3283b14cf20a81a1a78bd42fc9f769de6e902348894bd2346cff7a9e29509bb751947c6946d9e2951b49e0e74886c0ccf4650b47d0746d8b0f)))
(b 81
(b 217
(b 189
(k 0x14667c3442c8f6790f42d8aef0ad51a3e72b7411e5b17cc31bec20955fc6c6f25ce5a790b8c9baf507aa5487518339ac7b30d2e2b49728cef21d1eed)
(k 0xcea30fc25aad47a1a9e90e6196c4351151a327e90e6f0ce4f90e17e7b19cc316d460dc6f47cc43d4694aa1a87a0e6e81ea24712544d3946b1a55a97))
(b 209
(b 85
(k 0xf143c4f116479ea791a4225464ba76849be34ab413a5d769ba5e8475da8588dea95)
(k 0x15a9727c3d4a24f91a8f19c7a92e3b946330954b87e56876cecce4f8ed1bd1f6d15a4592e3788e4a8d21f8ee5e93f3d084a2cbf2d4971f946212a343c77235392d4a70d))
(k 0x1da9395a5b3fd390fd8791e43a9263851c34f523e724fcc47ac2410f0d629ea8f886a8c7b3bdda28cfd6ec7467a0e4a9ea8481a5ba98a5ca34255a1ea3da3f6125c812167ab763b15)))
(b 73
(b 185
(k 0x41d5acf3fcf53b425d5576a1f313c5091294797e4ba3e6ec744c57e8e9e20817fdad3b5752e20f3b46e1301)
(b 99
k0
(b 177
(k 0xc583c9cf5204ed3748fa0e87a022032d4398f310f5a3c243b9ba252ed31509404ef254ad479031d)
(k 0x839fe77ab442e4f0143d1937430d0e8785fa3e028ccc446e0e6295a7aac677843b3cf523d0780c24203093756a47876ced0b2257f1d))))
(b 177
(b 85
(k 0x9ea0e2c6ad6ec9cf5404813b407c674593e2b90e2389f310ed3b81dbb54628c8f7790e146ef6e89f1d23a7792a4389e9b90309)
(k 0x9ccc4a68711e2986643ad50937443056c1e4e42ccf3d5075544bdba332966280a128b))
(b 185
(b 49
(k 0x7aa0e76a3a749ac224955193a216dd1a4bf404f14b9ec25d5a808d221693ab5ba7e8ca7493a8b)
(k 0x7aa54a53c4ed42c0a3b0bd4ed3dc74040c043646a5c6f3d56a5594615a8081c6ec34ed3d5164793104bc2caa3d61234ab4ed2768d9daa69e2aec04f653))
(k 0x294ed41d1b1ac79012b193dbd612212a583a3e76ce43758a8f8529ee0f0f11e28c76a0e84afcab3d8f541c4f3745545ab42fe624593a6283dad4f52ac8741e1301)))))))
(b 164
(b 160
(b 99
(k 0x28a954045dc6ca14dd2f45486d3ce90756295274c2c176a53c9268a8c51d49d4a94317)
(b 84
(k 0x4743f5764aa16a340c07326ec31d8ba06b911db389bc749d53ca18ba06a91397a86fc354f1d443cdd313152923a9ca762e74a06a5)
(k 0x22f454554a952ac8aa1aa12d41d5375294214a952849d8b9331d)))
(b 166
(b 79
(k 0x45d57314bc8725243d5428e2a84a845ccc55296aa2a2a5093a586131d)
(k 0x1098e9e49d14214a691e52a4893a5190b234652ed3c2557e5097a8488e97b1b52956d30e23c90e13b2d445429489780896afca14a5454bd3723c516c24ec5e3a93))
(b 142
(k 0x2751d315294150f4243154a5f92e5594301052a223b956bb6284baed155fa130d)
(b 130
(k 0xb92950f2ad052d47913d8ea4288a2ea114a12a4b2052e478d627a8d1e51d5085aa34ab2fd27011435281ed46bb1acc32d49ea843b9465fa4d1a5585daaca10955d942812945193a52a4d2f0d)
(k 0x1f30d4151d0a38ec5c475428bc2412e8fa7a1301)))))
(b 99
(b 174
(b 185
(k 0xb3a36f92464098a8ba360ad91dad1ba7c050b5844263299891a648d254691e54b296ada7bd427709808997ca164593b42d5b07)
(b 209
(k 0x8d5d92aa32a50720e3d50714f7aa0f0b4ece6ad09983a3e98a326997a11796d2d0953deaa1)
(b 121
(k 0x12ac5264e940485a364cc74ad15a408fa328d21a669478ee1013e94c8f1dd332d)
(k 0x2a423e0e8ea7aad34cbd30c5fa3a54a1e93404b2a3269a0274862c8d39404a91098086b4c9263d57a4894654d95551de83a167a8f2ad96856932ef4051b34e3aa1))))
(b 105
(k 0x81264ef11956a7a86c7c72a1a4ca1652b143be3a2b439a7a7246d0b8cbd445d4a7ca464c8f240a3707)
(k 0x99294a341cf50a6479461df1d4e50d254f6ad2ce8683dcee0e4a9ea13b67aad37224a580a3a6e92751cdd4dd0d404b1a66f547c0f73b7cc1d5b15)))
(b 179
(b 105
(k 0x53d1928a9ec7c18c7b56c048f98b0d11985a66b9a96a7a1af50893e4591e4634f6962b47b0ad81902891e4999d8ad62d4b445334ed4b07)
(b 112
(k 0xef3d9170541d0104d5de7b1bd0d5a9464390a05d83a6e85cd516531027a8898388f8a8de8298c0f6374d9124a8be037a29ed1e73)
(k 0x3e62aa318c732e48ca6e1377ca6d3921da686a022027ccd47383aa42554a4d91e4c867c65377ca0e14a77808774150eb5)))
(b 180
(k 0x12928cf50ad7a91e9890269ccd6b12ac50699e5765a93654a021768f4554556afce9)
(k 0x809eab51127ca3e5687cdcc8983d2c2a4ad429428097341d6b3b15383a76808bf2d4e97ca3a1cd1953cbf4746f3a64699))))))),
(b 109
(b 155
(b 166
(b 196
(k 0x4c697451aca2c05033bc81a9ac9aa23654d9f8a3554f353499a5c64a0a0650636b1a92144ad9faa31d)
(k 0x48d0d4dd4146d310958d95a89c64fd1198ac0452e369ba62a6a46aa9de80a1a22d0304645c6c4ac4cc32b6333927e91a065cd2353d138d9231d))
(k 0x4ac57846c15232b51352dde8a9d2d915a15b2b809d281a2a69aacc50913c842d33374ad1f80a6656bf442d1345d3b9ca3e91a668e95a628545e7274e4e93ed3f95a070d))
(b 143
(b 166
(k 0x14558c4c912698a7c6511a5cac2971195a3259a4b392722eb4124a9acae32999e70340448e020795ed2d3748c899c9a715)
(k 0xbb21a7990f7ea3ad3344c54551f4641524cce5014cda293a061fa952949915c7728d015dbb4d9))
(b 185
(k 0x23a879f6819eb1113540dda669eb3943437e7a408e73d69e5189a956df76c049c9e6879a21019db3d03749b2254d9404ad7ac6437e0251a964a8296ed6fa0ca334e7261a1e7da36fd)
(b 125
(k 0x464e9255033bcfd1ce7d9b23ca3681cac7aa3277c74232a5679df0f1197a9a689a4a6f83ca95d287a3a7d9b243dde3b4d34ac892555f43dfb39)
(b 113
(k 0x4743ed76259da59c04f515a4ae02489eafd0e767a620775d946489f65d3b6027ad4437cfb8884adce5d3b6020f2b34aced40dfb39)
(k 0x4ccac1332b77b64d33b4cf3d476a330312a468928d922959061a2ad175122ecfd3d4d93bc41ba4f23ec91344f543c43dde48b64cf0bb4bba53339))))))
(b 89
(b 196
(b 158
(k 0x18e29e56bb4b3314d796855bb673110ad264c725cc52ae1b215144f50d568479672d514c373a4afd38c9ba1ea885195765909c701)
(b 130
(k 0x8e9aaf5)
(b 88
(k 0x17b2140d27405393f4d520256a26869ae93a065e9cefb0ab2b5de7ea1ae3)
(b 95
(k 0x79174cf14451a34951724b9225e9a423ab3719b287a4a738e33556a99047642d97a9de7399e689faad)
(k 0x2bce3354112af71956639aa5e8639acd540c69bee4a653b4e7057c75c656a72879aa16671bd45139c44a34175467d9c6ad99850b64ab40cd52b64a73)))))
(b 175
(k 0x91364894ec1b31d39e8268a765699e8f42c46deb2509957a3a769ae4495a9dc5c559aac5045ed6ed44d3b4c9b25590f859c6e9)
(b 189
(k 0x3b423dda8b98b4b3ecf514f40ce34c5ea679a69ec6d2519e7a8ef0b171bd66631e4a7698b0b)
(b 203
(b 160
(k 0x31edb15434345418a9ce7ea220d33b1e4ad8bb7cb088fd2e6685a2f030995c96244a6e558b3c45214349950890d2d1345d5ae9)
(k 0x3f4cf4f46993289af69da1662c351f13d90a4a8b9fa68a1a67bbc3f5328f95a204e96798ae72365a96642d1b264c553cad435c64cd2543606f5))
(k 0xd51ce769eb114944c9c6ef1ea69a6e6299e6ba7a76c848a9d2889f66c9de718ab364cf3d6421ce88ba4fb4c4f511374c84ef21a77b8ee2ad063cc5ce749a690a6e888c74b5214f50d45c8134ddf0f)))))
(b 99
(b 165
(b 131
(k 0x4ac1767acb6566fc853d4951d434fd43c95c64f7)
(k 0x34d7b2195a3ad54050f43486835c34f552daa8a986912b4f70df8ca2a2b4f730d0f286427e96686b3c25a69568699332146546285196186940d1b264cf2b5eebb))
(b 158
(b 175
(k 0x1ee9db7d3d3b50d42d2b1565da7aa3)
(k 0x52b7e726bc642b59f0d30c8ca22908a31e4ad30cc59cc4c4b546b18d11e5154346b2b45d8f6358f2a321c1e50ec39cbb4296c776a7a929860bb9c99e629672d30e322b43b1dc6b869af2b))
(b 130
(k 0x7a912b12cd0f0f54495656a660ad2ab44bb3f421d4b4a912f531c9933e163f51733ca7a428b99f0103950a726989a5289cc654f4a8f2f52ce36f7)
(b 193
(k 0x11e3590e5696691c642f54258966d53bc1ac8f6990e6395afb091bd4cf34c16b0167a66d60df56b3cc740cd39d91f0a14792a358934e51932a3af535c1f54a55b4e36f7)
(b 186
(k 0x256a32028995a69912fb40cc7454c323a9d95a44a066a855a8d1531cd552a56ed52d1b25a59bd456ad647c8743ca14c5a69b92d77a3a6b8a6dad3b2952380a3652ca1a629c9671b2b5eaf7)
(b 200
(k 0x77c7d2b3f51333c2854a4a95a3cbb48a8d64aa5a86859bdd5a1deb0bde3a95bd47b8cf2edda0795092a6f2ccd34adea2266f3f4b33b55a8f090c2dde869da3be5681)
(k 0x8eb7cef3ecd333c34cad688ad679b2f729a8ca428ea5a06f51c2c508f24ac6deef5)))))))
(b 94
(b 196
(b 158
(k 0xc710d5a9429896259cb5013ec7d87ec351396abc52b0ce30fd73aa29ca428ca022b4bb2146f4c9c6a3)
(b 170
(k 0xad404a31768f49d0331caf0bb4798663b9c8690e5d9a29291ed3)
(b 155
(k 0x15ad945c2958afd40caf11d99a5a6c98e8ca0610eb5284a32bcad47bd41136f58d33255037aa1a5781671db7bd4af6995af3)
(k 0x2d5178da6679bd52716259902999465791e9195a8bb645a5454e5215453315f90bcdea869fb03))))
(b 189
(b 188
(k 0x57bdca367b9d0134c38ee6329e638c6523ca33ce9e2bda61cc8f3cd66f5)
(k 0x14f67a66f74357b6f9ea3de067d98aa548c7a8ad4c4e315a57966f52a6662ed254082569ead4dd1337d253ed1e49d8b0b))
(b 175
(k 0x8bb4d373a51f11945ca5b5af7430a3749f68ac4c22ef738d153eed723028e92cf74892b3d17484a3345ee869f66a9c73b0c53a5ee519aa71a8a92c2c3dd1e1fb2545d6a45a7a629ce3dde71b)
(b 112
(k 0x99ba43ddea8a8cf44dd228db21d31939dbe3dc894652d81dac08f8cb3dee7d8888e6e73bdb271a073b0737aa9e6897681a4a7d90253dd30b)
(b 203
(b 142
(k 0x47a9447a8cc30877a9a2869de2b98aa11eaaf)
(k 0x3669e639fa77a3240a071f4dd0d0994ed4f4ddce91a33130a5205ce4c4ef3de328d873a94a9284a346cdecf236b0a66a7a322068da950b26413542b3224e61125d46d232cc9544d1ef5))
(b 105
(b 224
(k 0x39da2a32cce331ccf34c26646859f6ef1ee4c912918b2f5)
(k 0x749ef192cc1eeef21eb2a294619ee9354e340e32579663308f88a9277879bd5c640cbb21dee5b1196a9de519c6869d25790b46d317b91b3dcef264af38e426f))
(k 0x3553138c295ea8f0f558bdca311e1ee8dbd48f529a662932549666f)))))))
(b 130
(k 0x24c479ea6795a7919421ec7458f632942498d51e50ea50e950849a571b42ced7a9c656a24ab01761e6b21c7723c658d86b43e5691)
(b 88
(k 0x55a25da1d2df2ae263ea6e8f87ba8d9f3b11368876ba5569f8fa819b21ef4f67a3e71c2c3a542908be4a9f6505033cc558dee95185ebb5ab2b)
(b 112
(k 0x7721c693a4a1022ccd46890a32ea9e71a4a79a549592a2e8c26c99e2c92d1145d0b4871ea6c8e681a56909fa1683b43a8cf28f)
(b 136
(k 0x37d25529cd014ad0f2841017ba951649bcc21e5d5294243828dce6f3b487464b34ac933d4f28f)
(b 160
(k 0x1eb0337c954551d05d3f5be1eb2b4cd1381a3c690819a6568ea4e8a9bef3034cad8e559be619463ea02e9)
(k 0x499e47d0398ea56a5a6e5d0ba49a564a88c9671b0896acaccb25048d0c953090b17399a329ca862569f1b272a0a9e999b32b28a268f040cd2d5959c680a3a89a96f3))))))))))⟩⟩,
⟨⟨(b 196
(b 113
(b 165
(b 125
(k 0x2247936c91)
(b 90
(k 0x406367db951355ce93fc1e4ba4f8c6378fe398ea3fce93edb6c7)
(b 83
(k 0x269e49b0949755acf4049118593a5254a0256b943ecba728fa93aae80abe48c34db)
(k 0xe93ed4715fa3ad6a8aa71b4ed574cc2955a63abea590d1cc9b44899a0e79073a2aa6afaa31b164fb224e92b45ccf2c79367a8b244d2c9aff))))
(b 110
(k 0x10aad5ce526d94261bec1fc732695a6d922073599e586fd136638f6399b6294ca508528e64d18522ff)
(b 198
(k 0x296c33a51b404eb55d051dc1f4f2438fe32986f505297d0d2028726c733b9222b487174c72450a50848a8586fb)
(b 209
(k 0x20e2ebf43d4be48936399ba770fac336c74a0215ae52449b7da140e6c7294f533c291650136c9a9187e87e5d13d0136cfa5681ed5acf7d867ab4fd36dd2ff)
(k 0x14efb36c7940416ae53f5f70d0aca1dfac309b5f8e6439227a81e4a64d30dfa6da96ff)))))
(b 105
(b 132
(k 0x3ead4f33bd5d454e90a61d29b1f48f19424e892a8fa328a7e4cd2b50e5fe89a02d924ee514b455363281a56ad917d1e0735cc6c5f52c2fafcfaf5)
(b 165
(k 0xe50d29b2451533c4799eff3440fb514daba5562a98a830d039bd5de4fa22c3)
(k 0x11d505df0d0a7c8e828e8f272a16d90d19ca4e85922678faff04d30d4b7a8cc95a6fa82b9bee1a48a6f2f20e679f6749a24e5273a54b0e5fe72a36a9)))
(b 89
(b 110
(k 0x6d9727e9224321c21d624896c689ba3e922349fc7e8aa3493674a023e83fcd3251dc4343ad49c9b67f8fa7495a72a2a73)
(b 132
(k 0x39bf48b26c9f254a7076279363fc9b4a94e8a9d277ad4db11e7490e514db3acf54152739a2aad)
(b 209
(k 0x4ab1ca713e22d2a0c72ea2c9e39ac4a32023f8e67eacc11c9d23d016d94e7a9fa1417a9fa471fc7723d2ab50854c9b27286d16c8b4d88b214d92f8ff174852cc14a3c77394e6ad)
(k 0x53d048b214a32e4439369491e53a02b53a51520a6897259916759fa2c5b61169b1cd5a80a042d51b7a88ac35297d9d256a032f))))
(b 81
(b 209
(b 95
(k 0x4ed12cca931cb92c4db2949527c09c772555a6d84a89c772e93eb5)
(k 0x279dcf31fcbf36ceb12a5a98659813696a92d4ad1525aa54a74d91c5f0b53b8a63d9165982ce267936c4f27d361fb1336d867d0fd5396a2ccad2d53661ba43cc535a93e2555226c5d5990ac7))
(b 185
(k 0x29d053ecbf474d1444648ee4a95a61bd4db07726e1a2d5924790aa98f56195af3)
(b 217
(k 0x2d4233a43cd5a15279254813e8ad2ccf374a6c2ccf243b0c2a6365990e6d8ba3d90a6cb1c4a90a8d9fe3fde63f4db023438862995ab5649868f)
(b 177
(k 0x1b2b51271191bae9dc5f1e629966c70ffc6aba14a5e799a254a3c4796a7994e5c9523fcc9215669b09b4a91e43966c3)
(k 0x2a4b338c2314c325525c97e5a8759e5669b16a7ea367d9fe8f054c9d4b2cd397e9eac3)))))
(b 177
(b 125
(k 0x867f1fa9b23cdb0462995287)
(b 101
(k 0x21410d0a56a042722c4f17409efd648ee94a367facc4a90e09eb3199522b9e63ccc6254a6b5)
(k 0x2c4a91dc3e95a638ff3648545546718be5ca2c9f0fa4798e11e7f31c6310d153c95a6c99227a9c439c63f88e2993e3d95221c2b8fe331ec6892a534782eb64871a4cf14ceeb5)))
(b 185
(k 0x1dd7e219e663a9c374ee5198e8b36c3ec43869b27a8db63ad416ad9479165185468efb3d4eed10f55f95a6d952061539e4db22ca32b5e6428f315c6f18cef3d4c91dd6a9b)
(b 193
(b 65
(k 0x87444eb27c8f1eca709490e9b5995a4aa2c3fd3653b44db12a869ba23dfa6d98eb5)
(k 0xd1539fa8f1ec8b085afc85599526895a0e9599a4b923dfa1a56a9b1165a9b6718be214a72e4ad2d5361b6d14783ecfd43ad58663))
(k 0xa7165fa72d2c2d5363f93e2f9f4dd15a8f22c16aad679b6459bae908b5181ed2a4f5a9523f93e4790ac7))))))))
(b 178
(b 156
(k 0xa71b12f7d99254a1cf32045396a3187da0487419526b842bcd5f1d0a9abe36b1a8e97a46649b3011de3e89a429beb1a46a59b223d92a11398691e948ee29efb49d5e64a96ad)
(b 188
(k 0x7d8ebcc8e84070eff0fa57a02b9a8af3a9a1ac7484dd0db54992a28a721cdb4888e8fca93ebf429e3a50a02d907ee3d5f54cff2867207eb92bcc7325158e9e6f5)
(b 132
(k 0x1befd127a9b1d3b4851337428666a59fa89a44f512350a0254d3b48d5a6da3ad9)
(k 0x22b5394c4d2f12f8696a54a8a42c8c6890e63861bf626209ba7aa943dd425698e8991d44cc34bca97e9e6909ba7ad2c264d11655d2aa9263a8a89aa63ddba2b513265456c8f33b))))
(b 184
(b 151
(k 0xa520d051e545454af3ec1ccaf7ea52759068a9a27dce44e652828d97e9a2ad099a295e8a9725894adb)
(b 115
(k 0xa0bcd42638f24a95a9cc34871479d99280b64a582859341494a54ce8ea2850d05111cd059cbd40fb6d4d95e7a83eaa4af51ca55550e30c9b20cd94a839b655afd)
(b 88
(k 0x86b6d011e50b3f4d90d97e9223e98ec9)
(k 0x41a72458e657bf4d11b286aa652929a29524850d31cd17789b31cd10a3c6e2a3e9d26395f0d7984be36a7a84a531caf21cad12f5094a5a95e56dcdea0ad4d9cc63344d728c8b1b656a0caf7e9bd01))))
(b 166
(b 188
(b 189
(k 0x83588fd153ccc92bc94a66a299297899e1d454bee69ba2a799bc5ab7457d4aab92fa4a821a66eb318eaba2a57915328c74552b4f)
(k 0xa6cbcf32cd414547e94f7997e266f35950b4454243d54dd141b29fa94825653733fe8a2cca5264a16494121ca4aca7d1454f37515282868a28aa565f39))
(k 0x324568ba3c9428e9662bcc92b6c72f15e5096aa584be1a6f3fd4a8e8af0a129bddcb334dc14f68bdcff5683fd2b4b1fe4ad3cc34dcfb364ddaa96661d37374b350549514266957bd3cc947e3b0b))
(b 190
(b 156
(k 0x28b1d404a13f51b52d2f2bd2711d459a25696a80834994c950a4ef7142a5996167018d95a46d1d93a66f3)
(k 0x67d2d53324d93bd013f45ce768d92246cd1435e67e90d24415b55476668db65920ad6cb24cf40bfcdd0ff6c9a256a427e99e0b37bb64cf3f502979bb0b))
(b 136
(b 180
(k 0xa7bfd373dca2a7a54a6f1d3f4dd1fea7a6e57b6d01)
(b 188
(k 0x9ea9e5d3952f51d014dcdd)
(k 0x2869f0d58dcb2f1ca5095a21aad21ca1529033326451deeb39de40a02a7c8d374ec2e652dae66102b5284730aa56a64a991886d153d0a19c95b4f15a508d24496a529e66f050c356a819dbfd4b)))
(b 202
(k 0x11d434df52d3b3f532ff0b33463a409b27ec2d333751b)
(k 0x479baa9c2c0e6813253b4cdfed910d4950b0af8691e7bcbdf6e51328d834bdd0151dca7e9026ea666f9d21a2a7954871f49b525213f4dd39616c5)))))))),
(b 105
(b 165
(b 156
(k 0x57c75477da1f0d25683a5e9392b87b0ca3a227aa0eed)
(b 136
(k 0xfb3a430dea9590a76a249d44d4b10157a2a4ec6c4adfe8d9870f)
(k 0xa3bb5414bc90a82a8abb2b256a3a8257a453313389a1a989fe2f4c3958d28ea5e474a8cbc2f656aad054d4c636f50429a4f726e36d1)))
(b 198
(b 166
(k 0x8d2248f164711378d80a61942ed6896c9f699872489ca5d04e61a8d398ae489ee5393420c3d29c8f6c89a7b9ca86956bd1225e912a588aa24bd30e560d2b5a247929444a463665)
(k 0x364ab394ae9caa4a424d91202eabe567297a8ad850762d56688224ba878b2976e6a797b2b8694f11523cba569624ccad33245b2fb4dd1b0bd729b2b3a0ef7))
(b 88
(k 0x1567bc8d2142c4de4689b4427ea9c4dde7ba4e7da3a9b93785b6410afb9193f49d0f2fe9ca4e47c8dfe29f23859d2cf1f6b29fe8695642a2a7491e11eff5753785a3b2b27295a4e8590a48deee5)
(b 66
(k 0x49ced7fb3c99bd51d365213454b41c345f67ab9426e83130d97da1a689ee15ecf26cab365fe72c8c3bd56679fe3fdb2729a27b9d30b)
(b 156
(k 0x5369f0b41d0f294f520e7a9db1d)
(k 0x1daab48c9141c6946d13123a7a3683a26d11414da167ba3a0d32342d131b4912151e74b645194a0893994aff579d24793a4061642b3c595fe96a6e90a2682a8e25a8da3d392be3af5))))))
(b 112
(b 101
(b 111
(k 0x1547b1163da16399d47f2249d0f594a4676885d15ca8787d9d49d1fa94ba413d132f1543a6ba87a4e8aa06565d)
(b 87
(k 0xd9154ed1050d20cff274f5043e0ad94a4fd4bcf3959da859334acd951cf34bdea5d)
(b 117
(k 0x20a75224124ea3b9024e9e638d641cb4f44c8f7d9fe7a9a4ed)
(b 93
(k 0xea533944a4a67bab27ea56104f52f5fe3f252771053087a9765e22b2d1ce3a7eb6489839accea7f9ea21e7ab943a5fe7988194cacba69)
(k 0x34cade65d09e9d2040c2528fdda95862a98ee349fe6c9cc55)))))
(b 111
(k 0x893dc29c734593a408c67722a39a8c4093a249673d4e54bd231fa39a2a8096a08645c2cfd1cd0222e5f2b3b4ba59880af50a83)
(b 146
(b 95
(k 0x1fa2e9fcd110cbd29cb1234831065aa1421541414ef95a267e9da7a9cc0ba42bee5689cbc1fd065f895c158520d0145516227055543f5163fd14e6538fc1fdfa3090a81)
(k 0xe6419d276a24bd05f1dd6a256e92f48541a7c5f8959d476a567a9fe7e97449e0a398a65545a8c8d))
(b 141
(k 0xff0692048d4fdfe7b9ca89894cad131a5013950742a3d0d)
(b 156
(k 0x7aa2e528f3b4f71544a51e539da6b8ee799ee13e47a148d3dcf51b55e5f07ea3afb3d4f38691e157a2c2dda73)
(k 0x9fabd4b4346923c4fcbd55e8a2a9e6ed4bc43d0a0774590a39caceb4152342df6256697a8b57b82aa16f549ddadd))))))
(b 147
(b 113
(k 0x17d32ff4bc1f4ab2248d7fb3d5d3cd21216dd07d4c9221e69f3743ccfe914283a9fd8609f3fb8d56fd)
(k 0x8b7ea7c3e932479e64ea02b530cd12441cc9133d1e3b8693f5a26ea942d5fe275862f861a8afd404ed4bd06ab))
(b 84
(b 165
(b 196
(k 0x57cbd6751ce955c3a48f52962692be5e9d287946091afbf55e93bfc0e69b3955e479a259a1418cfe09e91579461d23ea9caf4b4e6c3)
(k 0x13b83bb44bdeb1b405130a4ced9e09157b0d0d72a4268a370f))
(b 198
(k 0x364f73947341417e45a26775788ac6ce641a0a0e653c6e3a2f415e7d9497e3997a829dc07e8953b6656f50f599a6ea5a0e07d6c97a57dce268585e9a54b2bc23d4a29d5e4f946c33a656fd)
(b 88
(k 0x3f66f0b39507166479de51a031304289afd2f5360ee3520c41a3d155389b2fc299fe6c9cd472b)
(b 209
(b 171
(b 196
(k 0x29936af28cd727c832968697a518fc8f4a4294fa5e9d269039abd4a5e93e4191e8508793ce67493a4f91ec3)
(k 0x266ff41c0d99be3e6614e3f1a4d9a3c4d3f13714789a0ea728caf9c97a7fa7f1b1474ce6ea589ca9ca528c8f2be2672c3d0b))
(b 189
(k 0x72abcd120c8f0c657afc3b9b23d53642842abe1a90a2c8591b0e5337aa9677a0e3d5ca47a1e73)
(k 0x6141eaa54da164587fcad1b43ce6909bb054047b9fe42a1a39afc528f543d364f9464582bdfe7acad1b39bac42cef3fd4e4a54a429eed1)))
(b 66
(k 0x52ce5122308e7334ec851fa869da42c4c2fe830142c3f64e999fe1ea6ea2e171d07fc75461dc831f49126cfd30d4e4c90a0a77aca4c304d7a9fa42bfd5f2b)
(k 0x4de36aa9cafd07320ca3594a77e97e688f515929e26769eafd524e582ce50b051a2e0a539ae0fa53a2d067bc7501))))))
(b 175
(b 113
(k 0x79c4c8b48c21a9122dd63f9e6e52fcb54844c9e63f94a1dd6acf07b48906458820ea2f8ee4f22d3212f74a532b33c9146d213b4baab)
(k 0x474432d4530a729b441296ca8d166896ad721a7296a67922a089e3f8a7688a0d154d2d55683))
(b 182
(b 70
(b 196
(b 165
(k 0x1fe61a3c3496a5298694a0a9b0a54d9320ff0d1cc8548abca3)
(b 198
(k 0x3275705fa067257dcc6c8bfad52942962529236b2c2acaa6afac6a5bf4e9)
(k 0x1ff6b48d634ed5f07726ce65aa5255d9457d6baabf553055bfd6a68a1655cef3feca54d657596b3ed575ce520b59dce7654a5592950b82973565632cb5342c17e72559d2619222ac9157dadfb45)))
(k 0xfda5a77453fc3be8b533cd2f09d7294a57aa61eee592831a04730fcaf4bcf3a48814bcf325e79a66af86dcc5adb27b8565b2fd85a7737))
(b 165
(k 0x145344fd4cd3d52457b944355e3ab3c4d9665381d4e68530c89579472b)
(b 209
(k 0x41cd1524dd4353707b5956a6890aa99de3fcaf75a1615efb9487746e0b2b2a68da660af3e9fd5929cd189a162a72f5a56307557a536b5647497a5386f1d4992455f6595bf4f7)
(k 0x7d839ccaf33d054fd49155415fb370226d6752f6561a4752142450a95a7a55abdfa7bcbc12b83a6c559fa83aa851bf4ff6ba6e2fecf395373f49b42d13829ee81))))
(b 109
(k 0x22b29514af95a924899ea7bec5152795a6e85a36a5bfc51516679ca4dcd92f656225372f49d24636f50af46dea85a2a79a4eed)
(b 113
(k 0x91869db594b499a561ea36f5)
(k 0x20c418e69b3d45f23cb127c72834a2c7b27443479c65993e0c68b0dc431cd36a52fc27893b64772450d459ca3b4e6a30c6379ae8a8f64f8be23c11e7313d1a9b2245f20cd2b5)))))))))⟩,
⟨(b 167
(b 178
(b 188
(k 0x5dc3cab284e131c70aa6a4860c3e1a9ca5224a654cd297e9f417735999e692839b858e5c942910b2afca527672f5)
(k 0x4e5ea86cbc2fe1b273f46cac7291395da2a94843abc9b2464adf31c25ed99298a9a832a2529434c1a999b230bb1e4a32867256a1a55a1e70a8e1234763982324c16c92948deb33))
(b 182
(k 0x3f463a4a79902559665f9fae1364c5434ad1434351b5f922799fa1372527c7b28cc30812997ea12bdcac1)
(b 188
(b 154
(k 0x5dbccaf3d53533c1233554ce61e65fcd59e173999cdeaff)
(k 0x868d27e84766f33574bf4d547434f372a2aed0bf21d767f9e68a828ce6bb3cd258eb3c88a4a2fd25305113fd4f9c81ac9b92976fd53ca14544355e5d9428aafe3af5))
(b 174
(k 0xa1a2292ab4c54dce13d4a9c8cfd)
(k 0x2aa734e94a5595a4da92e54d4a7a3a7997e998a34ccf32cc8b274439424aafcc7aac34fd0a35fac60e6a3314a576876afe1a51c494ca468de60c46467e8475ca529825692b0d99bd450e46fb)))))
(b 185
(b 131
(b 113
(k 0x2654f6dbec794dcf509dbedb707404c50799e61e13a398ca79992db13a79992a7975f72b384ed)
(b 93
(k 0x46d2f54cbd25eab184851e4993253b2ecb911b33d2b2acc97da027fa66629daa5)
(k 0x3d4a3244992744952f55aa6a09328e97283234772a47b08155887aac9d3cc4f07f9cccf7da94de12b54c3cf246a6cb1)))
(b 146
(b 123
(k 0x1cc07e8d1bce655abc9d2ec508f210afb234611e582678d2409da65a6c9f)
(b 83
(k 0x9d22c838e6af266ab4bcb108b7d96225685558264d6fb4155edd)
(b 113
(k 0x50473494ad244c14a427eb3b04657f8475f72b50d3343c4ce0b075053a2369d26c894147f244ab4bdbadb)
(k 0x3ca74b11deab2e4558ae13a9f1cd1115add495b62392b4953354d1d77a0c2a67f56972949562369d4acef3b5333fdb69b))))
(b 170
(b 151
(k 0x97a7691a0b2b0855694a3592b57827641e6d5a8b12b48abca93bca4295614a62611642afc2655e4db6ca50853b95f2995aac25f2b3d52a0e641aac4b656a1abdb71b)
(b 136
(k 0xee9930414f4aa8d7f1b20cc308526d7e949872b)
(k 0xc11cca34a5250734c9824dafc8d8a3275412fe269f8519cc20d5a46d3c77a5251bcc64afe56bb18664a46a185fc74a150d0730636252c3274ab49455afe56f5)))
(k 0xf35197e27280bb51343d053ce7e778a3404f395aec4ae266593337e0e5f982919da8d85da8cdb7f95680c341436b295fe89a36869e677b3c8db74f5))))
(b 170
(b 131
(b 113
(k 0x174912c4a51b248c4c4ae3af521c4adb67294a0c32b244f544e367fa34364f58d90f21cdb89a0210af320c8d077468e637a74649e6929965699)
(k 0x12d8dbcc9d374ab0651cd665591b2956267c942cc6f3994a8297255a6c1ce3623632bcc732348752846a74f31cd46bb11b2ed3a5e9722442566b92a65012556636d252555683))
(b 113
(b 196
(b 197
(k 0x42a4abf43cf33f4404f3a0aa61d565235fb1b1fb1d)
(b 203
(k 0x3f44960a91a9ea09cd294040ef5d82a8294a4a175fa7aa74a09fa429767fafc439fadd)
(k 0x1b705176ae96508789d05492952f10e55ca64a98a022fd018ed44fd21e2fcab4a4fd46e4a7f8fd8ea626d89d174ad10a56b748d194f313279b6e0a2bad93f4bf2ae0345)))
(b 166
(k 0x1234745464a8ec4c92a3a969431b)
(b 178
(k 0x23699b2529236dd30cab056c951da888dc04ada2a7613ba0c4c495328e91a0ba9d2447f28473a0c6cdf9cb6446e4a94a3a61892a52ad4068a235252fcad4a4c137672e5)
(k 0x394929fa8eace9f925729e66eb040df2553c8d2fc3997ec16c976272856e94b13))))
(b 125
(k 0x4a5e67eade6b41441e5667c9c509463f50543d021cac12ec8d3d53b39)
(b 107
(k 0x1b255a84d7274bd4ccf33744a501474d646d7a20f1d4051b056c1e0a226367fcae4f45046a15767a8bb6c98210a39982fd2568d9ff054766647446e0289a5647576d91dcff26d7e46dbb39)
(k 0x959ce1ec120c8d36cff49d1d18289af4182fd5295a1b313252509732b324cf40860b94f53648d4e8a15f892ab5bb39)))))
(b 182
(b 131
(b 130
(k 0x57a24df055bf66a92932828855d8f6495014bd061fe991fea50f3429fe794155f2b)
(b 154
(k 0xb348bf455ac32541d011252bd5258a5251976f3)
(k 0x175059282eabc2be5e528e63a9e5e67ecac10af33755e549765588a59a6e1fb2b12b5296658bcc1ccf2dd3a895cccf32c5254ed0313052c6e52869de7ea4a0eef35883f6ba9d4950707)))
(b 125
(k 0x3f43f5827093a43493a72fd3fd033311386bccc5)
(b 113
(k 0x2532b79c34bb2fd0141c9d10a5faba4ebf47eb74c52ac2157e809fa3aa0e4c9136e93ad9)
(k 0x1829c9cdb29bbfc9c98289bf4e141cf32027f92d37c81275fa629e63f5ba215ca5588118225660ce4bd4093b3312b6b982399425dafc99375b2a3))))
(b 152
(b 178
(k 0xfd47473050bbe56c349418b2ba2a3aaf09ec9cef95a02c7051aedfa728e5132b298662a52fd2455e18aaf2958f39)
(k 0x2ede70d3f42be569c93267a222bcf3396031b3bc12b63abcc326ccf79a720bb4acccc305da8e66a0a4a5955f3926dfa96c4d230af4365a9394661a0263a3617e8dbf54f49672ff))
(b 188
(b 113
(k 0x9d09d8e942959ba97a5286bd495899089b05b6599ccbf92a52ff09d21c41e4a672fcd730e724963afd29e7283f66f41595435254f48d294760e0a31d575da116753048d21d7f01)
(k 0x2851d43507414fd1fa80880a0aed41cffa28d74452b41d050bf5dc047ebfe72a3139829fac30b32ae4a829012c4bb4e9bac7))
(b 197
(k 0x854e91697943130c191a2625f132fd1d2ca8ecae22f5394fd0c144d1133cf52066626ca15045060239abcfd5f84e5831331c15b132655e93a7263cae4aff)
(k 0x51c749931d413f415e63bf53240656a598664c4d230ad9593240986ff39432d5a2b4506029d579ba5f95617e8d4acdd4cc9951895a358707)))))))),
(b 160
(b 176
(b 175
(k 0x49d171274753a4794e659a28dd54e93cc4a5a25094e9c96651816a954782cb453a51d750f41)
(b 184
(b 102
(k 0xfb41a39242525f6e85f5d9864b51d30d2143b242f88a1143ec6cea56a946890e828be5da2221c45758329d29fb445f0534198687254ea79)
(k 0x1a4ca228fac9094b934c14b1f34cd228a54b10874a8f204974a8c69354953cd0a2cab424c79125621973b0834790e793255a53a3610e34924c91e52a0958b9ccf346d4130ca73a54a75))
(b 112
(k 0x14a85912ff3ac4b50a4a8ea4388b3b06921cea229762ea3ecb17682a3ea49fa7591723c9d439054eceb10a4b91e4e90f1d45dba79)
(b 121
(k 0x284851a4a71fc9722c7d1e44292a10a8b25cd2438852288b49ceb3fcbaa50a5a8e7942d3d8ea369591d1159669a3e0bb293f49ea2285a5290a3b393ae4e9d)
(k 0x1a3114852949cf30a78e9a25898e939fa6592a23ab11e485254cb49eb66947c529124a8fa348fd748eb49d2d15c7d4e88ea4ca3254970b382a2a8b2d5bb49)))))
(b 171
(b 158
(k 0x13747d0b4052f4ac27ead4854b8589ba74c18bcc4998ad28e428b94a8abfca5a025d88aa74a59b98b27)
(b 152
(k 0x2952742c24f0b43b14f329c9998a4a9274fc875294f1314a4aa4e5e95f17)
(k 0x45c4cad1a43cd3a4b8d27d09ba763690a568f94e236a5254f32b4a78997a7f84ab751729d013148d9a24383cc5d1b5d8e62fa029d93b54c7)))
(b 175
(k 0x49e6e9d14a4a98a53a56df121429274e8fae91274e82b69e9fa2e8f29dbed1)
(k 0xaec74c7095ba549316228b9e6778fa484f33bd314558eff052cc45193a52b4414b3f89a628aa1697a42dd1456e98e9cc5dd295a3705))))
(b 184
(b 163
(b 146
(k 0x192618f29d2cc22ac94893aa72d4376467f8f229f234dc9ca9d33275279590529d928d14e12b2aad4bb1cd1e4b93a59ab43994b5096a6e95a135232b54ec1)
(k 0x14edf3a98a60906911f62b50f3ec85286562352662aece312b2594a37962508a159871c74b51a526c723a7998e5a826b2b969a4c17d94edd))
(b 171
(b 142
(k 0x4294a4796afb38d5d30cb31f4c504e50e2f8e6c32d48b71812586bb2d48da56d17da754d095235f601f9e53a5ca166094ae33e91ea7)
(b 151
(k 0x11f30696f3415374e527314ad07356a0a23695d0451e2a18aba58d2ceb0315a34ab65299295a369c98b0f075275824696a5c892428d256819d1b47528a2c6e1e58a16fb)
(k 0x879d48d29d3742cc50693ccea3ca1662a4c26e911f54e79acc7d871a9c8fa0a1e43de60a73cb8d8b2b05766e91539e6c1)))
(b 165
(b 155
k0
(b 151
(b 182
(k 0x973493a4a9463c96639ab49118e39a5a52a2aae88f25c932456225d6b4ac2453b1b2964275)
(k 0x13f2543256690a3432e528fa3635a7a8ba4a5665a9f849a8cb32bc85a09d42bd1a608d2569268a8af2949d2b5212c65afb))
(k 0xc912124c736ba82750a32364221f2b4fd1b12c4ae1f2180aecc5304c7)))
(b 170
(b 151
(k 0x1d5224b85691a7312c9d18c692c65ab69263046934d0f29412e733a8c64991a948d32d45846a8c97525416889499d412450f5a54f15)
(b 131
k0
(b 142
(k 0x8da7469081c453a3894e3480ea5b9ca74a752aed1511e8a94649d1540d3a4b94ed1)
(k 0x12540d17282d121cbb206529a28da164892d60c444f682292a73053d2c5216c9d211aa73a54124d761414ece51523da301))))
(b 142
k0
(b 159
(k 0xd9052a75173a4ea468469cd66525395054d5a52908dce5693ac542d3153996257cb5bb03314c11d25393d3a48d45cb33046091a3e93a4aa6a56a9db215d53b7d2743c23656e940d7701)
(k 0x10f9581a656ad2350b15ac16c9be2944b53c295164e94f2b24d7701344dd)))))))
(b 142
(b 176
(k 0xa70dd938d217644c9cc91a450cecff92bed1f12a8e9fe34a024689d1f4bb2864af7)
(b 171
(k 0x49449d253fd0145447a028aa75f671cad4b12d405411a4a77d8969a2538d2fb92a6f1b47c49e2e4a9465d846bed4e6282ee5add3554538d3b0b)
(b 155
k0
(b 170
(k 0x2344aca593a77014a4a329c4694e193174ad0b4e8d25e81acce4b8d3254054a57946bb3bc166734c5238b88d49c4b5ee57a2b31858d22748d3acaf29c1168da48d3152ee56dd)
(k 0x9d9e946969be4a98614b174cca3275a211d1a54b1b0a52766e11a60cdd464a89d25c95156630b6ebdcef)))))
(b 151
(b 176
(b 112
(k 0x7dcec8b20c4ed292cd45799fa0e695214892748ea34b108b8aa3a539e5d72b)
(k 0x15b96c9d45474af9923492d4e63aa2bdc8948ce90b396a8a7d9123aa2a65a469d9d209ec9c5d2c65aaaa468b2ba8aa9dd72b))
(b 170
(b 124
(k 0x82d8d252252145448ab646848a74972ce4a44c6c13a77224832bca798c2c22d5a4493a8d91a90a1691845a949748c692249129e2a15e8b2d4a72f60b2b)
(k 0x22a859132d22b233457329c4553a4798e939130507553d6756cb529e629189ec3ceb3cd2108f9697b0513b4584b4ec6b96a4679c5656ad))
(k 0x5148d3251f414a1931416569d9e613b272c53b62c3c8ea2a749828f98a6a9b222e6cd6c154972951a429124eb049514449d3ac5146aea5a829de01d92b534595e5ad3d3759c4de2f2d98ab5ef0b)))
(b 163
(k 0xdf18e6ca027e891b65554b5f682a2a4ecac3fd6a4aa2e4b93a08f5390a4ecacf345d7659ab4274f76385dc2dbe8a9c6c50915095a539fac1)
(b 175
(b 124
(k 0x14971a9c4ad4e12353a44ad6ca4206748a9ca521c6b284f725da2fb1b285ba4f3)
(b 130
(k 0x10f37d0b46c122a76fa36bb)
(b 112
(k 0x10313a74a2e11f0b3a53f28d23a79f6bb10b47b44d91b2b312574a42aea2e11efb29ca32744b6c9e627afb3cc65ba4a35d9a32b)
(k 0x3cc37de67e93a9329c871fab33442ee0615ea77e91e544df799a21415da746937c8948df614ebb40cd94ddd32b))))
(k 0x2ece93ecc12060c18bc2cd91a493c0c91314b38fbdceb040e3a7fbac4bbcd0523cd15698b2b)))))))⟩⟩⟩,
⟨⟨⟨(b 101
(b 112
(b 186
(k 0x116ff49d03384a5082d3d4a728d23fa8285adc1b64e819d29ca823fd52a7a5c74888c14ea9ca4eab8e2448aac112e419faa0895bfcda4c854d8d4140d3355e0a79)
(b 176
(k 0x2ed4cfe9594285a0c1d5923092a2490285b2c9d2940b67f528a5414e60eb614156ab710d5493a52a164492a9709ec450b419d6949e69a8a3cad3955d294cd2d42e0a79)
(b 196
(k 0x152ff0368f5f27f92aa3a4e974141a5fa8281b4d22e8aafd3f9424e92ecb06da39326586d749b2ababa32cd955e0a79)
(k 0x296697e9b23ca4272b0a96c7c2ce88a67414fdfb131c288ac29ca1a79c9c1d96e828a5c55fa4fe1a25db21b5caf913d9ba82a4aaa20e1a7ca2274a6aff))))
(b 184
(b 119
(k 0x34ca525410a52c0cd2bd3041e46f1648a9d0e65a8fe4b89dc0d0a41412636828f22c97b033a54a75)
(b 108
(k 0x75095435e28187d709bc38495348fa3aa5c50b048b93a60a061a495134e93a93279)
(b 196
(k 0x5e964b93244dcc945d2759d525e9a42e5e29907ecdd1759d4f549023a93279)
(k 0x349f23caa4811d4992f4c10959c9f24e97a609b617b175082a5e317364f3410fd548e15a9d63a9b6579326097b151d64b92a5a88bbc469508b920db6708549a4993c9827d))))
(b 202
(b 171
(k 0x2a5966092e8717409e6f78b6c5c94a9595e4f9522a4dd2e4d27914b3490a6095e1f53f55d5d49d4ae1)
(k 0xb736ccd444d90a9295c2a799685c14ff3c535272b1a9e6481e45b3ea95c214ae14ac692dcc17f89738454b6ca11e49f1a4993346d9c2aaafaa3a730527a4f5d28a9429cd05e317))
(b 103
(k 0x256b520a4acb9224b6e1504f936c348e6102950fe2d8e65d5c99a5190a45a0c3489aa0a96649a62a90a3e92a4488a4c8ea579e4799721e7035281d606a5444db398449a4d31d56ab7)
(b 211
(b 119
(k 0x40ec28dbacaac441a49e31a829cc14b5)
(b 84
(k 0x12b829ba9da8e8da966921c811d4af1b4990a09cc975486940d2b529425799a7b)
(k 0x6134aa4b9214811d48904596a9521cf94acd240932509124eb2c2750e4092a448ea52870aa4a51cca13e4e9224d2970f94295e51821e2f05529325e93a132bd27542c1)))
(b 85
(b 229
(k 0x5bc1497284d9394509d64baca8aaaa66a8a52e6a94a8269852cf2a92de0b2b0db506569c9f29a95f0d)
(k 0x4ed1552d4f4d5172f4d350539135b2a6682a829d84ed0b035067279c643c5525e8bd5b9964bcac07369cad395497b0d))
(k 0xf278c5c81a2e9fc6cff0db45c9c49db68d9f30d554659826d96e3c869ad54b70a731f0b525cb7284794a87d5c8e132475528d3139afaaee132d27324ff548a12dd7b2b)))))))
(b 146
(b 112
(k 0x45d0520b134cce50815899641cace94ed27256508e645847b94a11cc951a5622d9054756e4ad064c814e6f3d0739c9d32d07396c548f4bbe496855e0a79959120527332c831e67703)
(b 202
(k 0x1e43c93e45942348874492e3eac47512d4156e2e93e448f69d1725096a99)
(b 103
(k 0x22af912b5e91685972449865ac1499)
(k 0x4aadc8f25c9912b589425b97a4aca12dedac89ec1ec8b5893a5e9325b9660d2951dc89304b72656a1aaf940cbd50d2416a954acea58a0a5b9422dd7a25ab742c4b56e79124812653b13))))
(b 151
(b 117
(k 0x12f271f49540c3e4e16a92e11d7eb543b5690e4a9b68f08758abc2550e4792eb7)
(b 93
(k 0x792546925c9903e8ed827ea2a81a949d0a3898fa478f634ac470abc454d549c837e89bc5505478ee2f9d205593d5c3b12f2b20d0d475f205da39e4e949d578195ead)
(b 85
(k 0x10d02da3ea67599a39946b28b718d11354774bcb42956e7c888ac32d4dd4b4bc741dd4a51876668fe27a2305)
(k 0x12e2b89a0c44e22b299a9ba929a88f28c872c4835960a731594b8760ad3bd853911195a0cd52dc4dd4a568ece71d0736dc343e52e12b47ab49d2963a08756a3cb32642b6223ba5cd596a1a36d5e5b))))
(b 156
(b 112
(k 0x4fcabcac694b5472bd3b0c13860a57c5c10b610d5574b51e9c95f1f0f2aba3e4fc8570a3286c0c4f4737c9463d9491cd1179a1a2d4a13cc97139819cc834465b27)
(b 103
(k 0x1072723cb716e709f45baf40e6f347449588c2428f25491240cb11e51f384d34b03aa95c2a796a5e94940d314ac7d3856e8f81d4fb1b17c6947d6305)
(b 211
(k 0x11ea5274af284bd2dc3e65a61a2e8716a45a72968875796e4ba22571865896e14b05274a12dcbd8b95e1c28f3e4b728c21d5ea11e697969ec1ccb730d2e22c872dc8f5291240c8f2254269)
(k 0x296e17e96e970895b88e4191ea14343e95223e958d47d4ea1a5e9351054796e519422dca396a7273436da7b))))
(b 171
(b 91
(b 125
(k 0x22ca32a4972744e95258cdd0d0a92c52a4e96a51c4caf12e5c9165a93a9f)
(k 0x2652e5ea0c5189ea7c3ea5293947374fd3941aba36d5f1d05eafc3b35453a0c344f94a5197a2f95a57a2c26ae157aaab5))
(b 103
(k 0x2c47314d3d20c1e5068b0795292ec343438596b5)
(k 0xe154a5cb314a8b06ab852e30d1d4789d45d24af0de4b9064796239870a3d6a5983a8d2a52751737097959c24796a45831a94972d5b6116b32d52b13)))
(b 189
(k 0x21a894ad4b2f4d3095dfe96aface88a3e9ca1a83a7d552760f2b7296ffb09c288ab496a8e9c92e5b8afb4d478da2349)
(b 197
(k 0x2cad4eb1cd05073758e1828b75aab53513982a6b4944457e2294a0a9a96b13)
(k 0x272b722d2942c5ba16c30b0caebab520c6596a6193e56a9335083a59868294a508ad28c9f30caf45894924c322caf5acf494a6b0d)))))))),
(b 134
(b 112
(b 146
(k 0x3ac4c8911e3f9164f9464d9325093a3ca5f3b20422e3e3f626c9112458b2349323a92a9793a0d3052549d5a84dd15271641a5f67f92a8f4bce72b)
(k 0x44d530f3899db3b3a43a5fe97a3a759432b04cb255e34916408b64fd133253329507034a04a93693247a0a52a520e7052648f49d0764cad36fd0e6528fe64857caced4550532516dd))
(b 160
(k 0x752553643942b30a3c6c5528b2b204c94aad4e54049580e68764bf53250a026eabc15f3926d0e6e81cd0e4a95efd95a0272942a9)
(b 100
(k 0x735fa269b374a52447b22cd90851cdb2478fa43d231f4399431307939916749432b4dacc3fcfd4da5a9092244dba1fa4da5e85029a1c8f03b4391e737e94248b247795a02af)
(k 0x9b2cc245fa0d959bf52a808b540943132a4dd04acfe4eabdfa4597e5996a509126cc1ca5))))
(b 159
(b 89
(b 196
(b 110
(k 0x374ab15a409327f8a23fcd73f51d4164e374ab8a91c3493239942839f439932af)
(b 113
(k 0x2ea526b98a61a023da74215ba488e610adb1e49d4bd8e80a64a1)
(k 0x3f49f26ca105d1a52231c694a9924282d9e48518e8b1fca11255558e5090e734cacc9d031e52fd3152a5c93a2034542942ab039d74812c992192f5097d3db255beced44e2a7f8769565d3264ead)))
(b 184
(k 0x85624ab33ca9204dd434f51de9d95a348ad64a3654d4c5095a63a1a4e4ad7a99e54d04b9a369dcbc496368791b9ca7aaa95a15f3925592fd)
(b 160
(k 0x791569999e7e93352d3b94bfc4ee6e99c1d1147486932a59fa64a3a72c9c50a027e8809fa9927495a29013f5531b)
(k 0xdf48c814bd3349cc543d1b1427d9528db3c2153286a7655881264ad6ca961331b2b5fa6e82bca29d25257a02ad31d4b72c1c17b2f43555728af07d5995f1d32636f5))))
(b 84
(b 113
(b 166
(k 0xa32f4ac553cd0d44c2663613a534b6567714a7993a39a3aed0ed46e728ea5e48832a645d24656c9)
(k 0x13a26b1e1e64922569bb2b3951b12b4c92212b42bccc946dca998fa6ec1c21499639360a6c97e8ee6195a6ec4c4aca52a58e0a99ca8a94cad477ea3a4ed1b2a5334adcaed))
(b 105
(k 0xf514cd90d956932959026789da5f2d4561aa30e6c3095a060e28dda7fa265288ec6ced4aca57a99e9b)
(b 101
(b 184
(k 0x28e59a52fd4bc504a57a81ce73654f527574bd205fad70e65194a5c953150fd769026e9ea152ed2ccad1d42a66e93a065705)
(b 196
(k 0x8dacd39574632e4a52b4f50a94c94a5c97e264f559c94264fa56902146f393a72d70f32e5ea5490293a1f050f55694a9795315)
(k 0x48c1e369922a72a9699a8ef533c3d6669da7ea38ad4564e8ea0a18e9cd14d7454f33d636ed)))
(k 0x91395464393e7b9b27315a1ea770f5979dac74acdd5293e14a5d3b4732150711539ab44ac9a8151a2c598fa28dca6c99ec3))))
(b 74
(b 105
(k 0x12f0997fa270d46c20546d92945251d41d2b76b942965689a36a0a3a0d2912f49944e5ef5)
(b 113
(k 0xa9c4d0d3f443bd4dd39449d32869ca8d9ba7ea3a7abb4c5202438c93d49121c852e8215f62e9da7fb1cfd1dc4590a21882378e643aacf54c98b2b)
(k 0x2cd0e4a9cc4c87aa5485554fd24487405565e9721b6ab394f517c3d65676a2680b1d4a4e93e298a29750141c254ea43cac8144d468b1460e63d4733b62a7ba550755966c3)))
(b 113
(k 0xe53d42270f8d90e20956a52f4a90877e95650a2621dea10d1d21cc922cab639ba99093bb4fe4c90a4490ead)
(b 105
(k 0x11c21556439b2728ef14e1aa30e642956256ab40b0c1324f86854c9e567aa968d9ca2a4e51f49d2543bd56992f4913987315cf52f54a9b)
(b 101
(k 0x18d2b36d1d2b4529568e8a92adb613a4f2ac8b18d5b15091879464ad4a549b6d70db559fe87a264e5525983f3dd4552d392f47aa5689c555a73)
(k 0x7aa547b08aa54892e58e3b8dd3dd5a4e9ae59a2c102a2aaca94a966c3)))))))
(b 196
(b 110
(k 0x6968ab4ab324392049933c0f2fd4c9564099f3710307)
(b 88
(k 0x1fab32f48736cd108f6c992ad2545697268a84405d24d95a4792a93942b50348b25d2f55a649223e972ab)
(b 132
(k 0x1f4692967d9b29fa4e2aad67492a0ca872bc8b2844f3a56a990baad)
(b 105
k0
(b 209
(k 0x9162936b309162aace927caf2f445972399462d8fe1cd1d1fc955984abf49b12a2e8ca27b1d6a68a643f5d211ee9215a23a5564a86dd451d3f5412cca338ce6ad)
(k 0xaaba56aa0a72a5a64ab2f4af27ca3))))))
(b 88
(k 0x5ab3cd953d0737d333b4c94ec48eaa558a12adb645a9a68a520c94cc8d331b64aa1e80a733b5aa3b0d0aacddda8fa666795256a0efd)
(b 132
(k 0x20e994fced11d9b9be85a3e83a369995afd11d3b532368ca44922f5)
(b 110
(k 0x264d2fd2b50b2ad0d04de7e412b61634a36cf)
(b 209
(k 0x8e9a5ea48a3f1b0b54abb50733c2bcb38ea52808fe87a0a689b60c776b6d01254b33d5075aa649dacea9a7e769eaa59fa2acd133e16ad)
(k 0x9ca3a94a82f542d3741c434fd4abb457b3c346a6869da2ab1b4ddea67a6429ecf9d9a2a59ea7e82f4e6f53f4cf85ab40d2ab2f5da6299e1daf54352341cd933cd127a9b966629ea839dab53f53255))))))))⟩,
⟨(b 143
(b 101
(b 119
(k 0x1113b47512176926a341407596c6dba769ea10b133b4f59095ab31ea839fe879460b6855992e166ad2d4371d49f224a325e0729)
(k 0x59a850325659a1a529da5196a0bb034850d11354bf4def12b42ce1e769f25094a5155a51b2c3f54a5a85d43d211cd663b55ac10fd93a1a87881a4b4946d0f227113f42ccd70d3995a1feb52b51297))
(b 151
(b 119
(k 0xd303254215daa316cb12b4b525a8384a4d6969d6064a61e7da5c9d059d052258a525a93a93)
(k 0x11b4ac93be41f566529524ad2ca4ac639c3cad0698795276876a1e8b56a3e529f68da0ecb0264d71b59a525e8695293a1ad46768691ad0f56b0421e8b348e6a28b606989cacf9499131a4ad485dab1))
(b 156
(k 0x47c56a3b0d3d43d50198c6c86a0eed05f1ce0e348a5c6dea0e7077695ab73c44352e4893a4296e5691e518879a4f9234b740526c1)
(b 96
(b 176
(k 0x599ff1307369972f12f409749bd5074ae620358e6758d9ff4b43e2678adccb)
(k 0x95a628992eb12f4898899f41cdfe88a434b8da667dadc2c4a37f93e2d92e21e4f5752608e9d5418d9f6b13c4d6fd11b3c4f24aa020e6b125cbd879f210f4b91649ac47c98287a8cd70d))
(b 166
(k 0x8946ca51a5290a5c1cfab14344a92e52cbd1d4f958897284b72548d34d4a4c95b133241672b58a064b8b74851b11b52d624bcad013e9f2ff)
(k 0x4acff4950d41d0114b0302c4eb4b3591a60a031b089b4d4a4f96249952f112e4f9523c9830f))))))
(b 119
(b 176
(b 195
(b 115
(k 0x11aaf32c7d254b928cad25ca5)
(b 82
(k 0x57b2c6b09f498a5244855796a5192f5109f7695e13d263f96a4b91d4ecf132d133bd742bd224e9265a94a4b947450a53d8d6578b64e96a4992f2d0ed5290a659e25192e9b)
(k 0x14a9b2744f8ee952449727a7a9264d9463783da5493274a309f4a9466da6dda49234214ad274eeb0824cb242a74912355e9288d274ed15d5454576a0e852d53e5f)))
(b 147
(k 0x13105f9592662d15612b489a5698bfd070a2aa24d9724ac4ccb4ecea37507544fb50c1a4eaa8c4d1a1129f62c6c0e6a53449f98ab28284a9dcaf90852aecad2cc7529a57c4e5aed)
(k 0x5ddecaf3ecad274348eaacad2929f64993e974044b5013b842bb4c52b48d0be358ea499de42a3024cbb2dac92eb48e676889a6e2256aba26c3fdea429da56cb4296267695a4a90a519974b43e42b3)))
(b 170
(k 0x8992683b74f54451908526e56609a2ff048af6260af48c4d07235276ea2e24f2d484af46656729212bdeb1b)
(b 166
k0
(b 164
(k 0x95ca4ff3b51349494a324893a46aed01087c05c295b943b4db89a5680982d112587a028c91a7f84eaecff76a2721)
(k 0x918da5283b74ad45c12152bfd76a2856bfd13294691d545235a206956ca5cae9)))))
(b 191
(b 101
(b 79
(k 0xb3284cb58c296ff4351b27e8dc65e32b025761c0bf5e281a3e62b6c44e96e1069bc6b6709766294636cb328d29060c6f02fd89c3cf5)
(b 69
(k 0x44c43e267691af1294a12b410b0f44cad59b0444d666095a7e94a76b2c4a5e2e1)
(k 0x34d1343440db68d2b4435f651b042bdb6cb3845062687946206db4695a709132b4a3226569da7e8cd960d645acd8345)))
(b 113
(k 0x304e143cad11b658aa589c2dd095a269f9ca93324ff3b50d40ccb789ba7d0ed234db22c6f7885d3b59670aecf509965a56142fb44d823c9c21fae10937ea1a64c4cff02ec3dfa869fe3bcade291)
(b 107
(b 79
(k 0x10f68afc771cc57d4b78a1e70aecf5)
(k 0x3f62646bc4cb0ee25860ab4e1458c63c4c1384e608d81d34632fd4280cc41e4ce21926258c62954211ad1244d628463254e11ace64291c207433b93e459625f887a3d0352e36ab9831d))
(k 0x10f609ca8e9eafb324ed38424d665295a489fa40ced5db2c609da1252ec466f2c67e4052b30456dfa82bb4ca3051b324e11dd222ec933b4a503ae05fa5dc6e26f1))))
(b 197
(b 107
(k 0xa107c40e5272982589ea6ec749b3447307fa15d23b9da8da066e85dbfdf697)
(b 101
(k 0x45e323cbfd2930440dfe374b365a2260d14e1087b2cf194a227088fb2cf154ce16d96c7d823cc7132067da36ff6d8fb22e95a36ff214ed8c887ba65240ce93b6221a4a5375111d4ad4a4ee97)
(b 95
(k 0xbf36c73374375b759444809b6819036e9eb452226ea326dc74729f6818b36e9ea68cc44add281a8a76a226e92b3755345ce540cf52ee3697)
(k 0x11305fa2a3ae545d31077468fe2526dbc55944531384b6bb3d443d96dd))))
(b 113
(b 209
(b 101
(k 0x3c43c626598ee6ea2223c3ca12347fb6ce1)
(k 0x23418a36404db23c1723526659927d28c557ebc41e60695a2e86811b89b6ce149bc4256c1385e30f41d037e9a69110a08d265b713658de3c95a589c2dd3a4f5))
(k 0x227291bafb474235136d95a769ff03384e9))
(k 0x80835a448b2569b7ebc4dd024526f1305fa72a02659bb0f0f1a592e256f17ea02659bb03)))))),
(b 156
(b 188
(b 167
(k 0x4452522cb524a9e94f4f4d2a4aaa25a0259a842932fc2a4a808144e6ccc44ab31e7aaf)
(b 165
(b 113
(k 0x3fc7cc7039acee73d29ccf0a24687344936639220faa5244ea64cad01)
(k 0xa327ca72848e529174b224911522a52b4d9624893e509f433ca63496680a0e16a5891b991d4b30e66b943859594e8f1163194e5893ec7))
(k 0x5292d5f4f4f475acaa68fa949128e8a0a25654a51d588a0a3c7561d2952bd505)))
(b 167
(k 0x60a6725445291fa77a0257850d2d2f4cc919e875e15532ad3d4752992c3c1cd165696a55d4b4f5429996623a7748d532cd332455f1f)
(b 166
(k 0x4fc559834b2cd73046b24a5a5c7d3308f309624491a4888f235932b)
(b 178
(k 0x15f2569ea5e9cd4d0148cef0f3324ada9acea7a472751d7b03aa9489618911d4a5225272bd5656d8ca2a3a508c35052f4b51d79973294c10ca60b0c392b5fb4b)
(b 190
(k 0x535294bcc755c53eae58b0c829922f922a9a8a4d98e31d56ef0ab29e5229c912bcad55d925289ccad86fd)
(k 0x10577a6c8b20c8f28c1fb6195a5e9395ea4aad3149428b2b8289fd155379a62a6a5e047d26c298d953d7ea4ac34042a69b9e853aae9cbf52f2965692a0329))))))
(b 196
(b 166
(b 98
(k 0xa51d469134b1aae99a72890f35f06929cb3308b33c95631f153fd4b4b)
(b 86
(k 0x29c4f95e3c97e5988953a343c94262912b12ac4dd5e5894e55a440c208dde360ca8d1742dab8eaa5)
(k 0x752ac2bd929121cc71e469192a595e4e51b5cc7348934b1039225624d8ee558d2268ca648579d46d1946948cfc2e98255847956652243d1e4595288a95f1b4a4294e6c331c509365994e63b251b57)))
(b 171
(b 174
(k 0x24a9b0b2d9ec287a4a8f09bb2a0e4196392966c721e9893358d4541ce4aa8594e7551293ea0ec2328839cd2c468fa4294a558da548ca64843e665d2ccc91948f48817523333156b19512af)
(b 182
(k 0x15f82a3cc709ba29224a5061069157a14414b34d9069495eab2ca4156523ec2224a5578d74140f29b2e93e2d8d243d9672c3)
(k 0xb99fb0cab07961a4a52b12ba90a9cd2d2725257a8a999af372669ba964a847a55392be7e29cb3294af93a5ec9052cfaa555893a24468724494a3ad2d5f61846c9d3364a5307)))
(b 174
(b 131
(k 0x955a9560955ad051d36d065487996b8922cab36c9f4e42a4a728ec24fa72779576539d144fc73c4a3a8d9b621e6955c941ccf2469521f8894296a55992af)
(k 0x4dad4a510f5296a8f28ca704dad4a7829b65f8b2c3c8939ce4368f21350f48d224dd4a1ccb529512af16546e0aa292528483073529134b194fa294a91b4652455eab))
(k 0x4dc150f31cc944493a2291861d94b548e2a63aad1d0c387847936a52244dc5417c9b30d4aaf8d8a3b250743c214a94d85a98d4e519664f94157c6d8ef3))))
(b 188
(b 166
(b 124
(k 0x1a4b10a5a59f4a11b4652ac4d30e9114ea0ad629d6a55a5e89)
(b 115
(k 0xa09e420c729517397a3ea7a45370723ea6ea5)
(b 214
(k 0xc20d512488eab119415e511a4120e85a228ea112cf2ac391a4caa516ab98a2296ab1bca54485a9a4ea0d2b11ee8aaac7295)
(k 0x4a696bbe1c0f2af4694b57296a4cbc97a3b3709b5a8a58e4891a5622972f55d2a52c4492b571a5134dd4a0e6418fa6b942b10733cabcb514997a529ba96e66f))))
(b 136
(k 0x90cc5490af7b91225a7e5492a90a0b4f4040baaf4892a4d8af26c875291b3d09cd867a8f9ee75853b1d21242af455e66f05cec33f55d7b7f9e65553d53d25a9a42c1)
(k 0x2bdd7654bd1d1660a2b9a926f072348a33d7f82a566732c442abd1579cfc15e41a44a91c88d2c4a734a2628d4d21)))
(b 184
(b 132
(k 0x13f404ef484478d24d84ad067e04d57accab2949b48859a94914cd2f4fcab3ebf4468fa52847ab4651f448cfd66f5)
(k 0x55bbcd26f41c1a5525895a5c8b2b687655bf42cdea214af4dd291a48f07d3a93e5796647b0dfaa5))
(k 0xfd55bfcb544dac55a1e7b90a123493f47d5ed3f54c50a15fe93b047f82ccaf7fa45531f5fa9f95a90b2452d8b9faf6b9966a9a1e2820b557a248559d7b07d4496255cfd82ff52d9eaea0e90c8ca5)))))⟩⟩,
⟨⟨(b 171
(b 113
(b 125
(k 0x1393ca4460893a34c1959c27f0469ae56609c273)
(k 0x474cf4ad0737d0b05339c4c60a0246cc18e8234f2f3294552a46b959c256bfc998d623707266021fe4d40441c6f8da031342d1d3c837cf2609cd5ad9))
(b 193
(b 184
(b 196
(k 0x13f03e9ccb60d67334c6d2933cc70839fa3627e992ccd67daac2364e23565a593a4a87359672c3)
(k 0x9fac6992551b085a54793a8d36138449d3f3ca04c30739caaa8e9f2b30a5c75b2489568594b070fa419f2c1))
(b 188
(k 0x1452c4cb12b839f2679821f26b30547255229fc9c0fa431d88e638be118e6166609a50741859bd50752cd71d)
(k 0x2ec9e5660c34f94dce9384939f20ba65b0cab3051d3852995c1cf547c1572b2b64eaaa630b)))
(b 177
(k 0x12b85b044ddf2303455065670a026cc9d1d0a2d0672999ba28a5b3ee3a4a9f31b14793a822c32b22ce14068a61a3a5055d07d8d92a5307d4f8e6c320e7313)
(b 209
(b 73
(k 0x41e4f2b3ed33056cadfe60c2c1e60e60a56b0c4c49d4b9594b5e4dd8ea031b)
(b 81
(b 184
(k 0x9527d2731c6b0a6569062832b2ccdd35837c6d2b3fd2a61ce4e1)
(k 0x52c2c3274e4e9959830d032cd72b86a3b073d422cbf95a0e60c2c296ff1ae561bb4b8e84ccf27d08edd5acc708c7aa0e6b9cc6ce1))
(k 0x10d46d071222196a86a9a66a3b3962466a7d61256b59b255af2859d28b)))
(k 0x46e628988dcc412a7d9c93eff32ca67082971b5fc744ad7e9ca8259bfcab384d60aba6bfd1346d1d09c2ae669f2362827d7fce50755)))))
(b 181
(b 189
(b 151
k0
(b 113
(k 0x1accf0373644d6399e8b2447f860935ea82a0e419be07c6b2b5f673)
(k 0x1ec8b08c5b1ac6ca724887dc94134faf5334ff3bc3ee4a99a72d935a84c71dc238463ea4e179463b84fd811bc95395c555359cc272fb509fe7a8fb45a5283)))
(b 174
(k 0x954ecc113b55ab47929491c04569bf3905fd5556639b294a030b0a155a0a0e6ab3a5335c4911fcbfa29522be737999b2b)
(b 165
(k 0x33ca3a5e2b54a94a365ac4c2464e97a9e9da6253d2f4fc9549d152b4a18996b2b)
(k 0x14589aad2910b50844c9d0b66a265696a10b56c9652fb24698a5e949392b4b389bd45596aa6c042370132e8a2b32b285014e4e93bd239384ce569cbbca52b62705))))
(b 151
(k 0x1068dc75394c5452262dbccab3ecf928e44e56b8aaa8e81a64f29504ab7c9b305)
(b 131
(b 111
(k 0x37c550b41c8ac0495a268390305)
(b 177
(k 0x26ea4acc8133c6cc1c1a5138d9b25040e6955a8f248917452a5ff2b)
(k 0x9c9de9ef51157c9f641db22d8d280834d3c553852b7fc740ee45bfe8a252f93fe2a23a83809f677ad4578d244d2b3ec5063b078d8b61c2732568dacabac7495095a7c55fef3)))
(b 111
(b 177
(k 0x49d0133c953e4e15249fa8a22af970a025e88dd2dfe7d82b68b6120d154064f2b)
(k 0x25650bfc4aca4f9094cacf989c94e1063a090614a41bfe8b01246182cd025626cdb8cadf26ca022b5fe15b0712aff504a10dee10f99fa52112e12b4a141b05eb15))
(b 146
(b 81
(k 0x1393be82ff3ed0b4944b60e8995e7da8aa7a4a8a94f47d2b5a53950c254895f9024c98259dc5ff1d09c9e4ad4751589a462670748d3f29e468ba8ecad1f7f9d2859f705)
(k 0x42cb508b57a16838862d96a508d71d22a85a0a12356c156a9788aafd2b12b7fd3cb30bf3e96b078e8dc8087fad525041d1285954465c45b3bcd6a18e895ad4205077fc74e949d2f42e0a5f))
(b 136
(k 0x304774a62af917f0130c95aba09cd7e56c33991ba4a3b05)
(k 0x57a0f1d42d251fe48c5446d073bcfa0697fa84918ea4a5f57441d3144de63041be8260acaff4ae2a9289697aa295e99a728a982ff1494e5157f9f689c6e3a73)))))))),
(b 105
(b 181
(b 89
(k 0x205351cc851029aad49d94791a6660a571d081baa5a7497a2066e6147d2f54591a5c4ed2b25cbdbfa2e549027898341081a0b0287a562b448d024c95a2ecacc57498215b2b53d1f3d57b65)
(k 0xab3dac46f2f48ca4e748965ea5c4651a89a0e4282389f75505193d854d1c793fb1cc1139409e260814f0b3912d274b846ba4dec3))
(b 125
(b 193
(k 0x53cc123c572053948c1c9022968d2ba46972ac53e967da466f)
(k 0x297390570f86e5582ba34c53d52e27cb46f1826291a419eb1d063a5a722720d8669723c2b91e6396846ce54b9ed944acd291a967a85194d1a52d232352b3d5374f4df45))
(b 111
(k 0x63d045f112a73043051240c2c8527a5053d4083d94f41053d06caa5c2e8a5490a83)
(b 146
(k 0x113568d33b0a78992e992044e54f5891a5a97a34b94f52720995e91ea72049aa5a8d6a8e92f51d23c814b853d948f47485264970ff4c90abda2cac44d7a93891d1497245134951ec1)
(b 174
(b 90
(k 0x9dab50b2f4c115a60d2d0f0835697a4c9529ba324091b2b)
(b 76
(k 0x4ed0f15a8c982f92c29ba324769e9a85ea6d828fc8c969d29396a8ea969e9525e847a5d1d52cbda2a6b2b)
(k 0x9bc2cf53c5732f4c10bd969d263cac1e55a469834b0ad96841a64ad1e4a92c4c13985955a7f4961618e992c44c902568f6833063a106b12f4594f2408daad2652e3f)))
(k 0x37be4794d48308323c5f56889af58345))))))
(b 89
(b 209
(b 112
(k 0x436daa8a5c19895a5dd25305ca71394cdfe4ae1688a768ecf474a4685a964297a25c692aca72f495959ec474f68f)
(k 0x10b2544dc667a91e42c97504f64a91b2b2ac69a3e4ae6e858f142d8a6096589c3c9ba7a17abf274a913c91214970b64a89e9591eb13d9871d))
(b 177
(k 0x559f289d848fa2611e6329c7b4f656d92a4999393d53d95a6aa895a8fbfc8ba26a5a6656a4643d1d2b6160f227a6a9c9ec858eb3d2b65737)
(b 201
(b 202
(k 0x10b14e5691f2b35449e7a47a96a8a16f91329e9a640a26838bd354a923e5701)
(k 0x12318289a767a823d4e6ad06565ab64a92142971da7a7a53e025495a11b4b2a501204d595bfc8e9625596a4ad2380889c04ad4752340889af527549ab0d))
(b 181
(k 0x80c8d3344c8095a7aa3e8e87b2651317656bd10191a1e8e88195b1c2572356a26e9)
(k 0x29e959872312b569874b4050f123559133a52b2f4c76c95229f013d4ad47c066ad4b94f2b7fcb495a2e7ca3a8095a12b8095ae53e5b221f1d4b51f45c80cadff3d)))))
(b 177
(b 109
(k 0x669e9dcab02fab5566c9ecc704f4e4ee1ed565323a8f)
(k 0x2a4b10f63c91a42932a318c7f2b4c10ad04f9ead54528cc32e51a528fe16b3d2b5829b042ab49d30cb928ca918ca54682b5b239cacf142d13588ad2d54560a3c87962ab))
(b 193
(b 125
(k 0x165f27b1e46f23cc10deab2c5390a58e9565a93b254f92ac6697)
(k 0x3f98eb54745f294bf1bc53aac851cc3fca6971533fd39a883f9561725e7a14ef91cca53646f1e51d234853da6c54a8a204a71bcad3045a92e548a8a5d5aa2cacd37f89c982ad29db28f))
(b 201
(k 0x40479274955394a549dcc7202ab0f67f9569b2827fa3a9b9528594a42a3c5693623c770ad3a8673707780c356a23c9b608f251956044be56a529dd450959ed6aff08f5a8f2d942c1ed364aaad4e53)
(k 0x30c4f31c5d254a3264f523c47e8285a6e7aa2653a473912e1f84aa5ca731cf64c9ea1ec693048d47c744e51e299d2ad))))))⟩,
⟨(b 193
(b 147
(k 0xfd1fa77a1a6291ea534cb92a440ca548952b32d4e1)
(b 155
(b 109
(k 0x11d7ea34b71fc839f28e96e37a24811fa950fd7a8a5a568d9f626729f67884ae3ad33964e7c844da72b52cf92de0691)
(k 0x7ec751a37a94123071fce133c693054a1d53a37adc0390fadd223f8f235acca9))
(b 154
k0
(b 143
(k 0x6e91358f24a9eaa714eb723c6705ba6d827a886a44e53d54eef0f529cd395a0e294c134cb93c9521e2d34ad2a0eb071a56e97081c4d22589e2609ca0ea2ea45038e8ef26d6eb3)
(k 0x8f1de87982aa92a3bc9558a5cf90fd839eab7)))))
(b 166
(b 155
(k 0x959c231e1696a525452dc24a96f352928ea9d0d0ea3f91a4e92a23286a127d40d4f55)
(b 143
(k 0x9aa9cff212539de4696a59be41134f468de4d884d3d2d539a6950752cd2e4553108d899fe84d2d4a4d93a1df154b54e3bc4486e4693a8892f0919eaab7)
(b 179
(k 0x26695cb4296a595a36598fae1274d111952dd61d54b29d5f95a1a9529675a0a256ef34477445315b62a12e51caeaa53a6ab734cf9)
(k 0xb48256778cade2a88a92a292a82bac8f4c416e96a5ca72cd0575c0cf938521))))
(b 184
(b 141
(k 0x751e50f36c7e9de8484bbbcfd87a3202b3a91a973c5b6a53e44350f3c9f2a30a3258d23791a8c84ecc51928eaab7)
(b 136
(k 0x3596e4ad752e754d50537c9d09d8491a4ba9ca90a54592284acc2dd162326353982e3)
(b 101
(k 0x6da127e98c3ea06a7465153bc84a4e7da22748972cc0f2a53a9a659b6d1181d5453859cd4eb4150f3c8a725c6f3ad2a7c8692d5b70d)
(k 0x46a6aa5354a912a71a9c296a2a2aa725daa6d96e2dd155150f36c2ceba6aa12295b68d9c7550a7719b6d31a5058183abbc8d1bc15593a2ad36aa9cdb12740cf287ace1a91))))
(b 130
(k 0x869d6751946f234ff048c75d6b32323c9033f4918e9de28c97879f2b12d42360e7693a8cadce11158187ea8b0d555154c4ed6aa3e709de0914c5cb074350571a32a7)
(b 94
(b 181
(k 0x1e31d51d0747cc146c77be43566a939d2359be8ca2a545092cce3aacac2454a5a936db)
(k 0x45b3cef0fab694e390d15285b9c2a5304ef67966651151994ea1a628f8a7174b70e4c93e4db1ae0e91256698d106d904e32cd2303324f983a320a57dbacef4251f679c355))
(b 76
(k 0x10f82a95ca5a96253b04df3ecf904663aa57595253982cf09578982d30658e96e4483aa94b12a4f936d154b8a52a536478f132cb52dcb129d2aed21e67936e1)
(b 67
(k 0xe141d05434a329ca09de82a6a8fa62679c3550ed3054a549624b9de20f35539461daeb1aa84c1cdb1154252eefaa877a6b094149b455c349)
(k 0x40d61444cf4651f1039a9c67da4e8ac1c4b94e8abbc123075392e5494a8299f0f14a599a660b6c4d9fa72b84a3)))))))),
(b 154
(b 125
(k 0x95aa5034149f095a5d520ea9b22c8f52902f1092d2d2e4f84db052b49c8f27d4a8396657946fd)
(b 132
(k 0x3ea6c911e6af404bf1faad)
(b 188
(k 0x14a7728c9b27cb12bc5791a5484ae96a92c4b749cd2f90d2c0a3a9e8b9c3e729195ef1069529524d91a2146993895a7cc513e4d9a4b1a58a0c7d3d4ad5ef3)
(k 0x47e9695bcd030ad4f9665894a79946206ad2ccb11f49f458ad3cca93f4971f279a153729))))
(b 178
(b 175
(k 0x4ee1f5d0579175d2f8fb290eb2fc6cb54848711ac93443456ed9)
(b 130
(k 0x855b95e94bcd0d30cfd0af94962f9)
(k 0xeb2c4c13e4488722894a07954bad02509f29f0fb4b8f22ea1e509f216ac32bca1294d960c94b70877ea1a7da5a79896bcd178e89696cd93254224e853ed2d5b92d053a0a5ad952df28d)))
(b 190
(b 165
(k 0x48adc24e695b9421c99240a022ddd286a350f0b74295e809d2c1074b06523c8ee4683b98246ba61a58992ad)
(k 0x10d4a49f274a52bccd284b50349b28158843a1e696095e296874751a21a69324d956bf4b7))
(b 196
(b 130
(k 0x10d3e4b730d1b186349d2b106958a5215e774ea36f1)
(b 112
(b 146
(k 0x2c5f6a349cb726c831621627b2748526cb57d8f28f14f4b98258ba4bd)
(k 0x749fb0f0c12f91efb3443cd5e34936182f32145b53cb120cd174ca42c5f6579065e8851e44b9464d9e6c13ac7dac5d23ee4f0d047a5df63c8bac9))
(b 175
(k 0x8f50a14a32bc2e9d2a797a0baa3284af87a470d)
(k 0x29475274851a4d90c35a9464294a949e66c85d284972047d2f4b10bd78a94d257db40ae9d3f4af28d05619b34908fa29b282a527e9f20874ead4912c4af2958725))))
(b 130
(k 0x1010ee92ca5614f51914f92a331b0f958b0c78a467c96299a370d)
(k 0x25e9d9b2b1bed23091c648f6c8ee4296e9da969fbe50b042becf992899a3a56becf948e1a5b88ea1a969f25ebed2345cf10d920d5a45962529a25a94257c04f3a7a1ec1))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : (((ClosedState 279 (0x2040040190000000000000000000000000000000, 0x40000000000000000000000008020282001a0040002000000000000000000000000000) ∧
(ClosedState 279 (0x8240040180000000000000000000000000000000, 0x40000000000000000000000000021204001a0050800000000000000000000000000000) ∧
ClosedState 279 (0x800400042040180000000000000000000000000000000, 0x40000000000000000000000000028222001a0040000000000000000000000000000000))) ∧
((ClosedState 279 (0x800042040180000000000000000000000000000000, 0x40000000000000000000000000024222803a0040000000000000000000000000000000) ∧
ClosedState 279 (0x100240040180000000000000000000000000000000, 0x40000000000000000000000000024200001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x200000040040180002000000000000000000000000000, 0x4000000000000000000000000002222a823a0040000000000000000000000000000000) ∧
ClosedState 279 (0x800002040040180002000000000000000000000000000, 0x40000000000000000000000000020206001a0050000000400000000000000000000000)))) ∧
(((ClosedState 279 (0x200040040180000000000200000000000000000000, 0x40000000000000000000000000020222021a0062022202000000000000000000000000) ∧
ClosedState 279 (0x200040040180000000000002000000000000000000, 0x40000000000000000000000000020222021a0042020202000200000000000000000000)) ∧
(ClosedState 279 (0x200040040180000200000000000000000000000000, 0x40000000000000000000000000020222021a0842020002000000000000000000000000) ∧
ClosedState 279 (0x200040040180000000000000000000000000000000, 0x40000000000000000000000202020222021a0042020202000202000000000000000000))) ∧
((ClosedState 279 (0x2040044180000000000000000000000000000000, 0x40000000000000000000000008020282001a0050002000000000000000000000000000) ∧
ClosedState 279 (0x800002040040180040000000000000000000000000000, 0x40000000000000000000000000020206001a0050002000400000000000000000000000)) ∧
(ClosedState 279 (0x800040240180800000000000000000000000000000, 0x40000000000000000000000000022222021a0040000000000000000000000000000000) ∧
ClosedState 279 (0xc00042040180000000000000000000000000000000, 0x40000000000000000000000000020222001a0040000000000000000000000000000000))))) :=
⟨⟨⟨(b 167
(b 105
(b 189
(k 0x4cd0d06723e9e409e6e52fc1472347a1638cf53b50b5fb642247a4293a968d259a4a7990247a6cd1)
(b 199
(k 0x33a3c27a8d25434f338c3961a87a167fa2abf)
(k 0x85a04bf242f33fc5197e2894a7fcd43a5b2928d2479223bdca7a9e66f344136e52453a6c819db30b3e5d27a9a221ee57992f454f52468a91a7f90205f93a2616d913646b957f59)))
(b 113
(b 189
(k 0x486525a9b2929437ea028f43428dca8d93646cfb7e9fef31b225a1a3e896bd50d4d9fabf)
(b 79
(k 0x6eab4b5535592b27caad0d0a587a1a7fa4a8dbf4e144443dba3e894c3d9ef3)
(k 0x1368f3cd165a95628cab2657e4cd0b7e880aacfd3749b24445bcc112ab375464da2a72afeb2330f9869fe85a1e80a4217e1f5583ec3cff42cad385fb31)))
(b 145
(k 0x28c9136470a1e7cbf423c775a94a459e6d1)
(b 185
(k 0xe1334a33cc568d65f93ed114c51a1e56877c2cad559f2099519f23314d7e709e69b0ab3b8ce52a3a2ac1f5f83d4ab5f93a489ba3351a2c19e5387a027ca3a70936b5)
(b 193
(k 0x1573103ec3d0d3f4a619f4547956b51ac2b44311a5a294d61d86643d4529a2c514b587a1a889fa8d8ef46e3a9b)
(b 201
(b 65
(b 117
(k 0x49cf90d191c04fd4e4ff41ce146c749ba7988f1ec891b4711dc8b2657f0f)
(k 0x1e64f529de9b1ecbf27c17e9d16ca54da8cb12cc3487fa8c9d19a025983cd4a4f23c77216bf4051b17e6eacc5f9fe529e66ea8cb68b))
(k 0x1594d97e969470b042aae167e96af90bf8db844d91e3b9de42c9b519c71d26e0ab5fcdcc352531b794626c771ed5528cc35253141eb223c9b1dd4914aa330e870f))
(k 0x22d570b384394cf566522fcb526dfa79c3c2f5366e9fb1d)))))))
(b 155
(b 105
(b 146
(b 174
(k 0x48cb28511ae91b4694745723a8f2649122410aad1a46d35891c750d4553b42d1b4491e3cafc44d5a25abf4cd274564681)
(k 0x8191941475071d240a9e47c16269dbbd2f46d0b262a08ca42cad1e57e47bd44d61aa095d4848f4964685a0a15f255048f204914ce3afb))
(b 111
(k 0x112fb3d4cb25095c9d12e9023975154487fc350142afc17c529d096bfcd68aa0a8392b42d133fdf6810429024eccdde4f893be4f53ee4a8095e0814ec4cff036cad5a44c2dd283)
(k 0x1fe799cc654bd1b41d23274810f3868ae4793a46c8da270d4b50745486a3a8aa7234986ff39bd4829f279a2a80a6e34844ebe489347f2648322481274e98690acf)))
(b 113
(b 111
(k 0x74b6ce141cf53ec48932f90518cd3301)
(k 0x8508da15fa733a4bf23cad2247730ca32641f67342b744057e7e9e661b3c1ee3a5887d494b54f83ed053f4e6ad1e51e4cb64415f28e88da4adb3e48f38501375fa0fec336c851437fc74e13e5e691))
(b 89
(b 111
(k 0x2b5032536cf91b67ca450128c4049f44ba4dd05d749b683853e2a3f7c9ea3e874cac7d456029d)
(k 0x1ea6ca7c1cdfa42acc11342a0e7da3a8f3a5b27a93aad0fd489ba869b2a30ef2755a7aa2a4c9d23ea02b5))
(k 0x679667ea944e9e6a3364b11b6398f94e9d2ab0515b67a9f5154f95a4c93a2b5ba01cdfa90a3e8a8aab4996c899275151cc630cd56b5))))
(b 158
(b 111
(b 89
(k 0x28a3f454c328d05056c861605d4eab5311a47595a76fb3b50f0da0332d40962248aaa28d23ebfc568a2c3e5651a627f9b676bf4949469695a3a8db3f53af904f0b5464e8864b50b274755155b01)
(b 125
(k 0x3f6569d27c6b3e4a1)
(b 113
(k 0x1012c44c546a28de8936ca121a7ea0a7d82e8cc5f1ac6511c17e8a9883e239d60299)
(k 0xcc454662251120440c84ef50a8d452d44854294a223ecad284473fe2a829fa12b94bec9595afd44cff4168a9b))))
(b 146
(k 0x26d5a51c4d0b0ed2865e4bc4f2fc8b898c21669928e170112d85a42999864dbf42bd423b8d6a291e2f95a9c9360b357a85291dcbf3f4b1968a161859543114048b4a5053f546ff)
(b 136
(b 107
(k 0x7ea1f273ec80c4d3b10d449da8a91a61be445481668c27e8e64c94aff)
(k 0x50a0c7f9f28aa6c276ef87b0c0bb0f7984acbb0f1aca17f9fa809f6a50f976894a644d295fe202bf414b5444ee61887bfdfaaf))
(b 151
(k 0x10b76c9d0544c09496d3651c346956bec0aaa341936929114355e5aa0af9)
(k 0x96a72a13e477095bfd428aa8e87a8a82a2285bbcbf0fe106a34584ae72ad5a97f2914a90a72216a561825aff85ab50f26a86a4a57a526181761e86cb4c3a2a432b4d9f2fd)))))
(b 170
(b 113
(b 151
(k 0x8b3cca50911ae1a04d48cad0a6c8a29fa94b3d594ec216764494a488f33f4a5245054a68b2b2ec3c7e85fa14fd53e1a55be422e525a92b2950a7997ead)
(b 171
(k 0x48cad0a7c93cbf2ac8f4047c91d404f550e368588e9ccbf3cc1236b87d16565d08d3991ead)
(k 0x1b225842a6556bf475053941b33950ab2365455660a55946142d94ce3a214f52455926ccf79c8405a97db25d1b29b4792133de68695608b86a8c47512429f29b10f8aaad7f29)))
(b 185
(b 111
(k 0x1429d4c4472fd012b42b46680a627c9dc116dd37a42809de6b0a34083ba765239a4a10b40a75de83)
(k 0x832526899e6c93280ad4dd1ac911294784a6568f35a0261a941dd3a3984a69e39a3db22628b6e9e65fab440a1a7a877a3cbf6c9e6489a2a117e489ea22c8f679baa3))
(b 125
(k 0x48a8ca52529c93a4da4a4ad394c5251ad1e55c3c4293a1cd464f962558d6f90107054d4ae66a8339908811ad2723d21779e6a1)
(b 107
(b 209
(k 0x1568e8d61ad7e56a6d010fd5591e6ea0c868663f48f2fd012d8949fa8f6c9568b1228e8d64597e55819a2d5a73)
(k 0x106bd23c6b35d1d404f31b2779e6a105326cb639935334fd375066b9b217f0d364ab50cb44e9b24d9fa6e97e2624d3651d46cff1ace616cd94749d3fd4339))
(b 101
(b 203
(b 189
(k 0x41d04a10b577a521cd668d8d7254ccbf)
(k 0xa0a6a7ec351b485292fc17e4786a844a4fd869fe83495050fe3750f5a922428ae6ba0a4e94a4849d5097f590b53749d1cc6b13c1cdfaa587834ad44f124dd105409fca5066ace1a829cc9d5697f45))
(k 0x830e65695650906a0bbca2a4e7c91efd11e7e97e94c74878d6143411dc399e6a0a3a5a922b3869fa2cc6b28636011acd5a81274a15590f49cbd3e44e97a831ae5321))
(b 95
(k 0x458e71b214b13fc9d0e6ad1fea113a3595a20a2fab4b53446b94942414d73f439ad483122a12ce362d419d2941516415134a56a7eab44751242902a1245b321)
(k 0x21a9d22cb127cbd2ccd91ac910e66ca84102b3929220677ca02592853aab)))))))
(b 146
(b 171
(b 113
(k 0x1b75946cad4052d43cff08794cc33997e47cc499c7489a668e8f256a1e0f3133b5ba43cad5fa02122db4bcad44c794051f45)
(k 0x2150639c4c99479225891655c84c327c174dd2fe1e3c92d56a6c5f8e60a68f4b4dd45a0261906a3))
(b 174
(b 123
(k 0x14526c4e622a2a1a56abc1368d519565684dc755f2d0a12355e5895b15)
(k 0x2ad2577cb42a2a19298607f41d453157b6c455115793696ce4a31115994221eab4e5861b641aacad8a850ce4bd51a045c6228ea02929022e2db204838a84c95a82a02db2ccef28e8a8f))
(b 166
(k 0x2232b28c8f2fc5151e99a5a5fab4107259097ea1050a8234c851e10b9fa368f8aa4a9984dafe5b1d)
(k 0x36e268ea3c11f0f49d4f899ca91820d5b2130d4f28cbf4545595a5a942056cd4e71348d073383bbc057c9d3956d3dda5190215eed5fa1f013750b))))
(b 86
k0
(k 0x1cddf3917e4e94a428d2fd3cd212bc579fa5291e4ea44132af2948b959460d28b79a0add079245865a8f6359164f9663b9065095e137052d48b2444dabc8327c9d2850ae5079bbcbf3761a769ff15))))))),
⟨(b 167
(b 166
(k 0x1bec69ca3a4e858e5a9ca3a99224cb232068c8ad40d5b3c9a65981671d82a2e7fb3d4b3313214f96c5d1907b69a76725982e9a69d2cd334963b1b)
(k 0x2862ed3314cf0bb69855c0d1d25a7e9fe92a3a8da2c14b032ccf2c367a1e62c644959e4098a7da1ee7))
(b 155
(b 166
(b 109
(k 0x9cc8d5b52c34d4aa5a33132523ca46a5c0c40632929fa86853d5f0d44d39455038ec6c576028ca368e8a0c055e1138eaab415760615b014662b2b)
(b 102
(k 0x1f696c4d23455010a14055e8aa331b30d4b14aa0a968da4689c0c04b80c755eaea5a619463c9572b)
(k 0x106b328cc310d91a5a8ca9623aaf30e56101599628b1ed0d4764a6512b8ea1a91a9637a324b51922695c74ad94a56c36664351b4ac41ace4a7309cc4d4a57912a58195565795a8b20e56c5)))
(b 175
(b 109
(k 0x13d137206263f5499598a9117c44d32ab2b41333946e26568ba599f68ca46819120aec766f13234aea728aab4e995b643586b4651b4ac3eace2623295a752322606cf)
(b 93
(k 0x89956c53ecd946d030995799e5594a0f33756c5cb10cf2ad0d89a06e9)
(k 0x8b9566b4944b11355a0674c341324b4e9562e90e5995a629a6af089a049610340d050e928be2273f46d034961a74a8489a1a95874abcb3494b16c9a622e74acc9d2c59e13b173a5567b)))
(b 181
(k 0x1ccaf9595b133a40afa564e9fb165650a2e899d256bfd1d2324e8e948d423d90612aa54ad1b2254f03)
(b 184
(k 0x59956ae90efd2851d08ba6652a4f3d458b3618a5cac9d2949553a361418eacd613f52945430d4a5492a5694e46cf42ad164a9425693a2748d53c6606cf)
(k 0x116ad23428d1ac31164485254ac34688d56a9c7da3250a2a8e99ed3)))))
(b 131
(b 166
(b 176
(k 0x12d0875292b1d22423a7ba08506271d95a741ed159692a8288d2cca52c63add)
(k 0x3762289cacff11d579431543444e568accc23aaec453a6ec6c4754a4ea46648a102ea769e92c74dd8d852a5a8e962b99d44b5428ea752332656fb))
(b 160
(k 0x2562e8aa1a8dbf51109586889c1515116811ee662932d8b89521c83224bb25ca52bca96ec0cc5)
(b 184
(b 170
(k 0x12b26446cb53545525574ae858cae5add0995993a558d25494a5889d3751a28cab2c502e7)
(k 0x8694659a0c951ccab2ec4acd937d9e3161e4a91a8abfd1b040a8cb32c4ab2bdbe8da2a1bc8122cb387bf43aa2e74942256791bd3a4554b43d294441ee9641c750511d5990643d5e54cb5bb03))
(b 136
(k 0x3a57677ac69ca2aff03d966dd9593a449565494b033f4df46ce7)
(k 0xef3fcdd87892a0c6b1ecbb4749d7d95e7484757645a8c9d03dcb4f2af2941760afb37d173f4ef3fca146cac4b45461a92a5a41c3d2948d1d44517416568a9ba779bec5)))))
(b 125
(b 166
(k 0x256952852d4cc4e6368a896c6d174552323a2c95e9d95bec2331d5292a1468ca353a12baad75152731953c0cc5)
(b 160
(k 0x5da56fd32c1749552952508951d62e4ac894084652f394744e5763a8d295538751e47d1145d2851d05d528899474749c51e82a2a2f193caed3b03)
(b 136
(k 0xef44d05050c64df529b2ff46c12a793a94e429520f2451d53a468a12549d0a3a75768996679044cf29d25672a714e529d24ea8e549128da363303)
(b 184
(k 0x95a9cab2ed1709129d0f95853957394552afb0735d967031393ee561f6ef3f5b2576068d3a41e6567f877aecab49d157d8fa0d63ca5a8abbc53ab6fd3fdb27495d81a04c5)
(k 0x285f61768abedde7498a55cad1935d03)))))
(b 113
(b 166
(b 130
k0
(b 176
(k 0x2aabca731d45452c340bb1db095a9691d4b529768175471d23a7b95a7495a52aa92b9ca1aa4a021e566a703d9e48b8a851cac872ce5add)
(k 0x265153253348ca72248ea023784ec0656949fa599ba439431b0a74c9ba3749d326269990102ed3d3a5990f1d39ca7376360914ce3a8a9cc89046ab62add14982a3a949fa9d15d80a2a8ea9e56fb)))
(b 176
(b 160
(k 0x56a1546458fa8b8ea449cc174b14594a44b743ca9c1ed2d1f4f250a7501)
(k 0x3746581550a44a8c9d6e90e14f1b0fb49d5f51e5a91b751b2b04ecb4f213b2b14d4a51b8a8416672b4e65add3a83ca2a9cb751b13))
(b 175
(k 0x12b0ce116992b47b235b255a1a9d3f48737c5db14b33b43b8ba09933aed1502ed25324491ad99596676a9c1470f3f4872ee56e9)
(k 0x23626d91519595b0d069aec3ba22dd2ce260a34ec14d744cd30ad39e728296643a52dd95becc53b409d73ce4a72ce264e5157698a10f4c91a4ea5ae737ce93142361a53c5656fd))))
(b 107
(b 185
(b 111
(k 0x43d010ece72564c9ce6b226809022944915d5a699ea8b12b74a068b9ba7a92b45c81a7642932dd2055a7b)
(k 0x227032641ee0645992ad116419ea4ccac769133ec99414ef3f50d3b55a1d4997aa6e699cc102b1898a77a8ba469a6910e9569da26aa73a602739ba77a0a52ca92350121a8c9ba89ab49d819eacf))
(b 197
(b 176
(b 166
(k 0xa58e839c4e5646ccc1ee568e9aeaab750d)
(b 184
(k 0x2b4f246a1d4d2c4912ac065558e67a2c4652556646b3c4f4ad3a91abfa1e9ca3add)
(k 0x7b0a55687923632cf35c2c54a1cc1e67658906bb8b6dd5693a08b59906338d6dd46cac438f258895b3d4156d170b1a3a3add3d86e9ccab45d5aed)))
(k 0x3745693a4097a6e9fad93b41adea559a67e9ce938938d72b44dba5ebec2b4d795a32469fa6e9f6e9))
(b 181
k0
(b 203
(b 109
(k 0x9ec64bb4d4dd40482a06949fa122352b4993a4ce2ec5f80d741ed2a5699a5d6022308eb74e648a0283033a34f239889bf50140cf54885caec913ecdd3d4cf1cd326b)
(b 157
(k 0x257133d5233b4cf3f50f12b6c840c4dfa46dea7699f3309ec4dfadd)
(b 85
(k 0x80c5d051ccd333d1b2565dbeced13af50ed9ea327aada80c0c08caae274d4f602e90a6c4d1111933c74f55b606dd)
(b 93
(k 0x898ea4091b033f440e26ed34c23b0339bd43a90e3293a2e91b010ad57555819f6dd)
(k 0x206f53b4dd0877e9422568bc04dd40ced5dcf54d032c04fd1ccd33d4dd5d8227036bde4ef8e83a602bb1cc37e2efd3743a4dda590e9590246c0e7a6b)))))
(k 0x12720602399de73b7d053d4dd12b399ce699bb0f1de8082ee3b5d39cdd95bec2ee32569ba0f74111a1193da363a7eb765605d42aec37632a09ec8b405da1eca08a0cad196ec750122deb03)))))
(b 89
(b 111
(k 0x56a96893b51343d01112338dd4052e779433b14e3b92e7ec6c34a02568d68688e07b3ac0d014b856cf525435017e9ce12add274e729c390ad7da25df2b)
(b 109
(k 0x1d3131ccf512d353650143480a522068b67a723990344d0d43d053d5ba7709644dba3e8e664835cadea76bbc5686eab4f54942e37a022c3135f4dd4054d12bc7cf672fd)
(k 0x1a49d0359a48195a5c891e41a59ea90e9678997ea523ec4cbf4c94edba21a7e9ea4b1a47a8967312b7d9fa8783dcacf543606dd3b52ead13d4b83d4973920aef3984ec061aa1)))
(b 109
(b 151
(k 0x44c3d63a8995a2b513234f54ac0ce943c4ee2602ecee1ead5f50595a36fb)
(k 0x11b4ac95081a2e6a39a0a7393a7ab3c465ea89a023fd013d4fb5687aae4233031b8f689a1a6fab656d904cc045a379333152a1ec893b4994644adbe819028cc4d5aab))
(b 93
(k 0x257036e99e62ac44e5ba74a1e8098aab080b3dd2629da8c9ea232cf3d4fb39a522732d43c4c52e73a7aa7bec7943519415baad)
(k 0x1b2399eaad0f546e067d9ecef404376d28ca724e8a2588ba808caab)))))))))),
(b 212
(b 125
(b 98
(k 0x25c9d1fcb3234690737cac41c8ba469a61da69adc9211a9f194b134ad41753646896489a2a5)
(b 119
(k 0x3ea5c730751bac4490973a9664fa444b876c2cea46a741bc6e468d2075958dc8f27cca2569f3ad053447325c6f2ccfaa5)
(k 0x9f2c4912cc9d09d469464892e59be4a5097589663e88f4fc08f198dce6652349f0ea2e8de7d2cd4ae1)))
(b 160
(b 114
(k 0x7c916551a4a116c9707d6aa2a4bad423ce65a86aaf542579461152f2d07d4f92aaa92e5195a7c95ef3)
(b 119
(k 0x1453f89d4baba50a6c2b616274e61a5420f2751a4651f52f2d1125093a4b8ad2549727ce6f30693c4894a93ab5)
(k 0x1424b916b31ecf326ca32fcaf2243c55e9d2d41a5165a93a5097a378ca399e65197e9508b4aa26b689b4baba5a9e64e87f1ec974b55722cf33fcf2ad)))
(b 132
(k 0x1424b8f24c9e64d8a3a6d57194f3042e146acc1bdc23c93a4cabc1d4651bc697083ea848926c61264dd1c46546ad43c9064e8ba2cc5d469e6709fead)
(b 174
(b 196
(k 0x16d818aa7092e9b5141cd4a2dd2a4b95a4cad42568ad1039ace229a9a2a096a75a3e2ee7d4fd8fb2cb42dd4a1a44d2b4391e52a579324497a57d775fcfaf3)
(k 0x1671f58cf146cd316a379224d85bc0cd2439325684dab51ba78b72d5a755098bcd3553e3699a5a56b85070b39aa7e8889b94a0e9b82667f4f41cb31a65af9))
(b 188
(b 76
(k 0x973cca503e92b551951ab52f45085ea84974d8a56889ca356a039a94ca4acade6b713679894ac2a52846f2252b5a97ee122a9cae67c85f20c9595966b1)
(b 69
(k 0xaf9a9f41e51a0e12eadd4a59a6c992c41c3352c54a26ae13e51ab50b752b44091b19d56e4694a136a5708af2f47d0ea4d8faa526656f3)
(k 0xeb12b75a2c732fcb73449706f234875292eb50a570a9e12aa52447995932f3)))
(b 195
(b 76
(k 0x16e58caeba6e9ec25d4ad12cc599067992b20d6268a2c2350e6a840d2b3ea94975b9f2b5091598a55b9f270881a34b75a92e9b)
(k 0x5b967471748753cd32269695a4f9324bce45aa2656b846e9367996af91164d9c25b92e2956a438b7688753ac97385e72b))
(k 0x384ba3acac99234ad3e50b)))))))
(b 202
(b 164
(b 86
(k 0x2e6a52bc23b17b99326f04c9a672b19c28eacc5996e4e95ed323a94975264513b9532c4d32b09f5892e5b9424e9aaed)
(k 0x8f2c4af274912642c51e4e828c2e733f235150974c92b264af09b5ba94bf23cba34d3a2a8af1bcb34e51d23d1b571011f93234868a3a792868a1dcb71447958e5ebd))
(b 196
(b 114
(k 0x3aa24352745d1a40aaad479424f9aa4b8d2d924422cb6768ea116d5349867d)
(b 154
(k 0x3aa94690d44d13e349127d)
(k 0xad2c8ba9d1b4bd24499044a9439a75635b9323e94216e9d264891f4b92952e510d55e9327592eff15a8a91e519721751523eae5782892c5c93234a6c25d728b3e88ec6d633fd7a79)))
(b 188
(b 154
(k 0x2bc910b5476e67d454b116a8e9ba69)
(b 114
(k 0x38dcc891d47d0f23a8be3990eed2448d0a2dce728e9f269)
(k 0x990b75e93257944910355ca2a2dca53e91e294512657a579e4b1aae8ea2a4d85aa3a8f6c8d27c850d8cb3434d3375012c2599a66ec74fa8d)))
(k 0x57ca4d9265331571f55364a665884c8bb571f4b1b59f2ed2f58b04b94b4f264af3647d2884cd5c7d2f5fe0ed7fd5cd93c822726ed4fcad5889c966d922ab09ba59a735734d1b0b))))
(b 197
(b 196
(b 174
(k 0x2bf495053f1324a962a795a162892b67e8f1224cabc32a669f9d7031423490e929aa8887959932bd)
(b 146
(k 0x2b49d03fb553a51942b72d49914f56a26217599c8fa81a66b1a5c284f234912b1)
(b 132
(k 0x47a94a326ca120c9d264ad1e426cea328fa5a98697)
(b 160
(k 0x2bde6eb07f5e8ba3c8ea4ea2615a7f27479286c678adc8314f5e8ea3490eb140ca7a7e7ca22ab8fa97)
(k 0x70a9511594b142d534744a9364893aeb075529623293ab53441650e23a954e5113a9665a4b1348fa97)))))
(b 180
(k 0x99bfd132c497264236268eaae7cacc9fb4c78ace8ba3eab9fe3c962ed)
(b 164
(k 0x53ced585152bd453fd292f5315550d484c34fd03174d3179a7a4b1312989ac2a79a72f)
(b 156
(k 0x56d8c5d4ccbd2c50711d3e666aba7e83a3eed1a48d)
(k 0x1e6677351ca79ba838f31334c44d2e05bbfd1db0ccd5751d4aed0798b80cb9d46cbcff4fe06a79c214f54d4139ce411a8f4555a508a13e95f6389b24f9)))))
(b 207
(b 113
(k 0x2444ad22f3144ad264872d4080bcd2fb9c6d1a899ff0d0f12fc6f8e8fe4d895bac6f7996ac9)
(b 101
(b 203
(k 0x20c42c6989add4f4343b542669a2869e4c920e379721cd665196e56a348688eb199234aaa39a1697)
(k 0x46bcd55434ad1634b86aaccf2226b341d1b4693e58d1b234f15bd7416b455baaa4b9927cc5441a56237352850534446e9e348f289bcd6ebd))
(b 117
(k 0x234691ec5f069589c27d076a7c872849d25d393e8769a62a449feb71a64c94a7faa644a260467d2dc691bc977687ca24ad2552b11b469a5b20739c8768d25d928f)
(b 141
(k 0xf10a55b92e6923c349120e6ad25e564ca16d9)
(b 85
(k 0x87419a425d7e4f9ab0d2dc99a1a1f90d4552ea28b7799aa4fd4516ef3356baed)
(b 165
(k 0x5b9f48f0575b9fe5999251876ac55d3251e869cc97)
(k 0x11f390ec7d21c28d2e66cd946cc91d9cc39847d75155f97a576c288a7283097264d55f858ce5422993e404f9474a12b4bd0b14a9224e9321a4c95095a4fce5070d)))))))
(b 177
(b 196
(b 125
(k 0x478fae12549121cb928c9d0ea449720eb031947d27c8f529a614a751453ab7112348ea3e93ab1)
(b 132
(k 0xad2d46508b5697283)
(b 146
(k 0x1e65e5cbac5693a859425e972b7089479466a93e4eac499)
(k 0x3aadca32cc9f20c992b49d26c2d56e4195a5e962162833849b9f9a4af97aa7a620d3032b4b1106bd9fa6aff16a272b722c9ca7eaba6cb5818ca8e826d4a5aadd5d79962ed))))
(b 160
(k 0x28f1f44d4f58cf952472ccd1d2c5114d498a2e99a9e8e96339)
(b 132
(k 0x1395996af1474ad3951f15a3ea2a9c94a50c4c2c34797a3eaaa7f03)
(k 0x28f0344d330b785a274f22628ef1224ad27e0672a7e7c9a478bfc2d5136ea06d905d78a269c8d2449ca999f285829f0b4eadcb92cda6c3))))
(b 142
(b 217
(k 0x76afce664a8c9b136a50eb8eadc11291458fe4d97eaf09d2956e4b9320d24d8e71b42cc946ad42d53a3990e579225c946c3)
(b 222
(b 196
(k 0x20caf274912e4b52941671d818fa9705d5292e7f97a4eadc255665c94a09b16acca53e87fa8d7a79)
(k 0x27e9cc0ced4ccff3e49a846a948722cfd09b5994a689e6721fb254d5f220c9f2e4992f4398f2a32bc4cd393ba2a57a963b1b))
(k 0x2372f51d1309aa3636f94cd0b0975c966579866896a43cac529663992e25d865e8be0e699244b94184bd7af123497324c35184ad225d21d5f1d0e64b89716caf8e89d295a21f49b0faa52bd6ab7)))
(k 0x5d28c9f26ca12fc8f3cc08b9fa0e3a518b63b52b4da7279ab44887d21c9127d2b8e9864dabc0fa32a95c24b89c8ba4f8768f30d074551ab5)))))))⟩⟩,
⟨⟨(b 146
(b 124
(b 180
(k 0x2030925c8724c9926cb32bcb709984ad41131f7487640a664788d4dd0184a1aa1)
(k 0x21e80a2c852bcb7212478ca8ba842ba9a99a125891e970a183a1e4ba52b5142479d297a668396e8b822d2e5ac25050971e4eb172155aed))
(b 160
(b 119
(k 0x84a748504da14b5849a54b07b4a6765084b4ae974bdd6ada0a790b52561274a2f0b)
(k 0x16a992b47942c112f984a967ea0a97ad608b3c913092848125616b10794ea0ea7856cec9d4ce4e9785092e992b49d56c5695ead9e62e58bac8293a7c93285ad6095859f2b11159dab612cb))
(b 178
(k 0x1e606eb0af4eb2cb53fc2be167c9664b9d6848f93fd095aa3442ca21ec59414b5468725c922b7)
(b 190
(k 0x22e12b132c3256a599629d96e1cd09206168d07984a1e5884ba044bb24b54edfe7496ead)
(k 0x59c2c45d9299a464c846676939124cbe66e20299bfcfb0972de3282a1a4c866c34975ad29414795ee12f945e9ead)))))
(b 121
(b 99
(b 171
(k 0x2d495274ad23ca313d496c685a3679a6c8b14a70946c3)
(b 186
(k 0x3c4ad38426e728c8e62d916eb30c295da649328da1b110a64da164f8ca518ee45852c95872909f94a4a8ca622eb2944525464a6384b796936f3)
(k 0x75a6c9f32cc31dca34440e7339ea5a9296aac8ff3acc34a4a36291e0a69f3eccb28c9b4b5e703)))
(b 159
(b 171
(k 0x4f5174350f2b4e131478a3725)
(b 107
(k 0x41d3a629e698c0d2346d1501d9e6ba3b519798a538587170adab8766294a4f95f0d)
(k 0x4d56e928f6186a545835a7c35a2e8b1079aa6e728695c4d85762e7b3cd0d2398719045c1445c650f48d29aeada46d0792835c0c9b46e7a28f195261a87)))
(b 119
(k 0x87294a31ecad27c09f2d9a9da92a7a888d2a14a402d4a26c9f214951222d9de5239a3213181aea4f27c9d51942f3)
(b 154
(k 0xdf252848f1cc2951647a4a23c14c51593298a82847cd50e0dec594ad5110559a86637a22908137172da94a92d6521318dc5d46f310345cb699946136ed28de6478569e4a53cd16fd)
(b 134
(k 0x11f41d113b52902349127c7d465493256bcc7982dca4fd5690e3793e8b216889e62b90e3a517414ff0ecf3518faa10ed4e91a0f68f21c81274fd4a55ab5)
(k 0xa396a0aa120a8ca52b54447320223a32f315afd1425196a8c8de2d46f16e520ee8d12786a32d326450bb5e610d9cbb5250b65aa3251b15faf1))))))
(b 171
(b 96
(k 0x3acb1324fb2727599703304ff058b14eb45cff8d9970f25410f8b9833786897c95a646bc44266e8fa668398af909b2bcf930666112b92be0621292cbc2b6f398c5c60a4aa6a7b3750de2e1)
(b 101
(b 154
(b 107
(k 0x9f84ae4ad314a5304204f25691a6498317)
(b 63
(k 0x1ccc5354c308bbb66e8f9032bcf19ea6683c24293092b5daf3)
(k 0xc345d253cc3b27caf1458b92ed5059a34875a8e62964a4bc24469825495a1cca94b967550b1bc62e6a9866296a0f19bd552541e1329)))
(b 124
(k 0x14a571e4a30b53e8d30f2352511584be48ba4e7c9fead)
(k 0x49d55435374950709ed1d0b8f9f29ba0e8d056c0d1b4bbfc41e1e568792b5da92bac5564a79a2e9ea32a193a2e46f4658a4089cc5d2f49c9f4dddaf1)))
(b 91
(b 179
(b 125
(k 0x93a5e99c350731537385054a51f1038f9f260a1678a0e7f98b3d2964a8d27898325)
(k 0x2a43b4a6518767cc35552bc0ed625295a1db0d4dd0712f78a168fa073d29870ac4a52154657a2c4ddda8f8819964a83a7ab5))
(k 0x61a5c8ca0e9e9fe5353d70a1b330ad3fe068d9d62c4e129b19484af78b1413983d651949d37a69d6b689cb043b672f150d3386aab171fe16cb5324a57096246dd6608af2d4c322e8cb85e325))
(k 0xed61a5caf16c8f06095c8d52a2c46e4a25ccb2c49f769fe9504bb161a60a0e4fc3c09f56d378ba94a941cb17690949d0f315370f32d48b529524992b1778861a5c9514d8ba9692a86a52a606e1))))
(b 176
(b 101
(b 154
(b 179
(k 0x44a1497334b5246f141c2be7a8ca0e92c6c4163e8caaa88a5292a0ea5)
(k 0x2b42365a731248f15c2d51247a3619a974d4e62ba0a0ed2b9d445224ad52c5d3d1429492e5ac94465295a9421d54a4895a5189e92d2ec5))
(b 119
(k 0x4f494d325d0550cad444f312d7f9e6414f384c7ceb24e2c8f252c1c45dd688a8a78a0a237297989e9cc5b3cca125c9ec4454e7b292d612ed)
(k 0xd331412734d1e3e7ca3283a34ed2b4628972b4c5928b325cad8fa1eff04bc3e4a12f296299a82884c14f31e69776bc422ea551c97768a525d5a8791aeb)))
(b 91
(b 159
(k 0xaea7aa4b85555b49f1ed4d56d0d039d255b9693ea1916146732767a4261aa6bb484a7a4093aa6a2f0715a52a1a57a0ec5)
(b 179
(k 0x83d4e7a50a2c974b4e11cc83a4b11116a48f6929870543446a0a11b3d41d193b49ea6a8ca0ee143501ac92e15d5bc1ce11bc812ccad3b652b5)
(b 154
(k 0x334972d45aa6a82abab6a028ca2294aa64b852b34404cab528e9b17052cf4b64b8de5b94657986c5082ad56e9499a3785ad752f25)
(k 0x24b110c5a3a36b515d8392e69cec5651e8f95a92a4e2e8ea3490276b2d0522e5691e99a7a2dd8a409a6ff16e829165092e669a6f1))))
(k 0xf32946525c7321265ab62dceb0b71ca949d3251b073fcf11fe78ab697b4c1fea15b9464698652b148108950952578d224709788392dc9f28caf2ce362e6610652d9d5431ac8b2254ae1)))
(b 181
(b 96
(k 0x4167284c6d333ec48d824ba665898b0f4040eccd609624ba2a62be453de666a2e6988d98317495093e66ef1)
(b 124
(k 0x16cf32b49d25ccd294eb046be4695a94a0ee9d25d095693c50a12799d64b9ec13b3966a0a7992e7594aa3)
(k 0x7cad4972b4793cced12743d333c92e74a4646a0eeb26e7999a28cf3334f25a98a34ca128d39468d3314a528d2ef1)))
(b 154
(b 188
(k 0x52d6c0d2bcb52cc295a64891b4303a9f54a4abb44254a4b96aa1a4a6908b1d5375299a5a9423c912c1)
(k 0x3eaccb52b452cfaad90256a1e54a4f232944ed12349923e9521823a9f4951a54aed04bbce329ba12ac942668adcdd394960af1))
(b 124
(k 0x12e4ea94b55b4550a5769e42d4fa4ec3c489e609f094a56a3c946114a5274792252eb708a348ff46d0b4694aa12125e8970f4452f4891a479155daa191a91a4aad)
(b 119
(k 0x7f9e26956d434dcad42c9dc7c097b9a363652c1c568d2276751a5275293a20a75275e21a4752b4f2ed)
(k 0x2b54aed41cd32325095a8d2364a95a87bfc4e60e568ad55c3b16c6f51c7d4552776bac5cd8a3ca9e4089cc152925c6f7691af1))))))))),
(b 154
(b 171
(b 109
(b 185
(k 0x2c66598295a44692ad4b254c3)
(k 0x4dd967d30d271ac8f28c1f60a4690661887a6e8ca829151a4a4ad149ea9681a322824547986aeb54227374891a8b92a20a8ba45462445b5751e23445e6e95a455f39))
(b 165
(k 0xf78ba94a943c4592ec70b14a84b6e632c5c1bd6f134ad4a549f48c9194b4af8ba2a24d1989a5611e57967132ee1e91)
(b 186
(b 96
(k 0xe75b4dc2a4afa69ac2ccae39a2c8f)
(k 0x28c59843b0ca3455563c992952bc083248e4611e69687840ad4971e4499baa4c1051a5abb2d843aec933591e0d28f1d4935a832984752dca323d160ea9723586a5))
(k 0x871ac932d41ab13455193ea3c734b49114a1eeab2a48f464d65b84aaad86206494e48f5a87ba54912948f45c9449d4a909568895e8a84baacaf2944fd2652cde262d48b25c7d23d2d30c52a561ec5))))
(b 176
(b 193
(k 0x93665192ad390bb9492e908a9639560f7114e50e8cc3c24dee94a3263d2c539564391a21d0f4fd5323)
(k 0x88a1cc74a515485190b1418f6599425596a61a05490272b7aea931122b29489aa55855c5632a711189a42091aeeea89a92adc454b4767a949ee15261a1c34aacb529e3317))
(b 131
(k 0x27b210ada6e918b98a0d2b145c7d4ac4855e8ca569179c3d15)
(k 0x1314669b170c3454af28e567ba7e22ca92548120c9129e2f054444a56e578f30f349a2317525ee53843b14ef24525524254d51deba9c91e57caca3292909ee116a523c8d244a79cc5e0abb))))
(b 160
(b 121
(b 102
(b 119
(k 0x485111179ca4207d8db165afd0798b98a3ea5650d2b2e96b04a976063e9df5d3a54f14da4c5ca305)
(k 0x7ea1b274dd050c346caf82a4e28519476173f11937828e0b1d35428dfa869ab393c92b1709c9e4d548529256fe2e88ba8d1d3ad2923cd5a3a4f030af3c8724ca1a5190281893c0c793f4bb2b))
(b 98
(k 0x1ab173cd214b4715754b081d2de65d21c4154b178e28690e5ed3c8589a309bec5)
(k 0xca3ea847929cbd09a3597a3e96e14e7d3f52b40c932e9371750ea50693c9d27992653aa4475e674829e965d1f4bd3a6564383ecdc652f62e99)))
(b 131
(b 119
(k 0x692840eb179b9e61167589a9493)
(b 105
(k 0x25705465033cc8ca828ba6e2365c9f4a56297b49102529524166e5e98a59)
(k 0x2c4a540c814344352e4594a5895e14a751bc692047b20c9911745abc97959e446606aaa6275aba908aea2c838296a14ab12e497204992a61a87)))
(b 141
(b 119
(k 0xfa8b90e81a94a125c21e2e950a4c6dfa89a2a888afa2e9f9d57f176069d)
(b 189
(k 0x89a1a5385393b4781d0426e975494253c5c4352e479725394ac5)
(b 203
(k 0x50a04ab274a512e4e90222e973488aa93140f70321d0da0840d0e95a8c8f748d23548362ac4c111551abea7)
(k 0x25a51bf5054a50d14b88a5a9092786a0a47a5488a1aa14542be9ba057210e751954a1fac53a50d4554b29d622962f4a890bf47b44d154dcc50793bc153b2b))))
(b 111
(k 0x11710388ad2434fd45e5a77a62a88a4a84a0c4d373164347095458534df1735ada454f609d50a8cc52be1a53ce425d4a8b843a8d02172836294e226a73152a1ed532953b2b)
(b 171
(b 91
(k 0xd2a0ac49d5751722e5196e1149761d24a6a4293a7213ab749c9ea9b398bc4c226c95053a409197486b1f49d35c992a62f370931ad6e4792a5295ec5)
(k 0x2bca723c4c9aa4798a4ecac6aa5453a92274e945e6e798f329c5a9e653a76261e69d2bd8ab7))
(k 0xa12c4a929416e75528c954c5c222b15196e2c64254a32e90b71ee0a86afe186b7a4a3212d75adcc34850d466269d))))))
(b 163
(b 130
(b 131
(k 0x10f0835b9565da74b3020e1a815891d4694aa59320b2834ea32a1)
(k 0x4ab0d4a4e822bdc834349d5094ed102ca0d3a4b835b0c831f437bdd2aab2dc25d214650f475ee11953942950a74aa75862756ebb))
(b 124
(k 0xa713a53835ce55d4552d86a44505028b92513a92cac41c5cf750aac48d4296a728e9eed1)
(b 184
(b 88
(k 0x8a820d2b3943d5d257158691e61a446b14e8790620d421067145cd6ab145484f261a5a5093ad106b8ba8a90a5a24ea72741ad4f5d61aec2ed3a58966499565a8b52754934446c745b45d42c7)
(b 94
(k 0x50b44b7464fd4e42dec2478bb4e99a8acacb32564e9428c966c7)
(b 82
(k 0x122c331cb7106958f28e96f170915196e4aa3c61aba3f62a176a39ca3a479a23e96ea70bb4aa3a63849b1d6e2dc5baecd12ae569d)
(k 0x3ec9294f0f49c276ff1704ebf6823e8639e5214b62e65cdc950245430d32952659a24792b4f))))
(b 196
(k 0x51cdcbb4b4cb4947e9a2539765b156cd0bb519065396a55a7453a1a7e9a2638a331d0523d5d4b55f48cb628d0530c8f3ed152dcfd4e99a8d)
(k 0x63bfd5d09da7a3a92c34fd0a38689d6397653c3c176a3294a71f4cb2ccf20da1d0977b9f51520d420d6ab051c752d3caecb32d48329e1f17)))))
(b 145
(b 196
(b 130
(k 0x13ac32848f25c99344b12bd0d097588a561a725ca2a2655efd)
(b 100
(k 0x15f414dcbd3cd2506b5196a274f357bf47b1a41dd7a5a906d114521d4625af33ad5e4b9aabb)
(k 0x2455f2e44d48c51a740bba9905031cc7d4e90228d7291843c5d033cce91f54a21ca316d0323ccd1035ba745b91e32abd227512168a1a3e82cdaa51c34fd2bd22c1)))
(b 184
(b 171
(k 0x7552b54a32744f5aa6191a6293a95454af15292a825a98a4e91e57967391224cae64991e8c8f3274a340849ac49d629670f)
(k 0x2cd5d2bc53e829bce51513a2bcb328cea3491a8c875a5305484272758bc650ea3c0c9ca421ab0543457c867a15250b55214089cc5d2d4850f8caec2730d2de528e92660a62d1))
(k 0x1ef1759d5357549484a1474d122a152912ed3a929d30d09ca95aa5ea2a579174ddfa6896ec10973dc8f30dfa0dea525c2de0a7ea749911d6a86f4fd424b987194357657b1503)))
(b 131
(b 189
(k 0x106872ecb309338a95612744e8f6418d61047d16c6b50ac4508f6438ba5894ab08a549966af)
(k 0xd6a525caf1324ba33392acb306f96cfa5793a107392ca32a114a50ac21beb1264a143835a0cb15782056a55a0caf4ecac266be4e8438d643284af58840ae4992bc2c502958ba9d2cd070f))
(k 0x20cb54a9631524cb9294a72ec6b21c4994a4a9064b8d68e83c9f4952754ed52cc2d4a73e811d4e3ea546b264b155a3ae328413b395d966498a52350e5590650a3aaf))))))⟩,
⟨(b 159
(b 131
(b 160
(k 0xeea51f48120c9b02eadcb1225163a936409335dc9b4ac0c24912284734c880a2c95264f272b644de2e99a068d899a548b1d4812dc9b89844c0c952a49b5065709)
(b 178
(k 0x244894541b3134c91272c3ca50ba408ee529564cbec5b94a509120ea992348927875518fa1d6260e68d1d5231b)
(b 142
(k 0x4b5ff2b424fb21e21f253d49b95a1aada5ea1a4e8ea2a2dd0f89a46c909ba74ee4888ea342ea459250956f10ff434721f48d28475256271b)
(b 166
(k 0x99175092ac95224c93ec8482ec2499649564a8574bb1d4bc8914ca1504696ccad0d10964936419327d9568692ab3)
(b 184
(k 0x796cc04a1254cf0f2529323a98a4acf48d079679320d94c9d4651f4a1254963481d5b299234c51ca132b11b3b8d274956969fe64a0684acc339322d9923995681)
(k 0xf13fc8d4cd23395433648131420eaa87a5a95c351b13f2cde2679ca919020ee7d9926ca1f5d28272a3b2d4565701))))))
(b 179
(b 160
(b 196
(b 113
(k 0x5b6069b394f5)
(b 86
(k 0x792326cd7cb0c7455e06fd2ace12beaba96e51e2708f20f341296269b)
(k 0x9994cc3177a5a9eab8f69b15656a3a7e99e44d4f3843f8f6298e6354dc542568ebfaaa99a3aac93f2a465af8bb9ccfd314adabc0ce5)))
(b 184
(k 0xe71b3d4a50ad3baaccd1559995afd0791a4755ba6a45dc215d9ea7d413bc52de6729b)
(k 0x4e5eb175054b51d3f40d2d4751b2369c8e14e67e629ca56a3a40cf555667191ca7f85ea6d332b62e6284dd1d7f15f8ea729f1fac581cf44e5eaaea3a559b27e9391f4e12bca9284bd2b62f37)))
(b 166
(b 196
(k 0x2bc7d0e13ebfd2f40c44856974cd3c9424c972d909959a72818831cc7726e2ac9095bc89c9cc831de2a4d955444778195e25e11139a493f353bcfac3)
(k 0xc91155ba3b371f4ab3948a9cb333644be72a79566496669c4c51e7259a2703))
(b 154
(k 0x1f586fd3950f2bccf3fc454c31f46943d577e9ca26d1743d561659ca6dff2b1368a95f1b48c4ad4a09f8cd2d27052a6d1db0abe9ccad862573d7f9ca2f31914b4da8ea4a832b077a0cf63703)
(k 0x2c30395a66a5a369b9a6cf3f4c50c97e85292ac367942569b31339489852aacff95a7e9aa466481e5032b304ff43c992f4ad3a51d48db24adcaef))))
(b 185
(b 171
(k 0x95bb4ef405134654102e579f68d896bb4c94dd1b41876cf51361ce4959b28d93f46c89255da067768e73d4647f61adc709ea89a6e8d8831d4812246776916a3)
(b 107
(k 0x475373fcc939a8266982f504ebb606cf186769ea64a6c8ea568d9724c840e3a7319d92bb)
(b 83
(k 0x11910325b3c5744b50632d9474ef09ebb5b2819ea1da89a4683b65de16e2d2b4256eaf58c9cc198e63b56d4f4ef4642e9ccaf27a6c066ad3989cab4ef46501529c2ab)
(b 163
(k 0x7a92a41b0cab3a412b133990666a4607939b0cb720e56d9)
(k 0x186cf14c833d4ab1ea2ef03769c269a0ea0aed01056aedda9aa0229a0e7a876c0d85304e14d5076195610376cf5414d95c3d4bb9c936558e61d8a60fb031cd6f19)))))
(b 203
(b 101
(k 0x7693c29c943fcf414e2e559d219a5f1fc4f1cc536cbbc7d8d93d9128d92a6190f3e84b174f5819d2571de7d97a7699a8182269d3c982d940d86649d2a31e29e9d28184f3d8818cc7d3a58677)
(b 125
(b 176
(k 0x8d2549d33c653d4ac13f493f6568c99ae14cc464d26491299bd51d07e9e53a529551cd2a44a3aed)
(k 0x12b3d4af04ad031377a468ca668d95e0f32b0f291284b93041ce5657a248d0fd8da567d8381f49f3cc6ca1255dad911ae9))
(b 111
k0
(b 113
(k 0x2067f946649f6f504e9e2ed3ecce809febb10376992fd15a338be7e923264797a9134ad232441e53246922448e71b8388ea74ad27c99405dad9)
(b 107
(k 0x1e4ff4ad1b2ecc93ecfd2f50f3c4e904b338ee2f8fd22c4b334a63d87aa44531ecad254892650739976d9)
(k 0x81bfced4d446e06769ccc907699d064a9debb09d3267a8dbf41ce5a4aa3a5d9fa2368d254a6d9))))))
(b 197
(b 107
(k 0xac9fb033ece904053a7719e828e880bb4ef3d5fa66b641e57a74a6c15eed6ca1a879d2365de70a0673)
(b 171
(k 0x1e29b3b4830ed5797d031018da1e7d9929398681adce9)
(k 0xed98c0d3d434e914d80a06709a6559860ba7ac0cbd4041138ec05b239936af3b9d349026ceeaf7a9f65599e1c349324ab434ed819d2b30a92f4e94d80bf1d619f4e96c956ef)))
(b 215
(k 0x41e4ed93ecf1324ed46c2ce93030ef939e2227614c50d3d42952a4da3ab35660674b0c0e6677dab274a061cb073b503384f54354609170c0ce943566af)
(b 119
(k 0x1dcc908cbf4bb3ebb4c322ee9083c9e2672982959da3f4bd8db6428349709ea5181fd9ec3324d98c9fa3f414b331cd8650a7b194bddb03)
(k 0x48c1cf549cef3c47d254a13843c5da89aaa13f1944cf51de3a147191dc8d314b3474f552656879422c34913e3bc64af554b34f4a370c0ce9))))))))
(b 131
(b 179
(k 0x14c63076aa5453662a88a821924f3b566730f948cd26ca560ab8e6568ca2659a3499649022948f1a4831cc893948176a8441a2a2988920c5f1a49126542ab)
(b 164
(k 0x4e54548d41494f92268ba92868b67c9cb5126c40a027c96e4784e99c5323c9b264f22049317c992448f1cd433f45449a1a7699255827aac73454933253a8305b469627c93aa3)
(b 182
(k 0x64cfcd94b50728d0d083cb6568594672a1b270a2cad32ff0499f532349b264a0e52839a047d1a44c9b27541e5713)
(b 158
(k 0x9fa2eed49c2854a859021379c9cd0b3cc4ce5)
(k 0xe72b1ea143074cc9908dc0a024ccae5b1d3b44cd2a95a3a0998ed3d2b4ce7e1332b24ced205070f2408e68396aa196c4c5d9fe72a0e40a6616a992346989a4727)))))
(b 101
(b 179
(k 0x384f53fc1224b1a8faab23c0f22eab48d1a48195b64e9)
(k 0x39ce5451272e98696b64e12561a91e22e8f4344f969567a827c34ed17cab254831e672f1272e90830bd3955a2e3f88e479d24ad13265b315))
(k 0x9589c99d098aa5a449d2ab09591e2ad9126226ad02fcad5b096c9228f434256f117c8f434f54252211241c55563e9d20f3133d5072044a91a4087d23c5f3ccadb2c3)))),
(b 105
(b 95
(k 0x1b9f41a6ba11b65133b4cf244a099e769ca6c97c3fcd240a0ed1)
(b 89
(k 0x5eb655d3943ad027da0aaea0e768ef72a9a888a0b64c93b5ea730691f4e5ac9d6c48139da7d11c4f8e8231f4473be830d1ea77aea8d88ee144f7fb441cc8e459de278f59789289e47324e53bd02ab)
(k 0x8ec34ff244a92042f5ea8589942d02d911240872ab1ea6783e9fc6e13d4186881254891f5561ea6f1446941c890fe4abb4679ca3e9568139b0cd1)))
(b 112
(b 81
(b 65
(k 0x3a511165a2a827983c9fef32fd115055e364f3345115062a4f0d1279ea4d95e679ba86a220f29b7ece426e821b3053ccbf74a222fcc93f55f55)
(b 85
(k 0x23ad910d5e88e8aa8cab2a4364ed2f46e23a6c395da4488eaf)
(b 55
(k 0x8906d3662a869ca770bc257152e88e5ea6c11e0aaa8cf3d4d12ad118aa0c1daf537532af)
(k 0x418ee4f04f6495e4d86e518a30dc3c8a21493c33474ee5d1baa9095bb4c94d82ebd4cf2a4ee519caf32561dca32bcba89a0e6e90279952e3))))
(b 111
(k 0x2197c4943d13c6e238431fc691b44f1be2a9b07b414c6082a94ba33204558aa027706d8591234895ba4e549d3b554958f671a02aac2cc912f3256a219163255585c54ba83)
(b 101
(k 0x7902bceef35283b47757a2a86bccbd3c9024193c4acf32f4f27591e5b3443d56520cd18a9fa3fcfd0ba208daf3578b60ff95a16729748112b47e8a54bb60a7f)
(b 141
(k 0x22c0aa891a47f1e5fe0535a9548b1e5b28f43411f456c84734a1a83)
(b 151
(k 0x14d1d20cfd13c77444eb017eca8b3babc579b20553bcad4b3950b4cdea7e817eaf2b4cddb05)
(b 136
(k 0xff584fd3640eea5a9a770d0279dd5e2d5064a91e6f0fe0f2991b5fe4182fceeaf14c5b20e1b2b)
(k 0x2528f43492a8a23d920fd416575741d277697c3baba0ab051fd494789e8694641874a2c8f504793acbd2fcbe17a830755a8f28f1a5fad9)))))))
(b 98
(b 160
(b 81
(k 0x50656c7798a3bcd397e97f450f34e65698a3b051ea5965689a1679a771549c44672518a65f9fa79895c450d504372fe2a28282a3e433f49b63a4f55)
(k 0x13345b1cdd4749b2525aa3a1eab513345bf42cdfaab446aa4daea8312945a225fa7255a023d63a85c54266f54fe267fa362d4ab8fa168e87ea2cab32455a6ccb42cb54765705))
(b 166
(b 196
(k 0x7f9749922a348f24c95614b051a4792bf15266532f09b1a62a7fbcc348b145a16a091d398771a56a7e82d51252974c52655745)
(k 0x28f4b1455533d0b174ff0deb2a2a0698ad3d258e8693cc45a8a399e66f376ab1b))
(b 196
(k 0x42d565a8e7453cc0e586c90e63a956514ff244d93263e810ab2ea027e8fb79b3c1dd4a5f863b646945817e4a4d90c77558fb3fcf33243ce1e7f974e699031d6a55bfe8ac5)
(k 0x2cc6ca1681244f31d4599fa979e686b1446cfb2ea16a7b3cdd0d9b0ae61c8913f54f0fd41accc93a839b24d931cfd2d50b4099e0e7453edbb13))))
(b 84
(b 196
(b 81
(b 165
(k 0x1ca299ff551a4c930d0d1dc1dd7a518be299de4fd144746e27a23150ed1b89e7f85d649320baf53b986af)
(b 171
(k 0x5326d14813243f2a42655e489551bc274d8be1023f09d06b30af518aec3)
(k 0x1455fbfd2f3bca8966b2a2a77c74ed0777ac448a95e7f90276aaa61bac0bad928ab34cc7b7a9524098639463d155d26d1d50457c9bb2ce5db05)))
(b 113
(k 0x3b60a2cdfaa0a3a5f93261d14eb04d975ea61cbc4caa409e997597e45912549da72b241745317d9e7a9daa48459356517dfa1da5d1dc752649f4d85d17c9f15c631ed8ef3)
(b 89
(k 0xfd07d7e8866e87a7f31d1d13c2fa16978a287e409a44d7e89e759928b027af68a409fa54a2ad1)
(b 177
(k 0x3bc54c30445f2f4219167d1ba7e8a62f9a28f023c8629d14814587e649524fb1c132a33cc8f2d93e3b85d3f8812f49e9b)
(k 0xbd1fc8b3f426cb6c70bf4d8fd31cd13ac948fe759fa9b218eb3442d8de4591efd299872504dafc8b7a98e1dda221a4f8c61ba6c9133c76b1de715)))))
(b 160
(k 0x11139a0a99a3652bd4d9434a0c04595054a53651986478829fc8b4188dd155efd3cd0b04dbd62a4191e11e7d7ea1a3d4e53f4c94fca933d5f1d)
(b 166
(k 0x4a68a599fa4c9ba2ca734565e83c6c1bb4b4ce526c86ec6e5e41cb364c4ccf14585892acd1541caf0c64195e64dce371d)
(b 178
(k 0x73099a5a2661bf5671327eb6457b94dd)
(k 0x16685c6c7e8d26cc7d6753ce51a22370f7ea9e8691f72b142bec27f902999faa59ca80b3cdd1e61a4349223e992b330cd97ea0268820dfb391cd02679454e4af6ea9f13)))))
(b 70
(b 189
(b 113
(k 0x224912563ab1cc51f4649dafd13a52922cf0ed4e9161dc733b54a48852995292249164962f5)
(b 89
(k 0xe558a449d0c74e8fa47ad45e9ba0d2994ac8117cc963895bd48152c997ea2c25699599c67a9da0eed946ced3262a73)
(k 0x11e8b3f4913ac5ca6cc909b5e9463b91e630dd3b91e638458868f28c77a28b94dc143291e6899e7689d29536489466e87a98cdd3b993150be1ca8124515265461bb153b881274a52453673)))
(b 166
k0
(b 175
(k 0x7d23c94956c70aba096a83434d11567699e64a3691c5441d8e3e922af)
(b 196
(k 0x1fe992167e9fe8113b4c9fb2f2945a9f6b28e6689de1ff658283f23cb34a4c332dfb45086a959e4ca0a436aa20a891a4990fe27a52a52468af3)
(k 0x85bf4d9434e5204729327ec7cf3073a29f6799458fa0a92b3c3f6367290307)))))
(b 175
(k 0x16a813b4ab16a3b9166891f151165a956859a2830918698eaf18e1570728e2a1da86a2cab345060f33ab1c9133d5e4f)
(k 0x48ac45544b146d0918991272857a44a539505959d4690ee379066e95e798558389b154834bcaf0e6f395a644ee268599e3bdca5e8fd3cc831a27e97a5f9e7455d45993261c165681)))))))⟩⟩⟩,
⟨⟨⟨(b 101
(b 119
(b 193
(b 115
(k 0x613dc7d063b76366a98278a44ad081b751a3e8d256b24226c92f4c16e99e85)
(k 0x12e7d9a319354eb5e437089a14ea3791a629c25693e2ebf47fbbc2948d838d2384f53dcba67820af746c7e3ddc4571bc973adbac7))
(b 217
(b 160
(k 0xb29d174893149500e199ea0291e58e42a949d2562675095639b6379825c97a4492e692cc25daa6d9de63a327b1096d8425d2b08dedb3dc3f45a9a889dead)
(b 167
(k 0x236e111b8cb74569168893f07)
(k 0x609d4135668d1ec9f040dab414260e8c9c2306264249f444b61ba5293c5725c9f2ccd31b11937a0e609a25991377bfc8482128b6d9aa752068d8386f355ea348b315c693d5bac9)))
(b 205
(k 0x36c46d3e278af07384ef063bf4f71db092784f1bc3f45883b1e22424ff778bd4fd142266dbacdd22ec2a688495cb38887515cc11ed3e425df05)
(b 85
(k 0x8add4084bb4f58293d15759ba638ed4f9ab610dd41d2b3fe8a28b095a51176bbc46e2a84a5a1d992a6a22779ef19)
(k 0xf53b49718e2793f193bc83a328990a64cd44ae127b96682a426a92e6d84fc24d53dd11485da22ac72cdba1ea9abfd1577870b24ed3c4912a29abfcf73763385)))))
(b 159
(b 112
(k 0x4b47694686c0cfb3a43b64e82abaa284ae8aed436067497b09494256f5326123b9fe2d2db4ad4143ccb3061a92c543d99e72a7a818975aca386a4af7)
(b 115
(k 0x5141ee0a77c250d4946b0779ea7943612969e27da4b1d3dc24aff69a1a839ef0f1225248d46cf544e1260b84db)
(b 110
(k 0x3be1a69214c933d0736ce11da9f21a25709769ba67852bb50f70d243759e699923fcc94150d0db488f70995a3421a829e6568ea1e70831d848d15ca31dc97464ef8ac4c3792e8c93267902839df25)
(k 0x1ea9d26b04898a49ea86a3b093ec8da1a51c3d824aa94db))))
(b 99
(b 112
(k 0x22a6989b75090696da428ca4a77bfc770aab6e0674a1a8c8349b4f58abb48a9a2f7)
(k 0x813041f4957689a3aa948d1dc6907b709a692a261351a3c99e3b8333743e48a70a9eed0f186b4cd2a907955469445254b4f7c4a32b3))
(b 179
(b 217
(k 0x58656ed4351b27c5b08554a365a9b64fb84ff2b440d5a769de59b2c13d6a3cb04f50794652b54a26709de7a84f434db46c855a9823844f5995a8d)
(b 181
(k 0x4ad45504f73e50f034ad49e8997265b6cad)
(b 205
(k 0x152899663db84db09e4f9527d93559a34cb304ad)
(k 0x1daa925676a2664a37352b441d52779da235666597a529827a95b850b546869a34ed5497a529827a966519b65688db852b3e45ab6cad30626630a970859a151a65982569b67b))))
(b 189
(b 124
(k 0x10a7f9da8d890a1e93c351b598ed51b5515)
(b 134
(k 0x46d07204ed1deb51036dab4469de349da9295ab3)
(k 0x63c9513314899666293e3b88e2d8f651bb519046cde5ca4ac787a2a27ca32cdee52b84ad02649e268c278912b5325fe1deff54892a26d540cf73ed666e95a8d)))
(b 209
(b 124
(k 0x28daaa5089c35de214dd5997a4f88e51c3cb5384ad)
(k 0x2d4b33bd550b586952db04acf30d6a9ee6d98a2426f2a4a32547b4450d76bc4ad0958987736d5a5ab2c455b6599462365b2d4b93c58e454ff3750f47d07415eee1))
(k 0xa4a34fd494dd3c46dc84c73dc325e2659aa24ec1454ad28d213c61a182fd3bcc7384ad36d151c321505fe23692b84f1435ee6f)))))))
(b 117
(b 119
(b 103
(k 0x212a53d4773bc8d9ea76bf4e5464465fe84a3a7e90a72b8cf7)
(b 102
(k 0xfd7ba2cc1314ed354ef1dcf5)
(b 108
(k 0x3dcef2147f069638763da3c7708cbd4dd718cf6d9ee768de1ea6f1092785e379a485638ee8b0cf7fa0e7ba067e9f6728a7cac84b24135c67ea4a3ac6d031dcfb7a845b8c692144d354fb515ba8d)
(k 0x38dee77b743d5163d91a1ee8b3d55a778ea95))))
(b 179
(k 0xad8698276b949544ce10aab2495469623ba1a60858a543313c6f305aaf533c2153e434c167b6c1a4f6548de5293a4c82ceab1d3dc8536d1ac7)
(b 189
(k 0x7ea06dd1da468ed264e5609e265b54f51dc1a54a4f8969faff468ee7ba0672a1a236f5434dd589e211eff4358265b8c1328b2ccc92a49546cf53851a14aff1ec812248f3d5624e9e2c7)
(b 209
(k 0x3851edd0955849f7084b51a608d6ff7aa0672b8c1da9558895709e24c93a37b1c4798e7099e869badb)
(k 0x1acb13fc953dcdb3c44ab84cb08abe5aa31db6569c26f38c495ee3fcb12b5553050d719b60957f9baf96a99731)))))
(b 119
(b 160
(k 0x22ceab10de951f48f2143f4d283a2a829ea8982bc0cc73f51925cf53aa94888ae7aa7445495888fe4e91e4b881cc5213a5054547bc6516ad0819fb31484f725ca3355113d68a8c810b7d6dcc62a9f)
(k 0xd30952c6c7b95a4294b192267b9624e95a519aa3bb744c5fa849fe1fa9f25ca331d19426363b852a349f21251ab51b7bc1c25cd2aa93e3ba5a8c8b0c24fd465fef5))
(b 99
(k 0x1b70d28cf92549d27c1dd9e469ee6e8f7698691e4f1255daa9069436568c9da7b88fbb4cf3d52ab10ff74a1a20f553fdee60a12ad)
(k 0x17cde63ac4c14247710f46d827f95276898ab45b4247758a3c484d53dcb68a982182d531ca91de7e8ba4a8d6b13dcada2a7c768de26226a5682a2a23bb50f1ac98a1e3596d6218a123b90aa3))))),
(b 101
(b 193
(b 99
(k 0x31c1f2fb6ec6d1d384eb063b76365e966853545b2b45498e5a94a59982569aaff0e1549825995af7)
(k 0x31c4751435447acb04ad32ce10dd5a9bc609f2569c25b0b57ea065f9ba3f5ee8c88ea8c740fd2e96cc96aa325298ea707fcb4c24294a14ae17ba3aeb))
(b 209
(b 151
(k 0x2dc0d0f47ced3d4a49ea469f687bac54b2c54b84db2d44ae1e709da7ab044ad474b8b6469966a9f60f32129ccf879c206959a5db713)
(b 163
(k 0x3d4db2943710f759fa7095a6d96c4adfe60875b1cb34295a3ad4a4e94e4f2fc4b5d67e9ea97)
(b 147
(k 0x16b2b849e2e115a293034251b4b9c24fbb4369723e8ea6593a4291a12e6d164f146c495a837ad4975297b13)
(b 159
(k 0x1414f61282cad1d12d95d2446d4984b850f05265709a59ee4255a82a1e949470705692e52c251db09f6f5)
(k 0x7bc5d274841e5fb134151b3951f12b46d137e95b070c156bd4212954b93e8f8ff7a99e46a1e294f125c7521495236268387eaccf104f5990b093dc23ad5c2c7)))))
(b 185
(b 159
(k 0x87b1cdb2fd433d44aea6529ea4b90aef103839ea11bc8d2d2d414f595a1e4ac9743ce127c1a49e4ba9cc10973c916a58983d65689993093bc7756d84385ea569eea38ee5f946bfa1e6d9bb19)
(b 99
(k 0x2567a98a67b1cdb3dc8108963c1cc111b5a8662b95a7a97aed113a8a52879eedd0cf7b9da8d91b1a4ed898ea6097a568ff7ac64ef)
(k 0xad3c4e132c3b596709df1d304232db3d4f22e4b53848b2fca32b4f5469da779830908d5a95245a8e7a95a6f0795c94a192c73b4fd30c9e1ba795f9dea7)))
(b 99
k0
(b 177
(b 109
(k 0x9496cc73fcc93bc3b43375a52aa87a52863a449d2949f09)
(k 0x16a8d1aac12b4cb36ce10b53e51a4ad82569da6d99670c241db03959c256a1e14a6490b2b44d1b36cad027d0557959c2429b6ed848a4bb5eeeb))
(b 159
(k 0x29ca530c7aa068e9b6879c277cb476856a92ed44dc28d85fd952f504a53bc4fa928c9de4f9583dbb4f546e3a879b7091fe52a8e56a3a81a1ef7)
(b 109
(k 0x52c4da32d3f4ef30d51089e05fa77a52292ff3bd2930c9ed50b68d97e61a527694a244ed31d29294c32799309)
(b 179
(k 0x10b135496c8b2d4db294cb2b4f513d4656a36ca92b60e1a6a936cad899de519ea8d07d5a9a27b90ac1)
(k 0x256a92d4ad0b32db842d95a68b04cb36c2d51a56996709b67a9bc0ff60bf47fbbcdb40daa709ef1d)))))))))
(b 141
(b 109
(k 0x52c1494a4ad51223c92a87a524a60a56a03091293fd256a88b1dc893b58e568489851b4a4ed0d2950977fab51f2d08f7fa3663825cfd56b54f911d1931dda87889c6d2943cef15)
(b 99
(k 0x2b52146c1acd25495ad51fec709541d0f54876cac4c5dadb31cf743d621ff0744c227316a8d67a9fe8cbb55b15)
(k 0x42582c331cad1fa186db4254a2dac4ff087b6d825492a11576b04ff56844ab4fd3fcc325484a5687a022d95aa558a3c1ad1a7b9862b4f7609291292db1c80bdcfd3fd311317691e358ee52c55629f)))
(b 125
(b 136
(k 0x214384fa3f516429223b8de8791aa52749504d46e9575982b303ea7e123ba320ff2b0e13fc949571a2aa723cb5)
(b 96
(b 166
(k 0x5294ee345521464fd053cd5d61a5627ea5430be43acca609665894f1d)
(k 0x43dd660c1c38d4e09e71a9c35a1e53baccb36e0f03484538476067fa4e84a2a78a9cc143cdb69a320d72b32d0f2c4c136e0efd))
(k 0x11d2cca7070a2d4a53a065c9664e92ae33542d53a125719828b528385834b3553e5488999cd54d51553bf429dea4793e8796a59952518792c41f53a44a9ca38382953f09515c2e5)))
(b 109
(b 131
(b 132
(k 0x2349ea9174893849f2048f2948b034b850944d6a95)
(b 160
(k 0x792f44b9167c8f2b12d44d48f80a942c6027ca0a8a8f2890a5d16063787b1bc434d469416122947caaa0082e459a4791123c94b331be2a95)
(b 174
(k 0x1345d4892b1b09558922599a48d04f489164b9e4f108db9a023848d176563499e69a0e89092c0dea38d0969849666d387a0e26b4937d1b4250780a2aa5)
(k 0x16a9516c3aa5c47ee687a326e9ea2547c92add206261cb0f425c2690953391a448f21ba80cb4488fa469c254913452d88d254cf51c6b43cf93844592244ce12c52a430848e5c2469ea6eb94d31b))))
(b 151
(k 0x670fe3392e879462fcb48388ed14f98da2eaa8c94ad1b879f681b5470a2640c5d1ac953841a5c24ac16367cb8c12b34c0cfb3ba1e679821133bcac5d2563644c955fd5576844c750f649c315)
(b 143
(k 0x34d071123c8304c2ff48992f5107a4a1e80a4a46d0740458d5584a02ed43e6ae50ad478d69384752c8f254a59ad03454c94881ae5692bfd131073d4ba898d24ad151523a3c92a80bb4fafd)
(k 0x1da8d9dcc92461229cd46b0ef155245244acfa0d2b52fd15257a883d25ca23a5f4559e0c17a9a48e92252dc28a92a56bfdfae3))))
(b 131
(k 0x1d46f224424fa3f8ee8d214a93843488d3b4425da692056264a541c6363b855449ca0d67525471204d20d313384ed46d5297)
(k 0x235ea349b6429524e92a81b8c10ac12353ed51bcf71dc3b53a7a91a77a0e305c670b9411b353bb3c225c24b84aac48b3041a562971bdeedd))))))⟩,
⟨(b 141
(b 99
(b 181
(k 0xf1305090269df4d8489ea3494115848e6be7b9821deb1448c53061e6f9a6c3)
(b 170
(k 0x182ef49469425194551b41cd52128cbdcf508946982379027a9a6c3)
(b 214
(k 0xdf2147c9aa8da32909e2749beff02b5f3156a9d277a0290bb4112f56a9de8c9a66fb0c46cad83846e9b094852d556028c9a6f7)
(k 0x36d49769ded5044a9256bb5ab151fe8ac844acd30940441eaa69a12a4a02f7))))
(b 90
(k 0xad7f97d0d30cfb077a3cf7848d68a9866db0444e1205784a34db8384f8f689b6ddab7)
(b 108
(k 0x34c61a321eead2354634ac4ef1eec1232839eeb729c53dee8ca2677a0e19a8abd9f645831a2c6f2250f6188d3dcc31a61b09)
(b 81
(k 0x1aa77a4251a628cbfc354b7a7a422f9de8cbb428aef46531589e21f7195bb0c8c96ef70be778d253d4b46deaa0a327da2608d7ae14815b4c161c24445628ca12779b66094f0d)
(b 63
(k 0x464a346bfc7b946b730cf14345d60261a1a2dc584d277aea7d916ff0ad46bdc7ab0cbac36a60c17ac6e8309)
(k 0x81b6dda7b946b11dab729c46e027aa270905bb6dda46a267da12539e2608c128d0986d04ff))))))
(b 136
(b 155
(b 181
(k 0x1192568a9ea8b9d28da06eb0a546cfa74a068aa9c46cfa89a2a81ac434cd6c1)
(b 125
(k 0x1a509037c4cf541dd6a5494c10918990a4a912227053ed0346adc2068944c9d244be1189624b0744d6140d4d399d2a7)
(k 0x959825bc1c42507a59824e9a66f9f71340c0b39ac4e968188abe48ab84fb4750326aa5a42399bf1334a0e20f4b2248f40d15044df2750b1b)))
(b 159
(b 125
(k 0x3c92f4ba4c0cdf434455f674a7e89a5aa5c6444dd2ef040d4f613bc9f4493a89877a14379526329c52a7e9709)
(k 0xad7f9f6609da8da065f84bab479234a52151346cc12fe129b08cba5157fa0604d95c7384a24df7687d3ed030f539a028ca252537e36b7))
(k 0x43440e5a8d94a3c962ff4c4e130480a324dac283a267d9da86c2421289769be89a1e7d852a2c4a91a3e90a9f49636b7)))
(b 156
(b 155
(k 0x3245291a58d2d2d2f5ea8f90a40983093ed032b42361282a5a5ba362d8913d4811f5870720e8da3e939be958b66199242a0a1d2359350560c34f7)
(b 143
(b 160
(k 0x2cc9729277946b1202cb1494ba7a808b11a4791eca71cccba587a9a4ad14e5f22e5a22c970dc9b05ebd69e730f63494e5697eab09)
(k 0x8d064cad1b014941925f26c734151b0730c4b846b248f2c4bd849f682bd4f7))
(b 167
(k 0x22ea304cebb195261e9ea62e125a86a3a97a862aaa34752d525318190d4d636828ad2f47d2762eed)
(b 125
(k 0xb0d24c550d114c4a33050d2927da0707296f500fa93a96974926e12ef)
(k 0x3b42fa02709ea77a324d90f86a8c4b5da7aa0e77a32b70d2428e68c936779ea2b50f8682f4d24f9cca34b53511daaa325f5250d12756a6ddb09)))))
(b 101
(b 181
(k 0x514ff4251532c8b2fc28aed6fa068788ca8cef4952f36cbf5062a6084bbb48d305ee23aed2354136cc15250f283133d612eb)
(b 166
(k 0x1672d3ed1901d506562eb2d46418ec3417686352d198dc252508d5b881acc1a566977f92b3b48930d1b324136568da3612d5)
(b 176
(k 0xff35411ac375a364498a52993072b42cd2e449023c9166595a0d29e8f6ad94a4d2245d2baad2f5d6ed)
(k 0xd344d0746cc93dc23d27849feed076c24b73bce616e695a8891a4b3464ef3ed2edb304709fe569828d9a6839257b81a57a568f7093c50512e8c946f7455daeb))))
(b 166
(b 155
(b 81
(b 132
(k 0x46d09599f46b44c8f165151e4fb40c2e9f659a0692847c2503378b2b7434ad)
(b 125
(k 0x7d83a368cdbcf944d030eb2454a40d122c8d34b)
(k 0x47c76bea59a50d0aa9ac764797a2f5416a86f4a852e6b2d4c521474b62aa81a94234fa59a0675cacb98d681a2b1b095acd22166b7304894695b4b26a1aff)))
(b 86
(b 188
(k 0x11d145a59554642fe9683cc51dc2a4a5f0a5a95ff21052bfd6e5c9625a97e37a3a14b46bfd66aacd50d)
(k 0x23656a51a48914b40d4a424476df2d4652112252a8290d2e56ff05f40c52d1aff2e4bf1e51595a8611ab389b250d))
(k 0x64adcc103fc9a695b9c22baa0add925e9861ad824f434469665e8de539c2608a5cd52d505217fa1aa5)))
(b 143
(b 174
(b 81
(k 0xa4d3c673bc8d99216e7f25d41a597a2825f0d2bd326570928c4268a698929ad4546e828290346c692944ad225941e5ab3)
(k 0x17d212fd4940c97141485662955357d4b8497e4bcaca0a6a5382fadc5b19c6f52a422cd2e91))
(b 179
(k 0x1f34ba7b0cbd1f4b314158aa63c92e528bdcb4b3112898f34b39bb416691328fa52c3e8bf2b40d1ac9)
(k 0x1923eacd1530ca48fa59ac4bf1222c94a12239506365e9321a499295da569a60fa8d29d9313)))
(k 0x22a89a36c3095d2586a2a36a0a6a8ea2b034348daba4889a92d8651846d3e51e14be256ff28c2c31d5bbb452912c339a1b09)))
(b 154
k0
(b 181
(k 0x60a8d15424ef2f4b327cdb084c1ceb4694e379a660b0c3c45389f1d4bc85295a68392b2950740d1b3c52f4699644d2b13c850fb28da6a54bd82e3)
(k 0x46c30e568d99213161bad1b57c59b249d46c1c6919223aa7719466d8d54b90ad3)))))))),
(b 193
(b 65
(b 101
(b 119
(k 0xf53ac4bc641831b6abf47fa1eef0c21d469528f6368de3f92e3c93a23707174e142b1c46d6a6495a679293f49733deedd)
(b 99
(k 0xf2a71ec9533cc30b63c92a7ca3416c95306562e4a52a61e2a5f269204375eee11aaad)
(k 0x18e333c44732cdd05d6a96a569eec13843fc5b948fe7e952569867b9bc095bf4f25b1acc76aa9c549ee8c97eeb)))
(b 125
(k 0x17c2de06070a95c68b11a972a42de569f1c6a77e9ca7d0b73f4c129c6b4354acf06093afd5b836d1aa52dc9d4b9724a9527f9e2d1)
(b 109
(b 131
(k 0xf3133c41ad6a269163c91aff384b71324689722c8d1cabe1cab522cba264de409a40da3a9aca9294815a9164493ac9)
(k 0x45bf4eb23c9481fe89cae36819e27d7e9de1feef23c809fe2da5cb768b5434b0a86b8cc9))
(b 155
k0
(b 117
(k 0xdd0856eadcc93fd0d21a729ea818be21ec12ddba6d9fed50b7464472fcc10d25b98270a5d1b265baf70db3c51a23d624e82151aa53dc7f1ed6e70836dfe99134f12dce1089268e26f9f66a9a52ec7)
(k 0x1166909a56a1e52a36d52152d12ea29aa8d98e789628f04a54a6945836d16a525d0a4a9feb7))))))
(b 101
(b 167
(k 0xeb4bc3c759831d41cf9052c3dbae11076381a52e6b3f4576e8f6b7)
(b 143
(k 0x10ac1234529665696c304ba4fc7417dfa478ae59843ddf0d46d033d4ba63a9c56a5c25dba7f9920eb0717dfa3fddeb7)
(k 0x374ef1a26ea0729444c93f519081a5e26709a32107b2a5d62a52e5a9c225d4e0ae8504e2b916691fc7b2cd6ec7)))
(b 109
(b 131
(k 0x17d164b840d1bba9a4c94a91e2307d7f92a4584899c9722cd24784aad5924ed141a4995a8694b8694891e0ba8f245924f9026b)
(k 0x206c283d6971b7e9ca0fd6f9ac9586b8cd13fcc923c05d4888d03869ea47992c6813efd869f4e552cf52f49723e8a2350317cf512925cfd2da44d6d5))
(k 0x86ac4d510a8f0d24295a4a96213e45c6c7b5293ab70b14792e908a2a3647992dd5b83d4d29717c25cd63d91e7d6a81d4b152a2c8f38499113428fa5491e4e8e23d9024a8769763ad4e3))))
(b 109
(b 131
(b 93
(k 0x83adcdd3acfd113949fa349ca649d70f384839c28c96e27c2464aea72aaa83a3301)
(k 0x893446110c9f3246d13c1e44f869929d2648da5280992869da75a94264da40912278c913d1a4e92923c89404eeb5))
(b 143
(b 171
(k 0x236360d26b22e26dd41d033d440cf24691247a6d011278690d87845bb50f3fca5898aabd5073b50f8d9867d)
(k 0x505a2a31f501089d2e62bf26c22686bb64eef21a8189e8790f3d49b529ba3756b2903747a064691b4050d68876cf50d23d3646d0744ced4350f12996c04fb09))
(k 0x94a8ab73bc9b09b7591e3edde81a0244cef464dd3bcb433cee8cb0c14a8b3e9d22fcef2953609ea32fc692948f0f527a1a52a524a602a09dda3092d4fd)))
(b 101
(b 119
(k 0x356530731c2e9b6638354b28d13ea51e4ad839835508b7089f4a4c9234573fc46d8ef783cf44f9c23d99e36cc71ee26ad95a629eb1914b7f9f66fa32ef)
(b 159
(k 0x1de7b4349e09e7b8993ea904f86a7a87a8c1ecef6d93e879162b9eaa5)
(k 0x555aa779c28d36d1922676a3286b2c0ed93ab50f2fc434b6a36ab040dec78c95ac889611aa92d4ad1c2649dadb28e7a7a8384b69f07aad51a569dad52fcefaa84f2d4953bc8b1e4a32b4c132e1b09)))
(b 117
(b 131
(k 0x84a2c7736c1a5164e8f647ac41fc85528de3491e3dadce1)
(b 151
(k 0x3061ed54b4e11167089e37bdc3bd1eb7)
(k 0x44d1e46996d5384b73bc236ff44daa719867ba7c5b84592aff71a02236691dced3250184a1af5087bf58271876c05073d48d38e1227ce35b9c2e511e1ec4e91a3796e7784a8acf)))
(b 125
(k 0xa523421f0d5554a8b1bc21a77589caa32a4425c26a9c65197207d75d556e9f)
(k 0x252c144cff4248d0a56081dcf743e52aca32a5589725fa2c2b43d45a1e7fa12a303da35015282146ead234772c4691453de0e80a9516b7))))))⟩⟩,
⟨⟨(b 151
(b 167
(k 0xbf43d073ccad4742b4fd46d1576a1e8e9ca8b)
(b 170
(b 112
(k 0x9da2ccd364fd48c1ce0a9aa525299a7e8829068b454a32be1b2b)
(k 0x57b6d4548c2be36528456a6992961e0d94cabca56dc4ce504191b0d414a359899135524493a5894a0ea59098a8adb4297e992955f2b))
(k 0x12928cd92bc22d1d2be2a1465794a4dc4d07879caf33a48d92b2b4ed44cbf2a4a54d9761da83365135149cc6d4623699234e913aed294e52b55e46c495664a93a4594652963133a5c6fd)))
(b 156
(b 160
(k 0x1454ec6c23d524f942111aac9c2eeda8ec6d3af7)
(b 154
(k 0x4f54af3494bf40415e91a79669297e7e89e966f387902f7)
(k 0x11f273e486a024ea5a13647ad642243013f55efb222808202b52ed3c1cd4ab3275ee82a564e5053cd01284df0bf5d96a808df19d4259bdd031f)))
(b 146
(b 160
(k 0x20e9d15a8aa3657942ac9219c9470508ea851eae8af5fa8301039ab696449332c49d8d932fd)
(b 178
(b 112
(k 0x7ba848b1337ea428aa228e946779ee732d495a762488b4ca9e3ca66474ff3bcfd07589a9e8ec84f764a3c4cdfa8ea9e93932166763ca86164fb54cb547656919ee9d)
(k 0x730a15a97e51976999928d2041e4fb8d96a95976519de7b91b2bc793251a40a74b3083968ca4787ec94db47501579025d94699))
(b 184
(b 171
(k 0x13aad2648f28cb12fc8104cd06752051e11639c94af4c97eb3)
(k 0x51d5a80cac5f9532fc4555ab59a895a74ad32481949320d28f2748d2fcb1244812644ca868211ba7a748123d258ebec6d95a5092a489624296a9997eff))
(k 0x12b04493ab528caf142aea4a992c42850220a34a5264d3d1e242594748f4ea66ad95bed3747cf73f416692cad3258a664cc8105d99d0d4b26440a4a16ae34951f2b5697eff))))
(b 121
(b 196
(b 158
(k 0x7c947113bc429425ac0476a3e7fa8a61a42fd)
(b 123
(k 0x1330f1021fb27575328ea8c202fb4c93aaf0997d9da8e8d315)
(k 0x11a912a4512b487a82619428aa049920a5aa3a1f2ad3bc56bee9e16aad37ca1a093205556b251b43dfa8f10f3c9f28d901769fa569924c851964991d5f69d)))
(b 100
(k 0x23abf7fcdd0f46c9f9e67e8a340c4c575ee86a82909e67ec1c475fe6fa22476422bd1528e0211d39aa6411a47d7b874c9d1f44d1b475faed)
(b 188
(k 0x202913a8d3131227bb84909fa3eaa654c1c17ea93493aed)
(b 132
(k 0x204fb3dc8d3a412b151f54257bb4e101551e4ec4d237d9fe7688f7b893a753348dd2ad)
(k 0x44c41dee3a9f246a743b51e3dd3aad0e17c856955da7e8fa8fa1e790a98a9ee408f30ba769fe8f3dd5a749a491)))))
(b 171
(b 196
(b 158
(k 0x4b61a61a42831f421e5aa2abc49672564839684cace8a57a429b)
(b 193
(k 0x2455949c2372143c4cad3e51d0a923d0e274c92b53610e992b55efb0732cd0e5295ae3)
(k 0x9cc3c8704daccb5408a2a6cc34b51e5f8439bec957831a3cb32fdc74116a5195a52922102a92958612ab51e4b3234a9244a54d8429e4a53255f33)))
(b 160
(k 0x28dd2832bd3330c93bdd1d46c2b4e996a428999257a728da6c1d2b34c93a7d)
(b 184
(k 0x14a23d0f2fe72409be9b059b5c734d9163e8c91a4b12b50651c84265f652a363eabc488d240b0c204b33e9228291e12ab51a4b3399394cd2524506e3)
(k 0x56821e4a39ce4ad6fa3b0747c52e0e70be50f23e28a8e9f4752746193291838d31b))))
(b 96
(k 0x3ccb128c81107194f346809afb3fce72b40aa44ace63a9322e9e6af)
(b 158
(k 0x48542f33fd233e4a51127c8d252932778852b4b5295ff2b)
(k 0x2b56aef4444695a5196664a262e94b331f246a7443d157f8349932b7da04ed099879f2468d276a3657afc909f68d8d63e8899db3b46e2af3)))))))),
(b 196
(b 88
(b 89
(b 76
(k 0x1cd56951da7f8bd7ea7ce93ec769f62e9fea1)
(k 0x395f6948ee809de50c34489cac30fb31d0142d270f4b272aac226a12c9ca8fa16d9105859ca24e5d2f5faed059b191e679f66c8ab21cd93f64e748faff))
(k 0x1568b20a39942174ff414bd6c82c9cc6342d56a31a2769163c9420327b0f463164616ca3c1cd155a8c6559dc3654647942548fa023b5e7274a1c7d23dfa24b27455051641cd5227a8556c3))
(b 165
(k 0x18e8b28422d464f8de508e62dc341ec8b3c92a44922ff02ea3ca3224ad3989f1e4a1294fa4a8792249563bb41759e689163995a4a922770733a942c309f1dc95458fe449226194269)
(b 110
(k 0x39a7c8f184651f49d254528fa4a9422cb3d07)
(b 198
(k 0x2ace905ca8c8920c8f3a8d2fd364cf0752c8d20d9448d34f3a42d56bec20cf25095a4aa6e12a5d1d556255860ba8f31cbd1947d16439285b2236a527ca10614a8f28330c89244d2f5)
(b 105
k0
(b 209
(b 95
(k 0xf2cf18c0fcf2679b651101769d40fa612f54a4e8ea13e8322c731d4f26c8b25d08b2d5b26892a3a8eead)
(b 89
(k 0x79519d47b27ccf2541cd2a69073298b234ab427cf23495a728b26e98a1b27dd051d42cfd2f53a5d)
(k 0x12a8b2ccab09555b0c399124a966489567727c18e751e516449226182acea8b2448927cc339a8c458de3d99e559226d93e19e9d27c913d4baaf)))
(k 0x1ccfd51906790f689194ab0afa09fa911f4690ba7699e5697e32a543655a76a167e96a6192a8f)))))))
(b 160
(b 188
(k 0x7aa54db4743f63a4aa1a8340480abc869397aa92a10f57e8698e88b31cb580847b3cd96d8f531c7333cfd4ad148706933e9e3e98e86a0e4aaa4294693d5427e9b64a91d2859e09534a2d8ef3)
(b 180
(k 0x14b4852d4ed5749d1f11e4aa224190eaba769ba3e93890d3c8122d4257d54829eb1d0ab579b25099f01)
(k 0x116c733c9521cf52247a93e3e912509ba4a9525587e9ea9521cab2a4a13499f4b052a2cb563a420a1a4bfd9e6ea3a6ccec1f63aab90e9c8102836bbf55529a88a3aa193a0a7aa02e5)))
(b 184
(b 76
(k 0x40a7c9513e4aa768330c8d90261a84272f54596650986a5)
(k 0xde9d14f8d879c6c9537b3c593750b2cd071561fadb21d018da9625f1b3c89121caf1f4c352a167501c6aa831de165292a3c9b2ad1011de1686a6e619b23c9fa81))
(b 136
(b 180
(k 0x514d12555513e8ea0d0104fdfe1eaf02caaeaa8d9b28e95ea1)
(k 0x1fe508d28f9024196a97a473b52c4089ea53534ec2ea527bdce1ecaa969facea7a4e11f458fb94f512a8f83cd3a5d21c952853d2a52fb98ea9b8275423abd4db21e9f1b))
(b 166
(b 188
(k 0x95274af284f309cd151d54c4392a8ecbcf32e8e475095b195f4bca14dcf3b989d21c38912a10ab3790e95a7a0e5125222cb597a30a5489244872e6c3a86721dc838e9e669)
(k 0x52c4fd5a8e91d4a69e92c2d1f4dcf31a52f))
(b 178
(k 0x7ec6c8110f7995a55a02439425481ce1e3b98650d4d02e5)
(b 130
(k 0x1a41fa6f2ac87b98a134c6c81075205a290a023e88163c2cdd050bce3691a4e2b5453cca18f90ee5)
(k 0x45c3c95285b26e9a263c2c28646a98509a4d91de50d4e1ee50d9394ab1a4813cd239da7e9394aa5a5e156d1376162a6a2c2c7ba8a5191ee54bcf38fab51b))))))))⟩,
⟨(b 151
(b 121
(k 0x25a8b25425e363ca74911dc4bac2baa7245a5a4291aa53ec23485244eea3)
(b 185
(k 0x97024816a52149113cee4b9ec9d26c479624490a469364e8ed234693d52e632622b616529ea349828d90b4b4fb46c699d91b3d6128b)
(b 177
(k 0x10b16a9d1cd493f49103ddd652278b6a296a399faa511aa32b49b2527e8fd0f6a3274a523d2d98a7a3b881cc4654f6128b)
(k 0x9ca3e62bc8561faca2167e99e7a2eafd28e3a19c9711a773f44f1091d9ee8a7314621c37458ee2796a21c951168491e7da94c735))))
(b 160
(b 102
(k 0x7a86721d1925c572b6aa73222a1405292364c51b2252ea2c5422e758e93e439e227cf14c6070509fb290e3c88f2228ea1c9229294a1c9710a3ca8e9e0ae8f28c971e232a76879c84bc6cf13f516bb)
(b 158
(k 0x49d154c517284619e305)
(b 186
(k 0x60a84ad25c7328c1ece63e91e31976519054747147c516c33b49cbb304ca43a940e2df2b42a448f1439b28fa760cb05087aaa8a789ccea95)
(k 0x42ab49710a458f632a4ea51f49b2849f1624495a3ca543f62a27331829425d863415554751114a8ea8a7b2ec82a365d9052ed2a6fca69e8f))))
(b 178
(b 179
(k 0x7b234ad3d44ee7a7aa8463304305424e92251a5e3c82b9eca118d4b3546c7c84695a67a5e768d94a88a5315)
(b 186
(k 0x734693a790ad988fa4ea241ecea328891347d236764ea943e8e2329428d93ac1)
(b 102
(k 0x3d6325dc6cf90795d8c64ba2b3b51456e76529ea3ca362771b6095b331828da774f)
(k 0x2948937d1b4b4851e437d4a3c912569772905d8d8ea910ad459225d84fc14bb2b6aa5081173152922cf2241468529a7644ab4d314f96a16a28f2829f640d4a48a34e733))))
(b 166
(b 179
(b 61
(k 0x232a5274a73525c735d51d08f1ed4a13d424893b4511614b6197a321174f4b93b15)
(k 0x4654b35585452840d866508de9a8ee28c7325ca105cf64a51d4b51931e2423cc6279428c84d4aea2a32a52b4a13d93a488c4a29caa5a6a8c860ce58f999a68a8b0c763665))
(b 186
(k 0x1e232a949f12aad1e29d28c2ee3a147618a9424ea226f099b963b190794ea1652b4c284ca1392ba851a3e9163c87d1954a474fb4e95ac1)
(b 102
(k 0x4e63b0330423b57195a68cc6c394c18e9a73308ac6d4348e3a4b9e34f)
(k 0x414e52c288c8cfb0c3254f6949f70b14925e2a9c9771b1154f8de4550b2b69e6987da94ad25c912858216598c2d1b415393f48c8c69c8ee34d5b3956530d1b3fd15b0c74e733))))
(b 175
(k 0x13925d5519c914a427e0a5092ec123e78a3615a60be51b3c497a7a069d0a5275a68a89cc1497236a10ed831711e67897cd49760a3e69a5309)
(k 0x14653454294a322e6aa2a2a44ba48e9d2a2a2eaa8ce8aa124f9cc9994650826c5d4a177034e8a129511097b293e329471746d1512f0905d9e51b81a7632d3)))))),
(b 164
(b 186
(b 115
(k 0x12b453ac2453661c14cd4a42b6912860a5a92f2d28e399430d)
(b 160
(k 0xcaa52742f4de4b93e5193a9517a4ea84b51093a8bd4a92d4ea52b7)
(k 0x4e90e4b9441c8a29528c9112e9912951d254a95e7096a435095cd4243428f0d7edcd659c96e6f0f24b9c24ddfa5b8b73865293)))
(b 179
(k 0xaba6f29454fd2531b0695b9fa68a724c82f5a2511e49b23491a784aad566404b725c7369cbd0d)
(k 0x80a5ad133416a9528e4291c141bcb75153185a1a8a82dc6b4f91a740b55ba54b128616809fa86868bfd0d4e4fd8da8e101b9ac54f27646c505b9cd3982852a2c972d6524bcd32cdfb25)))
(b 154
(b 188
(k 0xa12cca314259a54cd2bc445665d946a695e66a44890739a9d63499ab137450e22929d69a94d24c9aace2e26d35849baa50693292a948926e8c5425253754a15996a52ff4d5094952337512b5)
(k 0xca7fa2a3495a80a232313e3c95aad82d6958fad523334ad4489ab15214941131f6eca4eb4454b03))
(b 159
(k 0x4e6d63c897266c7174a52f10994c0c426968ba0625b094351752ccd2525a349125696e5893a64c8c929429693242525574652bcb153cc34b672a6a1b1b)
(b 179
(b 188
(k 0x25d6314a5a96297942669a2ac826d0efd4ba233921b011369a9a2b7)
(b 175
k0
(b 180
(k 0x4ca344c62a96a3ea2ab453e5eb192ea2a5288a6ab714a5b92e4f95e58d54344b525d6e699322aeb33749f144d3468a79456339)
(k 0x22afd4452e589472de5282a6aed1293c810eb525cd19cca5054444b65347469fe2a7294452f08d8fa4a88a6a7fa956f03))))
(b 174
(b 119
(k 0x2d616c51354b61652ccd174942d6b245e6a94a4b1b)
(k 0x2031b2b4732ccaaa029196656c5d030a32cd4333050cce160b637d563656966b10a7a56369184b6031b48d8a3995a1cd632b66646d012b64a97))
(k 0x8ad2c4bd2b1b4049c8fa6898a6e825cb6dd5698680c2c0c3ad9cca12ed2f82813e93054d46eca485a5d6a1292aa5e81a366709f3994a27a8c45e724fa5da2b7))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x2040040180002000000000000000000000000000, 0x4000000000000000000000020802020a001a0040000000000000000000000000000000) ∧
ClosedState 279 (0x800000042040180000000000000000000000000000000, 0x4000000000000000000000000002c332001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x8042040180000000000000000000000000000000, 0x40000000000000000000000008028222001a0040000000000000000000000000000000) ∧
ClosedState 279 (0x200040040180000002000000000000000000000000, 0x40000000000000000000000000020222821a0042020000000000000000000000000000))) ∧
((ClosedState 279 (0x200040040180020000000000000000000000000000, 0x40000000000000000000000000020222821a0042000000000000000000000000000000) ∧
ClosedState 279 (0x500240040180000000000000000000000000000000, 0x40000000000000000000000000020200001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x240040190000000000000000000000000000000, 0x40000000000000000000000000021204001a0040800000000000000000000000000000) ∧
ClosedState 279 (0x240040180040000000000000000000000000000, 0x40000000000000000000000000421284001a4050800000000000000000000000000000)))) ∧
(((ClosedState 279 (0x200000840040180002000000000000000000000000000, 0x40000000000000000000000000022222023a0040000000000000000000000000000000) ∧
ClosedState 279 (0x80000040240180000000000000000000000000000000, 0x4000000000000000000000000002aa22021a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x2040040180000000000000000000000000000000, 0x40000000000000000000000008020286001a4050042000000000000000000000000000) ∧
ClosedState 279 (0x240044180000000000000000000000000000000, 0x40000000000000000000000000021284001a0050800000000000000000000000000000))) ∧
((ClosedState 279 (0x200040040180002000000200000000000000000000, 0x40000000000000000000000000020222021a0062020202000000000000000000000000) ∧
ClosedState 279 (0x8000c2040180000000000000000000000000000000, 0x40000000000000000000000000024222001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000c0040180000002000000000000000000000000, 0x40000000000000000000000000020222021a0042020000000000000000000000000000) ∧
ClosedState 279 (0x800042240180000000000000000000000000000000, 0x40000000000000000000000000024222801a0040000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 131
(b 182
(b 171
(b 178
(k 0x15699aec4cb149ce5474e1)
(b 196
(k 0x13934c4cc53fce12ac556529cccce93cc4cdfe559cb2d01338f8d9d527b59c27f8c0b2b1b3fde674863ceb13174e1999cb45)
(k 0x133475373fce126a9ca52869e6579c231b314a5554750d3ccb293234c4ce1b09bc44d3267a66729c2811fe9b9d693a3e1cc8126e9caba992be26729c2b3)))
(b 159
(b 108
(k 0x54ceb130993b8fa4492a829372b3941ca753b95707)
(k 0x3ca64e12250705d38507458f446de71d2a6349024a8f221abb2bd054893a3ce3a4f08ec4cb1145f63c98a70896b849941de61232b44d31415fe73))
(b 195
(k 0x162cf41ce90698ea26f905d5aa0a8ea16ff3840ea4f1e62612d45aed454963a22c89274955a854ceb1347cb18bb2b394c541d4af3)
(k 0x9aa0b1341cfb086d84dd8e90295cc4ab0b355a5a70a7286a3a68a0e5d8d93fd0d525074760aef28a9aa725a8415ff2ba48a5839cb01))))
(b 154
k0
(b 170
(b 189
(b 178
(k 0x85a57290ee0ee9d5cc99244bb1b2041769d244bad90e614b1b53c81244ba5a952c9)
(k 0x9a9129636859749910b2e9924cbd481236b0a9e6484c8d283294af1ccc959c4c244a53d481898bb1aca94ccf34699e1cc75494694c82d61a8d264a5244f317b294b4ff0834c9164a90248b24bb2b))
(b 175
(k 0x26ab31654d57521a0a468ba2ca82c6d35a49cb2b05dc6ebaaaa5a9da6a1769ad74a54b62707)
(b 168
(k 0xd31b42d3b49cff41c1a4732ae2699)
(k 0x39bbca50919ca1a93a5a949fefd09cc4dfa94839a448d2964aeb14f8da167a8ff434c948d0b4c42cd293267305958649df254b4ab4c55507240966fd16b7e94a85ca62695))))
(b 158
(k 0x82bfc435e628a96c352547dfb2b10d4c8f2859faf912b7f83b61af342cb52ad059392f2ad0542d292d62701)
(b 152
(b 175
(k 0x10e26813fd1b0994e48672acc3cc8672857bcc838e9d655cac1fb3921a36ed0576eaeb8da6a969a25a9562828d1f48b204ab3264e11333916fd2d68b07)
(k 0x3ce1a7cbbd1b3b5390bb8ebfc4ad624ac08d72cb6569cc6c559f30b1f307939fe11e912ca99859d9533234819c9e4998ea958983ce5637c6cff41e3afd))
(b 175
(k 0xe542ced41c3b5d6af2ec5d502859da2169983c9c5ad4f7f966089a0ac5da7e89d2448d22e0f1b)
(k 0x273134342567293c143b4953796696a4e7fbf50b41c93a0a2eb1b1e5ea07946ca4997f84a60e99c6dfb1d)))))))
(b 125
(b 171
(b 203
(b 81
(k 0x24ef93b4d93d42e9d676a627f99660c6d1f01755e91224793e5828f98b0f3841e51a6c9f6529da6093a18240a44e16587f4d92b130916f844cea912261e92889a45271f43f15cf27c9c307)
(b 87
(k 0x1d233ced32d0726cc13866a8324a0869117c7d1aecaaf079839da869f62961e408a574aec41e26939d21232b44c6933c891e47d879c305)
(b 75
(k 0x489478557d351314c488b72502372ba6a44a54b5be7d9d2bb11349cf29599674848c4c7d33d2b2061f05)
(k 0x6b035a4506298863cb34571762fa0a4d895bed067493c0bb0f3e536929c235843cd6911e5765b))))
(b 154
k0
(b 182
(k 0xaf39d3483525110834fa233510594a2641a229882049f3750d1f44e6b5d079abd826297683cb4959021748167889c6c798384795e914ac792247d27c0baaf4893a409124f6098b45)
(k 0x8dbec44d5e9382e91b279682355f1341ca0a369293e44a16519ae8a49c2364e75a2646d0744c8391b41a29ad057d893c450b32d31514c174cac305f6ac8c141cdf93a26f9))))
(b 163
(k 0x13986c1cf911386848b05ca85c3cf5094aed454965679850542799ae1afb10d5098282936e90eb87841cc1a0cb5421139cc3ce95060ad9)
(b 183
(k 0x395f25599edf0bb7f95650a0a272a5304f3284a367ba4f5)
(k 0x35a461aa33d4879b27d8af0959da899cd2f6c9eb392ce0aeb086c3de666976559b2759ea23cf943c66ce4af41c5761e359d6b4cadf729))))
(b 113
(b 146
(b 171
(b 203
(k 0x2b6798d9743b6364cc04730da4e8e64c82fa2c09c167326cf25311d48acc8f03c8bb1b44ccf1ad22479167695a23a3c8869122c6b3b53267)
(k 0x3f8ad1d2028e9668b1cc4765267033c1e4a305074a4b304893cce59a648f8782fa2c8f13a672255a05d45a0cbf2cc9127c4c9da2369122d825999e0345))
(b 175
(k 0x51ca539474a2a0a147518e9669ca168b5749c8ceaea3a59bac2168d8693a458ad22d76bf)
(k 0x8b37411246afce6a49662ce1a94bac4a50f1e65e0e72b44ced9cc150b17653cf54ad1696a0e599da11246bfc26cf644bec675f8264c19ca52fb28ced5a4b34b5d71d)))
(b 170
(b 132
(k 0x9147444d221223599c73474bf26d3244cac1ad32175224e912f5394728990993bca48f5da1a4d88323dfaad)
(b 83
(k 0x20a8ecacf533cff056d95015fab29ca3b0d21a216ad224c1264a56e9ea274992953604f2ea647f124e50baa55d856c152d4e52b295454059f29)
(k 0x914caecc117e11699226527994acf3ac174896084ae3a5d2b48d4059e2fd011128594b290a54695a2498214a609752244bf61a4d)))
(b 152
(k 0xff4352b3b5073e411d5f91a3f9dca32957648a0e72967012267f96648a0e2ce72aea5a2264c9d48f294a922592136f322ca32cc6715a4d93247cb55d07d459124cce5dafd)
(k 0x7ed4c7ea44e5042d7f013e4a5415763e43cd4aff3b44357e76a53016782fe1af96e83f8e664c9c28e56ff23c6709597dfe64896a1b2b415da65d15fae9))))
(b 107
(b 209
(b 146
(b 171
(k 0x23c8b1014092a56899a2c673c94c6f1ac878b645a02338674798c23d1656a0283127409128d9323584ca0f0f33891265664aa3a73)
(k 0x12f42d7f0120285c1449e52829a226cd1415de9cc750d3744764e359ba73))
(b 170
(k 0x45b3d0d2ecd101ace70d6083f657398da164d0ea2f51d2ec732e85d976020e6b156894aecd65b0bd949ba678d65d8e677)
(k 0x8da564cbf4dd3940815dafe027984acf27fa1a79a025b1bc812cc31976254793990645bb5fadf)))
(b 203
(b 121
(k 0x33892688e65f9724ec6c1acff4897e768e63b9b2992026ca3a5e91e79)
(b 177
(k 0x914dbece91d2cf3d44cd2f29a36959361d6531ec9b39a3ad9)
(k 0xcf434dd19e2dbf49488997dfa7f936779a2d90d12a93666a0c91033cff74c4446cb6749da3fdb2fd3d6aa1d259bf4669966f9d30d3d446d137ea1a59b666a73)))
(b 121
(k 0x73046ba481368c239afcf32e49123c79)
(k 0x1dd0d3fc6b32c3fdfa799de80ba47587fa2dfa959de68b64cd11d3b9fa7682fe4f01202fd1adb2630e933d164883cba5a24d8ce66a0c7ea1e0f986c44459124cbf4f3749de544ef166fd4c5b273))))
(b 197
(b 95
(k 0xee88943393cd1d052bce6a5da3b292cc1fd76509ea72bbccd08d9a51613a4a688ce0697da2c3b51735494c66487f9fd1d344ed0488fdfe8b5d83bcfebb4954533437cad7f9da8b47506fd)
(b 81
(k 0x1f99a88a0e6eafc770ff889d67aaccf327246ca62ba0e76af20997fafcc13b59a6e813e6aaace56679bf41fafb669d26c879264692ac77599e6ef)
(k 0x1fa6b4e4b6bf344570ff7799a75a222b9664a449d669599670982fd4457f350d17797e75a4a8e82fcd43f7e956631de668a659a3a1572968a0c1d3397e816dfa3f11d6ca164cca57e2fcef4a5e6bb)))
(b 170
(k 0x26b0d14d9b251ba899de7f9cc832ecd121a1829391b1b24f0d15a87bfe560da471ac751a4204d634a7c14d5a8d8d266982265667389bf42b7134cdfa6697f1d08f3b9fa59834bf4b311e5705)
(k 0x7cc34336567f9664891e52bf43adfe86839bbe0a09529c4c3060a0bf0b9e473299664ac6dfad91fe6897e7799a1971147d0f3e5fae9))))))),
(b 164
(b 141
(b 196
(b 76
(k 0x48ac49526422d864d96e4784c9dc951949b5ea942f5061869721c8f46d296996232902a9)
(b 125
(k 0x26c9d2a49528c912c45d0755292258b0492a0412a6f52902c5)
(k 0x1528f0459d481518b64cc3423d3258bfcb730425e6e4d96e0f24ba6481518749d45d274951e46525d0d3154a4dd130e941a6e2ca655277)))
(b 184
(b 125
(k 0x12f22d1b2dcf907ca6d6a5894b25)
(k 0x136a52a4153059baa697922a7a7f1b204284fd9c9f30d1054367a9ca8a54d0f4bd4f45d034850d3a65214a75525155142d67aa29bc9cb045a93a52a1697b4e6e77))
(k 0x122b3b0d0d1fe8696298a021de9e9eb14034a5d52c33fe4a5296e4e946272a9454bd30ca586b4c348a3495328084cad4469324884b9dcd247aa4b7275a62449d2d4772dc46d1e3ba958337)))
(b 101
(b 181
(b 196
(k 0x2f4d3b69a45d1d4c127c8114796a53250915493a2e8ea528f216b413f5294ccdc608fa368f243d374c87c8f2a929495284d225479274cd3ccea2730f48d031313a3c94ac5)
(k 0x8744ca12bce940c173a096a66a5b13464c18b9a60df3757e529dce40eb41899416998a8c857b34fd27eae9d3299ba06f913d30652a0ad62d4fd699e6b298a54cf34a4b5334fd27341316270f))
(b 196
(b 125
(k 0xc51a4813a40d2e1549023a93a529d7030a9698ba47982629022c3054de2afd)
(k 0x4eb04990b569a2e91a1e82a7a9b848acca53a479139709e674aa481314d32909f4c98a265174e4b63089a2d4a92f44fc5cf3314d31b07d1b4554c8349ccc11ec9f2044a94ac5b09f28da4aff))
(b 184
(k 0x2bb374bd5f52c97a4ac30d348a7ec9091454d25eae71b105709b61673953d73306523a5861027d504752bca564c5c4952f61a8e9c8a3dccd394a3303)
(k 0x6945d1b182349394f5157ecdd4f20421ec19b9053860664a371926427f05699c225ed346c709f3373fdfa509d725))))
(b 171
(b 196
(k 0x839c97a7f94a549e65a9345487920c8723d327090208f459069934d226296c5a9aa4895243a1a2fd3d2c454c348b419a4276065895257865057996267517425ce6692749f20522c3)
(b 184
(k 0x2da44b53ccaf13d2ccfa79b241f506578a49f56d5053f565679cc3440e7ab38f9494db2bd0f48a5ec3)
(k 0x45922869465a986d331457a068ba6287b844191e579524c97a252993848b1394ca36b5c34fa22d0d20caf30d2337)))
(b 176
(k 0x4fce12045495e70cac2960a79a5286c4c55d594a5a6759b682a4a23b3d4a5c28092f2972951d0d89839c150d2fc9736ceb2952f1524b9224e94a97ca65687)
(k 0xa3a3ad353d1746c46e8e80a72699f25088e9ccaf3e4a160cdc25cfa669f279850ce4afa0c4c44d373b8f64f83eb54bd459423aca14750661899154a93cd5f2b)))))
(b 165
(b 141
(k 0x83ca4f92b4c1434305b65b8c125e5258a1b131825696e0eeb728c8b9488b869621477f2650131425ec25197e26d16ad7fcac10a52936c11f4b925ca989a0e589464c98b1b)
(b 101
(b 181
(k 0xa13ec4ce927cc52b51940c819524f95a234ad8997adb282878de506268c9a60e98c8eead2247534cd55052e1d2ad43d832b)
(b 196
(k 0x40d130f23b8de7e9c26290a4bca41e626172976297a2e93260c6c3cb24408f61a761a4a062f46d568ba0975ca24ad2947962932ff)
(k 0x12722e4f46f2ce0640c7cd353c40d1a62a7640933073042f65e81869295032dcc1948bcadcdb5ccc53f50f8d846d047d40d93133e519)))
(b 96
(k 0x8d91eb12a4972cca310746a2695982af12e3d9165197a4f9423042031ba09fc7722c1ed832b16ca157c342bd8b46a1a7f98a349011a40eb4b8dadd2f31626409a612f25ceb1334cc53fe5703)
(k 0x25c8b3493f2b41cc540c436566d89543e367099313))))
(b 159
(b 176
(b 196
(b 112
(k 0xd27b4b47f106949928b2bc57a1a969fe6490d41a0a8713e5192a4492d5fd774bd06d90b252a1a64a0a5750551c5d3ca4e9b)
(k 0x32d2280859a549b274af26a82a5264a1aa5899d480a265ca042a4d27f844c6cc3a494b51d5f89a522369b475053fc52b0d3ee11465c942349865295ec5))
(b 178
(k 0xa33b44c80ae6afc6c813152313643a72aaa3a80b241cafe0e51a6484d5c2c357547554c98998b4b)
(k 0x30c46d0a186a5224ad21452ee6a49128cc6cc59ea02e14340d33954e966ca5e86894cf52d2cd194354a0e73d36d192cd9251c385665babf353751543423519a3a0a50a4e97cf63713)))
(b 171
(b 196
(b 125
(k 0xe152a2c15d829b204911c2899a41a5c29f314af)
(k 0x22c2a4fa8e93e569254561a9ca0ca2a828eabc24e8b4e66e272a9436268a8a9415373fcb9928e149cb904f6993939902a9348d32e53e193274e55a4355e9b))
(k 0x20ee107d9b89f4941f68f3783a931b21a8aa7a9c8962d95e4344d6db0f4a53d494ad38470c54a519282a2ab6a1eb98e6a0ce5362bd07254e12cd8713))
(b 146
(k 0xc141d3b4353746c994cc49dfe60860c05465b9620977fba53d45d394555d4149b039a0eba9c9154d8be5b946fb569872b060ab52d30e72588a34d48b12b97a830d454b780a0b13)
(k 0x12b2944f5c2182c09f4992b4812bc2a532e949e56ff0832be2692aae8b856c8c545075853657836ab5297498b2b405ff0d07b26e56dd))))
(b 158
(b 196
(b 174
(b 141
(k 0x1a52e83264a90a1a2952519024c845a150d4b4634944da1a91aca0fe9e6d4b962ad)
(k 0x2141129726525608d24f8a2a0c972d55ad94dcc50d2448ba4098a1065d1e4a9097348b23c9b55a28a832d5192a5329b))
(k 0x26cd11354d82b66acb6d8c144e8268c341a33d4ba5281829e832a5b65fa52a098a5aa5c4bb04b18681d4792152753d5a5ba5d03224b16c986f912d565294d4cd285412ddb301))
(b 184
(k 0x10b45c6940cdd1b70d304ad097215ba59e1a61a32f94150112e598d2859325c9625684a52ea0b060282a06d9)
(k 0x435173650b304fb40425337608ff4dd25688435833721499465ba25c996c952f921ab9a3f03)))
(b 168
(b 151
(b 146
(k 0xb74bc4cb9264a32c441ad64ca264ee4e9c96e0f28f2dc93a3a47a5d3995a06ad)
(b 181
(k 0xb141a5c12e6956a2c256974dad4549629596a26ca32d583391079da5656c0c4696aaf)
(b 188
(k 0xec83458b626f2b4daccb708f4c840e0a8d2252b16c994dad49589226e8d20a9ea3ae1349a24caa42352254a6aaf)
(b 195
(k 0x1623ba5c164ee58a2ca926e5b8beb508daba565ba4a1832b2a4b79c8569de4e1c32b41e069b085468fe5a8b6af)
(k 0x469fc9d2bcb92a4911e41d52e708f254cac2b52e4d9665192257b044fd2e4e91a60922578ad25c9b2cca32bce1959528508f25d5a4496a5b9724891a1c2775496269)))))
(b 171
(k 0x910a5cacc12153729474609465493e59a6283a262c49b254a92ce56c3)
(k 0x246ff0694a5367fd2d7b62c9109b48d4b34839aa42a4d2917f84da1473474896198b2b54c1526995a320d2a99ea8e069c9552aaa32a39126912536263574ad3d51d231b)))
(b 196
(b 125
(k 0xea3489bacd251d4aea52a41754a9f052b04ae40a26414a93498a0692d95d3e9b26a5c92e518a35895e0d3395496687)
(k 0xaf09f4189f578eb1d28cb3069589725994657a2c11e695290e548be4a9bab516a5493e297034dd0f4298a6050352dfe12ab52cd929b))
(k 0x8d2bc9f4950711746ad47fab40b58295a89b5856bfd25215494c5071073ea924fa4a1a69f34b0e97030af4a54a9e93607583ad6349f4d326d8624a9c986b52bc9114a48a2a3ea669b64c4cc1)))))))⟩,
⟨(b 125
(b 158
(k 0x2ede26c829632b736e0686c4cc13942960662982729f72b)
(b 130
(k 0x869ccfd052ccb2b1bc8d52a1e4baec20cf528d3a489ca5781ccdf4b4648d36cb984ba548d36e965793a82aed4b03)
(b 102
(b 176
(k 0xbb4b95e528b7469fa1393ca8d03130a3474f25b94a1e51d2dc972945ba3a52a36bb070db4184da9483a2ebb27d473c91d1d45727d6eed11d5b9469992ef5)
(k 0x1eab732d0f49c89a56609ca5b8b77a91afb10d769fa8b95e468b77a9caf1))
(b 186
(b 108
(k 0x119359d4195ea46a2660bc4e122676a0a348ae4a87ea727326d551a5194b5c303)
(k 0x195b246ae42562640d227aaccc11024a9c2458e66091a1e2609d48d48a8c2566b48abc3860646a0e409227da1ea9))
(k 0x60996a32cc9b2248d2a4a50a56091a7abec4891a0fa2ebb4f52268d2554b030c14adb25da2a7f8fa728519224b96679224e58184adcafb1154dbc444e1e959da4ab668281)))))
(b 185
(b 101
(b 81
(k 0xe136c4e52b81a1e8689934ced385397e84fbb537435b6a91da8c92e7f9ea6cadc232fb6ca1a1439db74ed819ea1fdfaad1a6409326088badd2b769927a87fc0d5aa3)
(b 151
(b 177
(k 0xed2b4fd15cb728d61)
(k 0xee4bc0cfb2dd3928c21ea5ca51928d39819f611cfd28d390e9819dc3b95e7db6cb715efa2b01e696668ac548c629946972de074d05d8192e7e81dcba65c0cfb5697240d468b))
(b 158
(k 0x6ca1b134dcc121b2b)
(k 0xd9494e14d50d41c649729589a9fc79215526c982257033fced44c958f24b9827f56a04f5056b34c13ba828c92b40cf522d461db036d8ed3d52b41c8122cc14b85693c8b25c8d305fa9d))))
(b 121
(b 107
(k 0x81df40e6fb3b57e02b5f86f033c4f5a69ec1ae068d823bec4b13c6b2c273649e31d09ac0d7e57a821d8b0cac852b4e70d)
(b 113
(k 0x4299c8d1ad0d1bc9127c7f3f420d924c90a469224f8d71d19213a85294ce1b8fe1f91a7e8de8b)
(k 0x11d10d6d8ae4348d5f9323faa48b25c9d21a8e90d4757e3f88ea9a7b12d2e12ed91b64bc0cfd09d428ce949fb2b45ab41a4855294d12d2e3f93ab7)))
(b 151
(b 107
(k 0xd64590a6695f033ec21606910408eb133d41de9686ab4c5819f673)
(b 113
(k 0x79458d686a5b033ecbf21afd)
(k 0x769f6a90d27d835c0ce68eab4b941c2b6067d9828b07b5493a9e9fa96a1a4c97a022a228e9a52f033ecfd03ba1a73819f68b4155a8309c8ef03529063ed034b93ab7)))
(b 146
(k 0x2357e409fab11dc60839afc9d2052e22c974344b56476a26fd1ed2941ab4399624f93ab7025a74ee7e97eaf)
(k 0x579dc27cbf418fe4b916fd2dc548ed2b49c9dc3b672b70ed819fe64a8d0d7a9cc1cd6e5794645c9d2be06116a37e8958d64f916a31dcaf8698a91)))))
(b 119
(b 146
(b 197
(k 0x1da819ea4b9ca46a74c114d81a0add2227da5672a3676a0a3749d15c5d1ed432cc69236064e54b46dea73)
(k 0x1d26ec16baa292e88a4a7b206359f68da5292a0b3d09d7691a56a567d982879fe272733fe4a07376a0f39464dd829ea9b08d51942273173d4e608d5192b036e88995a46c0cfb3d53b1d))
(b 176
(b 160
(b 102
(k 0x15d5363288a6c94bcc1ea7552cb413e5b174735d8ea9689696d0f1d)
(k 0x89c151122688cb44e54a8c8a51965a57c5c569124d84b53705515294e4955295edd23a95a26aaa7a88a0a254b328ca12be5af3))
(b 90
(k 0x4ac9d11da2abac51cd2d26c4a60e89a5a80bcc28b2b8ea324d95e4ad132bd6196a72dd)
(k 0x3da44872744892e4eb7409ba6b754a4ba2e7498a4f9a483896c4c8d41de611d48acc3a8ee46a0e9c9eaa52bdbb1b1e69ea8a8c889bcd174665aff)))
(b 170
(k 0x6ea14d3234c141d131dcf50c12ee2e799ca22f1d26caf3cdea136b34645295f2d415bb1b)
(k 0x305e65da468b9fee94b5134150746cdd3b4f50753fdda3491a898256f3769a7055da3a808c17298a027672ed8ba4b05405eaf1))))
(b 113
(b 197
(b 176
(k 0x8d6d9424e92313384475e644bd50115a2e9ba449d270cac36d368b83b9e4a336d3a43bb4c5)
(k 0xbf3bc3485244c946cf304cafe02f53b4dd0f58da5643a2e899fefb095a264a0bf60a84429824c9132b195fe8e846946bf2649d0bf5698228d3243cad1b80891a751b4cd252ccdd7a9dad9))
(b 203
(k 0x3edb3013d51b375293c5030d99a8875764a9498a8b9ba365fa8b11b7ea067da6c4da225f9e22fd0346cc580d347da063ecf111776a0f034e90e46cfb1138bb64d35f98b1d)
(b 215
(b 176
(k 0x5342165612983a34ad6d9daf321c3755a9594b0d04eaed1651a2e3798a1772b2357e5990f1d)
(k 0x12b6ca2e02e946c13280cadd2729da83a6693a3679c351d3d4dd26c36e62439369aa228084897ebb21c5fb64e545e3afb))
(b 181
(k 0x995dafcd93a4ad4050311d78a3677122819ba56a8c256ad51a6e7e8dd62a923f582839a70f)
(k 0x51afe1e8ba36888ee929ec275fa9298a74a2e3b9228b37487a223b9d29b1f6819b67a94621efb36dbaf3202789fa8ba1e79876a74f54053345e06095d05f6bf4a4b3264fd3b4f56c98b1d)))))
(b 107
(b 197
(b 146
(k 0x1cc44e7258bec8d52d272f5373a50d02eba6563048d2054b89bfc958970dd9d8ba795691246c0c2571d81a1af509a9ac819c906318f61d93a2044b4acc11ad7f01)
(b 176
(k 0x2157e5f20d0d1aca10e950912a6a1c25e56769ea70a6c0f281899ea7097e6283bc34c9464ed2148689642d84bf4e55a73)
(k 0x21a0609dce6bd8ba026297e79bc4dd1196ea268b9fefb2567f95a42880c352b729bae9)))
(b 203
(b 101
(k 0x9d3751744d071cd1b43c4ae1e81a368bbf4f53c43b53a1db2b40876ab4c139c14e9)
(b 189
(k 0x7ec6ccb1faf1035b6626839fa729eafb314899daabada46452bb4f541cd64198b03)
(k 0x1b2fb45cf14a46ca0604b95b6602649da438e6948871ccbb829ea46cada025d98b0321c733c4f5a6ada7b077728873248537606375fa0c17dc651341c15a6092ebb01234f55b446cc133bf5b28b)))
(b 176
(k 0x9bbc912814749f22d4d05d5343b27d769d0793b5b24683cbb481234855dafc21aad3d8bb1ed4d41e3a4d91a7ab7425729a5bcc1ad76449223b95ac5)
(k 0x810fd8b9ca7a91d394913ccc526d2b86bc4dd040cac9d5d9ba8da2e729ea79bec3fd5a8ea1a7e8fd8397a21f2b46e02769ead9))))
(b 203
(k 0xaed92f4733d4fd374e92744e902879f66e9d283839cac8127c8d41e06a93043d65a44d2b374c97d89d4cd6d45e0674ab492a0a1826e9eb1b7d996839d222eed4b52914d8ca5a2d996dd3a606a5)
(b 83
(k 0x204db2650d3a48d4dcd30e66e9d279a06469ea70acc305e26da0670a943d4ff6c80db133fbfdd214a791cc9d20c9723606ad)
(b 115
(k 0x1d2971b273324851d26d94212b89da4e643c445b073509f6818ec5092e819d23998c3d5e66ea068688d25c851e5d239a224f)
(k 0x3a48715cdb0e928582819c2a5103708b62b92e46a6e04093db703769a6a904665660ba45ea56d93d5fe6e9da24b2b44df625e52b6c5716c88a5e06ad))))))))),
(b 141
(b 109
(b 143
(k 0x296928fa202c144e1e4b942531275f9de9b11341e1e629da2e92a7ad142852e7e850c4dde5f823657271f60e12e2313c774a50323c5f3be032d)
(k 0x123132543a49e2f92a81893c64ef3b83cc0ce9255463ea020dc6728cef479432d))
(b 114
(b 125
(k 0x39d146f4c46920ea598244cd2469ad0511360a568f83cc4e0f0f0ef39a32988ce1cc694ba848f9da8da060fa48b560e4841f637450ad5141626db25489a06f5)
(b 143
(b 209
(k 0xee2991e791ea9525c25e0e7aa843b64e89a36db)
(b 77
(k 0x1ea610cc8b19ca10ac349ea6f244405222f9eaa38fa6d96c7307f9a58a339226094297)
(k 0x98c1db6959de8092e7aa275d0a0c0dea262ed44db67ba1e17f2f4a4fd25e025304796cf24a8ee899421cd2f2d)))
(k 0xa2bb46b3bc80cb5073d4515da7aa1e21b115092a77a8c0d281d1dda838256b32f294978099ef7)))
(b 124
(k 0x145879e26d811e1e791ac1ae0287b6cf525daa25deea5)
(k 0x39aa46b06b4c8f2a314b34a362074b37d0f2754ac32fc5491a619465c8f27b97e37bfc4ad8a89921284c306b4892e50a1e6daa5a65f9723784ecacdb41452e566dae5011eea92fddaf1))))
(b 155
(b 136
(b 119
(b 103
(k 0x1d4b1184432145b22c52e0e81a0a5f1e489a36819ee8abf4589228aa0a8c92a6f9ee73)
(k 0xa59f515458fea70ec4f3bc892141a52a5051a3c8fa11a4d42889bbcfb254224be2d8a2238b32539a843f6267aa0e8c9eeb081a6828ec6cf71e444e36fd929deb1))
(b 109
(k 0x3ed83254ecf917e1870323c3f5f681a1a5f9ae4a96a2a45c74839fa7ab841a5523e9325280f542528ce5fc94d64e83b9ccfd434df3c81e606193f4732952b13)
(b 114
(b 189
(k 0x2065f4547da07453dc819f64ac342e9520ec5d1a4fa96889bf4bf385073d4869fa9a9bf253592b1b)
(k 0x11b51481a1a7d91b7ccc4fd11b82a0ee129650a363594a37d3f0fa7e8ca529231b3edb61a4a54a9f313))
(k 0x1138e9cd86a5214912246f16c9f28414b13958a5c1e367b9fa9daa44283a9cc3b23c41cd62f9f665528e2448fa4eb04bf))))
(b 96
(b 154
(k 0x143604afc555d0d68a869993139f88b5192596bf4f7)
(b 119
(b 166
(k 0xa0c742266932489306a6465558ea8228c9f274fb40e6a4f0b37facaa0a4a2e2d50dc8b27c7f9888dd044f27c8b8e9cc9888dc95554b5153fe96a0a3afd)
(k 0x793998a18a654493147529505ca2aa9f314d530449e9660a8aa09ee96c95fb07))
(b 189
(b 166
(k 0x3c8d6a7266818ba7ca36b12844f2265ea5a7ca368a8fac1)
(k 0x206788f28b9f725304ff3bc92a4e7d93e6094b49d1b3f4fb57496b05ca8a94b29e0665c1c238ba2d9165183c64ad3509824f8ee2a4c127823ac4c16d837d8ab13c4cb29c77b04d70d))
(k 0x195eac127ca33c4a91fa39a9c11339b0d4e7888e2793a4f9e43fc613051313dea939e2f902fbd50d538226bd2fbd427c3485609e2a132c1fa86c1cff5890743582659e2db))))
(b 156
(k 0x16f2777c15173c51b3f4fb40c8e9fa58a1a60bd4f90ca3e8be35952448733e496a8a8d8fa25a8d9ce971d5891d17c8e8be4ec9cfb3e47d6091b182515554651a5f09f98ac2a0a0a8c9cd6f07)
(b 166
(b 81
(b 189
(k 0x3e44554a609927d97a92c4c64c0c3be5aa0a326187dbbd827093f0a596a7e5192b6f40cbd7fcac40e4a8aa5b1b)
(b 119
(k 0x5c54101b89e2cd85fe116778b507506272d3f42aafd899c3250a5cb53f7f9f683a67190a5a2dfe7da4a7ea0652d413f4de2c49d2c93e1658da82793e5532e60f31)
(b 154
(k 0x12146d55464fd14a198b63796253c4cf9131585ff15)
(k 0xf32b83b04f940c2c48d16c6f509f24a8494d6a13e4951e4fd4354f130de4b555505355c5428188aa5aa74fd3348535305f22aa98cb46f605214d4a5ac2a09deaad1656ff))))
(k 0x70a0e27f6164d7b4ccc14d483d2dff2b0c98ea97034342c5034556e296a727d212c5fe60844ccdc255535484fd8ea1b1b135274fd5b9c26094e0191ca971b164c11e56313))
(k 0x11d53b4cb13fc0a74abc5a66dc4cc12dc538d68e89d5b9626d8a7554c151c29c8da5c7452cc1514b992ade370703cb0c9589a5a8398244992e1)))))
(b 143
(b 101
(b 119
(k 0x1d436cfd8da34c52746d9faed2269294659bd4878d63ea0a244852764eef)
(b 109
(k 0x3b4733d42cd0d3e92a16679174ef9391e0c2bf35cac93a06f918262a2e2272731499869ca818d30f)
(k 0x1e28d16a3c9961664f2d5823328c1aca36083eb04278d67ca35665496c13cdb5486dbfcf91756a7a9466f)))
(b 96
(b 166
(k 0x142bd29cf91e49594e7c97a52bfc16cd63aa8a988ba05da0bfdf2a3ac50105299cd6279663ea02c1026b1b59cc4ef2784c54741484773bce6948752cce5224594b8a2aab1b4ccfb4b5fab7)
(b 181
(k 0x2da8c25e1e2cd826592753a2a4f28a7e856988ee3789e5383ea9d2e790b660851b052e3c91a7c8de2270f53996789ac0b3132952e328de3c91a659522629744cfd30562db)
(b 171
(k 0xbd46c8785ba031b264c1839a72705ba031b8398a6997aff3c40f2755194e6d858cacd65483ac1c85124693156f13)
(k 0x13e8ac111b5b8c12de4f0732c4ae0216f272c44b85f1cc2fa356f315260e7f8a30eab7214bd36cb10f290a96972962703))))
(b 156
(b 76
(k 0x959f280ac440636cb0fb7aa067e9de93add0f14587a56939da7c96e7ab04f1)
(k 0x13b4ae1ec11d440636ed49c2c6625b9fb071418dbd476a4e4690165a1e7a9e2404f91ad821ea9d304184fe279ea8d5b97c21b2760893b045896f318389899749304b776851c6cc17a9e273))
(b 86
(b 166
(k 0x20eb713ced4045ba4209796c1cbf8d9422cc7925cbf81cc41a4a18d92a809821817ea525fc6c2c6dea5c854595bfc2c4fd2d4979581e606b32fd421fab11ccef2cc975b99313)
(k 0x993b44ad7a83a1a69a2e6fa1f2740c29d32369a65ebfc2a5325a9625bbc40cca74c97a4b8495896e4f95313))
(b 119
(k 0x8dac4970d246acd4545452e2696bbcaaa26fd)
(k 0x25679294691645151b3cb048d1ac9509714b25e2b493bdf21213cacc0f2bd52e434925490a96fd3be56ff17a588bd2c4a73c85ec55f22c4bd264a75087ea9d2b13))))))
(b 101
(k 0x16678a3479454a5226e111345ddecb03ca7ced8188d679fa909c23b51333ddeb7)
(k 0x37d1b1138db0c6b2dc5882c292c76067eac4ef0a53f56265c4cff34cf1305862375d4751532cfd3856e912263fc98a366f9f6b18a8a2c6c792248dc553b5743c92a8d91a44c0d6e70982cf)))))⟩⟩,
⟨⟨(b 131
(b 160
(b 100
(k 0x3d8ca959ea80a1a37bac3c8ba328fa369f2a7)
(k 0x53a6c7905b9ccfd3e81c8ac5112471459421cca1114a31d5125aac41093c6029584639a2c9b3a8415031f43389ada449ea755b817cbb011f4f515c8926d4e508dea5))
(b 154
(b 96
(b 188
(k 0x4d541224db41d2d09ea0e4d7ba569f8faa09d41d4e642a0e56d25404ba9594ec905b3da4a4293e80890d6d1d5048514527c05661ec2166b25405414bc5953e92cacbb0f)
(k 0x4105d44bfd531dd1538cf113d729f292a8643d2578a0ef70b387883acd5b0ba9f1ed2538e6624eb37880c74184acc7b38ca78983ac4d0f1ec6d29cfd1951538e56c9))
(k 0x10f46ca91f49f1d4f72841c9fe7ba24a5809e79959c68987283d2cdb8da2a969e20e51f49cff45c8941dee69a34072c6e124d4689244a14c9))
(b 142
(b 109
(k 0x3ed3a5d3e411d78a44b64c843cb65d52c344acf14891a3ac6b2344f4251352bfc0f644974998e8368ba912261ec9)
(b 94
(k 0xfb4250140cf713b285be8ea966d84cbed0949d01224e395bfc14349cba89c363a3dd134bd03808474b70d959b6f1)
(k 0x1368ec348b32492a6444d2254942429124c891264e33ee56133253d5132a489274deeb)))
(b 178
(b 94
(b 188
(k 0x10d1417592b3dd4184872a127a508d6bca4a868b696c741ddf644a4e49d0a4f44ea2644e96b9a947b2243926adc16d4a21503a08fa44a0b0102d94a128e909808fb4267a9284d4f4754052518522db)
(k 0x13b96c0c5290928501475ca6d93285276f7434ff0a5912ff84a1a8a9c6435f72b))
(b 114
(k 0x8eb94892942961f0d42444bfd4b276f70393a93e308e20fa494e94650875448269ec8e88e99d0f529b6a08c2399d5231b)
(b 119
(k 0x1cb151307d944eac93dc1f54e44822e7b131f4f5494f73a90aa51ec2361c8a3bed9287c4cea7f8ba91)
(k 0x116c9274914950d214f711d92925879bc3a87b434174998ea26771cc2571d2eb253a7f9523e8405165d1f41351644c3d4a133133fd22a7))))
(b 166
(b 132
(k 0x2e9d516b7474474de0cab711d75976569d3fc25679848de99)
(k 0x44d4b034154b23b0d4240f3091dd412c52d95ae27ca0211aa54b45b264898ec6c136365885111b95a34b74049b5286f1751d404f944932ff))
(b 175
(b 196
(b 94
(k 0x84a14ff103899fe3ba4e515758d9e341237050ff84a363bcb446e2e7890a74a5adf)
(k 0x4245254f0f37c0baa545b14c921414b0f4593e4299246c6743c8533d22449d422c7746d2d1edd6474ff1d287b254e99))
(k 0x11b3c48d49d4f50c9911b274a53a8789dd1a879331308d81a3687ab6a1a9e4e90a489325d47c1d46516853c4c77489465490a192a722d325083ac0ce507581c6cf1184395d28ba4e8db7d1ab3))
(b 181
(b 130
(k 0x40e8e5d37cb344c162399e94a4c9670f53cf91e240d1b3c6824c8174853ca3489265be075529e4891f4852661f2b)
(k 0xbb094747d2a44261ea505d3d85d4593eb1264a10a184ab69da268da0aa39ee8d))
(k 0x244a7234990fa588b3488a25493a3893246c6c1e54e46932ff))))))))
(b 147
(b 136
(b 160
(k 0x13f312dcdf04edb4f64c83717c734f93709)
(b 174
(k 0x8d6f9a656a1f131074f91a306024cadb09)
(k 0x41cb744c8d4f4d30b189a02468ba22670a449d224994048d07589b04b71b12583a8a879be7d91a1353f37d0f3ec1d47d5896e879c2368e24c93a46c6e2693)))
(b 101
(k 0xf112b3f61207565b249346c4ae128d81c1c1d59249a36e1084ab49924d3d27c849ecf240d09484fd27c5d24d6eed)
(b 96
(k 0x11a932cc5d2267596e398f214139b247956d961cd290eb1c8ea3094a39c6c8546c1c8eb4c264c1789961033ab0c16f2571a5b1b43c16cc346a270983895b8cf143c4b5662ea5649b25c2fd)
(k 0x18293264e1214c318681a1227d6111a32c955b405358d93287a5b073244f96289a7a4989924d827096eed))))
(b 155
(b 136
(b 181
(k 0x57d0551cad2be0f2911bca113d1722dbe40def1d)
(b 154
(k 0x1ef0711a45a0a49a0ec32442960a469128ea0e7b8752454120a7ba24e71b)
(k 0x40c1f31b50662a79a68ebd5053dca491b58895a3691609ee24a39c6d6f070a7485054d4778d89f2349d619be0395ba447d37c8d2826f9e49d29526569a713)))
(b 96
(b 154
(k 0x75959928d9d690d04f7)
(b 166
(k 0x44d317e9fe84adc8da12539d6618eb609174a5ff2b3e4182637f9263aa120ba73539f741434475fe539f684a06d3)
(k 0x92a831d3dca496ee509346e3a60a127fa827bbf50d1824694e11a7311a499fe358ba5bbf69682a1b2b0c1474ff3acdf29d0386886c7513284eb95b4cf9)))
(b 86
(b 166
(k 0x2569fbfcc90a1469c2c31c4234ff5065689a5269a3b0911d7594e5096e709310f2899fe4c86160cac9ab8521a5c6d0d)
(k 0x24d2b14961a125b8c15042272595a831b4a4f77ea1b0701e51aa0cad869f9e27b992e1284d3))
(k 0x5852530c84a3b41414569bf0d3244acc98e90330c8d11a5396e70c6cb13042c32b84a36908a514a8d1d68926662ffa582349aff28ca1274994747b494494ca2756ec9a0bd4f7))))
(b 101
(b 181
(k 0x23a87a567721ebf1966f9eeb320e769a646cd387a265fced34d132365709)
(b 193
(k 0x7bc5d29)
(b 211
(k 0x1ee127bbb507056a3aed3c94e46c0d0f09694e3dcad1384a3a949f6f5)
(k 0xbb0327d433842971784a525997e213034ad1d454774a4f70734c2572d76a2a9a97f1316622e9698d134a51d04d3c9ecd3849f6f5))))
(b 96
(b 181
(k 0xf121250a02899e341212df414f7236ada02898c1698ef0f28287a068aa520a3d06370141e132b)
(k 0x256e140d1314946e1294a4a256792dd012270f12995a02a388eb0e968d819ef0734c5ba92948176532b4752d12d8da3a61ace0658513405494b42ccee4b4a72659261cacc134e12f5))
(b 156
(b 81
(k 0x13e7ac6e56a4c240c64f29c7b84a0b07494f728c206ada48524a32b2b5274752d84a0eed21e5698a7693e50982469eb0d)
(b 71
(k 0x1f6f50a0c26bb07096bb61282a1e1ed033ed0583d2483c9425741aea4aa4ad26fa0aa7a5a6498276c0425705acad27ba1e94887c1cad3d4ed8497f0d)
(k 0x7ac6e57094040de1307494c12129aa5a809eeed18a839db0d)))
(b 81
(k 0x26566c91668e91d2b50d5196f0313576a0e89896bb51da48c2a5f4134c27f414b70a8e8f7615e429d86599323d9434995a1b09)
(k 0x892743d91a33a949f30ca12fc89a928ea5e8da664761a2c3414152d0ff2799252d265709)))))))),
(b 102
(b 189
(b 207
(k 0x8303ac0c493ed1e8a9c6b1304a5065418c65e9821ccc131cf6a302e9cd46a70c9498566894e5087e8a92d4fc7328d2181adc4ac962f9463792b38ce6868258f72b24d8eaf)
(b 186
(k 0x1314e4b1cdd13515194accea267da1b5309cc16e6a9a2695d1c5b97a95a6e6198253828ce62fa52792455f5b)
(k 0x2478751d1b44ced4652b1da95a333f0948bb734ad8e8c9ee44d03465c7252869b94342d1b44d3748cfb38d2627eaac0cbb4450d768296084a5770525d2338c0ef11969c661c0e575d)))
(b 119
(b 197
(k 0x164294ea3b839235223c98a5ecac45cfa9f8e61dcd74397a5dbb4f712b2c9223eb0411e87078be5e8ee0e4713987148a4c2eeae92a46909ee7d9572f4fb8da2a9b84b5261651e065d)
(b 185
(k 0x64b1cb512c971f50350440ce6a713728896c305182a824ba06d1)
(b 177
(k 0x3dc176672e9263bd7463ad54105d976babaa9c4e52995a2e7baa29ba46d10ba95a06149adcacc1ae9eec3)
(k 0xa0a52538ba85bf5210a795a528da4690c45032969ba427b898bdd374e4ef85a5691a0648c98a56919eec35048d083488fa39a9c9388d743454129dfa88a06459ee7194b3dd8725))))
(b 105
(b 187
(k 0x12da7a46331bc8b3aca708b8294e37cad0d06f3d9165aa1a299ee2ca5b39)
(b 196
(k 0x4544e5223c9dea494e63c141765aa49d69194e37c44e3)
(k 0x2730d0ef7b9c686a2a63a4c0ca6d4c8b2498e20bd3cc4417a6fa0a5a5d993174dc82a6f0b288f7434454de86c2c593ecbb4f0a382a628aa1a0f7114546f2830d29e72ed106379c67b90ec1)))
(b 98
(k 0x7929c6f156aa9867b8a73792676890c4c3914e6f3b68e062a5244410e479959d4a7a16a5a468192948e8e122b12ac2ecc28aa9e567b9745d96a438be5e94e3e88ad04c33dd5651)
(b 91
(k 0x1eeab30523434fb10d90aba71c4c5064291c0c17dee479aa7d88b1ecd1518de076c0e82b12d507390b16aa9a4656a1ab05ae8829647d46503968445834b40d872b)
(k 0x3da1abb344ed12c830733da1a3798e3eabc2447d379068ca9c16d5e28d7663851af5a23e8518beaf2f4831f54f2b))))))
(b 109
(b 189
(k 0xaecdc2ce2251a722827d4dd0d245c78d465151377197aaea2a6484ad6f054dd1948ddc71922cd08a9ad225e8ee574b73e946c107dce52952946719620fb71a532b28c526469ba52868beb348abc95)
(b 79
(b 185
(k 0x26ea1304e14652b2649512a60c8caf050995224c8691b4c52652b4b)
(b 203
(k 0x46f1b6b06b48c44832bc992543e94635a9b193bc3f5c64192a6a9828cc942bcf30d)
(k 0xa8d3e227e9c7555053104ac458606b88e35aaa097a4190b3f54b40dc72514b88a56989c62574b40cbd1ae33452bd0d)))
(b 211
(b 124
(k 0x7d4c9aca12227095e0ba4d5b94291)
(b 113
(k 0x991f4b712c930e12dd660eb0595a1a8a92691)
(b 212
(k 0x1aa8b16e6a92e49986a528c0ba693582f974b31f56e91146990f2187030d5153a8c22571142d19454ba1ac1751539355153493295)
(k 0x2dceb3bcfd4e50d4549cc6430e0a8aa6e1c73f28cc38cddc951224a926598facd))))
(b 222
(k 0x1395ba27553bc4a68a9cc14ff40c29f39354c3aa9de94a6230c1347d4891ab728495aec449ba62122b72569ea19da4a53195a8315434285aa619c2519393352b19)
(b 233
(k 0x9cc55de59c1495a8aa0aaa506731138d0d26eaa9762fa1b29095899163e8d71916e94851b841cd22b726622619c62634b28d2948d418a835ce51538cc38ca1a2d)
(k 0x12388d75193f4c553c82a2a92891c54a388830a8e32e108f5281d0d41a9d47d4897ab72462235548c5562275266965ea550d))))))
(b 130
(b 98
(b 212
(k 0x37b0ca10e52344cb742cb5264378d224906ab061d250e3e8f2b3)
(k 0x1394149a88a3a96a7e7fa277333439226cc9668d956c3a162ce7e51d3f959d490a3696a7e599ee7fa725855d456575f08355a3a7b8de5b94323))
(b 100
(k 0xfaa10943e95e284b52eccb231e475)
(k 0x145424d1d49583f6568da4cfa4b8e2113499f49591e4bcfc6542ceab1070994794fc873094b1c47f28438a5c272bb388d6872684ba566b22c5d2369f89a3b8b257a1c79194eaa5)))
(b 95
(b 189
(b 207
(k 0x132b90a19157aa52341ed4a41acc3b4bd2e91a89a561a239a8cea9bac41665d258f63794690926af)
(k 0x123469228ca849509b9bee695a32a51d45292a2f98eb32642bd224a96e1373ca449521d66235372f49521d4b17))
(b 193
(k 0x5b9747b8de2ca34bd264951864997a5b85bbdcba194bd2547d3248737a9495832cac871ec912e9c28c88a898933aac4529223e92a2f98e0657bcb50eb3)
(b 214
(k 0xb7579d46916e959f6599742ed4257a34b9028deebd3c96a43a641a26f2dd7a6485eadd2b2e9c243a942ccd2469765b9425a9322883ca8c831bc972dcea95)
(b 186
(k 0x12952b0cbd264af2d47ea3295b3f4d046ad4af7eb5cb34b426ea5289664881f66eaaa94d20b39c9e532f7)
(k 0x89adc832846b1bc82a2a969ecd72565096e89a0a8a895974934c4ef4a46f1db1558b4444dfa6ba428aa32226fd454deb5)))))
(b 186
(b 74
(k 0xaf284c106b608ea8e97652c753855e5e869304bd50a44a98a12bd535e96f51c2bc4a01a86463aa644b6a61288270a263c8c9a386b306561426938696a50d2294b348c4c966618e6963091a288ea95)
(b 81
(k 0x519164997a4b8fa75304711a406b4b6088a2697a0f2af28cea9102f9bcda3c85797c6b28d7a418ea991ee619825b86a9f51d3dd6611d598de1c9f41be46fb57a342dc6f529465e8724c8f71bd5695)
(k 0x4bd248b1bcbd284b704b96e4b3a9061c8af3dcbd608de86a4410ea31e46b3681e546555e8ea990b72bcde7b9426b8579f4f74b5668d0392cd2e758a24696e4188ab450d30cde95)))
(b 74
(k 0x1169525cc33044193206b7bd2d6121d2a60aacbb2f4475264aac450e3a8992aa3a96028e645e7595a9444d665e9fe8da566091941513a5843a44712554b16699122c12f646a1)
(b 115
(k 0x767d31cf73548730c2baa12d94a61916b7)
(b 105
(k 0x264f71ec875cc8d4743ee3a7796e9314d7b987191452f9864a9066f23a5291ac1)
(k 0x6f1f44652e2e825e392eb8c7b49ac4c126438cc730cba10e8d24c97304d65e85d1bd4b4a811a1c6f30cc125d6ea5)))))))))⟩,
⟨(b 167
(b 180
(b 151
(k 0x45a8cb31ac0a68b988555794635a1c22cab26e8ba5a7da5caf9d88725c892d4af98ab4294d60672f90e4ba943baaead2cd1619ccf1ac5f21d3d4543387619e5a3592e8a9ed471d)
(b 102
(k 0x2d47b1f4fd12d4394261a3a51a9ef50a2c04c321d46589565a8facf)
(k 0x26f192b4405a24590e6ba6e8f9ea294af12ead0bea130e621455596b01284ad47cef49d03171458fa42738a19470147c87465b23e9fae9)))
(b 188
(k 0x3f414298994bd1b4791f5ea25cd1284087ad943312256d7a996026bc5c4392210f013ac2e90f1d7a8f23e9fa9d3ccdd)
(k 0x1053a48f9464bc051d1469ca66409e68ebfc0da914c4ad374877a9ae739de8f84e9de92c5d1935ce7376726783ed3af58e8a7bd428d2e2b47b2d662578d693c5e0323)))
(b 170
(b 196
(b 77
(b 192
(k 0x2bb15559b2a7474226e3558aa2f9ea399aa4b90e48c942ae2ab1a267aa8b173452115d90913146539573b2bab495da4aaf458aa16dd)
(b 142
(k 0x75aac650ca46c5c8aa9cf32667f9e694818994758ba4428e1a8a9d653a52dd)
(b 157
(k 0x484c32ac911dcdd4a443672808dd94abc2ad025293217b0d1d522a3)
(k 0x8e94690bbcf335c15b1355a3a68c0420d21518ee949de53a3a6ac34475d6869134cd17195253cdde0569dd2f155641d52e48a8a75a8dbb2d))))
(b 112
(b 113
(k 0x899cc234e64391242b74f3)
(k 0x3d4d52266ca2e869ea399d21564b8a4cb51682c55ba469dc870898a9424288ab743390a3a8ba3daac614e91a8313b4592e6c942439d20f6dd1ce45a05562169d89a8122431184e6a3))
(b 91
(k 0x52b54435baa330c28daaa0ae6aaa5a38cd5699872702ca2d2d204c35192e031a0a24d32052321a6aa749741ce4435bae922e1d5056e8dd485a680a46af)
(b 151
k0
(b 105
(k 0x90a5aef344b30ce69889a0cf52349149ddec3080a25567a853aad7a799d2e30e33992279abc174f5448826c84eb9cd94097a5291a1bc81174f31cd22a3)
(k 0x2249d2450d49cbd34420d3a1493bc554e5994a7195e2f94629c5d08953926e3484204414e91242a0ce9112af1163da8d56102a30a34ea0cbd5041750644a9c3f54e91abd2301))))))
(b 184
(b 112
(k 0xa320c8d039a35b255902349de6b274853a43d4834ee82969aa21c8b1b28d3d5473914190841aac8b1a4a76e8357a9fa25ca76cc541b2a14690aaf)
(b 105
(k 0x40b64f50529944d7a9a35f1218b90b23026a8d73215154894a40b4c195222c9a29fa2e9d)
(k 0x53a6448db20e5ea69a2e913440ea91a09a6688489627553820e2a914e9d30112135a3a969c6808d3939864e8a5073a094aa330c970f5ada767208d91c5c52b752d579d287)))
(b 192
(b 166
(k 0x9cc152d404e34542262e9294e2349d56d14405222bd0129cad5049d44cc45397a28d3a8a95f1d)
(k 0x29ca16c9a2e711548542234ad8bbbc87048abc81494d5455b24ea4256cd93462e9fc042728aa0ca32bd5add))
(b 180
(k 0x12d3d5054942aaef39d566c8d32752d7aa84099b8da64ea72737a9ce77c74aa9154152d2bd39555ba7797f45d2f4fd4f275eaad)
(k 0x45d0e48c345054786b7448a3a6cb9c0eb736c9565297a9293a909a26988d244892f42448243a762f0122a43a5aaa94a506020bd57d4a732740a3359cd2da0a463af5)))))
(b 158
(b 175
(b 136
(k 0x20e269d224b32944693289a7e44abc9da6e2264e7594e8f93a0b3374fc3ca752748626a3)
(b 146
(k 0xe77fa8c4fe9251c2d37454e30ea9095e719628aa7e28c972355b13)
(k 0x8abb48728ce309bc562e90937939969d829dc73f39ca3466160f671ce49fc54af514106ad9bc862611232e6e43926a0b8c4cabce71c6909cea0a0c40a8235a324592173a8e56ab)))
(b 171
(k 0x5399e7390f392bd0b10d21d468aa32a2a42619cf2b07fa0dda73ab4e3)
(k 0x41ab53930ccb44d45041ab67273a56408fa12b5461aa348519454c338d396c8890e744d4661ce48c94689a1a909072b67bfcf3)))
(b 155
(b 166
(b 109
(b 184
(k 0x7d2446b264a1294b1194ad)
(b 188
(k 0x8ca847d4a52527257aaafd4344de1b1d06d4893a449314653748d1d3e95701)
(k 0x14b1d23a7fa72a59fa52e2a99cac7f95a9ca2a224ad2649d1f603230bd4c8a320d1d4e8a58e76b06d50957334489fc747952cfb0b)))
(b 102
(k 0x1151f4fd0b580a3b1b2f54b0bd509565195b0b15a1a8ca2c8fb13)
(k 0x286470d4744c6460d68e91241a847d2ae167e8ff44d31464eb07596d3150a730d0af48886abcad19459454bd508872bcbd1947d52c76667315e49859cad224493217b2b2450d5095af3)))
(b 174
(k 0x6cab4910a16c95a813ad013f44fe027591327f016ca2a48d01869a644cd37ea9c7ebcc87)
(b 180
(k 0x14ea1405252747d21a4ea3a51b3c53a5607d65a369fa9e029995afd)
(k 0x19ea10c33994ed90839cc355d1f44e84ecfcef0aecdd22d92b54e90a4f0121cf314130d0e5195e5681967d9b99c1f66e7934cad539e6fd))))
(b 143
(b 166
(k 0x39a8c9727428e8a89a6635a9c17a8b5283d9e673375464e9152647b0d4b34cd4e11353c6cf3454d72b11b5894a9093a8714995853e6ea7575238daea92a42798b301053e16976ea426c9464e90ead)
(k 0x80bf4dd474ad11549d1980822d46872d4dd29c8aab5fa79bb4d9))
(b 146
(b 166
(k 0x454c30931f48d58890a84c31746b455221467956a4a730915795a0d7111ed4685b74405224485268b014355e5098626235882a5a5650c6c2b4ee809fa8330e2aa7)
(k 0x1152028a95e6184456640ccc1471b80986a7495ceff484dd42c028d22799cb9e2685bf424aab61a025681ad1a81404ad1cd465389ca42ff404a74cc29e0b1549e26ef))
(k 0x256ef3ac6945c7d244f30a356a3685a56fd))))))),
(b 184
(b 84
(b 166
(b 212
(k 0x719b2cf0fa4a9b257946718e408f9cddd47819d423e0608f16c0e7e4e8a705916a3c55275b2ad)
(k 0x2b70308da3eeea399495b0e1266b3548328c3b3f2321bc5124c47c65b23e80b5b35b4fc7581a7411f772960651a42c39c6ad))
(b 171
(b 182
(k 0x146812954b4ac1470331de67546c245aac5)
(b 210
(k 0x22b7c365c60eaed81d6c6fa0657a2a93cac40cea6fc6c4395a1959e4a93a6c8fa498d34b)
(k 0x6a9c68ac051f4cd3752c375062c95ea49166b8de22ced52e6619ee33b54b53ce425ef329d334dc53b15be81cac1ba8b20d4635897b651ead)))
(b 165
(k 0x2b54550521454af818505470323cad1a4c587b74df46ce322a2b5c68ca5a59b3c11755475be52d1d5048f2555528606146752cc8f204a11a61ec7)
(b 163
(k 0x26eb38eb3c27f5b82c34c329c28ccf4e91e4695ad91c6ae98a8094e48b7c409ba47a030f)
(k 0x28c9584ea9616d9c6947c810834becea3a3ead31c0a343b749a2768352d2f7493a8f9d60685bb4cf43ce3)))))
(b 108
(b 112
(k 0x22df6dd12a4391a38b8c1f6716eb54398e24a91aa30e26e9a2678b28f)
(k 0xee8d1a41d46995a3a80a0612b43ceaf33ed2211979c3d0138d9e0fb7994e4b926757a9ac67a06799f63edea87a840d2f51c89a1f67ad7d1a76a1e950d23991e73a0a629d2809c61aa753edea87))
(b 76
(b 212
(k 0x40c3552a81a2a53bd4e743ce33a44ba1e31d2a569c6f3)
(k 0x15f7ac950143c4892a50a1ef34dced12782a06879f6188a0bed0fa98ea40cfb43cf35c81aceafb3549548cac31e1e74986809aa719de1ba4d43c24d566e98e75255f73b))
(b 68
(b 196
(k 0x18b01050bbcfb2445aaf93a8790f3f66e62a04f51f64e9421c89aafa0674a6e8d0934049e47841b1cf52ac67a5cd64e9d4459aa1214e91a194187daac752354607b6e9ea55274cf1cd1ead)
(k 0x4ddbea1404753f4f53ec2adf6679466e9d2689aaad07da051d77a1e80a066e805a8f7db74d9234d156cec91))
(b 60
(k 0x12a67bd4ed091799eac51f67a9da09d328faf53b44d4387da44874fccf8083f4d6f3879d43a4fb3a9b29b9be4fce98083aa3c9d20411e519fbece9568559baad37d2b0b)
(k 0x1e76b09da9942f50f5b59fa769c435a023152b405e64a8959d5ea9113f7a8ea7d8c51d4956f9d22029d3a4e238cfb1d4256a177a026cb7d0227e74a04fb3d49d3543d5c67d9d27156c2cb9))))))
(b 189
(b 166
(b 188
(k 0x949b288d3c53df695a6299cb4e308fa7a229994f3711e03951a52438d34f7da567696671821cea959137754c4ad4f5f4fc9d81d04c50c559817a5da18a2439268f3140a271b892e9d1a69ef7)
(b 180
(b 130
k0
(b 151
(k 0x12d047d354396907032866cc55394dc4cd371ba5a4b475a185be872d58ca2f7)
(k 0x38c465b2093b38a3614654f7b8b3465c7331f60c3431447ba32ad13f6795a28cde660e3568ea289f694bdd3fa7a3c9fa668aa9e7da9c81a569290338e667d81ce66f7a79da9d)))
(b 196
(k 0x13f415152249d40415f99dd6529f9458cad2a88a12bd2105fbaad2aeaa290a8e820b3a0c44126b31ed46438afd658f5dd6f47b765b030ea538ca448512251e54d3afb)
(k 0x3b41467e0a28799847d068e4a8a3505514cd3f0dda1a2279a332d3c8f3375530ed4399f330793a95b4325253845174f32bca129e8243a321db55585199985f1749531dbb5b52c0d2f))))
(b 160
(k 0x12746d153bd0d3cd05374139689ab33568d2a4a02079a39ec146734068ed11f46901ed3aa323e8e87a09e65b44b48a418eaa8aba43a8d1f48469116d5455bb03)
(b 170
(k 0xa78d13bd014345f244691cc7991e40b1d0321d1b2b)
(b 176
(k 0xad47d0157411e6791b2b1aa5192b1f6ea02f3)
(b 180
(k 0x13f0aea3dc641a2adf43cc5274102df5096651b1cc3344dd2ce9ba3e639b229f1939cc54c47b4051f5759e126c5116a98f6ad08baea1e8faae93b3dbaf7)
(k 0xa3295baa9a969298a8dbdc4363608b6392f3b4ccaf46d9ef3))))))
(b 199
(b 166
(b 188
(k 0xa788f3dca18c9da7dd551501c8a2792948d1d47d226162cdfa4a9f6454d129cc557623393cc969b2ae9e67e9f72b0f7a7a826ba4a629e701)
(b 196
(k 0x307114ecb496a3288b548f03da55ba5393a04b53d2d0b4cc5694249c15ab153ccfd4044bd2d8a9154b53382a8279a02fb)
(b 180
(k 0x224510dd145ee7d986ad95e29dc75513799a32a79ba1bb1fad9da628a7a756f4fc6ca673728ce47bc043765a29e9512d4792edd2cd197b8456c6dd2d4a76aa1a418458f68f29dc6ad)
(k 0x99c54e33dcfb))))
(b 160
(k 0x95c9dd28d92a56bf437d5e8dc04c745505)
(b 170
(k 0x15350d0d37c266dd43a022c853cef153548721e418739dd294162add3f55b2b)
(k 0x22b2b04b5bae995a360dd96cacc747cd933d014e480b8e16fd24214add484fd67a6a6c9d226e87a0459dba90a3e7e956ad1f54315a3ea028798ec5056a2dba3761e3da02cf85bdcf3))))
(b 160
(k 0xf68599edf0891e67234a360badd4dcc595a2afd139a092dad9333ccdda4c0c14ea32ad493f4d16f868cdc876aa0701)
(b 136
(k 0x959e66eef3dc6947d031be21f390a1719064951e62b7dde8a9b26ea0653c87b7549315017bc2d1b)
(k 0x1568198e6ca0a77cacf74cd3b1d27b8f76ca9e81c2c7b9d28d8969d2dd42cef364d54151b0a3739227ea06638896ebee568d0d537de680855a1eef3741f5a26ebdd2b85a36c5))))))⟩⟩⟩,
⟨⟨⟨(b 171
(b 154
(b 111
(k 0x9a08a440ee926190665982839f49315f788ea8ba3e7c996952b49ca2e174ad81a0e89)
(k 0x52cf13e41f67a6ec0c4fe6f2b115b0a4a3e896be4578faf12266e8388ebc42bebe458fb1341e8a930893f9032254a4fc117a4a947294a7eb58d262cad3727c1a4a54693f133e9e2c3))
(b 175
(b 188
(k 0x458fd9513763a26b347c3e6e2578b61474ec4d17a29532b08f9c912a08915790692b0428f5b92a72a0a5a24f374e68b07)
(k 0xae906912bca339419d234510b938b2ab32595a5e8ba3e0fb3f5ae270d089939e28992a25689a7c8ba2849d5b0b47cf93c4e541aac49e167c99e8f89ca0f2745626d9))
(b 178
(b 112
(k 0xf3133952d434ab)
(b 119
(k 0x57d252524e4587322e8a57a4c174793048f4893a859ca5cb641d6723f8e627d3d11b8ea2725274fac3)
(b 84
(k 0x7d44cf90a29f42462eaf4b636aec740b69114c5f20e360cf5799c831cc5717c515227591a44a3a7d6191f39056e57258d92624d4641816e4a912bd1358c3993e2f94b393e58727)
(k 0x12d1813e98a9c912479164fc6caf1b261a2665a3af9))))
(b 151
(k 0x8d254f94750d28a2d8a69168d24d29349568695f2b0b7939d285971474c1425f33709bc9d16ad02de5e7d584f931856ca53d1498dadc41a2b1d3e51624c5b2b55f13)
(b 181
(k 0x2bafb0fe728be9f9e241a5a44c7f20c4327e725185b8e9e4274e641a3e459b2951134ad9ead)
(k 0x23b033c52f23b1f45c2df2781a3f2b4dd0b0a99ba4e134a51f48d5b8d924c9c93a92ac29591ac33c91b2752a1a55a0fa9d04fa72c3474fa419e4ab14955a3a04955d7e369ca55a713))))))
(b 111
(b 98
(b 184
(k 0x3ac2ca52f4c5384d93ad1b3fcad2164c99e3499af9103528a2408d28b89665932f1)
(k 0x3e632cf4051f12b7da167fb4ccb1037ca2e4099e3c52340cf922cd280b84256737c94a0ca3e90de299b143e64e819d67f9c2ad))
(b 112
(k 0x204294f64f8d242c6d4c9c22a902819dc3d8e63b8ef385074acbe8185522c5f1cccf41c473850329a2448d134ace540ce61ca8940d2b5a872ba51540e1683)
(b 154
(k 0x3c52281a0c45a944883abc50352a4665a0e7d1f219af941e566ea368b82ea960689)
(b 105
(k 0x4533a745d1544d408ca48a0c0beef41d32349f4bd107858e674a067c9ca679d68099689)
(k 0x7522ca50a53e90241a749110d8d9e26c84b54a6541ccb24656106c172974122c11a4754185d4c893c1cdd33d125ea06f9)))))
(b 151
(b 168
(b 146
(k 0x2d416a8d95a0e05339a249922c6956c9c116ad266569699e83c740aaad93a92baaba13256cae7e2b65a20d1b4b63b13)
(k 0x479a4911e4e50939cee23fa827092d8e9ca77424678ee4c95a60a1270a2611eb522d1349cc73a4d329070dd6961c2734748b33e0660a6e13734c751e63863dd51d8989ec9d493855f1b))
(b 163
(b 184
(k 0x12713a398fe529dc9516cb705c94b4b708671ccf2859325ba4c3368a96a3b0d0a2adce64a932668c12644b515339e63ad9)
(k 0xd9969968696e70a4699c1c235071e4698e9821dd5a5bb94e908d4995b0b))
(k 0x2b50d16e609972b2bd07)))
(b 131
(b 184
(k 0x78a371d2750b2d4489e2528d2b708149a36529326c8a59b2ef34a84499d66ca549b877514af435e2349b223a8da6f0175a527f93714b46bfd0d365de7912b7f8d23a895c763613acf41db2f9)
(b 178
(k 0x86a442530b39420e4b1b8ebecff1227f942868eeeb1279b9fe48952f9)
(b 175
(k 0x12b3c429532789fe7590cb5095ad51b7f9e2a2a17491d6e51497f9f28b9ca8fa1a679b23b819d5f1b4552d19422cd91dc690fd333f516571d)
(k 0x15ed3365373fc0ba5b8e9430d47c285266c96e27e933652d8e92a7c8914ad3f20c95295feef))))
(b 181
(b 156
(k 0x5aa8e7daab2732cf13ac1fd825a9d7010ef9395e75a071d)
(k 0xa9224831e495404474e6669d6584c1335e28d9f447602af0c1474ad898cd49d1d2f4eb959f63ee168db650320645a7260844a8501254ad939d24acaec74ad405d6cf))
(b 146
(b 81
(b 163
(k 0x47d074cc939428e9f2e50539ca8aa0b2e0779ca3a792b495aec4c898ca4492a419462f8ad574952355b515192048e17d131e4fb2b)
(k 0x1273acfb4745693f4dd4f475f2499831324a7f8a5dc5255855b465f23ec1d1f))
(b 71
(k 0x3351d81c644ae8285c051f11a669124c9023f9caef0a2c9d2d4e48b8e87966a5e85c1cb5)
(b 61
(k 0x89be51d4dce93ad0347c4c8ba4a8f23f99aef0459de7e96a8293a8a41ce985c045a93240823dde3b95e45c74eb1fe028599a236992049d2b4a32460f49)
(k 0x99a79ca8f856ad4cd89bbc8b48d033a4eb3ed0b1273bcb52a9d67dc1c18d1d064778099a5a92b3e51323c93204cd7795e8587dabd4546d2d454969f60f49))))
(b 136
(b 81
(k 0x4749f93f4ac4347d1957e36f93ed073955d3a5450957da26838ee5784ec9c43474af41c897c9cac3)
(k 0x113a5c6c7715efb3ac7d3a5451863851d575f2568ee839ca809d27d92c11950a9586a0a5e8088ea4b037d9ca23846b0d034a5f20f2a2c65d25f))
(k 0x791493e4b68e895984f9475feaea8a949e2e105f3b9267c8e65b9420e7271f58647c8e9e33780a3628a7d1267c9867dc9ceb46e0ee5)))))))),
(b 164
(b 179
(b 185
(k 0x2472b30541097a3a9ea0c34f547453e82699be91c6cff0972a58e978a9bfd6b44d412a44f475065b89ea5640a5cb51027aa572f11d95aa4ef37)
(b 193
(k 0x29e95851eeab4aaf2b304d394942692565a9430d132509ea609a65e952ff12eab)
(k 0x2a713304f546d1d3fc25ebd94a3a7fa5b2b34c5397a559530d27a0a6a5f0a591831d7f827a1cc7558834ac8122d2d3061aa1)))
(b 185
(b 160
(k 0x1bea5204992a4c126e60a9c9501e4d377549625594e60afca79ea07d8ec4d2b9ba069d)
(b 83
(k 0x34c4ad4e229fea098a698e37712b5397e7f956f929e23b3d1f62648a067aa861234ca5c612951d246569d26ea78970ccb74753a2d57e26ebf5254ec1)
(k 0x11ec108f53d3d6b34d25314304f92750692c3429d824c95235a4a6398a9e9a65bbfc25d3a2fc9d25d06ab)))
(b 131
(b 193
(k 0x13d08f7f90f2b12ed32748109735aac14d3a4091a628f214c9d17cf953a4cb7)
(b 177
(k 0x11d62ac4a924c992448b294b711d5a9164994a9d2ac24e269c9374751bae9ca7683b9072b22c933b6eaa7)
(k 0x206cac523c9129c8d34cab23a8d88eb161a55a754f264ed0d24794e409564e9daa10aea5d3a5c94a4798a419562bb494754e93)))
(b 143
(b 193
(k 0x3154f3d435b42bb91e4ecad3d0875892e12f234b5ea46a4c2c4d63d87ea454e4e88f2fcb529d26c1)
(b 123
(k 0xf7374a4155da60d544692a4e896caced53aec24696b14c15355d555624c93a5a97693)
(k 0x8e88e9dd4f828c6aa8c153d265da1a23b2d769ea50a74524ee4b9fa72a3a1269944ca1554c13b6baa7040ae499274358eea55d94223a4ba56833b412f23ba84bdd65a82a4d62c5)))
(b 119
(k 0x11d1dd29234ff0a582bb47a9da20ca51f5824a91aa734c4948e3e8a718cee468aaa0c0cf1daeaec97285da9d)
(b 191
(k 0xed2ec8297e9334cc125ca10d325126549da5a97655825d631d2ad8aa784754f54926bb304ed26e948bd869db6521a4992e5893a4fd54ab5f94283)
(k 0x82a9c9707753aec8d926e544424d8a76a22a09831d49420d325880fa5bb2ac526bf)))))))
(b 160
(b 185
(b 109
(k 0x9da0e829d0835f98eac92f274ad899fa1dcbf8eb647fa4e89a3a13b3b264ff49cfd2951d0ae4792e448eec19bb544feee7fa0e8ba4e14f8ec6d535adb2df)
(b 119
(k 0x56a3c97254a50ee8c92e25cfd465aa9d)
(k 0x9bafd3b2241beff549764e93b354ff5695644a5ca5038b552e5093ea089713b44a56835f8491d4ad14a449ed1e256792253ab10832c51e45c9d10a5f9628b93b372952d465aa55942c1)))
(b 143
(b 197
(k 0x4766a262c549ac48ea9e50adcff3044a4ee5098e18f274651d4e66aa7)
(b 194
(k 0xbb2844dd76baa9c3f6ba859be8ba0c274a129eca1759ba9d771d13b0d085d3dbe628368faa72c66e8b93b3508ea9eba3596e4b85fb05172a49917ea71829d3150755)
(k 0x20d4e4bc4cb7284285625b8aac74db31cdf41c845b9062baa12ee3a60a1b1b13b9aa268c96f03)))
(b 176
(k 0x4d52131c2831363aba9ca324c51d31c83a4e8ea0e5ab113a042d765a9d45d135d8222832c94f2d506aab7)
(k 0x479b68b93a83285054b48da4e89972c710547a5a0fc46e3a0bb2d939cabb3f4a125d3ab713593a2e4b48ea5a93ac4974794e282b1089ce66a96a9d8e45cbb2845da9d6edf))))
(b 166
(b 179
(b 185
(k 0x2cb2f4b51d6cad21b32f2ad3f9b9a72b3fc3051997ad2a492e83a3a29f7545d4d4766f1b)
(k 0x25685b0e97a0f2d23aa092b42e5aa140d1910609b9dca71953ca120cd385855e6e7708920d4e4c93a5094147b65293fe5672cd48d9b2ae9566985ecacf946c4bdb2aea529fa3c7d9b92b42e5b25))
(b 174
(k 0xc15fb540c19197b256a98e8ec6c83232464a7b051d91a0e569a69ba8715)
(b 189
(k 0x28292c6d034a4419b2509261074134c938db1c7d84ea4cbb2dcc78da6e0c741a74a12fdb32d0bf07791a5a50cad4340d416c82de9ed93044de56274a73ee9e7734e3715)
(k 0x53c2c9731c8325a2ba60a4b2d20cb76a9771b0694b48f499a663c0c25f1b6ca0715))))
(b 184
k0
(b 156
(k 0x1034eadd1b30483895ac44ea36539266cc1e3a1aa5b94f2943582fb15d83894cacf92b5072982151f29929560bd9ea9f29364f92b50d14e94a1a56953354183ed1b2b2ac60c351950a3709)
(b 109
(k 0x1a53923d1505d4f4939ba328a915424bd31c2e926368ef27959fe9911549e9e23a4bb66568cab43564e8498e96a2b07)
(k 0x4ecbf5ad372b507092ab4d347a36b708f569a68a9428390d1155696a92a5cb72ae5709)))))))⟩,
⟨(b 89
(b 158
(b 196
(b 100
(k 0x2f4bb2bc86a225d98e3fd04a2a5a889c70b12938e1a8095eb53349695a519c65798e5a857cb50d5cce34a68afd)
(k 0x136811e48533cc522422d364f9465796a4e459224c950a345d9462d4a33f5119c826e831134450536db1364690a54bf65a1b70d4a4fd21dc6ad))
(b 112
(k 0x13f16aa09670d54cfd3b444e2294aa67ed2c436ce50db2c90fd0b65a559c6223150bb76a872d38e7f0b)
(k 0x2c98aa58728d2f4c91e4892a4435fa85a2a7c9428091263bb49db3c21adf9b9f29d84ee72b54059e6c9faa5a161c6a11e4db5cc43db33d09b96ace26152d131c36e869fc342cf0d4fe5a93bf5da99)))
(b 130
(k 0x2152b2e4a31e489264af42c31cb54c94656a1a4888aa5669164812b556e3)
(b 193
(k 0x9b4a4ab37c8a9decf23cdb039abe721599691f2b33df6fd3d44692aa29b64c9367e95a222ef36cfd9682374f39b6e2ad909ebf4654c9724a91e5e8858e699599360ba4aa1e6d87dcacca995a956c7)
(b 200
(b 88
(k 0x4ac2cfb2b41f52a48b8c558955697283a165eb650f0ef4e5f63f4ad24eab225c688a1f2b)
(k 0x12b4a9da5d33c1c6895093e579528d059bf55e8a83c974854fcc9235c6ad05946892648f276818592d9214cf3d48d1655a8f))
(b 182
k0
(b 207
(b 88
(k 0x156509be5e91e9ccb444e725a45930d2723e56fb0d9568fa47a7e4c9529c96ae3286679be9a9c61b6ab285b315)
(k 0x57bf51531c2d5325695e4884aab4992bdeae319ea798e16a992b656fb16a508995797a4f89fb8d151ac7956976d9))
(k 0x11d4e52d12b8ea16fb0f5b890e94a6a63b8c2b6e267a525488b2d5015d84fca5a263c5511)))))))
(b 196
(b 155
(b 113
(k 0x999b31d414872670d3a41224d8da7293aeab190e519f6fd02531d26bcd3322636c7)
(k 0x955a9673505a98d0552b1cd92b4a928c9121c298d686a0a619529683e9867491ea527cad0c74a9b282a1a56ad4a9a29cc2fc6b246de47a969ca4e7490e21ae906b8ea1abf30cb523db2a1))
(b 158
(b 197
(k 0x26caf22c51a84f315ab995e3687eabc9b4cd145cd525694251850a6cbb4c96c33d460ce47c44c35da8a63886bf5113cd5f31)
(k 0x1434d54d93c351152d330cd3f58951a4a61861c466339202869f64d9fb45))
(k 0x57c94bf28c2bd7e64a4b1b204a0a669295a36d5e63cb4929e65197e16a899c8509772d4a5314151e17f013ccfd5cc67a1a7e90e4d8e6895792548d8efb)))
(b 115
(b 146
(k 0x28499495334746fa0e7a9330b1253991f1b01ae3b2d5082b5ee734d9d28d91e63986c9)
(k 0x25a9937ce33ec1f5be8d986349227d8af21c91719d2fd10157a6a9290e26a7b9f6738e92ac71fa11b999cc8f8e92a17e92d8ca7a4a0d71b99a8b1d7b9f2f5))
(b 79
(b 188
(k 0xa9c1d1f44c5d9365195efd53c2bd325d97e51b643ccf95a87ec755e519426d97ecf08f8e9b251942718af5f8a12bde6f5)
(b 185
(k 0x28cad25437d5a899f6638a7b7ca3284db31d9f311b2e319e6f9b29e92a5198e83a6428cad2952af5)
(b 167
(k 0xf556c2cfd3e5394c4284c59a96a27735799fb1f266a79427ac442d5b27ec940f556c2e9ea598a91a4a1fb31324e33d6671d)
(k 0x30ca3057b1e66a287eabcbb43672df0cf6193657a4ea298ee910b49d9e9da46a186d4ed4f5ce26fb3d42bcf58e82fdb2a1868df7e98ee3))))
(b 88
(k 0x1ee67c8c345426794656cece3023e62ad6c9d26f9c6c919e509366c87bafca145546569c70b)
(b 178
(k 0x68a465b42d335151b0bf50bd4c73f417e48c76362f9465695243b8d0d11b4951d398bb47b7c47a4a3293e28a8f4cd5e61976518ad112a326d7ed9)
(b 70
(b 214
(k 0x16a8f7bb3d0d31c28e1664bd429636349bea9922679942ee6a42ca5225ea64a1a9516b46d9efb1466794a3495ae91921929536d1d5a9460a167a255e1c6bf23cfb28cdf3a55ad9)
(b 205
(k 0x6faecc73f53945491ba4e346c3257e5d95ad93ec456468fa4e456762fe16057a25f652dce36cf)
(k 0x286e93dcd938caf3f46f9fb3731d1b05aa64a5479392b5366387ba2aa2afd46262ad42ca146c8da871d57b3c08ee1e1696bdd395f8a5a2a57afd395163646cd923a85e1d37999e6f5)))
(k 0x2167eaec691f49115a3bb451b30ce30ad89946d905aa94e65d9d262946c7)))))))),
(b 160
(b 176
(b 112
(k 0xea8aa5c34a2a828f2aaa328f2bc1599234a32146553ca2c4e51e40942458af4acd54e92ebb0124eb1541aac08f3c93b2b6aa76339fe284d51dd5523d1922e421472b50423e568ea0c979695e87)
(k 0x6921c2bc7b30d0e4591e79284810873490280aa447d923a95614e55d2cc9348f228902950a35da568da163089225501093135151d324ea40822d9c752a4af15e4752723c8a61902a3aecf29d))
(b 171
(b 185
(k 0xa5aae26951e53714e95c0402ac2e7e34b76268f9fead)
(k 0x89a82a32bcf329c5a9769c8fa53a3c21d464aa56479e63596a808bb5395ad518655880a655e162872ecff5194e4848f28c2ed46a291f2b1a55ae9))
(k 0x99455d2ff14f05041c34af7494f0112a798a33552b7f93a88a3623a8f29c29ebad52be028284ca8d05274f304ea8eb25392ea2c05d2bb0a34dca7a7e4595e55c147d1a50d3ce2add)))
(b 112
(b 151
(b 170
(b 196
(k 0x12e831ac515fa90a0a107594ed2110e39ce61aa308b9085b3bd0525e5a3594e8f11e4c8da11efd1dd3a1748752abc879169192e0d28f28d4e968176724b9cd0f48c6d1a50539d0715)
(k 0x1d523282bda5a9188122c6d25a9711539d1e69234248313a8da57a66760828d52c4d3305d29517a183bd4e9e81c2c89))
(b 167
(k 0x23a0ef534669e2d95e358730ec6f2ac972266f0b11703)
(k 0x4560a7391674cad3b434f302a906518d6a78aa427380eabb909470f06987c54af295e674c4c4ed2b44e2a74a5a57a426ac2d2307790976398d65195e7490703)))
(b 146
(b 163
(k 0x29d0d7fa2a8b88f28d1545c9d7dcacdf117276568c946408734855d2ec8147c4cf7)
(k 0x10335cfd0808ab1364a7612f1523ca31416482aa06470195bec2bdfe8781dd3a4cabc12b94c4e4280a2a8f3f4a37d9eee7))
(b 121
(b 167
(k 0x40c216976fa070139cef)
(k 0x7dbbcf340cfd464405d22d5de37a3a095c4e8a37bed1f43dcf21053cac81779ce4048139d0b7d92b818509330174a8c3f53a094a3e56fb3cd0f3fdce12b7ea76023cabc2d5ae4ea1ad5))
(k 0x41becf746422efb89a1612147946e7354e395a3281bf47b8ae0834e9472b4650374895ba515538099959ad4ee30594ea0ca33dddeab))))
(b 184
(b 100
(b 113
(k 0x484ff011e56a7a42918084ae7290c04876c84e62a6b485bafb4144a5baf313d8093939c9d3ce1e9090efd)
(b 111
(k 0x3d9de6e9faa30464ee35a9d3d80b8d21)
(k 0xd6ef9ca2a06b41cf5fa47a447d87dc55633bd211ce1e8eb7443daa90829e1e8092e8e92a96a42ef3cc06b53a7b391ca4e0d66a91d2149d024991e6ebec2569d80ba546bb)))
(b 88
(k 0x7daa4a140cb10275f674a8d7613ad9245623494f2b1249507dc046b5187daed152554e6e96ac9)
(b 94
(k 0x10e858d252becf3080a369d7da1682a067999228dde34aec405391be7a8c853b9c9d95bf43f4bb21ca57d9e6dd)
(k 0x3ec04871248f0b2074cac82ab15ed940e020bb95992fb43a741e6af29cfd2acb18d99214efb809de0a77ea1a3923cdd40c692c4ef2ae56910a72ad0b2edde51a06799ba95))))
(b 100
(b 196
(b 113
(k 0xab3fc244a787a2e6ba1a90bf4d9455050244d6a73a5ce274bb0fd3a8754e91e8ba4690a44ab3a4878083a8bb0f42c874849d48d05455bafb)
(k 0xd521628a4ea9e1e6c9aa96a428da0a7f8648ea8112780a748f39cdd10f48a3a5d7d8acc04ff74a8c28a7b29dd28a9ba829fe10153b8d2d455de909faab))
(k 0x11d8b9566cc046f9fee738d0d1768ba1655bbce9079c3dba216ef2bce73fcfd10b51a026f9d2739fe77bdd761170f29ce33fd0d3bd571f))
(b 94
(k 0x1e57674b7c2ee2e6ec2ca546c69244515ee6ea3a16af780a1a53c0c1175195ebb809ba81a2a619c6828732746e8ea142a32d53a619650b1a4a5225f72b)
(k 0x4ec79a565094e5ac3c7bc0cff3a48910f959d2449fe99a76b1))))))⟩⟩,
⟨⟨(b 132
(b 131
(b 154
(k 0x8da548d14c771aca326c753c47920489)
(b 119
(k 0x244693b4771ec792749f26c424ba952247a84f3d6128ca4e789d24a9be8d)
(b 98
(k 0x34ddefb3750347c93bb42574f47d324091a829a713)
(k 0x2a50540d1b264f53fcfd0265df35968b3929ad151741a67917532368d244a3e8393a40c3c2a4dd4c91a0f6411746d265a68d8992a48d839eb1d))))
(b 158
k0
(b 143
(k 0x1bb1d09aae4997e966779ad31435092928388991b076ea4a41c235ba92caced2ddfb27059c74ea469ea02ec24eb0734ced9aa622dcfd9292b03077c4cb76ea122565d7a92a10f89b752b3d5fb15)
(k 0xf524e514775251d818d6dd083adcad81c25193f4ef20e0ef0928dea20aef1dc22dea77a8d1b26dbb15))))
(b 160
(b 185
(b 131
(k 0x1351670cac5e912b72644493245be4092233d889c6c99132f527ca524e1188e7c96e6921834c6c993d4de6293695)
(k 0x25a9fc26c2779a26e9fa9b04dc25d6b716184a32689ba7721268a32459fa8693615b111ddba77a8c519ea099a0be4792de128e9ba778555eab749ccb475fad5))
(b 179
(b 131
(k 0x4f636da234145326c12b135b8a9a54e18fa6a8ba5a7a8a52a4892f4993d657451124a9415fc533da5a838ae254992f4a52de264d824a5453265eb55)
(k 0x11bd45333d270ad5ea069b0a5a8b2b40d2d7aa3a4d8132f97aaf49b04ad05ea4dc0d27aab54e9))
(b 143
(k 0x12740c9534cdf31cf90ef89cb4435fa3f5278ea229897a226fd5b9eb45081c4513519ea8689b598f963881c4cf1514c74b5fb55)
(k 0x3f4ef464223455a4eb546066f9d28c9dea31034b5fa759ba829de8cadc5d622a2a0a22c895b888d2d3537d2a709f244d03254e541c9b37e5ac7))))
(b 174
(b 131
(b 196
(k 0x112e144cc534cbd1a499027bbe128ca8283c143ee326a8d53e65a87c94107b092ae396a6a92a0a8788eb8d0f77850636e141c7794af52661345)
(k 0xa53bcf522446e327787d266270f25469a0a778f592a6a83be4a59de92a0e7a8f58da3278c7496a1e8493d43d198da4ae1))
(b 143
(k 0x21e8ebf4e347d09092c9e56ef4c515084a4f2b7e9a28ac1c25727455036981f5224a912d32661e5ec341834b269122f54b14b839a7157c92a28b1b4cd513bd4940caaa070949656f5)
(b 155
(k 0x10d0a5cae0e23707aaa3e8aa1afd1dc81a961f54d28a35a7eaa182f91474b08b268ee4ac6e2af53bd05)
(k 0x75c64972cc40c9aa31dea89a2b70fb434a33d6327ec548c9ea989a68fa1a778ef3d505345751d25ed165687a3aaa9c309))))
(b 181
(b 143
(b 182
(k 0xb33f63a95a767d40ccb3bcbd45428b2b778d3306932720f0909a95d4526a364d64eaa949818d25e860bf62b13)
(k 0x95bc495093cd6567892a8fa125eb7d03454f90ef8e92b1dcf94c4690ef35c766a12b13a2884bd4958ad0438e5678a060f13eb4e3a1133ea06d3848d355))
(k 0x81b74ef0ee689ba7e9df151758e8a61dceb4ae2aa2a1eaac241acd28a8ee24a5f2546916c771826b9597137c6b5555a0bed322c9f3bd751de3ae3))
(b 83
(k 0xfb1383b1c44dc67da1e2de0e98936cf40ce5083cd662719d670a3af5083d1515469c20a53e9350f25515274bd8985bc54e1475eadd)
(b 76
(b 131
(k 0x8ec0d1add1665485a5b8df1349495a3a84a324dbd4c501762b094a9126e936e1)
(k 0xdd465091668c92a7e97a35912b712b8996692aaa8792e7ca3a84936d5026a449f2256e11d2a54848b3cd527cd6e3))
(k 0x51b74f5384971ac226dd4951d7ea624b966d51ea679c30906b83a2e819ca7a841cf25b93f4b7eb8c2448d89a3e14b133148d8392b4b5ea12309445c2c7))))))),
(b 154
(b 117
(b 188
(k 0x8d30aa4972144d92e95304415291daf298849477054d6121f5094d4dea513745cfa06943d65365792e89)
(k 0x11f052e132747cd2f9294c94bd3b48c3ec1c23d5a3694a3e91a5492b1743ca68a3c651f49531424d229b1757d4751559464a5a9b294ed4a262ad1094dc153b25d1303))
(b 165
(k 0x12d3f5333e452d1a52976929930743c2a60e598949d4972cc8b5295f1b)
(b 171
(k 0x35a5caf534528b67c912998a6c0d2e609929b11744a3e34893a2529495054cd1f7c94a83a1e2ccad225251a48fa4a98a96068b)
(k 0xef4d354533d8d69e86acdd4d40d3612f4d424b141d1546c8d8774246b81a2aa545ca40eaa528d6e0b7338962dcb5892cd3d1090fa6ce6077654bd0346cb12068da2e4da951705))))
(b 119
(b 117
(k 0x12a138f67da364e99c41512859f68d896a349d494692b4fb9da1c217315265a8ca528d90746e9a182f946e4a97037a6c691384f6075915e92ca5354650e565455d53d4952f09)
(b 141
(k 0x2129d47cd3304fb46c912544e90b469228d9da44a8c69117768609f54f4ee163492d3b6067da9484a9a1470b42672ad)
(k 0x1094dc952d5d4294f74d04c692c4a5267424f7054d4262ed494c51971f819f28ca1e2ed1b3b55b0ee8da529295e8d3160ef3)))
(b 124
(b 168
(k 0x2bc23536428d23f50956a2cd1244b1274a31364490a478ee4e946489629708d2748298a1211a9b4ecfb424d2b5)
(k 0x3c962599468b3446b0ac9ee16b50af7e96a16b091b50d224bd8ba4682894a5cd142531093a5caa68d4d0508b9496a82a6e869a31785ab426ca325d163d95a579a246c7b2b4d91a4975a9e70f))
(b 134
(k 0x272b3205370a551d0f45a0a4b9e7072064392e1a49728ca92ed2aed0ed43509398f65288cbb52f3ed0f45d3b48c155da9bc2d152951626eed45d033cd2ead)
(b 114
(k 0x262ad0791a61291a1e212ed41c973ccb51a4c57cd2c25df27d91a8aa3e838f287ceca510745a0a4a4b5345053151f8483451f533648915a97041a992a8b24caf1f6630b)
(k 0x5b2b5fa9b2bc137392553559903578f956a2c569f25cb444c91e5792a4dd5a2b4697cad49294a0e6d13b55251834be4955a89ba2c4b434c553c771ec85b44734955a97))))))⟩,
⟨(b 119
(b 184
(b 132
(k 0x46acce3275151224e90a4a96a51c0d0f)
(b 188
(k 0x2f8a2b314c4553a429227d99e6aa1e491464da6a92a2a4e9e4166915392e8792a4297a69)
(k 0x5a90a4893a38c9d4a44f25e5a40d725903bcd539d15c68aa7e909da0ea9535606879e4fb20a819f68a8b15e89d9d61e122b31452cac5152e69669)))
(b 193
(k 0xef12936c97819f63ee56b13251b2763d4911f49b14c5f8d9f6324591e6569d06aa5e067ba5a7d92a87992b3)
(b 166
(k 0xef152c51d08b5192e5988b8eab30307d83a068a8e6519034552ed53bce1)
(b 130
(k 0x11b45c1ced3e50f20e58a4e8f94d5868a828a30a317eaa8b13e63032068791b3b41fa9d96a0a87cae4e22b4b46cf941662d5)
(b 94
(k 0x8cbdc23727729fa29b274753104fb0d16068ac7cfb049e36b3096c76aa8b81a2e7c872a74893bdf72b0a5ab75581893b55037283264e3eb54fb959030d5599e4190914e8e4e52263707)
(k 0x236952c426e0a8abb43c9224ab3c8d9da7c8589744547ccf81a1e7d9a49d))))))
(b 154
(b 167
(k 0x4ec9dc5d214752f3f5191a51549d3343c28cb382a32e514a549671b)
(k 0xb34b4a345416196d14cf839ea64852b4d2d57d2954d270b13c907528d2a9d2c52b2626296a944c1dd6692c146b22cbf45636e3))
(b 134
(k 0x1a4bf4a9ca8d2c41671b8e9326dc1c54962ed22a296694aac64c84caa42a46b4c9a61e6d96313)
(b 114
(b 167
(k 0x1a6ab0319f0f3ed074ec8fa4e9da0ef9)
(k 0x8b4352d21a9521efb28a7d9b676a2a3ca3cf928a4aa1a0768aa1a733c9f27da8c29703394958e91d7c9f6b0a1ae30d24552d2cb271f4fd0d30f3c87a9db310d31343d2a2074149d134b5f2d5))
(b 167
k0
(b 109
(b 184
(k 0x9b1acfb2544f474f90a31acbfa2839d152d4a9f2e307387846298fa2fcd60fa7914c472948fa2b541aa6987a366494a8e94d134a33550f3c8275fa27afca51cd2b15)
(k 0xa1c3daa6941cd32364a8a2c0cfb3e498a1ab2a8ad595a2a8d3b417e9b9687adec8b8a8be17e8d1dd2d3bd1522c8aa8a8dbd5c71d))
(k 0x528f2a343cfb14a3ca8a8a89ed53e4db))))))),
(b 124
(b 112
(k 0x25c8127412f2da9a3d0f36442d2e508be4d97a4ec5c4da16478d26ca1f09)
(b 105
(k 0x6b9cadc5f16a9ca3c81274871398b9e69708bc2e3e34a0e23e6e8682797e0309)
(k 0x4b98c9b2144d91e4b845d0f23127a785af94ead49322c912f4202814b8f64892635ac4f309b848f24592e3590742c3b4fa3293a4bc5c8d5b884c2c6b3cc97809f6a5)))
(b 119
(b 160
(k 0x254a504a9ee9e8f3c485ba51b03ac0d4a5195a82a32f315a1a4892b52aa79e21d49709798ce5194a48749d4b1711781a0e88894c1d1945511254899d917415e29d)
(b 178
(k 0xfb3e4b929427e36a591e8b93aad828a74a59da1675109818f215473274d9104799da2e4e55b5295523d1728e168d)
(k 0x13952c0c0e6970b21629f0b1e4694463e9b825e128b9ccf33a49d8cab51b3c4a7a368183ac2c8d8b9e242e1214d80c0d3ad3)))
(b 164
(k 0x4bd3d011f25894687942102b1534774b89759d2750d3753e02c51bc8493a5094a8da1612ef32750980b4c3a6168da060a927672792d46f2862eed)
(b 114
(k 0x54e1674ab50f52c694dd3350d1b046509d0c6e1e2848923c7d27c9385b148d91a42c25e6284c6ca5629030713985a0e42c891a49da16ad4dc9d93a36ed)
(b 160
k0
(b 174
(k 0x465f2a1404465097cad4a91023a5098cab43156a4ca0241d522174f1097ca1719569a697)
(k 0x1392d49928c86a0e4caa4812842cf197ca3e81902ad0a15c9528084e6970747c52c04a18195a23339859194dcb928ca9232d30795491251c1df28d)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x640040180000000000000000000000000000000, 0x40000000000000000000000000021200001a0040000000000000000000000000000000) ∧
ClosedState 279 (0x40240180000000000000000000000000000000, 0x4000000000000000000000000082aa22021a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x80040240180000000000000000000000000000000, 0x4000000000000000000000000802a222021a0040000000000000000000000000000000) ∧
ClosedState 279 (0x400240040180800000000000000000000000000000, 0x40000000000000000000000000021204001a0040000000000000000000000000000000))) ∧
((ClosedState 279 (0x20000200040040180000000000000000000000000000000, 0x40000000000000000000000002020222021a0042020202000202000000000000000000) ∧
ClosedState 279 (0x42040180000000000000000000000000000000, 0x400000000000000000000000080aa2a2001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x240040180000000000000000000000000000000, 0x40000000000000000000000000421284001a4050840000000000000000000000000000) ∧
ClosedState 279 (0x200040040182000000000000000000000000000000, 0x400000000000000000000000000202a2021a0040000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x8000042040180000000000000000000000000000000, 0x4000000000000000000000000802a2a2001a0040000000000000000000000000000000) ∧
ClosedState 279 (0x200040040980000200000000000000000000000000, 0x40000000000000000000000000020222021a0042020002000000000000000000000000)) ∧
(ClosedState 279 (0x2000000c0040180002000000000000000000000000000, 0x4000000000000000000000000002222a023a0040000000000000000000000000000000) ∧
ClosedState 279 (0x200200040040180000000000000000000000000000000, 0x40000000000000000000000000020222021a0042020202000202000000000000000000))) ∧
((ClosedState 279 (0x208040040182000000000000000000000000000000, 0x40000000000000000000000000020222021a0040000000000000000000000000000000) ∧
ClosedState 279 (0x20000002040040180002000000000000000000000000000, 0x4000000000000000000000000802020a001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000c0040180020000000000000000000000000000, 0x40000000000000000000000000020222021a0042000000000000000000000000000000) ∧
ClosedState 279 (0x2440040180000000000000000000000000000000, 0x40000000000000000000000008020282001a4050002000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 176
(b 159
(b 109
(b 125
(k 0x2328ed2ca93e96240a5c7ea322b8f6409ea23217c55053f529474cd34a545260a9ea468ca3437a927aa528e9493d63289)
(k 0x1050e4893344ad39489fa44abd011058d92a509724154a5751256add190674a86922c894f55123444dbabb9569aa7a953b8a099cfd4181ecaadd46c07ba5a824d3c9cd4715))
(b 151
(b 113
(k 0x851ad47153f51108556a5646c754891214675224873f50f2b54b2d)
(b 107
(k 0xf25d96c2ee3a7e94a88a32969ac89056c76721676119ccd9693d52e2a8b14b8ca7aacadaa098e089a6a7b4b46d438aa2212b4669679039c66de32a94894f65a7b)
(k 0x4bab4b92a4ab46c2b4a94ba0c22d668a906c72ec27b052b5168a8d6b7)))
(b 186
(k 0x3b52d1465b90e5598e56cf5190ad2ce5aa18ad8ca36075528f6a32b4a94548d1a67a730a356a9257a028ca2481089a8d2a55919449da5989204a8e6973d2248d2cc89c64a4a265752902c3)
(k 0xf6a32965852b4d5394f43d6971544495966aaa7aa4cb4f71eb193c828d5a46cf54915a55c651217f9ea273b166509572b40ccc6946ca5))))
(b 167
(b 151
(b 108
(b 189
(k 0x1292fa321da4d392cca392d56d478fa767aa36929ec8fa7a56a4a8c9669d8694f525a5a368b)
(k 0x45a9b29514fd4850508ba1a724a676a2c945ae3e92a76909474a53b8dcf447e52a29faafa7647d5951d455b54d3f53b45cb646cfd45d3b2cd2f2d))
(b 188
(k 0x23a912dcbb27aaf214b52ad250de4ba3aa9)
(b 204
(k 0x91a5c2b469a3c6489494ab)
(k 0x11d8fa8caf2b44992a55a3e9196e5c91e092a4d623b254bb2e4af2a4f34b23e8ba4657a5247d27968a347cfd4cd214952945eb68e855a54d524d2d2468ba3aa32be9689))))
(b 193
(b 188
(k 0xb725c9323cb5614a148c5596a58c64a9156d3)
(k 0xc355a5a24cad30eb66a962892a4329523e96e499722a4f258819556952c5134b12e559424998e438f694cec4990e4b8de2b9210fda1956654ed299e8a5956413d632a5))
(b 186
(k 0x34a5481244176651a69656a9428d16236a29ed3ba692928cb38ec045156a61a5a29b4722d2d9da3a156692244aab69719)
(k 0x7aa3eae9864b5114751f3d4e6409e4adada51aaa40956a48ab1464095c911947b9e873465ea89))))
(b 171
(b 108
(b 109
(k 0x10522c8d224af23c9ea2aae97247b54072ab4aa0a8791e2ad128cb0cad)
(b 151
(k 0x8fd74af4540d7399ea8c1125b5a92622a9ed2d194a516d50a5a3eb224a8f52cb647d6ea282dacd5f2d)
(k 0x958ca82adc57354932ac5aa4a61a3caf28ca6966b69da8c8194b6a32dcd59e8b32b4af96825cea3491a732258717)))
(b 196
(k 0x28c9e8af9662696a925a8a35dcccab1a41e5169e96625a9ca2a8b5197621e912148957956dd05323d06618c730d5725028d5f39b9a0a11a7d6190622b0534a4a2be1752512a7)
(b 212
(b 92
(k 0x14953c7d33485174646e8924794ead1065896a5691e6194f25)
(k 0x12561962952d422cdd4aab4852e423d0661aa423e3e5695258972a708b5195e478d2619764b86954851a2c8f20d5a08fa2a8c2c51ed512ac34954e79))
(k 0x4f61f330af5d95256a5b170af9e91f96b75250a0ce55e6a9a643d8656a9c619462e4c353a664695e968dd4f52d29c8f4655a2c48b2d4ad30c8ba6693cf50115a55c94ae9aa61a9eb689))))
(b 166
(b 151
(b 189
(k 0x256b1079599628d912a345496a2a0ca7556d468da94ad)
(b 177
(k 0x6aca5455d53f54515484af20c2de52b508acad23a4ab28c95a94a9c4ad662254b5195a11e43d647728d492bc45add4b2d)
(k 0x895395b4b1565195e56c8c355625aa5aa298e2b4a791c64aaaba0ea57a94912c48948d1b9695b11)))
(b 109
(k 0x2bb4359c4452c05154954b145456529ca8292a3a112af415494952388cac1de6a39956123775188d225254cc95618a592491224691cdab19)
(k 0x4ad1947415f94cad4b8ca5a9084ae232d40428e56b08b1295665095b1d1bd19a0a3c11323b5a9615b4b46cab2d5231963202d52d7c8952d232d4a12ac2d56e559965725)))
(b 151
(b 177
(k 0x9329d2116658a2a9095a8f052cb566af05f23c895292a53adc1e54e29c7b4563a292752ccb12165a908294cb2d48516a3)
(k 0x526973b2253d46d2b45d1f03da8cb38e8b32a4af2c52b2ec9dab4899694f1108b2047da39523489d9cca5569128d95719))
(k 0x58cecb32a4ad2841ee228ca02464bb4063a8f2268aa56a588e8ac8123d2b8cccc2a4f23989230902568ab4494121d192a47d0af67956618fa7552c5c1e4a51a51388869454cf8c95a44a02a7))))))
(b 167
(b 188
(b 151
(k 0xab214692244d4d2a1a6e92a3a57535678691d525466a64dd5b8ba943cd763da3a549569a8bb2dd1d3582dcf55e91051d25292d8b34a56e016d237951cde3a244bb2dcb52a4ab2beb305)
(b 186
(b 124
(k 0x4dc8906b5595e912841568980994f3)
(b 115
(k 0x3c8faf52a4ab0f63990e2549721d9ea510eaea6a9682d95c8d1955e91)
(k 0x294a9255112849731c18f314a555b9a4a6f28c2ac872d4b7476d2113370e546406522244963a4c1ed4a5099e558ab23d52d3)))
(b 166
(k 0x53d73075488925299e9199234a6644a3c8ca0249c940e5fe59962284752c5225cd4a296ff44b14c1)
(b 136
(k 0x1528f2c4924a91a60913332945892e0977fcf4d33298e2b91ea7983251264b95ea79828c822e7a8c9dc3aa5d4f5290159bcc1ac8f25d62619765a95e2c48792a752148d19421e7a49a254ac5)
(b 131
(k 0x1359ea450f465530ff9e927250af4d5539ea9e59a324bbcc0d6ab489664991a4496a57b1515)
(k 0x7fc954f39d3328c91048b14de88a6647a4a2947d254a94a43cc97529426928c4ba6649a4a4dc394a523414ffa7a4642bb))))))
(b 192
(b 186
(k 0x2ad0f3757b49c8d244c30dd5695e48852cca951bd56891765996a1babb569126195ec908b195566e8fa25ca324cb7065b1abca148986c1)
(k 0x12148c3cab2257b2768798acf27a67922dd3041ba892b6c63e856a0b4b4a91af5))
(b 200
(k 0x14b0a34491a4aa96569531749d3b04b9472d6095aff0ad8aea33c892a984aab67661c3c3752256875234952b62ec9)
(k 0x4952153d6328c2cd2a7f8ca54c5d4b3751149d1f12a146a51a4ab1b62e249524096222cb1294af24cb52a5bb0f))))
(b 182
(b 171
(b 196
(k 0xd251ac4971f4852aca70f35c9025d8d25399262a54af162599ce7996e5d8573748f39cf3578d262834b54af20d15539569105db58ea2ed8a6595e61a8279a628b956a5)
(k 0x13712a5d98e9e90a598fac9314e713f999aac784f5aadd3cc7994e79214b94ce9614e95214c764973414a732d41574af30cf352c4c89))
(b 143
k0
(b 165
(b 131
(b 188
(k 0xf2b30791252a3a912b12ec44cf234aa4af0909d55e508de54873ca4af59a3291)
(k 0xb14eca9324a306ed75354a4f234992146dd90a33132240ea79285224591e4b85d2248125c6f2154622ca12cd2b2b))
(k 0x484a92548f12e5294e15b135195257b7519))
(k 0x12b92bac8f45c14f2b6e9568b859cad11504c5475214951763bbd01))))
(b 143
(b 171
(b 196
(k 0xc12e47aa4241ac48f2ecc32d43751690a5a8b865494c593a9414b2e9823abd62a9ca2ea7)
(k 0xaea529d3352c45d4a6e94660c9c998539531513358952569e6962975d14b539ea499231516a5398645c9d4b13))
(b 166
(k 0x1ba7fcb4c348d1312a60922528b128d1129d494649748ca19596a63c55014cc1134b5398a98a5a92a4212348a9cb129602899ae2c4b31ec4e66e8a91e91aba44a9e2299c6cad)
(k 0x1533f4052145d19444dd)))
(k 0x3b51b1f49145d2b3acab404156893b6569999248a3e29c7d1d4ab2448b1565694a3ea56429534b89bf523))))),
(b 171
(b 164
(b 160
(b 185
(k 0x28b179ba8653a061be4ec5ce995a4e89a967917e3591e9c9464de2f1d1394796a459065d93edb0bb8b8e23a9a6a5862d4cf54ea5426ec15292a22f5525d2b40d3ab7)
(b 177
(k 0x14b4855d08b9e606c312d45ac290aba8f3a4c709f479167491b4eadc4792a4c9524e93e869769e9362751d2554f39)
(b 209
(k 0x8f16295932529ac9d30ca709b5294e5182ee4e639476552e564f91e458a723cbb28c674a4226a9b3a2e5c9ea5da0e72790834e9324d94a4593e27c831149347976db13aa098a5397e4d9469ca9695)
(b 121
(k 0x90cf4a3434c340ce923c1073d8b91f3952c5194e16f1729d3b2d)
(b 217
(k 0x74aeaaea5a62cf45f1acd50ea5b8de45a728f434908be359466386f29daa5fa4c4f56a749465b96226e7d40c5d4e9ea13ab7354c75397e0bf90c751e83)
(k 0x9caa49d474bf4342b9ea34a26a7044db77520c879e8a3a765aae9755a5214b63a93))))))
(b 166
(b 97
(k 0x22ed514b5162e89d1cc7061ac4d682929494c3a2846d2532a3e5b2b13a638d651896a3d871d)
(b 125
(k 0x1253041a73752e4a8badc6b296a2a0a6283ef028f1ac1ad6252d2e4b2b)
(b 181
(k 0x1159cb4c6f21cc1)
(b 174
(k 0x1555fcb452d0946e568ed14272a79ba5a5892b251099ba964a94715)
(k 0x105454fb0a569c4c60c5c9ca8a8a892974b184cac4dc5ba29a65da5215d96a3d29aa8bd354c71ac958b72919c4ada62da729ba3e4a05ba3da6a52c4c129e2b1b)))))
(b 142
(b 193
(k 0x935a94e3cb1c52a2a7faf29e85f9a4a724e529b0a54a49b3496a7f94e594fb49a3c1a4734254a23d3a4694e7fadc2547d8411449f18c5d9589b81adc914e8731e49b36d52c3)
(k 0x54c2411ea7829528e88f454bd34c6d3d09d9094e930c65490e4591e4b93e4998a489465db0c3168a41a5a5fa1220ca32fc8b8a9870d))
(k 0x6b29cc724d2d4544a91a35902515294990ea3424126791ad4a10e7324d62c3))))
(b 160
(b 185
(b 184
(b 109
(k 0x4fd1e7515ab4652dc7d274bf2a446d467c9365b98e11f45d2d41435aa47d374fe7279)
(k 0x1d51ead3fc0f2d9478fa40946b12a49b2649d21a5194a5895211e5fb7c6ea8286a664098ad55698e9714b4e9ba5c9823494ab7))
(b 174
(k 0x2b5d262a6f0b056afed74b3d42253ec1041ce57e15b6b36dd2a59aa8f98299)
(b 189
(k 0x11b41a749b23ca527c18eba4ad067a9bab109f19d46318fa1d88e0cb7b4e51e4d847d5b4b46c938f3373d506a72365693e4c85f94f3727d064d9eac1)
(k 0x4dd4b1b4e4f51ea46d3a429b2b708f9f9066cab4354db56a36b19067ca561f2d525435506265462391e86ab54e1376a95b5d374832ed6f27))))
(b 209
(b 119
(b 158
(k 0x6fab46927cbb04fa14755693a83)
(k 0x22ec129d2d375330dd4195a27a8346d3b2715a3283aa7cad47834ae54e27273124594eb6416333505173992adf14a568ad538d25da2e6e92a14a3cc4d27116bb0831d4f2529122fa7d3b03))
(b 124
(k 0x22e42ad29c14e733c889a3cb16d9394855ad5)
(b 114
(k 0x8f22c15a8b5192e4f92a13f3925aad2551e732068d92a6f9d26aa4c27c92a5a262283a8d3132269487e9f3a4f2859124a9ea0f2a3354df364693a55a83)
(k 0x93274a9264207393650647976ad08f569326a8297296fafd334ac4ae42085a5c848f5696a5ca1ae941bfc41a5a0ad819e50b46c8f2a4995192a2522e9f48f4ac20c8f93ab4956a98ea7))))
(b 177
(k 0x4b52113390a169ca56b130446d6e29cb7485754b4c3819831d18e4bd3f5857530e0713)
(b 121
(k 0x3fe073d14f1d46c0996fcf4977fc848e85192ee929dff2d1321071d12d4e92a45a1b273fd4e47b54c30793fd1d4a86ec754a479d20f30311fa39068dc9ce944d3ab7)
(b 217
(b 89
(k 0x56c0d2d23d373045766e6fa66968a5ab6071d29696a662172d749aaff3d4818a746daa40e722fd1723d339098f13)
(k 0x139589368e98f3d3544b47e74a068dadc0eb211ab2d8e9169c9828f090ac5466a9366098e93))
(k 0x2c50d3fcc110349d2b58cb496a0690c74c70d54b51d589827493663849d1d9ec841f6632d31d0d13345d272fe7a45cbf29e3a86b7c0ad16c2e7a8da1a7fb5449d625b895a973d7fba50765))))))
(b 166
(b 179
(b 185
(k 0x5bc6d0b3e4dd13986a36479b28e93661848a9ca52756ec1296ab81cc4ba48c6b7255872b)
(b 193
(k 0x14cff31d0d3657912b4e5168e96a1398db4d4b4d90f29162439393fd7f58d6ea392a8e95a7c91b6ca3c2c50e4a94a13ac134c3046e69d2d6ec3)
(k 0x85a572d16e958b6c6d2b47af225637255868e91b4e533474ad42c52dfe6194f2b41a1b45056a16d96099b584d5959f305)))
(b 185
(k 0x15f4dd2b8da169995a8eb043ed6e9594b6193a56a1a0ad3cb0446d4b5bc65b269c4c8c9aa4a95aff)
(k 0x29e72b29e414f2596bfcc316560a26aaadcf912a7c92d24c267075b9828ed143068a1828cc4d6e7fa3b258db64123398da661872b22e99a4b1b8ea1aa1a161458dadd0d474c357626fb)))
(k 0x5bc9449e563c90a5495a4ca130723698a267d9268686aa4b3743612dd45414ac328cff5b895ac4256cf51986ff02b6cb2b4198b098692924cb1435150a2c3d0692a068f98a7ca169bc25bae9))))
(b 151
(b 170
(b 179
(k 0x5b9d32b0b1829525aa1e538699ca74a2b2b44d07215255b9b72905321dea36e2687a0e8ca7aa4a4aab3e47c82f5f365395068aa4b0d)
(k 0x46b956e8693269c9c48ce543e8a8d90f3e61ac104b5f30d4ba22538859d3295b98243a1f13))
(b 168
(b 179
(k 0x8ea9c9d25c2dd2e23d5a5ea6a4185f25d5251a1414daa14f192a5038292e136b7929471b59403b56a5d354e50341a4b0d0f69a94e82906ab)
(k 0x564a74153949d030859badcc108f7698228d1b829393061a4b926d5))
(b 182
k0
(b 166
(b 179
(b 111
(k 0x20a8304ae52775396285a549c9464d92ead)
(b 188
(k 0x11d115474ee94a9d252d48725c9508e9ce8a9c847d2e6a81aea23a949de2ab7)
(k 0x1155b8f258cac971055296a4b9629b85b994a72c60625620a7b5ba728192ea508b4a92eb12168188aadd1d4d54595a26a73b90729)))
(b 185
(k 0x568a723ca320c79305da2688355a3646c8592e5293aed4156f3125627f0b4a4ab5690b4a56e8dc4c273415297e0eea52dc8394894a9ca325d558da471d)
(k 0xa2a2644cb74a5193560a9ca4a077a8a5ab7564a3445234651b4e63b03)))
(b 124
k0
(b 176
(b 119
(k 0x272bb4c41e53aa59123acecb128294a5f1307b2f8ea9891656a8a0eab146c852b62705)
(k 0x4748aa4e2ec9d2546917651a725d1d63a1071d435194152756a9c11f1d43519aa841a8d0da288ecb52136c778284ec4c28d1d4491647a26ad2562ab1))
(k 0x23d4a5690a44a8a4eadd2d)))))))
(b 177
(b 109
k0
(b 164
(k 0x13f1d58a0cbb30c93052a7612152c3295095d4ab92a3ad32722832b25509305626196a187094e56ef513f2953a4f9765c956589022263ecbc81a950b4fc99275d22a4ab2762eed)
(b 160
(k 0x95c0d5a60a0c44d1e11f1d8198e5283ea95d2b108e9e53a47982589394c4ad2c48f44d173fe060734ea1679131818fa34a94b13fdd2b7)
(b 147
k0
(b 166
(k 0x1cc1e6067f84666703454ad31662b115a96b041ff3328d19398d95153ab73ec14b2b42d2a7c932608f25e82d51ed95685aa74c10f69b9868ca4aa52b56f09)
(k 0x1273ecc12c4a32ecb52048f45d252a4ad))))))
(b 181
(k 0x109056a530995a16409268aa0cc314a09d24eab291ec62a264ea3ac31139ac556237d033a51515a6aa2a6fa9e8b97e143214b51574a0dfeed30412d56a6456bfcc3749aa27582468e984be4fb)
(k 0x12b4f5250aba2829ad4ab18c7322c9d2dca592bc4c547d1933ce9)))))⟩,
⟨(b 164
(b 125
(b 158
(k 0x11b177e9ff2b13b133150b4150f)
(b 95
(b 189
(k 0xaea2693204176c2c514b9293a349ea2e9772b0be58976ed0825a9054954a509ea8b922c1)
(k 0x1fb1342cbb0a143e4291c442c50650a8a5d9ca4d8b6319272d2564f94552a2e91a5a519765ac14275620d6c15292e5d860c8d0f204d32754325))
(b 194
(k 0x34c653ec12b1cd2d1b1720a899da2e853e0a86cad1746a744e886a554a7c95658a1ec5)
(b 212
(k 0x194c13d475254d343c1946b1d4f5958de60c5c3794ac50f982a263a86a60a1e9d)
(k 0x95a045491b1d08d39902629ea5593f250529e511959f24b9f68588ea2f41052c3ca94b9025d96a4f95725314d75d)))))
(b 143
(b 160
(k 0x127484ff44ca0c344768250c2c2765a7f94285a1b17)
(b 97
(k 0xb50595a8a5c5c5aa75413e51b2b21aa28b192c4c2c51e274b552e4a86bd423e4a4eb044a94285a267ca1ea7)
(b 181
(k 0x14c6b514a304ecad1abb182971bc146c5589524c97660a0c4ad7692982639274e506a7)
(k 0x8ec050b5150f4f44de3a60a8a4184051ab525cc12c489a1ea734ca4928a5c149995a864b5ea58858d848162823d632526582ff))))
(b 131
(b 209
(k 0xfd959fe86a16790b6499464ec3c27ac5418e64787949c7485a468e87fa0e9621b133893aa1)
(b 193
(k 0x811bca71522f9f6388d69314e7c8e2ab)
(k 0x80c86ca830ff41a843794e13b2b5d4f92ad39418859038d275430d0a328506348e63b8bad051749c7486a02499567f9da7c8ae902a72ac9326c8f28d17958574ee49cde3b05)))
(b 107
(b 209
(k 0x4153a256ff42d0547d3c205065594225689a3d2620b2b42d0d76d040f24ccdc938e82363aff43656bf21a4a942369329ca8e7ea0a7aa26558814fe1ec5)
(b 197
(k 0x23cb6730997f8ba408d687a3a1527976956830994191aa108d8b94e47a3a9490255917769d2bb0a17497e4792a878ff45d378e9f2226bd23d4e93)
(k 0x1fea13e50f02754283749763597a4997f0d1068b98a39a7a50a8222eed4acd349c741076590862bfe3a5384a4fdaaa0c535d4a7474a0a861a5591d44cf50a7a0cac45cf2ed2ae0b39)))
(b 101
(b 197
(k 0xa9304a12ac0cc8d549263e56a5596c264815a8691f5525e8ff50a0c92942609da9709bc3e5289a4a9c9f2478a54a44f4760a4b8e6a7)
(k 0x21e8e8e74528425d5621ec14ddff251177697a469565a9820f6772ac950432f9072923d4f0526e9e942285291429ebb445e529ea4eaa5583054a9320c332ad3d156a1a290f4dcab2864b21))
(b 95
(b 197
(k 0xbb1a45325d55495451cc8328453cd34c9022551d538ba589420baa728582ff105a4a2680889d7545554bb8e942ed1114a8bf80a2e7ca1e899424aced4a5134dd452ee3a93)
(k 0x20caeacab0a6e93314a12ec418ea4e976ed1a649c9495a2658a228594a87942929f612b41bfca542c7ec4d2745))
(b 105
(k 0x296ff13b0d2f4ab)
(b 209
(k 0x2047e5faa4b92acc51764993a5599d3d)
(k 0x1035d2f46b45ce91755a84ebb63a5598abb07fa650d2556a499722568ea64d317eed4f5524350155d943a5fe4e9264a93e0ed2eafcc5274673a5623b4349dabf24c9d3a55355)))))))))
(b 124
(b 143
(b 109
(k 0x4045ea4e5d5144961e89892c3e027c95a5323a92a02969268f)
(b 112
(k 0x13a9b25c4352e4ea6642a0c20dda87a4a24f0545d454cdb28f)
(b 108
(k 0x92a7c5320a87a3c9710d879133ec23cd30f3d586733b41ac563291e8093a93)
(k 0x11b1d43d053e4318e69f24c9724a47a4e9911d2e8fa8091e49a744181ae4a812753e618339ac714b832c94db43c9d405266e89d48cfb495011272d20a92a8a418ae80c3d1eb1))))
(b 170
(b 125
(k 0x4693a7324cb1294ab04bcace6479564f88f43d2b529ac0cb25b793a1172ba349d23a4188e819c840c8c9d224914794aa1)
(k 0x16455a024f9acf92f47fa8a86a8455a4294a3a0d7254d6720a52ec3e8a1cc9d2f5429b097299422851d4a4a59082e91ab54a4939694e24cb10a54990aa129e8a8f))
(b 125
(k 0x8f4490aa1087c4d02ab12650a1e4b887bfd1eb1)
(k 0x39ab4a1145508e24c92e4f9625a92611a7eab423d135fa66ff1138ec5d0d1235fc05072129c2b4d6808fa5e84f2b4b51e440a851d25c6b4d8ef2d))))
(b 174
(b 158
(b 196
(b 94
(k 0x993ec0ca8cc730c4dd4b90821532ad2a65a9a94283)
(k 0x692c425ab141a04a72845d33c89146588f205d86a6ea5aab211653c8da429121c9b2514bb2d4d506ad1424da8a2de9ba97214d421a5d5694e509532d4198e99))
(k 0x1334b42c52dda12341ad532db43ccf13952c8d365359d891a0cbd4c881264ed85a841da9990a0a174ed2265a12e2cb214e506ed23523a58ed54d4359e16ad))
(b 170
(k 0x3e6466da729911a17f234c95658b3c495239da6620cab2852529e168bb4c5d9565e84cafd17555014b4bb1a5065489923cd531c815396214e9923c5f91ed324a41a2f2331d1b2b)
(b 143
(k 0x1432d23c4de5640a5a5e9eb3343c99082a365689a1e7ac94106a15c9628792e44b142657a8381a66f6b315073b64e85a663161ea7)
(k 0xc542d134ac4cd2383a3e0d24cd2c0e51a2f5332d2050f89882a8d2543c8104695a8328d7e4ca6692c841468d35a4e5e9320469e547174b98e132bd53cb656d9))))
(b 184
(b 109
(b 143
(k 0x476027db650d2b54b4cd2551450842e6f35285454950d4c94a2f4f221a7f25ca5364a12355b27079a2a1a499429294b0f)
(k 0x4aca50479e546a8850a64796392b49c3e532bd1f5012845a8f2c796b6414a56ce60a50a1ee906924d193658e87a8afb))
(b 99
(b 143
(k 0x204dd23c7311e96a2e869262a4e662d5423dfa90a5296d147d9428795b25)
(b 170
(k 0x15510d264a141c849b5752515d8ea468793ac3069918d650a165e93a519334510a49986409426c858952c326c8f3491d5287497a8323d332d)
(k 0x83a025094661a1b2120e4c9768098634cb41074590ba525)))
(k 0x69050b1cf29091e7eb653b2950b0ad8598e96ba42353a918ea1268d274a19d861caca1348920b6c352a16fb0831cd3e5a94a0f2d947986216c31a54211f0f1a52d2850b40526d5)))
(b 189
(b 114
(k 0x47c375cab1883234ad3164f074cc4ddda91a0a90c2c053b1e0b2b96a1a9db6420ed582a6691a7685c3c42e46a7a762ba6b49d2d5cd2311261a526ca3cc72f656fb)
(k 0x10d05dac6a34fe4e20a6731e5ad942c93a7221b2b42d8e94bec21e7b3b9f643e524794243cfb15a7da1e96c1db209d5d9420bf418592d809fa86c9ddad5))
(b 109
(k 0x91a1a4dc3c8f28ced14182905514c720e0e869fad908d4995634bec4d6026ca1e949f67ea163950ba2a4a1fa80cad0b86935464fd40480c35dad5)
(k 0x10b414d940423d5b0f41c1054ecacad46a46348394f3071a50176b5423656fb))))))),
(b 184
(b 170
(b 197
(k 0xb10e50b124c93042ccea578b36492660a4492992073959bb9957d333a92a6991ea52a66e94a6989385843b4d9217753d53cc9448d2465660a742be16478d214a752748d1b53395982ad)
(b 207
(k 0x9d23d15033bf6722962a47a9c34c73529825096295b4453cea69a56245921c6599cc8f5298290a2a049cc94b1b4acc13253b1d0394e91a958736495a07381a346923d4a608539d4af30522f3)
(k 0x37a949129c931b423de66194e569229d2aa9294e2728a9454a9097222339484af4746ec55034ea66d302b4d725376721baa78aa4323)))
(b 176
(b 102
(b 125
(k 0x14e7d1644aca22ca52445a6719d48d)
(k 0x8e992a34945f4a5212941d682954aca589cc44eb45682829a73f2562731145419d4a3c8931da0a4269c6c504ed39a72949260f3339cdba6995f475334ae432d))
(b 98
(k 0xa51cc538f279a5a909867512453a56ad0f2d314e1c892568a12b4b529cd2619a74b)
(b 94
(k 0x14f414b5330f352966479866994e999f42566ed7d4a909a611da0de4f34b52128d9265)
(b 82
(k 0x9fa3cb9024c6c329e5264b946b130ca70dd51962619921798dc7529415252c453b0d662bca717cd54b4a330c351f6569106b17c5330c3a2494e2569112453916b317ca30fc533286522c9721cfaa5)
(k 0x116a529c45484250e4d30d2649227d30c552c4ad)))))
(b 155
(b 171
(k 0x2be36933044e6e659a56a73244958622a7353b4c12539a95164994e0c1228eaa724cb14883ea9cc907d3abcd3b4b)
(k 0x52ca72948b133afaaa9195ab1c74b52c4c322a968488e4ada598ef301cd272d99a4a53a9e7789ca75334b5174963b0b))
(b 146
(k 0x52d63554b130cff13b114740514e8d74f88c850519261a36b4a826095a30cad274951a4a12c69715122469ba569622565924d053750b4553b2d)
(k 0x1110757e89b4b1948d4e457de694a727d4b4126f3a59fa5aa732141434e666295a9184bcb5ba7994e1b4a51f4b112d6e9e653a569715)))))
(b 189
(b 176
(b 151
(b 114
(k 0x15b3dc2867545a5e9ccb54128283)
(b 94
(k 0x4e746a320c358ea59aee52d448f0598ce8b20c93b0cb427692adaab1b)
(b 84
(k 0x4b56f4cd1f4bd1b0ada77333f1518fa5ec3a36217059fe2d4717a27e8952966649a60d45d5683aa8c830ce5f4e53b77)
(k 0x13f449069d2f4971f4192b3bb92a4484b4a2c94fc25249a1a9295ab71b4e95b28d2b4fc0ba8ba1a571b52994ad))))
(b 102
(b 84
(k 0x28f5b6157355d33234ad1451b4fc50686a3a66ed1391f47517e86d3282a8a5a9f9d72b)
(k 0x1558d97c5942c8910b2ccfc7d0fb2e9123ea5b2b2366980ba51bbd0d3f6494a192969469fddc9148e566509324912b1085974c9b0a3646da60ca5d0c475164a313c67246568d))
(b 109
(k 0x2d280a8c406bab30b339a0275d2469ce41e566919419587369b8c3252246912289a62aa6f3b4b334cf329)
(b 165
(k 0xb0a2295cb4e30b3508912c47349d0521)
(k 0xec930e3509632b584d30a53de867190b4ad21aa8b35043ed4233a8252b8d39929ccaa91285a561c72b2b5292c4930c37bace4a272a1234af1d4ad2cc7d966958ea56ac6828f)))))
(b 160
k0
(b 188
(b 170
(k 0x18b56c691455522f731578bab699b4c8baef2b13a92abe91a6679b041a6a624972648459d4711a48723c95528348727532522252579223a97a9c8e4c75ccc112d638be3290e9c9453b4f)
(b 167
(k 0x1cd0104eb4cc18b98a99cc434d8a45b0a60a67550d669c944e832a750e2598a5e4e634847c04c50e49d3052263d3c27529255164992e51966dd)
(k 0x95d75110bc9453a4891a349fe18f9bd754180a534f3053342c99a9e4391e638af1f5350579cc9153d248f21cc77f857a1d4180b8cdd)))
(b 180
(b 167
(k 0x1f6d3133aaa744923cc52cd29028667552b48f39a521de7321d29176a34e98b4f30455d1e9c96651a2a127292cd392ee5add)
(k 0x376429ca74a7495333049191e5694e5292a949468ba5a4fd33305390519f98f4f21d3ae30aad8e2e2aae355d619989d5a4a323423ede63d569efb))
(b 196
(k 0xaa98651d3d2d292949470529d0103ccfd1e9994e6ec54ff053d748723e7e51822eeb3345cc53ccc77fb8c8b856b24911a51e999e64e894c5d2138d5e182915e89d45d8e29282a52b4d3e2afb)
(k 0x328222656cd3d411cd2529cdd649fe7d853a448b2bca321cad1f48d0877da74973758323))))))
(b 174
(b 165
(k 0x2972d0fa5e9311f6971b45414bafcc6368bb8cad24a71c0cc7)
(b 109
(k 0x506725562275a031b40d0549448a9685a9ea195a69a067694715)
(b 197
(k 0x1c77135ca59a6b99da46983491ee71a43610f78da43553bc2ccba11ad940e566995a859832507bd55254c54f58e3638e567695b170a79a5ee859da9595a8f091254d58d9c68595ac5)
(k 0xa5929942951b349128f0f72aa759c6779fa98a8a5262a73998c18b848acd8a29f1b4ac8742cd33064ac310ba79a68b9da60a5692a06d1))))
(b 159
(b 109
(k 0x7dc8c4dd25809c69ac6d55414a7a8613ad957e5676a67154444ad4988a364ad6d4062b03)
(b 125
(k 0x305ef174550312b88a367da2e7192b2353381a74c5)
(b 197
(k 0x3669e7d91b2314f3662a8ba6671a232b3b41ee57d246ec95fa95a9e6ba231b2566e962a0a6703)
(k 0x20b233dc1664ec9549375fb1b2bb0304b4e95a398d29284ae365691a9d4ccc5129818d2ddb698315))))
(b 176
k0
(b 199
(b 188
(b 167
(k 0x10b37517305234bc11b5b53d43306164884bacc375763792660a75fb6306ecb616619829aa5e374bb1cc932bdfb55025d3a8baea4b01)
(b 175
(k 0xa715d5396a8a9a3493ccd7)
(b 171
(k 0x23cb3069a2a7260a9cd130c2c6a7a0a721baaf2c4c14ae5afb0c399a5a47849ac533798de0c1a59a657d154ee3)
(k 0x1719baba5a98e6884bb765b0b504f30bb3469eae84569e9d3146f2cd86a081cd235f79848acd153ed3953c4521))))
(b 180
(b 167
(k 0x12999d74a791b87116a7822d2aad275ba6996649d8c4cedafb304255a6439663e96260b0c49aaa6081e55a4e92a49dfd434e5bb2d)
(k 0x1ba9996ad94048b344c329c4693a12ea524ca12b430696a7275ab1513f9682767e8b2d62aaaa020fafd4a54ee3125aa8af2d4c3454c7829170a25698246b765afb))
(b 196
(k 0xf291a42d94cd1f3cd17404e33f49c86ecb4a730d338298e79bec94abe252d15260ab4a5a638a49bb057d92e719e715)
(k 0xf347d2d4cc1eec92bcb329cad8294f80a2213afb364d52b497444a738d8323))))
(b 109
(k 0x2927d364670bb01284f309ba449d42dfae3048916fd42d332e8cea0a466cc5505044c8d0b2e8d25694a247294cd22fb)
(k 0x3ccad25c892847987da36a5399ee8d12346859bf51140636379ee9122a3e9867192268915245f6345ee9d))))))))⟩⟩,
⟨⟨(b 49
(b 101
(b 108
(b 147
(k 0x21aeb569e2619fe8997a8d9e43a8f62335d34a5c0d2ed459de2b8f61c4751753eb71daa493286a36134758998a6f)
(b 187
(k 0x37b1cc108b7a99e6e93e77adccb3843ba1e6e99e7096eeb19e3a89a7f9da8698697)
(b 182
(k 0xc744431e0e70a1b29484fd2263b92e63a4add0eb8698242986ef)
(k 0xad077758ae7f9e260a3a639960ef2b93c8b4956e15aed1a47530d2f2d384639ea9292ea4895bd4c7344d347d49849fa30dde2531332dbb4b057b091ec0ab2a4aa288a121eab725d8e4f9df55))))
(b 112
(b 99
(k 0xdd3fc6d9fe449827b934368b25ea563c9ea60bb42589a2c9dc37652769121bb47574ef3b67660a5652dea69)
(k 0xf29d374ef54d2f3f4d10772787a309a260a3a6e92f3fcc9184771970d6d895adcc11e5fa8b02654eeb32c61a98f2464774265e2dcc97e9827f))
(b 109
(k 0x773ac358ee6eafd1d31cef3f43f636758ee6e9de7f18e1a4b92fc9d3d932112b711c993f8c71fcf20daa92749907a976ea793bcee4f07746982768ea61895c4cf551ce13e50f304d297)
(b 110
(k 0x12ee134c79264cb15ccf0c23ca3a5fa4a8990a3b59644ce146d2b43d2e6927c2783bcac4f44cf2378ae1ac6f3083ccacc946cdd4288d934dd37d2e8d)
(k 0x324d63ba345d3b42371325cea278da308ba379ea0ba35a448b324ed1d4344ae3da153eb71a499)))))
(b 109
(b 131
(b 83
(k 0x2944a94a76a36839326f99c8e8f2469124f2be1dab141ec286894ac6922c4cf185538ca2c7a9ba8c9c287a0e97)
(k 0x694893c09e693d8da3ca5ca515c0d29527a4a7799c2257a0ba7d2249a1d5924c8ae368f233895974cf43561162ed5251d374d28b))
(b 151
(k 0x226d522d4938cbf3bcfb4641ad294b5aa2367ab552d7e9de8cbb50d43c22d6e2988e3591ec905862729969f63ee32a495a648d50ad44e52a49c703a5889d1e1e77)
(b 141
(k 0x25d174b989faed0fd76a3283add0d14b94a1a8785f92ef92dd0743e3277)
(k 0x3557138d494341da3fcacd36a8475da60b55168c8cefd034adc8f324c37aa1a9106b02557f5327a5e7719c9730dd6a49facf))))
(b 125
(b 103
(k 0x426068c92c48c34d53f4608f74a44bc6485294773d4fd5b8f2549e2d1)
(k 0x275ea3f491109839124e9bea5a1ed15299e8b1de3e9ea3494b43ccf464df3d54a4e9520d27aa0e46982b111aa9107358d2232db43cde27a95a297))
(b 93
(k 0xa6448d63d46b1a50f425824692a7fab4bd2e4c71dc1e4c77e8ed21a7714c6b15d4a988d51a40531ca511b6da1e774bac41f6cf899ee14a77215312b60e294ff7a87aa7427662ad3dc9f465dab7)
(k 0x917b8ee52a1a5fa7c0d2ed589ee428869eed53fd1927d2556952232b127cb73ba5c14a775883b5aaa9304bf2f46b294b12528ca1e6d9ee849bab09dd2e244973ec952b4d5214a5a32a54256e7b)))))
(b 65
(b 101
(b 181
(k 0x234a7084b3c9ea6a4a77a5c25dbea3a5ea094a24ad34acc187bac10934ad4b94694a3c97a568892944255a959a54146d2edb)
(b 193
(k 0x15a9711cc1294b51bca712e3c87bc6cfb3756e53b1cbf3bc6ea568b9ee709eaeb)
(b 217
(k 0x15a4f996db0ad6d96a6f3d4dd076a2cef6d9ba469ea9706913d3e4297a4e9da1d4e14accf1a4c53bc42469459deed6d86da2c976eadcc112ea7)
(k 0x2dd9b45b1cdb2b4a33bc15a8b5bb74075b7507b0aa49e8896e4f85ba14a53d5de12ed13d4eb2dc9f8c9ec0d276a3761374c92784e1ba6918475174f91ad7e4f87ebb5dea7))))
(b 141
(b 109
(k 0x21af943d2b2552931c8f2dd1b2568d96e63a127fa32869a4988a32e27ea5aa0b54df56a1a7c98e4c56e8cbb476a1a7c98a889ba879ea51d1313b7fa36f943e3277)
(b 85
(k 0x84ac48b1b684a944f1bc851133b5526083bb6d625e8435ab133dcc14255a97034ab52f184854589e3ba4a1dced3dd4ab7)
(k 0x12e7fc942c4a36a8ef0d056bb4f74b87bab5855b84254ab13042568d1a56260a265ea5e1a16ead46d0d3fe4a8b)))
(b 109
(b 131
(k 0x43413e1a67a3f0f3d50746ced12e4e9160d2b51dd320d2b544be446d2e4591e5191a3bb84c90529a5163a8f26491e5e88d4e9dab7)
(k 0x25675cd4ed4342ddda719fefd43ce105fcd4e33bb3cc91c62568944ccf26489c6cee7e87acac11245afc976aab519504cb7686d64887afd1944cef38c5f916fd5049592a8d9c287a5cd2dd))
(k 0x8ca2dc7350ed5b5ea70b0ab0a32fd36cef4941b6ed6a9eb0d1314f96e8491e8c9de92b3c1be1a92a1e7c916235c2252cf385554348943d251253490a769aa3bb6d2e14a46a2c92a74ed3bd6ec7))))
(b 109
(b 125
(k 0x86a3277a4427a6c2267a9fd224692a349de2b91ed5)
(b 132
(k 0x1031135b8aa47b750d1a47a9ba7ea6c2dc95339161295aa54b73d9c27a93ec7)
(b 76
(k 0x869a26ea54a943c46d2e5e94a488a5ad4bd19cdf43cef15c869bc52d628b4ab1c3751a4898e0cedd33ced1bc1758e8b3bc9f4aadc759ba2797e4b9ac2ea972797e3fa4a4f84ae1f0d4a5de9b)
(b 160
(k 0x44cdd154f51ad0d3ac12afd6a89e8896e4f97e8cb44cf1d6278fe2b8bf4653e77a6c22d627096e132b525ca50a552e123cbd4c527d2ac7)
(k 0x54b1c7d38c4743c31cf6a31711fdd69b18295a3e8d9f2789ac31d2a5191e6793668860c3d1d2dce13e89db4cf52b4cf18ea5204434fa4db049aff)))))
(b 101
(b 119
(k 0xed779d49f045b6d5a62a261e53e314dd44c9f349ee779864b23412edd3598e25307374ae77c9411905a524fbaa22929463b5de7b)
(b 99
(k 0xdd204571d4a51da3bab4c112b5697e5e9728d9e2529827b1b65286eb3ced549ea4347b5698269)
(k 0x2b431dc25194a5699692a1a7902b9730d346129295a8ea34c111a2046932c8d15ce136c77549ea5e9821413d9e45d12cf5304e14754625277234cb4947b304ef28d5aeb)))
(b 117
(k 0x5ba1a9f05752a2d251bc848aac24e35b91b709fe86a3af50978d94a35952379162951e60932cf04c93da67083ba54a51a5623d4951ec8f274ef5b87546c6f20438a4a6a952690edbaa4a992552ec7)
(b 125
(k 0x1ea45a949d434a9212aaa92778db2a4a522ca327e1a16ea525cc9464c17a9a69109654b3c36d164a88d5193a5493e13f130a52760e7ad556ed1)
(k 0x1fe78a8c9f18278a1a849fe429ec1b660a94f1379467f8ad36e128b1194f95a51889c648ca2676d547ec94f54583b6527a90a9f1daa307794a127ba3276a94f6b7))))))),
(b 175
(b 158
(b 146
(k 0x12d2e9f2ad09796a1a45ac48d15ab711a40a9e3495a4c89690283264af4dc752de571307d5795a47a0a4c85fabd422729689ea121a9710b90a2d46c1)
(k 0x4ac972dc40d2b788c55b95a21d2928c6925a4196e51a4c5155f0d60b94ff16e25a972dc2652f2b9b9165a882bc61a0ada7c4c21abf41cacf1294b72d5febb))
(b 164
(b 141
(k 0x12ec508d255394b4972649d5f98a50a0d41494969219b94aa0ade4ba4a34a728a895aa4c124c7716cb52c63653d250975a9632d7fa3c0d2a58d9fe4694f25d3ab7)
(b 121
(b 123
(k 0x3541de42b52bc9d28c970afa68b65096a28d2e4ecb42bc83a994628e161dd2e5ac3415e5b4ca32468a32a5152bda66493b1d)
(k 0x5a91e8e9065b95f251dca322cdb25c4ba7416d4a12e4b22cd316caf8e8775a93ac5))
(b 156
(k 0x9d9597e25b0b4a52b4bd1b47526f5058cb4a35fa4a5296e57b84575294e94d5151d4a4a3505269295e146972d4a5284af86b0416eb54e94286820d1b3ea4c695890252946c5)
(b 166
(k 0x2d5414945b334af16a49a7421a975a886a355e58afc4e9a649a444754196a0acaa5e86a529085aa3caf2de9e20a8f2fcaf69a4a4850514f7fcb49d0c55b95e4ec765687)
(k 0x15f2520a8ea829d25c69a4a25ac509d5bca52b0c591a5a95c35253250f03)))))
(b 134
k0
(b 166
(b 154
(k 0xbf96c6d03)
(b 174
(k 0x11508396a2abf2dc9742c85a5a8a92e52858afd292f636d5)
(k 0x47c6d151418da1afb046cfa8eafd268a93aa283dcb42fe6ea0a5a32c746995a4ad90775a8b68192b6884392f1b4a49d14f95a3692b663ab7)))
(k 0x2370715ab7495172fc48892c74bf505b25293a5a9a22725fa8cd52be1ac121a7084b56ee547525436066891d6ca2af944cff)))))
(b 177
(b 164
(b 119
(b 102
(k 0x226d121c8d1ea8ca4cbb1297a9262e9827d881cfd178c88c9ea8724c9f05f438f2c5304464e652a524889e6a9d54195b0c4ada24d90e8c85268f21465294e60614aa6cad3942ce945d76ed)
(k 0xed3048d09f6da3259870a448d44c21d4aed0b34e536c18b9cc5254a499424d9664acc148895b45b622e46a6cbb8ca3d2909fa95da4692660ba424d625091a08d8cad47f4d976c5))
(b 89
(b 203
(k 0x1294ac8ba571b285033d445e267ab244e9ea26e2ea09172c49d68bb48e9465089b28cd1286830d)
(k 0x1cab340c206ed45ea2db3d50d3344b5a25d9ca869ea95a4a6284ed75ab29122948fe458e6669763388baa5b61eb17434e9314bb3444e98a459a32b51a4a26e76c5ca08fe2d8ce6dc94e93356721))
(b 189
(b 125
(k 0x10e81549172527ca314a599025a9824f947171265190e4fb142f8e65d9468c9b61525943a74182a31dc8736cb390a328f)
(k 0x652742372b584b3043c5ccaed909b68f46529049bd4c5436429c8f61cda245976a3494495c281a1a5d8599170d1dcb523ca1326bad5))
(b 199
(k 0x2ec2cc8b2d6428f3950d34448516139669cc8b869a276a8c479929ca067f8775da520b59cc5d4186b54246427a8a528c951dd193996a6d845b6ca36885299c731fca91dc8f36d76c3)
(b 69
(k 0x21ae9545369296661cb55911345d2b56525315373909b6286721d5926e7259b5421d868b90239830dea8743ce11dc92b6d392cd1e74829657590b37a9db174a4db1dae91429cc953721)
(b 59
(k 0x3999aa31fcdb4da4b21354b52066d9760b570c65aa869a251a2a0ca68a3d0d10d508fe5aa6e4359)
(k 0x285470b3444f36c77354284f61771523d166d9a2274c1384db4d8e136c9b61a9421d2946a5670a3223daab5)))))))
(b 158
(b 119
(k 0x206729b2f90936c9fe52c4cdd304fb0dd898899e48928da25d9174a4d14fcdd32eba14ad126ca34662a44cd921cbb26d3f45d0b32e720d3773fcb526e42ed)
(k 0xd956be51f49c3665a61c4c818f2509f67cb2c6e8ad3e53172a2e899b211ead364a321c2b65a65a6cc376b046d9da8a9a29294686a62619828c856b452340e42ff))
(b 166
(b 119
(k 0x739c9c2c34a495bfd130ed44e968e896d25294e6564b49515d8ea7289a7616d90486174f4cd86fb131929b2898a5c85fe76819d2b20e3a9d314a326c932ce522165296651c74e144dbb03)
(k 0x1472145420d66d55252911d4e6426ea5a41895c752d51847c75397da528995944c4b4ce61947314a5aab11ba94a2a7f9865a86aa4a6290661ca4a381992e1))
(b 160
(b 176
(b 119
(k 0x1e4cb44c4753a5a9ca44c793fc7552ccce11365aa263ca3a7fc5c1c2775293a5a966569968981d90ea51b69b2ce9add)
(k 0x4744d96a509665195225a51ab49b2a5bacb45d3911d50e429c99a0a38ac749b08b518b64da94cd6e96ae1))
(k 0xdd8ed253f2dc691f5194e423e3e4e6268d847ac4a123a51ab5820b54653933a3c9b20c770aca3e42a36589f1dd110a147ce4870734dc64a34a44b56251b744b65290a7288a628ca756ed93fce1))
(b 168
(b 151
(k 0x51d292c42b65a93a0e1295ab851d3653181adcc10b751a5259a62589823047746d592dc932c456b644596a6096f2993b54fb)
(k 0x9ca3c47936618509a58b0315a1b247ab5075b81cd3a42cdd0f3ed828198a4dd034a52d30dc2e5))
(k 0xd995ab49346c83adcc32329889ca6d1d1dca386926968876196ec1))))))
(b 164
k0
(b 181
(b 166
k0
(b 168
(k 0x969fe975691a2b2ad455969896261982e90775765a3a46cabd3b24cd543c6925d1d5889ccece920d0f1315f9d2af4749713744d66ae96256a62d560a06dd)
(b 170
(k 0x95afcb108bb065a9cc4ccb053e167fa6d3149c8d5688d32d0b25ca58998658b6c5185aa6ca323416b454d92e41ab58257b950734d1d)
(k 0xbb2a5150ad2cc81234a94550665a6ca530c4e622aca4e94a628c81cd214da2a8330dfeed3551d2c4c141ce5))))
(b 185
(k 0xad44c6893aa292e65a62b712d45f32e10db5b8a54b9265f952459461c2ad2a6971d25649becc12c44aa3a569f62370342d355056e19b4b445c2f5)
(b 170
(k 0x24d1b26cd9)
(b 166
(k 0x12d25c236e12b4af96c0c1b32d2c626096a95671b70a8ad5)
(k 0x1aab312e097a3cb51d4e55acb294af29a136b914aad2ecaf96b840ed47a5e5a81a36579b222660972972a4b117e588d9216399632740d2f2d11b4b52e58c75aaf9))))))))⟩,
⟨(b 167
k0
(b 109
(b 189
(b 170
(b 166
(k 0x2cd324491b232954f4cc24566b98a215e7369848a52c9a7c6c2ee9e4696656c2c699c661a2a49ae659c4c2e7295068a98ad277a261df494c5298a9133645554a91932731a5c72b)
(k 0x364455b25d857a64911a405da8a8cd54caed15346032b21a122ef2b49d234e30456034143c8e9942db20c323c6b40bbcaf5d9a3130c989ab6688a330d392bd2b5d9ded3))
(b 166
(b 155
(k 0x7925a2b2b1671b27e29f374e46b44e370d4642ce3644a468c839acd195288d2940ba9cceb77a0a32459e52395c0c8c88cab4792759e2f87944cfa09d69cfd134649528ce70b)
(k 0x27f0548d1b28cb33751944d334350b30d390dd4ad1b44cee2cccd404469226495a4e913295792a8c8256af2e892912b50b224544dd82a728c93963d47073648ea4edde827951894a35194e58703))
(b 163
(k 0x12e47c2ce313945626809bed9344dd)
(b 146
k0
(b 165
(k 0x4a68a99a37133b511405272ecc34543392257a52b496647846e52dd8a913618a49ad15245aa1133c99ed3435c703)
(k 0x4ea36d137ca32bd15414297298aa8ab4a82a898688a028c895204892b41ed3a54a263aa02569e54629519274a322c734e4b325dab03))))))
(b 184
(b 112
(b 185
(b 151
(k 0x1330520c6b23cfd3ccaf0e6a358c52cf32a8d2879b281b54e927673a462494aa0a16fb)
(k 0xd52a4df76946d1254fb09552902349327d84a9a506ab04c9bc693ec494ecc93a92b4681dd56994a902d903ba2c833c9324791a1c6f34a946cf))
(b 155
(k 0x6cc35011a4e940cfd04ace52b7e9d27ab3c3ecd67e906aea968ca06409d2ab)
(k 0x991dc73234dd23d290fb40d2e458daa32540e6f537455365f687a06418819e4fb325464a9d3391013edbe879e67a834a3e06d5)))
(b 175
(b 211
(k 0x25cfb5d96667ce4599f69c9faaf048a46479cb546fa6e82a468c9fb1546d033cc1029d2092a488993a5b257a066784ecad3d294792cd0b33c4f6728aaba93cddfae3)
(b 233
(k 0xe90bb77a8aa346d033ec830d947947151dad51d24899e55b8ca295e7d9d24191e2acfb3b62a3b5aa4ace91e5c62d)
(k 0x3ec3b4b36fabcab40ce9074a057667922579db3906b779269e95e8c9471517679b544de7a95a7e8d9667792a7d9d2e3)))
(b 98
(b 185
(k 0x12b2ad0b374f340c42cc3558e648a06fb3b452e72349ba69a36b18f24c9051355f274d352e56f5095b4e926f932a58d264a3e264a514b2b24469326be6ca1efd)
(b 155
(k 0xeb0b55bbd0315585a1af508db4e3e95a7246d034e5331bd3a6f9b2fd)
(b 143
(k 0x435034641d63234a1a699f6f543c3760687a1a3e8e6f3047c9cc35266a8fa1e379b2fd)
(k 0x8140c8d3d4751de7d9eb3933c99036502559eaef272aebf5f6829e6555293f5054647a8a2349fa7dce606c3))))
(b 105
(k 0x1f6ef081aecf58884ec0e321f6813d5dec304b9669cc45157ab544e61a8591a69a066783ec6515435eae3)
(b 84
(b 203
(b 158
k0
(b 171
(b 79
(k 0x23c5f1ac7d4544c91eaf)
(k 0xd6e328d0327a769de469cec33545b5da739ba77a4a8f030e8a7d2bdc66ca368a946819ab49046a8dbe719aa1d4b337c4b204ed47840a449d4181f51ae733c4b4f43ebb58733))
(k 0x454e70343d0d3550b38ce70889226e91aaf81847c45aa435c6f5)))
(k 0x49d22b494b6abf55d36446d4b4fc27586578d72723dfa77b8c132af52dfa779eb1513f3b4ea7199e4695d38d157ac0c6aa2a06b9391f4557515355fa57c3ce9))
(b 182
(k 0x83124752e4a91a46aa4e1bafb3f4a38a848bed5e679d29904d5ba94c55f66aa321d4b92a4a5146549aa3ea65fa6b)
(k 0x3d4ea478faa51153ccfd3a8da6f99e40872718d2778699fac91a4817d98a910c338d157aa4e6f9ce779b27485dc2c697da346fa1a3d4e33e80da917eb7e4e6c8f548c8d1c68aa16757d9d299)))))))
(b 175
(b 211
(k 0x464123176f9d2a0cad370e38bb142bdbecf)
(k 0x74a8cfb3552346d031be519aaed0e39b9d21faaf0fb0e45d5da8cc5216e3959aa818a36785d8fadf354d12ad0376833e2e81a8c4ad46e9364d53eeea43))
(b 160
(k 0x1ba4a9d26f835b7d3739c959cbf43f5aa2aa7eaed5b9c8c30f24e92abb8cc0cef)
(b 170
(k 0x5dbbcdd125719de2170d495032452a1aa71c3549374ef2d31541656d3)
(k 0x206e3375154451939cc52ec069c2dc6799c89ca2ae935427f25245a6e395848932e73751f454c5354d387bf469895b8e164a98a8f899879b2ef))))))
(b 170
(b 112
(k 0x6e9ac1ba6939a3d033a4830dd779e680a7aa7c8491b546c92321e40ceca56e9ea79a9f15)
(b 142
(k 0x48b24594b48f0dd439425c96ad510e6a94a3b946479e62c854a3cb52acd7210694a90e7ea5679922c3)
(b 100
(k 0x202a33747723ce931c6a98e8709151dbaa7a565c9ea6ca2e559d26b)
(k 0xa5969a49d2029d9665ca160d951aecb52cc9d64a042c9665c946859920f56198f2d43d0121d4a752a4439428d9232cca946cd25c85937e161349d37d4a8d))))
(b 165
(b 131
(k 0x1d54650c0d0d2a4466ca86952509170f)
(k 0x56b750d1155759e5d9d20796f9ba4cab4a5286428f01e4e6758181e4df3aa1a74c8576a30598f2cf8185494acf2ee1e7a942c3096acdea295fa90a02879525685995b4b57cd32a4b515a59c3dbad5))
(b 166
(k 0x3754f56c550d2cc3c91e5691953d3a4996623b11455bad922299a528aa729091d07388a527522cb36e9151e50d30d3b03)
(b 171
(k 0x5aa2a8f5155d494c5365030ad68a1a8a916a316ac70d18b96a549325297262b54256df3c90ec3)
(b 163
(k 0x123a7c84485768b8fa8093f454c549c3591eaece501679221470b869b2df4b50f)
(k 0x9091f7537c1ed0d55976a315590a4e74956b4a362ae2aa289d30c83254a92ac56e5a4e6328ec5c1475c9ccea59a1add08388a2a80ba606ed)))))))),
(b 131
(b 119
(b 108
(b 160
(k 0x134f23e8e29b1cc7717cdf0ba38a54970de0be851c41957b1f3491b41d033fd05454ba8b)
(k 0x11b404ff042c3d03404c93aa327fc4cf73bc0fb1b4591b7d93b3ed03324f73a8e30705d4591a0e2fb236267fbd487a7642822cce752347d216364653b41dee5cc23602df53c61215074adfecf))
(b 102
(k 0x1cb033dc0a3036291a83c6cf512b81a0e3a894a2dea11e429d48d89b24f1)
(b 94
(k 0x34a7cff52cf12144653e83942f719e80a0e0d28b14c772141c9cd3e6e82e89a30a448557c6c1c60e53a02899ba7a92a4d88b414733d542c9)
(b 98
(k 0x50944490f74f9da79384751136793e4b90a7b9fe4d9c27688f9c31b3dd426911f939c21ca263a9bac9)
(k 0x10344c67a4e7b834a0283c6dfe64813d92248f2429d4693fe2678857bdd2b0ea5093e7884d1f49b2161ea092e30c6dc291)))))
(b 109
(b 174
(b 197
(k 0x728d324491f4a90cf8d9f624a442561e6f9e4475492e92e508809dd1a488a4a2c734aa0e4da944045a5192a8e9f64da0e99)
(k 0x245a70f254a13851d4044361eaf192afa96749be8d9e21e3013e495bec80c6c958cdd444e1e8c932a7a3e7a9da839c315))
(b 132
(k 0x991274c91a409230126c19cfd898e67923c5d0f6468e6408fb2bca34c9224f93647c7448b84a104687a0625afb49d0343e268d9c20d33d9331349ce18a93695)
(b 160
(k 0x80ba47913696a5422e5a02ea96eb016f9d32745450a02f13e4e1)
(b 188
(k 0x202690df809ba4b4fb83c750f04ec648d62bc413cee4885b3e88d3c82bc5b1cc0479374733a839a0275234d31312d489e2e1)
(k 0x44d0f38527454f13ec5291646a769384aa947949e1e405e223a5d2d4977d9c2770cf7da1e2564cb7d0393a2a1016f8e4fb4543cb4c6f0cf3c93234c3e262570f46425315545272eb4de30d)))))
(b 154
(k 0x244c946c325224292a4b8791a43a8ac9d4b6a090a3792e918dc3ced23427c6f428852d48b2851a5c8f12a4a127ca343c22e7aa79bb1b41c6f488a3284b51bd2a1d49126ca127d2ef7)
(b 164
(b 160
(k 0x2849f5c9320b68b26d4a7904d5297a51a3697)
(b 142
(k 0x1eefd12b86a5289a952f1257ba1b1d3242d942809ee49d4728cfb1477b9fe418ea343e4db47652649ee12b52974f95361a8c9bc2945627c815e93a97)
(k 0x22e3a4e9e4a110250a5cf90af469425188d315198e875434469324e902c52366f93b2b4bc046f)))
(b 174
(k 0x11b6fb6d4b324792546fc04990f5a89d296a367dcac57e36a59be64c742849546cd20f6a12349f3c8234ee3edcd4b34cbd43c953d54a12176a3adf43cfb28d3297)
(k 0x7da1e34a94f92745b214a306daf54a7c8f24abb4a10a13494614cf28a93e3b4fb43d321beed34d0f1d46f52c341445b1f4715282d8ea38a949a7693a428529d495234d31b))))))
(b 147
(b 119
(b 160
(k 0x40c9527d1b454af284e93c47d24282a267ea2a8fa368391f17c2f65a82a428b81a9489a368a85f44c568c2329214552d288b28b1e6069d)
(b 178
(k 0x64a443aa4ea533c3ed4a2b41753a46cb44b626fb649260b28d1e5251f5860653aa949d1e424e852f8ee3e8ea7da363703)
(k 0x4ad5afb15a13b2b2549b2bc3265692ab606dd43cdf236cf12b74a2a6489513196a2c9726caf24c2d3154b4953ac6c296363491a49bedba127034548192246c6d9f133c47e8fa4a8fd52a52e1)))
(b 125
(k 0x34c485de7f8751a47d234ff529a6972a4af1225793a5092e13aa52bc8b25c6f76bc40927f548951948d1d54ae1)
(b 113
(k 0x99768ea2e9a649a2af137d0333cdd41c46c93489da46b84fb)
(k 0x14a78a344ca1aa1a9e9593e8ea36989ba8396a78a5ca9384819d24a47ea2aed1d49916c8d788a54b515475c240c4acb252c35695448506952c6c8abc42b457484d252a2a5ea36ff3852e9b))))
(b 151
(b 167
(k 0x47ced47483ab4e512d81852d8c9753d273eccb838af628d25185d2bca5254a376849e068b92e87d0cf93b439a76b1c1d5ab71467e845cf53387a768a9f214aed8390f564af2b2a32d4a92fe36e1)
(b 119
(b 170
(k 0x10ae522644c912148d3b8cea525c9309d2f6262e8d281a4e8395e294af2751b1b)
(k 0x3bce633b249722c13a8b64c3c245073a9c246c6c853943a9263b8529224692e775188db2d3145525325fa13caf14a569dc97033cb64246a36538d24a92d4752732c952ea2e5303))
(b 134
(k 0x8b26ca31cc5b25cfb0ad879da549328d9f72111b2661eaf02663a53d2dda429260ea70a563657a1e14f39a8c8f22d9315)
(k 0x8da07210ad43c9b52c54a321e0ed94a26ac99251a620bb1b23e3b039688b324ad43c23677bc9171d3ed278aa9ce1))))
(b 119
(b 160
(k 0x4d465164b92aa523ca128c850a53a50a1a52aad24e4b9fa8c9d28982ebf4a325de29d)
(k 0xad3dcff46c4854a569fa809ee262e93fc27e76f78cb3c2331b899fef5094cb47781894c0e3656a4e2369f28cad04fa94eb3b235277b9ff07))
(b 164
(k 0x28c977ba023bb1409786c854647a5a9892b2346f284256429761a0231b274052f7bb4c2754b909fa147519bc9729d2d4a87ba5d4229602ed)
(k 0x23c43542568f2a310f5291a7d9f24eb0d011292f8ee619464b6561eead1d28d8f2a34bbfc1474b7fa369da2680a621faff4647ca56949dd114c62aa7))))))⟩⟩⟩,
⟨⟨⟨(b 164
(b 125
(b 193
(b 196
(k 0x653aac49f1a6a92bc097b49ccea3c91e9ba94304af3a8ba25da640a443a90e4094a3c9765495e9d)
(k 0xdb2351928ab31276da04f93ec59bd53723a8cb1440a325894a9bb842bc5d4891a4e9f24b89d4393670b044f9365d834a549140cdb549c2d3))
(b 130
(k 0x11a9b28caf26e0ba79196564a91a8ca94aea4e47a1e4e86b23ca34395eb1)
(b 186
(k 0x1198e9026dd34f50974a9529b843c753a57bb4296973a9032b43c28d0e57b0452f026a95d4f422ce715466c257a8a2a49527c9722c1d536a52be9ae1)
(k 0x9bbb4d327c8d29a439528194b132bc49dda29a9b24626868c195a62227270ec4f3552b27d3a57828e574d27caf05ad1483a695f132cc9747d04f5))))
(b 143
(b 117
(k 0x3ea645295247b850f3e49d09b25cd239992479267693a9523a1a67116c9952e4a7697e6b)
(b 101
(k 0x4acb6c5304a30ed39ae48f0349e4e64089e4e89ccdd4b43cb6a9)
(b 93
(k 0xd6bb27c3492640ac4832649d23ca3)
(b 181
(k 0x21c7d2c4bf27ca324aae892cad1d93a8251851c5d415749f9c9cc24e9d9ba2ea0a1e5185b504a345c9d9ca0c45d725f9192fd414e52b495626b)
(k 0x8b9264ecf409f8ba4a518ece617ec796cb127cb95749d28d06628c52c4972e4a32fcd71d)))))
(b 185
(b 107
(k 0x730974d90d68d052b4748b03ccdd414f5da86a1e52d379598317)
(b 89
(k 0x5f8a0a7c9d6892648ac4bb26d251a695a3a818d6689daa922c2fe3aaf)
(b 101
(k 0x1e51e4586627d14c10cb5495e5a9824713939a9a6296a13b13314f5a09161825496a699295e6f11a4e94a5c98297)
(k 0x489cc6b08dac5da7db4434a2cc901bda6698d9267688b4e4cb3ee26b506f4997648a1a7d916af))))
(b 191
(b 101
(k 0xed155a689d95a6e579828ca7b4116c709ea27a6f27479769026081b69d499928cd362717087ad52634b144de5669a268c9377f982708e134d9325)
(b 113
(k 0xed2d55d2fcc51ad253243b62e62cf43b5132362e12643cdcbb2357e1f58b1d)
(b 89
(k 0x24c9ea264ddda609eb1707692713404ff3d4a34ad038eafd414943e8b634a2c9584de2e794acdb255da60a02d1)
(b 107
(k 0x39a2e49c756b4f4c51268b3254109bc5cc58ea72a0a7a6b)
(k 0xaea946b12b49a6e609fe226b176b442cdea899134dd435e5da9598b1d09292687254231d81da4cedae89296cd624adb0fc5b1ac6dbb4c924e8ab5)))))
(b 203
(b 101
(k 0x12e8f89a568287386d0416e1a89a56c514595a269e9c240982256733148143cc186837a9497304792049d76c5c4aede4dc9722c734154b3492b34d054a50d2049d52cb61031334d9325)
(k 0x45cd682a7a8e916ed0e65f9024e916b585fa0c9914c4b1bc97a0c343ea1a0ae5494a4f91e46923171378ea7a95c94b643abc69))
(b 107
(k 0x86b4495a2676a6e879c26095f1709368916c504abb5a246992a6916499cabf)
(k 0x62a4c8b2349106f4e93e49916488cf6926c6291c8688d505174997e649c2609da5f044d271d325253e922459da5d9368f)))))))
(b 154
(b 176
(b 125
(k 0x519e48f2045c88b2e4f23a9125789e9f4694654a40c5ce514b5c90244815e96734ad4a57a332508982a1ec5)
(b 143
(k 0x172ed22497244bf214475ba4dab45b24c22e5276a0aa5)
(k 0x52a545483caa4b322c919091272a0c41a427fa4a42aba375294fccb216723b4954fe8a49a6c3c912529da65abc39921514ff214af8e89724c854d97e254ff24d453948529516a3)))
(b 143
(b 185
(k 0x2ecff24cc30ad45a66b59828b94aed244f9116529764b93e5196a549db2b)
(b 194
(k 0x256b91da1a6569ca667c81cc1d0f72aa4c1047b950a4594152ce576936ad12b8b9daa5)
(k 0x24b2b11776a5699ce48fa6689d748b835ac4a35f936929874b02a57f4b3482d49b34ca54d0b53ea4c5b502c323e5626ead504934cd2930dcb0f)))
(k 0x99b0d45484af24e04db755ac92a48b8994a7c92287a2e45d394cc754965715)))
(b 134
(b 160
(b 151
(k 0x519373929a51834ac4a9137458d64dab64e86a36d50a38e835c7452e3a8b56a1a5495f15)
(k 0x2b6969bb648728a61a365a8b590889ce4b54362b4113a959526498244826d3b2b11ed91cc4d9923f983152255a0aa5db24791f51b3652b33))
k0)
(b 124
(b 160
(k 0x8f2653925c9b0839092e51936ad27210e9d28cb54364e8a9fea283753a99cdc692fd178e822e4e8f504a545ca32748726d5ad5)
(k 0x24e8d962d528caf09b9ca3a5691d09bac4a343a3a7c8d25e96a1371f23d5b276a84e9468e96a4db54c31265a95a909864d947452bd318782570f42d144d9065197a57c3493087928d2c37db9515))
(b 114
(b 143
(k 0x12723e83887a04694f525465434ad0793b94ff1268d9b26192b7fa1aa2bd49591546c8f0878dccc813747d89895ccc8f3763a07972a74bf194811f46944c9cd042b56a348ad1a51649a1add93bb4c5)
(k 0x24e56a04dd14189a2a4754123d4b4e4b38d9baf510229689a3e8ca1693c844ac557e273274551b4c6820f2873e49d204ad256666ebb430cf572a564095a7f8d2fb))
(k 0x8d9db3940c27606c30db364952b50d4e5db1543c4f5f251a1a619725494a15b4b49c535bb15505454342b57e52a2f3976b542beaa6aa5645452e7aa2a2e15a8b8aa0cc322e99b554176a1e7dbfce5)))))),
(b 160
(b 109
(b 179
(k 0x12e95194e523c8b1b4732044b9e4c90b53ea6413d16072bd3e992a505a9ec9f99a0e5284bac4251546d175ca89)
(k 0x3bd113544d60275a820a0d3e4ed537e22132e952d3346cf18cdd437d1152a824a9de6ad1437d4a409324a912839ca02fd8e8313405ab2d095225d66f9aa77a3315))
(b 99
(b 181
(k 0x2a427204995343b0b1889e284a2a7b04d3890a4a8fa549129f)
(b 159
(k 0x4b4f6a91f51521479294892f43b26452c9a699325e9be44c4481)
(k 0x1c9c49f22499054cad278482d564f74065a2a6421cc2d889a41214f8da3dd253d7faaa7b8a2a25412f52d80846c72a69a46d264bd8485e9324a9ec4a9526927c674f)))
(b 119
(b 85
(k 0xbd04f349929529e109a7d853d4649e9796a2fa9a4f9de45a24165155e89a6f99285)
(b 76
(b 90
(k 0x17d3d2541b2251b22c196122ab0993881a953b54e26809febd)
(k 0x15eaa2134f278be4587b93cca72a248f0f739886951e44251606545dd49526d928d8ff47d1346dbe424951f45f3ac4f55584a42969ee80a2d7aa5))
(k 0x15d4a851123e8f24647d414f71cd4aa082fa950a9f)))
(b 114
(k 0x891a4715ad3b3c4810694bcf75045fa29660d27f5045f2ce1211279759cc238d240966b507d4587d07597d16691ac670b45b15c951cc8f114515e9666f912a5)
(k 0x14f2cc9922c5b08122612978e65990a8db84bd10a0e6990992f49e39a24952a424e695ea152f17a4c8e63e912a5328ef4bc992e4265bea522c893cbacb5)))))
(b 132
(b 119
(b 94
(k 0x12b7a8e7091c4df46d07077c2501476561950383884bbd073d6325f21280a2609f09839c28b11b809ea81a0e0654593c5726c1eb75279ce12b3)
(k 0x14516448fa5c85d4ea263cbd42e9721a52a4587a4487b4296ae1))
(b 109
(k 0x2269141cb31a623a528e677accd68492a8d22c8f2048904cb55663d902204733848d4aa122f91e23507212f538512b5)
(b 154
(k 0x2565d2348eb8cf5112b52143e8ca2b97223a89b8d0915d1ab3)
(b 94
(b 179
(k 0x1cae93bc2a69e9eadaaaa1b2b40c4cd012a69e59c4c8b0aa95d520ec63294be46e1a8191659c1c16b5795a36898caa3a96f5)
(k 0x86aa5010b307c73a09522d86b3d4a941d4a5154f58d015aa1a116b91c68d9eab34363aff))
(k 0xd3)))))
(b 181
(b 99
(k 0x1126d1e40ecca429ec7f1ac4f1c41e4f64f9ea2370734d1a3c5024d17292a224f9b65288126d191ac4e699a437c72879122c5026997a5b)
(b 109
(k 0xb534a2a7b13c5307b2949a1191627895a3b4510c8b3497c47552448895296c474f21be19349220f24d10c4f2454a44846b7c4f2d9f26b)
(b 114
(k 0x4ec8910995a268dcbcf93c478882234811e4b644c74468f640ad40d68d268d25e9464a8ca38912a5)
(k 0x294699e24c9125297a035a950967accbd474f2eb2d42d8d29da361132b3ad073fd133c572428853a5133c52f535211a71d59834de26b1f47f224df528424fe35934693c56a8d))))
(b 167
(b 154
(k 0x6908b87a2e92bc533224297098fa4a8c8b387b95070919ea0254d3587a4a8b94f464711e4b3a5892d2d131b)
(k 0x53cb36fa068d0b13e4f1a791d2156640b147581e4e652c949716de27ca3ed32969d8b714b528aaa962e4e909224eba9a3636409f307))
(b 174
(b 76
(b 142
(k 0x4697a5b2d4f9)
(b 196
(k 0xb6f51cd7c2d5c68fa4e74a242daf4235c67a9ab4b43c5850f57e365e8a9dd5052c34b475ea52c995cd0f2f5df09)
(k 0x52deb1f4947a8a5c551f48512929be8997b4f14f8d9de89a3f3d11d7aa1e23edf43d09809f2b314a47ce122d133d63678a761538db3ce144d4b3d5f319)))
(b 90
(k 0x3ca3507384b52a4d316e2370152cdf34d1aa52f46f97a99)
(b 69
(k 0x2346d1f47b2440e51a23512489cc3d50784889969a69748452cb26fa1e18a7b23512699e31d0b38088952dea8387d6983d5072265b730f541e574b0fad337d1aa5)
(b 62
(b 108
(k 0x33cb3314d311333cfa7a8ba8f98a3292244a0ea708dc76e6a59a6297738391d41c894d51f34c5ddea83a374b3ee568d)
(k 0x1f49141c46922592547091a62a768f85d234b33999e4b9e47aa0e6299e08da48e4b54745133d07176568934cf1))
(b 108
(k 0x7d8cb3d1331452e12f541c0e7191e54ed3095bd5126f84569a0e8d)
(k 0x8d2792e3907a9cc726f97a599a6792d452dea7099e11a73474b515c6d2f5053ae5669a24f10b36a94e6fa1e8a9f6789d65e8f20aa891f52e99))))))
(b 188
(b 76
(b 154
(k 0x2825854f134894654d27e9645c245845f5b9629e9170f)
(b 166
(k 0x2572d4952152ceb455013e5452820b1b0d2d4f5144a8fa4493741958a9a832baac245ea5aa7962449671d)
(k 0x89a7c24599624690aa7c4c5d23a67a769791a938baa4ec53c51d95ab6a1a262dd2744e3e09721b7e9f01)))
(k 0x2448e91a7296687c04226961662ea448987b8495a221ed139691daaa02f50e24e8fa0e5534751a155469354a2dcb123513070a53156e14b072d4a92ccdf4690f225c285))
(k 0x41d1b0943c9744cb506d87b846fa1e70859a346989826a350f83a06b7264bd)))))))⟩,
⟨(b 179
(b 160
(b 112
(k 0x11c14d1622a5d1ec533b8fe0e69922d5e1fc79294612bc772051e37089d1e06a7a6e22a7b14ccd23e2e3345f22c611e42bcf655d4f8a99a7395dd49fa325e952a79c27495ef9)
(b 166
(k 0x2569994a4d8f2950652254a5a8fab708aa2d1f1d0af94a662254b226bd4dcaa6394b22e32f9)
(b 184
(k 0x9e75216529924fc4b4e74f5fc2a6bebacdcf32b12a47936e129e9b8999f93f51d4f95be43a8e65c8d21ec7d23d4ab7)
(b 202
(k 0x1d47d2a4812749b0a54796e959524e9e4b132c8b84da9636a5b8427ee11552b4493af9)
(b 85
(k 0xf94f51d27ae10e18bd3c5ea962bf03514ea55d5f7094552caf2a49d2f69f2b23299a06224952f49d2de3e17b454fd4b53d5717a54be6577f)
(k 0x1314751b3e440ceaab9624448b1ddc26588ec548f22e9f2b))))))
(b 168
(k 0xa922d1d06322d1e7493663857a070b3bca42bd19708c723c5b2bc8b1de56699474d5514a53d8988f2448d16caf9bc6c14d124a8474dcad418f64c97aab1272aa069b8475168f2f4ab9eaa3c0e56d9)
(b 166
(b 132
(k 0x1632b54b3851d08d5b88e1dcab15a8ea2c9b4462b2b3945ba3a4495ab5a22a6c0c0cab72b516468f28f)
(k 0x12b1dd3340ca522aaba5ea3a67373950b0e14755581a162068b31d112ac45a222da8b26cab97a3a7795ca41831d85844c2c4a51698a3aa4cbd4523aa2bbc1e5163f99a5add656d9))
(b 163
(k 0xe13ac7342c72a162992a898ad3850b3baacb70b53365660a66d9474558ee14ce92b51d0d4470b7899c28e95b153991ec9)
(k 0x585379581ccc6c92ae2657b84e906995956fb3651b232077bb9570331ce149c2c31d5654981c6caf959826985ba3673254d93347729563384ab2b50f89a9e23b1b4ae6eeb)))))
(b 185
(b 163
(k 0x1c2ed0952654b6ca1e192cb2ddfa60895669c232d4b1348c87c2c4b4cd6c93647906518518ea7319ccd42c28cb739d3c4f295972b0b89dccb11cc7524a33982e656a5a46d924ca33399b1d)
(b 171
(k 0xe113d1d46ca33a4eb047bb4ce4d95651d34fb08d995b21f912252ed479065192655a2c44dda709d6af)
(b 160
(k 0x738991656c0c22e3a569c2274a55ba2227f1d254ad58cab53ce13b8fe57ca44a93619d6e47aaa519967083bbace123ccb28d6542d171916e989b2c7)
(k 0xad2262567728e3246cfb63a0e55bad37524e1040e3aa29dcfba4829b473b96e85b653728d458c895474994dd450778eb258e7088199c19e3a8b384fb2bc5ba26a3a8aa79578e9c27744652f5))))
(b 197
(b 131
(k 0x3bdb2989d68dcad270a4a4e673addf0f394e93ec76a4e1327342c6989be43d6067da52769deb729a94856eeb295341e4994a4ceb2aa2d97aa6e8d9ca75a1e0996c99ddf1d)
(b 107
(k 0x3cbf4564f5819d27d9d60fcb323dfa8b3bc264356c83ca371d324ad1db0b3f6062b5d2671da57b2ea49facd1da9395e879f6056c4dda7ade5493260615afd749de73)
(b 83
(k 0x2dcfb3e5793850726d0f32d1d3a442dea7ca3a47a36709ca74895badf74908ebd4ed44e068795e44cf9749f729282659d2ef)
(k 0x8b3e4f53ec11d769f3033ee528f2063e4ed5792a7a9d2418ed1fcfb2d51e226ed3e48d3d434bed0f5bacc4a606a68ed3ed1e879d2419363e4ad3646cadceb3855efd04f17cb71f5b222647c3dd2ef))))
(b 131
(b 170
(k 0x5d51b3acd93d50d)
(b 182
(k 0x89d751d40c19d1f4aeba93844db267a2a7aef)
(k 0x53d37899372664e83a66f93b4f511f4aa621133c99c5d545552dc0a53bca4c9bac75ea938bac74ed5550d4f52b75858dd5277c9cb032ea7c932ae91a75a8ae9)))
(b 209
(k 0x2ccfb3a43b55a70bf439a4e7a9da6588e9e4e10b33c95a33bb51b324e5819f6a307da3c3f14cb32d5fa464ef3f448acce60fa9d23ce93f4fb3d4ceb7)
(b 215
(k 0x11ef93acf532c8e91944d5976a4e7c9c275a930315a076a5275da6491275ba41d33194bec6ca4e75bbc899f6599da949ea758b3085be4a5949667aa1e8b16eeb3b9c2af)
(k 0x75bf4f260a5676876ca4eb8da167ab648ca267796675ba419dd6ac9fa08b46b25661166732c3b1dcaf94a3303))))))),
(b 117
(b 49
(b 131
(k 0x7fa548f2a49d2649b3c41a4674592a478aa9ba691d4ef4d93ab711e5252919c59d150d459dea7)
(k 0x212f5129849de9296665a6d01434e329ccf1ee4789d6093622d1b17d4526dc238d4e354a70a50de528b3bcf7033a2cef56a3c9d0d52ba6d6edd))
(b 65
(k 0x3bcf540d0d2129b29ccf04aadca72c5c6989368cb7423c8953a024688b1a49b0fb3b93a479368d03b9f54a34a9d6ec7)
(k 0x116b3a287c6092a469c24726c22d8e7a95a708f70912a1c6a506952b1cad17d1647819d16dd3d99e2125722d36b7)))
(b 101
(b 108
(b 109
(k 0x31cae174ee4796c5f1ec3b9a26ea527f0e940d494a4ba3d88e6393c138fa3a9123d94c1f4b67789e3d8fe43)
(b 119
(b 85
(k 0x667f0ec130cf375b63b5de2b93c2c26aca5b62b9de43)
(k 0x27d8e228ae532b422e5333d038986d94d5a0db89bb4e1374ef348769d47d4fcf4f51163f9df2502e95cfa568ef36cdd1133e8ba9390b551df253486d8ff550ff19494ef374849de6e96cea33))
(k 0x27b090dd198b6cb11cff3c442499788ea4f8f6569c21a686a32f123676a1a619162dbac8c9ea69a26aa83dbaddb09199e4355de12b6abbcf73acb63d88e70889c3cad1c256a2633066689ee12c1)))
(b 90
(b 119
(k 0x31cdd1fc5b057599163493e0b69f374c1298ff3d1b6599de2cdba4a4b335472bbd09aa8cc44d9e9f9c277a5681c9413dba16a56728be4f98a688fe518ae7b)
(k 0x12b384cf27cd3084cadb670a34c1159609fe6d9c2848e143d0d3bc9544c8d494db75accbd))
(b 198
(b 84
(k 0x25284a2ca70db5568a3da1a0f6a928cad7583dbb5255b8c75390c34cb3759965e95a709726087ad86123ad4e33)
(k 0x34adc0d28d305660d2c1569721d48d166694956e8b29c56a126d9c25c8695b9fc31d4e78a12708199f475119199a5251ed6e91))
(b 207
(k 0x3b41ddd64893a1da615b95a430798488e5396e7f1d646876c247728cf21ec7f5b83b61229bacc704d4e4f)
(b 49
(k 0x7091aa91223c8f6b321263a9d25304769a27fab48ca0e67a4a6eadc6d98e6a824566f513eed1ed1b849bb2b)
(k 0xb7464dd0dd4695aa31ec4f8f686b6c2cdc286884a2d5aaa9b63d8571ecdd5ba4a2314e8496e27b0946d2746477435257585ba45b643))))))
(b 109
(b 108
(b 131
(b 65
(k 0x43c22c8683c04fb42441d1a4f91340507234f542516b7)
(k 0x9ab3a294943d01969dc691d47d4542b8b69496e2792a25b0f46cb73ec953ba2c1da958a8a4bfd1b41d01394ed9687797c772549da299c12aef27c94a2c4fa286923e2a43))
(k 0x3d4cf3744a4d196a128f11c431092980fa5d3b8d32968877514436e9deb74341c2cf3bb0c3e9ca869228187746d451fc43435bae3))
(b 198
(k 0x10367bad4545453096a2e5251822d6f298a870a8a33435c6dd01a516b728e528c88b84b440b6795896e2782dc4d0922680c6c78bb516c7)
(k 0xd131d45434dd11cc318e6190c3bd0968896869ba1e48b6394c768f6518be618fe4786399c3ba74992249f23ca741)))
(b 125
(b 103
(k 0xf2eb344a30cf29a06868867a9a2a5244b91611b874c65033d4be92a421827aca5a2b7)
(k 0x86866910b097c29c954a59a1a259fc6896e598668f0cf5982ceaa8c9aa71a4a2336c254db75c3416eed3498246a12d152a2c7a9c63d50d12da2a3))
(b 93
(k 0x1aaa53c509234773fc9f28c988665c876b1c3b887b1ca32b6525b52a12b11461daa32b4f79793a09272ab48d27cc11a50133d0a08fc0d2176b6ca30f1769ea6ea0f29464f74254ab7)
(k 0x2c49f0a53dd62a30ccc142436d5a03e99c8597ca53e8ca123d4ed518425ea6eca50736d191ee8abb54ab7))))))⟩⟩,
⟨⟨(b 167
(b 178
(k 0x1274ca85174a4b702dea7356499ea58fb3309daaa8e709924c95a87cec27755888a59a85bd554725e5298c0c286a68b852cc4c74d4a9215c28199e122c74649712563a528ca956f1b)
(b 160
(k 0x2aa14688c74a122cbf27caf86a9263a529ac9c415ca8aa528ca6b1b155979464e9494ba0a9aa3a294a32bc9f2b61b170aac9d425ba6a9480794ede686a32fe3aa495b03)
(k 0x1fe87b1d17099bed9e87c6503069a56aa142df8b9d281a5e494c587a6656c351b22e1432525d3145ca38d9a6e1)))
(b 185
(b 107
(b 132
(k 0x7add4bf26c184f24a9ec9f083a360620e85959a67a9c26712a569963bd073ca628c9a67a8ca7096e73)
(k 0x11b83a570d0a1408da5295a40cf25b8e24fbb49910781a366ea1a8c9a621f291e51b95a1421f03839de205da0dea52048d1e4ef959c2c3))
(b 119
(k 0x81c6cc919c973d555314ef33d2507ad2e0682a1f2b38413b1b52a563ca967f8256917d9d4ad235930709aa7f1333d4310b2b3c5f665c6413a952f60656a32ed)
(b 131
(k 0x8d1fc6f1ba34c6c9729ce1284495a683bfc52a56819e28dc3411369a554e7aa0e70b2437d364b8bd37d422852b4a9c2ed)
(b 125
(k 0x4ae06791370f2968c9da77a54a5a3295ab277a1e4ea84af1de549424598a57b6ce1)
(k 0xb0a9c379493c8b32c8d1e49f1daef28413e3a8799646a32bf11b0b91a37b6c435b6949fe42a5c232cf349a683a5625cdb465da7799247129839a66e87941cdd234d36d9ea70a1aaf)))))
(b 131
(b 188
(b 233
(k 0xdb33d011754f4950d282f51be459324abb415e8d6da025bc1ce1)
(b 221
(k 0x4aec280c3d054f4ed434cf3d44b91b07)
(k 0x16c8b1bc378b6970fe10aa12949d41e4a51a22532c2679ea899c2379ba8ea2216e851be4a9b091386264c91a4d52583a1a7a9daaf08ec0c53b0a9a879ba7a9c280889cd5013b50d57a2369)))
(b 182
(k 0xf234c4d251750114b07264e1052a5725699c24cbfc0baaf4893a41d3252b240b0975364aa94a928caf69a0e0f2458b75125d3f256570d)
(b 176
(k 0x252fb434ed2bca34441b729444a64592a509134450d4da3a1073ab250d3b55f51083abdb68697a7aa2241d0d3263b75)
(k 0x3b43b54d93a2e9595e7fc3486a5699a4ee944449e027f8295170125d1d86bc5070a0cacb73960e0d2b73fc1b6afa899f29576268ba0afb))))
(b 125
(b 154
k0
(b 227
(k 0xcf0ed3c51b6fc34f543d07)
(b 215
(k 0x3bdbf0d414f546c3d65251a926da628684bc441e5b71d4d50d76c0d0f03ca935525d0f5640f3415192e5b8fa46ca40ed4a549424bb6e0707)
(k 0x36c8d2a49b2bc4ad1d4a4ce2bc8b285b677a1e5f10f8292e4c4ed434a16d887c75de1431d25c792550f8c91c276528799e769de3c50f8c9eab721e07994c0e0e275da4a9eaa3))))
(b 119
(b 221
(k 0x21edf051a145d1d45b32e0e628d26792a7ac0cf10f19fa6612b555049f4f53f32d0141606ed20e82a028884ae0283e150f9490f8cc6ce9)
(k 0x9d284a329c8b25d6126c81a0e3e97b1b2bcdd0855192eed1034e9460ed2e5685293a3b4594e0ae6eb6d253bd3641cdb3b55f29))
(k 0x116ad214ff46ced264470994d90a568de46afce91032e91a379322073143501429daa310a7da024c8468f303839c26988b37ddadb)))))),
(b 131
(b 159
(b 81
(k 0x8da3afb3fc376270f0c97dcace13b4474bb07)
(b 154
k0
(b 63
(k 0x89c3c6ca3b4f11387b75013248111b80a770704380bb447602839f68d9ea41cfb649db2b)
(k 0x4ac4adea82a021dd018390d879fe5d3b4256f56c9fe7694a792ac33cf5338de7692b3d513374613b5162267a9db2f4748695))))
(b 111
(k 0x1137d9de953fc97a82a4850626772260f013e4e1)
(b 117
(k 0x264897793d314a4e11f21f6d98e992273297f9c25d1ea4087dcc44f19c631cc69406567fa54ed)
(k 0x3ee3ad943d074051b3e4027a95f67732652868e677bccff3b4475ea7fa7287a0e3b52b809f2d11078087f9b264d3c9cb763a769e64acf53fd0720e9588e9dc693252a40bec3bbe4ed94a2ce1))))
(b 163
(b 146
(k 0x256992aca10359ea83cadd650a1eb889ccad658297e919cc44d324792a608eeb525641c19d1e3bc4e9f1d)
(b 111
(k 0x1aca12540e6819598235a6c42d2795a0e75982830955da020572904cc2ca57dcd501445052d6567c9dce1)
(k 0x1d666b0c3987ca575379ab29a9d69b284b542c1372b899828ebd4a791f192b0a1a85a3b13409c27a853df6c9434c38387d9a4772650b475454dc6591e7da9e4a8ee799d2c90f3278e650b0e56bb)))
(b 107
(k 0x3d57e9b22c1353b984795f8ce4bceb42d1d458634359acf08b7d8ce66b7411d4c9dc815f972489d63caec474ee769bad104d672fb869fe7a825636fb759da12b74bb53746cc33d62273)
(b 83
(b 151
(k 0x5fc760e4aa0af50a1b053b48ceb5692a9c834ca5411cd0b89a362b413e92399163fa733548c4bd396cbacd13cd052268592a2252f2fb0b6446129505568d691ca656fb)
(b 195
(b 170
(k 0x1473e50f3451d6148995a7c99f4f21e8e9f2c11b2569f30701ee62ad1ac99559b2679a25d8b0aac671fcbf3ccb53462626cab75822c9bbed3e3b2b)
(k 0x19f0f4ac27e8dc74952b5477aa7275a1a10b5dc75fe87b64f9))
(b 175
(k 0x113979db35575054345f9d65a90276b3d070feaca8288a3a2565d204ed23a9941d7ebb022575198aeb2a4a22123acaf32f524a59aa0a5aaac10260afd497d85fc4d1d768fb46e0ed1)
(k 0x27e74bfd2b3d40d72b475b24bd1d7a9da799fe8682cb2f95beca53d6b2282691f422653414ed41d336c817592d97a9cc5f8fe9b9cbacbb))))
(b 123
(k 0x22c891ccdd2347d3d422cf2248e66498207e7337512d908e9e4957aa1e0f33943dfe23b0b06d1cdb255a2461324997d860bfc693b5f29b)
(b 195
(b 75
(k 0x12aab156829ba0695dbed16929ea7ca221fe7caee728319e1068b1fca5245763eabc6b1f61b8aa64922799866782d4bad93b4f33e47930d0b5d84ab65a28f)
(k 0x19e2ebecff26f0f1e49cbb4c141c7a8306d679a4b0f22cc92bdf63ccac1bd9e83956609da7abe4e1))
(k 0xc33d4cf344d91ea2ec6c8835d8fac314c1cdb29b3b5d67ca02365a25a8366e261bacf93d46b141808f52bd411537da0d333b453758ed8e96abb222d133a1b392acdd)))))))⟩,
⟨(b 167
(b 119
(k 0x4ece53b42958f07094cee0e81a4e41d037ecb42960e7e9dacb12567a0efb15b709da8398a4d53b3856d53d314f51a08b46c1c4db04b5314cf3864b1b)
(k 0x4ed0f0b693a8a9895a7eb054714a879ca8d9dacb14a93a3e7ca2a2b48ba94852448d56e0e24ae58782260a5b4c636e1))
(b 182
(b 181
(k 0x39a64a52c42157e51a527eb043ca2658bad270734c94a609cacb)
(b 188
(k 0x70cb4c115c429d68399e6388531dc32531416e85638413aca74c99e70982132c7304a9a5e52a82753f52313)
(k 0x9965c4c26479296260f2eb384cb24ac1264529824c882569c23cc4d0b4520e14e629dc797599e495828fa4e5892665852ac42458eb7264cb0a567926a73062729)))
(b 170
(b 147
(k 0xb710752cacd333c9932c16f074c51b1b08552932a283ab2c8d4981cc853aa44eb29425a911ca568d33e3713)
(b 119
(k 0x71a4cb3a0a0a3bd14395058399e7a982898899de5b290758299e0854894a7589891505ea0e4a5415212563b9cccf2251b1b)
(k 0x86a9ceb039a9e372d34c8d90d113a0a158249962f9095ca5d6608c15061aad)))
(b 176
(b 119
(b 188
(k 0x92a2c9144cc526cbd24c1d47e628e6659d69d0cb3a8ba850911c82fa2cee5a8e614a9d429128d)
(k 0x10b85494930932765224b134287644cfc9da260eb13494c5428fd49844ce62fa949d29d2724cfd76cb41e51a5694acb))
(k 0x52839a34cf174f244cac49ceead1da24c7b235b651a4e869f2b108d1ae8a96a2a10aa34a50d5688dc4c237134ae528aa62a2a34294f656bb5b6eb01cc6ca54688589a861e55a869dacb))
(k 0x6dc4ced2b44a52783a2e7ea2a2c6e12dd4b54d3f4a4f989a1a0234ef133c9832b1163f52244883a16828a84890b132360ab714192a2a244a52245b12244a160ae143636e3))))),
(b 167
(b 188
(b 189
(k 0x484e6c723cbf315250e65793d929465fa9ecf2cc4cec2554bba7a7a87855622b32ed2979a4ae5454316aa7fa6616691254892fe9e92a2af5)
(k 0x16a5f8e6559668882456652cd4091519cd769a9af11404b76d22a16a4d943354558a3fe4a8385aa4ac74a4b341d15799bc2ae6a57a6647a4a2d4bb9487abfce55f8ff395e731))
(b 156
(k 0x142812a4892956f58d2f07cd5d6338a664dcf5968ac9bc2671faca8447d225290a46aed47114943cce259986479461872528cde186a9284a32c5030f)
(k 0x2bb0f47c839768ea2a8884ee925ac3d15335533f51d67a43333d487a6abd99248aba83aa6908a5c55eb2307fced21455072457612af32d49163aa641dfa276cd4451d3f4ff4059ef9)))
(b 155
(b 171
(k 0x1071d112a5be4a50ab92857a9b3f47d397f8ab30ca92952d83cac57986ad8d2254a928caf0794f92ac3958519874b528125568330cb3122af2959313)
(b 166
(k 0x11b0a5ac4d246d2b55c54af2ccc3096c4d354a5e61e6a7a725a97f1b11e5c9665f91b5798b2b31e3a1e6732d4ab2945692a6395652d3e2aff)
(k 0x414d28d862cae2a5fbe5013fc5788527cb92d4b32bca97c99222aab3ccb32a44791a41ad44fde6af7fb1c2be36157253cc5595f052242ad0657c54ad7ca02cf)))
(k 0x262a5a76b5a4a95bfc28d3320cab959ca57bf4395521fb2b4edfe13ebb2ccb5948af2c4a3404b52ce36f3)))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x240040180000000000000000000000000000000, 0x40000000000000000000000000020200001a0040000000000000000000000000000000) :=
(b 164
(b 166
worker2.1.2.1.2
worker1.1.2.1.2)
(b 154
worker3.1.1.1.1
(b 119
(b 166
worker3.1.1.2.2
worker0.1.2.2.2)
(b 124
worker2.1.2.2.1
(b 159
worker1.1.1.2.1
(b 134
worker2.2.1.2.2
(b 174
worker0.1.1.2.2
(b 114
worker2.1.2.2.2
worker3.1.2.2.1))))))))

private theorem closed1 : ClosedState 279 (0x2040040180000000000000000000000000000000, 0x40000000000000000000000000020202001a0040000000000000000000000000000000) :=
(b 179
(b 154
worker0.2.1.2.2
(b 124
worker0.1.2.1.2
(b 94
worker0.1.2.1.1
(b 109
worker1.1.2.2.2
(b 114
worker1.2.2.1.2
worker0.2.1.1.2)))))
(b 109
(b 155
worker0.2.2.1.1
(b 185
worker3.2.2.1.2
worker2.1.1.1.1))
(b 159
worker0.1.2.2.1
(b 124
worker1.1.1.1
(b 134
worker1.2.2.1.1
(b 154
worker3.2.2.2.2
(b 114
worker0.1.1.1
worker2.2.1.2.1)))))))

private theorem closed2 : ClosedState 279 (0x42040180000000000000000000000000000000, 0x40000000000000000000000000020222001a0040000000000000000000000000000000) :=
(b 167
(b 166
worker1.2.2.2.2
(b 151
worker2.2.2.1.2
(b 141
worker2.2.2.2.2
worker1.1.2.1.1)))
(b 179
(b 166
worker1.1.1.2.2
(b 160
worker0.2.1.1.1
(b 156
worker0.2.2.2.2
worker2.1.1.1.2)))
(b 159
worker2.1.1.2.1
(b 165
worker0.2.1.2.1
(b 171
worker3.2.1.1.1
worker3.1.2.1.2)))))

private theorem closed3 : ClosedState 279 (0x200040040180000000000000000000000000000000, 0x40000000000000000000000000020222021a0040000000000000000000000000000000) :=
(b 121
(b 159
worker3.2.2.1.1
worker3.1.2.2.2)
(b 113
(b 151
worker3.2.2.2.1
worker2.1.2.1.1)
(b 97
(b 151
worker2.2.2.2.1
worker2.1.1.2.2)
(b 105
(b 131
worker3.2.1.1.2
worker1.2.1.2.1)
(b 81
(b 125
worker0.2.2.2.1
(b 109
worker2.2.2.1.1
worker1.2.1.1.1))
(b 73
worker1.2.1.1.2
(b 177
worker3.2.1.2.2
(b 185
worker3.1.2.1.1
worker1.2.1.2.2))))))))

private theorem closed4 : ClosedState 279 (0x40240180000000000000000000000000000000, 0x40000000000000000000000000022222021a0040000000000000000000000000000000) :=
(b 167
(b 119
worker1.2.2.2.1
worker0.1.1.2.1)
(b 163
(b 179
worker0.2.2.1.2
worker3.1.1.2.1)
(b 175
worker2.2.1.1.2
worker3.1.1.1.2)))

private theorem closed5 : ClosedState 279 (0x200000040040180002000000000000000000000000000, 0x40000000000000000000000000022222023a0040000000000000000000000000000000) :=
(b 155
worker2.2.1.1.1
(b 151
worker3.2.1.2.1
worker1.1.2.2.1))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3.result
