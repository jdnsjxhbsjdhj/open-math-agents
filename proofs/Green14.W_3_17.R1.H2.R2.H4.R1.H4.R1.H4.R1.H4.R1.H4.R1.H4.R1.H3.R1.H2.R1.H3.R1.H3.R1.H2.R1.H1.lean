import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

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

private def cellTable : Nat := 0x10682c01fcfc7dbe9f2f87bbd9eaf479bc9deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15ead55aa952a853a994aa350a813e9e4ea71369a4ca4d249147a391a8843a19088341204f87b3d1e4f0773a1cce471381bcdc6c359a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1d0e06c34190c0582a14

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
private theorem worker0 : ((((ClosedState 279 (0xc0440100002000000000000000000000000000, 0x40000000000000000000000002000020001a10c0200000000000000000000000000000) ∧
ClosedState 279 (0x20000c0040102000000000000000000000000000000, 0x40000000000000000000000000000084001a42d0a02000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040300000080000000000000000000000000, 0x40000000000000000000000000000000001a00c2292000000000000000000000000000) ∧
ClosedState 279 (0xc0040100030000000000000000000000000000, 0x40000000000000000000000000000000003a82caa02000000000000000000000000000))) ∧
((ClosedState 279 (0xc0040102810000000000000000000000000000, 0x40000000000000000000000000000004001a40d0202000000000000000000000000000) ∧
ClosedState 279 (0xc0240100000800000000000000000000000000, 0x40000000000000000000000000000000001a02c2a22000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000c0040100802000000000000000000000000000, 0x40000000000000000000000000000020001a08c0200000100000000000000000000000) ∧
ClosedState 279 (0x10008000c0040300010000000000000000000000000000, 0x40000000000000000000000000000000001a00c2202000000000000000000000000000)))) ∧
(((ClosedState 279 (0xc0040300000010000000000000000000000000, 0x40000000000000000000000000000000001a00c22b2080000000000000000000000000) ∧
ClosedState 279 (0x40000000c0040100012000000000000000000000000000, 0x40000000000000000000200802000020005a10c4200000000000000000000000000000)) ∧
(ClosedState 279 (0xc8040100020010000000000000000000000000, 0x40000000000000000000000000000000001a02d2212000000000000000000000000000) ∧
ClosedState 279 (0xc0048100030000000000000000000000000000, 0x40000000000000000000000000000000003a02caa02000000000000000000000000000))) ∧
((ClosedState 279 (0x8000000c0040300010000000000000000000000000000, 0x40000000000000000000000001008208001a00c2202000000000000000000000000000) ∧
ClosedState 279 (0x20c0040100020000000000000000000000000000, 0x40000000000000000000000000000000085a02c2212000000000000000000000000000)) ∧
(ClosedState 279 (0x20c0040300080000000000000000000000000000, 0x40000000000000000000000000000000001a00c2212000000000000000000000000000) ∧
(ClosedState 279 (0x21000000c0040300010000000000000000000000000000, 0x40000000000000000000000000008000001a00c2202000000000000000000000000000) ∧
ClosedState 279 (0xc0040102000000000000000000000000000000, 0x40000000000000000000000000020084001a42d0a02000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 153
(b 176
(b 166
(k 0x4954722698a37153bc4ed2d5ea1a8e9b2629165a82849b1d4b50d2dd731f)
(b 169
(k 0x2aea142d6b25c50cfe5c91f4ad5e90a35150af50dae8097e43a162529142d2b1acbd2bd727d0f6459365c95a2b4711f55eb7)
(b 161
(k 0x29dc28da7a7f244af0a5c74fe30922236af08346c827f46b144ac6b42e5a90ae45be26a3896a9e3e9ea36bd)
(k 0x25ad745414e713eaf49146caf0af454ff45e765c8bcc55434a50d086abeae95aeb0b4965afd47c8aa3ea3a7a46821d6a4697ed751d179696ef3))))
(b 170
(b 184
(k 0x52aa4c342cb145d3d47445d6b549869eae43ec450d13db5962a1cb458a7a869f6ba8a91fcbb3eed62ba9eaa41a54a4ab0d1d4b6873b)
(b 196
(k 0x13d464f13cc4a6d68ca1a88bfc5898694c3c2d73d379a62773d52ca7a39e66bc5c34d06a5892ab858ae52220c9b29d5f0b)
(k 0x3d5193bc9d2dc7dc2c99444b945c3ed724ccfb3d6768584ce7aaf888276af5c962fb44d0babc350f0ef8ca1e9da8a9f96e1feb944d57405eb1d)))
(b 173
(k 0xc32e5112744fceb708117394dd771f30deb1d3452113b5ca164dc346ba865c8b93ec6b1fcb526d21a6a1a58857b5cb96186b08b7d8c658d0d115ac931ae8326c9746d5211f3ad72bb44ce14863b15)
(b 161
(k 0x4b67ac5464bda4a99a2ea3a728f8eb3151f8e91af52e50b)
(k 0x6f26dff154851f46d134951947422b1d899368dbd50d0b98683fe7ea99bd3355d3b50e227abec15f47968a595e9da0d1b47d118697270a428a85cc356b7da3b0b2c4eb)))))
(b 111
(b 161
(b 129
(k 0x1324d1f687837a55368ba1689b0c1be264d89f1bcfe51a748b8c21785326c4d8eeaf2b91b1ed311bcfe8d)
(k 0x1fb4344c9b11b414fee107f3e5051dce3a1a6efb11a7d88baecfb7aa0a8583d9e32f0bf46a0a4f9031b42cfeb90a97e9f284a0a7d936bd))
(b 169
(b 197
(k 0x12682be4869fa8293ec12f46f22a08babe9ee386a6e7faae82a225550d4149d295157cb5c3ad438aa627c91a8296e7f83caa4812dc8d4e4549fcbd0c22c91a49abe1ab9)
(b 77
(k 0x2e61afd2f51109dc3f1e6293b89afead93b414f9455fe3f66ed7)
(b 97
(k 0x82ae49d27c932dc7c95e4ea2ad7)
(k 0x35c8b1ac43582e327d0b10d4158285871c351942cff445175c9f238cf96b91c455051325cc5c8b7a9c27ca528884fe4b113f470c1460c5d156b8234ae43abc8b3842bd16468fe43ae5c743))))
(b 171
k0
(b 185
(k 0x8692d7ea3a8aa0ac50618a8e24c90d34ce32ec952dc8d2a4bd4565a8ea0a0a9859424c94ad35cbd4e1)
(k 0x455f257a730b444719ea829f20579bc349b4156738c873f5473c616d3136789fa829c2859a671c3ceb)))))
(b 104
(b 108
(k 0x3f43acd95c846dd67f1adde6991f364ef3acd30aa991e47d7ac74fb3cc4edfa8b9fe6ca3e3651f07969ae47d265ea06f75ae4d77da2270871b5ce1445e715)
(b 188
(b 171
(k 0x94d73baec6b08baed4e4bb4d372d48343c22abb244a33d5f2d9)
(k 0x43c4152b3f9ea75a12ef4041a6f989a1e779d635822c6b7ea963da12ef62d0c0fe5dc25de44d9d15d89d050f555057c9a61de469928f216d3364b5216c51bdeb1f))
(b 124
(k 0xf30951bdf680847d8b137ac94ff01dcfeef899a6909fe2368f20cff4860223f1b4bc833d4ff8588125471554af28e22f90d37c92a5095e8f90a71972284833fd022e4f9444e315)
(b 100
(k 0xef1102c686fd3ed0b6291e5d903250695daaa0e8625195e489027abe4ff)
(b 92
(k 0x55344af4a521464fd3d434d137ca32798ca0feef3cd2baa82e5f6d331686122bb2bdfe1aebb1c4951f4a125c315de7d9e73d1764895e38d363f05)
(b 184
(k 0xd31e664a2e6994ce3097be5a61a74779a02759dc0f6d7799f26494e69a22759eb1f1ae71a0214771b4cd73ee9aff)
(k 0x7f4f4af464fd514f50773d6ba518ae9dcfb3d4a38f90a689fe1fefb18cd11dd5f05)))))))
(b 97
(b 166
(b 184
(k 0x1430143480a267fa2e20b2d9584dc04ff38d1334e3a7da1a7d55425e6171a2e80a3aa9)
(k 0x11d3bc048e9e625ac18b9e2c53bc989f22de4a9ca32414fd26430656b93e61afb10d7d9de7ca6a496020b5408c18b93a5f8e364c063a305792452d11eb708f5ca8e5a8b0a3cb58e9f60b1f))
(b 184
(k 0x813fd0d45cd7444e1255053f4f315e7c9b20bb26d02f91aee33f50d8098a304f97d87e9c62894f474ac9912a3bb5de67d0bf69a2e80932709f6a9)
(b 112
(k 0xfb2945cd13ecef495010c134dc688c34272d180a22f90711553a4352d3e9525bbf45b870a52711dd1a266f33ecfd3bd0145d2d47c8f43cfb05)
(b 94
(k 0xfd309f2c126c5724cc50f98ea129492a8c9a29687d875fa77879ad4fb2e4ef829f4a9)
(k 0x96aec828d284852550d12ab706bc15e678a027e8f98e9de7da1a7d2a43e4aa70a1e47dde6998a3c5013bce13ec103013ebe49339)))))
(b 83
(b 188
(b 161
(k 0x9ec6d1342c831dd3150c44d09589fa4bd92eb2aa97a622c509416864191ac52267a852d1f2f84a5671a1e53846a3c6f3154382a171f)
(k 0x12d8b9fefd4350942d0547d0f2f4c538451d367f90b4ad3b57d4f6ca86978c545543878a59bcbd8fbe420db27fa5e62a361fe8598a7d3ac30e36759feb950e2e1431738d0b2751530e3ef5))
(b 181
(b 184
(k 0xaf4b422f431dde67c8a1b5df67fa1a7d142c31f6a9)
(b 112
(k 0x23c8326c38d628bb04eb3fc88a5a3ccd17e8bf4bdf20f98d9f52f82a1ac5)
(k 0x469def93ecff08d509865d88d46d1f478ef4d8c1869527f1059aa7298a528fa3284a4a1e8d14e90542cef14358bf4ff968b18695291)))
(b 202
(b 161
(k 0xeb5c6127095688cb4fb10b5798688956f9)
(k 0x11f6cbc47c9c6ff3acf504693779434ff7ca3e7882abd50d20d114f525454ff3842c50697a3ef96cc2c5650d4d4d77a9c670a2a889d71711f869c27ca2285838dae9dc35153ae5efb))
(b 161
(k 0x226f520d2146c588de97a268dbf51f0c38d906a1be50b037a6c835b85da6c8346862c7c9b20cfb05)
(b 169
(k 0x3853b2e4b12dc22ad39d8debfbf47e932e342c8aa1a71aca859c28f9f227af943445cb9bca2a9e9f4b73860b2f)
(b 185
(k 0xbd17d8aa5a4c93a5496ef34950b3c50d3ac1531579a1afd0a97ea4a82a3e34d335450b3161a1fa6f46cc342e5af5)
(k 0x8aa0a6997a7fcbd11384eb3c43c5055fd6b1bcf54bdae3d52f34d1f3fce185a5275b648a896c552f88a669d9d670a3e6ca520fb214b48fa5b154f53382bcce3)))))))
(b 181
(b 69
(b 184
(k 0x435f275cbc3f5626b93e830e33b9925a9ae7d9bc45de658a1aa7)
(b 112
(k 0x4f982834bc6f25e77a2e41b5cd325a8b90569a1aa7)
(k 0x46be4ef38cf12ec3e592102f96ba16778a12547d539243051a97992199de5b916409324d88e1d71734d4e8f9fc08197932379f5827794e26c4b61a829f2c1468259ae53a2e58b046f4e95291)))
(b 184
(k 0x5d9365a98a649f4b10f941936c3434445e6a9)
(k 0x12d2648d254b726c799f2c3434789f270a027d9fe8683bbe4ff30587392a42ec7d9ea723065aa4a4a8c846b147d8e96a3e61a54a444d8fa308ca388de3b9a65396220a7d45cb14b4c360952af)))
(b 161
(k 0x29e2e97bac41936859f237cac26d625e98a53c4c4d85ca3c9b4ace34ee5e324bd2e54f1f)
(b 173
(k 0x12f26d8286a9e9bbe425e819ca2a5385edb299ab69bb049b7ac7c45e2a6caae4888fb651751deaff07f5ca1299a3e9fa2eeb)
(k 0x4bd0510b4362669823582d942e3e62be4e3058a0e16719d69798a2169bae44566286cad133ae2e414a72f52f4ec6f3250b3663ef5051d1dc685a2a5e9ae9b8d71bdb2ff))))))))),
(b 99
(b 167
(b 180
(b 161
(k 0x159509d48542491023cab174bd1fa2abc23e2e97a3e9d)
(k 0xd55bc7c3ca5e4892e6a96e50c0c485aa4294263a661e996489e2993f44f962a283cac4b7b483caa4b73d87e9ecb14eb744ad1f4bcf12a9224bc3c9fa7f23e669493f4ad1f4bd3aaf))
(b 192
(k 0x12b0931ca124499394b121263adc3caa23a922b29ca9482867a2d5949178abc2c5fa3a9426ea225b9454251f7788cd44f52dca89227a9ed5e9d)
(k 0xcb13d88a3f334a4376629581e4f7314652b579ea16e551e4a92d63f450a96e8b72a5de94a321aab72a63e88c8434e428c82bb4d2b3c5294155e2bd314854d4e53d4a5058fb949d)))
(b 147
(b 161
(k 0x24a48ccd0d544f151539117789fa99a26929f2588a2a3c7982abc3fa2ea98862a7055c4b12aa86a7265a0b173cc2420a85aa9b648c846d8a9ac44b1ecbe0f6db3f8c612cad25ccb09c631ed1e9d)
(k 0x1e6128aa42db013b0d7c95f2f4a5b67eac4213530af799ecb76d8266a984b6cc74860a92a1a8aa8e5699717))
(b 197
(b 112
(b 163
(k 0x43bcd013bc4b63e7998c1e7170f9ec7f1fa93)
(b 100
(k 0x2d8f26d912b11742fdb677a1c470db5897e74a02630755697e488b2958da930ea3c97e449227b)
(b 199
(k 0x2d43e9123ca1a3aac5171acef1fc8b92e609be2b9fe7b1fe0f8f693)
(k 0xa6c54e52c53d36cf943424dbe6d90e7c9632d1de3f5173d8c6256fd18cf35896a112fd2b46d4981f53f053bc6302d8b9ec750e544ac4e920a3ea4cf345))))
(k 0x589e49d24cef0b12a4f25b83ea54ef4ea5c415de3e952589f2d50a94b4f242858b6d3a569ca6aafc47e06439321f53e0f71f2b5decb))
(b 97
(k 0x15ebf3e505494b50f63f9e647a4b1702765b113e4d579a9eb10c68f9f26a96e0875fccc633c55f01092c4e02278be95841656588c74f478f5355254449d2fc6324a2b8c63d8fe5fabe3eef)
(b 207
(k 0x17f2347c7b0f33da464f9b631962a99e223abcd505ecc71f57a4a8897e569ab010f62fc9d16d5e5095a1fd96ef)
(k 0xf2af32d03057cae9a74a0a9097eef099c949293b013c55e1bf0148c8727d172b4cb88889b2cdb1966a93f2b2b5de5b))))))
(b 94
(b 100
(b 132
(k 0x21c0af05c34db3a4ef479ec6f1eea34549f10e4f8af4946f375eeb5)
(b 112
(k 0x49bf4d73745f3043d56a49bdc224d797a0e6eb6c479fa11e83d447ec95317aaea9eaba6b9de84912749b67c80c5cf2b11744b6ca93c4d78a897a24e951d5345c4be0e74a32fd264ef35e5a7b)
(k 0xdb3dc225fa4f5ee77b74df096ac49345d0d7e9d27c9ea90a027798212d58bf412d3da2562db6e8ef3f499121608f663aa27ac35ee790dd6d9823195235926a1)))
(b 163
(k 0x21af7212779526da2add12d54b2ca12e274a523dc79849f26d89ebf4cb36e2a2d4933a4ef35e5aaf)
(b 190
(k 0x12336cd72842d65aa6a2e809f28692b779cae710512d52434a360886a5c99495654ece55abdc0a96dac65e29a96aa50d7794205537aa50d2c5254f5eedd0dd5a90e4c86ea8c9f304997ba02cb)
(b 199
(b 112
(k 0x2d4d72c50512f35a4cef24a869fa829ec0bab5548ea3587d499e43de327c81633dd95ee9da03514e61a65a0a2d487097c5d077ea0a659ec97a4cd73be5a55)
(k 0x415dedd304f7096b9cdd3d9de6baa4932843e4f61fb2d434c16eac43dd326e9f29c996b5))
(b 226
(k 0x7ba4b75374375fa40a9a749b7153543052b7ea2e779962a451205056e9d32d)
(k 0x1330d494928aabf5054955ef53e53d35436caf2e882cf4fa369964c87b35cb1375531511925d257ea2e829427489f659de162fd415bb2d))))))
(b 84
(b 100
(b 167
(k 0x5a9e4dd0f460a85110f6af)
(b 132
(k 0x43ad52d)
(b 146
(k 0x518f6e70f6bf25c37d261be44a3cf6af0a37790e4fa5e578d6dd)
(k 0x73abc57c1c6f285132fc77b74d33fc5fa765095e4be1a8388b962dd28507969260e760abc7928ca12fddf2b20222ae7285072fc0f6af589ae50cb5fa454589af2d404c748622df))))
(b 82
(b 115
(k 0x73b7cbf35d232564495286896a7cb16fbf4cb28e578b12fdbe4bd966ec14589ca8fa22a6a422661af7)
(k 0x12d4ac8f39c83b6d393dc9f13e399266d8d6779ae6fa84cb25c1bcd6a92ec952648ba0a319ae778de5d8a97b9264c996a3))
(b 163
(k 0x6dcb4f70dd8a9ee5f9568532ca1142c703bd0ec135c7b4b86d9bf1141d393dd26af)
(b 190
(k 0x609ba3dd0d6a9b6659629f1ee49a84bf04ca5cf61cdaa5097ea90dd8286d444557ba72659b644932a3222739ba1bb05445ee6597eb5)
(b 199
(b 112
(k 0x3047b8625aa72659be8f1ac12f609850e7b882ad431589de1ac23e2e3896221b45414aa6f984573d97e9708398cd3449be07b44a3c773ccd313b0f9426b2a9fe93)
(k 0x30a4c5098e7ba2284a5cbf32c6d3748505b47a0a439f2d5))
(b 64
(k 0x142df414972a5150fd86a2277a0a3094216ab121cd720a388ea248a27b1bd2e5f8f70f7415130721cbf4e526af28c2c65641e0ab897e77a7265849abc58a84a9265eef5)
(k 0x2dca92841ed525092e6e90e77926d5)))))))
(b 100
(b 132
(k 0xd27b1de3da528aabc3b8aab5)
(b 146
(k 0x97284f941c579e27743515097ad55e50a0e8f11123d620f27b54942dd)
(k 0x15eb53fc7922add34ca13042c5256e85491e6e9ecc1578de50811eaf3db75df2b0dd1ac953d92b449427f85f224dd3bd8297)))
(b 64
(b 112
(b 208
(k 0x4d4cab4751b4930bc651ac659ca86a247736c2fd12a91ca9ca56288be6d99677836e5e82cf4d756a84112a93da72778da39cef5685acb5b6285968f)
(k 0xf6f51b4db32d0516a449272d2ca82a7a9c88bd453986917445071de8ba76e71623d91e9dcbe5b3327a889123ca1a548ef45c93435019c932f1))
(k 0x264ab25c1e61a9e9caad32c305aa7a9ca6d8f13744d0dd738d678c34e5304ff568ef65a84265ea73a22639156a96a21ac7355baa9))
(b 82
(k 0x714cab4b1044c55622683755a60ac61a72996a10894995a4c93e478e20daad2250d1b6cb1ee2aaf15e1ea7f31c89969ca828579ecdd2d67a15ad31fc4c9ec4fb762aa9)
(b 163
(k 0x254cb284c70958498edd2fc2265a92844a5cad284e543652142c12b4931dca99e84bab489112a9182549b4db32e2aaf)
(b 190
(k 0xa988a5cdd21a54b54bf1425b984568dd5497e6d32c135425a96e4c99685)
(k 0x162659aa611b4a909756a0e848da428c76e97e2b45d2dc851b4a96a8893e48bb94b11c430c35052a4809fa829b73d5799733)))))))))⟩,
⟨(b 119
(b 132
(b 165
(k 0x46c25153ecf5048cb6ae276d7909330538511)
(b 189
(k 0x20e96ba41fe2e88a16f1066a460e819ae84848d0ca182bb4154911f4a52560af520a7d9e23c9da668911eca524c8d1fc9927e42f7)
(b 169
(k 0x2570745c97099af97e7a9fd0b0839ac57385224c8f742d0d454f29f)
(k 0x85bb4f107f8ea0a85a0666bdceb08ebdcf5478794f9c2788475c2f73d5053b4ff171217ba7e759167a9c20f2f718cf53353e788255ef2122ef14348b414ff07))))
(b 142
(b 92
(k 0x44cb5073ac484fd4451252a12ef25ce13ec7d9de85a368fa0ef911f859fa7582ff2155cbe8926d4347dde69c748e83d434b2908d347d213660a4851d3e4da06b4dc745b41c89689c2f7)
(b 76
(k 0x27b050f582a167e9f6699ee1ef210fe8a9c24da3f051517bb4e3a9906b2248e478f713d363f5a649a4427a518f85f9fcee2f91e32814482298ca7f1ac2f16d36a5)
(k 0x7b09b458ca40932a51e4349325083fbbd05449c24d2445092e489121366924489285ef0d4b42f9324b9223ed05448fe0a2bd5330d474a109f48c15ee0fe1e9a4d104d8c63a7916d4a7d)))
(b 122
(k 0x899ebed1d26c4ca3e3c92a8aa9a30a5a255211dcf347c4c92a79a3f0536bd48d142408923ca5a1131f3cd077282260f212425296705204da11f44c2cf3092309b30511f82c1d1aed)
(b 167
(b 92
(k 0x1852236936479123fc2441d4726e16778409e63a66bb4113258381e46d44936958e91ee10918589ebbcfd42cb64c94b4851f4150b83834a547f23ca19e64f63e709ac931340b365529c24ca263ad1)
(b 82
(k 0xed344f509b779da7c9326999a6d1363ecf43b66268a364d84cb4d1f7ac34799624fa4203f4da54f30db3d3fa3e2551f6687f1aca1254f5265a71d)
(k 0xf33ec75484345fa474f54c9fc489c2cd0da3a9e63e9129b01d536f5479a6268c20fa77135daa1)))
(b 102
(k 0x96bccd307713c812a91a799a71b040bb5128f91e07645a3e1b07)
(b 97
(k 0x1323cbccf1225033ec613840fa448fe0a0da9546cf11f53e6491e13e7d384f323d1a236a52547b194f1224ff07)
(k 0x3447b1b4e123c0fd3e5291eed17c335054748f3cdc24752160479415a2415211e5da89)))))))
(b 113
(b 157
(b 91
(k 0x14a652249d08d6d95a5293a2449d4487b2b48d224a52761a590913e92a728914691276844b553b31)
(b 84
(b 131
(k 0x50b45153d54d274891224191aed0774e8fe528a20f38acf51279)
(k 0x40dee878f6418f24e9133b089508f24e9064a8499548719c2f3d8434eaf7104ef2ac9d2dcac52a6203ccb6b6632746713c81448763d8ef0b))
(b 70
(k 0x434914b4ad1e44d02ac45868928495085c3d8676992908f28d1423b9b6648b24a9114550b435253b5129d)
(k 0x1070d1dc8793a2752341cef040a7542469667694b03648f74b4ef2ceb9a8e4e95a40c0e1653))))
(b 167
(b 181
(b 99
(k 0x9e3e8a66983f6b0e18e9def323a85aa6a39a679a9e9188d0442d912418fc6334eb7030708fd1a7c9fa66a1657)
(k 0x1437995a50c5711da1bccd32dcec3293a44a1a4183c922531f441b863ac92622b85320e063ba2f0b))
(b 165
(k 0x1094851d18426e4e90be45313d84bbc476a2a5ab622543649a21da7d474c33449d4dc0c445ca6a84d96d1a41a0e09b3cc0d171ee3ae1)
(k 0xa29f2309c27b0793eb24770c23e9c28b82dcadde29a7c9b131ada5683a2e4da8ed3)))
(b 142
(k 0x7da2c1de163f9a64dbe4e112d88bcc1dd3a2f92b1ecfe7992d424e1414f344936ef)
(b 154
k0
(b 122
(k 0x1df07454f508d2ca62798ee4d92a21efd3eced3cd12c308b26db676885984ed448f69d)
(k 0xfaf30f3468fa3fb44d31841ede6778fe2fa743261e79879a24cf1fcfa69887c0c7b42c4a8b63d9921a29f859f498a1e4493e79bbc42cfe69a2d1b07))))))
(b 111
(b 101
(b 92
(k 0x1e2c3274f90dc4b5867ca1e3dcf94ea0a669da611b4d11e4354d194878c848266a64305216190a6a8448c2c3214d5788a53c881354a518690bdd3aef08177a7645cfb43c5341dee7ca0a7899ee1)
(k 0x70984990997da7a708fe7914c3dd0a3dcf93847f26878a36e136a5c14cfe8293269a1a0ef92bed3ad510a3f8f24c9e282afc4ece14acd742df6cb))
(b 161
(b 157
(k 0x1ecf2fb0fc98a563d87943a3645a347b9fc77)
(b 85
(k 0x41295173a50505341d02829d241a84106865290683a0ad50f189a8e8d9f685836a2d1b9eafc3b876359362365353c1b1dc50a6d430acae1128d284f6f7)
(k 0xbf234cd20c1318da8ea7a862fa0e758220fa34ae0ae9b4145f5fc3ca1)))
(b 143
(k 0x41de30d1ee83a227f3e40fef14589b7ca2e4c9c21058898445e363b936e17bc3c4461a4493650916d3)
(b 167
(k 0x61b4c9d3e50f45c0828d3fb844853b39cd6991c27da9e81a0e85a767c8d130c15b85a34a7034ec4dbe44da643c59a4d854c7e9b3c53b46b861e57)
(k 0x609e31134c9b0fb3c6226a9ed1b32c1f30d33e0e2fd1b234838783ed332d73845c1d0f20c22e064cb9c9b43c2ce1)))))
(b 92
k0
(b 114
(b 122
(k 0x1053d52d09977a7a10530cb62a7ba723ca9a7e9ca44c7da0a6da167e8f32d7a8859fd3d40c87a4305769b443d1342c5322cc60c70f24cf77d93e18440e4287bbc931ec9f45cfec3)
(b 167
(b 180
(k 0x5941bbc6327d1f25ca13e41e5f27392e13e79284c93e8bc99222738ae8b93e7c96c4ad2e6893e2c90664c1c1cefb77a06698794163ef5)
(b 156
(k 0x1ea90a649335cfd20a3ba0ce705331a063f9f2709f67e9ea79)
(k 0xa2c143d3e4831e4f52123e9c24ca3e688e1264833be0a7c9b447e8aada06648b69890624a5347d492127c9fa7936cf43d90273906c3)))
(b 157
(k 0x1266195bf48b36c3fa1a7299a8fa061164c95d0349c2c21d0b484f27ab247a896a9b5112d9d8f274c840da873ccf4c33f8a57d8909b59aef)
(b 102
(k 0x6d8f67d1e43bcfa78b443ecf6c31b63a9264b88f9f50d3dc6c1fc9733d0f3245f3e91f619b610b829ec933bc81242c945e1b07)
(k 0x484d31acfb384cd12d82a1a72c5c989f270b5c1ae72c850a8a8fd689c311)))))
(k 0x354c92149d1b4ed27c993e4e13bce702bc746327cd32988ebb49d3e9f626dde4c86d1fd053edc266bdc1b5de659ca889f28a90a1b49b0a4f73ed3abf)))))),
(b 147
(b 99
(b 165
(k 0x8cbf4f924e969fa94c25010cda2a5a4ba52266db1e4894a5f66cc14319864e83f4f33d2754a8b92e7695315)
(b 173
(k 0x3e547454555f255415170773e8e26191a44814463a1ad5173c8164f3154650d4ea944252782a1a8bbdc4f6127c82ca74c3175178ab6ca913a38a3227a1a3e9b63856e97)
(b 169
(b 93
(k 0x4e4f682be497a2eef12f7ca1282a32db1258ca0693ade9fa168b93f45e1af7)
(k 0x112f715c930634fc5e7b1dc0f2595283dc352553dee22a896d8f907b7bc34db4b5154667e5f0be6d9de8592542d17435ee9f))
(k 0x1da819f27ea4a8ca1b2f23cff0ed82c5c4489eb3abebf857df3394793e4fd2f17ddb0b021a5985cfcbe81a32a7a0a42d3e4351913386c5d0347bdc84a5e7ba0a8993e9f98613f7ca3d094b616ef))))
(b 90
(b 124
(k 0x94be41012aa95f276a2a8bd0439d272d3dc435de7ba028ba5a8a9640f2e78ab6cb7)
(b 154
(k 0x5553b152dd0b3dd35424ed4941071fa867dae96eaaa4a8b95305)
(b 159
(k 0xa1b6e2a7e9f5554957d45c8d3b44162a2aaa4b72122a4f34bcb77e9d22a62a9495905531bf425e7b7ea74e948822f2b15a0697bf5153a498a9eafa0e97c14fb2d)
(b 169
(k 0x1177ea5297a172d0969de1684a025bbe4a082acbd2d4ea2e85953150fd3bcfa2f8ee80aaa7b88a4396f0d0489ed524696e4594a283274a50912979ae26da5f2d454fb05)
(k 0x154809d2978be8ba750508aaa48a82827d1d2f17c8f1fc8b3be5a2741cf512caab0d4154b0b3ccb7)))))
(b 108
(k 0x7da45b66683dc5c36dcecd3edfa61cb50b3dce910b4899a9c92e7bc34ed068bedce798fd4ba029c9db15384262f736cfa1b6791edd685945669c23ec9325c7b0ee610fb6d9ee4b9da859fd2305)
(b 87
(b 104
(k 0xf94f4a11044d3fc7d1c48d0b53c91a2c89a454f9619dcab266389a2559423c8545cf0b334ef2ca0b0d)
(k 0x6523c5f1eced1dc164653e8aa21916eb05f7bb84972dc07973cb491988ca3b9fe8a84ce5ef725c9f4061acd10b769f27990d23d3f45cf37ba02c3))
(b 93
(b 180
(k 0x82bb4d93bd170d9999de2fbdc97404e70ab4587b22cb268a0aa507d2894a4b896aac1c54a3ea2ed10a568a5b054c4452dd391164883eaacaa3c964f6fb)
(b 171
(k 0xbef74541f60afb2dccd30d2d20a76a5b0b)
(b 198
(k 0x2eb34f2468b2db194513dced2ac3f4b27ba0a9125c1f70555a723087d9e49d22db67b8e14152d7692e7d)
(k 0x4ea84ba7b1d4792dc8d30c3b5867599a5296e651f4858f67b9f675a4a3e4eb4951730db68c88a95d1741525464a71fd4a77))))
(k 0x1fd3adb3dc7506da1d0d7d83ec150d669d6933b4a522e75a0a8a89d3acfa2f9fe8584b53afb10d05365220ef2d2dd9a52907295173bce70a582bee1a7b))))))
(b 99
(b 197
(b 165
(k 0x1f688cb42ac14ed2dc973443f5650f9f64f9a315)
(b 153
(b 77
(k 0x43cf5115b5a9653aa7013dc56e1e8aa3286a56fb)
(k 0x15c2b81f2167b9fa752d8fa9f25c8711c7b02d9e53e0ba4e9e4753d4b221c891ed6e5f0933c8fa21b5b7b9d616c8b21c8917c10e4687e6a718584cdfb7b0fda5becf72ee0fd5b9c43e2bc2cf64f))
(b 159
(k 0x2f14e08e89319da49840d4f6b3d93c125b5bed113f6fe6f08d82a06859f624afb2d443e4a7d9eb6b4ac43d6e3cc2c3e5f)
(b 195
(k 0xf67914c57079a796d0f01661aef7d88e8a9bc08648be616619037b9524ba2e669da778f94347b13a2dbbd0b455f65f)
(k 0x10f5fced09e9736cc603e4f1bcf6498f9404fd394ef33493384bf7b0be379275b3d48a9da7790d4549f496026d88938529454db7c9157adac768893b4f52949e4f8f93d427bb44316cbf0b)))))
(b 167
(k 0x9ac2d0f3b5454c476c65170b4ca67e87a9f0d099c5e1a1f7014cd0b9293edf10d2c8de88a9e29e8b2168696e592347dc5ca918c97479054341ed35b79eabfc2d3f2b1c2f3)
(b 182
(k 0x21f034b50d50cf909cb961e6d9be4ba5aff25a519a2f313e879c2809d27c8d1235e73503ecdeff9fa5699a064ba161be75d4d3342c4f51e1e28e974b4fb7993e7b095a1f2d75a16a1a26799c2ef)
(b 192
(b 173
(k 0x2b8df4317c394c68920c17df69724d0b36c2b6fb42cb6538de8b92edf)
(k 0x6f4155340ca7bf4df095addf68199a7a88f27dfb17025df72b47a7ea1a260defb4161eef2566f94ebf82068f95dac8387a270b))
(k 0x3ecef384df435291f286a3282c04eb041be6566f9d70b)))))
(b 87
(b 179
(k 0x10d2ca94ab14d312a42c8fe44a7e809523b53f1312f43cf61652d449da54bac27e7e7aa0a5fa22af9ca96a02ff091228b63887ecb505294ed4e53e2670d4152d21a61aa2aba0687bf5012c9a2df)
(b 159
(k 0x8bb7c7f11e8b18c414b30f3fcf320a7e9de45a7c14ab52248d2c8c681848e0b2b458bf2f)
(k 0x3f50d3d4893ccff1be829ee7f9527290ee10b589926459fe1ef2b3f48b4f94e1befd3dca73fcb2c31fa959e61fa596f92d7f9da256ef3dc5986952cd)))
(b 93
(b 167
(k 0xb5b797ce12941652b3d96a53ccc2de7b92a468c882c942067ba7aca5bade5ac3656fb1169f96a125aca9a9a965055fdbe7fa1f0b)
(b 182
(k 0x13b29c25b0b295fa12d118de4b9edf6df4acc31f62fedf4ccf64b96a4594e395c261bfc2dd6a6d8c64594a0b255116289fa669bcf64e422e7d2cb7d331be819ff0f3cd4eeb)
(k 0x1f30b3ccfd41487384eb14a7790e6199a194db2947ea0a897588594a66a66fd3d47e88bbf50343d4eab9265abac41676bfaae3792efb6fc94ff)))
(b 153
(b 108
(k 0xfe3b05b4f8767b10c9712c6f11cb529c065828df2f489128b)
(k 0x13e3e9fe5b1d6439228696e7b8859f68285e79cbc471bcf725d9a529ec2dd26759c23f8de298eb096bf5d614a597dcbcf7384f6294472dd4e6183acfb979f46f30d1689))
(b 159
(k 0x27c5f24cb522d532f50ca705f1ec8e4588714c5f22cde3f81da4c2a8a6178fe3792d2dd052a4e5164be7b0e548a9c82a2e5e89)
(k 0x284a325c932a49f0549ee5ea19ee12e3d9267f9468916cf72a4bef329c8b)))))))⟩⟩,
⟨⟨(b 82
(b 204
(b 170
(k 0x930a4890d4711350d27ca12446e843b6cad1b45197a227baa42fc6d23e561372f21db64f851515ee1365b3dcbf1c5be7d)
(b 176
(k 0x1450b53750e539beeb50501043b6e226e9961526b37d2d2fe5ef317e53bdcf92566f95a47911849baa0ad2ef)
(k 0x5145cb13e43ccfb8aa1a7ca73012fc2c872868e22297ef704bdbe6ebee2a162f323c77a2e7d9ee9b2b612db03fb6d364f91e499ee44a1a25e7591e6fb6d193dcfa1a69307b968ba498ef7ba6cdb11)))
(b 184
(b 132
(k 0x3ec136fb97b6c9924d41141109b67da06319d607779dad3305)
(k 0x2649b36d050d41f69b6d9ae539f425ea16d874a6c3536a0a44826dbefd285391423ed2f4da0adb3ecb437dfa4c8ba74c3417efd979d23d4d7405113a5f6256f558818cf636cac3f4f397b7e0aa9))
(b 84
(b 176
(k 0xdb4253547cdf6250d44519585493f541053c7dee44835a7ca724dbe1f69f24d9745021c48da2f941658445d7893edb647d2f29dbf2d)
(k 0x136db097bf5be3f4ef29def0d32c2c5be1b44bea2df17ca17e9ae65879ac51f41ceb087448fe49a0e3793e478d6fb6d9a72d))
(b 94
(k 0x4db6c06f7dcbdb6055968badb2260a7baa43edb625f0982a1a3a932cb)
(b 214
(k 0x7aa9b250a93e5b66ba327492f2468b9baa93e51b7ecb4265a6778f73bdf6749fb0d)
(k 0x397dc44cb6dcb47ac3426deaa0a6a1fb050fd7d9a6828f74d932f54e61a889f226ccb24cfd1d67d9424c80aa3c872660aa94340e97dc455286d965a55))))))
(b 163
(b 99
(k 0x43a5cf706d2b9132f0fc3e8c6388b636a7c45e7aa785a9dc638f9ff0108bb75b625a1cb6c939797e80bcc3be4a809fa9797e32912368fd46d113dcf54e5093e9327f)
(b 169
(k 0xf350a1c7b2b445d5a8f83ecb5e680a5c1bc8e50a024055a36a4c0c69124c5b21d4254a7c47ca63e8ee839e6758991dceb4e4a924512115189c55a7f)
(k 0xad29c5f2847d2649127cf308f94de61ee896e915568629c47d27ca90db54a447992e92a5e7ba267a7f)))
(b 145
(b 99
(k 0x10d3cd03454f545ce90df3e8da388f61baed37ca74892f1fcd33cd13050f36fa36fd14e23eed2265ea1a228dc041c64a82a9a48aa254882a44891b47d1bafd9e87e9f4751ec7f4061af7)
(b 90
(k 0x11543942488ee378798ec6b4986f9bc96bccdd53c143750eb11f2829ba889e6749ee1ca7cc05170b6f718cf353962d31153daa248a7a20adb374d31113dda66ebe537539627f)
(k 0x454da3d9fc873147137cb11dca706b829d6379be698ee62a449306e9b687828de4f9ee388eea1)))
(b 64
(b 208
(b 176
(b 98
(k 0x11e732a4ad0a92f9ece50549ca5f1fcf3bca2a6aa246d36cf5)
(b 102
(k 0x1ac6537a3c1ad26319f40ee2f16d0731926891c41ba61658be4b8923cc77374eb23d12109b687)
(k 0x8f03d95d36378fe5891e7136ca906d8c4f60c6cb124e543536308439fcdf47c8f4b8fd4bcd5124d347d2689)))
(b 180
(k 0x47b2d398bbecd73fd1110758a2e4da7a184a11f4891133d4565efd112e907e9d536029ac8e24d8822c9d51e4987eb947f34d513bd1224c3ec9b3aa3c895083aa6c545367f1516987b7da3d32f7)
(k 0xdb7d9ea7fa0e8c9d21624caa49b2dc20efb4f65641d114bdbe7d7ecb4949ea1434be667dc5c95c1d034ecff1371b7e9aee51559e9b6659ea6b9d315)))
(b 199
(b 93
(b 167
(k 0x20e8da2e88932e516f054d44bdfa2732f3ed4b4f426eee7ed45113a8a8b4c9b4bd330d)
(k 0x5a9f68b9de799fe971a71b12d7eb74435627d9ca7cc1c1ae0288926589de8b886aaab13952945dfb2f1f24b8dd284b13ccf94451b9586aa249106b6a9ea49a859705))
(b 99
(k 0x7e7d10d7b9d44b9ee7f0d32b9e68285e498dc8f9e6634042650186a3277a2e74d443ddbe79a2a47cdf3de02b50dd434ff97a2e72a363960220a6fcbd1b3dde6fd)
(k 0x20add3f47b9dcdf34c2b8e65686ea770534d012c50ea104f3ccf6368e625aa93f96e72a642b8fe1bb052c51b3fc7b7995a80897c1c82bccdd2c4ff37d015aa5c4152f799be5687bcec6b698fe93)))
(k 0x3dd36589ea83ce4ff46ce93f5350eb3cd2b37d077e9ff2d13694a02889fe589d2779fa222acbdcfd9ec344c9fa77a367f895a3cdf23e9d9be95bcc993fce91126f93236bae5a1ac930d691265eb05)))
(b 199
(b 55
(b 99
(b 167
(k 0x11e752d5250992265221a751dc7148838a3cfa3f1b42c5a680d1c4665e5ba7a2447b1d61a2dd0d1d4fa369641f56e3f85a549e6728dafd)
(k 0x1f509465176dbcc8f34d27434ff394df444e907ec5e5a889f21fc7d82bbc0ea97449224c9be3686f96c7aa0a72a5ce301))
(b 141
(k 0x8753c04f53fd2b3ccdf08f5094ef7)
(b 113
(k 0x6e9e650a449325c6f9e60753dc35ee809de8f)
(b 85
(k 0x22ef73bd09445010574491e4c88f374f748a0305089569e62f98a3b91e36cf76e9272f)
(k 0xd68f4041854e4c92e5091ef3097449324894256a0225ca10ccf71f51e224a116a1f8ee3da5c3ddba3d8d68f979c493)))))
(b 94
(k 0xd318cb52c5050ee5712f414c66b24c7ca2a74a1a8290d37dfa9b0f786a2a289ea465fa6da0a7f)
(b 99
(k 0x1154b9d46d111434f99496e369963f62a82a7a710869d6529ea2a1fb3d454da89088c05f27aa328aa1a2c4492860a0fef73ccdf7e9b67d)
(b 102
(k 0x3b8ea93162871c414d622e896498ee31a5c2c4ea388d68f)
(k 0xfe7d12972a7a7145463414b124c1c9620fa7b388c6358a22c8da8f11e3886b23da6588104c7294547d2c52e18cdd2a41e705a2a2aa72c4fe89)))))
(b 84
(k 0x47a7a7121a7ba5288a2a5f9ea9b1ea6bb4c06224a6ce227cc24984397c2110723924bf0e51226c9f1bc9318d4305)
(k 0x86a6dee77905093ace9444fd414445124b5fa308e21114bcf716a246d1c60a86cf47b83cce241829ca849fb2907aaa62e8fa06839fe1124c8db05799d315))))))),
(b 134
(b 112
(b 160
(k 0x4f51f46cf345d4d44caaa7b1508b9de7a22c250708aa08b28dc342670d839ae74cb42af2986a3ea1a9a8d9be96a0e0ef2f365071574ccf26ca3e84d3456d3397a3e7ba2cfb05)
(b 167
(k 0x592dce9365454441be791c52f2a6724eaa20e91a2c89da364e9b299d44879164ec249d8e2b8a3e888fa55ce63211e7d274d925d6f0d5a4233691e4613e88b8495305)
(k 0x6fa1ab72824e953154141bf113a65aff4242230f274a98aa12f312e2be9db7c97889d243ce942cdf444a509b80a226f9c61be8385ce61a1be9692e5697437d364ba749c94aaaa1e6fc344baa62af1)))
(b 100
(k 0x1fa7bc947d3b43c9ce8e9ee6096e86a4b1f02292a86bde12749ce3f4c13c4e9284890e93fab62a5bb7499079839c678a1273a16749ba928286366f0e9879fe83a2edd42c8b18415b1737c95fb2d)
(k 0x11512d5ba2a8511a3e966ed12d3ea2a60a0a7291f04bc163e3ba12f73fca522515428612ccbb234525ee20a793660e7d22ddaa322e91)))
(b 114
(b 112
(b 153
(k 0x4dbdcaba36a29ef05365113450f3c49c9e2969ce879d282c2c809e28890574a82739eb15)
(b 97
(k 0xd65d144732948b1dc728a232a5a8289a9903a0e92e8c4f539cf78680e61a4d72a14788f742485445ca748495e241265ea9683190c4922e0a8d0ca268774a4c23f8d60ff24a2d1f194ae7d)
(b 167
(b 81
(k 0x12915c9907946926519163d5325f05d2161a468f27aa4a88932a511a9991e519168593251)
(k 0xc28f047c36667f2643946e358e54343751c2fc7ca93fa170702ccce1a7ab6446a0a21e9b7288fc5cd942c9b91e469b29d91682a0f334261a57))
(b 160
(k 0x5721299a629aa7a8a8a521e53014b4e92668ba363ba1e4582fccd0f22e0e1163bd5d174f547455299793305)
(b 104
(k 0x8abc4f30eef52341ddeb053a447e227ab9410b39729fe85a0a8387721d0742de27387955c874dd1542d07365eb0d)
(k 0x21d012fd173cd050a39fe0283a2e798f38297c394ae10172a6d0543a0e0ff333c485171789ea97a0a872661aad))))))
(b 136
(b 167
(b 189
(k 0x8b07d5198e772445737c15cfa488c23c98e45a5c908a2cf62245a726f93294a4a277214e5457296e20a7d2661a7f)
(k 0x771fcdf252869be8b0c2ca61a859fa99494415529eb743ea1672a1a077a1b94a94dcff15c5bd5fa2a430d9989739c6137c6ca2e9b9be7f28e7b11))
(k 0x71c5485a36929326e8871fe22f145ced0a38fa5e9d9326fa2e869c70513942454c54994948892f0d7893942421e613f83fa96731172830a6a8da5e9cc7dda6fc0487a5a7294a21e7d4462afd))
(b 130
(b 91
(k 0xf31f1ee20aed0971dbde3e9da1ae54550b4452d0ed8392e968874cc9738cd94b65e858296bb011ed2d086bdce98fa52ed2ba3441c567b87b1d47938cd942e5ea9)
(k 0x20aed3d501085869527a96ef71e27ba0b111d280a2a9ea167f9e684a5a7693304690d0eed2b5013fcf724276a6674a5e0add))
(b 103
(k 0x969227d1056ea5a3fd07375113ea1b1526438e0e889fe7aa2e82882a1a7ac84797b9051840bb28c14fa79264f122cd7769b31f)
(k 0x22c79444249ea7b9f45f9da7a9ee61264435ee6f9ea7291f3dd293a5da91)))))
(b 104
(b 189
(b 112
(b 90
(b 180
(k 0x6f97d0713ce73e480b64319a2a2a6e42d016c9be7f06e379162f8e63950a5a60a151809c68b28c4f1cc8d0e69d2c9dc5a60278a0a87)
(k 0x415da7d3e57d20a15d41415f273a1688cf42aad94f5f22025788a0ae5))
(k 0x12e438f22fc349d1f44c8e23ca7a1cd1a3e8749e471164f74e9dc4e98e0ae3fc343f90d4ed34e24c8792745d234712f8354eef14e4f5858389fc1ddca792349d0159e4ee59265f29b))
(b 123
(k 0x89264132770f61a2e8dd439e443234434de7a9b243a14264853b9114391aa30d62e91a910e3404f53dcee6ca7424479358ca388fa1ee6b38c9d1c6f517ce73e4ee97)
(b 136
k0
(b 94
k0
(b 120
(b 100
(k 0x1ea4125c6f1a47108b179644c8e2348f52c97c908823ca32464b2389321e47b9650b1c5ea77)
(k 0xed0ed3d4fa468b2a30f945845bd4f93c8e2d508b5491a4b883a027f9ee2f3d49908b46c74ee7c92ac7))
(k 0x11654b54850a0be4898aa3a7b9d273a74e5))))))
(b 184
(b 112
(b 180
(k 0x7ac2d174bd39404389f22c9ae769ea8b9cf41202769f248ca42d27131c51a08f2e9)
(k 0x1367903fa6c573c8b24145922c1dcdfa0cf487449f4911c41e57e1888a268ba488e24483bbc4d7077389ea449da7cc04ffa08f33fcf939d079487922471749be9d))
(b 147
(k 0x2a45d2545934444a2c60a14a325c3a61a5d92e1755279244bf060bf4e93b95a3790e0ae6917459104875f92e9d)
(k 0xbf0772b4f25f86ab7cbf21e768b3041e55a3e90a63c450d06ca8c8b8e92e9ea1a4882ecf27708943827d1cee4b882bf2b53af9)))
(b 112
(k 0x4e54da0a0af9555113451949492a741b3057c9bf3d0597ca3668a32829eae5087344f799a968d836636f7a884cc5cd941dea45cd94f4f10797a8b268a0d199c9bf0d)
(k 0x41da27f214d5264f53e4df2fcd92ec2ee767ca7491))))
(b 179
(b 94
(k 0x949d28917d474150745c2247e83a2e4f821b3741bc54f27cae1179c9ea83c35053951ef71154e5513a61a96a0adf)
(k 0x31c7ba75153d4d51e4851f4df2643f9010e980a0a78a8f0f4384369ef73fd0f8b823e7278a2451df286bdcf56c84f6370d4b5254151543dbeaf))
(b 112
(k 0x202ed0e980a0b0f101b19c6a6a0b471e65692f76c5c13a8953602d9097bc46f4a4bf43dc6889d2828fa13d2083a5d224a91f6029711b7693a91a1e7f9e2df)
(k 0x31c0fa955f9569745cdf3641f5b2912141f4971dc4bbe57e5688b9ecad6e9be9d))))))⟩,
⟨(b 102
(b 75
(b 196
(b 153
(k 0x8bbf4ef57cfb42c43656a59fa759f67f8a5c5e1705)
(k 0x8f28c2a54f82bb45107a20a531dcfa3c884bec793b4f520552db0f2338aa7fa9ead22e3ba867f9524354b50d4f12266aa4ff82b2c1fed32299a4085f98449319227b))
(b 209
(b 94
(k 0x10553418ca5828a26daa495105909dacb1153b60a71c752510557a42768f6e5)
(k 0x873b4550dc772a4990949519ca30f4491ec814240f63a52871a05522a99a7907d308f23d99a2a9be52abc1be6956a4a3e8f67694ac3))
(b 170
(k 0xaf95b94df30d250df7da127a9b70d2131d)
(b 222
(k 0xf6631e5392942562ac337c4d091454f5829c6a91214895a7a9dae54942459a8a840c549171890a451528e0b1d)
(k 0x272c34944e5868aaa27ac34ed0e38a9da48c74455228e9da72c147a9528a9da22cdf1eced619453ed39545254a59791)))))
(b 70
(b 196
(k 0x6312d171bd293f445dbe8eb4c5791e4894631b8c95a168e9de6d9c6b108f21d591dc8b2a8f50ef18d968ed6521584fd4888ed262a94843bad4f15cb128c7b0ee6f9ea9498cfb05)
(b 176
(k 0x2363d9ab456048e9aab0c84514aa37cfaf529285ac28e9d699bb494831c747b37cfa4755265a2315)
(k 0x37d866d89a54c54cb515253a4fd3b50d07d59602869b6495faf521a90a7265a22849c68e9dae5)))
(b 65
(b 81
(k 0x256587a7908b5191e551ec7d10c30e3a6592415476259161e8f61ecfa58abc1c5ca299da6d86a3d8b11ecfa28e2ac14f118ce948478b359691)
(b 180
(k 0x5528c7904a388c3408f28f0339543a2995ead)
(b 171
(k 0xa52b4ed414db1daa3b2c8f3f4569ea489dae50ed38e2a61a06489fa12a5f51c743daba3ea360bea3828de335972d)
(k 0x7b2563e98696896c154376a3aa399439656699862f830e5a8f328faa383a3eca71f))))
(k 0xde8b25c5f1ec63))))
(b 132
(b 176
(b 94
(b 196
(k 0xef49265213ecdb3acf53cd292c68edc41ddde11e388547b24c63859f68ea5279d641dcdf4c692b8a1a7a877c2cdf3aeb28ea527d9495669e69)
(k 0x5644cc8f58e9298bb4eb52cfb085c7eb2a6a4af517598b0ac0a6aa6a32b6c55290359b6ae0eeed3ec29bce8f21))
(b 112
(k 0x972a499164a5354491f6769ea96a162c9f5294543a5413e9b64ca166682bd065a79a2a79)
(k 0x2654947d2d504fb3cd210698f828e2a7907f34a42614c976ed132d523e208923096e5d8e21dc5163e478f2809a4a34a88f9e4594054af5)))
(b 134
(b 94
(k 0x14cde951178a9d2768ef96a3a869ca6d9ac2c9d22aa5a6d8da8f01dbc4ff8b8de9496a0da72c85d277)
(k 0x59498da3f90e4fabc36aa47728c9711730919534ed24c282798bc5529368889c23caa31706d568b2934652957a64bb29a01dde3678ba532d1e31547525708545e284c5cef42d214951d3c9d295))
(b 120
(k 0x70c5ca6a1715474934a484842cee798aa3aa52dced3a40ee518a9da29b0977ab2495d27aa521d2ed495152953585a3a91)
(b 169
(k 0xf18a9bd293a55344424525529d28aa5b0b)
(b 190
(k 0x216915656536d2f475114a5091ea749ca769e69497e4c8799b7153b51d444e93f91561cf53a4e53cce3471eb2d)
(k 0x21277bd4e1394ed3acf30a75297e49a6f010ee6d95a8ba3ef121688a4a72a3a117789e6778aa1a71))))))
(b 112
(b 108
(b 70
(k 0x1d27ac55094450d3f48ab44719fae50bf859326f858c2e224d4ad1b5fa76cb4768f62a8634899a8a93305)
(k 0xfa9f21d0522d150f63f8ca105a3b84da9914482831c14871bc4b3f9c65893e09f3ec146f1445523ce3359e40a6db318de20adf18d4d22c29f0545e5aa69da28b6cd691))
(b 93
(b 84
(k 0x18c58858c2cc66f90503b18e56b142ce93d98436dd24ba727687b36d0b82836c76ff164e342c8b5895c1d8a6218be3da4ca5)
(b 76
(k 0xd7514c9944d104511840fdca7ca0a7ea5a710ae498775299a59)
(k 0x593d8d6268ee134c29903dac65a0359dcca2ca946125ced72a44c30b207b3fac4932b4ed61a0a7912e1e9be96858cac974e5ca1de029ed865b95a71)))
(k 0x7fb0cdf43526439e420a6b439c47725c0a687309161c4353d87b1c55721a7922cd615c6b38cee99)))
(b 122
(b 108
(b 160
(k 0x22d0b3fcbc2948b368f2bb035a7cf2349332108b2a902309322046d1548b2662b05)
(k 0x51a94da2a9ca9c8a31f53937cfd034cc6175196bd51d06d3be5a88a6a6d94a9087f8e8d671b0c7aa3a528458c4813d4e33c8a3c2d2b4bd11405051a4f3474db15))
(k 0x454993b4f54b4e51fc2428eaa2aea72409b5da6aa5a7aaec3d52e528da7d))
(b 142
(b 108
(k 0x1fadf344a520437e027aa2e889c7150409fd5a4996245cef6f8df2d1d63c9020fee145ce3778b130dfb1d)
(k 0xa22a9a4651fa3da441a63ab730c28e3a28a949720a4350526a5a3ed6e1e9c661825528fead0272ff8ac75054087a48aec24c7b47922a3a720ee914552e41491475156f822a695d8c54a7d))
(b 108
k0
(b 97
(b 96
(k 0x2dc3d3447d3d4690e1268faa696e829ca610ff8aa5a0727715c6f0fcdf3e99a790389c67fc04e51e8ae05894ca2611bcfa910693b87e388c61fe630ed1e41515384cd6f8911c4a51a4cd12ca66d)
(b 120
(k 0x27253451194da811156f8fa22a818e9fa7aa5a7907b3b87a0a2770cc4b534da4f8c691)
(k 0x1c681082bd49a328fa16a1c91ce536a6436a94cd2c418ce5408ee016613e87b0e2319c6573343336a442681e62a4d2dc097057f9c66d33532ad)))
(b 96
(k 0x1c4e10ff8b9e4d14141f522849ea68874c55865bb6c1ca3a709a2618e2489caa51051862a70a3a1f5220f31547586df)
(k 0x1da4d082bb4fa969b672a44c32ec3e81e986729a42b85a3587a912ec7d47a94b7))))))))),
(b 101
(b 99
(k 0x752849ea12a89a29136499015bc5221e2fd3f9a35f06343cfd344d94894a468b25b28af52b41fa59619222082ecf4fe7a82cb0c45194411f4d679)
(b 75
(b 169
(k 0x13950c92a2f4b56d2f131a89579c9a30b11e3f9223e93a46cac57539545b2a29e26888d5682c9fd3b3b)
(k 0x14f47c7d37e7a2573d42d4b979fc05b2ccf6362a259a5ab29ca0a8d2a6a7a0eb2a469794f859ae78a761ae793c63ed3))
(b 83
(k 0x3644adb278a86878f256bec9d10c0de565bcfb8ba0e87ac46182ccf566398611e55a4893a7f)
(b 67
(k 0x3c55a41a3457414632c44334c4690631b644ed5a85a869791b4ed067f0d31fc413449d5688d4792232942319620e505235072b)
(k 0xf2b912f7aa36834ac4e616ada765688f20a699f64ea8cdf9592c2b453e2eaf8538fa1e3e9fc639e91f6981660ea32563fab5f6f1)))))
(b 99
(b 66
(b 181
(k 0x30d1e78bbc1fc9d778fc3e4fe2189e7b27a97a6a9999a82878d5e5257c9d3e4c3ac95cb5a7297a6a94a66b1)
(b 189
(k 0x9e95cb528c79274730f25a9123a93a6f1ec13a09515033d6de4cdf69c87c9bc430861b95eae8f11b9e9ea9a857998f67193c4e9725b932378ea0aeab264751bed23d83aa3cb93e56342ea27f)
(b 197
(k 0x15c53df6abade6f3651b2d42def9999f64e856e6aa7ccc9daba3c7b13d53d726b9454ccd11f9be344f67f)
(b 141
(k 0x546cb33425294e50b36488c6cfb046666fb3d6ca0751f9bcb1ab8ae6c9f242e074f)
(b 213
(k 0xb6f17d8f32b13c465f6a5a7294879276a31746c4ea5225285ab2a6becd995a3691945274ed424d13651b4e62e8f12bb2a36819be3784ecadde1897dcad3d46d294e62e7f)
(k 0x78cacfb28699aa31736416958cce2e7aa069ca5291a364e9b27d899cad1b14599a7a6fa731748ebe8f))))))
(b 92
(k 0x579989e4ec64991e4ad2dc11e27ade663c8aa89)
(b 170
(k 0x4cd5f3da3cef46c515f691895becf18b9b227a162cafb99a374f13d84a36253573e53d998efa2cbc949f29eab64f52f4c5df0f)
(b 79
(k 0x5156f170ef478ea58aae818c62b88bb449d2247918cde99d3c224b12de2e2b8c64cb4c1bcea1c67b3c46f5b8f23b855cea3f3d40fe9e2b82bd95e2e331c7c779ae8b93a16c9d588f656a670f)
(k 0x216589dc5d13a6f0d6631fc21e630e8aa4e94f565a2669ea751a23a8aa3f9f29905556a663a9a23e93a8282d9d46512529163335b83ad45451253d2450922a2430c8a729ea3f93a3a9111f5a279)))))
(b 111
(b 85
(k 0x97234891e47b1bc1ec6f44a74b92cc10b173d829954f137a84114f6379a28296650837a74551145d234f2a5)
(k 0x8d1b9ec971d4851173c4ae276573d96a4bc3ce3035a352f38cf61f92ee707920dae0374c94a832b8d74bb4c19af15094a3c87d9e52f4a4cd4c8991e51a12f309548d294134c2cd1e53a6f))
(b 93
(b 66
(b 75
(k 0xc6a3114431e4d914af54bc5b069d5e56a7a4694a3e97c1c16e992d4aa31ccc258ae5aa74e3)
(k 0x8d46c5b144a518cd32b685a2e1b28d3ec63334d39592cb138c0ea4b518863f8d1295c6b914a5c88673a1e6c8fe419ec0fd626681fa646f2a972b5))
(b 71
(k 0x1ea2d95656a30534b8fe6c9ec4311f3d84adb35f519ad0b43c3d63e0871f4ed5f48d191eb572a897bed1f39da20d72f62d5f1713f8d71f59c55b4d379985b23e7f34e1ec1)
(b 116
(k 0x5b07b669623f8a89ea9c9d4aaa12d46b0c12a8d61ca0a379a6668e6ab0731bc6b4c4aa9491a99)
(b 81
(b 123
(k 0x11f04b4c8ea9e9fd050ae37a5ed304355ac43ca3445d1fa9a6e2c5de7d9ea266b13edfa157333d46b4f53797a0a55)
(k 0x4be1c0d4ed1b1fd0b16ca30ac4b0b11bc76b51cc2e47b1bc752a826c659a719ac8d))
(k 0x9b95cb945cb109929443225825c9142e5fa97956378ea132574bda620a991d4229bd1b2ac7b719de07550b04508f2308a27b2d562d1)))))
(b 97
(b 71
(k 0x20eafbc4b538d2b17c2ab9c5ac3c6f0e33b912358a651c7c958531ac834acf66bab72f)
(b 116
(k 0x7f0cca44134ce320c7b1063d8d6552340f6e7285c6174fe469122fa0a879a6379f44bc7d3d906cd)
(k 0x7f3d97225ec11f4ded108d1ee5e3a9323793a09d8c9ed9a69897b9c5dcf6132f5414756099b1f719dcd7)))
(b 103
(k 0x7f34c9d3d4358f622ed31ecbe6690f2b85ac3d621d4419121792cab09d4495cf522e7b2c4fe59095b4c57afa3e7a9073bd1f07acadb2a2a3e47de35f3450f3f962630aa6996214a7f3349934d3a77)
(b 113
(k 0x114591e43c86e218fe55a0c5b1bc7d2343e92f43cee3c9a6379a207f0f39cd11bcd341a44730e317c6f41873b450f3d92f1ed173fa840a56090c5b1bcee055218de772dcf6698e69d)
(b 102
k0
(b 115
(k 0x4c97c4f39c6f33439dc6832742b8de11f3798ccd0aa42cbc8343d4a3ec37b350f42d3a770577e8de9780fd134f10f47cc6f11e4df1ed4a5b85bcbd327f)
(k 0x894bc4f0f6268d62289e25e433c4d13ba64b7))))))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 167
(b 85
(b 77
(b 180
(k 0x256f5425114854b46cf94a441e3a94c0c40e9eb79a73b2f68d9f2a5a0640e772f)
(k 0x1034ed2f46488a0697a2f4346c2c8f2928d33113d8ea527ea22424e14be4a8914b70a22df0495bf4f81a2e77a229b))
(b 63
(b 168
(k 0x34d2152d2951d49081509aaa88f32f)
(k 0xa2c36ee9da4c46d42879a6658f2570465028d769fa7a9f619a40c264a9091b4ed37142658f33d48456e364dcbe1aef040c961223a754de1e90b84b7a1e1a2792dc8d4648192a3652d5f4861b11))
(k 0x40d094645b25cd50f12b9023dc3c9300d37d9ec750d02267b4f8e8818696c836a87dc35034951d23ae1485116583dc349337c770cd424951d444f943415d4a0bd0d3d93619bbcf245)))
(b 157
(k 0x21a958966737c5b3bcc112b3389e7c9ec9786fcf531436367da4e21a6749e566f1f225f0d475254a606e3)
(b 77
(b 175
(k 0x1579d94c3ee6e8d87e33cbd2738cdf19a7d91d3b50d44886cedbe13d6fc750d4ac3398650c94f94bd374f)
(k 0x1191c284a427ca5e6d4450d08dbe65e4352b7d99a69a2e22efb37cd34be965b09b779c2f504c99b25475c27ca5f27))
(b 101
(k 0xa5c449924a4c911709c4d33e426273708927c83edde709ac88a4294a1293a62a893170984b68d)
(k 0x5349c0cef3e47b0f61c25b3349b2b82da6e064ba4f0f097c36962b9325dc5f38c1053b418e6468a64d95ca125e06d3)))))
(b 157
(b 161
(k 0x8d08e3fa9a468691e47123455408ee0f27f1dc67529ec2361246d0b44cee27a9591ca5155213392c4be12a3a06a7a0e25e2aa070d445f61f789426266f)
(b 155
(k 0x3ec495f6858932641e51286a5e8a9bd0b7ecb45dd26a394a1f8fd37c0c7ea2a5084c9e4a13f61a92837a4b2f4a4a54759ef9)
(k 0x1ecee86c6c4b516338fe52811df667131338fe5337c77103469aa6fa2d270b)))
(b 132
(b 161
(b 85
(k 0x3cc2497a068393d40cfb3d61a8110341d134bca64bd36a78a6e3d6b13b7da068bd0d071097dcbe1a6f)
(k 0xde4fbec9b29412e1283a16879b49d89dd3d1338cde1fa1e52c0c205f6528425374f4bcdef5))
(k 0x88bec7b24c22efb3c50d37a22839dad740c0f6f13d4be4fc2c41e1a0accbe5a8c9bc99037cbd9a4c94aa6c55f685a3a0eb510eae1454a542deae3))
(b 142
(b 161
(b 85
(k 0x3f5112acf9022a24712d906a52346913d84a5ab5a0e8d9ea27b438e9f28104954a5b449be2128997a367c9366f)
(k 0xf946a7c9b4243e61e4f4fb4f87ca34fb379b42f8de97a4a4d9f633c0c256fb4bcdef5))
(k 0xfe132f53e50397a4c69a223f9327ca7c7a8fe459f621af54bceb37d261f3273d47f4fc2c0ff111119e9f70d789274b5fa97a3a4bd1d46c6f41df20ff0b45c9b3edead7))
(b 102
(b 77
(k 0x25e9b7cb8cf13351715597a7e699ae8ba1afd0a8c35033d4fd3acfeef0cd968a61c66bcb4ef8690338d9f07096bedaeaf87db7cef97a0711)
(k 0xae97c44e324cef13c1ae8b2b8368ba0609b4595d110cdde41d4f10d7ca2285a0e769ea75cbd17499fcd3))
(b 97
(k 0x21af124d1d4bcfd1267c8869f26915515378821f89670b8c1fde212f8abe4fd6ba0711)
(k 0x6b35c40c7537b8c2f8de8b3bc4bc9f77a2e78a968596c6b9f2778e13b4878ba528f2ef3e4a605a7919e693843845a2d9da34a24de7f)))))))
(b 116
(b 102
(b 99
(b 167
(k 0x3fc44f547d0d19c23e063d93d475253fbbc1ec8a3fbe47ca1a7e9ea103279245b1145d3d64a6f)
(k 0x8ebd4f324a7a87f37c4f36e1a87bbc1a51e7ea528792ef9103299de11b2594cfe08977c948f37cdf11))
(k 0x3da2c8712d88a2444bdc718c2438f67c9921cee3325161a455335113f4de9712d7e9f2444f941cfb40d251f2f78f88dbe4db13d7199285b9c185862a9eaf73361a6790b434f3344f53ddbe93))
(b 92
(b 167
(k 0x4456913d12622b0ad2d14c437a1a309335101bd2e4fa261a7ca3a0ff0d4c8e32112e2c90206d149a53611e6944c243e53605947a6c9f8e926e1)
(k 0x22427d0d224e1419164792f070df389fa909824ba1244b9c9b))
(b 97
(k 0x136f907c9a612869ea7393230d34fd071b9dfa7a9f2206691044198420a64897bc9424902238fe2693220840a6caa308fd494891251d4359b11)
(k 0x889c4fd1550d0f56fa1a7c982444f91c4412250d184484c23f911545293890266c95ee83))))
(b 122
(k 0x4451334cc125cfb1fa7c9ce78a16779f72d0831dcfeed38c1f2d34185292ef93ecee4a8fd3ece33ec541f53d7e8fd96a8a294f97683e4baa55450f25ccb3b62a9b)
(k 0xfa41a6c9f1b4e711d7c8da21a3e91e7f1f23d8da9b265eed52941af157d9e276a1a81903265ee213173dd1d4450339ddecb)))),
(b 107
(b 153
(k 0x81a8b2543d0d4e42f4b1164d33e8e3153441c49d9e9fe2dcf13fc9d668ca8a9661c5050617ea0a779e33d34d133e9e72d)
(b 181
(k 0x136c13e4f125cef18305564274f27f9363283f8c24e91aeb3859e79ac4cd0ff8591579a2e729e2d3)
(b 146
(k 0x3fe86d93c427a797ca0b1f33d0b07d8283cbe4eb33e7a4e99b0107d81a3ef3)
(k 0xf13fcbd1d68fa26ef1051851a4c8ca4293a4d88d3849d1347d38a5c2747d394593cccd234d33c8c32350d394d303bb9483809de69ce4e2a5))))
(b 97
(b 78
(b 185
(k 0x1eddf3d534f106b9b4fab6aab15234959e2e1394396026b9de7dce49e8fa949366799a358fb4f46d4a4f72d)
(k 0x3fcf34ad13314d337d1f43d393849f33438477609370112560a5a4d99a99a3eef0f682905609e24d916d7))
(b 70
(k 0x3bcfd3e45c91a47a2631962679a6ff0cd419621aeff1b51e3cd8a3b9ec6b0f3234cd8b9de5ca0231a3e899a6f10fb809ae778fd589a6c1)
(k 0x1f69321cd3334ef2a46306d35c871f47b2b92631a34136d736aac3106242a5a1af2972a2a66a7a289524e8b13bc872e4d73ea842ccca1f6ad2a49d395c2698aa99)))
(b 87
(b 161
(k 0x99be54d11a6696f2512ba6ab675a6646c14a92170d27237a2e2b52b828791c46158886b154b3d0b17591a38936828615982c49d13b150b9e86fc1517364b142d9b2d)
(b 173
(k 0x60c5c4699e589fa85a94cd35cbd09e9fe2a928c24699a82b6c21e266691a3bab413b7ecf5058a9a2df)
(b 185
(k 0x1d6b7305393fce5504e1594f10bd43487789e6cd0df7f8f64d93a6da12818ff3cde256b5c4f6669287fb7cb14cceb0f2309b22d6616fcf65a2f33d554a91362afd)
(b 179
(k 0x1677ca5667c3d033fc27ef93acf67887cce4f13854ad9051e76af830d1d632d7ea7270828f3d49cb50f789d2df)
(k 0xff43cf34148744cd30fd3d9f28999a7486ca950f37dfe12d7eb7cf334e76b10ff44cf68187fc54e16f9a64a61e82882c552943de6d7)))))
(b 77
(b 111
(b 169
(k 0x1bf3f19f1743d13315373bc9fa2e8787fa4e6e3fb5c1aedf969f29295268a1a3ba6e406873b)
(k 0x26e937fae50f0ff6f9d2759824d886b151352de31708d60a563052b89a1eef10994a2a37d9a9c860d0ccf26c4db7e7a9b856dca86a7b398989baf69701))
(b 153
(k 0xfa712648d2c4f6c524c8b07d3d97245a845c90e4eaa40b12cbf53a359268090145cf16784eb6c9345dae9b)
(b 181
(k 0x7da6e2ef347d370f126e028ba569db3c873bc2c50ebaab2468ee6b9dec1)
(b 146
(k 0x3eb04cf1dc8b9e6b13bc1f49d50bec8d3344e84eb3cd73bcf2799329b)
(k 0xef4d9e4a9bad3b0ef4d838a7d0d629524e97a0d74db64f321cdb2b4043c6025883bc5cef33c8b629723648745cb123582a5)))))
(b 207
(b 57
(k 0xdf2b410546ab5824f9be4dc046f942439823fd0122c7f2355ab904b3050e38845c04f13fd0f56936d704c9ac7f5c9ae10550bfc56b050e4dc5c1e5364693a458736f8e2b1)
(b 47
(k 0x1f680bc4b13bcd72e41fd3e7790e6b0a57d96246831a94611946d34d0e35b046d8da3f8c28b8b21dec13b89927c87404d6ad0c17d9e620aad778ee1f47f1548d8b83bcc2c5274a93cd627b)
(b 104
(k 0x6f9f69f1f6b91ec1e2ad62bbd1721cb106c98c4b1ae025c91a62821a39aaa72fb2c49d2343ca129c91b3d779a6c1)
(b 83
(k 0x43d7cf347d3751c7715cbd27cb130456982588eeef06b5c8ee4d98317)
(k 0x1173bcf334c30505809e68b8cf2e4d77d9de26c591dc6158b6c259625ca0a4ca2e7790e6bb7c6b835b7c9f10e3fb5df60fed71dc9f26c6b80823582571addead)))))
(b 83
k0
(b 217
(b 57
(b 111
(k 0x11a8b8ee4f8aeb926c8b1ac45d05609a687a5685a1c0fb969646b45cd33c90a93)
(k 0x12d9da2ef33e4eb3a50b0ff22c9b6b93e0f29b3048722d630f24c79a068799e8f9f6415fe85b6c285724d93a4c9ae4b48d194851ac85936959fe829f526df))
(k 0x23d9efb2348718cad314770d32c51e549d63b95a62a2c3edae52a027780ee878b95c63404b91851a3a4fb404ef58b0410e55569a61e6b944ccd34d4a13b5cbecd33bdbe6b))
(k 0x5cbcce93ac31946459ae4dc3c9311775a8e9fa6e8590e95a1e79b6c3c62e7f97a9b9a687ab409f2648d7fa16615c9366b99e2e4872c51610a6117c30a2a9690e7d21a8a8469649d969e526df))))))))⟩,
⟨(b 184
(b 179
(b 160
(k 0x5060e509a49b2045062e409c24d9e4bf)
(b 104
(k 0x45c2b5ce2f84dbe4e7698fe79534e144455)
(k 0x34ceb0e77e9f698a3a709367b0f93c9d27ea022aa2e759f673ab49794e2d34747551504811557ca6d4223a4a08773cb49b34c2f93610a541362115e5a591747d8fe69914f289)))
(b 173
(b 146
(k 0x44a94282895299a79244bf284509125f8f24fa2eeb1d619cf22d9422787ed0ce99f9f68b92e9b)
(b 188
(k 0x11252c44693f48114112d5b4492e6892a4089f9bcbe2250e79284bf1b29394a102899f9c2223551e4bf079b9d05f29b0f22aabf504554495a2f93e07c3d2847940a2eeb)
(b 104
(k 0x7d584914448925c811553491240826c626fa3c941364516c5914e8640892d056946419c8a3b8862999f3da38a0a24fd2ec59446aa79)
(k 0x9121d25284fb2fc1e52aaea4abea6c113251e59a4d831c44793ec90a6c205364490f2527e8e973ac7592f51cfd45c814fd3619d6317c9b554fb3f59aad))))
(b 170
(b 165
(k 0x27e9b4bd4512366a5ca18f644a5a549d72b0794d92e349224487aa5143b0a4650a225f9922a3738b84da55795845290e2f937553465f1d)
(k 0x4bdd689206d32b49736d2b2c3173fc20689a3a3a8b9b624a894f517434ff529434ac223559ea4aa1c5dd6e729e8ba4aa1a7e2ab25286765fa229b85b62f554b4555ce6d95b4326ca997a8efb))
(b 158
(k 0x12f4dd1d070a11be8e83a7f0336ceb)
(k 0x29afb3fca108ba0e7fa25ce709f203ca1d131d4aca50ee449522247917d2acd79c44ed05fa249f425d6669429f9367c8a9cb51708f39c7fb98c64da7e1f53e66cbdf6db)))))
(b 154
(b 188
(b 173
(k 0x7ba135d50d5748426e7ea1952a3d2c972864491a4792a27a8ce6555255368592e54c9ca1a7aa087cd45494f5550e856a2498a3c9bb98102f73c94a9b12d479fa1703)
(k 0x12f13f4da16f73e5133b43dca349e170713f81a66147aea7f03113274b47f88a2ef3))
(k 0x494079535daf996a3292c2d031f3013cc14d79c25197692f485077ca027d8a79030912f426864bbed3f113075651792bdc555e6089a3a167bbeceb928859fead25ceb3ce5b11))
(b 134
(b 196
(b 161
(k 0x3f51707b7ecad0b26c23d11939464f83c8d3311bca142cfead15b88a1a83869446629792f4dabadb)
(k 0x3a44be06152a11e52583bf53f49cd33fc1130388881a5ca14cceb45c41cee98b6cff42c83a4ab4a623ca25fae708b9e50341dfa97a3286a16224e728622fb))
(b 178
(k 0x25e7b8a6cbd42db34c9f46450e027b90249c951e48179aaa4fa16142a1bad0b73a331d097779a68088a73ad23de320f2d3184e74a837bdc9548d0b4049b3ad1d39d0325)
(k 0x893dcb740c2aa611f4551e5e71d4644056e575f681a32698f30d)))
(b 159
(b 160
(k 0x1075493698a268ba5e4fc750b)
(b 196
(b 170
(k 0x554a917c771a47d26c25e9b7da1677a0e2aab441cde8b83f875e6142a91ddce9793edb073a54d2889423c92f5d4a14892b4c4fa1a64a89)
(k 0x42cd2b8bbc4ecef79aa691a2edb4f43da7a2a49b0750b2a8479e6db1fc5f27d0b3ec44e9))
(k 0x26d11224ad101aa95a77913092aaa8a9699a2283a0293893a2eef14b9b94b6264e8ba0692c05072aaa19524aa2e4093ef314393a069da4683a168bb9e131d)))
(b 169
(b 196
(k 0x46a24ad0b64b90d95a12ef147738fa48844a852517e564d95afd08f88a2e8c834aa4895465e22e9796d034d8a998c518fe2dbbc3d8c72f0a1849464493efd3e850c351707750aea46bf522db)
(b 180
(b 167
(k 0x5449b40c16e5e3ca9414d52dce5e4fa4b093552128c2b325149aaa8a02988f24686dcf5515554d496125664291)
(k 0x2130121c7d42c91224fd4447e95129a92c25de85a22a50fa90922a290122e8cbbcfd08db9922509372f84b6cd5))
(k 0x8788b6cf74851926c9142c05309b290e6aa42a8a7a2e27ed0d214ad170d48948840bdc0e36d68bf54142d1133c8952c94a9a4292a1624edb3554748622f9)))
(b 104
(k 0x818ebe4e73a4fd4650d2a23ca32ed14d3b5028baaa1ce819e9f309)
(k 0xa8b4e3a7ba12f9404e912f69a03033b4a3095cb4e97381e5a695a25f27fa0277841e5af9224e78e89ec251d435191a7217b843344e94b48125e9b2adda91))))))),
(b 134
(b 160
(k 0x26e0a77a0685dbc9727c1e6830d0711e60b2d0a4c14f27093b07)
(b 161
(b 180
(k 0x28a9c92e5512d6f9e4546569c92ed91f64d92e6fa7496aa2a1a723da0f0f)
(k 0x43d3b0916479119495b683a564f89b87887cce124ea162168f266ada167d2a4878f24e9be9ca6e232d3841c56e4d94a41d2b28c9b374fa5492f05))
(b 159
(k 0x2329d3f4217076fa2e95a1237c9f4bd173ed072743e9fe4f94e839530f88cb41e47d1c507969f65494a999c284897cb54328a969f4a941e1f05)
(k 0x25b2f23e169584dc547d071868c2a8adc09b2c9e4ba5b83dadc791dd424f898c3c26e1e85cbc4bedf073ecb4a97e9c2df))))
(b 154
(b 161
(k 0x4f50946443e669e88d29c9b2a53d97c14f54e41045d4d9054492e4192325)
(b 179
(k 0x41c3e4fb9793e20e0ea545c8f0a6d05f3392a42db2fa09b2ed12f76a4adf09d7ca2254a720f93ba74a94145260aacb965f0f)
(k 0x20f3943c38887c44fa294712244ce0e7d396825488d364df41c1fe0e879f4a953846a9c970b2449caa52a42350f174e2549129b14a14a4dbe61e6f93e7f9da4b9f65f05)))
(b 159
(b 197
(b 99
(k 0x12b40d014952d42cb73bce51337db2e85a56fd3b4225f699a1e218ee4681f4ef3d394a9234f305)
(k 0x1fc8d2249d2d41b72d8a9527286da5a5d395fa911b6859ca7690b4b4fd8a84b53ed94cc3edbe52d14ed0a527d6a85c3e0a7d))
(b 177
(k 0x2a49d43ca50fd3fa1e76a2a4b5114551748d0b4a60a7d)
(b 182
(k 0x7fc5c0d981cb4fa52a2a9386f7d90513c9f2d4fb6fd7c14b39454f24553a41667010398f641c16562dc092b796cf4a5395154d9fe27b2d4561640d05454415294f65a8a9528b9f54f0f)
(k 0x21f0521e9cc54f53b414a6fbf4f21e491295de8588ba6d0b137056c93a0e5a19e49d8084f61301414b73be1f25))))
(b 169
(b 99
(b 197
(b 61
(k 0x9717c7b1f2729a24ea94ada170f08fad8f6a7a628cb6c4141b378f64989cc345b45616df)
(b 67
(k 0x10b18d1e4bc3c869f2728e50bcee46a941e4777cb6c434f23e8ea3b90548cdedf01fa74b2488a21c88a5b9265f)
(k 0xee3187c9d0e2448f21596a4893a5f1b66c9be0f2bf37d2b2446e3d9bc1c49d318ba2a8fa2b8f697)))
(b 147
(k 0x3dce4db12552c0497)
(k 0x7743c1dcf28888f6d8b736d053f50b6fa562a7113bc42e4a8b9c6a9d5c3bd0e1e5b0ef318ea7e8fa97096a2a9cd3cb28c8ee6f85adbeadcfd1350c6fa870f88852c04a7bf49d0598794aef2de4a6f)))
(b 84
(b 197
(k 0x14c7f2169336c6f25c4789d1fd4a498be4152e968499652b6f847be5b65b0b64ea1e1b81696e318a25b0dd1e1fadf2950f2792e7b)
(k 0x22a9d0df858de5a9fea1c44972521452d9fdc631a465aa2285c1c4b61682a528b9b67ea02dd))
(b 104
(k 0x7f0fee517403f8abe53a72a0a8909993c97978966e814a448d1947106f0fd3a46a0a72964b625ee542cdd0b277a74c68f)
(k 0xdd859ece34050f36c3b9b268a1efd06347a162f9264b96a25a892a50d42ce5164f72f))))
(b 179
(b 104
(k 0x54484a22ef41ce33fc2b351a084e5372f23cef2830f404c741cb282be420a4fcbedeaca3263bb4a8a02233514a5094452587a2ee5)
(b 99
(k 0x5f9ca56d925a3dbbc9f45ce3394fd1099ea2277a4a829c69c95124539079469228aa725ccef2f445f30f06cc565e87aaea8a4a77a72df13e2b26cbe4df4049d97bb4f5)
(k 0x894bc7f27d0120eed04ccef2f7eb7cac8949f32d3b49d2365e54a730f)))
(k 0x2761e83be4978aa639db01414df3fc43cdf9e92e86bf51738c4bc12fa19f67a96c3c557c8999be8697f0f45d11374a97ea0a719ea21f411540b29d15686db4e4c737ca938cf53b6029b))))))⟩⟩,
⟨⟨(b 101
(b 163
(b 177
(k 0x86a9467841a948d868cb39052a359eed)
(b 187
(k 0x3e5254342b61a87a7e8f99e3b52545c790f2689563ea95362327d43c8aa9adf2b45fe2e87a7e8f8b6a53fcf428f159ea3e1bf415552d86a1ecd1362ab3f435068f91626d5ad3)
(b 217
(k 0x6fc454b16d0d2231321a6fa1efb3349295a16cab529da9b)
(k 0x5661a9ec9d1945d0f0df92a7e0ad86ce4ed125a7b7cb687dac37c9b33d17a399a5253d434ad27adf3b64e33c9b87a261a71126d139fa0d1f))))
(b 166
(k 0xd34e50747ce50d686a2e58a5b2f32c26e5e1c49b5297e58d5c565da899a65887f47d0d41d5752a2cac9da52877389969d1964d86641898bee0e0ef674b452c3444e2e9b4c65ed9)
(b 168
(b 181
(k 0x1674bd3933c418caaaa72678a53b537591366aa360b1b3d84cf97cb51f)
(b 145
(k 0x12b97a0e7b25211a4da5661d551333ce54349d97a0eed34c16e369ca226aa0e11a3bd451543486ce65ea5)
(k 0x6b5a51b47c294d72f3ed0734c7684d9ae5e7d9a683a2c94a562528d769a65f96225e7755569155469654a9d2564d886937152cd5a7d962d1)))
(b 169
(k 0x26dd3254450d08bc94b635a7a959361ae1b5717b6fa5686ab656a2e4d82762a96abedf4e4ad35cbd07)
(k 0x1194bd3922d354542c65a7583650f9e9d72d395094fe2245c5fdbf2d3454f0a572896d7dbf274264a1094db950d1693acb933c9b9eafa86c54aaa1e07db4af2acaa33d525554950d6fcb65e83a36fd)))))
(b 113
(b 157
(k 0x20dcaa5434df09ea95ca545033d531869547e916999ea4ea1e435db5903bb7d6a4183ca8cb52748b4484bd126fbf4ed3dcb4d3)
(b 197
(k 0x594796c772e48921c2743f3b8fe1dd1eb51da448f91dc7f114f534cd152a0c0460b96e1e2fa7e1b8b7164fe7b11e2c912989a68b0634784490c9d34d0e7d9169b)
(k 0xb2df49d1714a838f62d9fc8394a3b936ab9126fd3c20d4a23ca52260e4dcfc41df2d3115495d21beabcb5fa6a88b26cac9366aa5a5b7c9d608996c44394bef92dcd341c3ced)))
(b 119
(b 197
(k 0x7ea509929516439ea5f3ec15d4a4d852a6c33219da3d83187c57175165aa3c2fdf248884b9455666729d676cf4f5529327f)
(k 0x8904f54b1b4d99b1f41c14a7ca6e368f3ec9ea7e22f4f57c912da3e0ed8fabe9b015e9ef19ea96a58d8fb2960e7f11b4d8da01b4f26b22df31b52912d3))
(b 89
(b 99
(k 0x1fd3f11c565f278c3d1f44cd307c93d5f4a4e98797e8ba0c939ca818fe0868f1fcbf7c8551fdea749a72f)
(k 0x568ff0f044c0d465a9be35b9cf947c21b5741c7f9f9da55ced739be8fc4c8f0e75287e3d9be0619dce26f8c63599686a949d5a91f2f089218fed3))
(b 83
(b 93
(k 0x73bec9b3650f0b22a84e1c9372f3a517)
(b 85
(k 0x6d52a649122c83966508aa788d68ba36a32742da1e7d8a527489839ce112552743f4246b4b65ead10f7c82ecf65e769d2789a29b)
(k 0x7da5e2ce434dc3c4196a7d9165687dab4b53360e3ee1e2649d22c769f67c9d2b59797c41cfb569168d9068f815d3d7ca0d1f4d96a4f13f0ddf64587d95c6b5199a978863d4fb12d7d8aa9d43d6ae7)))
(k 0x7897d310be8b37d0f22412faa94d4a6f9fc3b51205f83cfdf62799a8f8ed43cad2950718cfea311e8b9a643c832b8ea3588e8f82dafc5d2952545c4715cfe0aef53e42718e5e9b)))))),
(b 123
(b 124
(b 100
(k 0x2b4294944bd0329a22112769cc5b19c9f23c5930a344950d77a5a4352d1414c70b150897ec96061fb15435254749288a3ed04fb205f20f647ab47128a772247d3ce2279)
(b 104
(k 0xf2771bc8919cf30d14189e2d8f64091a479225ac0c3b96a4091a1e5570dd6943c4d2d5060f2fd154911cce32051247be43b8164f2339f73d43512ef)
(b 101
(k 0x144671bc8d16c8107f8e8ce46a24144fa56d2f32912910fd308457c8de3ea3a0de2d9051a44412cfa77c74fb3e51279)
(k 0x4f5333c81fcb27d0061791e1d90d569851a23c654c4674ccff0fe47a062c9e63ac3d22a7))))
(b 100
(b 159
(k 0x4544751247a5a3d9db0322c5562a9287b3365a63c44f5)
(b 169
(k 0xfd3bccd0319e4fa9291a894442570d40d3d48bdc458fa47a9e79a5cad077485de4b8fa1253ba129ebbc5062af93cd213ca22a5)
(k 0xf97e9d240a2e799e479c448b24a7b92e448ef40dda25c8b8a895bf4a11dc51d42ff3b65acd)))
(b 136
(k 0x1031ee80a225693e52830c452e459fa3f491294a11d62a1f421a7d3fa847ca44fd10f218fa2ba628ba0279a5ca50434ba2e6677acc8d03fa449f7b8fa4695a1de614bc989f4573cd2e4584bc354afb)
(k 0x3ea246f20c8b3ca94b72ac8f25c9694a458fd759f28689722df6911f286a5a27a86be48b2352d999ca819de0fb214452507723c9777a230d395f622d1175a3ac7))))
(b 169
k0
(b 141
(b 124
(b 179
(k 0x831641ecfd3c9267b820deed121c449d03dcadfa4e61a43c9d98c0cf5)
(b 155
(k 0x89044c3e5afd2950d2b4f71313990e2262b033d44994a0f2a54cd124e894c0d134355af9)
(k 0x1f50333415a737b96cf913b51cf7419260a387a668329622ff0f71257ea5686c0d1343ce69d9da83a2a7a9fe7c84f6067fbf50e0959be5a87bf41a2797ea5687c468e7b)))
(b 179
(k 0x40ce5434a90a940dee989563dd0352a2c8687f9ce2223a79819ea0a581c352d3947d45b1c40e2a6687e9f65a7aa1a8e9125694a9d)
(k 0xe34ec9d1fa44942419167492ef9444539228184cdef1140d8e10f7e9f5463dd113f5033b516b3084c3dfa8a9da7b83781bdfea17ea132d0f639c0d2510343a2d3acd)))
(b 159
(b 100
(k 0x6fa84f522e2a8ecec799ea1127910c7b22d75495fb2d1da05350c263a3f4a142e2a1fa8992c0c54a4a0413ccf4552a4771526fa627d9694a25a89184db16481254770df378f27d29c552962b11)
(k 0x45c0c3b51620e7ea2e5a91444294a98a9daa49ca7a881b6c7d4465a790b387a12929da729eac7))
(b 114
(k 0x4ce1a63a0c7908b76a528aa160f9a3a0c8751c1c31e2248bcc23e1a8a8f2799fa76922969eadf)
(k 0x9d4ad0713af940c1749d3ca0654bcc112b5488e615677bb43450647a960e454769fa96a0e92a4268a1a9131cf721dbf0b))))))⟩,
⟨(b 100
(b 113
(b 77
(k 0x5bc34531c47d097c4515435b6a394a7c9437b9da771037ea12869aa4b52f45622409da89)
(k 0x21af914c891267c88936c3310c5b28c931dcc2668f640d2f4747b42ccd204a60b2874b469444cd3e9e48b))
(b 155
(b 132
(k 0x1316694a40c550b08e9dcde8590e3ebd5073ccf7)
(k 0xf93d447d2d7da3a8690d455f34d0717e9ee3d4fd3e54721c388da30a8e994b84763e7b9dc47264830fd22a248f22a7a9c4cd37c9414c3f378f64353214c7b29521264e24552d4959a79))
(k 0x1e52342c8e21a931bc557bbec4bdfa06f799fa81c450f41ced3d5928991147cc906f9e4cb96a3a92a2a938587cc84f53b5ee7121c3f6aa09341bf4fb9199640ccb859da206ed495eecd)))
(b 82
(b 98
(k 0x6d434d55154d394435ee85a23213344092a6d8daa6c542b5c67da226d8da7299b2d)
(b 104
(b 84
(k 0x1153f40ae831ddee439927488e90f1f71d0cf9444474c63899a2b8de6b19a7190e97)
(b 77
(k 0x48ce2934eccd22244ac44768688a3e3ecb186bdc0ef1f8aa3a23e77868da4b902e3)
(k 0x978fcfd1fc632046b0b2a1a57418c6278d62c43f3cccb1acfe38cb1334714850f031fa0b2e9475f26d99a369ca8f99222a5d3962265a165319a719623346d394b218d0a3ed968b)))
(k 0x3247b42cf72b48b23c1faad30916668fa93224063449f5624ba441f52614581b0ce522c455be7d58a546f)))
(b 91
(k 0x40ce94446694a37c8c3f532c90ca528b2428fb659070b0cb7d9f24b95a96932226ad2949132deae31ca4a9aa7a9da3e96eb1)
(b 190
(b 98
(k 0x22a86a1442d2664a46f5474f93540cb755346f18511729aa369eaf7)
(k 0x21c932dc21cc2951c4891bcb1072bdce342cdb2b4c9429f21ee7d1bd1d42cdaa511d7c8c2868b13e87d295961b70d3dc6d3951d2c4de91))
(b 181
(k 0x14d4ac942c4ca067c9da848f61847d265ef2f14a6592e4cb34224a56188a47a5a5b956768fa0969f4cb75495393546148ac513)
(b 64
(k 0x1fa85994589260837cce54a47b0c435ee85bb4cb0a252836cb4a5394b732a2265c247b932d507b995867696e06d3299709559aa4550d444d532d4a4553345)
(k 0x4350aa5719d264c7cfd2c4f7038a95866ac4412d89b8cc93ddea99))))))),
⟨(b 113
(b 197
(k 0x7f528bf3b41a164396c3b8fec103ba4556b52243082b95630a3cb6448b7cac9f21a865a816c5c3141c33154fe7b03eb7cab1448d1dcb52d90e0e2831dc863d9129b01f4b6912b9128b)
(b 177
(k 0x15311e48ad45b33c3556a779067b)
(b 207
(k 0xa12940e291284a59ea2a3e9c3672240a588cf4ba7291416dde198c73309b3e94248916cd)
(k 0x46b7ca5284652244d16d799f296a622569d96c1856e77a0c899ec44e5434449423894a2d65737d032d844cf4912950725))))
(b 101
(b 91
(k 0x669f559434cb3948d1c4769de2b923431fc509663892203aa10c4fb2d1663888697)
(b 99
(k 0x6b96c8308b95cfa388b64887790cbaa123697ab296be427ad5aca5e27adf2ac7f3b65b0b09690e5e91a2ecf)
(b 83
(k 0x4452520c471fc48e3f070fe24d0c7ca1b2f13d979066aa873b0df3e4e23fa1b1b0c28b88db652f969ca268863fc2c92885bb53b394e13ae5e839decf)
(k 0x39d0c971fa8b9de218c63fa0c1db3b45d9e77c6c37d2d4c56741c2c41a2e979f245cd78d8be434ed50ccd17cf99d8d5115235071709eb7d072d1fe165b))))
(b 89
(b 179
(k 0x1da6ad5d315d5595ac17f3d969aa84c944b53698cbcd3)
(b 91
(k 0x1c291be4e93b4eb1361788626bbc91)
(b 168
(k 0x9b445231579ea1ad53845ac1c70a5b2f)
(k 0x45c7b304b505b4492e5aa6d3b24406d44cad4659c45d464bb3a894c49160888bcceb5a97c146632b6563cced13d2d8feef4d855c45253552f1fd0d17582a1))))
(b 143
(k 0x17c571cc7f05b46e2e8fa0ea1a62a307b7c9122f95a0f67f60a5c25f0b3f8ef5ad0b3b4f92b92e9b0970a4113befe2e886174ae989228b)
(b 161
(b 83
(k 0x17e4a8da8d2f1fc49506978fe8da6cc127a8f)
(k 0x1325f0fcc10a59e844b8461468faa31462d91e21a3644811f2d5596c473195311c831254cd2d2d90698daca305b5ae27432d72f08d45a1651c6cae9b))
(k 0x13d4952f09b8d96a5191e6acb446d464b9364c99e928c14f5314253b9789ec6d2f85c5d07)))))),
(b 173
(b 112
(b 100
(k 0x6da24a10ed3890e449966d98c4b122afa226da4c1d27512ce2448f2165b6a712f389123c8b2769b6b1)
(k 0x1f4a91b4db32c0bb3d1b55a0faf93d46d4b87d1d4976f847e7af96d99733048b6ced2e894bb4db3f5114e4fa27af91d4da2859654b64928fa36996a5a5e4353d494ea1179ec7db6f1))
(b 168
(k 0x22497284db4e483494ad46c175126d9ea6a9da56afc25c913e9aa8698e2251b4ea4aa7)
(k 0x9d2a4d52d53932c3c9aa36a3a86a5e9297e65a64b12868d9be9c9da929aa65c0c259be3b94e236df2246d1dde69c831a5dd311)))
(b 185
(k 0x12f2650347c81b2d250fa7894e74c448f9da789e6889d2869fe92888cf56b50d0d46c3a50daacbdfaaf0549ed2f415d27889d7e9968ea2284a1a7f87b2c45853a284a1ac4f2a6a431d3b5e6dd)
(b 197
(b 165
(k 0x9d58c74444fa819521e52d57858b6451612908db1d6ec14f915eaaa3a37d1d516223b82757f1d1b5634adf2162910a9aaa86791b5bafd)
(k 0xaf4f86dabc995cd657a93b13434e91d2fd074a7db299a1a7ea3af913a699b68289d2bcd92c4a974993034442d6460ad69be5fa499d2f1))
(b 191
(k 0xfd819e2df1d27aa0682c7c7e97e5792e53a9a1b428afd3cc749d6e92b3c49d51521192df1631d88a36f3)
(k 0xd37ec6d1340c3fe0a8ec7c88a060fafd2bd034452b799b689ac4e91476e9be11f6ec751b29ced355e6c9)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0xc0044102000000000000000000000000000000, 0x40000000000000000000000000000004001a00c0212000000000000000000000000000) ∧
ClosedState 279 (0xc0040100020000000000000000000000000000, 0x40000000000000000000000000008020085a02c2212000000000000000000000000000)) ∧
(ClosedState 279 (0x8000c0040100020000000000000000000000000000, 0x40000000000000000000000000000020085a02c2212000000000000000000000000000) ∧
ClosedState 279 (0x2000000c0040100002000000000000000000000000000, 0x40000000000000000000000000000020001a88c0a00000000000000000000000000000))) ∧
((ClosedState 279 (0x80c0040102000000000000000000000000000000, 0x40000000000000000000000000000004001a42d0a02000000000000000000000000000) ∧
ClosedState 279 (0x200c0040300010000000000000000000000000000, 0x40000000000000000000000001008008001a00c2202000000000000000000000000000)) ∧
(ClosedState 279 (0xc0240100008000000000000000000000000000, 0x40000000000000000000000000000000001a02c2a22800000000000000000000000000) ∧
ClosedState 279 (0x8004c0040102000000000000000000000000000000, 0x40000000000000000000000000000000001a00c0202000000000000000000000000000)))) ∧
(((ClosedState 279 (0x8c0040300010000000000000000000000000000, 0x40000000000000000000000001008000001a00c2202000000000000000000000000000) ∧
ClosedState 279 (0xc0040310000000000000000000000000000000, 0x40000000000000000000000000000000001a00c2292090000000000000000000000000)) ∧
(ClosedState 279 (0xc0040100830000000000000000000000000000, 0x40000000000000000000000000000000001a02c2202000000000000000000000000000) ∧
ClosedState 279 (0x4000c0040104002000000000000000000000000000, 0x40000000000000000000000002000020005a10c0200000000000000000000000000000))) ∧
((ClosedState 279 (0xc0040102800000400000000000000000000000, 0x40000000000000000000000000000004001a40d0212000000000000000000000000000) ∧
ClosedState 279 (0x800000000c0040100012000000000000000000000000000, 0x40000000000000000000200002000020005a10c4200000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000c0040900002000000000000000000000000000, 0x40000000000000000000000000000020001a00c0200000000000000000000000000000) ∧
ClosedState 279 (0xc0240100030000000000000000000000000000, 0x40000000000000000000000000000000001a02c2a02000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 132
(b 100
(b 107
(b 77
(k 0x11796a1af112188bdd033a422eed3ba324a9d2969b71f21288a02eb)
(k 0x309e7114a4ed1214c8c30105462a9978a12818fa2067f97c258bf1f21c9b76a4a045a0c0d1175c5c11f94bb5092292a8cbdce9))
(k 0x23e6f26437a5e4450d264ed7b837c0c99808849bced26ce920434902259433c55b4acdf0d77ab49f12d3792f888fa81823e3e6f205033a60206d88985093b47d205eeb5))
(b 160
(b 102
(k 0xef4ecf737a0255047e4285379174c8909152d1b290923053c4faa708f9fe80ca4ce1f4f341d011164241522788ea243014b51541c5046240a530d1494a6aea289d9f5494b6428fc14aab9)
(k 0x7d26ca307d26e420f745e42b951a066c8189f5031652d0fa96bc4d953a442032156a0a4f86fc14910ca45d052295a429363e9232153a64ef))
(b 94
(b 107
(k 0x45e06eb4ccb93dc9b3c4396067f9e2798e9174f318572105ba83cfb212643c4ba7fc541c60a729d221842c5de32d)
(k 0x1331d424c6b2a84a4a8eb213c4829f678c543c92a78837a3cff3c4aa4dcb47483ca12eb3ed073c57223d097b9ce8aa8c0ef1f27e424da024b4554ccf1079a7cda7b8aa838bb2145572b5))
(b 88
(k 0x81a9cfb1034a93e5197650ba42dcf13fcf35384ede6a73fdca969f71107d789364f9467b942142db40cff3ece796c2410137a2e4dbc50353c54ef)
(k 0x3bca3414b726c8f25cb527c0deef3dd5a49a3e7f9364f8434deef0939684a1e88a2e8eab9508202f13fd424d93e51ae62a5a9e4a7)))))
(b 102
(b 100
(b 77
(b 107
(k 0x41dfb2d0f17e9da80a2a74a25553dc43c3496a3a4b5da7bbfc20f2d46511455fa89a3697a02909e27b9d2869dadf080b7e2a8e907405da92886b7def1f)
(k 0x8f0d6789fe495ee6da0c5b0ed8b9ee932c41fe5f7b9b6a3096ac60e4fd2f77a023c44b40dee25a788b45f12cff3ae22ad))
(b 84
(k 0x14f0926d1f37c3de130d07f8fe4b49936558df0e74a5be44bf4f145d4f2d0a0ca54e40a1286841e3a86a9db614f073fe5aed)
(b 161
(k 0x9b16e7498609b5ba5e132537d1915a44a566fa3637e0e73a3f2d0484bad7478fe5590e519023196218a7f5689092cad2c5370d)
(k 0x10e8311b5ba6c6b35c1fdd643896c45254da1a0fedf3b489434d612d6fbf4f73b50d2fa9c4b9ee568c126d622f9ae43890bdc188ea3c8aa9321c136df3cf324aac62253))))
(b 124
(b 119
(k 0x7988ab50710790a2a86a0680bb411ee93f44d83b7c404fd2b4ce2a94610e4f8de4999ca32060e0f1328ba7f99c5528e223ca242b91e4d922518ff3cc9b19d071bd0d2b526f7)
(b 111
(k 0x1013bcd73dc9306fd14fe419263b9e244841cef2d47515206df06b22c34f26f)
(k 0x7f1fa0fb17176228928c930819fd064793677946f71ee3c835a06ed06b819eedf444de06b2fc748ba3e8e9bef73c47ba068ebb4faa7)))
(b 116
k0
(b 160
(b 84
(b 187
(k 0x2ac144ee0a969d6484514b4eb0c50a25af136522a709b15c934b522398b61e92e51835a8c972aa1ab9)
(k 0x10947501484ff1b672a424a549484a4c7cef8291f11cef1ce1a0aa47244818ebdc2a3578ea1277a1a1d6b929e5b07))
(b 156
(k 0x2071d4a5214142aa648ea42868912428928c7543636243474b5453c60eb9)
(k 0x65022a5b392ac34991495048136d692a9b2a69e29e9348529224a129090a73883ae42b44aef40d131ce1a21ab90d63392249c1ca7214e740e5a5d)))
(b 94
(k 0x575251ef1d3c414e7d82a4a8e86f3dd1f1fe79a0e8ca06b972c841e2b92ec54b481077eb7cbaa73782bc1437dcea1a5e8dbf4e53ecf13e9de37ca746c573c45105d478de539e28925d732d)
(k 0xa195cb91ea3eaac753d1746da8b0d0e76d95b2d103738e986a224ca7a9689694f0314e569be499bc41dd279ae4bb153941ee7d40dca6d9be8a8f137cfd9695685))))))
(b 107
(b 100
(b 182
(k 0x9b8aa5a793dc5f434188ee2488a2e95641877449bc1dcf238a640df7e9fe7996862869ee849f44a9865ba1a24a9536cb7908114f295224db2b4ff8a873a2444bac5b92a3e896df2b65a61)
(k 0x96bb4993f407d84cb51d839ee8686dc55334d40c81a3e9087e9d2a4a76955055536e2a42437cff73aea0c222bacdb83bf50d3a65a4c9e437c12ac326dbf03425fa0c30947dee7493325))
(b 82
(b 124
(k 0x869f49b2e46f11d4445e968ca3ba2a8f8f64d849606fd484451f51f3ddbe95)
(k 0x1fe20c95225ee56b951d43407fbdd1f39c7a9526cbb8ea1b0902fb9c7a489725d932829b686c541fa8926d2228e6faeafd48509414fa889d21fe75c74f137d053a52b2d))
(b 94
(b 84
(k 0x12111f99882dd51f34d0d90bdceb37ce73c478cb4394677ba0e9686211f6dc6de226d076cbb436d0776a5a8ca1a3049b40c8337def39)
(b 72
(k 0xae9da9c87b0d0ff379724c878a250320ddae511d81a4ac3)
(k 0x2542a5d30cdf0f437d06909e244821a899c974c30f63e6c9bc9b083618ba2c8be389824d826dbe5d2564a44c0c113251c4ba24a2bb7c7b1ac894aae499)))
(b 88
(k 0x3de732145430cde1ea732d3b428a0a44a12484654e5da619fa7d264415ee96841bdc9b2260639533250953087badc1a6897b9fe97a064bb94f3909be8a84dbdd8711)
(k 0x45dca836144453e4d85c9cc711f46914423a5f7f8ee8f881bf5be614ab0cbb424492ac89)))))
(b 157
(b 100
(b 82
(k 0x223093f45aaaa90a66619328fc741fe58a076d88a2e0c29327c6f4bd177e9df2d3a42250e37a0240976096952d477224ff3056315)
(b 182
(k 0xb7479627b1f67fa027bad44496e22499058cb5123b9856a6f9569728c3fe5a92946224476aa7f9ee6f9856e83)
(k 0x34cb43fc3d5196aed07b153a4fd1ee12efd779be8f93205aa265afd42501474f737cdf25)))
(b 82
(k 0x22289404f711d5d9ee72a2aa3096ad4ff1ecef4897612d2b9ec933945b1f52ab1)
(k 0x182674248311127c914049790a8a61ad4254ce7683e9cb214cd22b111119d86489da212b70f72d4da913fd11226424ca8c23f1d84880d5d093bd2d769fa8aa66ab)))
(b 167
(b 82
(b 100
(k 0x12ac3424815a57d3f48898690c751f3a490890ab5096da3ea89030d)
(k 0x3e9cb0526ce9215114953d434ad03d93651c752a5da7a5a90a92a1b09172222e52228ea1a77a6cc1588e52063962274a54ef4f4814355ac3))
(b 97
(k 0x11f5ba8c9b03ea6d621f51f4745d4346d5aa44ad06d8e96e42a4a869e309072c750d2a88fca5e214658a4642ed0b50a64284911555092551920499929fa9d)
(k 0x28ee51f47296a92a451d434ad1365190a928c223b0348a1b09077a453b5595a4d82fad532ed058a6ca381869a8cad26c931c622c3090ade22849da7ea8e1eac20b790c45093bc992064a9d)))
(b 182
(k 0x12d394a3909568aa14569327908fad50d45cad78a021624ac546124c991f5e647d0908f5b96295cb5de9d)
(b 100
(k 0x10d779325ad351d3f47d12d569de8e9e45b9d325)
(k 0xef0b54352d2abb4b7215154242dd0a4c87b147728da96ad4ef4952321172778fa5ba1a728ad5352f36cb545e5af11723ea3a72877ac4f12d65a79)))))))),
(b 122
(b 124
(b 141
(b 170
(k 0x1e49327c7d045b94eaa910b45a3a8791543d1d3ca54df049184f69d206979f28889d26c8b4bd118aa0e89)
(k 0x44bfd1140d0b05b15d2a4e845ce50f4848ab8d074444e62a8188e88a0f0b44be421715568e633a3a6f93af5))
(b 119
(b 99
(k 0x44a7e4f9befb03cab6ae2d9bf010f2f3101339fe7a8b695a2e779be7991a086f32b4db3b4ef37cf32f)
(b 96
(k 0xae7f44c1c27c5f1dcf237946eb4ac0f3114bd12518b66dbcc1157da24de278b6499fe2f93e3f4ef4050b21645c1cfead03bad5fadf)
(k 0x3ca4c1d7015a9fe4592620e773cd4681a24711f41d55a3d90e449e67f89792f809dead45aa4df)))
(k 0x9f8884e9172f8194eeb1117ebcced0819ee5adf09f1bc8b7e8ff3ce220deeb404df3ce0676a0cef)))
(b 100
(b 159
(k 0x7b979db1d4944053ba18bac3cfb888d94449b43e5e79a0f15)
(b 160
k0
(b 169
(k 0x7cb3d3d1f40de7f678be7992a608ee119a79bd0f4d84b9fcdb3d4df21e609b72f41cfb2d1436792e26d2f959fe3b9e683ac607fa19f4d933e1e1363190e398ee83b3db715)
(k 0x50dd26dbe4e38781e5f28925d255260288a167a9fe8b86f305e71537cef))))
(k 0x7c87a7590e1684da5c0b29b27d1d1dc26893ead4b328ca91057d96677a8e8a80de9b67becf3454b3518475727d394811856af51d65982265e83ad48d2cca15c952ed)))
(b 177
(b 97
(b 119
(b 93
(k 0x86a4495474893f422cfa8ea5a728c922c3d319de3ab1c8d0f24b52a208ea52a3a728ca0a2613950d1de28974754891ad1)
(k 0x71a8a475a2999ea95284256952366244831b1c9534459b85fe6497c12ab5809c20fb153853e37b7c26902508ea5d9124a91aad))
(b 154
(k 0x12aa78fe99a1eef3e4f50ba3ed528ead49f25eff3348c8fee3)
(k 0x7d3e4d33248b2a47e98e819224587d22d038a83ebe4d344666b33bc40cef9594e5ab341a30540d2d97922879c60d174cbd0f38cfd3e99afb)))
(b 102
(b 100
(k 0xdf96bec7aa968a9fe85810d039793c4bd9e0ee9143c866f23d9276bacad17cd31da819113bd0f0ed819f6779bd0167b34f9)
(k 0x42cef29ce319e8aa52729f691087969de59a1a72a3a05b2d474a51f572266ef3acfe216ef40cf90ee4f91eb948b1c3365a308de7da227c9de06f33a9dd668a1612b7997c671bcdb3b572a3))
(b 92
(b 119
(k 0x22c9f11c8917c7f14c9323c568549dc7b0411a5523bab49f3f8ce63922d10de4f926298fa3d9122f8ee3398e5291e23c1e52a20a1aad27c7722cfe48b0c1fe5f709a6459a2a3)
(b 154
(k 0x10ba59fca743c9f105529da8e93ec704fc655a7ca748290f719da7fa1620d3ea3)
(k 0x529ea76b3c8b11e67842d92ed1fd66949467d841c2d293acfb1bd0352b1c14ccf75877c2d4a45a744b4eb639a237a06949f2699f691051cc249912fd9690b51c8940d0f7ca22799dac3)))
(b 124
k0
(b 100
(k 0x529de88b3c223038a9ea25e87b3c5d1c4611a65a76bacd310376a22cd09fc74ed7799a85a223bd11494fe4461ee1)
(b 94
(k 0x43dd66fa3b2d3e4d30ef22a06379170d25ae51d6378759a2c97799a81aa445a66ab9460aec987a42698ce4a50b1fda27d03ec2e5a8e952e1)
(k 0x1055494b15759ea7905f4ab84cd08b768d33ac4d4351d3950b3c82fa55c25ba8c2a5c2458679f4791848723c7f59b44166a917cf244a528e95a708419e48928c479a68b19d4ac7)))))))
(b 182
(b 97
(b 154
(b 171
(k 0x12f26663a2b014dcdf3cd0f2752d)
(b 165
(k 0x794dd0d238e9cad909580ad4d14b42253a409365994ac1)
(k 0x4e4d12d48f2b50f49d37087b3e4a9ba2622687b3e0a6f847b7cc154e0212f23c748f37d3741606ef17b56c6fad59e45a6e8995a4b4b74dccf2950322582fb)))
(b 130
(k 0x405d29b3fcef2343cdde7c9be7f81f503018aa94a92dc4091a3e96e2025d2ddf20bb057983ca66b977acc37cf67f83ea0b2f2750f678c27795a1f49d08f86a0aef3cd82fb)
(b 136
(b 169
(k 0x1e63719e12f679e67faaa6f8c44bce26fc843e986ba102b18c555186965b07d2e5825a9be7f0794ea6e799be7f95315)
(k 0x87be4fd404ff23cd337d2913d809de7fae41f5360ff599367d4749d79952749bf15))
(b 100
(k 0xc140e5a86bbc92a4e8483ea6d4b1e70349ccd968fefb091b7d034d84da549f2047d184c17999e0c2c133ca1b7d5b3fdf715)
(k 0x25a7d234b34744d898bcc9b1352a4496623a6fa54cf36c9b224a12ccfb152a4e5)))))
(b 107
(b 124
(k 0x2fc0c1e54a30c046f1fcdb23c26d3a418ce9c91e3b98e0c28d3fc3c43d6ef30819ed01295821364784dd9c8f87c0dd64550123cc77f8db18c95295e6d9)
(b 100
(b 154
(k 0x758be569bf031434f583014552d21eff16d4494a87860c0d154fcc717e3af3)
(k 0x12f31df22468979c541bccf37c26858f6a5184095379e6df6cb34ef0549fd2531e121476cc0c4f42fb34c14a60663c3c64ae6f3968089c091e1e6fc0c37e869ec0487bce2aeb))
(b 130
(k 0x2a416e8943bac8d0479fd126c9523cb8425a8d2de1e4055a5488a45acc2360a7f9d2455f2385e66889e887a36669fc150b474f3435dea5)
(k 0x146a52cccd0770fca952a5a6690f4744d51c542a4ff8796e3ae020be611e4a5394a97982948964bcccf3fd46e1115384a152877a950f2b4ff34cdf59936d1))))
(b 100
(b 134
(k 0x2070f1fcdf96bac21e9b81a4284bbd01454f3)
(b 99
(k 0x42c758df2928c5b06f3be5a9098e5504f75a568e9b64b5be7d031a241915475229022d84bdd66f93cf33e84bdb6eb324f31ecdf15)
(k 0x5b304ff2b4551bc9e8798fa37a24a933c5f37d0b3fe5a928798f68737cdb156799f45f0f3648f66f9be2aeb)))
(b 130
(b 161
(k 0x2573d1ecc13ed0b20a68a5ab30fe86a162d9e68e8dea5)
(k 0x1a30b1f44b4f9858defb21e8a992808de9288d2a60a56bad1d01cd52a6b262a469153450f10f8a952aaa5630a1e7a10f75b24b916d2f96840a8a90a1ec93463af3))
(k 0x8ebcceb2cce526ccd10f858649f50b3a4ef1f2779e6b30cf85982fb1bcfed1)))))
(b 161
(k 0xd115928d9e8bc2cf515d28d2233cf53647f4b53aeb25c23c978e9a23f9be5191212f4d95a44c0c11cc1424778ec3d3ae10e124582c3)
(b 173
(k 0x394eb1437e8c714a9d0dc7f19c8b30dd64bc0ce33a4d13d4449a65992e528225369d8a856a6d86f9)
(b 181
(k 0x29ee133411adf488e14b58e309470536ce90a567912489667484da44ad1365994a48b3d37859b661be4e3)
(k 0x10b67be4f506f9182462e8f0dba7cbe06eb0274eb37cb5fa0eb47b649d4fe06df048be49d859ead3)))))))⟩,
⟨(b 119
(b 124
(b 92
(b 99
(k 0x13386cbcf342c1e4b6278ce933bc06f1d4a8ce51a243d53e5682d944a34a87e9e4b275)
(k 0x2d9129f3ccdf1c47d23c459e6479be1be8b14c5f23c7f8ea5422d263093e2f91e379122547b4bd0b46420f31298b25b3048b3f8e6ad))
(b 82
(b 96
(k 0xad37c9b4d4e14e44e6169aa2290be488a16a2a42a883f4dd072969cb7dc31d)
(k 0xadaa922698fe8923c453447d2040fead4793e2325b1fd16a924c2065e16ca94756a3a9fa4982c87f0d3a535474fd494f94888ea2355435129b))
(k 0x909fc8b0d3458ce3fa24711f4df28cf30432d8fe0579c9ead34047f459b295)))
(b 136
(b 92
(k 0x2b4a6328fa479fcc722cff28cd3304474f251a6c308811dc85a5e7eab4fe28aa41953e698a6238b2389e63e9fe0ea433f51d3bcc74da0e91)
(b 82
(k 0x85a864d9f450d2a4d89b1d3fc4155a4d8ad1f49b529460b49b3f55148c3410b068a67f8389f22d5a0818e9fa7f799fe69936a9)
(k 0x4346091e7fa94ef194751fe4d9e69507e9947d60828b94751951e1753691)))
(b 130
(b 92
(k 0x3b40fefb609fe839be1175d414ed4dcbc99bbc37d370b09b165058087916477798fe3047541cf3364df9489b70a171d)
(k 0x818e9f4913bc752b4b33948904fab4fb4ce1a0774d8f4bb8e9e441dca0794fc2e1aa2aba79899bcd2113c6f27ca319d0b1e63aa1))
(b 94
(b 145
(k 0x20b3b1ea5491a45a1a4fb7ced08b9e9fa66a1a1ec8d85b4c3b67a4ba3a8690d3b43d2a51d3c84fbcc4f0bcd33f51a9b)
(k 0x551e41e67ad322c9f384475e6475be72a0e0a98ea027f9be279dd0d15286a56809e68f11e1f8de27a1a9b3ecf2b5))
(k 0x8b3cc709ea9b434474f53b4a52252e1be953fc6f9123f9e64f9267707f3d4e1548fa66a3c4764e548b66f9ea7da6cf2b506f4d93e708fe07640bb41e4a58eb84fd7983e9e48d224fd3d5a6a3)))))
(b 154
(b 177
k0
(b 123
(b 97
(k 0x136e52cca50fe6396a529667d134bb2244d9a23e8ea44adc17e3a7c8f27d840a6c7f23c89929ea9d)
(b 82
(k 0x9b0b58e8fa2b9de79a94fb1fc8f2ec8901458e551d5ca3e84d9cac71f63a66a44222754d91214cff224fb52b0c465a27c8b7c250f1fe4a639ea16fa7c3d013cd333d63a9d)
(k 0x7ab5204f549c493448ea44611fc2d54a3e8ea5591e4f8c23f81ec75230f091a6d6a8896e4f8fef33bc17cea618fe0fe7722292a6cff4e91e44a9cfb)))
(b 111
k0
(b 153
(b 188
(k 0xf78742ca70f253d6d4309f97d6a618fe4b94e4691639a0ca78b2a5899c652f4fcf346a6c0f22fa54831ccfe48852c44916389ba7e8329c7942d6a0794dc053ac9)
(k 0x1f53f4cd2126d452750b061c651a819ea11f193253b2512f469529192e688fb5a9eb05))
(b 165
(b 131
(k 0x4e9221bd1d1d09d4494e1438e8ee44a8cc7419cc8f09fa249f639a24a91d45d0f2dc8d5197c8e828a0287c758e7ca1288844606e543c4758e8d51888c74a7564f91bd3a9b)
(k 0x21e810813cc64a948d2109b84a5e938f287be51107999ab6468a60f3652fa5b92a8ca34b528d371d))
(k 0x11a2363254a728ba4210693c2d0f7c9ea88848a34c753d2728e0aff))))))
(b 124
(b 141
(b 175
(b 179
(k 0x1313ca4c8f13a5f9114351d3e4f27b15597a6e988c239a7e8325ea7952869be21b514e4b253d3f43d2598a2c21b5597a96474f94367e344f94969e9b)
(b 99
(k 0x9cb9525434929024a91651838adc813449522d1a3e57f2953c11739469227ea223a93948511464fd3c875235191147d2757f3d)
(k 0x5fa2d3d2b4c11c616d0637b06958f220d820f33d137378f36f3d97c3a91a95ab61e525235c65f99a2b4a923d1673)))
(b 168
(k 0x4dc94c73b529094c2d1d41a1a5fa223cccca30b7b08f2889465fc843fe165691e1169f4bcc7449220912fcbcbda7f0b38c932dd06519234fd0f24487c2c19e1e868f2859265fcbd3739)
(k 0x499e4a321aada3a8c897bd5213650f858de8b2ba26c731848b1e495998254f25b908ad8dc8b0b67f9ccb727f0b51ca32b69fa1a8ca5685a2ea3a6e7311)))
(b 123
(b 99
(k 0x272598ec040deb5205224cd8f0f21e9398e4ea671145cfb11687a9e7d9e64e8f62789c9647b22c4f23a86a4b4f3cc0c92a1a8e912494fd47521464f529d3aef)
(b 169
(k 0xe544531206889fb0d22481a2217c7f23c8b869a28d)
(b 199
(k 0x4ec447d45cf311a53841a94a7879e6f9)
(k 0x7f53c3d0127cf331c1bd4a4693a2ca6221a92a9f033e4aba2214e6181d6e1e2230f49c4ec0de60893c9e73d7797c275217c8832948d29c9d88872994892760747))))
(b 99
(k 0x27e1681a4a8ecacf33f420e7e7fa02879e681c441e6831e4524ea062a91223aff42d0f40d022665120d1d42ca72dd8ef9)
(k 0x24cf97f97cdf22ca70e63bd0337cb53fcf93c9e61fe3753a3c4f92a819e6458556172b111a3a5290bfdf283))))
(b 169
(b 123
(b 100
(k 0x11126217c774c5de4491688881a7eef4048b44537251f427ef577a06228c245a222447d26d4209b7abbd1146c34bf)
(k 0x7a9e425c791f5de728fe4da2292b1c1f4fe4592e5b91a40d3649497a7681c350546522d1))
(k 0x77a75ea8489d3798e688fa4593e15252bd4d11f42769e81a6c40d2e8b2d51f2b10d3e84e9f4f64b86f4d9033d49d4596adf))
(b 134
(b 100
(k 0x21ab734c81a3aa6826e06971bc952848f1847792a2285c242860677916ed)
(k 0x9b8eb650d2cd250aeced034f525435b2609de0a96cc1481c353d3bd25206e590a444da764584dbbc8b3fc77c351d6c98222d6aed))
(b 179
(b 141
(b 94
(k 0x4350513d0f2743ca7646a4a869b2a8a1e4ea127aa728b12b82a4a9e939234792761b03086b1e524e432a0646ca479495a2f9)
(k 0x95294ab2a48d1f23e87ca0c8d529525984194cb31f4868fa889529b3c8c2081c34f2b3083469524493632a947d45b1c5387ea1b032847d484f52fd369d))
(k 0x11659a7d065a93a4891f070fe90b7d0f0548f2869429127210263be49d9fa220919fbe4ef4f89fa451e9b9589b20c26da28687d7693a7acfc889a27691d7cc3dfe4bd494449d40dbed9))
(b 199
(k 0x43612f90614b8f24d9de3993d2a50d4882856ec1434fed13d42a5163e96e3f9f2136f98682dcc297105548b24da2c7d699e6c7)
(k 0x34c97109525b272a44285ca5391a81846a047d22d6ec70f93f92e9e9013e511869a6728a726d1614e7f28c73149a3a850725cfad1)))))))),
(b 141
(b 155
(b 189
(k 0xa38da87a8c139a0e1d094762a749093151d284a57c9ec4552f3d9165295e87897c55294852d506563e5092bca33a44b92653c568ef1)
(b 168
(k 0x94c54ad4852d5c41e529a1a1a61c742be1a23a77504af4362a03dd0ee677286ff3951b43653390529dd062f8da11541d0c373d8d64994625b0b4a5352bd097f95b47)
(b 175
(k 0x9ca828ec552f23afd2b4e5)
(k 0x2fe568ec54fd45d24f33c539115548371dcf13d8d653a868692612f154a50f515097f9321632b16f95a5eff45cb4ad0a58aa529584e5069710ead11943506a524de20b14bca44e54a36c55feaf))))
(b 179
(b 153
(k 0x24df692abd3508724d5e7fc551d414fd115a39054cc1fd5e5fd1d5f7da52a59628b817f4b419267d22c6d7ecb51f)
(b 111
(k 0x4ccb4e922d113f4139b1a35f28893958cf157c340dcf64590e21d5ea9)
(b 83
(k 0x7aa2af9485110234bf458fb2d435ea8acac8ac742fdea869fe7d896bfd1d4342054a8fb0c6d344b77c9d339)
(k 0x96abdea8aa3a6d4e54729c485e29ca2a7a84e4fec3454a726a86bd4917c932434a72727aa6a8c9a292a0a72a0d5ea5))))
(b 185
(k 0x294ff2c45f46c12e2a8da0cad25696a224ca068fa966b037d1eaf35a3e74a9628eed47dfe81a4c9493282a3e8a9da889d2819ec2642f91ea88faaf184395671f769e6889faa7)
(b 197
(k 0x58c832b4f13fc1db6b4acfd45ac43e6528fa2223ef17494b3e48b58a067b2228f95e3b52b3f5164a48f7f88aa22e93fc8b78a069311347dda7fa227e9f278a724e51547c4362aed74a3aa7)
(k 0x7ea4c3d55b58cff2663e7e9e672a227c91320cdf57c148aa0a949ca7999a3fe227aa3a7e824e5a74bfc7fa227c9d27b03c9fb2d3e95ea7a3a06b1)))))
(b 129
(b 180
(b 155
(b 112
(k 0xc64ba3cb11bc29f1f9cb0e969068da8625a65165154bce91bd05959ec2ca6f295e20b32f58cf6ad)
(k 0x3dc7c9118c9922d031bc90a1242a5a245394191e4e89cbe4ef40d5a8d0de458ef3d8f252962479fa31906a1))
(b 161
(b 83
(k 0x2bd6274a2f2b1395799650a3b4b46d2103fa34cba5a3623d2f121c3a365635c7c9ca5a829399085655eed3d5394867e4fc7f1ae970b)
(k 0x5455af123c6f18c1851b3c6d631a0c58d066b11a31aa28b0a34155e58851c85514e54b469970b))
(b 179
(k 0x3c4a31ac1ade2ad19a82a5e8315aa5a72519226aa4ccb27296a9666a0a889f646d057c852bc4e945d2f32d2b414ed579ec4e5f296ac60faab76a3ab1)
(k 0x444d51e4a11bd032d40ed4694ab145882a5ca532ced49836df34b3b4fd0b1565f2b2a232b3dcbcf1056bc493669fa82a3623f2f46d4b3c4f717))))
(b 189
(b 155
(k 0x3c54a8b51d1d36c3392e9320a5dd2f959de92825e727d0bc41234a11952578a3a5951d52c74ce49123c234824795e8aa5b2b36df27b)
(b 161
(k 0x10b2954b0ae8d3341b57e5291e97a2c6f32c52a5690892a5aaf66a3a0faaf284b382895be4e945ced4bd1d4151a7b)
(k 0x10558c8b14d4b54c659d246a3a88a4c498f536c71234e53a4f13d99b1720a7c9d24b4bf3e53939490bb4e9499e2139a5be4e907fc095e9c99a97bb42bd4f82a5eb29da729f29abd4f70b)))
(b 198
(b 155
(k 0x4ecb436932478f6458de24c3f3f4fa973bc36dfa1f63a7491e9aa0a207131ed5a8d)
(b 179
(k 0x22a82abc990275b6bf2b424d165fb2cb17a9fb2d44458a4a8e896a7f2b32e0aef)
(b 161
(k 0x20e5666a964b063959accb2c444d7e379023b562828d68b0589f4cb579324893a07d958bc9d52c6525647a96569fd1a7b)
(k 0x20c414fa3f9ecad10374a0a9338423496359063787ac14ed3851b3d8a71711625b2b4748b2dcf64e92a7696ab1))))
(b 155
(k 0x25a8d2d415d1a4c93a8aab4631ca95986909626da3a8312172a0a084abdca7b3c6569c83da363a65)
(b 115
k0
(b 161
(k 0x1468305356bc4789466b2c42b8c6258de789628b0fa6a96282a5e468a58fe8d144792095e0fe8d284af3b4ca0a66f12c8d295967b)
(k 0xa68b0db79a567e9ed130999d67b8299a7ec5c5284b5fa7d9eb2b3dac4f1)))))))
(b 155
k0
(b 121
(b 107
(b 153
(k 0xe10ff888793fe0a81a4a76a3a06166cb5fb473a43eade4186f20cd91de869087d2bccd445214a44ea3ae135c042ee7e3f882a854b0e94eaed1330cd6ef)
(b 132
(k 0x1d6951fca10bb4142f19513484fa4a99a405fe50a1a6b0f16da8e2ec7f2fd05809d2099a89da5189a249424295ecd405053ae2e77)
(b 146
(k 0x428fb1f0e8826b0912bc824e85e8310a0debb4447d4e9865793277)
(k 0x1948297612d82a84b72643e522709de950b14aa74bb2fc7420b1f2ec9d3581ae0b1f3e9d2868c31f4bb3b8828fa912848530c9d3a432bbd06ed))))
(b 83
(b 161
(k 0x38423a818f96261a668f21a548d6829d23eabc475c28da5ea3a66832b4476968fa0a7488f1bce94159acb)
(b 185
(k 0x3c4f53b476ac5132ed293ccff264e12823b52b8faa6a4a223fdc25ba3a99c142be52fd)
(k 0x37cff2a952af0915793a3b9774720aa7a262f9965d9fe0c248a0c959aa8f2ec9d1dd627888f104654342b4b157bfcf147d272f)))
(b 95
(k 0x25e8f959e232962af474d523658b7c1e31707966bfd5e6a9bead03c61a7fc5ce9669d66f9b68f85dbfcf147e02cb)
(b 87
(k 0x23aa1829de1b334f11e2874ac0333f99b0135a2e36de295a7c285dab114378a968da8e6f8f18096263076c5d05959d27e9be7894b335494451d3c4e18082861a268da5bb35de4b)
(k 0x11f76962a1354cb0f137c4b28c8b9fe25aa68d8388fe66a84d7013791e06cf11fc3b4ac4b1e24aa026b43ab49f)))))
(b 173
(b 132
(k 0x4bcde8599aa59dc8f445130a6aee2a8eb8521)
(k 0x115245063e8da7a952a50592fe2a7aa4289bb452cd66aa425f90689b7c9c97614d76be62a37a0a6689ccbd213d5c20df4b24ccd4bc07737895762998e3e97))
(b 179
(k 0x41576419ec419e2a517682b7c52a5a6f93a8f932bf09caecf64e52f47dda52dbe7aa9c14cee35a266f91eab8ed3d63e3d52924dc23ed290f30513ebf12f2f91e7aa4e5acb)
(k 0x78a9ccd09389ac653c14fd196988ca29a1a8f9527b)))))))⟩⟩,
⟨⟨(b 176
(b 112
(b 64
(k 0x4db74ef1bccb2acb7264ad4043cd065f891cb515555634ecef51dba9f95a83a0209b285de91cb5150f247c7f3cd294ed434540596870f346e2e839be8f8f54552d65a0293)
(b 145
(k 0x968e32345ca72c465a2f152a44994e44a52589de9b06ea6d0e1de834f86fc4517498db224610fc492c54e7d0c64f844b04df36d4e7796291)
(b 82
(k 0x27c9329c3be8a589262ea6ca2a5a549968709f4d80fe86cb4b5074394e6f96315089289d27e93272a44515622f942a6853a7c9b1bc936f850bbc516589f24c26e2e871bd0120e8f9be80a9db67d)
(k 0x1e6dd09b43c5d4737c6f3bc9f41cb1048b2d4e58a027791e369151b50e404ef22e798fe4460283a1c44ac48733))))
(b 147
(b 160
(k 0x48c2a4ce4ca3a9daae53bcd5f29eaba5aa6850ac49f29c99a2c5d471235493e28e7d264a90ae9153a771f22e4395223a91285624d8b0aa71f48cf32c56341d4ed9)
(b 130
(k 0x1e66343a8ea929c3bd52ad)
(b 178
(k 0x27aef2ac8ea7cad3248529ca1058c552a4b53d2b4cb50835a2b2d27c7d11d4f96243cf5527922e3caae659de8e91d45cef1b52b32e6623b173bd3d2a52b2c5b291)
(k 0x79ac4509b68e996551bca71b68ea0ea382ba9e3e6727c288da6583bac4e96d9e46d91d22ecb36d225695236854d2379c74fb36ccb14f1f41c54db61e6a4daca9a5aa2a87614ce3a65c5cf315))))
(b 132
(b 94
(k 0xab90243aa4a326408f98612253b51526446e8e99aae0af431fddf2d338849f46148ca30fced265b2a7)
(k 0x13b2d4a32849f152349361de6f21c7d3cc24a702a54e49984d24396e519362a48726cad28c8124caa1b2a71549b1e4fa4fbd421d520c296a52a7155424f83ba9d32ed))
(b 122
(k 0x2c51236889549e436e3e348aa2fa2a56bd454a3e448a94c936ed)
(b 107
(b 82
(k 0x23b1b27a8e8fa88c25070fa23789495be56a3a88cb453dbe2931d83a065495a1016f9f62315)
(k 0x889f48d834c7c9976a2a8498e1862292896b7d072a4513951d535254899c494dba38916f9ea83a3a27d0747ddad9))
(k 0x12b36cad214df047deadf475927694656c1c3653e56a3f1b))))))
(b 173
(b 184
(b 100
(k 0xaf36c9b20d611b555534a13b51d15f072b415e9b6d94e56c444c6265d8da7d8a4c4caf4453d3edbe56b9c4f54e4d95ea593214edb204a95049b47e268885aa1df6cb)
(b 163
(k 0x7d6dc444c90e3789b2ed4ecb2fd07)
(k 0x284b1041ebea96f91f26cb14463a7d86dabd41658df36d4d1cea904da66267d8c6cbb49e422689539564d91d32d32569620a19e9527937c6d32e221373d18c9337ca952c6dac55f33)))
(b 160
(k 0x5dd34e70cb539ce4c95e2bc2ae9b4267acb2ed3a78ca473c7507)
(b 188
(k 0x11388a3e5f99673ccc27aa7889965d9ce9d)
(k 0xaf4dc2410e9b27ca72c62226c26e2e7da52cb41cb139e12e531c9d143849766589cabc9d899e21364137cad1cccb09d57a44697d850d966d8da4e95a16ecb36c94abd370937e7b25))))
(b 161
(b 188
(b 178
(k 0x93b74a746d1f0dd1e4819e9229b029e3e791fc8f3484db547932cfa28d22bb09b6a879aa48950cd96ea0eb1)
(k 0x8393a8da2253bf51332c9e89eaa4891629b7ea3e83a26d54e46aa068d97e65853decbf32c9f11f53a753346cf336626f5))
(b 196
(b 182
(k 0x9f274f332c4789b79a0e7d95457e26798275b679588899fcf309b57ac4dfb29f4276de1ba99a568f29d13af8db2bcb158ca732de73d)
(b 178
(k 0xb12a4d24dab5390b18382c4fa4d9e48910cbb27a488d29d6eb6c4f62ea694e5d853aeee264a6acb)
(k 0x32c8395a236a937d1f26d2b354ad899f626d0709f4193653a3e649031365bd44654248a4a819bea184ea9cbb83a3613d495b71740d4341d1b578ad37c9b49d4348d0746daafd)))
(k 0x44d4e5495e29f3d44d370915e08926d5f133ec6d2ecb1a89aa16ef53487aabd220ad6abf4224dba7afe47a3f0937e7a06989bd53d2440d37165c253b25)))
(b 170
(b 113
(b 112
(k 0x107a2b953d4540875ad1dce6ea4a6acb473a4a22e8340c1f506a2c45194950796b6c1ceff41e5a928e753936df)
(b 147
(k 0x25a691f422e7d4754254c552504a97512d5073b6e2a548abb6d1d41c224a96d9e57596a4a9111d44a2ea293e2f95a9281e7124db6d2b27cad4942a5423791792a0e4fa265a9d)
(b 142
(k 0x23a912a448dbe1be6f2a51256cb4b7)
(k 0x1fc2eaa714c6196c1d152fc4549d29cfa2a97f111be3782265adb2a4bb394953c88bb6cf5424818ceaba668ba3b2d48840db692cecad37c348db2b4de2aa221bea11a4fa43cb53ae7))))
(b 131
(k 0x4b5766d444893550744c376127a9ce92a2adb1137aa22df)
(b 107
(k 0x4744465a5688917d3717276df41cf339cdb06daa4f26a81f5cf156faec9295e6aa12999e28a9e713)
(b 101
(k 0x4ac9b44cdd474bb0a13f92b7d8d55d86eabd114dc5c1beaf3e8275ce7d7d9225d9ab3b)
(k 0xe796bed1d056b04fe25a56b74c17da3a0af9eb75252fd371704dc465a8e83fa4a37aaeaf1fed52fd0746e2e6f9310d6892ed1d3fcad37dce93)))))
(b 158
(k 0x45df658abc1bd034393e8f94e8d9ba489e27fcb4c709ece62e6fa7e8f9e215f1141df715)
(b 146
(b 182
(k 0xaa4dcf52906eac5e6839f67d010f2389962a9bcd0710e4dbee5aaf0a14a4a72de5a928fb45c9b3c4a747e7b0922e2749b3c53b7d99253a0f15)
(b 178
(k 0x13ab12bcb70bb429224e9cea707d4f54e6e881a0e53a7533365631d04ebecbb7386f3ec8726e3e6ec8c8e9967d93683a3623b3d1fd133ecbb6e8969269b2c55f17)
(b 166
(k 0x5b88fa1c9911f4ea9cb796c4c73a5a8fc545793276854d04af264b126cfb2ee5b1716227f3b3cc14e7d9db9c276a773c7cd989c7535)
(k 0xe75897f1d4651b2bca747c263132ee3b07364f102271d53ced07163173651f26e061434397e58c8c9f13a9d99678c5df715))))
(k 0x514e723c9b3c5071154aca92dce521512275963698e6abccdf))))))),
(b 180
(b 169
(b 111
(k 0xa555d0f057529fc4ee2e9fa5687a7c0d69f1de766089dc3c7f3d9372f256e71434bd163d8a2cbd139589d5144b53aa2a572f544994e67645d2b4e537445e26f)
(b 132
(k 0x25e556093a8f0551fd42449324ea2c25b172d93a9794a0f317534a694a8b274de9b)
(b 104
(k 0x11f141344b67a81121d4dd54de87c94519eae7465390cf5881e6a65b4d9723028496d194e42b8d6f52e5172f)
(k 0x13ab14ed171457aabb2f1e27ace422e4a22f4522e7273a24a1845d0c9b4ae5ea8a730f))))
(b 134
(b 181
(k 0x12d9da2e959178da733d1094e4b68dd6d0703dd660ead9168da764da2f51)
(b 163
(k 0x8bab51f46c9b11b9fa3e6f25683a3e15b5f45ca58d9fc23f7145e368882dce509529d29f)
(k 0x1bc8f1092ca829f8621425d41c7d96a727907d5091e4d94a4c8c24b4f3451be65a36768294d6cb84a720aa6f2346b1d49956a2c0dead8da06979966f9daa089b1eced32c379424c8f23fab65a9d)))
(b 204
(b 113
(k 0x12d21e4b49d95b9cab26c5b0c14ac9b2d91622843cee5b22d0e0eec126c8b4ecbd39)
(b 99
(k 0x8da1e65974ad2242730f78aaea1a5f170f11baa27e8ad1ac511f4ed37ccb3c9bca2a22a8a129c9a230d43535114e4b2a5)
(k 0xe717d42ad28d1718c9f05952916af8914e9ce0d659a948939c6f1855a8d25e1229d44443ca578c6d3932d3e4794673abe0f2b306f78a84552248b28c9d08d915120c4f278a955a7f)))
(b 113
(k 0x72f5564acc3c7a98245b9c0553d9135945cb9959170712b73a629c9564dc2d2f)
(b 183
(k 0xe72364e90e9c91b5183f9bd2f4e5371f0fe4faae878a0a9af5929415353b1bd1f8d8f50de52ab4cb3a5cf51)
(k 0x78a8c295469d09d478a546c6f3f93e0def54463e2be911518dc5c275222a9bd0f3a6b29b39c1367f3c89b459a24e9832f))))))
(b 196
(b 99
(b 77
(k 0xfd4960697a468ba3f3f3ccf53e50904ae233d7ea267ca1237088cf606849e6a1a3e47cf389a364f10337c9678a36978f6689fc117c3cae4aa6a5e888154798ba848b24596fb)
(b 181
(k 0xbf0bf7d962a89517499a304df44cb1979968d91c7e9f2c49628585fb7c7b2c4551b67a65a0c3f4f9a896242ce92c59a5f81b4ba4fd4cd742c1c4ba3eafc632c67a5b)
(b 85
(k 0x22f25444fd42c8b9f695a668596c4fc9685a0c1755a449963dd0c81a167c9fb1b22e81a267ca12ada372f)
(k 0x22e5f9d23f2c53f21c773ec36916679a23d956216ed2b4df0ee91a1658d5ccb21a7c42d114252f40cb68da3c2668596d1b6f8f53a59676a3e4f))))
(b 113
(k 0x28d3b42cc119e519425593a8ca5e3b84333ceb3ed3342cf31fe1e7b10f7ca0e85bb425f0f7ea068886f1647f45a16df060c3d0722dfa216a30f69d30c8b889da89)
(b 134
(k 0x1dd2b1ecb932cdf13a45a727ea2285a0e8790f74a7c13b312f9322751142479264de7483c6128d1fa9d3a53e27ca12345d3fab4ed)
(b 169
(k 0x146bf3a4db2b4448f0f6222a1afd470f4bc6f13e459d25c932cb13abfaae73a5e4c8a1ced0f4bd3e0f22d2855130c9f10455264dead)
(b 183
(k 0x8922c990c3378ba07f3d9741565e6f4e9514c97ead244e9131959e63a61e1e2ed43d1b22cad1ecfea31168da56788f68783dc6d3b43cf122cfe859d29f)
(b 92
(k 0x51c4440d5a83a1e8c9da7ccbd0925eaf912769f28481653a6fc5e221b4ed37cad5fcf4e9)
(k 0x2b49f2748f2444f55ac113a488fa8b30c21f2b5adfa37a2e78a168d9f2849ce13ead22cb90599953e7b9791e7f)))))))
(b 192
(b 99
(b 181
(k 0x45c162e188a325f9d26691c346227c9d25ba0c216a57d9c2588daac9226696e163114d4f142d595c4bf45e7a5b)
(b 85
(k 0x7ac5d393e5114251f4ccf111325c6c30d177a96e5c54d849d35122e2194a3c9c245a1697c0c0e2a54e8ba5b9bed1)
(b 77
(k 0x4be47090f1ab8af1346c7ec5c27a4fa7c0d2b0f17e9ea7ccfc67a7e29ea5819e28fa261eaa8b2d39224ad8b86b5fcf14fe56fb)
(k 0x46c4f2ae9fa5e0e2a54fc6d18cb68f20c1b50622efb4fd392c4e93aa36278fd3d495becdf4250b2b96f11d3f3ed2f084cf6a68596cd69f))))
(b 113
(k 0x87add2b2448d30ce10791c53a32a94819ea3da2287a16df09da096e89)
(b 134
(k 0x15a9e9140ef7d84b2ce923437d5a3ba1319032a8461a2a12b7)
(b 92
(k 0x56b8539424a89f261a128c917709fa6d186b70da448fd4254a6f9c2d1)
(b 169
(k 0x8952a2c992dd0f2743d4f64493a1132b274a536a8c6f23e3b8d62f838a748b658e945e1e2dd4395a7c4f8be4c91273878c5d2b40ccf3788bcec9fbc48b42cb939cfead)
(b 85
(k 0x20cc314da3a8d0f32c8b1191f9eaa691678838a953a65ab4b7109a595a5c9169dcbc3c49f3b972479461ec6b3c59e1034255afd445123c5bf3d)
(k 0x30ccb1823b93e458c187a3e6f852a7cc139d0f22c91384c3899c4a3)))))))
(b 168
(b 204
(k 0x4bcc139ca31b48f43c97a228d91f4bd1146cb2424da689dc4e6220f6ad22e5ecf13995a468f8de2b70f4449d1ad3f48d333465e06d4794b4d5c50f2fe369b)
(b 202
(k 0xa6cbcb7425111117dd544bd1baa89793f67899dc839065b8da5691647846ab65e48b3c9791b4bd3e51c7c53e264fe3691a3e0ff134cd1f46e5e25f5d30e1e9b)
(k 0xa599ae3134dd5548c52e368f8c3504b7898c351cb715d2c96f5142d1f87cd418755188b268a9a8496f11)))
(b 160
(b 186
(k 0x11765a369da73132c44d91679a1e83cbc4ed3584a069c97e1415651b3b2fe373d)
(k 0x544fb130cb98809b3e9e472f547c8d55446afab4a5e4eb369a2facd02bc6e9ab2abe8b9964eb1a5911f26e9a6d9ec2541))
(k 0x97e141ee2e9583cbcc8f6f826c627123539424a1071269362c9f54b11107384534fa45cf19eb44b18891341d1b7e89e91aa526c5d2dc1363b945220ee9f2c96e30912cb84cd4f5))))))⟩,
⟨(b 124
(b 167
(b 73
(k 0x7345d3155d0714c24e6f331399bc2c869ae98bec9b0fba5a6ead92683a566f06f689da8c9369880f29b9cc5c8baa63da72259262bbed3386b74436664458742c85c352f50e6e4dbe4df)
(b 153
(k 0x13b3f8ae4fc3517484fd474859fa2168f2ba42259ea56d0d26d1b3d4d1484df03)
(b 169
(b 180
(k 0x1026139c8d22c3d8f22b91b030a24791a3c8b2dd1264f8d64d916448e2af107a5a569b9164dd2b515534e5ba16edd0f247d2e067e9254a539515214ae766f)
(k 0x1194860657b94554dd40ca613b8194cde4f9165788b444dd2bc9f276620defd3745742c9f35d3725))
(b 177
(k 0x85a7c4f22c5f40ca351c16cbea39bc99911374f9858de45a06ada8e7f07cc8529475314492942e1a37)
(k 0x8d3792647916530377ca228924a88cc481a164994a57a670d21a6891b4a593595211a34737853d511ba526f0af0b8183fc3c7927c1367f87a667a95d5e07f9ec3423ddaa8a6c3fccd4742dbb17)))))
(b 179
(b 89
(k 0x4e47a9f278cbcdf03568ef9449ea339be8303caa5161e2a922d31579bf07053445f67a9bee726c4566e2993786836d1d3697a0673a62dd)
(b 101
(k 0xf10c2fb20d013d40dd0d26e4e83be49d45cdf)
(b 73
(k 0x1eabf285273ec8309373c4417e83355124da0ef9027435f69ba5e80a0edd45cdf)
(k 0x3ec7c9ce39cdd2bdf69309e838867d9ba570dcdf22c4048e7ca2e7d9be098b9c4e83a2efb3d54722cdf3d898c0caf374f926d26284834c415e9386c1c9b136dd37cae7f))))
(b 173
(b 147
(k 0xaac950d093939f6a38fe454fb485474950f43be517)
(b 112
(k 0x9b24cfb1369f3c449ed2aba1e789363d5be22c9b3c5f66f10f718931bc7145906838fb43de287)
(k 0x38c19df28383961e6f1fcfd21cfb22cf1889bea1043b96068a9e21479390ee588a3a22ce30ce7da6df2bf)))
(b 147
k0
(b 155
(k 0x7aabc256e722e1e51c8b8da26fd1159ba4a4d9eb030abb9d43438ce4da8e09b2ec9e36f90af9be5a72a2a4595e86843a946724c7f17d0d7cc1d17)
(b 143
(k 0x107436521475ad0f0719e22f144d1737c41d5ef500b72524abe226f9427aa2a8bbec0b6fb43c5388a3a9293697a363ec5346e0e86be4ed)
(k 0x2227ccbd0d494df46de2819cefd41cfb14540c874ec9308a9ece61312a5ce6fcb68e8693b7d9bc9b7e95f17)))))))
(b 134
(b 112
(b 167
(k 0x13d4a4970975bc950737d194449ec14a909d388c2498593c91639849b7cfb2353713a3a91a573f83995c9da561668a9cbec9b378b72352f0d)
(b 163
(k 0x10738d0b126548fe4d9be4bc54ed071888b24d8ae4e9264c94a3c92d71a36749071fe170d)
(k 0x10d5b9c5554e4a9234791b535465051154467682a1a23e166ebed0911b3c93a6ba1e94a128189ec6c9b4353b41e02ed)))
(b 100
(k 0xfd41d4281a4ae342d01264fb3b44b9329d898a128d285213ec0fbadcc49b84c950b81bdc06f8bbf49743d0774a12819f60ae814851d0de90c351926deedd)
(k 0x2069737bdc1b5ee78a1a729f679045d07819bdeeed)))
(b 114
(b 112
(b 89
(k 0x3c67a829be5d13d989be859b49b092789ea3c9368d12580874c952f41d111e4a68286d4db94398d6289162f8921d2433a875308624c8829348d26cf30d)
(b 101
(k 0x11a6d1cc990fe2187dc251568aae751ae0eb4135c571adf69783fdde1679)
(k 0x21e479d4458fe8d1e415d364c91a4bb8c0ea992351e2e8c2428f235b5c3ec090b4753c92e458be4d87bbec1e4ae23a0e1752d6f9e30b0fcfe93)))
(b 92
k0
(k 0x126fb88c2ca322c9f38c4461a4a91e459464fbdc215326fa8410e793687da864394c9b4c5a21117badd3d4b47dc15153b58edd04998f1180899719ae969ba126b722c0db2968a64dd40d3d7ba5cbf)))
(b 169
(b 89
(b 112
(k 0x86c1de282a7611583a76f13048b88b5d2b3741e33343d2e81aa69d860a767f54e8615315435bb0113b0cd82959ce6ec5c12c9e45868d8c8b24a96b7c8f7393614d3322dba879e30b)
(k 0x12e7f68c448b28c0d1889e46122e16e722e43495a768b9fd0322da28292e4350b26505254a14b4b72a51763b7482881b9cdd4ee168bb54bf))
(b 104
(b 143
(k 0x23422f257a894a32f750d0786a0aaf284bf)
(b 179
(k 0x494f70341c3ca224c916f73e49f10d3c87f435a28a9aa4548d4e91e45b744989b14c9f0ccfe458e635896af)
(k 0x25715435cefd3a4af0789166f578933e5bb0112b484de1373f916d17e93a0df0d15ce505757a3d32f7)))
(b 167
(b 112
(k 0x3ad95cb194251125685847caeca1647194c345949327c6f4f69e0eb6542c5b25)
(k 0x27b11594972748b0b72764a9e88b9bc571ee1a7eb74a78b28fe793d91651a022591e4b8d127497234ae24a909fb43252b2cacdf03))
(k 0x2af0192a524baa682a16af26680a2e85c44d5047c0e16a993ea39e2dd))))
(b 104
(b 179
(b 112
(k 0x7f45c1fde24989edf3944ea7a449ca838f16f87b9c499164798695c6e9069e8ba09f2f41e1a369ce87)
(k 0x1eedf39c7b9164391a6e8ae4f815e06f741c8bb74873fb44f93d419df24c9165487c9b5aa3dcf9509ce0cf0d3a41e43d868daf939dbac7079869f246a0e0ae7919c9f6e9ce9d))
(k 0x1e5fae345ca14051109da2dfad52fc13a74c5dfa82a0e0f986a3ac71cc6d21437a7602dd35c0a35337e020ddc60df173e5ae20a369e420ce23cc350eaf))
(b 179
(k 0x63a649d06781916a110333a4ed5079689f263a8edd234bf21c07f7bc5c9f374ae099c353d3fbddbe4cd0eaf)
(k 0x57a5c57a5e879aa5fb8cdf37503049a75ba10f4b9bc8f1e49f24c4ba1d5e5fc04809ea5f9fa88a0717))))))),
(b 176
(b 189
(b 108
(k 0x13edd047c852e578f27aa069f9ec1dec27f91e6ead41e4f69b0fe3e912488e6239fe6e936a7)
(b 116
(k 0x3d9852e7d204538f63793e3fa5425d4e4f95e8924c18d123f9029b132409ba579128f)
(b 112
(k 0x11e4d8da4f92644cf426d323b912e514e4d93e49a9a7d)
(k 0x1b52e9103ea7ccd489028e83ea448f134792ece54cad440828d34fa7287a3683db14dd5341767a8f4baac1133d488dd3949b4a9760ff4317cdd3054d26d6f0a4faa7))))
(b 173
(k 0x26c4cd825a85aac4634dd0ca923c9da5ea1a528eb7c56e4299a46948a3c8519475235ac1c72a9699a9aa4a128ca5e11f295364e1dc612546d2de42ff)
(b 197
(b 108
(k 0x58642a49728e9f70714790a32b0a46ad95e2d5f6df3741f6b56f9ba9b)
(b 99
(k 0xb12dce51dd1d3fc3ea3a5bb74c9)
(k 0x3055e4fab6c50895b95657caca70835a94f0707f55932479725553e53b740eedd7d85aa5cb7225212558a53d0c4a5f293926ff07d29c97aea9a578da558f5485458ea7a16a7d4f5f6df)))
(b 205
(b 153
(k 0x835ba54ab2b420d6a568fe9911d83a4a918fea70ff4ad525795a558adc756264a3c27a5ba3a5f25a469b)
(k 0xa1ab4569364f84dbe4a93ed1f2b0a94193e3b94e4dbfc0c28f27d065c894bfcf658858a0c8f1dca94756a2a5334a5254754f07))
(b 101
(k 0x16f3ecc548cd93bc8326cc1374ff0a2dbe461534535d1d534df959ff071822776f28d3d51cfb959922ddff27)
(k 0x3052b49cdd12b3dc1c28aa5a665f2c60e6fa763fc1bd472b374b13264e1276fcf4dd41c93a4277a672b3e6be8f))))))
(b 188
(b 99
(b 173
(k 0x79aa5232dc9d2251f15b6fa3f390dfa59dc1e68698a7297a7eb99be8fa964716a4c8ca3a8554e56e61cd4545be5a850eeaf34e47747cf295)
(b 189
(k 0x2473f1dcdd28d274e51712e6e83d93d4e5195303)
(b 165
(k 0x97a446d274a94cc29cca5a90627e4b614b148ca33cc0c56d2b90aae84ac6a9ade155919e67e2872193c4517)
(k 0x6ccad1f5f12b88ade4fc9d173754301faa4b729cb148dbe608eea19ba8bcfc81afe60ab6959bf2f))))
(b 113
(b 153
(k 0x4cd4b05f419721fad55b1cc20d2a4bb2481a02a7)
(k 0x113014bc8f4c5432b47745ca90a95aab607edd5cc1c7309598912538953ba32107331cc97a69720a744d6c731dcb90e6a950e221f40f5722fa549d0bec2a225ca24730952067e6eaa4f2f3))
(b 134
(k 0x256ab28cc110160a0695a2ead47c316860f2997988150cb983847c1c598fad425e7756e0e4ec5f56d01305337982fadc81a0e80a55196f8773045f45e3ea7)
(b 190
(b 85
(k 0x41dcaa705156a54c52740c2a77993a47adc4cc965a8f66e879c45075c8d21e711404e6a9)
(k 0x20e992750127c2aa8979a0e4e8956fa9c0ca44adde697a023ba6e8398a6f81ce223c8be99bcd0141d5263))
(b 197
(k 0x91329beb53749f4e4770773063eaa9863e9066fa9c405e66f853ccd4517b6f983393763e29ca956cbe2f6ab6281ede66eaa49f315727f)
(k 0x2249f0553e8da6eaaccb1e4c32b455a4a3ca74399e66fa3e26e7347cef88a02a9))))))
(b 192
(b 100
(k 0x56bed1741c8883edae3f1191fb349bb7a067789b8bab28f07ab7e0e84a4e419828b98a9f15588a42a199a8bcfc2d60e2d46f9365abee32539f23153150c7da6e12aca2f2f12a7c9eb1f)
(b 124
(k 0x2228c8da9b24c27e228928c8119a4d8889e49b58a3e4f94641cdf47d4e95)
(b 156
(k 0x3ed074a4cd1f683a3e97a547da0e8f8da51a64232fb3fa0e8f96245cfb4d912af)
(k 0x1191b425e518c83f9c4da4cabc892ec952323a932369024497626cb5484a1a0ea74dca347d2a0cd4cc64f51b47927c891c41c622849ea36a6d5ecb))))
(b 168
(b 178
(k 0x16f215353d26c16f4d93a6e95a6a53a6690bcc13b655ba9b2f)
(k 0x4f40b8dd6732f80826eb33925c799e93b1f2c45b962b29caac81ebfd1f194af56457a9a2dd1f226724ecbe52a5c1c6193228912809223e8da194512656e4e8f321))
(b 160
(b 186
(k 0x7faec8f094ac696baa5698a6ef3485354f490c7c4e95e0ab9cd756d2a57d2bd51838e32f)
(b 178
(k 0x9e9563693a90a5e5dd34369124d922af194a91293353a19a5948952cb)
(k 0x4e45753d2763e57c0cb13fc196ff2ec65b2826d1e8f99a17661b3bfe9a15e8f9ec5c4e86236a0e548a6933071f4892a5cb21)))
(b 156
(b 182
(k 0x2248f2b49f112548da2a8f24a8e21e46d4cc84485e656a0e5ba4eb108955946478f21554b9543d1b4772aca329d322627947c8f5d52acd2569393e9f899bfe022435f798a74e4af28e3e9b)
(b 186
(k 0xa73cc83304ad31466c7c9f23c9b071579625595a4c9520af9ed0d2f3cd4b4dc044de02549964fa3e2a4994bc95514f20c13aa3c9f23e9b24cab14b479364fa655efb)
(k 0x16597ab29cc5d0341c4da9a8f9f623e973cc7932e0612a9496e549334558575053b34c234952107614cd644f94e25e69548831947d1b4a94cd360f21)))
(k 0x2249526c992bc29d2f4a84dc8d6e57c24136915395e4f95a97c6481)))))))⟩⟩⟩,
⟨⟨⟨(b 97
(b 197
(b 168
(b 199
(k 0x26d0946ccf47c2962694ce4e943414af34a62a7da4e8f9d355)
(b 212
(k 0x2fd575052d5ece518cb704d8ab84184f65591a2890e46c4114461244de5449145539385092ccbad1)
(k 0x96a750d294f5394b711574a1a67b44e11ec0de8ab46beab9c27494b814a43455f18c8b2e9d25f94b67)))
(b 170
(k 0x9b49413b738aa6a46d7444d038acf483a3693aae81b94b72329e8fa94a2a669227491946eab2d236c0aaf0d)
(b 166
(k 0x1713951955545454bf2dc45e8a45aae99cb5351158985fc553aaa9c34d2b2afae24c872a691628a7f2754b0d)
(k 0x454b18534da72d1c2968ed12de1265aaaf3494544e94b48b3849d8c8d118cb74b6120773d8da1fa740c29daaa56d18a88b8fc634a54d22ca5116a29a27b116689be1afb))))
(b 157
(b 136
(k 0x25283c54e947c4a46f7cc351b12daaa1a37a8e83bf513)
(k 0x22af53f47d1b5092dc7c94a1897e949d22472d435fa7dccc535f281a4a868294ef15435fa848fd2fc99295ea5ba7436a0e86a121bc7b23dfa898599b4997aa068b))
(b 165
(k 0x7ea74cb8ad0d174a4f94241e2fdafa4e89a2f1b0a3d362a7e91307)
(b 189
(k 0x4e632a6a52848e94a54d45e4afb282839078aa269a896d65175342659741117a2ce61aa3a5216f2584bc43a9328ba8e438c62823ac8d965bbd441ebe5fa36999d294836d04b79c8a096f0746e9af9)
(k 0x3f50d1fafb21b174247e9f20db4d3e50912d66c35e30710d3f6be8b86066e84a2e70c953d3e56f465f621afd83a068f29a86a528ca06053a3c6d137c9d2252a3bc60ed3)))))
(b 111
(b 157
(k 0x2942765a81a7a85bf4e909967aaa81be44f54a5090e46a5a5bc241e50e509163d99e449320defd264775353b151294e8771ac35a1c9d3447f528a13f40aafd3ca943d54a994a4de7487f0d)
(b 77
(b 197
(b 100
(k 0x1ecef22af541d032248aa7a968862abf4cf079b8a9aaabe416afb2a8229e45952a530d)
(k 0x4368a4326c39532469123f92d435421ac7f3ec1f2d5367909926df683a06265f28488650b444364e3d9ae1327b35df6838774f44d224cf3f6268b))
(b 177
(k 0x1150997ca2a7eb3ce513a0fd52933514a69f0d)
(b 187
(k 0x4550da0bd4ef24ef94a453cee869defd)
(k 0x50d153e429b197d943272819ea25b3b4a4997dd3e1acb34c1ea7e9e34f89a7e4fd3b4dcd38183ca2a70bd62e22f271ed2b3c53b13a4ca128c99e4d9438189d26c73264378bd3df725))))
(b 85
(k 0xf6792148921c7125a3a96e2a90ea107ec54f938a748d0fb2ba2e858f53bcfd8d8f643886c64d12260e28a6d174710669d0aa5c8ee28872da50d2b8d67909b7da1286b465ea5)
(k 0x837a93683886bc5033e46b21a8b2369b2b88bbd5073c50ed3))))
(b 132
(b 180
(b 93
(k 0x129968b637a0e2cbed415a4e73a4b7097c5caaa694af5)
(k 0x3c532b90913b9120f1379dc831fd4ab52842256a5089e7393a4ca2c7da2e27a061de7757cf13f8f53c55711c26516749de819f6a69be3e1166f295293a65e9b))
(b 166
(k 0xf69b8b913378732d2948992f47d034da2e3bc942872f5285ccbc6fa6a2e43a3e26e8315)
(k 0x1370b0a2c7e0650d1f22ca111f729c23865e9b7dc64e73cc2d5e64bd5f45c2748b8cd353b16a45ca5f715)))
(b 104
(b 180
(b 157
(k 0x58b445913c631fc22483aa9eab521c2caaa8b)
(b 197
(k 0x43bd41e5365a9f629eb9459bc7b0fd9987726d163e90a4e8b646a3c137335c8b491ab95ed164e8b1bf5a27f)
(k 0xefa193c83077abf437da6e93a2e8f9fc7ab4c3f6aa3c8997a9a26f0fe4d9a6379de2aaf93bd1e7ec6c6891e1a27f23e72959a707)))
(b 156
(k 0x25e94bf51f45d073d428ef985a728da2e7a88b8190346dfb25068d0df681a3683a3e25efb9cc6450d073fa361dc9b23e3e8b94d798a19fcc126ccf1ee5f09)
(b 168
(k 0xc34549d11f9c9ce234e74bc8f12f8aa76aa595f49aa9a8a93a849cebea4af5155948fd46d29494e78aa0e13d3cdf5558483c6b2715c48b3a5292ae726d)
(b 184
(k 0x8326cfb23cf31f65a4bf494e77e9a278cf41e34d36879d14fd3c6320ef2f2fcf122dea534fb4a4f13a4fd689f47d9fa7a9a60de9b78b0c11f2f1bdf6839ce2fdea0e2b523c8926cbf46dfa9d)
(k 0x9ea36f341d553a4fd1a21df3d1b4788db1f23d2f849ce06d344e29d7e9861374d30cfb425033f5eb25)))))
(b 90
(b 180
(k 0x22f2f7da6d072c4e70b4964de9da52b2bf426e2e1bde28196294ce4e9)
(k 0xfb12f7d987154d5034f4e13945ba5a72a6a12fa3cb5174d6e21cafb4b653090ee0ee6f97a3620689cbd0b41cb146cfe0de9d2c4c173897c55093949141d1b39c1235f92a3673cb656fd))
(k 0x5d3fa367e9d2318964392537a6c4351e488fe4c93a6784363e79c6cfb1bc1b45946cfe37cbc834d87c92250cbc2131f8d8d11b4de1bcef3d4430f27f3a4633ee5e41a6d079c9167b)))))),
(b 111
(b 102
(b 85
(b 161
(k 0x1bcce5b38c1b26d0f1e4116875f9ee46445379547b0f78c9f292a22114f73c87ba333d40e726a9ea810df8da569da161d9c6114f717)
(k 0x1a5ea30a0e739d72d3b4e93dc1bdee9da2e6b9d711029d2d267ba8e1cf0b43a2e4352f3dd1726c8b37c0c73a16889ee38d0b41d114a4a53a4f712f719ae7ba061a236811bcf74d9a6f9))
(b 77
(k 0x12d27c7dc5cf541c4edf6839da7e9ead734ce711a4d9f669a5ef721a7ca0e899133edea44dce2249b2268b39e06ef21a8a90673833be4f522e5e4345330606e3)
(k 0x9f30bc4f739c9334c1cf0b439ee49c0c19dc6859ae4f8574dbe41b93e81936339ea1c6871ddceef0ef17c5e698b64989e8b)))
(b 92
(b 168
(k 0x85d551b27d1143d0739c204f24991630c340dc933c8e6879169b0fe719268da164fa1e93a0624dcecf)
(b 175
(k 0x399547f1840fe9373b441fd262249b16c93379823990e790ef4da76859c649a2ce123268826dc34f4c49334d2f8e8613864a908499e52143e1af7)
(b 154
(k 0x45cfb07f40a222970726e3af738ced)
(b 161
(k 0x20e4fa1e309f686d7441c0ddee9f4fcf21861e36917390de4ab9c879f67e92a2249f1ac953c9167f)
(k 0xf146d0723683a2d0f96bf4e73dc68885b9df690a1e45824b5d0b7882996c3757527484e743c4ccc237a1e7f7bc44ed)))))
(b 122
(b 96
(b 91
(k 0xb138c6bbed1343cf117c7f42c26d2d3ecde3fcbc0c512789ea7d9f2d3)
(k 0x9b24c9f1ecf70fe4fbbcb107ecb529445217c9626b9ee779be45093819ea7c9fa399113e5073383ac0cd7444ef474eb22a969ae77becf93c8e33ede26f))
(b 104
(k 0x3ecf70794991242a1643c0c1267933ce2439063b8ba34be41fd127393e3690aef0fd379f6699363f8d738c3fbbd128b)
(k 0x40cea53206851dccf1bc0da6f22dfa889d6769ee893e43c83fc446d4488a3bd11429f29f0ef7e8ea14c6f819ee454f13dcf5429f29b)))
(b 142
(b 96
(k 0x10b07f7ea167db7d111f625a6f3bd1734dfa909e270a24f73e41fdde7e9ee222d73f4de9b)
(k 0x3bce11bc7ea229f434699ee70a4c7b86f2248b7e9ae789ea0fe811e489102448f31d77837a6c810294d9e48b1a5f2a5))
(b 91
k0
(b 157
(k 0x111449f279112889fa4383ca2455779f26f1624181e5fae3444ef37a5488844a7215444de58852858888df2b46c8a9fa96b8c2c60696c2cf293)
(b 82
(k 0x44c0c830979bd126fa541bc676986e93040e9e27a2407d125b1ccde33a1e9b07d96e227c9de1ac6d384754da7c7ea22868b230966499f27090211d70a066f114df3e52a7f)
(k 0x49904888fe70a1e893e4df))))))))
(b 113
(b 99
(b 167
(k 0x10f1c4b710f468de892fc2261e379a62d9ea670fa49887a5e57355f2448ea379de9121a44a4a799c22724916e223e9f2445274989512a228b27513c9e9ca88a4a86a260679)
(k 0x245fa751ec81294475de79a249321e49916454ef08bbf4de879e676c0d127a8b6bf))
(b 96
(k 0x7998bdcdb1dc89021bde16338fe718de968f93b85b3ddbe21661449c28307f3e4ca6f9ce70912839222249119d071fa83912046797b9fcde3e9ec0de895f87eb7cbf43c37a265a42d07225a68b)
(b 104
(k 0x1bc225de2d91a1113ca24de7b0e714cf33c886bdcf341d0f42df2379122066338c6f3fa0c1de433d5aa8b)
(k 0x1ee790792da0c891f49108977a8641877a45aa5f8fa7b1122343f922449e4e13d5eec10bf7e9663e9064686da3489839ea8b))))
(b 104
k0
(b 142
k0
(b 114
(b 101
(b 167
(k 0x444fb90a1a791cc184f2d30f9368b6489828d3d40c2c11e47d888f67e8811ac5b41df241d11709de7f)
(k 0x3e4ed1b4ef3c4e11e4930309fc7946e1e838ef769bea134c368c2468e6699f60833ec2cef1ac7b3f8b6086a11e4408626d1f516bf))
(k 0x1167b1fce33b442df26b9da8b9d2819fa8887cd54718f71f071cbcd721a370d34dee9333cdf))
(b 102
(b 91
(k 0x41cf91fd033d47c9fa7ac740fe9f88c3cdf)
(b 85
(k 0x2249f1bc5f24c445fa7789326cd339d0743df27b37c1ee8a979064790314d1f1ecf9499be102ef1f46f086f949536f7)
(k 0x7ba248f1bccf20c871073d9c68da163e51f7ba4c38c8f27e3611a9f224778a23da6e2222e69a4c475129b3d4e37b9ccdf)))
(k 0x4ecfe61164f9107309b2429c2369f2788e68d0878ff11448fa7c8b2408671b4278920930d339fa36a251a9b22ce7)))))))⟩,
⟨(b 90
(b 91
(b 141
(k 0x11538d03076aa53d288eb013944bc8f0b02bcbc511be1a84a22f7)
(b 93
(k 0x4bcc31947d1644d25cff25e929ee9b9ff0118654a6e75bbc1662a96986928999650586b7c3e6823ea0a8692e29ea5728ea22a5a0aa631bc4d4155307)
(k 0x57186759fe5484565ea96f9bcc13bc0dea96f9d6aa82f60a0a72837b04df3953701)))
(b 66
(b 180
(k 0x1331be699260f76fccce341d1e552447da02378be698df0dd367928c808de6eb647f)
(k 0x24c632a80fccc3c9cca39e815a4c41de6a31bc73968fe7d05290ca31fdf288879384a31fe0a0be479e4771bc7f96a3447a068b8752962a839c2398fe51b0c444f341caa519a63cc6f6c8fee5))
(b 71
(b 165
(k 0x4162a93a0294a4661b744550554a462698672cbc969cb070519f65a549cb11)
(k 0x266ef42dba7f40c6f3fc20b453fc1c959d685a06378fe21a549fdf61c27f839fe4bcbc28f0b7ca0a76a06d30730c5868286ca6d077295301))
(b 81
(b 55
(k 0x10b7e9de8f10b7bb4c7f49c30d0d529526fc04e5115548f626705455ba7b9ca71bcc2a666709866d85abf4ef38d0b96871d15cb07)
(k 0x1847f016a4c87144fa619524688a7920e989b6728839fcd34bc2e1fb153dd0145d0936ce51684465f2d41ce5798375faf337d013bcd542c28ea3a2c1c37d263fcbe0a551bc1260a7288d3f946e1))
(k 0x434e51cc79)))))
(b 99
(b 80
(b 97
(k 0x21af7444fd0e537e028b0ef959e663)
(b 167
(k 0x21a4501f97cf2518f65927c7707d288f20f28d1f4b2729a25b0e522a1a46838a34e53b8f21862aa345d394b24326610d496ded33ecef37c37b64a2086dbe6684a06d323c868b)
(k 0x6f2f50cdd02dc051742c80a2e5e6ebb4444b637aae1ea7eb0d0d3ee4a4647d9fa7ac551107d8c8b27ac365edf)))
(b 82
(b 95
(k 0x4f16e229284f91e5edf374ed0372c88a3d8ee1fadf34c9ef7)
(k 0x858726fcbd1718685bdce3414e944482a161b68f1dc5b18df60c6dd3de0230ca53b4978c6a91f427e5ef7798f742c8883e87e2a174450fe1b2f495beb5))
(b 78
(k 0x28a35ef2f1ec8725c630a2529e62f92b3cd2e03f86bdc9721dbe72ad44bcf6218b61544be1a618a2669fa4f0dc5b395ee18d2e57)
(b 84
(k 0x37cf716c1be8b364a2b507ebdcdd278b668a4c9705b36cee319a22c92e0b688b7cfb45842dbe4f14ad33cdb257)
(k 0x8677328dea1164279a20aa5124cee2e882438de8d017bdca26d9261eedf30ce5234db218f7064313f455384d13787da3cd93cc6f3d92e91)))))
(b 108
(b 153
(k 0x454eaff1141e51a3e8e69f2d47b244126612d49e398b65145b2d50b219c23c9dc08e5d97a0e39823a0b2f41cf22d8de8b)
(b 167
(k 0x1eda2dd2847922c3a93e468f24592237b4c086a14991a45897c1cd33ccd5489c2770513b8de3f9423aa8a6887eb44f5414c20de21a2c4f3c9c28f)
(k 0x77cb4d1394f51e61a2611e51e1d8de2fcac18e0a09f79c14ff45cef97a068ca160ff3311e488a28b1860eed12f479426e97e1e6770dd978ee7f24d22db)))
(b 102
(b 180
(k 0x872f40420e8f39486378f2529dcd90796e886839fe9f)
(k 0x3dcef405433646f10cf30936d92e6c99a21885c5491335bf2d1343192d14c9fa1869a5a4f7f8888f68593dbe4bc6115d4504b278b6793b9f407b75b64c63b9fee5))
(b 93
(b 82
(k 0x1ba859da430a6689ecff1ba83b6c2691a3e8868665e83b7c5a9b6959fe6e883ad4dd3fdee04da88fa8b22a85a2292a0a86ad5be9f)
(b 94
(k 0xdf14457384d102c8a2573b8c62e8e6388dea51ecdb2660ea27c34ff0c4e518da26f9c297)
(b 78
(k 0x28a2c1ba3f2b89a39a945f1ec0defb13cff18c65455a205d6fa0f0d1f4ff459c297)
(k 0x10722c9f1d4650ea3e8f609e7d1bc73528fe6d9ee59082868ba6189a7f9be4f8ee32804f3d82cb25507c9705195926d127cfa61))))
(k 0xb28d1e46317c6f1ec712440f3309f4749e67b9c2713bda2043869c51697)))))),
(b 197
(b 188
(b 189
(k 0x2b6c140c9b465173fd1514252830aa4155828d29427677186baba869a2a5a7dbca63050c97982ba34a51ac7f609262753701)
(b 184
(k 0x776ccec2c2a1bcaa2aacb56503bde602aabe531)
(k 0x60a5aa3932b295550d31819f2c5404b93fc0da54d55e66198a82a4a8c9a6a788d986778990130dff33103549e64c94ab298a3244e91a52a863eb049b77986eb)))
(b 196
(k 0x26e7fc2d1347c8fa368ca2e8aa0a89a5c8da2e8ca2a85a2650d1a132468d2d33ed527fab4226c585a864d9e67fa3e8aa0aed2368b8f98aaaa859053e4c15155956d153c63edb)
(b 156
(k 0xef133ccc5232fb22ea2a26fd3b4d722692a328fc0495a3298aca369db0b)
(b 124
(k 0x47cb94ed992035514a13b7dd0c9b3bd5a98a3e6dc953913980a2a95a6a2ab396661677be43be329aa2a4851547e02ed)
(b 212
(k 0x3e409a791dd66529064dabc651a4492a4610a592a742ce2651d555e45793277ace0a8c9da6d2164c41b616bca8a77cacf98293a8c9f44eeaa4e9f26d9361b67cd0cfa1059dcad5315)
(b 220
(b 84
(k 0x36cab39079c7d13a384ed458f98b79504eb4d657053f48fa0223f013e5b6899fb154c519)
(k 0x2027da0630c95353b4f90776093677a6a2960a76c7c0aab91860a004b938cfd8aaa423edb184998a9de8ca069d))
(k 0x11fa2a62599da89c151923e47c9da3f2b3b513829fa71c54aa91f36e2a81a74f9)))))))
(b 187
(b 184
(k 0x1054dc5d132ec59d72a3a3e4d97b01096cadfa82a1609f54cb63a8f9f2d3)
(b 119
(k 0xf33bc235dec1046916611ac7f77ab454942528fa46b4c23602619c682a6e609a64163e75a1677)
(b 171
(k 0x3f501)
(b 54
(k 0xef4b50545cfd3b4e54d51d3e4c112d8991751e067c8a338c9b265dec50a6b05deeb13751da64da030b0c4cb60a85a3298a4b1f)
(k 0x6bd364a72c4d173f43be267ecb43ae9a8f94a54c140ae3bbbd0189a2e5d9a71d0ad2f5de8b9a61038ec4cfd414d33e58a23a8bb05d614796b4e162172d17996a8305395254d63e27)))))
(b 207
(b 184
(b 188
(k 0x294c310189a425da7445e0a69a02a90d779a765897a62a3e4ed0547e2e0eebb44c9b3e6027d)
(k 0x1a6973ec3ed734ee562a63e6ba270501f651b6cad553fe5a5698652bf42da9d4955e8f84cc14fd47d525d8972947dced6547cfb170773e93a4198256936618bb7689d4ecf947db701))
(b 188
(b 189
(k 0x97c1b04a722e02bb26d59077b6582539928bc4cd300c2a15cd87121a4a51b43265aa9077a2a82969f6f305)
(k 0x11309d77a0a8b93252b14d3364ff404b920262882c04ff5c86fae51377ccc162df81a2e2edde45d3f3cd3b82936eb))
(b 176
(k 0x2072d1e689a02534ef8bccc54a4aeb15795a76a2aba2da54ae4f93be42059df6566dc865afb0bd3e9da368a2de4a5324db50497548bbd05612ce5b1f)
(b 185
(k 0x48418246d347b26c9d7d9d68f85ca35033bd1f61c947d0fb4b9fa172c32655a15e61c9535529dae5)
(k 0x9740d3b1f651cf94e51f5152d266ed899be95bbcff06fbee5a898a3bed334acb392aaafd36d3523e7ca6a272c14cd1f274df30e4a6d9db01)))))
(b 192
(b 189
(k 0x4b55730ca529ce52741b5c63bd3a26a0a52a2a72a5c44e02829a6b29871d)
(b 153
(k 0x1de4eb14b92353320afb40440cb97ea027794ec3)
(k 0x3be268b9b503404227397da8e99a2a6d9dc4760669a0a3060261d541df478993951d1d809b63acfb30d158bcc4779ca4ea3a81a0245cef405862762a9b)))
(b 188
(k 0x23e8d0a240889935424d88fa84ad26ceb20d1a550ff3090237d1a36b0c3fd1f8997669952a50eb7fa26609362265d94f013bc9b8f98a69851dfed3365313151f26e167d)
(k 0x8fc4c186f94b4d947e26ef394db4d429b133fdf207d60be63e98a330116572a6a8f9de3e8c347cff26289a567fa76fb29e5b171f261a6a1b27f91c2a47d6ca0cc326d1f29e5b0b))))))⟩⟩,
⟨⟨(b 132
(b 190
(b 158
(k 0x26c6fa0283946631c423d012aa1c7f27c1fd36359ba7fa0ea7)
(b 146
(k 0x97c7cf116a538e22abdc415524fbec14e7d8484a3a8ba369f6388aaf3)
(k 0x23ef54a46d1547f41cff1c4fb26426d6a3aa3a538729d4a7948da1b532f714e8e82765579c74aaada058bb2f13b79a9e522a53305)))
(b 176
(b 199
(k 0x12f11e5a8f61f9361ea96cbcfea909b849ea8a8cea7354990537993606b438c65526d1ea1)
(k 0xa33b4f536c75a7a9488923e4498c931be5aa12122a8ef284e93fd2f9690145cf58a875aa49f23c1751e4394e4f8dea1ab99c1fdeaab9363d54277896c74ef408eb4b4fb455b67493279))
(b 169
(k 0x97c54813bcf71ee5496a80ccce91368aa02518fef1)
(k 0x435b6f529d152d49f266809e229c7aa6678aa49f979fce92067883f91e9799309779ca769d27f88fbd50927c7f213333c5ee0a27fc25150f724e3e949cb2f0e5849bf3d3ae029b))))
(b 102
(b 167
(k 0x758fc351d4f4a9075a6a1a8e91d1851e3d1369e9ca4a87a8e952478fa3d4717ed7408b3d6c92917451909e2ed11972a4277a0a7e88f16994ab26d9d447bf61a137291e4fd072a6cea28a3e3a55)
(b 146
(k 0x47c8f829de6c9e279c6c4cd1d849f20f3969f45d2a51582a1a09f3e95df6dd075cb5333b515829f707043bcdba26c6b194754f92e3b99258833b746b478f93b4fb3c4df2f)
(b 160
(k 0xe94a51d375073d4e52c42a692b89d2948394aa6990831b74eb41db305)
(b 153
(k 0x10d096a6d0d7e9fe539ae77894c351d82b5415321829fa92835bbcfd96a3b07)
(b 97
(k 0x12f4152d15c0aac9479e6e50f326dfa7d08f6e8626b9d28092d394f5414632a8f3788f25d)
(k 0x2fa86a3a451158ea7a929aa86c14414c78d883ba642e502ea3a8f8293e699d2378f27891d23d2f1bd0734dfb2d))))))
(b 107
(b 99
(k 0x9edd12cdb4a50103cb6e3e6c9a67992e809db051cae937c4e4ed4bcfe4f87e699e66f93925cdf3b6025d05d1ec751f4ae798f234c79079908631f19cfd3ccfef7)
(b 141
(k 0x3dc7b1fc711f4791ac21a656c874ce4e590a2a969aa3c9fa89)
(k 0x11f44994359126fb64eb19c2e83e99479829ca0d690bcc8937d526325a448d68a84b61a5d6f9d6711e2179d60ca89374eb3cced359ee7f)))
(b 142
(k 0xaa8f27cd91fc25e026c81f533051b407e2d99c75ee9b20a369b221af7699f6a303be668f3dcba21af73ecef4b4779ee7a9f68097536b11ea4d9de3f8de699f62651d1fdeea9)
(b 147
(b 108
(k 0x58ccd0d4841fa7d9e4f16d9d286cb41fe3e8ebb48ec54242db3b4ca8a8db484f305)
(b 113
(k 0x9584cccd90799687b0d484ed023e66ef4b8f27b897a2475145365d24223a8932a2a7e8909fa893c8ed45484a2a90c74a27d)
(k 0xdb21047479f6225e26ca7c3ecba1b63cbccfb51e0a74886a651d0fdee9b0ca4d87a0e92a12d44a42a6c1444b4c358ae178ea9b368991d4511bcfd0f790831a7e0a37c74faa3)))
(b 97
(k 0xf32d4a31fc908b7cacff588da8f1dc1d51e2b9fa3c8fe1b4573f56a9b04352d47ac4c51de6607b3251eb11b4f33947f27c4a8289f46d1751e628eeb5909e307)
(k 0x6d4f4a30753f5364cc340f46d4d9464fa3f1d11f7aa3a9ea1a44a72a9))))))),
(b 176
(b 153
(b 166
(k 0x1ae89a4ae11176294eeb16f1f0a9a0c550d)
(b 111
(k 0xd7388f2308d785bb485bad4712d629c2ef404e9)
(k 0x2cdae22bb4e90d622bbd012324648da6ab2aaa4a5ba5a7493b8694142cd73be7a71059a9c2455259b5c991b4cd06d9ec2dda16f171179ea5b0b759d349)))
(b 161
(k 0x133549d60c65ccac6b364bd8fa3c7726c1ddc21c46d1f4f54252d4f63e46b0452906868d64d8d7304a326d0f20826caf0f3b44f5365663e329eca547b144f61a2b8d6549d6479361726d234eead)
(b 145
(k 0x202f93a43a4fa3b91a86a94a7a2f2b0f93e91a809fa7f95274b6ca3a02a7a768b95296a1a234e953d0d4eebe45d0135d0b9986d394a9244e91f49da167713d9d9ae8098692ed)
(b 185
(k 0x25676b4d4715a72cf5153fc56bace142ccf065a6a4a7e97927d0b75a7a8686bcad0d42ddac5)
(k 0x7b47aaae32f4b93ac772953b36d4729d0b1aea394a56a1671a564bb4c2b9da9da167ea8e3b99e759a6539c70f14a2aaae5c95a548a7bb4e91dd7a8783091e7fb5cb947d2f01)))))
(b 155
(b 129
(k 0x47d2ef13bc4362e46a067cab48f3cc23cef7c9ea7984ad1f0d3ce2e7b3f48ba1a0ae8b7c8de21a8322dde799fa10d7ca3d49454f33f4f6a5)
(k 0x990de28f294554a78b3d3947cd343cf315789a3e879e697092a1aad33d2b7a9e71712b47a868b8256f952a3cad2a57237936ef))
(b 141
(k 0x295474a43cd3e74c5cf50ed7f9e28794a819be7a92940c30d1586bd5114262ed708d7a8d914741a6ef93951f53d17529d26fa1f0b)
(b 134
(b 161
(k 0x14d4948326f2647c24bd364e92e4479d285cb4096378d6c51ef26749b24797245cb93a46b1bd5b0d)
(b 173
(k 0x67bc4df3a40c28326c8f61a12b691a4ebb525)
(k 0x22f2940ce947cdb315254650f4450d4250b1ae1da8f936d909f8a90d2b52688b7d0f8597a5397222aff4dd092767692e5294156ace87c362e74bc44562e86a1e74bf42f62ef3)))
(b 183
(b 161
(k 0x1eb71434ed0fe35d35111da2595a256c12b4c53ccde304f930d4a410769bd82d91f296a1ae9)
(k 0x4a5b26fb5ca73a418c7c9ca9eaaecf3a4bd3b9ae286ed1dc9b2a5b206f60b5d2e13b67bd5714d5113a5bf01))
(b 204
(b 161
(k 0x2a50d4ecdf15a6f1dc5c8eea509d9da2e5282961ac1314df38843572611dca51bd5a8d05723e2e6c8de9b)
(b 173
(k 0x22ec11297694acf3cc529dc76b7c29ca22ba16558c629cde5b9269b0777ca2e4b91e79867b94ed38838b5c77569be8d)
(k 0x1b2d73cc56a066dc5cdf22e4d9171fcf6468f926ce53ad1f26e7ca3eed6c93b19e46936538f66c8369fcad49bc5bf0b)))
(k 0x13af93ace93f49745cff3ccdb404df0c177a02f50c180ab46ca024ba3e799be62a1647c4b45c6f77831b64a712b3fe5a92a1b1704eb05d225a1637bbeb29b)))))))⟩,
⟨(b 113
(b 97
(k 0x30a45032a4f503eba4f98ab3cef)
(b 102
(k 0x1153b97d474e52b4349d10ccf06f299154cceb10c96a74ee13b033d59e54b6c172e514c7d2ba9448a667a93a2449d3d505395d62a4f540cf94362a7b)
(k 0x6da54b72949d067a75b6289663b9a27a88f245da529f422aeb3d4ef5492a5b93ad51da3d49140ce92b9462691e5c8f60532fa6685aa4c510c9536cc25293a8d)))
(b 92
(b 119
(k 0xcb24ced3cc7a9da829c679946498da8f24477)
(k 0xc524c611b49d3b43bced659dc4e87a8db1f4e44d4a45524c7d4792a54adc9133c43d2249a7238c938499e20a8091e97b6c7b7a92d42c9126aef40ddab3))
(b 155
(k 0x913145ca84a94b4851bc9d1e4d52fc212f90dd032451e3d9e2294b3345423793a5f847c15ab1f15252a5687a726d9f21393b9f50d2a5428e91e6ac54cf)
(b 176
(b 184
(b 108
(k 0x2927965bcd1f12b5f88f98596f5444e90c23792e3c916ed)
(k 0x1d64ac74222a1a19d27a9da9899e36ceb43cf3474ed9692b3ad1d404e98f9f453d814c4ee505313d65a3b4633cd433d455a4a2229ea108fa9baca34063ecb))
(b 166
(b 189
(k 0xa90a18696e5497e51cacb3142548a2928f236a1adb0d25b9523c8ee154795281851e51d654f40522cb)
(k 0x12b28497294ed3ac5f9db0b13129d664b96e5097347049d2caa0c3313e8f21554a4f82ad2d22cb))
(k 0x2e4ef29c53cef3ceb289a52bba62cb25c4adde252f33a4972a4e5489f3211d253942799d6d11f28fa3a23e8f3cd296592e8794ad50992a57e216b929c974897aed)))
(b 183
(k 0xed053778d68ad0c4b5153b4fa4a92f3114985a06889de5092ea90a13d92e769dc949da50b3c166ef1ae86474ee678d54747923a8ab2ce528497549546aa5a689ea769ca71)
(b 190
(b 78
(k 0x1eb0b50cc54a51d3b4f90a185a525b93b0d16ecf0a58693a5ba5a879ca142e52dc9d749b61d29145d012b2f540d971f)
(b 132
(k 0x6dbd5013c5433cc3d5333a4d64462aa9394122b53a572889e6949dc16b013ba164a8fa94a6a72a231f)
(k 0x534c27d6d9cab3254b7274a51e4799ded5115549724796e971153e81dae98a9ad528eafc3e8c296a3a549ca1de7b474f32f4d64e99ea1)))
(k 0x17996a3a7706dca65a7ad0ce521694c34d114f7ca02749e210d85a4acb285eb1f3b4cf))))))),
(b 134
(b 160
(k 0x4f49ec551340d091414dc35071f44ea2e83cb41e65e4d94238a0e266ff3dd2b41d0d184fb05)
(b 167
(k 0x9b50add191dc8b20d1113a2f8b28596e14e4322c9d25c932de6626659274b74dc3412733184fa54822ca33d2a61305)
(k 0x454972950f4e428e85a2b2d435be52bfd0940d0509b80a1e14a7d82a125ba32f3)))
(b 124
(b 167
(b 99
(k 0x5bc2ced394f54c52321e81a6685c641d57f11021c3d228596e288f2449ea0515b9cd194a4116571d6d25b863144759a89e59446670d)
(k 0xb65f4f4a30837fd1c86a228ca1e5b9ccc13d41278586ab228a52929f28896f33073479ea388fa21ee513fc28b2acc35070b))
(b 179
(k 0x3cbe4f531c4d41a9420e43294dd0831e4869b1cd0f7c9ce894acdf)
(k 0x9cbfe2a86a24a53d499844be4e538d331cd4a182f9879ea6f9da1daa920c7d1c4590f93949689458869418a9169996e893d4df22aed494a09ca76a2a949c688c3d3701)))
(b 179
(b 99
(b 167
(k 0x22eb7c242929354da245ce427a2f0301bcd68e979f249a2e45d0d494f924c9f3320a7ca0686a2e7ab64545117ca0a2a3333d416652558e23c8a3693661b3f0b774a7a729514d5397ca230f)
(k 0x3fc5465e8a9aa888b71f4799c916f90a8c95d220cd516ccc82b96c4322483b39ff2f495f30f3d52b08386a0a819fe272dd29c1e68ebd9167aa1f2f079aa9ba9d7c9c672a9492a5adf))
(b 104
(k 0xc4ae711dc731e4dd0f73e4ab414e5449222e8f232a2ca102c9f4e51346e38c469ca8695d033995620a891f45d19479458729dc8912f41d3f7b9f21e5eb0d2ac8683)
(k 0x7f9bea72ac774ac7324c21a3e95c73478ee10d4e90c5115ca94584524c272592e91a879ca5722c6341bdc4348a7c90f3a65a4b60a425ca89)))
(b 99
(k 0x375125292e7d43ca912f3e9dae937cf512587912e310d289526f94a7691209ea5444dd3b49737cfa24b473b50f0b987cdd25e8f2f37d3b01)
(k 0x419e40e2e9268b30d04bceec180839c05129d0419e602519c64b844c145938c87458e67d)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0xc0040102800000000000000000000000000000, 0x40000000000000000000000000000004001a40d0212000400000000000000000000000) ∧
ClosedState 279 (0xc0040300000000000000000000000000000000, 0x40000000000000000000000000000000001a00d2292090000000000000000000000000)) ∧
(ClosedState 279 (0xc8040100020000000000000000000000000000, 0x40000000000000000000000000000000001a02d2212010000000000000000000000000) ∧
ClosedState 279 (0x200000000000c0040100012000000000000000000000000000, 0x40000000000000000000000002000020005a10c4200100000000000000000000000000))) ∧
((ClosedState 279 (0xc0240100800000000000000000000000000000, 0x40000000000000000000000000000000001a02c2232000000000000000000000000000) ∧
ClosedState 279 (0xc0040112000000000000000000000000000000, 0x40000000000000000000000000008004001a40c0202000000000000000000000000000)) ∧
(ClosedState 279 (0x8000c0040300010000000000000000000000000000, 0x40000000000000000000000011000000001a00c2202000000000000000000000000000) ∧
ClosedState 279 (0xc0440100020000000000000000000000000000, 0x40000000000000000000000000000000081a02c2212000000000000000000000000000)))) ∧
(((ClosedState 279 (0xc0044102010000000000000000000000000000, 0x40000000000000000000000000000004001a00c0202000000000000000000000000000) ∧
ClosedState 279 (0x200000c0041100002000000000000000000000000000, 0x40000000000000000000000002000220001a00c0200000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040100002800000000000000000000000000, 0x40000000000000000000000002000020005a10c4210000000000000000000000000000) ∧
ClosedState 279 (0xc0040302000000000000000000000000000000, 0x40000000000000000000000000000004001a40d0a02000000000000000000000000000))) ∧
((ClosedState 279 (0xc0040300020010000000000000000000000000, 0x40000000000000000000000000000000001a00c2292080000000000000000000000000) ∧
ClosedState 279 (0x1008000c0040300010000000000000000000000000000, 0x40000000000000000000000010000000001a00c2202000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000c0040100802000100000000000000000000000, 0x40000000000000000000000000000020001a08c0200000000000000000000000000000) ∧
ClosedState 279 (0x20000c0041100002000000000000000000000000000, 0x40000000000000000000000002200220001a00c0200000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 102
(b 82
(b 184
(b 132
(k 0x18c1e2fb97b6d654851d3cc9903bc1cdf26dea17b8ec5cdf18cfb41d0175864a1c9918c4711235cbde705)
(b 188
(k 0x1111168301204d336cf50faa5895d45615565e54a7afd0b5d162e979aa8da0e7a9bf05)
(b 108
(k 0xf50f56aa0adf3a5390a74bd413f60a89)
(k 0xfb44a0a1e2db3a4d34394e20b113a426de27db6ca79e974405f68b9d258824dbefb46cb17ec347ea0a799a697a029c84cd352f41d0d6f88dc15073ecf11be4dcbdb67d))))
(b 64
(b 166
(k 0x1a4c2a4937792a46da0a11fa0c159654cb4f73e4828839eefb47a4237882a3c9b8f8a2c7d6597c34414d58f9a68d8a29a565485513f5ef1d)
(k 0xf73f4c74f51d1f4814e4cb4651127a3130d1fb3d585aa28afb90aeb052a423f79829be75cb4db))
(b 84
(b 196
(k 0x9b2c4d7504991ea659be799f6759129ec14414d36abf51113e1c93635a0e3ecb126deadb)
(k 0x82c251103c829aa23f057aaa238c75194e4c74850d4f434c958ea8290a329ea224499612e5727c931acc4b7c7a9fe6f936cb2260b45))
(k 0xf57d92aa09b68c996929f2152f596a4210edb3dcfd474d5134c71167a2d13d828db434fb1530534e1290886bec6326cb12a490a0a58c74d37a841dea5d1b6a91364ab2d3d3565a69))))
(b 64
(b 160
(b 176
(b 93
(k 0x14b839acff0d631856979324d9df1b1455a50e77932dd)
(k 0xfa409deb39353b3ac225468d8d6308de398894b98c3ea366e93640a64ab8b64da3e1865e51e0e25a93ca52f51d3d24235ac6938cf1f3adba87))
(k 0x1074041ff297ba0283ac41e6f71b8c68f9d2758eb808cb3dca9404e521d1e9b1024792b26cff7b9ba839d28aa5ad3))
(b 166
(b 176
(b 184
(k 0x14597a566165c7d2d1458fc1d1b)
(k 0x32d1d48483a3a86959585434ecf726d1b12e65d05698fe243de5697a8e8da0e475d61f50d505552a4db08f6fcb447821c6347a76499847d15d9240936cb12e97aae7bc763f79))
(k 0xb2a42f73f4f90f35948f7792f3edb625ebf46dfb2d0fb7b9b67787ba6cdb8f8fd23c9b3ec6f97c34276df7e99683a371508f7b9e65887fa3e359e73323e7fd165eba8fd3dda604cbdd1f33909d71d))
(b 142
(b 159
k0
(b 170
(k 0x4bca519554a94f4f9454959fe4d9f256823edf454a5517bc3427a8f828a8ccd3d97a0269a2b1d)
(k 0xb13aa3a9d9324dbdc11f96a7a8f26cdf77a32908fa94a027f89724d3b1bc7716e8f7bc151514180a0a778809ef334163af9)))
(k 0x448fb3d1de2f95a82840a65ef0d0f382a0e809fe415ee4d9f31d20a0be897b90e4d91ee5))))
(b 130
(k 0x20a8e95a7b9624d9be2d03d4360a3a8433dc5f225ca76a5a3952d3b4bb290e22e9028888a4a87a3a937150fb86a5a8ea2a9e86f9356217d0131936759da7d)
(b 142
(b 73
(k 0x7af73ad3d03dc7a758e84dbde1a9684793489829a42a5fa82c5426cc67c9ee4a49b34d3d7e9d67d)
(b 145
(k 0x82b7cd303eca60af72c49b)
(b 190
(k 0xfb0507d82a7aef20a1291e3e8829f55918bdd15)
(b 103
k0
(b 55
(k 0xa73dcb10ef4bcbe80a5c5b1f66990e9e962479018a9843dda6a79de478249f4653bd2e1eaf70719793e3e87d6991e44bf424c9f18cfa3b90e47c14c345)
(k 0x6347962731c4772047d21c9b22a3ea0297))))))
(b 70
(b 160
(k 0x374f341c7ba0eb1129729ea96a2a74b4c5253d584a9484d20876c9762a4c89ec6c8719425f694490e4d9486c9a45d19cb136ceb0e43cdba3753e6f98cfb05)
(b 184
(k 0xcb3ecd34741f57efd0874bca765865c860e6ca3705)
(k 0x28afb474b123c475a6588f32c68a92887338d36c91e25cf74748f3ed25909e2691ee8e9a64bcfb34e5a2435d534fd3ac9da568e9ee4bd160a7d)))
(k 0x135124083199c972eca421cae499a47b93614eeb4753b4bcd73be0a7d))))))
(b 108
(b 142
(b 184
(k 0xf29b7ab7c2c4c26f8d33ecdf3cbf521)
(k 0x47bedef0d26cfd07aa661a96d4426d1f7b9de96a420c2f77d9fa759f43f5119687a9d69b224b18ea427d8fb0df7da64b121c9b2261a5509b1fdde4347d1b4817b9f623a891e4df3edfb3d))
(b 82
(b 184
(k 0x74a24df2229b1e682a7209f82946f38e8c21d4fb34d2f21c9956836bcceb154d32c512bf0fb4dcd32c5fa113213ae0a74b74908c64d9071498ebcd17404ff40c993ec18d1d265e721829e2cb)
(b 166
(k 0x9b1a6909f66da6a0aa9b1f60abf434097ad5362a9a60a90b12a8b2c51666909f608fad68abade60a20b2b47c9b1dca33ecaaf7)
(k 0x10526cad4b4d306d3492a4f60a4088ec5d3325afb41cf1165968a2c767aa8bcdb6dd1054d8fec4834bbd2f21c519ea3aa8b2c4771207d18d146d4167af7)))
(b 160
(k 0x242892422053d186127fa1a8a8491946182932dd0fe479324091230a2a0ab4518481265158281b60282a2642cb20a0f35193f05448ea4084860a611a4554f4fe758404ce754d962bf)
(k 0xef414eb3ecf74547f224fd10534b2c0ab053492a4d94e4c8a21323ea6c8728c0be7b8a946612557ef5))))
(b 96
(b 82
(b 184
(k 0xdf35d2f134b12b409b27dba8da22fd36962979ae53cb41baf31c60a5387fa9da63f85397c7d1b475485366f816c151137d07079dd5fadd58c7451a02909f6cb)
(k 0x3d52d1097d87b8dab54b536699a4a72c45894e6587ba6c7f34c47dee6594ef531d218e88eac40d1dc9b29c2c57edf32e5a7d))
(k 0x4348434a42cb4e525364f116a3e8d229a6927dba136f141521659b44d9f62dc69828fe8a82dd3638ca5451a40a8ca888e3214b87bc15394943d0d29b4451553b1cbf))
(b 98
(b 142
(b 84
(k 0x75266f9080a6cdf5acbc3dd46d30aa36a3e6fa5a8a9df213ec4ad0737f12098bdf12b529e3e2d4553f6527da2b05)
(b 64
(k 0x3fc9b4044151e448fef73ac25e5326cd33e63a44897becf945c134f29791ef72261aad20a0f6471946d4d92eb7)
(k 0x16ef712c351d4b4791b44bcce2430d0646d021a3cca2695a3bc15ee759f7292527a9a60b74dbdd01869f690832a6cf53ecad10d99a5a6596f7908e934b77bca60a69136808fe909f68299715)))
(b 82
(k 0xd331d0548409aad31dee53c346d4b48e98e7c8da829b6969f4cb0369c50d1dd2e4d94e0df82ad4fa27d9715)
(k 0x11d5345525c51184ad12982a42bf29c242a382b2c0aabf3dd5a5b9363e94ef51215a91e568435367dbdcef2b4ed11e92a9a8ec15156e8415ca8926d4ec7)))
(b 116
(b 142
(k 0xda9f2043f5ee779ea80a421a61a16a4b9a46d4860a1f409eb57b9df331eed93ac21ab57b9d67a955029b)
(k 0x8e90a7a893d46124ca304dc24fa4787d27d123aa5cdd29c10594b743ce0a7f8fe75a7aa724c8f44845cb63ebdd0529c3a8ca14c8f515023ea5d36c7))
(b 142
(k 0x6d829f33d0519b5df2d4544f60a7c8fa75a2b1d)
(k 0x36d3d29c6d4743511475154b10b1799f26d9f451b2c41642658ba17562728d9484b55452924c972b4da4d890a5c17e3e58a6c2431f8293658a8caaed))))))),
(b 136
(b 97
(b 116
(b 167
(b 154
(k 0x14d484f941d094750f4bc4ae0a7191a4d96c2126114a2e9ca426d1f284a3a3e51d43d17484ca9c91a2ac81266227f)
(b 182
(k 0x133211f53939c1f68a20932d3055558fa9b2341f5424c8f6409fc2d8c6739a6468aa07ba29bea5accfe61)
(b 168
(k 0x21b4b0da9cb4c4dd2f86a0a839e6939058fa8ee30998f8fa1663ecbc6d329fc8d09caae523e87f1b4d29b)
(k 0x90c151d434113051f53e112ad434fe479e621a92a2536b9166a8a9a90a0a949d236a4e73a3b1f))))
(k 0x38c3ccfd4f8fe789473850d2251f71a2e9c99307117308d649a721f6499fb2f3c4b67983d9272f14b4f5e7173c478b24fe70c443ee224399224afb055cae1aaaa3aa3be5c6e7))
(b 114
(b 167
(k 0x304e31f8f72f097b860a7c9c68f9b41b4f9289728f8c73d444fd1c27e9f288a3ee50f93d972318719823f3f4e718c7b97838c7a7f245330d)
(k 0x1e67d4351b41ced0979f5da7ca362427d9f27d88c14f139c6990e499f6829728bbf41f68fd34f13f43d972439327eaaf0d3ce0e10d40a5255926f93cc993f5cee3))
(b 111
(k 0x126f93f4f122eb939c264de368fe508990de5593246be5ce5c9c2e3069284757c90a4492a469720fe7570835a34498d66f9126d43532f7)
(k 0x711dcf314c8f3c4e326c3f6228fa4a789aa11e95b8c7b03f8ea6cf17b9fcc1))))
(b 102
(b 116
(b 85
(b 167
(k 0x6114c8d0c281a3e039123a9f24088a4cca5511f286a0a4f50d414c24cacc1be1226df21ea0a4c8c26905b82936699e27c9267d1094467a47c9b8e95a6f9094452126e1a55)
(k 0x10b2c4ef38c8b0f94a5d2869de85b9c1f30b949ce64a2e799e2778933bc813e4f159837df72d414f93bcf13e89310d3943c5117d1d2b4ab11))
(k 0x36ceb13efb3c4e33bc839e22a9c674ce43bcde47c0c889f671a3683a16e7))
(b 113
(b 85
(b 84
(k 0x286f364a2f113050738d0b21aa1a0a85a2ef7)
(b 92
(k 0x4b4ca88984829de52a163da5a3dcef50d171694c2b4a66f94a6f)
(k 0xaaf929883545de6786fbbc653b4f933c9b1d09795511185ee719da9688eb8d0b0ac8b4aaf7445f20f62d33c7308ed3d2f7bb25df0d)))
(k 0x39d2f81a7287bdc90bbd2d1ee21ef77ca068d41c979d2829263aa1677869be418e5305464932870d45dee7d))
(b 111
(k 0xf73e52d1ee7192f134de4392f459f20757cb8c3c62296c2c4bcde88bdd173fc3488a0638d167c90504fa2e9794c5b111eef9049298ea439bcfe8d)
(k 0x22c42d053dcfe488f639a369f39c445e6829f21fdee933e8ef2448724c9f10b7d9de738aa71a2c1947d4f9ce71849a5e2d1f4ef7b9fe1ab3))))
(b 142
(b 111
(k 0x2350d26442dce4c97258a2c4d8ba4482d4a89a3c91a444fd23a1131d42c9b5cbdd4a7f)
(b 88
k0
(b 113
(k 0x1ecab0533b906388baa53041dd4a8b1cc934349b0f94d8f910f4d9ec3517c5137cba5288595cdf27c51294ef1851a91)
(k 0x46c1413709415de8b0b651d054acfd778fa859e237936217194449b47cfd1128f9371d7b9fcab))))
(b 157
(b 113
(k 0x24c378fa418a256a54b70a63ea1a3b95a378f646902a525a56879529025ba2c20d2d2e8a542dca3e91a91)
(k 0x4c8853dca510e7e9e5267792ab3122ab23446d16234a520c40cfe4193293858949bd0b4f4379fd2b3e5ee08d4cbf4f712d7ea7a8ea2a4750d3cc0c4a91a3fbe5c6ad))
(b 167
(b 82
(b 113
(k 0x7d23446906299be3da950d09326d1a2e8fd2871943d3572846a042d3f63a26e1a91)
(k 0x1c41f61225e85a327d9e84a937098e9327e8979dc9b3f46f869fc13d3e9f284a7cb93fa1ab323c23a2d52a1a428e14a9124c91aad))
(b 92
(k 0xd67706b348a23e8da409227f26c3e90a368e647926b72543852a348c20fec12948324c79972709de81a6d22b12640dd32499c2081c1512a516511384fe7c8e6ad)
(k 0x222932649b27c13d365686990d3e47adc1de3eac54a4a870b946d0f556329124d932609111950d2ac932ccb12b48f2256e7f0fe0b45d0b64d8bb03184e13bc499f5623698291)))
(k 0x7d22c3ccfd4850b415125b916b9030b3d2a45ac422d3206f44a94b114d313fa16ad23c91))))))
(b 97
(b 155
k0
(b 142
(b 111
(k 0xfb45a4c9f3850f02e9728b9791a789365592afd1177a8bda972f7d93e87a56839c244529434434df1778b5c7c912429321bc99369c24a887c14f93851af7)
(k 0x1f72f4a51d45c37bf421b077a9ee7d897bd4f93dd1526c141ee3e458713ed2678936474fb3f4415921b536f71faf13fa9425a9b7c8daab))
(b 119
(k 0x44bdd07264668fe5f9fa978789fdee88acc18c93368aa3883b92c5b1ecfe60936a5097c1dda30a1281829c1cf77a93612a7d27d22a1)
(b 116
(k 0x1e27bc44e926d05136428d6608c249917091117d882c6c1b51a37a6deee109b8b850cb5076b932709fa4989b7b966f5)
(k 0x3b445a2e22cbf46cf14453e41c6b46d266087da5635c1d4b304f146c469f670c45ae0fe934ac6d06d6b9acf13d5eeb3)))))
(b 116
k0
(b 142
(b 94
(b 113
(b 92
(k 0x386331d1d4931844d8b2f91fa2f8f72d10f4d8fd459c2116a53f87b498c305)
(b 68
(k 0x7ec94f90ef959f270a1e2d91698a2a22c556fc1409530957053d49b77844bbc8b26c45936378f23f926df7e9f32d1057ca1645a724486999d0f4cdef0d)
(k 0x414551bd033e4791fc40dfa7cc3c3ba2c3e666878ea25e81a6cab1bcaa45c34e1)))
(b 110
(k 0x9f3ea3afd1b4fb10e7cc146f32c43e3a9aa327e9f607d8ca3e1a3e4e143c9f4760af7)
(k 0x1fadf4748d0f54d9f6cb0554793ef734c890d23d5be6c8f6949268e9f227dee44821c351d1ec897ec1423d96698ca388699dc5349832caa8f27cd308b8e8b638a34d611b779ee7c9e2773f912a5)))
(b 113
(k 0x34bf5be449de95112112ef3f4f51e63aa51056f8aa5293670a350d)
(b 111
(b 161
(k 0x81296728295e1e2f12b4da768da06898ee6f881b7c772267e6f12a52b9c1549a4d81d204791b482974895292a7f)
(b 143
(k 0x44d3b7d9bc276df17df685a0f2f07895e727ec3c42cfd87a267a886be65e25f3d435f67f)
(k 0x3ba1afd3ecdf1f6829a6838fe88ae44365e26da6449be0ae97a9495136873f887264a5095989be86a4dcf0b)))
(b 104
(k 0xf93ec7c9de3791b0308d3793e5b03d4d89a2e8770c4fa3cbd43ba7a0a2f93e9e26591a0ab1d1f48d1e4414ee7d8ba46a423d779fc4d9ae4f5de136ef3d63a1f481264c98289b2648f7e91a6d)
(k 0x7dc34ef574fd4740dedf32e0a759f303097c15bf1503eb7e0a698ba4d885955154746124d96f5)))))
(k 0x2341b71b50a4c6b23cc121c83264ab26ca501ad1a9f1dc431cc6f24cdf19c530ecf12647b26dee20aed4543dd36829fa7d0f50749476a344593e838c67ac3542b9)))))⟩,
⟨(b 94
(b 188
(b 145
(b 165
(k 0x4ac8493a6ea1a7a54a5e99c25032aa8ca0646b84d102a69b0528955254814c5432a47b15)
(b 173
(k 0x12942539544fd484d5234ef42cd12a44e5f246952e1)
(b 167
(k 0x15b3f8be4dd3c287194da62aaa1a54cbd3f34411e815567f0b)
(k 0x4be0684a2f053fc4bc70a671742d273fe0aed4fc05fc7cfd2785a5e5ca2a7fbe4a1a12819f29f9aa68bf449dd62257f85a267ca7e869faef))))
(b 136
(k 0x7f41d0139ce13cd15107769c2798709fd0b7b9faa9)
(b 154
(k 0x1ee54c1c1dd4a5492e3e8be44c0517)
(b 190
(k 0x101032ad5e6b93bd0b39c53e0a51b348d)
(k 0x10745d0184bad0b4fccd03fc1dd72d09580a0a409ce66a0e859b68bc5427eef406166690b3bd012a52f49dd68b10b3bdaa969ce7699b5710576a1277a2e9f9cf33)))))
(b 180
(b 169
(b 136
(k 0xef1eca12a563142a51de50b6c5667e9da5299a0211f4b175334847d2a50724a50a0e6a8fa99d765ef7)
(k 0x1eed93547ea52a8a3282a62908819cab2550816c897c16427e8364ba46a6654bddab5d2527e9b7150db7396b2d))
(b 179
(k 0x1f2d914ad14b4ef484d50d939cf677a03390ac9c65e4e497a669fb45a64ce0e8b9def70ab73a0a2b32f57c8f4851926705545b2ed)
(k 0x97bdc688c23fbbcff41cfd097b45ee769fe8b9b3330d9748f936e020e73ca95fb1522a4ba569ca42205214e5077b9b6cd)))
(b 108
(b 184
(k 0x19a204513354b013b43c86cbb4a2baa9a4b99a50c142aaa3c0db24b9dae920a6aa5650ac2fd)
(k 0x1d71744a124bbf5aa90cb4409b685bb501534e91552d55d0f33d36e1242cb5768ed2e50b3dce13eda2534f73ecd13a4ef384ed1a668c2e4210b3fbb499bccd32265b05))
(b 92
(b 160
(k 0x345194b4252d16c9cf0b3ac27d3d6ca5a69a0e98c14db)
(b 196
(k 0x3f5a29709b7eb6ce93850b)
(k 0xf7aeaab0927a92be4e93f521026e3298bddf6999e67c877d747da5e77a165b3aca6ccc878484bd36f74953d25dc24a6430536c09b7dc954d4f5ee6d94a909c20fb28a527ebdcdb2960ad1)))
(b 84
(b 196
(k 0xa30b414e93f41cefd5c5469499a709de7490b9ca66891757e9d277a5cb0aca40a9a55ae2949d2ed107798c281a2e4999e7787dbe4fd455a2db)
(b 160
(k 0x1190c68c8a283c14ef0f78c8585b25182a528599f3d36c0ff6cc2d028b9de6d825e9b4c612d941cef4860b4d)
(k 0x24e94d35ee6d815e0e9eb455d48cef9ca42749faf91195753d4c5297ba566d92f14428ef3aeb34ef42ce936e421f7194cd2942d2b3f53168c14232d950a9a3e53d9c94d6d8f315)))
(k 0x49412f052d53620c2531082955194db55210a3c15174b89b6d94b1533c143556c8f267bb426d2b859fa6a82b2fd416169c9c2d5449f61f6ef0d17dbf529384cd4b90b2d5da4bcf33f4e73bdb72d))))))
(b 136
(b 104
(b 85
(b 108
(k 0x1f64d378b93bc6ac2c872da047d1545d2122171d41423af399a167dc247a7e9a44f60a8e9fa4062a438f77089ec456155565544fd455f64d515435113f49aa927ec161679)
(k 0x50c7a33d42389433c9f40f3349de12889420ada19a479829fa8d0e15552a2090b2e481134ee388ef67c7422906558aa4081ebec550b542888fa0e245284ef1f4f30d))
(b 115
(k 0x17d013fcfd09b434a97bbed150318887a3c8ba49c404f3155481e65f1528e3af3)
(k 0x10326d277ba0221afb42dce572a407a635492a348baab11d799ee809de9c99e3dce1404ff3f4ef05782a4a86becb63f4e18a8ff434ab73a5c9f91a7790d739a67983d0e4faa3)))
(b 114
(b 97
(k 0xf340c144d27250a0a2b8d2b73f4951051fcfb3f4d288a2a4547f20ce73caa42d9ce1c8fe3f4829fa80cc451e027ebfcf72b99e7d)
(k 0x36e86989da7d10b769ee7d9ce6daa49b2b4252f73aa5a21676a7a7533cfa3ca8c6d95a26867c2c1e8a2329f6db3dd4317cfa1fa889e4db0f505194348ca1e90eed455527f))
(b 154
(k 0x146812ac9b1c48b3ec809468d1fc790889f4b926dee9c95a7da2e85a5a0fef7554cf26e3a953b407fb0bb60a21cad80893c14794440f234c1cb55cc75eea9)
(b 119
(k 0x12e7d184790773e9fcb50798a8d225f15799df1d09323dee76856a342b51a693543bd1e8595a4f88f2b5f6793fa2aa9)
(k 0x13f3e5a70b3cd173bc42542459263b8be284952a44133d2e6096a4785ba5ca92b4db1e49523536047ad5eea9116db26ca10615bae26d9ee8ca5cfafb)))))
(b 142
(b 97
(k 0x12af33e4136a521c4d136b74ad3182a4a8a95286bec1de8d4057686912b911d559524a96e83a5ae1)
(b 103
(k 0x234216ad34912eb3ccf707f77850c75ee7ea2a759f686ae41eef94751ae113644902094893851aa5)
(k 0xa2a917c950f382881134a91e6024a9ee73a94b7077aa49543a56449ee3ec7c9f686bdceb454894d83f9545d39d15081a6c7a8a889739df1d0204ff01759de7eaa54a8b)))
(b 103
(b 154
(k 0x11775c14ff2dc769ff0b05fa7bdc25512379fe9696e0fb2d3b4a52e44c69ef73ad3f0725a3f99a7b82253e8d4f4b74b60afb1121da8d2dc50d2a4da4f1d7ba5af3)
(b 116
k0
(b 160
(k 0x1168d2ac892cc27d66759167d0895c90e3e882a2c4d59984a5096a3aa15c9054b5667794a8691a28f0545dd625ae741616550b93b87a2691a59831bcc9f39d0375a1a0a54fc161679)
(b 184
(k 0x12aa51dcf926cd31d30d3ed3d2242252a4d2ecb30a3a1dfa889d28b9b683a163ac3f54a88912f342cdb39e3a7d)
(k 0x739430d414eb42c4d9de739e657c8ba4ef327d0739dd71d09b4685cb6d3d3350b3e9672d)))))
(b 115
(b 154
(b 173
(k 0x408f4790fb51cfa9095252c143e94a28a7a3cc5420689889561e8f20a1965363d5284dd131122a791dc3b9ee2f92e3d4a828f1515513113dd531d)
(k 0x1525ba24a51e425f15899fe25f470fa54bb60e4bdf681c144be0aa5a229c919475e6495f6133a5c15254760ef7))
(b 160
(k 0x289e4d982aa4e93dce72fcab06cc54f2838fe749ce6d9eea5)
(k 0xbb28a9e9ce2ea940e728c75d64bd05444f77daa43cd362f89a4b87a5d9b6408ba9ea1a0eef340412b2f79c74e727c4bdce80c342c9728e9e64b850686f3829f48152880a941fb052054af339d5315)))
(k 0x2053d4cd392540fb2d2a5d28e9fe7d82547b1d2a5e715077ae5e68b9ee599f286a267fbb4a1a0a99a269194f3cd0345cfb27d477b82eb478ea0b031247f45c8e9531548e02e1)))))),
(b 111
(b 77
(b 129
(k 0x21a7b46c458f635a56ef3ac868d6132551fc713dc5d030285fa3cc5cf622e576b9f281a6ccf07dd3cc13b8826787c9dd4389a061424698499136359e61ae3)
(b 169
(k 0xf649d3d373fc38e0278876298a1234f6b926c29f4371ab6959fe8b8a6cf0fe1370d455254ee9e2f9e21e5fe8787b22e6ed7)
(k 0x435eb153c4ff1dc0d74f3fc8e0fec19b99a7193667846b043c66e35b3cb93bc044ad37545ae3bbbceb)))
(b 95
(k 0x5536a6459274831fc8d1ec699f6428fe158d6438f66110b7a9f27897a4d9fe8099e26c6114c571ac11ee33c59e330557f859459c61d9363591df679)
(b 83
(k 0x4ed715c5317c6b45c773a44145e4e8d62b9363b9d2ef1172a93a38936bd20c45cae3589a4e8298fe50932611ac770aa9d19906c5)
(b 89
(k 0x1ddf6791b5822983bb04e27f97a570712660a178ee5e9ac271013597a789c6139d23a50b3c5a622e8314c388a641ba46b1dd8261)
(b 101
(k 0xe2789fc5f25c831dc1c8ee679a64192e6b)
(k 0x9d0ae5c8cf4584e22e571acf242894854ee993a41f6390fdae7487d9fc975c84e3b87922c45d8277404cf1fc611c49726cd342c0f241478c24d8e24bb5cae8d))))))
(b 146
(b 135
(k 0x77094bc53e8288289ced3e54ed925d0f38d173ec1b29d38d573ad1f4de020f978a32e37d92e8b9bc7c9b28087943d36959828b9fe26df6b1)
(b 123
(k 0x1ac991546f4f4b10f4a124461134438de968a67f8f51dc574c4ff5886321c773d5434c4ff829367d1ea2027721cb13f892b0c3d60a379d31f4a4ae23f2d494c28d)
(b 99
(k 0x1e45915c8f96e5894e2a4593daf4992341ec6f6c9f60f2fb4e91a1b459414a1244630b27d274aed7)
(b 87
(k 0x1632930bcceb2a46b2748d1dcff)
(k 0x6b83594c7b2c420a9695de6775c97a459f427cbe36876318ee458488f643932a7ae4d67faa4a72cc47cd74acef3ac773fcf6539160d61cbed293fc8b895bd5f67f90f0512b3fcc2b15c91a8f)))))
(b 160
(b 176
(b 84
(b 135
(k 0x2169f404931dcb143c97)
(k 0x1b28326cff45c404ee4b9d6779b2b91064d89b5094ebd116498d64193658d1347c8b3fd4ed342c1165742c9d9ad3e778c2558de1ac832347126cf6c505705942268f23895626ca218a7b29cc2b1))
(b 108
(k 0x31a7a791b46f24c87194993848d0c228a44b3)
(b 92
(k 0x30ca4711641d1342d1cae11363c8c243cf40f22f164c52b99eb3)
(k 0x2accacd4569aae826e9e711e4b39e9b42ac99504ee30a62292389dc556ae9eac2a4986524a566e50794649a0e369284594b419b9da9e3daea455594966989eb0d))))
(b 158
(k 0x25af9436269b91e23dfebd043563297fa268fa368b9e2d323e8aa1a81846cb46d40e16c5)
(b 179
(k 0x94c04ee5cac49345c07d3fa4d9e09b8ede2cf44c39418d6509521625f5fd2b59d1f3ad363ba2ed90b14593620cf6678d6c5)
(b 173
(k 0x12e678ee458d69d9524197a6f2e42f5365491a4ba1a930974d916b10d9379ae5e90e589265c83eb3c8f1dd4e0e51cb3cd60c62717c772c4971b53729)
(k 0x26cff4252d43432a068fa1e86841b4dfe166f34350f4d841b4cf346d2b1ecc53c44e9ea27a6e2ed70c584a1a1070926c8d1dc6b4362e1c48b26cbd09d849ea79b5cf1379720869858a7b26d62ef)))))
(b 97
(b 181
(k 0x7fca423cb1749c6d31846f1dc7b13ec5132162613d8a2438dec106f2c5364f94ecf)
(b 202
(k 0x459f477136309266d2dc3fdae74a2e778dc378724292636956468ff45c7733ce25893422ee37da027787b7487158a3c44cfb94a223fcb980889be5d2589de63)
(b 216
(b 92
(k 0x3d4993695c9109ba899e7a9c42e51e6098493)
(b 76
(k 0xf68f22c8333c93080c5511949d23060a67d1c445297d9fe7c9ea3792666cb445d8a8a966fd)
(k 0x1f329455013bc454c248bf41fb2d264b32a9421c8921a843a44990e4ca12439104614287ea1a80ca53d38511414e2e5132b70d3498c2a903d9dcb1308de1dc632c46f389269d)))
(b 195
(b 76
(k 0x3969729534e90f5425cb1724c3e65288a2e7e9d3150f33048f3d906459365599e3592705)
(k 0x18a689ecb11bcb9304931acd310a3889a588872c4fa49952468de8b07b3e936b70fb71848b8c9921dca7a96e26d1a2353a4a4e12753d23505435153895263))
(b 176
(k 0x53b4c7b20c7db3c771b4b9404c507d2b8d6278eec1)
(k 0x202c133c2228abccff40dae1aef31dcff3eccf1b5c6364c57e8c120c6b26e032907d598d34199e35a4c0c69b305e667a06899feb13bc11b251b582318d67f926e9))))))
(b 181
(b 83
(k 0x3ec3ad0d7793a04e9dc373f09d04c5d050ee4340c7f58b04572523bc834ad623f87c90c2f1fdd220d434ad6f1fe0a2b83aecf053ed0d2754326e2ec5)
(b 76
(k 0x71a1ccf0d71fd8a6999e8b1d237a2e69a6c21dde41a2e719363b8dec1)
(b 62
(k 0x4041dd6237838c8e7d30c8d31b04162ef62982438e2678ee3795274a2c1e5626b9c619efb37a6c11aeb244d35890e789ae8b9dea7)
(k 0x9b418e21dac48b45cd73bcd33141facf1fd626b9dec1067bf42765aff3ad6278a026b9dea7))))
(b 83
(b 202
(b 129
(k 0x8fa1a8ba5638aea99bed1b44d0b0e989abe8da660e28385a922172944d0d71be421a6fb890685962f5)
(k 0x3e5d278c7cf5096ba606869e22169b305f2d938c6b847a4d174ec631bdfe3b9b2959d60728bb8c72a5a19ba582fb1d689a3e749a21371147df244cfb47e1aef))
(b 129
(k 0x1d8d7051f4f909a3e8d70d17c0d6393a4b10fa3691b17198bc830f592a1242d0972872c24fb3d60a216f5869d2650fd7d8b28d906688c6589d29b)
(b 121
(k 0x13a1f1bcff0329e47d2741c96228aa4710fa3c2c5170f9de9b10545cc2869de83)
(k 0x2c51535c3751d3721cd10f55c8828bd82748de4d90658bbc0b2f521d1e0d70538ce945c77a1a35a0a8b8cd824d8defb05354846c15311430d195821628b94c652a50622ab13d50b3acf34d9e2d9))))
(b 95
(k 0x1c67d2e46b20c9b21cd734c29906bd)
(k 0x26c8738c729ae8aa9a7a863718e4ef06b20c9b27dca2a2f59289f3f4878ac5c0fb4ca3d72469ae4193626cd722d3e1828f20d0f050c14693641a2a69ba4469366093229916549726f))))))))⟩⟩,
⟨⟨(b 124
(b 102
(b 73
(b 167
(k 0x4e616f9444cd514a3574ed464f511721a364dc740c345a5922ae9eafd)
(k 0x2371172c05074751542ce33ec3fce38385fa368980a3a6a894a9497abe4095a5297f3947616f937c41d1b85a02569da6fbd42b60e52a228aa3655e3a10b5fcb51d22f153d5befd))
(b 91
(k 0xef0b3fc23b076ba368883bc6cd921e16f910b7cbeced07ca95b2929ea7d95a8e90e83c04df20e8ca228aa3620ee38e86f494a5475befd19a7ea3a19afb4750737a36f7)
(b 82
(k 0x1feed40cfb465254b4f70a54e616719ee8e9aef9040ce65e2b9e68ea068ca5a7bc442568a9288ba24df1ec91968352262afd)
(k 0x14b07224f74cc3b4ee144cd4a4873b6426f90cfd0a57c9da7e9eed9101439be11b2abf4ff45511a286ea1cdf15e663d4e339480be48ebdced37e420dd43c04fd3ddb2730778e9fa155ee7d9daa3))))
(b 122
(b 108
(k 0x41cf545cf33fd1b4850346511133809e6819f610f331d4617a88bd1430a2dfa6cb941170b51d577aa231d0529b49f26de6339f6242fb185eb15)
(b 104
(k 0x4593e0da9322cf53b9be952346701e46e6b339169b01bbe49f1dcf21397c9bd162a82aab4c54629cbe4e533a24144771c4d73f52a0f78e9c4410774a9e536348e53f44d44515474f73cc691dd127f)
(k 0x27c4b49f475fa13f2740c7f7ca2a891f67b9f27e8fb225166f83fbe49b37cf295)))
(b 142
(b 104
(k 0x6cc75150a292bd4448fe37a0e8d8677b8672b48927c7723cf585be422a8968a827c922b4a327b9eafd)
(b 108
(k 0x1f7154651d11671a02f513e1b33b37936719ea28e893d526fd4441027f184a33d4892449ebf61a27c8f19c893f63af7)
(k 0x4349f1127a82358244a0f0d23f1d7ba8cf937c0f29f1fd1a1267da770b40d1738c7d92693a2a8bbf512ad)))
(b 147
(b 167
(k 0x11106d4781f8a3393fa94434fe478daa922e7d91e0f293294ce4690b23b173ec8d464fead0ed83a1a7da32a3)
(k 0x294da668a3152dc33a02216931fc8d41d5a48826db27f24d2f244448ee0869526cfe3992247c2d4af928ced))
(b 167
(b 82
(k 0x9b21a8e9fa88a250337c8111d88a5440e5ea6a22242d941d1740cdf8e90d5153d7ea94594d13f4818683fc35113f63aa9)
(k 0x3fa2c9b2949f1da7e9f6d14cc0c2b74fb644bd1245c8f46c89519be10d12512b73d53667))
(k 0x670953f91e33a948b1ecb737c1fe6645ab4ed))))))
(b 103
(b 167
(b 169
(k 0x10d08d1b4b6868ea83c24994e4b712b5ba0e98a7a1d4b72648986b54e50fd92a32a2a3e2447e9e53b86a42f5)
(b 145
(k 0x90c15474950d091346ea6aa1a1aa6d3460e76a92344d58eca4548b31d4892346d2dca1178f21646d354d12dc599129f2d89b3548909f54976798ecf4f5)
(b 73
(k 0x3d6ef1f242848da98a362253d47d1b6899a7acdc424d5948de1e48b355210eed13d4918fa9707076a3545375218f9426a9093b4a1356528d8435aab73b411a9b849ab1d3f67b17)
(b 81
(k 0x415a2869eb1f4749306e9fce38fa969fc1cf323aa8a420f3099ea527289ec75655451f68c5c232d11e4fa5499a84a7a2a9eb47)
(k 0xed3d5570de3f9e437a8e3591279a36d107976a522966f46c3f9133d51da23715784886a3e79a29ea0de3f91c9f0de4211c2394e329fc7b1e4751bda307)))))
(b 142
(k 0x8bcadeaa390f1f1eafb2dc52a367d9f2fd0416af1d8f9fa44a06838a54b414b05aba0ea3c750d0be52c55fee3)
(b 147
(k 0x1a347084cacf26894a0db090da22f1d294f31514a44b460af322ae912183a2e869f222ad947ca3c9c674855f46c54d27515638fa8f0708ad4d0e4563a46a4e4cc5e0aed)
(b 107
(k 0x1fb471da7ac5d3744487364f31b223a7cc54e93d4f2046ca512e33a5a2184793451d1166ca468ba8e68c15db07)
(k 0x1e5770920a8fbd44adb254bb48f2242951247952d1048c1d1d3da2228841552914451220a671dc22d454b54782c1ddaa1)))))
(b 136
(b 94
(b 107
(k 0x7d7c9ca74a2439602a541423f01839fe94bb43950d1b89e35890c04fe7e86b58c5b22c7b1be0e11f071128ba0f0d51d1b4f4ae1fd3d2a48d26db2f7)
(k 0x2a48d3b46527c52b55254e51b26cb30a23ca7a3e9ca468829e48d484671bc8f1447dbf552f7))
(b 85
(b 167
(b 107
(k 0x152992248d13244cdc44a6685936d91099483f99a97072421325999a4a8589ec850b4ce9623c9b2dc592367317)
(k 0x21b0b374b71f4892548d2647e9320993ec353d205aa9c88ec0d09544fd4651a29b0b4cd3d1398ba0f1d3caa49c8de6a88946932415254f45260a88a7292c2c99a722b8ee83a6f1d3ca42a5))
(k 0x10544a3a768f6a90f28ea1634a9441d4ad526cb313b2cca53f501799f285b7451dfa8b8ad0b376a1256a7307454dd35602a7))
(k 0x779c9e54a0ee795495a4cbdc1ef3d5486d474e35293e9c9f2d54541e6722b91e43854c74a58aa9d27)))
(b 94
(b 142
(b 167
(k 0x40ce494a5e52a16a687d53933054d4a9085bd48154a66609124d93f0d)
(k 0x10d858da71cacf907cd665a7d9fa8920e7a94e12d49a34a74550d4f48aa168baa5fadf10b7c9ea7ea7a9281dc8b19d1abb2860aa5))
(b 167
(k 0x1e553052730d05d9e8ae9f48d1ed4e4ed0d548db090a1929338694ef50549433d9799a4c90d1f43f1eca95394aed)
(k 0x10b7aaa446df285a2a92a2e37d1b3b60a74a84fd09eaa5153a60a7ca1680a1a7eb7441d127e9ea1acfd3d5be79841dbb051ca83c04df2a5daa7)))
(b 104
(k 0x11d11d7ca4a2351d82c0c7c9f7151dc07b1d7c9f6469527f22a46952719ee7ea160ef1f234794de3af50fd6fa168d9c6889ee1ea7753c733f48d8e86f9e4670fc8f264378f24c9de0a6d)
(b 108
(k 0x5538c2fc7d859c6869faf51ea3e9029e87a9dc674f5031bc7f8ebdc1fa37c050b6f9c67da0f15)
(k 0x1eedf3ec8756a648d27c37d1a8e840be67296846b7d3d4947ec747ecb60611b1d1be8e9f4fb7a837dea7d474e33ee2aa1))))))),
(b 107
(b 99
(b 173
(k 0xaf09d5f8f286a4a24b5f15d5edb3e4b907d5495e928675cb7c2bd0a5492a4e8578bc5d12c4f1dc9337cf2ad)
(b 161
(k 0x3b4db40c44d0397a1a8b874be63e5f0df7ea1a3aa7c2c5b66f9daf31d28ba1a8fa222849d1e6267f)
(k 0x2b60676c5c579da789ff1f37c455d27a838cb50344ced799be86b6c50d5a1e72f44d036f9b6fd)))
(b 113
(k 0x791b6798fa7ea026f881b7cfd10d96a0254b6d06911dca32b41bf2d5f9ba76a0660a22389173f5113bd0156a74839d277a02184e93fd013bd5a06c9be5afd3bdbe95)
(b 85
(b 100
(k 0x10d3e43d1f2bf0ad77c444f5d65688092ceb494fd4bdbe6f0bf20db6768a12fdbe8b9f447e0e79a2edd)
(k 0x1e66f906808f679214c10df349d66e9da2f8df44cf340517418e93f50160a44932b47790144dda759ba1df0d1e4451dc22c055a23f010f590a1aef3f5bea1))
(b 78
(b 197
(k 0x99c7dde3d97c7711f358eeed20c18582db12a0e93a208ee49ab4778be74a0257972df)
(k 0x20e77a7e6f3fcf93cc20eed509b71f0ad5c8ee769826d9070110e80a3e428f26f9e6579e22b4df3a52a0dead47d261beef4054745ced36d3b13))
(k 0x74c0d0d3d4f91bf01030bcc854f90680946206db37cfd404f3488db20c7b1dc81a3edf4e92713)))))
(b 112
(b 99
(b 173
(b 90
(k 0x9c9068715c76a726316e2890e1390fd0cc6b111b7c9e2ab846dcb39889da7da1a16c791546d13c6315e5e93)
(k 0x3c9d44b15c104f2930555d29e9e62a2b9f6db0b18696a4f8fe2baae8db7c38a367897eed))
(b 161
(k 0x2fe328bbf51312b23a8689a5e79c441e4bf225232c5fa7ac9446cf644be4dd0ad4bd398b9626fc34ed)
(b 170
(k 0x81c9458c450d44c889bf2346c13f4346e564953d6d95b1722ea38f33953d95844c5db674a1a6c886a2491174e92fdbf2f)
(k 0x13d439e5e71147d1b4a53540c2abd5253b43652f8a9ca7f897a228a9e5f61e5f2789be869dae9))))
(b 95
(b 90
(k 0x3c5a66dca4729f6699e3010d380a5e7895a8391e739e6589d61ce7935cb74bdf71111323caa418d6319d6799e2569b61458a9e5074952d25ef17dbf4ed)
(k 0x3ccf2db03ccb66278a563d9db133fc7d87e9f6db4e5014bcf27f9da8f34ca10774382a984ea368fe42821afd2ac4c3f65e3f9ae80bec78b4cf2ad))
(b 101
(k 0x359e283079368b66f8965a8f67f23c1b6b50d76f9ac6f9ecf14e4633cbec03f5a8e65c9e51e0b63d9e506b1)
(b 102
(k 0x1be5ba3c7d912788fe035a15e2fb1c4551de7f569bc958fe769a6789d24bc7139d010f27f3c480b4d5a87)
(k 0x74d54ea162fd1d4631bd127a9da6d8da2e43f65a439d29cbec3f5b63dac4d33c8870f62e8f27f3c4d31b64b5fa779bab14897ea9)))))
(b 102
(b 111
(b 161
(k 0x17c9b0816b9ba7f39c358aa388966e9e24950d4451940df6609bcb9)
(k 0x444e9374e710d378fb3a49b3fcf197a4c10e554493674ae426e5e242ff43a064445b3789b21d7278c040c17d9fcd37c972202f93c4ed3d44ed4b2dbecded7))
(b 153
(k 0x3f4204fa3796ed726c4096e6bbbce906f27dfa80936409de7497eb9)
(b 160
(k 0x1af033bc9b37469902378ee7497e6ea0eb9)
(b 90
(k 0x10ee51bcef4b4dd1de273013bdf21271b4ecef7e9ba1949ca42670493e9fc9d0937d9063fa2e6188adc20e6b7d87fbe4e546da6789ba139809fa7f99c7920536b9)
(k 0x9b35c3885c9ad363793e3fbbcff)))))
(b 122
(b 108
(b 99
(k 0x25e3fc0cfb079cb5b7110513a8b93c93afd0795c93b010f3889be7e86340cfd1447f8e9daef)
(k 0x16d5a6f21c6701cbf4f27b1cc6b0fb568f67787d96c7b5c88a6e9fc18c6f4184b4fafd3b4e93ed15444f6809de9d031bbd1f8984ecb5f66ba8c27adb799ea80a0e7f9d62e5f69f))
(b 111
(b 96
(k 0x404f10969fb2f404f30321cd70b17f90e3f93624c4580be41e4e9404f1298b1404f135d126f9bc7d87d9bc9b17cd33ca42748793f4e93f8e6b9374379621ba1b3f9f6788571fd36ef)
(k 0x1de9b1fe4da4cd722225e552e4b17ea3a739b63acfb3c602519de1f7010dc404fb3f8eab93753689))
(b 113
(b 96
(k 0x3fc9b03c94e567c9ed03375013bc444b9298de779ba969ca13a3394c6f0534d8f6418de797ea2440cb9083944f22dcb5fadf)
(k 0x1e71196b6cdf494f93b43cdb6dd1fe518f67d9f2809ba184445d6438be1bf2d7ead46f9b67b4e9de25af340cff0ae3381a23a8641c05171f288bbc79b753689))
(k 0x8091231a1c1fa897d9be9f1b625e6da25e681a4e8f9da749be08fbe65ea1a0641a228937e029b35c0db799f6b935d134490aa3))))
(b 147
(b 161
(k 0x2227ca6d0d0448f7114aa1a13a9cbecf34dac47d93644a8ced107479464d9f607b3c912438de40bee1a749daa9047a0f3388a1a03dcb46f4e95311037c953a25b413ca429ca5f0d255f6ad)
(k 0x3cc2b5f64d9e71728c0f2a9474ed79a1a83ae428dd6030c45ce9d7d9224d82268a4ecb5e6b122a56a0e919e27f89b5c96e7c8f91365693b030ed54c1d62e9))
(b 142
(b 111
(k 0x12af903fac5174a837926e73e4b926d12fd0f61bcfb2c52a1f2894d946ef)
(b 108
(k 0x8958bf6567f9e72d4e4f54342c56a4da1a6b822562b920cb526d037e9dedf07b4646d7e9ea4d88f26cf54051f41ddf1d)
(k 0x2dbe6025ca24b73bc7b08980a7a31a425b9ae779f69f1fa5b8ef1ed2a608699d69b39cb93bcf33ec20f2d4552a1732b4d9828ebf512b1044ac4d3339aea3)))
(b 113
(k 0x184432dc7d25491111419d6ad9826712b331031ed1e12d5a699be9d1032a4df4e83ae228190eb5305127c92a1fa88bfcc1569de10796bf4888a9255fb031faf909d47bbcf679)
(k 0x24c3886f8088eb545c06fbf4393cbed6a41a7cef1f6a334c18cd3439de4f87e9bce940cef3daa481a22037becf72d21e2e7c83ecde718081bdf69d255dead))))))))⟩,
⟨(b 156
(b 99
(b 181
(b 198
(k 0x7e9d4b756c9f1515fac4994bcacc2d1b)
(b 194
(k 0x4f51f524771a63ba8aac8fe4bd9cb53cc555da9ca8b17)
(k 0x93dfd874cd174e4a4a722724345d039ec44911512b8f29e8fe48a5e3a4b5224911d24895ece81a2f2503fcbeba3855192a725668a2df2f0b39dd8278d4d0b46e7b19)))
(b 182
(k 0x1175752740c7b46c8f97eaf8f68d9a293ce44664e818f699a3e4f636e1)
(b 186
(k 0x27a4f9f76f018e66fbb2a06abb4c516669ea06ab9c2f31a2aba168d9c32f07b24a06b19325645fd9479534ea6b878cf6171f)
(k 0x3cc8fa4a7ea36a39e7031514be4a94a3e98c2c0753c913459e885d95ea74a9a929e2689da70a7317))))
(b 182
(k 0x27c554f21630f49f028fabad111f43c7f25cb718e7a5888fa7ca5224974cd0f69ce45b90f52cad27d1a31a3e38962e1)
(b 186
(b 189
(k 0x1ad463da7cb525c4b9724fa5e399ae7117251831bed6a7707571a565aa168f)
(b 198
(k 0x1570774cb853342df74f3ccb2aae4bcbc3c932d31174bd829d96a58a170f)
(k 0xa523c7b25cb128c8ba1e69a5ec1384b51f697a1e5894625e7d2646b2b4d73f8f14f83fbec9f09799cbcb145c4fa2f0f2981fd32b925ca32c49f34c1fd825ac3cef43)))
(b 170
(k 0x13346d0f57445e5e71d1481a8a99a372512f85a2e9985aa948f42cc12349727e1f3d07dc5e8a9992246aae8d8b123c99244972361f31)
(k 0x132c17dc5d1f46cb112f87a363bbe4ed41c5c6a283a9a8589f25c8d266b2989122a2d14cc216b14bea29cc3d17515d32511f42e4a8da2e768b11ae978911dd2f4c67aed2d51f8793329)))))
(b 168
(b 99
(b 116
(k 0x38cf4c324e8d93d87a568fa07513841f4da50c24788da4b9a6878751f45d5091a34d2f46d1f40c9ec3ce339)
(b 76
(k 0x91a4b3d5348fa9aac93d87ce40e339859c32929a9ea5309)
(k 0x3f43d11274fd12985a1e84893c2d1b47c7eab30f9e861a730f4a51f40d5d3f54d2750944497a528da068493a7ea233daa96487aba819faa4a528492f3f5094453a0ea712347902ba8622949f67ad1)))
(b 189
(k 0x83cbd355f569495114a49d0b79ca52e30fe3696e97a522dd2928e06356233d)
(b 216
(b 81
(k 0x9ca1e919fa84cf425f2985a1e9d44491a2249e160d69f25cad8da34e3)
(k 0x1234bd334dd110979e91e6cabe4f87f27c8f25e5e2126d25c8f26479245a71b097cf6725b9627ea1288c3c948a1264975ba225892265))
(k 0x285a309574c340d0f4443852e4c8e24f962b7109445a22530b3f5392526d4951108d43e4a8da527ea72536222750f2347111b119eb46ce77))))
(b 192
(b 116
(b 134
(k 0x15187ba536712349707f749faa1)
(b 124
(k 0xb4a2238a6c9f234f5)
(k 0x2362e4faca23dea889044da2e0937161622a49a21842770a7ea245d2146d84aa29ccf4043329fc755093a46892209513f4b15d53d2351114b3f8c646963094494543d1f57430c4569274fd3893329)))
(b 166
(k 0x52c2426632e11851b41cb30c27094a488c2ae2fb38a7484845df6979e491b28e24bc391c6e2cb3f426e66c3)
(b 186
(b 99
(k 0xe945390e26d0f41052229ee14f54d3c4d9388da0e2e13450b358f229ae13aa341743a8594a4293250848cf5693a8daa8b2c13ce2509225f8dac30e13b9fa6683ab846f294e2698da9d)
(b 153
(k 0x11aad23cb5334b11c32f1f685a5ea59629f)
(b 81
(k 0x45d0f4bcd3534cb0fb7091a7ed3c234b11746d286ba2bafba68a5244fd9e84be9a7f65d0d370a51c4911d67a3451b3c4789c6e13651a2192f3ece36596a0f2a50e34cb84914bd0934d3b67)
(k 0x4ed1cfb5cd5b1c32f30c29a8d1bc7556878b4c9f4196a589862bb37050c24e13f93f2f45c78c3ca743))))
(b 136
(k 0x4dbbcf34d1749e83fcf4b12846188ab2052a6ce244d75fa9d264e90619e9c2acadaa882253751575114e42d74932245fa8d)
(k 0x9b3caea0588fd3a7727c44a6e7b090fb8886243d1751430c456938444943096584d98c9f23d86a69fb5523443ea2849c2ae9867e83cc0c136fd9ec24a55748d43d393a6fa6d)))))
(b 160
(b 186
(b 204
(b 99
(k 0x77c0cf349d1f35d2f2b278a2e9794f3c4a12c563a99536bc3c78a5e4793e3c63e6c91753d2958e1f0b)
(k 0x2349796238a62a19a61228d28e1e530f18591a3898269c7c274b24894a3c859e170f5890f1e4bf4689142d59389a677))
(b 99
(k 0x43cf63c91a3a93a97d549ca629aa66978db6d57411b2f30e1eb2a167d027c2d223e8924f9c23c942cb)
(k 0xee831c47b25cb518c091ac9dd3ab147cb6aba619aed3332274619c439144591e6aa9889a8f8fa8d)))
(b 178
(k 0x2577d5759a46d55653d4b14bd3526258936369694c65e30a2cd559b4d0a11853a4d922428f21578526ccd11a4e9572908d4d9964ed54b213aab2577d4bc8d634db3d)
(k 0x1170b4c7e7a11f2c8db3d5f53aae91f4ccf127d27364e78589b4d42fb1f3680eb036bcc51f42ed248cf44d8da3191a4c65e4f9621d57b54d2f56d0b4ecf19ed561f29)))
(b 166
k0
(b 200
(b 124
k0
(b 186
(k 0x58a5e7d245291d56542c27e1670a12558ea48cf4fd2641e61210928a45364c9c6cb)
(k 0x26d0729626c53536ae9be7d47c351341de76c09be6acf49968c44978772341127d5293e4dcf5a24bc8d26d6f09)))
(b 182
(k 0x2ca6c6111e710ee5896e309de8f83d9c477964a5115369d027ca2529fe3e27c9d3b9be4192e1e67b1e45946cdf4d9f428cf23e8b25293615a4dd4cef2dce28d)
(k 0x11a49164791c45c51a510513ca167791a309424e96e2327d2dd27b2afa16e892848d94c2559)))))))),
(b 119
(b 108
(b 94
(k 0x4b65ef506fbd62a8cc050d38c449ea6fa32ef23a8ca1268936699eaf71be8ea1a155158c9d683852c8997b7d2b50e5a41da2fd)
(b 91
(k 0x23a24bdd073acfd3ec709f609aad3ae0e809fc3be7a759366f9c21de699bf3d3ad078ec0c61a66a89366f9f67594af51fa7d8c28ea2244a0671a0e07623a86df34c9b41e0315)
(k 0x3f55a792047b91e4f8b64393610331a6c8f1fcf2529073f47f454e343512c30814d91e449d623c9b3ae02b5)))
(b 92
(b 99
(k 0xb69f7b9ea75cacfd0fd1d522719ea51916d325c40e160d99ea671d42c48c35eedf0f7619f24bc9f8291e68bec225864592e47bbc474917b88b244f5415be7594a2052f01)
(k 0x3faed4a759dd2b17c3d54a449f250b4d0d25c22d3e8591250a1adf0fe4ba3c435f661a3a194d93ec8f4b9d63d91250b04217073f8c26f9de39877cad2e20e3c9267737d16ad))
(b 124
(b 90
(k 0x83d04810eb49606839a711484fb0e37dc541179ca05ee80c352d06ccbe16779f62871d4e4f780885cb5414860ef90ad37c3a95a0e86826c95354f5152ca3a4bd0737c6f969eefd)
(k 0x609be43065459b2338f2378ba9b0d4711ec4091e389011e4651c4f74d922a5))
(b 180
(k 0x20afb3dc809ee973f4a3069bd6568392e26d051e5334ecf51b21e8aafd6f86523ca11dc890f4d311d6f9f67e8ea4f9a2809334bcfd69a6dee91)
(b 188
(k 0xf747a029b6fa0e60a44a30eb1e536478fea514a5d91e3b946037c55162a946a516437e7a70a2b0544a624d)
(k 0xf72aa224bcf913195bec9893656bbc23d227b9dedf82882922fb8a885b4cf545ce337ceb1054893650bbe5a5d))))))
(b 154
(b 123
(k 0x44a449d424c32dceb40d114747c87c9314ce3a9d2ecab879f68296ef7139448912ac2d8be3c9022392e9d2de3a82a2b01)
(b 111
k0
(b 177
k0
(b 131
(k 0x13a87882a6d6740c7f77a2f1313a27b0f04ea24a517e3b0377a2a040a75124196a2fa2f1d80bacf71114a9361ee9b2253a5b94af3)
(k 0x42c8884591e85c0e3a96a2aeb3dc485eef34142d48322c91224eb8e87dcf60a96a2a79b7c4165e21e97c0d4342cfb415de7c8272818ebe6027988d4f54f415ee9b)))))
(b 124
(b 123
(b 90
(k 0x12f39e5afd3dc21f2d4f9024ec441229b2761e89a6679840a6c9d7b9f62824f9648127602f9)
(k 0x11121a4588e94e4dbdcf3888185ee9f7ca3443dfa1368ec3df24587ca6dee911473f5f28191607973916fd569360c245c349b3d4fd0814dbe5ee9d))
(b 141
(b 168
(k 0x8ea1e7b9ed0114a7ba3a7ea5e43a2c1be1e25ea507337a87474cc5b809234750f3f52f7ba6c2461e4e89ca54611ccad059419ee97a2c9344837245391cc9d5ac8b16c99bdd370b)
(b 91
(k 0x4044c52b96a6a9ca3a52c2cdf06fcee2a96a5e83936959ea2765940e16fd44416e7a859fa7a89d23ca920d112069b2261af7)
(b 175
(k 0x1ce959ec4ac73869faadbdcf33d5010fd56a2ae3086bdcf644898bdc895691d4f525435070b0b74753d4bd3153dee929c67aa5a79a2a9b)
(k 0x38cf6958e6419464dbf44acf64da022da16126a9234a323c891338ea6c957bc44f5))))
(b 99
(k 0x1152027ba5e79c0c43e1679a027d9ef1112d4484ed04f350c9580a5623d13859114750d53d437bbe414b1149cf71653a219222230f42cf7484fd47512ef)
(k 0xde7ea1689454a920249bcca73dc40df61ec9d91281a2c732d5fa79b7c25711779e62168b3acf36f83da0653c350b4c4f37ba3c989e622d0350d133cdfa7ba1a1faf342df283))))
(b 159
(b 161
(k 0x3ce572d1fc88c3ca511213652c0d2f49d3a2fa1e274894cd0f48c742953a26cf542d194265a489fa0a744a74832a50b07aa9506a7a5e8b06f4ea9e51a6e3ad9)
(b 182
(k 0x4758292a74a912d4eca4a322c2a65a0fd448c32d079d1d128795a6f8be4dc0d3a7dcf425a894e96e9a8f23f98e5a954135124d8aa5a8f2639471508ead4a63792a15289254ab20516a5)
(k 0x95a24df0892942a62a96b7c9b2b52b7ea0287a2cafa169699273a1e8ca5e94a0239c793650f4a52f45e2a6084ec055f17d2745d074bc97a8685b64df43e3b03)))
(b 169
(b 123
(k 0x86bdc4b91a5696e12f7ba0a9186c0d1112226c2750e9780a5691a22f9)
(k 0x2170d3bd0512b81bcd4344c2568f8192627a82a1a43ced1145b7c2dde692a1a47a9e1e67b2562225d054bd0b7c825e0a87cadde9b))
(b 179
(b 99
(k 0x96a2cc93651110d69a2210d4f50f4be06d345bdd0138c14a834bdb21024f8dc9d22c4743c45a3cc99595aa785b22d0d234f74747ba75a6f913a10f7ca448b27e5656946a79beef)
(b 94
(k 0x22486a62549de82a5a8f1dc77c1c81b7c959ea86894c35ee20f2d465054950115252bd50d4e44360a4e952a6a62a4bdd1627a4ea248d4e50d3ddf2d3)
(k 0x5ac449d13d2e9153d5524ea2c8e91e6cbbc455124e95af9)))
(k 0x11169bf4f90897c9eaaa9bf1d13b89a1e73a0e819e60f22298ef334e22a9088cb5e6719ea80916222f337d528ea1a0a8cbe5a959743d47452a1a2ec0495445f29b)))))))⟩⟩⟩,
⟨⟨⟨(b 100
(b 160
(b 180
(k 0x545ee84a8294d552f44ca8a82748c297a532d)
(k 0x26c5cd73dc1074b684919eb12bec0551025da67a308ff50e5b031418b9d2488e24d9ae919e67fa5204d43a0c8f2b51f26e03150833087bdf4cbaa8478ef7d2acda0ee611ce8f9373d4c5b709))
(b 184
(b 146
(k 0x39dbefd09347bed072b49b15a4da3e6f93ef1)
(b 153
(k 0x9d9f6589421e27d88b554b4f292c457d5456946497a4a86a0683ba4aa92658a5a27b3b7382fcec9326c7dcb65efd)
(k 0x2fbc5069f2c4932849b06d419424d9010ea368ba30bccfbaaa5c3c54e4986f3c9424c8f6ad030bce227fa02508f27d9cecb)))
(b 196
(b 170
(k 0x9b083779365087b739632b07d47936db4bc388f649942ad13b35ca12e93e13b4198471284de0524da3d622452f035419849b1b526df)
(k 0x504839be0be6f569624dbbd290352e8f65699694882368c3093fc0df4fbadfe13f07435e24348f37c9b1ecb177849b7c9736c7b32cb57dc443bd96819fee9))
(b 146
k0
(b 76
k0
(b 180
(k 0x45de297a83555c4cb4640c35b3f53347c79aabdce92aa16ea1465ee65c247e83da3cc517ca121c7d0798d8e29b20dde27ead4641ece222a3ca11f48326c1551e50936b734def51)
(k 0x9b38d440c2fbaac45035a51900f5beb7388f2fd0ef65877185ee3dc615ba3309)))))))
(b 163
(b 180
(k 0x47d2345c972b480a56768798b9bf073a4fd13b6f95a4c8f3112be94a3e083af9fc9f778978b9a680ce4284e93fa22539261734f29c9b20e2e918992848326e02cb1368091926da6164ed4e63ef7)
(b 184
(k 0x97d543cd1f889fa6fcf44d06fd1d3e1fadf3fd1f4990e6288dcf5364c9b40f29f284df419114db0c4bcf32d6224d8132613bae4a7041bcece9326e2e1073b26e02cb)
(b 196
(k 0x11711f3bcfe91b2c3b9367f95b2f3a44655a8d93684bf4d33b407d6fa7c9b44ebe7fa0e286ad3fd5526c3ee763fb7e5e1b4ad37da711)
(k 0xc24ba5e48a4677a024dc24e947c9911f8da86899fe09389a84591b44da5e3ba3f3d126228dacb84bb4fd))))
(b 145
(b 99
(k 0x1113bd2b1ed1540cff4050d4e4f33a4445d67f9d2979e624ae980b7c0932d82b2c8f9fe0fb2f3bd0145e0a79bb43a64a25e7b86a72f7)
(b 93
(k 0x12679c8d173fcd71ecef4043acdf829fe80c6c126eb829fa809af072de92a7a768186669346e1af7)
(b 102
(k 0x1d49f2c4871bcb91dc1fdbe7f9a6418ee9318c1be7d4f9963b87eb7d073cd267f90e6b)
(k 0x3ccf69f06124d324890e7fa02629dc76841dda9f29e0a7ba327ea1a7d0df769fa748f6659e67595620aed3bd013dd3210ef31fcd3498f320aed3a52d3f479a027eb7c41ddb0d11776bfd3e83))))
(b 160
k0
(b 82
(b 180
(k 0x4dab4e93f52d3fc5f165053ec1149b77a0acb11574aaa7f8b27e827d864526ca72c4939687d5160adf09ca4ca126c47c24c311122d16aaf7)
(b 196
(b 132
(k 0x136ef3a4989be4fa0e8f83fa6dde5a8f67f9f61369f1bc7b23c9374c1515)
(k 0x22e92bf5113bce9059499363886a5087ea4cfb3fcef26ce96f9744193606aeb3ed264c9d26d2063693682a3e3ba727d9fe0938894efd3fc24dd7053bc9b46dbe7d))
(b 176
(k 0x3ea3cf7424db5a44d285152b45d014a4e8a2e89b424fa50cf43b840517b4bac3bbce126f9d27d826dde7da7c7b264509e67ba4e8acb)
(k 0x222c339d015344d545393ecdf3a44da027ba6aa29d2188b249b2c6d0fd6f84da9adf369fe7489e9b5551ec7d9fa555d236b7c73b6d863fce7404db65c547d))))
(b 199
(b 64
(k 0x7d23ca124c6d20a73c55514e4c34d41f5fa49a0a559fe1fa493fd421063dbf4e948cb49901ee5efd1fa7fa4d1b6f830a0c912841ed563e942309228f7b9330d)
(b 55
(b 167
(k 0x34d6f114bd0141d1f13b79a8e9fa0e77a028fc1429d064793647c2732f6fa3e8f20cf64c9430d)
(k 0x3ac7f4bcff22e7fb9d0934d1f1d29aa2a829cf0108f3da5656a0225f05405394d9ceef22a13b3ba46cb41e0a589de809faf3))
(k 0xa13a49b5b871284917ec9432d2e508fe47956498c3050931ede67f95a4d9d315049b7dfa7fa569c9962b47f2449b030b7c964d96a31a3c3f83a9fd1e3e9edef0d)))
(b 208
(b 64
(k 0x37e567d3a4cb0b5389564981be7d5bda52d50c14990ef3895649a72749395448f3a4fd3ed424c88f28493164b52b46120c997bc3515)
(k 0x4fa3e6f9d30541ce70c238942276df414fa86bf41ac7b4f8831c5424c886cad1f0d7071b51e5690d415092c5394dbbc1f60a09924cc305285966dbcc444e2309321dc612648f47e0a8395b47e1af7))
(k 0x1ad5b779eeae9ff0d0285d7053584b9266b23cb57e832d26a123cad7f9332d)))))))),
(b 119
(b 153
(b 107
(k 0x950f54a91a9e8a1bb4af3d60a611c28a9aa769ea579ac3d5c23e9dabb)
(b 115
(k 0x7927c3321d571155287e3491e368fa4396e97)
(k 0x1153784cc546f90890bb51d03ba1c557648526ff1054553d9da42246961f6d53b418c6f9da17214cd1d3d6ae13d8aa7276ced1d56c19a918aa324cd2e866b)))
(b 81
(b 85
(k 0x296c13c4c94dc1251a5a9924c91719a6e25d0c234996089631a3f1b0af4c91aa7)
(b 75
(k 0x28ef3133799d68aa864ca361c94e1e747244f531c143d49f7faec76890a1d334551d7f884abc91455e6cd084dd4ad759eafb)
(b 115
(k 0x1fef512f3c94e308797aa54a923c871b4248d2ab89628a861c4634dccd3790e91)
(k 0x99095304993350bab92e8d992433eca70dea192e788eb53a3664c5c8294e9ea3a7a899c14bf4ecc990a36f3049254a5246ae9f836a349f25ca72548f2b62e123153d4f10971b29de6bb))))
(b 171
(k 0x24c8d2441ea8d244de20a4c91cd649c5c28491154cd3592149932bd1219f9e62af051bd213596a49a6e871054a95a1c5263196a07131bcd7697)
(b 123
(k 0x59ca67f23c6f29d0d47d430913f8d64f91efb07f5f9223594e50a1c258a61d89a0d9922793e7988697)
(b 111
(k 0x1d66b1fd1b50c97)
(k 0xed4bcf525d1b0a7484ed329528da8645d2f10f4329d1b3591a46c50cfe8d89649af46f59c8d51c870635aa2e99aae8da5ca6f33ec29d1aa184394f094554b8288acde5e109a79adf6eb))))))
(b 123
(b 154
(b 104
(k 0x32cdd211acbb0e2973ec1439b9c62a9092e35a3a729f677)
(k 0x1bd2e5d9c49f14d8a90e66a3a9d09d3193e8e87109c7f1850e3b8949c51d0fe35a1c3c56a359dc9737a443c69a9b87f17e2613b294ed1d669361e24b9b519909f699))
(b 112
(b 169
(k 0x25eab264d7077b5a6e8f91f4ba1a097371de8687)
(k 0x4e44129d0d1dc529ca758ee869ea74cbc0ee71539424ca6c0991c6d2ed94a4a8c9ea132ed3d5418ac4c3d4de7594a949091ad0e4c92e14a4bd3491284993ce2b05))
(b 98
(k 0x4144a6268fa36a68949b64286bb4fb0798b99a4293aa5a26979aa4d8c2909fe0c24b94cff79845d9b1f23e88a5f21789433c5f715)
(b 175
(k 0x8d25cd74544b20c9b334ab09226c6b1f50a4791a4b92247c8f2848d25cc2a7042c7d42529062b4f5469360e2ed3cd153ad1d39497a3af5489bcfb)
(b 189
(b 77
(k 0xb57490b2111d155227890a36c244f9223b9364392e334911fc9b45de3151435094d485224692e22ea1234591b436a4672ed11d46a2a12e4b45d424551d4c525485574e522234852454af5)
(k 0x42a7c8725c29d424793a3b97e4b93d3246d18d1a6116f3c65e1ea9b98d172f4fb35c87a1843a7d2e0b23bc54ed4149118c2962a8b9da82bd54e7d))
(k 0x50da5db291177f8c66c9f6438a69789d3d4873ed2f3bc543f8da9093a6a826d425f8ee7d8c2850c2a08ee7da762b11))))))
(b 131
(b 99
(k 0xa7c0d1714f81a5e4c9c2eb1bc9708ba9d7a72881af47725dea559d31f)
(k 0xe5082a64a69ba2e2dd217091a25ebd50e3ef317a9e8a654a86286849dabd8291a97bac14382c7c994f490b845f9e22d45518e8637c551b7982657b051fdd6469dc97))
(b 143
(b 112
(k 0x50c9347d0b12d1b23cdf22a1da836692e8292685a3e97bfc1c51e164df41a9c5588fbb4f51bd256ca1a828fe1b4ed3d62e3d5be0dedf15df69b)
(k 0x105a1953155a9f67895a4da727fc44e53b41bde685a3647896454ed4e491394ff3c48f538c60a6308def3082d2cf14cd21799dcfb5a8ed364b53ecdf395371f14b4ba5e5390685a3672c0cf5))
(b 121
(b 107
(b 99
(k 0x35a44245c25790a632644cc9427aa1414fa2455e4c9c2eb)
(b 81
(k 0x1fcbb384af10530a429907fbb6768f9e692a74eb)
(k 0xf107f485053e92adf284f3065798242713ececaf7f9428682850a49c0ce1244455d6769eaa58eb829f5be6b11789850c873b18de61bc429227093a578949f4e12bce212303274af669adbe83)))
(b 99
(k 0x57c947d3ac2bcd64c98ce11a48312f4c8d23e8e23c90693)
(k 0x4dc12b4f35895265fe6f46c8f0eb3589670866bfc669c25b9e275a6f3b3784ed9a358e2ff4382588e2766f6f95e479acc6830b746dbe799153852f7f9d68f8ff4dceb47de293)))
(k 0x22adf48513090bce2a899bf110974994e286a73b9360c65f2a43b090d5d4b7fa86770917a9565496e78a6cdf1f1ca4651d395227d9137a8859ad134bc7fa26970595d9364a94b432a62ae1))))))⟩,
⟨(b 182
(b 100
(b 153
(k 0x633899e3cac5211fc81a4212a7936cb18a9d22ca1a454e13ace93c51b3bcf344e5abd)
(k 0x3cc6f4ec93404b133c7b3644b5823d9172c62a519df0f1156092a3b99e9702c946791c58268a941e6bd3ba1a8f9fe202b16783e9c44fd62779e536db))
(b 124
(k 0x7fa84b3214793ac1de6f1ed421e66f4a92658c743ba0277a2e759367f96a679630f0fa749e2779d63c879ae49b4a838bcce93fcf146b6c1fd9e6090a5891a202d93fc773ccef1fce2a5)
(b 136
(k 0x51e5289a16f947c305f30f40ca545ce106b6d8be709ca4b94b0105291b1f60bbc1f5d2df)
(b 154
(k 0x9510f75a9a4bc14f34e5194f4589be9ccb426a95589729ca34185be4ba1eb707fa95b2798cf8797ae50952948d2ddde14ac13acab2dc8d37e020b130a54653947f1247d28cb72ac58a35e71d)
(b 88
(k 0x3bcdb0ef9c9e66dcb4a50d33db942cde646a4a1e7292365a52a7a2cca536e1a1b6b31c56e147799edcb211054f4f334c973fca51c49b4e4fb15)
(k 0x2354b050f34a91b1d07f5287ae5087bacfa59cb43e44d1be589fe26a549b8e879ac53d41434cb14aa5c5e936589fedb1628e9e66983f9de7aa51436ca0a9893669a3e8ea42a48b39eb7cfb15))))))
(b 192
(b 153
(b 166
(k 0x626770345cc34048093b15034c4d86829628db8423513809b68b84696e69829a71f)
(k 0x469a296c15173a413a8aba63f0121a6b9728582757a39b8606ef3c48183092a3c91e50937033bcb9619228582550ec3030af6064ca762afd))
(b 181
(k 0x10382bac8b2652d47cd33c4e909169a2a809c225b0b4059e61be426e3e7596223e9d3acc345d82ef)
(b 146
(k 0x97c0c859e28a99e749f27a936868cf3d44be76aca0a46bad0b81b641168d6793661a1a1ea8d424b7484bd435151eac38fc0413703758295ea5d98648b049b8fa16ef)
(b 104
(b 141
(k 0x8abe5053f51742cf1)
(b 161
(k 0x235d686ae48344c4e986b3a1a109414d2a32444293a4689af58fa06c1)
(k 0x47c0cfd3d47722cb9434f105cbae0a8b9d278c7c6190d40d827a861a3c7a9866890a81922c18f830dcb03454f906f60a449d2659f01)))
(b 97
(k 0x244c944c9b364469324053a81922c103e63f473c5c67eb4ccf)
(k 0x38d0345cf5089bd5865b92274bbc11aeb3e5b23d5a60a161d0c30dfa84a0aeb10937a0b1f778e145cfd0f99ca0622f1f7ac043858298a1635a1a5ca6e304b920b178fbbcbf1d))))))
(b 153
(b 121
(k 0xff12d74c0cf13cd0d1ea86bbc1462a90a7a74c044b5d607d50985da0ae9863e7d435eb05)
(k 0x3889d0b505d2c34154745c1031fbb51d61a0b012dc416028ea2ef51473d60ad33bc16f0540d1d70881aec9d1fd1d4149176a1a27713455ead7))
(b 97
(k 0x125e609530bcc8d3bd1eb944c6b26c3b60a719fa455f24c9ead306b4889a3b9665d87aa64bb184913e9033d53a1ea7746b04cf)
(b 104
(b 81
(k 0x6186e69c54bb1a64e9e64ca8c8d0bb3c93af504eb4d767f)
(k 0xc119c2e5e69b93a9e9cb1730d0d01ae3eb9478329f4c32749106b31c358241bbccf1fe12a1a618ca6784eb04e123c853460619e633f810d8298cd646b0522d9))
(b 146
(b 161
(k 0x11f1f26c909761dce946922c1)
(k 0x47c673fcf3325572e412d97b04f14049d1dceb8f8411dd2f26de6bd08fbfdda96a1a4da8625ac1789727e837cbd0b4f42857296c15d62e52d79827a913fa0a689f48d2dcbb09b5ea75f2d9))
(b 160
(b 121
(k 0xca20a633e9ca75a44bb134c310620c7ba69d64da740d4fa8aa2e66a3a23e61829d29484163ec120cff22ed31fcf3139d6a1)
(b 161
(k 0x829e6b926c3e946619ea244f530c8d1c49b2ec9d8fa06c1)
(k 0x35898ce7fa3e69a1e6b97285d1d371157fa029da6e759e670a071707cb0c7d509661767d0950d4762a4e880b04cf3acd33ccfe20a74b0522d9)))
(k 0x1ae60bbc7730ca322ed333c3e5ae1b30326d173fdd2869d67a844deb2d26d09435de719291827fa6e79b64799ea75936819c31714d45d82829e68997aef8e91f3ccd31de1e7b)))))))),
(b 112
(b 167
(b 99
(b 101
(k 0x729e4b71b47d46c571233a87518c793f67af1)
(k 0x2371f0ee3684353a9ea4a789fc4cd8278a36d33a95cf307e9389e6c91e7da1a779e2043aba3c4f15c793c63e63086a3e7d9b275478ae275237982aa1b333ed2f46c38a748b9e4d93f9e27b))
(b 141
(k 0x21a9d2249912c7323c21ad712e3641c9978a0c2a294a64911bca1418494866f12c992752e2564309c3f12c631fd1ec1)
(b 176
(k 0x133292843e956189424cccc9f08f3db64244a19e9327a83da653d1f41bd0647a868a55)
(b 169
(k 0x1ea3fa74ad25c9f18cf12668ca3e7893ee5025a3d821bd6a24545264ad224790a2d54f52a9223ea74f67893f0d)
(k 0x8fc1c92bf51906f16cad8d96a3184353a5725c9118d820aae52449d1292fc34f60c14bbf4f93c4a1274ed1654ea6678c248f92e50a326f96e13b59978a14fc367a7f)))))
(b 143
(b 163
(k 0x2b53d2524446b4352e5093248b4c7b27d1f)
(b 169
(k 0x9799b04df4ec9f06f1fd5a4f91e9d)
(k 0x23e36ef364df1177a9da13b09454df3950710d77be4ff2f21a12fa8cb525455ea83a064bcd976856c349747df31310d4c9f2819177691272b4c2655a1df33284f947c9f958f56f9da1be9f285b305)))
(b 161
(b 99
(k 0x12f1fcae4321c9f23c7b244798fe3a8f947954434f6a68fa25efb22f0940d967906d4f906f10965b90e47897c5cf69d)
(k 0x25ea12649d0829e92b18c6f3c49f89a0a478899550512cf16fa0c0aa87869321fd3aad10d4c85a9e93e3e85d4887e9c45d21a7f12c2abed3a7b))
(b 101
(k 0x82b7d1345cf13a412f35bedbe74a268b8fe6c92d4551b10e0a7b1cc4adfa7886cc162e9b)
(k 0x79a6d133d4305123d92e3583ce8a97284aa12ef34dc14e73c4d30d64142b5fa79954792758278897bf4f34d9a676897a250d44ce91e24e91efb09990d2e479b3050276c6977e90647a6cf717)))))
(b 116
(b 100
(k 0x16a711541c4f716a1a4d882a88aa8313269a222a93697055435064b90e4349737cc9499121c4751a48921d36a1)
(b 166
(k 0x4bc0fa6190a5c550ea819024fb2ce712d3e9f690869829e226c8724cd7324f71598ba467ea3a2cafb7bc34325967b8cb8f93647c14aaa1)
(k 0x3cd0732d0312525c6188a0a869054349f1bd32f73bc1decb3c4f94d8de499024a9563087ba7d2f0939ca1)))
(b 110
(b 142
(k 0x1aef93ccef07b9f68a27af76c9fc252a8c753d0aa9990a3dc346d7ba2a9690e79b4c222f7a2a768a9f2fb03ecade67d88fd5d3b2f2994446ca662a9f5ee154a11f5de1545d4750d1097b9f5f305)
(b 100
(k 0x2229739c713ecd73bc25cef8da223b5ee699bea107b25cdf7e9da7b9f6bf)
(k 0x1f2d341bdc20aa18a9de739ee850f96992e838aa44dce8aa4422606839423e9ce0b678a85de41419526479430324478be40f136a0e7aef11f4a5a69ea3a829f5eeed)))
(b 101
k0
(b 111
(b 161
(k 0x156a26aa647132d3d1fc9b05537c85379ce4487513d269bc1b21cfe4da841e4a373906154713dcde0f6f72843de1a7da12449bc5d3f9369d)
(b 167
(k 0x12b03086b04f9979a6a11a62b8de26d0d7ca229d0348aad53d49d978794349d474d51b5a699)
(k 0x1f6bf3e499444868da7a92a8488db9d114ebf44a9421ead34c93a182a12547b0f6991fa9d379e31704ec6d42889a64492a6a88dc35f24349d394fb3c532d7)))
(b 167
(k 0x6324cfaa30fd2f40c6f25440df68e9fa88a741e5f64da0a194f508372a151d1b437a741561a4ea3a799081f66694c15073d447e0a90c35aa99)
(k 0x22682a649d26ccb04447ef34b84c8e2db739361ce7d0977da74f93b4953a49b32e5e930fa11d3892f114e9aa4a8f5079c44fa7e912d537cf120c7939c9d36d32c9)))))))⟩⟩,
⟨⟨(b 157
(b 91
(k 0x8e9a47124442e06df122892941de69294b28d07ec55127a9da349f2bf077ab4cd17889b8d09334ee38889bed036f89ebbcfd335126f)
(b 83
(b 161
(k 0x61354284a6449aaae8ee4342cab04147912408aa3492a3ecc495a266f)
(k 0x22afd12f379c62466f4bc534edfa87cb4f742c2d88610b96acefd3dc81298fa558fb4acde284142c99694c552046f2547d1dde71110f446aa978aca84d5204792ae1af9))
(b 123
(k 0xea431037b887bf4509f288bdcbf298fa7f092a228981a3a768235133d779f23e9cc09790ecef97b9f68e8fa71a2643dde77)
(b 131
(b 79
(k 0x434ed1dd111f42630351d3b29b6c1bdfa7bb7c3f62a8ea1e6a91a929da86a127b9de079889fb3d4a4ed0f292c560689)
(k 0x3f4df42d0f3bca53b43ca3c7107c6711121a16779dc3e61e858f72248d3b567436064350f56dde7f1b66f92a0d4873e9da3894a1bd1e222f33bcee5b))
(k 0xa6889f23ebdc40e56db1dc12b7ec45032d8fe2182d9847d85b7c2d8e60597b8970d378fe0fe29c0cef858ee21a6f029bf64a0f2731be1a8ac0c773e5c6ad)))))
(b 167
(b 67
(b 180
(k 0x2b294a5690be4b7c44f510fada2e98a8a9ba169da963ecf595bbc0f32f34c612850f1cd5a0f245478fa2530f34c2bcbd3703)
(b 168
(k 0x87c7529444f321e93a5e859dc4be12a5a5290a2299a162a73d4be1e9b)
(b 188
(k 0x21f6f03bbd62e989368795d79bbd27098ab4a63e91e379be1bd2f23d0f1147d4dc0c1376f8789a47911204773c83b9ecad26d1ae1)
(k 0x14b77a070921e79c4442e32709034ad3611f031f50f98bb4fd07f84a2e4d8de9582b4de792347323cdf53c979a69b81a1e21e4326e220d4ef33481555c325))))
(b 85
(k 0x1475697e60914778866487e498fa79234978408eac92b49302d779ed421987eb2475204e33350b3c840cbcef1ecf3059aabe43ccf711112e14694c389e677889435493d9be399c66f)
(b 175
(k 0x11aad023b4327c3c6f1128f39b250b3040f21f298298f23f11cf334cbf284228a62c88e6f3982c9e48d1548ebcc1161ed3338469ccd534c4961e791f452436919a66f2fc9e9b)
(b 166
(k 0x45e4a95a1a5692f4da16ef)
(b 94
(k 0x86773c8b790c8d1bc4f3d81fc3c6f4acf3235366abbc4651a4647992a426a8879e44f23c6f8eb84298a114d0d3d8e625f0916f21a5f0f4ad274d8def9)
(k 0x4f26c532b493444136433548d708ad378c23e92727))))))
(b 142
(b 161
(b 67
(k 0x2aa5317d2b071929094da944f5fa81a16df0fb4f9ea84a1e2569f4250f40d0b96ab422e95d45ea83a120fead81a1f1d)
(k 0x1370f96bf44dbe509109a5c74474e61bd165295a12f339bc4f4d8bf0312d95a267c94a8b992256899bd434bceb4ce3a85bd48894a568534bd0723414e96a49bcf61bd1639a167f))
(k 0x25e79c0c5684dc3d0d7c9d644a0e7d9bf0b03dcbdf27a848be4c26f83f9ec81a6cfb49d0d3d4c93787f1ea3fb7ca534d0f2243b9be448b24692b224de4da4516fd))
(b 122
(k 0x40dde7da172d494eb1121f49b22c7b96bf4206db96be481a0eed043e832f7ca0e449c67985b14c6f1848b43dfb151033f65a7ca0e92897b6ced495def5)
(b 102
(b 182
(k 0x87b244b62a3e8dea2bf49b434d14850941c22a7b26dbefb1092da2af9037a6c7323e061546f3fbbc8e9a24da426f92f1de5b3f65a053218b67eb262af3)
(k 0x3f5127b2b4ed3e49307cb6cef3d9263f4ef40d5a87c343d89e3fa1671a1ecf))
(k 0x1eccf24c8b0cf7c9c67785914c413f9c2ad06f8192d3d9c289)))))),
(b 154
(b 212
(b 92
(k 0x237593644c9fd0908da7ce23196ea9a5eb88ad1c5326b)
(k 0x592e9560d6ef1fcd74f85d0fc3d1346349ce54b9c4a32dc0fd3647c9b4f8714b9f41dc5d288b23281fa6ccd18cab3ea4406535c9d1b4bdca1dc8f1fcf53696a99))
(b 113
(k 0x2d4fa9b23ce5143174df5563287a524bdca92a44a322444a34b7)
(b 168
(k 0x26e534f51c234b7b39330f41c26e7aaeae2aaa532f0719e9331f)
(k 0x4bc7c4f2ac4f65e4695a5a99a6f2dc2b8d677ad2ae9ca4696e9f11e2493e123497291a13e7d1243ea449b0fa249c4899ede499167729be27cb7554e595a0e234772449f37e7a5f))))
(b 136
(b 204
(k 0x1c47f25c8f164b3184890e2858ee30a12489be449de0f69728cb14449f289f4294e230a520e2a51452284a341b536309be4692f4a512b7)
(k 0xb4ca451124612258112992a3220f7944549464fa7cd74465113bcfa9293248d3428b7947c28433493e8b3d756d94a12b7))
(b 145
(b 99
(k 0x14f4cd4943d1b42d4d4d45363288a932b0fb313d5253e41b5564294f514e24492246891224cb1b48d1f693a36710c646a5e7eccdab3d)
(b 115
(k 0x6f9327b28c5b8de8f2441c4899e9464792277)
(k 0x1f6529ec7f2448d1f493a7676a167aa366b34c11b2b35828465aaa634b37cf6970a53f8f65b85b9f4fd23493c2c994fae44a5123e844cf50b989ea42ceea3)))
(b 181
(b 198
(k 0x4d9f45f2349927c5667a84c2c97)
(b 204
(k 0x2851b15d432c50b2d425cb1219228910b5187f6095aa192e286fd42d2f5a9dc605f258ab62c68a858f92ac89286129b)
(k 0x72a234502868b333e962a3923494252514f84a9223e97a2ada9dca4f942d59)))
(b 199
(b 55
(k 0x7747d4ab51fc79a5e3f8ae0ef4d13d0b3e527a79de58a6ca3a9e2de3e6b830ade5e69a5c136efa784dd4d5b5ec3e6368598367978b918ca12de3e8f)
(b 64
(k 0x52ad483264b92b41f6d32b96a1f2f347c9e9b0a51f91a24ef347cc64bcf6970afa5f3d84942589ea8f9fc42ca1658fa46a6a98aba3e4fb49cef2c52f2be77a5f099e9ca8f)
(k 0x244b52141fd725aa3c6b07e5c85bc7cf67ca5c2c43f3e84bd1646368ae2c44f15df62d45742cf92c4ee3e4fe9b)))
(b 208
(b 64
(k 0x1fc729326594283a334723c989094c65688a32fb09b5094a5192e729331f1563687e924e22f94a11eab294b1448c22dc771c461225433d)
(k 0xfdbc9432b41d313ed1c8f2c4b314f939a612e4fde4b140de6a4a0f2924e0fa970fa9f296f2136f3509633d02f6715cc6d1e4f91b295365a9eb1f))
(k 0x4653103bbf64e8fa328dcf498bd55d12fa4a6a988a4bcd5f34cafa9256cbe7b09)))))))⟩,
⟨(b 85
(b 111
(k 0x1ed431e22c8f685c348b21c1e461788f6478861f8de2680dbc42b34aa41e5e28da16530708d5c60cc8b7891e77)
(b 81
(k 0x42c6d22ca19e245ad68594eed08f718ce53819e3b1b2c48f3c49629a9445e8622e4b3a5e24594ecb)
(b 93
(k 0x1642b8e97c17c812de564a92c6315b76a9c6d0595896e318da7b)
(k 0x76aa45392a69a565491c4c4d32a656789da32a16158f63e94c47cf5354e11e5761951f4a96212f829deeb4051738c1ee2e79cacb154a1a5f))))
(b 70
(b 111
(b 178
(k 0x47b8cfd0a9809bc7b3bc870f12f90e378f717)
(k 0x22c6d06d8097c3707f91ce2872040e1a5a67174fd634ad773bc6e439ec0ac8b53dfe25ca61b9be478ff14d0e13971c04df57012dc29736871924de4391611f31564df3c5ea69))
(b 93
(k 0x20af56f99684a540b394ed3447b07b4e55e769461b9965903dbd5de858c68e9468100697dfe178a642cf6209866d)
(b 69
(k 0x20aa121282a627a9053d521495296faec0940b28d6e0ac4b4f852e3a76a0ae1335021eae128d16a90f5444fd96a52aea6a92858b851f10368bfe3a8292d4750511680a0a7ebd5be95)
(b 63
(k 0x1faf596a3a61b7ca112674a1682b2ced2a4319427b)
(k 0x4390c58a867f8461b9ec6707d3d8709dabb3d43d5054b4f637a42a912e31a55be509e63b0e13d509658a2698633ac8b186909c21054fd4c6fab91658bfc458daa58ce49c2cf16f9e647)))))
(b 95
(b 76
(k 0xad1017f976385be719465f14b80a36859e2531ec6707fc24768f)
(k 0x2163756a725540ca32bc2b4d5408e2328ce3ea127a92e2a8f66195e491161d8fa299529112a2391e06e6f1a43791d5a11c950fc3b298ce79))
(b 120
(b 76
(k 0xd2ed151425da92a427aa9505090a728ebe4ee38a45293343f6121fa4b1bd2214d8492d9b2d14d779f294a161dea5929be256ff50c1a64295a7e92b7e0ae1)
(b 94
(k 0x859ec67102969a62c8ec319162c8a24b91c1d8f61447b248ce3b43d0b27b2c4258b2670d892bd51d14a318f70504b8b9c63dcb44a02540a94710f45908599d4aed0df7ea1671cb48677)
(k 0xf512db2a72828829c5c29499a4940ca33b4476ea0df70924a39682ca8dda1bf2d2e3053f535295ea79)))
(k 0x285bef50f47abb4d12bc529be788f677))))),
(b 143
(b 176
(k 0xa58a9e5574ed112645528d031842ec928ab54286b95352f4ce42848a6bcd5f4ce5a911be3e8e2628c247a1615d8256936af14597a4a1a4c1246622d5e66f9214b51545c9b55e86f5)
(b 182
(k 0x4ec9d4945ba4ad54a4bf4850906096af34250a0531de96b537c9b2b4c14ea722647b18d4d12c37d424d95a6f23d2957cb411ef35795225c6f26cc14e92a568ff2757f15)
(b 194
(k 0x9d97aae86cb5254645cdfe9d8ff37e8681a5f15)
(k 0x4365aad3c4f33fc17eff4550d7ac2d2502b6724bc35e228697a4aad26d5740c2266fa591e79a7609b3cafd712cb4d565fe85834a5c8d4bd832d7a88fcbd3950cdb0b9a3e6f7895aa1a7660d362b17))))
(b 179
(k 0x6b4d95a10e56a9f2b0a396a1a9cad6ff1c248b7d728a9b247023e62aabd6561dd4f7f87aabd2d629b32f)
(b 119
(b 176
(b 197
(b 123
(k 0x1e421cd6911248b234a1354508d24692224662f5)
(k 0x13b084a3dea8fcac7750d4f2d44248f35a3e5aa9e11f7a95e5a94c50e12909ea6b55676f322c23cc23c9229682bcd73b2d56b52deaeb25290a5a29b3b849aaff))
(b 215
(k 0x25b2b1e69d95a6a8d56f9bc3d6565a9fe97090ced2d7f9ea7591656a3e5a91f5711579843c25157fa4245a3e5a890bd4af6f95b43)
(k 0x47c285ea8a9222c91b3b15748891356869925d1707d579aa14dbc9a5ea94a42b72123fd3b2772d3051548a8a4acf33fd154255ecd)))
(b 158
(k 0x12e878ccb50326e8ca4a8b9caaf)
(k 0xa1c542955a96a3e9094d2948b2d4f14a62a5fcbd1910e9696e8686b4565e4c872b85090ff7898247c559b1749412aff2a48d495c21b6992848f22c7d5794a5f9ab11)))
(b 185
(b 83
(k 0x2460a43d4c971226da64414f562add650f347a561b68f8f9326c87ac7d112dc9d14b4ecdeaf2658a7f88f95f2d06d3ea2222932515093d55f05609c32f)
(k 0x54d8a9b4eca33fc1eb3b979d26692ec105ecbd4355c9712d9daaea192eb589650abd8287))
(k 0x1254541829d2be5a8ac44f54250d0c1abad6668f32f4c1a19530509d936536295a2f415eab8293b3a5113593ac526cff3d9115a92d4449d9321237196a2305385832f)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x4c0040102000000000000000000000000000000, 0x40000000000000000000000000008000001a00c0202000000000000000000000000000) ∧
ClosedState 279 (0xc0040104002000000000000000000000000000, 0x40000000000000000000000002004020005a10c0200000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040300010000000000000000000000000000, 0x40000000000000000000000009008208001a00c2202000000000000000000000000000) ∧
ClosedState 279 (0x1000000c0040300010000000000000000000000000000, 0x40000000000000000000000020008000001a00c2202000000000000000000000000000))) ∧
((ClosedState 279 (0xc0041100002000000000000000000000000000, 0x40000000000000000000000002220220001a00c0200000000000000000000000000000) ∧
ClosedState 279 (0xc0040300080000000000000000000000000000, 0x40000000000000000000000000000020001a00c2212000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040100002000000000000000000000000000, 0x40000000000000000000000002000020005a10c4210800000000000000000000000000) ∧
ClosedState 279 (0x200c0041100002000000000000000000000000000, 0x40000000000000000000000002000020001a00c0200000000000000000000000000000)))) ∧
(((ClosedState 279 (0xc0240100810000000000000000000000000000, 0x40000000000000000000000000000000001a02c2222000000000000000000000000000) ∧
ClosedState 279 (0xc8040110020000000000000000000000000000, 0x40000000000000000000000000000000001a02c2212000000000000000000000000000)) ∧
(ClosedState 279 (0x8000c0040112000000000000000000000000000000, 0x40000000000000000000000000000004001a40c0202000000000000000000000000000) ∧
ClosedState 279 (0xc0040100012000000000000000000000000000, 0x40000000000000000000200842000020005a10c4200000000000000000000000000000))) ∧
((ClosedState 279 (0xc0040108030000000000000000000000000000, 0x40000000000000000000000000000000003a02c2a02000000000000000000000000000) ∧
ClosedState 279 (0x2000000c0048100002000000000000000000000000000, 0x40000000000000000000000000000020001a08c0a00000000000000000000000000000)) ∧
(ClosedState 279 (0x200000000000c0040100012100000000000000000000000000, 0x40000000000000000000000002000020005a10c4200000000000000000000000000000) ∧
ClosedState 279 (0xc0240100000000000000000000000000000000, 0x40000000000000000000000000000000001a02c2a2a800000000000000000000000000))))) :=
⟨⟨⟨⟨(b 132
(b 173
(b 190
(k 0x48a7cad4454112948912a0a9c99141afa9aa9129aaa9a48bb4b70954f96e0c2f353932569524dc74061888a2b51e52a8c932a080fa61799335d5b9db35)
(b 184
(b 212
(k 0x27c912049d07d5390e5497215eb53051f38cbcad06d75a5e4ca6c14f192653abb)
(k 0x28297aa4bb0b526ebe9495a3ba2e64a761063ba9c872b4b9204c92a4676313b5693a3191e4b9265483790e9d23cad254b95a99337))
(b 188
(k 0x266a714e4e9224397254cbc552b420d375a8ba8f5635395b131175393e729e6a5a6e6095acd08189a9a25f1f44c2da9a9c88e4194eeb24875a0495264a9244790a775a74ea9b)
(b 160
(k 0x694ed34cd4d44253a569321137fd0d2f1ad4d304a192297a9a4ca6d5e23f694d48f8ee9e9be5d93b632134d53ca4a9)
(k 0x7dd353d3d51309b53889a44fb0ea9b4a55f19334b70b7aea5e89a7a0ea9b1373d57a9b1114ea5a72409321233f26d5e19a3d44d394bc1d53289a7297abd3d8883e92aa72b4794bc26d22af2261335)))))
(b 161
(b 178
(k 0x29c1aee29e98a75a3e89a22569927f48c25a9d34922bb0af4792a5bb3423d5afb0979a53d4762e23c79244a9a69129b)
(b 182
(k 0x23d254fc89a4b07534f112d5496e4e95e66bcc4795289a3efb)
(k 0x22ea712a4893a4dc75252b4af054a4b4d8ca6289bed3d4d4ed15a539da899529883fa9c9d4bcc123c12d5297a6cad8ec0c96a2698a9a29d138e99a9295b07)))
(b 166
k0
(b 182
(k 0x2251f3250308bc7d4e5c843cb65e2bc9d4fd3b47d2f4fbfc12a5f1f54e18532408da318aa5187129d3a07b38a6aaf28a4c95e4e92aa766bcc4c92a11e6f2649d96beca9)
(k 0x92a0eb940ceb3cc9b115579368fbc49a9468c95a909ca24cad28c9f8abfc78903475d656a869d9063ad4347c897993623f2d3951525a8aceceb7fa4aa7)))))
(b 147
(b 176
(b 169
(k 0xa6caca94bcb708f9792ea395ab90b74be8eb1090c1d2544aaa11254ae51f13d3dcbe569f)
(b 160
(k 0xa7c4d2748c2265a978be47a3a09ba7bfd3da6c5c4b5564ca3a4495e15f792c52127d530709b579464c83eaec81224af2653e548711f489474992ec32aa54f1f)
(k 0x908586434744c1d0349c9b2b420f2351e3a56a6681a562a49f51c8aa671d8b81b53f2b147325172f956369531d8fbac25a939bd2f2e48714183a3e3da7697a7e8eff)))
(k 0x12f4856e558951ec8958a56f3))
(b 142
(b 176
(b 171
(k 0x4854edf224994aca32ac0daaf3895a5597648d340e2df5392251956958da23d5b2d13e4c92620c5f4b85f37d1e43936b7)
(b 169
(k 0x9326cfa4c95aaf304a32c4ab06d37c9157946558af56cf425d362549b6f982b7)
(k 0x4394f1f41c83a3f2b26d552028f86d5655648c74ad23e6293626caf2ac839588f1fc3d1355a04b8fa06a723c9f2c4ad2ac4a9325b98447d4e4b8fe569620bb254dd3dbeef)))
(b 173
(k 0x26c975746d058a6ca74852f4edbe449fea90a0ac58636be4b70b58994e549be38a42186892a562162c31b440adc40aa5371d)
(b 161
(k 0x83cad5258ade7595656c44aaa8f0914d95a0683a13250b1759363ac2c4ad3fa274f3253f27e58a6d2f8183d9fd212c60f1d)
(k 0xb7039cb57623f13484bb2b4ff7ca22848c13e46b4ecdf3fd177db5ceb))))
(b 112
(b 176
(b 197
(b 169
(k 0x5ab04932a48f26c1128f5c90e498a6c7d792256d554a91373d3dcac23d72498fa07da6a3ca93d89e8fd36df)
(k 0x17c3e95262a5c1adda2e4f62d98258a3c9f071769323c91236a6c47a56609366f95244c8c05f2c5fe893068e3fdbe14da5c1cc54ec9b277130e258bfdda77))
(b 177
(k 0x11efb53479244712b54f1dc53d3f3ee8e76a56e5094a268e47a9a4f84b959f40fe26a64be488922dab8a225f44962a9)
(k 0xe556c05234ad0344c8b9be8f899c051747ceeff1364c92eef15247d236f95a2248f26cad9ebec4b922478ee3c83d9fc7da7c7909a9924cda44845d32fb47dcb25)))
(b 182
(k 0xdf79cf479953411fe0db231369d224a979a0675d54555de13b6d464df4f48930df7252dc7f823ce43b8b124c8fa6ca70b6728909b9eab602798f6e5)
(b 173
(k 0x17189be4ad37d4d3b4cd04dae339555154d5f2127194a43049b51e3eaabe41c582548ee47937154b858a6ca724d3b6f91f21c930dfa39fe832e4a90b18a85ad3ce51dc6d23e5291a6ddb2f)
(k 0x29b15425194941f6ad9487da46f940cf145cf53364a9a9da20ef945c8bbfcf137c44a4afb97b5c4f5199784dd34f52b4df2251341d0992a6aef))))
(b 107
(b 182
(b 165
(k 0x4beaa96a268fa469db7ce504dbbe9a9782f9e49d2d4eb1437593639a256226c952c44b62697a423ca259228b0344d754f52f486771d)
(b 173
(k 0x7d609364e9e4475d69e93a8a9fe729159c8aaa751d394ee4da241e5526182547a79185ca82ab42c47a8aa7a4e521455525b93adf)
(k 0x11f37d2345d3302cf2f96b352583bc51d2b53f40c4be3a0449ae5e9fcb4eb839368f91f224954b4ad28cb782bbc4edbe6ca2e1be44b35151530527c9b9f8276cd6fcb4e597882a263eff)))
(b 192
(k 0x11f224e53c5093d4ad37c4763e4c844cb51d0f4ad265d68b9eb051be4a84a936754163a1bf036195a5d8ad2249b06f81b7d3aef)
(b 176
(b 82
(k 0x16d5345d39403935a5c89a385c63f2d46523485bea90eb549be8f9131d)
(k 0x3e9843ad6e728ee8e8915d561224fa510fe3e81f552df20c7718532438e21bf4920d4d4886f8dd1d3ad2a3d0d66f9068e880aa51d22490b7c4bd23a5a5aed5a88fcfc585be44af32d4cdd665))
(b 188
(k 0x4047137c831dc254f2808c7213ac3fae2948ca225261e62f1307944a962a4df07d28a2602b1048bae723c93aa69e6cd)
(k 0x957cce523176669ca2b5ea799fe7592d76c5cdf041cbcbb2c41bd2a4893a4fb7e5a8b95a84912ef1214e5f2569bea6854d353924451224952b62a6688ad05db01)))))
(b 182
(b 165
(k 0x246b5097c55215a9cb014b42065aad982ef24696a26a18f6608adc756a7fac517)
(b 173
(k 0x72a0aa92649d18cab2dcad9927fa3c54a7a5ba3a0c2952ac79154997293ab5)
(b 169
(k 0x1629d1437fab64da7ab1a8e56983050b54f95a6f936789fe16adf162ff315372ac9b2a65f2d)
(k 0x95a7c9b23cc137d1f09592d5251a3e5596f05096d1c9f57e0e899be8fbc414583cbd1723d3347e0aff))))
(b 176
(b 115
(k 0x7d8fa7c95b5cdf44cb109f91d1c27cdf474fa535615b96154876d3cfb3fcf94756396cbc7aa2a76a3b01)
(k 0x449465592a778f24784f9ad4d23d525c95b2b04fd3daea382de9b2d4862e153154ce020d6a924cb197bfd25))
(b 173
(k 0x832b4ed394932e4f94747ca5266a9a978a9504b1205392562a272cd4bd215363ab5)
(k 0xad4ac57e56909214a52d789ea57d237d9fe2d52d3c515494e52a51d3fe5ed7139465e22f68bab66b23f2b3ccad23e5a44e3a92bbcb1))))))))),
(b 160
(b 197
(b 171
(k 0x47daf392bcf304b60a614853994936b2af50b43d03)
(b 189
(k 0x2a4d72d4bd3e4ef05dae5e70140c809de8296a9b42c206d77c91724c9b82824e06f92be16c5)
(b 99
(k 0x1fd3a9cbe4ef27ce5265051f2bd1558a9869491a72a7b0303cbe505629de5897aaf)
(b 108
(k 0x8a9d70540cad3bc13d35ae60af3)
(b 207
(k 0x22d8a5797b053c5172a23e62a57a1e75c045698b03)
(k 0xf320caf0f645a16c5394455053cd8a8095a22cc94550b8994e759dcbd40c236027590607f9c93a82c2d17454ef072a4eef036291b4148d40de755))))))
(b 202
(b 173
(k 0x11f36aeb1d2c48d59cf9394c31ca8a84dca63e549be2346d1848111adf26ca98ecf41cb1f4ed0342ca7948535296bb95f2778bec7d033bd498e953130711e586468ff47ca92cc85234db21)
(k 0x27a8fbbc47e521833d8b9521833d779ca5d9630336cd93c43651f4848d11f89c5c9b6b96274bfc23e81cf58a7fa425d9625384a67b03485bf0b))
(b 187
(b 190
(k 0x51c7d194dd3d45d1343cf33e4ff4045493a8090abd)
(b 176
(b 70
(k 0xc5364b93fcb33a423e695486faa67a599ca419d7490d98e9ca87a3e6291b29)
(k 0x3b9b4a9454b30690778f9be54cf499369cb81525291548d04f54b4d46832189424093254a5a42da47fa3e9e91f77a1ea3a2e759b6859be79))
(k 0x3bc23ab980a5a819f277a16bb0536d3014b50394a7677a3274c4c40dde85a528a90b3bdf223ec12b43ca6c4a4fe36a3a4697a7737e033d)))
(b 176
(k 0x54c55592cc17a997291a2948d57a2a42da45063e99a2687a2e13d526026d8aa326f9b67923a9985caa5332cceb314e5a4901394c92352d37cc594984152b98aa5a46a5321)
(k 0x24247d2979936629be57b5cbd45cb93c5032427ca668ba3223a89a5ac52ee06ef27a2073d44c40d769e97b518ea6a8784e9fc9b2a427cd73693a30aee2b01)))))
(b 124
(b 168
(b 111
(k 0xabc2cfb404ef0fe62a1687a6e8997a5a9dc4bd0143cbd6bbfc38849204594688a9b)
(b 104
(k 0x7741b4cb91641950635a3e0fe8b20ceec5)
(k 0x80a6cf33fd150778da3e3e8be35c5141a867f94e14ed74d96b0f25e5c813985a84ef472c4fb6997a4e51107f87c6c26e1e26c591dc812849f3951f9ccbd8a7b)))
(b 184
(b 165
(k 0x9b6bc3d2f0d754c750138c6b952a5)
(b 169
(k 0xb59dc7d2a67235d366f09b7194a6ba8e8783ea6db74307b4c4936289f2a49356a3e47d372f)
(k 0x136c547c58bad2550ca91b6569c70134d0f11769a86ff202529a695a3a87bf451dfa80a3e8ba1e629c6f1)))
(b 156
(k 0x26e2e7da5e6ba167889cab60279c642b602969fe1b280bfd03314d33ad0f9ca1652c445483da6d0f3cae22c8bd43cfa32834e369f28c8b43cda5447940d4afd)
(b 188
(k 0xad26e06ef42cd943cd347cff0a96d8a99094252bcc2a6322c897a865a46a36fd)
(b 192
(k 0x9b75c0c6dbc40db2d56bec5a52ba19361f74326c3be5a5c8c28d34d5a0fe46abc4e91a50c0cef2e5befd)
(b 170
(k 0x46c4f6220ea366984bdf66d54ab426dae69aae8da5f0f11a7da1edf)
(k 0x1bf3d26d1f4bcf13fc16b574be72fb43c629de879a6789fe1678cb154344cff7d8538db0f041aaa62358ee59824b5cf129d3b3e8811e4fb54b6de711)))))))
(b 112
(b 184
(b 108
(k 0x1e6309f682a640e4f67d34c189e435de69c9b24e4ad7da1e222f13a5a66d)
(b 84
(b 146
(k 0x58b045ea6c4dbfc35d36fb)
(k 0x9ea0a795a410ec1368ee0573cb047752d1c9b1058f9fe4da5a1a8be2892e46529444e942cfd36cac30a0a09b589de5e45cfd40461a1c3c1ff013ec9b3e69a1f64dba4ff42e5b39))
(k 0xeefb3c4ff3cc7d9c6859fe59a0b4d202859c67e8711dc6b38de73d1c60aa97101368aa7eb04593b91334ce33fcf9419b618d369d)))
(b 196
(b 170
(k 0x25e8bb14b33ec2ce0a9e9f72b42c50df650d2f25c6d46d8a549ff0f046cf47138c9b6295211a7726ca924df6ad0fa11a55274a91f67aa8966df)
(b 176
(k 0x61004db1552926215aef3cc834c67a389d27f9b4650f40df7d9b67a8fa1659aa4749f6779e6b192f50d1f4c61e0fb88bcce96d849bed1b42dbe7d)
(b 168
(k 0x6bca51f36ce93bc235df0f08d5992f3e93a949b70b)
(k 0x1034941deb34bd6542d19748fafb4f5293ccff0df9e9137886fc2dfe9484f4c246b5cdb2a4b379824aad039640c2ad274b2104da42cf46d8da4e966a91c4651823d916498f24d8c60829b6d9f5f711))))
(b 202
(k 0xc681a227f8a1ca5193aca93fd2526d1f80b941de772c9b641936388c229b4109ec7cbd809f687b6d0b3e8620eead34cc53ed0f47dcaf9)
(b 168
k0
(b 176
(k 0xfb060905de389c66f9fb3d4a4b327a949f64be1e8fb94248f2bc8326d8a232966a914a7d84fa5cfb2945f22ceb95962116c52c61e222fb46dbe7d)
(k 0x21ec1a1c04e33cd0b5149892f8da26b2a1607194a7b171630fa2bf5110fb4e9ca949667492942c89a16e935d1736cdf134eb274efa8c9535))))))
(b 156
k0
(b 100
(b 184
(b 146
(k 0x47cfb3acff20c43df281a0225f0104fe866f6bbee3e9b)
(b 188
(k 0x3f5012864ca068f9ae504b148622f32aa30818bf56196879a0a42f9)
(b 104
(k 0x14c29a0c1a659155f236a227703188a411a6828c83ca4343444e93692f50cb27d)
(b 181
(k 0xfafd4946f4ed031d23b9f6555f32f47c282fb2c582419420fb894d95311)
(k 0x1031145ce33a4fb14346de67da5efd42c1f4a97ea067f9c6859d21f5f66d1f6979f28883194c093410e9f46107d24a04819f66ba227e9b68e1c6d70993bc04d30aa36bf6aa97)))))
(b 196
(b 170
(k 0x9743d0b474a32f443d1b4958a859b440cb22a8de3c8c23ea963697adf)
(k 0x4dbed0b01373d62b6c9737c6d2a5e689a66859d2789fe136db1b50f0d737b7df711474628db85946879de74877c3d039e97a4bd1d2f652f9))
(k 0x28288adaaea3af93a4bd37c6d464db)))
(b 184
(b 76
(b 108
(k 0x7b2ec6f11c8328c8725c9f099799064592e6b)
(b 88
(k 0x2025336d311e6773a4fd0fdaa8fa7fa2292835cfd4b9f5253a4bb3087dba4ff9ccb440dd288a867e90f25ca54e4ee2c6f3404e94e63f3d)
(k 0x20c592e48f81ea4aec810974b516b3264608a63b9664387d94d32419267d)))
(b 88
(k 0x3a55d50d2d0614ac023c83ba570528a5c0a73bd0de6979d27fc3c908a68c83a7fa94216fb3fe5b3918a71aba78a86759fedb)
(k 0x1dc4b4a29c86a2293230410ea6905825d8ff1f0599cbfd1d0e30e437609dd4a7d26c810d615a7f0d46b2942d1883ce7a350f50250ceb294d3404ff3f4e343cad3a4fb25c4c9162fa1e4b9860aa9)))
(b 196
(k 0x77d0d25c4c15550d7a18f68d8a274a5e4b850e52f33a5b67d0d274a229e8f3444ff3a4fa444990c5666d)
(k 0x1de88a068d1de1e711196ba6fafa4c8770df94a3ea1992f338c23ed74bd3ba1bece93e9ff05))))))))⟩,
⟨(b 143
(b 170
(b 99
(k 0x21f3d13379a327da1a21a969761e94b551709eafe5a86a2b1106f6f9e206f52b7d5f7d8789be2f25)
(k 0xe54352737d19495030f343d1788a4a45d0f21ef13048ba19fc8a9be79a4acd04fc95be7ca1a88a371341c13188cedbe788ad0fe4f91e4b8f6df45e4a838a53553b3c52d43d1141e1afb))
(b 185
(b 163
(k 0x1b51a8f9f6a309e9b4fe8799a9706f3ee1a4b887a5cfead21a8fa1e5f879c3e220de5bbee4a9b)
(b 166
(k 0x2b4a1264a51c40ff0d56a565290f1328c5692e4548f4358251bec2951e4183f9e4854cca15690ed329a3aa1aab89d1e4a130ce192897086d2cea6f06e572662c95a959c2529fe5e9b)
(k 0x34d574bd0f046b961293a668ca1e1826d52e2a7689d43d36f32b4e109b8a9c288bed0d)))
(b 194
(b 169
(k 0x43d0932c4bcf1aaa87152aa40d2f1b51f9ca0ef91394b65e1fd552950f4b4968b339789970d)
(b 165
(k 0x84a7c893b4c143cf128c4450943c7b958979b582222d3789f297097889f276a1e9b)
(k 0xb98dc7d0f1374b93b2f43446e3e3049b978be13e4d94a36cbc45c7cad34e264ae0ef939493a1e23f0d4d8e28381233943e1a52c1d9a13986c1d1f26d1b465693b50f10f83a4b09245a6f1)))
(b 160
k0
(b 182
(b 165
(k 0x4bcb425d71318f26f43c1966b4f9473b1e2879463c9124e9bebf)
(k 0x10f4f51520e41d2b435a69e84d9fc8b4ec8727e3e2fe1ef137ce10f69f95a789a68f825de33937c2b5e270dc4de97a1e035dbd3edf43c2633f37a5ea1ab67625aad25cdf5fbed03))
(b 168
(k 0x23e7b23f0f1bd0d13a2194645a94a694a358d38697e9712f2e8de4bd0f3cd2e4bc6b1bd4a9b)
(k 0x8fd050943cf340c096dee9aaad4519504bf8abed0712d22e260df969ecc11adf698a1a08b6f9bcf31257d9ad36f5)))))))
(b 170
(b 113
(b 181
(b 197
(b 99
(k 0xa2770dc5718c7b0a99dc630f93e430795296c8b)
(k 0x2952b18c9e9ca8685bb7ce5166767b56c13a7720c862f886a84893fb040831f9654a47a3268a5a5b843cb4e73e53ab50fa388ca3b9123952d4349f21a628b))
(b 157
(k 0x891ec3b982318e610cc12d4773d889459475337c4ceb245c8ca19be988a51dcdf9e99b3b)
(k 0x26d2d09eced572d9ca4b52345d1537d33565071113b9e8fa2767b2d48b26d479696e688a893ebf16c71244a572a1b431f272a1b07)))
(b 153
(k 0xa120c1e62a2a8a1a5f2d454e74e9ec4bd254fa5a88a1aab9ce5ccad5b0799dd4a478899dce7494874ead4494deab80fa3c7727e5e81a6c4b6061cf2d91a6689a1a5c83d54a88a32fb22b1326e5e8b)
(b 104
(b 156
(k 0x4692267a1a4d8fad122483a5e44a2c435ce8ba3288a0e2a27b554c126e5e79)
(k 0xef554948d1f479b448cb0d174ac25f558aa0650e328b8aaa768bc55112ccf4f541c16aa0c8dce4adea8c9a29da2f0d))
(k 0x39c9d4941dd3ab53942225979a6c06f96c5e4a9f9aa79a224c50d838f54545922cd13965e21a8f2849d2dc5922dce0e7999f43cb94c31113ca0e99a1a1bd3a5925a50936b706f4ea2d132b))))
(b 119
(b 197
(b 104
(k 0x38b7e7a7caab1523525344425f6819368d9eae50797aa0eaea370d)
(k 0xa8b953d37d2d4349b1be3d9828d8e54f51595c5c1a291b89824591209b2a91660dc55a28b0d26c891e6569d89eced0d455be6f13158d254b844a5cdf969f28a8a2b952d23536bf))
(b 169
(k 0x9b23d1108ab7e764da46459259592e9f41c4b622f3053e76ad50e4a88ad6a9a4615a4dcfd4f50dbe22e45c94e595a0e6f)
(k 0x23747037c8de224adf8192b50de628ef12355750d2b3ccdf24a50aaea1a6e2f3d41c9f86ca7c8b26d5750dbe3d8da4b9d2839e6cd)))
(b 101
(b 197
(b 99
(k 0x3a51b5554748cf33ec7c9e672a368ba9486a2a96a46df0da459f244cfe6f893b95154353d3e48614a634f4b70f)
(b 91
(k 0x869655510d7da272b4b51b12b729f68aab68d92d3959f0f0a58aa5a758591bd0d1ae76df)
(k 0x21e52cec7146c3e52b4683f94cdf20e76ad1be8da566b18ccf11587a8a4e9a2868294ee714c50d8d9f622e3c9b2968dc4e9b25b9a29598672a1a7996c25adf3c871689b23599e4e9fe767b)))
(b 203
(k 0x3c64b270df96a4b1719e6f9aa16cf11ec8ba1c3c87c4d1b01e23588b7e5a86a2679a36878dacd0de6aaae14faa9bd7322d319288ab7d0f12b92a1e68a1a7b394729e235ab686fb)
(b 185
(k 0x66b7d133eca1a267b33c8680f77937ccf96c467a8987d9be4af141c96c6c1e33d434e58893d295153d4b5a4e8ab7e4a566369b)
(k 0x1bf133ec7b0df7da2683cac4f6be46a265f9aa8699af114a79a264461e5fa6d1b))))
(b 185
(b 83
(b 197
(k 0x95a1e5b06e7da1e2f90d2753d3fab48321c4ce5a72a1a9ea5c3d64a72a8a868df5ad3d46e5a9b)
(k 0xdf2d6acf43cdf64541e66287ab226c9778cb5091955c65b459ec4513096a6cf19e8959bd4358d454c5f72541d1b))
(k 0x37ab622f14ec5b1ad2f12ea1a262950f2b65e79b0406d9e9be4a5697e4192eaba86879e63052b60c10c1b3ba1b6b1fe5e9b))
(k 0xeec122c3d8a525d0f6091f2f37c3e50d979e26f9e71316a21a6255a1a6f9e6cd01b5ab3d7981b52ef397a4a81aae47888cf55703e4b8da459ca6fcbe1e9b)))))
(b 166
k0
(b 158
(b 169
(b 113
(k 0x8ba1c5452b44890a58ca6244b9425e7b879bf2d2dc44a9e6f97e888f69b)
(b 119
(k 0xdf5b9f31140d1941ce545c5ba2a66a2283a332512949622cb)
(k 0x1515bc952d4451511f9686b2f226569e235aae8fa5665a1e09b5b8d725456468c89caa2b2a5a6599b254562e1e44ada28b8d648d2b6ca8a7b0f69b2228c8d6969368aa2e5e9f)))
(b 175
(k 0x26c8b5452d9195a5acbc435964691e3fa22b94ed13044b9d6a979a26096e10f31cbd3612fa7a94ed37d16b1)
(b 168
(k 0x50439cee4dd4d0d4ad630f47ca0c1c51d2b1398fc3e471321a13f394aced4b4ad25e26738296aa3dac49f22c8aa464faa295ab69b4361f2f)
(k 0x47d3723234cd43d1311592c5ca0a1a4bd4747e3223f1751de291c1ceb))))
(b 185
(k 0x96bec8d996f341d0d17265a0e868f38da76ed21e88a3e838da798871fd1b424a326d075c84ec54ed4f519056a2b3b8da724da1e83c353ef1)
(k 0x12d07ba5886b7c50dd635cb67610d9db7d2d5c96a22c37e5a869ed62fb03da7cb52c49b8abcc79a5a0ad9ca5691c350f51ca54f865bcd0737c27e4e7da0e8fc3572f1)))))),
(b 132
(b 91
(b 161
(k 0x1bc9f0ba3b9122a91e3889a3fa845926405947ae5122e9ea288d64ca9455dea8c9d2448feb4a66266fb84a5a91)
(b 101
(k 0x5d2b9f4590fa3f9d2911b42367db7cd6969c499)
(k 0x11ee30a57a9dad7031a244e3f932b90893d94a47c8f46d724c95c1fd4275a1c38ce27494a7a9d61f6d72e5224c9bc919da6b9be859ca285ea06f44ae45717c7f424997d9d32f)))
(b 145
(b 101
(k 0x2dcb4714ed1b0e2759da7aa366b0e28d90b245da4ed453552d7d9ea3f9ec45dea858d624a369b)
(k 0x8f26cfb3ac5152e75a2e519ca244a145dea769368708f519da979370b089799827a86f1ec632852e11efb3b536d7))
(b 64
(b 208
(k 0x3da5c6f09744936478e237de4a50b528c874492e3097c26d6e319ae5c8c2a1)
(k 0x43bcc6f2449b2948f3bcf505c9dd1e799ae718c126cdea115a519360f597ae4ef47c2c2957217cf612ef3439c6779363d61610e611dc7f20d4333))
(b 199
(k 0x1fa6c97047a24c6358feb91361c4a14b8fe2f9ec2d5e6bb8f323e2e2fa161ed1b2d50b26e5e1424da3d1335c832b5de25d2f1fc9b1c64da844923c5f42d0e43)
(k 0xa5030bcd2e47956182f34c93f790717991e758651651f52d349b1ea4393e4d9d20fe7d4f489185dea1)))))
(b 160
(b 197
(b 91
(k 0x28a7d66509d20729f2e48702ce91deba3d9627d14a2e92e598b344c593ecf4528eee50a0a254a949422e26b4a5224bc341767a8692210ee933529244b13ecb425dc24894a8d)
(b 154
(k 0xf6c599e9f234b92c427e9e31a2672a6cb5)
(k 0x11394d741b5373d25ce533d555050d07b4d95a2f90e0feb98599e5a90d5890c8d07b1fd725a8d718d0b4d875ae4cf46c534c296a1a7b0a152a6c21ab9aba5a1be96e05279ec2d3ed9)))
(b 187
(k 0x779aea510b479ec8d08d3f91e5599e5cb8429e7b8ba16d90b98586f2948d6b83fae5de8b07d969de9f87d5c9a64b93b2343891a56a933d394972e5c21aedf26ccf1dd0d045dbf3dbfa1a83c2db29f)
(k 0x8fa2c7090e4f82863ed9504ab90e8b38572163337786cd05594d5195253385c1cd7)))
(b 153
(b 154
(k 0x992dc16f1b16d2548c8b4f972eb47d032c488a4e8ca568f85351a44b5c994fccd2c64a24a9b4ac5b4f4b10b1a5a76959eccf2d65efb06f4da9a9aa8aaba8697a7689a3e12f16d2522ede9f23e36ef)
(b 91
(b 197
(k 0x48d1b3bc9e8fa489d20fe9f245d72d25d2707ed7e7a4696e9393da2a1a56d3b4ad232c6ba13e49604919695afb07d5994a48a2af5)
(k 0x1439dbed03256ef47c09150974899694a93c94f529e9f9ea1fb3b48d1f2c50b7d848cf5ded5047cf5de91a171b))
(b 136
(k 0x4d9f5274b53b2d50302164f38c6d3e5abac4ee5e4da1616e56cec2dc2c96cbd3e5a92efb07146d3e4951b42d1f4bd36ef)
(b 145
(k 0x959ec8725a8ba229292f85a6cb50b65a83bbcd364891a0ee959ecb556c9b4bae51b11196a2a0d73b7d893b56164b4b93ec971f52b33cf5097388f342cfb3e922469ac1fc5b7e9ea9b9792d53e369f)
(k 0x9b42c7d88f25c9b969eab90b53bac425cf60f72f21c8f4d9d65aa362843f5363d9d67d46d3e5885ba847b13d5b8da889aa9b2d51b2a94b45)))))
(b 195
(b 90
(b 69
(k 0x96bbc55de677917111b4b725c3851a5bc950d3941af5d3e96e749de869ca70c1c22d4a5b9ca35d2e58a1b2f)
(b 199
(k 0x83962f31fa8da0e50d2546dde6ba16889fc778ef8392e8d9d68f)
(b 56
(k 0x13d1b5152442d3841f68b849c2e5)
(k 0x11b3a4e5385170ef81a368f2c49747cfb34c458da6885a209228a8b71bc8f395c38107f779ae319160cc631ed1e69879b652f3bd0b21677b44e1439c626c8b37841d1e552dd622b))))
(b 76
(b 99
(k 0x2bb844b9de55a164c8ded533c1fdde719a637c6c3e5aa8a8e93ee8a848fb709eb2f)
(b 135
(k 0xfea34bc831c69725e8f12f75a12779ea45d2546dc29f)
(b 72
(k 0xf9a0a925b9f525554555f2a291652a12e54c42acbf3ecb422dea6c9a222e9f22c7f23c9770a5b4d)
(k 0x1ae430fc5b1cc8d304a306b0e86106b309169f2acfa4c9cb3113e4b88b2e4a5304b510405e493d982a691620a5ce251852a5cb55346f22c1ed165188268a7cfa25cd546cf52646142d1f1f))))
(b 104
(k 0x3e51542416e663f93ea692e604d53d5b20627f2cca1165a234c651445b1ac5f1742b965167d2441c5aa8d116e51815a5de5c5595056924b330a18fd15eb0d)
(b 97
(k 0x4cb8c873f41bcfe43ab4d305f309c66b8de3d9f2429561849923c5d50adc2657271a2c3d8de718fea79a64784dbccd353dae1aef33ed1323e5e6798c32a4e899ae7099e09aa11f4e11c4f64bd169f)
(b 111
(k 0x379429b21461344831eca327c25e5586a5a72a64e10e14d93e308fe8d)
(b 101
(k 0x184867d2dc7f3950d3ec184fa2e8e226b44358fa679cae125e7aa2e8a8839f4cd96a36d9)
(k 0x9b0374d9b283bcc8b0b98694679a5e6797c4d9166f0714d96626946428ca458b75091a7f0d52da4a3789b45e3645822d3248c360e0aa653849b22e5e8f)))))))
(b 209
(b 97
(k 0x3044be8a93a66f307b79c5d0746c1ade67c99e25a7c2f9d27c8a7a4e97ad444b05e6b90997c9fa839e6e3)
(b 104
(k 0x2d4424daae9ca60847d1397a36839f68a5890c911ca5528c8d0ef9e92f20d1b3ac6d41ca33e922d125e7c906749d627e36729ead9)
(k 0x7f09a2ea84378aa709ca4f9a29928c185a2518fe8d091749ca20f3f42cb114f5c9632f75a3e4fd1f4951b4cc913852f779a610ea325e9b41c2f94283ae4e30632aac5e689)))
(b 216
(b 97
(k 0x23efb0f399a06d727c11ad5515f699c8d1b1c279a36e31eaa2a668dc5c7a8a28fd574cdf691ab6468d92d55b28ac179a372f)
(k 0x4951746d2724e92a361be2e85cfc7a9f6d311b70a7c0aa8b4c906429124d8fe4fcbc8d12f998454e22c8c5091257a9b284d34da16422df68da16f51561a50dca164d92251aa5))
(k 0xfb41c4cce183a4ed73ac8da0e709a6e306acf67e899c24fbbc155d6999a63ada24f89fa65c31713237a665290e6b8a1264872248d2a8eb6896a15ca535c871ec15542389126f235172f)))))))⟩⟩,
⟨⟨(b 165
(b 176
(b 197
(b 81
(k 0xd74eca720c631ac35e9648ad43d57a9d9da9ea12a39d611f5fd0d4b4462ac93fc4cb02485094cd22099d5cd63dced5e2771f50d0935deaa381fe865a91f6353ca7ac67b35e2ab9)
(b 92
(k 0x182a5a450940ced12d8faaaf5)
(b 70
(k 0x8fabd111728fa8a96a8e14f1f99a3b0911f48a6696992a3c847582c27dcdd15558fa5af5054ae6565aa3e1eabd2fd116494f15)
(k 0x47d2140cb914948bb45263ef5264d5276c0a968197a3c9eb2d2865ca224751358e3f150fa5c9fe5395e37a865487a95ec12f4c550cff3d87d08f1e57ab93546f2641c57aaf3d4d74f))))
(b 185
(b 184
(k 0x47c1bf2b5c95e7fa96608ff52d638fd343263e578b1d2509485415cd0c14e61579633897e50a4311)
(b 189
(k 0x12cdeb924c3d4dea592e7b21250dea36922a5a5ac90a337b04908a29f4a56a89dae52228d5ea7)
(k 0x2e4af3b5453d52d14957a9aa0a228e95796bac276b9439da4ee5a609aa87a973d1ae5caae5e98333)))
(b 143
(k 0x206912bc50e133d3552d1426aa428195f29173333d425b2ba68df88a66819720b54a906dfa18ef150af24477a694688884bfcb5304afab87755cc528e871f)
(b 131
(k 0x2ae81a2287a2b5510ea929c253035e9723d4912658b431dc308de122f514c2d6ee9d9dc8da18875dc771bd47246af1f)
(b 119
(k 0x6fd5d034fc37eb67f9831f4cc29d7a1eb1f6fa0608e8740cff1deae99cec1215dd0d572d5be2bac6a794611523bfd333b9823052e47c7a95edf4cd4f3054f47)
(k 0x96c7caf0fa37a865782465257af54e99a3f3b))))))
(b 182
(b 134
(k 0x184bd1b5092bc1b52997a9a5793a12a61275359d94a2f62ee10af3888a30894b5d2f3692a126bd07136ae414a53aab062f15)
(b 190
(k 0x96a1417ec53950a13a388ef2d2dca194836afe2ad7384b90e228f2b45c51cc32f46c6297a4391a50d0ca622a7d2849d1546d17a712363e455522369dca53d09d5eb845ec7d1d1434aa8236c54eec9)
(k 0x1653b150da50c242dce2d53845093a578612fca18a9c203bd554370a529ea3ec91ab15284db2bce32f1aa6ba121c5c250c4c0c2bf96a125c9c28d)))
(b 185
(k 0x8ec6d725d98257c244865211b1f28cb92bca5d0d2f84a1e8e9337a94d4852f8ab5ce11da535295062a979828daae9da3250c9347cd71bcc53042be6a3ca7a46a3a31a531de2ab984a1ecd)
(b 143
(k 0x28c3363e97a5a9125f03849137a84b4ef434f4cd4852f40e2b1d14d8aa429d9ca97a3e8ca0609d3baeccd03bae63a8f90e912aca1146af40e1329)
(k 0x8fb265f1d0a78fa6a6691f0bb5cced033252d8e9293243fcb53d2bd352948d97c250f)))))
(b 153
(b 166
(k 0x2271540ceb041abcdb62c5ce147c5b830a3a95ae51b759aeada2650d13525474fd1b53e2a117a59ecb54ed570a198572a746e3f05)
(b 171
(k 0x1063a511539768ececb50e153c2d17076c2e428aa2226b113a52143494bb429a798ba7694a16a1c559a8e8246172d515214a4534f25792230c54d582ae42be2aa3a169ca06245032fc992e652d7)
(b 163
(k 0x1391069c9226295e43a2e24d730b2f50f)
(b 175
(k 0x30ae49123a53a2e85c549d23539384272bb45e525c84e6ef294352d466165e8a3abe85a52b93151b0bba0a6294b5d1782bb494a169c846cf4cd4b4af485728da2ee9)
(k 0x10e7d308a745cc548a528d97b2d1175c94e85a371543c2be1eaba5275972958a1ceca72bcbd8fa8e286d72e4a78b84ad731509129d7290b035743e1615ebd2925db5cbf265178dbb4d5)))))
(b 145
(b 179
(b 166
(k 0x51c24d6a5fd0526d5e5da0c106bf26daf5747ca70d74149b6292d45d0d2951521b052fe2678a772f)
(k 0x4c51542448a3e244611dd5e4c946ed35413fb5cb55776a2253891455c28f9d6ff111499ae0f6af18c9b6294e3b84e5ae9b1dca78fbc503))
(b 143
(k 0x45626af46d291831f15e089c5cde8dc7d5b595474ec245391c55e90a3e8dca5da8ebfd0312f3162695aaea1a6ea3a767f897abc9b55d3b29d433fd038bbd422aaf7fa5e04ec35371f456229d9eaf1)
(b 185
(k 0x97b0422ac197a0675bd4cd29ce1394ed053bc676419b6ff0ff2bd3355c10f4d5ec7dda4ad3344c11597b048f63c973d946ab92653c7dea15751a5ec126c930f53b92276a127b12257a9dd705)
(k 0x23e758275fecd88a5276a1a8ea9c5e9ea8fa7628dfe60a0606ba7a9c9f759cb05))))
(b 129
(b 166
(b 185
(k 0x5bc14770ae4f9269b21a899d66f03dafcfa389823fa864b863e0a7b37c7c136bf6496e4149b4bcd744d2637c0c3893e4bd051445729513858fe5b86f1c4b72949b6babce1)
(k 0x54d4248c144b60aab9270b00c18f9366f6494a86b6c938194f3ad490a52451364c7d154b4af82898c150d564bf454246b25fcb6172f))
(b 163
(k 0xd743c2bc9b03fabd1156c352147daf173a4b38f615f178da22b588e319930b)
(b 175
(k 0x42c0e2e188a0a46a12c918c26e2e1fd1326d051372f235ae25e9326d1f85bb41272f90a164bc6f325da8695ee9)
(k 0x87cb5091850b13e12f3f9227b8ba1231a1eaf0fa5f942458859f4611bd174883dcbc38c2c6b1841ed36668de309af1757bb4d5))))
(b 185
(b 171
(k 0x3b65f674ec7951ceb0eb488fa3ca8a90876d062a6aa8f053844390612a6127c9909d41a4cb9b39220613b8bea724c4b5c28a93e2fa0c275c29c94d4462a909be760879cc5505474f2cd)
(b 166
(k 0x1371d4b5158fa672f2eceb097cee5699834a5487304b729c4b63a3090e9108730abdd6a38245824dd0c60a9e3ba7649cbd2555c60936a78fc14e1)
(b 163
(k 0x8fa6c3ba3e4db34bb041a4cc147d9a4dc34eb)
(k 0x12d2e5151824d94f1f0aba44611e48346e5a1233176848a9c9b848bfa366b264c926c1855ea78abac1c65249a0a25f294153d1bccd7497264864c141369182a7a2f976a775c0ce1))))
(k 0x26d1d3c5113fce53b4eb090cb5927f94e8897278ba44be061369798253c0dea728ee0f2b97fa76115a1a133b55d1b24dd705)))))),
(b 132
(b 167
(b 154
(k 0x6320687a6c831ecad24c8ea5e25e9b3f9e62fa548f0669be1279a3e83a1e88a427a9da9d)
(b 119
(k 0x1212424a885c7d2f1fc811bd2148a6c1fe12858aa29f1d6a83b9fc7142d22a5)
(b 77
(k 0x1e2634bc8f8da24aad11214b72b42463e978f22068fc15aa435034151d7aa9486a3a909da21b0366a229d)
(k 0x47a12ab48407f21429aaa51c666a743d9224096e4a9843360a7aa428ea224ea161566342c9b8796e14b0526e5e21eb4c15453d4a527452c863e7d))))
(b 179
(k 0x1eaa5274fb40cb90fb3e97281aae41a3c43c3c41d2276a0a819eb1f13a7490526dda2e52d0fc9b23deb2f)
(b 155
(b 166
(k 0x40cfb50cf3071a094a9c92a8288690e9d16586a8ea525505a196f1f08586a064a95a030a4c871ec691fc7c5f23e81a266f4e886bed1307786a2645c7d4b2f)
(k 0x14d5062a90c7c2bf158fa5b0723e42c0c8f4fd2f384225c2f341452aa68687e23ea5081ca62a9d3859a12d4e9d29149450e7696c54b93865e5ba0afb))
(b 131
(k 0x12136d1343cf348d1d0d53fa067093a22a388aaa5254e10de38a746179c443b956768fa5b92a02aa8e3af33b5227a91705)
(k 0xe9489da7a8c30544447dea559d65193a4793609b8f9e6f543d07394eb444cd3c4e13a50f233ec3a63e7583d54b2f3a5f6789e683a3a1a50912f79a2a969ea45a44eb354ed82a22b9)))))
(b 142
(b 167
(b 176
(b 98
(k 0x6d90a9a989f47f384552444d099d3e5698a0e5363f1d25e998aa87a3f0d)
(k 0xf936cf52938485946479f425e9b3ea551f05ca5c83204899ea3e1bcf947e3a3cd0f47c2d8fe368f72f3ea9425f099e92f47c611f6661274dbe5b227a45878519f5c291))
(b 180
(k 0x2e5371f52d212750f08f6fac4499621231f40d367a95a4b89b4e9213d5332f)
(b 188
(k 0x49d369ba3c385627c93a3e9334f03ba75623e94a909330f036a6ca59e93a4cc7c26e06558fa6fa628f840c7ee13e47d4e88fc0d332f)
(k 0x26d195293b3d3f4858ca255795565e4863e4c879c250b43d1f13d84a3e87a172f26536f9))))
(b 179
(k 0x4364f2f43c415325893b2d2e50312f5e5fa87a6292a2684a3aeb0fef141d1f1052c67e4da3e4b50d97bd420a5f9f9151949b87afe8393943c9b2b50d97826d0f571ee3ef9)
(b 170
(b 113
(k 0x25a8937c6f8ba7ca5430e5e83a1e79972a50be3d91245896a2555434de9d)
(k 0x799bc50c6f9f9271310f9e93a8eb24b91e687a0e5cc14df0da68a2a44a0a2265a324f3a1a3a0e29d456aa2b61a45513434b96fa1f2f))
(k 0x4bca50a58fa1e4ea0ef910d4f63e87bc4589464e83b9f54af3096cae0e27a89a1b2f4fd070f65282665ec94bc7c9e92286c3df26f8892c48748c95112aea46a6a64498974acdf3ea5a58cbde705))))
(b 167
(b 82
(b 98
(k 0x38a7426e228ca8a7ea6a23f4d4d642e51c2a8a1e7a881b86428599b1d1037a8fe488aa66aa30d)
(b 77
(b 100
(k 0x9ec250d04dc0c7f1d44440e7a7da1afd484444ee818dacd)
(k 0xda23b033ec1863f8fc352288a6c40d1146521799f6868f90fd61a1a8ec0cf5a7881c747d3e49c9f681ad2909eb0d97886b0d253e481c7511144f53363ea5))
(b 119
(k 0x4d9447d0dacd07d1b4cd8486d28e1688cf4fd12f47d3651c341643f4d8f31fd0b5451f4a8710da7f23e97a6d4b1d)
(b 84
(k 0x25ec907f3b95c9b09b338ae3b9e22f98c3fa4c8f09e23a952249d26c4fa18aa2f91eb1)
(b 70
(k 0x49b9521334c323c952c48921a519ea669029d)
(k 0x40a746333413b093ba428ea3e8688f1fcf343d3626c91274cd444f570826cce6324c27a90b950d4754a7f23ca790697a7a8693a4792648c4f3cc8f4dac60645))))))
(b 97
(b 197
(b 154
(k 0x4954d048a64951ec740b63f92a74415ea84a067ca72b7)
(b 168
(k 0x205092ccab255211f44da74992dc48509474ca92a3e868b32ae72d1)
(k 0x7b03d60a3f529bcc918cb727428b4f5a4de9093a47c0c121ab9b5032460a0c70d4754d7aa64529022e9326492a243053b49b3696e1c47b1fc8f49c1fa6da2b9)))
(b 77
(b 189
(k 0x11d2664ed1244f51b4ed2dc9d0f14896e4ea6c818da7093acd07aadd0d1b5324d93b21)
(k 0x1f72b41c9b13232a1a4dd7d4351c81a56242991dc9d26e4e70bcc2260e84a969e8ee206f33e53686892b84d14349d49df74f))
(b 53
(k 0x204f94749d40cb711f8e93a23e9b5bb84335224d8e24496eb90618285bcc5c24890a8693a0cb1f7a8b71048957c6d1fc8f37d0d0651b51e38c7e4299)
(b 209
(k 0x1072e4991054c9727ea321fe22f3132889929e9f281c3c9b07d6696e4e83d93d325c9eb1f)
(k 0x50cf70f4ad3741d4f24e318f6f33ec3d8fe3189e1ecb95851124c638f9924cddc16ee11f4f6648b71b4c95c926319fa16ed12746d3d50d09d335f)))))
(b 197
(b 154
(k 0x2447d2dc8f0f532a4aa6a64c30ee9d06fb7a6cdf)
(k 0x86a4248a649d30ced42539109369da489864e837dcd3683885ce533575212761af93d43d63a90a0a28a7a86886a94912549b9c93a434c35953d5156f5452143e4b03))
(b 181
(k 0x4ca162bc850d1338ea869e96ea3a17050ae3e9329b1223e92a5b8c226c892ddc2b1)
(k 0x26f2141d494ec4ca626c9622c5be8f099828e511d48c1519909da1319d9f53d27612121146cb75335054f60609b93b44395329e9864ea3b21028d12e548e0683b8622f3)))))
(b 182
(k 0x1befb3f49d0d13e96e4ebcc2e90a7296e7093a4549d3c53928cd13850f231fa14a59932f36896e819e270ae425f13275f22124ec7de28aa0a819c2c9)
(b 155
(k 0x1bc8aac63852d14da1c54f9a3a9693bcd394348f1e67ea5a7d9f23ed0386cbc1bdf251ca64492a09937d1c877891f1f)
(k 0x1eb1f3f50d0f2e93849d07ad1d1f829f2709f6669d32312f3a4fe0fb3147c712544bd664c9c2658291237ae47e87abe4ed47e0ac9))))))⟩,
⟨(b 102
(b 187
(b 119
(b 70
(k 0xc6ef41451dfa82b4c475e660a5c3d4e2469a6ad1157a9c682b6c45d1a94a167491f3fcd34553d4a4ad234eb829b6ed)
(b 92
k0
(b 75
(k 0x1de8b1034563a7a863549e4a32f47d1243b9da7795a3db0c799da28a8e8e8f636477529de91)
(k 0xed0e6478fa3b90d1dc7d7a89236cad0b47b25ca54f45e9a67d3c87714ceb3fc759f50d48834e2eed2b47738cd93cd8657))))
(b 161
(b 124
(b 77
(k 0x27e3e86936c1364bd21a9c8e326dea46a965e94b45cfec5)
(k 0x8f468c63bbb41fd3ead37c1fdda0ee57568c6359826fa0440cae39896318d67aa94a5a06758ee305ea71936518fe8b87aa74a49fd8a7b))
(b 121
(k 0xf52743361aad214512444353a82922df23e97a4282886b148f9e840c359a30922ed)
(b 123
(k 0x9138a34eb474cd2742358a5593a9b0ad9eaa24e946489eb0d27a4893a51848c165a7a8179b6a5d7c9d02fa0a0af528e1b1f)
(k 0x849da7aacc7ab24d12449d05712e1a9691a64886a5b2f3d88506146a06ed4b4f50f53d90240d0d3d4de9d56b14d9))))
(b 143
(b 166
(k 0xd342c8f23adf3fcc12f44b47769a1a8290d3e51d5546f4165ec5)
(b 160
(k 0x60b64c537cd328d17414378ae9123ea398a69a0a969056fa2e7f02a9cd3d82a028b87c9fe8b89cad9499abd1be80a0a60a2e7fa5e252bd45da703)
(k 0x12d0c380a5a48a3ee52742b6124e98686bc4305225e95a1ecdb4e856ca443e5a09a7b9ca046ca94bd61be4df)))
(b 131
(k 0x3d4f18f9e6bd1369733c7b2950f12d7993a78a16829c60aa22e7f3e9c6db25ca5275eac5)
(b 155
(k 0xad052be5864baaed31bcf322a84a0a8fa0622d032651f7a91f0ad408de41cbc9b3f4997c9e6c5)
(b 101
(b 121
(k 0x122868c27d2a41f4a230932ed33482b7cc3)
(b 123
(k 0x2b92f2f1253b2447f3346319c4f4a266a2a96a3a7a830c553317)
(k 0x202c36c95a87a2e4892e7aa3e22b013d50b26511475becf085b65864b95a6f87d8bb4c42df2759e6789fa0f67d7a92226c7f1ed86c5)))
(b 173
(k 0xdf8aa3a9e9da72b3c3fc8ec13cd1f14f37d5a669827fa3ebd12276986529ca4e8ce878f56fa3a3b835c7cf337c775e92e63)
(k 0x4e5b25688fbd4d91671fd864dbe58a759be12d7e9e2798fec540c1867d7ea164cb4e2e7b))))))))
(b 124
(b 104
(k 0x1f70d3955d1de72c8433c6b3c89a6890a40c541b8de5c9fe3042580886c0ddf3906f808f68b9e641a167f)
(b 83
(k 0x7dae433454ff11d408818aa42aea5274840becfe1ae94be4eb3a4e59ccbc3fda678a068ba0c4e5f2819fa23e9b7d9d66f)
(b 111
(k 0x1fdf677a2e9f12cd32f4b925e8099e46a1e778fe69a1c2e50e0eef96b84e5f70d26dde41a043060278862a6cf1305de75833de2494ddf66f)
(k 0xdef32041832f4093e5c91a3fa42ef07f21d82419366983e6728112d296b99e1e6d73ecdf0f))))
(b 100
(b 184
(k 0x37ab4c921c137433fc616d84dcbcf636c9b1543532481378f337d2eb1)
(k 0x3ccf72b1bd1d1092a9a29499a86840b04679924b982b13365b030b1298aa3e84db14b1379027f07b568aa3e8c637902a307d409be908db0cd6bab4de6490ebd))
(b 136
(b 161
(k 0x7f529663e91651b149b14662a067db04a9)
(k 0x294ad3fc1367d3953d589fe1cb3912521454a980ba44e50b979fe8aa3e13d3eac50b3961e08d9c8fec180be43da1656a5ea584a608c12c50b3fbec2c4fe25a8e9fd1f6490e518439927d2a62af3))
(b 88
(k 0x1de52c34f3494452f49507b5995a52b9427a7b4e5ca4694a6d95a5ec24779828488d425666497a0c67b36c393a4c925cdf3e99b2d06db047726c51294ff37cfb15)
(b 184
(k 0x404ee7f9be7588136c9a4dc7417d624c8de4b90e22816c154a1636d47575415411f6589ff4d10e588de678634dcf5b67d02d5696252902a9)
(k 0x3bf127d1542952a9e8aaaac74b3494f90b31e94a5697ae505554810f3d75936db25cfa59cb4cd)))))))
(b 184
(b 100
(k 0x45cad668965a8c69f0299c487609363795b011ec9309b79982629fe879be8b860cdd0f4bc9345df6d732443df27d85379a567f9beb1)
(b 76
(k 0x1093e4ff2e4c94150f0ff304e26f8ab4d95266c04389323095611782a1d6654bcc102b36b972254c138835acccf43952204a92655afb)
(k 0xe20b15a89af34a8aa7c9331d043c14f2688711841fe45936515887e7935c854a8794c82892a790e4d11547b205667d1ae689e670932a9)))
(b 76
(b 154
(k 0x35d1743d2f3c41fead3049b729e301324819829784ae3ad7325363199a15a1145c7747e0aef182f3087bfc9b415256b9e224a8294b5d60beccf)
(b 178
(k 0x2e5e67cc7c468c25b9a626d57293bc4093a208f2548c152956fb262829e68eb348b882c04f93cc7ca0afb6b99a102ad4149b47ddeb3)
(b 136
(k 0x2025c9df332cd453f4f343d2910120279d74c98f9fe8ea5272c843e4e2599df390c1809de5c84eb04b32b4d316a60ae49333ebafb)
(k 0x252d73bc55206cd3241f53272a7a6681ccb48d4f4e55981c652d7324e91048d294793353a5cc8539))))
(b 175
(k 0x2dd053356d2544d4953d434e50395ae85799de5695292a3b0921a27afb1f4df3bccd9698a8ea744a9f63fd434ad3d2567fade0a799523049b23c60bccdf8e84c58279a7a42a6f0145dcae1)
(k 0x1213095ab7134792a48d1c44f5297c9de3ea8a1aeb53c4cd3f4ef2c4e93fe5a9d4742ccf290838c04ef6899a23e89b94ff70880b94fb3bd2110a7da5e8f9de8ea1e788854b5fe8bb850d3e49339))))),
(b 176
(b 166
(b 104
(k 0x304ae7923e6a9be48943a691fa4a1a250771acbb1fcf34523e6091f5863a84a568687da2e8a142eba4a16550ee508e2868a1a0a16af)
(b 94
(k 0x308ca3795e468b206655234711646d195570caa720c1759060954631993e4691f304fb3790653a1651096a54c61726b42d554c48b2a8da3f91a69)
(b 84
(k 0x4ae8aa0a5b4344cdf5244adf675a173108da0afa8e8bbde531968649848b29cc1a2a931f)
(b 74
(k 0x305f68fa3447d1685a5425a8d3088da6759504aa92a840aa8f5488f894a90d445077a48c286830c7d334be8a2872b47cdf3050d969554236830caceb1b52a25698ae4c147c5ca3e60cb51b79)
(k 0xf28f184bf25cb711d308f226a345157e389f63c8ee869721851aa1)))))
(b 142
(k 0x23cbb2e4773f830ae5231f3ec9b42cad3145c8f6568d63e94e4192a4daf43d91e53916359063ea165693623e47b14f337cee1433db14ad26df6af)
(b 160
(b 94
(k 0x18313a4a62cd43c62a9284a1e8dcf4a4a86b1a1e9f8b7b034957d618dc7d0b031b155f33)
(k 0x23e8d264a11e4cd1498da868ca5ea3a63031f43093266af50b23e3b8c21c47d1e67a4c92b4c4e947c774cd0b46d091859aaf))
(b 178
(b 94
(k 0x28e99bcd1b4953142cfb1498ba1e89a3a5253d8da66eb0358bc7760a2679899abd8b430c122c9b9794e8d9724b877306871f)
(k 0x286a5ae450eb6989524da170307d5092a66af41a516648fa359365b8349fc55335521dd5618423f81aa9a4514b5111551a6d0609e4a126df62acc13b89ea84c2af))
(b 112
(b 196
(k 0xb49c479142558724d8e27d2640b45574af211f288c26315483166b238a4495a22899d20d75b6f8ee8f8911e662cd1413c9225084b5a50d5c559388fa10648d653125d69334c33d)
(k 0x1b42f1f4871564ccccad08fbee223b9d2b8af221b1bb4ab271047983317d8ee8d9d27912e4c91e4194e61))
(k 0x3340cca7bd89698a1a47c9b749f6bd03347a8650dbeb92ac2b26f8f97955896a1a1a7499a7d855dd331434d6c1))))))
(b 180
(b 134
(b 100
(k 0x505450ada0aa2ed574db464c10db5ea328192257c249789f1bc6b4952f9dab28baae8da16889d32d)
(k 0xfe795091aed01ad0ec12a97246a44a92dca50795458a419da8488b1ec6f18c318de3da0cb9af883438832f49b4ad1f3647723cb93883798457134a112451154592945283ba2f514e531229e55aaf))
(b 169
(b 77
(k 0x55245363babc2873b4ad1744d8a9b9e24ec414f5512955ead)
(k 0x3d52b4f4849ea3065ea8a72abcec910bd9795a4b9224e4af4b4970a1954714e90a3cbd49160c5c04248b554bd82af1fc3e4b8ad038abe9a9db04db7a922a5))
(b 204
(k 0x42a94155035091a9cbb4b72ac4b4e25491a8e94a910f689a3e424ad3f8c22c8e246a169d0c6418d611485184592451f2e4fe2453613680c7ce2af)
(b 189
(k 0x7ac5d3ac10de8d84b53aa746cf5a592e9b11b4da86649390d9a1bd4974b51b425831304ed351d4b539516120a55ca3c9b11a11a572bd4a30922acb05eb2f)
(k 0xaa48a164683fc6c4ed428babeab9bc07eaf3f95646a0d0b89a5ec5)))))
(b 178
(b 131
(k 0x3bae4979828883bb067a8d2ac0eeab235829b11a3f8d654a3f13)
(b 104
(k 0x7f3cae4c140c7aa32aaa7a8d4e40eead3ca7206566b048d315134890a1dd5f353ec59d821f6ad30491a195e142c11fe3e11af52ecaf0795c9fcef25)
(b 185
(b 204
(k 0x11f668ff7b2a46695a60a265d98488957391d6fb13a9c922579f6539dc258f2379563489c95e0d3b9f69b08f5c9828e93a56a068d)
(k 0x3d57d554cd1f625f1f3ad1325efbb891a3ace18883baec9b3eceb44c3d4fa70a369a09bb3b14c147d9b2d1435d91a4da971d122709363ad1a858832b49b3059b35))
(b 77
(k 0x13d56a6ed73acf312f66a6e79a264db0453626a3a969b91a4d9f63cd035e65e8eb14bd9ae799b2538852346ca44af6097b1f)
(b 203
(k 0xa9479067b0fe7da7c95176a71e2608f653a349294e8f84c59a46b151f8d952384fb1f77136d350fb92a0689a6e6c8fe79a3ecd476864b)
(k 0x46a7495136468fe289e4a144c2358211ab926cda3f97a6911f5d9367da2691060c4e8656e3e41a6679a162272523d373ce36cd))))))
(b 166
(b 188
(k 0x14b333842ed4b4c5d64d98b035645cc2ca1936609064a916489314e49b759528591a1c4912748d70845f16c13249b3ce3f13)
(b 192
(k 0x4c48d26cdf40426e0281a761829dd349b8ba628fbed1b0fb4d88bb063e989be0f3510698f97e428726fd95421fd7b3ac9b136fb2369b13)
(b 196
(b 183
(k 0x29afb5654147c45ee2a0b850b2fc285418ba76b8a5e137595c4bf2369a85d4459e9aa1a824da5e2ce9b304df8ba168f82853ac1648a1a747921497c7d3342d7f65)
(k 0x12f7f95a869da068fbec47cbbac9f70b))
(k 0xde4dd958b13))))
(b 182
(b 154
(k 0x2944b59a4d8c14b46f7da648d1241b4de5b992428fa5493a2e4ad469844a8af5293aa68da8ba7a17af345e5a71)
(k 0xc33d1c455025e973d6097a37bec60b350b3029c8c29e881c4c26cfa7591e60bec1f69b3ccf18bcf437b365aaf0aa3e94a9ea16295f6d5))
(b 186
(k 0x52992a6a7b0142ce9060a346f18c9b769722ed2518d1d26c8d70a164ed2d66c0c608275834d1bc3065e4eaaee92fe5a6aa8afb)
(k 0x30522fb22e4da1e85abc4e65e9ea2679846d2cd94bc9b3060685c74ed)))))))⟩⟩⟩,
⟨⟨⟨(b 167
(b 145
(b 81
(k 0x4ccf942c3ec65314947ca168ca233d21666a5e4c9363889b7aa3614a8924ca7a6e670d)
(b 85
(k 0x10b3d61a591b486a164ca2429f2b46e1a2650b8caa4b71478588dbe5254650d809469b)
(k 0x46d4e89244a5234a128c21b4b56e02929469b02c9d61a0799ec35523684597c531acfa3889ca370137cfb42d369f)))
(b 81
(b 136
(k 0x10d4642667f3c94a3a91a308949051744a9c27b39869f28ca0a244a5226532f3ec8ca4aa3a368fa5e83a2e9fc2c4ce329aa52888a88f51b869f299)
(b 199
(b 85
(k 0x1693d4e5059869ca57125859b50513660c645498299)
(k 0x551844f15c4b11246862a71d42a2752a8ae9b01fa6c5f0d46d27a4c08f8ba7e6f87e754d9422ba162eeabbfc1faae9b4990c1acc137c7e498fb38e020719ae9f0d3fd0537d3f41e5e10d85becae8b))
(k 0x849ea753950513d868eab28fe949f64359b4529c9942c3d69a769f23e5054467a45d2f3d4993ec7ac2d1b869e42f71f4fd3b7da0e9aad28da5e24ce350d3b4fd1b06b82a1a719267fcbeae8b)))
(b 65
(b 93
(k 0x8bcf4435bd3f0c50b154df086da66e8b14e9ea5e9fa0ed11361f83c9748b1f46d3944341c8681a329124d9fd052cccc14f858fe1a7290d68899c35054ad16fb)
(k 0x53a247924c7337ca79be4f936839821fa2d3309f2991256a9e458858fc5951d363ec8922d827f))
(b 153
(k 0x4151efb40d394d53328a668f29796e5386b3ed3e99895bec8b42c4309b2c92621ccd1f0d)
(b 169
(b 85
(k 0x10b0def70d4e5113d50941485a4a2629926e1a9ca7a88a1282ccc0b2998693645a4a82d147296e88a12b290d465114a525858ead1)
(k 0x24c790dc4ed5a5b93e4d9466f01cd131713c6f8691692a0a1cc1749919494d1224144aa6891630c34d68f))
(b 177
(k 0x809bc53a029987e668a6859fc99879cccfe9f9468590d03f2c99a5ba5f3342c6e8f)
(k 0x752349f2448913380889234752dc99609467f42c30551869ca5ba167aa5223288b942c96e218ea4dc3666213654bda28f)))))))
(b 160
(b 145
(k 0x232e908799a4e8f850ced6322e5e4b5274ce0e6686f8dc14f90a78aa1a43ab621a8aced1622a6f4150d4d9331ad1556c8b839821428b1dc8aa529f26489129539fe3701)
(b 91
(k 0x9e9fe43c143fc8749e5f013a4df08dd5e0a08f1f45602b5a5f07)
(b 82
(k 0x10d5059a7ac5c8aa5e98a129ea1a52a0f011078c9f2e91414393245d3f37d6f40c43ccc3b90f5749e5e07f95c5d278d94d55d494b60f05)
(k 0x1ac751b8ae8f24c838b66e85627a1c4060e7f1018382bc1d2f29c75479264049b4147f24cee6f8185bb053fca137cd74050e43))))
(b 153
(b 166
(k 0x4541f69a92987014b5033fcfb0abcbe3e92ab6a3a2b05)
(k 0x1b3154cd5d545314d519434ff4144567649616b597ea1a0e969ae91822e5a5bc95d2284933649f20f0b2d696a2c9b8881aeaf3b4ad0726d0b14285936d909942daa83a2e0afb))
(b 111
(b 169
(k 0xb67f10e8591e379ae80a2e88954235d24c926478de3a912d124a829f274a0e6ea2237616790989be76bfa0e95a168b)
(k 0x4cd0e9aa3282a1a46d331339ca76a38fe85a068772c0441e6671a1a21b4530c838ff338b899cbd3722c15d1e45c3445c1e16f509b4dd0d85a0680847b8c4dc2d014ce4e434d14045323e0ef9))
(b 104
(b 81
(b 166
(k 0x97c340a3655064a8a94e9ac049912f86932a3c1486ac6a3a7253a0e6c9cb0b)
(k 0x13388a4aa8a368cb950545449e1a74bfc2172572beca2a5e93a028b9c68da52a898672bcc85a8e389f6839074bd0551c7f46ca71b6661c4d54351546c6d415076c932f9))
(b 145
(k 0x1b602b31c44d982748890e29b3d50d24e02519bc22c6b809668587cc2c994d9ea7f)
(b 65
(k 0xb30d3fd0720ee951cf33ed11051cc67d2650d93a2e539ca9e8a2d05f705045c9d1e839f63c9a30b)
(k 0x9b35c050d42cff1121b916538f2519264f879ccc7922cd123cff0706b22d1e5189e49a164f8d750d0b374fefb))))
(b 90
(b 202
(k 0x93c3426d0e3f94e458eee516572ba4fb085cb56945af60ae591fc871b6665b841e523fa9c9349c916891b0e5b8a828aa7a94c04434ee9ec2db2f9)
(b 209
(k 0x20268a5b0942d3520e8092f41d1179a7b15043cc5e614ef312979a2287248874bd073a4be7286094621a1d4285c14455116c92622add244a743a0e5193329c7f28ceef9)
(k 0x3a4874550311597a2241d151bcd91119ea2a68a1e0af30bf23c6f3560afb)))
(k 0x828fe7a916991bc3d4fea33a48d03f28c5382a166ba7c931b2379f643a6c0c30546d07799ea45a1674885d3df68f))))))),
(b 167
(b 180
(b 141
(k 0x4ecf481a8c9312251ae4488b2a891a9b27e9089b4bd074dc799cc2c30aa5488914fd3733)
(b 173
(k 0x9b27e97a869bc0cb9252ad9025b912569525cce4485521fc8d24d5a0b25bda5362433f4e45a6629ccbd034651efb)
(b 197
(b 169
(k 0x4dc5ea93045f23493040d753a499315a5453fab4495223ca069ca6c2469a469aa3c86dd76421224e9025b1e489236d22b5331e6728f)
(k 0x103484a93bc9d5151741c2fa0ea591e3fccc06e8fad9b29993739))
(k 0x256fb42d3b48d034ccad840a445b2748b0814896e2ca3db23f85f4ce0e51a062073714556a0e6f26c1e536469224094a5f354489aa9ca065b8db204b72da3df73f))))
(b 188
(b 99
(k 0xd945d2f085cfdf28bb4c4c5c24659f9c92290c040593cb8606909468b888b864e48a66f3)
(k 0x79ca4709e63f901989b27f879a02e134cff1bd6ca91261c2a540a322c9225192127e93a2e83b8545464ff4aae43cdff3311e989a70b))
(b 168
(k 0xa3b4c928acbccd39085bc84a74be53033bd333fc5f64a564d19096e7f89fbfca794c1c90869a8e8e9e94e999df1109caded94792941e5e09fa6e73294cda70b)
(k 0x4dc95012040e180ce5fe4d95293a6626d3f404a93bcfb4cc719e84da3d3151d674dcef1fd071f6909370114581b4e4b113a47f9a68b9e698a06136f34bd0729d0b8c9deed))))
(b 173
(b 188
(b 154
(k 0x13a9b2b5434e4510794d95a951034da963fa4ea52a41d74393aa290846be54f44ceb2ab31506060f38d3e67289)
(b 184
(k 0x4db649d2a41e622a897e40a622ca240a9baa8679bdbac5ecf26089ca6db2222a8a55414e48144be4226f6e7)
(k 0x51dd679a1a7c851e86f9a8c0c13b5d7cb2ac4850d2a4d97252be4e73cea275c9c449ce689de6c86cd1cad06cad502a5216897cce416e8927495245f2549fe869df21)))
(b 146
(k 0x39c56dce7799a9096952c93335f70d26d2551d193cceb25e3348945cf2112eb4e91668a4315)
(b 111
(k 0x54a4a70b4422e16888fe7093a1133990be5190e9274fb3464ea5a0690889294799c8792945a5f69d73c342a4a52042897e8933521344ce095160ff4b4d4d14844a92644d1ccd3c8a3d2d113353b15)
(b 104
(b 184
(k 0x8316c7f20489106409124d99a6711240a2c224de9d1824492a9c9b2798d9304712a49520c4aa268e79)
(k 0x15592a8e9c9c3110f2488fe8189b244950656c8ee4da0419e82458f2899cbe449ed239ea281845a04ef244e71fcd11e6730d))
(k 0x4ec452193922f903cc85294aa82488772fd3b153844a9ce86a4a0aa59204b7063338c2458f295245f339)))))
(b 161
(b 165
(k 0xdb2753d96a4311)
(b 168
(k 0x4e61a374f53307b2b51d4e96d0b05f4e9369cae237a4419c9d5292a4394ee728c14b332b62285a1a444445f7394d5514752d485127f)
(k 0x899690d0d514e9474ed4644d88bab64a9c8232a59fa569d365390792959a7f39c9f9ce9cab62f81ed1a9d4e49126e5e890e74e8fea59229084eb34e7226566c83f9b35f9ca3e1afb)))
(b 179
(b 157
(k 0x494e94340f3318aa4a95a72505394c47986bed1d2625289329441a262a24e3aff0a943486689feed)
(b 141
(k 0x1371540c40d3a6c88699c74910175362b93a3b926798a92347155528d94da8e268c249833a0c8b24c9105d3392245a6d1339)
(k 0xaa9d6893853f3a459d36ed474a53fc769c274a0675a568ea2e8f093768226cef90e140bb51e519d628296a7270a243850268a32ed4c4e93fc1c13747365f213981a56f93f8448a52267270be51efb)))
(b 158
(k 0x294e743486bfd2b485193ad1704ecc62a7ca1a91a52ab85494a86cbc8f6c93703272272f952a6254854c0d0d569b648429e9654a6b330a940d1ddb07)
(b 168
k0
(b 146
(b 165
(k 0x1e6071d4a51741d210a3aa5273363a9e8952a53d346427d83ecc69b29c7f28cb72346110e4496e30a765b11)
(b 169
(k 0x5041861a0c29d4bc8d22d3f28c9b96c45394a413b317384ecc51197a531548519)
(k 0x4bc98a3a91a8e113311fca94365eed0474f22632f51e22eb56c8755d234a4d181a1a4c5294453f40d5b49d0744ca3c55fee7)))
(k 0x4aa731d464e73ec39e5a7f9c212b39494a545428f2d4552a5ba25f66987904ed1d120b93c8fe898ea551979c450d))))))))⟩,
⟨(b 99
(b 189
(b 107
(k 0x17e429113c8507b1ce427895e3e8f14295c278be3da749303ac35224e96e549424295159d0d3e9266722eb3a4a7f2664ccfe2fa06788e54364279)
(b 71
(k 0x13aa12a47928c434fa40a06b51a621ab2262e52a9ea5481e56a9f17de2af)
(k 0x1028f19c790af2f8ce75284214b95796a571cc1456a5b9e21b55e21aef1d51d3ca7c1cc672256e3c8299d55e9302ca3c4368a793c55e8e9465493a7b)))
(b 168
(b 173
(k 0x4f68623e4c8f27a91bcc4cd629c89cca65ea3849a0d6ed3)
(k 0x256a389f93c450d047ccd1b435de7f94f3f40c133a3c456e7ea06d314b94a7e9189ea872188a6a7ea66f306eca49d51d39818b74ce1b2f))
(b 180
(b 161
(k 0x4ae7e97d155127c03aa3eb2593c55e5094e7e8750fd1911473164fd3c9033d)
(b 112
(k 0x8a911e4af8fd999d4df18c27a69a02979d49318e6678cd411f179ea5f1b3ec27a758b8fe1bf333667e4f9594a43f3f65e7b)
(k 0x4cc7d45cfb0b71edbe6ca5e7d94e50c0c2dd02489fa5394207e751643eed2fd204f2b905bca4fb9f823cea7b15e2e3194e1123cac45723c8116994a66479ee5edd)))
(b 182
(k 0x9fc0d33405394652713f9c933809e2939e6e53ec1276ecccfb404f131eba2b6ef45d4322e7db4e8a1defb54d6556d334064325)
(b 175
(k 0x94bb4b29db1d555251197ea524f5191e63a0fb3cbf64b453d472c84d9)
(k 0xfb9ed15251333c55772c65234d4ed46c464ea90a4a5ba361f6bf285234d47946dfa099c66cafd8eae44bd1d45d2b46d357ebbc8e9d2dd))))))
(b 169
(b 180
(b 93
(k 0xca578868915518a227e9026d984591a47105b549426096b330a1448fe498f64896b2107b5495a908b52b5ae1ecad77919355697e9e411130d14deaea421bd4207b3acf5213c9ea9d)
(k 0x3ca74c52bc9309f5a9623792657a241fdba5a93ea913e49a843bd110ef92a226f35cfd4e817a147f5095e0f2fd274a13c526ad))
(k 0x8bd1415e7b47c64c13c481a3f21050a43657a807b56d0d3b032e4af7e9e26e82bddf552846d2042255a6ea42951125093a4788990ade2325))
(b 141
(b 103
(k 0x1a4631d46f21a509fa40a223ad14f524cad9726e9f2799266284aade3e6704a906b7309524783da0cb918d124992211f378c66150c8495bc46ea0662a3e9d)
(b 111
(k 0x6eae48108144972a13c47b2147c84ae3a25ccc7b889e27ea069521a81a7441cf69d933869fa819e293)
(k 0x434374ff2227b3f50323c6f4a982b118cb924d1f1cc4cc96449e2af1fc1bc8f6b9ba2d8962b8c6444ff3e5253c5263f9be8fa841ba734cd1e11f1d465514ccf53f5061331e4ea97a3cfd5ca3ea9)))
(b 113
(b 199
(k 0x17c3f8be54a0cdf224539ba7ca22809ce5fa74f32e4731e69317292a22106ff29c7b7c82060ef96ea5418622779f25c82da54c11727c9ecf23d55e0817ca2e1fcfd59495ba8f)
(b 209
(k 0x45cad1ccb917c8bb740837294e92cfc1bb21419ff2f2fc1cdf)
(k 0x484dd29cc12b4435f24862214ef38196f254896e95e5f0a74195a731ba4aa3a5691e7eae447922409125bcad4ad274dc81b7c7ea22f32f8df29ca324c9f3cce607986aa4a327d733d)))
(b 190
(b 85
(k 0x11750a0c8f0f64486f5091e49ab51f2d4b910d2e4f2379aa419425fa8ea90dd17cca54a1a399be152ad37e8e142dd1c47d2a45f8f972a7)
(k 0x14741adcb90b949893274de2f9de2751ead47c20cca2f9fe6f88337e021f291255e60be37a446ea563e49a9c444a72a5e686a5e2a4a7808c123c5ba8c285227990aa724e3e63))
(b 85
(b 204
(k 0x10d47d824fa9cb724c8f224ad0798690244922a9033ab4b631886258f26c9268f81be2eb7205820dd04c871f364a953a8414e549148150847e370d3ca4a5f90d445ba9d)
(k 0x2bcf940ca92e4dd2d4a720e8cd1c21ac1539265c96a6e823b39bdc3525a2c7c4960e8e853cd51d4e5f26e860a9cad1ec53b749d24cf92e61b33))
(k 0x49a0c8f47cc5304dd2e44192a478b949ab4af083488f66f88e5692a244953fcbe49972a7))))))),
(b 97
(b 173
(k 0x1c64d966419be47a6ed72e4771ad1f14a36a7a4e8ee53a0a379362cd1a58922c1)
(b 185
(k 0x8d9ebf50d4a413acd7ec55514e50f3844163e71922b2aa25b9628abd4071249427b628e33c55a589364147726c8535c4ca9a6d6082b46b4cb8d9efb)
(b 161
(k 0x1bf0343c8699aa3a6e8ca1e6fcac15d364195a3b9bf13074c4d4d42446c15831f)
(k 0x1057da1f4740d530c1a3bf4db3c46fa52829e21367eb6493415f687b5c1f2c5425033d5058fa1e1946b50c9b1dd4743cad2e51f06ba0a8e2b9fa3bb04b135df6e3))))
(b 107
(b 153
(k 0x46bf5013a4ef3d4b70c23c96246a0a529224e852bf4b13bce94150b389a6830f24e922468b71ace29b)
(b 181
(k 0x1dd1739602719e247ddec1162789c68ba0ad307958a2e8299a6d9c6cf)
(k 0x8ba26ef3a50b059678e23b9de35a2620689bbd052c432962132e3234ee82c058247cf569a9447d1a7787902b9dd827aa348f1ae028596edb)))
(b 87
(b 173
(k 0x11a2fb04b128646a66ad9d6db1aead4dc366263b8fd2c48d4159e66a9424d369da16df)
(b 161
(k 0x8289a84b3466a94b33853d2442d27a709365994a6d0613d8de368e21b471528c62ca1e74a740da611244d628b26c9828d)
(b 185
(k 0x10f2953962c2d0540c12652d0439235ae4396e6dbd4cd13d9694a3362a7a9623c49e8e248cb44dc55befd)
(k 0x1034ecb17eb7cd33c4e31af0f0cf34e8e19ec53c61e819d6ab9fa126f13a43a59a499868a962fd21dbf0b))))
(b 77
(b 99
(k 0x13adf47cb143ce30f68995a959b636a1eef15a07756b3c6da19bf01091868f26183f8f4b715ce26d843ce2573d51a0e2d7284cd2453a0fed733cdb17)
(b 111
(b 169
(k 0x389ad3f3b4acbd24d01081b7ce99da2e78a02b910178a768bb5ccf2760d746c5e8687a06a5ab6958993c59ee3)
(k 0x1beef4fcd751cf138d2b4dc142c57a861c4ccd7e93d3860b1743c33cd64f5827888a9dc873bdc701))
(b 123
(k 0x206b938c47c6b52a0695bbc3d54a46a0a9e8db17071468d682962235b7010ef58a2e9ea0b0f)
(k 0x23ee337c9d1be226fd4144edfa77a2e71a56fb3e4f6819c430ca5629d6878e543cb145d9e4e83f93a7b1ac8b6f9b6a1))))
(b 207
(b 47
(b 111
(k 0x6b86b718eefb07b7d8d63f8eeef14f3591a459be2c82654ae31fd05334ef0143c455ea7e82b8d6e31fc3fa1c9f059139edf717)
(k 0x21c2b90e69a94ef2c48d36c7d8f6779b680acd0f04cc050f6088ba0258a0ac13f4b9364d333d133c50f529dcdf1fa8281c62762985173d8d68083bb8cb921cb145c79414d7529b6a1))
(b 57
(k 0x57cfd56becdb11356a0ad7056cadf6e343c7183bb8c8727c1dd1a4293e4e9164d92d5a879bf010da12c9b4f9c64e96e09b80b8cb91c51a096ad36cdf1ad0f1709b6d9beb1)
(b 104
(k 0x3690e651641fafb3bd8266a02289dc7f2341ac59719de6f9ae0d6e32347f809a6ad0ef38d01568a6bbc873f4b11ed0535d82710d7458e221a631dc6b428f63c843c0485414d745dcaa1)
(k 0x1f6e33bcfd21c16371b04d77d9de7b404235b2778ee58942db07eb0d4282b7c828993f42bb5c1de76e37d9e211a4122c7f1ec772e5de07192df6991dc9489643a349b27e02ad))))
(b 217
(b 47
(b 75
(k 0xc10e33c90e42ab442d26df080b057285a2e698c14051f21dc6669bea5)
(k 0x11a8f37c6517c8718c2b4ae69a2c770ae3b8e63198a368cae30e345df681a3e6da1e1c7178088f1cca56b83ba35052c5de0da3b95c9d1cc531943edd2569850ec1))
(k 0xfb38cd30e34053238d1a4d93e39046ae55a439fa4fa1e6dc5c2ccdb36827cd6fb4048742d5a27dbe87c141ad2b7d9c66d9be87ba44891a4e9c631916438e2b10851e53610b38df680a2e79568ca93))
(k 0x1173ad0342d374acfb314d307726d0124cb934e2e9b97aad1c66ba2e589d24dc3c6b9725881ca7d367888f19526df)))))))⟩⟩,
⟨⟨(b 169
(b 97
(b 116
(k 0x5721c55184891042265e7ba22848a29c87ecb50d309c67a9f4e1)
(k 0x1ee751fc41294733f4ef05b3a8e63d8ca2ea4425f473e98477a0a7990e26cf37e8ad97d4f4dcf3979c426ca5244e2328c21ee7f15ccf3bce33e93c1d536448e68b))
(b 104
(b 81
(k 0x45c9fa2e7ea1e5b0a08fd8c9df2580d0c4056add053cae8f7e9def709dbf56a719de8bb9c01e45a1b04c9e1fd0cff9f87fa3e2e448f949505434913959e09d7bc94f53a4f9445051ee82c356b2f)
(b 91
(k 0x279f4590fc8f2442ca0a89)
(k 0x3f4d90e7112f4d9e48d2440b65f3c80fce25b224654788f2748939827aac2f15c892d4733d9640b7432247d3dd36488e719e5a8aa2dcbcf6202dd13d374acf34381c6b27999e5b1cd1e63)))
(b 167
(k 0x11e869164e9f4232772253a9e943829ca232ab4161a9130c178be7791e958f60ee513450522c8193c7b18e9e9b)
(b 90
(k 0x257050ce5e6e9ce8687eb754743c26e1f2f969f40c7471662a504871664a8687e98d0f51d1110ea3cbe5a9d234c31434bc9b87a726e9ceb7)
(b 83
(k 0x4e51e2f91135543879e65b1fa77a2e9cb744eb9c9b0be47a56508fe9c91a4587e96c8f17d170bcb51fd05489c2619372f)
(k 0x1c47d2da6c611cc751fc8b23423c770ce5e9130c21c9b494b66a9424883b9369d33c8f3fe5e5f))))))
(b 159
(b 181
(k 0x53c465b0345d093cd2504b49606ef3b4e513a3a8c653a2e25e9d1fd0330d1792854e4a97c65094a5ca7696f0112d48d5b4cc8d047b38ee52a674388a4a2d4e94b450cfa72a5a772365f05)
(b 146
(k 0x40cb35f6ca4e8f12d539baf322c4f47d234f245c044960693a22899168bb9c99a4a8284b5fb25415153c9ea458a51128717c8d105455129b22db32f)
(k 0x3bc25ef345d037e9de749014bcf382a2a89080a5e9daa8fa8b92f39c25e9daac064a1093b91701729ea06f2ab64ef4044f50e0aa51ceed)))
(b 154
(b 173
(k 0x867797a6c394591f536f72742ae0a2ca9a25f43729226193aa512f1f49d7c94382a128896e890e2458ba4e91217d6e39a5ced)
(k 0x123445053b48938c07d559132f7c853ccc372948930d2f12f4e9124b97c394ee9aa9e1a29d4d47d3947e1d47d30ce52ca6cb77bc3c4e9da84a0a89881a7a61a6c912264aef))
(b 124
(b 99
(k 0x3e4435ee889b2ef3fc7ea328aa22f30f22c8c66c8aa458a1be515448896d83cb950d7b9db011ee729f225a7ccbd113f43c8e2f75a9da799de71822e32f714525454fd444733a8f94bcf738d130f)
(b 104
(k 0x21cc71648d10f418e2379ce79a441fa5718d06458178ae8ac04ff445173bcee790553b90e488f2398de4587eb9ced6d892b9ce33dcef2c9e689)
(k 0x1c4870f404f3364ed36c104c23b9b66ca344cdee6d9da2f8ea91)))
(b 99
(k 0x3ecbca1a06444e948c3a6666d8be86cbdf292a0a719ff0f3d517097be4fa869c663a2e4b887cbd4725d3a7ac04ed0c62e93a4b9aaf3)
(k 0x1dcf2f945d0341411602458f2689eb0d3cc3c8734bc5f45c3bb9d12479561fa891e5114bcb2798062e73b8b2fd18ce29d06dbe61e6ea22829c68b9da7f9ea7980b2734ed0c8b25dce7d)))))),
(b 107
(b 84
(b 113
(k 0x3b43e55e689da7a96e4a8fc97a0275a0a719c27e9eb430a5c55be8ec5c879fa6fa1642dda25ef94cd293adb72d02bd1c6f3852a97)
(b 176
(k 0xa2db6894928dda4bacc709d63ca02719d288c5428edf36d66f52dc99a524cce14b4db296e2878185b62f8e46f18ca54192eaf)
(k 0x96c2c809d2529b6a192e96a2f210ae1588ab6c15f33a0bb6028ba5a4bcbc76a16949d24ba5a8bc4c1bd5e74a3a7ea1e4b94ae3)))
(b 96
(k 0x496067c91ab11eab74e4a51c66f99a87b0c829c69c92f2d0e361858a44c3235f28199a2c5c31d)
(b 114
(k 0xe34150f37c9745d2d10ac32c46dadc2453210576cbd1625a5f1dd1725d5e8d)
(k 0x81adc711e49105197cb1384ed30a34ab10580a1e25a4e985b638830a35056fabc7c9867093a469160dca30fcdf2c55ea5081a74de2948b4b4ed61a0a7aa8497))))
(b 155
(b 112
(b 104
(k 0x3592c831dd0106b3e95a389325195c3350d78a6a929fa7ca0a519326f0838083ec550d7898cb1)
(b 111
(k 0x772649d28c6b2143f2dc971fc25a593c8ab9e48b35a4c545327e99a8b87e4e51580a2625ef93350d0cd4ea826dc55e26f)
(k 0x6f0935490625a2e879b46b15c7710c1266d1ac77465e27ea0a972c44a4fd96a6a92885a4c834a4772cc992c5f20c67d24c6d58c3f28c992c62adb)))
(b 97
(k 0x4565e7ec4c671f256a9648a1a0da5493a6f24c638abc48a926b1)
(b 92
(k 0xc34e499061d1d5a52a6a85a3e8e9b69492206f5694ac324672f90916d8da43d86669292648b0a3949e26f3355b2d1294950556a3a0a59248e51ab51f295f2e1)
(k 0x36ca5132097c55e27f9fa6f2665aad18cb1))))
(b 179
(b 112
(b 95
(k 0xdf17ca91b46b0ed788a3b34ed6fa0283098becfd6fa563187dcb5394d5156d941769f4358a64291a2b8fead)
(k 0xa3a942b4df8b9f2949b676878b350d3b4f91e241a354a46ced37c1b577419bf2d4560a9f0fa529463b84b53eed1f246a94a92dd06b1))
(b 92
(k 0x789a29cc444b52268986889f456a6436dea61a528e9622a32f244f576a3652861a4c632444b2c4a59ca0af912b369be82a3a04923a4c873fd5a146ed29562e1)
(k 0xdf358995694a870ed3e9869f222b1)))
(b 173
(k 0x1acad0ed898c6829b68e94a8b1057c88f9b4f57fa223b5e223e6d3b4913d5168d2c44bd1b8aa66949fa7c9d6669622c4ed14176c14ad335fe063529b645927152b48d78abcb5)
(b 113
(k 0xfd3e51154c41abd1728e46a5a889f249818d22f93d52e7084bddb05444cd45cfd57bfc454f24e922669c2b5)
(b 185
(k 0x1c32b36cb1a5a7abfce93f4eb25e2bd6d4342be2b2d47ce166a26f107ac14961d8d62b48d78a1c8d9fe0daad789d2759fa0da96a1a529c2cd414b72a47d3f4eb44d5e93)
(k 0x3e56b1acfd3a47ead4ff12d9494a469f28f902455d270bc47d9167e9da25dfe3a5e293)))))))⟩,
⟨(b 180
(b 66
(k 0xfcfb45c6794e499de0e2b935a3c7b04e9e5f6699dead0716c99a7e9c66b9de830ab418a63183b95c6f458488ac99214530fcd65881e9ac43134832acf6c5)
(b 78
(k 0x85972a728412e8f318d6cf35c35df677ab45889cc2c6b29ce369a1e77a0c2bafb18a1e3ca2a1fb153bed207742c04fb35e724887747d2b455eac1)
(b 82
(k 0x515fa4e9149cb94f54143f9f671962699f41ddea628fa8d)
(b 94
(k 0x14251414e527441234418d60e93a7a91a4e43d275554148d3d4ee5503f9ca127e9ea65)
(k 0xef130832799451154fd0d3b4a727190e7d07b3f8d618b133186f1fc770fb178ee62a2cca18d132c47f1acfaa10850c8ca134551948f1ddea992748d)))))
(b 135
(b 169
(k 0x9d42cc7010593c91e9325c8b0f1569264788cd1c5923c933f4d60de7723cc525cc6e3)
(b 173
(k 0x47cd6634dc9329c8f20c20d82b12b4e30831be862aa36459c67fa160c75729c6f358711bc3315c9f38de277)
(k 0x7772a0cc109f78962929ca89a2e0faeb2360a22a7d30c8d7eb64e3031be61645823cdaf9395c68ba06c5)))
(b 81
(b 123
(k 0xaaa45ca6b30c8d0252650a468861e91e439162a8823e89ea1c6d07620a349ca2284ac6e53c95c38cca3e8da2a8e2ab0a89c2fb4264a404fd2c4e98a9fe7a87ec546d385093d5f29d)
(k 0x10b31a74532c5062748f538d6d30e21fa912646d164ff135ca3e91ab90631596235846cf22ca0a4c95d161ca6b2ac6d1949909a4685315c554e98671284488da4687a2a964f6c5))
(b 171
(k 0xd34d4ed2c48d274c33ec3ecfa46c145892e8b9f6e5)
(b 189
(b 123
(k 0x7dd348f574653e41c62aae9567c8b21f6413e5053467a7a9f410a718a9f2c320a8d0c6438f23d9ea2c8369adf29d)
(k 0x10e8b3cc3ccae7792e8f364533ac15d423586d164571947d28418ce22c9acf6c5))
(b 72
(k 0x4141b5f28487ab04fb82a334d494116c15091e418b2c30c143916478fe4994e465093f5114141165721d82fba19d21f6fd4e505446aae5)
(k 0x872b41f2fb609ac7f05918c6a539de589a28306d3c5a6759e6358e25083ccae7120c6b34d8222c6b0fd45df6829ea7ca367b09d4191635c2d8a3ccd722e80b048307b759da799eac534e8653))))))),
(b 114
(b 97
(k 0x6887eb64f343a072313229a6d414d14948d0a6e5439da8696f013341a28757a068297ee320a88a4297868c7e1a849ca7d8ed4150d3d532222d15b99a7ebdc235ee06b4ca2c872944343d5ed7)
(b 167
(k 0xae9b57857a6cfe358f2639223d868c7d3e51c5c3d63e459365199c28cf2043318ae3fa1a9b57916771034d93207747a64755798e15e7f5183cb449131d3efb)
(b 112
(k 0xf543c7f0a547a5ee33b42949b8bb5c4d9053a47535c6138c415466d8787dc34f54451520add529da87)
(k 0x13eed444874bc9b264a50fd4f93245b9c51cfb4f879c04a33f463ba411b1782bb50e61b74bf))))
(b 112
(b 89
(b 169
(k 0x14b254651524a970bf4baae92a87051254150f1990f2d92b6ec5c1bb25528b65f88e59d7f5ad1755cdd8788185c855ad2326c5fc3d050189fcd925d1d2f012225fa468ba0a4494ad7)
(b 124
(k 0x729f26bc3ce34ac97826c55394ccf543e0291a2e6ba94ed)
(k 0x71cbd17444bf0a3b8d23278da973b448de2819fe7181b52f0138d057c9ea0de7d4950d2744467a4e9f29ca1a830e236a5c51df23590a91a0a8b9e6dd07cb6497809c60daf9414f527cbe2aa5)))
(b 169
(k 0x87a3c395368698621a571dc489fd0526cc65bbdd2325c1ef254d85151940c5786a0af7478e65f88e0d6a52dc8b15d2ed7)
(b 124
(k 0x99b651ea51125091e1e2573b43e51276b65367a9bcb70ae518fee30ae52b5c21e754d96e8f8ae99a6ef7)
(k 0xa69bc4bb8cbf445053a52345c3f22e36b5c05e8b45c578094611676c0428cc62b93245bdcf53b886bdc9912c86b8c9d4b9ae0d9479064598c1dd36e348d1725c4eb5e2aa5))))
(b 110
(k 0xf726c2963e8a9f66a936a321cd903f61af73e5aa66a72529da8a9b243a440da45937155fa12769ee3f5aa9d)
(b 116
(k 0x28e46874ed172749b086a7cfaf735c215ee1cee93dd3a4d942cd1473553e4e9ba4d830913111ec6b93e438f6f938d4203fc5e229b11f3790d7da8ea304463efb19d1d30a8e9f3e5eec3)
(k 0x3dc488ea46a2e4c8c66e93ecd22e4f9c6116f720ce7639f66c88e80a26f8eb1c917b8f64fc7d154b97e07d5fa7ce32340ae9728e3ef735d3aa5)))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0xc0040100002000000000000000000000000000, 0x40000000000000000000000000000020001a00c0200000000000000000000000000000) :=
(b 177
(b 131
worker1.2.2.2.1
(b 119
(b 92
worker2.2.2.2.1
worker0.1.2.2.1)
(b 135
worker3.2.2.1.2
worker1.1.1.2.2)))
(b 132
(b 161
worker3.1.2.2.2
(b 173
worker2.2.1.1.2
(b 169
worker2.2.2.2.2
worker3.1.2.1.1)))
(b 142
worker0.1.1.1.1
(b 122
(b 166
worker1.2.1.2.2
worker3.1.1.1.2)
(b 112
(b 197
(b 104
worker3.2.2.2.1
worker2.1.1.2.2)
(b 187
worker1.2.2.1.2
(b 182
worker0.2.1.1.2
worker3.2.1.2.2)))
(b 107
worker2.2.1.2.1
worker3.1.2.2.1))))))

private theorem closed1 : ClosedState 279 (0xc0040102000000000000000000000000000000, 0x40000000000000000000000000000000001a00c0202000000000000000000000000000) :=
(b 154
(b 167
worker1.1.2.2.2
worker3.1.1.1.1)
(b 134
(b 112
worker2.2.1.1.1
worker1.1.1.1.1)
(b 124
(b 167
worker3.2.1.2.1
worker2.1.2.1.2)
(b 119
(b 112
worker0.1.2.1.1
(b 94
worker1.2.2.1.1
worker2.1.1.1.1))
(b 129
worker2.2.1.2.2
(b 159
worker1.1.2.1.1
(b 169
worker0.1.1.1.2
worker0.2.2.2.2.2)))))))

private theorem closed2 : ClosedState 279 (0xc0040300000000000000000000000000000000, 0x40000000000000000000000000000000001a00c2202000000000000000000000000000) :=
(b 112
(b 167
(b 180
worker0.1.2.2.2
(b 176
worker2.2.2.1.2
worker2.1.2.2.1))
(b 176
(b 181
worker0.2.2.2.2.1
worker3.1.1.2.2)
(b 155
worker1.2.1.1.1
(b 161
worker1.1.2.1.2
(b 179
worker0.2.2.1.1
worker3.1.1.2.1)))))
(b 115
(b 157
worker0.2.2.2.1
worker3.1.2.1.2)
(b 103
worker0.1.1.2.1
(b 100
(b 113
worker2.2.2.1.1
worker0.2.1.1.1)
(b 124
worker1.2.1.1.2
worker2.1.1.1.2)))))

private theorem closed3 : ClosedState 279 (0xc0040100020000000000000000000000000000, 0x40000000000000000000000000000000001a02c2202000000000000000000000000000) :=
(b 112
(b 119
worker1.2.1.2.1
(b 141
worker1.2.2.2.2
(b 123
worker3.2.2.1.1
(b 135
worker0.2.1.2.2
worker0.1.1.2.2))))
(b 147
(b 124
worker3.2.1.1.2
(b 100
worker0.2.1.2.1
worker2.1.1.2.1))
(b 142
worker2.1.2.2.2
(b 157
worker0.2.2.1.2
(b 167
worker1.1.1.2.1
worker1.1.1.1.2)))))

private theorem closed4 : ClosedState 279 (0xc0240100000000000000000000000000000000, 0x40000000000000000000000000000000001a02c2222000000000000000000000000000) :=
(b 119
(b 112
worker3.2.1.1.1
worker2.1.2.1.1)
(b 107
worker0.1.2.1.2
(b 111
worker1.1.2.2.1
worker3.2.2.2.2)))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3
  · exact close_prescribed hq (not_goal ha) closed4

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1.result
