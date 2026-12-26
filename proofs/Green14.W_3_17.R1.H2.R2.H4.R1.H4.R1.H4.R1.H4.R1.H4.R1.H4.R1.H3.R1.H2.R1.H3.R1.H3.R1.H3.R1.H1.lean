import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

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

private def cellTable : Nat := 0x42a130480bf5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b556aa54aa14ea652a9146a15027d3c9c4da6932984aa4d248f472351087432110682409f4f87b3d1e0ee753a1c8e270379b8da6c359a4d06733194c86331184c05f2f174b85b2d164b0572b154a853291449e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1d0e06c34190c05c2c15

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
private theorem worker0 : ((((ClosedState 279 (0x60440100080000000000000000000000000000, 0x40000000000000000000000001000020821a00c2100000000000000000000000000000) ∧
ClosedState 279 (0x240040100080000000000000000000000000000, 0x40000000000000000000000000000020a29a08c2800000000000000000000000000000)) ∧
(ClosedState 279 (0x840440100002000000000000000000000000000, 0x4000000000000000000000000000002082ba08c2080000000000000000000000000000) ∧
ClosedState 279 (0x200040040900080000000000000000000000000000, 0x40000000000000000000000000020022a21a02e2000000000000000000000000000000))) ∧
((ClosedState 279 (0x2040040100002000000000000000000000000000, 0x40000000000000000000000000000000823a88ea080000000000000000000000000000) ∧
ClosedState 279 (0x20040c40100002000000000000000000000000000, 0x40000000000000000000000001000020821a00c2080000000000000000000000000000)) ∧
(ClosedState 279 (0x2040040108002000000000000000000000000000, 0x40000000000000000000000000080200863a88c2088000000000000000000000000000) ∧
ClosedState 279 (0x2840040900002000000000000000000000000000, 0x40000000000000000000000000000000821a00c20a0000000000000000000000000000)))) ∧
(((ClosedState 279 (0x2040040900022000000000000000000000000000, 0x40000000000000000000000000000000821a00c2080000000000000000000000000000) ∧
ClosedState 279 (0x400060040100080000000000000000000000000000, 0x40000000000000000000000000000020825a00c6210000000000000000000000000000)) ∧
(ClosedState 279 (0x60440100002000000000000000000000000000, 0x4000000000000000000000000000002882ba08c2080000000000000000000000000000) ∧
ClosedState 279 (0x200040040100080000000000000000000000000000, 0x40000000000000000000000000020022aa1a0ae2000000000000000000000000000000))) ∧
((ClosedState 279 (0x400060040100280000000000000000000000000000, 0x40000000000000000000000000000020825a00c6010000000000000000000000000000) ∧
ClosedState 279 (0x80060040100090000000000000000000000000000, 0x40000000000000000000000000004024825b00c2000000000000000000000000000000)) ∧
(ClosedState 279 (0x8040440900002000000000000000000000000000, 0x40000000000000000000000000000020829a00c2080000000000000000000000000000) ∧
ClosedState 279 (0x80040440900002000000000000000000000000000, 0x400000000000000000000000000000a0829a00c2080000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 166
(b 120
(b 188
(k 0x2acaf07b308e25794647a6cc91dca90a336a0e99830aac6d8da12b58b59052528c6f295361368529499254e31c6829fa88aacf67f)
(k 0x156a38f67f5ad2b3f44c5634adfa92ab683a3ea5a6c41d5f94aee9da3608fa6ed67f57d1b9a8256527ba3826e0e7f1b5472be2333))
(b 155
(b 96
(k 0x2953b4945ae0a81a76a394792a5a90a6a8a98b1b4449742440d5692bd492a36629c68fa22908975dd353d5534ee0f33)
(b 98
(k 0x2e4c124a91a2a48982305259694a7197c30646b1a429ba5683a6689cf4ab05ca14ab25469ab86d3d5032044a9c6a926592893dca3842d264711)
(b 108
(k 0x146771b41d5dc0b088a24c35f51caf095649110ed429669eb25134ed12479ee6995e51099995222072346d154851144d564cdee7f)
(b 100
(k 0x424d2a38fe92cac9aaa6b5a22a3c4d5f15e31a8e8890a71ccc20a91848f6a094a928992248d1352503aa51ec713498323)
(k 0x710e34c95665891a64f5304ab30d13182319ecfe8f34caf2fc214a5a9852cad493dd03494652e5862570746d257aa22424994945f1c56b194b92bc3fa9481932529ee46a3)))))
(b 113
(b 96
(k 0x133266929fa2e95283936a9933113d49aa6688a2a549eb09294fb)
(k 0x60b0c3293a0514cb0491448ee55a3cd32fc194fe5281fa653fa05862e84cb25eaa31122c9c62f8449c4694683fb0469528424a67f2c477255329b10d3b556849f63b992a9))
(b 99
(b 197
(k 0x7ea8c9b11b3d95238d07999ea62a4cb123c41d0999a2648d0f4ad3b3d51b44ed24ce228a891a6d1544d3b2adfa7f03dc4d36919520db531ed134b962d30a91b59299a269d8856095689)
(b 218
(k 0x13398c45073ed1547d3b06d92a127e9a65f8d322407194fd5182943a7f4448f2253612a692248f25cab3d95323)
(k 0x889f6772ac9b4544d8da3d8ba1ecf526cfe1b47b26d0934a544a5b290a2a849f6a51093eed27e91212f234cc8988b1c9d864a8d2d2aca9919eee3)))
(b 78
(b 98
(k 0x94cad8354d1b3f413707ab8f688a3634ccc84a0640d827d9c68da4b2318f8391e8d8d313)
(k 0x2268952ac4156af1fd86a99765894a3d9eaa32369da4a7e8af38e669307ea464695a66899263f47b1bca52acfe0b35b52d534ccd29b))
(k 0x6d3048d44cb12127e962af0695192e7b1947eaa63da4a848f32ae667aa4c25d113092646da68aa128995e15eab3dcfea9))))))
(b 136
(b 165
(b 184
(b 155
(k 0x147054d51125d47017d2b6b31a8f4d1ca4bb149c8974168e9da6a25d0524d0329692e3)
(b 197
(k 0xad099a99b4771fca31c44d052d254643b0c389324aa9a62a0e719ec86a124c966a9)
(k 0x1294453d2741c66654a2226709255675109bc25214a62e9d9da28cb31094cabae33162343186518d28496254d3b4a50e103446a68492a70b066d58d2f27)))
(b 168
(k 0xa9c3d291294ca5a61c5d4721288a0f330b3af909a39624298a8b89b50d2e99a0f27)
(b 182
(k 0x1514d52738426c7b4a888a123ddadc6c989aa4c7d2c47b8398662ccc88a1e65a8a509ca94a6628cfb256a21b4712629a9f5e6264a531e4226d3107b638ce5290aa325cfb07dc9b8e1343)
(k 0xd29b2a4a3093a1c7f61aa64d53b56d314466625b35444c7851549624d95aaddac4c5533ba1c3c2cd520e3294b51f485271a41fed688a6e865dc429362e8f6a19fcb11a66707))))
(b 109
(k 0x10d026e67277292310a2391a12eaf8694125d23205c71b73c0c7d4b5210e348d052950f73a0e96932ed)
(b 95
(b 163
(k 0x153314452d133839fa5ca125890e87cd5030e3848da3ea9a4451744e5a9909526626e7)
(b 167
(k 0x47d2313159acaa6a729ec3d110c743932af92e88a062c4971a49371c9c45cb17198f21091ace3ea8a2282aaa94aca9aa9b0911f549c68b9fa73966163432a52326d332d)
(k 0x4451f46d054f5294e5514853512d4d95288a4258c1c88bf52711b7281633f4e6228547c8d73a42a8c0cb3)))
(b 179
(b 74
(k 0xa9c0d0ae731ca3102519f449accb903dbb4fd42851d0ce1639f623ef33ece54cd037196699)
(k 0xfb509267d49c46cf3429c681a46e73f4112a924df6b30994b612132858195e4ea1a5c98e599272cc44d623da64937da0a2cc9925dfa5b))
(k 0x9b91bec23536768f7072b5333cc9346d1325c12a8710e4679a8efd11a4c9da3da06738fb499033ed5a1332350d031ecad3b41327ba998659a4c2650a849da388c6598265cb23385f69b349531f)))))
(b 131
(b 155
(b 165
(k 0x529468690b1b094cd666b6a9a869eb07)
(k 0x89c251f4b4814f4a54151543d252468788da161294a4a96bb4455da5c94a9ea0e19323454ab27b2d86bd44257226b3344d238f9ea0973392aa91ec9328d9211b57d750d2355703))
(b 190
(k 0x10d489ca51926fd06944c4d1ed2e1b52b5198e2067b499112ad36f314a06d49a63331f51b4b9421b4fd18cb9385360474b9b4a51347d1747b438a11f45d26c6d1c546f7)
(b 197
(k 0x9799c1d1726ca547d0317252a1288a06f343c3da0e389170794d8fa55c1e66f713384a5a9daa213330bdcaf3ebf4a948d13)
(k 0x4b5110c751a4af30da5694691a4a7a94aed0a15191b26290c5d0f4450ef7))))
(b 171
(b 155
(b 184
(b 96
(k 0x9771aaca13749ea1a55b144555d40a1a6e87b39461376928528e4287e6498a3091218d5695)
(b 86
(k 0x59d3f0c59ea9a4a91171a1b2f1131ec554b9c65ea665f9874704d284a3265926094f8885122497504bb1bd5723)
(k 0x5752f1147cc10c1aea2a8f9ca852544452eab21a13334ae48d8892a20b0d5042a6a2e31cd5626ea91bc951347b47c592659289)))
(b 180
(k 0x45549304ab182849fd11)
(k 0x87cbd294f4e3575094351549d11135349c6c1a22b5aa64d56b446ba5dd29444545099aa932f54d270751cae82652b0f424ab4498230cc147d073fa232308964826512c9304af24e2af5)))
(b 120
(b 188
(k 0x11b1b4fd3042433d8d9f67ea127f3251f)
(k 0x27f1549d477ea5e9b2a50747d53071d4d263f92a5495f1b0712bd1f23d367ea363b8d239497a3683bdc3091a50c444eaacc94995204ac25ee9ec5c69444b9a231b3251f3f4ff33))
(b 99
(k 0x2447b8f7a29821dac18a883b051147d1544d2349eba8da14c92ad51133798b655a9208951c8d9218d29384f546ca13ed277ba548fa128a87296c911a4c999941445278d8ab91a26e3)
(k 0x2135b52d3f324fd0c18ac8c8ac4d1f0c14b9564a9095790e3dd1f324ab4996333097275ee579fa89a4630d1b2555344ce31ec6d13650aa271a1264871d451f284c9499633348cc727))))
(b 111
(b 163
(b 186
(k 0x135839c26d2224ca5a9aa6d634eca921e36a12889c6245533330c3f8d238a4f13)
(b 196
(k 0xfd41cbd44ca485d4249b2c46d4aa7a71883c5d1396a443f50e12ee789a1e4d97ac110796a1e89aac0bb492f4993b4a94283ec1d139e907638849a517395c711)
(k 0x9544c265fa89cb53d294c74ed0f0e7899fa8b97a87b0483a2663a5b111821fb2d30686ad9865584ccb5ea719523062715)))
(b 167
(k 0x8793b043f4d256c9991cb42870f96a6e549ea89c549b9325e9c289822533234d51138536499531f)
(k 0x237152652d48c48952378d24b8429bb2d4cccc71a5a2232d99a8e1325f225118fc2460a1a848bd2662296bf40e7869572d5266621c994a61260886b9c5b5249944c2950e3eb062af5)))
(b 101
(b 181
(k 0xbd9993661a3691966ed3ed133d444cf352a524997a988a68691a719bac93f418d0a5e94a8296606d4cd245b1bd217a8a4bd5072f51b4144daccdd76891a65132f40fe4591acdf6c1)
(k 0x2650f445214341b3339883dccc9b839c6f7036b660e38e2293a1e8298689bcc4c93689986369265ea4efb))
(k 0x8bc6d2b374559c2f33ec1a67655bf4c910a88a12afa6a599092ade67284cc45fb33125739323b556f5))))))),
(b 125
(b 154
(b 167
(b 176
(k 0xff03aaa4ff93a969d96e132b7a2856adca3274a72a6427d0a98faba7fa8a8f14f3a9fea4a7693a460ee97124409f48f2249d29c8388816d33215bd44f9)
(b 166
(k 0x9aa6444a5cb330ca920cb78fbd5274ec64a0a4d63e4896f23)
(b 136
(k 0x9fd9687174ac12f5329cf6958ee569522a497a19ff1f0999fa7a90a8a28a8164a3e146752dc4cc4497436a323)
(k 0x16e9ebd4af08f4e95a4b906a58fe95a8661952918a950c2a4b920deaff49d5e25c9935ccd50cb33fd6f1f))))
(b 179
(k 0x334545333fa767aa36939fe4ec0c7d2cc20532b729c11b2e5ef393cd327f9525388db5d032cd0276b4c266ef7f9ae919ea8d902af292236f53fca923d035ca5646d534cc8f40cb76b9db0b)
(k 0xff1728ba368695e4096653c0c47d66909ae8693b3364e8bc14ed48c2dd0253922275da5c9ea7c9ff0b)))
(b 91
(b 167
(k 0x4bb24484c38f847c452785b5cff15a0da77205465b83ec1d8622e899ddfed308f265025a81ec8cc320e0e66a9e26e669331942dea7f8b516a7a9267730cd72dc4ca5a489065bb364af9)
(b 142
(b 179
(k 0x5460649891546170149d21036a05468999a3da662451f40d1eef2dc266b79f9466491ef3)
(k 0x11f42d5d41d254d447cf98dc05333851708dabd051468f96e55c644ca33257cb9c4e52773a021ceab41491266368ba1690c0c24b397c88ca6b1f809a686a068b9c2f3))
(b 132
(k 0x4cb6c55888d049d15d8c9230b3cd1e41bbca32dc1cf2542cf5498fe282e742d1e24a739dc8f42d46f9)
(k 0x9aa6606ef2323bbfcf508ccd532a09228695ef324207d90c2d037787139c7d7982ae665196a92c65f2a7097244af4e4ff779ce16b03485f26988714c7330c8f12e5aa45e6b9))))
(b 98
(b 142
(k 0x222813e4931b4910ab739de799f2af274fb0f78da2e1b51748c7dc4c244da81c6e22d3083bed2226890a665b04daec6c49d3226cb48f888550f47b24d570b088d74f34ca4a15f2d559f2b7)
(k 0x859cef940c8f49cef3cc4893a132a9bbd2739c4c9e6c912b73aa63bbe55e6dae43d95e938c92167981b6871f55d2b7fa5a919dd2729da68196e47893a04f334c53dea9da46a09ddf2fb))
(b 84
(b 136
(k 0x90bb4ef45cf311b4c9de4ea06828a344dce207412de16d73fc45dfe0ab819ff1b49d268390e40cff39cf33b552e106ba32b7495174c94e22f432052741d13324a751926fb)
(b 142
(k 0x1229946cab49c7d9ee55a422332d2671141c9149d2112d33a4efb49c2c1329d2ad1e56a2e51855c6d170f7858d2889222e93a64cccfb49c0c1570b499114ccab07199bcd32b7)
(k 0x1265b864c0de6e129d2742c4ca666688cad429e86a92ae8e30b47b34f33853aef3ecc3)))
(k 0x152f91da798485db3b244f77ca9cb70ab031c6556ab9ee931fdf2cd085aacf3444fb4990ed7206938da4cd928596e3fcb928c773cca769824d6e51bcd1b42dae7dc5cef)))))
(b 135
(b 167
(b 166
(k 0x69046bfd0b414c79e9129708d7fa3285a46929e47501f92e952964a2d9923aa0a6303acee4e8ca9c1cb092c63eb30e53b9628094e85a4696a742167b31d4e4c84c9c4c3589feb7)
(b 136
(b 154
(k 0x2c68641cec2a61711058a6e6a4e8fa25c8d254b354c7cc927e64a428491a4e8cb23)
(k 0x2c49531d074d42c60e8996e4b9f4113254a98e588ae8ca9930c7b42d3a82c84b322e03fa1c952a828ea468f259a160a38fcd51125cb758bfca7031a9d8e5ba468883bc7c89a47113acb73e9c309))
(k 0x294b12dc9d61c7cdb0b75892741d2530cf52dcff31e3ef342c3b936579fe9194520d490f53e9631f4244ea131148e16e5)))
(b 107
(b 166
(k 0x1ea5596f4149d654ed23404bf36c495ea2ae0a589cab304ea767b41a0e4298e0f6f531d6e72824ea24bc350542425e0a415264ec85570b)
(b 136
(k 0x1150b19aa1205bac66b153ec2ce109d3ea0a5050d414b370a421119aa2a7d42616ef23685aa29383da8cfa5983eaad052ce12eb)
(k 0x1115993b1541c3a93a4848927515267111f5ea58c2d0930c46e421d72131c859a85fc44e12ad1f3ac162b53d9570b4ea12ef36cb7)))
(b 113
(k 0x3a93a69c34c92dd11424810f523d9241cef69a3e499b6e1042d0d8a9d5de445a67ca026d87b3e56eb1)
(b 101
(b 112
(k 0x99a827cc04b710d20c0ef1b394eb3525dde69a025b9f30b324e104cc55de5b9db0521607183c5407190c5686939ca89a1b0b26dde5ba020a38ad0d5344d274ccb70368e2a3a1a663d96e5f9f5e711)
(k 0x88bbc478ee4cbcd053ac216ef2fa54f9099418ea3d98675afce5))
(k 0x5292e7d0619f55ebf3950b2042f8fa21d5e5b89e469b6b10f369a129395e3bd7e729fe85a143bc85424b72c52149dc3053e495)))))
(b 167
(b 166
(b 189
(k 0x469a49112a1267d4899a5b96253cf4b30951e56e5993c184971f89e968fa3d96e5398c0fca718d2a6b8ee9199a5983b92c9118ca72ccf61373d2cd6275)
(k 0x4150b13b44cea0839c6576b5ba5ab148c41e468c83bc14ff0a89fe3f9aa6c8f0ff7aa46972c63e85891c64ff4ec54e470b5bb9455e9a8585256eb8ab30595a4e96949244b74b64709))
(b 136
(b 175
(k 0x11714e589d68b87b26cb70f6978fd0c45c9757d2f8f8af49623131111ee86898972356f0b0f77294f23)
(b 154
(k 0x2c53d8baa297a574349c499625b8b14b94f1f16e4bc2c4fd519ca324ba4323)
(k 0x934b447e428ba4a7b4fd5129cf312747d2b368fa8ba4689a5c28c792ccea7b83c9023ea8e225392e0f31342c9929cb34fd174b4f35b9d6b1)))
(k 0x2c4c316e79c25171ec9742c14d3dc9d092bcb185b5c8c9230555992a4dadc8f2c4a725e3e48caf1627fade16e5)))
(b 155
(b 166
(b 112
(k 0x1eed30f7538965984059b1b465254850b44d467525c466a65393630a268592eb7)
(k 0x44c6441a4a85c24f3112558ea46a66a9c84f712e48a9e8292342e127ba76b905f8c9e67fa0a7b90b1fc9ca8c9e8c244a44b39289328c832dd0b4b612cd))
(k 0x2dcff12e8f8a3589415b92653bcd0b133768504f696a22ff3cd1f4650570840a0a7f9db1b2dd193cc579e7134242de130b58b4ccd))
(b 179
(b 136
(b 112
(k 0x45616813fc9722a769e685a150509b29902b3166a7)
(k 0x8daccf6931669b2dcad21c3fd268911b7b9fe9704dc247b779e64b91b25c91424c326deed7057bfc8948843a449b84aa2b90eb84a0a769e6a7))
(k 0xc30ed4ed664c9c2959e6d70ab2c59a90972425151228aaa258a128925daf0b186b73fc3b90a619de1267d4549922a972ac9b6b861c54993ad053fcb726c9758abcdb))
(b 173
(b 175
(k 0x8fc8cd746d132c50b1ca759ef17202ab9ff2b14f21256918a8be51b2c56677a8657847b34b13bce535e1749)
(k 0x10b59b94ef3fc0937cacdca48a9e4b91292a2e90816cc6d324af9485ae166f92dcd312d623e463494d3244ff45d215452a34c8da5659ad672be5273bc395128f9d66d9a65bc554f19))
(b 113
(k 0x3e4e545c1caf945d264d91e77844c2dae049c94c2f9224ef34c8f5390b3e48958c649587bb5d2b2de169fa5e588934acd7808b18b9d709)
(k 0x575af0b384e53b47c87abe4db115a09f2638c8e513577a8a7ca42089589f3358ac64f70c6a09d67b96f0985a9cff))))))))⟩,
⟨(b 125
(b 111
(b 92
(b 166
(k 0x7fcdd07465031fe4bad60df2d5dc4c83a228ca4333)
(b 171
(k 0x86d44ff3943953386a84f10e5409761b9428998209986e5e43284df2d)
(k 0x4cd0f4542ed3397a232d284898436a2e31bc9910196a22a4a6aa38fa7599bcc124bb858fa70942ff23283a62869c622272cb616f1)))
(b 98
(k 0x46e068aa2272a0e4d3c5330e6239be3aadc14996c2cea7c9e246d2d435154448981bd42ee168a95d27d117ca660def934d3340e3713)
(b 96
(k 0x34a244d08cc6df286a229b93381a1ec32640df377894af5)
(b 104
(k 0x2243d0898187a7f1047139477103448e31c48327c7f40df23b8379fde272b0c0eef13e4693a83bb9606f5)
(k 0x14a47348f3224a140c50a04feb7037976551145a44a461f26f42c837a9e21126f914833e4f1113229f26f20689a367c9fd861038d9fea7b8c8ca1646d2d48d0b81a3ebb3c49a9f)))))
(b 87
(b 161
(b 178
(k 0x999d50d2567ba0e8893286d2426f531d67283c644ce229694128d0b4b67303)
(k 0xea71cb50d48441527a88b6baaba3d56796886b94f590d25152849d83ac1dee42e063e5c73922a9690b45511415ee1337cc443e5465bbd5074563207f5dc8cad24dc673))
(b 171
(b 193
(k 0x858a0d25513f8c65b9ca7b28c6f0b730475cc90d1d6a2bb)
(k 0x43cd322c931d4e3224c32dc38c8e87cccf521a8cc5429b670da828a9133905dc6d2786a2a3c9829ca667b9334e54111c134f93f96ebb7194351))
(k 0x38c4b6167badd051fc890a8aee1a8c95146d394cd0b405417b912d30c17a94a86899a3685a82d32ddef150937b859c55054498222cb744d150a36191719528a29828cc15114c51348576f9)))
(b 119
(b 81
(b 171
(k 0x2370538cc11054ace45392a4491e0b98237aab511164f94627d2a4ba1b2d)
(b 123
(k 0x217254592e88be47b)
(k 0x25a959ea80a0ea8bc53525a7ca162a2954860a3e5e637c955510b78a5a79c342172d78845ae253c95f288b8c8584cd7a8b3d4b7134619ea38a8df269812d3e51c850d254a77892f19)))
(b 105
(k 0x12e519ec404e29ba2c7321442c714590ab727c248859248f13ef94ae4a8d8f9899c67f)
(k 0x179e208e43224bd819f25b9ac1f2894591e0ff21a164706ba89f217a24f14fb8cd32a20af2d3fc4b4769517e061bc7d214951fda6c1)))
(b 103
(b 171
(k 0x1fc89214471264490a96a9a2fa666f29c3d45f498b651532f1133498239ff1b2f44cd2661a267aa47514b4d70d)
(b 161
(k 0x9311f1959d929ee6b1040f690a16868764aa525a9c90742d5d486624863209c2f8b23f8f66f42d3912e4a99)
(k 0x5f3040dea58c9824f0d64c83fc2c5f304f6309ca0fe92adc8f0f63f91617a1a935298c858aec654a428d659a8aaa8ca2f892c2cd3869be89)))
(b 79
(b 161
(k 0x10b29e3271a4c25a9517a82598de25c8b24c7b1bca78c83bcb5411f4b3a482dadc7c8b67f29c932ce7299)
(b 91
(k 0xf957422d15415f2909e61f3397fa645b9f2a523669ad28c992e3)
(k 0x24d4a3da641acc1a4d451920a7190b3947b29dee2963207ba4c2cf9305594664a752327b94a1257c8f6752540ff2d5b926a52cce51bd3315)))
(b 71
(b 199
(k 0x21582718ea539ec49a0612a3716cc34cbc42bae3414f10bd322fa2449632718499d444d2f42c928b30c891e47b0cd3216d82a5)
(b 183
(k 0x79a65030305f371378f65ba07255044783fa2c6f1c5323d8f2a507590887c84f32a6f541d32f10954c8858cd4a2fa0689)
(k 0x16e99085b4d823a9265396e7b0f3968b647982a8a9416cfe539c63cbc4265e2859c649442c7f0d4d42da370552a0689)))
(b 91
(b 47
(k 0x13992a8aaeb8c3b0f9348d6a50f91be4a1bdc6529714e521575e2990c37ca3613961bc5158784cd1ef134d0b46c28dea47a36618d259be64a75)
(k 0x90b8c7ca7622a95878f94855d1be4a751161ac651a52a0f9c699))
(b 99
(k 0x12d5e4d306f4a94b150de498f65b83dc6cf94b9d4093034a88a9fe4a718239d52eae9f2a090c484de87a2aae847c2e722430b1fcb325ca7219e6f1)
(k 0x38c42d26519d46f40c379f2454334b5a64280cdf28f12d81a5ceac12dca5)))))))))
(b 96
k0
(b 123
(b 111
(b 169
(k 0x20cbd1f28b26d1f2fc7f42c9503f90b134f8fa3a91abb39420d034f9424692a185164dac426cea282f581931141aaa2a9885095c6b17e3b5d4b4589f3490777c8beb4cd62697)
(k 0x3e517371f28a88579a6b1308b25e667692d445157ca167a9d43790a4f93640885206bb03))
(b 136
(k 0x176753b49f23ce51397ca5e3da36619ca954c42a2734abdc1d57692a0698bfc495ee82af2b4a0629501415038c9fe43d1b4cc6f48ddb15)
(b 86
(b 171
(k 0x5dd751d1497f9e4e511b82a4a07b70d04bb7f9ca99c1c2052d19e9a8e9fe42c5424a7b1bce67290210aff48d7695)
(k 0x1255da553125c46ea25c98688a8a969bf2304ae93055da822ec8525dfe7b87fc4cc392a67072467aa26255239298715))
(k 0x22e0a4ba54474be6f967232569192e6f92b42dfe88828ac497464ed8e8a8a731d92a6707038b0d135892e919ea3d84dace4b15))))
(b 181
k0
(b 119
(b 153
(b 166
(b 91
(k 0xa4c8d034cd1f4ad13165a0bfcf30a9c0e46a3a027fa969da6695a3e89ce47fa3e91aeaa2aba859238dcc4ae8b29b8de85c642cd52a094614535aa4de22c359fea29ee1725)
(b 116
(k 0x8d244b1101144f63a8b130ce24dd3344d3b34a2ca925c41ea62a92512553859867f)
(b 81
(b 199
(k 0x1471b11e48d164bd252b44c4792e4596c28cf62a89a950518d5865489a81)
(k 0xa783c751b40d335655d4642a34947ced91a56819338cd14f32468595189aba8c8a9d1d2342d018dcb427c7330c8ba4ae23792a53842e667b44c4d22c5494659c8cc3a89e725))
(k 0x41d0b44c4d25d3b3c52b2a424b7b4cd1632b51828d24fc8c54cf68992351d531b13e45b0c1353e28c9f25d5234828cd2811fc95619034750742d3b3fd16af))))
(b 176
(k 0x459e23dd441ed4581c6c8f2dca195e8889727d1123ca32c5131ecb78187523c8b28c3d9165190258d0de32d047c051146ca325d129696212d24a2c975751b5782492e3dd4430ac56eff)
(b 161
(k 0x4cd1f40523)
(k 0x45bccff46c8fa1a83a363fa328eccc23e5951de680add050b741e6625e5896f2d2248f898fe708218de9f234a32443d92e478b258946892a6998bd13513a39860df4f57441486358df51919fe3703))))
(b 111
(k 0x2470d256a3033d47d2c51342cf92a27c9db2d10d449163eaaa11d7ca3e85d243ac365a4d4892e4a946bfc2066296a6a839fef3)
(b 171
(k 0x44aa4b7235270751fe361130d4e646a3204075a8ae4815160a3fc8946a3295)
(k 0x51c34246a35c91a768b94482e52a51967494b4eaf914a3fd313b50f4650d42d46d30ed4344399a3e85962414b94c50d1ec7fa352d204f34652ab7))))
(b 111
(k 0x98ac4169b3aa6368fa1e8581847f1bd5261a831b0fe448ea3c8df33a8a2703037c7666f33d444846e926142d6272a3eff)
(k 0x97394296923f8de4b922f9090b8df286871c8cf544d33204a181a2418469408fe7292e0e2892c44b90658902954888310c972c542b7))))))),
(b 113
(b 142
(b 108
(k 0x80c341bd5683a2b253eca307f24d464690e42937170c64294b4cd1b04537c551ea507a9150e3f926385111dc9b47946939a709)
(b 90
(b 100
(k 0xde83cb4ef49d15045dea53234851af2b09)
(k 0x3490a9388633ccc77154a313414d095193313b88a52829cf1b72942cd0a55192677a1251c49c6c551fd337282294a4b3946f08a49a2e6126653a22a3ca62af5))
(b 96
(k 0x1f4be9bb94ab23c85204267157a99425a433099a7d9464a511514a2becf549519729d44ce6a40826c71a8a2ae552cd29888abd51e23631a32cd5583bc6c7f1c41e8eef51345d23d4653)
(k 0x7290a559fc1ca817aa128f07abf4334fee534d0211e3fbd54a32a12a312d428519e47aa3ccd52829c251a9b))))
(b 132
(b 154
(b 90
(k 0x45c246fba2a66878fb8a9f49b0b2228fe049a4d147d49869515371b05551a8451e3693852d24a74a53551e469793709)
(k 0x509fc46c691d4714085147e810f9546927d9d4eea34248d135888fea4a461ec718b9f67390a9b24a3aa068488bd466a0b74540df60fa5d8b634956532146b08887c5ba888116e36509d69293))
(k 0xef0946aa47b26652a6c0b4ee3f81493aa0636bb495468396e125429bd09294a3101559da739ed36f9))
(b 152
(k 0xf54383dccd1f151dcbb49cab46c1271b26e123793a509f64094a5bb4c848fe43843c24ab4d9024e94252847d774b46d274548a87b88a065dcccab1524d94a43a6655c251eef)
(b 167
(b 154
(k 0x74c441267d23e462e8f67ad15152dca1049439263887a3494621d364554547a9c3a5463d97a2353622ef54ed2609351a046b454a14248d26e4677)
(k 0x8743c3d54e889db152ec24ceed326c7a91e76854a5a775d936ef))
(k 0x7777d443b9da84c549b2ac0eea31cd0e10991a4c1ea933a4eea326c5d43e3e884d6c7ba2830adc9b8aa1dcb17)))))
(b 105
(b 142
(b 104
(b 78
(k 0xfd42c7b1277ea6c8aa16f5)
(b 85
(k 0x2aa1c931fc478aa858fe84a3293b34236970e9026d0ea439ecd3)
(k 0x10ef508da5d52669ea24a873d48585936551fc7b25aa8a368aa8279a428482ad531b334fd3d6326305b438794b91e3f90242833c6d1916c6d23c813ecc6e7)))
(b 109
(k 0x3351e499524db652145473a2a3c9deed06354a4a3a99b19)
(b 159
(k 0x7b26c879ac1d153ecf52a41ea8f25d332a96e49aa64d9a71923e83a360f7472dc854a62ae7)
(k 0x1f50b09799b9c49c9323cda21cf639d6e4d952851ce2190a4790b464bf2a521424b72a8ef4d8fb464464bf298abd426e4e7aa0a94893454ef8c89326cb77d899a4c7b3ec8726cf525dcee5))))
(b 132
(b 154
(b 155
(k 0x4a5214151957487123aec544664a43a425c84954d8298d23216931b)
(k 0x14988a3c9b111a49428742431a4a2f8ef4145f4388f192e44250e21e3226b0952519829ea1453ac8c5f535f67d1063d9362e49b1d525214d2085978d3113e4f53ed1ebd))
(b 166
(k 0x83a15526d1ec88a6c8306392a8c39e6685818e6b0548d0b8d93542d23928525566348d0b456228f)
(b 160
(k 0x12d93a1caabb41c7d2acbd20c9b1fc7b0de0878cd75354cd0a3f85b2e4888b6869d57a2ec853e8f541d0b4d52f26c850b2bad3baeaa290a2a55c44c68f)
(k 0x889a4da51c3c277074450f99873c1d113a50d3864e8f0d2418fe9390e73842c44e11fc47e7694b9d1f1b))))
(b 122
(b 160
(k 0xfa93a1cb53d47f0e23a8a63c8fa3f8d25d956ad8b949d2e1278caec711f4f5439b41d469a490e14349424754648749d0a55a6c49)
(k 0x8528d7b1b4cc8739c0f7331274b8f723368ba20ee748c73a46a34d9d2f9))
(b 152
(b 160
(k 0x4448714c4451e54a2a4d9562ac56e22558ea3da3e4e632e42865549cba10e974dc753d8da7d06f25d363f96a104531d527053a8c1cb9036d6d332dc451ebd)
(k 0xdb93a3c9b2f448e4e8d8a4a4e7d464f52e423deabd8a9f6c939c88a2a0a98aa5c9b1fc5da1cb58d94383972d3))
(b 117
(b 182
(k 0x84a14f326c409523f9064db4c26e4e5e9f6e5)
(b 212
(k 0x15d1f66b1114518e223ed250b39c3ce0e8896a42ca41c51e438fa5aa1ad90e588a1efb)
(k 0x103214d4e717b2913686b64fb0ef5190e4197a949f617a813ed1e2467c9ca7aa8c3a4aa5e8da8f0c68490e7daa6f651)))
(b 107
(k 0x16a519d43262a849e6419f621c6720c7d7788f24c8321d3559dca5110e90a1e7d8fa11f113b5e6136754854921dcb5310e4196a3d8c24d830c8c9b10e3d9464dd7485246389464dd35cb17)
(k 0xa94542baed2895d88a2aef26c9190e748e948c9b3a96ee5)))))))
(b 117
(b 89
(b 175
(k 0x4bb85174d445d11319d65f8fa70c9cf50a39a94e6b91f0b136889467a9cabd)
(b 154
(k 0x26abdb4a047988daf46388a46205cf49)
(k 0x136ab2526c9224d8c72504dcb4f3a485152d99c1e5235cf93cdb26f28c1de713e5275193a5e90e1cef345536fd049e0e6d26dae24f5d4a50b4353577896c2ce7365117c88db9d071b4d91f5e697)))
(b 81
(b 154
(k 0x334e7504f545d230914d8c6909ea919cf690a35ea6a73a46a689126c8f5362349246a6a22fb)
(k 0x77a44f5066bccd792a3c22369aea9a9484d6ba90bbd254b42226d9ab5d271113bbe5faa3047b5cef3e5b2ab))
(b 177
(k 0x13383a5cfd3ed093d425cc673ad411eef9397a699e711127389ceab)
(b 94
k0
(b 73
(k 0x12e4d8e6e51521f67d3e5094b8e6b5274948d71f52743dfa7c8889f6121af113cd090fb20ddf4d4b52e2d2814247372a8c4b50b4d52e4689a9f49718ca326e12738e6ab)
(k 0x911cc9b12ea30e218c914b9524d91aab21c9d))))))
(b 109
(b 81
(b 132
(k 0x1ca71093575ca3da42a898c6f23693a5a779f20df2745de6d90e546cf99aa5a85bb4394fa779f210a38d74f94b42226393bcd1ebb)
(k 0x24e93091a3e3273a4e64b8424a999b2632891a5490b39c712a54677b5cbf))
(b 177
(k 0x8ca4cef39c8d1265d9da84cdc14d0b318e28c9cf49066c64912ec8531a1676a12a9)
(b 89
(k 0x42eda654b47119a6ba4c1c2635a9ae2bb032a59a6b0bb1c48e76a122a9ce8d)
(k 0x5248d24d03485172a428d26d708d32952cd093c24d9a68b6969da3797e7086ba4ccda4a427389352479b64b5575034b4a90cd99a2e72bb466aa2499c296a1e54c266a67))))
(b 120
(k 0xa719a23a1a428ce53a2a90be43d91e5399aa090a4b97e075ae90d767ebbd0f070bb48e29a4286bcc14485478f64d8de908cee5)
(b 85
(k 0x17e76aec7b35cf349416a651adda17e7b2999c1aeed2399a53a143944b5d85abcdc20a27b21c8f6b8a335cf95f94e0e6e53b52d3e59a75)
(k 0x46ceebb1ec24b2d5abe48343cd33243d83da1d465692ed70bb394a77da1a4297e23c9b3d4a3394239edae4b4f923cbb3bc3e48f3ab959a71)))))))⟩⟩,
⟨⟨(b 129
(b 155
(b 111
(b 180
(b 196
(k 0x915fa56832c4069709bc3a58a5e2ca6c26cd23184198d01308aa9f04952834a95063987a2a8b20593f8dc414d9622229ad4425ec32c98d4d4dd2b404c28b0614593e58825d22471fd3677)
(b 161
(k 0x9f0f237a6d572fc9722d2706f4d93e243694ac5953645cd4fe26c8b0413e9dc514649f51c3c4597e4b89b27c7722cde1f2971dd46b1)
(k 0x116c382a6aaea22a522426dfe1fa1e27f2f4ad355bd2782c2427e1234946589092452ed30772693e4d9123fd197e89726c611dd62f9)))
(b 117
(k 0x226470546cb1444db1211e4fe5f94679bc5091623f93e169869fe909e4f345a121113f8fd36112794252333)
(b 81
(k 0x41c789e644c45231bcfd0959fa9bb2a9a9a83f5370143cdf21087bc4fd4d8c705107b28de8791269837a6de2828e719)
(b 168
k0
(k 0x3c6a7232c55b3848b1624b90740516418ef33058be5464896e3fa662dd2e0773392c611a43f1e5362946f2c4e52670f45cac25e6678a4661878c3d09458c32d4970ee9b2fc43e66939ca69a2c8337)))))
(b 161
(b 87
(b 178
(k 0xa3505271579fc85332cc44657094d4596769aa8251c643ce569f96e999662e5052ce462cdb61d4b92cd4749)
(k 0x15742441ce719434b9444379468084b1fca391c842e60e86a128c96632ccc2ce6639a425190713))
(k 0x6b31a8c1e56651c64bf044eae9c8af311ace641e1251828de6632cc4336c7906ba08ea3797e599ce9216698a82b28ea7928c394e72321e36a469996e72c1e3289))
(b 146
(b 91
(k 0x125645312cc3e57ea0a1e8096684d24599d579205050593c8c687902b9)
(k 0x84a0418699c1e4a87826d248189a44b911384aca43d134e5212e407e59c96f282a124252589d446f488ec1ad2284a0a5b85e10584b0d25898975c98c3990275))
(b 136
(k 0x44d2239a9305494ff4450d424a3594123232c4ca518f21629528e269ba4a630589e50540946399d4415134652a88a1a809460e6fd49501525370b17e9471398a121fa734652543501425332ce4689)
(b 166
(b 91
(k 0x24a7b46c20d7f3313148a56829660ca7f2c48383adc4c67251a4a1e4632cca3a491141e33130fe0652aadc7723d225196723)
(k 0x226139fcb328ca72620db790ed1144c41cca928768992eb7a8a4519125498256f28ca456e5897e630499370728d029292a358e675))
(k 0x41984b31094649659a247f0f20824b44ea253872a547d294c644879a551923290a6b073a96681095206a2318469fc831c50925d7244841cc2c32241b6f28cb9497404ca91))))))
(b 159
(b 113
(k 0xdb1e4a11d5151f2133749de7b50a13111b6262e936cc68485b95c938a888c5539465413aa9c2de669aa468b8a3828335d30f0617cccd073be2271a8246c8f4cc9bbbcf938db689)
(b 173
(k 0x35cdc699d2779c6579b6894545b9b674a9c236db1fc93a0aa2449415448938da63bcff7495e91)
(b 179
(k 0x5466674a2a7ba2c571c42c5a687aa25bc645b60e9995f350b7979465fa9c34e0e7c909595351d8195a66db0cf93188cadc8b3bccd4dd127188b38d5e91)
(k 0x36c242b73a4f980883c854e3a95e8acd519))))
(b 163
(b 161
(b 111
(k 0x22aa69f53d4e5214c443d465f9d606ba698d31899723ac9c1be922a7494ec753acfa84a2319)
(k 0x5e8b0e231a628495cad26c6b07922d722fc633a4931d64e41d1328d49455251d63207958ccce926ca367a84cd))
(k 0x26645d33484faaf46525052c4cc6a49723a93635c14cf50418e4e7c9124989526d092042b8c640a128b4656ea7))
(b 111
(b 179
(b 95
(b 196
(k 0x2fe4e8324c9b25c3360e44c648c9c620c890a64b91277bea6aff02cc04f21f9c68486120c309b4551247d1a45b1e4891dca68b)
(k 0x3e4ef574ff34c22cc27798641a9493a368798626d071515c8b28b4dd1325d01699d31709fa92a691db6a1a8e878c334d2b48ea29a845c3cd349dd309))
(b 83
(b 85
(k 0x1845945c5c9f28d4f0e94593ea55345f8a33fd0d464a6a6972759c6b11feb6a42a69d6f1)
(k 0x613fa6e1e8b0b13c5164f9122aa1a4dcc47112e78a6a0e4a11319aa5c9b7f9ac90845b34ffa4a1a20d51154638982c472ff10f788c22aa2e6ea5))
(k 0x20cd61acfeff0a3359c4810a144a324097217a2c7516240a0a3a93e08c94d42bf3e8b649946218414a68b1fd4a0ee4ba0c81294a12fc7f24cd663)))
(k 0x14c292d3908e9358749acc64492112145a56e949d0f045c3dd28ba4f514653d48c142335990837bfd312fc891fc399468b3ac960d6a1318faf1))
(b 161
(k 0x107b6995132e4998a2759b64d9de51a2c839367783ba8cd6b3)
(b 146
(k 0x4958674a4e719c51312549e7a1d6a0ccce94ad231349ba89128b16ecf0c211a592062a11e61319264ccef448d6b3)
(k 0x24ac326a15f51c4505254bf31926e91fa839d6283174447198cb322666919d2095829072f038a2d62eb08130ace2ab71860c3511cd16778779ec730e6891ad66d3)))))))
(b 155
(b 111
(b 196
(k 0x13115584a92ff1312151a408f235c747507e31afab48635085eb94b110c910d231a229b43d1b0d)
(k 0x43cc2b1058cae9210ab13963a08f05545551e4f32148957662f94245362687a0a42a6eaea2216998cbd05446360c2fd4264703))
(b 171
(k 0x4abf449d6eb14250f0ff468db2560a848f29114d839b691a842450a3a92a89)
(k 0x13183a44424c679a04752841d52a369469c9315955155522358f25e54212b3944be41ad4a1b4972c522414414c6b13cd0213182a448128512db)))
(b 111
(b 179
(b 169
(k 0x235e26147479079a4c247522413342ac4962d9ca84912212b14cd0f3ccc412f393c88e4d912969426b169298c64245b14c8e448f291)
(k 0x12e4da665bb942669730936cd01b9acc64888e84a3a830e60c642c252d0971d30aa2185228b26612245ccdca6b8d726c831aca178a12bd))
(b 171
(k 0x911069e9e21e24b2451610548a12acc34f131c9c3f61a42a7610b1b435ca78af443d132451746d1a508f1244f2ff)
(k 0x3c663275451d08ed84f235ab248bfcbd20a1228b2f6628da1e2f4e53c5278ea12f3)))
(k 0x4195d0d1d46b1e4891e2bd53491109338ea2463c95c7586884c5d3378912cf06bb98f28da82888961391248bfc9ea0633ca336de27c9121319eadc4c53d1db6c6dc0d22f3)))),
(b 169
(b 192
(b 99
(k 0x454831e4f50fe2f9063c95a5283f8f48383adc3796241b34950b71dc593782f9bc5b254fe5f9629b)
(k 0x1e441d263c9864fbb53d0619135b76a3405b51a7c7126c936199ac707d5b92a449467a962a508ec86b68ca6e73a825883cbe4a107d79a429d2244d9462da830f07d38ac692af))
(b 160
(k 0x2a71d57be5033f5432328aa5a92c1c4b68e58c9c16289518a52bcbf2650345852dacaf40d528e99b1f)
(k 0x4f51940d3550d414052528d1511990a7a9a91aa0ac20a3909d69227eada8ea324c8d4564a4fc954760620f2545d27232954c8a0d6d2124e3aa428ed24b123290a3b0357bf51f)))
(b 92
(b 188
(b 166
(k 0x242bb2bcdf30c812653d20e9ca5a8aa42e320e4c95e4e9026f9c7312024ca2a9a953454754050f4f4a5a8bb4474e65d98719)
(b 178
(k 0x4b52540c56d86a19929297a59163348a31f0bd30902578ca3aa2e1bf0359d434951d524d24cadc20b714852d768af26428e0a34a8aa531e9239d514d64a39e067f)
(k 0x16b30cef4942dd174fcfea3a329ba3e9da4a65b9499a2aada42293213f87f4ce4afd13b99a3e4eaa30102653934ade4e14acb4c65a92c1c96a4e73a3a9f9de6fa4b03)))
(b 168
(b 189
(k 0x51dde5930c9328d63149a1abe8ba8e7f107a9a3a6597f33)
(k 0x26a7f484bf23256d5790a4e98b1cbb4748ea1e93a2a8cb7c0af5b6394a7ba624c93b2950fa4963390579d43aad84cc5519485172c8a4c550f484ff4321e2633f4ee2a2633f7c91999a4f07))
(b 160
(k 0x6947d154ccf9096c568699a4aa9a32939333e67707)
(b 196
(b 174
(k 0x3fd0551594bf66d014552560c17aa882a25eb4d24b93a28b362636d6f9967ccec9aa7293aba8c90f25d3b55cbfa8a2f53)
(k 0x13aa89da649627b99a9ca2aa1c5c545c666a72f94948a8de9097e8eaa292c040ff4d4aa86c1a76349178a97a8085bdfd9a1dd0114481ad67f2d6a4b06809a55f0f))
(k 0x20d0147d172a29fa1e96c1c8f)))))
(b 120
(b 103
(k 0xa33bd174c4f7123809fa8ba3f0324cb706948d363d94649c3c49891a4ea1a76691456e5f91e548379ec9323cdf2fe6707)
(b 81
(k 0x8f28cf337d033bd2d21ee545453a5a5c67213557a5a7d799ce819532dccd12d5bc8c4b5193797e3fccea307037a26a28a8f21473579a06968a3bbccd1e64228c7b8bf28d233e9cf513cd4f25)
(b 70
(k 0x1fc91a66a1c5c8f4ece50cd498fe9193647c3c20c895b91e4ad334992b4b4a5c8ca8a2e91cccff07)
(b 59
(k 0x11703fd0e5b0748d19484fd40c8f12748c8924c0feb798cce0e809fb511467284dc8d334ad5323e0f0f07f4c94a4683fa65724989353a4325)
(k 0x1fcf29b28c933f48f0de2995e52a244954e98a06294b92bde61030739d0343e5a0b7999be8e97e54c1ca313a3f91323336a2247173f44b4fe44927070fe5bc3c6b6b)))))
(b 155
(b 164
(k 0x14940d251237cc65374fc8c9e7071da619ee578188e67f3dd193a9315c93f2e64b15)
(b 188
(k 0x1c56e4f92c4961e72a0e6f2b48f06149d0f5ba325691e72a4a8aa071d0752bcfa6183daecc37c93656a8cc09caa48a4a63513960e96a3e81a4a15e839024cd2496875a4bb5030de5cc961e7f)
(b 196
(k 0x38d391258a9db0149ce5474f740c12b2d72a7e9ca2a455daa1a4b0f049b0cde5b8d222a9b5f91e2a725464f74c57347cff07)
(k 0x43cb7455052a2a99f245527495369fc1ce540449830c65f279a4e729728ea4a07fa4abd15494a33b4938783fa6ca324c612be0ec3))))
(b 99
(b 103
(k 0x5c8be7ba072d3bc41cde77c943c8be2c81fea3073e87e986511e45f50d272b95b31)
(b 81
(k 0x690f95f95af73cc090e41b1494e52db8a4a7ba0653857dc5033dd2d2d91e5725a5fa6a20f2d414bfa891e79a940e63317d3529e329299a29c5b3343fa2a9a90253946a2579e67d)
(b 59
(k 0x9c8dcf916c17cfe378f23b8d27b8b75123cb103fcc4b68ca5a81a4a2dc7f2e5e60953f8f3319c95c26cfe549264191e58a941c56e799263f833038c8d6eb92249316c81a894e7d)
(k 0x3cb2d36588727120c5123c32926ad2fc5ac555b9de959faa18b92b5511f4ed295ea207594c4328de2d9f586478571352f9648f16c8ba468793e2a2377e955367f))))
(b 85
(b 183
(k 0x5b181a0a24732044b32c2941f1bd12658be0e313dc5492d851ac503514b4b69c6267574148143cfd50e7e7ac84a70b64494e28c4b32ea217ee32bd3b43c57996258a692d7653a8e4275)
(b 197
(b 81
(k 0x5c52d149538b95248983a2a76d44af1465297292bcc639db21)
(b 202
(k 0x3d441dea91bb5433f53743ca5146838fe87ae487863799db25)
(k 0x7ba4b514c4f35243c912a521eaf31c7b9965391257a622e5e614a29d240a69b658c657ae7023505b54ada29a4a879eea48895298e32d0718cb75c88aaa53743d5e61)))
(b 204
(b 187
(k 0x4c456e2ab7a6626e4a3dbf4ed22a3a94ab085bc8dda63a4b0f47ce3)
(b 181
(k 0x282f73b440cc4c72bd253cc1fea253a7e544614fe623aae41e73f5793f27c615c8f65389d2244b4085b2bc510cc81224eb49)
(k 0x1173cc3cd512e54187c955d20e93ab69999a799de9fa8a769c657a631d0334c45b38c81839e6929db2d)))
(k 0xc73dd2d474f348531414e3051b0dfa8796f25061d6ea25b9e654825d6eb92a662246a32a49709795ade9307))))
(b 78
(b 183
(k 0x1333e44b1337ca4e7ea77514b50303994cc214e44984731e5c62254b810a8d24a60fe9b41d3b718fd928a8ccd2381cfc2429b30cbf28c931896e24d034849b28ce675)
(b 190
(k 0x9d4dd6c2bf1d7ea2e83ccc4ba2eb7)
(k 0x14b492e420e9ba8a3e929622c52d8bdac57dfa8195f25c9d4960e163338b97e61262588a6528ca769213ce4a1fab13d523496073f1495c9da819ee30c9328cb79d8a34e8fd3cd073be4a75)))
(b 71
(k 0x57d24430eb03545811171edfa82a0e5450799a3f311073aa2a96a72f70d23da94226927b89696a622bca5c090290854abce313649a950323c819f8136af90aa36d1217ca5aa88f2a53dceb19)
(k 0xf912c852546f1cc8123cb140d2d16c1bc79578c9294a954513810a31bd123c9965b881294ff3f0cb878b6818e6c08f20c3b690cf915d433d48f90923294b74ecf53dea275)))))))))⟩,
⟨(b 136
(b 155
(b 81
(k 0x44dfea33151508ad664a7f9155260a7ea3a731f27ea0488a2a8e9faa11138a9ca11d4ac8cc5595fa88828d6723254c547553595f319)
(b 181
(k 0x1f32b1ca8da021170184cdc919232cc957c94e889d6849234cc9580c941ceba4aa6680a1313)
(k 0x82882a54ff406728898a51ad2ac87ec150248c411943b84d448da027e9fe14b2328e0a7b851c464a146a52c5333f62663)))
(b 179
(b 113
(k 0x117091ac7523c9d11632a241f4b69d5313de725b5124f8d64e94c1ee9b3c8fa4e9de51912630f64f8fe0f63b14d16449cc3891e18516178ca3f8c68993e0f66110d3a2daef44851b94ea81)
(b 169
(k 0xa0a5dde3fab6a683594b055198d694242db2b9c9de9896d4c632898a4cc6127909c995134b93ec5)
(b 92
(b 81
(k 0x13a3f896539f5594744b9da448e657149318ae8ca9425e0a8ea0e998fec5)
(k 0x1d66107d92cb4c514c8911d5d0a8bdcf24091220f2f1fd8a928fa84b1c3c8fa2b8974e94239c744485b4da4494c224a6ed3dd193c877cbd211e4f93ac7f3dcc6a5))
(b 71
(k 0xa9a5cf741d191de8394b2f2da5293eeb2463ca0e7f0ea4f96252972a3)
(k 0x971e4a51d4a30754b9463983aa051d424a5464893c8534e9c4a709f4b83b11d4b9d4eb5389727c89294b9534f223c9b27c532053a7d)))))
(b 173
(b 183
(b 81
(k 0x18cac91789a3b071b497254a708b7eab27087fcdc329172f4ed2eef16612ea5564c653c542cd36379464a9164488b52a3a0a35298c7d10d1d4bc8c22d4a919fa8b9f2c5)
(k 0x147a1c1d2f0d722dfa849cb2312f77936988a59196640cdc316629ba2a618b592ea9cbd277789755d49396466504e90c7b22566628e29b90622f231c509378b35390728cff25c8331cc713))
(k 0x22d391d5493fc179aabfe7220ea1d0551396926308aa94e546d41a1852c1ca3504573166a41dfeed2cc9a8ef45a26538ae26eef59a4e449ff09))
(b 170
(k 0x12b8ec24ed274408e21167bb145064683c752528dda9888b1e4571bca384cd4594c52763aa6a6231bfc4793644946b3)
(k 0xed4749d2ccf70f6598909e4b34d98b0710759a7a77aca44c2423aa7459fe2667f9ed373dd1513a628b3314ea8e9354764afd8c83ccd559504e126ca30610ec7945946a722612eb)))))
(b 156
(b 179
(b 81
(k 0xb6c14f9524294e57cc8c21eb34e47158a4e7c8f33fdca8ca8c2cce67c9025087cacdda1670f49cf947692cd12e8c841a5df2a49ca40b145765ea1a9e59a4e8e94a2bb1952666ef)
(b 71
(k 0x98c15133bd4d0f2779123f893ac546c70555193e479868982676b32ac5deb32e41492bb36daa6a26267494e5de414e54cd3928662ff0459e66e828c348e267783fcf23fce572a5)
(b 101
(k 0xa11f4f6388be409ca4104cdfe4322632262ff1f54259902652da99a924190253)
(b 91
(k 0x5766bfd234549894aaca92bea32639da79116968caae98e2673928d37524e57f902c519a39a2691a668a9137798ab3)
(k 0x3b4a107d138a5424ff3c9035112f315165fa6a67a2e6fc544cce56294a598999e4e52962a7f)))))
(b 173
(b 183
(k 0xaecbce5455574251712f7f92a1239e95cff9b966077a24ae332cc732544b29d150f97f96663b6994a509c98dde61a7e4ec4c4e5de031a5e5eef48cf9ae87fbbd3f30cf97e891a8d3b4bc9572a2e75)
(k 0x11240c8463072bfd4f31a3a4a9e7490a5319e7392cc21ea550d49458c39aa3a2c4ef598e57f8598b6a7c3d1521f170b387c8ceaed26a3bd9e448895997253c2513))
(b 149
(k 0x2bb3510f2ba925994a48ca33a98afd4851316d474cd31632ff)
(k 0x59bdc879fe90a1258b849694e90a729893a62c043fcfe76a0267966538b23fd21133669c2ed3ccea8a877bf521404ed30cf93cd3b1d))))
(b 175
k0
(b 166
(b 155
(b 81
(b 183
(k 0x9aa8cc54cd1b44454d1b5266a9ca4aa581bcc6a0dfe664cd8d4951d0a3a0ebaaba7e99de627072c689c54476ae999666ba2a5dd254d51d5071a50837b5d8954d41474b307f61a8ebb23)
(k 0x48e0a8adb45b62a82a6e732468aa828e86f5651d92a84b2a567e94291b0a8a83fd468398ef241d352cd1d92903390ff3c85125c26adf595feaea0a638391b20cc74148143d232368ea0a735192b49))
(k 0xa4c951d25d59205113156524a283194e51b919724662715226a48ce9c8ae928a3c4d1146dfe1071354d2330d8e1233dc94b944c50a0e5ca0a89a2d4a63))
(b 179
(b 81
(b 180
(k 0x59db5255442ceda7fce53f4d4335667fa6652a6b490aed1e0e99a465767ea9a6f19)
(b 196
(k 0x272cdb6a5a7fcdd1d284ef41c3b56650c94b691693aba5ea6a7fd240a78ecde46475797798b19)
(k 0x1494754766cdd194ec2f292c9e0e76a9e4fe328dbbc4dd519294a72a4e16da0acd27576929c88ed0537494a535e3323)))
(b 91
(k 0x2669d315131be5199a8ca264197a3da942fcf262946c708c9e66666946458aec65315e54989bfc929de19459998f68da26589ca0e6a32c59ab3)
(k 0x7b0f74dcf69092f233943b5653ca6227e794b4c74c4ff3198b3313f99a4b130a13d9fe4087f91e92ad8779ec1f632409daada93333296d5762611d5091cf73b4a60faa14b476ace4a9d)))
(b 173
(b 183
(k 0x1fb530e59e93b233bc7fcdc3f52b7f9ca61a4665031bfed67eaee83a8e93b060c683d4d15316369591b25c1877fc0bf5214dc4dca29fb951d919d4cd)
(k 0x31c6c1d57a458c7212cc274f3409fe28eff3cccd48d313196749121959de7ea4739))
(k 0x505393cd352cd2511d9981d5671b1334ec74c56691d2247511299a72b391bb53113b8aa3687a0e89899c9cff46d3b44d35908a3c551b4cd0f2832376b7d19))))
(k 0xea9ec84b31115a4b3ad9119b911a4888db4ea89a0479a5a11e1926cc33bccf338444fb213aa84166e582a3a0eb2d4f51d8ba4aed07d3adfa0be43292b69d60a7ba4b19))))),
(b 111
(b 154
(b 92
(k 0x474f94ed374b4f140d094149081dd2ed15263a84a06fd12146a5a999e28484ade4238ea39d260a8ac8c918ea8192695a6f0f)
(b 100
(k 0x3ad1cd748cc7474f10e239a6e4691b23606475071fb0540cea9512b338eab388d41c91c15553cd1540d0923831d261eb90fd41509a39e20eb054247f43e4677)
(k 0x184772d52b1c4d70fea324d3310a1fb1d45509415233047340d2e87aa6519b483090bf572879ae1fb314ba0641926b7)))
(b 161
(k 0x9b90a6b1348d094050d09b4f8de0ea9b459270f10f184da89952998549bd922dca922dae1174d4d5491cd311bd3707)
(b 168
(b 100
(k 0x1468b27c404de45c0d1d1dc11d163ba3a878971dc8d1bd2ad109098ce2488fa35ae4818c29aa3a2a30d4151d4a83ba5ce64d51d878aac1d4d5250d1cc40497a4c6e4275)
(k 0x13e4ba263d4cca324c2469f1dc7f30992519264d43c30adc1bd261932350d0346c774b9466d0d337a1e3b834a1edf4bcc28b))
(b 175
(k 0x4cd7264a4654c1caba5e20f334fd0d4d9a7131134dcc221b130c241d248e1071360a062569b2155d474a939c6c20b496392f86aba819354cd2f50d37a6a3b0f)
(b 98
(k 0x11507389be54d31d2150cf340c35e067c90636a86083a4c15310a9969829d90703436bb1b41c1de4679a5e9aa428aa3a46d037c896cc50d31d5750e0214d4dc35354541d48b1cd3664c860f33)
(k 0x20290c4d3143d15121549168ac1c0cf4d3992a3ac0c50a1e1524dc6de6a8887cbe030d))))))
(b 135
(b 97
(k 0x3391a9b49441ed279a0686a2a92a5c486d279a6292a2a81b9441efa86a2a8909b3f91672946495fa70a0240d1347501133a69cb0711d3a93e3bc6d2ec1)
(b 174
(k 0xc926d1b1ec6f2250f16e6491e4da3b25045c752b7c87a9fa4e8da1e06390ae536fd06d4b92b4d946268f648cb545982e503f92e6d0851ea6ca95c8f611a309834d458df33)
(b 104
(k 0x11b43c8548d01)
(b 181
(k 0xc11237ca1e999cb2d039be52f1d404a086f92a670d)
(k 0xb582cad1b40c48533a6a1e8ea6a80a8efd0d3399f28da4a87a1a40d0d999ca08b39d5d3346d0d40416a737ec1446ce70303fa026192a6672c3cdb23)))))
(b 175
(b 123
(b 97
(k 0x137331bc137470ea5c770866da9a8b0831a5363b91e518c4186469991689826643b69ed367f24aa4820a6ce528ce66d)
(k 0x8b4d45138443e9292a671d10791a6689bc411edb9988f28c9b22e1e12e4dc8c8b39906c7))
(b 117
(k 0x48dcb4d5756d47441e1a0b6f319c79a49ca4cd2747483534e535d444cd5d4292a4cda5a6a3b2521a8e92a78897bf533384f1a683cc0cf1416470f)
(k 0x6b39a3b7d2149092a99a1e1533343cd70d11a87a4692a6703091cbcb7878e64aa664d9065248547636d522691af23592a87a0e0955b8ec6b929252551336ca343e92c7)))
(b 103
(b 123
(k 0x46c2367b81a1e899fb2d41d394943f48f1d04ba8c6f496068389741e3a75206312a351d33113accc64af1)
(b 171
(k 0x4e5257897c2f11c21f07789fa728f68d24a36d07309ca3d8de75)
(k 0x470758478a6621e99c1d1bbcac30d1ca267074856943cea8d8bef703ac1ef2b0b54194f13dd6a1f2893f50d474e519c7e8ca54a269dbc50f2151b31)))
(b 95
(b 117
(b 189
(k 0x43c8d4cd2120c030d5c773915d8e793ccbea92c4a36818d698af295)
(k 0x1052550d21418483256762470544d0723a5c3e6424d8da2dc9b22c6d4a9795261efd091d260aa6a8279a1e7b90a26636bf5078ea06e5))
(b 129
(k 0x7b4dc20eb79094987a1a6546c4e5fb13242838ee458de4aa1ec486f1237c9163b8de791b4a32569325)
(k 0x41b6d6a518da499acb72547c96e5aa0e499fad511d8385fa5c32bf50f98907869ca1b72d436062fe4a8d)))
(b 79
(b 207
(b 123
(k 0x3da7c751450736c6d1bc4ccf69290f41de28b091b95465f93e458de9512583a368986dc4d056386d26c6b4a88ea551b36c6d11ba6c14ea97)
(k 0x25c838504db4d4b6068e9e2754c47928c950f92d62646e067ba1e8e9fad51258992a87a366d9ee116e526e0e2566d2560ac7))
(b 199
(b 171
(k 0x28c9525c266899ecea182999d52f4d214246978d9fa7ca272d246f1)
(k 0xf141d2d474203333f52a1337cc95e331215551d43c60e7e8d68ab5441e4a82a6e34c8326e26c703ac75fa8da0283a2a07e9b31d074b4752fa8395c7ec764ac1))
(b 171
(k 0x11b6555d504f108db074aae9e325)
(b 189
(k 0x471ac95079989b64a93635b1c75214f112d80a0e23a1e6490a358ea26cc91ad0f78a34518ea1b70f1170763a2a28e80df54d1bd2a26707454a9c3de2c1)
(k 0xa944d07484c71d4f120e8aa9e7e8de72a82ae9ee60883c4de331)))))
(b 207
(b 123
(k 0x35b6c5728c2741c4719c6d9161ed464d9d428e1e9190f23e0ef1)
(b 117
(k 0x729ee8199d0d3c5252243f1ca4b91221ee578813df50d2145736ca69d551929e412ea33aa1e4483e5cb234bc4b9cb1b4352b44d0f3c52b05)
(k 0x10d44c7b3dd072dc4b63686a0e5b9d50f24c20e4a80a1a82a1ec7)))
(k 0x1129531c753c410791bc6624c4f182ae45c8367ea463da5a78c0c2fa613552a35a063a90aae841c4d8e4050778c9440cea89aba4cdfa1af1b40d0792a2ac1))))))))⟩⟩⟩,
⟨⟨⟨(b 159
(b 160
(k 0x1151478da6e7ba3a86a0e445f208b398a76d3853536d1d436667b04456a8b218f64166e3e5335499a56a2440d365a912519164cd2322cca0cb3f3346f22d5309)
(b 196
(b 132
(k 0x202d727c7106b8092672a1287916772b41dc7a248299cce22295a0e67536d35474d29b15f7ca366da1e9aa3a70818a7254a6c23a4a87a4d5f2de0261)
(b 146
(k 0x27c770f73e95245a1e24a7b30a3c3a829d245a5ee754f91a539169b)
(k 0x8b9ec8b2a50f0c954916394938891e80845a4c6523c26e2ea92195b0703dc6e4621a6f4dcad3940a677548e25a8f64f8eaf78b88ebdc3b952478a26bc8cad41e0279)))
(b 178
(b 204
(k 0x3094d1a9b27c8f0db928e58ea227511742646a9)
(k 0x1e4db22c56e124fa2e72c8c4c4f2e92dc54e228093e2129b4ec9f3095acd0e1849b68baa44fdd25ba626d95224a7522c6166909495364354145d3153ce515980c964751))
(b 142
(k 0x276e53e40c3258da0f014741850166a2a86a0f23384519165b9262367f24d5317)
(b 79
(k 0x1b69f21204784db5171fd2506166dec6f8da6cc90cd8d9162db0941c526db05496468eb9440636236558893672a3af9)
(k 0xa71555dca7c91ea5c8c91892a6db63aa067ca86ada0ebd8795486b1f48d3948555c892a59b1b))))))
(b 175
(b 160
(b 123
(k 0x770533d9d28f384cd254308ee348e29b111328e28b)
(k 0x2066b434b5047916e15ab54e93344bd233da261d28f22ccac7152c89ee748e6898652a4d611e654347722ccd29911254e929d8f1dc54b348b98839b84f14d6068d))
(b 178
(b 108
(k 0x1b6f740d252627ba2281a3436d36469123f9ee6b)
(b 93
(k 0x1d28f1fc932dccd3948b11e6140c14d9a4a8b245a6c126db929362892a4959a77)
(k 0x36c3b93e3c8b23296a29b5426db6329465ab1c0fa531fc731953e459122cb041dcf25180c4c29b19543334e944c7f4f9126395a19a2d39446db666a6d334996a6b)))
(b 97
(k 0x2a4931dcc9061498ee47992d539426e79324623b9123191e568e972a34518999e4691fc434d912459ca478cac1)
(b 79
(b 100
(k 0x27c7b10436e068d31c428ae3496e228b2530451ed824688d27c6b8184693f6d298469e5537b09f3c952298ee0eec12359b33)
(k 0x27c6b13ed53944f9ca3bb1c32916c10ca548f65b95a3b9b64599a519ca8d))
(b 70
(b 196
(k 0x13543537554d531c3c99a23d25130a9838f2669aa1e4cd46d45030896d8f20f6db3599a0a29f1948b3351b2508f4684f9e53644916c1)
(k 0x2970750c2360f1339427d826aa06b1a7f2333414d3e4792654a0646c6c60a366d99b57))
(k 0x11e60c9427d8223cf73264a791254f9ee609165496adb11b1dc714d926cd))))))
(b 103
(b 81
(k 0x41d2507b868669864a39ce45352483a1a999de07b4d8ece512549946537bc4426d9a5689a7793336cef236498aecd3094703)
(k 0x27cee45b348f07b99a1e479366ba4cef0077254f9e4934e5073bcc256b541864a7ca0e869e214c891de7b8888909f89984ef1cc9b09b3985e91a1a8ba2222265779ee62c7))
(b 199
(b 79
(b 171
(k 0x13730aa4023989ed3651916c1057458c24f99a751361f2951e4ef18c753096e5188a2c95a8d0a34692a4f99a6b)
(b 123
(k 0x4a9049f2d44528c8b06551a243596a3e8ae34d3e494951d4cd4d95a7b)
(k 0x1acf14547d41ccd0c29b8f65699a0145cef91d8c6611ac45548b33124a839e27791d7eb5427cfa459de448d60eb0549536c7)))
(b 123
(k 0x7b2b4448c28f334a30773f5de0ef333350745cc29b)
(b 189
(k 0x36c432b4cd1334f99a468a283984468d695080ab51a3aa0e41ca33599ad7)
(k 0xf14ed33545133f489a625487b3a9e2a883c552d7254ef4ccd70d075839de78b542b461469124dd2344d1e35926c70cd998c278a2e4a9fa146ef27c953367703))))
(b 79
(b 207
(b 171
(k 0x8b88ccca343d2f3f495136999fa3792b1b07ba6d9ae5)
(k 0x4fc04f147511454fd01ee227eb247739546308fa5a95a1014ac95050eb114db044960283a0ac70cd98a368ea2a728e5099a6d9a8a9a67b889faf7))
(b 171
(k 0x13309b8dc5ceb3dc91b1a46aba359ef413c4e509b6693a8da2e7290a4f91a78917395471111b99a82ae8de7e9cb15091d2d0f46d15bd84aa347746d0157515999074544dc6ce543ed325)
(b 195
(k 0x22cf727c6b44ccd26c224ca3f9160c67b1645311536c106dc953644b1c14d364f9463d8a32b4ca45a3480842916537b9de839e20d29b0313e4a23185a66912611151aa9)
(k 0x3dc1830f51c7a83aba09535a35150954d916c13484dc1d8e0eea336c1ed829545637251466a886668cd22c1dcf621a6c8d27d825487b454a928d1b072b35164691546d46533bdef11))))
(k 0xd72580a0e7ea0a789464a8ac05ec7499828906b99a1e789ca3952b0321e998c27b8f67290f2149b5442ba259b11)))))),
(b 167
(b 82
(b 98
(b 176
(k 0x7aa31b48f2a55353c4e9ec91b9452d1295a92a9acef5)
(b 188
(k 0x38ce7254c754d3d2d7272f4c144449e0696a2367)
(b 180
(k 0x54d5723cdb5ac7d4dc5aea727)
(k 0x235ca4c8fb1f0a6c7d0d72c9cc71062c6ff53d6b264bd4dcd1098decbb7fa83538facea5bd43fe3e4daee06936c3505266a65e9b60998f994894dd25345492f5eb2b))))
(b 154
(k 0x13542d112a42cd26108a324c832884cc7d3b3f952e926c146391fe569b83d5ecff23c7f2a48326cbd8fbd451936499524a834a4c9b638a8acd2742dc723)
(b 119
(k 0x44c7b23c7aa4cb50a389926c52f4a90914993a289665e8b32f4993f95228c932a4991ecd323)
(b 175
(k 0x9f9eaa598cd94d51124aa7c2d27063d64c69aa23130fe8984c95f2d31cd12cdea6d9372b07f59952a49020f6b3225c65ec6f1ed8e5792b23)
(b 189
(k 0xc69526ca9069549ea9336cbd12a9a8fa63a4e319825e9bc254695a9c65991a254b34991154a241932318c7248cd24a8325664aa8c8f2a4a27b)
(k 0x59932e942c64a3ef507ea90fe3496a26992499067a9520a2b309c5f11c570848d1bc7d1a4f741))))))
(b 97
(b 105
(b 116
(k 0x41418da97174632a49912b71a161e8fa898959746d17d327f1254de1691a3e938e3a9a260db0e9c6830d49326e5669)
(k 0x932a6579a48f1fc2567fa48da499129f9b283091a8ca2899d248d26a9a4e14512c9))
(b 222
(k 0xb71ec265464983da656ebb05bb8c65308f6972a48f26c83127749159da0e8592742d0d25d375bb9454a567a92e85a5a0998ab264606b5e8d2e31ec2cd0b34a34c709320cf5349363da656f25)
(b 209
(b 98
(k 0x206f53297cd149c2de1689d4c244b7639a24695f2b)
(k 0xde832bc9d1063090b4ad6b7298cbb103729925d922206e53195f3515e84b6419525308de4caa65d849dca92ded1334a5640c7b494992ecfeb7))
(b 53
(b 189
(k 0xd29323c712f4a92164c9a25998642d2352cb34b4f349cd3bd99420d6a4c97a54cfc5b9b661966448be6883fb249b20d332b)
(b 154
(k 0x47d2312371932b7089719326895e81d4c265233f9463096a479533f12774a769189931d035b9948aaaa63a6a7f87fc7d492bdc72b)
(k 0x24f0542c3d606689c685a24206064c92622493719a2bb13144a2a9389745527328c328c6123e7e15e89524c72049319497106d10b76d912499463691e61b8e5709)))
(k 0x28c692dc4484c9bca928a7e318691853f2356e91c943651289a7e8f89bbd50b5ba470916b5196ebb07ac7d125b90ba9952919a297)))))
(b 105
(b 116
(k 0x391c4630bb308f69703d2e9fc4aca91e8da41a26388f6690e344b1a79859a25053968a1ca7b3e8632a435104ce1067b30ce5104a944e2a51)
(k 0x44a222da8c7b1fc6d0598f5464bb24a926c25e56289d23691283))
(b 113
(k 0x192a32648f24c34e7e9591e1949928ca90fcc98ac241ec9369aec07b0338d46509524883fa656e3a52b48d26e503d01ab947a3281e695183f498f65483d984931a56e89)
(b 129
(k 0x939850b09587ab74b8da499e647aec9b12782a164c891c9d0b8ab9488a3e5b89bc8d0b44c42e2a89a4f4932889b9d1149e7e26aa4dad5748d2942e5709)
(b 85
(k 0x18c378ae1dad34b86e5d8ce2da993b4652a5132d01eb452e2466954a26329473d0631a451518a15b9225d90b4ad134bc3428dca8495e29ea32a5124d50b4252744d2ee3)
(k 0xf52e5789e7105ba5dc68195249b9cbd0e52ba9a8696f150e74b9525e9372d060b9c714b440d2e449265499e7a11e1a4c885b95274b47396e49a163191e38a25c6c5)))))))
(b 176
(b 143
(k 0xc9485394eca959c9120cf74b44b6629489349e927ba761767333)
(k 0x2dd250a3329c60d2635484b6a6692a4ab46d394b8c9a5c349ec834e56ecb1560653f8eeb52a4c60b599cc50a485514e4968d29caac54b252ed1))
(b 197
(k 0x7e9c7394c4bd26e899fa17749c7d2932539998619c4b345677035a52d057bfe928a96718caf3f48932c3195e44ced0f9ca62d92969f93f99a4e2978f4fd2d8996544d2d55d37959ef09)
(b 169
(k 0x1b2e329454e6e95b944c5395456571a9aafccd2d26296ab2a6c249fa96b3a8ea994b4de563dd497e8a4ddcf72dd314ad3f4b66729)
(k 0x2a7393f457cca38a26c1ad6a3a7f2918a319b2b596e486673b0a20b79dabf4d49d154dc2dd263dd460616f4d063c796e9fca612b3125194a994a068d89ccccb74867627f5f5351532d29545eabd)))))⟩,
⟨(b 123
(b 111
(b 171
(k 0x814d44e4471bd352bcf55d0892f5168c9628da4e8508b7ca267a9fa8ca4e8dc750b16d4d53146cc50f93646845ac5355749f1dd1b20c9d06306e92a0a1489239422347f38489a3a2ba5cc5224b6ff)
(b 163
(k 0x23a8acd42948583d2519444ff1620633fccc331a5368f84d60e88cccfd3151d38516750b8c65113aad67fa3b13)
(k 0x5893613989cd53742d165ebe49e81070b4b9d5ea458829bc64526268aa3e85a322dbfc12ef522e6a8ca6eed)))
(b 101
(k 0x1da45a22752040eb49319da7b076a2e664b9068587ea2cc33d418cfaed8a9441db15a4a427fa62790f7509fe5da2222f15485dacd)
(b 91
(k 0x115484ff3951141d05135769e65762ab6a727fa62484f24d5213fd8af90ed9a831c648b9ea624ca1621aba243394644746cb9285ff03)
(b 132
k0
(b 86
(k 0x7e9ed1330c52cf69991f45889c447521c1c8a9fe989665d9e41768f45b143fcc68883da3c9722cc3289fa4556d15d391397e9ca4b8864c576ff3b4f242cff18cbd265231425d9023aa2d8b03)
(k 0x292fd30c25cf641890d4d168a91d445153fd0321c1c26abb81891c467252825e3b35769e48192e8aa22c5))))))
(b 119
(b 171
(b 169
(b 184
(k 0x15251bd4e30e34f947471f2718f651a0e66a5c25d5ec5152e1)
(k 0x3f50f45c8b334b747c3d8575894650c2cc93e45351aa09929f942479c212f7095d3551d1d4c4915898b131423c8fe64a8e4a9f25b95e554b9234af9898af5))
(b 120
(k 0x48448df27ea367349c1f2734591a0fd7cc74c506cea7881c64923a2c955b87ea66f946c792446b234ff5111b28d52266f9484f33da4e7e83ce6291ccd5d42ce1485169d)
(b 92
(k 0x28ae30e3a8a173126691c74a8a7a9393e40b242dd5e919c24a9c69108e579021353ae261ec5)
(k 0x1338e91cf12547ea66b107bb1a6666a265bc9d1b1e68e8d69e86b78a3625c9f2248f204953a889bcdc71909098cc52bd35095436369ca5cb7475ea2c51923c87a428d3149ca85e2545c70b))))
(b 163
(b 111
(k 0x8b3c4f94f422e6b0f38cff08b9aa2e7fc7c459fe839fa71c640619fadd164f92ea3899a5d620a91fd6f3d3e9f313)
(k 0x13d5c94a3e9130973a9025ccf59a8f8b94a98a23a7fc4dc6b723e8384d61e409d5218c98a4aa620feff5c9c6f115b9a972989c6f9))
(b 187
(b 161
(k 0x24743295272e4ff3d4f94c466a92263233357262c2ca48f2359fe7aa62669531912743e469597a7c9ea2d359315234c6170d)
(k 0xa983b4c08985a5d9a3c98a3f94699bd4123a1add194d51d83bb41d66a829721470b868a541d0d0f244cc5135053d315fef9))
(k 0x57b9485a5af54142be8244a8e8fbfce301ae623adc67211e6b14c7d224954c6a240bc421ad383a8a1acd32be5a78813b45c1d2386d461e02a60e71ced2b3d6a30d43d23475454c5f2ed))))
(b 159
k0
(b 113
k0
(b 111
(b 163
(b 117
(k 0x47d33444b709b83a228ecd41230796a2271a069902a86cde3090a08578e24d63c91f48bfc444f18f9337e89994e2ebd)
(k 0x226ff8193288ae223b0338d165b099aa9c67f8a8e660623a71a5b333c5038c9bc4cd173f4ea9888ecccfd81cd41851678a5a528ea4c8f11d4473f4fa4b888a5ca32949f0f12994aa8a2cb749))
(b 171
(b 125
(k 0x46c6122c371bcf90f58d9f29c89fbd4f946dff6727e7c92650a168ca370f08b998974cdea22dc60474bc2cbd26421b3354cb687a2dcb51)
(k 0x49d0b2c5353e50f26411a918682dd7ae58e92a42dc64cd4493a268b917a8a3a879357c959475428f8a4c5c978d91326c9146d62ff))
(k 0x52516e510d44a267f932f907d409424c91687845cdc7538cb67ca1af104753185932f196aa24e5512647ea6658c2df21e231a6cf942d1b0f19fa366b27e7c96291335feb9)))
(b 163
(k 0xf738c5ebe411d2650c0d153c4750f54cd268f8e63a92138d310f5908df19788937c9221f4631cc912842674983a26879e25b13139be56e990917f9e225512719466697a3a85092271a64955bae49d)
(k 0x2b32131c1d1b48ca3334bd0994f92617b0d0de9909ea240848532f14f4ff4361ec5))))))),
(b 143
(b 166
(b 177
(k 0x10752c6d33254cd2369cc6428e369d9221731146d07a997f274540eb395da225ca2a2a62ece515839db0b)
(b 197
(b 97
(b 184
(k 0x5fdacfd0fd5c936618f69e99a5d9fc7ea5a05db5a96a29d9e64e57675274b1)
(k 0x84afcb112985899b0d2342c9e5b8bb2d4b9294c642cbb3ace42edde8492748dfa85893ac2c4a9aa5d4439f1a17e9994a173902fd336794a1e4ebce6707))
(b 105
(k 0x3d47d4d232d4992a67795246d465b936d71535191e5aac4236994d9463d926bf10b888750a9858ba8f2e48326ca38388f49c9b2ae36cd)
(k 0x9d2647d2e4999625a9565399a5f91a28cb526572670fda693a2a29caaced4459a0a34d91f4d1bd7275)))
(b 142
(k 0x11b13383a3729444157538da67192922727541e369e9da61a3e8ca2266a2ae7111999334b60f0b)
(b 132
(k 0x25307445191114cd4a8ca5ae709cae54a588f696c2c4e5763390a2ec7d39cea4451911b79a5a93a46e712d83a2255c2d4b49)
(k 0x26c972ec7b24c1327f8da2a91a4e858da4b9629504cccd36858f693a463e926a5)))))
(b 142
(b 116
(b 97
(k 0xf69942c4e6668493655c1c45d32288d273b0c4352996a726186f42d2f25d098aa7af5)
(k 0x24c388ce4ca163a9ecb125c9b04b8f72d23a7a0c283a4c6f2649b3aaad0d03ac2d097a849cfa990714ca1a4dcb4f34260ea5))
(b 101
(b 176
(k 0x4ba644360e8f2c4cd25a7e96252a8cab03ac451b5191e14942cb5275460e1d5567b13745e360e6934947523c990eaab968952152952488a92a89d4994362af5)
(k 0x41ca33348f1dcab30d271de99a36389e6222ef4a532939ec18661438c328cb193a662ac1d4de8f28c1d48e379f6869ed7a252851d46f5753315))
(k 0x75215411fc09225a64f630a128ba544c90a5180eb2566a8c2b71b3383ef55291a8888da8d6310a8d92af526a42ccc494f652b35570b)))
(b 160
(b 101
(k 0x42ca51d47747ca74a49503a9dcfd928859dcf61b92e5288aad5624abec1c4b18597a0ea3da3c8321cad2c477ae9361413d9d4fb2c62acd0752953d88a0e8da5a264596666f174fb8aa52e1)
(b 146
(b 152
(k 0x94a66132f3b45c93654a7a3aa4711)
(k 0x859326f2ec44536858e23fa941bd6a8888f42d113a89928c9b0994d90ea530d7e12a87264671dc832347d58cd4a692e23823cc6b13f52a3a89c97e939b45aa4e67932e91279299e9b2a54afb))
(k 0x4cc151142c0f637aac4bcda3fa951ecd29cb11157e92e88a1224efd4248aa4f4d1fa84ce52a19c1d57e4cd742fc8f2c61667a133916a4bc9d4afb)))
(b 163
(b 156
(k 0x1ce58b84cf12f4aa67173344c99a73c3c2e6222e453e5a954c4cd29e2e8482c65f4d2e4a5274a34461b27)
(b 146
(k 0x294fd26cc32c414a8f7397e19a4aa1e8f444bf424b19aa02252a52649d1d44258683a552d8bccc0ea8fa3d179992f9396ae1)
(k 0x2542e66a7081be66e12c4b92550d33e2a9d334384b14e99a186992ecb133d2ab7)))
(b 130
(k 0xb14245890d4250b41cf54a9c27dadc3aa2e264e124ce7434fd3ed0b4a90a5883abec95434852c4990bd7aa223ec6f4cb853b15)
(k 0x434ab14d8fa2a869269a9b636c99c54ab46d2722aa6aaab5a7a94ba62e95))))))
(b 142
(k 0x454672ac46d2e9aa0e709f28aa5446cdaa52cc25e2a55880b0c974a9667db4c18e0e668f242966489024687b1fc9730c4a54258b952ab7)
(k 0xf334ca30b74893281a3295234bf2ac3e52a52899ca5b6b91074785096e529fdca59a1620e918a38da5a59a16889fced7c9d2cd09948cf36996ee145492992879152c50316e91966d372972fb)))⟩⟩,
⟨⟨(b 98
(b 192
(b 100
(k 0x10411d5e4e8feff09ed5cc147f5293b9c3ece74895615747939124e98247cfb4b4ab274c17f9c411c5948a3e4e9f6bd)
(b 76
(k 0x425e7351a51f46d0d49d050fb3499260a5255c2c1b749929f682848b1d2538e128db9c23e667da1255cc15be5234a4eff)
(b 88
(k 0x10bb4a4f130a373ba4bd5ac9e8c60193a3ccd15a652408d20866513512f5)
(k 0xe992998e285a4e728d2651fe5185a389dcbd1841fc1e44838c8d0b30a4e8d97a1ea1cb9d1349c7146cbd3b9347d8e73d58289a66748e96497a3d))))
(b 212
(b 169
(k 0x242474a5514449d304e9083b0666749fa6d11360a2248992858dafb)
(k 0x4d1b51b44d3326c4ccfb91a36898a88d231a6cf51137abecc11fa7d9b66a710449d321369ea89a643b9ca649ea47857c44f73ecc11e87dd3cc13f4db0b))
(b 82
(b 167
(k 0x1ff1f29f0b2f49b2a51110ba5aaf1359d271371facf23)
(k 0x1b6e73d5133a4bd49c5e5cea6a7a5eacf2315599a9e92a270b2367f9ea0d25eaa616899d293c34495ea6da228f9fa938abc251b91892bd5235dcdb3045e8ca549b767999251fcaf4ce2735))
(b 72
(b 167
(k 0xe91128392d3fe3ef5089739e6859ff1306d488d2b3c8d27)
(b 197
(k 0x2266ef51b4fd58c929ca84c8d1f49c52e4a55c4c4499236906609b733)
(k 0x494ff544e949cbd1ce859ea72af6369d29380f616e55052758d671b64657d2311f0b51c8308f548da5a9ea3d4d28fdee6721)))
(k 0x2ae668daa454a6a269ca1b44d7d97b2320c106e53f8da6886d20d1255bd49ba4e9093286ba4919ea9991e5e8bd4cd0626b1b42ce911149d365ea173327290c8c7b67)))))
(b 120
(k 0x28c51e0e88a363b83b9fe466d3942d0f40a2af215063ccab1dcfef5051aacee479111dc61244fea908da667f51d212bcfb36cee0ff3348cf50b4a30f4db9f83fc252d1851f02e569b)
(b 100
(b 78
(b 192
(k 0xa89462a2af1b4633fd225291260d1c2a2af37a4631923449a49d14772912379fe1f9fa6cad67f)
(k 0x1133f4db4cc9d0e53f5223b8c61e88934947531fc146af378c2299b61fa2d1b4db1bc9d1487a4449907ec1e2260a3e47dea2928cff3f))
(b 155
(k 0x57c52959b6610858395e44a22919b66926613388d7d473d52347e7e0a8ff426567d9fc48f2ea3a4e1bcfd6d8fe77)
(k 0x1a4774ac4291248a565793a25685244891fa99a560a9fd6b0afa38fe6d9dcc6ff06f9590a4780ec8c8387a91a267acfc412a32b3f82936c7f49cee99)))
(b 108
(b 155
(k 0xa98de479226d28c85055946f6b387a7f3ec18d4a55a12729a4849ca7d91277)
(k 0x48b946d294612241a54a728c24492264895224db3b98c8f1a67291e4889144834a5491224449dc2ad127b9224fd1f729fcc6ff))
(b 104
(b 154
(k 0x4ac305113fa164a8f43487fb051f3f89a38bd448ce2418ca2c93f4ac713f93ac323e93932e9)
(b 105
(k 0x106711fcff3a4692646301d289fa03ac12ae566d)
(k 0x39cfb4852d226f3069cd48f19646899d211e3fc8d133a67e3a5273b8d3655273a4771fc34e6a93b0e570907f1948f619d2a9888cfce74d4f32650b48d273685a9b5353fd1b44ceefd)))
(b 94
(k 0x36a74ab4d46912a559b665912224ab244a136b9c15685244da618d27103d20ca5224fe6d9223793a0a67f1a46f0ab3f9124e944da99)
(k 0x9b0b09919512269a418d5652831a24e91c9320f592a546d34ccb294d28336c266653681099a9952a63295fe39489065449fa1e9062464d72a5488a95ce03d1952af50ff3791288956529b5327f))))))),
(b 116
(b 180
(b 90
(k 0x1331f495214446668aa8e81bfc42a42879f62ee7ee707b30cc73190a37863ca4a514b1540c863e863374851bd533eed727)
(k 0x18ee730a04294c22ca0c7d194266e7409fe0ce83155323ea5c144fa5290a4a9ec10d3213285579f610507145214fce33ed4a71))
(b 168
(k 0x1364a92e8106d56a64a52bc13542ca53d25c9d83851d4a6d4fe2a57a067136c4c9ce111a3a2a635285298d3d3e821a642740cff1f50a87)
(b 174
(b 196
(k 0x1274ba048310f56a64a50859a9ec18dce4d8de1b66d0fa614292287040db5ce90b0e679ba9380ccda338a29920c871bc9b25e6a71)
(k 0x49c8281194a509fa15ce9a9fe36d3d93a1c418949b465438ba2c936990e752a6a2d33f4c93a7fa4e71))
(k 0x15b1ed0f332232b143958f625f335ad5b0a573cac132db4ce57434399f0f))))
(b 146
(b 184
(k 0x12e4ed0c31a4e7f9721b532eb4ec3b8b225c775c91e1ce6d18d0e085a49b53291091264ee1434c9b527438854b91ec12deb9ab67f852622a5214816199e83)
(b 168
(k 0x10ac154c9b3fcf733c94a8e60a1e48a128a8993de224b99f33)
(b 196
(b 158
(k 0x1358bbdc3de4f112a42150e4795307054c5d217b97257a62ff)
(k 0x26af74452b042ca4da26ca5214c64e8996099e4b84bc845d26d222772739c4133d07070c1444da264ff33d064d9520bb4ebfc8510e9aadaa49025a9523e98def17))
(k 0x99879b4849ce88b0ceb))))
(b 111
(b 196
(b 88
(k 0xed5ac5ceb4bd0f2ee97a8f07044692b53e82556a5316442905fe7381050a4aad5325d1ce758a4a06ff1c4858bb0c214e2208c2288b20313e932b51dc512e92f13)
(k 0x2146f25c30d0e3fc9d214ee3e88dcb49545d111f48da228bbfcda9113630d133b833c625d274c33881be6b0740d274448dcacdaeb))
(b 206
(k 0x7161c5449e9288bf50709b75922b192b6185a62329a19528184ace27fb0d071b1223b9824d92e8883d1141d13511388b2292e7385174fc593fd060a6c2693273053f24459444bb13)
(b 76
(k 0x2df1149d0f20c2871130657153ad03085609d6548852448310a87122b92a49994a071b)
(k 0x4464f133ad032a52b43c456368191589964061488c586548ba4d92e22b1b43d430bab59b2888b24bc4d075b))))
(k 0x18c3ae4e951bcb94f49108ba15d6ff38ccf3240537f8faa1d2525529130fb969ba52a0cff32532269c61eeff11c711060daf77f99271a66069d))))⟩,
⟨(b 113
(b 181
(b 70
(k 0x2466526d494dccd2dc41d1b3d4a69311e2991aa9)
(k 0x3ea7c9345ce5224a909392a2e729324d953550ca1946f265ea1267166838a64594d88f54cfc394f191a86839f27784cb94c90f1839bc89436668b))
(b 193
(k 0x2a4c25126c8b0513a9326f2ec22d76ef11a7288a78a8c22ce654926468469d49f2a4728de9335837bc532cd)
(k 0x8c9ca87a22f111145d319986f4d636f721e19a4548c6f2a4e78da629ac140518daa48b839ea15247c6e460eb1b1e48d22d9b0d29263821c6e1a539f28e88f4fc2569b6691698a4653be4a3325e339)))
(b 92
(b 160
(k 0x1339a98f1148d153dd43)
(b 188
(k 0x13299c1c828a4a1b05a898e8ec3d0308b9cb05a8a069991f151354f4c783a062b7073946f8293e27e1a88cb445511465e28ea6af9)
(b 196
(k 0x96bdcbb3053f4c4af40c444f166a2a738a18d2f15455f0f21a57a7e988af465e273be49a9ce25b1f45c9729515435be5398e3dd0d31e222235145c8aa1e96cede307)
(k 0x1e288c1cb1866adcaf87a7e51a3e25ab72a48f4fccd83854bc51d7ccec4561e7ba1a9688bc5421cb4f74e60ee1))))
(b 155
(b 181
(k 0x528b63797caf11c991ca7894a4cda5351e28927c2a55f0d)
(k 0x46cf72faaec151943c87a0a83a731d0e53e525a2a663ca72988de9f95eaebc4153055d90157a7e7aa06989ef2d1078d95e0758dc8d3f4ccafa8aba2069f4fe5b0d))
(b 99
(k 0x91c14ea8caba9ca4a8aa9410cf66683e52a7e8a8de77cb4d32bc4b59a579a68aa7e34d513794ef1)
(b 183
(b 81
(k 0x3d53f0de4293e549e23e9064babcc11ea99ada499caa9a363da8654c1d2520a929ca7ca73231c263a3a7ba0aef)
(k 0x23adc4ba46c1041add4a57927370f191a2a66c944b91e3d8ee7b90515ef10a89aeb2489ee52c34c6a9))
(b 108
k0
(b 197
(b 85
(k 0x4451b4152327446e0a7ba2263d44ef11b2befea9882c8d1b45cf7b493e88cb4839ee82a3af310729a6f15)
(k 0x256b750d631ed3f16e95a027cb340eb0166a7ead847b349b3de0e81a4a8accc839ca8aa067cc8cef))
(k 0x2930f544f33dd3121e7bc9443de283a232d14929a4b15)))))))),
(b 111
(b 85
(b 117
(k 0x28c4d44c91334b70712b96e394fe488de9b)
(k 0x9eb7c294f14d88bcd51531d193555129d251d1fa4d519444fd2749f6f841e6b3d4449ac641fd364f81b45a6b49789d4525fa3082da6c9f20d4a5d8df13))
(b 92
(k 0x912962e73b54999fa70889a46230d1220df3d4b4ae0f93f66a5344d4adf036277275154343cae277075b54a73bc4a3a3e87a2e789de729f27ea071d)
(b 141
(k 0x9b09b4890a3b906530913f8f24a90a41ae49309799aa414a7f4d9064456916d2120d2f13)
(b 155
(k 0x12d89a0e8ab7c839eaf124c2ec7a8396e549270d)
(k 0x5b53d4b5134443b8d2499070d454c71334d9065192e244975b92645c6b2451d15135a3ab93c49340e6a710535469218552508a531e260ae78a6c8528c8325ca931cea266751c5138e92719)))))
(b 183
(b 123
(k 0x4551322c5f1eaef18e9526c4294a7ba4a8e9253d5114758ecd)
(k 0x24a631c47d1944d9167a87b89a76a528e99aa449a4a1e33f3c94e0755298d2a1caf72a46b1c47d66adcef0a3aa51d1f4ea28c7b435072a4ef37d133354abb))
(b 119
(k 0x40c6322c91494e71f444e0a3ea6a299523350141c9508b4ac164a1530728ccd0694a94683a2cef86a9420a9783a4a2fa3a4a9ce4f9dec111e5189ab35071eaa3304fa7392a4f952b9)
(b 103
(k 0x43449c8b2fd4a22d824d9270731c5f1aaef40c1ee22608fa8e98e4451d434c745b34a3)
(b 95
(k 0xc2a95ba94793dd0307d7bb34ef28c5f1365b946474fa25507435ce434954f5114b5aab9)
(b 79
(k 0x519cf6d2550531d1d096ae4c193aa27b9ce25a953bc7928dab591f425ab931d25444c93de4e0f14dae47530493b1d053e9ce0ae9539cf71f4a33bdab49)
(k 0xd55b982739be829e212b2d48505334c726b0d5286b2fcc71f41f59a5f9def739c1f5365491677a264a845874790d20e8fe95225075b91ea51154ba0a45d354159a739de6ab069263)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : (((ClosedState 279 (0x60050100080000000000000000000000000000, 0x40000000000000000000000000004021825a00c2010000000000000000000000000000) ∧
(ClosedState 279 (0x2040040120002000000000000000000000000000, 0x40000000000000000000000000000080823a88ca080000000000000000000000000000) ∧
ClosedState 279 (0x2040048100002000000000000000000000000000, 0x40000000000000000000000000000008821a08c2080000000000000000000000000000))) ∧
((ClosedState 279 (0x460040100080000000000000000000000000000, 0x40000000000000000000000000004020825b00c2000000000000000000000000000000) ∧
ClosedState 279 (0x840040300080000000000000000000000000000, 0x40000000000000000000000000000822a21a00c2000000000000000000000000000000)) ∧
(ClosedState 279 (0x40040300080000000000000000000000000000, 0x4000000000000000000000000000082aa21a00c2000000000000000000000000000000) ∧
ClosedState 279 (0x8002040040108002000000000000000000000000000, 0x40000000000000000000000000000000821a88c2080000000000000000000000000000)))) ∧
(((ClosedState 279 (0x240040900080000000000000000000000000000, 0x40000000000000000000000000000020a21a00c2000000000000000000000000000000) ∧
ClosedState 279 (0x40640100002000000000000000000000000000, 0x40000000000000000000000000000028829a08c2080000000000000000000000000000)) ∧
(ClosedState 279 (0x200048040100080000000000000000000000000000, 0x40000000000000000000000000020022a21a0ae2000000000000000000000000000000) ∧
ClosedState 279 (0x240840100080000000000000000000000000000, 0x40000000000000000000000000000020a21a08c2800000000000000000000000000000))) ∧
((ClosedState 279 (0x840640100002000000000000000000000000000, 0x40000000000000000000000000000020829a08c2080000000000000000000000000000) ∧
ClosedState 279 (0x204004010800a000000000000000000000000000, 0x40000000000000000000000000080200821a88c2080000000000000000000000000000)) ∧
(ClosedState 279 (0x2040240900002000000000000000000000000000, 0x40000000000000000000000000000008821a00c20a0000000000000000000000000000) ∧
ClosedState 279 (0x160050100080000000000000000000000000000, 0x40000000000000000000000000004020825a00c2010000000000000000000000000000))))) :=
⟨⟨⟨(b 147
(b 116
(b 169
(k 0x25a7ea4e8fa0e3951f2c72f49d3741e16650af3ed27859fa21c7b326275321679859c1c6955d2744df72b)
(b 176
(k 0x1f6b3214a54850749c0caa14290e28843cad4a7da4e7ec545460612b3919cb37da0a90a12e5)
(k 0x10350b9d3f264b3424849f6a19669aa0a93aa71314a93aa2a18ca9f859e5aed0654292af349cf74c93f59c1c48dce5993279842a64a52562a0da7f1ec8710a96966a4cac4299612fd)))
(b 165
(b 188
(b 175
(k 0x948c66704cc0eba31a5a94a150d03e98e2ea50938b902329226d9f694936b3)
(k 0x12a3ed1539031a56729e9930f1b44c94273ac72109749946548fe0db0f25c49d264bd9ca22cf3950d0b4f5214d50d146b33b93d4862f1b135635a1484db319da244813b67a087b3c6e532d))
(b 182
(b 98
(k 0x2a71b36c5491b425213fcda4dd0cfb)
(b 89
(k 0x2c696a3639d2481285291298d8da839b709)
(k 0x2133346d3b4953149c24ef27da532d0ffa1a12998a31ec93166a949ca24d86da6d3141c7b20ea9236729e6a5a42a9a8cc7470512a49b9989b264936d91b30c848fb432454735)))
(b 212
(k 0x4e4e54150d3f527135929f696c3d211265a547519369887f9b47d2649b21d2f1b)
(k 0x28e4dc1e6626a9343d0b46c9730ca367043e16a930ef66527610b434cc9da8699cd61e4b82a5464adac50ca951d1c978d817cb33da8cfb36d330fe3192e42aa61677))))
(b 130
(b 169
(k 0x147431ed3141c873ed130c632a2e289074550a3baa442d467da26438da97)
(k 0x25412654c8d2a4bb9cb94d451a1e50e0e4b841d1542aa4a521e16ed1520ee3ea1546289264b8e243bcc4d52f41d528ba4e25e261ca95244a121c9349cb925c9d26646fb))
(b 95
(b 169
(k 0x2570f44d1b2629a87e7d95a26c7b44d2f1f1e64b8c64e8ce25c7d46d2a22ef34145b42967490656da0e8ba9a215171dd5e98842d2f5350df72d)
(b 163
(k 0x968fa8520e3e83ec1d034250f42a7b3553495)
(k 0x4fe4e6342551264b30778da12e7015e8596966a6b9e12a8aaefd21696a429a887cb50b84bb420f3fae83f4f535879498492e42d4348cb30c332a6a4ca865cc3e5afb)))
(b 88
(b 169
(k 0xfb1349d071b42547d3190b170515195a8b89ea93054d5174287b1b52f1f15e89a16a69e68b94342df72d)
(k 0x27f0f47d2742c4ce6a828a385bb49726aa1a2e85a269392e44d358aa1250d0745c9742e5afb20e3e92e0854cc1c639aa1ef3))
(b 186
(k 0x136b32147b0b3408fa18c851447b3ba8c2e8da4dab43b6a27284551aff4f52d7d93a970728fa811ec31a46952e5464690a0cac314436c8d2626afb3fcf34d84dcace542d2344c1ec6d46bed2e69)
(k 0x15f1342c5350e8989b6dbf51511b9a8b3cd5438388589bcd232122a3535661e548a925d4385859a170f2652791bec4687a8daa6328a23b8a9564852661eed)))))))
(b 117
(b 169
(b 175
(b 182
(k 0xaf4dbad474446d07f5495a287114da06e31860e6e35468689a8cfb)
(k 0xeb44aa474a8c851335495a6526c3eed6758b5bee3e186a326c9aabc89a39dc4d90a978c39aa5228ce926e8e0fc79224a5214914a41cd464dabe232b))
(b 182
(k 0x1372928c9d2248347c1465b31a37032528f95696b44c90a1c6d465494346db6898525363f94699c6d3971c44fb)
(b 167
(k 0x26e3e491b4c9)
(k 0x6397c0d291fa52c4431a824488da26666291142dcb210a58da260af79cb42bde71b2945b326662a268ccdca1b48707794a229b7ecd43f4da7587598d354b5a215e89394fd889932b))))
(b 99
(b 100
(k 0x1518bbdc50ce38b88bd0dd6899ca21dfa95c244d51b729fb03129215ee34851c5ce34fcaf8892220e814448524443c250f9abcc3f4de8891241922fb)
(k 0xe93f9544250a8306f7b9fa799b4254e2899f67490a444f33ed0936ab4286f73a62e969d6729f650cfb3dd2340ceb07f1de2e95ba612a3))
(b 176
(k 0x1f67f48509284e339454dee719caad07748e12528ba89a0672a8ceb1929aa220ef0945d034450d75828e123bcd503435ee272e54252d45df6a9)
(b 108
k0
(b 78
(b 197
(k 0x1e6953f5431b4fb4251330c3ae1272a0e819f689a8c45e1272a067188ba45ee1fb3f41c518de528d244c6d097989fb95094b5f69b)
(k 0x1093de86919f62ea56a98a536a26a31f67b8913acf788875cac4252241a5b171a4c69b))
(k 0x748e46941ad46107bc5d0a3491241a6cc91443dce92882a999fa52936a98ca87))))))
(b 167
(b 97
(b 53
(b 98
(k 0x1171ce68c5521226ff0e53283a5b90e484e55495f0b106508fa64832a34c72bd6e1c487194db27)
(b 154
(k 0x871c416f03aea0aaaa427fa2a5b3dc5949e8a95e7d05bce5218193263a9257a2a92a841a5524396a499d2c9)
(k 0x484c94fd2d3cc49e4662c5c909928b9321334f45e5a890b721cf787932939268abf4ff069408e27ba063291a246694990e0c56ebb)))
(b 209
(k 0x1cac94955926a7e9ee64850dacc93a49b7298c22e8336a263e9522bd220db0b44d927ba5c17d2e1ed323590257a0e0caa11f5434fdca12e652bc7b1f43fa643ea1dfab7)
(b 222
(k 0x117618d2749526342c498f643952c50c93f8ee2890ea88d28ac8c1ec894c8c20ca43c3dfa929c610f0b43cfd72adc8b9ca7f840e42b72a61697)
(b 40
(k 0x970c57ea468f92e89a4a6914348e1e4bbdd3f0635a92e439264cb244392e85a9e928a20defd2ee7eb7)
(k 0x24f635bc2ce90a121c8c7d091b964e92a0ea19232dca98fa1e510e57f9fa1961e81832adc87174a985d4c6490e3290638a3f3f1226299317)))))
(b 82
(b 98
(k 0xa1c8d132862a6ff50dd21e936958da6da471f59c0fd1a3e9ee63a5a4199317034a36861687a47ce55483e96c694b4f70b)
(b 182
(k 0x1ed66a330cff26ca91321ef09244c959c8d0b07b50d512cd46499fec518e2069353d3f1475359a267f851a64ff2a68711)
(b 188
(k 0x30d76548c30f3f45ae1ea78b39f953091ce929524c834aa49b598113098facd4342dc6e5)
(b 176
(k 0xf7092ece52d49d23487034cd5ca308f65d8de4698ab3aa513)
(k 0x27f112cd152869aaaf133fc1eea940d2b9da224c9fa4d85da8c9b3dc96aa509a1a270f0a944d7684a22448a24193649834a8d131666392654945773d828d873b26ca9145cb1f)))))
(b 113
(k 0x69139ecad244990d284a2a64912a9031c24e212b1eb947b3f91207b28c3c269863d952e544cd2a305b7295a349761ef231ec693091293)
(b 129
(b 99
(k 0x111799b42de928f9ee88c24a11f4379fa5d82eadc9e4b8872d0b65b9ca12d5b8fd2f15)
(k 0x2125144c871095192e389224da4272cd441831c25175191a5b9260fa3196f094bc9ca115d42626728ca969fae711345d46468ca5092d4252f0b))
(b 85
(k 0x4548ed1234af52467614ed176328a28aa2e4b9e672cf4f71468a95272a2e8592e2d6a325e4e32c3444d1779a7e96a4e4b8a32dc8947cad25e12e3)
(k 0xa1454e51430d43d3f26425ce545e429ca7ee3117719ee86cb49f838d6e7184a2a369421cb15424e3738154a2a91c54349ce345e5a8d))))))
(b 182
(b 163
(k 0x9713457aa450cda1fa652d0faa19eeb19fa9698735292529c6237294b49d7ba06ff)
(b 171
(k 0xe50939d8e2718817b99275c9c8d8da99a6a89c2c4a4b68d9925da4671a6418c3746cbb55a3e489927bacca9a667b9924ba264a4e332636ff)
(k 0xc98a90a96aa2302a8b2335396524bbfccb4c5053a4f7031b251b544972edfe7481dc7e9925cff275ef21)))
(b 155
(k 0x52c6cff3f4395ee7ea7f2938d03024eb3032fa424b94aa111b7ba42a89fe5448d81aec0b787c0e9a759ee9688da46f790a2a8111b9996e72a0a75821dcab72adfaaf)
(k 0xe593c84fd4a4e908946bfc7d2cc7e898a6ae31fa95bad2d7fa46d10972cdd27eaa29a9d647cb7175673f4eb858e942ceb46dff03)))))),
⟨(b 155
(b 111
(b 108
(k 0x1b477107308ee933fc3d0ee8b1d421a7d1fd869f06f309fe39899c6cff3ba5c4ccee918de25f3334c7718516e513e3ba264dcf944d073f92e126c33fd211ccdef1)
(b 171
(k 0x10d20c9792d3fd1b448238b43d1d4bd20e97a2cdf3330c4ce5a6f898c3d2d46c6fa6837c3dfefd0de2770f458ee8db94446768ca5a379caf1)
(b 180
(b 98
(k 0x10695be5331ccab9e2999dc8b20e8a9a67c8fed7)
(b 92
(k 0x7f789f2831dcff3f443cfe7ca8e6da6a8ab0cd70a5979be78912378ef33)
(k 0x451bc8103d28d063fa948534cd7284b7224fd4cc228de3e9e23f87a6b8ee2691211b11c1d37ccca30f44d224b4bc5069f)))
(b 81
(b 92
(k 0x14379c1d053e4fd105aaa667ea5a90a3241e1b3b2567e9e28c92e730a6bcde2728da7c834b0ce51646d20c551de670f)
(k 0x107788da7c9a67ea8cb52dd3306b93646418e65ba5c7e899c3d011e2fd3e5869f))
(k 0x4bc045182a67f87cad164bbc51b1e216aa524d3325cda295862327f3fd010a57c9e2709fe4145cdcfd)))))
(b 87
(b 171
(b 178
(k 0x2c32d28446e821cb5116c17a2511598ce4292a4cde35905b682869fcb6379e225f2d416a2222f11d44cdca3bacd1349)
(b 134
(k 0x5122c4523c6f1b4774fd2720c893c4e5)
(k 0x46e5a5b22575414a6a8296a3682ce44cd66789cb5107f619ca788284df4d0de498363a9136d3c52d99cec7285b667595987ede542a891b18672a670d5454da0a3247)))
(b 161
(k 0x4b61ee5405134442434982a22898a9a27214461ec725617da8a0a90c8ccf3f51315191a430fa49430d0fea4a6e898dea09525199e11199cdc4dd33aca92909d4a944e1f19)
(b 181
(k 0x4c4598ca5087cd65214b5314bd529ca36f74dd1313b3de661527344d4b19)
(b 166
(k 0x2260a7544d3929444566969429ca82f7266b6952918ca9ba26398fd4cd1b44d1319)
(k 0x11286c1cf714a72a1e96a26888a52261a809d4186a93da263a9128291b43d134040ea8f99bdd4adb25a2368998ea582a622a23a913498693318d51505ee8c81870d11d21b39d5131193a9cdfad3)))))
(b 103
(b 105
(k 0x6b3c422d0d54c548908aa4cf937a264496f19)
(k 0x1bcf1549126b0de54a1e26689434969bd4d25c43c9637bc5261fe262a99ec8e339e27f2f4b31b4999fa4b8773fd2d3c4673d891a670d3c5194b4de9335c0d15))
(b 79
(k 0x12659a5a69a241dc9653bc632750f19c89cc4c7548490a0e8da2749075789577cc6512c70a33aa94a9)
(k 0x11340cf129428cae266656382f5296f492a4f7087bc4f93a9a681821f13479f2c72dc6b21e0d783cec54cde21a2251a830f7884ce0f0f46df27534c2da759996d879ae59c0d1319)))))
(b 163
(b 111
(b 92
(b 154
(k 0x95c44eb6d4c444676879d2869fa97a0b4922e78c0ce3)
(b 124
(k 0x21ef145c21f194ede313184e30ea5285e435194d511298c271ccd031e28ca3a9aa06fd)
(b 178
(k 0xa79d51340d490dafd12f597128ea92526233311195a3283a666fa3af1)
(k 0x45c1d3c46d384db09128e22e92aea79e27e90744666f913b7ea268ea0297a222231345d0114d89cbd03222808ea5ec1e66d7))))
(b 120
(k 0xb716c7746ce5105729e2276e551b34a9)
(b 183
(k 0xfd45c44dd6979c654a3a5b4a56f92e12f7927ccd88ccc5b90651837a5ca327ccd2a9261d4a33e9520d6832a4b5a4cc6f1)
(k 0xa561d252d0e94f92e8d93a754742256e4e8f2488da245263a546214773c4e522e379ca8331c9c5b4f131d0d2987ea7c893a93320d1735e267188d9dc9f4d5527d))))
(b 95
(b 171
(k 0x1172f90a8d92a5e9174cd134851b23d345ecb408349c5d9e75a0a72c351913367a2e72a4ee3)
(k 0x33cdb04744e531aea27c8a9195494ebdc890dba4831ccd1308b7ba924194c41a8a948381ecee99c6d0745db672a268c9f2e3))
(b 103
(k 0x23aa4bd4640bd8a9f34d29a328ebdd131131fc9f24de27cb1c23d0a4988a9e3493e4e94751614d7a116f12a632a508b91c5f678ce45a5a8c9271ad197890b03)
(k 0xea5345bdc1d61a7b9f26da6224d6d4345362e63224f181ce488a2e8a98e7ca0640c4ed86879d288a86899f275789c719))))
(b 171
(b 111
(b 169
(b 161
(k 0x8924c1b15993a6296ba41fc799ea7426e96d4e32a6896d4e7b0f)
(k 0x18dfadf4d4eb224a31dc9736c9385adf277999d6979de89a37110b6c65c28da6607198cde29912e1aca729aa2211bb2cf51153569485354e4ef17))
(b 92
(k 0x21e4bc44df1bc97a223aa1aa688511dbf330df8798696bf45350a1875143e1a8c9c717038ea33388a5e82a5a7eb944ee4e4e8361bf194b505878f2f1)
(b 120
(k 0x6d3c51735cb7334a920c888de3f841cedbf3313b28d9a5b952e5)
(k 0x3a53941d11534df2228b8ee519e2729be0c32f394774cc691bef131c9c1d54f4ccfd11c639e84cd271725dc6968a306f4f874a0c8143d463c92e5524c9d0fe499864f98de319))))
(b 103
(b 87
(b 113
(k 0x3a5a6478ee678b724ccf30ccc0c27b3f9d2ef0309ed6e499d267b0c1fcf6788a68c8226db1136cf1436925b453444b6a246f3c6b30f)
(k 0x10a78a328b11c3956e7887890b4128e1e448853c53abd0de428da3fa5a1bc12cc2378fe47869121d32743ca916d9ca2286ccde2cf))
(b 75
(k 0x13abd24e8ba1e7e9cacf4b519018e4f0d2ba3237bc4670df4be66759615350d4cd398b893788b2c3c7f4b4f72741eeca88a6293a667c91e82ff0f61fe67c6d273a43db0cf934d26b3)
(k 0x2676d4f45e9ff4107b5e926418ef4d0f19c8634f6323388e4ccf11693b9e241986936789ec5d391271113954bc443dc22399e4e886cccfd46cf949d05fe5f)))
(b 87
(b 113
(k 0xcec31dce523c998c2729e3693bc24e2e7e9de78ce418519879de89)
(k 0xc7390a31162f4d3946f09c0e2e92f67a4ccc33944967808338cbe7a5339516750714e8c68d9336798672b8c5061e9c946748c6f1))
(b 95
(k 0x7b61a1a2fa4c1067b49b8c95)
(b 183
(k 0x1ecd6b32240eb449d49529cf51110c14d3a378eab2899c453d59512e3111a8aca31a429e9861af519c9d2f1)
(k 0x753d99e17a4c5f224f112a5e93330d9e7881d6835133d16045cea316199e9322d6653))))))
(b 92
(b 91
(k 0x142ff3c43f1e4730ef748e7131053c50d9d9fe1497fdb4c7435d239899d24f18794c74a1a0154643dbe999d42673b8394639a02e3)
(b 67
(k 0x38cd707309e3a3a8756fa5cc343c4ce0e7c9de719fe4de1e74a94749f2399ae28e1e618eaf1030b4e0e879fe7c8ff43dd2525691d52d38e66e5)
(k 0x491b42a4e321a047709991dca1b9c67d1c4729e252a265f21a2f8fa295225307e2390a96a0aaa8a6395c673101a8a1e0dd0f3a54a779f21d2ff728e637c7343de279)))
(b 120
(k 0x20cd244922cd1d436a8c21ea37890a489dc7f09d78aa4e3)
(b 169
(b 82
(k 0x25e4ee910f49d47749f2759def146ce345c3366e6196a8993e1ca7f1f453154475488baa67f3adc733)
(k 0x2dc1466941933395574bb348916c7f38c1ad060e94cca66b4287d3c8fe44835a0c691fc1550a3ca5c34a26269f))
(b 85
(k 0x10714c9f28c4993e51a242a60ee505b51a9220a3fd26863c9131d4832a632f1)
(k 0x3a4f935c813347753c4b93e3bccc28ce687a663c9524ba76f10e34b96e488a19b4e95192619c4114c891d66a27ce93e4971dccd1264f8ef33102669d24ebc63271)))))))),
(b 149
(b 171
(b 169
(k 0x87a667e818d62a32bd0f89cd51946cac8aaae4c69a90a83825d624b3947ea328d9caaa98d335784991e45bf58b2f2729fa5e9389eaa5218d831ac4c934e2612e8d3ad19254c9305073166717)
(b 134
(k 0x246c349d1b43d6d22a27715319228d899a1f234bd354e460c6ceb4d0e574a1e152898d843d26c546cc141ceb99cf424e3672a4e1bd739996f0d)
(b 183
(k 0x1ca37d644862e72a8224e6687861c5d414cd0a1333698b5915ea79ca9992ca30e551a666298c8da4699d04eb3d)
(b 190
(k 0x25d7b1bc74a668348c48a1a91c8495090ced239ea1a454af3150d9992a8b282b6883484e550462a76a09d7339e90f4ce1a5b52a63)
(k 0x7cc54256d69992e62c5c15a66b69864ce1aae9220c74d4ac8c18e428a837916c10564698d413a80c6b10da352a42a1f35)))))
(b 166
(k 0x4aa2521098bf4b71d11dab92a27b774c515909872322a9ca6211699a83234ee43272b29c820a99a5ce51be3a4b989823198aff)
(b 181
(b 123
(k 0xa09d4e943c893b46729448e3229ac2d053afd)
(k 0x2829ea1a8ba3a678e513b96a3afd33d332dcc4878a1d043b3951716c9accd138392a86c85091194856e84887cd49548d33285fa33d61295191d52182841a1e7eaba9eadd0d46e8289))
(b 156
(k 0x546631d2464a95e47663190d35799e186a38ca1f053b444d2a8e887cc51d485460e597cc58a4644ba6a298de4490a096b182cc55eff)
(b 123
k0
(b 136
(b 169
(k 0x31bf52b0aca8f198398a8922651962959ca50d7928f33244e545cc546d0583c841fb2ba889699839a2c7d06cb12455e55d1351ceb4652d163054cd1331)
(b 174
(b 187
(k 0x4f5330b193aa2489c49d044ade6a82a1a5498c2832b5ba6a979414f55b91a0a8b85148e668b)
(k 0x12a9ea671912a99922528c676a1351096a2cb68284aabc7b2c6329acc424eb71cd1235884a1a8999ad341))
(k 0xaf1698ba1249e428dc1535504ed54448d418ca128eac24b50d4745b2249523a4a9135198a6afd)))
(b 116
(k 0xaf04ae1e6da08a0c84ff43d624dc1c5b3140c38ebf66284a4690a1e2a3094645b0de8791258907311164d9fe8690658c860f33)
(k 0x7fc6571086bf4898ca3a8783acc719225fe45d4496822e3afd426324687ea34eb18dff31))))))))
(b 173
(b 169
(b 156
(k 0x10915d60a569fc652d4741466b979f284a56bcc850f113bc897a32637ea1e12eaf0a4abcc6a384a3b31)
(b 166
(k 0x8dc84c14c490a632b12b8ea4e60845d4d3f90a36fd)
(k 0x13128e5892221258abc3f517a1a3697a12b7a562c4fdb298e429e8246429891c98a729eaba90a2e73071379469895eb14483f6628baca8c98d82d3)))
(b 134
(b 156
(k 0xeea34241dd4649c5c7f29455d3b51a429b845a3c9797a129f93eef)
(k 0x60a46619524d83bd2ec13a87ea46c346c8926d2606f53cad6f1502c586379529d226363f8b1a2dde15d44bbcc345d0f9196f03))
(b 183
(b 166
(k 0x3f423b5762986489d258ce428f577e9de90a4e4196307061a4648daeca27aef30ea69083dbbc58986e3454c5a09531b)
(b 156
(k 0xfd063224a7ae9fb2f45d214251d)
(b 171
(k 0x1418da72755b4576728b986a095d2c54f2a6373d)
(b 181
(k 0xdefd4255d165276ba259123fb041932fae98ea7097d0dde7e871a763741)
(k 0x22431906c693ab495e18275275861c741909235a48330d3910997a72ef1fa3aa8321b289cd75175a53146d5720f414267ad3)))))
(b 190
(b 171
(k 0x11558a8230a471b43c41ed6a39d69caa697bbd21)
(k 0x8341d4143ca711779a428ea12287472de8315141bd91b4e48b2a5de7ea629190748e42f90e65390684897d5cef988a1bad1b41c22e86efa085965efd50d4754ca1c5d093ae42d3))
(b 166
k0
(b 197
(b 171
(k 0x11720c13a7b45a824890a58b0c2c4ea1632f41d4196a7242bbd0f)
(b 181
(k 0x1d4c310f83b12619fca703aa9f22989e6579122da1ea32d298a42aea132f08996838c6cef9e98f41)
(k 0x1093cc318b653a1244906778bcc1c58a6e57a62848911c47f7ed6e42d30b19098677a46879394852345d0f51877c850f45e5ee9)))
(b 136
(k 0x2c5092254d5252d22a96a1331077b062a8daae41d04849128b891bb58248d1741d1d20e6220f1545d3922682147bcc1d23424eb45ce917b8b9fa2da4697c5418dfa8babe428b)
(k 0x6f10957bcc89058bccc1484c62dd4e27aefa08909bc2bcdaa0876159e69d2241bd867f19261adca745c544554e988a79092291a2e121979faef459e6e9))))))))
(b 185
(b 134
(k 0xeac37ea9cf3075609264594e839523893691a7490a468a9fa04ea04db3116ca726d0f45666b7266479fe1472b4cc6d49c1269561b95fa41a12e9)
(b 169
(k 0x9898b510de908674c5224690a748d6af1d4c1)
(b 92
(k 0x4fe2675bcc9896e70a2afd39493a7a29d4d1646f28675ae653c8483305a672c1c3f56f61a7a4c4b14541be62af304a71dc939991e74846a9c267213a93ac12bc4bd07908999ed4f5169c044ae9af9)
(k 0x3ac50521699fa99a1a79a268da12242d3424fd75858c851b22a6295f33809c4f9))))
(b 125
(b 158
(k 0x3ba020778bb0dfe7ea0e1e67f9bc835b91f33099a4c8f8c9de50423cf654c660e9388ba252b03dcccc651a57214c5fe80b4c41e662db3341d174e5418c89ecbe4e186fd67a1a0defd225171ddff03)
(b 170
(b 203
(k 0x12390a1ad33e503121139f33304ecce2a06145c851520cc346da73543d4307527666618c3086a4ee73320e06cf)
(k 0x454485daa18b8c865e1073094b33224f950d2251a2c4ccde25f3330e06455d2cf1128b890cbd511bd3199bfc186a38aa060572145453574ff28da627c8b0af79a066f25a7991e9143e6735))
(k 0xfd0245029328d8672a1f03085619fae91165ba7a4bcfd41c3f51f4129e2a7785b844a3c691c47f20e8256c1da674841d1769a2c4ce5e2674f8da0e8bc64fd1417789322c6d99a2ecf81b84f9)))
(b 107
(b 158
(k 0x4293641b0e670720e84a1a24a90c1cfd2550d45b4c93077cf632075999df07116959aa1b03)
(b 170
(k 0xe3099c8c9128ea2266b73e4d3a0a2c266932dd86479624cc9338c30d1641adca3a092acf0c334e822192230cd3518479c50334d2b35)
(k 0x1c5864dc0c0c24dcce0eb73a4950a8c260e7e9d203aa2eda31cbe0608b45dc6b724d0333cefa0b84f9)))
(b 101
(b 203
(b 170
(k 0x4d4b70e2d340cf943cc30c16996281a867c886a6b2338d4399a2c24d865b8619d4612c62a9090609361c547123c77058cc5023b9b666cf)
(k 0x26cfd4350f0618da1e5b85f99c0c8681c49b90906b7839e61373349e068dbacf9))
(b 163
(k 0x405033ac4ce02819d65f1014b606579d6754949284ac04e145666b59cb3d)
(k 0x13375c853130444a622bc574b47590a2b073b4ef04a94c89908255a721608d7010af9eaba44a46146cf3ac75a558242889624911ac7518c31912eb48e5b03)))
(b 171
(k 0x1dee14c52311ca32bd4d08bb0cda57a1499a2eff063579a674a4a91a0295)
(k 0x14aa22d9e70717c077013bcfd9089897cef25512d324c262b180ba444899c1ce11a6a79fa99c064208383a3687ccde6af))))))))⟩⟩,
⟨⟨(b 112
(b 116
(b 176
(k 0x83a3499081bed1a4c8fb718b27b294af2540e68d2c89a408fb41c95329c6971277fa5220a81a42952ccc738c85218a51bc9125ce34341f692a1a1e83bfea287)
(k 0xff3ee42888f684c9c839364a99e1952e578e72948545433acd0d12f4d70aff1f41f9663e92e37d450efd))
(b 156
(b 179
(k 0x2135b8ba56b31f686a2a4493a57c9c5262a86a064f52b49cb37da430b1494ae4e989fa86a42a3a1eff)
(k 0x49d052650d454ff0957d90a82abc95a1a90a2e91097456568b95e12185a4e632ccff7db043fd597d87f9f663274545f67fa5c8585b2425293c25218ba5e7e9fe8793af7))
(k 0x304b28d8a39ed3a22953034ad43222958e217322c442ccad434d90654abc388989f683b04e320c953d992192973fc5d41d521c71158d434e95f0b)))
(b 147
(b 116
(b 202
(k 0x659795a4dbd4fd16420695294c2569eca9166294b32653d919e67f84aadf1f434a919509485ea0999dca50d7e9fca3a4693882c8d1549c9b7e84ac34ff414b37a99e87)
(b 72
(k 0x4ecf4235632d94264c35091277da627a9fa99a0eff08aa84c92fa1484b1e8fa96a9a7652cf558d5307da86728a9fe43174bd858ff42d5348d07999fa95)
(k 0x4accca926c41aa6b18922549759d923f8f48713b3d9ea27b03455254cd2185812aa1309927b2343261687a994509)))
(b 111
(k 0x11b4cc8542c4a9fe42bd53b10361a124cdfe869369109b529ea8584dccd0b7fb0449a664f4f340c81c345189a38a7e509514fd0649bfdea077518feff6189733d0d0b995bfca54dc7ca9)
(b 101
(b 186
(k 0x24d2b330837f85f24cd12cd2a144ff0947751bd47aa364aa6624af33fd033ed23289ec7f92a7da469b)
(k 0x5da5290a1e93a0ef74fc99b246ca56799fa82a0668c54fb48c3d87ac84fb4c52949582919930b))
(b 96
(b 181
(k 0x266834ed1b3f52322e8592e52a369990a54a1283a0a79a06c9)
(k 0x954cc912cc7b48c1eb6352df71f2a432a46c94ec1468dbdc515988dbdd0742992266f75648da3e999066498c9ca6618e929da152b03))
(k 0xb31ed0b2a4c30877ba7e7d89face3ef53253b0c57ba3e4793634906648834ecf73250b4acccfd0a323df64887fa3ca546d82419925492a9d97b54c832453b4fd653ed091334ab260689)))))
(b 117
(b 156
(b 169
(k 0xaf82c250349c18e1697a7e8293a44c84c515e90a1b1101ea5e4e2a73752d3f13dbdc15438fa56fb)
(b 134
(k 0x47e7ea8b65113f4a13dc2be1a90a9a28e7f030834fd050f6e66388f9952b4fc8947bec5ad23829ee869fa93a1629af747c832262e88a5709)
(k 0x10f033ec4262e889067da8c4262e889517da5c242a13254d819a26c91e888a6c852b8488303d4bb24c70653fa3df70b07dc85255298e81891a948931cfb2be1299)))
(b 131
(k 0x20ee742d433f4a313428c9a3f90e5a91f232f4292f78da6623f3345ce20f388a1282c6cfd3dd075ea464aca33f4f721caf48dce9b147244bd84a3e8291e8b99242616559eef5)
(b 111
(b 186
(k 0x13f4cd1730cf50a926e7ef3424285234d9529f9eafb04d16dea9993f54a1205b4b8e234a8f2b4fd433d536ff)
(k 0x1ff11263172a50743d270ab6793693a2e5ec6d3b0ee919ea1e9070b1ce798a4b9dfe2a31746c3fe2e41aa293a1749286069d93f2167e97b0d215451369fbfe2333))
(b 101
(k 0x26c7126450bfcfb0ff4787fbeca1344d97a8ff2451b344a14d9871f33d23206284fb7aa470b)
(b 91
(k 0x39c5d2644d30c9fa1a4aa6ca933c4d66623ef59fa2e84bfc135922e860bd465324ab2451e1dc8f12e3bb25530b)
(k 0x2233f4bd0b47c4449b9fc6d170ff8fa5e284974c5358b9ce8d88bcd50d494e746d1f9fbd45489aa3ca926ef606498c4eff1c50b46ca98b93539cc30be8fa6ca933e7f33))))))
(b 167
(b 82
(b 156
(b 98
(k 0x1ee609062dc5d4b08d32a863e9524cc7c534fa7f8b69199337117a8af69ba969182dd74c91f43d31ea727)
(b 134
(k 0x146f7244af30483)
(b 182
(k 0x1f55150c99049c26d662acca9)
(k 0x51c2d1f48c3e9524492a489064e891acd273fd2639192b3a469fa6e7a9fe11f4b28c9320d09938b324cd128c55104838f9441238fc253b4fca959849944f57f8819a24cd3ca95fd3b85a867f))))
(b 176
(k 0x23e9354c9550c27b7b485398fa568ba9249a96b3bd447ea24798264c8c1fe22a595ea1aa68bacea9)
(k 0x7aa46819fc88a2e7a9ee64a4c25cc357a861fc28cfa4babd211b24ba74456c6b59fe937a84cabd25194a938e471f)))
(b 97
(b 116
(b 202
(k 0xf72f14413586418ca2ea1cad47c26d0e3283d0a4654c9c67f)
(b 72
(k 0x22a7d20483034a8506919fa3e8fe61aa6438fc85b1ea9a3e939fb4d24e3ea6e83a1e7e99367)
(k 0xfa971bcad1749b24c830a47b1fc87030cde4614b252649320e3ea6a1e81850a648785821e172741d0f40d1fa98456c641c2ece51)))
(b 156
(k 0x2a944fed12641958e57a44a519e34309484c659a064ebdc21c7f4b932819264e91257a0c18cff4b9664c926c9)
(k 0x3249d2bc913dc27e7f7ac0c4ad03499123453aa983f96c8324cad2f4a957c7c296937a8af24c7b2263e5485aa249d48c932a5930b)))
(b 116
(k 0x2176354cc512ec91fd090a4a112748d0b2650343d1fb1a1249c9964874cdd0324c7d2654251132868b6649c65099448d0e4c8b25481e8aaa5244a9284fe569373f)
(b 156
(k 0x7d448c73d0cf9ca4f0d50c419a2a526411e973192668890a2a7f4cb1c1530d31a7a93a0649912444932268a11f1f4462ab3)
(k 0x2cdeb3f4ed1711e4c9924b9524da1a52a242863e8192320d1185992931092094a8a97a3e95271a062a616af)))))
(b 182
(b 171
(b 130
(k 0x169859665ebd430cff3324ca9)
(k 0x26b33515294e49495eff314a3a3e99a761072774a6b3f0b349956858a3c9d0b5add28fc2449dd28f94724d337b9229da841274755841a4c975e92293841af4ab2a6171b))
(k 0x525394845595f0932c989c6262ab485394a51b28486996c98a9493a50b244c984bd5071a285a3e04396db34957a424493aff03ed251f418b4c55294ec9147d5e4ebcc5347f4c52324d378493af7))
(b 171
(b 116
(k 0xb3bd50b4a4871ce859d2a111f99a16c9424fd07f9b97a0f4871ec617ea0a8fa4f3f)
(k 0x23693244e911e48c2d533f425e937a9d2a9a0a486169aa1e51d49145534d666ab04d4ff337a9d204d3fd343d174a924d8f85b2427f377aa8e53616a5a6a2ab359998b1f))
(b 156
(k 0x2933985b65273fc1ff29a6a4f09)
(k 0x94a2aff3f4c92249d0d97a93b1f23e649154c53947d2910eaf275ea7ec2cf70877a84cdea949fa43bfc54dff0b48ccf6c890bd4a4ad2948f75095f333f4194877acfdce3d52347e12b7)))))))),
(b 166
(b 132
(b 100
(b 189
(k 0x2446913c48932931b4379228928c226695291a488a38fd2338b2c2ce8a9c8e62921f484a74d5514452d1bd2252d237d9d43ed66888a2a1496a42848fc3a13d728fce27f)
(b 196
(k 0x37c0485444ff2e454e0e80a22f70ea65acea99511648f1dc6148962608609c4ff35)
(k 0x1fcd5053dc06f82a5abcc6c9541d5f3aac47f05268f058d87547d450eaf7919fee526a91a0a379728f94e888224d23fcd62709)))
(b 94
(b 91
(k 0x25a28a8c28e4a95aa6858811be5a6929c91)
(k 0x42d2d2c4fb3fc05158a8cea3fa666d8f6658348750b4cc711ecb118ce448d25424b1bda666d8e27707551926859964182c54675af9222666520c6d1d5b7271ee498ea2469954d5f3f922e5))
(b 112
(k 0x24e7b06f3a91a49527052e4b0b5bc1d1b395324ac28a0288a4e750c5462dd2d4d512710b31746f3a83aa14832ec894454677)
(b 104
(k 0x9cc247b2949a8fe892021d4891bc6349c5336e4a3f8318a63791280d2612888692445344cf70b4cd63e7b85264b013ed119691b829d57677)
(b 96
(b 154
(k 0xf4f54cd2b1d51b3fc48e0a94a6a1fef5414ff1f166f7)
(k 0x12d34a2261194991d41769996a3e99a36771663aa6a41922893dc3ed4a369120c6670a59a4f55ba22a70a59a616225ea8daccc2069a4acc63224951fcef25))
(k 0x92c2d3320a4a984538f60bb3949d4a4cdca44a0c0da2099d4a488f64c8951b4811ed1247c4c93714592a647b2354dca7f))))))
(b 167
(b 189
(b 193
(k 0x1eb3d48c4936c4349c25d6e31ac4c326cb59eaa5901919365da7677)
(b 199
(k 0x1637d2453b4142c6aa3aa64b32aa5b89e9192218e0a5998d41489a177d4d4eb490899dc654889e588c6c1)
(k 0x9509174c7c4f52ac114b9e8e62f2be99c7d2550531d2426e9fd953b5ba7aafa3f2127e5bab21235f5667a948c0cd5594a51fa5882cf53f49d0b4a692ff)))
(b 193
(k 0x9ba94e920a87a3237a9e9dac4f548c3d66e2dd3b3d5233aaed0b095d26d6ad91aaaa6a4ca16919eb09)
(b 197
(k 0x3ba13374850743d271769ca9e829495e4bb49dfe7287acdc4a8de7ad24b984cac84aae9c8b713694c1c774f5cb234644f6a24da7293837b0569234b75561313)
(k 0xaac85492e4c549c5563e95a6e25d7262cf41636546ca44dd6e9da3e4ad3954d3b23e9cc8e7a12babc250f4fd534e54f3953b42c5da12126675d4957292f23a4c1519))))
(b 117
(b 197
(b 104
(k 0x14925d4f0c39c9363bbf495a23090a4b0c9b254eab1)
(k 0x1028926c99aa6af424449ca559024c91e8495e12a532bd367f2264787eca5365aa12cb0833f8654795e3b8224db233d52e2d2474246d4941c47e4ba553691))
(b 187
(k 0xf74249904a8fe723787bca4cb2252e5394c849eebea9a9ea043784baac831d495828f29eabc5f5eeaa912a68fd225233949b82a7a2546d26ca31e4892364a91)
(k 0x49d1347c224e591c1418e92949095189b53ca3235232528e949574ed0712287a4685d250992a3eb489dc94abc24b141c58a4a4d8af84a474982cacf7)))
(b 112
(b 197
(k 0x26689c1c20eb734ce5388ee47a27532bc187073a844c4d3b4cc6d34cfd26eee07b4aa0e479d4c1a99bc4acea4d8f70f69da567e976750e55fa9841a3caf1647730626a3)
(b 187
(k 0xb78285b9c68eafa228095e5d1055b95f0b0a78283ba0e8e96a024b9bc44d063e9ee14f054450b57c89c04eaa3)
(k 0x1474a43a9468591b2d147404a73a96e85830ca2809d4b74ac943a976839365b92e051519d4892dd2a071379d4b725d5f05)))
(b 187
(b 189
(k 0x9b3a94c8910c79314629b63a96f0b0b54aa0e3a8ee91029c151227861a44bb08c833a8f2a3)
(k 0x1eb3754d234cd130bb51936489d4b71336d81de46adbf4bb3abdca48760a3178ba378e34944844a54a33f4eb05))
(k 0x10909bce52a13951a368918d0b1d565a4a0f055452944c2dd3b83aca075b2a450b515514a97612a831c49b294a32dc5196648a4c28e72599223c9d69325))))))
(b 136
(b 112
(b 167
(b 81
(k 0x1050a4a275150e1f35051a9cb53d49428e02539364146f0fc794a89946c844a94643a7a1bd3623f3d2cd1aff)
(k 0x264eb21d051343f2341bd464a91a3c8c62349b44d2ec1202878c6f7065265023d8f22649519ce51e47d43849c8628a5c72a1c6d1ed1ab7))
(b 104
(k 0x232909d4ed434eb080d6d213abfc6090a4a8f64490e0ee43c3c58e03352032149cea9f9d70514387a02063b2ab675cd497405298da16f7)
(k 0x4344b4ea5b9d63adee0de84bb67e7fa1c908eb485fa26a631bd297fa1686827b04eb2241c576408c6758288f8df535a50f49c630f6adbad0b7ba540eaff304de3c96e4d92e26c3796e973ae0aaf)))
(b 152
(k 0x89bed050da4da5e3da6689c04266b744e5a5950d7d953504e982c3c21c551746d24c7b8089b25c7b315ef1b13790a5a939334ac6d3ed0d1ece98787b2d4ad26cfb25e2626c9731636ff)
(b 167
(b 175
(k 0x27aa4b05413ad2d1499fa4ea89d68fc148d10513e92469d6a714649513a492e3a54348e5a75882d254344e3e77)
(b 193
(k 0x24d213f4ad26c972348705dc3ce948d464d9fa5a9014b9dc123519d61e26a7543cb57e90e7f92e27b2147c97594cb18e4a95)
(k 0x3f50d414f70ea5ba827e9ef512469ca4e85a3e8788724cf7105a4a6c8d1f6a2e525c8f9fa2a2fd829513f4997ba7a898f747c4d6273f1264b2123e92a0a4baa24ad1325d250975dc7ceeff)))
(k 0x3de42929b4e53f5051573f1377ba269290f1b2368c95e7fa2644d767ea7e92cb4958b6485252ddfa858fd46e1a46cbb514e55460a2569321c774fc5117c4162241956a3849d6a7))))
(b 152
k0
(b 154
(b 116
(b 112
(k 0x970195f68d4b8f611aff4950f0b3dccd)
(b 132
(k 0x7bc852507f7a9f684c7d0521c127097da7e839ee43c8d27)
(k 0x5f245eb3f3dd053f50b13f7aa0a83a1285a9c42d3f828fa8491a629ee0ea691ec8321d4e7f87fd8c85c252920a91a1a7fa4e83a3eb2cfd2afb)))
(k 0x149928eaa72e4ff2c49981371f56ae4872ae1a828ff6696294abcf72464d9ea8484da3e7542c9720cf57d824e6659a4e43a3e8cbdc83245093d59acb))
(b 175
(b 146
(k 0xe94953512960aaa929d2fb3fd2d3acab)
(k 0x1bd332550d282949d6b9414ab038a9d3628a4ea38ca44a661c48729c992556255adca3a0286a66162af29e56939d617282d24ab494c14b493bae7e297014fcb74152b49df6e9))
(k 0x18dd2fb2bc51891184896d9f67e84dbf55eb90a39f84cbec955b8404de94a8c794ccb75791eb1))))))⟩,
⟨(b 159
(b 169
(k 0x5996f0b45c15ed345d293a4df053ac1263ac04b75998a779ca8bb34911292ecc569966e108fb952e66a0e87a2a77a1652a2e7088d2bc519365991e7525c235a6728f63e9061547d4badd62fb)
(b 142
(b 113
(b 131
(k 0x2a91ead0bb438d21f4ea7b956a32940c2758b91284846dee617a872bdcab9994a930f7298de5591a1ee538df09439333e4ea9b)
(k 0x1ea753dccd4ee2e611333aa24e53eca51263aa5291a2a4544569e99a24bb889f6f9))
(b 85
(b 197
(k 0x1ea889f6f94541474388986918a325df6d3099c5dee83aa28fa467ca2a8483da8cad424974de2212f2d455f6cb)
(k 0x852bd152ec2cb2d455a67cbec14988a1e2a989f69e8576228712efb524851be5a1c2f73ecaec450148e32cb))
(b 183
(k 0x244fb21c7d98699b4d05099a6d2d23cea4b9114cc914ed2d4550ecb126659a6246bfa669b23c99a4cea277053d517444f74050e71)
(k 0xeb152448947c12e7f328b1444bb3abe430d464da464b848a6c7b8092325df6d30e591a22849518ba3e7ca02969f622e88a6ca33a90745ce548cef4550ecb))))
(b 154
(b 167
(b 181
(k 0x7538c8cef50c25e467d3a4b716ecf05b9d50268c2c26d6e49806e46932dc7ca6c5bac4eab3)
(k 0x5251f464539660758fc8cb72c497a8c152123e6796694996f70cb47e7277a329083ac8df216eb15245b962753461735))
(k 0x2cccd8ac2421d1559aa298a52b499ef74f4b143421e1238a1a58a326794908d9d5265b962b3155192bccf66c143bc5d48e6aa2a0a1a27b20c878a9095b853a248708aa9d0e4ba0ab72bd630b))
(b 166
(b 113
(k 0x9a9dc4561a5b9367da9c6f29e8496e998e23f89a9d50911217a1232984f745526213353dd153ed36cd13644a02136fb4448aa1680cd4eab1)
(b 176
(k 0x5ba6695a9cbb4242665da4cc2266ab434f72ec754551ecd1ee2a6754ce6a8a828a9d6eb1)
(k 0x16353334db3d523455094cc9da56424f54051b4551166a1a2edf6444bb29c851bd014cd62710fb2c5119b8ea3894e91a6719)))
(b 136
(k 0x43c551c4a125c83907454fa90a1e809f682b8509286378bb042c16363c9d6999f7353888790b11404fab129c46d4e4ba568482151b98cd5213ec28622267355250a51c55630b)
(b 160
(k 0x166cb36c42ca536c7f26ce94094e57a2afb42420a88a1647c2596216ab4497657b341ecbb47c75454894795e414cb454af2253656b84445f622b1113b9aa251f3dc8f859c2b1)
(k 0x2249a86dc150d4d566a72bc91)))))))
(b 165
(b 142
(b 100
(k 0x3f4f51173f66a4ba0a1fa3590351426223f6027a9c4e10ea94a5aa48e64388714ca55087f454877d835a8c0e6f5caa1e12b3)
(b 98
(k 0x42cf28a8fa7d90e7b1198da66839f68a870c6e4e1f7534cc55456166d)
(b 104
(k 0x3ea368494c7134d271b43fa2a94ab67ca1655a4efd0929a59a0b38a8ce93b350e38a94284d224e31454c6558ce3b8d31dc6b1a735214fa3f8e27b)
(b 96
(k 0x10d4b4854244654a50aa296a6a3a9333364e5598c1d4874254e71087998fe3c9424890a7d0878a821e2a61424fb1ddea5291b494a53ec4a6a2e51353ec259ab3)
(k 0x42c1b616668de3d9ca912cca72968a956388ba3e96672885cd4a74459a8f)))))
(b 154
(b 167
(k 0x42448e12a8a6a5b937274540b6a72dea29186350c642851991a6a6696e7d12343a6a9b91e8fa52928b721e2ab3)
(k 0x90cd409b598bf0916d3546d072854e3ec5c8c891a4e71293190938496eb3828fa5086105ac928793a6a2128759a4c9123638a6e2ecd))
(b 166
(k 0x464634250b0ee51a123f9067491e4d536b92cc4cd2250a128594a57c7136d050a7309423ac2d2947848ccd0103dc8e923aacd36cd)
(b 160
(k 0xdf49285094842b48f26e6ab92ec22275409425391e3795a528fd4dbec0889c4ab094890b46527414bb3ec1567b858e311479662ccfb4db341ed421565298ca12ec379f43dacd1e1333dc6536e1)
(k 0x26ca121c3ea5c4b5468a90e90a046f1174d8fa8596a43ae421d278d96ea196a9a9664da42e1)))))
(b 167
(b 166
(b 116
(k 0x1a63ea5c8d2cc9b0939c4b349936a73fca5a763088d55d151f52e52936b1)
(b 179
(k 0x12e77234b94249b14e3ba4325166a79ea58a1715)
(k 0x1198a98d053fcb1115859fe74a0a42cff95a4e97125938ea8296658cec2463fb962a5da4a2ecb3294a747853acd3608fb5ba4a7405621fef51b4d32c49b4bc7c36962528f64b906619372d)))
(b 136
(b 193
(b 113
(k 0x264205623da8c144e13da4c0eb353ba6cb7)
(k 0x136759a9c4974644a92e7d12610335495055190e3f96e468811f52e16e8d48d3516d254caec1434d47b84a04b11d54609f154c8fd4a8384fa4ac54774152e63))
(b 181
(k 0x26c3e9c25b94e7b2545381fd44e92d8fae512641a3e4ca02919364696f090818f96e282813e91a53a5c132e98f8f64a90e4d82cc3fa1a8ca78892e038d0cf297264871ed6eb1)
(b 169
(k 0x3949705d9dd464b9371f11731a6aeb133112dc11ae938a224d92e0f29b12e38a347d1ed6eb1)
(b 175
(k 0x3aca72dc3ec4523046d0e3ea690675a93054342647d2356e53849bf5d63b8599f62335)
(k 0x21f1922272858c7c8d2225b9f48387cd43e9ca222bb0fa4c9364a906a4a228fc3c97049c8e3ee59ad450516e0993ac7d25071588754caba8d9a972216b74951982a2321)))))
(b 154
(k 0x22a9332d0b2c4217157aa766193625693a77154f4ff1bd2174a0c26e46579ea618ee4b9620c68f1dc7f25c1451e5894e837483f18c7120c69115919451725c257192ce2aa70977a9dd271f)
(b 160
(b 131
(k 0xda26a7d4554a25a7d255763da122eceea3044e4f3544434c550552a123ba3c294e2848de9b)
(k 0x22a7d51ac4951dc0ee7b8a9fe829861d51520d1e9292d1456b29d271274bd471158ba4eb03bcd51144c83425155185552c771751515d2da4e8ac4d1e4b51f44536db))
(k 0xe92dc5b9d3270832dc9931c549b06f5194a3ca2a8886f2656e3f91a4d926ff)))))
(k 0x4792efd1123195e4d8ea8bc14950975ba0259895adce9454d33be0a8ba6a20ae9454f942cb72ce22b1)))),
(b 113
(b 159
(k 0x7b1fc87a249f2741e6723989b0bcea4e8399de571841b44a2b5960448c7fb6a4a4694e9ac244cd16c5)
(b 79
(b 215
(k 0x254bd2348b2b47508d2c8fe4a9163a93413e951d8c63a8fe61224145163f8b23892a4f95c1a8764a862228b212a7b3f82b91cef3a99a9b)
(k 0x51ce48b26c445aa448fe0eb394154d4592a4f95c222d346d23494db9cbdc07582d25161fc794d93e4692a36c8d2549b28c58c1672b4b9c22a9aa08b2449e309))
(b 87
(b 70
(k 0x652344d09a9f2249d254c308f3193a3f9eccd0db61a664e9128b)
(k 0x1df0943c9539c4d1cec3045779d21ea664a9875908f7787a4a89a7299abd03c8a333478922699aad116448f64f87723c7b29c44a2c9f1361e698a0a252d534637792ac5))
(b 71
(k 0x2bc3cc501e9d4f24f80bcf3394794687aa2159861fcef30d1a4e8519ec4d334c51851359)
(k 0x7b16d2d8968d1946f27c9b19c950f15b4512d88e8903d964db0a33b98a759c8aca2cc53fd124f8ce3793a4a94d05)))))
(b 161
(b 175
(k 0x1270a39e4bf594e757e2687bfccf3ad593bc04b3fbfe2699a1e5e9ce67d3541405230b79e66a9f9c291a4ea08616934123666539df07)
(b 155
(k 0x232bf504e13f45365aaea7624a6f5042db1134a767f99a0a53c3d011534469a9290f4cc99a4f5383c8c18641c467e87a6a9ba4e9989b4650f48d2729b3383812d36af525ff13)
(b 125
(b 183
(k 0x1536252348483054eb33334a46b2a7ea8a5b1151ca74145066677aa691c1ca08c618e8eff)
(k 0x4444461e77af52137c74a0e4595e17a51a0622045ccd035906341d25bf27116939d27292111e459068128666cf05962687d24c61fc8922d5e8ba82ff))
(b 195
(b 111
(k 0xe544483133839de72af53530c31817d26269ba0eff)
(b 103
(k 0x906d5e92c7f3fc54cf65f93e328fe0ee4fa6c122f98c6f20e20d25939867289b678fe11a63445fe57)
(k 0x89c9ca69bf2126c7b48d05246938c629aff37e428291744c83a225fb5444e22759be7e9d237c9eb273093c4e0e5262290ad2a69ca15383cccef3957a1370745ce93f59e81)))
(b 215
(b 65
(k 0x4960e8bccc3558957d6d399425ec85131b677a0e1ec8b0419c51151a82752fce610777a26a32fcdf3a53331c9d3521e889ca9392a92a662232777aba44d3b15334cce0f19)
(b 55
(k 0xdf87a7e46a9a90cd4cf51d013bd414dd17395111be728634660e0779d48d31d7443d5f6d88ccc5d5de99851d6dbe728f2379534cd3b414bf83c9c51ddeb1a76619079999b25)
(k 0x1190fe3a88b184e6468a64a92d21093d26229aa42929e44cdca1333acd60e1274d9cd3788a9a1466fd364251e4a63)))
(b 225
(b 65
(k 0x1b72748c1fea390a4e91a2263091d04ea82a4211193bbd134ec88c8ccd398f227aef37ccd48ce54450531c6429e42938a0a23275352577877af525919b6a1)
(k 0x24650d05212bd274d443e2280a2682a6a6f849eeb1191d25250cd99a4a9d9ca8893349d054edde267754964719))
k0))))))
(b 169
(b 155
(k 0x89a370954d3334c75272633145191b28cc544cfea1089a5cfd424969a9313198aaf)
(b 175
k0
(b 125
(k 0x979fa6f98c4d1dced28c2ca698ca374125ce524e8d9ca16d2fa247999a271108999a263fa367691717)
(k 0x117133508e6a68c64cdee57899ce54927663110a09e65e222a199a4e13f8bce44464e8db34aec08749fb3911189a6631abd1b50662df))))
(b 97
(k 0x15937c15190a310d168d9ca5e902c535509051d234d487093f9a68c8261da5a538de3a83f95c274b437891c950925d1b384fe8094e6ad35051d4e61164bd34e5116cc9bd5ee7)
(b 81
(b 155
(b 217
(k 0x28c81284a684e3fa6a6d95e9187292e7f828107054d9ccc35198c51825cff0711341a8cc62fc7f26c7292e8da8ce617e51a5d425703d22c8f2190241d1548d42929466f)
(k 0x3995e171bc8118ca7a827e9ca37c1458aca2b8dea12362c4fd137339ca1e4cd0212c6328c6f22d5e2c46315c998f68b09b25a5ca7398446d263564a74e47292e9995d434d))
(b 125
(k 0x7b0899e88bc9d06778f6a32d40f5fa669ca218f676a3c15f3d38a5c4cd124ba0e9c90f35d338b9fa0a73345d416f888ccd419687e98d172be9a8b)
(b 65
(b 225
(k 0x136d5298c74d27519051c6d2f31a3276c14792840e7279e94289a660e6bd49ca191a1e768638cb7c218c624f5d399da49c975091311)
(k 0x1428cd04cf14d35414ed5a53901cd46a729a4a9093a50d3511031b6c5b1cd4e0b69c98c8914d4d4d4ed8282864ea4a8d1b4e5534cceb1fe235d))
(b 215
(k 0x1194791625c6f23ceb2328aa36919fcc70503fc6e0a0f6bf88a6a929469d0bc5ea6a888961bc4cd7adf4d4998769d3544b444874d1e53d)
(k 0x1115252f534c6a09da25c143be22a480ac4a9aa0a747914191a729aa2687a36df)))))
(b 193
(b 155
(k 0x15f0515ea14645799c7ea821ca3d89c3fd35420f67f3398c370fe0da459846757a4a8c9bc504fe518c636d428c95cc5)
(k 0x46f13495c5413b44b4448da0a769ca414f398b029d19c11b4499e97a4f0528535b68ed88a728c95c2f3dc285123d92e3394637a8257902c5))
(b 201
(b 65
(b 71
(k 0xa322d412247f3ac66636729da79a4e1cd1949d393ad4daca63051e433512a49b6b491a4e844b3e627694249c6d1fd3141ccd162db24e51a6289acb7c4f836a08fe11b8ca729f2f512c5)
(k 0x2f48b3994e6f424a14d47916d508e23c86f8c9b69a9da5eb7c284da4497a3fa32c51219a94244a4e67a329d))
(k 0x24f3929cf74d4379da50a2e579ca22e9f28cdf29b1509))
(b 155
(k 0xb1037d64e65094612330cbd1b84b4c4dabc30dfa89898bf523879066b85ea2c7723c8127c1ecc68d99891c24fd1bc10d3e409ee367f)
(k 0x18c8b4094f351ccd328509274409b65398a29d3a84af4272a7318da394fe50a124eb3caf)))))))))⟩⟩⟩,
⟨⟨⟨(b 154
(b 132
(b 179
(k 0x6949acc7f2dc126f53ed665e96c24cf559906769e67787f3cd373f03fa672f77a76919ea8f093464c64daa22393a2ba8aa049b3dc45606a49ee934d5660d29b20d471ec5da9276a0679a4d7b1b)
(b 173
(b 116
(k 0x139529f4bd3e4918924a8d21e8aab3)
(k 0xbd2447d50d3548c752cc24f5b919de7c897c652748d358dbdc56d4ea39de0c69321d6f23d358d84e566519d51b23e473b0fb599195194e4189fc651e4da4f1f))
(k 0x237034e5212dd2311530ad67bc640939dcfc9d46e063e893575153cd2126c4d9663fc6dee76c5c9196eb18294beb73dc9d8ca06fb)))
(b 167
(b 188
(b 211
(k 0x2fd148d0895ba77054440bf3f498f65a95a5192e47936a7192b90a32cc7f8293a2692e939362aab388a1677)
(k 0x9a97e3e92acb3f56d1115b3e99288c850b3e4ad840c7c95599f293aca5ca23390753e8b69f9f285825d023d9f4f95b88bacc9724c77414a52e59345))
(k 0x51c7c5994eb709b9fa0e16c7d8bd0d11093cd5194da2f2b1453e51f3d90688892902539f55124af95b91f0b059add113dd658ba56a8a0a166a8cfe3e7c9453e490c7d253dd118c87cadd1f44616f5))
(b 117
(k 0x10309b8da66f747cc9364485de8ba4e8fa763dd5191c1424642a1a2a8fbd42d5ea81a768fc2c45cef4fd7a69a5611f270af5ea6e6623d3f26dea85a4711)
(b 107
(b 182
(k 0x7bc6505454ed028a939d9365ba23033ce667acfc08376ced7a319667a8b37bc6c79a668aa1682a4628d19245ee0c2999ed6e7d)
(k 0x444f74ccf340d233e4d90f74457af52dc7c9067a9228f91e8896f0b0f99da465b9e67b90b464911cc81345ea10275244d1889f446de6859f25150b4543a8fb114fdeb2b))
(k 0x2dd494851f5953142d192752541499a7617d9282a165da3703)))))
(b 166
(b 119
(k 0xa325cb74d50b0773a9925b84bb24690c2b71dc6d4a93afb077518fe1b52ebf3dc166775497a449224e882c7c9d3dd460d27bb9c911c51ecd)
(b 189
(b 132
(k 0x122613dadc9d26a3da467da6c952a49190a3894e3e8c68f0693d9ee46d0609aa24698dc050549d0b3aa26a3)
(b 122
(k 0x834bad4a51a4a3026af33ead4a50791a7b0919ed7a9b)
(k 0xf6a32749b25c9c9ea3d42266952a0a4ba8d312dc4bb1df668a541219da8cee3092e479361f49b44c2257a3ea3ef5418146f67b31c9b5b9eea7)))
(b 105
(k 0x20d9a869729d96a73c6cfb0b96ca0a1b49b5f9ce7d96f0712b8293a9fa5a9ca2a1ec8f1859a5c97e465234852d7dbd486a328a97eed)
(b 98
(k 0x9b2a5132d636b92fc3e92a1ce9b1946d5c97f07085c8666c73b42de56fb)
(b 91
(k 0x24280c6d3531ce73ed3b42cb72327da0a8a885cc5398688cc050542d1595a7ef507ac861a79a5a9c9da669ce136ed31d214e66b331194559a9096a40a721cd074e57341)
(k 0x21aed41c53a8a3ebd4c739c8ca928a8fa9fa6a90a7223e41a8c8f4e49b66d04fb))))))
(b 160
(b 119
(k 0x10528c974d40bd36a949d889d67a84d50e4b9b44985afc49d7e167051a48d1fc775492a20a85a948d24e9d2551ecd0973192a5995d40d1a0889951ebd21c774e823d4b5d4b5eee1)
(b 105
(b 179
(k 0x243053dd354544282aa148f1f5025e8a66cae41333d9f56a5e9363fa4e598bd224f34552707d18eba79a2b1f0f75997a3eccd1ee109721c9b4fcaa07da1a8c7f21cda24afc4cd0b155154e51ecd)
(k 0x216a710b9097e70a269cad42e6661d66d26d7e4a88ca3dc30733479a0a18c7d4e6427b9664351f2fd2d3dcc922a99a3ee18cbd429e2a9a97e85a0aed))
(b 98
(k 0x216b906d154772148f5c93b1141ced06d5a9da4cc518a8d0d6a999b51388afc25b074293a5a83dc450744cfae1)
(b 122
k0
(b 91
(k 0x2145762276a6aa88204fb1131e42a710d42a1663a6a23ca926cad88ae411975c55ea2a448a3cc71a4b326cad88b343b49d86972898fa838bd26c8f3262ae1)
(k 0x8513a8a846c2c47a0e7d254c790a9c13a8f85a3e4d84294e59c4666cd11559a6a5e98e3e96a0fa8f2f4951ea8c9da59a747a91a3b8d24ea6e66e1))))))
(b 163
(b 184
(b 155
(k 0x4542ee6a8ab852101d4ef0151a2acd15e44a729994ab9)
(b 120
(k 0xef173d4f74441850a4191ecd27423e228b9ee41ae4c9)
(k 0x22b1112b1724a868854d51131cf56684b94af717d35224911d4a7255c319274b91c28b8334ef0112e3d9ef1153429e22a6a4a64c5e867a825eeae1335258c853c5cb94e4a3254809dacd2be6a7d)))
(b 130
(k 0x1134b96a4e9eae110a8b92eb9)
(b 136
(k 0x3ec3eb84b918e9a88aa671144d1f3dcb73ec5ce7)
(k 0x83a22f544ce745d3531c27f152e5ea6387d39d13404770f58c97ab2a724da1a73b84cd47ccc6384b547172d51141a0e36a665d8ee19a7dc4c3e976e14d51f27))))
(k 0x45d126ca4252972f5415033dced2224e8a196e5a97aa52bdea4992e81b85250e17b8f68296a8194645c24a956397283beca7385033ae42768222973d9524da2ef72e50b414a3434ed254a78db4cbb))))),
(b 163
(b 161
(b 111
(k 0xc683224811a47d1072b9de8b0f54195241d16bf21e888a118586779fa45dea549fc21af961a0e45a22719ea54a8c96a3288a6693a3e2660e989f22661edf)
(k 0x5712d490c347d075f8be7198cef1e45645e81083af5414589a4d8f67a89cc1d7e18c73464b122d46a705c92cb26f8fa419031fd194953f37cf22f854e0e3f92dde3bcb14c46b2e4c33d546a1))
(b 149
(b 111
(k 0x5ad0f26d110e35360e87933330a652a0e8cbd44653529a5a88a2afd08be147fc4469505310882c672a0bfc88cb4255624bcc6d713)
(k 0x7ad2521505114d418ce69512a7938cac9828890a3c92a814e4a314683a32a6a4289a8445d11998f2a4a6a1265cbf5461ee5b94d3125d2a91))
(b 179
(b 95
(k 0x204931ed474941d132a4b14cc9905958a5a9a8a8c4e1a9ea660fb49204fd2669aaf16224ea3ac6269f9364fcb111740d352d99a9ee3)
(k 0x793048117ce328c17e8583a2a2f8ea136fd5188c9ac4cd027d28dc6a72268b9fa4c8265fa7f359464496231ada10a8b10afd114a3038cbca34eac4893e8999f4b944c995b4449fa4c9fcaeaf))
(k 0x12f4babc20f3350cf923e6a7fa4525214a326697a324a9429a92251a9c293175784babe1a83a064ca4a10da8a466a8ca2a0972de9b2f29a4aafca32454ef5))))
(b 171
(b 119
(b 153
(k 0x1233c52f45d014452d0a0d1602789be430b1a2ab30b07354602a2a171d11b7fa5a8ea723e51ba8af43e6a261a668991e42cb13d96e6b222968e686aba40a7291)
(b 160
(k 0x3da7c9723c8b11e910a354a4e83a6691bc427cd6899621684fcb5132697a142bd4b4b145853946a10aeb125c3c5128f3dc2c4b52e3fa162c81d479824b5473e47f4753ef5)
(b 104
(k 0x12d35c8cfd23cb13fc202a9a69fa14d8ed45395752191916f921aa2a723e51b42cb97f89f1cc812465af5)
(b 174
(k 0x91cb4e137d1d12e7cbd50142c2c52e3d91e4594ef1)
(k 0x2a2f12454d4741ed228e902358fe789172d24a8da6208d88c74df404e13f4914c6a242a4e879e20c39fbc51d908a0a6e5cbd4f13850b485fe79)))))
(b 103
(b 161
(k 0x91c94ff3d40c6b929e4a58bbcdf096add02318f2aeab291a720c7395c8b69ef414754f0710b929726195148646589eaa3)
(k 0x42cf5040cb501239fe5383be1745429c341121838ceae90a86a46242f951b7c08183d04e14047728d3a588a4bbd5d428519f2473fcef21522266ef28cf55394145cff494fd25cf31d))
(b 107
(b 161
(k 0x20f274942832783a3249d4739484f5)
(b 185
(k 0x6b0c18a8f93f6a251a42779c628cef38d62810f983a443d54690982b49c64ccfd2c62a73)
(k 0x3be7341454732547a93928e8239d74910a2bd6d2909f2a89ee3d4ef5b5313dce6488f528cef0ef609ee51a327507ba99fa959cd343868a85a22e3)))
(k 0x2050b11090aa3593c8e64b8ae8cc748ea0e7fa6211d7a90b4915cf27bb7c95))))
(b 179
(b 111
(b 161
(b 187
(k 0x11db4d24a94dd2d12d85b8c4ed1d4b51723057a0a8651a6e3ea3b3f)
(k 0x2dad3372d3492645ca1ea4a7e136532a52326433d25f271ce40a7691cc892c43d50bb496e924c83ebd50b43d2b2c572ff07acc66e7183bcdf0a1c71d1f46b4083fa64a325c83205732d))
(b 169
(b 168
(k 0x4744fdea8da16b922d211574b916a1a8f13)
(b 119
(k 0x11d38c2a5ea4fd395a55189c352b385431124b962458f946cb1488a922cfa51d242452e3f9464fae521)
(k 0x226f9484c9524524fa5caa215291434931a4a337e3690a248aa7eaca92a2a7290a5a64aa24bc5c2167d718718d87ca5c7d26c7ca5e9f9c626b1)))
(k 0x1ac9146d772d1f448e2a7ea2699aa211aa0ce5512a5338e939868899847125d073f52396be521384f5)))
(b 119
(b 153
(k 0x11d05b859228388686a372d2c53f49d3913123e26959c2a883fa446b42e36ff)
(b 161
(k 0x9bbe4b94b4a904863af949e4623af93fcb94867e859e44b61647916928870721627efd0d65397298c8df27fad208115ae65a246fd42c8b34e42a3)
(k 0xf57ccc50d5350b3050f5a5211377aa36a1a8ce1)))
(k 0x8a9c27a9e5235648141d194e45f1329ca0e39a3298a6ef7)))
(b 183
(b 119
(b 153
(k 0x504d670a03453c52d2441e26ba891253a16f904896e8244a62ff)
(b 161
(k 0x1de51b2af9604a54c4ff1f47914e98892a9d46a4a0e52d452d07952a6e989de3bd523aa4a26257075448967d29c810b13d9ad4721)
(k 0x12d3f50704babd6e3d9527ca62519de112aea36ef5445766f317abfd0b)))
(k 0xf51fa7fa2a3aa0edf2cca712ef7404f93bd25))
(b 153
k0
(b 119
(b 161
(k 0x1437ec742627b50a5a46a1a91c2ca90a93f9023e8a945912af1be7fa2e29343495fa48e1e808b71ec9f494f923e16792867ca0291a2e0fec35bc8b7e8287693ea2c6b23cf9173232c616a3)
(k 0x14704c53e5198cf689851e2645a1a579f2ef4b9be28846d2b57d0531809fa5ba2e058a356f073bd4712e458faaf70bfd23))
(k 0x12f413dd5918c5662adf4d4a7)))))))⟩,
⟨(b 101
(b 163
(b 134
(k 0x237432c51f54d0336cb7)
(b 120
(k 0x36c3c1b63e8f28c8335cc92dc9b39454e0a94a2b1b)
(k 0x24ab5051b4e3699a9a779b60ea52aed1f3ecd4b706dcf5768a8fa72a1b2716994a92a2a42a0a0a8a8a0c55050752e9226c96f35ae899cd52f49d1722b1b4169a99)))
(b 154
(k 0x46c435358fa9a8d88bd151b94bd42371f2c52334d7676aa22371f41ccd2554348e525bc1515043b4d03939329289ab4e8a5994343d1f3bd0d3d6a21fb5f25cb748e2afb)
(b 136
(k 0x22a5aaa30b4053349d2143d052421630fa1a9abb2cc99a2a90a4e49d6e869367d96691c1c7da2a3ea6687a8a90bb49193210e911053e8eea39aa4e28d662d4a3575151fc9748cbb21e171b)
(b 160
(b 181
(k 0xd948d1b07b3184948f0b6c9f63ead4a1a5270c1c70894a15b27da644bcbd6ca528686cca4bd25e16ed)
(k 0x4954d3b4b326493a1a8da4a07bb7c2d1f49d0d28e6a2a65897f0b43652670b3839da9b17694c846c9f66d8bb3ee064bc18e927d86cc9576399dd0d26a26af57d90a67506175d))
(k 0x264fb49c4cd0b3196e918bd42c42a65b2709f7152ed21083d7616909ea01ee0b4985d74574f55356926616599de367684cc1cc93b4fb23c4ca9213d66a8db2979db1b26e2ad7)))))
(b 113
(b 136
(b 104
(k 0x47c4264b0b36ce73950525b171317da0aa9a4a8b90a73a170f0773be5a728fb84c8d0117684a524288173a168089330c9b50c1d60231a6a7b039e727540a524e4c684aa4ef1b)
(b 124
(k 0x9dbecef46c252db96a1441d26828a277850cff0f6da368bcd422e7f7dadc2a4ee8b8ca4a8a20a30f4e4e53ed1722f094996f23)
(k 0x1ce9509b6b92654a36588f62a5332dc9b244499c3091f4a142c1cef0772564683a1e588a19de85a2f2d41d1b54aec48d058da0e8ba1277893a6c7b24ca94950f45c84c8df6e5)))
(b 154
(k 0x146f54ed3339cef3ec5154e82a2e31a129a9f628f1b4d51f3ed337a90a93081c1cfb50a2ea29621294dc85a6c5c4a90e66c8d2741d1f3f612b7)
(b 160
(k 0x84a6d2d23d1b051cb4aa4d87a33a36147633b9428789692a6348d1f39023d87391de4623d391fc773b4a38593626d5112d9a94e91ce4ed87817f3931b0e12db)
(k 0x48c4da4d2722e91a4e7ea66b747c588a5d362e22f2752c7791a068fa1edb0406731b0c50951841e6b4b4cc8f424a71ddea9384e4fe3899af509b4a4fb4165a93c1d6ed7))))
(b 97
(b 136
(b 155
(b 184
(k 0x414915346f4a51566c1ed628aa4654c2c1450a4ba161de021862f9de46a301469b8f429c23fa8e2a4931fc9b1b64753)
(k 0x91ad491a4b0f3f54347d3349d2128691a4ebb13991a767eb0ca19fa878fb45646e5))
(b 167
(k 0x3852311743d1531a469940492a2aa6a0f0b0b7534c65d8e54b9c327)
(k 0x50d270c69c8c7cb45d8d98292c2cf3245510a8c6d22939ca379514a4c70511748d322927d8292e5ba021ec974e4872c45d4cd0f2de16bb)))
(b 116
(k 0x87214bb17622ec36c9f6991e6cf414f52f50b39c45527414c383882a129939c857ab5c8b891c2499828bd22e91c24b17d894c1d1f48505455cee5)
(b 146
(k 0x1b32322e5399e22a9949db224e838e25eccccf94bcd0b3ec216a950d2529d235a87dc9c49e5e84a52d96190308785a1f39494f348576ef39d05)
(b 96
(k 0x1538d9ca7aaf52748c2163603f50ce5ca91a4e64b9cfb1327d8a8b0db2728508fca312c4be66d9266853ece173c5445d52a981331b518f6d907151a9c1b532856b9770b)
(k 0xdefb46cc93cc911e6bb394416369999287b9cc3)))))
(b 105
(b 136
(b 155
(k 0x72a1c21ca2969c32342c5461e2a30518d2330636a30a38d96a246872a5da4c9c315)
(k 0x46dc2991078d87a519db0b10b768e693a5246cf349d0942894cd50b31c148b8870755190e379f47f9a843c151793917405321238dd4e16bb))
(b 146
(k 0x12306cc9c41e4f291f441d1e8498658a1f3599bcd0b13293a3e139769b4a949e164bcc33ee2aef39ccf)
(b 160
k0
(b 116
(k 0x53c55274242172706da18f6992a60e0fb389ce9e99b2d7ab5c4c9e66ba2a73b0ccf2ec4260a7388ac5d3d5451f4ecfd7d962e5)
(k 0x2731b1397aa1c839ea9949cc9099429ca549860eae528c9930dcf15)))))
(b 136
(k 0xa30694c8fa9e8eafb24a618fa399ca4ca441f5228498693a2a9c9364c885a443ba6aa330c36a5a2e9b661a665285)
(k 0x122399f67508498e5279aba73a2a850a387a4e6183ecb48f2649129c06d54c2d6a91a3e87a069aa15dedb)))))),
(b 166
(b 154
(k 0xffb2aa69cbd44cdff0b0ab499159aa765b93a938832acb74d50d85a9c13b359194985ae442ea6b1082a7aa4a6eff4e63e47cff5ad5326e5683a4e9d8264ef5142519514b79196229eb74ee16fb)
(b 112
(b 169
(k 0x8d0914c90aaf16f15414999223e96e8926cf703de17333b9f642e4e5ba0a8a9369d)
(k 0x44c338a32648d216724eb0d0b04ccfb358ca2a2de16ed0a3649226da4e112a3505654b515739ee2d5913de171b))
(b 175
(k 0xfb15612ba8a54b93ee7293b0c6b8fa55a4e7ba2a5cc1d0b1269fa421472b42d9a8688fa347d2250b7d9eeff)
(b 105
(b 169
(k 0x7dd95510419fd26549365187bd04ab4789cbecab4853526c47e6aa4a1a90a24d2cd069369414d9f6bf)
(b 199
(k 0x4d4ff333ec519f6951f44c9b6b90c64c956479f6cd055a6e0e368fabf)
(k 0x2dc4f46caf2ac44d1b3de6a8597ea089535ccd2acbf8c9db512326b9f67695626b193dcab4a8559fd732d0ed4491e5a9ea9388397ed72e4cd4155721)))
(b 98
(k 0x156d726c226328d94e8aa16f51ecb7036ae49b45485b5e0e226fb7f90b464a7454ff4363611f3e94e7712241ae4ab7ad04435124ea56217215ca720ab5bc2ced4d5393dd0d6b83dbfd7f33)
(b 117
k0
(b 91
(b 203
(k 0x1467d0fb4c94642885c8556d72740d2559dd46479322ac994d49d7a8a4aac993ec9d23dfe4db343a9564288ea7)
(k 0xb795a16ed2d426b1f4550b6687d42e1a82896c650b7dbd4276a96ba4285855d252d54d0d4859b1b13a9a8fe3b8d2959564889aacb194350b6b84d642ed0a4aae16ff4359b33))
(b 196
(k 0x1fe9d2a24ea1aa71fc0eea0a7526489363f96ecd0ab48e329aa264e88caae1680a1ad70955a9564c8fabf)
(k 0x2347529c1dd265396e7d26c46cfe5399a7f97eab07790a2a869fe1dcff2dd273dc7f26d9a9d)))))))))
(b 154
(b 176
(b 116
(k 0xff0fb3a8be7d424121a99ecfaa75443faa290b5c7f90eb1)
(b 112
(k 0x215112447d0fc7fa74af)
(k 0xa9c9d49163a8a4254a9693a131f5153b0fa8f9f68491e5593a9da542ae2aa89f6092c6c7da4bd4524ab8d8fa7b425122d4ab47d3a54a9c4e9ea3fae43e9f6848ba5e88f9f67b1751e4b926d7)))
(b 116
(k 0x2928fa2a7d05d99a7a8c93aff444ed4143fd3f48e3e53bed0941c04cc16a2849fcad1849b91b5cb1)
(k 0x3ec448bbfc773bc445ae0faf535cb97d96220f111217abec952c50d0937d962ff4ec7c11783a5eed6b92a58897ccdfe5c91f435195245e93aa70bd9fae5eb15)))
(b 160
(b 176
(b 91
(k 0x9291c7d0835a8f638888ad47d264719a90a47ac41c469214754790e58b342428f25d568faa284854646a3212a8a428f88962d7)
(k 0x294dabf26652b5c1f5463b90ab108f5c8488ea8f6692a52847922189edae266b53b43b8f699a2aff58a7509))
(k 0x2229929cb9334b1162ff0e19794e6b92f1ea97a66cd32447254a725e3ab5c773d9721fe4db85414b94628d631509747cee4a9726b97e528369725fa5cb51512fd2eff9989ea6642c450558abd09))
(b 142
(b 176
(b 165
(k 0x974954345d2728c4cd255594183a872d2c5090c24b9460a9c96ba7b295511b5114549bace97a8ea9ccd2658a131b)
(k 0x4bcf715055a262a34c94b10aba08ab92a6299818526ab1ee2b1b42425d2dae9622baab264b199a2684c44a594690a4e44a8aa896247a868484ed744ec9c3ec2622fb))
(b 181
(k 0x45c8ba869d812eb764cbe668dc1c5060e9d84465f3352d3b49d258b93325d178dbdd2344c3a9565185247551c6c41d2f495cf3349a46898a32651330d3b01)
(k 0x1124b8fe0fb534bc2ac7d97cb56e172992aced436027bccd05424fb0aea32898096e212992bdf693a0a7b87da032d484892ac51c9d3b1f)))
(b 176
k0
(b 169
(b 132
k0
(b 112
(k 0xa3649f71f45c1f6820b58b986c92fe6609d3bb0c854cc918fabc8fa66db06799986b7)
(k 0xc309d3ec276665b93242a37176491284a542de2e95a4e8da264992f2743da2e4eadd2746c770ee3f926af99a1252b84db046cfe12bf)))
(k 0xfb9597edb45422eaf3dc266baa09da0b6992bc952744e932a8a823d90e7f175ea84b84a32c62ac9)))))))⟩⟩,
⟨⟨(b 161
(b 174
(b 199
(k 0x34a55352e422d3f3196647a64ae972bb07f5c8b64ca0692a8456e3a81a32bfae616327719325ca048591a8c96645a1e4c9e6a7)
(k 0x8d204af5a50f20698a8525087a1b7940d3149542398971fc8b28d275dd444cd02a0a624ca6a92bcd19))
(b 164
(k 0x11149452647195442861af30819195e216a32bd114fd0139a4b2d)
(b 176
(k 0xe3484b14cd0f040ac5c687a461c6bb2bd1996a631128450a5a04ea7284bb9092b250929ec95918a722ca12e4814dd4739)
(k 0x29299a5658ce414f239ca43252625453947d314b52591a33113842bd2561a3e5fa66a19670149d0313f92a86173395a5412cd5d29c509e4959184c9fc9322ca94755f0f))))
(b 119
(b 166
(b 153
(k 0xd323282a3acaa9c6d0747ca711ba3a9a96c653b0d2a38a3c4e72a4a5a4b94f1d42c45a665289a48d5261a2725)
(b 104
(k 0x2469ac65114c551091c66ba33a9b251378d81a6bf4d22c7f4de4685c749da162231d536472122290a7695a1624b0b40c81486472d)
(k 0x1d54d1394b93e54abb1d040d360685a4b2d089ac5333d92e7a9862829cc4d454852542d170704bd4467444c18ea322228b2a5211dc9f25e5aaf)))
(b 171
(k 0x534ae87f46e9a85a4f074351d4c40eb4d47636a31621127b4e47313e47947512c63648b8c9a9024881ad02472c4972450d7190b48d0d4d5472d)
(k 0x444af42c2c95e51a172d41c42c479c642c95358d871c956927d112cc2472585a1ab7a8e5a22c2272d4593e4ba36af494919a6b7a3eada8e4301)))
(b 112
(b 166
(b 184
(k 0x9141946c32a429ca2719222fd467b)
(k 0x2153526c9751cd342c7b444a9038a55164d91e4b8f653828a14a74d51125e0f3301c5868b578af1847b2fcb3289225391e4b89a94ebf0faae94e5f9665125e0f13))
(b 163
(k 0x254af22228a62a9a6a4b94e97c1c504c641e221c56e4295a4b9119784ba545912e48b8e8e53c4ca3)
(k 0x46c4be1e8aa3e2a47b8da543aa8c40831ce4a14c9230722625b2f43c98c2d1f4a848c9dc610b2f3850b839461c44d051839227b30ca90e23d92285a8e95102a38dc0caf)))
(b 105
(b 111
(k 0x61c851522a4d937475354b519045c4e9b2161be44b6a2f522a90a6af3)
(b 174
(k 0x15d409e69aa4b59475692443dd253197223af93dd029a9233924a9ca2a719e719)
(b 181
(k 0x929eb191ea732e45b42cf35a4f70a69847f549c607f2f214df3e489a027bc6eb221ec33d67281)
(k 0x4d586f949519048c4de68da163cc7392813ebb4d8ca5448df21032d809e6a3061ce4914652589a3624af380a16e3))))
(b 98
(k 0x2ba96b043045f8a9e65192a718f290912630fa96aba83925575494e5f27309991de6a889596a44474c17ca4223b274352183a5aa122a85a3a86a0e90a26ae84766696bd45253599c4521575f2af)
(b 91
(b 189
(k 0x292f3054acc857c9ea799cd0323651d1548df29fa427aa0e9a9e681c6424d66a1)
(b 196
(k 0x1151d49aafa7995a9544483a2a88acd212d23d55e83a322bd226f9670d1217ca0285a063cd221f2c36f966e3)
(k 0x54dc697a32918e71b11995a22f922d213cc2a5158da8691c044fe1a8c8e69183f1ccb34662af511b7190a9a8409f2b32bd033d62a79a42226f540c2cc6d0b4861b41)))
(b 111
k0
(b 84
(b 189
(k 0x246a73d479405213cc539e66340c29e16288f24a8fe51a3a7311d53a1a474f23f90a42d46a1)
(b 196
(k 0x81c64991e4e352442e2a2569a7b9be968ae8e9cc5750a96a9286a3a2fcf94047371a04a6a3a428b7404f2a112d2f9e6226f3718f291)
(k 0x10d284791acc111511c1b4094660a14570479190a3ca448caa248b8c99)))
(k 0x9523c8b21885a2a9c90c6353a4279c644592a4f9267316e3f96691921474b33c90aa1))))))))),
(b 81
(b 155
(b 196
(k 0x18cb11dcbd2fc3e4fd41cda0c6df0ff6fa3a4b4da5c1be974753618c4b5298a10cde8b)
(k 0x1f27fa0e79a2c952fc7c8699f26bd762636936971f21f29730c7921e7ca0e8b9597934c379168e9464bbe626b11153e50791a56799fee509b22d138c88b0977f8978eabaf92546fa4a9afd))
(b 179
(k 0x7fa6c12d333e516a51ac7d07d588fe266df1ad2e0ff30dbe90a2d4a631fe33489485394754aac9da8c91a7917a6f8e53e9168e9e69d06d4b93a4494a1d28334cf93bd330d7979f277a5d16c5)
(b 125
(k 0x3f5023ba8c35c9a8ca5cb50839fa05908ef37d07385173e6328e8db3e4d71da199be31ccde68b)
(b 149
(k 0x14a8b474267354546b31a3a19bccff07eb1ab6a962a8e9fe0a545bf4ff1f4ca834a2d4a6316d4dab28ea5e6719)
(k 0x8bbb5193cc1b93a1989637c742da459da116a58c9bc97219e6358fa1f4aeab23ec641b4e46b16d379ff213cc08679e6516a531a3b05)))))
(b 180
(b 155
(b 105
(k 0x4f9e46f1fc3f8d238899874f937a2c37876178e212e6f1847108d9146995946829ac11733258fe5f0e812cd28b28c7f25c8283)
(b 98
(k 0x1be8298c6f06fb686e46c7435a660b8fe698f246bfc083334196269936c701d378d63b8fe95)
(k 0x4fbcd1d2544f8c25f92a45861b1cdf09061459463b93e379a68e91afd1333ca3a2188ebe5160f941a7c9522cdeb1)))
(b 179
(b 105
(k 0xcd4d9e4971fc07f7fa0d8a06b1c8be8318c713ca7cbf0999844930c3d1c4553c8d2186db3e4c68b)
(k 0x999620d69d1cd2e3e8cf2d15d2f9623e91a33c7489045afc7f998c651b1d090899986fa25164d9461de93a12e93e411cee468c7334b86305f3e8d68e91ab49e562ff))
(k 0x254ff4643f5aa8c9fe2946a8ce7f81c6373352c84f31d424097c543b1952a624ea3a63a7279c14155193fc4d4f841a95463fd2e40505474ef3e4ff45b14272a5474c55653599a0a6d9f2df)))
(b 198
(b 54
(b 175
(k 0xe91337f866a6ca525c45e668b3be3a7948c4ce865fa46e7)
(k 0x23ae708b3254a7494711394296224b8a1c7667013bc25dce22e4a984c74597a3e88326c971de699f273a2cc552c14296429a87cc660a3a58a6f899a95ce116b10774b8fa4e91a418ff3339622ff))
(b 63
(k 0x3fe024b9aa4e9e44a93b0518cc537c294f24e92e0eea318c7d2745a5d29999aa6a5dfe03cac517b6a12ff0dc7d0eb3eb1c2871d154c234a951711)
(k 0xa522d09112528e94ce12ff0459f54a4b86e6a87d26c1844ea3a2e131d066a5c897f97a2029745d1640b140b2a5396228ba2a76b7c294ff475f280a2a1170125e12e7)))
(b 207
(b 63
(k 0x4ad2182a949d08b3c88e4ac74ff062a26da1f4c563a9a1f8966a8c68e87118c7d1333c9123ea2d4a3393b11)
(b 105
(k 0xc69b1f41be2a3ca0251a0c20c7983a2a629be888fa223073bd0143ce7484c68b)
(k 0x1ce84a6c8b0df458d6418fa4aac44760a4a9ca999be6f3149d20e638d637a86669d280a1206374c44df474e77f84b2752a97)))
(k 0x11b475714f49d14a3e8f222c809fe798ec844585b642373fcf275a469ac243358a1064da944cdff6d355313c93a0c73cac51741d0912b4145f474efb08849e4712247d1a6daa53551711)))))⟩,
⟨(b 175
(b 160
(k 0x1824acbc22d6aa1a2683a1ef12e51b091ad63689a8e9991d4f65ee1)
(b 178
(k 0x15ee136cc7262bea5eaea1a63aae929b70110db2a4aaba864a98f2341c48efb1103bc055e6da471d143a0a929aa7a9fa6e99a265492af1)
(b 184
(k 0x22a6c7b1b48f1823d8fe5493e6d926479844067a8ea22732ca8091e8ba54304daa3a4a9aafa88a3a6d830c04db4da2683)
(k 0x78c1d11475231074448f908899d2f1494e141c9c1b51e6da0e4592a91a3a3b845abc79254db48c4a917074da2f33041d172344d3378a5e1ee9bccd514ad132562e929fac9))))
(b 111
(b 161
(k 0xef2ca73075243c8fa9cc850f3cd1d2264da422a6989cd3b7c84dd169b3248310c6b21666b4826e6e9dbe5ae1f51d5261f11)
(k 0x14dbcbcd210f36ba1a87a0e613246b9e689a4e4ce0e648234911dca94848399c45f277a5c46e3a89a7279922fd))
(b 199
(b 161
(k 0x45c4c51d7cc8ca143448e06ef2544d82cae48d39a665a9427795b07)
(b 168
(k 0x12544d274351528c60b5c77324f946c48ef62aac6518ee36a4e8dc5c83c74ef)
(b 182
(k 0x266c93d8c29297236c1c8346c2f273a6a1a41aba095a69cdaf03)
(k 0x9b70c1cf9474304ea2db2346e06a1844662f911189c1d15091a2275a6a1b0399870c1cf94764a7b25a8aa6a868f94ce22779c28905b6671140d0d44c957c9de182634cc734960e97))))
(b 103
(b 195
(k 0x26e0e86bad2347409f7c9864aa09064d92e4949f999af01081ad6366ba0f170f95aa26778f926e0ea19aef1)
(k 0x4547d45cf72150d244db3c4534c7404674352545eb20eb655354914cfa44d0725c3abf54945e3a3bde3211598690a1ee7521491a69e303))
(b 95
(b 179
(k 0xf953c5ee46506366149d170db93a368311751b5c10ab992c3c1ce062f9ee639e60f6438385322ca92e5b733)
(k 0x1253ac89237173bc9705fc6e4aa5ad20838dafe6646dae4aa2e87c0446db64aa2e96bccfd1fa83a2e868a6cc5494b636267594b64b03))
(b 79
(b 215
(b 179
(k 0x2b9ee668b92e25c614950b4d1073e4ae4b8cf2d098be4f799c741729b839f2f1)
(b 171
(k 0x1255744965e9184ab5cc98bd344ce4af1)
(k 0x578ac04eb4bd133c48da4a7588ec9420e4a999371b8089691ab4c1d0145de3310ce4e844c05174550708980a2e7ecb4ae3f50736d23384ef3e69a4051741e3a1f32550de321)))
(k 0x43d013ccfd3dd1546d03051be5e2429ef1124a879de7b9fb1d))
(k 0x46cef3e5253ccf73f4368f26d9464aa5e90c040fa759098ef107b7ca4a0f36dd36662431378a1f11))))))),
(b 169
(b 175
(b 111
(k 0x448643106f75956491d65b92eb2a9b2743c77172ad8ef11)
(b 174
(k 0x1bd3252adc449d67ba5a59aa49329610a49184b3226de93a1e9b)
(k 0x8d18ca509993a1e5ca261131343d271524dae50f3145c2de1e97bec4cd4749e362b72f50d6f0ed7940d4789899a4d5b26d7d10a44d9426e6697c0e2ee3)))
(b 184
(k 0x1032226e89716c991bca52e4dd03bb8e226ea6d2731d2422f1171a624d5316ea444ce629ea0683a8654ca424e1a5498a83aeca4856a249788a06559baaf)
(b 182
(k 0x12d0819c6932d4f73341d2b56caf26c2d59257c4c6d15e6ea22a897694d0ca19523692e4993763)
(b 174
(k 0x1323490648bed03296a1aea938fa4d4fb545492ee5add)
(b 180
(k 0x1f69721d6edd40c445c67d92e6e9f4ab09898d0e71cb414b494396a48a727d89cb8d31255153ed2ec9)
(k 0x52c44574932edd25b9372740cdd098d2d6eb5a5688992968374d26d2a50d1ed3740ea674897aa303446670f))))))
(b 113
(k 0x45d0709b2a449936e32b49975c240932a62eeb84a1e8dc0cdd09381a222668dcc54347d2715198a4f0784a4696bdc0f6b726cad87a4e122a924c99224ad84976fb)
(b 99
(b 175
(b 153
(k 0x25c7b2dcad2d4690f6398b64396e47df65cd0c7d92f2712e328ee2f8ce5297351)
(k 0x2526f17cbb18c20e5d44cbe91a1ea19d29384d8ba8d2e50f2d2bc769d222636a67352ea1e2dc1b1bc971ec5bd0d2743a141b62a20eb71da7b96c831550ea5))
(b 163
(k 0xf634c7c349924ba5a2ec4c22e6d88a7e439f620c7d3261e21cf738e37350f6369063b90e7d85bcfd1146cc94b62743)
(k 0x11516e8d9769094a71bb527129549da88883cb495909c6f744ce929a71a6691a26838e38d90a87c0ca7912a0a5a16e9531d7631cb524ca9225413748f9ba83aaa639da98cb61e12b1f504c744e2afb)))
(b 171
k0
(b 85
(b 190
(k 0xf72dcfb3246922a43a22718da89a1a82a5d37)
(b 204
(k 0x3b50715154bdcad06ec15db153a5130a988a2a5295e3792a7d90e27257844a537626f30d1a687b2b4a9769baa8821d6eed3acf7529f6578873ec89545c709)
(k 0x10eb776ac699c252338c2470941ce38da6688a7296bdd1343c86a5a2bcdd3461e6392a71bec20e3e4f61e8b9eef3)))
(k 0x26d09434693a431d2e6ea123dbec185094994a5b834a4c7b4387b424e9286873ed2ef7))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x40040120080000000000000000000000000000, 0x40000000000000000000000000000022aa1a02c2000000000000000000000000000000) ∧
ClosedState 279 (0x20000040040100080000000000000000000000000000, 0x40000000000000000000000000022022aa1a02e2000000000000000000000000000000)) ∧
(ClosedState 279 (0x2040040900002000000000000000000000000000, 0x40000000000000000000000000000008823a00c20a0000100000000000000000000000) ∧
ClosedState 279 (0x40c40100002000000000000000000000000000, 0x40000000000000000000000000084220821a00c2080000000000000000000000000000))) ∧
((ClosedState 279 (0x40040100080000000000000000000000000000, 0x40000000000000000000000000222022a21a02e2000000000000000000000000000000) ∧
ClosedState 279 (0x22040040108002000000000000000000000000000, 0x40000000000000000000000080080000821a88c2080000000000000000000000000000)) ∧
(ClosedState 279 (0x240040100880000000000000000000000000000, 0x40000000000000000000000000000020a21a08c2000000000000000000000000000000) ∧
ClosedState 279 (0x80060040100080000000000000000000000000000, 0x40000000000000000000000000004024825b00c2010000000000000000000000000000)))) ∧
(((ClosedState 279 (0x2840240100002000000000000000000000000000, 0x40000000000000000000000000000000821a88ca080000000000000000000000000000) ∧
ClosedState 279 (0x2840048100002000000000000000000000000000, 0x40000000000000000000000000000000821a08c2080000000000000000000000000000)) ∧
(ClosedState 279 (0x40440100002000000000000000000000000000, 0x40000000000000000000000000000028a2ba08c2080000000000000000000000000000) ∧
ClosedState 279 (0x48040120080000000000000000000000000000, 0x40000000000000000000000000000022a21a02c2000000000000000000000000000000))) ∧
((ClosedState 279 (0x400060040100090000000000000000000000000000, 0x40000000000000000000000000000020825a00c6000000000000000000000000000000) ∧
ClosedState 279 (0x100000060440100080000000000000000000000000000, 0x40000000000000000000000000000020821a00c2100000000000000000000000000000)) ∧
(ClosedState 279 (0x2044040108002000000000000000000000000000, 0x40000000000000000000000000080200823a88c2088000000000000000000000000000) ∧
ClosedState 279 (0x2040240108002000000000000000000000000000, 0x40000000000000000000000000080200821a88c2088000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 155
(b 142
(b 116
(b 98
(k 0x41d0d3944ad33839ca7f3d4264aa5460e15196a2b33095a8c95ea1f5cb0b12d5d8fa39932fb)
(b 96
(k 0x11299434ab40d0b3d410b30c645f558a61d4952cc534c91b25)
(b 84
(k 0x39440dca969ea8986340e4aa11d4892ac124a2648b62045b1f4a1428fb40cf74552a24b034045d30cfb3d65a99)
(k 0x82a544b6061d443d8683a564aa1aed3230956102a143d232bc7512583a067ba65ca7f))))
(b 96
(b 189
(k 0x234c90373d8be5990af7224ab014cd27b1752a59a645392a7a9667d830cfeab3ecc207751c6c7f3ec478fe3bc2cf675)
(k 0x1038da82c30c9505018d9eccd41cf73d4434f77aa5c1332d818ea44a7a444ab8695e4b81cc633a90229829a54754c9edef33))
(b 98
(k 0x22323088b2646839ca899570306d4690d409724c956891ee918da469ca898e560956d3086c0e3699881cb53d435ea839caaf)
(b 104
(b 111
(k 0xee750f586a7ae55052d)
(k 0x11912d4c8ce47a32bb14c928bb4b50b39420576438f71b819727f2064ca4a2f90e86864a1cf92651f1b48aa4a86c0cea89081b0c7b3a83aaec4b5763d8b63ac0cf74087b3dc5d8f67514cb316d32d3))
(k 0x13281bdc892bc494894c846e67033d4d372ab4ab2ecf923615675254f60ea995d8559edca264752adf224aaea64b94f503435128f)))))
(b 154
(b 132
(b 116
(k 0x950fb4cc7a4a8f669174831445913b8f9ee0ab332554354e0e7da0a8685b284f743495919fc87)
(b 111
(k 0x7ca348fa0a8888d9f2753b8aa7f8e2868f547d0d1647f4ed06a3)
(k 0x12527e549324ac7ca122413b51c1423e0b534550d3fc6d273d411f5311ba6a427f454ff2ccfb5491241892a227ba4218c8d2b09ec44f749646095a9bdcc149636959d4893fd46f9)))
(b 117
(k 0x4ab64a9204fb1469ca4288a4a7d9867ba661ef21549fe21a812851b3ee067f0fb4ba1a998ba47986890ea7aa4254890bd5492a5fe829f647d3311b34a3e3aaa52330e1aaf)
(b 167
(k 0x4f50325459a250d206146b32d48faa4837c94eaea1a753fcf70a98a8ea7fa1aaf095a047b26546328ba4190e61a865683e4eec949d6750d52d3115599ee50a1a0cac12040cb3b3face991ed2ab7)
(k 0x8fa050b0ab408ea439865db4c0f68d64a7e28a8540adc2a5da81840c44ab099c0d0b54a466190655b4e1a7ba9caf))))
(b 166
(b 132
(b 119
(k 0x4ccb4ff4f4ee309eea925413d40cb4ea88912a306d96828e5a774453d3a9fe5b9da204954846d7ba4c1132d4c9022d8817b84b533254f4ed3dcea8f)
(k 0xed3fc23c69518c67b8da0f754a3cb32548530c9404ac665a5b9fe691fd3242892cb51e265414947523d4689))
(b 167
(b 189
(k 0x832e4ff2cc4c926c909981cb451b04b70499a5124696e5c85ba5d82950a3449760d2bb1855219293539720de31ad49905d498d23f96e47aed2a75)
(k 0xea4cc65154f512f530c0938cbd4c32dc8d2a65abb182ff41ced))
(k 0x92bb4929da46912409d42349392cac224fe5395250837a8475364894789abfc992144a64a7fcad2e07f888da47bf4831dcff22a9a92a7fa5d46b9)))
(b 136
(b 152
(k 0x25a813daae06799f6829ee932dca90994cd6e44926ff0ff4c881a0a86c3cf73fc0f7369a52a288ef1b49875234613fc994bc48dda799ee04c9be072d4153d8da4e27a8d7f9a552bb)
(b 167
(k 0x2032d2847d17cc129d153252703fc95322f95ec313d92a4287bb4095929d48d3b642879513cd2f49e1a11940d2a99234a917c9713d8ca068196aec2661695a2643912579260f65da652aff)
(b 107
(k 0xab90a4e4b190499d64a4bbb5030ab449fa928be46c8d0252a50e0d21e8ef1b4991a755d824d76aec6d2145497325db0d)
(k 0x448ea31aac8528d253fc40e362040a725518fe2ea5e754992e469fe5b90ebb))))
(b 130
(b 152
(k 0x132e90993fe668f2ec872bc1fa9caae1e799da1338a9ee36132957fa4c49dfa559e68aa3e769eab7)
(k 0x8940c5d8a6ff07f9ecab9991292c54102898a95215299987152ed26a72bc85a067984e5134f0894a8e93d4ea6094f258a8a092ae97fbec4564a4c8de439fa2251e5095257806d95bfd5e8523d2eb9))
(b 163
(k 0x454e13ec46e2a16ec308d9d4776d9065b9d2cd92a64075999bc9347a3653bdc66b047483ee4a8330d1b3a91f0d12536942618c30753792e50a3c896dae446d2e7099a21aa325cee619faaf)
(k 0xaf2543a5ee75a2a8195e3ad12b92acb7)))))))
(b 159
(b 132
(b 154
(k 0x3fc44222e940d9e8da6a59859c45f2a33fc415114ea3c1f60a9a82862a7f1a566439feb7)
(b 166
(k 0x23d0d03ba8cea3f96e166a913359a164790a7f8fe7da4cc325156859ee3e96e8c9524c8a5bddfebb)
(k 0x7fb6c4664a8a99e2672945caf7fa1b0f1b67fa0657c6c26610d99c2d1e7b2647120d3a7495e54bbcb3)))
(b 152
(k 0x8dc542371999c344c8055599ed6e998aa3657b240f68f8a976ef05461a754f4995da2a2ab4c0b787a64de778c229a363b96a32926132d323c933240da874c91a49add7603da648764adc932a62eff)
(b 107
(b 113
(k 0xa97c90e75)
(b 177
(k 0x3e53379a4c4e5a699a2a4e9f42eda63893a8ac6455a2a778f6272e97283da1c9711cab20da70b13a799decf)
(k 0x3247d33c1f32185a3287986648549f5a68b99f3d049b264a0c325394e28b872ba59e08a7cc95170ee5190ebb047e16fb45eba7993a7cb94fa75)))
(b 82
(b 169
(k 0x23eef4ac266169598680b4cf924c2ba978fa5675a02e9)
(k 0x88a8d152d48321c8d2448f43c930d34b84b95325779865d919455f267a1e8b89d13a4b8fe54c2caf33dcb3d2ba8a9a68ca2e4998687897495f214588c2ccf72c341f2a93a98647926b3))
(k 0xef43486be48f48434caa64a42339f2bb45cb320a3a4a950d359e96e7b99e1535123447869321d25bc550557566e5)))))
(b 169
(b 132
(k 0x87a4d0d1dc8f0495128f4ebbcf70994cd127b95e29926518c20a6f726576f9)
(b 152
(k 0x46ccc1331564a1ab71eedb2253d0913b95a498da5496e7eabcc1)
(k 0x42c8d265194349322672be423ef572a2e85a267cabc224b75758213af72dd494f5198b8499acf92dc498fe43a2644a34a9869b695)))
(b 177
(b 176
(k 0x3d4929ee88976236a34cd394552d2bc8da5a99a4dea5bb5c44a0e12ab525e721dc898889c9d4a95dbe45c95eb1a364a9927c88da8c8f254f93a96ee5)
(b 183
(k 0xc97bc54b743cfb3a41dd76579524b9faf9)
(k 0x273153ecfd1eae53dd0f16e389724aa2af30c35192e5d9ca266a92ec9d225152bcfaf925e23e99bcd5e449f61fae55b82e5e6e530dd214682a55113edf327)))
(b 165
(b 142
(k 0x12a93c549707555adc1ed6e18d2d2548525d263f90e156470f6559d4554783ad746f4b49525d470b03da145d30c533f53a4a83b85d4a9ed260ab2489e508da1b9ecf91c44725d6e99)
(k 0x10b8ac5c770934cb8535096b0e2e5c9fa879c264a36f30ea25d724292a0f68f669c2ef0ab18d765c9fa4b88e8c932f9))
(b 167
(b 193
(k 0x3a5de7cb045aabc7cae4609af2530c3a64a649e68b8931bdae4aa1e6192e465f299)
(b 201
(k 0x85ae4c1224af21672942649867c99d191ea64888a4b1577a7e93a72879f20399de1715729d495)
(k 0xf58aa1e79a4e88a65390ef3a5327999a454395330b465276bc94455821f3193941125bb9583154ca6295)))
(b 163
(k 0xfa96d2485112cd3843792d06f5bc94f94c5ae2392521437cb48f3e54d11d9a1265bc552a9913224e4ca162a928ea4889d9a84babcdb4949d1d65ab9)
(k 0x3aa6418285859f249a3224a9d2b4ea51842e4a2b90b5d16cf94cb5c6b8216f54bb5d82318182f544b5d1739532952bc1397ccd4d77e93285a2e9282752b3547d51132e907590c2dcab9)))))))),
(b 143
(b 105
(b 166
(b 99
(k 0x4ddacaba4b34b12fcd155519534524fe319123a97eaaa32a6a541575126cfe4eae493aa28ca72fb)
(b 155
(k 0x4d4a8a369c9ca88a5b3d464a948422361a8a72136c14467ab90b5c6d465a9762376b3f4bf4ed2342e722a4bf55891ae5cb49)
(b 85
(k 0x1ea8941c9a92a8697339444f30a35399a5fc9c3786d5ca4e8c97eab2c40ea835387dc64b94d5231e962e5)
(k 0x2428caac670f50d49c72ac455ae52d1568591e395274650d3cc9b3a912950bb28cea12b41d24b753851936754647b2dd0b6b8e55881d527519caa89fa9b1b57271))))
(b 154
(b 112
(k 0x106892bc4a50eb7)
(b 142
(k 0x28e3e7b3d442cf62163ebecfe8392eb72a49b)
(b 117
(k 0x8310b7a9363fb2ca903acfc7d479964e8c64c96a5490ee9)
(k 0x51532c14e5491279ccf47481d4fe43cfd0b5ba370d11974a3685c5c0933a945178588fbd47b20c9b659d21f4a924d3f0bd9067d39ca28726d6ea7))))
(b 160
(b 176
(k 0x14926ab683ac9642894f5270c9929ae9d99b3917e6ba12ab2929c9ae93cb47d8d2669624a5925596a54972418a72e451b5ca91bc552ac47b3412a6d51afceb5d)
(k 0x6d334b10ed9691e368f6419ea5a8d725592668aeae5218889ec9d351c51955b2c0da3acfc8f1f4e15c92a609f60694daf4995f94e41962db01d59f3f5c8369d57e5385566962e9))
(b 142
(k 0x1567d9128393a649ce7ec2cf33b42250b7aa0e939fa769e6217253b556cb30441dda5d996979f685919272ada0e38a6f0b3cd3f7a9ceb7)
(b 163
(b 190
(k 0x28c1f48f5c94e6697ecb2bd29176b709ea6e36589c2db)
(k 0x5b9628f91f3f08f65a6a589ce5ec3c2f4a765a1a9487f1f59a708de5797e5892a389327389b45c20d4655b34e129cbf2c5b71b0a3a19c25895ec9))
(k 0xed4251b3f4e1))))))
(b 117
(b 154
(b 156
(k 0x978b9f53f2c5511215252a9e91ea8c2d0d22a90ac684a7aa880f5564ea3c611dc8321e7ecf)
(b 131
(k 0x8f0ab4d9ea6742c5691e51a225585ec45494d9d42e93695)
(k 0x183355450b07dcf6467a8e7545274d9d49918267a76a197a11e5ebd63e3d6164ca743d67e8b9f6277277ca16868770f53f20cb130e3eaf)))
(b 166
(k 0x2d51b3a49b03ba8e3674a164796ab11d4245862449b839328d839e434d27a8da9b5129a9ece5564f47d26622fd13d7a9868890b09)
(b 160
(b 112
(k 0x5450b12242b6c216229d1c4cf051cb622af)
(k 0x156db5b53d0755ea1674cb5511562b90a85c24951464884fe7adb32d56608ab4a9112ac7d33c27ebd5196a67b6c8f3a4eafd0559234d6d8b23fa528590b7485ac44ab6595e97))
(k 0x51cfc5706329a54fb35c7506d53cdb8d88f3a42452d8db6c7d12738b2e4a25aab30c9933d1f3a62e4553d8489d3a430d064a8faaf33d62f3))))
(b 97
(k 0x1d246a4ce72d4a9154cf089779f27e99e72b044fcf346e2e779fa369927cabc1fc893783a62f310efbe9cb192f8af468f61f289394799ca7c9beaa46517394ea99)
(b 81
(b 107
(k 0x8da4ce2ed0f94552677c64d1)
(k 0x37c54ef1d237a4a419767c936bf0ef92b34e50f942ca25199609d91cf4ef28cf910b4e976449f25f996518366a1830b32cf990824e333d2d87cb04cd1fcb726ca928cded7))
(k 0x304af45d35484cd424e13440a6894957a112d7609526682dd74a7468e13355e68cf4928be328a629da24ca925785e91aa757549384bf16c6f19aaf3467a671127095e54a4a669a24694e85)))))
(b 135
(b 113
(k 0x12b384b13a47f46c4e97e3f94eef109478ee96a4e87828cea84aeda66793625adb32d093a4c942c3b4eb1534dde2dd252edf2fb)
(b 105
(b 163
(b 190
(k 0x26a5fa74bb214cb434274e242ae463384b70b77d9b6419f22b90a810da8f9f23196e579965f9c26f)
(k 0x47d1b27e70a04710a32892e42ae4150a41d4b7379464488fc84b74e95eb105d9326f3edc209d38a8c6f2ac8530c895c8c35f84ca74b734c698de5b98d6335))
(b 167
(b 166
(k 0x1074643d6de8ca649b1c4bb18685aa677a4727)
(k 0xe24097653adcaf14d93a16659d21ea4ccd4b542d273b62ac9109859b674936c083eb2c635949d2bd3d3a6ba3a4cf42c85c9ce126e5a19e834bcbf304c930cf53862aef))
(k 0x115378e91c54e86b244551b5391570a4687a1a388b185b4cbf33ca19625f93a86996ef)))
(b 117
(k 0x42422b0b2b83199e4e9ad34cf09d699f239863618ef67cb50d1135192e4d84e95c6d9a68526ccb9a88f4b467106479124ba4e85434753e8e9097449d285434752c43aa2642a2e7aa1a74a759ef3)
(k 0x146d31c41bda64c935214652050d15ea68cf9e91e2fa1a3aa2a4c9bde68cb84f9))))
(b 131
(b 159
(b 113
(b 142
(k 0x1467543834ced254b50949936cd3bc4463653a028fa12a9324aea0253a128abd4395020faa323d2d26d393a84691ea955a132306949936b7)
(k 0x10f173ec2254e66a22ef2dc9b0779183da12b728cc923d4e4d89308dcd53b49aac7f1269fa12126812347f26e371107d4ec8730add9ae5))
(b 105
(b 142
(k 0x1465bc8c6d0729d64695a4a7121ca90e53a9568a8ab2dca73ec6428e365b84d9bcb725d1521e46e7)
(k 0x48ceb514551755c9b4fd0f0439f5928d91e27e7177936075859f5192f5caa7075444aa79afcd3))
(k 0x53cd50b4b4bf03bebad73966a53a167397e7508d335ae8ca170d)))
(b 163
(b 105
(b 155
(k 0x11f076698cb907ccd64a72becaf15eab2dc4f51e3350d5852a5faec106a3396921b8b74357681)
(b 120
(k 0xf97d9d4b70fb7a96a519de95a9c4dafc2ec76aa831a3c7d20c7ba4a1a1f2a31ec7f26c8392b34222813f8888d28f1fc6d5192eb9)
(b 190
(k 0x41cab2ec51977133953b2dc40a4a5ca124a97e8894e9c95e7d1f66b8de55a425790d409ca1568f3ad112dd9a63)
(k 0x1ca6313d9ca046f424532ec47b34af146889ca5d9569d8f65b840ae4a735cbf2dc176759ea921073b92b34fb35))))
(b 117
(k 0x14741d113944a9ca9da5a3392555cd4f51359e92a14c9123ca7394951d297a19f44492e7a88fa7a752549772af428d227d95e8496a8689143556e7)
(k 0x7503ab34a7318e629923274254950c7d39c0eae54d59a5f9ceaf)))
(b 117
(k 0x5293941cfd51be5093247cad44a829643490a4a6ca9beaaa74a07397c92584a1aab031aad364ed9a28a164b8f947cc92ac9b24646e5)
(b 105
(k 0x90aac7b28ca49768da0e2d8de40830aed076696af91494946916d6e8f81fe3e9da93236690655b940fb929d45b5185bc8dca10e519d425e72b734d1f395764e4518eb4943492c6556d7)
(k 0xe540d0286a4a46bec2556e51936cd1019296ed7063324ea5f86f4342550d5da34936ba1272aacaf)))))
(b 105
(b 136
(k 0x4552e43b5caf0e2b128c95)
(k 0x7572adc7d818cdf2b265e672ac42546f3ede6cd11591a164aa26d7384bf2e4799ae4d9568a95e26d7e728839bd3952447b949b668e54f5192bd2a0a33a8c642ce5095c9393951541df6f9))
(b 113
(k 0x42a1349255152dcbf1324da1209b91be4b724495729dacd0757289ea4af9919628489ea548726d6efb05ba6562132b73f95a3b90e47b5ce1)
(b 117
(k 0x36ce51f5090aeb9606749e68483fc25398a86dce51531a147c9b6574e5515513f49ec25153fa5427274a44fb58824692b13edf2558de64a2a6b9fa0cd8da6c12b499e9f6f942dca75)
(k 0x15e851d4bf2043e63257a54e5)))))))⟩,
⟨(b 85
(b 204
(b 117
(b 175
(b 88
(k 0x16b82a022995c47384708ce75a0a23d34535d6a09e680a1479a2ec7202879df1d22e809d277a1ef1)
(k 0x28c6d34c388e6348ee87a6ce51fcb725c8f0516999a5b8da6106d5f9d29f9c26691e182bf1dd36ef))
(b 199
(k 0x27cc2fd4051d3bd0744431a2482a0e88a028ea5c8386e309124792e41a02f1)
(k 0x8ba0b694748bad27ea0282cc4f30715193e30877c45054b9ca47912368889c4474152349121829e6475217e89b72883234b710f3f8c69b185e2af12141cf38b86d809061371725c83829ded1)))
(b 111
(k 0x274e909a3797e3a9fc5311471023afe128b9ae728a278a0c3bd7e87a2e7e9aea306bc4dfa849a23a9e2213131d4f141a7c1a5fa6688a788fe1fd3e08afd3c43c94cee10934c4c9f1fcd11dcde9b)
(b 123
(b 100
(k 0x3b9b4cd27c3b46e7908aa71fc1b432668ee6ba028b94e97)
(k 0x2841fc6f5094e14e9d1a4bf3dad43d99a3a9a28f0f61787328509898849e47b299a29f1da219b6668da494a1424834e42744e3a1b67b44ccd1b58e0ef05404db41c5f9b4ea97))
(b 114
(k 0x53494299ec732dc831b4445493a8d648bdc488ee36906398de245091b47729b1c1dee13d8fe3b8429dcda4193ed1)
(k 0x1091134da4a419e210713496129c8ea8d52426e42a4a7277906142f720cef889331cc613be12c7070b44f66b83db5ccd1b48346936b7)))))
(b 190
(b 135
(k 0x1e67eabc3ce1e84a671737d230f64dc1cf93bc77a12a0a4279a628393705)
(b 111
(b 175
(k 0x772d4cd27d3344cb70de8e98e5c9e23993e9b1365b9d22099a144c71bc8509f63bc62683)
(k 0x22282a7a98c5d071057981d2695ca8c932de22e5226518ee5a8da5b8754851d4c5494d926fd17988a7220f399ea6e1055c8de734dce998834a6c9f44c6141c6fa4926f1))
(b 175
(k 0x1335f9ee92a349f1ad1d52448cde1b73326c6d48c735f9d28796ec70835a91e2993e0ef114752ec10cd4783d518e64f8451cc6d43d334d96e2271528d1b29ae90e197b3506b9)
(b 199
(k 0x41c227254457ec7334b71364f9060f6751cc8310c6d335054b912c10e9518454d90a5b91e48912222f9414913a52eb9)
(b 207
(k 0x12e70a46c11075f972928eaf1474f720e7b83dafca33bd8e4f9e20a6a31b4913cd7311)
(k 0x88c9517053889f2b93f5134144448d5f91724ac48a711585ee20ef1444f79889b1ec510f33aa5c6f27d82a1))))))
(b 111
(k 0x79cf4ed113838c2829069c9da879e674c5c2431d989e69ca9231da22429b524b7274eafd03b99c6f4d8c2ab9d22269b9831b4183ba6ca33a5de27b4944c8d28c9f87c2487a0e4dace74a72f1)
(b 135
(k 0x6d43c5f4853309a3d9825b8da4dc1c831c282bbca3)
(b 159
(k 0x20e8aa2e306133d024e0e669467791cca46cb525074a4a6b1067794d6a669ae12ed719d3360c7456e2e8a9f2185333be2206599b0612c722260866ccd2349602729ee8b96e1ef33334b73be0e75)
(b 175
(k 0xb73bd0f0a6f7524852fa35a822d8761f8c64dc63468b71848343cef29b1c11f3326c836383b8dec7144a6538f2c1)
(k 0x24a418c70c7999fa83b04f19c9ae77a1e90a62630a62d32508b9fa87da63aa8a4b3146a5a42a9216f073e50f44d015242fe0e77c458e91)))))))
(b 190
(b 71
(b 111
(b 98
(b 88
(k 0x889ad051d4d1425170cd518aa34a3713182575d278a7703)
(b 100
(k 0xef213bcd71cc791bc1a46d4686a26a54f11073089a5183d184772086b90cd275)
(k 0x1cc134867495249b246b12677244488d62189a9095406a911ad2a39886779b411a3d2a8d249a3683a861bcd726837c6d07548da48d1750cf13a51116ed71ddca46ce537cdb48d9a61)))
(b 100
(k 0xbe8dc3d25426683979ca3a9bcc11cc9f1141c2671d5fa7292a789a414d2237881c5dca3a9dc424de349ca4260a27dd6889e221a91254753c4b74462e61)
(b 88
(k 0xf30b7309e71728cbf1a42233349b941ae2674bc45b99a359a226899a7c6143c692de263c5d309)
(k 0x691dc3f4e54891a34a8c40cf13cd0942a7cb70a6728de368cd1bca9344ee28897ba4b748d1b335072a4c293))))
(b 123
(b 100
(k 0x3bc834bcb4611e4e514c37099ce549344f6670863950545d4622297668f27520e7791315351c44e541e92f1)
(k 0x284388ee117388ee7295d0664a8c66841ce5492ba067b8d668a7c28e92688a73d8da8f131268da669063d9114e483414d65087541507689ee97))
(b 117
(b 88
(k 0x489ef17524335222b8d6779ef11344e10a34d9d289bc445c979c9a30520a9996e414b78985bbad2f25ce1669d309)
(b 98
(k 0x3d1c56ec908606e910f4e266a6cef06b42954e92466d9d2228aa1e9dc2ab091ad2a779b483ade54891935f29d9de24a9b6d8753356e848711a4da395d261)
(k 0x771a41233c985494249a548ee7ba7cd1244728e208a710dc53369ae0d6e5244eea32dc3a91a298da12a29a44e24f89514cee02560a2138a44851b65f8d24aa34c29b)))
(b 122
(b 93
(k 0x549b47b35c0d645348f91b47b36c9530a6c24b137c830a6e067b82299aeb40e1283)
(k 0x206532667ba4a4a8be9f09cc0d4942531494d60c309245eea9146418d60f303285364a92e75112308e21d689a0c613d8eac7))
(k 0x4342459a548bef70f6c725425521348e241a06729ee4899a8d042926cd1ec793091a419364a9d41bca236906d1)))))
(b 135
(k 0x41e42b94fcfd1dc9f1bc8320e7ec1436a2677bac269265182da54a72446f4d93f17136759e68a9de83b8445ce141d2e3d92653837abd06b7)
(b 111
(b 100
(k 0xb6a31a4531d4b727477254208615ca262a2c70849d19ca69104b3b8f205a91898485223f5c883a067986cea9704d488a611e06729e2638ea6f)
(b 95
(k 0x1095fa068333495104b93f4e51dc486126b9faa307726a068988badce92a8da97)
(k 0x256b935ce11dc9f24c0e916a14794f93a5b87c9de4d1546d21aa4c75094b9266128c55c791a53e4e8899346d1dd034b866a268335d466b)))
(b 95
(k 0x424cd24ac724c6697f03255490614b88928c976687320c9723cda29c184623992a3f3846925d3620ed720c6d26d6eb9)
(b 175
(k 0x11a5ba0cc70f6469124f8f125ca74d94628d134181ecf2378c41d56cdb3a46d28d2ac12462699a369465b93628c9b2dce6b9)
(k 0x5e97224576098e28c9b2dd720da9728c5327c831ec892fcfd2dc28c9b7ea0eb91173ae7a444e541de303ac9ee09b839462b906c11464dae488bdc6f9ca9792e359ee6dc0e9273))))))
(b 111
(b 100
(k 0x3ad44f1099c5d223c8ea6104aa451d1ac43899a23b8f21af6d474d13aa5c23afa418ea3c8ee4e94c0a751839a2799da818ea6f)
(k 0x77a66973c44f4c7488d68494c99a5e90a0e7ea2e78a130306d4b93e649d41853e4896e3f90758d4b4ccf934d2e51c4c2552e4f8ee419ded1))
(b 123
(k 0x309d46b9ca627ba424198c31c867b8538ea0692845e5a4309721c74eaed25423c9b4847a18e9730867418f20d23ca6c8f394e94ac243a95a4f91e4d9461371744ca33cd014a906d1)
(k 0x1849120d132124d88629849ccc9b7690617c5340d250d39093641b1d220db211849b20da2b7))))),
(b 131
(b 165
(b 181
(k 0x13f435c9f43ed551926444666928de2867d2662e07d4bae6928c92c268f64d96e4995261092d754985849616c199a9e709fa286c15462e8b)
(b 193
(k 0x2fc9b22cb749c52a8c49d4a8294185a32ef24a9394aa48ea8ba6a8c916cd)
(k 0x236cd22c9916ca128c4ce228ca3eef1de7ea8687a4a66a2ef312742d1b2e54687a660fd8ea672746c22e7a8e845afc9b9aa960e133389f51b16c9b11d494fa859d42e4fa859164da959b51)))
(b 173
(k 0x454968714e4c18591b45632f549c44d729a91663bcc8d8b8a6a5f4b64645d1966946ed04da947f3948f5c916769824e5158c88f25e16ef)
(b 149
(k 0xa8c644c5328991a9e8754e472cb54545632f54751127a0ea8ba92a0cb60eaea3a52a1eed2e452a6a3e8ea25457294754743a94a769f55e20e9b44d72f3)
(k 0x1114648b475233951b43d010ae8e888ac29299b1d524fa4a94a04ac7516af295252e4939438aa9a9099a0b94dd0e3a2e64a7d639daf32650b))))
(b 176
(b 169
(b 111
(b 207
(k 0x4d39c729463b9064991b20e2e4f9354adfaa0bd41f57677b34164a541854436e5224fe5d8e22a2e545d5d5049d4badc28343b1a5a8b9fa2a32d58d41474a172a2c0aa791f49f20e8697a36519cab1)
(b 153
(k 0x22696e1495a5a21d05171113e9168fa369ed74394fa0fae5296a2b1a3658c8495)
(k 0xa8cf48b1ce8885d9caa8982bfd56429ca6a2a2e59e9fa7506f5e98ea8a640eebb24dea45cdc45d2e4f9de459ce26b3d27b21a091d39d627eac313)))
(b 116
(k 0x11a73bdc226720a32573962a516d1523eb28fa38a5a48871589515252d2c4b6e306f389ce1c4c941ce7928b62825b494712c5c699)
(b 91
(b 207
(k 0x8f27cb12fc710c577a64932f4750f666a364597a16c8f46c771fc8b62b04e70a36691e5891b23c7d2145b39cb13d8eae3063628fa50a36669465f8459c562a5)
(k 0x315329bb1c7544c9aa3e9097e5e9625dc94951791d932b0a22908ae9f52158b8c575de8398ac2a6a08f62bd4cd14c7544d079092ac1))
(k 0x58cc571a4a7b14ccd3d425c6f22d8a8392a8a99a990f20e27916d8e07b8dc44792c521718ea18b513348b16cbd4c811e8b77a5c4545cfd394bd2421c97a218ae429ed829d))))
(b 165
(b 116
(k 0x4b4505274ca6288a8a588811e4a725eb18a9c44760e968974962a58b9c3147b4ca62668f253a2a4a9152556339)
(b 101
(k 0x1314962a66a6696b14bd2c42556229271629323a9427b0929c5825393258896c1cb1444b68b)
(k 0x71c6d6322d150aeb9e2aa8a629cccc29e4a1d4e39994a96b3488a72092d4ea273738319fc6f22d32c5)))
(b 153
(b 116
k0
(b 160
(k 0x7b2f52d1025da2b1126491c8423b2d264b622645cb622ae850e5a9998e8b44d2f41e428dabc92a3620e8ca2292a8a7d5b5818aa7a8289f2f48f2c64289)
(k 0x2264b194449d4f4af4c51d2225e95d2053a8e8576228b57cb450e828da5e0fb0746d492c53199822666bd2764b15)))
(b 155
(k 0x25a8095e90a926094a1d49922d492147f2dcc192a0ac5)
(b 170
k0
(b 173
(k 0x121125485824c93922d234552144c5254b2544bbd5124cb708ad758253ae29284ca75159891946d474ad3190862a4a51cbd4741d154c5134dea2f5)
(k 0x23b513053148ca8a429c857a64c1968c12647522513485518aabaf5)))))))
(b 181
(b 116
(b 164
(k 0xea8c9f489494b92544ab9c255927292e3e86f9d47b1bd3f44cc53952596912991193a91a929ee2a31906f19c9532ff)
(b 169
(k 0x2968943cb10589c65ea495e12c6f1113ecbe868ec5d2724a2f72f4762e9f89958cac2bdc27392f92c4ce5)
(k 0x3951703ecbdc6969ca8bc1d1d12a7689e9bc972c4e55782ba651d2557292bcc4bd41474b115183a4e2c6871770a1e21f1d15f61c5c8bc1c206228ca7279cbe66f7)))
(b 96
(b 164
(k 0x46cc54d4af4943f55e92bfc3aa4ae71be3795e618fe4d95a99)
(b 168
(k 0x26437ceb33494544fa7fa6a9fb0d1b)
(k 0x83c5cf73849b30c3362e1fee522461619cf2b06f7f99a829ce7b83fe2eed404f761c6c2032f5ea828e9be88abe9aa1e4b4c779a3207b4c94e37af51915d97a0e53a828eb9def33)))
(b 111
(b 169
(b 112
(k 0x591132b9c48547c831134593e66936549f461)
(b 184
(k 0x473faa4833f454a26ad9ceb3982668b297)
(k 0x514e53f44dc7489b14491fa8989b27c729ea7f3151d28cb73f137c38de0fee18b8525eb2b2a5ca13335485135051d1bdfa7d0fe1ea7f25d1d28dfaae952c9)))
(b 168
(k 0xb93eb1cbd4d499524525139e92a23b493a932df)
(b 163
(k 0xf525c4592e98a7b411367a95245c5c28f2b4d95245b945497a628ee4f8d263854b946f27cfa4bccc898fa6393245946729dab1)
(k 0x7d4441526f8b92e1527522d3b99bb4e7136286b11bcfa3087d2c44bc6d3173c050f08cc6d2d2643a9f5be1bdcef5))))
(b 99
(k 0x7abfc8b3144b85a66962619521c43944c7538d333dcbc0e2ff589162b8ea6f041bd58271b7c15d520ae6f314e54588f1244f15cf67f)
(b 123
(k 0x3d41edee7a89726ce51ed257fa272f4cc5e9bc8b03ebd5fe4d97a459fc1493a9f5eadf)
(b 120
(k 0x194ff2a5250f3408b63794e20682f74c414e423c8f637a620f72f538a922d12e3)
(k 0x299daff22c7111c7503da24fa989eee329c28cfa072ff3d936238b61e662cbce23a91622c7916cfe53b1c4bcc2619464d9be3f9da5698a81)))))))
(b 116
(b 169
(k 0xafa19124a98b1741c528ea929c688cac0ea5b8ba22f509146895224b1528911a54151d5e92c4c3b4e38b976588389cea511726abcb1234296a288a42e3899cb1f)
(b 165
(k 0x96a0e66c7cf543c34abaa0a6a8885058a7ba9a76272cd979c21c4ed4449b8b9c64d4f339d394ed414f5171332d839eb33)
(b 163
(k 0x39e4a8eb154b1341d31066c954a5cc14ed44444d4a4c5be8b972889da44d118eccc9aa0a4097211d89a2287b7d5e9292b3d)
(k 0x2d9be9ec842827d2da2248a76444811d4996fcb5394d5da629cf0704ccb646719eb054951d))))
(b 111
(b 196
(b 153
(k 0xeda0cb4446a6bba5e77c8539143544e796c051d)
(k 0x45863c4d432f4e74d51179952879ea5ccb51903faa43f98e9b3149701be26c71f68634882299528b24cbd79c744c9ea7ea228e83aa6d1743c932a4b14b441ddaa4c4496a3a93c4de6df))
(k 0x2a48b71a02ed39d1d3bc809be9aa7a888a1c4cc34ad352a63af303f9f5ca6694a5881de22a92c4cd295de1124e962a98d81353e54a36bb0ff1720c4581f6a7795ace248ac626ff))
(b 169
(k 0x4acfe4fb0c928a4bccc157521445de7b11177b348b45c3d97658a2f13)
(k 0x12d07b4065a09996c8d4582bb4c53bc3bd134b58e82a7af3083b0cbd334de2a48b588a8c6d2d504f325a879c2afa028bcccf6f7)))))))⟩⟩,
⟨⟨(b 177
(b 143
(b 166
(k 0x275caf530cb14ec4e91e61c443edca3aa728a986579f4b51d294a760a331abc8f1b49d32e232710796a66589ca7a8519f7392c6230b)
(b 154
(k 0x11e5ea6648a6af530c9b1eaa4848bd4a1276228a87dc461609a5ebd4c32c52342e3eaf0637d81f4eafb485158588f13f5251e95bd52f45d0b48cfd0fb9ca4ea2a67114259ee9)
(k 0x47a6a739fad73ed0f11f5ea223d51f4d4914459e28cc3091838d21dcb167ccd5e23c445360eaa546d1ebd20cb565888c9c7d0ea939867da2e88b3d0f2c5d2f3)))
(b 147
(b 136
(k 0x3ec3be4a728bb47d257d9a4e140446d4672a0e15249aece57d9867ea0275017d02e57d90ab7)
(b 116
(k 0x4abd42fa4afb40c25536449ce8707f61a0e7390a80b5c05f92984690fe30a4a50b35ea83937494691633fa4f0b3f5232a5f61178492a99bd50b3b5073f483ac50ee5)
(k 0x42bd42ee36ba9da92810a4f9ccd41da513ac949124a479ea76a7616ef43c4dcfb16cd14e912abb94c342475827617254e48fa4a429129cbd4c37782fa8cef4cc7daa29d515cb03)))
(b 135
(b 113
(b 167
(k 0x22b1f28c872a503274b742c494de3aa1623c7b4ebbc9324a769625b976f90935da0e88b4c17c69499a64e84aaa49d48d925d89d49c34d03453e622e5)
(k 0x10e5bc54a303d9373347ca97096285bbd0f16247936f924ce5))
(b 109
(k 0x22b3538511024cc6708fa67a2275cd53a4cc22b1b708e288c9cf50937a8f54cc7b1b49370a2e88c6596f3)
(k 0x3ad4132c1373549d3a659f242c44e10a73a86e444fa84a5a31a4a394c30fabaa4a793cd2d12d7c9e7119387cc552d28d1111154a46e585879c459efb)))
(b 163
(b 109
(b 155
(k 0x1e45252a6b852a54ea630cc0769547aec914548492e839fa7a89b20ca925d158d926af)
(b 183
(k 0x11cb595e7ea5e7aa2e4992a53d24eb07cbd52a53a362bdc2889d411d9a334eb3d446e9e87a12e145ce94ccc6a9)
(k 0x1df3347cf93ac29a125d8532ee222ed130759f95e8d9de8abad491068a95e46d9a4951ba6c5c8985791d49669d29294f1131c9cf5)))
(k 0xef9a91f1129c853acf514641d1b889c27ca6610b09225eabd2d44ce0e5aa4aa39ea22af509137c1ccd4950ae7))
(b 155
(b 142
(k 0x12d4248d4551b11a92a2af50379d65a849928dbb4215ea8fa4ab905dc6dea8c95e93a2a59851bd5071257ac54af4b5daab)
(k 0x95095819523a8deab3ec810895492e4a91e29ae40beed2bc8da9257a2a8ca5556519f6d3))
(b 113
(b 142
(k 0x8f54d2c2a51e892749314b3926cb719d090c954a225bd741d54a1d49b4690211e3490ccd3796f2d09b3494647c541e4cd469461f2771fc6f06f5da3d5219a6145526ab)
(k 0x3d4e143c4cca5438fe3b94645d0b1dcfb548f7152ac23c699daba5762211abb274a596a2a22aa721ca364a121c2a955bbc0d315549565b93609b34cb47b08951936ab4547f2dd9af9))
(k 0x4b6233334d093bc0ead796a1e7ca122399a9bc651524a53a66378ee5fa36698aad75df0b)))))))
(b 113
(b 135
(b 167
(b 154
(b 179
(k 0x11e754fcd31a6a90699fcbe1fa4c1a5264799243952a717b8fa6e93a2e549ea9f8f54d9dc4bcea3b90e479363d952b1)
(k 0x91a047b2c4498b6a19ea538d24aca74d9520a28f1a44d2b49b2a6471f33c2468f749624d8d27c93a3eb047a9d24c962438e27c892a8e46c9))
(k 0x3a46933cc13d52507b4792f27562849967a9524dc4474932588b12dc9b48dda24b232ddeaf918212340a8c9b2a4938896ed3021deab74c94e14a74a46f51fc754792a4e9111fc9d3b52534d46c9))
(k 0x10949b948f3bcf92fc444f93a96eb111e0f6f51fd92498ee4d8ea9a962e1))
(b 155
(b 107
k0
(b 123
(k 0x1465bc0c4da7e2dc7f26ca528d9af923cc334cc9125479366982da6c955b90e80b5c394ea69872be4d33b525918fa30e02394812948d2c4ed1f56efb)
(k 0x19a40c0cf9574ed4ac2154a55837c94a5425da72b5c16ef99288190eb772a12fb)))
(b 142
(k 0xb7204a326c34a944ccd255a768d9c27da4c0a7091a4614cc81888f5648de529ca870738894a408de7c9f6a9)
(k 0x324e52dc0c246c5cb77291e102a32a4999f68b95287649dea713321cb71fc7b64b844d9de99a2e3096e2928bc6d233ecf9729d6cd))))
(b 143
(b 81
(b 147
(k 0x2771b85a8c8d91e42986f3384e73f4fb1e67ea16e5)
(k 0x7f2149d308a32747f2149b7e9ce15642b3ce70836791e8dc94def33e414695cf5352a5f227a8bb3d5f5b54349cf91f53539de68588f1fc3a69aa32b46f29c9b275f6e5))
(b 89
(k 0x45ce532cd739cdd09d85a7684bbc3946f4254173a4e98a92f917a57a9225a6d32c7d23cf93487f264f905d5ea74b11bc4c9ce5eabc888facb4186dd0ccf0dee72f556f3)
(b 97
(k 0x42425d5e969f269274345f6618a67995e1fd324e9ba830997ca9a6d93ac1109298fe729ceab)
(b 73
(k 0x9d3ece76046f16d4913ac14d41ca973c91a9a8cf4ea131112eab0f34ba6a15d3225c992ac83494de2f44d3ed3b2d0f972962609567ea4a2ace93e6126e93b4d)
(b 65
(k 0x11aaf13a119f239996276928316c1ca9723cf2348e92bd1a659363993b110de4b8c63993646aac2c5064d83eaac9d4783f89a418d2f32d52e1114bbccb14c9bb2d)
(k 0x971f4871a48f2ac7307c9a5b6579326f32c379f69d))))))
(b 147
(b 167
(k 0x34c698ae37952b52748f29d4d33c1a5359e94a6794e54b940ae7d96a461a59e5394ac3)
(b 155
(k 0xc33f90ac935d0f36d0b39501)
(k 0x60c1d126dc2cfd04cc1d5e6dbaccf404162cf75a86698ea9397a39bcc3f4cf579a21013abcce5a0846d07859c2ef3ccbd33e529d25264a9a6d8c3394a33a84eca5d6a7)))
(b 155
(b 123
(k 0x1f6e54255d36cb28fe13a6a9511c36cde3186f0c64ba22f9534fe6ba940a37cdf672a68a3136a5318a137956750a09fdf27283fbe4e936d022576d3a55d5361285)
(k 0x8152a8d3b3acc914725d238fa76e52d457a763d5922d9d694902850b4d355e9294aab))
(b 135
(b 167
(b 134
(k 0x77c44832946f3043955e690eaa7)
(k 0xc3444a51d4106a7a6a22e51cc0f5ca5191149ca7619ea7112e4492a519623993d25ca529c752c5ca96c2c1ce5e7a9ca394f530d35a68396869729e4a0af09146b13942b9ca97075749969aa96227d))
(k 0x312755866a5f0e125d274d4facb0a51e4fa3a99e4f4418158a75d3ab3d272953b11))
(k 0x1cb170cd42c44eb111a48beb0957353d452502848a6399565790a7d11e5188128d255292a3d4cd3ac4a5ea57a0d0abd))))))),
(b 175
(b 180
(b 86
(k 0x12d4d1c47914330e6ae7354b30f2999668789acadcf07098cfed29b8b6b9e671113dc4a9a57a22097894dce751852667474d44de8eafcc4f2ff)
(k 0xa3bfce212e6b235aa5390211e4090c28e22d5334ad599d65f9b63791425c35a0d3d254811b68b354965ac691dcdb3acf220c8b30cdeaf1163fc4d5477f9e546389d622cde222612b56689))
(b 198
(k 0x2ae88c3d433ad273947fa3a9399e3790f5997ee91d619b1d505315347f2fdfe73966286eb49d0f5062243c9b3ad9f333bc116d3889dea68b328dcb23)
(b 117
(k 0x14906a9b506468b69467397ea09b516293234f5214cc954c4fe57224a7123369a63fd2b41ccd39d3d8e8d32568ba466d39d4622c8975883a2ceb43d233a4fe79)
(b 207
(b 63
(k 0x8995a46a32fc28d125fa2c4d8ce409414743b164af458d64a92c95a3a91a0e6790141cef43d4679266879d233cda779a6919bc43d1247a6674936b3)
(k 0x296e950d314041671583a1f333bc45a0e9397a739ab231474add270a0299a6266874c3ce5919de65))
(b 216
(b 72
(k 0x74a541cb1774a033110f7fa66919ca07f8795d872b3bccd)
(k 0xf2a3204bd0793699a8f06a9ad465f94e3797a8304b3894e6a9669b1d674a461871748d0fa193d83859a24c31dc47496379b459959de8b))
(k 0x1338ba46bfcc451a7e8aa472b334ef))))))
(b 207
(b 179
(b 71
(b 195
(k 0x3bd125751967833342bb237c8ff93a2a2cc5799a0b9937c494022b8ca179727317289aa674a4769)
(b 105
(k 0x28c9b0f95f9ec5f9fc8f07547912cd0ef9290743d0521ad29993344d239b899c4d0f3bd9a2a6f9414df3be428b)
(b 155
(k 0xb4c4d2748d254ad0525691ad2a3)
(k 0x1272fc2fe26198ca639428293349cf94ad2322cea4ad135a4cd3bd330cd7cc8caf6d07566a4a7ca269b8a1c3d139087f0cd83b3cbf0cd87accd599889904e95353720e4f59))))
(b 79
(b 92
(k 0x2fcda3f89a578240eb370fd36e70799b87e9099a3a866139ce2f03692c5e298663396614d310bc41194e74744e041ac92cea432da879a63fb14368fe41c4d1dc7f0d238a8cea57)
(k 0x773ca6c9f05e4f9623b97e0653687a4d92cea66a5c812243e52b7399e74a0e0eee7899fc12c5789a4e959d26287e918751c4bf27c651399aa30811dccd1fc9b5193eb3))
(b 87
(b 81
(k 0xa31e4e70f9be4321ec5474ef12cf3)
(k 0xca8b218d61713387ac290a3abe9be59912798fc598ca62836158666f8a6670534c4ef4599e5e9666a8458ff5128dce036c3d8ea344c656289c16d219b496909be59836a3c8b26d213f887acd122f))
(k 0xa3419ac22eda739e49d35429a2422c43486da44896739d41a4a606d29a2cce6788ebfcbd3585733ceaa1))))
(b 155
(b 180
(b 71
(k 0x4ce9aabad2419ab314b441c6b9abfca994635c94b927e0ff5323c835961ea39b6ab9a705)
(k 0x21f0506aa8c8a20aa320cc5474953a89b1356d30c929dc6184ea33f9cc294ce0a582a3a4b399693589692cea1e6c71d4deaf))
(b 178
(k 0x3f52b4151d48d2515996a4a3fd8e5ca46ae81d4b72b8298c1cac4d4d4196aba8ea466392328c22e46519a454cfec792820e9bb7cae0a73)
(k 0x3e51d045cc47593a565c8738e88f26c8b2e426c8a458e5a99ce4b07)))
(b 187
(b 71
(k 0xfd0a3a19aa7e9f31348cef394cf12550d9f34867aeea31fcdb31523c4c3c33d165eaca138de5fc0433d4a3ac142a6f95196d1d4b6a627799a62d4c52d1e26282a39d2a5a8e02ff)
(b 83
(k 0x3f9170f475132bd273e47111d39b54a38fe2a6f916917b0abea6caf8e9bea6a82ff)
(k 0x8b2bc3cff3150110143d9e8116d3f815e868b3798a80889bfd438e9be3314789a4e3890f5ea3a82a0206f77bf426cfe3693b0f679016ad64044cf879f282a022870f396da474a17f9ab41)))
(k 0x4cd5331c952b4140cf7edb535ac925314a519e7e9869898f59414c674c546266a8aa4e6795392c3c0af379fe861d4632be4e15ec36aa0b13))))
(b 111
(b 195
(k 0x7cc452300cd30db667117c9ff373bd17404fd41c2f98e3f8aa46a6a6a83fc9a6130c9b7388313e4ba6c7f1bc772c4c31079388ebe6ae9f9dea19be619851713)
(b 179
(k 0x49dd2830b6caeb2bca2c2b2a6a672bb69d43a64e2a72b3a5434761e7ca4699cdc1cd21bcad2638a1cb5214cc52b9cc7b0850dff2149d33566db13)
(k 0x9ec9d1d2c3352f4d522a8e89ada454ed29aa0e61a2a41e3b6131e26e70ffa19434ad593a97a28c63394bd9b9aa7e81fe1f4349c23a79236c29e8eabcbfe2721)))
(b 103
(b 155
(k 0x89c551d3552d13348e224ce0e8aa023fcdb2e4d517cd389cc43f586899fe8783fc3d11c494728d134553320e89cc6b325)
(b 179
(k 0x6b041e826352a3a3bd0750ccfacc94c53fc879d299a4262a267c9deb4a76a0a462a70f48e4a4cd0f5e54d455233fd699bdb43bd337c97e75891a66f95ea862a6f93adfeb499f31)
(k 0x1277ea276d535254f52d35433e3a8393330e27311be8986d12387a2743315167c8c4c3d7a8092b3f5256784da8cf943d1d6a88e9dea6db41466389cc5410da3fb15ff21)))
(b 215
(b 79
(b 155
(k 0xa3194f94dd314b527404fd41c29ad533a889fe6296c4c8aa26809fa4ccc322c9b83811b53ad9a4c74ce1f25)
(b 179
(b 113
(k 0x26e3aa322c8d3340f51a3f8f9458349d48d164534d90cc5)
(k 0x573adb41d52e759466302f4c5729b8ea1d73354d5157d439298a286958ae6d34c7f4c51322424ea34d9f29b9d6da8b26295a1e4d8ea9bb3c4ddf21d68b2fe0e3acf9518f2d5))
(k 0x89cf41bf27b6c5467a7a89c745b62a839aa31927356268ecc4759ca388a1a6d131c5272fcf9459be2b70f4dce94049b67889a8cbf474f96ac84b3)))
(b 179
(k 0x4cd433a54f5b4299726a8ea455173ad57486db2b3bc5b66683ad3310cd878879fcdf2cd173ae6674ad3370e796a7e79aa21cf615b666b4a4313)
(k 0x1fd414d5371d50f4b4456da83a0a968b6c5505256629e93d4c63a24f3139e26f318e29845c3d059b8635c83c93acf314c71beda22e263a9ab21)))
(k 0x3cb3d0144cf3099db50748d4387a2696a43110a779a2331))))))⟩,
⟨(b 166
(b 167
(b 116
(k 0xbe610395291a4499a7b204a9069408f636a5c409324497a0be992f4e511272c152a7f2c435ec6a58da6694e61844a749925c811d56271)
(b 81
(b 188
(k 0x4d50527a8cb9527082acc95b5859e3499929cb3924a9c9caa4a0b45216238e29390349477225274c93b2d)
(k 0x2268d054cecd249c9485a9cf55950501b6a689b9d465484b4eef544d3b4cb144b61608f8faaf2b66842d272d1638291f1f29dea4ed393262735))
(b 130
(k 0x132628daa32940f54a9712e4a9ae9d03d91a4cb1)
(k 0x126e53fc3b9ca9d49d390ee1cb233fd4b1b52689862a8c992ccc33fd1213cc7066bfe164ca34c310391b165a691355981dcc293468ce4a9125883fe6a7735ccd2c53a1269911cd72058a91))))
(b 142
(b 176
(k 0x12d4a83daae9325364a2a5a14f252a27b55c653124b09)
(b 155
(b 81
(k 0x1fe8e8fa470305de67399a95691a9a96c642ad199ca6a9da3e83c141752a5f861a54a9334a75196725)
(k 0x54902ab235254d48fb14954fd130e244cab3da4a16c81494954ed133fadc8ca8a41d1b9aa1246c992060a11b41254a32ce4a24a7b414c32a55689))
(k 0xa955c645e94692a82146ab2de32133393b4f39a89a9d567011515e9b298a3e92a1295966514ef4ad230a7929de95aa6ab2de3305)))
(b 132
(b 176
(k 0xeae792a6a6c8934e98b2d1277f92d24a96d25ce9aa628ca12f707b339265493a38962b72a65488cd4d492927aaa23b51b34985265184992ad94250d12527463498918d47551d24ee12538d251eab)
(b 155
(b 165
(k 0x13548e3293a3f392a62cc954d485234913b91e79c6cff)
(k 0x166abce49a925234c514689349622d88da3523494eb2d152135414eaa31538d9ea93244bf234ee1d5621253f9d4891749147c7c4a8da3d962b7))
(b 173
(k 0x46ea29a8ce7fc7d09244f70f78c9fe9a8ea95ce41538da4e329fa4a91a5684818523a8a4a95a4d66ab11b499ee8f8e24797f27)
(b 164
(k 0x4ec34992cc1dcbd4355625b2347e6b0315681a829a96eff07748a4a628a923c9d14954cee244b33091e932dd5719)
(k 0x11b038aacdb8ca4e2ad6672933232f50d3fc1572b17a914996214d91a1a95a6a932c4f75997e2328fa26ab9494d4b355cf78d9dd4701)))))
(b 122
(b 109
(k 0x771b4a50614e9ec8d30c97)
(b 81
(k 0x2f4db4b099a4dce6cc9d191fc58946368fe0c46d3d5273909d36a2651a0a2330b4e55348cd9414f62329339cb32f50b415ea77)
(k 0x73a6a952165a4c91a694149d03da74f53b90a4a8ce369e673a441fc6293a163d891a4a933fcee4e9e6f7)))
(b 112
(k 0x14e80a34ea5b93b2b1455b9fea492284c2c186993fcb395a17053dc3a9b65ba024881ed6e5d244112711dcba488b23091e7573840ceb015987bbfd1944e1735)
(k 0x28ae554e326c824ce25f9a966f54944e632939de95c153b0b73ac2c156a382aa62ae1693855a04b7055c2cc2388ee1ea4cbd25c8f959eea7))))))
(b 146
(k 0x226fb23e7d97eff2aceb03ee4ee14797e9fa2e1fe3abdd250ee5aa75621dce123c811354aac49a91e889223f90e58b3636f3)
(b 171
(b 142
(b 101
(k 0x222559d4f311ea488f2c451962479d6224459255d74b7107aea2238a268da4e0a3338ee479d4b72ae172d)
(b 116
(k 0xfe84a64a9254973cc4baace5)
(k 0x264a3348f6589531f2364c84c92ec5a8a7e58a162650baec4448d464bb245185191d1e349923892eab099829354152a01f88a650b4684b5027dc8d1330d3362891a04bd255567f)))
(b 154
(b 167
(k 0x26b1f45d454650b49d3b)
(b 132
(k 0x1274516624e952cca3a5eab245271b2c4ef09d479629d83fc7e668b849aac1253aa38fe9dd74854e4c58dc44b711147e7e12f7fc7d1e0c2488ea932748f2227f31636f5)
(k 0xc313329dea8d96213a5ba9e170d049aceca539525b96317)))
(b 167
k0
(b 160
(b 101
(k 0x1ea951dc12f3d9951e438da3b92ee103fdea872f4da61892bf0650ba318567b24e75af4994797ecd2ba4c9fe0eeff49c9988851dff354355d25e16b1)
(k 0x8599b0d4fca7234c52c404766a3d560958cce55182b84192997099a0514c9d5627fcd426b0b2fc994a8a9669ee629567f))
(k 0x8bc4c5596e89b850148d0b0937a8ee8999213b1358a3609d89a3691504eb4bcb370a16ff3344d5628d84ea64c912f8ca831b2f5c261a4ef3)))))
(b 176
(b 142
(b 167
(k 0x222b131497394b7072d94895ba2309055294fe4b90248862a442644e752dd3b2d)
(k 0x3aa755146545494ab0f60a33aa74812ae22a59b28ccb430c2455875544b188a0a4461224e968438ee479d6ba55c453aef))
(b 154
(k 0x4644453aa8a8b0d3fd0912a93a2284a8a09740d147f5bbec10eb7468be2793a2c96a478e2b1)
(k 0x4d12410e4691e225e9b4a70923da9286ac49523c58a225e8fe49cab3ac7f1dd1ecd12d4a9114b4ff434854149758a12478ab2c4871ec7f1a44954e8690a629b21a66a84a3d9a89)))
(b 116
(b 154
(k 0x7fccc334b6f53243f93f3fe669ec5c545327f992fb424b1)
(b 142
(k 0x349564e9ec971fc2663e8990a4a94b092021329f93b110714ec05092c6667d81b4d23fa64ab2763ef3)
(k 0x27a871c51f0e29d071588fe53b0c0b14cb863e8392a999d67a8ab3ec0b67b558ab2567ae1033ccd1a4eac5fec9)))
(b 169
(k 0x24dea4abec7b45c479de3d8da939f63b946cd06d999debf101234d9444cd3b9124290d1dc852fcf64b8e2b1)
(k 0xa380a652707b8c9b21668f2c4cd88bbc2331b7a9da7b96224df6e5047ccc6d30d27498d7404a1b851330cf5077648ca38926fb2fd32f3))))))),
(b 152
(b 190
(b 116
(k 0xa57d8d249b2412a694c8ca0a57d944954fcaf89a0c1b53240a6c979922673143c6e94a99c4d061fa84cbd3687)
(k 0x4cd5d1b1ec8f1136e932989c61327724c8323c9b4ce3e9d11e3c81b4dea54397a07d89a05c64a972cb0da8793325d431351f24d065e84baacc11bc913ac4252a379a51f26536af))
(b 130
(k 0xf522446d137fa3ea191f5e9c69d22a71b2c93087529026e90a71889c5509445030a58a9c71f43d32b7)
(b 184
(b 169
(k 0x13d52498a529eab2a087b21ca924d53a4c0c1226f4d912207171264ba8689cccee529ba293034c54344c24e7a71a0689a22a1ccd06af)
(k 0x13343cad3d47ca91c74344c8fa921c67725c9b5791e4ea65031154f48781854a6c8521d5ecf))
(b 178
(k 0x999b44ee7f032951f0b79ea2a989f48f0c147e06134a94f47757b3c4ceca88a2a2bd03554c14f4a55b91eff)
(b 196
(k 0x952bc870875bcfc7722a36aae90a22cc85262e89c0c979eaaf9fa5aff0ee8192a5c91540e3e7183067e7f1862ebd13f578da8f902cf2be4ea067e99e75a226589ac550333e3e8f)
(k 0x25f0347c7b23c44d6e3f51730606479d6ff0532e4fe36a3e3d8b25f8ee47af48b95e63a7acf))))))
(b 122
(b 124
(b 169
(k 0x11f57bd52b3f513037a0d5e5c926529b6a117245d2d47d5e8894a759ef1b)
(k 0x96a2eaf3f414b1157a2b1b042c255e528854986da6ca12ac9d0874a90a81abc36e4a43a94e331c9c4f4af8d9fa89a2ae7))
(b 100
(b 184
(b 120
(k 0xf740c8e40972cb1fcab25430606889569d063408f23f90640d2520c994293adb)
(k 0x1d688b6d1f092bad4a8193a5598224a88b6d034cc9c1a4db5290655a2a60b9c4c93a8f8632749347e062929921cdd6d9b2ff))
(b 196
(k 0x424932550338c5c93a81982528f64989d50bfc36dd65c9027b9c660926e7135286063f4492851f6da5a99095848be718696d8da0ff3f284d925e0ebd)
(k 0xc122440cc69d1b4cb39c81b6c2b6a538d9644a7a94a3e8181a68ecb899b727)))
(b 184
(b 88
(k 0x27440c953d95e888da739b610aaf4953d36e6a2930323e36a7aaf3dd3136dff3309581a2a92a7a8f8af9a9ce09d60ca5490a4ca666af7fbd4075037f9093764f13)
(k 0x304e23da8c8710e3d9b4bd1fc1ed2a93126db))
(k 0x11758cda12a9936caf41ce38493b3308165a3e4251711495cccdd47c9757c4d3b))))
(b 117
(b 146
(b 184
(k 0x2647f21c9133c612f44d0dda18e24ac6095648d4d1e19e4d4ac50923434b97a6d2229591e388ee22ecf3fd46c31351dd213495675a220e6ab3ac7ec449d9f8eb5252d4444b8e24ca462e9b)
(k 0x4450f9f9429691efd30c06936c3d524392e43d0728475a6a96c5d364fd1f10a679ff0f4844d6a654d2b73c1d1f33))
(b 131
(b 120
(k 0x3f423cd33347c833acf53243c93a4a95e489463b8579c69b41d2f1b)
(k 0x4dcfc89828e7f471b5334dc9cc93d443c6d23e5641d495a4af8d9c66480fe9b1b637074250f9a842a8cad3acab292559d69b3267ee7))
(b 111
(b 196
(k 0x6d4b95275a1e7722e388ee3fb0cad26a5592e16783a2e87cd4973fd2275a3e38cc73fe229b0954d895c25114f5ce2cf1b47d0f44cdd4445263696c5c299373f7f84bbfd09254851b57a83)
(k 0x3fe3661d24cf3ad3b4d41a50f3b84aa44ff444c74d81c522854b48bbfd861fec34fc63aba5ea6a9e9417fa5b1b41ca44ba1e0dd5ea271b4195212e3f4d87161a2f1f))
(k 0x3252723d3326c268da4daf487b3cc30a4a949b39a2e509227dbfc20d0a509222551b3f53d1c49eb3cc930c7e9224b8912862eff3f867cf49538c27f293989acccc13ad2255bfcc94251303))))
(b 147
(b 116
(k 0x10744c951a43d50d3b195335ed6704aa6421d0a34c9cbd958bd12a9933c44cf50aa1c719fa6c95a267aa3e32b0c43893a7ea557c858997aa1a76629d6c9)
(b 146
(b 184
(k 0x34a64a554c87134122a34c97a60906439b4930cf4392a7f94ac31274a892a54994894a9a8d22648575a5a9b)
(k 0x33d2730c7720d3f52d634ed432a49b0a96194a388fa3b93226a99214c51f4a933d1e5e90f41ccf10a67a5a48c5d3733))
(b 111
(b 88
(k 0xc347cf5265031328aab68f9ea9e9864388581c6c8da4e9fc4c30d2a529b24c93a629032d4ad24cc344d0b33)
(k 0x2571f26647cbd25c9321d0310a4bc4e36939dca923e0d3333ac26717488d23bb3c974aa6c266914283bccc693ad2a9e9828f94a2451f1bdfec3))
(b 171
(k 0x11b33c9923cbd49cc93144fdea938ff3ad1f99a1e9d87bb3cff47e36852668f932267214e53f7f9d69d8f73fc892764e95)
(k 0x264a28599a0cc309942bacc906d4c99e5ea4e4a8ada8d493ec9b255fe33c4d91e52b04d9127a1a1e366264da0c959329397a36b262a9d)))))
(b 167
(k 0xfb2b44ca11867aa2627e9b30cf544d275b993290c97aa4a27eb7305fa18e95274af89c544da1e3f9126492661844a6cf544c89b0d2a4793a1fc97224933bc7c2561e4d986db)
(b 100
(b 184
(k 0x274eb09755a524c99e75abcf71ee28f297fc0c2f6069694a929d6438eb4c99edb)
(k 0x28e94a2a819272747cdb1567b99e0af38cc6ff33c99968a49d67bc9cbd1d73533e133343c2755681a3e6d9d60ee30abca9204a521cc62459f3f))
(k 0x1ee15eab40cf715e7ba4c40cdadb8d9dc4c5037a8afa1865c6caf24e4e879b6212e331c0520671041a48c649e064b90e89abc9933e668347c1de0628ce23f99e292871fc931491bcc638a0d5ec3)))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 180
(b 112
(k 0x6b22c7112ca3083338d6911dc28cd65a9164b8ee10c913ad2f30a1478822488f98d9d683a5e1c49b3aca325c2fcb2288e283b58459d6612448663)
(b 161
(k 0x5f8ee45be428e229b0614597e3bb0c29a9b4b4fea48c30f)
(k 0x51d8e8383a5f090c38d89131d169781b9dd2f22d36fd03ba6e66ab9a623b073e5ae970d23f92a4b87a4d841addae5f8491647910f3c984511f45510f13a6a9098d16a5)))
(b 108
(k 0x13b7c9d680a131108980cbc7ca131b)
(b 117
(k 0x29a8509733879cc50aa68a899c857ec342d2838388519dfb1d12383a1e8e8b4c1e22f1)
(k 0x52bcd2125f094750d1197ca22f125c3f98e08b99a771146d0f7c9d6096a2e22a53c6028aa1a30d333c6133741cfd))))
(b 95
(b 97
(b 189
(k 0x107a3844de74748cada4af37d434c75b5514c52d1523dacc0839f8f3193cefab6a9298cd442af34d)
(k 0x2630f44c8d9e72d12d44c0c46ef30d179898a999a9e9b9fa81c645263680a5691a5e9ba3211983df4f39a98f09))
(b 174
(b 189
(k 0x16239d5cad535792068ca82a6836994b1bcc3c10ef3332f2a6b0c0cb7995a36214a5898abd1d355366683)
(k 0x84962b71ecc328284c8c11b0dbcab62cdee56ccd1901866251a3562638795291226a8330cb184c4c50aba4b9129aaaa8ca125056633c0c475629caba528a543612b9))
(b 146
(b 178
(k 0x79d250311420cee99952899ecf71ee8ea4aa512f81a569bc242360692952b1)
(k 0x2c4f911b81a12733dd1329280a1a79a36588a97ba133326e819c284a029596e2fe268310148e2284a56494b12e4a58d8a542626c3))
(b 104
(k 0x7791be4b10635c8f636a0cd3202d707b9c54a328ee4985280962c3)
(k 0x4ce027ca067b25c5348e338fd8e972612244ce021630343d018d9f29592e22cc30ad879fa7c98e4b994772e6466d0bec25312254d2b9091ec8d3f5663dcfd2028cc958e2931d495094654a79)))))
(b 103
(b 174
(b 112
(k 0x3a96e4594e61164ad0a54591a3292c972cca3)
(b 105
(k 0x8e9447f1b48b1af250f1474b2b9)
(b 161
(k 0x10949d394656528d2b44c419728995b1d17299a0689cc452cc2939366ba1ea9a6725)
(k 0x2067b31d34b6a4a99c350922440c61a0a129292e44a14328b99294e194f66b85cc9d2e89c7405149b0c8f10340a2cc256936b3))))
(b 104
(k 0x2366baf47320cc3172b1)
(b 146
(k 0x95c0495a9a98a0697a130f4e4eb08b61c4c212b32248330e069b94a5ca271b)
(b 181
(k 0x61cec42a02aea5a86a6687d0425e9a429632f12586a2681828ac666eb0b18da2687a131d040ceb251e48130a1258912b3)
(b 188
(k 0x3c4c24b25c53a1278c742067b425867c83fb0cb39d822d4ac32d4ad2a4971deae7b9e461aa692845b0e5e30cfe14af73f4974263a6d)
(k 0xf74129519474f10a5ab9d681a13251253da665c92e4490f4352b3e51d3c4db31))))))
(b 87
(b 113
(k 0x3c9843084e3cccca32545062a88a0656a2487a66918e69cbc4898f2838e651881c8c9524d8687bf44ccc21646b24d866999236d0748e1e56c248992a6d96e54916b1)
(b 112
(k 0xf33095a858a9fa6d44cb729c44d0a318b71b48b115d62c86d22c5925c1c958c63ad0a84a065494edb13983a4e8aa2284a9281a8618671164259b47b8da32222593e4a73c47721626a3)
(b 175
(k 0x3fa551d08586a3a4720c5b9467316e9186136d074fd1d61b3c8392a80a226da462faa50f2f1574c7a089fc1e3b0f)
(b 161
(k 0x5050167b6d23565192553928c21e8b5b926479364195a51a3b07)
(b 168
(k 0x232c31353fa5e4287912e9a954740f3414649646c7ba32a4b0cfe187398ec8c7b8ca86a3a8c95a26d730711b5caae4a9034852d5251d4648c8f242cfd86a3)
(k 0x42d050744c1f972891e49528d1d0a388851c4d1910a3ca33117c9214560221f3512c854551d1e5ee465354e4b94760ea5))))))
(b 91
(b 183
(k 0x4acfd46d43167330eb99c5421e6d92a4217ebd2cd0399a87074c41fdf23aa06518f91dd3335d672314a4a9e25988a9ec8b2c4511dd2317da39e2955ac4c167237c9e275a1ea9)
(b 175
(k 0xa90fc89a5e87a6a51952f348c15c86548c74103b3fa065c97e79079a48d64aa2654a06b3)
(b 79
(k 0x19515107359f27ea268ac94a94dd2108095e5a8390a222a941d6731092d8d6678c0c16725839fa3ce2654a2a12ab34b60690ce43c62688a368187e4288da95462a4a34456749)
(k 0x40cf1444c744ca52e4854842fdb652a465c9e2428474a88db5d2144d4749))))
(b 183
(k 0x20e41ca37e92e819d42c47363af299c4d3720e5992a5f946f10957e946819f2aea3a0e6b340e462ce2a1264790c834cc6326ca34860f25)
(k 0x12ab13f4f74955d40c83bc424a796390a0b23ac951140d66113a6bcc4f8f64aace7273))))))),
(b 171
(b 196
(b 193
(k 0x9abf5134051b48cb6a375310f72a3691d04244634a8499fc636290a45cbceb)
(b 158
(k 0x2335d3fd4d)
(b 200
(k 0x37d654149555107a090b5d4d4539164b92260913b490a3788325ce52c48f1dd42454c5216834d)
(k 0x14d4d55d3fd0d2ee9a8a3c4c3e516b3c8d1b6fa024d427cb13a91e49d348b978815748512f7ea370d384b141e8373))))
(b 169
(k 0x30e1e92cbd2704dcfe5e8784d55f4728d62aec4c98a4b1b)
(b 97
(b 193
(k 0x11b2c4c34e424e5e518fea3aca56bf446e5ea3a6ae50572174e448c725)
(k 0x9da4afd4e507131406e69da4b1b27292925379be56913232b2a8a4a1fc3448e2a8d8e523537b4a7287a4a24a7f1bd1b1d46d395834d))
(b 178
(k 0xff079dd7498a4a19e4689a374d044c8d921ec932de7672a370d15e5b98a429fa46d462be5e7285ecc24f9c32515351bf513394ff2d)
(b 124
(k 0x85495f283c8d1346c7ca36b13944fe82899469894d8da3292851c8d2f24d471dd1b8687728c48d0245a8e729fe5afd)
(k 0x27efd44c1b4754bc6c8539448ca3214eb244df1bc67ae85edfb234950710b1b44e9a3f5233e5693965a7307cd8cf65b883d752d899ca83))))))
(b 166
(b 111
(b 185
(b 98
(k 0x89a57574cc8998355e569bbfd3b1fa9d88d26e56e50a4c155795a47071474da2698a471b)
(k 0x162499366f037b947e8b0729fd36498a2484611bd514cca54593f2305158adc458de22ca91ddca1b88b5291a85))
(b 149
(k 0x1474b5233fc12e734b6923f66305)
(b 212
(k 0x123a4c1422d6e3b8a234c84e546422e0e729fc1cb235b64248e3287a766f)
(k 0x82cad333fc63a9a7fa0a91cc416357a3c6422e668aa0e9da1e89a0a7f9fd1b25a44d1b98a0e2bae58ca462a2bbd1d3b48e4291))))
(b 181
(k 0x44d77083db6cb3b4c52548c3958689895b95079da0a25b2553539919fc5754d958a7944c5396765b55d91b7c4b64a9da36378eaa6a0f410e526cc320eb7958bcade269ca36a08abd06471d)
(b 91
(k 0x90c153343d1b12d89a368ca544ce3298a4246a764851b8282de42a5a0c1c4ede682a5a8c90746e826fb1441d397ea664aa3672a5aa08969b495929bf23)
(b 81
(b 174
(k 0xb1a4c15514e55d16d99b1b1937c1ce5687a4e8caba99a4741141958b125c55d397ea828ba38854848329d6e0c321a1e4ade6471d)
(k 0x151484a6a3a6fada7fa5a9ca554117d054646354d5964289a32c5))
(b 71
(k 0xfd82c850f48d2546c5f11390a4a8ca5496a367fa8282a32c520a3fa820ff22eee7f92aca0b6d05055ba954d90a3307)
(k 0x95c7519091368be62adc9346c1fe2692a02a09fe0cf31295258e8a6c8507494a6a4a96c8d410e53f861bf507496464856e2354e37c744f51))))))
(b 136
(b 168
(b 111
(k 0x1ce564996aa89bc097051bd2e48ac48506fa8a32398e550e42979fe4ac735446f4be3a8b)
(b 97
(k 0x24a2943b8e91a86d44534ce609fe86a5a750918f56a46a2458897ac64291a1a1a63263)
(k 0xb154461d1d0146c27299e84ea908c3bc86f14e37c752f37ea32307b4782b11cc11ccea0de734487330516c5)))
(b 154
k0
(b 170
(k 0xa358a671312f6295e91a625887fcde6651a3689c8452d47979867faa24bcaf99c341bd4153cb11633397a37150a8d36428da669186f4b55f4dd1b385335062b25)
(k 0x12b16912f8aad2a5224b14e6bb1348456d868a92eb4a829088a985631b15e9981b656a530531266a3ac4898da4a51c1bd5e60a7c6554ca8c942ee8d4b8a237861ea33551ac626ff))))
(b 181
(b 174
(k 0x106529426f0754baba1051b4d54737ac4951fc2368e8db949789b1c47f2a4de0eb654ed1733058ced476f94b295434ed5d53682096b12948129e3ab7)
(k 0x3fced1b50531225432dc979625bc4d2524606faeabe2670a9e12f7924d198da830504fccd8621b3346d265ba4b01))
(b 111
(b 174
(k 0x7a4652b37a465ba6c4d9fe9aa428ca5c4d9065b9221d52f2448d4bac4435e6ae9fe9a8ae906638c91a8b)
(b 170
(k 0x43d354b52f22c61a5f0d25f21)
(b 169
(k 0x29aa88de90bf50d03ba6e8e9a91d1bd2f58c4c1bdd6a39624b52f1b26b0f)
(b 168
(k 0x1554b53106f4d8fe4991612e75214ef192ae28e8b25dca8d89722c9b2c477a6aa608bd09d65f0d1362851326d2e919c25b89730c514bd171d)
(k 0x25e4ba1f1b3952b3ac43477a3a5a11b4be1a6fa68a3c6e3b13)))))
(k 0x4756261a7e8c98a87bf443e630144c28298c3519494b24ac972c4633cd25a691243d5a2c44322418e82339023f9d644d44a708b64941588fe75908892c4812347b294868fe75a327529d0707))))))⟩,
⟨(b 153
(b 119
(b 171
(b 176
(b 211
(k 0x49dca97a2c91a3ca346c7f0f196a2280a6e8ea4e919238d98423e1a3d889378f2538a323d02c511146e5a9ba4693a66979ca6b)
(k 0xcd44c6c8b2dc0f6898d8a09ad6221bfc73022cd31d28c9107b35ac4bd23c5615323e654107bcca74b92351121821a3a9f25ca32f48b244e72d))
(b 169
(k 0x237372365bcbd534b49ca6296aa693a5e25ea9c4c3faa4c328ccd8d9c311)
(b 120
(k 0x11b1f279a5a3f9cc8f2dc247014465a47a369d04465b01999f214747164919fd3354e3751)
(k 0x50461444e53c51d3e505324989f28e99323099d46228ba472711b58a5a458ea8e98a7994e1538ecb4e618b3348d1b11b809c2889e2539aea319))))
(b 163
(k 0x5962a3a8b47e227f9c2af13d458a3a2e8fa2e225e92d5451d464ff2f428649459627180adc8ea32f9111939f28b911295078ca024051741d7af1)
(b 179
(b 161
(k 0x1072f4b30919d61611662c2e665b8fe95a7e9cd445fa3a04e9c502c52f4af10d3118c8d2e6172d)
(b 176
(k 0x15d08145922579465ed3350d3a8dcb48f22645898db4a34e8c6ef03d4bd1f4dea22bc9d96a629381ed3a6b58854e62cd524574f69d1d47f2be36ff)
(k 0x3d952ff08b83a028f88d9fc8b7fabc50d160fec33852b7fa0e769cab7)))
(b 159
(k 0xf182a5a80c8d2b3851d45d1f3bd1b091c66a216645d451d80be40898dbe602ff)
(b 161
(k 0x1317ca24a54752d42ca70f99882f512f9628f9528a91528927ca7204d751)
(k 0x4b9ad130b404ff0897fadc7f0898da565b8a4abb5191895adc8947d4b08992c8c55e8291a9b1b809254b41ed073591653a9a224c58dd4616f9))))))
(b 125
(b 163
(k 0xf913323c8b8ca4e5e8faf12741ce220b2c1cdef14452f8ca642230147c9d5b941406067ca4422711294e58f889a032f4744492e49c46667c81fd7a8cadc9f28ca183ec45071be667ca2de2af)
(b 171
(k 0x85a7545236728a60718d9ca49408b691d44f92443784bac70b49d1146d393fece9092d4849346d3a4cc16f472053372c2d1b30d23386a2af)
(k 0x25b3348d1b50d134e499a370145c2d8fa96a2e9f9928dbfc28721574a385a7264a7ef1)))
(k 0x8b45c97244588f24b922ff2243ea16f10e24c9261373325c6345c16c9d1ad6311579127c88ec64991f48aa3a8c8c6af78bccb34144760207d57a2c9146622599fe4560a7c859c54af485e2ed)))
(b 129
(b 159
(b 161
(b 113
(k 0xd68107c984eaa74c4ff10da89fe98a2a26a653fc8b434fa89)
(k 0x242449d4af12151a86579f483962518a4d464666a2a5f95e8b0fa1333caff21544ea29845abca79bc6457831b0d129892b2c4af3c8deff))
(b 111
(k 0x484e19a9e6319ea750b12766a9bc4541)
(k 0x9ac8cea9b22c4d505299ff494dc2b94e23ac108b608fb3511760acd3b150a7244b32c66a13ac12ce3a0cd59a249b25c7b48e227fbe4a0a3a7094e0dec1504a7829464887c9e5073bca324622d3)))
(b 95
k0
(b 163
(b 161
(b 111
(k 0x7fc740b677a8dfe5f8b5a8ca749242a2a7ab88c68886f474518de3c98b21b69111e46b0cc633148ba48ba95c6f476327513623a3c94658d0cfa4bae42851635936198c6588fa5f97228321464de99)
(k 0x3a8e68b292631ac9320428c7123c8b62963192e430d123f9723a826d3c9b2fcfa29286b14a32fd16a10fe1eabf2e4a25390237a321d4f2668998c6959fc734644b0cca7165cc9f2ac9bd8a99))
(b 111
(k 0x11511670a2a49a2e519157ab1493a267f889cccf96297211345b85193fcf93cc74116b128ccd26e3e498fe4b9fa9e8b6a2d19524b918a9933463999f311)
(k 0xe67b22c9b1f4ff07b459fea12926185251689a9c3998a991f53b151254054d8ca3a267192846388a0af9)))
(k 0xa496d8157450e93211214eda416516519363085cbfcfe49cfd1907d7aa3293a668592e499324d85b14c611f516a10ff7aa6691ada3d6168cbe41f4f2319464c9061f4991d516b1))))
k0)),
(b 154
(b 116
(k 0x1331540cf52cc09793beeba59c140f69d248aa45532739055992f511fa929ea3d4e78687b01ebf5327f274612a4833d60b3f03abf5321333349d1f48dce8b812b253f90e992a476a0a8aa5e16c9)
(b 111
(k 0xa32a4e73ec830fd334a951986750a4c7cc92a67a13d9199aa32a4ea2471542c1442d528f92e419230d)
(b 101
(k 0x4143b5829399e4c99a7bc54f50973d89a2e99a8683dc14fb434cf14382a1af547c7c609f62435d11f1b20e0a8183d91ec120e2a64a1b0b)
(k 0x9dbf51f45c2059e54c6cc94cc5499a3dd534ee3661906649fae70913dc2c23ea38d8924789964903414fb4d44290664c5464c361689))))
(b 163
(b 193
(b 99
(k 0xeb364fb055839ea36906226d93d4fb61adc41e52999ea8f99e3acc92b9f620a83a767e99e7da8d332b4eaaf28e70a366781d632d730d1b7a861b3e0b03)
(k 0xc34190e7a96eaf24cad2249723cbb06f5796e4792f271470a998c9149bd60623c976d96e7dc64519266da4a7a9767d051c5c775792e4a91ecf))
(b 177
(k 0x19e8fabcb7464465265495e67a26929f715133679d69399303)
(b 97
(k 0x87ce51b4a5032747d2dd190b78ca3e67a4e29a94a3cef4fca1a531b6dc9467831b0ccf369f641cfa0eb4169263132d93ed1e085a6c6517415293663715)
(b 89
(b 181
(b 209
(k 0x834cc6c50d29318e66c95e76a327e9b48c8c6419ee60a3c0c33aabd3249a5276a32c9)
(k 0x5060a97d0c3a9db354a4eb0c357a52cf252809d719041cfd326491e8d846cc73514336a3729365173f8af51857c6c8f3b5d76d))
(k 0x15d40d1b0d94c854c3d1b404976d96e11eeb46d4d81c94af08da655e46db65ba9a81861c0cdb4bceb67824656db40e4f05))
(b 81
(b 209
(k 0x9911b82882a651edb1259aa3703464af0a36199e24e631c51e57861a3cd749d3f0af619fac9063389b257c6d3315)
(k 0xdaa323e871f3dc878c33dd1b3b63e99cd53946423d32678f65b986449261530f1d648a3d056dc941cd9e769869a846cafa4d05193b446e7664ca428e86a0a5ed93ed3315))
(k 0x40d27454af03f9de36cf))))))
(b 160
(b 181
(b 176
(k 0xfe9925d1b1ec8303dc1d3a539528f03aa253da18773d89a32a2654a8c13277368ca0ee6d1f4994495e6d952b5)
(k 0x3acb528ce13ec4e90a389b63a953190a32d53a768ea619126d9f41fdc251a5e9691250489274af46dd64a84abdd1b6d89ca55f699))
(b 177
(k 0xb33fa4f032747d15e839eaa697616a894a4bb9289528c752bccd2a67276c2d19)
(b 193
(k 0xa3929325d9ef0b20e7aa666da4e2bcbb30cf5b98c341cf5a38bdd363703)
(k 0xf518276a42a6aa242a724ac2cb341c2a5926da32599ea2729519d4729d27759f703166216851468dace729ea4205ad74ce4292a93c2c994e825e730b30cb307a81a4e879668f6dbdcaf))))
(b 142
(b 164
(k 0x4e5270b245212250d3041ed5a4b8ceb72bc1c4f71a491218ee264912147323c296ad1c486338ee9990a758589903bc2d4624533034355e0c2b32b47b1541ec85858e24ca5d6f2d)
(b 165
(k 0x19b2d4553b10b4b5263256f070936c9fac30999c81d46785a8d3a5998614697b9d054d4b303392a751ec6d5185d4cc2d271b)
(b 167
(k 0x216975d9872709961a8647a5f152cc16e3fc1e467e92625419a933ac94154ff072bd4385a2b2d)
(k 0x8dced27152dc1469323d2a4cc91a4a9ea0b1b42d0d2ed92b2a925b885aec42d5349a5e4bc6d132de5b03))))
(b 181
(b 159
(k 0x49a36c34f52f1fd173ed433853309995adc549265b851abe7b0b)
(k 0x409fece70a1aa095f1b3f439e367ea4e1465a90a93859c2f704c96afd49e668994654a4a13f7ea929939c24dfb1944c839faaf61bac49a5e12349a652aae88e33a7a868ea1872b44e4afb))
(k 0x39c1129573a4f034f49d3b4f7049beea6a1a5e8d9db0b))))))⟩⟩,
⟨⟨(b 197
(b 116
(b 78
(b 174
(k 0x17c1068e29912318f6a505df473b52d331b44244ebe08631a146d0ca3695c09f6d2195e2f9746fa383e9943d0747b28a642257640953378c64cd130d4f742d0a97)
(k 0x22ab5cad13028c4dc6529ec8a9c6a9a767ea66c3))
(k 0x7d529ec651b409129a04a53d8de2895e4d90a6d984899060cb33ab90b728fa3688118c652347d0ca36a660e97))
(b 180
(b 111
(k 0x88a5c609dd3b1366189a42a5a710a36196a2e8b230842934414b8ee83)
(k 0x519dc971641c5468392f114b41ee8e518ee3ea364bb24c08ee2c8e22885193507146220baa52649b134831ecb54cc7710726a5d82186211eca31dc8d952519325114654a5d9289))
(b 196
(k 0x9138d2d444c1324324f64b91e418bb070993b986af9361135726d2e54abc9e818d1e3125c77054a3c627d7ba3623d822528523c6f25d06db)
(b 212
(k 0x894353b3dd0327695c3c2bd3b9fa0e98c45210a95a8e213459194fd519ca153113d91f0b0389b4591471e4b992549c61c6c956d3144512222972a4c1579b71b)
(k 0x1dd0b25c6123c9b12e4dab63d9b71b49d2b3f44785a8a26da0c8f958c132444489a39c46d18636c3)))))
(b 167
(b 176
(k 0x98982a3131889ed2d0e54b8f6a923c8489bad48f4ba766cc4c516dea5a4a938614ec5154d37254f6a79cab7)
(b 180
(k 0x5b9febb8ee73a4e210b73fcf6bb906519ce938b72ccff0b73ec9ed647944abaeeb58fa16f6b93a5c0c24798c1624f4931c8f88906106c32b2889eca323ca249c990f4c739c711f52f5f)
(b 192
(k 0x109b5ba4db3640b91cab2633650647b0c9b082dadd293936b9a5c3084c902414b986598fa051b5aee619041fe99289534b96693c1ce2b7)
(k 0x515ba4e7b1fe889322888abfcb3af89ba93110889075b72986368f630d7e4ebba7ee9))))
(b 187
(b 176
(k 0x325463d9b50706d64aa51538cdb12e4e8f61b4db38c9744ccc8a9114b60e4a88142497519c71304c91a9717946976719c60e2a7071853b53d33254f6b7)
(b 155
(k 0x3253b4cce944d591024c9724694b1115274a26889b69704a9ecc24ad2e0a595c1c9b25ce2b7)
(k 0x28e6731c95424db25d1138c444c789a9a71d7ca9a66a6a82829333a4a34ace3a39b60c6c31ee772705de132b82a366da2228f0757d111ee94b6ce399a26ff)))
(b 177
(b 176
(k 0x2753920ced21529244b4a628a992d93dc89952999464ce0f11071889c68aa624a92e579cab7)
(b 169
(k 0xbba7e83dcc68cc415e712d66695a0f4702debf3398a2651c451b)
(k 0x1514c54942497192b9b06a9ad682a5a4ce7620ea58898c41a76819b284a0a9692e7b95f41d33889c41ed5918c7728c856489d8e2515ba22b3)))
(b 192
(b 116
(k 0x6db0cc92649b07382882a2ae7aba1614973a530b2060e9721251e2a426d645586858378a2a5252a4a124081636a649d08290dce2dee785a5e0e71)
(b 98
(k 0x22ac1949a2ff22648936969d28298264b9c1ea1236a670b)
(b 206
(k 0x10b10593a16832ccff1328994682a2a859dc187494a4a220e8930c45649152bca3609c49b)
(k 0x1ce83618ee36a2a2eeff6ca163910630818d82c3478b23bb6c0de715793a369d2998a342d0744cf3455822d6c344c61e3c993a48398651ddd9251))))
(k 0x28f094ec2468e60b9c99a4e3f5ff11)))))),
(b 164
(b 96
(b 165
(k 0x57419cda9ca5e8b9499987da5cdd49507a5cb4ab117b4899da5494bd174a5094c4ce52d3759c9551cb33b9571b)
(k 0x23b74c743425cda18a661ec993b8dd4949925c77234d32d40c73a2a9093231606ab))
(b 98
(k 0x49503b497d3d304ab3f41831536a74a8a927da1a1fb1596a12af2ba4aa1a4890d10d36a341d212b9264c16498e89)
(k 0xaf4d5151449d2247b26e852acc50a13765a46c7f7b9f24e956629124a4a545d0342592a30c14e99624acb40d094287ba5a8aa747f295b29a98a11542966c14349106d958ca998ba0eb25128f)))
(b 165
(b 196
(b 84
(k 0x24c8706d4b93a4a92d435b281cc4854d45464e9684ccb5b269c1c5592e6990e5691ec5057636d9499226990234e12e3)
(k 0x21c8f38cc541c8da723491e83a4cb1067274774b8fe5895a5ea7220e97a132746cdd1dd3923d266d))
(b 84
(b 212
(k 0x1250a19290e8b939495074bc9c8f2c45369262a623652940c9d4a86c92e9383c6c25df64ea92949ba42a727388765cb4f9)
(k 0x52d5d5150947d39077a3afe9799643cb4376d292a3e94a129ca62bfc6c18da6188da4e9625e9471dcc525d272715d658da58a1e84a72444b1214e74c5393ecc50e348a6234a727da5da743))
(k 0x27425e4e05187a4c971dd466996247826307ae99d491bb39254d38d9f225c9d071e7e1273a5a9b90ad312e52ce6866d)))
(b 167
(b 180
(k 0xa13264e84a5c7f3e515107448e23dac4295127ca728aa6e84a5e8f)
(b 188
(k 0x254488a221c891b4d23b9921fb1147ce5324fe3da8ca527460a22649124bd2d324a59130750c7ba88f94266e72a5c2762a3b8f62a9ca2646d324c11ed128f)
(b 204
(k 0x1092aabc9d2c4254d25890e449823f93a7b1824c90e489c6a484b95ec78885534c9d21c4dd5e974965a6d)
(k 0x20e970652d2f4b12b44964e87a227ca722bd2538e5aa31128f04ecc54b4f5229798244a060d2931fcbd2b48f8f84cb1c7d19c2654648b4c89254a5274c13e6a67b))))
(b 166
(b 84
(k 0x38ca9a9669cb45566686aad151153fb044cd8222ac19ea924cd1563a1b11)
(k 0x4cd1b21292a662671145525369678d888a66892ad1583a5c1126999a4cbd1fa293093f47ea4b1191a76b1956a3091c452534a2a84a768984b9dd2211344c45051fb15609568f))
(b 168
(k 0x48d03103454f691b050d4ec21a8f544af99886a5e4711)
(b 154
(k 0x31a6a62aac85304292e3254cb8d962508c64e9835305b2acf65e942a890d38e2333)
(k 0x1394955d49cdd0c95185749ac92acc1446365ea1f2344c48e928fc24a69824b956629c6868a8c35495153d41e2333)))))))⟩,
⟨(b 175
(b 113
(k 0xf653309647f048d868b2c91e77a2715071458f647877d66267499a89)
(k 0x12346c67aa33749c186a5a094c8944c2928b29a6e66892cf44960f514dd1549e3a899e44966a459a60a68b6392a89a9c5251599a56b2a464ccc334e26e7))
(b 159
(b 113
(k 0x30a2cb10bc8904493b6d23e0a7b94c1634122e0219b598384cd170123e3a8a8c32c46143c8f829d448e1e07b30c6d0f5448ecce0325)
(b 120
(k 0x9d4cd5b13343d16a545c3e4834ec9489)
(b 92
(b 81
(k 0x202c334cef18691c3c404d347899c058658a7e22333455f335)
(k 0x24aa547499a3a779f287aa26387930c43e0a9998c833bd4a4113531d05494ae6288aa1f0512fa8a668ac45253154a275214fd0f294ef4563a53))
(k 0xea971ec8d1fc89294a30e94cca63aa0c37b0c0ea778d93e47a1e1e4a7589861be37a5d250f2b130ca727e6a7d))))
(b 199
(b 71
(k 0xf78aa7a674b50525c8904592f3744e22c74941630788a368ba2696a2a929e690ada9e9d4588f9414f33dcc22228b3ccf799837d7311414f344d8677a94b3)
(k 0x5316220f253cd11398b69e4f329d44539e73d2da9a99e5e8fa829be539662952519c95204b944dcf15107629be79a0a59a2441e4282a026f88ed25551012b94e779f36d888571cd2510c817396675))
(b 103
(k 0x4ce0edf31531075368f645a2641cc7538a1c1dbe1122f62c842763a8b98e6786b18d2e589121128aa928b1fd4a2da632f49d3ac4425d3744e2a96879c450757541474eae7)
(b 207
(b 71
(k 0x4d5be90c1d0123640422e67071ccf330c52aa279c3e4ae72667cadaa6a0237c2fe6e66be55d52a42799df110579098e1ce97484ea9e9121ce6d0f4d32c421b0ccd44cef52c14b3)
(k 0x1056fa2ccf12c6f1e43d9be528f3112cc226a592a0a1164bc1cea80b9c31d2127512378d698a3a79962599ce81))
(b 215
(k 0x12d4753d505153cc63a24e72c445eda752cc0978eb7cc53a89698c891d64292852cdd4d4743b45425d9e5e94e753dd2588966101a6c9412a3f92c550508095e4a52a82889d5ce73)
(k 0x61444f31ecf72c4b3))))))),
(b 155
(b 175
(k 0x17d25e6d9464ab1d651e55d015d8723bc9069bc7422e0e28c8d2292ab3)
(b 168
(k 0x4b4618a6c6c8b1fc5927c9739c94a143cf7061a0672b48ab9cd463cc7451828df33547549594ea4aa5a2af1d48c274b4b328c59a564b19)
(b 112
(k 0x51c6c98a2a28e268cbe4eb254164e63d97231831cad2528519125889669aa33333a8a722c23ca3219145715d2183ace69a6389c1cf7)
(b 98
(k 0x699430122a23a573992a50be431892a9a631ccea4a97307)
(k 0x839e6324325417d164a94e8096a4f9cca1119aeada80a92083c6536bf2b51d2ce26a7821a73071e5154449543cf340414e9b83a2246d332ce0287829d676320d1d7c9cca1929ecf7)))))
(b 179
(b 175
(k 0x13341c56e362268dcde7e28f8f6154955662b2bfd230dc1e4893089ba048d618fe4549b1fc8922d1d39a1eb3)
(b 113
(k 0x39c54a3086494c351a66f90a651bdc116b1ac856486b12262608921d664b07)
(k 0x17e7d044e0e6b10e72c75b5254c4f746420562928a33989b3e4a320d01204ea99c744760e40a9aa48c629a74ff08ca24813dd8e133acc95215a5492063a505fe79)))
(b 113
(k 0x384c24311d4d99e70a8291a9289bf5373e4f71de7ba6e2ca2e24ac334d3780845c3c7b30c9b1ac8d3be821470104540912db0fe951164491e229364a9e66a0b3251fcad4de3b09)
(b 107
(k 0x13528c950a350a7204e811cca163a7a4ac84eb1593aa7a4ac640b281285fa1175b44e0e10775c95138ca627b9f31d)
(b 101
(k 0x53075409427f8fd0ed071e517584578ec85312823aab216d0751c7d4fca348e3a4aa6319)
(k 0x1693abf4735241d4f71925ca4892a6c8f28c8b3392e2995a9b901234a327c9b2b5372b95b4dd251bc2531))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x60040100080000000000000000000000000000, 0x40000000000000000000000000004824825b00c2000000000000000000000000000000) ∧
ClosedState 279 (0x80040040300080000000000000000000000000000, 0x40000000000000000000000000000022a21a00c2000000000000000000000000000000)) ∧
(ClosedState 279 (0x40440900002000000000000000000000000000, 0x400000000000000000000000000008a0829a00c2080000000000000000000000000000) ∧
ClosedState 279 (0x2040040900002000100000000000000000000000, 0x40000000000000000000000000000008823a00c20a0000000000000000000000000000))) ∧
((ClosedState 279 (0x2000040040100080000000000000000000000000000, 0x40000000000000000000000000000022aa1a02e2000000000000000000000000000000) ∧
ClosedState 279 (0x2000048040100080000000000000000000000000000, 0x40000000000000000000000000000022a21a02e2000000000000000000000000000000)) ∧
(ClosedState 279 (0x60440100180000000000000000000000000000, 0x40000000000000000000000000000020821a00c2000000000000000000000000000000) ∧
ClosedState 279 (0x8000040c40100002000000000000000000000000000, 0x40000000000000000000000000004220821a00c2080000000000000000000000000000)))) ∧
(((ClosedState 279 (0x60050100090000000000000000000000000000, 0x40000000000000000000000000004020825a00c2000000000000000000000000000000) ∧
ClosedState 279 (0x8000022040040108002000000000000000000000000000, 0x40000000000000000000000000080000821a88c2080000000000000000000000000000)) ∧
(ClosedState 279 (0x400040c40100002000000000000000000000000000, 0x40000000000000000000000000000220821a00c2080000000000000000000000000000) ∧
ClosedState 279 (0x2040240100002000000000000000000000000000, 0x40000000000000000000000000000008821a88ca080000000000000000000000000000))) ∧
((ClosedState 279 (0x400060040104080000000000000000000000000000, 0x40000000000000000000000000000020825a00c2000000000000000000000000000000) ∧
ClosedState 279 (0x20000048040100080000000000000000000000000000, 0x40000000000000000000000000022022a21a02e2000000000000000000000000000000)) ∧
(ClosedState 279 (0x100020040c40100002000000000000000000000000000, 0x40000000000000000000000000000020821a00c2080000000000000000000000000000) ∧
ClosedState 279 (0xa040040120002000000000000000000000000000, 0x40000000000000000000000000000000823a88ca080000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 130
(b 181
(b 112
(b 156
(k 0x3d8e327afbed0f4147fa1a81bad7725c95a1a8284bc4c7d7d9db2f097768be0bf3d495f6a4a1a2156b0b)
(b 116
(b 84
(k 0x12f769d707384598a2a39c27f9c6a1abf13)
(k 0x31944c31948104cc2dda89a5c76a164ba06899fe7d93a08576c1d0550cb340ce33fd133ed32711d6618964b91a5990742cff42895bad0b133759ce9da270750d3287))
(k 0x13333384970b53ed524c92e519ce10d54a14a5174a32cddb0b2060996cb852b44dfe68a161edf69d)))
(b 152
(b 169
(k 0x24c2931724db25ba829cb8c994c4499423193237c0cfb1055067a8892690a52a51493ed3a49d6edd)
(b 164
(k 0xd12dd3523495284b52748f07f3d94ab3036a947f214b37484b90e4507b21d4aa096c852cf335b93a990be3d9964e94a4c8ee22f63294e32ce4ecccfebd)
(k 0x84a26a49668697aeb344e316e5ea8686966ed1c65997a99a47030d13d9269a87b5e96a5988fcb51348cb34c81ed6f1f08f74ac691c9d352f4b307b23e4e59c4d4afb)))
(b 147
(k 0x48c59d2a49c6cff2dd0726611784a261662a06939862d282cad6eeb032a1552528651dd2b4982d2994285a5330b52a7b2b47d6e61bb424d171fcb79185bbfd5f89858d6e479472b1dca945e16fb)
(b 167
(b 97
(k 0x246e714f44a2e8101fa264a8ba929910b45d1284a4a42ce94b966d10938590b4956e82a2ea5)
(k 0x225530b2cca10b391a06689264ba7444a5a339264b9fe9908951874c350b19d2e4362e10b54a24b759a1213f7aa56b744d1742d4a81))
(k 0x8da85474edce7f9c675c0cd941d2b344a542ca79a28199639cd1929b217a74cfccb4ae1252529424d909d31b466652bd4237097583fc0d29424d917acb265eb17)))))
(b 169
(b 116
(b 112
(k 0x2749925c912144be267b1133193281a66949228720e859541f6a523491439c62a9a3391071b497294a25ace220e97214a52443df0a86a626ea06689224b98d0f27)
(b 147
(k 0x8fcf43ee27275450310c554e4254ca19e5e28a86838ab0b)
(k 0x25271a94216fbaea528192b8485da12ab4e4d94a52799c3443932819c675903264554e4ab2961e1f674a949940d332ad398988d1a4a525c4a54a99a1236a1e4ee1)))
(b 156
(b 167
(k 0x4bce55d4fc4be7a95a629cc4c4dd093b94b1f04eb052ea0a125c97727)
(k 0x2126b234a52ec1e4a59f8fe47a22628948c72b49d2e4eae49312b49d3143834656674a93a4852b0554ba8f2743d1136ac40db1198a4286a2622739444f58189cccd2b09931cc418d1f2724e12e1))
(b 101
(k 0x374e106d58a3e2671747d314452981d74216fba9ace42e2e9fa561b5034cd6270c9c70aac45dea293173d6669488bbee3e6e8b13ed173761677)
(k 0x99a365118686c5c970f54b9568da264a986b9216dd22e89a1e8dac62ac392f4b326666e1054c5d334aa0607bce6a68bc2d1b4ac776e845dc67b70a4cb1))))
(b 175
(b 156
(b 167
(k 0xcf5d2548912a5a91f0b14ab9aba989272739d0d099a8a4e3b83ba64b149ca531823a6512b3)
(b 152
(k 0x1724994af70aec8d4a9695642a6224e871dc7f23d2a994342551e12747a66632250eb3)
(k 0xb349c59a4f2324c1874725d2a4349915527918414db2321d279fae531256434a5214b343890c9d2b42d2ab1)))
(b 131
(k 0x9a97a93c34d114a4ab8448cda43a06085a14a2a975a7e95a260f2bd255ea70ae4ed)
(b 116
(b 112
(k 0x2652a81c4c26aed83898c9cb31c5d7330ed438e2a18ab0b)
(k 0x13f42c2cd337aa269589fbd52b0894c94b0b7da543de5e83a46899ce819da75b743ed4a558aa0cefb254e340cab215320f6fb255033d566e1))
(b 171
(k 0x12e71932b921a73a6a266e73ba42558b34362e9512a4c9c6e1093c8d0b3852a932c41ceb9868f542c91b9cb32c4e34a9c289)
(k 0x8bbdcfb2262c66252a66575da95825573317a9ce9182a4991fa5437546a52cdf689)))))
(b 167
(k 0x93a3c2249545e46709624e92693c0c449c25d840cd2a7a652a9e843acc95589514a48949c708aecd4fb3d52adc16ebb4a854d749552972498145465493a49d4dba21ca958a2f0b)
(k 0x10f2b2550d38410f5d435661236ea54b1172409ba32ad258c35ce90a168bc0c1ce892cd626e82ba98a15ba90a24c58595665bb442cca4cd0b8baa68fa428696e74885adce958996f7)))))
(b 169
(b 112
(b 116
(k 0x48985f671a2a4ac4ceb3f50f0fa489127491a5d881a2b133f52a87)
(b 156
(k 0x20ab93452d0a3cacc6c143428f2786a42eb3ecf7109988fb4dc8ac84f7939b711)
(k 0xfd8abac3f51bc19d61071b244fd3aeb644d27115a4c6d174ae8e08973a0c911dc818ee3695238bae66af3dc4d5113adee579c61c6832e49121d0323636db)))
(b 147
(b 116
(k 0x4fd3d86a068f8ca49bd5270874565615f051bc512547b9f8cb13)
(k 0x1ee3f90a9fa2a44a3f0310a11731bd485234d910ac199a2a7d86920c3b90a6c8d2f58fabc4d62e73a3682a1290a2a939f68f88720caf214912e48d2a626db))
(b 122
(b 111
(k 0x2670947c216120ee6349c8549bac7f06f84aac226db84a3e4490a5242929384bad1f44ce399a0c296268d93f7ea2e09341bace399c44d9)
(k 0x22249bac5c91a4393f21d3a8a9467188d97d312348949cfd454e349c0cfb11788a3e8d843a948d89a06db0e25a8f63f8f740cd14990ee9))
(b 117
(b 111
(k 0xeb445134ac770ee969564fe22fd47c4cd7b9aa5a7da228f888ccd1f9586328c0b9fc85164871333b90a289d2839fc240eea975922889067d90f17)
(k 0x851e491848c64e88fc246d21cc538d1250c0ca53ec7e98a304eb40d1f9fa227d92b0299dd4646922478eb4490f3f3ed1184ba427f1152a52909f6137338ba06db))
(b 97
(b 182
(k 0x6384bdcd10de96a3e949227dabc18d1f298545267ecd485314a91edd65d9221339a94def03)
(k 0x4fdeb032ed1f29427eb784ba51513f81aa257a2a6cbf424d2d7a9ce1ceaf40d56949227b89fbd50f5bccc1d3095b9b68aa1e16ea52bc7b2ee3efb))
(k 0x11adb5251f344bb38cc1))))))
(b 156
(b 190
(k 0x29aeb2f70d3dcb757d2128e51d2175a82969eeb136d114ac2556e8fa5a88851a0c9124ebe7bbec7ba065c8f73ad463dca5254914392717)
(b 113
(k 0x7ba1a93454894ac4562e5bac428e889dd26bf1155ba227b912fb)
(b 134
(k 0x4344fd0d21546439127dae4a51058f9d67e841c1656998873de2e95)
(k 0x4fdfabf07ba5477226ba8a957172dc9085bca5375252d4ce267ea1e123494b45fbac4aadc5caad159fa22245112dc4aa22894545caae56e7))))
(b 146
(b 167
(k 0x56e1f2d2951f091679ce93a6a2962249d3f5bc4cf7)
(b 158
(k 0x9545ca947d3f2fce34945889ba4c812357e12549accaf295ba639c71b48410a950c4738ba4a73a422bca34d4b3234a5127309029b2d57f13)
(k 0x2374922287a462ce2e55bb412743d34cf294bf1739395255cce2ef7)))
(b 116
(k 0x256a5224e326c55e567e867abc879fa1e27ef544d1f7da4293a542848d9f843c4c510f54a32865145662569fbd4eb33d1f454fd49d2add0454fb38c4d4a4a84aa1c89455fab1)
(b 111
(b 155
(k 0x1570d4a4954546f13f81a5add0777ea068aac412b1375a5a889fabf4ac41891214a56ea7e1229b5c83bbac8758956292eb444ab5fcccfb)
(b 134
(k 0x2571f10d3b9629992a4dbaced)
(k 0xbf3f4ed2c411541d24ab7a8fd44d0345c5f96333759da09bd1e3689a66eb244ab3b4fb3523e7e849ccd3f0e23b81c666952147d1341d4187d4dd26bf099a94e2308da3bac5d727)))
(k 0x95bd4fb45c42b744ddd64192abf071bad7244a4e8b97e5891a49820cf71c527271fcab099a249375b9d1f4a8a3254872fc758a8bdd378b89accd7e8f83ba4ef728c9147dba932c56703))))))),
(b 155
(b 132
(b 166
(b 189
(k 0x1293aa026f2dc931064da225291e7f0758094a4191ecb11b82a024493f88a4ea316b5ba3e89a4e4da02fb)
(k 0x2332b424a9c4d1b4442ed499e88d9d54f2954995a1274c142a6a3589263f996749474650144666f7))
(b 131
(k 0x82adc3dcee49c6c92b95331b4ad12d8fa0a2031b7ba129b085929ee9da0aac9c28f)
(k 0x4060ab13ba52a3254a53947f11f3787e518f29b2b49311f3950699883c952944d3d4150147d62b723c1fe8f4fd33444838f90d4243ae1a888eab11b493153425d67f9f63aa3e4e7aa0ae9)))
(b 167
(b 189
(k 0xf541a76f949cc3304b13ac7ca024fcb125e267eb4c4f54e949961d82c64e61a126375853ac4f923c993aba41e54a3a90e14a6321c7b2ec187065d9d52a4b831a6456a551f26c7925d62b7)
(b 173
(k 0x2ae97c4c4b997273ad214b4425494f656f916d90a1a2bc812e67a1f2a542457a7ab1a49cb1f)
(k 0x12f4a52127a5ca531f13d3e972658aa9734949d3f314b78fc34f903ac7cc317eaa7c87caed8a939fb2d)))
(b 152
(k 0x12744d051ef1b4450f20a5da329487bc0513699969505dba6268da228ca6694a3e65cfc2556e87a7e93a3647b1487a663e94a7e8fd1bd059f89b414978d882a1c5d25d62af)
(b 117
(k 0xa31fd054f4894249492ab498a4489294e7e84ba50d25295a129fa1acb083a4a22589d69f84add28dc2428d0a4bac4e58283a52ea398a833ad1126e1aaf)
(b 112
(b 111
(k 0x43c349526451906b2a8a4b9826f0855192a759138692e90838c7d0d485534eceb44cdf05)
(b 116
(k 0xeb1d6449364b90f070ea3e9ee75a0a95)
(b 136
(k 0xa709fc94ea31a549b434793dc9704d14982a4a3ea227595a42609eea3)
(k 0x20c2ed2a958484829537880c15213dd46750eb95a7e3c81bcea44a532b4852a889ee1bc25f05419d67b98c31a22909027b9d546e9))))
(b 107
(k 0x24b1b075378f2233255198af9044a0c7551aa69787cd25792ad194252921c934464a7596f2b09fc9d1e3b9861073f6996f0d)
(k 0x634951313353481a4ba53d075cfe925dadd09037c94c65d902cb0829be925b90e3e90aaf)))))))
(b 169
(b 167
(b 136
(k 0x18e5b253849b504e525d172e4519323795e4b9f40f6b747ceb4a8379dc871f4574c87d4b936b1)
(b 156
(k 0x8aa55df2f4fd2b2dceb11e1068f24cb7729761c43a92a41932631b4af2dc47a5d631f075929765b83ac44632dd62528589c2832dd2f27)
(k 0x27ef51624b9ca8984bb94a50833792eb18fabc1bd4a7293f1b52a4986f4d9864b887254971d47926ca522a7d136a5a3e4b9bd62b7)))
(b 125
(k 0xd3434f5414e94a41b4832b5325082ecda994991ee10995b9468d849c9ca3419de7291ecd1299c94228c20e36975791eb9)
(b 119
(k 0x335d68f075888de7092eb10953dd628694a4992ed31c23699a728991f4891bc7558926b7)
(k 0x29315384af4fc654341eeb174b3425c4e69912b908f589268d9121992e5594a2dd172bcab3852a0c72b34d1738441d624aadc9b05c9b51ba099a8b843adc834a4990ee41c7c9758abcdf05))))
(b 134
(b 156
(k 0x212a73850d1154b8da3a8de8696efb2243ed068894e66bbc415325692e508992b4a125df6e521a4297621aeb4ccef888cd3be0a22a83115319464bc9df68f)
(k 0x172773eccd2b46f394668f29b01b652eb429367d92e37ac40fb4abd50972a1e3e8da07153bd5094cd0d2052d1b5362ec6f3eca71133d95a9506f3aa6d62b7))
(b 183
(b 167
(b 181
(k 0xe53d54308f3e5ca5898d133f4a1a267ca3f0114d52b84a19ea89a5c3e50638a3ea70951f47592b144aa4a3a93f7294e18c951f562b7)
(b 189
(k 0x37a52b11f41d5ae9fa52cb165318e6539429e9434f4fa2a73b4f44553c9b3ab4c55e7a8394995a2296a9e93a7ef9)
(k 0x2a6a1a1ad33d5133e44f6ca265654a54332cfd1d53d37a267cd542cabb699fa7ca1ac5)))
(b 131
(b 152
(k 0x266ef535450cd89a9b2d11e7788e378ea3ebdc42912237293d4634bc7d1478da8697d9666a69fb15)
(b 132
(k 0x45c1f61223c7d529ca378f545cca22ea326c8f444a749099c5d297b9ea8aa028710e80a228bc4c55a2e41a76949ee7591e14e473e62325)
(k 0xd396a66b2c5cf5405150eb86a7e8b93f3dc95c548f31a9c7d0852ae5a7b855c54753de028f840d350d494a74fe22d7)))
(b 179
(k 0x2c5256999a4729a5b9f255a04af3144ce922f9ee7c956629a30d0f9929a6a7)
(b 191
(k 0x3dcb70f92c56e2f88db84b135cf53e4b78aa143862a7ba4a8bb1435e02a4a0e92a562dcf966a7e7b858addc26f1d62cae13ae2aa7)
(k 0x5bbd4e13dcd321a7ba0292886d953d4056e7a9f2bb2bc3e4893360299a3e5b95e869d621ad37094e126929ec809d670ab297a24973f62ac5)))))
(b 190
(b 131
(b 85
(k 0x12ed7066a0c77a39264956f1723c9292eb596efb14d4b99a499424a9f6578eae1)
(b 71
(b 173
(k 0x22e8353c4c951b43a96e519f23691f4451ecd)
(b 167
(k 0x84c4c8f444e5013e923f5392e2dc831d44f4a88f25cdf25)
(k 0x4552b1d25bc3492a5614655d248f43423d4f25669ae4bc452f0cd929477b92a5ba66968a4a9cb78ac5c47a2266a265ba829ca7a0f68f44c932de2ae1)))
(k 0x95c150d35d3f4bd2911eeb133849d25bc5c5254e749d64b89b5bbec49946478de429361264dc262ecd)))
(b 167
(b 116
(k 0x8a858c554e2795e87058c150e951b4c51f4454f9538fa9324ab2a52162711a62a7ca649b05899cbb8289e9298a378fa97)
(k 0xa4a9ce10b18a92e4da9a49a1a3ea5aaf12544cea8892e9dbe425e1a4449331475634974f64a0ee3cab2a30a6c25467098c162811f92650a1227a9cc505717c99418fa62a5e2ae9))
(b 158
(k 0xe2a7434e108aac50a37a1a62abc6692a5384be66871c52b5898686adc043aed62f73162e29cc58a8959c28f45c7d2e410b498aaaaa28fa5ca4ab14b6221774d3152529e1ae9)
(b 173
(k 0x18c0c63f58a5e1c8b11b4deaf29c28ec3958b14ac9323d3b1a497a9be453870a5c991c4de8ba5eb7)
(b 179
(k 0x1ee634a44b5d25780c6a7c3a37498a97341053d6e2a5c95e86cbc58858cad2d434cd5794e9492608f66a1a631498a8ea95a424c8fa3695e86ac4b974912a3)
(k 0x11529e52628ee5d88aa9d1ee90994a5625398a8aadcaf))))))
(b 107
k0
(b 99
(b 204
(b 167
(b 181
(k 0x1625125c3a9c24b95e07ed31d622634043d92ec504260a67588da4a98ab7)
(k 0x634b4c50b2a533f82a1262a5a3eadc4256e3aa5a13f589871f45d094b4ef82ba4379654a425cee5898c62a227592972d3))
(b 173
(k 0x61ae48326c6d08f9bceab109fcad6270adc8b98677a1e4ac8ba926f204b948529589c2e9)
(k 0x14980c55253dc2c56ebb1293855e5b9ee92b145896e7b98a24ad7384816995e34c895c85307735e921d50284972854862b11)))
(b 167
(k 0x30cde62b4c2532b3a5136992e44c83444757cc94af0d21787e588ea4787f1ec9b20c8f2c4972b87b25d8b15)
(k 0x1b5a70112580a0eb13e43ad62669c27baecf50c36b9ea7599a708b9525292862a47b14699f212544d249095ec52ec816b9251f5622c4c52249723d7311)))
(b 167
(k 0x3a4c5594b5889d94752dda62e91e147112dd9680c941d50256a027098a4392a4794a5b92f15)
(k 0x3152ab7454af0b98a8c66b976408ea629121156ba8d5e5bc4410b1125d015c8a34552d3d44090e429565095a5c95e47c45ae5b9d605543d1b80a8c8f2dd9a22695444f70b2a052e5094b152bdc2cb)))))))))⟩,
⟨(b 161
(b 111
(b 178
(b 92
(k 0x1f49350c40dca548826127c286a33a932ad926549fc3e676a1a6640d2150ac62fea4c2d035ae5a69)
(k 0xa1b34aa9f1fc831469307d264e7394fe1326949adc24cee3faa4185ca2a8822c863c6450e227d39c933f9924f83ea32a19d46116cc9132909aa73a84d29b))
(b 79
(b 187
(k 0x2166950cc939c433d4285326a9ce9b132458fe739aa570b94d9264f9325091626c7f27c8b3aa6e7d)
(k 0x10342cef23af92645067e378927c92a2dc54a10e73a85e6a87522d3d354b6154e726c8b2a4d54a9323e8de2148323437a227d265732d))
(b 200
(k 0x7f25c592647d1dc4f9264c92ecd4cc8307d838e24c850cc283ae475264e54b89949942b71262a8ee7caa486a227ea7e8aa0e0d30b1d65a1d46941c413f4fa293114c52d485f28b)
(b 222
(k 0x458fa50933114ad03077548ea4cce44e662b4a931503ec453e4996e20e993f885c0cf948cfd44475459072d13230906348ee242919fc835197e455013f5274987a9dc7f41d5231)
(k 0x3ecb60e7e9f250cc51d1731112a7a8de8ac650d09b28ceab6a869b9521fc83235aa136b91d4a14cce44352b4dc997aa227e826dfa46942f5a1a4f21)))))
(b 119
(b 117
(b 193
(k 0x38b3465134a51fc9518c7727c3346b859aa11b313ea8ca9)
(k 0x1278291b233e533254cd1e425d6e4794654cc421e8f28e165b9522dca941c8f5a5ce6ace43e91e778fe075479f4711fc735189728c8f2a4f321))
(b 105
(b 187
(k 0x14cef08298d9a8b2a4711fd192344592e4f9e414cfa3f8e2047874823898c6714d1612506c145b05bb494c7908b2d8f229c64eaa3)
(b 199
(k 0x3ac6428e4a3d91e2d9de668f3352329b842e0a751e47192a541ec8b464ea5499a87c34549464a99a334a9478a3254cd3bcf61052d8cea302b8c87ca8cef8298ca11e51749)
(k 0x2924ab9d3b2a52512da4a1a1474951ca91d50d41434a55258cd4545)))
(b 93
(b 187
(k 0xbccd10b17916a1cc4d539c01b7951a625099a571de92ac21fb2514ccd0ce627d)
(k 0x1390b8c2ccd9caa32515c7d5753d065a884d1953722d2a54cc40d7359ca8a47aba39943034445162277a4e73a1e8189bd153b5456d40d2524e92cc4cd43e730d))
(k 0x1213c83fa84a31e50f54b5448ca33353e12e4491f0d549ac9511e51851c84cd0b31e94282ce61a4a866a7ca3254a1819160f6572a4611ad073bc958c9d47d))))
(b 103
(b 160
(k 0x859d4a949d192cd3b)
(k 0x2dc9723c7b1255b98e86a06548f6529e41d62246a064c8e787898aa4533554931ca52644345b4995319a885296c439683a96632a4ca52a4999cc1c4d97e468ca459263d952a3))
(b 183
(b 211
(b 81
(k 0x10cbf1e495051be463230933594a2dcfa2da5b4348707)
(k 0x149494d52a418d52929ac208c6548b621a94598fa4fa4a6a83ed24bf638a49f46b18c791bd4a530954d8fa1ac7d294cd9f86f255a610d1699))
(b 189
(k 0x4b5329529c3c8c69a88614a7515c433248f4752a27e6b5399b3914c9f96e3c99b21)
(k 0x969d4991bd9929c7914d7558cc94547d225211523a8a6518f64c99b3f0549d5f22a475969922dd239fd9c4ca2ab4aea548b7264a99ca433b0e58aa0e06b49c1cb729672aea430f)))
(b 199
(b 79
(k 0x166184c99885e8e95a9ea542352b0329d490754d97e45b1c10b5bcb5034aa9251a4253b5456a5a1d5317c8ae45a644a936468d644851a0daa26d32b9)
(b 117
(k 0x38a8c612b4771fc28d7d969f23c91a4499252bd50f4cc4bb343e5cea907f828b624afd27d114c5f21072743c99969929b)
(k 0xa92949920e98cb4c70ea52a1b5107e1faf94698e3a94f2512521ada1524cb548d17cc79884c5f29f334934b4a9324d6b3)))
(b 79
(b 207
(k 0x29ae4cd39c7c9aa4ccc4c727e6693277a0a20cbf5191721059a6d323e84d93e7d41573150954c9668e8fa359ee262951f49f265732d)
(k 0x4dc1668d2665a8acc51d4f4751bcf744442c3d26449968a664ae45b31d031032d9aa4c9f26399321))
(k 0xfa9fae4992941f54ab48ea1eb3f1d4f233a0b21085a8e4a8396687cb48f0ea298d64c83c9f4532948326c3f2552d2a57351)))))))
(b 165
(b 183
(b 132
(k 0x16d554c140ca94941f62e85a2a969f28b4843296e528c659951a4952a1)
(k 0x12106396a36548b650a42a32dc46e0299916729fa087332dd6916d1b85899c2d1b51c5493252d55eb1514a5f92e70966729fa88952ef))
(b 103
(b 187
(k 0x4c8f280a3a88ada6aa4e738a22829b39d1d5bc1c44582ef11745b34a3)
(k 0xe742a9b0311737a1a3d92f311663092e858f64cc44a521a0b38e94c752645f28e228d81f59a46c74631e46f17e63510dea48865199b2d))
(b 95
(k 0x7d16e81c2d353549922ce7045aa499524b9838296aabf5183eae51166d443e9325b946669112dd1721)
(b 79
(k 0x2cd155c46f46d5d39d0316cb90f939cde5ccb425cb76a9323a9cf2107d499323c811686a3265721e4cd28d6749)
(k 0x6142c4498cb5051e4b316c46c533befa6fa823e50d3ca2a66a0b2103cc35054b449accc78391b2e4b351859a427566a2b51)))))
(b 155
(b 171
(k 0x182258d6bb16ca1435495a446d0f6fa1aaf0414bebb3a90a928829cc41636bb43d254ace43995e4655d2bce54aa3a86c5408e6b5d8bb49cd54656927d0d4aa2a27d5f2d)
(b 164
(k 0xbb969be60c64b944c5da5a8da425ca16999cb1d11912d39a5479284b941dab250bb27cb3a8a928c8a5234bb266af90857aeca52cd2596c3426559304e6183252663252a1a5797315)
(b 166
(b 189
(k 0x2469f5cabb395452d56425d8296a2aac9cc4495260a0a91c6428d7217d4a46a429690a449232e52abb28412a612ed52479365b8deb3)
(b 149
(k 0x14947d074c52d15e4b97215eb728c9707b51917235dc74146a5355763cc848911315)
(k 0x4c51d28d193545364298a5a15f138e83da46a356e0a14f30aa47b8ac6c8ea425c88dd24a95060ab5a2a59a6707)))
(k 0x25f194c50709596a1e8c94290c9492a1e51a428390748d198dc1491a664b64a266a183c345991a60a725c94a57a1b15))))
(b 149
(b 166
(k 0x16eb95dc2cc12645789ac4dfa44c5485857b550b4ec899ca2a22645aed352dc4593e7eabe630d23a4b9fa4c95343cfd9ac0c4e5fa8aaba60a1a1539aa6ca342c9911d91a628d8ea86a5d5f11)
(b 164
(b 183
(k 0x272fd50567395154842dd4a1895e4c896abceb51123aaa6690a2a11daa8fa48d45139691c9c8af96828532a51d642c1)
(k 0xbb4e6627ec34a550ce5504994742dcaf1866289c547d052aecb93061721121a393222f156a9cb03))
(k 0x24e63515351c499051ae5ca9c87516d3aa3a4c92b5146c5255f2d44e32465314e5138aa06fd)))
(k 0x48d771b24696a2b1107ba6aba96a3aef13f929468d9defd45c435763052543672778fd10cc14951914d1d8a850c949d09d51aee5af5))))),
(b 190
(b 135
(b 160
(k 0x83c14e1)
(b 97
(k 0x424e13cd1d304609fa79c5ceb24cf9)
(k 0x20ed30fd81a12838f941e0a759ca41d05aba3a7310d45d5e36a3a98872bf6465360e75ccc20f5f6f946a3a5e9d84dc1d053f46128d17919d6708c71d51d424613955f21023c24973955e7494683)))
(b 111
(b 70
(b 161
(k 0x20f313f50344cef10399cec1061d999f2c124c45e7aa4c3c4269286a06e9)
(k 0x2227ca3a9741cf34144be06889e674a871710d6f9e690a06a4a0e8ebf420b073ccfd5ca6e4151181b943f4e6a8a263ad1141e66ab8df748abb7d2f4461f09))
(b 85
(k 0xea690f179a129ca3a888dd490d2209bc445e67e9ca13d63bcd1d84a0e27e624450943cfd4bce141e9253)
(b 95
(k 0x319dc7108e20952639bc20ce2348da8b9ca888ee53)
(b 98
(k 0x53399b42187a5b8da182432d83a90ca67120c2091a5503a208a61c41e9d4999de41398071041d239a437a0e7c9b6419de4d)
(k 0x1b44d10463039cc43684852378219d46f274a6710eb475fa11a3714e12888752346f04b1481792c43298c6379cde269)))))
(b 175
(b 123
(k 0x83bc4c751c8310799b4d1d3a41851e2bb6c3a4c22f8f6950e630a1e4192a890ae082f125d1a0c27315ce216d8ecbd11172f131ca66d)
(b 117
(b 63
(k 0x184c636d44e93cc3a5e675a82834144c5e28e8da48c6d484e94ccae429cc1b60e8ba6266a0b0f)
(k 0x46984ae9119c0c2e91d9e42f8f28910f308ce25c104da61468256a3318298c234631496e0bef14483cb4c6d5e511144c273))
(k 0x1033397d0f2550d11c5aa4a2085a9b4a341ccd36ca64ab1c75a6e20a26548649cc9526d0f186624183c4e6b743e060da3d1547721a8326cbf184a68d)))
(b 199
(b 123
(k 0x27c0b628886973a8c292a0644828a24612b9cc3e4ea7ea2e81a0a27c7b1d525224ae63)
(k 0x5a8be9d92e309d303083a5e6278a3a86a062b92230a3423482508c63a85ec7046ba4c225c0dcae48a55050e978a0cef0cd3bd3186a0682a0e613190540d0710341de2829851712289334e6b9))
(b 207
(b 63
(k 0x91c1d0d455313dc729fb1d40c4964283a062e66286a3a77bc40ae3abc47d334e63383ea146715c75475721f58e48a068694d074a6661a68ae3ab34db28d153bdef11)
(b 81
(k 0xf6c13941f58288a5c6f0e5484ae3ea4a7b80f5827b9125725e2296883b063a73)
(k 0x1ec1e33127c5e0c2f115c7b318663ea3a50b050d3dc912d4a90184e2f1474e5398ae12e789ca4d12e309caa89226d9127131ae493)))
(b 215
(b 95
(k 0xda8d17c411c4932a4f3121839e61e70d29ae43ccbe5caba3392b03)
(k 0xda5ba34c709f30b043c58e20ee53f4c73c5721e2fd3cd07474086754d88e1ec53224ae66c45821824133453083bc53620a34eb2a437dfa88ae66222f3d12f9eb7d073951126288a0e77bc60673))
(k 0x1edee53030c457e8d0da7e8319c4c2449254c4a6b91522f83098cb7469266389f4c42f14c2bc0d82a1)))))))
(b 211
(b 135
(b 166
(k 0x1334ec396423092b23)
(b 174
(k 0x3094ca69d6368df33165570e64866686a3a378b23092ac904345e42298e68e9fa4a8f62d733475572af2357d2f30b4c45d5e8e9214ce46e5)
(k 0x10944ce14751548c97855e3adf4553f4bda65196a3b899c75cafd)))
(b 111
(b 175
(k 0x9b104e54750d34c234c6398f2b9073a486e868414e699a6c7d12382a230f6394ca9)
(k 0x3cc9796a1a8ea23331a614383a1ad3309da798ea4b8de3b86114d0d6ba1f1708d98a92898732340b4c2911f5722931d3abf42932d828445e61b9f4ea29826e0a48ae5113cc371d63ae5))
(b 159
(k 0x12543c3e5233e922650538ba1e91a0a672a46ba1e9982e3391b0d20e87848c3d173288bbdc8ba4709434a6c7082c8cf93eab20d9ee16d839f62e92a1a75)
(b 95
(k 0x4759a530553d8bf184a6728da8d52417da65f9ae8996a87b1c95037988472545f08918c8e2fcc60a11d1a798f21b51d0ac0912183a1e91b1ca6b9)
(b 175
(b 123
(k 0xb33f23c41d234ccc2d31dd5720e78a264ab24830594da470f)
(k 0x5f0e64a8fa4d8c28d524471ca69a1e4db1c184f22f94e12a9b027468f24a984c6394235366117c89398418e69b08ec8cc241b950d55c918ce86b244360e369522f8ef33246828da2fc3ca6b9))
(b 199
(k 0xf15ccc54908d0d17c75086c135cc711d468ce2f8fa3a98e1233e9d4612258273)
(k 0xf78e94c88a4a19deec131c8b9fa75a1e7b9f26384dc1cf978cc43a9822398e25b0531e623c40a69b1e5ca41ae5258e8e17b813ae53125447222f7434c749)))))))
(b 197
(b 111
(b 178
(k 0x48c0cf352481bc51106e81889e0c8d30848d253d2995309)
(k 0x41a6d073f42b1dd57254973c44cd36f91574b4de7e92e9da3a889e2ef13337a06899f214c757e9e2d725a8288ebbe127989531d1d7e9e2475133b5117c89b3bcfd42424284df48e9dcce0e61))
(b 123
(k 0x20c7b524ea6398c41a0e3e5073de66ed3c4950a690992ab90605f298ed1d3c66644861474f1878649c46543d2b0912a84896ccc951860e79a0a7e906d1)
(b 135
(k 0x51309065a9de471d495)
(k 0x8398e9ca06630f7338533a4c91850f46829bbc631849b43d8f09053888ce81887cc52520c6d1850346a5a445053bc17d6b0945c5260b0f6392a911079d9f2419d245d23275259984ea66b5425deed))))
(b 178
(b 111
(k 0x8ebcd0548d5944448d33a6a7b09292aca3a909374f509051298eb493e886f1)
(k 0x1b484a6291a4a369ee3aad49b2a46127c29ced8ba0a84844a122f88925426462122f26c6178b0426c6d299120bcc20fa8e8c6f136d05a490545d1d3cd491131148899dad234743e98ef14f612b9))
(b 175
(b 160
(k 0x324234da5f891bc51d414d1579113c490c148d4757273222a495e9b9a27eba428f4941d2f889d668a6e899c23f5234de3ac1)
(b 196
(k 0x26dd678a2e368535730725592418ee731d7254745b4c24a86178a7270a3a3bb04e9)
(b 136
(k 0x22e41b05231314dca91062e958f1574c79189bbc42e5e3234f52bb4a3a1e36d2a53d31caf909cd25)
(k 0x309c453164748305e29faaf2344d3d4ad21474e692860c1cd14ab24831720714dd1d153f52b1dce6688c2255d241a4ae5))))
(b 174
(b 196
(k 0x5654775c84f10c9399ee6b8c260a731707bd269a7895e98a5a769220e74d276db11)
(k 0x8bbf48bb248f55c4a9e2b4a5a3c4c145caf30860ded6f2be42d32629f882cc4d18a8a4d1cd190b94136535791a60a265488babda6d70c188a8e9d9d670ad65253f4752d4e5e2ef))
(b 168
(k 0x1253893e2ccfc4aa2e8aa4a8ea66273174152f30b4c7712382b944747557a4ad71315260a75a3aef)
(k 0x2671708ba6e7e136632bc9134667133a4e50aec45de34ce50a18a9db333ccc98ba5af712344c95649062229c992609a31769825ab955e628ec8c753b5ca2db114c5394dd1d44ddf05))))))))⟩⟩,
⟨⟨(b 143
(b 101
(b 132
(b 166
(k 0x9ea8cea77086a8cee529122227b9dd624ddac225624d8fe4984cc44c12acf71fcee093d4def0b4f50d464f50a560c4c20ca31b47d0446e026d91eafaa61b49364c7146cb12de1626cff33)
(k 0x6f4a4a095d2265e7d96288c54588f72ac7b2251e3bc2c9295a1ed624189789c5b1bc7f479f71f))
(b 112
(b 99
(b 213
(k 0x45ce136c9795e8fa575d1418aa5e7ca3e488ae779462dd250b266778e27ca165b86f3ccaf15c5b224da898f7350578a9f22872b5747b44e3efb)
(k 0x1de708da9589ca52bd194941eedb9aa2aa18525ee48ccd43368835b8f616f157d8b48c9da928ef6acf9535155e5259a95e1b6f33bc386ca85947150839aabe9247))
(b 111
(k 0x20c12253519b4244825183094d06c326cb710a518e26792e5b93713)
(k 0x1ec8d8d66dbdd130ef76832bbc53434721157b94d0d2dc8e3888fbbcb736e4a899257da3428d928988dbbd0b3e4f6062a320cda6d8e55b936a5)))
(b 152
(k 0xfd9492a7db249b3bc15f3d778a18f6c946c9b8baca4485e9fdfa7dc5446cda4db6c3de2a4c85a9bd5e12e3f8eeaf036af4fe0f70d264de2fc55920df152f4979ed131745ea6ddf33)
(b 97
(b 177
(k 0xa7153f41ed266b44c79a2e8a83d9fcb542c6f9991542dfa7d87ac553347d0b729d4136cf378a6525fa4192e30c9b72926af)
(k 0xcb3d4dd2b6091f4ae32e508ab0d331ed292d5ee187152dc9b6086493455a6c6d174155a49bc534396a49b0d5f17))
(k 0x11eb1c2d2b30d1724c9b1377ca4a264938fbd424a7b3ea2f13)))))
(b 109
(b 132
(b 166
(b 203
(k 0x1195c4a32ec853dc3a9ee4693260cd4294ea4490a579334908f529323e9ee29a326f)
(k 0xa323c9326c526162930b7b97e5191a1498dc2dda44a32bb034cf54a4c983090a4c04695f91ea996e549260f7498927b2a51b1dc428de34a3e1733))
(k 0x2dc0da6f4da4a4783aa6c9323c998db6c08dc3e669b2dcde51abc292851dc6f2a4ad44936ef))
(b 122
(b 166
(k 0x6957ccd86831349728c525065292e6d11b8aaa6999ec8983dc1cea369b61bc7b36d322991a9b)
(k 0x24a753b51326612f33574a53f44d7786f505173f586a8abc7b26c24aa5234b544c4d265de1db1b4951361892a64a51d536db))
(b 166
k0
(b 152
(k 0x21f3364a827e8df154fd07224ef075a8823a5cfd1faa09526f8a8b743c973bc9b1548346cb524c24d924d9de66af0af4d9327b9522a49744cb523ddedb)
(k 0x24e93152250b5444c9eeb73041fcc32da5a4ce36a88269fc776488fcd50b46cdaaf)))))
(b 105
(b 132
(b 166
(b 74
(k 0x1354354910ca95048f4a41d6aa4aa927ba1a2ef3342d2b44e6b390a30ea924ca242666a95a66319ee9b)
(k 0x3d926752dcb12a4a320c1846d9c9061eca333a361f5121bcf74d9fc318fe448fa4993607f9abdd0d3ec49c7a6f3aa0a8f))
(k 0x2bc7f26c8f3dc9306f479067088f5252d504bf21c9b8da2258b6c1a61eb7))
(b 122
(k 0x518871d5534cc4951147cb11fe86db36a26ef1de7ba6c7b24c1ecc11a4da5881fd827ba647b4440d2a31ee6a829d536f9)
(b 112
(k 0x1e413647cd4de42906db304c90da0a4cccdeb528c714190e4dabc42d0e468f23e9b64495eb7)
(b 97
(k 0xa68def923e34906609921057a9d4932a5131b4897cbed1701be2e835a9264dabcf73840f727649e62f9064c9122a99e4d93f10d9a9ea9fbed290fe4391a3d883173f5cab7)
(k 0x106b527a3a9ee41b6c226c99e936b7)))))
(b 116
(k 0x86bf4c33d51947d1542c93937173e4cd)
(k 0x4a4752ec6d2170d25d09454cd04a61b337ca2a21af97ea1210a7b42e2e932c4e112785a1e8f841e6b3342d7e266f96692621293bbdc226c29b0ccd234a924c7543e2edb)))))
(b 101
k0
(b 135
(b 117
(b 167
(b 77
(k 0x7525caf26ca54d418d464b8e525cd25291e28c8f3ac7c47b24425d269a2eeb)
(b 71
(k 0x4b9ca888ea4da12274b4a32945192a5f844b4d361d2e54b8fc2c54623e9b28dca1f54a60a2e07957b952f4d0954b5a65792e52983351125292f05)
(k 0x424a3a6abd252c4a54f5291d43f2248891e192e51b4694b89c305124a9b63a94b35)))
(b 173
(b 71
(k 0x2154a8baa4212d33e4de27eef3e4fe8ba6cb52b4b10c9749b693a3641912589369701dd3f7e962db42dde1dc832c5d210ea51dd172c5a6a3)
(k 0x36ce3211d33d42c45de71525d093e5310ab4b9524da2480a126792eaf080abc896191e4bca4928e984896888a5444f33a836ba4f934e528b8155de4db6d0b424e93e512192974255e85))
(b 179
(b 89
(k 0x728c6859fc36ba44254698a6630a2e72b4c4d5fa998c28b92edb0f37e91a548798ee471b4f93a52eaf)
(k 0x394fea125cdb34ce942c95a7e3a8fd15047c7d6215f2b4fdca1d2e51b4f94cd2f7d04bbe5174247519cfe1064ba16e52fceb5794a69d346d9463a94a395a609723a8d5f35))
(k 0x97a4a0c8d325093f4db45c5191e5291233936bebac84a168da7e15b59e6aeb7e92e41e2f2d13f848c23a54a8b92e2b49726d12c1))))
(b 97
(b 167
(k 0x691fc94af15d8f99249c5422a691f92e679e4bb1f41a535494eb1f8595ca8a9e71f4d4fa630751fc7d1a63e648b51a55e6f12634982809d66486f454b117d35494c6b3)
(k 0xde859f274a6a6d87b1654d4c68087e931bc8523c9755a5246aec22ea92b49b6988b9ec9b2fcfe1eaab3ac2d8f63b937172fd2674962b3))
(b 109
k0
(b 113
(b 112
(k 0x2648736c0c6fb1bcdb1ed323051a3eb4c454456bafb36d354c8155d2fb36d1e5081ee6afb36d36439d40fb3db2532b7)
(k 0x1caa91ece91f418d327c9b68f1d4870e58f9d68b9b67ca6c3a4f5729763da4c1d4fb444934da2a74afcb7))
(b 122
(k 0x1d6ef47cf9304749de37936589f260c140fb6b318ea6091a8284dc7e6a4bbec18ce9779f22be0a4695d4d5334162b11)
(k 0x11545c28de73542d0d07d90843b4caf2569a9b6578dab747c8a9e68323c9b37913050c6748fa26a833c91a083ac9450133cdb378cf2347b26422ac395a1c8926d6efb))))))
(b 117
(b 156
(k 0x1e49125d152124b94a7f2144fd2247886529427d9d44c92e5194a63)
(k 0xb60e9b2d4bf214246924d9064a90aa30f54fdca226c3849c266a369494226c8525d0b54d1128c42b35153ec12a9b1f92e429f60539fa6c7748851bf4614cc9731cd5f27f))
(b 97
(k 0x7da954725cfe42a02f92c4e1048bdd62d30fe8484b0cc792cc7b2c5f6219224b9c2b70971fc5752a6a4890aaf)
(b 167
(k 0x202752dd294541fd361f52704d98cea395053fbe59a08761adc6d42caf589c2a5)
(k 0x8728c1ce0a8aacc6d2bc8d1323090e10e855791e36cd41353fc1c8d28caf455f2bf07f55b84292757c8318eb352923190eb72849aabd0b3a54acd))))))),
(b 101
(b 130
(b 167
(k 0x98a5e7b0b533c2d15072a1c8324e16b738423e2a6983dadc8f9a88f1ecb78f85bb847734d2f13)
(b 176
(k 0x770e5389263b91e4394657974162efa1a668aa4e54db26d0d94c840d5e832ee8741d534c5cab7)
(k 0x8aa26b154d27394fd1331ee2a4a95f171dc4ceee5d893a1cef1518aa2679b665e07b5ba1c1fd2f6cc5420e263f90a2e96aaf9ab8414936a271f79889d3507699ca7e83f5c34344e2b05)))
(b 116
(b 154
(k 0x4cd153ed532bccd106c7899abc95455078baa66689aa8298c2d3333553414fd4396c7db1e133b99862ea993666a848b881cbc9ec8537495ea98a3e7da0b3f09919616b1)
(k 0xcf4dcfc7b2846515e4c8f67d9c26dac45d870a1c831c5051cc8545cb63d8a225632c054325f0b49d533f517023a1e168b9ecda1f6714bce136d05294af1d4612627b58b4c93))
(b 186
(b 167
(b 100
(k 0x771c4751048f0b6971cc7b24d01)
(b 94
(k 0x9a9ecfaef54c798f7134ac5b16328c952c6514c5ca3b926f51b43a8c6288b66cb3501)
(k 0x518f66d05fa66ba3da0c41a5c25dea668f67749d0f2861fc511dc977aa56a999ae50a3a98ee498f64bb4c414c64c8f354ccd44e6a1c5b21c4bf18cf68092eb1)))
(b 173
(k 0xa19c47726c58a56a9ac693a7e2c6a34bcbf2b692a93538d858a8caf2fc9b23e26f327a4dbd4cd2162a698a3d3f26caf7a962e5)
(b 143
(k 0x1071b23d2f44c57ac41446523c779a99a5887a9dd2150d2549e16a68478f6b13356f97bbc1ecbe4a95e51aa62695b495eae5)
(k 0x7b77c2cf540411f2f6d8f64b99e8999a146e53bdea80aec554c67b9e68099e3d91e729ea1de4c8be3f4052246d7358d4354d5f4dd1742dda34c77134f533436dde8f079bbdb69eaa6939b57735))))
(b 165
(b 143
(k 0x92a4f0b43d1726c4953749dde4be3622ef34be6715)
(k 0xed11746d0b6983d946bcb4d2234cdb46ce145dda81cd5151cca1023e664dd25b64c53349e16669eb4110770a068b845e86d349cef43db649ca0a624bb4e16669eabb))
(b 123
(k 0x6d504d91336c9e6779f689a028dc542850a4783dd447724e8a8ee8f46db23d4175b28f2847708f6ca9a9aa627d9edcb0b06d25e164da2e0daa3464af17476a6d13828859b5f6d3)
(b 95
(k 0x4d95b05227010eee12d4874ccd93bc1c29b8da66839fa77b6cf50b540d5e20a9b4cc8f3f4e16d9f63da267a836b6d35384fb0679a87723db30b26dde15e3d90e51cd41c546398f6809b5a749)
(k 0x1eb0334cfb42c3ee2a9aa0a8da241338dc053f4acfb799de8586cbccfb4150b899337a99b3d09ac55c2366164ba2e67c9c26666268da699de70a1623670cd626499f68299adb)))))))
(b 113
(b 116
(b 154
(k 0x11709fa4cfe3d942951a4858273174cc2d3f3f9524d8d2fb08c98cfe7d94299b34b109342e2e939fa8ca0e66a6687)
(k 0x107414db10f1747c0c74d4a9122a8b6508d2388c2f504998e7a2daa2379b646bec0f6e1838d258816cd29912a7b2c5f6d3))
(b 136
(b 165
(k 0x215b68dcd4b11f495031b6d019a9c3391529139c202a34c91a4a92670aec3184db6c7b28e6a4892709)
(k 0x31c2ce713246bec216ef549364994668a0a26aa926c937d9d41f65b4c9624695a4a8fb49c7c5491a0d2a92b4ca3b8615892a9105f7d92a1d485518fac1))
(b 146
(k 0x11b26a3f91246bbc2273577a8a469d50524c499de5891e3b9369101dd629944dde8da665e89a0deef4d99a49c7c3b4bb4266a3bc8f91e4d9de46cd4cf61926f7)
(k 0x47c7d9825192a4887d8d31f5548518c91305de893dc8591249a827382fcd48d45c890a2e78fa9270847dde4a99af541ce743d1b09a8ef177aa4ccf385ef03))))
(b 117
(b 155
(k 0xa0a124894244c0c1058da4692db3ed1504d4a69161aaa33aae3d63e82858a4e8f92e8aa1451d3599b0ce564abcc1)
(b 167
(k 0x244c10c33262a9692213561a0c7506198d064b9bc4b32482a448d8fabc23eef488eadb085cb66a8f826e6a830694d9872d2a4c6809c2609924146d4051f0af548ee8996211c634dcd522d3)
(b 173
(k 0x27b1f3850b545094544b536ac8d15195a469524aa1244ce5384635450948b4c214c918e923cc638fa5a20272b4d1330cf5384db48a16af)
(k 0x4b503234f3036bdd2d859368b8839b4ef70b4c46ce179a167a9466199eaf))))
(b 105
(b 173
(b 116
(b 77
(k 0x4fd368aa2e93b0c0b7178599a84a7ee51063d8fe38883b850ed3117729c29fa260559ec4d0b7d8af3b4d13ee2ac9)
(k 0x3faec5d39c572bc8d42c3ee26b7a16728e145d5342e4e0ff133967e513348505d34d0e2b906394d320d151f9362f91a4296c1c4d92e8727d885a1c5d2548526cc6b1))
(b 136
(b 77
(k 0x21d767695e8f9d445475a494344ce1579a2830a3a190e8988abb552c9)
(k 0x146c128976e747cc92c4526568d841c3d1b42e5a93a2a8f83a9cca342c8956509588552da14256928f8b628d1960a2a0f74344ca928d9263))
(k 0x8fa9295a5a93304095cd586c93062a7293696842a8c9326c970f56c98666a26838fabc09ba496237bce36149668df1b418b6db)))
(b 167
(k 0x1ea6f113468fa318ea44926186af18c7f1d48924e6b1f01a6864dc7dde5bb6c2727d8f96e969920d28920ce52dd0f49c5bb24939ac2ca492e67a0270a16649261cb0b44d6f15)
(b 143
(k 0x1357797c930856492e49a6a6091a16b3344d0b4190e3a936af3dc1d59243a7e5895e1d4872bc6926cde66adc44e6a3a9e68f81d4df3541a8a4696e24f0b3cd1743deedb)
(b 155
(k 0x7ba26db3948d4f51f0fa7b9353dd4d565093b65aa098246b4c428fa3a887524d347c7537abc4295e469ee215421fa3e216c14bd35768df15)
(k 0x1f43a99241d0b45c95595eed3186b29a62d8c60c74d4d56510f9694247a3e859d5eedb2340da870f4de648d24991ab7)))))
(k 0x4b69281c2ccf3845b9ea779c269d95012722930b4be5a60885adc6f50b9d0925e20ec945cf55ba368f90942d1f5442a5de8ba171543db6d9)))))⟩,
⟨(b 176
(b 167
(b 84
(b 105
(k 0x6171d8c92d2c7d1c66d44c550aaa4a97512c41120f1b4d24b8ab37)
(k 0x46c94dd25a1864e9c9f20c29d1f497a5c34b106d4b932508ba3f8d24999c1f53212d2ca64ad469261a72d4eb8c4b8d20e8126a269174514c9c695))
(b 96
(k 0x1fca52247114441cbe4ca6e3ea5c424614a8e64091a4b9a459902469123e8e6e5)
(b 98
(k 0x2961296ac72f52cf967c1952a3887cd352d1551a608f95290c7d089718ada9693a7a6526543468fa52d443e83099dea0da8d0c2369f4d22de8a97d3d4443ea872d49cab37)
(k 0x13a52883a745538d1a4095ab1071ab51a17a5f2bd2a5d8328aa44a54b303d598fae54c92147d2544d4a7f))))
(b 164
(k 0x375093dd0d40c14a6d909f2849152765a29494495ca8a86ebdd25454bb4ce5a4301fd4b49298f6608e25991a24a8d41d3d1ecc1434ca21329374f74ca0751061498da578a5aba5f2252f37)
(b 166
(b 84
(k 0x534ce6d14992c550d266a5c1c11b2573a6284a544866684a4aa5a2ae3)
(k 0xe32957f12b84a544a9c68a8e34549592a5caf13138e668aa4caf8fe958da34a46a9a962972554d2e498195567f52c69088a4d56a5a5e6707))
(b 165
(k 0x1ed3a670dd3f85549d2e25c99284f6c52946eafe18cd94a50334a860d34d43d2d3da5415fb4a84f6389624352e5252996c1ce313949c7b4a84cb4dc709)
(k 0x1272bd23154575274aa127b12e9ec1ce30c5a88ce42962485c68483d926a151497a4f094cd2ae5)))))
(b 164
(b 113
(k 0x9518471095af892ca4813ecd24b50938a4ca90ca4c94a7b9ca2048d151849f68aa652a7f)
(b 155
(b 181
(k 0x812bc81a34c1494990ed4c9127288692a142995e46a4a4ca5489a4a609ca4c9daa5)
(k 0x5344aa5652a5a4b64b093dd214a4c54f4fb10991a7a14af34264a0a554cf64307052d32f9929823ed214e52d9ea07130619192655a0e89a56a5836aa4c5908af3ee5b0d))
(b 99
(k 0x13379a42ae9514ce5b07247050a8be52b031235290a1b46505f2083a499fc7b4ac242267b25ed2a894a76852b050940ced2f925214a512cc544d1315)
(k 0x8acf52e8d2ac3052e8509ec1e4a8aa26a512584a7a908da998a544c5295e76aa62a1213ce667dc1d090a5a898276c566a7d))))
(b 166
(b 74
(b 99
(k 0x83d05094ec54cf64dc4d5f03a328fe24b4b3d84a3693723091c272687a260ca49ddc7b4ee0f33)
(k 0x1124da94852ac934ec226a53d95e7d142468f6455074dd13112558ce42c8d4b4b9363dc93424af4a9254dc44c8d4b2424da6f134ecf752b9c52871a568929526b3))
(b 84
(k 0xa2bb9f47f51c5fe6a26b7783a7e1f54744c6171a633325c2ac973e829a547d3048d0fa9ba95ce12b03455094457a0e32892ac91b428a2a559253323)
(b 124
(k 0xfa510895995e7f44cb11b49b14a26e66468a591aa6afa764cd2671)
(b 174
(b 86
(k 0x4daf53b2cd1f52caf84ac94a51bea25e9254c69684a432344c226eeb59663e89348d3b5dd7b33)
(k 0x59a248d0514ccec854cd6291872af9c4612a4931414d56b95aa60cb4b26c6d91824ed6714a52354e6697))
(k 0x4ca6c7155c97064b12a44d1245d24c6d14461)))))
(b 174
(b 155
(b 196
(k 0x3d1f6ee71194a9184930a13d9364a8fa84a7679a466902fd0535bb8a51f4e32541f5e681d750db5a5c545093ccf71f6ee17af316e767f)
(k 0x58bcd274553f1a47f4243762a9093d494c10b194a6444a7aa579cac52d5d4261e72a8a4ba4e9ea4323))
(b 163
(b 78
(k 0x444a54cd3b38d13097294fa162e3214a54c9374327a99aa69590a9da5b2740c10aa558836a649325c2650ab19993735)
(k 0xa5204931ec579264b9c6529f4112953f8f63387f4d94a4d44d5127f2852d104c949c4ccda972c50a990fe428429a49b254af29666bd))
(b 167
(b 190
(k 0x2273d324294f67115336936692269724d03)
(b 204
(k 0x7f54c3c1f47171c8529034a646769a524a94b0907f4ca3e94a7a5492f2d)
(k 0x999191a529fc712c4a924c84a46bd226a5a7e9da4648e124a65a72cd42961296a7638aa6099879fc712a4879ec1fd66e525e4751)))
(b 159
(b 113
(k 0x295090893f8e28accc9b)
(k 0x26cb11c6a52ac8a8a690a9254869cb5159a9f4242a5ae813a61979eca9156529fc71a6d2399976bd21e9aa5257515415354254a5452148d357182c4e2d34a4971779aa529da465753588cce5a99))
(k 0xbd12194a7696a4ea59412a3094b53b52cb170a0657490abaa9966712ba4266aa9a0685135499525ec348492ea98b9c252d5455d97a6e66f7)))))
(b 180
(b 167
(b 190
(k 0x9d529ecb32349904352936692545ad4a4a8fa97)
(k 0x25f092c47d2a425532388d252846932529ec7f25d6b3ecd430cfe568e2ab92e23e7b25cfa1f50947d3734b9c284fe388849c6624b84ac24b34f51534861c7c550558f94a7f34cb12b4a925cfb43))
(k 0x4ccb10aea16d7094547190a5894a4d87f4a840da4950d2af2ecfa2549b07d579c41a45557a5e4e0994ac9440a7a3e92a96abc4ed2a3ea420fa5d2c502e373bccb3))
(b 178
(b 99
(k 0x255033dced3ec933940a57ddacaa0ca957292315c853d8f33dcfba1a567f04a9941d4aca53f87dd0c1d4ad361f6a539503498953852952d1534d431f64ac8cf669)
(k 0x1e6933eca53dc3b552929ee86a0aa893d49d4348df67d0a97dacc1ee467b92a579f6051309ec7f5495d2547f434254f65491246c8e06e7))
(k 0x7d06593a5c9b264e32cca8a2a848b32667e7f0e33dc9540e1286a0a8a909455054d50308981a2284a65e614a599fcad24cbb222a99ed277d884c8cf33dd0314384a7e294b3a8a9699a067f728e31f))))))),
(b 169
(b 184
(b 96
(k 0x77484c33340e31761917314f64b99a7e91c8ba540feaf8b92e7e96c11ef60e8e26697a6f)
(b 86
(k 0xa3bd49a0ea5c8f28cbd0efb1a5eb9a3eb3841c26bd23c95a997e7b30c39cea31922448e6469322f8912f4b62ed2559d074bc7bae71747c8ea9)
(k 0x712f4a90852396222a423792a7b0cd479062696261946146bb2825f94749254913d82b9dc8f18552890a344906588c23f54160d6b58d53216cd59d5d2a52eaf)))
(b 96
(k 0x1074492eb726c7b1412da429ba5a888af96c0c6af2d9eeb9d45258bbd51f20e8ea8aa4a424784bdcab7314f5334e3256a225f1747d25b19635048b334f554d25969930b07ac867ea3a4a87a3afd)
(b 206
(b 111
(k 0xa9cb5caaea830b49c9b3851711597a4225c7f8bbd43783bbd4c38b97634c4c59d51604499abf44b9922b936b1)
(b 86
(k 0xef58d3f3949fa4af513e5e9ea5bc2c5466afd1823da2e228de4b9426497713)
(k 0x929f16cc32a48526cbd04d4f851c2d133d53f2d9526188fa8d21494c55082b9eca922ce71349158a241c74189a2e4da7e93a3e1ee16b7)))
(b 217
(k 0x1413bcf53f4477267e9eb1747d27107459de719ea38d6e162572859a4d5274dcc93355f0b)
(b 74
(k 0x4d56f4147d2522a92a6e57a5af549c506b65ba968ea428fa6e93c4c26b4b58e829391e909422f458d7a96adc8f3d5ca3364a64c2cfd)
(b 63
(b 111
(k 0x56d3f0c2b18e53f517a89165b47c7ea2e85a5ea0b244bcb285a4e90a3eb1)
(k 0x164fd49d1345c4ddea1c62e9382c5ee6520d731665f5b2271f0a3458f6649630b29218b4142d174bc2f244b692a3e4bd1e05f5b42d6289))
(b 228
(b 52
(k 0x12f56d1f15127a42509630b38444cf54bcb2394a1324b185a3eaf0f54b91672962b70f541e26859358b91342ce597a3e7f)
(k 0x3d52f41c0febb9f85bcfd6f97a427ec4d2726b1f14597a6aa9a7a9ba4e7b92f3dd27a09fb0b09fcf5495351145551b6a829a8b76288596def17))
(k 0xf50729fb3f4946f3c9467798a7f0ae3798a90a6a15c754f4e7504c54d45f2da249a8eaa48ce15c8d2391215c7923489314b1504b642885b94a33d4deaf))))))))
(b 153
(b 211
(b 184
(k 0x10b133498fe44af4ad48c519063d90247941498fec5266146bb25ca93f9861ed2658861cbd0b54d411bca0aa5134cd12e7)
(k 0x44e5f41202506272d2c53f485273948897a62a420a4d8e4e8fa2c18b2d2dacabd906b7729630b10796a228e8475ee7398aa3cb65e6f806121a2d5e3dc2d2f26dcb33))
(b 112
(k 0x2231f44d27394225cf1b484206230b)
(b 101
(k 0x25f2d2648aa669383dcb64680a2e0de7b455218daf41cac5445072451b9691f0b)
(k 0xef07f3d95e44c6cb744c83a7e72837912bd8da2f1511e8da172113383a0293a460975494647926e78da4220e88849ccdcb2d46e17670894cd7a8ca16938266e549af4b91d4bb25e5a73))))
(b 193
(b 125
(b 81
(k 0x3d41bd32889eb333cccc9e64e92abb2044c96e5197a4582756f991dca385b9479886908c725)
(k 0xe54a93a319ecf522c5f28493244b705b0a096cf672a4a7f4046320c71274ae9907f2b90a5d90f3948b544f537abc0f6c199a825796e49aa27a93a13a852ddca81))
(b 165
(k 0x10b3d442d9a336369a9ea6554d5ad01839de334ef3d50b46cbd4c442ebb0724cdf33017e6693d060ea9ad680a9a305197a83db06369724e5ba16b10829ece65c932b8933216ef28553142cd28cdf25)
(k 0x859ca5ec7499494f50ef3d5139aa4692848bbe4e0feef46ce55e85da4aef41c2f6dae5244a348e162471b494b73851324dcf05)))
(b 185
(b 211
(k 0x4cc373f4f339454d23455ce99a267e9ca4711b66a664aa4c4cdee469cab70ae86edf4892a2f87991cdf379023cabc24ae13f5e67385da667f3f63646d3347cfd26dca75)
(k 0xef46c5e9ceb3a1645982af32d252dc93057c6cc11cd7a9a9624ccb13952373c544ce2e77a4e7ea26f30fd4cd0b2dc8e60a4e39a6a6496321))
(b 201
(b 165
(k 0x83bbc49ea28aa223cd1545d7b33066c5d2f5ec6cf526677a4a5192a0cd8bc6d0f2fea30b)
(b 125
(k 0x11ee52f5194942ca6fa24eb2149c2d982238ce0de8f11c46d7a5b3a92a3f48b49d03150b9c2dcaa7a669292b51)
(k 0x1cabd2c55124e1cb27546628ca365e844af50b3342f4fe979971524ef31ccae49d230511b98a4642a6a48a3293a163a875515213cc3b90a799223a8de44a2250abcaea8b7d25)))
(b 209
(b 181
(k 0x950e545d4467214572c4265be2198a3cd5130d2a1be79b15513acd51b0e6a89fa90c643963692a7e8b93f48d337e90abd236929ca27e8d8e67f9994ea0962e7)
(k 0x60c84465de7a9627993287a367395346cf33d521394fda8c1445d7a7ea2691a36a89ea8cb7c8b8a8c5ce74052557666889ea77a3e266bd254998da32f7))
(b 217
(k 0xef3d41027f3ab9cb124e5b54549d0b13590a3685a4e7521890cd54549d0b2b891a2a7549d0b739230507acfd1b42dca76b7c92a4e1eb1541d119996216b56667454dd270a39fe2a758d942f7)
(b 187
k0
(b 181
(k 0x40b14b15248ba46979eb3f1337289fcd5194c48f545ea9396239d4f224e54fd172c4ef44e5e95)
(k 0x1ef3387cd439e63515a5192152525e82a4e62a7e578bd103276f8a792897a4ee53dc24e2e89a16979eadf47d2b45))))))))))⟩⟩⟩,
⟨⟨⟨(b 116
(b 90
(b 174
(k 0x1c48542c951440d50a7d2441bc8536810a14ca3893612a640be211b4411452a4d932212f7454ff48482bcd4a63)
(b 154
(k 0x9fa86fd4ed15485270de1c8c64292e2c892288f671c2d37)
(b 84
(k 0x1f43ce2a7e98d0b38c9504e258c69910a828a691)
(k 0xf33f5093fcafc2c2555b0f079cad11425327ea1a82a06429da194fb859d608a8d18d47414a51f5ff2f03195eff95897a4eff455fa1e74349d2f4de2641))))
(b 78
(b 174
(k 0xe342a427f9a284a949b056bb5219aa167d9574ad874cdfe8d0fd4ce6a959c626a76d5d3f3762a5a5433740fc862b8fb353ede655d337f84390a6527)
(k 0x2be56fd4cce33eca39e63da1282a067e87fd5df7130e3769fe7dafe38c993ecf70b))
(b 84
(k 0x4a945133ece34bceb124414914290b2ccff38d3a2998e1c6e740cb33ed2a61)
(k 0x6173a048d1bc204822c91a6d22455144af1947d08130a5e09979aae55164611f626728991541d164650652195e28b95271861697))))
(b 130
(b 98
(k 0x852347121d530fb8aa1a81ba4265ff134cd1b0ff44dc6114439ce45d6b718de55146364a9f61f4e73dce51cafb25616a9)
(b 84
(b 62
(k 0x18c89214a9284599ce50a34839d6749c68a9da7984ce0e63345fea50b3819fe7d8a6beda27194a950fa59a267f9c69d)
(b 89
(k 0x262f741ce71469b9c64cc2443a2ea1a5e87a0e89bcc99a1eed)
(k 0x8da44a5264a30b61f659599ce86c449d095275fe528f212b033ed664c90e93b8471041518be52a0e6e9fe44a0616532549424890e63)))
(b 76
(k 0x43c0a2fb518234a2b5262854449154c2ce1127429f670a8ee90a21db354452f83842cd50943d2139cff85a4e709d2424f31f4e12162f43)
(k 0xe9274990893c9324d4ff44d0b42aa4105132048d2e932255d226a867104c9bc79244829fe857483fd4a791bd0d39c2aa16769ce8554a1ca3))))
(b 158
(b 78
(k 0x4844a9327fc6d1749d0b1324a9ec266227ea12c1a96a9a4e3cd1107b9db35b9a227195ea38fe368b8f69b09995a127eba4959575bd3f266365bc8917e0e46c631e5367484ec4463144f733)
(b 90
(b 71
(k 0x121099c25327b9fb3540d0d25699a4286b9ce909b9589b2a4b98d842a6ca9999d2ff0f699c2c88936999d28683dd8d3384a0727)
(k 0x5554c846d0849bcbf353a4a307d549464d8db111ec27ea98d94695a0e510425fe6f8d86f939d22a95ae108da66e74d8fa2a82ac2ce754846e53353fd2710b2893cf62171b1547b41cda85))
(b 82
(k 0x454f6b34d4ff3f4133117fcad211c651c2c4c8ba5c91a26848b8ca318c9d144f61130b0e46f18c9939c71acd531b)
(k 0x4ca6a709b4234810e3208be46972854d9d23e93738ca942d3141c5990a951c69d11a4aa0e913d95e61))))
(b 95
(b 169
(b 111
(k 0x1bc9718411a97a69b45d26c7d0639692e7081f666e3888351350a77)
(b 153
(k 0x13388a5693a0e8ba373d16a548f643a243ba748883dd262f03)
(k 0x25c872fbdc3d90a2666343a065993add107428da3ea64424fb3747625d178193a8d085849d25193608e42cc4ee10770a1d11124851dc61164dab9)))
(b 113
(k 0x1f6a938c46a06328f677264ad)
(b 85
(k 0x849c67b2b4719643692a42952612bc42946769ee3c9f628e6d4cd13719b67711b18552369322ca2697)
(b 99
(k 0xaf3bcb42871744cee398ce4eb8c871ec4b8ee3690e7b9c6174651ec871b65a85)
(k 0x428da872d47b109969ca71843a551125df676931424a938c8da12ed3950b0b3cc46e6a4b5214b8439028195e552d52a3da223f4ed3dd0338c5790e3d95271c6d0ae7)))))
(b 165
(b 98
(k 0xaa8d2d4469fa8ba6c4c4fb93ba4a19fa51ce155cdd3f6367da42939d22428d264a918e2e3f)
(b 89
(b 182
(k 0x1655e53107b8d8e650c0c3fde7290e3999d2a1a529b9b709)
(k 0x43d1b2cd093fd27094cde62a3a0f0b1fe939ce85c343fe36939d29995ae1084a049e41e7a818f311b4cc1cdb42cff49e5220ea54cc952a4c735))
(b 71
(k 0xe91b4790774c9eca91f422e748fc591354681143409d2998c25a8fa28a548d9574ed3741e6a999c293a221ece92a4a20aa51cd5b6133b7c1d0b28ce549ce94845292a51c6e8e87)
(b 152
(k 0x3b9ff1749c8726c4d8f6438de4c93b1b)
(b 179
(k 0x99050dc6811f9662e94aa31eca11441c54650936598fa791323d9c69d)
(k 0x1767b2850b2a4a528cb311b6ea74a89ba8da52938ff49e42599ce3f146235365295222e2da3487134ad28ca20faa9a8d332949921c1ce6f36aa415a714090e3ca6c7f35))))))
(b 60
(k 0x4296a43942a93a4c71c47b204b32b42156a898899c6714097244d0ea312b739fe51a26938c61c5669b0e63b8fa388851c55e9d)
(k 0x18cff43a94b32b41ce77039369c502528afc9c7b43a8c204793890e5c843b950a57a6c18d023e8be57a5c1f55e389729d03d8da85275da748b34b5fa06345546c738df613a599dc7b215fe99))))))),
(b 180
(b 71
(b 174
(k 0x15358a8e3fdbca9a7ea3be4d306b1edaa21f354952d3ade425c8f358fe619166f266479dead1624d91e52b341aecabb8feb4b066687b1d46b5f9be83)
(b 169
(k 0x1175351d113344dd3f51d466695d81147b499a6b147b48fe5fa0a2a6a37799aa5041d95463f91e7cb1428e7a888d6828a32bc7117c6b336a731)
(b 179
(k 0x3367ef95a56d4152330c2fe7eef)
(k 0x12e6128c9f2b451a0cbf22c1fe1e589a6269de1fc831bca56199b432de9982966b0f34a7a484833f4c3a38418bd2198b7c187478a93f4856951a6641a1e28ef9669df25))))
(b 81
(b 104
(b 55
(k 0x5a5355d56d07ce0cd2b6a234910f3f9f288d65511599fa6aa8c1427f6f54d438393f889d27fd74a8ab2d2861d66ba5a4c3446da9aa4347)
(k 0x2b1ac4b096810bc5b15c73a84a702f5384e116273ac26e8e3f9a7692b87f25d3720c9673))
(b 181
(k 0x1bec5494a539c52e6aa3c1c22cfe5f9bf43)
(k 0x1c4e722c551bc2bd6a186773f9666f97e5691f3f0c37cad24aa43231be47a227cb1455e7e9ba7aa1a4a99bbc10d160696261b32a49365684bbe48b20c9b34cad1fc9b07)))
(b 86
(b 104
(k 0x7fa42c923cc31dc22d064a8e690986f90e22f8f22b8d63288330e6a37826cf2ff30cb73f256a9a7e1ea770f)
(k 0xaf7fb250f20c3fe62bba469fbe457b0cd30c3699368791f2b0c52a8de419864d91677161a38a3a2e0e9b88b17cbf1dc5b1be8715))
(b 111
(b 92
(k 0x379c44de8e3097c731340b0617fba47713141ea61cc5f1e46f8e97ef9)
(k 0x18e792044d9124f90269026bfe6e409124a9364e8de7706b518be0e4553c8c24e97e0d6550e4de830373c92e378864492a528418dd4671))
(b 91
(k 0x5a91e651ec1662bd5cca3b9461462f3593e388be52dc422cde9297e598711ec4d0cd2aa8c8b838b68bdbf5913e3d8ca638be2b94a7909bd9706267476697f11)
(k 0x971dc8109b398f940a8c8f07941aa623c45379364088f2043b255660e28127c5b23c6f51b4c8b0977c936598b6478de41902106652051641ce29d))))))
(b 189
(b 107
(k 0x3990611e433c92ad522c474be3c8de9d181359ce631de35946c0942418ef41ca32863a4a9ce75)
(b 206
(k 0xc33345ad9b3358ceb04db0e7e93aae99bf5170e7475815b5f299c8c30dfa919772f47b3366707)
(b 129
(k 0xda733345995a4d8fe5190d230de0ea9b3c8c651b9c20efd3a93e958caa18f621f5350d333e5de3e59a9195c22d122586d3799a04e8923c7f1bcc6a5)
(k 0x1fb534ac1b6de3fa670f45cb1c8c83887bbc0df33a9a7666c1d15aca461637cd5d0f455ce43cf928c54e4eef254399fb231d71269))))
(b 198
(b 166
(k 0x1eca0abe3340827b334d2aebbea6ff51d833951111d08b3496a47d4d477f8cd72833503311a4af4fe233301a45733889ca599464d92a909df23)
(k 0x3fb95573bc48dca77aae95c14df4442a7314fe4e34d338b8b2d4d6b57d1d7799aff070e0cda2ca863f83b8bcaf31c54cd2cd4fca7456660a9bfd46459a5d30f))
(b 207
(b 81
(k 0x4ce7e8a9dea9a22f93a499ad29fa424a9de8299e8a91563d3f3bd21a198afd2dea1915999d28e851b1c6f486a70f2660a39fa563bbe5ca8a9dea198e88c8c91a0a9d98617ba3aee45999de43ea707)
(b 72
(k 0xef93a56ff455094151131ccd0a3b357799a56f939433eeea99de9dc3c0aef972a2323)
(k 0xa39de57ccca19dea9c9ce533474a6666a863a4ef334c74cea69dc3c93a76a3aa66385fab48b08b57b366682c1c62ccd729de74a867e9be102669148b4160f23)))
(b 81
(b 225
(k 0x283274d5473e51713f908f28a98a77bf430dfb3b44445a7e4d9fe61a2b2b08b629de8a9f272831d95414fc797f841b14ef88ccc9998682aae63933889df23)
(b 188
(k 0x9eb94df169a3a4e99c1d111ca30a0a61a867788ebe6235d)
(k 0x7799b0d5efd13b3a533b4c3ce549c21e8f99a7693a0a889d28bb14f913387946729537c95737dfa56cfc50c6f93a5aa9a761be6656a42ef147a9a7622cc33bcde7295a15d739ec9b22e6707)))
(b 188
(k 0x111394611fd2130cdf)
(k 0x1314fce14acef4ecdf39422dfa8b946878ff445df531163f992c3276cd1277fa2e9d9caa5a7e7793d4fe1e5fba422cdf2b5fa7cad6619ca1426d314eb1fc9d224cd7f866a046315c791cca12b62333)))))))⟩,
⟨(b 169
(b 168
(k 0x15390cfd472651b09958cc38dcd4526371140c8da571d42c88aa69ea42bba7e0f68dd4c2b6b5b05512a8f652517479aa1713)
(b 203
(b 184
(k 0x1499ba06af05248e58906975791e3fc4d0738c1c56249b0c2c4a34493a49b34305de6694a0999ad4e0e39dc67b0f63091e3b92612e772147d2c55e51cfea9)
(b 192
(k 0xaf4d96e629a426e92a32645dd4b5b937071215255ef504faed1d57a0e71932c3)
(k 0x54d0715b455377b95e71a7a90c2cf540d190275c7736665a4b6924489d1f47f294e32c6b99c6a4837a255725eaaaf4664251d3d52456e2a6293ac12c2b1aee4b9621546956d07b5abe6b13)))
(b 217
(b 192
(k 0xa54754915e76a92e720e7a99a61b045b9364ba640d2835b89a66946588b1618ca89)
(k 0x77c651d2bc9939d35335154fd070c19ea6a8ea7288c2d0f47cada3e549da1eb49444a90a55499a71a267a81851bd4a930e6f1b))
(b 119
(b 224
(k 0xe344c89cf5374d5110c322c7b3358226b134aca346cdf5788ea2ce7529c74911346e3a7a852cd31347e6b03)
(b 231
(k 0x234a509fc4d8246952769c67f057609c68911d6089ab06268d9128c9c65494988abc8ea069c9cea6a2222695c751b2251147d2da4a7a304e74f4ed40e6a75)
(k 0xe34aced1db2147d114d45452185a0a8da233d11b839de4e9120ff5316e54c74bf37ca322d5e669c7490a9cde262a6364f91a8fa7b03)))
(b 187
k0
(b 112
(k 0x13313236a39138591b104a98e8abc4d0b88abc88a1695a8e0f6bf46c6f244a39aa241c5868f93a8296e44a1e888cd08b5f86a4d8aa4f92eaf38e276b)
(k 0x11d23a899ce952253d11b7aa1e8f815e9b60d4e3b491518ea1e8d84aa6ccd22d8335)))))))
(b 155
(b 153
(b 184
(k 0x1628923c9724c449463d91e498b3c8cfe58aa4518fe101999bd2641962c3)
(k 0x30a3b03415194844657695a66899629dce51523a95a82a58ea9fa068fa022670391a2a9dbb50b133a0a7282a32ae891a5741044d5683334fc9790a2b07))
(b 165
(k 0xeaa952d741d52a888a9c450b5060f33454b1)
(b 173
(k 0xa8c8c13952d24ea5c952bb4c54f25cb12250344441d528aa460f707464c130d033a98b1b)
(k 0x183192263a94a37abc1d52a37c0c1fe0e4a92e3c9625185da7c8da5ca326c6f41d5f1d22444a22618f6a096315))))
(b 176
(b 165
(k 0xf683a3753162cd4542655d4b94a58adc3da226698e2c6362ff414460f33)
(b 153
(k 0x99c852b44d2d12d99a3a4ac605775bae73390a7682c1d1531c58926268f71b)
(k 0x992e53744d2d41ca49824c9631529521172545873a962237233bcc52dccd04ddde976097290932f5099a9ab69d97307ae845c8d637ec14c7)))
(b 183
(b 153
(k 0x44abb0154cef2ed4144d330a799a2683a5a9ca931d0899094a3997628ca507f83a36ab97f3347476a0e8dd06a323)
(b 173
(k 0x1350894e557958c5454cd8dd3d230c18da56919321ea8932c99528a341cef4dd3f051d454b233ad7430e561331b4fca340ea65253f31c99294cb5dd5716790a72aba3abb9d646fd)
(k 0x574f5315112ed01225232c541454fd294476668daa280a2af7)))
(b 197
(b 92
(k 0x15d83cccc520e779e676c752144d1548c485fab194ab583049940ea3074e647052768e88fdacfd4450f25a90c1e6613d40e2afd3b56b4cd0f29646163534ed335ae26df)
(b 99
(k 0x1337ba2a799d48aa0a3d9ee58a540f7076fa2a89cb47b9368ab1ca4996449da7b9e6a5)
(b 78
(b 180
(k 0x23b414456b4cca5)
(k 0x609fc9d32c8918e769ef5b2bca50f7889da969e64ee2a91d2444515579766294a7ba0a4e89b609d426dfa2ecc132e0a8a9624fd3b2ecb188ae42a31d4452d9983f536df3052d2764703))
(k 0x1138aa931d1d4a53cca4a5ab6abaa6a2aaaa6305314c718e83a5a8e8b18aa46ed0fd1d533a8a5a669def7))))
(b 211
(b 92
(b 188
(k 0xbb034abe063e9da4c83eccceadf2942fa7a7e92a469324484f4fd226930752c144760e30e0698a728aa0a23ac3135314e4ed29576e3)
(k 0x2771d3341535db8e3a88c4c7b9be8fa2690a06809c62badf38d3f485574463b33))
(k 0x455051d4f7444445be8a9ee82cb4629e67bb1c237013ea464da26e304dbf51b3360aa5))
(k 0x7bc452340cf313b7e962a09eb15))))))),
(b 163
(b 161
(b 111
(k 0x242ada0e8894c7f165888f2b93ac99aa4aba0e96a420c731a69d628d2d4862313)
(k 0x12121a8b9fa81a6207399db5532dc7d2060f3944c27b138392a98c641b64b86a3284a1e899d69287d0fb412944e6567f2b415ab199bad098382c4fb2520d1330d46a1))
(b 179
(b 95
(b 153
(k 0xd746c2b31731a5680a4b330b6da6668da72a4a4b4d045ecb438daae204b11dc8b26cbf9996e6ba0cad)
(k 0x419b657830bdc7330cad053458d62588e40a0efa28cdb524afb6a944660e57cb430e3689a8292841b6cf72be670d133a4a4a9681dd5eb145ca31ed071b5414950b4d))
(k 0x2da752147d3dc7338c92a0e51c64ac98ea684e428b171a0444dc69998e90a1a9aa9a1c6a4a9a7d25d3a0fab1257094d4614bd333ac5ae269aa950aaf))
(b 107
(k 0xf70358cbd25133a090248a6a206b1acc5cfd44c8d98e122735a495204a3a69c7014644da429a88ccf54199a26eb)
(k 0xfb0136c6b1338bc3435abc2063686a1e7588ca373333ce9294f93f50943c84a2e83883c5d25998309b5078dc066a91))))
(b 111
(b 179
(b 161
(b 180
(k 0x610a33ba2ea9a66c909fa8dfe90a669b13f7ca4e96ad2999d68304e9ded22d8791cd165648b46b0c8ea5aa6a4251a3213333a3a3bb49d6b1)
(k 0x976d46afaa494d0f4b425a732588b474a33cae42627da6aa5190c98b83c9465fbfe4e849ae918b11a49b051b5e72a4c8ca94edf2b488ed4d334261f37))
(b 175
(b 89
(k 0x99ac60e39b8d0f17da4ab2b4aca4dd435952b385014e50f3a531aabfc9ba9274a1e83af31d)
(k 0xc3484a54dc830b2c4ea2227374cefa989d2ff43c16d90b8e0e74a668da1e1d30143e6f1d17d31ca63391a23899cde3a16307718b28ed1d15933ab671a937d235fe91))
(b 105
(k 0x117131b42d164185167f8ff3738cb11011d9628307341a2611db4cce4221e7fa2cbf9b9e49ca920ff29de4838987fa2c83405699b841ac4c3405c685)
(b 112
(k 0x29a331d2fca31c63e8a641c1c338fa29906ff1393e4c2838861d829bfcfa4487fa5c38906a335a144e50a8ea3296931338831ac6d19e0e44813ce4851b51b0ec6b22412e721da0dfe91)
(b 182
(k 0x1aea34cc30d062a3136b86120c9399a430743c465594e91a2b29d24c8b5456d2992e449430e399ce49d43d194b429d4522ff)
(k 0x48be52b48d1b43c4de3a9891d4d90664a0e1b49b20cd62a2ff35d071b5221d68538c2c90671a451333))))))
(k 0x224e11e44cd510e99baa2833bd0f384404677f94a839c61ba868dc84f31d18c5f94642889a351948d655f49687a3a098d1dfea341c13799a56ffb0c74f2f1))
(b 171
(b 107
(b 95
(k 0xa7690434d60e8689cc44db1cca1a6a142f273a6aaaaea32acaca44b8c9507b6da6639a4a889121ed2ab3)
(b 215
(b 113
(k 0x6b50a0e71cccb112518d268ca54890589ee725099e92912ef0f6459467b9024f96273)
(k 0x14653505353ad11464792d288a8250c3408741ae8eb50a225a55d39a14318e69aa5449d338899ea6a5e31a32e3))
(b 199
(k 0xf75b41deb3b6a473543486c45654c42c5de1632f2fcb31ad1370a622830754ca32ce227e859db521254d78bd34518c89430749517486da8c9660b6bae670711a50c8e62f1)
(k 0xb6d052f2cca0ada0f6b30aed2e0ef153662a115cf709fa8de2719ef19))))
(b 161
(k 0x5e98c7317c41e83092b4a31e4bb94625aa60b1318963cbac4da8eb213b92c1c4ea4b2343d09a090c318fea08c33c96543523495314b541258565df2541d666b)
(b 113
(k 0xf2e1999ecdb30d172c4779b68ba4a27cf26122446e4683a028a84e8b88d9dcef26cc33dcb16d9463cd048b82f3bc731e4619de3b9ac913d9621b62f12c45c76f7028d05b66b24a79244c34d)
(k 0x80a623acb56d2144c52523a370d1de6da2eff))))
k0)))⟩⟩,
⟨⟨(b 88
(b 196
(b 197
(k 0x11242936468de55c1c3fd32db1264cb8c4257222606929c62e5032129938c9331a5489956468fa37893c24f339d3b47c93a3f034a9c6af)
(b 169
(k 0x1415653f21489a5690d1cd1434d917741e9295a429f9b72929298a7f11)
(k 0x83cec83c34e313b4aa5a71a22991ea83a7a96925849c651c8525e1a2930736caf88af438d3f84a4a81829a549724e9251d0790a22e7)))
(b 180
(k 0x28c9715e12aaf22497494c64ec9c4252a58a8226b155265a71a64b5a222249928eaf8493a12eaf04760a2527444dba0bfc3fd12589c64a855a07492e4e38488d2652d38e4ae7)
(b 164
(k 0x264ff4d48523e8aa3681a1a0e885449a2970998fa5a12a9732c25e568fa7e9d5e8fb2515b41e5a4d50d3fc972165709)
(k 0x51e0c172e784a1a44893c25fec32f413a929ee9290a1a9a9623694139c933fd871b))))
(b 100
(b 120
(b 188
(k 0x1b685274931b41055637a6a8face95a427a9827da7e7f059889ee7a8fe6107bc0cc1a4a427d932929c67b)
(k 0xc1135b58f64ba4b1b182fd424495828492ef54441567f4aa223683dc62889fc7b25e0e719b733))
(b 99
(k 0x91bddb6519647b1dc5290a2f9b6228de3ecff4452d214b30fb84a54db449a4412d67e8f64d56b91a26525358d86dccd1b4ad4734889905333f42d9ec0bf41899fa999a6be7f)
(b 113
(k 0x34becf73fa948d1dc3ed82349ec2147b7b8ee12384bdca54444334a4c89)
(b 155
(k 0x7ba941e66a8d2048924c349564697311304112595c92660890bdd1f14d113045c9f608279a48f6959c6899a54a63)
(k 0x529847724c2952660972690214b9ec2e6527d98268912224c114cd124ce30fb609567b83f94c59214411ee9271a94c6ff)))))
(b 112
(k 0x8d1f4e71ec42a64a52cc999d2f70891f52e518a34d43ba650a5296613552c4d333a4f6c1)
(b 82
(b 120
(k 0x919ec5a8f7334ad3b264c12acfd0f45d28c99956f5)
(b 190
(k 0x1762636aa69dad51b03d8992636a8c970a39daa64989d2cce32564605159a4e667b)
(k 0x28c931ed131d29a90a4a9c612a934d4f6898ba99089519324983da4d2a9993344cf54ba22e72263da363f92b3d5138483dc6d135d83dc6d2b7e84a9a4ab3dd294453f36e66ff11f3ecf73d9eab3)))
(b 76
(b 120
(k 0x8396a7f58c14a0f5a9464984eaacc147cf723)
(b 155
(k 0x4aca5225331ec1539aa963e4cdee4ce22930b944a7a7ba4e88a3697)
(k 0x54c5a8f6519267bc8d254ac0d2f749ccc1ee46999261337b95660ad66a7d09bc552e838d28fa122247f1ecbb559ee888c12ac7b1ee88a4e66ff)))
(b 124
(k 0x2747f39c319123e8d65c9fe4a8caa32cc2963e93a12268951f4e30c47f3cdee4487b23489214e70959388633a2a26efb4951271accd293)
(k 0x2f52a52ad408daad1abd3f9126087d956bd4e9eca10a5af5575ac9a135ea99a3697))))))),
(b 113
(b 154
(b 116
(k 0x3ec66a463f8b61bd449521cb141c3d4f6429524d8b228af523e993f4850fb8fa0e8b9fa373f858bf50f3f04ac8dae2890e58a2e7e99b09)
(k 0x8d944853aa4d9aa996261cec29aaeced233da867a9530b0a2a46759d95d28d8284952d305b51912769ea7d8a326da691a122baa2b34fb26c9fbd4c348d260f6fb26d230cd8d9ea4da47515153b1f))
(k 0xfd44d2b47d2349c49e9a91a5673a361131b75b6c9684cc1d2739ced0993f926a2a7e4490af55ba1e4ea36d740c1233aa05466d92a429825b9228492d11f84a4a54a1ec3054c8e1ebb7d9c2d3))
(b 105
(b 136
(b 159
(k 0x12306f219231471b4b52b454ea2372b439c4a911b4d576538de418b1a19527d1159182ca6f96a1c8345543879521bc4b6a275224af456365ba3ee7087a9a1e8496e548870493aadcc92a62b0b)
(k 0x91c6428d0657976214af2ec286a3839ca5daa6146852ecc132636719a96ef3404e10c15763690a5a84a2ae749d0b))
(b 154
(b 116
(k 0x544ff1f465094ed2745493a5258aa68abf44ca5e0cfb2aa329425153f992a982ecff3f39c2a97751325091094fcc9948249bc9d3262a997dc8c10e75ae9fa45c9948e12548b394517324b18aa430b)
(k 0x33c0a323499623b4fd608d213afd64907153d4264a20eaa324c9b20d5e5c88d9ec5ca6c9320c9e9f6cd2c53b1f04991e753d9624191b47dea649530b))
(b 163
(b 190
(k 0x4a45356e959b64cb0c8f2d4bb47c4f5868f9764c818d0ec3265b71b)
(b 120
(k 0x87bb436a7a4984ca6db71b2dcd7)
(b 197
(k 0x30d6eb791e6dac65c9632b4fd3b10a8f843a1493275438a8b9a1c9b274836dc6c0db1f8d9da3d9525a9767a9f447cc32c56e8d84d9631b30c832ddb616d21c1c3460e6198d413ee2a99)
(k 0x47e3664a8ced11edb2ec13ab18f98664841ac4b730cc98aa1e99))))
(b 142
(k 0x8fa169d39d1b30cf512d85a2661a3e9fa128a915769ce8087d8cf2d4f5454fd2126d197aadcfd)
(k 0x1277db6c6315444df6759fa254eb939ceb71b68ba36739fa4dcfd44dd7151865b9da87854a12ed859073f444d5f1b2f52b12b5bbed2342d433848581c562855b8ba5397a3d9528d92661bb62ac9)))))
(b 136
(k 0x7d11b51a264d8aa852749529c61a9a92bece1404fd0a1a6ce28594e918fa137434a842e075d4250ae5)
(b 154
(k 0x951464a9f644c0d2345460a2a08f51bd49b48e3e64a749da2a64a165352330e3eaf)
(b 163
(k 0x33c7f26446c8f2f66a4282866d8fc6d9e939329d0a34e8de4c9b2488b119ec3324f5162369062a8fa4886d5e894d0d355a5415b5331b42abc939862147d4f41b522bd146cf122998d9c2db)
(k 0x858abac7da128d861bacfb8ab24f512d39e064eb5cdb))))))⟩,
⟨(b 92
(b 189
(k 0x3bd15334819332d0bf7bb3a66d4458dfe7799aa1a6691cd43a9ce719262999a8aa8298996638a54d5334908d1d47d5e9421ce388eabda891e58a9c296729882f77a2a6698e718e37397f21)
(b 174
(k 0x16d99a6a7d3fd3d4c4f92927c9eea1ab7390e3a0a92989411ce072d2629c9f29697ebdaa6098d7c4af991816c97c9adcbf938b3bdd31264e340e6751)
(b 204
(k 0x262b19babc8d4f490a3275098ac4ae9912d51a4677a3258a2a9898e2667d20c55184a10c638ac45357d24f70b15462a4c49996858abe42e3)
(b 154
(k 0x1c72147c242a8cedc691c640c37f5b95f312c459d5e77a3ea3962a88bd5456364e6303071d457a4aa2a77a1e5883acb53b454b157a4749)
(b 169
(k 0x2bd6147c990895199a639322c70f2c55e8ad2451d46668be1a55f03)
(k 0x103255152647914a90a32a32bc40ce3909629695f6124e71a66968814b66257dfc6395e8c932528ea1e5192bcc72c499a49ef39))))))
(b 169
(k 0xaf4dc5b1e55126413351506ca5864264c94e71120d2cd2ec5b96279529422d8a622a7b0a55bb345b255320fa991e4e73d52157d241265b2556e7a9de588bd2c48f6694703)
(b 103
(k 0x57c844e60ef73d465a7241c5b9687aabcef90d2483a666f9eaa2a47032669ca427a94629cb92650391c941fc9a1f49917c81234935b85caecaf7a8c740d25264f731)
(b 81
(b 211
(k 0x23d3939507134bf2f5331c651a0e20e5b39d234e5155e9ec90bd4395c64b8e27a9be9c92a0934ccfe251547b164c90f4710fa1e8b6971f28383adc2f51e5b926388ee4f92e1259094f493dcfacd)
(b 187
(k 0xa4c8d192bce340cc716e91b9428e7a8195ef518e57a32719955d56d23d15326934307d779466691f25)
(k 0xb737ce53d54339d253027bae2739ea399c69ea4a15cf5496072d0e644a7653a1e9291e46549295253259641d2524683d25cf39)))
(b 70
(k 0x23c4d05b23cfe4f9265f9ecb12bc27dde57bd424d1e7ca5a3d93e25d62cd0af4e94a669264a890b7ce5505c6126f9135414ac0bf33a0cb60e524449bee34e4f54dd252e62ab7)
(b 59
(k 0xd2b745543334f50fa81a92408ca929c62dd3252cb4135724c94a2e4a5265252c6933930a53a4225b85485c6328bd81852adcaf28c8f2c4e5134f531e9381)
(k 0x2dc7f25cf740c9f1ecc703c94e9244a948f))))))),
(b 111
(b 154
(k 0x1333ad46228b40d23474ff)
(b 105
(k 0x54479485114dc43de67189f9f3473ca2cbd)
(k 0x4f50d23aff1d51910da8a42e310d6f9ff031fe4183cd94f34646d8787faa5863cd0320c7538cff13354a0645b0cc264c5c88a6e7f9c65499a8ba06404f9444ef5751737d1697)))
(b 107
(b 81
(k 0x8104bba63aa09467d24c6f22a699f319133184f943d2672acc5058641992749ca6992e779f28b)
(k 0x21e5e8de8bc0d35464730bd8d90699859a4d867791edb25c206b3498fa4592ee9083c64f6d33e4e52b69ba06869c69d))
(b 95
(b 171
(k 0x61c5c67396a28b037c6e1a479c6909f2779cabd10da8a7277acc23717485c2ff)
(b 101
(k 0x80b8cff1e4f308b618ef1716c23a1a7f9c6e5)
(b 71
(k 0x152b32942a61e919268d9a67cd043960a999ff311ca71a2e52c84999d27ca6af3)
(b 51
(k 0x1ca87adc46dfe98a2290b6c1cb1d88ba43fdc643c471fcf934c79a0a323e4e345e4274cf49998e7caba4ccf93a61a9e9a6385052a5ff51)
(k 0x6394c6d8db3fd17414f943e8216f413fea27496c2a516f3)))))
(b 171
(k 0x46e1a7b444e516d99823a046f24c6ba0acc45dc2ff)
(k 0x2f63a7986c8ba026fa62631177f9be8ea2a3793a79119699fe87a3a70a2e0ec632cc295528d8a6ff6d87f9ed3b4110fa19333a47d2f4b324e2a699f28c85ec753b11)))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40040100080000000000000000000000000000, 0x40000000000000000000000000000020821a00c2000000000000000000000000000000) :=
(b 149
(b 142
(b 116
worker3.1.2.2.1
(b 176
worker2.2.2.1.2
worker0.1.1.1.1))
(b 166
(b 122
worker3.2.2.1.1
(b 112
worker2.2.2.1.1
(b 117
worker0.2.2.1.1
worker0.2.1.1.2)))
(b 136
(b 112
worker3.2.1.1.1
(b 152
worker1.2.2.2.2
worker1.1.1.1))
(b 154
worker1.1.2.1.1
(b 163
(b 112
worker0.2.2.1.2
worker2.1.2.2.2)
worker3.1.1.1.1)))))
(b 153
(b 131
worker1.2.1.1.1
(b 119
worker2.1.2.2.1
(b 143
worker1.2.1.2.2
worker0.1.1.1.2)))
(b 129
(b 163
worker3.1.1.1.2
(b 155
worker1.1.2.1.2
worker1.1.2.2.1))
(b 125
(b 147
worker2.2.1.2.2
worker2.1.1.1.1)
(b 169
(b 147
worker3.1.2.1.2
worker3.1.2.1.1)
(b 165
(b 131
worker0.1.1.2.2
(b 147
worker1.2.1.2.1
worker0.2.1.2.2))
(b 173
(b 147
worker3.2.2.1.2
worker2.1.1.1.2)
worker2.1.2.1.1)))))))

private theorem closed1 : ClosedState 279 (0x2040040100002000000000000000000000000000, 0x40000000000000000000000000000000821a00c2080000000000000000000000000000) :=
(b 131
(b 113
worker0.2.1.1.1
(b 155
worker0.1.2.2.2
(b 141
worker1.2.2.2.1
(b 92
worker3.1.1.2.2
worker2.1.1.2.1))))
(b 135
(b 155
worker2.2.1.1.2
worker1.1.1.2.2)
(b 123
(b 171
worker1.1.2.2.2
(b 161
(b 183
worker3.2.1.1.2
worker2.1.2.1.2)
(b 111
worker1.2.2.1.2
(b 141
worker2.2.2.2.2
(b 146
worker2.2.2.2.1
worker0.1.2.2.1)))))
(b 141
(b 155
worker2.2.1.1.1
worker3.2.1.2.2)
(b 125
(b 159
worker3.2.2.2.2
worker1.1.1.2.1)
worker0.1.2.1.1)))))

private theorem closed2 : ClosedState 279 (0x40440100002000000000000000000000000000, 0x40000000000000000000000000000020821a00c2080000000000000000000000000000) :=
(b 143
(b 161
(b 176
worker3.2.2.2.1
worker0.1.2.1.2)
(b 166
worker3.2.1.2.1
(b 171
worker3.1.2.2.2
worker2.1.1.2.2)))
(b 131
(b 159
worker0.2.2.2.1
(b 163
worker0.2.2.2.2
worker3.1.1.2.1))
(b 141
(b 155
worker1.2.2.1.1
worker1.2.1.1.2)
(b 155
worker0.1.1.2.1
(b 149
worker0.2.1.2.1
worker2.2.1.2.1)))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1.result
