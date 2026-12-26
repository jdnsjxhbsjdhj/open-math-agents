import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1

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

private def cellTable : Nat := 0x2210a8441a090280c01fcfd7e3e9f2f87bbd9e8f3793c1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258abd5cad55aa952a853a9548a3512853e9e4ea6d329549a49208f46a1d0a83409fcfa7b3d1e4ee763a9cce471381bcdc6d359a4d06733194c86330980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e87034180b050241108038180a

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
private theorem worker0 : ((((ClosedState 279 (0x100000000c0100110000000000000000000000000000000, 0x40000000000000000000000440044004144d0004000000000000000000000000000000) ∧
ClosedState 279 (0x1000000000000080040100110000000000000000000000000000000, 0x40000000000000000040100000004024944d0000000001004010000000000000000000)) ∧
(ClosedState 279 (0x2000040300110000000000000000000000000000000, 0x4000000000000000000000000000c824944d0000000000000000000000000000000000) ∧
ClosedState 279 (0x4000000000002040100110000000000000000000000000000000, 0x40000000000000000000100000004004944d0000000001004010040000000000000000))) ∧
((ClosedState 279 (0x400000000c0100110000000000000000000000000000000, 0x4000000000000000000000000004c004104d0000000000000000000000000000000000) ∧
ClosedState 279 (0x4000000080000040100110000000000000000000000000000000, 0x40000000000000000000100400024824944d0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x40000c0100110000040000000000000000000000000, 0x40000000000000000000100000004004104d0000000000000000000000000000000000) ∧
ClosedState 279 (0x80044100110000000000000000000000000000000, 0x40000000000000000000000140004424904d0000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x40080020040100110000000000000000000000000000000, 0x40000000000000000000000000024c24944d0000000000000000000000000000000000) ∧
ClosedState 279 (0x2040100110000000000000000000000000000000, 0x40000000000000000040100000004004944d0000000001004010040000000000000000)) ∧
(ClosedState 279 (0x40080000040100110000000000000000000000000000000, 0x40000000000000000000000000024e24944d0000000000000000000000000000000000) ∧
ClosedState 279 (0x40080040040100110000000000000000000000000000000, 0x40000000000000000000000000024824944d0000000000000000000000000000000000))) ∧
((ClosedState 279 (0xc0044100110000000000000000000000000000000, 0x40000000000000000000000100004024904d0000000000000000000000000000000000) ∧
ClosedState 279 (0x400008000c0100110000000000000000000000000000000, 0x40000000000000000000000000044004104d0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x10000002044100110000000000000000000000000000000, 0x40000000000000000000000004004004904d0000000000000000000000000000000000) ∧
(ClosedState 279 (0x400080040100110000001000000000000000000000000, 0x40000000000000000000100000004024944d0000000000000000000000000000000000) ∧
ClosedState 279 (0x100000000c4100110000000000000000000000000000000, 0x40000000000000000000000440044004104d0000000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 114
(b 92
(b 76
(b 192
(k 0x2e23910f2c4729c9f678d04411c4216f1589ce9d887d05514e5da4c8a8c3d2180a627aa4f872a729)
(b 168
(k 0xbe97f215557137c286bf37f0f510a52beaa58ca45295e6c9965097e6fd04c6a82a1ae244b2339)
(k 0x948e4c2163013c4ff5a8a16f8812952154474a0e78a027dac5391c47b551ce5095e1db07405627da427896adb)))
(b 86
(k 0x1715f4106b12cae248997950b265ac281265790b5206826fa5e7497e48da438cb5839bf211f6839ca17eb1284b541c85768d32fccb39df339)
(b 66
(b 202
(k 0x28299bb4e7404fb0bf7d9ca7696b691da7d9f273a0eb1071da5557d8bf809f30f)
(b 226
(k 0xe9078d064a6f857965cf0f01cc06527f9f2749dab5025ca63643a9aa1a82102af2f4b17396ee3)
(k 0xc3878e548138cfb4bc2e61e9994d5421ea73c46f39cb70a517e1e4996e398e72a24b872fce70e7c3a0e42aaa7cb8d0341)))
(b 196
(k 0x4bd3d3b4f13fd074e412c39a0a5274a628dc340d987d0472b8c94f5)
(b 206
(k 0x490b58ba426f9648532cd73c4911075396a789b25f85ada6366f9442d8fe48936399422867894e8b9024b7182fb4ca52c56a0fb929f26f92cff3659639)
(k 0x2c4286037153561105211c439d6a71ba42d5e237a1e40922719626b8e38704796cf6378fe488d63986f92ca1408e329))))))
(b 102
(b 125
(k 0x1f6d7224f9214870bf6b913471e62bdf67f92c24dae44c6cf5)
(b 153
(k 0x295932f2bc41345134842fc5520c6b115022646f204ca4e44d19512a105aa3e16808d6d7)
(k 0x934795ebf2c4f5054a257e699a22fd5e59294142b1769ce1e32b4848769883ac5ae830a56991e72847bc4f36b95eb5)))
(b 112
(b 86
(k 0x3958d1050d09416ae53d4fb38cedc3cf4e9)
(b 76
(k 0x4158a5cfa3ecd71054a2a29c9f4835095491041c38aab89224087294c9425)
(k 0x23d33052894ca2cc3c0d74d896829124cb10caaa8522ca5a0d74d8e4611e865d048f3a5292bc5920c9a810a11c65a90665d552d141789da7a9f69ccf49a504a51395aa84c27d)))
(b 107
(b 82
(k 0x162a117e5292f0f0fb3d4d6cb055294993090a3a9ea27abf44cf55092ee3)
(k 0x10f0e42ca1e30934f11cc17250965295049a9293949431309f443c4d3ece3b484961e390953938c87a0a141c641a693220e93264df2c859105292664a0830541ceb132f9125c390a4c94259bee7275))
(b 117
(k 0x50ce525294cb25a3aa449b0751c849becc22692e399ea5882aa7a613d491127949d5428107a9b30f549264d94a035cf5023a8b2829ea1ca42e35099689)
(k 0x9968ae4e51725882f5c6419968752a04b50d75492e659724590203948ae4891d542df))))))
(b 90
(b 202
(b 127
(k 0x12d224bf10b5396a7697ef945cb72e41cabf32cb73b4a5539720ed53a9566fb)
(b 181
(k 0x405be72ad4b916a7da7a729ae5cadc2eb53254fb44a86969721f2d7324fb13779b94df2b85a4e532493809f28ea267abf)
(b 199
(k 0x284b908b9ae5cc34c244a4a3abcce7092da56e5f94e6bafa9e89eadce72fca144c0435dbe1beab5a966142d32a6d721ced32d4e5f8eaf9)
(b 208
(k 0x117a0912a1394539d64997e5c9ae729030516986aaa6b9be5cbcc7597e7394e3aa266b9ca31a932dce544c042dca7af9be24a9eb957e6da0efb)
(b 226
(k 0x6bb7c6b94e5f92a408ed205cef945c1caa7618b28b9660b961adca735d2627ab72fca529d292cd020bf12a9c952dd130111e739566494a54926628224aaa7254a914469234154954f4c2815f966fb)
(k 0xd75ab7ce34042260a83a02bf0c272a0283adc750b921ca53160a284df29d072ac9539cb74f4b330850afcea81))))))
(b 194
(b 112
(b 216
(k 0x26e83afdca6bbfcb94b49d9ca49a1ea2bec69a5e7d9966fa0e4dcb537daef10a14086ba6c8f2a4d91023aa8472669323954f968a292d6949c990511a4722a8eaf119635b344af5)
(k 0x284755040d0f33c5535a4cda09ea3ac941bf6932de2799ce9ac352d))
(b 102
(b 66
(k 0x4050b394959c63594a8e96928c650a371a549947b0c494cd618e66ba5a202e54bcf3aaafcb3)
(b 196
(k 0xbf1941cae732dfe838bf7d8351954f255eb55)
(k 0x11e7732c6f29432caa4a91e51b0cb30ab7d91e1a8f93cdae668619bca34aafc3fdce668550aaf938d1341d25ba8b54a9073fcf33ece71ce7fafc4b41)))
(b 92
(k 0x1841c88141d42879e2b91d4d526cc932ccd294a90ea87946404a37390b66ad4405c6939557f99a15593c05ea28c5d66e11edf4bcb5aaa4a391c4651d5f2bf)
(k 0x80ad462942df146cd1d4406d2aa8eabf06b9d4f923d9a4b9566f9860c3254b4a101e8c2ab196aaa0a5adf5c9251543d0f2529ea5091a2ad547d24a750fb156ea7fa1a614b57e81))))
(b 206
(b 192
(k 0x42c5c9c687bcd174f4cd394e72168799a6fa3e739caf910b38d233957e62996fb)
(b 112
(k 0x979e30b45ced37d0f50ce539c43dca799c6ff)
(k 0x5d4ba9f2bf0ff558d2df038eb6bf9785fa8c7973a36156ba8e5be8124e7da5e879c6a19fe0967fafcb573a3678a54869fe739da12fb1afccb50cb338df635cb550df2a7)))
(b 86
(k 0xe52ab5080be4f54a8aa97afcf32cccd12ab7)
(b 66
(k 0xbfba96495294b73ccb3)
(k 0x495eb0f4c492aaa1f4812552f1ae72a027aa8a769e60b5b3a6301979670e0fa51afc95186a74c4cd0d780adc7c9e6978f537cb9494e780837daf013ce6259b887aadd6639))))))
(b 194
(b 82
(b 76
(k 0x36c3ed4a5795671b245892a1c6993d55e2a9566f87fcad6ea107d8f56e5895e50956bf)
(b 66
(b 104
(k 0x1e775434953252712af90f24bc953ecd74d56586aea202a13ece329cbf92da44a9c6629726f9ce528395fe8f1cc2bc7239a54c35f86fae4c52dc7a9f67fafd4355)
(b 153
(k 0x3ee4a2d2a14ca264192e7fabcd71f67fafc0cabf35d863b9065296658843a64496d2fb44cff57a9caa9ce2027ada57e58864da48325cbf3fd5e95)
(k 0x1f6b12e4d737ce70a77295e529b2bf0bf51c74739ae589724a841eeb393154283)))
(b 56
(k 0x15436dae58a9c3fc99578978d673b0cd5344c92c43ca2697a42af53b8c5f850a1b971cead90739deaa4d54f22d30d5f45894a2090e738f218747294c92c4e76bd554eab)
(b 46
(b 216
(k 0x12a7f494db284f518a5b99a739aa6b99626ca12bc735f9e4df15452a568e9865786bafcaf24cc3294a15587fafcc9104832c521355c630cd71aef5484e717e4991efb2c596a7)
(k 0x55c943e525558f4730cb4aa14551ae8e8b139cbf55842bfd0d39d9641ce7495c6a71eab0a1b2d))
(k 0x3d411b65bfcb73d54e51aea3ed549943495)))))
(b 102
(b 66
(b 216
(b 153
(k 0x2367aabc216bfb4992879e258a0283bec30d7e6896a6495e1e67aabd332f)
(k 0x7aabc1629555ad22bc8f39ca521d6a4ccbc7f9ce7aa0258a2e839e293b94831ea7890621ef139cf55ab3458a1e52986fb))
(b 188
k0
(b 226
(k 0x2c59afb43cff404f5101859ea7c86b9ea808f50f47a72b50e5698ff3e5ae5f858afdf6ab042d7f257d9e27f9ea868fb3d65ee3)
(k 0x2e30d4e41aef13fcfb39d71125789cf0f1f2789fee3ca8f93eccd1e67ca0ce39cd0499))))
(b 74
(k 0x8330c471d0c33790e58c2cc926425d86589ac1f683619615a8bf335924ca3c2547a38cff20ccd2c44a08f72ad4832c49a196ff6d92f2561b2d)
(b 196
(k 0x25e3d4e51d32c4bde27990f7a82bdc6bf2c4837da0f55)
(b 216
(k 0x20c791a954a306ba3d06650d7789f6951460b520dae66a3c9932872ad46b32c654685797ee30c3379e258b2c05f47894f63f8ca3bad52a3920e97882669327d91aba85bad4af324f24d)
(k 0x15e47ad4fb1f6e3052becd741a3a7f97e0cd78b4ce735d6a3c4fb434f96580989a851251ea5465235c741)))))
(k 0xf99cad37522c511e40eb3930b343aadc9681f6e3579565296ed537c1892a12ae33fd5e5556ec903c64a9cb8d5e6696ea130a64bf)))
(b 202
(b 66
(b 102
(b 127
(k 0x216839bbe41628f42d065794a5fbec5f8ce648a510d41e8a89ac4f94185fbcd6aed)
(b 109
(k 0x1073952d1caaaa1a83864aacaf7d9f37f1f280a0e509ae7dd4c1dae530e02216e37d9ae8bda43a50b2bdf2758f9325da8e9e68310173a3a85a2e75897b25f61925fa2555535134751776a5b3d)
(b 181
(k 0x7cb5ca53253d3ec325f67695e21b3b405ca10143a267abf)
(k 0x106e335c38ddabf404769e680a0e729f29320a80a2627a89439ae106c3324bf7dd140bec338cb57c9d67997e16b552fddb330e7579c6768872dc72b0cb335e028b871b0cab0e649896bf2cdf769))))
(b 94
(k 0x69abc334fb579ae5c9565ba5c749f6809ae529660f93aa959ac904b92c87579265b8e3b4857b14ed2e4d3999f62cd9aa1)
(b 110
(k 0x2c5427539c974f41d5424badcd70f93a9261552a9d4eb4f542cd)
(b 86
(k 0x16aed4aafcfb41ce7334d705aafd2a6b99aa5162a10415a942409164a9ce434570b1808de40cf57eab)
(k 0x1434176a037561cf30b16a96e3f9ae5c880ac4ed5042c67ae95f90617f053e4cd3ed42950fe4f501294d73ed42738b48f50d3ed414957eab)))))
(b 82
(b 102
(k 0xe90bf5a5ca7d94a439426b8a52c4d741876b5569344143212b882c320c5058641b5dc643471a568fa6efb44cd7659341f2b11ecc92355628a7a35ce323c4b20ccb3349a2fcca19d0b23c66b2caa89)
(k 0x294b30e9104ea0e6a135c97224e759954ab0c95594a4a972719ae294952bc9b5f8a52bd2d134b34b8f459852942b325cd73a9965c92a85))
(b 102
(k 0x6bc2df22c5da64a03873a47d9d259cb48396a65a3666966648771bd1b3357e2363b894435da12866bb4aa65854255da048ae209964199a2d11b41a1ac6966be9156289)
(k 0x2144d058b957e894b49533499))))
(b 82
(b 86
(k 0x1c655afe7a9292e5b924156df2de7a6d9ce66984550e55f9066699646876be4cb36c9a32caa5b8caa7)
(b 76
(k 0x62a84a5334972c4bf504c3ae21568279adc71066b5d426a9ceb3)
(b 66
(k 0x20e8e9f25c94a5096e4190b3ccf94f5c61e7254f4f955d045c956579aa4f4a32fc8d334b75090a5914e83aaa5ca568ea1e669ceb3)
(b 56
(k 0x17f1b9e964413cca72cd2d474284826d87a598aabaa421431b2fce732cf21c6d741cbf39cdf3341aeff20b2d2153d544743d395fe41d0a798aa10755e1df2474e343ce7066d1d1b7fb2d4f41)
(k 0x13d538f4db474b3)))))
(k 0x2cad42e556df06122546cd2fc8f996a5962649329086063a511da5596265c8571448c245d0f42d073ce5aa7)))))),
(b 66
(b 184
(b 194
(k 0x66972a552cdf3952f48c29cdf28696728df97853c8d0f3859ab51625c82660f2f52c912052a0af23da656a9d9ad10c9928a16f96a45a0e099358fa911e481234b15b8912858ec5)
(k 0x25e769233b56e4a872a9c2bc59c3ae274a547d5da3a2877d4744764e7acbc29c8d25473873058f032042060e6f8df2ecb553446b1cb75c89529c711dac7314b7728539447128c992059b49))
(b 226
(b 180
(b 121
(k 0x3deb28d3bc81264e9)
(k 0x12abb12a74a9c8d31c34e6e809627f8c77698c3354e639de31ca72c51b494ef5a9a3270ad3f9be4687baeccd30d4e990c724e1e9192350d3529cb15aa16234a740d0b4d5dab7))
(b 174
(k 0x5c65e6fa9a7a9d32342c2e293ad6466898b1b1325b8a53452a0b566a9cc52e45698ab7255232524a31829e46b593a1e25ed13fc9337d321ea92ad56e2acb722c8d62ca549)
(k 0x10143c43d9285853b444896e629565654f0f77c953d4d46387da2f298d99a7ba1677be4e9)))
(b 174
k0
(b 194
(b 180
k0
(b 168
k0
(b 220
(k 0x83ba5021f6ff43ccd5398ef310153a0a4a9960cb53c750749d057f83155a912bc952dc0ad97c048f32d6a4995ea71625798a5ba061eef)
(k 0x1325a8295f6a7335fe31d8a68bcc12305688cac9c40b15057f85ab1c49d6a5ba9cab314af1924894e5ba061eef))))
(b 200
k0
(b 180
(k 0x91204a73a4d1b8bbc50c91468e24c97616b0f344ed539d359)
(k 0x29cc72c481246808c5204a72dd5948d755261e7da2eef42d6118e2b30f0a348bfcab204d1053946e240d740b2915194255b15de5da0a4cc74e9)))))))
(b 56
(b 114
(b 94
(k 0xa165a4cd313ccf444b90fb8799e1da50b54d333cc953972a514e5cb44369035b8a2a6cc9889b630e6aae24dc54f33dc13e776a992509021dc6b205364554541c454ed7)
(b 82
(b 141
(k 0x4fa3a93ca482c854954427e4e50c34b7063c860e545be8d96f1513e858fe4784f9cd360fb14d3650b2c8f365053dd4f11)
(k 0xa106fc55057696e9326d29444ef0ef6a8ef67a46649b2399da22a7f996a750972a50b15395e4d972d1))
(b 102
(b 91
(k 0x14231c9d5d2dd113cd5141409f639ef4b90992609c40d794a221b8a9de11ed7324a53fcc669)
(k 0x3bd0645942a50514f8c68888f27e42b509fa2888a0c393062a20c8f90b5c13e6b2854a23a94a4288a7c4a6ba8f6b9b4d10b535d62458b52a290b5c8b4f9c44594a2d4d10d55896a82b5d1e69))
(k 0x11eef2c4af10f2dd6a0d958b1c34addae68a6c30f154455e639ae938a52d5de2b4595ba4c5ba460de31ad5036b94a7f9bea1))))
(b 122
(b 102
(k 0x3599a368d2a52c41dd2637936418d211591b3cd9334e146962b5079a29f281841be48b234ad90aa26090b2c48d24c9b0e2468d276ad62ad7)
(k 0x2228127c691b4ad3bd034547a9e440d1124a8cc114a3c9aa0b9a8c347940d150cf86a2a88a06c5304932954224234c3529444509362a8d72e4c51dce12be1a349e56a8d))
(b 162
(b 102
(b 112
(k 0x6aa944f529a28691064246a1ab52041a65e9e855997452d49f42e2211e9ea161310642d7)
(k 0x20b0f080a7cf531a0a0c6cf38cad23d5ed149cd711d388ca978d2468aeca4f942c27c8da5c750d544a20ca8b20d0d32c692228695d8ea34c6253454348f27c6991e97c860ab5))
(k 0x64ae41edae688c63dc4a55e97b251d62aac079a2aad8a25e7bd15ae71996b7))
(b 82
(b 194
(k 0x6bac407ab71fc6d559be71b242bce56283f8daab6b9a2cf05bb5d567f9be4994a419c6608aaa1050b4cd93ed2352883ac4e3324a52bda229411ed58399a6cac4a126cc92ddaea7)
(k 0x37ca74843c86bb34df2dd421e9b63899214acd395711aa6696e58b5d4f153a447c9f29da25299a5083caaca3956a7155af11))
(b 74
(k 0xd72acb524216acd32cb14854d37cc3324e58aa5e749e609f66a5ed11073cad499032ad4b18aa966493279b5e52a7314f7)
(k 0x9f56c4467adccd37cc105bc3d9a5784f91b2f2946523d6a07f5295a5893e47b34e568903304b12d44558283a22832ba304b78aa3daea7))))))
(b 141
(b 122
(b 111
(b 92
(b 184
(k 0x25f0b41480a168da0a95a6607b488e62d91a0c70126cf35197e1d230978fb5180a47711012c6d3115341ea8f709ca4da02284f5858388ca3cc947d0fd0f09f82962939ae5f29)
(k 0x1294fc2d0123c7d535034d45887d5c450c16a246c34f907ada65e319628289311))
(b 88
(k 0x10f4453542d5148503414f307da888f1ac7726cf21ac9b0a8d1d3eaca427d294ab0d10d3cca747565a8a2315)
(k 0x27cf2249f46924c1671fa3c6949c51328c6a71c4bb10da8a225ba2a4d8e21273161b5121686a0688c54fa91)))
(b 105
(k 0x419263ca9c499f4710629bc7b24cda09b1e9eb15434fa51a8a9106b2fa1e7b92624962419c695)
(b 102
(k 0x25e2bb340f7056aa2aa533c6c8c647a2a39ac49b)
(k 0x4aac4a51b422ac5435035b946609763354a911e406b91b146342c48d1a4a937150f5488da206791b51a2ac1572164951f4a35888aa05035d888c7d2526d294550b3d47aa423ec0d6ea1))))
(b 162
(b 102
(k 0x415c55332c8f25f591531d534f94f52124a8e818d2b0ba59952c5519395211eb526c772960a09b87d15054850b5bca40ca28ad65e16a9523ccb2b4c67f95232c9b244654f50b28e7fa3d6f11)
(b 90
(k 0x5164771535655653b3dd05082a4e7d5ad444cc5957481b8ab2c0c750b3e44152a1550f1f4b528e8a20b0d5147d4bea3290a9415720f53e93647d150b4bd6e28eb49f50b2556b11)
(k 0x50ae49524c8d26d1129426d92b702ac153e6596e52893ae35146d615653d04be175d4f90671997295a52a54a3abb)))
(b 194
(b 102
(k 0x6cc1d0b204b743d1b4951d21e9296e55c0d211020ca51204a55b9569096b1107f588f25b9325d847ad47f20c9523683a4abb329563483da5411e7b20d6a5528d2235420dcab13350315)
(b 112
(k 0x8aa04ad0958aaeca12d4978f55740fa6b094557ad1622868df26ec91cccf26f0b06f1a956408aaa68faf58aa44b1)
(k 0x36b15a148c44ab0ad4c8559dc436a255a226d5854d48b7ca307160b34450bb6f98a0dadf559465296266a0406393ad505488e24c90258976136bb2d479284df1ea83a5e5590288a3666a462a95)))
(b 114
(k 0x25525474164991b55149497a56e21b423af7a88d232932082658aa6aa7494a8a570f033cc7148423c65264f353a1a4892b59)
(b 90
(b 218
(k 0x1231433249b5b99a7bc350541cf33e51d172558aa3194e4f51f5b91f4fd3b4acf34bed311)
(b 182
(k 0x91a6cdf2b4a92ac456e2a391e3650b434be19f1fa28cd0fe9b364a124c9597adcf328e64a869da6a85853c54633646b42c950f67d2ae4e1678aa8ef54ae5eb5)
(k 0xb2b543602df42d353dcf3085add274544a8cd4556e479326297220cbd0dc388dc9d3d334f7091c9d6e4ccc93d495544cd8a9b72fb89e703)))
k0)))))
(b 121
(b 90
(b 162
(k 0xad51416b2f31e1e868e282c9559535173e53d105a89519799e65ca45b99e46c447a85ac3d1a5487a369031d)
(b 122
(k 0x8aae41f55a619725499e519b6e5444df1ea7f9da7299ea1)
(k 0x12f649363e8da1eb2f3dcb279c0c4107d5096a5b8ff37cc93d65f110daa29e67ca3a8684149503285355bd64979720f588a46a13ecc96f9ca3ed034bd0d05aa6dca5697250c556f29)))
(k 0xb73e9e42bcf27783cc94ef444f7649b60f5558f25b8ab2950a04b51c41e41e53e5c9de4da34715a95a369025183cbd440e46369ea7f96a6fa3542c7))
(b 111
(b 122
(b 92
(k 0x24a4676a6b51162384ed2c6a2949c685c35815d55d3e442d2fb4c4456d2f709726788598dc61f52f42ced82963212027a9b22870f7094a21787535da206ed2e4f5978cd43d6315)
(k 0x242ed328d28f3bcb71ea589f47112f4f91e6695a5c891a53514443953e5c9531540d0d3e94a9126c4bde629c798ea6a5150f172ff888295de912c4a1484485da7929e1a484f53847fae4a52c62a8d))
(b 114
(k 0x11550a5e7293628b29495de6506a2aa44b91c414551879f23182c4b294da60674863414b11247186887bbd593a459077829c4492c6421be97964713a5072c4879be38ca62a95)
(b 90
(b 162
(k 0x8ed15114bce1414949aa699d670ad2ff23a9496e88ad22bb1d4bd1a2a53d4449f2dcf94352a435455a4b74f471564b4c451d4a4fb0f)
(b 194
(k 0x4f99a97c454d41c2aa9c50a1e97adc4345f3ea166791e658df3fe5e95)
(k 0x254bf0d1da92c552f17187a9a2de467ba1616f3d21e1bf238adc65f033cc4061e509720f70f66a8a79a1627ccd3fca71fe951a670a1e80ade5f110e140d0f5152f3ccf9b484fd150f334952de2359)))
(b 161
k0
(b 162
(k 0xf46928c511643d8821e4c65895225e94c3ca29524225f294451d87aa27fa3497a16908cac3d2154523949f234c5a65ee133e2265)
(k 0x3d699c27196220a548d1063c9ca4d87a5187b23d2f2c50b32d2a2aa9c69))))))
(b 161
(b 122
(k 0x14ed5234af2a4bd2e415a5f53b34435aa8e85ca5f512c4ad81ab2162bb2848d1e64293)
(k 0x3265ea6adc608c95b92b595448107f2456e6f8a1484df408485266d19551454ac882329328a8b240a854e16297da5051c4e9071a6505acc845470e6fc552abb))
(b 101
(b 181
(k 0xb73fa04ad31c1aca926d7260a44358d93bc331ad02208ca5c98e26c7f204c90650333d2abb06cbed714bd875d8fb0f64096ecd2565263835c9d052dccd475dea7)
(k 0x1a68197769102489920a269bed051ace138cc93543f9023692a46922cd53ca44bd4e66b1c1cd7632cd33851d539eaef))
(k 0x2e432d4e4095e6f9723892a649432906f9b4d65c942196a737d2abb17269b1c29d965e98664972709a6ef))))))))⟩,
⟨(b 127
(b 161
(b 118
(b 102
(k 0x4b5033e53548545092d16829ca16aaa0b1524a1ad87204a531cfd4962b19)
(k 0x37e733528503494fd1391fd4a127253f48d56925424fd40d4254c9c56ad22ce1263a5a90a1b0b0ff529265197e9292a42896a447f54849c949131d392355a031205667f294952454319))
(b 174
(k 0x91424bf29c568df56e725f8c792c9cfd0a13097e5b85bc2539489fac9212324a14ce7263ac435859df53544cc99c884c14ff31d13a69fa4dd234ce4b19)
(b 125
(k 0x42cc2910ff4546393a3254a9c2b4a746a16b7)
(b 202
(b 90
(k 0x27b09166f946ca74b437d6685a0a469930d2be859f291a766fa6a89c54519be538895ba1664a2663850984a72b48ad6c8b95adf44d6719)
(k 0x10ab122458992a71ccdf2644554e8595ab307ec15154654e0fd64a2a7ca268fa9d62119509d4891c4811f28ca2aa728d664ca0cb7))
(k 0x1094b4ef3f43f4dfa0c5452952478ea5195a6381dcc2a12a56f1910d485de10658a9c4962ab32b4a9256324c88129d2542d092b4c73f429d06b13268e9f)))))
(b 164
(b 125
(k 0x10b464992b4bf047d0652cae4e4ea161197fa168f11995a16831fe8ca568f93a89a05860f236c64ef4e56ea7)
(b 181
(k 0x2fcb3216419626ca327fa9c9947c23d4e4c9524d9b2c91364b94e49a16568b2b7)
(b 97
(k 0x216a723ca114e709b264ac4a52a4ad0816c9414b5191b285ce54e56acc99)
(b 83
(k 0x2c4b318e94a2a7e927575818ca9c9908598423cc26fb243d5997e4b93a4ad0512d61aab3b3f450d53aac5c47d66d91668f993232aa7c93a96a4b0b12ba7c654f39)
(k 0x217258ca048d11992acc9d264fd)))))
(b 162
(b 125
(k 0xad294752745164646e327fa162830b22345274a9052c8e8b1961a9c8594a5f945488d2308f228b414454eb7)
(b 90
(k 0x152c3a3c442b4a5a28a2984a949cdb358b32311984aa694a831709cafd052a475a2a2eaea1afd1415564e11e6130c9d9c8614650d5b8eb0b)
(k 0x2ce17253f430cfd48d175384264b0b45d662468ba161c632232c9588279850b46586a70929862e1d616b39ca0c42e724e9460758bacd5226c7542d6f0f0a72cdc249cc71d4b3859fa569529f)))
(b 170
(k 0x142cb4aca91d4c70a16c94ab128a95896d0d1b455429ea16c1)
(b 178
(k 0x2567d44425aa15996e8c93a58a22d912e608fe95a1e4f9630b)
(b 186
(k 0x9f88b64c33851716e4fc2c11153addfe50b2c42e2ac1085d1d2b32d1341cdf46e2a16f2d4d5690ffa3d162291)
(k 0x18e8bc0c5a55330ccb284ad42cb748813691a3c2ca140d8f110ff244c31ac245fecb42e2260893b660614fb4982851432543d2d3e43a9865b98282962a2d562b29)))))))
(b 147
(b 119
(b 164
(k 0x10237a42a72a47522a96a3214e612247521c23ceaa90c2a33149d9ca4418512949de1745a64e859bcc528d220fe8726d02ab)
(k 0x2a62284a45192ac51c0d0b12e43a16c1145a39064e96e95946515332a4a331556ef))
(b 123
(b 143
(k 0x10d48a1222a92a42f340d7662a1e40a7c24d224d91e4f902ab28c1025d4b98a5190e11948bcd0d40d2687936b3)
(k 0x488ea89a0a8f0a935895c14f350d1e5da270150405b47aae6624d3608f79a32911f552e11332acd65193e484a32ae0a8983cec682a7ca32acb34dc2c22e978991e23d2b2cc4b28c735493eed))
(b 165
k0
(b 117
(b 95
(k 0x9fa1a568cbcc4f840a46328195687c05354ec48849d46f34f9563aa1f0b)
(k 0x10b076c9ca7499390ad8ca1a84bb53b286866b24e799068b89f28cab3050985c1479835c9cef1f5c2518ee28ca714e488c71920ddaa9))
(k 0x139779766b0f327cd62ecb327cab4dc2c4d896a053e5484b4da9f5da425196ed945c4ccab1d44b50a264186310331a32b320ca354976ed1e60ab93bcdc29d93949c40aac9928c9d2ddb29ab14c1)))))
(b 143
(b 122
(k 0x18cb70b3819a629d825d96ea124c9b27cc514b41926abab69d853b8e8688882c0d3910576a169f4454350a36b1)
(b 112
(b 186
(k 0x494da30a24cf2850914404150dfe4a8da2265a04049cb5966d3fde6a2a42559c6a713340a1e8a9268d9119ca1291)
(k 0x444aca0e869258a844bce4221e891d52d3d622bb0aab2d0f2c4a188892d04754b5e68da4286ca4929da1631b86a4253a22217071120da894b50b53a4f2579ce464942489db09))
(b 102
(b 182
(k 0x1192049f294a924c4f8de8795214499204971064ca424098ca979aec50906224f520d0331a36b1091498f5408a24c8de58a06c3)
(k 0x142f335409393bcd969ca4281aecd3126c13fc9c9f279a1625a637ea428c9fe4b50b2524c9229cbcd214d526c30419da31ac67281a325d9826593e549871b))
(k 0x1428132450d6293892a2592508e67f8a13fd0f7aaeca9464c51762048333ca524cc53fcd53053e61c1d1b))))
(b 119
(b 162
(b 90
(b 186
(k 0x40c2d573f4a0ce429ca242cc66295295a7369424c3a228d853a0537214f525e4629ca914f2b2adfb45)
(k 0x5152922212a7ab49e67cd050d4e48d82adfb3d4a616216a2ce53d5a54e613d509063859ea9d))
(b 102
(b 125
(k 0xa594252a04a90958da165f8ee6f2747fa869d8b4994b78594a4648c9fb453e63693)
(k 0x1454a485c84b4a8b191418d8933f60a18616589418cce4284b737902145a585b1b14ba092e52c148cadd26ab07ecad016a88cbf60a06324c81aec64f95a54d4a42d26124d55aea724ec9616e3))
(k 0x51da6164eb8c5f90b0a31ce164b98ab17199652830c64a13d458a755681)))
(b 122
(k 0x29c912b4a11fc9b2c5191d411e632454e58cac95a065890b28582f516220d4e8c92e6a831a9d05509fe28ca71bc852447f274a1051ce50d465213197e3aab4972de16e3)
(b 117
(b 187
k0
(b 153
(k 0x40c34fd2c442d464e963371621470b29502568f2558e24ec9503091a060a95962499fe0e76941c28ed3194b521073588de5190532d2656ce616a7)
(k 0x815b53720ccb1e4156619c89b3266e911225599632430a44ab32d19242489470b9c9fea7)))
(b 102
(b 187
(k 0x859972956485c6448942fd)
(k 0x32d0b40d594a48c9ea7e92d275193d59681c447983e5070b048a8e1691a76f340d119c9ea1fe9588ef32aa7ac2e521e685b8e32465391058cd150b0a5c2dc69da872d3d5fb07))
(k 0x204f5294ab2844e4c98c93214264b8d293d51146d0281a12465114e4a1184a2a0eaba66f546d0338d22b7)))))
(b 135
(b 162
(b 179
(b 109
(k 0x9b43cab49c9718ca711e539563e966e3)
(k 0xa7075b4a7d0f08148992b331c971191d536b728cab0e3638ea5b8ff38c974fa6613f27092a15216394ee332d0931ab4518e63093a4f95613abb2ae4a27c834052718d4ebf))
(b 125
(k 0x9b2b41ce4e4d95abb21497274ab2a418e8a9cad24393a20d2b46cff0652446324e8b195f839c8c9b3fd6ea7)
(b 161
(k 0x29d2345cb4c345f957214245fa2e29e4286a12c913951522156c92a5090976495aadce5664f98e0e6912ac0d641a468a90a4a55a9d7f19)
(b 173
(k 0x31a9c9d28cc72acb32dc9726c4894ea111e5996e54956c9)
(k 0x4f8c654d1509082a9d063a9462ed525b95656c5cb1095b251e7fa8e88a2e9195a54a3624cad2a4b32dea629cbf244ab2ccb71228caa52b06395a363596eb10914095646d4553b2682e1)))))
(b 161
(b 117
(k 0x24c5b6329592b146c952c3593e41c2e6e0c727324db81820e2b2b4cd4b40d0b53ce420e9693a320a754a4c9d2aca327e562a49f28d921568727e1725)
(k 0xc924ca72042856654903191194889f24d1958d4740d5ac7))
(b 164
(b 117
(k 0x50d5b4642c64a10131d0d4f2b1ccff0a74193651956c91394fa5655a4a87996419f30b)
(k 0x24abb41ccb09f5d9628999642ccb24c9b2ce0ea70a7499924d8d680a168c8ee23283a4d2b3fc8d42d96b721626690a1f0b284ff56926c7))
(k 0x24e0eb1404c73f52311940cfd53b2cc905a632a0c6d4e869767c9fa04cdf369484c68dab58f0b))))
(b 122
k0
(b 177
k0
(b 123
(b 117
(b 95
(k 0x13ea711e912ac793f4a318a9292342d4e3abbd03)
(b 175
(k 0x8bac46f0b0964991a4492a48956ed246a09e688a028b881244832ad0376a9415b061d871a4cb185a2e093539633927c912ad067fa228f)
(k 0x95bb4e1053ccc93284ab35a7e3993f0b45cff10652831a8ca7284733589ba44a754a0723)))
(b 112
(k 0xa19aca918c9f09f778d691a065588d9ad5289bb45486389a664f81dc5c6350d0b12585a7c918284064a8bbbd15445033d5138da3c85a229c90b23d4113dde9b)
(b 162
(b 110
(k 0x11910f6918c1070530876c150b8cce410f0b35818d4a6b91842cc28329501030d14db9ca1aed26e0a81)
(k 0xed50d0b4cc23d8aab0768e5065291e35a66a748c9b1e4912a412743254a126d0648885a0c9b244954f8fa5484cd2a5293f252a4eabb))
(k 0x9b3d42a5fe89a4682847c2cf53f435a0a5593e54bb636a7))))
(k 0x1bcf35bc44ed2fcbb42449ed27a945539f284a423898a5d966ef))))))))),
(b 46
(b 90
(b 111
(b 162
(b 214
(k 0x11749d291e27ca0b255754d555135143792a8593e3fa8a5b8ba0faf1414692dd36136f138c495151b0d)
(k 0x5748d42cdb133a29d6989fa7ca866da7a92a1b81086c454353a4a27afd939b63453d1a271c961769))
(b 170
(k 0x4bc8d08ab353d19a66a292aa74947f2e43c4fe68a2ea2a56989d68da4b2727a6ba1ac0aba4a99a98a4b0b)
(b 168
(k 0x444554949b3026fa664da54590d25586a21b5922e669cb692a88f1dc5118c594a946a7)
(b 184
(k 0x1652a2a886a6cdb6394e888aaa4b050a8b972ec3aaa5359b0d94871cf44ddca3c9ae859c68bc3511b4bc40facd256aa8690a89a7a5d9d6558aa334d13954538ed2ff)
(k 0x25f319a98eff41d051ca29c5654e4a9aea68b21c2e52b46330c9563a7af12dea2839fe4bd4f394e35141554e4d8f26ba16718e332cd14abc6d30d)))))
(b 131
(b 102
(k 0x1dea52a47f1ec155de8a9f21ea7c454fd6b94a4192a4db04ab08ebbcc15282aaa48128c9547867394771ad3ec3)
(k 0x215ae9ba4a6fc9d3533cef172559525dc2c7ca2233dde929868a8779b5767e956629829b))
(b 121
(k 0x7fb1d433f8f16daa42155ac33f505077d0de2899fe5f9f67ea0a398435dee5455113f4ff6b99e9b)
(b 141
(b 95
(k 0xa2c745a66a85a3b115450528aa1aa285c348ea5eb4be4206527d8df44d057f8b72e4bb5a5e3150ff5f97261a16fd)
(b 119
(k 0x60b6cab2a471a3a529de10315515fa54a22a7)
(k 0x5f8fe85a0c3f48f27d4e6da6a8ea227c837a9c8d44d0514efd3e54ad5031a2a8353946598ee454154de348da154c6a75296ecd14a7f9ca3f9be5391545c8f294e52e4dba2847a9e0aa9)))
(b 101
(k 0x1de5f9a6719065cbfca9415131022ec7330d2a0a7b4aa30f36c36e8a9ea52ff77b54414f15390a8995a081235e2a7454854145d44dfecd)
(k 0xe53fcf18a9fa77a3ad52e42165f4555acd1ca21e7f97d9a699724568a67a16a9))))))
(b 114
(b 92
(k 0x58b545726c3b5aa89a46829c66b9d660936a5039ba55e106ef2f44b58936d103fac57a4d93e47a2a43d55434ff2f4cb42cfd3d822c35253f51539874a7c632c45d0bafd26ceeb5)
(b 84
(b 101
(k 0x1ebf4ff53a1ad716a1ea1eaead2a29fe3fe3aef32cfb)
(k 0x1ca4793653821eaf4f8cc771751d77ad41fea92c51e4ac9b2d4af38dde598ba5cb44fb0ee0ef5a906a72b4544fd53aa51e5c90f12d0b474b32c536d7))
(k 0x1f2d11fc11e65198da216a926da2ef3ecb484dc3d257ea8a13413795aa8b543cc19e9962a8eb5c475a209b6f9aa9f2c4fd345ae09a27b54d12e4689aad738ceb3ed1352a045d)))
(b 122
(b 111
(b 88
(k 0x7fc554541c1a515a89ff0d252888954f62a3c4a7514af26e1a793f43851335cfd4f4cd4bcff86a2255)
(k 0x1294451526cfd1454351e269de2c8fe418879de7e9fe8f32a9c43df27eaa20f27f1a4a70b11243b78d461a246f94151341d0b3fc248f23d8d30f3acfd8aa54b3))
(k 0x35c2a4e651a1e4a9c660afc37c9b1b5ae3c98a5994aad22a8e93e0ff46906cd3549f26d4a246833b51d37c8e94a6092a56b34e517e9b0fd479c68eb0daea7))
(b 82
(b 102
(k 0x61bfcf9344a54f50d27a1aaab23c9b30dae6595efd15e1fed53acf12bd1d30cd338d4a15d51506bf2c4c36b88f2c49f2ccc338c58986a2c75a2ef)
(k 0xb387a94d738ccb055a6ca3628b4be4fd689dacf1563c92a1372537cb7235ae1246d1cd4abf))
(b 162
(b 102
(b 111
(k 0x1fe085a2bfe3a32e05054f50f4a4fd3e50d494952569ea16a2893c2e4a1e285a14951a61b6910a2892a7ea525ba8aaa91a21469254236aa318de5b9461b51)
(k 0x37ca30d47428a88e05697f99a3fc69544af879c6a5041a557e5894a4d8ed3950b4fa3a7188f61b5c23cf621b692cd3e4a8d24685920c8d25562d1))
(k 0x125436d28e9c685))
(b 170
(k 0x5aa145aa549b2345a878ad49b1b4d121a8d66a8a7d836b04c32d45528c9b28a4191e58826a3d864da141dece4da548d6ba9cc5)
(k 0x2d42d61a7c9ae5fa54ad294b31e2a88aa99479254d110a528ca4abfe2a22f752a2d13fcb37ca9cc5)))))))
(b 56
(b 82
(b 141
(k 0x52acca32e4c32ac444fd6a99ab10cf599065196e0df61afd569b1557786aa94c37e8cd30d118e89cb344e58271b0cdf7c832ac2bf38cd50bf7ea7258c7c419e266986a52de2aa7)
(k 0xd528c9729caf44ccd0bb7f90a4b99a15d5161e74bbccd6a8870949553d435aa579c67ca3a61bbcfb1157fa1a8ea729595e17e551b4ed41b354ea5072b3d36399864595e6f90a5892ec5))
(b 114
(k 0xd5087b54692bcbd77a94e52e45b94a4784dbbc592e50a4b9b65896621e6f13c34b951353ad41a5514d92e2d49b428da1cca537c1946f47906b525c4fa6d4ed7)
(b 122
(b 102
(k 0xc16690ea527c9b30c4da8a9c9860c341ce5f2272ad2c49727ca526d0f8ab5c0a5288f2851fd3e31962418d20843e69652a1a6942d151e50e13d52c55393bc5454a9cc351ab5)
(k 0x6b8f2c11a42d50a2d4f258a7cc514b2156a5b8fa34a6ca50493f84da1e58c54ef3f5ae62a8c82a722c8a526c832bc59869829e87e8b2b54285aa7c97304f28d))
(b 162
(b 102
(b 111
(k 0xb71944356e15f45439f28e8479bd1669164a3214b4a7246847adc7ca1a87234d22106f9ca7a1f3395753da5a3a8684790a6f21a8d4754a11ea8c35294455d1956e51)
(k 0x66adc0d30f3c5aa579a66190f2353921d9aa504226c8337c23506cd5f89cc74e36196ed7))
(k 0x10a21))
(k 0x36acc43c651e5133ee2a7c832c55053fd0f6ba9c35cb22d49c8ca4696d4348d4f465454f95a8dacd30cfb16a4790632a3e3591a3b916859364e54b61b5d4e55bf4c5)))))
(b 90
(b 81
(b 111
(b 179
(k 0x22cef545393c43c62a77b44e3)
(k 0x444ff435293053526a7e8ff88a363fd234bd29384eb86da428aa777a22868a3c9df3390517fa2e6f8c13f6869a832a9c95164c14d5e31514e3b5f28d9233451b7ea2751))
(b 131
(k 0x14eff3e4b3444fd3bcbb)
(b 141
(k 0x2cc3ed524daa285db5150516236d2893609ba39446566a3a2c9ca54a9c569531333c7d9273ed7ea8a1626ca95c982df)
(k 0xf17c9fed514ecd44ca90ad29c734e5136695160535474f919daa8599e3e52729d25544ef42d1d0cd5f97263c55beed))))
(b 102
(b 111
(b 70
(k 0x2a2b4c35394a4395fe6b93d44ce578c5443e4aaaaea9ca3a544a31968aef077436d29c86f8a8a38cca51ac8f19486ccc9ba2a4afd)
(b 58
(k 0x6f3fed30d4e52921a94a0a839ff154744956985a22aaaea9c9294468a8ebbc669aebeada9caea6156d4349b32e8a9292afd)
(k 0x5a5e28a9fa6b0fd8a9dd11304084266f0a3779fa66a1a379643f64a1060f8aa2265)))
(k 0x1871142cfd5453d0a94191e4da163b83fd864b3b4fd3c47735c54258348deff6190e319d622c6321c6f66a9421af1475de288d2a2a227ea2a1ae86ca4fd21d82d1))
(b 95
(b 111
(k 0x4b304f11dc630f21fa0f3284b1ac731e4a23bc731e4ba9f1f27ea162ea36729fe5b8a2c9c46dfa85d45de6f)
(k 0xff1bccd113729fe42847ae5be44cdf859fa1bd4a6785cb7c6f43d0b3c4771e277a3a7caccd6d730411ed75493e6099ed1))
(k 0x16961ab49f11c2a59e31b4463ad29c8837e8f15a5254e51d77878a730d4f43c5163796e1946b1bd3e66c54aab5))))
(b 114
(b 92
(k 0x92b50fe6b83e497395aa625929443e8e94a7a5b4eb604bd42ce914787831d556a6096f5186a2208358b4443daaa506587ae68d9d660ad62a51)
(b 84
(k 0x27daea726c06bcecb28f5490f2c4af26d4e5cb44588693bd36748f612c695847b1bcfd1951553ad41b4d23f936638420be439365110669539d2a5)
(k 0x87689370d35c9c8e502aa1e5147b5e2a459d277a527e9942a5a24d91627a652947726c875a88f26d3d0a52a93715475ae69)))
(b 122
(b 111
(k 0x3fcfd3bc7947a9cb721c27d822950d4d51d444ef3f54e7ca14304f25a5554f5294d4ef4443ba6a5bc54a27e860a9d0b26c16c836bac4d295)
(k 0x1f2c147413e9528cb15683ca7d3620c8f37ccd2c460b0c9f26d4ed7051428872bc211a4c326d4ea5))
(b 162
(b 102
(b 58
(b 111
(k 0x12551d296051146d655d5395542790a5296f0d47428c9b29445348a50a4591dccb429814a539494cb45)
(k 0x1be83106589524d96e3b986d71065798671b44a893943e4a65aaa154e3194cb214c327e8a4aa3aa5))
(k 0x4586896a5b83cf23f94a4a90a2cd44294da42868a548f2cc8528cb33928a2c9c63f9ae8e8aaa4b45545294347ece51d5a9a41e566358d21b5456896e11eb71656a20c851b54a21))
(k 0x9b2d4f2212c4d12947f))
(k 0x42ad51b2ccb72a27487fd1cd70f1879fea53462a59a9c2156a56936528879dac146cc311e4392a3ba36b53446096a9e93651d0b3fd1b4ee2a35567344c326c2d4c16aa14ffa2b5d4e10956fd)))))))⟩⟩,
⟨⟨(b 164
(b 102
(b 190
(k 0x82b6a4f2f4341b55271a4e40d344ae4e6390e879c618ee343e73652cb150d587a027d9962250f2a51542cfb5f81c6cb8f52d1549dc725)
(b 202
(b 169
(k 0x65a4cc3364c12c50b2bc1c59a968c249aae489021c5828f17e58982c70bf2dcc24398333)
(k 0x216e352cb143d1149ccb45ced093905178782fe76a7c3ddacd0bf71871d5e0291a3e8b9069399a888809b29320c5fb1b0b0876cb261ed7))
(b 184
(k 0x32e4b1312743d7e7190f6598658cbc5198e929866f996fb15532dbe0f220ade4a5898ed710f7d9da5fa1aaa90f35d6a234e917f2744d96cd)
(b 214
(k 0xf2e349ca14044bd4387a2e93c4c858408dab731e1e6fb5c658ed2dc51575272fe1e60a1acd)
(b 196
(k 0x71cbc92bed1106330a4a489255b9523943c3ed0f97a266b9be8da225121e21e93e156565922718b2e6e4a52caf07d9064ebf2c4b3aaa044bc253c87aaca4ac1)
(k 0x1c693cbc4bcc2fb08d904cd35f02898979ad957d8e50f035cccb143e5e0deff20d0f669be889440a3557fa1ec1))))))
(b 122
(b 90
(b 202
(k 0x16a50cbc2e4b585a1ed74949b9be59a4afb)
(k 0x15514bb29ae97cb4a92d5134c56d5655d0df2851e85ab21da85afcc3315f6a5a36182a52dcb307db064e4398a5ba84528f25c98a43a1eb597da4454b543e5e898bf35e1751))
(b 96
(k 0x3ed7f0f314b90a15f8811e55e898815c90ee31399799a18ca921d72628711e642b5)
(k 0x57c3c549c651982bf2cc44a5611a611e4811b525719551e4b328c8160a841ae7543d665b89393652952554552146a4ab5)))
(b 112
(b 90
(b 202
(k 0x14461224811b4172136fa82448fb0f565b6a5a5aa1a5d)
(k 0x999b6ba28a2a92e54c2a2a8146d0f1254050289a1a1050d9985acbd1b87d45111474050b445ae71a1eaca3616a391be40a1e5a9263d95930aac185471c90286a865f69))
(k 0x144792ad39234972d2248c22e99a1287243ca212f5597e5299a5a986723ca2443c3d17449494969e4614b9562922e9b4b106186aac9b5f9154ad2d20d7151c6d24ae34e54281))
(b 127
(k 0x2c4294ea41927294bd2c59651a2a812d45094a769625c9ea3c9a64456a51acc102792354251a4ac1)
(b 117
(b 90
(k 0x7240c9cc550f0e8d953695452d4544b64e0a364beca11e559b4982a8a17252e2ae896d1d0f3eca3a1e65c9ed311202878ba4390f4446d6b8a54cdf739)
(k 0x4508439a6a2a88aac3ecc23693b39144294ea14290a75c6659726b8456ee792e5393ec92c845d55a04156723ca4ac1))
(b 147
(b 90
(k 0x8150b16d2a89969caac1b592b307ac46d292ad4c1127496d28aaa210f3324e72549460c5a3da5154e50121ca340982b9)
(k 0x4e4ed1695585ab5cb99cacd2128c51b049d32c296ab3b4c5508a5ae4a144d214e94681))
(k 0x1e5253ecb33fd1114497324b5)))))))
(b 165
(b 118
k0
(b 182
(b 226
(k 0xd916675a5e4a9120a32da3ad51f3ec5b8514b54d4954e12da3a9c952bd02cb0b987a4a7d9594bceb1ad35494fb968b749d4b3acfb47d630b76b97e6697218cb765d1e8a91)
(b 208
(b 82
(k 0x6cafcb72e45b48faa87d9e54757aac7d9ae6fc3c2de7a4e8bbcf491bed7e64b7460555a3a3f1d096a9cb9a598a5b9aecb)
(b 58
(k 0x17edd475552ccaf15565a9d1f16a5b87d474d932d7e0fb61afcb7ca94e17f3d3ec0fab95f997472df0291)
(k 0xa3225ba2d51d32d4e59e043ed7e5396e1f610afca73343ed7e519165382ac9d9b472df0291)))
(b 196
(k 0x122dd05ca4479108c729d62091aabaccb4f59a7de050f09d3757e32d9543d4e59897d5c8f43ccb47522510a3e745fa976d4ea4a7daf29e8bcceceb475812966ca3a474cbc0d1c246e33d3eeaa81)
(k 0x13d3ed4728c55b2a8e892bed0f475229a8e42752543d125193d28d1d172cac3d2243d1d5395e51))))
(k 0x1f725226a6a7a6397e9abb4df46c28d453364a8dc8ca3a2653844cf6366594b8393d6f98e24ab7102df31daf0105fa8cb535e02122bf37c812dcc73eed29999b2f)))
(b 169
(b 102
(b 125
(k 0x4cc499d24d90e37a8a80a4e54afcaf07fa9493355d2cd101cdc942bd0e5896e1c9524889996e3ca72eb2892625ab730caf18d275a53944d0311)
(b 143
k0
(b 161
(k 0x64962cd37caf3542062a87a569c90e9689ea252d4e50d48982bf)
(k 0x735fc2c9b354cd324d7294589014bc92a5a52b8d7e639be6b99a609ac83055cbd7e61861ba4d5325c6489ae8ba3c2fd0f7494a4bd82a3885afcd53254748dc6af))))
(b 117
(b 90
(k 0x1025b8e696cbd5750d370ed559365494685b7c859db3931ca3a462d32f5960253d6985a5266c944e602929014bd2d6f99711)
(b 118
(k 0x295050294ab9eba4c238ce4511d4a928cc737d25)
(b 82
(b 104
(k 0x1e5250a38aa72b48dadf13d4e54d4d525b4a8a27a792f48f28e2a61)
(k 0xe928cb71d411ebd8a92e6f8af25d214e9369b81db3d36cc315275463989ca8ae94546137d6edd0e95295ecb1439b94212f74a16b728caf4b96b48d0b9293ae3))
(k 0x24f111b428c518aa42954d429aab369be0a176b7467184ab4a8ea658dd144615b945146220614aa225192847aac8d24c9b2a49d284954ce72890dd9ea22c7))))
(b 147
(k 0x2dcc9629265197a4393a6695257bb4102c9559016e98e1032f3253f28c9d21d4f48ae4d5304d7)
(b 122
(k 0x1baed8a906609c6a135cd5)
(b 127
(k 0x197110835294648b24c12dc106eb9c82bcc1b7c4c854ad4a92922a13544e96e589465c8f24492260a5cd7)
(k 0xc14b9aec312e429464a9aa4ea4a1ab11089b149783a4a529b2a112f71a72c940abc91089649ba308f232c2ae5e419c6c941cd71454bcaa30a262ca414a64a88a850228825ec93cc551141d22b7))))))
(b 161
(b 177
(b 127
(k 0x2055d6052d48410ad350a1a8f922236eb56d4b390dd5094a879aa14e52ddc894d4b75a88da947f21c8f2dcb92fd2315)
(b 190
(k 0x16b151b57f20d2a892bcdf30417abf2bd2e6a842ce505455428105fc5487bb94a8fa9cc7)
(k 0x304455425aab2b921c54cb14750f4ce729695b202a7a72b1a1e5cd4e2b2f09c8aea18a862a84a7418da6a98313)))
(b 127
k0
(b 175
(b 117
(k 0x1152e4c7244415646d49c2264a9c98e538a72dd6a8e93918439a7292a05560c3a5546a2a731543d4355d233d)
(k 0x9ea84e3324d944cd12425996a38cb5538f21c73d92982af2828d850b24d3354a79eab2b70b550b1cb9))
(b 147
(k 0x2725aa1f3d44d1548429e7acb21e8a9462d2792a4a128e7aa29824553517642bf25ea1a7e90a2ab9)
(b 117
(k 0x139050a2672aea369385ea562aa8a872f04992a50a9b15071a8e2b1b51512a1aaea88508ba58d62abaa687a25439ccf49ea1a8aa6a9b953928bb21)
(k 0x2c5931502d636a6a733d2e62a0938aa1e58b24d529c22b0d448f250ad65eb712f50b1d21))))))
(b 141
k0
(b 159
(b 173
(b 113
(k 0x609034b244102a1a59829e9933945495045546672ad022734b608df44456cc26fce52548996bf09ca850f408f20d679489ba65adc4768a8aa16c7)
(b 197
(k 0x32d6905bad61a8898e8e9832741ce32c45385ac34a15b8abc34d3524a71acc341d7e8e9be63ce55110f38cc35fa0e6596315)
(k 0x58a9c20ed385a548737c4764e5150b1ad1d9ca86bf32c256729298e6f865ce4e34546b2868ec9d7f3d10b889c713)))
(k 0x24e83b4c25f2d6199a4dafcaf45c879c68b92acb454444a21032f1856e659528aae44451d2be0e9da1610761ba4a571a1e8b89cc44d305aafe2274c1d3738d3b42d1737d7305))
(b 173
(b 102
(k 0x619570b43cc138c4e50f38cc15f9ac8a91290986154ab3067a89a3c24cc33c84f57f3937d0e5bb2d17)
(b 117
(k 0x12106fc5686a299690986030da5beab38ccb4e67a812d408e612ad425193d4aa9a90b0451e6a6e996aea8a29a954e64228cab445391b67a89)
(k 0x5092eb7485112d4c14f45a840b04c94549d2d50b32d72df)))
(b 171
(b 125
(k 0x25b2f4ea4281304cd2dc16f2d44cf29091711b5292e5bc9d9aa7)
(k 0x284e340b150f25c2be0e85a7a8d8a50e396abcc54846b97b4c4860e5b9c696a1eb914766a165ca429e871cf414f2971a1ea398b2d4865ebf))
(k 0x9cc5c8f95e5ab4d0f10b4f4a12d55ee32e423e3e2bd0b48485a7b392e5c687afc182af5654286a2a28f1529d1790a2707))))))))),
(b 162
(b 141
(b 202
(b 102
(b 192
(k 0x2fc8f2d47726ccd042b308141a3666a4e9d284be91e94a6e8f9c68ba4e1068138d0f23e1661)
(k 0x4a64e76d1565555235451f42d4d2468fa1610bae994e5938d342d659b927a9840db46152d6594be517))
(b 90
(k 0x24e91a3ea2a1a9b11f7ca8a869da8bb2449eda4dd3349df2669470b)
(k 0x4eac5271a4553249b2cc6128c8d1565d90d6490a4683e5564b94a4a96ec91c655a2e2a942b128c8d3086194a66a4eb126d3a81)))
(b 214
(b 90
(k 0xe343cb50952945d655754d554f3514316463b5236493a2673d8599b0d)
(b 102
(k 0x47d2b49d174a5553cd4538cb2a7a7ca2e22f3daa9c72129eb28b569a968ba1e1070b30dc725)
(k 0x9f2dc8d2742751a4da4eb513a172a32553e0c95fa8e1e5b9c6324c5234b155a042053e3ea162d49f4d9c64ea4e20c92a54e32847d27562bb)))
(b 190
(b 102
(k 0xa7bcd3d49d172167c8ca4f64eb29a668a8b5510b9ea9ea2a472b08f798ee72a4e97a4624e8d85c3c46e168ba5276a46e3)
(k 0x5ac2c6928cb105cc2d3a8794a4d9925ba040f69d8587d589924ad0f324e340aecab))
(k 0x24e9129d3d4a4f904dbf67a79c3ce3065e772947d1b9ea2295a04494b34acbb7985b5272765286a22912c4aaa56879c6919daa734838ebf294351124a94c9d0345))))
(b 161
(b 190
(k 0x42cb10e385ad43a59e52962428b13a5424b885b553a33c7564a044f4cf749254f5622d4251d592bb27aa39567199e879a227ad333d0f51ce3a194d4f62e294cd3fd1b1dca9324e5284e33453ea7)
(b 192
(b 214
(k 0x18eb12747918c9149ccd0755d956518d23c8b92fcc5294cd2d4c3c3c9748b24509aa679a24e8778781cad50f6692ea7)
(k 0x539e7812050f27c40893e0d93594bb2059213f45041e04c2eb49c975391749d4f85ce53d))
(k 0x4884a2a93a9990a40d1565574bb03551a62d461f3d0c991a564dd55514a29c6a798b2343d131029ea1ea1caea2978b146c8143d134bcc915d53336730d)))
(b 153
(k 0x10b69abc4f62e45d9275a94b92f430e4e9f894b24e949d33091a8cf44867b0b87ad43257231dca4e9860af4ea84e574966c5)
(b 147
(k 0x3953e29e2e64c3c126af2ce1e3a93e55b3cb91564ea1e8682be1e8108f87a451748592c5)
(b 155
(k 0x9f53a0e2e49f6793a5db44930bf4d9929c93a4e4bf3252258b1416253b4d3a5c99219291184ff2149d62c3c2c4d14860e5f83ba469ecbd3f6799a564b927cb1485172fe1eb5)
(k 0x20f0d44451622cf495173fc4468a9c8f342d115ca2f0f))))))
(b 122
(b 161
(b 102
(k 0x133266a1a9a8e8a7cf4cd5364a33673036054548442e9a9c96266982c5a8a24d4d3844d14acd25ea30d24aa9a26698ae2d50334cd746c9f9e832a7cb121ca50c291669ff15)
(b 109
(k 0xa112a8ea4a9c9c693c0c97575454845a97e50a4a8990b15049d459e4a9ae4f84e4b30327cc14f542669510d746b8495226cd3ad6b0d)
(k 0x48bf449a728799a5a8b5909830d605655d55d51515127454c69ca42127513358b53d1525c25f0e67c861b0b)))
(b 159
(k 0xd30b5709ca5fa2e8589567850e22cf434b15cc3ce3)
(k 0x1256bac48d1474868681a4ee50b5245ae081a72a17296ad7589fe365230c39ca867f85aa1c9f34c44906938d6b133dca6fb5ccd43d4e2ea29ee34dd1f9c99ad743e16f9)))
(b 170
(b 102
(b 141
(k 0x3364b154f5515151b11587a5681841ac5274446504999506888da93afc59d3e20e0ea1a3e93b3672f3127516728a92945545929fee3)
(k 0x41c20e92b45a65f99eeb09cc8d6ae30839e6a1456720c28992a40ce51592850add259e8a8a873d5152516792a6e8990248a2aa1ce59aed))
(b 82
(k 0xc9929fee334cd53650f34450e72284bf3367a83827dc6c950d2792bb4365e6115496729eb8cf35f99ad7)
(k 0x12ab535c210bf769c64f9ae0b176ce4c19296e0733d4e5254aaed1124e88892b25754bd3d444146c94446d9cb5c955f862ce56e0615291aed41d0f364d335d9a91)))
(b 114
(b 161
(b 102
(k 0x12650bcd514f49521d4d46cc14742c6724aaae87a5e60c34813a495a6e89a8620d253861a7fa0e8e9d29ec848397e6b868c1cbf1074957ed744d060c95be551b9e9ff15)
(b 109
(k 0x2730d40c9f09586a2a818a89b4c94f64aaf095418da90a3a70a7a40881b650d3acf6106891f48f24c9764afc4e64a8181cdca41afe2a144971b444a0ce14f61ab7)
(k 0x21cb727c107072062a2aa86c1e42e949c43c12a9f9ca4c4f92f215b94a4084acdc93184971270347444a1e5292630c957ec9)))
(b 158
(k 0x39420672a55a29094a7fc1cb73551b0b791b8c8197edf)
(b 164
(b 141
(k 0x894ad0f275032440da9b49a4240b7d0707b4d96240adc12739488b2125baa43954443659285ce51249cb140a7c20e0e67a063296a21e4b40cb5478228da8924265164512043b94242d276c9ed3ea7)
(k 0x72b44bf2c4b934c3956210ee153a16649730f))
(k 0x2fcdf7f96293b955142cc94444e6228ea167f9ca08aa551d58c1d2745c9737c49562b934da2eb))))
(b 90
(b 202
(b 161
(b 102
(k 0x2ce79c94324a33044b1560545535334746989660c3486b02b3a8aa682502544d3c8544c678aa668eb3481)
(k 0xa13357f0d455252552724a142935fa1e4a91e5a9460958aafcb92d51314a5ac359a40a3ac9))
(b 164
(k 0xdf21cc5284d104dadd8a6f93a6894ee503653e9b128c24685d194552d48d12c469857e519022665d10b49c4a9327461204a36fa0e2db4b08397f5512995653e54ed7)
(k 0x3141535728c8172a0e2fd4e60b5d0f334335c25c9366f9ca8599249ccf2e5a2eb)))
(b 194
(k 0x55d15205aedf41df25ba4a81a8ae50d76f93a6898a9296a2ead76491a43cff49c36a4ed75b8e510725b5d4ef3)
(k 0x43d0d3b449527ca92553982f340cf90b740ca776a3a6f91b435e614edf7c862bcce30b3c0d4e8e96e7998a93bb64b51)))
(b 82
(b 202
(b 161
(k 0x27412ea71d50bba93b253a403d64afc979b90a192a798485354e3089baa9d4592a27154741857e8593e4b9ae5b850a24d71cc8525ccf17e9d5885fd2ca534caf53866a9ca535d930d)
(b 158
(k 0x64b14cf1f2484f91b58adf0f94eb8cd5334eb)
(k 0x10f4449d29cbf4950d0a7688df38cc908fc1dca32992a76b94a5799af9067b94d32e5a25f85fb958a7089f184b70f437d7e9d08f49d06558a5dd47b4fa9daef3)))
(k 0x1150c583860b7d07485ae6899af90a55393a919a2629be156bf2c4b710725a4ea76bbcc87847d56c52fd0f33cd1254a76f99a60962529a614a62b0d1b719aae9))
(b 66
(b 202
(b 102
(b 161
(k 0x50c67083b38ced725c0cf535f64a93b0b034cd4d3a459ca78cebf44e4a6a9c613741a06cdaac551d0b1509ca4a9262cf4b6694b0d)
(k 0xe303860ecd799ca8a9c62ab15749f30f06d33483254d38399e6fb4449dca17e6533cb6ac61635f4192e6cc1d3712727799a68ba3ad7))
(k 0x10b17a64bb51d49cb70da5bbccf912a255153256d769554550d495e68e9f2b107695ea12dd626f82864aed394e337cf964acc0a176b351a58876a357e6f9f2c11552fe2a5298a719f26f93ae9))
(k 0x3cc1ae938e5e67c86fba4f304b79b5ccd34a9c1c2f338cd753a4ac1))
(k 0x9574ad4c535c793fc9d05fc3de61ca66ba56a19ee568836ce4ff1064f9625fa4ef3255aea7))))))))⟩,
⟨(b 186
(b 184
(k 0x11350d6730d4b3ecd74f42558d5072e0915a90b9738ea2246ba868bf32d6f58c3d2ad4335d0f9ecbc35c721e99a6595648a8a3b4fb32c5f92a28b8d3d35ed23ec912fcd738d0325)
(b 208
(b 118
(k 0x2fd27144a944c2353d2151b3ec6254834ed239194a323485488f740a84122fb7b98e8d902d708d1c64ecd)
(b 90
(k 0x4999a5b9543190a35c18df68d96f695f5052a8e471194196d75a91e549f65b85521cd7234655f94406393a0ac32a91a5593d5b8ca81)
(k 0x14769041d2df6513341ee87654a219ac397ebc9042144dc3cf56540ab2a8c74b702849afb21c9d1844544d022a8e2a89aeab)))
(b 220
(b 204
(k 0x7ac9cfb0a2cb35d0f0bf9b828afcd77d996f721e196cd50cf7939aec1)
(k 0x65c6ca88a248cbcd7444c1266ac8828990e6bc7495028cc661104cd244b72146d2c45ab5c720bf7dbdcd70af2fc725890ee3474a20cb59093b8cf532c72951c58325))
(b 214
(k 0xbf594cb0ed8dc34f538cd73dc49f3a6baae7bc743d54393a3a659ae1b250bb5272cef535def3d)
(b 204
(k 0xb71ea0ee48dc56351cc99799617eed3068687c9ca952c43d6e8ba9617f4b7d864b12bf32cb53fe4ef7)
(k 0x3dd650e3a5a3643a7e1ef593ad4b32d5b50cc393a2e6b84ad7e60ab7274fc38cc6549624399640d2df725))))))
(b 96
(b 202
(b 141
(k 0x9306f38df2858f6a39e6b5204a9334838fe1034541dc6369e6c30c3719b2558737ba16b10a2c6cb1299e6719522d4c61c6c3404cb3dd26bf)
(b 127
(k 0x39cc32d407f8ba955e2791e459864bb2c7b94a0fe712bd966c92e47986b11276194abf)
(k 0x4dcd55a9cc659f25f98692871b0d174352f58a1e95073659c657a2f130a95f9626a9066c85fa04b121a99a8a49b8d86fb)))
(b 208
(k 0x899a26a902872bcc32fc15f69659b22bcc35f9066abec162418e96a2c80deb51fcc3a5b2ce72fca2cd1562c85594a4134a3aa884196529288c35d502d7)
(b 214
(k 0x1133cd2b2ad0f39c1659a73c34e310e0e795d5d0f3c5ae7b87aabcb139d2743461afd9b1d)
(b 226
(k 0x12949d4b1cf0d3ed595742d5ce24ecd45d96808bf6b899c2dc614b71956c3334d532df725)
(k 0xc335d63348a2b899a4193249c993ed9615934afdee082691b48349c87265c7253cc6b87397ecd0f1a398658b5ca21627346cd13c4ff2bcc3349331d)))))
(b 206
(b 66
(b 202
(b 127
(k 0x2460e9baea89ab3455955d50c6d36d150d789869b0cb1839ce76a2af911e4183dad4ca0d36719c914a8da5bc942c506619225a97e52845d06eb3eeb232ca519c914a96f0d)
(b 141
(k 0x20f75b69b7450e7bd902b49272521e58986f9)
(b 92
(k 0x869868a9f2879bc2fdc643a4c39df33330a7cada128da38cc319e4ab1)
(k 0x1270734689e455254346b61bec2545c3b95ea1925435072f699963133992f455258ba1c76883a44815fa2e5a90658876a448349c82c5da6083a4b7540b0c6f2c51744dc6a1))))
(b 226
(k 0x3fdcf1545d4b3ed2f066b9ce348861b9d6152d2b0d5644898e16b1543d27979ae2ad0b4352b16b1722e6bc3dcf3d117959da7d9ae85a361f6e749d1b658fb59cd7284670674ac54812ddc725)
(k 0xe7879967d9e33d515250d3789868b8d25fa862fce735d5622686cbe1e4bd255857571c5417e91114cb92a1a2ace720c2ae4ab0b8d0f8ab1681)))
(b 56
(b 82
(k 0x45e8a86ce55138c89a1a669f3151155b4833e67241d453cd8255dd43ecab97aeaa89ae3346b544d773a233d)
(b 58
(k 0x11a5fbece31ce698ce3697e528aecf50d1b4c29f2baadb394551e2953d2fcdb46b348516a16acb52a7a5f9928705fbe56a95996ba88f609c62fcb13cc8d30cc145672d7)
(k 0x479ac7f22c832141cf39a2a2a9eb5ca1034ad473b04879eaea9ca8ac7)))
(b 46
(b 141
(k 0x15d12f879e288cf52545cfb41d1b38cf322688a0e182512064a619ff451274d956529867d861be5430817ccbd1b4968e8b8f9495961fe41b9dc715)
(b 92
(k 0x97cf43652792a1e88a360ef3351d1b73da421ebf4467a8399671d7411b78b4cbf5a986588b8e5cbb2459655839afdc715)
(b 99
(k 0x2c4ed3050725660a0ebf091b4982a8a0a8a96ad310d8a91592a0aac98ee3)
(k 0x64bb4d538c4795e6199624abf44d074acc95290611ec929423daacb24a46a2aaeafcd6fb10649c6d164b7454cb479260b33d31d1a21acb62d02294cb2d48d0f90d8e64da2a61afd22cd))))
(b 58
(b 202
(k 0x434fb305132c46b11b8b94a6c9925fa54123478b8e64d8da4a9438d9b2cd1255a91e4d962d7)
(k 0xe713373a4e6ca36889c63c4fb46ce392da4f30833064a10e593050a5b8cb30cd728c35caabf4ccb748d142fe8e3ba366b88da543d5c44db5ced5a892a54857185f98652d1c7746c9b2dd2315))
(b 70
(k 0x60a72879c7690d75ac540d50e35893294f34f49b6baec39d2521d2743d1146cb7b48b54349b4ccd79c9e635c4790e52a664d90ab528cc91aebf1aec32de8a11b438eeb5294b71866bafe2a91)
(k 0x10a36ce42149531c2d9c9465b96465d3d2aa1a1e8ca106551b4659c8de0cb4a493079947b1546f6094691))))))
(b 226
(b 66
(b 204
(b 185
(k 0x2550d2d47f2444dceb659a258992873fc515ee588fe7fb5c2d4f53f92e649ee24eb5868f77f8a523cb748b344ad22589565a858b24d335e72a1)
(b 181
(k 0x11f435ab34d9344d31ac97324fb21c1cf434a90ebf16a7b97ed7)
(b 184
(k 0x186b1cbcab39d4325e5f9fe64d1c7aa86939ae2d5ce76cac4adda2fcc37da0339)
(k 0x5fbecb52c42fd9a73a8e9b9f658b0cf11ce5a9625fb5c2d4bf30e4e16b273eccb97a6e4acfb7b823d7e5796acb4e4ab3dc11f5966cadcf0d))))
(b 192
(b 169
(k 0x2771532d172acf71ce65a1a146334cc8171a02c3115489ee216732168f29477405c640afc42cf745e722c99655946b1)
(b 141
(k 0x2031b0e39ca4e419965ac2c2556a9ba2e21d3b48ce745dc715)
(b 127
(k 0x85a0ca52fc8f3d4759eacb3dc45666ed196b39ee9c90317)
(k 0x2053339b8d0b3dc132af4cdc695996739ee22f2942d330c3b3932518b19990ee33b696aca547aa2e4cd1576a0225e7342d0145cf1565c6a1))))
(b 184
(k 0xf50d795a92bac6cfb2ad0f38c3e72ebaa8a869f6e701862548bd72e38c254a54386a6eaecbc35ce3cba6e6d841284953ee1b39)
(b 180
(k 0xfb4bce352cb72664ccab979ee73897a35717dd144ac95aca2e3ac8742c6b30d332565e948eb39ced66838deec325e99afdf739)
(k 0x196d742c2556a5088dc050f6b9c73912bb6a861d687b34db11ba3b5ca19cd14fb)))))
(b 204
(b 127
(k 0x127469ee97c34186e7409324196aa18b3153044690227693a94c9a190e4185f1fc8f2c5e30f1471ea1e7b83f942a5608295aa8d284c93667317)
(k 0x61bacaf324d506b8a9923992685afc7ba865f865c9cf71cf0b3d4e62d4f78ba1c4557e859828b8b12fdeea1))
(b 180
(k 0x19a590c45159aa59f618943394a4284ae9487a20ca13b4b538cb68f72d5432f28a5897e718ee6c986fb9caa241097bae720bf46933397daa359)
(k 0x12942ce35250f5648d865bad0f3ec162a1759f7179c88bbac4e6da7ab347aa6efb88d1455a7250ca165cdb9789ce5df6106412648d1659b15))))
k0)))),
(b 178
(b 192
(b 90
(k 0x50b7ce5254cd0632a59a8398a6fad464a0a54a0e7a8f532533315072d5beb91a626cb52866a0aad38599612ab52e4154dfb4a85ea12f47942c537d1f2b4cd26a12f47b94cdb3a3e4ab8592b7)
(b 99
(k 0x32d5d414a91d435cd324962950ed4a97a892acc52dc2c52a255726f84ab4cd73a9073b4b982956628a695535184d75ba043b4d76499a25f35699be658319bf4b314d72dce57aa0e0f542abdb699)
(b 144
(k 0xb9314d74c8e2ad324812246b95a7a972838c23890295)
(b 189
(k 0x26d5e8599a4ea64d711e4a9625293e448ab2dc851ca229565b9b532c9)
(b 207
(k 0xb166982809ea6f93e38ad4993148b0997691e669124a94a58a1ec919a12a5bb4cd12e4c932c2e592df1da85996cd4cab43b5625c9825495a4c98a11e6d22c611fcb52056ed7)
(k 0x42c04db166ab7448b723ccd47533404f535d32c934c9d0892d56e5692a4e8e537d51384d73d50b275327f))))))
(b 112
(b 204
(b 90
(k 0x2ad6b3535c4dd5a50a270b031ad4c3979a6f50c393f2f72889cbdc28d92f42cb526ced6b972c9)
(k 0xeecd37c613d435e160d6df7aa841fdda6b93e6291e3eb241acfe0ab709fc6f3145498a6d27d9230a245507a368aa6b9621a67f2be6ba36f53dc7ab7d4281))
(b 200
(b 72
(k 0x12f56d034dcf541c39481899ae7a84de5d12c91a635902649bea125e6f99a11ee1394f5648a1324a926dae91)
(k 0x65c18542993fcdf22cd72ac75234b50df56936859423853735cff50d03648df65cb5334aa7aa4489))
(k 0xa19d36103d49950ba4da11b1340d3741d2385236749223d4df35c7a9be5a93666a44ab4557489)))
(b 147
(b 212
(k 0x173352aca3254893d4c53249d0c92846495a74a14bd28cab9e82e5ea57cf49b2acbd35c1ea8fae4d79eb24da3d53a990da3a9462e87a4e9362a956156c9274555c92a91)
(b 92
(k 0x910ed7496a6b876a65933d)
(k 0xaca84b95942e52335484314ad43cfb3b4d74ccf4a29eaa8a42ae88a12f7aa86a5a149d8e885284899ed8423e9f5c9ae31ab0a26b92f4cb4e885515350cb26cf54c9573d4b54281)))
(b 127
(b 94
(k 0x5841b54ac944c40d135797aa135c6dace9e89a4288a25f3513d69d850f35d9741cda89889a06429b73d4a82ccd4951851347c9d3269aad)
(k 0x1435b3fc83ad4ad2445354640923371b65696a2b4895349d058c1d4281244c74b14d4e9824a9230514d3050a6d93a36870ad522a9))
(k 0x1ea9944da6659daa12d4c915eb09726196a15a6d968a1394d135cb59a92a4d4e52b4ab244b5254d11625a92ad7a6c1c44cc92d4d16292a18b1370840a848b274912a4c909542d229a9426dad5aef7)))))
(b 174
(b 196
(b 112
(b 90
(k 0x9f19a46a6a85ab4c5264a1097ae47d23d425a9fa8599654bd40ff0b699726296a619be0cd967ea6c47e4a8787723cb9395c643daec9)
(b 114
(k 0x4bcb524c25e9950b4c9b2f4c937c0e52a4d9323fa4a3a8dad7)
(k 0x5a8fa39234588c2893246901d3fa7a58571314d737d792487acf4e9234da71838cc2ad094d7648f50c99ea866142d35164e92344f5ea1ae6a18a6b7491a6d50a643d)))
(b 122
(k 0x14266a164d9ea6fa544d8fa6f9a6bb31435d36153557aa4a314b52a50ba8a441ae91aa9c66f8a8b14a9244da8d0c50e52266912db)
(b 92
(b 114
(k 0x6ba6592f71271c9330704cb2dea4d9d2df)
(k 0x162c92847a8e34156a6597a1fd0b3d4e923475569e4a917212f3d572df50952529166b8aa924a13d51f38cf741c92aaa65a0e610df5c9ea7ba0e6d56a6435d3e5c9367a95291))
(b 192
(k 0xc57b99a27d725d952912bc64897ae4a16f8b9669b65790b3f41e5eb7135cbb5854d5f457b6cda99)
(k 0x46b35225d95e6d89fa69be4c849eaa9e9b6b4a45212da9a99211b1d096aa2bdb69ea66c2590f55cac2839ee6694a5497a3a4db41d613dd3d568f52a483a5e7b99a6dab4a548857a64df5d9126d)))))
(b 190
(b 192
(k 0x589966b8b1509be6299289069d2e1615a7f9398a1569f2e4c5649e4344a158850b1dae659bebb36c202a1a3ead2ed3619ab937cb72ecfe71833572ad6d8e535cdb38c5695e5c9e59299)
(b 200
(k 0x29a9d06d66a0e6fa247b9bebb3142b4da64a9a05f36ab4db1e4453259a5da642859a979564f46d448ea468aab70e30b698aa8ac255214b2a1468895d9b65686bcbcdf2e4a934d3ac7)
(b 204
(k 0x30e992851b2ec6b9c6939daf73144053664b7c50d5a4587f44962718d2324df5d8aab7)
(k 0x2bd32d341cc73b4c50998384cbb53749ccb41cd766976161aac9cc96f869a34d726ca937cc513adb63c74b7))))
(b 214
(b 122
(k 0x48c10ac52c85ccbccd4e8cd2d4c52e4a948cd4315420914694642892b93b5be2459a1b4b53349f294ad28cbb26cb16bc746b87aae4a14e82493acd2d4a137d2a7198a1c6c307d50b14753352325)
(b 90
(k 0xd722c6d30c951235c96a1eb55062bd572619b63aa092adf1b65aa4e65a7a369365292a54986cd1ea4a822dea80a5f1d41572769ee719a634cc32d59b25)
(b 114
(k 0x50a65352544757536850c8d2a8fb7c1b5ea6b93a35ccb1b52a2546d1d47d508ff25)
(b 192
(k 0xfe64ae4cd0da4a9b6698699fd9a7299271ab4c525e7b99a1ea491045938c9d1f49557a84d7)
(k 0xb0cbcc922c451be142494ab0e8d9c638cad37cd736cf45087aa84cd46d613690a6d9931d0fe64a3e1eadf3b51f275426d9af4d)))))
(b 192
(b 94
(k 0x56c9cd7284e3314509be5c8f25d8369e4bb246a12755ef5072aee3e3f98a7194266871abc95284ab2e4f2c903d696ad3155edb)
(k 0x9f1b469274f536c15aafa596a50a5435d52939ea62a24b707f2556ea5a86938da16ed750972bb0b9a596a3a8b9629521caf542cb9335274bce332c5697227ca1314cd2e47234b256e91))
(b 204
(b 112
(k 0x4bd0b26c8b2242c4f76b97a699966faec3d15438e4624e773d4c324cc52865e284b52552738c7f2a4c33349b32e3691)
(k 0xb5489766f96442cf737cf535d32449225d9b438dee87a864d9d2589ea858e32a5272c63695))
(k 0x11b))))))
(b 122
k0
(b 170
(b 192
(k 0x19257ae4d32165799616b0b69a367ba5420ac93d4b132cc5305c62656913d42ed2b74b5a6a110b5896ad723e5090b325326096a6d8d32e4cb47d22cd)
(b 204
(k 0x85b0cb521e4aa16c92c415aed4c96e509a6589ae459466096a2dcb55754326c8148b346499a589a243d136b98af7)
(k 0x44c1b532489b65ab3450d1b5b9ee7a902ba85ba931f0b78dbd4d74dcf736adb2d)))
(k 0x16a50aed1b97b4cc934468bdccb28664a2645d135085ba256acd0af698b728485274d19a9770723e29a8fae6027ba2662a1e20e56d34b72d49d65a0adf)))))⟩⟩⟩,
⟨⟨⟨(b 127
(b 90
(b 117
(b 202
(k 0x504528d224224aa4188236a9c4f946539c484942b6850cf64e1f4291041f2856d9d9b26314e3091e528ea20a3ac9)
(k 0x2a48165c21303204c6388ab4d28cb50b53e91e44adc1393a4f94214a833249f1cc41a86461fa7d20c891c5532511e528da548e20826d155152247141a9c286129da161454e28c8f6490695))
(b 111
(b 101
(k 0x1d48d1ac8329c5bcff3a90664875508835ad3b41c93a7689ce5d663)
(k 0xa917c8f35ca124c6312a3196e469267701d519420838a9c4731ad4e424d734ca131a1c86a4a28f15a2842e4b15475455369e0ba2ace4510e41c64a2ac267a1eac92345531ca71aeb29f))
(b 113
(k 0x206a5)
(b 112
(k 0xd723cc91dc93)
(k 0x6b9428f27c930679d9fe0b73b384ff6ba4a8d9ea12a752048f1dc8350a945388711e3b94ed7509267090b354ff284454aaa74953e14eff20ca1102c9276899d6a19391b5927f9ea928335098d4ab3)))))
(b 102
(b 101
(b 82
(k 0xff3dce90f5391fe9f43d150616a97e508ce1ea0c28ae92a8dac1)
(k 0x16c2085ab1c5135942224ce8d041a3a1495047afc894690e13974a34b718c934198414287608ce41892c0e428793e8e8a21828720d7da88eb5f53d27ae9596726d))
(b 167
(k 0xa793e87434671922d854a248350ac4d5384508e64a90e548d649885c5c4b41afcaf)
(b 123
(k 0x16251ce4d74750f2d42f9069f2a493067a1a1e5aa3caf)
(k 0x22a2791a608b52850e388ae40b4c25606448d68eac49306b5a9ae7f8ce29892a25429f0e68191e3394249850b4c20912409154e4c2bf23d06b7))))
(b 111
(b 122
(k 0x89508b6b12e493274448f238a7c8f07f9acc2249122f877224c6a5)
(k 0x51c24711e48d294454e2528f2950631d542518e24f8f246acc9d2dc8aaaa598aa062a1967095549f294d52fe4a868eb2a4311e56e4e84552590904aa9446129b090872c4a522a74afd6530ce52a89))
(b 99
(b 118
(k 0xa50f55990a8110a3698ea6a4a5198479)
(k 0xa32f413b25c0d2a1088a1893e8eac44483aa94b127e72a887218946b32dc790255626d1e49f81b1c1851d589925e97e3a8853d4c94f96e0c952d6d4f09530afc56d625990ad728e9ebd5ee81))
(k 0x2944a94609ca04da92acd4a5c93e3cb24c1083529462753e8e9ea3a8a33dca93d47313c4a906a53240c29541add12139529849f1e4a960afcc7)))))
(b 190
(b 122
(b 111
(k 0xb2a559f0d0bf2c4772959e22a8d29dae8d97b533549da468a9c608752a9c796acf5273fc9ca269d8c39c4a72361ae1)
(k 0x126a75897ed92f4a5274539a6629b2369feaf052a04894b8f24e8af3dcc153b549caaa8a8528f37d2debed352d81853b5d82a1))
(b 82
(b 167
(k 0x9786942b729c2757e4b94e71024aaeca8903d9e86acf6ca595454f5375b61a9ce1c679452868e1375fb54cf9ea66e9)
(k 0x10d5553d5f4c95956d10d5468a9e8b6abe9aaac6c29a57b8c82a091213b6bd04895fa13250a1dbe9a17a6894315a0857afcd1354a71828999ebfa868f07))
(b 102
(k 0x5fc6c27c6b2c61a4a9ae43bdd1549413e89649a61c6509ae9e9c299a0ef758858b44a521c51cae92b4d5e14767c34d54f4e135cd3454c3a2a448e3255a8aaa3683a730d4b5030da32c957e41)
(k 0x14d3dd6a24b095f8da710a17b96a0e138ad4b10412f6aa1c6b29056270bdd1b4a8595ee9c88aab28438c94a3038b3eaa929923aa7281a557e4945362aaa819f0d55bdd25b2ada415ba24af))))
(b 141
(b 167
(b 109
(k 0x5b4ad2ed92a4730bf849824f97f63ad49e90a4192e36966c91529ca8aa7086ceea29984aa04b329e5aae8c7a28839c951225092b6812ce7aa1)
(b 111
(k 0xe35148355c974cc2452a5194e60aa414f3d4cce1244ee93030a54c729e7a872ca07249a6691224a79e982859c29f)
(k 0x12f334facc3054e4a98e40a84126b74b95651b245b94e50992a90c924e7a51a16609c299896a7303204934354240ca730552bf)))
(b 122
(b 111
(k 0x28a9dc5543157245262ea6658886dfe375110b4f92e2991e58a4e529c2c109da4e2a0b1509ec9f03bdde2a93a98b124dc22e82dd26610f455174659ea4f39)
(k 0xb181922a12fc40d425398214b394957ed533cb9))
(b 117
(b 202
(k 0x81a0984711544106351926369622aa242fb03309023890620a9c4f62a8195b1848f29d924f45d3849549c8324d6a91)
(k 0x13b20cd524cff0a78aa1a5084f62a952dd455ac6c6062a28e128d942a281c46164c554e13ec920c9329cd5285022558325))
(k 0xa2ad522609fe71c54455a25597267a1240d62528e1042562a0a262a95515330aab84a1505538aa9d6b0711a3c89f2c4972a5121c72540d4e16a83d142d636934cd220e346d9258c5502b7))))
(b 183
(b 122
(k 0xa2b8cc14552d0af6a98a69a4a70a37510739d9265e95e13d69c0d4339)
(k 0x305a2a11258aad4a5029a85a6455a2418f6499526c9aaa73249ba8a9c90614d409046d8d871c54b329d39424c1929feaf0916996a53850aa6d333cd51b60e2442af1531962e33252b43e4ab7))
(b 204
(b 167
(b 99
(k 0xbf4e44269e6c9c67a98aaea73571575bd9e6ca7268ccc31cb7488f244843b3c974e54e7ad14425394498e71966b10a56a97e25cbf3159e7a96281)
(b 92
(k 0x162a72f425d624094a538f2c931c910b15e9025194a29d2687afc33c7228a7230889424e1518e1498248c28958a1eb5)
(k 0x1a2b12dce127ce3294bd31431d9e539c2b524caf0c74f94657897408af24d4ed5)))
(b 187
(k 0x64a9caf1e49f1124f9563c922bf2726782fd92812453934cc771a1268a844e4c7679a63b93e5796e848d338c9f344af424c74382c62a84b3c29d46d33452ab5)
(b 192
(b 117
(k 0x2dc89294a32e5090555a9725499218c5524c91b24813ad426ca440e48143e2a9ca1295)
(k 0x16aa743ce34e4285395aa44a32042456a3c98a4b97a369b25382054e876a8e34cc814e509185452c542b709508539538f228864942e340a12af))
(b 202
(k 0x9549b3cd52f4e32bc53daa80a8a629a62c503719b2a1142408e92954e51a121749356c18c5567a8483365225b9921849129cd91065e9923992674a543094a8492264a8512bf)
(k 0x285033acaf384d3314e360481)))))
(b 113
(k 0x4e4eb679c2c7093639d670a1631906bf204ff2f4d12dcc92bc4264aa68e1639925796f59)
(k 0x7ba5a86872a7494c70a79294d43467bdd8e7ea3612a5d46cc74945b97e9328d23510bf255125b8b72fd23090da9297e4952a10648d15255454e34d8ec1))))))),
(b 216
(b 46
(b 141
(b 162
(b 90
(k 0xa8c8d0b3e441d05a28c385a5f2945c3ee4e1e2b91e2b5294cd30dea2d6166dc444cd1a3687aaa43d67ab536cd54a4c3a2a171d)
(k 0xa326cdf33ca909f4a966ad10b4d9be8e96254aec2361a5d886bc50f444794a94659ad410b78d76529da46b4a8a76a2e7c81e28f5acbd0b334c3888619fe83ca511234839fe61d163aa7))
(b 194
(b 184
(b 90
(k 0x11ef91f51d11d539beff15372a3a3ec1436cdf29df32f1863e891a8a6ba9882a8e3a1be78c44e597bd420a9b334c37a9ff0b)
(k 0x715a86240a54692acb32642d53e4c93640956791544aa167d9febb1ca4f9322d49b1fe162d44ee0a652ac5538c4d1e51e8e847b0ca526d02a7))
(k 0x42d021eb3b48a633d1e416ab17a9f697da427d4e559320df5c8df5a87d61bd4db48d140b5a8a6cb178a170d08f88899cbd0d11d72a5f053c6a2f9))
(b 182
(k 0x2a4df30dea6d81866b93d4c1e2b52a57266986f50a3ad4c37acbcf71366196b0bb4a440b535e05ea9da8a7bab21ea7d0b57acbcb130cf71225a94e4fc2ed2c7)
(k 0x11d11ab493548a8e939767d8e242d1d2043950b4d89f514e3254ed08d91a3af149d6a6fb1ea30d4c43d65e4bee2a9a2e91b5228e97ae291bc5315d966a6a3a24685bc42456a66a0a61bd58f15))))
(b 111
(b 162
(b 90
(b 208
(k 0x1a6529b2028ea527f8c388a8d0d1fe949da21ed533c6b37ceb8eaa28d12543602889ea83a0a7f9da7d)
(k 0x4a61f0142c25eff4050b4687b1d21711099c050b92a7a989f251da450e0282a2e78899dc4f14161a9e9f351))
(b 102
(k 0x4451e41adca30a34d90f479e45909fa2a22c0ad241aa23c4f542d05929f26512992a227f8b8c05113e6d2163013e53d4a6a29520288a3a252d53b523435054468a4a6a28d)
(k 0x49d6986a5494a34249461ead2b310f3b9063983fc3cf631aec15178c351a7ca3a8595a889ea79)))
(b 122
(k 0x7684acd47d4bd0b2c6d2b08104794694ef1404404fa76a551da8c3427aed829374bd0b48de21cb0f8088d09439522979e43c61e9594c5487aba12f80cd52742ed258a8b11)
(b 114
(k 0x27c3dad2988ca38ab294a4a13e7119476a02949fe989ec631cce98aa551d)
(b 90
(k 0x27a7c84adc52f86a627a9fe85848d73473855b3ad0b0758cdea0eb78cd5fe31cbe23690f186ab6808e54c5018a8957c90fa2a3a22b0f3e65e8587f9724aa1697c550d3e60b29)
(k 0x1e62a7fa22329f2a72e43b81ee1f15434f91dd4e20a533ca547d07fc552a71)))))
(b 121
(k 0x102e5048ce5829e3294098e792a46389b31c9f729ee6fafc7f9f66396677ab430cfb56ab22529b2a4db4d5313e51d565ca1e261ab4df77a44b9)
(b 101
(b 102
(k 0xaf037b0d0f9495eaca54040c4586ff65923474223457fa3a82a47293b50d5a5256aaa2ef1de08d7899c818792241a0a08165ca51d31dfecd)
(k 0x444f51ccc131c1fe6d94ab4444bf669de929da3988ebbc733b5256aa443989e489f60e70d455254a972bb))
(k 0xad48a5e58c342ede274c551d06aa9ca93961a8d95e5e9fe668a75763a85962ef)))))
(b 162
(b 102
(b 101
(k 0x10f3c4a29f10e3799a6d4743361e6895e78a3a88a341fe6f43daa14723e8b1147529385395456a57857c8d0d3b5173e4a2c759a619a43fcd188a1ab4a726188f2bccd30e52a89f681)
(b 131
(k 0x335a72947465216579164b9864d878c351d4453f4b)
(b 111
(k 0x2370f3c4ff09b25906518fe2c8de09b37d150b3e5514e50d349394451d46d2c478d25195e8591a06b34d16227c90f9caa26506b11e869a48720c8da2aa276a16b7)
(k 0x40c349caee7ca9688a8a13661d2e3a5bb5caf))))
(b 82
(k 0x28a4b9aa9f088d159e769aaab28cbb0bb4d845a7d66a896e33d56d708b0f5765fa9235cbf398e34b9eaa5)
(k 0x1446905453f0d3ca228d0fea32941b4a323672b4acd1d01bd36b71ec8b5a9a20deb525d4abb)))
(b 184
(b 114
(k 0x3052ed12d43456ae53ec3553e4b84edaa8f20497538d54c8f12050b2ccb526536d7)
(b 122
(k 0x26c7f234972942070e249663c96e46b5c2349b3c99a5894ab51da10ea51c469194795a85abb48326cc313641c2daea7)
(b 82
(k 0x35c7f344a50c433ca5c6a7a6d8aa8b1245c99a304b12dd396ba5c2ad496792e79078c3c8752894962e54f4cd295a23c9f62164148c8fc744fc4461ddb3908f6197eb099a5896e52ca5aea7)
(k 0x5b9e412f3cad56e1aef121cfb52a9c7d28c55a92ba85a95672b091a518669951f076ced01c3ce51d3a5610d1728ca7f8a3bfcf94bc72a169793c30e16656bca54e71))))
(b 182
(b 82
(k 0x14ed53fc51539979725db44c53ec29dbe559aa14ef13d4aba299a7bb022c4fb3de72d7)
(k 0x2d68a4c9e48d1e27f9a25787ad15395aa9cb48fa0b59c9a4794688735d0b3fd4e51b1c49c9936daeaea72b49f6bb))
(b 180
(b 202
(k 0x4bd64d70973698eb3164511f438a6422d56599da811da6baec5aa1e08f589c5a26694a409f6a7)
(k 0x69234791c4335daa72acb349c993a42d57659843d6a368f3293b54e55932628c540da43454e409ae1b4e5204a75d878c2d714a4a711a5399a4bbb58f51))
(k 0x1472ed4e98845d4e23aa76b94a5dd4523314a3264ff94ab263838a5c992ec6b92e5da52919d262a04b504bd6acd8790747d0f689f620b2347d0f6ba9e72f9))))))
(b 131
(b 102
(k 0x94be44e50315434588b63f8da7c9c68696a12e811fc8f20cb54359afd2ec3e53e7e8814e67a0e4211a61aef)
(k 0xe92ccef2c426d564c95e5890a778f210b153bd66cf0852c8f2b5040a95d28587b0b34f62a86a657272962bb))
(b 111
(b 102
(k 0x3bc7ea5e137b6bbc8f7fc4419b0f2164191e459fe691dc857ecf422f3d7ea52f90f5668f2979233fc857e977150870e5de7b9622dc9b22c3f68e8d9da873486f123a2a5eef3dcf30d)
(k 0x17288a1a519f40f53e4d9622ea722c98e07286bbd0945459598bb3e4fd60a14b710b26cc1639e4ab))
(b 121
(k 0x55a6d9e6f9ea8128cc72c4850e559ab48b25cdb1027e9be749164b9b699)
(b 101
(b 171
(k 0x97304c72cc222ef5f90a811115353d4c5debb28e7da7a21e93a1a91a3e88bf4ef4a59aa7)
(k 0x3c4bf053c8e7a97a3e8ba128ab549712736cb36a90e579ea5e9d65c859a148b3d4972fc7e95e959ea3f48122d2978a9d9b0f))
(k 0x53d15bf230a79ea727c8a2a9cab4e52786895bece549e2ad50ad4c857bf4f953b34b1))))))⟩,
⟨(b 167
(b 141
(b 170
(b 208
(k 0xa19eb1d11064aac14317a7ac4c533e7a810872c62e4face87952ab99ea7)
(k 0x14a916384aac50254956388da53d3753a633d5944f61667ab6a8a36a5aae87a0e6da468fa628ed742345353d8e050b8d62c724460ad4cf41d2a548b29b33738d1f45d4f41d4f2d))
(b 188
(b 102
(k 0x974b4cf40d0738d17)
(b 122
(k 0x50b027d4e49caa2b3204bf28cc10cf8690d839c68b946b1)
(b 82
(k 0x51afcc1093689925299a62acc4e60e628a1679c6b2a2eb1)
(k 0x24b094446d0ab2d6720879453e62ad4ab889469109f388da5295692b0425d8a6789ece5254450f544c145818a3479494750c6509b4714f99ab3))))
(b 143
(b 109
(k 0x1c35767d9317cc55fd5f24a166a1324a720ebeabb8d1f04aa252e429160c999c34db4086320d8e6085f53cdc8893953a9e558bece52d4aaca5488929cc72054317)
(b 110
(k 0x2129764c5c41d4acd2a4ab89b2950e2b94287b3ce304356e979998ec513d679a281ab6669428584bc455357e669f)
(k 0x1c2a5284ab314c929cc71175395210b60cdd074fa1e62afccf0546b30d4453925522295113150230833e7b0d42d1b424d5485122858eb7)))
(b 179
(k 0xafcf56d5455d59409751844d95633d84c5c29eb52f9368882fa847322c9b25d6270b3c5f92a86956539aa618b2aa30d4f54f45ce157562e3035c3483afa12b1a628884f5c309434aed369e9f)
(b 80
(b 224
(k 0x2dea291224c11214f8c1284cf51562c7117588a36092a2d4b745d2309)
(k 0xe6232d42522a8ad4193119999ab7304a3096b1e7692a9a44a2218f0da2ac431d595361a909821b71118a7193ec73065a1030d0cf8890263a44a33068b53))
(k 0x2ccb138c3f19c77294bf25c4f4dc55497a7a02a2afab1a7c55906459464d92e499bec516a5b90255962308e220309204bf4e512719822a2b538ca56394f65))))))
(b 127
(k 0x29412afd87a2e85887a3ea56c926bf344294a12049121da26497ef504193ebf3d4a7528b7c749749c7754ca51ad0b2560fb0b25cbd1dc73a79ea83a8e93a7d6ae1)
(b 190
(b 122
(k 0x87c345781ad630d21d6a5f93a5e8b162b8c2626b5ab84d9)
(b 82
(k 0x2bc1d2e3579c21c30d6ca94d1083579c6358ab6c9c2c5)
(k 0xa51aa6c99e4e9a23c9c22fccf3856aa7314358b54e54d2dc7d1b52525427ae35ac2c2c4b7648a55f99e53b6482890d62546b37d87385251f56a6c98a71)))
(b 204
(b 121
(k 0x2fd650895b9563cb64a31f4af31cfd192579fa8108331dbe224913f47ea04793a5c6a1)
(b 131
(k 0x4a942b11624f96699946318ee578f2112b12452a8788728502cf)
(b 101
(k 0x5fb64d54dd1728429d6259922879464098e57b3c2bd024487ea04b5244c743926608b131cb31457ea3a8124542e3)
(k 0x9f2fc3c2847d2be2e93b7cb13d484a4ee1324246126a96243a1ecf0a7ccd429c92660962162968d6893f4c14a95ee3))))
(b 211
(k 0xb541cf52c45aa0ee116a9c9c2aeb8cd110b28d6a40868b64b558a1ecf0c56fa0e28ad1365ea8082026ba9b3c2057a40c8158a94930b1999fa819d27ab15c6a1)
(k 0x3d451551688918498ecf122514913054a3c98e4493a99b8c5150948912c5))))))
(b 165
(b 182
(b 208
(k 0x5a872a71ae5997e510df636528e9d63651d344dfca866d54eb19a3e91e6cd1f02910d9a3a1e6b95e51d3d37ccd35cd948eaa09d66d1ca7cf4bf48cd737e3a81)
(b 196
(k 0x274b11b49f1d4792cca36544757287a1628f1d42d954f52566a441ad5548962539ae5553d5661e51066a968e94a16bca9e9290f9e8c5294d1252d7153a7cf6aa81)
(k 0x10cf4aaa3aa72ac4fb1c42e7a879a26b9b21731d42c6b66a449f86bcfceb8e891d550b2454743e7a81)))
(b 192
(k 0xb8d4e7a6bc5454e8a71a0729565652bc35d3d3662aac99a2fb53a2c8d3b048cf54227abf33612899aeaaabb1d2ce4e884d2c2fe128798258cf484ace9bb356a21260a8555335af0b)
(b 177
(k 0x3468aae94aa6ba4d74253b4b484c74e1)
(b 187
(k 0x2534554d09575155341676bd4e2a71c04e133427ac58a98266c8c4f59e09f8ad9dae7199b0b)
(k 0x10b51d1d0a56ca3a85a125793a9f3452710b2753e479a211f5749dae578e148d8a2d54d35d0b474c727572df)))))
(b 159
(b 113
(b 111
(k 0x202df12a13988a4ad324d0d255226fafcb312a388c24e8f22731d0c4fd5351741c9548b34af28a9c9be445c271a02c7)
(k 0x916f99ad108d28d7e4a96e06149992bf474fd284d32c50259867a44c138ce1334bf63a94234df488f2668e2244cf4b4e337d029d))
(b 127
(b 149
(k 0x2952709729d4a4e848ad4a730cc12c60f1d42d17)
(k 0x7e92e50ced535286096a4bc74fd68a8f272fc0a1a5ac49747c91688a2a234128ea2bf4af14e96966638a2ae98214eb151e731d52c1c25aa52457e81a1e8eaa257c5d0b))
(b 183
(k 0x2d4d17e95e70c1c29507619c25e95ee33248ba22709a257b3cdf)
(b 204
(k 0x49cd513b4049ed32c53724ce1063ce5868d95e7f857c951b31d4ae33444d9c271922438b124c8746d4a6895ecf)
(k 0x53ac4bf20e5ab8c02054f4561b4cd52c42c63ad137e0e85a0238480870ad616cf0a57e8bf85a0270b8d2b4b)))))
(b 149
k0
(b 158
(b 147
(k 0x479ee7a4ec040a72aad67a87c5c59a1ecf41c13e7fa850213d9cb056a678f2b90b38b847d3a9f4f42867aab40a1ec5)
(k 0x53ad4a51133d3045391e284b5484ff3155348d5e80c6d132e429d4a0c1a5d152161a2612152d14932d5153155f07))
(b 192
(k 0x49a94c728cb1028a556249a8aa71c4142af30e7a45412ac95f95e5bcf54a5382c52abf29dae4ea042bc9524d866a9b22bb534f5aec1)
(k 0xd72d4953549f21cb92f4af314595ae5cadaac816ac7a5ab25ba868a89c1d15))))))),
(b 208
(b 161
(b 90
(b 127
(k 0x3b93e52bdd0f4e4595eec3a829ccccaabac23cb33254a1061b14c8f294755a96f47)
(b 111
(b 46
(k 0xc705d418e23e94abf23c4e8a65094677053508539991ead8fa91a8e9f)
(k 0xca9f28c6121c4f9741867a931d425a827e944c3c259524649c13ac86a28a9a49e82b282ea8450afe879265b8bb592090751147a0a7aa68e339))
(k 0xbf3dc4994a509065596e67b54b931425e8e5ca7a4191e6790e3195662b442b675d7d266291e5194a3f5474f9b6c917e6b9666494a5c98a6894ea9)))
(b 102
(b 104
(k 0xc38849a8d022ac5a2710d53ad4a6895e81)
(k 0x28a348520c9f2042d68e8793e2b2b1354bf35dee6496e210acbdf021966690902a8a822049d344418e64790eb516abf9a632a7e8f552ca039ad4a5a3df5332876574a9a1949fa09af39))
(b 110
(k 0x235092849328c792ac9727c28f95aaaca42a82810d3bea866b825186ca4fa8339)
(k 0x1428d2a4a527ca31ee9d2140e4b7aa8ea4293a52ad41849d4e746bea8e5196ec6855a74b7595faa68c92748d28cb7a09ae81))))
(b 141
(b 170
(k 0x29c2d7029e8e32acb933c4fd2750ad6a291)
(b 167
(k 0xc72cce302ead5223c90255d951105aa7ca948946589027d)
(k 0x5556a40957530889f565489022d56651956538db535874a443cf71147c05410b52e6a65993e6794e639c64a5634ace3204fa1c6815452b4e68323)))
(b 153
(b 111
(k 0x27ca6910b2ccd2253a8ef72cd412bd3927694a8e59ba4488d627eca4f55ea3a832301caa32359522fd)
(k 0xfd40a84c92e4252a110502af43c59891abca9ca54109d55bf5024287eafcb934ccf3acd5488bf354939fa40aa6c32bd4ea5))
(b 167
(k 0x52d1cf537d0111f3d5bec549c4f56a6f840abda2cf)
(k 0xb5445474042ad5e878e21028f48966d11a65399e8790751d0f2bcab8882d5a6912acd17e82a59e5ca450f4e4ab80bac14788ae5ea5f99e18af59184f8f6bbad602df)))))
(b 204
(b 202
(b 110
(k 0x185016ba3cb53a547345231c6629a691abc34ce35a845d374bd95630cda79c687df5af0b0d374a466ba7e4254f48efaed)
(k 0xd780a2e236a7769c69898b7d1ae539a2769028498a71d94918e24091e53871a0291142a758d4f2ddda57dc4156a5768eb1aa64895234851956aed539be629c6e9))
(b 190
(k 0x1db554aad4d7067bddda629ae14a95315c61c6c9284cf55a044056a18735c05173ddae2fc9f43cd135c6b99268aac428a3a46133c825d34e232ad5daa7)
(b 178
(k 0x1db470e97698af735c35ccf314b57baca4793e28eb2bb556b30cf7ba8ea991eaca2e093cdad426649b5d6a6699e5298a59bdc2feae66d1dda91)
(b 214
(b 90
(b 161
(b 111
(k 0x54ccc38a4cab254a333418cfa3890f24cca0e231e9c956ad4d504ba1317d7e95755563a099a2f73b43523b8854cec3dd43332770f336b239)
(k 0x775ba4cd1192c5294cd0f76b8649f45d09465155266299abf))
(k 0xb545c93314d14ec5edc74140430ef66897d5056b0b1312d5276b84ed86509937b719d680a9efd))
(b 102
(k 0x2767aad4ab27c9337c9da029391e8baaad714a1633b2a4cf7b95e68864b5cd15583d134ac98e651faac9045551a4292a512767b9c56aed)
(k 0x146d724bdc7914252b8c1ae95194712490a11b7b254f220ad487b36b89fa2e2ed27ccf344c57b849abca328555235c60f24d12409ad729453413f55681)))
(b 82
(k 0x10b51ced58d4120cfd165809da7ea830f1376b9a274a0293bdc3b6e2a085ea94b12bcb7315fae3)
(b 90
(k 0xb5445011655abb4d116a2e8c266946510e37b91eb2a5243c9f3453185a8238dfa51d59505653f5da39)
(k 0x1ee1c984a30f47921442dc680b2a7693eb314443e02a389f35e16579fa101c0a4e6b3f5eea7)))))))
(b 192
(b 202
(k 0x3b429e365192245ce355d0f59a9f0b0a771a026b824dc70b217013346d9624999a99bb5676506bbdea69d9d64ed6556d0148ddb7111766a1e6798585a4741)
(b 214
(b 90
(k 0x1ea7b8fa8bd946f9c75310f75d04cd23c142e35ac2c2d6f6999a2629595061e2d59aed)
(b 102
(k 0x404f512985b5d275049494a579264ea460a1b2c2d1748d6ae30f731c7aaaa82878b5684f7ac8286f6e320ccdb8956ed)
(k 0x49d6a3d274e305ac3cb14a96e529c6428b8b8d46490e35a95e35cb55b9e40a4ab276e220a2e3b682858ab38e5281)))
(b 190
(k 0x3b4db2022032b43dda7b8c71c4ae8aed0e9aa0a9dc70b)
(b 178
(k 0x1eeed204b336c534f535def0b)
(b 82
(k 0x3dc99acaa6bb4af2a7111d6fd087d956688c2c4fe0329)
(k 0x13afd28d110e35394688c2c7bb023ae02202d10956056ae3858914dc9d25555655534fd4d768e4809ee255013f5118590142cfd294b8bb52251))))))
(b 180
(b 202
(k 0x59c2cf724428e53bb4f7c290259dc453a16a7adb41)
(b 214
(b 90
(k 0x2028593a52b8cc534c99a1680a5247a4693a82d733410f5aced9e6b9a613b5ad1d9aed)
(k 0x16aa12549d0e34e9da711c66b9233b5015a9e4142b12ddae629c61bed73b5563b4e34ea04283211ac9d2c49371a4e879a22d4d32050f3249f24c0f2b5a3b35daa7))
(k 0x103471875b54e63b02bc8a3d050743cd749d01534c7aa8b54ed4f1aa6ba04ab1ee76a8ea7a1e80a76a7b2c8529)))
(k 0x1277ba1680a5248a047b81cbb522578f2669475128f210d54e922216d75999b39)))))⟩⟩,
⟨⟨(b 192
(b 214
(b 90
(k 0x3d4c549d1f46d1708f3a98e5c96a47ca12d58b011a649cc95052f5c952668ab284a92d58b051c26999661854b44d324c7532d27569570b)
(b 114
(k 0x48ca93dc45aba319524e90a4d9960fac932e4f0144c15a51a5a4e4982b5a29535cc932cea54c2c4f9a264a2e6fa4e1f4954dd2704b4aa7daf05)
(k 0x124b92c4a12027a856b4e169d31427c8f369424a9622a91642858b5cd342d3a81)))
(b 190
(k 0xd70796498b0f44ce312f8f9c693c14db45c274b5939a2629165084aa3c2dcd68151c591f449d473eaed9301025592e334ccb3c9ae5b828556e335c8b27502284d3404e12f4cb47cd1325770b)
(b 226
(b 179
(k 0x2846496a4d9965e8ad4e94293875559e4b12a4b71264e91e509529396e2c458b5c9f32cd349d2abb0c9709ea6895671869add4b334cb2a50149d5a911ae589564893a81)
(b 173
(k 0x9518ca92849f2749b36c5a9ea4f9a6659729131c810a12d5a66f9ae08f548e4692ecb127d92b71e4205561c299b24f5284b54898ec51764a93a48888a44792b54d2acfd4bd9327)
(k 0x24f3d47c3266609d65a56e148d174bcd154dea75c44db18a18a792dd92428fe939626d891c7cf75d93b0f)))
(b 220
(b 82
(k 0x25e88a544aa22a122c5c992912149d)
(b 70
(k 0x87bdc4da165d95e3c93b290385ea915a9925298a589ae5dc44fd)
(b 96
k0
(b 90
(k 0xa922287a16852dc13eb72e5921c2a927d6a04ad2e17295951d564fd035649a612ad14bdea93c455a51)
(k 0x20b9542d112dc35e0a10b6bc14ad3c9627099642c4f90f6550b569a6791847ab4ab88f55c622acaeca295)))))
(k 0x2ec3d60a87a222027adb45536ca2911c4ab27420a8f6496e172ab294d332d220f53ce1d3a691117a9560c2a15050f64a4e0f55ba84ab489274e9b681)))))
(b 188
(b 190
(k 0x6f98ea350d0b22ca12c4db2044dd6280a7632cad3a89f31ccd2c4812f64e54a74c91ae318ea938632a50b1d53a1530b49d0abb)
(b 220
(b 96
(k 0x790754d8fe0585cb7caf31d1a21781389765882e5ae70a027ae05496d94443dea8f9629ba0e85816294b9469372e48b3d5b6389a435cf5445275883d5be635c97a81)
(b 90
(k 0x24e3d42c03534ad4a927c228d174750ff4056a15a512a51a2b4eadb204314a9279060b531986773349fc08d7104cd164a2638548c6b53490285)
(k 0x16a7931c610f4690b5289028d42c7136c41ca224ca52a49b3447238831a6ca934aecc9)))
(k 0xf5314d731cbb324db202405117a99289a1ec29fa3d50f404756da4481296c08d7404d36d9025889f2ec751e4817a865bfd614054943c5ca064e9d)))
(b 190
(b 204
(k 0x49cab3250b2148b284af1be629c69b9ae55916810df65992479a6459c66887310b699c693ad4df4a82ca163498d0abb)
(k 0x1a66ba74c92b4b53142da555098e5a956518e20a0a356a56d5424efb5183bb855682db4db3c93737cb522ca15d85ac044066e6f9d5131bea90b580a27271374f972a3a4e899be71c153b45))
(b 194
(b 208
(b 82
(k 0x35caa9b27ca52c4af28c828c223cd31f4a530cbd2c4af32caaa136c6fa2258a3687a269d)
(b 90
(k 0x1fe7aa4680db5854f47ac3cdb5546496a898cbaaa6b4ed3d32c9d7a9b6196f5334b737e1e512ac6498a6b893ae5be659433fd6a136b72d4a52a48b7a9a434cdf3d49f5560a5696b51)
(k 0x274db28c5a98a6b98e11ec526cb5559166d9422bcf52e4bd1a4db4e9e4416a21a5955444d1f4414ea4e1caecb7)))
(k 0x1233b2dc612f61610abb1e4a387e5422d6e48a054d27415e818fa2751))
(b 182
(b 208
(b 96
(k 0x1af333ec8132ce10b597ba51308fae4d76f96a89997272c43c847d72df2bca22474747cd224eb92bd02f5)
(b 90
(k 0x1275cb7d132d41fa736ba02c925e0b597d554f30e8e62ab68d82d65e91b5e7a69a3ef5)
(k 0x3d5a664954ab28c3131c69057b15be5c99a509a6638aa6488d3d47f26c9f22ca12b556409e428eb5aa9ea9e98132cd31a6dabb)))
(k 0xa23c94781654b716a4db2a59c73648628731b7aa4450ada429be81))
(k 0x49cc75143cb723e10ac52dc6296ef5093b8e2e4d98a80ad6d224e8bad4b92a51f43c45a3ec5a8a441eaab2dd922dd4281)))))),
(b 141
(b 182
(b 82
(k 0x14d2028e9b6aaa773916e539665289bb6e3a50cb40fb24a84a51e56e12edb598fb539562aca746d9745)
(b 90
(k 0x4dd4745d573ecc50a3aa56a5994e5596e2cf3356cf555d3741cdb51f03451f6aa8c686a5a2d552ae96e1b3334b58b69031d9c976ca023598a266c58ea7739)
(k 0x52944a92ad1d1396c8a28eaccb4a02a292e85a763593b514a28ea9c4a96e62966474875394ac7)))
(b 180
(b 112
(k 0x3ea4e7a7dd64b4956c39524114252ae2814e4102b14b922b30e6061a298a9accc634ba0e3c8cb124911f4f342c795a9be89)
(k 0x305872a4bf1823895611636aad12c38912d49759ce421ca948962308e22d441cc29aa24c19ca541be874dd56b898210697324c54b56681))
(b 202
(k 0x2cc4d186589365092255967331663091292ad429e16c7)
(k 0xb171a9f03334dcc743c28e6e26e872dcab31667691226396e59d442458e29cc72c4b32a4c53eca3c2a9eac84395240a9cc7316aa29f9b31ca35664b2d1565754e3a95321))))
(b 117
(b 169
(b 102
(b 107
(k 0x11ae325c931bc5a53d3098e28a1ca9)
(k 0x126771c41326c8714ca5052a849374bb49394a4d90e54b2ca5a42aaa8621b339cab2928499d2614f4a3256ba0a1c4ba4c1a285ba4c9b25ca913651896a121e5a6b))
(b 93
(k 0x8e5b8c24e9963c92a891563ca0eb4a44db28c389464a922c12bc49e9ac0a4a9a90d4953d36e722a6e33a50b3b4cb2be5a294ed28ccb2be8a81)
(b 147
(k 0x24ebd2dc9b2a54508163a9e60abc4964e88a8aa3)
(b 75
(k 0x2ac95142559624454654a2488946911c690ad29c89ecb69e9294a4964e51888a8493244a528e8a81)
(k 0x7726ca92bcc12444490248a723ca23250ada94a34999255880d4d0551487495426597a12d74a8a8131d5e61)))))
(b 190
(k 0x3caac0f30d255564e9be9ba24a34944e90e9b8ea939be62a4a51a0480b1c4f5da3b64e3795251a0e638893b54747d0131d2741d0ea7)
(b 127
(k 0xbd87cdc87a66b7a96ae94a2a70b24cbd9cc1c4e54210f0d2554e9994652bb43fe1e3796a76a0f27)
(b 197
(k 0x4cf02f33041130d99a6e7698a5198253a1e155494f2f39398f6910f2550e1c70d5b98a52cb7315026098e83a4f2d5442a6a18682261ab5b4a1e38d373a67a63a4f39)
(b 204
(k 0x5dd0151c205d29ca9eed38cc11db274cc2730f9b93971a667a9054e5da93a542370f184af4b66e7a897405473d58a2c4a32bdc611240a72a72dc9531c9128d3376a4e87)
(k 0x83c45053151f3b449deb69544087999b70d7192d2553954e0e7aa4f4b))))))
(b 121
(b 99
(k 0x139184dd25e1334b9ea7d4bd6e528de51916912bc246d29c946a2b1cb148493ade37ce925d278f96271a0292a3a7a86fba4c74765e81)
(k 0x156871465295e1230d978a39082cd2e812bca37db242cc892450e90ad4c7))
(b 125
(b 111
(k 0x29c16d4e4dd22389c73d49d21043c34ff49d4e489e4485c6b48f228a1e7692288a5429e2e7695e4b8e2cd)
(k 0x272af4ea0491025dda61438c65496e669867a9fe12ec347e4e5893352c9c90f2149dc63044cd8631831cdd5ee347df6a7))
(b 109
(b 99
(k 0xeb07404fb38cb70876ca668e96a83874a2e83ce50530952a7374c13d441cfb88b1c7691f4154f21df6378671d4d18384bc34c9719ea81)
(b 123
(k 0x9ba8e8738c6b3b52f0a771c8487b341d55e4492a388c21b4ab36c9528d0221d174ccaf28ced4bd4efb)
(k 0x811067190ea7254415028887695e39c7d2b1f661b8d4e973d48b0958698e6194e21b0766982b5)))
(b 101
(k 0x6cbcc6f45d074bd3d0d95a95e3594e2ae37abcb54bc87364d12f54293b8c142acc159209cad67b0d66a42a3bb4719b64e86694f893054248a5610a66acc3992eb69468115e31a9d256498efb)
(k 0x29cbd0a75796e99a7a4a97ac9484912ac9d1269ea4264ad4285664a94e5b98290882a9c52cb7b7a5e378eaa149d8621cc12d4b7142bd3ec21e954e521868b74e5f693b25da97334f5)))))))⟩,
⟨(b 144
(b 171
(k 0xa930c335865792a6ba5cc1078a54cb57aec09966d6e226392a9494d4466e29ac126692ad12aa4a269498e8891148d0b669cab5)
(b 163
(k 0x18a66a9a6392aad44c9292a8089bb94954bd01a8ad285a929ea82b5)
(b 175
(k 0x1112f444d7a6798a58a5ce52a48b30cbb35c91177609124892a889625299ab5)
(k 0x953ae1612256962cf2fd074dca944dca529730114167a1675a264ba22488282e59bab4b12bcd72951317a57a2685a5c9166becc3))))
(b 179
(b 90
(k 0xc35bb5c405ca6f8f67599a394fb54936bf186389463f91a4da1e999e20d6394947126d512353166ab434602267313f67a899ca6baa22233d35d67545e21a2ff3f5513c59ab5)
(b 112
(k 0x814b976a48c24687d224bb2356b550b5544925dc94550895d932408bb264813f8ab3d)
(b 200
(k 0x552342925931d315696a85)
(b 233
(b 117
(k 0x3947d0816b9ca9caacc1334639023c916a30b5389628d83887e7a868ff2d4b1334d79889cba4c295)
(b 111
(k 0x71225254447d31c7910d63a343ca8cab098b350a16343928ff9e9815a61a2c5015a44b28ccd04dc94b6f13feaa95)
(k 0x16c2ed62409565e946cf38cc3334ff2929cae6ae92a58872749363fe622bd1aad)))
(b 79
(k 0x2c52a6baec6198e5daba3c9569891aad0f14bd2a728f16b9c68999a7fad4292ff93a6271ace76a02bf)
(k 0x1849f37cc74948530497264c326c6198e989764daba26ccd2f52a46ab43c5ae518f26683fbc4a34c4ff334bf38d2ab5))))))
(b 158
(b 169
(k 0x26d5658b3cbb38c972b51317ec32a414a979595a42a26cd)
(b 175
(k 0x3449511f44d5e5e93e5d952588812acb172b3ca5334335434bcb64e66225e95869c689ad4b7)
(k 0x15594a825dbc412f35b452a0a35f97a5d95b3d2ddbe67972262bd8985f9bf7715a58b3c4c51286982b541d132ddcb01)))
(b 109
(k 0x20256b94d73eceb25d05214459d65797a769a27ea0acf072c1d1178a1a0a1cc512e52f4873acf1809fab5044b959e789a235cd13950a414f127a72ad49b12f75a0e8fb452abb)
(b 193
(b 95
(k 0x6f8df2d5ca7597f011be5ea2261996fb334d705ad048daaa7ab4a3612e3c91b4746e925d4e540662ff19a6b96a67a36fd)
(b 88
(k 0x304cf2a4bd0ff6697a4298286ab42dd223c98e31d0a31e1aa88aa889fab5)
(b 81
(b 111
(k 0x1013ace546d133b4c141c2259a60bfc9292a68a26979caf1)
(k 0x1a2eb3c4e5056d0dbe899d6bd294146916f9ca6b98268aa41fea9204b7254df5f8ff1e41f6df49472915448530430a4a868f242a655acd))
(k 0x48952669565db5c519727597a6689ebfc953ed52bf0c29897e659a66b828d8eff6182158294bfcfd4953166ab4122f14bcc139602838a4a54c77f865a55fab5))))
(b 200
(k 0x444ed18e889ae76a150d09b32dd6619ca204c144d456f81fe76ad2fd3d66bec2449b6b8f24b9028698246855b94cd234c15a93256860ab4c730c6698eb52050aff)
(b 207
(b 95
(b 170
(k 0x4abc4b533cfb15acd)
(k 0xb92ec4a5c283ad53d524ad3ac9da9a4aa46489025b89544ccd35c8194bfca0867c154f51652fb0df6789e37ccf4748f32d72689f60c55f95b772ca5d9227f95a8f344aac75cb01))
(k 0xa9434bd35c8503ed7a61aa939428f2ad15472a0a809569caa28390a2561a2a9fab5))
(k 0x172d749522f111f9ea6e6697e8dbf44ddcab79e25ca2701)))))))),
⟨(b 82
(b 121
(k 0x959f650b7cf7394d708ea85be7b9626b9372136c142af67a225c89abed13285be6b9b6411eabeaca74a1aa6899bd4b136e3aef)
(b 175
(k 0x1215455d03b6a2f7589eb2531acb9da6fa4a889df4503b64ab17b95e5cd342c5da83abe919fe7a9bf1d)
(b 94
(k 0x1eebd32ca1334d10d333cd650996af30c3a59e6fae4d7)
(b 76
(k 0x4f92abb30ca133cd71de68a0e679424a851ddf1114d859b6a8bdd1d1fdae76ac4659da6890f285a6082ed1b47f36ce52559eaf)
(k 0x592ecef344d715e6fae4cd0b2769966691d6b9a209b6b8f4cb7792ab130c23aff5c95e769ee04a81daef72ad624ad1d2bcf70a39f69bb5ccf7bac69663)))))
(b 94
(b 192
(k 0x252c8e2209fcf737c632bc22d8a6895e2be1ef5)
(b 182
(k 0x1727ad0c74a0e7f942669ae89887ca4cd4bcd1474c5634d77ad150b3e433692879ae6299e68a2735)
(k 0xfd20d146fc74f74850b0e92e50b3dc631fccd35c834d18d4de3a90aba21ecd9a9ae578f7476c23d69a6d)))
(b 114
(b 162
(k 0x2a30d1ae388978e6b27dc9511087965ea38aa26daca1647532dd3450ac9d4390789214836e1f5d584b216b4b4dd233fce31d)
(k 0x1ae36bdcdf0b17b9ae368751b55f251257d892bd4df6ba16919a2749fe7c86baba68e34ff9ac44436963aaba13e911a26ba1e979be7f824d7622759a8859ea58d2c589eb054d415e7f069d64a95))
(b 107
k0
(b 90
(b 121
(k 0x21f11535253dc1731146a4aa88b932cc37ab7c2d543978b27ca1aa6a226d887b6c5957d252ae3aef)
(b 111
(k 0x494cd104df535590f5a2a1692936a68df9ac446da4686a222ba7552e3a65a9a24a9f53616ef04fabb0b9295210ba59a675164712a66a6da1a95)
(k 0x13ead37d230da2899a9292a77827db645bbc6d2552533c8eb7d52b9)))
(k 0x7a962cd18a24ab51546b2a4c32acbd4f83b5424135dbe063145624f986412f59a591525e8ae3791a3199a0c69f589b40a3254d4611c4db5a85118c1543d6295)))))),
(b 169
(b 117
(b 147
(k 0x4bd3b4a4c349d0b40521)
(k 0xa124c8f4b45794266ce487102a0a8651a42838409acab9c952939cca6a421476f30cb741d02448225773d36c711ae7297062da5ce97a86102a326ca92bcc7a09439084aa04891867337))
(k 0x133392ecb7244df18e61842abcc383a263c4972dd136693947c2e5e32f42d29405bea1))
(b 163
(b 177
(k 0x485a69519a2ce95334b1a0af2a48854964272ad42e532a996224a576048ba04e554e824969224a992e4a32acbb15642a1)
(k 0x38d1b12580976a4a267fadc28602c716acd048932c9284ff32e028798adf))
(b 171
(k 0x4c4eb83afcd332ce309886f28c819ba92e55fa264b87294abf2bd9a16a6f92ea4afd72e7)
(b 173
(b 157
(k 0x2c49709eaf52a54936bf4bd13058a567a9786f2c5ca8b972b5)
(k 0x34c2d5da4592e8ba864897272892a051750d42b70a1899d6c71268b9d2479da5d96a65b7c5c8285be8174962719ca3b4e9125939d3211259c9d2e5090a55d29c921095c38ab3976cf512bf))
(b 175
(k 0x4e62f070a15b9c60af5db4c812de0e6496f3151f43dbee931c5aa5e72a26e70af5d85bce4a32c5210a35796ed35097a2dd6a24aa1254b943d21649ceed)
(k 0xb125c2055ea49325da7258a3a5ba8490906b5296a9a42bf0573a5425c9628ea26cd))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x4000000000080040100110000000000000000000000000000000, 0x40000000000000000000100000004024944d0000000001004010040000000000000000) ∧
ClosedState 279 (0x2000040100110000000000000000000000000000000, 0x40000000000000000000000000004a24946d0002000000000000000000000000000000)) ∧
(ClosedState 279 (0x10000c0100110000000000000000000000000000000, 0x40000000000000000000000550044004104d0000000000000000000000000000000000) ∧
ClosedState 279 (0x80040100110000001000000000000000000000000, 0x40000000000000000000104004004024944d0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x2044100110000000000000000000000000000000, 0x40000000000000000000000114004004904d0000000000000000000000000000000000) ∧
ClosedState 279 (0x400000002020040100110000000000000000000000000000000, 0x40000000000000000000000400004824946d0002000000000000000000000000000000)) ∧
(ClosedState 279 (0x40000c0100110000000000000000000000000000000, 0x40000000000000000000000000004004104d0004000040000400000000000000000000) ∧
ClosedState 279 (0x2040100110000000000010000000000000000000, 0x40000000000000000000100000004004944d0000000001004000000000000000000000)))) ∧
(((ClosedState 279 (0x80000040100110000001000000000000000000000000, 0x40000000000000010040100400024824944d0000000000000000000000000000000000) ∧
ClosedState 279 (0x80040100110000000000000000000000000000000, 0x40000000000000010040100000004024944d0000000001004010000000000000000000)) ∧
(ClosedState 279 (0x2020040100110000000000000000000000000000000, 0x40000000000000000004000400004824946d0002000000000000000000000000000000) ∧
ClosedState 279 (0x2000000040100110000000000000000000000000000000, 0x40000000000000000000000004824824904d0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x10000000c0100110000000000000000000000000000000, 0x40000000000000000004000540044004104d0000000000000000000000000000000000) ∧
ClosedState 279 (0x1000000000080040040100110000000000000000000000000000000, 0x40000000000000000040100400024824944d0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x10000000080040100114000000000000000000000000000000, 0x40000000000000000000000000004024944d0000000000000000000000000000000000) ∧
ClosedState 279 (0x4000000000080040100110000000000000040000000000000000, 0x40000000000000000000100000004024944d0000000001004010000000000000000000))))) :=
⟨⟨⟨⟨(b 46
(b 122
(b 111
(b 88
(k 0x1110979ae709e62a77a23553f47ea06db28a550c53e9594851b445453fcaa839c6384c5514e33c94e43cd73862b0d)
(b 90
(k 0xcf318f69510f4d8fd40db6529744f8c6858378ae31b5d36709527d0c592a8a889c235cb7314a92961a55)
(b 92
(k 0x6794aa74bca13645727cb942c9b0f2829b624b51444fd434c63e8920f6a714ea13e45b4344912f3db6e2ad70d7248ba2d8d2b1)
(k 0x27c9b2a9f426c8f3c9c2228b20ed3b95a70a4c03d85b5e2a70a4e54a3ce332962a7))))
(b 121
(k 0x33c5520c6d1651a4d89251a84ad2cc1acb9508c3284a52a5b61f43d1ac6d2847316e5689e81b5cd94d9be91)
(b 141
(b 102
(k 0x4d906512c49310750a5e669ff0508f609364f90b3e4fd40d5a1b26d5898c11ecd1ec93294ca518d2469224d96315)
(b 105
(k 0x11e4a922d524c48942498fa3db6cdf3344aac44a8632dd225d9669b)
(k 0x136811b407382ae5366a9be678c69128c790b94a9465b8b710b91a0ab941d0d2eccd146b13989f2e4b32c59e6f85c9629528c8d2de06a1)))
(k 0x28631b4c2c5a656887c550518d9e709beed08d5095a284cf18c9b488e62848d38c913ac9526c4a9fed5384468de3d906cd30d4ea5))))
(b 114
(b 92
(b 184
(k 0x4dc0daf3d2b4a532c16ad75ba1e40927253fcd10d361e7a979967d9622b4816bc6c1cc7f2d5da5282bcbce3414b16b9fe10f5692795304812c5a3071ae4d9fedf)
(k 0x1de1aef41c5455d7786bda61a7ea066346c24e5e8390f35dde6cc9c3e60e08f25abad738ccf2c5de6fc144bdae94a4292962749fa9a871a42b52c4a535e1ab7))
(b 102
(b 141
(k 0x10f0929b56e6faa30321521474fd10a43cff0c6fd9e85a6170f18cfd928ff2050f42e3aef1551a4aa1ea4a9e84a22897cf4286ab0737d1b3f4ca0d59ee5d43584df4950b15)
(k 0x1aa9f0858aa5e236cb285fe933bc0fb8db2cd649542838ff77a947784bcd68f2848332936499153bd0ab50b2358da3290210a6377936d1))
(b 82
(k 0x1aced27ca141cff2e4df086922b727d3664962d734465847b24b120a9b2ddae579a224e87bf4d148c86ba431c754aef)
(k 0xb0b5cb922a688d6529feaf1aedf1366f8ee549ae0eee952828a946a93658b5ca94fbbc6b9928387fa7ca52a421b513fcb54f98dde8a840d156ba6c83284155363f8ba41ad56e91))))
(b 90
(b 162
(b 121
(k 0x32503110b940c752936c40a227ea4a16e3517455649b7450c97e9f2384e545d23869867f9b76914211a775a87e9dd5a5295351)
(b 111
(k 0x59c9b2a4b71116b9faa2a4a8686a5b92b812347d2228795295a5ea2a365b93f45d0f0c96bade1a7fda443d29858ee21f2582a268d827dc687d2ce14161b51)
(k 0x1a6c343ca92dc28e81474c654887cf511474a8aa5695c89e9371142d295bb5c6b8a28295a6797243d52d1)))
(b 226
(b 112
(b 141
(k 0x16b3d44425f0bb6a9a8a99a8d8e52165aa472f3352b9e9bf034d48d8fe4d8ed3849b3959216a6697e170d)
(k 0x10f569725492650bb4cb34c26d925099e6fb143ce1e709427f99a385254ae2221ee333cd332e0619aed38ce543cc53861ab5))
(b 147
(k 0xb93fbb443566818569fe2ad711576a1e7092343d0d6bad44bc7f18d565993e5095ac5)
(b 127
(k 0x8a8feb323ca12a4369668895a9290a54a94c32e42a57210352b05ae75b4488a06a68a9869f20cb2aa9c8d444f9435250d4251e41d0c63da562ab5)
(k 0x10354a3e95966d730cad081ae5ae50992c51724a899c35274bd2b6bad43461a819233b4e53449ea061e84a5592ad78a867a5449cb38a9f254b5e22a7))))
(b 170
(k 0x8aad4d7444b9494c50c5408fe5a9a6b715d5d46d539865cac288a4a055254663ec556a4096ecd)
(b 194
(b 184
(k 0x5ac94df3141d107859368d9029294a6fa5446dfe8796a979be4082559a5137c816ba9c70a4a69996879fe0df7fa1755435aeb7)
(k 0x35c8141c7fa0a87aa2a70d736adab7494414df6bbe42a4d166c3503))
(k 0xd135cb5574172c51fcb526ea2df41c4a87e82966548a260986a732ab71ae87a0e8f98a93ada24aa747cb74368b11)))))
(b 82
(b 102
(k 0xcd25e5294266bfcf948c83a2ad125e7c966354b78a9fed70a15b9fe19aed2acff0f4e3529a220daefd1053fcb730d4a20ab320d1d2dccb6b8e34749f2cda2ef)
(k 0x35d2ab104aabcfe429ae6f859c3cd72dddecf087c555e6ba3a66836aacb77e9c60fe519663d1e46d2dddec90555b9fe9490a778b12cc852acb76b8369beab3f4ef124552158aa1))
(b 162
(b 102
(b 111
(b 58
(k 0x5289a8528c6525487a2292a367f96e46a1a65da45761682aaa89a36468638699751)
(k 0x828c68516e4291a909a418cca3491e549465b85bb4ccf23c19526cb384f215c9f1ec6f1a4a915e709964d98d0a13))
(k 0x32cd31fe5ba0a31a46a520a4750f58952599862945171b443189523c8358996549fe11e35a7d6ed7))
(k 0x42d0db4a3a85))
(b 34
k0
(b 121
k0
(b 194
(k 0x115839aa952b46d2cc43d9a8392a92a86a8a460cb7fb3438e2a7fa1a7914b69962955a85aa547933ce341ce5688545f2aeb350746d252dc5b8fe41936635754950a0beb54ac55aea7)
(k 0x2548d83fa946d27cd11157693d5a9a28d26d9a42888a3692ad4ed4a92f2548ac449b1dc8d115b4c6daea7)))))))))
(b 56
(b 82
(b 121
(k 0x4f9568d2c4af0a51e5563690a2aa849b1c609273129a89b48291a4f93679285562a90ac9)
(b 141
(b 102
(k 0x9f1f277c9cfd3042233d475966098c27d7660c1448545659e6b70a123d82649aa5b9c62ccc12ac835887f942bb4f513304cd3f59715)
(k 0x11aa133ca32ac94966c926c4f99a3f8923687ab104d9453e508c68a9926faec09f1143536508648f50d1b556b7))
(b 101
(k 0x1d66a9c65caeccd3243349e7fa84638c91fcb71b4552e61e74b3c24ecb359da838c13b4e332d4241cc13acc9354a166887b4cc33351d3ece133cab38ddea7)
(k 0x64ae4a71272dd4ecb0b750962649072dcfd5391d0c94f94e5dc550d3f453adcfeed))))
(b 122
(b 102
(k 0x27c3853e0ee9f20c6f18d9e52d62b547c234a2368e63b8c64590637962499822348b454d2a510f8885564e71a1f217caa27ea0608b5a9a48d16427d5a5a9e440d5a194a55a83bb558258a162ad7)
(k 0x2e4a16baec5536c9f06ba7d1f4d9423d96e79162a329436d8222ac11e526519360ad285b6c128c5194286ac428a6dae28d8a52a14296b52861a1af15144b50650a10d5ba8420b43868f6a2ad4f28d))
(b 114
(b 102
(b 70
(k 0x4794a6b13cfb3b4e50d6828c69305a9bcb1478a598ca50b50549992d7)
(k 0x445ae77a7c6f0a4358fe0a311484f36b83194a82884b7499b42286b87f1527c4b15cb1414ef09b6b98c420a5839de88b5ca285))
(k 0xcb37c451b449863145554356a8ebbc0d2d74da4249942b7077c853e57852bbd513a4a285))
(b 162
(k 0x16919669865a1eb749c6352aa20799396f2114a4d91e499a42950a879f28696e210ff709c66799622c8d2949f23c771be1e515a8690846323485a228e94451581484d210adcb36ba9cc5)
(k 0x5b9823350f41c4350f66ad4e50c1ba9625ba3a79a06d725e0d2a528c32d6a8d27c6d26c8b6695d4451546dae42bf54e51)))))
(b 90
(b 184
(b 102
(k 0xdfb4ad4cb2dca89dc5a80265d6931d7927cfd61c136095237994590c16889b305793f5ae65d253f48d99a6fa1a1a9ca92da56a5111b698fe5292672846cb781da4c7304a56b9a269)
(k 0x31d5a2ab5c445ae8399ab52224f92a519351a56e609fca50f216a95294a2248aa348289e47f24c695bb247f8df2dd075a99a6382e6d31131c5a5112a87ab7335516b9a29b))
(b 214
(k 0x2d5af272a4a526c12a7f76881a1ac96bb7c4be4e799fa86a4a54986a709b879ae2d4d7869fac721e2a4a5869f29298622ef942d3d28e829530d46d6aef)
(b 226
(b 112
(k 0xfedf29d251a4093879e72f46e06a29de9a864b7d4346d0b24cab86b5c1af2343e0677a22a290f42e4a9a8792165393651136691de1ab5)
(b 103
(k 0x22e1ad7294a28b23692a6394e819e677bfcc3)
(k 0x13e52c44ef494435de6692a97a4a85ad44991738d6a1bf0d25e95c45ae6324a26ca71fe9335c422e859e5ea726cd240d1b37d113bcc3494a2196ff42d0344488a0679b5cc727)))
(k 0x1fc5ba2223aff1dd0f155df271ae2d4ff345de222d73b56ec9125c08ca7fa3a869fa2c8659ae3b91eb52a4c3294d2a7))))
(b 114
(b 92
(k 0x12129c258fe12cb73056a6b9a25908dade0688835ade1a1af0d3b4f9a89a21bd2f31cdf1f67718e6fb645296a3b97a3d936589a31b4462a51)
(b 84
(k 0x932a4df27cc1052d461a889be8a98e51052c6d5e3bcc74d9a4b304988a59359823d8ee378da1e852328b534488a3a0ee8f26e2ad72887fa3c7f2bc9b32c28a9451dae5287eb5ca58dc54d2a7)
(b 70
(k 0x22ca53446b0a9418c635a2a931fe829525b8c62d46d2a47f6b865394096652d4aa3fb5e2a8f)
(k 0x35cc1284771acd122c29169888418ee4db5cd10ee7f22e2a510fe236779fa88cf51d6b835c5a549649b604c154429499a26d))))
(b 122
(b 111
(k 0x27c6311e3c9694d435d1e499be70c54a932a9c5d2c49b04fc2c9b2c58249551485054750d0328fc691adae3b96270c554e8502ba9cf20eea92c5352949b2dca21aea726c3661eb12e4d295)
(b 141
(k 0xc64a9725b9e49b1b4b128c6906db055a5193e52936304592cc511a56285031d9d21604a51a49b9289f2849b24ca5254b11a62aa7)
(k 0x630798a9daa72dc9b1a4b10d53fd8124c6d2549b5396651942a5)))
(b 162
(b 102
(b 58
(k 0xd71a471b4435e1686d456921ea88b4c2e4aaaa5288b3a8eaea0caa527c8f2c4cb26ca33868ab5)
(b 34
(k 0x2d4932142ddae9e9f68694a7fda4d10835882ca8d6a2ad4b21)
(k 0x3caaa5590a0f0b53d87a228da2a92a2d51b35cb23449349c6badc573cc8412d4a68a3a26c5923c952150d28e93aa24a953554756a69)))
(k 0x16b272dcf221))
(k 0x10a369074a9be5296e7e9454546d214951078a936d14ccdf1254bccd8a9be81aa2b50c18d96e81a7a8e9e6a8b5c669364a9da2cecd5aa4a688b12948f214772549b6bbf54e51))))))),
(b 171
(b 96
(b 162
(k 0x1974d1aa6f94e7ad548594e7ad742974f49de7191137aa4f2915d79aaa6fc850913e618a72bdaa8794a669a67584657b4b2e4c314ea9425c227c2f4af4093e669ea7529c53aa59745)
(b 122
(k 0xeb1122287a1a8c8a171a560d97ae558149ce381cb4396967c9e63a8e38c87aa8b0f3649f88da471a0a8195321)
(b 178
(k 0x10720d84df10d4b535729b2aea5440cf5729b29099674d3425369585eb11)
(b 186
(b 82
(k 0x27e0a65a9cdf2f451dbeb9065b554e669c27a9bebf14b74a2275a0a7a99a6c9beaf)
(k 0x913345f89f2fd2311184712f45a622c0a42952bc186795f99a578c32bcd932c32cd65f95ea9208e228ac3334cb3ad0f29432d52aeabca2a7))
(b 194
(b 82
(k 0x38d3e6994aa72ec749ea5299620b0771abcb9105a19d2938cd445eabf0b97a99a9097a57a1a7c92e70a1edf)
(b 102
(k 0xcb5db54df3350334cab38cd9294265a682a8a21eb4b4ccb514a2aea4266abc1ad3e658c2499c638a42c3)
(k 0x1eb692bd5d335215d4e910f5d996709b23c99a1456f9b2f548a4311087c45ea719f2909d295)))
(k 0x2fe5b0305ca8a66bd5be6a9a6659b3113e43a60686a6a4bd1b5854d37d35908cb0b96f9c26c8af27ca76592b6948622bb))))))
(b 86
(b 178
(k 0x3256e61bd4df25e7a9c229adf42c4151e4996e4d93f2f72996bf)
(b 186
(b 117
(k 0x4b94e8195641b54f515579b7ca5152e104bbad4e6695281a4e709eacb10b51cf56197ae3)
(k 0x18ed332cd525cbd3243354a699521b2f534cab384e311b74a22cb61a9c3344f5d66c902cb484d5538e3649beb7))
(b 122
(k 0x1037ab0c142f581a56909c6d32f43d606619d66aa167093e71afca5)
(k 0x549668da5e71a9cd532cab254df1e6819ea538df3ad4f3e622939c6bf1c6799d27ca2a1d29e92a4fda6066f8b746c8dafcdf2a64213ef51366c942b4926cb2fcbd2a4e137e22bb))))
(b 101
(b 143
(k 0x9159b349f46cc141cb7009b4541d7518de75538d694850d3e65281828b0c633342062266add2130632a7097a0f295395e04d65a9caf27e22bb)
(b 153
(k 0x2365e891c6d5ebb1a626aaea4ec3839ea64a5f2920e5792a5b891abcc340891c6c28a5ec32dd4f19186c7)
(k 0x206cd3a4ef0ea69a069681b653d1502ef0409d5d253aec8d65c44444c16683059a88a5d0204ba04c6cb30d27324d35398f193d4182f530d7e499a65e91e2828146d1129d92e1)))
(b 186
(b 102
(k 0x3243a52b40daa6fafd0f42c4ba5e64b8c3bd5e61b4c77b8469b6431a4e709c66c8a2b556e9aa2acb)
(k 0xdf444c11b479254b70c15f95a4fa5681b1c2dd2e4a93e429666f9568132437e2e698a970a16669966c9c60cb41b54e33656e91))
(b 162
(k 0x49c49d7e8ba1ed5424b93acd328aaa8a2ade4230ad284889b24eae114e102e908194a9daacb)
(b 178
(k 0x4bd073344bd5a384a1afcb949dbe69b94d9)
(b 122
(k 0x1ca87c552b4b4bf3e44b5e682a56a28eb2903ac558279c8511090cedcb03)
(b 194
(b 153
(k 0x176af30cc90a2a0aaea82c383a36a7)
(k 0x79abd170af74cbc14e61749029a92288b2cb70c360992e10408e4614b54ed910f29c9f2459a70853a2ac143d035fb941174bd83435f92e70a1655a06879b2df))
(k 0xa74351537cf93cc1c97e968eb1138c96883c54b7394f93a6826f81ce1cb73ccc9192e990827ae98dda4df8183aa7cb74d52d3249140e22bb)))))))))
(b 181
(b 96
(b 202
(b 143
(k 0x9f29c8f25ccb24c9b29412ef75298ebd2acdf049a9d191fd9e40936af33410ed525c937b84d5cb2538d1325ccf5781ad9317c6c20abc57a5d2f5399ab1)
(b 147
(k 0x2f457a5ecf23c9f42ce5334212e5404f79a9360c757bdd2f8c8e58591ebf)
(b 135
(b 107
(k 0x11b3a8fa30ac48d42c9b4645b5ee28936a191a1f8fe84820a228544c979aa16810fda1a6479a3e9a8931bdeea7)
(k 0x29d2685bdc9b1dce508324d4e549cabb2ac515437b90145e329aa5e728f31ac9b404f985afc46d0e80886858a68b93e4499a5488142d5b214a772ac42166b7b92e97a02bd))
(k 0x5ea3281846c455e92a3686850e029369812f1140af4832a47729c152a72068aaf65bac9a80828d81cd50b14ee95fb94206db2c4a742dca28b174648d97a57c45033952f75a26cd))))
(b 103
(b 122
(b 190
(k 0x232f7354e536d35)
(b 226
(k 0x1ac6d29c83234771f4752243d5de5910b11cda44892bbcb26c86abbccf37cf53a90b464f53e8e49a89ab661a94a5a3a9b6778fa859fa7c9e6334d937dea51)
(k 0x1434950bcac44f94353525b2940cfd50519)))
(b 162
(k 0xd310985a3248b5485b7cf5)
(b 102
(k 0x5fb94365626a86e5197e69c64971c47bbf5211d66f9ee222eb354f737db27eaece9)
(k 0x3a4fd0425ca9b2e522950e51367a8e585a44cb5f932578af3ccf53ace142cf727cdf5dc941d66fa45095f932579aa949fa3acd537d7711))))
(b 94
(k 0xd55db64eb394d32acad2e43955acd37c222d9424cd7a9fa1ab113f4f34d4e940c810b66aca52138d4eaf)
(b 85
(b 115
(k 0x3dd8ed538ccf394df3acd91be6c9115c5414d4c73f5291b309a581ee956aac4df3ac7fae9d281)
(k 0x5fb3c358894d9ea8b91e67b7ce3384b108153b6452d36061358b2a756a125590b3949332c44a6c3ba9665a0d7e2048924ce50849dc8e394934084344d2d62d5))
(b 76
(b 220
(k 0x4d86fa6ccd394d363a4238a12ad03dd26816a9ca66ac4a5125779fa94a12889be3c87f2958ebd12544562849de0821ca22b15b4fd252f50e584cd437e22949fb19408f34b5351e690903193d58eaf)
(b 211
(k 0x28735464e9504fd40d29057ac50b6a9ee729be7a857ac4c76cc9415958aecdf3564a7cc2415ed5364e55d9be15ed32f49f6558e162d527ccf3ace537c465de84a223653e74af50345)
(k 0x9bb4b1cbb2946c98e66a121b6a51fc9b40af483976728f2889de0debf33cd96399aaf)))
(k 0xcd3e45ce111c8115cd341a1265b54205629b294df106729626c8fe37cd926a949de88a128cb54de0b142b54c732cdf4fabcb908e4186aabc83295024482155e419c2d539471b64e937d3ebd))))))
(b 143
(b 123
(k 0xeabb21212cbd9c9fa43a049109baedee3f9229f0994d86e57d0e47a9c1bdea0daa738c7f4392a51abc4e5327993648a2a3a9eacd)
(k 0x2641d4992055ecf224c12dc91111758fe5784f3dd1f44c7f38d62222f76d9eabb043b3c7f41ce325d0619ef30cfa5c64fd2ec9136c9910ee3498e317c87579eaa7))
(b 159
(b 186
(k 0x46cd32a4bf0bf4bca74995e7ba36cf38cbd17e7b92241ad695a36578e9144b7234934bd1553b344bd0257a2e44922c9)
(b 202
(k 0x9794e930a731d072fd268d95222e9357b3cbd0de17edb5e9a680952cb0bd2b52e3f92220d175052f5397ecd14e668fa45d5ec9)
(k 0x31d41454e90c7809d29aab296c0c5f9022bd412fc891d4db34cc95d9414bcaf63c445a5ee20485244a74f6220db3ab2d2f3254145e4aef)))
(k 0x8994e15f2546dc65e93e7a896679367bb241668f3dd9289b34cb2a4d3))))
(b 143
(b 102
(b 67
(b 82
(k 0x55d754555475942cb4e52110d64a0e67922f70417b95e83a36e3)
(k 0x18563813f5570a5d652758944144da499c64e92a468ca4899b5d09188d146195e574e38da4e62413d0eb17b99b692ae64a8a444b72bd263259a12aeb38c550c9799d66144d63391c65799321))
(b 85
(k 0x2c45b38c7f10cc11c6730617b9a648902a104b2cdeec906d7b88171982af)
(k 0xc92bcc12349f1ee169868d8e664c9c142f75899a49c1464861b24831ccde4f8cf38cf504b1ac9ac95894420d628d8e604165bccf73ad26b7)))
(b 82
(b 123
(k 0x38c435661e92a4886d415274e491af90a07b3957527245b6f7)
(k 0x82a5ceb5ebdcb3304911065b818dee4157b3cf51c69292a5790665982244f366a22196c121cb71cd0741454e2697a3e93a86bd2bdeea1))
(k 0x2bec941cdb7ba54b70a1184ea468615b8620c250bdd9a2892e4facc3692ac10c93d59a8892a91)))
(b 159
(b 127
(b 167
(k 0x29c751477ea6eaaaa6a6c9ca944c9794e89857af5534bccb409135d0a756a368ba5693aa632e273917e5098e608a14899244831a349724c83224852454f45)
(b 185
(k 0x839ea5a95c9c2d725a3a86a6d1444d5e65a5739)
(k 0x2053965a9c11ab765d1c51d220839ca9c5094e74a2681245971112b57d1b50d968194514253b040c6a16199291a3bf4193032f64eaea720896497f03284811424092695a36c1575d32f)))
(b 125
(b 82
(k 0x11b1cc1cc631ace325d4ec320c208c64a90eaf0824e90abd027c4d07439a68a87e071d2c8ea71ccf507e9734cc6a1)
(k 0x1429524446c43abc9b20cd32fcde16343abc63224835896ea7036a1d4e5f92ac1))
(b 133
(k 0x123504a740430cefb58a9d160e0a161d1e36fd0e6043a454f69305265a4c72b5429596f2f)
(b 129
(k 0x3dc8717ea90c6538fd7ba36c918e409567185fbf52f4891293102bd9625998ea2946af)
(k 0x83a840e68150a5e56912632c4b48a240962578a14acaf4bc24523958e7692b4c6a7097afe4a0aeaf4ef31bf4af2cd412fd0244897abe4d1277ea469798d4ec9)))))
(b 153
(b 167
(b 123
(k 0xa70c6519225994f2f0c651d454f44b4090efd08d21c85539460c68712d2b41483408eaaf)
(k 0x4692a6321c9357a9cdb27489244b714e0414f502631d55e44922598ae4f90e51b3cbf2b4e10515fa6314ccb07393a4c36902af5395a2d248a5e82a42639126350b0c0c6816598ebd))
(b 119
(k 0x813bc932549f2bc1454ebbcc649982093a2a42ef41caf5395b13049afd2263a420fd928e64eaa6633d502589822a6fd1acaf24d4f05)
(k 0x101051a445b5f88716d5e4fc8c4b10350a8e67880cf4af64a4ea997a70c1513)))
(k 0x30c48848984f3224c129cf56697a828638fb6525c7329deebf2b51308f44e72a38a31f48f030acdde53b36560c6817bb24d3))))))⟩,
⟨(b 202
(b 96
(b 82
(b 141
(k 0x539ee5098a3f9c67394ac30d6559164d94a50afccd20e7ba3e8d9b27d99a89a1e0e2752ac5917e16b131c948932863a419e672a1e37c4f41cbf18e16b9)
(b 119
(k 0x1429180ae497294b139c142bf85becc508ec1572579f65894ee30a12ca52394a13355e588bf2e4b1859b20bfc6972cd0872e44fa3c863b07)
(b 86
(k 0x5ea84ab34cc537c9729c6c8827b942718b2bf)
(b 75
(k 0x10752af4d320e5298a7d92eaf42ccd1ce8399ab1)
(k 0x2f4bf2ecd137ce53345f94271a26b11c687a268eae41ad7655852c94df5f94e2e2294a459588e33eca144cd33b450b155e1431d244ed3ece343d7343)))))
(b 122
(b 181
(k 0x1015a926d71aeb9334a52f4af0bf499be6694a5797b2f)
(k 0xbf2d4bd2a4c51645e9165ca1c8da425ea26829f683aae4b20e90a5e50a167d97227693a0eb54746b20dae6f05fb0d225aa0e3991d24459284bf20293a0eb53ddae5ea4c2e50e6ba16699f6cd))
(b 90
(k 0x2d49543cb930c18dae2b26f5c95262986df2160a8c6979860ee165727d83d2687afc1872583a1ecd)
(b 114
(k 0x5cb7c58a1e49a54bf20282a0e3ee1f43484499ce65a42589cc7da360e2951d4691b49914525838f70552f87d641c4154a9255f9be1f66f2a44b2c54e89)
(b 74
(k 0xb105a8556254a54df0df5ca64cd0699edc666835e0e93335861bd2141ccd43d055f8d72fc7f47c1cca23d9266d18639b3562a7)
(k 0x1694cccd10f5c88999b5950d0f57956619ae0f736ac4df4496a043a249571ad48f294cd25c1eed74999ac30db6b99a438b6459965a81cea6d73edc6b153984bf))))))
(b 86
(b 102
(b 109
(b 72
(k 0x9312c8700acf4b2259c6c70a4450c9438ae22984324f743952710f71f90681)
(k 0x831cc8b3245a9065590a35cd942ccb229fc0ee40954959e8d6228ae39afc2b9066c9f64850e35a363b50142ccb21d2ae30734092a4285a1b2e33b4aaa1))
(b 117
(k 0x21c5950e9e9f697c3c6310e3b9563292a358abad30b41db217ce33cd2f8d9bd052841de7a859c68d9e6930a121cd9485c6879ee14287558ca81)
(k 0x23e36c929408171c1d42d30c921dc61c70b698de38c9365952bb12650a4237a1e20285b5c99a168732dc6b510b4cce341d2137952244e332cd341cfb4991d38d0b47cfb39d02c3)))
(b 117
(k 0x1f618aa406caa52eab389026f9b43661e4a92e4d94a7190738d4265aec4a94a16a50c2d1f41d1b2e8471646d4981513c973ee1e91)
(b 122
(k 0x176a114259b54d72149b14abd3641c6a16c9ae3990ab137cc530c90a266ba0a838aa858d92ed624be1eb5)
(b 147
(k 0x30d5654b5cd52ec1dc8755ad45a9da1568162976a1)
(b 157
(k 0x23a971521ca8b58922d50955894a4baec489332c52ab5)
(k 0x142bb26676a16b51765a92e50ac438c974a8e64298a459ca6592283840accab245ae35cb11624b98a17ae3315692c4c22aa05420b171922954c56af7))))))
(b 76
(b 206
(b 90
(k 0x1765ab9ca118adf0955494a87afc205426096a5f986cd)
(k 0x1a6a15996a7392e6f9564a9845f94a58966428da4d9865588395eb32acdf2fd42811a41b4592055e6f97e142591847325c19204a543d2abb))
(b 216
(b 90
(k 0x5fb04a15650f204df30ccd2668799ab51be66a1e85ab2b3)
(k 0x25c1cf0e30a3625d424a5566ba055902957aa13250f2acc26b8e2992d4508da20ea12d50b309f66fab26b8e21eacc5293290ab2209be38836abc8b39cdf59887d650142c50a37291c52abb))
(b 114
(k 0x11f2bcfb44d0b0976c90252942bf37c509665296d9493209991a56b307)
(b 82
(k 0x948c295252c397eaf0973055e4a9625fa8420ed71b542ab14a649ae8e90b4751f154df44d42b3)
(k 0x50b54710af4ba14950d5294c9314ab304c31a662a84d730a64511ce288af324b504ce6a948760ea130accbf)))))
(b 66
(b 226
(b 179
(k 0x48ae4bb2c4af0b5284b96395e4b922951ae48aac4a55e74a642bda6659f6718a112949cbec322c30d8ee347c7bac5aea7)
(k 0xbd2c42ed2a4893255861b5cc9284e353c6cdf0af21eb27d99a42962639825a847d9b593248738d4353922558af38cb55c8b52c5af0f))
(b 206
(b 102
(k 0x15f0f20a83a1e4ad0c16307508cb3b4b1899ca7d9cc839f6829cec30b185a0aab94a8799265b5c47dda949ae47e169394335c9721e1e254af20c8723ced186a512b41ac60ecd)
(b 92
(k 0x4942c58e57c4c20d8f0b1026395f0f17a58a1e2bc97285024895707)
(k 0x174e737cbb2bccd0c357907414af47ccd50b042cd2e648e32ec838c689a0ac150a041ae409b5be34aac20ad32ccb51055cb7c47b3542879ce1dacd35cc32d50552873ccd0b4148b43d5691)))
(b 102
(k 0x972c47b22cb508183a849ea3e829f683d0c34d426692a719967d9cc25d338387dc8cf73cc8787d644cd2a669f6265333049318d052c4512060ec3)
(b 92
(k 0xe343d76af31c914cccb30cb9334ab20e9999a4ca847ba5285a3663ac443d0758926b5)
(k 0x2ec972e4c10aa9e97680a0aa1041d8e551b4cd50a44b51c437c81509ca73aac335925d8bb3255e6f860d6c9737cb95095699)))))
(b 56
(b 216
(b 102
(b 82
(k 0x2842fd426499a43d0d0b090b8e0a8d8d12960e73107829627d97e246a1719cec31018da8216260e1e1683a429190b20cc140652d7)
(k 0x11e6f264358de4caec9321c22cd20fd262bcb143d0ec712e0a2b11bd1e459266593220e7350cc943860c050f23c87bcc47a0f291266096294c2dae71))
(k 0x22c1c673508d73dd2e0e3a3116648fe208f5560e6a1294974f529485768110f649426d9595da64b5))
(b 74
k0
(b 206
(k 0x2cea10bf5d8b138d0541ca543d8e32a9d1d2ac4b8414d742b0542529925f87a0f56d5585092f75295215d985129909076d0c12960e87a268fdd54e81)
(k 0x510e75890a5788b3246d55a0474ab294a64b513d485023a61e6388fac4c332ce385ab2a7))))
(k 0xb551c77364a22ca54638b234aeca12ccab1765596654942458932d49b18ca963841572d739ced43ccb6f9293ed2f47d1d0df2e9524d9270b43d7e14aa12d4bf2e59a91))))))
(b 226
(b 181
(b 122
(k 0x2d435e36bf50c83354cd2f4a52e4af37c14f2126d0b5f94a669732704ec84fb1757e11b3de7abf2d4df44aa438e46e7)
(k 0x13d3dcdf39c2757e579325c9cf2511b5752790a9c49dee5f9bea08a2504b973a5439cb998a8214654cc4ab504bb304b94a94e1da9aa8291a033d2e50b3ee4a91044a1c9992a42579ee0c3414d5ce81))
(b 179
(b 192
(k 0x1af6332d1f3b4fb0bf61cacf7050a257e579f6282a72c4bd2bcb92758ee3)
(k 0x2e6527697e25298972912ac8131daf273dce33c449d6a57996549622fcb135c2c5c6c732e6a24ed71aee337cb594c6cfb))
(k 0x27b350c56c9c7291317b89123d4938c6bc94ed32c1866a9294e4098f3d1ae5a956718186e2b3a9d96a5ca6360cb53a4a40956894a46c91e549da62982c790c04fb)))
(b 190
(b 122
(b 96
(k 0x76bcd5551caf4bc23e025c90e52a0e6295e49ddab510549ced5f82cc1ced62bdc2158aa9a3643a1e7fa4e3de0ae30e39494a5f9a66b9da99a029da1e0c53387a811c45920d3b43e8f1d)
(b 86
(k 0xe32a4bb038d0ed953ac4a5354bd1528e9eea5a0a50853c15c693afc38cb2839ae939da8ead4c5)
(k 0x2a416b2982952951e44d0f782a028786ba1c6bc146b43c9a8ea9cc5050c14bb2950a1c8f20ed5a8e52a8e8c1215461830543c829c687962548e54f41)))
(b 114
(b 86
(k 0x2c507294c92d4d332d1b37c549b233942a09c665afc2fe1e769066996a49d057188da1d96a7)
(b 206
(k 0x1055fa4a6fa0437d5e17e529d4b5164b149c874960e95107409be929e2a7)
(b 96
(k 0x1030743ccb37c73494f710fc39ee94bc425471bfaa6419964c8af2fcf737cdb59)
(k 0x20ebf3dd2510f41cfb579be5f8789cb873a43b60f59405294adf44a50221f59105aca52754a89a41c953dd2f23c692045660a4c934591c54f55))))
(b 82
(k 0x83d04993142fd56751d28ea1e9d0e341d0f5fa245d439839be5598a3348da0a49d0583a9cc537eaa18b072fc9735ccd37cea2acaf41c50d7e6f96126505314a52be0f1d4eca4f7)
(k 0x92aac9941cc1554cd0368850e8e952aaa4e202bf41ced2c4cb4ea9c4c85fdd483a366693254a74b132d4f29))))
(b 214
(b 114
(k 0x4bd1f03acbd31c3c6ce74f541037d0f3597c3d0529d131be738a3afa9d38c4aa9672d563729252399e2ac89ec3d0b3c6821db135652f4a53b25)
(b 194
(b 82
(k 0x49dbf1d42d330d76197e529c65895e62c6cf133473a162fcd7829c74111b49d426290b5f9c6739227520a25f27414b90afa3c4d5617f1b414c52bce744cf13363a1ced74bdc69d)
(b 90
(k 0x39c929ce1555cb5ce732cc51d5be6d584cd0a146e16929ce89a5412b271b4cdaaa26719cea7)
(k 0x10b5fa54992747389a858b5134df2fd1f38cf139ccdaa91d42ce34153aa705f9d4cd1b5822e53a093c2e36d71626f97e66a74e744d4e71)))
(k 0x5849d1b4bf17e26a9c274df5861692a028987543c2fe1689a763a9ea055921e53a4a474e7254a73368291)))
(b 122
(k 0x87b038d4d451d3343d3b1d1a57d066b6d3a92d25614c53d30424f0b44e6a51d0b4cc898e85cc750b4be1f41)
(k 0x1db354749d3ed0544ca7076cce0e879f72519a929554954e9e97e44d248795e8d8b27391f085c9c7331145592651b4a94e13298df4255da2a6752261e829cb593064abb)))))),
(b 226
(b 182
(b 141
(b 94
(k 0x152f54f8fe40ae429c594f8ee409ee6faecab)
(b 82
(k 0x3153693ae4a718c752ac3647549c3f4f9569587d98deeb1)
(b 114
(k 0x1643aa7c6d31cd312c3d4b2529ee4898c9b1352c89636a9c1dd4e5c91e699a47f09b639621b2b11fd3e54892a94b52a49b23d4e51)
(b 122
(k 0x5187a6c9f3d414536b92941d5220979e50da598c245ea751c885c945b3550d0ef70a166a90b86d2ca2b5)
(k 0x1475a952ef0fd58936418fe47944ff2241eaa949c9b5c9a63f8c65592f49d0b27c4a68a978eaf51fa1f87a42cfd1c8b23498d6a91)))))
(b 181
(b 162
(k 0x24f4742d1f12f7da4ea3ab61eacb49cc58fd1425f27ae8ee62885b4deb25)
(b 127
(k 0x2c529264bd3f4b92d43a9aac70f50cd6a339be3f93691)
(k 0x2d4c729caf16a0d95d94e56944391a479244c7a5a548f8f550cfd244c7a29be33d553d51f37cc59a8cf2ecad314bd2c4a992bec0f56794576639224f98ab9)))
(b 171
(b 165
(k 0x2aa913bcbb3f48158c3be3e9799a7ed1c4a5966298e5d96b354ad03)
(k 0xaacbc9b20665bec953bc32df67092a66952a70a2bed765c8cb284953ed0225ecb77ba46685ab4d4740572538b5204c52ecc79788156d5529df735))
(k 0x42d1734d2f19a7097267c9c1bf4b3352263ace77bd4172f591a523d58e047a5b7d413ed027e8d348d1f3d5dec51de58972132ad3ada66aa2e102b12e59e2ecb517291204ef7a98ad1))))
(b 180
(b 162
(k 0xad2bc32d4eb53a451e1e5aac4216d7919a65898c4dd6a689aea9085ad5ae5d94e5898674c9c545fa939965791f74962c5)
(b 122
(k 0xad53c3c631b67ba1692b5c7084dab4b98794aa938c0fd42d6a636b9fe37e1e71c9c5a9425c9227b92b2d4f74d894ad4b948ce52bd1b6d9c6c5)
(k 0x16a913dcdf2ec37cc3489768d9fa6d314335225d963251257b8b537d228d9fa93a5492a466f9524c9fa8da4e7fa9c2e50f6fa4a72a367b8c649cbb6b8df3dd8a81)))
(b 192
(b 181
(k 0x8b9c27bd643ee2f4152431e930b0b93955e66a0297923030c542d8e589023fbcc18a9b7ba46a08a7a8941939ea15ac71454128263aa48149e16ef)
(b 174
(k 0x28a9cb53f4d749c918da50a3e93aecc5066ad5ea91)
(k 0x7ab44c52c5273ec8fa6e91c0445dea93a3e80bf41656338dde9198e799fa659ee16af70f738e9693b1cbb0fb58897d749317d6a9399655972ef265af0b)))
(k 0x8bb7cf7205611ee85a2e8db1c2e4c77f9ae5799a18f457e9ea4aa168794e3fc29dfe62ab2729a31b7cca4a68513e499244df3ce527ba925dc0cef))))
(b 214
(b 162
(b 180
(k 0x2d54ed327cb1a5a0ad149c51d056995265a4e6f9c30f08158a4e569226f95654894a0b0b2c4a92ab275ab5ca09ae6391e7e8d226c7123d22c5)
(b 192
(b 206
(k 0x4da2f0f41443da6709c61c6a3d2daf0b)
(b 216
(k 0x82ca4f73851b1299791e65b2293c04a598e25f0f415274dd4b13763a4e5db5f0e91871c155d4dc38d376ba1e8bd2e530b)
(k 0x80c7d1352c6b9ee659565aa470b10b63ab2949ea53885a7c8f2e60a2058b0f)))
(k 0x18a8fa2647e0a1534f62c914ad132ab052267aa92c547e1f4505ab5e168ba3689a4e5948162be55d)))
(b 122
(b 180
(b 141
(k 0x415276f848a05364fae4939b64d871629c6ad1b62169f1ec8f1dcc51f49b828920e4070713640e8598c9b9385f1c4831dc9b234364be42d72528ee4d98e96b5)
(k 0x45d27404e310544ccda194e1a6a1334ad1de9611acd3554b93bb419aada591a82854b6d724dc3ca58f237d724d95ac5))
(b 174
(k 0x49cad3343364b0f0a16796a56a5e6c9be93bb457897c8d4237d72899a679a4ac514b669be0ea7918c514d9265d882cbc8b20adf49d7226a7524e799eea68e392d2d6ad7)
(k 0xd79bc1442dda1552860ab5405ae20a9b29ca949e1e62c94fd226668cd878a5ad4b9594106592e481146867be35af1d50535)))
(b 170
(k 0x6bc74af2545d54230ebb5d5aeb0a8a1af4b29c95204c586bdcb91724ca1a6b92a5a857a34831fc2c858bb4d78e9e6a29447130d4e04db5e3a86ac4bd2e502cd)
(b 114
(k 0x43cf946cf744cd750414ef76b9427c9731d51435ca1255ef0d4a42be265c9be508a5a5587284d737e060d94aabca135e1b25)
(b 194
(k 0xb96295e669b4669ae10d5ab34df4bcd746ca2a719a369f28e98a979e692a1e8da4462a36142af14b8ea1a65ae4c32f50f6f92a09f86b5d9a81)
(k 0x19af935cc5053be59a3c9ae5c92a713a5035641bf1d3e5727b98a87835dbeb93dcc546e1a798b5434c53e4f33b64a91))))))
(b 208
(b 162
(b 82
(b 121
(k 0xe9172559ee87a8e57a82aac44713f4db0915c942529fa1d2a15583fe3a3947d5f29)
(k 0x1aeff3f4db3d50f1d5254342c61e3184bd634b32e865ca0a555d2344af32cbb30cb97a8aa972d793c44aaa0e7187549d1d29cab2edae65893b0ccb2acbb2f482ae5fe3d5052932736ce92e61f29))
(b 70
(b 102
(k 0x43ce32accb2a423af538da265abc23b07a3a4e709c68690749e527e91eb5)
(k 0x58b44b538ce135ccb37caf16a88afa659faf549c316b286a4e2c883b6e821eb0f35cff32d27506520ee93a6c0fd295a98a61bd48d889fa91))
(b 58
(b 102
(k 0x13e5ab0cd538ca52c43d84fd2d0f58952d103fa963aa0936479fad708527e9657962cb)
(k 0x445eaaf2e4d732c104ea38a7c5911d87a1a7e82d4cda3bd4c549e226d861916f5334db948b236e82910af629724d9ae1d68d6064ea0818aff70a1e5cc75b6c7))
(b 46
(k 0xf74150d58420f473aeb27f8b31d3a4fd0c65498e3c98a93c448e8a938d0f5393e6587ac3c55488fa5dca416a918687912349e8e912bcc7888d74450d2a4751c4c51eafd31d010916d9ea53bfe3b81)
(k 0x474bb030c7511a59522a94aa73f47124e8e9b67ea1a928e291)))))
(b 182
(b 82
(k 0x19ad131cfd504186f54f850abcfb659c20af94b7d8a5d8aaba51d51c94bd572ff1492bd4e5e99e629765c98e7ec3c939ea6293663850b1c7f3d57215594a7d1d3f4ab3dd62d7)
(b 122
(k 0x3fc5a98ac092729d816baaa391d43edfe6297267a4e52c8d29c9f2e5ae51)
(b 114
(k 0x13ef50b9879fe68b020fec0a7dae5129c2e61e16aa76b9fe690af7a8fe6b8c668828b5c695554e99)
(k 0x3343d6aa919a2a744cb935c2864135d32a0bf4891729493637e4e3fa6a7e8555be75ad4d130cc51554f99666a1f293f5ea91))))
(b 170
(k 0x3361a5911d5d59a7ba04476367d820c74692059aa7082939b6c7)
(b 180
(k 0x52cbb3a4538a3c8cc543c385526b98a87893b34d7aa9454163b0234d6499)
(k 0xc3a0283853aecc7acadaa088799a83a26559c65aa82919a2184996ba9c3ee3682aaa87a261fe3ca3f2f295138398e92a049194ac2f3)))))
(b 182
(b 82
(b 141
(k 0x9b0a53bd4e50936bb31c1ad1a828c64588ea44cb4dae451d3e3561e4da563be3a6c8c6475eeb1)
(k 0x15ea12e4ef1a64f9ea2bd9e1eaab5c98ad14acf732c3bd364695e30cfb538aaca5eaff06aac4bd2bd2a6289aca5f615ea7668af2c4a741527315de116f51fd730f))
(b 94
(k 0xaacd419eaf5663afd314d71ea879a27f9ae9104129dae6f95e5c9a2bb)
(b 58
(b 102
(k 0x34e96ef33cf548c5a9965693eff3ec5d91d5a9fe419ee7e99694a92d70a1c75de939fa7f8d25da530f)
(k 0x6b8b7bd56a61a835942c1af0b3d5558ea4aef5e5294d44d49f5c83fa7dae675de2c5356052abb2247a8ad063aa936b5235ae7b8a19eb1d554f34951f4d61ec7))
(b 70
(k 0x8f319fe87bbc0d73bbbc7aa54cd1ac8f1656a1eadf23459334955ca4489083bbda26f94e65865a9cb92c47f6ba1ebb)
(k 0x20a9d871d5412b2aaa44790d75554eef3f41fe6b98e3a879fa2871d494fd0f55a98a7ca4aef48912384c55041e63b0f3bd551d492836c7525ca91a3a9fad763a5239)))))
(b 170
(b 206
k0
(b 164
k0
(b 192
(k 0xef38cc532c99334fb49c28f8d32ce31ca3a108e2349ee296b12ad024cb5c40a4eed)
(k 0xa77b90219f1330240b5d8e1ea9935c711a42c5ae65a9c589ae816682b6027aa1ed1354cb49ca59fe8fa929b8b940b5ddf1d))))
(b 162
(b 188
(b 181
(k 0x1c2c7a4d0d5f2c52742cdb61c8f8a7a4a5e93848e548129cdf526ab290ff409b68594f41)
(b 171
(k 0xf530d8150493ae4c51416d9eabb29694a4ea72f45ca929387accd2794899d0e8281)
(k 0x41c10289cdda6808bb2c4af334b52f4ad314b9839297ab4527101539627c9025c9ee0635dad4b12e45ca0616d7)))
(k 0x21ef75250b6050149c8282b49fa58ea489972585a0e163a5a930b61e1f293fd41))
(b 168
(k 0x29c384ed35d8ec0c74951a4991c65da86c08d248a6a4cc941724ae1cdf5d81af0bcad0d3563d056110b76a46ac9320db42d8e5158435e16879c27f8cd6da063b49)
(k 0x18a7f6fa04cd31cb124eaa96a3350735dfe25f2746e1ea7))))))))⟩⟩,
⟨⟨(b 182
(b 208
(b 144
(b 171
(k 0x619469727cd335ccb054b5d224cae4619224cab4bb0a934ccb30c9f4e9465c976af19a4498e5d9724f946b5)
(k 0x57b3d7b1335ca92b432cbd4e95aeb2fcbb2451b0759cd3a489a65f98a679aef513a5497a19a912256a1024c93acf2d55e5dc142b49d13acf21ca327d5e5494a58912489765a97e709866bbdd01))
(b 165
(b 90
(b 131
(k 0x23ca52a53d28c8130cab3141551e3b9461c9fa8e84bdbe9d28cb223a9d408bab9)
(b 147
(k 0x2d49b0d75496a2e946979562ab0c1551e35902ad8ba65a3a519f68f84bd1e8e92c3ad6a479bd1f28c4da053ab9)
(k 0x14732ceb02768eb93edfe75aa50533c26de282a527599e8dad4c53dc102b932dfe5293d32d6a3fc816b95ac3)))
(b 114
(k 0x1969b294af25c65a24d1028bbed25c9aec087dbf4d244a742be3e7f9ae99)
(b 78
(b 107
(k 0x1ecab2048d26428d5a5597e46d2c554d4f747c78a46b7ab67da0a619d612325b7e3e899ee9d)
(k 0xd655afc11f12b7d3a5f956b922cc532c1324eb0c9b6fa3e7bab43bd3a5b451d5531a38722aa4a2fdd60b3952ae7ab5))
(k 0x5fa742a88e93cd72c4bf34ccf32ca52ac2e5beaf4ea7a810d747d5a11f1fd72df2b4cb33d3a99))))
(b 158
(k 0x5fbecdf4146fa0a9ba7a7d976ef0bd21def1f026666ad2feda24a7a449022a8b95d8b50c32eca240bbc1974794a3eb93ed3aff)
(b 109
(k 0x8d224bf28cad204cf1376b912989d68fa7426cfa829e2688ea2e4d73bd3abb)
(b 204
k0
(b 193
(k 0x5fc6d3135d1308db7df6759e2ef0f73be629b9f66ba268fa34335d6809be899377d9c294a3e7f)
(k 0x13b698fa26fb4c4f10a3a6d22088792b4d7468ca2ac26d7261996912bcaa408691e4892648103cd24a26393240a353aff)))))))
(b 196
(b 144
(k 0xaf4ca5d9a67976fb2443ed9e264bf25ceb44cb52459a122b56b976f7048bacde8796261902f5)
(b 216
(b 165
(k 0x579bc8d0359d66d5692e3f892992fcb722415ecf3ca8cb10254f67babd9e4ba041c9a240aae072df51865bacc535cd142d3d30de291)
(k 0x3a44c4eba9a4e578b12b4cf4f616f741c35e16ad91a9aa569e9d26fbc4102b13a66e859befb))
(b 192
(k 0x147489fc9b4c459c720cdc4a6239bab229e8caa45312ec99b6ac30b0a3aceb5789025897e98ad2f5)
(b 204
(k 0x2fcfd18198acf0b44cfb1375fba45e6ae98b022e5792646d2b5e287962408ca9633b2057ef5)
(k 0x5e53142c263691cb3af53a41ea955daf21ea78d9cf21e842f4ac89e662408a31ea7d9d685a54b72c57e226fb3f5311f689a630b1be68a1628f7978a1e40bd5236d)))))
(b 220
(b 204
(b 165
(k 0x122f14bd230a32896e4795e269564490a6397658e043461e6f9d65a9868d8254f297ad4bb789a446d9e2bcc35f9e281)
(k 0xca3fa44429ee78912b12ec254a23483930cf13c8ff404fb3c5314482ac92bf215022b6bf2b4cf1e299ad5230b05125489c094628d02e9))
(b 192
(b 82
(k 0x2c4af4a97248b3c4a8df26d053ad726697a619de9d10b669be809eebf)
(b 90
(k 0x3347f4d443d3377a962fcb566c2cb91a21734747cd342cc578986f5)
(k 0xf134ae4d701a6176d77a1443d33778fe07a54254851c93a890af2d5ea26cb52f6161bc634d451008a54d29b1fd3a1ea691fd5679)))
(b 200
(b 96
(k 0x16437e3e5f9fe0f15c9fe1d0d4c34894449098ae58d2fcc30e9a415e5c9451ab48b530caf43dea3f9e4b1058d3cc37d81fde27fb7d7281)
(k 0x11a355545b4696051a91124451945d1d4b731c892045a89799ab50ff288d24dae5223c90285))
(b 96
(k 0x41cef51d2b385054ccff47c12307205deb6a927fa628fa730b02060a915c9fe85a3e8786943c8147ddef5)
(k 0x2fcf36d1a47a46a8c216efaa87a8451a3a9022ea44b1224bb20e9883ad76b1779ae8f9fe1465dbbd1f3fd318590f3fceb4c52f47dea85)))))
(b 202
(k 0x275f64aabc8f1a4c7504cb2ec8f9b71d2250b23e6f9ee89cd454dee7e844cc4fd3ee164c8cf3ec99748a331cbb265b73d)
(b 200
(k 0x4c61657bdd2f2e4999e274a623a5315ca36ff16a1a278a44794bc995c96e167a3bc53b3dcc36b912f52aa7ba168d89d3a4f5245fefb)
(k 0x3acf74ac276cb2fbfc8b40449dd67ba6254d016d9332ae99bbd6749c0af879e53377cc4cd8598a23ed13dceb42c16b29a5a7e75bc5eb25))))))
(b 200
k0
(b 170
(b 192
(b 179
(k 0x10a98b04813349119aa097640cb4993bc2c53d255764c902305ae2649d66ce42567a778ab6b99a5a8c32fccf3442566666ad52369)
(k 0x102cf3348ba3660a3e9985ad1d072b51d47d9b271ae3bcd72fd029e88dbbcd14152d5d99ab11455aa0e75899bbe36f5))
(b 204
(b 179
(k 0xcb132659a666982ad2f4d12c41c6c35195258a725597660afc15ac120586205624a976d7176759361849928d7a1debb689aecf0cb4a90e609ae6697e519565b8695a4b7255014ad2d26d22b5)
(b 165
(k 0x810cb5a848a04ef68c5caf2dc9547c314cb789ee03954936bb204a32c4976897f0f)
(k 0x2667b9e2a1c3cff1864899e5d830b34c356834a451d5a848a1ecd2f4ff34501204cf3f825d9b0f4dc9c21546789de5596e4a9d6b1)))
(b 196
(k 0x335752164c9a648842eeabb6797e6b99a95205392342165ddd4b245d0f05aac57698c2c814a91b6d0a4c2cf53ed795692e2fd3733cf548857bd49b344715d9026d)
(b 179
k0
(b 188
(k 0x9d1fea299a75d8413b79584b37547c48868aec8142a3e4cc813d51f3ad3a091349029da2bbc6d1a266ada09d58aeca32648d13acd75ce47a83d5a240a143d5a29d1366d5c86d205ae2da911b59b51)
(k 0x2456d4e52705accd22552040f548a73312c932b090246dde9d))))))
(b 162
(b 188
(b 202
(k 0xbf4ec2ca544d0133c4da02689be8989d27c972f4a92be16bb)
(b 208
(k 0x13ab92bc0bd5196b433c8b5488d2408b56dc04b12ec3d4f209faad85221221135cad469024a4585be5aa93271228fb0ec0a92f54e86196a9101a66f81a09eaa4a75b6ff)
(b 179
(k 0x6904485234b52b42bcc728946588e29d0e420c39428ea578e2bb0a95d9465f8f14cd614c4a35aa442c5465791a5e92281)
(k 0x12937cd12866d9765890248c042c4bb728bb22cc32d5e20db40a74916689128cb52bcd175c1c26e665d9020b96fa756d25c852a4b52ee4e49d47173337a848a2c8d21479205b6ff))))
(b 192
(b 179
(b 226
(k 0xe4bf12ab530cbd05537a6678aaccd11b2752a55a0423c9b428ea578549649b1a4f13e81caf4af26cd12d52abb0ad6597e6698617f1b4f4f54ad434ed33548e349cf15a90291)
(b 214
(k 0xbf2748b27c9730cbd2dc2bd3e549361629b22cfa4b90f3c4b147d3a162bd2bc9b344b5133579366896a394aaec5696e0de99b7ccd5f9a6559a22b586788393346f3c56a91)
(k 0x5f43f8f2388ca3a8c23496a5b8f14cd0f488b740ca58d2743e9365895e2f4af344b54a93a2fc9d4099b3961d49)))
(b 175
(k 0x94bd4f15fc832c4ed33416a91205eac39626dd1541083205633913a2bcdb26c7d2a4a5106b127576669565b897ae4db26cc52dcc33352351)
(k 0x246df12367922a3a2ed111ea995ee50a96f9d65a878ad5b62364f903510df87d0c56bc5366888b2d4f13ad6301)))
(b 208
(b 175
(k 0x5195e4d9b64b9e4b72ec978a8db5435548116adba999aa0a44172e96f96a669b61a2bb2bc817a9629d)
(k 0x56f4aa8902489eaa49f667c6c469ea4ea4e9caa2408b96dc4c6da02176e96fa9267a262a6f12a4a9b446797640abdeb0f))
(k 0x2bd0307057a7502489770507abfcd137ccd879f68f835d2a6189a328c25b861a8d2278e541ae61afd465ba061643c2fd465dc2e733d))))
k0)))),
(b 96
(b 127
(b 109
(k 0x204bf56d3747c711d65f8c639a9cad)
(k 0x15f0d2b4ef40cf3081a450944d1a18d022e4e244cd4c70916f98e529525e881a447f37c0c72537d22712f57f2715b5f93e3f95a509be44a270b075b2c671fd5e4991e5493e20d0518ca54bd7ea7))
(b 147
(k 0x54b1c2a522b927cd51332057256cd4bb2bcbd10d48533425135c9b26a8519c481515334857f270f3639721466b4850f4ccf75fc2c25d5e5f9e6a7)
(b 135
(b 117
(k 0x50d273a4db10d9a9d2cf0f440a5d2510992a1a799f290c2c21d0631a0a499e6a7)
(k 0x6daecab2a4ad29c5097a0c6f749c9f29d5ac7286779d290a1e3fa6a85a125da4a27d0b63824d2ef732d3547d4eaf))
(b 143
(k 0x41aeca110d7599e8dac40da3fa9c8d31d9e3f50d6d8105032544ca158abc9f)
(b 129
(k 0x53a4c1aca120dca21b35759b674afc18ea95f962568e631840afcb150bdc36ca77b91b1fd76848633950542ceb44ce94086dc14f72b58eaf)
(k 0x21aaf2fca105157952b12867294b42450d5b4de169a94ee55fa261430d2c52d40d353a5d6d3))))))
(b 86
(b 117
(b 66
(k 0x19aa5031c25153a57a69aac19cb72059a4392f4550d106f33a4cb49a9c20b3d81a16a2ada4564a79a8c325d6709ee4b9426987328c6b18c8f2859ab1)
(b 99
(k 0x6fa9c152f96f9ef0b3ad0510369ac453b24e907353946cd)
(k 0x3e5252eca33a41aa635599a51883549634724e589f22d9921e6a928dbe16251aa4c9102cd538e674c6c559625192274818e86d52c4df539dc0558aa9d0284820a9cc786a068d)))
(b 123
(b 112
(k 0xdd275f3846a892a451f35417dee759aa82c36be97086d7db29f334e50da1b45f1847f1ad051cebe106a727dcab10d9849764899a8f)
(k 0x21ab12949f041a05664353e7095251829cc70d47ca358aea52bdc8f3941b4bd3193e728fe4894e25c8f54946df06d2f4a352833c3461212869b5031cc28cc2369027f58922cd))
(b 135
(k 0x4b98ea91fc4fb34f72349ea1a929e6a70df29d52bb1528699a8491ab73a4508fe204b731d2e7499abd)
(b 99
(k 0xba4098e5eb3cd32eccb14e5eb34e9084a1acf3adee06381a13136693eb1)
(k 0x1d6b11152c50d295d665843562eb2945b47d9aa737c0835d8c6a742c21d4e798eadf548ab42d7a21a6d39421b1b5398ed92f43acc786a12f7589d2cf)))))
(b 76
(b 123
(b 110
(k 0x56a4ca133c18542b10f7b8a945495e70867a85627c83d214471b4832bd5b5f15e5896e679bee50915b850c0c712046d22a91122ef669aa8f)
(k 0xa0984db3a40c542b71b48517e7caaca50ad30825cde61204cd578e2990cd479521428f1f56e6d94a91206208e215e9727cdf254efaf82fd629520491264a97288aa54f96d86cac46f24c712a51ebb))
(b 144
(k 0x99050b4cf977aeccf3042b5036a96267b1c0fb255d94a6395246982bf1fa6397e288b24289723582568d93f5134b5213bcf95d86140c0d5a29a725be9b2fd2ecf93a532af)
(b 158
(k 0x2142155523495308206eb1350b351f2dcd33bc970aaa652d7bb3c0b3569859a4a93e409ded5)
(b 109
(k 0x7f75b64e5384cb08fb1d9aad12a409b272966254e52cd5e1527f47d8ecf1ca759ee5499abf1064a841b94d944ccb5d91a4288999e69abcef06141a06cd42566a1)
(b 179
(k 0x142cb34c9737c2bdca6f952389227b98ecf01c69f7d77a4224b4f8aa6a9682cc8296c9612166cd2bc971c4bb7cb543352a488284b2bb2a8c655856a44952ace24698ebf)
(k 0x1fb4515e489662161238a4234ce512584a2ad53651b44c59922df206898e250b34ff351253f4fe5e976509b26989ac0d253e5091c5aa65863b54a94cceb18cd32041c522cd2857f27))))))
(b 66
(b 91
(b 196
(b 180
(k 0xdb2445f8b92fcb75095a8d264b318c7109e7b96e82a9c14eeb6c97e6796e72996b1)
(k 0x49cc92c4952cc245fa8aaaa8d1caaacd463962929925bdb4555e682a8697897c3e064ee2a89a9c143033559a8d882a9d7ee917e82a267b99275a36db))
(b 216
(b 174
(k 0x1bf1756d1548cacb0e5986acd4cd538eb7491748d932f19eb114e7499305)
(k 0x82df55945c336163254e57bcd352c46f9926c9aaf91d69a9caa1ab6799a631a0a1a743858cf5887bb548f394d934d4f0d3a457d6e748d542ce98b9bf15))
(b 206
(b 174
(k 0x45433335274d4b737cc92fc3366a939932f22b05075b1d9e649b2b1)
(k 0x12789a565bd146ca3666a0a122c936ca72c5de6f9434150b79c954d4d444f0a91a1ef90db42e4a89c541bf5f42cfe204b7469a6638c618ecf365622bcbf6d8eb334a5414b73654f0d))
(b 236
(k 0x44e2e82a36db61d5f3cc5ba0a589e7433a43a5df0942c1933db7a2f154d42fe16b39de6a87bd7cf3414d518cb123cbf64859bbd1531d592bdb6324f342d05a1c946a992a19d211ac72fd6303)
(b 180
(k 0x10b5694ecd0df57b652b0bf9394e589a64c8c66dbac2ae4e579b65994ed514faf962f7)
(k 0x13d46d2343cf30d97ea36879b7254053542c649be6c99a6abe42fa5e7ca9b031aa649036dace8b96285a6b15))))))
(b 101
(b 127
(k 0x20c9e3fbac3a5434c9466394e47922ad0a3409d253afc47e4e89a6a44d4f56dd2234992dc5719663a1a8420c57538fe598da3e90a10553a0c99478c3a44992cd46c9)
(k 0x304f731cb70cb31831d62f7678fe56abc74af4e10f750976679223f8872854ed92fc2bd0677836dfa814250329dee4897ec9))
(b 127
(k 0x2e411ebd60a065b92a728c65198ead20cb113269962a12fc6f9623994209a72ac5063195ea70a35f819a8c6f2dc19a766356a1691)
(b 135
(k 0x146c72848343cc105398d228786660906bf10f37982af0bf6098e4a90251932bd)
(k 0x86a366792e569caeb44cbf0b175af50b17aa1a26df3842fcc658a366f8b18989622ab72bcbf3bdd6c90bd6f87294243abc97589a6d9)))))
(b 56
(b 81
(b 127
(k 0x8544cdf3550b2c4b708540d66c92fc194b7569425f95e284eb44d4aa7)
(k 0x21a819caa1325132bcbf2f457a865f94e5ea26df10e699925e93ed917e27d5e569465382151ac7204bb2ac21dfa8a89ea7a58bf649322eca7264815ba12d5))
(b 91
(b 102
(b 216
(k 0xbb3cc5961cb3104b1414e919a6f9aa599d264a044159271)
(k 0x22b373bcb10f7579630d2fcc940cf91052ee1a7c9fa8a84f2958e3289f4551350cf9325034120631c814161a748eb284bf325fa389e72d))
(k 0x991c4c10d542b1cbf0c9215665595e5888525cdf50a5a5fa04898fa58a4e36a866fa165b90a4c84b93e8126592bb))
(k 0xef415a6a12f47bb64c7384ad2fc5090a5f8c72fc8111a408c637a854ecd09ebf54e1fa8327d023e95642946c9)))
(b 196
(b 81
(k 0x40d3746d4f47c4352287a06eb236a1a16f30715390260ac43353263982599462ce72ac4d52fcf318e79b0234a26cd37d4e354c93cd1b34c72ae29da36cd44d2225)
(b 91
(k 0x38a643d17e3698e5096e5192a324e2a72cc3ea5e389662fcc9829e6910715d932509665187e9b4696052f3ccdf19479992713a54e17e3b9c4b30ee59a9d2225)
(k 0x29c3252e5f942811929131c255624798e48992519b625)))
(b 90
(k 0x3243196e6693e7797e63856b028a9be5f414bf3cd4e931aa64a5691a4ea1a1689a365153b49d2342d1b44d2f669e66c856acca92e48f15ac70a2a36f9fd33)
(k 0x28b058e851b4690c925562528febb2ac325066c8c70af6a99a51394fe999be1de6d28c45154fd2546f9a53319526a7))))))))⟩,
⟨(b 90
(b 112
(b 99
(b 46
(k 0xeeb903aad6021d53d7a906c53340ee61498c6278549f56a3a93d515ea1d42907d4991c8f2e4a992afc23212c6e8a9699a0eeb538d13868b51dc6b4467a184571b46b1d64ad3)
(b 202
(k 0x25a930cd2a8da969d422e97b49c689a4a0b9869542549a5a20cba2265fbb59a61)
(k 0x4b9d4495c68c9868a78aba3687d1d44991a6d3c4f59682a8db1913d8ba328a820d8ab534cb98682592986d2210c53de666989e4997ea1a3666877174753356b511a6368c299)))
(b 111
(k 0x11f514e50d4f41510789556874b44113c96896974f186a1e8982a5e239928a8b74614644d8fe478e5399ea54cd)
(k 0x184769f64a899c95414e41dcc23d896339ea4b8ff2f22d195cb241841e34872bf06b5f9a689972a9334668751fcbb13c97659868391e7a9721eb0f12c753ec9324a4b92739834cb5eacd5f98a9b)))
(b 117
(b 192
(b 127
(k 0x50a172d2e48718c9325cc326c28e6f0da7261a368a9473b52d4544ae4efb3a9cea51cc25a633492a438ca1153f8e4c3274a2a3)
(b 99
(b 118
(k 0x826d074a3254a903b86eb20ee390765a399f64d91e75)
(k 0x1954a3e8962b220874de3687d9c66fb494621030e4e25984754cd2d07ce424e750e9262a8ae4a946368771bc951f4931546d10137aa6d239))
(b 113
(k 0x54a8c6f304548f63f8d64590e609370b0309456951b241c89699469375391f4611b41e93)
(b 169
(k 0x324da0c23a83d26348724aa948726d333049d0dea9043b24a9d2a5649861944932a487b4982a3)
(k 0x5a418586a31a53946cc925c9d2a40e55652952282692a5826486157438cd276a568dcb4c12321c8d20ac690e4c36951a5493)))))
(b 202
(k 0x2aa846d07db69420cb6d528a55a91b2d2ac1548d1b5331bd4252a1e6692a6103e66ed7548b6bec6d254f9528adc1c5523a6d4c4f9509d402ab936824e16b99b8c6144953341bcd25924d6a9d)
(b 92
(b 196
(k 0xc11a4739428a9826f1ec870dea910b3d875608e64399a50ad41fe85946ea1cf6942c693dd119ea3698a32a3)
(k 0x267314a5510617390e54919a8c34a32320b57bc66a2c5aea3086f28d4b21ca9030cae1e39b9ed33d0509bc691c90e668a2548f9039186d2a8cf519518eb15))
(b 182
(b 226
(k 0x21f59b6bcd0d454b687dbd632a18d21f6dd8687fd1d331a4fb4ed141eb8d4ea1a3ecf542edb2d)
(k 0x2869d515194f46b9724e931514d32d0f54e85ad1cfb1a50d1d43d4aa9bb742d5d67da768a16b450f4a3075d150b4ccfb0ea746d969f381))
(k 0xe38a9cf3d2a4724ea3769544097aae7b691c80e625144f5b4aa33d46d414c51d3e546217694edd414b2f9e9e67c875584b9436a2475194f6ba54887aba61275414c6ea0e4a520e8dbd65a6d)))))
(b 127
(b 111
(b 101
(k 0x59c4664e97a2a838338b9ce78c9422a96d9dd64783ae053914d195a444d19a2a4a513268e9ec4414c633f8d20ed8a9423f14c8f3a90e95)
(k 0x50bddae73a0c8b9dc531fcf51193b9462f90eed10b73a3c454fe3b88bbad0e3d85320dce20c871dc933d4f12553ab9039b9c7521c8f0ee41ce43a106e721c8f2c8691d52acb))
(k 0x951b4929da7da5a751197aa72d706112552bd497374ed4e5921ea87265392553a73936b9))
(b 92
(b 111
(k 0x11952b8ced1e29990ecb12d8cb5c232c192860c956d414871a65a86849582999d4879cc1d1510e1caae3a8961c64e9ee664b529565334c45a5a73d404d73e5464f50d494771d582e7)
(k 0x28ea132d82a528cab324a90ab738839cc9598c3e4eaa13c4db3254a4eb0c1064db9daeb9))
(k 0x12da3c453d465ae99ad4c52165d9867d8529826d26c4d9162c91e85ad4bb28dae09d7fbd52512b4cc8b4150b419feb525d72e7)))))
(b 114
(b 92
(b 196
(b 46
(b 192
(k 0x1430be19936739ee5fa0e5c667952bad0a82c6ae21b60ac1132418ca388da5885f9b58210736afcd335ceb81)
(k 0x11b41cb739cf70d38d9ae73a0e7307f57cdc43d5e5f9629ea2a5bbd41d56d3dd1bba83ab9f0a86a2a9e841c35850f4651d56eb5))
(b 94
(k 0xdaf54f4734352506f7aa4a508ca3990f39cf741cc36d)
(k 0x4bc5a8ea2cb9c9eadc274b22da4e9640f1b45d0a42941e614982c8b5512949d26e1e388129c47526233942591b4056ea69a0e6158ce4318fa368ba928e215f75494eac1)))
(b 202
(b 66
(k 0x1d45d14ab6a82c5a4c9d14a8a9329ec3c3dcea43a7a5b9324eccc3681e0a906b2ada5b44505541928bf8a8e79e96eb1)
(k 0x12ca132e2232f505137c8da4c96d0a160932aba677d5064a754f4710bf434b52c4e357486a4aa12093d26ce221f6f50cb50b59ea1a42ac469a84b2dd0b1064822fcb11bcd72ca1e9d))
(k 0xdd305cf3d41d1b4a40eab15a91b634a53b52741d824c85fc1d1b3c5bb2544425eb750e823ab02196af2c4dd2fe4a8d857b75331509d8d858c6cdd39e2a46c9d868739ea7bb767b51)))
(b 112
(k 0xfb2a4d32fc8f1136aa949b0596065a308499550d4946e8ea30ac672a106d2867a30835b2ca134e5a99)
(b 107
(b 94
(k 0x3ec9d3ccf94353d4550f11b86a22ae9392864a7db7409a7d194611d6da544da4e872284391b64b2d)
(k 0xddc08eb11165511b425c877d8d62092624a751bd174b5425cce471893185110e36ecf50e1c8d5495f649515504611b572850da968fb1a64a5762238c6f1ad1324d0f2e6729d))
(k 0x85589a26997a6591622ca5264a935c6125c9b5c96ae728424df66b86ba4d0f3054a5c925076b74821d49330ce55150896dd4a2c444b4d2c0c9424a6943c9e88849ae54b35cb24bce53abf))))
(b 94
(b 96
(k 0x1660e7aae4e72a4ab314c33dc3b4a51adaa5c9ea7d9c61ee7ab14a537542af)
(b 99
(b 146
(k 0x52b047aa0e7d92a71876ce49530883b4ce33686f26678882851f4969c66d2564aaf22a9299aa4a720e4cd494dab7)
(b 196
(k 0xc1baa7aaf335854340eae3578726683b250c138d5e5ba4a037b8eea92abcb72e4426d1ee1a72555c6d255333c4cd57972072e324ccd5ba3a61)
(k 0x304e392abd15045e7aaf7b845cf142cb792a66e33352b1c68696e85bdd1b3098369)))
(b 123
(k 0x18438e5a8792e5c83eee296c54ab3dd1d4e51b43cc23b4e36eabc16955a4a615c98ab7067368969da6720cfb3d5725bb34d7)
(k 0x97a2cc27dabccd1fc36d7a519567b95204cdb2144b52f39daa7ba1e612e4dd578cd1b56e97))))
(b 92
(b 196
(b 111
(k 0x8c84a8da0f6d2970d4f46e9523aa0a9e9590e5311c5414669725033afcf728862208e23d)
(k 0x24a5c928b2b491b1591cc94824b9baa103a8953d248ba9d537414512a461636f5368829ba3949c590f40e4da4d94a5e87a511c4a32a64abf))
(b 192
(k 0x2d4e21edf4a52846d04297e3f8e4923683a8dabf35cd528c645091b41d010f57e9e92e85a0a42b74145411d6da388da6a8624294339073a32515a91b4657e4b94369)
(k 0xcd6342fe73415a4546320515fe16730d10a14431bdd058ca7239c73892c3a865aaeabf4e485285bb3d)))
(k 0x5792ed53dc8b33428dce4683fc959ab51ae097a59b420f2d3a8928d1943189234c493aa155e518294ea6d164a366a841d4824d946328e24591e498fa2c8294822aa8a754f5194351abf))))),
(b 141
(b 184
(b 216
(b 90
(k 0x8ea6ce51fc8f4bced235510b55295a7f952db05a98711b4aa272854b95230c14ba1e4099a78d4c2d6232f0c363c7652f50f56396e599a26793e5f82566238bd56a5da730b)
(k 0x15a4aa52711e49909b5b97e559663ca043d4b14a94a5f91a59810b569ad2a4794af541c975ab1c6a962839a27d9fe2d616bb))
(b 226
(b 179
(k 0x16a9f48976559543fd5a4f9628538c18ef556b6c2b5825b9665a86dad57725)
(b 170
(k 0x12ab12649b1525a8fe2b4b54da44ab)
(k 0x1ff2345cfb12b849fe276db88a6a7da2e8f1fe918fe4d9f68b96278872c3d114c4ff07cb96522d622917ad4c495ca2d51126cc3304bb37dea87cbc36dfe84a6a5896aed)))
(b 236
(k 0x10961c1fef55dd1e4d9632918287a0a669332f54d3902a60adb3367244cb1849fe7cbb45f97698922598f53fd3136c7ac96529cc2c0b14098f512d54510b2c65739428b17c858a14952664afd)
(k 0x21272e1d515353548c2c6ff72a767caee91ca53911184a5248df287cbc3fc812450a7a9771d0bb30499206922d4b18482cd0b61545250b342d36529cc2c6092291925859ea7f9f2fd))))
(b 178
(b 226
(k 0x3d4db11f4da2e91a227bb0a7e8205faf52cc593bd0a1325dcbdb676d150b085599824a84c52b47c44c13b4b3534b748cd42169f3b4f725ca55d9865b9524d8d530d323950b26cd1354ed3dd6725)
(b 236
(k 0xfd60ca5492654d25ec28f54291a205b64c9fb453b50b1ee1764ccbdb6599da15ab32ecb52fcb72661725042ab4a52a582182ed42d221aaed42d6735)
(k 0x4a4f748d1103bd5a912ee5edb3e46087b9fab15d96e4d85db6d32264bb85c941330b608b7cbd0b4896f35030d5a856094a4093e4d86dbbcff0f4810db479864d9b5231d)))
(b 170
(k 0x5d58248ca51123e8dce44e63ea89f27ac7488afa4c9825d9025591b4542c549020a56aac4a95d93655932182b13d49b2d6d325)
(b 168
(k 0x8177acc914c559099d542c5cb053c51394a1e779db510445b75326ca548902588b276da40e558b071a5296a569361c5321371d3dd55394ed2d566b491123ced5a52339)
(b 182
(b 226
(k 0x5b409197a6dff353bc4bdfedb49c54d1e9798605ab7d1e912ee8e7d9b67bbd4244f14c4b549e6a1deb32ee4b0b)
(k 0xb32ed0b0b3d420567254d49ace4db0917f9ee58902929760ff9497747495ea4ecff30cf76dd142525dc95024898e9a905061ca49948902f53dcc747c2d5224cb6e8a41e7355))
(k 0x2ab053fd07534479f623c81514b34e4ed828b12d41377d9c89b22ed2b333617251222ccb12ec162d59da951f25e0e8b8a2accbb7f856d54bf2c4bb0b159ce497859571d))))))
(b 111
(b 162
(b 192
(b 90
(k 0x252395752730ec6d4539425693b48099e919da6299666a22db5045a5e24799e379be688f13466675a6c2735587a4676a8284894d55413354da88bf2cccd21e8f254f109f68a6ed30b)
(k 0x43d2742c3eac4db0e436ca2a890f49cf51c872c04ed424b4a22d158a5433616ca9ea13f0bb48bec2e12b3))
(b 168
(k 0x545272c443ed29c9fa8480e6630fa8a529525c93acc691847921ea88e294a662a3314ccfd4451d4a53621f414751132ccd6da44ab)
(b 188
(k 0x16114439184528fabb1c47921e1ca4e7aacd0909cc2d0ac284aa2a123fd094e5416d93342c7aa166d9e30f21ea3a234525cebaaa44ab)
(k 0x9c97612f4d9ff291ff113b52255a125041c94a468a5599413fd23295a42cdd23498e48c443a68f094291108f88a52912bd4132ced2edb745))))
(b 127
(b 90
(k 0x7eca51d44d0543cff234db42ca3aba9ab2a9c9b685885bfd253e47f9d685bd6d31110b7fa466f9ca769073e4fd2630b8b8e60f535ab447a9aa542de315)
(k 0x2a4973a47ca548d2947cbf51d24a7c8c274acd112dc7907f90a8d25622052bd4b14c6aa952341ea47c3d2adb2cc1051a4ba162ac7))
(b 155
(b 178
(k 0x3e92abb26c8d17d3f9feb32acb7070a6e1e6da1668a2a7ca9a769fe4958d4557d5352a91)
(b 184
(k 0x27c9510f4799e579164f9febb2349b2ac79087a56aa27c956d9da42b1c4a880cdd31504ff638aab1523504ff254c1948554df013e67224eff42cf108f4da166dc044dbe6d291)
(k 0x2464aae92a6085dd04919c9feb4956f9)))
(b 183
(k 0x159928bb9ca52f91769ca83112dcc7078a4652389764a8957f96e0f1919ff2931c2f60339be860bfcc331c4a98ef1a0c54919827f89aadd25445228584ac3cff3c4b72c6fb09)
(b 197
(b 92
(k 0x78db4c77fc454d087a8701aa9da7aa13153f42ee021230b888c2389da7ba0a42dfa0fec13c43c472913b4db84c94388e92c5114e50936c345626dc3d767f94126d0f3fcdf488f2f9)
(k 0x9b2bc8d44488b1c451649f2acb709f689be912d294a62a087f11e06f1ada4c74d96632a4622749f279))
(k 0x1e26dcd55d2ecfd4e4788f13064aa69626d9ff093a499a825d9fa5783fabcfd60962f9))))))
(b 131
(b 127
k0
(b 114
(b 162
(k 0x3d4494e94792e0a29551d87a3c6f1fccf7aaa4bd254949292452b28b1d7a9aa719d6a51f252a3a419524789520d2eb1)
(k 0x24e7a8e6a51d222aa5bd4e957825c6f2f4453323d0758a54a90e92c51e43922459664c97ae5))
(k 0x204b197a5c79244212b34fb942948b59922ef0f24c8929fd0931499559d27e8e24692254962136f94248289122e2a588769fe12e521e03ca7ed242c2cf592a0e7c8392c63a42d6984bbd66cf)))
(b 161
(b 178
(k 0xcf3bd1339433e3e5f9763f9deaf092c2d7e9ba3e8990b3bc4952ab13c59ebd07f5797e4f885c8d1356889cd5693bd52df24a13248904b39aab238aa2099a2a6afb749ded5)
(b 184
(k 0x2f52f37c2ede256923133fc0feaf6797e48b947ca72a090e31e26b0a92b48f23c5350a4bc55a5f93edb729135051727c91a56e949df67eb54489525b97a5797e5889142c714e4b13a48d1cd5acd)
(b 188
(k 0x489027f5543fd8e5da16a0966ba86fc2cdb9cbbcfd)
(k 0x93b5440ad23550746ce549ccd47c409225dc4e727ebe54d1419caa2ac9762ed62388b17ea166d8d544c710bb82b6c67ac46faa2152bb2cccdb490f4e4cda0c2ddf25))))
(b 121
(b 155
(k 0x11eab11da1a467c95684a6d411094c9de3f98ea0abc0fa914d9064695ebf2c4469364250f4e5323c8e26386b2a47d22a9ca1e84a6d22ad)
(k 0x222912bcdf31c05d4daf4a91f284abc91678911e45d5053931d5b132fc5157a7b95a7f9525f8ba4b92258891619befb09f26e46809c28e92223e54a455a4b97e7f8f53a5beef))
(b 171
(k 0x169424f92ed1522a6a97632cd584c4cbf0bb889f2619d21b7455353584becfd0e132d765f8db4750949d316abbc7c85fa04b331d5d3d62225291514db8e86db0d1d09161b1d433f62acd)
(k 0xdb2bc5b22d76cb1154a85da54917c9157ea3a84893a4b4716658c750954440922db77b541e23faccbd6a83faf57e7a95e3a4f509b489de63bc4eb36d5acd)))))))⟩⟩⟩,
⟨⟨⟨(b 202
(b 161
(b 180
(b 109
(k 0x52c71674f73bc52f52590cf729ee439de6694aa7039abc59c3ae2758e252dae8106cd2d7e4a94e75a0e364a944d9a89)
(b 144
(k 0xf7514bf43d2114d90a1e4f9ae33cbf35d26c70735797ab89ca679ae81)
(k 0x43c16af351f3a0b92d5e663a194761d71616a28d40c3adde979ca908832948f2bd9aa705ab5d26ab8555b6420915f98d9b0b)))
(b 192
(k 0xf317e35cf3409de5d9094485fbcce263c2c369c66a835cf652ad5de42d03634f30fda1df57ea70cfa1840bdcaf508fd7194b3f4815f4f35f9654cd5142ddeb1)
(k 0x15e932c4992452114a539ee48856e0edb50f0a51d7d33491b6889bad5b778e951e12c6a434514e29cb1b6b1a31cef90a1629e06f320e75ab63ae86a797e6ba131d)))
(b 141
(b 164
(b 109
(k 0x368b2779eebb22ccd29eb2a2e9b8d5294d9a5a3e93a9c4942e69a2e3f4d942e6e164ab27c20b669681)
(b 102
(k 0x9b91eb507b7791ec32a52747ccf27cd9049c1d3749eca8b8f6bf)
(k 0x594b51fa389228790688a6ccd0a197b524f9fa6c9de37d2f5f99a61c9c49d7e6799a6195624e9127ccd0714991ec75a8710368e20f49946911a44193e81265730b)))
(b 162
(k 0x54c2471f4ed0135d952745c86ab32f1b6978afa3d2f53a4f29058a9ebea2a4e47d4556db6a8bf45954e5f4819296a48976aea1aa698b4957d4354d576530b)
(b 167
(b 109
(k 0x86a543f5f28ea2e38a22a72162caf9494da88a2483a6e92a1a679c62daf94747ec94446670da59258ba3e81)
(k 0x2058a9b05fccdf28e99e88a9c24d866693e5289f5d94650a1a1112ca7d174750d5a95267b6c16b1730d0e4ba428790f2fd3e6699f0b))
(k 0x2954e8eb6cb12d452d7e58c9428cdf85a0e6d8a542cb926d2763932186e31eca58f6bf2050f2951f53854e0f1d4ed2f49d0b3f562f933511))))
(b 181
(b 236
(k 0xa794a16ef40c42d7e7597277885afdcaf337cdb)
(b 246
(k 0x112b150d51565110b983a5eeb4a4516b2ef38d0b40cfd25eac9121b295719de819bef90cd8590742d6d5898a67aa25ca86f3)
(k 0xdf779ee889d6a1a3b451036ca5e5c9ca77bcc335ee719de6f98a5cbe4396da25eeb1655159f0e949de23aeb3dce50a74fbbee30d)))
(b 191
(k 0x8f97edf17e6a9d26fb3ccd294d934c1d2af49dca5c9a280a3e699b2c50f96d836d4272be50349449e8aef5a972e3)
(k 0x34c0b553bad62749bf0740517364f7102799ca75a02202f741d5344562cf1765a95e09f80b7d72529a6669de254ef334d95888fba4e334c9b36c2bdd2939864d91e97b94d92c58b37)))))
(b 178
(b 161
(b 192
(k 0x2fc296d95f95e2d59a779a22fd5153606f51ae5f99aa893e17ea8cce3a818242f7d4904953be9b0b1122a4bb184715fa0e5799a12af7434a12ad71409deb1)
(k 0x544869221eb8d40c7597254ef03de1ab165ce93bcab40d141030d485134dc9549d62335ea7790374a174d))
(b 141
(k 0x6fc7442e4aa6a06172df3fe3af511199a5640bbcfd1254094a5491d5154d2224aa256a4c88eb6c9b3d57612f0727c27cda4a93741cc592a244f899c1cc533d4f436968b888b6d0b9ba0562f7)
(k 0x12e58cbd016798af72e4ef34c2bd621ef25535027799af51de242cf3a4ef1627ca8aa6bd5a3370f7a69f2668bf77a228ea4b2304bd8a5fc1dca1de815f54d475eaff)))
(b 190
(b 162
(b 141
(b 122
(k 0x5cc2c0f72b5f9c6a749cdb046d16860b2a75f6a22032585a620b3456da4eb5)
(k 0x71abba95954536c535451670e6daec1e620a5f5d5d70e94897a52f3a29014ed0b6a529b2a2242c71634771523b965116a52936e9aa7))
(k 0x20e6f9a2c53548598ae334c1bee542d514f9c638ce942d4337efb0f3fc2a325c390b3a49b9e692a7cdb45eca0af344cda3a9d43a2899a7d6f2c453d3f0b49ce936d170b551f1a6698a71d0e9aed))
(b 122
(b 161
(k 0xb550d4f8d1b6a894742da9a69eec585ab6eb2bc9873dd516a527b2c345663a92afa0db57b3cd342ccda6a4f03)
(k 0x10338d2750d0f3fc21ea73fdc22d54343d0329acac2d276b98af310d2d4e153927629c685838d4eb5294c32ec9b315aef7))
(k 0x7cb94f353a3a2caf938d4d4750d40a23291e672a46689a60bf539627bbcdae71874e1ddabb)))
(b 214
(b 162
(b 192
(k 0x1eed1053bdd3e6297240b5c10bc3a9daee312f4070e13ef7ac90194871dde170f0e385895a7ce353902589eeed)
(k 0x3d4c748d0f12338cd3a2a9a9b9f22ca48902f924698d15af293b4919c66a9629399a689d66988f49c1c7335ac2cb16b89f674b135d233342d5d72746ddb0d))
(b 122
(b 164
(k 0xb543d0310376a1f254a4df4c4929865ca0621693c35030f799a1f254c492a1a98b356ad7)
(k 0xcd0cd7aa4eed314eb43ca59c6759fa29c3351a8594f0336c8176a1f1d5153114a8798a669d60e15aa4d1343d274942be265ca045a94ecd76c3529))
(b 170
(k 0x1ae6d7b99a23ef7409c71d3cd29514286cd7690f3b5ae71a52a2a9c95)
(k 0x17ef72552f48ced3cc879da669a29392b2506bd2dee919f287a620956bbdcbf43e1a564eb3d42c6b2868aa3894eed3e50f92a8abb06fb45f20c56fb444094ed743de68e9c729))))
(b 208
(b 162
(b 82
(k 0x28674a4f0f38c93bb46ba1e76c9443d33b887aa870f35f1b11605793f43d58a729a613edf38e1e4ad27314b938daf29)
(b 70
(k 0x79c3cf73f50d123c69ae628d750cf587c44e35e41aea78797262a4e9592371ca531)
(b 58
(k 0x910d7a19d276dc4b114ebeb2a6bb027696293c94fd0b9689aa7f98a2d4f76bc4423dea6290f7187ac3d4b3f5af29)
(k 0x53c357d38c4be66c69daac899bd5819287ba9d816345c91e97a46227e94738c7a9c66bc3d4394a6239))))
(b 170
(k 0x43cd938cff3acb914e92bb494a22bea4a63b5ce9)
(b 198
k0
(b 182
(k 0xa1d656d44cd748cc74353705cb7dea7b9b63d50f1ee6db5d233a57610279b5ceb6387ac3d433a6538d)
(k 0xe49b2c4712652729cc71b6caabe48c35233a443d7d16a879fe4ca9caf0a2c703d65f477f9ae91a1e92a05e729)))))
(b 194
(k 0x14b0e342dae6898a7a9b6ef265233fd1114e7a9de3be1e97843dde559a4711e49131c43d2b4ddb2899de7ea9657a073af3)
(b 182
(k 0x1253ccbb19af5204fd3ac12563bacf7c69fa79c3cff10b879e6989feef)
(k 0x267233dc6ba86879ea9392776a7603976cceb2ef42c42dae919da75bf43d50f63a4a43cff0c76d8b1334bfa193eacbb41b7595398ed77ec74f307ea55225d9e66386bcdcff43ddf31)))))))),
(b 226
(b 66
(b 121
(b 90
(k 0x32484a6a8a8b92864a86b7ca5086ad4f54d52550b1c5a95a156934948b2d5927a8a6c0d093dcdf1433ec3525509fab71ea8690947d1b48d1732d0d9e9f26da9a1c247b24f5294a136e4aef)
(b 94
(k 0x12371bd47290225b248b23450e1281a1a9291af70b95095e9295612f84aad036491adf0ad4688d50a4a7e84be470922cf33f592b7)
(k 0x1fa7ba843bcfe3c8649d24b50aac5081df4586a6aa12951ac7035aad92578814596ab3)))
(b 141
(b 112
(b 180
(k 0x9aab4a12aca19566594a5a8ab4266a8d11ba69de94c2c3ea522c96646956b1)
(k 0x29e030f42cf34a43b8fa1235c96b2f334ed32d224be527984cc2cbb1f49592a9303095ca72e2e25dcbe7a40d0b92a87154d424a7ba84ad32d324094a5a8fa172378ee7b9b276a847f4891b09))
(b 94
(k 0x80a52609f28aa9b0314e5995a85996f72e42b596206a122d7286b7c296528491e1fca52047720c8b23c40d4ac959b34fd)
(b 184
(k 0x1872ec92a16559f329205493b455bf4235824a95653992df03ca85664891a4a8c12448d2554ecd0915095a24d4e28562468b31e47d07234a548d2456ac7)
(b 193
(k 0x16a929fb1b3e4812550d1457e85aa54b3294912361ac70b5304cb50903494815283da448d56b34216b592972a4a8a55a9a7c96216a8d2c61aef)
(k 0x1bd8e95234912e4b30b57ea065999652a9c1df0b92a5210b3dd6656a14a523448a56122566fc24f33e4fd31cef1b6859fa9aa530d03ba85663e94a538ef3f50940d2b25a598cab)))))
(b 131
(b 162
(k 0x58a9c48d3da5a5e71885b8e4a63)
(k 0x1291e469962e53f47a8f543cab172e33064a6796a0ed81c950f38cfd97abc2b4b14a9c65794e52bdc488fd14a578c147b4d272c54e7692a0a6ca50d49533032d4378c6913dd5acd))
(b 161
(b 184
(k 0x33c6496a6c99e58abc91354495fa72a3667972b716ac71d23f99e6492253b7c43dfa12f56c0d92af98285a6a7496229a9131c952c56acd)
(b 192
(k 0x2943de121c6cb324ad24696630955a94a5e992409be5c82d4de912c48166c9c2c5764094e3c8648c666ab4a148adc091669aaad34cfe7b95e6f85c9fd2b3cce33f4f7649b699)
(b 180
(k 0x53ab4a12c4c724c33d5e5e8e96f9aa5c8a2ab53529d9a992d42d58e16afd4d54d66c9c9382358e48d668a16a7bd0cdf46e7a85884cf66ab7)
(k 0x16a87bdd3537ce90e3919bf0331d4d1025359a6f8859d264cf54d4d53213248cf5352548d5bc24f3))))
(b 171
(b 101
(k 0x15e4a94299455752dcc712981a132f2e43f52f5395a7aa4e5c848a65037d856a6463204b745d2765b342d67a7ca9aef)
(k 0x5cb2495284c729caf3ecef25e8ab4ce327a6f9565696e5c95e77b2c1be6384a2e8da6a868b910353b2d0f3d4c738cef9389129cc78a869cbcfd0ef48b2d0d38d6eb5))
(b 111
(b 181
(k 0x46bbcc727a46a552925e92a927b9593f50d77c9c63a4a57a866fc543bd0d4554e3e81f4a263ac52a15a6fbbd22b7)
(b 112
(k 0xdf17095489fa7f077b84f54891aad07d86a527ea2a79b3c4960686a16e3)
(k 0x911de66a9c9514d699be6394e709de4a881abd0d42d5d7198c37e1a819f227a917799a79a5f2706fc05726694a1225391acd1e495698af7199f15)))
(k 0x53b34c7494759aa979ee679b3270816698f1509556992679aa5ca643bd0253a5e3559a71972b7)))))))
(b 121
(b 122
(k 0x115434b72840f30d5091690a222c83cc35114856a8d)
(k 0xb7444a2a1a558da3cbbd150b78199e1423695a3136cb7848a17ea64690ab5e95e5890a7b9162dcf727c37e1a399fa3f9367baad92524cf154e33d485509b681))
(b 131
(k 0x1034c93e97c453d39484976f7084a655acd0c658902949fa888f208ab4d0f47ca3291454353d6981fd82a52b5eafd66a9c4297610d5a9c628d2d4e878f240956ef)
(b 111
(b 102
(k 0x3addea3ab699a534524294be45d9f29090f77a2e749da0b797b340d2b787bbdfb3d0ef71a1e1dee93fe4e27a34bf5291e56f0d11b7ea5e7297676a42348f23b5214bd8f15)
(k 0xa188916778ef2856e63aeca29826da34b31272cdde4f9828a94266886944593bcfd3e52163a1488827e1a8d26d8e779e4ab))
(b 161
(k 0x6f90a2ddfa209b69923469304435ee11e57cf5152c48366a9c79099679ee6696e19a9933cdf2dd4214586a2afd53a044c8b7424df3a4f94867a264a7868b729ca58aaec2349349e1a14ec18a9fac7)
(b 171
(k 0x812dc59bbcaf3f4c718e6f9de5baec5090263a5e779fa71a9c64a225b9720da992059a10abb7798e1c67da2277b4c445767eb2cc9354609023bcfd659ea45b354ea5)
(k 0x6a9668b3245131cad2142bd9e5696e99304265aa222997da7a19e8177972bb27a8a82869967abc9b7d87eb55de648ef435033e5214552f4a59aa7)))))))
(b 178
(b 94
(k 0x2dc83a5e9e92a0a181bb4d72dd9a7f1c48b2bcf703047166ab5af0b1fe9a9ee8aa8a226ed4dd0747cd533e9ae90a5668b7494df878ed46d252bcd5559421aaa533cc52b5ee7fb247ba4a6b99adb)
(b 82
(k 0x649ef3d294d7334b70c5559466b96eef0c97b956950b17b9da4a9566589eaad8aa1)
(k 0x45458aba2890737cb18a8b15ba5419a4537d0a4595615e1d1c4a3928a136842dae852ac24d5645b15de5bacc8d0a142a2a559460a331b34f52c49337e4ac1)))
(b 184
(b 194
(k 0x5594eff284e33043fd8e4092a9ba1e839c6850f4a692a60b6c29d825a956f904a9c2b5919c652da229c5b354ad1fca12acc942d7138dae3d4db42e1f25)
(k 0x29e7b870d7a6ac276b1d2310f2d5439e86296ee3344d70515392a34946b592bf4e9))
(b 174
k0
(b 200
k0
(b 194
(k 0x10b6ba9ca31eae26289bad5fa6593255c942655687bccff3a40996bb25567199663962468aa409754f5257e9b674840acc11e218296e40a9c40aaddf45304f9)
(k 0x2665f71414ef05bc8ee30f45c5254e0815b897c161e55997716054b0b58288129d4942e1f5d779dab09e64c829d03716054b214bb0d77b98a65a6412ab5539da5d9965b98a1dae332d335d7ec94e9)))))))⟩,
⟨(b 178
(b 192
(b 123
(b 86
(k 0x6aafc2c59a5fa0a5bc0c5497e6696e6ac3c16f0d4b9625082c4970d59cd528491318b15197ef7)
(b 76
(k 0x123591c4b3122819325990b44d2387897244a52849f2fcb17bdf4255765984fb95438786aa64a1254bb245ef69)
(k 0x264b31475fa44bb0fe7119a319465894a498b3254df2fcb781a0a204a5244bf265ee61)))
(b 109
(k 0x142e544c50d02624a9449c2f7089509768f8fed91123f95acd)
(k 0x89b7cd92965b95e4ead2d5038a76e2cd1716f8f76aa66829ca6cc9c3098118d614ead2c39663f87bcb53561c142637b857b2cbfa3df4b343c105aa6795a599be50da4ea37cbf284bd32ccd2dd130b)))
(b 147
(b 123
(k 0xbb2cc3de4ea6a8a9aa2a6109187a9a7b92a408db2d1134d5ee8fa068a9f2750bd4b91e4fa865da9a5197e1d52d3dd3d5355289)
(k 0x12f514615747bcb475275210b7448ea59a5a4e88140c892cca1c3cfe60cd42fe664ea9a12fc3cf5353dd4db48f796c9c5865ab19f2aea429ea1f0b))
(b 167
(b 123
(k 0x15f89df4a31debea273d4850d1374ba42a694aa29622c427d6e679432f294a944d178697e51a242dd664a85898cda4086d2de7a1ac955844d869472d)
(k 0x9338426a8143562112b12b4a5669c3131279b9c2bf50c50d6eaf95e4e850c4cef515d24b6161434e966af14b89a84a91525097a5fa2562cf0bd74a4e8582cd2ebd2b4932742052eaf31877a7546d5))
(b 162
(k 0x3093a48d14cd32cf915630afb3d)
(b 127
(k 0x4d4c92752d43c49e7a5ba2abe8b79a93b031039e9032dc2de7aa2afd124d53a60903091879125f94240996b72765b4313a9b9225a49d2c596968854b58232569244894b4b12dcc1276074d)
(k 0x72d0c35b243a95e559022053a4b93e51830902a6aad12d519291a0a5e9426989ba25b2879fe1270343c225564092672a1ec949daab7))))))
(b 162
(b 190
(b 76
(k 0x17d2ac713e5453ccb7192589574119e7cba4db09d92a8a67b1cbe9f238a9a7998e938c9aa9b611ec92c4dba09d2bb)
(k 0x79c9d2f3a41c8f70e4b7325d26fd542053e6586aadd052a576558ab24c834147345ccb2942fcfe82a7d4f4117e709ee899a6658a93dce931d616a8f727dbe9d))
(b 192
(b 226
(b 76
(k 0x1765899a6f8ff0f49d17049bad2387a567bb240952cc3d765093e5598e598bb31cb37b99b0b)
(k 0x244b329c9f2accb0c93565665a167ba1e2ccbb28c7d1926da169125552390af6a97a859be669923dcd53364e61))
(b 208
(k 0x9121e82882e044399282a4e81144c215ab3244cd49cdb3a8712c4a74edc4488912cd05aa9b6604ea4ea4f591d686a2682a56879b741)
(k 0x404bd99aa1962aaa1e61087962b31c8e2ac9b67e9d527038b36e2aca750b)))
(k 0xd526da5055040394889a3ce0451206e21929119293a9eb24ac692068219b43081aac9cfd5053a14b6a9ee5ecbd1747d2b0c6c93350b25664a16a91aa4993e5099a529625e95265c9ed30d1d55d)))
(b 170
(b 196
(b 192
(k 0x915fa864e942cd354d905fb349d409760951caec9d6cac42a5a67b875c9d43102a147d9a1275f6a850dee6327cc16ca9c29d02a3a065d9463fa5614acd28d22c9)
(b 167
(k 0x47d432fc7109d67a3e93ac48f9425f99a6aba42052a268c24694648b2418d4286a866390d324bf50d261ab7150c812fd3aa7)
(k 0x4343259a829ab0343d1f2069799218e86c0d1f43d9a82d0c43596828a74dc9bafc73274a16697a6c99267a3f1b)))
(b 192
(k 0x4c996145aca26af254bb19eb1364cd3a922819837d19a9d29d271aa669b689992122a74acdb3268aa1d043364e3654e64902192cd2bccb2acb131c5f9ee6c9aa64a9cc2065bdd32db30491334eb69)
(b 208
(k 0x87ab33d086a067a8a9820616aa34916383de2f3d0f797a370d53da418e53c6e1b411eea0a7475)
(k 0x354cd49e2b2f50cf35d55d5643ad3b5765ebe829daa63cbc12748cbe06cd364364a58ba1af7b4cf49d))))
(b 122
(b 174
(k 0x17d0eb97a4a6da9b410cd36562939b72118229eafadb956054ea686c9425fced4d58828562d9394bf2f4d56d866cecbd3552536d7993a432d)
(b 190
(k 0x20b0d42c7558daa7f99a9f1261ab4337d52aea2a859153ac3c1362a7996282a5a548ad3a94ac125ab493af7)
(b 184
(k 0x42e4a9f0499425e953273f8eb4b4bf27cdf538d56db048911342e4b0f)
(k 0x539f287c94304db2449fa09ee938d951d2b354df0db2c5ee959221ab2736d8287d665a3dc29daa4994a489ee448f758d2ccd0a72248d4b4be79a8a58aa50b06fa4cd56095327b4c3475))))
(b 114
(b 190
(b 147
(k 0x454c14d50f3dd5540c9d3e42a5263a93ec9)
(b 167
(k 0x5396286b65271c4135aa9e992e9)
(k 0x24d4ed52f5053249f2843253e81adc3553e3a996818d53651219254b943265682a4e85b557e1ab0b2a52b4ed3344d050e53a94e4e8ff5936d5f2507f87a0a3a97a4f83ac3d92659d31b)))
(b 184
(k 0x69bacc928464b6440d264096e4fb549d9aa6ca4e53ce5364db3ad1349e83250a7b497e4fc6c3561627ca9648e2df)
(b 174
(k 0x14d0c96f9d258cf4751b25f9ee93869bacd53654e6f96f52c952652764c943664a3f8d9648f75056953a9a23ef72ddd26fcb535)
(k 0x87b26b285ad2b09bea1cb4ac8751fd0b574b129e4a97be4f724a14f2f2dc57a4e6a9926dc9429c891c49daf8a76da6a4abdeb24083952facafcd90eb364c9acc6c225b2f7b4c34e9))))
(b 90
(b 218
(b 180
(k 0xa7504bf224072c9aa91266add4d066ab4fe6c952469ee6d8a92fc933041677193b354f692742dcfe6794289a0a7b86fb35132a51b414f7538499b4953dc0e5267b91ab7649b72d)
(k 0x43d932537d690a75fbe449d9aa08c92cd272e4c1929b703))
(b 174
(k 0x92ab4a93f9426cae27bc9c494a95f8146bf8a94b251d54d2a59a7bb24152b36686b304b311ec997a9cdb)
(k 0x64afca73cc21d7e19b4546d2554c349299232443e17251659aa6885a4ebf6f927514b330495539b715)))
k0)))))),
(b 162
(b 202
(b 155
(k 0x35c5d93ab109f5d92215ad52cdaf0b13a80a3a86a9ce9)
(b 159
(k 0x59c750109359c2ce90bb79a026893a5694e2e4b38596e74d0c2464a8e9d25994f59)
(b 135
(k 0x2a49b2b4162f3528b5859aee341c1f576598244ea932864f9670b5ab8427e565a97e2984faccbb29d2629d5e2cccd25cbf2be16ed)
(k 0xa1a9c91404bf2bc952dc27d6613cbf418d657b8c24536d71da22f0b1198dbb49f5a95e459ba4e97e569aecd2868581dd4e4f94342d22b576a2607b5aa9c912ed13315c64d962d1))))
(b 112
(b 155
(k 0x489e7511bb2143461045936756b922122a926dba30c94a7)
(k 0x106f326ca9334a740429ccd3ad068dbb429d06719c29593680ad4c5374d73d446552335ae908a70754da324aa44794856a6ec2c2d6ba90853b5cb520cf59e8d73d4a7a2bfc162a56a9feaf))
(b 121
(k 0x709524794a419a2ff26caf15a17e912bdea74a26e5)
(b 103
(b 190
(k 0x4fb9442dba3950b4eaed192167f8fe395ae769a2a7)
(b 214
(k 0xeb42cf5394769ea42cf54e9d6bb0ed7ea16809c2759ae72a9c42d6a1255f93ed53451b33513768a1b453b46dea2330b505d66b931435ca91)
(b 226
(b 102
(k 0x88bd4ed5053d3e50d3f49ea16709fe759af19)
(b 90
(k 0x46dc276b546dbfcd13942ecb52ccbf92a230b0e542e4aa2a7a98bd4355da7a88bbd5fe7585fe1cb331cf34961719)
(k 0xad3d4a3234cf25c1ea7542c699287abcc7aa1680c94f94353abb46427d7632842518da5690b4292eb3)))
(b 220
(k 0x12931cbb29c2e2ff8ea161fef5949b638a743357253c65410bf335225192a4694e17294ab31d2bced42d3aa09a4b3)
(k 0x59a7c7731c8d464a31f47f97e7aa447f8b232a9c22cbf48a824294e3949150ca72bd3a69)))))
(b 193
(b 111
(k 0x83958f6d51d51312a3b99a9327cff12a66a2e908952cc9b4853f0b)
(k 0xee9d58936eb35c9f2ccff2e4bf0b17289d4d94e769661769f28c752cd061072b528979c2599d45fbb4ff4ece532d26d51da5994a17eed5385cb949320ca529cb14e9aecd))
(b 190
k0
(b 211
(b 76
(b 208
(k 0xb32d459abcbf3acc71ea176b13d62274a327eda46695e6397e690d5589665792e459364897e81)
(b 214
(k 0x252913e4bb2bc505626390b3d4c7294bf48899c2d7725)
(k 0x4a50abb26c8d2542ed5e5a9a4b30759aabb2f97e4884faed668113baa85acbcaf8c9faa09f29885dac4f9266f536c355026396a26d2215e813d57626c9f59c2e4b69)))
(k 0x9f41936bf1252fdca7f97675ab4d10a7769aa4e93613725475ca15aeb68ac429c9d345c6469ba7286ec95ea7fabc46616809d6a08fd404eba89fe7a88cbf525505594ed2f3a4bb446d2b5))
(k 0x10b4eb1c8129431d3aaf2d46a8db3449542c27e1675a6ccd1c56a9108e728b1295aa749ea7f84abacad6887a9169d27c955a82749658bd4e9204a557aec4f9366795a5a9d2b3))))))))
(b 155
(b 192
(b 164
(k 0x4ec2ccd2dc2dd7e63a1693a6caf09d2057e4596663ac46295e13aa922d8e4c9026696ef5)
(k 0x6bb1cbf2ed0143408958bb57e459c66a9ae5682257e71bb499454b7539ba629361ba912ed2d17e5b95e628a5b665369455eb03))
(b 202
(k 0x112eb05fcdeaa6ab1a75b2eb6a1af3215130d74d91a4e97629e9d406160bb76afcb7589350cd2a57e6a926899c6ed35cd15389d185d303)
(k 0xad9396e74bfc524c28984db5d6ef33b42fea24c98a74874ab4b129c9b5bc0c0bf6ea52aabd4c5436062750d48431d8b0316f2979a6a8ea031b)))
(b 127
(b 165
(b 131
(k 0x19d4eb126ca92cc912e44a94e3da227e8519525f48ad4264ce7ea323a9114649b48916ad)
(k 0xbf548feed22cad45c9b4ac5382f85b90d5a9b2c5ae5c85c8eb4b18e3591238aa4994e891173192dd6b0b2162fccb2e4c74a51788a3a7ea36ff0955a9327f94e4b9daaf))
(b 161
(b 135
(k 0xa1a451911940e76758ff394944ed6a5497e07b59c0d4e9304fa3666af1497c85fd4e730b)
(k 0xa1a328344cd124caf0b781a4e8aa1a7e88dd9c46d067f2250b9c82728399a9c8d1fd0746cfd48ad475a86498a754cb52dca945e369da16bf))
(k 0x9d0715ab84b126cad3a42e5498888894a68ab6326389798511244c71730b818a52d47f42c97274bf354cb205e6eb)))
(b 159
(b 113
(k 0x3b493085c0ced3d5225d9fe206a949afc812dc8593652842e02a93fd267a9dac7)
(k 0x7517e9322c99454d12dc5294e5ba0e68c4d3909cc1e1a4f44f56a4ed7507554ff5d5594b62263888bfc14632639762d4bf9ca262a95))
(b 171
(k 0xa1bcc95484e935c79c1c3da164796e6b9b27098f2f0d746a167486caa4af2b4c52d41ec9f5d9226292a5b98e5f902b97a9f311)
(b 143
(k 0x34501205252dd214bcaf44c4655e0a72de327931e4215e274891d57e979aa63be4fd0af97c1d2a16b1b2dcd50a76aabe26ed0bb455073f44ea169ec452a6383d9a31150ca96b96ef5)
(b 131
(k 0x5a91b4cd4e85be45388aad60eed444fd0a1a36d722c7941d4e5ca2648ca72a4b528692a3f1357bd501)
(k 0x1229b384a73b4465eaaf40452e3276a72909c6979aebf1c6769eab70fd2bd0b4a9ae8191b38caf42c5f92671b5d0779820e0e9527d434bc3f52a83a264c9529318e4ac2c4e60683a1653abddad5))))))))⟩⟩,
⟨⟨(b 146
(b 190
(k 0x1019ea0ed2a0a09794c1cdf404bfa6ba442cbf47e0e62a36669be9ebb462862cbd7e5d99afb0fb529565d96a205625483caaca94dc9d41d7e0a14cc7c9722c852d58af7)
(b 226
(b 167
(k 0x8fa5d1708764942e34ccfb25ea59373b5ce54a028fa1e998957dafc2acf248902c5)
(k 0x4eba5bf2709eafd2a68902929cae728437e4e8d9d62e59a7285fa54b53954d46c814a5ceff0e7668c54dccd2969394262cbd7e42848d15befb))
(k 0xf74c9b45d2ec712244ca041cedb3aeb3251f6a09ca8d9ce989d217f61565073edee94a543eeb2b0a4a3e9594891a4e831682a125c8749d0539cc92750345)))
(b 194
(b 196
(k 0x39c5f996718cb43cc138d61394915c65e0a77191a5be64c52cdceff039d4e57c2dc666a1e6f96efb053b04b7669be5a962629c6f1)
(b 226
(b 157
(b 169
(k 0x2ac2ad865c8e35894a57984771016aaccc5)
(k 0x3151f21e53d3f4c50f5c86bc2dc621672984e30a5ad9672f35e4e62bfc061d6cc3279ea7e999c62550b38e9617e5ad95ca1c6a5214914953725cdf0c25ba4a53ad65f01))
(b 147
(k 0xb965a1f272dd1f45cc504ec9d1765982f30b0b2e4ef91ae0b94ea451f29d965aa5687a2ef1040a3caf305e6fb)
(b 192
(k 0xa9a82b733533117264b7285a6809965c891629c6f10e3a598a4c9965d9824a99afb)
(k 0x24ea6bfc2069a6bbc40c29960a56fb43c2fe1e4cd0f38cc5127aaa5665addfe5b50f05aa459d87add4d7988129d37335f72f))))
(b 66
k0
(b 190
(k 0xa72ca4c862c1cbf50d4d4099a9d304bb0955d84e92f4d37d0249c7ca0b07364cb404f137d4f55)
(k 0x6bb7c4d584335e282a03252dc62a02e70f153966315253344d39d021cef94897741101335f21ae40b7ccd79820572df29c2c502cd255e2879c64cd0543cd7335ce9d)))))
(b 114
(b 226
(b 167
(b 169
(k 0x8904ba65926597a6b97f59)
(k 0x4aafd2f4849e92aa5a42cb3942dc95589965f952d704acf5967382deb33d39d33205af170db5090e5fa422556aed17e5096e5396a588972d5ae909374b52f484979973309565ad50ee3))
(b 157
(k 0x1014bc80a468da2e8585abfe5e9521e5ab95590b57fa1ea89d64092e92ae42f559b9b0efb2ccd7)
(b 187
(k 0xb510f285325b952528b75a922d321c142996991e5b96a5890ee304ab8d324396ecb0a9879c67fafcd7)
(k 0x2858327274891cc21df6a72453710f799ca75a0276adc0c2b749c41485e621eb72e5e20e5acafdf725))))
(b 196
(b 218
(k 0x8bc6d0539d071cefb12246d074a9ce5a89a41d1b4bd4e3ed072d44d5bbb4122db9287d9f4895b82fd426d25ce30976497e65935075396a32c332fcb125c9b1f7072d52af7)
(k 0x28483ae265a4a60a1f4154531059909d2b8a62f70a1255217ba82979f779))
(b 190
(k 0x2854d4947d87147def5946ca5876c95078295341)
(k 0x284c292b0e7d1c4311ee34a9c45ac903550fb3fd7e57841d65073fd6e3fdcf414c42d70e269ae099c3934e5255ee236ed38cd73e4f1a09874951b1594a94271bdd3b51))))
(b 90
(b 226
(b 112
(b 164
(k 0x11b71a1e5c9ae4b9bf414c435d564bd413b4f72e54261)
(k 0x225515052d46d0f3655948d17394ed03b542d335d0b32e362864a5c9bef108ba5d319ea3e5faa21428fd65da998bf2d4cb545c64b51f4cc893c58af7))
(b 102
(k 0x5c4699f6739f21f6cb39cbf2d5ef590cb789f6439c642ced3fdcf41)
(b 192
(k 0x7d9eec53344bdf68099ab939c255ee7999ab5127aca96729ce7588f3950b7da02bf)
(b 92
(k 0x1510b96f97e97c9c2e4b54ea1d4116a6c9426faa4282bf5595260899e1d595056ae7)
(k 0x5ab9ccd2a5274bc9922e5f9965c9ce769f6df0a16692e1f74112f939ee54e1d7e49cb32e4fb6f9b4172df5587259a5a1be1caad1b3347cb9e8281)))))
(b 196
(k 0x1cab741ca73ecbf37d0539d2f054afccd2d64a2e4b54a849afc8d37cb553966142bf43cd332cdf334b55bbb45497e5a85fbecb530d4e5998a21ebf39cd745d0738cb51e2c50a79eb2d6ef7)
(b 214
(k 0x494bf3ac9529cdf3e47cb9cf1334495d67998a9d)
(k 0x391f43116a5f83b41334ad83a8f9f666a748901c895563b4bf21cd3224cb0ed759f7412aa9c3ec39c08a28f9d6098d2448ba7987695d1f33682b7))))
k0)))),
(b 190
(b 102
(b 141
(k 0x2173d26663a7a85942cdd3431db64ea16cd91b6525eada7a27b0185b36bcc444f6caa294597a4e49e1729)
(k 0x6fc3d0133ca5344b110b43d535ab8cd313abea8ecd94734cb538ccd33cc9a69a22fcd3334d113e6990eb52dcb12bcc933dd2ed))
(b 114
(k 0x42d2987b8cf737c5c99ed13fc1c49a19e5a93a408e5d2b28eaed1b61370b23e522c8f71d4a52a4fab287126d2716a94b6c81544b14453ad7)
(b 122
(k 0x202b51cc2c9b2c4db12f629aa499ee4b8ea529fe6b9be76a34a324ea89ee719da208b21c6d725d013dcb937d0f8586bad5b69d)
(k 0x49bb40f57e5b9bec50b194b5c3a5ee1dacf3946d3548b559be519b64d3443258a769ae5f9623452a6d9d442e4a6d86abb4e374a229490b1c4db44442eb7296b8af2e5be9d))))
(b 202
(b 194
(k 0x4bd0f4dd0713a6499e5ab14346024bccf87b7ca521e6299258aca85976e30a7a99b64a9224e9775b49154437c8f2797aca0eb01091ca96640c9cb14bd1743e16d7)
(b 110
(k 0x2d5c70f42d170c26f99271b1453a5e7493e8b91a6d8b933c9f85b44a1ab22d4a11e6b2b250b1b664a4e85a5c19383be9d64a4f89aed0b1325e69989a9eb22939a24891a539b6d7)
(b 158
(k 0x29ce538d31)
(b 218
(k 0x939926da4d451ae768d2b143c325da919a24d98a6ba5e3b5b646a4435e5e879a6939c68b830c9533344cf594db4f50f46ddaa7)
(k 0x45d01274d349ce308d4c48f79aca8bb5c2378192bb4c514e4e9f2bea9a8ba4e13a815950d49d313e6169e9b659)))))
(b 214
(b 194
(b 141
(k 0x12301048c3c812ecb1bb9f4a70dabba6ea2a7645d0666a3cbba62a292243e4f2f17287962083538f2b5176e3204ab1f298a7c91bf8916684aa864f0b)
(k 0x57b14719be48d0b3953e52a2f0f4bc2adea539764899ad1))
(b 192
(k 0x16a9d43ced2665899a9892662d959b1d4b29da93901594ed57d77346163b41068a4ab5cd197e1c35d0fb2a4e27c9d768ea28aed2e4c533d0138e4649d0f5154f48e5f71)
(k 0x939730b66dae799a28ba469109d85a4651b1ce9039cedda6ba7a1c70b51cc5344cd95a1e2bf0b51c80a768799a2d68eb5bb4c5938a79c77135d0f49e470d)))
(b 208
(b 194
(b 141
(k 0xdb809eaaf9a50708f7aa037748d270f52eca71c98e599b64e8f21eb0f41d273490f29d27324db40d4c446ee9390f1d4914c4ab34a0f2f)
(k 0xafb8c2bd8af50af7abfd014bc7aade729be193533d4df238649c7534bcf537d3f0f21e09d559228129cb161d2f7a9a68093ed1))
(b 182
(k 0x4fbfc3ad9a679a70f0817aa8ec5047e05ea759234bc9123c9f40b4411ebb9786923cbb20523ad84fc8cb923d3b0d25d94e40cbcd179859e3753032a9c91c0864a7c3940cbe7ad7)
(b 198
(k 0x49daef30d73d4c979c8cdb51ce9)
(b 192
(k 0xbb9b691dbc918315ea81a9a4e14f53294913252376bcc3ddae24f0d4fe5e9d94f76838d935391ccc939ca1af2756d375dcf5799b636e460c953bcd335dd5b48ddb59)
(b 218
(k 0x13749d23192a1a4ea39d67494f2f0b5244727493a38849a8e4d0d4452349d0e5273cd4eed)
(k 0x9114e26bb4791f49d35c16aed38d4e58922629ae51067cbe1e71897a4e91274796ba6e5389ea9d272cc9d768e43acdf879c6164393cc9d6b86ad1c9735ccf50cc93adda81))))))
(b 194
(k 0x1a2f541d27404e31be499a25298a3a93a71c3c193013d5772051e6da4e12b014ec4d274759790f1d48792236a4a71aee988e49d13e71a0616d7)
(k 0xd706bc06a697ccceb143758db49e66ed1e685b2a878d274cc5475e53d1254be1e0f557cad314bda24ec8da9e98cf52549cc0a4e9892225f3d40c2daf11))))))⟩,
⟨(b 121
(b 96
(b 144
(k 0x3cd4507484394a290a528e9b26b8a8c8d2197c0c81)
(k 0x21b51494bd474810d7829165497a1dccf43ca134ce35794a244e12f4e5285215aa34122a169a1e5a87b9d4b9284912d48f6ba3e6ca6c43e5223c5a9867295e4d9445ca475181871cbdfaf5))
(b 90
(k 0x2d4710e15a9528194a7e92940cfd509caf54341d55ab496a868da408d205da88da348950d6ba6c3955a50a3a54a06db)
(k 0x1b6af2a4a30792dd36389b651ab48910d3c96e10d26a7cdb4696230ad428d16449ea3c9366d8810c46d102869ee615451aa1)))
(b 141
(b 109
(b 102
(k 0x106691b428a0a8a89a8d0a236a228aa548f)
(k 0xd918516951b49b0aac550d0832dc69869c6610c5114aad4db036a1a611351a16a7d3052a45936599461b50d124b740a840fa419ee815087d4a94a478511c46d20536bb))
(b 111
(b 180
(k 0x20a4d8f25b8c27d2cc26ca220b0b2dc72348c29504fae6966d88598d595a64e4da745b9224e8c2718615964e8a8f75050b4460a8d)
(b 144
(k 0xa4c2d4f48c93c0c9d3dd21)
(b 96
(k 0x10b3f45141d0f545214756514346a16819eb0510b7ea2287aaa8e8a281c9c92a160a19daa2631d45138e0628f1142dfb4b)
(b 192
(k 0x792ec42cf52d9c6508c238a54b30318e52a718d2a7)
(b 216
(k 0x1a4bb0f5948ea0e4bb818923d4bb1262234a543884fbd449164711c86a34842dea6b40ca53b4ea91081845111ca342229514469094720b3a7e06378d279894ca1e4692349aa7)
(k 0x12afd41c05132a9c9b93c0cf52dc51e2285a268391a539c616e911e47d23475050a9c3112a96469372781db515))))))
(b 105
(b 95
(k 0x911034893ea398c2553e5103948adc42e1e7ba3a54606909fa75)
(k 0x3a93739451ca64191e14c8323e4ad543438ec286916ada927ba86a124cc70b0633352245a1e6093e3abd4858769070342e9620e4e7e888995252562aa7072a9c7d8a99a4e8ea7ba3adb))
(b 113
(b 95
(k 0x1b47981a8443e0a33a74b727c2748d1760a1756e368d291)
(k 0x82a450b20c40e168b3d4db1ec2466b7a9163d8456472f50d0d246df41c8b46835bd52b50cc14347aa070b38d27318f54455b37d434ad1f41d0d4960aa1))
(b 101
(k 0x93c0d4e6d9163a966cd24c73274f533cb72ec1946d13576469b6869fad509f5d9165093a539fa9b)
(k 0x4691e3aa44a709a5999e45a1a3a96e9f254932ec9d012b558aa9c8128c9b6999e1bc79134a31b4369b68159848bd41ac611b4728d4948126d6ea1))))))
(b 111
(b 149
(k 0x23492a0a8791a3c9ff1527513484275fe25eb0d55257a963110a94e8c63892a58a423c882a74f72451137d1b0d)
(b 129
(k 0xa749c436873f4551111a89a422e9724aa22a53f50b046c86ce33a2693c3c1a54e5d9420d98bc34f742c5b3b4e33f4a14aac4859ca94a368ea0e21654a8622899faf5)
(b 153
(k 0x10b9795c35a9412b2f8189558a167a9fac32f4b9)
(k 0xb143c43cb92951a02fc9d4acd1dcad2a495394df3654e1430d6d90d364a13956285bb41426f4148b5c99a57a164f9b65291e589fa0b788ab2a59fe9f36ce523db2f5))))
(b 161
(b 102
(k 0x113414d9057c14a925a2a58922cf0a15293e54982d50675095a4893e4e952cd)
(k 0x85ab4912eca1334d51266a8d310293a9489508799be50d0d27354cd294bd4ea34142a5275aa295152245991a44aa47567b6c40d2a39881a24c138ccf509b6b1))
(k 0x245ea5794e6db3ccd14ed526c33d5e6a99a569367aa4e5c85c91a4aa4238b3ccd384d9355529d04fbd54e499aa709725681eb2761ab4e11ead307aa45be69ae53a0f669a9cb9384cd3554aff))))),
(b 184
(b 122
(k 0x36cff1fe6a9a667a946db14790c142c8d5092a5d96e51860c94a536d4e24aa140c9533562d71264894a588fa4686ba9cf208d50b5ca51a4395ae5e95a34ac52ab5)
(b 102
(b 141
(k 0x56a5f3d37d752542c55687a3a60d241292abb16183a5e8d9be36d4338e4b2908dc0d62fd)
(k 0x52bee3666bfcb133c5095e4099248a92162fd669beed1a68da0e729c21a6bb3f4e1979be14a2f8fed33b4ad23cb166ad421e92e552aa4ad27ea7a359021ecc13b4b12059ad1))
(b 82
(k 0xaf24c2ee0e71b44df334ff3842dd426f922c508b5b95e648c9669d2a5046aacc95b99a518e333562d7)
(k 0x287255d9826f99a8528c0c61d668b27ea0e9123427ad72353542c7f2d406b3f9bc7d234729aab522b716e5a942528d26d85a98d032c50f0b183a1e818395b944df5da5479))))
(b 226
(b 121
(k 0x1421df0d3e525559668105aa361a87b1d0310355892c0d0d4d4fd5b9b645c8d36dde91)
(b 112
(b 180
(k 0x66a942856253922ed394ef42c8591a589de3c876b34ef3954eb51569a8e32d4ab32e16528729f4812ad62d7)
(k 0x1ae7994a76a2f25087ad54342e7a8dbf42eaad46d22236d743cff294ed9e9be09356bb4a52c453b5c7992c0d35))
(b 193
(k 0x1de87a2f250cd87bf4df46cff4a4f3053b5e362c92ab39bea19c67c8d7929e703)
(k 0x4685ab1caf4a9be0d777cf443cb57cc94294ed66c0c34d6a689ff0d538d70e3929de97a52679630b24b174acfb3fcdf095c95da7d99e71885c954337daf0d31d2d1b))))
(b 220
(b 170
(k 0x65a873d10f2de7a8d95e15364a3e85cf5de812ecc7)
(k 0x35e167fa043eeea82853b0aff5b62646e1e1b48d2c419b27aa9aea783bcd4536c48b0260902f9081c394342cdb29d8e10b244b5318917fa4f813150f0c97f9628586b98cc353a05df1d))
(b 162
(k 0x2c5252acb74750d127919d226a9c41e3a91a4e82a4a7ee0429dfa24b05384ff64a3a2ab233f51d939d281)
(k 0x2de4e16e40db51b37cb6c9652f305ba9eb211aa529d8e749030d10286871b244095648ab32792a1efd)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x80000040100110000000000000000000000000000000, 0x40000000000000010040100400024824944d0000000001000000000000000000000000) ∧
ClosedState 279 (0x10000000080040100110000000000000000000000000000000, 0x40000000000000000000000000004024944d0004000000000000000000000000000000)) ∧
(ClosedState 279 (0x80040100110000000000010000000000000000000, 0x40000000000000000000100000004024944d0000000001004000000000000000000000) ∧
ClosedState 279 (0x2000044100110000000000000000000000000000000, 0x40000000000000000000000000004824904d0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x80000044100110000000000000000000000000000000, 0x40000000000000000000000000024824904d0000000000000000000000000000000000) ∧
ClosedState 279 (0x1000000000080000040100110000000000000000000000000000000, 0x40000000000000000040100400024c24944d0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x2800040300110000000000000000000000000000000, 0x40000000000000000000000000004824944d0000000000000000000000000000000000) ∧
ClosedState 279 (0x10000000002040100110000000000000000000000000000000, 0x40000000000000000000000000004004944d0000000001004000000000000000000000)))) ∧
(((ClosedState 279 (0x2040100110000000004000000000000000000000, 0x40000000000000000000000000004004944d0000000001000000000000000000000000) ∧
ClosedState 279 (0x40002020040100110000000000000000000000000000000, 0x40000000000000000000000000004824946d0002000000000000000000000000000000)) ∧
(ClosedState 279 (0x40100110000000000000000000000000000000, 0x40000000000000000000000024824824904d0000000000000000000000000000000000) ∧
ClosedState 279 (0x10000080044100110000000000000000000000000000000, 0x40000000000000000000000000004024904d0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x40000c0100114000000000000000000000000000000, 0x40000000000000000000000000004004104d0000000040000000000000000000000000) ∧
ClosedState 279 (0x400002044100110000000000000000000000000000000, 0x40000000000000000000000000004004904d0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x1000002044100110000000000000000000000000000000, 0x40000000000000000000000104004004904d0000000000000000000000000000000000) ∧
ClosedState 279 (0x400000080040100110000001000000000000000000000000, 0x40000000000000000000100004004024944d0000000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 86
(b 202
(b 161
(b 246
(b 123
(k 0x1aea727c9513d92a8a90bdd1d26e8192a75a1247a1a8e89f14e308e6b123dca49481185033ad42bf02ff26f342e4a89a424de2a8e85505fa0c9f53a0418d42912d61acd)
(b 179
(k 0x10d11d86bdc869428eb3486a3a4f503434f3474c2849254754f40542bf)
(k 0x121474ba85fcf52538e2aacada8e8b510e50afce50835f93e52b34d186a9c142f361d6d92a269084067a84afe2a8e817f5f30a54851ee5ba5c5508d63adaa12da4197e719ca6c9c268a9e1ab1)))
(b 180
(k 0x2d5431765996b0b2dc142bfaf9ca8e96ac91762550a898e61548d0c4815084faed072dcc74bac452d7e39592549a25a8c9285131928e99f4b3ad624bd4f103275b417e4d40c75135c59aa7)
(k 0x2fd679ecdd4347438d13cb864b342c57653a3a29c59c391abc9d2bf9ec556d3cc18f0b29c31dd664d64e99e9e703)))
(b 141
(b 164
(b 179
(k 0x53d2b47d0d21e8fa1b274c52516548a1a126912fcb1186da36a4a98cdd170d9184a192a637d)
(b 143
(k 0x27ca5abe5f98a67942b124423e4a9799e98a1a4dc9f2c4b729ccd436be435110b15dcdc614c52548edac9086c44ab27)
(b 89
(k 0x4966eb6a2266b2433b539b8c2c6d0c309a28f9423891a86936488d1185935f)
(k 0x93d7c508f94954e9898a4695f49d0d634d7535b411d8a4f886ad4c94dd7d29ebe4364e21f2718a88a4e8799a4fb243988e7299250ac6db2f))))
(b 167
(b 179
(k 0x23aa7afae347d2f33cbea4a84c5d0f15f9ea4a84ab6aea627cacb37)
(b 123
(k 0xc511d099e93d81cbd7d4951110d4f66e92acaada3e81afa495033e50dafb6418b656367b1d)
(k 0x47427c9350cb32d4c37ca22a72350d11d4f503a5aa697acabe884cbd8d0a77ca1b1d4957d10da598a8bb66beb1)))
(k 0x26e97a869398ee50e563ac461ebe919c647a76b2870aeae36355f8ea9c57cbf675c667b229b9beaeacb0b)))
(b 181
(k 0x22abf4c4d10cf97c34a512fa2c446696a5f9cb1d2da4752f5b55986a62bea4292bdc4f56a0b14b9933d1be589c32f42deef90a1ad5c2759b2939a264864c956d29d2772a16f30e5309a6989c6e9)
(b 131
(k 0x11d53bad3749c8f45c9f11d4de0ed348cc537c7283a69651acdbe5892a6c927058c2d2a43a4f372842c69e97d2deecf)
(k 0x12f384f93a50134c42df272b8c37d9250936142df5f5d29087bc842fdd2204bf23d9293b95139bb14eb)))))
(b 178
(b 161
(b 192
(k 0x50abaf71522b2951556af50a35f92ac92dc625437b92e6496a86a3ab1)
(k 0x16f474855d255155641b6062a84ad1ce949e1aacd342d52a2ac95a6903634b546d6e1234d2dc40d2ab52059a102ab2eccd30eb72d4aca543251d97e35ef3d))
(b 171
(k 0x3a42568ec467abebd507)
(b 141
(b 167
(k 0x13d062ccd6526e8bcf51dafac42c65e27e6e8ea2e9199ec913392a8ab2a9a5955f4de7af51654f9f22beb3cde7a8ba6290a3b0b04bebe9f45e7a8e8b2c1d454dd3d33c2c53e5f99e83df64adb)
(k 0x12512580892e3622a6a165360627e3af5))
(k 0xa6c35d26d9f292c8c12ecd7a93e7c84ddea83942b131448c952c65e254b12a49f25e9690b3deed1))))
(b 218
(k 0x21ee10db63c75474f44f52221f3d51deb114dd313a4f33b41a52206ccde66799d697a478d09eb5cd11a52287bd62218e5b94e913cceb12fcaa4ac08d2ed2661a74d1435df321)
(b 122
(k 0x181092a6eaeb5cc5c692343deaa69e6759ff11087bd5818acc4ed023bddae3e4ff38d4e30ef7a1a166d8b2a9aa762d1d5e42c64bac69b033cdda3dcf938efb21)
(k 0xedcacf46bb0e4f5793ad9d3ccff3a6ba092bdd02d73a4eb3fe8b111255e5e6718df74a2227ad748cd1535ee534b741ce9474f776c8531)))))
(b 76
(b 236
(b 192
(b 161
(b 202
(k 0x3cd032cc71424ef45450b068193240866aeab31c62ac9035e12811c70e4886aa04cd35c9f59c2c12aaf4098e819de60922db)
(k 0x325e6ae9fb7142d874550310b6082fd83871c4913d69aa2992b8c24515224c9828182fd82f584a4359))
(b 141
(k 0xc7454c156521204e52866382856264accb731e725fa62acbccf9182304992cc9bc2dee72c2458966a998ec39ea2c53943ccd486166dbbc27281334b53052afd)
(k 0x1454e5093f4ef1ca77a6ea1926909b6c52c4424c57ba0e69a02859d694881564cd7a833dee813d491335de7eb444a5ea63a06908f716264bcc7136e721cb534052345d2f36d0b192a9a1739485df0f)))
(b 184
(b 202
(k 0x226a159bb4e5244eb30476881bb491669be639fa850e574820a148130499245dadb)
(k 0x12b2f3b4df41ce91927a9be7492b4d06be5d458dbf5210ff5372e669ae6d9f25f8a8be52a0d748bd56f29048bd4b14283b65f51394eb6da42c7))
(b 208
(b 178
(k 0x1da7b9deb33fcb5234c11da20a45852643ddae2bdda589fe3a5de60a143dd32db)
(k 0x24739535872052179db4488910d7599067f9558515e8594a42ef3b4c736c1d2b72a858ce4ef4284cbb4f73bc81245b6fd))
(k 0xa8b1c1e5024884b2930581154fd5d411ac736c85030cd5990235d22709333936cba95143d2a6685461f0b778ef90a061c6810df6897e6099a5ad4652f9))))
(b 141
(b 192
(b 114
(k 0x7ba7d0b2850733c713f4f306ca7dee729e647b2442d1e799c2839b27e884cdd51514cf7bac41b52a6d9b24b9521029f50932f5)
(k 0xdb5fa941eec11c4c71e8fd31cc2b11b4a10ef4a53938d02b7214a91e499079b1c71206a2ac8a8a1681bdc1c46145942f3216721032f42ddeb3))
(b 208
(k 0x122889ee60966f5565214e4e5139489367a96246bcc4cd294890284a7290bbcc70b1779928aa151d088c75ee8aa5263911245dedb)
(k 0x123510b788a6e5da1646ce4996144a4c12647b9627792985accbf9ca42f9048c46722ee434d0f994a161e951a6ae2ae90a6da227ec542a30336cfd305ee469fe59909444c77a8f7305f31d)))
(b 171
(k 0x1c721aeaed293bd090e5849ea8aa3a09f7aca6226698e3d4d342521779c745)
(b 181
(b 208
(k 0x2dd225f99a9ca42f32051d1aa6d9227ac44c730e247714bc7b9ca97d664a6d9d21a3771eb531665dabcdb4be52192f52d4df31622ef)
(b 202
(k 0x4a4910f3a9a16809ef25615113f55d474db1821632f1c4c95d8ef59932f91d672ae315)
(k 0x1de12fb8bbcf94864a859b68ea2a749fb5d4a47ca3a8a9fa7798e09f5d99e71e1cc507aa45e75948c3be266c9c7294764b51)))
(b 131
(b 201
(k 0xef4abd4d324501314df3349f2424a9ca589251b5decf)
(k 0x15ef527c5289ca047b95e4baecb5589fa8e98a4fc1d01074acdbe759ea2b2f54ad1d485ee4951f485decf0cd7aa3e7793e1456facc9941c953d59f23))
(k 0x4f9ca9137cef354db0fd50a0e9098e77b8c6d9d27a95937d4241d2536dca7e8e3778f73bce93d4496a28aa66a289990b966ec5))))))
(b 202
(b 161
(b 192
(b 102
(b 127
(k 0x6ba848f32440a943bd0e4792ab11594a8e247902bf)
(k 0x1928f284970a35aa1e60902d31825a9a2579327094a87050b25ae719b26a9c24394a0ee41b5cd5394e15f95e93097284f7689c614695395925f840accab1c49523c3ce86a2aa6aca0daeb1))
(b 144
(k 0x265424babc4aafcc72d4c12442958e5196648c0c1026d5995e5a962ef)
(k 0x5ab34d3122bf2bc2daa1255434090a608e25aac427ac54086b9735f2fc8f4996a0bf48db54622a815881226352accbf1c4952659ac9)))
(b 184
(k 0xcd074c0ece14ed721657972fc55e56c6acea7a2e2ceaf31d534dd4f106bf81b6c29db650a26819c622f0b36ce922e81a9d7f3d)
(b 174
(k 0x12ac728c9994649a5e95a26a7245b74d14f59d438ba26919c73d)
(k 0xb58dd1d654cc1428d2c4a3539024cb6c1628365d4ef306db3ce335e4636e265b962a185fabcb719a5896ec93442da817194e89a862f3d0e946e7a83a2709))))
(b 141
(b 164
(k 0x4ad1f2ac8d41c6d23f4342d034c4879326691a5885f962fd23d03539036d0b1409464c823dbe996497e6388bc2d672fccd55d073640ca932c6be2c59285a3d4f25)
(b 162
(k 0x1250a2bf4b13354e97ca54d2a6979fa3f5625b82abf53754d2f33d4f3d14620d4f4ed4e1ca8f59b6c126b3334952d4b12dcab29e7a10171a9cb72acb91375892687a9e66ace4b0b)
(k 0x1928bcf52526f0b41c2ce2e2171754d073164a97932284e34dd6755d2f315239ec0c5092a1927b91a638e2bf5193d15f9eb1d2947d0b1c51541ccd589254dd4533d0716240926a2b8d1553932fd)))
(b 131
(k 0x2e5430ef6f9464a90272b24cd41cd31eedb09983966879466996a60ba419ef740982b1092bacd38388aa7b033ccef6791ea7)
(b 121
(k 0xe550c7b9de6f9b279877c3dcac928431cef91b6c649564c94213d40c8dbee9)
(k 0x15ecf3bc779e67e9b2a70ef6ab6c71ba43bdc6c919e839a6206fd324e930515719c213d71bbce53dce924af30e95f9c7033861eb5)))))
(b 178
(b 161
(k 0x89d1d1540c6699277a164096e589d2236ef2d4a17bcf4c12ca206a135448afe16acae23886092aa12fdea2050b40c912d59325)
(k 0xf73a4db3850b2c4f529441dd2928a6a7acf7b855a042554691305ead11297a9c283bfc7a9de959025b962819822dd5d534599328592b251de5f92262aae678255b35f8bcf5eed7))
(b 184
(k 0x12350cdb10f7a9ff310eda7a8a29c206bec0b8d0361d0b92a36a1bf4e909948ce33d58a7094a66860bd5a21b7074961e2867a9c7973e5fe09964b2ef33e4c10c760a1e66bd5af29)
(b 174
k0
(b 194
(k 0x1aea7244c115e97c3cdb137539fa4093248956609eb25029e4687894813041ae9945d927ac95e66d9d21c6a72ccd11be7aa46912ac2ac9134a566d9c6d777d14f9)
(b 198
(k 0x3cca1aba929225b92afd3a442f022468a7f8d287bbcc1)
(b 192
(b 170
(k 0x1aef70db628816bb8d0b0a75a9ae25cd72fcb145d07315ee27b714dcd70919ec8dc745)
(k 0x25f0f29eaf95e97840b1647451b61b76f2473d2c68aadbb4314f324cd1489da588f747c3dd7148dda4798a719566fd15df59))
(k 0x246c5a9c1aeef38e4689dc587)))))))))),
(b 170
(b 102
(b 141
(b 192
(k 0x50b04b547c419761951b60a96658d55aa3e64d9cf726ce3)
(k 0x508da48c0cff47c50a7a2a515295056093b4308f9360695a6ea1a3a87bdc32d5d49ece5889d5496a8ac6c5a60636a867f9025c54b454b16555d414512a4ad2d67b11))
(b 127
(b 111
(k 0x4154b434dd5b59c1a686b13d41962a2691a38a0a5bb4c236ce378ce2693a3891ecb)
(k 0x3fc4bcaf2dcfe2856240bb4f507b608824e92a489324686732cb723c913484c96eed0ccc221e611a48f0999e906339828d22c9a3fcd31477f9aa8fbb4fb3d502a5))
(k 0x6abb4a5324d338c7f16a769c6222b53b4e39d88dbb4de4452f43cf738ced3fd969513d494b132d1b34d2f768294d332cca4891a26a1a390cb6156d4353d1c984c15aa84d1)))
(b 112
(k 0x142a5324cf0a1ab4c94699e85a4a613d42959e3dcff314f51647550a04b5050902ed1c96a294659c67699e69a36879fe394aaec49cd532dda6999e929ea03a951ea659a6508cb668e4c52356a91)
(b 182
(k 0xa111d2e5ae9d1a23699e628fe509ae19a4135d594ea64b51020b2c09029f43cd12d469b6aec09b5cb5d3e3259e6682757254b5cc5334c37aa4a10b86b5cf50337a99246b356a91)
(b 192
(k 0xa376a84142c97699695040d0d764e94664932d70a1274bb40864b15325a982182f533cc94aabc12ab5608634e9aa569922b4d135d322d4c93d522cd)
(k 0x11f0d74886bcf49d40bdc52834ad4c1488c23894611f6ba74c924502cd1f620648bb575274f5182d70334887aa193a95a1a30ad59a40d1f2750f1035db5c4f5c65699ebaa56b54ddee95)))))
(b 178
(b 192
(b 112
k0
(b 144
(k 0x44ad50b41caf0bb6b96a44bdcc5)
(b 179
(k 0xeab328c952d49121eb0c444e9666696a16b4d285126b86561ec0d754d35e22390d1a19ea87afa8f99671)
(b 165
(k 0x122b54ec28e39a196a5d8a9ae52f48c451f)
(k 0xd73dc43cf74c912598e248a8aed09d88966b89220fb7bac419ef776a1e6bd944c912488a3c8cfb4adc443e5e7dc44721ae5899ef72e258bb52332ce343)))))
(b 112
(b 180
(k 0xb546bdc8b86b91b717bb242cb3a7b840d1c9123489b896594d0c43cd74891265881bb4df43e86314cf43ca50914aad413691b2b5dee16259615815660f3518a529a6659125d96ae9)
(b 204
(k 0x36964b30741fc9b1ea04b522494859deb9d42e227ba444a5222691288a3503)
(b 72
(k 0x4bcb13b50b3d50331aa4ab30f0f7b8b0a87a167aa068d0c24dd71123035997640a533510f4c9027694a44a3e7f976e9)
(k 0x1363ae7441254e907b964b340d079a887dc54320c9f32d3242c5aa067f98a40e5e83cd522748948d))))
(b 182
(k 0x132bca56b0a279d2242a69f7aa441af47c4a266a851cc75da1a5623a81264914aef204be668da1e74f53a50bb0a741eb0f27d325a9661e8325663d28502658f532d0f5d8c918a5abd4f742d233d)
(b 212
(k 0x4097432522953143dd854a883ab4c91eea15986fc74f7615033d5074c819b0b59b5d0737cbcbd5226d0c56f841369034a86f9ea4fa0e413dd3216b0b3d5594882099ab12e4af3a4c53d5029d)
(b 222
(b 167
(k 0x4359265abe2a5d285867d0d62ed41ce1185b8a16beab2d721a589d227771474e9a1b1416281574a9265aedb)
(b 147
(k 0x9d26d2925697a3ac927a7f9ae12b291653af51175a93a4098ae9)
(k 0x11a632cc2d4c236a245aa5e4aa2a1fa441a73ba19b67a9ae991824893a689da8118a129c2c753b254eda191d344b57a827502449771d40db707)))
(k 0x27a81c142d5224e8c2285034318276a1a4ea1e3b4f545d4343d6adf28627aed384fb43e1af7))))))
(b 114
(b 182
(b 141
(b 102
(b 72
(k 0x10b3fca5364771ac8f09f40d476ca16625968ea526320626d291ad3eacaf233a3a1267704d4c8de14a6ca5285972f)
(k 0xb13fc7f13abc8fe5928413625b4a429e8aac0c9f43d32929943f8398fe9eb549a7f87a14a4d3fd3a929a41a8ca27b554a49a81))
(b 228
(k 0x2849b0917a98c24a993a8ba4d93a9f2c44d8fe23c9b175225894a0a14c962479347f244753eadc0b15bda50d18c7f4a4a210397894cb1f5329514a4f89a3e84fcbd921743d135360ea9f3dd6281)
(k 0x1551d49d2c29eaaa814344ca1a4a8eabc8b1254df4ecd525)))
(b 111
(k 0x87c86da53a4e6b1ea5393e83a847a95e4f8ba328d2b90491d4599092f5a43e8f69d4941eb69979d53d288ba95)
(k 0x29d43355034f4b93d450df690a0e7a9435ca749a850d42d31acad3550f53a265c9c26f853bed1743cb937dd25a53d7a992ff03fe1e675c9ee51d0f34d074a922d1)))
(b 112
(b 141
(k 0x42ca75c52f4d444f0a6fa0e5264a3ebccf74842c5da2c5ee40a1694c340faed37c53bdd1b0c93b91e4d9272fb8858a549b10b47936a71f6821370b94a6b03)
(b 111
(k 0x40d0d17446e1b211d5153a45894e48a8424f0342c729aa92aca52908595a464d65714a535869ea435d295)
(k 0x7d92ab11aaa726cf53a4749a67197a6a9b2709927abfc64858c958579892d650786850a9cb133cc937d358184ab3dd2ed)))
(b 192
(b 164
(k 0x1414852724f590d7ac9c435cda50a924ea86a7)
(k 0x82a82952e4fb35d615c5691b63e828b252a4ed65272e2a48a8a1687a0e951f47536e8315053c8cf74bed20f55c9ae3ac8c6c8c23e8da448eb2f49ee22a2ed42d6935d6d49e8303))
(b 102
(b 141
(k 0x4a5024eac2a0ab3073dc41a3634a0e7b85926cafa0e7ba0c8da3c7f328994a4614152a1531f3fce34e8a09be97e551b3dca91bf2936c0c1a6eab8a7a8da826d92b15)
(b 92
(k 0x16b1b939ee15ad129533034140c6f7ac9d294c346faaa83a1b15)
(k 0x196df3dc891966f9ee828c654c8487a272f45481a1e54a2a76a0e7b9befb0a58d9be6c9aa6496a589072d44cb2cdf204ca24ecb324b134cdaa1)))
(b 92
(k 0x37c33e4e659ae57a9294a0a25eed3d4cb35dbe13593dd60f0314a16b65584e90cf595a5ee9486383a4f0d0df5564694a0e85a6a74a1b15)
(k 0x42cf73cce94547fa3676932459a216a9f7b9ae045ae5ea64c0cf36fd843ce0e509166ba428e9d2869035d4e9345ee09b7fc9cf543ced325be6d093ca4da1e9b69e93a8e9d290a1a3a5ee81))))))
(b 194
(b 182
(b 82
(b 125
(k 0x31bd56e50b5c03d52d553d0756e5891aa73140c353a64b97fa4e2bd8a58a74cf)
(k 0x1ea9d4f50d314cf0d79e93a86a446b850a747ab5cd5344bd33d3f5516d53a7a6499e41c35d926694e4ebd4d537eab0f))
(b 90
(b 181
(k 0x53c5ba0f6d1b4ba9fe7a98b3d0216f54dadca937dae37d2f5a8b94bd8b55)
(b 203
(k 0x9b6bae4e14bd0b344a529c42d6e6f87aadc8d5b4a79799ab507aad4b96f818c4f4db5c4d9eab533d6e46828add4ecb)
(k 0x3d58b554bce13450b0f597a9e9f9729399e62ad4a7113939f66b94e18ab735ccd29c6d275eacb)))
(k 0x16a4f96e791d45558a9d8c92bd3d8797a6590333cf5354c92941c99ecb368fb0f56fabc8b2f51335d3a990aaad52a32dae7d827dfef52aa9db5c7a96acb3593d3fcb52746ba5e7f9975587a1aa7)))
(b 112
(b 90
(k 0x10f29cc950c35dfe97a166582d617a17ac556d4f462a76979556b9267fa162172f37e1f0328635c8b2d55b415be53a170d)
(k 0x10362996992943d0c9434d71fccb4c8ea792d43588f26ccb364a52d5ae86a9c528831accb5a9ae59879a1b0f064abd8a8594b034c98406b1fdfe24dae30b2d4e62992508ea81))
(b 102
(b 177
(k 0x1aef30e3979a24c99630515574996bcec6c9328295e8eaba4bcdb8aa1b0f21a87a2a455a242cf36b93a81)
(k 0x8168b4ccb0d3535fe82a94b129a65ad487a16819b265b5c3fde61326b185272453b81816b0b7ad562b1b09dc0d134350f455964f99e7d86cc0daedf))
(b 82
(k 0x19aa1274d743449d3e244db33cb18a95e35e1a2e4af4753b0719635d0d315720ea9d57a3a87966df)
(k 0x1223d0c2079629ae515993a103144d638a4260a3b4d41d0d43d322770341d0d489b4145071056a2d4df3fd1b41d22349323081eab566a449941e06908196b548b7d07869d295)))))
(b 90
(b 218
(b 182
(k 0x35b5ccf23ccb2dcc31c26b9f625f2587b2416b47869d687a2632ce14bd0f29e4b2704fae5ae529556884f6a69f6284965e0b96fd16aa4fd1c1ccf4e15e56af5)
(b 188
k0
(b 180
(k 0x2a4ed6fa54db3150718a4a9361dacd32e4e1b5b7250b37696a65986a7062bdd25089928d67b9265a98aed648c5494495925aa36ed41e4e23f1b5855726cc332ccd08fb14d6f741cb53ae6ab7)
(k 0x20f273255144d0f2744150f545928da0e18b0744d0f2de4f25))))
(b 182
(b 141
(b 180
(k 0x1471ac8137d333ed03)
(k 0x49e067fa569d2dca71437fa5670a667da1612fa7e3d9151d3b81db45384bd6f2713f51d2f5bc2cc581a8695822c6ba9a7ca92b45c87d42d2f18d3654adc919c22ceb785a8e87ad5eb55))
(b 197
(k 0x7ab443d5325b992ff04eae49f2dedac50cac9c9d819d63ad0350c49d9a4a96e4f98af5aa88a9d6f5284a73164ab5)
(k 0xb524e274cb54deadf42cb7086b84b934d6a8b9a2216eb344b9274c32dcff295eacd1be879660c37ab7d8afb)))
(b 174
(b 112
(k 0x77719a66599ab525e729eac50b3929425cace9e9ee6f887b24a797bb454d2349d3b5351b3dee2189c2cbc8ddb53d43682d7)
(k 0x192c535cb3255271da939ea659ee7985ac9cc5224b397b7c549da938ed49e824ca163d4c936d0ba6b34689da6b90b5c4f79389e9954d3b48d8a932a7))
(k 0x24b0f27a0b543e17413d64a7f9f66d9bf153dc66a2ab894e9398a494a937cc50b5a1a4a6798a6f89ab7dae53ade830d))))
(b 210
(b 174
k0
(b 82
(k 0x46cb73150b142196b742caa87b073fd4e6f9d22f4b92bcc54ad0f4ebcd1d0cd9054e4a8e237e7a35db65b94d29d412dd712564b15)
(k 0x43d32f315a2ca9a5a92a44c5426495275fedf085c955a4e92b0710742d0f799328e86bc6d0f37ccb4f52541e2aa7)))
k0))))))⟩,
⟨(b 141
(b 226
(b 192
(b 114
(b 97
(k 0xf5359426c932950845120c81062478d641964551dc778fe58992410a1355627a8feb3)
(k 0x589f48116e63a94df08f54a64589de568fe479bea12127a93265a163f9293bd0940cf74455a40d09444d536484bdd6295))
(b 110
(k 0x2de0729444df087b5536589c6c73dc4fab21056e6fc2499a22879f6a9847b244d916ad15a9f2d616ef)
(k 0x612c4859420f479889e684adcfd27c03d6d8f27a8c2ad1fa0c3018aa1688897bd4f2b54a902c7214669025598ec1222409fa99)))
(b 184
(b 122
(k 0x16b0b294b14a83942c7a96e5aa6ca54891a5dd54136b57a91a4f97658a14123372155a58820a44692ec1fb437aa556adb)
(b 147
(k 0xf59484d91e97bd4f9889dab52524d91eb708f2a992bb18459264c1204ab)
(b 127
(k 0x1556681304fd2d4305025b849eaa4295af547d03889f26d9fa91)
(k 0x42c8f1f4955aa44993f4812c4479b285996bb025e6b61c3d7aa069d8fe46c44812eeaa25e94a579740d490a14084d9f52f2850b32d23112aadcdb))))
(b 182
(b 200
(k 0x5ba44b516a5d8ff0d6a3a1ef548a924cdb4ab0a3cad66136b72d5228f95655063d55ea8f9b44bd6a7aa922edfe8fa14f9)
(k 0x6fd54ff085a46aa99a927ec0d431fe25eb7264b32edea8fa923254937c912d416a47d1d22ad966709f6f52a894bd5491eaff47cf742d142d522f9))
(k 0x12150ccd3ecf754545555493fcf942c8dbf54d0b779a43033bc948a6accbb36c5d88fa8f2f599966dbbc4ad6648a86c2ade8a286b73dcf95252b5366b09))))
(b 216
(b 114
(b 182
(k 0x50d7455216689427f2a423dbe5a94a4a9421328f4fb2414a734092ab1)
(k 0x82d452109f82849c2d71295233dea2aca432505aa45b6858814f96254c74f32653504cbdf0f0313e58894b244142d6e3889949dbe6d8a8ab49134ccf23cd909572ac58f15))
(b 122
(b 105
(k 0x2178740ea2888b88f5810aecbd3b11441c3a53518aa6a9503d8a83d65e919be81c56a277a4521)
(k 0x4549f294b109b4691e4994a0a5a8c54a2c45034898225e859b6ef06994a9260828922258f479126a3154d52ab5))
(b 90
(k 0x1eb1142d6a5bbbc99204c15e4f3545151de21ea8b7d070d2a8bbd6a36902111455eba52056f294d503)
(k 0x5c5118aa42b7304712d499156454a12c56e52916608e24cca44796228e94996c0a17254856e8ebbd59))))
(b 236
(b 178
(k 0x12a6fb041b66aa2aba09532b6cf54d4df92aec10b50bdc82ac82929f92c2d1f4ad2377acc5146d40a6a28a551b4f70a120c9566b7)
(b 184
(k 0x1bf211024a9b69286db048166850a05255bca460bf42cd0a4a9760b5b0a5503305b6c7)
(k 0x15b2f63c0c102bb3ce8a7e98e60932819f2859b69aca42dd025dab27e93210b7ca04c73f4c12653536eba81c942ed028196e1e68d638b72eddf21)))
(b 184
(k 0x514aa9126452e4a1b285204aabb2161553558576a69564ca4a252f94ac1c9496a325764db7cdb028a6e164a93207142a4ab3254991026da4652245facd04da0491534aa29294a064ab7)
(b 178
(b 192
(k 0xc10772053e889525691e6f96e1fcad2d471324db2c52abb26c15b2f32d7699)
(k 0x9f48aed1137cb12345ba22469025885dcbc8142a3a176ef6dd14c13e495041cda48e5d2a05548a7c998889b2ed6f35))
(b 190
(k 0x779568114a79a6a9291e6f96e38aec5a93e5d8bb56936c7)
(b 208
(k 0x1230f3cc8510f4098ea8c950736c3fc8548902929671d265351665b4b32d5225089f1a576589561624fd1d02a481559281524692ac312647931e4a18eb34a4990554f8febb32d0b11)
(b 214
(k 0x2474b979e6c737d493f4f9122409760daa52149b639bf1d3bc1e749389760b63692aad2d4852ed8e09385ab280aeddf25)
(k 0xacbbc2b58e5dbf436d227c81030b599fb4b3fd0f14469235de559831d265350b3245de9a842c74695d9faa49f20a3a8566529571d40932132bb3f4c75654992c44f3)))))))))
(b 161
(b 178
(b 236
(k 0xad89b7ce52d4bb089cd566b715eb09823686d599453e5025d89aacd6ea10f71b66a839fe8fa2aa6a54254fe60932598e215e8fc3d03284f72d4d5648c9284b72b4b527cf73561725)
(k 0x3dd352dd4d4543a62a7ca42df2165b9ee8f885abd42489be6a857a64b3244a117648a559325))
(b 170
(k 0x1b6d59799e5096e669f2a4c542459a4f85a5428131ccd588e20255655e992445f62a956dc951d)
(b 122
(k 0x33d1b210b14aab290afac0a3a469e6a6c0d4502555a71aa9624684bc6b52952d533ce5384c50a8a54856a97a8d98a90a0ead2bdb715)
(b 114
(b 192
(k 0x950a5cd4c950d2a40c71aca932136c07f4a90606a4ae2389e7550649aca15782b9922ce1d2a6d9bf411923f96e4f9ee206b750864abd033dd2a6f9b769)
(k 0x97d752a819bf355d4bac74b73a4f304d60e7ba54df205f274a3a79ac25b8255f3593a6ab2112a4dd2f8da2690af2a481d3554a9b78744d215e4b78384fba4fb285bf15))
(k 0x12acd04a99af957a0e6f9666a851e4aaf1073f9631536d1d3ccdf50a050356421eb74d4cdb48a68b31fc1e48f5b96ac9929b76981881982cd0c4812cc24b03cba9aaaa6ab736e2a8ea44e9)))))
(b 131
(b 162
(b 114
(k 0x8e92acf404773d4d338c4456a67a2e8382bdea40917453254136d553e61e7b9c61030755521504f58ea94839627ca16849ea6d83d517818e8ae9b658a12952bc771514aafab4bd64aad)
(b 90
(k 0x4754ac927c06b8f9162b13ccf62a167aab488a52a09faa68ad3349f4263a4449f151aa952a2a4684a82ad0d34a9ea679525291f693364ab5)
(k 0x79027c94736292a7ab24db22c85354bd09f8e8429289b214d54086485aa7e17253d6d22172533cf947612b3)))
(b 127
(k 0x85a44f53f48f2c41e4611c566085bd64b0343d074744758669c44f948a427eab481)
(b 92
(b 192
(k 0x57ca5111e4c12d488ad254a44b10b57a95a90a82879ee23c7d504af3dd62bb0db839073d55a6485dabd9f09)
(k 0x56ad513484cf10940e6aa6bdc0b15dc85f22d41632faa9c656a429a9b6bb2462a0db47cd54d84c1c3d56a15aaf265769090311))
(k 0x40696ad2a4c5204a5040d36ad48909204f71668396a9172a7c33e12699c65d9ea9783d4e940b24d333cf2af))))
(b 121
(b 90
(b 162
(k 0x1414a4db25ec6a5247a82889fa65d141094dab4b397a528891e6582b61f2faa81370f709432f32ca523ed27e870a6ca9294a136e8325136358ee37c9b31d5a47942529671d)
(k 0x13679394c92d4cf22d132840d6fb1dd5a4f9425ab7c2a62a3ca266794a3943eed3153cd1d444fd56b1c81092bcc79b4a22849090f33d6d24d612e54d9fa1372323d42b7))
(b 94
(k 0x1eb25429d2af37c7f2a4f722c2adbe72884bec424d63c9d288a055ec91ca1b66b104f718612888db7e8e23cab46f8e93f41b6fd1ca127491a64c8d5e5497aa1)
(b 110
(k 0x18eb519e3c98e5aa822ec4c26d5a3c9be3f90242592fb10983992409095b9ee40d8ee523a928a0c968a06b7d96a7bc96d25f4552145a593253a55d3e54d47612ef)
(k 0x8b26c92a827ea8e7f8daaa9eea10fe4752516cdf13c7f1ccf9185922487a92ce932c9b509faab36c85067aa4551e46d214b14694a4db1cad))))
(b 171
(b 101
(k 0x102e334c1425540966b7084ba5a67da430705dcd52f4a96e599027da26909931116a6ab1c2d652a49d279a067aa3a3d5fa9098ecd196949a6849aa6da9a176d3324c72cd098ea42ef)
(b 111
(k 0x12ad518e6fbd5172bc97b8d073bc3652188a125b888a7cc797a26244bd77b84255764896e89894aedded33343e52a37c9b0b4be50956a54a928522cb)
(k 0x135909f6d53241028f5b97ae1284af364e330c4f86daecef5798663b4c37d42579de4896e1356fba576cb)))
(b 111
(b 181
(b 162
(b 192
(k 0x94b1a252ad2ee8a85afba516f42f1b095254130e63a16a0c84b30c39f52f709d62032f5057d526167ada40b27d21449505763c8406e27d0b8d555ab4cbc6f937414895751)
(k 0x30f21245095243a511a39b690a8217685949fb452cc486aa468c69a50948a92559671d))
(b 92
(b 192
(k 0xae8c7a8e1d594a5495057d0a8c070ea0a2244541a49513d4e336e5315088b5562649ea639b6349823c8708cc9b32cdf404cf23d236903fab6ce09b659932f488e2be982249b709)
(k 0x48c251136c54529305071844460283aec26d2297b1eaa485b7153f46d8ce6f98245522a09faf9))
(k 0x4faec60881b35295652290a12579565dc941f48f2947926d231109b48882308d266a423cadc3dd21678ba729366c9be3c852a459ac7)))
(b 162
(k 0x10138c216c992a128ea42e11457aaa25da163c8e2cb0c0c2d05929fa7ca428ea12cf)
(b 122
(k 0x3d41b2957aa7c672948d36c6f0e1358ee5794a7eb3c9b)
(b 90
(k 0x40d9a7ec943d4e14f9be52c45091697a9864d996284cd3badc445558a9f281aa209f7ac443d56d889fa81aa32538ccf36d35b486fab49f33e1295)
(k 0x67abe5284acc8d2ad112dc953f43955e5b88ac6d113dc699ea7093f254a9bebb)))))
(b 162
(k 0x16267a2cc92b43254557a5e88a82949f28eacc6909b2ccc992a3a910505b725215aa899c6708459f4d544d92749ea205093e464c94f53f464c759ebb)
(k 0x5db3cad3243556e578e13558e64c4c27db26996e5698e4881ad62af2a4ad2dc7f2459e64bec6a8bd1116aac4e33a4f55d9226d86a95ebb2049131d9e64a546aa524895a639facd)))))))),
(b 147
(b 186
(b 105
(b 90
(k 0xb75355d21b4513388a2a6692a638db810c66186f3bcf52dd3335936136bf879443b5594b4daae8eda6a8b09)
(k 0x8aa7261484a30ef9ea1a8aa9a9a877a74a3534c7a299a14577bdd35909e50914d849563a8fa3c9464698ec1))
(b 117
(b 100
(k 0xa3d147131c89184c1205214e5090779fc813c8c63898e60cf41e6229d)
(b 90
(k 0xab3191e63d155d099aa68a879440d6b945cf73b68a96a0454a6640a5e4a9ef09)
(k 0x11e551b4af4cd2d27c3184f66709455564da24953043dcef1d68a8aa42609e4c72129a82eea591d0263c44ed4e5093de8a9d)))
(b 129
(k 0x102ed45d2f14228d5376af4c726ca90c73584d4c681244872a5da4dae50b1453bcf222284a347f44d02af)
(b 99
(k 0x3d4a9334ed2acc10894b90e3baf4af079519565b8ab489453b4a28c6f740b142468a90a2a60a7284831622a0a8f45405174bd2d4d51518c898c699bb502b9)
(k 0x9754b0cab089769025198e6695e51539424912123bd41444afa29ea815ca74c1)))))
(b 165
(b 178
(k 0x12f40a8454902488979ac9b2a50550ae4c125c57a86216634d870a451742d52bf35c266919a93260946132a128c5f304ad9e93a09d4cd84812de8ac3)
(k 0x2bc3165e8bc0d0b2e451a6a87ac6b6aaaa6a4e2d2b90c39797ea343e5a081629524c936b90633c95518d2240863205774e8aac314b3c93a54a0a5dabe8b11))
(b 179
(k 0xa12aced1096b9de9798286ab4e127cbb2bc4455a96a1a50aaa9aa128ab3c4266a2229b435274d52d45450abb09ad8ef2bd15284633365ebf)
(b 193
(b 95
(k 0x3a99e619f4e52f47b99e5e9ca6b95a6b334b920a8f)
(b 81
(k 0x2e43bd26eb394731ac4e8d65192e89af49f03bc7cbf5c96e17c6b2e4772f51723ce55692e4fb34c50634e8489bd5a8d9ae6296e5e91e4b93ec31453799a9094613ac776a124c982479caa9)
(k 0x5545589aab4a99c8ed4be4294c3490c552d0a928cf75f886e1d2d4e4f74d4955693b0913a24428aef3b4734bc974ec352940d094b5155c9825b9ae62877ae4f71f45861a8a9fe9c9deed23d5a8d)))
(b 200
(b 95
(k 0x2068b413dc8f0794e9565095a5c96e60976af)
(b 88
(k 0x2aced5093e54b149d3344250d7691ead0436728ad165e7291e1029cc35152a5dab90775e9426282bb1d9e0f2cf4b90eaf)
(k 0x1729d4ed134551740c28e9d454b74868a274b7334a984b94272ab86a0690982304b744e12ed)))
(b 95
(k 0x276bf2bc8f1dcad226e143cd70af88a12869aef7165434d68a91f01)
(b 105
(k 0x12f75c45134e52942497c544c97a579829799b0d)
(k 0x23e849114e50986a0694ae44268a8697a18b1f4a52d454111435df454b4d675a2b2f5c99a6ba840ff2f7298a419520d7533b4a95c888cbd214243ba5f0d4555ecf))))))))
(b 127
(b 99
(b 161
(b 183
(k 0x13952d1484a728a96f354140c75bdbd39528ee5495a65983190a54c98254a0a5bba50b)
(k 0x8abfc74a1231a722d881a7c651f099dde3291a1a0815fc64b1ada3e7310d465155793b589528529ea196e639155892d455d303))
(k 0x7e84dafcb13991e65a1642cc34288c9eeb731c91264a94b98281b5c4995e3f840abc8958a2612f453a50344d9610d5b535979d28b8c18ca5c455d3030995796e63983132c54aeb))
(b 105
(b 155
(k 0x1331f246b7094dc6d92750cff4296eaa922554db515279bc5451d8e608c2273372153210a30ce51a58c344d8f2469d212f3bd3d0f4c96303)
(b 133
k0
(b 159
(b 203
(k 0x12f81a227f1114cba50d10a4b8e657b6c2bd2e339da15cfd455968189152a34b1)
(k 0xe949d174bc46a941fe1e499ee618472354a24f5b40c87c4ddabd14588a2a93a6e81bfc4b888a651a3f84be22528c2997493926626af))
(b 161
(k 0xbd48d2750c733a418e6ead8e73b12d4666e90a2a77c2c49d2f236128a8319ad6d8c89aa867f2360677bfc1327f5ea76a1926318c124632859094e4fd485192dcef4551b13)
(k 0xc73dc53dde3cc2c8d1c4c11cc9940d13)))))
(b 117
(b 93
(k 0x24cfaf7097a054a9a96222a952ddd22a6372f51793818d4a659068130632eb42cd3)
(b 174
(k 0x22a9526cb908a984635196e549964e93689072cd4fe4da3691)
(b 201
(k 0x2449b36c9d42c36d525290693a164dbdce91275e9524551942d464f93aed1225196ee5)
(k 0x455092249d2129c8c65888ab95193bd1ea3244b704718d025b98248a94245521ef194454672844adc9127cb109cb6d27849de29b274e6328891b3a4e58aa8eb673))))
(b 93
(k 0x44c081979fa7baf54a8b9461332f4ec6b32d725484157a39a0479305154b44465a9aa3e9957bad0b34c08ca053646addde96a2a86a6a609b65190b1063e8e6f723c7122562d7)
(k 0x1da6330c933dc9927ca3294395620e69923288a94931dca914a39912b11fc42a2239ae5d669a060734367644a1281a6a85ac5ae9d)))))
(b 155
(b 117
(b 174
(k 0x792458a9aa6d2f12f96a12f512f44a2a6296ee90a33c98adb06b4a9467b9863a952629565b93ab1)
(b 184
(k 0x152d326c50d3651a166d95337156050da65ee90c2b14a9225189eac50b20d36cf)
(k 0x26cf734cc52dcc32a43160e30a8a9e9ee5492b4f4a2a6a9ea04916786b7ac24156312555b398c52a5399b84aac49b2166d8ed24ca158ce4913159f0d)))
(b 129
(b 107
(k 0x14d9698e9ac0d39514275761d7391a51a4da423e9564a8a127535315021397bd3cd3515330d1628f8b1719a715097a74997ba3e918ff09)
(k 0x136b10a13a5035e976142849acc558bdcb90b1968a126cbb27c5691a0d6c550a96b18694606b5097241d0c3e8d69b3ae2ac7))
(b 121
(k 0x83ba50921248add153d4a1a2a42946c709ac260e31c812c61a16f0746caf09aa364296b1e0613284cb5eaa1)
(k 0x2741dd427a9c2c32ec90850c54c346d6e7f9ea868ff042ce5429bc3415b15a1c0cf563a12d3))))
(b 159
(b 129
(b 107
(b 94
(k 0x1071d29aa1e52927113f499c34e3)
(k 0x28ab4c34a327503086a74953781cba5262730d4b47540c8513542c5562bb4649aa328a946829e44667a9a8ea4654543488cd67282831bdca39688d2c4e94d62a81))
(b 115
(k 0x454ef3f51b26d1110d4a9324b95251936f72e4cb)
(k 0x236bf2e418dee638d65fac41da6346d8e26691a2e9da0cf507fbb996769131b5faa45c8912c4bb45dde0d727464711fcbb2a49b05b4a86e3f9de46ac58e3a4a92747112a3bac4a32327ea6d7e93)))
(b 125
(b 117
(k 0x2f42e9028a8de2f4638c95260a5c3a65b030819da3237888a4552f5)
(k 0x88ac42857a4abbc206635d8e64b97ab730ca904ecdb88a64de1329d40a1e5898214a438ae81304b1508e943c96a068da3e9c9fa86a2a779bc308e64e94281ac576af))
(k 0x41d3531c578c6ad2c481962bf)))
(b 167
(b 141
(b 119
(k 0x88a1ab1097a2a5a50c6413ab140bf53523290a5a2ae1a9aa1289c2d03)
(b 99
(k 0x439cd032a4c526c8525c1bdb6cf1033e92e6090a25c869f4a30c6854458e84881afd1125c4e61a954489ec25215554d4b42a90b110cf2a8e64b90b19031a759e3990a62c3502b1)
(k 0xe6bf0e65b92ab1039a257edb23463)))
(b 129
(b 95
k0
(b 107
(b 153
(k 0x52c8d42d5f9ca5a62c34a33bd033a45153d409471907918cc78c9329aa172106b39a560d6c78298ab1)
(k 0x4241e52a4e93d40d325dba50d28c5161a518f296a06db13581a326d9de25c9986a344b9424e976b1))
(k 0x239c68155b1418e62a34d62f94a3b90e418eab1264ad0b1639424698a368c6a92ec1425fa169f20c28502b121cd62f9464b850a04a31dc8d25c9936c6d12181a1a84a26284a336c798ca55dabd)))
(b 149
(k 0x15b373bd1950d11424c530c8ca5e091849cd0b445435489ca13373bc518e6448f319445435eafd13)
(k 0x485d2af3c926ad25c3a53258a1a409de0f2ab28d33516327ea84910b74b926569224e90a89a0613b90a16e93f50d40d42c3))))
(b 119
(b 153
(k 0x2727491327cb78a9fa81c1c85b1cd71295b49735d132b4fd4368a4e50d2b49185bbc8a877cf50d454465464896e8acdc8cbd52185a06bf)
(b 141
(k 0xa146d3b42cb188adc2dd627fa328d95616f0b5a52220a9d86a9a1117a936b72b4a32ac9d25cb13f68aef)
(k 0x62a8d024eabc910a354b1cc141c514fa1459e8ab113f51940a12b702a5ff11a2ad29aa0696a167ea12bf1117a9fe56a26e1)))
(b 115
(k 0x4b5131e4bb224994bc040d15b6ff7793348d7e82b8413d779428d98e6b416165c94a6596e7f95e3bcb731e26e3)
(b 107
(b 153
(k 0x2072313785a465b94a639de1d2589ea812658a48cef67c14bf)
(k 0xa525d2f5fcb1264242ef3988cbbc514d654c45ea8aa060e6b690a4b8a1a362684a06a12ec28b4363a364cb3c0779ff5350ca5234268a051d549950c450925cbb96bd60ad3))
(k 0x11977a12bf0f56392a8d8ef5f9b6d3088912f534d6e5fb5ce9)))))))))⟩⟩,
⟨⟨(b 162
(b 208
(b 90
(b 113
(k 0xd737ccd0e4692dc712aca3274ed0ed5aa22869ca94a5e1018c9ad116f99a7ea342048f344df94a02978409acd1889daf528697872528b26f9163b81ab5ced4990e1948f0e4fd234ed4f99ac9)
(b 111
(k 0xd71dc949b69f26c8f3142358a549a63b946528359747128c7d4f8e43b98a979c6a39d64392e529a61af816d847ca5ea769a491aaaa09fa0ed0886b6d194db1749d8c89f504cd0e64b51)
(k 0x13e649fa88b3cdb3d4d12847a952c30696486bd54df4950254b14d3334ed050bd586669da719be3149f18a6b8728f3b592b7)))
(b 114
(k 0x2bcc937cd114258936d70874d9264b95e2a852c449758b3c729a25c9be09f6dad5ae9d)
(b 96
(k 0x242d327cd133447d3e66ae4ab2f4235ae699c66fb1cb109f3d5a626e76b5cf538c97589566897a6f8d72826fc7d2f2bcfd3b4cd2957281)
(b 78
(k 0x4352736cbd0c56d97a5c87aabd2726cdb679ae4b9811a4df094e94856aa332433d3e222928aac518cd245864a7c8b2d4af3b64218b0d3d4cf24a6788d4958a76b2502ab)
(b 82
(k 0x1851a6b93647aac9327ca525ca336c282e33b61a5ba4a7a9626d832c94db3f48d2ac315d30d30823daeb90f537e52c53f46464a7eb8c92bb4aaa1)
(k 0x2d4691b68695e94984df0615094a6b8e64b9be552dc491d4a3))))))
(b 192
(b 190
(b 114
(k 0x4aa4e1175893e9524dcacf34c64bb4db09b9990a689920b1389f49f859b6d7)
(k 0x6b92ab525ca136c4d9725a9a6216d72e53a192bd2e4ed315566d9e4b702ba849f2959e6f9a60e3859daa126c975b86d22c534da629dac91e55611149d62d72bced37d3a81))
(b 214
(b 90
(k 0x18a4dae4203533b59e719869398a933d4d30df5c9da719862aca930d8a16ae3394df49ced4fccc1caab64976549bf0f1dacd)
(b 114
(k 0x1a625a5416dae2590a9f1f49d1365493a4fc3c649da11ec949ced6b9729314f6b8d78b9d6a09ee979da8084ab5c9d2164eb1)
(k 0x49589be69942950b938a742e5425287a5e9922844922c3d314732c527558aa2ac971c6249da628daa13356e35cdf38d3a81)))
(b 202
(k 0x162a10f4bd1ae10bb6954ed3142950adc0f46d6499eab0d758a3271a4e38a740c93ea4d9e05c9c52a936b9a61cb273b45751b2852ad740562bb)
(b 82
(k 0x9b19425288a857236ce357a4e0c29728562951c65c8e29d0464937150a52b7)
(k 0x3a85aa84af3c90a9543cb1164612dc1d53e5ca44cd1625b84f9e44b35c64c3c22d7642ac52a2c53a66864aecdf30ccd2d522510911c93a5d9b664867a449d49842b1d626696e69)))))
(b 180
(b 90
k0
(b 190
(b 224
(k 0x81509929537cd70d764a16589daab0b5699be6ba7451d9e395a64e9a21f5aebb)
(k 0x2eeda3cd0451dc68098a698bb769be6bd352916a0cf50a04b54a9be6b81cced0f4d767a04972d5560e335cf2b537d3a19ee538c85b5d7755))
(k 0xaf25cc92841846d679ae62aac2c5425c9be9d099d1d9e266956b9da879a60834aad527154731d68525d62bb)))
(k 0x49cd134c47b5ccd091574b1325392f5da669d7194c415e816781657640a75ae628cf2ecb52c4bd314c976c8511))))
(b 167
(b 180
(b 141
(b 109
(k 0x594fa247d4442d4974693685912c7334466b288a9a98b024cd0b9ca543953a6799254d0b33d2f3b54281)
(k 0x466229098284a7297a06b547cc32ec266915a9768fb244f93159559425395a986db09cbb56a272b54f99f0b))
(b 129
(b 190
(k 0x23ea1359da85af40e1a9a54c744512b5040ba63e5292e87abc275d264aec53512142896454d2b815a54ab276a65da22b1)
(k 0x1532bd0b5644e562a2bb5074051f3850f1c29ca8a579932f25e62881579765a8406a74b589c2e5))
(k 0x11f579224b96ac50256cb095153942d6aed1073149f42d6a61976e1050b168a9c9868592a0a3ac4c370ad4c51625295e5a98a43b2642e3)))
(b 192
(b 178
(k 0x62b7cb139442cdb3056ae112a50962729b607295514db4c872d0c58a850248b3c85a86368b74c90260858c2ccf31507508b1204c1265b6d7)
(k 0x142d799d155315d6bc2caf36c12ad7336e2067ccd3276d3c9149ea21daa116e4a98e4cb8cbb90c0c132e35084a976baac4c12d4cd515aefd))
(b 196
(b 144
(k 0x4dd191ae6399a58c0c27ca948c44bb)
(b 216
(k 0x325c7210ed47d2f4a8dacf3d4cd1da589ea62a4e908b5484b1324bb7188cced0b6bc0c216d7bb99e57a4311)
(k 0x16e9147ce938c4256e6390347d194c4e13d4e33a52a250b238d03464e94aa4238c914656e408df13b99a16d7486236d1196f9c67a9760a1629524592e64adcbb6b8546073343d9e6d)))
(k 0x1111c623e4095ecf30cc537e42689b67a9da6686dcbce537cf53b6124dd19335fa7085b6669bb5cf588d1503))))
(b 165
(b 182
(b 208
(k 0x18697a4547384a59ae70a5e9f3acd11ae2044b5dc6321cc54bd72df0b94e85ca7449408a3ae418b4b50b4c52d4268a5ecf3acf2af)
(k 0xa3850a8cb127d0f5c9ae2772942c16d2a5093a5dac64b5d1b65c850dd412ad33cd543cb6c3d519926b96e5d8ba172c987898ada509b6490f5632d))
(b 178
(k 0x15f1d2dd132e52d2542856e679926881db4b2e4b1515a6a12d4c508990502cf3255e70c948598a709a260892cbd7b0a19293b45304b528c928da40c7572df)
(k 0x8137d2d172578d74bd8e8c885a3a9795f331dab192863abc9549450ea69296287ae4475be92a168db5c6395e5896e93cbe5b03)))
(b 161
(b 127
(b 99
(k 0x206a50d75b98e5497a5798222b1331c85224912d54b190a7a3cd35ac2c254795a860c54bd2dcb552ba42054ac92122c9521898e5296e6489296c8332502b1)
(b 111
(k 0x42e9f19bbc54b132481a12a2a3a1528916c9327e4a7ed0c4f94a8ebfc295823490a4e89d041984a5589924f8ce46a55123cc3450d1a928494ee9f648874949f2943131c8d2de3291)
(k 0x295224aae4bd2a4b72c4d727507)))
(b 122
(b 129
(k 0x58d0ca92ed0b36c4848d1214e94a50c34916d8a1294b121e3281a16b51622854540d155451a51a32af)
(k 0xe392c8428e50c849186a064bb14b9028aff8cabcb150b4c40cbb58836d3f533841eea67092693890a7e170d40c9d9c64a92e93ac56ad7))
(b 112
(k 0x125394589762c481494995095272922d33fceb21658a064b9525db5cbd38411e91394e38aa869c827d22e535cb1049ae4c248a8497928dac9)
(b 107
(b 123
(k 0xb1053e42e54c9765092a5292ea296325)
(k 0x52a642760e4c91b2c576494ff5a8adc34ff44c204f2608c652a1220563070c1264816dc9542d30974a8f26d9424684bac47909540c95132b846a04da090c95a69fa5e5292edb3a532cf))
(k 0x589cacf2849f20cd30ff69831d4c913a4830d74199e709c6b13fd434aad4c5)))))
(b 159
(b 129
(k 0x24c499a2b1464fd25e15c6b26c2ca1a369c22aa3238936935ca1664b7c2a56a286a946421b1d4bc6d46a4d515ca1610ab942c22d2ae558b1c589c69fa26263118794a11149ddcc90a588ac65eaf)
(b 113
(k 0x222af10d2451a70b34b738c88a0e8ca3e7091d41d014da2e38850c551f74b7c09766c761e5b9fac9)
(k 0x20c5b5d92e952044493a6195e52841cec9750b346197a4e9be44483893a44b188a4a2461acd5a976e1325010af2f4c39298ee3)))
(b 158
(b 147
(b 129
(k 0x12f28a2430126c8f50af4a90e52d952bb086a053a5095240450cbd1749c6d49ae44cca9a46813163e87a16888102796297a992849527486a4c9743e5eaf)
(k 0x29b0947c15c9950c54bb1428f8a1c54d647e5ea388a95cb524d1f014b455a1e4f9ca8b92e549125b88b9550d1e49090283a2e99225425196ac5))
(k 0x50a36b70812d58a5c88aa04b92d4bb2ad9f0722a5fd37394c556d1340d5e0c350abcb939457ad4bb8399ee3444cd))
(k 0x4c92ab7020592b7304b12564aa1274bb2d51335c2d4d745d0738cd3a1a4e64b94cf444cd))))))),
(b 202
(b 161
(b 180
(b 218
(k 0x2458e66c9c2fccd44b25213042693a3498e469825986399b031c58356c97a4f3d44ac425f93334ae38b16c1ab670887cbe7aa7)
(b 212
(k 0x27b2706124d4e4c9226689e8827329d038748427616409824a922c72165392a1924d58982909c42d64e102a13351b85872a04cd254b56486bc2cc93ad27176368c295334368aa5399e4bcf56289)
(b 242
(k 0x1272c4c909ec9ebeab99aa7aef0b0d792a4e49d9a9ed4c8a9720b1bfdecd1255aeaba1e1152bc959b3b14549d4eb69020893092ab73dd62204e52450f335932f)
(k 0x2358eb149cc9097a9d273351211a612752729d8e64e8da9))))
(b 174
(b 236
(k 0x1d30750a64c92fcb10c94a8d617e9334d422653d438bbba4c950d9aa70bf6491a8aa466da169105518562284652746d1854e488509849d1d5b6c7)
(b 215
(k 0xc2c96a69aa736c6d9e6c7235272cc8ba86928619398e2fc756dd6414f253250f9d9c6a7a4e85e1c2c4bf4a972e9)
(k 0x929e73b5ad1724a53a4e87a426d9235948ce924e74b0e2f715365875de9a0dbccc5d2149eb337)))
(b 184
(b 86
(k 0x4ec835a942729a2a718e5089eb8d4f5f99b0b1425b8835353d2a69e8c3875f84ef0f2566b243360e9b992e9)
(b 66
(k 0x276db2c4c942c53ba474b3414e66d7d664dcb38598e0415997f7d6d850c1dd317)
(k 0x2fc07a81c3976733a42860e5fa5c63ad466a0e50a567199238ca1354c9344cd6ba9c0db639d2951e8aa508c704fc2dae648e7872657631d2275)))
(k 0x13d4dc0cd50954bf858af334bf58922122e5334a3648d13242257ed70ca6494a63902cd4054ef3))))
(b 141
(b 164
(b 102
(b 86
(k 0x1ee410771ad535341c93cbc152a9c5c4b196f63daca9791168a3c13e6d2456610327334a350a02ae91b0b12b888bda7e4a83a3e40e4ed9)
(k 0x48db285a7d171928f47d07216649865a942470b188a0e4f94238b4461847c95076a883b0ccf27c8f1c4c73683dd944b45ca55fa7491))
(b 179
(k 0x9722c2256259887aee229f2e438a664099e51840ded72df176878e2469569996251897c9cb945d02bf166cd0bf4f91e6698608f38a4c939268d5a83da7c8f33d3758848a4cb51ed72c7)
(b 109
(k 0x22c9d2cc20d123a9eebb334154bb33eea2081b3257b9053a810a1978da5d9665191ec7)
(k 0x45448a86598a2365025189a669325d9129b1250df4697e66d4cd61336fa4c9f2fcc33365e1cca92eccf294c32cccd285b3270df448a21269f264f75d97e13e591d50f2fd2266946c9))))
(b 168
(b 194
(k 0x18291172839c6812c4992166d962c71625f858c2c8f55d774bd2724c8141c9a48a9ccd)
(b 242
(k 0x29e6e8da3e93b9447eb2a9bdc29dee639b63d92a3a98221af729d1f49d021927549d232f09d2c5121831b43d275384fa24b94889bafd2f5dcdf2e52740835b8c81274b543c9733cb96399b0b)
(k 0x2172349c6d92651a4e36902c712f48d1f7b93738e16892cc9ba763264687a3e09f6dbdcb19791f59)))
(k 0x2b2d961d2514f8ba4b0b2be27aaca25924ea86a884fa66170d36c4ddb6a997785a0662a0e8bc4565)))
(b 131
(b 167
(k 0xe549d170e564b1429c4b9ea422d52a7294216aa7245465783a65e85aa6f94450210e5d984712cc750da309ca2897650a2425f657ca051158b3ccd)
(k 0x284cf41c874042969d3057297a02e943c23f2f2e48f3160e20f2f47cdf2ec916799280b94d33344bd2a4095e888122a193ad49d255a66f857b7d9e8089125e43b7ccd42cc91115d992af5cbacd9))
(b 121
(b 155
(k 0x224732fcc718e44ad4a328428d7e5995e638e95096e6136c4dde67c9b681a74146c937d0731de67c9b691)
(k 0x25edf364e336d2128447e46978e259912879c6e91020b5938579849164b7ce32c4e14393a37d42f7))
(b 181
(b 96
(k 0x42ce934cd94351140cf33ac97a16699c6b9085bdd7e45d0b759becd085afde66f9d2e5)
(k 0x29d2f1aa5f9b66499ef734cb938ce925e80a2e6495eeb2a6979d27c9017184467a66afccf0df9399ee17b9722171545d03445591be6797264cbcaf75883ac50b4dc9f49d012e4c938dcab5))
(k 0x2432f41ccd404b2a167bb84d32b274a42729ee49a16e3))))))
(b 194
(b 165
(b 141
(b 184
(k 0x28cc72cca11a4ab2dc9911d1e9922aa04a2a0297a3aa70409556e6098e4f8a2adcc7364a918a5c952df334c11315a9a6bb98666a547291)
(k 0x8f83d152f31c304816fa36479b2f9068a06769886f91e6ca44a7061aaea66ca052fa2c4503))
(b 131
(k 0x516228140cb302e5428162b7cb5305070918aa5449ca197ab2358f29e92aa70a7839224e96a24572cd)
(k 0x10311a2a5eff08ab35fea55446fa8aba85cb7d113850ba5aa2ac88aae50b5459a9ea5eb50206a671c8d42123a2af6b96f9c2c5)))
(b 158
(k 0xff20ec53449d053c85fe87b8cd54440c2b58785ac1d7267880a7d0f688484da9913a8797e812dd8adf)
(b 164
(b 141
(k 0x5fa0437c79408d24c99a6388131ea29b1114886d4c9665199ac9176638d91050234ac437c8fa0e37e2e80d14a94ed1e93849d7edf97888a0f7b1ec92d44cd2c5b2a7)
(k 0x97a9d6b0f23e9797e67a027094e66b7cd3127a998a58a1e648ff97b94246cd5f92f6293260962a89a2d9))
(k 0x8ad0cdf4bd1d36cc940c20eff314b1325ca1be9513425f4b5fa36a71d50738dae37cc5081255be609668d848b7c9553b5ce3a899a16a9535ce30d76f9c65a9a28da9cc51ae71a869398ac790be511))))
(b 122
(b 190
(b 161
(k 0x42d79081225624a94385aa24e87925d3733d1a0f7afa4e26e554353c34db046a26b23caa20b544d65b611b1d050d0efea999a9389b5953a1703)
(k 0x14f155e4938e55388dc74e56dbe51140449e1e67aa2719622c52725cdf2858a1635129cf950d116bbdd0b))
(b 214
(b 164
(k 0x8dbb50348c85a5e9ba4609397a174f395011d5db254c4df1374c62a86a4693a0624c203875a9729d335452c48128e4ad7)
(b 180
(k 0x8d8e88ebda76d748d47254cd3ac35e3a92a4e53850a048aa345aa552529f0e06be1e771b26866a34a749d3aed)
(k 0x12f8de1d23123bebb43b6172502c5ee6fe25ae25f7f49d3d13a46b35db1d25e5a866c8c42dc28e9be91b5dea72866c953d4ec2c52a3c91a48870a4c4d2bca1539ea244a766cbddb15)))
(b 182
(k 0xa2abed71b6d0abaf73652711a7fbad0b1ae122c096b4f0816b96b79405318aab2f5)
(k 0x6943cbb244ed1d476b029d28cc10d72249d798b17b94e608a1ad49f2749125f27305db0d48cdb1b6060cbd1d6bbd4e58a9ee7f9e6a2cc57930e1bebcc8dea609d625ef52c44edae97b6ddb03))))
(b 114
(b 190
(b 158
(k 0xd52dc1a3152d5da7f99e72c1c41ccf6894a71a464b97e87bdc5659e5fb7d11)
(k 0x41cf956412ae18785894e88b3da25f9c605be551238c35116bbdca688ecf51540d0736d4344a36928224b78192a38ac42872581b244952f51e0683a36a736eb2ed))
(b 182
(k 0x9343c1730f2d70e58ab2eb364e13dc13e7564881589a221e991a48153a1612edb4f5eed7)
(b 218
(k 0x17ed72e47179c95233a51d)
(k 0x74dc43a4a7689ae494265d25bcbd1d769ff87083c3e2a8ea4a799af315e41ee953a4e537e1e0f74ab3cb968864963153dd1b2370d12fc3a2b257684dd254bf0f154354305bc370e9292af737daf51))))
(k 0x1a2df29cbf1368f9475b99a758620c2ed53c341b6d77b9be7589f314a343ccd19ad1365eb11)))))⟩,
⟨(b 186
(b 208
(b 102
(k 0x2a68ea9e1c48ad22890a15a30e0451359575903c8e74b46c852448d144a16584e49a97245b31110a48902126c33195643952fd)
(b 90
(b 112
(k 0x3646b093558fa4fb247732cc32b4a902ed94d6408aa1745532d2e630754ba229b98e899be9b)
(k 0x4facc77334bf3f45f94a558c52fdfa0c6cd59bbc3152e3e98655c4461c6b0db88a66beb65666097e7e98651a041b2975998a499aa669865f94a60946c7))
(b 82
(k 0xa320c8724c9f26c551e48502aacdb26a99a7e99651986529829716e558ea609b6598ab3c8c72ccc13f4aa304b72ccab3090aa1)
(k 0x2566497e28936318623cadca13044b89cb34b723430a5dda11297215b23caccfd166569825f93e52835a34791f48950946c7))))
(b 202
(b 143
(b 102
(k 0x33412e4bc4926b31c4812a43691a408c245d25448e249ac50731cc1)
(k 0x18cb32dc732ac155625b98219edb49502a10c73090255886a251131d6e6d95216e8698e8936c4370a6da05669709b44956839b6639825286d434c736d3d27ccd5556691))
(b 125
(k 0x2dc71204609525f96e912ac2850161a26a7)
(b 179
(k 0x53b0c4b97e50adab1a251131c5a666268c2519696255f28d126d9114d58f4f30513142719926686ddf4f3435554d54da7a26b3)
(k 0x15f15ac4abf4f28cc736ce344d632025b91258a266098f65053e2eb3beb0e86912a6a6a638db89acaed))))
(b 178
(b 110
(k 0x57d5d4b53515a509224bd34284c94cd6e7790228ea350d3392bb414b48cd57d5752d5b90226e9125d0722485a686acde4ad9)
(k 0x142a55c49528c71095189022a4ad38b0414658c952a6298640a1a9e8492fc4ba1a9aa7a6d5ba2442cef5692a51a5a60831ab4c128e9a408accb43193644cd44cd42649364989b44cf56e91))
(b 190
(k 0x2acb10a47128c13d6ca5c795b97e50946892a4ad14d51d2d4d53d44c6cd65552086cbcd35448bf38a9cc11875f67ab6aba929e696a6ac7)
(b 226
(b 103
(k 0x6cacc99a9a889de519b63192a913040cafd51882108da4b986808c6a7)
(b 121
(k 0x1925598ed930c7737c9f2fcad)
(b 211
(k 0x85a1cfd38ccb18d01040ac616718c68098232c5153b0c508a118cd524c49a9d623c9225598252996d9)
(k 0xa756b8c80acc891662166d4b4162814ac9485ae9b69a9d4c108dafe9e53d350d99ea6e9ac6c14253b65626793e659565f9366095a61ccf0218ee3144810b1409125994f4f406ba87))))
(b 196
(b 82
(k 0xb729ca11715396ee328cb316259a4a88c4c19b6cd5622b29fb4f)
(k 0xfd30a9c2dcd67e9661062f18cc353944c70b75095a5982dea66b3b4fd38d223b4d938c1b5b29753e043f497639520da268e2fd53a9ac1))
(b 82
(k 0xf53744d1f48d434ac44e6ea1858b66666d36c51dfab2a56a6a969b99a51a6688c945883266efda799689a033d)
(k 0x1b449a6691214711e525043c2d62378c6619966ca9cfd053a7b8999a6a80a6e4de4a7e8612cc2cde688a44711e489ca8e4122b72b62244566589467ea4a42d3343d3549492bf54e51))))))))
(b 196
(b 170
(b 102
(k 0x589c75f50c5a57eb8a7abc8b798c672a6873b27a92d649ea4b45041b0c9a5492e3184c8c24d2548d2054248cc3719236d)
(b 109
(k 0x3e84db6437285074a89abb041ce542248da568ea5db1c2867a14646cf49ca54c23a88d36892c2ce32caa1ced4f514a19c66aa0e1d46350db53a81)
(k 0x132ad2ec8d13b56c2c829520c6932645154a26a72812a57662b24c1)))
(b 178
(b 144
(k 0xea3eaec8d28c9d2c491026d62bb6c9426792e5fa16b294681)
(b 179
(k 0x4f425d1331b541029d5893e56d0ca12fd2b222598e325)
(k 0x37c196912eee259a6ca113a468da5b967350b2c94fa2770d205da0814ea4c9720c92a84d56cac4868e24c850aecb706d48902b37684d4c64ca548123471102b328db2c9)))
(b 182
(b 114
(k 0x40a856237926548eea99f4cb4d4a72730b18ca194e858264ee3eb2db613282a94a126c9d8fa4ba4d9212e7d2541e9b64e8ea811aca758952d9)
(k 0x5b5075557557c36566db13b5399285a26a2ab26da445891a538c344cb1858b12849f2dcc5275b2c7))
(b 174
(k 0x163355a59b5c42770d44d69b8a72a6a6abb0b69f48d1d46d588ed365b654e6ac7)
(k 0x15564a4b594e54331d5324b0b0955889db654344d53b8a420b14e99226aecb31e48d36c0c6ed649366da4433942142d94d98a6fb1eb30d)))))
(b 178
(b 200
(k 0x46adcad294db12ab10854acc689a66838956d969214b32dc99304bf929d4255b24897e76aca4ca742a5625f98a508b32c4b7858319aabb2dd0b6585b966c92849d244d52ecbf4cdda89)
(b 144
(k 0x91a564497f4519d5a6573d574609763045f52a4c92654aed5d3a80a37d2ed62d942d652a49928d1325)
(b 179
(k 0x12b65d5b2dd134850528ea58bb2ced2a1859d9c9d2b41d4b153d4b27489bea86be5f8bba849d22537534ef50e662cc9d2254725)
(b 123
(k 0x5a491a6e99a567ed142cb213b512b4a567ecf42cd464c96e4a8bea0495264eab286d634551f5335957d28d1325)
(k 0x17f6926e86a269e831a2533284a3929be9b24295a269b9374cc7d3b4a920ca392850e96934ec733bc8682adf50d2968992a86beb1)))))
(b 170
(b 208
(k 0x6dc8c2c5b624c6320cc353ce446d1345c95a36489324d9936d9c88128c752649d92df44953624a8ba053d434c158849562a3648bf6d836e368ba753d43d4f69)
(k 0x58b3ab4a169d38c29e8fc5d2b48d0530cf475574081b6ac4c71c50b4e85d9463adf45b56285a76724c98231c5184ed2c393147540956b136c2c58e8d90230cb1519b6a7306d325))
(b 182
(b 226
(b 76
(k 0x11f50c176b16c9b685cdd030b3859b21b23d2c57725)
(k 0x314a918c31d0e6d8c64c9521b2a7284a95d98a1b2bb4e5629d092b6535b8836db3712f952858c942de60bb31b6ca730cc91f68a092d2d0b3190ebb042c35b285b1d6289))
(b 216
(k 0x2be6d95f36c8fe1d774517749523a2a76ef16dc4996afa6aa988db2cb16da1739)
(b 96
(k 0x77d756d5d5590ef3e9b6639b3454d49a9b6a9840d2db229f0d44e1739)
(k 0x89a43353bd5d494810ef58ab29c98e48a6a205b74527aae8a736c36d9d6c8991f59250aec1634b6cb1e8a9aa162dad94d4a19925b6169ae767289))))
(b 174
(k 0x11b4352b47d231b2a5c942beb4cf57653aaaacc844498f3536c7182862ed958aaa1879298491435920c19297e59985b61b259a442274b48cb1d49666161c44ea68931e6b39)
(b 180
(b 226
(k 0x1b74d0976da4a90952bb3148110e5898a54992ef0b1a5a6a6da16c70b16ca160d98bac50b264c3309be4d9920d94dd0d0b38c25db285ac51339)
(k 0x91649de92ac240d540e5591c57721184c76742668685a6a61d455b5714d48bac513ce8db6550b45cc306ca2696b12653a176812ccad2548d244254e285ada2666ac3a26ab39))
(b 200
k0
(b 190
(k 0x85a056dbece442cfa2693a2dad950d2542d12bb0a1a9a4ac7125554bb29e162caf35353d9d8c7a2a02ef)
(k 0x1555a48783ab255f6ca0e65a2e2ab0585ce4166611635929c9d45ddab299685836d0b598eb7d274a7554cb596721930f36ccd94ec3821d86616385890e6159c2ed2ef)))))))))),
(b 111
(b 90
(b 170
(b 204
(k 0xcb93cac7abfd4319a4abc5051ae5c9a265c2c45d0b7a94e46cccc510b6b8723e91a4a96e9b)
(b 192
(k 0x4bc870f17aa1668ae4a70c0bad47939477aa8699898d9d094e5694ce16cd)
(k 0x4a8943c52a9b2869899b0b0ca979ae4aa9c8d08dc1cff94a568887aa0e46b349b4bcd7a38a325698a23674e437a6cf185db408d5bc9d0b668ba999724d8cd42ca726d2b0d)))
(b 178
(k 0x954a5352dc8d12a5b91a94c35113d47a872bea52a1a4e38ab33d13d3dd2f7aa861eb111c617250f7ac866bfc753dd3d88a0a78a72db)
(b 182
(b 165
(b 226
(k 0x949f4cd3ad2536c8f0fa5c92acb3443ac2c186df48eaa929a27fa172f)
(k 0x2523ad1427aaa9444af128d0f3350b0de3a842dae4a895e25c8ba5199a691e2caa7a0fb2543c6b1b6aaa7aebac9534bd4b36d134f4d142e5239))
(k 0x6bb6a7af1097da5554a5fe899d6839ef35494949d683c9c0eb951ca0ac0a72b4b6c43d8e9cad21674dc353d78a4b0b))
(b 180
(k 0x129078d452928894a9cd2951c5390d40b3694a43a5d0c74696e4a8832dc95539843b58e9a89b42c8d36ceb5452529e82988a7254b74150b948a8a6cdb41d050cb9394e255366fbc6b239)
(k 0x20ab8d442cf277f872c750b3450553d2f7aca4a8b1ab4af2b0b6d392a242ed2bca733d2d2a0a7325)))))
(b 102
(b 170
(k 0x86a346a91a97a3638a164d344a30874f49a468ce4db5c1967206f4350e5b93465348725184e422611041647234c351acd0b1a58d227a43984f11a48b38c21a511a5e2859c68dac59695)
(b 180
(k 0x610d67898e43a727b9d6a88e54e4e24d10f3fd67949d6a885460aed42cf74bcff63a34bb1623d8961e8f22c887d54c746d3941ca20d6c7164791a4720e928ad3554e4c295)
(k 0x1fe729e28283360b514e40e2cd4bdea839ff29aaa2612abb928b8a83053fe7b1501b72f4f4d6f53fd132ee520cb5536c4692a514f421097bd6aa9e9fe69639d692a7311)))
(b 114
(b 92
(b 109
(k 0xf73f4e3390b28a9ea74a1251111289fa849d45d2be28a12610611ec7f1c61a859d2496121965b20dfa39)
(k 0x544288e23d8962c9d23a4c23a4eb0f10938838a7c7b3a4a230828c44fd424eaf11743b8ea3d8fe0775bab49b20c7b7882e9ccbd4247123c83212929d6be0e9acc34fd4265639))
(k 0x8f1365c95a4792e11ec70d23ba6c5918dae548a525c9b439f49f))
(b 122
(b 92
(k 0x21751789da7fa63550f17a9fe858fe989629ec447aa0e989c65bbf43c4a285858bc6a27e878a7cf298a72469273c50b069789da7bac4c30d)
(k 0x10d0e4610fe4f9e4750aa9d622b31c4db3f4444727f91127c26dfe769ee8591e57c34e34747525cf27e83fe7a1e3594e4fd86a950b474c28d))
(k 0x269e4611641864b092350d)))))
(b 141
(b 170
(b 102
(b 119
(k 0x81474673fc5928c1b6768ebdc952763792a519ee8ea8a12a449d9fe82851d9e16e3)
(k 0x13d6a9bc34552106a526cd12a5aa71aed07041a050f26daa06352936913dd0b28a8592b4567683669c6bf20e3dc0c26f9ea4a12a0d9a719161ee4d6a952b1))
(b 114
(k 0xf71fc7d5449518c8108f255aab11c41e337494b16a9ea828911dc8168a6d0b)
(k 0x2fccd30ac438e1624a8ccf3d47f234d5041afc493548b5887a5293e4d8da5ca04a91c4216ad61a64669465c93e6287fa1678a6c711fc8d3155a0da61bd4754e4c52fd5291)))
(b 178
(b 90
(k 0x94e148d434c29f72714776b0b354f447a5e8ebd4272b32e4b7c28b79e98651c2c3fe227ba5e858b240a72db)
(k 0x21658bdca509b7badd1d2e49f17216ef74e47527d5a76a6456a1a4b8711064a468f122c4750b3a9eead1c4811029736acc50d2a4b9be1f5524f9aa0db1d42cf74d840bdcf12a5b6bb))
(b 182
(b 90
(b 179
(k 0x1eab93dca72dcad2fcc311329d36618adbdd395697ecd)
(k 0x35bec28f535052f475fe7ba7244cf186cd47dc9c5295261a8e629729b9068da1a95a2682a0e7d99adb0d6619ee0d695916829beb928ed12b4cd294f730ea630c9f9785daab4736e3af5))
(k 0x7f9e2a38a9bd61e85a73293dd1d09b3a96e4b83d4eaad2c52a6d93e4684dc741ee6f1c9628327d4ec70d17a9ee85a720faf749cf54752f42eda1aaf13fcf742d4e1ee52b55b6bb))
(b 180
(k 0x9f4e50b3dc79234255ee5f972388f24094a5991a4fb1c2047f529626892e4da1654aecac9b618f514e529414ff3eea63de5e4783fed33536d39a085baa4cd76871a73414a61691)
(b 144
(k 0x2a4cd41cfb3550530c146c3949765498e66bfc29d3658952a491a51932408a0b5576f1)
(k 0x8e971535025bd24912167fae297a0e829dac74e423a85c9d4354dfeafaa2829f69b8539031d5454f43dea71ca450616789daa4aa27acf42ee169590b9c9c725))))))
(b 131
(b 102
(k 0x272252c32c539aa97610ebb2467b151294aa7266847a54b348c44162e59499a5d878aecb141d2a46c344ba0e579ea46841c1d623f90e5d8d6fd)
(b 114
(k 0x753dcaf264bd1c4b125ca906d488fa389c65792e58ae49b01d59e2b748c63f87f18cf7528e25c93619ef741c673d47f25d6295)
(k 0x40a5479043accb94c9460feb32e4af409fa3cb3c0817a9663691a1111c9b552b926cc56798691)))
(b 121
(b 113
k0
(b 155
(k 0x27c992f4b12dca31094dafc4687ba1f094e532418f263946ad1ea67a1a51887a3a9b30ca320d5a91)
(k 0x1eb050db88bfcf7059af4b72c49b1023cabca36783c5367a8fe9931ca3234849be549869156c4cbf0f72cd5a4b91a5f87931d465b852afc7930cdf4087e89651aa522fb)))
(b 101
(b 127
(b 90
(k 0x29ddabf18cad26cf513653bc4db4ac63a12a19fa28f1d31dea222c36d87eb0c8d2ccc74754eff)
(b 102
(k 0x234cf0f01ccf51a4187a4a841c3cda20f0f3fc3d34bf44e5293a61e11a4d21c8b3dc20b0787a0c265fe34a72677e98420d7e3f84f656fd3d4f729220bc61e0b5cf5facb444f7475fe81)
(k 0x18ef71d4830c202136c3ccb1d4659d27b91a9c9851d4cab48b2fc1eeff4b9fa749667a80c2835bbf4ed3dcf512e309ea46bfd7e81)))
(b 135
(k 0x2bd3b52cbd46c73244435da27a8794f2757dfa888fd749629507bc35da7f85bc3e1294a3a425d28896313)
(k 0x2f5f6bf0a78a9d270b0cbb06daeca77fb4d0f0da5f9224d9623f9b60feed3fc9b3d4eb5d91612a579e24d9d687916ff21d4ecb)))
(b 76
(k 0x48aaa7496231cbb204916d967150a4a35aa67a4a2459afd12215ab326495244bf368588e4712ce4b09)
(k 0x2bccb27d2f34cbf2c47b3944c976bd3f484ae23897e53976639fa58aa486a1289922879fa14e9f42491a292a2bd0f3c4bd97b544251a5f9391aa7fbf54e6383f54ebf0fd53a4a6faa2ad42d22cd)))))))⟩⟩⟩,
⟨⟨⟨(b 178
(b 111
(b 92
(b 161
(k 0x344712344bcff350cd9eba496a6aa6a270b27a0dc6121c4b19c49868615f93d20c9ec4d273850b3f92eb1)
(b 179
(k 0x524989ea7fcd5395351513e8ab6c244291aefa5e9a24b8a37f9562c47f26c8725c9f87cf443962938a34f99a78868bd4ff25)
(k 0x4fafcb11fc33e7a7093e1ee70a02cf344ff27eca6b058b5e2e359fe70a6ea386b3453e13d35b44ff384fe3dcbd1646b3450143d9f2f07f9fde27a8a39fcf526e1e6d88ba5af13dd62cb)))
(b 127
(k 0x8d30c343149485154970fe76a16598aa0fe858c4592dcf548aa412862b090aa6a221fdb60fe76a16311864aa3)
(b 141
(k 0x4bd1d3951748ced49c1e2f588a4e76907471437b897a7d317aa6a7696e46cf42226f7b9e272b6c1bdea16cf14f9db0b)
(b 155
(b 112
(k 0x2ea466b0d495273fd0b3d48d017522ab3f9624dcf4e9)
(k 0x33c772c4a93b48f1c2bf10406b928552276a166d8829f3fc3b5564f946879c2858f5634ed56d1542e4a6d914314fe5d9d25887f1bc54ac4e9559b61b7254b5394754d42ce95191a59))
(k 0x127454d137c49d7ae116f0b36c878df2ac9127cb2234915bcf44d5c227ac521c5d1c311534ee8583c4fe58cd4e92356f13)))))
(b 141
(b 109
(k 0xf120ca930ccd354689ca85c3c2ede27692f1d12fa38bb2fd1d3b67a2ec7d475b6858d536d2ef7)
(k 0x676d922a328e68936419da4f91e85aec8522ccf25cc513e3dc7a9ee87a449f2353676adc10b36b453e6691e6292f4748f42d36b31863ea46b28db7ba2e49dda1b6bb47cc325e3aa9))
(b 161
(b 117
(k 0xa96fc3ca32c428d7aa5a5428daa829ee6fbec3f95251962e50615190654922cd)
(k 0xbd37c42cb33f92e0971fd7a952ace558922518589f66d2549150c3c5d2859631354b3cff3345596ea19473ec712364e66840af5d2d5))
(b 171
(k 0x5996f352345eba4db0955e9a66a9a2bb3146fa96384cb42df67a9864d8ab3a50b4748ebd547728f710b549469107354b2d9abf)
(k 0x215e289b54384f78997e26abf3a4b1214913d5cac542c27c8b25c9528c72a3a85ac4a92459e1bea9294e526c58a557666b44db)))))
(b 202
(b 168
(b 109
(k 0x2f5aa7b906b51135ebb4fb30cc539446cf78e95247a5e529365052f4753547d27729dad70cf3565e5a84b9847f164d52ed2a11f23a0ea72ec454ab30ad5ca0daa74d4f725ced445aed1)
(b 102
(k 0x22cde91204e36193654a1ed732c28e46558df87ad4a513e254a9879ca61891254871fd3d5186190502d1)
(k 0x27e1eb528cc5204d10b5204ba4d8b52f49b878de9994625ed147486aaaed0d19eaaa6bc3ce327166389aa4d8fb5f8d12acbf43dae10f4dcbc6f35d135acd44092e62887a54e55a97ee9)))
(b 180
(b 161
(k 0x204b3314a517ebd3449111a3898e488deb52eccd067aa4b5ab99b0b0df2561e728de3dcdf6692e85a26a70f76795272a260c2bf668cd3953d42c9744d171fd6ab1)
(k 0x12f33425f5f5899a85a0a37d2f414cd3961eb5504fb16a7d8cf4d5ca6fb1426a953948d04bd9eb143a9ccd7b858c74955a442d2a53a1e72a6f2f80b4442d8629697ac425d6a4f93666c2deed7))
(b 184
(b 169
(k 0x216729526fbb48524433646769be334b185b5cbb)
(k 0x53b353337d130b5489d63b6164d962a190a0b572a7a5f9848547ca5205d3052aa17b0f216a19c6d14dcc537ced9e885ad6263b443dd2b542cb150dcb01))
(k 0x1ee368d749c6bcd4d13a50b2ed3142a5a42d0135c52bed1faa84754e6bbdc35f3a809d691a5b0b314fb3a67b11))))
(b 184
(b 114
(k 0x9e8d2b532ca527a4094ed13ec4f94a7696932d6a1623968a542d53e5e9a6769622a4a72c495205a2e50f6589be344f14d843e22f53b4db3ecb13c55209b29cdba0bc4b4a621cbd56ad7)
(b 122
(b 111
(b 226
(k 0x42cf1434ff3b4f90a7a09f2e54043c5317acbca09da97a173d)
(k 0x2626f3c4a0a7a98b346bb2a3e4ff3ac24755789fe9ee5682395240f16bc4595294e5aaa7a42c854f4f936cffa09441292a6b8c25890a69))
(k 0x72a45524d93e52afcb130ccd0c3334a527cd37f962a7041a9dbe5890f2459a29d86d7))
(b 210
(k 0x2d52d4a8aa3c90a5110a5c51d47d3528a9c990b32c59e28d7e35cc3104a53b4872c51332c30dfe41b354e81)
(b 102
(k 0x3c4fb2468588f7f9f6cd02d4aaf5aa90a7d9f2d71f24a85572a5e669f6254d70e5babfcfb2884341)
(k 0xb74d9865194a85b5cab054cd49b7f94a62872a22ff7a9dabf36c2568280a5e4bce54d8ff6d89ebc4cd4c4e535e160b24ac2d2f1e266a1628ad737e5e65c45eab5)))))
(b 182
(b 114
(k 0x9512a5ebfd131ea899fe87a164aad2b514a5a94e7b92ad10d27a9b68584db44d53dd024c86dbfcfb28af509b3ebded2d7)
(b 122
(b 111
(k 0x141215550859aa1aaaa7a3dcff6dd150b21a859ea29e7a25cf53fdb72d0db3ea82478b18589abfcf13d65f69)
(k 0x3345488f3d4b35392e5b8fb5f97aff33c54b14b10b4b3536629868597e30c8f25d0f538a75893ed7))
(b 90
(b 226
(b 111
(k 0x3c4f93fcf51fe859ee6d854b2d0b7ab3423df27b8f585b5c2ab0b29da27889ac352d514db7f87f955354b58342d252157936deb2f)
(k 0x3d5f66aa5e5596e59847a9cf536d9aff11ed133c6db147c87ca9cd13c52f3de6a30db61865bd1dea19ab330e16d7))
(k 0x1ad8128ad4d73ecc0a0e7dc9c96b6cc51a42d6468793d30ca7334b32fcc5a28a3aaa9e9b6b53165af5))
(k 0x4b9246d19a6bafc32dfe3590eb48aad751d6b986a7))))
(b 180
(b 226
(b 90
(k 0x6896a390c5729ae6692a7699668cd43c5ca7ba5e8092a7d9019385a9ad2f33ccd3449532e6a9b166559521ff3122d6b0b0b51f58e428c34a8ba3699adb0f11c9f60e52a3c4cd32cc33eeb2a7)
(b 104
k0
(b 114
(k 0x1b674bdd0b1d253b443554a4d9a20b27b1dc735aa54fb1a243cb11f4ed23ce942d6a5fb940fb313c562919f67f9da93a16d7)
(k 0x152cf2c43dd62970db4a8fe4d8f22a87285ad48799a3350f2548759ceb5aa9c81))))
(b 196
(k 0xc710b4aaf20db78ad450de30f38c8142d8f4149d353a43a52a939f66d9a216e7f36ca71b4694885a94e939e39516b3536d8f59)
(k 0x1231e4bb604813a42dd0f344a7aa82a944b71f4311746948835c8cd7414978faf73ec7299a5497aed63d6531)))
(k 0x95348e253959604a72557648d3523b415c5613b53d525316386d8822ea4a4aa7b49408ed0d153a626b85a99676a466a74c5cff282988709acd1162ed23ccb9e85ac5dae74c3ed2f9)))))),
(b 127
(b 102
(b 202
(k 0x1866b411c48791e6596e69883204712457e57a4c23ed68fa362796e16e61104514895e7f286236eb698eb44d8ea52266a9426481b5923fa0c9f32cf747d626f830a8c5532d7e89)
(b 184
(k 0xb32fc8f32c712bcb723e0bf77608c28796e236511047148902579fc1851a2a9060e451428285824d3fd1340a9440d7e7fa3e6f9d689a1e89)
(b 208
(k 0x2a5ee65a1e0bf7ba0d6e578842256e6494a17ee9284ad18def550b7408a231946428e244a443ddd2548e2c1)
(b 196
(k 0x28d823f1bc489ee6323460a043dd624991e698bf204c12454b050632092238982a908918702488a52444d0f502b7)
(k 0x2aae924d4f49452a8e65852d1c9f1d6f732e7a1666392c9c9ea4e928c60831fc82479b4892147b9c4c1548aa9028323d6f21)))))
(b 90
(b 105
(k 0x9c9f48aa72849c48f1dca524643e16758d67f8298d72718f0f4bdbe7f284358fe298ea0feb7479461ac8f52b243594a2d8de3b95237c3b94a9cbad233fcfd3de4e65a2663)
(k 0x9f24c7f34c8f32418dde36a72a508f3a9132054a4693e65982a128c9d0c99ca2682a167fae44793a4993e0c27f1c463225461036498c8d1fd4a0e6d340cdf14a9b8e66f98c7f25552bf))
(b 96
(k 0x5e939589045109f5794a58a1e65972318a52bcb92c67281075578c654972c7)
(b 105
(k 0x9543d3928cf727c850674694a4f8f71443090a63a2647a8b393aacccb0e20c78f9fd0a368fa2894a3c91ac1)
(b 99
(k 0xc752bdd0332c7927c8528c5293e419392948127c7934c8f3aacc19c9f7b97e3aaaa0c4952fc6d31e0619289ac4a523cd32fe7265a242054a4a8f2428b3215253a952c1)
(k 0x4b204af2e4a5081a727f448f2a32a42067f518852047ba726d3bd4ab32dcd50c1308614947920546399065b8ea589520835ba94a927d12bf))))))
(b 147
(b 115
(b 118
(k 0x4292e9328425d1349daa6c9fca9)
(k 0x9c93e7f13e750af2b4ea38b1c13b0f3a86797e7f274873848f558871d4c94fa042a503254754b97e5b93a518438fe413840ef536aa667ba4ebf55836a84851e412c8238a5c7f3253e89))
(b 117
(b 103
(k 0x28a9129c2e46b3e982538ee5592a10e8311c7744ccc48912a306b7b8ea4a8a76087f3847d14f56a566b48912c7)
(b 91
(k 0x80da5454252725681a122d8a9d3d459ca1f3358c2452b2998249cad4acd664845e8a99a9d0657bac18d224692a4493a4f95e40848a1d2753844a9d6ed516e5194e638acbad535364ef7)
(k 0x44a347346c4b07129d0614e4b49c7358d33112836a9d66095e8712741a662d848d14c975946202a32dc40a8a9a830a255d5154d84aadaa63)))
(b 113
(k 0x89acc9d4cc6f244c127c870a1accc64396e3c98e60831d2e3f21d3313975a66b748a4c0da9340d224187f6093e95956a9)
(b 123
(k 0x8799e358fe5795247875a44a929d2b484792052eb7045dee933651315c51aa52e478eab31520828329c4256e53a7226acc8f1e52690946ad)
(b 129
(k 0x2acb31d45721c4b3dc83043d075f48889598e240cf743d8e51aa428a6348835a44c71c5264eab44991a54833aa54e56966af)
(b 105
(k 0xa296e5998cc118e9aa12558c65bac615343879fc3898224ef75391a21ea75ba1206141adc6b1c460a72c748a4c9d)
(k 0x10f48a7ca71663aa660c6b731d125191e972741fc5158e8d10ea727ca92cd2eaf)))))))
(b 135
(b 167
(b 91
(k 0x31b2caf38414eab27c6d206be658f26d94663982106b328d7a272c72ccb7272a718d5e970c7ae859d6cc79c99289863dae4e13948d7cc75bab46395a2249121d465b86b1e48720c772dd4ebf)
(k 0x84acc7532cbf27420d4e319669f28ca11455993aad3042549d36cc131cad2ccea53abc3a90e5b966579464e4752bc4d184b728c9d4b95abd))
(b 162
(b 90
(k 0xc64f942409924b854a5c9f49acc409e649a129e9339c8ad1fc931dc9fa2adc51e4a999fe49a5624a719c823a4cab2b49f1d4a92768abf)
(k 0x27c652dc5597e4e8a3c255d4e4653255e284fd5ba04548814856e9c95ea71065092e20cab4995e494ad2348f3a8811d4ad29d3eb3))
(b 122
(k 0x42d2f2454324a8aa8b2b58c4995e9797b0f12f90a5b0314d93a428a95e0ad8a994755a4455269192a8ac11525794e5093e8f9124e95a142675ba1607149952bf2cd0b27cad06d49a852339)
(b 117
(b 202
(k 0x389fc5113a4a93e51a04411266994647956912dcc90499072b6995e99a1638992a70a749a166497a4e93e47830a449f4f54689)
(k 0x615e8c6ab24ca30fe439264b93e93a0427e2aa70811dd564fadc4e982518c25b838c85275151553855c248128c55985121528328c733245395a548895198c0c26341882a2aa73ba4d2325))
(k 0x812aca32549d11532a9cc9063498308fa631d47743c7f4892a6984198c7f4081970931a5c771fcd34492b3249f2f50f4ccad2bc1dd2e4494e3095e40a4e5eb7)))))
(b 143
(b 123
(k 0x1394bacc9527c4a8da5093eb11628da4ea70815992e3c93e53abc18d62508de24d2f0895889ed1526908f2f743cbd4b91e09348a5ca71cd3eb7)
(k 0x10e932a4b758a26a72f45a53929dee9296e973fc31d829c9228fa5e5e85eab6a1a3eb17b9fea1053a36835898e4994a236831cc912a56e1029d2ccdb1fca12ac7931d0357b3c9f))
(b 123
(b 97
k0
(b 167
(k 0xef52accbd2548928ca92b422546bf057a5d020b12f8965ed7ca1449b65195a14640abc9529d4acf)
(k 0x1395997a44d5682a0449a36a72a4599463c94eaf14542d13afa361d48343c933cadc2ad5295a86bf)))
(b 129
(b 167
(k 0x1665396e8710689ac46f0634b94a4e98e3796653abc55883284974495a3c95e5196e59af4146bf2dc634894e216a7254a336d1b31d12a9)
(k 0x4952b2ac4261644dde102ab2a56ebd02dd23458d92a638c714e95adc273539596eb390e8ba0a81af6bf0b741ab289c6d2610155afcef5e8ef44d1b28cb331d5eeb))
(b 133
(b 159
(k 0x2dc224919590e7fafc29566122375f92e9790277a4c5ba4a8d9de6385ba44a72cc6394f690bf2de8a96a065614f1b2fc8931c50ed2a2aaf2b9c88ab1d0521d2560996a1)
(k 0x17f1b02054abfcac574f5420c130a26a11cd0325dfeaf))
(k 0x3993948c9c94b0521293a56f75e94ebf1fe5e8bf27495244972b45387bac46340a84c109ca75024e54e3cabdd6cb))))))))⟩,
⟨(b 127
(b 161
(b 102
(b 186
(b 90
(k 0x39085449fa4793e52966510834692a6110a1e9c40c6a5224935a8ce659524f8e25f91e5b98255)
(k 0x12f42d134345296abfac64f99644852a1461226725deaa38c1c2377758d3b5a86367f4d60bfc59ce9918854e62683a5e9382a90a3ca85552fcff3567703))
(k 0x2d5fe30a72713a561485515e57d4b5415a50313b81a164b4899c9ea9122693a1a839fe7a87ac0d6285b1c91a4e7588693636899fe7a8e226f3951d2719d033d4c2fd))
(b 90
(b 186
(k 0x14260c0c9f42cff3d4a32546a9ae47adc495467aafcb902face0ea686341cf546d0b928a15b8e2144f527c4f9c4871d45298d2ab5)
(k 0x1aa852350d3fc1fad592a368991a6b9fea6c9ca11c422797554f99cad2a8a4b0b0a2ad5faa698ef5))
(b 99
(k 0x2cce93e48957c8d2c41867210512468f25bc64928c2fd089a563274a165fa4a5896edd042acd825b9624a9128593e0c1929fdeac7)
(k 0x14d51851b550d3fcfd294556327ea1a3b9f29560851c647127c8d5996e13b81a268d9ba7f0f5a68e2548aaff44ad44a972465390f53d3e4fd3d525519625496ebf264c7))))
(b 165
(b 111
(k 0x12d15e5383aace1729224cb236fd24612aa749489859fa5bc647fa160eb2d4650b22596508ee24aa6aa294c2c7d284eb24afd475a291)
(b 141
(k 0x112a72dcb32b463c0c59a7c8c92e56b04598fa6895125ca96ca2e3ba3a358938bf694646b47586609fa91)
(k 0x8ca9cb710b48afd1d2cc389fa508c28ea06549625c8ea449665683a936b32a4973f4b92b51d48b44c7)))
(b 171
(k 0xcb1968ea925c9a27993b7ea6a8c85395ad132e16eb375173e44aa9a3fa6a6a97e85881ced1d53b94d7)
(k 0x11f3cd13434a542d033a4fd060a3475255fa79849e4afd41c7ea5e6592a85c64893856a27281c1d114750b096ad52224e7f2b54efd68bacd9374d7))))
(b 122
(b 161
(b 135
(k 0x1267723c5f2a4af2949f13e8194a60c9c751223a9830b0c15391a4a96e528ea2a4bf3052319)
(b 99
(k 0x4e53e958f581893609bae5464af09f3f9464891a9ca0e2c4c141dead91192452639a3a44a5627b192c4c159ce53d606eb)
(k 0x14e5f85fa8ca7295d67fa4c1cd7240c9129dca909fea909525d6248851c9cf53957e7f95ed9)))
(b 171
(k 0x5094a11a56d0ca55c8ea44bac4054256a1627d4e8195ee50a12246b519ae60bd4f9)
(k 0x60bf4f31d4953d449df2e541ce142cd536446d4e5096e13f2550c9722cc32edb279925434f5404c1053934894f8489ae721626b29d82f94ad0372b5cdd)))
(b 112
(b 109
(k 0x29c309765094eb53cc285b2d73942fca78c9fa2a4e512aa141caf5d966ed1dadd)
(b 190
(k 0x859aa6e9fe6cbb4e9)
(b 199
(b 46
(k 0x76c0d113fc2d5ea44aece90aab5dea74ca4217077a9d6819fe44d074bddb19076a85225398a7fbf4769fedd)
(k 0x2d50e6b9caa70b5769ff0b1d672ba4629ae5abd4465ea799d2629fe7293d4d4f50a75aa27193a5da1ca916e9073fc5d9227fbd4dd38cf326dae4b))
(b 208
(k 0x1aef53b51946cc30ed97a3244bac7ab94dd2327abfc404f54651b5a8fd285074ad1b7698a20eed6b9ca6e86bbd513395fe4b)
(b 217
(k 0x42c3563285bb46bbd4e914228442ca197a44bb2256a4d92a5cbacdd0d741e32859eaff07b4e5da6e9fee5)
(k 0x3d4554e4eb39476a02728a5b65ea464dd3b6172505ac2de67682854f193b52b395d72f11975a027f9da9e8dd729ae1af0b395eb1b))))))
(b 117
(b 171
(k 0x5a942f53b43ae32a497688cf4dd41c7aae476b5c8cc84e5)
(b 155
(k 0x4e41544d9ca9d493cc612ed25314f540c538a7225033d5765450b3d4bb48a6a202bb2440aa935d9823894f0b4d672ed26e819dadd)
(b 159
(k 0x272615ca4495224e3088da64e3f65e71cb50713d80a4e8da0e0f2a71c4fd3049597c6425526419421279ea5efd41e5a24c3d52253a847981824e7a873d52b20d12ed)
(b 161
(k 0x60ce52528cdd2e4496326ea733d4844a8c27e9420734fa54a9285765187accca348b642ed2a499468c8fd1844adfa83b5d0b4654e3c8a74650b27695a0e85b5d22d5)
(k 0xb583b64d5464bb3051b3a40a3619e6d72bd231ac8937616e307ed2d425797246569444b90bfc6e333d8598af5)))))
(b 102
(b 161
(b 187
(k 0xc189a84ff071aec9146542eb35c2856658aa440672a4ace5da5e898d77e9fe254874bd133fe32b5)
(k 0x5abf50342c89841ad4af3fceb16a6a9d69312144932a15d9222ce89a853321689ad4af15e74a6a85b5672142eb35475921859a26b906b52bcff8cc1ce5))
(b 171
(k 0x3d507445130af344897aa0ea10a361952889c6d7484e5)
(b 141
(k 0x10b5ac6c0fd48c6d1d44d234ad25445860b185c1c6096a569631b23da2f51224e569545497ca825497681b94d5)
(b 131
(k 0x4648da66b4be4fd11181bad014f51315e89860a0f0b23d114a9fa52d11245070ee57a0ec150bd52115540e5e7aa3aa0a02e5)
(k 0x50bad0740444dfa0e357c2d07445ea15a9699e9bcbd3d38d1342cf5405070a17ea0e86a1719759f270ad4e5)))))
(b 107
(b 114
(k 0x29b0374a0e7fb8c1d2a12560e8dabea8a6a0c14ca84874848da4249a55b62272558bb40ea95304855a8266966f3048518295689caf5)
(k 0x3d52ab505ac2dea6c9ca12381c6d0739442e0e1ab07305b6ed9c9fe6123679925305ea6c889c95da4a9ff190b5719da6aa363b4613d50b46d32889fefd09541d0b769cadd))
(b 155
k0
(b 97
(k 0x242ed244e3384c313542ddad5048bb56ad1050ad5da6bbfc509da90976123333d439254a348499304ab3fdaed905db660e2ccff169a58a25d9627ead4c3315ea749bb11)
(k 0x60bd4eb464d92aa719d674a821557ac2e3296a42b5294609c6ff3743ad72588a4a7290926a108975ac5766e838a426ea670b23490ba4913d444a26908824cd227fc656aed))))))))),
(b 192
(b 144
(b 92
(k 0x5cb4cb52c413eb52ecad42c8b63b5ce3324769a2096398c2bb1e5a64094a58abc2896a38912508c26484fad522408f2cd)
(k 0x912ec5d98a70b1c892044bd5a5d8d134cc5124611e4bb4cabc2bcc11847131d0a3c8ea3e84fad4ad4896240912cd))
(b 123
(b 90
(k 0x95077405beb938d3d44ca1394172fd979be87a0212f819dc17d8a56c05ca11f0b255c2b708f2d5da52952cd)
(b 153
(k 0x7ea0461e5e91a1699154524813087a34add511c489)
(b 99
(k 0x2a8fa4c92a3aadccd1ae7921489)
(b 189
(k 0x4dadcaf334255561556e5299a5895a57a3c0fe812656e5793ee50af5c606a0a2279)
(k 0x9f5d9564cb5ca52b4b13848084faecb1315af4305ba06028599a4c8f2708709563ca04308f24f95a87a5430a64bbb392f3950f02660297e1d6ed7102e12be867f)))))
(b 179
(b 99
(k 0x20e7193ecb14b4da5e8096e82a2e2ddc6d31415a5514a982849324089f5b916d7)
(k 0x34c0beb1669961434aa6da627dc6b50b72bda628e9b32ce1344e31c4b14a848b4d672c59aad04aa6d6a248f24299a718fe4580e35563a547f264e356956d7))
(b 193
(k 0x1aecb4d8febb04aa663e10a4aa64ab2ecb73f98e0b75c8e55126c7148ab4e32a281897b7ce527ccd3f9c6202df32ccd294e1489fab5)
(k 0x1a71f32ce143c2457263c045098255902b115d8fa06829c2878c52e4a132c5d96a3c98ed7809fa4bcd34047f344cd384cb2e4c513ea3a0262996a158d0ce3)))))
(b 147
(b 123
(k 0x791ad1709181a9e8fbb50f25e4f81fd6e99204952449f5ca43010b95b9095595ae1256629764d84be0aab26d7209181aac9f154e111aa3a6d6ed7)
(b 158
(k 0x2655a2aab94f542a1cbc3b60e62a7b1f2ec06b8faa65ba8572769525d96b0109956842c1cc12ec55508f25bb2d0f)
(b 193
(k 0xbb2dca9314ab334c32f4818fe65a867fad426e024f4951e485235fe0f65ba64953f8a0a06a8af28506b80996a7a0e7d90797d5522ad)
(b 200
(k 0x5ca44ab1225b996a1040a85573d08fb1d1a3193e54888a356a213110c4451c47931d5a57a14bb)
(k 0x2e646d7095489429ec050f16e0e182ad40d7015c9aea10eb8892aadaa82d32f2b96aa12a4af2b50a08f80a8eb91dc7f53ca13ed1f334bd2bd0f10156942a396a3ab2d3743)))))
(b 127
(b 111
(b 90
(k 0x1ae9f3847b1bcb72a454b2c255a6769c2658cc255ae528aa699c2519974d)
(k 0x142d335c3131d0ac1384a5444890db5d50a3c87f88a8c1fca944adccb079184a19e87a4dce141e8621676cbccb34ce145d274aceb0a523676589d707aa8a534ce16d9fe95))
(b 99
(k 0x2dcdb1cd553fd3d0ed7fa0e2ad24295daa1a5e6da0f130953c9125896e6d922638ab030a6bb55e5294d6998e6b876a8d6285)
(b 105
(b 84
(k 0xdb97d04a3245510a498532951b61b62287c4b4c8c2388db488f225e6da652a58d34197491e491759af110db4aa0e7f922c7)
(b 144
(k 0xb9489325918e29afb81a9295)
(k 0x10f47d2a6089522281a9a2692450d2ab8a92614c80723d3fadca3195233d143a4a1675a3e7d9221d32f42cc71d3073fcb19b84ca34b71943d26cc928c3ae4e91544c72c60755)))
(k 0xa1a6c3856e3b495385722548958b2507))))
(b 122
(b 141
(k 0x2b441cb95d9165b8a1c2d5a62a6ca1aa24daaa16285314ad525b685a84235421e83eac4a11c48d1e52713685a46aa26f0540db6b5)
(k 0x4bc83a851343c9b98ae12eceb30c5880d6953ee869b5691a2075114346a150b509fed3))
(b 112
(b 204
(b 197
(k 0xe3154a104aad5224c9427f20425576b10e34097634872c0d322a87d28418d5a950c2568f49f0696b9424f95522c9)
(k 0xab352d4e10d75dac44060670b250b04aac4cb5d885b4d2240848b84ed405931b))
(b 216
(k 0x50e0e9b61d5f46d2f2c50b3a4551848b0e9699365eaec3a49169a8413780b965e091978aa8dc0d3750d0b205ae70b24194723ea42838d212124cbd07448c211164b5cd332d0b38522b5)
(k 0x5097609b6bc0c1aeabcbad45a4c9cba8522a4a4255)))
(b 182
(k 0xd12c4d3121aaad47fa7a154325223c932d781849caa913fd075a895064ae535488555d90258a16d73850a9f0993ecd17596a0f2b52651f154ff69992af)
(b 177
(b 92
(k 0x42ce32525093684a42a4a26d33940734161d2936d2126d7689922d109b589026095645b5c1621fa139748549428d32943f52d2159cab244cbaa9d6b5)
(k 0x1212ec5093e5da14910c32e4b5b383a50ac114299579ae589574d2264f9ae81))
(k 0xcb1e481264c52d4bb3240c2a12d513699a295))))))))⟩⟩,
⟨⟨(b 96
(b 113
(b 90
(k 0xda24cb54506196a8b690a996a3292a8a4988cb14e728c93b48931bea239071c951d1f91d4b5255158a439ce81093308822a906618fa2c94210e62c953744d0339)
(b 202
(k 0x9298502b0b8c6744cb53350f10612550b8d0237a1e6693c24ae30a5023799a8796aa5)
(b 188
(k 0xb35d604410a1e35612cd45451c678aca759b6999133d6a2a29442097e1e8ce14b4352d25baac281)
(k 0xa1b5d0739c39daf0f0fa164de4291a4381bd7f2d494a2b50c597a4a0b2a3319ce4952d51505544e74090ee3))))
(b 141
(b 111
(k 0xa3c754942cf35952920ec09e68baca85cb442e4a969224a9e6a28b3690751c8b2a298d8e9e7514c44b4c23ab1a12aaea29263cc832092a24c6f23cb339)
(k 0xe3096b8d4228ca1929268ea9287a6ebf20ccd))
(b 117
(k 0x20f2520eb50de23a0e9c986e3071d5e5a9c96a951391bd25509265190e1eaa10f550b8d3996a8b2f43c4de8a082a9185071c6f596a520dea52a5691d4529265490e37bdd010b4c654a57b8e4afb)
(k 0x6ab9cd930caf0754a90e738955a8a1619ea579f63d4bd22e7a94776ad4c33ed9aa52a45a825b8c19d024191a37abc910af97a72b550952c5))))
(b 99
(b 66
(b 202
(k 0x204f72ec832d4850637196a1060f588de5ba5418a5d1bca55a97e4082a83a82a045d44c932dd8d4b57266a445b5c68aad222ee39e9eec68415c73d6165a79a3a8d)
(b 226
(b 153
(k 0x93a2f3d2d642aae96c6523063518425b8c52dd028090f25)
(k 0x1eab92dd1b172418073252dd72918aa168dcac10e62d3d224bd3d46a2e2db2d4f525464b14aad4959173ee4a8d9fe7a9f21f6bf3167af7))
(b 82
(k 0x11d5967b45254834a59d615815256d0e3baa2a7ca7b4163403b751b53d489715b5eea4863491254732571a3b2d)
(k 0x1711f48d514a33dd1d092d1e2a71a560834ac951d0a30e7468ed163223a109b451d45088436d071a56e21085b9723948c965b81))))
(b 196
(b 90
(k 0x17e2541d3d38cc516d5f9728c98a465119ebd435ce3b6a0e7a86bbdd172e48cb8cc54e67ab50fa248b2183192d4c5328da3042a4fa718c6bf28cb73347325)
(k 0x2c934391025d9062e96a6083d4ba408e52a490c42523438d39409252a45d60a3a468b26d))
(b 186
(b 90
(b 111
(k 0xde851948d06582b045c94a4398a54974950aa418eeae92a3e95292a2a39)
(k 0x2a64aa29728ea2a2113d7a90b510bf9ea2a92813c26b9a2a04575e69e8529736992a2a18b2557551475157a8e41519398d5d5297242952c1))
(k 0x4f5ee8ea04952d4a8a4a2c52718d0a10aa8c150251952c1))
(k 0x14530422e8d2c9833d445150834684a249464a9764f4c14082356a82cf5254547218325093078bb39544b70cb1515d89a8a8a82fcc595da64a24f3d495153156a3948d051d))))
(b 111
(b 92
(b 196
(k 0x94c6d0b54423691938c273852ceaa518d2942c87069a58a2b112db42c702859c630a321dabf216e31cc940d2a5488a238d39294c33d)
(k 0xb1186721cd04162769c63935cea288d21c6b1334914ce7242d194ced325544495625f9ce9c9da5c845d62d72e4eda09698cc5442dce87a2e7187bda6329c89ca2b69464c33d))
(b 90
(k 0x25a62ae41a586898739bcc54e48f216479d5ae9b33414d721866312739a366f21c8f20cf16b9d618ceb3c48f20d9aa5)
(k 0x75528fabb02950f453aa2a1ca7ab4a32968bf076cf4db66847a0c536b9725fa94c28d)))
(b 117
(b 92
(b 196
(k 0xf5072398c26d0e7308e6a7a4e9c98238dea98cf40e62552843844911d4c254db42468e7d8c253ca93d4d91bd0707360c9d317ba7214abd42dc725)
(k 0x152738ca2287839d476930cf42833d48c55391d4295229c821def6930871c15333ed2726ca9454eb25))
(b 100
(k 0x13c733e89b3d0945c89a3d0c3a09ae39812cf4f52e4499732596a4412293a3a7f8b27bcb44aa287a3ed75244b94764a2e4871ce8790e8c843c950f39ed2e310596a32f74767a61)
(k 0x17afb2bc7d26c2bdf65c94a0932f4f57da94c239a34c11867d8665c91637820a6549936fb92837d5d27399ea24c6b3d48710f7f9261ea16b91cd5291)))
(b 114
(k 0x873aaa425af76b9c65ea267a916579524dac41aa610e50f2544a84a91a0826a052596892a544554569c4cf52c43cd2d495aad73eceaa5)
(k 0x8997a5ba941d59a1ea754653d619f63c48324c39d0649a8d72629aa912a4b1)))))),
(b 90
(b 111
(b 92
(k 0x2173d61494a164daa2f136c478c63da9a3fb344bd013454d9ea5aa3)
(b 112
(k 0x9b0e57a936a29bc8d09b6b91af113d4da8a3f9565d08f42cfecd)
(b 192
(k 0x979bef517212fabb3cf7404ed729bd1342c5c8de3193ef1031a1465548f64e8aacd)
(b 182
(k 0x4bd1d4554d49d2d0b3bc71a7f897a16552ecd4b4a8ab0a5adb19a6da8a5188dd14f17a9373d)
(k 0x13d3c53e5528c27d1e5fa869392e558c65d0db8e96727ca39e89ec74fd51e8a6f82e9473d4343d155452769a59)))))
(b 112
(k 0x1256fcd4d3092cd46a4a8ba4bb349aa34c31542a5a66f98a61996f50da3e87a3a885b9498896cd5f98a11e72ddd0b0f5ae9b)
(b 113
(b 144
(k 0x789b4cd25ccf44c95494cb)
(k 0xa91fe4eb34953450f1ca68840a74a9494a350dbe7f23a549a26691d729468d08f7299a7888f475be4aa6c3fd521531d30cc572a5e899960d69d22ca96fa0a0daa933c8128c9537da2f5))
(b 117
(k 0x515fea926cf735c26df651a16df22c24b0185a6a7b9461468b0daa6a4aa97a9dae515b28c97275259394a12ca54d876c946122e16cd)
(k 0xf56f9367bab44b87a9b4593f5ae929561eadf1b50b3c51349497a16928c64da22165256db355ac320495)))))
(b 82
(b 117
(b 127
(k 0x1da6125c25d3630adc7337cb93040ff749867aa308395925859ca6f9fe9d)
(k 0xa33fc3edee4da36439febd22cb935c34df66ba367b972c31865192a5b95e3d9ae91b7c2f556579ee5184fa748f618404d6ab2bca34586fc0444a867db3cc53dc7305db48490f67a8e9fe5cbd536e5))
(b 96
(b 92
(k 0xa6af5290af7a97a50c3735c5b58c94db)
(b 50
(k 0x85b0cf13dce56b99eb12ac9f37ca19ea8999a1244d5f67f30c6d47c5b3a4f56fae4436de6fa0e689a66599a10586b3d133347f3fce63953e78986af)
(k 0x8291dca7ba26cf10d50dca6f9c24b90e89af4d132ca535ccd153729966b986689c23ed9ab10d73f80b2bd679fe861eadf495510b71d8f8fb2c4e951e1ab9)))
(b 129
(k 0x8b5c8e6ab27ca325c0c30d4f556518434929ea26ab28cfe1127f27cda2a9b6bd2141eae51048e558e64b8fe469460c2db2144da266d9fd2aaf)
(k 0x172ff2c43ed5e7ba5a44a2e859a64f9c2519ae6296261b6cdf))))
(b 94
(b 96
(k 0x96c31d4a5110cd5c9e27f987350af0784a0bd6dce5112c9874506fbd57266a1657c954d08fbd5be8795e24adf789b65146da1a3fce49aa8b110ff255359a41)
(b 105
(b 72
(k 0x549164db950f2f44b44cf73fcc30f5619a65797ac10a95c9365797a6192af109b3b8fe76a6a1a8e226a7f0fe38a6b3d4951f30830cb53546a16cd)
(b 84
(k 0x410133d6b2128821e2c5335b6454f418dfe8691a3f9b636c8d1fd9a590c295)
(k 0x4d56f854354d07abfe223f90f4acf418c9b254cda189b37ccd3f87d254cd6dc944d6728ea8a3d4e917a9542cb74d67a17a669fd1f9291a17a61c9d353a61a61)))
(k 0x54b5cbd089becff28ca96db34c530cdf0369fc6f559466d90a0db729bd0f254a357b3cb7)))
(b 118
(b 92
(k 0x124549d27a916528ea58afc7f214162871fcb23e8bf4f47f434e227d0d2c47f4290d1473fa2e7ecf50b3b5070b1768fe7aa0f2523492b5)
(b 84
(k 0x89abca937c4d95e928da2c9ae7b9520b27118c6d0e49b2c58608b2c98c42c6d9e9c47f26c8d66ab44b83bab4a3334af26c624f8ac8c325535351c48a0ee9f21c7f2b4af22ca92c48f234b2b5)
(k 0x1166d1d5252f4394e23aafcd10db9c8620ad22cb33d36cc24ba8c578ad154db9c86fac2ad2bcda8d)))
(b 111
(b 92
(k 0x3b43a59a3b5053dd630d42cdb04fd0de208724e1c611443936ccb58c944bd464bdda6793e2e90a06176862208b215144db0e45d215633d)
(k 0x6da4ad717e4f9e237b9559175134f435d0a6d8614467aa309a9053a189da4794a5ea9a4b88a92b340927f928789fc9b9e9fe7491ab7))
(b 117
(k 0xbd4acf4ff1ee7ab0c4a9f651b7c4593613d858924eb7d525e8db22d4622c9b2a4f558b941fe970f94603a4b35b9ea8cb7274c2cd)
(k 0x1752a54af4c523c8d1cca336c9b216589526797a6da5c851b61b68ea1a9aa9a929642f42a95589569d)))))))⟩,
⟨(b 202
(b 109
(b 114
(k 0x27cbd25cd12a41af1b5a95e729a2850d72c897b44af209de9d0b57795e689ca7d030b3d7a3d9124b936529ae0e22c9c230af43f4947d3f49738c7ba16d7202cb5a89d16c80ad47f25c6149da295)
(b 96
(k 0x3acfb414f742c8b0e54441e4aa4e2098621672b0dae6587bb6d0b3959a81)
(k 0x30a5c0c2972e4e535d8e56a34bf11660aac2fd7a1fcc767996529a26b8f7305015a91656a545f8aa4580a82cc7154ab064255a90a89)))
(b 144
(k 0x2d4eb41c19f055797a5d9822bc85075cbd7a85a5cbf66bec132ad6697e6782759e4aa04c12655e11ad7274955a976f7)
(b 179
(k 0x15b5f8feab22c970997d92a899beaf304344de99982bb3340c3736093a9998e4aa625dab4ab9129992a6391a2348966827d0a4ad2d614d582b5)
(b 193
(k 0x4d552df2951b2d47b3444bdbe5e9a2eb44c15ac36f9ca89a363d9a23acdf394d15483dc056a710e53b9be3ee363f5a29b0cd7d97a899fa6b9a2679de8d)
(k 0x1530e53ec054114580c74cb1d668a36fd02053ab9678df3955a6b9ee6894a3056a3ea342355e5a857b3cad979da17a6792e8d2ac892fc17345469c68da75f735)))))
(b 226
(b 109
(k 0x34a6cd10eb3457634a147d9de6b9729d0d642cf722c7d0fc8543d762d5823492e952ac67872b5ccf2f53a429d66692e62a044a9f68d9d64b8551365492e4aaec1652a9d7b9da89)
(b 144
(b 171
(k 0xaf4b86a61cbd334ad274a5372d4579724885495ecd4b823d2244b356a5dd1c22d3b1b)
(k 0x4bbace50b5729d70130c813b42566215e972d41ccde4cab59a7184e9224aad4c3295ae11295244812f59ef7))
(b 158
(b 162
(k 0xb542c9513a81214cf46c859a21caed1f)
(k 0x2e53ad114b5c96adf2a42ad9e5696ae5294102df5c96a9e82053adf2d5ca8d99a1275fb7d330ad3c8d33116b1b4abfc2556a6192e5f857a04892a4b56798af7))
(b 179
(k 0x3bd56489bc5d2640f2ef3ef0e71a5a4b334c12042d51193a829aa5a5793747156072ef5a9be5e93654c6c2d52a728cd18e4ac9d337f9d606f6bad4cd2b4cf255ef31)
(b 95
(k 0x4a4f7564ef514102cfa2bf437dde999ca949f701099c44c71168a7b90a36cd46f9fe47996758df8d8e5404fd344ef27)
(k 0x19e6b5eaac912eca50b9245be729a2a90a55f97a1befb56b34759fe668ee8d9ca77ad472aa68da865e9d69795e0e6bf25ca3a4edf05d48ad5ff35))))))
(b 208
(b 82
(k 0x82984f7679366998a729866baac55304a52644d94a61a442c536559be1b6a08f277e357a7e9ca0e574b3cff1357d9d2a09fedf3f572237353a4ff3dcfd3bd5e9d)
(b 94
(k 0xb0977591652515a4d99e1fead749760b29d2b4d733d01414f7115b711)
(b 118
(k 0x494ab1e45a8c22c95a248f218a34fd)
(b 70
(k 0x52ad4a90d1224975894abb2bc791de6b96a4499eab046a6c5d3bd6a5f86dc44590593bd6a8d54976495113bc8d18d56910b537cff344c32f4b1889fa1d3117795e9d)
(b 58
(k 0x3a48d1fcbf22cad1645d224611c47950425e8d3ca821bebb886792ee2244a4a9d3f437ca92d5de11ab926ca92ecbf2b466b6e2291)
(k 0x2d51aef2ec890889e4c7184bbca8e23e8a90ef3e8aa9b2ad351de8d36d2239))))))
(b 92
(k 0xfb3f48128298b030b5643de225aba4ca8f71a6b2a08bf40b027ea62b1)
(k 0x1597b99a7d8dac760561494810a92d4722e888becfd9987ead56131c9b1b52566a1e40a441d26d1348d88ab2408bd2bd2566a1e99))))),
(b 122
(b 121
(b 144
(k 0x2e52f2bcbd15e8116a15a5ab84b23a95e3cbbca911d25aca7194aa595f0d26ac3a9a296e33c91303)
(k 0x2cb0d1c89e31ad4a93dcf314233c595794a459525e8389cd355aa340ea38b5d5a5c9124095e509a69b))
(b 141
(b 111
(b 211
(k 0x12f36d0b2167121a8d1f46da167526c919c297a067ba024d850e1ab926e1663)
(k 0x25f5507b3b94b051f409e71779d43b4f67ba164d9725298c24b0d41e4e21b0b1ecdb82d9423c63859b611e4fc2c9b36ca528685a5e7b82a6a4b))
(k 0x26c1c45a106359e438e96799c452daa59318713bd27445034d4db3aab5050db42d272069b3193e09f50c2d2726e0ab9))
(b 181
(k 0x56b54cf37c9b2f416ae15e9a65c84694a499026b2e59e4d9bf050cf8599a6d936529d41cad5569c215e6b2e50b36d9e4d94aa9)
(k 0x52b8c18d4e5491a82b847542c16b016f93e5299a6a9c629c6369bfc5aa068e94a0daa9354d327ca5334ad538ea12569c14758589f40cb538ce16d866c7cd5294e138e4eed))))
(b 114
(b 162
(k 0x36ebad332d231d437d9615e58972d38297a07758b54df3ac3ca9088c1d622d57242dc6d107594a823e9021055cd04b22d61a858e20b38749d111c64a20edb42c2d5b67521ea904ddfd95aac9e3ad7)
(b 182
(k 0xcb7494eff33c1ad6ad11be709f668853aba3f9ad9e69867abd730f044c2c7f2053e4d9be24ed526ca92d54ed7)
(b 192
(k 0x3dcfb2e4e5384d30b129ca9679aaed0b16a9723f96a93b44df2842b8e26fa1ad7)
(k 0x21e68996af2d4a935c415a6679966890f53ac226aed3fd0f4352a6bc1c4361e6894a7082c4d6811b48b27c63099358c6a70b17ca54a967882a9d0d6b942f7172939d24a8879acd72d54edf))))
(b 82
(b 162
(k 0x3eb5dee6332cc323ab92acbd2bd233fc25e8eb5d4158996579d434e1e559865e9c65c88fae4a52adaf0504f4d96249a26689167b986749b65297a6f8d338ce937d5ec5)
(b 167
k0
(b 194
(k 0x52a9ce37fb0d0f33cd7105878c63a8669d4ab6b9c69bac46f9ae3199ab920a6f9726899e10d82b3e1e71abc44d07344e33955e5c8e94d5bec5)
(k 0x879625ca56cd1da5c95e52be50720ee909f7f9ae0ead75899e5c8d72f4b937d2330ca193c446f9d26d94ac5))))
(b 162
(k 0x4dda2d3384e341cfb23a71a1680a464050b2c5ae709fe57d2c1dc9f2c56a3d8c652936669867fc9c27c8f6b83dabc9b23ca527cc369883b44e335c8d58c143b9626195ea9)
(k 0x19a6f9b525224950d754a9693a0e4c92f3fccb43cd7097c149e3da96b594a9cf7)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x40000000c0100110000000000000000000000000000000, 0x40000000000000000000000400044004144d0000040000000000000000000000000000) ∧
ClosedState 279 (0x400000040100190000000000000000000000000000000, 0x40000000000000000000000000824824904d0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x2040100110000001000000000000000000000000, 0x40000000000000000000000000004404944d0000000000000000000000000000000000) ∧
ClosedState 279 (0x10000080000040100110000000000000000000000000000000, 0x40000000000000000000000400024824944d0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x2040100110000000000000040000000000000000, 0x40000000000000000000100000004004944d0000000001004010000000000000000000) ∧
ClosedState 279 (0x4000010000000c0100110000000000000000000000000000000, 0x40000000000000000000000540044004104d0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x80040100110000000004000000000000000000000, 0x40000000000000000000100000004024944d0000000001000000000000000000000000) ∧
ClosedState 279 (0x40000c0100110000000000400000000000000000000, 0x40000000000000000000000000004004104d0004000040000000000000000000000000)))) ∧
(((ClosedState 279 (0xc0100110000000000000000000000000000000, 0x40000000000000000000000550054004104d0000000000000000000000000000000000) ∧
ClosedState 279 (0x42040100110000001000000000000000000000000, 0x40000000000000000000000000004004944d0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040100112000000000000000000000000000000, 0x40000000000000000000000000004824946d0000000000000000000000000000000000) ∧
ClosedState 279 (0x100000040000c0100110000040000000000000000000000000, 0x40000000000000000000000000004004104d0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x40000000c0100110040000000000000000000000000000, 0x40000000000000000000000400044004144d0000000000000000000000000000000000) ∧
ClosedState 279 (0x4000080044100110000000000000000000000000000000, 0x40000000000000000000000100004424904d0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x400000040100110000000000000000000000000000000, 0x40000000000000000000000000824824904d0080000000000000000000000000000000) ∧
(ClosedState 279 (0x40000000c4100110000000000000000000000000000000, 0x40000000000000000000000400044004104d0000000000000000000000000000000000) ∧
ClosedState 279 (0x100000000c0100114000000000000000000000000000000, 0x40000000000000000000000440044004144d0000000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 122
(b 111
(b 141
(b 163
(k 0x10b4bc4d9427bb7cd914e23c9b489a483a160a315479b295)
(b 167
(k 0x13b451bd215a4690df0b294954e41bd364a90e4994290844954a727672d9)
(k 0x54d3b43c5a6629ba1e9cc2d13090a764a0de93c2d139d8d942c831155393a8f2e61ef939c11f57978fa6ca8e8e99a8aa1ef5)))
(b 113
(k 0x2a4790f296a54a12cc852d234826174a13d4789ea7d1dca5254729ca4404937a44420f59b9bc63234729c887bd4ff3c4a29d)
(b 121
(k 0x1cf133d4f1484af0876fa429d2c4a91697a9e27b95ea1)
(b 117
(k 0x4dbacf52bc7aa742761f2139c3e54e4e9e6839ea87090c064e83a8449dd67aa1e909f20e4f5478449ef0f3d5b295)
(k 0x454f149cc311e43a8e7ba2e3c92a85986e7484d908f469b2508fa6190a3c4f939cf51e27bb652ab1)))))
(b 90
(b 113
(b 96
(k 0x3580ac08fa24884a29ea92836cb50f1f72a314a9496d23906f1b5be1e8823ece45b545a3a7228451c8edf3c4490f4f597835a34a185873d14f50f63a81)
(k 0xf16fa85054dc4bed23e8d251952f5139509d6142f93acfb1c9cf410f16fa269285fa6cdf0d6a17a9b72d))
(b 117
(k 0x1945d1a4950a1108d21c9f66b09db9d27399f62852f475eaa50deb48f51ad428789330c7d2946b3d5f6a925a9c8518de49894d2208aa12b0b0aa7d9526b364720e46515512a7)
(b 121
(k 0xfb4e4730f1399eab7272a095244872a12949d)
(k 0x16e7a9f6859427c9ee53b5c273136b94e358408ea78b5daaa52a46b9420e6a53e4eb3d4932a41554e409eaa159b4c11ea9509ce529f6072f92dcf5284f76bb0c9d))))
(b 167
(k 0x12550ac4c3274bd00cefb57a75be7f9eac501f70550a0d625b9866294a4eb5c9385f9094a57a7a509ae29c9d254758384ea848d6289bb7d2542df6bf)
(b 76
(k 0x78a94255627d94abf0fb739ea6695217e813ed4a699ae9d)
(b 83
(k 0x29431472269ae9c9f641d173ecc544a850f1b26b8d64794a7d9ce5789a879073ecf33c4a13ac22db28958a9c579ce7d87dabd8a879ae1ff1d43d0b4e50510f85bcceb3ed729d)
(k 0x931c8f5465295ebf0af4bcd9224875f99aa73d48514a5e95e549ea6ca74b702c4daa71c97e4284a03961a9cbd3d5122a4b941c97a424cd0f0af40a1f210e68e8fbe42bd8a54bc421eb9a3bd53b1d))))))
(b 90
(b 226
(b 113
(b 96
(k 0x2027da6e7fafc42de67f99a28ad413b37b9ccd7f90268942f53c48b9fe1cec37c92745d2f789d64bcff3e5254de0251c7f2fd557d92d5554556cf33ec45ad647a6e54d1deadf)
(b 46
(b 165
(k 0x51c0b2df2dc81aa9e635ddccd25664942a396a39cdfa2d4c2a57ecb1465aa5a528b750cbcd1)
(k 0x43de6bf404f13fce7085bccff4bc515f99ab52144b52f7fa6292a6e758f139e0217ea17da2e126ab65a56df))
(k 0x1fe8ef53ecf11750b36c6d435253acf30dfb69f64bc25f47a29f6addb5251b5ea79886becb53fce70d785a1e7fbe4b3284f12de8225)))
(b 169
(b 117
(k 0x4d4254d64ed552d0295ea339d93b5b4954108f3d586918fa8087ad2d967bd150b14647a164993665952f31272aca1ba912629269993a14b4551a032f)
(k 0x11edf0d73dd56739ea4b996528f939c23c6a6c8c67aa947a91249b2ca325d4ec30a573853cbd92499b24490e549be4b8df629aab3))
(b 141
(b 164
(k 0x27423e2e6589bc2cf51eb173c56adf2942ae16509527f94abf10db689e8792e7aa5ab7)
(b 168
(k 0x112ab23c9d284a52a54731421e392f93a5094a54afc8b10f47a4e65a668598a2730b32c8f51cc52f80a8aa2ea2516b5)
(b 165
(k 0x2b72d4d48789b30c1ca7697ad6aa59a572924e87839d1eb516ab7a285aadcb324f2f96d1c29cb3aa85494296d556e12a5f12b379e28f5a98b15)
(k 0x2968f3b3140a7669be8f315fe8690b5abc53714e435455a96654a8e16b338b84e92f3347d8af7))))
(b 127
(k 0x5296af1047bc4f953893bc4ff3ad6acb2167ba3e759febf14a858599bcb5061a9e8e5996a8f7fb9c22ad94bd7e5996a24f2f3648945cc3528b70e48936c9d07b4ead596f5)
(b 197
(k 0x1468993afc0dedf5ab9cc5047ad5ce5f98aff09baacb55f9966f98a5994af30cb5a98af102862abfa39665b88730c8f32cf11045d28e952856af5)
(k 0xcb7a9ce4394ab530c9710b405ce1b3717c8a37aafc45d5953851dea7c9ee79c9d7e5b88fbdcff204b73e5013c58aa1))))))
(b 202
(b 96
(k 0x828728502c323c8b34c952a44087a348c63795249afccd295130935fa2630d0539cf33ec8f4cccd12630d2f408d266be5beb90de8399a266ab43c957ca0a17e9343de620abf41c95335d6b5)
(b 86
(b 168
(k 0x972ccab2d425d4e1aec323ccb315573325e0a2a72cca96b9f70f087a556a619967d8d9174a15f98b41)
(k 0x75c050744ca135ccd1075f92a508a3d151d6ba5a1cf373144de8ad72867af701756e2792f6d37ca71b5ae69bcc39e7a86a6a6fa0eb692a96a26fb))
(b 76
(k 0x20ef93cceb1373ed7e4aaa41f7554dadd1307ca6ca96b94a509a6b3098bcd076ba027392a6da266689b294a144df2b5)
(k 0x24cfb5cbac43eda53aaa509be7dbcccd0b939d565292a5482eaac9b2957ef90d785a0a869729e96a1aea779a262b6cd44df72d))))
(b 218
(b 196
(b 165
(b 70
(k 0x196c34bd1d11d4e97e66a5e65ae451e4a75a7a5399aaaa3ab5)
(k 0x350746d494db29c51e3a978bf658519e4411d46d49702393142959214e8f3c49543d6a51822d3adf5c86fa753d46d6d4957e5109d335724598a5399699))
(k 0x25e87ae4d314797a3a86bc48f32cd716e5fbccc506b6ba2e13b6bcdd968ea0ef70bf5064a9ea1a7ba6e16ed54dc97294a92e4d765a26fb))
(b 208
(b 216
(k 0x2fcb52e4b716a4e9a437d6a3eca9414b95f8b55b9423910778a0a5f9ce19a5f83c48d426b855538fa397a85517e55966629725b8e45fa747d1947525df781)
(b 206
(k 0x3c5371f67896e629cec0c9432dd70d47cdb)
(k 0x97ad4b72845b96a50c94b336c051c0bd4fb9ea3eb0a263485fb9d812a4753143e8bab70a95f96a9799a599461554e65944128aa69c6a24172f53ccf7144cb6f8b9669f60a279e341adbe50bd57e9d)))
(k 0x47de2999f7250f5ce9f68e883a546d92a24f33e4266ca8e50f7c9d68e9e74126421e75b7d1f4ce3a0a3c1e96f14ccfb929e69d)))
(b 196
(b 179
k0
(b 125
(k 0xfb1455f9725a9e6ff43444d6e5abc46fa261a48136d3da285fa04954bc275034556e76132b72d5e2f5)
(b 197
(k 0x5b4b6a1e5aa76ff434fb4dd1317978ace5aa762ee78a053baa8d6f5)
(k 0x3d4a543cb545c2050f7a96a739f6b9039e76ffa3a2e51443dfe6496b3b37d177aa268f0e7a385c547a2cf543584204fa78a7693d55ea86a6f53))))
(b 96
(k 0x28a55256547a8b6e5479b2abf2888283a7d9e38d34832d86ab20e0a3477aae51340d1499)
(b 216
(b 46
(k 0x6b93298bd5274042e56e6fbc41ea952dde27ca62334b729d321eab7314b30955594a51942c6afc325ea509beb940c54739be5b972558d650850a9cb941c6fb9c539cefb13652972558df50bd50345)
(k 0xa914a3492ab5314b32dca116e59a0499))
(k 0x3c42fd4a509525b8d345264f3)))))))
(b 82
(b 202
(b 96
(b 167
(k 0x22ecd15f0750d2b22cc537c2c5f6a120e15f3747df690a864a9be50afc20ec3559624ba2ed7)
(b 168
(k 0x97294bd334c52845394a3aafc8e8b2619b285852b5c6b55ac434e0e7d98a52a1eaf0df8e8d657a16b9)
(k 0xb94050d44d1f11d438df5c95e66a26eb10d47dd6aaa6ea6a269689e0db65bad072fca152bec6f87b334a152ca53ec6fae48290832d4e41284fb4863ef3)))
(b 76
(k 0xbf0699ccb7509be5f92e55097578b6afd6e3f9663d087579aa5f96e2bd2e55435d6689be4f35352d25d426d0a5284d75992e85)
(b 86
(k 0x35c295ee1aeb34b97e1eeab509b458b2e368eb3ecf7334f34861a2268ebace93de7a0e76b9b4b309a2aac4650ca55afdf2a7)
(b 56
(k 0x5292e5097ef720ccb0976497e188da50933555043e6d21cc8b505691ea26ab07da95626996e45cfb35d4155835bed3d45ce74844b5b2d77b9554b4e939ceb4042fe1a8f9aefb44d96a7)
(k 0x9729c1b6fb4b883becd753bdd3d44cf3)))))
(b 167
k0
(b 210
(b 96
(k 0x85b5d2f4ac0b27f669ae5cc3c52de63ce4e9290e629cecb0f5589e2629727f95639cd72e61e172ff3ace744c2c4b96695e899ae62bd597451f295a3a8799685a3e5b5e721)
(b 76
(k 0x1ea92adc0fea5324972859a5590e3c8b12cca12adae6dc551315721)
(b 86
(k 0xb141a9cb72fc591925297a419665b8b30f1421346d539be2eaac5f84d154ff2dd4e908dacb)
(k 0x1e72709ebe556659e71539c8f94e5b8aa6d829d4241d2ccb0a77aa1e78b34659565f9f25c90659962d78a8ab29ce990d5443d7262906739ea08abd4b766a9cb93cd9769))))
(b 125
(b 96
(k 0x2970149c97bc57535c5c96257bd439e4ababecaa9e279c847883ed32af39cb9314a57f8bf2e52736d132c5eb2d1e2898aab9d4b7f85f9d42bcf2e7315eb45)
(k 0x1f6ab3d5451aeb4a8a359b67399aa74841eabf5b81e439236aab74340f5c6d565e5d5e658a266d53cb42aab75f9d485))
(b 104
(k 0x7aabc0f53fc547abf2845f9ae50a9c3edf28682bd7e2fd2f7a9e5211b4df28a909f6648f2163156ba9eaa4d050d164a751455388e6faea26f55486161f6f93a5055d54544cf1579ea9d)
(k 0xd75a49d1626ba42752fce7092ac53a5f972b8a428aa7a2fc3d354a71eb3d1b4db968b135c9d3ec1e2393d54e4a9724b9ae4bcbd2fcb94e99c5797e1aeb14ea42599d6ab0f))))))
(b 102
(b 125
(k 0xf558a54992355d5141b5323f9163c90e3ed1a5893d15578962f544d6d4352b2d06f5a9520f2fb1bd0f4e495579861ea953ccf13ed629d)
(k 0x11ec91e2d93447d9eaaf064a95f66989cac4c36ba0c8787a89aaf42cd721e4aa3eaa6c85f20c952945f9ae9ca3cd94e8f1047d567687bd65ab5))
(k 0x294830af3a946b50579b5921966aabcbd4ea64bf))))),
(b 161
(b 96
(b 94
(k 0x20c8d1650b1960e8da85859205eaaf1c43d4da1eb615350b2c8e217a8d544f94354553481494103614963a81bd5beb9)
(b 82
(k 0x319f47a8a231a948306352af485942af21631a4e439ea1c46342cf50fe6ea1dbeb9089d1d420fe891cca21eaf731886bdccb1ccbf1256bb750eb1)
(b 86
(k 0xf50f54f907193692aa9046a94dabd28c1051a1c4529ea6342d2aa2ad42a84d4a225236723fac2104a921cda4d41457abf2852ab1)
(b 111
(k 0xee9f92954ef024bbd0e8d25428c7e379263da724692a710831dc7d928e250d0b49dde21d2a1dcbf21cb263)
(k 0x28c7b21c8d1c483036cb6320e892818b24aaa42a63e3fa062aa16438532a4ff3bd131cc514681df1d24aa48d1449f1cdeab9)))))
(b 86
(b 111
(b 112
(k 0x5107f9a97e468ee61104670498ca1a928e63b91aa923c9ea4a3385ec351b3fd250b8d1e1a92c64f530a9493)
(b 92
(b 192
(k 0x50c54a91622c47f42dba509ea494e49c828afd627a992388c68694249984144fe648e21c5521c50e3d887294c691)
(b 180
(k 0x8dc5562511749f18ca908acecbd6ea5a491523fa4446841ce52744d62499c23194261)
(b 204
(k 0x5e94458a4e2e9463191a4921d0f1c53903f59d46468c62592605fce47f1fa8c5d24c8d18d7a87824afc4b11c3f439844643918d46549924f8e291)
(k 0x1d33949ca911949cfe31891549fe2335d058d9cfe7f9234d4e62a85))))
(k 0xa98e8e44549c8a9229e8c22aa1b4d0c928c4a2a88ca14554d5452848d4b46259a1b39055194713253e318f50f53e97d4554829492a9324b1123150acd0cbf274e5462868197e90c64b31548b25)))
(b 117
(b 100
(k 0x95081a5522204145ba8791a2c9ee951ba375658cce4c33d0391245148a1e4f9ee4088b25)
(k 0x28ccce5418ee1f992613d46d27c67294a11cc9104fb94dd36a4a2066d3247d155252541b69a4a89592bd522a9083394c21966320d4a3991e4992210f2c4b26d494630f531a4552b7))
(b 99
(k 0x49449482549394f9326d14a4f906309392aa041f93e2b9ba4790e0cc8d46596bd02fa152a368aa3997a0c69541cbd59e060bd4ac0ccb899ea226613d4554350208ab32151d27ccb3764ab1)
(k 0x27c232a53549f2dd66912c412247b5cb35483398c7f374a92454a4f843496599469293e85081b952a0965128d0a4f952399fc550f7319b562c9))))
(b 90
(b 186
(b 112
(k 0x9521a7d494930383f9746d154a109d648692a508be5c8ee418d6410309fd5a5a94203d47ab4b56491a2ab740ba479fd5a36972469422a9a6b3)
(b 103
(b 192
(k 0x6b2092ab52cc529b4a310312ab2550bf6eab27d15a5f8fe13e855a94671)
(b 92
(k 0x14a631ac292fc215ae0e56a71)
(k 0x2538882174a559a7b3905298d66868639e859b5c931f6722b2c104e9a6d0df5f9ea05d56c74a534d3323d6651d450f50d03907485234510f6b20727d1743d38cf56a89bbcdd)))
(b 110
(k 0x155970c7250639eaca92a8a2abbc294ba10731a94aa2895a4f8e33910e6893e26e64a265698cf5529b48d)
(b 111
(k 0x5238ce43b89f21c3898d0a28846dba9f564aa2b3273ec9424f0dacae2b2abaa2a4a9c89ec9c8d38bbc072718a946308ba3d83d1fc514382967aa32b4c695)
(k 0x4555911e3755d07d318ba288aa46c9d4a9c90ebf071494df519eab91ba6491a9c8e20935c9c50e06d9d9832724f25254c6ad)))))
(b 146
(b 112
(k 0x4f61692a6aad2845526a8d51447828a3c77234611f46d569424996ac9)
(k 0x132c92349f28ca52a45694a3190e8594212ac942d5251afc4f54d3248d514b222b0b2a48683f90f3b9eaba96c9d2a22ac921c99a7aa6abab4ab2b8c9e4ab5))
(b 196
(b 192
(k 0x64a947f0f52d4a93e946b88da85966390f5b88da599c4b7)
(k 0x50a73350e4953f4712340c6ad2a5ae499424694a818b3295ea6d1662d539468dab09021c92a16b4704c392848d64c341eb59bea76409fa3f48d5656f3d))
(b 236
(k 0x81c953d26e89a4a81ce4b522e81a4a40c5456adc52e4a22ab540cbf9eaba9cc2c45e8a142b3207152de7a2d4a51ce4af50715694a2b44166e06b88e68b82c9046d2dd6735)
(k 0x8ab24632354650afc64a4a4a90e469dead06d204a19e831a964a8aaccae83fa54ef938958a8aa46a8ab502a91ad7508332355ab7)))))
(b 94
(b 99
(k 0xc140c9ea4a14ac140c5927cd12ccdb2d064b5d66528965e95e0fe3f214ad2bcbd2048d60823582a52b4af65906610a53691a929924950a17ae942c8315ac934cc2dd)
(b 105
(b 146
(k 0x957fcf51f0e94ac343252b250b23fa147496e3f91a22872a673d4b54d4a90b9292411f275c5473f8c623e7729467648e28591a37cff42cbe6d)
(k 0x62a69b42de1a9283897c133f52536cb47fa1a4d53d4b50d2f606928851b52d43438c95828f87ea4f3d40d1f4cd0b6584acf5252dc40d0b3fa3f7d07f9ccb61e61))
(k 0x57a94bd27ca90da3f972359266b8e624813d339fd670f2bd4714b033dcc213ebd2e5bac9)))
(b 110
(b 186
(k 0x21c7177ad48d1b4ad27c552dca10da083529b4c1435428116a50a3a11d77942b52050e5289ea3aef105654348193814538914415abbca154a2a324712b46d2841426d2e98450a067285)
(k 0x42cf545235152dc6d0c121d425286ba850224ab5205455196e8a8872948127264aba6aa2aa3182ae94640a2a2be8aa169aa1672a12defa6104d4f5425191b2d))
(b 118
(b 84
(k 0x535255693e71284954e5691395c89fa969398d151655a1dc291654261204155254f88f21c8d4555a518af454952043f2a542dd)
(k 0x549b48d1842c8e2a3154308e24f90e548fa1fc591c41c64a869252ab5038c964e059869851a8a9523eab4294aa43a329389227296984da51a4a24e31cb519234592052aa1))
(b 99
(k 0x12d9ca541626137c854aa264690edd06d436b69290613d6fa6a551246d4b47308e588ff25325bab7)
(k 0x1ba5f5893e0c27f5192646b24b705ba0e616e86ea548d528e6030cddba968928ccf5255193ebf))))))))
(b 165
(b 96
(b 94
(k 0x3f5254b46b204971fcff0591bda2af27c23a417f9ca1fe8199c4b4b240a4a91535a2b9)
(b 82
(k 0x9f06f575277b93e3952787ac4c30c6af32c68a1eb9)
(b 90
(b 103
(k 0x53729b2bf32ce1294d11be8786b1f50b1bda28894d3bd117fae41f47e358e23fa322b4871fda2c3)
(k 0xa50c6939fe5fab46f2843e94a6593e1f4771be4e4a86f9dc9543ad47f8a2879a2468df2d51943d0eb9))
(k 0x17e4fa4a4aaa4a504281a3a4f9454752d2c996b112a2ca0ea2a3a37a4ab5))))
(b 86
(b 111
(b 112
(k 0x2173d2546132c9729491)
(k 0x14d3dc7745ca5344e132d1d042d3e54b5d2d3452251846dae68a467b110489f5ee114df9787ba163a09f708c44585997251c22c8939ac9f97a2e49ca96582450eaea2a5f0d67f05f42a3235a7e1695))
(k 0xc9065aa5420d6a909bb65279ea44550728da9154a5e9f5fbfcb11528e92ed113e5494a6492e4c92a51a163651d1649f5899625c4ba448b40ccb3fc7f4956ed7))
(b 186
(b 90
(b 111
(k 0x9545d4d3852f4551d04fcacf770c94552dc24ab9548d643a2a61d2aae96f0b)
(k 0x11d2a4a11b24d8d68e952b328c42d6635adc2a5660db1d25d0f0c385c955ad10631f5ee708d6659273dd2b494a18ea36a5))
(k 0x344d710b4956a528da3091a29502c12dc09b3d19c855091a519524f95a0ef519425295e855a96eb3))
(b 196
(b 111
(k 0x591c47d234b312a1f53d096226fa9a088aa4fa391c4fd92a44b7)
(k 0x992050f030a5d6e2c825542a5608e264827d02a11c48d0f56610b59a5e6d36d112ca888dab748b5c2b5ee87a06619464a8e25992525d821e8598de8eab4a5284c148962d1))
(b 66
(b 141
(k 0x3198291234a5204b110e5290251acc3dd425291a4aadc5b87730ca32952224a212dca54c8ad25ca12d4a360842a84a50da4c96e912056769)
(k 0x4f5eea6bfc43d226091a4a96eb5043a05824892e244b32556a58a1e0b3032cc8192e7ea1e912355ad1))
(k 0x304da81b450f2d485))))))
(b 167
(b 141
(b 105
(b 186
(k 0x4b952c1234871f4a32dc95077ad5b6196a942c953893625e6f44ca925ccb1ac95318358fa632356e91)
(k 0x2448d304710dd319524a84d4c9a2db184b302fd2c514e44dadc87345220c291598ad9853716cd140cdb44c974cc2cb1))
(b 97
(k 0x2d4732cc2253a5092e649226088942cc95a89159ce4324bf4894a59a1c0fa38ad455235225993664aa499)
(b 177
(k 0x135284b32d42b2c15297e38936142d959844a6cb35bc649d2ba4aa325b831a755d2dd1238966b1)
(b 185
(b 109
(k 0x2729d284972546f20cb72a421d3a4296a399425482fa552e89)
(k 0xb7048b0d525b8b750c64b30975bc2c0deb75094a54b249d36c5192a28487235192a4c94cd22255194e48d2a4c9449665b84b97c831bcb32de16b5))
(k 0x87529665b8e64c9864292e0c9438c6a32dd6a2543652a892cd6212e5bc64c909b6caccdb4ccc32fc1b6c32dc63489325997e64aa49d42c275b633a6664a16b52165b92a308e259ac4df37)))))
(b 131
k0
(b 149
(b 111
(k 0x1b6a312d8589697ca593a44b120e5191a5496e1bb3d36d1d5951912d2fa5e256332593a24b308ca46724388d1c47d25e8ca464e549669f)
(k 0x2a52244afd0f11248a3a87b24850b16a9529d04badcbd295924e8b12a4b715252c9c22562489364e94b375fa26dd))
(k 0x2053ad52326e897b760e6c9fe102a52d4872a4932dce5374c10e55aa4a529b24b9525ba261ebf1fe83858a74892dc4652742d225bad5aacb))))
(b 170
k0
(b 162
(b 90
(k 0xad6bc2cdb344e50e15a9fe3fdae6884fb84bf30cb93fcd185a7424e59a1e83c75ae8b80fb1d45e1e95a4683a26b52fcb37096f19)
(k 0x35c2c49f2f61e5295e5ca74d106bb84c2529a27f835e16df216e141e32b3))
(k 0xbf87b94cb34cb3264f9274d90a6c9cb765a1615b0716a85a5e8f93abf030982ad9796e44966d3729b27cbfcd7))))))⟩,
⟨(b 178
(b 92
(b 82
(k 0x19e4f9fe529b6bd344c335c859065e986196f54dae42270f6793643d9a6b8928fe4916da261ac44347f679d243d7e3a5357f9b6af)
(b 90
(k 0x2a4df3445c847bd49f42c7b5a952f1152679a22626dcd4f94952d26d6b0f06f569b66190e3d8c636c6321d6acd)
(b 114
(k 0x1eed10b57a9d26daa286bc44ada20accb35ce14456a4595eb1252ce9f2bea722d53996a92aea222d5713dc7aca4e54464b0f)
(k 0x5faac18cb242ce230ad46f30c184412ac6b0a9962c859214153b4cb28ac4db))))
(b 50
(b 82
(b 107
(k 0x85a26b9354b13d4db1fe76a167a9d287b9441db6cd0ed589d24ace97f9eafb)
(b 113
(k 0x11a6b414919be7faf48f8679ac5ba19fed11066f996cd1aec3)
(k 0x3fc83354ab0cf3f9064f9fe65af49730cd1314899da0fef13d4ed669f66187dbdced42ce56b98a23f4341ccd1ccf51b492b549716da2b1)))
(b 86
(k 0x6b9dccd3ec12d7a1524b884671aa9f2ad626d17a5f87742c87334e136d6a03372a7ca904a4294487077358fe66a356259)
(b 109
k0
(b 94
(k 0x9f314bd2bc629a26b98659494315ca1be8327d72f117257a226bc3c24572578b92bc8d8881fdbe7f9eab919ca930cb2cd)
(k 0x314b9234b536c3957e1b769545395ac3c0eed75a839a7c831fc775cbc435cc3548831fc7321d723d83dbd4771642c8ee8d1c56acd)))))
(b 246
(b 82
(b 141
(k 0xd527cbf30c395ea6888eb449b85986b933427cda619a23462276a163dd9ab1)
(k 0xb16893685a266f97e872bc354f742cdf76becc30a9b552d5895e17f0b2c5da2c58a61b9441e1e57b341ad9e6293e9c9565f9066595142d1f2c4e97685ea1a3692241b3cd116cbf26ce53361eb9))
(b 90
(b 192
(k 0x344e547d4721ccd0cd96a528f9be6198aa8bd46890e6f97e729da898df2fd9a61c2cfb)
(k 0x8e83d5af1d3dd23434ed42cb27ed841c5874a46d0e9125183951b3542cb27e885bb4b53f59b39085e765a87ad294a7212f789bef53ed13a292b4dcdf3ed0b44e6b11))
(b 114
(k 0x59444e93d44dc9b36a166d9ea3d50b88c749ca167a9b61aedb88cb4f921e43d432fe164b4d77a91103cd71b56325)
(k 0x23a1310f6da17113a4cb096d9d395c9865195e35c7f3164a6d99a590af468da6d9d2610ab729866b99a125789a25943c879b4c333572710b1558db2fc3ecd75490b5a8bf4e562669b659288c289))))
(k 0x4e5724199a61944ab16a88a92a2a24be8da44856c3c899c887af4d7334c3224b1929c45a8da8e912be8165632726cdb42d45226721798ee7622bb12796a8a9a9395153542d312c8b0a8a9adf64a91))))
(b 170
(b 141
(b 179
(k 0xb578d45392c4cd16928d867899a082813dc9b9c96a5dc95310d1b49625d94e789166797e568f730cb14ad9a139989bcbb254e329d6b2d)
(b 214
(k 0x9cc6d313c51710298d1468a0a8ba3647d0f5396a48cf14151b63cb4a1a56a4902c69f298a3e1e32b6343460a78c7d4f1d05ab56568d9862d5a22c36d254b533de30d)
(b 208
(k 0x1390ff48a4e7dc447b9f65909ba3b1cb12525f9565ca045a9762a8b20399db54f14ac61a8eff3d6ea4083ee46bf38c7ba52a3b54ff3d482a7)
(b 196
(k 0x11b2ec814ac29daa66d7c833fcd13c51f0814ecf14d8412ecd15887bced1b3fcd13c54e5ad0c29cad6698654a1e8d9625a93b7897547da3270f7a39a2f5)
(b 202
(k 0x2054ec31625a936f74ac4d94e398c61374b2951f58b5414f3ba1a4e58a56cd24ab69c6939f248a5649cf94963e86ab6d1)
(k 0x21b47939ea53aeb2952471a567aa3e78a4f2507bbece349ccd344f147e4a2bf29244c76348121e93c7e3aa0a635d))))))
(b 127
(b 102
(b 188
(k 0x1a2413fcbf30c2bd0345264879a275a3f391d67aa3e95d445d51f3884195f473d5333ad5147c832d)
(k 0x14793a829cc353b5d55d2ba9ca52f9058d2d9614ab520d0f939ee17e7fc3d439da3f2d107769fe20e95a8775879ee8690216aed0af9cc3cd13fc8345))
(b 109
k0
(b 111
(k 0x4e44b6ea75a34f118d25444951fe949d6789a2a8bd407198ae4839692a47c2c7fa86ad9d647837cb616c7)
(k 0x172c6aea4d98f4325c568ff2057e619a23992e63c9c4897f0b051e5aff489025295e639f268bd525))))
(b 169
(k 0x12d67a1af712d53a4e8fb550b3acc3)
(b 113
(k 0x3fd0b0ff378ff10b3792a78ad5225e93240b2d1f042ce32d3c56a5e9dacf25a10fba9651d445392c5769281ad3e3bad4cf4446d10f36a8af54887ac752524b2d51502d1)
(k 0x87b54eb42c6307ba05624897a879c6082a72456a4fb44c317a919da7f87fb54b50ff5d96240b2e5a12d789dacb3fc6f2f48143c16b5186acaa4a5298aba928a71bc812c65ad5a5a54c5)))))
(b 182
(b 122
(b 141
(k 0xb993b7c4f8fb3fd5a78902d53d50b10b8e87d42dee3bb34072918e9725294ec308346db6829ea4d4f5788f543d314e616b5)
(b 181
(k 0x5ea5f692053921c35ae52d2bc3fb1aae8a2a48db42c3abd4f9b48f79c902cd)
(k 0x78c9d693d50b0b978828bc4d64b97b2d0fe7a96a4d9b6c50915ca66899b60735c8e4f71d4b5669f6102b929c5c902cd3ee8a1b6952f4af2d4c542cb93d44896a5cb36d2ff)))
(b 114
(b 141
(k 0x47562d126cfb1693ebdd2f23cff040a94b56ab6c26347489fe6d9ee8ebd41eeb16884c5eb695aa730b)
(b 113
(k 0x52cf10917acb42d5eaff265392043d5e27f96b0f2c442d225a82aa44814752d7a962d1)
(k 0x5abd50542c9b37ccb27d1321e968f13d6d23e67204fabdf292aba969447c9b7390b1165aa7aa16659b681a5a2695122fb)))
(b 90
(b 226
(b 165
(k 0x7db14cd25a7889b6fa5e12d65bfd9a759860ab4723d2f68ae43fece78a1e669b63c56743c9523e8e08b378eeb921c79758d71559abc4cd53e16b5)
(k 0x6fafccd2a5270955a9721aec3254b51bc8133435de27fae66a9b1721aef9404f73ad6a7d99edb086bc5725f99a262b93c478b34d75a9f70b))
(b 202
(k 0x93b5cc536c6b9a2b906da16cd44dee42e02839f2b5)
(k 0x1a2f516a5cbfd2f35c789fe21e7d4bccb30cff07d5ca5e669860fab940d55eb452267d8ad2d4b94bd0b7fa0a44d4d5c465a1e85902979e289db45a99a172996f887a5eb92d5e268a1755585eb2d)))
(b 82
(b 202
(k 0x6ac04cd15e439728299ad142cf73146fbed130fb5388db54fb3dd0b58972d7)
(b 194
(b 196
(k 0x7fcbcd73ed0742c1eacd4beaaa7a6e83c3d130579e4b97fa0e62962cb)
(k 0xa6bfcf53e4fb1f65ca6e68a1f354bc2e5fe669a20c33cd4dae978ff7dd5421ef1aaa027d9960b97f9eb4b3ed139ad7419af5878ab6b9f61729f35cab0af3c972cb7fa2745))
(k 0x789ea5cc3cc54954d35ca395ef9087cbe8e92a16658f547d0b2c5133acbf216ff8ed743d57266a266b8af43ccb2e5ff45)))
(k 0x43c979729f514555fe57b2c30d3e07f66abe1e2eeaf35c6baab0b169aaae2b6a72aecbd6a1eb0f0c37d87ada59a4abfd96a7)))))
(b 180
(b 202
(b 161
(k 0x53cd45eb6c355f66f54436e2672a5f0f49d0b1725e95e7b8a52ec7da26af6aa042256a2257a254d72d5a2578af40ac411b357d94ead96229d4349cb1a3aa21031d44e16cd)
(b 181
(k 0xb93ac3ad2a355ca5ca26a8a870150507334d745c979ae9aa964aa266695e12b2f20cd125ee525ed7336e2f7)
(k 0x112b14147d9625cb150b4042ed621eeb1105273e65e1bd720cf7b9765aac49149dca3dd9ad111f3796297a266fad22c5f66685936c811ac2c4db546968fc745896a66c2deed7)))
(b 226
(b 122
(k 0xcd919735b0b578ae280b94d73ed0b3dc3c4ff43d2772a2e809ee5f0510e4f22c9f620d14859725e95e7db8c2164b1fc9b18c817f9ef2f)
(b 82
(k 0x72ca4c53e4fb1d218aaf1f49b294cb1ac32e8e950f2b933652ff3dc395e27fa167d9eed7)
(b 90
(k 0x1e27d99a9b1043c652a084a448826d0cda88d72d4ff496165901adb6b52e525184a2136b530c63348db2a49b1bc7295)
(k 0x25e5783956af14052f0af1ecf2ff309f6a705c964a72084143d257286d6b9f60af2593e5e9965a88327cb51cc7f2c8e45eae6a89713a4f1534595068e929418d9452abb))))
(b 194
(b 214
(k 0x14b44cf935c2e61e629af0542ccd0df62a1e688639030f668b543c951e4e38984da16b92ecc52c5aef1)
(k 0x4cd844bdd28999a43de2a73ec9115528a8e48ae2979c6859f6c71555b4e987853c3ce332d617fa1681))
(b 122
(b 214
(k 0x3dcb5038d1a37ad5e2b9076c74f738de280a0a99a5a23af13de1f13091a94e123d6a45c6f7ba1682851d6af176b342d6564da16768d52e411aeda2a464da1682ad5e2d7)
(k 0x1b6f138d0b205355b41ff1d45ced44db6759f640d1531))
(k 0xa081e4ae558735c412046896abc9960deb51e285962d148c815c85aa550f89868a8e85936a0a46f10b56da164dbddaf51)))))
(b 168
(b 202
(b 181
(k 0x2d5a297a365f99695113132bcdf2e4cd0f73463a97972d7)
(b 141
(k 0x46cdf1726193723135379626da3ee506193729a1aa22e3234a51d6d972081a5c751b47d2f58c14fb16a40962d186196281559f713)
(k 0x36d3317289874a04c72453572b14b13349190e8090572ad2939726694b23a58a3ee5252cd83b4455dca99a5e5c9627d99a2b73350ca322444ac626ed)))
(b 194
(k 0x808a5ae4a78ba3666b451318740a2648847ccccd2c62ed71ae0f2d7504c7204629a2af8b92265a0369)
(b 226
(k 0x9145ce546c6db1ccd10fc3a9222f4146d8e7dcd424541879f725)
(k 0x3694f952053521e63cc5255857921e31c709ae529728999a8152e3a99a634923a899ae1c28eae30f45d133a50217331504ed44c4c65e8e9e289c3d7751))))
k0))))),
(b 170
(b 141
(b 102
(b 153
(k 0x1b38581ce41631f42c9af70c357e52588da4ea3ea1c1c5f6728aa3e40a1725)
(k 0x41d0350d5120539049ecb679c8655a93e40a8b2503db64d5334a95f96a6396d839fe97a8629f2f0659c8da40c950750a36ed0ed9293ea8a16a1a3e47d9e8b8ed3054533d4250e0ef7))
(b 167
(k 0x18b3b50c8d030d0254942bf9e9320954990250cf5768fb24c10e35aa2e4a9864d99f0b08d5093a176391a46119c7141cc14a9466293713b9ba2e8fc94254c22698a468db3d41d02b1)
(k 0x10364ce52750c204c91c57e60c951b41c48849d8eb5445452c4cd4e946c293240831c729d2664af30a142d226093a235432c4c36381466127502bf9285aca60ee3)))
(b 161
(b 127
(b 102
(k 0x50ad49f50cff2ce5a92233832a0d427f850cf5255b4c140a942851a3699240a6eb10a124d2a139758ce6128471419024e84798491093de4dab68a19ea054abf)
(k 0x74a96064ea4aa11223093a38a4a74962bf13d1c52292962b51724dd03529625a96ec9))
(b 99
(k 0x32a9c9512f81a56839b458a74255761946119c4d5393a40db429e4e64a1274962ba96d325592c50949e72a1cf4245265184f6569ca04c75898299a861844e52660d9c5c4da814cd4f25)
(k 0x14ed518e5b859d4ad52fd4f3d46d0724a5fa36a1a0e648d524cb5494ff2f4c997840b24a72c45f99e53a4c43dee9296eb59ea543257e4e98a63a0eb9)))
(b 153
(k 0x48bdc63ad44e5253dd33305075aa5485ab29e98e83840cf52527491629fea118a63a0eb9)
(k 0x4ab249d21e83ad493344a114a68a0ed93fcb934c24a9141cff5f86d2e5a2649aa0a566a9c42d2224e9153976b52dcff6985ca44d167bacc5))))
(b 178
(b 161
(b 192
(k 0x59244c12cd59142909ae81840d9b8116a5f99e64d959144982598709eaf7ac8a9e352750d59b88e5390c1a196a9c89caec915c4b53057e71)
(b 202
(k 0xbf85cdd1359c5face48acaaccf5071928a8e270a4e15b58d7eb30d)
(k 0x1433a57d564b88e910d81923714f55997858c360e217373a54f50d0341cf57badc089819b4913fd1350cb741f0a217853a53b4d)))
(b 165
(b 192
(k 0x27a97a16b5334c140c255a29ba0e4f8a1cdccf6b98af7)
(k 0xb53dc7b96ab741c2ec813696a6696e519321ee20e153a48d34db0d1409324498a4896a06da05637116aa3d155d4c53a1aef72d54559e7b11))
(b 167
(k 0x53d0749dc28bad427e5e5297a204a12cd625d892cbce149d6acf04f5d32f679b270b1425ec524a62a6e9ea2eb1af9774f686162afa23375952f33d178592522285cdca14ec2ee4a8ec1d1733db6d7)
(k 0xa6c1cc925e6fa3e8b99a6a9a67fba4db44525))))
(b 202
(b 158
(b 161
(k 0xbf064512615fcf52b44c49912519827b96d5545b512baaaabf66c0c9d)
(k 0x2fdd68b9847137cc13448147c184a5274815f9b6689ef0f19e5f864abcbf274b92d4a16f9a269b140bf58a7a618198a3898287902e3))
(b 164
(b 192
(b 102
(k 0x72c3cb133c64a9e938711848149d5566bb40e327b2ae2c68ca896ea40b0229e8fd7d0b50efad7)
(k 0xd730a16108b220862b35649128c43d2240d457d1075a9da64a1e709b22fcc92c4e147d9a146c72cc6d4c4d9205ae71))
(b 216
(b 102
(k 0x33cd5364d137ca515381a6eed11154d1eb2a5e7684fca4b1545b2859895e5a354c2766ea9e2d8117e83e564ed7)
(b 88
(k 0x1427299ac72245c9265899a6b9be6d20431dae728595192e25ab297893cbe1e1dac7669621beb93952f335029d)
(k 0x85a4493a04cd30463902b110248a4e6496294d445a881244bf304a372848b7cbf3b4c95c8599d481049ae64e9d264a9166b128dae16a9d3b51f3259a71)))
(k 0x5fa9c1cb7993a1653898c2d0729dae931434c41eaca8ca1a070f10746a06c693685a3e98b341129f2096a2ee0629f1aaca62b1)))
(b 161
(b 188
k0
(b 180
(b 218
(k 0x15b324710bb759666393a9eac4ada9d5106124d4e599326098e38922db)
(b 230
(k 0x2fdca60a7b4743ccd4bca9c4c17f5b9ec9ca3992a88e216e5d58a2a17e63e35b63ad474554f3b)
(k 0xcdafa44892349d184c73050b0bb4a912308ade056758d13408bf33507386dab133abcb0240ada185b3ada8995d9aa7)))
(b 218
k0
(b 174
(k 0x9bc2cc954429d468796266853c1ccd2448d1b56627aa72c5250b3c8cdadb3358e85df413a8d324c2163535d8b6b25222cf855d57738d6344d6d0b699cc2cd49d4f41)
(k 0x165afcdc17ec938ce289a9e53cc0d7d0b5455544d4f25048d3efa58a2685cf44955e488e25f89144d8ea68a9c953db8aaadb)))))
(b 167
(k 0x26ed75350747c6298e9e9aee309eb15c6879ae4ee5e27b5f51ca75b5511aeb6b6eb285c35270b167a1e669c216d85cdd53314cf45d076bc451d)
(k 0x2e6a711474af3950b19a0a758c460e6f95e9b887abd728b82e592df2c4af67b44e32bea0a5e6d9314f61617ee341d2781838e8297b950786a3a142d305fa764e6494e6da4622b5)))))
(b 194
(b 158
(k 0x2053b112068d99ad10cf3165e8db94d504ea5f0f0a2b55f8ff5c9a225f0f6785bc3cb30da4ea04b562b7c2556ae3)
(b 165
(b 182
(k 0x24e7f98aaca8e9f1b693adb0305d28d22639625d99ab517268a166c9b61b2ff3450b2beab0f)
(k 0xcd12f6fa0e53a8e8dd5513066d4eaa97982899b287bcce30cd8e9aea69326c98287a7a1776ba8697d567671adb03))
(b 153
k0
(b 188
k0
(b 164
(k 0x43c0d748b256e369624085dcbcdf3354d304c79385ab9441d6a819bea1b5d4f8524ea197181a1ea8a74878c7324df09bb65aea7af8e135e86182df334e13940a74fc1dae8da22d920f2f93aa355)
(k 0x49e5f0d13b86d0d4d))))))
(b 122
(b 164
(b 96
(k 0x1456be05951037924ea699aaaaf3031ae10f92e564e12c3928d0f7ad6429ef3214c41eab57088744cb9284d30a55ab35da7b8f56f849dbe53afc4d91a93a164964622e8d49dbeb5205af51)
(b 192
(k 0x6542472b111c43c922a2867ad54e93d44a34c5210d797912488ea4d8da5b95e5894613ea73d4917698b59)
(k 0x2d54e2e96e3ad4416331a8ab29094a7f965879da14e932c6066d053c8ef20d75391b815148149e2285a621af435ac53f2aa2cbd1ba88d712f5a9af272bced1ae5a98287bd6b355)))
(b 161
(b 174
(b 250
(k 0x25f5559d074852553c4ee4aaa9b297a9e89d4c7abfc3565f27141928a744cf549e5e126d5a1a433d079469ae23af5509aa1aca523cb153a16cd)
(k 0x1b54eb150ccd36cc15054f434b8b22bf9ee928b1a6d442d58258891cbd072754349d4e90893304a92c5216da1b79))
(k 0xb59e8bfa9fa192a3751216bc89ddfd650b5594c528676a3d0ca746d25a8b220e1b8d0da15e50ba0892d7d2f3dc913045149a9098a2c5215a8d760922dbacc351d))
(b 165
(k 0x12f4950b2ea85cc53d066dc5ee6ca9a858b50bb58982d71076bb363b035643353e629ee3aa1e679625288b2850f0758393ecd275ae12a3ea1e85b5c6f9c285b356b11)
(b 184
k0
(b 167
(b 182
(k 0x70a1693ad4d9177a1a3a6c94e2c55315983c75171174dd62d96da16d7)
(k 0x4ed31046b5d9e7198aa399b5113b6b9c6a5a7a98dc591035b3cc5a894e839c6708a8935b75916262a5e058b8ebf714753f53dae85a3e83a4f03))
(k 0x50503))))))
(b 114
(b 218
(b 158
(k 0x21f2f5d4b71a226f217697e7a96e87bdd4d21edf0a2759bf11)
(b 164
(k 0xd736a226fd54b709d7a9926b96e5886bafcb5324e3250a1769ea24b2b43d2f2d5073dcf56b982a7)
(k 0x1075b887cbc4d46d4e2c4db29e4aed1b66b9515b89b5452a71813542ed41d0f38d4ef713727d1d41dae67a4e21f6d36dd60dbc0ac54528499245eb11)))
(b 234
(k 0xd7a894ef7454eb282f33d51d5341b54e041eded96db5d3d485ee699c24bcd1759fe0d77bb6d473fcb54f5eb11)
(b 158
(k 0x71ad54b28434e06759fe7acbd132e440da25c96adf)
(b 167
(k 0x3b53d4dd074bccf4c4f35351d0b13d4cfb8a0e7184ee4a8edc5af03)
(k 0x474f549541434e33fc58899963035b9828795e4092a90a3a1b7218389da8303545654864aed53406da0dd46ba43251c81b6eb4141d4e7a8e2f3)))))
(b 164
(k 0xf737d75534a712f53a225ca9a76d54c10c538aa28796e7685fb94df648c9538c537ced3450f305eb25)
(k 0x2ddaec929ceb38ce149c2dd1b494f76485f9b54e60a0eed36c2ee7d6b9c21534bd6b27325d6172d335ca3314d143c5aaa63ea5e0d2b55cb35eb11))))))))⟩⟩,
⟨⟨(b 226
(b 141
(b 170
(k 0x245870b334a52d41ecb52b5224cbd45504ed7e814a9a26a96a55ac42057e7b90b23cb12546725cf72b4a5669165589dc553946cab3dc71a7255c2d860619bd223328c9519d6aa7)
(b 178
(k 0x6abb4df394d10b52cdca5299a15b2f51deef512f52b6c12ad15d96651ac43055a6898630d6249566166a32556b0b)
(b 180
(k 0xa5344395f2769e268cd424ae325d5a3f8aa1beb92d5570b09526491204ff52b6c3dd825291e55916599ca0b585b1cd53c4e53452ab1)
(b 184
(b 179
(k 0x8f1ec832ac8b3c4e30a4a9dfe7ab0c28c95989e2719dab5)
(k 0x9148c4ecdf669aa95becdb3c4395722456a768955895623cc30ab6196ae53c4ed37d4ef90a7619229595629cad2adca3355f4d4db769c6ff))
(k 0x10f0e34581cdc6c32c48b34471ad54f0b1397b846e529a9be8f14e7296a6fd062e7f9daf9)))))
(b 131
(b 102
(b 180
(k 0x1578708710ac4c12d43dd0e4b922558f22d4bb30c9ca027bac52a4050b3a5df5508f7792e60962244fd3bd0e55)
(k 0x71c2cc32d48f4a4294872c4cd92887ac4ab30cb59ebf53504babc8f2d42c4b5aca86878785aa44973f51f38cef8bbe4a192a7a9feaa9e2618ff2c5ca08f48a3ef911efd3b423d825abfd9b15))
(b 111
(k 0xa5087748fea323c7d1e4ef2ac849ea2c9fa859de912ecb110d0ed6248872348f295)
(k 0x15e52cbcb13bc4250b5587f435093e4955c9de7492e62886a648128cef5987aa64a342cab2cc793bd5e0f74ba0562cf2123d54a7c884a04435d23fa64f92c5720e4a521a2dac48b3547f4a9cabb)))
(b 111
(b 102
(b 180
(k 0x1a43361e778f28f0d237866618c6979fe72a443ddfa579daa190f729be858e6870cd439da7f872319e295)
(k 0x10b46ce580c3d235654109cc3d9a8d9be719ca80be5293fca3a169492a7c8ef21ced078a55966790f0f3fe7afd047bfcf17290e7c9fa1f3433b4f142c1be46fd11647bfd9b15))
(b 92
(k 0x1fa2b90e6397a519fc31d6ef51a443946db3a43c5da6a9ca85872b34f746d0b63ac479)
(b 90
(k 0xc7454fd164b71ca769fe5b876c96122e82ca2df3351fa638b27fa125bbd41e2cd52b6c18d5a459466396e7e9c70b09ebf4eb3d4fe92a1222c434ba6361c4728c3985845a8db6ef)
(k 0x85a5c0fec136c5d42c792c52e5d874b354a8510e609c6588f2a32dcab))))
(b 121
(k 0x6faac972b48b1d23f9f63c9c6419726192e459b6991be91)
(b 101
(b 171
(k 0x36d2a5eb2c38d2a569de749b6c322c749b653b54252e987860ab495216128a91626aad1546336d223c5453e424e5f515fa979827bc34ef1831547d4ecd)
(k 0x633c59aad12b4be8e8fa2e84a2ad52c4758495d66dbbc954d5153e5aa5c8bf0b1579b6d50a77ea2f2b3acf507f5692a40922459d6f166c3cc3))
(k 0x4c8f657a5edf074aae46bd2c42165f5f84350960bed0f3c4fd42d5a58b3426b45496126d9fa28e7d97c992b42ad1e4bd1456a8f2f8683961b453c456a6e78cbcff4ae2ad5))))))
(b 206
(b 202
(b 168
(b 102
(k 0xb12d5da52b34c31ca6f907414cd20d868794ad7072a3c873692a41cef2550fa982c566ef35d069390f4ad1f048a3d464ac1d9ad1)
(k 0x2d4bd354a5254af246cd28cd7344e514640ba421ea56a9ae619ca5798adb1866a95e102976899a728d73452ab1))
(b 170
(k 0x11b074ac6bc951543428cd56b9767698a68ac4e91075aa4a8ba568d9d6859868a882db54347d272d52b48d0b6ba1a0ef83d1515435a2a7)
(b 162
(k 0x10d67916ab294971165898a6894a5a8a56dacc5ca1608b8ea4b0b5a9866898a91123838c2b5cd10e5354b56ba1e759a3078eaaa13b6bc143470a5a9db0b9286896a66bb4a543e1aa7)
(k 0x2166a9ca3a5974960a6da26041afd9a61962d7294c57dc5442d5a828cd5394a4b9b658a2622662bb4a522e58b5ce57d9d70d))))
(b 184
(b 118
(k 0x5254e811624085292225494f95850d1e46553ca4ed1642e5fe769ca7d9e26188528c8d2c41ad46329aa5aa9daec7)
(b 82
(k 0xcd5295e7fc3cc5474c338cab0a55d9464895653b445994a55838e52c3294cd5387ecf4d533562d7)
(b 70
(k 0x3fca5554d10c36bbf51d0956196e7e85b92af13f50b5a98a9106b9354ebb0a7619065796229c952450542cff3f4972bd6ac7)
(b 238
(k 0x395aa547d4749124a5dbf414ec320cb16b8fe6281cbe40e4d6ff3ac973f56ac7)
(k 0x49d8ea52dc9128c3c50f52879194a5254875a87cb5cff43d228ea9c3fd1a4a9866896e51852a34ad2dca36390a5985aa547b5d828d4e5b98af13ecff10f6b8a75a98a6db1d2239)))))
(b 208
(k 0x1da552ed4f590dbac92215966ad54ec72ac813a40db83a358e53a4a869d25bc29db651bfcb1434e948cfb415314970224755475250a574c3502ef05aa464e5b9467490255a4a086dc4aad1a054efd)
(k 0x5ac2d2736c57d02939b6102a736dfe898912b4a309129ca3c0ad6171d3a45666a17640c756216a9128c956d899b5d1347d3548d4e74be414e40c2c345624687fa954e5ac3e7afd))))
(b 216
(b 184
(b 194
(k 0x1e2cd3fc394d685872bd43059af12e61e116e52e49542dfe9cad4fb10297848b1c8172932c52027aaa626495245727f861a9c9572852b04912559ad1)
(k 0x95294bb34428d6a528a745d2342c992059a08d63ad4d1205cb49244c5584e910148cf95a82451ae562a162030b29d2f080cf54e4cba5176893b5bd0b45c37ede6a96a8bba5db39))
(b 202
(b 168
(k 0x53b3436d353a4f74061e83a5272a1a8dad4c31464c922c51353f9b674a3e8384aad562ed0ab25e4e26a972d562748b511e679c683a47331ca97c7c82a0e57ca54ed1)
(k 0xfb9da02166b585882acd011aa5a9228bc3cfb42c839d280a16d194bbc2032961d4345e1e07d5dac53516a559630b2029aab2a76892710ba7a4f870d1a7cd5171eea1a6a938b558d65db0d))
(b 208
(b 162
(b 188
(k 0x14f23051ad4ab294a7346e3013d43468e75a53071225190259956196f13b4d1294af53c3c5c5225190209b3d4a54e59956ff)
(b 194
(k 0x1055798a529a2659f7234040d6a75a95665922ff12e6f9aa1a2a75a86fcbcd11f4205d2af32ede0d17ab2aa7ac823da2a72b49132de30f)
(k 0x76c145be1ea4c04fb02d61e68c04b7a86ed1432951a4b92293c8ee227b233b547acc3531)))
(k 0x5a9a2f749c2d58e93bb4fb314e9))
(k 0xa7a3d24052b54d180dc61e3461634429d6a6895e52c3e527c831d4a8d01cad61e61861a05332c5a2a71fe529da6296285a8e3aef4d4e9))))
(b 178
(b 141
(k 0x2648d2dc951cab128cb50ff7b8f73f522244953bd6af50b5529724c9625db6c27a91519664c848b0c0c6c337ce246916c120cf12c50f56848ab4972556b0b)
(b 111
(k 0x25567354ff1f4929de74accb74d4db2349e90a568e24590e478fa5352536d46c10b77290e7792a6691a254a56d8ad28c953361691)
(k 0x26acd354749b66097e489eaff2ecb10a3b54fb3fce52553d3fabe0c12950b4544c66cf5d2ed0e54c97e488af7a9b658986c542c0b967c2ce92c67a7ca4a9a9aad1)))
(b 184
(b 202
(k 0x13d3f5055a9f7232c4cd1378099a92b44db32e8ba4a9e880cf4cd44cc5a19b70f1aa41d134066a9e8bf47cd5748489cd076da16ed0b536cfb76a1624b4542dfad7)
(b 194
(k 0x1f2b52ace330450e167e98a7d9a3230f12972e62a2e18af192a6268c3c5a9ca3050a4a88129c956d9f67cbfc29cc1b28ff3051e50c817ea5e4c8b530481264ab4ad0f4c616d7)
(k 0x294951173961e6b92ac7264e92165399aa2871a045a9ae6896216aa7205ea519d24cdc67afd)))
(b 200
k0
(b 168
(k 0xaca54f5244fd1a2229fa195aea71824a923312ace9)
(b 170
(b 208
(k 0x344b527a40a8c712dc43d8e8d3a41ab3974a643d54a61a4a5b95a91035e976da38135df6d1552f52c8ba0e8796ad7949395d4ef3b64a3b5232871732d013fc4ad9a579fe6b8ef68c3e7aa7)
(k 0x1c6539d31747c2ed6253c3c6794e6bc2c19b235a9ae408b135ca59da669a2a79c98b25))
(k 0x41442d4e74cf67221f3920265a4668956a735c32e46912068a2530b44d0106b9e3295254eac9670f1815654e949667d95640d142d4b15989dc5d013b54e29d291ae5aacc8185ce64aef))))))))),
(b 146
(b 167
(b 117
(k 0x8b4f4ab1c42ca7416292985375d96ab6a541c6db4a9364b94a2033741ce34ea04c50e57d9c676a0e5a8e3858952d67a89)
(k 0x12f64942e341cfb39cb508f986af7199a5a9da970b541d2a669da7dac4df04198556429164b96ac5))
(b 169
(k 0x9919a6f95e9d304c30cd979bea1314bb0ab729c628421c736da54449029d26ca91c4ab306b61534b3166e0616da549d1c4894b9bebf)
(k 0x3954b44cdf4a44bd72589c6254a112f98a3a5cafcc980a2e89baccd0286b70739db66f996629928f8a166a7a205011f50b1c4c12ac5c53d3160266a257eed)))
(b 86
(b 169
(b 102
(k 0x1da619b266a5c8723cd50976197649b2c1ee9332cc2769220d74f3b542bf047b251a5d9b2324d932c83389421cc6b32ccd144d903fadd9a83284c2b1)
(b 117
(k 0x2020e66f9de5e9d8b185a824dccc5296255a3c559222aca130b94cb)
(k 0xb3649766b93a61872ac4c34a9963bbdc20cd5589865eb9c4e96648b34314c355825d02c959b7c1b4614b99a6f8fe6a8c918576b7)))
(b 164
(b 127
(k 0x3b517324b3144a525c8f)
(k 0x16eb1394ed04197a4272a9c2ad8adf0c2674f75b9ca5aaa692a824791723d2f42dbed7097bb542999ee5aa02878c8da47190855ccce32445bad5ae23cc547c4e94e5a922ed4c5cabf))
(b 167
(b 204
(k 0x12ed72d45494e37956bf09718a3a539166496ab12645884ad656a5d992509bf17081649421c4b72052e5ab14286b2a6848afcc98e91753d6aed1425fa6e13758b5c4aa852e2556ae3)
(b 199
(k 0x5a51d4c46bad2b897c990b4d35ae659bf1714d58b0f071ae4a9325090e35ca121ccb59c2852ead96b2f486d2e3156589ca2c5429096ac5)
(k 0x19aa141c8339424b59af9ca8ec5c275025da642c5c68399617ea12d59a5a4e333438e968ba6eb16ba430b)))
(b 161
(b 204
(k 0x2dcdf204e52542c5925a996a7284b4ab6828b5a69f285ab22359d244ab8eafccd)
(k 0x17e8e96a6fa8441cbd56d7e649bf2f29ecd44c29d015fa3a668bf284cd2c49783c7c14255d2ce51c4915f9968999b0b))
(k 0x2fd0b52cd12f4df44c7185fa84950bf71a0eb4cbe0265a268bbaccd21e80ad283a821cae72fd015a63e4046f94e5fc75699e837d6ad729ca0ad293a7aabafe16f9)))))
(b 96
(b 82
(b 194
(k 0x6fc04e52bccd38d070bf669ce62a02719b21078ea16b92acd96b93737c4bedaaac1cc539d86f920e728d6244e385841a855e6c996fb)
(b 230
(k 0x202b9314fb0a17b9d65c9ca769e67d91c1beb9809ee7299a7db0c7bcb41a9721cab4c7d2f3accd0c557bdc521f6b947cb1334af0af5f9966bbdcb38d03d808b238c590f5ee95)
(b 242
(k 0x2fd210f4d73dc9517e579966692f588b138d863e4f76b875a44ed5c9643ddae5292e629421e6bf394e73dd621ef07314df1fc973ace357835df30b3b4f32957241)
(k 0x14ec325c9520cbb2f4c5216b90b18b9da759f68fa4e80a2621c632e66a30caf334bd2c63a59))))
(b 90
(b 127
(k 0x14a2c91eb512f7ca2eb9)
(k 0x4a9bc2e5766182c9bd6ae724c509564391e65926548564de1d12683a66209b43ad26379657287b7c1db5949a1e7d8289bd2a948934dc614ccdf0a50f36837ad4a12a4394b93ac1e7da4cb2bf))
(b 114
(k 0x162413ac29145291652b073cc1c6f36992e588ce5a972af35ccb3ec3b69a80a52e72b287a523886124c871c5964dca72cafc5892e4396a1f643b8cb5658368a4591057e06d58a55aef7)
(b 102
(k 0x1b2f93ec3ed5e61b0e19ac3256522c85897e6195ec2ca4399638720876c7ce3394b52fcc31daeb05121d96f34a45f95e61906fbac98424d7e5492e659f63788d9ee85a545596a7bb956271)
(k 0x2bc285be668fb24cf743ce31bc07542669f66592759579845c97a71)))))
(b 66
(b 206
(b 169
(b 102
(k 0xaf3948f32c912dca520d1737cd917e5896e45d4acd12a50a66839cac3)
(k 0x12e950b741a84e5294cd0ab5f90a6f99a52b04172df50acc5f95e15ecb20ca14aaec186ab6b8b937d5320c9541c5bb354291))
(b 164
(k 0x1ae912044bd1a728fa36afcbb091674bab7166cd11f66a5e87986a7)
(k 0x5fae50b17250aa62b906083a5c1d0f4ad1746d134bdd625e3e29f4b41616ed4cd2901aedf50b04a54284b9b5560a185b7ca54897608185a530739d2a4bd5921676b354ef9)))
(b 226
(b 167
(b 110
(k 0xbd294b116ad731436562579da6d96a7d98a97)
(b 218
(k 0x13d3e90652916bb0a12d40a7da3e6da4425576509ae990957191743cbf1ae7a196c49b672abce38f8cd364a130df6a7)
(k 0x40c5d6d2033504bdf6af5394215efb285325a9ca6b922628a7264cd394ab2d4d72ce1c4f65e6592a87a026b84f55f2f35c9971850aec8d0bf57a9c912c4997d98b71)))
(b 164
(k 0xb26faaca52bd1ac108240aecd7334b51422c9722b3455b90252a442852925d5e209be55a642dd424596a5799ab3)
(b 169
(k 0x11eb36a97648b9ca112e58966cd025d22b93154257b7c28576579ca39556528e548afc4b9ce659c66f8ed3957ea7)
(k 0x4bd7f3d05fcbd42142bf2d4b35ca2eeb38d29254264a7c3966e7053e1d7ee535c14ecd4d61680ae2ac850c2e52f9))))
(b 216
(b 218
(b 102
(k 0xa13e4e525e8b94272858ddd073963e71bdd290a176a1e71bcc7b996879aa769b211e972fce532d9a3124993483394a141d62fb)
(k 0x4992e7b9ca2c5420520e49a2e7ba1e5aa52950fb558fa50b04cd05bbb46d1bcc1335425292a91122b3087a55765099a99))
(b 194
(k 0x5fae495394cd45ce341c2d5ce668a7244b32049983be4133255796e669be12a815b4915f82bde6bf38ccb20cd93549daeea594a5bac54efb)
(b 242
(b 110
(k 0x9da9c992e4970fb539332f4f481)
(b 50
(k 0x405851cca530c9705cccccd50a64a98ed3ece332d3b334f3394e63dcf30e33793297a6658bed86a7)
(k 0xb11ca76a5e30df6799eea72e49905fa4df6669629e850c04cd4d53da1853afcab2e4872c4b52658659)))
(k 0x102bb2547ba9ce563438d425a9625dcd43954e469224aa6a710509b66a38a7a1e6b153902b3))))
(b 167
(k 0x5b457e7a12e53b8cbf285f698a3f712b60af83e463e7686b9b73745ce39e8a5284912fc619b265a9cb37d9be62d650b)
(k 0x4bcebaca0ab8bb42c56d9ab2ac6b46c5b02c8893a7653bb6e2106a12ecb12fcb31ca659b2a7ac9c6fb)))))
(b 56
(b 114
(k 0x39a6cb515e5ba5c2c56e5fa82a11ce852cc2154a5086b92ca12cd2e89a040c53757902429ce89a646c829592f72fdf68da2623cbf72893204bf2c542a7)
(b 82
(b 102
(k 0x14d4043ece671986f721680ca5170e73ecf7c3a2e798e738e5290d5461a434144c3dee32d)
(k 0x5982cd173d105564da5aa08f41bf29504b35594a5ba266d15438d66a0a26a116e07ab35c5ee79a3a6590694a5aa0a5c166a17b99694a8285))
(k 0x9736932969c43eed2162e539c9902c5b359b099668a1c7b9f6659865aa532d3894266a9cb721541)))
(b 196
(k 0x20542eba08e23168fc1d5bacae29ea16ed0e3409761b2ac9b471294b32dd4e1beb935ccb2fce3294c54891afb0914b829ce2599335fb89ca8396a0977da44bb087095f6a719cdf314b536eb2f7)
(b 90
(k 0xbf2d4b937ddaeb39c6ba0e157331b57e87be4b716a6f8551746d35d7e69bcc509be64966549b26b94a65bec295665a972294b97d96ecd)
(k 0x4ab0445c6d2154e0fb72a2e5920e7d9451b4a9662eaecab))))))))⟩,
⟨(b 178
(b 112
(b 192
(k 0x4a915ac3c1ca6d1d592ed03aaa49f26cda5ab5c6798a9b891122558ca228eabe892b58784899e7f0729b5565493ec9125da0d5978eabb434491164d84fd1cf7649b5af35)
(b 204
(b 200
(k 0x45b3c3dc6176a1e249aec916287aec97892288625580952aab294c2b509b3fced1926299eab12855b249b3685ab2cc912f4d8fed733cba91)
(k 0xc93fbb4d52448793e6589b48a06d716aa1824636d73fd2f7a9da5884db147f33c9f40c8f64e1c1b461648312ad6a8d))
(b 180
(k 0x236b12874d455211877bab2a6b243b59e5aba43ed8a5a9ca6684fb7cb52c51b41ce57685ab843596aed26c3fb2daf35)
(k 0x729da7fb24a534c3b4d6209cacbb3ccd0914789f51d0f979da31b2f81a16d7))))
(b 127
(b 111
(k 0x514a94750d13e4895251d34b10f5489c285c44db0e1489da5094a588db42c48bb4f551c941fdc2858512453e5494a6594d574a94142462a588c282cf41fd9258c95da95)
(k 0x2866a4a946ed0a15a5da7a9227087bb24a927c4f9028ea8454a45aeb3050a550a2aa26868da548e63b4c927ca96b9b66aa1eb1344c3))
(b 147
(b 141
(k 0x23ac926c25e8f3b5925098a4facca31224f9364a91a50827d4301475eab5)
(k 0x4f50750b2c67850ba49f5e922a19760eabd27d92ed13d76a5e7aa1e47ad40e154966979466b27d923f9162796a1d2ed509eac5))
(b 167
(b 141
(k 0x142c91264a8c94f99667aec8b314a32a44452227abb53442d23114353e13e9b2a4a14348d27a2f99edb4aad4284ea4593eb28956754d5f5658284aad455204611cc408c6a122e9662952b1)
(k 0x955aac48b890a4a9ea561e72a46cf3eca106d6497a6a996549221059eb3cb127d6a1d2cf27cc92d26cac542ed0ab27d924596ac5))
(b 97
(k 0x1d27fa84b5394d123a599627696ad7052e1e955a98a7d9423d4b5484853edfe05550922b32143650b2aa3a192853d66a92aec9288aa4a9eaecaa4d4f912f7aa165548ad5af11)
(k 0xcb52aecbd2acc31f286a4ab53fcdb))))))
(b 122
(b 190
(b 111
(k 0x286e135c9b38c435c267a4e9b9c67fa7c6d9ae71ac454b145b4e336ca7879fe8b1fe2ab0d3fdc2588a76b98a7119e509c670886c9c711b235896a742c9b4f876b854b23)
(k 0x45adc07b955ae71a4a4295d62a13fc2a5da5094a050c0caed71c4e343c8b58aec14315698a561a1e6699e54866a840e62d50946d730cd91c48b2a562a7))
(b 184
(b 141
(k 0x851e4b7334bb2944d9164294e66833c0c83508eab1282539b632a88d5465527aa9b686d0472a4911495675e481b6d0d5c4a2254d21557ac44f901fd55ea9112adb24685c36d2b5)
(k 0x27d86a7244bb1627f98a6794a4092aa11e470a4644d9e529fe62942769be18b4172870a9ca53d4b136d9ab5))
(b 174
k0
(b 182
(b 141
(k 0x1429b2eca70d292aaab51427c96a92aaab11275a90a5d91a50828e554e1eea1435634513e5099e5d94a6296e1eea129d6251d27385413d52f3cc4bc754f96293c2d6b69)
(k 0x3d5c29f1bd0f23ca514e699eaff2c42859ec5))
(b 180
(k 0x1251b276a3a19aed35eaaa0d64589527093e3c9c6628cf0b5549625296e5ebb41db275a8b749d62d70e12856a589f6c5acda481)
(k 0xb1524a129d6d42c24e62c5cd7b4887a17410b16ba17699abe4ff0a16b98a5aa5f1d))))))
(b 114
(b 190
(b 112
(b 204
(k 0x595150d75e4b27fa92aac44404f7634ed3ff0f03)
(k 0x1fd6a53c3ce9434b10b5589523686b53a6a74bb43254379885c56aa1eec942e1ad707f434e33fd6a52a2c1c6b51b5e61113bc56aa155a3d65655061b23))
(b 102
(b 103
(k 0xcf3b4f70da8d851e56633fe228a9bed7)
(k 0x88b5d233fcd11eea09b22d0a169996162d132e0e6fc546b99e2b902698aab5d3e58c142d49f384e37f883ac5a26790b3dd1d37cf34951b09fa39ee5a996b48ae91c45ae63))
(b 147
(k 0x6bbb48f38592a92849b077649fe4d9969f)
(b 167
(k 0x18d924aa944f52a3b942b122ca9103495da67a969ba461634b3249b2a5ae9f)
(k 0x17aed284b50d55e9ae4d9427f8955a99e458ff3552333c355559299e5aa4620b3d5b5355150d4949e89e9299f552ab5e229f)))))
(b 226
(b 182
(k 0x16a9f09f509ea4a9c264bfccf34423d927b823d92a909e47a6ccf5b92a5096218c6d12c2d2dc8115515538539ac9926cf5192aa93636c3c810823694e428ca4d92b251553ed7)
(b 192
(k 0x2c56ab73442c56e688ea7a9024ca54fb284df087bceb253a1607f5493e6f92ac942cf528418d5236a2a93a9e06d7)
(b 184
(k 0x6baaa699970304ad067a40ce533c9532cfb2054f1b064c0dae7f97a7d99edf)
(k 0xf716e7c84fc8c09b6bc3d2742e5e6fadca906bc9d4e4c82d65ea099671b5cff5bc6e7b035146496a7294e509527d932142ed3442c56e81b5def0d))))
(b 184
(b 182
(k 0x14eff2540694dd54df1dc9fc390a4a8aa538b727ca713e5540b5cd1)
(b 147
(k 0xa13b4b52f52f3248f3eccf14e8199e5aa820edaac0d2364a6ad7)
(k 0x154815242d4b2c08a1084d333cd15384fb5ca140882349324582949f2d4734140d492c4994ac1c4aa1e27b414bce941ddaa49fe0c942e7b873d4a74d50d50d075240733da0c95aeb7)))
(b 174
k0
(b 182
(b 208
(k 0x14eff44ca1092a6cb53d70e193876053e588aa5382a9ee4de1cb70ca2aa9d02d7)
(k 0x34d0f0954d9be53b2ca92f4c92c52333cb534453a829a8d287a4a24a9f37d7956532a4853a4a4ad54268622492a2ecf502d7))
(k 0x43c505af25585492931d1a4994f41ae1ca83595b90253c34e9))))))
(b 90
(b 226
(b 182
(b 141
(k 0x1526d23cc519421174752ac18e1a7c847a7d3613e55214654ad4e1bc8f28e47a0685a7cc57aad40daab23d9221b031746d4d843d3625535452a46d7a94eb7)
(k 0x699665299650a9cd5324cf2dc1429f9199e7f9a2216d33d4a532ca129e5e32cf542c8f49d9ab516a7d942c5))
(b 174
(b 112
(k 0xc3cbd41175595346bc34a71b4cd09f33cd3314cb29e367681fd6a393d46b98a9b29e5f3d076a553e62936699965399b25)
(k 0xa966964c32ac59d0f4f99e65986951b4b309f5989f334f52a4c55ac94144b54fa5e379860a2cd494c33e50d938cb35d255492f35ce519495494cd3b62aa7))
(k 0x5b9f69ad650b4f46689549d6a559863b4cb33cd75483162872b24c526ccd0df23cb5648c6938df4da16d729d6f0d0a966813ecd5999655164c32ac9537c611954e62825616b521ad7334ff29d6f15)))
(k 0x14ea0944f32dc16af741d251c99a188d30d13d656da1ea87ad4a0b144a8da5bb5cd11c89eb5d4e3d4b30e4c331435d9292a1eb70aa6b8caa7a2c4503))
(b 210
(b 174
k0
(b 82
(b 102
(k 0x556bc451d32cc309f2c52788a3a619441b5566b9c66598c6b9564684facccd30ccb2688f32d552a8cb150d7268dab7)
(k 0x4f91652b3cb13344456e5999a5892a529c64fb241d57a6b962528df768ab27d8aa1))
(k 0xc0c94990536aa955a84235c1667f669866583dd354b4d56a5153933150aac956a6a9be458da5599e3b4c31521970737e2a97a4eb53651b5398b21)))
k0))))),
(b 96
(b 232
(b 192
(k 0xe30c53d542226d5314b97192eaf32c3b6727d972cd35c9107db5d62689865e99a6592e7a976f70f761a36a2a0e8e87bc1ced49d013ed1d9ca0a2571132c51e22f74e50b27283b8e5abf)
(b 196
(k 0xb17bc1ccd53ceb32cff17e718e66b9f65c85cce4735e49183d6c4ad7e7f95e5ca5c43d9b4919a7bb1a83850c1d2f2bce346cf7b6a92f5)
(k 0x4a441d627197e2fd722fdaf392369ca2289a0e7bd1444e727a9726b87aae4cd35d7f1d)))
(b 92
(k 0x16d1070a8589721d144a397e3db6a67392a26d8c67ba0e20ef936cb101c51616730d037738c638c374ccbf157336dabec1e732524a5caca509ea0b9939c658db60f2d)
(b 50
(b 202
(k 0x142bd0cd6ba0e739c6b125cc512e0c72535d4a978f6499564392550afd130629cd42658fe6682958aa138e265f92eaf09e0d6a521c27a84975f90a8995eb9)
(b 196
(k 0x475694358d5e42968e5095e17ef77d85fbd5736d14b6357e6b9625c82e522bf16d5fb8f022c4af2e6d32554549)
(b 208
(k 0x757b8ce719966eac4ab39cc50f5939f65e926246f53ed424392e6bafc4758a718d666892d2cc53dd617d9ceaf052d42633fc8724c972bd7eb9)
(k 0x17f0d444143275f95e998a5abcb12adf613371afd732519a739f25f8a19eacd39cf744e3a79a3351))))
(k 0x31542739af250e78e9ee50a3289d4497a221ee6dc44837c8db2e4a14ce3a89afa29451edb0744d695251d4ce4b3920ea483d68e83db622b2850a95334bcd72e45969f075264b2d))))
(b 99
(b 196
(b 192
(b 90
(k 0x38cee3969adc1aa0eb9074c512f3ee9e3aada7aa0e3283a1b4750d4b4b02b8a8e391941d939455b53d1b5691950b075c6bf)
(k 0x950a3aec23b689e528b21493220982189d4a32dc1d194194a3b88ea3ecbf34ca32bcb93e832bdc99b6a320e8528061d4390eae3755952a6105b9d4726d))
(b 72
(k 0xe335afcd717e5ba9487083addee489724f5c6479844e4b9488832447537497a1a8ca0ee35ba5c05d97b8d6e60d24a7a328da0e8ea22f5)
(k 0xb76195e85b8d05304216bf30ce51950c7a9e3111899ca46769ea938b4b8cd72c5514e62e62a3288bdc2dd2e188921ee71ce438c97468e356c9a2eadcc30d)))
(b 202
(b 66
(b 226
(k 0x1153e54945c489325bc942fc525b88a951747da1a939ee17ee335e161c6b73de2e809573d)
(k 0xf93dd1d2fcfb335152dc495325f96e66a8a38d1334d0145e7a8eb743e6ea36a2a255135b61a4296d2bccd41cab2de4b41))
(k 0x12ec12dc8522679a8a6d839aec917c8da8e90a16e552540c445214910a6ea21455244837d0a5399ae7da02718da42e364a750979ea2618a4a1179e865134050734c8d2aada12571a0e89abd0add))
(b 184
(b 192
(k 0x1459ea4ebf093afd6330aaccd5a4830fb3a97e9397276a2e6bcac184722aa7a0e4034a39e984751045557849eea9e984651d4555fb8c788bf514f1404cd44dda0c2b75d485255c6dd)
(k 0xdd06eadcaa30a828c871d061a09a5faac09ac32bcc2a0a268cb8ccd0555ba26dd9e9f32f47452513769ae7ac6c8ea927ac4485))
(b 208
(b 112
(k 0x1ef179ea0ebab0a6e984bb034c6a911cc943de7a25ee3a0afa9292b8c8445f689cf5256e8ea55)
(k 0xdb154854f40e5565da3a209bb2508c8c2912a8dd9e87dd04504c2208ca3aa44bb3764abf07530522cd10e92a36839ea93a0abe8ea10f33414c549d2515610f4f71a2e6b9627acf632f7))
(b 226
(b 192
(k 0x2441c6bf4898a558e499214c1117a5a7e8db745b9562ad752bc952ddc64c893cf50d45d3f7ba3661)
(k 0xa092e428c30d3e4f73d549042dc660c9d7e10d30a32e35ba86959ba57893a94bf314b12dcd73d5ef3d))
(k 0x11703756f333c67a8ecbd051f28ec6d0d232f7))))))
(b 117
(b 92
(b 196
(b 192
(k 0x3a9253b49c770b29cc72b68f41372728ce31cada9114600ac9ee23a83a39ba8b1076da61)
(k 0xa5124bb25c0e38acbeea73a726100d294b70541d5b4c30d1d452830a229cc567a6ca36bc9ea0cea3b6b0a3d))
(b 192
(k 0x4652b2accb1d42e3199eb8c9eb742456d3a9ba9ea8293ce407a736ea326c9ea8d9466d81639d1b465395b5010bd5287e578e65b90eb6b8cc369)
(b 204
(k 0xee7aa444b88a8f44939a867ab742bdce8ca5e3dca532493938b4cbd714ac5195e8ca82b5a86baac2e38a9ba82857b8d0d43d273767261)
(k 0x3db6ce47da662da619ca4ea8c35190dba8a826e8c2139b4aca6186a3315))))
(b 141
(k 0x71a4cc1039e2a83986b63aa3a8ca44b1038e17694b5199e83251e7baeaa3a56611264a7ca3aa32329ba4ab48ea24b755a48a9ee73cf4c2ab)
(b 113
(b 66
(k 0x14952c55255b51d28c9ccb5450da0c951c550b2bcdd92a3b750935b98657806597b25c715414dd4750f0e361b9d4650cc35148b4e5573d)
(k 0x7b151eaa8a22a2aae83a8628a8acf4a592c644596e7a92e0f5460c6f53fcc95295e49b7424af526c57488da5792e4986d4947751c496e63d3fc193114896ef52354b2d))
(b 127
(k 0xba9d41fcda48c9d4537447a8a76887a5d0d4964e8da0e6c9ea6089398c8f41c0c72d7d9ce83c94f947418e4e649f6f548a94b10528e5227b9ba4549ecb4f94747a4948c91e619ee85cf4c2a3)
(b 169
(b 196
(k 0x1ea39a4e4badc3692e8c87a86888a5eda649757a8319f4751944153e4aa52bc8aa224887a3dd7151e4aa3)
(b 192
(k 0x15648ce461111a2d04a30a39e9571906b4f4c24b9264d95e4388369)
(k 0x2730d5a5754a4414641464f324af07848954834504f6ea828c82de325193d2e9ca860dd51c55113dc53d697bc6539398618d6a339cf72dc872c47324d3911eab08751abcc33d)))
(k 0x5da6c968c2a31041cc921eaac5d962488dd4b4911243ded287a5a6151873245573d))))))
(b 114
(b 196
(k 0xfb0724ba1a4d8dab12e47ba4a869ea8da22839ce1f6c9495ae122b6c94973d4614a972a50751950e368722681edb4391fd2aaf)
(k 0x1154a841cf9456738d545455288aa1c3564aa8a5545579d432cb15b90e6b9724b84392a9e9f6b712a6ba4aa2b9d4a24a1c8c2953ece34f46b2e55f41))
(b 123
(b 107
(b 153
(k 0x2eb2d25410a995c94a0f58aa5a829852a28f19043cf62aba984993d5f7250a54a8fe3798a3b84cc551743cbd0f)
(k 0x61314f525ca52544c9725192e1ba851fd2aed0929fd56a2a5a50e1e435194b5eefb))
(k 0x3b4489da7da1e4692a0a243a449751ae430ac4d710d465f6439866b98a1c6a34e4c55892ef746c89838cc33d445254648b3d545435721266d58a5ab7))
(b 135
(k 0xb10fb4892641c87529da7197a58866a94cb4badcc121471a7a2829521d0a66838cc23badc992948d3052eaf)
(k 0x30c8c9565ca94a320c933149b0e352830bdc99374cd5798a48895b9cf728c254c23aac4c56ba5cb7)))))))⟩⟩⟩,
⟨⟨⟨(b 188
k0
(b 164
(b 192
(b 202
(b 181
(b 218
(k 0x224992745797e4eaecc70d95f9f6718c96b9caa705faa5ca5b94e9115ed28fb334b52e4b73e9534bd6c578af30489264c216ebf4898f69)
(b 141
(k 0x16e612ec47d7e7ba74a926442d47a7a4e71a020bf1be3ce52d5b2a7)
(k 0xa721d7e63a251715e5fae4405926a9c651d7efb1aa29f473b52d1f57e5a91e69a2e5ca4ee5044afd02639824c844d3c7f23c5fc9c9745d4ecd)))
(b 173
(k 0x11708f5f9be8b96e63a16fb16e4496a3898e5d94e2050b24cdf4eb5c30d915b58d5a53a5d85f9c4bb5d56d594366faa737d1321)
(b 179
(b 141
(k 0x2257eab2ec992e47131cb50b9639027b9be669ca9d081719ca9999aa7a4ea7)
(k 0x38d4e408e32d0915097e908e26399a7505fa454b5c94e6359a1432b7d8d32fdca6119ac3a42728c334ce347d8e9d19a719f61c721394913357e89))
(k 0x97284d7354c91429097e49d17485a60c15792240a852131c90a76ad97291afdda25cf731cb9314a0a7691afcdf355f609363a7490a9cab2655714e7b98eb11eeb291ea0a05af05))))
(b 226
(b 181
(k 0x15ebb31c2e57e910acaece357a642fdca7d91211248afd8e7b9aea90b935cbd3257e66c9c26d222b2bb245120c94cabc8925cab244c2b7)
(k 0x37ccb3dc31e423096e949ee48c051b07ba750e10e9d71a4e549824c9965585cadccb0b9939c64496ebf3dd230b))
(b 196
(b 218
(k 0x12b44ce347cbb3dc4ea4249d173eced2e5764c94629cc76085fa8cfb2e4285da7db04d348c142fc21d3a15e8723cda93a9cb922d760bf54e3d054bd272dd8e2a2b725e72aa6bf46d230f)
(k 0xb72fd051cd04f71c5614c42970b4150f9089d4acc13dcb796f0f0a76b9a64897e93c2ea2c71273893a5d9524c96e13ac7204992bc1c552216bf939c64ca9c30ade1f49))
(b 190
(k 0x87e1c8599a878ea6f9c5415641f705c3a1e3898743d054ea962fcf744a4e4148924e8d95f0fa0aec05faa5495396475448ed38cfb4152b0bf82a02f731b0f4e982c7)
(b 214
(k 0x54942912643660a80a928586bc14cd28c5ca4e913147563d54026b72050549e1e85d044088129652b0a96ac8df489ee10e939530b44c6b96a5cc14cd17e6bc3d8e9d)
(b 206
(k 0x2ec4a56e93c3d1b0915b902a9a4e1ae835dc14cd)
(b 218
(k 0x18e75245553dc2758e539766099a31e4e6956f0f46ca998a9b9f6769821a475224a7306fa1534bece93e3ced3eeab05)
(k 0x47cb787a0531023dae7d9730f45cc1b798aa5857bed2f43cb945e0a80ca561))))))))
(b 196
(b 96
(b 122
(k 0x4ac979025c91eff4ecbd5446b3b539090c7d7e5c96a18af72d5ae699eb051c7131c616b514e5313ddae8f97a2733b4c5215257f0b16997aa28da8690a722953947ca92e6930f)
(b 202
(k 0xb19ba3ec6a630516295a92579be0e58fba54940a624c59b0b17e9596aa1a3e749023a6930f)
(k 0x8d9bebb0e246cdf0615f9be6d5d83a66d34910cd58596909f682a1e7ba0432e1689a1eac844d96df43d768d846d96ff38cbf41652a7)))
(b 216
(b 122
(k 0x97a3662a3f291ea3b4c5205425a97222e8f4bdaf05050c7da638d7e6f94e5885449aa7244a34c48d1d5af0b0c2459764895235d6a7a99a1af395652f3354f0f)
(b 102
(k 0x49d2f35cbb3ed594e43de3e8d9db05524a487dba4d73367248c2c97a528daa2ac9593953717ed75252f38e730f)
(k 0x5913475a6aeabb05fd65221bf0b43d1b5da92669b443c8d57887a2d665a9765f846afd0b48ce442ccd46eea20b296f9ee0b35097e6d2ee7281)))
(b 202
k0
(b 72
(b 240
(k 0x14f0b334fb2fd1b0a4aed2997b8d05044d4f2f2ec9994814e815bcbc99a4c3cf714ec708797e3994aa2a1a62b094e719ee51d3144d8e91)
(k 0x18b53a061e8ba9a6fa1749564f70acdd5ee899bebca9287aec5a472a894ebaac28da441430b50dc682a360bf46c85513d5ee2dd59595692a61ec7))
(k 0x2ec1d2bb658fa599123c9067196a21f5146cbb10f9787b2948adc1c68112f40c3e92bc897c144be270f94a9cf70c182a167b897bfd0b3dd6948a92c7)))))
(b 190
(b 96
(b 122
(k 0x20a830a1d257e899aa97c3cff18a15257cdcc549d7ef71019b9fe39a26e313b6ba6e25e574de025c9da9592f4ae1e898b9315feb5)
(k 0xa95fa9c53acaa4a8a66a6339565291375fa365aa262e4596f8873dc25afc89c6d4ebb0894a6da14e6297ecba483354f7d3dcdf50c7bada8d9be57cde7281))
(b 228
(k 0x878fa82afcaf5048b2645fa9d132d24491b3fe8289a04cd0bf2c89a508f25d94e16aa92c5134dca505946a9d12c7)
(k 0x810f744ad2a0a0a8daec5a56529d12a2a9a82b1cab081334dfa4865c6c1bf6944bdd414151343d7617e5da24e31c6a744d0f639b539)))
(b 194
(b 216
(b 181
(k 0x3fc2057e5a95e9593224eff53cbd1f05fd6517959ae639c65a972578538c4c79bce4f5)
(k 0xb933423ccd31e4e314c7a294e093a9d96509a662cbc8ba4ecd8dbfd514e523093afd172e5be63830d4e7a9bf2f8dc042731f5f9ea0c19cc7cf52d58e142c524c40ae4b5305bf05))
(b 96
(k 0x89b7ccd31c51d0fb6da425f0143c879ff1b53922b084be2695e758f5d095c3eda80ce443d9a6fa721febf2d447e4e7fb2ce35388fa268f43cc68eb2f4e58f45)
(b 206
(k 0xdf51465c6c8147cfb1aea89824091f9cc14368c2c4cb6cdd494ad455b8899fce38daae4ae730f)
(k 0x2ea5443d4e43121ebeb1c81b683cd7575634c74e4da75097c9cdf0af7199b1b7f816b478dcbc1431f30b1c1571f30b7e0200b135aacaf9b984b565d6f2f46cf547e1f69))))
(b 202
(k 0x4bd6d5557d2754b2e431d7d4e850b1cb3264912feaa448bb05334978c272aba184b7b6afa1aec74e813ab56b95e5897225336ab0b)
(k 0x5fc6d59097986168fa36acadc16ed751746acaeccd1c54d2ba1662523559aa9464bd1b335130853a4481e4ff97c6c4ec5d232244bd7e669726f9ee6bc2ed2c7))))))
(b 114
(k 0x60c150113d719fe879da65a024057f1b202939728b9da85b7c2755e5390e9a9ba369124c8ea4ac1c404c9719f65a847d3d82952c941d626f8e352d2765854cf52d2744d3947da7b0541d7ef7)
(b 146
(k 0xfb839feaf0b16498a2556a4ebdc839fe64b341e2b980a1687a0a8398adf038e7296c2dee8f93d7fa0ea686fa553953602bf)
(b 82
(k 0x754b54d2153525b3d06965aff97a02aba86a6857c160f5504f636997fa026291f83d24f71f63aad2083bee0a9d45d0b40537aa912d0a920a1aaa9cab10153a24e344e7b39)
(k 0x17f2d0bf9e93b3920e9ea72aea3614965bfd05969eea7)))))),
(b 208
(b 102
(b 101
(b 82
(k 0xfd1ac73334b13acf10ce589fad10e36899639abc38e0e889fe4f819c7596c3)
(b 70
(k 0x2bc57b44733b4ff35cbf30c61aac4750da09d209e47883473ae22134851041ea6b098822689652b5)
(k 0x888736923413f114a4871081e23b814e4af46935511a2469626b99a6195427ce66199a7a8f620caf1e243ad51a379442037186a8251c397e9d20ffa0e053935cfd30e3a41c0d08f0f3fe5261)))
(b 189
(k 0x2be1ecd35c4f9ae91b0c5061a8e8f5889dad1)
(b 79
(k 0x1c67ea82c311b7ea3a80a22d113e88956a39fa2f294a4ea3d55418ebfc27da24d9c257c3c13ebf6a9be6895eed)
(b 211
(k 0x41234469847f0d5691e4590735790e4f9862b49f1bca34194432d365f96255986690b565823a4b40bfd8630cb13ada27693c3787ead4af2c4ee3f86f2d53630caf2d49f1bd0639)
(k 0x2d4c311e9b234d1204b12a4919fe39986af065c75fe6b9fa689da868572b46f27e4683078ad5965f9a66b8206369ba22a3a7697a4eff6192547423d6a4f96329445a24f)))))
(b 82
(b 107
(k 0x44444cff88a524fb6d7b3448d26d413f55111d48d0f346522ca4a84891b7cdb3ed1f34622669faf53b495a22879e261a3686a667e95547d0f0e652e9)
(b 109
(k 0x6b78b549b394cd50cc509b729868299ad71116aa0e8ea127ab44ed)
(b 113
(k 0x596fa53433f4282df7fa1f274441db1f4a4cb435be87ba4475fe91aca979d28499a658d1474ab32c9f43ccd889faf5)
(k 0x27dfe62b0c136df3d5fe62a1e76874984973d54abf34425274b449b32d4a2792e5f9ca69aec49d56619a27698a222db49cfd25d413a4e33b54abd))))
(b 90
(b 165
(k 0x51d231478490903999bfcd1b8c75514c40fb1d87a4689a0a1871d7faa32919a619a2fd0b9549ae4d98a16b234a48f4bd5b3ed1f6f88f2e52968848dbe4b4dc2a4964fbfd8711)
(b 144
(k 0x7fca454cdc335731318680a462ceff8e9da659d6b5)
(k 0x246f13f4d74251315a5c98a5a884a5256b7c3b63a94ad51b434442e59a6a8e628e94bfd0d445be1a49b6195126d294c4eb0ed99a8e75a356b27)))
(b 122
(k 0x3f5af231235a8394dc7148d0f3ac7f8e9db434c5110a3e04c335e3a768f1654df5a61e71837d2ceb4c4715ac9c1c85acbc8f8895e959da0738143cb54063a2ca62db)
(b 141
(k 0x54bd40fab923deab520c34a6cb1)
(k 0x579bc9f2e45297222d965f8259646f05475129749ea394fbfcb106f9bd6a5e91e529721eacb57841214713d4594f97f0f087bc4af1647338d0974859588d20b30f51c208e2348b2b538dead1))))))
(b 188
(b 178
(k 0x39444575e23f8d5589646b962879c41376dbc4df3fc68a1f0bae90ba6a72910d77aa866186fc9d8d2c47fbd5618f9c229ad766d1143cff11b49586161aeb12bdb681)
(b 202
(b 102
(k 0x12757d4142c266e3859aa7c99a6f9fad7107949fa8fa662827b33616d1171afa1642f0aa1a3eb2a930f)
(k 0x6dc3d0b344369a2b10e56b9be46abe75830ce2d748ced3461635db6810b593a6666a1e1a2b535d0f859b691))
(b 82
(b 181
(k 0x1c4b12945910b92a7699c4470a3ea19d7713f45e9625793e6b9725fca447e16938b92f68741)
(k 0x76b6d0b10750d4e172df859627ab4527136618b930c83859fad7176a595e2bcb92ecc52fe665e89b29ccb2ecbd2964eff))
(b 70
(k 0x16a7fccc5791e5289e5cbc407652a0c3c3fd866898a49d0f334d15c83ba34db04c591c499a4ea0a226d9d60b2b923e161d5aa4442dae52a967ea6e267295e5417f852e561ea7)
(b 58
(k 0x1a299a9ebf113f4c7315373b47aa92d2c3cdb1c487b4aa48a794af2c0a23550db45a0e62d4b52616589f341)
(k 0x36a9c8d0f136a44791c4b1092c2dae7c9ea9b9d6899fa4cd712f5313f5117f82cbfd1142c7910b3fcdfaaca4fd4c61e0ff7e9a258a83475947f9fa689627accc99aaaa59da7fc2f0239))))))
(b 192
(b 102
(b 226
(k 0x7e812d86e322ccd26e1652b5c86a02888e34e51b3d616d132c3460297a828884fb44cd32cbf2be170f)
(b 214
(k 0x10b10f3c61680e1d23078ad4af87a6e6bca415f7794a5ec39da5dd651a26b9c72985d543b60a8685abc51f85878d1d1b2061f41)
(k 0x10b3f51120a38cf185a568da7672b5ccb05ac2e525f95e42d5588c3c689ca93a2e80a46878a54351743d01af8b13b41464f6199ad71a30f48e1739)))
(b 90
(k 0x3150f334810f180a5e6f98668d4443daa669865ac9c1e34788a528b9faf50a95f99a266b9689865554d6557560541575094e4c3a72c0abaa6a127126d6b0b)
(b 82
(b 214
(k 0x1010d14fc2d4d29470dc52f48c66d8d85a465798b2910b3c8c65894b41)
(b 178
(k 0x1eb4750d233b52714987a46b2a9a76a730b)
(k 0x1c729314ed5251112f42c7242e528f94b0f0afb5d629394a919da8f82cb5d0f1ed4185ce47e8a0c3cfb47d62888a0ac4fd9391f7a8393451f1ecab38e1769)))
(k 0x95c2d573548596a769a33332c1eb2b5a9a2f11275aad29c93e65ac494b0e9c84fc2d015c47f3d52345ed2888e22e347446120b30102cb461680e1d2345c80dc4afca44796b412fea30f))))
(b 180
(b 214
(b 216
(k 0x49d0130e99a370b14158a1671a02bba4f171d28594e26ef153ca55de8293c8c82a4662868a6e62ad4ad38cd778a1729)
(b 224
(k 0x1414a4b531499a02a3a82a1a3f0f44ccb3b453ac6718df2d4a7a398b2313e3450f336e66b9e24254fa38295ab0f344b54698b2b)
(b 240
(k 0x245c70b6bad49cbb4c532c406668ba3674a86a3c3c7194e65a9aa3933b89d323091e05c625e9e246b5789be42e2741)
(k 0xc3c2d7150d394dcf951d1708f42ccb3173b290551e4a778a265d90b409d3410b5999e2589022058b4d))))
(k 0x51c24ed785891a6c38d276b9a30ba698a7494e8784ade299ac487ac6a7d0c5ac2ce31e28da5685a3ee9a0da5291297ca028492240529554645f341a187e9db714a64e1bed72d4ed5561739))
(b 168
(b 202
(k 0x87b6c395ae91a1e68a266fa44b13a446e522c4edaeb16579b63a50f35d2336eca810d78da46579be7699a8987e9d2d137e1ea7)
(k 0x49d412448d9d235e4e6896257d551f078c9e8e99d742c5a2545692bccb87843ed29b4898f311ae29641b5cd18ba0289ca4bea9288aa309))
(k 0x14799bfd294e52332ced3151354531))))))⟩,
⟨(b 147
(b 186
(b 167
(b 82
(k 0x275265f90eab2cc0aac5db2c959a5c274bf46abc2fcd631a5ea1)
(b 90
(k 0x273254b4d906b97aa63e9b36944d0f0569df69499529697e9c96e0a5aa78736ab3354b42b687253be67090c924c6376952618976c85fea6bba3f331094bd7ca343cd745)
(k 0xbf84859613339ca9aab17ea34446c956b703ca4d5a4299e6c8a99ac8306d9cb64a34baccaf03eab53a5b966578979ad422426328d2ec7)))
(b 161
(b 90
(k 0x213695149f284558a12b52d514d73358c1ad391dd4756a2e95aa650c4c11c975590e4793a4fb641de93318a2ce5259991e518319462ece58ea9)
(k 0x1b5269986d4ce72ab0f24badc2ad5a42a1e3c946106a343c6d25d92b30a987b1c212999ad564b93a5093e96a8e282ef286260daab275b281))
(k 0xa7cbcf52667a8a392235bbce1a2a5a81a1e9cc45352429c9ea84a8a89c5cd90c74e6661c5b261a269093327cd94e4834ad1351d020d693ccd132052f0a199b0c99b6522f3)))
(b 123
(b 90
(b 143
(k 0x8130a5c8f28c3cd26358e63f91eab39487)
(b 161
(k 0xde1ead28d1f23d1b28a84a5aa091e9cc4c879265197ef727c18d2647946a9)
(k 0x25aad5dc15b2d3bd154a4f3b29acb920a51a2e548e587a228f0e5969564dc992ac9740ca37bcbc44dc27794654a2e21ea928dcb41)))
(b 82
(k 0x96b65ee9723c419eeaf23425c8f87906a324cb90e5829ee9f10594a120d6af3648f8785a4db0943489555157690d44682ab)
(b 162
(k 0x1ee930eb415541ef45b4a730f)
(b 178
(k 0x51984751fc930ed8f84be4b0f4ccda248fe868494b7afc3d2124ca396a649792d4bd377ba228b81266d87aac9f2a52128dda89)
(k 0xed5552d3693f0d454599468a855c15e67b984579668796e55a8329)))))
(b 165
(k 0x94ccc61a042055e84a66ab25b2b10996c0c2bd3b0f)
(b 193
(b 74
(k 0x135435295148921a434ed9c94690d551509ca44f74984ece561455472d)
(k 0x9ca249152c813fc6b109768d68aa1a40da4d908194a0677a226c9ee90d54275e635a1a89a22818a340d117b9b32d051a4552359ca17250a04a925cad245862adb27f))
(b 200
(k 0x1f29d10284a1e9140cb72252106b55942225525693a2bccf6c8879028ace42acc24493b09485da8884ec3d6940d211b31109d96a2630a6eb4a7a90c25ee8d)
(k 0x4be12ed088bddde76a7672a2f454a41235577a124850f9c84be8af745d11b4a530d103150f79ca528a857cee223b4f74bd29446132d))))))
(b 143
(b 123
(b 112
(k 0x226729727c83194a49907b9b512468fa4f8e63ac24fd025e329aaaaf72acda278aa308e63c9c67ea041752e1749715c814d932438a29753e0c6971ac991cc5f21c9f26d2691)
(k 0x1325e8b102728936a5c852461ab3485253f49f10d84922ab28d023cbdc1d4a243cfd445328c9563c89918479464ab39502af))
(k 0x40abcb324525444106b127c79245ee399ca394b128d1b27ce32758e4982c5ee971cc9f394a5264795b9521197ba1424d0f4e93651b1c7308cbdce31fcdb4ea04929028c9ee879e55ecf))
(b 155
(b 122
(b 174
(k 0x2c42b6da4ea6a5136d150e54113a51a668785fa4d0f6d87d234a32245543c8558ce425a8946857cd53b21)
(k 0x137038e6b2126d3ab4946f92c4f543c839229ba1e4dd7e959fe0b1419233967a4e7ac543f91a5f84e4c28d49479214895085ba849b2fcc343ca9488af30c9b2a4f743d3b0d))
(b 117
(b 90
(k 0x8ea122a84a5aa0a6c832aca30a1358fe2830d40c8f425373513681a128791ef5035ab50f204a312e5e5b50d0d687c0e722ad6912c5693654c3c47a8e4ac9)
(b 82
(k 0x2872526cb708d579364793aab0aba19362a89b869f24e84da766a79830c1c2755e7b96f3774ce4558ea67962749b67a8f79684da84db104e93d53b09)
(k 0x2b2acbd24e0679a1a5b906612744f5465b853546614b49d16f3536e067a8ab28e4b09)))
(b 112
(k 0x731fcf74c84364a814d93ec90994261ead2c4931e4283394b4f73a4f540a84a299e1eb2d565395054287892a053940c15a6b97c3d9291)
(b 107
(k 0x64b6d4687a64368c224a87985074cca464830a1ec93a5323f93a6d9fe7ac243a4f27ba126d89ac1cf538cb13a4f75081865284a5aa0c959281)
(k 0x36d2326cf543cc309399291569427496671864c950d2cd373a502f7)))))
(b 153
(b 107
(b 167
(k 0x4dc509928131c2068d63992568f24e9d32d0a158830c94792743d1b513215025696719)
(k 0x409fa7798e67c4cc911a4ed1936cbf324853d4cf409664cc152f0309ad464153912d0f4ca42242ff2358e4987e9ea8c9df0520e11f57dd2733d60a61a4aa11fd131ea35a36438c646c3b82b250323))
(b 119
(k 0x18e26c703a5df133d49f4bcf74088118cf763a84b1)
(b 123
(k 0x93294a32849f40c8c284e120e464060ab725e2d8102a54cd2255906509ae4682afc40cd63e9d279aca909de0a582cb5237e8569f428d7e892c4a51564196e448fa812ce32f7)
(k 0x25afd224c74d47e94a35ac43e835ac47d4858e559471f55312d2f40c649932c44d723593e5f9fe8da5e7099618e9aa3440ba413a817e91214ac733cad359671932deebd))))
(b 149
(b 123
(b 167
(k 0x67084cce4a8ca44793bcb344c9922613797a5a6d84824ddaab28e3288a0485)
(k 0x2448f26cbd2c40c32591a667f9ea4854589aac1ae364d9fea191b136ef50e267aadc1da54a248f26d560e69b28c4cca335c8cf5489febf))
(k 0x3dd8e4f97a7fab4812dc7f0e60d727495051ccff50cdb5e9eabf))
(b 133
(k 0x1027a9564c8444ed40a85fe56abc2331b444ef4098ec3)
(b 167
(k 0x4e92e56952bd2c44193a8c8c658952af12222e832346325d025195e4c98e28c8322562a1058a5d065095e529462c497143849d27ea3251a9502c9)
(k 0xaf04eb1d5e5b9df0546c50d6e31a568da0a2051b4147957952c9)))))))),
(b 141
(b 204
(k 0x22af145d0f50c6596b114e4bf10b30d2258885a456ae70bf4450b5e66e24b054450b25c637d9fe312c32d4b15662ef7)
(b 192
(k 0x4e4cb294c10f1274955a982d5324f709b7b99640982bf1ee61a32839e620e8345c6926481a39698a860c6616e3)
(b 96
(k 0x1432ecff256bf4753741cb114a9ba0e5fad40df0b5fbdc216f739d436194a5a858987395e60ee3)
(b 72
(k 0xe343d0b4acb132cbaa04f71477fa6e42dc6aca3a2b2e3838e460a3a979967bde4545c660902b4c64879ee63a3a7aa36024d7f5b71ce5795060e2d2e3041e52e31cb051b4763385)
(b 228
(b 36
(k 0x91184106e330a36349b21ea549b4642d6164d8f6499328c982651393491e43962518b2a898220ccb305324d)
(k 0xc35916a208ee4198285a34104c294a166526c590419c946288645c739474ff348b24d0834dcc24d85232a329505fce4c1328d240841cd2e31fd433fc9a8c88c9852a3d))
(k 0xcb1741c9b3d4672051906920487208e303c613049c9a44a4c9eaba9348d))))))
(b 127
(b 117
(b 193
(b 82
(k 0x1ee3d23c5291e328829101e84cda2093d3291a4e83d0fc8f5d44d94a47cf49acb)
(k 0x3991e232952348fb49363910e1c9462696f511224691e4d9264390d979e73914a389365191ac10a5748c66192e4d96d435254f68a23aa526c8f5e65e69))
(k 0xa73b2dbb44b8de4ab2c4a9263fb0cd91f63f9229b0c13f8e743d07469267d88e9bd22276e72743d454b70536593502a50c987a16959a6489fe2567fa1f3b42cb173a0e8f))
(b 109
(k 0x1b40b33d8a93a368e48e8da6aa1a143419fcd5435ce6901361b719ea3a810691291a408469fd0d30942838e220c8119cda4aca12054932507354acc349b39)
(b 125
(b 111
(k 0x106b727487244951267103f94cc2478ca48a348587a7f93a959d67a8611367a27248d9e4a69)
(b 112
(k 0x12eeb244934dc673d4ff1cc8722c9b0353087a348da2c8ff435433ad373d49a7f03d4092e8f)
(k 0x354f5040a949a4891e3298c4f49a36926992342454a4191e4e92686a8623d1707fb6aea4bc9dfec30fe7a84cc5ce77f851c7e4cc5d0f28eed3edaaaf)))
(b 133
(k 0xeb47414a6d75a44f53fcaf43c2847f4e5062cadc268ca369071b4391355d234c614a651646d0be4d4cb041c8b24689a85830a3465578412344d528e2b5)
(k 0xb52bc7b9868ea5ced0917f96a8ba0e50caf324673550f2dc910fe4191a43922b5768a1b24eb41df60feb51323691a34b04ff274f706d60a45eaa5)))))
(b 169
(b 117
(b 153
(k 0x35a5c8f18c102a535b24378d6918ae85820a04c152a848712a4090e0d68d254812748210e8f41c6336abc91a7285a0e528acc1dee1dccb23ca553e5e93)
(b 118
(k 0x1426b2bc930a54ba4f0506ea9)
(k 0x8f2bc9b13b48cc323d5395a1697864a94c31fca91dc9ba3876a4d0f9ca441bd2254877469360a29cabc6b438828720f4e52628b074f4a340bdc21e8a26c5b25d020c73b23cde5489ce253323d26cb)))
(b 125
(k 0x78a9450e8a832a49714388a5e57bd424d6e579ced53dc49632579ce8a8d62dce72be1ae3)
(b 119
(k 0x7ba0e83091509d6648fea523ce73d4979ce0814e9049104d49a665b946409852e1eea341c41b9cb7589ea21a634648f31c1ce4f073d54ae3)
(k 0x82bdd624794ae308128dc65ba224b84d25c38c9a468daa528deec9244c1))))
(b 99
(b 153
(b 197
(k 0x2644d10794a1643db4814644c8b21a8824084a90239264c132c942049a4ac345295e2d240a453961825a4cb74cc875f82fe4e39265826d)
(k 0x434b68da86ab2f75d44886508d6092a26a734bb68618690214a81564994e4bf2c4db0706d6084899502588b2439464c832c9d394149912279a8e99986b325))
(b 133
(k 0x1da30a0f2b47424a394e4ca272bf46cc283ad41854632902468204c2c34e4da910632653d24c811fcca5191a868828e539264dac1)
(k 0x23abf20cd949c9945c32b0a12760a94b1368b25a8c13dd119ebd43dd5e6a96a9791e4398268820a392067af746d075884a91a394e41ca44468da48b04329ee8e98226a057eed)))
(b 92
(b 204
(k 0x61a94b51ee6aac4c1061a8d225895e87982d31ee0deff1fd5e45a32609265880fd1af739d6a47b2c7aa6695a4685a0a97837bdc7f23e1e126b519d33465da2d46f0f77fc3d393050b24e4ebf)
(b 197
(b 153
(k 0x52ad4933244962a85a52af28e7f8e699a2a8593945526bf146378fe3b93224ab69bc993084c98526c3)
(k 0x182f5354245d66152541cff5ab4cc93dc579d64b9169991e6a9622c56a49b2c69a0a9ca9e83a2a1930f30487a4e4ebf))
(k 0x2d424eb551afd172943d4decb3b4f1086b9e6683a4a8c9e29cb8c49507529967a9b26a8e31446f2a57e4bb043ddea739da41a0e273254a51543519305c6b1)))
(b 204
(k 0x24e8bb2c9143cf703dcc2cb4687a518e2b53d4c91da659229ca163261e06f30abd0b24deebf)
(k 0xeb659cd0b24caf3dc91344c911e318e63599253cc957afc5a92623d9235a16688499b4992350f28d5ee3)))))))⟩⟩,
⟨⟨(b 76
(b 190
(k 0x1eec925443d5e83a566aac4b522cc70a15898e5ab5cdf08f3eca525cff4061e13b453e5254b5eebf1fe6f9ee7d932588a3c3c12e6baebecdb1fd5ecb)
(b 202
(b 169
(k 0x3263e83a942bd2e3594247afd131135797e49a6ecb137649aa4a9ae5f9d62be2650a0eb1)
(k 0x2fe5e6999689bac35db6a3a6e65a3ef714221687a3cf729497205aef314a5793741c4dd625aa0f2f4a90750883d746595f6d4d626f9))
(b 82
(k 0xbf97a54cb2bc7aa845297e7a92e50bec3c65665b5c197135293a358a51875295f8d505f6125c3a95ae28f254a54950d142747f92b5544e52929b65086ca743edee65db4276d77b95e89b6ef32d)
(b 94
(k 0x13e1ea539c6fb5c06ad74d6fb44d5ecb)
(b 70
(k 0x1e67c9ee7aac46b0a58792661cf75887a97ea525c9365bec23cd954847bc4b724d4ad7)
(k 0xa12c4af1ac839ee799ea6f97ed713a7baaa6f97e4898efb08f6b996c0962579f60bb130c7a396ed717efb43d4a16b2d575810f578a1ec0a9436e2a899f292ac52a51))))))
(b 96
(b 125
(b 85
(k 0x7353be42fe16f322d173acb9204e713790bdc41a8eae97efb)
(b 94
(k 0xd64b1bd5efb35c8f3dce737c9322c22c96408fe78926b9)
(k 0x2261ef93ad013dc2042d53973270a73792a3d83fa54b93ec5f94e4a9166f0f55c89e4aa06962bcb944cf9255013de725112d28a727c839ac5f63486920572e7)))
(b 167
(k 0xf5484fb04a9bc4f1ae9641e4243857d1df6bf0de288d2319b25f94a5484dd2c8739c972a539588d6d7)
(b 111
(k 0x3d945a647a54a118e7a94a809b24a9ced7037bd5472850b6f9ce4a95eb9)
(b 90
(k 0x13941c204e7699a27aa949326ca937c08e811bd42bf1ea50896142bf20d0b409a2499e207d2849641a048724c6f1adbeb9)
(k 0xe72e4ff484f30df9cb5cf13ec9c90e2026b2964241857afca57d847afdae164af5dc3d4a335295730f)))))
(b 86
(b 125
(k 0x4a84f0f53f878bd5f63322c495b8de9b0409fcfb5b9ee3697e42916a509a3684989afbb490a18c8724cf79091610ef93eceb2dc939c86b9344521c6b40a9c539f67a91607f5ace52ab1)
(b 111
(k 0x58a54e721c8f3d47983791f697aa0a83a429ca2e859ce1f5171bdeed7)
(b 167
(k 0x27afb1bdb27a90ec90fb6c9424953751d074c5176bac4206a68d8de989ea1633741db2bf)
(k 0x364d739c3e5a66b8d66cce439d525f92a5b94212ed33ac54b9cfb9ca447390e7a932829fe7885f9aca52465e1b2bf12ca59089b324a57d82fde6d926c8339daf0f))))
(b 196
(b 56
(b 102
(k 0x512dc0b16ba0c42289b4a10479b5ae50a647890f32cf76b9d67397e459ea6904f7da8e7b942b4a5287a7281)
(k 0x1a56eb124c2dd0f32dae9c95e5fa421ed729b07abed967397e579eea516a418922ca844b8d7294a17b9726fa262c9ea0737d9729b23c972bd968112e7a8cb6b9726f94299))
(b 36
(b 92
(k 0x2946d29cb50f435a1e5aa42592444914a99874bfcfb685594f4f50af7a9f76d878a7294b5091b6bd5e251)
(k 0x34b5d06459948732c23c83879ee4d879a1ca520d96509b4528b25b99607f53916cb37cf73d4da9917437eaa36942899ea2dcf725e35a1e2ebd6da91))
(b 90
(k 0x17369164265b66d254651742e9425c8f5254651754a81)
(b 125
(k 0xa23d9163fa541e6875387f24cdf4c9ea3d9166d1742bca5289262bd326f92e7d0a52e86a5383d4d69b24ca5368b214a9b2bc9314a8b1eab13cc7a81)
(k 0x11f695394a6d0a24ca542bd327d174529ea9e97281057beeda35cfb21d4e591ae7d86b9f737359326888bd4cfb41d4af7)))))
(b 56
(b 216
(b 82
(k 0x1ada66b97273a0c162a17d9216bbdc52823de2d7538fe45962579be4b972cb)
(k 0x2c4b91acfb484bf24c144e6a5162349ce5ba5c5a8de31a844796e20d212c4a1368499ac22af14792ed722cd2a72cc0fea7658575e2cb6b9167b9ce698df5c94299))
(b 226
(k 0x4561e789ee50c842c5065f8a57b8264d6af2fc8f2c49314a41926a74dd96fb2d421e9924d5e5296640942b9)
(k 0x5658165a1ea722a7996a829f32109ec847aa2a04a10a129de614aeb7da2683839a9cb97c9cf39)))
(k 0x20ccb393c47d88f2d49b32dae69053b5de273878a9c5965a14142f92c887be453bc4a290892950e75a82a5e2d73eca5b49421f6df41ce714a5f92a50be67291)))))),
(b 141
(b 109
(k 0x4a9247f2dc12a495a90a50b1c4a8a1c947f4e9ea12b251059dbd52f50a0451cc7214b63f9ea5093a4952abb)
(b 111
(b 90
(k 0x15d15585a5683a872d5344be1285a073521285cf5450a14a65a3da6a8eaf2b796f4b5c241cb723a9f23e8e2ab2d8583e92f47956658d2b72a49518e7af5)
(k 0x40d350954f96ef54f50709f5ba0b0b18e47842aec892dd3e5487962826d12b72349d2a493430f28596e5d81c9e4a9314bb2ddeaa1))
(b 114
(k 0x13e0ee997a9ee82a84a92952724c7a93a6390a4a8448a29f125211a41b5324483a248d22447da2adc95659429b054d5d1e3f9427b9be20ab926d0b09b198ea828aa8f4fb24d1)
(b 112
(b 90
(k 0x1ad373513d4d9931342c2169b234c996c0c2466b508cb1ac63548128ab4542d5d53485aa72d08fa1aa63ecf536f5)
(k 0x248fa6598e3aa6c8d0f40a947c94da558e61eb3d2ad25408859fc4f5254d9b52f4cb241b4d63ea166498e10b698daf532502a1))
(b 113
(b 90
(k 0xb31d1accb4b5be81a349393e9a9166392a9b4f481b244c9164f882c0d36a3a7a649a23d835c7552f5)
(k 0x1ad5649b7c7b26c8b20a1ea84a3edf4ea040a3434e9ea4ab1ca9035bd5424a835a341ad424d952f5325be99))
(k 0x9f1433c952509166f851c518598a9b63ab4a5))))))
(b 99
(b 123
k0
(b 133
(b 165
(b 94
(k 0x2a6b92544d8c32e501358ee85adc48d3e62a0a9d9fa54cb39f61ca3f2344d0542cd6af)
(k 0x28a16b2d2e47525522448e4bb09f4897644da43ed6e44c247da0a5c857d558a9e81f5f61b9241d134191b4751fc554156e81))
(k 0x3354342c5797295a3ea3a168ba0a103354160e73035cbe86b4c0c27e0a8398a2456e85ad496a8a2bccb2132f45e6a16f2d85a0b1320ea182760e812ed6280a462969b41cb12d56f2dd014161725))
(b 147
(b 165
(k 0x978d69927c27d3235986cb414a923cb507faa4725d8919fd0540a120fe6f12db3a5e7da7a6b4cae44a6468fa8a15396b0df61695ca441ae8a8ea64ab2245165281978969e4ab204a32167ac5)
(k 0x5ccbd1747d3541c11b355ee3e83a2ec526c3166a4d880a8a9941dd2cb))
(k 0x4bcb107dabd0228a3d4857dabcbd4c952cb414b7404b9))))
(b 123
(b 149
(k 0x16747a5e569eab715a790da6f97648a828eae48587aade7a93a26a597212296aaab797a548596252932cd)
(k 0xab254f24f96e89a42ad08f9ea7957b14a52c4cd23e3491a0f5879a5323f99a255225d88f4752f3149118a4fa3ef56f96eb9))
(b 111
(b 90
(k 0x32d1a3ba8680b7cd126d0b0b74d91a8298ad30b91fc639a9366296993a16e110b5b9d632c9f7081ad523bae46327c956f9a2f5)
(b 78
(k 0x1a6b9384c52862549f415a64bd8a6f96ccb046b4eba7093627b5d7a996ff24e5198a4f9567f)
(k 0xf56fd0c37dea3e892ac4491fd273d53d3fd2abb0e14f98a1c2b78984956e939fcff4a83fb4c9f45d273fd9a89)))
(b 105
(b 94
(b 127
(k 0x25eeb26cd349d0b16d1f244475d690aaa8f85ca768a96a3493a06488f249d3a8f90a9ea4a274859aa167f)
(b 147
(k 0xbd26d0f1864dc9d3d1965cba4c501feaafb3fd864a831cf54b4bd72f5)
(k 0x9508d879ea4d46b215f6af30c7f96e4ab851324ca922c0da6b5b8819ff4944d250d65c850ea66b7d9161ae26f557b4cbd18a113699e48fa265cbd55e7b835a0ef52352ad1)))
(b 90
(k 0x4bcb9315be4a96e859fc19ab7929727da266f8ee1befb1d66a9398a9b093b7cb75ca344a98e659c25c9866295215262b0cb94749532d4b6f9a2f5)
(b 78
(k 0xf5234a307f9ada6808ae498b9688fe619c26598c32d5e639569292a1c2df90a5a095699be66a75211fcab216ba7510132cf56fa3e619a32713e469463f916c5)
(k 0x4aa6da66f90a511963e8aa94468c94df4f52abb3148d))))
(b 121
k0
(b 114
(k 0x1457d97a8389aa65132e49557a424993ecb0214997aae55ed108b1fe4d5454e8aa36bd55ed311e659ea1b4852444d848a2c731b5ea3ba749524d72df)
(k 0x83b2cfb3341ff474da3e3b90147c489d293d146d0ff97a3e65cd51a164512441234546a64a93f897953690813f8a948d74164fe408a9488f28fd15eab9))))))))⟩,
⟨(b 162
(b 90
(b 186
(k 0x87b54f527a16ae14cd452fe3a59bfd1317e17f3d35d6a5b9c20b57aa7d670b0a9599fe6893b3fcd151c4a96638c2d6aed)
(b 96
(k 0x474e13b4ff3946356992ac2a8a629c8e288a9b0b1a285a9a266ff394eda2840b44a930c61e8aff1c63af5)
(k 0x50ae4bf294ad0f53b92ab52dc21f2585a267a892bb51d729b60b57ac951d6887ac74f9535fe75)))
(b 110
(k 0xd530c3c7aad4d1085879f26896a76a72a68e55f413ed52d6fb0b929d51d08527cff5a8858eaed3fdaa899a319)
(b 114
(b 96
(k 0x2541c4e9769aed51da93962ac8a2bd61e389d2e544c368889d5452d5ea389d241b44445ea7ca9a1337ae750b5863aff)
(k 0xb53fcf5394d110b7296a8e9ea21725475a210bbec95da2bb1d4454d7f9d275))
(k 0x186c52fcb11d4444eab73440939f5cad73556262986266e542cd15c9965288ebb4db464e943d5e9d))))
(b 155
(b 117
(b 165
(k 0xa92ec89204c54b42244cd0f4493aa9204af50e4aed304b0a9a4a8da254b72a4c59e8952dc0f5564aa96813146104da056e28e9992d5237a464a60b74ff)
(k 0x28cc1244dd4050f3141fe064490262bfc5481d4896a92654a672585a5e388d9494af1cc932a562ed))
(k 0x315424ea361e8da54982dd3e4929aa8985993a4cc95eaed4bce93fc08195a851b43dae40dfe122a902cefa7592a850f7681fc497aa052f40c613fcad031a85ea3f93691225bab7))
(b 165
(b 187
(k 0x16ea12bd1322c5f9fe57835afcff284872be7aac9ae89ad444dfe2dcaf9fe3fa849d6ea6e6b92ac30b544c62a0e8b9da37a855ed1)
(b 182
(b 171
(k 0x9f32caf09159d6a87902b913ed728b130a14495e2dcc3264af205ba6c9a33d)
(k 0x12d2fc9f5ac2caf4dcd743c6d9665da1e43c912541030ba39692248195a1e9f6b95ed93140dd89a04b32ecb543d5ed1))
(b 171
k0
(b 177
(k 0xaf565337682672d4fa85ae9ba1ed92e54b0818997212576c4d4b4552ad1)
(k 0x50852e6649464752c4122959e942438eabf5a9af0b0a5c2d2d43d135a8b52fc51ceaa596ea176881225aed9256a1a1e2ecc1204d94ae964a5473b626d1)))))
(b 161
(b 117
(k 0x9e88da24952e48d90e8b8bf3d85ace97a46b525e6b90e3194227aab1526b94291274c18c80ea834ac6caf0faa158b6415f2f4cd3d42d0e1fe9f24c9d42daed5)
(b 107
(k 0x2cc85274950899d5ab0b2ec4cdaa8da16e906d67942b1)
(k 0x365665a9a2a146cff2e4b11626c8913451b50ce9232ff5aa542454258976548953fc1fc9289434284de2e8fe915a848a84b512185a0e9789920542879fdaab7)))
k0)))),
⟨(b 169
(b 117
(b 165
(k 0x2d258a5ea686326c4aabe5b3b04bd4d861226365a4647a5e2d3232951f23d475084ececbb1bd5f45)
(b 201
(k 0x4db0c351cc8f2bc4b9dcbd2244d95e47922c5)
(b 147
(k 0x1158f9377751cb949d0d4bc86a8701136518ff48a1a2a6c34e91f45)
(k 0x9dc55d31f1bca94f50749c91a1a9d9214bdfe4be0eb38ff4ecaf0763e06923dbc734852d09334a4424c631cd4a579425193a8125e8591e65a26b697))))
(b 99
(k 0x78bd4cd2c51f37c3d4359eb2f5048f6f96e5792eb9405130916f91f2aa9ea8af578a1a2be264b9d2809eec5)
(k 0xbd5295ecd10d66a267a81e5ea66abcb9a2a4212297a6eaaa1a3c4f523caf9aae5be9d11e489ce039bd56e9b24c970977f92d515ea9ba26af65aecc5)))
(b 165
(b 204
(b 208
(k 0x3498a57972559e4b7156509468116e629025c8692e4a15fa44bb)
(k 0x794c4892450126451976285325b91248bc45b94a489725a952c0a624c85cafc8b3452f519764bd1b324b52eca532de2102492ed632d))
(b 197
(b 208
(k 0xfec309d6f94257ae413b553c9420a15cb7ca3294cb4896e5dca4579765b9cf1f05ca75be6485da1d5e4154347)
(k 0x75bc5254a43c57258893bc51da397e8fa535d36c50d290f175d1c81b6852a4495264285e34705ccec7293b3ab6ca6aa1733b285b72d))
(b 183
(k 0x1b6af04eb9d9640d14c9)
(b 113
(b 208
(k 0xaf0514e91a349e4ab2dc6fa524799609d2cafc7722cb7a39b6910922a861b7d472bd3a81)
(k 0x15b93a9657cd4a5c94aa9d687a6294acea1d750513baa815f3bbad55434c52552ccb75836abd1d204cba3891265b72d))
(k 0x49c2057e589d72d02be8b2362a2ea1)))))
(b 163
(b 113
(k 0x50b245565e4bc653264adf32c4f5156fa2e87bfd2b44c6fa4a428fe0a32f23d1d5a93f4bd1d314b72c54307)
(k 0x1031520e41cbb2bc6b5084952b072bd6ad32f4d130c4f56a8995e66b2cdf3246488ec1d3d2154248a26c5))
(b 167
(k 0xb56694264ac4a51ce27ae7514cd4866e216cd939215dd53284af83afc2257e4c9164292225d1f37d072bd42c5)
(b 159
(k 0x16ae72fcb945517098ad50f264c72051d5cc15132c527028dbeb98297f07012abd3bcbd432857e12ab52fd968ba26093a9a3adf1acbf32d7301)
(b 158
(k 0x34c2c65f07324df39c37e0e98a8a86ae51342c4dda687a8e839868b921659334f54745d72ff25e25cdf2e537a2a668585aa54df4dc9bae5218a80d6ab4dd12bf2e4b13246faec999ea2701)
(k 0x1134dc45d725fb7cd141c6196a26f154a8cb89847a8d3715eb52dd9a839312d572ff))))))),
(b 111
(b 161
(k 0x27290d540b144afdca515724794a226435321690a56979eb6944c9794ab0a9272a27272421c8c2a0a5a87a2e05f32a9cc52949544cf42554247842be54a449227a972cd)
(b 165
(k 0x131524eb0b9526aa98c3c405624894a5094e42d442e4e58784ac96022c4f13ae5f69)
(b 173
(k 0x75ce4629621cae7484ff4494a6bdf4b908d5094e529e23c846935724c5514e5ae29e422c48f484f135cd94ad54488fa508f253a4246885234a529c9a11ed72c4c52e4a530847be4e7314bd3ad1369)
(k 0x10f83b957e62a2eff4bca52c4d70a162a1614e4dc2cd9285ae529fef12aa5c855616a7224756b91af3085a557e529721379da9d0f20e5c91e6ca55ae629cef9))))
(b 90
(b 202
(k 0x18566a52a50f3ecb707d9854ec3142c513729eaa1f69592882a248d0f67a7cafc4b64a8990a24c409be429d64064a89a84b343cc2b907d9f2a559972cd)
(b 206
(k 0xf93c420e0e7da8a66c95053fc739420f950b5d7276976598ed52a055106fb5ceb7f9da0b951b5cbf335f283c746a99a5c9466f94e5481ca24e53fd4337d7f0f)
(b 214
(k 0x4057ea335cf11f430dae50bd4cd092bce1e6da7a78cb4295765f99a75)
(k 0x854b5551d40c2a35f9765c9a47aa02859f279da4394d73347d28479051a557e5c9523c9a43e8ca1e8ea81aa84bc7d1cd54285ea879be9ba6292984f91e6d329))))
(b 181
(b 117
(k 0x35cd2408f52d164bb1d424aa93aa54494ce893d48d1434a9726b91224b415243d519847902be5b3d46936499ca24dae4a848546a919c9b4494aa7)
(k 0x15ea522c364a9459266b95e4d8d75c97a6a8185dad552aec790295067f669166b9264d9526d9aa7fa9cdf))
(b 188
(k 0x2bc8b06151afc792244f4a33e483309122250aa12c2aaa5a528e73ad06a7)
(k 0x3fd4ad52c441d626a8ff41cf93ed427386bc2d073ece72954e0a7aab5c41d7644885b5cd353be4eb0b12954e899b66a976fb9ca0cbf)))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40100110000000000000000000000000000000, 0x40000000000000000000000000004004104d0000000000000000000000000000000000) :=
(b 151
(b 170
(b 102
(b 196
worker3.2.1.2.2
worker0.1.2.2.1)
(b 122
worker2.2.2.1.1
(b 82
worker3.1.2.2.2
worker1.1.2.2.1)))
(b 186
(b 167
worker0.2.2.1.2
worker0.1.2.1.1)
(b 182
(b 146
worker3.2.2.2.2.1
(b 114
worker3.2.2.1.1
worker3.1.1.1.1))
(b 184
(b 146
worker0.2.2.2.2.2
(b 122
worker3.2.2.2.2.2
worker0.1.1.1.1))
(b 180
(b 202
worker3.1.2.1.2
worker1.2.2.1.1)
(b 168
worker1.1.1.2.1
worker3.2.1.1.1))))))
(b 157
(b 146
(b 178
worker2.2.2.1.2
(b 184
worker0.2.2.2.1
(b 180
worker2.2.2.2.1
worker1.1.2.1.1)))
(b 96
(b 162
worker3.2.1.1.2
worker3.1.1.2.1)
(b 86
worker2.2.1.1.1
(b 196
worker2.1.2.2.2
(b 76
worker1.1.2.2.2
(b 66
worker3.1.2.1.1
(b 206
worker0.1.1.2.2
worker0.2.1.1.2)))))))
(b 163
(b 146
(b 184
worker2.2.1.2.2
(b 162
worker0.2.2.1.1
(b 182
worker3.2.2.1.2
worker0.1.2.2.2)))
(b 196
(b 122
worker1.2.2.2.1
worker2.1.1.1.2)
(b 96
(b 178
worker0.2.2.2.2.1
(b 190
worker2.2.2.2.2
worker1.1.1.2.2))
(b 86
worker3.1.2.2.1
(b 76
worker2.1.1.2.1
(b 206
(b 66
worker1.2.2.2.2
worker1.1.1.1.1)
(b 216
worker0.1.1.1.2
worker1.2.1.1.2)))))))
(b 169
(b 146
worker2.1.1.2.2
(b 141
(b 167
worker2.1.2.2.1
worker0.1.1.2.1)
(b 121
worker3.2.1.2.1
(b 161
(b 186
worker2.2.1.1.2
(b 202
worker1.1.2.1.2
worker1.2.1.2.1))
worker1.1.1.1.2))))
(b 175
(b 146
worker2.1.2.1.1
(b 186
(b 162
worker0.2.1.2.2
(b 161
worker0.2.1.1.1
worker0.2.1.2.1))
(b 196
worker3.1.1.2.2
(b 206
worker0.1.2.1.2
(b 216
(b 162
worker1.2.2.1.2
worker2.1.2.1.2)
(b 96
worker1.2.1.1.1
worker2.1.1.1.1))))))
(b 178
(b 127
worker3.1.1.1.2
worker3.2.2.2.1)
(b 181
worker1.2.1.2.2
worker2.2.1.2.1)))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closed0

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1.result
