import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2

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

private def cellTable : Nat := 0x20d04803f9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad468b419ece66b3196ca64b1d8cc56230d84c1602fd7cbd5dae972b85bad96ab459ac962b057ab956aa5429d4ca55228d409f4f275389b4d2653093492451e8e46a210e8642208fa7c3d9e8f2783b9d4e672389c0de6e369b0d26733194c86331184c05f2f174b85b2d164b0562a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c241188842200f874381b0d0602c0e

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
private theorem worker0 : ((((ClosedState 279 (0x2000040040180000000000000000000000000000000, 0x40000000000010020040180100000200801a0040000001000004008000000000000000) ∧
ClosedState 279 (0x1000000000000002000040040180000000000000000000000000000000, 0x40000000000000020040080100000200801a0040810001000004008010000000000000)) ∧
(ClosedState 279 (0x1000000000000002000040040180000000000000008000000000000000, 0x40000000000000020040080308000200801a0040000001000004000000000000000000) ∧
ClosedState 279 (0x2000000000002000040040180000000000000000010000000000000, 0x40000000000000000040080100000200801a0040000001000004008000020000000000))) ∧
((ClosedState 279 (0x8000002000040040180000020000000000000000000000000, 0x40000000000000000000000100000200801a0040000001000000000000000000000000) ∧
ClosedState 279 (0x10002000040240180000000000000000000000000000000, 0x40000000000000000000000008000200801a0040000021000000000000000000000000)) ∧
(ClosedState 279 (0x102000040040180000000000004000000000000000000, 0x40000000000000000040180100000200801a0040000001000000000000000000000000) ∧
(ClosedState 279 (0x10020000c0040180000000000000000000000000000000, 0x40000000000000000000000101000200001a0040000000000000000000000000000000) ∧
ClosedState 279 (0x4000000002000040040180000000000004000000000000000000, 0x40000000000000000000080100000200801a0040000001000000000000000000000000))))) ∧
(((ClosedState 279 (0x802000040040180000000000000008000000000000000, 0x40000000008010020040080100000200801a0040000001000004000000000000000000) ∧
ClosedState 279 (0x20000c0040180000000000000000000000000000000, 0x40000000000000000000100111010200001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x1000000010000002000040040180000000000000000010000000000000, 0x40000000000000020040080100000200801a0040000001000004008000000000000000) ∧
ClosedState 279 (0x140020000c0040180000000000000000000000000000000, 0x40000000000000000000000001000200001a0040000000000000000000000000000000))) ∧
((ClosedState 279 (0x10002000048040180000020000000000000000000000000, 0x40000000000000000000000000000200801a0040000001000000000000000000000000) ∧
ClosedState 279 (0x8000002000040040182000000000000000000000000000000, 0x40000000000000000000000100000200803a0040000021000000000000000000000000)) ∧
(ClosedState 279 (0x1000000000020002000040040180000000000000008000000000000000, 0x40000000000000020040080108000200801a0040000001000004000000000000000000) ∧
(ClosedState 279 (0x2000000000002000040040180000020000000000000020000000000, 0x40000000000000000040080100000200801a0040000001000004008000000000000000) ∧
ClosedState 279 (0x4000000002000040040190000000000000000000020000000000, 0x40000000000000000000080100000200801a0040000011000004000010000000000000)))))) :=
⟨⟨⟨⟨(b 212
(b 125
(b 189
(k 0x314b30996d90e10e9b5998a9f31c810f964972739c66787ca04b343a5c8a98e7c832a6c9d59952bd)
(b 168
(k 0xc57fa3d013f48d9fa970cf7e8ce87)
(b 154
(k 0x9d89b6cfd0519369f8c90e5ebe4eb3d41e53a5090222f4f4d5194784da050f0d)
(k 0x1fb194053337ce13d46a9c29998f174547c9ea1cafb3ce261029780d7c44cfd799fe939f63e4fd8b8d927cff2f6027acad0d))))
(b 179
(k 0x10adb20505226628f28a9d67cb8cc705c9d521568a223d3e4d86bb74592154e2467cb44ef13e6eb5cfaa3)
(b 167
(b 189
(k 0x166f9314db0a79a96636cd72ccc524ce30d31c13669879b262956bd12f639664d94eb7)
(k 0xd24dc844db1c1bdb2538da2e8d2ad0b77ea7a879be4f4875252186a142b5b270a4263abc5e9f226cb3234a74eca312143ab61a6eb5c215f24b966979be5e96e49d0f454fd639bb05))
(b 143
(k 0x55c84792050d444b72149f1ae409ea719d6f323682a1a17af525c9f38df2b308d739fa46dea52888c6dc6c71014d87c9dd014b8fd214c73550d4153ecf)
(b 155
(k 0x3d46f0f57c9e6778f9629f4db1ead33042154a9594e1fa9737ca51a4dd1f2889e69f3e8db6082c4eefd405a6cf14a6b9de295a60d2a526c8d609193f51535cf53e50d095a7c859b8d27ca94faa3)
(b 119
(k 0x21e9f334e9234f512139d0574b44e53843cdce35ca57ca026997a75b546388f21d3e3f5014b9a2cf)
(k 0x3bd21304222cf669ea5698225daaf9414dd34c3451a6fa0a9f9a6959c621adb4052b3450534d9ea7)))))))
(b 208
(b 156
(b 102
(k 0x1213c4c139cf919ebb15a4da227098e5dbb443d8e889d2729e6af)
(b 94
(k 0x86b3cf137d2b040da7118d9f29b9ee95b64679be86a9c7c8ad26ca73c61a3ddbe63853bdd6eed)
(k 0x6ca349b4ac8137cd718a6b8eea10f2469da40a74af053addda3e9464e93e3a8d91dced434df14c6b42a943ddb24d9ae3f4d750a56364ed2854a7b)))
(b 180
(b 182
(k 0x2958e171c4a3574a724ccf0ed52a32c5)
(k 0x314cf3ac819e66398a75c2d0d102a299ea5a065198eed27a16f114add681b9c8698a639a26793e4bbc4436ae9990d21426d96b72ec7890a97bb83badc791cc7b28ca125ebaf9))
(b 164
(k 0x12385a068bb1c10ae9a0a4699a42a6846b2e0af310b5ba06eb0e35b9e64f9d2919d6222a2b24eb4b946f9)
(b 132
(k 0x24651b8cfd057b7dc6f31facf12eeb2168da2b0d4144e9423c8791d6598f2774b840966e32951e05d57a5cdf364d12dc793a457a566596e5591e749a21f48f6c9c50ef9)
(b 124
(k 0x86c6d173c515414df1e271b14cf)
(b 108
(k 0x1e6829d291a7a89a327ab4d0d11576a323f53e4552e41569345d2f9)
(k 0x86c6ca684bba4819998623c5b8f69b28459a7c718e2b2a9a978888186be523087a09a66782ddfa2230b44dead346d0d10d7a9826fc5ed293)))))))
(b 192
(b 156
(b 94
(k 0x10334d2b37cc13c5213fc30dee2933b4da6e388d29e95e8898eed)
(k 0xa37fa42769e2a50fd35d36a10ad2149b768fa1c5464f87fa6d7626663c451aa91f27f9217691a6f95e7897e739821031131cc327ce12bd7697))
(b 111
(k 0x1b2fd35cf93ad07493fc869ae8aa56829f275afc7fa7a639da81aaa7c9d660c0431d92b09529e85d9b5ae609d6e71193e8831e49325dfe608ff869d6b9)
(b 141
(k 0x3b69265a4cbb27caf2a4236fd659db013fc25eed2ed7a57a7a64b9c25d1a4d95e5293e499feb9)
(b 136
(k 0x8d3d46fa029319c8323cbb4f4af35c7693e4b9feb9)
(b 121
(k 0x7eda50d3ac4b94a6a94e569364798268afc6735c2bd2b35daa5b9a2e7)
(k 0x9b5f99c7b524a525cfd03eadd5a5494e5d876add2b29cbb3e5021f23cd746f39d0b3b48aa6e85a568f37470c8488a56f132ce2eb))))))
(b 216
(b 180
(b 203
(k 0x6cc0e1f3d31d113fd052dd21)
(k 0x28a82c4cf94cce73c4ff42c3b50b869a6779f32513daf9ee689fe14ad13f4ed4ee4a888a331cd13755b4151199c6c89a9e7796ebaa0a7fa1aaa867b750d354edb69d721))
(b 164
(b 198
(k 0x3b58e3c946e310d47b5cb90795ca4c64a1cff216869feeb)
(k 0x293212ccf94bcc728c2933b799de88a566fa6636e7a31ca315e53a425d92651bcd7b1b3ac3ae66909722e5a28284d9464fa3c26dda8729daf0d))
(b 156
(k 0x207213fd0f1da67a427c8a53ddbe69c4c90a1e3e622779334452b374e97e9ae1c6ef2049b2f48714a43b5dff1b)
(b 176
(k 0x3a66e95c6c44d0e7193e749fa10f0d4ccdf4acfd3a69275a743389e204c93f4e9439d6bf)
(b 152
(k 0x79719fa9f37e369d3d51321c1d3038da1e8a9be46e0a77a27490b34990ebf)
(k 0x52b3d3d48d1335d2b37cf50f24999e419da6f92e12eff3a50d37d72196f35f84bbccdf3b4a333e931b04192f1b4147321d7267bbcf1))))))
(b 220
(b 186
(b 176
(k 0x6ba4a688d23e9b33b20a6ccbc30dae68cdc465af33)
(k 0x102d53644164a90bb4d12ec90a7e5d9826fa6e7b9ae1af3b46d19455454f4f74953776b6c1a2b343ccf8d92535d1551537769bee312129e7638e665da5e2cda21dc8f2e60a0f29b2849f29daee7))
(b 198
(k 0x10138ced0b97399c34e0676a2a739ae8297e7912173bac46d3e9e8f6719becf1a6438fa5094a57880adddadb)
(b 194
(k 0x3e417b2b6d9f2fb4f52f34c207697399e26ef34adf276cece31b6b298e79a769099ea6c44205f22992b6d98e1ee95c64b9414d138d9f01)
(k 0x12b069c059e799d64cced48499a4295b7db61aa51cad373a40ee816aa066084ba057651ccdf313))))
(b 180
(b 214
(k 0x1b229a9442e66b49fe7687e38e1ac70717895e879ee779fe95bac71891bdcaf7697695946db25609f51a94dd2edb24adfe7695ec5)
(b 218
(k 0x4bd0348d334350f4656d25686bac95a0675a1a7c9967685ebb4ff4aed28283bbacdb2ecf332d0534d0305b4990647b3ef313)
(k 0x14f15f8ccdcef44433dde7eccc296668c81a69999b45213dcedaa9fe82c8d2b)))
(b 176
(b 198
(k 0x1da873043251e2d8e61bf133f49f2cd0e3cafc44e42bcb6c75ae2bc9c63c8f6e7)
(b 194
(k 0x444bc9b67e93a77ad3331d25853a869b644ce72fd7936ce199d1444db67eb12b0a320fa971e48f20c7bbc9cf4d)
(k 0x4bafd715a4ff27ce910e086a050ebf2d483294d727ca35e4db25e2673a0b453f55d)))
(k 0x13731c88a3699a7b0d40cdb3ac37e8a1337fa9a9eda636679ea82bbd23)))))))),
(b 147
(b 113
(k 0x3fa6418aff5ca7439dc69725446642628c17fa1a6c9e2599d293)
(b 101
(k 0x1270b1263a8aa5e922748b244ab46d25cc104792f0b719ae629265b97aa326616a7d244731fc8f90a1e0ce8f24e56ab0d77f9d25e9829d)
(b 143
(k 0x74ae5221c6e94e8fe4b926c7)
(b 155
(k 0x519f479972498ce67a1a819f254ab4c5)
(b 179
(k 0x404fadd2a4911c4cd40ce904b96d524c8993dcc151896a5cfa498dd2646724d12ad)
(k 0x677c926ad04ba8cc52cd226b899b1ca35483caa4cf4497260899b1c5b92e868e25e8cead3cc25d664c9ba8c90a5b8fe38a8cfb0b))))))
(b 154
(b 108
(b 179
(k 0x1ce868ce62c8d3338cf91137ca3e3898a759b6fb21a7c9c727073718792b489264c328c91215762147f1c54ef31bae9)
(k 0x11b43c0a739cdde68787923d2176a36419b30d4ad1f3d43a5ce8f9d70b11f7994e96a4e3c96674c1444a16608d530cf33864213e8cbcd0f4ccbd083708e72b5d839bccd51c481659b2f9))
(b 98
(k 0xf96192a13dd638ca37997e74b9cb33151f0c37f9da3549f255f28307fa559a4f9aa5990a5b9967686abe55267)
(b 92
(k 0x75bfca73b5052a44a94e58952f9314db18a4a9b69f0f93650b4f9da388177f9ba5392aa3)
(k 0x11f434f920446dde82a2e6d9fc19d026d88bbac96a3ef936cf282aa43d9b636c4f2c49f5f952538c50ff55a54812ccae1fe4ca5485244b70ff48aa4e92cc3cdb260a365f9b68b89c92df27fa7cce87))))
(b 175
(b 109
(b 98
(k 0xff58ce72fc9330438d8e51a6e909feb7)
(b 77
(k 0xa3799c26ab64cb19691)
(b 70
(k 0x6accd12a924ca72dca31ac970799ac82429561b6975186b25ca35b9f425daa7095a638b331c7b1e4a325d6e7503aa8cc71f4675b99e629b683)
(k 0x3590a499f4910676aa2436d8e609aa708a925c872b56e75))))
(b 113
(k 0xdd2b4e910a3f830cd54b96e569f4a3498c221497439523f069ab4eb4990a6792e1da5ba4d8a16e875985ba4c569ba54a5d465b0d55c90e21d0a81)
(b 117
(b 89
(k 0x519866ea429b90a9723c93224c742c3f98e519ff2b12930d178a9fe95a426ca6eb7115499467c912d5)
(b 95
(k 0x19a93d1cff43d2542cf34cd214dc9128e93a1699a6e6ca42b72143f9b2339ea63863adc653ec9176cac0eb43a4ca976982d5)
(k 0x1e5b6990ed5c9fe5d23c3b50e4794669244365327f8fe4694628c172ff638fd211e45d30415d0e814b85baa4a33051e75)))
(b 111
(k 0x11e11e613aa562eb1cdd0dfa3a16959a5213644acff244bd4cd8e6c86ca5cff6ea427d)
(k 0x63bb47d24423c7d6aaac9704b902856a9b67499a4683aa64b73fc8aaae8591e24ab723dda0c2ed7f8d20a234bb50534e5699a458ea9)))))
(b 168
(b 100
(k 0x1472133c63a16679d261c54e5121519ea3398a22aad42d9ed904ae167133c691ac914f9323f92ecb18e569c65191f7584ab34ad2f66198e9f9494eff)
(b 92
(k 0x1b2812563ead2c4a9324a321695a3e67a522531f7fbac16c5342cff519d64aae428db27c9be679eac5)
(b 94
(k 0xdb94a3e4f1034aae4f533c1728fab52a5498a40966364c35395c16ecb2c52a549867485db9c48bfce9305213655a2427fca4f942d390b64b0cb8fa727fa3d3e67)
(k 0x671cc8523489094bfca35c9927f1ac1f2bd3ac9e629020c56c9e67d238a731cd92b9960bb2db64ff31ccb5ca5cb10a3325ce75a269698a8f8245567d19679a0a7fa7c7f30475aa4ce8f))))
(b 182
(b 124
(k 0x40cf3739e4246e7639e6809bb41232a48ce94c3463b3c255c26198e748e14092e3f81e53a4294e3e8e2f31fc2253a4fb1c811f670b3c26eff455ba72a5685a8cb71f)
(b 130
(k 0x1527992ee7404830cba4be44853a54c7c254ce245263d9063f8fa12272b1d52692025250d739a63b5394cd2b3d52d7c84fb2e3e8f)
(k 0xa967c0517166749bb1f4b46787989ed349cf5254c128e5281a5a8ba1a2b4a7254dd2cc9132c3559644a16749869f0dd5596651b063e930f373a5ac7a4e818ce13a49b4ce719e828688f27df2c9)))
(b 196
(b 98
(b 179
(k 0xce9921cd34644059e71b742ed064990e488ce20d52eb)
(k 0x11b70bc407b95aedaa71a6e7597e74be49334c06acacfafb789ea12e44b55f25e9e65b9d269c5449642698e130e1e34de622ee13ce570b22e065171c4ce679a65892e5f89f1c4871cc8125d3acb))
(b 77
(b 191
(k 0x1229530cd52cc37c877a9324897a5c9d24aab424dbe3da8c2e5e26c9f26597a9d0e9859f26a8673549d7a9b6a9)
(b 203
(k 0x4abcc21d123d97a4892aad2cc489caa93844aa8c2f5967890f42c936f9129d0e23cd5a548d6939c24a84cb649551885b85229f)
(b 155
(k 0x42e5287a42ad0ad90a7533132a323420687568714e8f6358a5c3d0b485469f)
(k 0x749c272bc4d33ccf90d379a1e157337c9d2cb4dc4aa66a384ec35ca499468084ea54c327ccb28e1e5dcd324ccb2d4a379c841d50f7095a499a66e9d26399630de70b))))
(b 179
(k 0x28cf32ecfb4cca732c852444a5c675b342c55a3890a5b946dd)
(b 197
(k 0x3eab49529c2e61a808f66cca41f5ab190e14a9265499cb33742dc833383e274792792e12adf29c96274972b89532cd929c7e87)
(b 191
(k 0x7da4c872743890a489465b98625049becfa43ac46c986659be32d6e670a3275be4483e952fb3052ed5)
(k 0x99b2d0f34cf104b9f4b921e3687b6410edf569965990a539123852a6e825e1ead29ca928d772b))))))
(b 98
(b 166
(k 0x216f522ae725c8324c24d5a518c94e53e5492f010ed41952499ce4fa1717)
(k 0xf54050319c33a02bd44c6a93e31d7a5b9c29abe4cf063c55ea2033916f237c99e2a46d899bae3152709c649844d3af96a9bac5))
(k 0x13af32dceb0f34b880cccf33e55a42b64b329c14eb7819224a8db33cf90ff43bac9356b344a94ee104eb7d5a42952519225d8809f2ad214cb1725490ebb2cd2e53b54629d67a9c6dd))))))))⟩,
⟨(b 197
(b 186
(b 112
(k 0x29dc682b844a4a733d3f709aadf3a4c3344478ee3990e6bbe4355f2349d2cb04052acd21491a39aa5b9ca15adb28ca721586ed19e6a8d20d2db305364796ad9)
(b 94
(k 0x254f2b9544c92049323cc529c33d4e7cb44355f25383d96e9b29dda6cb5c789b26d96e538d93ccd530dbf1f)
(b 121
(k 0x13ad73547b344a73a493)
(b 202
(k 0xdf8fa0c9f35c7729c769be9d0d15c8e63da3e82a5c5459e68a0a93)
(k 0xdf70a54d93cca324ced13a8f9365791e5199e829266883db8c932e4cb3cced4a85ab8cdf3e50539cc124cd93b42bc9f479626cb5ccf49)))))
(b 176
(b 112
(k 0xf55bb5c9737ce911b5b93e879ae6f9d219ee130ce982cd44fd5d709be439d28dc7c38d2e3d495749865b9da6f93f13)
(k 0x3ccc53450538cd70e34fab6899be5b9da5799c25d963d9a27493a6bacc6b9c676bdc2556e6895a669aa6f93e12ae132cd596881b84d1538bf46dd287))
(b 181
(k 0xb938946952b4b326ca5080b6656659ce828d92cca536e362ccf23eca57692b53a5c1f4ad6c996539ceb711b799c25d986539b69f226529a673a0a8b86c94b495b52915a5392a872ce3e719dedf)
(b 146
(k 0x13d8fbec7b27cf13d437c931ec255c29f0a749816d2ae13954b338f9e677c14c538c3452a1b299c7cc54b9c65c8cb4f9db01)
(b 156
(k 0x7bb7e2678a3ed90d97b9e674c3c366568f9ee5394a6993f01)
(b 136
(k 0xf751b64d53b4d3117789daf538c1dadd5b92e6a93f01)
(b 171
(k 0x1d2953ec8fc4cd90cb4f96e539aa6cc044a5ce202b9324f7294d744e820b96fa9ce927c4f972748f6899ae52a563f05)
(k 0xed4d9a3013bcbb3a4e337cf1133404b7305b212b0f6f93e8290134cf13dd0f27ce937d671f))))))))
(b 203
(b 109
(b 143
(k 0xf940c1f2e35b9aab32ec850692aa6693b3c4be2682af6a9a3e7bbcc2450a2c8d62e8e24d92ac7)
(k 0x12f4150f14ac739408567bdc776a8e22970570a9ca340c22ee17c847acccf82a0281aec479e23e9ba7d91f45cfb4bd0f70a0695))
(b 123
(k 0x122a51c4ad26c40d5ad933463b2c40d4a6c95a7d0dd7b9f2828f181946a719632e028f9e631e1e709ba136b331cf382a0695)
(b 130
(b 181
(k 0x54b64cb31cab28c68a549b2ec11f23639a26aa6669a441f6a36c9a27d)
(b 182
(k 0x10f5f46749c2edc26399689be41b5664a98f1f)
(b 187
(k 0x1f2874fd8eed32c1a28f7c9be73a54d3)
(k 0x1497690633be4ef4a4f519614993bb43cdaad336e3673c041d74140527315da6c9a68f9be23ca3254c732df3170c7809966ca3e6d863bb4f54cca77c9bf13))))
(b 158
(k 0x20663c3d1744d050f342869c3c7d63abcdd0d581a2662a2e3ea5e1b6a5204791f4f924d5a6eb64152c781a2e82aec36d058da467aa2e7ca2618ae187a0695)
(b 102
(b 125
(k 0x2370307b6c9db013cccf23689be505)
(b 101
(k 0x52df71b45cf94151340cdd14e3e4cf47d4a5c95acd05c9ec57409ca9b)
(k 0xd94dc0cb3206659663e95e1d4a932c792e4b5274b31aaaf3447da59e685374174a36c95e67ab447c3e6366c9e285a5a2647cf956a0a3ed056e878b6606a7)))
(k 0xfa9b36469063aa5033e53656956598e14c9a6bb37482a02709b6739c68994a16a52b8ce17c9ba95))))))
(b 167
(b 201
(b 123
(k 0x1367bab52f3e50508d28b1c82a5503)
(k 0x1870d5451321ad722e86bdc7cc144d9be8284d95acd30cbb86a060c3a5c36ae811c44da1a4aa06e52265e9f25d9be818ad2ecaf1c4f729d0386b6426f5b86a068298e12e70a147128cc331e970f))
(b 187
(k 0x19aadc34c328c2b73f86a4a4366e4aab4b713f61a0b0310d829eec7)
(k 0x12d414246f7569ba8b92a63891d1d052dc9b39607372468d9f6a89363e5ee579af2f20a6c84352e5dd2cb328ccf3752f3d5056a8289370d2058e7da0618f534154b4bce140d6f25)))
(b 155
(b 181
(k 0x11b45d0d26d2d4950f34d29344f10fb78a4aa6aae9f97a6fa2e539a694c7ce7)
(b 187
(k 0x52ce96da6ca30df6d8f2aaa8293a1a75851cfdf274ab4c5)
(b 186
(k 0x36cad47cbb7da2e38cdd3f3a44dd5a9499e6a8d75d9d3271a25b9467b91f6da5215af928d4b2f)
(k 0x1333e47ca9697a729b9f662c5cdf04baee4e9ca7e10b3f2ee5f133a433e4a97899b75e66d899be51f36d293cccf939d22ed4f33c799b7370a56d98a67a3f2f0a34b9766ea96408e24d94f333a5f71b))))
(b 143
(b 176
(k 0x31b3946cf743d3f4b503097799a24e9365596e2aea5b8d5d3561e81c9c6887badd8ea3a5e5d9f63edd32524eada5e799f66a88fcbc9b63889d24bd5d86aaacb73460627c2948789a369526dd333)
(b 194
(k 0x4be4e7da1ab312980b3d0f21e68c0ce905aa4d3e27d0e86854b9c9b2751f5e90d52b1c74a02a59de8792947e669a8e73dca512a4e92f1f35e6e13ee740ca53be5ef3)
(k 0x45c94a72878d30d3dd0311775834ccc599d70f3ecf78fbc4869e621b254dcb727d8e748c73a4bb434cf93847e6687dbd3f4960705)))
(b 125
(k 0x21af94149146c2970555e8e48a6e55c9481a0a679e280a2686b94479be81a266789bbed3347df26983da4e6ba1a91d2d1f40c2757a5c8bd8fcde0af3)
(b 119
(k 0x12af91f270a666299ed124419f377db94a593e638a8a6e69c6e5e74bcc4fa5e7c9d20e99fbe50568c9437d8e999f67cac609f699e2c73866e07ca5eba69a5448dcee927e970f)
(k 0x82c0cb749447d053a99e7ca36f7082b3d2e7c92a74b443ed29869a681869b749540ce982bcc1666ec150da3986819272ac8146c157058fa37037091b24a93c35334052f44da33f)))))))),
(b 89
(b 111
(b 179
(k 0x4ca3e9f29cad1364297a4cb44913945c9ee23d7a6b9d6c32821e70737e3e8290a4ccdb8b8a2c7d3944c6da3f1b48602dd)
(b 155
(k 0x37495a66971a4e529c4baf49904990adc3dca5809de4ac798f9b6294f37ca7c25d4a5e9ea5c9f2df)
(k 0x34cdf2acd14fcf94acb705ea6638a6cad68a0e7b9e6329ba6192272c2c6f9ba5e92e9598e5b9f2489cb15)))
(b 146
(b 179
(k 0x877ca03134f4809864295a83c6c41ce25690a6f93e10a87265871f)
(b 109
(k 0x998e26194ed932cf710b32cd991a228988529e42f3)
(k 0x1c532690696c9f285a6c792d45695621d4e29cb552c341e685498996c9cadf05b539ca54a3e5695e15a6fc7cf9405b21017ec6d3d4d49f97e4295e1764286c7da2294af2b50297)))
(b 141
(b 125
(k 0x4ac9720465a1a3da44df)
(b 160
(k 0x39cf927cd32dd0d37c3ce2632a468d9ca8690d48852994f75bc543cd3e688ca8697a6f833a94a15b852af50d2dd230b)
(k 0x5060aa932ca127c0f5ca4896e2468fbce16409a24dc0c1398aadda67c9be8fbd4af)))
(b 136
(k 0x16ed92b49f1f2f530ca73743cdfe46cd36890a489865b9ca7c9c2e31b28d09b6e9c2bb)
(b 156
(k 0x56974912dc810715395a508973fd4a6f93ebf1076e9028a9e65b9229098660b8c558df27c90adcbd6c90248c0c9993e61922364ff204f94b9bebb)
(b 91
(k 0x39cff37cf54150d29c8d485031fe909e24b9966cbac16ee38a9b2569a253a06658cb5d9c2f9)
(k 0x16ed740d012727cbd4bf0ad8693e9c9ea80b8c43a067197e4b9ff1f3747f922569b2869362b48d2fd6e19aff0ff66afcf540c29cff25d7e339ead932ce2eb)))))))
(b 113
(b 91
(k 0x3b4d522a9f9da712ec2fd5a428e2799466890eff1ba898f75c9c26286b5286aa74cf2ec8543b7c3b54a4990e8191ab7)
(b 81
(b 94
(k 0x1a6d93fc096ab2ddb67f9f2ed1e6d5344344d94b9be868a5559a6cf)
(k 0x774c9829728cb52e49f27434de6769fe5b986689468519e369824f8ed164f33fcbf242cf3ba4c6d9da6a99e5193625cff26dd60553b92c5933d4a83))
(b 111
(k 0x17a691b49b344ff35c0ff35a4d7254a14c1)
(b 86
(k 0xf33fd864e8d49710d799fead07746adc4b9324f994d106d4b90e868725ba6c2e8ca2a95627cb71550e85)
(k 0x25d6e79a1416ec37691a8707ba153e4d9323cc6937d0e3991a174731b52ecf0cf2e8d21b49727d063980d5b2bd46837daaf3344b725d0ac5)))))
(b 125
(b 91
(k 0x10ea113356922ff28c2a4ce489323b9ec4c942df0f957982508b23b9526783caa5ba0917395c7933cf97583295d0e97)
(b 111
(k 0x1014daa49d25c5492e4c9825c8da429e44ad3e72a1a488627fa0c1b29f348c27f90a608209ecff27c61214da8f)
(b 141
(k 0xca8d23ca125c195522a8f68692e7595e74a6c222874acca5c834a1cb972a643a5968788a9252e76a56216cb1bc792b57a91)
(b 136
(k 0x42a749711e418f69b2bcad17a8186a8aa448d)
(b 146
(k 0x4ca5c691b4772c47b2ac21daa2ca7c22287264ff4f8354578fa028738cb92a9d69b)
(k 0x2a52f010874e92e489531f45c234855493a21a7cb8522106d9394852e81dcca56a648d186851fe6ca6c61a44f2db))))))
(b 77
(b 155
(b 109
(k 0x101314f936c44de661c0c0d4c22071f405aa4c90f38a560ef133f5e6cf0a54187cb550b4851e4690f4ad033cd32a3)
(k 0x264352f45930ca3206749ea6aa665e9d667946ad3741a87eb6cf9314d5749469b))
(b 143
(k 0x265d2f30bd6a90291294cf2ac3c99e9b0819dd324e8549946d4d91a0e747d7aa9434b5489025c95ec709133de69f)
(k 0x19e9f31c913348d13e40922d5394102d3639466d832cac8d26448ce2629b6912ac235524891ea35e82ad028528c4d60e88a7630e4e1caa51549190a6c2373f5296251b1e1aed)))
(b 119
(b 109
(k 0x1368736cc72341dd9e368e26ca3c653140d58e8303ba1d9e638cb38c8d35465799fe79)
(b 141
(k 0x42c2d1b43c71b7c550f36a9b68b92214b1b44dc697)
(b 93
(k 0x3e50267a7a6f97ad53446a98a6dba4ff)
(k 0x1024904bb6622097265b2489c5d2559a28d18436c39908f2628db234364ff7598a71355d267a6c3c936308353cc61468ca439222a8da19e7920c0ba090d5b28d3886a8e502ad))))
(b 143
(b 141
(k 0x9f1c426c0d30875aa49f38d2c185324d8da4f96e2147148c2c194719b90a3cd3e408712f49f4d96e5d0b12a4a5429223096e1ee794f94212265204712153639)
(k 0x3add24e9428d2ac99184cf05d1259e909d6749229b0ef23d52488759aa8f4093611f759ea8ba06a92acf21c4ff67a1447dce6aa1a7a9c67c83caac850bad515444dc67cbcd9e9f))
(b 155
(b 109
(k 0x3cc6d1941472b3696e468c24c8388daa3478129c465234b70fd4d9aea33c9448da3e7aa468b94247a060eea51ec8725ca17c849b3cf33e48f234db5a84d9e71f314db3e44c88238a8c8d354f25d)
(b 105
(k 0x2dc591ecff080ccd9edd3e40a3809be7a7fc0c819b6e91ba4c8aa0f27cbadd24388fad4b928cad374a53e4874b88f20c875b974248f28189736ced3e4cf3fcba174eb0b76da64e2195333fd0239)
(k 0x388f2990df79a66810519e5320c502479743a55205a711245915a811b4720db54ba49728446cf27c9bead2e9468d)))
(b 65
(k 0x2343e5aa2c88db6ce10e6067f96e97875adcff6ea6c19656489be14ad511eab868c37f8629b6dd5b94685)
(k 0x31c8d204a321e52a1a51a14ff2acb721a388729b886b95110e4d5121409fe72c052e91890a94a35e890b0d113756e9b)))))))))⟩⟩,
⟨⟨(b 147
(b 179
(b 94
(k 0x771fcb725c2f8fea124d0110342a9447dce8187cc34f146cef224ce3f99ead0ee498fea7)
(b 84
(k 0x23ef94a52333a84dd29cbd07d509264e94e9908fad5f277a024061aa5)
(b 89
(k 0x2c5c69919c7f35c1fcce6b98aa125c9311f3d8ce498f273ab448d0a8095a38e366b9f2a5)
(k 0x23ea11624e9466d29c93094a8c9d499ae7c8f633cf947d4ac12d414b0d7199e3f97a2c47f3ec6b47cb54b42d61a7ca5a8539cceaf))))
(b 185
(b 89
(k 0x519bccf096b8d9e739f27ea5c9307b21ca54ba72589270d14a69a028f926bd069a65c64990e5e8ad4acaa284eab7)
(b 79
(k 0x2949d2b4a30935295a9d9470d0934293a56ba4bd)
(k 0x2961a748f6551a48912e44833a24a525d2947cc52aabcbd1d41fcf667a1a33880c0d0d359ce8f81d5d2852247f49a1c4489a868d21d27539c511a489304cf498c277)))
(b 197
(k 0x1f56e10f015e9d2d33050d01dcafa7b8e1a8090ee712d4ba02cf0d74cc773a49da484eba4972dd6610a3bba4971f47b1654a2bd0d3d4b72933356cfb4383ecb48725ca31fd012757af9)
(b 203
(k 0x1bb1f404e32dc4c60299b9cbd0e73e91e438264ce43862218e62a9f56e11e7d5e91278982f9)
(k 0x33c8f94e4bbc50d09786912e71ecbd132538a521cb5748f63e97a7d946f918a73a1a6787dba489434b77c9a737)))))
(b 141
(b 119
(b 67
(k 0x870ce3991e19ce743ab4b920c3fe768ca569109130a5676a5c4360e959324c4d33e50b7185b1b5760e6f123eff34d0b33a744c8ce64833a650e7a8e93fd727f)
(k 0x1fe3d184871b43927c890bb7c9a673839bacb921ca50eb5448e6127dfe351624e8fe13241448f9214614ba040d68719ca226871a5c671fcc291))
(b 112
(b 179
(k 0xdb4341bd223da8ccf1f2439724893e75a032b0731a92e5693a3b922122772e4cf1f)
(k 0x236e319ccf2e4872446f23c15dbe4790e86c5410a6d7989a5184b9f4872a972286e333cdf1bc6f912d348c2c37d02448aa479a60835ea3d3f2845137c8934d22ed))
(b 196
(b 84
(k 0x3e42d6562e9be438e69f1fd152ec16ae97f9f2399be9d25cd31be3d9267f8620c4df1350ea1)
(k 0xf90a1244df276565c844a1cb97fa050b27c264f9108da5a9ea06773af47f144a12d52216aff3e4cf073969cf0b4f82b616958850e8f0ad43922679726f82e6672b789a669))
(b 189
(k 0x891fd3d434bd25c910f15c92e3697a48a7442cfa4b9225ca3239d7a1222120512ad0ee7c9ce959e28097211ead1dddab7095bc4b63b99e989122ea7e9f)
(b 203
(b 84
(k 0x266e307b7e96e49a849125cb512e7f9be5ea745b9f2809227f8ea9f)
(k 0x6748a84e725c9d1ce4e92eb9073ab4820fab72a8ba348962889a4b9be870e7999fe4b8bd1ece73fd22404e724cb14382696c1ed22511d4145464b9224e9553e8f))
(k 0x7cc54e70872a93e4896e5ec2c244aa5b90eed))))))
(b 159
(b 158
(k 0x14921d29090c35b67ca9493021a875794b779b9263e6571f)
(b 176
(k 0x48c2d2b04195875244973ae23331fa529214d4fd6bc34484eb88a3ee9)
(k 0x296360775663f0b4fa323d8126a590b8e1a7ab3d173a474b4c445b636e56859a613395bf50f0e987c2e3ef10af4461a96a2e7a9fa959aeed)))
(b 163
k0
(b 157
(b 123
(k 0x7775bb4f335cdb3bd1f37c1de224793e60c2c16adb3ae566b83386c9f16533264b51fca38f95aff)
(b 117
(k 0x22502f14448f3bcdf22e7ec544054a5cbb43e8aa8f9825cc2cd711b47880b14eb438da60972ff)
(b 93
(k 0x53af4cf156539d290bc480bb5151d22a93a5197b0b0a7629e67ab7c405b6479e6919d67e84e9fadb9589d6ba2e0cea3a948f274b128cdf29cb5035274a72aee6589de3eff)
(k 0x36d0b3acab3cc0ea9d5289cbacf137e3eff11f35d3a1fee334de6809de889625901d9046d7f83e8eaff42d4a349de0ff1d4b6a55c875bfdaea3))))
(b 117
(b 179
(b 83
(k 0xf9294739f29cb5c409731f24425a7b295f239c87758598f9732b)
(k 0x9ad73bc5520675cacf90f96ba023e5297782eb04598fdbc23dc66f926959d6244872e4937788699c8321c6b3adaf552728095e8b89cb5cc14052d7c8b123e3e5b))
(b 158
(k 0x77ae4bd24c2e61a7ca9424d731f)
(k 0x12b3acc133d1b3b4f90b0b9dae57a3e7589fceccf1d56f29ca547d152a9270d04b50e41b5df28aa160ce8f2741af0d14a069ea1c9373af41ae878682aabc7547d437c9d6e9)))
(b 99
(k 0x732c4b937c47a666fa3e75aace925c35d2b09cf54ecaa74a8425c529d9d2af12e7ca420ab3b3e5da12b3ed75216f9d2134753a5fea5)
(b 93
(b 112
(k 0x13f769828ac34bd3a43b61a81a167c93adf1de8f96a3aa1a434f947d17404ef0d43e53a80a3e75ada06ff)
(k 0x1fef32f45f08fbfd26869d2a723cb50936f9da3d9d21ae94a1ceb0efa191e6bd6c1bf5b33c7dfeab25c1beb9409d65e92b2f4eb3b8272677faecb94f50d3b50b3a5ae9d))
(k 0x55c84df0fe7194a3a8f977852cf4af2acb91b63e81bfc16ae77f8a72941d71f3b9ae43bfdd259))))))))),
(b 143
(b 108
(b 95
(k 0x811dc693454d4e5051fcb507f3b8ce5a90ea5)
(k 0x87aec7135455244811f294a725a94b0d1e64d9ca3a868c0d0a1e7051d4d14685a8e6571b4a548ba41dd0a4c90e4894a4d8f924c7f21c3f34af4414ea3c926959365794a9f))
(b 112
(b 90
(k 0x11b11b48a2ab74652b11c7b2f4b54146a9267496a80973310faf933c0496aa173104199b3cb53b9724150b46d3d2d4ce89)
(k 0x2147d2f50d2dc3493e7ca3649942408a13e51b44819cfaa11ac7312d314349f3e522e313608e3baa4851cc9e8ce3ba451286b3c244f64f8f302a9dd5233caca121c9344a1ed5))
(b 110
(k 0x81989dda64f4e457039d022b54895a24ee8696e7b02bca5ce1f9a6112d342d1b3ba1c21d0248939204e747d0545d3616ed346d053b9de67085bd4ee4089c9dc813bd2293)
(b 114
(b 84
(k 0x959c4870e3798ea8920671a668099e4ad0b1948938a642ea56329ca68a6c15cfa348e20e681448f27596a8d)
(b 76
(k 0x1a4812dc7d2149f2327496e912d41a4f63c93e3e96a9b)
(k 0xf2992347d2249b2046327c4f0794c9122e522408ae0f968b9d1f469cc39cde2789b2f4b72ba1c2033147da634d1f45cb57885ac7ccf1e60a7c81fd0479162a0a2f3155452cf2828ae34ca5ce7b)))
(b 109
(k 0x3e9dc3b936872dcb5244b916e8585bc2c4d7783cb4d031748933c7339cee3953693)
(k 0x74a1c102e73e8ce1546f1d47d22463414ee57ac4790d20d569c650d2f53912b69a2468abd0e3e8871dc7938cbd15c344d293589223f8935aa6cb7))))))
(b 125
(b 203
(b 102
(k 0xd51cd2d1ecc911c40ae5050df3aa7420e8126daa889227993a77)
(k 0x102f1214a324434d3243867465011dcb94d9ec9d0156669b2b50e3c8e648877549720ced34ea24bd0874d9422383fa1c8ba72a111748936a93383fa649b3b8e52445528c852253adf))
(b 171
(k 0xe9232456229989777b9ccf34c810e7749123f952073a5be53133d0b4babc4ba168a89d25ca92869705)
(b 187
(k 0x23edf46cd32670550c7c84eabc51c7cef1ddbf3f1231512e509521fc774d90a5ca020c27f04531a34972153a518af1d4040dae3edf3191515215234b06526c6111475a5a0a4b8ee519df0b)
(b 163
(k 0x1113c51b3bc446964452e778f6222a92b4ef27512e714b8fb7c3f92e4e922889124667e1326926c9128e2b05)
(k 0x274d240b9cf120a10514d2cee5687e778509d4a926c9d02a99d425493b4748947151ce28e163e50b88a2a39cb12a4052994390a44a747f07573a16649aa974555f1d)))))
(b 119
(b 102
(b 146
(k 0xa5bdd2d0512e90e399aa354f3244fa771bcf1)
(b 153
(k 0x11b73bccf11129ba727c9023cc748fa622ea2a828de7c82053b332e5e32b)
(k 0x12b37c3c5723ec74771bc4ddd23e9e27f10f868514c4391f51d7ca167ba2a378435a294a3f3f52d31454262773e8f237cadcee3)))
(b 108
(k 0x48ba4df21c69a249f1be112d34349f3e4df8e9d437e962e8de44a6e8d9a68aa167cb8c2463aa590206744b4c6f3c656d51d2788528ce893a555315a68588119cd5475be7f)
(b 112
(k 0x1aa6b19c9f2644721c6f0916f9fc3e86f9f2d519c244facf3996a438de23adf1bc1f62a0d2299de5680b4cd13e4fe89)
(k 0x19c6f2240eee31e46f34c7d548f139cd33a4df4386999c6f1f44b2e4fe990ce3c8fe1ead337cd533c33da63e8968c9eb2b43a6c33833c74cf1dd0e5c96a4da1e9f))))
(b 185
(b 89
(b 195
(k 0x95cf44c83aa4c67509634f9dc5b9325193d4b97ad113951da64f97a47c9f4d491505bea5)
(b 171
(k 0x19f4b0b3b4dc682a56acadc3bd2b295c6139529cc9f67a0733)
(k 0x3bc3bdbe99a6a910df7aa6688adc9b13388a2e7a8d35ba52f70df7a86fbd68e4f6221c6931d6661eb434cd297bcac9e932549364b94638d414a50333c2659e891ce979997ad1)))
(b 83
(k 0x1dd22a1274ef28cad2dc47dbe4b926415a678c3c8f9a6498de78c7448dc68b9ea45e569487ab4cf15ba1ef7099ab5324292e5a92254812ead999ed46d1)
(k 0x68b3c1a6666f9ce3b8fe4da0a7b9bc375ea67bc422a79a4d2d7aa9e10a91bcd1547d2b7184f54a912a49f67877294cf2a63ad3)))
(b 89
(b 112
(k 0x2d4ce891394488e2b926b756415d2e9c96a0828eccc854f49ea4512cf20af90b73fa6a6a848ccc44922509f33933a1a38cf533cd5474913752613348d1d073951d504d545e3edf)
(b 105
(k 0x7f438ce452aa2232cac53511739be3b86fd3539339265ab94dd)
(k 0xa125c9339cf907e439265a91267962ef0e5499521c5324690a3f8655185aa4ca9489a4112292dd527c9266f9726a8fe5a9664881cf291ec9e15a64244b74c8fe6735448a4d4277)))
(k 0x26c0f172aa4d24fd4a509e64893613af32ccb71e648a95a74b1e64e95a1228e9e669ab477274d258838b3c9119d4a9311d4e83f974ee7a8b94d99e0cf2e8ce772454ab5))))))⟩,
⟨(b 204
(b 154
(k 0x399aa9d36c4b23c339b67d32cd90a14d96e579565387d3655a810a770a424e9da22e9b27596b31b20d2d52b44fa1a8cb651e8a88ba3d2b20d153e94ea3)
(b 178
(k 0x88b6477bfd39484cb19e7f9da5fabc52dda9097ef70a5c952b999da819498ba72186ed90e14709da90ada659d27f876a8cbf7b8835e98b43)
(b 160
(k 0x40c34639366591e518c92ea64c354da499cff12343d339590343da288a6443eda524d5384cb2d4979590b40da2b30a9689366593a57a22bd1928d876cfc88b2c8f86a1690885d0ced32e46f7)
(b 142
(k 0xd50d1436daa492e4c9aa813a412b8ca6daa5b9d268acc9f0af3b5364b876a3cff1f5425693ec7099a327d27db2769fe40cad39cff689dea3)
(k 0xa1b690e56952118e613e973b823e9297354f53fd394e8a74848f2bc3e94e5191f6d3fd06c5)))))
(b 212
(b 179
(k 0x1da872f489b1eb0992a32fc35e265fbac76b1444c9f5198e4da467584db0d237697e671a2e3)
(b 197
(k 0x87c34e93acb712b8c889b14e3435e688a1ed52f41e7492dcab29c9f2f5aec310d6ba6a71a2262b842cdae8c98a899fa7197ad1)
(b 134
(k 0x11110c6723c5b21cd10ce4e90e5993ed7)
(b 98
(b 167
(k 0x6ba9686a2264b54b72f4cd08cb0daead12b89a2a87a1ac7)
(k 0x852b4c70b7719ae7597a7d3a463a4a758b74d47731451a56488e13ad6e8c99d113e86bacceb31444da275a4a519c2673ac2c22667719ae455d65e98aaf))
(b 89
(k 0x222e1464315498b84fcacef35e323f622d90ce9a9fa629c66bc5488892b44f3224c72672b85a3210ea4c5d0d44d1918a409e7116cd8c97a1692a1a0a34f9aad98ca4e15ad93562a102d98898f3f)
(k 0x232d71d4d14ad1504fb14eb264e29395a26cd751843ab502d908ccacee40a1a779ae88a9c3aa1e68842d2ce92b55e9593e2329d946852b44ce2691a1a9f445b2455194454e5d))))))
(b 208
(b 132
(k 0xf708f10d6653b8cd932d1911ec9136599fa8704ec850e7496e489023e8ee2cb2132d2eeb)
(b 108
(k 0x1aab328c6704db2cd1599b65191ee30b317c6eb0a1a5350d44ce6d71da90a068892b484ed244f138946eb096ba92ea6876a5d4d3c6b2c5)
(k 0x1c6c3364cb1d44b3b4d512e46a0653875c45aa86a047f2226a9f686a66799ae749c2b31033b533a699ca6a463cd1148d92439335151b6b91912e6cc44b775b9c226977192144d0e21daedb)))
(b 220
(b 192
(k 0x115365132f52135ced1b281a2a90a569b9ae4848f35ca77688727cc7315aa3f87d266b19e27ea76d931d2151a0cc1)
(b 186
(k 0x88b24e74cd2123caf3044cdb28a9966aa860ad34cfd3776992204db19c833ce42d7)
(b 194
(k 0x95a4265bcce91da95c44196b73664e74d0ca197a6292e3b9ee1e66aa0cfb6487da3d2130ce132daf59)
(b 197
(k 0x49d96ed4dd0333c26695a0506598ce5aa1e55b54a3)
(k 0x1db113bce94dc3668a8aa861477dd667e18eed40ccf65a6e60c9c275117695a5198e6da8e9d9de79cac0a341a7cad6ca561117db651540e7e09f959ae88b544db3d966d98333)))))
(b 198
(b 160
(k 0x75aa43264a33adaa696675b9c830f78693e75afcdb)
(b 166
(k 0x1464b504cf1524793e2d99c50552439aa518eee705b9fe674dafc3b6c25f87fbb4bf464ce88a069d)
(k 0x8ca745043e9024399e83ac86ca1db65ac4c772fc26c9d43a9aa08b35f8eebcbf4e709b6393e21d7e59ad2142675e4ff0ff519da4d93e8f738eec9)))
(b 194
(b 228
(k 0xed62a0c959065892e5f9ee3b833a1ca32fc971dec2c90a347851a3cff41a42978fe3b9b64eb5c6b9b61eca33143469ab19fe9099d06648ee5a92f13)
(k 0x2f2e335d130c95fa1a3e9ff6145c4adc6629ae7ea274d0d7739c6a79064e9b6495fa36e2741226bc9c65ea2e1ee5fd16c27e843afcbd39cd744e8343))
(b 192
(k 0x354c521c3fd46a2b5c7aa821368f2a4ceeb1fcbd03ddfaa9a0a8a535aedb02f54643d8537a28a6a34d506751d15aeae92b75b9c5b48775a8a599fabf)
(b 190
(b 228
(k 0x25c1277692c8f35cf530521b096a2666b9fe67314e3a6a747b3244cceb4651e1aa3490a8f27e5697a424398a1da8f4ac5bb2cd13fe8a24eed4cd213bcaf3468283)
(k 0x99b1e829b9da97a43614acb50eb356674d28a5490e4b9331f4ffa6a4260b6d79))
(k 0x21ce325c8f1cc7b20c77274b09668cb5cdb314fd))))))))),
⟨(b 167
(b 112
(b 83
(b 93
(b 186
(k 0x4844fe068e9494a6435f4942771d9ea167ea4a52643514144e68a9da9f11)
(k 0x298f13542b9e972244539a9fb411455c8ee8d90e28b6c78a4295b149191d4452b9e88893e6a948a2ca5352a49ad4642eb))
(k 0x8ec84b33ecb740c91444dd28c4452295))
(b 213
(b 101
(k 0x1547257a14e5114b91dcc728c288de479967fa42629d691)
(k 0xd22a31d1c5225b946c7164059448e642478ba096872e51b1748f34ab41955e6ea96858ba1fcab2446f28ccb23cd2668dd23c9128ca260a1410269569562a8ba2c8da2ac552055f4296ea7))
(b 99
k0
(b 70
(k 0xad2ac354e28e8ca0cb21394390cad529d5a892dca31214398e389469512196a7278a7aa8a0aa4a360f1a1cd5b67ead223cf11a58a5b885cf535097394a443d15d685)
(k 0x569aa95a2456a54449fe852dca306ca9d5a5b98e518ad28d2a1279ea527e96f4126adb13593a1688a429496f0d3150b6f)))))
(b 119
(b 94
(k 0x4849508ea74ea479224a88ea54d52448f5598a6c8ca8505b4eb1c515e29ca767f89db64ff4ac6524642ad)
(k 0xb3016d3b1d59a52c9048c84aab92b4c504aa5d1ebd1e204b9c96c794e91a23a952b4d508ecd49e5cc852e48ca94d52b544770854b93d1eeb))
(b 189
(k 0xba85224c11b4712049105ba5592a12344498e4698a5eaa423e423c91a4885ba568723c913952a5eaac1a61a95a6a2729ea1d1e0d248baca2a5275a4a89a9e872f5352a642ad)
(b 182
(k 0x18b492f5295050d42c63946599565395b27)
(k 0x10ea928c8d2acbd16e43a54146690c4952b5721232da4c972a5d636829d3a5596e85142c714e349aa37ab50e1214e92ea72aca928450b1cee1213169289a1cb3324a32f51f2b)))))
(b 179
(b 132
(k 0x10edd4acaf27d053443ad5a8f843bad3e6692aa5)
(b 146
(k 0x23e951465493e56b744295a4f92aeb09f2a495758f729)
(b 111
(k 0x63822891858f6a54f98275073478f6509063f9726d87b2454a2b9f448a8277a525ca3a4a54a68a5424dde40942a7)
(k 0x2469d25cd1244a92847b053539224aa94284ad4a95e6393a488ad29d4a7f0958d95a25264dd4a5539426392210b4eb1ca54843254252a5477a3e95a7c0a8a953e532568fc8d0a68a9ceb1d))))
(b 155
(b 117
(b 197
(k 0x793ea5c9f2a48d23c930ae1c95e13a853491a5ba1c89087349469c912a5)
(k 0x52a9c6905ca235d294fa9c95e548b92954f310c99491e1ca77a3e7d23d0e29e7d52c6c5c93e438cf28d034a4d2075c4526bf1fd0309f8fca4fb2b))
(b 109
(b 112
(k 0x2140665d5b8a6753ccc31a4108fa8590627a8f34a8c89)
(k 0x12f1111d5b99e1f46951b746792b33cee2dd1e3488f42c851e546eb2bc2de424683ba163aa791e07147adc8529c7d8195e093888ee8530c65678d287))
(k 0xa7a32a315251885afc6928d4a4ea1440e625b946959e2272adc7503375290a6a528d0aa7)))
(b 185
(k 0x85055c5342a95ba99a427531cc140d2932c4f9d68d0b360afc0ea9f8ea56999a263a0a1a2dd4ad2a14a956094ea302152e5cb454e13e4393c9323cb90f342922a928dd6cf)
(b 143
(k 0x8d54926d527c25cc93edaa99bc4ef0c12a652152892cc6927c4c6728fa9414d4a55926598a54fcadaa5cc1412ef32e5aa3f91e35542499665b821d0a88b54953f4bd55872a1cb32dd3e2554b1b)
(b 170
(b 203
(k 0x1d48e8ca24234a9487242eb57b54c740ccf28c1d6856a992998a311f529d6d54ccb79093e829a2a7043ab4a58ea3e7599e294eb27d4695)
(k 0x325aa6392a6783a95efb2053330c3f99ed128cc94154f3f0fb474d14a9aa21415248bad2d528fe60992d5345125b843a8ed51ba75adb1d28cb710ed14154f21))
(b 182
(k 0x4a4375266095f3f0224938fb55832b14152a520345ba5b49a9d9f21324bd)
(k 0x8fcfd5e8724c9537424d0e5193e48834a4c7b23cb955966256973f410a97254ae4fa1cc52e55e07e93ce69723e2b83444e510f4ab4a82e3f4fe6099a61a1c10e557795625c7d6890260a4d4f21)))))))),
(b 166
(b 176
(b 108
(k 0x51b5d1f24e8993387b5447ecae340c466b28fbd4525b257a42819eb11)
(b 92
(k 0x15e33a6c852444bab440a9c3651f888da0e28f5ba7c6a81f13c814684dd64ef33aa42f3338591927cb75251f6ca42a3)
(k 0x234ee81946a09cc6aa3e3b99cf51392b49ca8cab3381cd3e55de4ee1fefb45dce54a3c364fb45dce15ec748503444ee97)))
(b 192
(k 0x1265bc2c972e44b9525c82e61ebb354a32dd06f1033aee968aaba8194e7bb9c8894613656d045cb54b77b87106727d0649a3ea34461623c5bab251a4cd72f4a97aa06d9)
(b 196
(b 179
(k 0x7999d3a519364092e77aed330ad54df648e665192283b3c659dee3)
(k 0x5ac84bb11551df683a1ecf1aa83a22879c69cb9c21e837da46479264ebc421f2367a227996f0b088c2d33679116a93a9b9d25d9e615a932743bd264ec45ead9))
(k 0xf513a7a99f0b0af74bfd112826ca46879c68ab6c074b664b5985a264ba42a49b65c9feef3c487a568394e7fa72e7))))
(b 130
(b 176
(k 0x16147ce6a9224d72bc9b0a963a0c7f117519c68f84e616a3338fe41a3c1b51e659227f93653875364ff29c7ace50a38d06448fe9d)
(k 0x9b49c5cd31dcf72bc899fe3f946db1614e8ee41b8c8f35c5998a71824c9d6ca8cc720ccb8fbd42c4f24e91e3dd466d88aa3c9340e2e04ebfd76c72cd3738d03364a724c819aa539fe63a8e3ee7))
(b 154
(b 176
(k 0x19c8327c992b4711dcb3136628ff05111d3e4d8fed9385466a95e409568f29c6c94e1eb193549f959fe5586c99ca336cff47e2ea114e4f8fe469ea6a8a6b2ce1599b2033d353ed929d469d)
(b 164
(k 0x434db79a2ea11e46593a8a9ee83a2eb3069869fe3ca2a0ce4ec35193fd76a3)
(k 0x10d59c6d17304a31427981a61a8f8f23f99c13f0b77a0c855193ad936c1b6995da2686a3e132db28cef47cf7719baff)))
(b 142
(b 164
(k 0x2b4f940c9b27c4d98e68976b329c8a9ee7f9a253976a3)
(b 176
(k 0x7bb54a31113ba3686a327b8ce909de7494e6c947490675891e7787e2b88e31cd5364ef390b33b946222f72cca732cff71a06136812cc992b4912bccf2d)
(k 0x1618ba5a59bc449a26014d2d493ce367720c9365946265fee31feef)))
(b 190
(b 160
(k 0x4453367a6c9d172408ce419467c866b3d6a6d8d131ccf42e7269a643a5fedd13a339966991e2d4d3498f6b3)
(k 0x47c8131cb30bb8bb6ccf4b4d327247846b649123c894e8f628d063fa2e4446d36c7f234b34b99e69b140f76ac7dbe8b99e0d99bd8517265494e49cb3db665ae43658a7998e819668699e93))
(b 160
(b 82
(k 0xf94793b4924c9747ca73bca30815895e4e8ce679b6519de29cb52c49d28e3e9909d6393e6d94653a4673a3e77bdcdd)
(b 214
(k 0x11532c18f1128e16272c78ab4ce73bcff222859fe77a726dc6c7fa3690a1610649b3d6b0d)
(b 194
k0
(b 157
k0
(b 238
(k 0x43cfb3fd031f68587fc9cfb4b61e25d394b62291be4739721ce995252d1b52e33814c1533cb56a41c34ef)
(k 0x3e42be1e859de671217ca46b33fd0d0b550a3e4e9a6f712d8aa426f9fe738545329720e1aa49de43))))))
(b 136
(b 82
(k 0xa36cbbc9d11749922478af4ebc41524eb65aa63a0656966f9)
(k 0x435173bcf921b490936e9ee5093b1f08150906498dd8b92e45dde4308337e2e8683ba5c2b7c9a76d21a2349337d0d3c45d9aa51956323d4f13bc8333849bd4f15986f976ef3d5bb3d))
(b 176
k0
(b 124
(k 0x4e8fe1aaf131cefb699f1f4348b86db9cd50db7893a33a8e3e8199e869de73)
(k 0x13756cc7525193747796a6f9a6cf0a337cff8b92e5a9e2699de265393d4b53dcb33c49767cf440d660389a53ed93fca7518709deb125c7737d9e73))))))))))⟩⟩⟩⟩,
⟨⟨⟨(b 196
(b 101
(b 76
(b 158
(k 0x7749b1cc12e487)
(b 122
(k 0x1294f4e3)
(b 203
(k 0x3467ae32e4e735c874b43750e3b94a758f21dc8730479498ac739f2a291ebd)
(k 0xff452850541c5ba8a74a66839e44991e388fe38cd75090e35cb921cae414eb434f3391a2749373ad2940e462a73f83c2c3a66e93a5a77a66f9))))
(b 94
(k 0x27dbabf1dcf91fc5729cdf0eb958ae7c9becf29703)
(b 112
(k 0x1f48f054931ac358e26797e3b0b635b04b904b9457e258ea2d96a77)
(k 0x418eeeb31420dba4cae4e30bb418ae518febd0369f4b9298ea1fccf1d46d3acb65e851b04b93c860ca4d60b6992d4eb2f4ee93))))
(b 113
(k 0x3f932508ea41b6c9321d292ed031865e9b6758ea2d90e79206c50bb569ba81a04375364b8e6344dd4997aa3)
(b 125
(k 0x35a6c7f08133a843e99e4098a972f4339f26298e40a3c25d72479ae5e8ee559625092279)
(b 89
(b 141
(k 0x5b41a7c9326d412841d73737cbd4f8ae508fea309b43a167cc0c4f9be43922859f2cf)
(k 0x1ba7f09b759e65693ebf04fb0dd66e9e6e33142a7457d95a6fa0e938c34fb3c4d9425e93f0314a4f936429ca68891ad45742c91b7dbaa3))
(b 83
(k 0x519264ba4e74956850cf4b956519220e28725ca550ab4a9996999f6939ca74867a1c731dc9116a9323ca11f24890a479be499458e9f)
(k 0x214a325ca140c8f0cf569466e9d20a1b6a1d2981a6c3ad36489d28198e1c463a0cb54f942cb1d25593233d0a798fe4889b6393eaf))))))
(b 204
(b 141
(k 0x1134f50d40cdd344ef41450946f71725092677a0a5aca41f55a54833926751e47d51af4085462b96a7ca520a28526c95245daa5)
(k 0x90d44579a2953dc28d9271be4e90f77e94a899c677b6cdd0dd53ce33e49f5192a76976c50a590933344994a8ef3b52b569764f868b8cef94883c05bacf0bd7798694871a54f928da303))
(b 212
(b 141
(k 0x7ca9424dd6028c04767d52936a32bc95aed0524e5290f45ca595a1a82bb4ef126699ce869df29)
(b 111
(k 0x2e5053bc2ed324f97ad7484a50d75690a5db649510b8694e4285156d2f4a52a5eb44759a2829aedd)
(b 101
(k 0xcf1348cdb35cef3f51749c35c87899fa44d4af94148090744cdd959ae77bac3394a65a0a948e768c34c5)
(k 0xbb0dd53850a64b95d8cef33a49b2b49f099ab59a6e84fa6cef29d5b2b4dd3a41da9380a3ce212166cad51434d73cbac2fea2769763f50d44dae719dedb2426e93ec5))))
(b 192
(k 0x2e6a3374cd3d4ad270d773be45c9da81b145c9da81a523b50b4dd2ba0a7a5db1c28aed92a42a38f999a060ed52cf4fd44e6edb)
(b 180
(b 202
(k 0x53c4ad9e85983414353d29ea59c652da45f526a090e5e9725292b75d1505)
(k 0x121a8c94544e5a0a564852b16a959d67c90f33a2c4c5566676a5ea5c8d274140c785ccd413b54b92862b464643e4e21eeb49e573d))
(k 0x345214cd2fa7d045a64a95a66505f2629a619e6fd05b7133bc798b939cd186a06639fa75a0e6994177ca5272563990e6b9b6364eb36ce77c9a68198a5cc8d05)))))),
(b 192
(b 182
(b 124
(k 0x6729cad1fe6eabaa094ea327ca540c10aaba494e6e94a1e2c519d5aed)
(b 132
(k 0x3dd04fd0ff4354a4593ed71e4c9)
(k 0xa53fdae1daa596a06648fe45a36a499c9697a7ea8233a2614981af5526084e61a3fa954922ca929c9f6ba0c89a920fb493f6360ad3eb15319686ed0535295314358293)))
(b 170
(b 112
(k 0x1351fced28c674b50b4c5414341fd2127c59504a36dbf46d9fa86d24eb35476a1698a1a10f0d36c7fa485b20c8719dd6b9)
(k 0x474a33fd071269590e8f0fd909fe85b44b9095d25d610687628e69a8eb36d49338fe6a99296876becc7244d50ad769aa9727d72af))
(b 158
(b 112
(k 0x4f41fe488ee7a2450e3fa0ca9544c1021e1b49909fe5ea6a98982485313fe7a931fe8588786a42a4a6a33afc8aa1a519f63f9da818a4c0e420bfa18fe48cf5fedb)
(k 0x4899c7d15c832fd29524c143abc93))
(b 179
(k 0x4ee36952529f30c25676ad29c5451b5297289a56112ad2549f6bb6c8da726d9ae5f8f6498a34e4934b47f2fd4afd)
(b 167
(k 0xa895e2728f446165497265bacc12be2e448a42438ba47a9493a899660823daaa514690a54a712a2e91e6c94e8eab5af0d4ad031260a55790e958c6ad909522e9966084e642832fdaefd)
(k 0x17e6abad0b4ad1b30414add3a97e8194646830e167ec75112227591e8d0a58691e95a8d034f8294fe869f4fb4c5031b675a2281a572123d5ad9))))))
(b 156
(b 170
(b 112
(k 0xaf8dbf47d814ee9999d5217e8cf1d41d0d2566ca8c4ad0ea0a3629d499683fa9cd94ae6b0324e8ea4648821ea2ad40c95475214b61aed)
(k 0x7eab4dd19d353fcc53ad0710e7f821d724bbb483868fe12d8eccdfaaf))
(b 179
(b 154
(k 0x21aed3f51346c2752a5693e7ea360859da549f30cad2fe1b39)
(k 0x544eb13b131394749189a367eab62b57a246a0c75512fdd6af2a21da236bf4752129e7b5117e76d0d2f86a06a0a56256a31fd032fdfaa5))
(b 167
(b 186
(b 189
(k 0x9cb951d0895295a32d44d92ac364915696648d2d4acfc276d9569228ec84c1)
(k 0x1213ec9131c4eebe10e9d2b4919f85cd254390813b3b8ea14a32dc23a85a9922c70654395644ab6a2a53042dcfb4a91a53844d1d3b54cab56982d7))
(k 0x2224e4d7254af29df66f98313))
(k 0x11d9b97eaf4844a5725f84769253913212bd1552c344e4af25c9d28c8129df65753911a4fa062067152c6c9493e15aaf46a0695c84a37e857a7cad274a7272538fa56a94a386b64d7))))
(b 182
(k 0x6ab3ced4843e93e4193a519425499c3eaf4ff0ad4992e3b8fa4e9524f9fedd042c45da3e8826a8771f4d52d94e1aaed3a9226193ea5)
(k 0x236a5285da4ea626fc350740c2b5da6797a0eeed40ca11fc4990a3e94e4fb3d4afd))))⟩,
⟨(b 194
(b 94
(b 146
(k 0x1a5527b264ad37ca7294242ef8ca026983ca6dfe6fa1a7109b41926608ee20c7d29c755290169a7c1d4ee418ef2b8d697)
(k 0x56afc2ed2e6f97e819fe6ea049f29cd31aa4b95e5d90633a9a7ab1ca50bb3555e348ea3e9be53a161eb4d659e2405a6b310f235b26997edb))
(b 130
(k 0x52a7d46d958caf3550b06da5c8f1e5b27cc841b6976ca0abb025d66d5828f2cb0a33598a3c9b6d3)
(b 154
(k 0x4ec1441632869668f3a47b2fcdd)
(b 112
(k 0xedb286a8c5912ecf19cdf2fc3a8ce5f9ea27c972a48f519826587b0ed9f130ff639ea59827e4260b64ff518214ee71042b653e8325d9e5b)
(k 0x1aaa925cdb1fe6c9b6a33a4aaa9a4e90629cbb4f52e89b144051a81a1a5f99e365ea12ea32cd4d2d4bf33e7a23c6b1dccf89880a0b413d4c132cff12e65a0a699827fb3cb693)))))
(b 182
(b 154
(k 0x8f7caecaf42c793fce929ca9)
(k 0x6ab2cc119e165679dcb60aa263994609753b3cb327d82932bc679ea19e088667715c671ea6b20eda478a933e261267723cc120cf528c1c59e5b9465492e7d29cb6a52ec348ee7a95e538f2bd))
(b 176
(b 94
(k 0x17ee1364e9204c70af4b8f65d9be4f94e74b543ece29998280b3d030d98aa6a95a5e5766e9d838cccbd5349f3a67ef5)
(b 134
(k 0x47a9489a5cd71e49d)
(b 154
(k 0x5748c879c64d94f9fe6696e8f29c79)
(k 0x3ae8a972d47923d5d113b19fe7597615e5d94e97226758e65997655a3c8989f20cb6aea96f2909dcbd106528fa5e8a63d8f20712da94b716eeb1469faf51ef5))))
(b 170
(b 94
(k 0x4d9f42b9ea819767f96e4fcac67c2c2bd66df0a96396638a1a749824f881b65b6690716796668902a7)
(k 0x282970975791e41cf4c527c671ec3992e3399e62aa4c13d4598d52cca79e9ea6299e25d8293))
(b 230
(b 185
(k 0xa31c52330ccf38c1a2d39e99e43c04e13a4f3434d71baeb)
(k 0x43c1f6ef3d51740db227b013dda66e9d72b43419f3d37dde33e0286852b64cb2f5ea6bc843ad966f821daadf2dce92f4af2ec54936cb305eb15))
(b 218
(b 179
(k 0x8bb1c14edd75afc274b64796a548f2e310a6393e3450131d2b51d365589196c9356b3c097689f48f29e7a609ae5498ea311e4e9228c93225dd60aec73cd0ebb)
(k 0x27a9f2f48743da7013754d45cfb095b3cd980a2e5aa1e81c84305de75c550d22e8a9e686b7c0f377b2e1e6e97e67a1a3450d384e93ce4210edf3062f0b))
(k 0x13f0145c13ef567c844059f0b454959d6859de53bfd0d1fe77952609eaa68c18b9a6df))))))),
(b 146
(b 100
(b 109
(k 0x12d49cf30f2fd2940323c1348f504d633c4c12a44d25391dd61358f224f85ac90c4e64e89a229aa462172344d1f14b27aca5e77895c2ca73fe5a73)
(k 0x3f9aa7d3f45310c9503a9f50a35522609cc8f12aa32e44cd114a9fe6591a489aaab06a905213eab41f67e1c8a278982305aa13355a8e7d0ea619dc4f30642a7))
(b 124
(k 0x3748b28c91047569225a8219e5162b4a3204af3f8ee9502451273528f2225169f)
(b 112
(k 0x4bc7c471aa4884bdaaaf29ccb9c92a44533254f348e927723c3552e47afc488ae448ee5a952122773f81d6972127d2f2d)
(k 0x525527703bc7d525597e519ed2d26e5993e138de5696a518f64588e479cc4f96a5695267))))
(b 216
(b 100
(k 0x46ca114c7d1fd5912b3f9421da169a8a64fbf48f09f4e596858fa448ae53c4c0ff2b3e92a5191a1972b34895a951240ca38582b0e5332748d42c53539ccbd)
(b 76
(b 185
(k 0x45a7c9d122a12a423552509f4709e63aa8c8f)
(k 0xc727c245aa5092b4fb2c7f23415b2b2aa964f91a6fabc5494a478d23f8a123e5622a916f9f4519be608d63d9160d2b93f86fdb5427091e9503fc8d4a479161fd3a4693e89))
(k 0x39a5c52942469163fd1c939d32109739b5423552519aa12e75529432d06ab054abf23c158863f992629164789532ca72bce69d12a458d64b84baa49d1ac6f22cea1450b29d460ac9d22ca7294feb9)))
(b 132
(k 0x957499d1f15e5089322c795596e4882ad16e94fb2cff)
(b 153
(k 0xa58fa5b4724449849ab491284fa4593a3bc541dd569ba2a79849c7e56a7073449524b93a478f245abc27e6e97a9298a669682156779c9d15039d35e72f44488aae722ee9d24ca127e56cb)
(b 181
(k 0x74cc53503fd34c522f12b911798a5295a7f1f1fe85a572d25a85a3632cf24d5169494e27edf3c50b32e3f59099b7d2b4a97a1e52b47c8b65855d1d2b3cd4f49)
(b 202
(k 0x49cb94c47748c7fcb49d42d5954c3cdfe1fedf93a427da6685ab31f)
(b 209
(b 90
(k 0x4d493cb49d524f345d2312d74a2e9194f31054e46ff4fec290afa48ea22a6954853f42caf29cad3a6b247a931f)
(k 0x8fbfd231a50b29cf349c22c7774a5a8ba4679898ba53a1ec9f2754723c772f63e02d4e33365a4ee930d0b45cf348cce8d))
(k 0x13f42c98a8e99c852f3cd27))))))))⟩⟩,
⟨⟨(b 179
(b 111
(k 0x3d9352f4ec85051114a7498f252b044794a23c7925ca23f96a4d9f4858aa3792e388612897a91)
(b 122
(k 0x3ca74295127739c74936738fa5899c1c536368819c4cf3ba4c7b)
(b 100
(k 0x3899c21114892c4571e47f2dc9d0cf858f2369c681912ad0fea7)
(b 108
(k 0x1dd0323cbf1fc3e5f6489cc1fc5515c79578da6091267)
(b 112
(k 0xcf9690e7ca7235a02570a8c35c68199e7706b428de239364499c1c477434872446b28936bf)
(k 0x15cbf1fc8f19c9b0575f99e8708e478de448ae8199e3f91f33d0139cf3434f940d0ead0873f88e5fa9c719ce3b8ce5f8e719d0eb1))))))
(b 185
(b 165
(k 0x8ea746b2fd0319c7747c19dea71a063dad422703699ce829e69898293)
(b 130
(k 0xfa5724c77)
(k 0x16ad31acc102b9f59ea091e9898273a5caa9e614a49b4d9e7c86f3cd0344cdd14a51b3cf93d857afce70bf958ea7d27473a8c772d52f330c1498e31ccb331cc518e9340cfa126f13e50eb7)))
(b 203
(b 130
(k 0xfaf939505)
(b 123
(k 0x5719ce1164774140f6a33e90ee732cc1)
(k 0x40c8939d3123cc107728912cf32c39d0e4993a3f96a7c84895c77055739f26788a248cf28ca2733140a26b679ce874b91f49d03554cb29ee7304f312d1ddc6f906b5996a5894649b3cf733)))
(b 197
(b 176
(k 0xe74794a4b90f0d2f49d0614b8f638ace29ee14d8969ec872447f558ea44ccc5f9225298204da790aaf338b23d83f9ccab1eca50738ead4ee1f6f52fd0ee9)
(k 0xeee90b53d9d24990f1f2f48917a789467aa0ac532c8da670316a658a31cc9329c5fa1dcf0d10e5a8ee0aea521ca711c6f1cd2e4981567bb79e497126b529e1acf))
(b 143
(k 0x2c61a749e5053cd0333cf1103559660bf3c9ec6721d624e881ba4bd2254b1b13fb0a1e21cb12764e7da06f9)
(b 209
(k 0x1ce9305d399dc739e28733cd311e729a6246fb34d053c5d2af)
(k 0xcf3c497414e73e421cee339e221c6773c34738e67196a4e98a5294f16a699e31d1c48d33ba46795e3b88eba4877c98269a0aa71ecbd))))))),
(b 167
(k 0x21a97a651109d8695e4ba162ea14a708f296026b9ee88a421394092296be4e78c890c057a15e89484bb35cad1a4f70977391253c461ad52dc29cd53a95a1d477224eb23c9935cc15b97a4e946dd)
(b 185
(b 147
(b 89
(k 0x1a5473b25d21375110ea5282db8c7f24d2e3d97a4c946850ce5285bb4d26469463e4e74b97aad)
(k 0x931548d19469047be5d234abcad28c2154e568f64c9465e93a0eea726443ab47f1ce7c9de56a15d275))
(b 157
(k 0x4f994214978f82950a9f454ca5e9f4992eca31441565613e3299c931dd0a808515ba24691d24790e3f93a5199e13ae922447e7a67ab29f2f50a75)
(k 0x1114ac27c8532a9c47e1a691444ecd24fa562333b4284299491889f40ca973e8d24891947cbd3a50aaf)))
(b 191
(k 0x48be43a5f20e932a152eaf24ca11a4748b2798aa4b8f924c1d2af42a5cca40a9cad0bb3288fbe4e77487da1d5a89053c7d2e3a8eb34cf14497a74b74b7)
(b 197
(k 0x5904ebe54174a1a851446995e7d2b4a3204692222f4a52054e072910b58697a851a55e1dce7435013c49334d12d527c089799dc875387ea7aa53ade25d89f67946dd)
(b 125
(k 0xe10d534a2227c97274e537656f14e410abd9c91253b9c8895e0cb3395825d5e9f214814448929ca112e4fcadaaf9)
(b 119
(k 0x9d0a56aa1a5e91f3e4cf3445d305631f4db39d2e8503ea5cf1274ca25c789f2851a4896aa7c47de21fc851d4392348f7c912489a6e9)
(b 203
(k 0x854bb54f1154bd1a5192048934cb70b7739a634b4425d1f78982445a64e97add)
(k 0xea6aa946946cf939c2ddce6eb44d310d888445b6dd34425dc242a1a6ac7de24cd1f3842148d1d5d2d1154817c9a73f))))))))⟩,
⟨(b 171
(b 202
(k 0xd9042acd964994ee331c27d965198e4a9771f0c7719d643b9c14ccf415264190e8f8f24e946d3)
(b 196
(k 0x10390cbd0550440d3e519772b43c32e1e539a737)
(k 0x99c6d394ac4cdc6a69f275a9e87a73234141ae52bd5054064209f57db551414d791a1a8dcd43a66690a565d9de499d66299e28a9c9dd51484d7305c713)))
(b 141
(b 203
(k 0x34dbf0f1547b34432ca3a992ab716e3e8a2529065792a9f1224f9963492a3b95e5d889a07234a4fb33)
(k 0x9fc356732c5561c9f077cccfa76adce9048b2caf92a5e9b8529f51340d29264cb33caf99b454f11f6f91e4a51f699da215970f))
(b 165
(k 0x23f034cd132f499a4272a1ec549491a4a8f892be51f13a528d65aa54930ee43a9da2b3374eb364cb)
(b 207
(k 0x6cb74e138cbb0bb629a2569ae899966cbe4256c538dc26ca02778e3375a256b3c5b9ba56bac688ea959226593e4d94e5195b03)
(b 159
(b 101
(k 0x24e82c53e52335d2938c4adf2eb02da5ca7a59267599f1f25a8ba72829ae75a5220a94b3e3f0d)
(k 0x85969c6759374b1364f86ac504fc8d9e5d94e75c0c8194e4299a759ba19f2b14a679d67529d3e71036aed223483ea7c97274af388914d825d5ea593e91154d143d473b46929d0ab3))
(b 147
(k 0x6ec7cc538d2d0c556a067c94eb72066c92a8fa7e65af44fd462452a8183650aa5095968fa499b253ab68f0d)
(k 0xe538b14a343c9ba5e909ba81b641d69f5ba06519ca67d4c40d4e529764f96e5981d54a8293e3ec0d5a4885e9f49b3748537cbb27cb751d1c95))))))),
⟨(b 147
(b 179
(k 0x4994a6b8f6c10aa669f435204e922442dc63e8c20aa33b8ce242a5e74abc5684cd128db8d03528fe589469115e0e2512150b24cb52254a6e9466d)
(b 185
(k 0x67394c14ad071849928c2154a499466d2dc376661336f41c5586851a656e5e9f4608faaf)
(k 0x1e2a59f274abc81a1a1c6a1294bf3a4e7276362ace97cb2c3c61e6b996738fa67c842a8b2368a29799a38d7a3e4cf3c5132b)))
(b 143
(b 99
(k 0x39c838ae5c90d2dce32e4ceab2fc21e1a448ae74a84eb08f21cce5f9723da7c33a527597a4f9029d1117199e5f9d2a5)
(k 0x4ade6550d46d43c3a5567f8ff224e979a1441dfe449424fa561d2552e474a7caf79849ac447dd28735cb9559c41c4e94f821dce5c97c6b9c55675912b7))
(b 141
(k 0xb643ade17153b5772ecaf0852de16579770f0f539d1f859f21eadf1234a5c6e78a972f30e78a9da4494a74b941c522208d22c912729761fcb1294af274bb16499a449f28cb92dcab2b)
(b 163
k0
(b 145
(k 0x4ebfc4c87faacaf42d1555ced8387f84a99224351b4ab79a4271204266354c8725390b4ad1f415153d4b979956ad43c869fe4397a759e65094a7aa1e56a44e9)
(k 0x18255c1c811d6b73a45696e6d9ae42895c7d0145d157d8db748d711f1ea16559c4e92060eff11f838acc7d134064274a2234e2a1b7130875fa5271c7dfef3)))))),
(b 102
(b 112
(k 0x146751fc1d62a3fa16669f41fdb663a243a91295)
(b 119
(k 0x15acd214eb0f33c9d67fa1ebb19a9527c4350773a16829e23f9fec7)
(k 0x1fead18e3c8519ecfa389964a9125d8fc0b0f77f88d6c99675934739466c98ad10e3659aa51915364893ad5a2b4a3244cb43d7681)))
(b 90
(k 0x7da1e7aa0a53c7c34b6cef14e5194ab70db29c9156976639ba518a3ab4bb2046733c7d1c50321532252e3394c73752aff)
(b 108
(k 0x76752044651a11c917f894b9ca53c61a4a4af295be7322442d0f41d5e88a0a39d058c8e7445058690212951b9ceb35cdb1ae68b8dfe2042b5b4991cdbe79)
(b 114
(k 0x1b27f9bc790df8587d31c511d5fe9129c1447b20d6e8ca341f9b22e94e3e94a349762dcbb41a7c33c561d9063889f234bb3c8df398de89)
(k 0xa37baac12a791acb75685b944d72bd3e1ae9f434ff05360bbcf7344b720546830d94f8f63e9024c8de4a91233c471c47b464df27c215fe3a879b7cf14150d67a24e6a5)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x4000000002000040040180000000000000000000000000000000, 0x40000000000000000000080100000200801a0040010011000014008010020040000000) ∧
ClosedState 279 (0x2000000000002000040040180000000000000008000000000000000, 0x40000000000000000040080100000200801a0040000001000004000000000000000000)) ∧
(ClosedState 279 (0x8000002000040040180000000000000000000000000000000, 0x40000000000000000000000100000200803a0042008021080000000000000000000000) ∧
ClosedState 279 (0x10000002000040040180000000000004000000000000000000, 0x40000000000000000040080108000200801a0040000001000000000000000000000000))) ∧
((ClosedState 279 (0x2000000000002000040040180000000000000000000020000000000, 0x40000000000000000040080100000200801a0040000021000004008000000000000000) ∧
ClosedState 279 (0x100000020000c0040180000000000000000000000000000000, 0x40000000000000000000000111010200001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x10000002000040040180000001000000000000000000000000, 0x40000000000000000000000008000208801a0040000000000000000000000000000000) ∧
(ClosedState 279 (0x1000000000000002000040040180000000000000000010000000000000, 0x40000000000000020040180100000200801a0040000001000004008000000000000000) ∧
ClosedState 279 (0x1020000c0040180010000000000000000000000000000, 0x40000000000000000000000000000200001a0040000000000000000000000000000000))))) ∧
(((ClosedState 279 (0x10000002000040040180000000000000000000000000000000, 0x40000000000010020040080100000200801a0040000001000004008000000000000000) ∧
ClosedState 279 (0x102000040040180000001000000000000000000000000, 0x40000000000000000000100000001210801a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040040180000001000000000000000000000000, 0x40000000000000000000100101001210801a0040000000000000000000000000000000) ∧
ClosedState 279 (0x2000000000002000040040180000000020000000000000000000000, 0x40000000000000000040080100000200801a0040000001000004008010020000000000))) ∧
((ClosedState 279 (0x10802000040240180000000000000000000000000000000, 0x40000000000000000000000000000200801a0040000021000000000000000000000000) ∧
ClosedState 279 (0x4000000002000040040180000010000000000000000000000000, 0x40000000000000000000080100000200801a0040000001000004008010020040000000)) ∧
(ClosedState 279 (0x4000000802000040040180000000000000008000000000000000, 0x40000000000000000000080100000200801a0040000001000004000010020000000000) ∧
(ClosedState 279 (0x10000802000040040180000000000004000000000000000000, 0x40000000000000000040080100000200801a0040000001000000000000000000000000) ∧
ClosedState 279 (0x4000000002000040040180000010000000000000020000000000, 0x40000000000000000000080100000200801a0040000001000004000010000000000000)))))) :=
⟨⟨⟨⟨(b 88
(b 105
(b 155
(k 0xae6da047f234f54a5030a989b3c21a324c8f221b19264d2a3)
(b 143
(k 0x12b0d1e4570a95e8eec7077509123c8d2b3)
(k 0x72a8cc73552b0924096663a24691194adc2519fe951021bee1ab88a354b3384858784ca8dfe166d512ae1404d336e5637ccf31445254890eeb31e5cabb)))
(b 84
(k 0x5358a648d2ac91038a658e6a9b6a118e19ed931cd57b8d238871175329f09958865a5d425aacc096a14c92e2196a5e95695)
(b 98
(k 0x4f8519f5322a9525ea0c6c8aa54899b8d3211d6628d7b010ad5e84725dc60c87bb651525546e7)
(b 154
(k 0xf95192a832e4c515ca11424a9f20d2b1519aae708bbe542db)
(k 0xa36f8f22b99e7d0b2892cc31c973e996911fc265624a8fe5591a42867a64832148d5489531cd93554669146589ce4196a023739b67d30542046830fcc55484cab44515c692d489234ab2557281)))))
(b 124
(b 102
(b 91
(k 0x3649e1b11c364ae2b1be91254ff0ad6c9124a9770f06395d5e229125a952cb)
(k 0x8a579ac659e46c8ea2e9964a9dc638ee5d9460f31eaec511c45f13cd128cf29915c25471579363acee1d6af344772ba341dc5763a1a6d9be38cd13c98a518db31cd51c49f28c7e73))
(b 90
(k 0xaa9d26c2b59e9909b679b65594e11f96bc515364ef414e31912a5194eb72525192a6e8792b4a7205030ad29c767125532ff)
(b 92
(k 0xd6a32540d67113c4b8c96e8d10c28d2a549be579de3b9cc218aa5ba640ec1f3c8a64d8e2358e64a8c7314cf28cc135caf254869f)
(b 78
k0
(b 108
(k 0x4692ca9224430d77aa525d89222486258d255859154a312d020a36ca7cc725447c96bb4c9e432cf24894638853b7cff409294a91a73)
(k 0x53a8c811361591a4089677069518ea429224497613ed947d05469be791197896e6c9fe6f9ba73))))))
(b 82
(b 108
(b 160
(k 0x25656868f2e734d0b21adf14e4abfc73a867b9a22bcff43e5a5386aabca7254ee21e7fd85aef9)
(b 136
(k 0x51b64194ee409a2a7254af09e57906238f96b8ae3e4b32f4eebb)
(k 0x14e77254d128c8f324af2047901bec22b1e5ce282bd464ff47df2d71793c50b3fe02b0a6a89888d24a750d357ca522ec4b28cbd1b24094ed525c7fca63eeb)))
(b 92
(b 136
k0
(b 160
(k 0x28c9f13d5894e5192a7f8ec389324792a539dcd7304df)
(k 0xb145dae77a029692a1f14ccf0b73bdd62dcc92f44f946d77c9be4a99e69d24db075a24bd5494e4f1124c94653828d623b08c2707c4b4f96e0d50daa57a4a9bf1f)))
(b 84
(k 0x4aa7cc5354cf2cc112712051aa91fc05171b1c8d3a415d02bb33c9f1d69557952628e3164bb1fccf09d4e97)
(b 68
(k 0x5187131ca307cc546aa49514e68902599521c6f93accf31c950bb799aa2f8e23fc7d5e97)
(b 60
(k 0x8d0d740d3244835cf2e74698aa91fc0fcfa449525d9660fa3f5393e2cc7931ccf57a5c7c89e3c9822b438d5a9f2c4ab3043c8d2a37399e8f)
(k 0x1aa9728c692d488aa4c127c950a327d1e17c275494e0a76aaccbb38ca34b92ae71fc13d12058de13837a8d525a9aedb))))))
(b 130
(b 64
(k 0x1969b20caf2b47f29c5395e3f8fa479b629d469712e4798a3f94e6d8e229d466ca74479e6629b63faac0ee5d4b952518a3478a6418e33e4db39cf299)
(b 79
(k 0x571aa429624692a770f221a0ca317c6f1fc7182bacc7920c95578de2bcff254a7364ee51a5c2f896219064b9664a9461f8de18a771a4a30fcfe9d07cc04e72f832518fe3c8d6379068f)
(b 97
(b 46
(k 0x258be8faa41ce5f15d1f57a5c9d1fc47d8e5392a859be6288fbccdb6c9a677)
(k 0x2a4ae791fc7708c6f0d73f83b9523d3c9464706c9e5524793a3f86c8f4711a4a7254ee518de4b11e4b88e548de150834792e548ae1ceaf11cf23f8de1f))
(b 103
(k 0xa3478be7914c7f27439c3e6f12a3ca0c639663c859a5d763a8fe6d92a196b32547914dc677)
(k 0x791551e35962548864e8711e4b72546b36d06112d540cc71d46cb149536c479a6859be7fb8c2ed524b91e3a89723cff719aa5509773a027a90cee9f)))))
(b 136
(b 108
(k 0xbe89204852bcbb2546915c8d284204950a8961d8da4187e112852ccbb1a49e8f04b3d5f2699be7f956409e437cda6c9fe7b9ae7f)
(k 0x16e51a3c6f244952a413d2e468f254b6c2052e3f91a470893691a3f95c34c9b234562588d1b44f2ad1e599024892a3f8552a4b333c6a91aa737d2e7704f4b9764a95e5391a83))
(b 142
(b 64
(k 0x106a327429d2e51bac46546759063b93a8d3dc1ce9779a0a77a1a26ca329c9d7b8971e4f91ddd681097404579691e7788e789a608d65a5c893a5ce32d3ab3)
(b 40
(k 0x954e906af23439e524b85da8c958c8e925d66759b411b71a74f2299625092e9f)
(b 58
(k 0x9d39c20e0225cee699cf490977387ca5c7f3b9473509d3c8fe4189b2bd2e7f9460f29d0f2830f2774c82b5fe790b33b88e4e906972d502e3)
(k 0x3c93a970f9509dcb51fc234797393a3f86ca5cb11fc9d3bd240db01285ce5a8a61f2e72750d3acf23f84a9364ea5c9f2c425d662a93e36a84eee3))))
(b 154
(k 0x1173c95ca911c6b1dc9f2c43c8fe9d09f549de8b9b671a0ca4a5a232a923c7f3fcb77c9461f2a923c9d414275f2b328e3e046bce52599123ca84408963c9468f739b64f)
(b 109
k0
(b 160
(b 64
(b 102
(b 91
(k 0x1751543d2b10f639f27f9c2af21e7c9febb1ee9493a11baacb5667596acb)
(k 0xe70a768a1e8a87765acc8aa1eeb0893b8de538fa11594abc9b344f251873a1aaf29ce2990d1659be7ca56759fe539ba6d))
(k 0x7396a9b0d380a5a08c7917dce112993ccf93fd0d3ba840e7baa64be8f36c7fa52448be6fa741c56a29d6e449be83))
(b 91
(k 0xaea1274af3047f1dc07bb2e5a578d84715dce41819596af224b7454df3fcee97)
(k 0x89434ff26cdf2d4f23f894a75062365717c83136539dcef4b9b40713c8de9d579de4d8d20baaf1a50660829cf2971a453254832c4ee99)))
(k 0x89158dea90549c51a21946408a68309b47d526d9ce7912c6b23e4193a7f94673a3ca4845502fb29d07364ff28e3e21e95b65213fc6ca9ccb8083ca046d3846c9c4469ddf297)))))))))),
(b 101
(b 143
(b 176
(k 0x2745b27c431dc7f25cc91ec1fd564b86d4e8f6bd156819d6679da870ab3a5c634491819363fddaa5)
(b 166
(k 0x41ced2050f3cc52a72938f27ea1a949daff45cb7)
(b 186
(k 0x19ea521c2f60a252e321cbf739e438d4a439ae0f2672949d5ec6c1dc912ddc65c90eed)
(b 146
(k 0x2c4ff25c9f05b4b8f66993ea52e4ed)
(k 0x8dbd4e33c52b39c252e78fa22919fa899eaf33b4236e324c47dce77a1d425c97a1ff1b4ad3e24c415723693e672f4770f139cff8f9de875588d8ce5721d2b3b54b03)))))
(b 147
(b 179
(b 165
(k 0x8fbe50d23e7ca3693c0cb5)
(k 0x86ca45e82e89a428d98a93a1b2f3e48740c53d1f4a527a584ae3e67a36e3434873149928e5e8194416b0d3e52d46dc6cd12b4a5e6a0a6e629f210e3ea94af2d59e0dd999f4f3305464ce070b))
(b 185
(k 0x71b3cc53cd033e47c8ee43adc73aae57a0e999339fc3452946bd0ee7a8fe5f95e7191ae9)
(k 0x52ca733cf109fba50f4dcf157be4d3101679f2252e33e4e7334f186873bcd0d7496f21051484f14b9822a96e5e9ce17ae359c87335f32b)))
(b 141
(k 0x222d347ce541ce72dcf93c4812453f09969a7e57c3c86a22409221539fc361e23d6eed19e738839f477174f12ecaf6f852a447d5e90b5b83ebcd3f2b)
(b 163
k0
(b 157
(k 0x1560df90c7e0a88a02f34fc26d6eed2ecf142c404bf4e495b6d2d314d750626404c51367d9d26bb6e3617e9bb6e2e1d69bbed2d2dcd740495a5ef30719c4f65f9366bc1c1de0e9b9bea0ba63eff)
(b 171
(k 0x2570b4dce91334a6269b84ae675b1fd378fa4eff)
(b 179
(k 0x4a52d47d1705f9c61a4d9d7332149590a768fe9497727132998e393a565ea5275897a152b8fa2efb11b71a1a759da5dc1c6da3e9b890bad0d46d3371a4ee9)
(k 0x7da0f2b51c852b4e914995a4274867a5cdf3a54a5e9db0f))))))))
(b 141
(b 143
(b 109
(k 0x5d0a2a96e8f234912162a96e469228304ccab0b7191a6796a7d)
(k 0x349ce3eaf48f1c4873ac19d22a12e4b52c4af24c2f4ce5b9263690e3d9d25790210d48b8ccf354ed42a94216e3428d2389ce86871469da40a743e90e48872aa47d10bb4a457a579d29b))
(b 125
(k 0x5ea4440522839332b094c352b264f61da9d37d055eb94e9)
(b 119
(k 0x3ce6ee937c3a4ca68a64ad1a45526c2aa447d0654287a4d9aa678ba9f)
(k 0x7badc9155c2956e4c93ef328d0712979a7a5ea0651880a8ce740e672b01cb7d365191a2146526455152e528cb912347a1a913496eed))))
(b 111
(b 155
(b 89
(k 0x1be14a162ca6c8d1a428e997faecbd4cc3d86da94eb3e4bd0ff90c7d2ead21642e667b9e6909333cd017f97add)
(k 0x1a416e832a6422891e3c8f6206b94ccd29b0b97f92ea70349dedf3fd726bab4bd0974d8f2348da6b91e7597abb))
(b 125
(k 0x1232b30c42ced86a566f97ae527cab3743c8da4291e4f8fa314eb36c99a0e3ec7dba5e922ff)
(k 0x4bdba85936ff30ce51a440cd5215366ebb52b0557f9aa4b86b90aff6897a5b93f09b908da3e9eeff3b4816ea9c9f)))
(b 91
(b 125
(k 0x252a92850d2aca723c99374eb0dd4d94248bfcc3075aa47d2e446a899e6e8b62b98697)
(b 113
(k 0x1a3210295aaf33b642206ad6ca0edf4ac709ba76adc16d7e76a06ff)
(k 0x1114ba6cdd0d5435212450a6e9fe5b9450312e0a34b1be4c8e40d4d9fe6e8152f91cd8d213ad0356b644da664b94b3549b429fe5bb2c4d9a20f96fab4ff484dd6c96a5b986669967d)))
(b 136
(b 125
(k 0x3848d29c8f25c7d284154fe7f9424797a4b8f69b032b86569f13e1aa0691)
(b 113
(k 0x888d2d93d4e33448537425de66cb3c126c338bb41069f21e566cb54365e65b9a28d)
(k 0x5291ad5284ab06fc84e90876f9fe34c0cb76ca6c912b49f0e34d91a6795a488fe76abc40d3e678923f9866e9e6344dd40dfe4695e19ea5375b27d)))
(b 146
(b 109
(k 0x1a606915d95ee102eb0e4295956579f28591ef343c79bfc81a4e558ba88a1e3e50b093489a45d1f5e6cb)
(b 102
(b 112
(k 0x6da6c1dc87388da6ca9cad23c3cdfe6e88fb75a2659ca37d1b3e4a76c9f491)
(k 0x5aa6ced32cd9234bb03ae42d93eab49112938ce62431f2b4851ddd61750eaf1d67ca3e1a821de31f4a51b6c9c62171f3e51b484e3435a2a7))
(b 158
(k 0x7f94f1f38c10ef353a34af1036c9fe429ba992ec3d9fe36841a9493394fa5d95e1fe8338c7d1ecdb5c847db33f4850b434e505d89bfd0e9b)
(k 0xbb6ca569b264911363e9761764929d03214cb3b4aa0934da9d0f394d132ced38c34799326e962579225d9560e27d264915681c5ba7d174ad0e4af32cbb40d36ff))))
(b 156
(b 81
(b 155
(k 0x4394b031a5110694392ead0877495a88834a9467284a720ceb1e40e4f26f8fa5395a3a4d290a1e069b087579525a97a508d28d)
(k 0x8755a56e104fb8df2af39cf114e669364f9d26195e81bfc394d26e94e7f9f68895e42bb48d))
(b 71
(k 0x24295a9caf43ce92dce5021d6ec34dbb44299a3e9ba4c93eff0831fd323e9523396e3d9424395652852a5cb703925ce91a60688a1d36d9)
(b 86
(k 0x1273fc3f5d23e9fe4b9725eb64f33743f5b26fa1a5a9fe6e87ebfcd937cbd61a9c469324da56729861872740dfe55922bb)
(k 0x2341d26920db27f8fe9b2acdd3348507f8d53642abc9127c244d23f9064f942bb))))
(b 166
(b 81
(b 155
(k 0x2226f1f4ad3fd213a48f0f9748f24987cba4ed438fa7fa6c2b4729096e658d28d)
(k 0xf33c50b43cf92dc05147de70b4f93674b2c4da1e5b94eed10d4cd2b49d0171a42779f281866c04cb3be520478853e5fb2cdd29e3eff))
(k 0x3b4769f25497235503214ad73a5c4e5da176a97c895a150373af440df2e91da26c40d5a7d6c9ba65adc4a61a79a4e7c89b2147d29cad8fa06ff))
(k 0x152859fe851f4991426c95e558fa8d37480a0a739f26f9c64b97a1ce9391890b9cc140cff8681265994954908d242a1d111fedd25c69af63ea7)))))))))⟩,
⟨(b 136
(b 113
(b 71
(b 94
(k 0xa53dd0add3a51540d113cc590f76f9fe76a22c30cf6e9f2d1)
(k 0x892a4294dd3ba74d12e46f234a11ac731ee6894a3e4d51b4d13a4ee971ee529a237ca5344f134cff164b73e8df3b4d534c214aa6eb3cee93))
(b 51
(k 0x6a8ea9d206972bcd12b4a9059619aa309a24fa1c4453a569de689725495e4fa243ce223295a6a95e68a348890e6a9ba3cdde578771d4e927cdd529a285)
(b 171
(k 0xd31941dd26164651e52e5b9f46ca342b5aa5b9865d9212ca24485ba7c9761751f9f5b2365a685)
(k 0x274295a243ab48d1b42bdb2852ec9f07d4991a5b8972b4852dcea07d498ea3f032c44ad4996c9d0d53e8ea36a94af10c542c9d26195a5b8a51e4533a4c34291b03))))
(b 109
(b 155
(b 171
(k 0xf28f21caf20cb72240f2db90912850f9339aa3294a2bca5429127d)
(k 0x61104651d41ddf280a3ed50fa32adcaf13a33a2267a3e6aa143e8ca1c8c25b91137ca51f5213748942d7c888759b4854797a3aa3e1d41d442852dd4b03))
(k 0x242af3c4df1be106e1244971dcc3465f26e9e2bb0e179c2c45dae8f94a779ee819baff))
(b 117
(b 89
(k 0x972dc54ff35c3cd26dd42c4d394d509344a16d12bc3e5aa7fa16a5)
(k 0x214af0f74b9ae5094a14a210d4ef40cd14395e7524c910ed6a9767f839642593fc5510852b0e2a1bcd37987fb5cdd35493294ba89))
(b 125
(k 0x3e4e109146a84832e4872bc971862e83e5ae47b0c6bb5512558f323d225782f672f915edf25ce940d1542cf11da7ca1a749be0872eba4bd21a639c92ed934d0a9d)
(b 93
(k 0x86bb4b942c7d364b725c465da858fa11ee9224976caa46f91e2e8df25cbd42ce93a819e2adf3e86fc55013ccf503ec55f28fa0269b5512a5216af)
(k 0x3e4295e66ab75032dcab0d988a06088be4ef54972d974a34af))))))
(b 146
(b 109
(b 71
(b 93
(k 0x23e7ba224b8ca7781ddc25b21d4a3ca9c43642af11f52986ff0b58fa026d8f67e92d1dc3f5e6db1871f24d4ad9)
(k 0x83164a53846536cef134364ca908fa4494e224a7485867f9dc6b0fd3ec596c8a538d2d709ca8f832c7daa61a5c4484ca4c9723c6107329a95b2579aaad))
(k 0x1d6f9374e10ff8f94a34b0c42e3e7794a90a561be94c7d016c9ff030808ee8724dfa759c6144ff2bc8952857c84d92ecff252ef338af4852b444ff23cf2f3))
(b 113
(b 102
(k 0x60bdc930f97e9de4395e6897e2663bc05261c261b6c2c90af92b54a26e8ab7503464df4363e5d)
(k 0xc67f2b50d23e3182b62a81c7ce36fa4c1dd0a0daad1dd4a5d8931a277164631acd52a4872e8f289))
(b 117
(b 95
(k 0x3395435164435b257a56691fa339d619cd924d2b394d58f9c65cc54ef0fd699de80bcc10a933e9720b6832a434ae4411646c9f46d529aa5d)
(k 0xf95290eff18c42d193ea4c43a1a5794a3f972172ff319269924424e3e52b7c5783e93c8329452a4cba4890e97))
(b 93
(k 0x5d384d52c4931127f9225d95eab1fe4791247d2e48aa411f8a8eedd4351266a061be7d3b4dd3ccd54f47b364af464091cf4b67d8a9aa7c9de96a24ce3fc7e82fa828ac7cdb4b5fe7ab74c32bcbaa5)
(k 0x244859aa579124b8a92acff25dba7d12e44922899fa5884bbf4b14c972bb)))))
(b 86
(b 171
(b 196
(b 179
(k 0x364bb29c4d164cd176569ba7d2bc132d76196e2ca7c14ec39ca9a669f669a860fa676ea1491)
(b 155
(k 0x4e5d242a1a4792e3e91abb354b72c43a5322e912498fa5b9722c91a5092ead07d499722d97a43a9c9b9f6479ba948f53e50198a169f)
(k 0x4acdf2ec2edf69caae4495ef90d57cc541f586609770b34cdd)))
(b 119
(k 0x80a1ae704fb5daa539d25dbe50b3fc3e4a71a48d4c8fa4b9121cc672350a174ad234a71dcd52c49711a33a153ed9)
(b 154
(k 0x36c4684fc34ff3e9d234843ce5292a4bf6c9aae72ec365ce4e9b641886d25595d8569f4859b29f3fe72f9)
(k 0x21b15364f93fc2b5b26e8d25d869b743fd3a8524469172bb094cc5b2739f29f3bcac43586608a77c9b6959a65d8d339d0d13ef93d4eb6cc4437c898a84a62adf3e4fd3ad4ef7))))
(b 166
(b 191
(k 0x5dc5cd90ad919ee6aa0688b9ce93fc99a72484e9274979a9767fbe473a22429aa365d26e97629ce91eead2dc9130dff1f)
(b 181
(k 0x12b39c23d3e88a1a74b64ff)
(b 185
k0
(b 201
(k 0x242af35cad86bb4b73a51f4c46d8a2b5e3e7197e989d2ff27c619d26a8af1f5213fd1f568d53fd3e164853a4e130d76f9)
(b 231
(k 0x4ce42d513e61be42b5aaed2dce93743e5d21524bbe50d569ba16f01434d50adbd9d288be53ed9)
(k 0x4fc053943410a98b763eff3b4e30af3fd3e9093148d2156b9c2ed3a4b99a7f96e264875395609d6b96c445868f13a4babc1d5b26a9dd3ef9))))))
(k 0x429d2d93e4f72ecd73ecb73741849f5d8d2539d22c96e6e91a6c835d9aff34cdf3b4d92bd0b27059748a71a58629c9d3650a6ec54911325e90e4693e29aff4ae3f03)))
(b 71
(b 93
(k 0x10e9757a34e133443a9cc33740850e4b8f670986539ba9f0ed2a9c29097a4f95e748ed6e9fe2bcbd6ca7425dda7f99a1b49707f4ea1c555395e6c837cb65a8ead9224f129d3ea5)
(k 0x2d8ee348ea9d2bccd0b72c95e7d2ac748ca4496e4e986164b70d2c33750ea70b62c99a26897619ae57a345d889618ca5b9065787720c872dcaf294896c91a9f))
(b 109
(k 0x7fa24831d46940caf2220a56f9f4832bcb510a891a5e6d9)
(k 0x6bbfccd0215e6ff1954a70986549f4ed364af244549429b912909da57a341e685245523f906448694acd72bc991fc3b4c6888d295a3e6f95e850592da253abb)))))),
(b 155
(b 111
(b 109
(k 0x35cb125c9b2347b01b974f22d83a9c4d53ccd242a4c1ae594c8fa388248ecdf484853553614c590b43d1c435354d28307678a16738ce4ea367c8693e5e642a428f)
(b 125
(k 0xb94ca5c35d3290c3413934a153abd13a4291e34936939aa3ee1f19)
(b 117
(k 0x14925ceb3749904bbdd72df08f338fabd)
(k 0x388fe819324929c4d8fa46964d52f47ba065eab6a5a769087b434eb0930f8f633c64994d9a4788fd3e97e6fa427aa16dd034a4daa7394e6e9ae23cfa6998285))))
(b 146
(b 117
(k 0x4cd1eeb1d6999e24ba4286a4cdf0889e271205033d67a02ac55e2892ae663d5036f89720c4db6c5f8697e87)
(b 105
(k 0xe13ac7723c6744c7f2d4266fd37d06b90fd58a1a4b9be1756a4452140d3e9317e2e8fe5d972538df2bce28a90281881c453e87)
(k 0x9721c8f2647f2e4712d4b13741c4f14990e10a71124eb375032ed2ea711119c77428b21da66588971dceb19c8323ce29f)))
(b 136
(k 0xba9d9ba348f1f49729c53a1a7cb5427d2e10f0d3f4bd4e9426aaecdd)
(b 156
(k 0x4cd153cd0f06721d364b90a1fae9214b73cc25d5ead4694f371214da2e75afc2650d4649f7e8ce5eaec1e2995c827cd23f942aeab4ae9be8da4295a6cb74394e44d7b03)
(b 166
(b 81
(k 0x222e715f85c844cdd256ac737078a75d25b94e4bafc27e2e8893a86a4287b549593323c27d0e55c86ba5a93a4ed334fdf2243334f50d3a53f27672f5)
(k 0x2bc8d2144b9ea5f9f427dea4e90a0baf5355364bc84355364293a4bb2c27e424ba8abb1365a95e5391125d5a81))
(k 0x27e4269a3486c0c3b93aa0a1abb354bf3e44849d438fd6e9eeb694e4cbd4354ad439fa8883d5264ca06ad25ca72de7aa66478874baede681))))))
(b 143
(b 121
(b 108
(k 0x11149d335847343c266f94853f1334416d0a4990e97)
(k 0x3cc653ecd11648517c354ea389e60f742c6b0f1550a11ee35ba7c8d2bc7190ea1242879a25b9024283bbf4d538da62268f24e2e5aa6c33c7775889a365b485c62f88543888b8ccf3552697))
(b 141
(b 108
(k 0x11afb38cf143d133ac25d4d71a06f942cb5)
(b 109
(k 0xd3224e73cd454fd0f09321da64bc6cb51aa4ac912de6679be487a0679a2f0b)
(b 114
(k 0x3d932771cc8315d190e746ae4b5133718e65a99c8d9f273af42266678a2e9b9ce9fa16eb)
(k 0x3b2f487126439e62f90617a5f4443b3ba643a50e3b85b33cd521d2eaf2dcb505b9f526338f67e83a6074d43a84b9))))
(b 146
(k 0x12eeb2e4872d47124cb12148690aab2642acf6758eb24e328681a632ab43a6c1cb213ad36256f946daa1fa88cccf740d229f)
(b 166
(k 0x74aa4f3274455d24ba14b71212c92e93a6c45daa90a169f1226a8d225c9126d76810ab4291549cfb3ce4211b152450b3cdd25b933354bf39cf13f4e941cf30f387c2d3e71)
(k 0x5caa49d2149916a69af65ca169f2fc9712b5d92e4da224296e86a0681)))))
(b 125
(b 158
(k 0xa386a067a966e144d254ac4ea2681a16f32ae8593a7292279897274e126c9128c9f09b4393a628ce1f8d63d8fa27546d595c1c49cf333d0e16681464bd1ddaa09d33b8cbd0972b93a876399b0f)
(b 170
(k 0x3f4d53ace93751909ea5d897d8205bafb99946489ea8bcacab10b4894659859cce56e1021dfac72ce6690a32e509733cc5439d649d2b4cd8e4099b0f)
(b 164
(k 0x10f3cc4e53a4394e21d2eb31074567287a1aa346ccd0758390d46d0372a4a21b3742de6c7)
(k 0x20eeb43ce585a1a6aa3299899b1d19374eb0dd3aeca9ea5e2a27c97375594f4ef3551943636cf3cc386368382f552e1464b128ce531dfa6aa26d3))))
(b 113
(b 170
(k 0xf78abecb7334eb28c27dee40b54e92ac146f73ad266d93a4199e4395611749a151140b842ce1643893679ea7ca1a7498ad1)
(b 134
(k 0x27a5c5b35cb91c26a99e68a1caea2685a1aa097e719ea7e84bbf59e93)
(b 197
(k 0x21af33dd030d57996e6d99adf0977096662a327b8f3384d1439fa5ebe46a90255a32668fd68a1acf)
(k 0x9337cf339cd13a5110d59ba560eaa89e6d52acb78aa161eee33752b689c27d0d141dba70a226a93e8688ab74e1205be206e12b4cd3a511205f33f))))
(b 119
(b 146
(k 0xd363a3286a649137cab0729a22ba1cfd2e6325a9be86a6c07113d7e4da1dc29f073639667e8914ad0f4f5d6729a246cf1384bf354573450e97)
(k 0x13a5986ab1d0e5e972609b662b7c256b36a888c3cbf0e959b4475b567e354b360919354974cccd384bd27e42f90e36397e6ab4c7087db1cb327d11435aa8791a7a9ca6898af1))
(b 185
(b 89
(b 111
(k 0x7f4ac63a4431e46b713ee52b4f3099639664b8ad8c9e66e97ad1)
(k 0x27dc27539410ead2a50367b44b713ef30cf699ba2349925da2839e6b3048da6b14c9364f942779e64ba863f9ba1a7472459e81a2ec7))
(k 0x4f52b69b1c1a33d69b3d0f395373cd21234909ba56a066991a3a4d33c5073956666837e1e9ccfcf145c3dd3e5ab4d8e0e26ea7cd12ccad0ef879a24b85bc3d1e838fec7519d4c1))
(b 191
(b 89
(b 153
(k 0x2043c5f67a9f226c913cdbead2d479902489620ae97464e53ccb6a92f44b936759ee6e97aa3)
(k 0x83a6c851036dadcf30a383a227d837d4707444fb558a0bdde6dd244e525648881b9491999e634cf75b9ea7c97a27e81cccf939cf33d5bec7))
(k 0x90b8cad3d4f30fb41d9edd39438ce74787db3cf5788e36996ac7048c85664e8408e6eb1ecdd314bd5492639cf908143bc4d33055ad5))
(k 0x1a2f53350f234e511b3ed1379a1a599d6d5))))))))⟩⟩,
⟨⟨(b 141
(b 143
(b 109
(k 0x1c5470897ca6e9590a748e210a44b8d1f858faf3079368ba3eadc039b8d4a49448f2508e291)
(b 99
(k 0x1ce6f1e48f225173d4572bc9924cb5042dea8699dc6439faa110b388da2491a5a8aa9d11b7b8897c9da349d2818b915ca11bc749a421a9999dc67d8587f2256aa5)
(b 89
(k 0x97394291c4af2144492e389623fb441c6f34b8ce4997a6511a33926a9a16065156167bb8d4ab7)
(k 0xe206732a3c694693a37aa4bb24ca1294b92bc3a616878a9274bd6883c9d2af2a4bd1c4b124cca08f79aa56e8507f21d4a4e8d2688da3cd1f2e4b712b83a2e82b9d5289))))
(b 125
(k 0x974c9426528c15e9943c3c21d126f97a36837e3e874c88f51b944364a768d2a3a6621b157284bcf4bd958971a61e91)
(b 119
(k 0x112429aa654cc692b44bc3c9d27c3509f3e932698f533ce734cdf449d285bcc4cdc642a1a74932d1097479d23f833a14691f4553cc614ccd106799cad1291)
(b 167
(k 0x256bd4890a6f9a4e52dc54a0e72972a3852ae501284d35b8da1ea69274434de7aa952289)
(b 95
(b 191
(k 0x2dc73aa4e52d4b92c4912849d1ca1ce499f5424c91f5496a5c9a42a942439324e952369222dc67355ce8f0f533cfa4885b9229320c9d47da67c972a5)
(k 0x34c9112283a672b19e257334a4d3719eaf33c434d0a739e20a15bb4cad2a4e73e972d1))
(b 185
(k 0x1a299244a941c9f2b53328c2ae7f6995771a0651814ae369a4d1f3e4b928ce78aadc264aa09979d656e519a24897a0fe51d650139e672b)
(k 0xe5244a55ec1715479a56519944ad2ef7334529f26991e73aa609339e527ab4deeb7)))))))
(b 111
(b 125
(k 0x879ca959a4bd37cd925cff13e4bbbc27d3a3e8365329f1ec913b5063f97a42b5c0ab2b374c343d2e869fe810eb4b8f64c9ba1b4997f9ca3b57a8f)
(b 113
(k 0xc3344d90f76c9826b97aad1ee852dc1fead3e8e2418da499025b90add)
(k 0x4b95a859a21ee81344c37f9c25b9ca959f46f9fe30a661322eae44ccef204f74b9f4d75696e6a83ca64970f23d91a2368fa025b4b9f49d0534c8e2369aa6b8b214ad542d210d4d2834fb64ed)))
(b 91
(b 125
(k 0xdf2a4591bec3434cb29d073fc853542a4f69110a4894225665244a16a9ba61821db2f943ceb244dd30d5a97)
(b 117
(k 0x21f2144b54d130c7d0eb0f947ce76aa1ca744844bcd5e5c986609225b850adcdd3ec547c94e6ebfc4992e75810ef97898269a2425d1a7d9987abcd0347d0f3e5be1849929dfed9)
(k 0x142cb888992dd2f484ff4accb3e9da578d54bd2137caf3b52b34b343fd624492edd40c1f2f7294a94b9be559ba5b9fe850dd4e8889947f5b9fe81881b644e942438fadd3886ab7cff2dd0aa7)))
(b 136
(b 109
(k 0x44a450b2acaf105374c353a167c95ef32dc539ba5b8e248bfc81a22749c26a96ed9)
(b 113
(k 0x4ba0c3fce25ba1cbb10e6c9a25b8ca7d0d95ea342a4bb619aa1c4d56e88abcd2b3fd5a890f36e9865596e5e90e85)
(k 0x4861a911b54a5c952d52dd0b15244a34ff2845490a7d2bc18655499fe559223495e07d7cc84c333cff49cdd454485be69b551246ab44883e5aa8937ce92f4ff2bcab4e8fa5691a4b9426e9b2bb)))
(b 146
(b 109
(b 99
(k 0x12b354529e67b9725fa66cb30cff)
(k 0x32c7143d112b4c310a56bfc4b9860933494a5d568b210ed529483384e2d918653a566a852b64af42d5a6585d1a4a5384dd20c8f2acd529cc3388d33fcef484f915f0136d0af3))
(b 117
(k 0x1b27d49b7caf23c799a20fa55265b287a5c3c8ba3e9265590aff24416c1b2252988e2d8b224a94d124506478d92ac6ca66869fe2c922a533848bfd72394ff2e427b1f6ca1e799fe872452689)
(k 0xd2912ac7f9561a26ca64ab6e986579f448a3422497489325898646aeca5a1e799fe1aa89559be4c98668a1421526438d6548aa364c3214af1b4870d52e224ab1114bb652b3450d2bce2a7)))
(b 156
(b 81
(k 0x1f4618dd3fd4aa716ccd1a49123421d424e92e3e94e4f8438fa5fab54ad90d94694e4293eaf)
(b 71
(k 0x61954d92dd2e7d2ec9d1b2569ba668fa539da4f9fe5ba6499986728ca74a3429cb761a56579c25d9d285)
(k 0x1a53ed93fced0f64190a15ee148aec5b9424c90a3fd227d1324693e48a56539fe768ed3fc9127dae11ad927d5e79)))
(b 166
(b 81
(k 0x19b1542d2129c2bd22f10cd9596eed087c2d2b4853e74b2c789ba14a9326487568d2579d21dead2bd1a6a86abc5211e50b40c49a067d4fb6428aa54e5c6579ce6b9f2778a9244bf364c34a63eff)
(k 0x4fbcd153b50143cb745c27d6e32a228795a74be415a89799225b8fa9093e1ee9f65b9c2dd26549965d93a579324b9d2d9057b8e1a09993aee3eff))
(b 196
(k 0x4355a7490a4f99ccb29cff06cb04ff5693e9912174a1a6f9fe8714e86a166c85cc15be206d13348527dff290fd7f9bedd09f739324895e4b94e6b8cb3fd52bd)
(b 180
(k 0x16f21434af3e494c2c27deed905cb4652ff)
(k 0x20a9abd449bf4bf37c4a6169ca568aa46e33fc659aa6b9d25f8a727c8d214bf356467f921494e348d3919a888d2579832986b9c13b356ba92829ee5fa467e97af9)))))))))),
(b 170
(b 112
(b 153
(k 0x113214750332d2b4549095e65bec224a760996578484568932ca79693b05)
(b 181
(k 0x959b234ab50b32c3a66668a3a7da5421d5a3a8b25b90a90986a7)
(b 146
(k 0x1233ed0d624449fa85a1a5f09f42e3a7f92782a4286d04256e18290e90aba9e8909a61a08749b752127c9130e172d)
(b 111
(k 0x23a21484d93aa7cad1a42b91e42c291953e489f4b31412ae428e93d7f92295)
(k 0x374288923e92121cb234a9c9107d7f90e7dab429c67254b64fa1a999fa7d9153fc215f69f9fea737d2b0a9a15835fd176ec2ceb1d)))))
(b 94
(b 192
(k 0x86a0c7f42d2b3fc67057666757ea8a869be85c74d5)
(b 232
(k 0x2ba758ea4267bf4485aa8ec343ed9eff095a9e666f9f6479a303)
(k 0x96b3cfb3540ab5398669206667dc0c86a6695ada7fa467ed0414f3333e1a7d9aa24ca927ca781a0d1d11d85a066a9fe7da1a2427f234cf3555e97)))
(b 166
(k 0x127512a51d25c9baba9094e8bc3491bfc1a63a90c2c6a9fe57853abe3afb)
(b 157
(k 0x454246cf689173163b0b11d3f98a51a8267bfcd52e426a9096d7229cff518ce095b8527233ed2767895a9dab0503ea5d464f9424e8fe14ecf2ccb72c49d25ca12b49f28d26fd)
(b 121
(k 0x182d595c14d12451d19e9ba3a4fa42fd2bcfb)
(k 0xcf1ab053f45395a489823da3662953031052d8e660a7a5a9fe09d39a0aab2a42da0a8bd24999f682db5728599c20ab93488bb84c73a429e0b339b905679f615aff2d50b3ee3a415ab19))))))
(b 182
(b 143
(b 153
(k 0x274225e6488ea40aa4b527c930fa549225a91e4e93f4ac8f1e50a4faac225224e92e3296655902032cacb6891a50aa5)
(k 0x4fddce507d9d3379097a4293e8d0499dc8574afcc713e2dc8d214913953f74c0ccf))
(b 179
(b 181
(k 0x54b1c0e2a597bcce5)
(b 202
(k 0x18927d2d43483a46256f341d27245233994212b073eca749d563ccfb49d0b2f)
(k 0x91c652b29d270c7374fa54c512ad3f4a93e9389529cad0a14a9465395add3fcdc4bd3e6b90abf0dd8390a1bb47569a261922cf)))
(b 134
(b 113
(k 0x9d0598aa5b1cdae8b40ca92849706a9dd0a4ba94294dd7080b72f2acac811fdaa93)
(k 0x6e838accdd859aa7d0976a86acad3e558fe46abc6e90a08552c849f6aa25031c244a969fa6683a2a9c819d3a66b84ab50485225170ab5197e81bce56246e10a551bcd1741e1695))
(b 146
(b 197
(k 0x52d05723ba370d35472bed2b0ab6ac9c3552672a5618595b84d552966949fb2d)
(k 0xa3a56999c21ab2b4565a85a0f3104f95e75258ba448d551cab3454e07f5c926e14acfc495335294e052a4e5ad541e2a3961612654c8cb91572714e949663386aaac913954b2d9f9f43b9528f))
(b 197
(k 0x93234a314a48b55412fd2914a86a6693c6c1ba732f5272d1aaa925251a5a99a4eb9)
(k 0x14b06aabc5d91a1a93cfc8925485a56216a5374d579a8e8aa1a4dcd54a4bd9681fd5ea514a931ec572e6a248cd54ad473850349e7e7d))))))
(b 158
(b 186
(b 197
(k 0x77039a74b5948ce51ae41deaa39a4ca115a348fa5b93b1a4931dd2a6ca1cb30aeae4e694a76939c23b9aa60a361e6ab2dc912b465224d93550ea5)
(k 0x2bcd91260ea5d43906469224492a14aad25c931dcc740c953e8949dcaf36583370b994a2f0b11d4f98e5699e51a06b6895214a321ca731cad28652ff))
(k 0x51a2a95224d527ca713330467a4ada5e829d57215e41b28552b04a98ba528dc0c10ea528ca93062e3bc2caf1e656a0e51ada9b9225ea42474a32b40ff375690a91a0e63922a530e2eff))
(b 179
(b 166
(b 146
(k 0x4f9f6dd2552151d2750495ab49130d07)
(k 0x122c741c4f8ce246dd4294e6192a4895a0ad95cdc15aaf31a7a548ef2335c919cc741f6169b92a6ba565392323c9135c5ca54a750672a307d4ad5631895a94aba290a5783baacaf28cf2bf))
(k 0x484dd21ca89b65f8bf56ca52f5414a67267a068dc34127236e82b5bacf28d034ded29094e4a4dd4841ddbacfa8895bcd27486361bb634a4d946d370ab6e93e5290a56afe72fd))
(b 155
(b 178
(k 0x56b3d1d4dc428ba4f9d2469473f11acb0976794e4f91a51a0627f114ad034dd63569f41e72b3753ec102b50f3946a06236f33ed11949ba1f5292b41a55aa340eba22261a4c8d28d9f21)
(k 0x81c845391a79a22518b1c752323ccb484e945d3eeb12946d3e568aeafc9f4a4a330d0333e430d))
(b 156
k0
(b 185
(k 0x9ca8c25c9f374fa438e965aa29084d59edd234a3068c8d7ea09468691b3940d214a582fd45c4a5e683ace63a5611e48c8c244fa4793123d395056342c74cb4859eeb)
(k 0xb1c75072aca748410eaf24dc27da2214edd2b4af1dc912c62a222952bd2b46ca790bf50304aaacfd41cd57599e03bcdd1a52ba5034a50d8da56cb))))))))⟩,
⟨(b 143
(b 153
(b 115
(k 0x39c24593a441d0f4acf149d3e5d9d2eb2f48103ec9cee4091f03)
(b 109
(k 0x5ed4b3dd0306d599f244c3c1a5d68191291049d74894e60a73a3281a1a1f5f217b829f359959d6f3)
(k 0x15cb9114751546d1cc8d2f42ccb25c95e3891a40a74890814b91a488f323434a457a0d26d1cd12a924cb52c43d92e38a66248da3392605ab3878eb4887b4096a9b)))
(b 125
(b 171
(k 0x27cee54d85771ac5b3ec3a4ce4e932b90654b9427493e8712b46caf276c2bd12e90a1a5e9129593eeb)
(k 0x2222f89afb275274cd0709f758813d92e5ea6c2be32549124e92e5eb1c215524e89d41c4d44426ccd562e48772ba41ed8e8689f758eb5e863ce4b93add291))
(b 181
(k 0x2cc97234952ac9110e739730d156bd21441d56879ca46d0b79a7c2e6668384f9e4694ccb52450b7290a093c26df0542de64cc953ccc724525215a2e9)
(b 132
(k 0xaf4abac10ef94546346d564e9e650ba43a5f20e6e9165e648a7c7b)
(b 174
(k 0xeb0914a9a279a231920b0d4f478a3675a7ac7214579324e95255af44cdf295a72489e28da7c7cac29997268890bad6a1571546d0d9c90605b5cbcc9124cab829e2e9)
(k 0x8931c972bccd244852acbd0957d90a4886526d8e0b582b1dd21ee9f42c75ba50d2d5e613373c34f331c2ccf373a5c79af42d88a72936559229f949192f4eb27d0d3a4549424fa16f32ae828d))))))
(b 185
(b 111
(k 0x10d384bb3947b30cc70bb61a5cdd1a25d8ea4aaf4374698e9ca958fa229e69f)
(b 125
(k 0x46431dd24f986869ba5ec94e5147639c2384e987a1a88a0e2cdcb4b3cc919c239cc38ea2283a562249f489e6eb)
(b 83
(k 0x25e3ac730c8eaf507384445a30d20672a1e5f82158f3929cdd3c63ae9)
(k 0x7d9f9a6c73bcf3334699d65a8fa429229530c19da23e93f0329c3a526a5a7a818f65e9fc0b374a9c7d1ecbd1c503689e66193e8d0a5b853e8c9a2799d21a31927ce953a1abf))))
(b 176
(b 130
(k 0x46a3aaf22515090ba5a2f540ca323a19cf52a5c243a424f99abb)
(b 165
(k 0x87848b62a9d73f4c54b26268a9629c751543d50ed12467eaf3cc355d643c542550e709e6398f6468f36ac8414e63d1cea3ac87444917093335543494fb8e925355e6bb)
(b 193
(k 0x5d9868abacd707aa9daed1044c56424753710a63cad4b45521578aea1c8919c8a9ed76d5)
(b 207
(b 88
(k 0x4d91315254898ca4d946489ce4098e61932bb)
(k 0x384953f414b32a9cbb6a92a63986730f59c85dc4c691f5aa63a1cd718e14f1135c9f13e732adaa68976890ee212d5254c730ce62b8195aaaf26ca7439a297))
(k 0x25656e114395a1eab94eb19ee9fb54246fd445c287870c445d90e53b552e689134b)))))
(b 170
(b 113
(k 0x1a481454355ee0635fbadc2ab0fb6a9023a8e23f976a3a46a0936939ea819472b1c28c946619128693327d03435aa375d31d21a8ea6688a4251a56d1)
(b 95
(k 0x15f331fd1963c74e9334e5344729baf530c4663a999ba7499a92a1e21e9f619cabb095bedd63d9ee90926d5)
(b 125
(k 0xa386a2a63146879ec87a7c12e813d9ca74872923154349f30c1868728cf64fc3cd34b0fd395c28a92e30e1e7dc6c5c9ba6a85cb1c425ba5c94693ccd3d3d81a522e14f84cdfa3317c8715d2f2b)
(k 0x619ba5996a8c9ec4d9468ea5c8ca1a749724f92e2667ab1c978aa3a0d24d9467b11d70a7cd11369795a544d9d24f8f5354bf8d92e18f192546a98e9f958749cd6aaf))))
(b 164
(b 125
(b 94
(k 0xa29d2c730c3a58e4f9e66920e79a6674a1b1b0f34b9d2a7)
(k 0xc35091f4b18c6b12c9714e544e52c523a59cce904b8c7392289f43ce53a4d2132c71cd1253ae447512a5a328884e6325593e9fb54c3839e627267224a725e1aeb))
(b 113
(k 0x1d2f347446a3ac34aca30e97990d51a2295b44448f322a55499726b9d20779ea4cd75989f44521758d3484c14350ed5)
(k 0xd528c4cd5251a5cab4644758e26c7b1cc936aa250d27c3a63a5199a4492e909a209f51b1c9795a5431cea748973a51a4f84dbacb92ac4add679a7c870eb2d90ea58449cd66973a5aaaf)))
(b 152
(b 182
(k 0x11919c931aa0e13bc24e62d815b55269f079b554e5d95e8d952e9070a564254870a7cbf19cab28d1b2a5767b1aa152f35da2a818fa4a946bd)
(b 184
(k 0x2bcd504fbceae9fa1e72aec4ce4e889aa449d3210a36a98e7ea325ec543555e146bb3d9262a9ba538bb18a49b547f44857b557a12279aed374a467176798fa4494e5e8ce49b54c531d0328d3f2b)
(k 0x8cca60eef27cd54dca74451748503091708bb29c894544ad3e8a9ee660f6bb31d1d384d10c63d9271b8c8bb484dd09595e9f709a31b4557afd)))
(k 0x126999729722451c643cc936aa7c35d4e5d8f70d))))))),
⟨(b 182
(b 146
(k 0x1e68095249c4cb9)
(b 176
(k 0x1dc1dc8f2d8fa4b877898f6a520c791cc2bcb54d9624f94ec9031d2f4928dce4e9ea41af44189b1c4bb27ca34794e11e492f53ad7)
(b 186
(k 0x1254b972e73252349d3908bbb546d71da8097335)
(k 0x8f3bc20749c7847b9cb99a9ae8b9e5131725e9ae898dd4d4c944c2e53689c0c9f35d460e733b24b125c9d4d493294d7598973249d2a4a54d51312e528f24193ab934d8f41))))
(b 194
(b 154
(k 0x13ea329ccb49cc53fd4145c10b478f27fc5d465398b0d2743fd4a73b6c21e2e3b8b127d065397a529b62953af9)
(b 168
(k 0x7fb14f933c505724b9266e966679ee7a90e1a64bd04f93d57b550db51840546d96290e49842ce27fa959f3d07cb654618a975d98e7a99713)
(b 175
(k 0x59c04e72fd3545d0d0d9809ce86a8c67051bfe02739a6c712e1b276c06aab0a269a94ac533c6292e1db2789a921669728cad1dd9239c835e9d2f9)
(b 147
(k 0x43c3414ad9519ea5e98e86a0667c04e939c11f136c9d2438a325d9232d7af9)
(b 203
(k 0xdb3e4f533c21dce8099eb91ec20d3a3b9525291e4b8d39eb1481a027f92e25c9f1414bd25357cb241aa3da1c6aa66973fc9f7ca6b13076d26023398a6da268b9ea21c831ec671e419ce21da3df2bd)
(k 0x1726da5c9f33cb319d194f43ccf2205f233b248cb14e91136d9aa7a98abd26a7a88723d215e561315f2859966f9a680880b64df32d1734e7a04fcfdb2f90a326db257a2a53b6e26a5))))))
(b 192
(b 166
(k 0x1b2738ccf90cb5494a4990f5d054b2d0a5695e6b97679216658d25d92b0d73896e54ce5012bc977688321cd77c895b54b728d0331cbb73a3ca0a6e2dcc795a66f1)
(b 136
(k 0x3bc52a2a76bd4ff2eca72bc2ecff364ce76b5c970f63c91e33aa47f9e2399524b8f2b9)
(b 176
(k 0xe72f4ce898f6528768f11340a1c97524c1014d46674794a11ea34194ed7)
(k 0x6ca2aa52e4e72ecd33fcc135c1da8f3fdae7ba2a909bf0d1da73a1a789be3c9ae60acc3d5da699be19345739e28695519d411e4e743572c7))))
(b 190
(b 176
(b 94
(k 0xad0ad8a9be5387125cdf29daa5ba04d13a4db08f769be6aa067ab1c5794a3b9564f94ecf)
(k 0x106b507d528f648939274ce8f0b61da7aa0c4893e2399d1e3d94ed725c146674792e3db042ee8a10acf529d239826d9ea52756a60881a04c729d2e0ce9b2749f33cc52ad1e77))
(b 212
(k 0x3adf6a924cc54f43ad527733cc13d4256ed75a82909e66099f01434d70b990ada19f019584e90643bfdaedb)
(b 218
(k 0x216cf434edafa94eb0c73398a75cac3fd469598a49d2b3152133d2f76c04d705b4b8de3d890bb47d33d2b29cff529826b906db05ab2e2a628c73acc5859b6ef)
(k 0x1fe95b3cef0935287b9dab4b652b2bcff6d97e3b98a2832142d1577b7d01))))
(b 186
(b 154
(k 0x23270a9271bb49c93e58891bb50b4e5214794ee74d4478a74652f0719fa6e5dc9c21d023c91f21a48a52766a3cd0f49d3508f42c6672f9)
(k 0x3ec54c143ccb26e8ca7627f3d3064eed42c5b573210f99a9e2919fe85a4a2929ec9d192451548c36d0ead0b971a6a7cb1cc176a5ef739c0a57fd15c66c8877c9212e5ce609e2d1))
(b 198
(b 176
(k 0x2dcc938ce927dce8f314832f4a509b314ab3ad1e4e8852d565529dc8a9d6959fe5ea0668a1cc1)
(k 0x769b6879ee6ca2a78a6aeb37cd303fd463ca3c877983cc2cff638ff31cf7759b6e733c71a0621ce36dabab481dda2d33c4d9628ff1db2b375033ddd627cc53ad9f01))
(b 180
(b 214
(k 0x515eeed146819b6354c72edd72b12b7598a7fa726dc64529032958a18ecb3c4ff3b5d70b)
(k 0xf995b8d4549cc5464cf196939fe56a665d847af4ff92863cacff8cbac242f93b4eb465ea7399eaa82dd9275cac97345e335))
(k 0x10b81b8cc53c4cf464ed3ac10ed140dea6b852bd48735c9787a4e1aaaeb5ce959555256f53c4978c81ddf6eb2962af9)))))))),
(b 101
(b 84
(k 0xfa39a143ecb63e942752d4157234292285a664ec0c4d5f6638e296a46ed02d9d50a48da221489489e6cf12d28a128d9f63cc472aca19a848d56737584fd42290cc749463ebf)
(b 111
(k 0x912ac7681c556798767d95894478fa4d242144593065647922769fe8513e5ea12559ae6091e75)
(b 132
(k 0x33a8424556968862e8ea7323c388ae2f842dfa8f89ca23a94287)
(b 146
(k 0x8fa0c6711c0fa977e88e418ce144674896b2d3045f)
(k 0x91274d727cc11f4409822c8fa2d9fe851c211c5719c9d42821af457489d4236db4b8a146d225682b8b32d1d50e849824e8429232d304cf030b24390a57a5a3a8e24b98e21d2d2d4754893aed)))))
(b 89
(b 153
(b 196
(k 0x4ad5e511478a9953f47443aacb527c4b4ce138f31ccee43a3a8926e90a7e4e4a795a2a8e9055165a5b)
(k 0x1119f9e655abc96a22cb15f55a8e8e90279a6632c8419ccaab9022126b99e3a99a8f1513580a2e5f9d68488340517a4815e3a8921e5b2b))
(b 132
(k 0x2145987116c731b4491750a9728ca123c3990ead075194854b96e2f8ce0ca711450e5091e9f)
(b 111
(k 0xb64d27c752dc8548410a834f92e3fa030b)
(b 146
(k 0x2167248a22a6a36772b47092256cb48ea220cea921dde3fa462429719c839683aa14d1244ef1f)
(b 181
(k 0x56954d14b96cb7204512ac28a44289225910a709a288a66489d436d8e5391e4190e7f0a94785ecb52267)
(k 0xdb3ccfb47cc720c10e5d4f966488470fc59174693f95a63906408568fe8f24427e5a2d8b2a1a14cf1d))))))
(b 113
(b 90
(k 0x89028a14e22e8e6408d241abc8e9b225a627f9b48d890bf4f147c695153a80a1c024a15124e8b234c844e1217ea5c8103538a1469258215124f23a429d29d2bc053214b91242c7cba77)
(b 94
(k 0x717ec0c8516451224154e2448da40b541c52e42b3c269aa1a9c26887704b3b9aa0884e5b13c1f15cab4296e75)
(k 0x354ef212b4368e6578a62b8be768b2679ae6083aa241d5122e91f414fd5345d2596cee852041cc9d4f825a14ee408e25e9ae83)))
(b 93
(b 95
(k 0x1fcff1437f8d228a16672427fbb4c325c591daa5a22658eb52e5608f6519d3930c1c9867790b544ae920ef393ee3e8d94b96a6acf)
(b 77
(k 0x4850b45412339205aa67b2ca312255902669466382053b2321cd78ebb4d9)
(b 83
(k 0x354cd30ce92ac6a9fe51364475fe6ca568a91d4ed1176d8c4adaa81a5e7da4a4f8a230dfe6cd2c95a7268a628ea2e659e27fc2c1446506557c753e3f94f2fdd255986051ababdab21)
(k 0x1aacb174304d721dda1445d194ed2fc7f1b59685a3c90906338672fc7f364ab1b4c5478ee23a653a54b364ba17e9f354a2af))))
(b 109
(k 0x11d2ea1c83083518ce3b8f64b90ed93fccb244518f66ca3a5b93a3284ed46493a4d92fcd5478e1354b7284514391d194cb3fd2275122338ee65a564adaa89)
(b 117
(k 0xaf4790643942812441d691769b26928c4eddaa7a6e9584ea1c274ec5d23cfe23eff23d9e1e2af15e348b23293a8fc85aa89)
(k 0x485029d1dce923c2233f6595e8ea1676a44578859fe7548a56478485da8ab5512712dc32caf34848b54711fcff44b1ca3075288196427f0ee3f8ce9133d122c946b3)))))))⟩⟩⟩⟩,
⟨⟨⟨(b 125
(b 102
(b 91
(k 0x574acaf4f471c6c509dc71b04df23275aa4e70655795a619be87)
(k 0x7b13659946479f4790f6a91cc75136c139c5990a3acf2af079abd8e4d8329f56653a1c1e4aa1a98e33cc726cc33ccba0f9709948d26d6677))
(b 94
(k 0x2750a4fbcc6526c2229b3853e5594e4295acf37c7993661a042161e72a1a3d9e6749beb30e5509326f90a2b5361f2e937d3ac7)
(b 98
(k 0x314608da4d90a3b9d22726d86954599860cec32754674a7c2055a4d98e4c841519d259a327b09d3b8d6568bebd)
(k 0x7b28c1e5367998e759464090aa90794d902154672cc8d2a477264a317cf66fa8437cee4698e4f9364c85ebe5060ee8527cdf3c9469d))))
(b 113
(b 111
(k 0x12120ca93fca139cbd35c85274931a23495ac1)
(b 146
(k 0x21d370d1dc0d93b983194990610169b64c3439c4222d9428ca398f2419869f2a4d10c34acea214f109c4b6c966385333c53d435a297)
(k 0x37cf2c32dceb344812cc3a5fe859f668a1a7596670b8c710b34b91a429023c8e627a7d1dcc137d051e51b499aebf17a14a851cc7911b7f9b24da1db62f58a3fcf34096703)))
(b 89
(b 111
(k 0x5bb44e53ccad31cdd0df619ca7996f1512e2ca0642834a167ca94bd4f9be2671b37dbad913e4293668a96978b290a065484da958e404f34cdbaff)
(b 146
(b 102
(k 0xe51949f2149b3fcd9384729b27095e3290a0aea5689c4c304350e716ca2a909fead)
(k 0x42a6cad23c2b50e5a8f30d0e1165364295a15ad9264a5868ad2948f21cab2a5fe710b14c94a1a6872c41e5fea9264a54d9667b09356b7c999fe6e95a2ad86329c213733384fb40db29f))
(b 181
(k 0x16697214ad2f49f3ccc738469a2b330e5639e6df056b1cd143826ccec73cd4a5e932ff)
(b 174
(k 0x133414f12bc3cd5ad9484126ad31e2adf)
(b 132
(k 0x46d0d2dc970ad5b92e793e4df079b74b7498eb1e5364291e7127c2169737dc2b3)
(k 0x9f164ad30cd90d95693e639bf41031eaecb8da8aa69f660a7290a2a12ecb454bd7c91542dbe374f327c857fb8c71))))))
(b 143
(b 141
(k 0x25d39414f91a481097729fe79a1640c0caf04f9dd265292e43880a1d52cf10ba29f24cd0d3a4bd8da72e30e98da0af5)
(k 0x853a4af2ac9933c748d23c90203964333389a4976790a9b0e3428364e22e9ca9b67a7c3490246879c0d2e111389a5365b843d36e34f887c44d10f2b73cd0ab3))
(b 119
(k 0x136cf364c710edf136bd1d48d1365998e13ad1364f34284cb64f346ba421cd923cad31d9e719e69f08538c8d599b6798ea4098e484ad31cc123d9e97)
(b 155
(b 109
(k 0x62d2c19da67f9863c9e70323cf90fb818f23fc4b304511dc7923c69a66479a4e2cf038a9582698963c8d324c8d1e44b349ae234750e233a563c8e65118440476799a51ea3)
(k 0x38a74dd2648128c1c6064288a2c9020ab0321472609461a67b3c4c128c6791a4c9e2479467134a6c1e6794dcdb0696dc0c3fc4234b3d0e043d74d30d37c971ed370e582ad))
(k 0xe95998e4695a51867a94b7375113a4e54f852946850e360a06518da6b87285ab428d8e9996e74a7dfe75))))))),
(b 132
(b 184
(b 82
(k 0x1e61a909836d23d4d05782c660655382cc6608f2258af27c9728c7e27d1f4107732d3e7f91f2308f6a9c26c867aed0d3047923c633655f39)
(b 94
(k 0x28263594bb48d4d08692ce27f92e0972b8d31b12dd2364ff32c0b09b428d24fabcc78921a508567f93e4b891b65414e4c76d12a5593e3fd425d92e678f277)
(k 0xff57a6c9f046b5542599465393ec9344e1)))
(b 166
(k 0xe909fb0a6a749dc9709f3a6b24b8f28709f45ec29c827d5f23339d22bccd384d91f495b2e6a63)
(k 0x86bb4d93fc9f0c15792ae925c3a6c29a8cb4d4ed3847d43bf44353608786a6d427f9224a92e5988732d3e5194ec9)))
(b 108
(b 184
(k 0x1393c8388fcff1554d27c9631a1cb5414bd05d8cc16139e20af9c82cc65a89611d391d236d660a2728eabcbb28c912551e73)
(b 76
(k 0x16a548b62590eeb46c9c95243af4c14147f8be3984f954bd28e0a448c6d7)
(b 208
(k 0x969f3f406f053c82a2d8c62fa9a7a8fed73a4624e69c87e2d8868fc9687)
(k 0x10eb2a1b393d5054c51b304d70b62264b1e4bd4395e399821cc9f5a4876b8dc4c48746d051fc168698210e828f22d8c74120c32d666a95e538a72353e518dc7f6b89749))))
(b 212
(b 76
(b 130
(k 0x11e9f26c870f5579565198cbb3bd050cb3495e3eaa495)
(b 166
(k 0x1fea90638c8a918c774fcace90c654bbc4fa3a99855ccc91749c20c674aacf545d152a5aaaf)
(k 0x15ed90a6ba4961dcab27d0d28c4fa3c951b21829f6a8fe4892aaf39c24365365991e5d90e3e9224a886b54e921cd150946c9)))
(b 84
(b 184
(k 0xe927c6c942d5234434f2389423a576659fe4ba1c65a3a1b33133c915d91e61a6e1129f09f478c634abc88a9daa73)
(k 0x4d4384d95d9da86812c56868dc9743bf4d503a8dd62509aa7a96a3ccd5465494fb241aa7327d213fd5e12b3331c9f959deeb))
(k 0x2d95eeb13ebd3240630f8b6af5e992f503982d7aa9)))
(b 220
(b 84
(b 186
(k 0x26e99874aec978896a48c24ed11a8eb5c0af4f94e73284c984a0a29cab27dae6096ad5)
(b 207
(k 0xd73248d2ec7340c670d5bc9ae8ca073133c31c9f29e3a67857cc4a7484c1455aa4aa060e6d521d77130c9989a2449d613ed5234cb33c951317d8daa6aece6439fb09)
(k 0x79b64bb1637da4ed548411b95a5d657d986226d530e4e778d5364833241ce126491a67a5ced88d2c1e65d8e2fb344c36c9220e6fb35c0be56c9485ab190f364a6e48a06388f3325aae9)))
(k 0x9f16cbd45cfd43419d7a1b8862d9fa53c6c0588d19d7a6aaa42bd3654946538b129e1a3cd1d30ce128d3ed7))
(k 0x2dbac7a93e58af4a72a4539464d8e212aa34fb5c3d47729ef24f84fc65616b8dc2d84e27ca323cef264b52c4c65481fd5e9b1aa2da7c4b2a5ae67)))))⟩,
⟨(b 168
(b 124
(k 0x8db2d150bb4b851b14f38c87128c2528d8da4285bcd3e74b644f9d3050d751a2e98a0628aeb94a0aff)
(b 100
(b 212
(k 0x839ff293ad0b3f50518c7e86e3996a8292ecf0d39e9d25ebd4a3)
(k 0xf532cff34ccf1b26993e6585a9ddfe7aca4454f53fe528598a3199289cc4899eb051e65a9664b98a5ea2651c6c0b5949ddb265a2e0d29f18d31224a769a0b49))
(b 212
(k 0x146d97e9fe8d98cf54a4c9079aeccf4150b3fd157e91b5e8377587eb658a7711b7f992949ea13ed93a4ff75a0a196eb3fcc74a4d34157a67)
(k 0x1ea5499c1471b42de67ab5cc9046d3ea329db267b15051fa8a86b899bacef29315176c9821de0a69d24bd))))
(b 192
(b 124
(b 186
(k 0xc6eb3dea2ed42ccb3fc355c2a5a628da2a859827f996af0ed5192a90a62d704da45da72c14d1)
(b 179
(k 0x314fd414d749c769eec74a503)
(b 193
(k 0x2eced515214c50b31ccb3d4d71467e9961ee634e5da888c4d753178bad05)
(k 0x4dbc4f7304cb35d050a37895e65a0a3ad0b40d054f9af4b04f9aa51badb227d15254af4446ab1c35692eb78a068298333))))
(b 132
(k 0xa7454ed28c1fed37ec0cd71ae76a0a859e2659b30d0439c4f20d986d44cb3193e2569f435e2eb)
(b 100
(b 182
(k 0xc53d50d27cc1)
(b 174
(k 0x2250332d15434ed2f4d90bd4353688ce51903661a5ed453327d362d898baca74351531dee2669b29da359)
(k 0x2c4f127d114353d3aca499286876b1d15435fa9ea06019a8a935d4c5397598c5450d769fe3fceb27de2870b328dfac1)))
(b 92
(k 0x152c7161829368aa1a57af4a344c7692a8ab5c76aba98895a3cceb086e8a819deaaf2a67278854c85154f4d710d09d5e6bbb499bc692eb0365aa5d98d46578fd3c51b34c914e5054f9fec5)
(k 0x8f11e31a7a43952eb46cc9314d3414ff)))))
(b 178
(b 212
(k 0x21c9d28cbf31ccf0bf7999e8a912238af493fc15ef34f99e7f8dcbd07759a66449fe2a97ac50f3538c6598f34f87918cff4d90b3fda25e8cf1e667a7d152f62293)
(k 0x16d8a9f21c6362446d0ebf0ffb4a362228d96c3f1cd3e93414bd06cc0d3e5794e40d19154894e8fa518f614e3ea7ca35f867a1d1b1e5053047b224a8a262c636449da6349d2477))
(b 182
(k 0x1333d4c194a4d13314bd0f34f80a5e8d531552998449cd133a47b60d2477)
(k 0x564a905ba49924990e81aa31b2fd31027eb2c58da263390e4c51b44c89ba4d1464226524fd652642d13454cf3ce72f51ecbd))))),
(b 111
(b 179
(k 0x9b27c4053e9923c202338b52a53816984855687ad11069689f20c578f88325db648a02c32820e3073ec858fa5a23e8f36ca515e02dd)
(b 155
(k 0x14a8f10147cae3c9f29711ebd29c9906ea5d725e903374ad52b7c8194eb71de7ca265c91b6d869296020ce8f25ca5216df4ce3e9f)
(k 0xe56faecf13e4688e2709cb2127cb71ca798e13ccb94052541c5a488214e2d19fc2c194c7859ca2068fc2c4a96e4bbe5a32b1be3286faac976e86d956df2f5863892315)))
(b 146
(b 102
(k 0x23eeb2043ad024c8aa5b038cb51f2b49e4f9cc29e02c505d2b94e1fa6a62a1c3454e242d127c9b2aa3e48902930815686f488572249136cf9388bea5)
(b 109
(k 0xad2accb3840ed365689938b64c70992b4476c99663986208d620ad33bcb94050af3)
(b 158
(k 0x20d36e316a5895a39a4c6c8e2429fe40952a5)
(k 0x55a1c992d4a7091709a272a945895a5a9b6244b526d4a5395424d5a4c9522b5226193626ca9264f9294719265c94ab538bfc2e487548ce478672149111cb952a1a2143fe7642ab50d29d2689))))
(b 141
(b 125
(k 0x224970bd5495ae537c91)
(b 174
(k 0x17b0b46d05454f10cb72c3442e7277a2e8d9f296a3e80a0ab708fc15e6839cadf)
(k 0x1ecbd151cf0b1649b37c2dda6829f26fa34af1e6959be839a62370743488a1af965826cab33195471f2b73950d2462a1524b942568f723d6e4d9544b926509363cd3e651ee99a4616e3)))
(b 101
(b 147
(k 0x42cc525cb52f410b0b6996a55c0cb70e37f9ce5a9e30d048a94ab284b12dc977190ef9)
(k 0x1077f9c4910aa3894a4b8b2f30f3569365d90add2dce50b18189125cbd27cb726ceb3c833aac973cc91295f2cb))
(b 136
(k 0x5b955365492ed92b4a72443e4df9095e95825ae1339c4f385a2af514e699fe619be4f84dbfc816e9ca70b8c3653e68a3430d4e729c242922bb)
(b 156
(k 0x30c2055ad92bc1c536e324421d5a4b9ba4893ebf1360b72a9329b2949f29db24092272c0c0cea14d82055ad9384c34b922bb)
(b 166
(k 0x5bb2c91485031457a896d90aa48a06ff3c42edce709b27f9ba619968105ba7d9680a2a9091f7f85499cbf25df225cbf2b49f40dce79)
(k 0xb2e319d0329c8d1336cab422af55694e8691a65a0a909ce818525a6fd0e786a02e32fc38ed282959738e7869be7fca424dc618a9221aad5645f2c4ce5f89f234bf4392e4cc7cdd3cbccbb))))))))⟩⟩,
⟨⟨(b 125
(b 105
(k 0x8ba3e82a567b0c60fcae3f8d68727415d0e42912408fe3c98409d208fd0e588d63ca0a3f8ee6d14243896949224e8ef9ca0a12d6d3bd05a68fe67)
(k 0x4aca1338ee869928095a739468297291039d2230e250d3255e144e740a5c089438e71f3b844a1c731b421cee75a147f579469d))
(b 89
(b 111
(k 0x345524b9725e9ee9111c9f28472a023f9a2408959ece52690a9b)
(b 146
(k 0x80a1c912e4972b50d3dc4d92e9f2c412291a1a68a6d6a56a4c48d36498ee4888e3f9de7b88725c931cc910e21d8ce89077a38ce9e9fe3e244b552d0b3e65aa5)
(b 181
(k 0x49ab47727c19d4254c7d172c42852305033b9d42ef1fcd10a237d0b2d5265ca5a4fa940cf1f72a5691a1625b05346769b)
(k 0x10e4ba7c9112297a16a13344f9424981dd12a127c42a94af2a45794252a44ce4bc749b16a4b95a8e9ee0ce875097247c1ce3e1f8bb37475413dc4de3e91ab28da5a488dfa099cf9529927f))))
(b 83
(b 109
(k 0x949de33a45011c5052249d21c2d526828f6439344ce0695a3a7b8c22dc8725c91289127708ea153a4b8e2af)
(b 117
(k 0xf281a3a3fa744095e974dca3026884de911a215e974389e3d9023394289)
(b 111
(k 0x933dc512a4611ec971fc81)
(k 0x172288da338f65b8ee911fcb524c18902a12c448a5221c71408f22c8ee399263fa6e818d11fcaf42cf75042b96a449ee899be3c99a85ca434676b6aa28f81e6e9027bc750a9d))))
(b 111
k0
(b 95
(b 146
(k 0x1a2930ce5c96a9b3dcb10f3244ee57a7c91a5a98a529e92604995a14511668e0a6934b4871ed3e869eea5)
(k 0xd14290295a74ad3dcb71234295a2c8a2a5068a1caf4dd3a4885c945374d85c8ef47252f71c45aa3a7ca82a599d4a7f))
(k 0x345d24993e850514e94a508fe91204f70a5698fea0a529b03a4a29d42851489520ba38922871ccb11bc811e59e0ce39cdc97204910df9b9ee9b324feaf)))))),
(b 146
(b 102
(k 0x27cb515c890ef2b9be59a1a8093e5a9f40e25711cfa358e63693e09d013cceea7)
(b 82
(k 0x1597191c3fce20a9c247cef1a53e489bf2d101949ba7b93e3fae4808fe51b04b11124a962598692253e86a02344c35396a77)
(b 78
(k 0x405d68fa268308cb75138fc14e309189b4c404f64490108c9b414ef4f94e869bf29)
(k 0xeeb140411e269e8ee8f434df06951842b8d1f48c4fa44c3404779fe3ba02869be9b5a94c5a83d4fb1f3c50544c7b8c8ef405057f83d4fa3bc7d1b0452d20dbe7f))))
(b 111
(k 0x9f3fc0ba9b5c847d1e2e8e6779ee450d6751ee859e5214f84fc2cf5434c1404f31d48534b64c702de471f70a6679836b1dfe8aa54348b7344d90851cda2ff5c98623ed13dcc360a9c91)
(b 160
(b 179
(k 0x1c4c52b4d13bd153a527079374faf343423edd799d25693652a1a7783bbcda295)
(k 0x7ac55134044558e808a7869d6e730447ca53de2a87a1adf16660a663e9123a9be8a81d6567b9366894ad363a1a75c2c2059a7593e264a125cb72958e4d842a7c9726c959a6949ee8aa1eb734566cb))
(b 174
(b 166
(k 0x10105bc053e8889f3bc8f26ca5053478f235c5ce2409d2d9)
(k 0x4fa6a1b2798094e9c9bf29099c05b282c7cbd02de1650a32d3216df949725e94ac74349ea3e32c32cf2299c268885da4ced3234751fc3cdbadf9497ab30df359065e94a1433d1fc4369a0ac5))
(b 97
(k 0x7743468b1465acd0131c3653679bac39de6629661ce9b43cef75d040eed932de639d8e11180b64ef75873b456729)
(k 0x77bfce7254348ee389e473434b30953b9621a4774eb1c1ee7d628b92cde2659fe8294e798a52b469254a72ce0220ad3364ff37c6fa2680996c745c65ace527f))))))⟩,
⟨(b 125
(b 76
(k 0x10af326cc349d0740d0512a4e92279942519864c93e4924e7d85cccd274d93e42a0e0f67937d8648d0c28d7a8392261cb423e794793ae9)
(b 130
(k 0x63a74a936c9b1dc9f31408e7b478ee95)
(k 0x17295204a127c9b29cc31723d9b2a30de409b66792a1f2d738cf23ba64c502b9ec834d91e6b8d7799d2dd31c27d062b94e4e97215ca74b9d22028f93cb935cf2eb)))
(b 160
(b 101
(b 163
k0
(b 147
(k 0xeaa532c7929cb546c8594a5396a49bbc25f29868f94ce265e899c052d8dd3c0de495293a3b93216af33ed2d3394e1dd272b)
(k 0x256fb12b949de8f94a5abcd0f2442d53687a56c5932489d3330f94d88f95d1b79a5a8691f74b2c46de67d9d262ce98fa16dd)))
(k 0x7166abc8140d2709190a1657ab4f3374a30f3418ea749865195e9f0529245d20499c0d9a518f7568799c4a33953e10aa7c04f36e9f43cda22c9f6568f36ea064f838cdcd73bd86375d2a7))
(b 146
(k 0x938dbbd131ecb93acc51136e8ae9598a8584993cb9255d70107d334c72b48a1fca929449a5c4ba54ae4f84c90a7d2bc752445d25c7b20e49a556a41dbf1f)
(b 181
(k 0x25aa1be4e74a52b3ac3adf294bbc798f34ce52b6a5a74a4612ae913363b7ca748d4a3a52345d7b1f)
(b 111
(b 113
(k 0x8568bdc49a4256ca4eb264951375c9aedd)
(k 0x1ba9b242288b2389ba126514f9d40f69f6190a5e8925294f294eb47cdf2e4f7639170a5a7c05395052d36dba7d1de96a0a9583cb5da21ecd747c82ae49f24dba95))
(k 0x2159a749badb3e42f5f29511f52b1c256020b93c9264ac05d6339ce86850a4c7f37d0b39d8e8bca4c5)))))),
⟨(b 141
(b 125
(k 0x16d4d92eb90a6a75ce77af4fd1224095e1caad2447f4d9fa87091878ce4391210b394e936eb)
(b 146
(k 0x3f4ad23ca919cb92d4b107d7ba8c21c9a919ee44922112eb23c5121caf99a7c4389bbacf71f6663d9ba9b)
(k 0x10bdd3946cdf1145d14443936448ce5a93e8c8ea6ecdc1f5264d90b37d5b3e51b438e737c9b5ec0ceb)))
(b 111
(b 157
(k 0x14726cfb2144f9f69991e753cd071323a8ad409e63faec3dd72a70d19184da6666569e63f92e5091e7d)
(k 0x8533a6cf71aead2f42475b464eb4da5e7d9e69988f3dc932f49ba1653a655a1d553264853cd193ed3e1f7192748f0811090a79a64bd4cd76d9))
(b 146
(k 0x215baa92bd07244d10cb90a4632d237d9ba375031fda24883ac6721d3ecb176dd3950399a0e9b1236e9de868df19c993ace54ae668184990ed9688873ace53464ead)
(b 181
(k 0x16e4c8ee6697aa2b6ccb1327999681344c5)
(b 125
(k 0x6cc9c2b5f6811361a9124286eab502db41c913149590a139b7a14892449f3c897214215af39245334098af3)
(b 160
(k 0x1369090aeb10a3c849eca71244f34cdd6cd394d13148129c20e717598a539028d8a746de6dd)
(k 0x1d29b2b4a71c491314f30409baad439267490a4f879274ad21c24cfa4b93a4190a40a6c912166ea7dd6bf))))))),
(b 109
(b 155
(k 0x39b3ca30cf569860d629c7d46690976781d4e2451a546a5)
(b 143
(k 0xfa4aadc9d2148590ab324438b3c1a4f58f9a6889ee678cf7794a1deeb2cc8da94e9444f771bcc399ee888d60d6b7478719cd4ac7)
(k 0x1e66ea9c1cde68785bbdceb0b1a47999e11f0b2958e34cace50f763a0a5192a202e35050333cc319d1e0eaa330d4aff)))
(b 89
(b 117
(k 0xcf68a9c166b7395a2799870b14a0caf742d6e349ba6195640c541bec77aa072b1e63f99e63a06ff1ea37c976797a5ba1ad9)
(b 112
(k 0x31c1a273719ea3a9b2850f563a44719ba279b29709e599ea8198a1eadf3fd0132d8e7f)
(k 0x3b5a8e671042ccab725d8e668ce6e92a6ca84c32147f07f6e8eb254dd388ca1fedd4298648aac215ee10af76ca0e6696e22242bdd8612167a5cb768902a7)))
(b 134
(k 0xd1519ba428f274a9c690a75b90a51acc8d0f532d0a3893a728dd5b9461ff1f4050d39da295)
(b 124
(k 0x3fa549d31c9712a349b2a30693992a5b8fe4b889204957fab43ddba889de389020d6e733da2a7)
(k 0x256cd4ebccc728c74a9c1eea3639fe0d2cd14a7a9423a9fec72cd12468e911a52b1c75214cf65a44d9)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x4000000002000040040180000000000000000000020000000000, 0x40000000000000000000080100000200801a0050000011000004000010000000000000) ∧
ClosedState 279 (0x800000000000000002000040040180000000000000008000000000000000, 0x40000000000010020040180100000200801a0040000001000004000000000000000000)) ∧
(ClosedState 279 (0x10002000040040180000001000000000000000000000000, 0x40000000000000000000100001001210801a0040000000000000000000000000000000) ∧
ClosedState 279 (0x10002000044040180000000000000000000000000000000, 0x40000000000000000000000000000200803a0042008021000000000000000000000000))) ∧
((ClosedState 279 (0x10002000040040180000000000000000000000000000000, 0x40000000000000000000000000000200843b0042008021000000000000000000000000) ∧
ClosedState 279 (0x2000000000002000040040180000000000000000000000000000000, 0x40000000000000000040080100000200801a0040000021020004008010020000000000)) ∧
(ClosedState 279 (0x4000000002000040040180000000000000000000000040000000, 0x40000000000000000000080100000200801a0040000001000014008010020000000000) ∧
ClosedState 279 (0x2100040040180000001000000000000000000000000, 0x40000000000000000000100000000200801a0040000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x4000000002000040040180000000000010000000000000000000, 0x40000000000000000000080100000200801a0040000011000004008010020040000000) ∧
ClosedState 279 (0x800000000010000002000040040180000000000000008000000000000000, 0x40000000000010020040080100000200801a0040000001000004000000000000000000)) ∧
(ClosedState 279 (0x10002000040040180008000000000000000000000000000, 0x40000000000000000000000000000200803a0040000021000000000000000000000000) ∧
ClosedState 279 (0x4000000002000040040180010000000000000000000000000000, 0x40000000000000000000080100000200801a0040000011000014008010020040000000))) ∧
((ClosedState 279 (0x10000002000840040180000001000000000000000000000000, 0x40000000000000000000000008000200801a0040000000000000000000000000000000) ∧
ClosedState 279 (0x4000000002000040040180000000000010000000000040000000, 0x40000000000000000000080100000200801a0040000001000004008010020000000000)) ∧
(ClosedState 279 (0x8000002000040040180008000000000000000000000000000, 0x40000000000000000000000100000200803a0042000021000000000000000000000000) ∧
(ClosedState 279 (0x2000000000002000040040180000020000000000000000000000000, 0x40000000000000000040080100000200801a0040000001020004008010020000000000) ∧
ClosedState 279 (0x10000802000040040180000001000000000000000000000000, 0x40000000000000000000000000000200801a0040000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 112
(b 92
(b 155
(k 0x19ea9274a72049928c7d073448ea7a8d6819aa62813ce2511a46d0a5469f)
(b 179
(k 0x2b55ee330ccf28c1f5ba3898e7488589cd73a4c14a986539bc9f0c7488ea4f94e5103b398863888e3a8a90eb4295a5311c7167a24568c7334fa388da5794e7f)
(b 185
(k 0x67b74cd3cca327c1127f489524f95ec7071c3cf5639ba74842a252b689ca95)
(k 0x951e63a51b68abce53c412a7335ca9449824f94e3ec84cf0514895e328fa5393e7b8c531c533e4953accf44cac1958e11e651fcbd2dccd3e9865392a36ccf09139b1c1b6a9959e6fb19eb53ad1315))))
(b 108
(b 90
(k 0x3e4db0d5408e2638ba4798aaf)
(k 0x204b52246f2f4431823a9c6258e33793e970756a902328e21d88e259c67f83555ef932c953fc9f338de51a3c1f2e328d1e3a9324b9520f357b549f40c6f28d0a1fe6f1d4d532d2273))
(b 156
(k 0x29d1534c364fa4aa8c6722495874a449f7f95e8ab8c789f25393713ca76c9ae1125390b3735c917f9fc445ee8d91b7f93e54a1e08999cf4fb12c448dea94b6263646f1126c9cc7b46e1acf)
(b 180
(k 0x1aa89254970a34dcc73565a23c7f28c972789baddea7d0731d47b4287fb1ca34792a4ba7c478e259902c10eb4793e4b8f610ad951aa431c957f840b54a94b97a57)
(b 76
(b 204
(k 0x2b4c50893e922b31c49f3fcd907aab5127f93e1fd228998654b3c4ad0a1fe74912d1489ae95)
(k 0x2367c966e33acc54a47f33c67bbcd32a5171be8599e6c9d6f507d3993e4c8fe0fadd354e927cb3479423bcf53ac4467a4f5ea60b3d121133d284f33052b1f))
(k 0x28cfa8f8a91ac511ec1add25199e5b8f72d488778ea6a86aabca26197a4ac7ce34b94257))))))
(b 76
(b 108
(b 154
(k 0x15986b8d134b4db4e4c12728da2295a1e839fee7364f51668f92a62c141fe82a152b479427097a6c8fe118ff32cd5464c3364e6f9)
(k 0x4a9e4bb1fc8d20489074a85c6599767f873a557a75a443ad1e3c92a44a7c344eb7ca3e6d902a913e749fe629ea6487c90d0d4550b44c689d2ff37cd371abcc1))
(b 114
(k 0x73a3e40bcd13454cf0bd6c9ae7fb6d030ff3665ac516e1ae794f95e5d9d26d9de196793a474b64ef46823ce51eeb)
(b 110
(k 0x7aa0696b2c96b4c96be50d11f4891ee736c2465ac504a9f4bb32cd99684aa44ad73b242dd0d6591f828f3244b37398a6d9b229f0d4ad192dc4fb65f2d7)
(b 98
(k 0x719321a27fb355e1fecd488faad07c9fcb72fa5a738ca5781f5c636a54c133c4f3150a18a73aecad25a73a5522ab21621e352acc3429767f92a196f93fccf3bce7488e21d285956cb30d6e9f)
(k 0x8527c3ac953c9ae3d91a4c8e60f2693bcaf2f4d71cd3eb1)))))
(b 88
(b 154
(k 0x385f27f9b283284364bb798b13352a6a89935546e71fedb)
(b 98
(k 0xb17198a5697a54a0c28dba489aa658b3374a34f8dd54c040a395b1d92254a31b57ae7)
(b 91
(k 0x6e9624c9f4c139cb3254ab2d41b5ce60a84899066d97694a0a73a3ea9)
(b 77
(k 0x20d3e4aac4a12b47f3044698a449322357a234892663ea9)
(k 0x152890a32b4c73552d3e90a4fa5c7f39c2a5b62b9965aa442f63e699f2658a9325292f60217aff7389f2450b20cff3648094696a3e4f942739667d7b9b64d)))))
(b 82
(b 108
(b 154
(k 0x3650510d1594675b9d2d36d1342c2b3139499685b8cc504f4349f466827f98a8f895af4993fdc6f9)
(k 0x4292a40b9c3b13ca7364d111a639fe4a9660c5278768f5da4409eeb254d217ae309eeb47a7c3acc534902a9073a02d53fd297598a4a8963f8a8c34f9101739feeb315c6af))
(b 92
(k 0x1ac8f4f4366a27f9de579013e50d47cef37dc6648ec27c8f5193cbd0eb519fe408a63c94e6db5c3e4bd47cf26d87ccad1542c44b64bd23eff11dd6a9304c5)
(b 68
(k 0x38bad1a6398a51aa49508ab8cfa659b24a9765983dc9a689f54e1d6519355210127aec474a47f0e7799d6e333d5e97)
(b 60
(b 114
(k 0x7ca8cc74a53512e4491aeb06cc45d651903011ee6bb6cc5)
(k 0x23415ae37f837546e34f97a2bc4f92aad2ccb122aa373a3cb51fcdb05794e4f28e027ca721f2e3968f33fcdb60857b54bb2049529d2928c08df257b8dce97))
(k 0x2fa7cab29c9928c2bdaa5199e97304951222f91a5189e3784e2aca309cad1c46f4792a071967612f82c18ee319427579464f4bb9c7f0959f427569665396a17aa31bd524f9aedb)))))
(b 130
(b 92
(k 0x1aaa92bc8f03cb65528d2b41e55e488a663a643c95e278d96d98a4796e6392a9f)
(b 108
(k 0x369fc97027a146f0fc4b368e23fa3ca9)
(b 98
(k 0x4f97c1f0fc25cf923a0a4f47c16e5791c913c8ea3e8d6368de2067931cbb28c9ee7)
(k 0x27caf7385191c3f17c8915c238be0c83e829a28d549e47f0e72b8de0b3279f43f1d46f15dee11a57688472cc6b1fc7105f6c89edb254739b64a9662795d5e97))))
(b 136
(k 0x2343f9223690237a1a4fa8427cbe8f06ecb4fa138da959fe8f8d96da5c09f1da3c7f10d465b95a5794e8304f479d6549662b82aacc4335ceb3fc813c859abcfe9d)
(b 142
(b 108
(k 0x4093e3cc041e65247946e71fc0574ab2e368aa16759a61ae68a55fee3)
(k 0x1f24f1fca105f138a65a8f22b8de46c1aaaf408da4f93d2f0135c519222444f28d1e2344711a7195d030fcbb28c9f1bc4095a4f836b2d66539464f4bb9c07d6a4792e2ecaf29c9f279ae83))
(b 154
(k 0x3e9523cb9c7f1293c8fe9d04fbe5524a9c66da0c11e811ac79738fe0ff054e8465f2a9419b64f)
(b 160
(b 64
(k 0x1293c8dee71d68f1fc5711cb508147a74db0ff5a96e6f93e8304d4c8da4f84f91c9d4787e1667d68865a850f224ff40888cad0d3ec22a8520a2285bcc59b44ff2d49f0613c902368e275c3d5e97)
(k 0x244572846f1ac5f2d47f2028d88095c47739de96a5c25481488d22d49717d5e9d10b3fd2b488fa539821fe9d25d5e83))
(k 0x40413f013e48154a3e6d896298f24ea0ce71ac2763e7788e176ff809ce8f0d9779ce224449026ca1ed542cff33c36cfa41902bb8f8f33fc4095ed927ccb43e0297)))))))))),
(b 186
(b 164
(b 202
(b 100
(k 0x37c90a1653b4490983110957f9da6aa1705)
(k 0x12ad73c91a40a0a9d26c35d0246a84bd1e65192a6890275a5c255ae4d92e5a9727b088b96724fd11769fe90a162554205e9b2aca1274f206fa79e4c1539be87))
(b 154
(k 0x3cd0f3952f28c95074d4e4a8884ad04b390d3c3c8670cb829db493ad1e25ea4afd0f23)
(k 0x57a1cd14e421e46999965da5f494dc4aaa29192111f2368897a653388b8ca4aa257a5e9ca9e4bd334e622bd02fd37513ee4a356429ca1e8ba6eeb)))
(b 180
(b 94
(k 0x3555ef12550b17eff3e487a469aa7299a52d90ad204a72bd212debe4a98e10a4aa94a716f212bea216e56c9d234ddee4d55144d4f4953f46d214a622ed)
(b 124
(k 0x65bc4ff3dd050814e9464692a5395e889320e6c75285d1e4a32552eed)
(b 134
(k 0x1290d542d464aa94fd484d1444f7)
(k 0x3fe6682c94ed20a76c9c2955f212667fa4e9ba1e49dda7ba733d4a43e857d3d92498689f4435290532ced5e9ef1b111296367f9ee8299e24eed3fd21354cf364bba8a5277))))
(b 156
(k 0x70abcf1094d7dc288987213dcbb39426e1e6396e4dd21619ca43ce588bb424ec7a8a4297a66ff12740d0a204f72bd5a749762732724f354952f4cd2988946d9)
(b 176
(k 0x1db3548555514fb087a2a8212fa2a8287898aac6dc6414ed43d331ce6a7eafc25f5f8d94190a8e8ba674914a608ee7e90f4bcd14846c9daae9faa4c450e45d113553549daf39)
(b 192
(k 0x35cd9414ff1214ddda8da0a6f865c84ff37d059ca0c1b35f529fe242ed3650ba8a0a1e4b325582930ad6c9ca659a24aafc659fe4953549d294dddab9)
(k 0x35cdf3fc545fe76a4c25299d45fe6f9dabf079515fe9ba369a92948d4512f3576ae4396a26f8345213b972cb8d9ae4950f444136b9a3c85db49))))))
(b 192
(b 156
(k 0x43ce73e4f10bb255c32b3dc2b4c72556e9eaaeb397a87a22729be579aeed2224da06699463c47d28d0334d5a6081e532975db645058ea38c7999da81a42939eeff)
(b 166
(k 0x78c3ce74f4555e2a8a7a222d54adce971396ca1680841aa5f24adcebd065c9e7278a2215ad932e56253334d53d85888bb4cb4ce42b7)
(b 176
(k 0x11e5e90ee74e549054bfd1e3fd0e3f99c830ff6b94a629be32c834057a4ad334dcdfa4ddc31672649ce6fd7421d6e5f93e5e9fefd)
(b 136
(k 0xff1be99a829ea561aea521e72833d4a90f5859b27fa069e9da0ef81b7cf543a4c25d527f9764fa429595e7a876bc4d33fd0f010a77692e999037f93eb9)
(k 0x1fa82ce4f137c77a6673a0a9e9be3c9fe20ae139511344d93fe83030f7a5a6685a566f9277f8e742cbb3c424d7aed1da94bfeaa13ecb07bae56eed088bb56e95b9cf124e99a56ff37e82c7)))))
(b 180
(b 179
(b 202
(k 0x242a73749f2ec10af727e8291ad295b1c9098e7b9deeb09b7b9de4ba566988dbbd054ad6928d26cf)
(k 0x3ae5745153a7a5e99a8a95c6d050cf68aa272899d6e5690c4c63a4a959d63b64e89cf476890d44c7759b6629762e4f74bd6d3159f23))
(b 130
(k 0x29d0b2ec315aad320a72a2257aa25b9a65dbb44f8bb40cf93aced4a84391aa924c951298d9f282a7d8ecb)
(b 123
(k 0x1747928cf337423dda3ea5690996eb0ed539b2c510b47926508e342d3e5693251b1c12969b1e1690a5621ceb659ca95)
(b 109
(k 0x2170f51c9ba1665976f3216e50eb9592a519b662cf41c63ab2d0b6399e519bb33)
(b 102
(b 207
(k 0x959bad943d212bccd3cce540ccb13679946bb0e7689d66e9ca95)
(k 0x829f3130fda0a8a979cb1b43c21d0a6798a7c9d739222878853c64282cd479a16759b2519da88a4e365b6182a72bc872a59e82ca42571b6d92a255d68592b629a33d))
(k 0x2ad2acb42cdd364ad264bb1965d9523e946569b32b))))))
(b 176
(b 198
(k 0x1d2a53acbd3b4872561f4874cd215b982295be345febf0e190a66db0f6719ee43a6a75b9c6c93e8296e5ea6690a563a5112f5334ae266f9ff39)
(b 194
(k 0x17a9fa5f113ecb0a9a6dc9c486969393e49dfe889114dd275e879a5d37494d93fd2774d04689d2979c26a8b4c4e5677859d549d7e86da5d8f275134bd5b39e6b33)
(b 190
(k 0x28292a56f33ec3f6725ba5e9aa57111b6909fabca6aa6c9c4e4bf5692a222e333c8d65a065d98f6a9fa6dccc2bd667f9966081577765cccff4a9b6e9)
(k 0x1d2af32cd92f499a921972792a43053fd0342c41642a5a5e819d27ea8e29a4ec3e4e25ca49fa2fcfd4b9d73312f76a16908fa759b27eadc9d0d15792a5d8876588f6cba62335))))
(b 156
(b 194
(k 0x21f1148ced484ef49d330efafad2a8a561b3534ae926bbec959a6799767896e909d29287da225daf53d2dd333a5b2fd28299a5691a4e13371a948735d21a88e319cbd21ddeff)
(k 0x43df67ea07294d488a1e6f9da739fe9cc8c257456c9a69099e28291a66d73ddfe10352b65213fcaf3bdbf13))
(b 164
(b 166
(k 0x47a1e147517f9f723)
(b 171
(k 0x1266bc8428f2142e0a88ca555074cd539888a4ce529a68bd4a66642d3740d2b3642161e81a56cb2ee831b0ce7b9f682a1e14649c150fa09ff23)
(k 0x3b56e99c44fb3fc34616829ff230bd8d865bbcfb5a652aa9be7f9d29ea6b03)))
(b 168
(k 0x27da66f9b27fca475a4269c4c524b9a08cb4e59e7f98b05099a8cc537cc75c83fe5271b1c3fdc6f30d933b149e9becf9cc6d0b)
(b 160
(b 194
(k 0x43cb949cff524445eecf2fc1d35fa0a566f9ff034e431d2187a065d881d2d2149d2b4cd9648d214a5338582fe8ab1d053953dfef3)
(k 0x74c2c90b7cbd4f49cc8ccf3fc3fcdf42e823fd9e62a56216d33cccf3b4506a2ffb4812b3379bfccf48d113d67313))
(b 212
(k 0x93679e6fd3a513314bd37cff)
(k 0x42d6ef548cdf3c527691fa20a7b679d26fafc4f646898af5a482ad29f226df4e9133f4f321cdf5f97b4114140c4ad3f112f5fa7498a87a266f8798f6cf314af13e279826798a6f97b412a60b49))))))))))⟩,
⟨(b 212
(b 179
(b 111
(k 0x4d30c8123cdd41463926ef1ba6392ad1)
(k 0xab2bc751224aa6e4db1c8529c9f434eb095749e62c8fe6192227caf63c741369d7598a0ef7499d8e408ee61865abcef4ade6bb02750e9b27c91759a21bb2b2bc7323de6bf))
(b 155
(b 186
(k 0x3cec677274c114ed1129988ce5d88e4e9aa90829d9f4948529454f33d51d3b97f11)
(b 171
(k 0x35414edd2ee56a69a277c644dda25d94e4c519474a757ba488a5289a367ea9a60895a32653548504b98982671b55e9f)
(b 166
(k 0x2bdaa77c65333744866695a3a9f2f4484e2939aa77a2ae9)
(k 0xbd0d55053695a2a8ea4e77a22748e909d74aeca325c7f2f44ce2234acea59d25eb5662c509b9987346d553bc99bf513049a6ca798c46321f69b4acef0694d9aa1c8c2073348c73144e971128d3ecf))))
(b 143
(b 165
(k 0x1a293b1c545d63491e829df15355110a6a65118aa3668823b0b274c52f5351146e0af3)
(k 0xd19ea569b2ad1104aabe2a8da230d2ed0b1266a992869d65ca247a93a75a1649af52f24e29691889de59a1e244e563a0e869d625688c2d1b4bde69f))
(b 152
(k 0x70cacaf474d10d5a5a1e839a29ba3ac515e449aa53890a56e14fb3ca30d18595e4fb1c33a3285a22479d2f315e126a126c9d2bd1215ed57497b15)
(b 146
(b 109
(k 0xceaf0e5399728798a49c14255c279cad1d057a7f1170c84889111f48f2546d24c9b7098e6e9df0b)
(k 0x67454931c2a7304a92c4d523ca894e909de88a36630e65c8af2acce5891e890774997643952519366291e97088a9e2a1ca9529c8e9ca68abe430d))
(k 0x4ade6932ecb942c8728d0d))))))
(b 132
(b 194
(b 88
(k 0x18c8f4faeccb1f4ff344d90f28192a6889579a2a86aac1a2f33e922a3)
(k 0x40cd9434ff3f426ce24b9ee349d2598349ad3e28ca72cd0331a1a932bc4b9ee4f8d232cd94d8ab68867a7c972cd1532cff0c16ac355e87))
(b 182
(k 0xe90694f9fe1e69f3fd4e8aa4c1f4f2598e1518348666b23d3e7b)
(b 170
(b 203
(k 0xb6bad150e149d3e0ce7d1c438a4e5994681a7e6741464ff28259926aa8f6a5a2a51853b56060d5579ac889366a98dd73d)
(k 0x6c8af43141909966cc44f70e590a5e8caa28bc2c319927b95e689d61aaaf2050d344e6a7))
(b 224
(k 0xa78692e4fb3c6a90d15cd921a3d93669a58733654f1503adba9b3c95e68bfc464d33fde6365d618cff25c3352e4a819aed3e730634f9565192a7b67cac254e927de6136d975a7b0b)
(k 0x15e53c541115db853e519370b14b5593eff19e859e628c0e6cf40d0b91a7d21246ff454e912b33cc685a068a94247cf702d3)))))
(b 124
(b 182
(b 228
(k 0x1973728c2832746dd2f307365c0d134a48ca828aa4e8da4666a5260a26cf)
(b 220
(k 0x12b52c7b2262291b3d3740c176c795a96708f25a94f3314165ba497)
(k 0x246cf585135951519eb2ac27fcc503095bfce68594e4bd0529034b859e0694f9ca44aa2a0b3e6662a2a0a770b3e328192e07f5a912c77f8f340c81d05d389)))
(b 170
(k 0x99b54c70a7a48324c6399a4b598c446798e86bdc8bac2a6a36199fe8592a539d2869124b8f540d6a9b0971b896398ce7a8fe6796aaf)
(b 146
(k 0x44d3129c8cac27f95e2a2d942c22622b0cc53e8683653f3143561539cd1b0791a5b242eb24da3615611098e25b2c8ab2a8a369f226661a24db75fe5a61b2911231a8e33a4226dfe7b8f68699ab5)
(b 179
(k 0x45d4d4a481a427b99286a464854d4a6831b0fea1946688ce94a56819023b87f32dde7bcc427c963f8e66496a3aa5213668c84f751a1b51)
(b 155
(k 0x27c799d61992e60923256eb53527454963ad6a94d450315962897305e63fa0674c6c0d2c53cd3e519366084f914a7534c12d469999123f89f28c671fd110f23494ebb25688b563331)
(k 0xe98d9928ba1a9496a75b2ca7))))))
(b 108
(b 182
(k 0x1cc1cd224f8ac67152bd3044f88e64926628ce5ed2481894c0d15398fe3397a7998359)
(b 152
(b 228
(k 0x4dd3d40d15554545ff293d4f110e3186e219924798b1b)
(b 236
(k 0x21c7318c6704d9e4639891294a47334540e6d942e628aba43de52a8a9a89bfc318e60e69323ccf3d)
(k 0x31d45293cd030579ccc62b86e2588664cc498a668ea7a9b9465da061266923caf28d3e0d998a2b7d46dd349)))
(k 0x325154c4b542ceb304192f3535274550da889f8d96a04fbcec2869cc74ad4c132662d92b21b853abcd123c79399928d9515aa52ff07f648acd050d398c643982f1)))
(b 100
(b 236
(b 152
(k 0x1fe4492aab034b545919d124a9d27fa84262e93b9aaa728c889b26a9e67f8cf1e68199e7719c35566679a49b28e569f)
(k 0x4fa1c484791f5b285996508dd345ff2909f6c9125e9a260a1a1469b345ff170ee559a24a9660eed93fcd1539467314e85996243511dd9eb5))
(b 220
(b 182
(k 0x22ad504fb2ce703314a30539cd3e29a323f96a3c92ecf)
(k 0x6ac6c12e9b8d96a6084f9cca72d662d9086c856153962449568d921364972252b32d155ab3c8b8e64b8d94ad4e689125abc4138ae158a623851b64d5224a716a53b3c16284a727c5393ecf28ea2d3))
(b 182
(k 0x29d1528c0e6a7609fe65bcc3a596539ff0309555962399125392e5189544c7910d3ecf)
(b 194
(k 0x2ad172d4970e5355276c92a539968a81f92acf40ca31fe560b15ab3d41234a3a8a1a9b0a7609e27f9960feab27ca331da6f71b26796aef)
(k 0x5abfd23027cf3293b87ed33bc3acff3062e48497678f227cab29d4d48da60ff58a26cf3d47f4850d5ad44146018b92ea696a34cb545ea2f1)))))
(k 0x2ee56c91ccb5012e57517984454eb0a9a449cc58b24979896ad90d579a07050f613195b64a739a2a14f514ba361ed6a0a72253e7310cb5314fd25e0acf)))))),
(b 109
(b 112
(b 84
(k 0x4d94e28b64cb244ff2d4af0e124ce2289226a9d43fcd9388e65a9f4539ba1e665215b2729fe6581d9a536619743cca66a9a607379b2c923e9333ccba89)
(k 0xf644ae442d0e488fa3dafcc326c08a65478fa3d92212449ce65a8a679a1459245124d99c2490e2e8863496a0d2d9214891b4a64b88514e971344714c44a441f4696c8ba7f9c4e693))
(b 100
(b 155
(k 0x111afa14ad0ba589e6690e28f40c29d0a709aa4b8ca2e986770873496a1967140c6d3c91e1e4b519c7714cba9b)
(k 0x775a8d2e108ea5cf37b8e23485d3dcf3474d530ceea70f33ebfc20ab16a844bcd0a3c87710ba5c44f74880d31138aacb52225a974494d91ecb))
(b 84
(b 189
(k 0x67a5aeccb1a653cac3299653c84b5032b969665a670b065858ba90aa21a895994893e696819e616a7b1ccb919c8523e621e6a921449174971ce72d9)
(b 178
(k 0x1f5c2589245d1e41c6668ea4e539e65d98644a1cb9)
(k 0x439c4bb2c48524503224395c2619fe65894c055307338c8d390e2399122eccd2d6c9221ccb57984cccad9134e5474911b244b56c64112b6a9c28e885b851d4ce0623ccb3fe4e1fea92bca723de66d)))
(b 76
(k 0x96a6c4451f949ecbf3bcaf3047317e349764482e7b93627aef24278a1694cb4bf88a1cac82250a73194a926c711b65a0330b0bc888e6473bd059c8873057e8f)
(k 0x971947130c91398866295205d4b8d22734d0e4d81e5529b23cf65ac041c51e3d936588d2758156e138abd0ebf20a3c96ab9)))))
(b 102
(b 113
(b 84
(k 0x20638a624b12424de609cdd40db2689f44adaa79a0670986689741bae13aa3a133709c5a3210653990e6a986bb)
(b 100
(k 0x751a2279e68aa6e6ca161ca1cbf1e41c4ae399de319363cc651747542d211f8f2375273cc49689f47b9e642a3a3cda24d986c1)
(k 0x1ccfe1b88e3c99a608db01068d05014b4ef15a42abce60fa891954a23a68c7d0e57065909ee6c9d61c412cfa1f9fd4abf)))
(b 119
(b 125
(k 0x2ba045d09e95daa23abf4e52d404ba79a1a871242b9c2208ca3b8774890a798bf174812442e9ddaa73)
(k 0x81092669f4611aa90a34bf21c9b02711c52a2a8e8ba3c8e6bf3cdaa68a144863a2048f6ca2a799ca68a6a8690e6a94aad))
(b 117
(k 0x365213bd8921ca0b541ccfa43cb44708f859e28da429584ace7336cc04379220bad939481344793fd0b244fa93)
(b 112
(k 0x12d1266e9d4d5264811dc8f049428ee89103485b2244751945d20521668854844090a44c55aa15c894b50b1dc7b216bf205ba7d)
(k 0x42cd91012ec3711cf67598a3a9129c90e96846c452121cdd3344090ebb3baa4bf)))))
(b 112
(b 95
(b 117
(k 0x25a8729b64470868fc57398de43ae48f04f43834a3d0d3fc73244a623a4c0e2470bc532447d39834ccd0b3fcf3454fe08e7d14c9113d1e67)
(b 93
(b 84
(k 0x490ec5d1c41e70b899a68f89e0ba5513cf31c4491bc567f07d0d8667f9962b9cc6aa22a5922619a2798de65a1a375fe53)
(k 0x3daa4354f324922389cc8f1fc0fedd3549123e5a354934b43b1fcb9238a667))
(k 0x26c1fc931ddaa8594e25a8725677394b94dc44799aa3b8ca5387b0a6774d414cee6735536dd)))
(b 81
(b 113
(k 0x3847f21a5a8fe772fc57264730fe36828b450d3b9aa1e30d0ab70c84d34398293)
(k 0x126ff087429523f8ee5a8ea558771aa5c840dca95c84f143952609a4574db6491091668feaf083aad0d3362a689ca709be013b7d3721444992b50d23db20516ea4c3f96a83a769b245fe7d))
(b 158
(k 0x2e932569fc19c993e90e85049454fa56a44027339f4a912cb96c9fe379025380d27f90a0686b6523244ff3b8f69b)
(k 0x1b28534b543ba6c3e9f2ad2d421db2a71b26690a3a9862387c9f475569baff03b9fcd219c913e88e2e97e3a91e7b))))
(b 105
(b 88
(k 0x444c15fb648f404222bf3c8ae339f4b9069ca4ae338d31a47d3b9b2365293fe02a90f249896111359dc938291b23c792457eb1)
(b 100
(k 0x2d47d32c6929c485565a890b446d444c155d0730d15538692d5112c4a76c9c43854e1a4b12b4a72d5b30d11b1e4633e99618c346066e90a7d5abfc5694e129298867d364175b27f9fd6adf)
(b 94
(b 132
(k 0x889f4ad3fc444c6af174bb23c5795c77)
(k 0x25a6699c7729c21b113384854e713b867434a71bce48915c6c8aa2ed125389695c671dc116fca4175120ba899684e15a7f878a56ad44cb4ce1b8a7222a5a66893fceed3))
(k 0x15b4d12772d4888204af1904b5fe2b37ad4fe869beb92fcb123c1f5fe318f2589122bcff4792d02b8c9fe89ad48f3bc7734cfe5fa1a67))))
(b 113
(k 0x3547f18c9937c224ae871c50d1023b9868895a16a2aa14bf3de1a0299f4e6318d6852051211cad1dc6d0fa829fdbe256e13ccd54344463286b64c33bc2167d9a8958ba7f3064244a1a78b44e293)
(b 114
(k 0x3b9f46f21c89404b92b410ebb6f8ae3e8c6448f6910ce319fe3d91282a3c3c8629dcb9448876f86ac14d92d4f68d)
(b 117
(k 0x8fa5a778fe809725f9226fa1cb109e55844a1d39264711fc913397e8f11e3481c6230d3bd0b345050d3689028d9beff3ea561a27d34c8f11f0b205050fa40a0a48bfc3bc8f399a68297248c551293)
(k 0x384cd04497edd19cf60f3374e2339227d23d26b12e40c6bb1c4ff2250e588f63e96a0d26304498d01239fe852c47f1ed1e22414c69388fe489de47986688ca7d1b27f8ff4490265a1526ab))))))))⟩⟩,
⟨⟨(b 91
(b 176
(b 125
(k 0xcea91e49b162549dc9115c7f07f6c9be37daa889e648a1c23dce3b9527b0f27388e15e73284873b86cab44295a50b549b30cae97)
(b 153
(b 197
(k 0x7db383394a2b9f5363a99a61a3b152ace143d2b01952f578a996559c295abc13af1a59d69c99687a5614aad25c771663a89)
(b 143
(k 0x2cc648f274af08586a94b1)
(b 155
(k 0x12f114ac9b07d4bd1199a3c8540d4b15a0f746aa4ad29c8f398771f497529933111147c2b54a9d2fc9752e66f1)
(k 0x25e709ee99844ab48537e5678abc7894e1e289a59d6272972b51940c1965e445363b98644cccfb15))))
(b 117
(k 0x2428ab7cb74ac4754e81bfc539ced1038cae33c54fa4eb0cbf0f519c871fd6b53e661bf3904719cfa4e90e3fccc33bfe3a1f4ff5fa06d9)
(b 113
(k 0x1cc871fc90a063991a5f9dc1036c92cee1c2df1c4e63c86fa15031cd0e9d)
(k 0x1a44adc71147425dc65ba3a6fc850321440e3a7da4e79bfc45586959b2819fe16ae32747f6597e4552f4852b38503364fa9b)))))
(b 158
k0
(b 166
(b 179
(k 0x32d1d2b50348c9129c6e95a3a856cacf24e8935395ebf1364b922bb)
(b 170
(k 0x6cc3445e2aa089aa42ad8ea0e879965da24b72d497049e8699c55aa87a0e709974b1ba5d8932949d6a97e15a5dd251d2fd2e8196f2b)
(b 164
(k 0x4bd2daa53cc4cb40d1d19688cfc4755a0d256a26668ca1a81c542bd2e6689726cad3349d4496a5396f21087a5c6929daa669965ba072b)
(k 0x18c44a421aa939596a4b86aa250d25c2955a14a716a9fa70c867215a892ec26721275125252e53b550398b64b7))))
(b 179
(k 0x6ea9c2570371b3489474d923a8d9123fa06689c65399aad0dd56866a4552165551e5425794ebb)
(b 155
(k 0x2ec22ab1a9e891ab2b2fca75692b5dccc52d2b429ba2736f4ac975da66a794e8ec64a5a6a99852cbd114ce6214f2f444bb47e730d)
(k 0x42b9c4349730dcebb0f54cda67392e5b9c266cac1867d2ec1f52e99b55ce0ad3eb54bb69c54428285cf0d23652add9a8c912256a943576cb))))))
(b 166
(b 86
(b 176
(b 196
(k 0x2cb615b5313d44e9eb3925d4906aa1d3a5f92eac9ff4d)
(k 0x273274cd232fd1512199a1e8ca2a484ad4563a29a6aa744e92ebf93abc5fa4e9188f26d27334ff4e96e5549f4c44fa7638ce5493bcac4c5b2a48e13653a93a2a484975f97711))
(b 164
(k 0x1fef34546940c2b51e4293695a0629b3548d3188b6413f334d96e79a06cb04fbcd966ca1e88a3a4d5314e62a15f1d3650f9084bc84bf32c45ecf5523c27d2e8b9233148e56d5)
(b 179
(k 0x8529c9f19a8f93a8f0916595aaf093659764e8875457e91a6d03)
(b 155
(k 0x27e566a9dcad50c2ed2e4e9aaaf0774697e4e9269b09b49a02919aa4e89d464b94055e1ea9f26c9340c979591740519535238f87aa4d232750314b25eced54662331)
(k 0x1ddd2a924c991225ba7c1eaab2de2a95a6c9d)))))
(b 155
(b 98
(k 0x45c4995a3393a7c936f513774a965b8da938d281a4209339d06228d1124d9524f87ca154ad5)
(b 97
(k 0x11f2d4ea449dc7e8989e29d2a622691bc2224b438de499124b9031b4b74456a9b08790a4e79a221e24f4b8deaf)
(b 153
(k 0x216229d2a4ab1f48925c3193e2571127d214b952af0f143a422b91236a6c1de62538fa4f9364990e7c92b49c498fa44ccde2a5)
(k 0x48414a33a14ee093ba6724b4850e0c6ad26ca713132d3e4dad4a549bd4970319a526579360f98896e9b2950ebf))))
(b 179
(k 0x632a4b525c3ea6ca727495a3e98a42a52bc6e96e52a3e266e94852b66a3c23d9703085a94fa8f9963a95ebf)
(b 143
(k 0x872bc0eee946a56a93bc8f0ee4795e42a1e95a744e526438559a4b53b95e13979c2ce947a7c0d2875591e4f96a5b85bc861e27cd52fe569b)
(k 0x66c552b1155791523d1195a4287b549094e3e91e57a2a618d58780ca9f5786553b848933656f9112559c293a0e0654b912d550503959865ba1ef1)))))
(b 155
(b 109
(k 0x10f114e932389525891a690474b8ce25739354c94eabc4ae9e4ba3c8f9f29494947d4d8da2247cfd50d119c929324bd354679897512c36b54670657eaee5677)
(b 97
(k 0x48c99a5e4b846662e742cbbb68e9a1abc52daaf70b9989ce8c83bcd673111d293a668ca2297a72948827ab4425cd39ba52989ea464e99c96b1f)
(k 0x874e92e852849326411143a750a55a562bd3250aec354fa214994acd2264f56883fa64872249757833d34b73047f3d4bf47ab43992681869a4cfe5f85aa4c873b976a7)))
(b 143
(k 0x9134a0a4796ecd2245aa3438cd56691a4ca14af043954894e91a4c942bb02caa49d24cd22451e5781aabd0a5b88516537234d52ec82a168dc0c224da889fa5bcacee9f)
(b 179
(k 0xe9539767741438cbb3b91edd10b5694e7497e81b44af)
(b 185
(k 0x13ae12dc8547cf7234ad23c892bce53a4235263ea568195e4296ad1)
(b 125
(k 0x27c87959dc4e55e47a22a6a2a5f99a74be41dd3e699d305)
(k 0x1d2cd2b41eead285aa6e9567d17e3b92b35531044ab51ad1305ce3dc5b93f2b2f5a63a4772247d2e49f82a9c3848f304bf344e97c860a7d3358d151a4e9345ceaf)))))))),
(b 95
(b 146
(b 124
(k 0x569c6665490a48a1a6fc7c6c98e6892301)
(b 100
(k 0x202ff34d0e7aab4972d4b1304a710a35922638ba9f)
(b 76
(k 0x6977c7d5a489f22fa1c0628f60a5a2791f489362ca94b1)
(k 0xa904bc7d0e7e9565398a0ed1f1cc871654a5895c9f08faa5d623e278aea929c5b2043fcb2869dead4389f3148104a1788e398767116d4a83))))
(b 141
(b 125
(k 0x15e9726cad2740ca2dd2d0ee515291)
(k 0x4e62a96b4c43b2cf1404b90f93c5524fa343e5e673a7e245056593e7882955e651c4870f45d204550af998ca489a459959cad512d5793a73a02729720e2a94056e3d452a7667164b50f522ed))
(b 136
(k 0x6ebc4d33b4a73649f0e96c9da5b95a5ea34548de48a0a06786be4a936642256874149127da66fb54ff13a6e820a74972b49143902bb)
(b 166
(k 0x12e54b54bb1641ce8fbc4ed6a9f2872e4cb3fc6a82dd36d939c653a4913e4f3908ce1d2a9658d9091959b2d52e5e27f9c4658f57c92680972339da379fe485ce1277fc7d174057679)
(k 0x8722623f3343b548d344b7252699027c8d9404f92051a73890be50d34d011ae439026093e52c7daaf3)))))
(b 77
(b 109
(b 155
(k 0x9b67d2cc50c56a9b62229b67a565d0cb49906628f647932959b6469c43546a539325685561a570311f85a22899f21c4cf40c5923642f313a23e73404c51ed1e468d51ec7349828cac35419b6a3)
(k 0x12b758aa0837590ee1489babb2ac328e257bcc1e4aa126cf2ed224e93687956cb))
(b 130
(k 0x10a1b6d91951a52936728aa558cb26ca33d86ca345541aa418a65394d9266362649b3c91e55a1c6d9f23c91e519ce69810cce529eac71e5966192691)
(b 158
(k 0x409829d24c792347b09d2154a4186da6cf63c91aa9)
(b 165
(k 0x11b1f549cacb43c235e672abc6988d3e596739b6912ac10edb1c536799aa10ec53ac991951ad9)
(k 0x21c9b28c2147960906478f60f69b2b4f332c579565094a5694e714382adda872848322a90996a524c334af3390673a2a85996559267128d230d)))))
(b 113
(b 91
(k 0xaa9314aaf384b71c41e53a298e252a663b56e5d9feb90736f8e237aa44d96e87)
(b 81
(k 0x13e57a149935ca12e49b1a24f982932943cd5e5b9fe68a0c1a8aa1365d0fcab2c8375daeb40c7a68897344a520d9e87)
(k 0x2dd4643a346b33c9306562a0c4990e398d130c9f2ac6f92e4f9958a16e93519fe8506125ca34c8a335cd14689321d361069f344b9274ff2ac2e8aa8728d0a79)))
(b 125
(b 91
(k 0x13648bb42646156922ff129549ba4c9ec54b7c769b66f98a7c99e2b83c55e7c93cb939dd66e85120d0e97)
(b 86
(k 0x8704fa75ae384c757a648f06a8d15e7f9565191e8516427c9921cc22c8076872753ed925ce537cbd2e87b27ceb2f475a1c9732a6c759ae3d90e478627492e5797a91)
(k 0x48a0ca127c991224c91a429be4bb3c0d47b4d90a558554543512522c50aa2a497284ca43c9b48b1c43952398aa56a1a5e93e509564c9be3d9743d8de2c8c2428a22b9422e89f19c651ed06a3)))
(b 119
(b 81
(b 97
(k 0x6f19c4740439027a5c6a1d922572e406a9b6c9a24092283)
(k 0x3ca1c9d314a523c11f0d63bb4102eb6399a2a9525595a489362951ee30c74090a4f86ca7c74a448175b544b9324393e5c94a47b3c215d24d9324f90e0290447e28be43331442bb51e67))
(b 93
(k 0x122cb0d54f8e339dd26f9fef317a70b1427de67f92268b3c329be56a0442cdf33816ccad533d2e10b65bcd3ec7)
(k 0x40a5c4881952e393fd024397aad3a451055638de338873c8929b04b9bd36409223381e5b2799748156a34175064690e046b646a28a6c4c92e65154f29f)))
(b 143
(b 109
(k 0x14448a0c49284b510a4d974136b52e91e71071759224284296c9b1c871a3e46bcc9b2dd032882aa148f2dc2427fbac671aa6cba79)
(k 0x928d3a410f111c99e9b11f3ac99274f21fef30e4d5409564d852b8cd526d9e8509b439324683da6479a14652dc3ce6e32a355206742c2cf52d4a123522c7))
(b 155
(b 109
(k 0x1aa346508f235468190e4c8c2328f61469b314cf3cc28dae8f3c94406dad4e29b41942438f919ccf478a335c8d07abcca38fa3cd5087628ce16f213fdd66ba6cf25d)
(b 105
(k 0x711e49723c870e2e91ecf90715c9fe4b91e3c90e74c0c1c59e558ca628aa4ecd54ccff408e41bd720b58fae50635cf23396e478db3fc972dd0e5d)
(k 0x1becf354eb36cf91943c89325d02389466b91e5d15a748b24c97a4396e0b2ad3acdb15a8133cc50d75693268902479c4728d)))
(k 0x1f2cd07fb75b6869f2759461c4e12049981a6c52d226f9fe11ecf38886b3cf93fd028196e51a1420552519ca329423891e7f96e55838aa43ad52832f48f24c7f96e87275365d))))))))⟩,
⟨(b 100
(b 111
(k 0xe23ca6c8d23c7320485013d4ad94f9d4911bc08f3bc8e278a621b653e690d2609a26994a779ce4d97295129739726e9b2709dea7)
(b 146
(k 0x91056388de60906488ea971a49f11c8f23e759de5891e531125694e122569a53e4b9ac3bca62949127c8f968ad5c96273)
(b 83
(k 0x692043e8d64e93e58a54910e24f9423492a3e962c70ca429824e922b3)
(b 97
(k 0x19648bacc7204b3224a70d9408f2599f4950ef759be65ae4c1)
(b 69
(b 174
(k 0x830eca10eb37d6a829a66c94c32e364a9be8a9b2539ac0b769bdcdf949a28293632dd679)
(k 0x13e34b2c9b2042858e569566c8794d9f4388f2a720e7f9ca6896e70a54206df434fa4049f1e4e92d596079409f495344a529dfee3))
(k 0x9b29cc11946913e9524442e663cdbe4aa1a7f879c448f3bcff344e27d0794d8d65392a1945337cef15cfa6c838ac49b304853491ef5))))))
(b 124
(b 102
(b 86
(k 0xb6b8d0547c2788e6e9ccbb20268a0a47c4757840c04db39c611fca43655e7fa2aeb)
(b 68
(k 0x6da34176af26cc2c71eca50ea5793695077a94fa3a92a5da8c355ee36ce73be52819c6354e3528d93fc49455d681)
(k 0x529ec730811cca517cfa5791a4a8954191428cea1c48131444cf6238e6a33e9061ec471cd2adf0812f8ea418f6b50389d4be408e689)))
(b 86
(k 0x20a9d0f7549a24e95e733749909e828ff39cdf415021cef72d44f9029d2547f291b25793e85a2e73bac829527aa2e75a1ad7)
(b 82
(k 0x1aea927414eff4e9064a8f644a04af27c1c6cd4a9b65393e6a98e44886a44a32149f2259ea5)
(b 78
(k 0x102a329c9f1058690ceb1ec20448a8c593e95e538eaa5)
(k 0x204df274852242747d2456a44a949523422e54a6ca512ce2329021fe40ad4a726477b7cb714a9f298be830a30ac8136d52294b52998a4a8967b)))))
(b 92
(b 112
(b 111
(k 0x21894e2511ac754f90232b64551ec28a5413ed91bce63d8ca358731ac5911c6f1a4867d)
(b 81
(k 0x5494c1f5363d512358e64f94e5907d1857a1395e1d87d548863d89e4b02149e53448d62591e75)
(k 0x112a912c0ea30aa5121d53ecf29cc52bcc11f4185523e922288d24d844aa4b253a04244963e9820e63b3d49f304b295)))
(b 88
(k 0xe34aa3d052a4f71e436d526089e813142a58e2f52a6d86e8867d518f29b)
(b 82
(k 0x33d6ae34f428c9f2bdc623e912bcc59e8ec8fa5a4f0af3c90120541146ef36d170d57c9e31f3fdd6a9)
(k 0x1929f096239323c9520968d9e46b468a6bd20418ea95e8764c982409926290c12e21a04533253d7198a3c9521e44b99f1f14cdb3bc809de46ab24f9b61128125e3ea97589b2657a4f))))
(b 108
(b 82
(k 0x38b545ea34bb0e9428ea5d92a102f93ad3d719be62abca30754291a5194a4a8e347a7c389964f98e3a946598a34a91a1ae792cc6f28c9523d7691)
(k 0x14a7512c408ea8f10c8d1a41d5527192e479125d91a6f07aa7c5679))
(b 156
(b 112
(k 0x12a734a46b25ca9013d3ed93e92a488d6a308989a1a2f809e269127cd929ce6cf)
(k 0x13d35d76c517d1f0475e88d1f491224bb3998a1d4d726c813daa4cf2d4e31465993e539de628468fa4f07d6192a7b4d8e60ad278e67d2a438cfa7b4087cb8c8d10c235b2bd1bd5e97))
(b 164
(b 88
(k 0x12ef32449b2c4a90bd26cfa48b1c9f025d3ecb71922b30575da0607d999e6cb454fb3fd0f27dc6950d73c9761aebb3485e9f4ae5b92aa3)
(b 82
(k 0x518de2baa481254204af238be15ee33acae13a5c124811c49528c8e8f)
(k 0x2046b11c5717ca9025416279d69f205626b9e42bcae3c8570af4091f3e94e4f265c63785d8be8127ca31bd920473ca7d7a9708e02fa7c16791f4611ad7a408de8f)))
(b 68
(b 196
(b 102
(k 0x57a0433d5e54bac54af413c81759cc13d02549ec0cf7793ca31d4fa579820e2519f47535552a5)
(k 0x9e2024f3d52260a947598a409e45f12d2244e588225d6d51647540cbb28d527314a4a9ae4d94226ca33fccb1d4bb235527b))
(k 0xaf6497a97091719366b9eca90e325d130ecd53e95e448e31cd13489aea506abaca12b4a728c274b98a5e862a343f1a47b9ed526086aa24953fca32f4c118254a5d4b01))
(b 180
(b 60
(b 114
(k 0xf2eb3146f204a31ee5e9ec8f0976a91e3a81a53ed951a94cf)
(k 0x13a5c7b204793d438e5a8f04bcb42a0e39dcb5465a86b7aa941664f4b98e3895a3cabc23cf64b98a9e8763c9ea27942354891c4750691f5b2a32554a9f051a5ce3378f247a26c1))
(k 0x12e4f18a8f2a419e4f4b93e5192a479cc448d21223f1945f2a51e7b))
k0)))))))),
(b 184
(b 186
(b 189
(k 0x14ebf2d6db49554636664ba5f4107c94f4139cc42263b2914965a526c9aa17da7c853f58e3b39)
(k 0x1b4e6bb3349513965a468398672a6d293640ab4aafd1d4a50e5c8e9254cd474e64cd151b543474cd484c1545aaaf0c1538e2489d29982acf674934714a986d1))
(b 181
(k 0x12b364f30d988a0e799ca8591145d2926d054f9df4b1aa61cf422af14fe224aa3a53a42859de27ecb26d1d42e57330918a9369ea0e8d9e68e9dee925277a0a8baaa98936749e6ff)
(b 166
(b 189
(k 0x4fe46bb355354ad214745363a4ad1529d1d52dab33)
(k 0x39a7c4f9fe365153fea29b1dc79915485336aa1e7d98e7f83564299d34b50ff639ab398eabc26d7e4b93e519174cc891a48ba9699a7d234f5ab2b))
(b 171
(b 202
(k 0xd94ac364d2609aa5798e66d2c95224cb12f8aa3a95951859ef330ef97a56ff)
(b 206
(k 0xf91ac7d52caf232a304fb2ce68a94e5cb54ff3243d911414f929ce677992bb)
(k 0x29dd27397ab295874b54c799c545350e5a92e8297e6491e10eaf5dc6cff20a266d985897c150b446961d3054ce6e7f84fafd0528e5723)))
(b 176
(k 0x21d1d2ec8f3dd2b052db3114ace66494731282b69927d845622d52eca339c143fd7e5a8f74ad92828d9464e94153315eff29ce723)
(b 141
(k 0xa5b944cc89a3a0acb3bcf7344af42c3a511489aa12e44ccd3d7295f1504d9f4f64f9120d31925c9f6acaca6a569ba725d874abd1125e2b1d20a8ba5698aaa8ca2a48e3a284fb414ef47652ff)
(k 0x2edca878ced5344e91073a696658ff355466692b15)))))))
(b 166
(b 186
(k 0x19c5c86aad487a88ceb6a6c354e65c9760f850dab395b4ceaf29239a2e99a7690839d7652d72daa8a52aeb020ab76cfd33454b1ca429cab6ac869311)
(b 192
(k 0xced52ecb9053c45b2909966392a5dc64c326a889866aa6626caf5c9b249a5c15695c1d0f6aa3a7b9860cef928cf740db29f)
(b 198
(k 0x9b5a99c93484bb16c5f324b944451996222b56aa724a9762bd8f1909cabd2b4dca783842b648f2ecbf858d52e4c387a7c29d4666a56578cd4a9da2bcf74a55124c9b63976ff)
(k 0x33c45190d58ca66a698625d3348623353fd29))))
(b 154
(b 186
(b 202
(k 0x50d04ed42d5d0f2539da85982b90a1689466c9aa7b053d1267509564f97261946066732e54f49)
(k 0xed50d1b4c5893e45b4ce5cb12c2d0569555514f419e82a8a7a8d94ebf087a09720d550be4a346c355435523676cf50b33c5c5194e1663728c5094667484b92ae0a8e8d929d215f8bf49))
(b 176
(k 0x1191968c8d599c6d213fc474d54f86498e33310d54fa3276a3b3513e8c9da6a898c64a330c8ebfccf17)
(k 0xfb3a5aa8b93eb32543b5fe8da52db11a15e53b54d907d469470b4accb17eff91874d8d314a52117cc932e3613ed53fc9aa4291ba60af3)))
(b 142
(b 176
(k 0x1d2b30a35b62e1475591a0a8d8f72cef27b0a38c83a60b6d4cd427f99ca71425393e82947490873a6228e9e682a46998d14463335)
(k 0x88937034553348c913a4d128c7493e1ac8f4acf78d9fe1d2cb3fca382bcc19d125984aba47d224ed5092e12b919ed464f8416472945cbb27dfec7))
(b 176
k0
(b 124
(b 202
(b 186
(k 0x15166c4488adaa8a6ccb1e47993665c14d1)
(k 0x1b2f340cd5206889aa6386399711344c328cd514d8da6ef34bd2c8da228aa16829114148932cf763a2e1ee07331116d9ee8a98e85a0b190ef799364a87bccd053bc9b0f799c8d8eff))
(b 220
(k 0x5b1ad2341d454c5513dcef3c5031e69993e7486196e068cc144d95e4a8d2539465a9a30d)
(k 0x79ba515464f13fd034c44660e8aa071706e688a63c8e65ac344387e91ada789ee0f76396d198ba0619c9940c20679e3d327b96c734660b35)))
(k 0xd528c44a164fa320eb333bdfec7088a7db260a0a4a996449fef309788a2e9e9de09f65c166614eef7fc0c6aa62a187e0e29568a2e0953ab446926cd5a893f5043562a76d24ff574235a26ad460b0d)))))))⟩⟩⟩,
⟨⟨⟨(b 101
(b 147
(b 130
(k 0x3e48f1acb1274771fcd3)
(k 0x85394969ca7132ce707d718a2588ee9693a4d9ceff0f93f94a242f932cff2950b719ea38d6ae9085a56e33e88a73828914ee55982b70889fe879f65ab8df27a852cb54939e1a07139a959e89))
(b 159
(k 0x1e687be505156508e23a9464fc84b710f8f8ea74a22a39364650d7291f5bc2cdf0e57492213ae52ace27993eaf05bbe53e8c9bf2b)
(b 143
(k 0xaa9d052955e65596244a15330892e90236a6c40cbd889d275a1a8a89d27de6910ab479423f9121fd36b7)
(k 0x12b4150b0db8b9ae7187dcdd2335c71976f33a63eff444f50ada38568e4852f4e91d29187856d1c710e4991d4e97f8e70589550a4cbfce92f49179b34e5))))
(b 95
(b 121
(k 0x1fd0a4da94b52bcb11c4992849f3a4ad244479ae608fe4895e5696a1a67cce41ccef1f2423f9232d529ced5)
(b 146
(k 0x1054dae47b25a3b9828f0d20ee6927c534d986364ff30d0f4541ea778fa0a86b54dd3450a1b677886b650b1f65a730765ca267f9fc8f56a94b1)
(b 156
(k 0xf7568d2579d2469ae4fcdc529ce69a2b293744849f374e97fb8cbb)
(b 136
(k 0x367723caf234b72ac9f2e4ad3d4242d53e8da4f9227aa84bb11a6c9ea5d9aa9d)
(k 0x71a6c6944cc935c6a9c67fab4bb05c8769b418b52dcab39cd54781dd6a7123ce32e54a1d2d942ce339cff2ed3aeb)))))
(b 125
(b 109
(k 0x4d9ec8d2446b1cc9d06ba75323b9863e91a2a43b4d9e40d23b54a0c105221e4f93b9ce549821554d0a4c11f26c9fe413cd468f)
(b 108
(k 0x2311e3b91a4892cdf1fc3e5ae3b91e579cc9b0d28f98a7cc14d3)
(k 0x20c992148d2441ed363c97a419021ec793a522a90a36b86b9ec7d4d9d246922a10a338dfe629927587c9e5d23487f14c472a4773d83fa8c912bcad1dd7a8f)))
(b 89
(b 109
(k 0x394f3214551d4653dd072dd2b0f35bb2caf3544459e7cae61f2d533c69388f210a4dd1e0633cdb7986faa496a3c471a4792c546d9)
(b 105
(k 0xaad132c8128d2b40cdf2dc33cf67c8a1868f2818a340d6e1ea158d6a52a5bed91026e98610738b3cc34a49218659214b511546344ad48e06ff)
(b 98
(k 0x850a97599ecd3646930ca321a509565eb542f546238aa79b74364ff0a43da18114cb1f4e4e70a4478a804142b657a388f6a32cccf2de5aad)
(k 0xbea92b46537c771fc8514a088aa2b8f63c8cb5b852b55be913fc284e23fd6e689223f966519b210af336442e2a6c9c4d16e98699))))
(b 119
(k 0xe291204204e94e8feb3102389063f922ad028a74ab6a9a25e95a6c84eacdd27fa143a552478fe56a343e4c52cdd21e57a41822a3cd30e45720ce26fa6c384f24191a0d938bacb333d1e9f)
(b 143
(k 0xff4e97af3429d25bb3408e7954a34a10693da6c1e65928a06489361069b214d567a7c5093a46932264851d53eb3)
(b 155
(b 109
(k 0x519ec7709b3c8d53cca3349de50a34a50513a9ee778ba6b93685085288d21d84611417444b736d36830c353df28f9e67792d679ce42c71174f32142d1d5211a5468f)
(b 105
(k 0xdeb91dc8f1216f9d29b8b25d0775a952478f2510de508ee0ecf2478e46f9d23f842a8c7f33d033d83f9dca928c9923ce269)
(k 0x79208d29920c549aa5681a55247b553a5aa14a108f54a3e5896e4c9465c942569a21c4a36b9de8d)))
(k 0x11e569328a8d24899a2449f28d0a409aa5991a75)))))))),
(b 179
(b 181
(b 207
(k 0xe96895a51a54c727c9b09b699ca7c9be7d1d2a7)
(k 0x3453d45d294ad4d4fc21b773a58e4a94e8da96619e690d04949a295a2e779e674d1c9e9fa94a9a539de7c9964fe569189f1f48512f68a54bb29d174a68b27))
(b 125
(k 0x71c9d331473ed4666a664aa64a73a4c71f64793e4b9d2eb03ba553a5198e54af4519d27d92b79b74759e67e94e9998609d6bb0c7b3f533285462e58f29)
(b 146
(b 101
(k 0x12f345212b5470a3cbe5690bec28996559a266c9cdd2a6659ba6899a56a5e28d5733)
(k 0x485965931c4bab49909490e75638e272a8e569ba7d9869f0c34f9ba1469396c9356824c5b2950643a7c8f26d8e7d))
(b 160
(k 0xfadb3149f07d3cbcc569ba5390a8110a4f93653a8c50656a5a7e978689bb2ba992b32d5119b45304df938cb4ac6d334ab39c9f3066695)
(b 202
(k 0x1865fbad0b4fd2f093a5e9f254a137d0b3ab1c4cc856c8c72547d29e7e6ea5690853aa4e735c9f254a197a16a3)
(k 0x2152f35c6ba55332850f27c1fd2a6fa1e50b1d213743a5ba4d8fa689f6c390a568ad375021baa77984d95a7d27d461e6a0b74d73ac144fa689d260a9479b0e68a1d2abf))))))
(b 158
(b 155
(k 0x40ce910f40db651ab4a737445e1686a067d3cc40d8abb)
(b 125
(k 0x1035cb8481a16f328525)
(k 0xcf28ce93cc52af60674da1ca524d567499a859ba2ee49b84e53ce569531d3f09587a4e7499a21d8e56a4a79abc74893a1acf09baba7f032cd0b70986928504e182a172140de6a7)))
(b 165
(k 0x3d5f278b450f34c829e273a9d03394534e168a4a728255a741879e70b1f2799cabb0d13cd8e222d14854711b93a229ca6690bccfb3ad2acb0b97890d3ca167c9d66294e13378b6cc52fceb3d4e2d9)
(b 186
(b 155
(k 0x11b215031e53728c10ed14cde2a742c29de21268d9c4814e4793e88705d82ad236bb)
(b 143
(k 0x4149c91a4790a4d9024bb9c25d7a71a6a6b94b1b42c1e5ce4a8973eca53cc9f31dca75d74fd)
(k 0x4395ee529c3955e53c14bb13f689ca90b9c689c25d9ca90bc428ecf28da22b4e14a4c37298e929e70b)))
(b 130
(k 0x2169fd145d9cf2b48cfd29c255a279a5657976d314e468fa8195a3387d51b64222852dcf35985927c8f3bc8724c7d26d8e3cd33414e70f971cad2acb)
(b 123
(k 0x7c9c3211e270a569992a889ce79a9cc70c727cea70a221c2b331cfa246e121d2b4a9e70b07d759e651b6442d668885124d37294a13d50b638f20f2a12ad2acb)
(b 109
(k 0x29c9551d0f32cc742cfb3752530c4850b889f6e515e87a566e9e64adca21ec73acb33cd034449565ccc3964278a1e658f740503958c7386173d)
(b 102
(b 207
(k 0xd967b7503234a32bc4adb2ad0709459e4d99a729ce1449b65a5478966659f24c9cebb)
(k 0x1f7456cc6d0f32c1c4a36c9ce659ba4acac959ee87c84346028b9c30b088a6d965794e32cef374fd088b859e73a9da25d921444fb728af28c8d214a76cd2cf3))
(k 0x256739a6d13cce13941669b265c2bb09b6e9f246b6458867a1cb34d9e6cb)))))))))⟩,
⟨(b 155
(b 109
(b 98
(b 108
(k 0x671d4a5214b51e4348f29588fccdf273)
(b 100
(k 0x42c1c6be4d9de7b8f24ccad43cfb1065645484304e23c86b11cab0dce6278a669)
(k 0x36992239d66083c99f2b1a50b1b4e68d96a2627591d4b01039a5e5647cf67b97a77b9c9e8e67ca1a739de2947345e3e67)))
(b 112
(k 0x13ce2398ce4e932429d45c8263984e23880914f6349f27d14cb5)
(k 0x7304ea4cea6a8c22e87e994faf72d44e83cb047306369982278ce06e591049d398d71f14d265a952778fa690389ed2e318ce49867069c063e14c372e9aa93324f24296a9b)))
(b 89
(b 102
(k 0x8fa94aed542c590460797a7c8f285c0c472352f29c15d368f9de09e2b83c4710d02bb1ee5c91a4787ea56f73d82b83d0215c471bcf952ab43de62908f2202f72e63614a3995dbedd)
(b 98
(k 0x4f05f866f2b18a6139eca50737f8f65e94a472dc47e327c88a15b0b46dfe868f24856e67)
(k 0xd2538339fca12c4f76ea1a5e96e81a641a27b568d28d06f54a1a6f96e3f8df1ac6915c6f5282b904fd2dc4b1ac8baa50120673a84b92026ea94f69b)))
(b 125
(k 0x1fc8f97277a5cbd1b4a11eca90de4b8f20d2b92a4f91e4f642a6c4acc63d9528f)
(b 117
(k 0xea37a647b1a48d0692bb7ca514a3ca5c1fd725291e1bcb92952e34b04bd)
(b 93
(k 0xdea714e4e8e6588fe63164c1019cda6931a3cb51e47b294689fe6f96e3d97aa9)
(k 0x5cc847b34c7c6e91a3f93a3c92e81838c0d02a70a91fcd2478ba2c8f24092b17449164408fe3ca565129c4adaa869a6060ba349fdba9b))))))
(b 125
(b 98
(k 0x42d3d464630e6ff1e4bd0fa4b92272a7a18d4d1ece57fa5670a1a114f942cff4ac79105939fe85a56734f97a411227f0e7399ba3189cbfcf93550533a567097a1f29f414ff4e97e6d04719ce6c1)
(b 105
(k 0x4bb946a952810576a9e48520e40a1e6a817729c20972bb56567b0349ed72339fe7f)
(k 0x25648b7ce73049f264a91f41cd3a791aca11fc7b0e54b9ba6aa669583ca74bd1fc7b34c143fbbc2847b489ba09f1f4ac1ab274ae3e574b9fe81)))
(b 113
(b 100
(k 0xf11b50526c8139c6f3fc0ff26bdc696e9364090b0638f8f2ff1bda26aae41f9aa82936408ff484711e53149ccf3cd0b1a5a2c1)
(k 0x6923479374a11ac3fd727f214205c26891a3fa746e89a6a936959de7081fcfa73235a297))
(b 89
(b 179
(k 0x27c8e338fe36a3c1ed3e7290a9b1338187f1ed0a3c823a5c8f56b44294ce3f91e559425f85f8f6cf4553613cbf2c473294b91fc919623f9426715e3edd)
(b 191
(k 0x754649b2145ecca95a064292e619ee4d832a449b52b5425d4a8c9026a90a4c91e79b74b7)
(k 0x4fb94f31234f9ca8e92279b853311f8eb7440c5213d819ed365b8104dab72cd0a46880a5cf16e88c8de1ea5c7b2f55ad1)))
(k 0x242122571e4f9375371f2c337d5a3dd3ea59ca28831966818e29130c691fedd2dce52a4e10291c4288e28f215c2999fe9f859aa75))))),
(b 111
(b 155
(k 0x6f9d45d2146d023c051e4193642a7c1c5365685311c6b1ed3e3f9a46d8de418e62e483358dd37c693f885b749f37c8e0e2548863da6cae7d)
(k 0x13eff0dd7f8ca6a9ca2b9e690836bfc751c46f244f339465859567d06f6895695))
(b 146
(b 156
(k 0x88b651546cff0fb445338fbc4e30d92252e66922729870d07f569363b9323d93e799864a92313)
(b 84
(b 196
(k 0x3e94e970fa4a9226a9442d47615a6c4b9be4da263d9fc3ac97159be0852b82537354e65a8fe31c9b1649520a759aa7aa14a61d6094f4d509e844a6248e24a9cc7689)
(k 0x1aa62a269cb4c2729f6c9d6619226f92e44692b4a5aef434799223f936919864ba36e3))
(k 0xe22f9520c8e61de97244a996a725703d8e6fb34eb271a7213f0538d0d96844aa4911ccff071298e623a7dde8307378843512731fdc6759beb9)))
(b 90
(b 81
(k 0x3fc1ff376dae44558e6a9663a8db538d21bc8529db2770d94295a668449448f63abc032430ac253b9065c8222cc2b3e4072e4832787e02b0958e89238df36d35485033e4f32ccd51391e7d)
(b 121
(k 0x928925d9674a0a773c49d37cdb)
(b 141
(k 0x5d04f42815b2c9b289ea890914551269077175121f95e8a88948caf6f83e4a3377f9f43fcee348df3fc3f3e95e4e9730b)
(k 0x186851b26f9fe53a46ad1a4e90159ddb27fa6c1dd4e10a777c97234877544e36da050b40c6c95a103379dc279743f4d842b64f540cff42cfa57902c5))))
(b 83
(k 0x30c2a47d27db27f87d1dc8313db63d91e7140c9101dd4e3e9248f245aa07727db2d5388bac507d5b90a839966c9ba3e533365aa61a041129123d0f11ccb6a9ba7295a5bacc06b56922cda3a6695)
(b 153
(b 91
(k 0x1beaf1a415d2e34b2c6f8d22bb64a71366e98e3495a18ecb2c8e289)
(k 0x930f16642891521127715c4b4291e41b644b9be4f9150ca34891164932b395124db1c4294e15c7c9dc6f1944725d122cacc37d5e449e27c842a749f23db271))
(b 69
(k 0x3fc2acae59902cb3e4df29c0eea734da26398627cc74850316ef93a50d4559626c7129c8527c1dda295275fee3038aa512359424893a3d92b4552af5)
(b 181
(k 0x11ecb858d22bb1cb329c7f9b253a041dda2489ea5ca54689fe54972349b25398671)
(k 0x35cb932cb334cc70689f49f96be4df0576590a7c8d26f87ca16512acbd4a986770fa10a7d364ee2bcd929d063d838944ab3452af5))))))))⟩⟩,
⟨⟨(b 109
(b 111
(k 0x3699c8a8f1e48d1648520c21137044334851e26c5b3c8425d1ba26cce1f8b65e9f40f74cbcd33098c2265861a84e633093dd13434f340daa909ca69)
(b 181
(k 0x10f4b02a964f20e2d3539763e8ce5e9dc5ea3c284b25c9864ca6c29dc2a3a3a165e62e5aa21ca7265596197a69)
(b 171
(b 125
(k 0x1145929c354ac257230f4e12ca66619a4a3a5e3e6323e66e9083f666131f64129e5665)
(k 0x8923c690a798937699960baaf19469908fa8d0fd90a56a889665886c852b9ca627c94ef51f213939abc399a44b23cc184a1ad5))
(b 81
(k 0xd4969b3a4748b194f337ca1af5164c321e34a12a59f686899a7ef93c62247982d5)
(b 71
(k 0x384824297c9b087258ca209f6428b29d0ae9f29b3a5767a90a8e9c311176a59f2c313984a1e2725b1cc7b266877c9828698ad5)
(k 0x5db0cf51d688a1ad51860a761994e1105769484242911048e66738490e8bbe4c13150d6ad2d1d))))))
(b 113
(b 186
(k 0x6d9d67d126318be1b8aa1e82e6d8968735cfd)
(k 0x1cc1dce6578fa3e4f143a5c2c8fa1e3111fcf30593e8e6a3069399022d90ebb318aa448e3190425aa773c4e62d9268d9ea739ae1e28d1cd728188acdd1d3d47140cf33550ee9))
(b 105
(b 165
(k 0x42c426669c9f690cdd151337c8e2f505d1c5d63f93abf0ce438f63f972bb0774e4b975b541a5a69396a5da264b97303)
(b 186
(k 0x1a4e231a34d54eca30fa9f983032728daec1c64e9c92e51892409265a9122a8cf21)
(k 0x772e4d52bc87121758eb28cd26e82e62ea325d76438ab331f246a6e428445d74b1f4694ed216aa526e9273e4975d87d0dd91a423e8622098cc31745925d4719)))
(b 125
(b 111
(k 0x12339c245b43d0d31412cfa4787ec246d1650d384d27b07d40a5c0ce7d424d2bd)
(k 0x34a144d05d42a327d97a86a4e70abc5930cb90f6ab1328c8b62e8ce308ea369569991a2127319c8d164514d23ca36872e5d211b439a57a9d08143861a04873da843d8329f4992343cd0e39a155e97))
(b 97
(k 0x3baac306325ea8cb12bc1ca5c096773493a499560d2a995678a06875092e5a821492389e6993547f0a4352ad5ee9)
(k 0x7aa84d52728da166aa42b392e5ea8d03434af10e4b8b65e96a588f311e818e2938424097a3eb55562f4631b4d70745952d0d3054685)))))),
(b 114
(b 77
(k 0xe2f9294db28c4db7cd70a3469363895632d2241a7c7c9b68b98a7b09b419464287c9cd226593abd)
(b 86
(k 0x39cdb45cc50d57c9ea8b9b6d7081399064d9ea9486ca7e2eeb)
(k 0x4790642bbc4190a578365469f2b4ea1470b3e9961067b5d84790ad920cff32cbb08be426ca56c81b67b4d922a51ccfa5e97657b7c1f59a5697603d3d8aa249f4db32c852bc5d4d9424e89b2bd1a57)))
(b 98
(b 134
(k 0xa338d134145f39cf9274719464e94a77a3ed7)
(b 109
(k 0x230ca238d2209f242cb41a5de78a0a8b9127ca36271b2f50d9519664ab9c1deb3659b223ed942d46628f30a551b649cb8517355f2d7)
(b 99
(k 0x11be48946d3d045314cf2cc692265a271f2f512a12a5f28c9d45df2d70bd4a9463c8f65b912e7)
(k 0x3e4852f49b136139c42950a4da246193651a3616eef46c25546889aa428aa61cb4891391f7a871bfd2d0475195a4dbe5ae12af32dc3897a5ba8cb3225ce7d))))
(b 110
(b 154
(k 0x812349f1e4102571e4b22293e950957f996910a36c99647dfe6d8a3348ff3c8e34b616365194acb73fdf27d0d57c9e673a3e599b689)
(k 0xa54893e21cb471bd4c139c3e4e771db4779c6689028f82452b033d48952cf44085ba4d1b1a4fa4f8f244a1a1f5ce3dca43a90212b2d044e712a7fbe469224fac9))
(b 86
(k 0x28c3d63e7584639a4caf2f43d5d69497ab135c35ce68da52759ea6082255a5dbfd723acb90ec2b35c231cd3e9d)
(b 82
(b 112
(k 0x36d1f0910d87525489138de17c8945cdb11cfa2bcf4f912644844acc6942c4499a9527d221463b224d50896aa44fb2d0951f5f2658ae37912d70ea4f8fa0aeff37d2a33d12b9)
(k 0x6924483204d72b4b12bc244ea4f810546913482ba149537d5e9d))
(k 0x7cbd42713cd739c24d2a608f65c946530a34d96222495499ae578f60289c5227520c810912b9be9526c2f4714d92a7a8f62393e17a71354916f9f54a6b))))))⟩,
⟨(b 125
(b 154
(b 179
(k 0x4e4e6f91e51f07cc651e0f3171cc833e5321272aa751742b0c8fa728bb752b)
(k 0x11f0d73a36c31ce95a361fb2b434e74fb6436d865e93939c9d4d61aed1194793a418831a47d3847b244754f90a0da8f1fd7af9))
(k 0x795c8634297a9d06ebf45b4fa0c7f1eca12328f972619be628ce758aa769ba811f28fa320d98f9f29f3fc974aced75847d3af9404e75e9928f0eb4f9225e90a3f9426f972264813752eef))
(b 113
(k 0x1653b3847090277a14f7485032b445c6d498fa469064bb0c25cfa4085cbfcbd37cb77bb7420d7206386a14691d4dd499523f8fa468855b82b51f3e9f2732352ed1)
(b 109
(b 155
(b 77
(k 0x1ed331f3bca51d47d06a358a29d81aa948e0998fb04b22ea0c02628cf54a468ba368339cc5d3cc828f)
(b 98
(k 0x6109b985f28da56199742d2d52142c96a023c9ce419f45b9325a829c04f952a3251)
(k 0x368a22ca0c752143f0ea54972588f64683e884591747930506d724c09d399450a3681f283568845124d0b3a882308ca0a479a029ca5647dbe2143b7c96cbd194faa5)))
(k 0x47b0c0df2d8a2a51a63e6b9de751b66b8a3a6e218f8b24282930c42d1f2f4ea4d0b461104b11443d2dcab3e922ff))
(b 65
k0
(b 117
(b 89
(k 0x2f4dd37c8c9866ec2d2139423cf6528e7404f947d2ed90339048e528f91744d5e942052984ead939cf71b4814b922ff)
(k 0x58dfed91b52112e9b8b230a2a10a421a2410615c8db37374594844e9822c9ba4b885fe1d68fa3c6d2e6167507398290a2b0d6182668f31b5db28c9a491))
(k 0x35dfe753646d1a4a912e14afb6f9a64797a13333464bd37c858582925cd10ecd72947f1d6104478089a8f0a5479a27ba15fe7d)))))),
⟨(b 99
(b 143
(b 76
(k 0x12421aa12a97a5596e313ac9b142248aa079841565522462169c49f023428a6388a53590e21dd6510e6478f21f90e10ef94351727e96275d641)
(k 0x3d8c24b2047333c8715e5293a4f99e5c9ea5d9542957e4e972eb))
(b 147
(k 0xf13e49f99e8d9e2699cf210cf5297a5a9470b12e73cac40d3d7190e5f9ae8d87cced1b4e52945d1f339ceff)
(k 0x454591a43952b5296a1e93a4f95e8a9c43b5367497a0b95e449841fef3429da1c6ff3c4ed43d3b3d60ecd)))
(b 94
(b 81
(k 0x11f658b2809727cbd4445ce63a0e6da025794aed0b741a342b4be2942517455419561fead49b3c34813894510fd120be3f0b4513947a0f57c84503103799a4aa67)
(b 117
(k 0xf4811a4891ca7996e375fe5910b68a56789f25da2a7397e4ccbf53d2940dfe55)
(k 0x1ca689fe59184690d4f31ac3454a7993e53a5c454aa749fe2bcab68874bd5e65ea14204e5888aa68820d13332ac34a46551da6c7f8ae2adf24494e8591a136cb405dab7)))
(b 109
(k 0x7d9054674bfd2b071959fe51bcc890518d61ec70795b86a11e552dce255912cb)
(b 119
(k 0x7fcccf33a49b41c3b50230a1ec7394274cf399da5291a3395671073749323c97a6792e25d1a44838a3c89274ced1)
(b 124
(k 0xa36ea1479164b64d90293102539462d4674da0c154ce3c8e640a741467b2d90297037a147b2d8c22c96a4b9021fe8516497224e62ac89154e2a5)
(k 0x7b295053b4e705b4793a6ea527e8db23cf64192e1a479284a7274a349868932cf2ac67a0655204bf28c358de418f638912729654ac1)))))),
(b 125
(b 135
(k 0x3ea8c8929c871fa399227589a3e90e36a069f)
(b 141
(k 0x1467373c25192c48f2043bcb6eb0775093a58a1cbd133a5a569c97a82a3607399ce4f115d1b3191267)
(b 99
(k 0x4e5d7072649b0ce3990e75ba51d28ce5)
(b 111
(k 0x678cc24eb264b91e4a7214732f4799323a8339f60e5c94edd)
(k 0x2ac9f264d91568129c0c4ee12a772e49929c9a57912e904a935565494e1f6af4753a0a9398ce4c93489204ab29de68522a3fa4e2146d1fc6a998a74092a0c6671ec812e4bd26a069b)))))
(b 181
(k 0x9931c850749e50b6591e9f3448128c1758691a4e9b04fb1e122d86224c9f3390e5e848e56c7345334d9f41c652659331cc99335d2439362d5a25e94695099798b6438e2409464d843b9d86a7)
(b 132
(k 0x156669f49d284af3a407974abdd65188a146dd214fa9b1f22c8fa42a0e489ba51a7c1c47b559625193e508771e5262c4ab46ca13e50e950e21b84fbacb61e942519a24d8fe1d2f31f4c127d26a7)
(b 111
(k 0xf32e8b242a7d2108e8a58e75039e127b6393e13e6761922798fe0ab79bf519214849e62cc8dba7d0c6428e62c9869092ea713f6eaa61493a99a6e799228e82db9c7d2449b689ca95)
(b 195
(k 0x364e9334dd09d8a8fa539e66c986852447f07b26891374e9559324e94e5790d6893e9509f2bc7d0913b95e951fca9338612a49d214af1fceac7)
(k 0x364cd374799d26ea9c9108f799a2952bc21d4257b1c41cd14a833a6c9d2bc2bd1258821e7e95509d58e53ca49f))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x2000040040180000000000004000000000000000000, 0x40000000000000000040180101000200801a0040000001000000000000000000000000) ∧
ClosedState 279 (0x100020000c0040180000000000000000000000000000000, 0x40000000000000000000000041000200001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040040180000000000000008000000000000000, 0x40000000008010020040080108000200801a0040000001000004000000000000000000) ∧
ClosedState 279 (0x10002000040040180000020000000000000000000000000, 0x40000000000000000000000000000200881a0040000001000000000000000000000000))) ∧
((ClosedState 279 (0x8000002000040240180000000000000000000000000000000, 0x40000000000000000000000100000200801a0040000021000000000000000000000000) ∧
ClosedState 279 (0x4000000002000040040180000000000000008000000000000000, 0x40000000000000000000080108000200801a0040000001000004000010020000000000)) ∧
(ClosedState 279 (0x4000000002000040040180000000000000000010000000000000, 0x40000000000000000000080100000200801a0040000001000004000000000000000000) ∧
ClosedState 279 (0x1020000c0040180000000000000000000000000000000, 0x40000000000000000000000000000200001a0040010000400000000000000000000000)))) ∧
(((ClosedState 279 (0x1000000000000002000040040180010000000000000000000000000000, 0x40000000000000020040080100000200801a0040000001000004008010000000000000) ∧
ClosedState 279 (0x1020000c0040180000000400000000000000000000000, 0x40000000000000000000000000000200001a0040010000000000000000000000000000)) ∧
(ClosedState 279 (0x10002000040040182000000000000000000000000000000, 0x40000000000000000000000000000200803a0040008021000000000000000000000000) ∧
ClosedState 279 (0x1000000000000802000040040180000000000000008000000000000000, 0x40000000000000020040080100000200801a0040000001000004000000000000000000))) ∧
((ClosedState 279 (0x8000002000040040180000000080000000000000000000000, 0x40000000000000000000000100000200803a0042008021000000000000000000000000) ∧
ClosedState 279 (0x10002000040050180000000000000000000000000000000, 0x40000000000000000000000000000200843a0042008021000000000000000000000000)) ∧
(ClosedState 279 (0x1000000000000002000040040180800000000000000000000000000000, 0x40000000000000020040080100000200801a0040010001000004008010000000000000) ∧
(ClosedState 279 (0x30000c0040180000000000000000000000000000000, 0x40000000000000000000000111000200001a0040000000000000000000000000000000) ∧
ClosedState 279 (0x2001040040180000001000000000000000000000000, 0x40000000000000000000100000001200801a0040000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 156
(b 190
(b 167
(k 0x13a639ba57d0c18f5981a1e2ee0f2b08ba6b63a285dc34c19ca568d9a690c444e4bb4e9bad712130d5a4ba5a8ba226e9a6638852e47f45ca91ecd320e8af7)
(b 179
(k 0x26ed92bc4d98e5793a51caca727c07ba5a8e82f70106a35dce53ad7)
(k 0x1114acaf34c9d25c8a9ee519de95a061ed76df145909129b94e0835199ef72bd173bcbb6fa2209b81b7ccf95869c0d594d497486361f7434452b28e72d9)))
(b 178
(b 179
(k 0x4851b45cdd35d0d48cf71438da46579de6bd04276468da2e5086e9ee972748351d448c9ba9b89d26d2b3bd765797a4397f39)
(b 155
(k 0x26f1740c506224dc5428da6a8b020878b9e4894f50d2f6bb2109926cad8ba6a81cac2f51995a22869193acef444bd90ce44cea29ca828ba6a11abd21ccf28e871b)
(k 0xa713e53a5690966872ec7b2e495a728d8a29a93e909ee57b4c8a93622f157b95e8d870cf4c7224dd1ecb746656f1)))
(b 186
(b 154
(k 0x2ecff29c272874d819d36a10679ca74a361906ed)
(k 0x3990eed29caf2eccf3fc27487769e2579fe186ed7bb145a8a8bdcaf445da398f77fb8c6ca225d93aa19ee0e34dd45fe1fe57d0ca2a6af74844fe931114e4189393ce3485354b97251d45daeb))
(b 194
(k 0xd94ad1108ba6cb63b90f493fcaf3bc2751178b144453d7395e77af43fcbda1a1e579de88b8c719ced7)
(b 192
(k 0x39c5752e548f63fbc4ff09ebfdde8895e7bb1426dbe19d0e76a463f906bd0a3509dad710339e429ba565d9073dd2376895add194cde2eb)
(k 0x5b584732c2838e681a22275ae7fa7a5e9c61b24c93e538f72cca72bdda8728c769ce5da7295a06177393ddfe9d75c8cef))))))
(b 192
(b 166
(b 164
(k 0x76d355d4ac9b2ec19dae40833b54bf3b4bb4d98e872d4296f140d0ba6a7a7ba5c1029b6a9467b86a947515053d35a4c19d1215ad9859614ad3576a728f)
(b 170
(k 0x87abd333dc5d8ce51cac5b9465497657a1b4910bb4828e569bd4569ae8ce296d54dca3bca4ca8895af28127ca3498ce57afc9b95e7ba2276897464b74ce56b9)
(b 167
(b 212
(k 0x832bd2b35c173514d92295c84a91ae4b972539565195295aec30dae49857c3d2b2dd068f)
(k 0x24257a7a83444bf11190a4c5252b41a3c5e4a3244b72fd060fda0a1a8310d2ea5d724f43666e9097ea4a6d1323d11232aea9289cad2751))
(b 155
(b 212
(k 0x1735113e518ce5f9aa869f4266fd519ea106f52fca3569ab2121abb)
(k 0x65c2eb290888cf53b455274dd2ba4a0cbf0909c536429de4787a9c55a51a4c09f3f506a35c9aa5d9ea4797e3d481355214dcc514e85a8d2751))
(k 0x13324d51455492fcb9)))))
(b 136
(k 0x6f9461dedf524d923d42699e25499c2dd3e4891e1e28f3dced35d4657a0c3c53e769fe4bae4859fa1a2dd45489789aa539be11e9f29db2778a740cad1fdfe354ad4447ea3686a26a2a92f723dda93)
(b 186
(k 0x126fd394f13553946d0b37ce7093a4a7a64a863387ea65a2192f17b91e39cff1ff0b3047920cb929c214cea497e5cbb5aea31ce89926689fa65992b3)
(b 216
(k 0x3ddb26b9ea6ac54d149cf104adda8abf52673accdf0ed499e211acb12695bb4af2ecf17e93d325033fcb9739bec7)
(k 0xfd76a2a78acce737cff1de739be7fc0c3d5265c8f21dab72063cbfdfa6fa261e2c92f4ff37c959df133d4cec7)))))
(b 164
(b 186
(b 154
(k 0x2aca71e4bf09da090247a465d97e338f2eb2426aa724e9ca68acc176ed3997e53a168d8a119c9d2e672a3)
(k 0x18ea8a7a9091e39885a64a7485a2a1b8c870a0a5cbf278ee498ff2dc8f204a7a18bf2765fa4749275691239fa8aaea174158622eb))
(b 198
(k 0xd53dcb311538cf7859f6839fec729229972648f250d1143cffa0bcc63a1e7d9ee83a2212b65a7307364a0c453e3b50718e7b9363bc2d6e1daf723cd7445398c8c726c3b5465fb5c930c776bddfeeb)
(k 0x88b1c8196610764da483b8cf75f4b92227bd058e6b85fb5cc938d4929aacafa79042b2e1e58d2132dee95a074179c6ceb)))
(b 168
(b 194
(k 0x41bccfd24ce3126339c6c70c77fa725d9ba85827d069ca8c5c906bb6cb1421e7a7ea5a339c6cf)
(k 0x90bad15126c50a4a5db22332145526cf08ab4d8e7ea427f911464f567cb434d466f8b4946d325b0b484d933881a1e6cc2d2154569758d94ad1542d8b13))
(b 160
(b 186
(b 167
(k 0x147414193ab94f5352ccd71dc5c8af4e91e6ba435909b28c9129d0646d5135d3aac84db2d1119b212ec2449d92b1cef4904d97655a48857b93281a222a34944457922f728d8e43c4b324b559cb4bf)
(k 0x4b515544524cf212e51b0834b62a5a9724e896cce165f8446434950e36cb13357a2a87a42df04ea4f599ea26a0a5e99a428da5aff))
(b 194
(b 146
(k 0x835ce4d13525391ef3d3fd2d)
(k 0x49d03067639967f84ce6acb79da4859a651a06a19da4550315c674e49359881a5a8324c699ee3c8ce9d2e539639ff411beb497240d0734e927f883d0e7234d0b3b5033fe5ac5))
(b 190
(b 166
(k 0x1ff2b33d355043fdf69091f51074b35fe67ce511)
(k 0xd73cc21658cb5a6acb1c40da676acc216af4c90281824da70b37ced59d044b4dd699da374ff9c972ac9bec50ffa88b52e4ffac9be599062173d37cff96868c2d113cc9f2cc83b7e72cf))
(k 0x444df2830b1036984e5a6c73162b2d3ac41aa24793a4e50b43caf444fb3dd0376c8cff))))
(b 166
k0
(b 152
(b 178
(b 212
(k 0x639dd8f06e3997e1fec73cc8149d04444ad2cc8934526cf1668897ac5)
(k 0x2cccfb4a4c9d31410b4fa2a7fa4cc5b4a361ee9321d7e5ea334109d12b918a676a4c83a0856a04832749b31cf2088b2d3e9328c9b21caf1ed9f49))
(b 190
(k 0x4553537d494e45a65aa4a06c713a15d3924cdf639068194741044b55355253a4f9469cb149ca5a478ee4198a3da32cf)
(k 0x222a0af2c5074a327fb1ccf2d33d350679cad204d99e2ac740e5a42c933b51b1ee3ba2a41cb58af52f523)))
(k 0x3dc4e4ce6f819dae9d23cab28493769924bc350333c1daf7419ae6884664bd4ff08d6c99e274f7465dafd)))))))),
(b 170
(b 147
(k 0x939aa4f3f3fd1b053a4d55505018e94667a3e8dc8503080b3e428b89ec84224954e8fa53a033547e3b0b14a518cf4763e818a52b537053c7d2d2b50ecf40ca349810a756e92b1d28d3a40e032b)
(b 196
(b 192
(k 0x3650b555210939a65699c750d2340cea329487244af23eda49cdd3114b9096d8a9ca8e88722c8f126a4a97554c656d5)
(b 207
(k 0x12b2b29c4a9be9595e6a91e6584d2b4a335451a04b74754e732426ca364794e97122478fe4089529e3a57ad429d2b96853c74951c4a34ea0214f6f09f56a432b52d1ba084ba9ccb27daaa5)
(k 0x2d66acb52712b5296a539ab1d26e86a5a8099e7081cd1253cb55940425d1252d1d0d6a9633945b64f2b5668321)))
(b 119
(k 0x95a94a92d4257218ea664889094b2b6a98f010cf52916244976a88ba2ca525cb5324673fae4266c72549f2144a94f212b63a4ac4754f21455aa9d)
(b 112
(b 203
(k 0x25a56c74d50a0bae022831d2b49eb54e196c850704ab95466ac5c5253aa082b5b2a38099e15b1d4c4d509f49b3e5b33)
(k 0x9bccc23e2f0b40ccb3541f481538d5449464892a1724ea03354b54f354eb2104ed063a0a7a0c747f2e54914701999371fcd5505274bd318b99f51))
(k 0x56a851729c9531ca308eab52a4b942809473323a6aa424b96a6ea7438517356b2a4851c5cc9356028f)))))
(b 179
(b 147
(k 0x53dd4a331cad2364a99e4496a910931d54a5698e409460fe8928d0b2fcfa24d1b2b47f2d4b1274a34a8216b651c748fa8e7f53b7503)
(b 168
(k 0x484c718e9f0a380a3a3ba546199a5392a24ca72bc9f42a726385ca54a75194c27e52cb2b419d394b5019486751a8490a3a44a360df9fc7c8952d214ed1b1778dc06522768e9d5212b67291)
(b 196
(b 212
(k 0x1b2a32450b4fd530c74e9864295a58d231d32c7d84ac65e642a2e86a3a83922bf)
(b 202
(k 0x15a50a1c7b28ca72e49118e79a3aaf12b5687d224a14f8912852a5390aa50df8ea0e1c5012458e7998648d4e77)
(k 0x4846ea4337534fb05ab76a2535be95c74475be90c0d1b0858e95a6189527c852b51b7d922cf11d2b51b6e9f6bf)))
(b 203
(k 0x951c5e6dd334a727c485393aca710b4993a5fa72dd8ea144e54a9090253a8c2c267325178e891a3a9d2e50194a06c710223d1d3e93e428e2368ba23a7f4491d5794ead)
(k 0x7f275292e49f435010934a8faa3242cf139a0a1a85afc428ea3f92a7995a123292b59e4e57e2149f33c913ccad40456afea2af)))))
(b 155
(b 109
(b 203
(k 0xb73b8cf2902eab43a32842abc791a48924c8f79b3c11e3a9f56e448a22c867944750847d2c6908a26729d0a34c74294a2498d216f17478f2a3)
(b 189
(k 0xd3034cc754fc126a51de7234b3ca3872ce63ab3a969fa832123a9c9cb0b)
(b 119
(k 0x14f32bec8d214909624792e45c749d)
(k 0x33e66fb40cf34fd0b474999e65195a8e9a4349463a93a1d4cf4763e428452147110aa30935196e4293a75afa940296727d97d7e36a58d228cdf2dcb522642ef))))
(b 117
(b 89
(k 0x94b3c8894e529df3148447c9390a1a8ea2a5cb7c23e69499464b95e2fc6752ce448526578ce4797e2672119e3f1b0972948f3f8b223e97518aaa4ca53ac795f88da4d3123ccf2b)
(k 0x9d24ccf28ca72a4972148d23c206699f94a9b8959ca692248d90834cac8919d1e8708f6797e3494e9b890a5d1aaf))
(b 113
(k 0x2568510a4687281cc4a307f40cee408d25791a519de6f11f40cb2519ba57cef47d2b28caf429927d)
(k 0x2fe56f323e47a16a319e4e9524b837d1b3ac75394c47f1314752696a3e7db3d4a51a140e2a13483bc85314e92e549de09caa66e712155e8d))))
(b 158
(b 119
(k 0x4a90a63ca4912b44ba4e429227db3c13f311f48995956d504f9d53a46835cfd0a448fe4892a26f0d19c9b94a33922d51fcfb1d)
(b 203
(k 0x8590a946a91d3550b4990a4fa42519f4474fe8395a24c9724249a95aa4fa24285de5195a4e89d2b47f31d0213a850f649a8cc72b54a4c47f40d210fa4b94a5aa731d33cee95)
(b 168
(k 0x5ba8e639865699e8e9631527c1573330d415392225eb755d2a448cf4f52d5249cd063b21)
(b 196
(k 0x23a5195a6acdc26303839828e8489f5aa9fc5447652abc2c28e8e2832d4edc227e819385596e4095aa716e95244a39983baac891f491455ab21)
(k 0x8eb54710858e95a4ecfc5398a59d9ea082761aa78e8d52551d085559d4b7244651aa488fe89afc8426723499218ec2d15)))))
(b 146
(b 197
(b 113
(b 147
(k 0x14602972a4b520447294c32acb922c384e23a89e4a847dbb3f475672e8dd25cfa3c98293)
(k 0x12a93294c30499fdc214ae124e3a779f651986750934294a24d5a38946810a54991614ae13bd1d22d0aab))
(b 101
(k 0x2acaf3ec3b95e2a90214b2d44556e111d3952b52a0277a8c0d2e5438fa3c902ad1672ae66a3a3a295391dc971e51f14ab596a440ef1b42c6f528fe569624b4675596a21d0b2d526d1)
(k 0x24566a50a57092247a3e9f3348d15a8590b2454a68a365a9464f9f4122a5235aa4fb2c958d25991a5584b956d5429a2202975696a14a348f2b3994e52ad3eaf)))
(b 185
(k 0x5a65ae5374c132d3123cf34ac52a3ab6aae7991e5184fb8657331e68ea7628d1d4ce5680a3e15f5f4acf332d1d88ce42cd57475334ac69225ba0cea523cb124d2a468931454ed1)
(b 191
(k 0x96b552711d44c446aa2256a3a539732930c354fa53840a4c8f56923330a76e9de5792247491394ab88844a946929c52a22a3a3a7d30d5b39)
(k 0x871dc9f03fa4d4a6886aa665d3b916809dea704f8dcbf3050e5c84f9dc671bd4aaf097bbde6839f6cb))))
(b 143
(k 0x1a57e949ab514445b9aa42cac74ad42bd1174a52639470afb3a45aa5ace40e574afd3e4690a6396e95c2c2fcaf74aa214155ce4e540d298f8fe12f3391b294847f77a5625f1f09f9595eab285ab1b)
(k 0xf347cb74aca310a51a94a70feaf080a8c9d2fd2a57912468fad1)))))))⟩,
⟨(b 158
(b 196
(b 155
(k 0x8bc2cc14345d4fcf13a4609aaa59d30f03d67a7d528ee46856b6ccf3d50e5cc84bb0812ad0e4e946509325d94e5ea2f03)
(b 125
(k 0x1072849d314dd384708febd3940f30d709ca95a0e549bab9)
(b 119
(k 0x3a425c875992a67b84ad3cc959e6d50fa79a1e52a6ec7)
(b 113
(k 0x27e82aaea5a4293bdd174350342c2ae067ba7e40843a54813e4f790a16e125e4150d3850b909d281bcd07)
(k 0xfac541ca331cf31c27987aaacf94150f42ccd3a4dd90a0e07d3b87641a943ccfa930f163a1cbd19ce72e46eb065695)))))
(b 192
(k 0x21c9b49c343b4d94854a5eb6cef4152b3e4546429ea16959eac52ed03)
(b 190
(k 0x2e4a5a895e5fb8c62bbc21db2f919e7ca46a0a1b39043d5f379a9a65d9de1b2f73bcf990a72db)
(k 0x90a527ac3d0341c39e1e7cc8c33e529a97e499ce5cc140bb93ae5391da9bcd5236d94949d23485c673a0a172af0d65c9c64e90e5fa727392685d44f7416530d))))
(b 186
(b 167
(b 197
(k 0xd9524c104d9c5b2af2e4e5244b70b90cf6c96e874d9225982b5b25ba1c913054b510b3728aa429024a80ba874d964955b922d7)
(b 201
(k 0x4ad2ca5bdcbb305392bc4a9769fb5c4d6028b90f9ca7f0515aa38aabbaae5b98e255cb51)
(k 0x13f56a466bc3d0b2ecc740c2b5039fa972d45c2a256a5cf71c65289a468b96e43d8e81cdc25aa9a1696a3a067d96e2ee9143d8f25)))
(b 185
(b 212
(k 0x6ca4ca54149ea5e9ba6a67a52d122eae97ed727ea9a0e3649f33e8f1f)
(k 0x3662ebf27a94aa2689cb0135d050d194a0a8bb9c4f6428ba5e9fa6e5460a1a33f4de531f0a333dca83820f23aed2c729873f2da9a94a4ad1e0a6c87e9674757e4233ccb2dc56b66672d))
(b 176
(b 197
(k 0x649af491ccd548cfd068d3d5e7ea1c4aa1e619aa65a467ea72a5)
(k 0x135a39969ca83572ec4ce4e9ca0a68a1e7ba5a344d92ee4b4b149938d135e4a6c9ea73a1e14f92c150f96cfc68a4a7b96e798bbc3d253cd5e5d8569c4e92edb337))
(b 113
(k 0x1174a539484cf4cd3f384f70a4c8dce41d238fa2e9aa5b0520e70a426a8e768bc41b6fb45e6e99a72d9)
(b 212
(k 0x1a2fd0999c5fa3cb654f35c0cf0f4bcd56b8a3b95074bd378fb9c2ee3e94ab6a3a9e99a6e3ca5e2af2f4cd3f43d9705)
(b 221
(k 0x87976f1364155b24a9964f9cf214dc60a5b0511f6c996283214b51f11f579366cca4c37397639e0a79)
(k 0x8fccd0f08f65a6f0545c7298660972829960db43b94931caa0a8ea567c840b957a3e4bcfd175450573976252e307eb3dcb1f3acd74164279)))))))
(b 130
(b 182
(k 0xbecb5271336b962528fe4ea1e91be4f30a7699ce3555e0eef35d9ea126b3254f91e49740d971f)
(b 185
(k 0x18a9ca3e4a94c041d6e39ca8269c8c7c9ce9e9234cdd681c5c638ce3c92aa598a0e39cc950f7ca532d077b1d9669946739761a2d332cf26c9e618ecb43cf3364dd34d1f1f)
(b 176
(k 0x25acb40c272e365a7f1f1f4bb05d9e48719d5252858e4a99a6e93d151f17)
(k 0x14e7ec7d0f45cd93bcf512b8ba5a94a062570f364f73cc1e5965dc1e3ee7065c3e02739fa24f013144ad2254bacd7107a8b6d038b9eaed))))
(b 165
(b 185
(k 0x18a7ea0b351337ca0aa8c4cef39c31cb36894a8198a759ae82c8c0c569ccd3f485a25b90387a0e729966ccb41c73f495a27094e57976659b2839e69b83aacc952fd032ecd932e8f1f)
(k 0x9ca071f043cd3038fbc4ef3ad133d4fd12162865ce52120679a9cb58fc14526429f9ee5da06659b292825642d113363b2cf74dcbb36626f9))
(b 123
(b 185
(k 0x31432d67033cca30fa6281d5f2e104e526ef75b2ce24d9469f1b2629663c9f2ad26687843be5c2819ca769e6950e22b44cdee9f3a9323b52a7992b3dd5f3cc126cb718fe51cccfac7)
(b 167
(k 0xc780cad054b4db1533dd8f0f40c256c56e92a7c84acad5f4dd8e81c5c03cc0536eba39f25992a879ee70a07211b67c8db43cf94f62e7e890ab4b331c5129cc12560281a0b27)
(b 155
(k 0x3e52f4ad4b3740f2eb28d3656c84f303cc853703)
(k 0x19c877cb84dd31cf3394e71e27ca4e1a6dd3e4ad2565673a06126d336d27314eb40ce11a2709d652be642a710f73a42939d681863b8c7940ceb9596a12b4b3dca54cc9b1d721267034bdf2cb))))
(b 109
(b 221
(b 185
(k 0x26a7eb3d23314eb3cccb41c1d61ec728c9b374c3)
(k 0x71c4cdb3bcfd19e629fa909e681a1ed3065ce60e90a1ee711f65a0e87bc46a92abe98e14ea524cd33ccef4059e3558b051c248893b2cf755913484cb79838b2ce1254fd3ecc7958af32e1ef9))
(b 214
(k 0x78b2d3f34d0333c3c5c265c8447d037885ab2d8e5198a21ef144d9f2b08fb3dc261946818658eb2b0eb0f33d8f0b)
(k 0x23ecb034cbd965d94f050b56594e82c8431da693a064aa42799d65198a226cb43c9509b65c859f2b20a959aa63881b54913cd967bbe41f2952cceb3cdc265a061970f3e4cf2bcf31f58f0b)))
(b 221
(b 196
(k 0xaea8b01043a160281b65074e4a9a0242a5a61a0e70c2c49a0e439d6e70a52bd9e4a9765cc1414ecf498b2819026d922759525d92a2557243d033550ef1)
(k 0x484fd42cf10eb739e283894c3ceb316165d876b14969dafd38c77bac183417996693849b05654b59e529b72990c0415175bb60262a5a6dc4c0b362cb59f05))
(b 207
(k 0x2a2fd067bf642899b687b641d72b80a0e87a066dbc412ae12ee3e62c1438cef67a0628aa8c05d70b)
(k 0x3ae7290a06e733c49cef3ae3e366028998a83cac24aeb36cc5809e267bb441dd68b92aa098a67859b4495385073163f0b))))))))),
(b 143
(b 123
(k 0x24e36e94ac748ae1dd129590ea10bf43926398489cd1e69a0a778feab0eb439423f9269b)
(b 99
(b 112
(k 0x1cc8715d2906b8da462ba727cb8c4f9d6bf20e3d93e88a1acf)
(k 0x23c791cc7f1ecb903ba7cce3f82bc0ccf2fc7b3e45fa06289dd0eab07b3c90e33ac4155724797a15ebb399129d0872b93a3b874c0d0d224cea1))
(b 105
(k 0x2948710e3b8ce5093a38d4a3fbfc930775e90e3899e10eb129512e51625290e81067439624797a0ce793e4f6528feab)
(b 93
(k 0x8988c3c2ee7174aac552052b0fb5dd478fa0a77a565798eff03bbfd3a5897a44847a1ae32f48933d4af3)
(b 81
(k 0x1d27f27c3cdd22a8ea728f24eac4890f382a567790e47912a107f7481fd3aff2aabc83a0a5797220b033e5073b9deab)
(k 0x408ee5e8e69d2944e84eac47f23ef33b89d529de10f030ab348f28d9dc8d9fc155723b8da3a93e469f252a749ae903d9dd424f9265c95e41473204af1b49f4e94ac7))))))
(b 159
(b 203
(b 158
(k 0x8f9eca32e4931269c8e64bb14272f51dc9d90a6212e7b5dbe416a9b908fe9683ba5d76378a549962cf)
(b 176
(k 0x2927723e9683d1d49b2ee669719c3b8f24790e5292e39a7c4e61690a5eb7)
(k 0x13eeb314a32dc9713e389464e8fe2fd2e5bc7c0aa7f5c91e3b849a6ca53d8579446f11c7b2948f4b82ed227711cb124c752953ecf)))
(b 185
(b 196
(k 0x1d2852449f464969be8ca830f0d39da7e94a731d061e1f3b51d57969d29fa7288b94f30d37197e518e6b7)
(b 119
(k 0x3a49755c1852e38c3c3a5231d04ecfaa5cb59ee512ef3)
(k 0x39448a06729e625a6f678eba8a94b71237cab29c9725fa5214b6facf2d46452e1f336789f46d394c5e70516a7587c9d63a98a9625dca7989cbe56f11)))
(b 197
(b 158
(k 0x24c1c55648aa2749e2a526681a827c9d30509b9987f24dea5da5214a57a094617275204914ec7d1d)
(k 0x8fc0cb73a4af98a75a3ef114a5c9260ab192450f38834ae4b1294bf2d4f63b88eabca54b94e16a7b21c7923ca52bd3ecf13e87a3e2ae668e9114752386848c75052754747dd247d6ef9))
(b 215
(k 0x10d25d5ecf24c9d0ab53bc5314444451967946a0a07052664895eaba3a40956f9)
(k 0x12e6f9a71b3c493c148f4446f8f37c9a64786f8e67723cb9829e24d8bb394f32fc812440ee732e59f051337197687be55f4b)))))
(b 141
(b 179
(b 146
(k 0xef338ae3ba1cb528c7b27cb1038ad5364fa4c19ce64b8f6239264f989244f33ba1aa5)
(b 125
(k 0x39d0528c12d0e4bbbc9d099b9d0e5c895a1cce3c93a9b073a59425890e4b9dc1dc91398fe12e5719c911dd0e26962af)
(b 111
(k 0x14191a4e779347324c144e63388e498f6a507b368fe9b)
(k 0x578f65120a671ccc924c24e3e4ac779791266843a85de202a1274c93fa1657ca4a50814e9226492e568fe2847f2d41ed423f92e589dc738f89f5280825139a74871fd5f1d))))
(b 203
(b 170
(k 0xfeb91333e9ecaf24c9709d579467332422f1d56a1e589ea64a1c9f)
(b 158
(k 0x1cc2dca53b9747b2c4672448e8ee67a626f27c1dd623988e5090e5287138c7f498b7204910e23fa528ea4648dd4ce7d087a6d0e4b8e62393a4b4eebb)
(k 0x1dcb921c672ec931ecb127c3b9d68f9764ea6296be51507d8a81f5432948c6f46ca38ea6e0eea10f6971cd3124dc6e7)))
(b 191
(b 84
(k 0x5b93a5a9264db9cb12941f52272a3a5b93adf16a4ea3a294b5488ea24d6ed3)
(k 0x44a1c9d2e4a3091439625cc7c7392643bbc146999f47f21dca2849d48a6c23a7d339465c90ea510f439727393a1f47f7996a13a3f9548925e3aaf))
(b 185
(k 0xaab4ccf2ecf11d433d223a8ef1f2e43388aaf3bc50d9ea897682867a951f69bcc544d33b8f934d4a5d9e21549f25c9137d5f1d)
(k 0x7cb8c9153d0703ba849d7284babd11798274ee48b7cf93c4b987aec41d1d738f91f2749ce3393f1d41d5e82cfc25d052c4ee0db0f2453644837d0f0f2949f1b473265070e969bcd5f37)))))
(b 163
k0
(b 157
(b 179
(b 196
(k 0x2b4a11ec9d2c49f28c21d5a3d851a4ce24b90a588fe4ea3c126ad679d233d1b5f87b51942a512b41d9e51a6c41d9e5fa8e4e8fe80a3a4296e4e4bb38d294dd2f2d4a8c75e677)
(k 0x82a8c9d1dd2b14a42a3a5183cc1c91a0e0ef2395ccd414da0acf12150e663c91e8e95a4e88eab438ccc9b5049d95bac2a3332754a48e0a3c9291e51b2a7334c53950427cb238a7656f3))
(b 171
(k 0x14b338ab4c9727c4fc14b7)
(k 0x67b7cd306fa958a60a7e519a68593337cbb4e53f34c27d4674c2e3e47d2b2dc9d758485be8525ca327c7767c75050df568e220eab23c7720666889d212b789bead28c9d1de3b15)))
(b 171
(k 0x99c6c25e568a9125e976e73e47cba50d20e1c73395933778559432b274ad12b56942ef29c8fa567da8694a944e828819dd052956aff)
(b 179
(b 183
(k 0x47d294dcbb2fc1c491ad9f6cf048ce5c65f976eb)
(b 165
(k 0x778fb8d333bcaf23e77c75230a74163f03)
(b 117
(k 0x47c739724d94a7d926df414fd122ef091139be73a1f2b0b96f9d6a9a4e7daa223edf5289177a0a75)
(k 0x1432b1494a48d2b4e448bbd5150c8f4295f1d206939c6a98c24284e8797e9b19e42a468f9de4d8cf3ac7521656fb))))
(b 195
(k 0xaf869d6cf0bd959223d8af86b9c2bdf248a2ae910b4ac7f275574550a9092121cef47d5a5783ecacaf47d22df)
(k 0x15451c936fab47114e3aba52b071b7d364886fa4cf9037c733b90c34fb4555a1be48c85d30f099a932b33cbb4dd0d6f9d6789d307)))))))))⟩⟩,
⟨⟨(b 119
(b 109
(b 179
(k 0x144f3428c2672c4971f4266b54e52b3e5d629a7ea14972b4892c50e75)
(b 185
(k 0x1d6e747d310eb4192ef1032a16724b94a8f0cf759ce6f9667d)
(k 0xdb12e328fa4490e0fa4195b9d370fb9fa3e7aa1e8bb7c10e97294992e906214750ca6a8eb374ac55478eb21c8f3cca50df9fa2e653ebe41950e4b90610ead274b91d643a5ceaf1)))
(b 102
(b 89
(k 0x8fb8cf13ac3fbfc435c66db7c9c81752b99b8ca53b9066d9fa1fc8343be4a49d65d9227c87cc6d0d42c9171966e7)
(b 93
(k 0x2ecf911c174ca4097d2d0438fe5a479927b9fc5c9ce40b541c842438ea3082ba1ca5184a291075bc5b67e9be969c60bab93adce07e8738ca5205f29d)
(b 73
(k 0x7ca650f0f46d224651e27c9da7fa2e73ac68110b399da409fe7896a91)
(k 0x21c91174790e45b08714922810654c87243922368ed39cf93550239d1f21c1f90243904eaad0ca1c86db3c653e4f14487894a511cd22119959da511da3915d02b3))))
(b 103
(b 158
(k 0xfb1f4a4d30ce3c9063f8fae303e9fcba448d2a5)
(k 0x10b34c71843bb47942cad2948f2a90b0d1f40ca208e429298be4e82c5d653348ee3f90a0475494c5f2748530966104b11fc853ea244ddf2858d22a8f2e9))
(b 108
(b 95
(k 0x4acaa1ca1c8119c510ce719725290e690ff144ce09882850473390a4890261)
(k 0x43bfc1d4555d8c6378e630a445d1b4831fc1f2471c8292896634a56810679c9da78a16739a640892ce4fb19cd32d52938dbe23e753ac732e4c9465292945a9ce95a5a689a664a52673ddfe85))
(b 112
(k 0xf974a140ff37c347d1fcaa19c771fc836fa441a47d488c27f8de478ce1011c9cc831bc3e99c6d56834b4cd51448f3e4ff0ca613f81f42a731bc8f1fe3e8d2328c27f0d2288c25a99d0a89)
(k 0x48caaeb464298da62a24e91fe7e86114cff3a4794398a718c6409be0aaff18cce91))))))
(b 125
(b 196
(k 0x2750f39869e28a99e699a41f719789fe4bcac9c9f6678977889d1dc817f9a68910d9c92e7f8ee749a70b272998f60573974833aa4ad28d7a2a4e721c774bbe413a77286ee9294694932df)
(b 189
(k 0x1a5ce589f23f942871dc91073af5223d8ee4094247aa4245da3a9e269a748d9e26d99e859da97)
(k 0x3acf142ced2f4e71124e9523b501488fa1013e50a9d0554ea64ee2a4eb4053d46c8cb4ced1526d942ff15243b7d032b)))
(b 167
(b 77
(k 0x1e28720271aa4b309149a022aa942445d7ba7e404f939d3d47af413a51d44913c5ee5084ed26ad2862213b80a3cb91dc3990e2591f5152c3421ae336d4adf)
(b 65
(k 0xeb4f5294ebfcb725ca32cc5990a54946236b1aa4a15b84b58b451413ad52857fbdc5b9022a8f6518da7f8d33fd12959be2a2fb3f50123cf73e42766f2e4871dea30d1517e9ee252f79dbfd0aa5)
(b 95
(k 0x13d69902868ef11214f13fc2c84ea1421186c613b7f922ad1cbdc18552438ce5990a498ee46a3c21cca3b853154b9174a91dd0a1a6213fcb223d0b3d5512e4ff4ecc2a5)
(k 0x610e4871dc592cd371b4a32345ba5607f5bd8c0856e438f64bcdd4a409ee8510e5995a12e6f234b3888aa6f8202ad308850d2cc2453a4b8e48d155ee75))))
(b 179
(b 89
(b 112
(k 0xfda8a26db4b46dc04eb0cf514b6498fe508851fc271eca14493345dbe48c7c6da3ef9)
(b 175
(k 0xce47aa45b96a8da7c891fc47ccea107cd8e666e9a694a36a3)
(k 0x80a7c284ce5892e811fca317a75a3c0ceb52253e5087c9d4891525699cb516ea31fd1e488672a4b5224a340c7c06749b4c8f569525192ed1)))
(b 95
(b 112
(k 0x23eeb36cd31dc144ee568c27f2041ddf26d8c25150d3e4df8fa5a67)
(k 0x2c48f429522c85cad1fcb1a049b8a24795a408ff2b075b195a5b8fe4284eae4a928bdc1b4411447f4e92e5084e9045924d5ad1))
(k 0x54a3c81067479ee4b873b448f3ac67204f9272688776ea5240c7c94bdd3a85087699027b875a1d1e48ab43ad1e94ac62141b4422896e8f29adf8f9fa6d96346cf92d5ee9f)))
(b 185
(b 89
(b 112
(k 0x21a8fb8c3ad67496728fa627ea6a86be4dd13d7aa663da6a7ea3ed31c68f9f2df)
(b 147
(k 0x1429328c126d35ba66b3033adcf9719724ba3e86a644baf4dd)
(k 0x9cbe53d4a4fd13d7597a4f4bd0479ca2e4991267bae868f129699d6b39ba5e8a927c991ce7c9e27599c441d7395b97a03ace51ee73c67a0cf39869bf1f)))
(b 83
(k 0x9ea72e7374d345d2913e34cccbd37c719ce7ca1a78c444a5ce498e94397a5cb444c5d60972f5cf393751e1bab5788b7699bf1f)
(k 0x184771324e9225095269049a1d5a508a23090a54b449f1013f53547c67699d67c93ea504f8da21718aa7a94a1b4b71eaa5338fe8f)))
(b 89
(b 112
(k 0x19e7a8925d2d47c4e5ea7ea66d32f5172ea99a3e4ba1a6abe445e0e9a8877c9397a89cbd63e8da1adf)
(k 0x112d339cf90932a5121bead2c4992a4a32463e6902fac5114c9725a926599221f26fb8cfd509dc24d1339d1f3c5175b92e5a9f25ea1af707ab8da644cd57ca1a5e8974e5ce8f))
(k 0xa92d48d2cca12b439d1a568c27c96a8f1c67a96a1dda67ca941b4915696214a674e89d2956a7c8d669))))))),
(b 155
(b 111
(b 130
(k 0x73a5c992149d24c8f)
(k 0x2b448536136dd35493234ad99a967b29c40d4b42d334369e5387d7987b24ca53782bab49b164dd2ee429712d8984dc3cfb3bd721b642a6cad08fc0d366e9f49352b7c0bb4781892539bab7))
(b 91
(k 0x4daed21374ad202229f688a1e818a1294ae355f2972d4a71365393a4992e3c9b66096b0d0a94d9725693a53926629033554adf)
(b 81
(b 97
(k 0x222cf355292b4993a457af442d5aa5a06206773d4d71b5d2eb)
(k 0x2952e85049a5d9e478eaad1fca1274ab1323f83f9f44b1d5031bd2e5c9421d4cf2e46d2947f49a9c106b77591e3d8fe6d82ca4c0ae973ea94eb2e59e9b))
(b 136
(k 0x29d2e6fb3cb73a45d0a54b87d52d3646b544353a4b942bb11a368fa5394a5497303)
(k 0xb924c852f41d36f739f280a3423ed54b91e4e932499361eaad1370342cdd5b8f574bac0bab92f4e94684baf4b95d94adb07b6d9de809d686849baca536d0d1ed2ecf)))))
(b 143
(b 109
(b 121
(k 0xa109b215c61e8fa679aa5da3c691d495067388b27296e678852dcea93)
(k 0x16e510f49b2ace909129622938e22adaa759133aca507d5a8d29379b3c719d652841ac4a57c87594a6b1cc8d22877a52932e4a55ab1c2751e4b8fa358f65292695))
(b 165
(k 0x81a449b1e4971d48d284ab1c46707caad7a4e886648f649869529d695)
(b 130
(k 0x3a95e388f28515e9b40ca524cab1f4911ce419362454a5d96658871a148d4e926c7035c0c7919d0d8d897275ce7a899b8d0343c43dc681cadf295)
(b 123
(k 0x52be44b9364791ab33ac24cfa5491ac725e559d64d9f295)
(k 0x79a349131c9b0c74d92aa52cc6ba525a8e63b9924197238c4f324432e4734e8911ec9526d4b0d3ac4299e4d976284a53acb52ed020b2771f4852bcbb598599e47b2e428a952a97)))))
(b 185
(b 83
(b 100
(k 0xcf344e92dceb244c7071ba5a2b328c31dee889d2254c5709ca9f)
(b 108
(k 0x13df2bd2cc9f32462946599cc2cda2a50957098667)
(k 0x12e3d97a648e66b89e4689728ca12547f8f95c5e98e7594a669866e9cb0107123d3e5391a5992a5085992ad1529dc5293e388f6468f243d8e3749f51a0c2a58a1c53e5988f51818a447727d2a67)))
(b 119
(k 0xeb7ca5a6299e8fb841c697709d30f19ee51397ca3ef323412eb3255c66b98e6297ad1)
(b 203
(k 0x20ccf1fc09f92acceb70aed0331ca31d6249e609f9c926e159a0638cdf53d032ed8e345467d12e5e93264a3e12ca35287ccb4a31dd013d89137cbd2dcce19ee11f52695)
(b 215
(k 0x4facdc29123ee540ca329c12e499f566518e92349319cbd4a98ed1)
(b 59
(k 0x3f976f326c9f234a312268a0e24dca1dc9347cd73acbd295e64f8d13954f87a5428d8e48871adda2539bea7a0e254b372863a94a347c9f29de61a279b3d267d)
(b 239
(k 0x254a31eccf234670e33ead24fa2e46946932ec40cee948ce678d15191a5dc7c2534b79a1f0104aadce1998d1879ee57dca1264f9f49d0499dd3a528fa952a48d28de617)
(k 0x1c4eef32ec9131ca327c3852272982688d141d0f394e13ba54206b770a0e729865198e434a524cdf47de67d)))))))
(b 125
(b 203
(k 0x51ae5053e52d0eb709e28297240a5cd30f3338ee419ba09d1ddf2b3255c29f0a92749f709a6bd059a5d298397a7a9f2df)
(b 163
(k 0x5e95c19d1e2a8cf484b34f97a690976797b1b3a4d31e43ed363b95edf)
(b 171
(k 0xd7444a734ccf2bce90bd538f3051216b97a57a3e53a2274be441e3edf)
(k 0x1030d3e49f37c415ae4350559cf9489be11f272551141556e104899c951d4dd2cceb206ce13f408eb1f414d33c4e7a3859b5437572df30cc73aeaf07))))
(b 119
(b 165
(k 0x1f27f3d4d731424a90be5a2264d34861e72b8ceb)
(k 0x4aa6423dc64699e7129ce53546a9f2879e63a8fe82880b8ceb67a5c3a98e329aa4d95672a7c25de6699a20cee3334753d48d7c9cabd2566a9660fe48a958e629c25e9cadf))
(b 113
(b 203
(k 0x166d51d47194acf314951ee4a86ea4deab740c6a9cebd0259cc77428fa4198a4aa7ca3)
(b 215
(k 0x6a49a0625d46469664a91343503470cf4991a4a8feab07d719d2699e2d1)
(b 197
(k 0x294b7205332ad5719e7583aadd02e10b37492a679461c6cf314a34bb441f5265292a46871964f540cd533ca325c8db793e11ac3354df3a4e140eae0cf499dc9f2e4df44cd73acbaf3)
(k 0x9541d4730cb70db2dcb33a956f74944b92a679d2d1073b452986a0e8fa061273547c972debd2e4e955e0af3))))
(b 203
(k 0x60b3ce33e47c8ee609ce5ca5cf51c27c9569f1f270adc2ada2729ba8299abd094b1d033d60e709f22e4e131e1edf)
(k 0xe90e78687cb8dd23ab447d37cb927c3a6c67899e1d2d1414b927e9e6fb8419e1a4f8aa5994a6f9d2e5))))))))⟩,
⟨(b 125
(b 102
(b 91
(k 0x6c9e4232db6c996789fe304777c9d68adac3e5c6649ce6d98a7588c8db3c1955e609728c9ba5994257)
(b 84
(k 0x13263b8cc914ec52f421a5571a0262a3e79095be4e526d0f234917198a3997ab3)
(k 0xb94690a4193eef1ec790a37398a598a36093a3c9528f05746cf63c9ce1ed82549729b05d399b6358de6497a1f46b1bd66418eb3e51b38ca9304f2af)))
(b 98
(b 130
(k 0x1669b214772027ca74ad39c39daa8f93a70922a3)
(k 0x19d46d738ceb0f333992628a6becf349dd6292d786a32551f23c8ce2396673ba431cb319d36558809f4e7519523c9ec678dd1ece32654628d8a648d71dc9d245669f))
(b 108
(k 0xdb3b952bd1ae46a0a578ee4c8249a4574885eb14a3419cca111b7198a82a3e399d621a41954e9415ae79)
(k 0x132770a33046b4fa0ce937ca7234bd1e43c906469d236c793d8e9759026f8691cc77234830ff80a0a795eaa4155364083bbfd927482cce3316028f9b69b3d91a1b69b0f38f9b719524dd2cdaea1))))
(b 113
(b 146
(k 0x2049f2648d17c731ac0e273434ee8d97260a029303bbac73809b61c67595c6b1cc40692599de3e97)
(b 111
(k 0x2f46f26c9d2145709921552791ac3fcaa6f96e8303752126bdd053bcfa369369710130dce6e9c239ce3609de93)
(b 160
(k 0x10147d131c503454eb36d0b314814343cdee81a1adf06bc84814e94a166e13dc1f63673b452ef914a6e9f6669d268868be502ff)
(k 0xeb6c96e24d413ade63b9e46cb14d12040eea51e4f36c99a70873bad03032cc7c8e647ceb3c9365593e3e41dd4ad926cab2358a04fcaca532a148d59902d5))))
(b 119
(b 146
(k 0xa523d0138c7337c13e028d9be78a0a6da5cb9)
(b 153
(k 0x25c295be5e8f947d2e4fa02f30f23648550d214552e8c8d21b2f9455d256bac548f33e4814b93e4db1c244ca4d93e1452b0a291154e52052eb3)
(b 160
(k 0x1f6cd2f4b331c20c734e94a468759673920c9d294b547ba45998e39906729fe9f37c889d26d89f79a2a0caf932d15598774accb37ce74558e97)
(k 0x389d2eb314b91d6db2cc4b874a5cab244f3759025998a5c9a34109cc2dd25993a3c93e6290263972f5))))
(b 155
(b 111
(b 109
(b 98
(k 0x1aef939d174354924cf515d779265e9cf1f274628858d33d52a423999301)
(k 0xa92743f25c7b24c2dd063c9269b099548f235cc14197a0d67ac7cef499a42166b3e8ea49886a2e77cf41a553133e51f35d06a5))
(b 117
(k 0x97779feb94f4c93ad1f4348f1ecbd35c2f4ae4691e39906338f2379625090a7d)
(k 0x23485a327f9aa3490a6f97a469f493304b935c4182ddba832d48d23ce2509263c8831f46f24cf91e52e428d22a4152a5216027a9ce7c9f4f69b)))
(b 146
(k 0x4dac4972d43ae02a909777a1a75a2647a94b90358ac7344e3e629726d8ef2d45324c9723d4a9f)
(b 97
(k 0x2226bb9d1f2042b5eedb0792f47156a22a5a320795c8faad40d6e11f3e4e27774bac2a5d27592e5b93e0774eaad7ac5)
(k 0x6bbcc4993223c794d93a40bac126eb3e9728f91147d3e68880a2eeb4dc0c4284dba4972b5d627ca925ca1101509529b20cb9628a92849d03cbad36971a4df40b54db))))
(b 143
(b 146
(k 0x4dac4ab214970774ba9425c7b8fa02a92e444da611b79a147fa6dc69f)
(b 121
(k 0x5bb8ca52140d28d3ba740593bb8c8d50a5c1e5c66b838b1c5d164851a4ee9b023ce57a4b8ee5893a698428f2e31a5361d46b1cc771e46926d269f)
(b 141
(k 0x2f5373ac4f54a5ea367ca165c9d7031ce58a2652a7a75972d5054a0d7a75bd411eb125d324e9263696e23d0b3dd3e5c885cf51b2e54ae3)
(k 0x2d49d294818e2349aa17aa92950a2a4812751a2f46740c7bb8cd54fbcc1d2cd5592e206cd2041e5ce858d274a35522ac793fcb7204974d94aeb))))
(b 89
(b 179
(b 111
(k 0x1329f1245690ad13aca545423d1f24a2a7b9720de9b11c6b52b1c1af136da2e828d13dca548d1f41e02dd)
(k 0x1e71f3bcd109db0d3681892509324993e1370123ef3345bae305aa36dd809b6778a52a44f936b52b49737e3ecf))
(b 191
(b 158
(k 0x1eee336d1712e548ef1f1baef12e899aa23a7a6697a55926a5)
(k 0x1e31f38cdb39c1cb1f679e6779cf190d7739c70d0eb38e3e6d9de31ce33acb328dce9704ad1ed526cad444cd30dcebd1c673936519ca66a06b7))
(k 0x3847938ceb334dd2342de726e84bb8c93689ca46acc272f94051f1d5c6839eec70f7638ea709ca3bd0d38da2cf0e17c9beb4a86719a62b2f34acef31cdd395078f8d1374e580972a3)))
(k 0x102819466e8e33bc81294d73a48f5699e1baa3294f73a53e166469dca311a4992eb914a518529c5663dc992b4a163a4433ca36e9f281966889d21351f3bc8f41cff4458e72a7e1675))))))),
(b 130
(b 114
(k 0x244a72147d22ca30ce8f93a418a751c679882bccead3e962224af194912dc75909968d)
(b 108
(k 0x1466923ce10e67f9da829063f831a34833b491416426586d28c1ce268d1fd1ed7)
(k 0xced71e4731ec19d160c667479daab29c4b48d424fa15c2720c754255e76a5c216951d51b1a52133a5a4ba026d9da6c94ea3)))
(b 166
(b 154
(b 108
(k 0x634d447c453147d414cce111e9aab2a0a628f833bfd3115a349124aa3e731d)
(k 0x89c5d0b4f9528f1dcce1b8af3922cb1045bedaa9ca2e519621174e53e4a99c374451f1f1124a890a2e9cc753e7687fa7c955194e83))
(b 114
(b 76
(k 0xef4c47723c2356a57a741f5433b51e156d5579df390c64784751ad55786a93f33445173bcfb1f)
(b 82
(k 0x15a81046a163a405214ac9d6aabc1e60311272ef26a4faba9b89ca6655abc22556776a9471f)
(k 0x90c049d10190a46ac95e8302e9dd2e5a8894c55d565071f0ed8093a918779ca2e121469dc7922c9d23e3e5b)))
(b 84
(b 108
(k 0x3ec4d44f3aa122bcb533c74579654863e4793122622d52465785d48622ed)
(k 0xe29531c48a3ad508f9cd112c52a23e6a99ced47aac16cd5458734ba9c91a16286674d5498ea027784baf3354c6220cf1d33cbf48e120639c99ccf2fc2b13c973fc5b4863e9f))
(b 184
(k 0x95a7ce664a2c958ca40a3e972d42bcc6278484916aabc852548d3992e9d11f1748d4e89ca3f1d4cd2b44523339928f)
(b 74
(k 0x4fcac27c678b85793f7919e728315c23b352acad2448357afcef057a7cd529d160b6d54452e22f1d33cd547857afc2fd3e8894e8bb2c7c0ab99c7cd22433913d1f10a4499d5e9d)
(k 0x20d5e9d2447911d57a622425b1ce3e3ca5cef))))))
(b 184
(b 76
(b 142
(k 0x82a56a1)
(b 82
(k 0xeeb50af4fa3e829468b10a8f96e389225f92a569468f0d92bd1a568fa3b9464593ea909f6c91e3a9a27f92a2147f10c953fd5e9d)
(k 0x1050775a810e5a7b22c9d82db4af0b52a5393b847ce53a3fc4cbf)))
(b 82
(b 108
(k 0x751a4cb444d934495013cc4ab539fe659dc659b24aa3c3f81a5965523c5d3c5aa5a9b2af)
(k 0x975485e12157a5cd13565a5715e6a84bcde0a679a223d1d4445594e335114752157b54959c9312d48b2a4b14848f2aa91b3c2ac9f29e0a2a49729e628eb563e770e9254ab2455e8f95a58946bf))
(k 0x3651a1f4a74b92a578fe770a73b9461dd2e3ca0a6a8fe9d1225793e13ed52348540c953bb2425b051a4d12b850ccc972a4ab23d595346a8fe67c14d102b81a3a7e99e6ac7cee7b)))
(b 121
(k 0x3ba7c2bc1f47d2e518fe5893a9a81f52f2d1dcf6fd13c12d27a5d5e3e92b2549f3bb2429daa4792a3f946588db1dc2565a8f87d42c899c99d420feaf32ced1d50b1619088996d1e3fc753ad7)
(b 193
(b 154
(k 0x44a142151a51a9c7d444a10fb4e895bcc911cc9d51a2295051a3d06508fe2a9b623d213fd3a256951944153a8930ccead)
(b 142
(k 0xa12b4a329c2555e689472d1aa77)
(k 0x8f41aa4ab404214e99ca5a15f79568fa6397e4a94d4dcbf28e3e254db47cf6fd07d5092a4e8675794e0fe9d234ab354ee112ad31c7d29c9095e7683e339b23ea3552c5)))
(b 76
(b 220
(b 154
(k 0xfaa933444512a13649128c2428123d3a549223e9468bab4485e6959462670d445176ca0a65a7c1f6ed90851c5e568aa221f6a1274b128e3a95)
(k 0x11f1625a9dcad0ecc1106479b2a945c2865a47823db31354a2e41b140ef2d46d42c9))
(k 0x852ac891f4a32b4952844a8774e52b5096a5895ec947c42952509463449111d85a8c59214b14a890a54ed11ed928c8ea3eff12b509f55ad7))
(k 0x9544cd523c771fccf3b4a315a4a942479065382592ea73b95ec5097579463bb241fd2a2c90a1f695768ed518a910aa72bc692b47f28daad7)))))))⟩⟩⟩,
⟨⟨⟨(b 179
(b 141
(k 0x216289ee51a144a50f4accb7695e91043ab491678a32446b19c87289d2950e2488b2519ee51cf73e4fe7d0f74052d49dda8fa6e8691e4f854a0c711cc7f11c672e59e89)
(b 101
(k 0xcd1aa8e99946fb23ea384086a99ddc671d49106b438b248d1d9a72ab41463e6791f44cdd435c651a06f30a8c4d1f71ba447e7a8da024061a629f238daed1)
(b 117
(b 111
(k 0x174c2d930c42e4223edd42dee8691e5589723d86753952b)
(k 0xe33e51f4ac0ce8971a5676896539be3ea36db1d6434f947d034cca7669e6688bf6ca04112ed61b143e5b26695661843b0cab3650b3a92228f1549c5d1c46f11f9b8a67c99d12cf))
(k 0x799fc2ad1e7ba8c10303244fa68b34c33a41c6dd388b262a9c798fb28d151c6f342d2f3dcd13a5ba9399661a1428d6e08541a8c71375e672996a39122ca4e0e2a322586489d29f))))
(b 143
(b 141
(k 0x95a260247aa43ea5c951ac4fa025b91232895995aa8506f448e643a7477a027c95e7f0ef5c93a12975c2d1746d0d266f913a0a808869bc891fd6a1126724c7b1ad3e91)
(k 0x751f52ed522424de68292e99a7cd12dc42d6e6a8ca4e912354f30d4811d4d11c6798feb72750ab33a44b879ba4893b52b42a6610581bcd2b4552295))
(b 197
(b 101
(k 0x14743ce91c4dd214a34cd2b39412b3a9c6160b99a0e2855590274b841f2972acfa2c9d2449a6d1071859d266886b3cab70a2a7691291)
(b 95
(k 0x43ab4a925c7f19d0d043a4c673e5aab30f36e9a26c886bb4d33650f405aac507db7e52404dd769a6db)
(b 89
(k 0x1f2d52ac4bb452b2dc9128ce5384cd12b388428e27515449195a2729e70b017526ad6798a6a8ca40896ab49f20d46d9)
(b 113
(k 0x74d1d0e4f9d4ab194195e65b93e389a255a141fdbe6097281)
(k 0x699c4bd2b4c3374cd3a4b319a599465596e30c512ac6a9865b9d4f71750aed10e4099e518cf2046f2a4c128c831750a0d6338d22d8c22aa0c7b049ccd46679d53ed9)))))
(b 152
(k 0x46ca34552943d0304ae824ecd61687a729686aca62af538d2311f63946629b6819ea919da4f51f4a6164a4c7314366531f40e3701067c55aa5ea6a858270536399e8324e3f05)
(b 134
(k 0x101454b34151706aa5d666ca161064bb649551c7c365013b5464a90b4163f0d0225ab0546ce54350b344d98fb3c3cd2a5795687893ab5da23ead30ce98a8d52b49f25656f9)
(b 98
(b 167
(k 0x19d22894bdaa2ddba8540ccd0914ba544496e21df26795e95ab42bd1287845dea6727495c0522c7)
(k 0x95a171f3bc66893b84d10f7919d33743c4495a4fa5f2b57842b8496b1ce912b4f95a6698e74a268fd8cc38587f11c832747b9d297b54bf30e2af9))
(b 89
(b 155
(k 0xf96a8e251a14519e680b741c5aa7991340441c2cbd51a069f1266d9be8d9f22250205b388ce8925d9e1ac97454f943546ad)
(b 185
(k 0x51cf36fb1d510657caa2e111f4d5f2d1374e5)
(k 0x82b84e53447b91f3e5e65b9ca68cdc3dd2f7c9f689a0281aa32b0f36e9aa48a1a7287ab1d2f0e2cd4343edbaf7252829ee86a6b756f8246c6c74bd332dcf77c95715)))
(b 176
k0
(b 80
(k 0x6dc4d0d1df0b29c435b6d93ad171d6719b62e61a96a36ed1db050d986a2e8da02256db3ad1538d1906cc9d0e4889152e4a61a330d768435c66298eed85a0b51)
(k 0x4ce3e9f36e36d94151531c3dd2b6ea2aa592b63a32ed)))))))))),
(b 196
(b 132
(k 0x144e94babca107d23c696c95ead139508df32c8b58c2b09c5f4fcff3055647a5458452759823ad96478e1354652dcfa7d9fe9f)
(b 153
(k 0x304f12ad5f330a6c4c9719666cb09d3f95255856a5c9da6a5a60a232145ca68fe55a2e3e9f628912534551f4690d47520642a7)
(b 146
(k 0x23a7da540a2e14752ea7444a9139889f6809069f06c9f67e53912789fe0ca55bbe42ad)
(b 181
(k 0x1df214ad1d3a53f42cff0719995a7d9d2a732cd9)
(b 195
(b 76
(k 0x16518e5693e919654aa225bce483305171b2958af3647d9fa1615b39255fe60d34f1)
(k 0x11723d3915e6c92a5393e42cfd3b3044e92ea69a27d96204b47aca9d20c8b3bcb19ca2e222a922c8525c9140517ae9d41dec27da2e7f))
(k 0x1d2d93cd210d9b1bec56a666cc5c3a5211a4ee339665093a8b825a75175698e7f))))))
(b 132
(b 184
(k 0x55c44a12047d32c9d3fc8f364d10574293a568329d4f33fd3e27d3b35556af)
(k 0x256ad2549f0fa09f31956af284d1b0bf40ceaf91bac4a95612aab16c8f888a691eb08dc950ee4a90a4895a4793a67579a313))
(b 212
(b 146
(k 0x27d166717c3725ca9090a554e425113f53e7720c16d0633a12ad)
(b 167
(k 0xc70ad4795660abcb7075c84b78e8ff23d8e1a48f56cac3363a7d87f91f1d3ed173655ad711d5695691a56274ad2ae26649b311)
(b 195
(b 76
(k 0x214a92aca11f4b31b23e95ead0858994258875a3c7d3fcef568ea45a5444d5e84a226c9fe065a29f4eb6b9de9f)
(k 0xbb2129c2ad1e60abcd906e419f4156c794f131b84b2c49122c77276920ee9f2145731c956282153b2b4461275))
(k 0x2429d42447a2244d256ba166899c3cdae4896e305a3373bcd9))))
(b 204
(b 142
(k 0x111a4a029f12e4895e63a221fe789fc7d569aa57122588f2aea364b95e770d71f4f13fd427795e67)
(b 154
(k 0x1f5194750b3669a4b14e4fa0c9d1ab17)
(k 0x81c847b2751719c20da28ba9a13a813bcaf1de9215a4b4049d1deaac504b9ed039999e90a2e40d2b4751720667c869276bf427511398ee12b339cc774464233da309)))
(b 220
(b 192
(k 0xaf2130423ad72b52b2de42769e2db23c4b91e4a846ab4a927cb735642830a9a7a26779e267)
(b 194
(k 0x33c4c3265e277254dcd5a1abc3ce9a6d90656a82d71da90c449ba4ad11da88a9a5b98e709e61593eacb2123cd98e9a32b)
(b 190
(k 0x42bb423df73740c31cd19f9b2659d24fe062233f32d57330a7274972ea9a27f1d42847d855681c840ad9992d3a27d064aa020b64b404774b99e1b29d32d213047d33e9b2b)
(k 0x578dc1219dd3d334dca7325ae4b99f0d51501))))
(b 180
(k 0xed92a6690a2f5513f62c4ceb)
(b 156
(k 0x45cb0a6ea0bf5033b4ef0574f7558d9fa86b5c2be4623ad74ad21a6899d8435cefb0c868313)
(b 108
(k 0x256f1584bd3acfd5149fa6e90906a292b1aa90a5e9598e9a12b47d349720eb3131daaf863bb5099588ec853f5062229da244c4b424a7314d120eb323)
(k 0xaf27cb1254d712aa72dc45daeb09d6918964ad173550333e26ad)))))))))⟩,
⟨(b 143
(b 109
(k 0x4e8e30f0ea851642c96242c89428fa5dbcce50f2438ce358f6498871e44391e3ca4cb5224bb7290a9b14208e338eee3478e63c9620851c5c70b1647940c9b4990eb7)
(b 105
(k 0x99cad0f344c945c444cf0d1fc21ce53450d349c42150e3b8bb354e795a2e499ec1772b394394394a408e52ec1a4bb32cacb5204853ba244786a9a48d164bb214ee578d53950ebd1c62c91a438feb7)
(k 0x8197adc7f16e892ec689ce438fe992148191e4490e08f71add0d42a948d2bc838c679a66469a22a8959dc753dd053457a9d)))
(b 147
(b 113
(k 0x1d246a741ccfe468279fc473e8de97204275d2699ce67a1c9e8ba73a327483a8e2679dda68691147cb74f4e949d31435e293)
(k 0x13f4890e81a664c91ae92b48186796e93569ba428fe24ca52dd334ece74652e5e9f49b09d4291e4d8fe19e73a152e07f28a649126c3e4fe489372123423df30b7497aaf))
(b 159
(b 125
(b 203
(k 0x2755edf23ca104ea1dbe19ca13d96247a6c7d29c136513555e264ee478f6970d225c873ac29328fa7991e2a8da19e8f3f511165229f)
(k 0xbf21e69c7c9d2a20ff4b8fb7cf14448f27ef9111244fa368ca348974290f4d94f0b09f25c91398992fc913d86fa64cf05))
(b 119
(k 0x19e9b2644f90a8f2446f1fc7d204b529c488fea5021d9e9f3b9be7888fbc478be4eb414e95fa5c34d0e37d0218c7325c9b4291e08142b7c553f8de9d)
(k 0xeeb125c2152e2156e6fa94dd0ee3890a79833b8cbf25d6e9f04f9956e3688a43a3a1271f9f90227c0d33ba4d3e0772eb3c7d4b9325e99424d7e3fadc8195a9c9b)))
(b 153
(b 119
(b 102
(k 0x52c3945e2a4086583a4e4fd5d3b08d2b8f244b9533078a24ca408f29c8aa195217cc747cbcc0ee891c521399364088a994493cd0a36a7623c792ed3f2b)
(k 0x22a1ac8f72a667ba6d1d3cc7329c272e937d220ce47a44349fce53cc8744a940cee91c51e6f93e3c8913e47923c8537d2b1fc9f398f93c45137d0e9d))
(b 125
(k 0xaa799dd0a9d284972ae9122410e891a4751b4ee0aa913c46b25c6947a7c3062a88ab6a9a9ec3ade97a6e90a6613f57455ca263574dd158787b2448915c8125c7f304328a23488a608da87156569b)
(b 113
(k 0x74d1c42902f725d070c1829a6f3042c84ee4f8cf3c54a40c7434cc12f526295123f813e5d3b94a78994f34b9032b)
(k 0x26ce9091699e275a94ad0d32455a609ba5890a478ee930775092e488e52451520455305368e843a4c4719c3a8ce29a029120a7752c849f))))
(b 191
(k 0x892149b51cad0719595a3accce90855292e4994e4ec74f3)
(k 0x42c1d6523f8cea59c65fa8293adc7d33d5741c50616679369389b83cac2dde28d85b912f1908890cf4face85265333a4b708f75a3e3e8ee751a6165dc749b976f3)))))),
(b 141
(b 202
(k 0x23e9d1dcc91e47f1367b09d26c9580a2e969de3fae43bd1f5d4cfbba5a69a1647e366f8f287136858ce4aa1a3f8eb34cdf28a94758f727c9b294ed8087b95cb537dde93)
(b 112
(k 0x11f1720e69f1ec4723c7f3ea8c4f891b7d1b3e48f3e8cf030eb3e6468d824ca2852449b25602829a68ba5aed1138da0a86a5a0fa9f3347f2367c9be489450b26e3ecf)
(b 166
(k 0x2569ca669ba4f010794ad3a4d93e152ed7baa213ce719d1e7490e49c8cef05a9dca9534871cd9f1f)
(k 0x8db252344d1747c93027d729bb3e3e7698add0fa67a26136b976a7a64bdc23e854e93e7793606f94552569271f678fe4ac9b544933dcad255da87))))
(b 101
(b 147
(k 0x3bc7d325b4350333cdd03ba65c66b9ec1f29d6b92947d0d7199c47dba949c693314127035694e8710143493719ae7c90d3e5d223e3b46d0d3e433cb677304d721ca2a5)
(b 157
(k 0x11b44d2b35ce94b51741497a6ea396e51a424dd534bd1b2ede654cdf44ce34bd1b99a169f8e34ddd31f)
(b 145
(b 165
(k 0x7ca3e5fa94eb4dd034152346c87)
(b 171
(k 0x2571347c4ad1f719ce77ca51b41533)
(k 0xd73e4eb47c9340c439d6528db38c792ecb91ec9356ccc35d0e75a52718a54a46b24ceb0ce67a528756c9c52a4e0d789c852f86844dc72f7c9d61f2a52ec6bca63efb)))
(k 0x71b5de69d2acb726c559367ca1ce909b87a269594b4cd2b8fbac8182e939363e5d27d9daa5))))
(b 111
(b 157
(k 0x202d145cf336ceb22ed741427c932ed333a8418feb95384cd3f23344fb26cfb1f)
(k 0x9b214a53dc2952e60926779ae47ab43adde3d9296baec3a92e478e23e9320eb479153e20c8523c4191e3ca65764986d2649353b0c24e4212e9d364529f4a72648f24d5ad1))
(b 171
(k 0x812c9f49d374b10aa48932bb2bc44d2965a7cab049b8ce23c8fe4083fb6c794c90e1ba81165032ec9727e52a7)
(b 181
(k 0x4cc85344e92ec2950e228ba47a163692624cfa5d9224c9d6ad14a6696e999d2619769b0ad4098a38a6674a9c9f)
(b 201
(k 0x1d6a74a46da52ad3a49f3143e4eb8f8a8d161a94b8c4c9d640a5a539d29498abb14a0fa2e90b214bcbb4d956132af1267d1d48f2eceb5684199c9330d3ecf)
(b 91
(k 0x25e90b34d92dd33344a70fa53b746eaec47d9e539d633d2b4bd534cd9a10ebf3edb233da2ad)
(b 81
(k 0x57c4c3eb8c9f35cc33b4c5099addba429254cd2374986569daeb3444293e618a5964dd4d956579a2266d930d5342d5acf)
(k 0x19e9b27c8512374a521d2851f4718ce61a6c916d93e0fae3628155367d0d533244d167d2cad)))))))))⟩⟩,
⟨⟨(b 125
(b 102
(k 0x75b547b3f4db284c5264dd15cb912b8090e8b9de9c9ce3bd72629ba9686c9e4f921ce737c7c9ce578fab4648525aaf9434e7438ed39c913e5d65c9b6af)
(b 110
(k 0x86b0cfd324910ea2c922ff354548fe2c8ee7b18adf)
(k 0x73922631ec8906342875abc912e486912739da7c9be87568ee0eef91a463374ed224df58a648d1065ca9c429b2999ba6a9863ad12439be30c7b35522a9)))
(b 113
(b 93
(k 0x12d0d354bf464aa23e7ca95292e4c5374f738cbf6fa74b70876f8a63f96e609fe2d4df3fd0d325173197e93)
(b 117
(k 0x238de46906a90ca29932a51ac7f18aa10a52a5f260972369d69d0299e45b1a44d3e8679f4c6359fe3f8da930d619e93404a6378b62f8964e84998cfe87)
(k 0x112d13cc4d384d54343ec6932a06269c2df3fc484c536ceb6ea06b7)))
(b 117
(b 155
(b 186
(k 0x1012849d39c7c9424eb5c9310e80a728ba94b18f26f8d31f)
(b 179
(k 0x809def347c7505344bad0337c19dae478fa8988f758fe7e94af9)
(k 0x4c53b3552b4851525c959121c9aa4b82f8a649c7d0125d9e43d113f4977588f21c970a5449d64690e7d7cccd031f60f143c7df2df)))
(b 167
(k 0xeb0d10e8aa2469a02cf334692bd2707b94a43c3519b0be48c81cb5512b185d5b92e226424adfeeb)
(b 179
(k 0x9d24d3933d1f43473a3e4ea4af940c7c83310e2cac61ca3ef940ccf37cea209e6cd0391f4ea8a99e79962dd)
(b 119
(k 0x1cb7d2139c1f4970e5f29e99e0f94bc861a8ca02d5)
(k 0xe4e334ce737cf33ac14b337c9ce759e280b543ad0e739f2909a66085bbe49321c8929e3aa5ca11bedd4ac3e52b999ee1f32b3ddbed53e99b15)))))
(b 93
(b 119
(k 0x9d18c21df2808ae97)
(k 0xdd4e92e510e5213dcd72a4d105aa95ba484df25cb758cea294ff58ceb4f4df21a759f2d52dc3fd266d92e6fa32dd2889d354631ecdf34bb42c5326a86fa1cdd2a4ff304775296ad9))
(b 97
(k 0x1f2d530c43622ed4fc0e4ed2bdaa61c85030eb5492e8cb64b7)
(k 0x6fa442dc29888485ceb72c848a5e81964393cd53344fb7f95e348a50af7c9628694255a57110594495e6fc85036a8529dcab2651925c54bfdba7d)))))),
(b 125
(b 108
(b 155
(k 0x95bccca9f1b48891e26a34ab2bc4e46a2e8ce698f2958318cf391cd5e4792e8507f1b5d24fa9a4691e9b)
(k 0x256fb70a1ef942c57b1adf414ff3cd1534c27c977084d92c976f9e27f824c7caf23ce6021d12776acacaf698479dc792460b4b))
(k 0x13e2727c92d012e4f137c53a2e6f95d36870ee4895e24e81a6d3e3fa3c809220e121c761b4871fe5a9b2046fa44ad3388ea106a8acee11c538f28d8ea85a0a7f9be774f9223f9425690297))
(b 153
(b 155
(b 109
(k 0x549a4284ce4990e9b06d258ba6484c512a96990e770773e8ea4991243a94339867c92e498ee8f)
(b 112
(k 0x970349fe62438439a4892a48190a6c7523c0eadf9091e698772247523e6285069989f286a061be9b90a5e0df9089cf919d0a7d)
(k 0x13a85025e629ca26228d3dcb91fc44a849307d54877224931f50aab11fb18da40825cef312062269a9c95a2a8183faaca990844c8497097548da539565ccc6229b)))
(b 113
(k 0x13b2112152a627703b90e752054a36b7cf30a57b9e61269f2949b21e5640a42d3)
(k 0xa5b4cad2231d07d69a9469952469365087ab4d5a3dca126d1f4148f2a47725c4c5054483595c876fa94b93ec549f)))
(b 181
(k 0x5b9a30b4ad15394c32148d10a29ee937cb7a36e51a5369596e3a88550cdf48d1f44425d0a4dcac694fb6421c97258973a536468ea8e9e65b9867fa0aa7)
(b 174
(k 0x529be8aa25052747534c9f3e41fc9d4d93e52abc127176f9d26e9a2699e70b0df438c6358f2698c334526a7)
(b 195
(k 0x13a37d0b1f433a24f352a144793a8d244812aca12bc34d268aa162e8ff25ca542cfa4891a57ab423c8d6c912858ea9f1b21b2852b62a15add40840b651a7993ea7)
(b 209
(b 97
(k 0xf330d152bce522a479e6938e20e2a95784e8e279ba5a261872ba4894648525cb70ee3390e3ca7d36d9)
(k 0x3eb648952a14579121c4890695297257912e925cb76ca6c3fdba4d8d2579272247d24da2ad))
(k 0xfb150675493a485d25084d99c372744f3cd3ed9)))))))⟩,
⟨(b 108
(b 76
(k 0xc70856a9c2639e70d4cc10a871fc7341576df0916392a6090a89085b2de6879b270a7c8aa167ca725fa362e60ae91d66883e4e6cd3a55a4f81aa14ed245374a58eff)
(b 94
(k 0x454e936c1e2f93cd5a539fe810654b9d2b30855d9b2c510a3c9d6749b6629c41c4a21a9126a9e6133798d57623f2b3fcfec7)
(b 82
(k 0xc738c4a9fe6f9da82c34b334cf10d56ba3ef9232c513e869d243d2b455e231ce347dfeeb)
(b 86
(k 0x12986ae4f546d1f414d731475a3e82992719ae628ac71a367aa0a43192719666b8b98f9b67c8ff62871c8cf547dd65b)
(k 0x3c4b938d0a5b254bb3240b6b54e5d6629928f10c13d8e6b83e388866485b62a0c3e5c66d8db5c9922cd8a7f)))))
(b 102
(b 64
(k 0xd11fc47df28690d47cf979a0ad51aa9f22a488f932c4936c7979a5abb086b6db28a9e67fa1e68ab45ca3e6d9d686a5a1b70d47dc6c7)
(b 68
(k 0x3ac739d612b7c96d7660a0b49226e311546dde3ae2e82a5ab91c25c98e399d63e51537d056a9c71f)
(k 0x6abccdb3ac1d50e399e2c70435c90e328c7254db2da0c39dd639d7a8983e9690144d0d4b5c61e6c7254569aa791fd7247)))
(b 92
(k 0x479feeb36c4098e33876239623f90a9929c1a9a2709229531410a6d7998a4a9b69f)
(b 90
(k 0x3a48d2b48f05cbfd5a42833a1d8e5ea64659a21f93331cd13cce932cce95)
(b 98
(k 0x4f93c5ea025689e6b9925f87cab4eb404d533ce6473151f04fbcca91c4ed2550a5f84aaad22358ff4cc4ab449f3cce93555a67)
(b 94
(k 0x1229515a469766aa3e0e29f5f93c3295a539527f97a572c42fd3e35879a54e93fcc73550a328b1264c1194bb2f4e956952176e13fc5dba4d52f4ad2252267)
(k 0x19de2eb31409e7d738ce1c69919ce9314bd5497e792e46b))))))),
⟨(b 179
(b 202
(b 124
(k 0x4ad04ad08d9fd2a4fb5cc332c15d0a6f96a5693e2b51291)
(b 196
(k 0x97a44a135ca72b40e72f4893e65a0c33d226fa726b9dc5188937d1b48844ab4df139979be8da554267)
(k 0x474952b4a929c22522638fe3898656a94488ee14a9f33435e3a3ba54c733ce411da0a454a5699650848ce4a11231b27cdf33aab2d)))
(b 195
(k 0x9c94f3d091629ae56ac2aad1453bf4eb0db56c939e8a56b972aa9fa0678b94a955e94f1b02d5a3474a93e5389f2547529e731f)
(k 0x4642167e97c6c10a919cc7d17097c7d2d2f4a7a2a6282c0c629fa14ad18fa0a8c9d6cf)))
(b 182
(k 0x3394a5cb2c14b2d658419163fb2d72548ef29314a307d4b9229c89f2a50629c95245213b87758414b2d2dd251946ca9628a552493090a54af52cb5facf)
(b 155
(b 178
(k 0x2b4475ba5188f9fd5a65cac8d19e5391a7493e6e94665c6c1fe3623729468214d27d5192608734a5657ab59f21)
(k 0x28b130a352a263f94e4699f31098946a55a67a4e5aebc97a6d9725763e89c6c4863e6d972509ba10f5d53898a24db4e4b537cb929d3f29))
(b 158
(k 0x11328c33848692a56dca4cf052ca4fa5191a3493e4494f0711f989298aa2e2928745ca54c41e6955cca412aab5b9e71f9092303)
(b 146
(k 0x47ceea5544932a52d099a1c914663e7998a75a2a888a715d1f5a41dd2a4b92243cb427cee3194e20ca743ce5fb2127a659269fa2257a568a8974e4833144fd2e65906378fea513953a5665a4dfb1b)
(k 0xb981a548d3a4fb2d441c8d8f8395f6953393e79a831b)))))),
(b 176
(k 0x4baa4a326c26db24f84db65fe74a428730c778ee90a6a09f7bcccf686a365994945d394d4f74850d2fd0efd0a33187bd84fd44d524d857d24ef19c838daf4c123a156ed28c9f4758613576c35c2d7)
(b 179
(b 192
(k 0xdd5452b31cc32f46397aaf0ce5ea06ef091639da4d94e5fbdc2fd9a4f9bad7)
(k 0x8929e3b613c4b93acb53b53146c5e9ae62c3433a62ef44c31c6789a427e84ec4d1b434bd4d93e1d72b4849f46cfd4355e3f5df39))
(b 170
(k 0x5b31d2443cd52b2a53112b524c69a8cf17096138838d8c6549ee2a3192bd0d46e2ec5057c3d11b082d5c36186a364ba56223194348ca66f72be2eb92c2a4a364ad5146d378b92b2bcf745e6afd)
(b 167
(k 0xbd91c1cf74a5194d463a06a193d2f4673062269a42233457b95e6bc4c619823b976408b95145ccd52933d690ab709733946cc1889ee0876ca9c9b0974dae6a224261d44c146daf0d)
(b 155
(b 186
(k 0xbd8dabc7729c634c56d3dc5262275a524dd44c1)
(b 178
(k 0x2a319575334d49f088a7c9ba5a3244a67213a417b214cd7628d3e439d3390e99097a69a2e99a6a545494a4a49debd20d3f1b)
(k 0x454fb2667d97b174e53548d1b43d03074c6cf35794e2431b4c50f7784c65290a72fb88829e53317ba5713)))
(k 0x4447ba564493e57c4cef0a72e50d8a93e5788ca9c9f90bf43dcc74ae2627a7b4e4f72f4e127c176e14fc6dfad3))))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x2000040040180000000000000000000000000000000, 0x40000000000000000000000000000200001a0040000000000000000000000000000000) :=
(b 151
(b 176
(b 112
worker1.1.2.2.2.2
(b 94
worker3.2.1.1.2
worker3.1.2.2.2))
(b 184
(b 182
worker0.2.1.2.2
worker3.1.1.1.2)
(b 180
worker0.1.2.2.2.1
(b 168
worker3.2.2.2.2.1
(b 196
worker1.1.2.1.2
worker0.2.1.1.2)))))
(b 96
(b 196
(b 179
worker2.2.2.2.2.2
(b 155
worker2.2.2.1.1
worker1.1.2.2.1))
(b 164
worker2.1.2.2.2
(b 156
worker3.2.2.2.2.2
(b 176
worker1.2.1.1.2
(b 184
worker2.1.1.2.1
worker1.2.1.2.1)))))
(b 184
(b 101
(b 147
worker0.2.2.1.1
worker3.1.1.2.2)
(b 141
(b 179
worker1.2.2.1.1
worker0.1.2.1.2)
(b 111
worker2.2.1.2.1
(b 121
worker3.2.1.2.1
(b 146
worker2.1.1.2.2
(b 136
worker3.2.2.1.2
worker2.1.2.1.1))))))
(b 195
(b 101
worker0.1.2.1.1
(b 141
worker3.1.2.1.1
(b 121
worker0.2.2.1.2
(b 111
worker2.2.2.2.1
(b 91
worker3.2.2.1.1
worker1.1.1.2.1)))))
(b 206
(b 74
worker0.1.2.2.2.2
(b 52
worker3.1.2.2.1
(b 41
(b 100
worker1.2.2.2.2.2
(b 124
worker0.2.2.2.2.2
worker2.1.1.1.1))
(b 63
(b 179
worker1.2.2.2.1
worker3.1.2.1.2)
(b 30
(b 76
worker2.2.2.1.2
worker2.1.2.2.1)
(b 100
worker1.2.2.1.2
(b 76
worker2.2.1.1.1
(b 112
worker2.2.1.2.2
worker1.1.1.1.1))))))))
(b 74
(b 196
(b 179
worker1.2.2.2.2.1
worker1.1.1.2.2)
(b 176
worker0.1.2.2.1
worker3.1.1.1.1))
(b 217
(b 63
worker1.1.1.1.2
(b 41
(b 101
worker0.2.2.2.2.1
worker1.1.2.1.1)
(b 52
worker0.1.1.2.2
(b 89
worker1.2.1.2.2
(b 101
worker2.2.2.2.2.1
worker2.1.2.1.2)))))
(b 63
(b 228
(b 179
worker3.2.1.2.2
(b 185
worker0.2.2.2.1
worker0.1.1.2.1))
(b 239
(b 196
worker2.2.1.1.2
worker2.1.1.1.2)
(b 179
worker0.2.1.1.1
worker3.1.1.2.1)))
(b 228
(b 52
(b 196
worker0.2.1.2.1
worker1.1.2.2.2.1)
(b 112
worker3.2.1.1.1
(b 119
worker3.2.2.2.1
worker0.1.1.1.2)))
(b 196
worker1.2.1.1.1
worker0.1.1.1.1))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closed0

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2.result
