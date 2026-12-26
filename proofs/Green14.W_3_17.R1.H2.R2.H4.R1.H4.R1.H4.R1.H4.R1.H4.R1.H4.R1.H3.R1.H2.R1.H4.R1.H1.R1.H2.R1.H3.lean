import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3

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

private def cellTable : Nat := 0x10a83c0e00ff7f3f5f8fb7d3e5eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56aad54a95429d4ca55228d44a15027d3c9d4e26d34994c25d2a9449a49208f472210e864220d04813f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b349a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1e0e870361a0c8602e160a8502611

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
private theorem worker0 : ((((ClosedState 279 (0x40004100002000000000000000000000000000, 0xabffa2aa000000000000000000000000000000) ∧
ClosedState 279 (0x10060004100080000000000000000000000000000, 0x8248bffa282000000000000000000000000000000)) ∧
(ClosedState 279 (0x40220180000008000000000000000000000000, 0x20000211c0000042000000000000000000000000000) ∧
ClosedState 279 (0x60004100200000000000000000000000000000, 0x8bffa69a080000000000000000000000000000))) ∧
((ClosedState 279 (0x40004120000000000000000000000000000000, 0xa8abffa282000000000000000000000000000000) ∧
ClosedState 279 (0x40220180002000000000000000000000000000, 0x1c0000050204001000000000000000000000)) ∧
(ClosedState 279 (0x2060004100080000000000000000000000000000, 0x8bffa282000000000000000000000000000000) ∧
ClosedState 279 (0xc0220100000000000000000000000000000000, 0x8021000001c4280042000000000000000000000000000)))) ∧
(((ClosedState 279 (0x1000c0220100010000000000000000000000000000, 0x1c0280002090000000000000000000000000) ∧
ClosedState 279 (0x60004100080000000000000000000000000000, 0x9248bffa282000000000000000000000000000000)) ∧
(ClosedState 279 (0x2000040220180000000000000000000000000000000, 0x1000211c0000042008001000000000000000000000) ∧
ClosedState 279 (0x8040004120000080000000000000000000000000, 0x20abffa282080000000000000000000000000000))) ∧
((ClosedState 279 (0x22040004108002000000000000000000000000000, 0xabffa2a2000000000000000000000000000000) ∧
ClosedState 279 (0x60004110200000000000000000000000000000, 0x8bffa68a080000000000000000000000000000)) ∧
(ClosedState 279 (0x240004508000000000000000000000000000000, 0x20abffa2a2000000000000000000000000000000) ∧
(ClosedState 279 (0x40220580040000000000000000000000000000, 0x4004000101d0000000000000000000000000000000000) ∧
ClosedState 279 (0x40004108000000000000000000000000000000, 0x22abffa2a2000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 163
(b 117
(b 95
(b 111
(k 0x1b634d5c9c8d2bb27c813c42ec61bea6a51d3149df74d41c565614753918df737)
(k 0x9930cc34d2740c2bbb4a42ed445390d7a68d22191249a329c9b62e2a6c555927a3b8da34bed0b1e587572ae55c98c6511ada7a8393dbfa4e32afb41e6f1d))
(b 70
(b 111
(k 0x4f5f693c8c48e9b154c41de6a09da6d650730d3d7da5b3742d11)
(k 0x12d9ba9688a47574c52109aa74c332df688b5c1bf379aa6288a42ed2fe131af8bc7727b11ad91229b3155d274466f1d25a44a2a12755df7354b66e8da4309))
(b 80
(k 0x4252a50984b93f4a94448908a9848e84a4c9927c298ae45a220f4f6138c615d3e2d8ce37cdc8f1b691a229c9327689b83d267e8274f7373f41852a934645b444635c9ae77)
(b 120
(k 0x1d4b123cc311e849ae9941cb32a49f02e66e8ad35f66da0e1034d84a5483a2289)
(k 0x4dcb94248f1395ca84ed30c1858620a12992ae26e938ead626f0784a5438916448c634d1e8c84dce30923cf64e49babe88955193f4ee9d)))))
(b 96
(b 130
(k 0x11d49d092e65a9a9da9eaa44b6730b0529dcae8c8f63492a3a936f70b99c92d849fa4d8fe76c5501)
(b 124
(k 0x409f7152a69a8eada9c9dab91579ac2d112c501)
(b 154
(k 0x47424f37b9a92c0a028aa1698abf33061cc69a8ba6acb13149e9a9cab285ae51109e3b97a4da7a45e161af378092b4f45667a87cdcf148e2b57)
(k 0xed3dc991572949976a228ecd4409964d9be30d349c91b4b5be908aa5c8c24d812d91d34fab98aa2258a02f1))))
(b 124
(k 0x116a51274a912308aa5984b516a52cc9585848d0638912a514d91a6e3ea72958aae4539151dcf75c9263f88285aa501)
(b 152
(k 0xdb474932cccb424df534295526593688bb450b5c4b47d205524d92a102774549b5299659942b9)
(b 89
(k 0x132c3aba2c84a0276acc80a3a849dacb08993a3a3ba226faa426d3798a922cd2d5264e88aaeb9)
(b 108
k0
(k 0x426628394aa930c99053cb4a513552bb4df24c7f548d24d8ed525968889b32c8589a93d0baba4e88996a54c47f285ae123abc550b0aba95f693aca2ed4d96cdc1478abecbba6a1676a6cfd4457281)))))))
(b 157
(b 171
(b 124
(k 0xd28a8a681912953b4b329c4ad12a90a69a5598d9b68a90276a2e819f69d)
(b 160
(k 0x9ed9d535050351c1533d49bdc2255e998a120682619266d8565527325cc52be7b1f116254a148d8a5289ea055349)
(b 196
(b 96
(k 0xf712d3d55c37455674ac1f757184f66d926314d22a65313c6916d029b0c536eb695abc46d3252aae789b681c8c26692256a54c6360f72b55d337d89e9ddb773)
(k 0x2a408152d264a54a367325ccb40d1526caf09b48e9298a0635d1b40ee657a8e8f4ac40952f715324ce6258ada4d364942f06992d9d7336d039195ec5))
(b 169
(k 0x13adb7badb314943b4529f75792d04102a52aefb5ae4a7bab28bd2431a92c8d11554c5aba561bf512cdee0e75b254b35bd2b59e9335)
(k 0x27636f103acc6a69594a78a8edb494bb3ec92a3e5d98a6d953410f262a228da567b89d315af2bd873deb62c7af61e3f35)))))
(b 179
(b 176
(k 0x8cafe539cc29e367d81adf66924ea2ac7195369249a7507021a646b348ea8c9768389b1cd3751d4d46526c5)
(k 0x326af37c484c2b3b26499f6c50a58dac278a0e2929d4d531205033dd07a6b5c34a32b9a6e29b6b4d5191ad8a44521455ee0d69d25c8929da6ed))
(b 175
(b 91
(k 0x32c789328398659840cc50346d49a6b5c4d53a7ba32ed07da759659952458264d3574658b5ad8a5ec7b132caa9a6962cadc1cadc64e725)
(b 211
(k 0x28a99a751f3dc7b09d52916b134c5158a7ba4a8323214a7b4653a3a8aba95da236a55351740d416b9a673)
(b 201
(k 0x14ad711614a430cb8ca9c8914d4593a59bb437e3235a9ad7399875b27c535da3994e618464e6a53c49f6bac4d3)
(k 0x1492e28cc949f41c8315b929eea0a8a8f8b156d45125ada069bd3486d70f7adbb4d30a6c653a45a3e8381e66665a956226aed232bf9632541c526b6bdd34e67b9a6a7))))
(k 0x13713a41d5d1f1cc2aeb5b166e929027ba3e337254dd6b47ce69334c15f194de9a03babe9b195ad37455ae888499a47360d4d41c3494e499f79b40d6b929a733))))
(b 160
(b 171
(b 152
(k 0x14f61548eadb2e4bb294d70b0cd53d525726f8499354d549ae8126aada8e9ea56548629d692a1)
(b 177
(k 0x1471764ca5b5f2a4ac84cd05350898fd66be6da8e4b12bb6a5aada0636d4b504a18fd4c5b66a9ba7b23)
(k 0xeea93ec691047d2e46b2462a92e9ba24d70cb4c82aa4d523592a4b9ae8104cc7ca539af27d942478102736ba8495564c36289929ca11d49530d5329692df)))
(b 179
(k 0xacb142b72d989197ba6e7dae41bea15658a285ee8594ad705c8e640c2e5a8c962b1a4e2850b35cc3225931d5191acb962c9414b8f98b27a9a4a9686dd4cbd7ba6309)
(b 175
(k 0x8fa844c58a7b95e4dcf75ca925494f4d039a4d4254850a62c52a4cb408e27d88b314812eccb2a61725135629ee4f95212d92cc492b15269b8accb4d732d6534e9709)
(k 0x2a4df8ca4f5b52c9326249c250b2c447ed285a9325))))
(b 154
(b 171
(b 117
(b 169
(k 0x2570f2d725123aba829592731)
(b 205
(b 92
(k 0x634d3598fcd51551cf15756d55424e9a3dcc5234e42e4a62581e5969312c9e3785366a9330c9d45c664b9e337)
(k 0x1768930caf262a1075398a6348731846961a645263e989beb1ada1970f4c469154df9ba4a0e717495318aa4c9b8d243d4d0ccf198a4e4e53137d0f504f1282aba6e33cd6b29d))
(k 0x27489accd4f1272d349d7726a62d599ba7257a4a9388a95f2b495270c6c6eb240b02b69be6364f37b5a634d)))
(b 132
(k 0xee9347d7c9bd35154643c8f6a38a126495206be4c63291d249a8ae409424a8fe3dc7c2fa87cc5394dcf1034af6aea4ab735456be43d5752632a38a3c6d3113551e3757a6a469d)
(b 167
(k 0x4dd730f6544dd5734d2a2c8ee04e9cd4bd7dac9b409634d13749549255022af174c4f143d254e845d73376990f5454936d4b2ed33564f14c4a0c963f5f)
(k 0x1192323dac6b9ae4b12754d04ec5d2a69a8e8c89bb4cb1a6a4b27))))
(b 175
(b 161
(k 0x16d02258a7b37c256569fababe8fa4f35454a5a1647a3e29731629772534c2e62a57cf1255734e91e2558a12a4eae5a745)
(b 176
(k 0x11b15740a3e579965898a4f809e6d629a4bb2052657c3d93a812ec9f5cc540d2b93991e4e986095ae4d349171409164fd5d4b0b0526b6a593b578a8659e2813168b19)
(k 0x3151714595834d251947c9e9731549c46532c5b58a4c2d3547c9f4ad19316aed734c98838b4d35858b5a957124cc335c9f8a862a628ad163339)))
(b 167
(b 211
(b 75
(k 0x142c5081509268f95e69ae499089a4a3e4b9264f51f4653262b5c1d56647d4a314df4e532c315f55d191fdae5c9714664a69a1211620ae4991bec32be9a9d)
(k 0x23e932e5274cc495263fa1224b4712d3d1ed3a69d2c65a1240a3e18b2b03aa5cd2936ba7269815d86a690269a4d7337106af))
(b 205
(k 0x1ce635b4dcd752c13a8fded3149d5c29b3149c24b1039a9502599765885fd32a3976936294b5053d4c54555c7f3c4bfac53b25)
(k 0x24a9b25629b3749b14ab8c61733749a742e66e57b4ca28abb154b4ce9a98acaa0a9293a3e15739cad4b47e7255c7324d9b2af4b2c51f2be4b19)))
(b 179
(b 169
(k 0x18b31a6a166fa3ec324e06f4d629768fae4bd14d2f549295be9390f62b5c49e9325)
(k 0x29285d151f1578da3edf2bc952ed2710b5cb4c9ba1285a7aa292a5ca3e8bb14ab89b5cd574ea1242da61a4af2249552c8baae92a6d8b47))
(k 0x24aa3ad70f55d4909bb7ed692c6c24ed7afa16bbc7d1109cb7e1e56e628da4e5ca8b19)))))
(b 148
(b 167
(b 176
(k 0x102af9cc2e2732e589918fe47ebe55e32a3a8462a5a4b54755d3b1b0499cd32119409cd422323a912815286128457cee52936812c53b49)
(b 171
(k 0xc528ea095244b4c23ea14b531a0a8e8dd7c9e9a690a6215f98a42c50818dab26dd5d3a173674ad5313a54b6e5b4d)
(b 161
(k 0x9314b6293b3134d3f4cd2b5154109da081cef36b2769aac9732d)
(k 0x40dde5abb254af36c2865a40aa410367254891643e2a4814c493254c21472bb6d1b4c4ee9d0d31e52a3e8b2289124c8e212a49b1497276ae8fb0c50a922be91a3331abad6d7))))
(b 132
(b 171
(k 0x46c1e65a5eca9d5d374253a47d351147c0ac9cc663cc6d3b5f24a9c98b19)
(k 0x2c6af2316b29ca592c6c932922af1f0e72b6ba962045385254e814e9ccb120c8f25c7f2be4a49c644d6469ba628fa5a102bd9598b09))
(b 182
(b 171
(k 0x3152309dadaa65dd34b14b43b91e04bb1afa92aa53a96d7c2049e4a8fe4b9ae5796254d572c53a1535b5b53955d2562c651f)
(k 0x256b94951f4242129d55d255495e6bc8cb131458839b5cc514d62ae6464b49d55e5719))
(k 0x11f0935492a3a98604b298eefd25b1b2ce3bcdd3d4ec74d7424a69629193a629fa0fd62c8cd754d4b2732b4ce3224a733161345))))
(b 130
(b 175
(b 111
(b 196
(k 0x1038d3ba94a1314294791e84aa289226cc2bb26a1e94a1a88a3eaa43f6ce988ee8ba0618c8b14c732a43c8c67724d318a81dcae278960ef5b31d9dee9d)
(b 124
(k 0x3bb0c8129c8927caf23c93047913393c90241aa44565a9c935859151dd193f511a2a2e9d)
(k 0x284275713dabf3d1a51927d4511998a8a85841955395149d7ba9418a4e93f45aba92aeaca9eb0c1e576408455c5195493e08aa0eb3195c49f5283cc6551184695957127d3b2d)))
(b 117
(k 0x13a49a54d39aa2efd40d2d4dd3116d535155752a7b8612246b968aa9b8eb091591ce5a1959592698d5d6b4dcfda2a7a8e873095b3a62a28f44852a7906b4aa8a612b298a8a49a769ac3)
(k 0x8b534ed3dc4ac247bc749f1578aa1240a4e768e68e84767a9d27c93255eecb2ec4aa5a25b154c55724cfd5151145d3d7681865ba9444a5535678484b6631945d3d08cd266a1de9a69bde3aa9)))
(b 171
(k 0x552953a7725a25b7313196a9273549964ac9c1dc83549424d92a4b8ad9dd3549c2a4ef2d40d174ebdc5275e9884ba6cf74d489b3a1e8187e9ad0f4c44ea9a87a6288d6ceec5)
(b 146
(k 0x29a62c9c136c596afe8b97609b4ecb4a57bcac09badae56b2bc7f52e5b15)
(k 0xe72b04eabe9a3992e5ad4b3f52147d3162b0c5f56ba6899a727325a2849b274e657aaf5b8a885a628ace4274bb2a4e61027318d517ba4e2a69b62d35119584ad8a93d35fab9))))
(b 175
(b 111
(b 162
(k 0x2958745525351856112d3481a68a9a9dc815c53a5d966ed0734e92a27495294f218c511dc612ecfb39)
(b 167
(k 0x12b1b081969eeed12dac85e30a9240840d251b4e9db4d424274e61e5262950739)
(k 0x46d3911ba6a721e4b32a495acb14ed27c1168914e3a3182048fb3aa4e64f830a55064dcfd3b4ef271395492aaca9276876a9502f7)))
(k 0x11b61ab23ea721c57d5655e85a54ed096c2c7176acc9f2248114584aae8d92639a7213f4576a3a40a74a70a72248120c6b39812d13278e8eea9))
(k 0x8aa051b051adbf48da2aa4cac13b1555e361c6b2c342c28a735c8bea6aac976b995962a5ce4ad90258976859ee4b49325e2aed0a6819122934d4d64e4d5ef1d)))))))),
(b 167
(b 111
(b 193
(b 82
(b 179
(k 0x1da92a5c6b98a859755d0d79ea928927c296976b98b4d)
(k 0x3b4d727d4d31425e1217a4e628ae29a509ae76ad49e262d1092859aeb52f82545ab51c53f9325e085abdb64a4f5ae58c9135dfe092872d49135e9abf))
(b 117
(k 0x9527d4109f88a165d2969302a9d47950912aca16b5)
(k 0x10b2f89e5d0a521475859424888eb1912a69dcb5050a5cba42a9a5292624d6a84a544152652aec889a684956b7a9210b489d479294715b96a9f)))
(b 97
(k 0x14b04938a965b922c3204314eab523ea9a4e84a9e91a871126c1d622ac9762472d3156b1d49152c8e408a9c44b512b234a4812ed598f95624a23d2d3d526576f)
(b 105
(k 0xf750922632ac1f96a91a2247ca5146ee8b1637690e49911529562a2b512d95984914442532d30b0cff2e855b0cb1a5ad147c85c44a295061318612147961926bb)
(b 169
(k 0x2ed86a5a5d635bc1769796a62a0cad1f040cb52e499426ba16d111f3b9420936335d1f25d0b49d574098ab5)
(b 161
(k 0x1594ba225dddcc548c4452261a1d2f12d7ba96628c54b49755d02b5)
(k 0x25a5aa5d2f5ac25d6b2b58cbb90ed147cab01747f6b4bb2eb784bdad5350622558206a6ac94a972ac875065629a3f618bb9d48748d6b27))))))
(b 126
(b 97
(k 0xb59cd3b51c8525cf72dd2d07fc7d4616ec32052e659ef4b16a969868f91a38c9c52c8d26cea1076347d477fb14a3b3a9eb02040e66a252cc5299d9ee14798bfd41169a1cf63f11)
(b 105
(k 0x47c96a0aab8a28b08d91b14f70c55a8ca889a252a644ba22bb)
(b 93
(k 0x15952a2cf71946d0b4c52845665a369ee99098a855942c8d26d8a12746682a17b94a7525a8f817d6a2f344714c8a142d4b47cbf3a87fc7ca597e7528c6529aa5a3a0452936629ee8fa5a4a586bb)
(b 117
(k 0x1470ea1a2a39d46f48d064c9164987fcc4932050b46a84bb04093d0ba3a9693a6c2359620418506519d47350820cc239917574c926b5)
(k 0x14750a2c6f24cbb13b8489599681234c32ed115ea8ca501ccd688a848d26c9349d02296938ea815187fc9d090814cd5d16b5)))))
(b 116
(b 105
(b 92
(k 0x13d525574ed2d21c771bc378b276a224b8a28593d4a5493092224b4c3887a24865cbcc2ab2b26da9aa48c29494624a8273)
(k 0x891248d2b2911cc2c8e2449220b33f4b491aca2c2ac92a78c23c96a5292210b594a52d295170b0923092e458a4924654494abb))
(k 0x22c9f4241c50b4bb44b52ec9107724d09459094a86f2f5760ee84a45692123792697a14cb2ad3ea3))
(b 156
(b 117
(b 173
(k 0x4c41be2e988ee57a771115ed10b2a255e5a542db098d1eaeb51696d96a93)
(k 0xaca24af0ee992d4b716a3b96e5592681123a8a769e911344b52654198a844fea69da46958952bc9924e7a213255a517a3848e7a96a24cb0615aa64b7282a8a5aa6a871a45))
(b 105
(k 0x234a9ad691a83110e435b44932d425b77449064f8ee8f94247d2d1cc934152adb)
(b 99
(k 0x24c7749d09254a14bc2d4ea468ee6d90a49a7cb1912b38d64983bc448524d3e296934fc855e835ad44f938a5ad5474461281)
(k 0x8127cab2d49706b9f92ea104c63e49286225696e4d956829265a846ab4812dc9b36cab24cb545afc4a84acc42624fa3a325ea1281a8895126a12dcbf2165a06b50ad49521cbd2dcdad1))))
(b 146
(b 105
(k 0xc6a641973147d114a6a647e823451f97a54b524c28d1248956a5037a2d238896a254c297926d317f4ab1a4c94a6892f2d)
(b 117
(k 0xdb03aa84bb2aea6223533789f5724ca9a229f262a5c2498a5a4da5719030d4d76989268ba122d3314a5415b4934aa9b47)
(k 0x22282a1cbd2d54d2942ad7ea697652a5cd34b484a7eb187759c4ac24bd88a0aa30995a94285896a84771bcbd24d0228e9755d534bc6f24d2ad1)))
(b 161
(b 76
(k 0x254e65b956bf15665a96971297ba6292a9a48a969fb4452e565aadec6a4e15d94cee22a324a2cb315044551d17c6850a0d2b3444c52f47564dba5a52c5)
(k 0x2aeaf25c9112d95a8c55e8e6db1442a9a9695a5092a26485b494ad106dcb55e6592ea5a7ea385364f2b5192b51d69234db4a58a18b294962289))
(k 0x14da5a5a5da7e97215051b64f95e62da4488da859765784c93cdb2ecb52bd8b57)))))))
(b 175
(b 117
(b 156
(k 0xb096b3d485531954b542286a25fb122eedb58c9b445474aed290cec4aea6c1a3eb48bbd8ea22c2b4a84bfa3cc440a8e4daa649889204995a81bcb24c902255273d425b759)
(b 161
(k 0x5ad45110b5448f649d2c126a7bb9023d95e12a755a96ca88b59daa629ab593a9e9a896acab54669683177a7ab2a689329db61537bd2e576f0b596ad2b7a42b08a6cc525a5d1cab)
(k 0xeaa1624392ec95224185369309e4793e8116f8ca8e93d342225ca8e75b6aba969120c28f25b1927c8cae54749c944c55d4acea1269b4ad119e96a04da06dea39d559a6a062f2a14a4815665ad7)))
(b 152
(k 0x93b2d210da26aa54c5295752d5354751c2452e6a96851d2c9b49c52c44afa1ac6179a5c0d2b9796a49d035bcb5a6ae43136342893a6c8d444994bcb55667a578a3afd2b585592d65ad7)
(b 112
(k 0x1db05127539165293ed748429d0950e22938a7534ed425029094a18685185214992149e5ea30db928511852f61a126b9da53d3b88abc23d056252fa7aa6b194a4be4e8892d4454f4ad02b9)
(b 177
(k 0x10ac3224bf32d4d4bca716da6ab257a124b662ff159969225b95616b4d51d02b91175ba7a5b4ff96b5c34d2d848a1b4d4d51cab41572147294f54d16d6dab32d6189ec142b33d6d96b2d45dfe95)
(k 0x3fc4b52a5096e48946b936caf0a342676539728fa926996f51d3b50d4b7f8ff5b5515f5651b53d215af11)))))
(b 159
(b 177
(b 126
(k 0x51235115c50b4a5594ac5aedaa6ab295a5a81046ddc9b62a64c32941034dbba169494a61a5ebb050cf616b0ab25daaa4caa29494a6190b4bcff969315669b47)
(k 0xcb494a12bcbb2944c6ee131bb902a1564892bca762a5eff2164290e38a5652a222576b06385902a6d1cab2952f50818686a6a6d7657ae42ac4be52952448b2955e4bd76a3a9ac3))
(b 162
(b 181
(k 0x61ca5632569e98757176bd36c09eb94b6ef4712b4a52a969564a4cb619b6a7976af)
(b 176
(k 0x1638fa76af2f4618c39db1e959b7570bb4794a5c95e6d89da3d432f58777)
(k 0x15376b448f2f55716955d2dd1a62aad1cdb051d36d7ab851da2d725c85224bd2bcbb97aa3b0ca7a1ca46197276a7a9d827bb4a530c8525a5e94e52b5e8f2b)))
(b 152
(k 0x12f57ae42b31f4ad2f9eb5d4d)
(b 117
(k 0x50d3b29c8f2a69fa22a7a56af0142db92a3e8636d1f485264da2295ddcb9037bb49398a5a95a52053bb4de90cc5432e63f47)
(k 0x15eed4bca751ca3ae429622d717e90a5e57ced59147909ae9792d1476f2e64b4f)))))
(b 179
(b 117
(b 111
(b 82
(k 0x26cb52fa13530b7254b655a7c1d53e4aa12ac8c65db061832fc9c9f4b84fc9e3f770975d926849ae50a9b1911949c3e1579acc50b27c9e2854d45cb718495424bf47)
(k 0x15a7924cbb2254132cb517624cc2858ba9514f8baa6a0926910630aa7f92a832e9123c9761ee9754d4127d0b25423a4c93aee84a32a3ad4eaa1))
(b 161
(k 0x5ad5d4b13f52f06aca2d27127bba76aca834328e31a4eab2ae0973ac9e2e5581d64eab1317fadaac9965b576dea3888c5e9753)
(b 126
(b 199
(k 0x12e5f2dc4b90645926a106b50abc0b76f51dfe8892e9f)
(k 0x7fa840ea895f898bfc8b535425b8f65d0e426cbe35a4e17a3205b4dbfd3e53a0442c9fa391657a32931025091a55d472fd193a89322d32b5))
(b 156
(k 0x51c1aeee5a68ea15051909522eeeaf5346da2e40835ddd531034d156a3ad74150c9c49d53c795eaba3e9d8234d69f22c9924caf29c7bbb850c5d1f2ae8f31)
(k 0x29a7516f4faa68c885cb54da3a7a930afb5a7622ecb22249916af25eee09396dbd118c835a846f505532d4186d293a3826cbe1acde55a84bb2bc9897657d4c2626b50a2e4c91657ad6aeed)))))
(b 152
(b 126
(k 0x4d92f7f54c9f2bd3d28c424eb110a6cb6320eaa12153e57ae48b0819696b9eaa6aa8bcd6d69a6a6b27)
(k 0x58d570d19095e5364e45a22a9c245064e0632eddd5e40926aba322c7194c4af4f55d97851d05594d4accb5298488149dbd5f4b74249f28e9ab9))
(b 162
(b 111
(b 97
(k 0x2ad2965d3d5252d296a4a86aaa4eacc7c92a4f47)
(b 82
(k 0xed279134767c6353d6326296a3ea4a8f194445865a9e93d92aab27)
(k 0xababc870d3578a252ddc1252f9752e5ad1c7528e8fa5e5582150e5ae4c93446ae0c28f957631cd274455e9524e5595e4bda6bb)))
(b 126
(k 0x5bc4f6224b9434590b1f55c284ba0e69f5296b2d1164bab29690ab714aaba7e88946b189722ca726ca59392d5e828a947526d3e81)
(k 0xb4a7f2567d6b49d1155ccb2bc2957649a5e65835977570e7430d3a1a2cab99645aad5e68b0c509a24094a499a655976518a4a552d1574452a52b4cbb16f4aaad5eed)))
(b 112
(b 111
(k 0x44b4c17d022495e4fa3f6323ea31368fb5c448f2328c210f2751d032d)
(k 0x2f51127ca708996855e9e8147d2d103276b956970a9ced0958cca6b9da0f2c33b5a60b73b55abc499868894e76a12204a730e4ea3))
(b 177
(b 92
(k 0xac956a6abc27cb64ed464d9165a9965587357bfc45e865194154d57092629aa82a6ab222ed3564814891f518a6d64a11865ab9)
(k 0xa1abca714db188ba3f9b4c68645caf4c6a6ff14d55a7696c2410b2d5fad2ac87fceca52152d1699ed3502d712d2e94a69a3e536b228ebf5654d2ad02b9))
(k 0x13fa4a5b43047ed711464d69794f632ad53091284c63a9024d91f5bd6e141206d69adbe22b9))))))
(b 187
(k 0x29cd724d1930caf151949aea5ac696a1690a3ef7098a3e8f7692623ea124d217fa7ea687fc651f4952d6b9834952d464ab035e0d16a1ca612c5)
(b 117
(k 0x6f98c45772bd251ff19135479475dd654466296ab309)
(k 0x24d2b772f4af4444f58c4b82870e4f58c9547963579965ecbc58d355cc642bc31a6a8fc657245a5a94a428884892b214a55122d114b612f7)))))))⟩,
⟨(b 179
(b 112
(b 167
(k 0x356b9bd52f4a46512e378a1438fe2fcec1bcfa2f9424b94e578cf534a14a4a75250f130229bcaf2da967a8f5564911d4e51459dca50e338feb7)
(k 0x96a7a390e8160cb74be2ef507bc86529a99f09097195724d52f4ed6e7bc4426e7b8884b4ec7b1e5292847536e427a840a22672848523c6f17d7313))
(b 110
(b 142
(b 165
(k 0x5346f0dea1115688df1742452e629a9724f9aa78a1289848a1c6f27cd51d69a5b)
(b 161
(k 0x4d512b3ae485494870b9b7a4a3fcf457ede3f90f15085d1e4aa2a9a9ea2a24c5b18f2da8e5f21eb6d5)
(k 0xada4ca105f5ca3b133dd3146c5cab692a5e2e59e6ec5c439174a4a5b4821cce935482f9d424eba6f2257217cb3adea5a1d3f061af8afc9e9a6e9bd0b15)))
(b 178
(b 131
(k 0x242889229927c5ca2243a04ff2947f)
(b 167
(k 0x2be3b14c60c76d505f524b689a7237dbce509fb788a408fe7a888a7250dbd0f3b)
(k 0x49c4cf52e51b3fc979728ec5ca10d3ced3753e2eb4a6244a4a0b69f21d5e50c4457642133212e4d54eeb64f86ae064b09)))
(b 166
(b 97
(k 0x32d34b9485153fd110ca7f93a3fa8eaf)
(k 0x242933fd472140813fa167a6ab36c1a8e7529421e2acda5a5cb0a478ce28e75204876a9144990e84a225c9113794a0df1156d6f564eb3b09fcf50ab4a2e1bd72f5))
(b 148
(k 0x29697a7e7fbd4292aca14a19d821ea6234ed6b988cb94cd3b1e9f93e37a5fab0752d9ea50d7424e5f4990aac9c69b15074a7d5e9d8de50c4429acf8a9726a922a3a169aab222a6f16d3f09)
(k 0x22b17295475643a94a1d49f2962e8e9333513e9aa2e8487142511088ade5f57e2a9a9be76a3915037a05729ea4a9795f5be2b17475eae5)))))
(b 111
(b 161
(k 0xdd18f2fabe9aa8e6ab9ca513e968dea391e2226f3545f27d479d8949f46727d476ebc433aa69d81e1427d37a524f8e317cd52868f13)
(b 168
(k 0x8139cdbb7cec408b59bcdb9d93e0de9d2a49527ca589abe97c45470a171a9e93a5e898be47837a0493296bef5)
(b 98
(k 0x89906973544718c7394e78a266a9ec8d56c9317c4a6be7aa264ed1388ab62f9bc8f)
(k 0x1035f1bd2f27c8d4a49da5e72a53111ab7aa5e9aa5225ee788a8e0cf78c55290cf78c4547a6837a06b6852944b8be478de9b9aa93))))
(b 116
(b 161
(k 0x1c421e429ea2a6ab9ca50916ea1650bc432891485877ba7a92a2a1224fd7c37a42874f5ba6aca52d)
(b 168
(k 0x5249d90adb4b4a523c4eccae53dc29622479ef29)
(k 0xf144984e54a47d1d48aa444ee228ab6c27d3a7b9ba9922a9d9ea10f3b51d113ddce3de52850f14391a7b9ca7aa521bd2925cf142c7f6ea5a8791ea1)))
(k 0x14a25c4cf11137493a9f244446767b89f8991e43ac4d508519676445ee7fa5a27cf526a4b92642a1e84b9d9e4549d10940a2f3b4b5aab3)))))
(b 174
(b 112
(b 167
(k 0x5954d2ad4152542acbc448a72a4a1230d652dc5dce72d50ca45de9a4a54d4ec75276a6a1e4a8ea2addd4313)
(b 171
(k 0x2073b23cf71379d983a4ab606f96a451e14456586308ea914e5ee328144ea912848f061428eb595bc1c1cd2d81848db5ee9dca4cf1426782c8ec234ecb19ba22a496d7ba5313)
(b 161
(k 0x12914294a7e83d6d4f0871dd229a8ff4b6525099f43)
(b 165
(k 0x2925b9ee81c1d355948d2932925e29ab73de0ea999e6da6b4344cb6a9216d94a2f894bca9a92b9a9f752df6150e6e3c54d8199f3b)
(k 0x7bc1d274dc2e72f4b60f4305892d5092a3bcdd3923c53194db838a16452553cf78994d1cca9244b1264653dcb733e073b)))))
(b 110
(b 160
(b 76
(k 0x1434dd274bd3b474714e4244da559fe78945352da7bc4c0859bbe6daaea9a8ba4e56e1359)
(k 0x7ca1c932ac10943a45392871210aa1898e29a8b6bc4c34b6521950930d2d3a54b4fc9690b1d49eb25d189224a9328e23c9428b88a369fe51))
(b 178
(k 0x4f52d0872ca142870944a2a2ac6548b94285d28e822a84892462af10a6964ca7888a7f87fc251744c45368a2904a11b49114d8aa12593dd0a99)
(b 166
(k 0xadc9d1127b1d4fc2667e3890a43c544e63a8499e88a5e9f03a9a36d9ba4a96a9a9e89fab6f15353d8a9ff3b)
(k 0x5351d5651509ec54ea4883ac56b27fa8e22b4d3fd333b14d8d93b1d44527e229f922939fe7c84ca1c98a36ac875579374990a265433b0751c53e4288a5087146ca14cd362af1))))
(b 116
(b 161
(k 0x7bd0d1d0aba9aca969ba8e8246daf72acddacc1c991eea38a9b9c8d559226ea3a51d431cd154753329)
(b 167
(b 178
(k 0x181595569da15170879d9ba4c8452648d174635599aa1)
(k 0x124611e4892a4910bbd95422ac7321d3d02acf4fea19db9ca9a7654c264e64389d48d34489327190f3b3b8a0aac7b1ccdd2648d07b4e8ea4391a229334d1695c66e0b2871ccfe4cced42f1))
(b 171
(k 0x14d889baf114742a2250ab67cb9ce54a41d53f42a9a549b63dd4307)
(k 0xac996763c53736d174fd2710e3c912389528b9e2508916dcee0e8dbe483a623756d2769aa088bcbc5265e739226ed36860db74d35773dea628273a0e6d932a6a8436edb314a436e0e94c5e7711))))
(b 111
(b 167
(k 0x2a44e8ca3a89d9db9c2155646ca44c5226d9525341ecabc2d7d534ed42f110954a4e9b9374ed4313)
(k 0x9f1d5372347b0a21c92233ca13d9e2468eb3b20e3769a979e241d4d274f1a5aa694a265349d45c91254cf1dc4dede55a84f19dc4406f558eae7a1a26679bb09))
(k 0x7b4293a4a93f1310a4a82ca14951153ae710e4c8265073b3440f69d66a84af888474c4d107b6893246a84af8ea4e84ac4ab)))))
(b 184
(b 165
(b 112
(k 0x1130814ba863d9524692a3cae4e9264671d4b70613ba26548e6818ca7ba923c88b90a611456e5bd4940d2945d091619ba06a49633b14f6dad29cd0c45cc2338eae940c1ccf)
(b 105
(k 0x112ab16ce91aa5990a9e8ab3a4a9a3aa19953e2cd6f16ce941ca4c5ceab7)
(b 168
(k 0x5bc1d2f29a2d6b973abe83a922dae93942159ee76055f5bd0c10307689b66a9561d507236a4a7c855b99e152852ccdd194b71d495294cf14f4f884d0d3d53cde4ba05733b)
(b 161
(k 0xd511d4f943839526aadcb904fadc774f556689626a99f3b)
(b 182
(k 0x194a92746d9021b6854f53a3a91a6eae4cf1b620551595ce2868183a521132936c68a04cf9dacc2cc754bdce94855ae5074f6760a6e65663aa7ab6d2c4f8eb3b2d9d21d4d54a53d4bd0ab7)
(k 0x2369d164d53449933c328b3184fa3793a339a294adce9149739666d9561034b36d721f59e949d21aa83a5e3b2a4cf4a56e85))))))
(b 161
(b 111
(k 0x2a65283d6cdd39c5ba36af95683ab633f396acf7596534303294e4b5b8a6469762d926418f65293e3566f27d7b5cce63b837aa4751eca52ecbe0f73946daa323a349d9b0df875fc5f356533b)
(b 110
(b 160
(k 0x15dbda5a610adc771aaca2ea194394a148eab6a1a52a9)
(k 0xeae757d3b02062ee54e6762d31d4e52573a168dbe529147a1ab6a2abe54aa604739d1c85204a92ae76d50768e8cf0ae86719bab9aa650cf91bd1d549d29f))
(k 0x19ea52049d264ab3541de76449326895267acc9da722f73b50d29156a98399ebb)))
(b 171
(b 112
(k 0x9b9eed297c4d3b52d59525292261a97bd6d6d2b33740a76929520f73cd9e9206142bdd29524a95bc1ccf)
(b 110
(b 84
(k 0x63164f91bcf124cd509edde0ea6ad2ac840cf5378b9aa754a499)
(k 0x117b49d4a54bd4b4a48bc1d4d4b4739172bcf53aa5a4c9e252a9a2946f83a5210ba3abd3145c50de33f4f9cc4dd4a2b73d46c9f49a62a9))
(k 0x9ec4c59081548b66a899344811d50a57ac4970ee18383a04654ed0a549268b95e9699e4e9bab3)))
(b 177
(b 112
(k 0xf909dcddf3134a50313b3d53140d029495226ef95bc1ccf)
(k 0x5bbd5070858c2f944ce940d6e13b29bd55b5c99a9343c17349adca92cccf2c5ea7489dbe626669aaa682de6ef940d694c5293360e87a144de767489eab267a9e81a92b72e6b58e21194ab97aa5317))
(b 153
(b 187
(k 0x56d49058aed036944c5656281a6ea49434dd13a78526be9bae45a502b79ec5d2d)
(k 0x1435b972b49b66ec5d2552d1b2d6f554c12d42a061e68a4a859668da2e5791b52c8bd0d834dce95ad5356d135b82fded5b4dd732f))
(k 0x16f5492e9dc1c8327698a96b909d2ed7b2c61e8d96696a2e0b9d1ef71752d6f2f))))))
(b 151
(k 0x11504ca148945c8f39889265594dd3a508509cca596b0d1333c4b66e2748f285174b65e89ae44fe2a12523a928f3a65ea3a6e2ee734fd25898f94dd154bc173739ba969fa5e719fea3a065abb)
(b 160
(b 171
(k 0xf7429bab3234a92941c4db429ee0a2f750952c32bc14339bb9eeaeaa697ad2b0a06c0ab247840dad3711f2f2c6922eedb2865abb)
(b 167
(k 0x1c4d52852d3744c5025289354888cc52d50ae53f3440e6899887112d4c5566eb6d0a54873a6254aad42c32bc1dd49205562deada4f2f4fe260c2a156c7936ce930e5abb)
(k 0x52c56d725daf6b495225ac3a59bb2f4249283dcab206d6bbcc6966eaa6293530ab989020feab5dd2e5f1125a214bb2e4a1ad9ba263112ee9727)))
(b 166
(k 0x5a65ead9d2f9424e727d3f14d93a5e3d8b9cbd3726f4d56d3f5d93f15137455594bd769e99a6a95e7393f1d)
(b 142
(k 0xa14ecbcab494dd13da0a7e969aa524d54b4afa38b330cd523caf374a997c741433161a4a4452d4fe825cd492cc81184276e6b92a4af4b65f15)
(b 148
(k 0x30c508eeb2962408a691250c55729d2bcbb17674931505254dd3f27caf2ec335425d93238d362a84aac4be9693839b0cab27caf2ee2b49097a64ee5c9528495e5899edd)
(k 0x166774b4b12ec6069a74a4e284b3085468889dc5b4fb0e2a57976ab23c5c8a6a144545d864696257952dd))))))))),
(b 112
(b 163
(b 111
(b 196
(b 82
(k 0x1293097d2ab529c6328c16d2a1a87a32a6d03126558be47942df)
(k 0x9534d6d0526ca3051b0ca226c9527cd22b34b53d7744ca44d51216a694a8ca51966ed29294986518be538a3a54b537d36610b526d2b4143aa1))
(b 180
(k 0x15682a3afaa130cd7685654d48116ab08aed1d355949fa19870b0154fb61408d2209368598759155aba1281a6e1f4512246142d8729)
(b 184
(b 132
(k 0x8922cab0555aa84a324c9f1029493e9b)
(b 108
(k 0xfcb524ca926cfb2849f)
(k 0xaaa126c7b204a4a526127cfb05f5493620f0b205593ecabca4eaa393f5d0815a9363489b2d4c20613487a3eb1ab57693e0fa9f1ec696b8d74a4692d4233314a56aa3bb4aa95)))
(b 178
(k 0x45dda55143256ee30db41d696b6acc4de56a5a3a6baaa84d7426c9323ca3aa9ae4f942df0bb93f4b177bad5e0e2baabd3e2ec3)
(k 0x4c4df504fb4841edf63493e8cafb1716945e8630c57502a18ea07f5761cad2148e923e53715da5c7d17486825d5435b47545d09584d7634185423cb7e6307)))))
(b 95
(b 126
(k 0x12983a628ba3a9aa5a4f2968eaaeaea16a495d58cb551d4d255199a8abc2d494a65a611fc50dbe6193e3f92b11)
(b 146
(k 0xc32950475224810a9bbad225662abc1c98c5c4a4c20d250b7ca390a2f4d129309122bb213a9022d261204554aa9a23b57485bf35)
(k 0x2b4754643e4c2408ea931fc1be819aa5296a9a4a60a90a2455e520c295d5c0c2dfabca5211f83ad5caa4860ac3)))
(b 103
(k 0x90a347f2a454a426ac24284fe9daae0693fc842d6433542d073088954bb4348be2a81fb29459f48942c5f30952c3)
(k 0xfe61c85570613f52130d573ea4d111eca90f99080a51a5bc848117c552a612b4a221845f5348137ca9768b55ecb717d116b894985174b45f2a586a3))))
(b 157
(b 155
(k 0x1373537ca6a6a378feab29aaba325492e9306125d16d70ab4adbea68aa2ac28a694aa2cb35a8a6c851d5053b55d4542d3654bb41a5655050b76a2e0b790d354327c932a652c3)
(b 159
(k 0x93cac832a44ed8627721495274adda1db778ea6c51e56a6a3a4acc32a6529194d30d1d908c34ac47aa2b2a6e4a93)
(k 0x30a4c15e9355d6a54bb47f47c90a5249b0c1d64aa0986769be90837d6a3fd5c56d6b212cca99a8b4c852754e9b1d)))
(b 154
(b 111
(k 0x5f3a9fab518c7b2ac9f030d124097d561424dd1c891ed5f2556a2249b2553e0a16fb54958ccac16f95cd612929864953723155044d5e529185092b1f20ebeb52f84dc5e331d)
(k 0x28b0930cab26cae9872505ad5e6a46a2e9298651c7455a3249aae9da8a9193efd))
(b 159
(k 0x14776aa637aacd730caf895cdcaf535219da3eb589bc94c391890b0d4d1840c3435ca6d232de8e93)
(b 111
(b 179
(b 109
(k 0x3f906a1224ad22229a5429b235184696937535236f883889f422ced3481ed3502448ed535374a4c29b2de31956c1888a54615bd2d496a6a683cb0d4d0a1319fca324b370614abb68e5f)
(k 0x25c9b0dfa9a7c93aad231ec3a8aa6f86137d4d1d5564aa041ab475093e459f20c3194da4693))
(k 0x146ab0a32f88f8cd5f14d4bd1c24f79a9a328328e96b503f4da124f8aa9302a5067b408a6902a4a0d2514d50902a35a93e102b5284c32a52723))
(k 0x4ad2a4bbb4a90615ab0c424c2930c288a82a38af4254b49d475356aa3))))))
(b 159
k0
(b 109
(b 154
(b 111
(b 175
(b 92
(k 0xa5ab7350ac9a55f9ac753d30caca7a1065f289263ace42d9028fa3a4990627a93514d2ff)
(b 108
(k 0x159229ff3d06957e3a9493f3545d25)
(k 0xaaff164228d2449fe40a621318edb49ab7d3d09479494614e4eaa132c45912508f20551851e45db48145ceaad0d2256697fa524f9568c8b26192b204934f5be9d)))
(b 163
(b 76
(k 0x256ab394a4466728fc5517137b593726d2b466ae4d55f466730b13d44a6a65834b2d2a40d648ea9b31)
(k 0x1a5423cb7d4d1c4cb20429a69205be9d2240f6162a93ac303f3c89b29a89284a298855e3b3545d3d34acc389022ae3f4d9472054d0abcf4aaa6902512acbe2ae6fc750745d3d27a98a6e9ad34d295))
(b 171
(b 169
(k 0x31d6d5926c8325c9bae6ab14d95a4a9ca6e9893675)
(b 205
(k 0x14d3fab251926479f25118cad2741fd0623a6e4c5f2750adb1a6ea693a659f2448419d55b1c4513e56620d7759d3712cf9157479f26924d2b35)
(k 0xff5909a9fc3f45cd27ce0c1d535ab8959393abbca42625fab95b9b93abb81faac3aa5c8356e4e1cdf34d)))
(b 179
(b 211
(k 0x2b8e7271ed3747d0b4455f4a420e4ea3aae22b2955ade8f89528c9d51cf65f13d859fe49e2ea2a227ca6a18329a2b27a69a40ab1794cd2418a13993719)
(k 0x2ee9f4dc285be0e65320d8325c9b3a84a9ec63ac84acdc7355c644a8cb08c4949f371fcd24183f204ff254511a493495574d85693a44a9a631eca35647f2545ce4eaba9a9baacbf47))
(k 0x12ac09034d4654557d0b47d590733a9fa93956adb36c781cd564b93a4a93649d5c1ce72a2c643a8d294a961a59b52c7307e9ba6c9ed60ff6b25c7b2cc9f0570ccbe3da0c17cf6a32aca5a4e8f15)))))
(b 155
(k 0x10d1278b8b5c9c938ad3523115a6825e7aa6c9d0d4d94649a32d70c1a6e964d55a22f278aa471d)
(b 163
(k 0x109919ae7325427dae8ea12cb2ae0bf574751532d864195aab4440eb8345d2baba9a4993e123a3dfd372529aab22b5151d5599ed5dae8c8abbe47ccdd3153d192b63a9b)
(b 167
(b 99
(k 0x514749f0996193a4aab2f948c1fe5f0af4d2acafb5c9c30ca6b78c3359564a927470a6d454b4a6d625676a7ab61974b4468f09)
(k 0x1adfe95ac6af424112af2992611aff404c3464e7572463fc5054d7fa7273496d64ec9c3fd4da0a62a4a722af259dc7547))
(k 0xff034a566a30675183a09a4617fab4c32354d0614e89aa9a3ba7596498e62ef2b4dd3147dfedf)))))
(b 160
(b 163
(b 161
(k 0x55cb53122d354a52112a26a7552d2d4dd42659865489b97d2322a96d2d02b9)
(k 0x5fd3437cea4099661ae5310f9186fea7a228ca6e1033513527a642f9d519ab946564810ba4d5314f537534eaa15cb5c4c62e308abcad314dd194da221478ba55574dd11534c35c946ed))
(b 167
(b 111
(k 0xab2962b4a11fc9527c933a8abcad575347d190a5c250695a3f2311795957858d28f876a552553453506499d69747)
(k 0x93cac571fc578e6535313b52530e57570691855e93073abc2459d47497264995e76888a46752652d58d272ae12a3))
(b 179
(b 98
(b 76
(k 0xa62fb7c9aa46a39e4ff1536353dc7a6aaea9aa38f4205415371a51a52310aedd6e2a698428e622af294c541525beae9ee55)
(k 0x114be8325a7d1e495055989be4a93155a46691615f45a18c2d2568e2c2df919561149537e9a81))
(k 0x6ba24951f435e167524c5650b2249b56855c5c614a9266948c3fd124da9a29b3145ca34a92681))
(k 0x3dd061267d52cea5192a24cd2a1224a902aa4c735092a54839a8495518a6a84a92569681))))
(b 155
(k 0x93949aec326a85a9a90bb48ba822ac933b66a908adcf5674d54b456531d)
(k 0x12947449aae0e76356d3ba097b3b50994884d5e1a03fcf53546932a15641cc7f276821bd191fd093b66a6924caf1576bcbe4da460abc26e65f48c733492657ca63aab))))
(b 171
(b 116
(k 0x534663491a734053b09d34abc9b3f45351993ab29ba164eae411b39504754a6aa34a6e9d89d56e9adf)
(b 186
(k 0x5652b352cd292e5191962772732e6abeada94aba5cb7c172b3ce9964e84ad4d2e8693149d77436b74d)
(b 179
(k 0xdf60d590df4c5fe1738337e6aabd4d175ac37e6b29049f5f154c50137d9f65ea6adaef4d4dcbdadea4a2e9ba5298a4a2635b25c81a6ab319)
(k 0x2049d534ff2eea6a4a2df414ddfe8d2e44a6e6a6a3257a6e7e9354a519534ff4d898bfd5d53407ecb4e8e67fb7d1b55))))
(b 163
(k 0x30cf4cb0abc1ceaae966988c70937c9d07508939b7c9f9c826495a9c1c2f8e73d3f417c6e39a6e7e869234734ee7adfabb0c03f2fa6ec3ab84492a552444a9be5d27455e524fa32759c902b9)
(b 155
(k 0x555230894ac8d85a728aa2e8c84549d9cc669ac34d545)
(b 167
(b 116
(b 75
(k 0xfd571fcaf0a689ed6c7c9c6f27c282ff9397ab3ac69f93f2303aa24999ca82adc6469c9f426a73b)
(k 0x1394f646ff4955714c9b055d126b2355e2592e659373b1575353930834a247122c5526dfe1ac7b22c7f535964b9732b))
(b 156
(b 179
(b 74
(k 0x26539a8db5474951713fa0af34d1ad4e92aa6d14a9a8e9daae24f8f55e9b3d)
(k 0x22d1a3aab62ea84992548ca4e2e7195ad23b7a769f88c9556b48c8dc389ec1d4d4eeae5b51c3786e3a8be3f817e8b235ccaf468abcf547465369d))
(k 0x12704f6d7234651b6356d3147d3b0aba34e649827493caa3646a68bdd4d638ca3e4f97f4655726e7739246468d6419266a9723f93747))
(k 0x468eaa392e9d2cc4ca8a4a81cea74d468aa598fe1533adb52741c54eae93d3657090e22cc759c93a2af8f49d4727c1c68b190d538d3656b9)))
(b 179
(k 0x22f272f537183bbc240ab27509964a9870712739a6e9f1172530b1ec9f4d47fc1d45534be84a6f4709f8fa0f230df5693aa689d3896628aff4e4aa618fe29aa12ccc305517a54e719)
(k 0x1473924c2135b399264eb0c83)))))))))⟩⟩,
⟨⟨(b 163
(b 112
(b 111
(b 187
(b 95
(b 196
(k 0x6510c449022e9cc6903f6296a4c5023290e61102498c685)
(k 0x2aa044c5379aa831d1850b485174b427a56498ca47831a145512b96a4261438309cd0b4b4b1a048f37d0c1555d9a96642bb4125122a92d3c4c24291f39))
(b 102
(k 0x73204a721403f28d6c852051283085d0cde1d8ee41a3c0a335398c24191e3ca1611e4542a4c42d2dad9022a8454295a87)
(b 109
(k 0x891425692a7b8ee87a622562b9f1a64abb48f0a7408de3d95a508e60ab2d49a1647a3b37)
(k 0x2851563c9c95a50837a8526768568e6309029510b39a8442eb69ba9cc72b23c1ed420df2b538ee7693747c44598892b46311e95a1d1953906154ad21526db))))
(b 124
(k 0x4e4de409063baa426b4f4490a85a9d152c4a78ad42ced3ecc68a8ee2589cbdc6142d6a9509cac4c25a9da2a502a09b64e535859f693)
(b 152
(k 0x1394ad7c4b4815f8c2b18f6428779cd351136c161409b71d9aa62153435365aa0a23070aacb69aa7a86a08a9a6d4d2a4db50e6319)
(b 180
(k 0x2875f137aca8685c1d190c28ca4f394544ad024798a2b6b54ad392a4c59884ae377d5762b4d)
(k 0x4d54d49c12b2b26e6a78abe54a1e4c539286adcd5653c63226b434dd274c50b83830a6c9323c24cca8d902a91ee9ac5)))))
(b 95
(b 126
(k 0x53a146512b9ca6276ad21f8de25769a189cc3d378e9cc474739a85fce7195a51110f536c68598a2e475331ed119cbdc29ec639a32888a99ce862a67329cf617f288fd63185474990ec5)
(k 0x1e498f6c51266f89dcdd523a8fe59858e9a53912bf4ed594e4b37ba36464891d40c28d4ec7ea3a329362c7450c7e54926399be148aa8d9024ec4f4846111b30a434d2a511628feed))
(k 0x3da9cdf2564cd6a29e22d71125f9da6f85ab4c8323ced0d38ea2a931dd5222406587c74d31dd52931ed110a637a423d91288a9d8ac9)))
(b 124
(b 111
(b 102
(b 91
(k 0x14d8acb52145d1d1719da3638ac629b1b4862a40a5a22f4985d1cf7137c4a92a78f79ca36196173513b4495a85946478eedb)
(k 0x42d1d424851273b90b4d020c9c9da6a3a6d838a24831fe1285ad4216169dad28e93b5f58936d1d8ba2a4549a93a2690b3b46c81a6877456126f))
(b 92
(k 0x1fc4dd8a7ba768a9eca387e930ae95a7238926753c4a39ee93a2a0c2a34ed43424ed2b656312931e4853ec919c98c1c64e859f61b8c234851e928dd345ae9b3942e2ab5)
(k 0x939ca2ab12d46349c3d92237906479260f6895b45924d3a13b0946d4d2b502c509d4f6560db64cb4fb45c2462e4ecd6862b63ba7463214b12b4fb9cc2c2267223aa348902f7)))
(b 99
(k 0x49b14b14ecf7062a4cc97bc74b549c9d0f715d9249a165abb515143549925a864a673545dee3d8a6c6d394862b09)
(k 0x4c9849d245212254ec506f14c895393a06562c75263baa5150c929d52768e63591a3f90a598a94ea2ab1)))
(b 130
(b 111
(b 117
(k 0x30c3c571bc65107224aa3081fcb4ca47a4d191144b4571bcaa3e88aa1122b33c4751ec28d0e3491e3781c65a57194753c5268c851e132d4f456e8717204f101dada2a40cc4f69d)
(b 152
(k 0x8142a6c932251742425a8722a3a9a8ea07ba1cb47540a329d09ac3e3a84a2e4e8ca4c4c9475194d5714e5099688141c934650aa9)
(b 102
(k 0x2865ac5d6541c9320449d15afa328391d185754653998cb425aa11dd0940a1e8b91e08f1cc9da18ef1720f092b6c4a129ca150e3289d0573b906552b48f0ae65215273b)
(k 0x26256aca8bc2d0949cb328549))))
(b 117
(k 0x1929d24ca926c26aafa4c9d64854a043f4dc74bd2cc3d82ce863f254814d91764bb4274a964c2515)
(k 0x53a542d63a5ea2e4299284bdcb342c4d89b2f4b53ddda308fe44a12276a3424b5455264e83dd6b1d18c6f41c933b592a9)))
(b 146
k0
(b 111
(k 0x30cb4fb4ec2768fa6aa50b14d22a622573b43d3d4c5655264e6b93a789493ee2a85a042a69a02ac7526bf2a5026b8eaf7)
(k 0x135ada6e999be9da4cfb4c53927447481275be8596e1ccb7284a724cbf32cad099ce6629d58840a64bf7bb5c2a676788f6689920cb40a8dee7d85365aa33ee2b09))))))
(b 109
(b 148
(b 167
(b 161
(k 0x5953f51d45534d3505274ad332e4aba9aaf9a246cc44a93aa0abe689732d)
(b 126
(k 0x810733b8e21cd624d9a29923e57d19534b140a84bb234b716216b92d2502bc8e25fab29d)
(k 0xa10811e65a7d8621ea54a32fc24cc24b5311f549409429d0814ca8e07350d7d47535725f96e1434d24d192e4505422d78da696298a053b25)))
(k 0x4e9773149424e3292a2283b7caf21213b191fd0918c8b24d925193613a735acd15892a5da4e34c4664e849a69caae8f95a92aed49275732b))
(b 160
(b 171
(b 187
(k 0x22ca954c4587d94273204936bac4890812557e3a916569425a4810d3aca9b0945c95548206c2b9c243ba078b26cb9b173747d76b9)
(b 177
(k 0xa9aa4cb4654735c2eea28ca9a47d4da9881a3a829eae4b1)
(k 0x54a2c2a526c9284a326cb11599aa4296ae6b39ae0c99aa929335d3709aa54eea8a6eb9afa7a0a93bb24d718ca34cc9ba3840aec8909ab46b68fa4d0935ea6f7)))
(b 111
(k 0x49d0949422e165492a2a72d2564f2b34424a45548ea5692a216810d3ad896c254d4095a4aaa4d718b3aa5a2069a6992a26a9ba057b15eae85aee573b)
(k 0x2172b424d73dcb10816f82a5169309958a4a3db5c37ec63a8f70925676d1)))
(b 154
(b 167
(b 111
(k 0x4eceaad26d192851f11650912bb5349508c9d53b92895a554926d3b21ca3a6a04568934f416d268ed352a51966d3)
(k 0x1327328c3ab2cb12ecaf065d352639a1e102a3226765bc753934c2634d409a70915a27a9dad68c9cd595154d0b187a05325d96ed7))
(b 171
(k 0x119324b1060e3e64cd4d34a9632708bab823d335f51d2764a324db7c22dae4d4928e640a2e2049b8792abb534d35c9a33b)
(k 0xdf39d24b7424d317640a9a8fae44248b226c65894e073598ee409a64ac2c2cd63399024995a4a9a6bb535733b)))
(b 107
k0
(b 126
k0
(b 176
k0
(b 111
(k 0x8ea625dcb53343d45044cb63af742c4ae5a59a161029b4748923d773b15212b4e97681224a92ce9b1524e095a6aec9d42c93959ee2553b24e3a126bb0875492a12a5b49d362ad3)
(k 0x1de5a4a906db8e91249aa4d1))))))))
(b 169
(b 130
(b 111
(b 82
(b 171
(k 0x14f96d6c56d363794e4b9434d274bea5aaa85b2769a9acc4fb)
(k 0x54a6b2b1454d54995a2a10b6d635355144ebc663434cc98ad668854b46769aa664180d53643aec850ca428969d86aa91ec3d95262a76574d))
(b 112
(k 0x43cee9a63284c912d4490aa68a69d4892152e29b413d826ea6393ecad438216eea7284224c69726cdf2b4cc5052e429ee7d9121539692f4f37a6b1d)
(k 0x1bc0694bacc8906f8ba76568a93650b14a191753454da2378968520c7743a3aa9)))
(k 0x29c6f096aa5da23a628c6a19bcd15397ec921c7b27515))
(b 123
k0
(b 124
(b 111
(b 179
(b 91
(k 0x1c69a8a8851556285a743ca548903942a0656912bb244b710bc4a72a0ab240a3aad8a7aaf7d64d590dc852b640cee9aa9)
(k 0x162fb5150b2bd032b489454204aa3c8fa5690644aec8b90aa693a44976a90a920576389f68725415ea690e915492e45d2a112a74086f3b50b564536368150576089a1a5c915348ba8aa6a55f663))
(k 0x2a431a8e12d498de43aa53ba69f62c48729a7d98d4715c2a712aca8e3ed0f4b54db5a4e73154442a6767b902879928b976769f71d))
(k 0x28789505333ec112c53b4b349d4e5793a9980a94ba4e56c549cf78eb2515))
(b 146
k0
(b 111
(b 154
(k 0x13145418d152053688ced1f24a139789ccb190325515172ce7625c9b21c932b4b32249562a3f2b)
(k 0x12dbca4b2b1842b71d7ba4a8fa76bf141665598e9414c49dd656195a050b12db8992272930a6df45dbbaa72d12596aa2aca051f95a22f1))
(k 0xbf2bc18d159db5d331d4a7018afb92cad4e0a9a7c1d253c526c9))))))
(b 187
(b 130
(b 146
k0
(b 111
(b 91
(k 0x4251d45d1f102859ee568569847921d1d5d82ac3c890ad26912851dc1fa9a428a6479955307274f10a1879a6a6896a049d4c5e2548cb15)
(k 0xa6aa6bb10268aa56528cad3c42069b150895d9663b98afb))
(k 0x4757f0721d15)))
(b 123
k0
(b 124
(k 0x1f71d0fb4254d1c4a945e56081549f71d10238a72858b122c717dcad2688ae4ed)
(b 146
k0
(b 111
(b 154
(k 0x1478e90e9b06f39842e1cae4dcad2542e8c29b2250f2b2cd11)
(k 0x42c2164a44a6e49e9a8102aa051e1f903a99571850b2146556485aba26d0a58caa8195a4c7b24a1254d95abf5e4610575097e93958f688bc539))
(k 0x1af15))))))
(k 0x3140b0c2da698d0c8195a1292ae4df3dcd11b6584d37b8c5324f75d9bf1d35c474df5da2a454c50a6c565662b4d3123d726596e68bec12596cad7614d87a4298a4ab98a9a2f1))))),
(b 161
(b 111
(b 179
(k 0x14e47d6c1edba419477312918c6e528963a816dba969f5e20de8f16c836dd7c408f728d1344a5a4782cd068123ca34a97c106815b45b33d4e7b91e6e852a04dd2762a2162da048f3765323)
(b 187
(k 0x152311cc5b05b4a93a52dc4679026d8b75d151d7a46710fa4194e3d94a1527d25816ca641a54a52a4be33ca9294e735)
(k 0x4d503231cca32524b5338c8962fabaa9a1e9a8732748b254cf13559912832348f2a6475b1332fa2a3984a6a3352a49d2352145646dd)))
(b 120
(b 75
(k 0x1237ca435b4fd2533d034642333fadc5414b9b41e7e133158ca073b0a39ad234f8ea9ea0e7ca2b1d)
(b 83
(k 0x27691a32370e2f74541356d95d2a87932788ea529131313594a7e4ac5f48e4a21d120aba64b72b8aa0503)
(b 107
(k 0x1b695204a52349f27503)
(k 0x57c909f28ac8c1f28f10c9f9a89634a068ca2b3b09d2999e3a88b21c8d27642087754fd6319e9eacec196d334f889ca49f4ecb78acac47916ada7620eb74a53b919024e8bf1d))))
(b 102
(k 0xf18a91add2953b121369f251c4c22b29204dd2367a839150472ace6458d658cfc5193e7ccd54a3e49f4acdd41d1578adc83)
(b 96
(k 0x399ce44d648c9cf1b42c46e2a9aa16739f29084cc5535375211d6b2b7038bc62a8ca5a91a7a29a61496427cb6c81)
(k 0xe28d1ba30956909ee9925239a7622a7348462890e689a428cb3c1bd3f3e4c24fa0e8c929465077f8f91f51526489474e64a51341e42b71234f906519325590eb3)))))
(b 168
(b 70
(b 96
(k 0x6195252d24e722a529cf1b26c2b28b4c9c4dd3950b11b528e2296926e936812e28ca5690895ae53d484dd454e24d89e9d4714b4b33fd1526e92db)
(b 102
(b 131
(k 0x8391a952939cdb25c87)
(k 0x2468f2c448d06ab4accf474369329496607326a0d1d2c54a4a88edecb1839cb491159fa3240a56758834f4ff1b4b32569267cec33d2a909d679841cfd2b474733acf3529ff13))
(b 108
(k 0x252f71242e506ab4749d8fa5291655895ca52a18d4e454cf0a6a94951ca4ab932c525b6ff41a049b1239499e25db63a93673a0edd)
(b 94
(k 0x11522c19c517ba5230a76898921f2452947539b2cab)
(k 0x4accb13d24997491e5713ad21395290534928ad251943d9e14989a76cf14938a1e79a0596759c60dd87a3614e418d44da48e2815ca947536cc3)))))
(b 63
(b 94
(b 167
(k 0xab93b2b4a57328cab0a37aa52b72e67fa560e64eda479619d65992b3b)
(k 0x4ceb291a5222e5e519675b15965a5f1d0f3659299083aadd1323c8197cac658a65193a59aea92a064953740e5e2e719908a4b0df33b))
(b 110
(k 0xea810757f90294a6aa2a42a32ace723c7aa7691a32a6a6a73a169d)
(b 82
(k 0x754ba0e7d17211508d34753fd2e4593e831ac14d729e96292a92799ba35a2a9d23c20c7d598c22a9c6439464e883a7a3a925591379dab6959d230cd59695)
(k 0x4d521898bacf2ccdb1d4c32362567d23d492c4754d41f5723393e3a9c5b69d))))
(b 56
(b 82
(b 100
(k 0x20ce6137498ea56249629db2d034b43e59e9738c3cdf2959bab904b964c25c84dc753f4dd194ece6a3)
(k 0x2dc7538c554f4136752667ecb43cb90a39aa1e1a88a4a5595246d7faa4cf4b4970f92e5153e9369d))
(b 94
(k 0x236cb25d2944c25c8322d968f28c524c65181c69acb299629d1495653a948da3a8f91f5211d546b7)
(b 102
(k 0xa4b94551150f13a3e8aa87b6c3e50e0e71d374a325cfa5887c9c50647a94b3)
(k 0x9b38b741354b9f59e45a922885652ecf32cb9389eea51d48f1154ad31525191e5b68da6a89a743a8511e47525283a1d215187aa0ea34a5167391e2b238a953ab7))))
(b 82
(b 111
(k 0x13a91a9c5983ced72313717c55034ad4a65a0c1d6a541a5651a548f)
(k 0x4a40c2a51d4ff5ba8c7facc9f0f95294666aa48aa749520c2550633a0e4f85327c8f1249d254b19f85494c95598a4c1c9f4563a0873b20d1d071529324e9cdf2cb))
(b 94
(k 0x4849d907232cca34051d3d49b8c658a3a9d946b9a072f27e91a3a5267659be46196e2767d4ea525595315)
(b 102
(k 0xcf1c44553436946ff43cb3045a69fe7293a4fa5289a0e7d07173a0e9511e459463393a589073e5154391d3e53b454e610c732547d1e506a5)
(k 0x26ea522c871f4b31560e23c8e68321d4a4781c62a7d4848f4d5494eb6c20ce63c91651966cf1073c8fa4f9964ac7541d1638852d251b4550b07152b9d3ab7)))))))
(b 175
(b 70
(b 178
(k 0xe6eb1247142d7245a94990c37ba2a3dd15a6a0e524db9eb2c47a9a759baa492aa922a83a5a24a44c551b42d0740841c948942cc36e866a25eeb3)
(b 167
(b 75
(k 0x27aa90cf5250644a951b2649d11238b0c9b)
(k 0xab96d5b4b42ad526591b30d3d4ecec599964c8974e98656d56630a5d25960992db2ca98998696956156a914b59a4eaba1e75a5a85a057283044aac8329572548b2c9d7f5dd5f55d2edd))
(b 160
(k 0x20d4e14953a050b59ae4c34fc102831ce7ead94ecb21e418e29e8fa4aa629b94ea9)
(b 166
(k 0x4847509d6592127c832e5530f4b45268aba93a389d67bb1a96a4215179a7ecf4867a9508920d96309728d88da1eb93e53d0a75c907494084f38a160e7613e48b42d9ea5)
(b 164
(k 0x1bacf27471121a4a5ea5aca6ea6421683978cf524dd5a6965249d514f733e9a0e75b25d2b374b92a4ab1725499683aca941ce96b988b23cc322499a4841b3cb36ea5adb)
(k 0x54c6d214744b6428da4a9e91b5652f4f4f929321a6c043dd2d4954a6d9cb0b))))))
(b 63
(b 94
(k 0x14b4bcf927c830f94f8e641a973f11927c8365a9cdd0ab61a27290733e91a408da3c9064a9664fc63204b74eca5a7689a0c30eda9d9cd9715)
(k 0x7183a54751e49f454a7119454fa4a8f24793e9d2264699659b3c0e5064f91a2e53f4553a47820e2ab911394a929da6a9fb2d2a8122645846c54e513f134d5194ea0e94956b7))
(b 178
(k 0x2065a61ae49911d5296e4553289b2c20d3297112b306ec05139e883cfd4a8c966a9)
(b 167
(k 0x1d2870cb4096e4c9666312d4bb745ec994b9524b57283075aa5064e98627aa92dca4a751b30df225acf30d2e73)
(b 101
(k 0x1214ec8304337916749ba41a7c14c636590654c642259654c1cb3)
(b 189
(k 0xdecb4d8d71d27c8f09f65a564ea7674a0e7c94cdd136acb2ea391a23a968384fdadf2730a6be50744d9614b1341d4b54a6a83)
(k 0x13254a0c532cc9d0bac3d1941eb62930752df27307caa49d399ba5992e4c93c4f549899e27ba569da3a759ca9aa5a4686793a449365713a96a3478a66469d29f87a036b)))))))
(b 182
(b 70
(b 108
(k 0x3ea7ca92ac29e568b3749726412e55c55ce83932890ff40852cce80a052e5590f548f74ca0c9b)
(k 0x1728d32d074a4db045ca58687a64525fe11da4b6e1e4c9d66eaa445411315a49f28db9d0150586408aa7f8ea728544d63e8eb154b4554f4f96da169d))
(b 94
(k 0x6191b013d5033fc525e2739eb0f2cd291ee8793a59c642332b1f473275965194e274752056e559ba274611d4b325c7920ca0a76949cd8715)
(k 0xf14b99659b3cc336c4ba2a2fa021d4fa7f91a3595647962810f23a94e4584d5e27d107459027517546479c6b707d8d8a20eb494d5195b8c34d5b629695a3af139cb1405191ad029d)))
(b 120
(k 0x89a2a8e8cd4b23c23d378eabe9d94c4951e9ba1e89ac42063287a2a1377aa768a8de26a5a0c0b17c9133389a429da4e56d4b18647913498c94941c9f8e819d32c34f48d2762a73)
(b 102
(k 0xcf89a3685a2a83cf447a9241a6e8a9baa508f25bfc1ce264ea3240956839bb0f2cc95)
(k 0x224a727c8b23283a2a9ba16a5a0c9b38c734842662a809b68ca36669360dc9f19ce34dc9b5882662a90a366db0c753e4e69d)))))))⟩,
⟨(b 123
(b 161
(b 167
(b 195
(k 0x52c842858a6995a5b97a3b957499ae52cc517)
(k 0x1414fd3124b4545d2147492a76a3a8a52a2e9087da835751cd3296638d4a44c5414b8f749531504ababa5f7713f9089dc7424deea6d5ca55165212eb7284772bca52ae4a71))
(b 103
(k 0x2d29fa5e8ccec2d2896294a5395e45cac63045da58a3b90a5392e5295f1d)
(k 0x2852e6296b2b45d254bd3b24a94a4213d2125e6b1d0b72787e9f8be958f72dd2e55d253fd174a5214358a5e842d3f94cec2b66aa0a763b96e4b96b1d294bd16e628d65697a0bec56acaee68b)))
(b 105
(b 167
(k 0x94a4a7683bd058652d5c21ca629b053fc89112ab34d453b9072f1b6949324b8c65583ba25f66994b1d036b14997f8ca5690a699ae619221db5747541224c335d2a35d4a6b12a3998ab2a9e329ee93)
(b 159
(k 0x4951f5dca514b1d3b52b12b2fa7e9eaca9da9e931a683ab211b0734cdb3b94a20f1f4a4d72254d24c834852b2f)
(k 0x27a893b52f30c4751a95a4a6b94a23eed4bd3b55d17464245a6429325299690c74d76313d4ed2a449fa529212348519e3a48aac93)))
(b 113
(k 0x117449866b894c1507538f7415266d0b749922448d64d842a0b2f3fd4e52849add051aca726ca58ea041fe938aa4a1a6b524cf72dcd78e9868b)
(b 169
(k 0x11d53956629fb9330cd716a062cecd6a1264ab355fe143076b94a4d856e76a135d4e61d8c12b576b98ab1a961457dc95fe9098715)
(b 193
(b 57
(k 0x16a4b8d7154844bb0c59841b152f5095aed04bc5542469325992a52a0ad712b316e625cb52ccf72de2a3160a52a4c97a42869ae8ba4aa7)
(k 0x25d2655c94262952054e4995a598ab435152cd055344aa0542ed45c4865698a4a0b398a1c97314938aa2eff29414183c548158cfd43505509665294ed7))
(b 171
(k 0x2d5594fd314ed0d14ec4a1a5a92735093bfa7a8696b290ff50956095206eea145d319e9fb410814ba9426d8a5592e4994e52a6afb)
(k 0x1574124e429f9f694a633b0a176c34fd35c2d7314f60a7ec7d1716628283a9aa145c770a198bec9724dfe9fa520815058aa14a5da52894a84fb47c4ba94b3255af15)))))))
(b 117
(b 156
(b 130
(b 173
(k 0x8ac940f68957926478d73d485450738aa868294e9191ea2926a1)
(k 0x16550a2a40a827da132551d1932e8ca4e8490948519b092748563416ef2b276ada9a9faa2a1a4e2ef415348124e7b1d165a1a42a68add6515a0a8a106af49d772eeb196e7b23))
(b 179
(k 0x14d2d48d24c47c972bcb52e89ed7555535494985a5432724d1942503070b4c9e0e8ca12bcab6a3afaa886b8b63a926bf13d35a464d9168ea2a6b8ea49a851b4116f8ca2aada3e58e7afb)
(k 0x408b70734d412c2fb165454932c723838286c71d465274ec5de7ab8c8d4716e82263554553d47d277da347da8215e9ed5d4713dabac71f4262a2d835a7cb3ac65b09fb3a4e84a0c9dc7e46b5)))
(b 126
(k 0x4acb715446824e0e9a92f2b50855e2b073dc50cd4464e6ab996297154bd356a5d9d5031353884d5aaa15650b204fb4551a95)
(b 146
(b 109
(k 0x47c2bca13592684cad572ae9895e45ab6b3a3249a131d0759092949531ab926263074a519a5a3b15)
(b 130
(k 0xaf83a54975149f485252442574d498ba86acccb14d98a42598b3c851f9e893595474ed414764aa1)
(k 0x92c5422d19509764f87549a1a21b5d41d4d2ae1257cac4353fa3894a4b4727d4247a3290a3a09ea1498a5c552b3f51d46490a3a92a3d769b)))
(b 161
(b 76
(b 179
(k 0xa6ad290a8292b1a9d9744592e15525536d265a0416d42309154ba4259a4c93a96a3ad50d)
(k 0x2428d4a46348c15792a862a908b7cc54b506464ba1adb276b98a8a96834850d91aae4ba8e2bb314752951e2ab5))
(k 0x95a4648b4ca1a5691a5450d2a598308f2952ce2a5bd2129a59d2e4693091dfd351e4db51d5550d274a956228fb59891a554745483a9659a428acacab36e9a1571d45523514fb45da689))
(b 171
(b 91
(k 0x2d557107194acdb08319abc97)
(k 0x9b9aa54db53448d2256a7ad311a2e902869d45351a5a9b68ba7a9f89aa84d345cfb2cc4d96a5999655d364e20cab3ecb525e324d55540cb312356ad4fb478a0a34db3ec35906b532d5e89))
(k 0x28f77959d5050b4c1d2195839dbd478aa0a93))))))
(b 105
(b 116
(b 159
(k 0x287074844bdb6a2a0e76d957910b4fc91838d33d2ca83a7aa292a2145b25d260da951dd0b2cc85594bb9794b29)
(b 103
(k 0xb37dc9d4141cbb29438976259160d72b4fa2a338ef3f0bb294fb3593dab915a181f669919c50b97d8c2369a698cb528a6a2df71d)
(b 124
(k 0xd6b59e9fb0b49d2927aa2c8d1713d9fa531510b9ea2f1d)
(k 0x41ec693d6d6f4951d4a436e428e97694963839f65b08ed5d1628b2bb18a0a2d638a822ec7155ee8691c7c53522469fa7da5e5da0e9d8ed41c9147e468f))))
(b 130
(b 171
(k 0x535ef294952129ced47cd323ea0bfcb18ee9196a1ff2f7b892459a73d)
(k 0x4f65f1f1ec8b42493126539a684869cfdfe8fc8c8f892bfd2faba7e49c547fa4aa68ff49512515252cd2125c8512b36bfd2705))
(b 109
(k 0xd693bfc1454ab4c8f456c6ed0a53991ed724c23e6b22c52a0ce64a81ad32897b852a2c7b48c833fd1e255a71d)
(b 158
(k 0x97d8c733dc49a5e7bc8cab34cfd04aa365eac81c6434d529a71d)
(b 88
(b 207
(k 0x5353d2948294aa6a9cd312a4167a8f85b1e4a7529a6ed3eca68caae91f42c8f4154ad7)
(k 0xacd0c1ff65539270522cd73f4ab0733dc94c15ae0834ac147342420cab16d2b1d44818d2aacc1543504fb2954e1ef1d0959494aa6c14ff5bd272b))
(k 0x35c733dcab34d050734152a419f669a9c6991294a0e928c27d8fb6b84aa652671))))))
(b 93
(b 159
(k 0x2cd1d2eca5092b6c5f5994a9594d4c4a52ee8e5ebb4b299646a9ca3966930999494a49976c3)
(b 171
(b 167
(k 0x18d296bbcad4155d1f)
(k 0x1034acbd2d411e755a94a619f66d95536d031dd2b2f6e68b0bb3b4759796a7d94a408c2539869b10397986a090232d19959f6ab1b681ace2950336c9b23e96618cb9e97a554db4d5db43))
(b 167
(k 0x26e8e61a1c51e4a6b9867112659aae8fa4261a52a18abcc57130d3b50d2b425af4b)
(k 0xfb4bced35c0beab8496ea4936a197a69849d1d4327c7bc269620eaca97095aca7141a5a7a7da16ac883d04fb5654d6bd0e4f2b))))
(b 159
(b 126
(k 0x21a9946d34509024994a8f8e29597a61c1c5354e5994b29)
(k 0x1ff47354db2c66da3c49cbb27a9c3a92a7f91a4c9365598652a3a2957a12a2d94252c1c9953b2c12547b6ca52edda9397a1febd55d4749894d34994f586b3))
(b 171
(b 87
(k 0xb3065a04735ccb7849a627ad51f2ac6717c2b4a5819da6b8598ea6bd5d2720cbf5a9fe1667561a3c7d9266d9da61996559aebd)
(k 0x2350a61a9c993dc12c9b47a566dafc2ed366994a7d9aab324e6a96a478ad29d2350d156597a5583ed1249835d8ceeb5255660a0c56ae84a4647ad52b50d032f5ae73))
(b 87
(b 177
(k 0x5aacc890bf83a127dbfd573f525095bed665296a48b0c5656a81a86505355644094b0753656ab9fad7)
(k 0x12b4f97a47bfc28f15ab93ea197a49bb43a9964386b4f94a4997ac3081a05434f92347aaed716e5985fcad3e5295647a063b97b09))
(k 0x7fd04505fecb294fb244b32d41b73d7fa0723)))))))),
(b 104
(b 189
(b 107
(b 166
(k 0x50b2cd74d533214185264294254df5171339baaaada4b2d10255976ff142409ce10365669ae629064681a5023092acb529560a96da92acc7d2d4cc1fd965490a4f9271d2668ea0d8f3d)
(b 168
(k 0xdb334e72ac9909d65a4c2835d4b59a629ce9ea0e11e911fd7681030a45766ba6a5158a5248165a9436e76b0b121d616408a557d414b53da497d13d309968f90a754b6b2c7)
(b 173
(k 0xa09d4db565353349acb4bb0e34092672bfd3d040926273388e628be478a131c99244e523cc51f95624cbb3fce335cb32b850b2d3e292c7285595059b07)
(b 171
(k 0xb691e9d98acbab70742ca4841d9a8524cbbb29ca62a83254c4316167ecd44be926da6aac8c73358b3d)
(k 0x31e7aab4d4834ed49514fd3a4f94b4ff2ca2b769595399d842c04cb3fd3da4a5a628b2b6cab394a531c9385c9533)))))
(b 121
(b 99
(k 0x37a6d4320c4c5e27f9028994a42a4a3fe2e592e6399ce969568f94a2a6268b8455de8988d1740cf40ab6d88cff378969bcbea120ed59565290665c5b20e3a2867317c530c24b3fe3e8f)
(b 83
(k 0x34a7cc711cf455a2e83a2ae922655a6e4da84670738b8ef8e848c9646898968f)
(b 95
(k 0x2a51514b92a268f8f68b94a734cca085daa4cb1ceba40883d950a898735284edeccb44cc5085479023791350aa5e256478ab3654d5530b9d95526590b1323454a268ba02812967b1d)
(k 0xaccf6171d4b55b45d3b47cff13d919d28ba268aa3ecdaf6b5a767b0913793e10b4b1bc8f298fe2466f42c0df079ec548f40dde3a5274f4d50ba7744c45daa2e90253294e6ab))))
(b 117
(b 103
(b 75
(k 0x4f4fd49d414c4ff40c379d25094a9ec7cada7b1302558e4cdb47e27a3faba263f8508f683150a1528e2a09323f53bab881285ff17)
(k 0x29db54544d1755cff1d2508fe9ead242d13309137fbf44bd232862a92a3eef))
(b 99
(k 0x4543c96e0966745d02479ca50aece70cea29763b91f455dea0a2ea5)
(b 95
(k 0x8ea3c1851e0cb74a8f1d3d9421fae9284232ba943a4738e9fa77942bb)
(b 87
(k 0xbbc7d174c50356d4742d13454e92f6528e5294f148d3d51ce68b92331d9671c741be7a969d24c93d55d4552bf4ff)
(k 0x48d1d38c6f13225892c747538d8e899ce5da3ce515c27a47c1e3a97a7681a3e7fa268ba2a7b)))))
(b 103
(b 118
(b 96
(k 0x89a16f15554545c20c932d3bc1dcaa498a615506208fe28f495e55942d69399df3d)
(k 0x12522d2347c933f4378aa3486e22efd24cef458508c2a53f850c5d0b44c1c4ee50cb42862683a7291a173d3a4e6d7))
(k 0x11f3f51722a5289ed653983852cf6260a7151cd1744daab7284204d7428fe030a04ef7314ce935ca11fa8f27d4622e4314c7335522bb))
(b 99
k0
(b 83
k0
(b 125
(b 91
(b 120
(k 0x18f594e5412049940c8fc1cff14983a5ef14d418481639cf13)
(b 110
(k 0xe541d3539d0b45cc71ce3acf4994b4ff26292a0e85bc439d3b13)
(k 0x4950745c8f35c42c752d0ff48ad247c7d1323e4284b6263aa2e5d932d7214e640a4a0db42c1cfd40d0b45d1314744ce73d5492542d3d51d593f51724a96c4c4f4ff1d2653ac7)))
(k 0x5d98e138de7311d6396e3da4a8b9c69d9fa9f44c299de3d8de399969b))
(k 0x11d2a4b32dca5))))))))
(b 162
(b 175
(k 0xf6b9494ab2dcc53341577b1cd9a5292653ba43f572173653f4e92ccab56ccf3296e2e54e8f)
(b 171
(k 0x8996e3daf4d50739eb1414b3d1ed1711aaa4f565988b9d4ddecd)
(b 177
(k 0x525252e73d4dc39e7a81b5ca70655ee922ceab295fa53ad6504a55accd29e7b170b2b6d6666b1a17ae50f458a758d7888136e7b31)
(k 0x8bb353735d6b28d4b24cef13d55a4a779e252862bbd174c4ca968a1a95254c4f72f))))
(b 168
(b 130
(b 188
(k 0xb6b0249c4d9d5d42cc9d40d052f)
(k 0x4ec172e940afaae85dc7d4f4eccb5751d4994f5765e8550414f5ca0606b6844d65752ee932d047903571353bba8cf1c4694eacc8fa2644996679898191322692a5))
(b 122
(k 0x146852cd02cd24c2150266aec2c23d629ae30a269ea94a7)
(b 82
(b 194
(k 0x334c5cd92ac48cd24d8938cf9429976d1727494658a9e7ccb43dcf4195965397623ac53d832aec4d5191ea5)
(k 0xcab36156109dac63e7494b6d0c5b08ea3099b3d0b94e9463990a308b69d51f215416253d66ac2968755d589215614b57759))
(k 0x2e63e97ad258aeccd146588f647a7a4aa9449a824fa924f54a71))))
(b 166
(k 0x1f2beae51d23ab1ad2a2926aba735b4b467ab65d43d0a58fd14a911e74b0aad9628e99e85b68f94e65abb0ea52a6e074aecc36d33e9214b1d9ea5ad7)
(b 171
(k 0x10b695d996811c4cd277390bb8fb6c5b5766594a2aa5b490cd98a466b9770133c3a53d5a59a589aa628a4a5ca331576fd)
(b 155
k0
(b 160
(k 0x2b6a5da4db4e4ac9769c99a5282ce06ab4f5b7274b496902a4ab63884aab6aeaec429673132db62aeb14ed5b28c5750ac6aecd7b4c7ca4ac2c4ab25753d565492cd2d409572cd1f4f52d6da7323)
(k 0x28c8135ccf2ba58946a499ea2a7731098b6d725596e6299e11e952c57666d6c19f735291e58932634cf5d93e6a842ac6b932cd52cd2d6dbbd01))))))))
(b 111
(b 168
(b 187
(k 0x1fb3d4c51b47c49949529ce72dcd4f)
(k 0xb1bf498a937b18f98a7b6b15649abea394e3781fa04bb29c6f7297a12e4b1bd4b73055da6f628e71deec6c1adea78a3a6daf626d71f08da9f9bb98378ee2f977732c49bbd9df2f))
(b 173
(k 0x29441ec26d8822c8f25499ebb40c81aa2a29f33146c2e7476d90255a764fac69ba5eef)
(k 0x28ea6acf1b02addf0b8da0e968bb4b57358e273709b77a628182ae630b53636969fa5dcbc2ee6ea385baac204a96d91a3a967312552d334a5859de156b4a62db33440a949526281a6ebb2de0f27)))
(b 112
(b 160
(b 82
(k 0x8fd758d534526dab092aa6a629b9852d2cc5bae64d9d25890e970269f54a32aa45cd5696a92ef0593b8d63a91e53847ed36d495494dd2f5884dc465938d1f26d7a85)
(k 0x11f30994c53bc494c242a6e5b8f24ca72a495274a4c7790aa496e9ccbca495292a06b4a72a5))
(k 0x5ea7c36c9f7790a408ea3995303184f912a528b4c7df2968eb1314a159a1a76a7a04db40df211f5e985032a4ef9799f17))
(b 113
(b 147
(k 0x4dd1747d0313755a3b07)
(b 84
(k 0x98c9d1f50c26d02f91b69ba96a9a3a7c82e71771a96ab17e5e7e99a5909d6692f295566da0c14b2f4ea26294378f9569f)
(k 0x4751f4dcfd11354a365593e49a8b4d0ab85a3e8da3a4ecc4a292ed711f9791f09db9852b8c9b2def68ea5b2f20cc28393e28e4fc7d2e07cc7d4a979347b1943f2ad5317)))
(b 117
(b 147
(k 0x22f43439368ecbc26e7b07)
(b 102
(k 0x41c7b2ac8725e33a3e32a060d7697c9fa9305f19d4a669ca7382d66f529343f264937c95717)
(k 0x20e97837a967e7c8b798a8a059b4a268da06a56b9074ed1d11bb4dcd1f3f5266145c45c759e81de3ea524c952de0e0a59dc5c7750d85234952654d4c5f273)))
(k 0x141265064f51f2154a469521025b11f83a2e40a1442e6eef59b348383acbd071cd564b9ca4f99eb7))))))⟩⟩⟩,
⟨⟨⟨(b 82
(b 99
(b 173
(b 202
(k 0x214394b4bd45c4d44c5caee3c8824bd37ae97aff1d44dd624d90e3ba5a26d7a0b9c4ac4cf54d734aeba61)
(k 0x30ac4cd2c6a9b062599ab91d453d531fbe42a6cd9ba7f1529296a7ea3ac643c1c5865aaead253e724387fe4e932f))
(b 180
(k 0xaeae5a341d2f12b5cbe45de3a256bd2e66e22eb92f65e9fe243e5725ea5ee351c4e46144c5397a56e7c59429154b8184fa4d8544112c5351c73195736f)
(b 194
(k 0xc1ce6a6a5c655915998a8f1d41d352dea7cdc58952429732f)
(k 0x13f4bc54e3ab9a7e9aab2a385ddf31d4666222a5697b5f465479589c9b5592e5175a4624b6ac97a98bfe5ec54dc1ff515666e9a97b6348ea56853fe7313))))
(b 111
(b 89
(k 0x7ccad190f4b1a5a7ccbc4b54b56e5f074cc97926aba9691848bc6573105b95a3e9c965466667c849d6cf916c9b2c65f5d122499de4b8b67ca467e8f94b551494cf95848ab4b10dcb326e6657)
(b 79
(k 0xce932a4891dca7126779faa125c1f2ad6a98a2f9123e54e4bcac7c922b1)
(k 0x24c9b25c26c7b2d29c2b962538e63395248afc1cc7e4d9622d8be66a563394e968185f22db546749ab4b30274652e338ee39952126d505d19334774d96612b9692d4e85)))
(b 107
(b 181
(k 0x7a99ab8dc430ac792cc8f1fc1674f8f8f2a49c65ebfc5c65a9a925b49779ca9a0613fa4467a4ccc137615fae2a697a4784747cbdb4874d5e7210ef92f6b20dc7f19c8f2f69285)
(b 90
(k 0x2ba96c9483d45192a7394c44965a9ba628cd94abd344cd838fa3aa6a3239abe0d63cc64bdb391f83d2495a6e525398fa5b59)
(b 153
(k 0x16956e6a92a731f53489aae3992f374c410f57c4a6eb991e968e72b2ca2149789aba98a5b33)
(k 0x21c60d1d4cd1e30afc791cc4dd2b2389b35c852b47b54c7919e6659842a641cd363f90ebf2ce3e0c295a1d8f5dd314954f57c49c651d4bb542165aa4aae9f9694b5594955152442cfd371ce3f07))))
(b 95
(b 125
(k 0x1774b9ec44e67194fc0af1fbd8b6934bc25ea6b3a66479474ce334b11f3dace47bbc2d2c544ca60aea9568bda66a995d7e969c24b89995ccd4bc97478464571bd2425ca7530f92b8c649a3d0b1d)
(b 117
(k 0x4754b4bca6e928423af929afc754640af3f74ab44bdfea5a3a474f9549de8f22a1cc226b0ded69308f4ad0d67491e89aa63a7f9de7b)
(k 0x9135813d224b9c31d3daf53f464ad23c1b552a58e61591ee7e7323cfd48b34bf)))
(b 91
(k 0x8997aa72cc7c896538c2399523394219d2b4545912c2862a731f53248b14538f2368c26b9227091e4281dd32928c23538c855485b1cc7f0f46d184a944d5ad5)
(k 0x9592e0f9ada567492d4e731ac8f334bd1f2568463191e669de4b8e65bd334acbd51cf9539fa7b))))))
(b 91
(b 117
(b 94
(k 0xb23e9aa2a57d1cca32888f390f41474dce52f47daa2ca56449844be8a9891225f71a486718672a107b08d363e88e5ea5691)
(k 0x8ab6c4486b3547d3e5229b1471660e489f295aa4b9032b6d526b8f24481ea6d428f0f23b811cc2db3e97a4790e0c3155095140ca108e7712c77af522a3))
(b 89
(k 0x52539284cf28c329423a8f23e91226ca367ae4d7)
(b 166
(k 0x25a5c9f2a138cd72a4309b65c8e614532984b9549e26bab489038d2e8e984a16a97a3f9ae9933c13eb96dab267a141dd72a3)
(b 173
(b 75
(k 0x2b2914fd654d4a14652b0ad958f6b933ca3)
(k 0xa63da440f6ff25cef48966b10216e2acd4cef48952b48f2d533c162913d8fa3c89b1f50ab906aa64c2548a206156a5c6265aaea8e598f99c9c6a4ae5b65199e65))
(k 0x4643f67e9b8c4a65658eb552309b2f50a58942215722e49e36dc61427b2b4a728c28cc248ae4e62242a6975694e3c962db144b328cd732cb4cf)))))
(b 181
(b 117
(b 99
(k 0x993097ca91e48f0774c9fe30a44b91d4245fa4d9725e98c244fa3b97a122ff4d9727b035b0d1a3c8b21e51e17aa93fc61454fa4b03eb6f22ae8ca6b97e4894287)
(k 0x2457a7b2849921c63019eb64798ca9a586115c2727dbd8ba7b0e42723c4b8ea8a7f9721524b15c992f5fa9b))
(b 89
(k 0x266bd9531d13e7e8aea494267ab634a563dae42666d1a48704d9b5d3574ad7e3e8f22b73115774d254d40d251afb3a5a92ccd220a2dcf06a4afc7925a7fa7ea48a7cb54999a4496b1)
(b 173
(b 99
(k 0x1492e5354e42f50a469323eda4871c6b9b364d89643d140c2b1a4a7212c87ac99e65)
(k 0x26c9119c6b354b91dc7f21c9f0c2524ad24a9f057338fe30ab29b5f8f2509720f76156456c9739181a9af63dd2522b1))
(k 0x3545c8c25fa6c9128415930afd3610e671714891a6d943332f4aeb10c2a3))))
(b 199
(b 55
(b 117
(k 0x3ea8a1e8478fb1d549227fa6c51e3a8f90ea338cb9)
(b 89
(k 0x9156e0e66b128c267834893e519ab1d52c56e5b2b)
(k 0xb92fcad18430a726b8f244a5c5fa8c4f936588b92f5225711d669727197a36c2b49999a3abf4fd624dd1d4acbd51c4c26e3a6d90726c9f36cb91ed62678a4cb5355146533d2b4fd471f)))
(b 64
(b 99
(k 0xff2e46512d5ca9232c7c9f12e8f9728f21c4d90e3c83e91cbd3f46326c8748942c5)
(k 0x27c5e92e508ef4f9ec6b0ae02be4e3a91478ca5e9f20c31d8982e6a93dc754b55cff62a6c25dde4d91e07b2b91f2d18d1f31656b9))
(b 99
(k 0x36a5bab2fc4c9b1f491091184653199eac93f1f21c2e5838c84391e3e54a568f11a4d8a8bfcb93bd2b2a4bd4891f1f4a94ad0ec5)
(b 107
(k 0x854cd24db04fccc9b3f92e0aead1b49943afc495654b5074fd5d565518fa4427c6921d7e3c8a22b72d47c26ecf3321d574ad228f)
(k 0x2b896d2d3e469523bae44665a4b666899fa9fa6e8f815e3e5492ed52f46709166a3c35b163a9b)))))
(b 208
(b 55
(b 99
(k 0x17389cdc2a58a4891e4bc744fe929aa8f1f)
(b 89
(k 0x1354fcfd57d253e56752c3e56724562a5ccd3127e5f9f26aa969999f1d)
(b 79
(k 0x4fc3f4b189ccd315ccc548d1547c96a3eef091629627c92f1d)
(k 0xacc7d1d52d1512d58899a163a919226292d51d4b48cb953515c799c14f335fa924f92298a2a62d9c2157e4895a6281f58abf36ca94d8ff3f))))
(b 99
(k 0x226cf1e53f4b4d72a498a5aa111f9fa2a6265aa5a6e91)
(k 0x11e509cc479aa509b65e98a539eccf1b650966ac98a4499e0d53d9ccc513391a5a98a3cbd48a6c1cd4e4d9524b5514c542778779ec9b23d22b9)))
(k 0x2267b3148f11e5699a292e94f87cb8d4e7325a9191e1232d4dd39196b299a32a689cd351f48c8ea7296d658a272a92852d216269b1499ca6e0619cab5374563e98847a45472865aa3)))))),
(b 130
(b 175
(b 117
(b 156
(b 188
(k 0x27c469023a932509676512abf94244ad68ead425622a38b6b0d040ba89539224a9423b9022b840c7d1d19cd623e7716ca13addc15f7b27e3e93)
(k 0x5054d4b52720ca091a4a8ea699265f8a0d6d1f40c6f48967594944e6dea08286ca2f4b53b4955151c2562341c68b19ad438f92715126488751b565508add654d5051560d2751d2b21))
(k 0x4aa7a92c442463253a7a93a423a9271d45411273ac8ea92a5a2729f535311d451e77254b69624b4b32d114b62a29a932ce4309))
(b 105
(b 152
(k 0x12f41c7527515394449f4553d0b2c9e72a291d2467a49a82ff)
(b 112
(k 0x159534a74949f4d511515150a2c165e4fa868ea1292a22c317794a6292a6aed)
(k 0x1fe914f54d4d4558ff84a226996a97a628fa7c9317724d73594e612b633fc894fd562a2ff6998d4bc2acd6ff4249396844c94953fc938fc5505)))
(b 99
(b 97
(k 0x96c9ced49447d87114bcf73f50301de231f49c858a927204952fc8d2448524dee47956ff)
(k 0x7fc0d051055e94e20b45768eabb27a1bc8f2f4931635ea4f2f7f96af724e102ff4b4c32ac894bd7a2f8ef15))
(k 0x12796c240cef78ea9c8896a05b9da5b274fa3e55a0aff07fc55099384f6629f3de2220d278ea0acb04fb0c951d64e768952ca7fa7a84a6a9f2ee22979268ea0ab3))))
(b 181
(b 167
(b 105
(k 0x253054ad15250bba69ee9e99692a8a8928a8290a329eeb4a4cb4aae65a4ab2835d5cbb5965a06f85a3ed32f425616aba2b0c5581b4ee8920c872346128c93245ee2b77708eddcd6ab27b1f4152aff)
(k 0x4148c8de4997a84b449f49c9e9960bd9fb0e8a2ad47214bd24d1f56c37a85fea3))
(b 159
(k 0x1091252553f24d863aa130b3b4ff4c44989ca52a68ce8920d5e48956508eaf7092bb52e127250b2c84f24ab0d465f91223c4691e3b8b68fa164990ec3424ed2b49520c30e4a0b2975165a94a255ebb)
(k 0xaf8c9fabb42427a53d8d3f2ec814d5253de56095698eea768a4f0b3fc5550393a9e7e82ac956194e4d90249cf6169885399ccb1277fa8c32cab3fcd6af1d55324def1d)))
(b 169
(b 117
(b 101
(k 0x2132b3fc69a9a505fe96c744e5a67fa9b43)
(k 0x136bb2bc2d45ba6aee3a83ad357712b4f94d8a9ad1d50bfd31151534774d52d2ee76989575bd8556cbb4c54b4b62aed0d6a18ea535253fea65a8a9a4b395353b4acf742d314a5214b62b09))
(b 105
(k 0x35a132b1597b97656c75213b44b52a849ee688abbddfe85a3e93a8a929254b50b4a51f2d58715)
(k 0x1574d398b72729c5354e659671d4245d89132d4e308ea4f9da619667ea5c8496350cab7baa61124cad4952ae2ad1)))
(b 161
(b 117
(k 0x15d6b24d4742c9f14d8a8b685a6a8ead54129a3a9667693f530975582aa84b52ecb37693e53882d34eb77)
(k 0xa6c1434d2d4155b0b23a6abdd27096a0a8b598abcb5a27ba4e1bd2d4ed252d4f742d5e88c549f))
(b 171
(b 217
(k 0x24d670b2ecf7049ace2a7baf4484dec513d85912619da1a696a548d1869e90a96a242569a9ea5a93444ed8a94eaf)
(k 0x1574ecab88aabd0b3debe9da4d6749c939ee0afb5d5d278aad429b1525eae3164e8890a5e8a6c550b30ced4455f53))
(b 146
(k 0x35d4ca1946049c7d2b4562966aba9b0527c3169aa29464fa225d84150f455dc256ee629775757a9715)
(k 0x62a0a8f94f253dc6295ea2c55273f511093c157610a9f3f505858a69468524d052ec5de4e1172d516865a9261162e96a9524c8dababe2ac3)))))))
(b 175
(b 117
(b 156
(k 0x4f96ed34147d474e499184283391790249a3e91)
(b 111
(k 0x41c9d1126c3f24c4656a88c749f12930ac2a3a0688923092524082da6c419163c8b6b54a94148d344d912568c2092770c559174934aa8214d2ec252339)
(k 0xc253c751124c94a6a9696a11359a2a22514a724c75444a0a467309)))
(b 111
(b 152
(k 0x22f271242d6ce30a731d444b70715291e49accb1a22a4ab2282adc2477446724990291)
(b 112
(k 0x5356340d3526b1d27c978c240cb4b3)
(b 167
(k 0x29a7fa73512942054a4d8a6c650913924a82af4acb41c4874a8ee912cc3b65a6194a5b89b5983fd392e94b6f489029f)
(k 0x14148c452d2cd1916a25b0940c81444b6559094c5174a54530d03272aca5256539534e23489cca52f534c240cb52b27))))
(k 0xeb112249322cbb176ed139255032ed4e3896a4fa2a88848a7d597f848a54bb2c6aca5315619412ed31444a52d5daaf)))
(b 111
(b 167
(b 180
(k 0x910854f95e7696a9529a812b64b9869ca3e68a1c54d4d9cacaa094a489a234aac1dd223890249863206a20ee791c4b32249376d6418586bb)
(k 0x15f4394bdd39095c2494b0d318591216584c2e727fd144082496aa290a95204b3316527fac64884f9c47918485246734d))
(b 171
(b 117
(k 0xab25c8318d3109b5992317040ca6eea9a82bb10693)
(k 0x2a33550d4f4aac2b6a929cc2d2d5654d12f85818cea912d662217779aa4e0c240ddd272d44ad2e5a9126394bdc12e811e656429124991e6192981a22bb))
(b 179
(b 117
(k 0x8ba9b773a9754114e4fa053909784ad44d906388c293)
(b 97
(k 0x2ec494b4b34c4c4a4e98ab29ca449c8ea4290238a130b)
(k 0x22e61272252af4c5590e6b1cd45d65eabaa261c5d2785a554d1174890a2526142c45cea912d52a1854d58c5b2d502f70a7308b1a046118d2743830c2c81534ed4ba22bb)))
(k 0x2537b2059f58d4f03aca47631ab2b2c2c536524f82556b4d6292657840a6d114b576fd4e553))))
(b 117
(k 0x1d46b184892ad390ad68a56258b69c91d559294b62b094444092256884c56728bbfc1570995a2a7f915224ad5a9365da22ed)
(k 0xea84bdcff3b44bced29e167b976499fa2c66b3dcab8e92d12fb1a9a18cab2ec9f96b0cf724cff8aabc4bc8158d4e61a3a2451d58d532adee0a7cb55ec3204f78a9fed1)))))⟩,
⟨(b 94
(b 108
(b 103
(k 0x1a45b2c409e918ba0c630c6689fc9713b6aaa6ada96296c33194a7714b5b92e93)
(b 152
(k 0x754a5113fc91355331336a93649ac4a0996a5a3a8b9fe2774199a7d35106319762edaa50926083d5927294d69697)
(b 110
(k 0x9a6b22e95a465326c633fcd10812dac4204ea3b8fe488b293)
(k 0x2661b9529f24c45d0649a5c319621c9127f976688d63f87fb2cb138d26162cd1dc530e4891ac7f1fe2fa4e768112e358a6349fe2d82da7c97588c649a749b))))
(b 116
(b 103
(k 0x9273037398c61f9060e39d94ca518cee9d284970734ea76318188c3771147152da27f)
(b 89
(k 0x267174a52132c252b2dca1224770b13293a5bae6ad9123bcc439a764e9526892f2512e14d311dd22248fe6591250a36f70a98ea56a5906319623f848d0699c5c772ed2223a772eca14b996719a349)
(b 93
(k 0x1dc45cf2122a52a6928e9cc474ee9d0acc5d4a252a58e9620c71720cbb1cd22f7)
(b 107
(k 0x67344a9424b73dc2e717274ce9d96e68849c7f174249f39a44e3)
(k 0x12254a76533440928302f12506378d69118dee688cb31c7752c6b3d56e0798ed24911fd1b122631b613d228d9aa3e94a1f8fe834ea9c73)))))
(b 110
(b 156
(k 0x22a731b47509339ab68ba12cb1269d2caada126551b3de9a0b69323c5318c6f5da2e91)
(b 100
(k 0x8a9fc9d2c493)
(b 76
(b 196
(k 0x6123c932c4710633b926588e69d0fe538c68d9a21dd363987b9fc5b5251b49b2c4ccf7aca929ca2218cd15ec732c493988da92a3615384cc51b1b64291)
(k 0x2741ee9dacc5d314e47ba4a98a449592639a2e39517564c724d21489c668d74a1))
(k 0x13e499a2369034d02d94c9f1cc9b2ac2d8be39ac493a69ce91))))
(b 112
(k 0x7323ca1194814ec14c9326cca534a53fd1ea93dc205620c2f71ee8aa847d194815291e7fa5c29acd398c66892611e9b12e399ee47ac5fe91)
(b 107
(b 123
(k 0x13e7320497284953fc1d52231aaca5424670e3849fe8f03a9ce2e71a127f94b13)
(k 0x29a49994156758b9332ae9a9116c732841cd4249a4a9723a368acc5c934dcff46d314e93105b3a94a26c5c9320649a9aff48942cd))
(k 0x1092ca93328246123b8b74d24c14d024b8f723c93658998b65324d227511e955383ba743547d0eedb2053a24d234d2a55d25556508971ac4e8f24b92254a0c730734e942ab07f558ee32a4d4ac7))))))
(b 111
(b 203
(b 180
(k 0x122ab23491a74bb0aaa1246959aa2f8969705d91a52679f442c555b8ca4a97667cd42ae624e9023b97650a96122bb588e648cbb2865649)
(b 162
(k 0x31c2de6aa0a92754c45249a3bb0ca1)
(b 90
(k 0x69618e64ab1ccd2c4ff0ca29aac14d02548ae508ba37956bb09d29881c5cbb4954b1cd6275)
(k 0x1bc332c44b2ac41a8413a67a34bb204ca204bb36ccf275fe126710cba4a05232accf4a9425b11a5592a4e8e233cbb5349d18e67902952d94211a40d74cf274a1142c30b15dbfc9351))))
(b 179
(b 194
(k 0x1225358aeca11d44d4be3ac5c5473ea592eb9b0f23)
(k 0x12d176918ea2e8752566a16d2324d35448e20e29d14d63a44812a424aeccb6d12396ade8b9234ba6a94b07250b613a5b9a92e50926c19fe3a976cf))
(b 195
(k 0x17650a46f70495dc94b133c548ff534651d4931cd76ae8ef03)
(b 187
(b 158
(k 0x2c5765f0db25d44d51cc7514d63a120eab15d9aa910758ba62e3)
(k 0x12349a6942f722f2538d23029c8d2271d0d730b14ba5aae8fa9acc422e714892320cab4ccfa45d51c195d20d832cf332ac922a3874cd6760e6b09))
(k 0x59eda8d99e509ee92a068354d43262a19090b6b8e126546c5dd242ece671c0e66b108939a62a4814d236d33d49a1a4a81b0e151a4ead534952d5ec1266292a9363216a49ef434ce46d1)))))
(b 112
(b 90
(b 107
(k 0x730da423a8be1d11d908749d4e6929fe5303d1ccfe2a8ff1cc49125a5a66a1c84ea52c0c15d2e2a84bc95314e4398ae2f8c633d244ba3aa6a67213aa5a9b)
(k 0xa54bc745ec5b4b95613d330a51de063fe4a97a598ca587a4940326c6f19c574b8f6298b6d14aca90514d9423792e06a1e8a237a6ca129696638b673))
(b 102
(k 0x52cd46d1f49740c498e67f1295298624a6541e9290c74a1)
(k 0x40add5f52c5f2850716e67942839b44fcea509cc792420da591247531d2b6da3a3c91d09b689630756467081d2cc6d531d2b16d02136756781260ef73546d16cc74ad4297)))
(b 107
(b 161
(k 0x7568a6655a449d32c38e6a092f75753b2ad220e691485a24e8c765994b71537199639c9424299a458e1cda24ed9703)
(b 168
(k 0x13b3dd2b07597a0e63d6c52a86958a9246626538c1d56e6594a9b18e90c9432d4a6392a29ab74ed226dc0c0c7b1a168e97d5214b5931d074893a2948131d960e2cb25c278e66892e91274eb49)
(k 0x68996bfbdc9b1fe54997250ff4899654d249698654a4a4d8eb3140c5b842cbec726d523c89da966540d1d075a5a6d9693)))
(b 110
(b 123
(k 0x14a8ba4667204c33fd0916ca1244484934d87e5099675)
(b 120
(k 0x9f30c930774d93aa58a59fd26399d4c72845b)
(k 0x499d4c313c4694a638ea52d2b56e6a248c7450e64d94a31ccc638eab6987213fc998c6398c75ed2141cea2d9560b6e57fa4410383a4d234254a299fea9)))
(b 116
(k 0x69299069d04d99a446325cd114963912225a28b8ee1c52e031995a2731dc8322e9748a944baac6394a6695620f491c47d3492ea91563b8e6a1)
(k 0x65418a614cd226611c8c48cca834894249852a0c5324c95285961072340d2e14c6152c97558e6212950918baba9fa12a5081c25068e8663990940cd34d15b534e62f86540d1d5292a9328552c7))))))),
(b 154
(b 111
(b 130
(k 0xf19ca4481224852b5451670b28abb)
(b 123
(k 0x216a146485224912cd09)
(b 179
(k 0x10b27aa6a7283c9cbb2b69baa2d3b0e85adebbaceab8e2578535253195ca6c1caf93cec4ee6e8aaae2f97a389091517fa8a9e954419c4956295f2f)
(k 0x115a6a548b1d45dd2547612978d35356b4352f93a3e08935906c52551542e3263))))
(b 126
(b 179
(k 0x5c52a9cc9d0b41d29053547698aa16838c72f2ec4f5070fcaf22d559ba125d56d41c279173d2be4f3b)
(b 186
(k 0x951279ba929ed35756357d5955d555253c56d4ed0b1127891abb)
(k 0x47495092c9d96aa92ac54ec495e2bb0b1c7e529eb7c4664a4a9be85a3a9ea5e42d1b4950d4bd1d9b925535433fd574753d4bc9ea4b7193a6c92a5e9ea7e8faaed1)))
(b 101
(k 0x4c4262d38c8cec50659feb8c658a9b22cb308926d662b7094dd1f13752d0947cc71962ce44ed9684815d3b27cdd3f47d093fd8a69d0d21e4f2b24a47a3e8489c98b3137d3f5150b8caaed1)
(b 156
(k 0x2562191229b315253d2b8d7274748f2f4263274a9621313ac9d1d47d37629be68d4c6592a6f96234c9397a69a346326cdb344a28eb2b62cbc1a2578a81c6b33949545629bf19)
(k 0x6fcbd2742d194ec2eea7252da7889dc2cc592aaa13969ada8cb14d1a289ca6292b2cd12cc4a4c265a564bab298b14bb42ceb09)))))
(b 148
(b 181
(b 117
(k 0x11aad20ca11c4db11a4c931534a120c551c49b4e976579f41fe8d8487726c514d2308e2db40d3a5d972d30c20ee30a34a2a6339484a2903034e9b65caf4d1)
(k 0x17a9d35d5725cd12542dc9d949024c92250b7c48813da2856b9a67f9424bac4af09b4adae9c92e1af2b5c942bb))
(b 163
(k 0x12726211a9ccc44c4af3750cbd62a56ff344bb05ec6662958a6cc52b10b3940e4ed70262634aa9b2b40e4e629b6b9)
(b 199
(k 0x286dac5030cc4d31acaf62bfcbb55c8918ac1840a6d3747d275ea7268881ca5254c53949cafabb5c4e57651820d55b4984db0bda29fe92ce58b090bb8198a8f83492240b14ad6d9a2b9)
(b 169
(k 0x68b7d31285152c4345ae5c9573fc9d4e462ae50937ddc1c4999c9226b9765c962689bf65031c958a1316899cbd6b850b6d7281)
(k 0x11f068cde4a95972df42455e6e57a4a28e125cc544ad027fa129cacb2726e5a53f2ed2b4550f6ba725c92b08192b5d39938952ecc51391758b650d75d98a68a4a6da06133b)))))
(b 130
(b 181
(b 111
(b 112
(k 0xa67d2a42ce9a3ea1a7ea3c63494ad20ca1139124ca8eaae3ea560c33912545699071251d13996c2d0a89)
(k 0x42a04ad3dc9118cb30fa1a53a1f8e2409121bc774c5425eb140baaf448de509023e9464391e11e5e95e6b18c6f4290734c65274ff2132d474b30653082ba8d1d42d34eea9))
(b 96
(k 0x34a16b325a7f9424752b57a62071578d345699590713b8d281b4cf7114a2a632b2042ca2149cc23e8ca7eaa69ac5)
(b 86
(k 0x831dc42a5a85aa4552449528cff34cd117b53569308924895d34c952bd522aa8a50884a9aa92bdfec5)
(k 0x4569a57aa545204952c424f4d5495e10ab3474975d96268893aa4a14c5452ecaf5a44a9668495e489ac5752aa2a5a7f9858aed))))
(b 163
(k 0x969ee69a25311a6948d393a428c93aed2cd0f27e1668593942ff1ee5083feb6a993a3224e3baa469314a198894a2527474a13b576b9)
(b 169
(b 199
(k 0x98b142bd5225aa962a76588af7fa126b25c3fd8a969eea290a891621429cd348ebfd8aa29ee9d3442850256c3bc74d120d3b548a8a248f20cb321d761434498ca127250a0d8ab9)
(k 0x15331454a14e50b2c41518aae50a92a045791250824d6cfd2c5da9c840ac53a112bb2a481314688c6d3cc4a69fea14e57377))
(b 178
(b 199
(k 0x15d8fa9b1d12757a62a690a84bb4b349429a954b46f629a658a74212774e95a5088fcb4d328cb30455344a51a15520df1f4253b2bc8f20d76b9)
(k 0x4e42ed727b98a5993b0955d4d494ed049e5b3b7693a27657cb54515cb3575254c54d5cddd1d))
(k 0x25b534ed372be3a891274b537a9a76ed2a6455532ecc52b6b28bb3b9baae85840d342b63f549768fd4d3121e4eb9)))))
(b 124
(b 163
(k 0x775ccbc2758abd044aed8a519523b88540d3b4ad73370855898a5483baa50b5c9ff190917f8a6aa50394931314bb76a1620c992aaad973290f7addc44898a599624e8b9548b95dd367327)
(b 169
(b 186
(k 0x13b4c50b0a95ca625da1353474b11728e8a6ae5092ee76275626f115a6a7e5d8a998a132f)
(k 0x2623aacc8d13197a74a7424129b2bdd662448d2249d1850962d54b9236948be44a3a8486f0cc5f1dd7218a9d2cc9125a41a3698ae50bb2aa462a424254d94a1703))
(k 0x26e6122572a93b4b4a632f)))
(b 161
k0
(b 163
(b 111
(k 0x3169a978a6cdd3b5646f9c98c535274644f4491e34c0c09e899ba3a62a3e2728793889285398c810e76b342d1ea9)
(b 126
(k 0x1275a69a96a1ec698411b314e6329ba5673137a6a56b1a76a98de3184e69b3140e322069ccb41467283a534d43e4e85)
(k 0x9cacc4e66e94aa4465374acc23990aa70614652f4dcdf214b31cd3646847acc893150b4750718552ed)))
(k 0x2aa95cdc85a4e469ae6251d4fd273b676b5a051923a0bd39a05296b92e5c88fc74ed54d4c8590654a3a8f85798cb9959632f)))))))⟩⟩,
⟨⟨(b 103
(b 100
(k 0x7f19daea12b459234972541a4974a8e64c8aa3f883a9cad45966752a435ce685966578fe908859655289)
(b 155
(k 0x1a71d30a5499534b3095569660e6d390a24d715a8ba1605f30d2cad1dc234ee4ab2c97a97339a9592669fca64275)
(b 67
(b 195
(k 0x990bc8b2241424cd34ee7f2549703aa84fe3992e5f)
(k 0x5f3b2b52f2bd3717d0d05fa3a6e86833e1caf41e460be1f2be77630a0e1eb69d8be14e468aa8e2c6ad9ad5f1d04b17c730f8b995a5f1ac733f84a9ad5f33))
(b 92
k0
(b 210
(b 34
(k 0x4c9de820d715409f6ff0815bbc4a934cb31217fa2422eb262932598be7b92e39873264b717d0265a1675)
(k 0x2cd3277284a906b838fe811e222a811ac8a8fe249ddfe548b28d34c265fe69a2419d8712c9b9fcee629024b8d60ee67204972f8e675))
(k 0xeaa1184a90bc992bc34d8a891bc17a2c932cc234be598e60756b8c24997eae2255e77))))))
(b 124
(b 86
(k 0x4abb5171595496656a42309db3536cfb0614a93e528e65992e0e71520c6b1eca52347714536aba8eaaaa692d5329)
(b 92
(k 0x121b99e5693f47701dec66b1e8920c92e7f1b41e64294a668ba162d8fe368ee7529c3f8ee0d61d9fe6614576a0e4625283bb62a64984a9)
(k 0x16cea528f254a7c1333f9b55a40952970629adfe538da0f6ad1b4fe8d)))
(b 117
(b 167
(b 195
(k 0x2fa7598c1cfb46d655144c5424c92a4995244d3521)
(b 74
(k 0x125545374ecbdaa222525b4ca53f51424d1d1b9663a9e213e46bfcf10be75b4d04265163092e2f8e6016533f81ba0c794985f304952bcd74d)
(k 0x15183a84b72a4418d68d2542a517a688b1ac7f2a68222c5317c7fa283fc95375454507f5095a469524ad071a949140d72f4de9a9da8a1377fd055151523b19459f8a6cdd296cd0d4ec9348eae5b)))
(b 175
(k 0x264ad2347b22c7faae90a4a41ab6095308e62fa0d5a7540c309527f9929ba4c30f2b3d992534ff5154b0694a8fb59cd50689)
(b 119
(k 0x971f46924c1be714ae6e86a3a99254b32a4fd0b39d93e4aa4289)
(b 207
(k 0x56a342a64aa586156a0d3711c530a69513b4192a56861485fa8b0df3f9524995e598894a84a6565f2bcfd3c55a6b)
(k 0x2249512a448ce4ba964fa0c6b0955693e5497cc3a529ba42a3a7e86a3a29a98c7521a583aab4951323a81e4f8fd02cfe8324c1827f569aee68b)))))
(b 110
(b 100
(k 0x4ce4a83265234548d0d6971ec144ea268d6c2a2c2963b8a8f64a43d459fca9)
(b 148
(k 0x12b49458d267b1259aa0e5694d494ad94ccc24e3b23054d6526132714a48d3f9af1511d4987fab4fe6b97e8b)
(k 0x4c9dc932844c87f5144cd153fcc5f6b497eff173498fe5087529c7f1c47d114af24cad174a925e52204970b8c64eaa122e0e0ff350373a9153fca532df)))
(b 152
(b 100
(k 0x284810f610359999161bf4d505454862a7f2d2aca0655d3325c38b2cb394a622b33350535909d4658e64a6425496689)
(b 160
(k 0x7f624974dc733a9aea89daa6a84bf0771d523ad8f25366e1d6065a62a95)
(k 0x1637fa840eb2350a6690953352cc6591a2a87332ca929dbeb69660b49a46e952045a5211deda2c67325dbea11063b912538691cd42b33aca40ff418aa52659525f8a6b2d033fd334c52adb)))
(b 82
(b 201
(b 100
(k 0x459d46b08cd44e6449964b92458d253996c418d64b89ac8d294ed414c55940d4552c8924a98a531539b5c358838ec5f1ad2599829b062a7f)
(b 78
(k 0x14d514634ea1cde2a2aeaaeaca54575a6cc48a9b6838aa2b5e2a69bf250a745875918e6649af35)
(b 92
k0
(b 210
(k 0x1b48d15498a4a5390650a6eff12e0da7332c614c8368b69f22c975f9d4a90da1b532498c245a2a3f91a65952df)
(k 0xfa8b3040b6751adfe6fa9a7324c1b512498c25f9ae5f135a5a6e2d9354c4ff51646253451e2a6cc51b8a89f20c5b11c772a4c11fc6b0da6597e508df5497efe4d)))))
(b 187
(b 100
(k 0x29c6b16ccb0d71ac6e1af03225159f9cc45a5ca9)
(k 0x3095a5097e06b1ba64ad398bf65845afca118d2e750928f4e66595234ab281830a0c6b56b7c8a88a9c5234cd06568f62d89961cad3594e3bbfc2b4773c91295))
(k 0x7529c931ec7714ab18e67e82f9ec733f66664861e6a929ff5152d4542e466704497c8b998f664a5c52916b19fa3992f52cff0ea7fc1e667f)))
(b 173
(k 0x98abb073ecb322d414a5350a14695adf1297ea0e951754a9161fe4a44a9455c7b9aa5653c37e6a92a0e98d5e46649fa48d2952ec69d8b3295211517f94b070accd5aedf42e6673)
(b 100
(k 0x13540c6946507454516068aa0e929354950342dbed721689)
(k 0x20e548771b56322a3bd2d325f846bed5aff106569120d6ad20c9f4c9dab311a34824b336bcd54b4ca06df1b64997e4492e46859a0c6b16c6d4c8a09b53542d4217c6d22d354a50b18d5a75))))))))),
(b 111
(b 163
(b 154
(k 0x157a6cad234a49f0952749155e7b0b2ec814251d04ae1d4d9ca3b31)
(b 165
(k 0x21749575234e47756d5550529123174f43484d51f872f519a19765a93e6267228e7b2eddb31)
(b 77
(k 0x29f170b598a6e94a7aed1314a62e8aa5b0948c40e5291a5a98929828a3c549b245034d0914a93148d5b224555a8964b5234c4f64d4f74553148cb34984ac250b4c55739)
(b 66
(k 0x3dc12b397b95a4e90296c250b1a4919564d5150fb0b2053a449ee11e488c75b2ad4748d529304ac2e6a54aaaa6a5a0beab2b4a99494ebb)
(b 55
(k 0x23b314a44d617031c45db0d23098c64ea40a6e919769b0917ba6339)
(b 220
(k 0x1ee89254bb095274be812a429a8ec5c7e9127a9aa2a96a162749b2b495989a44c61659956288d256842ee29314469488ea5d8911549d4b50235)
(k 0x22eab15d0b2a49d2ec811318ba464ea7aa6a5a859767b131489025497a2af354f52d4e61693)))))))
(b 175
(b 91
(b 90
(k 0xa3a0c891f4b327c770653baa451e9ab7a3a9b0acc248ea49f6c328208e351dca88ee7b9554dac8ff7d8c339)
(k 0xab290f2a91d4bb2549d0a9254e628b2926d3a711a40b641d353a54a042ceb2a292afb1292568a40a06515527da727b97661))
(b 109
(k 0x254811a47b22c29b5b2ad3a4593e16d365498c8f0614a52a4f936409fefd0ad3191ead9f31d0228fd56359164d91e4f902731199c91ea39f2a6a12069a6a726114d93a125f26d2a83)
(b 97
(k 0x95a6cfd1cc4b2744d8e68124428aff25656fb)
(b 103
(k 0x399521ccc22889634a54830e234a740c652288e230a2412e1291098a8b2b7f87fa448925672fb)
(k 0x813ea74892eca90fb8ea72a6a6c4085523d5a5987dce522389864192a2228920c911dd5220c42656811c51d2444b12ba2bed3a7b)))))
(b 169
(b 179
(b 91
(k 0x1174b5355ed455344e9d4f94e45353a618e6188aa598a69d4f94e522449775105b5a9561f9f25e9845261698a72a29f2fb)
(b 109
(k 0x30a0c69224552b4a92745d8d2308c67da229727c7306916c4098c710fb069b)
(k 0x3a8e65b245092ec26d5a4f9524e9221769b2449d4254d185021d4ff5349d3e5397d98c176752e8731a49ca8a89274831fdf6ab)))
(b 171
(k 0x1392b4bb2741d4fb5bc7e5ea6ca90663f906399364bad49aa528ba8298a721f84a9cdf6ab21639aaa4d9f661a52309525360625e7293)
(k 0x732ac1dc6926e9627ce655ad45da3e94a622974d3ee729329a1594a52a4ed356a7d834ad5173ed56565414d5434dd292ab4549bf463)))
(b 154
(b 171
(k 0x14d4c539262ac826e4e3f4dc7f1ccf9b5976b5)
(k 0x2ac93817e967e8e76b5a8f6afc54634449f4249347c4d8c6ac826dfe9f3e68e5dad60bf0945c8b28b3924ebdd1d0b5589f24eaba9a84a17471cc8a9feaaa8a8ba9a7cdad6b2b))
(k 0x129020d76ed5a89f425271505d8b92612b312046104ad1cc244a224daeca924d6b2b)))))
(b 103
(b 171
(b 154
(k 0x123394c559115a0a6e95c5c2743f56a92a886230912389aa8fa2eff)
(b 163
(k 0x153092b5171a498bb424eae9bcf4bb)
(k 0xe6ad244d5048a34b598a7a2d5699aa16692f425d6abb0b5ab9fe13a613fcd639abc57a62848ea5da724b5314a5174e6a60d2ed2ed6a123594e50b3b4ff18527190e65495a4889ca44a94f6b323)))
(b 163
(k 0x910308e715aba725493ec35a49313917c9154aae8aa462b53f45483d5ce709089426ae9ea72a6a62ed)
(b 155
(k 0x2af014a54527d190e680a169abb4a924c25b598ca2a49a2eff)
(b 167
(b 156
(k 0x13141d59525414e5271279cab684c6456493a9a4e0e76f20cb5232caa4e729dc8c426feaba3e98ad6a38a2c8d394c51fa98399d49d20e4efb)
(k 0x2aeaf4ed234e4972a49324e96a0e8c9268baae8581c6ae9542df67315b96a569da5280a8aed15b91a76aba8e2575709d94a62b1d15174ed3f416a631b234ae4f09))
(k 0x257074f476ca54d4e50904c526a2d65228395261a52a6a7b23)))))
(b 95
(b 163
(k 0x489dcfb53448d5245475246aea6b0c8c9066a9f69e926489524c4bb3ed5a82c7424d7b55e76948962c69ea8ea1cc622ed)
(k 0x937fa3a408c7230959a52ea29ff0123a22e913b5292ecfb8ca6a252bb45e0220cc30a9acbfe46fd))
(k 0x28ac35793b0148c47dda399f686ad51127cff13b35a2a86a524a51d5a448a2aff2046191854ce5070a996a3a152f920cbd274b39c856e72917f98683c8ced829f693))))⟩,
⟨(b 146
(b 163
(k 0x47cee7a4aa2aa913d54942598aedf5355c62e8aa42c5234d30fd4ad155a922649966297a10a7b5491af7)
(b 175
(b 152
(k 0x4453e57a84d329c6f2344457a379265393e46aa49513d2aa5a549112a5454a996b5)
(k 0xb2cb5355341be9a9da6a46a224b51147d3f3134c34d7229a7334d6a56aca5496657a3e1dc4fd7aafa3e5ca9a9f152229a64f92aa6ad65b15))
(k 0x8f4c687174250547cbd1455353182a222873b4ad4f5162ec5)))
(b 111
(b 97
(b 187
(b 95
(k 0x8cbdd0aa7042a06334f1dd370b6858ae8c9028184295c7116e572f)
(k 0x535092e69bb4681840a249312f8ba129b8e691926653ee868f0759b94a40d0a348fa164692145b44a9c97a6e91a9aa7b468aaa677))
(b 167
(k 0xfb5ea1e9a8fc65113c547424770eeaba2284a8685a3f23)
(b 175
(k 0x14d4252d464a1a9240c449cc7c69a5a98911a18ea9ba130b0b59ba72a1a3ed492b4254152429713434f622f7)
(k 0x11198853a233142d214e4d347e3247d114665f430bd41e22515392bcfb29e98d3632788bd5ad8354c9397cac77))))
(b 102
(b 109
(k 0x12b4251f246b2a928fa5b313f48920e69a9a8c94a1a6892848f02ac25a6771f646f7086b4c7d9cabe2947d1de9b1521e97a3e3ba3aa6a5a478890f4bf4b612107191de2a089699dc9321c7d1ee6f3b)
(b 85
(k 0x1ee630d14f98a56ad93607d42d362a44c6477312989264295e45d1210b312be723b821537194569b3b09e858ae318ee69869a9c8f0b69b23e9b9de772f)
(b 91
(k 0x4721a26e32cbc7b1ce7684a0a91a3cc917c47e4697832a6c559d9dd15)
(k 0x15c2768f1846386912a6a04770888ee8f40a8a8595e52a2a6f17a8891637a762329b916a7c451f4254d47857e12bd4453b42d3725b1f3f50d53cee7b))))
(b 152
(k 0x21d0aa71dd023d96a44afc1bd4e43a44930429dcf64b4551072a8fe754656aa12621bc42512a6a8a96a72b52bcbd91a3e4990e12331a9c8921caf13b5a90e286a731d3632a5)
(b 162
(k 0x29c872d493091acc651f475226721669da4ca726d052fc89979dc2fcea4d89797a918ee5396ad34b50909dc5d1e752255a1373b4bd234254a81)
(k 0x43434e72a6ad414abd988919f684a956a8695a49a223ba3a8147caf)))))
(b 161
(b 109
(b 167
(k 0x13b44cb45665aa6926908c3232bea6bc4fb)
(b 187
(k 0x1523991e5392b6312d41d523a8c28892a8b0959ca0e2cc954e469a24a59a8adcd53140e9a1135724c8f1de5b23)
(k 0xa91d495152894bc6b08b8685358a7729cad47d2d2f647310a38e72d34e467dc2c1dd3786a6a2554d11150a9a754b44b552aea72258aece62265a2646f7)))
(b 97
(k 0xc5979e27dd0c2b6863d92f448ad538ef3b3f51526a13b59cd49d8ef2d3c6c264877314c99c862d453ba68c54b4f7204f12774d5382b60f313dcea1691e92d5489236996813c51323)
(b 91
(b 117
(k 0xa19923984acd52d23e4690a9c11e951b4c2af13b91a2a82a8ea6a4297acc21a4b4bd0532a6e3ba2a0ca3b9673541cb0cb43bd36462f7234ac2d8f74323b0545676a9)
(k 0x23c772468fa5a9fa0a57cec48caf9d9a68fa5a82c2cc9123214955f95ef70ef15))
(k 0x5798aa690aa9284ad1bc40a9c754bc18d3b225523da2a0574c91aa71ed8b0d))))
(b 101
(b 181
(b 117
(k 0x4a99c6115c9f1d656299469b46427e6225661484a928d268cd0c5150b9bab68f8aea350b34d45518aec2d4d5165723)
(k 0x48c28691a3e6278a1e969a625936a90a1a04d33595e96ae614b1f34c61919370b))
(b 171
(k 0x96cc464a46263233249b8ca8e9d8c94ed4749b14b547c13564c8d7749a32318d69d8a1a6e551ad3b34d198694a1165ec8d2b4353b4dd6af7)
(k 0x8f9e33b1529892a6292d2545d1bc75234a5859e32315a4a9314ed521bd2362c644acf162a765692a9b8a91adef0d)))
(b 91
(k 0x11f03bc1d529da2a9ba62b553d2f11f4ad15599924c97a5185aafc9b55d152f4c212aa334c912bc4ee5eb3234a19084f60ea6a62a7b251f4ed2b20e3d9379d8c29b45552c5)
(k 0x88c8caf1a626a5ec8c6b455ee9da3eb54bc15f19435524c942192a91ad3b4556ac5)))))),
⟨(b 175
(b 97
(k 0x9fa22b5a7a4fe2a8ca127313f47a16aba5a7ca7a888abd253d5cd2d8aa328492d3ced68309ea0c534ea8e8791e5454796cac4ce5a9e8b286ee94f6929fc74446d6929f29f8a6cc53d4852b8a91f3b)
(b 103
(b 164
(k 0xe6770b931a249b25c8f0a69951e8a8ee9f9364bb741951e448c23b91a83)
(k 0x4f52f31c91135496be61a330b48496aa690814eb6b95ad219a8b5cd67b092daa2830eb6694ee5a3e91a20c4fe4a96aae771f69a0453ba748d1f67b15))
(b 105
(k 0xef3b12d29a7e734ac123093a91a88a2add04ad730f329769fa12489f280a768f)
(b 93
(k 0x49567114852d3e42b91a8cc2c19d668ca5a46c3c88a1e8ea76bb)
(k 0x106859f28f11e278ae318ea408a6c251542d530c7193ba744e8b6419524a8a6c3d1913cbb47ad4275254b69a90a3a6e91e2b91a2d48d87a164b6329b)))))
(b 169
(b 180
(b 164
(k 0x13384a7cbb1769b25c4253e559468913e5d97251975566628d1064b93e9593685)
(k 0x58ae47725c8928c9b1464b93644aec4ecb92c6124b93651884ac4a3ad97c23d024a92e4d9154244d448adaac9d27c8f26d0ab5))
(b 187
(k 0x255452153f4c50957458576888574e69f2e613350b93ba2290a4a0ef314859d1f62a2144ce829090b73146d52670981d34b0a7e3490a28c2468292ac5155da561ce12ff)
(b 194
(b 182
(k 0x4cc9a4cceabaa4a6193ab150d150c38aa035b026d3562879871d22b2b)
(k 0x99c3c296ff9295b52d1d4ce1f3f4d43fd215190a999621d27726cb18ed352b06ac7536559224a9460be5192a4da04ab58a56266a2d2d214953f5353550ce94ad1ebb))
(k 0x126f683989fe58d34a342c98a133515b1248552e9a9a966485fe25f5b4ccb10a0a6b973eac34b4de1e5ed3115b98a6a9091f4d2b6a0a969a90a1074b2c531a6c3d09b9aad25))))
(b 151
(b 164
(k 0x56d4b28c4951e29aa916c759891d429460ae9b23d77494ac4752b4f9625191ead84bf56a991e9b25d772d)
(k 0x26e672d2a53b2753528c9f2b693a7e8ea4b0b3fc13f259f9461654fb0c27536959474d2ce62137534fd2b28e5b15))
(b 157
(b 180
(k 0x1150b199a1684a2b5f2d49b4fc52e429584ecae124bdc51d22a95a4a848589371d4957352d154ae434d)
(b 176
(k 0x4fd43099cfd4358d5d154752b11d5da62ad8ff2ccc33491d584c323d3d4ae9b4911d4245b589064a92e4d8eedd)
(k 0x22aa9d34ff4fd030b1a692e81c748f4250b023c9785cf5453fdbaa4cac84a8a47abe46aca23c8526c71244951d48d212988ee9d9e9762624ea933352d1d4ac52d1e43b265c92e4d8eedd4469b21)))
(b 167
(b 196
(k 0xa99733b0834ad3e4d8c65c8969dd468113f4b4ee9284dc74a33cc831ab2dcae629d0855ab74af043cc47f4fcfa14687444ee57936ab)
(k 0x274ab0ab989fe87a5a6e95e690ab419365195e8d08398a3a95a7c1873f92a069884ecc67b3b))
(b 165
(k 0x20cee9f4ed2b21cdd2ec74976a305191dbaaf0eeb39465d8fe9e95e1467d2bea6ab)
(k 0x255768f2c4dd2ae424fa6257c0c4ae7a7ca3a9695f0b11d4f95258a5a5d95e5195b2c4a3051be6ca4fd2caf4795b3a55616a57d7d8347419d365195f4d6ea570f))))))),
(b 117
(b 130
(b 161
(k 0x50b052f48c8ca4697a7c4dd3e76a6a35a429787fd652191ad4246b2359da5349127d12908c2ab)
(b 146
(k 0x142b52aca92ccaba6e3f942609922bc354d088d15fe9aab69fab32f)
(b 156
(k 0x4fc8ca2a7a908c278a1a3fcdd110a1c5d2347d394f8506af232851f4de2a284b32a48d90c642a68a8e8bda1d578aa42254a914d5492b595164610f3753d1927ca95dcb28fea6d15432f)
(k 0xb50fe549432f44445d5319))))
(b 124
(b 161
(k 0xa29f72f2d4c94d49f50c4795e5a8ea48932599524f9f61ee75225454a46146cfb55c649ba8655c34489669495a8592f2448f20d862432951428d02488ef593ed1323)
(b 146
(k 0x1fc693254d)
(b 116
(k 0x445293ecaca3ea289685a1a7dc8c324de2434d1238ad16360c2a1d16527d824552c91a44891a55a46af3eeb3191f6589464f9520838a8b6298d648a1c9f3ed0b26c4daad5f2f)
(k 0x8cc8cc91599b9e22a4c9484ad45e322b3232bc7f1851b97bfcfb))))
(b 148
(b 161
(k 0xa0d0d0d48c56aac814bca903aab6b297ad41d57e469224a9fe4ca8a549234bd869f)
(b 126
(k 0x122af0998aa5e51a224697eb514591a3a136992345066ea2a52959784a99d5737c4bd2a46d1632ab)
(k 0x1232d50d0993fa472f46c4556a64a7291c64c14442b31990a4623559979f64e51b4a5432868ca8b233ec5155e0e2af3ee2a47cbd3ec3)))
(b 154
(b 103
(k 0xdf09c8bb192b4754c91a8fb5ca12cc2da899c96646a3e9e8449849b1a49f1c4752cc9925e5ec312f87adaa295b09)
(k 0x15a97a32d713548ce70944545135ab94522c7f1846b416128888aabc8d244a36bb04c3))
(k 0xfe994a51748d114648a91a94b5c4a646559572ac7f50c579a8a7c8d433fd3309)))))
(b 109
(b 167
(k 0x8ebc415da648dfe359ae8e9477dc7ca29f63f95e86a227882bd3f23445a72f096abca969a5e509f68fa96535ae9c88fa46db34d2d0d6af35dff19)
(b 152
(b 126
k0
(k 0x5cc24ff1514757290a3e768b92250d1dd3742ced0a0d8d7276a8a90c8e1288b4c91a3288a3a151475431948d115c89fc35117683b91254a672945d414d51948c9ca829a8772a54d27e4686ae612db))
(k 0x6bc652f3ec1d612095a2c25494fd374bd3576a3a11769c25236da1a6b8b902c7473f95ed727e7a8ec7cd31a68fcbca2a52c096e6993e8fc25f70b)))
(b 161
(b 97
(k 0x4ccb47747c2e63efb13954972f125a9781a6b997cd5b63a897aad1f7dc2c4d6ae26723465290b391956774dd3f445a6504c148db6f7)
(k 0x5c9ee379e2af264fb36c21efb4ba3278aac34e467ba3278aee4091611278a5d2f48c776fb050d))
(b 105
(b 148
(k 0x22a4fcbcc1182df2a54f25e5c93e1574a97254d34d712dacbfc2ae9f8da8a87a52a4cbe2a53c4795681b5d2f3fc9f2ddbf19)
(b 154
(k 0x25e233574453ec325e58c2c775151d35c59632978266aa898fa2a9184fa1d3f1159ec7c7747556df)
(k 0x11561d155704fc54729ea6aed3fcf723626c25f4d596364b6528f8516f6b78d68712d38cfd1f1532facc55867b83fa1c4bd56919628f9ff150ff43bdd115ca3b19)))
(k 0x286a2a1647a3ec33dcdb1415150d8ba527892f5150b4e4df47d577dae4ed)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x60220180000000000000000000000000000000, 0x11c0000052000000000000000000000000000) ∧
ClosedState 279 (0x2040004120000000000000000000000000000000, 0xabffa282080080000000000000000000000000)) ∧
(ClosedState 279 (0x40220180040000000000000000000000000000, 0x4004000101d0400000000000000000000000000000000) ∧
ClosedState 279 (0x2040004108002000000000000000000000000000, 0x200abffa2a2000000000000000000000000000000))) ∧
((ClosedState 279 (0x2000040220180000000001000000000000000000000, 0x1000211c0000042008000000000000000000000000) ∧
ClosedState 279 (0xc0220300000000000000000000000000000000, 0x1c0080002080000000000000000000000000)) ∧
(ClosedState 279 (0x40220180000000000000000000000000000000, 0x21000211c0000042008000000000000000000000000) ∧
(ClosedState 279 (0x8000000c0220100000000000000000000000000000000, 0x21000001c4280042000000000000000000000000000) ∧
ClosedState 279 (0x8040004120000000000000000000000000000000, 0x20abffa282080080000000000000000000000000))))) ∧
(((ClosedState 279 (0xc0220100040000000000000000000000000000, 0x21000001c4280002000000000000000000000000000) ∧
ClosedState 279 (0x40220180002004000000000000000000000000, 0x1c0000040000000000000000000000000000)) ∧
(ClosedState 279 (0x50220180040000000000000000000000000000, 0x4004000001c0000000000000000000000000000000000) ∧
ClosedState 279 (0x8040004120080000000000000000000000000000, 0x20abffa282000000000000000000000000000000))) ∧
((ClosedState 279 (0x1000c0220100000010000000000000000000000000, 0x1c0280002080000000000000000000000000) ∧
ClosedState 279 (0x40220180002000001000000000000000000000, 0x1c0000050204000000000000000000000000)) ∧
(ClosedState 279 (0x60004508000000000000000000000000000000, 0x8bffa282080000000000000000000000000000) ∧
(ClosedState 279 (0x40230180040000000000000000000000000000, 0x4004000101c0000000000000000000000000000000000) ∧
ClosedState 279 (0xc0220100002008000000000000000000000000, 0x1c0080000000080808000000000000000000)))))) :=
⟨⟨⟨⟨(b 111
(b 175
(b 131
(b 160
(k 0x408eaa1234a52146712d50a5c16d4e47aac9f0e2508559dc1c4fa9727d02b307d558ee2b8e21372bc5cab4b93e91)
(k 0x28415eda9493e55a44812cc488c79de9a53883244a52aca7738bbacc912ae52afc44294e26789d2ccab29559409530f0a6a84c7248ab29d2953cb652842a865b13))
(b 91
(b 89
(k 0x12908383a268cb8c328e62f8fa5ba565b31632aa6f9)
(b 69
(k 0x8159a0c2e6814a56639d6d47)
(b 74
(k 0x1564717c142ab3b88e2f93e8ab8c20dee5b9569114a4fa2a4b8294af6b27d4745626f9)
(k 0x153352f956811cc910b67cadc4a54248bdc4a54a4092e2b71518d4f5092a25d232d0a52dc8a2d92a54c4c244fa2b93e4a96e85))))
(b 83
(b 166
(k 0x38f2e95d1c29d0a5099795d8d4f4a41d4814e85d1550f254851d5425489b9dd4b5b0e31f8ba3889288aa2538cf6b)
(b 152
(k 0x96a04a10e22447173a82948916399b170a7286beb1ad69c9399ba9e33c1c48a96afc44a4a9699a6e102b314a912ac8d4b6b719)
(k 0x20ea133cf9445154a45093a2455687952598839a4672ac9129c8f43ccb2a49d40834a04852444f50255a3271102a14ad4b490529961e0fb512956123c41ea2a1ada572d)))
(b 179
(k 0x22a4794e8896d47048a7e224ea5a22751187adb1e632163247a8e97)
(b 75
(k 0xa57ccdd4b15f29a2a99a2245696a7a7ccd19d4723c458a508d2d8719c49152ddc488b71933547119509c6428e2a3aacee2328d1d51f5b)
(k 0x8aead2e2a2a117d4119c205f22d92e4888cc54914e84ecb5567708196922a48ce4ea9eb663))))))
(b 168
(b 179
(k 0x564e5053e3cea16ea5aca5a47c656b222beabeaca8f290e727d6eaba5aa4cd44f4142932fc2d4d1024e94351119b7a8e33902a3b995128c7b16e6e13e8c94e5b19d6b88919254a517ca6a85c713)
(b 183
(k 0x564c7ad9a2a09ca9aae7190acbdd2297966a3a6ae738c1575b389666e8b631dc696a6b29)
(b 167
(k 0x1435715798a8238c1d49157b5b36adca5731a2559062f9c72f)
(k 0x1134dc142ab83cbc28f3749d35738c7c9d6b19b374b57757d3583a5215651cdccd2be8f1ec6738c9f3765e0ef470cd39abf5b1115392e47b463343))))
(b 98
(b 166
(k 0x96ca65f5b242a9a5e20c8ca42979dc9729eb693c551137417cf74094a498f696a324f871a5d1109547a5a429465f24e9b2b)
(b 160
(k 0x94aa75b12fc7a4e56e324fa6e126689072f4dd1166d2c8c9a29ba5e9699a90a523448f1dca31cd57430855ac7540a62668adca54d4c4a35b8933365a12f1b9dc9f29d5715)
(b 169
(k 0x5bc752ac3462aa1cc52b51c949ca166cd2ad371cdee19b492ac752961e2a2e73953796d6c4b54a958ea8791e2968324c7b23ca3668735ece355a8f4d)
(k 0xa3cae1698a22909ee4cd2f4b4ab51e1ee730aaea5a42a56a3a4e2576b2ae2290896ddc18d6f6b0854b502cd0e24294639aae2b29))))
(b 182
(b 160
(k 0x91558ea3c93e1ee754d4ab1f502b3047aae86a590249aa423c7d5594e14711a593ea99ba49a2ab7)
(k 0x4ad410b788a2a4693ae5245591a442a228aa56859ee9e84d6222ea1642a05667fca50f0ab99a4e90a5614bb7cd5334a49126b2b889f2256b32dc9d8a91ee7))
(b 91
(b 179
(k 0x5ba9af72fc64e75a52548423d692f96e9ba8f0b1465ba9a9b8b696aa313)
(k 0x4bc15d561dd1317e5ea3d6d19047c2d212b70f978b723c833dc3dd2e1ee7d2f87e338a347d6e334b12e979394b54b49d292acfa129ada05134bc9d2ae7b15))
(b 84
(b 203
(b 169
(k 0x85aad734b4a4a5a9498ec304194497528cec784094a779a8a3668a34cd56f72b290a6694a5a558a6a8d0b9aa3d132b2968759a90b4b6272b)
(k 0x26b2b43cc351539535333dcf9485153944096e5591e90a067ba6a669ff2913d4e52f8a9c67ca429aa6e6f52f93c1c4b62a93aa647a9ea3a6e146e71a4574b53738e5713))
(k 0x88a4f07464d14a55343c88a1f3344c889c63994351a5b1520e8aa4e97a1e102d128c8333d738cd2c8ca5251ca32de272b))
(k 0x24a88d2d434dd334a513102839222dc712465297c54a1906204832448f28eb63e9c60ea9118ccf05b51a664b9068151e9719)))))))
(b 110
(b 91
(b 167
(k 0x29a96c4d194bd2345d8314d94a727fa8a91a2622683a9b3945d4542ee67d3e459946a694aa281fe8a7538a5a908a34ca84b784ed466f2f90e252871d51368a472b)
(b 175
(k 0x90a26f727cc73e4a92ccbda5a16d0a7c9521299aa154f5ed6707)
(b 179
(k 0x2967fa2ea327c2b2a54d65e4fc2d2114719d4696a6e4fc4cc7)
(b 187
(k 0x27e9aa5a9b84d66f5b93a530705a5f2755193a9f9214bd3f4283e66f5b969fea6c4c2e74ba6a06c183de6f213feb719)
(k 0x29b1956cc749d21375073e456d2794a423442636b37ab7274860ea38c7e2c754e433eab7328494a8a9689956642514f79ad6e334b)))))
(b 84
(b 160
(b 99
(k 0x8b92ca50259751e3b863294feab52c5dd3749e96a6a228b88f49ca51212395637aaa21a18f95dd375351149e768715990a4e9fa5e9aa169c8de9895942d158b94275)
(k 0x3455231a3c751bc0ea912d88612c8768916a70a1465134d553455a29b222ababeb1ad66ea4e97a6ea9a46096e35a3154dd2748eb69f843a447730ca12a4489cc398767f23e76ab))
(b 166
(k 0xe74ec10f2ba6a321ea4633851e574d48cea96c849594205951dce9b15021e5a298fea39dbe45091ec7)
(b 178
(k 0x1470b19c9b4850344429b4b42d0228c8745d320a6a72ad1a9114d538de46a46319424094a66851b0d2d42c9155937150e6c7)
(k 0x2ae2b4d31c4e62aaca965351552a4246828cf7a5a56754866a63c6453622979f296a4a56d3545cf98595614655cb4559474d8a98ee7))))
(b 98
(b 99
(k 0x12945cab61c1d2d465134849126439e2aa6a424854d89a164c5494860e75)
(k 0x1073aa44b327ccb1cc3a9a2308da71aac21c756899659a6ca914d558ea4f8468eaab26e0e63a26529c4232899fcb321c8b6899699063488ea19830e330744c75535334ada28f))
(b 77
(b 99
(k 0x1132268b8a1c5d4b7fcbc20f4b98a528bc44b989f5368671ace9ba5e0751ddbe960997fa434dadc643ea32948994a4a54fd0745c7561a2715)
(b 89
(k 0x63a5c64f941d2f2ac107a5a6e5ed1)
(k 0xab13eb095634561a68c69aa5a52964244c62cd3e3994a4e90e459567d26c2529148e961c4a79d95668a268b94aadbdc12931d362a83891c55074fa168b94a4588aacc7f22d56c3)))
(b 168
(b 63
(k 0xa31a25194f5b27d233741032944d468c8a6a65194bd234d5134f98f2b)
(b 49
(k 0x990ce4c916a729448aac87087839c699a56287194bd1e8ab44dd019a2e567c9569f)
(k 0x2329941da28f2528a98e839baa7274999ee9b1336ea2a378439165310c911fc4b38e569f2b22272b4fab648a2a1332b394a5257154d6527c93552515565214a60ea3)))
(b 175
(k 0x1bc8f4a54721d333e48b048b1ce6a39ba9491699a7c41e9e9b25665b2e6e84659663ada6666883a22915588f52d1562d334ad3e5b)
(k 0x9f94d2c73c55593e5034852f42c4cd3e51a431923c63521455465591f07)))))))
(b 108
(b 160
(b 123
(k 0x10a912847528ca91c4122cd3e92a4d94e3f9263baac3b8871a517539423f91610f154952614f1124c951ac711fd5681)
(k 0x13d194f729c9b2844092a3c8e244a2e4d942dd12e10b3b4f94245850b75462467109da9a6e965236d9c65490e8545d56c324c4494654922529424393e248ae4581f45b6da8c892449308342c8d56cd))
(b 178
(k 0x2ae2a9da4c445153ea8d3311552d0a4ee227f8409f66683043aae2a7ba16a5b0c4f62a9684ee7b110ab55e9a44c5503409ee85b44dd)
(b 142
(k 0xb7b3e6291cd697114b4914bd3d3e45593d9d8536929ca155725e5a4ec5497a6b0b08510b2f4c54d444d1a5896cbe2a19e854c4a19997324c9d3dd2d2acc391c3c4550221533968817b9bb17)
(b 169
(k 0xab20496a169c841d84a324d2ba6942a5296ad8ea9d932959ef350a14f986e504fcaca3a4895d35232865a26a854c4a19d93b30d56db)
(b 175
(k 0x4b5b6a5a6a33c9d264932ae9a1bb4b5454d494934fc3c1979aa0e9625ca71a49127d3b9e9ca55c44f90a6a7c9d409569da5b15)
(k 0x24d9a55ae671a671549d030a3a5a5a2b9570f26c25aa19da229aa2e7fa06e5))))))
(b 116
(b 98
(b 160
(k 0xd115c439524f922249a23d9167307f3893edd19a4b94e659528f2141ccfe2e93b2a4d14291e459baab1b6524f7374ea8aa2e9699a4b52f45c8f49d0e0fee31dc8523c4bcaa3aa6e42a1d56a3)
(b 169
(k 0xa74898ef715c9f10c2829145ce34b952732743993a54aac3a9560eb154a4e64e91ea3)
(k 0x28d6543e42157214b62a4f9f2e711551cbd170f78ba765593a969ba47c8c11f2f8593e91a42152dd2ae2212f3b28c63264570e25493d5193231aae2b29)))
(b 175
(k 0x2a43e46b549227ba5a4e8ee97214531ba1257c8daa920e52a44db4b49939a569f16c8b02dcecf729886a5a8e999164b891274f74ccc6a717756cb636c994e8d271916276e331d0a2770737552ab)
(b 168
(k 0x4ad4668a5a912ac7bb1ce5043b7546639c68aa5b070b5a454a54a2a51a56146ab23c28e5699bdd3329)
(b 84
(b 103
(k 0x43ce74851142cc7394096a33462b29121ada5263c6424ea34852d6d851c567e85a5207f6dc553b22537485191a4c712751b8eb707)
(k 0x4a4e69f56c2448f9da527b93aa725c232738a9fe88a1e8592f43d194844b4cb15445ce0e7194553b23e522773f1b69fc9cf74dd11465154b52907b9d64297a72a4a5296a164eca93dcdd43d6e0ea3))
(k 0x28d11484f94dd2d4cd290d1558992749151c544891e5393a4f95614a7323cab275471913b398d2978ab2a4a336e1e36e167fa520cd4793ea91dc3a956a329e0f3f)))))
(b 118
(b 103
(b 84
(b 135
(k 0x13b4a50b14d93a46928ee41c1ca106f41a5e27b4d9193e92a3223d3d2867713)
(k 0x246dd4ed33274730864ea2e41d8c27b238393b8aab699a428b9bb3f0832ca866e8d6479430b25292a32293294651740e9a123a4a52614f416c7324eb69fafb39494526da409ce4f676c0d360e91))
(k 0x16e46399c6950fa9923c4191e4a847a2a71498389549523d42a90f7a4a74838928c23ec1d15918951cc7511e2db762e0ea430e65d3744918d0b23c0fb394a91e30c1d421ac7d14d2691))
(b 101
(b 175
(k 0x89b6cce9528432aa4492941b8ce358c6998a499cb69d06f4a8da3a93252a5c24aa6b75734ee2212aaea9290b74a98385352e99a7ab0c5d1158d4b41dee91)
(k 0x45497464cb2a49d44c4652e89a2a93097839ee90996859528a93a16c9756c75154a545626a1266142f74d4acc6450a224e93e439531395a2b17))
(b 91
(k 0x39aba859c68f20c1c6264951ea52844b8fe418ce2990a47cf495)
(k 0xadc8c066a514c69376464acdd8b8435089d9f47b13347adea38de3e9cc22a739fa2e8342a7c950e239a7a348691748f919323d84acf713113388f73d5754297))))
k0))))),
(b 109
(b 123
(b 110
(b 156
(k 0x932344cd421153fa9a8ea85030712f3d90d4c54d8aa32fb)
(b 126
(k 0x8b2854d099d35351ed42752bcfb2342355e45bc4ad)
(k 0x204f115483932df2a429aa92f91641df25797a8cc743f8d645a9a7d9e2a712529c7f07f4c9d652ac8f6133292851583a8a1cc7f22c772bca72a69a7d91a52d574cca7515e309)))
(b 152
(k 0x22b098397e46a6a449b69529cff1be769fe127290b4db2263aa92ccd7)
(b 82
(b 156
(b 173
(k 0x27b1536d19133455422a75798a1307)
(k 0x1fd427b4c50d35c6b0a158ccc5dd42978104fe5b49a3a449ae35c5420e8b8eaa621298e0c293073ec667f474d703f96d423b91635a3b530a6cf4be0b7694fae23ca32938a8f757))
(b 126
(k 0x22a39a7c325154a4ea24b1f4d45b1ed115150b5240f45539ca5bea12248b07a36894d5d114cde292a8a0732eb248b1c4771f492c55be99)
(b 161
(k 0x14547533254fd0eac3a162a8c236952a692b3b3c426b6999992a58b629b314dd3b4962a41d352546fd363b57)
(b 146
(k 0x13b1524acc48ea84154df54932c9)
(k 0x32475509e298a9a7d8d64583e51939d8ca932d1f5cd5754c7caa22c6451fc5babc540ff1f55e0e78a52a6ccd2725192539be50a9a4a89daa45f1fd190a6aa5354cc6b2fd5c8b2f5271d)))))
(b 75
(b 187
(k 0x1573e4992cc2ce6e7cbb49f2bc2b526539120453b9ac3254e35a2adf27d3246b5c495294d50b6f93307c895984fb5d5e1323a93ed71354cacd4d1aeaf09)
(b 173
(k 0xb1bb47f37cb329c9aa524684cca4fb41dbed707f99ac6a5c2458d1a4fa668c8a12a4ad4ae0eff)
(k 0x7583a8495a64bf224a9234b313259bb409383ab4bf2a4891acb352e2a1073fddd199586d1fcb399bfc4a5313aa6a2e8d27d9e229b312cc6d4948ab7d32d7)))
(k 0x15a8b21ccb224bf1074f4fe6fa846f9fe368f645a34312ff83a527691295)))))
(b 119
(b 171
(b 124
(k 0xe68923c45822f8930d25590e72944456c973544aa4af039be45f16d02479169d)
(b 96
(k 0x4f4408d23ca7a3acd4db254b33fc35ad2ac854d5e360cc6724c292df9a9cc8b40942115b74d2b65791635a7a0ee6b23c8b6f82ae73bfa4edf4092a13333c244f4648f3a9b729)
(b 82
(k 0x7309945a0e9491e4d92650b7d3d15413cdf4ed3d4cb2c0937ca4f072a87ca32334a4453b5074edbe2daa495)
(b 89
(k 0xa0a6ab32a4af0b3359ae3aa360e6b37dcec08a7322caf4c942112b37dd342a5be0a2731744d1647d0e6751c45b5992b2906d4c82acf5525d92b07)
(k 0x14d4c976f7284a92bc10b44a848b5995e6b9262768924c24db707548a4a6adf1d42ee6a3aacc29ab3229be8fa0e94b5d3273)))))
(b 105
(k 0x4ec8f4ca2a7ea56d73fca9254f734ced04ecd699399a60869f1cc99958ed425fa9d)
(b 153
(k 0x40aa48f2844ade24ca74892cc6f966ed040c65075088f29a8a9cc8b2ccf741d3286839a644c632f1434694eb5cd3)
(b 165
(k 0x52656a714e959a67ea1aed069cad4eff0a7398f11ad574e90647a76d7)
(k 0x13a8113c8f11f4fa1683b5c4c90206f2942cdb4e95259c2411ccb4c8aa9e89da3c9d5992a7f9a614d59952ed266ff0df2cced9d9a6999fea6ad6a71329589d22c89284a953676699fb0939a1b27)))))
(b 155
(b 87
(b 171
(k 0x24a544d51e2b74951dee5ba3e2be7aaeca41ceb64096e25275204db24d274ed34096bb5495ed3)
(k 0x69abcb31dd4d24c2671746e9a8fb5c8fa76252b358d415154d3c64e276b342d4d276126754e9026b96f294866709))
(k 0x14d39a5e9d3b429a9d94ae23493e09d8ad1d191ce3a3d835c74f135d5e93))
(b 105
k0
(b 107
(b 171
(b 96
(k 0x6dcec117319e9428d35d172651925417a8b4567a93a67290409d66a4ca36508ee34a527f92a818458fe456dd3440a2ed3)
(k 0x154ff2dca70fe952847326c29a45a0526538e64db2cd3107498a696c73469324a88b69aa408b1ace699284932dcead7))
(k 0xff13199a5e769fd0b3e48baa609d93bc52999932d71025482b73d7c91688c95174e898943335bd75545fe157838aba74a11cde27f04fca52578a0f112644093249be5af15))
(k 0x525f6ff0ff6993719d3a218e71124d4d4ccbf1664ebe42a9fe1a6a72253b23d666f99607346cc49336d3b34d3b1d))))))
(b 112
(b 119
(b 146
(b 102
(k 0x49d029b1cc434d68f112479f253883a153b2ce3a6f085c14deb2aae88a6647aa62cb0b9d9fa1bec4cd50754e3a5706b22cca9f08f5f4df8ea667ca9a93)
(b 117
(k 0x29c4f9431121c8f224930a19291e4993edb093399068282bd4d6949c93958a38ccf98e9214461a9b)
(k 0x7328423a6f459f29b24c0f9a6a3a654d8ea5892650afc9f34c47a564753b53437a1b054d9a67baccdb)))
(b 161
(k 0x1265f5496641c7424d4e54849aa4db3de3a93a2c8e9265092a4c90e4193e14e4995521516567ea1a08141a2552c5)
(b 171
(b 91
(k 0x735347537c8b046536f939a8e90b144a46f536ae33a3e1f93551c6547a32629f2a9)
(b 101
(k 0xa99ae6d6b28f3b4a54d054a3cdf19d0488bec20552358a0aa51e4d8b6398629a681505f24b24a2fc8920606255b61a689494794ecc52843e49686a768f549366f)
(k 0x37d021a66b20c813787e258ad9bc4b1750505b25a051e86aa447ab6259f282854c1473204de86a4e9b)))
(k 0x7c95c9b82a229398a730a94097714d40be51951d2742c9f62a6642cac13e6655d27398de157599cc811547549d8b3b0add5df21cca9185153e4a2a164fcad8a93))))
(b 107
(b 126
(k 0x12fc1a9cfd4cc3e5263992a2dd051cc8549cfe4c93f2b0814993f030de1bd325e9067c8ea5695e3f92907fa49ee7b465054a873454854ad3f11)
(k 0x1fd05534f927c8b234db26c9510a4a8a4c1e22ed24a429b645a06132a6c14853dddab308d15c7b5360a9982de5642c75264d812d0a7e8c34947cf712f2151a5992b0524ddaaf))
(b 95
(b 159
(b 146
(k 0x16914d89a6cac83475190de41929a5a6f6507541a3b2f057205f28ca5e2ccde93cec24ab32b8fe7ca968d80b63fb595c7f419078ea77530a5acadf34eaa0fea946d693142a6ce629bf21a6a170d)
(k 0x13b37ca56b49d214bd4d4343e4962769991a418b637c96d286821eca7dc950d93a9d53))
(k 0xf6c50b393a4242a22699be4ad274a44d677212531162bb49a9529d9a63dcd31cd666f8a6be58a126f93b4752cc6b1fd1f1d))
(b 159
k0
(b 91
(k 0x189569fca907f9a83fcd58f4ac8f549af1d4649d93323c7b2dcfe1db2955c30c75354691d23c851ad52af1426da0695952c5)
(k 0x2bc54c8d5784b4ad8a54c253323c444891753e5788fabd2b474de40bb43d98a95a06d7))))))
(b 124
(b 119
(b 102
(k 0x35abd0d29c7c962259364789a8cd3d1f293a7a4b4ed4d53a044790a7ca6a4a9224da7a4854d45c86cf535449bc448d6418ce3995e37c246321a4ad3137916ff)
(b 108
(k 0x46ea699424a72444c8e20df054351d4da6609998d945d54d2988bb4fb111988e221b274c493cad3347536ff)
(k 0x2924ea22ed3fc9504ec45da828ff5dc18e8a88a12813ee564aa8626a37a04fb8e81029d88bb57b3fd212561aa70c24ad1d444a74c84acf7532651d4e8ba7d92aaf)))
(b 161
k0
(b 107
(b 96
(b 105
(k 0x46e3a3d9da4c93f53016d3f154151a4c8d6418fe222715550342cf72f222309b67ea56485313b5294f4a6a6285cbe0a7c97b17c53e3698a6a9ed4c493e63a6f)
(k 0xaaa063a3baa46907b45622939b6458691ec4d2148d0fca91dcdb1da409b66f82a664346f16c810fc858ecc44565e0c2a99bd2f4363b17))
(b 146
(k 0x10d2560f25b4d9b6458fe53acc81234950f24a92f475534cd2b4c9fa4f897c151aaf)
(k 0x1667f2a442a926291659a071d0fe3495e3c8c25b90a12b1acd2564e26da6ca727d660df374ad43455334341167f4091aa4a1b3145d52ff)))
(b 155
k0
(b 163
(k 0x8889ec4499a227776a2e7d9110a59d62293cc5fe215173eca98eacc0fe2e5690549c5b45d4e4f97a8e882a9d1d7d952c5)
(k 0x1f6ad2a4bd08dbfced42824277aaa22ed2a697bfe620ac9c636ff7dacc378d60ae4c8c6b37684b1bd1d4e94eaf))))))
(b 130
(b 119
(b 102
(b 91
(k 0x216654248b534a69fe9ea5255cde1fa0e24a5784c744f8ca9b91e8492ac512a2549da69daf9)
(k 0x14d494a714d92a7a22bb50923293837cf5418ea162768ecf48f4664a84a04953fc0cb254e965214814f5da13b2b7f94e9f))
(b 114
(k 0x15c7b474ff24c6f03ab461212540c254562a229f23caf26c1033b928b61024999a1686895a04ff1f49d3c4954358a7c8952145367a9da3293a050d3fe3aa7)
(b 105
(k 0x2561c8ff2b6958e53b1629d92cf68ea745d1bc2ca9d928d69e92a428de538256ba892763a99)
(k 0x9f264125308da993a9227f82f9ed3a3592609d9e4ea8ea05453c40f4e61589e3ca3e8b9e2990c2953fc29b1d1ed02869324fa754ec5))))
(b 123
(b 156
(b 108
(k 0x13e758aa1c7b07b3f8d692c7c284f705)
(k 0x125409b4ed0538aa0a90a3a7f29c23a8a9fd028ca565794ec524c5797a43a2e499152bd0545d8a8493ea905b4993645862a4d4e3d8fe47c24e0e3fc553e82962bf))
(b 146
(k 0x194a113643a0a5793ea91d482883a154d548f64993ebd07f5095ea692ab120a9d93e9ea1a88a3e8e91f4ec2caaf4c9430592a12b3)
(b 161
(k 0x102539529307b9da3e3f9169f2f499284af0a79dacc0898aafd3e49a425789354942c5)
(k 0x62a6c45a56999020abab57e73314af2a527253dd0529a449425697a578c51bc5f29caf26c99284ad2f526589671d))))
(b 107
(b 171
(k 0x4f4b3037d35170fd669d29c0daff508ee548b63f84eaa6ff1949557a34fb29a3489ec95075097a3b9f68126662aa65e832a2d5e93)
(b 156
(k 0xa9c9c7b4cc08aaf27d3a4a91a509524092609d3dabc934dc5c55392a4297a335762c540f69d92942a690e3aa1a409f705)
(k 0xeabdb145ed1155e2a939315360a59a664f9314cc930f649942c54643785b1bd113d93e4692699abc4c4fe97902508b3534a12bcdf0592a746284c54d4ca42b32048d27495829267ebb4a7)))
(k 0x8ea76479f20a19ebb5174748d3ed8a5e81ed3aaf4c4ed214ad0a99be4a97a7694aca535fe8eacd0d3ee0a9b09eaa52656c93628f6fd))))
(b 123
(k 0x57454a74c8feb124d0922aa4a4a84aae7f8ca6481d6af0929c7f3fc4960e5262a9aa1a8ca56d740afcaf24a6494e45936869fe24abf1345735d4b1fd2f8a9fac5)
(k 0x256bf4bc9b4541cd336b933579fa93ac44a53a45a121af1f579fe053a06073b4358ac9))))))⟩,
⟨(b 112
(b 169
(b 180
(b 111
(k 0x37a25a2318e63baad2b254b88c6a0a9a959a2a1077488be3791a32a561cd1e0cb4d3fd613ea8c4dd5b214ff4952e3d8e6b1)
(b 107
(k 0x2669b16447b1c7325c25d024a8f642942d5097268add2d337fa4e4790a91)
(k 0x23c24486a58668a8f66a87baccc6154b539a5cd1039a262a63839a248f48aac3452147a3a296633452274a2a2835b6aa6c25e2a0add44c3153394247922a3)))
(b 152
(k 0x7d97d35595452b0b3acababa840ae491a6cc57131d0309bb08b24798ea689518561214895ccd4256c2ba922b28246db590919dd95ff21)
(b 103
(b 107
(k 0xeb2548a42970633aa4a939367f0ea8f)
(k 0x2e4e6319a28928c9107387a9a48a8418d229b0989d571a28979d54524e5cbfd75a0aa2aa91504bde62aa58fe7518c4c4ea7fa06b9a684b946b99a98e7d172488a69fe2ac0d0fa58d2919368f))
(b 187
(k 0x2456639a5c991fc771353e8e6b09227fa8cd52844952e2b8f67f89749cb939ac4928755154b14bb9d360615b92d045ca97037f9aa8f)
(b 194
(b 89
(k 0x121a6c0d25244588e6489d4d50a35ca3aa69ab0f16251875244a326e966aa56ff)
(k 0x6344a5ca30819fe5f4b946878d2b102bc761e589fe9b10f509aa1ab0f214913fd365c87518c9513467264c72e56273))
(k 0x4869b0306d156da809372509b8e8ea518a35c8e66ac3c09939c9533a59a251a42ff))))))
(b 151
(k 0x5950349426ea72d4ec13681a694d4ee4a51a8a1d2a9a6d2b2e418ca3a9a5ca196c5425e9b8e96251826daa734ccb923c136858e9472fa4959266979aaaca9639a2a9b2e42e50247a8ca196a570f)
(b 157
(b 196
(k 0x19e5e5c8e695c444d5ee40d3396a4a3ac750909ba9956a4c5455936a5a3a1572540d4b58a12ad881c757354d5b48d4b47a5721)
(b 180
(k 0x14b4ac29962a5a4695d7d3509b6894254d6247847c265771)
(k 0x3fe93314aca5acaa28e64788ad95fe95c851d13358b0216371a4a3a0ea8f242b12cecb250f790a22a5a568e91e4851d4acf61564adf490a3b5d4ad1b35)))
(b 164
(k 0x22a5c9cc8f25d2b0b91d4ab57eca2cb217ba2a2e55919e5a8d0a92e6ca3a92123cb9a489b2e5ef4d)
(k 0x1253cd2b48411e63a573b1ac73578b54ad7268811f3b5ccd5570913f9da62908974ed211cd4913f3b8faaba684da34892bc974949fced2b046ae4fab98d68494295d365b15)))))
(b 118
(b 175
(b 97
(b 96
(k 0x1de92b688c5b52a9ead69694c4451542d1b4f4ee734ac8a8e64290b3dcca83)
(k 0x2565a9aa7a39084a3c728a846d1a392e52b524a95b4cb4d2125ca768a9072511bb285950725429159e820e4a811cc8f3de9a4d))
(b 103
(k 0x84a2b2d46c7549413a47cb4753495e9292f5f09ea762b3b4d44e90a3e885478ea4bc644851932922b69ee8dad69f9452a56d1f62b4d)
(k 0x4648d2a4a12449504554cf3107194ed3a770ca0d32d4f53aa69f24892a50a3c4b50b6e90654885cb51b4f4f323cf750a5c9908d329225090a3a846a135b4754d4ed1eaf)))
(b 169
(b 196
(k 0x419d53ab906552c831f92a9d81dce66513532959429f09ac2676969eeacac43f83aa3c7f58819a1475418ee10aa91f475284e6ab)
(k 0x1350b14fc85a7f354289fa4aa2cee121d542a4db40abb2c0d0b5250a42d435d3dc425564293e2f81cd3aab5092f2d))
(b 157
(b 105
(k 0x8f25a24b2147ac41d52d2b90b2b4551d08ec96ca9e8ba8e525969ee8d)
(k 0x1250776e9073f25c2936592a6a242692367e88a36b12e44952d19c7f21d62495564ec24b688f4ad3f9ea2aae9ee4fcf52365aa1))
(k 0x24ab185a2a4fa144565aa1))))
(b 184
(b 82
(b 175
(b 97
(k 0x11d4650942d574acbda32a591e3388dd9533232a6e5d438ea566523a41a563e431f3d9dc24b94452b29dac4ce1e7ca7b3f216889361947726c9a67912494b94f4cf2669e9347522612d1)
(k 0x1c96c23c973a906b52dca93441f65e47a323990646a76ab26c1074b8da3a84a76f90654192a15b2ba768c9dcb54e9a20a6731bc7d194425a28f214b55586ead4834ad2eb9))
(b 161
(k 0x173254749995150d1d113334fa064fd332c4a36aab66795b2a2b7cacd10cb3b2df335cc64f9)
(b 84
(k 0x4f94edb3126d031495883a69b498ea5a95c3cada2297a5607a258b34d1d63a5cc045963a1d537495619fa76959721725f2acd51dc7326eb62572f354b91cce30b338e970326e9b19)
(k 0x28cca7585a3a0fa9d87bd42e616aea7e65a3b194ec12eb33455b2e51da6844686a34ec32c7451cfd3311127e76ad8f78e9c68081f7130343d255b5595c481c6e974d8c9f277))))
(b 94
(b 84
(k 0x9f2d2a49eb2f25f11564d5484f915b7c9570940c1ee429291a3e511206adc8525a69127ac04398376ac651cdee9385890477225494e833a6d6e1ee3718d5719)
(b 161
(k 0x14d20c2353390aa22b73b345f3233550f1212689d135454cd3e0e69f4795719)
(b 175
(k 0x484ea999664869aa8c049f166b2a66a895e4a8ea90c44534b73dc9d8dbe41354d4191e0b68d9795e47475224833444d3dd3f0f)
(k 0x1213d50f25697a43194ec297112355611d889d53f1734fa62adc3c952cc41946a4a3a13e657ba774d8c9f2772428ea9aada56af))))
(b 84
(b 46
(k 0x4f5454858108f80a76559ba96b036140c536329ea424f501485110ef19b0a06f707b9f323bfa960f7a6d6c9b4de335910f4ea467c9ba8198192a7b0b)
(b 58
(k 0x26dee47934ab374cf62457956610d12e4b12bc9b4790b559bb2508f4f9d4388ca6a8aa1629f2090e19d369d)
(b 202
(k 0x209ea5485230c3c2ada232c244de4229af72dc758ec049ba6284a669589b2ac9d1d6b719)
(k 0xa914d5a4829d206679850b119209d4274825b8523dcb733d0b0a4a9109eb891c4918c292838c263288a0685884c8d1142c3de7a9299e5cc048371))))
(b 105
(k 0x2d70f254f90534f9f285a1e959943e676ada569ea7e879d44f5f2318e6969335ca5650d1d4aceb01)
(b 77
(k 0x19c8f25c9b2024793685a1e419f24a92e067358a71d0e933a7e7320c478ce848e6d14fc8c4186b4ec83033994f71c882388652892a734f8c614b87a9a731d55719)
(b 63
(k 0xa69953d1d4a6a1e32a74892dcab1624ad2d5cc60efb3b1475b8c9ba55aa70908f4e8967c8ce41a7e6892a11b85dfd6153d095cd3b4ad3d3dd3f23)
(b 56
(k 0x2e45663a4ea669d844a8ccf96c653d032a3d52a69f22e52e5ba5a13cb53e4834d8ea27a9b4954d1d423775b29f2a6a66a0a56929953f23)
(k 0x7548c47ae4f91bcd519c4ee4a44a7ca30479cc6733d3e4ecab19d7319))))))))
(b 190
(b 88
(b 175
(b 180
(k 0x9b2ac84a7cf942c91454af0835a8bbc3d154f95e7322a4fa1e33a427c99e972b2232ab6149d5ae6250839a849d6790f4ae16b9)
(b 164
(k 0xb555a0cd123d2b14dbdab6a5ad692ac214d3295c27e9e97972d14786b23c8316ca14ed9423cea419568a92e274af5450b25d72dd)
(k 0x5950b05d512eb98d752122298a028c9f284ac290d343cd2188a4a8ea133d)))
(b 169
(b 180
(k 0x2b30f13e5596292a2b091159992221e39995726acc498a2aa2a1e67a42a1)
(k 0xa14c492a1e26ac2818b6ad88ecbd5911d879869d456620430f50d950926215ba6cc468ab70f34a967f8b9186831d4ee2629f4bd5b244b942d4b48542ab1258aa0615999c25ff3b))
(k 0x7fa7e50c551d49411f2f49515b29429595996c3d0306ecad15a292b486ba24b534852ba689d42c8ea57312bd254267a2629ec552b445fe24b2115657943154ad4342e5b01)))
(b 156
(k 0x22b494fd4b4ac56e2a95a4af549c92a9a81ab62073b84a9319)
(b 164
(k 0x2ac896249d4951114bdb93b4d2b2a597752d25534b147a2a27f1556c832c45e69b4b55870f037948d5956d091338aab3314ec6416247a756934ab6a6942f5)
(b 196
(k 0xa991d2459101598823a8ca30c9d1b581514404b2a29d6f24083695301a4c94f50a4cbe22849f2554c3625a15e424f23a4a32bfaa78d4ce2b3113b23c4d8ca2257a1303)
(k 0x8ca8b31081aae32919d4596329da9284aaac31318c888a7d195989dc8c22aab2a6466961c94f5)))))
(b 175
(b 164
(k 0x186ab5b43eb74f720d2b2a461aca68a1c12f658a91e4191d38d2b4fa7451ef2c7afeada625b5ee71a574b)
(b 170
(k 0x20d09564f752c95af2465272ceca71a7e5a527a8c541a28f11527a49eef9)
(b 174
(k 0x2db1542456e2aa7a8791115ba9f284a228ecc431b0198952959d2b69f349)
(k 0x14b1799fa5655eb6a8c554f23cf94248cab28ea224ae5e63d01a59f22cb5751527444f956c55eb688a564193ea2a74abaff4b127a4a765d54b645795754954eae5247db9e362b31))))
(b 169
(b 174
(k 0x93d24b154c3996a4b94628cee9d28419d46428b65aa0221562b70eeb69c684942b9aac476022967781a768f)
(b 182
(k 0x4ea7c42ac49b1348f56c30ea2328ea8e923750b1a19a2ad8b2a458f8eae6959069dd9c95a4e99a923de3a68a775911d56d3b3e8ceb9a5671cbc5cd3bbd9965b95b5ee4e68ade2768a17380d6e6715)
(b 170
(k 0x26f154fd6323cb9a5ed5a4b4b49c8acac8aa9681a8e959c654a4f3b)
(k 0x3dc514a95cef2ac91e45452d52b6a8b795655695895de5337b89fc75634ccd14555ba4c3cb74ec52d626aa768488554a029588aa169325))))
(b 157
(b 174
(k 0xb798c75334ac26dba3293a4d0dd8eae699a9695e5451e3aa5a6695da42dd8640d6250a1295d4c4c63a99a562577352eb68f)
(k 0x2229152ceb8e8b5374a5aacd12dcaf16f2b26e2a47a133116788a127cc94a1a7e8ea96959eb1b))
(k 0x8554ca48d218c83474a31ce6281c545bc6c8f0589a66225e8523c3991e4dc74a3a49430f)))))))),
(b 126
(b 100
(b 82
(b 167
(k 0x7316d0629a7c4f4dc2b3072aa8aae8f24b97c4bc757f11629b3117ce6949ad2f0b1298d67f)
(b 176
(k 0x1371074654e418d6819e43e59241aae1079b94cf927d03539cc971fc20eb1219121fcd697a3a10727cf953646999cc6319c7f1ad4e3d)
(k 0x14d2af075151142d294bc14ef991853a7d1995a3a0e7074a49f8f9fa48d294450b4bc566ae99c1e6e530f9398fe890abc8e6a1be41d5e528fa5e0f60e3fa3b03)))
(b 103
(k 0x398ea58a849922c591a489)
(b 110
(k 0x2531547d0742d254dc1ec7f3cac48d08a9e63685a52298fe92a0e8b)
(k 0x3fa7cdf21707106217035395a44a2a091be54f6b3246b2bd194dd4d456923f90b5849f1fd6b8f822e3681a9c6b4c427e4683c7c37d428d8fe7dc56ae73))))
(b 148
(b 110
(k 0x13729c791f4af040ca62a5ea4a95a4c2065298a4a9703bc95318a9065e9fa8d)
(k 0x10746aac27d62538ab439fa157498fe8ec54fd29cbe8106b4a62a53a6e959fa1493ea0cfd2c58a2525d5584960e9bda51921d293f44d1198a93e839f50299))
(b 108
(k 0x1b69208a8b37cad1d41de3e53a7df607f8a88a6b03fc963ea6a6a9b992773f4834c9cc133949d4933b8454e234a3e7e83fc54df399dd3253aacf7)
(b 132
(b 94
(k 0x731b54e3595a3bc9424ca71f592558ef3720c9290694a0e55cac55902a4855e827392a8a1573baad49316531507783a92ac9f63246b1dd339a8fa555451ac92da6531f)
(b 98
(k 0x23f5523247cc94953729b15948ee8107f95a6e8f8a6c551f9494e8d0b4a9e4a7b83b954752363e2fec99b96908d55b0a18cfe57d062b07)
(k 0xec4114d4e2f8d6418ee8aa0455873129399066112459469165b8da3cab4711f475)))
(b 156
(b 160
(k 0x142ab3b51714150cdc4cce72524b1f2dc2862a568f230a3e5b872ac839d5d333105a543252f63e28f25958c1ac4a75666e28ea0c953b4dd17535592a6978d65b82fd4d695fcb7abcc62a81)
(k 0x5fa38c51cc811b47f5095b1529cbd0e618a2ea2a561cd0207f8aa84ed08ad64e258b14454e276aac174753998236a06829947cb71153688c9f5026291a55881234755b8752ad1f2dc792355afb))
(b 76
(b 196
(k 0x4092f152c4839ee2763b8f502a13f41848a9895620c6b2c4e63b88a87a73304791850299142959078a906469fab7)
(k 0x247374756264a57354544de4641a568e9920f27697f314a4b78ac1cfd3dc2c66a15681839120309a653074d55a7b8369ee8ac1d3113139956858c27ea3f29508284da7341c30a05335d))
k0))))))
(b 146
(b 124
(b 92
(k 0x1e41bd5b1d4f228b1548cc2694dc8929c7f22a3c9fa98a463f9dc096791313cc54773592b08fd8cd6fd474832a283aea90c54c2af)
(k 0x48d4e8927c792bc0794f96e623095e4b91212eb120c8148ca7224d2ad))
(b 82
(b 92
(k 0xfeb198d4d3f3f54d05f8f9fa7b4dc1de8e9baac185624492653c8c7e8aba93073c92e197074a4c13f4ff15)
(b 156
(k 0x11b4cd351d47c8fa564bc932647f5062a86a3b31115aba6e4997a53a3b23)
(k 0x7cc8c83a3ac916d5229d423f9542623d4c926918aa0ab94e0e550ab94c9e3f8f4ab50827e62ad659d4a08a71dd1d3249932e6a5e83fa9d3714ba6aae91c5450932c92f652df)))
(b 103
(b 160
(k 0x2b4a1264a98aa468ebfc5395a5883d4c81e9fd42649d40d7478aa568f86b579269b94e95)
(k 0x484ad32c3bacc9703b9fce61fc6137c6f3494546d1f4755e990d28a8d629b1555c91c74be7e88ab7d315346132c933f4fe534fd1dd5e8d))
(b 117
(b 119
(k 0x22408a896d92149515474eaa12cc22b57474ea44926a2a3699)
(k 0x99142588f64995e1b6af35cac17ea6579631f3f53714294a3a3f8d6579261313aa84ff2bc933dd450b3c869a7ba62956d81ff313aa84932b4af2a43a8d257a5249a560f15))
(b 152
(k 0x27f2155d1d03d50acc475239ea623ea9a3c9520ef31225152a54d4ab6c23a774554215b3bc744de7f23079a4c552b0712954a3a22850954894552a3c8923aa9a1cca96f9fe8d)
(k 0x46cc4a137caf0af48e6a9483b9d4692bc7f1ae0eaea54b30db5495a6f9661673137c7f4ca6a8584de0e64916a72c5151ac3596253be676133534550722aaf1537f967310ea599fe83c8e3e73))))))
(b 156
(b 167
(b 81
(b 154
(k 0x2673d04cd64e698c7c1d5423b839c7d5a5893e810b3d8d192685f2b6aec50a1469325695e8caac26582a686d468eab7)
(b 196
(k 0x282df2fcb312445254509324692a9b9bec5142f70716fadc17d425b91a4497a0bf372dcc11ccee81)
(k 0x1172845f9020beab3dc814c5428d2bc5795662902f10c5579027b88127cf78bb6c0819eddd4150949504af25ea08e695956a1b489bd45494ccd4acf418bab22ff4b0a0a8481a9d5d2f4ce6307)))
(b 91
(b 117
(k 0x15357e5d2b4bd6347d472f737)
(k 0x15a4a97cbd2ae8ca3e6d3dc20f574dcbe10307464f73697b632dc13273206325797a4f92a7b8ad284952acb62849947cdb234953dcdb511f66dacc3b94130440a9a9d9825bd5cbe2555e5e9ef1d))
(b 71
(b 105
(k 0x699b49706921d8aa12ac771e4ad1b6891693ddb6950fa39a3e5996e99)
(b 154
(k 0x991bd3b11d9da3e699560bf3d62d1ca0c6412f3b2acbe8c9824653357)
(k 0x23b4755c55e9aaca92838536ae5b40cc417e928d8a3c6da65e9b7174649daa646aeeb2a9a2054113c8d5368e4c8a8d0632a1)))
(b 86
(k 0xbea12bcc547d37324d30836d932559e2698bc545025598b2f0ab2f95e629ee6097a8f9a71d)
(k 0x162ad1069525c5458258a6e4ba84c92cc285ee5b9562d891a6495284c1629662f04a9b4b3279624f92e629072f04aab6ae5589e3783ee8e5597d2e4c9171d)))))
(b 179
(b 154
(k 0x1492f41e54e448fe9f2ac4cb7c506c61279591a664583faea8ecc551524f255ab42c71fd8ade5e96e3f9573d)
(b 119
(k 0x4dd8adb52571534f134c524d653a3a5ea6f07)
(b 175
(k 0x5052f24d072f4f134c4dc6d2f6c68c966a7)
(k 0x35aee4c956a10934095ebba3edb17a0ff1f314526a7695095e55c1cf113350ae69d96e5e9ee55a6e8dd34d31a652d2128f07a49e20d240b4ca15055a41d7b31))))
(b 173
(b 160
(k 0x1ad314dc93315692bc4dd26c90a4d4cfe52525a397aaca7664c7454e926495eaca622caa154d594c4ff331599ea6e9884dd4ea1566a323)
(b 154
(k 0x545174ed5522547525331499995b2515191a3a64a673137c566ae5e93e0b360d6666163acae29f9189329d472be773d)
(k 0x91ab569565210815b95246cc4c92bc891719ea4aa2ab264849aa495908c929c8912597a7aac967231fd3edb)))
(b 185
(k 0x83c5d0d48c45c992da1a5466645840a855922c9f266464b8a0c5d21434feb102d93d874467622e8cddd4d998abc1c5b20e2dab3632ce46a704fb6cf141d8a539a6c9)
(b 119
(k 0x13d7bc75114352127d1934d1b04ad25193594eab93e499133b)
(k 0x297334745b0819d9a67bc8c48d025391d3fa368c84c4ff1d22e8d869c7663532a26294e9ec8cf7b3ac424e9245a1ac18a4cc666b19ee5ccd33de46bd))))))
(b 171
(b 86
(b 124
(k 0xfd1a53d15a4a92e54c5c8bbec4d6427c854cd4db9ea2ec9)
(b 152
(k 0x555f9423a854cf5033545d4d0759e9665594a9197a57a9a196754f4a52be2b29)
(b 103
(k 0xad5cd4b0dd234641fd664b8fa9094a54bf456a424b95229b293c4fb45e2a5f14a8f85992c592a62aaf)
(k 0x252a51d4fb36c9aa9a4a8ea7c82fa97159d9e2117a5a231529eae07b2fa2f3d294c93e63e8107ea84933595e9181fd426b22c932be2a0bf3d2ccaf25592c5))))
(b 101
(b 103
(k 0x12b52e8e8c92c6f11f3f9665292a5f)
(b 124
(k 0xc2952042de2e88a46246f92f4d2568960d29530a2ca9)
(k 0xfe4b4ecc12340a1a49a4eaa68f2549825f883a54a56dbdc3f8369d4d678893236467d94a1077c9d54d2f516b72ceab85497cd62a94a3fa2216f23154a5444694586faa4a54ed9281)))
(b 113
(k 0xaab7)
(b 119
(k 0x40d6c4b2acc55cc0556fa05525f)
(k 0x61caf314f95cc3fa965796615b3d51caf1dcb32f9831f107579f2a69821567f3b88e4b8b70815594d2bdef7747d53181559eea4903472525b892a3475535561d42113494a82a6cf55340d5cbf15)))))
(b 155
k0
(b 176
(b 101
(b 175
(b 82
(k 0x15137c0f6ae9995688a9441d4b0b0df3c66e5ea324f9926d1165b91941cf114d03399192a81ea2d195291af9)
(k 0x449dc8b09fb3aee5e9be85a3e9b883d8cb32945694a59a7eae41c132dfa4a367dc65037c9cc8d0a57c885a527523499296c620e949d4a53c66ea6adc45942449325291aab))
(b 183
(k 0xbf9b9d51f2942fcbe6094a811299b94a9f90b4f9ccb31079baac2356e558e65282aceb074851f27d427f)
(k 0x2324999363081b99268caad1115bb1966528b658d034653f1b4b3648ab9cc61e7a52c2d3f2cd573b)))
(b 167
(k 0xa8d5cb72bcc53e49f0b32f9325797a2702cce7572f9f25eafc37cb7a4aae9da3e548599ac7955d536285f0dd4516cc53e53f40c64408ee2341855a812ccbe4198a7f0fe157b99fca951cb32f95eab)
(k 0x3fa773d48c3e4779dacc8308148e7a6f966bd1075589941c4cbe4cb27cb34f6462330727c17d02df2ce76c915e7c8fe8ca664dc9f40cf94659217e5bd257b2b)))
(k 0x11f03ed7b1f25ccc874453716c468a4d5d6983854be4491b43b4086d0ed6e5988d254892cc9f294bd69c8d3b0d3598ce5294b3fa66ab)))))))⟩⟩,
⟨⟨(b 107
(b 194
(b 203
(b 65
(b 76
(k 0x40a5ca5264a142c344ff40a667bacc2de9a7fa0e9284b18c974783187ce641dee91)
(k 0x12e12aec48b353540513294990cd488a23198e529346393241976529843498e4080f87691319fc484ce83a5e6a92e418bb334b7496968984116c532457293))
(b 69
(k 0x19b29404634d4730a72583a19a65132949b0cd7ba6a89b9cbb103a592263932899ee528d24e85339891184992cd3675)
(k 0x9939a964d82659a8326daa4f2e45314b5b97225861639521364f16c631cc49335228f0d503cb64d8491a47532c9b318c72644191e7544c96970296963b4d8811d46918d224198e7f)))
(b 189
(k 0x19d5927d334852f35474a7699e754b24299a764fa26a5a5e491217bafe83a5ec4a72ceababe9fe898c59cd4b92e0c297abb7afe99890bdd176755d4957dc1a271d)
(b 168
(b 207
(k 0xcf132e5351d49f3344ca6a55b548ea6f0709ddccbe6596e71936c899b59)
(k 0xeb59b7a6a6acac53576c19ca29babaca6a8999a8eccce915fa6a52bbb0e32eb283d0c56507aaaba2ff594d70e1a7b9d66df3b))
(b 196
(k 0x1872434313981a4f3b4a52d1aac3ace9b9d29db1ec5c752b1a2559d2c68ab81ab3630b3d4e3ab1890dcd1138e776f226c8ac658eb290a5e02fa4572bb4bd21b9866d4d9b4d5275cdab33)
(b 182
(k 0x1ee9912548aec814b41a5728ea4299b9458ecab7b22accd49cacb07)
(k 0x32ae4be4da069ca04b71079c82d9ec6324c612f87e911013f8e62d8c68986726c69264c71cc358fe3187e2983f18d1e915d9c777))))))
(b 158
(b 110
(k 0x2b72941cbb2caff29431e133901caed594897246b12528719ef914855d58d65948b6a04bb266734d3129ca6212739a6a2e5d816735ade75394c5171a23897206112ead2220d36b275)
(k 0x9ca4a71a042ee4a9142c25cd1489c6549326a8e3444b1c950b4e58eab0bb4896665932f70ab2ee4a45e9a4094d4d41ceeea6aee72156612a4990b32f9aa719fe8105f23d764c98e52a46b33b))
(b 176
(k 0xa6956a1aa6a59079d94d405434ed094c6ca13263adce70ea4ca025d8e61ff434456355d94ada972d2b6849773bbca444fd31b2a133944c5dab655a965dd114054d4c509b29454fe2729)
(b 185
(b 166
(k 0x18e7f0c74b972bb2daa2c5c47563b6a6aa284bae48331e5b5b4fc1567f63ab6b38975caf74d)
(b 93
(k 0x10196a04990bb488ea859424cbdc244c6ab)
(k 0x830917b9564e93d2d24d53294b91598ea76a6a667a8489cc934eeb65f09ddfd062d8f652972a707541c914a52d31c9a1ee39a452d284ab31a7616e39d6d3f26cbb31d4a7f)))
(b 95
(k 0x755d9428993229b2945d212663f8cf3fa1907244d53347316e7f0755b93267adbdca1aa6cdae64bade4fd4354e3a2eed559e662170720ea692e913542dcea4c99eb731)
(b 203
(b 59
(k 0x1d5224098e8f05b99d262a49131c754797c4a59a488ce731228e8b63989e53956d5)
(b 50
(k 0x5da5c750fcab24c3296e1d5025d93a8999c7f09d2449e939727316e848e6898489d43320c731fc2a7872d972a5a4dee5f)
(k 0x28699a5a9aab29d833ccd3b6aa270912d6a8c625a7689cac1325fac89948a16f720e20499a69ce5da164e9cb31)))
(b 68
(k 0x252a9a7709564b2ab274d0c61a9a94a665d9cb3109fca517a18409325dc5e561cf59394bb2648144c73a26a69ca4c9772984848b9d4d4a4e52ee636d)
(k 0x48522f742d594e53b22e6acacb1a3aa18c77488f17c4b66e661ce7605b4f8e655ccdab091ce94a161574d1d507489594d54d4a53b4e50331))))))))
(b 111
(b 203
(b 162
(k 0x137aac5d314a54b252a4d74b2a9263a5289d14b39565298e3de529b8ab31c7544eaa20d4f350ab41a56528be3b92e4d48f25c5f498ab15c6717c772568aa969ba5cc72d)
(b 180
(b 185
(k 0x1f4e73dd2b594106775297ca5a269d9a2958e6a1)
(b 68
(k 0x224c708f678ee9d2cc9517c8124412da241a9c498c6258be97)
(k 0x399dc910a5309b689494cf0de3ba844b844a5cc63e99e478e69592cb6926bc9b65099e958a6aed45524e7204cf0de318ee39a862b85)))
(b 108
(k 0x4ec930a637adc7720c318ee4192683a622566af708314cde4b8389026d98ceeab)
(b 90
(k 0x14eb74c537205255cc40d29a6a2e536629b8a5a3e4aab15d16d3131d598b8aec1d255954d586433b1428b8a5c8cbb94a62f70a914d1e668ee5392e0eef73552b3192749)
(k 0x5391e530a63b8de830ee5586f2ad4e355262596c5f)))))
(b 179
(b 168
(k 0x44cb714d3b58d2d5bcbcc9439f06bdab265a46cf1265392f3713bd3a5ab7942b199749)
(k 0x9697d1333c88a66aca527ba8f3149485a8a9c97367a2a928b3d1d594d65b092daa5a8aaec8ca2ab294a968aac6a49732ccb74b53758e674d))
(b 187
(b 135
(k 0x4c46b2428ba637308f81d0c99c54a10ee55cdc97)
(b 90
(b 185
(k 0x1254c498a92aca976f48d831895cd79aeaaaa4c5d47)
(k 0x4ce1243346b9c0d2550c40c771d9ccb08b6b794c4e51781a121cd4b92a623117381a4630f394b6129892d152628baca7286d9c45ba692d4958e65))
(b 108
(k 0x1ac45cbe142f7204ee5594d45c653590c930ab539264f8be6a9b6a3a66531372b8ca83)
(k 0x92aed094c5351439ca6a989f4a688641a12919a299db5832e67b8fa50853a0e6e848962f96c0ab29db612b0a62535315653555525329ee5083127d55a855936d3551e6f2d))))
(b 195
(b 196
(k 0x969eea1ae69acdd6d2c32533c5b922c2ae67185da4481564db284cf96c5494ab2b9a721028f5b99e6d9ef03)
(k 0x1dcc73705598e5b150c6408e6478a4a44f758ce35cd15188a4c94f7329494b5739b83ba04730d637a0618ceeab29c8fc2aec83096d95258a9ee99ac323))
(b 123
(k 0x50c5b16551e4622e7144539a1ac62ec7199a4535037a9e868aa6e2f81bd4f437bacd1315f99a12b3aeea98bbe162ad1a6b2d)
(k 0x21653355370ec8f26e1ee9111384a6e98b8e668593751d134951591a0d43))))))
(b 103
(b 123
(b 90
(k 0x23ceb07234a715c0c65b83a52b3264a5092a3e963f8fa4d8a6bb)
(k 0x16f5e4a14e4358fa618e2508ff15091c856ea59860feb71f5138a92c1fcc62ba265094e5292e479643dcfe40976598d6479c64c8a4d2d8641c63509d41bea69f))
(b 195
(b 112
(k 0x1034553724e2d8d6278fe930fe731dc8f102599b6112d51fc9516492a3c7d489c663)
(k 0x56c77535251ac31b55030d61bd261994a538ee478ff534929ee7391e91454c6b71b639aa6938f741d4d36cc647b0c4e59d8a8ca93a4a3ba6a479c64ba8629a8324c751ae06c7))
(b 187
(b 118
(k 0x5e5491fca1093158e621838a947d284fea9126971394b60e8b847c0d09a6891a0c8f92a4414d7381a6e50a86e3)
(k 0xa520c9106e4183721b5483926399c61cd22b7284549b64e8e671b0c1b6970f48639a5e71a423a86b524db08c931cdaa1fd22bb))
(b 203
(k 0x48adc599aa488b63f99a08f5da45159998cc718e244c32ce668321642ca963a5a5d96e668bb31c93b34895fca51fd2273)
(k 0x4fc2dc54e70476692f230c7919aa354738a86da16c3244e326681a4a29a92cfe2ac741ded43)))))
(b 110
(b 91
(b 125
(k 0x7d2274afe3caa66723c5717ce31bc3a96c63)
(b 90
(k 0x12341c811d4992ece714ba98e2678c6d131c5b)
(b 118
(k 0x184cb)
(b 76
(k 0x29b595253f16c9d0816893a3899e7f42c41e16678a740acce3)
(k 0x2728142c535669f8b685c552112f52cb36694e0b6cd8a964e3090a6e3a4750742c5b918e6718e98aa562435b4a5795b52558573525154ae9667)))))
(b 118
k0
(b 95
(k 0xce911228a9cc091a3bdc8f31d2c33091242838975b0f92124666485332854719820693074853174c74244fe528ae4691e5d86687c5703347a9625ab67484e7f3a815d771d4d47b9d513264ced1)
(k 0x14b345072ec4b35481244a120e1ac9919d07204666a92248cd52044b19c914cc1bcea25902899764cc74a60ea6b1fc672443383fa64811bc9a67a265292c1d54248a266796da2a7))))
(b 108
(b 152
(k 0x106a52ec1d63a2694a4181dd7691204a131a5c98a529a825b447714e9281a7c4d5075663a41af641da22ed354a6969b083b35125da6a949324d90293)
(b 82
(k 0x12b284d50756aa565098c13b4acae3a88cb633d3b29a7c6b14a1a31535a0e6a86a9bd33344a6a70cb4a8be93)
(k 0x1d2bb4553b4ac83067a5e2a83a4ca10a16899e8aa7cd5067c8d3e5d90739ccf49949565352ec29a214f976db39e764d93265)))
(b 112
(b 95
(k 0xd13a48f11289a5a4b8e67199cf710325c692251e7b8c2ac9b6719d44095271b54478c6399261678ea3c937a81da3c7309c9310c25cc647bde9691)
(k 0x91294245071cda21fcd114c373548e9ccdb245522da3c7d1ec772549938c0c724c4c816791e2968f15c933dd229720e95952474a93554b2183729926a7))
(b 95
k0
(b 116
(k 0x2869dc749d019c753e68a3c7b10b4893e3d8ea4c8e714406f4998a5adb2850b4e86d9225347a9c63)
(k 0x1cc0dd1e2b8864e8fe3d892ba4e65089d5253549429b2b3ea4b1340d069f1393699e718fe8592293))))))))),
(b 112
(b 99
(b 166
(k 0xb9ab50f4b54f4fd3b4949693efd41c3e8be33d47205832855a4a4813a60e5ecdc4782065b6f22e9ce0d6710f475655a14acf4fcac2e7394b6a616f8c9f58321e6e5ea529fa7612da9cdd274fe5715)
(b 110
(b 167
(k 0x9125c870c38ba4a9c949595fe2d4b4526daaaaba25349929fe4be2e12f553a425c9643dbe5a61095a76872d8c62594e1997a3fd9c17ee67093e43a5619825cdc9f4b942102439d5d34d)
(k 0x95a1d030810fc6321e4e52c1c9f3f40c23aa048f1755a4fa5272a0f17))
(b 82
(k 0x2967396a5e52896439fb0f49d3b4a52b31252a5a1dd7283a5f1722e5692a508d62bb299d97a4bd3b0733b90e2d9429592f6f2f65b15)
(b 89
(k 0x15995d24fd4a4ff40d07)
(k 0x256aca5f174a52d0fa2565f21c979daca67c55034650f09f9589124d2b8c828b952b4a4a13a62a83850ab49f1450726e8ca560fb6f8aa44e1968a399f1725d2541d272867673)))))
(b 91
(b 166
(k 0x28f0f495014657b4fcd5147b882b57b7328716c19d3370a15ca7e6a9ae368fefd0734fab21cc994b4856385751d7229c81264a92a244a7e9693f4b55aa135dab2b)
(b 180
(k 0xe6a4a5220a7ca72b429cad39a1e708ae610b956a044ba2e878fea115b8c8a12b4e63e9028197a91)
(b 187
(k 0x27e9c923254dd270cf4f91e509722b8fe1846d1fcd73290317)
(k 0x15b0f45c9599e9ca5297a4e8f495190b640a1e8393e53a8e4b8496b6359d31949c5cdde749faadc8c1e4994fc7f35e2e92a032b3997b49))))
(b 113
k0
(b 111
(b 75
(b 180
(k 0x8aa576f49cfd48c3352c98a9687a461dca17e89f95d1c55e2a7ea5687a2e8cba4569221f98e4794f5b)
(k 0x50cec7d56c8d20422b3b4a82ebfd0f50ab64491a092890c4792054b51050ca5314dd27a49259da5691))
(k 0x455028998c1432d0fc919d8952444b2943f7e89bcb4a7319dc8a89696c917e952319ec95a76898b648830cb669245fa9f1339d89695e562b51727d0343ca9245fa8f))
(b 79
(k 0x7313b91a1ea7ade9fa2e89a8e99a32a72452f21cfd2261577ea8f2339a6647a32978929cd3b23dde9f)
(k 0x204b294a52d1549d2b43d1346502a731ca135c910c78aa767ea26b7acea3a868c867a2ad74b44b626c759e569f))))))
(b 118
(b 111
(b 175
(b 179
(k 0x2ae9f0479bd3e8994a45d44930a8d25578da442eb4745d13399024796e42a4a08178d26baa2c2cab853c5ebe8aa028c93e42d495cd5b5b68f2d)
(k 0x96d1d269da278b02dd24bd49dcd190969ce7a526164e91e8cd6c13abd3193e9dc5451d3e5b94a6191e5353d4b44952285a5b47a492d2dc914eca923ebafd))
(b 168
(k 0x29ca10dca521428f4944e4e9788993e851d4a5256570b2741854a3e889c2c9f2550a408854e915525432d)
(b 98
(k 0xcf40456e5b153c53709bcb6b6147a4cad154dce65b9fb0b1069b9fa95a164ae5b13)
(k 0x2949d4648aa3289924a916c7e8c346d494de2a8ca4496a3283a265494a1ed0718c73464834888593a3b9224acb4a923eb68513b7ea5a81a26226a912b96d6e164ea3293))))
(b 91
(b 101
(k 0x1b4811951b23c0756aa4625c2d0345d022040d52256ab70b2649540ce647d2456d2b85a4e8c95a48d0b4ad1b45cad40d19144e647cb4a4af69da7e4fd3d2954d95a5b13)
(b 113
(k 0x11342cb46524a1032b89ab4912648ba5a92a060da40d24998d9229d)
(k 0x1131fd0b24442e368ca2e4fd2b89b541ce5a44c4b3f5014651795a96978494ca6f16d830e6e925e4628f494951908f3aa5b171fa28f3f4b4975a6571341daaad)))
(b 83
(b 101
(k 0x12752d1546d694ad3b44d5b26e85a2aa107e83a2a8c8e6ef09d92c9daf93e8c83aa74996a9022932b4ece717)
(b 113
(k 0x45c4950a32a94992b429485958ef1335c06395b5cef44e5a81a4a296a698cef5c477266360df2b454570fd2f4ce2e9d)
(b 97
(b 189
(k 0x52d1544c47a5a8997e4b2069297e89b5445cbf95a0694a32619cc2753b8ba269697efd)
(k 0x44c5fa263b9434d42c5f856c4ca546e5699a5ed716795a669da5e8cbbcfd10b29453e26ad54656284a52a67697a6717))
(k 0xa9))))
(b 87
(b 101
(k 0x1498b8e6b5c8d1544c968d20b72dd7d478ba2a50cac4e8e65bb1e1032341d151f93eef)
(b 113
(k 0x3f95a814b4214c64c8deb730cd7115778a64ac6f7e88b9b46935c850efa493242c6cc69d)
(k 0x56cad152a4778dea39d29988bd3d0151d5744c8b95a78a5a89b54618b6a392e8995b2395842cfca14cce916c55cc32dc8dfa9f)))
(k 0x22b23115534a13f519216c9b068aaf69d9fa8daee83a968cc8ce6e94cc9704bcde929d9d289852646974653b127a5a5656d7b41d4b49d3f46d1546646e939a9cbd)))))
(b 100
(b 111
(b 180
(b 175
(k 0x2ba938b1cd734ec27a63a5c54a390f42d152748515cc650a7643d0b49d6c0af5b456ae3786fa790f5268efd0bdafa9eab848dd68f2b)
(b 168
(k 0x22aada9f0b254714ad1b07185a56e728e89a84186169584eeba374290f3b94281)
(k 0xa3c4d150818aa36a29ce959268988ac0513205434d43d0b10b0838598d353c52b429fa87878c2d155091928e9ac2cf1285275b)))
(b 162
(k 0x91bf4bd4ac0ea578ba0c51d428ca2e2af5b41cada574791a6a1432b215351dc8312b9ac5d0740d2445e6a42adc91a56246fd4ad2541d3534a2a28f178ca7b13)
(b 90
(k 0x22b3ba69dc932744092639c81254e65ec8ca1)
(k 0x1131023793f231428352d5b13a0e75b8c24d13a2497a19a04959181aa04718b891c6c10657a6912a49369ec4d435124c0de813b8be288e24192a44d260ee7327418d0ab7147214de3ba4e95a062ea3))))
(b 113
(k 0x1e485838ce631fcfd1ec1c53a22a7f4b50a858d240889e4d338b84893a5710f488c68acb5de8304ae9e4b20c858b8f63b841d1525cb46377a8c246168da962451b1653a51a2e2b62693)
(b 116
(b 99
(k 0x8aadc4bd1b8b92283a16ef06f8a96e2f91245d0b41cca4e91ed713f83a328b8439cc6f2762a77)
(k 0x12b085a448b919cd172847b3bc25a1631a0c328285fa6f42d164b829b578a8ca8bba53f3bd251dce60927322ca9275069f))
(b 110
(k 0x1aecf959fa31ba4a7215073bc0c639b5cea5693e77839ca50b839329b04be6a4d8b9de13d95c2d1b27d191358593567a3694c5c1bcea4b627151279ea268bc1daea3)
(k 0x934da2e9d9027300d32b4fb3d0649a722c9163090313)))))
(b 136
(b 110
(k 0x48d7b5b096ef1ccfd0b6509ae77a7c27a8ca35ae50a360634690f1577a2e9b0a6a455d26250cb62a838a13f496903174f8eab922a989de102756b883b0c1c5861d4b64ba7e2e5097aa3)
(b 111
(b 91
(k 0x12d30c2d033fca31c44b6169140491922a945d1b096ab6168c9369ba76a123696a3248a069aa629ba469d)
(k 0x22b5d4ad1909b8591e539464e9533109b9691e4ec8c20315959aa9b9fa4da46a10696192a3e8ee7e8a98ba664d82765b39d254b26d429f))
(b 113
(k 0x12634cb6164c946ad26cbf2a446c8d418fa17d263495a519369d)
(k 0x1229f4ed2d23d0b2a442d228b88b9428722a8da629911548a7ce642d1747a8c42d15438c6408f64540e70b95a762569d9ce2a83494fd4f84f91e91c2c2052d4fc6c9d05b4b50e4c943154dafc93))))
(b 97
(b 110
(k 0x2465b1cd4b26c3ba8ca1)
(b 111
(k 0x2374b16c43ea296caca34cc52d2fb9936508e69988dc067643d314652d44d0b9592b10b95a974726d3b60c5b4ce46f1)
(k 0x95c4d234949d07748de2814ec43d528d88ca8d2285942c3053e164dc8ce60cbd067f2b4cd694ec81418205071b4942064692a570f4eddebf)))
(k 0x45adc8332a26bd1ccad35420d3a4a847cad460e240ab41074f89a3287a84b65255b29289a852d25616275011bd0b489965384be2e29f2f4ad2387a74992b50b13d56c4d7a93))))))⟩,
⟨(b 174
(b 89
(b 171
(b 112
(k 0x96c0cc33c55d26c83aca969a224b3b54944b70734b8ee4da84a6a4689b3c9da9a72896d3602a5a827ba129182ce85a69e29cc0d09948638b6af2849b125ad92d54d3b81ac44b93658d2e0e91)
(b 110
(k 0x2cb0127f1348d3513181a7e91cec4bd01789014c88a5099e6389fcf54f89d344067a42912a1a5626612a4854bc48d26607291524891a5099636861234a12450a1442b6717ba9a84a9359284eb07)
(b 105
(k 0xf11e24ca923a91a714044ca851304a9d4e94ae26cf24456e26a7a06c3a7e84ade1d34d3e4e71e3074271e919673dc4ede30350ce946eee25b034ae5e4a5074b47523602c7)
(b 107
(k 0xd271184371cd0a84b1cc327419ac7348a2788f689a1246aa44258668a644066206980b1c75429074061291)
(k 0x8494e469132d4b24c85224d138cd5284cf09ec8cd22932533d5b49a0644ccd244d542a1229301494dd4ed0761aa49b)))))
(b 157
(b 179
(k 0x5f15f99abd4d52c495624697611a5b5795233d6f751236384b5c99e57a4a5d96e0dd58977ab2de9a9108d2debeb3850d7edf2d15f25a52c1a961975f245621175b5bd7b2db8333d5f3f)
(b 195
(k 0x2bf314cd3dd5a5291106ada6658b8c98a5eb7a672d59cad98663891558991d48d2ac9b589773f)
(b 183
(k 0x29cb933418d5e9f99a55a535b2ec9b11a11b3544ce2a49e2a695b9497656c6526d4940c89acaa4a5a5dc95b60d3656555915b57bc54126457ca614c5792aec49576ad99b4d4a522b1)
(k 0x244ab2649b29ca12dc7324caf33c4fd5671a125b9765c866298c64995f5315f559f2524f94fef6a784f4d294a7ec732dba30c91334b73e430e62a6d5cbb20eb8a9b7b4a6b723))))
(b 161
(b 175
(b 203
(k 0x15261984d11dc8d274cf32c6794e96a5248abc3e55e48aec38dbd30a5a63cee5d8b996d2d46ae483a5aa2abe9aa7aa694d4b59eb7)
(k 0x4b56d3a47733c834ac44a5aa78ca488b9b688d67b4427cab4b5725495edd))
(b 179
(k 0x3076745cb74953f4b4e7244e51325da265b8b6bdd12ab8af2e5bb29)
(b 183
(k 0x9fac49f848ab6819bab1a9a5a162e34b5abbbca42eee3b6a4a9e95b969f26ea7f13)
(b 191
(k 0x18f45abcc32ec4a5727321ce31297b848b9d574a4abadb229696e41cab819d2b11034894271a6a2be911dc8994b44cf)
(k 0x2acb13a55f0ab639d20b7afb8e524c9ca5dab289cfce75dc578ad9ba81b1d62679765b97353)))))
(b 175
(b 160
(k 0x2dab750ca72aca93442dc9152eda6e85b6af295955da4ac252cdda7896adcc32ec4a98696a845d98e4a95661a44e3adbdc234a92edb65b868e15426e8a4b454b0bb259875b53c653752331)
(k 0x5ca4cb70b6b1eaea7abe94894a45762b6b92dc31def3b344bb7cc5d2d16d7ba9a96a7eb0a9e071ceeae5bdb52d1a33f4be5631d5b5de7b13))
(b 179
k0
(b 195
k0
(b 153
(b 187
(b 158
(k 0x72ac53532c57a6ac733c2458edb2644b54d6d9629c99ebb)
(b 168
(k 0x755654d31ce52645b64a33e7a5bc4d350af659523298e61b6c39662bb)
(k 0x12513d5496297d6c1c5734d4fca4ab62ba5ea79499fabcbb176a786196e5d942f7ad9baa696d53692095b4b1c25f6938aa4b72ec21eb65da464a284b74d4cb0f1928ca9aaa66307)))
(k 0x2a689abf5b1626e89b2bd0345cb72ec5bb46872f113c19baa9abeada0733))
(k 0x2dd2546d17))))))))
(b 116
(b 103
(k 0x2235348d1742501153849ee8d9fe9da4ee307f8a85b2a485424375164e90b013fed28b839c564f3f)
(b 107
(k 0x9d22e56c7384ca4e539cf93c4246caa98f2348914e8976e96f01)
(b 101
(k 0x71a142d8f29125c14d2265bdd270cb948f15a52968a4e3189493e31a4e4d48adc1e31d8da4629ae764448cb731105b62474d3c5229d)
(k 0x15325c732a49d20d3b37416d22549292a4651cc9db49232a4dda99429f))))
(b 110
(b 148
(k 0x12508ab8c71a68b6a273f1fe767c8891c53f492341fd96458229d45944d0aa109d9dd8124cb26155d596631b12b458514c245579fe115961850342ca47f89a9d8622c82c4b34d4693e91)
(b 156
(k 0x1b4a4a3672c05272ec2934d8ac4c27f91849eeb6a4f29)
(b 196
(b 84
(k 0x2b28aa6292901114b13a4d5a4a06610ab8aa56589366aa8480a445a6068aa26455555b503526a69f9855265729)
(k 0xe29d1b52938c4112449a3a4e8da7198484ab28b926b6a02911318aa56a4adaad8accfc7f134af54c98a460236942185451646d2862675))
(k 0x7b8da2293e32c4d354044760288a2a48a568ba7f290ea9d9ca4f90a246535d))))
(b 112
(k 0x4a55f1540c0c3014ed234a6924492a733fca12564ad45635174d5554941ab152c6922cd34c24ac95509ff131134aa524b8449c63292c590c4513e50a252b148942f7)
(b 107
(k 0x44d523a995174bd0157432a541cd5e50922f1226559ba50a14a69567f9ee89b344fe028e9f284878cdd2b42626d1)
(b 123
k0
(b 118
(k 0xa49074d3c49512aa6a0294a264ecdd44c9378a9ca109d9deda39aba4ec4754238c4d1b40de21cc5362b3b18c4753b4ae92acc4cf732abc4f8da228ea0a9a4994712869a0ef1546ca17892aab)
(k 0xff4ad1d23a3b8c6958f13891249a74274f24a8ea7fa528083fce51d899cc07b4d4aa2627dfe979f23a84ee571546d0378b74cd))))))))
(b 110
(b 97
(b 63
(k 0x57c440b7cee52a6dd6228e8a69b6276d46c7f88994d4b4be22c1ab3494242c6127fa2629a47250b31fc66129b7abe4d24753475130b39195e3ada4a715)
(k 0x51c4b17c6f19c44dba8ba227fa2c7f45426759495498b9fe8aa3a89826c45131fd6f51d5e53))
(b 105
(k 0x1152362db4989a7238ab27fa128ad349112374878c55593fd2f444b6a3ced0111b989ca63ab29aa348886ebfcb314d592152215984d355d63912031d1eb7096a855e9a78a8a2296d331fe2b29)
(b 91
(k 0x22c67454455a25b085739a27f25e8aacc39cf1ab9ea3a966425154e4f5429fe91)
(k 0x14c1e2cb164d51d4fe3398e0b31b184754e8378d62990e7ac550a10a534444f1bc8498cff073cc62a84a4a8b9ea7f96d22a72cc6a884cccff404854452297ac48b))))
(b 166
(b 112
(k 0x94abc8f0439255e688a4d352e7fc54a1032d34c2408fe5091e4ab1c1e8c23c9c63f952d5)
(b 118
(k 0xc2a51e46d1fc53542a4ab249a52cb0854bac48b04a97d262694a8b90aa90f79da52429491c529286da4f89fd25397888aa847d104712748f07154a229990a8d9969aaf)
(k 0x8727c1baa14f9feb3a9aacab6928ff535298ab2cd5)))
(b 131
(k 0x27c888388b643ca5258a9fe8dab2af4042da960b7232852e3f9161630948d3e97b0c48e2a88986549624286727e12c7)
(b 152
(k 0x27c4a52291a2e4591e979314251758858c25234fb0caf21297a2ebb0a4a9e2e15f0932e52c7)
(b 96
(k 0x8322c292f15362acb22284a2e548db46d1545d5e4990ac71499190a7f8a4c4491016e923d48d1153c551d9888acfe364c4592cd23114a94bcb12962ec3)
(b 89
(k 0x244ff13e63ab65d9a26595e13b5495ec73464b094750146c9289131e2e919a2659fe57d2489)
(b 82
(k 0x1155da5c9f344cb13e4b912b310e4fa5e989fe8b9ea8dac431d4e0ff1525d66344f546d1158cec22e91214d153835a7c89355665291714d63c449f2ccd53fd6349)
(k 0x13ec325cff16656d5e27da3090b341a5ec189f6892f11042952c35392e25d663c55f15))))))))),
⟨(b 99
(b 112
(b 166
(k 0x1f88c855ce24bd21c2b56e62850d1d5f2149f5ca4c3c52d5e8a39f4794b4855c8eaac87fd452d4f90f5324a4fa6a8b89cdb55a67a5aa5)
(b 168
(b 181
(k 0x5a64a810be28b6f53d7b5e90f1f57c17d32c5)
(b 136
(k 0x3e547195592f43e55f62c5451c815cd249f)
(k 0x29af933cad5245ca9e7c90f594a41475ca2a43d26f624b3b4b5f250e249da8e6297a8a88ab16be94839e6c4b3f48717c75aca4c0b2c592853522c5bc96eb099e454b953e92a5)))
(k 0x337294e56d33c9698b1d3e44be62af972399532e4a9d7d794ed6f96a5214d4a5531fa5f8f12da8a635f129b79f25be5a7fa1d8b15)))
(b 100
(b 147
(k 0xa3ae4b74a5352b5674bc1bd729790e56b1417d729795a6784b17d7b1715f9793a9692e5bade9490715)
(b 91
(k 0x8bcbc5be7315115b490ef91d42b4dea38463388aadc952b4892fae48aa2617d1544c7fb485cd6e489325f12cf953e2ebd)
(k 0x439cdf29799e56922c508997d524baf6a2af496ade40a9e3a891205cab92268a96e6788a95a6f037a6726bd2cc8933e2e9fa14a489ec2c2b2b5150ea439228a9cd8a4292ed7)))
(b 136
(b 117
(k 0x3bd5d254c346cff0d7b795f4990e949f24cc54244816da6a31a8e3a83f4bcff57c1be2a914c830d5248be4753fc5b3bd0f17)
(b 113
(k 0x1170714f885a7c8d20493b9a7427dae2e5032d07fa7e2e568c65c9ae378afc54f927cff51d26b7)
(k 0x7ca669317056a5a9d28f49859fe204a717c635bc933e4b7a7e2a1faafced2d5cc206e7151b6a3942af84eb6d03498bae4d7)))
(b 130
(b 117
(k 0x30d1504a9bd2d8aa3e8ea840e6a12a502439864c8eb1727a7f92f8b81c6be6f8abbc50a5a7f92a7e90e7c97a4c8ea93)
(k 0x25eef12dd59263981de81a9cb56985a5292a7610b4d51e268f89d2be39a76a3ade93149b7abe14389a3a9e9799b51ce22b4b353475aea062eb913197842cb4ff47d133367fa2696c5d02bd))
(b 142
(k 0x5a65f1744d1521422e9d44d72589865b9ae9f4fca121c14cea548afd350b4d51b159afa9e97c5cf106fafc4d726b8a696431a26975140aa815bae657e2678ae57a93)
(k 0x115115b9a8eb3cc51f10ba3a2aef44d3f))))))
(b 94
(b 117
(b 91
(b 167
(k 0xb7ae9d49d284452eca914d50a5445e469290eb3169afa4eb7a265ebfc059398ac4f379f20b8ce57d3f55d6f2390ea5)
(k 0x1252de534bd7cabea3c6c8956d6d014eb74d5b4bd5558f1347c1cc7514cbd639663394a57c8714c895ce5e2b6534947348df208eb1254a7284bb2a4890a6b9c7a39952656ac5cff))
(b 87
(k 0x11b44cbd395454d53149448eae93abeaaa7eae8a5a2a2692c5421e62ff196409fec48ba378e603f5b9d4ad274cb6387cac4ff2f545494b3728a2994a28e7152b54b17)
(k 0x23cbd0ff568c7115438de2ba94ff749ca733bc454a546dd2b7a8e8e9fe8f9f25e8afa9cad38ce92f45e55a4497aa4a2aa53e62e7b0a6be63689830df2872b4570731f8aec723f2f2f62eb1)))
(b 113
(b 166
(k 0x45926f1214bb08ea948b8ad34d745cff38cba94ac6afa929969caaa4a84ea4d514755915f429fcd7254215169cb8e9ac7)
(b 173
(k 0x2467fa4c7b2c4e3135a4a8e6d9224d53136d455565e1c6b116271df48b27442adeb317)
(b 110
(k 0x9794b171238a9de7f98f3952f194ff8ba2c4e8b6459f26584764a8bb1d0a07a25c54ad3e5667f877c55173fd2293)
(b 96
(k 0x1315245bd31394a5a4922b4ab2a0c54fd14a40a625ceb2638529cb9354525a4c5cff05f4f8b613ee50cac71bcff24516528429dec7204194ff2fb94a541840b1d2f20ca516491565271b)
(k 0x1234c50649c54fd4d418636988b32954da8c5ce3085929766b9cabaada6d9964aa6a2edfe7194a29ea3b7b4d4956d254ff2962f49)))))
(b 107
(b 166
(k 0x12ed52dc14d8d12e855d4a9a685b692acb5ca925c858bb1cff)
(b 168
(k 0x5b98f594a4832949f2043951fac9b65658e9aa524094a0cb1f24c8b20c565868f97d6c5658ead18e122c73e5694be766d93b250915d9bd4a56b4ecf957d8e0eab724c810c32b96e42b1cf9aca6b49)
(k 0x14997a3abb31cfd354f94d408163be493a694d4ddae7f942989df1b)))
(b 125
(b 91
(k 0x8112e11789a5515475528f93a2927544d5a50b1c8504bc74ca6ba3e48a26bb1224b9f222c9d244ea1224bc54f978892a44593e445204fd22d0ab7)
(k 0x1771327c4f91345ca763a82729cc8f1175d9964e91e8fa36899ecb3059a7e2e89a0c15a976388127cef5b9668b))
(k 0xbb)))))
(b 111
(b 112
(k 0x285314e49d8e66289724e5b1523c488f6398ba8c2db284914998a2b225a3c7329d4724d03170205e25bba94a24c814e5795665b13)
(b 100
(b 168
(k 0x42c206eab0b13354b4a12449691292a3e9db6c4f61713)
(k 0x91cb5690575098b133f5014d51f3bc50839906570ce89a4d35ad8f620c73315132dc955145acaead83489b75a3abe41cb64627a814d5df0b))
(b 130
(b 91
(k 0x13d44c428ea48856646475988196c5d011e24793a574ca39922129663aa2612ef11748d2c48128ebaab6b6d3cadcd65b0b)
(b 79
(k 0x10a4e94748cf95053596ad30b4f51347c5b5022e8cabeaba9e8eb17)
(k 0x22a85988d32d44ca13bd1f2da3bd9d44e5a42a6aaea3e08f9890b5706198a7ab0cb52585896a7a5d19b338de53cd4755262e81)))
(k 0x2af2359c5cf144c5ba469293a8985bd5de248c2d010aea0616b4ab250a3e1f33114978a5aada8e48a4b0b47d26e5))))
(b 107
(b 166
(k 0x196db13d9f92650a955935430aec24c556169cab2d72faaccfe7a5d8612fa30b5d3f9683ddb4a54b41848a3ad64bb0a1be97652d7e2ec7)
(b 168
(k 0x9365a6adb126979aebb1259d8a49966aa504b4e245ac9025648123cc53a94ac7)
(k 0x526a6bb27c2ee5a4b5414d5318098a8f9f297c74409b67894a6a8872358a1017294b491596292e754b4db3c58f0b)))
(b 117
(b 87
(k 0x4c4d703091ad78581edaf3d898be9ec399d4b78bb1c204e667996488c2073748670b21c916b92d44c7f50a94ff)
(k 0x22e89a94e329c8f23a53b1ce7394778439cc7f35c792446147d1d45513529ca7f840c5d39475132a4615d9ce7b))
(b 113
(b 91
(k 0x8507152a3e2fa5c5b2cc1e2bb2965a7fa4424a976d8d26384bb6e268f99425a8b309229d09130a4a598562586d1852565a0442830a72590c48b3f9120b297244ff3885b32c8b2cd02b7)
(k 0x8115942c5cfd3fc2753e5b837a14d744d171ed8e55d5b4c52d1574b5b64fc5ce522eef3fd028b18e5293a328db48d2d3bca4a6b17295024688156ca51578ba5b2335e2683))
(b 83
k0
(b 125
(b 91
(b 112
(k 0x8aa452d4753535c525694b9231723c2865a6b95313)
(k 0x1e31542d3545c7544c92a26cb36c96a3a0b7accf525574f15052d859f28f9492dca142c8f36e2e55d2545c8e95f9fa72abcf485aaf2d5a626c7))
(k 0x45d134fb1d413942164fbbca744d8e25d76479ec216b34751f45d134f87b27c1ed2f133c4a715d8e8b))
(k 0x1cd4abb))))))))),
(b 130
(b 163
(b 111
(b 112
(k 0x10a2253996a6269a1ea921ea13b4b31379daee93a52b3a5e25b1d8c87c984753b53949d194391d4652f53cde9b)
(b 182
(k 0x26cbf034bc58a9d2ccad2845993a3a9a6b10ee569a6509da1a72d4ea044765a698de97a7225a85439daa9)
(k 0x12d0ed2c67687a04d31a4751bcfb1ec409f650b1450c8596c2c4e552408b0a9281648ea698f6f7)))
(k 0x4c42a49d4d86f589668797b1d042a8d3217a855492a5093a68842b4c952ec5e92aa92849d98a4259bb424e9b549660879ba8c9b2f4b31ed8a07f62a84c93ec7b3dd62ff))
(b 169
(b 111
(b 73
(b 107
(k 0xea59a5cbf2b4a9102a69061e47b0955e8ea7420d66789fea2a5aa1)
(k 0x64a6ca11dd1d055d069d3bbdcb3098be455438ad98cd14765a7f96617d4f3e539475a6a910bb59669689b17796a62a1a8a6342c83ad9fa2b74f8eaec439066491e4b89cbf5314e9f624a833f542c5))
(b 79
(k 0x4e9ef532eca12c41e3314b53a4b4b150a165da042cd765898afb)
(b 85
(b 199
(k 0x56d521f15239be4bd25c5897654a0cd113648966398c268859a14911747d184835493b31)
(k 0x54c94549f2c495a4e922cda165454d3e44ed623995a4eddc29ba7ad97a68e6e6281048ac66212eb15d95268cbc4c53656a16fb))
(k 0x25c419521f35320d2f4d95a5895e8f925175534b54d4bd2ebb244246a22b40f8ae62a169686e17a6c6713162a5aa1ad82a69a8ea6cad285f2c19a28f8b6a848519ced34d2e81))))
(b 107
(k 0xd12cc912fcaf254a9098a048715c6b62976578f6142c52ec9507598accdeed10225c6950c5b5dd574755b23aabab6c18f7311e446846cbd252683d95cf28e828a7969cbd4355d1da9abcde509929d)
(k 0x7fafcc549475057315525095e5e8611d46d214a92cd76ed05343a741bcbb2bdda849fe5f90e4eb24315525995ed1)))
(b 85
(b 181
(b 111
(k 0x122bf2cc853ed0b10b4ec25070b34890a2c55a3e93b20d3b310633446fb79065eb069488318d3b84a3ea908941936938fe4795a8f962424d31fc8543d4d4b4c52cd2ebb)
(k 0x18aa92cc6f1fc832f40a190b14bd76a2a5fb444c5da5fa8c9597a69952494690dea147dda5dac509))
(k 0x153272cc9d424fb24a1a2771760e29a5dc1e4eab9e22434d2ed2b175f24c6121229bc9515425f6b9))
k0)))
(b 124
(b 163
(b 111
(b 112
(k 0x4e5ee90a5a892c48120cad0639ca2276a9a9511d1faee1034d4e63285859ced774bd4f42c7f444de9b)
(b 67
(k 0x1ef3912a54a9a4da1469272859ee9d94d4b6329bb24fb14d9e9923bc9c1374d938de8fa7229a54a6cad256324e66f31)
(k 0x146814c46f177a798a93aa498a729392af113b8da72948949ddee939f63ee161dc7b4e46f4ac4658a858de58a6e6275)))
(b 99
(k 0x16337314c93e41dd7a589f72742ca6876af47f29e627d9eca91277d91224eb376952103274ddfe63)
(b 107
(k 0x2cc9b214ff2b47f29cb72048d2549c8c6a93c4152993c47b62a4e85a74bb)
(k 0x3aa44991f4c6408fec52540c69137902a940c85274831334e4ee8588c98d76112bb549fe4e89395aff232888b65d8f63fa9ca92f58a9b))))
(b 169
(b 111
(b 67
(k 0x2b6b33e49142d1d0de42a125da62129a69f698a5c546860eb4d98a6e7da8a9dd6d375508198a3694c444869a94c0c4b8bb17642ac4c52441f34d28ced1d3792a42d314551f255f739)
(b 85
(k 0x9d1547113bada069ca6c2c4dec1a1210b42e253120c33ada3e2734d7caa4fb)
(k 0xeab129c9d0bb29c9da69ee85c0c9109da25764e92285a6c535229c9064d8bfced6b244f94744ed124d9fe51ac894a728ea2576a9)))
(b 107
(k 0x54bfc4b8994448d769521528d44503539fa5653b5150b4c4851d4f14e9bc9c8ea15e99315da7d93756cfb5390263)
(k 0x25caf29c812551108e8c66f53aa49d18a4b97a176ed29c9d3783ed4e35952973fcc92bc57817765aabb566569535b31a6cfd)))
(b 181
(k 0x51ac4b72a4b32ecbd08abed365ea127e90609b6290658bec3faee5681952b90af08d5ea0657936a362a165b9665d84258b2b4447140caf5c87dcdcb326c9d4550355c26e7129de25c9daaf2f5627b)
(k 0xad244c6b92dcc92c4712350326d072cca9274ed))))
(b 163
(b 111
(b 95
(b 73
(k 0x23277252a6cdd2b4452f272a69be95a5e88ddca6a569ba3685a734f0e69786e2732d2ce324b5397ca233b)
(b 85
(k 0x25af949c4ae5e3aca4693b43e65693c1caaa7319067598fe215023e465314c34d)
(k 0x5340f4bc8925a8ea9a59a72428fc94b4e97a0ebba62475654c4c5a6c9c98a0e9596285be42fb317b9e296a72224a920c810f94b6aa6124e7c8ce9ca169b19)))
(b 102
(k 0x12d8589e7ca240a34d41c85449fc83896c1d1d44a3241dda4a67229e8f214f9a69bc9490a6faba83a1e112b3184851fc8116642be69a87)
(b 98
(k 0x4c69b373b52f13797a9a7ca4e2acac2632f3fa931112d318de788aac49f739)
(k 0x1e2948f73941d1953511139a68f643a56889494bd11839fc8f40c4766e93859a24951fe720ff4f59d3142c535af27959078894f4ed2746606a7))))
(b 95
(b 126
(k 0x1627f3e51909e1bcbd0b087cad394a6d28712f1ced2888b4ce5114bc6e6f05de9b2b4edf209e734ed2d10b3940d2f446329498c98a7297a922d363a684c69b634e50f27)
(k 0xa91bc428df4d0959857e9c8fe535395490a18527444f91ed8aa737c0df1149e520a994acd0b4e527445ee444bf2a60e1fcbf49ca94fc31ad290952c50d69391249e423aace9aed))
(k 0x2a404b42aa51eed2548711962a564654d54a0688a9c5f9662fd2b4e5192351140d4e0f9b490e93a1418e569503bbe5119ca56992b5aeb1)))
(b 169
(b 154
(k 0x26c4d98a4b966a74444281cef7254da0eaba22d737d090b6a2495514854467249475214b31397caa6a5a6e97ad68e8b6c96b6634d9beb9)
(b 148
(k 0x26d392af2f0998882069294a72732fc854cd2f4d9fad74248194e8891e4392a508969f2989ae9c98c2248192a626f4bd36b9)
(k 0x4746353643ae4d709b444a97697114dadaa5726f031a14972a5334da226f85454d31a5a9b29aa94cd1f5ca041628da8a9b2f)))
(b 181
(k 0x222b921caec948d2cd390854c90e6f9425f9365e98a4b9128482c4ff2b20d570fd2c4fe818de47a227b2bd72f1106958fe07fbbcad7257a2221455c873fae4d7264af2349b25cbd3b5628ec1ca9)
(k 0x7caa64a9b07ca4eaba6d02d725608192cadf293aa6b9042a6e4a9c98a3592e44a1224a40a6d39425035cbc407ca15372555dae84844be53907ca164b2b2cd72fb))))))⟩⟩⟩⟩,
⟨⟨⟨(b 103
(b 189
(b 167
(b 73
(k 0x2968312410e77231d4d716ca144c248fa6193b91a265052d44d427307344d42a314d81a6292a46ef)
(k 0x298a1594c31f9cd134bc7b48c9b131495de298814c52d44d2739a9c046c34ec532d84335936419461873148ca144cfd494e69f039ceed2939428994625f73285fa7f))
(k 0x5d5293c54113656ad247bfd230c3928ea0efc1a0291c951e7880e735bd9068593a5a57492a52852ccc34b5fb0b050d048f204b1568929a4852853e20d1f4958f13))
(b 184
(k 0x40ab57f17677ae4b2a065c877a0e5f1b49c9785ed4b42c9d4356d371a66214b42c9dae52cb977c2cfd167ad9aea0a9b1330a74a9292834bf4ef52d1e2af0b394fd15d85cbe369ba3f23)
(b 175
(k 0x2062a42922f15754d3f445636749fa10b1306d78a9b1b30ef6534b4319de92a762db3b53626808b6d15fa969ec1e31b4969625f257ea768f9de8f)
(b 98
(k 0x4be52ff4b463c2d4d50494a627fa5aa68369cc872ec9951c5447cff49cde3fd274ccba23ef15358f13)
(b 76
(k 0x29a9159d3111b29b5d1f1a4bb13b8aa36899fa7b07f21d0a349768f28c23e368a986ef)
(b 208
(k 0x6908340a063c4c38abbd0b44c3fd1256922bb35c989fe81a36479fa808acacf3349e261cb2f49e1685)
(k 0x3953130cff3c46922a5692247aec4c50b72a9a47d1b205de174810cd768992f2e48323cc742e443be4a93897bfe36a0a9a0c778aed4d898e94c54d214a6c6ca307b77b0e2b7b)))))))
(b 112
(b 166
(b 118
(k 0xe69523c3da56a725c4ac7b2853e5391e42ae53f071cce4a94a4e19c979ba3a494859f84b78b6d4dd5b2165624ee9495335141ce569ba3e5092e42bc692b1)
(b 199
(b 111
(k 0x2569710a4b91a3e913892048f097968969391e8fdcc205463d93f470b19d8f64b9424f93657)
(k 0x256973148aa3a9b1ac5690e259f2a314999a3e92899bc54528c3fbfd3f474b0b22258c240cb55a26e8f984254fe33ccd1d27ca11336b8fe8ea5daab1))
(b 82
(k 0x12d085aba8ec685ce44fd96a9b35454f13fc9aac2789fe9282b65a294d4893ff12a6cac3fcc528d3556a4aa68ea29a952a2f1474a93fdaa0b77551ce328d7349)
(k 0x58cfd5b28cad2251d1fa519628ed25151fa9a94609b78ddcff3149f3f45ca8d1da49752b))))
(b 167
(b 117
(k 0x475364b54c3f1fc873bd2b12d3e874a54a114d98a5a7d1fa56199314ad2905f3e937534b4f6075949f50ea3)
(k 0x13b3bc97129bba5e12e8f94ea69b032a7c819d8ce3983db54a327c85244a1a4827ea6652047309740cae5ab9))
(b 175
k0
(b 171
(k 0x1494055d4ed554dd2b47cf93f4f113347d6262aeea3a9a9dc9425cfd5898a7ccd409f81d4c25f535bd777eccd627c98a539472d)
(b 156
(k 0x20546ad26c0ce634dcbd2b08760d59394814c6a69da521033eca53149428ccf494ae5eb106340a5e0c2928ce40ac4c525ea647b549484099c7323c4ae767b102a3a492503e95d632d58ca327ea6b9)
(k 0x26aef1cd3f31d5314597a8c1472f9a8ea92a7e1729aaeaa28e42166ad72da4297325262a29d6a6b1))))))
(b 118
(b 107
(b 166
(k 0x20a644cce64b937a2a548102bd366e2db3796a8a137b69d493a66958f6f1a4a852515b95aaa8fa528da8a9285f5af4509f8ea674d496921ec41a7c752051d2667e85)
(k 0xb2a1425dfb2d3e4f13bd4d47c6ba9a8fa7e77a4a78a4f032840c6478ea4cd25f250a02129a2d254d6b9df1b24a508ea09f72cad374bc976b83c503497795d515254b67f0b))
(b 111
(b 98
(k 0x1150a8c4e9a29b15969e32b47c25b2b4b895399131cd0b3bcfd3d8634b49541d248f)
(k 0x92a3c832551f4a503031be63694a4a1074989d34576f64185320cfd478217475b6a34957444eaf4d4a4526174508142c95a4c9420cc6428de3491547d474fcb65723017efa9d85a4e81a7694a3eef))
(b 101
(k 0x226a14fc690e677a068ea267b14d2757a89a8aaea5292a5a83)
(k 0x1ec07389b5e56719fa8ea3e9f9de81a4a23b033f51341a7c918f654942c5095d34c627cf67e9de3bd230854e9531b0f14ea4aa6822a5f31a765a25cd725429b492f8fa8589cad06bd))))
(b 136
(b 111
(k 0x48e5b2b494753bc0de9d28e571547c92a3e8a94212396a366f2851f23c48d5b96c2e568d25aa4a5e8f94292850cacef8d839b0c2f6ae509f32b5751f8a9fa9f)
(b 107
(k 0x13f2b2a9a7f313bd5d2444fd2b149428e64ba669fcc52d3f602509df1d1314ae0277899284d7536931b0495f28f1cc9d4294296839a0c973e5ae13e859f821d5b2b4951d4fc9f10e47cbddf0b)
(k 0x22a9693a8d840a7ca9264236854ca74fd95a0c4fa3e8a93a9b2dc13e9d779ae96a16a311e3bd154751b4d9f2256750c34addf154b4913e51b3fd46c5)))
(b 130
(b 147
(k 0x26cb12ccc52e4a32c69fa8aff29258c755349d2b48c2e6ae5882e6af2b4953a12551cbd8b0b08f9ed3e53a56a983fd032b54c9f47d7224ac31ad2b4bc8726d8b15)
(b 84
(k 0x27e3a31a6c8323d2b25c39a9295906a744c1ec9b4093e8faf40c72d4a5493fd458aa6a525534ae2612396cad5b44e16b9)
(b 175
(k 0x8598aa704b51395a050629a3a4d9fabd23c2462a4bcf14d52544c89a2a585716156d5d5032d95abab9)
(k 0x40c74c54a4549fea2c4d354b50b1468e8a9cb535858eaa6896a8d1d59d3b1cd570f996cad3f8a89d42d5551475494c347c5e953205723a98a4d967154d4d331))))
(b 189
(k 0x11311e8fa4a47c9b8aa2671b54a3)
(b 147
(k 0x8fbfd334ad2559d475053b48c97a3f15246147a4cbd8950656b2a8694c2d1d)
(k 0x12f44d154b51d4d50325e89a3e44e5696a168ea844ed2547d7241809a8144d06bd08155e2a2934155c2f6aeb9cbe168fa26b995a3b23)))))))),
(b 111
(b 131
(b 175
(k 0x16b227511853b3ad0b23441cd24fa5646a16758dea74844b84bd5d3749d5f4ee921575f75a431529679966968a5254812ce9214bafc55d690a1729)
(b 167
(k 0x57d4d6f5456b4cc6f4053744c5bd47212aca5956a8a5a12f772cd4a5f5174b54d5ad133484bcb45b57896dbd274dd3339d242bf4b2bd3794a5e2bd2f534737889796e26eb)
(k 0x10744c42e57013ad212bc66e5290c2473)))
(b 75
(b 167
(b 187
(k 0xaec64a54f4b39f2b7dac5ed56aea9351484a4ade8c95737)
(b 211
(k 0x9eb9d2315696a470f14b5593a808d273a6e89bac10a290f94655906378c2294852049349)
(b 195
(k 0xab86b0b2344918408dcbaae52a6bad3714994a323ea9a9ba8c5361ea49864ed4418c6a308894047da8a6f2d)
(k 0x89cdd234cd570761418ca530b28d5f5345b234627a93a9683520ca3184892748dc2841aad2d2ed4d2741f632a6a7a9693b13236a35b))))
(b 187
(k 0x13144cf549d1b05f9bc6509)
(k 0x13741a1e999d679a4f6b425191ea93a6e9483089e8388c5460e85ca4bb21e8d9183af23335d42ee475128d0b8ca135b096b3cf391a167aa369b93380891bcd37525292ee334b)))
(b 83
(b 185
(b 103
(k 0x4b485294554eca313b96aa27994637)
(k 0x36d3b0a5a4a0e8784a6b6a69365a918534d349466768108d9199a85bdc1e4551a9ee51896d6d4d246959eaa52492b56c7622a3559cf5119118f52f984cd2b85bcb719214f51c4eb4867713))
(b 175
(k 0x103510c45b42d3b41c226f3dba1620ca4cf1133ea56a582bc4cab1d73b1882ba5f5b1575f0eb89d5d3ba8c540be812291a85a260863787e8143cd222b0b104eb33cf34a4af6b)
(b 65
(k 0x56e168bcad334ed270f744e569da97194244b656a5a760eab316d0b3ad0315)
(k 0xbe96810b5cb4ae5ad5f4a501a5c551923cf744c95a967ca029da12798ab0c53b1978cd2d5715128d563a9e29dd7e2a37))))
(b 89
k0
(b 99
(b 65
(k 0xba852ec3d8a2950ea448ec3cd1995a6e44a5ef7)
(k 0x631bc7b3e457d37204c6388ea3c9123dc5411c373d8aa4b84b8bc9d379ee55b8c2389d0461dab61bcdd4b2d95609da5a5e374acc6156958bd7333cde7d))
(b 67
(b 179
(k 0x5b409671542d0146422a7b78a02728b3a5d6f56e3222a9773cb414b51949ca73bdc14b0b3ca6e4286e2488cace9771812632950713ca950f156a313)
(k 0xbee3404a722a53a746f22a4ea92449c642aac44d170ec455025f3dd2e3e80d4fa9509d1b89285a048953d6c7b))
(k 0x2320bf1346d171ee921191da5e6e848249e48522416cf22f8de0579197c692bd2f1323438cdeb7a8e99a969b8be1665f16d674ba065643)))))))
(b 83
(b 99
(k 0xdd05b3e8f6368ea4d8be972ac4666ea59362f9ee55a14156878aa0e2a8764d8be612a422676678ab1443f264cf2262a898ea73)
(b 93
(k 0x9dd266ef94a50f49cf320289cac9ba96ad8be39c6434a524f8ae8399a9da3323096b35029ca7630912438ea7298605b61a1dba2f82dcb46d4dcf93ad0b898a50ea4c8662bb0ce715)
(k 0x1ba83a165b4ad014244086e73a525343d374b672ccc30db6728ea4c94a85044e76878ddb678aa461)))
(b 76
(b 99
(b 169
(k 0x5b0765b9c65598c08d6e4d9bc90a26226855b92e5f0a5a6d761d86e0fa2317e2a73)
(k 0xa4c2d17484535771326eb4a2acf91d90c1c20ef15b8f58993a6e9ee27107118c639aac9513b428f67aa0e08598a2f3b41ce64ba26e5))
(b 93
(b 167
(k 0x2fa041ea6d16d0b18692909d68c9cd2b0a4bc6de34b749d)
(k 0xdd0f9b5a9687a3283a42759c612a34d35814649f41e3a2308c914c66e8d28393c9d9ba0468f44cdd1ce3a7b2c4226a4cdd274ee0e989f27ba5607330c4c8f3de42bb))
(k 0x8a9cc4318cb10e631aac8ea2a278b622a9b318f642ccf16ce6af08642a766eacc18d3689a42121b6c4ce61cd62879ba9d)))
(b 97
(k 0x2763d8d6cf0971ad9f1d38d4b2a4b726c22a972ccd6dd0f15490a4b9ccb1)
(b 62
(b 167
(b 75
(k 0x4d2bca910f5d9e252a5c2b89a852745a50e4293239cbb394f12652ec3)
(k 0x348d697274b72bc87016cd6874b93a57b7430c852bd0e3d9660c28744c8152c6b274cd4b98cab0855b8f6578ab2149d2a4974b50e10ab7224bea3))
(b 174
(b 131
(k 0x89b6cf126469)
(k 0x132c3132319624e899398631cd125dd6c25b4d39d0a2e88a5d91acf12b89a0ea5889c9d2b51a324ebcc3353b2c52e4e96e5595e06342c4c872ac6f2349d1ed46112bb2dd3b214e737))
(b 160
(k 0x87518e70f10f8e8e6894ecb10b8aed2e8795255a7e12ebb39aaf373744ee32a58c66e8e638e46f3)
(k 0x1ec873741a59eaf2c4b3119898c23d95243a8c23a634b91e3d8871ed3b255461cea6cfd0f10f5d9e7133c4e539962f9))))
(b 153
(b 48
(k 0x3dc746b21d6b56d4b23c30d1315d2e39d3a3d95e632c439d8689a1e839c65796e5353a73)
(b 41
(k 0x1acaf15c6f21ce356d4b1b4b327439d3a632a4b10875b87d21c7b1865a3193a4092aa3)
(k 0x7b38caf4544f5ad5b52c792cc9d0979697644966618874e9ca632a4b112d3d8c6379ca619124ea8c25e5a1550f2142ed4642cb49a11af12ed12359157293a73)))
(b 160
(b 48
(k 0x3d9371d2bc4298cab15e73374b1226a5a3293a6e30d234dd19398864b56236dba1492d90d152c67644d0f454f708f15c811ac735da03493763a97)
(k 0xfa438de468b63d902a355c2dd4655962a93744ed374054b5da468a9236e8b112452576f745448cae813763a97))
(k 0x16d2f1d17caf09d119c65495e7b21c16d0ea6a266da66dd2ac29a8139c614051921643c4ce54b95e5b95621cdb48c6950513464813953a630a69b6c34e887a5abb154949ca73932c34b95e73))))))))⟩,
⟨(b 187
(b 161
(b 184
(b 103
(k 0x24e96ada51e44b6c8d3f60ca9)
(k 0xaf1598ea7e7ca7ca31065791a5497227ab6e3c6551d4f4fd730a69fdfd674ad3e4312a549024190e4c8b0a0503089b0db4a95642ea81b0aa2b8ab2cf4f974ab93218f29d5d775fd3f4face4454677))
(k 0x13eab95267c6c5ed3e63abe519aa7cc94ab24e45421cea63abd832e4d507fa455e439aa5cac64b5357422b3db8a82c1aaab0ab2a8a8a634ff4fd4555d7b5864b2b))
(b 167
(b 105
(k 0x35a7c8d21c284ee08b5328d2b3a9223896c2989594da32daf69faa6518acc6d454947b5b553388114ea6b1fc7728eee6390e652364494650aacab8e92ad49bdade1424db388dadb771c4c727e7e73)
(b 99
(k 0x38d872140d2d4f4ff46cbb0b4a7f718da821d445084510755ba6642a1)
(k 0x236533ba740de7b50a5c992dc872ed3f1673baf650aa65d8fe24b7b1dca146c1b9fe7e4baac484e6081c79ed6746c852857ba6a56242534ad1191809ac34acd5b6c843bc94418b63b94226c6e7e9f)))
(k 0x23d772114f5864297a36af3fc5265e9e81ef0f4d2bd371615da9aa3909fe15e508ed212a63691833e7a90d36571156d3f3d4f9)))
(b 180
(b 161
(k 0x1cd3f13e9fb45152c4a3474479729e91215d5f5364a26ab959d3d6795f48dab8aab32b)
(b 167
(b 196
(k 0xb3aa65ad2d1d0d64b907732bcb728cad95e5b93e4b92ad511a4d96e5794654d2a125232d53ae92931b2923dace9fa3a616a6a10d5d5e462056a519432b)
(k 0xa34ed4d4377404854bd2b055d4cb5c294628d426aa56bb15f5095e5aa5e7aa575b2e25a9564fa5eacacb3f16a579365092e958abba4a14ac97468d14ad454fd3f23))
(k 0x62642b3a374d56d3f4dcf549d2b48cff05364ab14f6669f8574fe561433f2be367a8095c4c0d1b90d34a14ae3a4ae470112b809ea9f95b1495c98f2b64561346470b)))
(b 194
(b 175
(b 97
(k 0x95b456b28ab68b6996960da9968c3cf914b41a7e90a363392e13f619cc81688abc94d120c9795c549f986748e9a591e245a21728120c8f5148525e570b)
(k 0x68a2a5dc94f94d426d3a47ac22bc2c1bce6418be43a561cd5e13b2b1cd2e688834052b3e4268a2b890263c2cd147d7c40a422c72588976176b95acd187893aae1994d532d53f4ac959162b4d))
(b 167
(b 196
(k 0x13d19999a4e734fc50a7e5593a40a0c2053e9f92a5b976d112f88a4e1326d2549d909fe5da8c2dd0a579432b)
(k 0x28cab2bd2b2047309b5d95f54d569595e6913f4bd46959ec147834ae7e57a7c9597651851c2c735096ef5))
(b 165
(k 0x4d52f54c496be51aed2b08528e4a9aa3690a5e419a21639ea04af95ad74d)
(k 0xa146cf949ce94dd4d1dcbb5053d4cd35495212961375b286661634d2853f28e4e9b9760a158cbd4b4fca34d51b4ddeb0f2bcff40c2beb629695a84af8da0699858a9b3327e4ecacb752e4301))))
(b 110
(b 174
(k 0x57a24871fc91284a314242a7e8a94648dc55922291a2a9f039abd23285524553f48e8a8e88a97eb28d02ce076e08a851d46524459c49252db1556d1d3fd034ca36456b34d)
(b 184
(k 0x46a568dc04f94949f49d0323642a5e6a91d4ad3d5797311222859f21f31b4687cc6d3eb8c8c3a9466a9322b9f22c52b3451d469330732a702acc757348c2ab25c0ab32b4fc24f5)
(b 179
(k 0x67c242be2a13e40d348d48e1325048b3d5e5093240c6d5900eaaf46cf6b651a7e7aa4648d3e409430b)
(k 0x1274752353423b654569a848b14251b253d493a3a13ea5ae315928345365aa3a57a348ea7ca319eb9865a05592a62a7faaf4d8d9eb3f))))
(b 103
(b 175
(k 0x2d48fbda0c42e7ea9a429ab44afa7a88a4a4bd5f20d3f4f52112597abe9f87820cd25790f7b1dd5318c972d62b651a285a8692a9624aa98d89f2d5534fe2b57)
(b 167
(k 0x15f484a33ac9f0e6344a3c1b2a344a3afa973f0a65195e3ba4b532da909364856a1dca1a984d9c421536388ee50a374b2be7e10e7720cdb12d375cc912bd474d)
(k 0x34a0d2f46c2cb374bc596b681a6eb9ccc9ea6f4b90c050b058d4d763b8a6518519dca10b6a8cee5d9424dd2d1b4ce9a57c44929d2a9a8709)))
(b 96
(b 208
(b 175
(k 0xd2b92d426e1e5aa374d039c3d2532a7e8a88aded069f)
(k 0x1337ac3d214743e51d21501908c3214691661e7fd35371154f946454b526ca38ecfd1b1159f88a9a47b3d51d11d8ad061e8d8a2c556d4051b2a642a1))
(b 201
(k 0x2d55b09ad2e4690a7e7314d0908f91a1213591ded3e3d92e50a0c107154d52146e467fab613f352d6132b092cae1290a36b1)
(k 0x8aa7c49e1e4fe4285a6a2d53f45646849cc24667425151ec3d8af2b5ca7e455090dc774fa0c2861e8da22b11159ba5e7fa4e85a369aa564d612a3)))
(b 89
(b 208
(k 0x58ccd2310b91a671b3d452d3f97aa6a2a7aa09429aa3629abb4fe4e4957b53453532d12255b91c3d03042c9521c1a5e9aa36818854fdea91854a7a97c3d2525f03a6826d4208e7f0f50cf940d3f1d)
(k 0x40c25d5195c2cf53fd2712591a56579631b3443baa6a1ab69f9234d65709))
(k 0x11b4a91254a0685ad44ae4a81a168dac477058613239a92b15f95c24f952cb1929251dd113ad154ae367fa069f)))))))),
(b 154
(b 111
(b 177
(k 0xa2c45592ecf12ac710acc1e7aa2a9292a1a1073daf8ab434f15de9b2b15a2b2891e4715990a788452ac534c6f15152a0c6892cd773913148a4a5da3e56a16db)
(b 169
(k 0x4c4df42cd32cd2513149536bb254598245ff594c4bb2554562a1739)
(b 161
(k 0x9d84aaec69204a11c68b294754d47d1b15a979b69ca76a6cc44ed6685aae97a56a2a9b251316da52978aba5d6f52e564a4bb2567315)
(k 0x15a7f42d114c51d495154ec3151e0d3629fd250febb37eee3ba2b2f05f95a4a88898c7d394953b5d83fa549726ca10a12ed39979be2b57))))
(b 126
(b 112
(k 0x2263e78d549b41d274bc29e3e84ce44ed4e3293659855ce4b1a6c8d2cd0b25)
(k 0x6540a8c2c53610aab859be88accf129c8d085519660ca88c9cb3588a4c7c58d278fa2b3d465096fa6449d119e9feaaa1285a363f93613d8f97cff5342b34926cab9e8ab4369b274265695))
(b 101
(k 0xb68fa169512ba4936277094bd6549d4f56b7d252c41131f4ad25b3a22495a73fd5f4be4e25d7124b39514d144632256ad4e4a6c94ff44612c5)
(b 86
(k 0x256df4bcc55dd45465250814392a4b93656956519bf271078fa729485dc7d0b929ff1d10b4a894c550b599a22b2ff4a4256ab1c48794d150b629bf09)
(k 0x9ca54c542cdf2ec94aca78a72929b659ab4629a622d394f5592629e9e2df28cd156892a7315095b5ab3270f234cc566ff)))))
(b 163
(b 177
(b 126
(k 0x4dcc44c95707235394a44b65646a73594450327226295a6ca720cb1a6a22bb026d2a3fd356d5d4b1958aca567288a06f1)
(k 0x14daaa060c2bb9ca2295a9cdb2ccdf0a6a557e29aaccc4db629666fbfc4e559989e226cf1a69314e48747d2b03fcac674dd3576b9))
(b 169
(k 0x1853650922ed2ccdf15668a2278a06085a6cc52d3c536d73fc2ed365fa22589a24e51135d3f4b4ff62a9c0eef79886dcc58a6f8a6c0cdb4e4c3afebb93153539a7ace9b4b576b9)
(b 113
(k 0xfebb28cdf009f3f4da157611133aed3248946d7)
(b 89
(k 0x1073dd592641d652df3c4db0db5ca524c9e2a6b142ce22a7a3a8f94e262ed47d6740d1d53572bb)
(k 0x9b76ac4b322491344df1365da06d717797ae49f9eeb1897aed4d4851da7842a6cad2ccdf24562129b6cfd2f14f83a9b2b20e99a52a6a42ed159569be51bfc26e5ea7a9aa191248a3e51ae6ee7f)))))
(b 148
(b 199
(b 161
(k 0xdb43d4540c37eaa9da2aa292a6dca43164e4aa8b391b692afe9c97a8a92b31)
(k 0x2636da1c9d192c48937c56469569fc2f51e43a32398de2acd1abad614d4da23272b89928cb13fb5c4aa624895a8f85164a98a3ec55089b0bc9752c8723d0347c49ca27f55d76b9))
(b 73
(k 0xdf8faca8adad094ac9fa233b28613998b14df3450353aae8489caed8937d731907f8fa7ea1a3227698c561211f50b151555c9b4ac949424daed7377)
(b 208
(k 0x1090ff2e95a5f9224c88cc45ae0baa1244ad848fec50d7a495adf093afcba8482ea852d1fd724ec9b6baecb1)
(k 0xc594ab4ff284bb05093d163990e5d96e5e91e3fb5c8ca5a2ecad254a194a0e0973fcacdb46662b9))))
(b 160
(b 181
(b 112
(k 0x15737a9ced1da8ca22c549c2d2c52c50b49d4ebba1e7f2f42165296a9a99a1e88b5c1feae214ad2ac972851f6d87f95a22b9)
(k 0x1492fd2537cbd36ced2ae5b9326984aa8dda5697a770589d4fe689be51881535726d91285a142e62a959da58847bb4ff49d8aa116b4090a46840a8d6e58888b152742d2b5097a4ac85344a31fd32d7))
(b 217
(b 111
(k 0x812b4a32554d2224db5c0a6c652e814da668fa56bb0d18ca3e37893a05316d94d4b576a1)
(k 0x23e51ab444662262ad4acfebf344db08193a84df2629fa222b9163fa3e4454668bb493a224491a214535112d97a37a32bb4d9331fcb12f4bb1753211ec51bcc7aaeb5a0542d7))
(b 199
(k 0x1771f22a262bf2864e68a228c9beff18a5da623f9a251bb449d3650a228f8db49d1147d76b91025fa225d962103274646f2f4791d489235294d851c9d192f47f4c898c651549d42d7)
(b 208
(k 0x4455742d1509baa91a26d426d95b272f4133276b9726d9dab3cec215361d4ff509124695a4c9bf19)
(k 0x9fa9c9b2b4a1465432ae8cced4d11fc4a562f88f9bc7fab93f5e972262a697a579386bb0e9face6f49e760db98ae51d3453f3fd1f35c98a9b334b63281)))))
(b 126
k0
(b 169
(b 130
(k 0x989568fbb42a32576accbf344424bb6297e8904bd35665595a25aa6b1542474832ccad061a68ea12f4d429669b252a6a8576b9)
(k 0x81a24f73fc448e2469368184ba6d0940d4e88b142ee9a22a891c49526d312467212959d348181a22b9))
(b 181
(b 111
(k 0x1230959b14bf28c8f224ad12d40a62a1089558a149d2e5690a08155d2e2890637a6cfe24a8fa1693e0c87a4b5720d1ebb)
(k 0x50bfc9755c6f1668e9fc8f4c4bb047c95423f9ee12e47d9c7f5d962abbb4bd0871dc831fd8a18a971dc955997a5f95b09))
(k 0xfec52c4f7047c7d76939eeb94754d2768a98a42cc52cd4dbb92a1673157495a99ef09))))))))⟩⟩,
⟨⟨(b 117
(b 99
(b 147
(k 0x53672a7dce3a8cabe6f13537cac4d52bb9a3b471639a99e48a9e2e491a3a371f)
(b 112
(k 0x2a47906754a052d04739a445253fb7a8e959195268a5165a61)
(b 126
(k 0x26b6f57420f6f2aa2a8b9cd2d0ad4bcc2288ca8a93345)
(k 0x978e7452e49109799f029fa2a48aa4a38a3a45178caa68aa3e96848aa47b9f9dc19d9e449220fa4491c6b244a921c77b793f47d150fd3790e2591f2f818a9454b98ca5a93))))
(b 79
(b 147
(k 0x4fd974556f13d8ea56b3d1c4550e9ea8e5ca571f)
(b 91
(k 0x48d5f11cb15bd3f4649789ec8d3f4547cade8fa8f2f1ea4aa79073e5158191f2e52f8cdec17b2f4f6463996f8a9f32b0739e896a3a4648a0e7c9964bd6f12d473e5531d)
(k 0x5cdf28bcbc24a67c5e5e56a2a9e9f2b782b50ee96b8912e5772b1dc4c94732e46488b7cfd2340d6354d6751d2d464ee206b108133c7a398f285a6d236b81eaa4db245771d)))
(b 89
(b 147
(k 0x24cad24507)
(b 91
(k 0x19f3d4645145654a3a1690fd6c7513c5912cc23fcbc2474930c1c29f0397a3e39abe96a56f9)
(k 0x15235af71d4ac330de7ea2c50ad222eae56d4ba29766328a19481245032b5ae18952b115b66a7e958adb363e7c8de2b63273)))
(b 94
(b 91
(k 0x2c9dc471071e896a58919662a3fcfd1b3e49122a8f88e58a360b2508f65e9299c4e4755243d5096248a37191f25e85bc56472f46713e2b2b)
(k 0x3b90e3f9cc8e8fe95a8a328c639a2d6f40d193bc18cce39a0618e3247d1946dde9b12f4ad3f1ea32778e683922b1))
(k 0x50a6c6f21c74a3a918509fe568b206969423f90e8f8a18c88735cbb959de7308740a7e4889fb3542b1)))))
(b 111
(b 99
(k 0x23e898c36f27448a92899b74d4b41dd0228f2b96a2aa492f51d638fc5c136db4b9223b8ca19c771344b40aec9baca26f352ee5a2832b4dc40a734746e3eef)
(b 79
(b 147
(k 0x48d075712341a9e9b92ba3cb44ae46a0a8f1f)
(b 175
(k 0x23ebde2d6b2aeafa32378ee9b9268313ac7a928994f51e5afd09bc550ba8a2e9ea3ea293d51e5b2b)
(k 0x1031312b64e2697a849d47d2d04d57a8111a928c8a3b6d41968db8fc5c15d0ac9902bb1fa4ea2696a3e319dc1853a046e32463e51cbb2465a93)))
(b 84
(b 169
(k 0xe3524914e4aea8a9cc2cb315b2eee29aa8eb2a36c4a272d)
(k 0x25e7744c524b152d1347cc615d2642ddf5320c730e397a66a3a46b18ae77a26598a9a6a89d6d232ee5a6705718eae419de39844cd5398fa261b7534d58944e5b2b))
(b 104
(k 0x48c2edc648c7c50c4c18526448923c922348249150b508489dc795dcb4ef073668de77aa629e5625aef2eca138cce81)
(k 0x95a85230a69dce2778692aea38e2ef1261648a74bb30aa994256e568c9224d5de8dc7c36e165090212b85903357799a232db4aca1246464e449205772d)))))
(b 113
(b 99
(k 0x17749455374ac26ea3bbd02a2cb42050aa2a5b1328a4993ebb902548ee14597be5152b49f41c915d89f51ddf1f)
(b 79
(k 0x38f271d2ed2307741963571234190a488c32d24c2a53648a6e959c691c7c23a775492648d962484f63b4d38d2b4cd2342a5b13)
(b 69
(k 0x3b9fc089c746a5742a6c4b1ad2b3bc2050a48ac429a2bd9d2b4bd0a8ba5a0d3134b64640891d95de83)
(k 0x42ac4318ee8ba0cbb3bc31856588b31fd267795a488d75310a5895a10a9d3bc81535174184893ae1264ad44d272b))))
(b 107
(b 112
(k 0x3fab4792cc853e49f0f2db41ca48e6599394bd0740c9b524ad429de81284a4a72cfa5a2047323d2bab843a14969ec6b15f27a3c73999de91)
(b 121
(k 0x9eaa71d4b4a6a92839368ca2696cfd570cec1946839221471d4b51941cdc5267ea9a32479132b51724519b39de96ccc4d850cfcd7244a3568b4a160f1f)
(k 0x25a2f47c8f0a9a4c9421eae6ba72509b65684522e9ba5e8ca7e81514a9a492f3c4ad0e27790a6bcd450b6e3e1027f5149308e8bd02a2a151914230b026dab4a989b2cb3)))
(b 121
(b 99
(k 0x23d1f214b34552d30c56a329ba2aef2a4569363e91e0619bc563ebb)
(k 0x912ec9f30d3f23ab393e83a2a8b0e64b87325d5a659fa4593a54a0e9b11e10267a4650a3d666590a464672440c59e8f2055a83))
(k 0x91d3d374fd332b52b2cccf)))))),
(b 122
(b 166
(b 99
(k 0x2e4be54a7e510842f8fa5b8b239974810a69f62a7c8f64d9120a27d4f8259c47b41a7aa5)
(b 102
(k 0x39a0c9f07320c629b8dc399066d22a95a6a97a468cc2c39be42f91e485153993f1d)
(k 0x95c3d1d0814b972288692e45131828ae5ba2e89a9445d049119ea2d9a506951cc24a569a93d8ea2a092f57c915115a4be47b4ba94b7)))
(b 142
(k 0x6ecbd194ac8f3d4f948428dba9dc24b711d28d02494cb5b9064492d45d3d4e5256e8e62dd2d204692569b15)
(b 148
(k 0x103525154ad1d1358e9f285a06b70978e97297a461fea92950b25c955252548e2add246848a35348d4be2b2d)
(b 130
(k 0x22e96c550f23d0342c27e8321e2a4db748ea928ba4247c0414d25d261e8a9f2309d245e7685c8c95886248ae31a3a0aeb39694719)
(k 0x6eacd013e4a311d809ea48e1e51a5a84a06296754548328e334d12d399ba5b853a7e8f3752d28d4a23c9f2549b29ca305f4aae50335)))))
(b 110
(b 82
(k 0x734c883bcd2d5191e5926c6b2a4a7464359c68a9363d2ad033741624154a2a6e99c53a324da065581196c6f29c9b5199675)
(b 162
(k 0x13d1f2147157aa5233bc519094c95592c87a9e8b157df233a944eab29aa4a94a3452df2959254b53d8ab9c56ce6589568ca2a15b9a92d194fd46319ba91c1c2b2f54653a539565195b466262ae0e75)
(b 178
(k 0x1b54e399621bd464b0e65905363ae34c99c1654a2d8de5591a1e8ce710995188a73a0e3394a22ae3294b261)
(b 74
(k 0x1e3a192885354642a54b07051ceed2a6a32839e31311983855a8e2a8b9f2e72348a9f283833a6d1a41c613e51552837a8c4f374632c4eb59)
(k 0x3390ea71149b2ac7512ba6a641cea38a839839f222a42114ea33840d3273a264b2942669a7399c114a525c1c51a2683a06752ae9218c670de3388e2d9f29941c51a940b3075196247936319d6b261)))))
(b 130
(b 131
(k 0x2470b45d150a796a94a3091c3e16a90a791a0284a6a95acc535318aa8e536027fa1684a2e25c6927d3b9189ebcd49485154b5314251748e0ec3)
(b 99
(k 0xec1e74b6190681838b0c7d2662a4d9cce90418dc478c9d20c2398dec3264a92243b2540dcc238912838aaad2b038c54895c9f23aa7481)
(b 83
(k 0x45572618e72d32c9b08a965668193679a1230912ab254992a52b23c1266e668104b647a559713)
(b 75
(k 0x13f3e4799f291d6ce340c9b06a618971509d26c9f65c747c9e68187cb2e2b3b)
(k 0x8aa746b26c8105396c6b4e8ae45936408ccb92ac1ad5640a3a2f8e2a591344a064d90c8f07d2253a529324a9020b98a8b2c355865d2d234ad1e474f941c4b19d3663)))))
(b 82
(k 0x1494dd5923c954a40a4c4d1958b2d3a4111ef329d1501f3a9f2358c2469d2668c64b9c69b28d0337410e566e8e23194a0b876398be3591eb9)
(b 94
(k 0x5961a7430dee58906106c32c4e64a9566e87ca74ab374c34908951986538d6319624d89dc84c31871527c753e4e6309bb39061904494bdee8a844a8d560b2c3072209128319ce327ce729)
(b 102
(b 111
(k 0xfaab226449c6479cd094ac418418fb29398d6959049d3741d6893e4e62b92a20d1e4ea566e94e5102bc8d1341851a0ce33993a479ba7102bcdd06293154dd132d68ac8d093985f44c6948dbb0b)
(k 0x8f04744a42478ce730413991e33ac515))
(b 86
(b 178
(k 0x2acb91c6739ee728be2e8ae4f92ec323c7bb2cf144c20dee518e6107234ac3b2b6ab38d4b11575a12519cd72a5)
(b 162
(k 0x12d44cb339d3548c5d1d4e50ab838e61c8a39ccab73b0c0e75b20cab11cf75c946a5)
(b 74
(k 0x23af76de93074d451485454e441d868aa7284b9ca493b133c4658ab4d566899c63982fc254759)
(k 0xcb2744b572a520c838ba52a6a789ca22906166c3394a53c53532c65c4ca34905165986788e62e46128d6d114f739d4b39))))
(k 0x12a613dc7323c9d186799ba20c2c9b06161a262096652d2423af74251565a1651a7e1f3074750942d3f4541f546ab6182961f4944d17485355355926d3a71))))))))⟩,
⟨(b 157
(b 156
(b 105
(k 0x1338a9b4951949da664ac7d1d152f71539ea769081a50644ad4938ab14a487f24e42a8a8a8ec14d3)
(b 108
(k 0x49c951d4cd5b4bd0553450a76ad8c5414a949c84d346509)
(k 0x1265391aa12f4474a949afc751ec8734c7f264cb0127518aa051f256c5475325f925548474ee814a84251954e766b47d2b0da8e9ec84ccc84aae17d8aa6a3a4654d3fa5f15509a6b5)))
(b 161
(k 0x55cd318b294bd1948494a2aa0a0683a434d42c62a3a958e63da6652aca266abad4a71aac52be772502562ab529652989226aa96f7)
(b 146
(b 105
(k 0x998aa3ac528a95a3a99c7c8aa528eb4c41e3e94a4aa692a8ea424991b05)
(k 0x24d2aa92b47f069cc46f4853653890d1d26b30551d4951fd4259890a869a6994b475874de62b513d4551d98a4259a9a928992b526bd))
(b 171
(k 0x5aa54a557549094acd2640c94538deb398a31567204d33f8f7314d35ea7618a8934d5f3d4645a9425f92624d6652840a94b35e85aa54a7579974d)
(k 0x9ec7c232759d8629d4a92b5055346515715e2a4860aa9a1699952b34994b25)))))
(b 117
(b 91
(b 163
(k 0xa90a99fa56ed1cd5707cd5e6a2e7694de7b1d4b52145455d1d9a943949572a65a909662972d8ac2505)
(k 0x5fe2a7da6a83a867fa0b5f5dc2d62a8fa0a8ed4c2a50742e52929f67f8a6c94ff41d4b8ad1c1fe82c1d1ea3a567da2aaba3a1530725489234b32455e7c9434ad252ac52e0f15475053fe133b))
(b 163
(k 0x1215593644a0b1d13d83a7e0af3d1d505989a6ed3ec4b56a539522a4f612aed2255709)
(b 169
(k 0xd6af286559f6a71538a8a12547f224992355ebb94e3a91526553234b37dbfc52cc6579aa3a8960e6a12562a4ed5709)
(b 109
(k 0x35abc959f60d63fa862a96a6e7ea9a90a3aff0abd4e2a8f835cac98c560e9a9fa8ebb44a54b8a894c1d2d9d956b1a3a9aad709)
(k 0x29b15a9a3a7ebb4a707f9bc7f8aa7653c1d414d422a7f7f94efb2767d8c709)))))
(b 152
(b 161
(k 0x53c348694e49952bd25497284af32c8aaac1532d4e61a9aa525588941c75998285ff415454d41c9994a54ca62ab5)
(k 0x21ab5053cc57e52a5255a32a694257849c550d1d5354656a65c74282b58abfd07))
(b 167
(b 91
(k 0xfe849f6409a67f87fa64ad2a4953b60e7cad455d292bcf934d6b53083c95094095669a5276967471077f9aa5986a86e39ad6122555e7ccec276b596c3416a813f95284896ab4ff5e854ad55f2f)
(b 109
(b 161
(k 0xa17fa04892b4b32a4a525418dfe52aac4ab4c22502769563b94a4a9f257856c64954bcff2d)
(k 0x4a5254ed4d34d2d12d50916599525781a72947cd696abd473e51d2047f4abb41518c8fea1474a34b502112ab579162aea8a5e8e95651a05f6ff))
(k 0x3fd0d40af4af20e1cca97f9a645a4a40a1a5fa1c25e76a545f1bd19424d62b91204550916ff214a52ccfeab)))
(b 162
(b 161
(k 0x1a7194bd6514a9a926579524a9a6aaced0511944a8e5295624b334165f2d)
(k 0x4d43ed02458ee8ca5a5782a6625b1dcaf9d861474774e52555a9c34d3d8ea3ea2a5a50d1d4cd355152d97a0e5e92d4bd3b2a454a52b33ecaf2964a93))
(b 187
(b 91
(k 0x21a8f2fcb551cff1fe92c1c2d61af92bc9494b4a4ed4bd073e65a7fa4a579ab09)
(k 0x83bfc4396a978c6469025587ca6b0d41d2d98ab69fbb42cc8543932469023195ea7166558ed41d253fc11333dba6e5593276cb56b09))
(k 0x1194251d23e96a7269c35250b39792f9291a30a72930b583a0a47cab4d5654161a49a5aed))))))),
⟨(b 169
(b 111
(k 0x12d5dcf74851b494ff4d44d4ee8096a3dd1b509534d034a74ca3a90a56d5d30e160ca77455464554796cc4262815191e489fe5a90a54942bb08350a765aa962752e479a29595323)
(b 97
(k 0x46e2a9936d47284399ee9aa4b3f4ac97a2290a76a9a66a39b62576f8acc495a7699a2b09)
(b 89
(k 0x14146d3520d314949b48c5257685a6a8da4b4b1255da6284a46202b560d4128ca926eb721)
(b 93
(k 0x25af72367ba5a5dd2d254c45d848aedee9da465193aa0953212b69d94650a16146bb2865b15)
(b 95
(k 0x8aa14ff142b713331a2a919432d25e90a6241a46adafef7)
(k 0x9d04cd2e7e50a168ea5a730f75095283149909374c509418269cc672ed2292ac4770b7c561216e755083e99d7656d2119c4ec9d4ca5a9bc54eea3))))))
(b 167
(b 187
(b 103
(k 0xb93fd215a5230fa3f9063bab699cc44287736c7d988e6c30731f662a12cb1b1533ba4650cf509)
(k 0x48cee9d0ea3f8be3dab26d97640906132731d537485113ba8c3d8892349d264e6b50bb90986919428da7a9713d5666242a9ab59420b761cc51b285328481ce7e7cb0d3d20d2b425b69f))
(b 175
(k 0x10f2d1a4970b761a5a79a7e8d4ac49d5d52ecaab8ade369256d495e65a9fa574d)
(b 151
(k 0x4fc28d6ea4a9a2ccc3536cb313fd1b4952b2a6509465daba9fa572d)
(k 0x2dcc52d214bb2d4a1051cc51d2da66b72b6418834d94d4f4a151a7420ca31fc87a6843d6d3f46850d4ca34faac508508c6b52e4834e9026896e27a50a751b194812dd3654d3f15b29a34a155a5701))))
(b 161
(b 187
(k 0xacc6d2b49459e8e92a7d5309d1dc9f9aab61033592a473d0b6abca348c8f9a88555ca32a64af9)
(k 0x25647c8499a3a96ac483344ab043ccd625791d47a5629b2151956445330b78891296c752517bb6cad3f352425a8e6689064855723))
(b 165
(k 0x2bd2b055c96a68da7a98cbc27e3a59a5698a969e82ce86771f4bb2169b352969a9e63ce7a90a5723099d2e628db069794d9089aa625c9065791a489dca148e7b3b)
(b 187
k0
(b 162
(k 0x4051b4fd2709d9aa5a9f95352442cfe4a8dbd4a4a5e4f9ef1d16d4e82bd1e852e49f2869256e5a7bcac5592e5796a8d95d594f74b51b23)
(b 157
(b 174
(k 0x25a4da7a2e32d5364ab127e9ea9b5b083afa9a96c8c3fd2d34a9a55896ad48f4696f4b12d469499eab61632d2dc8fa6c74656924ea9a9696e112f72dc7521d5f2b)
(k 0xa4cd4525ea2a69a96cc4a6a6b254ac9107b4d8e65255229b534bcf4a6a46a5a5ab3a6223aa5cf67e526571b))
k0))))))),
(b 103
(b 111
(k 0x239eca509b90a37285194ecf614240cdc5352cb67d)
(b 76
(k 0xbd423788cfd45495224371f426e2f3e96c2be7d3f45e1b9ac9b9ae5d8e135c5b30d17439c653)
(k 0x1f48714b98d7c29315bda76a5cbce31133e8ba378b6508e3370233590e0bb3ea1e6e7191752c8940d372e6e321efd1172ecc242a1e5e2948510a2d9f49702ee1e7d45cc242a1e2a59)))
(b 117
(b 111
(k 0x3f449031726c26d02bb0674d92a8c8dea1)
(b 156
(k 0x95c550725e23aec4bd83338ea9590e8ca8426c6712d2b978af97c9b6ac8712e2a5b)
(b 102
(k 0x1ac595d897a84cee912f4552b4c50e3592a6f12b4550e44976508d6f9)
(k 0x2ca64892845f9426b9127501f497154f48b239152846737a563a84fccf1541c8aa3a94a4a2ca5a7ea563aa26bb7494b1643a8fa2850e4d8971541cb608aa1e92a14ed2b12f87a56a2aedf261))))
(b 110
(b 84
(k 0x30a64bebb2045d1025b1bc17a264c90e5dbe5190b9af5150bcd64b88e454a5115464d6992f82dc54f90bc474650e5912b2959e89a529aa0e07d43984cf1ad764c92c4dd174ad1940cb67c8de75)
(b 76
(k 0x37c5cbb08b206ba4ca2e5b10346d17465ae20eaea2ed7204b63693250b648197eff)
(b 112
(k 0x2571541d494393e79067c550e4f8d6509f4308a62d8ba3592d2c8aa81)
(k 0xfa972746d3fcd927c7941c27ca59a90e89a0e4c8165326141c9761836a65ff171152ca8427caa89a0e4b8899bc971ad4a43986d7))))
(b 96
(b 84
(k 0x452fae46b2646f0992f8f62da7c17c8a750d611573ab25111475264be59)
(k 0x455fe7d1649b09b408beb90fa738b62290e289ca528e22e71527d323ac5c165e28985622a8d1d5137f9b20669b1ec4708a4a97d72a109aa26d92c93ed7))
(b 82
(b 187
(k 0x1072e421c6f838ea2d87d5cdbc9f02d9f45e5c9c658a5c2568716d7642972f9)
(b 166
(k 0xa4aee7319474fd4953d27b4f58d5f11b4569a6ba2f272be9e93e5ccac4d8184cebb35c7510d3d2e46f095e2cfa5bd5a3a0deb91d43e4d73e99ee737173379362d9ff3f)
(k 0x5ca15070853588e33a94a11f2238a68716c04ea12d86e2990e538f6218d65fa6c1ed764d826f07084c2bb22a5922a8b9422d99d2e10ebb6c93e1d2bb27dfe05b3ea841ecfa29a5633aeca5215732d)))
(k 0x13f8aa7a7ca14d925c5b04da5d4ad73fcb92fc25572288be378da2c8b94690e4ca0ea10bf3e93e4690e3c90a5260e3a97a232e94dc25b738cabe93a767d2f45e92db7a532b4fe2a26ebf495f2bb))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x2040004108000000000000000000000000000000, 0xabffa6b2002000000000000000000000000000) ∧
ClosedState 279 (0xc0224100000000000000000000000000000000, 0x1000001c0280002000000000000000000000000000)) ∧
(ClosedState 279 (0xc0220100002000000008000000000000000000, 0x2000000000001c0080000000080000000000000000000000) ∧
ClosedState 279 (0x840004120000000000000000000000000000000, 0xa0abffa282000000000000000000000000000000))) ∧
((ClosedState 279 (0x20000c0220100000000000000000000000000000000, 0x1000001c4280002080000000000000000000000000) ∧
ClosedState 279 (0x2000040220180000008000000000000000000000000, 0x211c0000042000000000000000000000000000)) ∧
(ClosedState 279 (0x2040004118000000000000000000000000000000, 0xabffa2a2002000000000000000000000000000) ∧
(ClosedState 279 (0x1000c0220100000080000000000000000000000000, 0x1c0280002000000000000000000000000000) ∧
ClosedState 279 (0x1000c0220100000000000000000000000000000000, 0x1c0280012090000000000000000000000000))))) ∧
(((ClosedState 279 (0x460004100080000000000000000000000000000, 0x8208bffa282000000000000000000000000000000) ∧
ClosedState 279 (0x2040004120080000000000000000000000000000, 0xabffa282000000000000000000000000000000)) ∧
(ClosedState 279 (0xc0220300000080000000000000000000000000, 0x1c0080002000000000000000000000000000) ∧
ClosedState 279 (0x20000c0220100000080000000000000000000000000, 0x1000001c4280002000000000000000000000000000))) ∧
((ClosedState 279 (0x40004110000000000000000000000000000000, 0xabffa2aa002000000000000000000000000000) ∧
ClosedState 279 (0x41220180400000000000000000000000000000, 0x1c0000042000000000000000000000000000)) ∧
(ClosedState 279 (0x60004500200000000000000000000000000000, 0x8bffa28a080000000000000000000000000000) ∧
(ClosedState 279 (0x60220180010000000000000000000000000000, 0x11c0000042000000000000000000000000000) ∧
ClosedState 279 (0x40220180002200000000000000000000000000, 0x1c0000050004000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 115
(b 161
(b 103
(b 100
(k 0x9515752d032b489296569122ccfd253986b17c633fa9c14d4e6b8fe971ec8b)
(b 155
(k 0x4bc2b4d69092ac503bd9dda97a5cc7aae59d2f4352b4cd219fa329f)
(b 67
(k 0x4bcec534cc5098a8ea963f92e7b4545392e8a93e3469727d15a58fe12e535fc6b56e6719)
(k 0x73628a72b15caf30c6b1dc5388a8b23aa973f1ecee959160eaa1234991fc7b2cd8a07530e7f1548c30cbf2b2cd3e1129f1d4a72647b1ac3d9323a8752267eb39667709f4492e53a044369))))
(b 167
(b 117
(k 0x4fd166b14c7f08cd05424a95b8d13e8ca8e97a42a28a62831d958b4c95219f9c44ae628ba367da434b)
(b 110
(k 0xa524d293ec911dc5967e95902528fe0c67f2063297)
(k 0x13f3894aa5a7c508711ac6d18c77579162b90255c5fea3190ec7768d8f0713b9162b8e6a5cfd2b4fcecbd01d6ef295095e15138a42bad044b8febbca54af7)))
(b 183
(b 79
(k 0x75294b74950314c5356e59932244f752af45f0ee3ed412963e295eeaf)
(b 87
(k 0x13f106ab87e959ee32a7cb71ac7f0ad2dc9995af477)
(b 71
(k 0xfea52640f2819aa3e959ee3187ba4435ce68fa050b52a9c528aca952f504fb8faae295eeaf)
(b 55
(b 110
(k 0x2b6bda7e3ba9d2b24c1de7e40a567e94a97)
(b 152
(k 0x2049f2fc14f1e95a9cbd2bc0c6915397a4f842d65211c4fea5)
(k 0x1192bc5f1dc8c892da4899fa7c2963285a9c1123994d5e284a54b9024987f5ec630fd194ac2066a90a1692a954e1af3541cfb2567f42d3f1f)))
(k 0x15f192febda7cfd)))))
(b 175
(b 117
(k 0x56892553e3d97c2fcea599324f96f514a6a8a92a0656ded211ef4b959572254152c6109e933ee32166992bcf683103418e61f8abc946352c16d06a5d6d038c84d54d4495b7b40e56a7)
(b 101
(k 0x859cc42d51bd93c4be3e7ba3aaf0817ba3e25e534ecb71ef2b1d8a094af72de1c20506a082454ac7a042b1b45b68ca61f8419e49f1b45b07348a963357)
(k 0x126df22c7720cf72322f8e63b89a8ee8924e3e234a57babc233511de7629a5e2f6830ed1fa5895cd54f5054b3fc52bdede11c89194770812d94eae9f)))
(b 101
k0
(b 87
(k 0xfb9fb145289fd94a541ab6359f73b52cbd43413f69409f63f97a52cac409425b850a0c1f90617481224be868eaad25d8a0655297f3b3dd4b47cfd435574f8ee2b43f9332b25c9f4fd7b73)
(k 0x32a35ab4951ee5ba567e94a818a69709abf5be6286fa24779d942419eeaf15a4ca564b91d4ad4abd)))))))
(b 113
(b 159
(b 100
(k 0x2169a40c75751347f0911e6de398fe44c94c3)
(b 82
(k 0x14d9e9fe27b255699693224d724a9e95a7f932a6a9ced)
(b 154
(k 0x1239ec94ff5355929a3fc54619fea6a2a262a742e7aa2cbc46d3d53966df)
(k 0x12f0b455214df03cb0c911b54e4d95f072b456986538da7f9aef12ccb29fe76a3a538974547f499314a4b33fd455665e1272535ced3fcda99))))
(b 110
(k 0x14d4d4971842e64d1fd172b267194841fe56918559f9668ca42bd8ee45c9447536999f6919e20819594d191b64aa7262a691a788ad2052f515f6ff042c8d02469f6788455be811ec8b3fcf14b966d7)
(b 152
(k 0x94a15bea5)
(b 173
(k 0x91095cbd3e5391d3fd5afb0fb6f94e4f9163991d3b4ff56a2a8d091a9c5391649bfc8956a045446591a3a0f67799ac68a916408acccd63455fe9903dc75be92986a5)
(k 0xa599a46df1dc8b1b4d71334947f1947dbfc893b55a6ba2a073919348952a04c3)))))
(b 101
(b 179
(b 100
(k 0x253192bc57a450b3ec7f0fe39a9a7b94255a542163235cab26c6b1a4fe50a468116b39a4a999369f)
(b 188
(k 0x40a0aa126c2b6754350a989a77d9967f48c264e662a0a7da5eaf1254cd424990da6892d9d2f91a7e222ff30df69f)
(b 78
(k 0x40d244a9be2332326d033510297936a3a6707246a6becf1147839f705)
(k 0x11935cc33c4fb3143edbe7f9e29f1ee8298aaf0ea9aa0e7d98657da441cdf30eee7fa9a7d93e868762da5e4bc81464fb919e214d97d1d258293495))))
(b 173
(b 159
(k 0x12f92857f0eaf9e9be8cca412b572955ed1ae699ace8c8b4cf531a3c1c979573fcdf4967a98a32fb)
(b 175
(k 0xbdb7d672b5070532d9a359eae3998a053348578759c929da7fe8cce9f56c25f87c794a14a53494ff3b6f6af312b0ad661a0e1bf575ed45929ff19)
(k 0x2955e55a336352d0d14c4bcbd94a929feaf68c964f87e68c7d932468d6af294ab17b11a7cce1497fc1d353ee3333)))
(b 203
(k 0x4753f51c5313d670fd3b48c2358a52a3a99a7e9dabc10325b18a5474811fd56a5881a948199873204c5103030da40a0e15739d2565314816fc964719)
(k 0x462f93e672bc929da0ced759c1d9cc575cc5b4f9ee578aba045b1cc40a967b8ee33230fb3f82b4094a7b8818ca5e9b232a6a1a24adf52902979314953d4bcdf7da1705))))
(b 105
(b 167
(b 77
(k 0x264feab3dd1d08d3ed868ea762b8e73f1254a5652e855cfec34753b35df676931234994a65f05)
(k 0x5fc20afb8e8fe9792624c73414f7a7a0d1f13250850bfdf678926529ee143073ee3e6b050d051a78883a54f1499250a136966ff1c54d35df60e2954954a5f))
(b 155
(k 0x1ae3a8935d2f11aed31437ca63b8fe309f6112fb295861dd4176aacf7)
(b 173
(k 0x7f95c7f58c97a668e8fe0ff33558b66711d4491a7b08d619fe448224b32f2b5f70517b4ac95c74ed48557b9895a953b4bc93494edb18285ff0724d2f5049aa7a92bec2ca96666b)
(k 0x14b231cced1fcf74747db152f2fe7d8be3fa9e7894b05))))
(b 97
(b 167
(b 126
(k 0x3fe82a14a449692a53c4713ec59eae9f926834bc8f95699a76ab95752e7e77)
(k 0x38c64bf1fd1f02e9dc853f8774a43bbed66528da48b0c0ee7f2257e11a49d05428f8509d47f4094b47d2f24c559fdf6ff0ee8394249aba94986598a099c7f2052f24d2ba68875367eed))
(b 155
(k 0x27f1b4a50b47c2434d50820597354a646ed)
(k 0x4ec2f6ed91a663f98649c7cd74fd6720c1028b2ba661eeff4cd26619f63fa5e1427f9027da4a6195c48d0d559427d98b2f27e429fccb8be1d8ae428e23c9ee32a4ca54da3f2b)))
(b 81
(k 0x10553cee35cfb20c619dc9b2962a7eadc7b04bd574f62a77829fa4d8f631a3252aac7d89b3ee565b9263fc9b2acad3b62a2b4ed7e9aec5)
(b 117
(k 0x40ace9b0409ad4249c54509068f83fd1d50d062a8681f6897ec740fb26d9dfe6b95629a7f15ab97c1ad126ba3e4d81ff97508f31547d2719)
(k 0x25624e9e4dace8306bade2a7b902499dc2de2a2bad64d94a7e95616f152253b524fd47cab50440a963a20a7ec74b726ca50ea5596e5287dadca14a5af15ab97c1fea18a94a7e95719))))))))
(b 146
k0
(b 103
(b 154
(b 161
(b 97
(k 0x244c32cc389662cd323fd1240da4326768aa8a14d153266610ac32ccd71fc89a598c15762967353a986fd)
(k 0x19d6929525224814bc910778aa5e568e62b5fa48992970f6af05f3a9864ca5e7e95748a8a1ccfd5155ac5))
(b 101
(b 179
(k 0x3fd514754b1be4fda48283ac2f0ea5a473d0a5c65626f9364495aa5)
(k 0xadc749f464b38489bd2f4fc7f466b64fa971b04167ac91fd1951ece8e89198d3b2947f2773d4beb699c9433a0aa3ae228f0552cfe9d87f98e320abcbee7234353b4648ba7b4b3253f1f))
(b 97
(b 116
(k 0x99bf56747c112af215ff7f1311662a26e564cdfa7f1632c5fe99ae69193695a968594b7ecbc46a9691992438be4d88fcf5fb57)
(k 0x599dc9b25e59c5421b2b4da328f9fc893240eaad5890a2c90246922448be64b5cfd))
(b 105
(k 0xd7314fd224c9244474ff5fd2f959357ea7a3b9573fc778fb7c0751250922468a6b0d1d4ed194a4c917d1f35dbe132cb1fcd72348908d448fa42a5298b0cef15)
(b 117
(k 0x2a7190fd47eae4992f1d112568bed709ea263e509be64840a847f51c871bc990734cc662aff03a9fc711653252d955650b11f9eb7d1202ea1cc26b26c492c51ac3)
(k 0x1fc6b0778ea3297c549b3f4b13247e96256a568f9926f94ad722452cee2fa323f8449fcd742dbec3))))))
(b 161
(b 117
(k 0x48d7e97a2b6918c7d52c0fa9f61aa495244ad1293aa36fd)
(k 0x64c75332fd574652b4dd4b4bc2f94a64aca31c54fd2b4910813197e9795a48a9c0be712a5860de5f29c851d4730eafd1fd7e48a7c504e28dab297aca152c34f922af))
(b 101
(b 185
(k 0x4a54d2fc59e46829223fa572f15a5b9321fd02ff2942dcea5292242a624c8c95a53f245032520eb4a4a8c848c1d4ad7)
(k 0x10a9f474a546415792b26769784db263a0d739b245b2149191a1b6715792a3a2c6aba3b674be46bb9573f82464a8e98c91922a51fe335b0c39fe7a489ae8c8914654b2b))
(b 126
(k 0x12b234949710d9ba7d1d2947715e839320855fdfd574f94ac9252fd0a9cdd260be98d4eae8ea5e25298a54914649322cc31fc8d628948bf7f4bc811cc914f94a05f94a54772455f15)
(b 116
(k 0x1153f9927724d2b3f5190c22548d3497e5481bcc2952a45f64926c512f4fd572d8fe27e3fc54ee988a910c54d5c49435929f0fa11d64a2aa93896e2491a34843aa41747a8e89695224c2af)
(k 0x51532c517c8cb24774ac326ae49838c555e3f98b1d2c49f0fe24cb11fd319ba363b95e2fc974c4934751905f2d926c511b54abe2a11b54b151d27c4fafd92ff))))))
(b 97
(b 117
(b 167
(k 0x424929fe4989a34a5e3fafcaf1e4a9244990734a5255f95e3e93248a96d7097935225792a338a624c71255095f99220c7d4249124d52c3)
(b 175
(k 0x2f44957e9bb5d2f1d4fd0c9549fea2aaea48ff4854555e6e55dfac32ce92ae68da7a2d834c6cbf1cc79192812466ea70b39cea2aeade15a813ed4130c93aba8a17e9709)
(k 0x109619ae7b29c2a54e49838aa5867d8eac9064d5c9b4be370d212fd)))
(b 82
(b 126
(k 0x1cc752d28aaae98a5440e923d99228b2392a62086851cc571fe2aa509abd42494a4a495234d6922568b17ca4a8aabc8cabc56fe2470940d4b5250d14991a4a97c56d2bf)
(k 0x17eabc8c1698a9925f26d7e4fc246aea2a7e36c8d3353c947f11222a91da48949491093496d2448d248ced7e3c9fa5297b0926210948eae5b5f932449525e94eff))
(k 0x14a9548b5cbd0d7498fe539febf2bcad1155fa4a58926152af1929fa5e84afc0fd624d8c691092488e264a8aa561849c944d3fc9b2c417f234556241a52578e2848eed73ece73b)))
(b 110
(k 0xbd4744bb0cb1204750fb8ea36618fe8c8438628524e4aa70934b935538f7092924b9f694892a6e813ed0753a2ad7)
(b 82
(k 0x119082c650e08582c94c909dc164a81a5617c6f12e6ed758a9ca92b49722509)
(k 0x5792a9c9322c951f2619928482458664a8a6537c9557cec28a9161a3a6ba7a18961a4662186a929cd7949f612244926bd25c7f324a7091a28b25490a3f8e294ac64b05))))))),
(b 103
(b 169
(b 100
(k 0x81b5cc320c2dd456b93a929065499a59c549101bd6d4d3b9264b94e29a7742d35495de06fad837a6c550329d06b9)
(b 111
(k 0x2974d15b40e6a929fe814c420523a594d214ff4b4a6a86b60eea5c540ed733792f3777b6c25b4b3b92e81a5e4b526719debb)
(b 112
(k 0x25cc7150a5ca52d4e62aac943654d44b62a810978aa9656a4c5350a599532f)
(k 0x3a9329aadcdb20cef2c410b4d3fd0296b3420646ca69a7f837d34ff6da5a22a3a9074d3fd02bf159a0896974a91ce521414e967154b5b6c3))))
(b 167
(b 189
(b 112
(k 0xe6bf1acfd28c5720e929267e8b6969667724a96a0e7f)
(b 114
(k 0x1650ca8d144451a45d1d4811fd314b498a4aa69fe28cfe969fae5)
(k 0x132fd1ae839164291a4cadcdb294a31fc2467651b34918a51869245acac4873ac851c1e160e6ef2cc83215653f43baca41a8c3f4a337a2db6c3)))
(b 99
(b 181
(k 0x516f67d504831ac7f0c3bd8ff5f2f4516ce3f97ab49deae8de9dcdc6d98650976499ae3fbf47f986549665b83e984931d57687)
(b 185
(k 0x4b50730c751655bca596d341df515cd395169ac0a776716577a76948b92ee0ea089cead6fa6d241d65237896d354a4a5ca40a0ea0a760a2a91d42dd0a812fc21e52bb246cb5d)
(b 205
(k 0x177254b4a13bd410bdd36caa0841d953d77c9c930bb92a633b)
(k 0x3f44e69a29549153655054594d2c3ba5243a62a2cec30e52083a1ed37b9da871f14da5b06acaf637ad6b9852d074d2eeca19aa121cd7a09df27))))
(b 79
(b 147
(k 0x55ebaa89febf4b53d2949ba7a8faa2b2b0c5ee3eaf8776d66ea0aceb9)
(k 0x2464dd5748cb92947294abb39dac399865f9fe9e93a9694a66952488aecdd2361d5f63c1dea37b59d733b0b997a525d92955e9a2babb2fcc335d23969fefd))
(b 59
(b 219
(k 0x216599dccd2048b2dca925cbf244aba1693a5eb194b4ed6685097b55235ca4c27ae59893227ab783a3e93b5c9c84bb5e62928a6ce566bb)
(k 0x1630fd9da5ea1ac65b0d5ababe8b49c27b5749ed64a56f9d85d9af57ad9cc24e5a9d8a6cb53b4c4adc8d07abac693abeb925249a5a9ea722475772a4e0ef234952d49ecb4b))
(k 0xbb14b94a0e9da14fd3bc950ef979ca459aec305096d7e549ae9c9165c8b2a1531255234d)))))
(b 160
(b 175
(k 0x17b5bb5c3d5a4cd2f44b56e912ec6bad23da921657194d1f4f6f65a67e852965d87e3d91e494cd4dc834f67e49aa4125409ca97a3e53c78534ed2547c934798b13db2a8eaba768f94d73bda6eb9)
(b 173
(k 0x12d42d6c5d9627b35c9315d9d85cb54e3ada3c6b90ab492650896a052f5da8c544e60bb5c94dc649dae292bb4c5477b0a95199a5d9262f6ad8bcb72ec9f2c4d51414895252b34e73f)
(b 177
(k 0x5340d254dd315ad3b262418e6a697ab4a969d9425dd9c5ba9a989865c9425d8ee39dec1033d2869a0ef7b594812866217a856b894a04a55da8c2de7a54a9a969fe125b4a8ca9595873f)
(k 0x27b2f09fa96af375a4b90b3cdd0a4997628ca93fc9113bb2a96b9049d4572549fe488adc2ca32454d58d0b7b9782165ee31295b976a92467f25))))
(b 162
(b 136
(k 0x25b474a5014fcaea36968b960cc3404a92f64a7ecbc4d57b989429fc9c2cb255654b5457e5e95a56d7b1ed1b495474dd7323)
(b 178
(k 0x2b72f48d4315d98a6e15bb3cbe7aaad5c4de5e93a46a1cb42e6464953d59e5e24abf4f67f65)
(k 0x296b949d2d928a54b4172ad2cecb254dd3191b6c77b3627a8193b12809faa1ab64993156cef2cd3f294d74b65e075abd752d49cb3294bd97e59aa298cbd3f4de4735)))
(b 170
(b 136
(k 0xee5ea053a5996e6a97e49d345ca033130c5f9732312fbd97aef12dac9668197ad7)
(k 0x2733b17b198ea9ccbd2748c4069a98a46499ae14b80d34eb290b72fc9d3292a2e4bf3aa7a9693259cd497a5291a7a2f475244a2a5ea5926bda4e91ae69aa5))
(k 0x15abf2eca52cc914b42fd0f2f0a60eebb4b55d5191eb910a49a5a5886dacd76d5047d6cef5c9aa23d7b28e5e9f8accc4d524cb72f4a14fdca4cbfd23))))))
(b 121
(b 100
(b 99
(k 0x4ed35074fd1f40c23d2928902969fabb)
(k 0x10b56a3d190a91cd1e4f8c68a9fa4ea6cbd2168a9528b12d61ace9d9028c91e83042c751b9e93e8fa068c95a1494a4e68542ca183ac425a838a9fa48e1648a0eb9))
(b 82
(b 156
(k 0x8aa852746d3147d25)
(b 180
(k 0xa9947154a5352f4b12dc971cc91115b28ca2290a9aab425e2abb)
(k 0x6bc2d034a4854542a6168da2a2a90a5da3e6bd743a9ae989b692a369a8a32dcbd2c4b92a4a185cf42156e4e942519525e976819721294dadcbd20ca31572d946a8ae62b4d)))
(b 190
(k 0x2653abd2626b93a8f996b113ab91497f8ea4e9ae96ab43fd071753f234eea925a839628f952a1)
(b 199
(k 0x5b9629ad348a9165197a5496234943292b4b9172519624c95250851ab4b14750b30ca94eb6c8e92d26ca38a942bb)
(b 208
(k 0x2dc8d02a6933f2e52d288d22dd23859ae2dc195527f944694b47527e54975220ba8f4b543074d43fd5261a2a4ea5a7ea0281a1625ab925c9d25a8547ca32a55a5e962db12d8a942bb)
(k 0x5bd34b93fd2d08f2a5364f8f64589dc55235c943070b74c896a6cc36248aa46b92f5b69d82155b4930cbd4b4a108b9f9729dadc292651248f4b50a6b942a3839bd35))))))
(b 112
(b 160
(b 82
(b 111
(k 0x5452707cd764a98a2b3b2a291a4b49092be6bb1f067539623d91e49a76127933e6a653461495472d)
(k 0x474535524950a969ae930a4a62e342a9c8f29231a9696926bd0e6293254b54d428a4c7454e5a9da931f4c53749d2eb117b4569293a761c75d2f63e2f5251865aa3))
(b 91
(k 0x928b9949425b91e51ced570e6429729196e47d24169a4c750a15258ca559524b938ca52f495ae94650c7c1852e6b8f25b91e3994650861225255ca472d)
(k 0x969952eb123c9f08f9393eb92a4144ca4796ea32842a4a38f96e4d91e9681e53f2d1eca316251a3ca15ccbc730519e572548b92a4a39492eb487325d425b91ea5)))
(b 167
(b 111
(b 180
(k 0x27c3e92a5192e4d8791852665294a11365194a52d574f9cc508ee4d90a27c972852b348f657159b9aa251aba98a7681)
(k 0xf940a534d4e51f2cca35450323e2b94aae9867ca634512639936518ae4b9020ee652067725))
(k 0x4952d1ec9f514a91254e50a3a92a54854add3b3e69a0c285224811e4a196a4cb304badd2d2cd263d88f92416fb4a053992ab298adc24cc240cb546bd))
(b 169
(k 0x2b7030a5cd5452c60653a7298a4b490b32e562499ab1f2dd2d)
(b 175
k0
(b 171
(k 0x24a81a5296aceacac4a716281be44b93697a3e7c94e47825e5aa6a7e97a6afd4ed1f3e526d5)
(k 0x932f4a317e9ca5212b2f26493204a59a973525394a65ab105752ab25fa4a40a9294a8e2a773525294e65ab9))))))
(b 100
(b 111
(b 175
(b 169
(k 0x257352b62c72542d39514de51458e82a6aca94cb50715)
(k 0x205154b4832ccfd46c53e4aaba369ba8f0b10640a168daf628f0b7e88fd44f94b55720d5f2f62a7b12555d2d8a8bea755d494a5cb5292de169da3f2b))
(b 147
(k 0x14737145b9a4a96c7c28cde2532d2748163cc6ab9068f9394a4ea494a9ab62a31941cb5b7152ae23295a766a94a4a5b937464972f4834ac9ba57351379497195d1e5b0b)
(b 98
(k 0x20c6396a7a958eb1512940c2cfd25a93a3f07)
(b 91
(k 0x12d464754a494c2d1f46d0727685a5295ad28fa334717b7c833a74b75a61683a768fcd459a3e048a9cb61618952db)
(k 0x24428e8e93a6f1b36d2909ba8ed6338f625a81244576d8e7152b639c6415e168390742cc637895c2d196d88da328112d8a862839226308da0483b5a8e839446065a8cb6e9a85)))))
(b 113
(k 0x54a8c7b38c31818d466da04b74069a41a151f085a8d6e968f2a290b4e99648a4c3d8a94b49d2150613c7b49c8c8f891a749b2364ca52a38aa8e9a92b55d2d48d154a4b759616ef)
(k 0x42c41d1b09b9ac2cad6ba3e819de8c92650838c0c40a6a499df1b093389421af1f495030746596b1)))
(b 130
(b 111
(b 82
(b 180
(k 0x7ccc5234644d4c224a328aa061e891184ca13185a2ae542ab4ff171959fe818acacaef0ef4d48e2a9a9234c54d8ca74228c68ca3e42acab885ae3e7b838aaa1)
(k 0x1f2bad5d654966251a06a8c5448df254a2a93a4a6594224e85244cb4969b073f42cb159eadaa8a8e83a4e9aa470b46497a92b2a76839375263e81a668c89bc7c935a64aff))
(b 91
(b 162
(k 0x7995a46b3094731c4612248523ca9123598abcae7a28f2b595234d65a9d)
(k 0x329644e552aca5aa293aa9942ff4c5230aec7d529894296c1cfd095a44e659aa2a28b39694612d319c46101dcc215049223ecc49f2a53b15))
(b 97
(k 0x23295c2d0341d3b12b3be5a9d8ab9cd4b26cbd98943150de959fa83a329dc8c454739890377a471f)
(k 0x3be172b4a5034950712d509525353154d6f14d959deb29bd3b1520e41a568c84ecad574ee2a7ec8c508e69d9629187fa849d1f557504a977a571f))))
(b 113
(k 0x4547b10b2b656a9a4cbf28c4569a429fe23b4d0859ea6e98c1d3524aff40e92214a396a04518216d2ad2cd2671a471f)
(k 0x92c1cbf275034acb312d20d0a7791e928f624a96c2d1d455668fb549328ccb09f83a3a80a3230d0798883a04d550a068592b494c340c25e877f9aa8cc7d1d4b5de20441dfe9e90f1f2cd2b35526b1)))
(b 111
(b 91
(b 175
(k 0x17b16cb34ac914b4aec1cfd46c23d2a3293a5994951e5b0b12d8aa72a8a9719)
(b 169
(k 0x2852d4c4929d53712d2ce1735096c2d3a40a968f96f47)
(k 0x2af5b5655f25a329664ad1c51dfa9bc6d3d40d29495072763aaae9b87caa4812dc536ae9d9945b9467ca5a9d92f37acc544e4ea1f2752cc91ac84ae5affa3a6b1f)))
(k 0x4ad25455592053516b8aa851f0ca17e852cc7d2dc2ea84c64092b4ec734cd1f2c45ba6ceb3112d95a5e4da4a4bd4b55e2a8fa76ef))
(b 113
(b 91
(k 0x10aad216b328c2b33d5762a839fe59adc05f96c2e569ea6e8f93d18c23265414b53726e2a25b0b46e469d)
(k 0x102a92dc9b246419369d28c05f4ec2e567fa0683a52929365b89d4062a3be3e9f027cbe7fd24654083fe62429025f4e986598919fe8b26d6e99))
(b 107
(k 0x9893f1f264839267f94246a4a4c93e8e9f280a32b742c1f31f42d0a8d88da0d25465331ff1f26cfd4f892a15273bc979071b26277c64a12b27cc7d0ebf1321330723d012b647a3e87429dec3)
(k 0x22aa147441d2e54a362a697274992a62a8c8ea47d3d4c50746dfe9311e4193a45a2a959325ba768ea3eb3)))))))))⟩,
⟨(b 175
(b 179
(b 201
(b 153
(k 0x2b2892b51b33d3131263afa0fab978ab2274a59ac2cbb139729e29898567569a6ab214a56942b99692f15)
(k 0x3f0badaa28da260588eb913e9715929833ea246dd6d644e52a59c28312d4e91a0588e4592d4b84bbc51729a8b94ad712e52cb444d2e788c34c92d52d450715))
(b 197
(k 0x12d8be5c8be0d292a22b6ad4965ac798ac1e7c20f2f4b)
(b 205
(k 0x2db2d16989a9296d65314ec5251537a629d92f7b1755662e31c20507154c6a222b4d5e56d4e50b96e7c65d496ad724bb068da1e5b98b4b)
(k 0x2a2cfa629aa72bd8a4d457bad92da5e5c1bdb6c4ea2c9b06b5cdd8f))))
(b 164
(b 203
(b 201
(k 0x334ad081a891ab5a16309c22ac8d5d942b90bba494307067df682a68faa4a8b15)
(k 0xa5a5a85e5daf5fd331354f6a2ba8acd154d5e5895a52542f3e14c612e52520d4da592d99d7d1d0bb2aea2b2a67372b296a0e5da8a4b666ba8a4e5cbb316974f))
(b 195
(k 0x2db354541072dcbb7299b075f3149b63d7f08342d15cbafe4db07572ca999722cb97384a74cd074f)
(k 0x145c9d7d0b4b57f4cc2b72f4f2ec2ef139bc751955c9ea6285a8a4f66e149c1e4d3d44d1da78ab175859aeaca0c968e1284c3a8a93154deae4f6676b)))
(b 194
(b 167
(b 201
(k 0xc7df5935ec5754d3c636a89453c52d5088325cab61dac55b2e5092e968bf5b)
(k 0x56c49497a5b1aaeaf69eddd696d59360d7327b274ec3e6d737326a8ad228b2d57583546d6e0a761578345c973e6f616d96e751b496975f))
(b 83
(k 0x1332a42374fa5a3a8ca4e9d95bafa9cfd55c9da96ada32abca42055a5095242c812a54a4caaee14dc4dd4f8e852c5d136baa27898656d173c616565377ca5a44d3747418f17c9d3cbfc067b6b)
(b 203
(k 0x20f314f483a2ea5d7c5cd5c4f666a5a0eabd3c98abebb986b590b709428ea02abbe519)
(k 0x3e53b2ad9760d3355d4f5ec3e4a655b06e3a62a7a7a14ef9b9833cdc9f2e5376b0535590720ecbd3d1d49d576bd194dd2c4f6be9ba668eae6a78e15ad334df06fd))))
(b 169
(k 0xa2c4e6ea896d30abcadb4d6d5835fd5957d375162b6b06665a92e5e2b4b0676eea8aff2d44d29505258aa3a9ba675b)
(b 184
(k 0x5662f4f57c25307ababaa69e28ecc42cb4f859f280c94b59f28eae737040c5efeb997357eb24ed9e94a9e9bcf43159ea59f21f34baba763e66f1b)
(b 134
(k 0x5353d6ba4b155c5293f427b51bdc1d1d42c07555a76d78aa3a2772583a1620f2942d4b5d15757c5ddacababb5b8aa62929faa7a3b2d)
(k 0x26d1b4dd3b19f96a96c7a6e9d8285576babc552522e9ea4a31e5a9da6f5b12da795680aae09796987578aa375d)))))))
(b 126
(b 167
(b 179
(k 0x13757d5b59c466e6c7a763aaf6a5897afa2616c510fc9915fb492e7527edea316f9da6e94a02a69019684bced592b440a64a5ab82966f5157d5b25a9eafb5715f9ea76ac91aaadbe2683)
(b 187
(k 0x17357430e536756d7b4f44c54541ae212f294c6babd89ecc55d4b48355b8446e02949869ea822de8357e2f49)
(b 185
(k 0x4b45de26acacea0c755712d94855a5e9aab855d7585526b2b3d2d5f236728e196ada61aaaa2b068784a4eacad24ab235719e8a6c4d5d55c64eae9ed250fb79f36b)
(b 201
(k 0x5352d0cbbe93329405135ec0a1a498617e7ab6ca75e1c33d53662878ab295132ed0196dac2aeb69eab29c8acdbd3d968a6b851b4f56716baee5e534b)
(k 0x2cf49465454f52d57c526324054957d8f988b7526529e855c647d25cb7c065b4b)))))
(b 179
(b 104
(k 0x266b3173847b2b24698e73a7a52a830b4650f2ec4f9163d97713)
(b 122
(k 0x80d251352a0c7b2ec75)
(b 86
(k 0x85a0c52be4bb40519)
(b 185
(k 0x26b0b44ca15644f52e4cb1c2951b9aa1ef952c2961687a5208d2fcf62683)
(k 0x31cf91d5132649f43d4b13a879424ca3a8092d89885cf5132651d43d4b2994b5b46442d0a63a9a8ca2644e7a6187cd5d3d57c8352ca749)))))
(b 169
(k 0xa4ac6ce43d5a63ccc5ccab5698331c974cd624d947371139ba62acd6c2baa55154d8185ce6a9b87a5a09b8d9d66f4b)
(b 171
(b 164
(k 0x52d5b5bc5b6969ca7a83a9b6713da4a5a5da0e535073e627370b7a94ad1d67a83976b3a674f)
(b 184
(k 0xadcf446e9699ab61374b33cad45c5a71ea4d6e7b6718d85aca9da96b9ab683a5b37)
(k 0x9eca54d274aea0e9eced414b4c19f2a5a7608372adf3b4cd29226ac9ca94cf6ce96810b294193f5952c35f6f5ee829da52c7cf69e2b289acb3d11320d3db5d34bb4b66f49)))
(b 185
(k 0x15b5bcf54b2247d284b130c4a54d3e6929ea7640cf9535595752d4f66b1b3f49e89eccd732953ba4a0e968adca56b9a95b1309ad2e364ccad3e626839770f)
(k 0x7ccd51313e14952c05066198e9ec6d2d18e9a95a529765099e9489ed9d35899f2708296acebe6b032969a9f227499aca27498d89acf4ad3e456df29e95a5d9fa41a9f1352e1f33))))))
(b 112
(b 179
(b 153
(k 0x137044d5eb30f49ccf4ed2514d565025091267c5d01)
(b 167
(k 0xa15455b29c8ca6eafa969393b5755945d390b95a4b729296dea3)
(k 0x1e6929733c0f31758871bc52d8998a4299ec743c45d3571896c3eb2c1a26ad52c226664691e878926288ba248f2948e518104f2a72b48121e89a84b6b9)))
(b 167
(b 134
(k 0x29a9ba8a9caac1d6caa33e51d0b955e52a6a7293a8b492dea8a3a7ca8b3b030d44a127d254ed722b2f957d460ec7d55ca530d2f2d)
(b 194
(k 0xab5192f4b55d3b2969b92e9c85c9265a9389ba5e3a9d84b9d546a104c984a151972c3)
(k 0x28546ab574a8ced5b55c40aba448d661942adcb44e626a8a4e24ec54e57349696252c349c49d564bb274b66c17e7d285724bd6e5b190add5d1d988f92ad579b86b2245f9f4a2ab6aba84c396a4b0f)))
(b 169
(k 0xad16787a07334955f1932dc6d2664bcb6d6a89468ecdc5dee62e4ab81a4e2ef5192a6628cab9bd2ca8a5aa5898a852d565295255d23cc35ca3b5b)
(b 171
(k 0x1c3253f53940d312fd330a8cdd4f8998a26ef953eb30f18ec1adead9468398a54833ac5832b55952c1ae9f0727d2f49)
(b 177
(k 0x1f4974944d556a498ebda77174cd4b3e426f29a59379d962bda4a9c94307)
(k 0x98c5cf940d2d15a92a6a969498997e70aa27c89abe549535514b61e98a073352c3367ca9673b12bbae2b2a6b2d878b8b0a9acb4b5ccc20e7d4d65a50d6e2737))))))
(b 168
(b 179
(b 202
(k 0x16ecb31c9930cb7aaeafd246596e3a98630d335b0755b93a618a4a0cb74cc541d59661a2431d5251b3c1029d184891f90e17626116c73a932ad)
(b 166
(k 0x4b463a9a7f94a5359f752daa699eaaa76a7aa299d9cb695a2de7d4759e92a933d)
(b 184
(k 0x55d0b224a506588d0b40ab42b67a7c9ca52d249946c20d4a5cb3d29)
(k 0xc70be9d4a5b78d2c4a5a5245326525225cb3b1678da9246ca11d4a521c818a8a5679154ed7353d5756c3e4a6b5d24a14ca334d18e4c912a499755e2b29))))
(b 187
(b 194
(b 153
(k 0x18fb4cf51568d5b5ad5f0c7dbd598edcd77)
(k 0x59e4eb1285155bc93aba7fdcd4d2b2083c6b7a66d9d7f5de9b1b19bb387edbeb283d3c41c83b3a4e5c98ec31135499e3aab223b59334ab1d48563915728b9a3b6714e7fa0d1540a0f3d))
(k 0x2eb25454ad59ccf052b3d593967a7ea9e818b98da5335))
(b 183
(k 0x19b5369ebfa322535939513b3d2415922b1e929aa26e355c18f59a4a332d)
(b 177
(k 0x30d67a0a9a81a636b3f54f16cb5c651d10b81a621678594ead33d739ea522dcd4a0a6a8a857f02ac9ff83183a0dcd297e9835659b4a54f8e94d56535474f9bda2749)
(k 0x14198dad4d46d514f50f5ec216b99aa4a94c64fd53c15980cf6928ca5a9491929d299a8113b7dad8f9ed252d4a50759e9f1d)))))
(b 98
(b 169
(b 203
(k 0xa6a57135254b45533216a89869ba668eca43162b3105cd2e166396b5454525e2b2d)
(k 0x55ae65a87a674b0b7a966fb592ec1a668e96337044d46a5cdd495c93e6394549c2e6e6afcad7b0a3314fa5165b4b8ad3495893d3545546d68ea6731))
(b 164
(k 0x7cd06973156d3914162a929ca2696c743e5728ea9b3315f5bd2da0aae157a6c54cf2b53d53e272b0f14e9564c828e56b94762683a5b37)
(b 179
(k 0x7cb3d4ba6c6c4a67ab4a92c2a6272a030b4ec56e763c55ba094a55d31314f19492759cb74ec7cd5c9baaeafab72d3169b152de10b5ca0cf138c205732d2fcc5ad93d17cc5036afcff41c569b13)
(b 194
(b 167
(k 0x28c55e5251a8ab498aafa16a89f36b177a0a02b5941b4d2c4f6d27fa9b3b096ca6aeb3abea8a7a9ca775b0b7ceed293a6296ab71d)
(k 0x1cea6cecf94a533099cdece9eaeaab9f293c4d5b42d3141c505139ea6eb6a76aa9ca83a5298a5b1d))
(k 0x11b3f451a17274b55b52c5363694ab693aa25355155d0b56ecf1540494a5a83a16e14cd1d)))))
(b 182
(b 84
(k 0x87cdd1914978aca94c542b6e58aa1e83cb533056a0572e31498c8a5c0d5b2b5075953d9a8a5add5794c2c26abf2650652d3d456b67896799c7426b574cd374ed7261932f9)
(b 63
(k 0x3a91ac527cc329cab040a6d729da3a959b2ad25c525354653b4ad729d14b3ea2a94855ae49f4d51a4a48d204eabf15b8c88aa7527a5a669d87595a3a12951c551d3e45941d8699)
(k 0x812a4cf534992fc4693b2d256ff0b99b932a5a2a95a6673a0e67c3c4488a9851b4a53209941c557ec3)))
(b 203
(b 171
(k 0x9ea7452ecb354cd39159a6a529ca32aa8b7cf66a71c4d2d27ab3a16c0a3261a56718c7ca56ba7a2b49)
(k 0x1335c9497ca7236c4c95c54fd4050341d1915946572569f263a0e535394a5598acb40c39bae4c7526328aa729ea4a8089d4b42d3675cc4d492dcc34042fb4954b1e570b))
(b 171
(k 0x959529c903372fc8c97e9b4a47cace87c543e5334d62695b3d0313d594f99b8636cb374a53db3af6a7841d9c9941cf931d1540433d06a938edf49)
(k 0x1192e4710119450666aa4c314acf2dc2fe6ea5a4a63a0e8185fc6cc31f5976152b8acb41048126d7263a0ee30516cf6b9ba4e4567696a9614908c6d0f33e56f9))))))))),
(b 148
(b 111
(b 112
(b 109
(k 0x52d2747a9a8482869eb1ce63e8a9fc9cbe4ab093aac81948fa3cb5c448a24a959535028d8965f8a6c9d15509195152f4344651250c9ca6c54c32d)
(k 0x25b1908f608f7112bcab51c2248197ac611240cbd479698a156892148f205af0310947e8ebba9a4388aa849334c8f3152797847a72ad24cb120e1a7f))
(b 132
(k 0xabd3455344af47d2707fc6d39569466bb04a1)
(b 117
(k 0x47a84d31264099248c0cad254471fc040c650e774353a609260de7d3047524c8aa4e8ca0542db)
(b 107
(k 0x27637a048724c4095a3c90a5bb4c95)
(k 0x3fb04ab0ad848a6a75295cd1929a309f64eb4cc13bad42d68e9d942579565345261a55a768cb6d1134425b4952d1f50893d353ab5408ab44428ea17f91951caf1fe9a7dad52b15)))))
(b 126
(b 112
(k 0x11f4548712e4bd2943d5e628226c6af8c9f293434c14449509cc3e7640a1a8fa5a8a8818196ab11279c96a112af25e3286a2a87824f294090606ab)
(b 109
(k 0x4ce1a55c9d1f46447cfe16f274b51f2751611f7fa527f0ab7f917274b4f94650315)
(k 0x12d84a8e21a954554793a2247a8d1908ac458aa11399384a9fd1988a06b104cb46325191657a122773947d0343407115c0d3a4a9a31962896c65032354b4cd1f8a8c55552b2c5192bcb740e4eab)))
(b 161
(b 117
(k 0x1464ea1a9f464445460b7431ad5aa292e50b052f2a6468ee6da4c2648d1ac75099564e2adada86a767224e9d4a5b6569a2ab)
(k 0xb6a25463fb040c2ab4cd465f95ab51332d58227660ccd432acad5195e9f25a3f83fa7e934cd27112ab579f2bb1166489ca4cc95d89cab4b749d2d60b7cd1))
(b 112
k0
(b 156
(b 117
(k 0x54e368fcfd2744409f49c867e968ab93a230d22a2847727c38abc9355a2268cbc4fd56aaac6a2a4e889a26d992a194227eab9ca5b19)
(b 132
(k 0x27f1f0938dadc9d2c4c92bca1)
(k 0x47c459465896a5594757c9d19344127772dc0aeb550c9cb154c204772853a24d6e56d1cc951851d26609fd574bd1928e267475752f9f9929f4b57e24c9f51cab27ea3a6697822a752ab53455f15)))
(k 0x27c13ea35a92e57a226dc553b20cb7038b4d5e50926b12acdf0af069aae613b8d224ce2ac9224093f03285560a18ca2aab24db63fa22c5))))))
(b 154
(b 111
(b 112
(k 0x25d17514a10f611ea160c450f24ea2a6a1433987b6c26aad6090e49935a3a2a94a8a4d47b47d0f34e5e7f04d52b492ae4eb2aaaaea1e8aa8a28f1543d452252f69888acd095151743d2f35e76b5)
(b 103
(b 177
(k 0x14d1d443cb334e1653515224a32cd354ad1c4aa2e38a8a87a7a69a9b2b034accd385942475174f45263b4d5152ab510269966db)
(k 0x157accac12b4595c651f07797aae9d8346528b252774ee8e629b70b12a4492b4751f465a2df1398c9b65a9295353b5153937d192ae5aa728ea568f15))
(b 109
(k 0x29aa122c23d5a50a3a2b5a684a3f0b29269a2aa6a3a9a9495153923f3507f69d364e95)
(k 0x1032f3141033d569433b46442cdb97a2293a3207b979270b22e8ed337c6d8d31029aab4a1858b7284ad09cc2e6ab3628224819aab5be27244cd55921d2ac1))))
(b 126
(b 103
(b 177
(k 0x8b12e6590a599beb2a1ea29773945c4f50f9da32465174769a86cac0c0c5ce34d4f52a879be5d838d0d1d15cb52351747)
(b 167
(k 0x4bd571739cc653b4a57747cb5139a5838d363a22da347)
(k 0x8c9768792b452569ea1e9ca1a84a528bb151f474a5a7e9da728e88d8fa7a8694525d1b132d12bd1d43e32df12f68a565aa3a8489dd2d29344af4768f0b)))
(k 0x11528c4292eb755cd144418d2eb327251a2a58a3e62a643a996469125696664840cf4b72b4935150f234b38aad4256320b788a5d824398a4791a11a9708aa368a87abd265a8a2ad47f1ecc123516bb))
(b 161
(b 117
(k 0x24e7688a5697a3286aec9d888a2559222ada5745a9b0429830caccb328ee29a95c9d595550b43cd13a95a12b39cec970f459d344ad2b4534d12ab)
(k 0x28c952ccd304e6da959aa8a5aa1eab21e5992e649568e8febb3444a5a69a9765983ac9cd155d4543d1d55c2c8f9921119aa8a8924d82df))
(k 0xb32550b455191be59a22a7a4e5096a8c9464ba2ac14bcaca168ba528c94745d4d314d337e4eab0c546556609b65aa168f845b2cbb0cba6c5465b7e8e93))))
(b 130
(b 181
(b 111
(b 112
(k 0x429135d032aeaa99a8c223aa2aa512d324e50acc75161565473ba9e85a7623e0624e2b0f24e87a2a8c90a2770f4556681855a5ca124e3b4d)
(b 102
(k 0x1565328c8f10e37a147f051c9d56314de3fa76a10c555a4e9dc2485a8e8e8deaba1293)
(k 0xa3a3bfd0f1fc69926a2a1f0b08c9034d24d3af72cc2054243ac4449662ad0934c935153d4e9463054508cd05fe8124d42c5)))
(b 103
(b 117
(k 0x4d4309095487aaba24554f4a1142ff43d4505b9f8de932cc55cbeb2869c9d193fcee232ff5093e498a5cd6125650966c1de4f1d4857f4ad3b40d454569a9d)
(k 0x2764eb33448924c13b4d2856a42926a3))
(b 167
(k 0x8cac58aff2fca92d51d0409fd423191a699824293ea32ec4fd7e27cc12fd461bd5327d8a93)
(k 0x58d2d1d28c5da12ad84fa8c93565092db14d10b14b94644976688a11acb110f7fa4ca36295b4309fa7d266096a59a4e47858a849f519a333))))
(b 169
(b 111
(b 112
(k 0x292a0c5d1d4853906f21d525092f355144e5528e9430f12e4291250aee56d02a388f2ad6b4d)
(b 102
(k 0x514ee64902849428a90a6f276938ee1dca16290259a3aab03bb4df259ad4134816990a2b4699dcb34ec858ba1287)
(k 0x94a829a9029d0594b82b7354e4de8bd35094353a64840bfd0f50b1445d4d1bcf643ac4ad)))
(b 156
(k 0x9cc548699211d39aa55660c9c509a2358a1c5d151ad622829f648a0c9c4261b392854520d1d4ad56c5)
(k 0x93d34d314d938de9d43c8ea7614b9dcd58a87c24152bb8b9ee4b83bac413ea9a6b2493a9a90a728baad8aed)))
(b 163
(b 161
(k 0x8b97687ae42e55660c9cd11a2558225a6a95c982f709ddb5265cab63b9821133f49d172746124eff2e50f48556c5)
(b 156
(k 0x11f3dd4713fa3c552b0c18a815d428b8d7155182bb15562a4c56483de2e5098a573057327)
(k 0x1f28bced4f4845091e51a22c54a4b13dd1515b7ca4e50a8e08f59a8f355dce4021df3175caa6764851113b8b946f947d8a18b294d53345dee152c918aab27aa38ae69ae64eed)))
(b 161
(k 0x10b4d493a2ed354d5d5356524ec547c25e4e27f5d2cd164d4a95b5722a4b94458b3b0215936d549a2629824ed721a6a92756af7)
(k 0x3054d0a98ba174747d1118a9d8b9a38b31764e177452e6228fbb43dc55972518ee45c9d6a49982a985db4d1f30442da68fa4c5362aab0baaa52669a9af7a398b1d)))))
(b 124
(b 163
(b 111
(b 193
(k 0x4b51507776a2f0b0853790255ad264a124ecf95347f49aa48da160df4942d52559dabb)
(b 112
(k 0x1627f127558fe3c9024792656ad50314d2051e3c8ee5a90a253194248f2047f3e512a9)
(k 0x93d34a6a7697a128aa4e7542c42e2ea6aaa88a4e8483b64e85a556a8184ed273bd34c9424a7a9a9783684a4d533509dd2d0b455526282faa4b54264eab)))
(b 161
(k 0xb5028d6b33949da48a96f7274bb3e4548ab205464893a76977271262248d4acff4854b558fea1ac6c5)
(k 0x93946ab1fd3351d1128e408fe88855a8e4e2d72723c9f1fc9362bfcf92ec265625a976559271dcb551926ed)))
(b 111
(b 102
(b 91
(k 0x176a38dc96a7662959878add352da7d5c37a6a2534f5653541a3ea3d8c5dc744851ba6aeaaaac2a4a2ea0a5aa3a3af9)
(b 85
(k 0x51d174258910341a8e7c837e24835ad473b90b4d)
(k 0x8eaec0ef27479061f27720d1d44944236489034d424af9a8895ad1551d590c4a466a96ceca210277444613e485475766f06f4891e12930aed124a50351cb53b90aab)))
(k 0x49c5c712c4bb204951771151d150206b258d35155052949d3a1028f5dc0cf7028d34893dd150dd1d4a95a59830a24793b4810a6cb54930a5576b5))
(b 117
(k 0x534b14ae5e9d3242ad130958d110914f9624e906153592452b55902ff3b44fe5e8eac65da424be0611b558cd633e456eb31d4a509549da93)
(k 0x8eaacb109353d272c63a7caa4454ff4e9928e8f72d5da84884ad4b14bcab454ff3b526af))))
(b 112
(b 111
(b 193
(k 0x232a91fc492d4a125a509526f95a81a1e85a04548aaab13ba1ac22775b9c9da08dace76a91fe9a8f)
(b 83
(k 0x5aa547f13b39a84c540c0c2b593a12ab23c9792643927224775a896ad48f11e6f21e32a9)
(k 0x1668195289464ad204852847b11996a4c2a6125a8a93ddf28893b4e481cbc50c451f8909dcd4aa12b43a54a10654a91e7b3f9564bd095491f424f90a9598ee4aadaa495b3b4556b5d)))
(k 0x13ec924cdf1cd3b2ac272a9449923a8fec5035accb1399262fd272a4df3f83fa84a90895093ec924e30aad8aed058cccfe3996a558ab62a22d7))
(b 94
(k 0x314998272717ba4eacaef334fd466898b0944410af7235465a902888ce688ab62962d7)
(k 0x30b147f3b51116d84a2e6b942a6ae4b4a6649897cb54d29a84cd5475c9da88a04ff08abfe827b90aa69a24988aa55ae769be8d)))))))⟩⟩,
⟨⟨(b 111
(b 99
(b 112
(b 173
(k 0x38c670dc730671b8e77312db592e3bcdd2b2a6318f65ee5e77a5636d4a1cd265f)
(k 0x31656508be9ba264d91e9896c2e73726d02328be9891e9730c4e6e696a4a13f130fca73165698d1c408e65cc932e6815dca58991ee9))
(b 182
(k 0x2068e738b69f25d292343c68e94b343572f5acde1e3534b9061f4934ae8ee53a51f28e478511ec2ee7bb99bc752c4634e8469bc75628b1c54755052f8f8a4bc4e951d1f45c4ae2b2d0758bd7502db)
(b 168
(k 0x2e6a5525250bdd1db71f57c24e8e9aa5289ab214281395674bdb6149b997d4d5157b39d4b2b)
(b 147
(k 0x47cbe6690249bc48d25aa4a8e6296e9b94d5254740b94b981bd035f12e564d89d9b8378bf1526d738fb6c5ce6e1072d8a96e92a3ea5)
(k 0x25a72c549306dd2c9b3792ea39069b9d20ac8330c633a54a1029d5251313a96a06db2dc1f4838aa9295a950a44c42a5b15524e551cf1236cd5095d103a5dcd474dc37caca13a5274d)))))
(b 89
(b 203
(b 91
(k 0x9695cc18ae3ecad2552ce920c7897703176a2ab285cd442e0731)
(b 112
(k 0x4ac4aca674a069895d4b1ccc3)
(k 0x2630348c41a6230c834c4de30d31259620b31c656928ac44d0b4b6565740ca0a9281a0c2bb418bcc502db10b45d5d5152d9589792885a1606c707795e4a8188145e62cd)))
(b 179
(b 112
(k 0x8fd4d4b60c8d59d253a497)
(k 0x12e629192d20d4d5b44b1498b8b75d1c460d0699ae65759d02056a062f5f54ca13db6c52696b994298a2e91a7c45eda928c1d264650b1c41ae60df51afaf659a3e74aa693))
(k 0x2631f4d5833a4b1a9aa4a4aa98b1c7d335d8a9c7c9709b408973324e62b1246a9ae6b3bbc13577dcc838dace94a66bba46929774b)))
(b 84
(b 180
(b 203
(k 0x509dca7262339ce95a3428502cd2c4244814d84d98d2e53aecc8a2aa4a56589154dd06a50de1bd424892a5886f15d374bb1c26ee7338de918a52ed2e216c72dc63244812ecbe93)
(b 195
(k 0x2e6975dd4d1de5d99a28e73b9907374941271bcbb1a92a6eaa8fab68c2ada975ccbbb2892d36df1508351ddec6a9a99adf2b)
(b 179
(k 0x1275f54d4d5ad495bca4abea9a72a2adaaaabad5ade9bc5431d53d5b26b5a3e99adf59)
(k 0x973a5174c45de6e98ccd1f0bb9ba3e988b11bd975bc98d1ca4ab31f398a2d35591cb3145d076b11b2862a189b5cdd539485af571558d5365d6149531b2a2e36d235652f5ce3e137b9e468eef))))
(b 173
(k 0x28e91a5f1746d294c43bdff391598ba72b351451e2e99a62e326ac3a469b96217cef27d5b2c52763)
(b 166
(k 0x2946f24a0c0a59bd16b695af69cc2c1074546ed6928b6a4ab3ab2a4b1e56e3)
(b 110
(k 0x117031a46b639962cd29c6f0a6d2e5292a929c8a4cd52945e16a5029a452e3b8e6c7)
(b 108
k0
(b 194
(k 0x106c74d4e7334e524ca50e749a966698e8b9870b1de14f2b24cb1489d2272ef4acb13a56d8584bcacb171a044ae2ead84fac5314ae6616c83a5a4e37837dadc618f6b49d5b2b74b3361673)
(k 0xc2ae69ac6d03564374c481a3698b8c4d53151d5b40ecab6aaa93a569ba2f0b)))))))
(b 114
(b 112
(k 0xa1204b13fc495fea8c7c2a27395962b19fea2c4c8aa5626c7d1ed624f89b2548d08d63a7ce72d)
(b 97
(k 0x22a732c44cce7312051f18f4b56b5cd1f95c8c8a8524b681959624d8de58e3eef)
(k 0x2627337a6c573bc9730d2b2c44ea5a5cc29d222d92f2b26c8d30e465887fa75dedb040a9ca99192a4b9621e3491c685c4d1f083378f658cb542c7)))
(b 91
(k 0x14978c2d350f19592259b9c96a629ca0640a6a3c4912052d25e16e50e38f8b6898912065abb)
(b 112
(k 0x97316567b29cb126c770e51ed224491a4e44b6d658abb4952d0273)
(b 100
(k 0x831ec23164525d295a8b171dc4ae16ef08385a2ea0a7204937a0c971ee5aa1)
(k 0x204a1095c8e5a12d98cacef47cd52c4f620685bc4b310698a2e3b9432d40b6c3b92e418f64695b52e82142831ccf13bcff57502cd))))))))
(b 107
(b 104
(b 166
(k 0x1459ba668ea5b774ac9312b96a3ed749416f95db692a0a5b171418b9fe96850a17374957ba28d74b6675b125529feaa8ff8fa3b3f)
(b 180
(k 0x4fd3136d173bcd724ca504948ab25f9b6b29429caec2159a9292ec7)
(b 173
(k 0x293452fcff624a52841c77740d7652ce4db50429692a08c4a94b36d840aeccd31eb317)
(k 0x14166cd456e064ea82a28853c4bb98a6f6545c3362e7294aa1a7292b14ff09ac0d2a98a4a8b85dc5d314ceda10172c2d2545eba1353091ed72149128cc54954a2630b56de2125408e6bb505ff49))))
(b 118
(b 84
(b 194
(k 0x899ec4713cc25b99b3720c9f25c8f0ca4f90623a9147a662b31d4ccef4b92cb9b8245d3f56d1fb1a567492e60e662ddde5f12589a6640a3e4b96ee3266d4a4a8f96ead84891d3356d9a819d273)
(k 0x94a272b46c89a36a69953919a2de96ec53926745145add8d3f89cdc94a9a5dab278a2f0314d5fa528e8a2ca5139fa7325))
(b 114
(k 0x1af135b52b454fc32d74ef1d277a3692a06f112ea2a660da415099681d3456e264ba4b2d)
(k 0xa5a49226547cc52a51d25c124978b92725099c5d22a69265d92e78c0ca4a2e3c8a494b174882fa4d5227261aeca135d2e77892c5d5b285033bd8a99)))
(b 125
(k 0x44c9691f4950325d3140a5ebb2844f99aa991a0c6930e38fa046535cbf1cd2d1e576204bb72a144993a2ed171ce9256d8a2a6bb24c9792672c5e3e0f14baed3f45e2699)
(b 181
(b 89
(k 0x2b79b57c835cd1d3a533058d771fcd84bb9abe292bb999068ec0c245762194677a3a9b)
(k 0x5fbfca94cc56d7f2d2e64fa74cb043a8d765f9325293eb7129214e31fd49033e15febd9de4fa92a35d9ae6594918d535fc7c10f178fabe7197ec5))
(b 97
(k 0x733bc39a7ebda2eb18bf77c7c81a3e95a5ccb08fa149625abb4c6a65b84c90acd409275903966333a4a26a9a569290767)
(k 0x28cbf2156524cb2906479d2ada66106cd5bd5b3a5330ef8ba66bba498a45c8139c215fe77a2ea0932a6b349329249aa6b2a7296aeeb291))))))
(b 117
(b 99
(b 167
(k 0xa69bd1f2f6c18a5378b68f9cc5da56a69869fa622863f45272a694298aa427f1f16d76ff153438b9b6c7321ca9a7eafa94de2829496c6f497064e52f3c5515353fb7858f12db4be3eef)
(k 0x5ce06cbade3fca912d453bcde4d8ff26cef8fcbc294bb4fc9335d3181a2e8fa5608f677789cd65674ad477fa447890250a5673839a047b4aca123c3fe5650a1c9b5d88ba56733bd4aad))
(b 91
(b 94
(b 167
(k 0x2b63ca4ea7075bd9feb72cc5162698a9a929fe58d6f52d539caec56cdea6ade5ec8e8f8ada52a146e8aa5)
(k 0x1395da4aa4a372f564a4a3e3b8a68d891cae4a328b9aa54556ccb81b1c1d54e5d8a3a9d5b7892a25552d5))
(k 0xae9763a9cf2f0e754840d6ca14c576d5206cb8a2caeb68f90347d52c7))
(k 0x2b447473638c68f3fc52895ab51521c2b4a543c7ddea39ed5b0ff5f922132b5b54e697a2a298bb18c7360d47a582a4670332e3a22a992b4bb2954725e56c7dde9b)))
(b 121
(b 99
(k 0x295072d47c988aca451577942c308f4899e8986547c8f246a623f1544d4a50833d1e4da447540aec103174fec26b9de9888fa1d415093f54d8329498c7d4352d1ead)
(b 83
(k 0x2055b2954b47932b312d5290289852c4c815093e08192d6d3f4ccef52d1ead)
(k 0xad23ce944cc313e59d5b478f62271d3bd5a7352c631ac1cc85234714894a4ca2a1652ec754b2641cd22a5a2a52a1576282d52948f2844951ea4a2696840cb682a98d752c755a9b)))
(b 125
(b 91
(b 112
(k 0x1597fa45451b4e323c1b55d1a9c6a91e45ba2648878ce53294942970915ba3e9c85b1394badc8138ea63c91e85)
(k 0x44c22e8514d89a2eaea6552789421e30b495174b44b52e78c4d5ac710b32d3a489fe2652e719ae3c8e339c9716d394d46342952b7))
(b 95
(k 0x1b6b35ad1d44ce72a45ee2ea2a5a5252da58adc4ce54fd2d52c8523ce62155545d134dd254b63abb32c83)
(k 0x4c98c8f3a4ad29c5f9c65495a2b6bb31d3f5ed1d539333a45351763a832b47d774fd4b4f9ca731320a98b93b4963a6240a5a50847a7d6665a2631d3f36d5b4c57e83)))
k0))))),
(b 112
(b 90
(b 89
(k 0xa2633340ba0f2d8a6398beb90ba318b69c956378e42e8b60369716cc61f93412e630fd621b9ea75)
(b 77
(k 0x25e967498c932653b0c65b0b6429d23a9fe84a047f8c2a39ea3990ab706f4b830d2521c69fe3a959146c22ba752154d3fcb6243594a54d2654125e96f7)
(b 65
(k 0x90d2cf52c5473a50923a589ea30e974915b454de58cec98a769ba9295932a095b25d62949291bc750845126541a5bdc2ba7530a422da5ac090ab7)
(b 73
(k 0x1cd424d8fa4088cb706a13b7fae4f73e8c25b8b20e62cadc7d618a4b0cab3dd2a2f)
(k 0x26c3b09b1d98cab12b4088199e1da04fa2c9425b026a6c762d8a13fc7d30c594b4952945e7305e268b2298fab293607558d244b8e69b164531f5ee0f24d1d45326d6e67)))))
(b 111
(b 82
(b 75
(k 0x1f4670b7d2d3b559dcb1)
(b 135
(k 0xbc6708c972c43b0fc3714b55a868aa1277)
(b 80
(k 0x4e461078f672a5c8f14c4a4c22e74b56cb67719e8899c02f2d83c2b24886548622a8a6879bc4ec760de35a18a652e2a25b4b4ed35ada1e37)
(k 0x95cdcb1538ce410ec2316c530dc4ee6ea59dcada3c0b2ab424eea5))))
(k 0x15b17e528f1f4ab028a2677428f63c94e958ce378ea588e64683c94d0347b6c428124b637c4cfa3c8379f4954791acf0771d89ba5c2e85a1d8aa879dcfa6d8249dc9524c791ecbe1dd433991ea1))
(b 76
(b 130
(k 0x58a5c8f17c5b097445021627939a422fd24456e62730774a8a92a424bd6247a5713)
(b 98
(k 0x97c5d39174898c288a8b0f0da30a8a89a2f4911e5ba267ba9321)
(k 0x484fe8f104850ee3f89ba1517516b258936610971ce6a8b82074ba6cd50a7f82139130a9b6f51d6526b039ca6223cb72c4478ee748a637a6c2c52e734ae9281)))
(b 69
(k 0x32a3c7d0f7909363e830e2b494e4e6994b424ca24c873294a91bc79308fab715b89a428a91adb0c23291e4ba22a587d5bb3c19e61978e6bd92e549feaca128a85260e61719614acb11f48f3de9681)
(b 62
(b 174
(k 0x4550b290ff30cc299234951e40be931e56ecf11561a6e4a99ea112d8a91eb0a86b9a6e29b1589a06db)
(b 167
(k 0x83a767fce5654954133d292045ce9aa8a5e95a7693ab692aaa9f8b9d45ff130fe7f8e62f9420e6a11f52f2d)
(k 0x81a6e679a2ad9527f1ec185b67190f7f8b6748ab3a622772069bab67f8b6888c27497c1373b9cd022df374ed833a4792a5039caf22724943d42277254c44b5d29dcdd4340db707)))
(k 0x1b63ca5c8d124512dc9a8e956e1e5389216e9da935140e728110f89a5a9da421cd214b53b2a6b6102e956e92a1))))))
(b 110
(b 76
(b 196
(b 94
(k 0x24449a62c4a369ca1261134a10be3ba145b2cab7a2ebca8695942add14244fa33a568bc4424e36aa9eeb6a2e95a92adbfc48ab23ba92b6a2e18d4321)
(k 0x1dc854e549091988856651719cb316c5924eb2c08da509ef072223b8fe48935308e6368258fe1f01c3f0dc9b9dca716c6f429fe8128aa4a4245c6d204f7514c29a91518d394ad1d4d50b13))
(b 168
(k 0xaaae5ce89a8b79181a1a62aaa8b0b1759aa26a29fe90d241952b5c8e6428f74c52b4d54930a0759)
(b 182
(k 0xb7a655b524bda8ae748559111486db0751c44502acafaaea3735)
(k 0x29313515212aa92a8aa49fe908a2c4d49508a4ab307514a4a42a2c4c5ee16b3cd50b5b46c9ba4a5664289a928d91346dff3f115496727fa7689a168d895d6513a28aed0d3b5152b56e6b09))))
(b 94
(b 156
(k 0x11b4e4adaca84ca43dd2b94893656361f56d4ae734d)
(b 84
(k 0x12129a59284211dc23a962f9624ea6a53b5429cde2d89a91)
(k 0x136ba61d35394d4a522e32a2a4994a7302acc2d5294ee498de3f93e3e8db452cc45d660ce7745d2b3569a52c44123095b51740c491b69a0678ad35869ac84a1)))
(b 100
(k 0x222811d29f2e44ad0727d153389f3f8c647c2427ce63f88a8e6a599cb92f88e9306530a2aa2830aac81145175ca22770ab8a88aaac8f2c8be0b230aad7285)
(b 82
(b 84
(k 0x5c9bc614e4d551ce724c7f1173088e6a9c649aaca70b2538fe25837ca46529d733522aa6ab29787729d7313)
(k 0x8b8da173074a5110848cc5b5c83b8deb930cd6ba650aa538ce378ef2d2843f926147338df0924c84ab67745d7250acc4e52683a128ba52ff))
(b 142
(k 0x2ba6530c2233144942488394547f42aac56d355165a549661645f11d0a93)
(b 136
(k 0x1234745c5b44c244be4fafaa4a722cd213566a89a4ca1)
(k 0x38a5a2aa4cab5f42e556850a9216164fa26388c2508499130b184912840ee233091237926238fe855592d3fd174c4b3159329fe93284a307)))))))
(b 111
(b 203
(b 98
(k 0xd54ba043f23c1b8c63a80bc5b6ac546dcdc7555922499dc22aab1b8fa9ba266f0ba408de72a262891a478ea9b9cc4ed153a8e6a3a5a949b66691e5f)
(b 84
(k 0x25c5491a6d8ea48902678b68f18ca510207f3752a2e3e8e61cc371f452cdd56329dc479869b8fa4e8ca1528f399bc3891259a9a5491e328c26792a5f)
(b 91
(k 0x9b9dc8f0ab3b91e7314c3393a3bb54528ca3e92a5999e5f)
(k 0x3ea04cf2749105f528e6478de12e37cac8f1cd0255c5c25a815ccce3191e25956528e6102a933cde2fc24224e7618ea488a8a96b34b45533c9524517408be1225f0ca41956371ef371f54a77))))
(b 168
(b 179
(k 0x122e7284cf0e74eb6c4ba944dd3aa49ee750b9d6511b6abeb0a4a60e6e1d69281)
(k 0x4c41dd56a491e7b92f4320cb120692a1250aaa113dc8f658a845f30d7b3de6e07183aad4739d3556577a195940c775e47136ca133cb78de2fa6a53a8f3712e3a90250b069ad26e73b))
(b 161
(k 0x13554d6f45451e268a8de9aa529299f2b2ac4d6a2d58d55595135535a39633b)
(b 182
(k 0xa3a745cf37532ac1bc7755c54f7135b29ee10a814b86528556a3d0d2d15196a8e9a91e7ba532b07755a6a818b67292e6d83eb357d244ab455590b642abadb22335b7a8f3b)
(b 196
(b 98
(k 0x1534ed434ac4ee26a5a8e95a5252d57370ba838ea469ca6d9374eede948bf15)
(k 0x1f48f17c9107d4e99e43c08ee641a86b0a92b333ca5aca2377b126a29d408811d4a551d22770ab195522ca263a8c29599e1c6772c4a71bc8f4ad0226e590595593a7d17cd523c4bcadb685))
(k 0x55d0cb112d4b9573712d0bcde5392f15))))))
(b 116
(b 98
(k 0x41cdb1bc4dcbe399aa3fa348f0289fc8fa48a597dee9b9d4aa88aa0c2f1d4f7164e6990631cc991bcb2468289cd06478ea454214a22e93294861318923a9ddaaab)
(b 84
(b 130
(k 0x1314dd0f275171cc8f0894c62a8ba569bcb427c83398de13e7141c5d558f63d4eb49)
(k 0x2344b522334aba49ee389444951ea4912754a43a86d42cf7485294e5223c952e5149859494e4a2988ea292f7224c2234ab1d4e2e7091a6ab20bf2945dee7a93a122f7106489cc75354ab2769299))
(b 77
(b 94
(k 0x2b2612444ee2a41aca489ccf552ca68921ba96398c65994aab0c28ba4294a96276748e62f488928dbdc21ed530a227fa420e630decff4881bcc54539db69d)
(k 0x13b4fc1f5563a8f62f8e65654a891e4319ca378a283832bdc61124ea94a440f7494c52118c6f4ea5a47830a249d20c7d164a5558eadb))
(b 161
(k 0x9146a434741ca50794691e22a735293b5906148a8a750e754a421faac196764a5217b84fd653a99)
(k 0xa520eacd252d274713dcab4a44855913531488e2948a6b547504da68eb591c692992b64eae696a765591edb)))))
(b 108
(b 103
(k 0x8a91d9a4f9f4831dc4492e25cff36c9d3b952d5)
(k 0x33c4d59e8d9ca838ea73cec3a9424c9aa4ba527fbdc264ff6a94a9d0a12a59a7f90a25f11215156781dcc633ab6974ec9d20ca73fd3f424318ee852a5aa81))
(b 121
(k 0x2233b56c7fa1e3a95220c3f2454a03a96cbf3b50d33170994fa9a5492207db2a64a99884de76a1a64a58b830a6481246b68510a46856e765f3a902a1)
(k 0x850852f8ce308fea516c951023394e99015b838ed2ef729c813a932a1)))))))⟩,
⟨(b 146
(b 105
(b 73
(b 179
(k 0x2a76f2b8ff4f1ad0929c490c9624863fa5e3594ef92ac9b)
(k 0x25f1b0916492a88a6e97c850b17a90a5297831a9e6e4692b0509ab27227cab64bd533269e84c749ba7ebbaa627e5754dbb9884c6a69fd965e8e9f315))
(b 181
(b 92
(k 0x18647491578da424290f4d030bf533aecd40d3491df1e9bcf43226b8fa9e5894e849369ba2b45)
(k 0x13d27c591e4971f4ad184871a48a8f656cad194853493e55a4436a62858791853148529a2a6a7fa34309624f9368894e3586b3fd451848d36898c1d4d46cff4d4ee99))
(b 199
(k 0x4fa349b1623b8f64fa64ab1a428b2355a5412ab191a562c48326cbd218ee136b121c9927cae12b1f4acd608d5ec7d2b3f891d6d1f53e3a4b)
(k 0x2533f0bd9ec7c3b91b3726e9fc54444da568790da91564ab2b68a7f967231660ee6d1fd32418651b522618c6cc5351fd2142d1b33))))
(b 101
(b 188
(b 119
(k 0x37a1489204871745c4da1bc63348ea908ba55a44b3)
(b 84
(k 0x43af46f2ee5eac28f90e58cbcb313f63d86588de559670d)
(k 0x5e91259c8c4fe66b1a76ad931244814dd2f3e60a0bd36a64959196677048af55b1bc8b206624aa564746f4bd650915ea569bc367e0774caf48b224812564669)))
(k 0x4c9b4c51f4812254d2cc1cd32c910a2364ab0cd2378b226275214611648d9b53259913691058d90d4cd370773fa8f051bcbd98a3a0c129ccd678485ebe537424b39184ed8a914a533444892cd9263))
(b 113
(b 104
(k 0x3fd4c25f4582a662349735854e8b053f917314744a4a686a3a9fa2b09145488f6588c6448da1e4894f91723)
(k 0x79079988c2246573686942a647f10a2667fcc5114a532b309face469991a86842a446d619129f))
(b 97
(k 0x7f2cacc0fd909dcff3f0794d8ee5583ca6c774dd1f598731dc571fc854cc408af1558cc48930c1e55a5594d565653dd3d599224a91261c8c1fe66558949c56648987090da55986c9)
(b 107
(k 0x8113b47592568754a9560da992b52e3b9366f08d3490a7f22a4a98af9)
(k 0x87245920913d92f0947c9b3f5371bc8b56b144a9151214491d55d4548b252f1fc448e62f8fe55c6348a8a4bc258a45a4642aacf9))))))
(b 156
(b 182
(b 154
(k 0xfea58ea8a956b707553acc9f09f1a43d6296e2c8aa4696611abd27cf2ad)
(k 0x1214752f454548fe4fd4c485524f95a8a88a97c7f2b48b27ea69192329d51474b31fe5f1b05e9167f568b49d53e4392e54856a0a9193448eb26315982da54e81))
(b 170
(b 181
(k 0x7b4ed6329d652ad7b52c535f72b0a9ac8d657a9b152b25645b2c48152c874aca953c8c22b6553d5e4fa469b8ff53)
(k 0x17f4f94f6515a57a9a5e94e4f992b4a472b48458d15b2aa67da3a9084550ea92b48d2648b359020b3486b3652044da7c8fab54f3b0a94fab2848a9538fe5690337))
(k 0x3fd6d2b1534cb251d5a42a7495a6767ba121f7555255399848d45b4c7c206a3152a65e25e54b6c81040a9e768aa9a3fd266f170224a2a93de9229ca94ad091fdb721)))
(b 116
(b 181
(b 97
(b 90
(k 0x28b1529d2b254c1088c557a5396cfd1fc5657a7b14a3da56a99f68ba6645e2a5322eb0a46429f63da969b)
(k 0x9b8da950fe99124fb2241c67e1fb653fa62248da7ca14a503296c6d4186d21cee5390a4483d9b48921536a9))
(b 105
(b 90
(k 0xaeb229a34951fc5b1ac3f06b1c4961f8d254a941064b918d64de0a7e8bad362a87095d3d363b97a8aa6e6f077909f6858d23f8da7b)
(b 92
(k 0x1e431111c2ac2aea6278aaaaca9a8da2e5112445636ac9c52915dc8a16b4a0e9e8d2c4a0690891a1d153046f2ae923159153e5261)
(k 0x711e48e94e7c8b28542c7d31414662858a2b154d4c5212c87da169ba533d4c54536a3420c8537885a6c6d214f6388a9c7d2b3e442eb641c8d051638da7e94c550ea9)))
(b 113
(k 0x2ca641b4d210ab291294429363f92e368c2b1)
(b 101
(k 0x11d58c84ccc534acada123bc8c1fe569fa6d0510e829224b8fe348de1b4911fd36588c51fd5737)
(k 0x9534ac4de4d8fec521491424b72947703dc246f2acee8b83d8de77549f6628fe1378a9366f1d4fb5894a97)))))
(b 196
(b 154
(k 0xf53d074594cc4287a27d334748548cc517)
(b 90
(b 100
(k 0xc6aa49512a4f8e232d1428b898aab2a5cc5334f408764a7cca5392b211a4bd)
(k 0x54c6db11a47f3f5334f4626629b8fe958a9255458da3b5356426e87c4a562ae9dc55534f53f4acfd8da3a277894acfd2567ed66426f03fcc4955384fdbd530d))
(b 170
(k 0x26449184850af264c2428625b8e21a54b45153428e2242af24258a7a5594e6f3094a950c2388ba528f9594a5ada1a0e29f18a8ec5495be485484dea9)
(k 0x24299a5618a469ba7b491c54507137829cafbba55652650d309124849516c3fd65315150a5288a9850d10e069744d1c5650e2a52155329))))
(b 161
(k 0x2635d5a4fb5548aca53304fa95554893b4cd3f94c1d0b0a94c555c4aeeb4c5c2b290d8d8791a769fa6299a9613f3b485650918db13155dcde1599091527e3691123acc2d291fd4b45)
(b 171
(k 0x2db294c51b55424636fb16d4a6568faaa2a72ba4a2b07434a4a5286a63171128a9365394f25c5f3e4a71fc695297a12eac9bc7f2f42a63688a1646a42afa985ec6e1b3d)
(b 154
(k 0x1b53111f4ceb2b68852451527e633d)
(b 178
(k 0x4fd7506d8a89a6f1fd0d0b6a5)
(k 0x9baee37a1a9ea6252d249b9312dcaf8a94e3f5074553d525231a54a86a44710a959559aea76be94a165a9c54fd0512548b489f234a968aaa84ecdf6522b311235b3e569435174fe7b1b)))))))
(b 161
(b 101
(b 100
(k 0x25c8526a0495244245024f99290d344ce6aa28b65599289)
(b 67
(k 0x1194756343521122c914b9aa6286a9a08d488db65a29f72314b25a52409928597b3250db49f733)
(k 0x46c20552c929690b2a9aab285c8d331324291a4f835a64b7324691bc6296e64a049a5585b9fcab314c92ccea4a9354a5212acc944da491)))
(b 86
(k 0x25256a044be42b4a8aab0912ad92973ec772944096652a424892ebd1174084d5924b489b605b5492cc11fcc5949f69f)
(k 0x2957a57ac67b3f52b27c204ad4b90a4694a4884c9dd5e4a9664fccc2b58a3b93e52aac264485fa4c9665691a7daac7f25d8a12956cecab1dcdb234913ecc94f96e75)))
(b 171
(b 101
(b 188
(k 0x192db2250b4a43492242912a5105a79f291cbc53e629fa460de911d59244c3422c9b8b84b3049b42a46448a512d9281)
(b 100
(k 0x2064d14926bdd1b22422cd26492244cd452636909364497a7b848d24bd9888b206074d)
(b 67
(k 0x4c6ce8b4cc56e3323414af262fb)
(b 56
(k 0x2472f234fb22c525328c95e3f9164b15ac110a9188b48c96829928104b9584d5f2a964a626f)
(k 0x234c2af14948a42c942d1b3ec1d66a48cc481842a648d0c97ca046f2f4c2484814486126469084c9192814ac6f3a9f769)))))
(k 0x22a6f4d4c122e06f48aac9b649f256a46c5294fb1175690a48a424b936bd))
(b 175
(k 0xaed24a4d34b31b5590f94dec244d1410a813a8424486d3e4c52f45b20d2b30da445d0285a428da62ac90b2a4819a8106c58da64b34c69a4d13e40a94ada7e8883aa0461b4a66a28a2bed133d)
(k 0xcf3758d3b4fc5e9823a95a4454f4d8c5215572b15e5a55b42cfb8fa7f330ad225f695a8a9ba0e9fa9a908137123ad957b5366305))))))),
⟨(b 181
(b 99
(b 111
(k 0x7d2da3cc52f49338d37152528e3499028b8b6509bc30adb4df46c9b562ed157eb360aa7d36c5d16d3718465b9842b6c932ec61285374c69677)
(b 112
(k 0x8fa1c1dc6f73525371691b94aa3ab2a49220c34545ca943e2c0ef731b9220b3451950e31a937b07f528ca9b81854ab4e2d0e489c74b0409dc7d30cb23a942077b9dbc752b4c2a4922fd)
(k 0x132a135c13edb42a2e508a14c517439ae528b9b8d8b21c5cdc643dec36e9a92a929bd2ceec306f9e840a96771b865654a54f50e13261204a9245fac5091bda6ea59fabd)))
(b 155
(b 112
(b 89
(k 0x8124702abad34d123494d52d4e448d6545)
(k 0x214b3244214c648972549ae5998b670b6309521c75936d395250a56922530bf3f902489c63e9260ee3f80d0a56cfc4097e5c9520a1c0a933356573718999fd227b))
(b 130
(k 0x59d35725330d23284c529a5e9865998b672fc859666197e8f05b478fa3098a3b942499164895a6a966215873f)
(b 100
(k 0x5167e9917a7b2148f)
(k 0x2b6c0ae442afcc50accfd7e49813d4254afcb924e82a698a8d35c62899a8b6723dae7f952598adb15495156f4ccb795299e067e2b33f9a9576055951424d7b6a93648a8ac54ce9a99))))
(b 107
(b 219
(k 0x3144f38c9f0dc5e98a9b0915d9324590249b54309021c6bf22ca9316d29e8d72154a870bf244695d9868f)
(b 203
(k 0x5da1c20d7a1b829afca54398a4dd9c3f9373f4644897e244bf429fe2792630986549168f)
(k 0x3db1727674fc8f0fe59c9b4648f219c7ab16962ca617e372f4873d9268c83f8de7e24abb47d8c71a7eaf83726ce3356eea2ac60bbbba6f1733)))
(b 79
k0
(b 195
(b 89
(k 0x54966bb30c99184831fc91131408c6349323f89e1a48141afc195312ec91298d265d06b9)
(b 189
(k 0x991970fc535f98a5d9262e6832ccc54cda4a5)
(b 169
(k 0x30ca113e29aeca935cc524c24d8aa510656c833b93eb9)
(k 0x56c38d0a3b8b65487713d6621c7762da413ae13b93eb90852655b31ae65d90e488860b33b8dcd7314719524c97a4e97e1339762da40e1c0d6cee4f8deb929deca5))))
(b 203
(k 0x1f4bb294bd23c1851e5edc637ae6afa329bae40dd37618fe6b91e0dc8f1b44f2057e5981a523478ee71995728311e266bf2f437af972185339190b9b98a63)
(k 0x5dd8d57c7a326284095242922bb2b4991aa4d94a48b1411f8b35616598ad71ae6f693)))))))
(b 100
(b 169
(b 111
(k 0x284ad15c7113c3789e8325c7b12341846ad86f1ec835066ea5942ef24ca31731bace2d74d9ba664dc3748eb60dc551844f28e9677)
(k 0x177394dc2c68a4b9de4283095d475dab4c30619cd2dadac69ca6e1873751906141b9b14bb284c377c543bd15244ad6290628c832a5156190a2b48f30c854e5774b))
(b 189
(k 0x1068b2a4ef1153ba8c3ba2a5694647942bb2c49103bbf55a3d946a58919bd5f2b4a38ab1420e6677aeeb695aa2a1651891bbe2acd)
(b 99
(k 0x77d1d7283ad68ac7c46e9a20d7330d15778309dc7d5dcdcfd)
(k 0x66bbc56ccc873f51751c0b98b9df6799a8e8a83bcdeb92c4bd454d79b825ca98ab0cbd2b4456bea3b14859deb1ad641aaeb9a3e9bae6467b122a5a465d986838adc1e3e8f))))
(b 91
(b 111
(k 0x17b0dec7a8ea887e195571f51f235bca305362dc66aadeb9aaea39471f08f57d4791841a3c6f1de96399ab190b99dc915190a278ae5e9ab37)
(k 0x12348deca32cc8fa4607d91c554b3567e4893f18e327ea4a01f9667f154654751b148f0a38f91ea5a3225c751023a942a30f62a10ea3224d72855a12e852a48f6a84dcc69fa1522bb))
(b 190
(b 189
(b 114
(k 0x59d5a691d4d716cef2443be3e91906ad9fb590ef47ad27ed2c24b693fe96495fa518418dc6f264a7655df15)
(k 0xeafd2c444c6958ad6a59de5195b3bd4b47b348a95a58a265188aacead52dfa3db1411551b6d0b1b80f53238c55334ded2385fa22cb328d1ec3))
(b 169
(k 0x4dd335ecd520cb92ce17f152b6f6b1ade998b1c8d5f4dc635cd6c48846aa2bfac8a8afe2a628815cbbc2658a5f8bf264d731ae6132ef334c335d1e32f233bd734b)
(b 209
(k 0x55d72adafeb2a4b3145d471ae4e94248972599865f9df33)
(k 0x11748d5b57cb13bc2e5df1f1ec2fc991eeae99a2e9aa8e5cc531ec48a96179779ed518a91ec1d5e46929152c55b1cd232e56b354e351d338fded3704546eef2853d2e66ebdadeafa96a3))))
(b 82
(b 208
(b 189
(k 0xb3214733bca935cc528cfd10a598fe6b87f23d2254aec8a9227e91e9884950a691cd5a898733bcfd2c53e3bd06bf)
(b 183
(k 0x1ecad60c3baf647ae4bd2fd4b0bf2e69641b0656c642e5767792259a36989af67)
(b 185
(k 0x11556c5305ca3685a5aa3193f4832c4ad035d9b5758ed654557779ec1d5765e9069e83eaecef4c572a3)
(k 0x2fe9b3105ccb5313568e2ed25a5c651b0efa3ab6a8a7aa4c7cfd1855854d06e2991f3156eaea487b5ee8e9e883465474f69723))))
(b 217
(b 166
(k 0xbf27ca32c4cd2f53d3143494639ab425d76d5)
(b 196
(k 0x28d3f525392731945d1b51d3d3029ea2b371ab33)
(k 0x1474e52523d5128c32b495da6252e4628e8e7eb6d3d15a6296251a32e714b4dd7e98a726a98a2933f4c55118c8f91a7af1146a5a329ca6e5889fc7d19789fa15a371d4d528c6a98c9125afd23d7759)))
(b 226
(b 189
(k 0x315072456b27c833548f0aca7e3e9babe8cac456a9a78a0e23d7662bbcaca6a91a8e4fa66fd)
(b 185
(k 0x2aeef5ad1f4cd7351c455de899727ea676756c56d72569aa58c641c6235ca0e4497a419ae5095aa3)
(b 183
(k 0x17b60c8f29aa3a32d52b6b5a32a3abe989df67)
(k 0x3bd5b4b45cd72969de13541dceb6ae9af191dea4ad68a972ad8ad5ccb9a3a0e6ac7cfd0ef526beada9a1e2ef0e75b4b4fd0b34f89d1855a1ec8f20d726bcd6ae172fd5ee8f23))))
(b 189
(k 0x22b2357c8aa6e99d350b0bfb09635cd07b4aa285cd531058c7d32aea2e41a6359)
(k 0x20f8f4b48f52c17283298e66290e669d21b841afcb947cd45ca96bfccd6f45408f58d5e6b1f28d67292898abbbcfd4ccf61735944d4d52d4737)))))
(b 73
(b 189
(k 0x4195a399221cd4648ddecd2a441ddea58997e9aac50e683946778a4d35327e8fa10ab328c9f41db6c322a4954b4dd355651f788ea5196b56d7b16c8f28db620e26bf)
(b 169
(k 0x5c8e68ba26a69466baef6b2a24ca8e9bbbc18759c498a4895a1cc915cd6c3c5655f98a479734b)
(k 0x41dde4785cacb45534a8cf5074d6f6a58a5d951368e8f2314551c6328cefbd91e9eb371f0c3779727e8c33bcd72ccad2fcb9226a6a96a151ab737)))
(b 208
(b 98
(k 0x28ca9334c544c2a67a36e6251a16a8a5ab907d5c95211e9b48a26bb)
(k 0x5da26acaa50b2242e55a449465492313f4c4b236b0cbd428fd52d1528cad5db6c5990a778853be62a69ae1257e91f3f167c4ccd374c57691))
(k 0x1374653f3f5332466698647bc42f5fa519aa355868c98adb1398a8ea569aa34b121478908428ee263123a5a3cfd488852b48f355473f5b6224a908f96a6e914e6b2bb09caa57662a7a999ab13)))))))),
(b 121
(b 82
(b 104
(b 99
(k 0x283312a439952ef2f51f28e8fa7f17)
(b 107
(k 0x26b1754d37465313bc216b69897aa0a2f1d09bd263a59aae89a5b3311f5091e428ce475064f53550666778e73f)
(k 0x11d1ccef23c59c7b2d91ea5a624ddde39ae44ea8254a2e7e8e90a9508b642c76261bc9f8f6e93991a9b21cbd03da09964e97a33889a848f143233bd7283)))
(b 111
(k 0x20e469d28426a5b0dcb11cc494e8772c4a15991948a142f4c55486f20c5b45d234e84cdfb1342d428f9ec54a9641850bf6668fa3c4c66e8c9de8ba3ea3)
(b 107
(k 0x15356cfd2b6b395b9ea6a89aa64f9ab1d55cbd05ebbd226aab61dea341cdcb49228bab233759355419fab650c7ca0aae8989bd9d3f54d5f9e84cd24cb2cca926ca144dab33)
(k 0x9b28c19d1d27c5345a967e8c60ce99419154dd1f51af4a1132778999ae77a3ca119c9d1c5064dd1f21d46b3))))
(b 190
(b 99
(k 0x8abbd3f52cd71cd1744cfd2de9ead6a9ae68c9739fa2aa5c74099b9bbcb94ecdc4f62ea29ae4b9731f)
(b 104
(k 0x971fa47a66142972a49d2668f3163a9b24629ae46da628c848ba52d91a16b38916b847c767e732269f93a9e834b3ca147a0c4c9228ca3a85a2e6d899d9c99cfd42b1)
(b 94
(k 0x8f22c738e9fa77aa4479168facca10d712ce65998a13347d251f4893ab1)
(k 0x54a34a103ba453a50a5a5e86ba756262862c74b13bd527b2cc2b7194e94277a3e5898656d3f4cd1f13f788ba34c75521bc7541ca133d668f))))
(b 199
(b 166
(k 0x549431d5697a9b11d35d5aa32e4429ae4c942b1)
(b 173
(k 0xad054b6c919fa92b118ca10cf2867e6b97a54a8cb9)
(k 0x12e92a722c666a5c653f0a956946469329a9671d048d266299a3a9a8b92c4a3739321429fbc4e7494fd4dcde9d55c2449977942739627ea6a146ef2c49b8eb1436d4658ab656a6a6b9df2d)))
(b 208
(b 64
(b 102
(k 0x21dde50b14e736c1355a429fea69867323ea5a6615aa7a96f18ea3c568e69f94713)
(k 0x244cf2f4c3224c535c25db6449ae5190748d594f52d35d22ad077a3e0e738a362a6689896d6d233bd4b47d72a1))
(b 73
(k 0x284f647ae423d165ca96a92f49b0b5d16469b8509ec8f8ea961ec833be7ead0569ccef549ae23aef4b54747cd74888acfd5f52d314dd42a3)
(k 0x146ef2148908f488d2b32f4d733c34a1625d314fdb621d225eab420e853c4a27788a8999e1468ea7db64742c50a7352c4fd3358a968f3bcd2a9)))
(b 107
k0
(b 73
(k 0x48e9ea3839a6e7e9b9dead2ccada2aa3a3eb92b28aa8e1e29d9b856cfd478fa26a327e3d9de1531d1cd1622696a8f1d52c23d526b922732f5362b289c754b57d470e689cdc27ea983a8eacc7d4777)
(k 0x48d1ead44cc3284b32f4227378e8e68b07b2f55212f1d18a89aa49104fcc359478f67356a6c1ce0eac91e629faafa2aa6a26a3)))))))
(b 130
(b 117
(b 91
(b 94
(k 0x17b4d8eb2f35495a3e23cb197a8aa397a51e2c505398fa2a92abea382cbfcb1185814554949545284bd28e5f7108f1de5e30a7e7ea2a9597b570ada8ea71e9665ea4b23)
(k 0x29a4f97a7e7facc4c6b67c8aa368de959aaa929d2313623e554d58b53c8acacf909b9e8deb794f7ca568ac75525e9627b1c457d727f8e609c4b174531b552a3))
(b 98
(k 0x26ca723c6f1ccb90e63783789d194b5023a90e4ca8cb1)
(b 77
(k 0x3594e7b56c6352cb91cc07d8ca055206198b0d1f4fd32a3)
(k 0x12fa5a8cb355c29d325c8f7232c43d9524d88b02699e5e3a9aab11bc7b1cc5b29d3222a488e69933c752e41324dbaa4a43912a6aa54717))))
(b 111
(b 91
(b 173
(k 0xaccbd4151c23e5ea08c4e2d2f4aca3acdcc575f211ea92b4b171a564dd414d52b54d6683a8e0e68151da459a8a95a5b230c795ca62f8ee2ccce4b46147a8f5b)
(b 180
(k 0x8f181ada46488f65648d4c57d22f3595a2aad28c9190aa98ce4794240946b3)
(k 0x48ca5a6e918338b6ad25e95be41855a9138eae59a0456e16a7946599f20caad152f9524a116c534a6b397a3c8aa5713)))
(b 82
(b 98
(k 0x2c72f5053152d3945d1f4ac41a569ba72f9464466629ca5697a82468e2e311eb302e95846cad5319ed69b9632d2328ba5aa3)
(b 168
(k 0x55c8f4ad1f4bcb14b499a5e95a3ea4a4a968ac984899aab497a5aa3)
(b 175
(k 0xcf2d55d4d23eabdec96c64aba5a7b053ada66494a72ccad41a3e8f159aba82b4a96a6aea89a4b2b)
(k 0x11f2f4d51f4652d25ca708f5694f2b067caeae51a6e89a4a8aa334d29699aca23cad4545b27c772147b4cc5495a2db12bacaeae8c9661465b0ee42ab4912ce5b31))))
(b 79
(k 0xdea11dc189a3cad3396aca9bcc42ae734b68295c5c47e567e9134b51f55e8323)
(k 0x2c68547d2b4bd412fd4d4c4a315a919422865658aa651cb448eca8fa32a9a9a508c0cbd1f48cde8f03f4df2f4652ba6a3e3f52b1ce2e0e642cb4a329695a3e6251d2f4ad5747e469f))))
(b 113
(b 82
(b 99
(k 0x1ff4d47d2b595134b531)
(k 0x4ac7b2b49f3f455d67198a69293e55dfa25a2c2ce5354e3a9b18c55cce3ba5a8b8a629f234dd333d8992b52d2cd1395a0c2b62e488d62b8fe3392e4fa66b105b1fc855692e2656693))
(k 0x20cad22c9126cb112b5990a9328c25ea327cb18b92b32d4525d531847b33ca349c7c27e3a4da56568ad49ab65894713))
(b 122
k0
(b 107
(k 0x55d02bf4b44098608f27eca4b133479224fa057e599333f029b0e8240c5c07f22ab5026aa8419e3e2271d0c236c7d575696693)
(k 0x4742063a0e73f1ee46bf4dd134ac042a0e9289a9c494854191a32a7cad0549ccad52cd23e91a1cd1d4b50a9b5f92b4b4811aca74947726d1f59b549328ccb))))))
(b 142
(b 91
(b 111
(b 175
(k 0x399ec6507baba330b1432d1573da44b31514ea9eaba5a59a3cc5)
(k 0x2af3125aa78c63a9e28996f56cad2f6af2b06398a829aa97191151eca12d96648cdc4eac62b44d5069d858f148966319469698b2f))
(k 0x975696651a5a1223d14c9f20ca34eaf4184591d47d97a965e9425194e9f8f615797a629928d3d1cd2247d2b4fc9d27e37ade38a9aa9285aac5))
(b 94
(k 0xa39793a8995a419222c51f5451352502bd3544088fac52b6aab237946a5a4628b2b18c7b1498fab650ac4fd16f30a8e5ec5)
(k 0x4895a4eaf41234d429464ad2f8b896ccca34bc8f122969472b9892f2148f5ac97aaf2b4654b91ae4d5)))
(b 111
(b 82
(k 0xf6930b152ca397a66b5a2a1435795d3428533456ae518999cd4b4ad3b3129695bbd1f12b51d4fa890aa591e8fa6723)
(k 0x11347c9193a509de8aa3f6523e958911ec8f91d045193a3b8d250a468fcbc2168f549224e94293))
(k 0x5a5028fa463bab4c3244a9041a3e3a25f4b2851f4ac47e4a8aa56ef6a89aa5e815051f4ad62bf28ccf14b28e5e8ea2644e562578724e3e15795a2c8324c49a9e8f9ee46bd)))))⟩⟩⟩⟩,
⟨⟨⟨(b 167
(b 111
(b 103
(b 116
(k 0xaf5d8e6891c48b21cb72cc692944f94d42d5e3d8ee43a2e7f8d295)
(k 0x2545d1645547ca510a528a2b4d5d3145f6444f8373d4a9667110b93a324fade16b93a324b8bc49d2a872a84f6729541d172cd2529449c5f25caf4a9164093f4d38cac42516d1))
(b 173
(k 0x4a9cd1948c630aba547324c875a97c972ec22ce64390a21c632d5394a976af2c65aa4a43a4e2a2a1c8e22978ff254739c9769f)
(b 117
(k 0x16aab93638dacad92f1957d0909b4aaec9f0894f927464714193723)
(b 124
(k 0x9b23a6aa549322c9148c2a2614a922872ccbb05352ab51c50668abc1c4929f0914f8eeb590e139b59c45454d38a3a631841849138a1c694a9021870b5d96697)
(k 0x4648b2548592e438b526c97294d1aba049f040a5d193193e5ad0e28a46b7)))))
(b 126
(b 173
(k 0x14b9d4a55d3fc2eea291aba5aa5f174e4205329191630d77250af2ceb213f594c90252893b0d1155d2b3d)
(b 117
(k 0xff0712d48322a649b2dc91154bb1065183f38a968593655d7695)
(k 0xe64bad45de5691a96aba328585ea8c9f022bfd32b534503490a52d6126a89e8c91125d3e9e88ed65234f499344bb57cec102d5519264d9234f9a25d892da545575594e54d45d2eb7)))
(b 116
(b 105
(b 103
(k 0x22c612cc42ce227a4942ca32ca3a359768513985aca1888b45d76892941c56f41e9a7fa3e948611a62e2c7435acff093574be7a95)
(b 173
(k 0x1397f99473494934bc772aeac8d231a468b112bb1438ba827fa72ae92355cb54be7a95)
(k 0x12923a378eeab916b293e732ec2349f388d2309765283087a369bc36a5c494752a0de955bd0727d1145d233fd22d3)))
(k 0xb28d5e96a52a2c6709f9a5569f1b407755a7d111bd572d4931b4bd3982653f1f4ec6f2dc34aad168e92eb30ab378eed12ec2157a5b92a398b7ced272549ea4a9ca771f4bc1669a4aaad3ea3))
(b 156
(b 86
(k 0x47c9f1665593f59514234ab5792e950a356a924ba04d31024a86d2cc9556420d6ac6a4e5793e9922855d6b3d49cb7ab25ace63ec5)
(b 91
(k 0x4aabc9f2056f52c972566da468ca3ec508b4c96662a32d1)
(b 117
(k 0x254468aa40a84b312a36c8b2546f2049f2354251936452b4579b64fa4693a331f)
(k 0x264ad28447d169f254ab11f4f8ce1b6d349d1f45acc5095a55b442057a9d92a55a8c4ca3e6994248956222734ec63474b54a9a2af))))
(b 91
(k 0x4fcaf1459ca46c52ccdb14b4ca72a2b4451a8aa592e23299688b32bd1962859b14bb2150b25c81abc9455d668b95eae85ad5c972cc852f69b1d)
(k 0x12953539062b4e72bc94695d15910d1b7966256b362c9454566aeb1a5d857a942ee16b314b5d92ab214a590af9c96a4ba569a88c753d))))))
(b 117
(b 171
(b 111
(k 0xadd64bb47c23f595f56d5754d9aa2ea0a52929575759c0b5adacd8f9aa9a26a552d66309131a6a4a9cc644ada64e420ed69c84a9a56a4dace6a2832b7f81facd3926c4ab06b518e9b27)
(b 156
(k 0x24655922a8ab66ad051f1535655a4d96a53a4649cc517)
(k 0x256c6d245dc953b555414e5315656d57403dac9226aafa8935d17574cb24d2a55cb525d1124c9b59cd426e96558959af276a96f56eb2989974d)))
(b 175
(b 156
(k 0x2ca89aca8288a5692a8b0941c58e0f3145c4fa629d835c452b58d6b2e55b2aeee5655b5ad6193cf4acac61a68924d3b9ca2295a2e929721674fb0e6b29c934ae631f)
(k 0x24f172b68cce51f24d61495072622e53952c6517288ace6a698b7a9739a2a4b09))
(b 179
(b 111
(k 0x9542d5f47d11177a6ab29e9fe5d8a0bfd4d1fea692a8596a8f97c319365a90b1c52e3fb5c9c27e4ea2ab22df3534cff5654dbbc24a69fe4a96632ca15597719)
(b 161
(k 0x2da55833fd4d13e3da961fe83a8539564b665893e0d5927d17530539ce4e29ab334cff41d12ab)
(k 0x2ae7a92a9d19535070a6a7d2a83b5c4fa0eab89daad5358e3e8b94154d4d36d1f035aae0ec19aa5a8ae4ddaca79394541d5335632ff)))
(k 0xab94f1924cd74252944426b175ca2285a3efd))))
(b 162
(b 171
(k 0x1195ccac69ca56b4fc2aec72f0b95daa6bea76272b955c94db5643b9026591656d72058e939d30ae53b0ab5ca242bd065cb5d2a0a25ca3c952ac2eeb9479568b2ed6735)
(b 179
(b 111
(b 97
(k 0x43ab2d30ac98e7a5da2e93c7d3507111ec6ab)
(k 0x6992b452ed092ad1f22c8f831c7c8b60c83b19a25dabc2aeee2ac8715e55d8c4f4aa6a112c35d85590f534d55f45d5c2a7498b8b9dad079e9394f66b27))
(k 0xab51c244e4d1a1956a732cb3055c953e55d555852532e0eac8a1b369f22cbd55c4a92f55da627d56af9e9a2c316f4f89ea7e3e5d89f25e9e93ea540840a94a1a7c8b3556ed7))
(k 0x2e52530c4f1bcaf4251114a579a73b14335d2f55d6b24e7a8b91f4bd574d511515175cbf519)))
(b 123
k0
(b 112
(b 111
(k 0x1270d3a19fa8ec44ab4951f1178eb0d5524e6b94a4748555a125793e619358f96628a79225a72b)
(k 0x494af4bcb34442255e8ba4b1d044a473b2151f8381865688c1d468eb0c30e0e8b92ea282de9f254d54545d1f9589ac1d29515172ce22d7))
(b 177
(b 92
(b 111
(k 0x58c8f3f47321c8ea46889869ca9a9e9feacd24a192b8ba1245e9aa2a724e5178eb4ca6a727fa0e7ea7a43a6a5351741ca68ab3527c874f51914d9aa8a9ca7a7195aac4766a83a7a9c9ff1f)
(k 0xabcd49745d0913991a2ea6a9d074f4a4888cf54956e768b93d48d1d21d564f63eff0918b9fe2c93b47d172ae7a28691cf54d54497244cb83b0c4d51e88a7a7fa2e4f63ed7))
(k 0xa1c644ed1f35a125b55345d4d46559425865393d2dc9aa7b1f6b88fcd4d35351915342966ab5ccac27b675c8b34f5ae27b076189dd0d314f5ff23))
(k 0x8f95e84a7e539264bbfc3ca725296a4090a4a811d431f34cb795936b9))))))),
(b 126
(b 165
(b 97
(k 0x4ad630738c8d62b9074d5ee47a765bcccc50e695c54c9)
(k 0x267191063b96a3da8547254325052045946bbfcce324150d4ce4ea726659a0a488b2c15334ad4e5a892c15332d5154c9fcbd0c94c9423d92582a6a1658c9cd2f204b525e9396a7f9997a8f))
(b 123
(b 103
(k 0xff5086e5997c1cc85958a699aae9f18cfd039a9cc62c71541533474fbbfaae55dfb1909594eba4942b14c9f204204ea5b93259caed24aa32042d170f3b318f1505fb09)
(b 97
(k 0x95cec95a3f334355716cc51024698a8f91f9489daaea1839e27dc54f7)
(k 0x4f9da0a8c840a24775a98a990f1214d64491a1027f2660a4aa9c4a4ea3989e20eb722e128c98a82810b69949fea3ace95a6a5f10a7fc64282ff83a6b0940a84bd)))
(b 159
(k 0x42d1b1654c963252f424eab3fe368aa3e9787fda52957577264f13ee4a103292f4774bca141c8929a7d976b29e24cc96aa8d0fb2cd2a176ab5e9425394d41d554364f2b)
(b 117
(k 0x4341562fb1916a39fa44a1a1ee2a4fa3453c0c4595629b271cd4313c7bbda2a0ca5d91240aacb12dc1cceaa1b484aca49f2648b0ab4abed4124ca1a282ad0750d044abedff2b)
(b 171
(b 87
(k 0x16351c5a5472f5565ba4e26aa6aadf72b3249340c8f03a93d1e39926b5)
(k 0x12723d0a7faaf4340cb54540a183d050d23cfb429fe59a06ab07f9f7195591e24e068a992027da5022f7418ca9a5eaac9347e56132192994d4be5889e5391b572feadc6464aae8f2f56a73))
(b 177
(k 0x12b0812d54e959325992b333ed67059ad532839e246a06409f67f815cbaab4ecff47c2ae4afb2d54d95a2d0d)
(k 0x425428d13cc90995e8ae5589e1568184cac8f11a5887323d324497a59ad42149f2997e489324a96621495264b347840ddc4fadcb329c994244d3f6560b73aa7c2cd1e995a9fd19)))))))
(b 117
(b 161
(b 167
(k 0x55d5c7b21d4b08bc68e23f93e3d90f2b)
(k 0x12b569fcb32449323a3d85995a4195c9f47cff51c47df6408c2a397c309027fe0e568b0b4b467629a323fc49cc28ea969087dd14ff45a244d64ea69fea0a967595aac0ba55a24fd9595ad5a4f43))
(b 156
(b 98
(k 0x7da871d2acd122c1f7274be4a3ee7aa6a630528e8cc545bd4749e82bea9ac4a1a979268c9475dd5b5350d4bca724db6127a0a25f72b)
(k 0xbdc342b5a72b3c4408d30545426da683a831722a9596e8c91e93097a627f8291f4bd05495418ea320f68cd5e2a22c9f29a9eb0ebb9fc9346656fb))
(b 146
(k 0x1846d34cea4a9a4552fc3aacc4d24c1169f448495667f4c902499562430d475674652b4daec4ad56448aa59a0a13f111844f4d92aa1)
(b 171
(k 0x22cab5554d4949b45c55cfe59a0a41888a3c3f4d956bb116479361fa842aef62068f4ad191fd055d9361f892e45f60ceab1550525542a708b3f94293)
(k 0x7b1363fcad2723c1f7673fc15570adc45273a9a27d86faed313c4fb47e0a23268a56a3c548b23d7b50d2725)))))
(b 123
(b 161
(b 103
(k 0x509ccb7234950ea8ea14990fd2ba4427c773a9f6b3)
(b 183
(k 0xfe8ead51913e1f8f61ac732cd6a53cecfd12a59922509265393f1f16a59bdc1b5323f966489695386fdfd0b1fd26b7)
(k 0x3f55a7f2dc932844f3dc5a9673b55c476aec1a9616a891845713ced1ac9347676a383f96ead2ccbd2d49f4ec4f60e568b095a052645a967b8fe5987f52d3b474a1254b33dd6b15)))
(b 156
(b 154
(k 0xab11d98a5e4f90527e568c81fee636cf51d5263ead1198aaae8ea62a1)
(k 0x7f2b411a8526c9f25493a4898ab49f098c7cfe8ea057f0729a49a62f12cc8b92653b6c55933505154144768eaba5e98a66818388ccac24e2b1f415b6a1))
(b 146
(k 0x82d35667713e931a48129cab04097eae5592a59a0aa1)
(b 171
(k 0x7dab4a14149b2ac5360a9596aa39422668121632a70a133899adcfe1f8b55e9ee2063293)
(k 0x4cd2b41429b054649127d0a509562d93b4647f55ca8ac63fa3e0db19abc545a4bda496eab8ad2dcff3349c94b3)))))
(b 108
(b 146
(k 0x2823faecdb4a4991cd09064d5d32848fe699415d9256dc744ca620e6995d94208f50c95b664a5705094b25321cdb62d8fe7b83fa6cb12f48f3248b4a48969820b7192a36a0a52991d4952857711)
(b 156
(k 0x1313ca369b21a9122412ab54ae3a8282dcd395a2d652d4fefb28424e9f254e647a0adb)
(k 0x8b03bd3652929428882d5928b19c7f9aa64d31363fa5e958e688aec4953539a22fb04cc0e4e5daae7d84cd32b29d4fb459b613295cccfb454ff09)))
(b 114
(b 171
(k 0x3b9026490693936204934cc9b4799c505421025f49c8f4354e4ad57499155a9cc1d51e5aa124085ac25268b047a0a4b5392624d2b23cff4250556842a3c47a05273fd362053323cb129d6a7f)
(b 159
(k 0x8f1fcb120e3fbfcad0bb88a567fa9a78a9cdb)
(b 165
(k 0x1fcbb1b667251073aa7aed2dcf755c4ce627891e7baca6d992ff)
(k 0x13f2513c4ad3e5ac248f29a204a72dc5a94f3d51c49a3e4a47dda2ef3d45d3151dfe0954fad4ad849fc2d9923f845cac7f04a96e66b584a1a978b522d2b2054126cc9435ff27))))
(b 81
(k 0x127a4cad1504d526995b84d516fb45509569364d4a72dc934549b5d88b4256b1d08aa36ff5688fa9c99474ad5d96f05)
(k 0x111016e23255d91aa726493046a4d5a55820606bb26c8d16cfb53c7407364a9d328491d3fc997da4423d364c9265a9f67f82056a95d450b8487da24c92dd0924c26b094cad63a8b)))))))⟩,
⟨(b 118
(b 75
(b 167
(b 189
(k 0x12349d0345cb4adb251d2a5a7650a4f2d44c5ce46adaf73d)
(b 180
(k 0x55ed77348d3b5bd430d7749de91aee30d2d5b246ab9de93ab749276a5a02adade91d745ba9691a4e929d319)
(k 0x2143be362bb1b9ea8213b4aa14ef2ee72915152545c2869a8b8caaea7a4e52945c9d4aa4b51050ca6ae91a4e8cc2c1d329ab88dd9d5d9da7a2d6579ba32d7)))
(b 169
(k 0x25b37525435ecef4951b44d4b)
(k 0x2167b255ed4b27a92a36a5a269dcdc5ad06b9a925ae168d85ce73074b606a183adcd1b495438bc9c20f3b44e7a85a8645d0b92a028d823dcd5b2853750d0b1079dba46b52e9323)))
(b 125
(k 0x45d3752c2975731c553f4cc10ab8cb57b4fe2a47a3650ced1346435d0b9ba4a8ca969d892cbe2e8da0c42e4a8d86d4792246e6e8ca2693)
(b 175
(b 91
(k 0x5253d4dc1f522348b2358e230af49723cad11e3a8d6368e22092325)
(k 0x9783a148f042a947d3791e4f93d46d154fd3744ca73b27656d578aa2e89a168da6e26f994555b3a455e2b4ba498c0d6bd9ea36b9a2e56a3246d731844a94a45d4497a7e4ecf62aef))
(b 185
(k 0x13d92a2a8d98cd7284b083e95c466b6370fc474293d6b9d22cf134651550a368310b58e4a8da3289a969da4c94850d44dea5f3d59e2ab08a58c8a6c545ce9a97d9d194ee36ef)
(b 195
(k 0x13d49549465011ae819df1b13e49c533783ea953d3f92e167a6c6ce94f4c629b27405190bfc9cde4fa02372850715)
(k 0x8521c55034652712796a7aa3a2e8da76ef081bbe4e20e4a999494ed338da268c8b9ce5174cd2d42d013a54944d19272819de9997b1b50c4feb656897dec85d6d97499d28cc94475f))))))
(b 112
(b 167
(b 75
(b 100
(k 0x40a9d291fc87244a10474492225a91508fa57)
(b 136
(k 0x12548cb2ab644943311deb7a96adcb4576d6ada9696ca496a528ba629f92d4c5c33b)
(k 0x5748ce5594a49729c4aa844b672928d289ab270a521f543650949d6da7fa7298aca2cb314e61e082a714c951f527a68c49f45145d574065a81)))
(b 99
(k 0x8124425ebd9c9f4a525ca10409f4c25694287)
(b 147
(k 0x12f27495290817092231cdd2f284244ae4dd2e9793e31c8cb4a4e5094a87)
(k 0x2249716c872fc7d2e4a12a46d2044b824a1d7759696368b65c94c7f12d6aab69194a3e9222ae972447d2f47f252e52969663))))
(b 164
(b 181
(k 0x65478ff4b4dc875ec3e8fe4086348a4c2054a50922a3)
(k 0x96ae53f3552513552a4b4b4e4204a5a5ccc508baac896d6cb2aef4b4fcad40840c1c912e52723089398fe518912e4fa102b970839e0d421778cd2dab37))
(b 166
(k 0x93a7692d243a502509723e9aa1f4a13552737)
(b 168
(k 0x12350d034c5253952f262a48ea21c735697281146a1)
(b 169
(k 0x1034a4d5564b94c44a5fea18f198a6a8108751ab677cbc40d226a94e278fe43a4ca5)
(k 0xa4a4a48a4e5483a692a3a5a9cc8d0149d4a57d494dca5575014fd4749d03409492452728d694b5290ea91ad294c965f07))))))
(b 114
(b 147
(k 0x10b1d52323d4d3c52740c52d228ca669da464f8ff2a65f1b13f50646107354cd6751d31505030f14198a5e91ab2b283aadd4594a4a4bd2349c8da6242d3498bfdcb15)
(b 83
(k 0x81b4a630f42cff1d406f2f26de24c90b4547572a15130758aa2687b5c78932468a6c551b44cba127a4c55caa1)
(b 75
(k 0xb949d191f426f0b5ca1e56d6d1327cacace7fcec0f1bbc06362061e92a4e72d2c5346f9493b89896ca5022354d3fd0f21e7fa5aa1a0891a62e14b47d46c4b572a149dcb15)
(k 0x23647151d46940cf13fc2a34146c3c12332c06369b95d5351321cff4b4b98acec8ca5e4da2a9d93143c7503ad362a8ca1ed7a591511548a5e478eb5b14d4b62a78ada92d2e4663))))
(b 111
(b 91
(k 0x294890aaa116ca323c812a454a329b8a91bcd256ce62783895d4a3ec2c2c97a279065cd8b1c48326e83a3287d6c6340c7d4ecae91)
(b 98
(k 0x97887a26239ba4e37a2a9da0d2316d4b28c526d646e7614f0fad8a0c2d134ece52066e05154d2ba94ff24d44e52ae93a6f0b09fa5aae9dab72d8a94673)
(b 84
(k 0x14b2043308c5b0a5309c2389ce18c731048b5b8539cc8f16c6340cb4a92462a4631ccb745523adc2c918c63a91a78881399ce119ca52856cde72aa46341a4411e8bcbc6e22a6f18e9649ce611e6ea3)
(k 0x812aadc11591add379d86f2b48d23c95ad96c83274a929405378a04e74e91e469064a8408c6a71ec8b1bc835295269))))
(b 113
(b 90
(k 0x41a4e37d2d3d4bc5b2941be4e1f8b69794aa323697a4693a1681a4ca582ba95419bab2afa8e9489ec3ca546d0b4564622a8129503057b2902379270793a66ef)
(b 83
(k 0xef1844c9a4930ef8d946a5052d2d0a8b854cdc8918533205de6b8dc52c6f4e8da54852cbcfe9b)
(k 0xadcdd1752c166962d91651872cdd410fea549c6f77c543faae9791651952a39263bd7352c9b24e4e18d4b22ca324e6e0c645adca92949391c1c295de45926ad)))
(b 126
(b 100
(k 0x42d174bd1909b9ea52adc1d1b0658390a1bcb2449425694715)
(b 136
(k 0x45cea56cf5374051b40c29675948633565a35a2e50a361d46d114ad25c8b2367b15)
(k 0x454751bd2f4f53511b4dcba9ec4c49d37b293d4a50b23e5f0712d8aa2e3aa7a40d179a84f67715356264dd2756c96abb151d422cf50345e0e81)))
(k 0x8aa2ca14ed1709fc1e2a27e85974e62b66f4dd3b45c8131a1513))))))),
(b 147
(b 167
(b 100
(k 0x618bc61906372529ca9a20d458da152529aa2a4aa0a64ad)
(b 177
(k 0x31d5f52d734a5410855d94263a526193146d295f95b65)
(b 111
(k 0x11b2fc3797ea14bca324d411314b54148db6c326e29b1b4a4db4c50aa08e20df455f9f4ad)
(k 0x46d2903e9851b42cb4874953130c6390a4c8504e699215862e74d42d414e5313e8bb264c723643afefe568dc46d7e5d9414b5654bd8663))))
(b 185
(k 0x3ad2c91595414bca525ac72b41f5feb5b4661a9630ca1ada4629ee6b9)
(k 0x2ff594bc48d8ea094a97c5d352e45ce8e8bab2ad936569261376758e5f3152c129a5d25fe9698ea2afea6a5e52a6a2fd371b0372b6f6b1a465c85d973975854130e9725)))
(b 195
(b 89
(k 0x525e3235349b102ad8c6a0927255cc59572b98da498b2aa67e9c8b2d74835cc4950a49b1c992fe9a0759aadcc76b89c902498ea639b57703)
(b 100
(k 0x2e64992e5920ca1083534ee244c5499ae50a6463081dccb23ea366197217681a4a592e51b3b906a325a30b2d5b5458aa86a4ac29a85dcd5295154981a4a18e66a0cb75dcd72ce3685)
(b 111
(b 84
(k 0x4e69a2990703077b2ae65092641cdd494952314d63a46252b7cb5254e6ee4192629a4130c9724c6320ecb150319748108c831ccee49896b0d03494df5b)
(k 0x3ba4ca1037a862a5dafc1f4b73b877535422e67727cc328576a3))
(b 177
(k 0x9a9af0349424aa69cd8e2868261ae65354525ca93fc6165285a9292a36852b6cb15)
(k 0x1654552952433b15a6c6c42c9535077618ea489326a96666871d34b335c36ac297aec36e5a37aca97b0ccd4298a22b2356cd75852f1298da5a97a84bb5057e63)))))
(b 203
(b 89
(k 0x4ccb1266439372f2a58361d7348c9331c81a4699a0c971414b9174bd41bda8a419521b52699b5414d2d6a8fa5981b90a91cc506b9)
(b 114
(k 0x18e7f07d8a98e3fcad5152d25ac7bf94114242a4ac7205592b62629c7d205727306e42a265c81fd8f132e542834bc2862ab28eaa0906998509bc8125d7225a99a6e2326e5e63)
(b 84
(b 111
(k 0x74d7c5329c5265a98a169aa8a999cc9724cb1a2ea292f24e5a99b54968866a8b6298ae668ee2452d42d064b92737)
(k 0x59489028598673040a446f3992628b634fd334b58f7f4bc97986859065ecff4b49342d656aa8a6312626f6d535254b49763c4c1cd764196297859284b11dd8ea5))
(b 104
(k 0x971fc611bc7714cc516c373fc126bb31efea08a2b152d4dd3335e2622e9142d2d1ae50d1533529cc83037d15354c53712d50d05333986f1dc9724526b9)
(k 0x50a82738aa5ec50529ce2ac32dc046a54986e22e3735ca10fa50c4ce6c72f60e77b2462e1ce8ab1a7e5095249a660e77b2a53325e26d5)))))
(b 211
(b 118
(k 0x52cdd0a569fc42a6e535c6489526a89ba14a9456465ca2e8327291a7ea886bcdd434cd274fe8a26f1348d3f4cd27a6937454bf2b65a14391c7e2e73)
(b 100
(k 0x45d065d94291ae49911781876b692e5c9c641ab44caee5d851cdd23a69af15)
(b 208
(k 0x10ab93c4911a47b0e68aab251afcd52b42fe9a9a85ba14bf285e26b82464e732e4bf2857608391afca335cbb2b4a9899743995a5c8b91dc3aaed3f519ae4c49f2b5153540ef1b39ae50a81)
(k 0x215b67898ca498a5bc4c4c5b6b917298a5a6b896cc51f50e2e9f9fe8103ba8eb26a8455ff374ccd53184dd47152b4b13562616f3b8df375cddd27))))
(b 219
(b 91
(k 0x10b2f265250a3439ae07391a652762c548f09ca1c975d91e58966ad27e429763895a2a51ed529a42a3eaaa2e29ada5692e47897a95278191b4e64ac702bb5497428ee0ae911dd5a48d1eb9)
(b 175
k0
(b 99
(k 0xa0c0c5da829f1bce32942962ea09427194198ab45ce2e9c94798a8292a4eafae45969a0e6c51dd255049f9fa87150376288f081ce69a78a2eac8dee6a08a6e2d3150d0e131b9e45c72f)
(k 0x2b4216069293e3a8939cd5a44daa810c556a9427d3656a4a719ab2f13f719222b9ae358f64f98a6a92ec7))))
(b 111
k0
(b 227
(b 91
(k 0x28e2a92a7281d7c42ab256d1cd5113534ffb9942a2a3625dab3722aa2a5e549fe4187f5691e0ff45244a931477639ab63)
(k 0x29b3714d63a82b29aa9caef430c78f9aa9bd8d2f18e9bab2a090e4dace979aaa6ccc49e9a7f84bcdeeec49ae8b88aaed174091725e82a28455768525c835283fe7296a8abb10f17284d797a8d23))
(k 0xff4d29c5749d2f3fd3f0ff9ba7e548ae6ad8c971371fce34295215aa53fd3918ce64bd0c177a6b1e6eafa36989aa97acf33))))))))⟩⟩,
⟨⟨(b 157
(b 171
(b 105
(k 0x26b89174a53b55307252a6aac9b681a74fb0a7d353d37a227da2ec3)
(k 0x25e6b2b40c2067b4e98627b2b525474d49ea6b113ed4ec507b2f8965889e97c73444a504f4da6f44a369a94a4b1ed2e0968946d1e5ad3566d234f47b4354ea9))
(b 146
(k 0x1378dc3426b372254f2b4548dacc4ac632598628a599332b3792b484db444f74d54aaf)
(k 0x6f86a449912cbb0dea18ea7dac4525578da0612c9914d95aae6f4884bcac8f55cb152aa41531b52977295033ee560df1b42d113ed3d45e86af)))
(b 163
(b 117
(b 102
(b 90
(k 0x13737a9c815348927c7b115224f63b89b995151dc893793e40ae4055499c6e228932c3)
(k 0x213270b93d912848c64f883225463bdbc38a2a40a3685cb44a9064491e51837a0c8f1154e9ec775c89bc753942d154b526db))
(b 165
(k 0x50d394d4ed0274d29cd0e6b0b04fd0d72f7)
(b 111
(b 130
(k 0x9302f37a44651c47720c8b1ec8925a9ba6a9ea92448ee9d)
(k 0x85a7408291224c64ece481254691260c74f42d3a3793e4a87b27c6f26e9198c8348cac8da9e9ea42b6a725d86f27e4e96818e5a9ea4616c3))
(k 0x26f3576a432b0c2489324e92b3947413530d3d0b49d2153b6c265573093a5d9624f87d2449d2c4a727e42c3))))
(b 101
(k 0x318dea322cb32243ba6eb928e379665c93e11d6d9bc991dc9f54c9c205723f92295966139a494d52f700ae6336d73374ae869eac2292b97685c9f4852cca54449d0ee9baa6730b)
(b 111
(k 0x4e54a9f12728eab9239cc54ed4f9b685890a374d4d4258be9bce4dba79dc26a9d4f9767689aa7cbd1ddee8e96311)
(k 0xf72ec9f44672bd0779f97693a22c32c4445ee8ea12b324e8e88e2ba223b8c315c771ac9d2247f4453ea9))))
(b 175
(b 97
(b 111
(b 165
(k 0x272f73ec8142ced2c55728a81a2a5e912a49db2b)
(k 0x42c4550ba1ab2a890244a82ab9f63dcb1594fb9cc7c1f44b6d9f66183ea4c813ecc33f52254891091319f48f17d03254a920546c509d8aa3e07952ce5625fd3940d1f519fa77))
(b 116
(k 0x145444e2af01dd22933390645a22a93ec908772a62a428a9cb61619c8f1ac8329477224488ca44a4e8aa3)
(k 0xdb4b31b148522c9d0a599d527d95e244a9274af88afa225032a49122a44c447551c2413a77444915797a5d94eed)))
(b 91
(b 117
(b 116
(k 0x164ee911a48f15c2167d1ccf20b3451b4b919c7748a8c992c4a7109bba36188acc5477388ac8b4771b51b53522a9)
(b 186
(k 0x4e984652cd031d46d22430a64951c427616539ee3697a4c966910ee184a32651d4247739906a381dd72551951d17522a9)
(k 0x2c2a940c51c8e9d2cc892f41156dd15594e861549125d9ee4aa0659d34515225666a83a8290a9ab49f63895981830a9db62b3355154d22553090a36d9eea39f6818c31d)))
(k 0x1de16a92e4b12cc1eeb38f9325d93abd17a59a8e819861498ebdc39a8e849870b54962a7))
(b 99
k0
(b 79
(b 117
(k 0xa09f68ea9c8a9125d80e767acc0d4e5ec242250248895a3a9120ca2a24b154895a04fb2c440a06848ee7da0c81c753ab9)
(k 0x14ab3454bb2a4b12751f2b6af8ed1ee8583bd6d53395854d5ca3a84abc58845976633dc7725440f1eb1225720b19c8bb650e6814754154966a7))
(k 0xb1132c52f415258d34ee9597ab9444103035352b5c9521454cb150b2a672769eea7)))))
(b 169
(b 91
(b 117
(k 0x1153b557475872d4d54740d1f14b8aa868ece45663a61856c3a8a54861aa46129d513ece72b)
(k 0x1dc1e4774f962858456565f2ed2eb929c0e71542efa4fa3a478734754e5c9fa04ca952e39b0cb93f4eea9))
(b 97
(k 0x4b3144898a06548caca91dcfd57b0c4cc974455eed05f47caf2c45cc8925a9d6f53cc528aaba9e5ec46563b81b677a6d3d474ad1f445fab9)
(b 67
(k 0x35a861ee99275daaf20c8f1fcbd1628296662a8654891264b32bc9d2948195a9c2962aa1a9e2b97a58a3e628a91bced2f4a750cc5ada2206f8fabc22281a4a062e727515125ea9e56b9)
(b 111
(k 0xa662ab685a9c4acbe52ac477454fd2bc256511848953825a3d8a8a90616b7ed34eea9)
(k 0x97314892a415297399fa5296b3f4b125c2c52e62cad1d5797647b0c9c93993912aba8a52a0a5aca953c4b95e54c9d9b8e8eea7)))))
(b 97
(k 0x85c1c5c83166e9ce2d4b7dad65495f151375c9e257a869a9da53a0f2b15e88851cae12859264ac4ba6693b0cbb26e9984bcdc8917d6f2f6568fae5f676d4cfd)
(k 0x51c744de16fb1dcf10814e9e254c544adf68aabe4ad1d41ca942cf19ba429ab14fd)))))),
(b 105
(b 171
(b 166
(k 0x9ba84a956d155b40fe6d50a16acbc52d0e23b8859ee6e8aa942866e3bab60c63da862a85)
(k 0x10140d354e52953442dce948caa69234051f4912e94a228aa7aa39d27ccec3c60680cb473a6aa6a9250a1653652f7))
(b 179
(k 0x8527d2985a7688c8c3c65a9da4a9cab297a531512547ae67ba5b0110b8a8820834d948a6a14a54e56d1ec9f38888bc4e91d53b4b54313)
(b 167
(k 0x17b1137493a55a5a94a4c274562f67d4987d44d674a4e75b09315ace0d6933a67e3a4730e939b54f69e844ce248a52d556c1c64294a4667ba4a73b)
(k 0x19f3703da929bac48f56539284f79dc4d5340c25e8fadc0529094d4e261299b9ee7697c440e250bdd251eeaca9ab6d252933e2e0afbdd2fada3d375ae160f7ada4b4d0a73b89a2323))))
(b 98
(b 166
(b 167
(k 0x4a4ab428f77d13fa28f69dbc5192563d94a515554ad374e49742aa36d14542cb42057242ada3693a09a85175534d)
(k 0xb69dd2b4b4f12145396294a5a498b14cd534acf612ea51d4851dd3b24e33373a42956d27e461737d4655195a76f3))
(b 167
(k 0x43ca5525cb0d39272a6a042d640a157253cb41cc7b5ca7448c6130ce72747e49a7297a021e66130e529d94b4ec29aa990a5a7324e32ab)
(b 169
(k 0x26f6561c854d42d2b14d172c332def2926e80cb539)
(k 0x25673bcc173695248b2449d7bc8d2f0ada572979a924e8f723cab276470b48497a42a6a2e5252b29d0b9188130d2b94c441a6429591e8ea2e11ec34ae5301))))
(b 175
(b 103
(b 194
(k 0x1869f2949723c931d4810774194e329269d0409a506910e63588a9c51742d864892942d1e85)
(k 0x4c93a7720c8f11ea6a44122717b90ac8d0c5662e79cf411f4b85a268c9229ea77250a74893e438413b92e264856190b4e5294f485a53793e810d0ea924c49a7697244e315))
(b 101
(b 89
(k 0x1850b2451d0a4bdd225333c4ae02859a493)
(k 0x9595313245490d225667645371863aa9b494893265bdccf1494892b42cf74b4ca8c9392aa263aa04198b64c869524993188ca4506678a4c74874f55b12ba49a4a69d))
(b 111
(b 89
(k 0x216852448ba1634a029eaa51906133ce69586548a7497)
(k 0x2266f1ee92986668fa4b842eb6f744d3b244eea52043de92928934ec978a8d619e7d95a7c3b8fa32a920ef195256b1f4ce3492212b3e8e69f27a33a0c49a76a483ea4d22679dca69d))
(k 0x4884a4c2f723d3b4ba2a459dc690e611395a2a7d11742e92678faa7a7a731134650a8a8d2292732053d44ca6834f8389cd2e44c6549844dd34953d4322eaba7689a33254f51ea9))))
(b 168
(b 100
(k 0xa908cccdee58a3aa7a57590717ba06914dc40e8695c2d152261e7334ddee96a2a9dca47ba02184452a6528aa6a9da1749)
(b 102
(k 0x149092a3eae4ea76a48a694cf38999e852aea4a76c3)
(b 107
(k 0xc323229b295264a81a1453e5273a76276754ad374963291)
(k 0xe69da149d8ce3d8d69583ac64fa232732451e9d30c232f753475488a6c64754e9ce49a9c8c93f3cc48c64e74bd27ada224992f8a838c6676ab))))
(b 91
(b 167
(k 0x534831dc531c422665388f629a7a35aa489a9c990d5428ca9f9324194e3b8a6ab)
(b 169
(k 0x4b5252ca898ea4c8735593a538b996903515134a52d4954b5b0b932dee4295248a7279a4a1574b121acced398199f4d)
(k 0x2b68ea7f0b49cf1484526569ba5281a3a7ba5b015353b3e44a49d74a5e9f9c60b17ccee4a276b129d299b852bcc873565713)))
(b 84
(b 107
(k 0x12940d252b4dd0b16594957014652d4ecf90adc666ea49d29f95b4664b13232558ea7892947559525394d4f9a6a5b03)
(b 103
(k 0x1594a5393cc48a9294c45133a53f42c54a963ea2627230cec911cd292069b154044960281824507038ca260fe830814e9ccb925e2b5b)
(k 0x11e89a7643889c54533e51922a94a328191e2568f89d353ea9095ca53b88a4a7ca0627d1320c971d4638a841c648f40c3792f153e6b6b9)))
(k 0x2033d3c4c30f185825a448127602a70918aa5285aac2754b4554e55916899c66591513e4ea22799f28189d44c971d632b914b8ca22899134dd118ea9c44626948e225c9d8aa06aba69dcb1)))))))⟩,
⟨(b 103
(b 171
(b 169
(k 0xe68913569a5a9132cb3274c33fc1869a9697b2853a7f9f6d50ffcac844267696a62ed)
(b 175
(k 0x135212aea5a7fa9a65d64c3274283273dd4d2f5377fa1b3d13b96a6a56e9a7ea7b21)
(b 163
(k 0x26a96af57703dd52d59aa6290a5b094dc2357a9b9433d)
(k 0x5a62a859fb5f4f56749d092be76a76908abcf55f5362ab51267ea7b7704eaa5aa9e9ee8292e769fa15f3d2af4d4b62b531fe0c392c55593555d34cffa9aee535513fd2547e76fb))))
(b 163
(k 0x3999690cf47da5a27b1f2ed438389390a46c34642566a9ea4298a7282bb42d24ad666a989ee8aac624239dfe5b09)
(b 155
(k 0x24f1504e91b4d91c850b24d5705be42abc669a8f926ed13948545a69192322436550d3d938bc287658ab0e9ba0a571595be322df595353d93a0a6b91926ff)
(b 167
(b 156
(b 175
(k 0x378aea34ad3b1cc8c8516336f218ae0df3d56e4f6b0de39906b7a774309dada4f09139bfa8aa186e9ea8e518a9dad5b93a766b02f16f4e27b6f5e8de84a8e93)
(k 0x4b52b4ed094fd2751c5ad5e9dc7c938a295f2549d0927ea6aca9a9fa3e13aa320c9347e8ead90955d4747d3d51676fb256505396154da9ab63ee4f19))
(b 116
(b 75
(k 0x48c6e9dda51916d92a169ca7e55e5aad8a6ca519a2d4c05e8d578de3f93f3d15394ab6a095b8c97f50c8d254fb4264727)
(k 0x3dabd091dc8b2528490991a7a113255348b7dcac579f6909961dc892347d0de93d1646a313a93))
(k 0x2473d12396a4d1949d692cc7f13991839d5e76276d28ca4e0c32b2a4930aba4e9a929cccba9c2424395a6a4e2a74d2a49348456d2a5da9b4549652b4898a554d2a72d24d6932e0eed)))
(k 0x9335525276a2a4293bb43b4c39da561ff5f51d270711f5152d7f84ee4e9bbfd4590ace83a4b23)))))
(b 155
(b 91
(k 0x5169aa323d371bc9f90c8d0b4355747c1533586bb41533591c741bd3d9b93eff)
(b 156
(k 0xb309ea4ea3379369b91e8c828e83835148b4fc8d3f)
(k 0x10113527646809f6418fe8cad44653686a6a16a4dca5194d50d28d76ed1155a9f656e467ca1a2d4536529092ebb3ed0d4d8fb0de5aa3a9e9f72343546c3)))
(b 159
(b 91
(b 175
(k 0x5da124eda52d131475f292a0ea930d4509d28d3ba6a0ea2c842a672598accdd395349ba8f3b90a4a47d3751e0eff)
(k 0x90b0ed307535394242be42106af5be4a23caf4865284ced1d2d2909363a93a50952598adced077f876abd774dc755d40daff57953074856f92c043e46196ad2909870d))
(k 0x3fd1d0ac9adfe61a8c83a427f8b7ced2b92953535298ec049698676a623fa724ec3509))
(b 163
(b 161
k0
(b 95
(k 0x1db3d485574b4bb4743a87da5b57485864d5294c5217685de7f3d4ed2d464fb48e3a3f025676f99aa32698ea2633555dda81)
(k 0x274eb3d4b42b28d9ea5a554847c83da4cbb9693a04d44c8c50df2931de7a3ac749e8f617695a1ac6ed4549192676a3aa1a5a83976c3)))
(b 175
(b 156
(k 0xbd0d6135028fa7cfb16bb3ad42764eb3ab6a1a8e09593dad4351cd66f0bdd3a8e93)
(k 0x25a930a6a874122d6f4fb127d8a693e6b4956b5a8a1985211dc9ca4296830ded6b2468a6b1ccde13d15d147327a3c8dabd0a2d3642f951d26c3))
(k 0x8ed9c1d53a5d9267d9ff6b3e42749f495f61fec349a87471a751d262b8be0fb35b0d3eb39da8e9f33b)))))),
⟨(b 99
(b 187
(b 160
(k 0x495294445ce2a4a62247d2454a4e88a53350166277353db62e6b0964753dd4953d294098649c8f48a1412ca947830d656e4a8b723c531dd22505495a55d5854d508cb21)
(k 0x5f075909fe05ea58def723d231921d2b4a44b0918cc44f91fe1b68f2a499254b71eea14a642408a6cdd4f2548f284f77cc4c0fa5bb990294a22a5837add864392d5154315))
(b 167
(k 0x14ba49732865a92c1cb9a5ea4a4ea1a5629ab2ade50cb525a5c64a5842adeca2fa922ad6550a57292822ca9a9f8a8c1d4d087adcb5426354d21e5713)
(b 179
(k 0x874bc4a4a1a5ac23aab297c653511951cfa1427b23cb7908ea2565f13)
(b 195
(b 169
(k 0xff19549122838ea3e942b70cf8797364d8ba4aaa94868bfe860eb354b50f5bd2929a7fc86b68f18397922a0959286429a8676e42857290d6c9b50e52f7)
(k 0x25a87c851e7bcbd111274a56e87a4a9b9f2b991e96890adcf9284adbdc819a22da5a7ca3e5f07))
(k 0x41c3383ba04a117e0f2f12997823d567c8f72ac8f90cbc7ba929ac4496b1f2783883a93612423a942ab594838ce5c9228f2ca50bde3343)))))
(b 123
(b 178
(k 0x55b0d4b23c4b936d39569593b4ad4b4792412319a5a2a22a9395a7612319479865f25ec291e5ca06909ee89a236509b88a5f4f0974863283a224ca2610f2d1fe2aa1)
(b 166
(k 0x44a94a92649725423e5e8aa568111e4bb3cb926c38e4296897c3e2a83972a1)
(k 0x33e5a48a767b9429314b409ee970813a9229b0fe488de50aac57d72488409d4912850f33e968f10aa491e26ab0c65173e52f4950226c852ac466967ca5a8f48890a7698a3d114554307)))
(b 91
(b 111
(k 0x1f4853347b19c2adc67c9227704652e2da056695a26508ae5f1f28f)
(b 90
(k 0x1ee50a568a87640a5c296f74d8b6b710eab)
(b 93
(k 0x50bde334b0a189a0e3d98e4ccec3fa42a5cac9690a3aa425598e4c896a05f323067cb6e64ed4295a960baa14ac50a1d494095715)
(k 0x31cfaab4ed1526d194bcf922a40956948852060e7cacc26cda19d666385f26cfe2adc623df2a9))))
(b 179
(k 0x16e268a8ea59a968c98e19c7b18c8f5ca9c5351145646479fe96a6a9d891a7715175639227fbdc8f8c95714d2d9c6a8b1d5913bb6c84ff4b4248c62f9c6a3ae62697)
(b 187
(k 0x1fc0d7151bc75428f647a9cf9294992849103790f0731d2f1d5154291e2468f10c7f48942ab1298aa3289a425485b1fca72328aacd0a20f514b4913d9f297)
(k 0x8f1378c850c84f905b47a5b0791a2a97112429223394eb901be3283bdc8f3352215b7b9dd72438fe083d269e8ca044460e0914d99c998c942f709143eee5252d54525125a4a4632ab9f28f4bd2c53)))))),
(b 110
(b 76
(k 0x474e540d1742cff4540a322d262a84a3a257311863605b95a7d9e4552b27e16f127e368b67c946678276b29a9447116d3e85c4c74a1291a2a2b33f524e24561707)
(b 84
(k 0xcf4a52f3c41acc22ca64e72345348a949327391b15113399464c91af90e251a2a31831984712363b07)
(b 148
(k 0x731c49d115474d64391e5191539a248b090c760e518a24e8894f9e411d4492d15399ba95a342985e1ea2a22a731ad3e7d)
(k 0x46be5071ca388f21450b1c51a4e890b95152530796915132640e69f4ca0eff))))
(b 122
(b 166
(b 92
(k 0x475151a53f4d52b1d41d63a25e2a97a7e0d73b7ca6a57089358a62da7ca3)
(k 0x11e44974691f40bb590f43e4d66954a152d3fc750f69783dc74738a946199ce23c711adf21cc8917c7112b47492399ad3ea5))
(k 0x4ade291a6a951f24ba943c5125262a909724f9363e9cc7525697a469d9ce294758ea3c97a2a22a6b25413e1e8ac8db622a752a4a521e8aa5684a7de21335292f15485cedd))
(b 111
(k 0x84cedb69d234a50f94ece64a891c2cf94ad1ea908d91a1283a5252848e93134a52d485033fc35c56762a5092749f23d3325dba8084e94c9f10c4e9ec8b25e5689)
(b 171
(k 0xa4a0e731f49b2542b30f4ad128da7a3a94956d152252b1308238a52838d252bdc298c27c9124ed494a4e28f)
(k 0x7ba648f242b59295ad3f9193e1f62a731f24251527c44d2a38be4a61987cc1c751f503454e73b0a64a88927d1516e261d51f2b)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x60004108000000000000000000000000000000, 0x8bffa682080000000000000000000000000000) ∧
ClosedState 279 (0xc0220100002000000000000000000000000000, 0x1c0080000008080808000000000000000000)) ∧
(ClosedState 279 (0xc0220100002000080000000000000000000000, 0x1c0080000000000000000000000000000000) ∧
ClosedState 279 (0x41220180000000000000000000000000000000, 0x1c0000442000000000000000000000000000))) ∧
((ClosedState 279 (0x240004108000000000000000000000000000000, 0x20abffa6a2000000000000000000000000000000) ∧
ClosedState 279 (0x400040220180040000000000000000000000000000, 0x100000000000001c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x40004100000000000000000000000000000000, 0xabffa2ba002000000000000000000000000000) ∧
ClosedState 279 (0x400000040220180040000000000000000000000000000, 0x4000001c0000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x100040220180000000000000000000000000000000, 0x211c0000042008000000000000000000000000) ∧
ClosedState 279 (0x10000000400040220180040000000000000000000000000000, 0x1c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0xc0220100002000000800000000000000000000, 0x1c0080000000080008000000000000000000) ∧
ClosedState 279 (0x80060004100080000000000000000000000000000, 0x208bffa282000000000000000000000000000000))) ∧
((ClosedState 279 (0x2040004120000080000000000000000000000000, 0xabffa282080000000000000000000000000000) ∧
ClosedState 279 (0x60004100000000000000000000000000000000, 0x8bffa28a280000000000000000000000000000)) ∧
(ClosedState 279 (0x2040004508000000000000000000000000000000, 0xabffa2b2002000000000000000000000000000) ∧
(ClosedState 279 (0x2000000000c0220100002000000008000000000000000000, 0x1c0080000000080000000000000000000000) ∧
ClosedState 279 (0x40220180012000000000000000000000000000, 0x1c0000040004000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 124
(b 157
(b 146
(k 0x11d435090953498642aac2a6b2a1a6998a52ad11d3490a4daf4988ee7f97a53a1285acc254692ce62514972ae12b50b1c7d3325a6a85a568e929474de4a5154765e11fb1a2a8eaae9ba556aaf)
(b 161
(k 0x4ac2466a8ba52979ec94a568e94aab08104ba5a9ca51ed6e55952598568e68141c915e897ca4fb2955e22e949b51d42cac92a97a0e529fd6b330759894d294af5165315)
(b 156
(k 0x1035b0a9aca0e8a822e2aad2ac9b2bdf7315a545040ccd1d47df6a4a62b4a6f17)
(b 116
(k 0x516169f9f72f11d3ee5e86a3f3d11d56652a2d34436ae948917d86d2a49121e5f17)
(k 0x2a4b745d330369a4972590ebd20aaf2d4ab05acd696569f694ab257a5e22d2f2469a103911d4b52be7a2531753535314b53ed131d)))))
(b 163
(b 117
(k 0x20a934c42b4c2ab936889531d20a55952c3454262ad24c993d8b58a8961cd695594f0913584a1694a9a14388a6aad204912ce62ed)
(b 162
(b 111
(k 0x1294f4770b33aac2634ad2cdda54a5e9c8257127924469bacc4a395631a7240bed2d15a488a74a96e2c2ad47491409525a8ee6184a9a54b26e5f17)
(k 0x26aad2a422d5a3a8619796a558fb9ca9c98966ed048c5d4e45d525e94ac3))
(b 152
(k 0xb75394a549565ac7448966548a94cd6a24557090ee212a524ca9244c61dcb3077488b6a72d4ea23b314e4771438ea523bc266a4248f245371dc1c5164890a449fd56b9)
(k 0x1354fc5f1dd6918c8b26cb52ac8e9295ca7248cc405b5ca548122d6a4d98715))))
(b 169
(b 117
(k 0x23a619524894e849ac2bd862d857ce46b2448930cc63ad0c12d5f1526c1233916c9ba18ea83aa67f84cc24758aa4c7f9228ea2a06f57c551da99faab)
(b 167
(b 156
(k 0x2be5aadaa4f7534fb)
(b 161
(k 0x56696b51bc732ac25a9c98e963a93255a5c5668a968a221696a549155932af)
(k 0x93272a2b12b2a8283a9a94abcfb2ae7ba8a96a72156c32a4ba98cbe95739579f6071968c2af0e230a1c94a04fb3de9ab9)))
(b 152
(b 111
(k 0x1d4af2d42721c4f53c30a4c2bd5643a5284aa4498ea22f4343a04bea9a4dc40922accc4adcd453e97298e9fe2948725c24612a724c2a6165b92230abe8663)
(k 0x3aadcb32bcab2d43185650249adcb59986355a53093e4ff))
(b 162
(b 111
(k 0x6143a4c511744d0fcab1568ba6284884d8d3906195abd6a22e615655b49a5445cea43a8681151525398ea8a10249cd49b903453ec1d52a4895317a1a5a63)
(k 0x12f99a72a754c9b254a28499853999a5a3ac24ab14584824c95ac90e55d1507579458b9f6c3))
(k 0x49c25392444b5869c9fe98855d653752e133b)))))
(b 154
(k 0xb722c3e5163692eb51dcc30b943aacaf28ea19869d93b84a2e8e94730d3b29d1d1dd5628ab7244c31b4af21cb397c2c11d455fead5a95e4d922539861ff1f4248d42cfd2444c5ff1d30d56c5)
(b 181
(k 0x16304f8b85de56b929c974cd2a55a762c643ae4c35485c92643c7d373bc2c2ad4743a120775caaca924c995797b15)
(k 0x459db0b1867faf276c54f704595f434ae167f9ee84857ca961abc5f3fd47283098aaac184ad76858cad57a12ed2a62a7ba66b50b4aa55eab9157f81cc9362cc5da9f896aacc512d94ad6133b))))))
(b 109
(b 154
(b 132
(b 171
(k 0x1634ca3cab2e48108faf899a3cad2ae8246bfcb329455d8f5651e5c881264b3234a55598b4d166b19168888f4ecaf9999655d5608a8f2b4a514d50a057335)
(b 167
(k 0x29a8103fa869aab29a253474653b62c245350227a814e53b47d2f4c966d70ab2b51a2928147cc52acaf055d5e568fa5e1572f46501b19fd420fa812ac9ea8280aee9d9cd32ff)
(b 183
(k 0x4642336350966b9038c66a251a22ff1634794659a170913b888aacec8f8ca1a58d194ed012ce3ed7)
(k 0x8c9fe84a5f634a4932aca727a84a3255a5e1431f5ca230d02bd32d71ec1fc7b50bfca3b19265381cd4ad724ca73fd162928fa94b32b572204a7264a12bd572b))))
(b 117
(k 0x1478a9149353422b571a51d4645f235ae5096e45469284ab17cb74461275089569423493255a22b31594967688a3218755916ad20e562af3d47d190afb793255a333b0e21b89688d1e2aff)
(b 157
(b 82
(k 0x5514d65a52aea7a7535c23b3584a9ab1a2a26683455ae9ea944669617c734cd5a9e9aa1aa8d5347535d19232469fe2aff)
(k 0xb30569aec627a6d9988cbfd3b535098a9cca529a3aa2e49a4a3b8da2667b4ed4d7fadc3994d3f4fe5791a0b36ac249329d16ab))
(b 167
(b 82
(b 156
(k 0x156b7151a3a3207a3ad8d4d3fa853b13b3aa8e55ab41fe9632c6e8883a9fd3b3990e99)
(k 0x2953d1454f54a5bb5c9345d1d0fe9e932a383fc7d574ecab1cccb52c9419699284ea0731ed5d3b514ab32d4a439274d))
(k 0x156b924d092dc8d08fb5cb9424e6a38235fe7f14d3f9fe755b86ac25568b))
(k 0x8b1f2842e5029995a9d96e4599675133478d211269558559453b11e558d27545acc999354bd3b4f5ae55a3a0e62ae355d514cb9291f5851d4953b42516a5)))))
(b 160
(b 167
(b 161
(b 195
(k 0x14110331435590a6b148198a4b3b0a1bc8bfc34b9296b32d)
(b 180
(k 0x50ab33b254a5102ab9524a94aab2caa8ab6afac62bd293b6ae99)
(k 0x8bcbd2b4452905d4ad3188ceca3a82a8a764ec9537ca5948399d49da8eff2954d98d5c3dd4258d4d28f5107340916d72ae92aa2a694aace348a0559d73b4128f253dc1ccf7b4af2acd34e333)))
(b 126
(b 94
(k 0x11f6f9cc713b5590ed3eab294a96c50738c97a528fe81)
(k 0x26240a3e51a767b9f52d1fe4b91ab709722cea46ab46f80dd5c630552fd1cb9409ee9e82536d5353d506ae8c97d3b3dc535029ea52a09ee7f3aa5a57a84a0a5207f3ad5d2f40a5a45a16a5))
(b 146
(k 0xee2af6d5097e659d451e2e928ad22c8d2a41fd47b198a51a0662ff23e628de06ba99725faba5e14d65a04c53f92655cc547d5e952ae284a9a9a76979261f4732a5332d)
(b 156
(b 98
(k 0x40d4d0124c1ad025198b474b4b94bc25f51bb98a96c642ae6155abc55e621575752dbe4a94159d3152d4d29b47465027f)
(k 0x7155a64a95652d3143e91a4ba5a51952bf2b4b70fe21d6751c1deae7f2f6625c851ec66b4bcb915a99a967f28e2e4b4ab9fc6d28d473152681))
(k 0x466627326455ceb4d2a4af51c2ad5e51d0296850aacaf51e4a0eadf254a551c6111955a8e1424a90f573fa069ab9)))))
(b 187
(b 126
(b 87
(k 0xe6ad264974b4a512d84ccc9295a52d5cff)
(b 183
(k 0x73464af1dc8f42c23d4a539265195e468a8a044b505420e694c24af46532df)
(k 0x15720c734445694a8095e7fa222f319405320ea4090ea12942ae736fa66c66b11e5b92e4091a4c4814050b4b5420e6a12054a7b)))
(b 161
(k 0x26b11088ca52d2e83aca52d3e6e68b0758ca5b63101ab9feab1293aa4a7f8813fd2596a2333)
(k 0x55d753e52d42cab82654240b7d0b4de4aa70751aca931499404ab509254854d24cafb4ab22bd37484bf44662ff16955c812a4ff4b5422c7474dd1155d2d98a9aed)))
(b 183
(b 157
(k 0x1694c4af4bc24b516f92a5594a2ac550e2a552c953fc245262ec3aa28f95e498bf284569aa81254feff42c2964a8c9255b9fe8ba167b925574a54be3ed7)
(k 0x7fa8c545fe28f8b84a5e5c87fa84af56d2f147bcab309b1858d4b59119acad28fa648d2ae98a5a8fa85aedf2324d5191d5298494ea38c4cd4632dcbf5651f6bbdc58e3e28ed72ac752964b0b))
(b 179
(b 157
(k 0x4abb617533fd210ff8c95e84d8c5a616b1a12ab)
(b 117
(k 0x45d4715398aeeac95eed4954d0ad859025f81ae6aa3d4d4222d32d7159b995709)
(k 0x102b1bfd2d2946b8bba6ea3a05725baa6558a3cb4d71d52545c2c102a124c735c96e4c87613550a043b2dcab2bec6848b4a050b2e51f524ff2ad16df0755dd638482e543572fc8b6b956f7)))
(k 0x98cbc3166e222752a485a22954be62a6bb4f755c163b0cb5314a5be4a845cddee558c1cdd4b4858b0927a968aba5aa12dc9922dbe12daba848b7b8abd4d8ad7)))))
(b 178
(b 183
(k 0x42ca71aa5ea325794b1d025cbe8129dbe59850bdcb72043725cdf1b50b1ccea1027f25d0b2bc732cd4b092120734cb7c975245542d0256845a94971b48d5b966d7)
(b 167
(k 0x2a262d5cb31567ba9a1023fd5caf49c74a2a962beae8ebb4a517ba6a760844d534a5aba8b092d2aba8a4695a5b8aa52d5752966d7)
(b 103
(k 0x10d4255b12176a132b294fd0af64eb6b4ace97a760a544abc6f1fd6717ee60af9edcd091fd4d296af1d)
(k 0x47455dab093b4c545c205da84aae528c52dc812a4a58e876c351d1dca7495170c58ea8e9baae9dc251773))))
(b 100
(k 0x1355352f494892bc2b3217ba76928b9c752558d0213b99cd617090a11cc519aa8a24a8311f4666aa0a3adf45502d7)
(b 184
(b 82
(k 0x49c75252b42ae32659d49d9423aa12a6bb4d72b68fa4a8c91d4cd0b46612b19192dca1235aedf)
(k 0x56516755249512547526525aedf0ab8ea3eed26637cc52dcf78ea5e8fa4292a1214d9d9cc95030abd2a3faadda8d))
(b 190
(b 88
(k 0xa6afd314bcdf0954c556ed23b25204f735c1cdae90a5e92aeea5a629e83fa8509314af8e839a847516caf24d311fc2fd56629034d1ee40b5e2aff)
(k 0x205bf25084a262ab8845542732ae32ff45c1da5b1fd566b8a11f4956281fc7a6b9cc9722d034d))
(k 0x8a96f254c5174748e8b62576952e2a6bb149ea5e929257688ea4b69564ed38aac0ab3f8f4e21ac7f22c8a438464ea7332cb681)))))))
(b 117
(b 156
(k 0x28f872bd455054d4e47114592c65092af1d05097d478aa02bba1257953286332b2ae92a3256aeea3a128ea3f3b)
(k 0x4aceb2537cb30ac8c289ab92f1d08eda4ea59c2485a0e059aba729da12738a80bf1f86d5d0b113196fa3ac3))
(b 132
(b 116
(k 0x12942d3b4cd2f07d1a55e8590f152644beaaa4a16948d31d02367b574bcff3f83ba352947a76174852255f1f09c9fe2a859631d89c9fd0b319fb19)
(k 0x4c966a72bd2942d1f41d0d45447cfe47a86998af1fe3a2727f28632ff24c97a1a23d472be3e147509fd4d2cc898a8a6a3ca54e45f4a5558e8812250b5dc19ca71fcaf31a84872ce32b9))
(b 157
(b 82
(k 0xa52b49307a42996753553d18415a46c551d3f9aa9ebfc89)
(k 0x11f07fa34b294926a2a631529d0d42c3fd0d3f4fe9dcbc59cfe57a5e6ac741fe2a8e95a6a967090912f93332cabbfcfe6a85f4541d566d584a2d19))
(b 162
(k 0x14ab94253b32c213295c8891a5095989da248d4bd86770ae478b9bb8de9d8b94e4a70a55ca8695aaa9dc968e4953b84a2d19)
(k 0xb917c971bc871848930c30d0e8e9fe1731f494ff21e8e849fc3fccb6a83fe32d525d72449531c51f4752f069658b6ff21cfe37a04af))))))),
(b 107
(b 84
(b 103
(k 0xe310743cb26383493d379fa2cad25c9b021a5ed713c2b3a8d23686bd6d274ee0e56a1c1a48e4585e4bc9e2b46e639ec40e5e7e9366b)
(b 89
(k 0x3aafcc706d6393e8397c8b0755f8c24b92c3e5ae639c68393e0711cb5c612590f0313f10df215b8ebe4962f93e9b0754fc116b8564ead7234cd0fcc254902ad)
(b 110
(k 0x8f0740cf91ae388da3a8711d44d91615a56611b5f28ca1cc702f41d2e979363a97c31e921fa7e4d9274fc9b4cd1d4adf26b)
(b 96
(k 0x1c4238ea7b38c9726c1369da7e377c9ac9f1594fa5e4d97c4bd731b9fa117378596756dae4d81597ab99a43d97d5b2949b8e859d02bd719734d51d44c9b12771a668e94b494fdf267)
(b 82
(b 69
(k 0x3f45f25cf929c969f2870a77ca664b97a2926129e4ae3)
(k 0x53be4ad1591641c185769dbe5031046d2b4868704d9846e2383e459ec0bc564f83e185071d44d27d2e25e3325c9f2197c41d7a638a74fdf26b))
(k 0x1854a50932d7116c727c5688285a7e3682fe1f334957b4ed7349c4dae73f7c93b4fe0e3b))))))
(b 126
(b 93
(k 0x1f58f2d41cad0815da0e5093a56c3c275325db0c44cbe2931349d2b22e8789e95e4c6a2ac9ea3687ccd1d4acc28c913264bf25889a1d1b474e34de7675)
(b 87
(b 183
(k 0xab2049d44c9912c46d3a52902f931c294c2ad)
(k 0x44e0f371578b96f2f31c2b6069b96e4704f2b53abd14a26e9d44c9e8e927475374ac812dcc2f90529d65ea298e5689fab45b94a7ecbcc70a59ea0e56cdcc2ab))
(b 96
(k 0x9e2ca3c670815ea7c14d1e4d9d4ad0878dc4f295f256856558752b6667b)
(k 0x1427b1364ca0e871365f9568f2b412b43b15f22950256a5a5e93e6704cb161e5595a4fa8a509966d102264a540c534ccad438f615a4cb14cb4b5330758394ab74d89ebe41a47530ab5032ed1e79))))
(b 112
(k 0xc30f44c671024391ef93fc9f22617e7d5665a439023aa0e4644ce56c741d0f369494b49f4950f1d4ad41dc62848d12441cfab71d4bf23c14e9221a063a12b4dd0e25a87984a68123df297)
(b 98
(k 0x1332a4ce7b21c9b38c1edf2639564f90ebf1277ca5655856cfc6741cf949d194db14292814b4b76390e97)
(b 168
(b 70
(b 194
(k 0x61be48b31c9732c13a7b659164ba0418f1d9e95a8383d91f7321df2a9)
(k 0x8da64e325ccb15927c752b53285a7431d567c95a2b51e4393f4d4ad62aa4659529e98e7f8a55692e87856aa46123681a629d25e6a81))
(b 56
(k 0x524312a479075a49441f56e3c91e638f661045a651b6292e47a264e97a0994db1497276b20ff62a65071d4c7a49c42b23d62a663c8c2116a53fc7543d9631cf95482faf52e81)
(k 0x9505f4790ea91d42053e7c95a9d095638ea2dd325e95a1849d2b4ff1d5028b)))
(b 189
(k 0x2043a51e3d8cec508f7c8ce4fafc3d83d0ccab3e51e468cea90f647a7a2048f569364f84dcf7334958356ce926cce9d20e998a4a0f1d42dd224b0743d56899f28b)
(k 0x156a69fea925cc30c38087caf53787a068c95a7f8ea85a741032f475654cc752ae1e969febf)))))))
(b 155
(b 103
(b 189
(k 0x31c9e568ea8f0409a47d4e9661f552296d738d0a6f0a96397e13e2a569ec4552749513266f63a95145499a59ac2b5ae618a92158e186692dc472162a8b)
(b 164
(k 0x5cd1459513b3b06b7afebbccd5952d1522656a5a8acdc1b51a4293226ca56bab230a4d984851b5772f)
(b 184
(k 0x13d15b234ed372ec4ee2e9ba4e19f85ae66991ae54b)
(k 0x4bdcb0b097dedae9197250c54314d622cd72849722685568a109d25e7a4589d4a9a4b70693792e3d91635a158e116c525cbb2149ea168d893ded338bb5cea15ce31bc4124637942428f6459a57349))))
(b 111
(b 112
(k 0x26e3db8c9f26c15d0207d89cdc5f2248548d2e5dcf72d2ccc52469988e74a264b9868f)
(b 98
(k 0x5f0be9d4ec9b0412392e2fa5a4dc4cc523c4dcf68aa1e4793614991d3d3744e5a6295cc3)
(b 168
(k 0x5cd2353d334ac0de374098a52d752712b40ace99a76bb92b5253b4ce9e1bc979395cc3)
(k 0x2065b1b13585a275b2ccc306f4091e5988f204979698a8993d43cb33148f087a7549b2a270b30c5652f87a9293a0299cb4d323))))
(b 87
(b 126
(k 0x4bcc7265174a46705952a7a1d536479323952d5698e6f149339364c95abd29296a2644c5723d5a4cccc56a463a9494b58e5b84b7273749e2a97)
(b 84
(k 0xc723c23b1eae8da2b91f490c74e8af2d2644094a3a93225c752658eb718e4c8231bc974cce923e3b13)
(b 168
(k 0x27e89a0291a9e9692e74a7cc50c54ca7a3a94aad16793a7e62c54254de9997a18a9534986c7)
(k 0x21e9ea5a998cd1311562a5a89a7a4d91e6f18ee918a9493d8993209989b2ca92748d30eb2728979689aa04c723cc315c74b148aa7b1312e63cb4d323))))
(b 95
(b 166
(k 0x2157eacccd2311d6292e9997642ab49992ebd9c6274cb2b4c58ecf427f5b25e3a9197a35a3715)
(k 0x25cbf0d25095a3aa74811ae4097e35ca5204754e93349075295ae4b84b1d50a4f9425dadc528ce5f95a4f82465733afd1a7384b95d7640cb4252755151513ccbad92f2854b4a5172edd2c5))
(k 0x2663aa3c9f25c85885d7d2f4b64623c9d45e7e44c48e929fab29aa74bb4b4978e889b1c4aaf42ed139990a5eddc4eb2e284bb2a48599cfc97719ecc5)))))
(b 171
(b 95
(b 84
(b 51
(k 0x11ad70119e9f250c4cbf1ace909ebe4461a942359d2811f28995a524ea5d97eb70ea7c8965f93e8f)
(b 35
(b 61
(k 0x83af4a1145833a4b32fc4d53a9f902102cb2ec99a4a5a59d154f6265f96c5264e5da46bbab69aa6ef9)
(k 0x4f16ca48f6278d68119d2d0811ec6b1b89e0f85133a7435865a044512c992dadc04b93e0d8d2d8d68f))
(k 0x1131f46b3a45ba7e4b040a5e265b9d30723c4b8b6408aead0574bb5e54d27524b6bb8f6f9)))
(b 93
(k 0x9bc4d1515c9d23c8d22650976ad2fc23d769aa26f909d7c96e8a95a4783ec4c8123cad5d94c750671c4ae9e95a3a8bb1d51e45c795b82ec1ef945d3d1d50243)
(b 120
(k 0x20f49314f910d19159a498a8ca1e4ec5cbf1133c92344c434091a3e96c4091a4c9ce8389e9b54939d1b56626d7)
(b 183
(k 0x2fc9d17e45866226f922cb32195c2d9ae4e966458665d89e8f)
(k 0x44cb719ce30f95293246b1419d763e91eb313f19e2a9aa740f93aadca526b1343dae3c57e17b315ed17285134e83388c4312c755bc27f07b4a469ea6a97ba444e929aa46f962a5a61)))))
(b 87
(b 175
(k 0x1522f1ac953849f3e4c52b42f7162934f4dd135edd225ec3d250f4dd7bad88c4dd5b4b66a9f8e963cf949d2f4de9253)
(b 117
k0
(b 135
(k 0x526ce230b3cad3753d0a54af53f14c9709ed5b1e2b90247a2644d2e9682f10c5258e40a264788ca7429535b)
(k 0x56c2b423ada56538a67cadc4feb6959d27c92ea7a3c29cd2524ac837b2e922311d3a29856d2b4ff568507d34b5ce914e26043adead6e13329b5d31214af37))))
(b 79
(b 135
(k 0x10a2305b44c434298b6f2b40a7d24468540af4532564785b4eb169d90b3309b94d8e97)
(k 0x27e258cb2a53f1191f731494fe2a8cb0ea797c50831d0a234e94a6592f37102bb98a89a669d9f28c9732753f5de6e0cb40887495752d3169f23))
(k 0x792151315c9d2ce058b637a3c5269e29a5cc5))))
(b 179
(b 87
(b 59
(b 175
(k 0xa6c5d3d08ad7ef67c87cc5e7f4912f2d074e7d15afa7f13089a7d454c6ea2b597ac8bd3a65e5c896a6b0b46c993c5f214d24ad2e0ad7976f59f63da357d7b0994096ebda26e909a5ba5e2b57)
(b 168
(k 0x16e9912d6b44d3555c5696e939f29789930c972b6ae89a1c9aa66638ea5e9d24b8b71d44b2b4c74c8b6b1d594f6275f)
(k 0x15916d0f44d333e44e9323c51b4556e33d1b45549314d33113a25a97274b785a524c8b4a653587899ab49726626d7)))
(b 43
(b 168
(k 0x89b1c22a991198e25a9296a262955b5f09944d7a4495a52b8c3162a2055a72a5a8999e87)
(k 0x8aadc7d204ad33caba7e8998a639a43595a2374d4c53a2b91e1e30b5b9ca2dcc331d3f968c4d6c9989a141f2a52b61662a025b8264d3598a88acb626d7))
(k 0x11756a5a8123c4490e56a16719fec5063a14d785856b1ce52962e3a9feb70abc8d3e4a9722af234fd5b13)))
(b 111
(b 59
(b 112
(k 0x15d2da549f0ae1312e9f441524894095a9730ca70b645cbea5896899f28f)
(k 0x408d29d2b4a72248d25c3c902449525393e4bc5c276aeb5a262b857ada760692b495ab9ec8f56df21313ea04c31a45744d2f23))
(k 0x2340a8448c8e8bade17a669522433d02929127ca7c1765f2b85e1d90b1a4b3154cb2950244a5c9195a214bb28450902ad2f99e8f))
(b 79
(k 0x31d3a4d4cc970cc12abf314a65391e5092e5b1526592e8990e4790c63976928112bb4d5f256a0456b14a123e1e9189d1a48525a4eb5ca13161612ec7294853162e17a9f07d4b9424a95242b1e26e3)
(k 0x4bb1cbb2647ca24c513e2af237ca5f492269fa465d92eb7a772512e5b9028993ebd))))
(b 87
k0
(b 187
(b 59
(b 103
(b 85
(k 0x5ba8c551345cd706130d2e54c1cad)
(k 0x7525c6d2a42da629fa069ea368b92e7d070c56968da2e898f64792e5c94b2e4e14fc5e67e9e92e5cc56461729d1bcbf2a4b325e6e6922e9ea4e89a4a81a6e52636e3))
(k 0x12540d1b25c22733b392e27f7b20ed7a2b234dc91a6e4eace8a96dd27b13a0e183be6467f92e80a068d82052e47d7ce38b87d384a727c81a628f30d76b9))
(b 103
(k 0x8d9a60644dcd2544c5fe029fc8c225723d91ec5b8c41c5e8707b5c92e43874cd54983a0737)
(k 0x4948f22483c0c44ecec59f212a89c8d2d4c4ff46d174fdd27b0b614225c4d2312d8997d2e38d8b5cce9478f6b9)))
(b 103
(b 126
(k 0x439845b1bc6d4f4990ea8f2349e90e598d24798697)
(b 112
(k 0x5f912549ac0f512185521d47d5fa1c6d2e4408d221f153ea3236a5c21e7d2d8da4b9528f)
(b 70
(k 0xb3279acd92a48f13597a2a8397222abf2a4b994cc49726a639b23696654a0e18f294f52e14994a3c974557323)
(k 0x22a5c9f475234b71029721c4692e4d91e13a7d1d5320eabf2b5333fcb325c3eae50331))))
(b 95
(b 112
(k 0xb92dafc5f9f29735c6d0409846b1f62a8cb14b70999b49787a0e8f)
(b 126
(k 0x13d08191c55034651b3148f264b320e4cc3c4e9026290743d0b9e9292663675)
(k 0x27eb711b7891e3a93b4955c4e97f2d2cc6593209acb1849720eb9408ea5993a2fc99274b31d52d097468f23aadc6293a26af92e57e819896c5c8da47a6a62a528393269)))
(k 0x2dc9d0c79192e8f2ecc5043e467d4b8de53a367493125c711f53a62834c3d0b46ca4a16928abcc55d1a61e8dc8d014651eb9)))))))))⟩,
⟨(b 166
(b 164
(b 171
(k 0x15b0bbd471aaccdd6353d3f09bbe57650a2a9f8e22a91a5693b6933c2b2975d9067caa4b79529ea3620cad67aa23e53d2b49f23502cb)
(b 179
(k 0xa7d453d4b56f4fc5a67ea0aa6a6a7229b790bb96ce52329b69ab99f150ae4cad2a78209325bab9061975b20e7f59)
(b 175
(k 0x4f6c6a7d14a78b9ac7156adb563d975dd872b34fc5b37511073f3a5572a2aca2a56515a2a7b5b)
(k 0x2b6afa32ac9f27ecb5250adc565b3f5a51b4d54f050e153d96a36b983ec55594f51b2e5693e716285593e53dada4b37))))
(b 179
(b 188
(b 171
(k 0x181a6dcd3f5bd8f5ed53)
(k 0x13f5bc0bb514b56f9ba027ea462175b15cad4d41065a36a5cbdafe7c15f40eacb6cfb2621d5faba7e83106a4ab6173514b53f8aa6a25a975681f756b796ca35e85c9f59f73))
(b 167
(k 0x14d5b77aa9cdd3f0cbd44b629a5b35c8b4b9d239ad3575ec179ccd469a6ba92b4af69fd7c4b4a68cabe9fad28ed6c27f3778ad20b95dd45557f8ada5ca34fcb996a3b6f)
(b 202
(k 0x7553d7d25456e9e9ca4eaba7ea8d346382ecaa97569072d1374ba1651a7e137adab63a4190ef1)
(k 0x96d04854e5170a65e90a67d341d59e4aa4a2ae789769238832d2a38d3432c734cbc4cf4b58e12a412a4a10951eb3d721494ac5d3514240cb44e55265a3a4bbc55b75))))
(b 194
(b 188
(k 0x1739bc55ab4d55b54d4f2ee9b95145edea7ced7b2f657ea2ba8f9676c6a2951a7a7f2316353e46c7ab6bd97b9faa61d4851b4ad33c952a44ff7a9db2edf1d)
(b 148
(k 0x22b275cd774fd6f55d4f56c5a54fb1ab674a7f2314258aa27494737)
(b 156
(k 0x13b4651b5a5174e53f49c9cad29da7f15)
(b 92
(k 0x1f315495070f9a6a6e5ca2a8ba0f9d56ca6ab68ba0f4f1274ee9aadcd411530d359654ab71d)
(k 0x22a9b92345dd27c88ec542dd369d94692a04e904b8f5426b96ebb0dacfa69d44760e7c923455253e5275a492c1d35476fa8b867b1c8ec1c63952f911b8eac694ab6cbaae9fc569a85)))))
(b 184
(k 0x5a64eada772546d1d15bc29d256842ca60e8e90b7cae68dcdc55e529d842a7ecf8e9fabda373d)
(b 189
(k 0xa7a0d5b15b5688356cf1639fe252cb8395b7ccdc41e526595a8599f2509b93379508a6c75972ad5bb98b7decf165c833e52d56f0a92c54ada6ea995a9299e8aae691af65cc5be2a41b2d775ee3b3d)
(k 0x12549c8da7b3b2f55754ce9172838859e8e931d592b53da9cdc56e528d8b1c8d7b0b1ba717535bc4a4e9a2a835b8aa3a2de8a9734552e41e2ce954425e5aa290a56ac75b0a8b1de296c766f19))))))
(b 110
(b 76
(b 120
(k 0x4e4238b7293e440e528da2a2926183d641cc562189e299167489aab52946cb6811152d9d2cf)
(b 84
(k 0x4753f83d656913555ca4c75251b09ec1e6b0b023905ae518b681264cf)
(b 156
(k 0x1325b22c9d)
(b 75
(k 0x1714fd1d41c27b2941daee113a838969bd242526146d0b204cf6b93b35264084612ac816b98a6787b5d)
(k 0x9eaac9ed73149aa169d264a32629aa0ea69c6217693e5356285594d464d4c742d3a21c4b17c473f48f33eba61)))))
(b 84
(b 118
(k 0x7146d254e5292044c9023896cbb24a94a36e3061a49e29fc2ccf)
(b 160
(k 0x9b8b3594b43d0b30b2b503495391763890285a533f0612587b49)
(k 0x5f51af43d2ad2d4fc5b4642d835aec8d3a496409325bd194b53f35cb3150615d99e6b91a85ab4525e296a36236f10443d2ed2d9aa06f9)))
(b 156
(k 0xe24cbc4e5079a487abb234811769f08178ab44095a468fa3c8e307)
(b 148
(b 75
(k 0x20f231279ea6e50c5441e4e9bcd43ca4e9bc644760e8c93e859f21329d2a4cb8acfc25e2a8da4a9aa5267a172b)
(k 0x2ea5ca12641f2c525ca4b1c59309464fa0422b2b42d2e519f4ad27407b1562842e9296c55294b9465491532c5b28c9d9f9c45c67a96a621311e974c7a4830c1ccb27e6a79))
(b 180
(k 0x177492b4354d44f95a5d88a9545b1cd8a7195b4ad154580ad64e74d48d4ed5c1c58e4088aa047d5d91a9a95a838a4c8cab4d52921c0d679309423eaec8a97)
(k 0x5662a859ce1ea528098e0f47331c612a63a2a43d839174a51b2050b1153891a7386140d64ab11b288e28588bbe49f40a5256cd4ab3d))))))
(b 117
(b 153
(b 179
(k 0x5196cfa91a4a44d2c26a89b79cc85a4a4c93143cbb46ca65362a87)
(k 0x2d28142d23474892770314b4dc6c4da1681a0e9da2e2b6732663a26e462544ca853d8ad240fb4b9882eeb68712cb132c2eeb69b9789e8d6bbd2d534be3b0f))
(b 103
(k 0x49c87ab692a7a3acbd1b4ec4fe7a204894fe4e87c1d1927a81a4a8cb1c38942448e63eae41433f1acd2448e200150d7d194fce652c731d5361035f464c726441cc2399333f4ecfb15)
(b 203
(b 167
(k 0x5326c07d3639a3aa12542ba872d8ae39a464c8967d)
(k 0x12f21d593c4b931c38c87979fa399371704d984ea1998e39c75231035ca564aa5a3a98e92c649f8ea469325d83eda49b32ca99789b4652309b40942bb1c5730f))
(b 213
(k 0x12f2846b26c10e7da58d64dc5438e3aa5a767e9722e4bb1cc99958264fa25a7e11d2c2ec99509cd1d3f62a47)
(k 0x40e5f4b26d3f10f2b0fa4d84c8f50e9f89639c5420f8ba4a0624b8b8c98b8aa7e24f539589ac0d0f27e67c8d1927e8ea3325117348e68ea332b11dd7ac612b232ec99286beb9aa6abc548f83)))))
(b 103
(b 111
(b 75
(k 0x8aa6e51a4e8ca840fb5f8aa4e21ea12b66e47)
(k 0x299d47116c850a623816d2a712b89aa549e2ccad524893846222aa12cea22544f10ca12cce316c9720e599c29a91e6e69030b84ae454b64084b4c2bb1a48d254c727471299127d))
(b 118
(k 0x1b47521427827d253f23c57429164b9a4275b2429f424ead1184b4473f8aa368ca4a3594e73)
(b 126
(k 0xe66b284fd23d2f4f410a874bd768a8d25910a83013ce6a1208598e6e14490647936752168ca068ba2a879420d33d45d494b50f264e52ecc2ad)
(k 0xad4e9a43e8b34bca3184ea3695a3995212920a4e8905461f234953b1089acdcad4964e818394225a611b4852cca98aaec83))))
(b 96
(b 118
(k 0xa6c5d3d21650a372d40c92a16478fa30a145a62e8aa069292b85ab48aa2e92a644a91b4b50b1d4255971dac9424551b45d2547602236bd104a12b5250f93dc750b9197340d0b1b4417888dbc53349)
(b 94
(k 0x102752c40be5b40ab48f164568e23e8b22b4bebd)
(b 148
(k 0x285524d8a220a92b913656a9209e5f43c9f5249b5e84dc3cad3a4f94accb5457281)
(b 142
(k 0x22a712149b21cad12b8da2e92a624b6930143c87a3a569f215e161f29b2f63735)
(b 136
(k 0x858ea612a44a9c49b1368a8eaa11448aa46bd0b31d54229b154f5598d88adf5852c53723616d7)
(k 0x17a811c52d1d426dae2c427aad2d93e2371d7cb2c08c9e4a8ae2f87488c5b5684f4dae42da3a1e9254f91a1c25b13df251af50335))))))
(b 82
(b 187
(b 184
(k 0x7527d1b45d032b44a56654a0c26f07adade8d8cb419d2b91254f5494dd2783844da5498ba06f9)
(b 160
(k 0x32cea4a85659675ae9fe96b84495963994b5d9c691cfc1d36f25c555d9969e9f213d4192acb2e56925e4749)
(b 168
(k 0x4a5594c4d94f5710acd76da67a9eb993256cad03091a0d8e5d865cfe2a7c8cb454b93e6b349)
(k 0x14d4752529b03564f92ed2d3fc4a59696825b8f2dd5cf912daddbe56197254b67e0f992b1d29564bb3fe9315))))
(b 180
(b 112
(k 0x8526e4e61e70a4aa4c1c1cd463387b1510ac710f14d2e59be4ad05f308e64d82ea1f394a4fab9)
(k 0x285072f535564f12148d254ad09ae14c27491a50aa22aa6e0d3354ad66b911a348fa2a8e63095a185e2c7))
(b 194
(b 99
(k 0xcf38c87)
(b 143
(k 0x4297c9b22c973e51d083a2c5b91a52959fe8da328b894db48543e3a9a94d43df2cb)
(b 176
(k 0x2ecb92143d154791cc8b176a914d4ca528ba6a8388cd749547646879fecb)
(b 198
(k 0x172bb32d3d04d96d729531c32d126392af1)
(b 66
(b 153
(k 0xb9534f12a4c7254839e28792b4766acb)
(k 0x576529ec5d0f27a369c70708571a7b350b6e0cdaf1040d8e569b7068a8c1ab6164553d6b93d2548543e3bbd031f076d254ff4f62e8788bb1c83254b9a689720c5b8386d42de393))
(k 0xc725d152b47520cb91235cbe41cd3263a7ad7))))))
(b 99
k0
(b 201
(b 179
(k 0x3c49491b2cd295a4f9a69ae4a67b154d4534f1c2ad29eade73865be4b39a8f932d3f10eb3acc3ca6a3667a62948e643a7a14cb3224732b66b170a92fa4639a1e1c2ad9a90f0b)
(b 167
(k 0x4f50f58ce95450b3e4b34fc386637b19748e1e9eaa74b)
(k 0x1292169acdce926aa6a06599e27fa0e748f92f55b2b278a9a81985350b671a344dba61f2f1b285a2e8dc9c41e6e5450b53ce94de6a8b8624c2a6a5ea09c2859d35b87a7f23)))
(k 0x214b32b6599d27ca4eb9474d7))))))
(b 89
(b 111
(k 0x20c15a75214c24d8f20ea91d6c83348fb0b1543cb8c33cfab31cc1855a3c98e17d234a8fa598a11e5768096c2630791a4e1ce5687a3656d363ea06f9)
(k 0x9fc0cad1329ea5a2a887c7440c622588e4c9d52d3981846956c2d1b1c4514a4bb15acf13d0ad721e21c7d1d49e42d0a7f82d9f59eb3039d258e97a7641dd20f8434196671839d25f2a9))
(b 75
(b 180
(k 0x4bab48d39d594d43f21c513c4208ac9c4612852b568d653b1c082e13e95a08a97043e0f594b9f2949848514512154d943c8a95a87a5d42bb)
(b 194
(b 98
(k 0x5d1721e95a838aabb3e4c7062679769b93230946750aa518daf1)
(k 0x795da9c4717c7126c1a87a388be3a98e23a649708e1972b25e2a1e447839c241df25ca2478a0e7f8610d420b1e7a42ce54d4bb216f1264ff958309d5c208a9935d3d39d0b2e4bb33c8ead))
(k 0x449427545483a2a9fa06429735b3fc95a7a67a0e5ce3a9b90333e3624b3f45d4d3fd3d8adbc95a2aaca7292a06f9)))
(k 0x145673512e599423c8a29492a46c8c50bc4429e23e92ec712e208f24a8aa289b25997225c511851531cb912f293e93605cb84827d26d42bb))))))))),
(b 111
(b 175
(b 82
(b 89
(k 0x10f4499e9f0299a50a3e8b4c2d4d44c7d53c56cbf353e4caa9129419a2a1)
(b 59
(k 0x12d65e2a9ba1e7d52494a1ebda229da028bcf42d6834e9124a9ce4693e4899653bdc1ceb313e3ba74a929ef71b07d5492a4e84e9a519539a2458a8abe5b4652f1bc85d1d114ed3f2b)
(b 69
(k 0x2329234a32a6888cad3d3dd1b46652b344c0d4d23eaa4165068d8e225cd1149958b28d9128334831bdcee42a9456cee118fa6e8f15654d5251b4f62a0333498c835382f20ed69d)
(b 74
(b 169
(k 0x504adca5374d53b46d1549539133aca528a9735b559a8a7313)
(k 0x399dc6324cd10693ba0c6b15b7ba52a794187a869aa4a9ed4c2ae1e9aa7a8aa5292ab29c8b4d35594a53989bcc0bed14f81a4ae278ac1720c450bc930695997d2f2b))
(k 0xa11420b6a13bd4c6b20cab2a4a7049d25ce94a2654bcc216a189a6aa5a5a7bc6407e835390b4b8b72b0972c82e284be208de328d61bd4e1ccd154d3d3744e9c6a5bcc56dee9dc64ee85)))))
(b 142
(b 89
(k 0x498eaa1254cb234cf2a491114465ee6ea377710f3992650a328d94e48a753528695ab6879870b)
(b 74
(b 103
(k 0x63d5f55d150eef34440ef5b7ba36b9c653d)
(b 96
(k 0x5e43494a87d251b4d49546454e4285a368c92b2962e9ad6414a931a61e6192b51)
(k 0x2949f24e92731264a82b673ba9a53b4ad5925622a0d4b1303aa4542464107193b92759535395295ef70695292a508de3390657952dd)))
(b 69
(k 0x12a41d244ad3a399ba35852ca5eea7a251b)
(b 59
(k 0xa9274a72ccc318430d564f8be5494e4995e9aa2429af74ea368ca5a9ea1691)
(k 0x44e9285a249533c5b6567ba447b8e66e8b6a9a564669685a8455e2ab59a24894e454a1244cf1aca9a992622e733750f44ca924de61435b24d3b4554b8c89f1154b1953544d0b2765685)))))
(b 100
(b 74
(k 0x1534d4ad3b50d352545cd2b9da9b1319c1f8ee9d92633aa759153baa926ea2aaba77292b294a6e9da3692a2a2b694aa3754e5915662719)
(k 0x1494199c7d46cab3741a54e42a4477115289494acf72ae16488c33dd3553d2b1570b94a242729594a2642adaa284fa33134a616a1))
(b 88
(k 0x1dc890fa3393a8da5646d0b47aa4cb1c412f0b27656a98e279a3214378c2d0f4651ecf11e1ef193cc8f42e523893aa1)
(b 148
(k 0x1151159da164565289a242af2b4f84fa3d2b8592a55a229115644d0b47aa6958ce2630b1578ac6ccf34aa42a6ab4acba27d291a51ea1)
(k 0x23c95174611452946d52859963a813f6d4aa925d0542d5954d214534e24aa72859d54313))))))
(b 169
(b 166
(k 0x13b45d2b1a49d24ccb2545654d95a2a87aa489117ac8fa3a99624d0b548acc5cc8d352543d2d40d6c2574d3453b1de6e79896a4d4d4ad3b4cd458a852d45454a54d0a5bccdd0f4b6b6a1)
(b 142
(k 0x52d3b1d42ae1e94859ca5ee9da4a9699e0f755ca52d1d5435b51d3515b99acac799aaca8e9a848aad47564a14d6773113aaaa5614a50bde8692a8e96a6e9a852942f733d374967717)
(b 100
(k 0x772052d1c4a91a49109a965292ad611a4713b9629592654d3481a1654922b6a5a56656b0a1e92a6e94c5c52e5296a369ca569ba76a1)
(k 0x2f34d5650b3dd2d11267840d674d2167bd6d2b4942ce169dcc4cb46d3940cd4a114d54a5a7b92a658b35344c566f72032d4098729))))
(b 157
(b 179
(k 0x1314b5414d52944ca50a194ae69091e2865a7b850a06274d)
(k 0xa09ed4a9091e153172862646a22a9ccc1431758d0c934a445d2da68832849378839a84af8996728653151152469a4994a5091e29a8123e534b))
(b 167
(b 166
(k 0x52d3429b853b94a811f4cb12b5293b4ac9357a2497a7699a8aa68faa90a9cac87cbcf14cd292aab6ceed20e7674ac1ddab2fad9530bc7127493a6855cc63f28d534ec1f4f651a4eeea1)
(b 148
(b 98
(k 0xdd4ec13e73b3a5e5ac859d906498fc2d90aa593b2b13b3992b4ecb64be162a7854c53350d2f4e9ec4a6a69d89dd0cab4b4de5392e978bea3)
(b 196
(k 0x1cc6113b98aa64eada54a44ab525290a5a4662131c29dc7d4e99681)
(k 0x1492ac9d4ec13b6997aa6a5a52931ba54a569699e0faa922676af19e4bccb4a473355129289f224ab1f4a961840d455f122408ef535645952252502acced3b31)))
(b 178
(k 0x296f359cdd4bd2b07399906284e7234c637842acc5124c44a5aa6a85036b12b52952214a92cc95408a2469875914bab8a63e94b354932bca1446a613f5f798a51f4d528546ab)
(k 0x2de41dac6313a3b95e49d6412657daca2528de4b89ea2f694951b4ac194b6bb8ae4093a97124ea0d5bd94ca325caf59d573b))))
(b 165
(b 166
(k 0x5262e8dcec1a55273902294e714a811d62f2b13b95a6ea69e6979ba99acaa1)
(b 148
(k 0x95a4a55a5257d345263694a56a1)
(k 0x494854cd2b12bc7a665596f9acc43795699a57172bca126a5556b4d4ab8b99a244a32aca125d2b98cec08398d2ca6cad17408a5204cd9d82962e634ecaf52dba262a5942a9a8d333cd5729)))
(b 153
(k 0x17346d434d53b25e27b474c55923d259da6b1754c2b67727e66578931842964aaca9a714e4a68779b9266aa04294f6428ea78a9aaaa5aa19dc4d03)
(k 0x25f5b0566b74b97a630f25e95a6f174d52510295a6e2fb2b295434f4c34de1692a43292a615952a0445cbea92244fa865713)))))))
(b 116
(b 142
(b 98
(k 0x147490759093f19119a5a469ba92799530f3543aaae4ec2cdd0dd1ec871d5464f83aa8d571105d968e25493e5993a098a667694abe7303b9da5e96a1d4621c9921421ca2a318c9d5594f15)
(b 175
(k 0x13252a2a598b642a5c8f3446e8e216b87a2b4942d52449a29f10b4e9eea711190a361529f20c7d8794b858972153f464b32749eaa62aab)
(b 84
(k 0x9914d3889f4bcf3a49570f29294c45393e40c3311c5464b94e2cb214c51911238ca5571528f0b)
(k 0x2529943c455568e9662a51946ca72cc52ad2a494f153e4d258cfd11045556438eaa344966348dd2769c9964f94e5992f154749d3dcf943c2af6588929595575d55d8aa8e7cc6d3331))))
(b 148
(b 98
(k 0x7b2a4948991d62a85a5e95a4e87a3a7c91ea31a4a713254aac9d)
(k 0x22a94a1e991568d88daa4a78aa528ecfd0b094c5546157293e50f4ca021658dc551d5481ee4253c55011a4a948cc422aa942d3e2454e0c24cb4487a36a925d5723))
(b 178
(b 94
(k 0x2854715195234751b2c4b2a3c1233ecc525888428e6d14ec91aa4b30a9b2a8e2aab14b98956147312849f2aca98a962dd0a190a62a6a46244834aca32c4519974b486325352f3552128e2ef7)
(k 0x454692ac893dd0b164611dc3ba028883bbdd153762e85a440e69122d3e1645d42c614b956a1))
(b 100
(k 0x99d6522a0c5d0b28403ba462ef7ac90f50a2a92a7285c651b0d2a49227baf250a5a2932f43e829ca3685848a7ca73346722c7909746c660f49718c8348916770714f956539a6b323)
(k 0x1014843deb317475255a50f4e422a7354a1e4794e7ba7250813f15399c4a155848a74f72aca18084bd653b2c53928487942ab23c6450f4c4b11c52332eb250a96f78cd351b)))))
(b 108
(b 142
(b 167
(k 0x14d14d918c6448ea41a761319d96ccf4b8524732326487224752463aced2651a044b946dd091428d24c912ab08bc44a69d)
(b 165
(k 0x2531d24448d9e2754148d3b4a4ab98d2c20d3e51a76579bb2f)
(k 0x57646cb8da52449428e922f752541535394f535081335895d5617b93b170a5c8d2f409a250a321d48152c9f2748767c3c47523409a30b)))
(b 178
(b 82
(k 0x2ae8acc59140d491658aa07391494acdd0e62220c9f29c932aca38aa2e8cd345f52340517a48cb40e7617d95a4715405112c6ae6ec941272b8aa1688942115b2cc5aa89)
(k 0x8ca5e50bdc911152ae76c0aae12e4fc55ba1131946d2345dee99))
(b 100
(k 0x92a2e813dd0b10fac932a59f28aa4a54a364ea7248a1644c8c1dd028191292a722c5228d840ceda265c64a1)
(k 0x45d1d4ac2b99a9d829c450b4f94e55c8cd510b6a99e49a369fa2e91a7265c6422b57a6898c551743cf724539286468d84093a38d35394d5650916aa728a9a2ab46c8ba6af72863299))))
(b 107
(b 120
(k 0x7cc4cf1226a527d291d48d04ac4d0f4ad294052626f13445013c50a8121e1027b89a028c91aa1)
(b 123
(k 0x9dbe51920692a2673a1e8ba14790753e62e8da1e95a3a202ab3e53b4750f42a640ea9b3e5ce29b0126e521d51d4649f4cd014ae26a1)
(k 0x215297bc65132948c9328ba228da16529e280814cce854651720c9b24d029d085948ea529e249a060eb17234a52152939d2d8ca448ca3a8ba2652890c04ab4ed1942d0f44d0aa9)))
(b 103
k0
(b 122
(k 0x10b3ac75110a981a469f0a98dbe498a5a3d8a15252d398a91d49127dba51c54474ea49ab64483da749f23c757c93b27e2221450a7e7328c1d4b6dd0939193e439463da762ae7)
(b 166
(k 0x5d29636208a2a912b78a1e52a244f8a22092a3a9f22cab2354a52550f8da644f8f64385d1a4d57890a0f69f3e54aa1)
(k 0x11b4542771b8e91b2847306950a373b5662af14444ed3146ce697a4a47a22e74046e8895249588e2db74a18a9aa479ee80a2329))))))))⟩⟩,
⟨⟨(b 124
(b 175
(b 162
(b 146
(k 0x1853cacc2d55a12ab527c8715c9350f1b3515a2b495244a4a0572ac9872d09f48ab23484fa44ad498af564ad5c4552356a06948af4b52e4952c50345)
(b 116
(b 192
(k 0x10e468ee479072f18c286a943839a453e18a9448884a86a905c9946d048822a8ee91b892a1f47719479294732dc712e4208ee28cca2aaa6b293)
(k 0x935b69297c1d5d04bd3eb94892a3c83b9229794a4552f43dc5070ee97d65532d))
(b 111
(b 186
(k 0x1499aaca7b83ba44a9a2b52ae8849ab6e194b329491b89f65692b8f25e5e94e4b4b3294b12550e2a4a5255595a9f75b)
(k 0x5aa7628a811d49fa1ab2a8e745260ed8ac6a2cbd2d25a819ee95a8e9ba76848a91f4ad2568b61))
(k 0xa92a2a4a8aa1a6e61145254ad30ab20db45235525b94a7dce44a93e9a94a7b8ea3da5a0c35d056e844e4a8a9184ad2dc391a495b0d151b02cf3f59548c2152c5294ad2dc951868b391d52709))))
(b 152
(b 146
(k 0x9ca7d0d2046924c15eb95a92653a4295082a4eb2b8a8244a4253922b3)
(b 186
(k 0x2a4a527d1d1d417ac51dd5f2d57184a4c8708f8897a5295d041a0c45712bd3e14ab14ad5323c834150e1dcb32a4c920ca55aae482a1a185264f94a5aa82a7)
(k 0x2229f18c29d028720ca524caf15d45e8208741c5d525794a48a8aacd344d54e3892624ca7ac953204b5296931d0c244a06838ea90af20b5a6cd48129c4d0a2cd5225aa26b309)))
(b 167
(b 146
(k 0x9f8da555920424d0e5ca42a08b95ad14102914f9665796256820d2ab92256b2d)
(b 161
(k 0x1dc24e36bc9f6a0a429f4e486828cef7f152a2ce526409f6c52e5110a2a24939c9027d8eab5)
(b 116
(b 186
(k 0x15257a1ac5048cb54d1fa36a2a7cb2a9aaca7a8dae27d8da24e8a87)
(k 0xa546cbd1458da5a9f2c4fb171969f613faccf46290ea9d15718da2f43121ce9e2b8a8a126c556495294b114a1e90a30a1e374d))
(k 0x8caa687030c6cb32a4a52256a409620614a9535b63c57692815050f4d11147d3e159529527ddbd0e1dc7d224514a2952b56b39))))
(b 117
(b 116
(k 0x2f70955d2faccb5034853d534fb45d1b1228da723091a348426f2914e40da2a82522548ca34c6d2745)
(b 101
(k 0x1414fce51b534573ed1d4bc9c81dc8954a46b2a49f68d92a139368b2912646925455a2a4d0d)
(k 0x3266e9315a2b2a928c9f16140a73453ed122a44b4e62254d54ad359185630aca45525e8a98d819522a9256727dd152709)))
(b 187
(k 0x2e66e8f2d51f1dc1dcb59aa5b0947418693505225aad229a43ae50216b3540c9950672a7096223392047753572139208c27da1c9f5396a8eac4ed)
(k 0x184874bc9f5854304fa96723082955f39439dab90e2528f2468c21c8d2c3))))))
(b 163
(b 167
(k 0x2a4bd18a3ba5a90a7c4cbb4535398d91b96a430908bcde8e7897ab9)
(b 162
(k 0x54b252f4dc4b5928bb0c2d253cd6869e8eea49f6b0a5a223353ee72b915d8d992ed)
(b 152
(k 0x5362f2b0a79da931d3b44754ea3a13390b9294a924d929b9127685eb26123ba7f35)
(k 0xa1a8d86c93ec90a5e9ac247da0a4dc77224952059239a9c324d2a19528ca5690a4c5ca863b840a4c851dd3f4e54e7d8c54b5352d6127685cc5cfb3b5633b))))
(b 146
k0
(b 169
(b 111
(b 167
(k 0x5163eaf2f54d0af5492a9cad4f10fb9ca42a0a5a0c2952149f24c488a230aa496a049cbee9a87)
(b 152
(k 0x49cd40c6a788ab28f926185492250f43043cad22a4a834d)
(k 0x28a148318c45d4e41a1c9f2d49323c0a928a154e3193e8f8214ca30abcfb0a6c0d5e40a2e7dced0eb12b617a874e4c94449395a0a2bc9f3ed1724d1f166579f64fa1e870b)))
(b 116
(b 167
(k 0x5346f046e9aa9498d2873ecbd122429f643a7c90a1e0d69146c931c69a7d8c4a8e6b24c87a8b593ee72af)
(k 0x538a4c7d2b439ac514528c6af45cfb35a0ab13249f01271f4891eaf254a72c4fb3582f50eaf828486867e9bca2a4cfb64b14a1a0e64a2e0a5ac9274332505a2a5b0b))
(k 0x152c52253b2c428b0b95a728e9ee126bf94b2b6491f3de0a4ec3792639b14fb2057f21ca527c24d2f9a9f652c2cf7a1a9d15)))
(b 181
(k 0xb4c7cf129278a9d3742450d054387b3c4fb27d725aac44150743850d230f41d263d89341e128b905565457db149594e8ba229b84fcac9308795c5d2d5c882985435149f1ec27e563bab656ae5f70b)
(b 154
(k 0x2a6c34fa8a8594eb59632b47c50d625aa12629435388aae4a74263e3163b3b)
(b 148
(k 0x4de3a93090b0d26968af2d63a84c54b10acb0d2b4261e8e821eb3218aa233b)
(k 0x84a4484a864894ef72c449c2cb494e29c3090a8b9024a926874757247c45e92aca16874749f618615e49123f594b6133b))))))))
(b 148
(b 97
(b 187
(b 111
(k 0x42a6e63190b18c854c951e91d0c3ba63094441950e53832aa4bf205367d91284cac21e32888ef15)
(k 0x53d0992a8697afd392bcb117e4d82dcad251ec73588e23e9068a8ee4aa1257b5c890b19298a8495aa71314951e959621528f4ad362329b29c91a62929f68fa183ee868324c774262ac3))
(b 117
(b 116
(k 0x64a62909fa84c3498a5e90a228cd0d25514436428ca4a849f7150a99ea42122730f5493ee624a8911c68b23)
(k 0x91ab5150205372554a4c5492664a127d8fb2b481254a9244bf46d1991a9c2f65e86840cc5255264617b238a9254557e4ab5cfd))
(b 167
(k 0x48c4c5227d8ee92932c32d429ab598a7a48ca39728c96b572a64a8113f2d4b948e1224d2392a872d)
(b 182
(k 0xa6aae96c6446d499784db0c8129c21efaafd263296d0d0952c20692968526bf4312b5fe93574b6322baa1b0e360ad7d9235730d1b4e52d84c8c5494e5c8a69cd2f272b9a483ba9e5b0d)
(k 0x24a26a8ccadae3f987493f50f093928c935e5635c29ce696c953d4dd1b919fa8685ac8d1b23c2a61a91cb612df)))))
(b 109
(b 167
(k 0x7340953194994a46a8f252bf1d0b1ab8ee578fa24b4952912106a55b97ed7039d7e4aa68a6a3662a0854d365b09)
(b 117
(k 0xe649b2448d3254c24952b46b2c4fd)
(k 0x1f719039b5d2f91a3a424b9475252dc5ca9a92a0553311260b1c6693254e54e07392992a7099a4b5e5647a6e16e814b63a8691b4948f13254cb49515946d1691ade12df)))
(b 107
(b 85
(k 0x465394ec20662579f7251258296e9790224afb4e4af9dae428b19488aa3c952c310d9894912598a04fb8c90f15d5d54532cacab90337081b19f6a28ca9bc9676d7)
(k 0xce579731930c7f434515ae37cbc50ca6123052064a868494a7194ec4668a9dbed1b125516320ea04dea7))
(k 0x5ece51b20424d1e5b9733b0263258ca04930a949b0d0e57a3a6b92b1529c1c5264d843a054e6495e10309246a70e62796e48a4d7adf))))
(b 154
(b 167
(b 111
(k 0x919dca55345354255c91c953d14d1f5290e81)
(k 0x1550262d7d3b1031951cb72766296f1d29414b25408ea5bc2427a8d5695e4f9233148112635a923f8afcf53baba12734c8b707f92a0424681aba3e9d9cd4ad7))
(b 132
(k 0x47d2f474814ec9323c2b4a755d7f399925ea1e8d82d66bb1cac9ec8c778f91ed70c58ea5e8f8ad9d855e3e9d98b3518b459199309)
(b 117
(k 0x49592930ea8f962478aa64b5d0f08959a0e92a9a8795e5ba8b09)
(b 171
k0
(b 162
(k 0x40a3e4f96e58cac8fa56c188fa95492b4774957258cec9c9025ba628f89da94b32e48f2dd499289dacd255161323)
(k 0xcb409267507549646a71fc9594ab912ba2849676791b4752b48f22dae3fa5eb1))))))
(b 126
(b 162
(k 0x2864adf097ceec73d2e495a3ea5)
(b 132
(k 0x52cd41072392a8298a5f696257923511246246534ec6bad99229c5b3266e0a791a04c9928eea1)
(k 0x81284bf0296762aa84994091e5b8c2ac97f311324ed235095ac517e5351d48cb6a6e84a9a8e9d542f7)))
(b 111
(k 0x29a92a041d5422b32d534955495a52cec29d37ada561032b4dd1f92c2c0ee952fca9388399d542212a548d611dc95123298ef4d21d02f7)
(b 161
(k 0x96a5664ac73108ea2eb250ac692b7c1d516b192b4de1af72b23d97e4994e18d474d49935cec968b4b7d4d2a5024a97e30961284bf494614981cd4281b7cabd64952fd5148429ac550ab25fcc4eb23)
(k 0xb4ced37196c912385a62959be26593252f454a6224b3b6f92a859ee18d4745a1a3dd924dcb12a4df5655b07585a6252a7a96a9b2f0399d5422d3311424c96e54b7d024eca5595494b6165fc9646a7))))))),
(b 112
(b 164
(b 151
(k 0x1cca123c4dd628ea569721c5255199a6aada8e9fa2a92a8aaca6c8a8faa3)
(k 0x1a2ab4742c31d90a4e998e69b4952b2e4216c29b942b122a2ef214bd374d5598ea8a4bd3304dc866697a6f1d4ad092e7067b2caaca9214749515595449b8aac2142631ccb128d7223a9b25dab19))
(b 180
(b 98
(k 0x25d534553f485093cd2b0c2558e695b1c0493d9752a308d24482fa8c5718cb11ccfab9)
(b 86
(k 0x454731234255647cecd53e4f54752b)
(b 92
(k 0x831503dae6ee20b233b1844ad4658ab297a426a98f1904bd4e6e9f98e95bd44dc9329095ae4c726e667491d7ca520feb125c9b1ceb657)
(k 0x4cc3b8ca973fcb94acab1215891e2ad729788233a2a63a5685039cdd2b2c52e323153e5361914ba8b15055408c220ae5467d))))
(b 156
(k 0x242799d3492769f947152824fca30875a9465c9aa57dd6932b)
(b 148
(b 179
(k 0x13f6352316a5491e51932508da48e436d12a4b91e5c9469f943550972e52a508da579463f95209196c871eabca12d51375)
(k 0x1733b4dcf53e52f0aaa26531548c58a767aa2a68947254745de2ab09ea63cfc276a1216c2448a16462a2b69dbe64a94c845098e929d297aea5c86791a421433b2549726cd128e2b49))
(b 212
(b 76
(k 0xb14ac949709557956c899e58cd4a32854908caad12082b14a8049844150890a854745)
(k 0x474677bc853b4945492ec71c6b9058cee421367b23cb13d66af927690a6695a2a639f2948b935533645112772128d1d2769b88a7abe66a26e6ac64f35240927f15d62c72b72112944942a4c568a95))
(b 184
(k 0x5257b1d4a32d4adb22a4a5719224f509de44f6f9)
(k 0x3dcac95a42a4aab3b55d4748d3312bc18ae74aee4cdeaada8e26f5151e32555699da467cc941ce3268ac6588673f8ea1f54654d154ed2356dc745)))))))
(b 175
(b 97
(b 123
(b 76
(k 0x1d3494554553d0911e95adaa7a672527f3d)
(k 0xa14254f49450a373d264112a1544aa328454cc3c4f48a850ba9585a1c93228a5443d124ee36a790a9fa7a4a8a7d250f5dd3f5ed1e8488f225515b49521656f1))
(b 171
(k 0x266f716190acaacaa30f4b45fd6a05399e5ea6bda1e909975fe7f3d)
(b 179
(k 0x2fab6a550f4fca3cb4097cbd5e92b1a7ea38579245b11297a8ac2f112b3d)
(k 0x6f4cc974f487887d1d0946d2555cca9ea2a3c53d9f89f9cd4f3cd3d214973a6d68315792ae6a89eeb0a9e29f259683a4cb49495092a2abc56da5ae7b3b))))
(b 178
(k 0x18e9518e3dd494851d42a576d121456db2d12b5a8abcacb58a92b5254f516429fbc4a2aeaa4a3a12b7190a5688863d4ec631e7f3d)
(b 169
(k 0xc6c84ab4b455b1c5eea2a98751c53b545495052badc5451d3b54597585068a9a24b6565156d2eaa8c3c850654e92a50cb6b6b9)
(b 164
k0
(b 187
(k 0x634b905ccaea2909524fe4a4fd49a2bc479a5690a2b2d2b2959a2c8b5a3a9e63adf21f29753e4215195d5d213cd498adb45256a2d6f34b9a255a4247a9f3d)
(b 70
(k 0x115c2cb5493ad651d54528a7caa69fa5690bc4f7097428fa5087d2853f2a5ba4ac751f55e8d93b3d)
(k 0x16d2552d4fd45594428a116a952bca92e8a24cc954fd0268cf420ed690a7e7c9a2f112178a7e508a12bc979e92a75)))))))
(b 161
(b 187
(b 188
(k 0x10f33445510f665a5a20eae888ea4fcad4f1574a93a61ea25490a8894735)
(b 180
(k 0x20557514456a274a8e0e69f17cd599c645b5732b018a7cba267615b52a67a8b35)
(b 148
(k 0x8799db55518f251465793ea2aab3f1115eca1b6aab2b)
(k 0xeb25236aaaa33526a7caaaa2a5295ab2144f7545552ae9faa2495f251cd5454adf459e66ccaea49656519f28c851c9d574cc850874a93e5495ef99aaa36d))))
(b 179
(b 97
(k 0x1474d45661e78a7ac1a22cf55460e7b15163a0aaeaaa7eb4a5299955a3a322d2c1d8ea72505b96a422a30f99a8e54aae0e3b3cd50a5093d4cd83546236d)
(b 169
(k 0x2a2b91732d49515)
(k 0x1d42bca13a90f3d09d2867a8a99e4189eabcb9c19a4a3088d8e7a68aaeb5aa60a8ae4de57e3c57c048754ede4f50169e6612ab5284a3a382fae4af4f487447067b0f199a6a2d4b72867b29)))
(b 183
(b 97
(k 0xb39ced6c1a7e8ca0c25b35b69634953da9b068c9c69fac4c1a1e9aa32d1)
(k 0x15658c3d532423496754d3f2fa692d67a1033f969e37102fae5065c4f95452d4fd627b2da12b355b65a7baa6929e329151b6a1e969aa10fb69956319))
(k 0x16b1299ea8e9aa4e879d20eaa38cd6c9f3744b67e9ea331507592a7a94a6a11592a7e9aa7c5162b2949d464554549d354a5bb53))))
(b 105
(b 187
(b 153
(k 0x22b494b55519e6ea2aa4850974753dcf5251679996a5183adb53590d6c32a6a2564a75afaaa9ef6925b3f)
(k 0x1eca354d694dd214ac9709fb68ea9697f155b3b3cb14dcdd9ec755b4fc0eb6d4a9492555321c5328de21d367ada7a151bdbc5553fd2d4f44f6af53bb84faeef14ce7f15))
(b 97
(b 179
(k 0x679fc65454298be2ba148705b8e9465b46628ee954c3316ca6890ea429ee74a2a879ff6915567a2b3f)
(k 0x4943fcccf94fd2f4544d50a78a5a2a4891c4850a99790a9ada453e8297a6b778784ba843aa54a3a6aa4aa6859e8c1a673d43d412a67f1d))
(b 178
(k 0xa9b555b0b6b1d0a7892b2b0859e9e24c92a6ac74dd0dda996aa4a565195b28d5316a43cade315)
(b 79
(b 179
(k 0x4f5714cc853c4333a4c719488a2a6791219e0c5b50a7fda547146c38673f)
(k 0x1471117726a2280a7ea9937331cc54d47150f97b8ea28f3778851d0a3ac8499a9242a6a9bbe51587836aa47d12e75444cb0f960d36859ea5b1d))
(k 0x56e66753e4dd444b52ace917756e666ea7e27b5b4b53f8a82b9d4879589fac4dd4dd1123c8ac743fd3d3acaf0669)))))
(b 98
(b 189
(b 95
(k 0x1157d2ca418de7c8ae908d12648b0f3941ccd223a7b2293a428af3d054c753e7c946f1)
(k 0x34a0cd107f8aa7c8f2c4a30a33a91e0eaa34198e075878f4832a4854f962e309f3f90651a2a47b5427e3a8c9ea6a98e9d8b2c553d3545962a9f31c9a73))
(b 203
(b 76
(k 0x3d5e3494856d4ed371199ba1e8aa667ad145163297a3a7aa435522a99a6e97a8a85a3b3d)
(b 118
(k 0x971cc832e4772648f0e68caac87)
(k 0xaef92ac1f45f1cd6a2290ee50778a851a5c9b1cc2f9ea39a0d6a6a8f515d0e5d062228da7ba1e9912d858dabea8a22854a0d21514b9879ee6a88720c5f1167a69)))
(b 217
(b 167
(k 0x14914990aaef14cd51045a8c3ca0aaab284531d6da8cb49daa2a4946aa8969464555d51476a73d)
(k 0x1534bc1eb492d5624d9f268cccdd3cc223499e9e296afe799d33b0114f69b87aaa9b98e2a6455fcdd4de7b1d0b6ba66e99afa97a52276b95565a8e86acce1f19))
(k 0x2575572afa852924c8eaaaa556508e915522aa4e7ba564c890db5274bd2b3ac3ca0a922a755514476daaaa8a7b9ba369494528d29137b6aab3b4762af1))))
(b 189
(b 84
(k 0x3749d1cc8f3e483264d118e258ea2647333ac42598e4187d8aa7a39aac7c8fe478ee2b9561567f4186920d154f4f923a419627b344ce9b026e1eb14f66638c3441f4dcf63a9d9e60478795a2a9f)
(b 70
(b 97
(k 0x87a247f2646d1d49d23a2193641a7a3d10278a7acb11e419a2a9256ff1257aa2a78a7a1021f8e8ea73)
(k 0x11e7320c75344928ea4c8fa418f920c7547ac4a99028a9324eaac474f68aa522c65a7aa323286f3d57d654b119c9d2acb51ad99a2b1987833c74832ade20fe83455fe9b))
(k 0x26694a768aaac7c8f6948833fe32a30e3519193c4ff9dad627acb11599b8d555063a9f)))
(b 95
(k 0x1273e4266b17c9064f62a6947426b1d909072909accd2d7cbd45162a8e90719)
(k 0xf94088c9dc634e92a4bae41cd3a479725492a6e8b1cdca90dc991cd06b518e17c7f1cd024e8834c82fa5c7323cea1377abe47543ac4484d27992993a765cc878a896cdd0b61e32ab))))))))⟩,
⟨(b 130
(b 97
(b 175
(b 99
(k 0x42c9d5952d1218aa4e9890b4d08f888da9090a968831ac711f48962d0c5262aed204f70f74569a4e823a748f15c818888a9d4891f46f6284ed0d893c5335863eb9)
(b 111
(k 0x1949d3c4753ec42d51a1ad71f11fab9dc4b6164e9f60934e994fb1d58a7b850c8e3da3e2fe1c195eea29126b2f6232b09d1d48162b523babefd)
(k 0xc5049d5d7e57841abc934e90a459f628a6f24d113ed8ac33f45150a7b94aa6a6a96bb49691fa5a4e90ac61319ad5d6547d2d2bea2113357d8aea54a530d073c62309)))
(b 155
(k 0x2a43dcc55ce9a61ae51147cf1)
(b 179
(b 157
(k 0x14d524f747ca73ec93)
(b 169
(k 0x3dd1153cc511f5798a88b0c7da22a7037aa77f4b9361024e92d6b1ed4eb79f62be3e628b6b15453dd498881254f513ecc51537bc44c6b9)
(k 0x2129302769ac362a2ea2a86fb28623e88d0d728484ec446507a9ca9a4ab15f7533b4f1)))
(k 0xfb28d1147c934044e851bc5534051f465864089376a1315))))
(b 157
(b 171
(b 196
(k 0x6554912972c240aeeaba9cc317712d4e2b7314ad266195e7db14909024995329454cf65394b5b24d1598a069d)
(k 0x31aa952c655f24d5d3c54132a61c5d210629529d4d97a8fa2a44a933d0c3a482a526a72fcbd2bd5330e7b07))
(k 0xef4d32c992ec62a4d0d086d7e2291a0a8a862c569a13355e9b5b8c8296ce49d349d43642ed))
(b 169
(b 111
(b 117
(k 0x86d0d3604ea9e563bd34ed435024898c14d91a05424792e7e986489bc2a91d4b48f434f15492e032d069b230ef0d3ec4b4453a7b)
(b 112
(k 0xeefd23e2ee8147e56136811ee3a86a9d110a57e8ee97)
(b 82
(k 0x9a8aea523c6f49d1526ca1274a7a569742d1f019c752b42e62b5a1a0353b4c63dcac198ae3da9e4ec75eea7)
(k 0x13a12241a9aaf15b20cc68ea1a4e9dd4a3f97e3a91e4d92e50bdc98a9a96a2a8f91d3f50d3b9e20c74f47c371bc13b152f4c68e9dd4aa9))))
(b 101
(k 0x40aa4c51279594a7b90229a1a49c4d4eea4bdd4f13540b14a58e9bc3b89a3ca165d854caced0794aa1e78c75436291e529ec25b0d20552619761454ccacf12058a63)
(b 116
(k 0x572ec831dc7f23c9927497)
(b 146
(k 0x8ea94eeaf204bb03bc76fa53c979aa429c90aaa83da5c8523c3b92ea5a682ba046f11d3b92ea596aa411da9cb5395556d485174d552508eac5)
(k 0xdceea78aea9224548de4a8536a6a93c4574e8eac5)))))
(b 163
(b 117
(b 79
(k 0x2741853a9eafac9a22449daa92b696a1e4a895409114c48ea7aa94b50b32caa26f1d53d1178a9c9b84de5a8f1dc7d1148954abe88996114753c5354dc91a6eafcb53ab9)
(b 160
(k 0x4b5523e8de448ea28c6126d26b94442b337409535653751d5f53d271d0a5a4d52449429b93309)
(k 0x146b918c969da37986173094c4ed30d2149a3a6914e5c80cb3549aa4bf0b996a744cb0c753b6e24a85f65a9d22ca111d2aa5a2fa8ebe57)))
(b 101
(k 0x2040ab954e97647cc447c9d71061cb6e30b048e923bdc4ae0ef772fd4f0eeb932c9d3d93625b0927a4dc75491d60ef7)
(k 0x25a768eea949c4c6228597693ae42bef75297e4c823b4f4095c0aeb93b69e7b54976bd)))
(b 175
(b 79
(b 117
(k 0x32985393c552a6841a2e49d35113ed0b40d3ab9112a69e23a9724895e4c896ae5355ad4b54d953c53b0914d4f66e24d5b275497b95b989e31d)
(k 0x22c7711d3b99611d88ae48954a124d93249af42223bae4ed47552042c4672b927aed535097babc17b09989098592a3ba3a1111daa49d2949522263081b3a2c8e9ddeea7))
(b 91
(b 117
(k 0x42e7284cb53d07ea563a61d7cf10b8cb6128e986690779e83a986a892c611125ea8e869b9313ec61546130722a4ea8a212a72e432a7507a89315651d40c37973153dd474d)
(k 0x2a4a32b9dd090f776972bd2165f9522931d838d2a7))
(k 0xeeed10751ae51f4251d0bb34909a68a90a953502f747d0b83a9c83a9a8e87523c50ceaa14e46132cc322c8924572534c34e51d5395ec5)))
(k 0x772ee3a5cc1d0b4541f71d4852ba68f6a58d252d3742d0983a6ac5))))))
(b 112
(b 163
(b 117
(b 116
(k 0x6547aa4611d47722c9529c932240b98caa4c644a6c26ea78d9a446d52448d29f)
(b 95
(k 0x7b09cbdd4f4c57f499129bc751127c152b33d9692a52155e9a8893eed0ee5347d204c23a81860ea388f430a9186fb4d4dcc61d53eb9)
(k 0x2e4891843b4fa4dc5f27d7244cac1129f4e5721a5da2fc441ec8927d4e76841d347b27c1ed125193e7d5c926a9)))
(b 89
(k 0x1ddda632e4808df405da53d7251a7244a6c3ba123f9651fdda27d724dd4ea9136808a93b4b91a4ee539f6c309ad5d72768fe53a3b11)
(k 0x1eeed24c173877ba7cc30a6a6d575c83dae55288946262b9464a94e49382a0214cbd4ad114e5051a48286f3b4a3408d23da729b7b93ea7)))
(b 157
(b 116
(k 0x82acaa6a568faa49f29d1d1538d91b9594e7d8fb8e8a949b14b1)
(b 146
(k 0x9392b1411e6295e4a7bc449f53415e0a5391e8e9314954362c54c93a6cad274753562a6c093598e76592a62a295737e6a4852b50d1b29c62a0a934d69aa9)
(b 171
(k 0x4da068f05d2053654b150547c24b195f840cd4f75051f83a068d87b40d2312c40a6ca5a69f6a72066285fc649aa9ab4a8e95a0e90b14854da3e4b8a6a4aa146c5f3dd1f2955293)
(b 91
(k 0x266bf0a12fc8547b1640a6d474ac206062af6f4ac50a16bbaaf432fd194da8e3cb149747c2e3575951f91a2a6f8ca52a5642c9b2960aa9)
(k 0x88a06b5c8c5c646b2a9a8caa481ac4838668c93e3da0a3494b2b)))))
(b 169
(b 146
k0
(b 111
(k 0x95afc0934dd357ef7414c55651f42ca51259692e5098a2071d4aeb28fa2285a0422a7ed3d1d96a661034d18662a284aeef4f46e4a61a228f85663b772951f54d659cbc44da3e18d8a479868893efb)
(b 116
(k 0xa293564fb27d1b42d2d0e6319268389b7d93e34a16c5)
(k 0x1158dcb5050614d952c547cbf1523b98a12f4f414f714f4da5681b152688c7431656829be58a968d8a2a5b2b47cb152d33416722b2a93ed3926ca7a5692a727da4d034463aa7))))
(b 175
(b 146
k0
(b 160
(b 117
(k 0x7d91237c950927c206b2509f64fae47db0cb88a1ae656afa3eb1a6ea3a3a8198693)
(k 0x8fc2e4a8f424bd444989be4990a4952d53559549255f9f6a7081379f649a0a47cbba4eb1962959bc9f3ed4eb9))
(k 0x27c29d264faa52d09cc254e44a36df14e3b93eb9454126a950a3624d092e6728884fc6d86c52fc53a56889115c93661884cad1126cc32558afb)))
(k 0x4b50525e9ab891d62a2a11b499fa8f3153f4718a37cb951d2523d5f4fa0a8ebec29d7e50925858ee2fd097b8a7c760a23ab9425256292554c8598aa9a128f9872b3dd3f07)))))
(b 97
(b 116
(k 0x21aa928c56552579f65197f1f09317d7e3894a98898c352540471265f69ca8a9d1254192622b1b4e4bf919f67e854c853728cfb4c61ac5)
(b 96
(k 0x95a2afb46cbf0b1929f68da12a1a04fd434496565fa2a8d92652a1286898becc50867263162409fc42646405473ee4aaca1a0fb52b7e727110d4c8423894a1fa8dc25254097ea9)
(b 126
(k 0x246b1436224d9723fa04a51398ca231f17e919324a89b4461ac5)
(k 0x15291b152b162136bf22a96936628ca52aa526578ff250e262a223f925044cb61a8da3edf454c554c244c53652a2a3f92a449022057e314851f4652048929552b9))))
(b 157
(k 0x9dbaaa413a811c4936f95325107549164eb0c2932558986d7)
(k 0x24adf1153d952479265e94e0e2af1a5071bca96fc8c2a51d24d1135dbe53a2b0d05c91e6312b2e4af31a9c93588771c51b205520eeaf2c4930733193aa725dbf19))))),
(b 131
(b 161
(b 111
(k 0x4d512ab31ca928ca12545189196d2a489fe81057cd6463b8de888ce399fe8d)
(k 0xa9bfc4f28c73444832d45a95e559073d0ab96d3dcbade2aca3a9a6696c54536065492228ac347415e65b396e10f5351d34b6a66ff4cc8423d3d256be8890e2aa5a508c2c7))
(b 175
(k 0x4f53f244b931c55c845353d2cde6909871112d46a4a63c2c296870c34ca0d6a16c7721cc35583ad86b52cd3d05bafad72b4b52f15)
(b 105
(k 0x11a914851b42c4acb35dd534ca7a5a9561355346c54ff)
(b 98
(k 0x40445254554b425c871e92a6391a96c54b3)
(b 182
(k 0x1564cc0415f95a658644957153fc4d9468ea2a6196644855b0cf746cff4c9dc27ab388a4a619721d6c34f62a8d9ee52d1b7fa1669)
(k 0x153b3c552f4043cd67a5a671104f6968f2d4ab2cc8920c7707fc6e963ba6e033f))))))
(b 152
(b 161
(b 86
(k 0x914ad531329aaa641886469a251a7c4c95e5db544748f61ad296c842b71946a76408bb95aa6b9)
(b 158
(k 0xff90ace8cccd4328d3b11da69fe5594753)
(b 77
(k 0xa9cc54748d3320d193fc99a7691aa651dfd430990a63a51a761234fa04e230d4241db44fd1e50972a9a3217ce321d475b)
(b 98
k0
(b 68
(k 0xa9d3d232c42f2952bcbe9193255d6c1869928cbbbca462e9565cdb4cb13e9d9565c88d26553244872ad624193b54d4791)
(k 0x2c5769110a9920448d3e710b92bcabbc9462c8b95a9962c47d2cc90b0cffc8d6d31))))))
(b 169
(b 175
(k 0xacccd214752d58cc74ac9093e638815cdd4bea362bf7da485cd352d30eb74b)
(b 112
(k 0x11242e757d25499a3a4ceb72d12299972969565196a50d342c66656c559464dd945fa5a56ff)
(b 196
(k 0x54cd11592ac999994263d6d0128c4ba666589f215aa80c74acacebacac099aaace7756cce55942157472c4a32e5353e8ab284b980a574b)
(k 0x296b92ca40a8e80a6a297652436d515354c85c932c350d6d7531ce511eb1a3699a6e142b12acd128e86265912c4a132cc7354a32d6b73f1454ad1d61a6731))))
(b 171
(k 0x177532ce85a02a5a569ea5d23184b3da5354fc25f3f4ae024f9aa63ccc4feda81aeab492a9ec84cb)
(k 0x42a35033fd3307fcfd2ba589fd2c4ff575b2db2b5d53d90a07013a456e429597225a8d8598e9ec8d3b))))
(b 180
(b 161
(b 174
(k 0x48d4f40c834cc40d1eb6c74b1162519424492a177415b51f5b)
(k 0x1334f95e51d9c2d676ada3a91a2a26b6799dfcff27f270abcd676a1a468eab6266b14ed1d639fe8f1676457f9d96299a46156895348520495ad8afd6d238cae53d))
(b 167
(b 98
(k 0x27c8711a5d8bb4484da69ca619e6730a2bc4bb44a9a54dcab6986ab)
(k 0x156c31224092a618558ccb5204d52dd0a8dd34ad8c24492151a3aaf028d56b925d1d344faa2a6639a424753b1ccb96a9532bca32d5d2bb0b557dd293afe79a329e83eaac975b58723))
(k 0x11b4fe965da429ec04f348c464f3ad95e91a7e3ce7b0b47423e9e046d3e42409aab3e04955b425ea65b54d90aeabb8ea4e85a3703)))
(b 187
(b 161
(b 184
(k 0xc8cf4956259d3941576dbab3a2a4b35f72265175c890a4aace59a7a7740cb4a7eba966aea7a5c816eea39a7cb9abc9498aaa2ae54e455578946be86aa64b90cb4088a4a90a9fb696689)
(b 199
(k 0xdb07fabcb69f4f4d55dcbb31c0cadb4f98e9e9aab128c49666219468708751817d1e43a456237bc4578af4f922509624553d2850e6396aab)
(k 0x64458b222c55f928ee44a7c58b5492b1ca2aaa449727fa7a20c38995593558309f2d9aa4790e8931ca1b68b95153d8a891d5d4551d834fe4b2b)))
(b 189
k0
(b 167
(b 188
(k 0x9791942f32dd5324642942b48faab4ac81)
(k 0x1239594272db4eb057a34bb594a34c4ca40956509cb5d0b4d1542bb9b62d5654956d36c879892b5b55791b0c92aee5d8c30a355d4d493947b50ab691855d3e4bc8cbb28656f1))
(k 0x54e4b1d26aa4a3698a7a4f5492ec4f66b31518bb4dca15253da9a4627b31284c37989ea5f6995c455b))))
(b 194
(b 156
(k 0xb18ca9a8511e8da7b3f49ca596274a56bb4c4af05dd9e66a994695861565d5a4563a5a7b11)
(b 167
(b 103
(k 0x51d34a11465a8a311542f12cc7994650cf4216b65a82da6497919460ba731a542c3)
(b 75
(k 0x92d7425572269d2939474d3ac57946ada465a828a6cbb5b542f10e550ab691cf45ad3e5196a0a36d5084ba6646c3)
(k 0x27cf1224850af95a3a92a8a789469912595ada0a5caeeb235dd5b28de29e851c9d2b2e56f2ea9196a599c7574ce9a81)))
(b 165
(k 0xaf092ac5773358c3c4ab28c952cd774b4752b30c14fbec9696b5a3a9aa57314f4494813c52b2dcb32ae96908b1a04c39ec8c4ccd1a9ac6419462cee9b58a7a053d4bc6ad9e3a1729ea06574d)
(b 157
(k 0xad9cd4b4ad7f30c4ad5e919334869a448ab619426304ba052263a424d15b4ae3291ac648cc3a589131c9530e3a8f3ac25e3aa598695cf48d90a4ac8f91986b9)
(k 0x17719063a3cb12ce90d3e3a799eb4d46cf1)))))
(b 201
(b 89
(k 0x14b1319196297a7e18e57c8ca195c2cd146cff17226b43494e340d630662f90e6596b53589234853f688b6c8c652259b54e5709)
(b 103
(k 0x454f31533b9e6ada7e1534f9261257e444296241861aa715404ee4f95e9fd941cc878a906278ae5793e90a3684a7e80a8414e2b230c3164b93984bc569658839c2c374d4b121c58c2506b5)
(b 82
(b 107
(k 0xa9a57114053f3fd0346c16ea69fa564396b09)
(k 0x115439360b6952cd067fad4d1244d51dc22ab52ce625da46a9891a25112e53d3fd1b95a5c455d29ea369f891a7ed184891a173144448eda9ec251b216569f))
(k 0x48a15365895e8d0b5398ce688ee994ac11595a64b64893668a1c2dad61ac8711284a465b95a96508ee9f))))
(b 208
(b 103
(b 156
(k 0x125a5c651b)
(k 0x297111429ea4b154051946d032ba3591e509d259a24819374953d28cf388832894851acb3065a996650d2e2a8dd3448e2250a628d82d9dc7f27c975ac8521c3ba8c831539194251d2e2ac3))
(b 89
(k 0x27b3f534894854b1234c66aa19e6a289a9367b0b11d4289a484485771d204dba6a4e44c0d1b058aed4d46e32ff)
(k 0x9f1232a95259892a450a449fe812bca109e8e6549725a9364610eb14294d30d0150831d4d3f3fd5e8d1112164a22a6b1fe9a27ca31cc852c58652dfe99)))
(b 103
(b 98
(k 0x11b4d42d092253d046a8e2a80a168dbc452e2228c733cc878aa02c3)
(b 109
(k 0x297034951b173094f42cc85ada9715)
(k 0x47ccc1ce1242d0ca1a2a84d4caf2428ca02789c67f88f8495f5b1539890a4794d8ca7f4b24a22aa34655b404b122a5cc269a4253352cbb4fde224b335985dc65fe49)))
(b 88
(k 0xe658c2495a4aaf13254936588b74d073548b63b94285bc42126d4750b4f962c30489b4c3067809224d2642d62a5c8e69a2c515354b992a1426284a7cfeff)
(k 0x109244a12d448522448a942bc48f0b33b9fe12b28cca9f2cc872448f8496a26d0a81092cd6128aada98aeaa28848a388a3259a8a658e69a4650952d217f91e425312d4853fcb11cc8f5158699))))))))))⟩⟩⟩,
⟨⟨⟨(b 94
(b 112
(b 166
(k 0x3e54d3d5191368a8b2909126a9ea8ca5e095452c4ff216b22431d4bc7324cb113658b5692610f545441549193551d3e52e58a5e810737c86ac654511939871c662a958f52ea1)
(k 0x2e6973452f3d4c38a91e474734cc8f09b4090a0d71d38d2f192bd2f2ccf16ad24aca3259bdcf9))
(b 116
(b 131
(k 0x39c349cea932cb316c77214970735492e958cf23)
(b 103
(k 0x4bc9fc553338d09059a0e7e31aa65391e4b89f8f4852a4b338da32324658ab61a3492ce2a6a9c646d49215392869719)
(k 0x14d23549122d8ee4651748c9f16c773990a59d2446d4e389526691e4f96225f5959445061538e28c96242d3498bc43b88ea7d152c4d26a90ae7a4a74a123a292a72cc34ac4738c8cb3349727e46f7)))
(b 108
(k 0x5373b3427d9658c6420d4a6a96273a742933532e32475ce7fa72f734429b2339d9a24e66a0c6324cd18caac4fa5edd)
(b 107
(k 0x475132ac24e9699a5e0e74b4dcd58ea742163a0e69f52ca127f138ca5688a12d1374af)
(k 0x48e2a734ad1d23691a2a0b73f474f997b744e5595263ab8a561f4a924d2ba69ba23b1b454a11432b4fc4ccd)))))
(b 89
(b 112
(b 102
(k 0x36d3f14c734ac7a9fc49be426d42b2ab226d2f04badadf07486931d)
(b 111
(k 0x11933ca14ac16d626793348d2b50d442c4f2a5849408fa9c912678a88952b50cb4f9)
(k 0x91a14adcbc7925ef9355072c491a427c96249c3a9b6508e71933cf53e6964b65613707694d562c41cd6a148c79119a5b3e3a97075474a548cf967895a46753e44653691c1d42d1)))
(b 111
(b 175
(b 123
(k 0x19ea152c712ad2d42ca9)
(k 0x9d09350952388eb5b25cab1524e8ae9384ea34938c956216e736c8133ca91ca9f9701a4e28d115133c4754e8afd942beab6eacb0b4654f4cd52650d22a4812850613a54d7dbaa7))
(k 0x15f54cdd21278abe9aaa6738b3ac55f7accd4b09d56e16509532c4937c95668a5a57cbc3c586899524694297cac4c5524e942849a21430736e968b854513134965611a9d284752aca926a6dc2eb719))
(b 116
(k 0x2c4771e42155652b6c2ada24ea2497891c74dd425ce7a9120698ea47492260e0d30948de2a90ea318e695906a1)
(b 125
k0
(b 120
(k 0x8d47444e3a84c1c14b33235ba63c652363af9226465135290e468a54d52f26c84c4d02425b6b1)
(k 0x56cea99c4d353c44fceb2357c2667b8e92695cbc1ee3a97be44293a10b131ecab21c8d12f748a59a5138e9eacd375524b95eb1))))))
(b 79
(b 112
(b 166
(b 98
(k 0x7a9b2324549b8e91595a5c2a31595a427ca5e998e6b92c40c27f25e3a8ca6695972d1)
(k 0x59d2b71a9cb124c24d126794a7cabc873446787cabc7f449029b1378ea5613783c752b4084ae3a853e59e9722a90a5e999f2399a24547d14e57a24584fa74a6e3aa9))
(k 0x7aa4c41d5250c74af2e4d12c414f6dc7497204a5284b1344b9838a7474932c4d133d158c8136f98e92695a5c539264bae5eb2d030a5c898e8812863299a5ef7))
(b 111
(b 179
(k 0x3f54994a12048926e73bdccf36c4d6127388b9948d30db667cb41be1297a8edd13724cafa8ad2a7adea3ac696818512a5274a91032513acf3761313)
(k 0x1269b94298a2e89a5af5425114642bca614e4e95250a5e275f37b41a5a13588a75134b4f9424a936d633309bc4d5f24ef6a9878ccd2f44c275272db589d4ddbb15))
(b 107
(b 102
(k 0x3e4e94cd1d30cd13342859624c9b3a4d18ea13134acdd)
(k 0x335369684fa6f1d8990e39a84af22e0f78ec1cf13d44cc4de831d1f45ea8aa68cc4d42959ba46b2cc31e22267f4652b47467408e21337aa3a81136a1669869d))
(b 105
(k 0x23a789cc999f21411651550e54a52742249630942a98ec4c0a39d53b1d7396f1cd4f4dd3f5ed474bc93256065b392d5238832ea29f528ea13ea54e97703b546ee4516c75275431d89b3cd5)
(k 0x22a73224dd08ed24f14faa4db23a4ea56549b6a7)))))
(b 112
(b 82
(k 0xb338d4a6314c7321c8d1ac20f1d464d620ee34acf5299564390749a9c3e5d2358a60769724c536aa6c4dca7aca6292a724b8acc4cca0a536819073d52f0654b94a4dc6692b1)
(b 107
k0
(b 122
(k 0xb9afa3297cb4172a7a69262b8d14d9eb13)
(b 130
(k 0x2bc5395e398614dcb42bd122ce5b4acb924d4e39835aa4611f5614dc4c41d152e6b624659499aa1667198e96ab)
(k 0x26e2628ce46556415e5a20f1d465ee959867a88c99d15136578c3072e4f5a494b15c733dcaf3c4f50f54d95657c4e7289)))))
(b 111
(b 169
(b 180
(k 0x29eb32b4ccd14552352c29502448b8a954229cb330db69a99f5b)
(k 0x752ac9f12b4f9265596c772c4296db558ea83a6273aca7b94267a72b31139988165e967fa2a95b8c56e6a2b6b1a4a2a6d94b559ef0b))
(b 179
(k 0x5291a8310b91a9a97840a75e252b74f70db5291a9a902679432d09fa9ac69cab227aaca965b13)
(b 199
(k 0x1dd4a22a3b4b8fa1f52d5595e63123969f2d138c88ac47b8e2849667ca2a3e9629324e858b319ca99187d2a5f2dd)
(b 209
(k 0xada9a9babf154d50951d4b15b4dd3a53a2af5)
(b 69
(k 0x14b8ac1cf556d4f4cc719eaa5966b1a6688cbd0951c52616598db524612054d14b85b771f23)
(k 0x2ad0b454f5266f9041cbe2a849eae3085cbd138aa127aa8e06959aac9d3dd139191116ba2a7a8a94e6887729eb62cd0ba3c8cf93d71e53))))))
(b 116
(k 0x289427ba7d2d1ee6891238ab222b691744fe929c94552ab3741c49d4f94e309166892e5992b1cd420b3449446142ca10999cca2a91f556e707725dba49d1551d2f2b6a59bb232971955a56db)
(b 108
(b 160
(k 0x2867238bdcdb194224e248cd56daac28b740a725e931d6a9ba3ba4a5592681)
(k 0x2ad23375254e4574b5653dc9f15638829e3aa5b54cf37503353d413ea129e3a13ecd4d51996a5649852e327d355560ef2f32d116eb6c96902a69a21baa6a6a75134894b59ee7))
(b 107
(k 0x475e2814fd33185133d423af5b5899a7e2697a321371341e7e32b2cd103fa74651aa812ad0b66aa405f4fc65a27c9aaa1)
(k 0x13983a928912b50c4cf72748d12352a2a7c8d2498ea13f2b4f54924d4d7888aa947524dce13f91a42754bc476ce9fa57151154769af9256849f28e8ee50a7e26cf354ab))))))))),
(b 76
(b 98
(b 212
(k 0x145525633e52108ecdd27a4a57551464a87a147450f4850611290b4913c8a71)
(b 199
(k 0x19f4f4553d11195a4f551b50f121678da88a6651a3a389d749)
(k 0x79e451b524cf2329faaa90a1e9e871d14cf55e3646d3d95e8467a3623b3d49e92879e624e8ed24f34653f5166e12a5dd256960434b3e5787)))
(b 74
(k 0x9f274b6a8ceb133c8a4a51da55946c134502c53e55a14a3b691425d1d4f8fa4eb3c17c7f16c854f9563e91151a044fefa188ee51868a7cb128cb67f92e04b7522aff5155e95)
(b 194
(b 92
(k 0x16d3ba569f28c4adfe1eaecba93eab8ae27ca344656af)
(k 0xb72bcb11a4ab5649728c9d23a2d8519053d3b89a0f920ac4b74282656e478e46112441274db6d0394e95e4bb3c4baecc69324292e5593a5d94603b9da3a9f2aca3274ee81))
(b 170
(k 0x8cc8d3b59c59e3aa2cd44767a5594613f3ba39627ccfc2554757b1b2b)
(b 122
(k 0x92950e555634b71cc812143ba74d120c2d95e8e93a9710948da2b589acf5095cd4f504e39daaa888645966b5563a05b57a54b744469216569f)
(k 0x4f5714a92e51a42d0a8212b6d2bcbb28ceb63732a2828cee3ed144e9b4bb1465d96257a5722410391154f47295ad290916da132478e48518521554daac83ba7c8528d02b7))))))
(b 84
(b 153
(b 194
(k 0x5b5879dc855727f232c5354dc38eb69dc9c16b234195e4d89b2bdba1037b27c454fc27d366931c8758cccb1b62b4a7690a669382bd9cb59ba471d)
(b 230
(k 0x27db639284f1655593dccf0844a89f4d9ba3e887509744cdee50a642be7618d366893247aec4d93e339724b96a4e99e27c4fa6d3f389b681)
(b 206
(k 0x12e589372717b9ea6eb4c745eedaa99ba92a6f3316d9da8e93a468ec845893e578dd345373f)
(k 0x1539909adb5215c792db8d27b892b1d0f3ded21ee69206b271099b4a844dd99c293f4767aaaa4a143712ee42cf))))
(b 118
(b 98
(k 0x12b635552563eaaa71d4c4d0ee8edb4a9)
(b 74
(k 0x48d5657a3a8f25ca7a468e8be9f)
(k 0x1dcaf2ac9509f84ac4970959fce336d0211d4fa3cab25c6b374832c4720e41154d844a9274acdb256589b6e34fd1d408da11e6d2ecb1374951c8532c4dd4749554d247d)))
(b 111
(k 0x13f232545f0d22284a1c8820ba41207225bcb4a92841ef3b2c7221a6c2548204be952c46920e9227d9e5b8ab3c542e3)
(b 97
(k 0x84cccf527f1505ba7af6b5c8d111339fa2291b0e96915719eb3b159679e692a2a9ecac5b50f909ee19f4f62ce35b5674467a2234995a2b1d)
(b 83
(k 0x3eaac630853516c951bc7b174f525c9d2c4a11624e8b63f94299)
(k 0x13634ad4814ad1123c9713d9da664d9d20b59ea6c9723e3a2542da3c7f25e5612a7b21c8f0e958ab643e3a9b25ccf2112a438fe5582d5d31d3446b1fd364b94315))))))
(b 92
(b 82
(k 0x3ea8c9f2c47f13e3896a518c4a9aae9f9962c6662676132e56256cb4ccb955d2756e467f96c16d3e7c8de6a9a24190e4792e4d87d3e546771627c87a5a94628c970a43d5c98ebb)
(b 112
(k 0x6473222ae41157249033924775c95e1c83babcae3f936454b9284e65d0f92b8e6248fe650921e896318fa37822c85492e4e626c732c47f5252b21cae61)
(b 64
(k 0xf6a348c5b4e691a7c7f25c8726c26639b8d5719d3e6e9dc634b6248e6548c25189f36a5aa10873e4d54ac8a0e695dd53e5a946af)
(b 94
(k 0x5b11b1c9523e9420391953f7531cf5284da6b0494f8fa7f104354e63b91e3390661)
(k 0x2fc24af0773895e918b630914418f9438ce6a8ee378f62bc414ad090e6918ee714fb6ca11620734e8b6958e47f424670733b9c53e3e92e548124f6971b49f1cd42c7)))))
(b 82
(b 68
(k 0xab91976589328f1dcd521c475aa348ee3f9069b1765c9626aa5c2ed2e5c9527fa225ba8c2d91d25c8319ca33b93b1fc5b34432d9f2b4b4a3848639349719c53e3a9596e469f)
(b 52
(k 0x13e4d1f47133d152ac23d727c9360e634a6c5b2dcabc553e63c8ca30a31c56d46ca66e96e1c48f2759f0901ce76b94e9324d88dced152db1d4b533504e34f88aa74b9444ff4b54677)
(b 44
(k 0x2d49d2c4ab23cb92a4971f42c26d4d9725892e693fc9697215b5cc653b15d3a7711d6a99e5c962b098ebb)
(k 0x26a6c9728c7709fcccee3ea5a51a56ff2ec398e2349365d8518149b1c4a92e8b126c7133cda0ee9d25ccf264b723c45576919069b31c33e5688ace87a3a75a7c9af1))))
(b 80
(b 52
(k 0x97559464c93a5095f1507b57854c75364793a589328d8a951be4549425b95e4793a4c946d509db691e50854d84a15dae42a4979e89750932c7)
(k 0xcf0993695227af745450956b0a366eaa4d226636895770f1749da569e84dcfca32be2a41bfcc70c7265692086204d9478d20e4576a28da349520af7bb1c694563612ebb6796e65))
(b 94
(b 68
(k 0xa48c2af1acd51a51b424292bb5889dac4d64ea1c4955209aa92ee927ba3c548d28313e5d946df88a5b8da06dddaea4e8e5556355911d4cd8d4eca320bde922768ebde3677)
(k 0x135774946cb120ca107faee928d91ec89065b942610f726e9208a365b942419744db220d7153e49f31cd52c6922566b1350f5096e6d))
(b 96
(k 0x1b612391246160559514a90398429f114caa2952db284104ee4190e23a418e4b91eca92accac730254956ac90e3b84daa49f2c5e21ddfe07347a7cca3e4298ca58a7cb90b17ca848a69)
(b 98
(b 64
(k 0x3e63a9b2293e909727b4b49da6690a5696a1c4ad9e83)
(k 0x18e450d46346a6589732c8f21c8a6920c3d1c43f8d513e7f0d4135e283348ab27c7b23c35638475e2f923c9f31c2bc9f638d24d976559fc8a6d))
(b 68
(k 0x19a66af4acfe1c50691a7cb12acc725cbb28c24aab348c7116365d8c72ec6f27c9f8fe8e9f269a499e8f)
(k 0x5da1c8f27c4d31c0f55e2698e7125c830e21fc6d0d5362686d4196213e1ac3c4546ccf1c51e69))))))))))⟩,
⟨(b 103
(b 84
(b 95
(k 0x4350b5c6d)
(b 70
(b 45
(k 0x2a50b4fcc71155fa643f5336bac43097e3a4c34f65292a0e59810e96238d89ac948d3a61737)
(k 0x9aa7e3f15c2f11c22e7e9d887a936b4ed3f919620251fa2cb358c4707e1790d3b15e6e132378ac43a588c4de16112470bcb30fcbf159870cd16fd))
(k 0x22a516b9bc8908e592a40452b88d72711ac22ad7288dc164571257259916455370fd3f518c72646e7d)))
(b 126
(k 0x10f2cc2cc617ea8a46a2cd92925191256a068a9661ea9426e455091a5694a9996636a1c9b)
(b 98
(k 0x958588a9fa492a8823ea1e54ae53f21c5c90ea4a7ea31b49b)
(k 0x2a48703fd0287a26612cd7e4cd16154230611b9671752c4953440a5a3089270a16598e12cd17235c891cd53d2954d116b33fc0dcc221cfd5269))))
(b 82
(b 126
(b 164
(k 0x1335133565524bf184a339c0f53296aa2b297e51d0448d33070b39e54a2d9166685f4b936264c251cd40f3335294695a5a4c97e55c17d4252a5c95b2e2b13)
(b 180
(k 0x1553322cbf2cd3512b2f8fa2290e70a6a59a5c61)
(k 0x4d51341ccb4545fd75031374ad039aacc385178aa928992b524979aa0699a945f8461b882348be439fa4da064dd4940cb322ca352d344b99626b5759a2617189cdd153843492e458ce51d254b3d)))
(b 98
(b 111
(b 194
(k 0x1ec4c5b3fd2d3e4536267894d7f924a928c17cb62472d4f4ff2494655)
(k 0x4f52d59c25b238aa2e3a9fe1e417e9a789fe49154a389cac9b2a252c17d12a69265a519668b9ff191132da46599fa2f9470f))
(k 0x464b31543d1b5570aaa91e4d90752f817c550f3f59a4d91297))
(b 168
(b 194
(b 120
(k 0x8b44c9954495294754d41345621ac64904c9e47e309674fc37455164bc74918f69fa2af90a6cae7e8ea829aa263da524d9fe5b)
(k 0x27c9516c8b25c9905b5ca6ca30555c82fa5c5528c51aa49a3ca9487))
(b 187
(k 0x33d150cb67cfd3140d1b0b65999e5694a51cac14b515c94654a068d92e0c2cf2259735)
(b 166
(k 0x1973f56d2948d252952d49d1926aa68ea9694a48d5f5ce7b2b)
(k 0x895cacc4d2552528c61364ad31c4d6b699a1e8aa4626b0f10f3d4c52946c9b456d605b65d64b94a487294cf0ad5c99e5496645cd65757))))
(b 175
(b 63
(k 0x30c54f143eae4050f99afcad05d1d57e59a5c790975f9662272b4953b12b2fd24e14aae48b08ac6d3595a7683aca0ea78c55074f483a569229b2b41d254fd3d2b43dc3e26cb)
(b 70
(k 0x1656351341d0b2545cd346d054be692a8ae270a569f8da061a4a54a565cf40dd523c9162271d6592e2f4db0f029a5caa528f23691a6392a569172d10f4b66a83a768da7a4d64ab3)
(k 0x5fa6ca50bd5285f1557e3da5c791b443e3a2a9f252aa45260e92a268c88a2aa7a0c34941ce9465e22b3131b54155e1ecb)))
(k 0x43cff2cd2d12d3fd7f010ff5492a679365694b133345696626a553fc755f8ff1d53b2cd3204d5fc3cad252ff4b42ae379aaccd331)))))
(b 89
(b 122
(k 0x44ca5061549ae5f1528709ec4c953fc23348ea639ce788952a4852fd0f474be6b966528c40d291a55725994b51053aa4d20a71588d0a459fe4b)
(b 158
(k 0xbf0adc2d1d4fd0a2d9c23c97cb32645258e692942b50a3e9662534552b5c87)
(k 0x214694bb1c133232688510aa9348da4a90ebf22cb32e4549328b87e43817d2a3ea62bf2cc792d8a92fcc34fcd2236996b94ca52845c8f2548da226612e4a1349325290ead)))
(b 166
(b 54
(b 189
(k 0xc2c55b2853c4cd31c991e469034ab4a14294627b0b22c3128d8529acf52932d70ff4a99e368ea78afc18e51a4912b484ee92a519c951b45b6797ecb)
(b 179
(b 188
(k 0x85a9a8548c55d4a6593e5191ad71494a90a7f95a67946a1)
(k 0x4b4cb45c35d4aa69965c8d2969fe0ff4a974693c48d295437516d429fe32cb93fe9a43d9c5452d91a4aaa9feb49ae16cff3646d32cd722ca32151da6adf15))
(b 194
(k 0x2dad7264154ff67a1616a8a4c90e34a844f5ae67942a516f26d4214d3db36c2b3d4a7398e4c91556e3219f3d264d28529a428516d65125cbf2f557919fe6593d8b94695)
(k 0x22a9ea66d745c42a2a938cf1b6765fd9c23699a6a7a4f62e2528d99f374cdae9697f3548c2e6d6b192d286b699a3a2a2a2dad2591a2f19))))
(b 61
(b 189
(b 102
(k 0x2fccb29427ac71b88645a1423b492fc6e2191656a2a15b65a7a8e8dc253e59e69)
(k 0x14a3d254ff04ab3c5b4ccce5f8c2cb36403ea7bab7eb369db2c6e0f8cf26c8612b5b2d853d6716ca2cb8ea142b715659ae25532569368b))
(b 126
(k 0x25cbf2348b2640eb455697f0f0cf65916a514a4face9aa5699828a94a12c8114a51685)
(b 175
(k 0x5666f1d57d574b45c93e4592e14f4cb2cbf4a88e9a49954d245c97e54cac256b98592e2da3b19)
(k 0x2b32b3e45269ec39f293ac68c8e95949bb3c744a66e87a66a4a2a58e3233ecdabf0b61d1d95d6c5ca1e7e9b2a4a3252895ae4be4da845ad678ea4e8c84294aa91e45b22c970953494252ae65717))))
(b 84
(b 189
(k 0x142a51858aad6cf5644b07c90cd2bf2b2308a21653d0bd351f59ecb)
(k 0xb7a6efd49d15465230f9a6a464dd3343d356bdac4f5ae5fa6a7ca5b3b096a361e30a7294a4a8aa764ccbf4066a25b158cd6c0dd722d8abcf5735bd336bb0f2b))
(k 0xa544a2c43d165f86a52aa49b2b46599e2a54a3a98f1719e5f8fa4b95a5289e9a4a554c8c33d4a3692e388fa5fb5c2bf2b3f49b5ca7e6b8da1153488c6d2d69b21d7ea1))))
(b 175
(k 0x294b31649f4ccbf2548a94a949e234ad69712a2d6959c2454650f165424597eb9)
(k 0x1731725cbf0b5b1cbf4a93e4b99a852942153e4b866c2d1b52b5c52519455721ceb931d074fcb1668257152fae5e2a1)))))),
(b 117
(b 161
(b 111
(k 0x102a14e4755ec1d5ef571f695a2a96aaaa1a8e7152d4f139699770314b34d663a8e24083b9d5424f94617cf74c54b454fb5652ab5)
(b 174
(k 0x509769329c89079498ca8d16d949766da46989834d543ac8bb8a95675)
(b 120
(k 0x11a6dcc53913b45a9e9195735)
(b 201
(k 0x1072b29c8391953d4364d8354e6a7b45d2d2728ea2e16a95194b3536525665a8b2ac4b5164994255a9715)
(b 210
(k 0xeea327c8f20c7b0713a9dab32b4a723a91844d353241db62575356d3b2ad434fcb39a93f2d54b48cdb3a9cc52e0e1db1d52e6a61)
(k 0x247354b45fd43acc753b53d170d396a623aa2e1f7732d4ed50cdb9ad2c94b06a9896d6d2b51e477b))))))
(b 111
(b 193
(k 0x4c62ed309b42e860a3312ed1747dda15795914b5a6c1c7140d3912a047aee2240cc471a1842d2a8134cbb76a9a9ccd52d)
(b 169
(k 0x1574d41c2529ba192ba6ab29c9d52d056eaf935aaaa81a3a9ca221375752d034e686103315345abb47156539b1cd441d355552a59a5a81a9a1a4772854313c832043a8ee4098536bb)
(b 97
(k 0xe2b3224a12ac34ce2408e651a229509183a525aa7275079a18eabb)
(b 89
(k 0x34f0e9c9f72307e76a9a9c828ad45d1a481446ae1a5034e511bbcd459850c7e9aa737755c774dabe2ee3f8896a75069205362a8f24d622afaaebb)
(k 0x8109a9dd6a8b9ae9529cbb0957d96e96a2e5092b5da6cab)))))
(b 146
(b 201
(k 0x11794ab4d72fc9114e9ea2e9936cab2cc4f54d94a428ba1612a8b2ac9b9aa8430a225391e4ed194ac8f44536bb)
(k 0x121445174d48eaf69097665a23772d4a713b4d8e6908a1cc4bb88a7c2d30b47d1145e0e27ab6c1d8d45d4f2ccd3534cb989419092150d6364e6b4709b9a92141d114a96669890a4e9b19))
(b 126
(k 0x111509114d49e1fd0d5d4e4b4a6a8bd352d041a648b254be5383ad2d074544f4b4952ed375714d5094e2ed2d4dc6446888a64cb3a9265393696839a35111e49b22238a64fb2ed2a9f)
(k 0x46932a69b6954b44f5224ca62d31219aa9aaca4698a0a659d42ed355655a909364990512c9b345113a88b53cbb4ed5954d6350c47a4cab29eae0f6bb3eca5956a1a9d171214da066896aa9a4e331d)))))
(b 152
(b 111
(b 97
(k 0x13512d849766b90a3bc0d1514d81aaa9c8ea27a6c534bb4d6065aa628ba561a677216736f0812851735c50aee8711)
(b 89
(k 0xa12541439b5996e4aa0eb19167544438a3a4487748b4c8388a3290a6992a34d353a8614748558c49244a3a6a043a902136811dd0b2cca381aae2634f47622bb)
(b 161
(k 0x1d48113c5521cbbbba9cd504d73f4b819a277096a054a4997e50946b5)
(k 0x4ad769b2dcb3294a14b450ad5390855396a509ae0959ab5c8526aa134d1724ca52ad02222a7157438be33a229b285762c69aa5e556ae9b444838ea52ad4ef19))))
(b 126
(k 0x5da3aa3264732d49f32d570b4a1576ab8a3c8d2d15753cae0f050ea46842a9ca3a84914d60ed10959aa828ba0e13f4323535264bd9ea7311)
(b 161
(k 0x17e731aa40c9f51d69a596a95a2aa332d570b4a9ca522ccba196a6a8aba4e2a3b956d1)
(k 0x122d116c7319d1103ad1e96a6a86a327c465663448534d112ed1e65845c8cbb5e8339a28f244d522d260dbb3976a317755cea9a8eed132d4f1d))))
(b 162
(b 111
(b 97
(k 0xbb4a53926a5dcb54747cb2a928fa72ac97616b0734e5a0ea713b4b54e66b6314798a529ea7311)
(b 89
(b 112
(k 0x25e895851d55ced444c3)
(k 0x3aa84a3215111a41a4c28890ad35644f586fb12a3a9a64b5873b51d4455753e6a8110742830d5e2e5ba22509354e5f68b11f9ea9e76a8e25b074a6ae8e92f55d1d4458b53e6a77))
(b 169
(k 0x4c63f074b455e2e7db4d1118d45e6294aaa2ae9534d4f9a95796a0498a2e9aa5abb15783a9eaca52aa856d02b59aa7277)
(k 0x40cad2d2ed554a53908ba54a5409a696ad461e0e8b895c5d35aba729685ad5cd34c4bb4b50527a2347))))
(b 126
(k 0x1175745d2d25aaba0b2920abb44451d7d98aae82822d438fd1c29e0b579e882a155796c1c3a9465b9664a93e4449f22cbd39a5b35)
(b 146
(k 0x34d172d2a4a2eaba22196a134ca52fe62ac977074741171d4fd9669aaf35)
(k 0xd15eccb67c67215391cd114155709fd651e2f5b669a2e5d81ceae8934445b2e6b1d27c3eda28ea0a889764f865cfc55bed292ed1d44546c3))))
(b 167
(b 111
(k 0xbbb1a5f2d45d3905dcb5ab090a18392d4a4bb2cd0e7dd5c96a0e7da3e5d84d99cd3424bb51cb5a5894c5d214c51f272a69572d2eede9f)
(b 123
(k 0x1211472f60e90bb53d4b4ab9164c8ee4aa2e96b5ca6a2e9682665b574fd164a95709)
(k 0x4fd34bd24c25ab343c251f13b4fa5ad712d9c9212f5864b5398490e5d9b6a39da1394f8de3b90ec35a54712b83a5b0936e7ea3)))
(b 123
k0
(b 112
(b 111
(k 0x424968ed1d54d4793e69a6c28d1e6ba3b111574d93e14d8ea6d292cd114d51f4f)
(k 0xed22c26e9b1d4444d926849dab330c4da3a163a6ad3314a60a4f84c50b0727e22d714ea39865e9da8491e2634d0c3a394e84c1d0a4f81d5da8f184c351c9f4264227653c1e22a3))
(k 0x1436594684cfcb529c22f49a1a469e89eced435251f286d376a731124c2965a8f9a6091a5b4c8f6056520452cb53651cd708e1227569b03434e622b9)))))))⟩⟩,
⟨⟨(b 171
(b 154
(b 156
(k 0x2a7310699888dc9e574d47d4749418b5b54d25a0a86a5a4e8ba931909198b4c57a4eac8659af2ba0947928a9d54d12be628d)
(b 196
(b 120
(k 0x849d51549459e3692d8c3a9026f92b551154598b4706bdcd16629be4a91961caf51d272b)
(k 0x8d399424a83894275234d330b14af1025b8ca4698d4a9a2d70739ab7cb48e656e564da8eb30ea409624aa625e9be5794285))
(b 124
k0
(b 176
(k 0xbb12b55d4762884a2d96752bc4ac8d659625da14225a295a8e42a3298976b3)
(k 0x4ed492f665ca5412242bcd15551b9d8b69d4852ecb342e528cc5d31045b452b5991a2132913c5929c9b236ae11294cac8d2bc5eaae5ab5ce64a4257092d5164d91e75234df2bd9735)))))
(b 124
(k 0x16a7ba24852449d23cb1069214de5da2c399fe42a1209eb317c39b250944aa4212755ecd212954a249b5d837a25474ad0326d9245b14978d6548c2095a0e5ec52353a5a916af)
(b 112
(b 102
(k 0x814a55d15c8508f5348b3f519328814646f23c47abdbe42a4cb31292888b42a2e22a822f9425a81cd6b2923d6650423ca117e0f495e4ed6f845a52512052b17d2f285052d69a89)
(b 109
(k 0x1125f464e6309022d8ce4691e75099a2d5749dae478cedf254309be468d239abc3a87305139a66abca5128d9dab3)
(k 0x40926d7314a1254a72cc0e6816f96620ea6b5c810e4b342c0caf0893989e339025095e9b024c1ebac6916a0a9a4282069b5d185075041d69a39a15ae53541484893b51b089a4a528dcd5be8d)))
(b 160
(k 0x29a4c82a932812dc89235ae569cc4692a34932449be2048d26aa389e3fe4e9991e756ba2c185fe1745f154814f48f49aa4264a94991a2a495449aeaf)
(b 178
(b 76
(k 0xab93d336ba128b2845b0534e7576f9fab4a129ea7424e84da533459be3191eb3109324d7409a20ee4f0ad8bf0e7ea4f0923d16cb)
(b 88
(k 0x9319c7332c8b0a12aa750935caf0a14e8c2ba8d60c33d1ae9a53839a75aedf)
(k 0x1533d24a4e8456ba7a0ee9d29cd7a6b7d5d0736b84d55e4f26a733dd1214d2c8e2774eacc08a73344cb9e81ce3293275274f45d08a4e94e6bd35beae92a81)))
(b 184
(k 0x8b2541cc8a4a96946d673b37c116b6b482ca74a98d9434d0736f9671906b914d122e762a49e916339fab48d29d34495a68a6a74cb8ca04348b66885554942579ae24cd7285be8d)
(k 0x1ccaf57509167191312be7a1aeaf2048b2a5fe8d1166b93a116578e693224b30a146cea8ba4a6fb5c1ad02338e23495e30a75334d)))))))
(b 123
(b 161
(b 155
(k 0xeafb12fa8ade2ccf199a8f294651b45d21)
(k 0x5b9d4a1314932249924445acca90756296e4289265942549352656685845932f1574a153489132b32a443690b3184a9514859d8af3ed1b455193c52f4352147d37b1ade2769abecf13169663))
(b 126
(b 148
(k 0x1334ad49584ff55c998852c4b72460a95c950305eea71949842c64af3fefe2be5e5a4b72349125417e622b8ee37d4eaf153f50d)
(k 0x932045d1c41031983a84af2246fa34ad06f2bdbe990ab93c754cc8722ceeb30a6996761294ca8f4d22ea2cbe2a55cff8f84668b7f5a53513caf9582dd0b4d234ad2ce4afb))
(b 146
(k 0x2547526e8d55c89264b3)
(k 0x9e61215570ab9d52b7d902b19e22060a9990a081a8c646f55cc549c94af09209ed5cb71583840b14b72bde259898c7c28e815164a13e75988af27e5f1528e53aee9792657cadf6ff))))
(b 159
(b 179
(k 0x86aef4d49418b4d7697a579f629a94a4afb6bdfc49cfb2bdae7fa1a37d0c0defb92a1a6b8be0b3a6c955966d0d34d0793a9c6b83ee6f7b6293a598bdb155e549972f)
(b 102
(k 0x11b12742cca1bc8f59bb49d)
(b 95
(k 0x9db14b34bc9132caf171929a698a0e57bfc15f3d59a624884f2cc852bd7650996ed)
(k 0x8b1312858ab19beff2ec85224af3b42771ba6a5e8382bd773b20e4a262814ed2952c6320c9ba3e8ca96fb4beaa86b5c9d))))
(b 117
(b 179
(b 154
(k 0x28b1b4bd2542d4b00aa7539cd64ea2ac6a5c253d2128dade92a628ca8e9e8a0a1aa69d64eff)
(k 0x1430929d4d2a5214bd695ec7e8c293a8ad721a7ebb42f6a72249d50d925ee5e5d90b3fd215161245b4ccb))
(b 155
(k 0x2aaa91d4ed24c9d35c5157703)
(b 163
(k 0xf181b5ca750c2a5275dbb47da8e8fa429bbfc1ee96a3a0654a4e135a5a428da999309)
(k 0x1da1329c9d35c6324c818277b109819267693653d8c3b536499ae732f67fac6a594b4ed0384857a6c466c68d2130352d3d2a52715))))
(b 105
(b 155
(k 0x5aacc13ab35a95295c2469aae99bb4255f6789768193346c9537d1ad7)
(k 0x2aed7495333fd430956ba4a2bcaca92560e6b54e8d67f8c615739ad4631c4fb54dae1ae8d26c710ff4a9ae39ad4a949c54ed))
(k 0xb35fd6b09085ad612fd0dc9f2f53d54c8f3b4b124a152bb264d341cfb9d9fea1848a9c89274819589d2245750dfa29aa73b4a91ac9d37ccb42e1a0eab50f184a9ad755c5740ca92751727)))))),
(b 130
(b 103
(b 108
(k 0x25f054549f35c9c11d34ca4ee25e694aa74bb3ed0d)
(k 0x9928c25f1d44a32a93b50d23a459fa9992609d939265f51839a749322c4ec7744834a7438a16614a9171d57a1ab5092a2d127691d234a94241952d8e9522490a82a255e7ea1abb))
(k 0xb50a99784ec9d59c94ff2f4a69feaf80a0e25abf1fe1a5aa6c26686a757e4597a57a4c49a0e1fe4397b154165e7da3a474b59f67fa0e9d9330b63b9269d97c54ed5a898c74b33b61aa3))
(b 124
(b 111
(b 163
(b 112
(k 0xb1a3b493b45252a4d92659cc5154b453d6a44952bb8c28aca4fb29ea4acaaea521e4618b9da58d1d50ced9aa5b0b)
(b 152
(k 0x273095aa228b90a952dc930f949a129caa4b321248a2e4796f3b926ab)
(k 0x912049d4e4969094b4f912d84ce52a0c70954c544d53a489f6968a1a5275274ed2d6be9f6a3cf43a83fcbe2e76927354b44a67b394a8b52ac854e4a78c68ea7293548a3e1ced4f498ce4f94dcef0b)))
(b 169
(b 167
(k 0x771cc2565654a1c970a9399763baac1574d938a6d6e567ca5228a959c98c99952a3a967c8b6ca50b4b5333e65614b85d152d3e67293)
(b 171
(k 0x9a9569cab29524d4f15b558c640926a90ea559264a53158d274d4c6f712654a0655ac6a0a227d8199e4a918c9b224f91acab24d6abb)
(k 0x4a52d12d2a56a8ba8288902819f7271263187ca4c4b98d3920cab14d7d96a7695f274a885a1c63204a7a4cf95482d9528326c972ac7d9daa698c3e69e935dcacf7)))
(b 154
(k 0x9516a83a1212f5aa549322e172b25293a631d44449891163978c693a3a95154b35595a40976889362b451cc649a5e45e3a9526c8b2cd6b15)
(k 0x171abcbc634247341406197ad4934a96e0ababcbd0949cf954830dd458e5f0b4452d3e5772b))))
(k 0x9395f1d3ec11d86ace027da324f95a8a96a549fe9b42457a4c22f01458ee5da0a8684a56e44c748b4149d5491d0a9455338c9fa45a4d05054ad62a8ea755eab))
(b 112
(b 163
(b 111
(b 180
(k 0xfe8959541102ac9427b1ae3ba3a6f94230c64284f9a1a126b96aacc1c40cfe849675dd09aa9af2905f8c2952856a13cf91fd051948f4da074d)
(b 152
(k 0x5052b191ec8f24cab2a42b2a4ace333545c5f93697a6a819574d0b52a5661fe9b29)
(k 0xa6a6d0742c285196fa229494b4cd2f42d11a4a3a8f0b537e3a8aa160a976c65475351550d094aec6ab11e4de0e7c89b40e9b05)))
(k 0x3385f98c4f40512534fe9b094d560a7ca768e9262cd56ed14d52488a82a6a3a9abdd2d06395a5e3fa2253653054db5d09))
(b 157
(k 0x22dbe59912a684a66a89234612150b3ed5f1d1173b66655aae9782dd5e9329a9a9daab8ebf49293b20cab4ac7f2bd1d769af05)
(b 154
(k 0x234938eabc15f4549bf42332b4d83fa4c8ca2a83ad47bab86fa52979fab547aca4bd1d08ca55073085f3aa4a44cacb33f556b9)
(k 0x1f255907054cd090ab9395e3fa92a382ac5babad49b1fd6f51d2688a0a58c2d4f649a9b572ee3e52549a82258f6204a11e56b2d1572da4e20461968b54be16ab41656b9))))
(b 159
k0
(b 109
(b 154
(b 111
(b 92
(k 0x12f10bafc743fd4d95a4e4d63a449fa86a0485a2e849735356f58d578a88cc9d0b4a5158ea1aab)
(k 0x11da4aae45c2c2283c9d53d494ad8aa1a65a04524818ea1a040d36931d49d4b51d154341d63a8aaad42df))
(k 0xd728c9b37d093fc931262d68ea047ca3b3b4bc29a9f204ea2aadd46abc540cb40c9c8b8a83bacccb2ae9520480bfcdf24e3aab))
(b 160
(b 111
(k 0xa915cf70fe8494624e8e8121293a3257aac0e6a92865a12750a16952b48922d5614785d5ca358cf949cada62a69af2d093d8d4284946ab40cac4b62a54876c2d4d4a8a16f8ea29abf2a5ef0d)
(k 0x6157a4d270979d4ab99a4e28f3349d3b84a8c25aa6a6ab49569ea8e6688c34ed))
(k 0x14d6bccc734ed2b52d27434949264096e4d8204b634a74931d4b3034ace5246a9a8b0d63093a1851a7fabd571d)))
(b 111
(k 0x4ad1ca6a1645ac715205454c50d37c534e22aa164895a21d7751d0b45831c64a2a3283a929c8466c671a6a7b15119b9a0e4669a9ea93274a830b2c5f20c751f429b19204c6138eaa122cb3225bf2b)
(k 0x8d9f96709127399465e8c657926ff3f50d02551b092dcb342cea0d2954492611a9332dbf1d)))))))⟩,
⟨(b 156
(b 117
(b 188
(b 98
(k 0x48d674755b14c476a63faae979f649c54176de4f8ea49a6e53cac5793ec9)
(k 0x49a34c92c42552640a9c5893726d4e418fe4f9168a97a990754d93e4992a9197a53acc26e956491aada568b833abcbd3247b27e46a9))
(b 176
(k 0x84a0d02bf3a91a9f2c4af0bd3fa3291912849924656253a642ea824fa8a7da5e4692610995b047f46502a128aa4a8249aca918a0a257e0d6a148e32a9)
(b 174
(k 0x934fa544dd2684accaf1418aa569b93e4991aa1095438c23d8fa29d1546a6ea9)
(k 0x50a232f464c94742863ea6cac97859ea32f8a9527ba1225e9f24d0d1123f927159bc5c586468e9da978a148e5612aa1564bf465231195093e5f9924d9d4167694a97e931fe2b41))))
(b 108
(k 0x12b3b3b4930848fc739da7c7f2f4a70bd4c92a49a7a5393d4bd23495534fc7c24d5e5b4a992a9305)
(b 105
(k 0x495973b3dd05045658ca23f3d4a90a82d44496a699a462ea8924d074962a8ba5e26525514938f8959ad2f24d45829b482942659eea99fc8a81ed533354d153263e127214960a4f5ef1d)
(b 113
(k 0x7bafc972c42053e82a64a29ee9eaeaa4a0a1ec813dd058eaa493)
(b 101
(k 0x4dcfe8148c9907f1ad1d8fa562d840926464db0447cb68e88ea2d2340afc47cb6c9)
(k 0x3dd1f09364aa4494147f2ae37a569b8414aea13fac49781b51315425027d840a8436942c392e4692a97996249d4509fd62549261178aa12a5a562ae8147c93b196c103178aa127f3257e9f))))))
(b 146
(b 108
(k 0x6f24e0a97a829dc542627fb3b269d832a1cc11ed2b212422f47748e3e4d8b3c851f1ed1162cf4578c521caf1bc9f18a8fa4ede1052cc84cb1cd333f94f25)
(b 188
(k 0x64a9c9f32c951fc2852e4a95237932b14dcf908ea4c734a91a22abc1039b54c735950d54854c75232463ebd11d155924a9260ff254dc9b5095ec5)
(b 196
(k 0x131494cb2152107a3f90aa11218298a49a763164ac2ab294aa4314b148e6220a60b2cb19494e15e933153b5264295)
(b 92
(k 0x24c94c14a72045f66290b145f55e58849abcc594bdcb688ab2d6d3166253b3aae8ad3169307)
(k 0x2625694f0727682c94c94848fada948a99428fcc5292a4a76360ea0a42aa9ee8513154857a64c924c9f1fe4aa0a4223f0742a52508b141c3f98a60a8509484ad32ceb5d)))))
(b 161
(b 117
(k 0x91a0ceb69408834989a7ea5e4ca7c11769224913a91a2a92aa70c13aa4292a84325e24a8951ee9aa91263a87a39a6254a4213e49c548b29c6b1ee4ab3)
(b 152
(k 0x12654afc7525452d07428eaa7049c5596af09f40d155e844c5652a5)
(b 173
(k 0x15b314a54142df44cc898b97a919935d254a5091cc533aea5f25)
(k 0x7592a62529fa9f29c1d582648495673f1ecc90b65081ba04735f9163ed663d94a649d429b253c52f5f95a894f892cfc6b4647b5787332cc1294b33250b53cecbd))))
(b 171
(b 101
(k 0x157325254f52b2f4c142c2fd313aa062a92b4a95226c75495239e966c5133409253267a5992a52c7ca6a0e99a564aa5241cc15d4895348d1d494c367a2f54af7)
(b 107
k0
(b 91
(k 0x508de05ea952d1f57d237cb145f1fca52b41ee2fcacf953c5919d2a5495a4198a2b4894f63eaf1dc2051f4f55a5994a629eebd)
(k 0x1bd924d92ea930408b3d234a55490a78af43169a52a4a324c59e9e2af))))
(b 152
k0
(b 176
(b 101
(k 0xbf0ea3263e85967331fd1905297e73464b3a493d68d7b2cd198f84f502bf3c4a92cd0362c8c59d3e62992224730c99e9e2815f95e515752b507486333b)
(k 0x2fe2a9f4ac22abf2ccc94f91557a6f3b14a3b9931f41426d7e64a6e8195e8f8fe50b144157e90a8aaea3e65a9a9e8aa059489cc32cdb055994abd))
(k 0xb0c8d1742c0eb2b4d883a9b2b4fd7b59cf140e46c54cc25af635a562c33d2cd45296471f))))))),
⟨(b 83
(b 126
(b 166
(k 0xa523a8aa5699a8b4d2b50745d3515456a2aaca572d1698aab6a295a7ca670f14531c81235422050b0d224b3d4aac88d1a4cf185351d52b4755b3d)
(k 0xabcf54594c2c9ea931d4ec4c60ea4a9b1508a13140a64a14f4ea29315618a499f4d505354a54b170ab8aaca839492056541e4655e6a95c3c9eab287a468389edad2b52e16535235662b2d))
(b 120
(b 166
(k 0x5494a4d2245b264bf030c3cff33d524495a40824b3c81529a4266726397e14b252359e85)
(k 0xd30f41d2905be57258aa3a819915e50333e2f3b13b83a2a87883a04cf334c70ea61a521aa0e52a662e27c513347514d41d0facb02a29ce9914d28a7a838eaa5348116b2992950731ce733d0b49))
(b 114
(k 0x27ca909f469025b30cff09944e1e0aa8196952133acc4d297f8da6911578a5296a8a9898e27cf11d4c789a844c8264b2f1594754ec264b120c4d2931c6e2e826bc47544cda85)
(k 0x839e422d5a818da539561b542c7224a52048994a469429db3c292854c8f23891a4094a44d9e19f1550a8c8989ea6a52c4cd229a06ac9e20a113692899573d226f15748aa06928d68563932a9))))
(b 153
(b 166
(k 0xb156d1508558c95730c0d6d7799c3cb9cf52d)
(k 0x13d495494c52d48c48dae51a5b0b2465ba06b9a7a67a4a19eaccad039d9234ed7356d015ae9296c5c566570f1576bab6cd936a5af69d94b0e598ced4151a5b15))
(b 103
(b 167
(k 0x25b4b4ecc31873128c509364291208f7b5195aad91b85112528fa5093a17689274b24588b6391b51297370506627d5fab2a48714c559165869c8a593c814ec5928d4299)
(b 104
(k 0x18516232048929c1af73b591c9b26427b6b23936a13842862e4e90ab1)
(k 0x26f0b11345dae61cf49940c2e70393a4aad94e49562509361b35b52e6f0727a5093a4c850a748b9b8999290a10a7d2c606c7)))
(b 183
(b 188
(k 0x565814d52d5250f48c3498eac9ce78a4672a6b1d19e2eecf10a4d95a67d64a18e95313)
(k 0x4a50f11d3f53692c4d2b4ec40e3a89a62479869599f5929258a4a95852563134d51d4eece968811d4ff44cf14b6b2ad12594a322b3034ad2d494cf8ba464dd2d49626c7))
(b 203
(b 95
(k 0x44d42aca7b15113469325da0e6713d9aa0e428855da2a214a178a5a455674f626102cb80ab4658455c29eb5cde4c91e5894252cfd59d154643e75)
(k 0x4f5175650f1598bab503085406d30707e274ad18499118d22266953a5a10ac7478232dc8930c8522e25a3d2d1a4de29a2c2ecf29e91a50a0eb1))
(b 213
(b 53
(k 0x1d48520489234a72949941c509624e99644932ad52ca31e25d9322be9944c9715)
(k 0x10f455174644d8bb1647d12d462049b4553a17d971d1598aa8294a272b1492dd8608a94d46d74a52b4dcfa6794e2271538d424495a11d9ea2e752049916c69285070a18ea7d2d4d9bcb1))
(b 223
(b 201
k0
(b 63
(k 0x274cb4dd2c5250a4789b5cd154e85f65c74c51caaca532b)
(b 53
(k 0x2662ead28ca111795a069ba528ca1ea5a0e8ae0417f25bda6ea5a4651a2b6527293a7a8b99e91a568adcc9182662f2baca0e72a067182ee2a67519591d4c7264309764cab56349)
(k 0x3148f28ce326d3740c4f53681a4a8a9476510f5099e83a7291a2a95dcc568be509128a852a7cad2651541d3749))))
(b 107
k0
(b 73
(b 233
(k 0x13f1338ca30acded3e63cac9b0f195ab2a4acaa89371541c8a94685a1eaca6a96a528ca074b)
(k 0x30c744623ab48f15b2b28d4b5cd070a1a58288ead7204cf1a4a19ea6c2277351a962d2aae149956491937514eef715))
(k 0x146bb2662a8ca4665d2c57e2a71a4a6795b2b)))))))))),
(b 82
(b 111
(b 99
(k 0x6729c6f1cc5314b0ec372d8c640cce538de1cc672992b45452e2a95a77194245e7d)
(k 0xa7ada54891ac530953582fa3ca738ca68aa6e4bcec0c719119123d8a61ec6f538fa3591e1fe08c5f89a028aa54b72b02fa951273))
(b 99
(b 76
(k 0x43df281bd43992e4d8df1925425c928794e4a9365b9fe26d0a26c9514e9307)
(k 0x4d92e3e92a548b12dca929c5896e52a5a2dcfa5598495838bc7309a26a7d43d2d25a42a328ab8d2b20e9692a8aa1f17309641b99a25a7d29c955243994cc267))
(b 93
(b 153
(k 0x92c1d3745d2d40c10a9b8ea9693a670f454f3)
(k 0x276a4c6444a32799ea80a4e9bae6748959d9360859dab71949d6226c9acdd3b4950305e4aa6e7b9124789b498ec1d2b087318b6398231ccfa1793715))
(k 0x254611d42c60ea73e47ca6c299563194a232631d44ed0eada3b0753932b307a538ce438e6112737c91ea9))))
(b 122
(b 99
(k 0x1192c9728501850a5d4bcf9898e67d1e48d)
(k 0x226528e64392a23a630cc734ec9dbe45b47abc0f32b1f4854787b15e2aa3cf94a96646ae448cc68e84acac752246d22b1d3e47d89a9606b1d4971d3e51e0f3211d4f94ece697))
(b 130
(b 89
(k 0x242f90b2588ea974ac95aa43c8e69595242a96b9)
(b 103
(k 0xc295051984a983a2a7d2e49b1cc22a6146495518d6539368513b2bca9276858389a9cc318e635cb50f38d7289)
(b 75
(k 0x12e7d26c2a50a9a95e87a3a7c85263a9da6b074b93689)
(k 0x26c18e0e974acb92c43fcf24d843e0e7d1ac9b2952e5795210c43876a34746315c51a6d0a11d909f2974a85ccd51d2bca90b93d90e4bced1313))))
(b 178
(b 86
(k 0x1528390c5326a8ea428aa5643abd4b18c6722a21818e93078ea569704bc754b83acc4ed4ba4aba4b66a4251d52e428c861c862a7312d898c615f3556d562128ca932d38d213991eb9)
(k 0x22a8525cf7186732cc8f085898c22b94e4751ea490ea90368faa31050e468ce4d91e22a20a8c8a8825926c732c43d19d0ab7))
(b 66
(b 194
(k 0x3aa14be298de4c9c6338e657adc9726c952a444d1d908531cd1d8a895c4d2d5c825ce66b3a48530d5b08589c760e89)
(b 202
(k 0x2bc972ba764ed564b4c357430d2e899570f2653539a24a30839d546529320b63c8c63788ea31ac6742936b7)
(k 0x27678a6a892648a90e4c896c248ec3ce946452a432b4496313089a1d46449524d932b7)))
(b 186
(b 58
(k 0x7ca3cb726c9521426c86338f63195e276f9464e689)
(k 0x87c4c87214a703ac1d1951adcb126c9512d2160e8c8f52150789a82ac9194251d3dd134ae6a25a9744d2b2e4af464ab52e1e891138c9ea7c9ee9796e99))
(k 0x8f2a48508a5990a9aa963988caac735c9ea89)))))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40004100000000000000000000000000000000, 0x8bffa282000000000000000000000000000000) :=
(b 149
(b 115
(b 157
worker0.1.2.2.1
(b 163
worker3.2.1.2.2
(b 154
worker2.2.1.1.1
(b 160
worker0.1.1.1.2
worker0.2.1.1.2))))
(b 123
(b 130
worker1.2.2.2.1
worker3.1.1.1.1)
(b 117
(b 130
worker2.2.2.2.1
(b 124
worker0.2.2.1.2
worker0.1.1.2.2))
worker3.2.2.1.2)))
(b 125
(b 157
(b 115
worker2.2.1.1.2
(b 103
worker3.2.2.1.1
worker1.1.1.1.2))
(b 159
(b 115
worker1.2.1.2.2
(b 103
worker0.2.1.2.2
worker1.1.2.2.2.2))
(b 155
worker2.1.1.2.2
worker0.1.2.1.1)))
(b 123
(b 157
(b 109
(b 161
worker0.2.2.1.1
worker1.1.1.2.2)
(b 124
worker2.1.2.2.1
(b 130
worker3.2.2.2.1
worker2.1.1.1.1)))
(b 153
(b 130
worker0.2.2.2.1
worker3.1.2.1.1)
worker0.2.2.2.2.2))
(b 109
worker0.1.1.1.1
(b 124
worker2.2.2.1.1
worker3.1.2.2.1)))))

private theorem closed1 : ClosedState 279 (0x40220180000000000000000000000000000000, 0x1c0000000000000000000000000000000000) :=
(b 114
(b 166
(b 196
worker3.2.1.1.2
worker3.1.2.1.2)
(b 178
worker3.1.2.2.2
(b 148
worker1.2.1.2.1
(b 136
worker1.2.2.2.2.1
(b 130
worker0.2.2.2.2.1
worker1.1.1.2.1)))))
(b 109
(b 98
worker1.2.1.1.2
(b 112
worker3.2.2.2.2.2
(b 105
worker2.2.2.2.2.2
(b 84
worker1.2.2.1.2
worker0.1.2.1.2))))
(b 144
(b 118
worker2.2.2.1.2
worker3.1.1.2.2)
(b 149
(b 112
worker2.2.2.2.2.1
worker1.1.1.1.1)
(b 99
(b 169
worker2.1.2.1.2
worker0.1.1.2.1)
(b 164
worker3.2.1.1.1
(b 169
(b 84
worker1.1.2.1.1
worker0.2.1.2.1)
worker1.1.2.2.1)))))))

private theorem closed2 : ClosedState 279 (0xc0220100000000000000000000000000000000, 0x1c0080000000000000000000000000000000) :=
(b 109
(b 91
worker3.1.1.2.1
(b 75
(b 189
worker3.2.2.2.2.1
worker2.1.1.2.1)
(b 83
worker3.2.1.2.1
(b 99
worker1.2.2.2.2.2
worker3.1.1.1.2))))
(b 129
(b 103
worker2.2.1.2.1
worker1.1.2.1.2)
(b 164
(b 103
worker2.1.2.2.2.1
(b 100
worker1.2.2.1.1
(b 112
worker0.2.1.1.1
worker2.1.2.2.2.2)))
(b 134
worker2.1.1.1.2
(b 169
(b 103
worker2.2.1.2.2
worker2.1.2.1.1)
(b 114
worker1.2.1.1.1
(b 179
worker1.1.2.2.2.1
worker0.1.2.2.2)))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3.result
