import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3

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

private def cellTable : Nat := 0x10b854220d0481401fcfd7e3edf4f97c3ddecf57a3cde4f1783bddced763add4e97439dcce57238dc4e17037dbcdd6e36db4d96c35dacd56a34da4d16833d9ccd6632d94c96431d8cc56230d84c1602fd7cbd5e2ed74b95c2dd6cb55a2cd64b1582bd5cad55aa952a853a9548a3512853e9d4e26d32974aa51208f47235128843a150883409fcfc7d3e1ecf4793c1dcec75399c8e270379b8da6c359a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381a0c8602c14090401c0c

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
private theorem worker0 : ((((ClosedState 279 (0x20004c0100100000000000000000000000000000000, 0x40000000000000000000000000206000000c0000200000000000000000000000000000) ∧
ClosedState 279 (0x20440100900000000000000000000000000000000, 0x40000000000000000000000000006020810e0008002000000000000000000000000000)) ∧
(ClosedState 279 (0x400440100100004000000000000000000000000000, 0x40000000000000000000000000000400040c0004010004000404000000000000000000) ∧
ClosedState 279 (0x2440100900000000000000000000000000000000, 0x40000000000000000000000008006000800c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x400400040100100000000004000000000000000000000, 0x40000000000000000000000000040404040c0004000004000404000000040000000000) ∧
ClosedState 279 (0x4000000400040100100000000000000000000000000000000, 0x40000000000000000000000404040404040c0004000044000404040000000000000000)) ∧
(ClosedState 279 (0x400400040100100004000000000000000000000000000, 0x40000000000000000000000000040404040c0004000004004404000000000000000000) ∧
ClosedState 279 (0x400400040100100000000400000000004000000000000, 0x40000000000000000000000000040404040c0004004004004404000000000000000000)))) ∧
(((ClosedState 279 (0x400400040100100000000000000000000000000000000, 0x40000000000000000000000000040404040c0004004004404404000000000000000000) ∧
ClosedState 279 (0x8004c0100100200000000000000000000000000000, 0x400000000000000000000000000a6000000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x400040100100004000000000000000000000000000, 0x40000000000000000000040404040404040c0004000004000404000000000000000000) ∧
ClosedState 279 (0x640100900000000000000000000000000000000, 0x40000000000000000000000000006220800e0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x2004c0100100200000000000000000000000000000, 0x40000000000000000000000000084000000c0000000000000000000000000000000000) ∧
ClosedState 279 (0x4000000000000000000400440100100000000400000004000000000000000, 0x40000000000000000000000000000400040c0004004004004404000000000000000000)) ∧
(ClosedState 279 (0x40004c0100100200000000000000000000000000000, 0x400000000000000000000000000ae000000c0000000000000000000000000000000000) ∧
(ClosedState 279 (0x4000000400040500100000000000000040000000000000000, 0x40000000000000000000000404040404040c0004000044000404000000000000000000) ∧
ClosedState 279 (0x20441100900000000000000000000000000000000, 0x40000000000000000000000000006020800e0008002000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 93
(b 201
(b 127
(k 0x192839ea8ea1a7dac4cf2349b2742c4febb30c17f07b89d24f6825d91ab3)
(b 167
(k 0x9f9fcb302e63af33fb14cf2d4282bf264e9534f53fb24fd2a43f66e9aa66988b0bf475d065690a46cd09ea46bf5897a1d6cd4acb15499ed1)
(b 132
(k 0x3d51acd37c4dd2b7eafd232a41e723a0a329a85cbce3a8db1427671235725f93f46d2b47552d1)
(b 142
(k 0x62c8c993d4bb474a92ccd10a9689d27ab34fd)
(k 0x6285fd051d2cccd3145897ad1919fa7aa74868df435034ed6755e82a387ea43792f5674c4f31524b9665d9eadf4649d9b862b348d0c5669be4cd046fc74599e6e90fb5e90e668ee6f92e4eb4646b9)))))
(b 159
(b 182
(k 0xb93352b5155f54d4737c2e2e34a541aba62a6d2c5062a59a525fb6c2e5326f9765fbcd2119e549e653c4d57a438b121d291ddbf5751d724b94f0b1b3ae5312f4bb33e9ad1)
(b 132
k0
(b 176
(k 0x79d3d3d51d3b4ac37ec2688bb3cd755355f371e71917668a7ad50b968ac248a9a5e976e3)
(k 0xafa6ae33cd254e4e7355534eca58df52c5cb54e7aba732926b414646295e7194b355410b96f9aa579d73739e5216275d2cab30cf3928f32ecd52fe330d))))
(b 194
(b 135
(k 0x43e825f274b32ed4b4f493584f3152db49426d76d50d187a62a59e64a64a166b933c9b04bbf9c29727e6eaf0e2549a25d96a2bc911a44b49492aba8ea7af724ab08fe9e97d72e3)
(b 132
(k 0x46b254f4acaf38d413451d5842af1b7baf623b6157e564aecf3d0af9a9c694a3b2525271a826899a3455e5f9eb3107140d2e61966f3)
(b 123
(k 0x35a5c8f9ba4aaf43d3d52c98a4611f69505219b9ee5da4a8793ab90bb4ea96d513a6295e639765aa4ae7)
(b 99
(k 0x73b242ece364d9caf35443d9292b0ca8a4a98a829bac28ed2c26a7f5057261ac27a96a4e952598324e2652d5c65fa3b3d0736191e3f92e649d2f3)
(k 0x62c64315e654a628795e2a5313cda25db9c1cd66d5)))))
(b 208
(b 182
(k 0xe72f4479e6589b668ae421dbe6697a38e4a15ee3344cd2fe62a908e3357a7385e2e51e33916419563bb3c6290e5ea6e929b6879ce679be5d8ee9b048acdd27199226307678e35d857ae5beb5)
(b 186
(b 167
(k 0x15f815842becdb0b0268cf4f30cdb3e8e15eb5af9b65c95331)
(k 0x2a74b354db4dc71a6e27ae336ebefd5a519079a7ae7bec5c4966e98b22b4a1e1c6a95a4c5345379e8f54f4b52be97291539babe7196ab489b2d63335))
(b 176
(k 0x3dd3d3540b946dce7a6f96a61b8cf303faa4654ccb99e8c92a4b998c1c998b59e91e5d9a2619e6e7064c1cfe579ce5c9ab19)
(b 178
(k 0x1354dd7937cdb5b56153c36e5286a6b2534438e529ab06236828c9eb313550f25221aa971b366a9b6a3a322a577434d1838e13dda35ee833d)
(b 171
k0
(b 170
(k 0x3cd726f93a71cdc9b8c9344df38e7a57ca4e70a9ae66e71a7a709ce4d9e72509b9a971505352ee6e71a7f19)
(k 0x1072f21736b58d7b54e2a4d86fdad7b58c9b949e737071c566279a7aa78739b66ac0e4b3351d19)))))))
(b 124
(b 182
(k 0x74c1c8f3454f1a274c3c6a8cec1dd2b3ae664a7268cc49fb3a55c94df)
(k 0x39d0d53d254640ff1e7390e8396b578de6a883a4cc3354e71ce6aa3cb926e1b3751c6195323c7721c79d04b557d728c8b930cd123daa314cd7383366279ba5394f42befd669aa9498ac0d860f2b))
(b 110
(k 0x83a331b39d314954b40c504b9649be7195f2b0cd1ca3a5797671c8c9fa0e81871c1cb9274af39d1d43cf34662e9284ebcd074653f4964773)
(k 0xa6a468b8fd345be9aa533727e73c3c469566195ea5c949b9368da7e15f4d2e4e738c9d30e2f3108ec0db622ec9345ce45d1b4760e08eaf4e7374fd332a65ea3a68c5dc73d)))))))
(b 123
(b 125
(b 103
(b 182
(k 0x3ecb92acb121c0d64d4b97217269478f6ab90f3711a558ca4793a4196349)
(k 0x13e479cc6b08f308d24389ab931c27e567b92e43a06db0a6cdcc78ba56e707f9ea6e0c33d8d9359595798a420eb959fd3f4c5334848f2e46b4369307))
(b 159
(k 0x11a5295f232f4b12ac9f4d5214ac2bd372cc812362e908214e23c8ee26abc8b2cc8726e8d20646b9)
(k 0x1554ec8ce7073cdd2e4f8ab27c6b1dc8f43d31578f708f5791a5593b375cced0701c646b34b93e70838c8dce047c6d233f93e912cc2ae469591e8d1dcb15c891a76b925c8718c3992e9c9fd3b49)))
(b 101
(b 192
(b 124
(k 0x11e9195f0739cd5)
(b 159
(k 0x51b6ce7011f6f51c8f428aa62a8a9690abcd5)
(k 0xab23c274d64194612f794c485399561953d47841d3abd31cababaa4f313e5491a6d98e0ee7127d1e6a956235413542ea6538a4ab0af23dabeaf4b8bca3d31091de546f34f54b36ccb2acff3b)))
(b 183
(k 0x1954b479572332d3d4844fe46388fe7db6cfd)
(b 156
(k 0x2aea7a7b074ed1b484fb)
(k 0x13345c7141ccf3ec276f336d5d48579a7c8c50507418a3739b72b01fd6b2b4cd1746c973560e262a945dce03891eb557cc44d3549d53e46659b613f799066a89b234adf76d22e9d883caccb5a9f6c7))))
(b 109
(b 167
(k 0x8acdd2b48d7315e63cc431d7398a7ab5485410a395a461467f9bb3c348a346cbf4352148d5109ba06aa48c54fe67828e5699a1a7f48ce22568506b2ec549748d5349)
(b 197
(k 0x26a740714bcdd566a91a9e9ce659b73b246cf2d52122a90bec46db695a4690874c8c712353b49)
(b 107
(k 0x13b91bcd2b0f5aa8a32341c5464fbce9a2eb3b90cdc548faa594246a432531246ae2485ea9294b7e9b731)
(k 0xe907d4690e269e62acbb3f4972f49f3a6ab3713e1c89aac91a90976e70f34862e8aa4a91902cb15795a0691b6c455d27e91a7a8e29d0e64b9fa929d24ea965d942d5))))
(b 113
(b 181
(k 0x6132c23d0aaf2acb552ca4a74cf05f1dd4657962276f717d2e277373d5254793ab9)
(k 0x73d548f05191e4bcdd253fabccb0c25c89727673a468f33d5e659494ea14d5067b9cb99b9aaa584792f370479fe6e5a91ab9525566588bcdccb4cc9baae0beb97d885a496b237982aa92854553b41))
(b 121
(b 85
(k 0x2344693a83ae4b50b0a62afcdcc727d259d8f35aa0e28d9eaf)
(k 0x13757cecd5524cf284fd41c74a763e9426788ad54f333d5e0659babd4946d04b52a4a091a6a96a7485d45471494a08e25499e46994c72d55f31))
(k 0x83ad4b132c9f0504e3375181469791d0551455217d96a4dd9eaf149a8a6210aa31c45054d42a2b3757a34c508557a0e389fa525313cc854851a41d529d))))))
(b 135
(b 125
(b 108
(k 0x22e38ae4b35249d234ab972a9)
(k 0x152c313794a369593e5d880cdd4933c26f23809e69c9c53205f5d5f68d9955e5241f134e31c5524eae44750148d660e6a9579aa6797683038c8c5f4c90a40a2e48937579c64693abd))
(b 109
(b 132
(k 0x1032bc8d48c4951a3f9865c9531d)
(b 137
(k 0x26ea9073418e25594258d5c1cd52267654ed2b4dca94d9427d88ea74e3612ae4d8e250a3b25)
(k 0x595413d44dd764c9ea39a75291ea30d373cc9d50a4658ae42c5767a972d5048e837f8ca3a90a529884dc8e4a7b84bceca9284cf27c07ecf25cfe5493e9b19e5493a90af66eaf)))
(b 113
(b 181
(k 0x2e4973dc9d0814793b491c65cad45c9464bbec7197265aa4283494959671a324ec9d384a323e6e9b)
(b 197
(k 0x3ec65a1e4e845e4699dfe32831566193a8dbdd2b047a8cab9d97a5c9861e6af1e661a85f623c3fa74cb4dcdc23d725f8971d45543d3b49)
(k 0x9732cd530cb915e80a4aab9723dc205c725464f552452d364188e3d9e661cdd0fb09d423d5e0feb920c9b5599632caf799521025f8c29b3cd3a85)))
(b 137
(b 103
(k 0x40c9458572929b6589965fa14c32ca8da6e92c846591a7a8e292a422c47326cea3d4ab31)
(k 0x27aa12c4cb30c21481479617d96a26271155252d5864dabcbd09be76ae23a712144861a8ba6ec208555dc5314864abf))
(k 0x496a23aa62022cdd72fb4ed1d21acf42abc475e665986b696a4ad413ce925c9522fc8d32c9b2f4b90b9428ea32aa5219b9ee9d)))))
(b 99
(b 109
(b 159
(k 0x7b9aa95976813ccdb455314654145d23)
(b 194
(k 0x2cadb2751930cf547440a3a1fccb2d497475c73d3a48ebcc57a3a74a7a7998725)
(k 0x6db24d539c9d3cc9583fb1e627b83ce0ec92fe7b654942af3d4ad615560e3aa4a5952501ceaef53894665a4b3d475c6a910771a3aa3a969fa4a919e6b523286a0605f409e67f2f4c321e6e91906cf)))
(b 101
(b 127
(k 0xa5ca56d58486a829a89bd453983c6463b3ab6aca5f9867d99e46cc455d356db0626b015f4e95b561a59fb2507b99eb93f9864f9177d96a2537d3151b3d)
(b 137
(k 0x5c97edb3ecbb0719d91a5a9f72507f5c97e4d9f65acf507)
(b 121
(k 0x15e65464505073f83fcc5194955e5da6c2c2b943cf3a0a6a5d8baae539584bb8ca4a67498c950143c7f26ab2bcd5f3b08cbcd3d41cfe419564391ecf)
(k 0x8c9fc1e70f4f682585418ca5230d077b9414d54b36c4e652b0a333d41c4d6e2172fb33c97a0bce6e63b1525))))
(b 121
(b 189
(k 0xdb57ca4cf504f32650704ea36527ea0e6789ba4b2933d075955e5538c719fa548baa999ea08d29d8e34951a07f4d9035724acf3cc31b37a0ae29ab3ab2ced5e65)
(b 103
k0
(b 85
(k 0x20f334dc64f3272b08af929e73b02be970d8ca4acf)
(k 0xab09bb6d5e4c97655c64c341c0febb4dbcc5d9ea269ee94a4a4951a7e82bce27bc653d3cc3f9c67a8ba0f79dc653757a6c2acfe47b3c43dee9ea368265))))
(k 0x55c1236593aa0a157e57bccfb2a4297193ccea63aec4da7a7d865aa5513ed252ed193a9612fd252a50a13ad516d5e97ea94942e5331eeae8da72929d40e33b5c99662e3))))
(b 153
(b 125
(k 0x26a64fba49b7234ac8d45c1f6b991a3a8b95eb10a573b1ccf)
(b 119
(k 0x25e832347448d66a0d24236468e84babd373707f5297259859c8d1d41e92b12f49d9ce3f827719869fcfb4cd66c7)
(b 121
(b 124
k0
(b 96
(k 0x214a51074ea04e72cc791969909d5f99673ba41ec7d3a899a0d2526a6e09ac956dabc8cc74ed2b4dcca0ff1739d3b36c1dd4a20c77a0967234dce2af)
(k 0x52c8cc7264e91075f98e9d95e6d9fc4d55e9298e9da92b5)))
(k 0x32d24b1214a50a0d5d4991a1a8ba769b136c74dc0935ec8c8d4ae925a9074d99e9da6e09b9b9fd8eb3))))
(b 159
(b 125
(k 0x25286b8d375346a95eab87b97b575c9525dc5d0136c2057241898934e30808e737b3a2eb95e88752459aae54a02529c56323)
(b 137
(k 0x1528f131164a94091e3e8c20fb234dd1757af4d52ec929525d87ba4695d2d394fd174c502559b6b1)
(k 0x233372c4c736c4198e61a2e3e91ed52520fa58c8d8a5797e7ea568bacc2524db569655986908cabb)))
(b 171
(b 125
(k 0x6497edb354af2f48b9aa58895ca573504bf2bd556d97a29ab123425ca958d253b33e4671)
(b 181
k0
(b 101
(k 0x14158c8ce2c9354f74944eb1cc32f42a4d594857c94c5504d5918999c4bf494f731e76db)
(k 0x650f59493a5d9194a5335797e748db2bc246ab579aa5f9d26531ea2032b6d5e4e9ab293a51998857b1cdb524f72fc6193a559626d97e469c40a6c8efeb6a6d5e5da927b99682c9))))
(b 125
k0
(b 81
(b 183
(k 0x14b102276ab52d235797e9ea9a5c996c9294176b147a7a6398659b54bd262262a9042d2d5e9e97eb130eae9db8d21)
(b 120
(k 0x3545798a40a02b34e4e90ea584b5579665fb24bb)
(k 0x133649669b33c5a8a0a6d2b54d3543517ab99e8313fa0a46101a0c1d665dd253b256a491a5e9b64fd2b4cd35475174d8bf9dbdcaba925ea7a038b255f572f5494d9d65d99f37)))
(b 109
(k 0x20e81645313d51d5042cb5d91a1a8ba7a8e9ea9ddd426e0f012567aa2e9da1a8ed8525)
(k 0x46d5d3120491264d51576d97e5cac29898e5a8a4a148d4340fe9b5788bba53b4158b249e9c608f57a6cc736d3b6499e09775a62b0af4c736d7ea5))))))))))),
(b 179
(b 117
(b 127
(b 98
(k 0xb0afd3928439a562b4bf59d2ba390a15b3949cbf454858b8bf4e5432167e6f)
(k 0xdebb4e91646b0c16e6f3390a5697e22a6f2b48b2850e39a6c585222447922c73194854e53611529d84794e41a6c29c96e5f9126f4e82c9cd1521542b5))
(b 133
(k 0x61d555754b4cd133fcbf43c591657fa7a8b89cd866e89adaae8aeca46b43d3d596aa791fe9ba2efb09321d3a3097e5193952d16478a5bfd2745d0f10e8bce4f222f393fc931bd0ab7)
(b 115
(b 162
(k 0x8b4dadcbd24caf2b49ba429796e9f0b5a5a2a46a741c289309162da2a9093a1c3372b48b4bd0aab)
(k 0x10f271dc26e8549d5616137cdd3ec739d4b13d8ab4e24f613cc61b292156a1e42ccc41d2aa6a5a499e62146f1866f17))
(b 97
(k 0xc4bb52d11254c73fd072972d49d750e65da668b98e6f90a3589eb9e1e56d145957661aea22e5d9172ecf2e7b0c541dd56508de499767085bb9d0724c7f54d2d5ce2f39)
(b 91
(k 0x59c0ca439d6a51c84714f4254295a95e51828ec2e72a8d71516150a7a7dce4ad)
(k 0x958aaec932bd2d384b0aca22e8b4ce4245e7287a5aa33fc1ce6122d4b619c25ec8b2eca38a91728e5a3788ab0d339c95a85))))))
(b 127
(b 133
(k 0xfb134bd4b5aa841bd424391e4981e6c2531a4299953a3095215547a74ba5f887274a12a493093298de8f428872741e53e508e647d44a90b54e90e49a14bf174fab7)
(b 85
(b 105
(k 0x7fcbd3959d4b1072c96e5d90125e5baecc7aaa73513ec0cb5580aba969164ea0ea5a733104599e4e96e7d5a92e5f93e15944e6ea3a9693ad4bf11eb73dcdf61)
(k 0x4e56aa107d4e9520873e91e9da494249a4a0833ea748f2847721c9bb0adcfb))
(k 0x14c6f24c9b21d6e9d18e2972f49ced3fd6aad09c98eb52fd3a4681bd8e972d48b1cc153795a9540e69d1bc975a9165d9955b31)))
(b 97
(b 162
(b 111
(k 0x76ae2a28de9528aa8a1e9ea2b110ed79a8625f113cca9aa9119ec842aab55453d1bc9b1f8a5bcced4deca1db434f61edd)
(k 0xab54aec10b6113e956f9b69ea1e98afc096cf2b52a38912508fa4dad44593e5f95a55a2a11250aa56ac7))
(b 120
(k 0x12e3f27d86db0a9989e63291b14554a2b613cd314aa4307)
(b 113
(k 0x58542e7296df524f34c50f)
(k 0x101989e687c1ccf12a4f893c3ca17390a96adc25cc32a4b54e60e739ba9684e45eb52bc1bca1b08ca4e4a16ea6e42a42e74b56f1716a56821f1b4dd2aa18ca90c1d6e98bb4db))))
(b 107
(k 0x569e65bc85012a50f49444d7e8a9b67f9ce54a5424d86dd2024a97e5491a2a976176b76ea2c2b50a4a9ce3c92254a5a7d)
(b 167
(k 0xbf18e214894c4ed2a4db1857e5e99ead30cb528430d6e30cb721cbd2d53f4855222c611bc072613b5269f2a4972667f9da97a1d7e95)
(b 132
(k 0x25546bb1212b48d44ad20dea325d2a96afca1)
(b 142
(k 0x92b7421ea918521214894aaaa968ca3fd252ec50a1e7fda4548fa348e250d552d215bab7)
(k 0xa5ad4b750b74852b4194fe4a95a35872968c22ecb74490ea912a558255e76908730add2612ab74c421d2a56c8512bf))))))))
(b 186
(b 81
(b 187
(k 0x4c4cf56ad4af0a98795a6eb1cd7085569464ea1e549babf159285ba429ae3c8a93b4cf36e229fa0eb71564e9aa3c96e5d5852dc5f90b494ce366b922838bf2dcdd4ce1ec1)
(b 193
(k 0x28ca92156ee721e618a0a854f4ce0e98a749133cad2ecdb050c3cc76e95298976274854c4fb43d4156b546eaaa61aca989be8390a4891a7d89d2b5aac1)
(k 0x92c6e0e88a9a9e9272a61e2cb0f3ecdfa8afc1169f5b99e5d97e21e8badd41444bb7389eaab1143d8160b7444eea8d8a5b751746c8f928c18386064f31375555a5410ed2756e568c25dd461ed5)))
(b 74
(b 117
(b 92
(k 0x518aa48b0c4557651a742753e5db5453d3988a4293a2e3b61edd09f2b50a274c344c879390f768a7abf1b2751145e2abf)
(b 202
(k 0x61a3c434ead48b2b4a111e4e97e459daab14f89a2a9c9b683a8c739ba9f8ad519aa459da9b)
(b 59
(k 0xb79c9929b19246d2d10b075fa7c275ce428ed2157e3fd331e485284ed3d55564aac41e8a9694f56507909ba88a1e15f73d3d1741e72a3)
(b 213
(b 37
(k 0x5d5395547928c91214df41c4e56a4593655a4e519dab4aaa6e9cf451564a936458b5488f220f451e53a4693723d07519ef15)
(k 0x12abf3542dd364a9e4c31564f9ba5fa1444d6a4f98683a44278d6438ee618b7d04ed5587693d369d08acdd5f8d8b2c54ed3ca0ea3))
(k 0x9ca6c8da8a8a8a6c851b7fad5070f54ea2a445074557e45aac4ddea3ca0ea3)))))
(b 127
(b 105
(k 0x4e6aa87a0e2273741d4ba2aeb614b49695f23e1ea5d4423e26284db23e367b9393260ea5d04273134293a41d1354a9731)
(k 0x136bb284b502c2451aa929d3a823ec254a750a494ff09393a529cc3d1352dbab7))
(b 142
(b 111
(k 0x8aa850f4e88aa1e9da89d4186724e5174a552a5857ceb1b23c79185078aa54a8a2a23e7250a142151ea1a4e7fc848b9264d9460f30f51c8f46d5242a96dd)
(k 0xff67ad52a4db5c26e4a8a952bb43cc32740b69d5050730c91559265196a324a945576a12aa9c939548dabaaa29693a1571b4851343ca3049aa68a90c1d7e23d0f4940ad2a90a6c4deaa92aad92ad))
(b 132
(k 0x143392dd2114647828a849549556449454950723d5ac94b44fd364396e569164a9863d4bb518a3274ad455264298ebf)
(b 162
(b 103
(k 0x31c4ea6250b026f9ae44d15111843d54581a9f2137428b0f13c5b175ba8a99e4292a1170333e42b7)
(k 0x52c1115bc54ad4e926cf3b4c711552c9b5a86bc1cb74f95616c8756890a22b72b4954c53abf0bf4f8fe4e9365d9421fd564799ec9))
(k 0x14f4e986b731cb52b427e7f63890a3ca135d0f5baa42a95a3a8a2ab50a8a890952931fd4b2751557d2abf089639422826b2257557d5ac9))))))
(b 88
(b 103
(k 0x1fd4b09524d8e5bc1c5d847adc9543d6a3f8d64db9caf02568a4fa7521639ae4799e13ac74842568a90b5cdd5a90e11d8127d210694ea3c9b21d6eff)
(b 92
(k 0x146639fc1ae2e938eec302f9eec12b88e7fa0e6da7c2dd46a395a87)
(b 59
(k 0x15ecf52cb72ecc314b9293a639aa4fb6c853742dc7f6793e6390aa59564388a8c29f2557eff050a8cab26d765688b92b1555d473754f49d6ee7)
(b 202
(k 0x655ba6cbb33cab30cb50ab60a0e5695e4e8cf3062a6aa3c6b)
(k 0xc113961a2adb2bc6090a83a1e6b860b5c950654e92ab726cab8ab9ced28a59d4f35e2a6a98e6ebfc10ebf6d86bd3d075051143d277398e454bf304af31cdd2adff77)))))
(b 103
(k 0x1071557f92a83a1eb713ead26edf07f3fe4273a5ad7)
(b 92
(k 0x20e9f33cbb36cab31c9d09557b0cd53748f21c242955f88742a221e7211946f91e43a55114e9aa39c9f30dbab7)
(b 202
(k 0x9b30d473dc9d2dd0703faad7e4a9924e99e51a1cad0ad28d926e93a619aa679253b4ff3556e8f1255060e889826a8e7304dd354c31fc4e9826ba4a6a96d1eb5)
(b 59
(k 0x60aac5fa8d07374d52b4b733c9d31c2bd0655982c304a9e4dd5b851cb49d374d560a3c17f332dd82519ae47a0e6e9aa4a99e8720e57986639ba6a8c3354dd5b8556429cc6d17444f74b5829f)
(b 224
(k 0x33d1eb521c4fcca3c8fe6e8e73fd9e9b30c41d7e64a2a929b67f99eab2368390ea0899c553973a8c5d9466798e61855b3cc9478c93fcbf274dd3556a3b)
(k 0x3faaca335cad0cf4a9464d906b509d5b9be56a7c2b5ce579ba619aa8f)))))))))
(b 193
(b 117
(b 74
(b 176
(k 0xa170b5eb527cb728ca28ce3ea7a5253d5b9c28ab9c1cc7f1e491b0848a55c26489d1e4511f49151cdc4f9463c9426e922998fe93)
(b 174
(k 0x49c52e82b9aba998ab26dcf4728c385ceb9a966393e49d3c4cdce51b568da4e1231b2753339cd570cdc52e1ac1ae73f)
(k 0x59e6e88a1e90a7f0315b5ce1e90c9ce141c4dd76639da177291fd379fa9e93c3483b6a2d7375cd5f2de7e2f8a0d7d434dd3f4cd4f7b8244a19bc1c4de0e6faadc31b)))
(b 121
k0
(b 88
(k 0x854ccdd574ed1866393e5b90e7b9c21cf0d46d1545cbe8d0bb12d463ea6643a2e7b936499e4a5976a1)
(k 0x226fb0d274a74df2dc913547d9d28796e3f8c28d0c35581dc7313ad4871fc9b24d3a1373b90e1123c7f17d4679))))
(b 114
k0
(b 132
(k 0x98b555a50b247d28cc30879d53a3e87d4aa4288adc1e5925b9167d9be6a8fa1be50a74a33ec931f586bb)
(b 142
(b 111
(b 81
(k 0x1ab512147913d50a1e7aa4a953ec24b1b50a1e7d8f2998a14952d525375562edd)
(k 0x12b0f2144a93a429ba8f1baa115a46d134951743d0d3ed213a95f4288f2843ac3d0d09d87c5c856e9434554541d2511799a84fb072838c2142394cd3a3cc3d2a6f))
(k 0x59e1f3341cc31f43922eb51eccf22c44dba4ea2abb0de50898c05252ad7622f4543d6d3d4286c325649f6ad))
(b 127
(k 0x43c9d50ad4bb16145d155b5135248b43d3a13b0f4950d44d1722d4b4dc2861e7d9f5bab73242758e274a91cc8f184b52ec5d96e8b33cea64864a748b52d073ecb71855f1f50aad)
(k 0x30d523fa54ad0506268bd550f2555a2ac6f6191643ca14c5171858e678769f53345c1bd428b8c23e8f2954856e9d))))))
(b 88
(b 207
(b 117
(k 0x2b662a5a06d54f53341d0f4441434b97b74a492297a660854fa4e2e81a1e88cb46ba7a998ba6396e5d9be5682fb0ce14cd0b21296a1a5a499c253e367b8b3a9ee799870b5ca7bde5f15)
(b 113
(k 0x90bb51512f5aa4255aa4e112123c856b95229842a9f152a4dd5b8b7485174db9c5156e8da5287b5446cd542a224352f1962adb)
(b 111
(k 0x1e4a94848d3543fd9e999da4682a642ff329aa50a7423d3a449862192625b71485ce14315495aa6da1494a5e99a5a90a96dd)
(k 0x2a5174855a839124895e4e936b53ccab37ca1142c336cdd09ea5a9d4841764242c1d52799b657986c7))))
(b 178
(k 0x292933554f1fd252b6a7a4aa1c1c53d6e92942e72866a982a7a1edb125574ed5f9aa28b6160552ff)
(b 176
(k 0x1424fb04ad2d424d826196b2d2dca917eb995e6a8c3498fe0fec75496f0713d609ae4b52553d3d5bb9c4f96aae97e222b74c552ff)
(k 0x8709b5b98f112ad293dc2fd0a9692a182fb494b790892d2d2d50d3353c5face4dbfe232f1b64e9ba8890ea59cf27))))
(b 187
(k 0x3064f0f2152f3745693a509525b8b7285ba2449d374b730d831714942aaa92850addba0febf554853747943cd760c6c24b815f8f26b95250854b1d3a1429d2fccf36d6f11)
(b 133
(k 0x43d3d3ed371fea585be05aa5fa029ba8325)
(b 127
(k 0x32a3683d04c149d171137d96e50ca45855193c3c06589a14bf56c946060ea8a4e296ad2ecc158d5105fdd4bb80a4aa6e062731)
(k 0x83a7a7d9493032536cfb4f52730449df692c46ba98873c447da6287c1ea2bf14130db698a6694a4a152cf1315d92e42a6ead2d4c3274db2ddce15abf2751b2a4b74a60f01))))))))⟩,
⟨(b 202
(b 72
(b 127
(b 188
(k 0x1f6614547d9f2599927887325c832c4ad58c9b7ec94c1)
(k 0x59ce72b0f12cce294a3a58e26107cb8de4a66ab60e63f56d2560e573f20c6383998edd3bcfd42e3a1df3141cc14a4fb25698a3a9abf44d4fa95c2e2747))
(b 117
(b 120
(k 0x475f2d93d4274738ea069fa32f1)
(k 0x4abec9908ed1e264a9ae90a32e92bd15334526228cbc4475ba779f68aa528c97e6b9c2a10f1a49be6e845cfd2a6ba261bf294c52b3c51da3c2c95a7e89abe8e895a547322cb335e5ef5))
(b 157
(k 0x1f5b2c73ecf537c37d07cb9920fa569ba64d565e8e9d725)
(k 0x1d280cfca137c85a4aada4289842ce6cf6b832616429433f8c98eaf34e63abe75864c64c744ca0ad6d3c951d9f844dfaa135c6b9d266c2cc91dec7a39415554902cd17876b95a64c965f07))))
(b 42
(b 84
(b 127
(k 0x4b8c259c952b505152562b6df2863a0cd67bf4df8996f4740c4ae4a8aa3357)
(k 0x334df12597912f92c4eb285190fd6b9f27a8a13e5b278a325b8b7495ba18f313ad92af0f55babe1da459f4dd3c47a878b0d5792946df16ea197a265ac89c2d412ccc33b68ee3))
(b 88
(k 0xb74c47c99a7d3b56716e4eace76912df16e859da52a8e97b048390b44cb70fa5b913259faceeb0d9264a5609ae6695ec7)
(k 0x75cfc6384098ed53ace3284b64aa5c530d59287614243324a942ccf3b433626548a95b8cf50962d50ed5b9822dd424aa74a64b94687)))
(b 62
(b 96
(b 50
(b 200
(k 0xbf284c73e4245f678aecdf1be7198289c2cb68b720d318e88ebf50b4d47ecc626d5)
(k 0x20ec13b425dba92aae7a9db774c43a53a18e278e72b6091d6ac0c62d826f9f618b83bd6566a94217ed716471b7ca192892e6d1d3c52b5bca092a4be2e632f))
(b 34
(k 0x232af284df3e4759be509dae3091719d2509be5b97e639e2c111a508ea429824187320d66d5)
(k 0x3a55751cf93c4fb37ce33b51318e9f9c66ab0eab9da38cd5504ed4c65e758fb31cb7554df4c68fb71ba1eb03609f2759be719aa0cb1d444c7a39af5b)))
(b 84
(b 127
(k 0x7331cb72b444e8e9798e24b2f31d2e7d07c51e2697966df11d495317e84c63b4771a3224afd3c51942dba11da3caddea1)
(b 137
(k 0x1c45b41d2928289a622265fb34df85d1ced0f5a4942a09da334ed286620a194e2c152df6c96e508fb8713137c7d2ff3625c3f50e5e4b2f)
(k 0x4959a7cc1cb74b4eb284df07d19142839be6b9924ba320a16bcbd5f51cdd1f9f2af)))
(k 0x59a248d3043b56e449aa9d12244a4a0e32b44d256a93aa112a156b7334d72743d53ac11fa2c631ae4683e8a6d52cd42374233bcd7364534e9f246547034f94b92a02e1f9f4f136516c728c3b)))
(b 52
(b 84
(k 0x3c52e893ad19284cd1925683e4084e16edd35cc91fabc6f942569d628f134c4a11cd2e324bf0f857b24912dc5ba84ad2547ee3)
(k 0x12a532c4c70eb4a95a5b9be509629d09d39876adccd13a39a84a6319464b9d6e30a10ed864293a122dd2848d639c23b52b4bd4707d995bac7385161ea5093a5316d0e7594658b04af))
(b 58
(k 0x5691a6b99a59ced275121d4b714a89274d72995e7309d45b1c4bac4eb1ae718892fd3a6f96e3b48b31d5e39851cfaad2c4df40daa9b)
(k 0x4d96e3e846730d5a38d56f8faa0a0ceb31cb109fb54b69714c1948914c294ca5996e9b35ccd3991611689474eb37c23b473e9124d96e54b5426273216df1668e75a4a76abd063f))))))
(b 212
(b 72
(b 127
(b 174
(k 0x256ef4d44acadb4982b19be5854d58e53472c22b9821f912439be232ef42d05585425892f3f292589be509820f2a101cb13060b2f)
(b 188
(k 0x6ed25754543c8ca4093a8ac1541)
(k 0x1194ebdc948374f4c341e320de3ab1cfc83ab69693d525050a16e9827c9de82d6e3b47454b0a721cd594f4e133c4f16c82dd53aa68ad6190b5d5195254d38c505eeadce60f2b)))
(b 169
(k 0x74ca47bc7549232c5a3ab1b0696cfd530b0afc734e956719873b0e3a3a5b131d26495e668f1274954e478c4582584a1335c72b)
(b 155
(k 0x23a899c683a533f4ec35ccd88a526ea5a57a0a2c6d77c860c4d05525c72f)
(b 197
(b 99
(k 0xe36e99e8284a61d843755f35232719f4e1)
(k 0x7497f1904355986c1414cd35c1e2c1416226bcbc3a55a7186e9cd831304cb750a51d2f2ac3a58257c4d920f2c16186544ca5234c32ad7e05b3eb04ad35c0b7136099ed91cce12bd3a77))
(k 0x1135746ec64ef4444657ee3)))))
(b 62
(b 84
(k 0xb33248ca0a7a895c1d3d85abcbb16e6fbe495a1e5792e9788ea5694d1d274bd5a0f893c75134bdbe4141f63a5691a85b751941c09cfa5bbbd42d5)
(b 94
k0
(b 78
(b 127
(k 0x44c1e4fa6f9e23295a9d234af3343c47d6ea163347d12c5b7787d16e0aa1)
(k 0x35cb7254cd2241f5926f99a759430716e6fbe414253618e68583acb695649c230c5b44c3b1cd225f87314c3c682790bfa0d1c1ccfa75c1d3a184cd3c50f5fc78bad46c1))
(k 0x27489304ab42ccd35c252dd3bdaa8591a6b93aa1))))
(b 42
(b 84
(k 0x2dd072852d42d19186509665492e44cc385946af0978982daa4bf5ba1622685b7d86e3)
(b 78
(k 0x4f070a7507b399e97a26430ac3b30c2849561874a64812553a5b16e8ca0e6494a66861c75130ec4e48b2f3ac5f9e24e8f2e96083ccbca13adc6264552055ea3)
(k 0x142e32c4608961d92b49cb33b52f2a4cf29a1caf)))
(b 78
(b 97
(k 0x796aa82530a171a0a569ae609ee5886c8774175d84298f237542749ae57879589ef35141a3a5697a0e7bb84414f29fa2675a0e0e71d44e8e51d072bce935ce31e6570b)
(b 127
(k 0x419626138ccd2342c5ba87a0a6695b44d494158299094d1dba8591a4648d778af82a5e1de82add2f41dc6a1)
(k 0x9941cad35d19284255ba649ae5ba0a509e2af33416e955f90a708e609528a16536188cadcc34bd1341ceb335221326551b041bec34a8e656ab25794683895284a32b65e2dcc937450afe26e3)))
(b 84
(k 0x12b61a26af0a197af6a3a1695b8d5b27a61a5e226ad509622856ed51f23a8b77190e8982b46e912c243a16a16a92a1f0bf3255e0ab8ea5ebf156c91cdc62b44896ea137daa3f)
(k 0x4289e65224374ed4890f13d1a67ab4d704ebb5826f808b543f275426b99a4494c2346e959ae7586907c953acb63d4893e4d55894216ee3304a1254cf0b76091ad50f24492a608790fd429d29a1c97))))))
(b 72
(b 232
(b 188
(b 197
(k 0x44d4919a194c92349d6a892bd4fb3c5c6579167cd8460a2e71a427d9aa7ca0a0dd6313cc34fc8b9299e20b2d324e3375012d29fac627b56267d1926a93a4598222ad58288a99457275c6e1)
(b 127
(k 0x83d251d4f4f71698ea7a94a5ab1c4c54d3f7e8a664ac62cc5358df278c9515050b8d13b4a5a54d638ea2b05)
(b 157
(k 0x166989c66c9f7174141075fd55ae5892a569ba829c72551d1d)
(k 0x11349505334df5249494d5555151dfaa49315252564955525294c52151daf0711d0a9a4aaaa6a7f078ba228a9e282844d250544cc1255157a87d324a922c65374b33844f30e4ae3))))
(b 196
(b 174
(k 0x11928e83c04a942ce30e3ada5b610aad960e64a168e9ab25)
(k 0x12945d1d2a49523a1e3614051d8ca74e324a5798294895495c6648e9304df254a18cb0c3f5d694a3271a5a81a2e2bb2ed18b8aca42dfa74a8325c1acea3a3a0f9759c7254a547476b707))
(b 200
(b 174
(k 0x16980cc5213a45066288a1707)
(k 0x2c3074f56b535010d541e16adca53b0c398ac26aa76a487cebe7a56d614f60f1d2eac695285a2e9e861b050788cb474a62b09eea0882b65010c754c1cfb584e937eb721))
(b 194
(k 0x92a3240a072135488a2e9d24a45b0cab)
(k 0x4b44f6c2619064b561506260c3719aa073e64a4b54d41c5f93ab0952b387ed351d8386fa2cc14758670a273107cafe4a669c26a9e24e883baccd474f1b0d0483a5a6f9aa78a328ecf6b717)))))
(b 188
(b 127
(b 197
(k 0x1050ca39c954759d2b524cf0cfa3aee1f6e133c7d306ce4145b0fd509cc82b3ec713)
(k 0x4c414b07bab8d2d454c9304475060fb31131baa8f55898b49856392a5afd03d55a65aa9759299e050b8eeb698ea2b05))
(b 137
(k 0x1f696a2a669e3414744869298a56515075d5694b62670a2af5073b5916b197e709422a39710cdd3c6df25)
(k 0x524af2843a5fa8a99a7d97e2fdea6e91678a9257d05252224e92a56982648bf324e133d491166793a5fb5e8217f635be4b07)))
(b 200
(b 167
(k 0x2a4af4ac1fb792a5396a98f1d43d11484276562fd1d3e99341089bf541989498e820edf61446570b)
(k 0x1ce56e3535134f4e95ad014e50f445210e388a263a6427da028799e1e2dd38cbf13db0a725853989b563b4102f27d6a982c32ad218ea1eb591d38cdf276172d))
(k 0x4b452519355250c3275ef41b78389cc8b20ec7b3a9b2b1aabb9c62bc8ea06d538d1131c1dcc74e8bc0d54ebdce6719867099e458fecf3b))))
(b 96
(b 200
(k 0x1f6749e2c11f66fbe51313178a5a7d9c289b8c0ca8b5f9924b9be639430722e13e3a0fa5a1596e9789fa5e26d5)
(b 188
(k 0x12d37d072853112a82a3a7891612f3f0ad9b58d5322dc6515047180e768bf226929ae8288c9e788892ccaf3e5167d0d78398220ec17192e20b75505aae1)
(k 0x107a0a529ea4a13b314f52d356a620e9892e2b3b44c5ae6f9e22fe0e8badc5c4f62ebba16c1a4a4951d3562621717354c983cfce1)))
(b 84
(b 200
(k 0x7d85992af0fa6fbe4a144c1bf61488bf2a56e989e285897504fa64b8c2a59248889b348d244fa282839f4b76b542d5)
(b 188
(k 0x71b7cd5284a09531be913c5c6b1916649f3611aa2ab4d719927caa412edd2fcc322dc657aa62825b25daa7d)
(k 0x2829893d50513496a696871cb430d073ed04838fb3d07d458862dcc6b717089d85c68ca5a7c8a6d74f91e561097719aa78cc6b727)))
(b 78
(b 88
(k 0x4496e3f2ec41cc17787e75a546092aaf28e83a6235cc73ea16759ee9d1be74a4a8099a839b2ad)
(k 0x9d3ac4b33ca3aace124412347619926a91a4499e70889d1d5b55d314bccf182e14e8fa531824690a1c63eb55426495625ec11f53f56d314e82756ec16389d364a1245d65b))
(k 0x92e0e7eab864b568ec709d3e96e304d92a48c9f283a8e7d639c67b81f60ea925e8ba1676b8c691171f9127598e9d2525b8d248a4e97956c1204a68b))))))),
(b 137
(b 111
(b 162
(b 175
(k 0x59e6b3326a76c8cfd485295551b2af1708b9d90e5e9064991f4f0bf4f9da4e8e66a96a478ba9cd3d46d52739c337)
(k 0x27d7e54cd54f13526e5e57927173ecfd0ca799aeb6abaaa9525997e26c9f5de7a7e9f711))
(b 176
(k 0x15516773a6e799f64693749b0c9b093599522d8ce91af4a48fa7d9e6579ce91ad40619cb9e920e6c35147739ca93dcd59b92691a228f)
(b 170
(k 0x8f26c8b0a2cdd1ea314f51986398f6458ee53d3eed12923c7d4fa46d5)
(b 173
(k 0x14f4fa4ca7c9d23136aea9e6193f2f3f453c7d4fa864dacf33)
(b 167
(k 0x286f50b1cdddb154e52953cd5126479da52410e9f59cdcdb30dbe1db37274a924eaa6a8a797d333547aa9e6aa1ceda1c6cf33dc28d2f23ca92ccab769ab23)
(k 0x4b4a9a6e7d99150cfb5e54f97a529da7a6fc55394d523))))))
(b 129
(b 115
(k 0x2766aff04daa53a9088127c779e9770d36cf31559e93a5484fa753d434db9ac44554ff909b6a4a6226d3b1507ea4c9f8da2a88a1a919ea102972a49b24e2f07)
(k 0x4550a889fe7a89b45c9f254556369383acc41e365e5452662e91a228a91145d1b4d52f7fa7aa90a9979fe7a9e67d8aad16220a986a6e8f3fe2a6daec9d))
(b 135
(b 115
(k 0x2d4fd46c2f66e93a76a0a6a97a7b153dd2d4c430ca925d064593e246ed45d370d11b48d2f4c5027985ea062f07)
(k 0x237214347aa2f07026c6d23485fe86890cdd354a5318ba5a9faa493097c1d2a9393a0e74b2549f274b32f4db4de1a0d6af2648f2f4a32a42be62a7a4c419524e96a5997a51cde2ec3))
(k 0x455fe61a544556688aec893cca921abf0a97f883afcdd097d162e83aa48398605b47c5d075492e6ea566222f113753f4cd2748cff79927215294553748c5b24cff12e799ba6191f1741df6bd))))
(b 109
(b 111
(b 98
(b 162
(k 0x1293f4a7a929ea6e4dc6c275c31125a20e9e6aa6f17)
(b 176
(k 0x16137cf707d83d25794a49ca5a90a5355444fb)
(k 0xaad0d015253d1ea25e9bd753f24cd557d4f2523e9da6fd2424e8eafa9f438dc1c9ba929ea52a186acdd4336e5e93a771513f6d8a6aaa9e9b9db0d11b9ea869987a9c257a79ef11)))
(b 86
(k 0x1294847a9fe94a42fd09ba6dfe20254bf6ab154e43f66690a9296a72949374e54f39ced0fa29f557ea4e366a94f5949391c1c4cd822871b49a4626dff11)
(k 0x9345c45d32528de3993a768aac5d26c33fcab099429173fd364cd5348d1145c8d9fe8bbf526bd)))
(b 117
(b 167
(b 188
(k 0x6295e409fc1c4e648d367a9022c7378b9aab513f4a9aea1a9e38a6e2f9ee5954f58d31585398ba7c28e9e445ea9ca464e5aa87)
(b 176
(k 0x165b6a5aaacdc4ab12b0cc412765ad947494441c6cb39)
(k 0x29e7f3553309b769265ec8d113d424dfa9fa7251961444954e67a2aa7ec853d31e9fd64a7937399b84d8d4c32aced2d4bd0fd1fd5f1aa4c2c8e234a8e931b)))
(b 175
(b 156
(k 0x13f4f4dd3335493)
(k 0x9ea55434a54d4b555088bfd3a96d24526469da6694a5a3f66e4cc9ecbd374a52b5d29ab0a7a97a86a787e9feaa439e45862e97aab310b8d366e05f408b24abf50d45e9298a7b1b))
(k 0x1293f5214f5313553f3dd39097ca5beaaa62619214fdf69cc5c4f84de5f2d3ee2e5195690a7a1554fcff3d30dda2527da7dab0d0ed24eaa7a9fe628a7cbc933fd177da9311)))
(b 135
(b 167
(k 0x2665ea2a76cbc97a9e106c31fdda9bc344a9ae90a7e215590fb392753f9b84be72a3a149cbb6931b24c3a92a43906a7a665e84fd7b6549c8c5a93e5e92691a5e989aeaa8b51fe7317)
(k 0x26d477fa9e76cbcf54fcf72549daaea1a9e9997a6b9ee1aeed1346997a371549c5252f3ecbf90929618fe4ec5d390bda092f9ca426b841b0c9b1fe2e4e84ea0c951fcd727ddb0d))
(b 129
(b 167
(k 0x55531143a0a425a93e96a629185ea1c9f99a14a3039cdd7aa3a7a7ba4698a4caa8a1cf53f4e52f8da5ab3a62f51314d92e9fa6e739164e92617e9f214812229322ce72a49daa94717)
(b 175
(k 0x1265920c9b4f47127459d31979fe4993a6d96b630a1c9d334de42a5a7a6d89b1d4bd10a3990e4f9da6b36cbb2765f55)
(k 0x25e969eb553fc995953d04bcc50176c34fb04ccb57a9c93b171528081326b97a82a3c853d7da5a7a93a27b1b45d270bd7f92e7aa725dcbeab11)))
(b 93
(k 0x45e0e6da1a8dd8c3fe228a9aa86cf4909b6b4a7a98a1a8390d9c90d1f4bd4c4ff45e52fb)
(k 0x136889fd271311f576739870d27d0724cff0ff9197698a7a9ca1a9fa4e61a0e0f240c853f1ccc341e2ebd))))))
(b 95
(b 171
(b 193
(k 0xf573926b72f454d3ac735408d5bbd6f69fc6d413dcc107f76a826ac341f5735b9265496a6397b17)
(b 200
(b 89
(k 0xa946c5496f172ad414cd2105492ec75596f23)
(k 0x6d564609865796eac9f422ec15fbcc9f088a6a79639822be627a8ab2be8a62b241de627b8d257ab6389060773e9e4a9564c563888994af114693156e9d))
(k 0x127559e454e4e2ae1a99b04a92f4b726a55a8a60ab23298a5f888b15594356e54a74524f593a5a9da661e6bf2f4a98ba428d)))
(b 170
(b 207
(k 0x45539445213cc1ae775fd04c957459d7e9091e6197a2356e79c5c1e6c1519565bbb417ec130c97559f62756e5e9ae274db54b1cd5)
(k 0xc7079b1e434f56cfb45c486829692d4d62e6ad2446dee242c7a7a5e9f9ab3d117578836195629e9f9fd8e0ff4f45d7b3104ecf49537d52799f637d4f31d7a22ea32acfb4f5825154f4dd3d3ed6f39))
(b 173
(b 188
(k 0x79afcbd2923aa723fd234e9b679adcc92929ca2ea793e7b97ac129e549464b89ece56a5e876a8cb52f47b9365e9413d5175a98a609da6b1525aa5eaad7)
(k 0xb550d3b3fd394cc272875b97a999ed171e6a49f65ba7213b479e88bb04b718e8b9fe5e96ed7aaa7d230add1cbd799b63ccbd0a39ae2e93ad5236ba7341))
(b 193
k0
(b 176
(k 0x16f2d485414d496bcc306425ecc490a5e9ba9261a8a8aa9a6ebec4e9e69aa827d8f39898690d1c102bf324c73cdae6f8f35b8f328cb5375f755)
(k 0x2924d9ea91cb4276629eaaa10f2f4dd476bcd411b555ba8213ac737e63010b73d53b4c5fe7d93797a7a7b89d4052faaa4715))))))
(b 193
(b 81
(b 111
(b 176
(k 0x16a6b8fdac927374d5115248d09facaa224d1a86af30f)
(k 0x13f9e9faa4c1c8d49c3d5da46a8e9da6a7b8ca9e53527d3b2364ebca670f4bd2335cfb40446e1e9e9ae7da769984eb5cfb979b691c444e8f2469b673847956bb27df70d))
(b 117
(k 0x22286d54df22e6f9aa86c3cd71295da4687bec1572f435da6197a4f9226b9ab07)
(k 0x93c3ca55589ec35071ea3c91b0f30d2354a2ec737ccf02a4f30f35d0748cd5639beb53ec18e7f1acd75490a499be7daf44a51148df68da621b71b87a2ebb)))
(b 88
(b 111
(k 0x4fd2f3f4f749d213ed0129e8da4ea1a6691c44df3cc55d7352d4f479b66f9cf0d145739be60926919e71714f4fe361b75339cf521c934fe4e39c95234933b50d5e62f0f)
(k 0x12ab3a1e6b20c9b548e27d9e6c737ccf1437da6287aec4be228dac2a5926709be6aa529186bcbd1b838a7a8ca527cab868a319d073862ec1))
(b 111
(b 176
(k 0x14d3a9f26c8f28d0d0235eb0f4eaf23c90a54b9c21f9b3053e46ac699a4c58e8a868932760f37)
(k 0x95b3bf53b27c2e6e14e927113dc50e7e7b9823d5fa6f87aa74bb1367ba547ea361f1b11e4d98f0d))
(k 0x4358a8bb7c8ba422089a80a0e35a226ba1a62936a911747a6287aec13a8dc3dfa4fa7694a0e7b8514e17ead45cec2498fd9ba8e2e242bb45cc327e1ac1))))
(b 88
(b 207
(b 111
(b 89
(k 0x1fa9f1dcc313f0d21c9d9ea86a7e9ea667ea5a909530f)
(b 129
(k 0x54bf65f154b52124cf53fd3b4d42fd3e7ec5d2705fc5d3ebb87fad49f97a4f11)
(b 97
(k 0x8ba7d0686d146724c7d0f3378fa25f1146d0d45d2947817a3c4d14c711f4f34361e5109f1f69e86a2e222557f89a85469115111ed0d3f61e65)
(k 0x3062e6a95242bf42fd823abcc445568da2e869264f9f4510aa5483a953154a471288fa42854a3d0f24cf2bb))))
(b 117
(k 0x2bcbcbb3f445dc25da750d234930d70946b22e8d24d7e6e9aa3ea7c53c79389366d91aa481fe9f2f45daea30ed86a4e879337ba36ab)
(b 113
(k 0x799f6714c43c9567b9367d2a41129d2a61e7db1c7f95225ea32a6220bea326e2ad7)
(k 0x3fcc707345dae67aa4813ec8d43cf336c9b30cdd244a32ac41826d1732a748ba35be6e832a34a9638f53ec27e9b8da2ab39ef073fc2a50e7b937110812a5113cd6a1ff2f3cc9d4f927176bafcd5))))
(b 171
(b 111
(k 0x11727661a3643a4d354cc1eb5393b6c17f1796a66ff09d5a8b091e4521ea623d5eac91b23)
(k 0x194774eafc8d33c176452357edb48c1f4ff5a9765295e1ea7d385333dd5617e9f2ad2346b0425c8d529761e67f57846b6d522a47f2d49f2353ac7))
(b 173
(k 0x1e613f3541cdb3cdae7eafccf0b56baecab30c176fb5165ea794f41d454fb0426dfe7ea96bb8aaa79b6498931548b9ee6dd3d3eb7)
(b 176
(k 0xd7839e64fafcc3090a0ef32757e549867fb1c41d6a5291a7d95e11a9f499c2c1049cb5353ee92919494d5feb7)
(k 0xb5a674950c13ac72dd5e979565ac8d413f46ba86a7a027e9be1524a9bf071076b8ca46b06920d6b5046cf56e60a6cc71cdff1b)))))
(b 171
(b 111
(k 0x11e4990f1b4d42358643c9c17eb5b291b234cc96ab29ea7e14c9393a669f)
(k 0x13aaf07f469864eafc46d2755986db04e9e56a5791a2353e20eed3d471254f755b045e53a4b9765495e2bca94f83fabca925c9f1dcf5ac8a9274a9aacaf27cf536cc39882a6464faacc345d1ac7))
(b 173
(k 0xf33d254f3294bb4d5490976dbeca911e4f8275ff2f3f49f4f56a7ab5c21cb5979014f5fa498219062aa74a953d3eb7)
(b 176
(k 0x24cff5ba626bcb5353cd41534fb0abcc56a37d3135d5e4f9ea25a9f3f56f07)
(k 0x1dd365aabc612dc3b69298cbc286fd9687fb5e6a9fa5237cb766c2b2b796bf5655042a56e5a956a0c1e922b26bd849a96eff2367b1b)))))))))⟩⟩,
⟨⟨(b 66
(b 112
(b 104
(b 180
(k 0x3d55a4492ab3304e30f5b5a2c42dd27895757deb2b1deae9da8595a6b8c930416741349c645b5deb47)
(k 0x42c1667d43f36359ee076898d7973de5660d7d5b24a95d5c8b01121887c75da1f8b72b47d2ccc111871afc679de76b34f135a8649d1d27))
(b 174
(b 200
(k 0x23ad5608b36fa1e077b05aa7aa64bf11e5c324997a97e182ef25c573f4cf6a9ac931415dc9938db76ccb6354a534706a587e93259b54d738c2b495a0bd50f406d71f)
(k 0x16b38d7756d2b1552dae68ea56cba96adb0e45cfd2712e768b6118a0c7c47e8260846f53f51d5999e51876e5d6b08c933de575f))
(b 124
(k 0x1aa2ce0e9e9da90a542301ed6ed535c2df068b5287496c7b22cc131489244df35c17772ae2e9839dea3a54f55992f1f)
(b 94
(k 0x23baf839acd103f68f6bc1885d1da2788af1f52cf7)
(b 184
(k 0x31451dea749de94acc8b35d6f1f)
(b 64
(k 0x83b34df0609ae7e7bc75313444754747c767ba16c515a6096e5b4df50d0fa3a0a66bbca5922a3a565b946d7)
(k 0x51cb34749903b4c88fab566d10ef4c95a858958ec4ac7d5b598598eca36bc1c126efa391695a3ab7)))))))
(b 142
(b 111
(k 0xa3a571d314d74251f0b62194683060accb6218c6958768490687a3e49917272564d92629917131472d8a648966519160b377a571f22d26cf)
(b 109
(b 174
(k 0x1013a4849164d946ad15551b34a3926848f6419369594647d1629a84c1)
(k 0x74ce4972847a9e33147c5de5ead85b20eae4745733e8f210c74bc83bba4e2382da84936791628ec722d2e8123292a564186b33ca15dc83aa86796c835dc9326e3f0714211c8b26d314b8d524d9ed1))
(b 110
(k 0x256cf47c8325e679464d90629995270ec35d2e03a562859e2990681)
(k 0x25f1311a8c6383bcd738cd64da5c934ad42418c135d46938a6bf091639de4587199b074bcd12aa85a3f474c48b4b860d9ba3a5c8b89a4ead))))
(b 92
(b 109
(b 144
(k 0x15b5bd8760d775ac2d92f47)
(b 117
(k 0x23e532daac8b28ca3840bf4f5282e9314958f936cf)
(k 0x41ca150cd147e8e98a5d2b49c2b4b62999a959da7094611d16ab28e93a7e84a3e4dc4c2de4e10795adca18f93608eebf22a49dea1c1cd10ba358a0ade3e68936d5a3a12cf)))
(k 0x63a5cab16c67214e122ca305bd46d5759ba0928b354c113684a3e853759eb703ea2c911b4ed3855608b5ba94a167889a84898ae6685a6a956ad204d14b946bf))
(b 72
(b 104
(k 0x489da5fd1c224cd5996c60966cf)
(b 109
(k 0x15e8e57d9e96a33133b48b304e119c5b3e43b4bc1a56a810a3aee75b1cb604cb5679c23395566d5f47c22a3a89d1c8b04a84d7ecd916573ad2f07)
(k 0xe314724c1d2f22d4297304092e3354993b4c73348b4b982219c2418b6ad011d72c4e8ed53e52e41d9e1d90270ad4eb)))
(b 62
(k 0x1a516b32dc3059e7194276aac669066a94215886258c67593645a5c0e33055667e5c833ac46a3)
(k 0xc122671a96448a61d8a130502b53140a6a133ca35a91675adcd11f2085b368ec9718cf28d82459d6ab))))))
(b 50
(b 112
(b 72
(b 104
(k 0x19b0b95c7c608e3514b3668a0c7daf5f0b37a9053b4f5669e347)
(k 0x4a9af0719a107afcad9b45c6692a729be4eddd662049d2a547335ae5b039d1d52459225284aeef3f083cad675f069599ab474152a57c8593a7a9dea0d1d9acf))
(b 48
(b 104
(k 0x52d2b11d42c0e95d7d272827a9c6b599a3d65678a971f21e8e864c2d820d2f53c477a16cd8fa8747)
(k 0x12a959416b98262d7c51d9a47d1d42cc53c4b695890bdd1f3b52b11f488ce368ca40a543459aac8e223f4750d3f8391d67771ae2b35f51d6727))
(k 0x44d1d571ccd115f558e64bbdc8b0b341cd738c8b4855a085c1e566522c2eeb322d4351e0e574a9123f54535c2ce7ea3b3c66916ef5b838e8eb73a4c9314f11de64a5a3be0e719a2cd22d571f)))
(b 142
(b 120
(b 104
(k 0xf15bd271ea3f5e24c5c66284ebc5a3571226ba02649f268866d93314ade32f20e7a9927898a17f1d35d01324f1316aa13b1d3158347)
(b 174
(k 0x166d55ad073d52b3348b326b9cfce35ed4b4252756c416f25f96e609ae0b76e9c66096c38e8a809cc8b5098b47)
(k 0x2756e6b95a4591d4bd01345075996c2ce6284a2e142b33365e8310b4752faa91d52d2f509730d53c56645cbd094fd5b98a1e970b39e9421c71d3f56e2cda28783e4f159dce5f27)))
(b 104
(b 117
(k 0x2150b25ea3abe2bf2b7aa16530f539a5e2d96667ade6b02d94d4236a4309)
(b 99
(k 0x5b091b9ab62b6b7a391daf99e2445b1f61253105679ac2a59248957244731b9c283)
(k 0x20325849f4833b43a59e6b0629f506a38d684a0a45ab410d06a3a4e15f29c24ed3d447aa871d7c5355d5b4261eb7)))
(b 94
(k 0x1427319b2dacc336ae11a12ad0bf97aae1435759a0c8b)
(k 0x19a6b254c52fc7481a84846b734497829a842ceee3b2d916398a5d1d5f12f6684be8ad72cd426a9ad1f6783e334a91cc89244b71f467a5441e1659ab42046e5b97e4882739a8506b5))))
(b 92
(b 109
(b 125
(k 0x5ba3eaf9126691ca133c278ce9b)
(b 143
(k 0x60b3cf761d6f06b6795626e261d90629d7d173ad27)
(b 161
(k 0xa3b1c9d26c8333c3058e1065d67adc1aac7aa98282a6292c8419a836792f4b2be9fa564ad554654956c559df43a3c1c57e4e41c306beaab5541404ef464d938e8f13)
(b 179
(k 0x1f25bb94dd334a10ef669365b98e20542d536431c8ee315f5599e89835b3cc75250550c5ba3a2ec1)
(k 0x9b1deb7284cd38c2deca7a9821eb133c4292bfa3a3eef839c61eacf33460a0e8b92a5099aef16ee327ed903e93d061db14af41)))))
(b 111
(k 0x484916eaaca38e69394277afc8b274d514782a3e4599a3ea127587e93ad53ac3f53a7d3a506cf)
(b 115
(k 0xe6c72950b33ce9344a92249526cef304793146391613ad567847399c2a10e6239ee1f536023c74e74749d8e1d90629916ab)
(k 0x13daaad09d4d87d5698e66b141ac0e71d2045735936a967854d1d2128ecf5148b385565698ec1))))
(b 72
(b 104
(k 0x21676922c92fcb313a6686ba74cd0cd35e8eaf942e35f851e8abf2a43d51285952749595050bafadeb3609cc8e8a1214a942cf91e26c9d2b3609da6696c3e942668f52842cdeae933582cf)
(b 110
(k 0x142bf3848b059a8582789c67c916709520fa66acca92b44e853124811962641a85aa5b1be978a925e28f137ea3a82a85aa39859c1c7d083ace263560a6ba853acf)
(k 0x44d66c13849d0a11b87d22d7e24815d526087cf903d54917071425f9aa9d59b3c106bf5693a38c8b50838c8e6e9e27c9d6733b44894213ac14bde223a450e5aa6696d66c7)))
(b 120
k0
(b 62
(b 104
(b 117
(k 0x2968b11c9b08c3b16c57d7e78ae662aae50a570b15f29b2e7ba3e11936f5)
(k 0xf53b441936599e26c88fbd4cd2b50f25441a84ed83a746c96e62992f91d6adb0ea5aae2971f5bc4c5068f9d6b2a0f57cd90b35cb747d0f2b4a13ae8ee3))
(b 96
(b 109
(k 0xed2842dd9e4b92a25d13073ac37d9e6290675912f90afc7d472fd9e7088e75b041da234b9062988e51d5f14d73679d6d5)
(k 0x33ca92b52122422ccf20d3abf38425d5a5f9067599e3accf5ba56d5105af8ce459c2c1))
(k 0x2fc12ad58f8e6718f6b322c51d053155a15a50a4ee33c4d55f99e758bf274e3284cd3ac334fa16d426f9d623b556683)))
(k 0x226a5b3c23b134ea96a1224c1192679f2669122be7896ce160aac1fac97198a4b9aa678c9354753e4891cccf5aa0ceb)))))))
(b 142
(b 108
(b 174
(k 0x3bcf503ed058fdacfcd547d4b4bc77dad2b15a6a9fa609928592eb5d7c2490a829926ea16092cd121c3b24dd305ea638c9485014650b0b33abf51d014d675bc392eb5c15ab47)
(k 0x1a52120d2f4758b2dc3f5269eb067c9e2629472a4917791a97c9d0b))
(b 120
(k 0xc519a6b97e859aa3c90662ab4b5474b7126228f67ea3a9791d13dc1a3b274bc7e9ea8ea4a83c4cfa204349fa9d4749fc4c3548e66b4444cbe6228e93bd4f12dd82b3)
(b 96
(k 0x7a934d507d7495a6aa3eb308395a7d4c56667afc7a87aad7474fe266bb04b5060d1ced89a3e41a1e1fb8324d6b1834767a2eb7)
(k 0x15b0924cb711a4899a6b8e63b02dbbd3a6b99a54876a8eb73359e4994c7492e83))))
(b 92
(b 111
(k 0x5988ec720cb1060b1d664d9da629071316c3e7060ac370c12e8d26a893474d95f0dc2487aaccbb47264e941916cf0bba2ef9ad87c9cc8393641b3c67b568eeb)
(b 108
(k 0xa3c1ceb0f55f82b52e32983474aceb6ac4c2fd27a39d628ed53c4cd2fd2ed1)
(b 117
(k 0x939cc8e29acc9b1054ea26529465fa3ecf)
(k 0x832a415f7ec4d2152c1263f0719d0623f473ad3629876b328cd108311d3f41ceb1cd4b44d66c708e26c3b49d6611889a12474b8b677a3e0fabf31ce94ad061aac7345d6ad))))
(b 120
k0
(b 62
(k 0x5b0a3ab4d7394df3170e2d9da08d465ba0ccf304eb2be22c0dd5a5491644a5c2cc0a0f846830c99fa8eebc399e9b00eb72d1e0e89c394b6086292f0c92b4d189a4e59d1d2e56dd78728daab1)
(k 0xcf6a94c8325c0d2d54bac4eb))))))),
(b 94
(b 132
(b 81
(b 109
(k 0x474d93e4bf42c31616df33427b054662e85a5220aaad05774bcdf4651d88bc43162e948d524e3a66838b74932fc81335a2fb1f60df888de269eab642d171360a6b9eee9)
(b 115
(k 0x48436859ae28a3a469ad270cd575fc4314a830528d3339aa2c3d51d56a2258a4c205ae5291a34926a3)
(b 108
(k 0x38a3add334c9034ab5aa64c14f9)
(k 0x6ac14e93747138c85afe3d864c14dd3ed11629ae18a8ec158ea9344cd0cd324dd4c5ea1edd2689b26f9f271ab420a2f3a51d3e5aa6f9b27199a14ad5234e938cd66b936b5))))
(b 109
(b 135
(k 0xf1354933dc4d94a20de249c94419367ba627899b0b)
(b 108
(k 0x20ad93a493)
(b 189
(k 0xad20cdd3e4e30bf2bd366c99afb097bed06348d60d2c766834a2d1d44512f1)
(k 0x29506711a48926c7b2b43d99a569ae8c8d922c9b24c7b1271ed064d91649a94449ae5699a69aa9641a5e27c97e719ae2b5d26c9123ec94a4af14744954a45ba59a6b))))
(b 123
(k 0x415aaa535d2128c9d3449114a579465abc4e308d569a228274ace98c2cd143cdf52afcb111a5195256882d5d1340cd73c55ec9)
(b 151
(k 0x8d18e449f66faa438912829f68c9be26cc998abc0d6c720df64150f328c710bbfc3d2530d05389bea5)
(b 137
(k 0x54a0cc701c6170f57b24d10894d84dc84d998a324890b6f99252885a6c42d5f35154c724c8928e1ebf)
(k 0xc72b4f935cf7364d1085a94df3d47724cd9324692257e63a2c6e82b58a9b2d46295aa5365aa6187a9b2ad2c48d2048b0d27aa9a90abd9305))))))
(b 142
(b 108
(k 0x7d77ace74a0bb54bd5f0ef9fdfc30f21b2a3a74a168cd1c4954166a8e829668e98e0c99fabe82ed57f59c4c91a5d9268ed1e260fadd3265e650c93a4bf474fa23a749f60a5d9660f581b259a9d)
(b 120
(b 125
(k 0x404ef474c53350f088913314952f59bc4e3)
(b 97
(k 0x1aca53c4719e26494b3115252c3ccd1057aa026b98a8ea1e719e25f99a7d)
(k 0x45d47474913252f080bbcf5348bb8ea7ab39f6262f53ee5e653c47b2023d9ea7d9e271a1e0fab32a63a152d743ce33c65e81)))
(b 96
(k 0x102636baecd5324b31ecb515e5fa1e9d17e56a1ed1)
(b 105
(k 0x366ce74a8e6b22d7f20c504d6bb95e117a09d26b22d7f899060bf89a4a749ad7f20e5e651ea66880cc5b21d26b1eccd3ea7422c1a1192651d01334d6d1)
(k 0x116af09d57a0cd12d4b3080a95764e96a6b05b3e8c649849abca53b852d549d2fca943d062cf412352508d59a751d0789c50524d2559b44d6cd)))))
(b 92
(b 108
(k 0x3ebbe2685b54af414e5374f9105464bf3495e66a748ea26929f67287cafc41472d53e99ad1)
(b 120
(k 0x3c47d274a5364ad2fc3ed66569a2e32a41949d2a4d20ca473e97e488c35049d0fad11ed4ad5)
(k 0x2cc4d2a4bf037578f66798a5fa0ca52ecf713a0493ec2cbb295050fa9d6a9a22949d52cd171b34678445c6769c25999e414bf42daa49899f21f4b3314af4e8df3552d3e4e32bce5294cd245a2ad)))
(b 202
(b 72
(b 127
(k 0x56ba4b32ed412bc27af74bd6159d4990a4a283393a4b3476266528ec33c428f2159a3a789211a4f12d99e66a7428f134955a0fb394754718d624d9e23c58ed1)
(k 0x4c9b2c937c59bc43490a5d98ebf0d7859ca689e292962af078b253a619a2192b1929ee274d12cd1d6bbe4cd))
(k 0xe310cd71f422d5e71b7cc33546f8fa4096a6a98a9b3343c40694e9f4f10d94ad52d936419162187112c1b2b44320c9b16a7d718f6c70928fad17ca2607d3a8c61b475aa0749f42f6a96c433353ab1))
(b 212
(b 72
(b 118
(k 0x3ec354367db8cbf3a4b3)
(k 0x17ef938cd719224a5a42cef15b05295aa728bf71c4c6a9ca5797e6c9c659844cd2c933cd92ccbf38d5a202c92cdae9d334167672451d43ce35699a20aad35d5e5f864be444cd25f9f6d533562d1))
(k 0x569ec324d135cbf334ee2f38c8985e97986831764c9f2578809f5a2179662484b10c3eb54e52cd3a66ac49b))
(b 137
(k 0x4695f311255fa626fa1f2f0ad5f96a7098e64a8f1310f639be6687d42d0543daa549e29d07d244a551d5a4198ec30bf668df30cc72bccd2fc6399a6fa1ea532436d1)
(b 157
(k 0x415174956724a64a0a59cbc679669d23a6fa8ec32ec569f682a3a449366b88b51dbe3d9e2d1)
(b 127
(b 125
(k 0xad3ecdf3bce506e58c14c73c463a8256a4b631193896282a2747)
(k 0x29437264e947476c15470e9aca8240d0951e2692856c14ef979947296674a3a42cf53bd1d3e9e24859a25f631a4ed82a74414e542d475698ec3))
(k 0xad35d0b394c9414c320a599a290a8e789863bcf136451e4261ba53b19)))))))))
(b 110
(b 132
(b 96
(k 0x5f90b374797895a5b95e2fdc674a0a262e3375ae0d785afc495d2948d28eb54c7599cceb)
(b 68
k0
(b 76
(k 0x12281a949d040a8d7e6eb5c2bd0a489c6449f2888892463a13a429f4c1225d2b30b3358ee5696e07185bc4cd3a4dd2cd8210578c2cdd0a35fbd4771f67ca1674b54fa8d)
(k 0x8530d4a758792353a6b97e0896bafd4677))))
(b 142
(b 108
k0
(b 96
(k 0xed0d563982ef2bce940c2dc8b60a1e4ea345f982d72cc6b)
(b 76
(k 0x3eadc3eb5cc10b73ea622b5826b93a8d0af3e9124e90b6094c38a92829ae92a7e8ba5e6b0455b9f6489aec7)
(k 0x4e9c4d71f4cd1177793a609aeb70ad909824e859e43036b9ac40491328b60fa328cc6b27566c7))))
(b 72
(b 97
(b 202
(k 0x59d24eb3bc459ab131e2c733c33dea74a02d7)
(k 0x17716c7935d033accf1aea90f22d9ae6785b33cd22cccf5781ae69a0b0505465d27d1862d9666b99e8198e6fc2c6ba3216d82789624d872b3c9b089acc8d39b04b16a9c75f))
(b 96
(k 0x42cbfa39c6819cceb3c4c93e4e1)
(b 88
(k 0xf9204733056716667cbc6099271c4c6b9f2324e16098f4b)
(k 0x2b4af449f2719ae609cc324da5f83e8f277b54bf2cc3d59ed738cc739a64324b607dd7c713e9326694a78b54d738c1f6795697ec1399628d))))
(b 202
(k 0x2dbac11b313e4e3274b70d89d35c8933443304a6639cc2dcc15d8af2249d10c76b04eb2995a166af3ec78966c13bc7d63a2c6a8b21aaaf2cc9d31cfa5b9626f9d69b)
(k 0x4cb04d71223c9126b94c6797e7195e4491a588a32b48d35c468f2c13dc4ebacb1219dc9b)))))
(b 118
(b 92
(b 111
(b 200
(k 0x7ca32ef314cf04759a0a3e98287a344659e89abc328b629a5a6285359d5f61dbb4b48e6787c8b3719ab5525adf43d071d)
(b 60
(k 0x444304c52da3a37c5b25a8eb05670959c13b1d4158a38d41475de1827b2947936ce325a3cc756727)
(b 228
(k 0x272ef3ecaf234a995e46c143162ef1087924fb46b8c3bc7611b173bc8e41acc274ee238c641871d55673054b57cf31d)
(k 0x8cacc3b052c9e323cd9d0933c11d349f48d11daf84696a32009dd130b36088d8c9f247b385f8f27716cc538c8d848c52cdb62331d68d5f42493b8cf14150637))))
(b 117
(k 0x41489a0a8d51c9d14ca9264f10fa52a8e8ea0aef1053e8ee57a3aa3a26cf25a26a0a6d89691313134591947b1d8476387db1d052982cf3f898dc44dbf473c4c714cd6b3)
(b 120
(k 0x14a4720df6af3bcbf2a41ca6b239063e9b6b3)
(k 0x11338c3e8a635922b31ca5d8939ece351c3da2ecfa62234455dd65a3c65662cd7f1271bb8cf110b489663ed1d5e831c652966298599b3274187d98aa52ed1d27445df678acd1120cfadb))))
(b 84
(b 132
(b 144
(k 0x5dbed0f44505314dd3a4b3324f11f2749be6a9e29d091719e264871c5e0aaf)
(k 0x13af137d052b457acd1d28c5494631a2e8e8f27d071a255207d85b24b73a4df474b34e94c2a5c65995a20b0b3c546105629f4e3364b70e9859aa5d9c70f1e274a5e8eb7d3a37))
(k 0x1472b44c9d6298faaf0c77591ae3147579323d89938c3561e89a32eb3ed5b5f0af6f9d63a43723461414b338c6351d5a6b))
(k 0x608ec073da964307d7d844c158a608ca718bf3ecf93a4f11d26a9ecbb1825d9927775b6c63)))
(b 108
(k 0x26c3be7e66a44d524c4d83e9e53297819ba52f489266504694ccd4894a82b6c126bb6a9066291a0ea912948d24dde64adc749060b72da6505474bf779269d)
(b 96
(b 111
(k 0xc1294af43c4e9aa8d0b2779aa3bd57354cf6089155e1e8b8cc44cb293)
(k 0xe656b0491274d1324d708d819de6bafccf0cf4c9f68e922309c6829e245aec44dc68191a3e873609a224305679053a48138cfb2b5aeaf))
(k 0x14ab72b46babc7b3443e99a4e9a26394a274bb3e4d13bcc73148d5b9b64192293))))))⟩,
⟨(b 66
(b 94
(b 132
(b 169
(k 0x23ee93c420eb36b9d278afc2b60a7893d43d1d2fcfad508eafcfa569fa579e27192ab5b7c2aae9aba7e7ba268ba963a4df44ebecd)
(k 0x74c4ccd3c51f074ceca28f99755d1fa5ab6b5c94bdad6adc5c2623eacde26cb1c49ebea5a3e0d6510e99da3aada267d52c55e631f37d66d5))
(b 142
(k 0x25e2331c6b47c6a87d3a4d9264af6ba1e3988bc854b55d5f6686c27acd3ea02639aa20b2141d09206aa4d83be7b4b41d421cd2115e86143073be3f47)
(b 112
(k 0x52c55d9a6baad3f2841f436334dfa3c4cc3186033b5b0c57046ab083b94bf38d428783e925be4ac4e8e8b9ac2af0e9fa76abbdcb583ebd507cdb1ebb9e2394ef3a4953c4788fa59b7c80b5e8f1f)
(b 202
(b 32
(k 0xe50bf59932989e28ebe51909572936af334c70bb6f98e66a7ee308e96d133e912359368f85db34892cc5b234e326dbed5)
(k 0xaf1499783559a50dde125731d1f0a16195e83a3e559ac354e5aa9134249b508899ccd56f8cf8f837d8683284866382cd4257c1cf10b36fa3ef933437eb61ca498999ad531cd747))
(b 72
(b 212
(k 0x28347475aa491cd2f16677a2667a168fc1c16df2ab11da1a1612b47b58b635542c3)
(k 0x1555fc851341c898e6979569dacc38e76ada86b5b0c9fab64ee26d51922ad0744d6642d8621689925ab470b5a26e39785fb8cc33c4cf1217e8228e8aed52ae8f9b))
(k 0x61b8cd50af41cc3a3a5e8350c649e31f3dc0dfa3a0d5e19b4744cf7424a171890a274742d2712daa50d1341d7b6ac9b2acedafa3e57))))))
(b 84
(b 142
(b 64
(k 0x6bba45694a50b549538c3bd2284a2e83885b6ebe938b397b3438d426795f55d1747ddeb7)
(k 0xb742942371cc42d9a6d96e50a445ba8ca0a3a8babe9d9b643d3197e5c246562149149cdb2fccf3546e5b9422970b39947550ed33d4a4a8e60ad3e8dd1f4891751ca4a5a5eaba3f01))
(b 132
(k 0x59a151735cc70a56a83ea94df599ae4c96c430df4a91a5d9aa56932c30d54ae4ea3)
(b 72
(k 0x1aaa118652886cf214285aa409325b2ac30d425299e449e26693219aa5224990a13e68e84d2d6673)
(b 62
(k 0x6a835543272aca3c2d3161a2787042d861fd7d5e16747719127333ca311d5787e55aee8999e769461427325ea344dc6142a33b5ab4b)
(k 0x295aa5b2bc3d57e619cc579aacf3b433d421caaf619562d94623ec3325c6264a120439522309de71b0ca36a837d5a5bb0ca133ccd28e9643)))))
(b 104
(b 112
(k 0x66a44c147ca523e953b4bb36cd728c57cf747deaa39da8903352397119d27e9029388e9c67497f473dcd66e946a1)
(k 0x2344bdc61d8a628d8263a3e4326c142733b51217e4d9da7328d82143477195c235824bcf925ebf284dd424e621828ef14490285b04ad08d78abe83a85863e59e649ac4ad46db))
(b 100
(k 0x16c3b33d0925e0fa42a565b5ba0e39b9d2715c10a95accb66ba2e89b6c9b)
(b 96
(k 0x856b9e2509c2731ae509e26386659b9c0d3b4354ae359b713)
(b 124
(k 0x42cad2ccb72e4af0e72e55a9117220e6b059c2e0e8097e3eae68eb7a4e97a120b6d773a84ed)
(b 174
(k 0xb356a448916660a166b90a7195e6da641adba7097e2b90b6da34ed0a3afcc3358ae2987ea822999a71ad657d1cf75ca12a1)
(k 0x334b674a64d7294af92208e9ac66c136cc74c95ab3070b04d6af8cd375b6739ae8d11d35abe7398e71a5e579ee84a840ef9ea85ce4297e6b9865982467baf5c8489ae8d15a63ab6449328bacdb727))))))))
(b 58
(b 94
(b 132
(k 0x3345999b2549c5b4742fe63170d66b83eacd9a7195a58c2c06935acde26cb1c3355a788a549d1d828349acdf2948959863abe9d96cb149c25e5bb1c4c1052dd8e5e93c74fad5)
(b 72
(b 97
(k 0x1169b07d6a9de5fa3ab11b26a8d2599c6ad187909662d8dad706cc84e3228963a9fa9f89fc64d2c7)
(b 62
(k 0x14703ec4d5a66952719ae5b07d51e429786e9f9162d885b25132fd667888ed6d074bd0b02cebead0985671c4dab87)
(k 0x42cc756c47dceafa5ed70bf839c61f42b07db1a8f8733dab130cd2cdc62ccbf7c89ed1d2f6a94d464694bcf92fce3af874d1d3f0252f73857c4ccd20e8c8d2d728ec705b8999a63b569665)))
(b 142
(k 0x859168eb1c90a168e8e29298e93a5eb135d1f)
(k 0xc76a9f49b224d737c4357c335927881decd08f0e791c4f11d42275f51cef2d88988c11c75274bf0e7d6a859b5c61d7e9d2165fabc23a2bc3a2682b54ed4d9c657))))
(b 72
(k 0x39c264bf6090a549c26385fc04e11825698eb3459366ac4c1be8d204db5990a5299a549c273883a2e978251f2a4e139d166a96c6f9ae44a12a38a3b9d9a00ddae3ea3a5f4b459aacf)
(b 96
(k 0x609b6730fa469de59874acdb73b5dc35d5e0d5a39178727ea3a96182edafa3eb32b9b713)
(b 108
k0
(b 88
(k 0x5b73acc2ccb66785ba047393a5e21a265315cd3)
(b 76
(b 132
(k 0x8eb057f0b1525f946d731c122c137ce218f274485059af1364df44ce93e95ab3)
(k 0xe2232b96c46844b3d1310cc1a58ecf713a15e7d22472a7696489825331c16e9d67a4e60922448ef274c12998ee7))
k0))))))
(b 84
(b 132
(b 94
(k 0x55e16a53741cd7ee30b2399be93952b30375f9e236a022d8749fa1b0dd13475aa7d)
(k 0x14b2710c7886b254e92851d2b4d337d665b852accd738ce95496cbf0dd509c6ab9e2334a137d1d224ad2a4f926d6673))
(b 142
(b 111
(k 0x67b251d37445b5ca547c12b41a19aa5063e87bbc7e8d582a329c9e223a6d16dc6a1)
(b 99
(k 0x1d2b3354ef374f138cab1d25f9ba809c673)
(k 0xb3374d5294e32bc2cd07649aa829de6e9c6ad2fc1cd5e3e97e4a94a2da02d71ea778e617785d5d5b5ad1d45d3b90874bbcd74951d838cf444e335e5ecd)))
(b 72
(k 0x35552428daa50a97c859a04194826690250a95aa5b2ac43142679f26e818f8752cbc6f912719f34745d667314a2a4cf35cc95795a152571a473295f28b)
(b 62
(b 127
(k 0x89ab52710c1525b3e922718863ca84893b40652ca44693959a78966508afaaecd2845d3ea5c9b)
(k 0x59afcc917e4a9e25b8b322d12f91f25f9ba768e62b49167867b249126cd32849559abc39aae458b62272750cef524df42d2241d2f44d661cc649668b28445aae9716e96e3))
(k 0x6f912fd474b70a3b3c5b2ddfa4db54679164d8fa1becf3996eaf1e216ecf3248b2455e334dd3c4732aced71872a0e97a5c813241c66d50addaa43)))))
(b 94
(b 112
k0
(b 132
(k 0x10b3543718c1731c430a1334df0b9573e96c44a16639368b95745c9b23ac73a4fa1e274accfd18edd046e335d4273)
(k 0x8e90c38e96069222a4a1374e6e712c1be8ca0ebf324752be64abc0eb3f598a388c1b3ea0ab1b54ae9b)))
(b 88
(b 72
(k 0x44c5b070cbe7627ebf898e62d9ce5cb5cc30c34a94aadac6398690ce761c68fe6d875dd4789acc15b3fa58af2e4cb992cdac6c5a5ed3d2d778f9cecf)
(k 0x1270d79395644cab30577a599e0ab93a2413a69599ae7299e955c89d33d272adce6394cf717e198369b))
(b 76
(b 99
(b 132
(k 0x5b27f1335cfd45c375023e9fb27)
(b 72
(k 0x83a7661d1d6f4bd3f0c1af93a6b8fa7196c374bfa386ba765e5c9867b9013c4c3afaac6e97e6095f3053f5987d71c4c41d660e94eb9cfacf)
(k 0x1c72748b9ca930cb326d072bcd357cf72e4245c64e8b3374e32a4c32b98257c912ac8945c9ec9ccf5c871d7ccf0c78e9d27ea0a85a7635d9f4709dafc9d174bdce53)))
(b 96
(k 0x1ad56bf214f12bc911e4db0ab359b689876b3)
(b 91
(k 0x1f4d33bc3b305131e4cf2cc18eab33d6e669a66f9665c98253)
(b 87
(k 0x9d1e418e335493ad72b454a4e63a265693ab318e06d2b9cef52997217e84bd4c352ca951c166c3789526bb1cd6ab)
(k 0x73b34db1666390a0d77a99e7298e81358ca5b86ba96b714c5737c792ccc108cab3dcd331c37ce9409e25497e3c8df6795e6b0df59b6cfa9d)))))
(b 68
k0
(b 91
k0
(b 96
(k 0x4e966574ec1f1e45344ced)
(k 0x11d4a9a4c939c274fa599925299acf10a0d2cd274852863e44842b04a1a3ae43a4694a90a10aa110a952a4db31db2669a611f51db27499a951cea116f6dabe8f966a3a74fa5b)))))))))),
(b 242
(b 132
(b 212
(b 179
(k 0x24eaf2a4ab24e39afc18b6a9f4dfa4a4a50a26a1accb9)
(k 0x2aa7ea84e335d194156b10f4652f749faa6b550722aa29194164ea19ae8fa0e878285d2b3404bf38e27410b3939ae899c683c9420ecd8fa726faaa92a8a888e99da1f0b))
(b 208
(k 0xa2ba4d93550b22c29616559becd1318a9be87a0ee311f92a3282a7a628aa9a7059d8329f2d92fcc5344dd334e3989be838a0a775534d1f4c53d37e16b313d4957e8898657992eb)
(b 188
(k 0x63bc6626ae2ca0b2eb4a3a8b9aaaedcc20a80accf943cdf356620b37ec1d0f4c53d37c66c04a0c16276b1554f50f9390f454d502db1cca57942f19885b204d52863b6f)
(k 0x47677975ed7361d431493e4d71753e5e33141c6e9c67c9ae6aa431da1a1682a8b1708ebc5256bc5973ed7bf50f1417ca237b15588a3a1faf137cd5bce1e864750fb7c9d6b))))
(b 112
(k 0x2b4cd50d3137ca115f17d86a5a7655bdc5599a192b33c5472ae0e2b45752cf1284bf1f)
(b 142
(b 120
(k 0x3d5568bd0d6f52c809312adea8799b5741d130739e93d315073c556a5816cd35522c733f627470fd54883b5d422027ac4cd52aeaa789a629313878549f4e33343e94ad5044b8d666abc6632f)
(k 0x2a439a850555c17cfaad2cccd09796d660bb3e96d9a459e22cd2f69c7c568ef66a3a829e245885b34e31ccd32451d3c55e25ecd41d1352d1f2b4a122d6683))
(b 92
(k 0x7e9f4a0b3459bdcbf34ca395e5d94556a2269bac5997e1663e95c652755a127599024e95ed5669a68330ca187c9ccab1a3634ee4e899eea5ade27add354c344c30d1393bf68ec7)
(b 62
(b 96
(k 0x17747505570ab5f9da67c1c112bb5f98aab88b55d6667be457e3a649e29891775a0a069a0a2ced1cd66af1d61d6bb2bd0525456598b3ab882abcbb679dad5)
(b 84
(k 0x1073144ea421b9aa62afc912043e95250a327c93abb0817c98a4e8f65d85fa84df718bb3247b394c517daab30b34bd0744d21348f1314cd398394899e3c4cd2cc8b38d213ad92af)
(k 0x38cd51ec32516af08facdae186e32251941d1f5699a4a992509ee47d573348b2cd475155f3255e1763d846759f463324f76a91c3ad56838ea1d6ab2cdc68f9aa0e5abbad1d45d274bcc957d5e5f)))
(b 52
(k 0x3aa0ec707d62b5441d8e0eb649d5f2668c34bd5f6aab4e3147639c6ab049d8e75a24837c87ad5d2f57ca97184ecbdaabb072c1cd37588fb24eb33cd557cbe19ec9244f155c396266493ad548506af)
(b 42
(b 202
(k 0x8b0579cd1f83a3aeb2759738c7b3dc41d42458f67583adf25b6a859cbceb2854771b1c166f95f9e26699267976294cd2b4bb16cc971859b7ca13c4cd3ad5e194811c4a933c7d325aa83)
(k 0x1137b9cc5b47d07085b3d5e5d97e71aae2d92f28457c4d6683))
(k 0x112eb35422e3eaf0f95265e3aadec71663a9761cd3a51d1f3c55e7591f55ceb6aa6c1d5666297631cc52fd3a102bb2fca9315aa0b36fa2cf1334eb3555e83))))))))
(b 218
(b 132
(b 144
(k 0xc33242fe6a74a52688c9405073555e42cd1414f9505013a5673f1d26a992808e9149859c67c9bebf335010bf7c95ec99a842e4a68afcc383d5c0f939b45666a986649d317)
(b 88
(k 0x719926b9d25f9be9dcfc7ca761c725334c93450585d5d130c9899e2809d2829f26f9572f)
(k 0x1f280ace632920e668fa7193d82c2c85a8a9ca0a6b8e91ec9b504bf1a4d324d6671cfc56e626695e719d26bc5d1305b44d666b9572f)))
(b 112
(k 0x19aab050a2d8622cab4a912a599b1f)
(b 142
(k 0x19a730809f52134e8e719e3092cc8b057cc59a5fa1e6295a699428305996f3e898599432f459560bb1cd428299245c4cd34ee8ec7)
(b 92
(k 0x284471aacd3c4d32be5099a69c7c1ccaf2f9663e97628f135695669bac2bd9e5f9661477ea94ef394e3669a68330c3167e83a261ab477e9a29da2ec7)
(b 202
(b 42
(k 0x3c4b639b1caf1f51f0b3ab8a138c719f68e64a0c7b1c67c9be579138fa2c1a2bf7c85696c569ecbf6a868a947b71864896a12b449542669ccd717e64a0d5eeb)
(b 52
(k 0x186e30c3324d77599aaf05059ac95797683113839d62adc6c7)
(k 0xeb294bb112ab2269891675b1c54976a098a47cdf599d68317e5d9663aa6c1cdd622d1f3c42075ecbb3e39bad36668df3ace5324e333506af)))
(k 0x68912a91869d285132ad2f0bb75b54399a641a5e8f8be78a12af05797d56178e60faad3342f064b3626178e6af2fcb3419375f))))))
(b 194
(b 132
(b 88
(k 0xdf61d2f65d8f0e937d8f599933f3dc14197bc4e959a4261dbc55616828f67c885afdbf57)
(b 46
(k 0x354c3474d9284df38cf1334106c98299a32f5f63db75bd0568de2af2ac4fcbe31aae41afc388e65689e498463e98705d573d8cb9f4be0145f1cd361bef915f93adef1216e947506b3)
(k 0x3354ac537cf92e4c955cab9ba64972e31aa579925cc144b4fa6c9c62af3d365257c8417167d7490b20dbeb3)))
(b 112
(k 0x2acf711d2c4730c950342f)
(b 142
(k 0x1f4af2959a629a65f95a89a0d4712fabb5e78a862632f1cdb3116d12aede51db73c6ee67cab44ef6c7)
(b 92
(k 0x15a2399a2bec32fda709176229663d95e831638e85568f1d58d4b718f68caeec7)
(b 202
(k 0x2acaf1766798a83156c70b363aae84859a0c4767e97b1cfa18ad111678a12af38cc36f86c848bf464f951c59b541cb476f8e6af41845acca155d5551d8e2f)
(k 0x71b0cc917c226af829c65da0c1ceb2898bc9b))))))
(b 254
(b 132
(k 0xf1474e9c3c5c1f2d14748b5be867e8a4a5282a7ab49ab17324c7b9cfd453dd1f5ec59a1671a227e94550d494f62f571316a955475312aad55750f286de3e41e2b345b1cd5b9cbc20b8b9fb6b5f)
(b 212
(b 188
(k 0xa4a0d1f6d420e0b63)
(k 0x1fb430dfb9a86698b34db167ba3e1a70926d57590ad8f84a86da6508a18be8ec31c666ac678a8a82a8628b1f5ed4962d4309b23d8e521ce6aac7098ea22d105993747a1b1651547334f158e3f07))
(b 142
(k 0x63a2d3f5cc5be628e9a69faee87a3e1668319ac7356e72f42485b2e12f2d95639a33a36392f5ee3f47)
(b 112
(k 0x83b26ee2f8f115e8f1f58cf7)
(b 92
(k 0x8fa2c30d8e0d8c3c5dd6a2d0c20cc793d8c8382baecb32bca1419a6559861877c9c71d4658f47)
(b 222
(k 0x31c41e7e75b0cab4bc3ac5e41a5eaf0be4d836418f93dc8326d2d2ae9fc1ce345857b0cb341d11324bb1c683cfd572add635c649e27c97e833dc9b9795d63)
(k 0x58d0905b3a9423d9761862f57956eb10762871c85762455e1d6bb324c56a857cf57741c41e86a4aaa9391d2bcf99ed1c556c698b172f59a0c2fd5e9797662a42ab8759673f3141b55d634bdaa9b)))))))
(b 96
(b 212
(k 0x3c48ebe4370918eabcdb054b160a5f8fa5db5450e7e899dab1a5ec5a4ab3)
(k 0xa3abd2f15e7ca5e96a2e689dab3226bb9a283a2e97992b1b542fd12112c92ee8e978a3a02eb5151d4bd5e17783cfd2f59820f4375cfc2ce2685a3b4733d2f58dab4b166db))
(b 84
(b 109
(k 0x4f5d6b1a87175dc24f635270e6dcbced09ea3283e8d7b1523e9d249d6f0e3ad1346696a1d1c58e2697a96c5a875f)
(k 0x3eb1449a326d9aabf3c4e31428c93a7caece70e6789227599a678e3334eb61cdb649ceaf))
(k 0x5995e5f9265db1787176c795a6497f4b172af8424e63ed1c5995e5d9aaeb3dcb9ad8a3a12aae1cf72875f41cb9b191c05f9cdd71722eb6b791356c37afa5edb)))))))⟩⟩⟩,
⟨⟨⟨(b 118
(b 50
(b 92
(b 99
(b 60
(k 0xb350d1d14b61cb6adb1f0947c558a52dcb692a7689d7c8b33685a0aadad66be7659abe394d53a4d92be2747082b55fa72aaa7a9d22be7620ad561d7b47e8ead8d5475253d4dd1c6bf27)
(k 0x1270779f4b323d7d175ad6f31d4b24ecd98eb5a765acab33c57cecd63705b8f98e939de8983e8ac5b4147335d1c9f9138fa3a9d98e689de8ba4e7b9b68b))
(b 109
(b 117
(k 0x23b470f68e96c8ea3eab11fa3b3ca3b36b59de06ba3dad3f748f71305bd1c6b8e9e2a08f73b)
(k 0x3ec9cf13641fb311f5b21ea6cc7c7d1adca951c649d13728fac707d93a761d94323a74c9ca63d98e2bfaf44d735acf756c1f25336ce993a8eaf9ef432399e0e37a9d327514cf5ae3eb7))
(b 104
(k 0x8ed7c62d1d2747c0f13991c3b366128f8f108ed7e1277ade73364e93dd1f33cd650d0951d1f29b042bc7393893b8c6b1ccdd3d4f1a39a2b7b1c8b)
(k 0x44d529d97ec134c3e88e7190908eddd3aaf8fa7194cb689adc2756e78a3a0b72dbc52a899121d2db3bcbf2ec952bce53eb143585f9f5056096e1db3cc7))))
(b 88
(b 132
(k 0x176ad25444e5e7890b75a4e6c8e337c7b3e51d364bb9dacc42f168e889bf4b36f9926c9e2a1)
(b 72
(k 0x13b132943a54a4892a5d8c947d5eeb056cfe16529ca5db3c74922638d24e9b27299e6f976514bb47d2a52acc0d25caee325291d294ef3d481364e96086f9d69d99fad11f729b3451ea5db255ea1)
(b 112
(k 0x72c9c6f90252a84ab08e4a8c9509825bc7cf7)
(k 0x78b054256bacef2744a8beab1428f8b6679560b7a4ab453244ab17c95759ee57060d1e267b82859f4747cab29a7644d8e0ef6090cf937ce315c2f9c6c7a0f3f2d694c7dd74b))))
(b 68
k0
(b 104
(b 72
(b 117
(k 0x1b2509ea810736c9523e83e90c0e31da3a5eb590baf9cde2953a46c9d250a1423a7da3a125ca3eaf80d2f578cc43c7371d2d85bf36b5cbc4758e7aa774711d7ad7ce689)
(k 0x13a433eb1c85074acce348ab5051766e889d1d095bd1f57dc6759d25ca243c4d97c89da3acdd1c63cbd1f57dc667972950dd5797274a0ea1))
(k 0xeb62a54c70eb4ab8c6e9f2718a17594b63a240f797e6d472b8a3b1c57a5a1217c2b9428594d13afb04a39e27195ab9))
(k 0x1671f1520df4a96f5757c4e92a38913275994c6b)))))
(b 66
(b 194
(b 112
(k 0x8b6bcab)
(b 132
(k 0x99abbac3c52ab338d0b2b4b595ab7a5e1d2abd2d2f5bd6693a2d130b61b90645a260f96ad5d175ecc938d6f49dd6a3)
(b 80
k0
(b 72
(k 0xe32b4a111a219427099eaf06fd2d5e56a2cc11b23c4f93a5827587ae1cc716dc6ab)
(k 0x8d12cab0f95ad5e132ad12c1b6a8a32bcab71a0cc1212156c1254af224a1518eb4598e204751562196ee32846e9c66f83672abcad419ab4b)))))
(b 62
(b 104
(k 0x3142cce37a9d26c9a222d76d30917198a748af38c8341cc57aab41b28b5d8449cc8b7ab0422d92c397262a0e749a277885a2c454a4711ac7925582a1)
(b 100
(k 0x38e5eafa0c474acdb071c5d6f55f060ef9a9aacde8d8fa5aeeeb)
(b 84
(b 99
(k 0xe51ca599ba4295a8599e64abc15a61578ea2fc8546b54bb)
(k 0xf11be4896ee3464bf41cc508d6e919599927c90a42ceb72872c2d0f3d5172152931430b552aaf11da392a859227783d51a93b8d0b2bcd51f2c5cd99e1cae32ecdb2bd16ad))
(k 0x1431f6792a238c1a96af083b07068ba85d68b))))
(b 218
(k 0x14c12b575bd176dbaca13bd131427598e51aaccf15a16e2f10c91719420faad6a94655889abf474ace3314b34c4cf3ad5e20ea5bacc54acad44db683)
(k 0x12a9f85e57a2eeb5dc6b33c47c6b67838e6b4b55d1f45dd6939728b04a95a39718d60d6ad28daa5dd5f33c1b1aceb31d5e2970b18c2beaeeb4c4476da0c1429135916419d663aad9b))))
(b 62
(b 92
(b 124
(k 0x6b50acca928c8b2fc710598fb475dd0957d0660916b7)
(b 184
(k 0x835bbbca32bcdb08314e0a6d836e3add344e53bc65424faa117e4a9ca92912418db20d4215fa0b6cf9305090c13c8fa4094d6eb3)
(k 0x7d2e4712a4a32dc3be7e8b3dcafa3a4fd665b98a2cc7d3143be12b72248b0d68e9de6aa86ee5b0fa2843968e3ea3eb32d97e83)))
(b 84
(b 99
(k 0xc541ce5224c92ec2bf2dc3a2e64abc37cfa8e976649e2db0679d56e425922d92a2565b14c5d3e97ed5)
(b 105
(b 242
(k 0xe945d07494c53bc7cbd4bb12f55d5f7c9d6a3a56e525e59a62a39d64762e92b8c3e8c251dd671a2ed5)
(k 0x38cb31b72b355176cc5993a6a89d3e9c7471de7a97e74a165d95e8b0e56ceae61e8e41d4756e2eeb))
(k 0x6fb8c2ed6616d173d50f314af2ed6e3ea74db0e5398e31575d8ea72bacc55ba8c249b6579aa1eab35b9465f8bf28cbb31457acdbe95)))
(k 0x62a4e730e6468f2509824e9171cce544baccf0b3254b64e9465b95e67872a0aad1f52513f51a4e50cf961e2ebbaddd61be2db6d1d5dd1f1ac2ed6e579be929a2eb33d428b)))
(b 92
(b 218
(k 0x89ca51f33d6f56c3a4b38591f679c677cfc284cf20e16257777798e2325bebce33951f31ca989d1d17)
(k 0xef9fddc959df273148333c3a616629c62dd2b77d7c8c96667874a84c720e165b860ba4b777d1d9b))
(k 0x46b6c15eebb9a4e779720f2599deb93ac75b6ed667b368b0a0baeae35a8e7184cb8ebe1d6c594256d5d2b6db36374d534d3b3244ad7c9907daba5edb0afaf96e4a91275897c4d0b3aca36d846d683)))))
(b 62
(b 104
(b 50
(b 142
(k 0x24f6f56c1cca635d1c55f2ebd8e6b7a4e84ecc3d6ae338e635a1249a8618a731ae8f9b)
(k 0x55d475651d4bd5f49cbb03e52a3b26c833383d6bf4749d2f39acc38a821da4a7a8d64db241ea8324e8eaba5e126ef3d6bee1))
(k 0x719f2f52ecf13243e696d9a8c93))
(b 100
(k 0x2db6d4b15f62cdb4ace73b53f45cb612b2dd7e4e458bc5f0ed978be8ba0c9fa2e6d89eadade2fa96bb926eb)
(b 92
(k 0xef2a40ef70add0b2853a0c185bc4e13e5525896c4e96e5d9c67797e8317c4e9767098a179e27c9b62f8c5284835fc9c3052293916808ceeb)
(k 0xb32dc9c4ea3273a0e57a0ca166c0eb57afce628eaf304ef70851e0e97b84ed15e4a8afabd06199d67336d66085abcbba3a2e97a0cc136c22ebf3c4c9c3bac9e9b))))
(b 50
(b 92
(k 0x2ecb74e95ee70e35585b20c8fa7693aade276aa41dee333b841b6eb314d133942bf)
(b 80
k0
(b 104
(k 0x225e2649ac2af73244866d836f36afbc491275661f2af9c638d224316b78a5e93b6cf5649c2670f1324a9639b642864d5d0635a120af3eb1c3b2048536d092ec6b4e9090e3389aec724e831ad22e7)
(k 0x599cced27427eeb39b6ce1))))
(b 194
(b 96
k0
(b 66
(k 0x52c1e2f935a328095e459b61020d9166d8d74b64aaced1ece12fc3855a5095e1d6b73e52120d7e6d95693093af9563ace33e493a5a429788be5d2f738f9214f124c346f1aba4f0b45db6a3)
(k 0x1ae599634b32e849d6a32bc6b1d61ccc55f9c6769c293)))
(k 0x28c1cdd67098e5983c67edb4255f4bc8351871a2cf1022df21ba59b6b3097b8cc122ceb41cf9219b6c924d565f39c7c906459d6192eb4255f4bc4fe16628b6afa5e41a2edb519ce4d93c27))))),
(b 193
(b 99
(b 179
(k 0x2dc45dfa384a0abaa32e5e654cdcc756c45d2abc98e7ecf5313dcaea66a09738b98f19)
(b 190
(k 0x26d52519267f45c31c7154a7cf71dcbd3842befd95a62a1ab68c85fe2f65385579b9ee87)
(b 124
(k 0x95435194fd0348d115042d6a38ca567ea8337)
(b 91
(k 0x595c15f436683556152d5e412b7d8ba4696bcd11095b5c644bf026dab68c98b3d)
(k 0x28de636cdcf72a4c92755b31c0aa9fe6efd8da469889bd55153cd3d4c52311a335f434172f3554be1faa3135790a343adc8cbdc3fb1cc5bea6245cbbad662abf37135912dcc756e7a65)))))
(b 75
(b 176
(k 0x645373352b3655d15248a6e4ed55332ca6c92a66cc52d464172a5274a93292a999233d17b9ea32b089d16349adeaeace3ea8ce12f4b0aa66f1d)
(b 190
(k 0x1fd472b19c7733cbd3847095298b0aa4a6e7ba326aa1ccb)
(k 0x4661b3f51ca4a3a9699e8ca47370c5515a24fcac14711979fa6893a5a896bf4d149a7a3ba1b4f0476c37b9ba5a97893959ee8cd044ad563c9228e95d4351d54b1c13f8da3d625a93ed5)))
(b 123
(k 0x4e9940a32f32d466293e852d4ab294a909543a6e708ee7bccc989ee48afe194a9244c59bc5cd5)
(b 91
(k 0x2c2a4c74c518a9b92699a9ea48f26a98f850d16aa2e63ab64c90a21d8ab715b4298a8b98ea0d5436d8e8e88bc74c71e52a4ccc71358b3d)
(b 131
(k 0x8ea8cc5124c72f4751f4c3324a518e49a3a9ea2e999e4d5)
(k 0x18f1b48d4f12f62c5c9e9526aa929898a8b99f2d028c5d414c98e629aa148a4a549d1e47b98ea4aa55d5043ccd59b98eadabaa0a92992093313d4ac5c85524c73556f1d))))))
(b 177
(b 182
(b 211
(k 0xa115e50aa26a8a11c567752e4c92fc850afceaca97a3aa89b4abb022865e34aa28ea5450a6711)
(k 0x2973f1cc9b4dc933dc2866ea497e5b92a8ea7e7b9372f4e14fcf757ccc295625c9374fd57478476929ecbc50ba4b94396ad50a1748429936d5797317))
(b 127
(b 188
(k 0x12a489435118d9fa92b6a151b1eac901cce2b34f9426293252838accc52852b5d0994d85f8fe7aa6d0e618389bd6b4b)
(b 178
(k 0x12b4f4b957ca2abeacac2a4cfc1fd0a4391e21d7337)
(k 0xadcfd1d4354b08faba2eb596b4353e43cdc2e66e8bacea18606be859f821f1eb2b076150cb5a58a5afcf52c2a5d96af2b027cd365504fd3a6aea1ad733)))
(b 215
(b 99
(k 0x145abac28acac3262f335451b4f5434345462a398576b65f2baf7a5cbc5d522369924554b584fe1fc584d2b9384a31b42a966294da733881dd72a5a4d3a3cc51b247e9cc912750f37)
(b 176
(k 0x17e48ad74555c265925190e5e92733)
(k 0xc0cdc9b9223baba1c55f1dd2f5fa7b410e99b8598f4bf55cc927656c715e9ba8248a9290a869ea62444bf08aaf23c9d14bada465ef50b363874a1cb35ac9d9b9222bb7f524b7978369a5ef33)))
(b 188
k0
(b 72
(k 0xa0c455f2ba8da92b99eb3f5ad3315d8da1aa1ac2095c0b4f1b50d61a09ea4cd3fb5cdc5666669d11ad97295ad717)
(k 0x2972b0c0d06568ba3a2cebb3f1263dd5d4fcfe3b8c765a2aa5ccc0f5bab24b9ac82beeac7507028ea9628259dd57733c9fc76bb37))))))
(b 153
(b 182
(k 0x4f43862a49a9295ade3a5729f9924b5514fd450c74942d3c2a3378aa5b1708788aa29e864dc66e5e96d2169333)
(b 176
(k 0x56d3d5bd634555555d2f5453f0b0cbd2d8aa829ea7ea8d3cc9302a89225c97b5462ab1aba12351ba8b1cfc852e4b0c563a14765545153266737)
(b 186
(b 204
(k 0x96a14b71dca129aaca92999425dd652fca160ce92bd2715)
(k 0x11d09fade3a292c8c7511596bea2b069302166f598ea922ef4951e233329615f49a24a3071398a2a857255296a3a7e9b94b23c9f2d6f6858e99341))
(k 0x21aa1a5a9ec754f454bda7e0bf2168a93ae972639655ed6b23ac731f4f8aa5b37064d3d1d43936b7a7f3328699a22a4a8286ad61dc68d0e851a3285514396b154369f2f))))
(b 161
(b 176
(b 192
(k 0x51561244cd2a5314553d5752d08adb69a181b2a2aaec6d21516c29fa5f1d29b33)
(k 0xc0d841739bb0af2aa993454cd2d0e2b792a638b09954d255334283fb1d925d5330cb9fb1d2d54973312e62635babb328aadabda8a5cabaa7a5b3d))
(b 178
(b 201
(k 0x1810d4b39ba8a5ba66a3a4c24d660ff5b5496ac735412b41bd9520a3499fc4aebe97b36872d69e8e9aa85)
(k 0x12d4cc5ba7eafaae97a660fe49db48f2555b31cb5a7cac30285684914cca1aaa5a90ab2a288528471454cd25410e85a7ad6359aa4f98eaed7d21b6a3a28515215215158104eb1c8a43c76c337))
(b 186
(k 0xa2de54b4cc63a669ba5e2e4b0a5ea6a14c7a7c85570ab9febe99a9649a5e15c931bc24e9a536c2ab92a97942872d69f15)
(k 0x16b504a0a9f4929216b49ba66ea6a832d4842c2a7a86a14ce2a9090aa49496acbd31))))
(b 137
(b 201
(k 0x12b1458d9615363b373dd4744446d4686851cad0d48c59cbd2d42d3c2fe22baa5e42a9a4a848d94853253e68859566979a55948d53331529089f2a6565965e2292af5)
(b 189
(k 0x15271b29a49f3dc9525e88a3aa126ef524c56cd1549324aa5e5994264a2b17)
(k 0x12f26f17535330a1b6c8c9ec747ba867aaea8ea6e3d44ddea8ba451db0c84959268b828ecb2b48d452572f45e9e0b795d966711)))
(b 173
(b 201
(b 182
(k 0x2bacb9626293b4f16da793a62a8f33)
(k 0xa0d0c51d4ba0a368a97751eba7aaae336692c4b519b90a967aa1c52cde4997259a74c5a7cacaea96b2b0ea08eec8a8b2f19ac8a5e0d2bf3d49924493b282c50e6931c772f49332e9f33))
(b 121
(k 0x4fcccf71417a95228cac42a86142a5bd58d594bf45657550a1a598e8b96527e6731)
(b 97
(k 0x96caca7a8a96a66b2db4a1d542db4131cf545575958639fe6691d641ef2d4ce8616d96d6cb728575254c50a5db52a9698f4195de42da68d2d57456564562e31d5b53e6697a4731)
(k 0x3d6823d64212da0d850b2b48d3126333059541b69c55b2dcbf95a067ba2e91874db6626d))))
(b 181
(b 201
(k 0x12b594d1434515a22e966acada6ca145dcd2749b21d3232e85fba6b268ccd1d048c75266c97e8a99a13f8ed3434b352f244d942d04475322e832aa57e3a9a26cb1c15359b2a66b5a86a094f52e5ef5)
(b 97
(k 0x2469e42db58559499cc4f5286969b27a99a74d644768e869d28da46a0a6618f614cccd2466ea58435238f4753748e8779)
(k 0x1615d4cd3d45569eb2ccd2d1d2b0c7423b37b09ee4759d4b5653d66226ea953d7533d1d50eda6d)))
(k 0x429f6474945c1534381a5e1ab2f2bc74cce469f8baabd4d25453666aca5e4a944cd0589464f9fccb99a5e7d0e999aa62ec9))))))))⟩,
⟨(b 144
(b 100
(b 218
(k 0xfd3051942cf90899f97f0711360a3271857d7e0e7c90c3e56ea70bf92a26db)
(k 0xe542c282755faa6bb96664cfd5724a8ca6283abeb3aae81b3617ec141d293e5210bf719f3252b82fe4a8eabf3f6d94fa3141649c63aa0e7c9b65b))
(b 94
(k 0x67b94fd3c4ef040b24b3789be494fd2ed414757ef90d7679f26e90a12adf334d78599220e94a3ac372abc12185b359224221d1d3f5f8df61b8c27efd4757e71966668b6db)
(k 0x3248915e324991caaf41cbf219420a3be51f4a90ca52459e254f92ccc32da0c1baa1368f242872a148d13d66a736c9b)))
(b 174
(b 200
(b 127
(b 169
(k 0x6b21c8312e3594e41acc9b20e9aa629ed04286524ba424d9224c8b59427d3066a73)
(b 124
(k 0x8e9d2e52ed210a18ea6abc9d2a2859d154efd)
(k 0xa0bed1d41d0105ba082ba84c139bbc4e5f683a6280e1c2ccb64d4ef38cfb0ef394631d4ba3253850cd47e87635c749b39cfc183198e871a329ca84c1778b325dfabf)))
(k 0x74b04e3334cf2e50129c3c9be679b2749827185ca3aef37ce938d7ea11be7da0253982bb1418ea72263074fd66a299220eb967a42e50df61922a09f66795e649d2538c3c1cfb3a5670b))
(b 102
(b 124
(k 0x90a147a9d26f9ca6d3846e8b23e9beafa0656a3e9128c50896749be5c956394df3a4d61d946b30e581ace8faaa909f685a127a95a30f035ad0928dfad5)
(k 0x2cecedd07ea0f6b2cd8f8fb842b425034fc3c82aa16c1395da6ba12779c2a30d52cc465fe06b582cc657ea836b8f86faccd51e4e3375dab9))
(b 228
(b 112
(k 0x7a9df5312afd1be608fb1d13248935509cab39cc598475825096e7eafa8c3960657abeb5aee97)
(b 132
(k 0x1bad5047582fd6a9eb3f57c97)
(b 117
(k 0xb32449b11a9fa8c4f30ce121c5b)
(b 137
(k 0x12d26ced21c70a5c6f8ae509da48abe73)
(k 0x59b95113bcfd0599f4e64d90666946af07dc0c9941cfd9c87d2ecad0e66f95a4c96e4db7430a3e569be3e932e58e83752ead294a326c41e32949de20c737ea8566272ef49467c85614b467ca59ad5)))))
(b 60
(k 0x11f20c731ae419ca66abc9b0bf39a3e70936e336c37d06449b60fa6f9ccdb4c9222beb3a72719cc2f21d428f8a14db54b9)
(b 137
(k 0x92a7ec3b6a5c956b3d4c23b67234e64ba3edad7d8f)
(b 123
(k 0x4babcb3a7e41b54ed2acdb)
(k 0x80ab4b936c61caf81a3e839b65ca655f072c1d126e91f1cd727689726c554fa8face4dab4ef6ac74425aa6d95627e8940c9fb6c954252e15a4bb54db4183b6ce8fabed52bd36b3)))))))
(b 164
(b 180
(k 0x14e913549730cb31a753afe5592ecf156b916643afe4b8d66d8a5254ab25de28e9725b)
(b 181
k0
(b 179
(k 0x1cdaa489e2679669c94e51d9c1ba7325daa609462dcaf39cb930453bbd0cdb)
(k 0x39d070f131cd55068659e62809caaac542ee78abec7c5686d1ab6bf95e53ca4748d53bcfb2dcd99c9fa83992859ca6f8cf53896b74d937d3f41caf59a0319))))
(b 124
(b 102
(b 180
(k 0x15640accad2dd7f244508da489666a8fc285ae0e9839ad66779ba3295f12c656a9225bdaced)
(k 0x1226328cdf4c483b2e6b13d908d66b942889ca0b36ac8511988b73a41b4c635b54d98cd1c10b211b4df284d64e54648aff2f06d484c65990a1d89626a6ae7c57358b75195709))
(b 123
(k 0x14935e3a649de57a4b0742c4851d3ec4468331a3a4ab928c3bd76749e250898d1e167a9dae71fa484ef4c54184a0e949daaf8fd4a43ed4a9e92285c868ed5)
(b 109
(k 0x83aacdf20cd52bc8d2443551aad06fae46b439065195e9503a4ca877395e2b972358d50818ea5274a23474bd0939946a1)
(b 151
(k 0x14adf244ab1ce579aa48956b708eca4a54c50b4948eb75aa579ce4a976a1)
(k 0x1416a9cf1f4252f4451942d310e9739be8c9de98972242fb42cef6ad1c729125b883ab4e72e483a86fe23ee5444ef254f937e8e0e5369baa1254a61f2d72dcd537cad2bcfb1d)))))
(b 104
(b 200
(k 0xc30f135986f9384ed42cbf23e7897e25cc3264bf989427db8c475e21cd7e089789ad0b619dac129c859ca749e21db1d7d850bc4d73a4bf8c8cd2fd0123af198874c2ca13963eb9)
(k 0x1865311f4c9664493178a3a0c74c8dcd6f9334358a697946c1146418e628e12b38a6619c28f84c50650a3e29cbc86186832fc9757c36e31254ba3edb063e3a1ba5ca18f9dabbabeb906eae63ea7))
(b 102
k0
(b 94
(b 224
(b 200
(k 0x1cf21135859ae16cc7204bf8ec65114bc486026fa1678a22504c73563b31)
(k 0x6bcbc50ae4813348ea7e909024d98ed514397a1266a1650b8c495679f8cd1f662db0e797a4a949b6778e7284d5464df2e4db25e5c9b7253963b7f))
(b 179
(k 0x27f8f0df425aa5d94272d7d7f12571976579f235cbc7394271866b9cf16395e5c8f14c53f4f5ca1df3d47d61395312429e9f2b09ca2c33d98d6dab47)
(b 159
(k 0x7eaecf94b52f45438cfa9f8d6989e3252845da527e9e31f)
(k 0x74b9d07394e33e4284b9599be7c93241dc657d64db094b955e334d7394a137ce33c5fa88863bc4d797cc48484c5cf4755ce5908e52663eef))))
(b 84
(b 224
(k 0x50dda5bafee7098d1c8676b0d0936c1e586788b36d96e66942216a1484b736daa48866bbd313ecb735c95285ce5b166bfaae1deb742cc3849daa3)
(b 132
k0
(b 142
(k 0x11d445574a5312af1f3b44a9f68e942989472f)
(k 0x42dcac32fcd73bcc9374ed16ca3166399ba0b695265865f946f9073598b6255864890b5188fb0ca321b8c2655b3bcb60efadd1d15495293994661d5f42cc33b4284b65553d42d3139d1d1f28e3ad5))))
(k 0x3248e850ade32356621033f4252fbfb9c2068eb936c1e52a1f6d535cef4c5ce219721cefb6da16a3))))))))),
(b 167
(b 121
(b 123
(b 205
(k 0x12eaf444ad43cc72d4ff4353f0ed5591e4b93e428ea4496a0e69f20ca123d5f1309d4f8a3579225098317)
(k 0x13b41214a34d53d3054533cc70cf89ad44c672a2a2250a82ab0a2b04aa678b4c444d52ba2d044352e5598e4fcc53aad))
(b 186
(k 0x13ac151430666bf33d3f145218aa5fa7e67ab45058250a963a8fe6da8c8892aa0a8a4d9ae6113f4f9865a9563c897b5d7e7d)
(k 0x2fc9faa292aba99c4d0f1514f97e5ac5c5c55f231365596b2f0c18b942988a1505171fc753e94a928c339)))
(b 115
(b 179
(b 85
(k 0x49549514c155480b13314b4515fe8baba96d844deba9684fcae6680a2e112af26cb79fd64a3a7e8ba6637e5a4cd3f2b6ba57561435894fe8b41)
(b 117
(k 0x15a6f028ebf2b4cd372792a2a95a97d7517)
(k 0x4c4971946d09763ab66f876ab49b31c4fcca8ba5e823096e9d12f3b67ea0a5648d3f4ad2525e9624d4b31c973b68a2666d5a53f25c5792e2d8de4990e5ae06ba95)))
(b 186
(k 0x14151457d116094a1334a94a9f21cd730d749d0959289b15c7f49d2c28325a59595047935eba4fa6209f2dd65814c4d79686f48e8a85)
(b 144
(k 0x12f2f31d0d12f2343ca8a961967f2524c91a5a60a621949512685306a317)
(k 0x11152cc12ce8ba7e99897a5e468510ea2a9698a7e96a1e25cb527e2e25e973a54b918528fee911798a4aaea5aaf24aa8a2eb4aba96d042e32580a5aaeaa210f5188cbcfb47))))
(b 97
(b 193
(k 0x4d95a97384cf28c5593663b049f29419f3753d1789a0691a5e95ad41dab589a1a95a464da664998e8b93eb712b4fe2686a3a142b524ca51862ec3)
(k 0x12eed66c4d29133a0ae2a496f1d126629825a98615b1d3ad1148d0a6698e4bd146099a57a825a8b542a2e4b85ba3a8525d8663852b35115053158c2b6831d305db2d))
(b 163
(k 0x13935c335c267a1aa5474c309fc74975794625ee12bd1d5b95a85)
(k 0x1c2bd30c5094a14189a2e6f1e546c12b4505826395e8e99a5e8fa568b507f5095a24d1d5b9674fd2b57b3cc73049713f8e8a3a6f1d8b844e82c1294af95b0d0b2d)))))
(b 162
(b 179
(b 133
(k 0x2964ea84992fcaf12f39a469b97e57b045955e5f92660af4c506f24d364c93e57821c6fa58c365174850df294eadc5f97a678e657922458c74dd8214737ae2b731d3aad)
(b 115
(b 85
(k 0xaad1d73625414c4a3a62a4c0459d6eada2e9ba9263cb45dd7ba38f2a9a934509a2df55514f29895b210ab5b9263593e184875695f5d)
(k 0x4f9e54703caad8208930a7d5a5a95e3ed749d0a9b1cfe438de0d68b5ad2c4455a4d8874a98eed))
(k 0xbb2f42bcb742a02156b72bc952f642cf3041853e5d8952d52f0855bc85016798e52d3118e5bcb4950955a95a668831e56f21315da9d)))
(b 163
k0
(b 173
(b 121
(k 0x17656a6cc714799aee918a8cd54597aac54656a299a67ad45553224aad9599a9f)
(k 0x2dc2dcad9097acf51c9916e2ce97a56ed9698a2de8a74a744f8b3ced174bc2f50a99aa83b65b675154b25e4f9563795b5d45e8e24b2f14753dda42a5eb7a7ce92d656bf))
(k 0x22d7f551bccf04d6a7376790ecd1925f8b7678a2b256b2b2f42ba7d4c5212645e9164ccb57e3985ed1c9296e50aab2d4f4fb265216e89f19a5ac849b4ad9317))))
(b 132
(b 115
(k 0x54d3f46d04bb12b619364b84baacbb8ec0c4bd0e8ea0695c448e9922cf414954f4fd1d40d2e4443058e92c74af2964f0f13651ac614b4da4ebb8e9d6a791d28d870d)
(b 121
(k 0x19ac7494bb4442664ea8a7e91a7218ecd2b4ab3aca7aee422664b0d12b81828d768f21e4686a4e0f30d48d8e5464b0f)
(k 0x18e9d93c3c1169d215764c94a92a029c92e50c0c485068e976275464f9425284ea96730d)))
(b 117
(b 171
(k 0x13290aa2a2a758727245b748b9dabf22e95b2416a9d908aa9f65b8f28b6e84cad4bd474c74ad7e6683caaca11852b64c8c31d7e9c8f227a661e52b2dc2764699335db2d)
(b 170
(k 0x2657f455753914b6eca53f45c53e8211f2352e8a5d96ea69d3214dca0a729088549d2352d7e09f63cdc9f98aa2d05bb1d)
(b 164
(k 0x14519a133453366e4588b53ced4ccbba597b21266b194b95a6e88a2e9c99a5ecb410abb9b94b31d7e91a7226f3361d2345dbb1d)
(k 0x1554bd2312349e8210f4b9598ebf0de11d3c9bc9948e42a884cd1d374ad2f6e8a0c4449c74c73b57e66c4c546826e848d04993b4853353714142aba49a4f1d2ee4317))))
(b 107
(b 187
(k 0x2a72f19a9aac6429d61656690aed504dd8ec4d2517e429ba4c99a09998d5476cad254dc4bb364209acdd3a46c84b6a6e6396e8512950b763b031239084599a4cbb4a14e9d63acb75552b6e97f0f)
(b 182
(b 163
(k 0x45afcc91847d4c4dd13fa0aa287a426e917470bd5f9769296e2ddbb1d0974e9929f98e45946cd)
(k 0xa5a4b0d45d5111d4aaa30f161504928f250d44c787b2425d9a5f9167da2e12ecd22d2b2cb1d81a8e0974eb34bb22cc723abf87c848ea069593245a2e8985bc7432542c09269993593bae1edd))
(b 163
(k 0xeb0cda08b1b3547544cf3ae6b13494dd40c25d9aa3c852904eb1cad32831d329d908cd2b4bf4299e2b5bb1d)
(k 0x856697f2117e5549913a47b347f4fcb55ae423ea52a8c0ceb1314957e4ea7ea89930d))))
(b 171
(k 0x8eafd2ead1fc8f284cd0cd4baec5dad42d5daa7a665d926b71924b8759e56a469425d98a5696e5297ec7)
(b 163
(k 0x1754e50d0c75a97e5b98a992ec8b041a5d765698a5bb342d56e989754c5765fae212ebb2b4b5a098b1d)
(k 0xb70b731ea66691a5dc852909b5aa665f9762ec5aadcc52fddb1d3a418e7326d56668bb47945474bb4d4dd4e52f0d))))))))⟩⟩,
⟨⟨(b 182
(b 113
(b 131
(k 0x18aab22cb51e4142b59ca42dd12f3f9e63393653d11505214fd5d4e47d47a8cd5)
(b 107
(k 0x186bacf21417cfe338fa4d96e08b154fd2747a8c1f642a9)
(k 0x5ca64b7344a90775b9122faac2a5565ba6c2154606297c32a3478b928c67559a211a772953acd10d4be2216f193cd2f0aedd55697ce6ca03fdd492ab0b29ddc29d57682a1)))
(b 169
(b 203
(k 0x3cc3088d335671c546708a267b14a905b683755588d6d89c924c979a95210ab678e26299a58821e7e611fc7354b445a91e62d46559160eeab67936af)
(k 0x2cb1515752ab24693a6d9e74109d2a59ab2b44505e65499eaf))
(b 127
(k 0xa562cf4d9284b72743367aacaae98a5a11f0d4bca19cc1c4e54a4993ad1)
(b 99
(k 0x4ea4c872a4c9294d90b962a34b29e657956888871fe0f5f139575565b886c656b4bcc953e0ecf)
(b 197
(b 92
(k 0x28e92469e667a72712cc2728d49d1e3f9c259b6467abc9d)
(k 0x23c4f26428cf36c99a62d24bd2752d2bc2bd56cf0ce709725193a2a2c949ca32e466ce55d3ed3fc59313148d2e49dba846b342757242b147d324d9576920714c95eab28d9e77))
(k 0x59cbca9146c52749914d51a3433c5f519524591eaf08d8a8a4cfd159ea4288868aa75f33d49969536c85193ccf57833ce30d29451b651114938b44b315936abeba93))))))
(b 188
(b 127
(k 0x4e52727264966429324a91e61916192b31bc5b4f8c952536509771b08f629768389f2c4b523cbb49deb19)
(b 204
(k 0x6b1dc429427f30ca098667a6e8f2ec50952358fe5d9b68b10e21cfe358ee659c25dac417d0a8aaa65495f4dd215f569506560ff2b4dccb36d271eb214b50e2228526e3fc54bb4852d49dc2a3)
(b 155
(k 0x95a8b41605512a52d484bb49c235191b5466e9365087349d3a6199e2328d2747d285376489bc852d5497765)
(k 0x5555f4b51b46446515336ca6ca9a9cabebb15f8a866c6d4d42aea679e696a4e50976176a31cc8b49c9d30c7d08d66942c92ceca46c13b11b3a56cd1c4428cebb8fa5db644decaa14b67341))))
(b 184
(b 173
(b 204
(k 0x13ab91b2f32856710e54b6ccb2dd0d344126f32dd67346bf2d)
(k 0x2aadb284bb06db350a649664e943412826397628a9d50852552ab11ab71a459d8a5b90e34a74a17ad949698e50976669b2256cd365752868339))
(b 155
(k 0x9da9abe9d92a5dc642822aaaeea27421d3aa2a3375374a9ac9771b)
(k 0x1410b3b3682ac95e6ca5a19b414b4d9a4823e82cd3cd55364d55dc355f17b5063663a86509764b4a150466aeeca2374957d753ccbb285434869e4dd5f2ed41286720518da7c93285aafd)))
(b 178
(b 113
(k 0x565ea90a764869ee715661d043fa42518de61972276f547cdc566827e9b29bce4d5)
(b 212
(b 167
(k 0x2e49328cbd5ec49942bc9ea8c9aaaca1c24dc20a97e9474f3550e5a93f2d1415a94649a321fb4f09d7ad04d53450e0a15bd753f2b1725a9565193e14f5050e4f9c5266395d504233854339)
(k 0x17242d052d31ca10872ae825ba5abda7ef506f51972589a227d564e96e7a9427097a2dd753450efd))
(b 201
(k 0x3156f53d3f364a7926a398f110db96ab29fa6e36cab30db266bf4215b238a722cb452cd419baae6299a10a6d25539335aa28c9d254992a4d1434c53369f07)
(b 223
(k 0xa11aa28f395154307264c73154d0a19c9928c93b4134463a9e6abf48d42c8ca86a78c94dd0ba689b8d222d945666eaaa7c35a368e8890b574b314f43821e6f8f95ae4bba9e95a7ec9a09faf5)
(b 58
(k 0x11af5274d510d9b9aabba9f3d0b9a0b454744466a22db0d59ea7e9c8f54b539a78cd2a4d54e4c79bc1c98a729e9199fa8e53c9d36d3f55cd14f6821728728ea6a832b09f6dcfe0f8b)
(k 0x15d9cc1d1955483a9aa3cf531043d3e56ab8e67ba7e1b34f4fe7341))))))
(b 186
(b 173
(k 0x2ae509b2c723250aae6397668d74b2aa2f515f3de722ba93a3aee70acf4120e9c9a2beaa212666943393d68215f519729330ce118349b3e5b4f)
(k 0x2ec4b52673abe5098e5dbf55d3553b5049cacb0b55d1904f68ee74653785a5aa1a9af50c78a9eaa3867d343f526578ef152d69e6a82a69e3b98e4fc54f5afa8307))
(b 200
k0
(b 170
(k 0x2935d2ed3b2ba9da7a83d5c2860f39216a497721444273559f8b5ce54d9b9a2ad841e6f6b534c5a4942a096b24d4334511535414ed9f2d)
(k 0xa7cb429ea9506868587eaa54f50477186bb31c59d3b5ee9a57c2e6f154fc7a976a786cce66e83a5b21)))))))),
(b 42
(b 81
(b 113
(k 0x12141aaf170d589a429cd1c899ee41ccc3555b2f)
(k 0x5522c5f9b66699225edb628f6a909322d7e549ba689aa6698a1ec8364ab42fd06358836a8f649849c9c555e27ca2680ccdb6b31b659a82359eeb3a2ea5aaeb9))
(b 121
(k 0x38ccd98a824c6ae9cc5c3aeaf4b57c43d06508b3638c775c9c599074f51945d1350a1e7b9ae56887942830bf81ae6bbabe6b2eca3668285fb1936ce3335d7330ad6d86b2ccad668f138d05509772f)
(b 131
(k 0x1077e9ba6ba0a71aa4669ae509ba7ca0aaf1b65093a7c9ea719da6a926b305fb6e4e83925a5abe0d2bf31cf743e6697ab413197a0dc6bb)
(b 76
(k 0x82b1cd13e4c338c37c8d6199a62ab442d5a4a8e25098a0aafd414d112d4557cad66abc49d8eb3a26a58d53e68e6fa5e226cd36ebeb3)
(k 0x1bee335c9d0e36691697aa438cd641aaea5926ad0cd31d6668952629765c93a2cc9d4a897accdd38cbb50bc42cf13568d64181555ed72b57937cbb59c9d43d9ae1)))))
(b 18
(b 120
(b 200
(k 0xef35cc90e63e9365097ed52ec4497e8e9a26a98af9)
(k 0x14d6a8c92cc9523aa10a49a6228e9f5b64ec9d1711d3e5073355a18a9b1ec6b1ccc959889d551111181aee22c7dab913074b5525dccc07d54967073de674b))
(b 96
(k 0x10715e0d7448e2af28d7e7b95762ccd672ec4757e64a426aa2e11d7bb8d77470c9579666a87d3b4a322d7e0329ef87aab8d772f)
(b 72
(b 190
(k 0x1f4a1234bba2eb7a5eafacc7b18781aeea3ae4216f7669225f9e21c4892b4d738592af)
(k 0x27a7d2352d2a4d1064d8662a0a5aaf52c354a9619567694225aad284475c8486c2693b4c957d1c489925599a5f942167839ab8745ced44d4b59864c94e33dd2135d134155f2f))
(b 54
(b 81
(k 0x2e73349d134bd4757cad17259a269797edb)
(k 0x5dd9ce13dcdb3c42b4f63891250954b92ae2d8f6898a13ae4e18c711ec3d8b6eb99b247b83619844afcc52ecad36cb9318b92b4eb2d9a4284955795a73))
(k 0x30f030cd8597e3ed5c8944c1e2a9268b21c6c92fcf14485496cab3ec9c568b33e97f2f)))))
(b 50
(b 96
(k 0x25ad5639d4db38caf284812acb7a96aba8e7ca0ac502b559024588119ca922d1276afc276ae26290a22e3274af3568e226a59f68aa4ae33e65ebb)
(b 84
(b 113
(k 0x71c9c9d2324ea434b3555f1275068e8cabf132626f9aaaf99a4e9432f)
(k 0x324eaad2052d464f92249338c549164091249942bf0cd2a4d9324ea4c55f1f433a16c92750249acc71912758195fab3414e30df39a759a2ab2f4650556d1357d47485330f56dc9d92af))
(b 54
(b 81
(k 0xdb31cbf12689a66a397ead4bc4592749a8eb3121a3a5e7ba329398ebb)
(k 0x64aa41cd66629525f97664a24b90e65998e5f9925d97295057c46b3399525f9c65d9722e5471ed92a10f6459c2afaaea387598d92498c331ce6ad))
(k 0x2a55752d472ccbb0a93a9265f9565d9b67d24abb8444e2c91f6ae6b9eeafa262ac733c45258a5497e7d9391355e5e3e5171cd131b6166db274a9b3aee49aaf27086399aa4997664d1d8e23))))
(b 84
(b 113
(k 0x71c5d332af4b3555f24f13090e1e966aa264e9f32f)
(k 0x31cad0fabf3c4c941424e4eaba5e0e93aa39524a88ab328ccd166389c65688a8992a4e9ae0ceb3274ad2548566a0a22ecd51d2728455d9a75ccd92af))
(b 72
(k 0x3355ea5adf5b5dd1357c2255b8b8eb2cce341ede5ca96bb889bacf7334d7256bf3315a66ace3dcbc2a98e5487341d666486691a7135c955c87bb3491262c93b55f47)
(b 54
(b 81
(k 0x7b31cc9284932fc49d263dacc49aae93aec8ba26069b67ba4eb9)
(k 0xa3a5ead254f712f6da268b92693b64c70855092a569d66d89998ce2638f6c912f1e55a4a91a63926214af254a92cce22bceb334bb2cd1269068abcc54492a18a235698e73))
(b 120
(k 0x9d114a11e4952a47b2ec1e55a3d91a2b4a9334b3389762b4a92ecb33251251cbf11417f0722aac2ae8ea92ecfa23)
(k 0x41cf7c3c0c495c66297e669d75744c2ccbf449526b9432759c57d565196650acf2f))))))))⟩,
⟨(b 177
(b 127
(k 0x74a3aa8a5a5cd9d4146d395743165a74a3a5dd649c9768e8e63796e474bb3a462a5aaea835747d2c9c8954e58a6e88f27ca12753f26cb174cf4528e63b9624f89ed04e92ed1f2f)
(b 193
(k 0x13fbcaed2d4753d13f50a5a7b98a5ddac5da228ed74297b55f67eaba6e3893f5f55d54d6155d422ff4b8ed0429499594ca5ba5a6f9763cd3d2ed4227abe994916289bafeb9d4e3b17)
(b 182
(k 0x9fad6934bc9b8accdd4b4beda8e9eeb5830aaca1316ba5caec26d67384bb2865e0bfc4bccfb5754946d579f89fbcd2f59d155151d4f66e176912bca124def41)
(b 215
(b 176
(k 0x4ed514bd215053d4b51d2ed5d3ccc9)
(k 0x4ec136c72e4f79dd5d6f5ad43574ae8ee479ee07f30db450d75772f24c17f67d75261d56b585415093a8e9d21427f5251d274916384ed2ca2a96a1036c55435d4757737))
(k 0x25aaecfc1e6fdaea5b3715d8ed049d879b4f5d46c2cf45b0d042e67b6b9b94b69d415bd1d27a79d767e15b96a7eb7d856b4f55d8b9ad2f)))))
(b 181
(b 204
(b 207
(k 0x66a8c9331c9d2c45894657adca92e44fd2647972f7)
(b 197
(k 0x15e652ec28cb961daccf244b30b6d2d4a7ba9242a8a59a733f1495f863a94b32f46f235225d99a28db29d146378ee3f98eb1)
(k 0x9339d3d05c9465edb5764999e6f89fd9d5366d6ba4a7b230f75e82fb1cf745a7a5c8bf4f57b3dd8f499634b)))
(b 201
(k 0x6cce555565915a54d4744767e93c8c4fe3a329ceaa9ee96956c712fbfa46a1b1e5be4e5c88ee457b24e42b27232cc2dabb88b02b5d2c3b9eeb9b38bb2468da9a8531c930b179d2e7f41)
(k 0x31c25e7fa0a72bb5ac9345cbf4b44b58eaaa7291ad631d873dce359d414bc6067f232e5774327e8ea82167256a66b07f5c9975b4e62e93a473d)))
(b 173
(b 204
(k 0xa4ae4c728c5f4e4f7554519ef2f2c4934eca497a172bd7b962518ef23)
(b 201
(k 0xb3c9d2f023d8a4ec9ece4d9ee97c8c97aae8aa3a3b828e47b91de4f4113993b1c93)
(k 0x2972f25ead98e4ed232849ca46bb7b9275502db2db3b1e3f4758762ccf4e68208b7b8fc9b61d762cf2d6392743)))
(b 161
(b 187
(k 0x61cdd3f2dd414bc61a6e979a2a08adc5d795067a9113f9e8aaa4d4b4f52f9ba82cf14dacad62753d2dcd16391a9784f966716aa7349)
(b 193
(k 0x153a7976a0cdc2d72f9ba9f1b2e6beacab0ada63ab69ea8327062dce639967a4892aa09be3cd3d073b9b0297b7e6e5dc5d4b)
(k 0xaad3d4150c3ed61b3a9aa59e6122c333d4b53c2469ec0aca67bcc3f9865b93ac08912bde64da5ebbaa94152d5d089ae8ca4699af3a4cdd590c7bba9eaba5e5a5378ba7eb28b9d3d4b5ed3f93cf4d5)))
(b 179
(b 153
(b 192
(b 211
(k 0x19712a50b0244c54d1049b3ca38ab14850fe4f91e51cfd654e422e8f519124299e5f966639722bca3154b71a52671)
(k 0x23cb92749b28d3f21426e9693a7ec74e45eec25cd235ee4eb4a729fd042f6a39c97317))
(k 0x167a0a467da7b2750d39273170fe39c48d7b2ff1341a4a729ea873f))
(b 193
(k 0x3895338cb9c5eb2b0af2d6cdd490bb9fa834b176a0864ec31709d5c97655abb9152e6e354c739d4ba4b4409db9af7179ba4f3d)
(k 0x31f1baccdd4b2d33d0b16a97648d3737c71ae84ecdd3d52d3fa0d245d861aed41a19a28ba7a45d3749ec2e3)))
(b 125
k0
(b 175
(k 0x5dcdd4b4b5594f45f62ea0ce4a09774914fa5aaa9d828e2f4f97a862ed4991848a9a9327a50aa24eabae906551922c5136b5a9ec7b3c62d241e55e335552e69a6193a50aee6ef3)
(k 0x71d6e821e7375553d14f79a7b271416ecb4c73de72fb)))))))),
⟨(b 94
(b 125
(b 99
(k 0x2fe1ee30cd5fbbcc512547566e905dda54189a22bf8abcc57f92a1e2cd3151e3301)
(k 0x3bd9ab92ec0c6f16990b669ae4dabcc70f144a0a08182bc4c54058e749360fae96b86b1494c62250d5b57d7f92bc5213bd1d4059ab309948a4a8c9aa8286ac15258095e7c9c6334993e4d538e1ead))
(b 132
(b 109
(k 0x131334d542c1f5aa63a4a49a16fb042d9b4988a3a8c94b24d0b92bc4889aa149aab361692916e9)
(k 0xa52e4dd325053341d2a56b9ba6aa3a789f2b522c07564b348d4c48b415ea42c7d2648b415d27cab4292a522cf1859ae2af0b35e0a6ea3aaf))
(b 83
(b 120
(k 0x1de8d374d73c505464e30fb8aa4a87cbc2ed6a5f94b4c5214bd671d)
(k 0x1d2b924c2bdae59859d92af1f457aed313bc44cfa49acd9a3a59711d5d9726b9c6579937f4bd42232541293ea16b335ca52859a5f9c6699166284859232966cd3753125492a16d757a0c6497e9b))
(b 76
(k 0xe335c8d048b1e5e2446b46ab49b3a4a30c79795a1c72f06d0b52d3d66a8eb520a5281964285b35c6469f242c836b92a6e936af)
(b 69
(b 188
(k 0x19a5a88c119462189645aecbf2bc3355e5f96a8307da94365d916c7)
(k 0x66cadc9d4b2824d98ecdd5d1d5dc2358ea1d1cc09d23a5a68ea1e80dfc506028a9b257a1e1f5d3670b9118af3a53143c9b568749f53f5dd5f51c0d89645d9d9a11d498c62326d4313))
(k 0x1ad22fb31531202af3a4aaa0a749665f95e7185dc06624be1ead14638cef42caf43efe1c685a1f7f4c50615e9312ececd0bb97871afcc53241acfabb22cd220abb38cbf8e811b8d5ea1))))))
(b 110
(b 76
(b 99
(k 0xaac550f494495c72f4650b0e98ca4a97a8e5fcef38e3b4b)
(b 89
(k 0x1debf38d0b10a768608ecdb1acb6cd374d7122c7085b36425ba3a6e9e24c9c6d5)
(k 0x97b8d292b503444f941460c2c28e5e818d585a0c669364297e5194a56852b55d2ef1de56b3c1c299429461f98ed7)))
(b 100
(k 0x5fd673eb350f4bca10a197897dfc8338cb6285da8badc0fb7f3ecb645dae7aa1e46a16db)
(b 96
(k 0xc10c135e3a829e28113f7da067789e6ba1e70adcb30d57d9ae0dcfb3a566db)
(k 0x2dc9133d2f36c669b65b91a19f873b54a49cad43cdb4881f5ba71add42370b3265022948d3a55a4a83eaccdd6d9422148d244993a56e5b))))
(b 126
(k 0x812dc9110a0cd77ab4af20d22132ef5f94a931ea5797e629da8592f3990659819af562b04ad1176cacdb61aeaf3a4692ccc5474166e3aea64cd08ba0a2ea518c9311790a2a8ca3a49bbd6ea3)
(b 100
(b 111
(k 0x1050e98ca0ac12b4629e2f90f94c95e74a023a8c6d70a181a5ee324c9caee0cc63a08cd43c995fd179782665f7f4fd5f8e926ef)
(k 0x19b5740c2ec661f4f160cbc8326c59ca52bcbf19906730ef5d9aa5c98a35cbb2959a0ef19dfd0b3d50522c7b60c4c306725d9aa878fa66906db))
(b 112
(k 0xb3b5c9533424c7d38d224a91616eef3ec79344e9b3ab4db0d7068b6629e235db6a523a1d305474a0bbc9338d6e3d87d334e32056728e5324e26a1)
(k 0x5b96cd12bc253215698e629069344cdb284569926b9a25d99e45871a34cf3c420a8d33e7f0f22d6e244bf345422343c51d279aa68cfca1046b5436489cc51e0acf22d829b)))))),
(b 117
(b 115
(k 0x25e85575217fc753f4cd0d49c4de628396a4da66a5c4c2f425a83d74b69f22d0a4d94627c7f93993171464e97a05b4ed854b2aca326d6a2044a922429030726d3f15)
(k 0x2bf3f26c3ca2a9b8feab45cc71468ba42a58f288879254d78aad45963a42a7a94a66938a327e1a2752d555492dc2f68aff07f5e96a2189f51cde2e10ab51e417d463b93e39cdc51d2e26dd))
(b 162
(b 121
(k 0x2ae1e7f254ad23ccf31c4c61e88a2a9ea4292a96b5)
(b 103
(k 0x11d2550f4968a12a9d8ad842562e9693b3121c5ba5a979762dd2f4cd3b111258b94299a924a85bcf5258e9534cd474752587b741bf1d9ba8609d56d54df97a4a9e8a9cbd255345b97b554f62f21)
(b 115
(k 0x4ea544bd2a56a9aa19bb1d4950f0256c2855a842c1d21604b72753e5ec5c4ad6a2432b4f97a5593715)
(k 0x1152f4912bc257154a96e8895e56a1e9d4ccbb08baf54257a1e25b1d4acfb4cd294f54b4952143d6edd))))
(b 132
(k 0x8734ab4bb4951507f95a6e86aac35e263f93a4a95a5dafc9327cb7)
(b 167
(b 115
(k 0x4b5250c798a4b1314b4da7f2f24c63926a5a2a5052524cc742cac2b5263ea4226297455214e8fe089a8bcd492dcdf35d254288e92f61455415a55d4fc4fdf69bc849ba628ed452b17)
(k 0x12a855a9269d1fcbd0ea4292aaf1ae484ad45c7512156a629d6395e6797a0febd31c49ab4a4c552aa9))
(k 0x54e4add4c5512fccf4bd1d1454b95213f4bcc57e679bb1304eafe8a326a216f3d6ec5c33cea4292b15042c958d24d4b554a923d1d6e8fa9895a6ba2b2d)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x4000000400040100100000000000000040000000000000000, 0x40000000000000000000000404040404044c0004000044000404000000000000000000) ∧
ClosedState 279 (0x200004c0100100000000000000000000000000000000, 0x40000000000000000000000000006000000c0000200000000000000000000000000000)) ∧
(ClosedState 279 (0x4400040100100000000400000000000000000000000, 0x40000000000000000000000000000404044c0004000044000404000000000000000000) ∧
ClosedState 279 (0x400440100100000000004000000000000000000000, 0x40000000000000000000000000000400040c0004014004000404000000000000000000))) ∧
((ClosedState 279 (0x400040100100000000400000000000000000000000, 0x40000000000000000000040404040404040c0004004004004404000000000000000000) ∧
ClosedState 279 (0x400440100100000000400000004000000000000000, 0x40000000040000000000000000000400040c0004004004004404000000000000000000)) ∧
(ClosedState 279 (0x440120900000000000000000000000000000000, 0x4000000000000000000000000000e020800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x4000000400040100100000040000000040000000000000000, 0x40000000000000000000000404040404040c0004400004000404000000000000000000)))) ∧
(((ClosedState 279 (0x40000400040100100000000000000000000000000000000, 0x40000000000000000000000004040404040c0004000004000404040004000000000000) ∧
ClosedState 279 (0x20000440100900000000000000000000000000000000, 0x40000000000000000000000000006222800e0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x400040100100000000004000000000000000000000, 0x40000000000000000000040404040404040c0004004004000404000000000000000000) ∧
ClosedState 279 (0x20440100900002000000000000000000000000000, 0x40000000000000000000000000006020800e0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x200440100902000000000000000000000000000000, 0x40000000000000000000000000004020800c0080000000000000000000000000000000) ∧
ClosedState 279 (0x40000400040100100004000000000040000000000000000, 0x40000000000000000000000004040404040c0004000004000404000000000000000000)) ∧
(ClosedState 279 (0x80004c0100100000000000000000000000000000000, 0x4000000000000000000000000022e200000c0000200000000000000000000000000000) ∧
(ClosedState 279 (0x8004c0100100000000000000000000000000000000, 0x40000000000000000000000000226200000c0000200000000000000000000000000000) ∧
ClosedState 279 (0x20440100908000000000000000000000000000000, 0x40000000000000000000000000006020800e0000002000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 118
(b 112
(b 99
(b 179
(k 0xab14ced45cbb3bd273753f082ad5aaaf81a0ba4496639abe238c8a77f22c6a9827896685a0a0fa972ac5322dbb67)
(b 197
(k 0x1f43bbc5051d4b32ac731ac37532788ee35a0a8595637063329768b0913ba4e53)
(k 0x3c505464ab22c1de993c48b96a221e2dd3bcb322cc9314e514e32691ca6f9aa8286fbc4d539632af048c65e282916e9)))
(b 94
(b 132
(k 0x1eac90cc789c66498a6907d6295b1d085b7d2a64abce9)
(b 105
(k 0x6992a16993d4ab3a4af41457818cd299474b50e31e496af3a4b311dfc8b141345f60fafb4050f6a87d6f916216c9415d367048b8cc66f9d2558966b)
(k 0x10f5fc2657606719599162ceaf3455f52d2adf)))
(b 104
(k 0x122579c67d9baad14cf12648b10f475e21e28922dd2c1)
(b 109
(k 0xad059e5ab72247aa1678b04db4c90b2b567464531c4e536c892dd223e83c606db3e5411ad2a7b0f623837e17036da2e1f976298d68b)
(b 119
(k 0x2aeb737d32489ecaf3941ee1e4cacea39be8e8e6950c9394ef5b9bea3)
(k 0x3c47b38c1b22606a2ca30d5529be4a9a2474993a4d1295822bca52d49928dc6fb0fa608731e4fb3d4532dd327294a409160f6f5244a33a44896e35a2d5a07da45c6790e32db7c2ff3f51b552aef))))))
(b 132
(b 94
(b 101
(k 0x1f5bafb4141f6716998e569325f8fae3071aa8a0c5d2f3ea4a8792235abef1089c2d214450f3ea0ae9)
(b 109
(k 0x22e859d43c62e85a0a929a620dbe4d1d2929f2829c66c95e23a57c2dbf5d1f66f93f31d0b45de331)
(k 0x1c71d5aa16bf095325e285898bd5171c49537d0521437d064aa4a98c2dc6af0dd3e4df3ea0a318f571916ad)))
(b 100
(b 144
(k 0x74ce541415251f692b8cc910f5b9bebb05d94a46be57e82852be48d78a5a3c992d5)
(k 0x5dc1424b7f97a2ee344c7b037719328ea0a78a6245a0c1c66ac5cbb22df67a860bc4e322cf53a6168d0bf7c9927892a8595ac5))
(b 88
(k 0x7daec6c9768e9e23ec514c902b33d4e90f26ea5290a328ea622edd68287daed2559848acc7985abc3d626859662cd0b74a628eab46c871a64c13648d7d95e82a161dcb31948d42de23acb342dd2a5)
(b 84
(k 0x11a43d0b6ea82908fa4299256a45312ec7195e859e298837e724d1a4812ed666a95a95022699be5d9d66aa1e568bb324e32b66a0b6e32b4bb375312886ec5cbb354f13e4fa99)
(k 0x414537d9e4264b6eb40d0b182429125683062f7f0cd31469cc6b)))))
(b 72
(b 88
(k 0x51cb3234e31c6469f2a39d25dab40eba5825827ca9463036cdad621664cfcf918e96af)
(b 104
(b 137
(k 0xf52197e78cbd472ceed21e7aa4a9692d7d8c73b54778a17871ca7aa2a929f62d872cbde25f8f176a175f)
(k 0xf13443ea32e525412284abf2d42dca7333c23b2d749ea829f667a165f9673ac87a23474bde2c123a969668599e758305ea859a3474bd257897ef9))
(b 94
(b 137
(k 0x254b5224d931cc9344a53544aa8e44b36af2fc429aa218f25f922ad)
(k 0x8da394ad32163a96adf1be5fab420aa547475509a24a91a5d874a3a5d88a689f474c155ad51ca10b72e1e0a6f84ab94a5324d1788df1c4832850b25566af))
(k 0x35460a0a3e966a13e4e30f137d6651c42d1ad53ece95688ead5421e2e52cce30a12568f0b0a11990c4a95acf3855e83))))
(b 202
(b 52
(b 137
(k 0x15ac716ceb0f284a4a46a16a31cc5196e4c91a264815797e1f67d4c55a830fb639ca4a9d65f878a548d2248144d82122f556aac16a95418e25f8fab3872b7cf556884a8eab2fd8e97)
(k 0xd32dca32b4a395645a3a1472575a2437e167d9ea639f2728a3c650b3e63a15645c65315252523284a5de21431931c4663a7cb95d6af1327596a1caeb1f50b519e2a392a1eaab51c093ac4b44d16c1))
(b 107
(k 0x1e2e56992ab396e7337ceb22c38d2e568eb37daa3ac0572a0cc7)
(k 0x394b507316d2a5ba0c8505facd5a4a88eb94df44a5ca522c5295a3986fa64b52b4b72fd06758225ead3294ad2fc97b7d1d4b83d512d32b4d92fd56e30fa2d9066f83097e809f4df569d64a96ed5)))
(b 84
(k 0x2acb72b45d9ca9688cd1ceb7c9ba3cabc569321b856932112d68e1320da54a1235d6d501b579328591a5a8965585bbbcaf2ad0b728df2b54742e26e3)
(k 0x1825b244732848d078b94ad57857b95c62849960aacd50d51f55a08d1d5782ac6e2351d13494df71a5c3046e3b9123c9090ddc68e869092dac227d1dc30422791d5d6a3))))))
(b 94
(b 132
(b 109
(b 169
(k 0x62c74bf454cd0afa6abe719a2fb2929e8af92a0a8ea32f113fa4851afd05aaa26e90835787e45a2262a3a498f7334bf4751a584e949d570f75fa5a9ec44d2df)
(b 151
(k 0x2aa7bc4471a9294bec4b47d556230534c4451d6391d8b9f26aad7312228bafeaaa6269ad71937c4a99a44889336aa149a5a3b973e56b5a55b9885b3dccd1354b22da60d29b2545b1d48324dbf25)
(k 0x7d354d90c53ea624992257a426f921474d34c52568a0a669ae6ca52fb15537dbae938c4b5be6aa3a6c898c5d25344d337d7ef9)))
(b 115
(b 137
(k 0x89c3cd742cdf21443c8ab5a2721113aaa322c2f550493879be9107d8b8ee87926a3)
(b 151
(k 0x45d4b0b4448e898c5d1a8899268a5ef9)
(k 0x1317ab5c8b3a4dd42c7a9f6749be1f6794d4c535456ba4d137cfb39051d552134d317a94a68827f4944d4b0b749becd0a37a92a909ba688554fad7354ad22df31d)))
(b 112
(k 0x2aaf53ecc5344e935ce337c8924421682abc6964b351d10b64838d5edf28c8b1ad2af11317aa1671a226286aa64c53368225a78c5da21416ea663a7d)
(b 121
(k 0x19af504965ecd719f249d0b31de2488371554692a90b34f9245eaab087c2d251a485719050f285b348b7a9aa4950b355e2af)
(k 0x20acd14a4ca3a6886d2458a749be57b74858418fb0b3e48d0fa82b74895a98a4a98e23af5234e92bcc518a8ea43052555a68b548b)))))
(b 112
(b 125
(b 72
(k 0x11347294372cc6322c9903b4629938cb3114221b82268e48a64c645ab4122991d4633965a2ce992ad5f04461e069f9a40dece6322e82cd)
(b 216
(k 0x9123a8791223a936a916489d2ad3c41f67da09e28ba16a59c6cd0956aa1671a322b4892cce376976df)
(k 0xfad70c680a3a719f687857c3ce955ab455e82a59c6cd15a66896ab61e126ad1666b95a3199a789c623255bf7f)))
(b 104
(k 0x74d1c265ba8e97e7184cb956757885a648b74ab42ce7782889599c6176911a501314fa45b5c728ea598fa56ace3dd67719ea5d8cb8dd4b44d213b41b49d5707d768c93c4e9119276722e82cd)
(b 83
(k 0x44966590e34aa3adf43ce91f4192af1f5aa74b348ca26719eebb8b3c64e38e9d238c42dc678abc71c74ef3a696a1)
(b 69
(b 174
(k 0x203671c6498a15d97e6f8d54cc746e9425f856c74ef255aa0bfb2b350f454df7180dd9ca122cbfa09a4285ca669be1422310c9337dc6af)
(k 0xaf6f9ae4499a7488c12eaef7141669c64492a6b9d2465bf67))
(b 107
(k 0x87b95050c9509eee359cdf)
(k 0x669f5013d4bf33c910bb668e53be321eb5f43cbb37dc61ac23244cd080cfddf6733c8ba09a44e547cba2ebb85988cd72ece3bf97f12d5f7b8e32d4d712631896bb2ccc5266cf1d))))))
(b 92
(b 125
(k 0x38d42bf066c24893e5c26a9e2af2ac09962b85f26e9051f4996a9c666ab43ec7d2455a0a58ca4afb4150138d427899ab30a56aa02a39e2c7)
(b 107
(k 0x50b8cd52fca53e5052cce50bf71a0a7c9ba4c916ad0ce0e667484b30c4bb205aa82a0255916679e2cd)
(b 104
(k 0x2ccc7394f934ccd046b34c75f9c278966e3)
(k 0x25a5dab4e33343e94a77afc356fe6531c10f71a327cafcc556942732043d445899131f46552e3a6c866a051a284451a48d195210fa50a063237ca1719f2b3))))
(b 72
(b 104
(k 0xc933ccd2ec19a8d64a5e68a3a578863d57e5d844acccd76b8c7a9a25d9011cd7e4a83eb5d9ef9)
(b 125
(k 0x6978844afcf137df2809d25099ab331cc913210b38866755991a2b5764a8c65fb5419ab37da1e82a02509be649ca67892acde219ead39495285aaaf)
(b 76
(k 0x2fc31c665ab8ce9334a514a224a51d49959abe1331d2cca50ad1eba4bf38caf8da8d5ab5435dea6799a509ca0e35696682ad49511a71b35aaaf)
(k 0xb350afce12b4598b338c693a56a828df5db543953259a0a192a17192aaf))))
(b 202
(b 127
(k 0x2cf7f51c1477f899ee4a9be37d066531c16a7d37ca12da04a3b444c8fa5f95e2c81fa9499205427315e6385995e236691218c231cd5a3a4b331cbf10639ab4d13e92a15ecf2fcb3345be1b)
(b 137
(k 0x41aecad2d4c71bea2afc204f12d8963dd1634ca139acca3033662ab6497e6f844b1c255e25790663b4cd92fcdf5986c5d95e7886fa447d31ca15f9a243)
(k 0x24a7d37cf10fa1795a6facc177476b8366887aa4ab32b4bb699be8910208cd33994625883458f537d1d284e534c8cbc4860b385b7cad39423335670cd6484188d66d30dabcc7)))
(k 0x599cc44d06166e10441b2fcf939abc2cc49204d12d8b339946e30c55595a6897644cdd33cbf3455e789ee1945faac7316ca3345c615f4759cbf28d3d2d4f7204df2edaa43))))))
(b 110
(b 132
(b 100
(k 0xee7da2e1c66935c8d0fb3eaedf288ad617f3eb5ce37a9d2bf42c11b17609c692a1e7a8c18588b8a566f111d7d87cc5d1a10717304e942c15f17bf9f566d5)
(b 112
(k 0x74a5499132b31acd71d2ab)
(b 76
(k 0x122c12160eec138c4d4681b5ea99235aebf0a58595e7da3a4c8f9474ad15a60b35312651a82b542157e2bc8d265aa66894b548ea6511204cd2447d7886aa6ca5524911f5d2b3)
(k 0xb72343c89126506d51ac952ac6a99a4aa16569224c956b3))))
(b 112
(b 104
(k 0x285e33538c132a33e8f21092a3b8d741204888ee3c97e409220cd51d04c17a9a43c5124c99a48a4e3c4e33d4edb3c748c942399460d6b344922e9)
(b 76
(k 0x48dfc6a8f2599c6749ca9933caf2942448a579d2ad35c0dd51e7e358a7134f4f78e90b35ce5374e3579d2a1)
(k 0xca57851194af1a5421dc4ca516c3c94a50a0447479bf96608cdfe7e5fa1713034ca1ba8c6b)))
(b 72
(b 76
(b 127
(k 0x1e23c99ea512952d1da386e40a84a58f22857e2bdc661d0390a644859a50a8a5680ef37214c9c60f51d08c370241b38ebe8d)
(k 0x2bccf060bc532579026b9426cacce93344c9f271956669125787e5294750a2ebf))
(k 0x3e4265824a9d2c920d13354a116655b3c9b13cbf38485))
(b 202
(b 76
(k 0x17e992b4af31c83224f933c1c6995f95a33cd3579361d241a940768d3a4fa2cab456a6daa1b)
(k 0x354610dce31c66a8c25092a5b244759c6432ac2cdaa5f9d69b3048995e0fb3f485aa759f27183cb04892bcd55b8c938c832bc86a3))
(k 0x2dd9e83075304af5b91289a8c81113298e333d0b41ace97876709560e157adcf934c859c255b043053251cf738d42d5398b7214eb2548d224771e4835190c9b)))))
(b 92
(k 0x18a272eb43cab609c6f10c542d0a55871adcab2eccd42d221deb72ed0b2ad16e116e7588b3acd937ccd3c51a4198a5783ad1aa36d88ca84f13e5a2bf)
(b 100
(k 0x759ed2f037384c95590ced2fc3ad663ac2f2cd5e7697e035673ad834b2167c9be74a2e7a87cc5cfb3a4f55f875b24c50fa7ab04b317f469065592a59c2de2db)
(k 0x52c0af78912731c67c9ae609a2669b214778be4e32da026b22c3e516db59866acc911dc7195e1d2c110caf3599c0f9abbc5b6979a2809d28b38592ab3b4bf)))))),
(b 137
(b 99
(b 111
(b 204
(k 0x7b4391ea9244dd3248b123438de47926a3234478ee21b2946d2d48d2b3d932b9)
(k 0x11d24abf4a42972b4eebaa1dec23afb0b33d97319324bb2a6ba2576199aab650979ed0d476ba8ba6616fa8a96f755e4b2315217249c64bd2a6ba99a2f39))
(b 183
(k 0x3dc1ef0d5d96a549568ed2d034cd1749c13381dd59254827d932b5ca3a4cd2b49d235fb6c4cd4b5faa26c8a7c9d4b51d5155d6691bcc25dee6590a548a5bdc975fa4e3985dbdd932f)
(b 156
(k 0x1ba8f4acdb2cca5a365fa765da1a136bb2fccb97a2f1927452d666596a32a3a31ac957c9d1951d5c91b4bd4b4757f31)
(b 93
(k 0x47453de6b32c5191075ca6655b24d90b379a325593abb)
(b 84
(k 0x1568cb24b509395a4e86a466da5e8bafcfb1f64793abb)
(b 75
(k 0x15d3cd194b5554e4398f6a0a2e99a9e2fcab2e4734bcc941e6221cb932c9779d6c4bebaa1a66959411ed2f325654742757e64cce629ca9f6d)
(k 0x163314a47321cfb2525890ef355432c877991eaa95664976296fb41c5e9965d9728bbceb65f)))))))
(b 111
(b 113
(k 0x25e86a4449cb67b9631d)
(b 92
(k 0x11f2b4ed437bd75331434acf37da4b2714d4e5fb1711b439f67ba6666c17ea37e92238a1c8d95a762fe1b4f)
(k 0x2da8e9148d1e4288e28e8bf1dcf7554aa9692b2fc8723477a788eaa2f752d5791c94488a7d352d4e5fa5fa466893229a912fd1b17)))
(b 108
(b 115
(k 0x34926713dc4bcf755a2e6dc6424e4e979068b9414ad034c52f45ca4aba98adaa79273338a4686bcd0b12e558fa32a427ba1a26cf797a2e9194b4ad4f55d1724e99c0d0d48de725)
(k 0x254a9494bb0975d9255493a30c74c94b4172fb4c8ab2656646a5a8e898a3cd14bd2d5351d5493a7107daed177991e6e9964e95291))
(b 114
(k 0x1f6b9156bb3847d91279acc246ab4864a8baa49d032c864a8c90a7ba0e6893a0bf2745d3314f93a2f2548de6bf)
(k 0x2ae4a950e244acc7d464f332c525268c8a7a152b26c38ccde67b87110e7b9528992a16bf)))))
(b 132
(b 121
(b 190
(b 86
(k 0x50a1e79a62939964bd46bf085b34e24a9128ca4a8798f1a4a325542b1106358b20fecd43cfa4d92543d193886cc1d2a28c7f50aac468f2559d6508b6b7)
(k 0xa159d6658a5c7731ca312cab03da847e5998e55887d5ca34f8e72b08db7a5e738bf6581c6ca2bd5d2f32cfe2acb12dc951cd3e9b))
(b 186
(b 169
(k 0xe250bcc8d5b5313d41627f3d946558b7a8d773f48d4388d3d53ecd)
(k 0x334a32dcbf26cab27c4f8e21eeb953ca355cb73da850f07fa5aaea8a4e91a1f25152558fe5f96650b1c29683a1d6e4a94228632928a3d947b4e57724e9f5061ef5))
(b 182
(k 0x142f73cd1943d492322fe1e7992a50d04157497bc94336620d2cd314a9a493650a4b0b)
(b 188
(k 0x525570ab80a9e509eb5b59d3b50d251018c96e50a4a9b06b2ad0a529525b97e16d42f7)
(b 184
(k 0xf556cb731c52ecebdab6a7dd4a0a32a798e879eb5f49459e823990ea78ee8785ce1e5ba3519504957aa4b49)
(k 0xa0cc4c729325087ca525c4915a09a33b27646456cf7a098f3150d294ed0fab88318e13ec75066287a76f7af90fa389dbdc7b1be9f1b))))))
(b 125
(b 120
(k 0x13aab25c9f294b70973996ea9)
(b 111
(k 0x24ca94ccab16c77)
(b 112
(k 0x4ad9a8715c5f1dc8f25c439eea2949346b3c8cf73bab695d0410ebf4a88746cf71495492a46cad9b0b)
(k 0x4baa49327421d0a49a162f84cd0e711dc8920d2e4aafcf727c334ab859260e62fb34894bacc0e2971b926478ee4fab62592a127272555742cdd10b95aa50eb1))))
(b 133
(b 111
(k 0xa7a4d254ed2f24aa795287a3a23b0f99a1c49d8e958eebc9424c89b99a4a9f)
(k 0x979c54254a924cac4929664acf750a5e5193ac33d4ab0999894a46d2732cc34ad428793e4c41a6ca2e9ea94c3d253ed52c7156508559f4a1165389eaa9879272152f284f731df6c5))
(b 109
(b 123
(k 0x1472b85a4e92a8e1f9ee9da5e99956639fc5094a6391acb13b858bdc2e56a1a4a97a66b2a7c26671256ce217234bcbe928aaa150b7b98e97)
(k 0x406827d1238c9268598efb4ad331338598e8ea4e97bcc8eadc20d424aa4a49b649f))
(b 119
(k 0x42d464b8508bebf2e50b5298642d3a142b930c9d4cc4ae8293afd2f4a98ef32a485)
(k 0x14b2b4bc9d39c21e56939e6217492551a1ea38bf53ab931cb72a4d92629594936495295433ed19494b72c4a17e93613342d9aa526d252749331c89264a112b858be429428d255e67bafcc3))))))
(b 142
(b 123
(b 113
(k 0x14912c2c61a92b84c704beb65f7d83ea8c9123c9520686a75333469263d9c23d2a589464ecad17)
(b 153
(k 0x8524e50a1a083489725fbec5264eb142d050f15798a1a95c2c293234ad624fccc59a1f1716a5893ac7)
(b 125
(k 0x8ba7ca4acc8b23d0b314a904ecc6163bab6257475046b59d5da4a8687ae4c7)
(b 109
(k 0x429f50b1254b3d4c728ea1a5e4cd0b45cc79890b48d2f25cc7a4c1c42cc798a929d)
(k 0x5acac9d0a585962549427aa2e97842d053331d17292529525ca544f8f6a1839315250b4ac87bd49f2853345cc74eb2521)))))
(b 99
(b 121
(k 0x505430a0c1e6695a729391a869870f4bcaf99e97a663d83dbf48d4e88bd047b4be0f312ec2bb4b86a662ef5d3f65659d3343e4e3f62e61843ac4ab2545f2eccf97c6486a8e1528797a068b98725)
(k 0x9793b191338c93aa2a62263174be0e86bcd550c33ce6292acd0f059cad86d90aecbd2731d3327449e829aaa32b45d1579b144e55b7dadaaa98e6ca4a8b936bb))
(b 131
k0
(b 120
(k 0x4ec6d6751c1570f30c892747751d92af98a43da25dcacf318a4b9921930f54922529625a9665d97e2fc9c5f9665d9a28795317)
(k 0x42a4a4a926f30fa4aacc9b2a4a50879794a5d8999a49342de6c52664492a7a87123e4a13af52249541e1e256bf41d0d2ed0b43de6c9)))))
(b 122
(b 111
(b 121
(k 0x10f173d4852e47b20d0d24a5aa2e3b90e9909dc3e2e92a669f125a697e879ea48d1943e669b09b9783bae49f26e1a8b97e9990ea1)
(k 0x13353ca50852761a97a668b829f0d74a15335fbcc1cd1649a2e9790a50a4a99849c9533285435264610a43ae4671bcc720c8b9428b1174cdd293a4e9e7aacc18536bb))
(b 123
(b 97
(k 0x43449c7629a1a759623ed252f45c429ea8b9c45fa2e39a8650a1e5897683049c6e8b599524fb1c485669aa5a9da5ef7)
(k 0xaa9f52f518aebb41c5d90a3994142d551348d524bb90a629693345d2f83acc4cd4aa5a465a9765c886d2d17555235985daf65f21d3348c73276ada5a918e299c5d46f3))
(b 99
(b 153
(k 0x274494c28393a8513183accb90e25c8be8a93ac522e52e5e91a1a2671748d0d1eccf4184cafcbb92b24c7)
(k 0x8caccc50f74daecfd294bf02bccd2f64c1c232b128c8b4c6ce325314d90e52d0f4c5ee9d0f72958a52d2f45dba0ef0d28c9f6497ec3))
(k 0xbb09d48a4a3890a7a9d262a0e13abf314a52ede6bd08b966f32158a489524e81131952922a4a74fb495ba1333893aa5a24c54bd072a4f564ac439952599764ca967498a7997ec7))))
(b 112
(b 123
(b 182
(b 113
(k 0x2ac23d6255d24d107f55bdd252549d)
(k 0x3da5cab494b7284276927ba4a5ba3446955859429882751b0b2de9292acc43541428b78b98a2148d2761650bcc2934f1ecb7429ee4aaba348952449d8b95616d95aab470b3a7d2616d1))
(b 167
(k 0x29e8d9427bd0d0b017cf6a0acd0a5091e0fab37a93e28e952149d2cd5717759d3d3985cac3cce27b93a5b92a9c99317)
(b 197
(b 153
(k 0x56d0d2e62fa9638a8727046ac54f2769220687ad9432b)
(b 125
(k 0x1564f9f44ad224ac2c3150a3b8f255a1a9d12e3b91e4aaec4c4e22aa90c350343d1ba484fcad0d50d174edee8d)
(k 0x2550d59d3b46d174ac08f5dd264e7b8b32ed671de568daac2150b3d5660faab0ae7ba5c1a45f51a3cb15dc84878b3c2cf5a4afe8badaad9762ec777b91723c971dce29d)))
(k 0x8d494799fa4ea1e7bc5ca1))))
(b 111
(b 182
(k 0x7ba9e930a7a2e93215496893a6494292a3c51da2095ca4f32cd26d12369e64a4a87)
(k 0x129a7c6c21cb34993e8b9e63b9432b0a4c9d92a2a9692a868da1b190a7cad268b8e2628fa08795d3c2361f17689427aa1b2d))
(b 99
(b 121
(k 0x10d2ac9d03ebdd86678f62fa95494717993a87d040febb1ee4e91a1a2468f30d1b7ba2f19053eae953d9ef07)
(k 0xa09c54a282a54a966f330c731348d3dc9d1867b92e558fe4ea162975b14591a829517de6c5))
(b 108
(b 125
(k 0x2fe821361e3bd2450e468da9695a62f70fa3090e28a0e45d4187a3a954b410f231de9e48e161ef23435274ac9f16f91a4e87a088760d0743c515f687c8d5b4b62e71)
(k 0x2550e4693a52bcc8381350e4ad0429e87a4a2f23435e67bb148c93e838fe2349547a4a4388743c612fde6c9))
(k 0x42c9514f42d1779b14a921412745a788d24d0fa0898bce16ad84acc4f324451e46adc3d2d8bb44f5)))))
(b 167
(b 121
(b 82
(b 99
(k 0xe69f4bc6933c5f31c2aeb195ace4d8be919ecf7)
(k 0x2149579912bf404f51738ba3691c3c364bf98aaa11254cad178796679b1c5066291a2e879eaa4a168d98e2c4c72ad394c517504afa8eabc2c979eab39582ccfb4910663cc50f10e8b93e52ac666cd))
(k 0xc73cc953d4d94644198e3d4c7559465891e3db349b04aeb2f528a66628f2b7087228d261a845aa6625ef74cc7748d624d96e4c5334bd238b91b45d3326cb11525aa5cb36389f2fccf1ed4289))
(b 125
(b 111
(k 0x850f3a7a363ea7243d4f999398ba4cc7)
(b 123
(k 0x9f384b345cc72a41e69727d7e25cc74cd1742d669c875c2d39549fc419525585b5e98a599d625d8e9d)
(k 0x7d4b4c71c54d42d3940425d62598a492a30ac4935f92263bcc4a89d24d391dd6261895a75394cd8f0f)))
(b 109
(b 123
(k 0x266a8bcd4931cf514b95a662972b4ce169184bd3d0b31de62aea5caca7cbc25ef343acf33a49fc31cfe4f88ba924d284c78a87acbd414cc3898f315252e9d)
(k 0x4bcf3364a12dc244bf31de64a84a4ff3150848eba8ba66932156ee9))
(k 0x2beb6cacf73fa9691b345293a6197a8b962146a52f4752dc5e96e9d6698e28297a8d8a45d2f4ac2c6564aa92a7a14c7042c5dd2932929794b51c9b9998e8aa629d2257ef3))))
(b 177
(b 97
(b 121
(k 0x50471264b7071c698e5d8ab4cc3c63a2e3491a4d9765b9eebf314144e24a91aa598af50f53d91a5598e7b92b26d173dd76a1)
(k 0x50c9d1b4bd177eafc17b0143d1259986113012447d43d8e5a85a9c4bd30cbb5e5292154248d0f4e4274356edd073639ee879e64a91e5b863d5d2f4ccf545d36c5))
(k 0x14a5bc9c7b83e9eeab598bf57d4b79b14296ab2ed234edee314a131e4e8b93352c43d3ea1a965591f274356edd))
(b 171
(k 0x712d4f3334c52fc99a2e6692ad105fcccee5092ac91214baae99a8a43541254d164868d25555956d2564ebb)
(k 0xe91762172b2ecbdb696e5042ed2e5ebdeaacd254282cd41a1af31016490b6693296aca8e9b3310958592259cf70bd43c2cab3148697eb68ba68a2abb5959a4da3a6c96f49)))))))))⟩,
⟨(b 112
(b 66
(b 216
(b 129
(k 0x7d3b4bb4751f37c335565f922409422fcaf334c5204a12a8198c43f06d4138883b351d414c637)
(k 0xd52ed0b0e937d6620b3b554ab7da4e344e11a46322cab8eab48c91638c8b83a84689666aa4212968bc6822970b47531838a0c753b49dc6cd))
(k 0x2b4fa66d5c1bf8352d5b35da33f0fa9f9ae569aca122c2ccadbb956ab9ae4594b41c8b9fbdd27081324dd5092a9095620e652ac8b3751d1255994b8eaae45b455a5042860e40acdaf1f))
(b 108
(k 0x1aa2d9f40fb1f2dace5724c7709a3e88165d3f55c8d13f68a1681a2e7d2d92659d25414ee1b0b36a9425d86a92e2e9390341481b34408aeb364866c8507254711ad221f)
(b 72
(k 0x294414f71c55a41dae819f47719a3e94a8b1c638c99244b316671a4a27ee37b9d2828dc8b56a2e1667bc1d25254dd415422bca5244256c6b36b859bc44e8f23b91ae11567ba068ba448b4fd9a1f)
(b 180
(k 0x3f45ab4f7255073e450d6350bc45693a5da42aa992cd)
(b 156
(k 0x485770f93c47e1e29d484cd2ac6e45d9c7d837c5e3722cab12c38e826a9e2458fecebba07430a1828fa4599b3f)
(k 0x40d3f35d212ac4b59a719e2448fa216f1474df1a264b34e223a4b18c1b09db7dc6668fd2a0d2cd1f4282234e986a18284eb849141cab06c6710c58e4e48a7e3f1f5af67))))))
(b 92
(b 66
(b 109
(k 0x8fb45070d52fe2e9f98a7b9be93a3ead3ac8303c6cf4363d5b3ace6c38b3b564ea588ec64fb38cf90e523c1e7ec7102329be0fad511c55839c65da846a8a5c2d1d5160e75a769391acd)
(k 0x4b51d6a99ead334e328c1a2a12b59e698a538cd13c4cf66abc3ecf96e9e27199a7699e1a2ad37c896aaec0e38eab642508669c675eb4995160e335564083567271a84cd515a2bf))
(b 42
(b 202
(k 0x5267698ad6add9c8e9f6699637f33d4319a2bcb36d58f7596269acf1f1e2699be3e99a5895a718638dd7f59916f7)
(b 196
(k 0x504f968e2c82aaa96dfd4347cf72628fab67bc1c56e0a18705b384158683a86fe6f99a30cb37b854b94c30b3476fed53358f87)
(b 184
(k 0xf905894ad52bdd67cd6cc30eb3e4e2718ad3360a588e33c4524e61ce9ad53358f67)
(b 194
(k 0xf91aa7d9e27199a7c963171a276a324e921719667c873484b3384cd22def67)
(k 0x1f65f883bad1d1cdaa709867ca8b1719a1779f083c3c74c5186839aa7cdfc2339f5fbae2e59962354b31f659a3aa2e7c286fec34863eb78829ee96bec5cd9b4873e394e33e5ef1d17e6abaecf43)))))
(b 50
(b 120
(b 184
(k 0xf1314bf242e333573105194fa729225481948e7330d4ad5)
(k 0xf12ced5334e322c2ff3e52883e7d3b56daf078c6687671e2839f271dfce7170a56e9527295a12dc39cc7d6a80656ae1d4256912731aa7d395673f))
(b 84
(k 0x9d2ccf938c5797e67c845f9670730f4b)
(b 126
(k 0x2fccd38cf147c8eace93a3e7bb0ceb)
(k 0x166cd2bc730a58ca3e7b8a51f4b36a83eacce5839c6a10ea388b3484ab41cfa2cce6ad176448bb2fc8ea2e8391693a3ec338d425586ac7c7ba0a769c3673ad5a77))))
(b 120
(k 0xd53dd4b59c549c60b3689f4a92949d6a987270d1488a961878c64fb131728fb07335673f)
(k 0x186e393a96830d196a8271a967bace1671f3dd3f83b3433cca4e97e598bf20d4b33e0e0f9b3c15255fd1f3ac7768ab4b7a969fa4e1f53a5044d39525689c2b1)))))
(b 202
(b 127
(b 42
(b 144
(k 0x712ecb6258d6cd1cc358b639a8416ce2ad09ab11ec3950b3c4b6524e6358f6c7)
(b 120
(k 0xb359cfb166819ad1d09d348963594a399523da3b3155c3c5666ca3aa10b66c992ab8d6b1)
(k 0x1437f0b3689024a9ee4694a629765b1427b9cc2cce54a9491c5252555a7b832bf4bb2759a509ac7b0ceb58d62588599a789d49d0b34a9e27b8c28e99a81264b6b1)))
(b 72
(k 0xb30e18f99e9fdad5b3dc7359c59892bf59a72a3a4c94275e1c2948d3467e7ba5e75b1c162711d76b63e3ec3ade818cd58deeb3ab630f036393c2655a5081361b68cfd6605b8faded17599a5f)
(b 62
(b 66
(k 0xcd2fcad314c740c7d206638e6b347cbb0bf2ccbbabbaca3)
(b 108
(k 0x58ce27531c2cec66387c122279cb5711bad1d)
(k 0x11ac91f4a1364732fca915a5d9667598e2ecadaccc927e5da638708d59942c73dc3e1c6ad1e2af0fabb04c4e3632251b56cbb2567e39acc579665dbac7e9b)))
(b 66
(k 0x1575dbac8938cc9394c52647d334c70759f49537d1f2d9073453639acc4da428f99e3e8c6838e6ad)
(k 0x232a52f0e6c38598ce752047e258af135252798e9b0e20fb250274fa752d9c55b279024a98eb1)))))
(b 137
(b 42
(k 0x15707dcfc4685dfc599a76740c12569accb6f721698a06494bb5ddbe5dd0350a0c4864a5da066ebac0f769bc531599b2648f1509d66693159ceb2857ec7)
(b 62
(k 0xcd0a14eafd2f2b45b394c325eab9d6bb0a1649c2504bb2857e9b0f7c3a7e819d65f0aabc5422cca15f99ac7)
(k 0x1e264b4ccd28cdf2b44da623e8bebf09b819f675aec3c5662db1c66946569762aeaf4845b28cad4bd06698cd284ad6390cc3)))
(b 157
(b 120
(k 0x58d311f50b3148b474133076b98a1a26b7dacc599eebba5ef1)
(k 0x3dd1f525311f66e9e24a88faccc5475ae274af2ceaba3eb32c5bf0b0b36c8fb588d94aa3a4d81adb2b32651d6b95abb20e6f98a2bcd9314549ae98c1d6611f59c2de21677f4fcc52be3ae5))
(b 107
(b 141
(k 0x325af0722c106c91ae0e106c985a76b3216f11c261c744951f64bad03)
(b 169
(k 0x68beccf324525929299e59ba4c33741cd668e99e459a26e932619ee66b7c4667ef1)
(k 0x3c4fb3346b9928c9be6e9e23ac6b20cd32c50b251318399219ecd2cceb7e88eb0cc937461966f18ca843c5f68e9d6689926e9aebb)))
(b 167
(k 0x7db4485284c93a4eb33cdf3c432602c7163264cd989e2679d6e506baccc95082fdd71f59c8355cf735e16132b3324d73accf7294535d313ad8e9d)
(k 0xcf37d0b2fcc54742557e72986e931c63a8a758bb3ad0b47566f1))))))
(b 72
(b 232
(b 188
(k 0x19ed53a4fd41ce33e42860e6e9f2559bf310f996a2a242bf3860ed725a166c33c4a971a0a6b9766399e5f9ba186c7384b335df231cf11f4bb33458c3e96c15aafb)
(b 196
(b 118
(k 0x1d26f9f678c6485897070a5828fad50df5995e5695256c9ee3)
(k 0x78aed072ce9119a569525d84b706c7414cd2ec6ed518e62d4312db0a3b6718b85cf53aad896c153d474ae9bf1911d6acc4cd688c5b1d6d5551b60c35e3ac58f67dd0c45d6e0eb3))
(b 198
(k 0xb34b507176579c690a0e55c7420e7cace6225b677da420bb71c84b330ce54b49941cab8ebdceb03e63b215f9aa1ab1d344fb5d8d141cf91427c9ca5d9aa6687d66284fb354e34ed8717)
(k 0x1f611d96a0ed1486821aafb3e45854d59c1e6215e5dbae7a61c5d3940c71a0a13b8929632176d538cf9166829d2789f2d11ca27ab6c38b9561ca68b54cd3c424ab36893ae32ae073b))))
(b 196
k0
(b 222
(k 0x18eeb08fc673e8ba36334eb6a9f21da8be7d1b83838d7f0711d8ba0633f173b56f22d66d133c7caacbf4306ab3d5e5d9f21c6fb274d546cf959867df6b32bcab33c2fd8e67be4bb2fcbd63)
(b 188
(k 0x20afb1f682b5d5958c7d8cf495fab1a4259d6319f5582b54166af4c5397da422ccbf6b9e3071b29d9bea48bf41dae82a1e1679f5bc8b2ed6331df6e3)
(b 180
(k 0xbf2bc68a869eb54ab59c58cb3cfa16bbace6bc1d41)
(b 176
(k 0x58c68986186e94ec64f12b6b38e6216cd908a1accbb2c5a261b5490a865997ead896accbf3c5a21f6d30bd86e30a4bad7e5bd666b9313ecd7474f13b6865898707)
(k 0x12140d770e33b838e629d4b44e85f1917ddb6746c20e9dcf896b850322d0746471a32789aa8384ecb507224bb8ebb6cf43)))))))
(b 62
(b 222
(b 66
(k 0x1bebfacc8b3c46b95a17ed731d666fbe4285a21553aafcbb3ece13265eadb8c2cd1f49cea469025db5482a4e45a3e8ba3a789c66899a464f74b53147d1d40c59c5e864947db8d17414dd3e65eaf)
(b 42
(b 188
(k 0x3c50741abcb131cbb18e59be44158a599625d992d5078bed7666992e3)
(b 167
(k 0xbf47cb356cb15bd670cd859627298a23f0b35d66719d7573dcc7)
(k 0x414eb334b30bb40be439562669664a8e663b543ae4e8f97745d57a1875c7d273e4355d27cd5e7a1f327b3a740b38fb555b2d95e45ace22f435898ed1)))
(b 96
(k 0x11f465570cf8f992abc1c64be52f122e30af8ba3eaba5e55c7322ced47e0eb315e5fab618b05aba3e9790345d0b47d1b59976d5)
(b 84
(k 0x405572cc2ccaf2854193a2eabcf4324f95797614248aecc92fdc72f0a9638cd55ceb5798a8f839617574bc7d47d6707)
(k 0x3ea5ed52fcbb2ac6e97e50976718939cd074bd662317e64872976891f4c74bdf2284ad2fca971833cc6d922c758627322e93b255e12aaf10b6496d2f1ec599927d07d6397e578eb569cdaa47)))))
(b 198
(b 144
(k 0x64abcbf1c70733cf14b407d365098e5695ed5)
(b 66
(k 0xab0bb7da3af92845d87db450759b8c1cd665db54599c2bb99e0f997acd059889f9963aaf)
(b 42
(k 0x2b6fe5db54af59c8b334f72327c8a12ccc95799a83)
(b 96
(k 0x11d90afce1314c920e719e27c9f6b308ba7eb3988c52ee3a78992d5083acd053c53a1f283acd053c4c957883acd1d244e13edc620ac52fcbb18e4a8e2829f6b3325aa1f)
(k 0x7b2843f0a1829663e9c64499a3e5076b88c22d5ef71073e41f989c607d6a83f3f3de3ac7071cbdae62865384c95787ccbc9d41d662cc8c9f25d992af0bf6b9528eb8c3e83)))))
(b 196
(k 0x4c496a5e85e5d074f44164e98d9c3e6fe71a0e30dee6684ac1cf938d5523af746d314d878ca52747420b29bfb558f8b050d645fbface4c4fb475076395933d31262b3325375b)
(b 188
(k 0x13165d573dcf931c49e0aaa9553e50598898b8cd531c2fc5d9d7f1675f9766a8bb7b8e33e4f13ed8e38cf92ec7ca6283acd061f282b54cf1c67cb5c719f28399262cc53763)
(b 184
(k 0x4853d62cf90b39689d059b7dcaf92850643ce3494fb3c58f5b0e2554f94c58e4a9ae2fa0a71a2367)
(k 0xb3a0a3a5d99a0a941936b33eccd988a6b55074f5d7170d78385dbad172168bc1cf99e9c6879f757))))))
(b 127
(k 0xd10ca3d81aa92fc55d626386e3d8e631cc92c4bb345d62f15e5f)
(b 157
(k 0x56a0c2bcbb1b97e518bc3255e4c9e25f9165197c2029d3c4d193a868bb1cb1)
(k 0x177573c4b104ecbd0606f2f28c5e20ac9374d13c4be589053aca3244f18cabc55c895f98e789ca68946559622f885afcf12166b93245b255f07)))))))),
(b 132
(b 115
(b 100
(k 0x10b304f53f48d364c92954135c499ea859fb2b3e424e5692942669ae7c83ea4c773e4d7a08b3abf114052550deb27125cd9ae9586bdfcad305ea7c9172f)
(b 88
(b 191
(k 0xe3bbccc3f40cfd0d7aacbc2847d298e22f95aab24c24b6b17e7e5aeae8e9ee81a5e62d5750d0315a50a166bddd6b125b5aee50cbc7e97)
(k 0x17d2ef52849312b555ba7891a1eb014adae1eadd3c4fd364f955926504cd4bcf9344fd2661f9431d3c52e21))
(b 94
(k 0x4cd0321abe3707e9e2110fc23c382c4d23ee1c3f07ea84ad1f70e1f8dc4f17c872f097a0dea6ba164c8c6267354c5c75707d2c4475434cf6e6b35c9b1b8be1fcfd27)
(b 52
(k 0x3c52b11d2999a95c9c2863a668f246a572f4fc3d5423d5254cde20a192d5d2744dc613a46bd4d142d9a14292bc5070cdd2eae81acef542e56ab)
(k 0x1fb8d1d4bc0dcca428d23cac4cd274931e24cccd0fdea8592642aac4951d9f8f197a06a083f50bbbcfd6704697d5e562351d44d2f49c49adeabcad624f)))))
(b 121
(b 100
(k 0x1fb2b50d29141959d6338afa6711465e32741c349b2bfa5694a0e19b4141dea71cfc66a02828334cf7f4ac9d7a9f226715495e32f)
(b 104
(b 64
(k 0x1527d304b7284839b250b8c12b3329a4a12a5bb5e534965e2fbc45052529a662669294de249d2f1e48d7aa16cd1fa85885a55252dc6b17d2f788fd4bd071e45f235eb2b)
(k 0x6929a5ef525c07d1f95cce3490a3ba0a37284eb42d2b10a509e2a4957859f2207430fac1c9d6b52ca4a568287966cbc913e5ea43))
(b 108
(k 0x87b14334f27ca7ed52840dd57c4a72a1a6695a7e0869719d9af527e548ce978d22192a939421a52f2553349d2ef1)
(k 0x4bc839ea1b83e09adca5284ad0fa4d81a6669fc044beaaf53f5071217aa0283a16cd569c697))))
(b 111
(b 127
(k 0xf24f254a52a4a107ec14f93ca6c9d1cc5b)
(b 100
(k 0x1c6f94450535c85294c14bc8e9fa7a90a4e94a97a0af1)
(k 0xe3279a4495c67caad052c43464e9fa4c25761415c660bd43394245ad64d90a2a6f1555394acd140ce310355c7666979fa22c3f6ae9aa3a81ce494c3d2f2b64add)))
(b 117
(b 100
(k 0x85c74f54bc2b71d9ca8699857e8299c455b3f64e4165ef1)
(b 103
(k 0x93474d53d4694bc9fa5e9b35c26cf21da2a29aae6b9ea0ec5355912671ac2cf1d299366b9268b0f54aa2a71a0e7ba26879f6829f28596c73)
(k 0xe24f2142758a448ce3caacdf2649b2b410b6290d293f52249a0a4a9364e942528b6d51cc8b)))
(b 119
(b 103
(k 0x7dac47d2b4a52545084a549789c61e04d8ea5f397d9aedd0eb4a9366b95af90a4bd4933564e89827a4d6b16c3f9f811ac5555ac5b4965f05)
(k 0x41418d2e8ca1652ac49d2849b12e2a9124a9424d84307c851f4611e505026c9d22528fa8293c1f486278c69758b74a3))
(k 0x105219a4a32946f90a4c912788f2414991c4851e4a1474a5255aa6683c52e93354f94a50755c5ae7e95c2d2f28552d1))))))
(b 92
(b 117
(b 200
(b 104
(k 0x8519d524e9665f9ac2fdba44856339525994c7718a7a9c622899b65074acf142cc3c4dfa27b4b5357b2eac9b36a5cad390bf77a827ad6c3b08b10ca63b97e4d877438e8fc5987890d162d99e5f)
(b 124
(k 0xfd14b5997c9d1dc4746711d6654a0a6893a231fa7ca0e789aa89bad41011399af83a4282895294fb2fca16883f6bed5899ac89889bf4695b93aa088eadcbf17d05484ae9b)
(k 0x2b8a911d4a96eb3314ce3f004d52453f43b3c98aa09214ad3d44c5b876bd82689c75664f)))
(b 176
(k 0x9fc6531525073454160d7b49c9ea268ca62a4d4c7196217a0e1f8b645d6c5f)
(b 184
(k 0x4451d3d5432db410ec749e25bbacd5014daa79244861b9525995344c2f33857c7695966b7415212571360c9eb1)
(b 196
(k 0x4b483916bfc644aa0a71ca55f0bbd060e949fa68cac279620efaea174b61efe35ab6af9ef1d)
(k 0x55b852b25a23b394a467a18b67b86e01b9ad9f1350cf741e66a58a6306cf0ae89a8cd51baf71ce575f)))))
(b 111
(b 137
(k 0x28e1d9eebf053a1aa4eb22ecda96afb5e45dd6a308ed0c7e768792fc1a5663293adf3ac9e9b)
(b 177
(k 0x4cced07ea6cef61efe839ee58abf3f0dd20ca60561baccbf58c9c588a645a7f17)
(b 157
(k 0xb30b358c74990dd053dd3f22cada4eafa86eb1be87aaa19eb33e93a7e8b35749b33cf53568747)
(b 167
(k 0xb3afba41be69a39ee8b8fa273177486ad1d178ebbc51d9e33e528b8fa56b441669b2c67eaf9d6a1a5615599b3e8efd)
(k 0x7db4549274f50afc768ea9a5693c143ebbcad07993a7ea58b152859c4d2b26e8efd)))))
(b 108
(b 125
(k 0x16f49d172fc829c24287d5fa5611d2abecdf134f759c64292b356d2b9f9c2b7abf072b69fa9617a5627abe60c3b44cafaa6a493c95939eed5)
(k 0x8eb546520485c1cab3e4dd11d3f6327c859c4c810ecf73c4fd4ad5f83956bf))
(b 115
(b 105
(k 0x11d3e521555194443a6332b0a39ad2e8b0ef8c9eea39474ad3f57e0eb311127488c4d253dd2e1d9020b33549556444694fcfd45d5f0ed40ac292c760ee3)
(k 0x5995c813e438d069d00d289a68c52b494453a495599fb071d2779aaa094a889a29889596707274954952d7e9ba1eeef1f4a53747525495b463241c571a51d274a3345c6a1))
(k 0x464eb414a3294891f49b09d6aab4df06a9f6d13a5075680be9b67a273f34490a0e89885c1ce38ed1cf745dbe1fb4737ce917c0bf7f85a8e9c90688a33070cf3589abf85533cbe829eed114d42b3)))))
(b 72
(b 108
(k 0x2cd052fc53324cd13f3291a29956c14ac3842f9788630f1350d4b1c35f5bca19c259b06a9aceb7a96af9e282cbcd3897d0d4bc3adecbaa682a26c1abf3f1ba56d5)
(b 104
(b 117
(b 124
(k 0x4add3414bd9b0dc3bd5223a71788be5f9f206d2197ca944deb47)
(b 64
(k 0xa12742860e43de234a2ac9224f70c394c468183d63b474ccf94bebea9)
(k 0x1471f64e9d21ea8d0f14ea84693a5929988e84697c3f7aa1699d1d2b5f90cb3078d1dea6e942858a3c2d6b15fcda5eb3a97332855273)))
(k 0x89a84433b457dea78a0e92b8cb32252d464f90a14e844a6aad14321a5699b3519495c67cafccf))
(b 96
(b 117
(k 0x4596633e1c3363767a9615902708cf274a12fc81458fc20eeb9f95297897afc992044fcaea9459c21f)
(k 0x4960e4e9420e30719495275aa44b3ce32b41ae1fa2d3a25ea1274ad6a8a3b3c8b7c8a387dc6bf))
(b 115
(k 0x9fb8cb335c83056c1c224eb344960e4ea2671a840bf0e8b0fd2751d50a2e7aa1615a69255f27693344d1142c44c84d14b4df4d5c63451d4bc2b513134d5ab47)
(k 0x51d053ac7593ad5364cd10b284f1a380631d6aa2e859d2488bead15280b5c4165e4e916a16883f65e6513f4a9f6909db073459ab3)))))
(b 62
(b 117
(b 100
(k 0x1eb7f0c266a8278a1699885ce5332b5d75f26d17)
(b 104
(b 212
(k 0x2a4b60886e3b17ceb0796e9925f9664295213a431e43701354942449cc7e2f8ce53)
(k 0x2f88d6722cf73ac45a86abb66c5a5e1533351c77285de858bebda4e3d4ab822a3ccc6742d278794c1525333d415088b14c9b858763bc3b26ca19984758fb38fd9b60d03154ad0ec9b7a8b74b))
(b 202
(k 0x12b07c56942408a92ccad7a844c9e97accf10dc536ae1c1eb13a3ab6549e24586aaccbf2b43f331ea56952509034bc61067119396bd5b444564ad1d2b0dd6629804aa461284bf205163f)
(k 0x3e67059aa4ce17e59cfc59a0a90a265fd1cad2788c17e672156e19c6d1139f86ac4e8e2693ca1255662b384530509a5662dd07284f151c3f5f87a974530c447285528b))))
(b 127
(b 96
(k 0x11371a56c3afca932419ea18993a759be9e85f194712b47d2560e1d2cf13d3108ced0ec9511983b7e96b3059944a9679c6ab91d3acb3338f92cca1a59eeb7)
(k 0x71992833449d3aca9042cfacd17ea137d0675accc5))
(b 137
(b 111
(k 0x1431f48b2862f8769cbb45b4cc2a4a64897ea11dceb059b7c9e5f8564ccf551d2545cce50859d5d169b14376a4aa3)
(b 115
(k 0xdf2255255a0c1a55a44a6c8b14ca10be6f9ae56898d1d2535cdf28d067b8a6226f535c1967e6bc948942c4fe4adf3b53622c44e228ca4a973b441a8d434b)
(k 0x24a7589a9f5314cd25106c3a4aa13c4eb26d56c92b4df)))
(b 157
(k 0x2257ead3accf28c5f95651876299d625e62b7c892fd364aacc3d56655a4a9ca0a75abe8b946b7)
(b 167
(b 97
(k 0x7ab34a155b24cf28c15a973b4cf4193629876b303ea0d5a518a6448ee4aa1e1da9b6f89b20cd752d3f50afc5dd4b45cf54d9dab7)
(k 0x14b6bafca92dc28d9a5bb24eb2b420d2e6f9ea17f5188c3b0469b14e9675a2e0ac8319c1312c7b33c532af0eb3))
(k 0x1d2c937cd13c422d5abf22ea5946b7))))))
(b 52
(b 202
(b 108
(k 0x2ad7e64946c1494a1)
(b 117
(k 0x5f84664d1c65e8e3b4cc388be5b8a3c750357d577a85f215331f2f5b3a16a494ca3)
(k 0x17ea32743b14cd13e4cf314b70ad314c920cb7838537c841dda508b2ad14cc90be418988ec8376942cd4943e942519ba29a6692addc6ab)))
(b 108
(k 0x324d10ab5f9227a946c1284255021821f4acc94be0e6e9fa23a915b83889e971e51d254a101f3bcada2d5)
(b 104
(k 0xa16495a4496f0716ef90be509924a9a23d50b2859a7d81dbb4a3375335bb8c28c464bc5b4cca31d8a10fc852dd0517d0b0f542a16c91411fa1699afca6c1)
(k 0x9d2fc649128c899addc675866a0e5bbad827ca8c53))))
(b 202
(b 108
(k 0x15b0497999a4a11664c9a25b9424a97e5480ad6eb32a51d264f720c4766629a5ecda54ce25f7f4bb54a3)
(k 0x2b592a3952708e6830e9bfa567c8769067d08ca14e9074755f40d3f42c837197f0ed3360a8c53))
(k 0x152a132471b0697a26831ccc50bf2cced2b43b4769d42ceb8392b25699add433ad0b7182f88c733d43b0ad274791da1e399dd827ca8c2dd0799854a163bccc54946f560942b1)))))))⟩⟩,
⟨⟨(b 218
(b 50
(b 107
(b 144
(b 185
(k 0x186fb2ecdd38c95354cd10b4a9f66ab3cd71c6219b6c9)
(k 0x619771919e649871f2829f86da6ccf30ebeabc942569272a26969ae66a2a33cd12ce3f0722a9e9aea4a621ab0b2ece3324d755e4a374c912abf4fcd11159fb0d570952fd024990a41b563335))
(b 180
(k 0x6b9574744ccf9c24850b3e4d13759ea733e89a1645acc4da16508fd2edf645912f1)
(b 189
(k 0x6dbc426cdb92cbccf44c3d4fd53a5f0919ecbace4da1220ed76a4959084d5c6fd404f5899e347)
(k 0x205131138495683a5297d54c336c3d65f4324a849f651c8b2ce3271919425254b56789a5ea1119a3a5e78a4a8499a28f3f8588b899c6df))))
(b 102
(b 113
(k 0x4dcd5031d68fa4289d04329865084d9a52125502fd1572f03c52ad5408c25099ad1)
(b 119
(k 0xfa8faac752844911f67a2647d86692044a502619b6156dd8fba41799adc63294885c0d078f9e2d1)
(k 0x8fa9475194db40cc72accd3843a4816e83ea451f2848b688c66c875ba4e3364e507d25b546a8c68f98e6c9721586645a854ac3069458961b65c8c44b194ea1d68b40a2647d2623e712047d4bd56b3)))
(b 112
(k 0xb359cad254db224e316611aff473355740c1baab449166f9421f79f40de31f)
(b 132
(k 0x3141d6d51f57e649c66c98aa531cd737ccd22497a3e66ab48583adaa78b465217eeb7e99a4c65eb3)
(b 92
(k 0x68c4e6aa120c891a2bb314c72ac22622afce9a3a3e68ab41433f6899a639d2b3)
(b 137
(k 0x18e0daccc317e61863b0c8322c5e97a944312f3290221aec98ace75936639a2ab)
(k 0xb331cbb2b4599e2759fa6898a1a2bf2b43ac81398d23c5564193645ace0e89073669865697620d7f5998e1ccb31a4bb7583e994c52044a99a569fa6fa94569064daec36d5)))))))
(b 26
(b 144
(b 107
(b 185
(k 0x106c3104d7344711cac928cd5)
(k 0x84a630b28450a172d2ece50f1729aa969425d864a84930dabb106d59ac641ca63619666b9925dc7c44e167d9ba809f2404b31cd5728cb7b0dfa1aebf3e4e53560f25))
(b 113
(k 0x92be50b38d13404fd141619b26897e419fb19)
(k 0x14ed5285073a4df36cc9224326164498eab24ccd28c24adb5298e50822933356a87d3f5072ac8d28d26bf0fa449560d2fd6d94e35419b0b2d8d2db29d1a224732fd26b3)))
(b 102
(b 180
(k 0x314c649e7d030d21f624a4232a14ab1e55e61b3c31956749322248568ae45c9b278a06bb)
(b 174
(k 0xd12bc235fcc52ecb3384c314285a066aa5b67374679c259c24db)
(k 0x67ebd49554c7057b3cd1bf956819293bd0bb3c64db28a67c94779a267c2433cd69f98631e5eb7aae81867c6503456ce1f5b63c57733e1331)))
(b 200
(b 174
(k 0xfa59afcc33242ce6294a32af1215f9c2599866fb8c5092a67a3e358fa448cf4253159d1f1ad5a20d66d51564c9be669fa71966b9)
(k 0x19acf0d79ea164a9721aac7254bf33e632115e6a8ef42d865b477b1cd72557e12a6ba45723ecc550496bbd0b5999f190a1779f2729e26b85ca559f1f))
(b 228
(k 0x25a993c4cd2841b2ed19059bee5e68b8c518e610339b7cd30dabc678e668a5259a3e9324a8f9a23ea6a81ae44967edb)
(b 32
(k 0x6aab4b92663e97ce4892bc40db66998ef10af81a5ee30db97a2644d5e5cb342ae3e40db68498e49906398709731f57db542626b3)
(k 0x1073342660e4e4f12bda266897ed5566b0ab2cc998fae47338c0b355c95126aa260d6b32bcb942a16399133550b3e98edb))))))
(b 104
(b 180
(k 0xe9224932fccf36caf3c4599725799e49a2c5d97eeb062bd59e5d96670972a7)
(k 0x78c666a77a4274a5b091730341d2907ccf642988d93a5013c4bf8cd1c31df2539f683a126d8dd3e4cd3c4fb0f93c6625fb8e4b2f))
(b 107
(b 144
(k 0x9ea633512625473344bb55e6aa08bf83c6442d022cd5f4fdfa74a82354b383aaf2536d030f1669ba6a992aa9af290bfab96645976a099e6aa071f)
(k 0x38cc54a5154851f0f14fc6e97aee12625acd4eab917310b39f97e4bde2fb26a92c2c284cdbfa6245aaa8f90b3ed210fb259e2d15154ecf11f78a326d99a71a4303))
(b 125
(b 92
(k 0x3ed665c99e7597f192feafc95210ad9a97e96c242856653976569731f)
(k 0x639b66f93650acc52ae41c54a4686fae51f40942a705d85ed5758bb42d2f1d71f425215392c5f9766aa3e759421aabb314912854e63))
(b 132
(k 0x1d72594accfb314bf11675c7d2f)
(b 83
(k 0x9b74afc9306aa3436499d297acc430d54a976599c69098ea714229ca1254e37ea06b9)
(k 0x50d1f3ac142c95297efd1724cba52f2421aa5ca95fa24dd25fa5e2fd1a65049bac4518c992352f38d7e0368d4bce324d6673))))))))
(b 230
(b 180
(k 0x15aa3b3cf140c2855eeb1725597e9facc2b4f5a3a0e789d693)
(b 144
(k 0xd551d1541cf9284ab2bc20f47599465599218664cd54141d3d578af41ce93bcfd505015fc6450880a7e68e8c93578d1424f92ec2338dfa1faaf3e4e5334e38398f25)
(b 189
(b 200
(k 0x10738cfb32471966d53147ebc42bdee5f966394f533eb64a87e91555404e566873b34bf63c843155a4599a559be719e2284df41da3315662eae333cbb37d7f11)
(k 0x197bbc942cdb5bba222ad35284f52bd4171c2557282839ea5d95e459e26385fd55f2166bb30cc9334af2fcab71cbd03))
(b 135
(k 0x49dfd193bd593ed2d17f85967090bb314b38ca226b99e84a174717692cbd03)
(b 99
(k 0x12d0bfdde7284977315013a4f13ee8f194bc3f5f63f4cf85ab325)
(b 207
(k 0x51cb326c6b1f4fb0cf90a5e7da4acd10b8492f929f6ad40c16690bbe5e92a168ca06c7)
(k 0x224d53a6434740c8b4bc424d590a0e55972cd4947caee55ab2859ca8c9720cd77c25250e397bed0156a067d)))))))
(b 50
(b 113
(b 188
(k 0x2aa71d0d3139c3ed317cc951547ccf)
(b 180
(k 0x6ad1c44daaafa4afd40d590fb779b278d0467a26329a251c956aa625c870a9c892e5571d)
(k 0x1df4740c05fd14d5a3c65fa81a2a3f62268cc4f542c50e824c4ef3d41f5fa75bec7eb7d11a3c8426dfb2509b6a9ce5cabe232a119e75936b38fb3d37c5fa027c9ab31a3a4b1d)))
(b 87
(b 188
(k 0x494ef474cd3ec92a84af1165794e6e9e229d1d3e4f5599c73137d1f)
(b 180
(k 0x29cc90a6b848b96aa26e9ceb33c4969aa7e9ea92a82b9)
(k 0x444eb2aea3a3a899be75c85030b381a3a23aeba1a9a88874c64fd4f511a3cb4bbaae759eea6a3a404ef3d4fd505750b3729ab1d14e62c468f31057d5e55986fd75afeb79ef25)))
(b 61
(b 107
(k 0x75cb4509ea226e53ee8290c7c8e9ea85aae3d4e58f9ef31075c1eae28b1d5954157e3f251564da3f2f)
(b 104
(k 0x8eab525334c72542b4956c8a72e59a62cc45c8a0b154e499cb1f1926697eeb0db6297e7198e669927d)
(k 0xa131b14bf33420542b931ce33245f9f67498a1d34749a3aad1252d9721256d96c8b29d023991347ca149acc3361611f81bed31262cda0a5e4b531464611d431a9c93509be2632f47c932e64aa5)))
(b 217
(b 107
(k 0x1193d51d989d7471d689c9478a3a859fa7a916678d751cb33c4eba0c7c98942a08d7929c72f)
(b 104
(k 0x6692a729e429e3e7588b5995a71186629b6669927d)
(b 101
(k 0x4851337d0b45419a69839a3310f15c9667e9bf1f2be8fa23250c3336632f)
(k 0x18e3e911b47d53b14cd3249309cb14fa8e92690a5e131649d59a459c6ad22649839142dd3147137c7dbc48fc2cea4a916b3))))
(b 243
(b 188
(k 0x292e733cbf36cab2bd1f494e3)
(b 179
(k 0x204ab2e4a130c5cab4c711989a3ea49ae71a16b3)
(k 0x59d7d4355d214c466a862bdd698d0453873c4d66719565c95b031078ca16719d257a5a39cdf29cb92bd3190d1c539035ca9a355473d507598649ca59a170757856b141d592b32e6831f)))
(b 188
(k 0x55a83312855536d1f)
(b 180
(k 0x77a9cd132472a167aabd1d0b9b2ab283913a0a62a3a3ab3)
(k 0x1410b3ac9394c6829ec0d252bc585d688a4a8ed7c8983bef2b69bf398caaa0b36fce511585135563a2fcb331493204a52ac90abcc70ab71c766347))))))))
(b 120
(k 0x15751ca74b44c60e53a07192ec7ac941cd665f9763ea071d2868899a5098a8a81f63b77928719165d94f772acf9989f72f)
(b 92
(k 0x2fd413d4eb3f51d059a867a6f95a72a5a29caf14eb32b511506321fb13474f542cf1444f7988af2cce72e4bf0f798aaa809f6ad90d1c475ba29cad2fcbb284e56796615a7d395731f)
(b 232
(b 113
(k 0x7dd1d194943d68e88cc5153ac2626fa6c6b504eba3c742ab1d7ca6273a2b2f)
(b 87
(k 0xa0a272123a88a2681cb423af5a1a932f072ab5865f98a648abb952f21566475aa89cc441936af9ee8983f55e89d7dd725)
(b 61
(k 0x314254cd5798a4da14ab2cc476868991d44dbe2fcc5334b92be62f5059b8e8e5c8abcc51d4855ee51ce5994e12afd4650b3255ea1)
(k 0xcd2fca72cd033ac9b166619ca689366497e811ee41936c508988c6b26dea254c52b4b372aac24303b0a9a8aa8692a5eaf))))
(b 36
(b 113
(k 0x445131134f4eb909426faaa1f4e72cd5798d1d5f1be7ea825f9b267844be4e72e4d58e9e27ac7ca324a5599f2f)
(b 107
(k 0x2427eb551d2625095a8ca3b4135d2f12f8ea42a1878b3e3ef52cea699a8ea06bbabebfaaf0b0b98fa5ebbc94192cd89a3292a3ee5)
(k 0xd128485324a330c35ce35091a3eafc8faae399020ab389d4815c97e1432f51acc475861eb2f4651f42ce5354ea9285cba48ea3ef5364cd38d56ad)))
(k 0x85a2688cc53d57d574952f)))))))),
(b 230
(b 66
(b 176
(k 0xe33598e49916ad334a304b6a9c64891a2fd877c850b4526b313166922759f2b3942af097bd4fb71a32759aa669e2bb0fa284bb254adb38d6b9)
(b 120
(k 0xc559b6cbf284bb24d4b41c335b65f9253e52724d665dcfc3e642969ab47)
(b 92
(k 0x127142569ee929773f3ac599762fd215697347)
(b 232
(k 0x26303111a4abe59e82a6c9d5729a30cad192af314cd2ee4b3f0f5909c6579be879425d9aa89a4f470ea568bf3255e7c98a558829c6ad33471acc4c696af7a871c1cbf50889bd4f13e5772f)
(k 0xe34452d19a598fa5d95b3f465572275f49c2bd9a7a9763e9aa0e37b8dd475fd5aaa838d7e752ed434b27e6a9ea85956abb6c19b21b3942939b66faaa789ee81aeebfabeaba96b9)))))
(b 18
(b 120
(k 0x92a26d5445073e5570a9969926aa4e78d1c64a4aa3a234b0abb39165f9428989ac14cd2fcf119283ace7edb)
(b 96
(k 0x1772126a968bf314bb92cfc38e4a6da0a768bb454a13c4d5071d2f2e78c970f2f0715797717)
(b 132
(k 0xa17197e5991678882c45133e92b270bf548e3324c52fd5a1079288d4d59cfc17ed9569666a9220b6cd22d427892a166a12acfb2f)
(b 72
(k 0x2fd1696e1d4b071b0f0e09d57e1d9a45cbc24542669923d919495170e392e1d5f56cfcb91aa6495255848a84ab5f885e1ced57848b34954148b17e239f57347)
(k 0x45c5b15a731ec1541a758f67b82dbad87649721525b2e4d2034b910c7b3e8e647)))))
(b 42
(b 210
(b 81
(k 0x2b42b4ea49942bf344c91259fa8e96a4e6d93f51d26b331492a328ba427caec1ae8e93a2eb9)
(k 0xc736cf72bcad1ac932e4eb0a9639667599a45d5e4998a7327e8b856b1cbf37cf92ed16828c72edd6d913f49dd62da2ec9))
(k 0x22d5715a6697641d8f3f1d74b17fab866bacdb9fb254715797875194d1334c92ee7e5ca961eead2ccbb2e4354d65cc4d67a39f496ace86a2e93a277b))
(b 96
(k 0x27f07485131766fa0a629e245cbc90a0e89a5f47057cfc6e45b6c4feb63558f4b)
(b 72
(k 0xc71bcfc63d1d174bc31e7e9783a9f68e49916ad14766ab66f9b66b916af12fc3a9641d5b36c89a5e928dc8b9fabe554cd4b50531d3137e8eb3)
(k 0x324372cccd1c47d1925d9523883db248b56875354db0ea11aa47b2ec933eb1c5f91638e9657adebfa268b926af8932fcbb176ad0c966abe8e83))))))
(b 170
(b 202
(b 144
(k 0x20eb9c651520e5dc94c7)
(b 120
(k 0xb327e59be4287299f9525dbc4cd)
(b 228
(k 0xaf509766324c7d12c7328c839767ca1681a0c7198a649ae1f6e35d9f29b)
(b 88
(k 0xbb5694249bdc7b9ac6687baecbfc3a0c3c5769b)
(k 0x13f11d9c5f9769b35d250bb56956929aa6f8718e6f7509261a2cd2ccd735817650cbf0ee340cb305da850b719f35741850b8cb317ed5078cbd3f71aed3637)))))
(b 198
(b 232
(b 144
(k 0x1074a4bb)
(b 88
(k 0x176aba0c285b25d9ee2f26c2fdc6839727c9a25f)
(b 228
(k 0x4fe0b1d04998f1d9fc651120c26d8e418be7bca5210e35d8be2d9072f)
(k 0x96b5cc7071c95414a4be63bdc831f28c9c7571059f9ae9298fab07d639ee7199a76a5e1e2e31ed193e4934189320c9b1f4f11415c9c6cd31c38def1d1c67c9ab051728c9aa71aecbfb7))))
(k 0xc73dc25aedb3ade719167586a98f294d45460f25abdccab8d6b9))
(b 210
(k 0x1aaeb30e6ab1d252fe23296dfd554c5054770e66cfc3a6327899a242fd718fb7c871a84ad2bcd715198a5a9f926b33c4c983c5cb9)
(k 0x20e719f32f18e11994dfcc7414cd4c70e35cfd272e422d72abdeceb26aaaa527c86abac7cb1c839395773))))
(b 210
k0
(b 254
(b 198
(b 66
(b 92
(k 0x232a131cad22ceb05fc855a5098f47)
(b 112
(k 0xaaa0ea135d212b4d1)
(b 232
(k 0xb3324d11665d95668be45f956083aaa2a4dcbd76e308361976d5092b8d76839aaa3a3aaf9ea25b2f709a2af)
(k 0x38cd13e52d5d5594f45f892ace7e78a5a51aaf071c657a2d2710798a4e969db4725ea3a3a8c97676d7ceb))))
(b 18
(b 120
(k 0x51c4757e64a4a629aa6cbe5193c451cfa669e2599928ec1c2cd1666992222dd325e2db)
(b 96
(k 0xc52bcd5324bb51c494d55a65e9085dd1df296a32314c983e1c4758a6b9c675916db)
(k 0x7b1a47327ea3916768ad2fc7d20e75b2471a8e88abe6aa3acdc39475c9ac7aafe508f56b82d9426a8bd2a448599aca12b41a5424a91248ddc2d8e645aa64adb)))
(b 258
k0
(b 96
(k 0x4f45f98b072acbb4b4e31555fcf95da0ebb9d61f2bb2bd0f31cd54b68e62e1cbb9c68e95e75916db)
(b 84
(k 0x334811523e902bf1ec9357c41eaea3a5eaf8f649acc4599a59a8eaf8f138ceb64a0aaf090ad27ccbd1d2755935519c3abebb)
(k 0x15b33524bf2bcd72847eb0ebbc942cce67199a2d9925c861a84ad334b92a5161767b24caf2fc691cdd62f129475aa1eb47474d524c45b64c57c9e215689274d14743ea4e0e22cf12ccc908db6c7))))))
(b 190
(b 228
(k 0x5f9d6639a25d95e9787ccbc5fc1cc73dd574de1c2fe0e75d7cb913697a7e2cd8f40d2f06c0eaf8562cd0320cc938cd14a52f1f8a108364bc48b38ceb0b36297e5c9f45edb)
(k 0x579acc722c2aa45cbcc73af0e5552f6d56f0404fa07a4a1e8eddceb6de2d5f0710cd4ff0e5c916a39ac0e1f9074d98e22377111a4cbc7bc74c73adb767))
(b 222
(b 200
(b 167
(k 0x13d44529554af0655995e56c750f0cd254af35866a3afd2bd064d8af6b8cd42d114758f31)
(k 0x4c55f07daaa7a829371d3442167add55a4758e6b9be8bbe429331244f78ea1682a2293b8ca499a9ea0a6b90630d426f936449175250568a1f2d))
(b 196
(b 66
(k 0x8e95e8ca2e63b0c933e494a2e8eace63b444a6ee24aad2ce3a64b6c3355e3e9c645837eef254751724c8b59c1d5f)
(b 18
(k 0x85accbf1526497e468f638d07255666b2ec629925da2e9b0476174d15a5997e629c666c9527bbabedb)
(k 0x39846a4a0a4abac476aa7ca5264a2e1a47d8c8d92b4b33260e5db1c6297e57992759c65da6db7)))
(k 0x20e50ce4e320e71cc411906458f56da4a1f28b638d545dd727)))
(b 226
(k 0x16736db55fd5f10794a5a2bf291f2af9733d4144a70e639730f1174b511c3abe8397218f8790d56fe22e6b57ecf47)
(k 0x57eaf4945d254c539092c1d1709b8398e6512cc9c3907af8465054063a87ddd5f49d316dcfc38d6722e6266afe20d2517e62a6e0e20b870fd075fca2aae45afef56dabf2f)))))
(b 200
(b 222
(b 120
(k 0xf1b2c45174b4fd4a468c741fa65b0898c063a64a8682b54bb11d5f9aa629a2f9)
(b 96
(k 0x4cd16bf314d508cc945c569660899fabd7e45889b8d76558e63f)
(b 84
(k 0x2ce0ebf192709da39abc0fa753a51d5f893c4d763c4913255e3f)
(k 0x68abc334bf3d626ac986e30b65995e49c1cb923a88a5a2d9262c209afcb92cc952ae660fb1d76a2e2b4c927ebf3b4ab08eb911399a2e76abc0e6b))))
(b 202
(k 0x97a0cc71618ea2290cf4419ae7b98e88cc44a58e98a72bfa3a9987dca5354c5396a97313)
(k 0x1515d60f135856f0a19e9be20e8387abe3a5b765eaa9898f7b6bc444e25ed06344d5638475c899c1c96c74edaf93743)))
(b 212
(k 0x97d0d3333444d274cd29445494e6e6c587da1a5ebfb6c64a665c96676a26bd9ac43c3793a5ebfa0c5db0e42cb32850544cbf2bcbb9f913a5a220bfae9763fa1834dccfd2cd29444ab25666eb)
(b 188
(b 202
(k 0x1fa6c718834c46a9c678c975ea4e1d6f1f266841b563a9c898a4b8771e5c2ec7e1c9e25085d942e32ccc9315377f)
(k 0x41e927caeeac8a8dfc835deaa3d56558559544bf9aa99d55b78b6ac5548b3e4f1bb88bbfa6743))
(b 176
(k 0x83a6d332b29eaaa35936638eb41d133253d0952340e6b2269b1654951d1fb1e7f732e57b)
(b 196
(b 224
(b 132
(k 0x31eaaaca3246652a4919525558ee2c20a9ccd626525398e8aa99a655e4e335a83accc992dcc5e4f53e63a8789ab74e320eb39299343)
(k 0x1194cc931618ca4a179aab5551594c93d627731434663a7ca52718dd38cf992d2c2ccd63e95a7b92531536648464d2d5334d13258f07))
(k 0x12594a263ae0e66dccbf8469292a64b6d4b2ca7c8a5bad0f94a321257899a75dcdfa5fc899b6839a3730fb4b2ee3ac7))
(k 0x931fa977f5bc6dccd8722c293730398eaa906b787cb1c935dc8b1b263916949e2db2e68675c9ced))))))))))⟩,
⟨(b 161
(b 175
(b 117
(b 109
(k 0x4aa2d2d4dcbf35c4ddf68992f2dd37aa9e41273744eaa57d3753ca345e931b)
(k 0x3ca556a5548b55b849f1131e55657922c313726c9faa92ac92dc4a91a7da925b9ae10f434ad39242ba99a88d54f2a3085234712dc79a6a7a1e49f40a22bf))
(b 111
(k 0xf2a3322aac85815c4d52746507fb5c9354936459494ea72618cb1111b27552739f63ca5426d0e4e979644ff53c207220a8b234a2253543445269cd54f26a849b5d370f62390eabd5636b3)
(k 0x7936c9b24a64a264e9869e95e5aa92952fc12a8babca94958635321525412757edf0899e49346d66484952148d5484baf49f26cdb5f94648b5c3292a4e96a0cac922c9d28c95579225e87525552cd)))
(b 179
(b 127
(k 0x4c55123d4b27498a72a59529291327445196c2ad224bf30c3c93632827cfb511ec8b21c8f174936e952b7)
(b 115
(b 183
(k 0x15d56ac28502a556bd3eb748d4c4b3)
(k 0x4b90a893ac12198dd4a921512ad1c4db1fe156ff155122ca4e8b90ac115d2a64260ac29392e0877faac9f30d13274a942b7c097ad47f4b27cad7fa4e54843cacb33749f76a2eb7))
(b 109
(k 0xfb4951397a429e986329254f51319542bd155999fe42b04ed052ca97fe44ed555651f95556a5a9294349672b7)
(b 103
(k 0x484952b41fead37e425093d4aa4a242ad4950a08d50cf5babd09ec84a13fc8a8ba4a0ba951f58d595babc9beb7)
(b 133
(k 0x15d4946236892a28f2a130c2ab174cd3944d0ab2a7ac12744f54b7f91611f6522dda6194693a4a236a327b1749672b7)
(k 0x515c2c14299b2125d3913960a44b71e605d76a7232c84955ba62429425699a9d))))))
(b 173
(b 183
(k 0x28a5baa48505bcb4712157ab333450b24c30bacc5125b9452cc851c513568fabf)
(b 159
(k 0x42a7295a4e1474f5bb74a5a628ba269ca56a79feb3)
(b 199
(k 0x9eaf41474f4e50ac13ccd70895197a6090a559b64d952bf2744b55209789db49d18198adaa4a24a95f96a50ab413b394cc6d9e8c13fc9d5f9333fced28d5ab7)
(k 0x122c12a4cd5d4568bf2a555274ada7adc0e2b33749daa876acd2d53d6e5f81f65ad74c4950b79693a6ea85533d))))
(b 174
(b 193
(k 0x1172856e1425bdcd52489bf3d214795954135437d5a50933284d55ba82799921ba853258345070a856a5595a5e96e61bec5b837e8b7339d522dca15999325)
(b 181
(k 0x2fdbf4d2a4aa8a3bce8264a965b9534519a6f96e9ebd4374b3d297e648dd2fd65a59cf25)
(b 199
(k 0x142dd2fcc9305271be15a855f912329424a96e619aa255920a14baf4c92fcb76ec94285aa15e892b54b079aea55449be9726d255f83aaf4ad1125e95a418d65535495548a12559331)
(k 0x13314b49e7a14b5e91edd4c53316566b264b75050accb72449d9e9aa64d4581))))
(b 178
(b 183
(k 0xa923d7b592d29cac2a292a6e8cab70b72a57a4a966c33242cd6e42992db06ba25525a95e5990a3291e2fcdf5b99a28e87554e14cd174fc655699321)
(b 187
(k 0x292c130a5499a50cc4d50f5214596095a6685d549aa2ccdd2a56f55)
(k 0x26e5bc842cd6e6fd549535c4854d54966aaaa24e992ba9ab313dd491566fa925684aa756e509b60f56fcdd4f3054390840b04c9484af2b4df284d52745e9aea90c354a566345)))
(b 176
(b 110
(b 187
(k 0x24aad334b7304d710a549664ed2454a44a1)
(k 0xa9a2aa32f2fcc930c16ea9a2987253cc137b4b767eae8a9585312768a514c92cea33d0a92dca1738a4bd53d9b9252dcd51e491b99bf390a99296e6f82b4a941dd49d245fe494df2a4914f66f21))
(b 114
(k 0xa1929824292a7db744b95a408fe4dafcb70971fe5e0d69726c7f2864a3c96e27f252dd3949acc469026196e47a421bf21284d7214dd2dc95a288137495484fea9)
(k 0x2fd827f2748f13973adc1e56e579666497e2fcc13fa8c4f5929095a24345494f35f966971459ba82a8a72b992a23495609661aa9ca0c90a3c9ca429e91e935b92ec3)))
(b 170
(k 0xa2a85413ecbd2dcdf5248513d2dddb213544bd7a2fcc3296b7768b76aa832d042a85ba2dc2ddba98a42bd0e6c326d526a8a16484f9364b9423f90abd30d660e29f16c7722ca330c7f25d7f25)
(k 0x1bf4b49d3f53cff1e66fac298ccc5ba7a96982aa9e6a28f56fcdc37d7e9595e6e98664966938972f49b23e7f25))))))))
(b 159
(b 175
(b 109
(b 205
(k 0x11749af48536c21586aea54ff26c205fe8ba5e429ae89b04d52864adfe92a2e6a94ab7)
(k 0x36c792dcbd44c24d6e4a8aa5d89da2e9799e627a94a3d5114a5172ec1c576609ae89d0449977313cdd40fe6797a5649a268b96a2a64d95f398ff2f3fc5bc5d7b63))
(b 118
(k 0x52b6c1e54abd2be86a2693a6ea8a568ba54e70daa194ab70957aa2e499161ce95428bb49c93283130935dcac9bc5cf2c1)
(k 0xa8abd9a851511cd46459364095650626c111e459feb711e5a92f244971948144d764d9562824a8e6a32ac97897a3d469ccdd136087922d6ee708f294651b4932d56ed5)))
(b 133
(b 174
(b 193
(k 0x30a4a6a976ad0f2b72cc13ebd2acbb53d0ac1042ad68292ad69a92360d355ea6ea7976a1)
(k 0x12f494d412e39ab4bb5e9aa6196e60d1425d5f9aa4a59a6e6a9865b98351135a4a46445767a9aa599865b982355252ee3b4b0a0a15255e96e60859d834125d1753cc32de2327))
(b 176
(k 0x12f304e693ad4813cc4bcfe9ba4625d024995a0e6ad1fd1d79976bd23a5eadc499825197628d6e4c94ac3)
(b 173
(k 0x23e5e8507b8e32f39a4ea10a12ae962da4e38aec7b91e14142d554f97a7a93b049597ac314b92a567faa2a790e53e7214b499435d525672ee4eb7)
(k 0x1471375a9765bd2c12e8f5d93e5989ca7c8f5b925618a512e918fea15244b91ebb5ac4293e508fe2da4e4bc957b0d))))
(b 127
(k 0x16e4f9372f12f569861379ca7cb35bc349f96e2c25691e4dcbca8add6a499871725293a7ea2842a85252b6a20a59e56aa130cad2ee7313)
(b 109
(b 193
(k 0x1555054f4acb748ce70bb5e9b65193e4d96e2dc9f25d430d049905826baea6faaa73a9e5b8795da4a2f47939c9750c4cf5)
(b 205
(k 0x97ab453e5292c34c324cf54ac3d65ea7a4a8ec4c1367325c8124c7f5e96a1269520cb761c5c44cd261849e27413fd17609132f5421a4871e5172856f11)
(k 0x2f5773150498a7a97c5cff2dc6196e438712853dba95ab19cf11)))
(k 0x28ca52b4a133523)))))
(b 156
k0
(b 155
(b 174
k0
(b 164
(b 181
(k 0x5fcc45153927662b3ac25997647ab53d0ab64b344ad1e92966b0adc29a8da4ada9b96eb0b044b47b5e9565193a2934b6199a608ff56c834dc970a998c9566df)
(k 0xc3304b70b7a8c953b0c35493a5fcc4a4ac223cc392841b0cbd23e63530d75b99a60855b04b727692334c198c5529))
(b 175
(k 0x49682ab64b34102bfa4b04a92ccd71295992a92a9260a42b7)
(k 0x1533d0a998aa259a7aaba4a64a6b2f2dc2d49b2dcada985ad52bd15a54ad65e4ec84325561925ba9e9f0b58ba572f94839cbe6209fb597a43cdd4f3049ba9eb790c6d4b))))
(b 170
(b 115
(k 0x1da5dd9d494f408356aed2e3f9464f97b211365184dcbe4daed174b93f4f97a5bc7412f175e9464f921575572ab4b1c5134dd173b53725)
(k 0x2ed2e489ae4c94a569365b93f210375d820d3adf28c3cadca590b0cbd494474c35192e4f9425684d4fe8ea85170735792e3f851626855093f252dd7add))
(b 174
k0
(b 164
(b 115
(k 0xa32f49b25d11514ae90ebb90aa595d52d3610ea52ac9b4fd7a2f53720c9b4bc841daad2dd4616e87305564297a1da874fd6f2153612598ab4832f52f1d)
(k 0x3041e5826f95a5556f214e44dcb74b64288a729ea744e62e889373041069d6fabc992aca508ecdcf2b790b0d252f428e425598651410f2b519571d45cc35b92e1ff1d0978b90a9ca4f252dd7add))
(k 0x3caddc2609765ac849117a24abd0f2a2a9656ade3add0c24855d04ecbf2243a9ebda47454f6222b4b724a5ba6d4b2d4bd1da3f8b0ab53e5a97b450ad4debaa593742c863abf)))))))),
(b 127
(b 125
(b 112
(k 0x2cc6642bec95264911ac63085528d22174b57d1940b3c1f489408865da1e4c8409136731831a64d697)
(b 94
(k 0x23434902199572cdbe44a6c232847d0bb4699e638624c9ac314c73e9be508d684887a62c53890951d9e9312a4891a348da98902579766f8d663)
(b 124
(k 0x952351d1f4812253124a948c1859de51c953a63291484465de60a269895e92a1423a7d49912408d2b3)
(k 0x3398e8d28421926c507d96eeb39d1a5d8a2639c250a14198d649826e7aef3ecf74c5c2061469026b08146936759ec70a4cceb3))))
(b 132
(k 0x1ba829e4c51054c536b32167c8f26696a5b95a2148d42c793a4234e9199f49359a8c4a8fa3da060568928d66b90d24c98e4687cab4e92347d21e3eb758a5799a11a9326ce937d6697)
(b 111
(b 89
(k 0x2b73a6c4318c4769a78a427aabe809f2cf1ec60890b3c0d0152687812158661d860becf67188667)
(k 0x1e5de5d066811a4bb294af03c9f51238c812bcdd4898c2059e598719a463204f29b0a12ce3a578d24280f6f31d0857795a69294af67a4c7790a5c8811a4e128d215985d384b92b4f27b))
(b 83
(b 181
(k 0x1c248a34b90bb4a9be72a0a7191a15794bed82759e440d825cb3c37d72679363e98e9714735ace2c9263d99e329033dd57988853d4e92358233dd6b3)
(b 202
(b 137
(k 0x9b3348eae50931d25)
(b 93
(k 0x7924ce7176973843962a7c9828989185857a5cb38cb3c4951d8591d3c4e98ca26b9)
(k 0x2171d5657922a44d3185a927c8b326297384b98c9a5254a44c62a2f2bb474ef37632929f2858a53bcb9157aa8fab34c4abb0652fb)))
(b 174
(k 0x3744b5ca779665c8ef2ce16679a433d8a609767097273a54464fa8289faecb32e6aaaf9be27e8d47582fb0973497657966e3)
(k 0x859f272c9c1b52e599ce328f26787d294bb234b3316166912985a2a939de7ca3afb166af8ce2199e4b87896767284c18c9ce95))))
(b 174
(b 69
(k 0x38497234eb12e1598c430bb4b9825989e931217aa82468e52d4af2ccc174b3c3a5828297622e6296a66dd5de45cb52349372a8c8b876a09eeb9)
(k 0x42cf29b18a5da5ca312e59a4c34912528af2849733d0a4fd313dd1a4b050d05ca71976609d218d1a75a6420ae90d649b94bbc790542d194a9ba5c882c75297d8932e5c75f))
(k 0x72b8c852347b08ea266282a32578bb2bcb3604e59ea4a7d09b5a9ee1d9770f091468f2c107933cc72ccceeb))))))
(b 109
(b 132
(b 151
(k 0x98ca5274f51537c45a2e63927654941f5165ca04216cd5560a92a320dacd1d4811966247511464fa0e3256fa5ceb)
(k 0xd907d6ca62fb495154450b2e4cd10534ace3eba44bb7ceb38c14645aed174b5b228c8b6f9d6f9))
(b 104
(b 88
(k 0x499d609)
(b 94
(k 0x11a04710acc70f15dd9c930e26b1557a98a7da327c9b2749f43e8d23895e709b26690331)
(k 0x3ed0b3d43a4f5359820f2489adca08d2742526cf0e55556748ae42b0315ca9b3c8e23a9ea6380ac767d164eb489760d6e54e50b154bb31d1a19a754981ea6196b3d2738cc72ecb93e50267)))
(b 125
(b 135
(k 0x11749422e5e94a42f928424d1718a224c616444f157d0b92cb4bb0a68c62e80a4a2aee185a2319)
(k 0x126b7494913e4e912974a0a899f66b080a4d6e5799a45d2d7491d4a5e3671f6234c5224af204e378a028ccc43a469969f6909c68cbac3ed2619826158a63d874b9cfb38d16a1))
(b 111
(k 0x198f53951a53164891f4eb0e53d59e739c2202e545cf546a6c3bd0aa3284204a60d91a8b10a0f8563c546508eb4588522d727b07b3ac1b14cce7389e519162428d1f47a9de7c9a59e93)
(b 83
(b 202
(b 80
(k 0x33cfc2b22cc7384285ba78ae4eb)
(k 0x18a5325cbb31c464c167912929d6639763ecb94b92ca10e53a59e172e93045e59ae51d98e1ced95d9ac1f85792d1d3a525c7a1663a2c59e7e899474259e759ee93))
(b 188
(k 0xf12627da5292a42e733c3ee72bca52909c692a0b2d08b9899e62982f9)
(k 0xf949d2957d67304509f6858d32d0956ca3a57a9a80c642edb2749c6262f53ee5a808d98c9d7211b21f67ad853942d2573a02678285bafb455018c857dca85b3cb93851724e5b13)))
(b 69
(k 0x1cb0131525182fb42cf51ea57b8c3eba4215d2988fa759c68cc84f93c43c5c63e862ce47b22d832f)
(k 0x11502359e4b57e2ae54951138c364f6498d246abefb25a6e97273976469c6f5088a172d6786b305ce3d946e9)))))))
(b 112
(b 125
(b 91
(k 0x43c7e7747435dbe8798b250f962c5cab19e60867c652d2ae1ee5092bc4d6629035ad578789740dbf0b)
(k 0x36b144956e6fbe4bb0c5529bf0b1f66f9323899a8539455d567d99e62bc41a55a408bb4c90b01))
(b 104
(k 0xa0c04fb38cf93c4913d4092c178a023ca16488489ac97729a4809f25d9c6789826e8f93c4dd406cf1d0d6879427bace56982e9)
(b 132
(k 0x1f6b73a4cd3c4bb37c255f25d9bac5)
(b 111
(k 0x55d42a0a4a8ba1e8994c6783e3da3a908fb394dd3be2640cfb4847671e5c35e4a60a42819f6879c67783344e2e1cb2d0f6749df191a4e350dfc1f5416290a0d2d7315ea3d85318c331ec6938d4367)
(b 83
(k 0x60b84f13e455cf68ead6dd24435e028aa5a6e8f7131c6669be6b9d32103dbed768e8c1485ea749e292881c854555cf11ee174b)
(k 0xa0b34505767194a62880aece33d4c53486bc04f6504ef35ce33747b32c4ce9))))))
(b 124
(b 111
(b 157
(k 0xf2f51dd7924c851ca458f3212ac43dea73a82449b4a3)
(b 177
(k 0x404f13746d214a514aa151c499362998240a4255a12e5)
(k 0x4569290b94f543cef4147aa1e829429292621eef90b9c72a72609a28295a90a1e39505a289c9ca5324d051ba72a0aab1a6be22c9124c850e584ce48d1bb0f1ca55ab6232d)))
(b 117
(k 0x11ae53d52142c93062c55ca7494285926653c442dca515e2909f2509d2d10e58aa8a879ba7ca5e245ea748e53a5193e642812422f6f142cf53e4da8a9c2ab)
(b 107
(k 0x415013d50b10b52a424a9e27aa04859ae7c9941ea6d465ae6299a6c9e235cd97caac28af9879be8ca0a43ca180a42d1)
(k 0x19a40cb4a5194f928cab146075c5632914050b39e2639519374f9408f1404dd1ca91285560a14b9132d514e74642f30f2852542e5aa4831a84e543cdf404938ca45a2c5))))
(b 136
(b 111
(k 0x3e42352672875509ba1ca6755a4437cc16b942850a16265ebfa2e14246834aba39368b334555de969f6475f210f7aa44a17195679)
(b 117
(k 0x46c2c792bcdf374d93e4d73bc45c9142d022851789a4268868a84a3a5e8bc4d0a51bec365f2ab)
(k 0x10b55b8cd128c8b214b50f75590a68a26779be204e738c6526cf91f26fb4415ee387844be4dd6ca2a66aad2e51aec91)))
(b 133
(b 94
(k 0xd104cc9cfa98aae3caac8128424e0248a5e89848a4db64d92a1d431e5a159f4791dc0acfa119b556c5119808ca71857c650f55942689bebb)
(b 88
(k 0x654695e4994236556c136cd10a1ab9566d8f257875b64df90875c6602bb079889564987b45c9332942b7)
(k 0x1f7012bcd12d4c73042856e6282614cc7304860f9273acd72acd12bc16e533441a75a5e89863c3d56c53396a91)))
(b 104
k0
(b 142
(b 91
(k 0x6b9a2c71476887a9f493285c6668519f5aeb704ba84c61a25318e1e51aaac51de7da167c9e27aa423ed0b3d626c1)
(k 0x10b3c4ad06d788fac538cd90da97a2680a423587d68936bb05d9f4ee0c58bb65b650810a776b9173c8cc635b926a3))
(k 0xc504bcbaa17198ab723462b6ceb4f497)))))))))⟩⟩⟩,
⟨⟨⟨(b 102
(b 194
(b 92
(k 0x669c243c18a7d6e9c672c9d6f10d8689a0d673442ddde8ca1e6295e609be68a269f9e24b4df2d66198a5bbbcf10a6c756596a828cb96cecf)
(b 78
(b 118
(k 0x2149123434819a8c7920d31a086792ebe82b54a50863291a12c912dd06e3312678665291aa385941c6467a8e9f851c0f2ed5af6bf90618b7b28c3312c8d20e4f2d)
(k 0xdd3047938c1d2d755cc520d3a44cc53bd0b0816095e639a23348b9c5ba8a7398268a3292a160672d518e74b49d334d92d642cf07993aae4698a41885994c551a2613a4b204b7096b5314af3459ed5))
(b 120
(k 0xb335cfd2755c9b0dd599de6ba2cd5)
(b 218
(b 84
(k 0x16ee7374c52ec3d50f42dc6749b6a0a5ac333c55c5d6199e5b94a12da3b0c9d1acb7469b630d573ece13a4cf258abb84bb30c66d5)
(k 0x779c32f44cd1274b330c3a64a6f9a260840c65ca0e94e90246d7cc32bcd1485aacf10b6d94636ce538c79619ba0d30b6798c749ba789de1bec12cd1336e161cec17a83ee5ee7464b336d768b))
(k 0x6184695ec28663ab0d066893635b8c8b33c0ed9e6899710bafaeea3a0d7f6191719011678ab8764b4bc5649674b0cb741a0a5ab5441a4e6fa7e51916db)))))
(b 86
(b 124
(b 127
(b 117
(k 0xb0c741a3673bad67ecb497c1490a3e498a6e9)
(k 0xdf4e94c591f465294728ca5293a77a0e4084b14da2c53344bca5344b228efd3bdbe8787e9de833eadc388964d912349462992623a6d41c696f8ca1d29b4bc4bcba8352ca30511a4922ea4cfab3))
(b 109
(k 0x16781b950b22641d474bdca688b3cfe176b47c394e941ece4d8ca41a3e93081989beed)
(k 0x1ca3b90ad73bc8d107729be9d374a512d68a8a5193a74a5ec53b410b21a09ba36a4a519ca4156943d455eddab7096a4cda8589d2a47924ce92052f908e527546c1)))
(b 164
(k 0x6283eed304a91666096a74b54db)
(b 174
(k 0x774ccb331c31d3a459774bc1f49d5f3a55b51d222be934bd4722d6b59b9d7b28c51d5f93a5ed527e1bb7b4fd8a4698e97906ed)
(k 0x73aee639b60d57c13aa3b383ed551c49d6b24ced7399a25ee7375276287d3b51f57d4749d7724d6683))))
(b 110
(b 124
(k 0x20ee51a52f43c7d47c6308cd506cc1cef429be6e93a25f6b5edca4bda340d1f57daa6b17b4eb6e8ca2651d7b8395e90a5e51d2141c812dd2f0a625a75aa77)
(k 0x97a2cd53bc0c777b38766dc9c5acf74bdc293a7e51c4c638ee289ae468f303))
(b 62
(k 0x24b4b56d634bced57c305aa9fa5ebb9c2a3c4c5de6651a0ebd9aaaf9260fbafa4283a0c8b4bdc20d6d54fd2f55d4758caaaaeb1a3296a0ddbb3)
(b 84
(k 0x9d5dbb52d41cdd12f628e983a5acf3841f59e968cf8f96287946b736c2dd312c9ca829b674a5a2de3e14738a357b878fb4151936d074b4a3aaebd99ee943cfac3)
(b 124
(k 0x1866fa34891b2258669b453469463544b28d5e7704e9e5325781a5664b114d9428c12bd1a6b2fe2aa9696efd1d3073bd19b3abe3bd073650b3c63e93)
(k 0x2cc8d359eea38c7131133588d4b4791dd8674a0e6dc0c93)))))))
(b 110
(b 132
(b 109
(k 0x12581a4eb58b60fa60bc4d738cdd3a4ad85893bc58e2be5b475131fb036a9cc10b0331ce616768e06736a9d69b)
(k 0x1fa7d4e94a4db54a92fcc3061bd4f13985311d4860698a3294a76736a9461e25f9276a9ba568356dfa3819cc870a53e9e251855ce6d5669c65b85a3423546eb0f5518b6549ced7))
(b 142
(k 0x5993ac735cb7bb8a65b33c59d8224eef4bc9393a83a5eb3638d68f99e8b15a678a66b9de608d685877cec3335d8e730c1489aa599ae06a6cb1)
(b 202
(b 64
(k 0x44d0333c099729eac16498e5296e549c267a2c9128cb138c87)
(k 0x137131aabf8a6459ae518dd3a4f137c3d582d54dc0c870a6cf2c435a26b1a062deeb55d47458c65181aac1d3c0d473ad3697963a3083c0d921e2af3749d59922399c6619aac7))
(b 72
(k 0x9d44ccf2bc19ee556b0ce326ce109d265828399a5b11a0b7033ecb35ad2f6099e17b899cc11b0f72a0acf568bdc4ce14d962d5)
(b 78
(k 0x146cf17e30d19749b27aa74f137435d466e986af38477992399ba708f27885361885b24f13749d2db0444ce6179d6e31621cc4349cf29d8609cc4346846add9ed5)
(k 0x1d6a30d56791ab58462b982699cc5b))))))
(b 86
(b 132
(k 0xa92dce718a192cd2fcd53155a4d96ec724cb101d67134bc4fd37ce360a26419ae5b85b20cd538c889fa71bad921136aa34c520d7ea3)
(b 142
(b 108
(k 0x59ddf8f3f56f2741d6b4bc2be913bcb356d47938913bc7a9269caba74a4ab39fad713)
(b 120
(k 0x274b6899aa3c90649936ef097bbd8262906a512155dde629aa978244f2fb316261fa97d5d06ad0f58984471f2713f7aa4b134b5073e8b61ea9d17797a8f1326d82b3)
(k 0x16f1f1dc831aa41a628e982859ae768bf4fd47898ed304b3a3ea3982b767a6c5b)))
(b 92
(b 108
k0
(b 124
(k 0x11352c8fc1d668337c9b09b89a923ba0ac102f75936106a5edc9b8c8792149d5ec5b106c1ad244acd39514a38382ea0c774149b4a43b936d103ea0e8eafbf5aab7)
(k 0xaf98e3c98b271aa59c4c5b05bd7daa78952eb26c83)))
(b 202
(k 0xbf11a0c304d53148399a6c5b14716626978b63e8890bcd529606bb832acc571cc5b60b1c432c4cf)
(k 0xc933cbf83816ecf729f65f9ea2f20e2d97e57608bf10dc676860b3c3b2c48d10f418b64690b56dd6574bdaaa3)))))
(b 118
(b 92
(b 194
(k 0xe320c20acf3bdaa0a6ef3ecc720d0543e3214cb32bd415dd6f5fcc74fdc6b708288d660fb5bc9ced2991a678b34fd470af76c151d5dcd6bf94163b046c9e2939ea419c6db)
(b 218
(k 0x85b6c44905608fb5b96cef1de830e9a3abf130df59c7dc7d5f5b8829ad1f60b3cc7)
(k 0x2dd5b0fa83394c73041beef36cc14fcfb42eee1f4c72cc5b1477198e8309c77a22afb042cd353e9eadb9384ea0cc167e0d13)))
(b 84
(b 132
(k 0xbbc9ceb42c2a60698abe85e0ca34bd5727410357976434896e20ee33a5524c50f3dd5f4bc216e908d5d3a51dac0a32dbc5926e976568b32a43eab5d2122af504b32b4b74752f28dc73b)
(b 202
(k 0x2b4f747d7f56d5f28d2f206ad96e729c783)
(k 0x7299e77a267ddac270bc3ed0b219ca2d86a9ea1141d0b3ecef15e6b0bed6086e5374f53ecef4450b46676ad34c7795edf9ca7589d1d6469f6ad3bca928daa57)))
(k 0x15cee1dd6b15d077594b5f1e28996b758fadb)))
(b 126
(k 0x1b65b0f62ccb10eb78966a36d89f9ec8b20d2f045cf6b52c2a5665b95a0b6912747b40d626d83269673a0c929db033ad362165b3ac1070b3adb6839caf1384bf1dd033b54657)
(b 194
(b 108
(k 0x3bc5b136468fb3bd0b48926654140eaef489aa52926b71574bd6777a269d)
(k 0xb72b4c9354bf294912bc830dd7d9925d9ae68844d5a1b5f99e2055f51c734fd2155d0f274d157860bbd553ed0f33c87a4d6e9b))
(k 0x28e9b2b49309fd1e264189156e4eb116e2952f3856355cc562d626b98f6b))))))),
(b 167
(b 109
(b 188
(b 105
(k 0x35a7422dce5093a4b936b528c5f2f43fecea49367ba2e959426da669f1ea3e8aec6cbf22d82929251ac576aaf54cdce1ac7322cab09e9b2f4a97f94287)
(b 193
(k 0x19a9596e98bd5174cd493b41fdda99a2ec10f77d9825ba264aa626ba2ea1)
(k 0x6bd047d545552855d50cfb2a34902b97c531ad82678ce6186b3fc9d4f97a18266a9250a1c182a37acacbd45cf73f9b74f182b48a8bfcfba493a6b943230a4b34db3e8e24a9ae999da4e9292754297)))
(b 143
(b 176
(k 0x97aa9fd132949d30c3353a5696e9f0ad4e4a135eaa998c12dd3a93)
(b 186
(k 0x21d25284c327d332754f16f4d9564f8c227d6eff0877588b21ccf5ba2a93)
(b 190
(k 0x20d4929e7f95a41a860933fee34f25d3948e928748448d0e4b8ff67)
(k 0x1da96d2c5565216f479ea42137473b6931b4c5034944baae5aabe1fece7ba9e2baff284b728ced4380cf75d7eba8751c9b3dd2723))))
(b 182
k0
(b 98
(k 0x44deaaba9f5d58ce14856757d430ffa793651ece70abf333dc182499af4f2b5674e5ea7baae08aa2e9e96bd5fe6dabf2b27a99a726656956539a39f717)
(k 0x53d3346d1359d8326695a375f3dc9e87f21d4f959ee8993d21e6692853cff2b4cd1b3dddd0316799a9e7f804d9d5ae56d1deb5d8d8f521ca32d4c94e6567bd0517)))))
(b 121
(b 123
(k 0x152f510e3aaa28d98e679462c74527501545214fab4a50514292e529125059e54922b50a17a87f9847d2853a67922ab)
(b 81
(k 0x2b6933346d354f52545d23087569424f96b2f16aae98251a6655b1a56942c0ad32b09eaadea256c73a61ea4a6339)
(k 0x8bd54c14c53d43c952842aa8356a4a879d20a13f95a4ea7c306eb4136ce757c7b0aba597e54873d2d5ae93799f2b)))
(b 105
(b 115
(k 0x8699a5c149b4ed65e99aba8724c0d69797952a58ee7494546d2148d4baaac649a2c0fa9b24c8b28d0e3b8c25748557d3f2b)
(k 0x7b2d49108597a5a80a72cf3b44b96a438c2738de9599e7599a9d0cd4cd2b3d8892d48b2749b25ce79791b22c9d4bcb52f4cd45cf739d3e1132d4e43ae8a9d0ff4f96a8b39dd2a9))
(b 129
(k 0x4bdea9d33433d26272f54eadc9731cc52f45e65e63a26918932423fa56c74e49d2f5d2a939cc115d97a2a9084d92f2f27e8e2d49f4549d2a656bf)
(k 0x790959bd0ac338444d2b9ca4407da4ba6b2aaafc96aaa22a6f95a8a2675928672669d69d)))))
(b 117
(b 143
(b 97
(k 0x13da5bb517049d2e9e4b5393754532682f74cc1de66a79928b857e72791bc65769430f2ce9582dcad671cd0f4f9d64591e1933d43ced0b3a4c55454b56a2574b454c92b50f3b536ff)
(b 121
(k 0xae9f2d4136795a90e4f94673282c309e9e56a51a3c2155521e823f9ce9991b5152f43d334f5feab)
(b 109
(k 0x4c9263ed54a32ac9f254a12b4853fc2adfe8b9423fd2349ca427dda4d94225ab54295d49c4ca5abaa094f498aecbcab455fe87)
(b 115
(k 0x55a1549254991552aed29696e76a263ed5544cb7aea7a7d11d43916ad)
(k 0xdb2102adee859694a50b0d4935cad0a34295650932a482dd325d2ac42a84bd9c85550ab52265ba92a32baaaa5a87a7aa4aacfa27ca323c3ea2cbd24ceb2655add)))))
(b 159
(b 115
(k 0x979848b4544768e7d264b35545589b27e267b98e5e916ad032cbd6a59a4248926868aed053ed7)
(b 133
(k 0x42cbd1d0857b946899f49110a3e94675a3abb284b326421d2ba5897a1c8f474be25e877b98e15d95d0521048c855d21e834b51626ad2f250a465b9ee63a1a768226bbb39ee850499bc6aad2668339)
(b 109
(k 0x5440f34190a4697b5ce714f4fca44d956498e6459eead2260aea16266da096e6b91376a5339)
(k 0x4bd46bb474e135d292b49f085a584352fa5a2c61265866b9ce91c54aa8bb35e42a8822d76c312670a9690d05239c95a91))))
(k 0x14f4850f04ed1d15314b353dfe31656aad051349d171474c97e95864a75212fca7c55fe969665ba7c2b57e599932f)))
(b 132
(b 159
(k 0x12f4594a5097e55936bb29e6b9767f9272ecff48ed294a72146bb4a54926cff27cd7aa84a9b4259d651a5e7d25e5195649936bb35e82b3)
(b 163
(b 105
(k 0x1ef2f14189a3691a5e7b9268e84be8e7d4757e97434a399a152ff5ba9e7b98e9f06962932549ce4599a5b84ce92218df4722d0f3dd7e87)
(k 0x14566aaa98aacbf224879525b9467599abb13e3496e499767facc1169f314bf2ed52519d6648ff28c9b25d66d7))
(k 0xdebf31cc525ebb33495066cbd2b559765698e19a95aad3e1325495a9f314bb2fe1ec930cd7)))
(b 142
(b 105
(b 159
(k 0x91a6d2b047d9c9b1dc6f21c93a09fe4fd1c2ad7e5dc9c489769c967214bb554ff809ba1f57e2cf554944f90ed190695d04a13fd672f)
(b 143
(k 0x12b0aaa65fe87b25390831ad564eacc8b0ff4ea26cd)
(k 0x5547b092aad1364a7d4b48413f4755a1f410735a91e55864aae572f0ab7face91a428980e7674d627413fc9fa388707fb150f4920d210b3519566791639d9e5f01)))
(b 129
(k 0x28e66966ff095a3d461332f5fa7252897aecff5998afb023d472f5d98a5f92699c0517)
(k 0x9cc9d86fb4f4b549424efb61acd452452d4549d2a487b2444d667a9468094a4e98a1464a966fb44ca127444c8f2f9ea975d952cd)))
(b 162
(b 97
(b 143
(k 0x167759563e9069e93e8793610eab35d2b26d5ac92fc28e736e92b76a2ea282daa4733b56a5f9661da8743d36b7)
(b 163
(k 0x31d3114943ace3898ead0e2cd1334fb5c96a3a90a962ce9f99a46b70aaafcb368cab4391e9899a192cd35ece13543ab5372f)
(k 0x2663dddd4f59d4715a5a97e59a428ad05170cd26d924796e555494acb75acbc3362a54a1e324a95252d1cd5a1cd6e9f)))
(b 143
(k 0x12d2251b4ad1d56adc7f25407d529fd7a15aa91f4851d56edd037a7d5abf33415139af65e1cc9b12b4b567aaa9e9f4f44a473a3a9e43a4d6eb32ac4cc91559664a9ae3a912c9)
(b 163
(b 188
(k 0x55b249b292b72ec2cd3e5ab5c19f5d226aa9888b33cbf22692ad85e9cc9b10e8b2aecead)
(k 0x2bf3152c292ad35e9f214754748c46d928e9495693eab0874ecf659a8e266752fcdd29eb34fa460adaad1e3ab7))
(b 159
(k 0x2b425ead294d72f642cf09f97895a5e9f52d5a52976bf0735e8a4cbc3ea7d1d5b942045add3e892f54b21d5add0a7ad487a8a7a4556e29f2f1d4ad2dc9390956b3)
(k 0x57c2ad923d96e90ddc4395a59a426e97e6bd05171660eab32fca95b91e6ea7a55863aad2164a7c125558eacd649ba6297a5b9ae5f890c954f2dd66324a9224bf4ad5b2f)))))
(k 0x2aac708f89b34b70adaaa1b0f35c29f0f5b9d65096666a668b97ee9))))))⟩,
⟨(b 104
(b 102
(b 120
k0
(b 112
(k 0x334866b44c1647d1adda3b3dcdb22c0d3044b07d07d66609ba6895a230ac1ead7679e20e967b5ddb1f)
(k 0xd960b84dd3b4c5092216c53342342503224da5090947d2d1ad227083b4d62a9821f14c5ad0b8f9ca119da2b42566cf)))
(b 88
(k 0x1136490d1f2cc5f82cd6ecf8fa4cf71da0b772b3c7d2b63e66aae819eeb911d484b3a3a5e2da06cb9ee1eacf3c4d9284e12fe3e51b0447d925c97e85926db)
(b 200
(b 112
(k 0x4c5125692a8996e60e5c7a9da1de933b4911d9662fcf542c9111d9c6b96678844b5d553ed5b669ac35d8a7a97e719e20f559b3c7dbc52d4056f1f)
(k 0x33682e336486509da63b241592641c50a62e3424f91c2c147c8635afc30456394f93d50b47cb6719dab30b35b82cd26e51acbf7c9426682d9e4475e27a8c21ad9a6d06749acd82cf))
(k 0x35b3c1ad9ef9146e3304672ae51b6c569ee3596648856608b60b7679ea85acce33c63eaba06b90912fccf30486599260f2c9384b324cb653))))
(b 124
(b 102
(b 109
(b 100
(k 0x25c4d2f1a4bba7e06a4c5156e23)
(b 61
(k 0xd2e42f26c930e208a6b26c920dfb38fda28484c8113c1a2df4d8d65aced8f902848ac6890298982768ca53)
(b 87
(k 0xda2590250972491c49b1aa989be5090253)
(b 217
(b 72
(k 0x1a43f144451c46d041d0a30b7c6236b441182e8c4691b43e23e3f3b4951589637cd53a4cd262899ae92a5e8fc1c2649)
(b 88
(k 0x92c7c14d6e8fce48fbbc5085bc7d3f4bc26444b74bcd10680e3f)
(k 0x3c8fc6d3049503f1a9821316e37c44d0a249db67424328fa3692b1f09a4cb92feb587eb38f5314df484958fa124b1da2163112479098b5adc6527a1253)))
(b 243
(k 0x3b4e50fcf53544094726c2688a12932e4214fa0f54268a3e3a51d6a92c2843f2152f24c1a768a13d4ed8fa2c5086fce511a3a62284ed8fa1253)
(k 0x1367a9f7394bd7f2428f8ad114244da127a9f68f92c4bd0249a3e8888c3d5139ca3ebfa1253))))))
(b 111
(k 0xe5909e4053111948190a143d3c4dd184375da729b411ace499da15890b463e849f631850d1d1f3d4ed29a440ad824981a118913187e2e8609e465234a129972d509cdad8277a12a3)
(b 117
(k 0xa0a446d47c1f7394885d215aa51c4d2f12f729267a9ab210a3c4c1a90a5e4d809a163e299946f9e2749354b5314a5211cf1f6a9f650b443d522a2a168a9c2509d223e4b1ac531479a8adaa81)
(k 0x334df0b6b7d22d1224dd09168ace8f9124ab54164df368f212a85b44633746d2052239546c5))))
(b 109
(b 92
(b 200
(k 0x4743f5ab134b53148511085608da4d9063e9125720e6f99a888fd94a3265119509fa0431d3f582810fb50b4423b3d44e724e4fd8f9393ed613bd1194a5a16c4f04cef22632b7)
(k 0x10b5aced14154eceb5b071f11f5b8249a240c7c2e1392a66a0e0313eadcd141c8133451a841f9fa328aec106894a3ab7224cd1f4a13f48ec2483c7c477f))
(k 0xc23f07c1d154452246d3e43d68e9888fa85dae701595e8eb59da1f889689ac5089cdfd671185eb59162ff3f2ba8c1472dc7d6e1d2df59c4741a81194b7049839e27e9de16d031f4a846b9))
(k 0xcd28c35dce49a84f91164d9422fecd40d2f51902c108b488fa6a90244ae4608faa388a126d51b4912e5e229806ace9326d166691322c60c746ab350342546b7)))
(b 174
(b 112
(b 200
(k 0x17e85bbc50672fb314e51217792ef537c15a93779ca6bc041825b4c9f65698a0d6ad2252ed501f1d9161593f5fc6b0fb48a3a6fc7d012db0e16e669be391c4a0b0446b3)
(b 102
(k 0x2cd82d538cb7344dd3950b35c35566809ae44e1c1a4f2629ba7a8d557d03599af6b0df47ce7225ae07c3b08ca322c2b59a06ed)
(b 228
(b 117
(k 0x132d540cfb474933d44cb14d712d6aa167a9fa4a8f6b3)
(k 0xb3ab4c5264970f7bb9fa8eabe819b67d1ea2cd6e5f9aa6292b1f15a4b99a8a946335124a52d8188fbb4f54455340c3b12e4995b1d25566df))
(k 0xbb8faf714181b355515f5dcd17bacd1f23f1d095599324ba3a0ef8ea64e320e76a4aa69be77a72809fab38f9479b11fb58853b51d1a5ae498b5ab52e59d3f5dd668b))))
(b 102
(k 0x869113c1e5daa3234488f2969ce5187913c1f6a9bac11da2ce81bb5460f8566eb14769c296a7e1d87e118963d926077034fd0b425462fec13dd3f47c66bb516b3)
(b 100
(k 0x2ee9fb9cc92fd673b45ba0e44885a4ced6a83bdab772b55f1d29facced739b61356addd837f22d03)
(b 94
(k 0x80a4c36cb6335aac93751d224e3073c0542498a290dc66d8630ac9b295aa40516bf06ad1cd6718e12fd264582dc7cd7335095fc9520c9b05b119264d9064092a45a85ceb3)
(k 0x8b60adca13849f9da509c2bf3140cec149856508d639d16b3)))))
(b 164
(k 0x3260ead2dc20e17b1d1626dce35accdb28c204e7459467689ea711d6ea5ada9163594e6d842d664c94fb9085ba6fe02b4aacc9731e8b29c7e1ca9537cdb35cb7504e32ded63ec39dab9)
(b 102
k0
(b 94
(b 109
(b 224
(k 0x253430ef83c65090cd639ca6a9be85c8441d6737e32aaa5e3568672c744757f35c819fa5f25145739f2719aa204e33563a6f9af495b750d5b59d573dc509366b9ee35e5b24c6b6392a41d1e0f31)
(k 0x31f6b0715c266b28cb9204142e7979aa49ad65cdfc16d42159365c82860e13484e51b4953585fe3b0731cd147d2747))
(b 112
(k 0x11f51ce53dc6b36ca3a3f1d085ab4df8ca9288a2a37d4392885d1cdb98892dfcd551e3b77)
(k 0xdb0d7484fb63a4a859c6e728c8398ad538442e8e9c916242ef66b24359b6498d51f465131a3b8cdb1266da2d5a4d888a3b4711dcf91495122719aad11948b508286fe6d88d46bf)))
(b 84
(k 0x1663596c4f26c285ce6aa8c4336c93)
(b 112
(k 0x216f7232aaa6a2ce4a8a88eacd19484ef4568604cc75356acfd837f4c40fbb69be78b0632ad84746b4ae5e6347)
(k 0x244a5324669226a9b6ad0451a60e4091d41d294bd11485090f1a3cc5ceb3182768a1424c173a162191642db6a3))))))))),
(b 117
(b 92
(b 86
(k 0x16f3352d1d41d3710795a4e4a9ef1515d9ba9ea5a8e9f8a34fe72afc4c348f2838e66aa2a4a9026e9ea4544757d6f1b)
(b 98
(k 0x1271379093aac9867b92d3dd6f17117aac545556b8a93f4e49d8bc1c41d2d3d6da8a82762a2c8d4dd22a94ade9298841c773717d210ed29adcf7aac6c939aa10a39a8eba26f1b3de2a1cca34fe7313)
(k 0x49d072364fe269393c07e791d8aa839078d9cc1157ba62a4d7c654ae368889cd055d898888eca491ca108e1a84e1f9ac671962ec30f78a94d4e62e4aa4e8885317d4f4fc6dbdcd7256367f)))
(b 98
(b 114
(k 0x4290c8726c7a9acff113af90a7a85520f1b574f59b9ba23707455fe73)
(b 81
(k 0x27a493fd2d2baf541c9ca3683bb43a6aa7da5a8516ea4a3a1ba7346e2638a0ed5)
(b 70
(k 0x13b1729a0e691fc9b4b4db14f8a9d28984aa0539839368511b83a2e7d96e4ce2aff1ac41e92237395b842cfc43898e6d5)
(b 59
(k 0x40cb636b74f49ca429ea5a7fba48ea7298a5a5bb54575023f8e29c92a5fa5a6052d4e50b07)
(k 0x899cc7f28cdd49ce72269bbd4139a0d554f8da5a739f68509fa6e268d8fe38a4ed511b39ade8aabea9a9eff)))))
(b 86
(b 162
(k 0x46d2abd2b49d22c46ebaa593d5262aab0798a8c26a8be14a229095a9b)
(b 127
(k 0xa71b4751309cadd078da2a27ee74e6269b)
(k 0x53254bd1ccad03fdfc76a322c16ee79ca6c455564aa6674a42a794f5b9022833953cad2060e85089c85f65b9758d99a989373362af527a26c7389a5a4096e2f54b4b60e102bd2562aa1)))
(b 110
(k 0x3ea8c3b53a50a3a51a2e7f0691d90a0fb1dab4a1488fa519cc708d67ba2e7fa966ba2c6b9ee81a568b9ce7f85f9f475214790911a9ce6e1c26b1378da967328e269b)
(k 0x70a54a30f53087a279929b1394d95e469024e91617c691154e9c4853dd564a9aa7f0957a8de50b0c50839a7269215367f95a4a902bd)))))
(b 127
(b 111
(b 98
(k 0x13901a8ce38d57231b5cd4741cfb021c6c73aaab410d4319c8ea3ace26c1920c437f8e7495e419ef655d7b1e4aac6c9e17d254ad169f88dd25554b529494862bf491e4e67d)
(k 0x52493226508a5a5a8a87699636ff24d3687))
(b 105
(k 0xc98390e4e8e69b113475255fa72769f6aaa1a972622493a0c23b838e66da7c22c6b4747320e5ea5854c5d371423e91643c94fb8389fa6c432363999e219ae26b5)
(k 0x1c47d04e4fb1345d151956a12f8e9eeb50a5c756b1317c7198833d4b5a9cf131ec8b1fc9f13e4a4851cca95ac1e4a6d926a1)))
(b 167
(b 99
(b 175
(k 0x1410654981a9fd9a548a96ba83552541fd9daa8954ea266ba5b3d)
(b 205
(k 0x25f1d3351b6153907d668b23c862aed552d226475398baba9ba1a96cf44b62e97a2731)
(b 193
(k 0xe7595291fc953342ca911a892388ba56c944b4a9b28e2428ba3ccc427e7f8693353d5d89a568b8e71e55d5c4912753328d2b3d)
(k 0x27f3d4a49509fca5179ea368e8949fcd71f53d645652b64b5d4c49eb125690a54a62126352a45d2b48592a532d))))
(b 92
(b 111
(k 0x1ef333fcc345d2b19c45d5aa7a72619bc1cdd6aaa52a1814c69188d4ad9ca2a9f2563e933a192a7691bb59d67f892c852d2a5014e68e2374f4acff3aebe87)
(k 0x5ea7aada547d184a3136759251f49b5f9214557a8bb5c4e4658da5692ab630946ad))
(b 162
(k 0x1c49d4550ecd2b4b70e756a6cd701da1d2a3895a4e936b50734a8d63a936bd13790a5a8a91b30a92a1a5692917495d62a2cd20c9b2f47d1364391639ab52b97876d452d4556e9f)
(b 148
(k 0x2acd6459465449520c6b1c5153fb3443adc9b)
(b 85
(k 0xb71acdb56d547d25aa1ada909d60ff2145541aab5c1d72197a72aaa868ea2efb22e96a029c9b7310d6329b6409f63896e2429c9fd434c52a10e7f3e84db247d36d5b25)
(k 0x8dace7d50c2dcfa6ba428a93621c9d56d544e6273107f6696e6b83eb34adaa9f612b39326631736c262713f97e6d9365b89c9fd01574bf3e92a6484bb247d36d5b25))))))
(b 132
(b 183
(k 0x5dd3f214bf30c9fa84bb39d2d46cff08598a867591650833916956184ff1f133dd2e7fd2c556264f9428a92e3fa6e7f861cad1525c7f2fd6b2b63693)
(k 0x930979e8fa3c9fe4d90a4995b5523a37a9e8090a61adc9c841b0c26e72bb8692e49a428e82864f415ad3f53cbb486267fbec4a9764d9269e8e27f8ff5b99a2745122c9f2dc9b30c5ba4d4315))
(b 162
(b 175
(k 0x142b527a4aa42bd26cab2745093e5593a4f49d4a9aecd46c29e5e9d4f245a366792a309564d93ab7)
(b 178
(k 0x29273ae9532f12b4856a399264d95755024d5b592ae6ea3c949d1174ad4f4f90e4595615554ab536b7)
(b 181
(k 0x4f926d7254444eaa0aea30952ad1254f95a4ab349d155184f24e99ab7)
(k 0x27d6e7da7b2b4942dd5a9e93b33087a7936aea5a4e8969cc9d56cbc0cd35cbce65693a13a872b4bd5bc740febd26e5e27d6e4e8ad2dcd72849b2765b17))))
(b 142
(b 99
(k 0x46c65051d74c94392f132bd2d27417d1649a262272b45d06c303c9533d3aa368e93ab7)
(b 111
(k 0x10e0a7174f9467d50c274faf507d43a144e69e8e811d87558ba4ea194312142a723ed545349e3693)
(k 0x10a5dcbc92aaa409265dc840d6cf498932ed554d93f1313324dd2909ea09388afdf68b95210651cc49b1f4ab09baa984484d25a956679ac506268b99e939293aad)))
(k 0x4948a9862493aa12141ccfa4d8909d254a7abd4552a0d64daf4931214bcd29f28c2eeaa928e6972d5ae1254f9a45447134a2a972759a2bae93ed1746d254b51d14f25e5e9e94661a364ec554337)))))))⟩⟩,
⟨⟨(b 142
(b 99
(b 104
(k 0x91a273515791a8e95c9489a4686a1ea990795ce441d47298d6ae8fe39ade2573d9babf1b0ae167aa934c1504a62d8fe41c9c4d52354e6e46a868da569da0715)
(k 0x46d2539a2aaf2aa247154e40f26f158e647cfd364186ecd51b3d5392a5154f89faecaf5055d4e5154bc4c4fcee3f90e4792e46d255788727d528ac1c1ad1e298ee5d906c3))
(b 113
(k 0xaa95e54a3c9507f2c8c2549128aa6cc3)
(b 155
(k 0x24e8d41c9930cc1121304d6b32269084b93f3f8398247b021418ddd5814d483c84ca26521035cfe3690c1d66ad)
(b 162
(k 0x28e9e88f2ac9f83abf1b4d5154ed3719ea7a52496067ea0f21)
(b 183
(k 0x47ad52141c9527cdb26c8d30c709363e93e46acc54cceab0d72146590865559664b9b6ad0bac6d694ad3983956a9)
(k 0x83a7cb32d4c32728aaaa167394ac651e531839824686da26af2b4ab435294c5074ad393bd04a9))))))
(b 132
(b 178
(b 113
(k 0x2a4891f6aa7fa5e9b254c30a362897a6d3f338979948d548f28f)
(k 0x83aa42aaf74b901518aaacc67405615342cccf15a086592a143067f4d89498495cbd3ea7abeff0975498607f4daa4852247d1528d1e53ec7))
(b 196
(b 113
(k 0x62a3c33a463fa6cc710c79)
(k 0x899ed4948c4366a91a9a8383ca7c9728ca53bd04a914189a424d91e5498660bd41953e3b8fe4392e51a460694b93ead294b3bac944b8a6c4c6f25c792353e3b8fe86a46c7))
(b 205
(b 70
(k 0x41cca3ca269398a5991aab28d2512f89a4e91a4aaf2242bca34792a4d912bb)
(k 0x4c4f549431556448c257cd5152cc2566a3e9ea469823b98e61912578309948d224af2cd3e432ec2269f5792a6093659976113af97687aac9b2ccfa79))
(b 79
(k 0x4de6a83c8425eab3f93f1502a4feab25e2a1eb2f4f54d4ee43870448c2c75487f3fc5ae4288a26f5558629528f5d96775)
(k 0x4fc4d2b12b4f91f151479aa427f82adfe5dc851597a06ab85da6d5725cc72cc8791817d568f26495224c727cc12cc9721e4e2a7134941769b3f9ee4fcbec667)))))
(b 162
(b 104
(b 178
(k 0x41e7a98a4757043b036583a7ab5a4291cdc27f1e4d8de5a8baa6c3b31cfe47d1c679fa90a92aaa032f)
(b 124
(k 0x9b91e48d3b4bd427f)
(b 205
(k 0x2be732468a891a5ea11c9c295866c8d074bcca7f1421239ba5697a84fe3091a430abc956791a2aa18c19799c9aa5690a5e888bad4c8d4bcaf2ee4679)
(k 0x13b3fc541e65ea184dcfe793062aa3dd5012569da2290a4b63))))
(b 98
(k 0x5d62a7acdd3b43d11375014a5470b3c1d35496a26ea02abcbc2575710e0e9089b9791e4bd3751d4963d5f399c31b)
(k 0x18246ca533c8a9e690a5eaf3f95a5da6c0e6af33d36629823c8ce8f0a9a56399fc4390832a1c811e4a51cc8f2b4afa8889264952568f2b59e4d8ab9fc3f552979ce36b5)))
(b 137
(b 99
(k 0x4d52e7323c3faecc11e4a904fd769727e6b1341c21a2289a4e0d691a4f353c95224683c953d1e636ab)
(k 0x16a9794b354953d48448d254aaac8d264a32bca9092a5d1357931484f546d255aa7a838a8cbd235051349d1b0794792a40aed56cd30c4bc858aa0ec1))
(b 117
(b 167
(k 0xf54f94412b1b28aad4111b5a946d714f5192a339362ea9f334817aacc4bcaba098e4d9e49c8a225e8121eea3fa2a3c91b23c9b1fdc2a1)
(k 0x28479264f511ba09274ddea88a4234a1f75151a085093297d05297aa1e2bf413ca4355055c8d426391346d3d23ca10ab709365a8ff2f30e8315))
(b 107
(b 182
(k 0x2c335508f24c9523ea4aab41cf32248335c63aa28d89e5d9ba9b0996698e418ca4dad41968256a6a419d66b936135a89951341d420cacd26d7654a5c328ce348dd508f23e95211a671e5768f)
(b 192
(b 113
(k 0x1153348f26c455424491e4da5cc7)
(k 0x25d2526c8f083c6d2e9f9ba5191ea1484c730c8a84fcfc9b20c4d93e792ac8d639071e5426ee8489a2a8da9e2a29fc4d1b5092746d8f5f1563ba9e214d75a95acf))
(k 0x4c4ad494d746c484ca81a2695b1ca8b4a8d8f214535ae92f4d62aa1)))
(b 82
(k 0x27f352acb32a42956a5193646d523bb5c4f80ca9baa8e71b4ad5291b1c28e2a3e92f15d86c8d154ac58e5e95a46cf1a39b9371b5593909f638453da5eae94629c6d52a1)
(k 0x97a7c612941865e91a428d9413cad463a36a9)))))))),
(b 112
(b 104
(b 143
(k 0x568e6609ca9911f2d8da7296695166892443252a52922598911195a1d8ee15866a54b687)
(b 161
(k 0x1e23fb3c7c285e25f9cb4740c3c616839eb57)
(b 179
(k 0xbf284ad2cccd2ec5190ee305b4c92a43b741e2234490e6e932e5)
(k 0xa18cbc4f50c9729ba2b9c65f84ab24577a97765072a55924897e6e8216cd4a912489a5ea23ea296cc321c8908966acca31c65da45e341))))
(b 124
(k 0x39626912040ec5383a329529623ee942e0e89a1ca50b5bf626166df35c3696648b945290ed583866c2c59b5502a71ca52883cfc3957f83a266bd1c579fa749af6749d4273)
(b 164
(k 0x9508760866a455a6b92a1aa77539767928c41c231ac4aa265b4850e182993990751acc30de2318b6538d6a597f1acfd3dcf142d4b49d8f39946a1)
(b 174
(k 0x182d54e50b375255ac4fc46146872449537cb6b305f9dd2a51b5c08daa859ee65d774755f59cf79fa4ea1)
(k 0x52c51b0c85b6c36d57518859f6718cccd2b4db35ce63bcec59e42599426189939946494d721db727)))))
(b 142
(b 124
(k 0x1d25b29ca10b33554e51906568a3bf50b50c1c285667e874c2dae569de5da04429ae779766a94e51adc2950644922469de73)
(b 184
(k 0x1b7772d8ec2846e0b67d43c436da0d670b730522508afa0cef2352136d676a97e6b9cca7)
(b 194
(k 0x2ce7320cb336d0b55cab8e606906c70b36da42639825b9423588d4bce65b)
(k 0x1434b4bc50adc6bb6c35e5e859426aa8c2968fa5e50ddc8619b2f42cd551887a62db35ca12ddb347c5de627dabf2f2da0c73))))
(b 132
(b 127
(k 0x39a94a726c14a5b6e9762ae51aee1ba94dd85a0c0e7033a4f1295ba9487895a5b7ea325182959a989be609cc7910cc30cd60a8ca785a343e91349d1d40c9937ce65381f64efd41d0537d46b3)
(b 118
(k 0x1c7272167ac0c234e3858b65b9ea6c9e2a331c6b085c9dc6789d2264954c5ba83)
(k 0x11a7e982cd2bcb7364df38c8598e10b41b34a32dacc40d0a41841a4495294b32d9d655b74488fd49423adf3f5d70b20c08d564690687bd5461f90abf)))
(b 102
(b 124
(b 127
(k 0xa30877e91a32ad652c4c0d68759942489de56c1c2ceef3badc6f9422848d2ccd681)
(b 167
(k 0xb350bf4a51b4f12b4ef06b599ae51a1421d9a5092203b48a55bf0b0a185897a1d660d6a10ed0a22685b7d5543d22e5)
(k 0x6facd212acb72045fe268fa96b394255a447da14938729b4912cd21408915b8b59b491559472d)))
(k 0x10b4ed2744d3f142779ae859ba598a3c2d2728d2f37626e13c4ab))
(b 202
(b 127
(k 0x859465b057584e92eb0b398bf9cc5b57d8f9fc4c42c87284b6166359df6706c284aedd3c50b399470304696d1f4190e2854620c2ce2661902a1224d6cf)
(b 117
(k 0x59c4c9116d773acc3085d7cc92fd414e5d697a06a33847897e28e73618566eaae2ce23519c2ab)
(k 0x2cd9e5f9fa7795a6488cc706ebad131ad861caeb40d467082cd42732449528d9eaf16c16eeeb3a16afa7e30ce189a3e1865b28d0b2ccdd2fdd6e3)))
(b 212
(b 127
(b 62
(k 0x2355a20ee53bc7bc2cfb509cc60a8c0d091113a3a4e6ea84e6b7aae49d4683)
(b 72
(k 0x5b216d98a141d9e4fd3d42e06730cf5094ac30a12d874ab49b03ea16e99fa849fa34e713)
(k 0x569ccb7224ef33c870ef5b982a3029b0cee40ace42ce67b946a111a6696e518b208d5b96c3a806468227308a25b0d4283)))
(b 137
(k 0x2dd1ac92152f1ccbf41cf12262da0e17acc2ad7e97a0e17893a85e259a16a30732d956e10b63b91a8992a558d6568e69383ca8e93add0b1ad06c3)
(b 117
(k 0x234ab37435acc9110b5f855bc457599cc9b0bf55a4ee10a121a268191a2588d284e614221a166b1dd56c304cbad868396e2ac5fa1611b3978992eb38486978619e21dd3985bacaea3)
(k 0x2cceb3bce13245647772a328899277b3c1cd9e519c22168361872b0ce128cb33c50b2fe3204341b0c732fc59b3ce183abc5b))))
(k 0xab0d589ade55860b265e81a3e5b2fc130ace1059bc5125095e859036e99a4bc835f9be7084767689d1c8ec0cdf6a9cc838839cc81485aa61a068fa5e4a956cf)))))))⟩,
⟨(b 125
(b 182
(b 201
(k 0x13ab1574c5324bd2dca90b154a8255aba5b821d624ed3d72930971fd625597a7d99e49952bb03fa54893249927562d5)
(k 0x2ec08d5cd3d269993a4a8b92a4cf5dc84c915e5897229e9d325527b97a7d99f310b9bf8649737f3dd625e8cf3eca92ed2a077a7aa2b92bd3308f67b54bd2ed6f29055afdb65892d505725e976f3))
(b 187
(b 176
(k 0x9395248a728325c8d314cd3cc94adcbd046ce56e6fa52b9)
(k 0xb6c0d33524b71535255d436529da4c0adc9e527f206972e5626182728d94a7cb95bb5449d5e52852ca5222952e0ff034e93f4e5495653127552c7))
(b 142
(k 0xbf334af2e4cf2a427317469528e99e24e9db54a933d174ccab94a42b710d4ed566192e5296e27f0d4c4a9a7f2945d52c7)
(b 132
(k 0x6ac6d333cd035552b484152b7326661274690eb72c5aa0893faa58f292568d98eab9f741)
(k 0x13b90c352b51d5746c272b146c5c5251a5882c48d4ee731d33cfb05753f3b9582e68d5ba7cb1153589fe4e9999f29af83ed8eaf2ecb12e4cf4e48da0b54a9)))))
(b 133
(b 132
(b 155
(k 0xa4b14ab192af30cc712763ad2a4ae6a9)
(k 0x234af2a416e50d94af234a991a72c518a819224e9429c99225b6148d5f4115d38a8292a92638c74e5531d18e5898a969864ec8d4b4d524d5ea4a4e1929b49d6e2c4932dd1d0a14098ac72bd5329))
(b 122
(k 0x142c9524a94e4f5127b29eac70b52054a0e717435274e82865b294c54954cf445d26418e664912c30bb9194a9ca8257c8445d4a638a0ce4c950a46f3)
(b 127
(k 0x2d4f5314c711d294a15a92b3d2bc2348f2849524d5e27a94a854a5db0c0a52aa853d94a92b7)
(b 155
k0
(b 107
(k 0x9d3cd292dd211338e93349e52434f34868207f79a6cb530d2d8bc6424abd2ec955585daf56e176f72de422ca96af471325e723)
(b 177
(k 0x2de2ee931ca509fad62eafa6729097628e264d04b296abb1174ece933d4a8e833dd2aecfd654a527294755b84a56f3f13b79c5cf749ca4acaa0abe9da4f3d62861d749749d7693)
(k 0x1412845257ac52d51d0935e96ab716590a52bb)))))))
(b 121
(b 197
(b 153
(k 0x435194ac15f3b999ce5c9765ac5c2758a529765796b23)
(k 0x1f458562639422be629d4e458676988aba62b14799a2471955d6439d8ec34a41c54a4e8ea3c9ea4c98a5091a94cf428652091d5d5e52ca536157448fb292851adb))
(b 189
(k 0x53646af36c1cec740a4a54846c65235a565275426a899aad015352548ca957ca439d8e6aa4654986e9)
(b 185
(k 0xbb5898f5915e62b6c39d3655a1a54adc494bb0d519ac8b74eca1302ac9769b524cf32d442c2715898e6a836d1a515854254a949e93a918a16a98a1ea3291b81315ce95)
(k 0x8bb1d33284cb314bb2e454536a492b2336c52a1a1425bd45766389b354c70bb9da7b17ac92a604b294b17355597484dcec5b93611b272dccb512a295a2eaeac299a7a8da55eb19))))
(b 189
k0
(b 153
(b 119
(b 197
(k 0x142c314aa3244db48cbf274276329192aa4a5c48eae81a3a95a2eb9)
(k 0x5896e8d464af58416f2357afa9cad24e89fc5cc7575335a5398c99ea5051972938caaeb493aa499e54ca14ed334748cb1c8ec5dce95))
(k 0x33c9d48c4cd1a50a2e4a99eaeb9ccb1232851746ae42849d57a9224665c84af275765b98e39d4155cb54b4c73eccf36d4acd))
(k 0xaca74952acc317e4e92a4b9aa5cd8445d8611f57aca3b5109d6fa2a5ca722af174fd1b61d041ef3b335724e95eaaa322a49d2e4cd1066692a4d9525bcec7ba8266bec2e69eb3a869fa4f4933e4721)))))),
⟨(b 153
(b 176
(b 131
(k 0x9766aa2618c9638e24aabc64a3ab512a5290abd3145066ea88655456f32662bf)
(k 0x8aa62bf2dd39315330af4dd8e5b8871fca132eae9ab251d38c2571566a824a96e5f9c648a3ab5344639365b9c64894257850a8c9127456d0a5a8e248acd9a2bcb92f43ad5b3f9225bacda32d))
(b 190
(k 0x2fe6219a97599266292b23166167234ace1274ab669c63456e5ecb42dd2a5995e3f94a499a26597acf15e5f97a4aa5e62a3ad904c6cabf2ccbd7192a12a776295e5945ba6ea4c8c955050f64a6cc7)
(b 120
(k 0x56d2904549b599fe6e9aa3a6ca9e14fa59366c9fd199fc353151d432d52d)
(b 99
(b 131
(k 0x246af314c33251d4acb5)
(b 124
(k 0x2d6c9137b5a7aa79c2a1c552940d1d09e9fe5e2dcc95ad419f85fa7863cfe9fd75414a57b30e6f0d0c5c896e949663a90a4d52943e9e98895326832b)
(k 0xa0b24831c4c52dc910959196e5999a71ad51d246a09c68e96f2d)))
(b 197
(k 0xc94753718a679366cc34cd0856c9366d9626499b2b)
(k 0x2dce69fb3c2cd9e5f94a6888eb3d2d5bcacd90b14b4fe2dd0d2cd9e6c857b352d2dd4916ea4c34d93225aaa26c97a6896e948335665f92a7f2d4d9a4c8d0b4f))))))
(b 137
(b 111
(b 103
(k 0x55d2a68ab33d139484b37aaba86a3a8b8a7a72afc6d174b51d50d8495a669ba1aa79eb49)
(k 0x50967614756d1519c84a967578caaa8ba3a9089cbd55d296d545ec224297bd4b312a59b56929b1424f850ce521978aa3ba3a2c2e78ba466a94ab5))
(b 99
(k 0x2c2b310d598eaa925b512d51d0bd5496a3a8cb390b364842ac4b32f6ae9c885475395a92b19097db6469996a5f9b294a2e2fd395852f45e3b31)
(k 0x1935712f58aa4d1059a24b5588998e242912bf2ccc945d394dc652d3644e49b365451951d9e8599367a9a2b1364a9476925a834aa4933d52f3566295)))
(b 125
(b 201
(k 0x2725cc3c91832512b12f4b987843c616a97e64ac4bd4a94f14f4ccfa98acd392e59a7f33c33d26639aab7099c859a879125b832adceb4c5264c4648e686c3c4fadd8ea9)
(b 124
(k 0x12b4988507ab094f87aaa99a4e523b8da64add31)
(k 0x1610b75c8a2638f3395a49d5e5452cd1d5b44d225210c79c91238cc421eb721487a56c74ce5231d0f0656396234b351d24c498ca63ade720ad9fc878bac4eb24d2919a44a5234992c74be62a9)))
(b 181
k0
(b 121
(b 189
(b 99
(k 0x2b836abcff572829bb3cab9563ea728bb645962a4f8f79792aa9)
(b 123
(k 0xd9525155956b4bd4143c8ab1cd516a63acaada6e4a8639a55317)
(k 0xa909b5f95e5489f2d4a9639f54933cd9054d6e2e6d90a16a579b3572a58e80a242a50f2890297a9218ee95fa824cd2f48d176c99e95)))
(b 123
k0
(b 177
(b 124
(k 0x869feae47a824a90e0beab2dc832565ea1)
(b 110
(k 0x2248ba8295294b3)
(b 96
(b 208
(k 0x16e952c4bf504af2943d52ac507a9fd2a0cef55b8fa63912103595057e5447f579945b95eb321a39a822bca50455790252994fea1)
(k 0x5fd050f101579022885152a84b7151588f55b97e2fe823556749))
(k 0xb36d9f4950956296640912b1))))
(k 0x67994b52a40a986acd4150854cbc2ccf6d92d55f33d2b3d1ea5b90aa8a8259d243e8ca5099ea49522ae86a47812852b0f))))
(k 0x4aa667f0b767a4c2af0d3fb1d173d40e2c53e9322c90207f7ad5d4912e7a9c4594d9425b839a84952e59e073aba853f4bc5926d6ad5)))))),
(b 97
(b 117
(k 0x11a8f1dc7904a8feff648791fcee33871769be5d9eaab22c455569f)
(b 107
(k 0x658aa628e9be9ea5a87aac8f141454ca3c9c254a7c22a493b9da20e4238a624a9c29695297)
(b 113
(k 0x59e2a55bfcc728c97)
(k 0x9f1d53d3d48d4b44c5413b9b64a9da7a841d2a871c41950e95c55fe4b8454ca7f3b498aa4772258e96aac8f0b68c71de6250b24ed839b696ab4257113b48716c773d4a34793eb7))))
(b 121
(b 117
(k 0x1223cad4a111e39889a34953394210ea15d471254f2ab0e24a9224491aa3)
(b 132
(k 0x19ca123ca32ec8d24487254c723612f612464aa8ab49088dd064a87a2a88aa24a89799d1b8388aabcf2ab)
(b 162
(k 0x67ab48712b83a2a3c9528b890aa52f8dad42831525f114c50f1314866e63c6cfeab)
(k 0xf33d154972a48dc94a8850d04aa35a431533c24a91559315495a0ab31544a32ac8328427e7f4f9252852e5a9526533d5f07))))
(k 0x122b52ecab8aa7280a5a5bb3c63a423aa2a27a3fc84d74b5fea92b49728c25c6a0bb4bb84cf8a95a1472d33d074c6024a890a5552af0871e4fe26ee1244875196a4fb04db)))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x2004c0100100000000000000000000000000000000, 0x40000000000000000000000000004000000c0000200000000000000000000000000000) ∧
ClosedState 279 (0x4c0100100200000000000000000000000000000, 0x400000000000000000000000000ee000000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x440100900000000000000000000000000000000, 0x40000000000000000000000000206222800e0000000000000000000000000000000000) ∧
ClosedState 279 (0x20004c0100100200000000000000000000000000000, 0x40000000000000000000000000086000000c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x40000400040100100000000000000000004000000000000, 0x40000000000000000000000004040404040c0004000044000404040000000000000000) ∧
ClosedState 279 (0x400040100100000000000000000000000000000000, 0x40000000000000000000040404040404040c0004004004404404000000000000000000)) ∧
(ClosedState 279 (0x4400040100100000040000000000000000000000000, 0x40000000000000000000000000000404040c0004000004000404040004000000000000) ∧
ClosedState 279 (0x40004c0100100000000000000000000000000000000, 0x400000000000000000000000002ae200000c0000200000000000000000000000000000)))) ∧
(((ClosedState 279 (0x4c0100100000000000000000000000000000000, 0x400000000000000000000000002ee200000c0000200000000000000000000000000000) ∧
ClosedState 279 (0x80004c0100100200000000000000000000000000000, 0x40000000000000000000000000004000000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x400440100100000000100000000000000000000000, 0x40000000000000000000000000000400040c0004004004404404000000000000000000) ∧
ClosedState 279 (0x800440120900000000000000000000000000000000, 0x40000000000000000000000000006020800c0000000000000000000000000000000000))) ∧
((ClosedState 279 (0x200440100980000000000000000000000000000000, 0x40000000000000000000000000004020800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x4400040100100000040000000040000000000000000, 0x40000000000000000000000000000404040c0004000004000404000000000000000000)) ∧
(ClosedState 279 (0x202440100900000000000000000000000000000000, 0x40000000000000000000000000004000800c0000000000000000000000000000000000) ∧
(ClosedState 279 (0x400400040100100000000004000000000040000000000, 0x40000000000000000000000000040404040c0004000004000404000000000000000000) ∧
ClosedState 279 (0x400440100100014000000000000000000000000000, 0x40000000000000000000000000000400040c0004000004000404000000000000000000)))))) :=
⟨⟨⟨⟨(b 127
(b 113
(b 111
(k 0x272fbacacaa52750f2bc9513794a5e23cfb436320a35d91a1e9b)
(b 118
k0
(b 90
(k 0x4fd2ea5274950694acfe73972868c6033cfe5f234ad277dac4d913f3ae4694a6aa1a8e9da5618a80adb2397a6e9b)
(k 0x1238095e9b43ceb33416a9d3eca5589166792a6c8abc6d0d32c5452e4e9029cc8d3715d372f07d3f92ad1))))
(b 109
(b 184
(k 0x25cb932c9496e689b67aa82b0cb468a3227a97a04db9495e495fafb25ed91014e9423992aab99a92ac210eb12847d1ce5e2a68dca4d93f5b610280ac4c7689fc3f53ab5)
(b 178
(k 0x2927f0b74f90a4dd756f364b51b21fd0712f55cfe57b6d364096e6898e5ab2441cfe5ba765aae420eaecfd2d2e4fe9d9ee31d6a09597b25b251d2f13d64cfc8b42d3697)
(b 182
(k 0x1428b24c41d9e97897a1536872bcd1364324734daba49972689fc50ad494a7623a924bd297d897b15365a9b297)
(k 0x2925ac1d2d8ccad2504db15413f5073d41fe76679f65acfc627032d8ccbc5b65e92a7a6c9a28381ce6f014fcb150d074be5213eb925c9d4fd071624dcbe5b0d))))
(b 101
(b 124
(k 0x12f05a9ce0e478869cc8f4bd8643a16a1344eb26c9ea5242a4a9684991f0d142fd43cd19c972b7)
(b 110
(k 0x9713ab148d2f1dcfb30c4d2249b23c0e50685b340fb293cadc1cd3e0ff2f2debe939faa1)
(b 131
(k 0x97324a18da4ac3)
(b 159
(k 0x15949d3b1396199658cbd5d42c187414e652ac8a8abe3230cb73465b0d10b57a4e5ca5aae8b93167323)
(k 0x50cf52f23ccb3142857209cb14fa509fd6247cb4c72dc07f3283f8ce65204a1abac5929d830cf50f2858a9698e1e4655ba6cc3)))))
(b 97
(b 110
(k 0x93915ea7e902579f4890f597a0e94a827e92b93840b24278d3273f4f220e693f4af4bac41e5ea57adc57aeaa1)
(k 0xcb59334a14bc7136ccb23c4f92f2d25691a5e48d2e8da5a4aa6c1e53e1eb1b48d0d2bd36b7064c1e7e958ea409c209e9f1a4971676598c0ea7dafa922a90a3d9fe5a21455d02c92bc974dac4c3))
(b 121
(k 0x12ed90409ed726ca848920c873ad4927ccd31c2052ab12dc11ec53facaa489faae839fd0205127a056e6c9322848136cb710dcea02a0ac2929955e9b0996199a589364787326caf5ba16b5)
(b 125
(k 0x710613f9323c98a40ac4c70b09fc8f3e92a4b812385c05728f27c977dabc8930c969f65890ea4a72459724aadccf)
(k 0x4650a5a9b29499e4f9fa6592a61886a5ecf3acdb2c55e6381cd3e3c943290cf5095e5a936fd48d6edd)))))))
(b 113
(b 182
(b 107
(b 96
(k 0x25ca9054cfeb2b3a5ea88c25baaeae942dd45425e975096e33897558545e697a84fec9)
(k 0x2ac9fa3c83274ff3b02fd5ece46a84eb254b11f4d12f4b71426896ecf09fa3d212c59a3e96efb2a43cd9a4492a509563e9d615942a8cc92ac932f4dd2a51ed9))
(b 97
(k 0xb720488a52aca7e908c92dc9b59515a48c5a0c3c94a724366a4ee820a99c92ea09a446952c92dc11ec9aba86a3a822db354e67e9bb2a840e14bd05392dd1a0ce7094b41564fe90a6acd)
(b 122
(k 0xfea1264892a4cd4843253654a4266a041469b649665c96a4590af3054a6d92b7)
(k 0x16edd2841fcb15596e5a92e449416ca02aca426887996297284b52dc25e7e589468f3459ae708f879027d88d3cd4212eb11fc89254a10be3a91246a3d9a5aae52f))))
(b 142
(b 123
(k 0xfe9d11193bccd12dcb509d88a06a0a1a4bac44fe369084eae4b19389d4d537506568f)
(k 0x4daacf323c892bc4795657854a04af4dadc678fe0c35cc447f23e56a9a7e2f9524ad3b51d034fd1b4d92ea11272a51b4458e47b44324ab8da2ab3a4ed9))
(b 177
(b 83
(k 0xf54a5594d459deb3b314fb276ceaba6ea7e62c344ec9b32cb5649f72f)
(k 0x46d2f225374ecb704eadccb1fd2f62bd4b95742deca6e92eaf13a24f672dc59e4e95a76ca0feab2de724b9574ad3761846a3d1133c13f8da748f649fcfb2d65ea1))
(b 122
(k 0x2732949d210f758845543874da8f2f0cd4e89ca6ccd97a2a87d042858651ab2b393a79a1693a4337)
(b 192
(k 0x2251eab2743cd673f9524e92ea10932848d28cfb6199e549724d84eb349b0f38688aa8e5e5ca84fe08566a8cc3274143653f936c9136a911ab94788f284fb186979e690b64eb2a497a6d2eaf)
(k 0x8f19286a4e4ea367da84d12bd3b1424b96224f674acc92351e4eb34b5))))))
(b 121
(b 132
(b 169
(k 0x236ae81ca494a6e2535727ca32bebe8c949a0cacb0afa9b9e69aa628aa9a92a928daaa8ccecaba760e240d351a5549d1a44d5499a0bdd351fa107ba6a6d8b57ccb2355f23)
(b 155
(k 0x9cc453f14f57ca95454788a6eb1aba2225493b3908158c64afab8afc3c8d4dd419fcad4540c3169287855d5cb72bcb14695f549b22c519505550a0caebea3a768caaaab2de2327)
(b 120
(k 0x46d5e9f11b88a4e95aacb316e958fe5296681a6c1bb1b4b9869589fa57074c53740d274453ea9)
(b 183
(k 0x2bc2bcce54b6535091aa49f30cb926eae8d9ec9493654a2212b41294a9234896cdd53b)
(b 103
k0
(b 197
(k 0x1c466962449325292a55c449b4ecaf07d4b95e51a46083311c4c523c4b96412e595b65e655591a52b642ae229d95e93855c454926caf31651b65314ee4677)
(k 0xd94d52941cfd234234fdafa5eaa96f11)))))))
(b 167
(b 99
(b 103
(k 0x5949f11b559629792e51d7ccb48d0d0d24f8ba5192e479966511ecf25e8da469b8b2c0d2f53e721024d9fce7ab861e7b1b32d2f48e7e7b)
(b 124
(k 0x1ec7f21ccb26c2acfe6594455e469fa5e9590f35)
(k 0xab0513f8514353715d3548eae6512328846cff7748d2f4decace8fa9a9ec504e74fd4f4dd398da469a91248d1b3cd5ed91398da069aa46978abcbce750d231f4cb2e5634d4f711)))
(b 120
(k 0x27f294dc3b9122bf39739b257a8a2af0f45531514ab194b33fa6f2b27e9b92e888866c93609fd550f37aa4b573887cad3716d19552599633f53cff1b)
(k 0x1fab52229796a57a36cd434223314ad1b669368792b41088ac49f4a4af52541516564ac9d2be5e9aa6e314b72d44fe7a5ba5257936a936636f5)))
(b 142
(b 99
(b 124
(k 0x13741919faab3cd0d2a4b32bcb7)
(k 0xa0aaca527d0d156d92044ae766ca369185050a43aae235f24e50454bf50321b35ab823556f52bd414367691850636ab455b2652ae102719d9fa5491a2cf27889b27b))
(b 120
(k 0x44532ab0c3186563992e9faa4b72945b95e4dd67869e69b0349fb571ce569fa82578b71cd3d939e6b5)
(k 0xaf91bcd3d2a4465eaa083d657574352746d56129409fb575267a2af23445e6b130cd10655d4cf92846d3a8ca578113a8daaa8d2ccaf7a9a2b7)))
(b 122
(k 0x504b50f35798a92a22b12a4c33d4153292bcf592adc4bcfe7996eb989f28d2f1469b24697d7c0fe815c93679941979ee7661886add234bcf330e2225e91a7a9b3cd9ea1)
(b 112
(b 99
(k 0xfb414dd5f1ed2308da09026285047f47a463191b3d3d8919febf3b0a51a49f236ea3ccf691c442ae4640d1e57a322b96e79a1acf)
(k 0xd1ab9ea8d07acec8d9b88dbd4af4d5113ce82cd0469dd119284ee4f197a9a2b7))
(b 107
(b 182
(k 0xa093a4d9dc6925cb521423e4a58aca4dcbc4ba8258aae928ab8efa14dbccd12dc25e76ab91a6c99e0cb574945966a6cbccfea1)
(k 0x7f9da1b6757c1429b3fabf2f33c55c9b61e5e798ab42c773d49b2dc06351ced2f3f9b26190b47897a5c8f3d93ea1d084565ea131cd12dcf3af81de5e66aad9f37))
(k 0x1625b8caf54d5414450b3143f5564698640a84236165590e5192e5a902629362ac8d4a5115096f23)))))))
(b 125
(b 120
(k 0x96abcc3444dd2744fd2e9393edb09d559865796ee70fe40d2b1fdb6869860a4a4c7f9fc6d2940cf70ff2b2de0e12739c340fe3525e7f1b4452b42dcea9)
(b 169
(b 182
(k 0x254c275abcdb3148f2c423d5e3ed5754d7a0fe8121d6223cb325412f4134a349d66ae4102b92bd1e09726b1435abd9a499d62bc874aca527562a9)
(k 0xcd2769ba5681ae495b9c9da36738abcad3540d524b966db))
(b 92
(b 211
(k 0x4b55e59af481264a9026c8d524a8faa49f659ac4246cf1e81c6beb927e95b3cf27d87990566b7)
(b 197
(k 0x4b69e9ba8ab94fd39046cad72b13acdb058cb499274955c912579d727)
(k 0xc5079c8e5abd3ac8f2749533cc32a443a560fee14fd2b91a1ab112148d9e4b448cfa873f4f3234e71dc2a4f24b51a67a3d72b7)))
(k 0xcd39c23646888c5235624a82acaa8d086c9e2291a769d2bd9ab933cc3))))
(b 133
(b 132
(k 0x26f214b5354a51b15d94a2238952b32c44eccb929524dabc12d3ea148d589864c9464a93a3b854c3cb36395e24e88d7d034dd2d4bd297aa32c51254f93297a52495fa409526295eb7)
(b 122
(k 0xf52a4b12bc852649b3144c98a4b53d549e6c74bc5490d4f5234e89b2a65e4e5e667986a1)
(b 107
(k 0xbd2dccf4a4f357c5b8bd1e632a84a93d74224a734859e4dabf3721aaeab297a529da4f190f35eaba678215e646af64a1354b57af34bd4323)
(k 0x2528d1a5115ea84b71013f96e408aec44814d4fd499354a527444fd0f6888c65aa754319364f5))))
(b 123
(b 97
(b 155
(k 0x9bd5cafa4327504711fc4ed731b4bd0729281a56af856539b2c1d3b57d318da5ea915f46e56988b91495cd04cb1ecfd93a5f11)
(b 120
(k 0xa51963992e3f8f65baa463)
(k 0x293594d5734ed2d107bba5a86c4429622628c6468c518d2d12786a34714d53b5c84397ac52bca516257a347142d042bcfe3191a29ec53f552a10a4c8eb20cb91aa66a15757c8d354ae830b)))
(b 109
(b 169
(k 0x14679b16464d059e7723a6a4a95a627aabc98a5741)
(k 0x6cd052157441e42f52c4c70b15060e8898f49494222db484b742873c84af7aa34a10b996a826586b7aa0e1fccb2c4976388aa370750bf412f4bc1c8d2bd27222a13f69e8692763a42f3))
(b 101
(b 142
(k 0x3ccb533ca1146b12dca912ec728216f79abd572c64686a370b)
(k 0x67a14a325cc72a424647a433b85abe97a4a96839c2d2f54a0e20e854dca167abc46946798ca85916cb1629a8614d6162342469757c2cc727d52db))
(k 0x1410a391c2c694b4e10a7a8e225aa6a4b9b21814b5472349c97364cf4352157a14c7021d57415c98e50854a860e95))))
(b 119
(b 97
(b 99
(k 0x504631ed73110ca7f03d88a8f5c97a8d0a31ccca3da6c2ca5303e468393741c8f48cca29e8f1fc8732cf6a9)
(b 120
(k 0x54a5c0af0d54a6c9318c3596643d19434af3e9d6799fc77)
(k 0x216a92bd1e3f87aae44ae164baa4933eb6c3d62254a4696888bd47f43d3d4b4933e9e6bd172968ee5790ab70d25797aa08a0c6d194adea3b9269b)))
(b 109
(k 0x7d28c9725412f4b9f5b741464af04bb6cfa7992a205075b9369308d9fe0e6596e5cbd40afa6997234adb68cc2c5492e4d88ca5b0736cf34541f633274acfec7)
(b 101
(b 169
(k 0x8c9e6b930ca932c55e5643e468da3211ea92e4973ed5edb)
(k 0x4bb0c2f4775c937619e697886a152f2bd2d8388f28c8d30c953cc7d1dc972e5b74f12ec7142499b6579964b88da729332d8650c852c4773cc951e65e8be3ba0e6583ba4d864ba857341))
(k 0x142c32164aa8c4ad9e24f0d4ac55e83234dcb746ae4c7))))
(b 109
(k 0x2f4a112a0fa0e67d49c6c7148d7a2c896c6c0f71b33cfe49ca5114ad2f50c1c46b6ce7)
(k 0x11b39cdb3cc186c73cd2a5eabc21a7325646a4a81a5e3bb6d864da464282730d50c1c935e92909f8db6d275050d4b5393cd8ea5))))))))),
(b 164
(b 181
(b 192
(b 193
(k 0x2cb3d45cbb5041de665d90acd03ba8e665db6421e665da7eada7aa098f1d)
(b 218
(k 0x5ea7e5d8be679469b214ab1bcc32e45197242a7e4d9dc99952639ea3d5729fa7c2a6661d333428fd3a4dd18dea87)
(b 213
(k 0xb2cccc72a6bb0a3a983791e652b2b29ea7f5493e93cfd1d22e8e90aa7847b64771bccd3457663a741c76521666ac8ee2cb538b8b32dc9128ca49c67ea3abdaa5ea87)
(k 0x731dcb945ca48faac9497add48531c28eee428e61778d5c91da5acaf3))))
(b 204
(b 112
(k 0x48a14952dc5f0505232b3caecf505f48a466f976a0c5c223554b5233a50a504df2452d8b9ea87)
(b 100
(k 0x39c5f4b4955055b2dc5b9524a8bf23)
(k 0x53439fc8f2c421d624797a639493dcc75d4f31b3393f9873f14a2471552c855a98e1238152d620feb15496c1f67230cb517c282992bc6ec723cf7a5852d8ecb549a28b)))
(b 201
(b 155
(k 0x9dd04a92e5614b5274ac59ec2bf93b4b)
(k 0x2e527344536569da469fad6850d216651a44bf7198d749ee4c9a248eb20eeab28db29fccc4ceee66b12b5a4648e9a33682ac89fd354b445614e63abb166aa9529681bd868b26c59aca9c9fe96c7))
(b 186
(k 0x11117f2acb1a5cccb91dd23043ae49b28cd117eb62da85344cd1f53d4a8854e5ef410875b49527696f50de5a9654e4db3f936358ee4fa82c7)
(k 0x14156d4b0e3b2ccd111234cd273ba7e27f5b255277aa724ed530be4a91b232835b8b8a94e4272919fd2d2763cf453646a9ab67aa969398f5bd655ad234e66608ed2cfb593f49d4e58f31)))))
(b 173
(b 190
(k 0x26d1731d433ccb72ca35a734953c36d8e558db5653e5196e3bcac2567155a86a795b283494c49553db65b8adbcd6d68c2dd372b2ee4899a6cd269687)
(b 176
(k 0x13b1415ccad57455453cd3139d7356d27)
(b 186
(k 0x14d38c4e4fe0fe9d654c3a5b1caaa5ab1ad2b7aa21fcc331c8f15bb6acab52c6974f1729ca5a13ab52acf7334a52c4b930c8f2ee9741)
(k 0x2f2bb08ea7682afcc54f29e52cc7504f3489678e99f2d04ed2cc79884591f4ba79773b0bea080bf67a494229bd8e69c90f27))))
(b 179
(b 153
(k 0x42c8c93cdcd152ca5a4ec74f53915b62656938c4a56a1a141571a91c9e9263a7224eb94fd399ba7b411399bc5c24f375bcaa35a7ab2835a6cbd2c69691a7333)
(b 193
(k 0x1aad12ed3350414679a99ce8b942549ee45d1e2ed174cedb370a96394254e2ebc9aab3cc42a58f4904dea6fd999ab3d)
(b 189
(k 0x29ab793b33544b948c10ef5b098e5aa924ed2d154fc4dcc74cd52b7aa25ca2aa0843bd5414ce9743)
(b 161
(k 0x2675f5cd4b524596661eab2d2d334f656a4a2a3551552d3307fb98e65191e5ca766f614b4b097663a5aa59274dca94552d09b65d2dea2e73d5866743)
(k 0x1594ed0c5dd856924e9ba829f9762ec21e8655bd587a5a474905ba836d4ccf7a1ab69b861aeca95353f214dd52e929e82acb97a9425dcad174dd3349ec2e3)))))
(b 175
(b 161
(k 0xf5a5d254d4b56d53d395553d0ac98e92b08699e95663a9f3345c1def68bb5a0e651d0d554e40e69f2f53b6bb390e524a153d579e8585eb655ad4d2ee9737)
(k 0x1376343a58e5095e65d2ca9266b696e2f4bb0b9a5ce4a32a66e0ab938caf52ed410b9a6a728d2ce92152f55d5174e662e3))
(k 0xc34b5375053d3453904decb2b9caae93a7ea6a8a2eb6155d274cd394b662137549ceb798f335154f49d2d155aba5a9bce67afd)))))
(b 161
(b 176
(b 192
(b 190
(k 0x10ea94e493d2af4c71bc770b0a7426798b0ad7594867e9c84e9fccb534f3464e69b087d2ade8c93a2de6121a720c2a9234a12cd454c55d464e69f1e6152652dc871c4a1156ca3b8bfd956f59e72a3)
(b 179
(k 0x54d272d4fca9d74a9cbd5b514bdaba5e67eb7ab6a2d342a6b6b7ac65ee2aaed845856da3a7e10ea95e5615b6b297c6ca384fd1ec69f965186a64aa7a344b7a753f13b3d3cee739)
(b 135
(k 0xb2c6d454654d4bc3032faaa7b1510ab1959152c0d946f50636bf839a7ce126cc30aaa317ab9b5a5f2116d604c2b98e26469ace92aae8288f246a8db21867b39)
(k 0x18179cb496a831546c555e69ece4a2a7a5c95227b4f8ab022ab7d4f6726c9945c90ac08c0acb555344852f519734f8aa322cb6122b212dd914bc8534672bb))))
(b 177
(k 0x2b72118eaeccc9689edce664aa562c2c756e7e6b49d454bcb716e97a5a9998ed505bec32b4855ba2890b1d3d2de4e49d3d3cd5d565212de6765)
(b 207
(b 111
(k 0x22b3355d1b4fd2f44453d2699cb4d551453656b194271ce521)
(k 0x13917642a725c966455214e52250897cc5393cd2d38db5334f41cd3a58936ae9464c521429922b33d274d130d535b061aa4de27aa92c49f3296a0939e9ccf3275664f4c324d42c7))
(b 187
(k 0xbcbed153456513930aaea0ab73d09d9896e79ccc54d5b79ada98a731d)
(b 197
(k 0x16d3cd213ed2f4cd5b13f446da47abaa6a5f3145453e4eababa8aa433d)
(k 0x516c29ca7b2b4853f3ed330c398a720ff271ac246da58858df56f399edcc302b49659ca236195863b0e6290a8a050e2e735716e509223c8e36514f9f92a358a92748ea547f9cdce7ae7))))))
(b 178
(b 192
(b 86
(k 0x1819ca5aa4a3a2672d1c4b72fd1d4985ba6daa23b6f51d6b57deb591335490aa7a8321284aea8222b2ba79ab2f)
(b 98
(k 0x16b6b5b69094c1c6ca173b2ad7597a8d242942734bda3159b596b97a429b049d06de7aa66b1a5e2ab595052fafcac476560a949d64731ad39484df3f)
(b 74
(k 0x13f1cc7f23c4aca61d8d6478e22faac30c8e5dd4f47a5e30cbea311e55a5e5d952b5a422827f2ed3a9b)
(b 218
(k 0x39a6cc30fc6728c5f)
(k 0x63ce66397268a5e3669b31c3b5598655d3f384731363993a61e6d1e3f2665583d4ca3f4d9722b29b5e8bda8db326d3f47942618a7b857b4ad3f57c26759959c2a7a7e7f30d2657)))))
(b 201
(b 188
(k 0x15f4b50b4f10e588bf1bd3e4596670936d5)
(b 204
(k 0x2a51e51849d053b5909358b4427656db)
(k 0x12d172d54ac96a8249ab6b9b0ec7c9d1d1b6c1a32b5a733f2d2c3aaa9c8d15665a1272d4e5b7470db5f90a13eb124c8730cb9345aa5597624c2456e95a7c952a49d1cd8f5f)))
(b 177
(k 0x68d2b5152d282aca865bc9d214cd2f0afaaec7d39aa5ba5f3f)
(b 189
(k 0x1c52f36c9fa5f412be6fa668ea552d1b6b9ade93a9e39e5e28c872aebf5b06dd56ae5cd839fa5aa787f27ebec7)
(b 186
(b 219
(k 0x4855f5e4d55a55524d2d0afb6cfe73a5e6896b4f4e428e9f4995661a42c1a5f41)
(k 0x3d6b2b492f5a63a88a736129a1fe3a4998e6193e9cd7cadd05454b421c93a7ab699a5a6d9aaa0896a83472835f53d8f55))
(k 0xa0a5aaad1d4f57c476da9ccfce10b768ab290a8287))))))
(b 177
(b 188
(k 0x1a6928f4dd312fca5)
(b 218
k0
(b 184
(b 127
(k 0x122b123ca52845256a4fab62c2b15b9599b98e9d)
(k 0x5055b161ae9eaa0a43370a19badaa498e588c0bd4bb5b859dd45528463d855d2da5b98f11389114dce916ca11dcbb2dc1f4a25d8d2438aaf5039e0e225db1d3b65))
(k 0xc74ddeb59554bad04526c2a1a22adacea99ac5054a5ca967a9310b7c4a62f52eeaf65175afa6e749722634b11e52d66aed5))))
(b 196
k0
(b 127
k0
(b 175
(b 186
(b 204
(k 0xa502fcdcf2a32a4b71dc2350ea596e3bae455537a6ac2a5acaa4ab225ea13d55954ada8f079439b614d67adc8d159228dea347a4cc7)
(k 0x26ec724d4b55c17f4ed4d779bab26442754b372cab7564c7afccd2f1619baaeaa8b6d2d55524a9669265556152572f5))
(b 188
(k 0x3473d50ca0a7aaaa845866ef509b2ed419bce423dce2f8338be3ba5aa32c4b5a98aaa14479629517d377087dadd7f334792955d1f650aa76d1473750d0f4f)
(b 204
(k 0xb705aa3ccb1bd3a0dee1589262f9835b5593d5652dd0f4b4dc1e642a0acebaa8696ab229b2d4dde753)
(k 0x296d1ace29154b331d81644b0a9abd890d94f355d4da9cdc2757a4f91e2cf4d60d7d57553564aa5b98e09da0d24b74ccc7b2d0d3d))))
(b 186
(b 204
(k 0x1532d4e496c9c1c5634b093d0736aa8cf2dcf5a5a3c9093ab6aaa5ba5ab5141baa42b4aae99a72093b6add5b96816f79b6aaa8524c47bd69687)
(k 0xbda5af550d55484bb5a54914773a5b3309d36cc79390a90a5e64a5a5cd044ceb6b6a5e5b8872d426eb65a8e247d954913609b2af23574389b5a8fc262b5adaeea4aceaf9adeb4b2be99a8339))
(b 184
(k 0x58a3c931317aa9249a1c9f14363ab643a820e721dea1497663a74b3a49f7650b99c6baa0ce42d5e608f1be0c6f24ccb588f50b5a592d2d292e14e95b4b42babfadaf25ba667aa92ba926b2d2d0f4f)
(k 0xa1a842d34917c73a5a66f52ec99ce45a85b6b6853d5434cd0f4f)))))))))
(b 155
k0
(b 159
(b 176
(b 153
(b 179
(k 0x2e53f465274ac266b668cb5654544ee2a5cac6b795b5be7f37)
(k 0x16da0c9c57a7e91aae48e4e5c965ae977194f49b96f12733a44e1214bb2e683210b9a0a9a4295f2d13d919512eb4d5956129abb9ba5b15))
(b 177
(k 0x15e30972aea5ac34742e68aaea5a8eadd2109bdbd5da8a4f2f)
(b 137
(k 0x12d2e71d53d374bc4fe3ab0a5f413441a24dada3a978a8b0d159b9ef3148c5565f11)
(k 0x30c6c85cda54d2a5a3312dd2f2ec236a29196e98a4f1108ecdec297aaaa0a46b4a2248891555374751a19b41364596c3374757721))))
(b 173
(b 182
(k 0x29e931675193655aecb33448c9674ae82988a2bccd15a589a7a544bd478e849afd4da7adc4ad4fa58e3aea3290a725482d9228f3448b2a576f7)
(b 188
(k 0x14b6448cce5551392daaabb61c21696b29767ba2a1235b254a13de7341296629165a96eaa9ee6586da8ccb439634f)
(b 184
(k 0x214be292dcc70c7b3ab65b9c243ce45969610ef336e8268ab663aab4f)
(k 0x14bad9a4b72cac72349f3451d27224cbbb2821723478e8bb6893f5d15b5b4c7a3a7224c3751f4b30cd17bd041272130e825b9a211ec32d4c724cb12dc2fa8d42a1e974f))))
(k 0x5dcdd411762bde6b5aca8ca7250a3aae88ccdd573de8323058b8ca1a7a321c642cdd39286827b88f051cdd1f5325541186479562477f5197c5066e91a6d2b283393dca95dcbcc7)))
(b 176
(k 0x4c45ca56b08c928663415cc276da95cb44e8ca71a4296853d728d488a7d057613a54d3d654acd14ee735512fada771913aa2a8e908b2adca0a8f21aaa622e5a323)
(b 182
(b 113
(k 0x2f4505228e95297a3c9332c2763aa0972aeb0e525552a54f979fcd1)
(k 0x2dca15bd4759d2f214e93445b68ea4aaa9da86b98b961d5152ca1b39195549d33491286df4117a50a9664966548ce6591608f4696eb932d274f))
(b 188
(k 0x4e464aba50d05195256511652d393f96a65aec2156b4f)
(b 186
(b 204
(k 0xd647b0cb514b57d0e5d9426196ab901bd179b6190e93)
(b 197
(k 0x90ab6b95d4db3255d1c25cd2c30c87a5d1c30d264389f21d725896a70d7c1b63f3e9a2a59436f)
(k 0x594ae68d2c464d63f91d30c9f6d845d9577a5b1c27319bab22ac91d27ca121db65d9a2119499779b57e975d)))
(k 0x27ebedb2ec13f5f6da3296d742e6868cb0e25b59ab8629335930d15345652ab39afd044985cc853b21e82127594865b4f)))))))))⟩,
⟨(b 133
(b 159
(b 162
(k 0xad4c4e75143c9ea5e5d856a3d412ec23e6e9797b49a5c742ce2e5b94aae98222e9353d2f52d5a5d9db21)
(b 117
(k 0x4f54bb4a26acc7491a3a5a62eaca6f3111756a6e5d891bb5592ed1d89c844fd2352d2f868136914df372f39d4b05693341a3a6e5197697c7426d66439564c8b39f51e1f5472389abf39)
(b 127
(b 193
(k 0x9f22e1ab72ecad4bc4d96a8e93e6397607d9bcbd23137c4c755b13)
(k 0x11e92a1aad4ad454c53d0a19796e9ec5c48e8e95c3c5087d5b8ba469665d82935523e5f0145d695454114ba4ab2aaaa2c4c4d5b1d))
(k 0x5ba8430d565995a17650ce51d5bc3521125569769081ae8ebfa0a3a06b61a84bb2b67313))))
(b 163
(b 111
(k 0x13a7f976aea4f5543c3561e8e91d7fa467393a59ca47d113a3a1a8e9664d50d07d23d5a7597e94a6e49c75aa2ccbd95a6aabe13a9b27e5ea3c75257fa1f49)
(b 105
(b 127
(b 174
(k 0x8e8e75523ccf43c5a97e4e80d699c0ad4e63ad332ec59e971d2cd2f310b597a6a758b559a1a26eb523d4b13fafa969ba5e3b49)
(k 0x5548f4c4654354b48d29494a492e2b93e2627d20c6f1dc9f21d3a0308a66eb549d0d47c750f))
(k 0x4758f5513133d325da1e1771346d2d4a5d6af5244be3aa493a0738ed5642b3a1eff2aa5f966e7))
(k 0xc72f5470bb31daa5e95e64a5290c944c53a459d70f)))
(b 155
(k 0x51642c13552512b9485acbe625ea4a3052f4b4c749636a592b3048990bfd3944c959394f51325c8b23daa61926909394f52144c8b30dce09d9e95a47cadff0f)
(b 193
(k 0x226ad30c7111d2844d23d6e5295a55936e732422ee7378f2a095f505565b8a0c754249b04bd)
(k 0x5b91b4928491982a09fe18349504ad274fb471825693a679860f3416496f2b0ad6396a5eaa2a0992152b72f529325fe90bac49e5216aad6aaa27f97a61a422828da42a89cd274a5831d)))))
(b 129
(b 167
(b 193
(b 109
(b 92
(k 0xf6bd25c5713f679ee7f03b67cad1713f89a2e429eaaf8aca2eb753d5f958fe9f)
(k 0x9f16a999714953e4ba2e692f4a313651a5a459b604fc949e3da66cd33c9b2ddce12e4daba3f12e4fd3ca30cf6fccca93fa1415ca33f8de0fecf37d6a869162dd3e8b92ea111b95a7e4ea2ef5))
(b 103
(k 0x13e3f94ac72d4bd2dc8f1f44fd8e5b9d26796a5ea151728495)
(k 0x85a4c056e5698ae72f421526508fe4a97a56b3cc1142285334856e70a2e569ea9898a639829d04eba4955a83ab34811455a62942c9)))
(b 181
(b 109
(b 92
(k 0x12345c97123a7acaa3a82929418b9944ddd27f9fc53ec274a4a9fa66a08a7ba50f2b)
(k 0x26c6fada98a2e594ad1764a12adfa09a44a97a349024593746d2b4cd4150d3e3dbfc4f84b9aca32b49f26d012ddce6f86fa7d825e89528c9f26c5ea5d2317a5192a4fd3cfe85))
(b 123
(k 0x14a248ff549025b93b6513a54c5412e692a4a580ab439dd25483faf4e952a824e95a85)
(b 144
(k 0x4fcfee933c9d37ca3074a1d26929fe5a93eb72b4c112f5a92614142cad3f4fa2ebf)
(k 0x775790acf2a4c1022a1e5e5793ea0a2e60afcc705ba159e5498e10f2f2bc9f5f98347182369151bd3a5685a8decf428c22159263892d952f2bca0ad442a7d7e2dd532b))))
(b 197
(b 109
(b 175
(k 0x2c2b3cdcf750d3355caaa92a1a9eafc6d0d2c274c5c59d2e5aa964f97a70a2f2f)
(k 0x2576928cbd24c9745d8d04bccc42cbca18980faf5215824aa7c7a90a9b294a310a972b43d4d2308b293286375d1fe529464d86fd75264e95a5084f96525334a12b50a1fd2f2d))
(k 0x274cf09d4559eb531cc5304bd38446d2aaaa2a36a4a11b4da7cb54351727f257585853e851854b5d52595afc13b2b5a95e5f95a86a2e8aa4a1dcad25cf52367aad4a128d9ac9))
(b 189
(b 109
(k 0x495335d410a936f92e7a9532d12e499ea7f95e94a4686c043de667f9ea97a2e3a5434bc7f5d65715)
(k 0x19e52c042f5c2852b49716a9d31c75a5a9fa568a99e5e842c550d2b52366aa4c1091a5e8b8093e37a2a27e5624b2f31c933fd234ad1775afc15f0127d2b3e8af635452a5152759ac9))
(b 109
(b 211
(k 0x1371fc0b2e774a14df2bc4d0956097a5794a3d99e45bfc27d6eb295e1ee95d7c5bd1c7314667cdd3f74a4c24d9e6f95e3d8de4b93ea1)
(k 0xff524c95a53f07f24e929b9ef014aca112b3fd2699a86429427aaab15))
(k 0xeb0cf7f93b015152d1d25b9528098e4f95a5298a5ea14c105752a7d74946569525794ac9))))))
(b 163
(b 181
(b 162
(k 0x13a59a533722d674eceb27c75aab2f)
(k 0x49acc8f035cdd314b5661dd2d4352f17976c8cbb66a8eaf3ac0cb55548a927ca32b4bb668de7596e1767f24d66db20637823e5e428c3555d9152dc852d428d1e4296abb6697e0d64d96e8524d66e7))
(b 189
(k 0x27c8f45428c2252e54a3c9b5d9665fb9c23d924352f6697e24d667f916af11b7fa268690d91a7410d4fb259a75916739461e4a92157622ceb5f842a8d254a48b25d2d274af24d66db)
(k 0x97bfcdb3ad0d0db8a93a7395eb307d89842c352f2cc9d59c4298a2aa7d5dc4d33738bb1d4b709727d0ab331db739)))
(b 159
(b 175
(b 109
(k 0x2ecf3210cb4104beba85a0a724996e7ab04ff09f429364992edb)
(k 0x141015d46e75d9b65f93e0bb60c855e4853355097aedce7f96a0bb73a9aa36097f2b00974151b9d762429733c8f5797a5b9fecd023e5ebb495ce39d416092739))
(k 0x13edb9cacd17045e9a76b0652aea8a2827d2445195d24ced5997673b0673133fc39e9e9a95e769b60bb51b9ccf2bced9197e3fc7fa8291acc973362f21))
(k 0xcd2d4b3324c72f428499434b39ca467ba52459d695b054112b27ccd4ea625498e5ebfc599312624e91e64c6cb752d2519e4ea56b396f157fa726da26f5))))
(b 181
(b 117
(b 159
(b 113
(k 0x44cf23f937379d6a32568ea6e87a2ec3)
(b 193
(k 0x4dddb2f2b695aea4fe6e5ba470739d1d31c39cb34fe8263a9e919db13)
(b 185
(k 0x792447fa2f1d51c52e56a3a46939fe8ba2ceb226a7a2a52d1553dfe9385849b814562e56d752551544ddab3)
(k 0x12b454cd44c899fe8ba2b1d12f8a92273946599fec4ad287917504ff8ea342ce0e8b843acd174766e63a26ad))))
(b 167
(b 109
(b 201
(k 0x22a39bfc5a93eed0623a922930311450e8504aaac932e95a3f81ea1ceaa09a4164fe439020ba752046d4997ee9)
(k 0x2ea42d542b50224a524edb45913ab7254911379f90e10ea32448b24d5a9884ad2d31584b74eaaa1ff6104dad49f9bbb4f553e5216f2b0506ab1b429da2832b49cde72df))
(b 121
(k 0xe9274095b6bd55651855bd69248b347955539)
(k 0x51a724f9bce13b49116e70828e525bb7cf2329228b2b4eb21e4545d2144ac7692aa89f22d5abf3342ae2a1e9da5b842afccd328a23c822f615fc541d96e85384730799cbb5293798e9d)))
(k 0x31c66a469c96623a66a766e5ec0d295051309361876d2523254b7474934e8ed6498f0f1158ba567399a19b156485693adf26466c5566324bf2744eb34b28d246acc9981a263252b3fcbf51e1ef5)))
(b 121
(b 167
(b 123
(k 0x25cee4298eaf3d48728ccf0b62399e5190e0a2f54b98ead2eaa48a52a4af6792212fa5a46e93fd3546ca932ad443dea1a88a578da5491e4095a52a624aaac13ef52ac973595a98906a1a92b3)
(k 0x25443c6f4965659aaaad4c489))
(b 163
(k 0x6aaf4ca241d532599121d69721cb3495b657ab443eb298847c4cc71554caca8aa4abc99f375788da5cad31c1dd3a8daacbb2cc5693e638fe4391e5197659cfdb6555155b55b494b531dfecd)
(k 0x3b61eaf2ce56a4a4e8cd39c9987966758959d659c950f12a478b52cca94f91a5d93a6392f55b35fe89bd50d)))
(b 159
(k 0x4bd7a4baccbf30c8f22d0f17e29e5fd4d3b23e2a9fa1e91a26db08ec566e9786f5fa2e22ebd59bfc12b4aa2e2a8995a28c4292a4894a5b96b153d4ad3fd9a4d966e7)
(b 163
(b 162
(k 0xb72b6aa76ab6b6acf1d2cc4d9165997a70a9e75b7d2543c2ad9e599c2cd)
(k 0x3096e9884ddc29733ca3669672310f5b8fe4782a50651b0c7f1dc891669b6f99a56b6c42a929295a9893128c0976751a3c8b2dcb566966e7))
(k 0x98b9cb7224df4bc2ce2e9495a87a2a66ad62631b4ebfd13)))))
(b 121
(b 163
(b 189
(b 123
(k 0xab31c23e1a978d23b89fa5e2623d1b33e46af09bc566a97bfcb191e4392e4367e25d3f8d863924a92b4852ed3adb266baac676a4667af29784e9dc858aa4b07)
(k 0x11330c9b11b4ca0e5f9564e84fa24996d9f48f1c48d98e4ea262bc9b2ad0d28db6eb4e4b310727441d3389a4687d1d1b33ca358cfa09d41954cf25c774c86ac6d0725d6625d0f435d6ad))
(k 0x161a3ab4eb43d39))
(b 167
(b 189
(k 0x1392a45a95a4f92e5195241acd0f2242d33f6a97e27cc725c9b254b3ba83cb0672519f4ba8c74b88bd45462bcce529565d4313e8a323c9721d2b4fe96cd)
(k 0x43d055b2b2a2a09d27d2244950f95942950276564d8f26f749393d5565794650b04a50f53fdce50a7aaa95528c95524d526c79244a1609b6b3))
(b 155
(k 0x2cd174943067a92c6d031aaa09b6739830f)
(k 0x3fcfe4a9ce6acc4ac8a4d2c3ae9681a2eff3de6289a82c1095546b2c0a829c847c8c669d655d4755bfc1de56e74e4256c36398256b028aaa29cb56630f))))
(b 159
(b 109
(k 0x23b4b2d5271ee8baea8ea4ea59fe958a5d4d170f2ed3de27510f75ad4f2861a0f2a15c52b3dd4f19cd5899cf39161989161744d0a35092695c4cb73c849d3ca1287754e5ef15)
(b 127
(k 0xbac5c8b41d552ec89a962ee2a4fcac45d154fbac27eb72ef02136ff4be96b085bc3e4e29ab78ac7453e5683a3a14ac326cad1bcbb868e754e2739)
(k 0xc341c37951708f3134fd231ee146e73855124e56176e728d178e861d3d2745cc725ef7459d715)))
(b 167
(b 109
(b 155
(k 0x1134ac5596a4dcbd3f03fcbd5725b374feba9f)
(b 207
(k 0x3a421c7d116a8a15d35d)
(b 233
(k 0x6a9cc96a1575284ed14b89a56aba9e8682c6a13990a9fba4ed9ba5f5d1bf39)
(k 0x3b443a567bba5572840e642ba6a22c6ed0a33e8f20ff1b428ce5453f5251b4bce6e9ae858526df4bd4f4ad318ae8d39))))
(k 0x36c54e13b47d0c59c9ea911168ea5638479286727aa74eb08ea147d22d3e12ba39bd3f22cf55a92a5b94ad5))
(k 0x13755a1a899427ba62b339cd512d4553a0fe9d2b5ab0f1516a8b739cd58da9681859cad038a845a56d587a26f5))))))),
(b 192
(b 193
(b 179
(b 229
(k 0x10e4e9844e90a3b98e2a8fa993540e699308ca428faa904edb4522a4a39eaa69113da9ac6b0a828aaeeafa84265565099d5c922548b7d657757c9ed4d4671)
(k 0x2c2afded670b946952519fa5d8bdd85675bd6354d3a2f76158d6f575855f58b490dfc88b7a8cb92a4e2bca7a33cb92a43cce29ea8d8a13f673dd5326c5662ea4abea99ccc74e96f23d3d27e7f73))
(b 203
(k 0x5ed0d41cfd52c5260e9ec6d334c45c895265565d9222a77f66d6721c66de68d5193654c8c9e88d504d1bab3a4f5815556d675229997717)
(b 195
(k 0x1533448bd64a557d7751cc503ee853eafa5668a2ea3ab307028efb915856d5febe81a1a5f62efd)
(b 123
(k 0xbeb45565194b23455030d1959ad8a8d2fd45c5c9462b8d286ab27ea8307)
(k 0x10748d4145cfd25686a2e91a8e22f73a0846a74e32a4a52ed7552cf33145ca3686b4486aab07bea443cd3262a2a718a08d3157e8753f55d45d2351d414360ea1)))))
(b 203
(b 182
(b 86
(k 0x1412650738ca51b65191eba956aca342a6ba5c9f6d1)
(k 0x5fa3491344a9126839366d9e61e781518a32bcc933d1f3f159428a53cc8d8a9322acb968b143845f55946156a541c49956af172d1574fe19eab131529c646a92aca8cd12e51e71))
(b 176
(b 226
(k 0x23c63e0e79976ba99c43384c302fe85e6b3aea629751e4bb23414b151e43a7aa3)
(k 0x545a14cd1d2ceb7b4e27ed6a98d161d6f3ed6754eea9989b27d07344b90b9baa3cc3b99acbb0a38391e5c9864fd762fea32e6eb4f107b789ea648f5c976d5))
(b 189
k0
(b 178
(k 0x15ec92e4a91e4731c2738b928d1e5eb1447aea3860e6d9a26aa7a055d5d3e4997ca3bd9c42a5863f9a2478a49ad7b4fcfca4a7a7aa82093a0decb927cd15dc6b3560e87)
(k 0x4ccd69daa6a584f9c48728ef7030795d85799f8120f493896f69cbb5254f0a347ded8b0d27ea9a9641c9e91e57946c52e55d05ca64a927caf344d61e6af264d1236f67186a671d)))))
(b 178
(b 179
(b 213
(k 0x18b3d484c327c870c7d1ce2bb97743abe5de449d16fa0aea90a7a61decd5)
(k 0x5055d18126d529f90f590c8e3ebaaf85de3eb290db415359359aabdcf431c6dafa7ab6abaac8b2133595d89fdecb91cca3087cee455349))
(b 197
(b 123
(k 0x10e6b2ccaf2945edea4f51a429a257a7c6f0c97a97e7091a478bb3d48d5caac1c39b2b8de3390e9186f2f8e6a3)
(k 0x1bf6d4554919ba4cf40b6ae4e3a1839be8aab228e7a087bdc1deb6111928d3d38ada0995cdb5223150708a995091a22ab3324a31b55e55d8f2752b156b0aae877add428d5ebb))
(b 209
(k 0x21aa9574549fa6891abf37c995d427c9d6894a46b34bb06137d754fbd43350ab0aaab799254adaaf)
(k 0x2939138d172ed47484c54eca3827ef73d9dabef515568a2ad6a42a2bf455f42aa82db47d0e3e8a8c99d58519af8fd0694f90f6b334c52652351c48d525cb469307))))
(b 213
(b 179
(b 119
(k 0xf3a13d515214a92ec24f428a90a5dab27a95423c8ac69ea9ea2a4e90a1c4afac9ac26d965184f2a4710f4671e51e3bdecd5)
(k 0xab23d811f43f8faa9296c0a44790d2549ea0aab9214a91cd562e4912fca928d3e126bd27c8f28ca94555e710fd348d65c8aa37d7639a74d50e3c8b02a9907bd9aaae9475bd03a5a6687))
(b 155
(k 0x41c87324732e48f52cbb8eea38de9da82a98bbced4154d1e5bcb93f5534382a9cc8f11ea305555ae5074fd3f2b13e90a0f17)
(b 161
(k 0x4f456521515be83a7b173255d52d33282a4aaa28f6d2be8a33a959ecac5553dbe95ec88bf244cd284af45e0ea9a9715)
(k 0x85acabd7d5dc9f43519454c528a8c93d294bf2ecaf8b862d9caf574db4f62b4125627b5f51d3e71ab219f595ad5f578c7dbd3d45d5d46682075a093e4794657953a14661b07))))
(b 208
(b 182
(k 0x2e51f7d2f59554c9b38c26c8f5155e6691a43d642aeea5d89b23d5e4397210eab23d9a5f9752eebb41)
(k 0xa0c1cf70fd3debe9d84fe461a5da9e2ac3372299a1a5523cc35a54f4f4bba0aa715564c883362b917e9aa7a866bf6b24daa6479599da9f2b))
(b 179
(k 0xe67121479244a12ec5758a282a15d5328a9542e656aca96a9aba1c5772acbf2855d15db9abf266b27eb7ad2a5a7a8aaea12a7121c85aedec2b2a32ff024ad535ca2b23)
(k 0x16d2fc995f53d454aca9281a1a4f5598b9592be47072ecc6a42c9abab9a76b5a668ca1a052b34a1267436d4f55d29e18aaf286a29eaf7758b975091a897e57df4c9634668c0a8cbf57a9250db64741)))))))
(b 156
(b 186
(b 173
(k 0x14952c21d724f9c62fe968e9854f50466aa2a0aca90a62aca7214b24df451184c51c4a10876da9ebfaaa3a8d)
(k 0xb2d5561565170afb091b414655705dd73572be8a9ca92af8abd153f52d414e63307149af94516fb290b192ed47506c31d))
(b 190
(k 0x2ab172ac9f36d1922a33b658ca92a7a72a2c1d1d)
(b 178
(k 0x11b395a4d538ca2a7686a7e8bd542775546a7eb0a6229eb94e68b4127f19)
(k 0x2caa0cfd114651d057a3b618ca073b51d154c4506422db4120ea0a76a9d5483c651d9c8c3997071974154c8d4653b37e6317))))
(b 201
(b 182
(b 179
(k 0x2a7394ed7361d671935caba167ce9cd6d9c952a6a374752c25702b9aceceafe7984cbccd19ca973f)
(b 125
(k 0x17eb127473214910cd439263991e48aa45f92a269263684398495549775d)
(k 0x28c9566c449954d6d574bf41c13307ab8bb5757d9f97f0d057cd3113891a4454d48834c44992357f650abd5622aea9a8a9be09d8a90495575196294d3cd7f1c5575754716d17de64aafd3341)))
(b 186
(b 212
(b 193
(k 0x1facd5753d048bae7aceaba6293307)
(b 173
(k 0x55a1cb52449f1561493f7b24cc713e4991a4c923650cdb4ab2b1af668aba3ad5d839868d9aca352c5ca0e3d696346bb4f)
(k 0x4750723a46c6c992a4bb3d42553e1bc25556871dc9f355fa629325d91aa9d5c246ca818b93163a172ab2a54b30dea0955cafc915b51d215150d2f53160f61)))
(b 200
(k 0x46ef6b09acf5354559d7072a4abaaaa0ae56904faa60e309a28e91d4698a2e4a97ab6c4697625556599365a952e7)
(k 0x52c1eb616d98e35dbd392f6a5a737765c2cb8f2a60e8ea76a5a733f065deb4b8896d59457694d13f559839ce9d8f517e7a9328ddb6834f54c73a0ea58a597efd466b23f6a757)))
(b 178
(k 0x15f55d3d4cd3b3f4147415ae0ea39fa6d9ceafa774f4340549a5b76557cfd5060e46ab236d4750463ae6cbd7e3a9da1b3f)
(k 0x8ed2d414ecdb54ce72e57355d114c515165888d6a79073f5415956b5fd0e9caa69fccc29ab9a084e503bfd2e3ab9aaa83aae8ac355f51d19))))
(b 120
(b 186
(b 98
(k 0xa390c5b4fc7f55d190a91de0e61d7c488863f916db)
(b 82
(k 0x489d60e4e9328b0a92451d264af3168e732ecd108395e7e95ec2a0a3a9ccfc2beab7e9ea5aaa68898a2d4ab579325d9a357)
(k 0x571cc9b2bc5f22a558e6528ee4e813e7e9105095dea3b9cd26c32c42235f4c942488379cc572adceb5)))
(b 176
(k 0xfb06561a426882fd96654cd4d55e0f3115215745e6c65dce0eb4a2a5a96f1cccb55e820734cad475344a5315cf3d0f39da6664933ab976176c34767319)
(k 0x9fc85614c5554e5114542733f8e93f4e51d8ca9e88a2b0d51c0fe9bd1a8e20e7f24cdb4c67eafa9f1b)))
(b 93
(b 186
(b 219
(k 0xf5a7a7e8ba66d5b07414f47ea2e31f478eaeea982e69edb41e836148ca0ce4fb0a3b9dfaa5851723478385dd1646a9d5c4768e9ca4651d77a593e8382768ef52658d3468311)
(b 237
(k 0x55d5345d234e4bb40c0df579ea62fd189a2ac2af95f9eabb07272aec44244bfb0b1a51ebabe8bf7da7b41142a0abe9e87ac0c5f9ea9e8e347456c31d)
(b 228
(k 0xb4d1d41282a5aae552fa2c2f53ee82a5abeaed3d194f47aa3aaba7ad518da0abb2317783a82689be7ea7b39)
(k 0xb4c74c6a3a9ed051b5743ee82bcabb1114bafa829fa768b8c1d055f54cfd5f54ba7d84356be9d95d5164757))))
(b 195
(b 176
(k 0x2771d55d4f4e51935427e368ea670729e8da667daaf410e754992a0972a791a08dae70f416a9468c907474d13f48d5367373)
(k 0xb9cfd2154d3b08ecfd7759d57a5a9f0d51c27e0e6897355d33a09be41e8e9da3b1b))
(b 189
(k 0x57d3b5353f0f5afa76a6c6d5351c4ce0e68a82a697eae96d6fc5c2bac8d5e821a2cd2fe222fcaf838cb9c4cd21c512fe9b23)
(k 0x2bcbfa0a7299bcc31a91a0a4257a2a8396f2e4fb51d155e69aae9bf2346c5756d5851b9f91d2ce83abb394862e272a8c1c31aaed5efe46eda8ed064719))))
(b 75
(b 219
(b 186
(b 173
(k 0x57da33916faaa0e91abab48c3470f53196b4b1925c853d736f48d5d4e54741)
(b 193
(k 0x5195681d7d5948c52b0341)
(k 0x1475955953c63dd6a78dab2d04262fd1b4a9c8a2e4c6caa794f91aa75715f8ead28baa6a7a8aac95957d4753ca7a7ea2a9765839475bca308f5ca7ea2d94ab2754ba0a3361)))
(b 189
(k 0x14db2aea0b9c7c1d73a3a7e58d33a0a731757d5352c51e9ab3911a0abeb2aa723)
(k 0xc0cfe9a99a8b231414fd0d79a36aba96a288bb8e731951c26773505398ba968aa9eab85962ebbc1cf551d1d4fd19117a7d06373d)))
(b 186
(k 0xd8c64839ab3d2a457e7b394754144457aca9e9394f545838b4d1d3d5763a888a7e355d51d3da0bcc9ea3a51a8a4f5454760e8896551424d865193e55bd53d5768211db2c5e3361)
(k 0xa0a1b4d4553323a2eb73595338ba96a0abe9d9ab3d02e6ae99d953d05198e3b395762ea58aed053f41d454753991c6511)))
(b 186
(b 173
(k 0x13952d4f48d4128c9f14b30cfd5093e2df41489a3550915194a5f9562ad4b5093287)
(k 0x3074753ca7d7c14b22a84db1e436d0e912eeca8e95e5fd3f53d5357f03613ed2304f95651bf6beaca2e918c1d96833904fd7d4b7ea2e6cd4b57e0ea985daae4757))
(b 182
(k 0xaf504d114690a8a889a20995194248972f35d4bba0d3d1d4e4ab8acbcd392ed1d9fc645355ea0a2331)
(k 0x1334dc0d3e429cad6abc35311534856b9eaaa8c97354e6253d1950673170abc1d41435732e73f4767a98abf1b)))))))))⟩⟩,
⟨⟨(b 110
(b 112
(b 104
(b 72
(k 0x812b4cd08139a842cde2891923346d2cd0e1faf10f58faccdd3494a07934c7c873950303c4f2692cc2252d7cb695)
(k 0x304893992a5497e3c9225311f2d9b644982871eeb3a3e33642ab912334a1224c147cda142e3225c277))
(b 78
(k 0x1594ea767da0e0d1075095a529161da426bc0c24521568669be6bc1d2a1cb0735d3acf)
(k 0x41d6669194df1d96c12a3b359af0328eb3b3c790952b93a6b9123c90256a2ca105999ead29476299820cd54acca5224d608c5a67ea39126b49ccf2443764e6b9227baae4494d4273)))
(b 142
(b 84
(b 188
(k 0x5bb8c6e96cad1ba9895a669cd573248b0cd2da3ab316639916d70a19299a879aacf)
(b 208
(k 0x10d56f53f4f1334af3a4d541c8b09157d772bbbc5699a6aa0e508d5284dd6d9570b)
(k 0x2dcb75f2968b2becf13b5373627a73c7ab22b27ea82a1e3c9eaea88e6ede90855a446a966db22c639aa749eb21bb85b24442db677b56bf27)))
(b 104
(k 0xa19397e548fa5999e858b70faa1274c139864adcd74594c244a64bc9d3996654b1c3b06d219524e8fa449b6639666b)
(b 88
(k 0x276c135d271dea3a4e7da5e6bb1d1f216cf)
(k 0x1ac9d284b736c6d89e13b5b36cb61589621c9c1f53a358fd1ace95099a97b3c1faa135e5e25ea1274d79da1635ca9294912b4db13a19a864e05b9f50a3b14a29a859e73))))
(b 132
(b 76
(b 109
(k 0x1d3034d9424493abf09fc14a174841d5d277e9bed51193e91144a3a609be23b2740cdf50952f1)
(k 0x38c49d0649d7b55d424eafc6ba06083abc9d3f4750350b740fa454d93a29855d9a56c2d1d418295d2dd22693a3afd50a0ad5))
(k 0x859563e942b32743e9065296e7488e952a155c8543b74274fd535421faa107ed5e166e9e2a52ed06d5))
(b 202
(b 127
(b 84
(k 0x6b1414c4ad395133bd0342d4a3f51f51d2f5096d5719e3bcfd1428ed857f4be8e81aae73)
(k 0x2859e548c74e96c9b050b166b2d865ebeb3b1e6b5fc3b89826a6c1b05d73767899acb70ee06052d9e2692a5ea106d9e73))
(b 117
(k 0x9d2cce12ce639034d9c21136ed1ce140cd6733ac254f26b9e25f9224e9c21370331c5b44c40c95298bc38a264a9ad66395568b)
(b 137
(k 0x12a433c49b2ac8705f94c83558b637626b19be73)
(b 107
(k 0xb3839baeb58c733842849535b3c66952649ba1af07679f65f9ea83)
(k 0xa122cb32ac5b3843a5425bb3c2fd66106c93ac2459275accab458ab7082db5cb3284e11165f98eab04aaccad359ae5bb3d3b07)))))
(b 212
(b 76
(b 127
(b 72
(k 0x4ea84793bc60a326e9ca77c0c2760a9295acf19e859666ea0a779c6830b0a7566779be5499e4191d2bc535618eb8ca53bd0b1693e8a65fa5285ba54313)
(k 0x57819c69da4ea1194cf0751f4b338ca55093a6094c60a6c5b06c1f55a1c685394ad0fa56966779ca575094a0da0c3b))
(k 0x166bf10b6f9ca5b8a1749ea78a74dd0df6797e7a9c2829caaf0ab6ea16489e2ab8ef70881a6c78a06899ad66c10771ad7eb49c2e3))
(k 0x27536ab0275aa5319a57a0ceb2184093a839be87334ad254d61d956cf0f260841ca52b5aa60c4c3b3343a5928ca0e7195267aacd6178ae0c921c4c2b4fa438cd52859a05073bc7538ca550b55065b))
(b 124
(k 0x2853b191677295e858952bca120e8f072ec10597a0d4a4e89d44d035bd1f1fa82cbd42d5)
(b 136
(k 0x508cc5b)
(k 0x71cbca141ca919281a5e43a751f09d97897a956f15c6541b5440d82284ab20d7e2def144d6720f0337d662ea834bd6f59c59eeb036a9cc32582548b64e83c53ac111d78c1d2f44cdf599768b))))))))
(b 86
(b 112
(b 104
(b 72
(k 0xa9224475ea40dd25fb04fb4940ed057497ead1527499e78854915ca569f67a903928b3a5471524f749483dde16cd)
(b 132
(k 0xbf4cc2ef4393ad6c7c943355a38c2c3751222c695692af5)
(b 48
(k 0x11d3c56e5691416790afd5a2a49116c495bb8c3d48e488e25498a7881c50a3691c795bacc5d6beb5a96bb8792fd0b274c92cc91b39ee3249d1e4e341c24cb63ecd)
(b 78
(k 0x370d765d9a5f9823888c0d3dc2b22c28295305d2629ea719e21cacf3c56f1f)
(k 0x112f7334b740d2755c952b45696e719824a8231cc6d66917670599c5411b4612255f464e34a8b34b4c938c8b5b8cd22d5b1f)))))
(b 124
(b 72
(k 0x7133505244a523e3467e2cebe1d2acd7ce60e9cbd7d0363d7749535a5a0a20ee527ee93ecd1416ce95)
(k 0x2beb5c1e3e0b38fc1ece9508b2a63e04845aa40e2fd09a4eceb71cc22e3e82866b94d708ebb545cd823bbad6e9b39dd4b))
(b 164
(k 0x2a4f1334e322c772443ba7422e42cb8d24ea0ead2544ead2529521eadb0eca947e665dca93349d90922d71ac83a62118b72563e5652141d773a5be19b21224bba7aa5a4295274d6b3)
(b 184
(k 0x15a2b2b35b93a6ba431f011e5ab759a0a8593a4a98a3a51d3d5af6717e4a98a52952db)
(b 64
(k 0x14147d0766d4b10b83d5cdb107aba7a35c2391247d2ab31d94b41cd66dd7c11f83a556656825522b3078ace0ecd37c760957895b07274d6275b777)
(k 0x116d7294d5314a6a4266ace39da2254611c4ad01dc2d2a54b360eb3))))))
(b 104
(b 142
(b 208
(k 0x77a4a60a16223273f4ef4c50b5094c286165b97e6098adb050a746e3692259a0c3053a5085f88cc1324a1158b628522c7)
(b 200
(k 0x3d4c518a5fb5d051225f9aea1050a44b329876909dab71e2859f67ea5e0d6b3485eac11661b88ed14913c4e693adec7)
(b 188
(k 0xb4c4cfb3043ee26a2b7a1eb134c4c128525dadac5056e599825081dbb5af6731d4b03ee43b5a0aba63ddc6b99e6098f6f)
(k 0x35d5f0ec6b52c835bcc72dd1d050d35774d75e63b6adcb26d38acaeb9b5043bb7a624442768a5992341b3892e6d673d4dbafc9cc1))))
(b 132
(b 88
(k 0x4cca6688da3cb74712b4d93340f51c94cd268a5e7eb241f5526082e238e2248dabf)
(k 0x183571d242952152a15ba3a3c98e2ae53274a94758add364cd039889b271a0e07311bb89d1e4d9a085093a657e9573d65ec9))
(b 92
(k 0x5b28e60ade45acce349c282fba3a4e6898a6382a4b78e9f6a098b4760b740b34488cf7a391693afc10d06359368fbb45b8ee50845adc778f8e94d8d61ad1f3c49b414d13a582cf)
(b 72
(k 0x3359b27457dc666857d4281a5edd296afb25825b0ad38d124e8892ccdd5a5052a58273036bc43716cb32fd056099acf)
(k 0xc952ccf2fc890cf2d83963acf3ed0b1cd57326be9097ec117e3993a64a0ceb0cd35ca13c45b839da648bf16c0eecea3bb51f71916152b308cf10f75fa2c5b3258257)))))
(b 120
(b 142
(b 184
(k 0x2cf8f5bc9ca3aada9aa3850bf4d1abe6c5566a5fa3a4756777)
(k 0xa52b4415825295aa135c4bde223b4b7da0a4c4a183acc16cb70fab32feae830bba84b33be5ea587ea3aa12cc245428ba3af61deb3b549111dbba0e7ea0a7aaccbf56e7f13))
(b 132
(k 0xa1079274b62796ec920cc51cc418a11e4b62798ad52268189ebf)
(b 92
(k 0x2848b3ac6ac9d7f5bd3f5dc83)
(k 0x6a96cc10e67ba5eb79da4eaccbf22c50aae2743d65e2169532435982f1bbacca52d9c6768d5107bbb4f3f11d304e645d1e262746b3b4b7aee359dab3374912fc5985097e571ed8235a2e074b))))
(b 96
(k 0x166573d4793b6074b0b76e85de670344d215fb6d5f3549309d609a28299224a0e0712292ad541566458792fc61079828c24293a74adc2dcea4e9a2284ca35acd26cf)
(b 111
(k 0x354169309163e8839d2651f4ef5984ece2d9d63991c01b674e9a2399dc1c45d8e84f16c437e9d283)
(k 0x66a0d4a4a9de68afc09139d7cd65f84722639a0e409ad52c1050c4d0710239a54d123874a84cd494df0cd39c14d135852daa49254813a506b3))))))
(b 126
(b 92
(k 0x41cdb1cced1de639763c45b6299a0e7b31b55216e5b2ad9b1dd3b20d22e73ac123472ba76afa7e1b88676906bf0306ee5bd1c41c9caee1)
(k 0xed103af9da1075f7095ce317e629529fa764eb6cc90496be97aaeb33999226c9d709b63b871a449d384a3846639064a9cc285c205687d5c733a521474d93853a772cc5b1adceab))
(b 104
(b 136
(k 0x1470c57a9f66b9826c845cbd4151d6e0d7414476716793aae5323a8350e6c51d4213aa12265e459076b)
(b 73
(b 218
(k 0x119cc374bccf3c41f5bd571068b3642b)
(b 242
(k 0xb7a0d2f3b43f5daa298e5da165c9ea83d9d7b20a3e95a429124592a112236096e63d1c475da87a161cd422ceedbd8575f107859eb57)
(k 0x28eaf9cc8b282b7aaeaf91d3b4f55071e63957cb8859d2afd1d57506f73b)))
(k 0x34902c91e48324c3c5da4997e50a5e4191218f274e8c14584146e230ac8bab924399725299e4a9922dc893050a35cf53041bba4d94e967304d920d1721)))
(b 112
(k 0x5b943773846b9422949d06ecf5ea8ea87372705bbc58a858b3964b755531305ae1221f3a4811cd433b04ab24a1749265f98a7d9e25d982569a2cf)
(k 0x2dcaf0f25f92241886458e613a68a840e9b3a741a1d9a28fadc354bf7e9de68ab59e93)))))),
(b 102
(b 206
(b 124
(b 92
(b 109
(k 0xfa3288a47cfd4a4a31aceb2b84c4c612bf9be758afd04d1254818f86c3a68e7ea7e92a3a2323289a7eb38568863e3b)
(k 0x32ab4f9374ab07ea15aa7da3ad1078a45a26e9f25185284463034a36aadccd0e2369ba7c95a6a8ce51b14514d5254ba121749b48fa46828a946c1))
(b 148
(k 0x103214b4d5374f14946091a6290290bd45564294a4a96a3aafbf4e50df60902969870b)
(b 218
(b 127
(k 0xd1085bc8f232922a5065428faaf11f14c632dd45088664d8d6519868d0b92cc3607c304a66719833a249681)
(k 0x1f4692248b1e46d28c492dcc3204655143eda26e8fd6f99a505d26c9de850a58c9826ea5e18c817ea8490a7e97a4a89a12e50c6348ca2dcc3468ea304fb48502f5))
(b 232
(b 127
(k 0x485194a53153525235090d64d9028495414c4b424ce89)
(k 0x1092261d3137294284a5e44d1d928ab85a442163292a16c30815062a7da32509fa4a51d85898c7513425ea0d73f26c53194eb57e4ab3232a09fa929f6859eb21))
(k 0x40b7d1f06c9b22cab28463102a3a3e3a9562ab970b948c7ce52585ca44ab2068fa4a8d08cba68e3563e92a06f2979674be8a23)))))
(b 174
(b 127
(k 0x9b57acc790ac0654280d2625cfcc31865d982749ca80bb42546608912359421e4c5284c62bae481a129f9fa1c616a3)
(b 118
(k 0x1226e8f2434fced1ea428e33ca169f9de7b)
(k 0x25298acdeac138cbb334e54750107aa44c5769a25b9761eac10f590a02bb3b51627b74779da2452142cdd2ece53bcc57a99a7e8b3d052d4fc6b97638e1c6bbb602b9)))
(k 0x94b3f1f0938f85697acc80a3e77a3ab930c59846b5878dacd55c9869f98ec39db0328c1963e3388fbe42d6138fa2c4f40cef59a3a9086b1ecb724daa252bfa173f4c43d8471f4756f4850961946eb)))
(b 218
(b 174
(b 50
(b 124
(b 161
(k 0x8aa0eaf2dc8fa32b312a1da428a8aa3c9169ab0424e5298a729a8d20c13095502d5)
(k 0x57a06fb1a27d9ca6ba73074d4dd141489023e9ba42bd430dca6e90b465154e50748a421cac56a92d40d1f455394d58220f1f4e521149ceb6ab499a8aca566e9))
(k 0x1771f3b4505dad5514a0a0e338e9459faa3a066aa5ab30dd6095e6aa5a489565d871becd1404ef2ecfd45b84769124294218a6328489219c2112631ece13c83a6f31f3dc4b5142cdea50c0d16c3))
(b 26
(b 124
(k 0x6a984af2847941cf507e98d4a5792668a442cd266e9ea890d57ea1672a12a0a8e0d6d57aa3424dd26c9be609426686abf51a28efd3ece9579ea85)
(k 0x1aa8d24c432444696e59bb41667ba89ba6a922e10505228d218f24c9120f2ed3d42b42cdd3d956c303ca94c65d9fa6e9a259956428791471994341345321e501314a11f6809eadd42cf6b9))
(b 124
(k 0x8fbecf50a0b05ea8d1218fa16839f6af11f83a06d11025296e429a2838909b5034e51528d8241d254e52128ecbace25a2b2959ba42bc96318d5469163555f0ed260b3bc877294e5214d502fd)
(b 112
(k 0x10351c4490a3e942451c27aa027b0bb80a16d10c617644b3edd8fa06fd)
(k 0x793742edfa7ab4e7ba2c910af81a16a310c3d9226a91a1078f9ece928d66ed03563f297da6a808c1344d72be0e0a13db05fae1)))))
(b 124
(b 14
(b 83
(b 199
(k 0x12f4c50b4a43f4efa3c6515)
(b 212
(k 0x1fad5a3c65254bc3a6166e91a689de2cdfa97a731f)
(k 0x14d51c455832f1226098a81a2a214673048fae5aa979c223218ca5473d5034bd67791217a942859c23f4c52e4af6a92f4954d485194250341d664b)))
(b 104
(k 0x74c64f53ec98a4a50cbc8c8db090af368f25098a70822496f524d6642cef3d4af41d231f)
(b 125
(k 0x91096add0a5092547d22a5166a0a343c4d6489163e912af11f4895e458da6283e8fd6693)
(k 0x11f0851e5663698245a952f2b46311fa692a90abcc507eaccd5529123e8c648a8a16631214af5152647d2d494f94851ab7))))
(k 0x5153f4a531424d521228ae92ccafa39df1940c30de25b9026c8f23290b5b503488329e4931f4749fa816a8779ea40de4af4bcfd345071d2839f66c9ea78995671f))
(b 144
(k 0x16e9fa020305bbf4f14b5194540677acd0341c5b9f284a8c4f1228f8a1314813198e3e8f65e4792cd4545956c3)
(b 164
(k 0x2c3155246a9da459469cc64b903f19de208118a2d9f4b5396183dbc4ef67ce94053966d731f)
(k 0x3bcfb8fa2ced42cc5305454c4f10ed8fa16989c20f87d9de85c7d2f45acc28616989b2629f644822c310b3a4d63ec453bcd11a63eb9)))))
(b 62
(b 124
(b 188
(k 0x23b491ca4dcc4a1505093151f)
(b 180
(k 0x20e913a4214265cb5461172a3a0e5366290abe9cbd4c520e7ebb45b672b097257850c4c8d26c8b24ece21493af98b41)
(b 168
(k 0x4e5213f4f9454f5444499ea42966569ae68a427ca167e9472d0b34998a3c94731)
(k 0x88cc51d355394650727ac38ed4e41833974d06cf031d649d7c1d3193ee727c9aa0bfb951319968fd4751142e621834d2629c9eab0acced3a439662bf9da8944488d064347))))
(b 174
(k 0x3546b9ba5d94140d828399a4453147c3d64281a3e8b495450aca357d66ed0d5a39da22d7666891454d54b5821aafd3ed1141d254b566e110a7ba0623a7ad9d5f0f5b3d050376a8eb9)
(k 0x11f244c32e43d4458fa4abba2cc5085d5d730328223b09495214c44322d8683baca3)))
(b 174
(b 124
(k 0x90bd4d542d07464839fa85a23310598ee3a83a1616eed889cb2d06ac0dd283a8e7ece49ca1298b1eafa06166909a27ea168cba531b382be8a68d850b374fd3554d4e63f41)
(b 88
(k 0x47d56e1182dd3aced40c0f2bb28606c328e609560d6e781936759b67ba4a5e5452de3eb3)
(k 0x47cd51e4b308fb14c121486e71416097632956afa3e629ba1588633bb45b9ce579aa969ba4492250956e115f6ea16319da5589120486708a398d87384f2c3)))
(b 124
(b 180
(k 0x3f46f95e839d30b2dd2f5e448a7a97a723f42d59a8a90a62f5085578f20659cabe4540b54116af2460e5b9274111d49a16838f2c5)
(k 0x85a4273a5a88cf43f4af90a2331504205aa5b98a7ea8257890e756974c642de42314b78ea230940c0818ea83975fe928a942242619666b26e622de132f))
(k 0x1e443384dd19cb925e709865ca44890a0b0471404f58faee98aae929ee97a2c356ae808862175763d0118d7f5cc0c32a3e6eaae7898a47d669293d61916eb))))))
(b 96
k0
(b 118
(b 104
(b 117
(k 0x4bc4492a1f878a251d5c8639d63e9439b254f72b9cc811976d65e2848112f8ea2289a248da3850aa6437586e6b089a3a7587cd1ca09f31f4bed65d90c7e23ee559ceb3dcf54a4ae8b)
(b 137
(k 0x89789ea573ed6b11d3c5ca92a627d9d69513120d12489f6c70917aa4a599ba838c73d57ead)
(b 112
(k 0x7dacd228eab47d314993c44e51d729e223b1f6e9d2a1)
(k 0x3d5668eb94bf3c4d90953591a4c916419a6176d93acad1d68e95ae544be42ecc72b8d64a898b24759164cb74e9345420c2dd3a55a3ac7920c66d6678a5ec1841d1dd67311f219d68b28dcaaf))))
(b 84
(b 62
(k 0x116e3075c256ea31d68e97e44a8419e7d6a912459472ccfb71a06ad075b950b48976146e53754212a731428b0dcd6016488e4a118ccf40851d2a7333ca36a98e1bf1d42d313ed0338d5aaf)
(b 206
(k 0x35ab4b728c23a4c844cf5696e788d6d504cc4cb708a162197e459d648946e30ad81b6c508509cc8b1c86b678c606782d2ad5284431c62199ead28c22af)
(k 0x4cb8c3ae82d53646333c6b28e9aa5e6c8c63f50b2b59e81abcdb66c061bfa8ead469223d844e8e97b8d0b36d321ccdb06c4333c8fbad03579476b)))
(b 100
(k 0x71cfcbfc2d093151d03e96ced36ea6b5c4c5722c59caf031092bb3c719aa8aa12cd844b364a943a32b9821825b10c5736ea60e9394ef354233f44ed6eb)
(b 88
(b 144
(k 0x4c89c3f15c3c5762ba0ea111f66c2754d8207ea9c950b6da940a18ce8e7ea9883c7d254d553b5a528eb36af)
(b 124
(k 0x2b512f9145568b342cd1375422596eaf12f5ac271ad4a2e902468f625aa6216ad2dce52ec8fa84aec1)
(b 164
(k 0x8f93257a547d29457b1c4c97663adc47dea8597663a3aad0bb5295e2b8859ec9931d6646b042ba3a8382eed71f31cf7608c3bdd72a1)
(k 0x7d94a13b04f91ec529f6db264e30a52d9ee15a50dae3eb3a7f1323457))))
(k 0x77c65254753150c3d6a64a9decdc4c36c6e3d54347eff03)))))
(b 104
(k 0x3995d6b0b721912609a27299a49a2c3c5833986ecd8ce15a16609c245851d8357dca730e58fa2c2b1a4bb31cae6dacca307aa2d252bcbb284c742cae0eb519f26090c1b3843a5828bb59b6c9)
(k 0x1c3830e7c1a0e6da8d1d31c51d7e2d72f51a0c2848b60c3710c674984957f8310b609f36b394db24d46eb)))))⟩,
⟨(b 104
k0
(b 58
(b 124
(b 188
(b 127
(k 0x1834bbfa3e5199ca58aec5aaa98aee262574f4c147ec695ad682a6c4c70e958afb19412bc81b5aee6b)
(k 0x1314ec6ca826e9e26f96e853e4c10609adcebbac696a0eed12d52eb298a0eb5a768784b6ff3b52d0658d4b30cd6e5))
(b 180
(k 0x33b54815aca51d4ed09da986aaccedb194b2bc75206d66b042acd45a5a2c4b6a62d7536a9da83876d84c3304b724c6f9aa74926b32247d9e26a99b41366977b)
(b 196
(k 0xe56198d452cd010ec2cc46518c6618762ccc33f4f942d070ed01499db7f076a74852056649a8a808a54643a632e541cd95052b619ac09707598762628d2051941caf2b835a96b31b4c1205269b)
(k 0x35e1cc31aad7b0e72860b94f13ed2d30c33b5463bfd2c56d26b7b46c58a6a5ae55050648420d26b7274d11d86e8c39275b7290a85a82833558727))))
(b 94
(b 118
(b 194
(k 0x27e930461ca3e9be23498676712d970d5528f138d2672b1c6f8fa749e262a1e988bb1f5b2096df1f493728c6830e5489d26ca5e15b7db8ce559d0b3a67e6b)
(k 0x55435a0eb5a5a98cfd0315528c63504c720e4e8fad77b1774767ebdaae61cc781a3f4b4bc06b7da3b194b4e59f835bee2ebb854b94f959ca318cd531e4f5b))
(b 125
(b 127
(k 0x49dec6b55c6326d1f085baeaf4b24e588963593631d6c3498e4892652936ab8c73b)
(k 0x3ecd272cb50718a839be05793a772d25b4b4bd1f41de2b3058b14fa7c9be4495e909c68c92531522dd0919da0692aae8ba4e97a964da62474c54c4bb3ea3ee7))
(b 97
(k 0x27e21896408eac72941f5363b5066fa9621b14630cd6c9e28c86cc654b6fa1e729f2bb)
(b 83
(b 113
(k 0x1f72f4759147d0f1277c8b3c15216aa3e9f9c63c4d597d543c4e73767a8fc640fafb1d6f22491618a3322d5b989be75a3f4b)
(k 0x216f12cacce3022e96f1599aac74bc3c5663e8a5a327d6e8b3354a372936c5))
(k 0xe510a3c8fad53b41056caedce45ccd31d1f52daa7c9d214b4edf6bb35cf997994c506a924af569623e58a22c5724c42d9a6f8d63ecfd1f4bd6707)))))
(b 84
(b 118
(b 141
(k 0x13121cec18b199dd5ced3dc6b4bd0f4ad5b13196a16a09c727)
(k 0x5495afb2ccdd31442d5a46966429dadf010a6d57952fb7195a22f572ec88976b36f84adba4d3b4bb629f447576499666f9dab71053ec778b90a76a061f2c540cf13ed76d9))
(b 109
(k 0x1748d076ade722a8ed52d02330ed62a2e4295cdb12c2064e930d94e9f2116d938d021f5b6bb)
(k 0x4bcdb3b522202ed4e92f3b546c513a789ba7c9526daec739f254836ef673c9c8b4846d6e8294229d315dab7)))
(b 144
(b 127
(k 0x1535d98a5bacf172df4b0a5e1d375713a6dab6a983c56e932750b93a0eaba96a3)
(k 0x314d141cc72ed192822cf272065a466963c845c7e0eb312259a3e244c10935bcb4e34ee4ea591f24472926b331d16dd))
(b 92
k0
(b 164
(b 118
(k 0x1e2c72948d0fd6a863ced6b52dc61bf0b3b4abb553b4698ca3314b3)
(b 127
(k 0x31aec812bcb136c275762b8ca529ca9e95a6695e6da34c73443950268b1455d1f15cdb33902b3)
(k 0x176282a598ac14050f2b4c72ece3464634ebb460874b053a6d9a262876a16c148b9c2edce2de74bb481344d66d941024ed12d2115c2edce768ae63d2cdb45946b3)))
(b 44
(b 109
(k 0x1c44494658893a050a5d9aa670b7a0ab60d32f59e7616f6793a0e3e531554e3464c141d4b47d028b)
(k 0x5d8ced53049931c9b22ca90a593b0c19daa549ba18d865887d304c337ca92c4cd85a341ce7748946d702c64ee7489863c8245bb2733936c5))
(k 0x31adc8b30c32ebfb0cc6d18ee7391651835b0cc1334db85a34359bad709133946c50489665328c4b339aa618ae2163cb0cb1194d73198e2cc5736c6331d1727))))))))
(b 94
(b 62
(b 210
(k 0x11d49d1702a9f2c393962a59daaba2e819d66a99ee527a26387618c740d31a5a42838c38b9dad9033c973f11862a0cd52c64e30cb98b9da7d)
(b 202
(k 0x55d1f2ae40ece92b2e979034bd8e498cf3663f9b)
(k 0xd52e517176599625c9b263cfc40692a0aea6a87cb0e9a31ced33d875fd775be5e4f41f5f72f42d2730d21396af9b1aa6e9be29ac5505e2718c76c8d742cd949ce5ab9ef7b)))
(b 56
(b 118
(k 0x693dc1f4d2408b35095e4ca0cd531c3ee5eada4e77)
(k 0x4fc335726a9b2650d51a4a55c9b2728aa63a04314a15c9b2669aa63a743564e8ba3e45966d11ba8393a669626899e63cbc639064e972329a24599f4b))
(b 70
(b 202
(k 0x2cd02689a462b940fab919946d532e418335896b8f91675aec68a3e93)
(b 188
(k 0x37545176589e26e966459065194afb3b5270c53ba2e59ceccf)
(k 0x11f49d3f0abcf506499a2365633b06aae5034767eb9af68b8a0bc47d365173964e1767d39521194cd0d93da74a50664592658b467767)))
(b 80
(k 0x7b98f3b4fd1f41c21a0e4fcc52e4dd2cd1f49cc7295021f4433653b6704e88d726ab0e32866ed634a049d5d9263658f4b0fa4e8d21bb9b39c9d5da0e528ca3658f2f)
(k 0x2ec69197a5a2ebd9268fab6c31249d0d23e8ca839a25285883649a050716245b46ce07d518ce5e4e8a528c3355d2f5ad1756c4347d3f6197277)))))
(b 124
(b 92
(k 0x59d6c630ed2730d3b3ac4319c5ecaf1f)
(k 0x30476a349c52efe08d6aadcc39f8c39398ceb47c0535995b4b30efe93a5e758a54bced3643495cc38fa2cb5a56131285875b93a76769393b50f4ec4c50f7cb965e83))
(b 84
(b 118
(b 210
(k 0x2851703ecb5ba7c8cfa853143cf9729c727)
(k 0x16f749ee98a4e87cac3e4fb286d659a4f2f02be3250c2e566fa4e49e1ea0d5c4bd9fd787eb64f138e06cbd2c2639f47d4b5bc86959467688fc2cb33150f286ae0e5d7d4ce342e4f7b))
(b 100
(k 0x3c5ca59b14af1f4879e27caec59976768789ec9d39cb3509d6b7)
(k 0x3b9dac5394a12b5272c443067628a1315da939f26e95a5daa44bd4b5edda9389db94bb2056f0f97292727339b6b30a16e9da18c57274a95d95e668205766714ca112d668b)))
(b 144
(b 88
(k 0x41ca924e8faccbb46493824d6e8bcb6ceaba328f8b36d819632bb304b712e96dd)
(k 0x49ca924d0152d5703965a9342d2593aaeb30db21a76b3a9613a63abb542a717338ee3d83cb8c9d5b819d82b7354812ed1941de2a3))
(b 164
(b 88
(k 0x2ecc12e43c5825ca74d136c42de25d871bc4bb3c9d2296fd37d4268b0c52dda3d81a7ba3e4e98e689866d847de2929a47d394962ceed14c8136d1f31caeb3)
(b 70
(k 0x3c4319469d36cb13443154a5b9b61f50f47d1ab91e25d946b33942dc274c6a516ee536cf26894b4ed3f2968fae4a34693b17fa5ace989ed2536d1f14d66d5)
(b 100
(k 0x5d8ec719aa4699a74a1672d9c6a8a5b46d5b39da7b1623542edb23e9e4c542ece77)
(b 112
(k 0x9695284a506ab04491d8868d19747cdb1b51a16e6d275422c4db3551f3c98c18c574e878bdcb1a596b61db67b)
(k 0x1da7b10cab8863ba7457102b3050cb42855749f369d42c4e9762d676a172b52dc6794fcc6c3)))))
(b 184
(b 118
(k 0x18a729b47916e6d8966c98e7da3e1423329a2ca30b94696e55433508a53958a771c62b4a5394a91a4b73651a4b4d5394df364d15093a63)
(b 109
(k 0x1e250a17675ca04e7274c724c14272a047b1ca4b24ece1a4e52849331cae8b1e2068c108cb1729b60c15bd9cdb49a3e67)
(k 0x36a842ddcea94849d1c6608c1629b26691a4ea8c18df6548b7519a23698a4eb543ea2e21633349162cf413ecdb42cd73b8c52165b9b68d6a81ba335b93b6736d42b9)))
(b 97
k0
(b 109
(k 0x81979725328c59da361cbb40a5e6899cdb)
(k 0x4998a0d39c24c3333aa4d728478863d5d0b6ea2c1e47d7d897bc58a6b99a608305e2fb35d6ea31673b8b736c4b22c631dcd79f96752cb735d21ab81f6176736e2eb9))))))))))),
(b 177
(b 113
(b 96
(b 179
(k 0x13f505512ba92ac247d2d39)
(b 211
(k 0xbf2853f23cc52dc5654a4a9f6628513150a81)
(k 0x294fe4eb242cd2e0ca8f1fd45284b364a42af31491097509aa4ca2a6293a42db419242d059626f7346d2f4fcf7295213f89fcbce715c52ede9fa74ab4852ebf)))
(b 159
(k 0x55d15215028e95eb797f53292172b5b7cbd9b92a63a5e5b96367173170a1409865f91e8aa725bbdc2c48f2784acbcbd3ccb742986166c32c4c70c6ae94af31ce9ba3d2f3f)
(b 124
(k 0x479d65e90753017e96a13cceb2f6a670cdd2f23a509963f9124a97b3f)
(k 0x5057eb1474bd31c23e6e63a2e7bada4a851b24b94e459de64e90647a5d433b2b259541246509024a9666ad5d3f5271a505398ea428d))))
(b 137
(b 99
(k 0x4948d4ed2d4749b0b97baae64a3cbf0b99ba2e0b340ae4bdaba7e5fcf49f996294855f9575ca72f31924d97eae95e598a5994cb9da5a7dcbc8d89ca951a5188e2a2b922c9128df60e6b329536b7)
(b 111
(k 0x9ba3afb051cddf64da92968b8a347126eae59c9427efbc892d4ecc9515024b67317272a891e6e96225a9fa7d66d5)
(b 108
(k 0x2bcb3324bf09ba59f6324709924da04b33ceae96c940cac94d92a59a5a7db54a29f69fa5b17)
(k 0x90972af09b92aba90a7e8b972bf1263f93e5cacc22eaca96fb4b4f34855e137575f9ba2969ba4d571c44fdf71759af4c9))))
(b 133
(b 107
(k 0x12e3f992a12dc142bd2dcf68e85762f592851d25dbf2d14b4fd26419d66a85e9075314b3f987374bc6197a3fcfd42cf)
(b 99
(k 0x5047f4744a5264e8d2c4afa3aa6a6f93259e3b2d16550526409aa15d9fa96938ebece915d6197ac79c26a99697849af48f2de7ecf)
(k 0x1e6c5474fe7d9865283ea75564fb1cdf2526283ed22931c49d52af4315f6489969493a749328eac40c547b3d170969f6c5aea773f3dd26b7)))
(b 121
(b 99
(k 0x9d32d04a51515c50262a821415794a3d9fd375714aa0862d05352bf422ceb92bcf60fea52bd6554499234c50a5a591a57d06eb3b055a5e7f579725051ecf)
(k 0x16e62a6c4a94a08192ac4d546895294b32dc754dcf48b98ea0a6a62afccf0e2468a08fa7752cf30abaacfa4fb1cb74d99eaf))
(b 109
(k 0x79a8479ab28ba5a33c9b92abc8d13faec742fd569eaba6193a8ed0413a99a08b709f2c6ae8ba5e9fa065225d258eb544bdaa499e62c2935b879a5c23a4d798fa8d92a409fd8ec5)
(k 0x5459ea145d3b057942a52359e5b9864eb7cc747454495484cb24dd24e892a2ee94fd4a5cababf1371d51a27e9313f49d04c745c974ec9b2752ab08605f73f55d155944d99f5d282aea2e4dce54ac5))))))
(b 153
(b 137
(b 96
(k 0x125284af24485274b125c2f56621515518a34baeccb27ea1a6e8a9269e9428baae4ed5d52cb8aa2a0d5e4abf)
(b 159
(k 0x4555ec30b33f92eb91dccb27c59a4e57972b393f4f62ebd28c495665d922a4a7e68ac42ed2e65832e9729545669c8a797c7359d375ca8494a3a4762e91840d75512bd1d92976b7)
(k 0x166c3284932548f0bb50824d7ab32ec5dac6928b9fcb7093ac57e8aa2eab9422dca094a6e967574f4bea7b494764a8d2425f94a4f94224aa145cbf2351d2649f30cbb5e946d9)))
(b 142
(b 96
(k 0x125325172ec4d5928aa528ea2e52cdd2150523)
(b 159
(k 0x5bcfc9aa3aa12cc598fe1352e39b1c5da6a10b01a098ea89669cb3525)
(k 0x9392e8ab1d172852513f94a424a9428e893accb15054f14f90b34c9a4aae929fc45d3b4956e5899a1d32131501474b3346928d09359a429299a5792a8aa3a0e6928bf374e5414fd1d50a5ecf)))
(b 122
(b 197
(k 0xa49465c9ba7f0a15f94a5797266a34c9057ca4b95097e6498a5d946cf1725d9625195e6697e8bbec24a4f5d99e6287f40592399469b)
(b 192
(k 0x2eca524c294cf4951d4993eb707359b1c55cb994ae2a2a7292a6a8e82fa4d3f67a8428d766497e6f93a9b)
(k 0xcf9ad3c0bf4f5098e4e937292a6979926ea9f251669790a9ca6a9082156e57ba64a63d551d051d249b5d89b9292723)))
(b 182
(k 0x16694aec12ed926e6f414842c5f69aa434f1576ca97252ae2fd5553db29e96e5e8bf2ecd923ccda4a7414f2fd24fe5b8e2928e6bd866cdc731416692a8aa920d1a0c9cee5ed9cb7495f6b9)
(b 112
(k 0x143050b16f690a4b4f5bd1d59c6faae08d66d9d4f2c69292c9c4955156df717176ab9421531fe2a94a859e8b8505be8524cb722a94a852515166c5df737)
(b 175
(k 0x2cd5729aa89d2146cdb8a3a9aa533b584a6a52b8beca9936cf)
(k 0x50c04b292e5daf642b2667aae31c9726c8fa58a39381d542cf26cc72eebb2914bae8e6b791e93992ab92f2512e9f91ea598e6793612acf23c9728cb326ebb1d)))))))
(b 137
(b 183
(b 111
(k 0x4e52d524b32e290a76598484f6b99695e8ea34374a32e686254a5544dd478e259839aa670947392cd420ee652cc6728d62fb1baa4ac223ca14767290aa4658ea51992a48aa328935992a4ee429b)
(b 108
(k 0x52453d5745d27b9a469682cd2ef72ae7f1bc9ba5846afe4281286a7a9697a5a11aacb24bd2eeae8f)
(b 99
(k 0xb0acd3917b510736e976a899229f415ca3c9c97a6e8caa0aa2659920e7295997f3d166166815d9f6969526597f2f)
(k 0x5264239a24a0aa26ea427d04bd0521214dd57976524955852154a3c5ea426a8af485720cb215f92a07357d052161899234952a47f0e69b1c566df))))
(b 159
(b 111
(k 0xdd475614bd5945423d72499522a4b327d425dca49696225aa79ec91195425da3b39)
(b 108
(k 0x29ea1ac297a725d897ace92810f75da9e8ba5e8f0a994a5a4b6927ba3ad1)
(k 0x973442bd1e4bae49f04ad5d615795224d669cb0ccb059ca51d5d894a728145c8f53d6750572a10af4768213796a527b475420b340ca51549d395d93f555375462ebd)))
(b 135
(b 181
(k 0x1414ed2d2a42c2979dd3c4da9e5c95349)
(k 0x254b32ed395b5554b55917659d24b72925d9aa8bab2598bb16661d854b34539a0c7429572579625096e4d9766c8b713d52c5ca12ed5217a7345cc34bcd50d94eaed6729))
(b 111
(k 0x1654553b1422c2a12ed3b50d368e8aa1428e977610b350a2e8ecf553294844f5555e4b0a84d550e528ecb4206522daf2b58ee5da2aa7a4349)
(k 0xa4a3a102549729da5a4d996589921b265255574b49b0f6a959ca4bf545428aa433d)))))
(b 133
(b 127
(k 0xc32dd012ed1d031ef329509291c56f3d2c42c65a8e976fb08d50a725896e5d823d6e57b3cbb2c4d994c941f6c74b93e5d87db449d1c56227d6e6598749)
(b 122
(k 0x2f682909cd2f204c32741929cc95860c264953295067aa104954139a957a5098653d25578a0a34a95da92df)
(k 0x4a51a54b7c95364b712d05e9764bd2d274b5179b96eadb7e526452f52d59324b10ab9bab297987292de4a90abcfb)))
(b 125
(b 185
(b 159
(k 0x59a833745ca953c4de4ea5a5a5ba9eb931c2e4a55b95e6396614993b85174fca525d62d5)
(k 0x2e4d51375ca9ea495545d4953cc7738246aa96a3a9f33daab70aea2e5dcdd5e5054f152bb55c652cccf45d7226eb72e4cf524b32c5aadf))
(k 0xdf4f4505729e96f1d3344ddbe66cb51712d9ea4614fa6b34469772331d4b0c75992ae72dd2da4c84fb))
(b 159
k0
(b 121
(k 0x9b065a6c81aba762968d0815da6d12679526c875b552b2506aaccaf4699e65842d849f39c8f4f53654adcb094b2049b2a4cf3643ea5e1ee4d8e67f30c97a5abe4a08da0ae4b30953db55239e93aa1)
(k 0x7f5ca76282a34ed965799e6c84bd548f494cf2c5cecd29e2934b50596579b20fe4bd24af32e46df))))))))⟩⟩⟩,
⟨⟨⟨(b 164
(b 181
(b 153
(b 112
(k 0x25b370cda4a6f41254b725a93a6f252a69b96b1708eb7e92bb)
(b 137
(k 0xaf2c492a926caf42368292a7610abd36db2525254dafc429be9d9b261996147494d97abb22eb7)
(k 0x6cafcb52f447692bb0cd4192aad96e63a4a12ed91fc9b33e6eaf05050b8152cbb2d5be5991a0835aa8d9acb136579be5f84baacc36c99adb)))
(b 137
(b 135
(k 0x5bbd517214bb0a0a157e549ea5bd2415e85969369984bb65765b8a4a15372dc64e6e589063fbd553610b34ecfeb785fc54c36c94f555595a5174ed3754a4f25)
(k 0x364939b257a5a554b1224db5494a59a77252ec1eab123e929da5a2c517495552ed52b7))
(b 113
(k 0x5554926e2d48f5c93a67867a3cb5115504bf3d51b494ecd173b345855e4dd4954d2324ab52a5724d84dd238ed24af2a596df)
(k 0x3d44b51a54a52a4a2495275230773d55e52a8292a92df2dc39cdb37e766396e0cd6dcdcb12e4c7224b796863b6cb9a499ed1))))
(b 179
(b 153
(b 187
(k 0x282b9429b271abc143434dd5e5a9624cd6e6db754931c4de2e5098eb30851dd5e5c96e638b6d1)
(k 0x177494cc30d236c90a5aa82af34437e82679425aa2eb904daee82628b2a85ba5996acb1415f9665095e689b2db16624e9f936bf13692acd614c495374d12de928b84baf4c32edb2e3))
(b 137
(b 201
(k 0x2a56e5fd0d411414e9566196ebb123a8a4e9fc94d1)
(k 0x52e6f2d0a9546860bb9baa2b3b090aa09a2df4e4255533d06dd45594e4a16c96ea0c9416761365256f8fa4e52d52d424a8f513938a6ea15d4f725517534b9c955331))
(k 0x286a4d85394f4b0a9254a73312969b89bb0a65ca4bb6faa2c8ada9c891dccdb9286da84a913794a4a6da5aaf25496a0226f4356c63d2d415092a9d98827596df2de92dd)))
(b 175
(b 137
(b 111
(k 0x294525eb512ecb3)
(k 0x1412cc152f5496aeb5aa69ba2e9dcc4bb0a92ce4aa083d6a74b495175053b98976952a2a1ab2277374b68245d439895217f332cc61902bba485fa14654c45fa9495322a91b661ace4adf))
(k 0x3d6c259adc95285411696daca4699614b94a855e74865d5d494ee8331))
(b 153
(k 0x1974126d37344d938c505969f9b29baba9d97293a722a2d9504b94e5c7250a56fa462f4b32ddc64dcb30a16e966c08cb1acb342a46df49c975783459a910e29b9665bb7d732d)
(k 0xb71429c8b70df9e95e5bd449ed053b71c949d4d42837592ace47a7a0c341d5d251429295ed926d3b5052d71cc4d12c24786fdd4c938d8617373c95374b5555b965504e39e85896ea94b5a329)))))
(b 163
(b 177
(b 188
(b 113
(k 0x5ab543dd6a08552b55f66f89a46ac45f384cf07f6791a7b92e25df65aa84679f66596ab702ba3cb5a5a6e0fb47acad591ab6578329f6ad8fca13fad69d85749e42ddc79944aba8245d2d969b)
(b 121
(k 0x24ab11ea4691f492dc389125bad53b0856294a7495eb2a4a2827f295376a88dd05817aa6ccf1ba6291ab890a59a62678c52bc8d16557ceccfa09eaa1)
(k 0xa537cb710a6f9427a81f6df39ad49f36c46adc52df6b111a4c8fe5798a9b6aacce924a4296e32cc54755d4a41fd8a65d94975089b33ccb30c508e23e9f647ad43f96a7dac48eaddaadd)))
(b 182
(b 113
(k 0x7d0657b97a8f274ab485373cc2cf373deca94ae2599372acf3a0a84a0a4e70a4a9f8b925cbd23c90aceaea6e6edf0cb2beae9da3a215f69096ab7)
(b 109
(k 0x1331ee9fa6e46a4a142d524ea7290b7aea7ea8a971d15741ace6d854d5d49b7ca19ba4a7b98b41)
(k 0x2757e9498aa5214af2dc15e94ced65315425882bdab41214bf4d99e5a96ec909d4956a5581f74152a4c9d5e850936ab2c58a0bd9ba6d252d4cf578934ecfb2d56edd)))
(b 184
(b 194
(k 0x294b313d599ba5a94a4797655a85213cc59d1a799766eadc68dba6494a2f9553ce7e276cec7)
(b 179
(k 0x1f7413cc59e92a08596ce972f4cb21e961fd65a9a665aacc18e9d5a8d57da4aa0a66dd)
(k 0xfe38d2454d6ab32dcbb484a5a929f98e9b864967493ecc72dd2d13f639be5096eb5af8acdcd333cd410af418b55b97a0e6d53758f4bc785dd245aadcdb3cd2d3ec2ce96a4a6e6db56a729)))
(k 0x204af3a4bb314b74741fd933b09b649495dd3f36d3d0d5ae9722935936ca14f48f64d5e529b8156af63b24dd4dcbb484b737e771b))))
(b 178
(b 133
(k 0x4db7c712dc4c65a5096eaf52425cc36fa5209d6fad4d19896e11edf23ab74f4c3a4b5459a6257a4a5b8b32de92db)
(k 0xb93de46df524b7494a096e143239285066aaf285294bc4f5129794261b545049b234a944942db98b24969be9daaaa089da14df4b662d1))
(b 153
(k 0x173414952f0bb5c9b257a769794265cdce74b5314cc62a665d96698857b764a6896f23)
(k 0x1655048952447ae66edf0b71725db7e6e1b6d59896263b45250505bf234a66e050ad4fb6acbc9d988599625bb5416ad56fa4a5bc9e92dd))))
(b 176
(b 137
(b 111
(k 0x15dc5cfd450a1549278e95e5c8b968ca51508cd4caf2e6ea4b52f48a2a689731f48f5e52b8ed444bc9e48a52579a224c919697616769584d13763af3)
(b 125
(k 0x1265cabcb326e6e81c52f31475664c84c97c714dc955caf4a90feb692e15e7f25ca9419ee12f31504df4752ab1)
(b 118
(k 0x27e972944fd26478e6af2e4a926423cca41932548992a5665c9762e67315eb928cbb2a52adf)
(b 153
(k 0x2b685254cb11d6f9428aaec911025095e24c98a7eaf2653d2845ce7e9ec757a488e2b31765092d2f48f2545452ab157a6eb9)
(k 0xa957af4d508557aec23aa16a91d29541254b95e8ca1c48937c8ea849511a50a046559cf424ed53f95235a6e59854ac5972f)))))
(b 153
(b 112
(k 0x4dd4a9f2ec25a911c54b411515052a598a0cb551508ee5897aaf1374d55e4d68296b34b71378aaa28ca3ac525293a465b8adb7cb753ccd4de5ad1)
(b 122
(k 0x1bb2d5bc6130cbf051a966eaa98715)
(k 0x52d04bf2ec2fe7e59a6ec52dca89be93966429760b39398642b7e5a23c546de51a42c326c9f4b4619471511566a5e6e242a0b34b7121a0afd31344106bd6face46af)))
(b 177
(k 0x18761058c75416acbd2105bcfdaa61a425caeca0a5e5d96e151509972f8ea42dd)
(k 0x57d65beb292f375052548c2ecb99ba5e12d5bc971f55f5925a9bae6625d52d2a52304ba54b3ba9be5d96e96b54aba5a1bf414b537a6976b994b4446a42548b14c5aa5b976dd))))
(b 137
(k 0x29a9529525545314ec94a86a0a7692c9c167572de4a12257d356d3651d2dd76ae8abd2e832315132cc32be4a2e2a32cd412457654a632f)
(b 153
(k 0x54caf37cb34ed2d24f1d3345c69e6f97e5999a42890e24b3166af26d532fd768ea4b2312d2859ab5aba6d9965989babccb26c8952d195da4b2f)
(k 0x97d042bd9a8ea825ad4f2dd39525372554191850cbd434acdf5653b4a632bb)))))),
(b 184
(b 120
(k 0x325564fb6c88a426897664d542735f54a932d3cc49942559b65a93a23aa13f99662c644e8de5094a628ee5885b1cc3715c1b942449fcb519d56e7)
(b 132
(k 0x2a4d250c4499294af34488a0aa49434f1193693a64a7213f115356e10e4fc46933323a4fb543260a98a32a1a42a686d534dd2aca9034a74b1264a927ece43c4692f5)
(b 108
(b 176
(k 0x266f34f48f345314e52d119478ce2196a37996b7)
(k 0x1e65fc8cdd244a94ac9d0b78c8afa1c9f32e2221c770ef6724d73919a3330695c9465a8de659a2bb434749a28698aa6b5448421d5647c45ce13b1154d210ce8ea2249ade32f5))
(b 204
(k 0x1e6aac5d4d57d2d05ba4e5a86c442429d5baa2649ba6892a98890aed1182888c84c5165889d29d126d1a483faf5a32dc8b28d0552417d729f9c243a4de723)
(b 216
(b 155
(k 0xcb1498295903b1de92a1a8a9d17e22e708b5b91ea1973519725e956195a4ab29d2ac5f3162319)
(k 0x79c740ef3b57c4d4ea3a5098aaa83faaca391ccc8f023d46c54ee321fd5d4cc8b4fca391aec23dd2919ba98a7268a0ad509d8cab2aa8b52e4bd79a720e6b51dca323c464eeb932d6f17))
(b 60
(b 252
(k 0x55c44e9344bb11d5a9a2d509db6a3212abd27de62729f444875bc5c222c9485ce27b174455350e32f5)
(k 0x13e96c5cf521d332ec9335455d3e5a90e4983d53eb7a9c64a9ae6b2a86aeaaf2316a4fa7a7a9a35f))
k0))))))
(b 176
(b 193
(b 93
(k 0x1114740b94cd4e3a88abab0aaf192ecd123a61ace38a2ac19be6285ca35a24ed04868724f9a25ce66345818ea9f07)
(b 170
(k 0x3cefecfb23734fd2d5b4c7159cbade2e75354555566ff3b41cf716e488fe47936589ee639be5dd5c2a4b9689466396f4f)
(k 0x50507444b7052dd5d28891a62d4474c54bb47438cf4df0913291a5b96254b445b682aa85cd9d5568a7a5b96b4ce0e13d469a4b51336d2a4a8bdc83adee74d)))
(b 153
(b 175
(k 0x15f7591cec316ab332ed3d3a52d)
(b 112
(k 0x15117c71b7ad2abd053d4755d56cadcb4b7)
(k 0x9b99947415542830b5193663b9d5111f232668e9ce68d752d0a3b78a3a8aae5bab6a3891e5cb9a7691dfc6b56d5d9f98e5065a136a3999cc296b65796e5098e4a932c9)))
(b 177
(b 112
(k 0xa8cad232dd5b05dd84e9ba93b3b4f52d)
(k 0x74add4151559222c31875d0e99da16a28aaaa2e95867e95a829693f4cc9b2dd231ad5b126c755cf7b78df475334f6ba7311a85a62a2a0e20eacdd67ea0a7a1d29d445612de66c9))
(b 169
(k 0xc7276b388ea554d9e89568b9d5904aae5a24ec8cf714f7ba7a1be952eeae63afe0d29d30caf474bbb08475335fd2b3d5b4c73de9b41)
(k 0x9d8eda4a089fc1d3330c9d64cc52d2ec2b33b8d8b7ab6a8d04e75a6561474eae4a9575693245356f519184fa0e5bb24e7574a93466696c4515)))))
(b 182
(b 169
(b 203
(b 165
(k 0x1494cd04a92ed5317298a8e9f9928d043aa59e5cb4467aceaea2aababea3992af)
(k 0x13fb3a2c344694c97e8a8a0ac4b928ce2659377f4c547032a66828e92a08f30dbcc95795204aa1c8f30dbca9689768adb45062aae9925497e8e8ab2e5a349))
(k 0x29f495b56f073909a33f16d526b26254936e8228239aacb112ab92a5a3572de82a2aa48a3d15724a9922fea32fc2bce2c9415492daa3aa2b5aceabae682f3))
(b 113
(k 0x2429b1114795682d74d108f829562b30547549909a2a93cc51d567998a5893a1a567243051a26297c50e42f747ae49da9aa494f79859549a7d36424868315)
(b 127
(k 0xb5ab9ccdd41549274a69d2c9344414fa74a32b9)
(b 99
(k 0x16988a753d2dc88b25071d27ba22a092b19141545729fa3a96a6664a2af3)
(b 92
(k 0x2db7f5240ed473f415873dd3316967952519ba4fe325cd75152420e946c853d506d26885c91b111b49d16ea9ac9ba1a35d194c52349d4569212da9ae4e15bde74f)
(k 0x149909e74f1cc256436f3255d0abac9e62fe4ec45435c9934716f0ede63ea0a709a2aecfd150c5a492a4154968d5c21d2a7ba423f9e665855d7515a48ab0aba4d74a31e71508d5595e51b24ef33))))))
(b 186
(b 212
(b 120
(k 0x575153253939c30d2a449221928942c9d39ad4a910b489525593a15289244b69f0b564952399b6132c92a473559a27f)
(b 165
(k 0xa7cb5391a2d5535592ed0b2d29ca16a8ade9faba64d042356e6d9525593a55e16f5)
(b 111
(k 0xa7ae4a32c4b568d9527c83a7333464a8a22f52ecd5)
(b 93
(k 0x47616c3444f34f4d14e4576728cc1c99adea8a7ec0aba499119c9c341)
(k 0x2831b4fcf34e53315d8c992586168aa721874f4feb65f1619fa9e5c883d3e722b3112c31934488ce43d6c29cc2eda24d1942ca932581454a6a22a0ce6fe71)))))
(b 197
(b 200
(k 0x61aec44db3d55b10b7ab243d52aadaca829f69695b485513d622b9)
(b 196
(k 0xc1b6c27693b7ace731849dce4c9)
(k 0x1672d441672d7aee7f2da63b6c42eee515394855156efeb9216116479639b36ca30dd28e22939c9ce222713d58d544235073cedeb6ace9509d2bd6c5651a3492a5093a67c15734f)))
(b 167
(k 0x416ba195ea67a3a5c9ab594cc9fa9e50a66f317319152c0aeea39e6aca3253622c914fa698e99ab339)
(k 0x9cc453f53d1d063d94b723622aca1613ec74ccb7235538e9cf690f585863b6cf58897679d547494f2e55d4e55988cb42c2b9445ea99879c767f19))))
(b 178
(b 196
(k 0xacc648cc354d5952136d5f51c13f0b4e5b673c7468e76c186b1ce4264a726dae7410ac98f8736d5257632a0992b9abe2837331e7307)
(b 200
(k 0x1494e52d4ec16f2d4cd2661d8e509771142cf51b6b69392e58b5b4c9bd8e62b6b93271e1731156dc341)
(b 204
(k 0x868fe9317c10da0bdd728f39d072f4b12d4a30b58391e9db849ea226882baa5392e60e87)
(b 208
(k 0x83b554d42d333d531133a494296972649767ac44172b731cf78c9a26da1682cecb59727093aaf90e27c7f21f5e4f562639b627ae71fd0736d36445ef41)
(k 0x9cdbca0aef3b42d2d5ad331419cac2aca92989d24e4c8d053b2ee235f)))))
(b 170
(b 196
(k 0x49dfd4959d5ba0bcc4e5baa4cb4bb09c9de82549772132424ede9c9d26489cabb7f56d6755d6b5868319)
(k 0x82b54c761d1d4849346455e32909394652131c9332587456828eabb3b07bce4478ee3f97ab9a098e589cf4f))
(b 164
(b 190
(k 0x27ecb2f44867ea9a728a8e6659927f0f754992216a9324f7399e69ca7ca306da2c734f8ae37883ae7773dd5b3f97a9f854c855b5cd574fd969b12173a828896e8395f9c992216a94e4c96d9e687)
(k 0x5ccb4c7354bb3d4a920a8ea82b9a1641d3939e433f3251516f2e587a0a169fa62af9594e4a13ce5b3b))
(k 0x13985c75211929c9a2142c94f97b07))))))))⟩,
⟨(b 50
(b 200
(b 120
(k 0xfaf94eb64276aa3c8ef3f491509f287b54bb2cc2232d4a5fa908779e491194b3156329f466de2599ce3ac1)
(b 111
(k 0x3a4f914215916839dce315cb31768ebdd430fd45d6671a0a9484e984e31f438ce6428f2b38ea1e7b8ec4860e1eb2144d6b7ea1e1de71974fd3743c8e29d1f63a53)
(b 117
(k 0x50a2ce9474ee598ae2d8e31f4e9364777f242a09d238838a463a8294c3c54a389b2488fa0911ddcca5a4839b8c2cdd2579f48bad8f1828719cccf22d3f899ac87a8277a22788df3a4d53c63af7)
(k 0x166a91f49d14cf71fa7785e354ef35a0a244d91f4a6a1))))
(b 196
(b 228
(b 69
(k 0x7d8ea96d51668e8e686b6ca503b8ea4ae311d3f5aa779a2609c61cd666f9d319)
(k 0x71ca5195b91c3b31c4a4f259b044652978a3a39966a10c75288cc34fd4756e7187d36c47254735988ca972945d1d4ed437911d5bb7eb5a2e9d9c745))
(b 120
(k 0x608dd1d1f48b2ec435229ca0a8e878aecd13bd16a115e6a952650fb3c4f5306f2689deb3)
(k 0x2ce336b12d2955f45d13474a9608c10dcb33bd055092a6b0ec14a65b59056fd5f52d731b850de5160d68b2527e9b28ede41f46f5f19566db)))
(b 184
(b 120
(k 0x374fd274d5294d13bcf91aa4ea7705080d6dbab3)
(k 0x3bcfb19474d95084e5ab5f50d554353b3e456d5f8e9fa86b8d6e531114750dada76afa0a1771d554f53e5051433cb8d6e1496eaccd93e4d5414e3274fadb))
(k 0x252f11e28aa0a909878ed0d1323a3c5194b429c7686304b79dd7d6f0c78ea7271aaad18f90a1314ee63c64284ee63d56fe07d63c748b38c2849d3063a1827971863cb53b59dfeb717))))
(b 58
(b 111
(b 200
(k 0x1532d64153d4ad171330fbf8ec3e96678a1ec71320fae33e4d53c6aa1670738d136f88ebe61e8320e7caca87aa62763a5adfa7487ac75533a56b3f58253)
(b 194
(k 0xb338e4edb07938c6e76a0d1731c45c461d8ee4194a87abf7f03ca0dc66da327c93a529da53)
(k 0x14d4f51daddfcf73c4ed4e55f4acaf87938eb6aa8719e4b30ecc720ea72723217911e1c3bbfa56374c14b5076388ce0d5b5acdd474fd21eadc35b73f)))
(b 117
(k 0x1b987bfa564ad194750d63cfc5344c59a0a9587dacc7963a27270476937f1da0a528ee292b3414af35f133c4d611195bc4992bd0f364a5354ef63d1c3bce94768eaf8aea9a1a43d194b52b4767ef7)
(b 120
(k 0x225e2d55550f20c993bcbf3749d0dd44a0a32acc3c4793654a5f976554d1599de7d)
(k 0x4ecf7095b75059fabe9da243ed66529c67b8d92eca52bcbf4c50f9f9f471885cfc14c9a7ba253b599324e9463b95e0bf9f70f3b1259dc9cf756d4b1663e97654d1d06df))))
(b 42
(b 62
(b 111
(b 200
(k 0x1c6711f48ba9282a1e4f5394b517486fe888e34b521a1921446577b20a96a4261df241cf922c7ab8d05c1d6c6a9f287a22909c65251143e5a8b860b8d11484dd3a50543e579b)
(k 0x2aa71ab6a48fb7f50d875bd5f2aa3e8dd1f4ef274f98e8dd2760a23a691cc79599254d54d524830f529b674371c9d4b2feaaa0a7196663a7277cfc2931193abe1c725444ef3d4fd274f7cd9db2b))
(b 81
(k 0x18232abc2fc7678a0a6d90617f493b50b6fa4ab32ec5f8a682895375053befe6d87916d06a1)
(k 0xc1bfa1a9584f63a87a5a9cb04df38e8ea1a7ef10a97193a50abe9f8c1284a3458a656ca157d3f59b640e279608789ad52638dd3c5055097251863d1d5f36d6673)))
(b 78
(b 186
k0
(b 170
(k 0x73adc9d7f274a522d6b61d773dc375173f3c543)
(b 206
(k 0x991f5173c55f38c8b5fcf72ff4728e718e62947936c5128516afd6c474e676838f5eb72964e519ee4b53931cdf28438e32a4a62899562f9b)
(k 0xbfa7e9c9eeaf9335b10f6395e6f93a5c82e9332145d135b94347))))
(b 242
(k 0x16b19d3b3f50b3c53d2d633a76bfa167e9e21f61f2d16f2144c9ea5a9ca1e8982de72e3304dd414e9404c70e3356269ca02fd9385bb74bb3e44e58e35b04e337e2f534ad0d)
(b 210
(k 0x5bcfc692cd2b49c732bea3a4e8b9f420e8cdfe7e1d3212a4a10537eade8f6b0fa1ac791a45b1cc94bdd8251c5350845b64b36387cb1cf751ce30f26a9f2535b9075330e688536a9d26f9c70d)
(k 0x45463afe1426b2dcc7b5d1d0d49c31e4e358509acb7a3a2a7bd4d2b)))))
(b 78
(b 194
(k 0xd791c8338cdb06f99546af972a398e559066d8ec305421d927419c6285b6528dc3c84eadc50a964e559da53)
(b 242
(k 0x28a28ca19ca7b7f31d5f095add49afa0a71a1a35f254053124aaaa273943d05a9c9cf7041b7d5e5c98e528bfcb52b44d4207693b1c2b23a9594d8347)
(k 0xdd4714cf745c6d8e61ba8618e85cb5172d3130c73997321a3dad5f18e16f1d4c54944c7ab8c1bc164ebf9ee2dcb938cc131e8f53)))
(b 54
(b 194
(b 228
(k 0x2d9f4b31e4732942ddc6298e6b28d2419545e736d5a7f3943c45cfaef)
(k 0x418ddbb5dd5357d6b6ad6f0b7a0d7793a8f2b30e15529ddc835bc2de0271a7353939dab582de4e5320ebe16ee34e50f4150b31e8faf))
(b 242
(b 200
(k 0x2ccb59de9c9493bd0f96a26c120c6f966529015ad6ef91bea496e82a26e3)
(k 0x4b4e6b7b1ce313db28c1286737f3dc77cac8ea723a4ef3f57795a0a7192d3e50538c92a9271aaa98a0a551195263a82b550f2aac5af2a8a2739a9c9d0d))
(k 0x1cd171f427e3edddb72b14c263174a42acb52743ee7470c762e7f0d0f15fd192cce336e7e4c52d13190a2683a5a5517e6398250a5aef10b969f246c3e8f6b)))
(b 84
(k 0x55354e34e57b3dd5f0b314ce3416a695b6e0ddaac94bcb3f394acbf16e95966888f93f5113ed7f372752c20eb32bdbe638ef52d2b50c2ce0ea19c682a577b43c37daaaa9f287e6d6f47)
(b 60
(k 0x1827bd7d4354c94aeed781e56f9b526be8686ca0a9d38c652cea72714248912598b92ccc73e952274b321449d0f609e56f47)
(k 0x15f4fcf70f26ca4e118e69f966194a11e4ef27e233eb1c1a4896f98e7ba8e2a71750d470dd8238d432cd4b57c3c9663283cacc6560a1f475b8f75fc638c131d665cd1d3f36c2de8e9fabe6dcacfa3b)))))))),
(b 109
(b 99
(b 193
(k 0x28c2b8afa6f1b4cd1d48d464a926870f621a5c3859208b60dde5e399d67a926043399ec6d2a4715ba7c8e8da1893a4aad4368564b8f210e5be25551d4f521826aa49f3d52510c6d254e6bd)
(b 205
(k 0x146b739c7f11b398f2bb9163f90a49a7c25e59399064aad42896ab09069703d9250a1ec57254814b8f22bb1b4452525a8d964f5254e6bd)
(k 0x9fd9663754751b3f44c64a5b97ab0da51107b4bd558d9fa42aca569be8e897b053d494a922cd728ea7a7e28f9792abe6bc6e535d222549fa4292e6fa4a097dab02bd9889f9cd114a4b7216c32d)))
(b 117
(b 92
(k 0xf240c6c4cd7a4cd134ad0e6945c46d39ad9465bc7412b3999a2e76abafd2367b8a39588dd74ed4e67e9f)
(b 98
(k 0x1b67319c9b22c7f28c43895204e63f91695936ff09bc86ba8aa2695bd412a73b0936ed1362f89b1c4592048e0be814e54f6d87120447539aea2a691652a85)
(k 0xfe298d639ad4c32f481244444594e4fe55815e472f3d46b3fd6a9b0ae7f9564d9ea409221fe9b03b99a8cd287)))
(b 111
(b 98
(b 162
(k 0xe1b1cdd4753c26e432f07643aceaba224dccd430aed5d694849f2b)
(k 0x88a575d4e54314390a726faa239a233315d6fa86b99cef509590e8675b54218b26fa7eed256a7a7e6fa863dd5514c5926d771ce6693))
(b 86
(k 0x4e43ad52a5a432554511584bd2541a642256a357cf6f51235188eed0ae959d66f9434ad39444eb57d4f34a4cd51254daae94a468d8f695a22ff)
(k 0x1269522d2545c9b3fc12aff2a5392b4813d9065293346d174fd26bd2aca3)))
(b 105
(k 0x459644d832a6c814446b11d0e10b6144493085b0c953e121aa8e292a224520c934bafd39126278f60ca6b24d2e409521fe954b49724ce6bd)
(b 93
(k 0xcf2530c9304bbda568a8e649a2edf26cd73ac21a7e2c8971e4732a662073a8a7f25758a49cce12a51545c9b7faf4d5)
(b 129
(k 0x21c9d24c1a64a36a6d1128c7107b528f53fc1e65e734fd3e3f93924a85272f54d84dccd4f45d1b236f54b88da044315c7345d26bd)
(k 0x24a9caf4429da1d8ce49a2e1a56145c8524c52ce3254da7204343a4a9f45d3f1fc3f9ea92a721950a9b09f8c64a7aa5c8ba4d7adf)))))))
(b 115
(b 189
(b 103
(k 0x1f62e5e93649b5c928ea4e9023eab53d0936b8929551db4a424e99289)
(k 0xc12b41f63a31a6c932f50d14340c544db2420d3a528ca38a4a3e8a327d5aadbb44954a1ddae5e84dc94fa3cd174851149512112ed1a4713cc6515199c95214455a97))
(b 129
(b 181
(k 0x40d0c27d2697a66b2a1b551fe4f9266092f42d24215024b95361051975020fe81548ad27d0a3292f25)
(k 0x92d2415b335264aa2827c8aae90254d2545b0a14651464fb05150ff5492e4e899cd52b4b52f4953f11))
(b 117
(k 0x5b03cbcc6d2151d5a95a4097a9b2947f30c475e69ea42a4ac288a8c3f70236ab290ac2798b0a163a88aac12b2da043d1b491a2a5a9090aba8798da42d763a11540d2511584ca9f)
(b 135
(k 0x5263a3c8eb614541e5029288ea5eab4293a2a94b515c46516e57722ba90656a9210285b0a4b21)
(b 111
(k 0xa2d84a4a9479554f34945547465292549fe368ca97ac292c8448d6a4d87f9e49d2b55d4f92711)
(k 0x2a31d089a7d235e9b686a568ba4a8ebcd211132068a8e952484216aa0ca9f888ea54d151da4889a2345475e627d1d1964aad))))))
(b 121
(b 117
(k 0x8f094a54f24fad48121ca112250ada98a8c11b4f99c55408fa4297550876cbca14ccf2ab)
(k 0x27c7d131528fa1ea8a8a4514a8951f4ed3fd3acd26c851394f93d88aca529fa3284fcbd513f662a10d24fa367f9fa8b84aa5d49194911f53f97ad4c3))
(b 118
(k 0x1e4a99ca54a54b4854552135427ed54f9468ba223e94a498419d49524c7d548ed24c7b14cd51f41f656834eadc9104ddda791552d4fc5b5194a55895a7c932ad0ac1)
(b 114
(b 103
(b 196
(k 0x27a92a42754cc50a529529451692273494746b3fabe85)
(b 178
(k 0x92d74b747525213ac3da93574dc12a7f2dc5c16d1e4492a3e89550917494a135b84a3a2692ab6ababe1ff4551d5fa485ae42ff494f52866e73)
(k 0x4ccff45c951217fa4b750a1c85116b8fa44890bfe627a9e4a10ad2dcea368fa3c9ae5294f585254281ee62752b47d215432d)))
(k 0x7fa2a4a94285))
(b 117
(k 0x4e5424292ab510aab24c0f31576a667a942439263f89ccdd490ec7135c9542a8c9f)
(b 111
(b 103
(b 181
(k 0x50e669f174ff48c6f123759feb505dd093a8e8f23da3cab)
(k 0x5a944a11ec4988b3f56a3390e22d8116c674a53f2763a3d8f29527c551591ea723ca94439423a8ce3487fd7d6a498de05594a2a7fb5d3f11))
(k 0x27c1e62a738c2a31491cd2ab0a5a88a42279498a88ba3e72544a126d1145465484831ec930fa9f76a749c9f69289d1495a8f67313ec2328284e63ca7cb55283c8ff20ca11e4e68da569f21d2ad5))
(b 127
(k 0x5149551154fb294650719c9524e8cb311714e50a9e94a1cc8515cfd476a29484b995511e539274a947662a1)
(k 0x22e913b4a125444e622a9fa1d6428b94a4a90a484908ea42d148b9fed71752aa7f3127e96aeaa197895215394fca14963aa9)))))))))⟩⟩,
⟨⟨(b 111
(b 98
(b 109
(b 185
(k 0x27f1b1cd014ac8daae9fa6e95d74434729b8f649a56afce439ef2d1a9e49a6e13d1b1cebf27)
(k 0xaf8f6750673aa5e7fd251d13983a2a2a63a70d6410e95ac91b4e5253aab49f9ea89a5eafa56929594b42a6374931695abe3dce60e09e49c9c612a4738e9f451e3a929139ca2a1265f21c9b22e36fd))
(b 79
(k 0xfd4a64e9ca363d8564fa7ed7e3add13911a5236a944763626b134b47b4764ee3)
(b 99
(k 0x2a48b2527e91d14b27575574fdc673)
(b 179
(k 0x37a54a90f4893040c2a9418391448339a367d14741a7e8da569b82d9cebe6d)
(k 0xda60c4cad0751f6268aa364a857e366f45507294da13956c4d1546cdd2891319d3f46cdd1ed6449e5297a4a95a2afb)))))
(b 110
(b 99
(k 0x9c9b48510a529f44dcfafd06d1f465398f2e3)
(b 103
(k 0x23a6f21c7329475204852246503294d76569c67fa2c1d4a25d92f51d274de3a3294a83)
(k 0xafb3ce695a4e278834ac6549d0f3fd1643ab47908b1ce464187dc8c833fe5e3283ea0c8f57a94329fe194ff304a53989e3ed0a9c89cb04f29b)))
(b 90
(k 0x38ca9284932eca506f369765094a3c90a9b57c474ba3a8fa4a81f65efb2854a48d2b4542263a338de428d2a91e576565232a48515c690a995926308e71d4355acf)
(b 118
(k 0xfaa5174571d4812ec6f2a47b0735787ea841e4222b9c75313c6f939ee8d853d375bc8e111dc4f1bc532865693)
(b 120
k0
(b 96
(k 0x1b4caaf2ec75284792942861a850a49d5fa56a525d89cc6d2d4a55d86a2a1b63a6f07facc857e99e4592a0aea91c47b19c95304da528b32148b4755a4fc8b455c687)
(k 0x214be7d3ad3f59a4652a1c6f)))))))
(b 105
(b 90
(b 124
(k 0x3722cbb44d0d5bcc525e94a7e89886a6c6962a1434976628ae3d92a8685d9a49b174c50ae7b2646b97aa49fa269ca86ababe9d9fe8689f86d5f3fe5e73)
(b 94
(k 0x23b2357d3b49d0d46c062574d8b69babe3dcbc06b1bcbc6918b146ea2634a768da0e7aa4e0fb458e7231ad3797ad444c62c9)
(k 0x2841a58a4f8835a9766e836ad4b6a901adc26520d6a5d8348ca7da3ab5324bb2d98a8525e6093e6e99215f2341c1966f130cb2f5a9cc4fcbb8e8e654a36aea72939828b)))
(b 132
(k 0x3248707320ca298a3a979d64584fe0ec922c7359a7c932ecc52ce123649a4959f8398da5a7391697)
(b 167
(b 94
(k 0x12f62a4a89a6e43923739d645d4486cb42558e739923b91648d254bcca75cfc195ea4d9d71b)
(k 0x13f3d99e49b9caf96645939398c2549134bc59c6d929f192418764d90e458852847d1848b9c8ca0e69f21c5b33c8b19552b5))
(b 174
(b 94
(k 0x1964edd4dd2f24e9b967979d75112f2bcb44bd0e9bc6c3aec2979363ba72399ba5d8b53f50d4d52306bc3cbccb3f)
(k 0x57438ca3999e9b10e2b93627f5f48d2712d35cbc4be029c8a1265bb3739ad420e4e9f8b654896cdcc14e527324e74fce69f))
(k 0x11d26c871ad0a54ad426c8b20e469b8d61ad1d8da5ccf0f79190e27eb1d7d2d2c7373fc33e729fa4a8ea5b2349d6a73)))))
(b 117
(b 113
(k 0x12f4e46f3f9169b)
(b 110
(k 0x11355d271279e91e5098623c8164c6d150e63c94a4ca3a458b6508a193a2b2f097a94f24f89f41c81265661035f1cd4339)
(k 0xfe67294811dc6f1cca1142253074e50d49c734551d3753f09fce4d6498e71306b43a7e3f8760fe6d4d92d19d3f399172f59a7cc730c8f)))
(b 99
(b 118
(k 0x8b1d1618ea7296bf50d4d52924c9504bdd4fa6791e9a93e49a94a912e358f23b88673906c9)
(b 110
(b 137
(k 0x13f8ea5c23b074292eba8f28f49c12397a36979fa4aaba4e6508eabf131b465b0a4a4b5235d465495270da9fa4e96c765e73)
(k 0x9c9cc8f1b4cf1944e6264a473236fd455398388125c9b20c7e99e94a7e7397acc0e72f4f6728e8da0da732165247815c6597c75fadd))
(k 0xc94ba52478bac527cfd38c2269f073af86d494ca9723d92af20e398de4389f8970704fc866b329032f1cd2e45829d7d1b1ed3f4f926b3)))
(b 120
(k 0x1f4ca9913eaf2048b24cc52540ce971fc9f224eb20d920734bc4c656e98a8eaa41ace64f90d4b9fe498ce6d88b21a3d8fa970ca9327d86a5)
(b 110
k0
(b 132
(b 113
(k 0x434932148920c952948b08513d1e10a8f55cce30848df654852238de8f4596627eb7c750f57539455574ac5553fc3a1e7f90197c6cfe9b)
(b 109
(k 0x13f0339f495214796490d09f1ed931b1f4fe8ea6c7320c2369b20d923983544d1d185233acfa9722c93)
(k 0x1f40f6974a8ca25f1b44d0d09f3cce5293eb0cfd07b194a52241f58a9721d524f87d1e49f26c6d2a4a51448526447a5d5ec9)))
(k 0x25a3cc933c8724d070c93f95e6789195d0d25c3face399924baa69fcbd667192f0a89965e2cf3922c59e5f3f574c947c8c935da6c9f)))))))),
(b 124
(b 188
(b 218
(k 0x1153ec789428f8b37da0a10397a2cb43f5426b9ca1b272acd0198c1cf9)
(k 0x15592a8276b474b131495870e5aad2f2e1cb0795dbc2cd55a5a1e50a577f47ca0a0272a625192d23eaca63254e496a62e53b566938a10fdcbd05051faed3e68b73))
(b 180
(b 202
(b 218
(k 0x216f137ce941cd72167d9d2839fa911d3213e43ecebbc9be838fb3c4ca74acc225a29084b314c12cd024996ed5)
(k 0x16761859da6a8354977d4e469b9a43a74fcba8b2dece985b46bc84e56e83aeb7ba0abaa986aa3aa2a7373928fd3c507475db97091859427692690883c2ced24d6629402d024b2dcd124dab7f))
(k 0x5dc5584633ed14957f355263059f0ec652addb5341c9f885a44c548442e7ed53e5011d92d3c4f9405576b))
(b 196
(b 228
(k 0x10b524fb2850f4541834b4096e83c755515b345f6a4a1e1aafb61d6b0ec972d1424ed0b48825a046324d072bdaa081aede4a512c652730759c643556f2b)
(k 0x27ba768d2b2ee1d88ce8d07b59262ba96296b768d311f68ea62d1b470e9b03bad8a0d6d75584a168a568393142ced2852d4742b73952502688ca98b569797))
(k 0x5fc2b6ab35aff8768c3b1e21dafebbcac06bbbcc75e749f67888ab94f14b50b1fa72c84fb0b38c8ca68982d5bfd2c12d2bd6dd655c9d07))))
(b 94
(b 125
(b 112
(k 0x2ef4b6bd1716b9f87d3c4df43e7698d9c3ed0bab9e2b3a3b1f)
(b 109
(k 0x3ae3e9da2d6f08b9d9428fa632f1564593757149bcad69e93698878c156b52d3d1944b51531b387d042de73e6b22c4bada3f3f)
(k 0x2467e8faaec518a978b3c3c6b9faae98a3ee71879da960c6bbab84e6b6c726c6b5ac4757682a5ab5a636747e7ed5)))
(b 104
(k 0x2cea5a5e8fbc48b0b32ed1f789aeb93b42cf279697220576578416cf275bd572971f4bd8add)
(b 83
(b 112
(k 0xaaaf71f0d57bb0ed7a6281a3f4b41d6b56c6a9666698a6b9125d9073c41b2a90b35cc767)
(k 0x3c49155dba72936c52026ea4224e8fa7e636a83ee7e98926d5375013e48ba5aed2f07d6ea16788a11f4eb45a3e3c4c53341349866b3))
(k 0x15ecd2e452926c50c72edaa7c9da5c83c50b3aaccd52be0e570bb3ea1e66a3e216a131c7d47e0e1cebb35cdd979d665))))
(b 104
(b 112
(k 0x296bbbc59756d2b19a7498a50a0367046a5a575705b9ddba1827778c9c2d6fb315016e86098a492cd0b405e2489af1f)
(k 0x75b94b73b41b7273ad6e57aae1b2bb1b4af2858248a2cc71e28382e63f5be165da5e2b0f1499ca7cc9cce3dc594c4ed126729dac13ac2ede2859da74c7d16b3))
(b 144
(k 0x15749c47e0e68ace93a768b13cb3a0ea305bc9e5a8ca76a0a3ea5aae1948115cd116edb0ca8f96e25d2d16dd2de9da068f96ec3aceab871976b751a0ed5)
(b 164
(b 127
(k 0x3950b0797e9c672966314ce8590b5ca3f4b0ca518ce5c8fd0bd0f2ed293945dc04f32104dcadda1667b33a42098c61fb1f5c84d9ed46b70a57e86742d66db13f5998a2197287a3e95942d1)
(b 109
(k 0x484ed38d2d564b93c43b5165cadc2033b739c68c972d128c1ad020d71f5c8962798e299362b6813448fbc4df3951651d2c176fb3a5cedb)
(k 0x76adccd31466880d9c60bc4853956ea314b4096e629b67d94208148b5e021c6b7345e2b9)))
(b 184
(b 132
(k 0x6e98a6fa448b38ccd3648528c14679315f680b542aad9459aa49a169299a8f90b24dbeb3)
(k 0x4594659cbd1f31cd515cb90fb6098a6a8b39ec8b38cd524cc75986aa84d7315215ca04167af47cce47c3b5c8f649916518dd35cb90f1519baa12341029345de2809f2b316680b56ceb7))
(b 109
(k 0x16e7b28c4f234bb0851ad724693627b442e5aa36546279bedb0c1338abbdc235c8a6099b66389e81)
(k 0x3052f1828594224d8a0b797a2e66b5c8d314a151b9c469ae5087b994b74598add0c15b93f39d5742ca3468a35098ad51b6103172dd25405ae5d9aa7b8dd2ceb738d42142812458ab9))))))))⟩,
⟨(b 188
(b 162
(k 0x3550109b679166aaa264cd54d19e59cb426ccf5ba5b1d4a468d526098a679926ac6c405925b9160b5c38e67946c8b1535e9169b4b55217ba326d9f21)
(b 127
(k 0xc929427e9b64aa6b321d6713f46cfebb022ecea55556a2367d4f8919ee8357c9526c369767947adc21cb52cd363133f4f8b64c91e629768a986c1)
(b 113
(b 182
(k 0x3047f26d352a49aa5c26d523c9064b96667a7ebd14680a9a26d9e4ba2a9a90126d3f549928f)
(b 132
(k 0x13f2a42a66722d568f4e54f1dca8a7e8d91ea3153519528d9eec3)
(k 0x167047af6cb5328d3f3dd0d46ca1a5ca9acea192e8da6c53d7a8ea365192f5f0a35a9368d87bc6ccf4791b4bcdc5e91e7b8fa799828da7e7f)))
(k 0x10eb32dccf2bcc5052a2c9f28db69b8d6c325c438ce153273f92e618d6678aac852370af47b9ae6498a529565789facc79224af264c530d7b41236224c10a9719b660ade42f5))))
(b 182
(b 111
(b 90
(k 0x1f50aa32a48d0675588e92c9b5189b224936784051dbc95d52bb1575491d6795ea7bfc23abb6795ed5)
(k 0xa39469f926bb03e9fe835487f90b574fd36598cf1ccdd49af4d50b0a2d764d9aa3849b2a4c73fc7316752b56a60e6ff5788dac2bb8ead42cd1d498dd2cc8b235fe0ae8ea6daa87))
(b 114
(k 0x2354a5db3d07061235267faccab20e2548d2ac7f35d8e0ceab4857615347e1cab4f454e6e43a352d7faa4449524690a499824a98a2a68923485254c131556579e6dd)
(b 120
(k 0x51d354498a4caacb50794d81e51a7f55a0e44b2411aab64a5c9322cd529439839a35072ad2e499064d89fd9cab54cf71cc3eb753d16739a34fea9)
(k 0x33cb32d42247726d3f909352bccf136a947a82bb314475364c91a5796649957384932140fb45b76cebb5583fa4c4dd56bb3cd46c1))))
(b 178
(b 196
(b 167
(k 0x1665ea4cc52d4c113e6b982f532426d6e3e92a479b6d506bd54f507d435496ec7)
(k 0x18247bd4bb31c639ea9bc8413ef54056594aaa87a1a9b84f91ed531e3ab75041471d5d98a5499263886aa4b34f92edb))
(b 156
(k 0x1534faaa1ec74ed414b463abe4f69ebb977294dc4dd7659a82187376aa771d)
(b 96
(k 0xb9d74e7504db3fc43dea8ea82a18599cce723c8733d264b5295051d7fd1c639414743050f591555999307ae8555771d4ee4337)
(b 86
(k 0x7f966949ba679268eaf41329f7a8f583a3ac13542cc858384a5675d7aa1e469fe57e3ab7)
(b 76
(k 0xa0846f50c1aea827fd1c6b0c1499fe2dd592f5417acdd272d686ae64dd9b436aec1ac6a1adeaf8b5a3a4ec7)
(k 0x9355cab23cbd49c2cd7a6791e619aa51cdc2dd3e9da0e86d3c23d866d8d65a92e63867a4c8f1669743431d5e5996e2aeb3324a69f28cbf7b))))))
(b 184
(b 120
(k 0x1ab1d5053551c2ad2e5e93e61c345585727cab36c9c9fd526a90f6e9167984999d55374ab22c5b11696ca58753)
(b 155
(k 0x304ab0a9469763c946b702a67951eeab7a1c8501)
(k 0x49b0d0d3749728cd7314c92ccc15051d1a480847b6ca0d9cbd484e14fc97868a9878db2f5419aa2a5d57b4850f59cc12a680b6cf325e3abb1b611eb51c69aa1a94a7e9f59c875b92ed5)))
(b 170
(b 204
(k 0x3faf739574f7073dee0e79d5c4f97a4796e9e9e73f054a5c8f28caecd8fe152c72cdb64d5cf21)
(k 0x18f8794d5d3b02f64294aed074f5314b70eaea826a8fe11a7f21459952bb1dcc12dcd56dcfc6d9aa9c85bc06ba79a7aa082de02bb31e3aa881f6aec3aa4a52de5b37))
(k 0x5bd5d2d4a5211755b82a56f295853b1c26797664cd6427982a68d54af52d39cd5374cf4f4f32026eaea7997b3cd9e59ade3b37)))))),
⟨(b 112
(b 174
(b 200
(k 0x5df5f1f65c0976fb54e535cd7870a0b363e1bee53586f95a71c7c231ac35accbe1ea6b405176b)
(k 0xcd5dd8756c47f6abb9de9a9fad3a3b3f4ac3b545404d60ed59d04e352545cd99a16611bb46b28e5649d7d27))
(b 124
(k 0xc104a8fced3567e37cb31da72aa4d529499a39acd149c6887d6b8e24c82ce0ee54849d4a859c1c9d66c7cb7)
(b 94
(k 0x3dc8380e2af0735c57458d117c5710c93a3c7d4b066b5e8ea198b51d7747d0b83abea58d72353a6b107cdb06a59a21aa95525052ce8eb1)
(k 0x599df1f06bb361638a3a62c1cf70d74963e4adeed1256b711da38ef6bc51e0aada4a4aac4d7688933bcd5234b34ac3b5b9163993b27))))
(b 94
(b 109
(b 142
(k 0x28483a3a979da31d79284cd42ceda39ad0947cb128c4b1ec83)
(b 127
(b 202
(k 0x47e0e6b04087283ab8d79b3dd1306b63a5e7ba3e372265890747)
(k 0x3aca32c4534ebab9313ad274bc668e254d1f0e8f9da8313d89ade7b9da2e79f3b65e4ea3e0eb83e0c572752f14983a7aa3832afe267593b879f9ac0af3f1b8669aceb3945f2247d2868e93))
(b 137
(k 0x92a0ead37d0b3248ea9678a0ec7254d108ecfcd649a96408e64e90768a84eb)
(k 0x18ebf284d7394ef37c47c9d3b506638bf274ed35916147669acb131d2675c1c20c3f5f835e0ebf7a9a22b52672851d7e6b2752f344c5639d6f9))))
(b 108
(k 0x24cf1374c91a2649d6f90cdb598ee719b8eaae8ba4e75a8228eef3ac2568f1d838569952118a9597893a4ca94bd4752da2d5)
(b 115
(b 127
(k 0x9d63a4c38d5a528654e902831de5292a4fc7d3355a4e9acd1)
(k 0x42ca131c733e48b15a43c286e6af92641a4f1352c817192a12635d1c2b12c8b113719068c8dd3a68d1483a8241a4a2b5267a9f23e58f010ad719f2738e763851dc6ad2247d49c842860ea3))
(k 0xe725420b136a851e0271b9cf93ac931c621f47498f627e899954742c9d3593f24dd6d5639074e50529620b2f8998a93932d5344f90d574bad92ad))))
(b 100
(b 144
(k 0x60bc4f915d0b38c5baaed3b1eb5883d34e38ba4ed52b60b7c7d0d5b93a12bba4d21)
(k 0xafcfd5723a961db368be5c1835f66e27092c4276be5f88b95dc676838e2ea152daa58877d2d5f354cf44c1434bcfa1238ebe67a26979ab6b50d2717f173b46e39d2f19ab5b54e549ced95a0c8b))
(b 108
(k 0x2cc16657ab86ea3b5493015d67572dcc73546e5fb9c3be0e66a165498a649cee12e62cc833852624daaaf91d1aa59952c7add5f016ef5bc8dee72f73c9c51d26eb)
(b 120
(b 109
(k 0x14357738ce274e3284e627a0c8b24cc117376aee848609ba7322e8e296e33f51924cd506b1bb9e7f13306899a21ec53344c1a5e8b0edce33c9c3c4e6eb)
(k 0x2b4a1739e450a2c671cceb18a5682b2b473509ae769163594a2ddd69d14223aa1418a19398a071a867e371cd6b4ad9b22c1ad1a073719fb4550d1e26bf))
(b 111
(k 0x3757c0aeb33e93a50a8747424a18d52cd071412e8ae39a74a9a3bac8b)
(k 0x7ea959abf06aba54a1c49d1ccfd15ce11b552c1052e3e4f1ac20c924ac1c73668fd4641ad164192b071cd4209d828e65d0f5a3a4e9fabf1325582b3))))))),
(b 72
(b 200
(b 99
(k 0x41dc6a5414fd474d720e8282f37ce32fe26283076b9f4217133b86e10a5709c37088d74147e73)
(b 127
(k 0xc12b4a525d05085ce55b13)
(k 0xab2748d25cb3294992bcad0ab8890a2564239b343e57e1af076694941d5b44d554b5be78c5c8ea9283aaa989f6879be569d222f6d4851d4143a59b2b43d2a8980faafb0c1ccd3a5af0b)))
(b 202
k0
(b 176
(k 0x19f4ed63095a095e8e9aea9d9d0744c282e33c4ee0ae179f4f1459073e4f12a6cf5b)
(k 0x4742f242c385e39b3ecb87b8dc771cd15474970bebe61871c750f3e4df464e94856b356cf3b078a84cd354df7b83a4cd88d04d538d0537cf50cd9c982b09bf0bafacf2b))))
(b 78
(b 99
(b 174
(k 0xe356ced0718faef4e447475052b1de95bdd2712d3e92a1f5ae0f93a52a0a27491355c653)
(b 216
(k 0x1af3956c8ba3b470f18c9c63ea0a6bcec3c4e26bc9c8592a7e9be749ea829aa275af2b)
(k 0x304233dce90fd6a9de749ee6fb0c0e6d74165a12ac135c9d2992b7bcf455dae7ea2e789c68e917445294768f07)))
(b 135
(k 0x244d72bc39890994ef3e4f748912ad2ec45902a5216678f2389ee38cf54052b2bce96ba741e513455c62cf1744c55d4785cae0e95)
(b 117
(k 0xf53c50744c8997e78dfcd53a4bf883b34e95fe8e3b49c1e68e9391a1e295225568b8f13a53a6a94c3bdc67d9ae4e8a0a45e27a9aa7487aa749544c2f468793d4f9454fb07da0bc41dba55767)
(b 123
(k 0x2349128c2af2e10eab256cf310c9a0a2646a5a5dc3c1e2954952d5595a7b9aa179ae25695495178384ab8cef224a38767b95b41356267d)
(k 0x1f5fa838c282b548b324ef0f52c9c68389d28c890a311abcfad73c4e9)))))
(b 94
k0
(b 60
(b 76
(k 0xdf08d3eb34993541a5324e8892447e748aec10c138986929c64e9ae3bcc12047d234d7274ae204c1244e929483b5ce32747ea1)
(k 0x7e34a54102693d4fad73b4095349f45e0f9561fb343e9da7a88bdac9d3495609d34a547ec1))
(k 0x28ec135c3f22474a16929ea6aab4a306b96cdf81aa6b38ad0cd569ae16d2a878fb0b0cd71bb68e93a1c57)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x400400040100100000000400000000000000000000000, 0x40000000000000000000040000040404040c0004004004004404000004000000000000) ∧
ClosedState 279 (0x400440100100000000400000000000000000000000, 0x40000000000000000000000000000400040c0004004004004404004000000000000000)) ∧
(ClosedState 279 (0x200440100900000000000000000000000000000000, 0x40000000000000000000000000004020800c0082000000000000000000000000000000) ∧
ClosedState 279 (0x204c0100100000000000000000000000000000000, 0x40000000000000000000000000226000000c0000200000000000000000000000000000))) ∧
((ClosedState 279 (0x4000000400040100100000040000000000000000000000000, 0x40000000000000000000000404040404040c0004000004000404040000000000000000) ∧
ClosedState 279 (0x40000400040100100000040000000000004000000000000, 0x40000000000000000000000004040404040c0004000004000404040000000000000000)) ∧
(ClosedState 279 (0x4400040100100000040000000000004000000000000, 0x40000000000000000000000000000404040c0004000004000404040000000000000000) ∧
ClosedState 279 (0x40000400040100100000000000000040000000000000000, 0x40000000000000000000000004040404040c0004004004004404000000000000000000)))) ∧
(((ClosedState 279 (0x400440100100010000004000000000000000000000, 0x40000000000000000000000000000400040c0004004004000404000000000000000000) ∧
ClosedState 279 (0x4400040100100000000000000000000000000000000, 0x40000000000000000000000000000404040c0004000044400404000000000000000000)) ∧
(ClosedState 279 (0x400440100100000000000000000000000000000000, 0x40000000000000000000000000000400040c0004004004504404000000000000000000) ∧
ClosedState 279 (0x4000000400040100100400040000000040000000000000000, 0x40000000000000000000000404040404040c0004000004000404000000000000000000))) ∧
((ClosedState 279 (0x40000400040100100000000004000040000000000000000, 0x40000000000000000000000004040404040c0004004004000404000000000000000000) ∧
ClosedState 279 (0x4000400400040100100000000400000000000000000000000, 0x40000000000000000000000000040404040c0004004004004404000004000000000000)) ∧
(ClosedState 279 (0x800002440100900000000000000000000000000000000, 0x40000000000000000000000000006000800c0000000000000000000000000000000000) ∧
ClosedState 279 (0x4400040500100000000400000000000000000000000, 0x40000000000000000000000000000404040c0004000044000404000000000000000000))))) :=
⟨⟨⟨⟨(b 62
(b 66
(b 242
(b 202
(k 0x1776bda344d6f57c96a7a0fb2137e274711161eee49a5ef734677aeeb7a3aeb1132acfa759671f)
(b 212
(k 0xad5caac83284a312f89a86ac9a293a17871135c936ed06ad1d5a509a27299a93)
(b 200
(k 0x2aab90ab2bcbb8e8b7acdde64866cf6162bd076b8bf61e266b17e5699a6a9766799262a0c57a0e7c9c6909925d956eb0b34998a5d97e769e283c7c9b)
(b 208
(k 0x22e85b6c8343c9550c8b07ecc5b6cd26ca147c35e0eeb)
(k 0xe325a7c93137ca135d050edb0c4c44d2261967553ddc77339cdb47d870fa7b9418f9a27ea22839da67d31344d74f5073bc4d966eb49e2f43)))))
(b 230
(b 144
(k 0x27e40a2eb323493126bb0495a317c3a6a49abcab1266a8bf2ecf9354939aa3e166adc94e524daf47e0f4b)
(b 200
(k 0xbfc3d54b90faa5b349543c2166bc3a9657b7c1aa83a4a261ab1342eaa0d7876f893878a49f63e64ab41adce719aa08d7233cbf499795b5554f51fa5a849b)
(b 88
(k 0x126ad0c989a167cabc4bdc65c9cebb33d4b2ac1b7139fa96aba4e8f8db49a2eb3)
(b 46
(k 0x8995e7ca2f7336c41d5d1f354930d623e4dacd053c42b4d6e3b9819626bf344c56dcfc559f26a95e2cccd285275f0d77c9427895e6f884b559a3dcd75550b37d3f71a3f4b)
(k 0x9fa5e4de1c430b304cb9284d6218ad2e4db5588d17035b34df579b64d9721079f9ac4b0aa8345c9b5986c93)))))
(b 200
(k 0x30dd7872ece730e739aaad0d6b90759af0e5ca3e418a133526b3)
(k 0x36c5f6aab7cfd454258f49d5747d7b5dc83a3e55a3a9f9b6cba5f5f07c9c72fb9aae8f972224af2e57724d1f346866da2c3e42f598f941d8f5dd1d3255e55b46eb))))
(b 42
(b 242
(b 81
(b 108
(k 0x1e2db08964be42558a66ae492a4259aaebf11dc3a96b7a4e174a9a38f53bceb5652742d212feaed5)
(b 109
(k 0x57c2351c950656aa0e6b24c4960e6abac5492a348f66297649a0c506ae8e883d251daf926db)
(k 0x2aedb5c947355575fa8430dc696a0e62a96af8abc2db6a93ac2e68e6aa960bb90b54d93a4c50a55f82a4a126bf30cd5324e23bd1d36dee092452fca922d06ad)))
(b 121
(k 0x24eafe1cb13ac20e8336d66504db82885c1d316688368dc62edd7570a1839c65d8a1334b125455f0f0544dab2f20a98a4e6d9ae758e33e50736e8717)
(b 131
(k 0xbb3350535cad2c412b1d8ba3e76962829ef4305d96e3f4b09559d5c3e4db8e92744cd759a0b5f)
(b 76
(k 0x4a95a6898ac3334a1056a2e8336d86669c6759a267abc45e86ababe7692650afc11872c1cdf38cf94195f6d9da499d6b3)
(b 71
(b 156
(k 0x42cef334d744c30ebe97c748b)
(b 151
(k 0x22482a8416d665797645a540c5665492a62a4e8308bb460a166494aa4a5f906b1)
(k 0x18752cb93b57749c2e5ae15e5d2ccb1b0af61ace942cb1b48931ac8b33cb92c6db470b361976589735729666a0e8e9629ca0b5f)))
(k 0xaf8591a8fd5d2752c2548f5f23a8faee9396250696419ee08c5797261a0e899ac5d96683172b1a388ebe4952ccaf41c83bb6be0e341b0eae55))))))
(b 230
(b 144
(k 0xd52c4a13350714141daa8c9f26d926b338c45cc96a9c66caec7290541cf98b9c649abc719f26895e0fad528493839de1f3255262ebf)
(b 200
(k 0xf938c93142b92bc93ac42e63e334b344cd645842d5ec324cad418ef589a42fcb3334d611383e1d06730953b4235ca12498b32ecb914274a164aafccd354d62beb338cd52eca94183452727565627d)
(b 88
(k 0x20e1667abc394d6bb1ecd10284fadb394d920c92b332442db67b9ea5d92650a3e76a2ebf073419ee216db20cfa6c8af3d51728592ad)
(b 46
(b 108
(k 0x49e4ab3334ef27eabc14f7)
(k 0x2cce2719eea5ab444d663897ea59ae67a845d95e59abecd17e668569f4a149daa30f2f57d5e55d3152d0b35d1349dc6830a93e99251850d5d5f57882d34bf38d5a1cd3f28c6b47c834bc7b24d66db))
(b 81
(k 0x27e899725f99a6b82568285cfced4450757d666b17615f8f9b6473656638952124c549d625b15257d0b4f4d74c51149d2f3d44b0bf2a8e2835985fa34c55886ce3)
(k 0x394d9184b10485926b5797e5c96256b342a506e312a58a4e12a5b85bc46888e2c447d2a58912692d8c91d4d91a48d1b2afa5e713595f42cc949d2f2a506498f6b3))))))
(b 254
(b 200
(b 81
(k 0xb939c9342457dcaaeaae7aa2e6a87cbbd1d35c6bc1c4756232b570f4309527a93a3a83c38bb7397212b0735563a3)
(k 0x172c34852d292a1c1ce3127d1a7a8293d858b95ec6190654972589a387729a43e552afb2e849d685926d79ce73))
(b 144
(k 0x1075ccf938d0536d570f95dd214770e6d98783a2207c9a55ed52fca32ece34862f43)
(b 88
(k 0x20f734aa3f3f35cad49d571ea8b9425d87d286ae72a0c4768697b6cf7)
(k 0x73e8c419ce6dd54474dbb7885e1d77c59c68f88ecf44aa3ea2a3b0738ee67bcfd7b0e75883ec5cb36d917b9d5c5264e85a8a42d458385993a8e96c589070724ee6cba5f5f))))
(b 200
(b 81
(k 0x20d5ac3354285ce7c9aabb334c50bab906b20eaa5ca12a19267589d1ac934b411b9cb9bc883a0d133a6beb30bf8ca0a4a9727c9aab1)
(k 0xd6af2ecb12e4aaa86bdab6b3050accbb418d682882cf50b3456227ba363d612e57757d435ec498f128506459a2589735b729a41ad664999a629d661d4b50d093ad5e719ce73))
(b 212
(k 0x1975ed133b5ab0d2938b17297ebc976a292676d6c20df292a0e82a266d8dd8b)
(k 0x10775b4697ddcdb63daf6ad2739d7b0db8bd0cb90b10f96dbae7ebba4e17f8735d2722c4b5b683926719f2eb8bd6c4d51d61c717589f9ee6b20c8bbb92a2eec3b47313de5f4b))))))
(b 108
(b 230
(k 0x6ac4c44d92688e25fd1c0fabb1d4af24daa6d9ce90c1427ea3d04fd8998a68b34f10493e8ba6898a0fa4d414ea418e258d27494248ba68c1461dea6ac4c469a271348a388c0904d26b3)
(b 254
(k 0x107c3cfd4920d055ec6dd7c10f68aaa979ce0d55fd260f87d1d1c5da5a20ad157daa8ba4a498a4e1e0e4bd17525b763)
(b 200
(k 0x20e49afcaf3944989eb24bf4851dc3be43a92682868cf5594752f4852720e1ca0a8c9a313c3b5444d9a8c8e21f60a8e9e2e7)
(k 0x226adcfd271554e5214f70ecbb1ebda0eb7c5c2c6f16a976a5cbca588ed6d132cc37414d2c797ec584d64ed53e52f41ec75f))))
(b 96
(b 109
(k 0x13f08ce736d2f27e73c5d5f2b6978d74c5253aeaeaf83a4d2db39caf4650737e7f871beed)
(k 0x3558b8728c6d90a7aa2e6a9d6bf39ced1878e9e264a2e30f213b60a1938775abc6a875d1d3f475174bd41c3abe7687d415cebb))
(b 84
(k 0xbb669b631a4471274cf2a4c502eafd5a314932ed66739f45f9668b9ea6aa8e729d66694761d173ace557976c9)
(b 72
(k 0xbf0c985912899ae679daaf2447d0db5f992579266c9ca0efada824d35c711839fabedb668f6b3082b54cf3e4e72457613f6cb8c61e267d22d7e3647d3348b648d91c47b23566ad)
(k 0xd2a3112519923292620ac524d3f45cfab30c51b849afcc9b19d6ad)))))))
(b 218
(b 26
(b 66
(b 144
(b 132
(k 0x859a54abf0d2ab24c8d10634a3e49abd1706b6a8b60b68d1a62e41926b3)
(k 0x1ccab83d1d3f0b3639c65291a5097610659986a52edaa22ae33a5013e4d51664a9af0757d2c8b839afcaf44ccf2ae8e5da3e93))
(b 200
(b 174
(k 0x17e6b30c930909cd7e59986e333c2bd9e6498a61966d50993599a689be1dea135cd537e3eb9)
(k 0x55b24b338cd52e4242e32ad7e24cf9599aa3354b5cbbcc3156719aa3354b6f4cf354d652d2612b1f43daf52d3d345730b))
(b 242
(k 0x89ce44f5b68f88bb6cb95066277d5c226b933e3f5f38c2cc335de5d9be6bb8ccf359f28f83e5e287a033144db72f)
(k 0x2bc231565c95e44a426a9acc708d1ad665c94a57a1655a5e89b6c2cd068498e498af9acc7559723c455d2f98accb942cab44db61b))))
(b 42
(b 144
(b 132
(k 0x7b0b33d8d63994234cfc835bc349065791a399435724c2feb717)
(b 202
(k 0x11320c734b4354af61a2649cd47b1c6469a28f8f689ca4638af20cc7d79261ac7316e26a48f617e6b1ee3f07)
(k 0x6ab0caf3e4c91ecbb0a963863a648d5f992699766b38c17e7344ccf10e8e418f62da3e93)))
(b 200
(k 0x57b5c5b24c8315a57966731665c96232a5e689862846b39bbc5b6961215f9ac93399630b02db0cfa729aa639b219ebf2bcb30fab9358c531c3e942bf142b330ce713)
(b 46
(k 0xf6b347c93425132bcb1061a26e333ebe6a8e3264af1ee9649a0c4269620acf2ccb131c73978166c771cbd0947e266b)
(b 242
(k 0x19ecbd2ca09b6a5accf13b5171b6a0a3e1decd36e7a30c731aa8bb6c7b98d5c63a0a59a5a35a262634b2c4254ef3293a679adaa30cb331c2ecd7131ecd7718405aa78943310c32dc4db72f)
(k 0xb1abb9d5f24c831ecd12629fa12bb99f4b0739acd75999e3d98aa2cbd0b30c1ad1a3d834b551714a8324c3667e629ee624d5075251707d334b64195f5785b6c2ecb335abe41a963d972639b713)))))
(b 132
(k 0x40662d73c4a0aaedec2d2f38c71c4c0fa7b829124998e6b8e2078d07173f3590689acc153056297e7195e0a56ad5d9a7881f33194a8a6bd5d5f10198cbc6b24d1759d8c1665b468891ec8357926eb)
(b 142
(k 0x1a74709fb3566a38c91249d569acd10a542626629263da5ec713aa5a5e10524d1d2f899e2b1)
(b 92
(k 0x3468eeb3bc31dd63ae3e84d2c758d64197e355627298f13)
(b 72
(k 0x2247d2c47131c294bb6a99228f8757c4c7b1c659912a591a25ebb37ccd2c4c7235aa67c33e3f4b41451f0e76c4d5e651aa6797e599766999a63a7e0c98998f474bc3355e5897659c7e969d)
(k 0x44d9aaf344d309d698fa7598e8983355ec92ecc738c874b)))))))
(b 66
(b 132
(k 0x28a1b22cab2028ba7e9aa822ae5e283574bd17310bf4587486d666a9e28bc2c35463579328b9d26891a55926eb)
(b 112
(k 0x3368eab3454b0b3ab8ab6ccfd5de8f1f)
(b 92
(k 0x7ed2d3f31d1715b1f17e5695620ead5998f470d150966639765595eeb)
(k 0x7c9568390ce33541d61b5994256976212b32fcc73acd1718c73adaa26b0922c12a43258e68495617bad5f4b1fa3991a6395a19e668e7075797617e5d98ef90c7cfa12c3abee3334e92bd566b))))
(b 42
(b 144
(k 0x4e9ac57c1cbf38cd102fce674ebe8e9330c5053a499a217ee93460e71872a0cd71c4ab9cd5e31d1f3dd2c4fcf66a9925fa2e57926db)
(b 200
(k 0x35b4cbb2e4932c4830a5359ca8f874a0d266a97258bbc61906499a6093619ace69e9a25c9630b)
(b 88
(k 0x1f56697a9661a0c7345d3f1ed1f24c09385c1d4b9f859a665e6b2e47e8c32fcdf1ee16649ae63a5edb)
(b 46
(k 0x7159cc4f6d30d53d93a399c6832c44ca96978ba1c44b35cc7468cf3d9ac30d053598e5890693)
(k 0x73a1e3e9d25889e36cc720cb1162979ae5c9fa749f4b60db504cf9f89997cc4af24259b5c19adb30e7f0b3586c16d2a638d65c99e7b)))))
(b 132
(k 0x7d9783ed5c6a98f2f1e31724c649b2fd599c73110a63b5c4fcd607b0bb4ce26b8b322d174188d41562314bf2c4fb0b08d35906408f63e926eb)
(b 72
(k 0x132b324c33d9a6babcb131c2fe124995e8f86bafcb3839d6638b3979947b1413f4e924c36258c6578f642cd7af867c254935cc7a58989ae991ee5e9d)
(k 0x8315e4481a4195a2758e6ad2cb10fa52d473ad0693097acd16a395741d474bd62e7))))))
k0)),
(b 194
(b 132
(b 151
(b 125
(k 0x262cd3ed0b50d3d37d0512d81a0b0f)
(b 121
(k 0x94d052516998a52bfa4b030828deaa50e83274fc5059a9888950ca1928fb2f)
(b 137
(k 0x12a57a7f2524ca542c24af757ae51911144a16508a5cc47137c52a864abf)
(k 0x1251864e9aa5c99b0537d1911d92a32a1a9a82a5e19ac742cd924ca188acc4a942528fa284fb2ad052558a0a1a0c45194a4ab2d31d5fd8edd))))
(b 165
(k 0x1f4e335cd1324163251f5ba68a3ac5192cd062b74fa1ed272bd414fd5f19b2f64a3af511d6e8e64d9925290f474d2578599f4a57db543270ea89664951d9f88ecfd5f59e5ad9)
(b 137
(k 0xdf97c94fb36511324af464a1335151318a9f66685cbdccd325774fe4a68a3b0b28664942a4a625693117ca135c579b264943255f93149572f5)
(b 157
(k 0x234c3324d737cc5354d90c54c9ab393446f9aab317e6e9b2619665c9a31d)
(k 0x7b62acccd0d31d344355665283e9865f98f1d6e95e6686ac74cd68becc9365111ba6497294a161928d4bc8b35e7214993ad2dd8e9210aacbe229096142e82c94759af5)))))
(b 112
(b 108
(k 0x3341f45e64a04111f2649d29d01138992828fb1dcfad1)
(b 72
(k 0xdc52d3b773b5973451730c0dd565093d66a0a6f92a6bd7c8b068ba4f745cc3274df2840e13a2f8e2ad1a24eb34f1414689d2d71bd9c4b6ce8ea7a908ca33556a58cd414d538cf943da347)
(b 66
(k 0x55d5d474b4814854b052d428111878a840d6194b0354343da37f10b285023e97e78885a447d3c58645878b3556475190ed569af2d2fcf122d1768d9c21a9ec2d2124d02a085688d56f7)
(b 78
(k 0x1f53a68b2e23056c9446c32ac66afeabbdc64ac2488225286fb8ccd289e2254f7414a52b4d737e161bea5335a204b088aa17d048d1748911cfb67)
(k 0x6bd9c59d5a6b8fad1284b3942789123e9be4ab0cf7)))))
(b 92
(b 120
(k 0x3144fde27ba0293b74bf3bc3c54a24ea3cf5665f9425895a2ff3f51da2d5)
(k 0x1760d3471f58652a0c5f1acd10832bd051ad86718be4646b415a2a10a389ab34150f688e34849d7b906ad027c15a2709ee55922b1))
(b 72
(b 137
(k 0x2765e24a5b5595a68b3450acc6ba5e5699a9092555a32509a2bf12a17e1b2455ac3)
(b 157
(k 0x997a962c930d1d364d737c1f6ad68acc8b1165993268a3abf)
(k 0x132e93c4df294464df68a027a9d278a0a61992af10578a5e5895a5f8b0c2d19166ef25f054e852c2ca9274af3bcdf2858615a7d2c51d254c712af10b1afc15a2d5)))
(b 202
(b 42
(k 0x71a2c73354669766a84eafcbb3e8bb2bd191cd421a4cd0a97193abb6fa0c232b3324ef3451d6ab1c0fa5b6a9a2599926695eb1)
(k 0x57ace3e88cdf040b7d7e9b1314e98666857b0ca5205be831194c50359daa68956a3b1c19a9d6a90631ac4097ab507554e5f28e942639e21be8359c9535cb1578a13dc13abb6f9428335dc643))
(k 0xe31bab4a12ac06f1d42d19569be4a9436751c64976f70379790215a3751ca1618e68307d0886e8e882cbdaab109db38e6978b14bcd737c737c99a09d205114557664cbdc62f))))))
(b 170
(b 202
(b 144
(k 0x92b8cfd4e541344dd4549d12541cd55f976559a26393b19)
(b 120
(k 0x13add8cbc4fb059cfdf61671d49529344b178b54132d7475314667e45aaef9)
(b 108
(k 0x225e23ea4a4186c671ac9fa4cb9336112691d44e9aa7d2d8d6419262f0d505b4e9c55b2ed250d9264f)
(b 72
(k 0x354ad344f935cb91876a9ae859ee45a4a49acc6a8f73f55e5c956cd)
(b 96
(k 0x9298adf3540be816faecc9)
(b 84
(k 0x71c2cf1233035fc50837f3725284284865de1dc67ccbc37d665f976669414550b0a140a0f2571d5c93)
(k 0x2ec2ed5b676bd252548b37ca10bb1199a6297e57dfc932e422c8649afe0bb5c90c935fd0239956f7)))))))
(b 112
(k 0x3354135d5b1025597c8b2c64f6765d6b3dc6b2ae0fc1c67bcb46e4597cf155ece8196343)
(b 92
(k 0x8cdfcf93ace318f4337cb15bc1d6d5969c7272b61b861e1d07bf8c337cad7b90758813d52d130cbf096e1e86adaaa39b558f3f)
(b 72
(b 196
(k 0x19aa519463b06b3167b5b06ada752f15a66ab6829194758ed120ac3)
(k 0x96a638759c733c4f907698e37b3871a0e7b93b67c39d74330c2ccd50d91641dc67c9868282cccacd04441411b5aced5107b5b8f372f))
(k 0x17f07344eb59c354be639f25597675d0cb11566a96327)))))
(b 50
(b 242
(b 132
(b 188
(k 0x364f6951f4ad3340fa4745a666a8ceb326cab0af8299ab3892bc4a9354cd989ea364f53c4fa1667b16d42c90cd26cee0fa5291c69459422182a9d4a52847d44d06bf)
(b 184
(k 0x524c551622689a4a5534f938cd956416759bc525888559f4937ad04af2629c9beb3a7a7c95ba685799c7da08f1284df3d4d5afbf43e5b2719ba68a0a12655d7c8331d05444fb1d)
(k 0x23ab7a9a758c938d15464d13d45999a71c46ae17f1137cb90f1a0966c91e2d115592a228eb8e0733)))
(b 112
(k 0x858474749cd14cc33666a388e84682a2e98a174755c285c6689be4a9af27b39dd4b)
(b 92
(k 0x3dc3dd76619a239a4ea11337b88e75a2e68a4ead52c5293a5d8ca4095a831868c9aa89ad6a588eb554d3ecbf2ae8ec7)
(b 52
(k 0x639429d0755f864a0cc518cd94e9761472db1c8357d2f6a83dd7dc6ad12752d3aab0cd1dce6649ee364732747199a75b2506af)
(b 42
(k 0x1073dd193e4e31ed131f49d12c5b3ac8397e6497638ccd3265e8328e638b65d8ce259163d86a93a56b3445afc7b31c40a8e6aa268ea327caec1ce165f9769794264abd074b)
(k 0x2745b3acab12c8b1cc166894095a399412fd3a1768b3ad5e83))))))
(b 218
(b 132
(b 188
(k 0x1c6829e2c92fcb32aa59956668b72514a4d95e599077f050b45666e95214b211f4d7344a13c57e8b)
(b 196
(k 0xd11416198e599a262a0f2938cfd1e25f942569be6898a4a5071a495534e32fcc537d6620eb338cad92af14155f1906ca95861d6fd5f8759ec7322d6662894dfc8b116e3414194c99aa5283bad5f25)
(k 0x41d0c5b1e27199a64925a1a327ea970359c41ce38c9075ce4a669eb57)))
(b 112
(k 0x284cd03410764b368e87a2a8c87888cd18bd9d4b)
(b 92
(k 0x344be11ab417c239fa8ea11c6769768317e6f95aeb0bcacc91274c52b4bb2a50f2fe7e75907a39b2c7)
(b 202
(b 42
(k 0x22cb32ec5d9665095e6a86fabce32ed9a64a0c355259fa8ec7034accf94483dacc5b2a4bf2ec836a845bf4731edc60e7194947b44d5eeb)
(k 0x27ec72bcd737c231cc2fe825d9021cceb57a0c1857e3548127576559d2628eb2fc6122cf1314c957a6c508461764aabdd60755fab43ad92af4187caad193458e43))
(k 0x232c74eab4bb2aceb0a3b1c3dbac6356976d522e418d9325d6af20e399124ea5e1cd134bd061f47728433626831865f97655bac875f)))))
(b 132
(b 198
(b 144
(k 0x929a5293445fc74fd)
(k 0x3f503334d159d2f07d2db8c31edeb3c74599e21e303688fa418f120e5e1ee7320c6324e3b7f092c1cd2688639ee5240d3f49dfa1facd978551cc9b1f63a0d2bf334d10f6f1476228b))
(b 190
(k 0xcd1f52f08322e4a8ca2287d5c3c6d27cddceb0bf419d75f111bbaaa94a328e9d78b08b33972318e64d9d76708b20d7e628bf316225250f689720b334b14932e63a106bf97894d5d5f20d2f26d5f7f)
(k 0x14957d734c51d4f4eb4944650543d27bba62af82cdbe50c950f57cd149c5992a569b2638fa829c668c76e73f2627aaaa3e94245a0b2f)))
(b 96
k0
(b 112
(k 0x11250a2eabd9c2b471356ce50d0cf7)
(k 0xaf3acc93449d2fcbb2ac1f50706d3a459d6508c36ab1c8315e55906758b316c7b2665f9768317d7c1cd8e143732b4ab30c83a38733ac830f9559aa83b1cc3a1a6693))))))
(b 218
(b 26
(b 132
(b 188
(k 0x41cf537d433ed3141426282a759252a0e968863f4e30a8aff37075fc7ac170f133c4599928294a06b5fe6ca17186cb24b338cfd66898b8c0d6daa3662c9374358b6a51ede325)
(b 196
(b 185
(k 0x1e258a34d12b47b2bc1f526358e63dacce31924694a2d962eb)
(k 0x3ac17ef13466a6f98e629c65987d4e4e33ae0ebfc64cd3d4335920d2c92b4d73e4e324e6a398f6a6afe464d7324cd192e38383aceeaf1cc932347b2c5fb25))
(k 0x1cd5f0839c7191c6cd967253aeae0df90dfce30f1858a1b246971c96073344cfd)))
(b 112
(k 0xb1345673e49d22683abe44d17b393a81957333c55752c133212f8ab1212fab4c9284d72744613307335492541f4be6f92a59dae44b454b21e4492aab1c66a9a26b9be85c4cd747)
(b 92
(b 200
(k 0x1671330caf38cdf43d2131490a2675a1e62a0a41ab43e4fb689fa6c9de6ea0ac7)
(k 0x5fc4c9496287a4a71a0a568d641d0f0b3839865f9a3195fd8f3f3b43acc789a9241a7e20e89acce33f4f9ad98717))
(b 72
(b 107
(k 0x15f3ad131fa76a06bbadeb3cccc3ace39889b24cd59e667cc5d051d6688be6bab6b38e682cfc345218ba8296a669aa7a82a1e94821b262747)
(b 104
(k 0x19ac92cc5698e6cbe5193b49297e5688a4492ae3)
(b 115
(k 0x349f51322441d4a7ca2e9aa968ca42748f946994759c6d12327694aa38869d)
(k 0x28f1346b547b34451f0ef90d17c8404fad141c9d6aa4212183a64eb6499aad070b4532b138c27e7b1cd474bd0544daa71912142d537cfb33505154893c5a21be8d1ed3ab3))))
(b 52
(b 108
(k 0x1d6c941c911f4f94bc59e7e97922d5)
(k 0x2bc285865fd9cbb064a64bb5697e66864ab4cd1cd5e830f9225325f9428287aa0a7d285aa7899a5db1c2655f6a9c66497e5188ba75765584ab0cbb3255f1ec61a2e39a0d5eeb))
(b 42
(b 202
(k 0x57a8c4b0eb3c4e3448ad274bb3e94a5b04ea645f979d6a39fa0ce6557a0c4e906719ec41889d1dd6b39a228ea56398a73)
(k 0x464295063da269d1cc0f7135d8836197e688e6e30ee258e650d1341962af))
(k 0x112631192d9aa469f2c737c7305dcbd3a309123987312c5f57a0c19ac9448f131906b1)))))))
(b 66
(b 132
(k 0x3f4b34a4cd31406fc957e9b3343694abcd102bd93312b4b337e4b2f)
(b 112
(k 0x19afd06b688fa87a6a98a534752d0355d17)
(b 92
(k 0x2537f68a84bb0a1acda2ad03ee32d159b1cab)
(k 0xeb55ae66a98e431667c97655a3223292afcb32edc60bb4d95a1b6a837d366686d672841361b9fbad5f4b0734bc9211ab368875cfc7345d5e20ec716d5f3b5566b))))
(b 42
(b 132
(k 0x2bc7b40d7f57d6750c14ac994839accb1036458e62d8f6a58c81ad92cd0cc9307eb34ebadafea51ee4b3f0b63d8fb2f)
(b 72
(k 0x31c2a58e56a5e8d284d108d6398639866689c6a52c4334ee6a9423892aaf2e45998e7b0a161868aa4b32fd8e5796293)
(k 0x7d13f5898e6196caf2e4791c48b0c349ace7715f7598e6a9265c9ec7588baa4b3639c65799aaf9cd2f)))
(b 58
(b 132
(k 0x17e8b334f11f4eb0c931e5217ef12bcb137e3209b32abcb32c47b24493262d19bebfa964b3f071afcc92b4b32c64b2f)
(k 0x2748937caf10c63a4cb157c18e5fa94b122986318a5a751a979a231cf628ec72c5264fc714bd4b14b66b5d0530d5e6b))
(b 132
(k 0x5b20e94a1e2aeaf61d6f5fc8d92ccc3d8563b8b64a46621cfd2119a3b833456670cc7b928872f)
(b 72
(k 0x264a51f47131c954bc639ec9994a9091aa3a964c8f62be5e65166730861b88da3abe97a74163199faeea5abe5ca422e68e2e4a52be2e97b4411ac72e4953368e819253365eab)
(k 0x588ce318f63b95e43021d1ece3e8f6b926c73)))))))
k0))))⟩,
⟨(b 103
(b 162
(b 181
(b 188
(k 0x652dcab3346956e399369f0e3baa925dad410e232d9236d536558f609bb7e8d7f50c2b65b5339af44d9129595ecf)
(b 192
(k 0x2461b9fc8709b4f97b6f0834f8bb1fcfd5249f23c871778dc74ab5eb844757aba85697a7b5251d9696a48c5660f6b58d5b8d894aa68ea46bd31cb56e9cc225235e91e499c295956cf)
(k 0xe7675bcb38b6b7caccf15e3fced5b256459c25d8a996c63d238db84bb5e895a3d9f4f)))
(b 187
(b 188
(k 0x17a9b1fd572accf0b539a3a3f957674d41fe3b53)
(k 0x2a72955d4f4dcfd14f8da5691a8ea4a3a7eab7072ac21d8adb1474dd5a3e8f2528a4a1c7b54d295983dcad474dd5748dae1271b48c8736c751ed1a2cd034de3ab7))
(b 175
(k 0x48d3b4dc4ddc69da929a9766126e9da467e9c6eb4ac4dea647a76236bd33e7a9598e8d13d49a6a91a769584dd7ab32ecea6d8b527c5a8ce8325633a3c93079aba6dc6b7)
(k 0x4a53eb72bd1d2acfd36c9287ecdd2baca62948236465bda41ed7ae32bb299e89b3f52b97b7416f598e82bd1f59576466d85bcdd2960cdb8d87f55d352bd535a65f01))))
(b 137
(b 113
(k 0x4ba6c4903faf4a11a67e8f204ab11e8ea4e5aa36b703ccbd1e0da8f20c9b22d6e98c543c82eb5c792deaa7592e56a56106b523c9b1fd2b4fe4721)
(b 111
(k 0x4b4553751d4fd210798991a4de42b4abaacbd48d887a18f6469ba8e92775a424b53f14f959ee43a7f1b44d1e930fa3a8f649853d1d118f66e95c27ca31eebe2d9d65aa1)
(b 114
(b 99
(k 0x89cfcab0d6408ea49d5d39cf4368723e8fe23d1b2ad2744c919cebe2ae3a25e752048f44c4be0ea9a7e8995cf72d)
(k 0x12d41d214fcdd2360f65766d3790a461ae5b2353196a3a24e9fa425b6ec942badd8d9874dc891fe42f5))
(k 0x39d7d427a90a8aad42364a7a92a3eb0cdd))))
(b 142
(b 113
(k 0x186a12b4db0535a92655912b727e49d391ba1bcfd8f5ed67aa95e95a3c15e8f8096eba8759ca2a06547c04971fd154e6aa9b)
(b 99
(k 0x1cccf30c174cf838ea20d8632902b3454dd0ae2d2969d5077e8176ba8aa72571bdae36adc8d)
(k 0x15d46b74551327cdb09face0e6d89c967551948d4744391e6d8ea852256f2530c618a3cad27475230d734a3b5d08f6b8d211f2b44dfa46a4629d3d6e57a4c11b395b91b2dd1326d667e92a6e986f5)))
(b 132
(b 113
(k 0xf2b728c830ea1f446c7e3e8b29b0d50f4e4a3aa9fd23202afa6ebaaba8a88ed8d2349c32cfc1944b155d40ca8b19d363cc855daaa728f)
(b 120
(k 0x30a6cc323427f133d8d28e839ab4119f459194894692a9709a468fa116652355a10733cfc8d3dc8b4adae9f)
(k 0x2dd0e3f91ea3046a3d861d6ad53d29234c321d6e9316e94847b34b74689a3289327c97194af2cccd6ba3a2aa8f2dc8756c9422d2d4f98a4792ef5)))
(b 167
(b 92
(k 0x12d33d5b57d474fc0556ba3cc327cad22d6e6382cd42a1adcc79fcac5b8d257c8c1fab72549b3ad665298e13f4f9fab731dae16e8727d5b1b)
(k 0xc735a6e5d1795e8ad5098635d8f2d030b5d8e428da3eabcf54e44b51b3ad7a06790af52d3164a335ea15d4fc735eaccd75089fc6d234355d454954e58e7f))
(k 0x24242af480a36c723d1d3744bd3649946559864193f4552147aec26e42399564b9264780fa575ea6c6328c9320c8b2023c8ce6ea3d77230735e93655986479272d))))))
(b 109
(b 162
(b 175
(k 0x95304ab334a12ecd736c9327c17afd9ba466ba76eb09ea557a4f93695a768d1578d81275f3990ebd9ba9e9594f4451d4fa76b7)
(b 211
(k 0x5ec94992acc136c0eb39a7ccf2d63692a869181cd0f470618da4b3753d235ec1c24d771ed0e474731d47b5e851e7b1b4b52b4842b68f2953d3eb7)
(b 85
(k 0x25f0725e8dc05314952b4a45ba0e48cc5a499f2d12f92a9267a3a1fab72ecad4a6ab21)
(k 0x80a7c4756e8da6d2b11d5e9265da9283c849089ba36934849b284db3056e2c846eb2a8cdd2f4b4a14a60e11baaa4692d44a9c0491a5e8ea929ea9aa9a869dc86de73))))
(b 92
(b 182
(k 0x57472c133c4f227411840fab7aec741ccab60936509fc8d25cbb1ba9ea264851a309d64fcaf4760e7b96ebd)
(b 184
(k 0x23abd4b41f56e50a7e43b9cad3aca7a6e9ca228e896c4d434f539a0b04aeaaa29a4a3788ea227d6192e3f894a7d534fd82db)
(b 178
(b 167
(b 196
(k 0xba8c36f25c2be7d4a8fe60ad739034b050e2c8d6aa942304ff5d)
(k 0x1fb2192a820fe9b4ac6914c6be828ea1ce13f6bb4717b4ae728a9555ac2ef392b4d2873f49f3ace1aecdc146679164a95c3b43ad64f9c34f))
(k 0xfd0612baa7d54a15bb9d414545bdea2226957d6523a9badebaa793753e2ac10fd96ade8ea820faa33ac04f948e67d4fadeba53d5f8a92edb))
(k 0x2dd0720f6f284c1083a1d6e9098288d745dcf74fe0e90a6e73ce441d0e6dc544053941e8e182a333d553849748515a7857652b0cb563485511075199f394066e2835d5852d141bb9fb394067f13))))
(b 132
(k 0x576aa9f25c1f5165198a5b98233817c46c11ed3e24f3948c25d9b0146d2d11baea5612e4fe2e730712f4f9864bc568230d313ae4a85053cfa4a9fd4652955644e74d9d6bb)
(b 142
(b 99
(k 0x14c8541c7f30c832d49b25c0f707519826789f61834a1c9f5b97739)
(k 0x10eb7484146c189a429694f20c951ac7d26d5d83a3a8093215b2130e4a11d251bcc32ac9b5ba145a91a4f99e4d8939f56e6181a6ea4cc6d2160bd44d99abb))
(b 117
(b 155
(k 0x1378dd752d1219ba523fa2295a5a15c8dcdc6722c7f93dd443956ae88da5a8741d475f)
(k 0x839fc8b0e12b87625aa495cbea330c2473957d1d7da5a0e72f4754930e2a06baec6d2b4bd15051c6ebf3983d0441cfe5196e6188121c9f1078d9ba3ca5a8aa3abd39916a1))
(b 107
(k 0x484735ecdc66835c4d2548436a53075ea1425d214d9468995661aed2d0bd4b47d4a523399761f69733ca327d234b6261fa73455861cd2d12e2bb1b4957afd35c4a9af151f60ea1)
(k 0x9caf44d91b25c9b555235e8fa628b266a149c9218d939958faf50735dd9e7ba567eb469488aabafd1b5395e8faa1)))))))
(b 133
(b 117
(b 85
(k 0x1239887ea1a97aee72fb4a5491564c96f2d05b9847931f0e968b77f8a1bec5d8dab7145293cebb1d)
(b 184
(k 0x39a84c72228ea4c1f49329a9e63a2c70a9e9685b93eeb53cc323d2623d375d9eaa3)
(b 193
(k 0x186c73ed4f022a1c8d24d46458fea101e6f3233f98645a1ebb)
(k 0x8eaac9f30c1fd8eb7a3644d6f7aa42499fe7313d8da429b890d94b791a26869217d8564f35555e79254a32b43ea64a3a6e368c291ade3b5d))))
(b 107
(b 111
(k 0xf2bb2b4ff1b47f99e61ade92984652842ed4634818506c349c9c24cca288d22526d3f4e3508f24dd2346dfe731233ca4a94a027f8bd9695d1772359cf3284e74b45ebfe3a85)
(b 114
(k 0xe6a12ec11f1d5d9267f9e4508fe4b90a5d8ca3092315d7f8cb1d43cf3552464984bb8d5d4b5422252148d77350920c5011855d39a5a61a4e1a43148c614b52e565233cce33fd5d4b50b25)
(k 0x4782fa24694b916ad33cff2d49530c55aba08f3ca5d764b4855549749ce72ed86a1)))
(b 137
(b 111
(k 0x12518428c9e509267f850a2c933fe3b5d0a392a9e3c9766187322ca31e4a149a4727)
(b 118
k0
(b 95
k0
(b 113
(k 0x15647aba8522d2724d211e4a3284478d289a42309562468f2b4ab44d12408f217589cd51d4955d2054297)
(k 0x32c84d3254d4fb24c34a6a7daba853fc0f73dae8a7a5a79cd5255750a1e7232048f27f1346d2d135b5a4a96cbd2ea1)))))
(b 142
(k 0x272392d4fd4744591e225212ac8f4b94628cc33ed25224ab50aec9925449cb6398ca51893b0c7948d2611e93a2d761fa931d4bb509fe21b35494fd0bbacc74a14b50ab7)
(k 0x1fc852d425e7f5e90a4498a5da849f26497ab5211234744f45ade26c9348d1d22cb527ce6253014b49bc750ab7)))))
(b 163
(b 142
(b 113
(k 0x8f5196e3e9e420536569392b49b30cfa613fc435361233ed54ad519862467511d4130d1e7fa141964627e569f465336265589fa82cd1d49b2251e97)
(k 0x194d733cb50b3abce642a26ad26cdb0a3578da3c93e7aa1a4694a46d234350a8eadcc3))
(b 162
(k 0x11d9baf44fa6eb7026e468f2acafaba9e79a4223c793ccab11d5b95e79956739b82b56e579ce5ecf)
(k 0xf2932344328c7325ca51552d0bd5d94a798e656a5acf025926790473ca3647a8c895d93e4cb6ce1)))
(b 175
(b 85
(b 124
(k 0x5b96a83956ff14f5d94a4d92a50b9d2f176af)
(b 142
(k 0xb530c44d46a4a0688a3ac11ae7ea3ab702bd9a8f1dd465a98655851c8cb52bd8212360a8d552bd6e48c9740d36bb)
(k 0x242d7334ff2ad07284c52dc12397a6e79c385d91aa0c8d1d17655cbca1a889bbf5592352329e55a0f412d6a79764da572f8db04177375e88ecdd4f2ed820caaf2dc05f9ba8cf252aed2d6d942c3)))
(b 73
(k 0xc125c44d42479c6137374b982bb49cff050b9cff5d96a25ebb4754f1235d91a97889aed42a360b84bd31c142bb9b9b6b4a0e11ebb71a5a14693234bb4bcdb22c6739d82c3)
(b 113
(k 0x2ac8f7fb3c9712e47956e74bcdb3042ab2773a5e24ca523ca14e4979bb0caa808f4fa1adc4deaa8f1132fa85ce2765f4adb648d214e5034ed514bd82a3)
(k 0x126a1294af1427091a8e98e739fec10b7509167f83a946b729428546af4bc8d2649b6798a5e98e4bb5c24d86709fee3))))
(b 181
(b 85
(b 124
(k 0x23d5ab72d495224ab04556a52aa956ff29424d6e56c1c9916a5e99a918d61dd5aaf)
(b 118
(k 0x7917657b6c992552d39d070bb73aaa6da5a83adc1cefb5d92f83932c1)
(k 0x474b70af478b2608b7164adaa88ec8d554952ebb20e5b9568e96aaaa467f8918b335494166aa98a86e7136ff5d891aed82e1)))
(k 0xc139c256c126495aea7e3052d36c9925507639ce7ab0cff07f9cd4a4ab3c519c60c2af3ec93b04e11c2979b8fe25cc19199e182a35552723c669124a8be97739febb))
(k 0x5bd7d1d41c971124c95e5b9422dd4131ce38eb0d253148397a52a729191a51936499ce4c8f339d3948d6e6198a23d072f49339c5f3153f26d5a16ea514f9a95a9fa56f34955ecf))))))),
(b 176
(b 159
(b 127
(k 0x735a9965d849ea67f5897f2f2e4c711e50b0c49d518ca52a289196adc8ea622c65ad1)
(b 137
(b 111
(k 0x4dd254f5274b54f0b379c548ea4a8aaa47990e3b9425891eb9)
(k 0xb99ccb92a423d5e4c52d6892297ac4b532c9b04f5271d5552d1c56608570bcc932e55e9b9be14a4acf552bd09ec75e66f99647a5ea1))
(b 122
(k 0x549bf2f2fc5f9765c942f34f4c313d5e9e64d9626f9425db74b7)
(k 0x186a59fb75212ecb70c3ada5a5492eaa89fc74bb2a5153345d97a688989cd1561b7e6eaf1614a99a9696eaa891284486fe6191ea6a8ab5b7c872f4b79ba32b9))))
(b 187
(b 179
(k 0x162d1464b70b73466eada566cbcd39)
(b 190
(k 0x1e6b3354d12a42a5a25993a6596238b3441d9a799ce4b93a6e9aac70accf552b7)
(b 91
(k 0x344dd17959a56cd1342ccb96696f3d03ec84c35996f25061a85456e96f191a25b9ba5794a2f4a12dcc72d49b1c566f3)
(k 0x31d25374d9354d14647103fba566f30c74e84c60e69275666a9a2cd0b94690a549a2719bab7))))
(b 131
(b 142
(k 0xeb612cd3159d071533d)
(b 192
(k 0x2cccd2f4bf3cc12adf54966e32ec2557a3eaaa5092166a66186c7334c979824d2a4f906c328cbd6fabcd5)
(k 0x2845cc832d4bf28c9d6194225caf2fcc32540ff3db9aa4b35eb8c9c8b3274bf324a99e866a74c72cc2ae7f63b25391734b95264a669ca566307)))
(b 110
(b 222
(k 0x15753c50ab238ce75b966a09414e5e72541c31de6334c92fc952a6ea2b64ab8e3a3cdbe92987311272a5965c92a8ea0e738df2fc952dc912c31d2cc54a72273478ea85c73d)
(b 142
(k 0x5fa8525254079b0a3e568c9e6aa942b7)
(b 122
(k 0x25f19555314944e5066396e2a5815064b631429e95d585652f63292d4c2de32a093a9099a83893a74cd2a4c9989e75b)
(k 0x12f929bed53cc3cea2a2c653d0a17199a6f92a9296e9e8a13cd2f5956b55d25254b78ce1c3cd075092ab9))))
(b 103
(b 192
(k 0x4e6c31d49438e3aaea9b3111d566733d0c7d856e1853166890a75394f5bf65)
(b 167
(k 0x5553d2855b4851d5e49553c0734eb1c7166992449755352b31)
(k 0x64cc4b74845896eb4986479064a837d6f3957555535274cc4ceb259a3a3ea62475314acf4d1b9b8c27ae3509a22aa50cf5254756ee7)))
(b 96
(b 208
(k 0xd561c102e3589662857e3e9ba5d81356319495aa6f9fc262c9289ba3e82153a5bc65256aa72cb0f35797692a729e84f4a2c94e56ee7)
(k 0x63bccbd32cdd354df2ec4e85fbce6659ab690c6432e6e49a0e1e6752cdceb7))
(k 0x15ecb27cb30e74f94ab72548f1191f56e4a99ab913a495725b8b71f596b1)))))))
(b 178
(b 201
(b 111
(k 0xe32356668a4c73a14dd26c39d52c72d4bb1ba429a25997146843a1536d5)
(b 135
(k 0x38d2f42a62bf37495344bb11a5897e5d90a68972d5)
(b 123
(k 0x2ce56999629892a7f2d5254b48d2e45889f25d6643a0e638ca479725ab54bb)
(k 0x3eb5566488408fab150c8d5fc64a92ecd14c40aa4eafe621aa8d31ce9598638e2b3689526e9768905fb9ce398a328397695))))
(b 183
(b 208
(k 0x2c4b90e75898e9b972ab2b246a325a95e6aa5a9b936b70df9b9c62a5ce5c8c96ab0c46b4628f8d95a6a10a9ab24dd2cd36db)
(k 0x464e70b730e6e0b563b0e7ea7dcd2136c6fab21524292a59af5c6509aa73830d2aaf2fc932cdb6d914faca4ec1a6617b79334a12de8f2d))
(b 189
(b 192
(k 0xd90956c99a6fb6d2d344a9484226d66fabe96ae610abd334d526c93c7d64337472f)
(k 0x50b8cdb4b493a5e64abed524c1aa89589be669426cdb417ac37a99a739b625eb536cd1334c36a95736cc34b4b550d6cafaae97a9e142dba09725aa32950a9559aa9699a6ca421929b364bf6d9a2c7))
(b 177
(k 0xa137d6f2b61ad7331cb79facab550d5f06ed666f2d1026f9865992a2ccbb2156e3258e5c9b60c9b0a6cb530c3253735385422dab54dc5aadcc72b26d96e1627f2dd926ea6dab57)
(b 135
(k 0x55c509aadb2e44daca1eb59485520aaaee42af504db6ccdcb5)
(k 0x26e7526d7341d4f35557176b5152b2a72c0a424695f2a5b52353326e5ab996b55063b64b52e60e6d859b1d4f3465a0c754c1cdba181cd52c73d43fb545855297a5a6d91aa12ee6ecd))))))
(b 170
(b 183
(b 96
(k 0xb991e739974b28a9ea2a96aae1816fa94b332495a5cdc4b9c63f992296b3295aa968d60c9c8a95972f48503)
(b 136
(k 0x2c4cd354ab37d6f50c2bd7a5f966669773719a5d9c673cbd21)
(b 188
k0
(b 206
(k 0x5067216e6ea3c7f3acb1a5d5c5ca023f8e2659cf2713979b0e968acce6ae9386b0cf499765591e6fe4423d863f97add0dfb99f761a5cdd21050b2d9e549463b850bccfe5885bb9ca92bcd54dd1f4f)
(k 0x8fa5d5cbd3acc7079c56d6a2ab6152bd2dcd50af67952dfa5cdc5f)))))
(b 177
(b 196
(k 0x295f7414b4c92dc30df6ab99226eaf52d2f0e6c32dc8f67a854926e6796e7d92ea4adabb0e764a5a7d92ec7137ab99e6396ea4850e054b2deda0a14dd5d492eeba19ea12de5ad5)
(b 188
(k 0x2fc32d367d9c2a125c4daecb75252d1c25885bbed4955d4157536d5)
(b 181
k0
(b 192
(b 208
(k 0x7730c8f27cab504952dcc7192a09769493ab5a6ce11815096ed5)
(k 0x54d7f509f75d5056507dd2ebaa293663a83613a4d55252d0b2d7696a8a92a0aeeaca8b43061b7df6a599e5e8a5a5d15574cf4b5376b))
(k 0xaeab6a496eb6a7b4b4b42165aa189b9aa92a0b54c7)))))
(b 187
(k 0x2cd4304bb554359aba90af268b35410cb59926a089124edd294b733d4268cf42dd5d7184fadcc323c9b334b16aa82639a2fb03352ed524d664690a54893b54d1374854e48d2056f49)
(b 184
(b 192
(k 0x1395b99aa93649aac294a72fb2024785c9aacdb39f675d242be9eaea8271854d754f5057252daadf149141c0bed72719ce639b2f3)
(k 0xe3574c7504f305896f4f718a7ae567a09aa63beca79ce639966a8275974f3569609d5fb7cb309d5c966cd3668349))
(b 181
(k 0xcb6799b4f)
(b 185
(b 192
(k 0x31c952aeb0a9279a7ab73643ad5efb0bb5785dd2cb76aa7aaeb7c3667a799ba29e7f2dd3d2e59e7d9aa5d82baf367abca927454ae53d355bea1)
(k 0x1495bb55412853d2e696839ce63d5c14afb6aa0e73a832f29273a7a6585954959cf56183a833f0f365a82979aa1424b91f7b1e6a496f3fa5828566cf354c92a60f4f))
(k 0x65cbd4950cf338ce73ec2e5be5e96e66859d558137c950b9bdd3c9d0b9abac26fb0267dad42334f33ed8e173532d6c0d9cc34bce126c54cfe7d936f35d866e542759a5de054f4f68337)))))))
(b 177
(b 188
(b 127
(b 111
(k 0xa10fba590a9bb74b333c8d41c651812369667a6e5b5f61765aa5)
(k 0x4dbecc314a5d8a57d99e4951d3ed315ab7c30d9e598e23ed7e6481fc9a38d6c834ac604a67d92b1fd06968e34b5aa841c53a13b5baba4a5d9ba4194a2965a5983fa74912fc710e2b3a48bf23df6b1))
(b 94
(k 0x71ac4f5254af37cbb2842fdbefb4cd2d)
(b 83
(k 0x52464a9267c94b54b4326c24aa6259bd4fb0af67a5a619f65aa842d592bb)
(b 237
(b 99
(k 0x14adf0cb675926e92acf2d6a58fe14ac9274b34d9c29584db24b5136bf254aa46d5c9ecb4295beae976fb)
(k 0x294c925452852d048d5f9d25b92a0715896f57649dc6492a4e9bef5374b30cb4d92a4796ebb))
(k 0xa0a4b811bb2d255333ed49)))))
(b 184
(b 110
(b 206
(k 0x2e725284df56d4909d6fd94495be812dcc702dd4b4b41ace5998ed5)
(k 0x31e82e70a4d855955ece5867e70a4b73125ac8e695ace9fd6c2ed4920e8223b6d20d425b8b71424196eb168d676a870ebda34fceb4764b4b))
(b 159
(k 0x28250accdf1e6bf15e5caecc72dc598a5aa6b2af4b2add266d996dd125589b62869327cdd2848f5b98ed5)
(k 0xb72ec28592659be599765c9544c5334953e3791e5da042e56ed5042a34751f57e2149d355764a96e4052550d666ed245baba929d22c5252ddba0fac7284db1666eaddab2d)))
(b 208
(k 0xbf31caf15939c9f52a0e32663330c9c89029a97e599534a5355cc94326c29884aa34b35c93af50dd47a62648b6d452d4d54a294b3838dd0835a91e58a95074c52d3d6963d4a1495772d572d5)
(k 0x52cc903cd4365206fe5d9aa1cd491aa5db3cb9b087dd2d33514b94b64b372d4357029b9b61b76fbbb4e64849b3ebec1a5a10eb72c47f3ecc31774764ab54b6973f))))
(b 175
(b 186
(b 204
(k 0xf30cd519925d8a137cdb5c98e7f1765b99e12acd2dc8d325728f14a669926796611a59952e32fccd5ca1c8396eaaa5a66972b5)
(k 0xa1059d24af5e4db66b1cfb37cb72ae83a4273ac2a4ccc336a259ac250bd52f2ae969b6c0ac294aaa738bbe458136d219b8645c7575558139e5f25))
(b 188
(b 183
(k 0x16b70aa73729e599924db2c326a6e70c9abaa659b6c68eae969c2e3)
(b 192
(k 0x7db354f2dc66bd4b326c2557e599927aa8226c8725ce1b5a9e0a3a7abc954e6a6a104bb355ebb)
(k 0x19a4acf46904ea55414b67a5ba84855b432d6266896d4cfb509c21b33d3ece74a8852856f4f3d4bb)))
(b 184
(b 198
(k 0x2ce92abd2d5336cb2b0279aa2a9a433705bb8f032d15792a9296866a54b32edf741)
(k 0x283674f52553ce71254b69e11f4f4b6925252159ca155d259bd4c37d2a58af2b39e6b696e584fb3cd9317247d5e6e2eae32a4bb2dccda482c6b28763d534864b4b))
(k 0x297492dd2d39c9528423596495b65c9ce166cd96d0c5256e9e85cde5552cd4336d9a324a9365654b54213661d5ca32e4cf485bf37))))
(b 159
k0
(b 167
(k 0x1376ae052d5242a56e98ac24a9614c4c713199b36432b)
(b 179
(b 164
(b 192
(k 0x67a7b6113d23db3254b5490a17192a68cc433d425b9a25f9765cbcc4cd5e5fa424a9865b9720e65caa4b77a9a2302af5d9aadf)
(k 0x495c6b3a9749173989e69e82e6b3a4b8e4b3f092a6cb7719aa96ccc1656ad2cdbb09e692a5b2b016f33b9aa565364a1719aa1aad9526965c879a84d12de5b43))
(k 0x292df2dcf34b4274b5284b74dccf6a9e66ca5b2f4ccd1))
(k 0x14b0e392892b7cb74b59673cfc6c9967382dd0f4f96ccc3d56e669b61732d92a665d98f2b099adccd9698e929be15edf31ccd6c9761768f1dcaf1fce732d9f37)))))))))⟩⟩,
⟨⟨(b 118
(b 68
(b 81
(b 143
(k 0x78b14cf42c859cb2d50485b6c83206aba6a4499e51a0ad5)
(b 125
(k 0x96a648d1943693a8cb144e926cf)
(k 0x3edaa62d052d38c242d54c83c88a5d5d9ca639022834d62c74145d66798a6d9a4394ca1e26542dc66f99e62abc548d26285d729ba499764b52751cdb55c7da4a9ea3a9691251c5daa8d)))
(b 91
(b 144
(k 0xf9374d13bd253a4969f26eb544fe32a595e3a9f249e5ae5)
(k 0xad74a5cfb454c713f8c9f2b79d28189fd9cdb6be8216711c9d3f5fd4796c3c3895a3c896c2c9d554f9629c6359b641838c1b574b56d40cdb4551adf))
(b 111
(k 0x51d2755d411ca7791a7c9c6299b6df1c6419320bb274fd572ed1a1f6bb374e549512eb)
(b 101
(k 0x394d52240e21ad9d2e498794491b0f10b5799e6b)
(k 0x3ec7137c8915e3c90221e8d20eae638a925c8333cc544841abc9d1063895a628d68d2581be8942d155052e67d9c15f3f4b9acc71173a52d468d144bacd2e5)))))
(b 92
(b 124
(k 0x2dc528fad5232d93c4af2b2829a2968c52648d2bcfa52d3416e5d41acf210c13a9aa21e98a73676bc3047d72c265a69)
(b 117
k0
(b 94
(b 81
(k 0x599a42cdb2629331d2942cc928d1e2629f6d1)
(k 0x1b2a3b94c74fcdb424a51ba7182ff6156eab177d94a38d67234a582964215b2729a2549ac465ca235c611255295a26e9770f1222a9b25d9b61ad1a2e81671db3cb4db348eadf))
(k 0x4fd0b10c9f9e41f4530b73c95e6c974860df59cb4ef0df5995edd1312a8d63ea1ee37082a91a87d54e50794b63a46a16df0af2e8766c85d119f64e83))))
(b 84
(b 56
(k 0x10f3844e90ad93c42ece2429f47195e388eae515e709b282871a04af315ca2ecd51d481314993a4fb5d0fb3e9026283ecbc3547a7d9c68d6c90b1f4f110a59b64fb33d5f31)
(b 44
(k 0xe2bb204992341d552468ba6a932550879955e388f29108d37c6e75871c748da38e32ecf2b7)
(k 0x3cadc365c66a9f4428fa728717187d244baaf15a3b8e2329c62e8f2989760d56e9765d38cfa990e3328e21f65d67d7943cdf164771546126859c64f94b50f0d575c844b61ee3a38d91c47d176628d)))
(b 72
(b 89
(k 0x3959e850f5599526aab41b3319f90a7092c43)
(k 0x92e5408eacf3ac295662bca5678ca349c2850ca14479579d2a09b26894a1a44b3a4513ac8159a440f24552867a94552a4d9084d22946937c912b442d0aaf258e297))
(b 78
(b 56
(k 0x4c93a729824295a57b3c1f5aa469ba7d9be719e257cc49127ea5)
(k 0xca1fa447d25c264f24b9a2779a42659e289221b33133cd206825dcaaf2dc993049d0d8c12ecb719a8ca524e81a166f9de6e9ca5b93a25a6fa4489628993049d6794c8d))
k0)))))
(b 127
(b 92
(b 125
(k 0x59dbdd667046167211f68eafa120fab31b50f1ea0a348cacf06b72a1e6f9120726eaccb131c4339ccf3e92297)
(b 132
(k 0x52c2c8d20a3e9be7caccdd3acbb)
(b 111
(k 0x2cc06777c7562878fa19d1a57a0ca359c0b39e4871d338d27795e46bac1f5de56842289124095e528ca3e4e53bcd21df6f4b5194251acf)
(b 174
(k 0x72c24e3564719de72c5c28cfb0525a859c6529ca609ce468b36792433e8e8598739e2e65)
(k 0x2cf4b4152750559235190eb5dc5cf708d6295e6788b9a5055998225acf2ed1731caf90869234af1f4cd31cbb3069681)))))
(b 68
(b 125
(k 0x9b5da04b7244c709b4b9d64696e3299e8918a679f4b1)
(b 111
(k 0x8e9e49d2948ea0caf10252b3c3bef27399e759f28d)
(b 132
(k 0x62a5c791f4ad2ec8d)
(k 0x52b3c2ecf246922588cf3e9d628ccf899948c9de5aa1690a0a7c95e5299a71833d9c7925d135d98e810cf3ea1e6f9ca6695a5898e71976468cf314912049707d829ca79234d29d))))
(b 84
(b 111
(k 0x2151d1e43e9d681105679f619c6677a941e54a75abc37d66879f6779d68d)
(k 0xa51411254a484cd40acc332b4294ca66832c4cb3258fa08a0a19abcdb0a582a9a5780a4683ea04a57db143ee828ca1e8285d0fd3143c4b0ce5e89878a8c5564e8c8c2a58cd023653a1f5b6bb))
(b 72
(b 124
(k 0x13a691dcd121490a3481a2a25a045293642838b451ab30975690a4091aaf085234ca2948d408f21ca81144694bc792353ab5)
(k 0xf2992bc49344b32743e98e08534aec51264ca1a53a1a47d06ca568a5c5d9667598e57a04b50bb2190259859b841b305a24e96a8d))
(b 78
(b 100
(k 0xbab725c69304af3acc5019b05324089d33d6a7498a57994db)
(k 0x4cac451034a74cec549c8d03e8ce44974912649d1a5624091a4842b4d876790692185dd5cdb0ccc74da4e0fa2b1a44b58a5c3e982069629f53a6695e0cc993148d1a2af4d96ecf))
(b 56
(k 0x19e972247119e8d04b9f54a4299a33d1a650895d98a3051a66a74989766698e609d60fa693dd8a81)
(b 96
(k 0xb33ea94bb2240d27d628ca6087d4c8e25b8651f55e07118b44c1194512bc2424967aae8badd1a1b)
(k 0x81629a4912bc44cfa4496e034cd40a8ca5044c14564b83ebad3225c7928cd2294890fa991c4912bc6925c66b1))))))))
(b 124
(b 181
(k 0x204a92248d334a55040d6e56c9ba6fa74359d2669d6989be262f53952524e5a8cacc408ca689beaf0f982a4e739d297a4a4f6828cadc09359d1d2f7aa823c9f2282f53351d4b4a3ba5cac1)
(b 71
(b 157
(k 0x4c5b29d304c537d2513d8ea1e92adc88a4ad1222358519de1e458b335e4b2f)
(k 0x11524d0b44cf13a41e68a5999a859e3411e2809d216eef415ea202d79292544e16e70e9124ad729be97a0a77a7a272e54147d43cc13a56e1b4b3404b74e862b9505494b34c4ef42da32d))
(b 60
(k 0x364a5194e50608fd36529666c835accc13a5ca810e97298a609369d08538616728eed11829290a3e4c12cdea8c88ac24df1dc6357dcab7)
(b 49
(k 0x4049d214a53c4d12bc28d6e68903250a0c056e7798210280acd0f2bcc168a4c70a9b0b11d7c98a74a825b840accc129ab78c9a20749ac83408e22e9beb3304c518c933444192631ade5ae5)
(b 203
(k 0xe52167398232a3217b84cb5cb1316657a0496a0a8895a469de73a1e928938cadc21f0b4da4a7286fb84c54048eacd26d1)
(k 0x12d1014993a529b209360c25154056f411674ea3a579e2425112cd6ef516e408d6499a2e51026b9f325))))))
(b 142
(b 109
(b 92
(k 0xf13647d0d92c8fadb2c4162b793a0c4168e719ea779a313)
(k 0x35488963e93106d366896e16e6931cbb5899c6685bc5d414950b2b4db25cb21ea330fcc76088b8ccc73ea2c4c4b1668fa83024aecd24e96a5291a74885a0acd2ed0213f66bc45261692ba5a26b))
(b 94
(k 0x90b8d013e4f53bce9374d13c49b3647d2c43688324cfa6c8c65883ea4c4b18cb148b14405b27d8f5334af06912cd649aced93c4ca3353a18e7d26d024c5a2bb)
(b 91
(k 0x25e85b8d213c9f26c9d2fb40c16e77719b26e99a49a2e92a168d34444cf5609a23d47920d5d2151718d6e49bbc60aaa8ba169299ad704b6386087e532c44b3b83f4183ec2cc72c4c61f526c5)
(b 97
(k 0x3d4b73c4cd10f629d25b99b57364365826b98a5b9de41d143d56e669b241c84469ae0fa636290701)
(k 0x2c5bab72bcb531ccd344c124c6b0fa3c91a608fb3443e9827da1eb770a0641a2cc5083a28fa4d87d26c83368bb4bc812dcd18092635c6b3d4fb26c8324dc2a9)))))
(b 136
(b 125
(k 0x4294c6b2a4608ca7ca822dc1b46a2c930891a499504cd5897645a5c25a931ad113e54b22dbe08d359171712d58a4c85205f6b3)
(b 111
(k 0x60a34b12140d0ec431de9326ca307d7d9153e497aaa898fa60b8d19778bb26c533d5176b8719a4f524d668b11d2350a49a1e7a9ca578235cab39690f22ca92cdc683)
(k 0x66c2ce52ed013743d4d943d768c8cd3ecd9609f26510f719b28c9be66a5a5a88abbcb3364fb24d8281)))
(b 133
(b 88
(k 0x3ec3cdf30477a2ab7294c736443d6e6f98e6c9d26091a6895f2116e329a25a95e63c041e58e579a22890646a44409766c89a3c94a4996e1c6c724cca42cc724db6b3)
(b 94
(k 0x274631223eb6cb13949311536a0290a3259a82bb0936d8964ea5e19b1c18a774d92218a9310c811c49b244bb3e9c6d1)
(k 0x41adca9344c1234c51e41e24314e66719b22dcc190863b14bb80a748ea826098e6b9d2579a225b1d534e95051318e5ba8293bed2f6291a910662593641926066b120c8d24c81b7820d023324e4eb3)))
(b 151
(b 109
(b 94
(k 0x18a97a043ea746b37ccd13f98916105b3cb4d6d1092b7da21b311334df4986651906db)
(k 0x4b2dd1a1f8ca26da2979066736c688ea34a962a81fc2db6978ca8b08d40d3a4b5a29e9d6419ac930bb7ca62a5a526da161f659718a54c63281))
(k 0x9d38cb730462849b14fb3ac8d969c6d119463916db2324e982329b65b84ebe4c12dce56299aa3))
(k 0x3eb449d28c348fa608ca4e881629be0a6df3ecb124c7d68844a34510fc752049328d6e670348fa48b7da27a9b237c8d204c15b9268b)))))))),
(b 124
(b 127
(b 86
(b 125
(k 0xa6a3a83d9d6b02e6d37735cfd6f095534fb2592621883a54d6348a75f4d45a63a599fa92a42879368296f2f)
(b 188
(k 0x529ac9d06b9090634b947e936b7255053bc1b49b7ea0a1f4a1419be1fa654149535acc3a5fa3a4813593690a0ac1)
(b 143
(k 0x81ace9fc4d0747c306528c94b9a8fa810b53ea3e878b266835cfd829d)
(b 161
(k 0x83a94b9027d349250accc10a12aa6a5c8a160a05050812996660a74a39062c8fabf9be60a069faee8f8bb94e96304a1414592cca51946d1f6ceb7)
(k 0x2ac1cd931529295054d44a966839de6085d1f46d5b834b7d053b53b1d)))))
(b 84
(k 0x7e926629027495e5ac7c2bf137ea3a4ec9c16f598e85bd56423a60e19bb0bf4efa582d6f2b5afefd43d05142878fab493ae989d1c10532abe828783692250bf50543d4a4e9032f)
(b 72
(b 83
(k 0x1a4914bcaf2942cdd268a744e96a978c25497248bf415efd5292a7293a778509349d25e9caeaa6bf5822107492c7d295665c9223b182979e283a16689df35)
(k 0x749fb13344a92b4195072750a3cad4b90c26084e8f4f22c99a5095a5a92a5c850a0f4d3452d364cd42a94910857e92a2147d294ca4884a5e283a149b245a2af))
(k 0x10a650b3d55137ea52792b4d10d11d905a3a760a589924f27d095748d131495274429224bcfd3a536c10d15bae50216f67244d13146d2543b2b5262149524cad26d5e374ad1f4812756a77))))
(b 167
(b 109
(b 72
(k 0x24c851849520485a264e92a569a440a5ee51413650a4a834a5502549be498f21bf3f57d553ed1f488ec87074c2d9a6ca3256a4a689de7d848c2d8f185be4bc9524cab504529a5cb69)
(k 0xeb1f26c811b41650b8f9be5081a102c1284df3445ad4285c7c5fdd2729bf4729a2c42ca1258aa459561d2b4a150b8f8d21aea147cdf344e9494a6871caa09d2afaaa2d616ba52f8f98a83))
(b 91
(k 0x6b284df3051123e87982509bed103aadcee4998aef18a689d2304d12bc1a33f5c95ea3a54c56f9f70b0c1439063586343c6b1d8a114cab0a68b0ec9318c8337d0b2a835cfcb5334ad2dcc543ed2e5)
(b 73
(k 0x24da266d04ef37c305d29c9df331aea10df438d2689d257c2c33642b4a8a24c8b1ae7e242859dc632849320c6ba385bab65ee5)
(b 136
(k 0x5b9528b1ca6896a57a144bdbe9d)
(b 181
(k 0xd93950b3344a8d6328c63aa1641926a92bc2dce56f95e749266c9e4298d722cd232866a74d1294a92b4d92495e85)
(k 0x10b68aa4792b42a5ca68a169d1ae859d24e9b20d2a93149d305ca49106458f2b3a8e182b4956e94e87eaa43f5826b95a8518288a7460c2c9333))))))
(b 187
(b 125
(k 0x17f09b6096e7714c48ade6b18c495b59dcfca1062b9525d7c9c9321c133cdd66be9fac6a5aff1f048b1622819fa85ad632f3b40dd367)
(b 97
(k 0x18aef374d90e56c99afd035e6edeb1a6a9d96b9fa9627b336d57f65c835eebe1af413b4c12cce54cc505fb6b0b39fceece26a8b1f47747c9b07d29582599ac336d30b20e8ee9)
(b 104
(k 0xa112c693a4e51f4afb2e0a6e53a6ce3e9358fa1c9b24c10afd608fa7795a6e9c216ee9284c52bcda7701b54a3eba4a16095e51d6656874acd226b)
(k 0x35e069fba51d2ccaf49c1db4b8e859a17034ec77d1d35748396ce21093599ca3b4d5fa810f18e9ca6c905578d2484b3077afa8edd13576b5ce57489f8ec50d1c76c7ce549c298c63b90e72d9dfab7))))
(b 177
(b 91
(k 0x629e31d1d4a537c451137dabcef275211ca55a265a942b393a1f6dd37d255b87dd1e42fd1674ea266e95e2ce531ad562be42484df2856ee9145535be6285de1690ae56974a6ad1)
(b 109
(k 0x2856efd37d5d31420d6e629bf1d07d2de3a2dc814c5fa4eb64345fa55902af)
(k 0xc2870c1789c268a4216e89d1d1f2ac2bdfb216ea2c306665b9c2908e157a143a626578629d2dd3c5569088ea1f693c4e54856e6d23a629b2182815a50f364509b345485d29d)))
(b 142
(b 143
(k 0x4ea1c493449542c4e96eb5947859b447dae6896e910b73065e8f92692a16182772749118c931ae8f211472990e3e91f49a4a0fb2f4194230547285054fd1f2cf0b494d6b3)
(k 0x4541075547c8776a72fb445252850527282a42889210fb515da9cacca9455257eb650f314d105bb368262bbc8885bd05a282a16f1))
(b 197
(b 131
k0
(b 117
(k 0x9b16e78a3a26d1f7492266a2c2bdf66285bb749b7499a1566d24d6b7887d9d4af489dc2ade257a6a24c1e642ab2943ea753b345d26b06ec756e6692f47de2908b347d2f485d287)
(k 0x45a84f1334142a5214a6b73142847718dd2728ab344d69109d629226b94b59d216696e87)))
(k 0xe58ea2a8894d0b24c909f685a3a8a9e2999ac2ddde72a1662a2a789f6575d268a5e87)))))))
(b 112
(b 104
(b 86
(k 0x4e922e33eca542cb72ccc5394e70c598b746b304d106bafa4e2171fabbc41ad1fb3aae1f685a45574ccb3306be47eeee9)
(k 0x295ba79074adca66d1c4d119a609ca68aee8f9a46e9e24294a3c8274d2f128403516b724852ba4690a16eadd0736871a04dd2dcd1709dc294817499a50874acc71345226b))
(b 164
(k 0xed594f52152c20ee5a294a71976629a22051f36c8f9be609427b0ec58d3f83902a59ad66f10529e60e24279244d65b9b641c5752cdb2dca13d890cb50b1540edc65296672982792d4c5439a2d5)
(b 184
(k 0x1ed422b96662a42689163194c42e7a909fa68c7c889fa8596a459666b859bd4e5314d142cd71ea6f9ab3b0f5a69e28ee6cf6244c643d9c2cde23150edb)
(k 0x20e6b55c488f616707344d77722c1a3572987badd673143b122d1484ee1a33f4f5213ecd6274d14f52115778a176718a509bedb35cf631cec87))))
(b 136
(b 104
(k 0x9116e48966304a693224a127436582839a25d96a4e83e773346b9c66e9765799a1541f3352d2bd66831f6166ef3d4d93eca39ee8fb756e1cb07668a0c7ce52bd0b375073bc365f672a167794d828b)
(b 84
(k 0x204f53ec71a16af1528c8ef42daa50887a3ae33653a45aec7787dc14d53746abbd073e84e566f54a56b41d418f86ebbe1e4a4e541c9d2ecd73d483bbc41d522e92236b8d42b7)
(b 174
(b 109
(k 0x3ee82b1a9693ddc459366aa16a0ad7473b43ee822ba0e107b5b8cf673872c1d172f)
(k 0x83aa49112f6099a5795a85860b552f2eca937d2d779e441d167683db8c8b39c5397a4ed703053b2f3d92f214a3a5e8b38c932996a30427409608872f2bcd6a1))
(b 184
(k 0x3c94cb36cd3b274142e34e9aa7da16909ca5295a5790a688d1599ecb5)
(k 0x4bc7d38c5ad6e5abbd0b097ad4d63b8f65da8408130cbcd61cf2f45871d5cf6b303da74a12448b0f8275427d9161faba8e1d8abbbece060becbb509ac8b5049b09d0f916b335e5f3b)))))
(b 142
(b 109
(b 88
(k 0x59cc71ad7747c0d08150a3e8351c2ddb268c9c4181f5f698a4b6b59cf53065ea38d713069298faab)
(k 0x2cf5f27c4cab07d25942873051f58c1f0cd3b0a14fe76182159eb3f8987ad9e4e8f9ec21cd93b56741ce93462619a3e559ac262c5ab99aafa3e42c4f4c4f547e4e3594283))
(b 91
(b 104
(k 0x2864e531ba6b9de62a0c41a2c6b)
(k 0x6b22d0b3141df573b916358b75098b3b0d7314a63191650c9c8890e279da19876258c6358631ae7e31cc1284862dcc1345171303be5e435baae76a2657a16459ae3372713d8a83))
(b 127
(k 0x9d21c1ed3ac51ac429263d8872dc8615a841ac862992643843a04b736e4e294c72bcbb31626791424e95a5799a284a514a852a444e4eef2756e83)
(b 97
(k 0x76c4cab5ec8b284f120c1427b9d9167783b8ac8b55907570d95598a3496e2dcc520cbb3f4f531d0b3bc316ae45aac6f450e95599a5b90721)
(k 0x106b755c28576558fb43d7b55c8f907215b9a28b31441818d4241adcc53be8a3e820e267d21d273bcd141cdaa9)))))
(b 148
(b 104
(k 0xa39ae7d90e898f2b7116c11acc70349d26b2199a5da74c50791f526418a0a3ec14590eb3)
(b 174
(k 0x12d38c182e9476ce9fa5eafb5c57e5a27a3a818f2a0b148309359c4f14c9d62a0621a7e3590697b5466d264d8a66ea7e9790e1bb5f4bd67359062bd414bce914c8724c83278b3c6516b3)
(k 0x16b12da392d334bb465f698897b8d1959a968598a8314b4084d8867922c9120d6e6698e62896c84bb20cc55a41830f3f4f2d54e92120c872324190e4f0b78ca2d6703)))
(b 133
(b 104
(k 0xa10fa6da5a2827d284dab71e4d9244b31b25ba5e7b8f52dce98faaec1)
(k 0xa0c4cdb0b74fd2d899b697a4e8fb5c49c6d36d572456e6386d4ed82a10294a696a8491484db5ba0c9d8fd3a4af3dd2f899a29390628f3b44d2796893bc4df3a5b6b3))
(k 0x60c0c9110b819593f56b4ed3f47e5a59e321a788a9b0355c835de969781a59b11494a114166c2d196d91f20c59616acad268a53034be0eb3)))))))⟩,
⟨(b 124
(b 188
(b 84
(k 0x2827548511414e53e50707539d6e839f22852740acd0f16676a426e90a829f2af)
(b 72
(b 107
(k 0x125cbcb4285fb074142b5b26e9a26bd04f90a54292a0cb053e922d5)
(k 0xa5b947d1314eb642636b3672ec5aeea51027694a36942a09e2a28e5488564c2729d27ca0e813450f505aac1072a55023a9426894a20e789bea53a495b48d92960ab3))
(k 0x47c3a5664095e9b284d510a3e9827295630476294c12ce3e3a4d1394729aab34d99c52876b04d14da6250883bf4d12e7413e63e8b)))
(b 196
(b 72
(b 118
(k 0x2c29cd2e3282aab971aabbe2d1f0a58fa0e96a6282dac68a3259a826c9ab5b)
(k 0xb5b5582a2a0259a04d95d4af09185a82508912e4a52bdaa56d9f59a56d10c1529a26b9ca9595a5995f070205839747d2232e812e5aa14b1947d674b))
(b 96
(k 0x19c0ecceb7076a589e45b449d204689be749ca808851f5aa1d4851f56657)
(b 180
(k 0x2fe1d92cb1aeeb5a4e9310ba5ac6b59868b)
(k 0x12c952447d4c497050c6531408fa172911d98c8b102579660b72b9a26181a1dde465498396f25742d16284af4f55542cdf43ce508aa7b6d509be879b2c331dfd2b))))
(b 184
(k 0x1055bdcd1f3e52111f49b542dcd13965b5b2e42828fa4c5cd6f96a0d6e4e9723b15b31b0cab)
(b 180
(b 202
(b 228
(k 0xa6da441e176b274c54747e94a6c8ea6894d3e58a74ce42b579344b3ce8972d08385a06459b26192620c8b12c653a56729)
(b 240
(k 0x5552d574ed51531354565aa2b37b859b250af3390b3beab27eac72506cdce728399a2948b1d5e26ad047da0e928b30ee5a909253ecd59887da0f0b566836b)
(k 0x1d522528fa6b0b394ad693274c525c831da2c2e75b616584fba084a616f1475394943589645acca6b56e62448b19d6d4c49b25c2cc823aa426a92e6292ed7a7)))
(k 0x1410ed77242739a234501484e93c45bb5a6c96625a56fd3165a565f24a4599aafd54491485453c4d93e4d783d8cc3))
(k 0xd6ab5dc355361566bc3a167285318eff3b0fd4f4fb359310d58c98b774b536116a1524fb0e96196e59890a05bf1903954a7d94d0b45b06ff4b)))))
(b 118
(b 94
(b 180
(k 0x3a61719355075049cded2d5552f2ae98ae2789a755e16aaa076b1f681956859724990331a8a365174b)
(b 216
(b 202
(k 0x12d4ecf9484e33944f67696c2c4fe331d0d9b0a0331)
(k 0x56c8c97298ab64c541b5cfd2f0a6b965aa09fa85898b94d918df237d0f71c9c9f8e54fc4b2acb907d499b2433b8df4586fc2ce91f2d9055cdb94f6284f12ec37e4eabb94c73b))
(b 156
(k 0xdd354b9062c2c4f18eee81d2d2f)
(b 120
(k 0x4eefeadaaaa5952f10a93ea1e49922d505dbee1e3ea06a594b4fd5b49ca998b64a1)
(k 0xd9aba967b18d1712dada9612cc6a29733f063a5ab611a3a1f51d08cd13755939462ca18ca7b0b9fa061f4e524ca514a8b0abc2c1a639ddfd27)))))
(b 104
(k 0x9114d3b47c1e22b4be3e93ade1cb279dab67719f8f9eec3aeeb7a76284ed97ab66b07de2dee3652fb39cabdaeeb7ab693883b675765d8b59e3e8b)
(b 164
(b 202
(k 0x1e289284e93448cafe60a628f859d3b3d47cf27b0bb788f137cd959a02689d2294d12ed428b)
(k 0xdf038cf341464c55563f574b56f0e3b395538c8b464f7c5cfc5c848b8ca1344c65998a166df5fcf60fa59b8d0b3a4d11a2a1465173b))
(b 184
(k 0x5547d37cd93f51f37414dbe3ecd9053069b6df4589e25837e5b6747cf6b30f696aaa25ab34993ac50d552aaa689be6c9ca14182a776720a7e9cb5b5be5aa1)
(b 109
(k 0x14a8b14c81214892e44f1ca529767b)
(k 0x17755504d94b494a168ba5ac113f31a5e14a5345d3f45926e3035c2d4a3b8862987da94bb459ca0f221a166b2e4530fa52aae829767298c18dba689d26ca2c1aa10913b8df498fac5))))))
(b 112
(b 91
(k 0x8118cc50fb1998a50ced1f2ce3b8c650c9c485023a9a274942a591647d4b2cca135c0c408ee688c63446352c571d4d78f942971ae8f9f66892e62942ab)
(b 101
(b 94
(k 0xb3d2d074c50f484df274d12ac6305092e9674ace6a99f59cc71f)
(k 0x102f755d6731436d421b67b1ad66809ae62ced1f07bb39b63b8ce319ae1dc9c8f8d6598c6509160f678bdc78c7d01a5831b55b7030776e9e2338d622c6b47c2b304717498aab))
(b 111
(k 0xf6a107b509aa8b8ee31ced1f35cc50a14590a338ee319a26b9126293b2707718d0245871accc135cf66898b03081428ce182e934516ab)
(k 0xe95992e629b668b544ed3d5998a092c14e88fa2da28388fd2cd541d1749c2cd02509a262d9d2e1764930485045d059a60acd0155bc4d7))))
(b 109
(b 88
(b 104
(k 0xeb78a3e74922d139420cfa389d6d93342cf2b4bd1f789b2c1)
(b 132
(k 0x3756e6cc9ccd37ce942cf747c365770324eeb)
(b 202
(k 0x204b73451116eb1a3e831ee8facebb9be97102bface4b93a5b840aed4141cec719da7499a689be728a139d1d4b4c1445e280c0c4851f12cb76ea0eeb)
(b 188
(k 0x72a04b715540a62833447c8faa2a0e971c6409f26095e3d93a5dcec2aab741a62688fa0df72be6cf27)
(b 216
(k 0x83c7c5d9a2972dd574ac47dc68ca5a95c0c3c4f9b0a9a88a026f9c6859d33b3ac1bee57c873b45413e4e3275e327)
(k 0x12b24a818a5484bb346aebbced070f968a0f3f1594fe5aab9c68f9f22e72d3e4c5cfd2b9e92b49d1f9088325ceb4ae0e57))))))
(b 94
(b 84
(k 0x816ed5c4bdf327)
(b 80
(k 0x7d2052141c13a8fcf6ae1aae73c64e74a5a838b0a74e941e7f67206464df286ae8f86a9f507274d93a4df47c659fd2c3edce7898e10305285aa4ea0e749bf2f)
(k 0xfad11950704c53abb2bd12428e218b1f37c593a95c3c512339226c99a74aac810ea339ca52815b44155a2572ad073ea4c3e9564b)))
(b 70
(b 184
(k 0x5dc7cab0ac0d3ac08de28f9b6931f262871bc4f947d055b99a6da0c4b)
(k 0x3dbad775bf3ec3a074b06cb6d566aa8b2f59d1705697b0e75a2eb3a073b20c1d2d581862bad36978eb26cbb214333a50555a2e17606a94e537ceb41d5c176852258b198b3936d51ae066d9273f))
(k 0x1566b47c0d693558663dd2d1755c1563e95a0d3f4bc429da24e9d3d9b65b92225956498b747d2f4c4a124a6698b27418214f63315826e70810d95656fa5a2e834ac5326d2f76a7e93a76759264f))))
(b 127
(b 94
(k 0xa50ad3d94ac74bc9d26c1b47d4094a414a54e86919c4324c4b1367d285a2c50d91f46524d024e81269682a049d319a22743446232a7b3f48418d02338cb4b4bd36bb)
(k 0x97aec5d9ce3056e21ced0736c24d6e97c9c3d9ca1ed82858862786ca74b736d766695a63c0c528f62195e15a84274f62749b3392693b1417662e7e3e9dadeb388faeeaeeb))
(b 142
(b 91
(k 0x1aefb2accd0e35095624e632adaeb70d68191650b0418e97879428f95633855df6dd294f941982c5)
(b 94
(k 0x6baa4af344f13643c502b3a424e9562049d22d212adb268aec3e8a51f5073d9a24996755906c5)
(k 0x3655693aec11f36a2d3f49df68eadcc50a1194db5d99a63982839a2041b8d423713cd719d6ea9098aecd7334b720229b160635d1742ca13350602bab8ce771ac8322d569d)))
(b 133
(b 94
(k 0x204c72ad21344912bc8f9a27c93aa0a2e93aae8c8b1c9d4b55d56c5)
(b 88
(k 0x2dc16f3baba02a124417695a856e8348415d6e8f8306f3573444ba59b680bac6c86d47d1d3ad6e4895e1f66d48582ab)
(k 0x48a0d574844e9225795623f2712747d0aab24c58e4eabbad6e0faab276b18aba0e9668a2e911e4a936d8a67)))
(k 0x245073349d2dcf918ac12ece30c14fd2b8185bb5d063298a83862b5c2198a33906adaae719169fc0c968ce62a0e74916ab4e8df364af3349fb152eed)))))))),
(b 102
(b 194
(b 127
(b 124
(k 0x44d6f0e9cb96e2becb9acb968cfc9348432f137498649d1d270df858c3475de909ba82860c4d2108d35b447d415d2242ef42d2767)
(b 118
(k 0x4a9dd72c51ac1325d8cd46359e4c713f3babe93aae35a8e8d)
(k 0x5b98e8d284305025ba26793146de7eabacc3051a508899acb73c83d87d1359b845d83f1a4e9345024c9b636d213450b3dae4066795b96646a2642db6a3)))
(b 118
(b 78
(b 187
(k 0x33eff4757d8f31d6f40d3f27f971e27a9de6e9c614246b7cc52961767)
(k 0x272f142cb9314d92b4e53bc40cf26eade788565597251b8c4698a42a2a50867cfdba6396755de22bd0f2051d10f749de4aa4271a44fb3c61719))
(k 0xe531c9d571b6bdafeababe314332853f40d2751d5f8ce8cab44c7d97210b46966428ccab44dc650867a440cd230b3c4b32ad138c9ba6f59744e5a6ddacc7))
(b 124
(b 197
(k 0xab5bc3c5365ba273f32f2f48527088acd454850b749692cd7b789b367)
(k 0x42d053c52f484ef02ceb968a4521749b27785cba597484531acb32adca78c64829ca89a42859024fd2159dd277892b7c42f2eb3ba4dd414ef3c5a32d))
(b 112
(k 0x2ce74a04b3a3a348f6b71e2b39aed128e3bad713085acde2db116afaaeab)
(b 136
(k 0xe32bca134485897d050b7da2a6f9dec11ce6e8f271a5ab72ac22df68599a7a893739be2acb73465ab3)
(k 0x10bbdb6c36d6660976a34642de4e899a27b98e979562ecab6db7431eae5098a1ae779eab7113859ea639a2c10db93b15220672f36d13518499169780c2b28cc707d66e7))))))
(b 218
(b 124
(b 167
(b 169
(k 0x68a44d513f7eb0424d9a3a942558e24a89540accc30f137d66569826b9a251abcc5)
(b 127
(k 0x7da149b0d1489364aabca1304c504847e85b38769302abf582529664a95e81)
(k 0x242e528c6d34493139689de1bf0328513555ca910409adca579a23a9568f874d9c6b4fc3b49acc72a528c9ae6095a9c9de908aeacd2d4e545485021dee9344c1498bdbf5192b55e85)))
(b 177
(k 0x395034d4ef484810f194abc4863eafacea2a7e61921a3ba45991f59d454fd475b8776183a502ed102a3b54932bcdf90bf43ed666e8a3ba54d495225153f51d4d6aa6ad1)
(b 187
(k 0x344ef484c359c315de929e3031a2dba426185bbb51547d0bb3bf513)
(k 0x10b4a535454fb414ef24a61a26fd5bc205de85a262eb1f51d137e987550e93f5726895e6299a72a0a928d142de26c9de1fb1342c469b257c85ab41))))
(b 174
(k 0x30c355828ca5a45986356069a8dd97bb54707dbdc87cbdc61666ecbd0b59d47a093951cd783a5ae103cddd5f0883d5baf740d0f59cc541e82a395142da27eae4a3)
(b 164
(k 0x9ec2d074b56f4fc4f10b629fa72976609c6509da55a42b928c3a476199b67e9dab3826b788664c3b235466889ed51514890a839aa0f393968e3345e2b79de59891214433b4a385a7ec3)
(k 0x1412441f690d0582ab9193c55541d2d599b648a2c24c6e488fb2bccd364f537516e10f2c30f13498a5047922df6489ae22ca1204344d69126616b9))))
(b 242
(b 50
(b 124
(b 127
(k 0x579dca522668a14b71f4226853e8e2369a293083b05d26295ea68599746d1f50b8e8488ecb351c5552caf2e5fa81)
(b 197
(b 91
(k 0xaf0ecc51076095e629943f4ea74a3e57adc42d8a789cab7b441d28bb3886158d65c876ab)
(k 0x931b4711dca11d4b926c909667915e508d23c8b324d6e1676947c555bc2b06d568b0d92e54a57982788226b3749e3673bd2f0ed6e85))
(b 141
(k 0x11349c96d1d035dd6f4f52128f4b3452f16f35a0621691214b3a3a9707)
(k 0xef2852740d2f0b38e91152d474bdd21b32152c306ce1da5e8fa96b7335faed41c296fdafaca1d2b33163a57a2211359ba4df314aba38f137caf35cd13160f0b))))
(b 104
(k 0x933842b10c216c12cdc26697647dba7b9b68b038d9de2909baab9c259922b9)
(b 164
(k 0x18285296bbace76a2cc549c9110c3555b2b9b65de96a2a42b9)
(k 0x2e43bdc29ea4245d9cc73143b08b59b6cb38860e742d663710d2f76a8e1e4c128491344cd2bcbb0dfa393615acdc20bb3cb84609da5d99ab33451713))))
(b 164
(k 0x2cea31464e44328c8bb3a4a62afe079719dedec32ee3c47728ebeb90f15998285ab6182c35048cacccdb398a5c878a8cd52cd0baf84656767354c55fe96ed)
(b 104
(k 0x79244e11ba7e9ea8999a749a277a0e789ca8b1c4c50c5368d645b0c1f471768eeb9)
(k 0x1c2912cca31de51b54e53c4db31403eb73b9b6b931c284c53b8760f596c451d3f6ce6d98ec3051d02d55c82cd17473750b7085cc74b3544a34bc7198a59a16304e342c50582b3354bb7ad9ddb13))))
(b 50
(b 124
(b 212
(k 0xd16290a931e441d134bd0a41d132acaf34526b30ab7e95e748e942cfd8985ccfda29792513f1dc2d39304a183a44226791f54a10a711f43b1b5264fd3d53539172598ed02d5)
(k 0x2460e459cb474bcd10ec1aa59a94c52dc76a395690a5f774b57b06bc1d4277a3225ae92cd193c5da19b4719a6faeaaaa229ea7307859072141fb474a50a388da930e98ca169c8a6de5557ea05ab67))
(k 0x2de2615b9ca3956e140c3b4e1899135fd0300d73a0676d9d7b55d661ea76d9d57375568b0b73d9fa6d883cfe06688665087922d575dd56b9))
(k 0x155b39da8b055a4e8ee155d5f03b81a8cafa4e89af6bfa8eab956b9)))))
(b 118
(b 194
(b 112
(k 0xa32bc991ec6a9b64c9be6eb148b0c142d325292a45acc38dea7492a0a6772058235aac08d460af788fa8ea82231ba96a3aa094cee458d6a1)
(b 132
(k 0x1665295b250b34894b0b31cbb0ad819d65da0a59a163ea624aa0c609ea6c9be5d9c6a3)
(k 0xe30dab45692a72a1650abc89034d76d625a8c17ead7194244885e2582ab0afb555a233475791652874a8e97850ba50f454fb3d50bafb042da8e59dda858951cced2245bafb8d569f8f66b)))
(b 218
(b 112
(k 0x36eaeb344c772847328c1f4c5254a33b8db2947910b59a54a33dc0c154ad4481e2771cd052a5d922ab)
(k 0x7d0bdd6a30d556a0e559ca509132b50733d5e831ec12a7b235d640d133acb342c9528d06db))
(b 230
(b 62
(b 104
(k 0xf14b4e331ce506b2548928ebec12448b14650916b9)
(k 0x3ea84b32b440ca1579767795a23a4e5ca2c3ac6a9ca9542cc75795f22d273155a0e542d5f5f244bb50a0c1df5d3c6be1073c5826dd7c18307506bed538dd65ca5ea3))
(k 0xdd2d99e892bd0349d0b354206e349d0b1c8d6679aa831ec7581d6a5348d6c110b81abd1628ed540ce35dd063d86b55d2cc70d575a16177032165dbacf531d161162d92b0328c5195e56c9d06db))
(b 104
(k 0x254ad2cc1ba85a86be489763598e14279254917294645abc1e2774a8fa45ae4358579cd8e3b946e30a13592a3b9b25f9460ed394f5119cc6b31d1242d16c1)
(b 100
(k 0x1271b693a0c8d38cc13bc2b55e7198303042d235f609126d98a648859823c91a649775f6a9c6eb)
(k 0x122a1254471ac73155819d65d8a1c0c472aeeb579ca5ca2c41db62dcdd394758c25fa1645a54855798e1ab7749d0f22cef3a507216e53155a2be8d085c75ca57d1d6ea0a59992af1d4912ed4283))))))
(b 194
(b 100
(k 0x5fddeb3c4c9097e78cbc305ae829ea71819cbd6155ddeb7)
(k 0x59ccf28415ac1899a2b78579cccfa39763557f65c9159dbb9faae116ef3b4833ed0f55cd7066398564994a31a856e9b216528f22d95a2261f5087667ae52f))
(k 0x146ad08c1f10cc50fc5098f270cc85a4e08d26b7abe459da41a3e1da5ecf06ad1ce61fa4e458a15ca5e51c4c5b))))⟩⟩⟩,
⟨⟨⟨(b 200
(b 72
(b 129
(k 0x1bf2d3bd41414f914190a265fbed012261a48944d3af51411a55a7a9be409121a4bf4e94a0ad859a48550d5307)
(b 123
(b 165
(k 0xa971a7b1d216b4c850f444d5)
(b 201
(k 0x7e9eb6742d0f4ad111394b55a85a568891d45d0b4acbf0714167dde6f9667da1721)
(k 0x23b434843076783a966aad7311ea719fa83cac38cfd98878c44f5959de7da863f4d142ce32a49d8edb43bd318ea1e19ef5888a0bd51738e435b)))
(b 117
(k 0x20eef474855051709171bec5862e5251385a9adf11d42e228ba5af115b254f18ea1e949f65fa0a3f50b2fe26d50b0c4d662a55688a5a83a424e932f5)
(k 0x132f92cc94a0e8ea262170738da2950aaa0ee35f9924ca0268a1e7d9494755543d2b4b55b44d016fa0a3d4d141d1d2fdaaad))))
(b 48
(b 216
(b 187
(k 0x793e952859664eb3407f1d548ee4cb045f0ed71a22b709d88b5c769ea77a1687899b34f588866d0420a7971bb50b3563aad)
(b 179
(k 0x2c8fae3354c12644896e6092b51182489523e9be5b912689aa7c92a4cafc255c660a827c83eb8cc17aa74829c6aa9829ea930b)
(k 0x83bbce335d13107859ea6fa66182f540623314f433622829fa076b3682f53ecdf85cac2ee69839da07777b36821bf078583e96ee32ccc114966d05eb21)))
(b 197
k0
(b 228
(b 187
(k 0x909a2b710b3eb5c68a42859dedf43c2bb434cd0b8ea228791a4e9eac10d1769de7a9ae6aa16286b342dbe2361ead)
(k 0x8eacd3944421f334ae165fb54f1094c4dea789f68884737cbf304b33c50b8eb8c43ccd38cfd999660b3a4a74bf42e4278888d94d142cfd95951274a8bb4d52570b3c63b07))
(k 0x23a4ca1e789e43e98287cb4952fc4c50f9c97e78a5a59a564ad314b622f5056d56229cad619b136f9394851d4b58287c2caa9aa7aa0e7d9ae08e90b8e86256e39890b4b4d76fa1eed))))
(b 36
(b 105
(b 216
(k 0x99c44df515393ed0143d050476b8fa599c682c8442d9a719526a97e4ec746b9c682a3a3e96e599560d131a5cbf2d)
(k 0x17ee33541a3832adda6acb49d292598fa87a0b0b095c2d4383a96aaa5282a1e4e88ed25434150f286ada0a87b465b7f))
(k 0x549126297e469224b966d717c38912469353443f4e9225992e25cbecd23a3b8fa329026891a489264153ac10be5591ab39221e4d73450f3bcf92fd52584931f53ab7))
(k 0x216655694a4b8282595687cee44868a643360e7ca027aa6696ab48e632dcab0fc1eaab56932449ae6f98223aad224952dc8e4e82759a719e4ee43))))
(b 186
(b 212
(b 169
(b 66
(k 0xab4f5695752d5d5510df839833952d6736a7be0c569a21d2ed559ae445b7ab)
(b 50
(k 0x1ad5232b346d8d64e8ee6ba0ac11667b9ae82ab4599826dace87859e2da765cd695)
(k 0x3b3eb344736c2560edf43cc10ada09ee2d9ac336826892a839076fa1e609b62f2c41ad82569da6b84637cad3b9621f)))
(b 155
(k 0x19aab64967110fa58bf4df11d4292a5b9666fb8c2759278a5b0522296a3a94a0a4eb04888faabac29ca2ad7)
(b 148
(k 0x35cad3a4a937c11d82a22e35b99a6892d7d8cd749be3b08ab8d9a6f9ad0f)
(k 0x1d31138cad1057183bb34b324cb17489524c772c5e287d04df2228ea2a87907464bf2ccfd4552d74ccc7e8f282a1e839d2282c15f899294b17899ed5))))
(b 208
(b 167
(k 0x2cc99a176537c9ab44e91fa459a24e9aa788e95c4569626fa636585e6c37e160b70b7b956d7a66334d5494e34cdb777)
(k 0x5dcd152ce92c59b26671c44466fe58bf4f51294d4df85a0a6a8858fcd57e8cdc45554d5b369deadb))
(b 216
(k 0x82c7435dd27d9ab410eec7b1a54b06f516e7e9c6669be6882ddc63e9bf2d4649542c415c65b9aa6f9664e92b9b8e8749a413b0b1f5217a9a27eb34749ead7a0bb507)
(b 148
k0
(b 184
(k 0xd56dab7773d58363d33)
(k 0x74a74fb494d541430525a5bc483a6ab29f6a0a530b23283aba7aa169987a8ec8d3a407685b7cc1d38471d2c69620e78d0525484df3f55d0f16d9bf0b0a4b7e0ea5cceef03))))))
(b 228
(b 190
(b 50
(b 48
(k 0x47606ad2544ea3a7e92a549de88b3420e9eb060623874c852913a85c7519345beb3)
(k 0x6ba2c6b982e305695ccd9081cd2ab308b2bab489838cd38d19474b3225a20b34995c732256e4723a7a91d71a226b896db))
(b 42
(b 137
(k 0x7d238ee8b08c4b1cca30ec334aa519eac1)
(k 0x1666b99afd166469ae60aa68e9faf5344265824e9925894a6892a1fa85c1cc152cd1669ae5543b2c566e92aa273173dc3b60a1e11639c1c3b5b9ae20e631cc3b52d9aef))
(b 48
(k 0x27435e067e9decd12581b8c9906fc0ce6388fab3)
(k 0x16c3bcfa609ae1b8ef274d136d9a1eaad28cbf2ddc6772cc7195a24ace9e85688c4918e0e19a5b08c6368859a4d1938ccf2fd6e15b0b18db61c67128c85ab49329495264e647))))
(b 198
(k 0xfd969e2878ef55e5268a0ad50be23b394b52111a0620ee3414b30795693a6f9664ac7476ed15152cdb446ee1b6fd38c71aa28ec1e0682a4325)
(b 176
(b 206
(k 0x2173d49437d169e98a4e939789aa5fc6408d9a6b9c62eb394744a5d277d25822b41f344ef35c28c46569ae7797dbe1e2d13bcb32dd632d)
(k 0x183a4aaa92ce59b5ec12afd46672aaaf73d0b33c63271874ab4d135c5363a48b0434652525deac9c66bb7c474c625ac65b5b))
(k 0xe33dc476ceafd2d2556d3d))))
(b 88
(b 132
(k 0x335253bd5d6b59c1c6bbd6d0b8187ab5c7aa2a1f97e6fb8cd1abccc5f44c7199a689e28e8e3998cd2a4b71f4c135deb27)
(b 72
(k 0x35e87773dc50d5a7ba661fd9c1af3dd7871c1cf93c6b66fa66254ad4cc0fab699b34fb37ecf17)
(b 156
(k 0x1fd9cb390740d5799956899dc93)
(k 0x35d53172fced26409a798b9ea4287ecd1177a90a76adc5b93a0f956668cd1941f22e839d27aa3a07968b3682828355a7715350dda0686f81aad2cc7d2fc23adcc113166a3a37c0d9cb462e5f))))
(b 46
(b 198
(k 0x1ef7761cb3bb49d55c931e276aae819ae49ded5f09d66956588e2529664ca0a0a938c0d052b5aa19a56ddcb165dab5ae4a0ec6b35c4765aad37dda1f07154866a74a5304db3b84ebdca9414d63f)
(b 184
(k 0x38d535449d5dc22658deebe414d53d52525a78ac531a9ebdb74cc7d9d27a96e1ab1d226f535c292b1689af179683bbd51d2dce945d3b67)
(b 190
(k 0xabedcdb0e3b09ea7687b9c7073d4fd35c6bc5d114776e524d736cb71fd9cb1)
(k 0x141b3b34c137cb109cab587494b13349d358d71326695a38ada3d4df46541898471ddaf53b3c5cb736c4a582928ad1acf708ecec396266ebf4b))))
(b 184
(k 0x47682e33546093271952569ae4ebd47ab16ab877cb51d3c447ad966b10e345cee7c932598fd475aa828e32cc7135c952b4994149d0865f8aa4e9f5eb67)
(k 0x568eddb675dcdb2c55b1b68aa22bbabf33078e0d13218c60aae31f46baa20e6a92b65a4c91c85aaa8e966b1b3a6717))))))),
(b 118
(b 92
(b 50
(b 184
(k 0x36eb6bb9f3390db6f9d2728c57cc745b9b6749ca6998e394d5316cf0505bd9d5b2998e16f55474c5495013e4df6dacc2a5397da4a87a16e3)
(b 124
(k 0xfa1b08f0e5b8773f)
(b 104
(k 0x41ce93ecf13b414f3e45c7cc74ed6f)
(b 194
(k 0x9fabd0b4a4bb4e4d7ace3e5a6415b66f8a6c5082dfdba2cebf835e2728a6a105b98e7322c6b36c8e6f8a6b3)
(k 0xf70599f4a545cfd1b4c4c556c4754b5094b36d66514fb52e3eb78fb11dbfa84e30a16d96eb302cc8e7d295b672876698d7779fa2e5b)))))
(b 104
k0
(b 58
(b 84
(k 0x2ce4e639f438e4e8cb0e1cbaf45d6f119c3dfe76b5ab6a5b7c36e4e71a32839eeb7)
(b 124
(k 0x2270f3f4ad775bd27)
(k 0xb34ad196dcfc36df614ac52356e63863cfc8927e6d9c6b759cec18a599f4df2eca3274a96d8533153b27e9d8a6fb5b96c166a498aad9f5b62cd827298e0b391cdf6da8271accd53e56f27)))
(b 184
(b 210
(k 0x6facce511c773043e88e3c98a598a62d99e41cb43ed66e3045b947d2b8eef9)
(k 0x125555416da376f61d775ec82a1e31d7b10705d7a3ea4a4b530ca3c8e24585096f2d354e33b8c606d8322c5554259a02a4e6c8f67))
(k 0x11f4fc155ee9facca322c56d0b4c4fb9f88eacd1f36cdf4047142d3f1074aa7ea1bb96d170e37daa6ad9ee95a3ea59dab7a0cbbad69fab6a59be5b906cf)))))
(b 112
(b 78
(b 104
(k 0x23a82a84e9344c123e6087e81bc4f9)
(b 164
(k 0x8d24446b04af3a4f7314db21e8f9f6889ba80a32749fa60adcdf0c1788fa8ea56a1)
(k 0x13f5dcc52750b37c42e7e8ba3e8ea842956e7d91a6095a16785c64414c62999245a821f50cec59cdb254df2dcc116df62547d37d8a11d0fb75053a54327)))
(k 0x8b5087d031ec5b28c73122059c7cb6b394cf693a06318e6508952b5032dcab0a5475ba6097664a85163f))
(b 132
(b 84
(b 58
(k 0x4c52b3dd174bc38e0613adf1cefebbade95ceca356c21777aab1642dbe87892caede1f6b727)
(b 42
(k 0xc9166bb5051d1dcc7284a19f63e942adc5c5de87031554c525d7ade9586ea84c71dcf9adc9d0b)
(k 0x8b3dd5b54d3b61c3ecb3b791650cbcbf854e7ea697ad661e86adc5c133555b92238d52ad93a23add50a1727)))
(b 88
(b 50
(k 0x7d8f65da943894a23a16568fb3a6761bf0b50cd947e06294e937cbb93acc8a9d2859fa8e89ce2d3b4bd27475ba202bb42cfd6f992a1)
(b 42
(k 0x5bbed0b11d50a5e719ee8f9d237d1f858166d99f95eee5b056ba6161be5b5996e6c8d22dcdf3f4c9365432707742ca14aece506a65dad6494bba1a9703)
(k 0xc75291c3b96e56a162ba3414ac723a168f8d65dacc6caee052b767e5b4bc8e42e763b874cad551de4ea1)))
(k 0x4ed3f2342f2850b45c509aa7c89e6c9c727)))
(b 202
(b 84
(k 0xf91f28facc1430babbc50347431df685a06e30752bc42d032bdfd662993215edf2dce578a3a47d7b26256c0d5b4edc64f)
(k 0x40cbf89d286066789da84951e4b72b40e32bacd8e50c0caf27297a3ebfb3c7e8b0c1788a145a3a2d876166c7474ad3ec893a4a10c1b39427bbc4d6ab))
(b 100
k0
(b 72
(b 104
(k 0x274ed304152e55986e3ede23ba572f078b05433dcf9b3aee3c505274e51f7071a2f9978fd1f)
(k 0xb31fcfd9b23a83a5ecdddc5288e344b338d0b1f9f33b0af3047e569be5d9cacdb3c50c6e7b8a93eccf979430b3839f32f38d5b4ac5e1c73b27a3e83))
(b 84
(k 0x5fd5b4156f32543131a9a87194bc50e2e97c1c3de86ad8396635b93a16abbe41295bd5df68eab693a068589ee3)
(k 0x4bca6c10c12760a3e9dcf114255a162b65b9572755ccf40ca6286ab7b8166e3c5cfc4e95e50c9d8e8b))))))))
(b 126
(b 142
(b 104
(k 0x78d5d2f25eaba568359c6b0f1496ae97ace82a3a4bd574157667055c6ec1789d22cef14bd92809c2772ce1e283414b33eeae2ccfb3c65ead8398ef5b4ed5719cb35ce4e3f)
(b 100
(k 0x27e5b40c40d2542e766ba5e8b9dc2175745d061af2f16c859f31724e7659e065f)
(b 92
(k 0x13b0e37d98a5f9e3272745b16e6698a749a25f)
(k 0x2064e60bc41f72755d4b4ed6685b8c166d92d8216cd0fd5d2f49d063584ebc50b214bf314f912778b24eeb135c55d0645c774fcfb11e7617e77818d740cfb3a54b45c9e9b))))
(b 92
(k 0x7c96cab3ac47404306ce2fa7ea313f2386d88f0b939f26286099c7328c52dfa5f0fd1975906bf14b2ada26f8f95bd4356e2e95838ece7cebe4ee1)
(b 132
(k 0xcf273449b28d3f2c43991642c8b749f29f83f64eeb2cca13ecf951962bf0eb42d467c956c9)
(b 202
(k 0xb328c1c25987c8b28cae2fa0c2742f7c9e22f9827198f3b09e51982639c68fbac0f939d5d66669168e9d66487c96c7c8b635acd871f2c9338729cc9122ca30a3304867c976638b6c91acbeab)
(b 72
(k 0xb317e0fcbf3991627a6c5b2c4e120c4bcbe549f2ab)
(b 62
(k 0x1f2b33eceb2fc236ebaba5e83a7e9b3844b566aba5e70a0e55cf9a1ab6ab16675a06939f27081e27310d3a4495260a3e978fc45b85562d9623ad0317c38ecf2741c38f472f1f275c5d4773)
(k 0xc10f90a357916c9224be4eaacbf31cb1)))))))
(b 104
(b 50
(k 0x74cad8722c173197889d0acb9959167cd5d7708b989f678cbd1d0e17da0a42dd25048331de327)
(k 0x78bb42e5f64e97e6cd5d771e264cbce1474295325c93a879921836755c95294b178c9c5d52f768b670aee58d775bd67384f1938c52fcd135d07366af2b))
(b 108
(b 184
(k 0x8ea726dbed05484cd0919293ae9049649825287cb150b48bc43f5f685a0a20ac9374a55098ad5)
(b 164
(k 0x42cfb1328fa7edd3f4f1)
(k 0x5098b8b2d86eadd9f7dd5c7c837672b77d99a83a624e9933f5bd674bc245f68ea16418f92844167e8f9f297becc94c49d12295a426d93b0b0fd8c08cd5dba5da5eb77d9f28ea173b)))
(b 112
(b 164
(k 0x98ab693ac6ab8b778cec749e235cfc38e1e85a027d94274aef1f)
(b 184
(k 0x3c4b70c1789b666b14ad1d2609f6928fad743c5bb5e8e92238d0b8f85853af143ce9b39b6a1)
(k 0xa11f4cd6b98b3f078a86c65b9f65295b1f2028b9b6bb8a16bd974950f3eeae1f2c5304792b50b3ec8d284719e24894282a027d87ecf3b)))
(b 100
(b 66
(k 0x1af3f20c5b9424dafe419b68e859cfa334c4a12b4af305ae182f116c8336d8a85cec2529fadecf03)
(k 0x12b0bb5fca12dcfd0b5bd673151755c97a0d030a56d97e569427885fb5caf3e8e618adb35c9d6087dbe4e320ca14151d0809f4a1bfb5d6f3b))
(k 0x93becbf01fcbcdd7da2c9d35c2fc8e4193f20c1059fbedaa4e9925f85fcadaf630f8be1577db04c92ecbf20c325d27da024057ed79d84ea3e9fb04252f16aa3e4c916b71c68f9e29fafe069b)))))))⟩,
⟨(b 112
(b 78
(b 99
(k 0x14ddf1d22ca52ecc91be41d2d77a1a9da027d9767d1aa969927ac1419357a1ab6b5ace232bfd4d5b1ae2e54c6b4168e2bec9444bb5048c9925da54b741676f1)
(b 105
(k 0x234f2d52750b3e4f5414ef3a4489be779ea5796e8b0f26a88ea349d5b94a0768d27522e3)
(k 0x3e9aaf149c1c6af314d53e52a44b7ca32ac414e9529224e851d5689244bb28cd5789bec10ef1e4f15191a0a6793c54a458e345d3ab7)))
(b 88
(b 50
(k 0xe31ec792b4ab294892ec3c55648b042cdeab716e6f96652976a1)
(k 0x5ba55171be8ba84d12ec3054a6f8853d48d5b87d294ef5091c0af4ab7d66749a25d94a0f6b315e7a9768bb7cd1569561763489cf55acb3204571eaab6088eb04df2b4ef3f4bb3dd425f))
(b 80
(k 0x95a4eb3912531ac17eae3c85f3593aad047356ce76876b8cf559cef354f129adc3c676a183c592859ab3b38eaedb)
(k 0x1e22bb040fd5094d825f0e9598fa4492a789a2112f13a4f72347d214ed609c66b05fd1b17238c62167193b08c7d8bdfcbea3))))
(b 84
(b 132
(b 184
(b 127
(k 0x7cafc57932dd41482a74a9)
(k 0x4141f67d7ea2287898aedf27a8a382b64ad1215d95a599f2df1f6a0a4a5497e6f83cadc9d164a950d317ab8c0af45ab6c2585427d9664e9ea4c875ab4df254649faa12766a142bb16cc7264fadd))
(b 188
(k 0x36420546598d60d2f15485b38d5b250f1519224c91a5f93a6e9923582fb7cc956bd47d131409f64c9529c95aa18c3c75013e852deb213f47d375bebb0225d95a9d83e64a844892a4ea0a4c952d5)
(b 208
(k 0x54c44fd50d2908c95c3f532750b09d835ad4b1195048a2a4b32b4e3349022789d414f12cd2b3d87717c4f18d1a4d4789f682a1f294ac3c5c685c655f3b)
(k 0x1e32b07896d4bb7a86b5aa63c5970f185a1f879dc0ceb15350c789bb2b2d9461f6eb4651142e775f))))
(b 62
(b 137
(b 105
(k 0xa91435ce3a97a2e92a963d527495174bdbeb70dfb0a9635a44215166a8b64ea567d)
(k 0x5f93aa1a4e3ea8e48893dcd4352d4742d194955e45cd950d272454951c7d54b7c4851da1a5ea4a0e96a2e8ca4a2af4313ac3c9c46525a9aae9ac5ee62af253b4d561d0351e96b7))
(b 127
(k 0x25285a548d1056385dbc53552c7795e7d3ad6e9d1054e9f296a56a911a778ea254c957a843f50530a561f29149d4b758476a72755d4b57d2f08da4a6287d1c3ecb72b414faad)
(b 157
(k 0x8b324a92bcbb0fb3ad1d1f55a639eadd0c74164e97a2ed91732bc9d8ba961f5665195285abedf)
(k 0x284e92fcb715b8bb7c7e95a6f875284bf204f51316396687b648ba16df4ec1c3f4ad42d05275ba3e9b20b74ebf454b260e284811baad1ad0f1733ea4ea1abea5b7e32af))))
(b 72
(k 0x1f2a90faad2fcb30a3b1d5e548f64f071b7c275795615f2f4ed421c74760d4b57d2b22c38d226a99274ced5a5f)
(b 202
(k 0x2768e7585eb7131a3ab50d28edf12f719aa85a3228ed53ac3e9be579d6e3b58df1976fa8ee33ad13056c4e8ed528519a986f9f2b746489355313ac37d1675a8ebf9aaaf286765f)
(b 170
k0
(b 212
(b 42
(k 0x4a5413e49d0bb6f95ae342c2be8697dac4c9122325f54d5e7c93a27)
(k 0x13c44ca1225193e49d2bc37a9835627474652f1434ab8ed6114ac2dcdf7c93aa09421f285a32af2741f5ba85a32ad6a9613ed1537d494450b465c73b))
(k 0x132b7aaf9b50c27056a84be3e4955ac4709d5e55d1c9d)))))))
(b 88
(b 132
(b 50
(k 0x719e56e5f95e7aab45b9d678a165797ea527427f0b2ed5e3e97e4e96e3a9022fd4a56acc8e9b278a167a84fe164ea3256abdbe8890b1113e9faa5a1687b74c1294d93d576a1)
(b 66
(b 194
(k 0xbb979c6a31764caccdd0e35b9eaad05da35b285a4a6e9eaaf1b292a1e6098e858c742de2a5)
(k 0x12f2b50b3d434a567eaecc70ad9f90a858ee63a56575ac1c6b7364b32b64a2958e1f6e3404af43c87b64c1121c3b7d761c6ad2bcbf374bb36531305eb53))
(b 62
(k 0x3badcb31f4bf2441dd1a5da16af31c11d5db756e488929eab742dbead13f859667a982788b70c75b9eebb444af3d5baa1)
(b 78
(k 0x3f3f55d2f0fa5b94a14a512ec5e5083f530e30be5e6e83e5fa4e608bb6f9430d0bb4696e1e28d07d4a3c9433b)
(k 0x37c569f2429ba2b4e33e576b73c4c7364c142cb31c65b89ac15b25791278982a50fa60813a94af2353b18dbaa1)))))
(b 72
(b 107
(k 0x13b638df38d314651d3e6b64aa4b170f542d82879be4490b508f963a0a4aa57470ad3b913509ee7ca0a4acbc06295858ee3c43137c695098e07f0ba2a573f)
(k 0x1029d2fc52d0217e3f234c7284fa22e4695d22ad1b24a95a7194217ee93640fd199fbc51541d82a5))
(b 62
(b 120
(k 0x2ddba9d01e269a5aec815092a59a163e95ac1344829e268a56af)
(b 117
(k 0x2faec4768e2dc2d270be75c5c48a160bf1742d1155d4349dd6a387d29a5e5050b285ef8705f509ea4a96e5d85e758b74b)
(k 0x75b8d66519562da549d1dc3b93a839c6758e6ad0f74e88cb7cf73a4d9414d157a8461d5e779763acf52edf2176473d47714dc6b7)))
(b 78
k0
(b 202
(k 0x30556a12dcad2bc1f489529765782ed4ac12bd42568bc1b0895696e508df285834ecb587eeb5798e216a512c529423f234c7050aecab4451d4bc7e25b06a990d825f)
(k 0x2dd5328ca122e1784eaf0af7b97c9d05b5693a55860aacd10beaf45d423f))))))
(b 100
(b 132
(b 78
(k 0x1ea61265271f4285826498aa1bc45f8f2e312a6fa4e9d9c6eb)
(k 0x1ea1142c4fc892b4b6b59ec1e2c12b47d9f8f13da5e4f0f54fcf6609763ca167595c789294951dbf8f112a6095a3edfe5e938f54ed0b3c4579596b38cc12dcf1314c97597ca1))
(b 62
(k 0x3052b3bd1914259d7f60bc5053e40f297dfcbeb3b36e30775cde2749927196e7ca96eb)
(k 0x5f09e1781da64eb10c3dceca53b907085bac22b584ebfb04ef13b95a16e33e4bf5f1d625f53182eb4ac434ecbe318374b)))
(b 72
(b 117
(b 50
(k 0x4ed9cf744d7721e74a427a94254a167889d42ca1504893d4858ed1c2053a364f53c5054a8f510ced1f5132f)
(k 0x1d3470b60f9e239ced6b4342d8731f45ba393a0f87328541979472741f7695c18e7306d18479c3ced1a1e2a13b52a16cc7166ed10d125f))
(k 0x5789d74a4a7a892afc39bd5c6ad2ee1f29d344a93d4bf324ef3768e76a32c70ed3763297a8e25ea3b44c93c60ea1))
(k 0x3e912c12bcad38c9106c44831d5ed138c299423c58e75b04865f060a84464a8252a11fb04a62bc54ae65090a46a4ec16395c97ace7ba8e639d6089cdbdc953acf90449f456398b64eb06be77)))))),
(b 137
(b 89
(b 68
(k 0x798aadca53748ea06859ca87bc440c9a3b9ca63a2a31cf542e1e91086818f289a8e8583b93946759173d50b43e7ed5)
(k 0x2458e11a5c364ab219e4b31b48505d218aa6390a6a8f22141b57c4b9f9ac1e4812bcb70da2c50582729ea08c790eceb12daaa3))
(b 94
(b 107
(k 0xf1164db49431941354bbb3c3d093940968b789cadf10b42866318966b)
(k 0xdf3d4fb495313c50f3641e5764c8e2559eb4110f78922358fa2edbe1318abed0543d136ccbc0729a4f24590ad918d763892256c742acfa318d648831d3248bc4d587a3ad1))
(b 104
(k 0x1ea8b344ad294b315e45a4499)
(b 109
(k 0xe26ca1479254811021f97625a2c89)
(b 79
(k 0x608c6811d4a5264110bb319223a94a43cc14bd323328298a1688a129285da2c994c52544485aa8eb7285da16df354f536626690c1b0aa282a624ca4a4284898ca322e064a505395d6af)
(k 0x2148b08aabe2e6aa1e911159f916653c50b))))))
(b 177
(b 94
(b 135
(k 0xdd74cfd470a11ed9d971ac51da32136c3c57685bec18e165c8d6599b6459e269)
(b 216
(k 0x7d62b74ef45423469295de80b5482b641f62e55a16f10a1688fa6e831a847d22c6b529e26c956e9)
(b 189
(k 0x3ece52bc7d9ca52a12d50b3cb9bad910bcba12f1)
(b 171
(k 0x15f67d8751c3598f5b5bc42eae84a8e4598f7f)
(k 0x3a6d66b28e118c77f31d090d148881315472e4a52fea3b64fa0a56aba4ef3ecf12ccdd36543790ab3a4fa2c8d6578f1394e9364d21b75757d872843a57252dfc6b31df755)))))
(b 104
(k 0x59d16e9314d92ccf92ecabbc424912409662ab94c7)
(b 89
(k 0x488c2334455f3642967e2192c7714a5b966309e27b0e52699e6c8d5394d9989e2a31761ba62529428ba8e63a2c2a86fb94a13681eb94f93bc696a9a290837e1703174a15b5155041747ae531d2263)
(b 99
(k 0x9635cc47514c6922c488d245d1c5d902158aa4c822b908ade516298d2114af42c69258911dc6677822a514aa68fa1e8a6349ca688e514c693bcdf3ec7d3752263)
(b 109
(k 0xaf1a49520412d5e7894a8b22417703459123090a7b)
(k 0xd52450f0634890a4a976528a5255e245bacd91a2409826a8853554a4a9b24950b10a4ab555ecf0ee449464a8fa0e2b90689c47d1e9f66337522c5))))))
(b 157
(b 94
(k 0x27ad90d57d98a6c8d672a13552bc829e262d9c6c86ab6cd91acaf8b9cabb8d53c612a3aaf3134433daa629ca6c8995da170f15792a8e7aa4e6a9cadf)
(b 124
(k 0x18ae542cd50c727494118d6bf94a98cbc1b485234ef09)
(b 104
(k 0x11d4950f51d0b394c549d09)
(k 0x2dc428df3ecd1394c12e8bb4c5b244a342349187831a448d6f83dae4910f912c5078c5cdf35acea3adeab8a65c8db45a4eb311a938fa4c9122548d1f4bb5190a358f659857c5d16eb))))
(b 187
(b 169
(k 0x10993ded470aab95254175e899d3874fd5f1558ba7eafa8e84e5c1f5f650a7a92982818b340dbeaf90387a8f7f10f779136f94a98a0b67)
(b 89
(b 225
(k 0x89b043d567114c52110a6a9427ab74c718a68c14a3a9a319ba3c8b7a8faf4255b57e22e5)
(k 0x1096bd7f59cc13bc3eb129cc14586d29ca622aa88a6369729e2879a487982829ca98c843c6827a898a5c9172942ab22ea0a72909ba52a628298efb))
(b 105
(k 0xcf2ccd143c6fbbc989de87c85053145992e6298efb0dd7a9d2629f6b398eab)
(b 81
(k 0x18ad11ecb32bce93bc689ca789823c9de694a42d2e988a0a77c8412e996894a609ba0f6eb59bec25da26e966639824c942ab)
(b 73
(k 0x3bc87942ac9f6dd10a48902c14c5050fb789826f92262b443c9025592e2ad2950a6259912e5)
(k 0xe92acfb405050eaaf90361197979a3114244890a3a9424093221481264e960ce4305de6e9ca84818b79a5b94df2dc990fbb0b0672829a25d))))))
(b 127
(b 169
(k 0x204142a54692a6d1ec0af069f51a50932a307b4a8d2728fa1037957d1a791025d8d650932578c6105b398c8131c6b52a5c2562a87aae6d8d663887d24fb4f6820d2a53047d376aa91)
(b 133
(k 0x2e4811dc8d0ec2359e52aaa5c92c1748d3ec911f6aa908fb55d3159e961c489264eb10fbc9e44c9f6826357c9398a4a9de24f1d7da427b)
(k 0x19794becf54041a61ee51418e9f693a2e90bbc3ed053e98298929405054551352dcb3f0a4d2e3a92a0a7d97611b29495311675c8d69768982f12526088d3a52925315405ca1831d77a0a52e42cf)))
(b 132
(k 0xb342c14a0bc4f52b437d165694a389027d9227a9770b21e599e24c50f25d8a18cbb75885b148d2cd1d264f52dc3eaedf6dd)
(k 0x85ca555474729e27ad2478a3a6c9f67acc43962a88a427da171312729850ca5013d4fb4872e43d050956296650bc5013d6ce22ab73641e50ae94c444e728eaaa759a2fb4150b085c3e628bbc58341)))))))⟩⟩,
⟨⟨(b 112
(b 104
(b 155
(k 0xeda09fb473a51d3dd0356d4b49c046b3769467e9ba0daad374719bab38e941324b348d9c5adb7570cd5f8b64899278a163347d394c13c4e35187d28d0b3049347d675f)
(b 143
(k 0x2b493a8a908b6489674140c0b36696ebf2555c52d1f819eea2aae93b9481a3a8fab290a8aa59215142ce831db3aaeed0ad8f8d714176ab6ce87aae6d97f0b)
(b 151
(k 0x325571826690245acccba8c3361671834974d1475ca9108eb952a519126d9825b)
(k 0x282bf494b32450b048bf51d2fdda17e59bb5a260bec4755f76aae858b659b7421e85bb59a8a92692a0e42ced28d2557d7e7db8c47d667ea2a8788ecb50742d0323a85d7cd149d573dd9ae5))))
(b 124
(b 102
(k 0x167070fd35c4d1f194b70ed3587e5bd2c10d0b41daa82a82354ed2dd0b74d9c51cd535afeaf96b8f87e2450b08634b56ced1)
(k 0x81074a1481b3adcdf16c231b47d124890fd8f9aa329be898d61ad3f0d785d9d47292a09266aa171f83a5483902254818f8d635c6aa42c16883541b671da499aa1f8e540cfb2dc7d6ea5))
(b 164
(b 109
(k 0x96c7f06a0adc96aef211413eebebb9fb1315f78a7e1caf1576ee929eac1ab6859895954165cdf3a6d7071618f86ae9c3fbfa82222f15346bbb9db4b)
(k 0xe351adc99023539e2c136cdd3243f4e36a992729ba74ab41c63b5393274946cd14e6494a6eb146494e48946d7))
(b 174
(k 0x2cead38ca5344df0696ab0449d47729be7a946c51da4899a5f876b34bf24476b7d5a2fced51b5ca38afab4c15dccd5fc7b474df2d8476ef3f51ce749947b586b5acb39be3d4df35d7ddab3)
(b 184
(k 0x7eaccd75ba431f2426b9f66286b87e59d04d524d6f670d72d87e719d2db)
(k 0x264fb28ccd2dd21474216cd4755ad724c3459a23a933356e0fc611c50b095b5926cd83acc205ae66a3a4c98a19b0b394c137cc51e4d78380ede31d23e789ba60bed6e15b0b475b65b))))))
(b 100
(b 132
(k 0x2230b2acf53f51d4bd82f11568598a08d66922ab315eac9060b5c46060b3446f538d5662906bf0c162a3a648f241834c1dd6d5)
(b 142
(k 0x16649c1c3bc3b5b96cd74841deb7ab97eafa0c6ba7e6a98a60b3d0b3b41fafb35d1dbb9da356becd877cfc609af673b65f13)
(b 102
(k 0x96adc1d896adcb34fd0b81b54f12ce628c13bc3bceed53956e24846cf)
(b 92
(k 0xef89cfc5b97e0d55bc9cdf599da38cc15598a20e651de7e99a9ca22b72ad9f670cda09e262889b5527609fa71956eb)
(k 0x1565f85ee32b4c542cb333c335925f96e3c4b73ad0b218ab2fcf52b8b6c13b41d63b3f4a120d6e0859ddd7072dcad2fced2bb5437dda678cf6090689881bb45b33dab4b)))))
(b 124
(b 102
(b 109
(b 167
(k 0x29d9d2f1ad472ac35453b3af6bb9360d631084562a9561caa0a8525154248ab0b458fc59d1f098df5368e931d297b1a59d264fe162173f6894d3a63f6b)
(b 127
(k 0x194a649c4c14c9e4d856b71ace907e884260f85635a0437e9a8fa627d942d1)
(k 0x3f42adc93204296d97da2a7891a7798a6f8fb495a3191a24092f215253450b1f9de09e494989b14c6b314cd3c52f76b9c3454211a16559ca9284f345472ac8149874c0ed72d)))
(b 117
(k 0x40a1410ab7336821277f72881859b4a114129a0e40a160f95d41d0b68a44428fd2348526c935b9d2168da0f8e94d40a65552d0afd409071544f1846d5ac4850a158db475bda2d5)
(k 0x8fb4463194812ac7914c0f8ca839562176707c5368a4402629a15ae779e2729ba0a106b44ef394631ae6e9a27794d221be85234a51f49b1b5aab7)))
(b 92
(b 109
(b 167
(k 0x2d7670b5b0613b38d73f3ac125d627860cd68fc2d1d3f513099575f63ca4a3aa09fa68ad60ba4537cd1b0a8747)
(k 0x34bbc50a261f4815b9be66c7466982898ca2144d39d6ee92ac35465608924aa965091f0254716c0d624c13356e55bf428eb709a8273845c6542d1))
(k 0x66886ab244a112495184c516c8526cd50fd908b63f4ab48861245aab7))
(k 0x1b4891aa5f9821b5075587e76922458b66b2dc2f077c7ced5b966e7)))
(b 142
(k 0x16641cc10aba860e97a42b31828e922b736eee5b26cbf29c1fab7b39b616f8f59d2136c8ea42879b69aa237763c9c4fc564596616721adc8b2b445accc5538b713)
(b 88
(b 102
(k 0x76a4eb71e48d284d131c41e960fa4e07ec13b556b3)
(k 0x1ea78b1cab81a262dd2c1df1941d7e7b99a63847556c14b5693454b41c5b11d13599da75a4c2dd566b9d66f856b1c3f52f2448d7aaaceb64860a4a8591d49922214d49b31d7edb))
(k 0xf2d589a9c83048d14d12dcdd485c6ab059a06ee0d56ea16ad2dcf16d8b70933c582b352d07334ed0e3489822994256b25565b)))))),
(b 42
(b 132
(b 151
(k 0x82c5ca3071649424aabce334412b0b2d942b931c85a4ec3adeafafc18e9597a4a50842d179731e7e498cd254932852531e4eb3)
(k 0x2cc43e16929be59a3ae3314d7364d50371ad7e579165c885afcd559ba44757e62932879266c87d475aaf90c91f58a879b23658e669260fac5324d90d92da5521475ab05))
(b 125
(k 0x142b30b3508e6578f666c24d7254ad13178a326aa1e509c6c72e4338b672992b1)
(b 97
(b 92
(k 0xf75f99a6b0b356a0c3e9aab10696a966c7)
(b 80
(k 0xa19792a6b3dc6ab1d0920c8b)
(b 56
(k 0x18706d3f07d59962e744d57113b58b75f22c2d866914af41a264bc692351d6391650d2cb9)
(k 0x4ca0c1e34b448fa5b0dc599ccb9034d2c7d9fabe978e6909da4a8832346e35c69295130e6af31c4159a63a3495a39ac31c83598e63e9165f962264a519a6a932749b2b30d5768d2af359721b))))
(b 76
(k 0xa963b9c909f249a3250946bf0e5698bf34ca17198a669d2b30b33599a7197e6e9ca789eeaf)
(b 83
(k 0x44ce30599a5aa5895e7ca4cc1ae42ae57a5e830d86c96d62509161a52f474f1638f6e707bbe4af699be6b92a5085dcbca9324bf1beaf1ed0607b989a6b3294bf2a58e5c8779f4c9395634b)
(b 69
(b 174
(k 0x3daeccd0f6b92fcc724c2ecc9284d666972498831ac93a398ed50afe6c4b22d760d2f55991a5797251d26e3)
(k 0x938cd1cf755d4128e7bae42b4d65895ebb98ee7057a0d579e98ecb87acc5eea4a4b4b0c7599927c95e2ab9b5242c4f731c7b98d2d3d43daa0f566cc50f285af31cd74f5cf2f))
(k 0xf59fa8eb914735b9ced4248331c931328ea1282b0e978dfa3aaad513f5c98ea58964185baf92684a8ee3)))))))
(b 66
(b 132
(b 88
(k 0x5bcf749c16783cbcfc7c9bf57)
(b 46
(k 0x619aa6eabcab2b4931879fa2eab926bf06b388e64d90607dc3cfd7b49c7cd5c6655866c5d6f57d26b3)
(k 0xaac5d5f6dc6bdd28798e6fd5d6f61cafade232e942eae8be5d1311755d4a55d568e9be21e6fe8d5e3c4e92beab9d35547492b4c8baaf3124e6ab7d661b)))
(b 112
(k 0x1034b0f4e33445564a68a0b5715689a9650d1c30e7e284d72ad1d37ce9a399a8b9ac8b15f0886640916f7)
(b 142
(k 0xaba5f9720c9b43ca150d3d2fcaf0a3c857e73097a0f2e1672152d8ea1a0434d664d8cb976f14058e8797e57b442853f4bc733599a4193713)
(b 92
(k 0x1ca6e9e319050a452131c815f9e2e31663295e9f9ee9083e942b340b54f9051daaad31e126999ad1)
(b 72
(k 0x30e59b8cafb0e9fb54ed33c5f9c65795a6698e679cc469125f9b2749421f4e352878a551d4150b20ca118c4b5795ac30bf3255f7c9d2668c32fcc73b4f1325c6ab)
(k 0xd3449beb3055bc5a66f9ae89aaa9299ae3063cc5666f936d530e9893620c8b38dbe66abc57c23558afb0cab324c55698e508c352cf1374cf45cd53dd5e43))))))
(b 132
(b 109
(k 0x23ad5494af334df2fd194551138c9298a6c9bef90fa828d6929bee920a18f0557d27aaa7a2c72f4fccd98a32495be52458e5e9fc152737d5f464faf1)
(k 0x16356b560a1f5e2c522ccd38c335e2879d26b9baaf37c1f4d982ac4aba2e488c6789461f2836a858c9c834998ebf))
(b 142
(k 0xa397e5d86551d5a6b19a83204d120256a6c44cd2669ae71a1e90844cfab38e8f6978c5bc50126cad43da2c70d92db0e11da3abf134bcca226f53253ab1)
(b 92
(k 0x833e8d6d513a51c9d3588e84846ad3442ccd2688a3ab4b35bdaac71471949d395aa7c86ab75a2b1)
(b 72
(k 0x166bf0aad1cbbc39dad522ccf0bf9795e898bf4855f718bb37c9b11989966a5ab4cd31daa651472fe423c4f9598569a4451d48d12c7b6a889b24bf2cccdaf857ab4b1334b32ec6799ad531e969d)
(k 0x7cb444720c6498e13a5497e9b0d53eac4af0d9c74b)))))))⟩,
⟨(b 111
(b 171
(b 113
(k 0x8f4ed153f0f251a7e1848f2d46d1e53b51354a926a9fb1a2c279a2a769c9c533)
(b 97
(k 0x9fa7c26e7e8684f4af7321c939393f4f54391bb477236ff4ec7097e76946638ee73ccc5567ea2a6a99a76798bcdce7317)
(b 89
(k 0x349dac33847903526aa44cde649a2e7f9da4aafc5853ec4a724a81e53f691667a5849b5f952d5)
(k 0x1c42fde62fcf27f9aa1c4dac1194a909fd453d3fdfa6a93279a54a3a36888b0cf666a991b9f93d4cd3f555fa17e95ac93345d799c9e67d))))
(b 162
(b 195
(k 0x2cea3bb4a3c6c59d1e99a36b49fb2f)
(b 207
(k 0x1527d374bb1568508fb88ee438de06e45a1d369d05aa74b32a66e8bdec156a95d91a5f9ba3289f21d711dcbb1bc8f4e933651565489f2a51a5d89ba3c6f1dc3bad53a550874690a5d8fad5)
(k 0x4da751b3f4bb4445765e1e4d52ccbf574dd9baa2fb45ca39653b4cfa1af68ba4628e47a748506f4eb3e6ef3)))
(b 195
(k 0x27254c1c2761a8da2291b1c48d0d719ba9c91159d434e91a7ebb42b33f4a98294a2a468a1a7d3759e1ad5)
(b 198
(k 0x1558aaa2bb4a4933f44fd3eaa90ed53cc26ebb8a98e939267b90e9fde448df622afb30d76aa9e75d20e8695649a467986acbd2343bb43ce0e6a9467397a1ef073553f33)
(b 192
(b 153
(k 0x11f234e9265dc050d1396193e4cc5ccf)
(b 207
(k 0xa97ec6c4693a42952599c65fd85753741e49d8a8e25190abb0855d9fa4693b01)
(k 0xfaed1da429766aa2aafd852926480a722d48722e6aa2a8fb0932b6d9c1f53a7ea025f96671de47ea72bc83ca3c8d314871466290e85037c5dfa5da76c2c1)))
(k 0x49d17133808bb3565e88a7686d5523))))))
(b 117
(b 120
(k 0x45cf27d932b513749d560beab41c4693237a0ef34fafcbb35445d3e4895e4993a5d99b4355351d56c3)
(b 156
(k 0x10f2ccaf1bc9f24cbd5749792d534934a52f61a73171375592670936bb083ad4db2ed36d5)
(b 192
(b 162
(k 0x13a9f009a1d7eab3ccbd23c23c9d4d9e76f13a5e84290c7f5593291b84d509f6e95659965264b34e9aa73)
(k 0x3f5334990a9cc6c52dce619fa1564d946e78aaec17f0723d3639986d50bd57986479764c93a0534e9fc7323c9b354995a8431cc9d24cdd4fc8d354bd4f83ca3cb324c77264585864e91e799bd4717))
(b 93
(k 0x30ca324c87a0e97a2b3304dc3566d528eaeace5593a799fa90af687bfc6194d4bc9d9891e6aa0e9c9e6276c33cd392761f17)
(k 0x6149cd525a98a529cc5ca1a668baaa22f3f87a529ca7a4cd274fd5d0bb87c5d3941eda711174993a0538b8ee35a74fb41cd55a87fcbd3f17c585662fc5cbb4d83b4bc1e64d3fc5d475b)))))
(b 120
(b 153
(k 0x254992ec48d0d54d564fa7e30d7615f9ac8d6a8ba0e9d093aacfe6197a3792a11a7f2ed5e1363b4e846c5c5f26c852553ebf)
(b 171
(k 0x2a411556578ab225528d4e413fbc975525f8f745d869504ccfabf375569088dd7d864aa7ebb01e56b5976976176972d47727cc3449ba06b514f4a92fd2a2668daad394d49f2bc56eb2a9374fa9d)
(b 159
(k 0x3fd56428ca4f92abf3746d4a539)
(k 0x9d869ac8d0a98397e88a6a6a9f4fd1474dbfc40556619325784bafc671e5764590a06aa912c8d1dcbb4e9aa0bf29a74af264dd3543e9393f4974a6b6275ba1479e9cd3f46aa52b31))))
(b 114
(k 0x8dbfc2a5fe2a5764288bc1cff4552f2ec894a93331083c34bfa0897accbf8b8b37f9ba126c31e491374974fcab5dbec30d26549ff0f0bf418ada14dd8ba7e0fb42afcbb3fd2af3)
(k 0x9507bc3e667f9333fde66a9f64aafc9e9f6b30ab2a4d5449464dcff30de609b97a7e739aa7f9fcc307d97a7e47a8df6266f723cc349d3f28e1ebb))))),
(b 228
(b 188
(k 0x92c44f933c4f602839f2a4b5ce317671a9292962fb)
(b 194
(k 0x45c8ea4a28632879627ca047c9d2cb8b68086696d6239a1f210cd90a3a1d3214760a4861e0b174936329d26a968f192a3a8c83a6af2547519508d531e1ed1)
(b 196
(k 0x10512d7ca2a82a32d720e8c9c682bec719f2aaa3258a0a415492c6c6202d141cc7ad858c654961e971d)
(k 0xcd545490cd68ce42bcb320c7e5d8ee4d9627ccf48fa4a819f690876b5cfb534b1335179e827b8b85c5d033ee6b575ad5b1422c51926d2d20d2181a4a1f70335d1d0b174c2cf13363e6998f4b))))
(b 214
(b 50
(b 120
(k 0x82a049d2aca9066a0566548e65693a55a0b5511d5497e66893aceb37898a7d0789fb3d93a7e52a2ea58fd4965ea10cd2ccd12ac7322d4a284bf38d1d334c53e99331)
(b 84
(k 0x4bd66d733cc547c97a625790742e3e82b34192afbaa3a8f99e62a0aa1)
(k 0x2ac470a19ea9298956629f6978b9335ae1ae55acce33c4931cc8b3348f67166649ba5d9f67c9011ed213450712c636b868b34bb3e4ef1f)))
(b 34
(b 180
(k 0x56c2cfb3c42c46b20e16cd3e441d06359425d936405dad7)
(b 108
(k 0x176cd42cdd524ad41d313ecf92af05)
(b 99
(k 0x4fcf72d4d51749d1d0fb41dc6669768ea03310fd97a4f251279e8d68b8e705)
(k 0x3c67ac70d563c14cd039b5d9723a4a668d711cbf315062fd361f6a52ecad27441b34ab63d542edc66389b20d6625e8331d9b3109b599b2828989332f45d3f2e5ae7885565ed738cf142d174159a6b))))
(k 0xa5a75054955534497a62909214c64a68a0baf0cd9ea92588fa359361ec6b6b835b349b27a809f6c72c60b6705dcfcd64189320c6b569674da96263013c5253ed8e19a9d4950558d6d1f)))
(b 88
(b 66
(k 0x1d2669b2ad121669368fabc3350280a3e68aec2ce57669428f849b1cd347d020d6cd2853147da2b3)
(b 42
(k 0x16705b64976ad2e42ccbb416ce35906a125e294ad2ae97acd06217578f859c2ce3324bb48493c16cecd1f6569521a2f141c5755cd352d66c7)
(k 0x25ea5ab6b32b641a3eb3ab41070b59ab6829c668976034af2b4bbb3b34404cd5d897acef159b1c8f9424a99a324a5a3e97b34734180fa8159bc4fb2b459aa58e3f)))
(b 32
(b 123
(k 0x4bd5756c505f6718e34142c592e990994f1216166752bdaf07085b255e47c8fc2d2159a62828c94156281216809e264a3e42cd77496782a742772949d0b789ae98a0a709c6d1)
(b 108
(k 0x574fd2f3ece49fc742aed54bce956cb6405073a4fb2783eb314b7da0664a16f118b2767f05)
(b 120
(k 0x3146ba96b59f6b3a772f56d172b67898a6ac9c1ad52569aa20e6b4c49b25a78a0e8e9f5673f)
(b 129
(k 0xef5756d4b02ccfb9b97859b4cc5abab6a5a0c4fc3ea5ab6b78be9b09fc1d664057655ab66b20e3ed55204e95985fb64bb71a023650182d9c4e6aeb390759d2f20e749f6c5d5d66a5a3b1f)
(k 0x55b14bf1e2828fabb10541d2a7d8e26888392acc2b6e93651f32e93a3f2521e8fa4a35906999c87ecc4fb25452e3e35c94831f674a03493e5661b2b371868b54e93660aad)))))
(b 50
(k 0x7b34cab2845086bcedc645e0a59d9c2ceaf1f17e7895e71a3a828a12fcd3315668327617e83b5cd53c4fb97ab6b39568b8e6c7)
(k 0xed1ec739dd9c6b9066396250835eab3d1063dc94fb5987dceca143dc659cc720cb182d5c3ed06699626ba4a988989ec67598789dcd731c73b3cbc20eb33ec773e6ae8e9e31f))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x400040100100000000000000000000000000000000, 0x40000000000000000000000000000400040c0004000004000404000000000000000000) :=
(b 154
(b 110
(b 112
worker2.2.2.2.2.2
worker0.1.1.2.1)
(b 86
(b 112
worker3.2.1.1.1
worker1.1.1.2.2)
(b 94
(b 62
(b 242
worker0.2.2.1.2
worker1.1.2.1.2)
worker3.1.1.1.2)
(b 92
worker2.2.1.2.1
worker3.2.1.2.1))))
(b 170
(b 102
(b 66
worker2.2.2.1.2
(b 50
worker3.1.2.2.1
worker2.1.2.2.1))
(b 94
(b 142
worker3.2.2.2.2
worker1.1.1.2.1)
worker3.2.1.1.2))
(b 178
(b 86
(b 42
worker2.2.2.2.2.1
worker0.1.2.1.1)
(b 110
worker0.1.2.2.1
(b 94
(b 50
worker0.1.2.2.2
(b 194
worker3.2.2.1.2
worker3.1.1.1.1))
worker0.2.1.1.1)))
(b 186
(b 66
(b 110
worker1.2.2.1.2
(b 86
worker3.2.2.1.1
worker3.1.2.2.2))
(b 50
(b 102
worker3.1.2.1.2
worker2.1.2.1.1)
worker1.2.1.1.1))
(b 194
(b 66
(b 102
(b 118
worker3.2.1.2.2
worker1.1.2.2.2)
(b 142
worker0.2.2.2.2.1
worker1.1.1.1.1))
(b 102
worker3.1.2.1.1
worker0.1.2.1.2))
(b 110
worker0.2.1.2.1
(b 86
worker1.2.1.2.1
(b 94
worker1.1.2.1.1
worker2.1.2.1.2))))))))

private theorem closed1 : ClosedState 279 (0x4c0100100000000000000000000000000000000, 0x40000000000000000000000000004000000c0000000000000000000000000000000000) :=
(b 117
(b 171
worker2.2.1.1.2
(b 165
worker0.2.2.1.1
(b 169
worker2.1.1.2.2
(b 167
worker0.2.1.1.2
(b 170
worker0.2.2.2.1
worker2.1.1.1.2)))))
(b 165
worker2.1.1.1.1
(b 173
worker1.1.1.1.2
(b 169
worker0.1.1.1.1
(b 161
worker3.1.1.2.2
(b 167
worker1.2.2.2.2.1
(b 171
worker1.2.2.2.1
(b 170
worker2.1.2.2.2
worker2.2.1.1.1))))))))

private theorem closed2 : ClosedState 279 (0x440100900000000000000000000000000000000, 0x40000000000000000000000000004000800c0000000000000000000000000000000000) :=
(b 157
(b 165
worker2.2.2.2.1
(b 179
worker3.2.2.2.1
worker0.1.1.2.2))
(b 165
(b 127
worker2.2.2.1.1
(b 121
worker1.2.2.1.1
worker3.1.1.2.1))
(b 137
(b 167
worker2.2.1.2.2
worker1.1.2.2.1)
(b 161
(b 109
worker1.2.1.2.2
(b 123
worker1.2.2.2.2.2
(b 144
worker0.2.2.2.2.2
worker0.1.1.1.2)))
(b 153
worker0.2.1.2.2
(b 173
worker1.2.1.1.2
worker2.1.1.2.1))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3.result
