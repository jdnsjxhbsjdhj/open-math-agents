import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4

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

private def cellTable : Nat := 0x2150983c0a00ff7f3f5f8fb7d3e1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede6eb71b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c260b017ebe5eaf176ba5cae16eb65aad166b258ac15eae56aad54a95429d4ca55228d42a04fa793a9c4da6932984ba4d249147a391a8843a19088341204fa7c3d9e8f2783b9d4e873391c4e06f371b4d86b349a0ce6632990c66230980be5e2e970b65a2c960ae562a950a652289409e4e26930964a249208e46229108642209007e3e1e8f0763a1c8e06e361a8d06632188c05e2e168b0562a148a04e26128904622108803e1d0e06c34190c0581c0d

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
private theorem worker0 : ((((ClosedState 279 (0xc0040100240000000000000000000000000000, 0x40000000000000000000000108020004001a02d0800000000000000000000000000000) ∧
ClosedState 279 (0xc0040100200008000000000000000000000000, 0x40000000000000000000000000020004001a02d0842100000000000000000000000000)) ∧
(ClosedState 279 (0x20008c0040100200000000000000000000000000000, 0x40000000000000000000000000000204001a00d0800000000000000000000000000000) ∧
ClosedState 279 (0x200000040040180200000000000000000000000000000, 0x40000000000000000000000000022222023a0060002000000000000000000000000000))) ∧
((ClosedState 279 (0x200000000040040182000000000000000000000000000000, 0x40000000000000000000000022022222023a0060000000000000000000000000000000) ∧
ClosedState 279 (0xc0040100200000000000000000000000000000, 0x40000000000000000000000000020004001a02d0842108000000000000000000000000)) ∧
(ClosedState 279 (0xc0040100a10000000000000000000000000000, 0x40000000000000000000000000020004001a02d0000000400000000000000000000000) ∧
ClosedState 279 (0x2000000040040180000000000000000000000000000000, 0x40000000000000000000000002022222023a0062020000000000000000000000000000)))) ∧
(((ClosedState 279 (0x400401a0000000000000000000000000000000, 0x40000000000000000000020222022222023a0040000000000000000000000000000000) ∧
ClosedState 279 (0x20000000000400401a0000000000000000000000000000000, 0x40000000000000000000000022022222023a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x20000c0040100a10000000000000000000000000000, 0x40000000000000000000000000000204001a00d0000000000000000000000000000000) ∧
ClosedState 279 (0x204c0040100200000000000000000000000000000, 0x40000000000000000000000001208000001a00c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x100000000c0040100202000000000000000000000000000, 0x40000000000000000000000008020004001a02d0840000000000000000000000000000) ∧
ClosedState 279 (0xc0240110200000000000000000000000000000, 0x4000000000000000000000000002000c001a00c0020000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040300220000000000000000000000000000, 0x4000000000000000000000000102000c001a00d0000000000000000000000000000000) ∧
ClosedState 279 (0x20c0048100002000000000000000000000000000, 0x40000000000000000000000000000000001a08c8200000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 189
(b 176
(b 97
(b 161
(k 0x18e8d414e51fc9b0e5518e66390e4f91a45d8c1b4ae359ca3fab6a198e56a62469164b131368989b54650c61599161b6066315a959168fa86ef)
(b 155
(k 0x8b46aaacf13246977310bb87c0d19)
(k 0x173171462071731d3e8987e5d89b22cb931d0f331076c93f8c916ada56a1839557019888b98c2e67e874c5f208b59a56ab81c3c244a25999e2aab39f9e28191a172612448d40d325553140d7705)))
(b 161
(b 136
(k 0xfe9123c9b28c4c5569ba9b05045a0556f9156a508b35c7f5596da6966cea6a2327f4c48b184cf246ba6d)
(k 0x1f2631e53d0ab98a7a45a066d13d47caf3685198cc77cab42358e2346d3e4ab5b4c094b1940cc6b307954946398fe36916cf))
(b 177
(k 0x147052e4ad2a47721c54be44c5f25ca7a5683caacbb2346d818f51853d3029ec0cdf3bd66632bc2a55683a7a5d9a2d9)
(b 89
(k 0x2ce55a0e9bc048c9b2a516681a1e98b8c428fe489667a836b3cd92ce0e77c7c4ce3ea982e57747c04436ce89c3e7e6fa6ef9)
(k 0x1f30f37cc547c59bbccf40cd12a40f26359849acccf229a2548a3629058189928cad77851c149b214910a54293281922a9234cf570b33192668932819be7c83c662b933cd940d4d2ee0b37)))))
(b 155
(b 180
(k 0x2657248a5cfb294839f68fc64e3296a8a92a2a7e82c0c416aa2183c964871e62c9dd4a0c68d2949940d2eb3)
(b 168
(k 0x8ba48ba18aa281acd3133d190a4c5d9e81a628c90e1173f21c994bbc4bb081b8e1e9c85ca948b28cada4922988abd76326d)
(k 0x206973f4bb33d3145cf544d0547c08ba2aa2972961e7aa3e9c882c5c7aa7282c7ca598843a94526ea9fa5e32f1)))
(b 141
(k 0x464f93d50d40d211b24ba3245aae988da7aa060c6b3081438968b37c43a2e9fa4ca97cc3c2ed2e8ba927a9397ca06525034c55751c974ad1f44c9b78815e869706f8fd4659c5e3b05)
(b 99
(b 161
(k 0x36d0d661fe7a5dc1d034c4f502060e9a9b45d6cada98c8452aeac081fd4a409b48dae9a3191164292e3f8f22cc971fd0e56d3f819f31d)
(k 0x4c44863f073e513465034749702169a875c9c619c792348b2b531475f20db3f08d59a3278a628198d2f0f0f16c99e5d83c602a6cc66e598839b4f12ed2e81a3b05))
(b 92
(b 112
(k 0x8ec3d213ed1937c434fd4653d9f896719f66fc5c2b58e459ea87181829c6ad9f703)
(k 0x2a49722c9337c4390a878f23692143e3252c9ac3d57516063d422d2643952bba630f131629529fbedf2ad20a2727abe423a9ac5e7f05459ca0f98b92f1d1b5f6cf))
(b 85
(b 161
(k 0x27b073e50334521206549a31d0a9265765155618b173467a152ad264d18ecc44663e90a3a6887ec84f9ac845aa491294a125cb3a185594a36b64972cca94398b4d)
(b 167
(k 0x15754bc51d3446d085319469922e4baec2a59e369560d95cc5e3a809773f0c5519224b9669f9774d)
(k 0xfd8bcfc0db0190b450320e8e9e28188eae5434acfd7c9a21f31d2ee6212e9895a6c98cbb2a43c692718ba528da2ca1cd13169b0f)))
(k 0x82a4cad0757ca2c8710581a5cb9294415e22e9e4569f6519be828f2574fb415214b9b4415767c88bbed0f3e5038e851c14d125de285)))))))
(b 199
(b 112
(b 95
(b 176
(k 0x25d37031a5e7ea893243a4271c3c9e9c646a0a245f23c94b17)
(k 0x25ddf0f384eb09fc1d0b46a7a6dc5c0c6f9879be8595682a9a9ec6438e7a83a0a15b52c3c6178c848b8a523446a5c5526c6dbae1e2068d3ac2145922eeadb26e0a51cf3415df1d))
(b 89
(b 176
(k 0x43c7f07cc3de241cba7d956633bc0a319318f28d10387a2e56a3e85a1a1ad3b3947f22df6778c26d)
(k 0x29ab922c1ad4a9f8ee45a3442d19a6883a1f4d90a728ea6c272f947c8b87a06db036ce61e7da1a809c681a0eef))
(b 71
(b 161
(k 0x9b529b4ab4f48ca1690a7a81a2e8d136479164c90715)
(k 0x9726cad1cc791d442e3eef057569324d83f8828323c7326d4a1361b4855ca948d4b9170f043468fea3a3a1fe2e11a833b82346e9b20c7f70956458b9264df43c3f1cc1ad368d22d2f05))
(b 155
(k 0x20c1072baba3a8f9dc8ca2afb04b3688a9ad1f46a3a4191697)
(b 143
(k 0x18e5713d2e8d08abecd61f84660a8d2b9729b)
(k 0x12e7f36c42cda8e9329b1074d8fe418d6398ee8d0fe2b83f8ea6d4d8661fa7a4c956458219b46b1cc7711936a6a2c9f29ea068b8ee1366d22c978a92d1afb))))))
(b 130
(b 161
(k 0x45d3147c9896ac09027794246c6447e7a3695675a0b210fe4883ca34511cc6d4588d5083e4f31f09e9e5212863e7f1cc855485aa0c8d3bd2f15)
(b 182
(k 0x10236a2a974eceb3f45588b46aea475523a82d5163aa6c7f24c611b4ab10a4696a4da5d7705)
(k 0xf18ca0e98a6a8ea3e75a970f0bb8ca3a9891972893284b52328ea3e9b83c153d12b7ca3e18cbb8284bc15373450d7288fcf432aecf115418c9b409b60f15)))
(b 136
(b 161
(b 176
(k 0x8b174912ac5d9562889b4b9f2529fc294fe568b698d2e488aecdc31245311e5366d)
(k 0x36a2c9711f83854d348b4f6322ed3d08ca94da5095255d36427f1524b8ab4594248ad42e853723074d45d90a8285a8a9ea027c8534db0547cf92d4a51753d8ca629b))
(b 182
(k 0x14d8f8db0724ca53c4eb14a5a8309fcb54b9168a9d70f0216933131845d25b60dae14dd367985dd256a5351d514bb0ae5a94c7596a8b12e54984ff05)
(k 0x16b0b0b58ea168cc15150b58094d2d51f829a27e9e6e50973467e499529889fc651f1b533344874d838d427f1748b2450b1e56a21e9fa5c0c3374baece3087ae9b62b07)))
(b 109
(b 161
(k 0x4c5074d50b0d198c5d1f06d2452e8f93b4adf3154845588ac7d1a819762ba814d53d08b8fc54db19)
(k 0x2628ac3d0b3bd1f3cd4b3ac236168aa1e1e3154c5f222f154fc4548d4bc3ce13ae06990ef43caa1152ac0d1f4647913187be51a5d8a4a630f4650b36c1c4550f8c9e721))
(b 115
(k 0x36a069bc150d4042e8db0f1269ea628ca4225c853e56d20f0331c544f62e6890e9094d3c5214748b3ae0a0db07475213c61e7f06d37e32439268ea425351d4861e9b04ba2e62ef)
(k 0x136df0839b4e52993281c1413631a626d8ca06fb1be858729b535264ab4760a06da6c65f691))))))
(b 112
(b 89
(k 0x21f4d454ef3e47c93677a2a52bc4e3049458ba3195a8d232309322491a568621862a6d)
(b 155
(k 0xf18f95a7711f78a2a8e9c656c5c2148d318da6f93297)
(k 0x36d1545c86a027e9f33f11f46a2e71a421f31f45e2a9f08d4b9b63f8da859323a936292a522d173e48bab4d931c3c246b22e8dac29c25351a8e90736cf14562f05097428e6528ea368756da2edf)))
(b 160
(k 0x1be87caeba89a2a226df9e9b48ca3e8abc45261e9e9be4caba82c7421e2a7092e56a0e629328d)
(b 136
(k 0x973ac6d14af1909cb0f26b0b4544556a3f9c279937070a4d370a8c818cda79e160e85a2a78830b3aaec84f147d0b456b28e83c5172144c1feaf074562f05)
(b 130
(k 0x22675bd4fd404f141cef45446a2a8385d99c8b879de78a5c4062a90a0e6d08b8baba46a2a54a3a06d8391622e14486aa98d644d64245c5d7705)
(b 94
(k 0x5263a8c97c5d454469e2971057895d236326d3ace322a75a26858c29948d8fa933d)
(k 0x22e8121c613848b0df298c2459ca9ea5c8d22e4391aad10e9da0a77877cd5213c4e54f52e5281be6d809eb3d087a5e4282c744ba0a2ae972950590bc66285)))))))),
(b 184
(b 100
(b 147
(b 173
(k 0x2a6e333d5c812c46896296abb37089ab9b696a9e80902b50756887a8c4e3318d121c26b07ab98d2d408da97)
(k 0x673d5127cb44932a4e3434fd1134056a49a3e68c2c16a96b6c5dd0f1f838386a3077c9c71b))
(b 182
(b 168
(k 0x99d952d4ec18a451beca2e902893642032dbe8629d9b4b110fa9a7e9db8cbea62a89022675320497a699f1f)
(k 0x46cf5a6a1eeb4bc4fdd6878de859526fbf53b43456c810e8b544ceb14c971b4b328eca6c8890eb37ccc8125ca33652b3169b01))
(b 112
(b 197
(k 0x83c741f23f42cea75974e30eb8e9bc759f29ca1636a4c22497859f271ad44a61e1f33d8e9d6718174899ed5d3b3e444b8e0ef5)
(k 0x1271b38d393d412e56379ea30d2643c3c0c70f21d2eef10b75a3eb5))
(b 168
(b 197
(k 0x24c6d2248b0c8d952d85a62ae91f594f9576a22a30f71ccc3e45250a168fc7471a3668ae29aa72aea5ad902867a452c497ab82a6a73d8f902534814f5f221f5171a76f5)
(k 0xc645a5c4347c21ec322a2461a6697b8cab8abd352d42d4f4cd37879c32b46c2a30fab95146e3f35))
(k 0x13f47ce34ad0d3d4ef033d5e1e70a7f2f11f77a1aac91b42dd69784fddeaca6a972d4eb879c28b0879d72b7aa5a809be77a166982263a9dbd4c54052d37d1b3bd0b34e7e133bcdbd393be6b13)))))
(b 132
(k 0x47c4fd2f8aa3e12eb387be44550f46d67030eb8d849b0e1e549defd)
(b 76
(b 112
(k 0x2bd394851b0e18da4cef2031510e708529a83a8ad748d8de1e6166f9de1bf073bc6f21eba47d018a8eb4050f36c166423ae16aebf5274d)
(b 98
(k 0x3750343cef3f5211d7352664dcc33867e689de9894707)
(k 0x3ccf4c628852b92148391546d3d42c5763687c1cdf4f883b7ceb43cde12d70c1ce53ad26779a2914842e4de375166c86cc846c9c24b8a645b760eaf)))
(b 68
(b 112
(b 204
(k 0x22b3f37ce346c14351879de3ca428dc1c12f4399c0425c9387ade90887386366fbf42d63e3c9de809fa0596ea44291c5d70b)
(k 0xfd4350112186a7e8092b4fe176511b7ecd443a165a8a2509de579c63cc1c3d43a27f0b759627c88dbd4fd37c9fc3cef1de85ad4e31d))
(b 94
(k 0x3f51321e8da7e85c1ceb11b89a02859fa1eaf938dca3850f3d51b2060f4d3bc3763e61a2a7c92e6f9c622d0b4fc6f759df3d)
(k 0x3150272ae4899c2a15742852e758476a3073951544b7444b643957285a427a916aea3a1154492e719d6c3509b2790a16192e12e7cccc61bd4fda6a3a759c285)))
(b 120
k0
(b 180
(k 0x122a11e41ea5a9e52247d0f5095472932853ac879be8d9de7595e204f54f4d13bd4285877c7ce13ad321fb0f42d1b3bc0e28799bd433d0b389422cad5663d)
(k 0x811d480a063aa64af04cc04aa48d942d5426290212e81489b307)))))))
(b 161
(b 94
(b 192
(k 0x47ebf15102969c6699fa36c653147441e9a96a3a3f912d90f56ca327591236a74a4a3e36aba699d6718fd275eb3d)
(b 181
(k 0x505bb153e49d41c8aa0eb096a94a7669cf41b51a519b2a484a5fa40c14965493e5a9a22cf694f4d95e62b4d)
(b 82
(k 0x116709d45263a609a683dfc7f0e17ca0ea2bf51508d2c9a26993e369ac8ea9a358f94753a60a923fa042053a1b89e11e5192c9f59d37358ff3d)
(k 0x276f91b43f652839b28a8da40d3438db29d9d636cf41d5462a9b32d1617ca7a989b2b38366c268da4e3206931d09f599c27e902d30d31ad1627b374ea62408da3f88e964d327c811b5c28f))))
(b 100
(b 204
(b 193
(k 0x2bb19475311e48298aa89eab4a7b612627aad2a8af335)
(k 0xeb2cdb928d314ac12931bad35d6c4cef15f89a3a6c9ca51a77671f27ea7a899ba8cb8415d4659af26eac298a331f0a935a3e0975b2ccaa484c59e8f20b09d497055bdfa26b9156d027f))
(b 214
(k 0x253035452f59559465315040b28da0c7440e5e759ca8ea773d2d220aba68a0a08a897a91f3ad055952d34c6d3498b35)
(b 74
(k 0x5763a83c0d314a5191ba988aca2e33351a6ae92f3d53547519ce9c69692f4d53bba9d73d)
(k 0xf32d4c490a5297a773d1b28ca7a7596669cd44752d4c5210a127cf4b33193d40cf9414e11fd07479551f))))
(b 112
(b 204
(k 0x3aaec484e2ae88b3a90a3f8f25d2348908f7089e4fa3e579fa3f8e147ca31fd372bc140ab133a8f257ad4474e26ca32448f2394af9e91b15)
(k 0x224177055760e699f27ad851d4542d67a8a9a62b6a4c14f54563a55))
(b 103
(k 0x3ca3a7c98a9e8f42baed4d214c12240c6c1224f22b9132246b20657384aa6ca341a4ae608c66d)
(k 0x9e9fd135354901b55f4944e7a40c6d968fe55142149759555e4682262b35484a14750a3c86d2843f6eeb0a6a44aecfed9)))))
(b 153
(b 112
(k 0x9142d352ecd34148fc555d15521113b0850e0b6116a7acf4d9525231d1675252682a268a949455f29aac28fa7a2f33d2d5134551f4156185a1f4d)
(b 175
(k 0x9d5348d48429b214e9228abd4cf34d0f4b51d09d5be3a29b15525214e52d6caaf0514d8ea5269895a76728fa2a9da7af9)
(k 0x5349d43d0542c27a918ea623f90a20b1d67a64859f2b0a62243376c9ba1fad9a49213e5056782ceb94fbe50542d228b)))
(b 145
(b 113
(k 0x19e23e9d244cf2fc1d0b43503083a351d48976458f244c53395194ea061d4791451d59c1413b40a460e59ad61029122c9d72be43e53aa4a426e85d459e2274bb3c56689)
(b 167
(b 147
(k 0x29e1c33d76488da4e9494c5475712d4754d2ba8298d3c548a6a49673f2ae36a7e49836d34815e55d514af37)
(k 0x6d2ec9d4b54d1b3214744de77130daa7aaeb0a32a6a7e03746a5a8e8ba912edb2276534348b4ec1c4fe52a2846ce56183a82698db9a8918e8a4dacdb3648f28d373f69ab3))
(b 95
(k 0x13a48cdcf110748878d5cfd5993272a5a8940c1fa4cc1d0397b8c2cd0397b4c7e9ca9ba1a478a4c1d6b2647eb1a3c8c6b0cfe5ef9)
(k 0x133033e412d3a48a7e27248cbca340a2b0706d5760e78a168aa06b306797a264c9ca47aa4f506d839ea7e838c1d373c50b3d4fd59a0640cf93943e4ba4684b4a6e54ecdb073f5229f))))
(b 193
(b 181
(k 0x1cb31464d90b37aa167c89eb05454b60f6122a9e9f296ce42e53e57d3b5a9a63c53d2cce557cd35145265a9ec1cae91072c660a78a1e7ea16415714b469e7a59d454942e0f4d)
(k 0xa6c1c78a1a839cab114940e0f2d10359b4c2ce1aa6a3ab0aeef909d838da25aa4c1cf142d121615995ce522d0b0dd629db6d05))
(b 113
(b 181
(k 0x33c9d48467a7615f6c93a5f22523070aa519b24b4f14889ac1d054e9f3131073c53b3e436224751c45d2b9073c4f9899deb3)
(k 0x41c3662644a450311d82916449ca9aa740de9e288f241d133c512b30bba491646a426e867c1d033e53a3e5670f))
(b 89
(k 0xa7aaeb11b49d0fea799e1eb3f5254d50d31ab8992748b14d40b3c0dd26a683e46acce5b3c3c265721fa7f6c9f214d9eacf073d4f955c534e84ec1cf53f59e0e271c1d0f0bb393f5671f)
(k 0x1527f484e52641b34d829531304ec160e729a24ca4441d76a6a5a78a424cb3ca4a32819ba488e541d4d3c59f0f))))))))⟩,
⟨(b 112
(b 109
(b 104
(k 0x11e4b31c870b237a4ca3099244ee3c8e22889e2c9ac54c938781aeae871e58e4b94663)
(b 111
(k 0x1330f0792c8964c89935a4c711440974b308d636a2a47a1c2767a558a99ad4987885cd5175190e52c12426afcfc51265fa6f)
(k 0x3d5151bc12cee0c6a31ac9b22c871bc3189643a4e766d06d4998e4891a3089e478e23b89fa2c935ccc697037a8e7a368ee458d65d93243a2a27b494bc4ec952945526e3)))
(b 89
(b 70
(k 0x6d25cd31dc0ee634eae5150359552e3191e298ee24a9ec5dc69311959d268f92e27a933d50b27aa9a768ece5fab1)
(b 57
(b 163
(k 0x2e49338c4ba5ea3a768b2722e9b44a67ea5b06bb93d4954b4768eb1)
(k 0x26c932e4b113523d62368b62993631a1e639e41dda69d912719269d0a3ae51e1b58e87c7c38d87a9a5e69a3e147588ad1fa5a768b))
(b 239
(k 0x9d224a525c0aa11a74a53b92e8f9c67eae4bb2925d9c628f254a53d4bd3936a4c1e51e8fa1e2534f7eac41452226962508e3328d68b)
(b 91
k0
(b 44
(b 252
(k 0x14a4e9a6b947c931acbb0f209d15ae5128f9427198c1d98e2d91e318d638c5d4553655d266d0f2a9a2e94a9a358a6b1)
(k 0x1294f535454a6a528c94b9ea928a9e44f5365ca6a8ac7c0c6895c85ca248f1acda71a740ef358ca525894923e58cfcd316e7a13b3f1b5495364afd))
(k 0x1394d94a5c96231162529121f844a958e7924c31d4a15a2a1f8a658926552d44997671849b8ca5368a98bd62fd))))))
(b 104
(b 71
(k 0x79bad0d2547c9d078d25254a4aa8f925555493c8359e4770f2a31fc9347c27ab0a354cf2478fe8f9195242073fc0a724cc7515554ab5f25c554aa4e91e4ba3ed7)
(b 77
(k 0x252fd1546d0fdaf8a69551f554f120e92bf45a8ecfc13d3a78a2a9926aaaa06369c68a9e30b)
(k 0x6d3fa6c8f25c2c6520d679274fd8598e2c532979dc2a8e23c8feb54fc2864f1e4ee2d8fe368899ac6d11d534aa7ea92778d86b09e791144d25c851fc5b1946d3c6160593ba753293)))
(b 94
(b 91
(k 0x13505d63b29266bf0541d254f40eb4978a251513d0fe7e4c9568ab8c2071d3a9328a8ba1fb3f4e54b26525454ded3)
(k 0x4ea4c9723cb507f5785ca16e3144b535cde275054993269964144fe14404e534167e8f9bd72448d64b91a3a9ae5a8973f4e31e49d2652677))
(b 114
(k 0x20aa325d1526c415324b882a65163c98c132774ba929d9c693)
(b 99
(b 213
(k 0x58dd519555071eb3d38d5d4544fe3a20b0b4551f9a9a67188d1746d47cb534ce394d34829a6ba9121d5c65a93339)
(b 57
(k 0x116af0fc8923479264aea1eaba2a9fa3e0ea9d9c98c44a4c9f91e51a1e6f)
(b 44
(k 0x3a926358dc4f23c0dd1263063448fc4f5126f2d47aa9a83a4a27e6f9ea2a5a9e41e6ea92a9a9796a093b98ea1fa24b51bcb11766a9ea0e1323ccfd152d5c7ab)
(k 0x937e8de24cd33c96a190f2699fa8f9c65a904449263ca3e8a96a55))))
(k 0x1728f14c7f2646b04cbf4a137ac46306f5892e9fa2cb5)))))))
(b 168
(b 100
(b 192
(k 0x27e4dac56d1bc466669fa36a8cec495321f8c64986d4d8de44840cc2972250e4894b57)
(b 197
(k 0x4953b4c5034f41e50e40a4a24b654f46d9c9ea62a5c98a4a17192ab53137a32b12442971d5767a20648d754d5854b8c9ea629392323198b5d52e4ae3103ae91a9898aa5)
(k 0x31a6c44d3b55c994b9255892244843c951d4654af346c1c72533d619caa297a66989761c75155c912af393167b17)))
(b 130
(k 0x9150976890795b9322dcda4d9769727e4d976b1)
(b 94
(k 0xa4902a54f45d2353b2245691a459322eb8c9ca2a81a4a4fd394ee7a27a8c9733f46eba2955d144811bc1bc9b9fa37392be926d)
(b 166
(k 0xdab1204b70daa511ba49329ea8cbb13f3c5424ca7a27f2f47515575314d4a5469762333f4555d5451b494daad)
(k 0x8728ca51023190e498de5794aad13f9a9c69da668a8699e852d75795244d0ada8abb1d0db3d92a6279)))))
(b 196
(b 94
(b 98
(k 0x6f55d3b52c934fc4bf56b8b8c1bd154e546d3)
(b 77
(k 0x2750ed338d1f01eba947ae5a67e9198f95aab95f22c57632afa3a2ae96b935dc73f28cc0aae51aa69da6b0b)
(k 0xf59f984359267aa2a89a1d1b42cc3851c6c7e57840b4e7e8f84d53a56bf54b43a2cb5)))
(b 109
(b 77
(k 0x85a8c40d562850a46885d2c9928d3ab111a2b73f42d4b4ea92e309fce63281a92b090b4fd1f5264a6d)
(k 0x9faca9da26a4a3eab9842acf242a728fa4a11b194fd252bd3921cda8b052ec2b14ee0636a728f9c62aeb147ce34fe4a99))
(b 89
(k 0x1e436a3e2a9c69926d4934c891625592e4d51552d32cf2bc9fa7217289ab845cd54b5767624b1726cc78f837aba9ccfcf37187a91d254e4992249b31da69d)
(b 99
(k 0x3164a8b0da992bc234f24293244abaa32d446976cf18a1fa264955f44e7eab9265a84ee17351c6699fa8fcfcde9d)
(k 0x36c0caf0379b4999da7e069a5cd53946c496973f575621bcf34fd4b574c52d5c61bda69d)))))
(b 175
(b 184
(k 0x1e6874fc0b3354ea9aa5079ba8ba5599e368a51539caa2a5cd53b652a67995a9fa2e3ccb1314a54a53b571514ba9a528db490c66284e98e72a592245a2ad3)
(b 192
(b 100
(k 0x14d26870a6498de9ca7ea5ac41fb4c9106322c6fbaa166688a309322dabc9ac8148a62b4c14228dea990e4cad24b902a5)
(k 0xa5455515d491085ba8da1f9029f97606d9c9853f4bc64d31328291a3687e408569ad4a1e33343d3f4b93f699770304092e87588da6992252b74244b778976cf))
(b 180
(k 0x54d3f525292ec2967e69aa694a96a0c0c82a7e8aa72a8cc4529e69ca2e2068d285318293f4c5a6a8a74a9a7e4b858a2d0e2054948a96dd)
(k 0x9fa0b2f33d0b0a4dd6f2aaca48294a5091a489a7310a9cc5294e54d829394bd31295ba56c549d))))
(b 189
(b 184
(b 197
(k 0x3d54914a06f569b497aecec275fa31902a5b4d510d3c595aae8575725922cf552d3ae3)
(k 0xa9bf4f543d152bb4b116aea1e8ae1c990f34ed3a5580b34b4ea1cc528da6a4dd44555d52e76275c68788ad550f69a3f63037a75c68f9ba55a9351))
(b 176
(k 0x48d8c8734d5d544bb0d35cc0d19036a2d5e5197652b744ba0acf)
(b 180
(k 0xad264a510a5c94a51c64a5ac6948989be7eb08ea4ca442bf05294c79faa209982ae4ada5c0c246da799325283fcfcf38c905181afad2aacfd61546069d10e1234b4fd16a88d607e8b4d946dd)
(k 0x52b029d1394fd2f19545173d4d347c82a6a09948c15514fe622932934ca5818aea729fd2632f1))))
(b 98
(k 0x9cbc4a8a62127039f8919ca1f1d33c4d52281a8269a72aa869a45ba1233567c541ba48cc53933e2a8589ac0cd3584a3122dd8e95b2ac891b41799ccd54a8f96271a7431d3a43b4e4b4b)
(k 0xad5d49d4c4f1206569bb1547c232919f946a491940c91568a9a1dbb1d21666a7e6e85091cb92750e5b8a99b51f38d5b25))))))),
(b 151
(b 119
(b 97
(k 0x10c8124c890652192629a4410da2b51fcef12d2aa0a77a169caae9e87c9df3d2e877a449378a8412cee86a767e9264fd1625653434fd22cdab7)
(b 101
(b 195
(k 0x4894cfd06c8718c489a2670c91352b33a2c8a9fa30a06859ea5b)
(k 0xb310c914145b272959a27ca3685d8d0d22c09cb62f846d1623434ce36a0a3b8369231b4152b2cc4b434ae0da79264b31a27ea169123c874945b21d3c4de1a3b886258be458b693))
(b 102
(k 0x415228f11d718f240a1c6704795512828968b45d3252b37d573c8ce10d96aae8913749a5b054ad227726eaf830cb4638a88942c119590e8b)
(b 108
(b 85
(k 0x36bbd034b41ae2a45a7ef903b9ac8b3396a7ea3705)
(k 0x30b446d58c760870d77828a44b33e43722a999b52535a3c0bd1205144a56672d6763b84965b0d77831a5b150ed33c14f542cd68b0d605a4886e3b124f91acee348b62f9020ef1b414fd42cda93))
(b 98
(k 0x82a448d20e7c9b434cef4752142ce349830cece334e2a9c86b24d1d23d1582acd2d)
(k 0xd6370d3a88fe859c61e2412d4ea5921c415de95a360868f42e1a772360b23f23c871d46e8582bc6c7521d0b9b8fe6d))))))
(b 154
(b 167
(b 188
(k 0x9109123d024faac5ca6412c8b5593e16aab27c938da34af)
(b 98
(k 0x2db030469a53757ebabec55553e4d3)
(k 0x2e5229f0ab4b9264795e4f98cb5046aacc612f59bf48f4982fbf4b94f96b3f19235a1a8a95625972037b5a5e9327c4993eb978b7c0c67f23d561164f4f949135a4a87ab4dc8a93e612d5271b)))
(b 179
(b 160
(k 0x20c8f099ae9029485f8aa7a9f2bc5795659a528aa5a22d6a93)
(k 0x53e92699e32117369abaafa7725033ac6e6afa6f1527a24da678bf42453b559625996aa49e3034b40be9f9d864a7d3b589225a84fa449323458a665b07))
(k 0x1f29da1a5acfc1e33986a76aea6a838ae9862a81a5adf27a4f53b4be2a8ca7ea49a62a29cc95fa9682be772f2c458a5a469668717e0eef)))
(b 124
(b 112
(k 0x30a84b506d175be7a8961fb391b5073e6360759c97e0a9f09dc1cda2aef55a5337c9fa23690bc5034a50b22e0a0c303434f53e50542dc693)
(k 0x2067cc6c2f8ce3f8d70508fb7dfa499ea0b912d1b4f9847f82c84ef2d4283038d92577a4225f41829ea8b0b1779ea8da0a6f81b672df4148d4ac7916244c6d3f07))
(b 114
(b 167
(k 0xeab322cd92149755c6d2641acb95991d3c46d909a20daaf838498fd3f41cab2d5174311541d164693236a3a90c6c06345abb1555a6a8384fe1a933bcfd46c53344af37de2126fd4fc8f37e3b2f)
(b 160
(k 0xab21d3d2356355cd138d07494b53d42665e46916839a25596b1b)
(k 0x22aab21c3f5076f9165a843cbdde7ac7c930d12860683926928da1071b8ee8a9328d1b5665a9b2e322a78a067eaae12536c1d036f9ea0db07265de97)))
(k 0xd3788dc8f4d5154b44ee7a779e296ae6af96a40d494c60a7aa2c7ea0682a64b4a1a8aa16789fa7a93740d1d5260ab31be1b5152bc512665a5a9618289ea749e9be4993a9f285c707)))))
(b 155
(b 154
(k 0x9ec6d3b4154f21cff09eb4e369f9324392e5aa0a2533d45525524894151940c344b4874c90a293070694c91a234992048551cf44f6b646967158d88530436a64a308f28cd2ab1569aa5a8d2ce52b1)
(b 175
(b 156
(k 0x96b3d2924c85544292a14ad514f59e42bfc1390ad52cc102a17f8a182a168f8abc75eac9)
(k 0x24a973fd2d23a7fa5a69896b3e4a811b40b52fa4af51ed9213d3da850e67a52b127a92aae978851b56e14942942ff085a8a7b2f4a4894650e24ca73d4cf13d44a845aa5d7ed1))
(b 163
(b 131
(k 0x496d73f889fe9113d5396e7f94236a1ccf41c4b82da9c930ee9719cf520d223699ebf)
(b 146
(k 0x4e5454d5114644be62c92748886aa4cb34bca1488b36493a2456f274c956cb134e373d0499e5661673d25d2221d3a126b36496e7a94325)
(k 0x21d42889eab341c693fc5f0bf29d225989e8f8873551b3fc47c92b092ea9a0b2f3b962f1)))
(b 178
(k 0x8759ac51f0b33261683a4a8893ae333cb7344a9a1a83a72f14a47888125ca13c61a83a0a1678ea8493324b33c5c688a52bf)
(k 0x4b65eb72652521d1125e11b55afd2f4a61a8f850b452b454a7264b14cc2659f1f7fb7507)))))
(b 143
(b 166
(b 179
(k 0x4fbb44c9568ea0e68ceca75144f556a291a4c93a1fe912349d4fc44b33c427af127d2259b4c5151d30993052568e81de4e5384f8ad26912dc691fe7aa2992e3)
(b 102
(k 0xb73ba9664d0d1f4153b34444d3b3452e8fa0aff)
(b 95
(k 0xda55c454e8393291156328aa468f2b72cc38cc283b24559e24f9664a47f4ee0aed)
(k 0x14613f40c45055397e1daf12365269264b35149f105444b952c995150748882a8a46a9d075b9052e5da64848a9cab454812649f4357e77))))
(b 154
(b 156
(k 0x54d0d10290926a8a0e86848d4e734952d1546c24cb7368f28389341d1b4891246a272d034cc53749842dacb952cc994a1a1fd4f245434de3705)
(k 0x9dc1d3705382acea7a57292ae8da0a949122ce44c6d294153f0d13d3f4ff49a0a8aa1a13da4bf52d43652c3))
(b 163
(b 146
(k 0x5151941c9d09ca4d660a1789273949d224e86d2ced6ade93a9e911fe373d4d446cf212e6d2cd2246d3a5bc9446d7e4e92624a935992ec9)
(b 156
(k 0xd527297a3e94a36911e48dacc205465090e449264bb2519)
(k 0x1ff1d494bf05ca06229d9394bc3fcba872863e49a0a9f12e36a7a8fa224e82466f3d4a5fec323e7f9a63692e34aa29488dad6afa5e9fcf51f5452588a0ad1)))
(k 0x25e93488aba4ca1649a25fbc42531d6a96e64850afd2f4e5e31946d253742849d9e90a8693364a4a1a2a130c9346d1508ac1d229b97e9f6ea52ff))))
(b 163
(b 131
(b 119
(k 0x46c9f304ab494b73fc3fd3e71a0a699e446c8769906498863d89ece51b495c60ef4f82a441d4ee4c871a454297)
(b 89
(k 0x7ace49ea4249aa267a8a9c9217ac45270a7972a7489f2429631b0915393e3d9a6509627c92eff)
(k 0x718a23aa4aa726444532292b92152b4f4338b649972d353c6c46d324694246c99284691d43c60a8524d4eb7)))
(b 179
(k 0xed4d50547464be5250779ea0b031da15b9aa7a9f1ee22368ed7c876a7e0ad91124690e5093a4c8d2b1046a4e7ae3)
(k 0x43c86960eda49232940d1f7f9c69f0f6258ff38cb13b50e64c9c3b52f4f926259325b9ab05)))
(k 0x1ec89a229c9aa13f5b4edda5f52c246227f9aa0a69f6484bc349f24c7b52d3b76d5c6c9164993ec597227c7b24e772f192132b143427a7c933fdda718c93b54b4de071b)))))⟩⟩,
⟨⟨(b 159
(b 167
(b 160
(k 0x4e52d07f639361e32d40d2754c8c2c755a289ca8499679aa9698f1505ad9e1a5398e47916a58fe29e5729)
(k 0x2cb2127674ca4d96e93b372cccf16353cc78aa6e9a9154a5455853796bb43fe52aa8992a50b9aa924ae8a152cf5162a2aaa28e69bdcc1a61a94b749da4654d865b03))
(b 185
(b 160
(b 107
(k 0x31e7a6ac4d293fc21d8e738ef0d2250306150850d4c6134cfa2ab534490b15)
(b 89
(k 0xbdba54d40c3593612d8e569ff134ed4b04f726c72b5d2b3a8aae9cf0d072d8ecebd850b1c9b28d4b5cea60d73b394c752ebb15)
(k 0x7d969aaa12ac891bc15669358e68f0e59698e819fe7e874b1d7b574e786a7c1fd32598ea4487d1ac8f1dc7535542bf)))
(b 132
(b 151
(k 0x871a24f9ca2850e3798e1238b54c55213f50d)
(k 0x464464fe7e9ba0ff1544ea60fe71c9468a170327ec2a11bc1034650e3491e53689464f8de869362a6610618c93a771bd52ad0ad8596a8a93e184b52ce328986ea0659c2d192451554b1d45))
(b 164
k0
(b 146
(k 0xa9c94fd275433654f555615244b5a263949585299e90b1309a488fa4ec0c26c9f29cfa27a7d14da9abab8cb54260839542871bc775348f26d3b19)
(k 0x9ea44af554b3739b267a2715484fd42c4d61627aa155ced44d735762a1538cc5513584ed3765aa4a2503)))))
(b 131
(b 146
(k 0xaec94d942cfd27424b2da790a0ad85ba54954e7b132a69e93a1431339d2596a8b0348429de2216f14f5214e42049a5fcb5426082855a34874509fb4d3053b19)
(b 132
(k 0x11573a3ca921c8b2649b27c9d1fd132148993d4655327d371de16739fa86843b9c7f8aa42a122685a2a09174c65033fd150a185a2a87264c2ad)
(k 0x8c9da0e5b1b0ee7365133b4b59dc540c319508db0b3f5033a5493fc156dd92a0642d25524614648954d0d4851536537509da44c114fe1395e40889a54de4653e5f21d375688ce1ced40dcf2d)))
(b 119
(b 176
(b 160
(k 0x152e72b4810ee3095ab1aae9933c1853eb186344ca7b78ee132890be7d2a481ab8b1b94cf2242a95a6b44d0ea1)
(k 0x89cf57353d2525b03096a7653dbd29508e334d5a2a59f190c6549324384da1ca927ec696835a847f2ceaee7))
(k 0x3e65aa158d4b515234944f65a7c856cb63267ba471c842a2dd4ad3733d6389a9690a1a94bfc44850b751936672568dd44d035a98a374ab2cd253fcf14a46d366970b))
(b 113
(b 175
(k 0x2b47c8e996a165f22c72872a7ae354d427f9d29ba1a25b931fc1fc5fc5aa48f6399f57)
(k 0x7cc550d4ecdd0d69dc6422ad338e069b872c2c816c4a9ced7734cab3a632679da10eaec550d3a5f34b02b4d69d9cb1949529858ad224d30615091255be50333e2b63))
(b 107
(b 209
(b 176
(k 0x50cf435a7ae32accf1dc0de6b3165676a327393e89232739f267a265f34c9ea8a94aa6464d93b4f96399e7f)
(k 0xe99ca1b193fd2d40c27aa7448c78c8d62fa9e81c2c94939509fe0e317c96139133906992e726f6399f13))
(k 0xe3435294b4ff40ca70d3928a9cb63281a86a7a570b073d4e4a9589dd4e327699e156a9a9d3b1fd4f575f315))
(k 0x7fc3492a3295b16b194ea795a232813e58e0ab9db94c773c54fd27681a32559fb0b)))))))
(b 151
(b 167
(b 99
(k 0x49cb45fa9267a66525664ec845f9523ba7eb1c545fc9c0ea8f3f4671e57f1d)
(k 0x11eab2a4772ccaf24c2ad524b97a47a7f0d49c1ed1e13b1d4352754b54a59274c4dd3e44324c1d676968616885e3faac3a8f64ca56b347952bf))
(b 171
(b 143
(k 0x45459a76f155cab275454953d2772d49c5f9524990e93a5a5593a1327752c852054924d5a25aa12b49d2ad1ef9)
(k 0xf1047cec3b91e5e936932a67e27ef13e4e52a6971512576a2a2ba8715d98a96a491e38a5ad57ca0727))
(b 163
(k 0x27e9b48e0e153332741bd5a5faef3f52e32e3474059afd3707719aa76c845689ed55aaba9be5255d2cc9d37e3a9aa4272a0727)
(b 182
k0
(b 168
(k 0xdf1dc934cc9b38cd1)
(k 0x296a927c9326c26dda63b46142bf2b6961cab7acd2d26cab47c9c634ac24d367189d8d6ad00ab1d71afd42d1274ab48c0f67d71b1ced2a415b8b8a89fb4da2599529198e9b93a5703))))))
(b 163
(b 143
(b 105
(k 0xa194be4ff1324a912ed24d192cc9d2229ea32912147fa42aba7e2898a27a9146414cde3b9029d718939fc8113a6f4fc7d29693132408fea298df2ad)
(b 117
(k 0xd6b3498f64fb54a310b4285911559498ee38942912740d711428ee4f4ff508218db11264b32852687053438f689946888309ee760e34892cf92853b3f87112c870dd3b1fc4713d26ad)
(k 0x1f277284cf4dc9f2b4899f210f292b5379d97c284c63d8d6378ee3f842c44a32850ee5)))
(b 134
k0
(b 131
(b 105
(k 0x3eb3c971a4a118c93464ff078d160aed274819c6949fe499d24159e50a3226f3528616912141be169f8c63e926489fe93a229088ca144467a74a3285a75c6ad)
(k 0x1ff11224d317e3590e10e4f2fd2612ea13fced2b64e7701ad268733caf889564f94210e9d44c07a9d258661d8f6429427f043a75c66b0e33789e3d8ca35a4d5abd))
(k 0x63a224da7c2be225993e519c650894bfe4e873b4558d242d275099ebf))))
(b 166
k0
(b 147
(b 164
(k 0x24b4f4f52b14f37cdc12a874b8c647aaa6f827ac543ad4df7c9a62743752ed13b5571baabad66e3d84e95e93a1c7b06b998f6578feb51bc9928d8f13)
(k 0x93c544a57e8a94267a9611ebf4a5be10e9b89a4663be52138d0b))
(b 167
(k 0x4e97ad531ccf1373fd225191e94b7416f49dfdaa94be4184932a54e869293e54b585434dcee0d294a9ca94549f2cd8eed)
(b 171
(b 160
(k 0x7fce54b24d154b428672b68a196a2a9e956cf49c315e257966969560f150956612649356d140faa1568d249a4a43a227694f524a14adff29)
(k 0xcf8883bcdcc7284ad6ea52ff0c7ae9fe55a7a24a63d7622ed))
(b 160
(k 0x12924c18daa5692617ea9b0a9c05595a857e439263d85be7f2b4b51549d5a8f25a7f9ba938b7a4ed504eddc8f9ca4e871be928aa56c7)
(k 0xb316f29dc69697a769496792d63c1d111ba568f69b85bcf6ab27493264a32a4a16788f1399ea7493374992a5152858eff))))))))),
(b 113
(b 91
(b 90
(k 0x1baaf274f12cc6513d4ea4a78a5a591f22ea7a5596715)
(b 62
(k 0x1fc234c2559d67c8ff1516408a09398d23babc75)
(k 0xbcac2a4a731d534f111a4e95678d0459abd0706998a86a7a2ebca3e81c544edf68b95e8fbe4174ca24c9ec2c811a4f55148d4b4b23a8b357956157314953d3762aeb)))
(b 112
(k 0x1cc832240edc279a6e8b8797c870bc51210b4e964f54548d2add693)
(b 147
(k 0x385264ea24d90936c9b64ea6e7d9a30507949902799f6f9)
(b 161
(k 0x252f91f32d2251f4d4475469e9b2475294d53d4e9644c63a969b20e7052253b4108382a3e1fdd67ca764488d51c54475b27093aaf)
(b 168
(k 0x20af14b53d3e49d1b6891262d23088ad954946409122051f3e5052253b5711a969123753d8fc54328a2af)
(k 0x4e96ca320c17e3e79a0a2c9b67089d7594ca91526e91d3d4f93c5b29a87a9e5354e9c245))))))
(b 161
(b 176
(b 181
(k 0x565414c53b1699da829acf4ab1b28c90654946bc92b5c4a39e99f4d)
(b 145
(k 0xa68d20c8f16c6b1cc5707f47aa427737969568ea9a9aaee97912a3)
(b 136
(k 0x2b30512b97a7a5a65aa083faa5d69b8ab4dd679d8dc2aeb29e9e454946448ff35)
(k 0x10651a86989547f4d427d8230a6a7792d27cd64495e1deb3a6fad478fe8b08d828da6e8b3cb4c10da573e546759126996679))))
(b 155
(k 0x28d1b2d174e309d719a6812a51f)
(b 120
(k 0x8b344409164ca74d323c573d4369a6359ea9f2763682ccb5354660a7aa8caf)
(b 92
(k 0xf2a31fc0dcd6a9344275473515696a6a8e8f5595355155d4b65642cc4d31167a9423f956689061d6f533d1f385524096625b4b3cd054d4d3081415c6b4c7d3a14b71a74813d5474d)
(k 0x15d4d6569d1a21eb355753a1b2a95590a0ba7a8a2a92bcd1204114f2599ba9595e40a769a7f1b4d3)))))
(b 153
(b 112
(k 0x9f36c27ec285c14f90db4fbd429afd2c90b468aa6c9ea169829eb1d495b69309f6f90e459b227a7922c553652715)
(b 91
(b 176
(k 0x2df31565133d44feb2f947d2542cdd2173d)
(k 0x3e5395150b2b2558fe9fa1638a63252632d09da591a24c9f44db71d13aac9567e95e274dd859a67c93521ca92acaf89d345493e23a8a27e56a09a66884fb6d3f11c85d05451eb2b08d4eb4d273d))
(k 0x228a69d2e4ab1b2829725084f414731fcdd3853a9312d4688a4e8e298aa40b246ce55211a9f1fda24390610b9aa746d34d268284f926e1494dd4f62a99)))
(b 145
(b 101
(k 0x1054e9ac5b3d49322c535ca4c967154c445566d3105369ca5349d839fa7a932c10a5c151639b6cf104594705a59667ca3e4750d4650b72a2e3e53f55cdf40d150f99ca32a49b60e8d)
(b 95
(b 141
(k 0x41c2874b279077e87f05)
(b 92
(k 0xd566969170541d492c245a0e72be40ddf245a0ee308130b4c42cc24586e6d0a6599fa369ca699173f)
(k 0x13f2e54b37ca310529d5c0b4f2598fc55cae6e9059fa268191c34d3a4ca5a711132cd073960a035f20b32ed35c67f)))
(b 107
(k 0x22c731ac4587e713f452d5635a0e4bd3f7e9fc1f261395b24c86b264831fcb26993f0fc2745a3410644c1dfadb)
(k 0x274204c14e91a8306d4084ddca89c54851651a69a8c4693a418d6509565988d1acab0eea31b5325c95e30507154b92347f40b7c8b))))
(b 177
(b 91
(b 132
(k 0x4f53f4e9c4b32a48706197a34103034f9eaa2a0ac10a33c9314f5254fdfaef)
(k 0x6d4b427f058e9e27ca5a1273f3bd0b5067a591b660abc16f9ebbdc6969f32b25a83a167aa062b331829e25dd712e5454f56923df315))
(b 112
(k 0x871ac9f35c11a9d828ba43a2a6c95e8309ec54aa4e8455c67c93d1a7e9b6164fd1fa55b8cfe93)
(b 168
(k 0x46a8c1c649a8c899e9827cd9c455734313d44a0afd0a4a355251b6438ec29a86d9ca16b4a061f3695752d4e67a9d)
(k 0x2073d4c4f53c5154b4f909f9fd528ab6434dde78a2a71a168189f24cb91fc55204a31315c947157c84a582f94560a99))))
(b 193
(b 89
(k 0x17438d1f9f8a13e489144b3a69fc6d34c1b4e616516699a28d26a9d9cb15)
(b 65
(k 0x899330f394b3166358e641a34a309d829a69e9ca83b05150e56884ed3f151dc7f5c9ae2bd064688ac14829328d395471f0f11b526db)
(k 0x83046c3c8f4e95e3f8274ff0f3bb44b911ca30e587a5e4c9666d82acd360bccd9375154fce3224db23a4ca7a766b8ee1ac7741d8259a2a6d93b09dc563e86ae49336c22d82879b66b35c8e9f)))
(b 201
(b 141
(k 0x1bb074ec3d552398ce26af542d0752ce543c7c24c7337c5319c0fefd599b2898ce831b4af05)
(b 181
(k 0x59bf50f41c812ac4a60a68a2683a350b29633a1e29972479163b83e5167f44cf12e50e6fcfc0a37cc14d12bb04459ea85966ef)
(k 0x1a6ef304473e48d0d377d3c15257469a6a7ab634d67524a922dde608dc7c8e277956609a6670ab719fa9a87eacd1341e926e9ca7f)))
(b 209
(b 73
(k 0x1a3132a4ef4bce5081839ea7295226a9968c3d1529e43906899de1154151a5727d466b8fe072c16d28d114994f4d135c713bd531f)
(b 89
(k 0x4ec1c4d6ce469b2274d94c4fe729b70f02b3bed697a1a6dbcc0ae965c952728a66f9a31f)
(k 0x1663fa4cdf0dc1272f1b82053b073f93268a9e72c3ca31065c9461b677acc9928d26f313a5c9be519df1f)))
(b 167
k0
(b 217
(k 0x2965786a4d0b3e4d113a2b9a6359f26b9665c8e34e4f5205df0f4541ca734fa1a6bc7c3e67e969a6524e334dde9887cc4d3111d86a76ef79a2a0e645a34859eaef41cd129a6e9a69ac563e87)
(k 0x9ccfcd336c4560e7ea8a7c9e2699073f66a20f1543d0b72c7d5d)))))))))))⟩,
⟨(b 204
(b 161
(b 104
(k 0x2e8da359422ca3c7912952519364d68d1493692147529454e285a327f07f8ea2a2c8f20feb1364731dd1a89)
(b 176
(k 0x871b42b5f23699e5ba348b0da2aaf2269a64591a7142c25d1a478ee51846b845a398bccf52133cdd464aa45a249ba320db191c9b22ea7abc85a8b53d1145da889e9b4eb2c6424f61679)
(b 113
(k 0x711042d2ac5093e4d9e422d56891b23c8e28d)
(k 0xda4696f191c51d07edde42aea1e8984f4e29b2de3a9a871a849722d5d8c9f25d4a50b03ca7c3c8be9b91e2b92e754d84d9e4891c4fe858a2c65694a46cc850b1c51b05))))
(b 173
(b 97
(k 0xb128477144468c63b8a2890f12ed12309fa6c9d4a5139188c21c892528a25b9b48a8ba829fa52a1671)
(b 153
(k 0x27ef942d4b46cad)
(b 113
(k 0x1145942c414b23b8ff431128b4a5673c4d9)
(k 0x6cc1cb3be50b11a55942458da4f845a34ef42d2611a791845129471224413f8a5569dc9caae6c86142d0746c5d394779263fbf51558849bf5a605a36a6c8d455f287))))
(b 165
(b 182
(k 0x22a790e14491a3087f7ea562f09b9fa766c9fa9596c5d9b23b8ba469c44daaa638c7569b242dfa87)
(b 176
(k 0x552dca50e48d10459055468ee6ca24bc9ca5291a71097508e275912699c677984b186d38c873aca534c892367e494d3a888d1b61679)
(k 0x1070a512e4db8e7e5a83b92f3f2ee0b194cc2964a94a6e75a0b0b)))
(b 167
(k 0x7712646a36b522c2eeaa90a161c62a8dbac7f0798e9121152acfd165da165192e0eb1b2ed0b475362871b1646122436c2cbb3f921455292ed0b4691d1d44dc6c9caed0b38b852f)
(b 163
(k 0x9fa3b213ac24d3614a8d24c1b52652a6dc243c6c9f94a3891b0b464ef)
(k 0x3aef689a571508dac4f22374955d127c89fa24df0933c8ea508d65193e3b9164684fa94e31b70c1c4996a308e28391a789df0b))))))
(b 184
(b 132
(k 0xa524c9b87a428d9c73f10fcda8a8daba7191627a06544991e48780a72ef1173c9de7584c984771e60315)
(b 108
(k 0x8bbbd0136cf93acf510f45a1a81a02909de85ad40ee614c80b4c6f92c4eb3c818d45213d50b3ad1315)
(b 180
(k 0xeb22e8d8b285ad45aa2e75a0646e173f07983a06db13f5896aa3912ef)
(k 0x30b1b404499370f484e30714b9263b90eef099528f230c5436cef50a2a404f541ce21755b46cdb15d4e62eef1014cc54db3d))))
(b 194
(b 145
(k 0x9ec2c26e569ea36aea2f07404f911b9fbc4b50f5899fa7c93f1649926d1782c744148b4c9c67c882aecf1448ee52c54585125b9f220a92248c2b79054ecfd8b85dc1441294e28d)
(b 177
(k 0x6cc14f1184ad404711169da36b510795a1a22e0a56a76db082db55567a7b1523a1124cbc6aa2353d5155f2651955516292f1475194f4e3295fa21c971dc46a944f4e26d38d5aef)
(b 165
(k 0x4f6ae9d94a828235fb0f7caab3f38cd32d48c97646a0e9e9a67196b15)
(b 173
(k 0x1073e48e8a5264fe388931c51a6996722cad779dc36856bbd626c9fa8a9a6235157ca1c469167c94ab511a898fe136f144d0724d0d3f67e24c771b4711fe2a0ba95632f11b5134a4d34552b3f5de97)
(k 0x162abc1c45be40eb435aa8f05)))))
(b 179
(b 104
(k 0x47ab479384479323b828eb61b9b28a8ee79469ac0e68d5b82a2598b89e8d3ac573bc2d34cf2931463991a1cc793845b3663a892ba36889788ba4c84f8e8e28c96a7f)
(b 114
(k 0x4dbe4eb1b44760adb1031b5c27d9d6398ee43a341e5f26c9c675c54ef)
(b 64
(k 0x4a521515070b1484e34996a7d9ea699d73d0d349a0ab48a0c153d3acd3ba9ea3ac26e7695a87053bcd3b0c742837d81b3a6c9babca3aa283c9c7170a8d0512fb4367a75a3315)
(k 0x44b6c9b3d4b50b5559e43c632819297ca3441c7f498f236e0a2e9ea27a797783caad6a1e4591b50526483a251a03ca4e7b033c519364f51057acd4365123c8da56a7671c1c828ed8515))))
(b 189
(b 104
(k 0x1df49454f9464931495460e90a5281a2a8d03fbee2a94a3281b4c45d1a2b8fe5692e709fa2247f2649777936f103fc3cee7092e20e7725ce140cc61dd326f82c9e4779fc57225151cdf71d)
(b 114
(k 0x4692c9308b49be54b3d490b8c3c51d3b8ae3a9f70505598cf2829327185590c7922cda8985d2346d4b9b315)
(b 214
(k 0x2bb192ebec25d26aec3d4b07183a26f521e8ba528ec1425e6a2a9c669a529e887a5e3aef)
(k 0x40d214656920adb0f28c912ef10f7ca0a8d082c1d213d5e2a288bc154b3d63a265052347134c6d38caaaf28ca7a1f661404dd31a2438e7a699e62a129829ea77bc48b9f67ac751938eea55))))
(b 104
(k 0x20e8f24c7f4640db0743d51364591c6ba41e422322c8e35d8aa35291157da02819ded342c9a90b8c86d2264294a2a50932f11c27596a2d4eb85a426f8aac5ce14de2a778931fd373ac972d61f1d)
(b 114
(k 0x2426d2326fa1e77d74e342d4b046cfdf2859c677a4c264db3f8789b5367792e42d3546422c7f2cc752146c1449932509c613243aacda1748d1b52f15)
(b 64
(k 0x4f60f171339e9e31913d5a9e283c845149fa525d881cfd614cdd521829df1d099c0d058ba6e869de4153b34ce38093b13b5da7a83aca8f34df715)
(k 0x1298296b17135468f31908d9a9e321049d6e2e7796a2bb0f38caebec3f88246c14b542e336147515))))))))),
(b 155
(b 89
(b 164
(k 0xabac481345424895e4ec4c0db3d7e86d6493a6ea9cb9881c6ccf408de9918729abe8b)
(b 166
(k 0x14b18e5093ab0cbcb31bb2512f96c6c2363a5991d4ea271114ea5942408a749c8163a36c9)
(b 163
(k 0xb3c749946d114ecb160c2e9a278c4c3c63639e4a8e9aa88acc324ad588da719a229d47346227387a9e2a739cb18dcf44d5c673829b9d1b4082368a972f)
(k 0x9fcf56278c4d3546d1504798ee752d139fa5e729a288911324d16ec2c1be324ca36649ca4589fa3af53c4e94b52989873d5d275982b6aedd59cc749e4b0d))))
(b 105
(b 109
(k 0x52c99819a24b12b4f49d495193749681063a060663078a44852f828e57033689ac0c5ae7e97bf5c66f)
(k 0x9fbf4c742c5265250bfc12dfa368fd49d150ccee45c6c0ee8d1d46d81895c0d198d9a2379ea24ad142adc78b542970328c633b84bcdf036390a82942459eac9))
(b 97
(k 0x96b73548b3241b98f130c986b944084cc0c8531ce71b4cf5b9fe6a99268cbc978f60c68131d273444b1ed2f0c6259dd32ad)
(b 81
(b 109
(k 0x6bcf48d28e1a81aee939fa6f1ec1ec961470d40cde7aa2a57acca5a1a3f503434dd1ee4e979ce257033fece99)
(b 189
(k 0xa29fe6f61d1b5bc7b07b4c8de5198e86916b739c1bd3a518f650b24d5)
(k 0x4f42de8f4335445567489fe6a825992fd355272dd15599171b3941678dc0d326a99222b0352cf51bd4d4e525444d5599cb57)))
(b 91
k0
(b 185
(k 0xe307b4cc6c1629d214913791ead394d111b4896e648da2271b589a211a40c0c0e28d1bc9d5990240c6f28d32b13455a57)
(k 0x46cf134440d42598da4890ab72c42c62659b54e709fc4dea27af58d906429cec9)))))))
(b 143
(b 89
(b 147
(k 0x12792a1a4fbf41b56e409a24fbe4c9)
(b 175
(k 0x174484917893a92a3631e067ca052745413b1b2873a3e512142fd2765ed1)
(b 163
(k 0xe75988539d3e508a62c8ee5d264909c62cc272e45b4f8ef390b9569ce4d9e23b9bc4ce7a3fa4aa88ae7fa3639d3746d7790a040a13f94ea641abe8689b90e5ed1092c85072cdc68da0727)
(k 0xf922aa593b8da4a3789d495a3070abb9de2929fe24b074e4ff9d9254f5212ce4f0d))))
(b 81
(k 0x2ae37b1cfd09cd1dfa04b37bf6ee8195ce5097cddfa639ca7f09f309228289795a12f56a75226abf4f13e4b73fd052acde819cab943446cad3249d7e892be4ad86882a660727)
(b 97
(k 0x88bf4ff031c355a82a22a19aa990da8aa4e4f9a27fc1c31ca6568c686c4c3e5c66893ee5)
(b 185
(k 0x46dcaf91bc46e27031071a4994f44d8d9926387f13d2cdfa8395c8156942e30854d8f64ca2223c7f1ed5ad1)
(b 65
(b 193
(k 0xad4e8c28d936fd06d4d95a819fe993450504fc951b7ea1ab30325370d40d0282a3641c4ce5)
(k 0xe706350aa673b2494aa6d5444245ce3d8991ee0a39a068a90320d211cca33950220ab3354e54f9a31b08d3984e49d9ea964cbf50d3791e8989cbf49940d02ad))
(k 0x1327f26c146fd568ad4d9ce6f064bf572318b616d369f))))))
(b 151
(b 89
(b 179
(k 0xa5d5e7b0d51d3b454f9395771a236815e7a5d9b99e57a9613d46cee2aa3c1cb3932a693da3a961367f97a0efd)
(k 0x29a9c9c64352555dea25902c913764a4a47a9697977325434be0e17792c2dfb332b405d2746dbbc1cad3f64a8a83a943073f4995b922d1))
(b 167
(k 0x83d1d229095d2f097a1a5e3b93259936459a2b701bd72579b8fe97aaec9)
(k 0x10d4ec4560e7aa16aba44f95de3621b5746d2f5dc7a87e95e1697a424594d46cf583cdcf96492e9f1fa09d2b9122192f3711a23ade0e489f2d1)))
(b 147
(b 179
(k 0x27acf03dc95628a99e444b11ec8b38c7749c9f9ebd50d07b4d85360e68a6d4755cae4f86e3b94e2cc9e9fd254b49d29cc90b147a2a63c4c534fedbabe3da7a9698e64c9d0ef9)
(b 131
(k 0x89bd53693c94a74dc122cf3e5ea4ba1693c452f)
(b 101
(k 0x7a974859367a8e627ef90a799b0eaba96f520f2743c452f0a5cf48d4cc1373d4689b272adfad5)
(k 0x32507445432450b088b1e2a13737a729db8cb144dfa0b94d99246ac4e3274a77a8d93f4770c75b99288b8c509ea8887ea859267ac64e87))))
(b 163
(b 131
(b 89
(b 164
(k 0x5342a367ca9c9d25d3d5cd0708529a4283a7aa1)
(k 0x8ea9d2144c4f6168ea9699a432f34c0bb1d5b8da1653a939a72511a7aa420b32142d3a3d4ad245a71129ab3a269785f1cc5b4281b522a74852f2e525699631b))
(k 0x14307029c6cae0962fdac8354c214b6258234ae139a48541c6d4e910a116c8517c258b66f53adc1d26f2352744cae4c8614ba5e0972714c1c68d4e90a52d0b3d54554d2f489fe6f25d4ead))
(b 109
k0
(b 179
(k 0x1e27f3548d3fcc90993b95e939ec214ee49c2cd03959dd37495922f85394c7b15929a7a4e93283827b39dd229f)
(k 0x14e850dc428488bf7f355213ba5e67d2c25253494e63d96f271371edaa5b8de5393e206a749dfe27e5f05))))
(k 0xd94bd4d12e31c7b2dd9e4293a7ca4e39bfc49d2f50aae9b94e42853dad2f63b245bd4263a4e3ba6ed5053264b11ccae166a1264913d93e20e91264ee073a598cb931d4f1b))))))⟩⟩⟩,
⟨⟨⟨(b 163
(b 121
(k 0x1dca114b258be3790ead27c930ee48aa6509267f90a0959c92c632054b09537a4ca314d5aa75bc2df1949542579fee509e9ff29bda420ab94d2ce3484a18ca0616f42943251429495b3d36616f7)
(b 81
(b 217
(k 0x4451b4e51d4144e5be90840d6c6d8da468ea0a67bc5251197c91142cc917319489295149392952e3055dbe168c95b779d29092682b64379027189b8da6649a0b03)
(b 209
(k 0x4f51d3a5211ee8da4690a3af149533088cf522a4a42122458c9f22bb115be4ae317e679365c9265490ea792f0d306b09ee7fa3703)
(b 225
(k 0x56c355b364970f18d9b2869b43fe1a85a9682a36999b29112eb7c943bd5a8d8ce8292f0333c7f)
(k 0x908da4f9b35b38c2228ce4dc69127eb0a367bc0ca933c9481ea44f91b4c971a9e78a06125869c4ef40d2e8299f87))))
(b 105
(b 101
(k 0x19c0dce633a069321c65eb648afeb38ce92a14cf)
(k 0x71ab43dcde10aef37ce62592e359272933c3bcda718e2819b249c6c366b22b5de818ec1b5c64a9b28d99e49a061dccc245c62450320542a99261228ca0692b8cf1569b263))
(b 97
(k 0x1b21d92a81a0ad739450ccc5b855a4c234a171adead2bdae9998c4994217a8524cab6ba0682a7c7492542e8a7f8256aeff1b4e3b7a070d)
(k 0x8dc65031034f89540c635695ed74cce51225195e4289318cdf56972548ff67a070d15a819e20da9b999b20bf40a84af304bd2e442d214fd4b6b9bead86860aae852e45d0915fa84cf2b53e87)))))
(b 159
(b 166
(b 179
(k 0x1414fd4b415490f1a58ce4fa9d1921c5667a94aa2a4a8b674b47f9027694e78a1a3fd3d3b4a72b4524c239d9ceeb5)
(b 109
(k 0x25b0b2ce59c6752d5b2e50d859de6f2044fe16519225091a77ad456d6a8c9875a55f52e56123959376f3becf15)
(k 0x12d12b8aa4aab3c4c90959be164b50d82a932907782a2a4380aa9bb39dc9f21ca35f845522bf5383bc54ff29d6a4b4e342d1511595bfd86a110d82a4a02de5677559436d3fe2acf)))
(b 178
(b 176
(b 130
(k 0x236674ad1c2356e509b2772d50d028a4489558bac3)
(b 109
(b 121
(k 0x26ca75358c1f53d5497316a379035b4acd76f)
(k 0x51cb52542556a8da8ea59fd871026c9564aa1a4fa8c51ea613d2d52a79214a7079558fa81b7c94318ce3f8f6378d643a1a4f8b399d8752c7b2d4ee91))
(k 0xa5a9a7d4f4f105361833b0c1dd22518fe2456a5383eafca94ad8755b7a845592260c6c29a773c9e25351a2db2559c8d4b4f12ad4258c4947b4f65d675b6bb29)))
(k 0x1bd2a9e946429224fab51b12a8d992c094242bc42b66f244b552d5ac3024476b55682d6b75d9498652cef67851ddd2129f4933e370d))
(b 160
(b 176
(b 130
(k 0x2ad325b9dc852d487284810f13fd42c3)
(b 102
(k 0xad1246ca8c6159c21d3e5a830cb5672d4ee409fc428fe067428c2a91fd0d3946b3e9364790227ae543a5ac3)
(k 0x56c2ad1b369025b91a5489b2ac8d3fa4a770c1b891a61a1446d46438ee46ece53a4a1572b6196aad)))
(k 0xc34e51b4a4ff06d96a4a519fe293578da0a14656a056a6785cdfe96ca5870d))
(b 164
k0
(b 154
(k 0x5de7a90ca4c34942e53e5595a519523649f4394727d4e152cf1fd5b5cd252b447a4a3f97347030aa51b5595e5c9e3673b96a2bcab04cd0d3d55b3c4d152a5ab58715)
(k 0xc330a28aad1a4c34a6da0de61dbe7b0b5340abb6d9c7d534ee5486d244cf534a9538911f4ad0cfc4a9a56aac1ac633ea85871528a85a969499e50855ab47933c56656a12e62b25))))))
(b 155
(b 166
(b 81
(k 0xcf52cad4551b252569ba9aad44babe4356f45519c3a9619ca15a95b43033c6d4e4b9425c97e5b952122ab2a4b755d1ea583b56cac2376f53915c396e56abe37a0a091a2a9d6b67)
(k 0x5853f34d2b4f4dd19ba394e5ac6cb70815f9562568f14c6d2d56e43b3c2048759d7e6494b454815396f324408c6bf4a4ff2ad2e3fd6aa1050d256a35ace318254c66f0afdbcc68152c735390ead))
(b 171
(b 178
(k 0x4565251a36678de23a961475d1de9f570919480d67d4a91b5b2455a67916b52ae428ee56a9e2ae8f61d152d59e97)
(k 0x15d5ca7a6484ab3cad6ec943ba8e4386751957569521572946ccf5a894c946d214a333cb52b52eed))
(k 0x17e4aa629295a41cb529ddb150ad4a91699853a85c62142fd42e3324b54cd1b0ad3fbc61694a23191da3b42df2b53ab54783877051a9e563bab51b23e16d9)))
(b 167
(k 0x2f43b4f1b3a1a770f9b39e2a710d76a56c306764895ca50d46c48ad5da0feab2a4a72d5f2236ab284bd2dc649225b88b50936972528dad606d7)
(b 166
k0
(b 171
(b 143
(k 0x27a7ca331b2b495142519265692b57057bb4f9494ce678ed4652568cf95dd5a77145769f23e6fe3e5292151924545a7a4a56a1c3e4a35f9da48a8a55915264811bc8756926c3)
(k 0x2bd154ba8a99a425a94f8dbb48d82852f491b6a2348a8c559e38d1552cb5928af61be495))
(k 0x7ca566ea628cc54e32d50b))))))),
(b 163
(b 111
(b 147
(k 0x11d3d5211926a9eb1141ced0874a9423b94e3f93239839a147924e39a1e66ff)
(k 0x2bb073fd4d3c58f5ad774ecab4a4b3a7a9da0f1d09ea0679364854e4b74453227ab71cd4e309aa24e8d984770318e74b8587316e3690873829eaa72049b6484f60e889e31b11b6ca53053bddad7))
(b 171
(b 147
(k 0x126a116e40a5ce330cab24a4a9fe619ea74a6c4bc5f38d2ab9)
(b 115
k0
(b 135
(k 0x2acb74bc9921caf3a49ea0e42d9281ab4ed)
(k 0x4f54b4bc8732412aa35695e4396e509265f0874c9da5faf417743ccd024aa169b1113267a3fd1d42ce95f8576073d7684f6172b3a65e0bfaea5c854ac5fb264a77))))
(b 121
(k 0x8592cbc4f5074452243b94d93b503)
(b 81
(k 0x29cdf2fc7d3fd213b50548c9291b41c7d6b97e729256497291b8cef11b5ea5e769fe94a0ea9a46f109127ca12bced26dae5fb6488a3624b0b2bb1b415116b86b979725fa4703)
(b 101
(k 0xec9b54d1d17c2162281a3a8d92992af4489da05e81b24ed29d56236ed1db254ecd55e8789f529133033b55ad7)
(k 0x17cad26c16dae398d6a72fc204ed2655a499b2578e31fc571bc7324cd925d7a4d8d938c95105819926ccd41cdaf0b539723b3942057a72ccc818fa769425782464ae336521474f1539ca63))))))
(b 155
(b 171
(b 154
(b 184
(k 0x25cab2b4e52c485162dd23c2b4dd4881dc7a8123d5623cab2b52f5d)
(k 0x10715d81cf5390aed2d2f5253f9e92e82aab294c46c89769cb12bd3b9ec642db4bc9afa8291e9d80f556a89dee203d3baacb12bc465a340ab6bb15))
(b 178
(b 96
(k 0xb53e9566aa4420dca458c222d073952e4390ab71165a9624194683b242bad71dd0730a964681ad46b51dc6321cfa27b0b52c5f37ab42b4d64782b5be491843f23c47aac5d3b946bf)
(b 184
(k 0x6ea05852ac6f1f48b0ad48956e9035afd425b95e5596353048cf67285a2a2b5654544d9688ab95577108f559122fd1555cc922d425782acbe47a04a113d3e956775c5235d)
(b 195
(k 0x8ea5b4346c2b5bb2f2c54b)
(k 0x2b44bdae2fd1e811641baa15f96a9e8468ed5a772c42857e5895e8b055d15b2b6b4e2975722d390814891e4b9172f3965a2ba4b95b93788ab3251b2d4246bb2f15a5894255ce67a69))))
(b 142
(k 0x10eaf1feb10494f28123ca350afc2fd063bab614b43a545f15d4b7467797962ad)
(k 0x7d2455ae9324a100f4e295568c94891e449428a95f5d2641ff2f5652541d2e11ebf26412b2d5f9164cadc979fe8ea4a69a4572069aec6d2f4967a46c55d424aafcb54152541d2f64c0c85))))
(b 166
(b 189
(b 81
(k 0x47aacbf2e4ad16a559154ad515ba4a2c71542d1b16f2b2ad05538ec0576f9aa1655a965a8ab2d51947a0a6b)
(k 0x18d02ad2d4ab1225f96e4388b5aa0a8f096358262166f205151d9155452522aa11a4c645a0aa7))
(k 0x828c6ab4748b2d44555d2063650a0aa72b42b676768ed4553b2d4505da53d763682ac456aae768a3d75072d423ebaa78da0ad7))
(b 167
(k 0x6cbb41473bac4a74bdda5fc54f1)
(b 170
(k 0x42ade6b91e45cbc97bc464ac5331324ab740a7bbab5472fe569d80ed7e0c35b1c46b2155aa71fcb928c8722cb523e5ed9)
(k 0x135375621dcdd5553d18ccf4965f15474f1077455c69e92a9999e1dc4c912b14bdda649e24ad53192b14744896264b5c8f4ec22aad494a153cbdb307)))))
(b 147
(k 0x132b13fe2a5ba665a956a3bb4814649507923c63509272bcb94a926488589ff3d11b83a8a9ea522c52b25c853762b7d2569ea0e2acdd25e2b512e2699fe5a8aea2a3d4f49755c95da96c34e938cf5)
(b 167
(b 119
k0
(b 135
(b 154
(k 0x10a8b8aadc4594e399e24b90aaf324b509f8a92146ca726c9f25de21ad1b16c9b6caac0d28b39836a645b32469215368684799c325e2969b5351e4454da9921636b1)
(k 0x2c5368cb6533435153c52f12d4584da6636acaea115309932d3c65f03))
(k 0x45a77031ad2f14346e06979868ca9c276ed4f9e2135acc8ced81a6c46e329788aaacb72f5db0d)))
(b 154
(k 0x15d4640f35d156aec9c991a52b81a733d4a41e6baa4a7295bfc16d56609865f97a5baa22dd533750f150ff2acf22054b1b4630775595a5b9823e9e6bb25)
(k 0x97a2c9725e9cab4a32f4af1155f9224a9324d97a57b742deba518ff56a8e3268dcf5254584d95a5bcf532244b71acab26ca1040c6d424a9565f0698daf455a368eaba575fe2b64a4f9dd7f03))))))⟩,
⟨(b 109
(b 95
(k 0x27aeb3c93259194ab38cbb09e8b4873c932b125c0764f8da16438c212c531ad326d)
(b 75
(k 0xa1244630d3259163f8ee48a729923c1c4998a92287036a64513b8f2a5)
(k 0x8a8de8b2344b8f21cc4b18d1e718ee488b1244de056f531cef43984a504cb1da677a3645887265c60568d5884b2651b18d4a7f)))
(b 70
(b 176
(k 0x25ca12dca69d69e84ccf487449a64653d5b6860634ba844ecc64ca24d3aa9c655089558ba46932699c6790e33acd6112a325c919d96a146893ae3672b844e60a4fdc658a165aa36d9)
(b 184
(k 0x236fd2658d4cd0f27b393647ec842c556369b29cc2c29a6d7e89a69b8cf5)
(b 180
(k 0x4fd0f574eb265690eb34e971b1658dc843ad230b1627eae69dce42ecaa48a7223c9f1c2aa9b2931267f25e7e1552a93d3305)
(k 0x4bc65212c4eb4ece33d5495050334c9ca068da264ca661659fa4d39859a652ce35d50b2dd5d4e6427acf446836977190935dc84d37e9ea20a9327c9125cf140dc220a9342c913d5b335))))
(b 213
(b 176
(k 0x8b1547f33cb71643fb225291e4b897679c48d1ba9c88dc649918caa92a244c926448fe70885c15b29113f8c9ea9e875cf4a5a89329281caad1d1361679)
(b 170
(k 0x8cd34123298294a44a32f12ac536529c9123be2f3d09fac5569ac943f5621e46f1c473116379ac9b7584c8f2388df615560b1d)
(b 179
(k 0x14d589e2aba7671c64f534d4915d2ee6a0db199c9e30709cb74d313994a2705b08a1d7539a4c7422ea271a727a956699fb25)
(b 158
(k 0x253354953d34cbb)
(b 167
(k 0x13f03175d94977359fc6569505494bd135549902cd86ea5da720d64dd0ce13646069294aeab4a728b9f85d6523f8ef614c8e71d)
(k 0xa6a7a35a533f1819f852bc65289a5e838eb524529d74327eb134e3a3167ed45754e64b0f1139aa521e2a54ed3d38c3c4c645ce6326984fd62554e41fe7e4ca949c932528eaaeb4e3aef))))))
(b 239
(b 91
(k 0x415231d42d21575254f4e30919aa3a86a4b4112275a4a9092571a166f11d489ea90a4ad31553c92244a7292c54759ea1d74b879de71a669290f3bc92b8d3337897bbd21698914fd2f4e5254ce2a47)
(b 163
(k 0x1468d1cc3aa5c9112f77a02871177196275a5286a4c82a968590e5761e37a022c67e7f)
(b 145
(k 0x44ab6a32d47f395053ac9722a528d6c7)
(b 136
(k 0x49ac4a538c71c3482a1687b94c720a869ca97)
(b 82
(k 0x87d752124b1542d0713f828a585a42a89a68ac74e31ea8aa926988f28c937196b3d)
(k 0x2da4c871263a8c6970ef8098e5a9fc22a6b819ea9ca420779cbbd3f505218e90f4a5214f481ada9e91f15a1a4a20b1d485250e34493250c56aa55))))))
(b 57
(b 265
(b 163
(k 0x24ad3aea730f4ece33d50b484aec6c1c74d92a0e9e92585a3690cfc29b2171a5e8ea1e8d9214664b4b)
(k 0x5cdde75cfcd343cf529287a3675875c6e762931d4854d4540baeb90a9325a58a5c6c3ad273f1bcf543f168b13bab9c6758e308b8a926a5bacc79fb8487a3624c979089325d014ec45512a5b8e7ed9))
(b 176
(k 0x551c41ad16eb1b422d42b11e41fe7ee3116d3087a5a5e87a6659e3677916297852c51b3967e89)
(b 158
(k 0x8dcd525)
(k 0x3f4ef4bd3338c55d2e75a668d89fbae164cdc6930719e5de2a68b3f61e48a6609392ac6375d0eb8ea9aa0a32aba02779a624e3697a6629b254bdc74b0b17e8fd2c4d377a167092571aaf39))))
(b 91
k0
(b 44
(b 252
(b 176
(k 0x529325533cd90ba759a6911554653d2aa4a39922891629e8da555d652835d35c61fda679)
(k 0x29692b0aab2946499c1d4d0938d9de948a6a533f859eb3d29a759ea288da42cf546cb544878c6d0f42d4a5b4e11b4bb5360b3514b3bea28596a529a61134d1fcb5719eb25))
(b 184
(k 0x14b385155b4d921636a1e1e62a77d34d3)
(k 0x10502454aa4dd50f94bc4e334c2874d90a7677c1cf542c4656d2a96d70a422ad6d6cc5490a968d96a2250b455c27a9b21c73f1270b52cf50e3a59eb2129abeac6b8c54f33d)))
(b 85
(k 0x97bf47ea1e8dd3c9c96a7790e2932f87d0c8ba37570ef414a68d96a318b6878976385d41493295fb3f)
(b 95
(k 0x1431017e9dec196a37aae3b1fab1115759c652c3416e7ee50b13c9764390b43d1b369c69b)
(k 0x12e8d0bc872447912e5aa168d8a1ac6721c2a1c7535829c6750b54e4e34d816cda438de9b8a9ea8293943cf5415fa16d138d81bdfb174bdde89)))))))))),
(b 188
(b 177
(b 113
(k 0x45a748d364c91e4a525c9128d1b02fbbd464790620ca32945b0d9559762c91aa93fd6c9f)
(b 155
(k 0x56c89524d32b428e5e4792e27b194ed74525128f8ab56d49224d3c08ad28c97276ba810a346a323694946652c688a448b2a5)
(k 0x13b35c47aa49d86f14b5d5ccd68d9aea31193fa5e0fea935eb64fa773f152ada320ff5b4eeba8d97d1b5512a54b31)))
(b 175
(b 113
(k 0x29aa0d7d1b283495bd0156d37484c1cfc225164b854a248b31d0e31894d7d1f3994a4dd4c1cc8d6492e488c22289a2d35f5ac438d239ad35325c61652a089bad8e6b4a053b35)
(b 131
(k 0x438e29d2b55b5341e53f57c814e932529fcaf2bea0bbc52976579124ea6c4ec7354d3a4899e4b95a9a8beafa528d)
(b 104
(k 0x989b2399a646cec8d81e5363fdad926b8d79f90377cd529)
(b 86
(k 0x23741525595a5014a5534ec64cfe9aa3e2936b464c7b7846cd52ba5d3457dc29aa8246a32adcfc4d726a9a52ef)
(k 0x2ae62a93bcaf1cc549764c95a55a343bea69b95f9fab69d84d4ff4d26d4954ca331d3fb782adba9f9fd5b13b6ecc422e82ef0ef22e829da6a94a36966f)))))
(b 178
(b 155
(k 0x5770b2f1b52b28c2db5d52e5edd2cb35)
(b 113
(k 0x46d294fd4d09a2b2814e9133529b01)
(b 197
(k 0x459363794a54abe1568b244a52a6964bd4754d6b37d3757da27f16d68a969aa9a3652962eba8d)
(k 0x4d44d636ae9fd5951d2b10cd7122b79025d9a223f214ac5d9575d4d4fe1472152d2b0d995d751b4d11b31))))
(k 0x16f1a2b5a7e4c66ea3a5e03cdd6bb319d898b3c5a502a3344a54fd3795c854352cef34d2940c2965ea39a69da571b))))
(b 192
(b 178
(k 0xa5cca7b5d01d5d4d29d5148908de353a9e84ebbc631fcb30e4c10c13c93a48902268c6a8cd92cd3746a96bb5716a9ec7c4fe5225248d34c10bbca54d34a741229d948b2ada6e8daea42d3)
(b 182
(k 0x13156caea7a2bb3b46a3e47d6a69c5ca8a7eb4ab669875a069a5a54d34d3b3ad5b4a51a0a8df63e9d294c95ac4c2dad3aea3e35d6aada262b69b9a6b6abb6555d4b09)
(b 218
k0
(b 166
(k 0x2f2ccafb3b4fd535557555c9fade40a763ad3b06b759a651d6eba60c5cd12d54b06ba5902a4854d4a40b24974ec51d4ad3a8c4d45)
(k 0xef5745febaa4c5d373454b204648bea94b33bcc1a8ada69a9b132364dd1f2d549a8a76ab8fd51d37069af859a945d1b7367797b3f5a55e5995f4c78c61039bbdcdd3b3b46ebb09)))))
(b 196
(b 182
(b 181
(k 0x45c9b16b9fa9a9d9bc8ba128146c80b442ef17bd98e6888b9fd0158d49b5a36b5)
(b 93
(k 0x27f0151d5b50c5ad6aadc5ca3ab71b4ac56d9298a2f3b)
(k 0xa3c24eb404d3344b54ec9892e699d68496aa48a1bad2b4251b4eeee630ca5b8ba46a9a5a992849124fd094ed5b0d44ee034d4dd3a2c48117c973ac75ad5812255679)))
(b 178
(k 0x58b0240d748952d1b5153f0ab8ba96a2c7c09dae9a4890e70246a36a5a8ad3)
(k 0x605570fd1ac8f3bd3731da75d2d4575622442769d246d2609df03699ba5a9131b3ad014c51f3e454481819295a9de4bd034fcb53e428df2288e23491e488f21b4eb4a5562ecc4efaea3f17)))
(b 166
k0
(b 160
(k 0xa4df6a211a489b49d266bb1709896b512cd578ba9a6885ac5e3729514a28b6903299fa5e8da565348d2dcb30e4a52d4c1aea6319)
(k 0x11f11e2272b759fa4ba325aa122c6b54ec4693a8cb452b2a4fd8fc848923e5348d294d356d1b9084063ebb011b3fc2a44852ce525da429bab6d38cd1517))))))⟩⟩,
⟨⟨(b 155
(b 177
(b 188
(k 0x28aada2664d5d4eca0aa36318b87d5e5f0d081508719bc814e922528db07)
(b 76
(k 0x1235d83cfd635449915d71a3e9da932f565130fd9caa2a491e51a2ab3)
(k 0x6f5895e489c64bd3241d4a524595453d59c748aaa24c90e1e4611a52e0de7958840cbd4aab0a8a652e27299205622bb2f2cd4a06f7eacca8cbd1d3d44eec29ea329cc1dc69d)))
(b 209
(b 108
(k 0xc6973ca64a31fc9320cb3031bcd32598da8712f4c8de5994677)
(b 100
(k 0x86a1e9914b86a020ef751be1e7aacc8c8be7192e4c55d38d2b4b61f2f0974bde713043e2ea6798be589b640414b8b87a97534f4db15d52a5b2f2c5353b84cb1c3f37c25e63204c23bc3d2f07)
(k 0x2661a97840a460e102790ce3b8f33ca029926cb43054d4d50b4895e528524cea512f5265a0e28724c6f1a451aea44a32be0e1e53f4f5014d5320eea55246126c9928d666d)))
(k 0xb138d4936d2f4ec85a271f40444d2b4ede67e8479fb5197836c1d134be7e2cd7358d5b265134ac4fcda31a932f47e1e23efd0a6a5b072ad1da9ad70f4ec41d1e7e8275a33f4ad494b61e8acbf0e97)))
(b 173
(b 108
(b 120
(k 0x1029312289a966f37c69)
(b 85
(k 0xb1308da489bc812648b06d459728703acf2b94c93a509023ad166306d4c922408c293)
(k 0x49b446b22d0d52c06e7e95966a5a426f8b349954288c2349031a4791846d4c897a64b344d211034c9849352e2a63)))
(b 100
(b 120
(k 0xc6971848110710c2747cb145ea6718ee1dd1757535409ea759bcfd)
(b 190
(k 0xa59098a438d35734ceb38c34cee758da2aa644d4d34ca4243bf425e61318389a235a1a634c90e8993697)
(b 197
(k 0xa51bcc720403637d5da254a2e43a966b0c5d458d5946a7a8eefd1ea9b25c0972998d4a7a818eb69730d264092f2049b5ed2b44d4b2cca3bf4de71)
(k 0x1e642c31358996695a42115022cdfa57ceb4d8c34d26497))))
(b 132
(k 0x1bc428de81a94611fa38a264da2a60a4425e2a7e92624d36b312e1c51580a1a126592c4771adfa7993699)
(b 76
(k 0x4c9c4632bcb312180a5f151229b0812460e45b044bd4a202474cab64893608123cfc91838899bc488f307185832d12e408c2838de1bc9b41d0b1c487488f31bc3cc1ceb3f54a1fa7f26d674d)
(k 0x4fe5f014c4409369894b070964be2a688d9529260f31540d32579822073f5650756c498c2c1485024d0994b922a69664d8970816c922529670725e59be67f1d)))))
(b 143
(b 165
(k 0x15d37cf54d4c4dd2cd1355d0726c34cc618b4d2acda2ca7a408ab8ac84528aeab84ea0c6124dc26892e1fb07344ee8a9373f)
(k 0xb314f3ae2a51e26aba7e8fbe52109fa6c0f26d60a630d7093f4bd2b6d848d253f61c2053b2142e3f0740c26dc28f84d93a6d92697a77074851f9fa16fd))
(b 131
(k 0x1b557013ccf53e50338c4064228eaba170138d4b3e52f3f4f5a6836c04e342cf59f9fc25e3e9b04cd7e2e7aa160de910d335a648522e4790eab2860315)
(k 0x5cbe62ef54052d40d2142d2b27a7aa42fd52c8a83cc551d4c9a66d95e23a79244db5290a7a9fa9e98214b529d630c2cf934c9911760a5e7e87e9bc993e4f542d2b47e7e4db8d3aa9))))),
(b 167
(b 145
(b 99
(k 0x25b1f05faecce899d60b34359c750b1fb2123ea6a727ea56ab94d3f6bf07)
(k 0x46cda8b9ac7f204b32aca10de529fa8593e46d6655a4283394a19ca86a26396bea3a2e45d2146dfa932924891a4996e599422df1d4850b47e9a179a0a571d41e368b))
(b 121
(k 0x3947312c63244409228325e6f90a3189641912a314359a5a4ed2f44d0f31a169b21a26cfd59a7e379614349b97a2693)
(b 153
(k 0x9ba1916378a1a6c9f40d7f1d4b50b2522753922d1b2fe3a98a0713)
(b 177
(k 0x8397e6b0ae3797eb108dacd5756c6e3f93a338de8325e237074bd0d278fe2864f598de5fa4d131fa5fa0e14f4f8de6b24c7f97a26a325a9ca7eb1a168da86899268b)
(k 0x90ad6a7a868da5e4192f2fc56e426f43d0b46cfe2fc14c671fdca15ac44b18cc721491122166c73f54a89a0c37cfd1ce3646cfe79a4caf47)))))
(b 173
(b 95
(k 0x1dc10397a5a45c34fd3b87316c8b3f497c0c21b2f81be50f670898db073c636459ca7c9fc26ce62d962b5a96868ab9cdca40cee7c9fa45885ac5573e48f3709b3c51296a067c9fac3)
(b 85
(k 0x26d4a9793a37a270352cb347521162458de55c6f4d97e4891b26cbf52bc4e5037aed122049b1bc8b0aeb15084d9bc874e9220968bd5ce515c8710e9b52c1c22cbfb5a26ad91341d2f2fe56f9)
(b 175
(k 0x274b10de9b86e8d97e8b30c2058637a3e78ace9b0729cc435093a4d9861374d7891626df2819d687)
(b 65
(k 0x23e31a944dd8e9f28472ac447c67839669b08763962379ca2cc67157378ce72cdceb30d3763)
(k 0x1163797e672c49f30c9286eabacea19867e892c1cb38fa1ceb0c722cee338b3a6d4b394fd4389b619d645d391dca547d570f99c9caa594a2951f7ea1eee43)))))
(b 179
(b 168
(b 104
(k 0x708febf21c5249e3995ab98a6930d64f8e658cac4990e3f84f8acfd19dc29b01ae7f738bb7c2b50e06d3c8e677498732b4ae0e61d8d6772fd1721cfe0579b8da931cc8326dc357)
(k 0x13636c7c9314b4dcdf498374f9fa4e8ce8f9163852d55c8747d3689033cad3e4daaea38a137c9b43851dbe5705cfd26c1367f2bcdd26b1))
(k 0x9ba4c226ae9d94a0a55fc951d26a62a2e9fcf4f347dd70b1664749322d21588578f9c21cc8726dd6fd2ba4995a59846916c552cb32749f16643a2e45a4d6215c15e864995abf4b51321d4b03))
(b 143
(b 168
(k 0x139a3d253f13f9c881a932d486af0d3f4b107f3b89b484c752d0e518de89c7c97a728f90b4b6567ea8717)
(k 0x30d2b3ac8740c2cebf96a5698a4a81a8a9ea3a59c35354ccf147d1729a62a2e95c2d21049c5e429c92145d474fd6220ca326e3e529f2fd))
(k 0x4dc1cfd1134ce5a9d9fa933ac3ad1690a2e4852b4cd17aba7c4955745e0e9d840e5b0d11b134cd1d495d6bf)))))⟩,
⟨(b 100
(b 179
(b 91
(k 0x758d33d4d52d4949b41c40be503)
(k 0x83a94968f90b23ba42a54f4a63089675912d10a62d9d69307d8b4ee4089dbed052ca8c103133ec791dcb6278ce0b70727a409f69094cfeb106742e2681833a3ef94de0e09f137d9129b))
(b 161
(b 204
(k 0x26e33054ecf335c4b2c4a316c8b1634cd36153299fc5b68a02a59694050b9d9af1f022a245323cf9689620878f90c6f16d36518485633d4b5294fcf94d51713)
(k 0x4ec4650721a6d0135c5f2c4771fc45c699ea6a83a2c23c891dc6f0a5299fda251a965888f9cc5b2cc6f4d83fc5d1944d1d4d51761))
(b 167
(k 0x44c267f08942e26838ea731dc23a8f90d669095729a2aaa71f1bc810ce598df374fe269b28d4b)
(k 0x25af904dc7e7e96c1d4b3cc8f89b11229447224449850e5db44a3809172113d9d962aba669faa627eb31bd0713375c4d3611283c044864b1f45d13688495e7530eba5a6613fa5bae3e8bcf5170b))))
(b 112
(b 179
(k 0x5796c7f07952a7a2a8fe8302abc50646a8c0ea5d8fa86488893c9b29b0eb225368b)
(k 0x89a0c0b34d8597e23aa523a90d35437d9773b4148f816e7f1f404d985a067c88ed35432bcf9295f644d1f1754323f1d234bb82a6c11f48a6df63f9128b))
(b 103
(k 0x1231f0bf8591a2354d7d9033b4148f8ea7d9129ba6c468ea7d89a44a2c4094a8ea7a23a59489124d91617ea5414f9225e21b22d164fb44c9b22d1b1b)
(b 136
(b 91
(k 0x2c4fb)
(b 94
(k 0x1f71d11382a02719ea475f6d141c27f1347e0a758437da6c3c55e4d9261774dcfc83838af7d8c22957f1b)
(k 0x24c2b7078da0a7d890c05253d51d46d130aa8e8219565a46c15a2a120a6b90623aa6955f65891a37a94bf)))
(k 0xba8b85a5a8191f0f5074651b7da0291))))),
(b 155
(b 168
(b 111
(k 0x992cc9d2ec691448125c3f21c55e2e9fa4695ab68d2be86a124b62e9f8ab9dd174ae1e07ecd264871de466f)
(k 0x25f17495191022969ca92952748b8da8d64932579232d2cc9c96647a5c11459204a3648fa3691e8c9224ea62a5))
(b 112
(k 0x264a54351f52d3b25c0df094c9764b9395854a8fc749c8b28f8da9e92e5dc64496a2a2a3a4bc0c077879bc9358a3ea58bcc75255292f0b)
(k 0xd940c2c31d4956299325191f425b0d494fb4b1234965a8588bc2e3e8c92e24e9924c8d19b57e1681a4e919bd633d0de8ca7686a1292a3a8ba3e5292f2f)))
(b 173
(b 107
(k 0x831327722c6f45c87052ace8e8b8bebf9134c523758fc1d7233e9e26aa5a9f9ac2cdaaa4a4696a6327)
(b 115
(k 0xa5439d6630c63e53143a2e759198499449646529ee9888ca96126a9e40ec832c517438ae12263354ee1478ca96126f)
(b 91
(k 0x23eb31dc24ab14b4a5a3a1c4b6f717037acd31a691a126b321d434b4bb918bb6a8c6eb04b588c64994b09)
(k 0x6abacb71275de9a2c62e29a91c948d3d53540c934c46375cac64a46439eebba628b96692852c94f96ac3509))))
(b 185
(k 0x4f4961b42774d24c973d2ecf14b4876aa130b44c6a94d47d795552d585254fc97294d9859ee98a3291aa503)
(b 107
(k 0xce5f10e5292e759254fca556d2f25e268bbd445d1a8f8a2a38a352d4a1ab3555d2d29b1f4751758dd64b91f25d3d52d2d21e7f0b)
(k 0x4bd0925cd54b411acd95c2c1234bcfd0d7aa5a29b1f2353f4ae1681a2e9f)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0xc0040100200100000000000000000000000000, 0x40000000000000000000002000020004001a02d0842000000000000000000000000000) ∧
ClosedState 279 (0x200000040040180020000000000000000000000000000, 0x40000000000000000000000000022222023a0060202000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040110200008000000000000000000000000, 0x4000000000000000000000000002000c003a00c0020000000000000000000000000000) ∧
ClosedState 279 (0xc0040100a00000000000000000000000000000, 0x40000000000000000000000000020004001a06d0010000400000000000000000000000))) ∧
((ClosedState 279 (0x20000c0040110200000000000000000000000000000, 0x40000000000000000000000000008204001a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x20000c0040100200000000000000000000000000000, 0x4000000000000000000000000820820c001a00d0800000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000040040180020000000000000000000000000000, 0x40000000000000000000000002022222023a0040000000000000000000000000000000) ∧
ClosedState 279 (0x220000c0040100200000000000000000000000000000, 0x4000000000000000000000000800820c001a00d0800000000000000000000000000000)))) ∧
(((ClosedState 279 (0x40040182000000000000000000000000000000, 0x40000000000000000000002022022222023a0060000000000000000000000000000000) ∧
ClosedState 279 (0x1000004c0040100200000100000000000000000000000, 0x40000000000000000000000000000000001a00c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x8c0040110200000000000000000000000000000, 0x40000000000000000000000000020004001a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x1000000c0040300200000000000000000000000000000, 0x4000000000000000000000000002000c001a00d0000000000000000000000000000000))) ∧
((ClosedState 279 (0x28000c0040100200000000000000000000000000000, 0x4000000000000000000000000000020c001a00d0800000000000000000000000000000) ∧
ClosedState 279 (0x1000004c0040100201000000000000000000000000000, 0x40000000000000000000000000000000001a00c0000000100000000000000000000000)) ∧
(ClosedState 279 (0x28000c0040110200000000000000000000000000000, 0x40000000000000000000000000000004001a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x100000000c0040100240000000000000000000000000000, 0x40000000000000000000000000020004001a02d0800000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 179
(b 112
(b 141
(b 180
(k 0x9b164991c4850f24388d2144d1e5064f8ee37081d155f1e526778c66f96a4f1372b9d643a4a709fc3f5d6a4a063b90e73)
(k 0xe2d941c8183cc94e136503454db5d1ea9ca5220f39544f32faf592a069d159525217e83c9744d274892448d839e74d0aec16529aa721dd17139488f307b0a268a8ba9e606f1))
(b 163
(b 155
(k 0x23f4721cf15251d23a9aa52fb1c717)
(k 0x2750635a7cd321c475c2c190a6f883a4c9f4d67e4385893e731ac9321ceb0717cb869a8d1260ae773ac75a1d0f03ba0eee43896fba69be7f23a43abe15d5f1fd5b7d94d4951d484dd4d5d69b))
(b 75
(b 145
(k 0x16940cb31d4d52142d2541cf11fcb0a42929e27cad675a174d1179b8e2758fe4d881a347f4d52544cf16fcfc5e66ea1a26929ba48a0715)
(b 136
(k 0xacc54f545c8ca3a90a86a4a2e9dbec8742cf33c50f)
(b 100
(k 0x49936275a4571dc7f125759262a8c63b8ff3f21c4962e7dbbc3e50b758ee83951485f74d)
(k 0x8745cfb454eb08d4761e8a831c74d37d9d7671de2b827ece9f9be8d454d33be2e26c56d468d34df6235d679))))
(b 64
(k 0x24b0341c6d23545071d2551454524e26d83a526c9d679a4b4d27e90a9a2eb0f8ca2af11795aad21e70f3ed2b16975a2e7dc16c29fa2a51551594f38184fe0ae12d4ef43ca8bee931d)
(b 218
(b 145
(k 0xae3712cdf1b5062d89f4d96a6b9c4930ae5a9fca3036c55b27a88d2746d83a16788711746d2349d3c5f24760663)
(k 0x1b44696a3687cbacb51dce29d1fc226eb82a169bb6416af94e85aa268abe45a8523690f0742e9a5e429789a71f))
(b 85
k0
(b 53
(k 0x10717384eb23c8702ca74e2499120598ba9a9328cf28d09d7d8f26ca6c0b2893c8e657936b51c2588b65c8e613a713846d013e7e5914d2679469154d8708f28326c730b639a756b7f)
(k 0xae9d11749a343921c23aeb9fa6cfb1f643bbc8e8f24ead4236a2aca726ea4a8ca3f15))))))))
(b 100
(b 98
(k 0x41c414dd96aba94c0c315394a5828ebe4839fa2a8c61dce1164816090e449df250c17ca6a3ad051fc893ec558e9b636a4b31)
(b 147
(k 0x14d474fb4b50b12126ac8903515e52b83b752909abece143e9a79a7f1921a83a329fa520f33747529315133ce9af927e60afe5a84dc3ce14083bbd48719ce12d50d3cdb725)
(b 161
(b 42
(k 0x136d9a6c8423b513cabaf90a6c868e94a5b193bc2431d38922628d331)
(k 0x546071d4a445d47ada3277cb44650260af2a89df3515b3f94648a3e7992d6e890d1d2d47ca33ce334d113a6a6a6b9518ba77311616165a9aa3a0ff213e4dd5e529a69de243354b4dd574913166245))
(b 168
(k 0x119484dd5a50f40c62af281a56db0e35464a6ea07172f23c9f26295e349024889095426cdb4acf262d35799286ecb60645)
(k 0x759e6d945cb511d95cc48fa1687a8e8bc943f8ae33aae799b64150f204db3cd6a256f942d215853123b05375d636d4d4c47aa6b25585653758d34d2d252f940c2f3696ca0669a6290c748b13)))))
(b 136
(b 161
(k 0x293214557d1134dc751913146855d662a9109a8a8d62ba624d9124851546a8c455569aa420819ad6d594c65a0fd46cd53b1149da867ec85312428c95e8aaae9a1375b4c5154de3a7f)
(b 147
(k 0x2354d2d414da3a34db474ae5a833a454944cb54dc4de2a96936a370c150f0b58ea1af3)
(k 0x87d351d2e49b28e75a32a4a62ad8f27f28cb521e5aa769f9b623ef14168e798a3c155b7587f4b456cda4396a449c34d4d42d61e5a4e12d60a43c74a6a422d66a4da5a98bc48b13)))
(b 103
(b 161
(b 76
(k 0x2fb2923e8ccb535485033bc81a33151152ae769aa9b31)
(k 0x4748d2ac2051a2ad1d15cc1818b27911a81a3a989569126255b740b28d8ea14a491a48abaa6a3e7e9564280b2b1a6a35154c55d1fc454d63faacf2f9))
(b 145
(k 0x40a0e92f9465253748aa0e92a3a86a167a82cd35152d51d7cb941b4f9374d38a9e26093699)
(k 0x2cad4994c53720e4c93e08196c1d154953144c993bcae3e56b1f24a6e8da90a6208578a3a698db313053317)))
(b 115
(b 98
(k 0xc14c48bc54e11b4989f2488da819372d2144c5f24dbc4585253c8aa98a431d)
(k 0x98bac78ace3e63e989e611d42cc4f975c4c7745ce107a6e8ce22f1d3c8a6d25252452d2a2dd465172a9e229a3159c43c7cfd14c67093afc5c499064db84db07))
(b 145
(k 0x40c932a48a9826d96a5484687a36a0cd727c4fd1a3fa2a9336ca91bc1c789f2928da968e2609a69909ab05fa1fa2a6b95220d6a98bec22b3f9b8ce478fe5496ae5)
(k 0x10345496b94d313b4651547e5a9abecfd115968bb07)))))))
(b 112
(b 155
(b 89
(k 0x216793f43ce1e9fa2f1d2021e4fd87a2e8ab4c1c6891e4c61734f3ccee9d038d76ae80a2e8f9fa6d)
(k 0x23a791c4630c6859fa831b48f28c87842e9635bcc18cff0f13adbaba3e7e9dc6fafea28c69f8a30c651a74df0deaf17106b526c0970b3b84e9c499318319c451264da97))
(b 113
(k 0x63c3d134550126c18cf542ce2488f22cc7444dea9fa421366d8b2638792e03138a24972bc3ad1259246169d)
(b 143
(k 0x879d69b3f5374051709b83a068b89b7ea033f1a670c5445dfa1b60e89a2a819d6db)
(b 173
(k 0x12f433f455e9aa2a1c18cd67e852ea3533f493079359477ec2e9a7f101aec5406d83d350e75a3a7e84e9c52e2c9a69b01e6a2fd1b69a252875449b4fc598e824c63ab90c731c4590fd3adb)
(k 0x36c1b4e34385750f018a9e6709b73309b839d6809fa6d84dc7d013f4db4f83f69b0b18c5536d273f)))))
(b 147
(b 173
(b 100
(k 0x17cfe9b9cc9b0e6671dc15db60f29b339e640d5c06a791c4c697097ab82c8c67920536548feb526429a794d8aa629793d4c555db687)
(k 0x9b8f98228f4d7e9568aae41b69a8a9ba972d4404fe4b9e6147399fd1555cf34396ad9))
(b 165
(k 0x4dcb54da74dd1c26092e3f9a214d3c92e9d2ad6b0b1b25cd5d4890a3c9465092e2ad6b15)
(k 0x2056a6dc4c28edb4ee16fd3e4d138d2b4553713f4ccc136d4b4b60e7e883b6c439fb3f25cd1306168ac7c266a93049f858fe68a2610b99a756af3)))
(b 168
(b 100
(b 182
(k 0x1e426e3e99a1f4d1a1a6afab28da389eb3f4c499)
(b 122
(k 0x1791fc6925ce314d22a248740c99042e6e4538e9a60a0679)
(b 82
(k 0x6aecb0b37c2665b031a4a69de969326d3d43d69a36a5a1ea04585519f8b0c3ebae313613fa8c3c1fb3f3f9370b15179a7ef5a6a6245)
(k 0x1032d2650b54427f031a4912643a4fce346579232ef14d74536a335))))
(b 76
(k 0x8592edd4c4db26c7f344ef262708f238887cfcefae8879e41de1e6fc7cfd216e1a6ae41c2df3bcde4d932a3)
(k 0x102b90c43d28c519724cd0b4fd0f8e84d8147138cc1154fd25cba790719c63a969de6d90291)))
(b 175
(b 100
(k 0x29af542c29b0bccbcd2b08a43936c5264879ded32ca758dea8aea9c9333507ae450fa6a7e8ca6321)
(k 0x10b25d014c40c66e9763e7c9223682eb746d98aaa1472f9d65345c6f0452e8da55a1cf2b906f779be5aa8c3d522e122a9f96a799528684fcfe5aaadea8ea16d9))
(b 182
(k 0x3c8de558aa96ae44d34c8a9a64ba14a3099c04fd26d724c9b429b011bcda202791b55685b641e50f4add68b89fbad177ea32798534f2b50b52b3147116a4d9bd1980a1a4c86f406629d)
(k 0x60c3c8b9c31542c5152d80a1eef03bc351f77a7e8a843a746d1e47f244eb8790b70d2c9b))))))),
(b 151
(b 159
(b 181
(k 0x3d9160ab9fae56667c550d1635c8fe459a321)
(b 85
(k 0x3d95357394172bf8aa1654dbc8b044cb572589c67c896c552135c3bad885cf52550d5b525cb3f0aba252751d3f9ea920ab76c9503454b7aee5dd699f9af3d7ca6f1b)
(b 101
(k 0x7c9f48b05f3ca060fa0a9ed664593cbf24492a429e850c957e729161cb2735d226705f90ec6c31a28d97337)
(k 0x7699c9d394b3234a12a4d724e4397268844bb55231876c0ce513a50accf63e5774593c9113ab3a6ec5859be5375c98613ca92ccc30f955b94b3c364e8f))))
(b 119
(b 93
(b 97
(k 0x254f12252d10b6c9a2319171d3b48d27e458c70d)
(b 85
(k 0xa6599ece53bd2d3e48922a31a0685856ca67b829deab)
(k 0xf14ed054494271acc40cc3828c37c9c69698495093449c67c896c94f941503219a23d87b10d86790a24a9128b0f185a9215cf571886778f68180ed12771d40494c3f29e57081dfe367790e0a91)))
(k 0x4fcab829dce31ecf924c97092c1d127692e4aa16122894153754d5b1fd0d12d4a992599f2b93ba7c4f877a849527ca61d83e4f285a84971fc953b54172833a7c9521d3b24c173439fade973be1a5f))
(b 154
(b 167
(k 0x2ac9f0a93f855a2c9f8d9dc469562be7f59c2bd3d034de368f11b29952b5962252a946d6b29eb59de5ccb53f5584a91e54d3d5f4a49724e1a5f)
(b 160
(k 0x47adc8d2241125f3c966ab3548aa5278a6296a7a09f3f11659a3c4fe2a96a92949fd571b)
(k 0xab47c6c4fc8923cb1a4812a838dd3d6b2c48f4fe5a4baa70704fe7b1b09f92a7278d5d2744827cf31b49d630d)))
(b 134
(k 0x939fd1b524c341519494c93c50b3d49108f4d515829254745062b3d7cacce5)
(b 124
(b 179
(k 0x116b13e43e5ca2caae59916a0a0a7f0f658a7c4156683ace72a7a969f28f)
(k 0x47c9c96682a42a09ca5f0ef869ca839663fa1c27eb341cb17aa4e16d9ec7cb185a421630782d0c2171f9e8fe7ca0a819cb57))
(b 114
(b 179
(k 0x3f916b12448f1b3053942ad1e57942469e283a3af9)
(k 0xa4cfe0e7f05f83a0a9147c0faf99e9ea0fae33be0e90c9418738df27d9ea169088f829ea13f8abe5ca15d6334447cfa4599e589f2828e325c7b3448b8ecfe0f43))
(k 0x22b074b42f91e9f91da493eaba5a8908f4556623e0f05)))))))
(b 159
(b 181
(b 155
(k 0x12d4a51951458626489e28aa4aa124af52cc12d9ec355b8ca4a64966b19dc3fe5e92a8aa8a2a0fb519e966cf)
(b 131
(k 0x12f5dd3d0d2b93d44f4a190a5a122dd275fe5c916274ff7a9f3130694e9727a9053fd153d522a7)
(k 0x7ac4c97a26909eb5b1055ad4e7fa267aa2c186f95083fcbd3d3b845a439b4f59e7aaa49e9c6908ee599167aa0b0d0ab6792a2067d3fcf520659a7e48a5b054f521354eeb9)))
(b 85
(b 166
(b 179
(k 0x59e52a4c15114542ad633d49427aab4bee6af93d5153f4beb6b3916f9)
(k 0x152ff42cbf0a93b87cbfd0b22cb91eeb671cfc26f3fad8517072f4fd530549c22e7e548ff4a50b5144b2a4f93baa620aab3fc9d2c59e3d882cbcb138cd307d7c9c658aa4309ed434b))
(b 160
(b 179
(k 0xada7a7759d4722c4beee9fa8af104f6a2abadae6b3a4aaca5f15)
(k 0x4fd054bd272a29385bec2b58fb2d719e2828e552e2aa1105459e2cf1154165e9393e52d1535d4549ede0ef4b2e56b3945895e4e9435b27e7f29))
(b 178
(k 0x4dd630bb7cf448a6ef12963ba8a1574dd12b0a4a9a9af1350b8c38e5f2933d05)
(k 0x7730e7aff4a49f096c153d94888a5b3d8abb4e3252619627892514b5bcc3719e277cf48118495374b1508f1325eb13))))
(b 101
(b 158
k0
(k 0x12528423291508ee5c81dd7253a5ef92553d464a1246b66730c68894be5035c86149542079949669ebe4309f26484a942672467a27c0c0fa797c9ba6489f258d9177f069ae5193b8bf285ba7691737))
(b 93
(b 193
(b 91
(k 0x206692fced154b32dcc92c50d19469aac9109d34a4a89)
(k 0x11908255a1a218ee3ea74395620eed3414e3324d67913d38cc62192a3ba4444dc6a3a1a344e32c4c346e7a218ff4150d46e0661069b44d23450310ceeb9))
(b 121
(k 0xd155a52459dd1325e3e49ec4cdd72889184b32ac7940cdd35a850d09da8b3cf5)
(b 61
(k 0x5151b07cbc4eeb33d422a8b7c9628cb3cdd059aa529414ee2cd4224ef96782c6e659c9c4f4eea0a92c5abeb98dc0c224ab435423459e77972459662acff3c5eb13)
(b 217
(k 0xf2a146d0333c71a44b310c2ccd61d92249c866e9dc2c76f3b9ea8da2c8da4ead9a258a26226b138d030b11dcf259916f9b782e4ef6f46c82a370d22682b465e09)
(k 0x23695048a26267cb44b10d11788640c611549d5c9dc236b9819de0fe268b)))))
(b 189
(b 61
(b 130
(k 0x1050d2f95452521cc344cd1)
(k 0x44d2a55a3613d6994ea2c6e069298669224157297ca7a59a4a6e834d2a4e94f1b1fea2a370538e068c9dc24ae31ecff34cf13762659830b44a952d0546e0652d1b434adb8c82952a5b0df2a1))
(b 69
(k 0x1bad14354528ccf46c5be7a8d9c640844ae4a938d0d3bcee67077869c694a068da0b3719e216b7c4d0d3754210ceec3)
(k 0x122633b90e518d620acf45a376710d4092a21a71d9d5b3b8f9415166714e3b916829bb37)))
(b 61
(k 0x8b08aa9d292493a5088da2ca159855a2d7f67be49537467942173939f4b93b846d7277458ab11682952a1a96772854f030f5539520b3719ed032c4a93c5424aa1b13)
(k 0x2365c9a291274b1172ad94e29cb92a4ee58a1a3d626670b98189ec4e1a719cb37)))))))
(b 155
(b 181
(k 0x2731322ca726e67cbd0b27b11086d5d2f4dcee8982cea31d365ea88b24272f528495494dd89841b44772c48b21d9eff)
(b 189
(b 175
(k 0x325535bc814dccf3652909335a524799e8b12eb0aa694a6ed108f9b89e12d49cdc96b3cbf0d)
(k 0x68cdcd9435112dcc94c426ebf859266782fb3ce31dc932861a94a231913741cff8a88733ca946e1aed))
(b 93
(k 0x226b7113365255ba7a5f374162ff89a329ba1c34632929b2868953448b36626bf46c25ad946d5683912156b125e1aed)
(b 85
(k 0x227113fc559628abb51b2328aa7a10ba3ce4ed46db2949fe789073248742d1358d3c3fcea289ea5495785876ac6376f)
(k 0x5f9dd570bf64c94dd444ff12550a6e9ea169aa5a78a5288c4d1b22a3ba5212b1b2a4914a61aed)))))
(b 147
(b 160
(b 179
(k 0x292b99673f27c05b5f9e53e58916979b36728c6c91e0be794f9677f092aacf2a3a524e89f519674f0ab76ae6a193ea3a522ff514fd5f5154752d432de2a7f)
(b 158
(k 0x4eb0c4093a3c956ff0878aadce32524088f4fdc645b241e53e31ac668a2a3f90ebf)
(k 0xc33ea84930fab74748d27497879234b394a8a44b24222bfa86774a40c6c39793ea15f92f5bc54ed13e2c33d54586589261f40fe7d9793ea1949a2ff)))
(k 0x13d97a1a58a8493494c90919288f43592449666abd411ed150a36588954962a99b749f364969aa49507444b1454dd8da520ab8dac4c34cc9125c9f45493122162d725d2a2a993297fbb519))
(k 0x13eb947cd52328896e7fa1a7ca064a4774349f24d377697c3b58327a764fa3e19eed47d3786cbc6c876b649f7c9229892f81a6f1b)))))⟩,
⟨(b 161
(b 204
(b 170
(k 0x24299a52fd4fc2352182a674343c4165b3716f9da669692d829ea52c4c3c82ea24de3f8226a73d628ea2f27ed4e0b1f)
(b 180
(b 104
(k 0x18caa40a1490a9259a24545665927444e4246a920592b90c31598a13f9c42ca6ea4890b643120445898fe79)
(b 167
(k 0x6e751fc73166399164e8fe7105544922285492cc8d388fe166712449d234b240a3c4a51a3aa9250d841c522429665bd2d44cea4e8ff1f2f227f7fa4a62aaa3e2426b598759d5863ad5f898fe79)
(k 0x8d04fd66453893a44a4208afd28415154f24dd3b47c894fedeae9bc276560b279589222f8a2759c6f51f28fa7e96a269d9d6909c644aba0a47f154149d55d1e46b2269281)))
(b 182
(b 82
(k 0x369ac7f04b8297e1fd022ea3d3d22644b1d0f082b66b661a7afd)
(b 90
(k 0x814d55511f99cf4a523444e673120e7ea3edd02aa060f49)
(b 86
(k 0x2946d38d1f44c2c66a9da5a718da4911358a5a8fb740ba57838ea898d749)
(k 0x18a378d68d1fc51294415354f542851b4751052366aa49b231a5a719312c5491b48d4f4e34788d274b38f85fa3d49364c73f54a71))))
(b 168
(k 0x293794c52d1faa4840d5d49365ba7095a15b96a04a5414db1b0c5469121664895ce23c8dd154fe2d305234a53686d1fd031f)
(k 0xeb87820b7f80c7c1e65682c4d49968899eb2b3143d5423a98a408b32453744d1a44cf30552652f94f535)))))
(b 180
(b 189
(k 0xada93812955d0de2b8c60af0556c9e3adbc1b105c0cb4874ccafa62569fa52c0c82a6a90aba3c87ec8535576b65e52b5553d2967e9d)
(k 0x44c5fe0a52cac1fe0ab39ea52ced1f2a252a4295ac2bb9eaa2a7a8292d1fc52626eb2b49dadc6d3f))
(b 168
(b 179
(k 0x102b15253b414f90ba48a2448a0a6d0dd97abf5b)
(b 189
(k 0xa9d441fa5748946a48ff6943d3f0a51b662a1a668f9fa9fab721)
(k 0x2776942c4f4e55dd539586ecdd3f61461a6e3fcc549908911bc872050119ba9ac695946571767f8fd5c4055387840a44b34dd498f90554d1f5245298a82cee4343)))
(b 192
(k 0xff2f3222ab057e8f2416626ea7a89c844ae6eaaa669fa5a87a528190556d3743d2b4b42ce5369a1a270b)
(b 188
(k 0x2c289a868d8adc2d1b243312053f9ddf444e6281a768da53654bcb4a52859c2898b4c4d0b4fe762428fd5d0b575054be0265)
(k 0x131087c051b9891308d204a1a46d3055253f94be50b1694acf540d33aba628fa3642cf594a5f3d))))))
(b 173
(b 153
(k 0xb3cfe3ab32052d4c5351498ea4a1f28152505a6a6b131133c9163393144d430bb3ad3d2529aa1ac6c599c86bf)
(b 121
(k 0x3f5054c50108ec153a56a6236c4c890589c542488ca408a25d8da1273120513070f24494d54e0a369c6568937e9f2b3)
(b 193
(b 65
(k 0x11f2ce4ec1d1319d013f4204bb1b60e829fae51f2978cea18409149d83a3e7e9433f50547d661792ac1cfd4146d72d341cb07588c6369fb31)
(b 73
(k 0x12f404fd036448fe8b2a686aee1129f18c6d5c8ff071075ca0a809760d856d13073d4c63fb9441512528eabf)
(b 89
(k 0x24d7950d1f3f49d05fab8b61126f2cc7e1bae43c93a7f06f1793a3fa2c388f2468da448839b6ae3fcc44585e44a027e9ca4e83f498a9c1c892cc8b3943f5ca45965722245f1446d42cff4d)
(k 0x226536eec7a1ab18bcbf1317ca5a4ec047297e259be7f04c6ae3744a5a7c96293))))
(b 89
(b 225
(k 0x14afd19c7f44d6716778d24f9125cba064e841e672546e9e89819e5f4944ece1c72553dfb3f14999aaea79fa9299e3f8db31135485e28e9f272892a9b532047f33e0f1f)
(b 209
(k 0x1cab959d1353c1e283d9e928996b8f8dc5adea7f16797a02495ca5f99c4fe4a2f307a4a9e90a6a292f18fd3480a0e909ca7aa6b31)
(k 0x86d24fd60ce544d0340481a9249a272f1f283a5f3120e5b9f23c6928e9cb4d)))
(k 0xa4a4b214b4f94d41e53a449223f8da1e4912259f0705298e0e828da80b94468ea3c94d59c1b448febf)))))
(b 167
(b 145
(b 168
(b 197
(k 0x6ccd5494c52d4752b4ed0b1658ed7cfd)
(k 0xa4a7357475454b45263e90d0c8d8a4d5d4390a26af8c0cde5a8ed6c1b5066c9525dcc447ef20e2452b8aa3c88254d0626e6f5bd5742e26176892451b1c55f42cdb4d))
(b 182
(k 0x1434dd575152d47d0129ec988e6faaea29fb4d)
(k 0xbaca51f0575bcb31d12b85a5a0cf1b2cd435d50b1fd2d8eafc4b4a94351b7c8166e74f03caa4b2c3a933f5bcfd8eb9457e5a7a88fa7f4d4e63a98aaf13)))
(b 153
(k 0x2871d2868da5a2774d50c33922598f34f8eafd2b15f8e8aa93ab7c750b4d531a6aaf13)
(b 129
(b 189
(k 0xae36d34813f53f262838798ea5a81a42450578dad249a5a988c69f8fe5acc54ae265308e91471a694331a7e89a06b329290a5698a0689a6e6f)
(k 0x9b9e51f3f50123e6caaaa4a03214b531137a6a86ababe07124481a6a92a195e3e2ef1b272b0a932b56d3b4c67f0713183a5a5d50b4b51b2766e2d2af95e3e57d314dc3fa6ed947e7f13))
(b 121
(k 0x4cd214b5294acb350c4f95228a5a9f90289867a44a12144ea04892ccfd2b8b4c4d7919790cc53f50cc72f)
(k 0x1072d2298cf72836a44792260e3fc7cbf22690a5a94889a04df27c60dca89af6909be3e097ae56337c7c97c851b2fcce41d2942d2114d1299fa5ae57c9e28596690a6a1233f42c8183c7caf37)))))
(b 179
(b 153
(k 0x29a4fc2d0d11d4f93d85a6ab315d3f5f229479859eabf16f9a9f24098aa0a6296a7a8ea5713)
(b 145
(k 0x23e89bc45991252a6a8ea42fd4ece54341032f3d4517ca76969392fc9f12293368b7a764fa1abb8dce52fd1227edf19c9f16c7f3c40b4e218882289b42b7496fa054b07)
(b 129
(k 0x1171f40d2f3e427f2f7c96244a3e78a1647c933e5eb1313956cda24d4a289f2081969b4389023ca965e0ae3f9749f2463e06d9c9ea62926f9102388f29d8ce4eac41b46ea1a3e3f93a33a967f07)
(k 0x5783a7ce5434f944c2cdfa9da5e729f28684e8a429267449724e9163f9760e87))))
(b 143
(b 175
(k 0x75c2d334e5030abbe4e14be5a9cd2470a169ccd50106d4b603210571b53b2260e7ca6e8fa1a78a073f)
(k 0x859c3374bc59e5a70a430d4cc4fe0e13b70a6e6d56d3327e96b8e42869d70116914e4259a3a9f9f21fc89204cd15ca93149183a1b1f))
(b 170
(b 197
(k 0x83c94fd20e369729bc7c18b2141cfd4e60286a56122448f33d137a9aef071ea759fab38fa7d130eb8f9fa90a26a913b29602930a5809d6998ce8e98abf)
(k 0x37c7ceb13d80a5a9daee092c850e66d34a98fab644d3559dd733089cd5674ddd655e0286a56bf))
(k 0x27e1659fcf40da87366669595296d36428fc051d40c2ee4fccca94363e7584957e95bad1f15b21d9a709533f899faf5))))))),
(b 136
(b 104
(b 85
(b 161
(k 0x1a6628d3e50b4851b04051b43a28468f5218aaac26a3d1545122632a48469561ad6d153c8e298cb40b4f22887ab0c7425b192083a3889a87a268da3a1695644869454794851b4d)
(b 165
(k 0x28b1949446c2c5363292aba8acb53145c25b4d3ca6321)
(k 0x9b9fb1b44cdb2ae4fd47485134dd3b136aba8f1b7096a97c1455cd62be890f479548b6236367e85b170d67ea8e54a360a9abd353f4c54746d153b8ab9452e15b34a353f42c5b3f51b8b868c156b0f)))
(b 97
(k 0x8ad34da5a8a2398f22e95c932347d8ba45d01134934950b3691a71)
(k 0x6d1ac932348103d4d8ee26835936fb474b516a4d36cf12ad0249846cf27da2a989ac934687d9b651474f112d708f27da3512a3)))
(b 108
(b 85
(k 0x8708245d62858da611c68a8da96a9a8149445a4a10e7da2caa2085a22d1b0828297c0b61eb1469e48b8a2c651528d1b42c93829c6478da69041632411f7153d50b46a4aa49ba89)
(k 0x1628d24c404fb45d31358694983ee5a8d4552544a8c872d412d468c62890e7d96a792a9151b43cc14e35ba4a8b))
(b 114
(b 82
(k 0x1fc3e49a0ff4382c7441d2e51a6a9084da2c9721e9a92a166d)
(k 0x653fc14e323c931178291b3ecda71a8ca69c6829f629afb4d830aec7f07dc64ae3f9b62a971053f94d4746717c839166d3e4f14d96a498bb3ec1b5366da3b053c5172d54675))
(b 90
(k 0x499ca6d4d171235351f69aa6cd2a49fc41032bed3631a923fa0297)
(k 0x42d070c2839b45108c9648b232a31b49b348e30552445cfeb1139368fe28a5c348aa498155f66d4e4db55d1751880a6c552347f5252e81)))))
(b 142
(b 97
(b 116
(k 0x154c22e9263aa85391fc96a329aa3aa6a729081551efb43d0d4e62a81)
(b 76
(k 0xfb2c4c55348127cc126c3f8839fd0f1c50b4d853676fb43cef434eb40e2aa5)
(k 0x4556250c5cfd43c5a9de7d94a89a528590b3ed4d4e62a14b0f384c181cb437dfa29aa14a51744d217da1e92974408778aafb3f52144d0d4954a3a912d3)))
(b 103
(b 161
(k 0x6d4be2a992ac8101a62a26d34ab6296a89040c54409e531968385367923c813f4daa5)
(k 0x4bceeef41c24b2d52982508136a53065b1b81976295fa55b84d320e369565da16819a69c9fa4546d2ad4b17))
(b 109
(k 0x26c0c790eb92aac10317589d6a134c3bc7f0aa87c0ce1969f6759a699092a065a4982047726cb5151e60608bc1d3246df6708e23ccb4d33f4fea5)
(b 184
(k 0x224ef40ce11b442d6287a2eab10f435564cbacd3)
(k 0x969330b1b54d096935420fb96a847f5d9a660912264da692ac4b5f60fb96a84aba4a2a699d6535194550d41d0f3ae26132b143d15284d33ae0655)))))
(b 109
(b 160
(b 92
(b 70
(k 0x12f2068da3a8ca82899548da1e989eb61082629ea4ed2b1051b8ad348a8fe36a3739)
(k 0x41205152648d840c650327aa6c6d294c51520820dd42941c931654a794e440e3611ba6a2ac54988641c412648b1445929b1b204fe55))
(b 82
(k 0x1326b0c5295561251aa64a59f9a621ca5a69fcdb28408781aad132574d4fcaa1341e8aa3089aab1142d1b64a236ab5351d52c5418d564b92d2054a499a6c1)
(k 0x22a81055cc58a329029934d4930434c3f8aa9cc55326d982a68ca40cdb116478ef155098428c554e502308c536c494a562abb1534d326d)))
(b 166
(b 64
(b 179
(k 0x5263a4d10e498c24ca3aab3c4bb07fa4a2e369268d28a83a3a92a2aa492f51d2b96a9446a1e52a2a7d982d3)
(b 184
(k 0x9fa644d2848ba7e6f9deab474499be71982d3)
(b 189
(k 0xfd8bb8c5463a9e9a6fb3c54b0ef78c3c14aef3056f314dba49a63ec5ad4a62ac268b0f0f9fa972d11ace9427188b6997611a6331c9fcb49952d4b15)
(k 0x22efb43cd347480a1a283495ad5321b3f3445ae92ef87a3b2d0d380a568ea2f15))))
(b 76
(b 104
(k 0x264ab454a352443e6af1304264fe608f2208b2478e21b638a651b3bcb41a482ae9e2388b28d)
(k 0x7908db165a78a2e9a89aa5ac542d5d41c828d2ac3bd154cb12b09a65d902628d3184f124c1a8c2978822c9273541d1a6927e8a9026298325))
(b 82
(k 0x250d28ea4a40982629348db4d3d05a1289a05b3d094fe608778d70f404db384c13ae4aab052a372d3f926096a5c8275e74d30bacb73aa51280b6376125c589a4eb24e7a8d)
(k 0x3bcc5454ab46c7f114d3304bb1c48111b69ada1a73d57487a372d454827589acb42866a8ea5e69db51b16558a5a69cf4d28d13f5098a609a725))))
(b 82
(b 184
(k 0x38c814745518c2d3046d04d77a0241cef369d699314d305a968fe1ac591c4771fcda1fd0169a94296027e81ad4a2fbbcf58b8c17590eab)
(k 0x810fb47916ab0b4d321c9724c2c49e9b49734d82309268d1464991a126392346b36817d028d2acfea5))
(k 0x6955a3c9724c8722c164455f69da5ac1384d2047c55f67eb04c249a342351e204fe708864b8d62c926a5))))
(b 103
(b 160
(b 177
(k 0x5548d385334b4c13f4305fa35916fb0989acaa86a5a549171501e49b2d34cab8ac9427ac1b851a3f91607952b853d4ce2a5a81e62a631fc77304752942aa342962a999b6631b)
(b 161
(k 0x1310a555a3aa0a5aaec54c12520d69f97a7a26f05526771b0613148d7081b4a349234c5454aa7e9194751523436a5271a268acb44f55d8aa6283b14f34d)
(k 0x4dc828e54150d4ce625a84de63154ccb53cc04674ac8b3f51b12d97a4a9b92d4de0aa4aa694a0683a667ea3a1830341d1d4a54d06dabc15155dc26e0e1e5371b62a94b9636e1)))
(b 166
(b 184
(k 0x34cab4b50b3bce3046ebb158ba569a9a66d)
(b 189
(k 0x3698a0ff1d4b54afb0339546d529271b52c2ecc23ca5a6983cc5cd34b4da11a554b54b150ce208f2b09153696e52a5a1f64b89c474b4c115c7719cab05)
(k 0xbd9fd4759d4906d51e5a14f96afab2abaa2a3b3b51e0ae14f4d313d989822350538c414d2529b4d38a96b17)))
(b 82
(b 184
(k 0x136fd44cdb4bd0d060cb4ab34d1941dde7a84ecfe71bbdfb1725a2a31777a4206d04d74a18a96b01)
(k 0xa39c32d3f53d41cef01b66aa57d84bbee2a2b66d205154065b2f34c1c72d558b23a9029e9822522aa951a14b2d3f51b3bc2055626c969fc3f16c771654a46912fb369a74d))
(k 0x42d05096cc69a3ba2a77c043067214b39415de85c5c7ea02528612dca5829128bb844696e415152369ab088f14d8a9fc8d1ad2d52912fb))))
(b 166
(k 0x20afd16cc711d408f246a6c639427e9765bcbc404db25)
(k 0x224b74daec1fcd2a51494d53d36a3a8aa5a8983962b013d41b5c6fd47517929e427f1945cb63c91a276b53f52b4bd173f850975174764a45c9f13b8aa0e8ba4a4da94daf9))))))⟩⟩,
⟨⟨(b 179
(b 99
(b 168
(k 0x4e44e91a369422cb21544f2b12445147cc505d526a2b4af2b8a422be89d253b9ca240dd2ed446d4e64a142631b481a4af2a5)
(b 147
k0
(b 182
(k 0x38d414d4a54951f524511b4894351d)
(b 119
(k 0x595663694a448bcd269a62c94d929258926289c64494a1d7792d55f9fc742263a2f3392d48157cc575cd4f1)
(k 0xeb23e75cfd5d2b46d08792a3a9ea7e499c2449e3132ba09327a9b251ea4996b3d9f856c95034755f4e54da49a55753947d492966ab3)))))
(b 198
(b 111
(b 113
(k 0xf13faac9f28c6722690a741e5163b8fe1d8ce89)
(k 0x7a9de34912ab2344b0f25991a9f28c9d08752c9a3b8d6448aa08f57525358791a1e25520469234894780153a5991a610f1899166913a8108d429661a9e4a693))
(k 0x59cfdea36c7c932fc2ccf24091a4e92128c46a7c908f2932767ae32d4e544c1254fd2cb32d5164ece1204ad5fbac496261ac5b2aca35fa42499ca599e289))
(b 88
(b 95
(k 0x24a6d5242427129966449e272a941b8b63f91e02e4d09cfd1ac9e4851d4d53d1147eacce522c8e167254a55b485172269fc747eab6aba97353c4a6b1)
(k 0x7594a51a969ea426313a2894a3681aca7131841b2e450a2d628709ebf562758c618a6d2251652a7ce5))
(b 209
(b 95
(k 0x4a415ab11b57e898a69e56644c94299c6a58da44a6e9dcf4e524a5fa629ea9672cd4a8a266ea42a483cc95495e54a37549485120f2a5524e12b4db07)
(k 0x1127f51ad4b91ac225465692214a6b2c4febf052b5cfe5682257e6747d3127546630bf33833afcd690a7c4ec7f394c6298d605cad14c509fcb50763599d6214b072449d3ad7287))
(b 66
(b 196
(k 0x274a32d49f47d350b545972b1bad5d08b47d6a56a7e1f9d62750e22cb91ac892c53f83)
(k 0x5342fcb3588a8a72dd75848afd4a71840ab459a949f52e931d0ebbc8a5a4a9614b79859e294cd4e510e5a94a4f89f2d5662764894a9f28cad5f9cb25))
(b 196
(k 0x6b58a7cf53147f0ab5c9122853952d624ea1c28c671e562b52ceb4aca26f3b149b2d2c4ead56293)
(b 192
(k 0x27c1b44f498969d87e24d3ea521cb547c676a2b2ab65964a089b491abfbcac45460f49)
(k 0x27689a7e5a83cac46d4993f490bccfd3ba8a7227d214e4eb38c89a4c742eb5b595719c89ba7f7363ceb2cd65a8a7614aad27cb547e9325))))))))
(b 155
(b 184
(b 197
(k 0x5d33a1c852047f588c6a10fd37a0e9d14b8f93a1668752d6271a2c2cdc64ea3e448bf1bd8a9b296ab87ec1d8342d3d44d4b58a4c9ca5ea586b3f56655902534935fa26a5)
(b 206
(k 0x22d4b28ea5a0e8982ea84931d566b1166e306ea8c795f8a4a8cab459424e89d52ce33f51f378379274b2d56689)
(b 170
(k 0x13bbcd2d5547ce3)
(k 0x157a4bd489a0e59ce431e734b10e5997e9eaae83a1f8708b7aa8252c2b6b659bd4b5a4912b893d5e4e3594dd576736313d5090a4e5124e8ea98a0629298d95032fd4a27491225c775))))
(b 180
(b 197
(k 0xe32c4a09362968b71a051f25ed1a9659a2e6ba768f9bc2275f15f78d2c3c8c2b35887e9329281853899ae63af21127f24c9b5f87940d66a5)
(b 203
(k 0x2aa52cec9c9131bc752fe6a98ac51f38c284c63a849ad5764394ac3849aec6f21d5b49)
(k 0x13db49c68fc2d493029ea5e89b2659aba7189aac4de8f85fcd50b2cce347d6b5122e9eaf215b995cc7544e92989bb39)))
(b 168
(k 0xa59fcc4a8aae52acaa6a5e99a7208bb3cd53f151d194a9fa7299cc693134f53b0a3ac6629ea66528abe1672544ad294bb4fe9317)
(k 0xa5aa2b189a7af138d755754d09cc5d4754ce39ea829dc2d0f40c21ea594a9893a99c0e268b85fd6c57d164e8f31343ca585a3f35))))
(b 173
(b 168
(b 202
(k 0xabb1c4fae4c31bcd7394930204c63f54d3f5c97e18d8ea50e543a96509764591ab114221c931fd4a48976468a1ce4c55e52f57d129b)
(k 0x5467f254dd4d4d44da269fcc42cb2590a722e4c79884ec954363d8140d794c463843d4c815c8fe49d5ea2a513172852d0e6d90843d2e6a3652540d394c67eb1054db36d59642163ab9b7252cea31f))
(b 192
(b 170
(k 0xb32fc8b045d2ea65fbad79)
(b 206
(k 0x3c444a2cc74bcfd11d52b94759fabf14b2108b3f64aa4a06b3)
(k 0x3acc33940d210a7a976d505219caec226a581a3a92a829896d294b124e433f1724985c9bce53197e44840d6640a2cbf7583ac4cfd4a49b2e4e54856375)))
(b 180
(k 0x50d1f1669caba79a1690a62a4a949d38c07f44dbb4b5251653d134dbac42e42899165fa7e5248b54d21a58499e76b4fdcab1)
(b 184
(b 204
(k 0x243414a579575494c51315b4bca57aa936318a599e690d44a5a430b)
(b 216
(k 0x49ae48b36c165cafd0635c8fe459d6589122849d2948926d0e4fd4c75912bf)
(k 0x2a294a3eab9d6a4859a7c9da0a8e4d2aeaeaea988e55265290ac62a76b56d4b58e8285df4a48eb4597e7ea4272a5eab)))
(k 0x3f6b6899e72129259a3e99a065fa5e9cbc531)))))
(b 170
(b 119
(b 195
(k 0x13faac754d5c5854cd7559cd94a53d45d1309f2849126dd6589260f26b5286122d793f51335)
(k 0x113295254752145c6d224fd0b34867ae30294d61ad373f8e8a3d2c9b92a267e835a6d7b3f41bd42489c24fd2d579abacc7))
(b 113
(k 0x274b124c089b1aa73d4d4de0f2895992690a6c1d76b9ea66898494c69aa26eba5a2e90ac68b)
(b 101
(k 0x9b47c8b3f52111f2c4eb378eb5ad165ad273d31d3b04ecdac53d5356053f9e94a75ccc9f80bb3575a2cb155d1f38e4a639b280a8278881a2c79224a538d1f54c10337a2dd73f8e8535c7014d6434b)
(k 0x55a2ca544c45a34db11375a4271a769b14d90a76a5a2627b2952d1317290a275710359cee7e93))))
(b 158
(b 197
(b 95
(k 0x13db2ca54b30ea3a9a83c844e96650903250d92acfd929e24c5253c60ea5)
(k 0x63c9572a52cce34f48b3ac8981d66f9ea75134d8c23f96605192aac9d45ad40b931ca4b19ea5e9d84db8c4ecc25c93a35a2ca531cb19289dac4c722e0e9f))
(b 191
(k 0x544e347ceb12642916288eac50eb314f34864a8f9e283a1d17)
(k 0x121295492c4874ec92a529ca265291f26d0d90ad4eb20e89a428f98e434e34ec436928ba94c73ad7f5706392843c7d3e49858a7ca538c93909e74b)))
(b 182
(k 0x9fc067a92ccc1133f9e9628691692936aba7d1d0498c36352dcab504da97019e91e8e94abf)
(k 0x1e62d41e4c5134b345a5e9f294b111248a724089b5298abf9fc945f88b27d034bcb95748714b5594a4483c9ad034d8febf9f9e71d24ce5))))))),
(b 113
(b 170
(b 112
(k 0x224973948b38ceb1639c926998f213d3c93b3f4d45a9b0766391271a3e72839a74931d5366b847696eb47d16911635b64a78a3aa59ca3f9aea5)
(k 0x2c73f4da429d364c713d2c53a489b263c4c8a93d92a529aa3a9f84954b3b485294fd354eb943ae7a2429d37497316666c9ca25c91274ddb183490e9d092d4d3d759c691366968b))
(b 176
(b 197
(k 0x4360e972c47f294c708924e0e63a44e505b438c62247924c651c5366bacc43a729296634855a246147d226296e8b)
(b 215
(k 0x79728c245a5ca3136cf294459ca9105d98526176dd4d9ae48916b3)
(k 0x31d0d4ece5226498e63f9460e64d927ab57cd759d441cd66728fe51aec4b966639165194a48ccc2d90e48916599ca0b375a4d774b)))
(b 158
(b 112
(k 0xc33b1e49110e318a518e7e5da6689b1ca3092a7b3f48a2c9ea4a55d3b24d339aa429b)
(k 0x4d64b4f4ed369d09d2467e8b31d0d1339aa2e122d945d0d5253d11fa99c638e7626c967f071e6a4a668b9e21e4a5244d922cb19fc4c33d3645a4a27a9b1848b2953b21))
(k 0x5993b0722d4b0eb459ae9493733030a5db21d66126ca54e9672113a6b8c64b922598b308fa84b31698a98a528c9ca90a753612261136819229d2cd173f))))
(b 101
(b 191
(b 176
(k 0x4ccec9329427703295466b2cc41d3b369e24fd226989fd754ab93ac5c9666e922bc9d68198a9b0878396e9d94a48b1ca6a4a36a0623eb95b9a6598871746d45d228b)
(k 0x48c1c6c967174a413ab9439764d96f2108b43a7a9f89a5589d916874ec941d7355989da9b4b92a3e14da5c94c5908b2cd5194fd174844ed1745c7c13a8b92a2e4dbae7b0b))
(b 203
(b 176
(b 94
(k 0xda8191e7e229441d69dcfd1672c2c262473691a69a6447d72459d66991a87)
(k 0xa324a59a2c930b35890a618862146d1e4995c8369ad1f18516870795997281946678d933c794c4264635c8d68b3691ab71073c90a92a060d70b18d5321cdb59a62a5))
(b 170
(b 184
(k 0xe2144b309dd3c84dda6bac5e5537594a6d9627ea3b35091cc96650b0a584a1615794d69a62836cd4c554cc1584a19e9bb3b)
(k 0x1359ececf12c4e30a9b8e7b1f030a74b39e96e529b3210dd589229aa7e5ba06375032c4b9485d67194b1d))
(k 0x2329cc1c48a731d2dd03038a44639f8eb2504596d6e177392953a62c842ce6aa693a5ba3e5292221d3d2cc911d44d2ac47ceb43a764af5)))
(b 176
(b 94
(k 0xb5836b953d0156ce50f223f3d5c9b27096653d3b4f5177b0b65c90e298d645a2e72d8c2b7074ec7e7585a93)
(k 0x5acb1a7663af611eb3265728724c6c99e4283ca1c71598cf2ccdd30e721674d34e4a9b03ca066d5c83c9b59e468759e4971849359adc369b27292e24cb914d531ad5f25d66a5))
(b 158
(k 0xa6b652f13b2533cf105ca1d3aa69e25dc1c4293a459266686f22c6b24d225bcf413b4891ccd17c9b2dd16529621224ecf525185722449b2c526b3)
(b 146
(k 0x3ca944e52259a6c6302fc953a5b9664d88d4f51d274d348a2c1853a4c9665b89d166ae974d32052229a92c1d2f484d90f31d34d4ab9)
(k 0x245669b22c47d66928fd3ae7a58ce52127a4e916c524224afd25cb1599169d9ca931fa909caa5))))))
(b 95
(b 197
(b 176
(b 153
(k 0xdd17126ca590b64c340c911166182ea1c916c9c33d282709222246d184914f5b23c89121d16b3)
(b 104
(k 0x81ae45ca1441d724ca44e5374396e69db641e4da7891aaa9b2b3)
(b 111
(k 0x214551e48f52c8b2cc429b2679661674d3c89d8bd0d2e4aa870615d9664c9569ea4aad)
(k 0x15d81a45394954d0b35c8f22beb32e536668a12acb348916892dc2e483c34b361d6b1f8a635ae62648b2cc21d163694e7697))))
(b 170
(b 153
(k 0xe181aaa4d9729daf290c745964213b652ad3b475791ae972508b4e90e489425b9362448b17cb726d673d)
(k 0x1fb354749ca9b3d26ead97272d5c8ea4a47a2649696909ca2cd2109d9ea9a55a43257ed943f54b2ce4a8c94b8ea273b))
(b 184
(k 0x284a53c9fa6c916599742cd12458c63a902348c2ab0979d84dcf54b7582cb14792cd4a9d)
(k 0x16bb6c8531575551b27ea2e9da9645a6297cd47899e9893a6cc1c1d70d51e423484e9d721a6a5e898a3a1b219cac25b9233d))))
(b 146
(k 0x52d19075a769aa3a87214a51531567525170b3a4a4a4ec1c5349b2de42aea924eca33ae2f3d)
(b 176
(k 0x2e480a6ab2a5ea545c08e8b26d0e8bbac41d3d3ae2ebc9b33b)
(k 0x52a7426a9d52d44752766ca0e9a9e2a4a1d3d2ec13d4da74b390a7662a2eeb14b43a42c385ca8c9b52eae52d673f4b33648b8db3d9d88b4d4dd3cd034a444d3d52d3b2545dd70b))))
(b 176
(k 0x4485e57af6b325d3b33cd70918395e5293210744d5cd347d3b59b1c6114b358da4b9c68f9a66ba2c22cb34b9325294b4dd8d31c31e0ea6cfc59a3d253689bcfd6547d3b55838cf2b322d4b185a6b9)
(b 158
(b 112
(k 0x296426b34d1f4ed132269b04735a2c318ba4292254c792a863308e2b9)
(k 0x294855cc9492986915544bb3c6127a83a2635caf26ca590a2ed90b6cd642226893ac75c84a538c9b92892cfd311e713604e3839256053b44ce31354da76eb9e9a69d))
(b 170
(k 0x14b48a74b32dcb6a942e6aef1534c509ad2efa558bcd2cc5a6c94245d65c92e71a4a9da728b831c3aa6a758b3d)
(k 0x26c2e7029ca2e819ae62cf41fb2f4594a4c9660aedb57797a7afd5cc944953a8c8e6359ae09d90c95195248f2657307)))))))⟩,
⟨(b 159
(b 175
(b 124
(k 0x9abfd2921a3d952478c678a4ead09f965c64e96345b1c1fe95227329ea5a589214f52dab8b140cf1a0c6c599fe4593f434b19e81e55721245e2f5)
(b 142
(k 0x4a94c8931cc322c46ebe9683fa849d7fa82692ac6888dcbccf7f9d24498e91)
(b 160
(k 0x5bc74a7e46ab48b28274b3c2367f1b4a4c7)
(b 196
(b 130
(k 0x524f546d633bcf12351513b352cc788ba5991a4e912e9044a74ab6895245a3658c8463952928be599e33f)
(b 94
(k 0x58d1b4dd293d42aec75be5a93a3658d5746deb491638a9a27f9d25dd413d637530a922d8e50a360bed131d0d3c5eb3f)
(k 0x449f4ab061719420899fb8cc37aa36b3354b7254690be3da36308fe4945f9091e0fed563a5212a6f1fc712048f31c7b568ff4fcd2434d531cb12ac90a72c0aa2b0a25ea9d)))
(b 115
(k 0x3c847ab47d29cf5489a63f95e43912d138c495ea718d2408be5398e9d2ccf108f3e8d28199e559154fd2d3fd353a5228b135348611fc8720d5a95)
(k 0xfaa1234952b4a3142cf2248b0546bed19a9c69f9d27a9393bce938cf54fe4a9d09fc95c674acc24f355051b8196667a72749ea61))))))
(b 182
(b 130
(k 0x8aa34ff22aab2c49d10d3e91a459125985f3fd114e9633d)
(k 0x1271129e8c25591ab34ec17d499ea4b0d2365592d2b4a14f49ea76a2a5aacc6cc786a6e738f14f4a32248d16b93accab8ac65113fc0c2ab56a7a639128299206156a549d1bcb130caf22ca731dfedd))
(b 196
(b 176
(k 0x2aca1186b39f2929e5350a9aba7693a363d67e77acc0b96ad5d1b2b363a9a7e911354895650966cf)
(b 164
(k 0x692458e55942dd4a51b54cf50d1509864084fde28d97ccb48916588b11f53acf)
(k 0x3d67f293e5255452d1297cc9c514e98caceef0a4d1d7759d3733d398c9ea929f228b194e56959c6c244cfa2aa22ac9d235ea599aa149a2c64cf4dcb33d5518d9c711)))
(b 189
(b 164
(k 0x5265b372932932ca4c6d530aad2535495225093acf2a2cc98e968d13bd3b9baa68db744a60a8da76f9)
(b 176
(k 0xc75151b2dcab0b1d4d5ac09a2aac64aabe426b6d8c9567cb3d25)
(b 167
(k 0xb0a5a8dbe45a561169aaacab0ac73746d419699e048cb5565098f55156dd344c9a2c0c173452c6aa941b0a932d32e0674853aa50d46ccb28c8b325f329)
(k 0x33e72ef74acf194949a945102a29569b942b09164a9a694cb5357799ea9830b456ecb63703))))
(b 112
(b 176
(k 0x2a64f530c2739ea46cfcef29a2a71939cfa3299e50d6439a3673a760ee61224e7548834583eaa4ab5c9df67)
(k 0xfa7782ca4ad46c4a60aa29e3194d52533ce73d428ac9719293e5355160a3c5598d9a703))
(b 105
(b 210
(k 0x13545553119469ba948ff2759e7aaa653254a10f18193a7f99ed70509fdf26795738cef46e06929ba3748b3bca95eccf46d537f850be4cf54e2a77)
(k 0x274f1139235413fbe4c909d3e4ee67c44f54942e59eff0897ca32a995692c54689fe27f054558e26aa0a4e772aca17791554e3703))
(k 0x13f415535dcff3bc4892a6399e6525a9f9fe9d9df0d08daef053fa1ab1881a54af15e911f45533d721230333dde77)))))))
(b 155
(b 189
(b 164
(k 0x489033d3448b55525324c705f1dd979ba524dcc74d4ab5bd728d91b31d930311e4e9565089ec6ca74a97a68916dd0531dd1e1bc9d28502558b72ad16cf)
(b 171
(k 0x27b114b467ada5589bc650396add250a93790e478ee488e63093a9289535c971cc8121c25496399dc8f74ab4b7a36a2a0ac9)
(k 0x1b31b095465ae6eab4c931c34d0e8d92d31d491f51b2ad6e50847a6a61284d72dc969f4b3494953c4ab5682066a4ea4aa2b1c952ad1b64c0c18e9730a6231d376c897679034dd926ea5305)))
(b 164
(k 0xa49d245c34d72c4c93743b9ae8d8c76ea9c434fa9a93a6e962509564acf431e0621cbd58956539a24a82049756d24b13d4c7324d38691713)
(b 174
(k 0x4d4b3b3a9669a53033a50b33c4961a64a16b099f1346cf503d5530da4a173d)
(b 124
(k 0xa3a167710353b1d3b39cad46cf50a98ea6e7aa4a8595a5ea37134f4969ce45a3663892cb551899ea59a0b0d)
(k 0x5f57a16a0a8f3d44d034546b92d44c0de919ea26e946cb30de5985de7aad92f49514732cd713e9572586a06ad4d54d41412d22e871933cf15351542e9692850b654e8d905475254d626b7)))))
(b 151
(b 168
(b 179
(k 0x225652c4bd2bc772d29e9730d1665b922a4a2ad7)
(b 184
(k 0x2b43258e5ca669dbd4d152c275c7214b40eec79f96e648892b4771cd432dea70b)
(k 0x18f0bbbcfc525153ea16d946521122cf414f917a1e53711a912c4b38589ea92f54b41fd8e9da1a5e9670ba1a42c9)))
(b 167
(k 0x4345ea42478f186a3ab72c41176b43696aba365e863d1d1b43642c92420fef93258e559228e896a2d2186966d5)
(b 170
(k 0x48bd448b254d4949d0913d5925ba368ca4a4ea2c64c842cb1b789aa8ea9a10d9ebd51d64a4a2f6a690accdd)
(k 0x354d75ad3b22d1b2c4bd09e815a7dbba4f3d3c51d9c939476873f122599f290d5dea71a5a484f98da4b0d))))
(k 0xd91cc970976ca1b2f25440d8e398ee09f5c902912759e4abfc275291dd525ca6e8691363b5411ab77c92a254ff40d3a7893e679b259903185074b54f3fc33de2a48eeb929a96c65231b)))),
(b 89
(b 147
(b 168
(k 0x5353f14939d1d6714d98d5c49692a6ac2a889798d8c5993abca62a4d2d1f0dd90a3eb0a3aa4961526722cd4d1b51f18b9fac289a764b53)
(b 176
k0
(b 180
(k 0x28edd125a3a6e9ca95315055152c892265c96667ac44b963492971f38d3f)
(k 0xb9cbc5754752dfa8985b54afd52ee698a92aba3f3516616352bf497a69572c52f5254d505568f8a99faa5d9424d2f572a31f2a6a3a9a79b8d3b25))))
(b 203
(b 115
(k 0xa6d5d7731c4969b473c4d32ad1d2cb2f13f759e698aba8a9a6979e2a49498e8266daeb204b12cd4934c58bf4cf9adac5766a69a928e9e645a3e55d4983875d1d7762d1f1e685aba83d5e4b53)
(b 91
(k 0x153089a85b23694d4e52559a06b13749d0a7cd5314fd7754d476ca1626b9d2cd498ea062a69d2ac35956b327e4aeb)
(k 0x23afd2a9566daeec1a9439a8e9a9669faeeeb55c05f77b5aa6a38eb0b36c98621a6265d5b6b41d5335ac43594a4ea9e3f94753e3e56859c0da6c7)))
(b 115
(b 189
(k 0x2ba5962cb34844fcc231a5d631215764a8a9568eb8c1664a78a3b4907ed26d6a1b1613b8f184b3a9ace98ac6d3)
(b 168
(k 0x29291274c7092d8f36999634709ce05669f9222b46d92a664ca0647c5e6aeb2a732540d3b53)
(b 175
(k 0x17b9ad3d4163d5159d634ccf30f3929e3571e23034948423316d66b98e58d1c8eaea9c9ea85aae8aa4a47525b1d4d3f)
(k 0xf109aa764aa6a3a75864d3b253c51da9a86129c9bc54d574f5b3a2ab30b36c8ba5593a14d4edad6351e6269a925954752535545635742768f5334cfd92a3321))))
(b 163
(k 0x46525a4a9a8eb0628e7f54d5d5dca54cc26ed6939aacc293534c5438e81b2a5b5d3d4323eb2d4e6b21292c5aee4dae6399167188624aa5525ae5253350d3f62d7338d272f)
(b 123
(k 0x9ae2d4fb5a868eaee8faf655db15dd4fa9accb5a4b214bcd717ba4a3eab8c5d5c6b53c24a9d18cff1f4cca535ea70726a23533296929faaf13)
(b 99
(k 0x24299b6d6344ca8a872f04b94ba94ce6a69a3a20f3392d4c4d6268383fbad6661916218275ba598fe67c1c2752f13a9dec4c8fe6198a6e92e4d5214e83cc9519535154751f599176b)
(k 0x51d1f24289bace304ec1dc613590d3dd64b8eb89d4cd71194ba2a6e9b298a9a909214fd4947e3a13b13534d9244b32de6a0a8cd5d713574e35251f29a368a3bad3b214be4b6b)))))))
(b 95
(b 147
(k 0x4854a6d2350b2acae8ba4b96226957254542cd4b1d2ec4ba4a4847ea7f254bd1952a629d)
(b 163
(k 0x24a2c56750d519aa9a4a692b309952a62c0a934b26a52a92a6a532138c125a8a9543b2aba718ea5d8f1476932f)
(b 203
(k 0x4fd214c706eb29498a7f1d3c5074bd355242e54a4582dab76cc8525375335253575dac4c94ab103760d4a56818d664ca94e32c6be06ea597890d342650b4ea9a5dcd43752290a929fc75d66b)
(b 211
(k 0x20f3f48420f3f4ba42bb94c476936b27eb109fc752553566b392583a422b4a538cd92765e6b11d41d2f9f91d41d2fa49ba9b)
(b 219
(k 0x1d6a4c4d674c55d12f2f23a5295b212429293278a3a97875cd51d50cf12b5669b1258196e48921167354fdd6449c68b)
(k 0x1d69794c50dd68e9c697a6c8b107264b322e8ec1a2611da1a26eb41d5f4d9af7b))))))
(b 71
(b 99
(b 175
(k 0xa4bc53137525474d33ac52a2b031259fa6a699d69d)
(k 0x83916a1acc9d0996793a4590cad13fb5a66759574cce334d21c59ca2ccf1454e5494c3b19ac92a0e818839c67947c8522c975992f2cc3c91240c1d3ab9))
(b 104
(k 0x41d3a8eb9413a992ccee2d8e61b9b2c71034c92e72a0e0eef127c972656628e6f4c4f30f2b3264d73950a04159a5e7727ce52640793259a5d3ab9)
(k 0x1ace5041e7e814b93259ae51331cd70eb898fe35835b4d8eb19ae06d81a64af099408de8fa754934d72ad)))
(b 77
(b 99
(b 215
(k 0x911746d234bb34cf14642c6265c8dacf055b39fa5c91656acc90a0e408da5d9a69d)
(k 0x25f5b1499784ec869f6b0b9b595a8fb175312245a3e6788fc1cfe47c9d05c8b5ca62569d622ceb89dec1ad661d7134e98a1b49d34d7333))
(b 115
(k 0x99274854d54934c1c69d34d1d9f9ca9aa16912241dcaa428fe44885274c1154ad1f82fa634b4cc78d8ca228f254761640cb34c532a5)
(b 91
(k 0x8f896a4a7e92dad63166819d68989992a934b092c7d53a7a266bdec97a3a72a92153599af3f524e58f913495155351d1254e9b281a9298a2aa6d2dd691)
(k 0x39922a5bf48f27d132b46b0b37e85b2742169d266bead27cfd1ce96259cab1))))
(b 109
k0
(b 101
(b 115
(k 0x8109fd349d38a44204da488f24e9530b60ea53c4d306d92a3a83932999e2629a69b)
(k 0x1164cac620ecf22d36431cd2f2ccb7294b13947296e528e647cb745845accc333c674d9634f18e458e529726259362ce6610b45932912de9622a59a6c8b276c66b))
(k 0x27411f3f528fe4492ec72ec59836219ca9083c92f634ccb319e269b1633a8a994513488fe409565d96e8b)))))))⟩⟩⟩,
⟨⟨⟨(b 159
(b 109
(b 107
(k 0x12d3fc3e95e5993a6090a4dbe426d326093a54cfa4392a1ea9b1255fe1a89a32531beee15c5b21c6f13a8ca06379ba769666b1c6be05b38c3465a3830b1d1945503132b33b4eed3)
(b 131
(b 81
(k 0x1a6871f2719a674a16908c4990994792a509c67304aafda67193b19)
(k 0x10e4fb4cab13e5090f4715610e50b4cab2746daf9f2719ac1ad0219d32298ae9b095889c64c835d2536a70e3a08da329560da732ad324da1a408ab4f50339ced375130abd0c64a28f))
(b 119
(k 0x142872549927c29cec3b25a8ca2aa88a1244958584892ad3134ff1f46d439ac42ca63bbf4509224ca8a5993f0d)
(b 89
(b 171
(k 0x14774be4dd484b9a9e8596a7e91e9681b2c4431aebf7b07792818563771dc5b14e7a358495062b16c6b3b5034df1e3e4fdafa266869f4b)
(k 0x86774ec8f0233153bb4cf92758f1b696719ac328ee35abefd2c435835a3c7da0869c5513329535dc2f29881a64b31ac9d16d213f4eec7))
(k 0x23c1452a4e9d28582acc25147d2c275a70d11e50922c711151d2b2982ef4b0d94c3b86abe7e8711bc652149d4858e216b313257484ed305369f)))))
(b 101
(b 151
(k 0x4348954cc710b3fa6c2adca7ea068696a638bc27a89536167cddc9681f556638bc34c6d3f9129b8a9fa81d7c455127c93636a066988663a1a8f)
(b 123
(k 0x369aa9929c9b2069e9527ea4a8ca448893644aa28187686946244dd15c792149d18467548456de82d1ca67d)
(k 0x36a549b29c369023caad3d3fc8f2748aa324667a86a0a4e8b3699fe8512b889faf5055b4d063eabe32a1a43489478a9c650341481ddcfd434a60aed3494892141f492f93f4d94d94ea1)))
(b 93
(b 113
(k 0x344a2b2886774ecb131c41194b792b41119699221cae744d3a8922a89a3288886399f2829620f276c55132451172aac44d130d)
(b 119
(k 0x359bc871a48903a9dd36b33d44b60a85a068aa8e25a89739eaab29ccf0871dc3b40da6268ca24ad340cff4f4cf3e53625b15414f931435c0d561f3054f61aa1)
(k 0x8cb1d03434f93b414e822d8733e46939d034651324a8ca267555b44868a59dd6514d3b13b85a2a891ce899f281a229b27b0d59844a1a991d42ccea9b589a287)))
(b 85
(b 213
(k 0x1f244abca12c414245589329b344156a1359621fe9d63ad4455364a96abf25a2a6c71dca127a8aa069b375a611359a6d622ce90c652b444a99eb13374ed3f512a9)
(b 221
(b 105
(k 0x1192fc2332d82912899f2d14ac31d3a4c8965587e339224d942a9)
(b 81
(k 0x68ad420a694c88cc15153e9daa914ce51054c9663f5524896abf)
(k 0x13291a26a94dcd12fc55912b53f42a6867ea5682a6e688e52a56b77025b956a7e90e5f8a12cc4b2fcab29a0a13a4b1320ae3b44aa58f47)))
(k 0x2654b284b121658a6d0529d2b394770aba585e05b29d2d4e95a8ebf0ee415454a4cf54ce953942d107788ae68ca2a4451991a2682844c2d13113471f50508920936a71664c896829dd8ea9)))
(b 213
(k 0xc72cc9d2244aad4732fc0bd8e35a8cab0ee27b0d4651540da61258aa7ac7464fd44a76a9039a249d214955494618e51c3477224952a50eb1)
(k 0x10d58946872ac1a68963a4651aa4146b163a4655907473945797e55a0a58815d2cb148ca3549dc246227c81fc4d19455524660aa99c6a7))))))
(b 151
(b 154
(k 0x1533f49b23c47a469a9bf034854728f05023e2a7d7c962828972c5053e5560ada5c94b13e5056984aa9e8723cb52ad3f27caf2267b0d)
(b 119
(k 0x9fb1e2848ea327cc15250aeab5252ccf64c9424da7e35c0d1eaf9fb3b0a143a4a7e9ea2ae16e51f21f25d1b4d34b67227cad23e4a55a070d)
(b 134
(k 0x1533bd2c8f42c2cd36589218584d962ad27e3afd0b159c14ba87cab47942c8f9ea42988699f29915d7ca92b34864b0d)
(k 0x31c7d15385a2ab3216e54850d0f98e8da3ea76a49c696a4269a3251d15153474fa559a65893a38d4759c0cf508eace8e5967655936a9c2d2108f455f30d92ab505))))
(b 147
(b 164
(k 0x50c1d490879e97aaac4c2f58e9b9ea86c952912986bb447a265a93e50b744398e5e9569493247aba5a84a50f0d2fd42f9)
(k 0x753e4fd41d0b4343d5fa9f3444da0e10d7aafe874a5f2679b26ea3311094cfcf5284465c67ca7dfa4799e8aa22bf20e26f152ae1a69a5aed))
(b 99
k0
(b 163
(k 0x5f9bd2327a1424ea0df295a46ad1fc9f049a7d5f37d7e232774752356a9c142f96a93d2cced3450e34b2613d929db3b4649d3442bb074ed214d64a9cb8c585194351d6fbe44c9dad33fd5abd31cb1)
(b 171
(k 0x23d2256c4411ebfa297a1774397a991395094649a0c4c53283a72509dc4956663a2267a8a9ca3d5a94be50517a559ba9f91ea2a9e4b855a5e7aed)
(k 0xad7cabe44a9c292ad7cb1c04ed258ead7c9dabd17a18ebd23d3b475aa81a46126bd29ddb05))))))),
(b 112
(b 204
(b 62
(k 0x1f68b1aceb3950f05737d368796b4309f459be568458fd367111f72845bee76871054f8977da266fac45e5f695a0aef)
(k 0x6d84904fb3accf3e5052c42a2fb36a0a7cb029f9d6439e4604b220a4418e72908821080bb69c8bed3f1c8863233f4a56937c397c9c454686438d6a5a563889b1c6b63b87dcd5de89))
(b 192
(b 212
(k 0x20641268bb9d2946d06d109640e54a072a51349735a06679c49111b849de439be2776726c8b28c4f2d5f68c8bcca47f2d44d33c5b49f694660a51)
(b 220
(k 0x9b4ec8b9fc251f264df3bc266725aad24585ace67e6fc14359165a8e2fb)
(k 0x11bbbc25055e56322446eae8faa2bca2636a067596a2a2ef2d45acfcd724c9dc6e12256a1da53f2be28a6e4cde54f8293b46d573ad1f2255b0979db5c44ad5f77d)))
(b 212
(b 195
(k 0xb2fb42581051318b2529221d40c18d323c8e20e27d944994b9067c94a4d1b4c0c1cab)
(k 0x1535151946d4f52d074fc58abe3e6a6c0aeeb5a0a758a54862f371177c9de828e32f1091354a788dac08869f73758838935d65597956d375b58145cef4660b29))
(b 200
(k 0x9b9c61a7daa76d24294a569fa1e20b374ae1aa9df51f20a9fae2a9a5f07)
(b 206
(k 0x19d13786a5284a5ef13ad0747d3b2ac4a53947d2f2acf9268891360f6d0c0c1e6e20e86a967e3ae568f93f4e54326f1b22cef3032b2571f8b8ad8b4e554d214ad3f08f86e4295bee777d)
(k 0x1c9c49907160473289344124427e71b6841165e2489128388dc5d3f6050f0994fee622e898396a48d5c424e22c8da44cec9dc7c1acb2269123b8c6368ba57c9918ce305bece4ab))))))
(b 130
(b 167
(b 212
(k 0xa3314dc96a7eafa133b53d433c496a7f351de96cbc2877390a524a66e097b9bee6317)
(k 0xa196a9bca44eeaea9a2f3147d4f1318ba5e9ba7690da54b1295dd3b4beda2452d2246dbece429f7d869f697a6e78d145e67e5aa2ea5a6e90b2298a36968b1db52d2652f4251b1b6d335))
(b 160
(k 0x3ed3f4bce543529060cf53ec08cad74f12ac5521ea317)
(k 0x5555d45454e54d04f62e5f2d61a7da5d034d42fe2e534972dc9b224ab28e12689de13f7328d372255f52df73b276b4a6278a5297a069acb446e6a2f69dac677c5d2b2434d4fd457da5a78a1f1f)))
(b 103
(b 177
(b 211
(k 0x1355a5371739baae97963513bd810abc34f9a8976549f73d03598ede829de7dcec6ae7a7dafa98a0a9aa532d)
(b 206
(k 0x529546d1c242b04992a44f5825fa5e4edc29693e789e489)
(k 0x1b6d2c109998a6e91048cee36779be96b033d2a5390bf4ee629ba7a95a1a44a5f532569ca3eb6a0608954d4d354b662868fb61d1b625812267b57)))
(b 161
(k 0x25b0529681a568fa36778a8e556996cd43bcc696cbc5b535819de9ea9a96a564ad03184ef2c4c10919aa9a609b6ba90ae73b)
(b 169
(k 0x1231b40c5125c891b4bb1055da3694a6a4cac45455b44d4b9aa5eef)
(k 0x1052648da1a7ca064ed5f44d4d56d2d15d4b54d9daee94a1b3782a5ee12c44f4e58d952959f22c73554d3746d4b55d2f82c7cef))))
(b 109
(b 94
(k 0x1f62f41d0f3bd4b40c45bac8f9f66f9268792e818499e54b2951f96cfd0d12d258a6419168f91f2955205a53499d717296b992e8fa5a759f735)
(b 76
(b 211
(k 0x7f20d0f434d135cb126c97bbc38a2e93)
(k 0xeb95a3f354a54d46d1707db7cae84a2e49cec425263090e689f78f3bc5b65a6b9dc3ed164da1a4bdde389a28b8479857e4325625a0686a2e2fd0f3ed164d8fb45ddec1))
(b 166
(k 0xb103d2d151208a2c0a5b3d13b9e93b4b66aa2a7e979844ed3528b02a2a5e85)
(k 0x8142437ca9179df1f2127dac47dbac17e8f8ba1e2336d4c5f72d1698babe6fa9aa99d687be494a7629afb43d0795a5e14a715352d3e4f19f8b6ceceb6754d3c4ef4b66b13))))
(b 136
(b 94
(k 0x136970a23290e25b353592638a7d1706bc08c249aac2629cc5e0a0af3545d398f835d2d1f4d49322c7f75aa421ea9424fb21d2d358e255926a5)
(k 0x3938a943d1e48b014891842514a359164d90a6d2a42fe0a4b81751228cd4408d2289354a4988da7654a7e729a454442209f6548727916996985567f))
(b 94
(b 188
(k 0x25e9da2f6d15f83a77694a42967697a535d272c0ad34d16d9c96d2d6d28cb32819f735)
(k 0xa52a446d064f9167d9360c2cd60a86965522f2fa36a9a7c8d24ba624ca52710afcfe6a9ba3683a5f0314a49a7e4589c9655317))
(k 0x1f69b22c930a582a1a8b9f76d1fd2b09b52a9b132d42bb3f9da6b03)))))))⟩,
⟨(b 168
(b 104
(b 86
(k 0x4e4914d5594b46065ab8ad2aca3692c0c790ee0ae291fcf241922369435e4913380d8af2d31c6b1346337d5b49)
(b 76
(k 0x1355a53121d4d46c81922a48f298cb5251265686243a4a988d25253119d23393ed0b)
(b 166
(k 0x5a4fea110498ad2a491ac0a4418cce5a9f627e9add44be1e8dd145c67e9acb4ee692d225f0f2571ba287993b9996a629aa4a71)
(k 0x16689a4a79a24ad262929e419571b0b228e92544e621fcad1e6924ad254bc3716ca12449c87795a6697922f3bc9141611e6ae7f16ca3246567ea2606787a249115797a5679a485268a9cc5e62f1))))
(b 90
(b 99
(k 0x52429236c3e7240a1d010f2458ce92a02b52444ae1e8d9fa98a86fb)
(b 103
(k 0x57b3cbcbf3f4b519c5f0814ea2e98a2636d5c8b)
(k 0x1e46d8ba1e798a193cf311343a376722cfd27aa4aa2abc5d66930599dd263f81e562434397e5d821cc2b13390205f37cfd16a103bcd431594de0c6c5234879e8249bd023c9769d)))
(b 111
(b 102
(k 0x6746c438fea393a10e40d5cce45c3c89833c6d2544cad57e7e7eb3495a7e8dbec56d25524fd9f902087abdce2655c874e50b4b5612355b17)
(b 92
(k 0x7f0355693a4584f62f61989a4290ad2485281236669f6959e60bf61524298ba1e6104f4e8da1b8a5d5d1b08b8fc8649d855a7110b4990279)
(k 0x2172b496aea6936792ae81144692a4a30818b8459c48146d259a9261bc3d50ba6915311a4813ca74c5)))
(b 167
(k 0x9d20c9344cb328c9b2448b20443e92a1a62b51b4498da40b3422e924e8a19895317)
(k 0x1bc91226318ee3791656a84b513da5a728b9765aa3479046b7d5a459264d4794e96a48936811f68b93621ca326d66030ce55a4da349152c7924e5a6d)))))
(b 184
(b 177
(k 0x89aba879fa969b41397eced7e8fa929694989a04112bf2cc1e56757275495887ac4e3e96d44b9a5a8092d4e5018f93f47d392246d4edfb3d0b32fe1a17ea54f452acc8b275fae3)
(b 129
(k 0x52c4d2f404fd)
(b 113
(k 0x21af346d0351d010b32193aa496233a5a459c70f0b3869e685a6b1f)
(b 201
(b 89
(k 0x2030b0f2599c67e9624e9170f44c10ba5acd0f3c8cef327e45a9297829bce267ea6b1f)
(k 0x4b51f11f85a1e6f20c529465492658c4c20d4a58a3e7192251accbf1e613f5f9e48b2c5353f4e3524f32761e2cd2f3f54b8f9dc3f63e8794a26b1f22d4938e5e142b12957e67))
(b 209
(k 0x1265fc353340d2b4f51b47c29567010a5bce1a0dcad2761f2f0a547d2f36cc72fe1a9fa6a296027a92f2cd494d4f30812cd4a5fab51f2751387a1c1365fa948987a3e67)
(k 0x2cb0f4ed134bc85c7cdd52501))))))
(b 180
(b 161
(k 0x292814fc4b10d6f52cb54ec509465a936292a326d0289574a58ea47d494c53b4ae9a44cad2d636b104ed7e5e46d0340946a596ae309a9665f966c27188138e929f89aa74ad4fc813f606a5)
(b 189
(k 0x1376744d243394a2733545d518fbf4cd38c21d4b033cd2d0de3f86f519668997245a7e5f9264c5610a340953498b9360d6b31bc673f59b05)
(b 177
(k 0x292b34b4a538ccd44d052268fa622e70d9e9c739)
(b 129
(k 0x81acc6f9e6afc4cfd)
(b 201
(k 0x293399ec7cf343c29686828ee8f96a21f393f50e8dacc292988acdd878ae9fafc8f864e3f394fcbe4588fbcd0e5fa3713)
(k 0x87cfd490b38fa1a7ea2623f3f44d613745997e52d25314b4e387d9d0520a149a5ce51b3ce1e85a069e842e72b34f45ad779cc4e3eb5))))))
(b 188
(k 0x6d564a1a3efb17686a829aa9b132863c94209d48d5c891b6fa27244e14a132893285573d11b2ce9a9265a94b0f4057e2771b4d50b7da0aa5a2614b67143b5aae296cf0f52d1b44e5f03)
(b 170
(b 192
(k 0x9dbec1fdbe8794a379b65f94633d5d391e71b22caa82cdbeb12d42fd6a51a267a8d91652a7317414aa8f29ca0b13)
(k 0x45d33113a6aaf1f50d1b13b7da8280a7289a361264e9c616b5f28d13572353b46c8b8b855dba6f19ca3916c2a2679a1cb53ec5f58aa0ad2246724391659c5e3f3d))
(k 0x414528979860a58c5d494351b0afe16ae8da5ea8c4e62f112ba2a6286a3627e9d9e69792f719731b9e82af054ad7e4586955c873ecc5665492046d126a991640b8d5197a270f3366b03)))))),
(b 94
(b 92
(b 75
(k 0x45d013e4fb2cc4b60a83883a96624c9f259b8445c6e959f6598236bfbea9a29528be8a285c152d3d4eb14675bee6ad9)
(k 0x51a2c871cc832b49705e41916438e65f9fc9b166339c21595a39882a26371bd0b264b33ed365713f89a0e5188dcc5c285852cfc4bca683c6db21b27ca7a2ac6d1693))
(b 132
(k 0x8d9164f90e6fa3e5997ef908b44e7e6f845a4cbf294b38dc0c990ad6890e6f9464f97f011c27ca3e17ea327e63050a52a9360771bca6d126d5a27d16fb)
(b 156
(k 0x2370b47c41672c28a2aea5e8997e9aa37312d446e5e8997e2fd1b5996af9)
(b 76
(k 0x18c1e7a8c9f282a06ac9954d20ea6b7427cd95fa0e569723090e459f627d054f5327114b6c96e11f2d95c6b22c995195a578875c91c4092668a666f93e3790542c44e5aa1a628fbedb29b)
(b 68
(k 0x8b44d2f3d50b41cfb374386324588ebe51f22d6620f1f3ac8b23efb2951d6ed342a9d6459ea22df2718e33acfb3e5b21669b344b922e3f3d)
(k 0x416367cada654f483a065f9a2a120edd1332a94a2fdc2989165686895c6b2e4ee1052a95cb55187dcd53d2cc8da7250abaf92d4dd2ce7094a988d1414b5a1c0e3a3d))))))
(b 112
(b 104
(b 92
(k 0xb4c6c6b)
(b 76
(k 0x4642e4626e8421c8522c9333650b1dc5938d349940c18c9a1f95a6c8b35d)
(k 0x42dba712147f464592dc64579449321e8ca8588dd0e062ec755d13944a32569322abc415b5d389125c9362d30322636d3)))
(b 184
(k 0x13f1b60290a568dd35032647ca3657a024cb4cf5)
(b 114
(k 0x2ea1c850f182a0615b3d36916992328d)
(b 194
(k 0x1c4a1bc96b053648d20a30a7e9bbe53d41c17542208b21a6f94151246c64dd)
(b 204
(b 64
(k 0x47d011b489234eb0891c5362f31f5094646becf10e25091b05)
(k 0x58b651a5096a4398446d368909f21cc2578da4d96a2c89b25c871366d184a3448ba3648509e8e53ea8a16579b43e4964b90e30974e219))
(k 0x13b4ad3d26cb52e41f6899d9a682cbd03202a5a060c66b829725ad0c375f682a071b))))))
(b 136
(b 92
(k 0x15452a11c5390d29c882d757d5291683cc456df689a5e51a167ca728381fe0aa14b4591b48915ba1a5afb3e69b1909c9fd424b95a36a6a13e852b4fb22c973e69a61)
(b 116
(k 0x5fa048516c8b0934295e5096f1309b7da0a83b22aea626d1074d92e5f9168d89fb445346cadbec7aa0a6122d427f)
(b 104
(k 0x11312d1bcbf9aaba51c14a1374f542c28e3240a3a508e24284d6627f26a6ed34da2ebed21)
(k 0x2ba5d0b94b946429b40f4dd408155270727cfb36a4242abc20a7d9947a5b90aa68fb44c8b41d392327d9172d26a4aa1))))
(b 142
(b 161
(k 0xf4519326d47cad2140fea356a945d34caf)
(k 0xbaa11b4a50969b636759a644d2f52c0caf2369688da5a694ca3e0db1b0972ea84c5a6897ae39d53423eb9a6a86989b55d5b54b0706d839120b9349b5254c93328c7f344ad5296a50c0485))
(b 88
(k 0x27e2949747e0275a37314942dd7692a368e94b0322646a5e6f9424f90e28d138dbe451aaa819133c4bb056636a32dde28ea6663052620ae8d474a511650d355a1ac52c6c8b2569ed3546fb)
(b 160
(k 0x6540a94d322c712628e8ba9ea84b729a9892e45a343ecbf529126192e5c9164687da8c8d5b9b42b4da27a98a72a3448e2236ad4c48b4684c4ab1d2354261)
(b 166
(k 0x25cb719471204d349425d765196e5453d4b44b65e5d91d9eab3892dd255098a698fb474a3264bf25ce141d4a5511b518385253fa8cad15456972b74c84cced074d428dc25c9f75d529a66d)
(k 0x29440a369e97657abb0708d569a70114a619730502951976309125796e45986fb))))))))⟩⟩,
⟨⟨(b 180
(b 112
(b 213
(b 94
(k 0x13a593793e9b31c1ad3e3a95e8991a25932293634fc9937a2c46852e168dd85195b53a8b8594bd4ba19fa93)
(k 0xba9549f2d42767e9789927672a1a064e4d92ed1540c264bbb0a069faab752aa6c264be308ca2287e2e8f2398ee288ea4fadc1337542ec2aaa325d50b26652a48aec0d6d525550f2a49c26b31e7ea5))
(k 0x2e5431cc5a66aa49555267e9ca9450d2663a4413a631bd466396a3996245850d6a4ea2cb91ad23930aa5c94d5ba729f8276d285a4d1f3f4d931c73489849b))
(b 100
(b 182
(k 0x53531)
(b 175
(k 0x40c4d6364d67e3093369046c667e5083499e8d584c0c0e6aaaa526983498579266637513150a6a9fa9eadada6993526ca1334a534c4d9729d9bef339)
(k 0x9322d7542d6181a32911039485a6629133d552967e3185ca0663ac291295332f05d67f195853142d36399315d50b2645e63298cfd22e5)))
(b 136
(k 0x48a872f0799f9360a5948b543488c22499ee545c52a529896958a2e9cc4c56e868994a7999f21)
(b 166
(k 0x265169118c9f294262aada5814d5325d82ab8734ae67f2f2d44ca965ab024c51b52eea09b31dd49122cb72d67f13)
(k 0x9926cb72945c91630c645a4e544d4b5d44550e629112234a26b0abaa5aeaa18e65ba42cf)))))
(b 176
(b 112
(k 0xb740c9108b469268fc64a5184123395751a286630b51b2ee9a85956d90c6b193e859764c9269c88b24d6e15f31d8d0b5296b55)
(b 136
(k 0x94b941cb7d529351c55d50d174bd228d4844be6289a4294aac48a265591697a4250d3f1bc8b1851b36d342429b9a8c297a62bb)
(b 130
(k 0x237799ab952f4855d3c45d91a97a42b72fa8d9e2b68ab2353291)
(k 0xf12ecb72942bb1b7293f899e2979a60da93234d34ca44488b1a166f18d1b2ee26a189fd34ab2451b72a4230c64276a3458de398aa348be9a6912ecb755626528aaae65f03))))
(b 156
(b 112
(k 0x1418fa2f0b23645a867eaaa8fa273514d5d5434d93250d611613cb651347cfd5b54952858cde8b2e43654a7ea4d2329)
(k 0x2e49899e27e91555498ba8662887ae48b81cbd0b048a8f292c54b4bd174cd3f6ca82aaa9246d4903c91a52dd6f329045d2ef2aacd53f818459736346c2def3691866313))
(b 192
(b 116
(k 0x6b24c9944c06937a750b09dbac0e26364cf9091f42c16673191c503485669b0977294681889c650345932b7)
(b 100
(b 170
(k 0x14b6d72a96296b49bc6309b22c611fad626d9535212eab6b1a598c26cc640d74b4fd8d6762703)
(b 98
(k 0x5d4de9157521)
(k 0x9b89c0d294c4f548420713a9a869daae98a5e9088cc4d212cd4a6325e9481bea672dd48b02d6cacc618ca622bf5b5852f1855d52cb381cfc5998d1848b2ba4db942cace32616431b)))
(b 132
(k 0x89a94f546426e068d922b348499)
(k 0x94acd2113f528d957642488de6d3d5032650b045946912c49733c618c827ee1b6c4e069083f633753d51b4846d2650b59858c647aacc911846f22c529664dc2db28d))))
(k 0x44d3645ca51b1841fd1a4e9162753989aba308baca53959c641776d554925281b68652eaf223ca3298846ac46d1ccc321))))),
(b 182
(b 161
(k 0x95ab66b07954a5675ab67f0a354b5d13322bea62b2b0a364b728c61ae8891848116e358b6438966d296da2b66d1e5372267b3b)
(k 0x94ac56512eab96a6189e8aa5ad5cbecee2e0f32530c6d2cdd70d47c95a76a1a6e97a3e5552f4c5374ecbf8bc141731782aae86a9a9e93d4bd4da588ba1a9322cb95367f09))
(b 112
(b 98
(k 0x8bcdee282a575504498c7f368f2208ca2fb0d4bd3b2ad4455ebe5b46d84922ae8ef29)
(k 0x22cbf21c18d162e93e0c62ea2c8f1c96a27c5f10cb11b487056a27925c9310e91086d56e207323a4c0c48a2098c550e521a1ea289))
(b 82
(b 222
(b 98
(k 0x1374952b46c6146a134da308ab3101ad7e2f3d)
(k 0x112a927c5d1bc8b1519787da8c63959174fd519296a0dea30c68b35d1b2d4879ba6221256978aeced466187dd566e98a7a390a3369726186d489b25a8c6438319fc872d52e69))
(b 212
(k 0x4b5174248ba0684cec6192e518a38d9328497f050829a48e319cc3ec9f4b51bd79524890e14a36a448716a77a5cd213b51c6c9f21d021a181a1236cc533570eb4ee062c53b3adf612e759a61b3d)
(b 196
(k 0x15616b2812643ad8147d2d8ba5e44897a5ceb1d70d42489c29f351)
(b 206
(k 0x7cdf5ab5341be56a98c66096ab39cc84a1a95846efa5ac5f0a51aa6989cb57)
(b 210
(k 0xde4f90e5ae6428da5cc92e3955c8fa62a69e29688de660a690d6319ae3f8632447f28d2d8d96a81)
(k 0x4b51934b024ce141163bcfd2d1f8e6abca4416529da7e4bcfb42662157d7a5729d5882d8d03694734673355022e0a95e66534d))))))
(b 72
(b 212
(b 76
(k 0x9bbace550d2d4ad1b244ef4bc2129f11ece82cec18e2e96cf482842730b75194a4b90e18d324895f57)
(k 0xf4439264893e6f9de9707f4b8c261a06eb0971fc7a3084c8d48f48c140fe81ae4ad1e946a5))
(b 222
(k 0x137554af18499245590da4fc3335c8b546db2f46c3eeaea587278a7eb48c3314ac122eb8b91f2dc91368917c95f3d)
(k 0xaacfd434dd514ad1b11e5c8be6bcb4488d27313f7c848d0d2f829199d9d612e6939aa213fa89af2f46c414d24c8917897731ab825cd23d28c73364af204abaca94a465a2127da5d1f0918bbae7b85)))
(b 90
k0
(b 212
(b 52
(k 0xbe45a648f25c872bca51742e263294d94f4fe568da2e50e3981fe2ead30cb91cd054bd1e0ee632d4ef4b9a45295a3f9b26191639a0411f3b3697229ec32046d8283f9dc815296a91)
(k 0x18c6a933493e479843121c8b294172471846a91023c72a325cc2439220c6a320c912fc9721cd228ce135d02212a333c81245266d))
(k 0x971fc5520c732a45d23c872bca5017d727f1dd3211b8bab4b94783b98c873bcb54b9a44c8c23695e2e84b9dd3d4ecd291)))))))⟩,
⟨(b 180
(b 197
(b 91
(k 0x79284932749b03f4e8de408ea228a23c9b2911699ab02c8abea08f313262509815d66a3ec9d2848daec0c284de5a8c64993e558a148a2749129526be50e06b3)
(b 99
(k 0x13b5f5543785aafc4c4e96a3a91a274c6239024987ee52be478593f903244cebf04fa1acc57d1ea48d6aa8fefb)
(k 0xa12991a7f7297e59ac4b918cc70435f9ca598a6588de2c5728f07da758e589729f0ef1597213a6b2e47989835d0c7959858ca5ca93)))
(b 161
(k 0x9dad76d5352f2774948531135b4a92c0a431310b4c56290a5e07f97c853b164692050b4ed540ff474ea268fa368184eaab5d2cd0b6067657e9329)
(b 175
(k 0xadce5555058140d492071b4c449a1e28c8b5a8d628c8f22d5f52cb937d8c27682948f250529aaa7270851d4b5d9866375)
(b 186
(k 0x46a75211c4b312259a92979c6556429c8aa9e4b3ba9d41feb6a496690c6cb6966aaa430b)
(b 153
(k 0x4e9bc9f244b314b35a365ed362cd0352d4745afcb9)
(k 0x21659db52f4850352452696a1a06bca82bb10b9aa62ba82a1315da754372898dd65e282a1db4a3cc6423adac0eb5da4aea1124e9d4b3b48186b6bb1d5653cd47908add2d435053b5e61755))))))
(b 192
(b 182
(b 116
(k 0x11ab1326c0a267de142c49b2748b448aba6ce211a9344ca3309436d14636a273109f449424e83aa6ca32749324a62126b127471284c355)
(k 0x458daadd551b04ebec62b68925090267ca42963642d3a5b9024d9420f23fa6c9f285f6d9))
(b 170
(b 175
(k 0x5a55f5f503674e1136252309bc631fd3a5f9c20d2916448d2845093a61459676d1e4214a5c889b3c9465093a2ef395a4c355)
(k 0x2b645de43beaa599171740cfb048a34d63f8ea368f22da6b1fd3b7d850db56729))
(k 0x3aafd3144cbb04e90e7e48aba988c25985c93645a2f2f4a4fb09d358fe3a90229ea9c3d4b57d1713bac0d39)))
(k 0x1854c54b2fcfb46c3eefeada26b68c298937211179ca26a0a069793f4bc18d49abb0b139898b1223f9023aafd632e45d4f250a928dc4c3d4f248ace52f1))),
(b 108
(b 176
(k 0x8190f170795ca94b55942e56587a7686897c5dde6f8a8d5cdf2d60285a5c5a96677a171f0acc5d16899ca45d3d18513394f21b5665abe4166b945a426ca26eb)
(k 0x4cc0d213d446dd6899f28ba0680a620aa9329481484c513262a433106d3c9264098b4d879fc43d164892e519be408912cd26db1d64b8eb45a067cad41673f17c6d8f8aec0c6d3152e5a94aef))
(b 76
(b 204
(k 0x344df137211074d9f31b0a53e4c610f072b5367e9b662c3c4eceb55e028fa366fc5426d3352a364f8eb8aa966d9be629a30b042d4ab34394689916216b3056c3ebb0744cc54552eef)
(k 0xdf409a29b48485b6cc52021ac5425d31879be09783c3d014da4243db65650d4bc2b37d4c9ca68c062a1e5194554b40c172814b94b074c5df5d))
(b 180
(k 0xf941c5461e8d9c68588bbd50338c7ca0f0f9f9fc1752e7ea5e9b91b709f24fdd681a6c2ce1e8da167ab6c366261365583a0685ad4a5966077598f3475295a5a89171859a15030992aa0e8138d2eef)
(b 68
(b 204
(k 0x3ca6c7f12455204eb1843bd3f21cf28aa5ce30e370a3e3ca2675a44909fa839ea75b3c0ea3ca6d3e1371b43c9738d154990125ce33cceb4388729479455deb3)
(k 0x20f1f56ceb122b510a2ab6c80b5715))
k0))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0xc0040110200000000000000000000000000000, 0x4000000000000000000000000002000c003a00c0020008100000000000000000000000) ∧
ClosedState 279 (0xc0040100a00000400000000000000000000000, 0x40000000000000000000000000060004001a02d0000000000000000000000000000000)) ∧
(ClosedState 279 (0x20c0040100002000000000000000000000000000, 0x40000000000000000000000000000000001a88c8200000000000000000000000000000) ∧
ClosedState 279 (0x1000004c0040100200000000000000000000000000000, 0x40000000000000000000000000000000001a00c0001000100000000000000000000000))) ∧
((ClosedState 279 (0x2000000000c0040100200100000000000000000000000000, 0x40000000000000000000000000020004001a02d0842000000000000000000000000000) ∧
ClosedState 279 (0x8004c0040100200000000000000000000000000000, 0x40000000000000000000001001000000001a00c0000000000000000000000000000000)) ∧
(ClosedState 279 (0x40040180000000000000000000000000000000, 0x40000000000000000000000022022222023a0062000000000000000000000000000000) ∧
ClosedState 279 (0x20c0040108002000000000000000000000000000, 0x40000000000000000000000000000000001a08c0200000000000000000000000000000)))) ∧
(((ClosedState 279 (0xc0040300200000000000000000000000000000, 0x4000000000000000000000000102000c001a00d0020008100000000000000000000000) ∧
ClosedState 279 (0x8000000c0040100202000000000000000000000000000, 0x40000000000000000000000000020004001a02d0840000000000000000000000000000)) ∧
(ClosedState 279 (0x1000008004c0040100200000000000000000000000000000, 0x40000000000000000000000001000000001a00c0000000000000000000000000000000) ∧
ClosedState 279 (0x2000000040040182000000000000000000000000000000, 0x40000000000000000000000002022222023a0040020000000000000000000000000000))) ∧
((ClosedState 279 (0x8c0040300200000000000000000000000000000, 0x40000000000000000000000000020004001a00d0000000000000000000000000000000) ∧
ClosedState 279 (0x200000040040180000000000000000000000000000000, 0x40000000000000000000000000022222023a0060222000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040500a00000000000000000000000000000, 0x40000000000000000000000000020004001a02d0010000400000000000000000000000) ∧
ClosedState 279 (0x20200c0040110200000000000000000000000000000, 0x40000000000000000000000000008004001a00c0000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 85
(b 197
(b 107
(b 119
(k 0xfb0673860a879f6910ee488f2a5314bb)
(b 108
(k 0x13a32914751752f4847921e82b94879d611850ac50e828c338c692965e6f46c0fb27995220865d0e4eb4146f3ca2c3ed0b2fa36968f57c92f3652d42e0a80a0661)
(b 196
(k 0xa5c2e3e9ca5f07484f546d0340480a06e310142cdeeb)
(b 130
(k 0xfb1571663e969625d93b0f40d0102cc3e5ea5916142f1839f705)
(k 0x20aa12151f31c8f164829c6619f244cfb2ca441c5c2a53ac43ca17c887588233960a1f70f1dd4a75d4c1c66180882c1d138ba367292f1e543275f6759ac8b)))))
(b 95
(k 0x2e50b4dd4b40cdf277014bd2b08b589ea16c6d2960e7088f4dcdf55df285c6ce502a963575c8b65fa1645b1672c3c395c20538d8ae2e6199b05)
(b 119
(k 0x22c35a0a8d8b629a8118d163790e8baac7da1e8d8774050b45d5719cd645d0143c2bbecb6a5)
(b 143
(k 0x41e367dac4a552c2b16648ae420a5f2054256b1c1f669185011bd4248897a3a6f1dd3a598a49671b4151d3ec40c4d4a6b)
(b 89
(k 0x2ce96758b28b3945aca131a962d9ca29aab165170f0a55c9164e9d71b)
(k 0x50becb931c112b9529ca5099e559167584bd568b3949d7d91b22ce54bcab44ccd184fb2cc4ac4345a860a630b1a59d60ab97a2cb12e4ad20c5b55e1e638832849131cb32c4ab2760a6f))))))
(b 204
(b 173
(b 119
(k 0xb143a4ca91ea7ca0aab03cbee56549caa5)
(b 108
(k 0x632a4f321c1e687899f6a10f3969ea94b1492acd0b0f5929f62246d1847998a9321)
(b 86
(k 0x23a90a14931e40de593ca74c72248f22c910399345529893228de1158e042946927372916a1)
(k 0x18e9d2249121cad1222298a97a42728c2a90594853a5987d8a23796671224631a410eb9ab9e54a4582ed8e5746ce507db64e678c4c1a4e658ca48b509545093a5d8b12ec592b96620a52758dacf))))
(b 167
(b 161
(k 0x204ab2cca1072a74aeb10558d9028f8de95a8c44cc65d902226a137a363c9ac2ae562c8b592cde85a2c3c94a48946bf0615092247a423c84ec4d2f23d43358915f86f1a44518556a9)
(b 209
(k 0x41d0b0c0d260ea5c7d31129baa72549e2a08f598a17130d9a4aa6988f22e4932a8632a4d6142d9525025597f21)
(b 77
(k 0x31cb5a5694a3b4742ccd44cbf0bf89cdc2ce3aeb25633a96549be899d642e6ee1)
(b 65
(k 0xc2a1294c50e1a49b3210b2b7a6ee51c2b323a90adf530a196a3649962639be5512b90a3e309ca899861cb1f9b9d6810a970a6ebf)
(k 0x89bac9342cbf3cc5565e8da528fa6e26e6b24cbf22d1b708a1a36e13ccc34bcbf139d7870c612c6b2cd9a5484e8997e46c932fcab20e90a265faa5c36f)))))
(b 161
(b 170
(k 0x13702c6969d9ae6a4dd6f9694aabc4d1d50c6ea76b8a96799171f)
(b 212
k0
(b 175
(k 0x149081a4a572d4a4f54f54b4c4dd4d4479be5482e94a54a3ed721)
(k 0x14b3147ca952c18cbf28cdf9d82b681c3c86569ba962a69d9cc8b5bd9328c409bac29e6a9d2ca999ea98f9374f48f94b2b3e46d8dc1d29))))
(b 179
(k 0x55d2f51d3747ce11569aa423acf324e7b0b22ce52fc8fa5624ca57090e9b83bc7c8751d3714a4997e54b86af07)
(k 0x4ad2d3cd574751f3e50713555dd61539ea0f573ae3ea197f0b2722aee1153abc7d3b83a6e7588fb75378584edbb25102369c72157602df)))))
(b 161
(b 179
(k 0x94be5215952d4d45deae9aa96b7a5f2b14b2963a7aa8a85)
(b 209
(k 0x1de562b8dea32c4bf15b3acdf8ba0e899ac6fa2e87a06829d694a26a9)
(k 0x8ba0b3b52d130df2b11783a0680a0a75a534314b82a565197e1bf3b20a6352cd611da59bcbf4582960f515750f52c3672f054f5532f)))
(b 167
(b 209
(k 0x1172ecdf46d130a130a8a55c8448afc1adbe2598e2b91f45d135497f07)
(k 0x6b23e9b9d68b91366a1e08a915fce42a62e87906a5a52459d672d0c24cea508d62b94a55883dc5be5f855b0d711cc6b19cbf54cbcb5a9e8f9c29b9d71b))
(b 173
(k 0x22cab93a50c1ce54842ae573760e7a9d6cf12f45dea6ea56ae8d9909caab1013e55612b339a54a56976bf)
(k 0x3ad013e50341c1772d90895b85214e52f1769ec5e0e71a06759e27cb7c5f9ea42aae78862c5e066f9d71b))))))
(b 170
k0
(b 190
(b 71
(b 167
(b 91
(k 0x23aeb46d2f1038ea3689bec8d942e1)
(b 95
(k 0xfe5c0de028699a8dcdc5ae1e97b0ca3a0e899cae1)
(k 0x3754a84a544c3ecd2508c2a3172979f638d46558e64ea2672a2413ac3638da46d3751913394e13ece68f1075290a4491ea59525593a1c2aba94c3334612ae2683)))
(b 161
(k 0xeb39886a1294ab1acc3073508d23ca742acda4e9f2218de508e215c711aca152a3c1eb13a6a5e8196ea1a360db0746d1395a2c629ea2371d52a14519f252c9f28e0e8e81bc3ca344d4a89)
(b 173
(k 0xa56ec1cf557535394242839e54a4e80dd275722c5b30d42552ae8f9d6cf0864fa02549765694abf072c965a8193f7c9d64588b294e33e5eaab)
(k 0x14b9ea5e9faae9ba1a81a3f0102964a51c7d134bcc33360e9b9d68197e2730744c0c29f28cda789c64ec8602df13f92a1a0f19fa94a4bad2f8997ef5089aaea53adea7c88581a571b))))
(b 104
(b 161
(k 0x6d5f8b68f2a49107e8706d4790a48a3a8d9ac0fd1e548c73f46b43890a257e73)
(k 0x10121c1f8ae2990e80c4ca912f87a264860a819bcdf081c3c6d1f86d3d50e1155216c45245031391b9b5bf0706d478ee569174b51b3850149952bf))
(b 100
(b 77
(k 0x2c4e33d4f94b53355d0344c2e4be619165da5f0f0a9aba5e45bec3ae9ab5889a2cc39789641d35486af05)
(k 0x3ec5d0eb053d48b05da0cc20865d11fb692d16a908b8ba0297a0a1052c47e719866e568614152f44d8693))
(b 102
(b 95
(k 0x10f3e4f546c1cd869b8f245c153d)
(k 0x12b45afc1e5f63b92241422625a6becbb40d3d45aae6f022a44616191e3d4fb384f94147340d16a9089b7e0e87a02818162618fc4d0330e7a0ba28be43d5f68da1e25ac4e687))
(k 0x22e829be3c85fa261e56ac41cd05458f20caf54e503139a4a5a454f422a921e8ea9ab8d22a9)))))
(b 107
(b 94
(k 0x29b6982c7423ac34d60a52c0d074f46f845d9507829d652a7b3907eb29862ca267d8c283a7af508b328c29aa7a5f94a4bd2540d0f404e147cdee3)
(k 0x43ac4eb1e48d95a10cc34397e2f92661d2f385053ad16a118658a3e414be7c95a75a74e30fb8e93a165253ca0e1bc9e339ca2d97ea5))
(b 95
(b 167
(k 0x1575fc52aaf374741b54a45a52e125ec3)
(b 173
(k 0x3762d174dcc333cbf3f40373bc1cbf52916449fa6190341d213f535588fc4de0e679624097e56cb95698757)
(k 0x1c24e95b074f5212c4177078b9254be2695a5290a7a7ebd5031627a9fa55cb2a92594da81a953d2853b2260e0f2589424e95b0722df31b)))
(b 104
(b 89
(k 0x3ec8335c33b1c23aad7d9ac202e544cf940e1e0979b47f0f3d48140e0e0aa7ec3d66b9)
(k 0x3f481588f54750a8393a819226f025e3f10d0a1b8aeb92c45b8781ba5eb96fa363ed7e7707db1cae3787db7c6f3582b4d6fb4046741d7e8f0371fa269090f3791d44c36c1d031bdbe83))
(b 100
(k 0x1750640b7c41516308be5698c218879dcb15c9ca318b6419160fd70d352f7d817e6a8b3360a6f)
(k 0xbf04146e40a156217eeb478b64898e10521afc25ef987a0e17d2f82a066697e92a7a6f46d162ae35ac4d72fc10c571ad62b34bcc743a84b920c89)))))))),
(b 179
(b 145
(b 104
(k 0x155467716a7313c16d3e3995ca901f8ec571de6e519d67ea4c034b6448e27f046c0cc116881c75353c52d534b23f881cfdbe27d7352ceb304551fcdf28e2a6b)
(b 76
(k 0x2345d204db2b4992aca320e51a624c9f255c142569f4685a9303f458469ac5b4fa6a7d82b9e4c123547150531b89e239262b8a33ecfd24e6a9b)
(b 160
(k 0x46cfd4d304b5252968b3575615263a455e275a2e6082e9fc812d5564b51d5dd4d395074a4eb0ee298d717468dc5aa2aa68b5454ba60860a0556ae903454f51651a79)
(k 0x1251497dc75394d52d1072e9568ab8c4d9eaeb234465567aa0683898c552b3649b9684edf6793ad354ad4352d474fc4f96a3f936b313fc1a6295936d98ec14f1))))
(b 153
(k 0x1e51a36a7c4163a96a6c1c64f3c8f93d489455167eacc7eb749d84693c531b471499153e4d6ad)
(b 161
(b 85
(k 0x1748d2ace32cc8e957053753505d54a240a2533ba2a2e902a5)
(b 109
(k 0x13b478a7153048b071529a636902609ac8d)
(b 49
(k 0x26c2d8e7134c46105b4f8762993608e8926cc14591f3b1a65a94aef0e236a62609de6995c45d1e9b9b2879461784da8cc13bcd314a8c9f3154c6be6b)
(b 61
(k 0x4ea691a52ab66b1b27c8da69a87154c42954669bbcb5)
(k 0xa30ef455465a9e4d3276359121b51e719a622a6d34e6a0ee358242f52d9c26a2da2e763994a4391e1473b26cae3b88b5849b1168f34c51a94d737)))))
(b 177
(b 109
(k 0x3719cc11dc06ca67f115719ea408d2288289dc810fc6d52881c55a66b096c54aa2c9b6368e2608c11b5a657)
(b 85
(k 0x9f91a8ab64dd2cc9326445ad455db2a5)
(b 73
(k 0x14629d3cb530451a3a7896a2e9a6571463e5162da0f3b1829888d56c2b1562a82a7e6d9ac34d674c546ef)
(b 49
(k 0x4ec5e5b23c771fa45bbc28e2a469673bd3129982930fd49946a1a626c95c819a677a6271a0a369f228d5b6c9b66b)
(k 0xaf673648d14cef3f4b50fd529b25a8b3a4c271dc872d4f25b11e2d88a9ac93234ee4385e8b)))))
(b 173
(k 0x1368124c26af14b6ae9ca2415526569573f8b62ae6b0bcd9224ce5aa9426f4d46a624d96a103574dc879fbe440dde3055abb93698a6ed3)
(k 0x294ef23a36c0cd93d4f1049a2d6a22649ad5b28c8fe33a6305))))))
(b 184
(b 173
(k 0x9fbe4294df21c75266ba6d224eb20e779127c9d71d1de498d644a927c9ea438ad75aac7787a8b92e2b4c11e4971c51526d31369d65a9b32d1fa8a9ba182591b51540cd156902d3)
(b 158
(k 0x157173ad15)
(b 176
(k 0x15969a5a5594a5a91e759df17098cb62f0d44c4b48f1e8264db5d3c96a758ba599421463bab5a701)
(k 0x11341d0d3f51713f809fa7c9d66dce40e281c5cf92d67e75a1ae3080ab6ae5aa8e20ead047c355a98cb4d327a369c64fda655bf62eef))))
(b 194
(b 173
(b 188
(k 0x1431aa34550f4185158c91a608fe14b577c9d69aab45a835a7ca525d1ad934cdd)
(b 132
(k 0x16567193e531)
(b 156
(k 0xd950d9d4d46d5b4a509fa5eaf1906b5990e369be3ad2423487b3843a347f4b96af9)
(k 0x1f34d2943d4d4455079fb0eba90e18da1a9a377c9328d3ac166718291e4483d415497ca6a779d6528a1c14a53e51b1d))))
(b 177
(b 196
(k 0x56bbc0daef96932549bf073f4eb)
(k 0x20a8a9b27a9d652a348ab4c1c7194c5de8a9ea1b23f234b32660b1d052bbe323860e6c86ccc5614660b2d083d25de9694a7a9be6da2a1493ba5c969b46b2840fcca46a948934e62f1))
(b 165
(k 0x15b2d25a36a9a6f9a69e9e24383c6cf3f77c65292867ca5a569a65985b55b3f294d350e3252d439e88d34cdf14b46ae2789a73f54e6315)
(k 0x6d474f13e4db3bcf53ac4dceb6dc342873f5a8ce75822aa950f0a38a345d1499f8afaa53f26e871d564528da9aa6ea7a8e455474dd2b44d2953d1b2d70a5f05))))
(b 204
(b 173
(b 136
(k 0x973f944b336c874ad1d1f25a8feab20e8a9b47122a98a52438f94c5355865a8d)
(k 0x528aa4b9020d65124cdb193d41fd023092635a2a7aa62f93ac3e45d155e28ea2a75896a05294551a9a81451698a7c9736b3c303290fe78a524b95b1941ca2b3))
(b 176
(b 161
(k 0x2d32b44d433758d3652d465371a6599b21166936cd422cba558d3374da8f046956327c966b6af26ca941b50534e32679f26c895be5ea79)
(k 0x2b2d970c14df21d2d3c52f3bcf53ac1b4d3439520db673e54f50e5a1667cb8d6d3648d1e4814f67f01))
(b 175
(k 0x12d1b26d929364a970a63053acef03651e3c94b3f8ea6698a6a20b29364529b44516794a065afb046bee62759a6f5)
(b 178
(b 161
(k 0x11a595d58d4b44b4a546aba558bb290a33beba529b41b6528e9562e96a689a6694f44b4dabba6a2354a82a040d6ef2ea0a3a9023696ae3)
(k 0x12f3f7796a689be69c04db1c66d8719748d1b43691a2cacb2d7090305))
(k 0x11af941eba99a7efb01454b494a56d5848d2cd31708f9365317d9d705)))))
(b 189
(b 176
(b 188
(k 0xf92655d4f5031a5192e2e3285070ab575b24b9426e9a64fd1743cf140ece8f1197da82b49b2accd54b2e215a698ca526cad26e85550a0ea5)
(b 161
(k 0x6d1b28ea0a2631d1b52e792ac8934cae9f29e95a1a45d4b88b69a3cae92e81a32a18aea5)
(k 0x1170ad369a671a645722edf2a4699f2871f2e10d656ace339c2c70acb854a7ca0a69c4c36a0a7c9ea52b642ea6a3691e5291a1f2d33c4708c26d2353297)))
(b 188
(b 155
(k 0x206dd22d1721e52d9c0da71cfe32838a5818811b50738e92a5a6a6eab505)
(k 0x529370f45d073856938d0504bb64671ae1e7da2e18556c65494f543364f941d052771744cfe4d852b7dc33f0f940c8b25e1e14a8143d177da9668a0ac1))
(b 180
(k 0xfd0f98ba6e439a64ba627ac3ce30fe4b9318bc150320aadaba20479345050d63fa967e174d1294f538e62fb1619d98e89a8e3edc68290f204d14f52eef)
(b 196
(k 0x1a6409c6fb0ef7e89da5c571ac7f34cd17da666fc5d0d44cf5)
(b 156
(k 0x8d9a9b71737c4d5fa6884bc5c6721d1a1fdb64dc3c9aaae69a069891740d3182935465315152eef)
(k 0xe3465314d4ef21e0fb81a955d839ea82aca6c843e075752505364f59aa3529129ba9ea98a8a719b2ab0c14c5f240d0f44ce33bd053d66ad3))))))
(b 176
(b 161
(k 0x36cec98ddcd34a44b8da5582af035d5949996912699e44ee7a82865968b369a3c4b60694a62469b2a50974687a828ba5a96644a7a22da735)
(b 165
(k 0x58cd32650537c25ca5469e269a7b3f2a4728f2ae91e3095a69cb517)
(k 0x1526d9669b9326792f053c5033bcdf21c265f277a0e818f99ba0a2aeef10cd126c7f4b96b0f1c63694a6f952449a6262d92660a788e35a45986e5291e992d5f317)))
(b 173
(b 188
(k 0x1df0356cf13e5494c407756bbcc181a62a533d052d4146b698b641fc3f9ac935696a81)
(k 0x9fc1d374cd411654cde2a2c6434e0731059a346d81a0e408ef789b3350b59aab640881365799f95d989d71d))
(b 180
(k 0x81a6717096d6d1a4da9e126992a5b62a4b545ceb25d319fc14ef)
(k 0xdb0c19a9c698a525a9a26f9e215681a62f941c4d51a98bc4d382c5d2d3bc15d4b5de9b96b3f80a2e99880cb5074d4d3828a2b4c20f3f4698277a635d38c346ae71cf4568fe4d96a77cb5f719)))))))))⟩,
⟨(b 141
(b 155
(b 168
(k 0x12545c92a92971b43365691a3aa2a628ba9429acd91a2eb1046b263a5aa4a868c3d4e2f2d14632aa6a5a869fa321253db24b52cc974661a58d5c1767b4b59a4a982b3a2e07d929eca3ab90f2f)
(b 175
(k 0x96d4e4b1759d4b4fc13a64cd6728d95686a9a92c2d27)
(b 166
(k 0x10f0d22c8d89dad52746d493e9633d4d51d11d58a648ca8a9a893ac63aa5acc524c53d91d52a9628c9352e5b2f)
(b 170
(k 0x92d5c8ba5c35172652b27221a7b46d254ac97535530f68dced1d3e847d6b7745d173d)
(k 0x2ce3e9dc953948d4b264a5a7a9ca36aea8a7a88bce63a52c0f32dabaee4b65e2d6967d05ad662ea5a2ca51578b8a55aace4b0d)))))
(b 179
(b 175
(k 0x1779da3b0921c19f0e9390eb12cabb858abf414d45cf3eafcee12979ed1f0a09ee76b509dd2d635653556d1d9ea926ca62908afa4c7b2848392bad2d)
(b 166
(k 0x11d55c1ee96b2a5e8eced491320da8f21d4b314b5127a0ade5a98aa5afe2dc7dab9ee76a4cf42b72f2d55f4750d3e9332d)
(b 170
(k 0x2774b3c565534116b2d2e769ac951d11e458b7d054b5fc6b6df573d5273d886ddd3b49e3e18b4149d2b55d6224c852754b4848b13b4122ea68d69da424c82373a7d49d5dd73d)
(b 171
(b 184
(k 0x5dd6b574e56318a54aee41d2ca50a5d5cf64a94a8faee75843d2cb53acfb211093da5a8f8932d5d68b1524996a13a558fa36a4c9f2d5d6b3)
(k 0x8323e2af3b08349a965a8d6eb90a722af3b8ccf4abac6ada868fa628ccb4a8af23dab6a4a629694b1d))
(k 0x58aea93464f14e4f513baeaa29cc94504156b349ced355264b4b0d97595ba4a323ad7758e4b2114152cf59daae07baba7693d051d48d622427b474296b390a7692921aba4dd73d)))))
(b 185
(k 0x9d9ad470b1dc8314b85a1c572425984ed66d54752f56cb13acd6932d4425214e40c2ab20c8daba264ee124c8a63ae733d46450a4275aca8ea272585a5e7b0eb266168ba4297a06a9)
(b 170
(b 203
(k 0x86a77254b5014fd134651f1061d661458ae80926464496ef1341c8b4fd2140489a022bc7cf6b54ac2ef2586a028ca56a9)
(k 0x11f294eb13d86a268b815d174867a83c36ae07d55cf73d27a8b59d139dad44363254a3a90a568fa4a4f886aa53b24c4f61a9da26929ed6b3f))
(k 0x92d2ca921254a5a9fc35130269e61ab5087759263da428b847e72f94745482ceef3f52d579ca126aa5f3d86892d2d634751f4ac47d3a489b259aa60ef5)))))
(b 129
(b 155
(b 180
(b 111
(k 0x3ca4c8b0a53c92b4693250c1c3c8961fc4c4693a4c942fb085164f64cacc22f3d3d82ce7f094aebe0ef0740e466f)
(b 83
(b 161
(k 0xa4aef5b4fc96cbc5765eb9a7f53047ddd535a8aed6d2f4094b3b)
(k 0x9da941f5c64251b9da7f3d48c991199fae6ada2e849662df175752b42d3f9dc1c3475f9fb0e2bb3b83a4a8da2e8c9812cc6f286067aa5b2f))
(k 0x9fc1c20c7e458c637a5cb503ea4e7a9793245b8cfb2cc9191748d062f8c63391e498d6a5)))
(b 189
(k 0x6d3c9fc971dc52c564b9c6968bb2951e8b0524e307969c64694a6287d4ba4c0b2d4d79a5aa3254e61291a368ba5a4b52548e060d6b1d5d4356d4b4b452e4a8ccec92aba96ad29e92e52c8e0e7b)
(b 81
(k 0xb392a0e9e963094c5434b43ecf613dafaae7b8591f2b2829ec6c4b6068084fcf6b38cc52dde0f23)
(b 72
(k 0x1771942d13324d91494ee322db4940d1991a268ba630723240d0b46d195d4f59da268b91345d234bcf42d5658ca4689a826ca0f2d)
(k 0x26b0b08d9ec6499425132cc1f67a59a27250792352d4599212697234fa0994ba74c93146f13d4656247a5a8d13d494f64ba327d20d0507)))))
(b 161
(b 83
(b 195
(k 0x9ec2d0348d2141d1b4243fa463d6125291a41843504af5a9aa6511783a1281cbc2d531b0aba85aee27b0ba6a469fa068d881a04a52d6131d)
(b 75
(k 0x7f22e8ca968da132f)
(b 85
(k 0xbb8aa40cad0947d3f52d1b14b4785a657b152c764ad4b29cbc5de56a1a128da96296b756d7397c8cadaba5296a58a9753)
(k 0xa99c440962a9a34af18c8dad456e5ea9891cac7720d1b14eee432a697a12cd89189652cad1d14d1b084d4c554f63285d2cf5bbb3e57))))
(b 75
(k 0x4b59a94af264c50cc1468ea95666298c6f)
(b 91
(k 0xa6c8cb7354a30fa6323c6f07d7191ab5246a58c65191f4eca5475535a88ead46f2c5027f10962a762951e4088cbe51f2373b34d2da587ac7cc55243151a8e8faf92ed2d11d59b4e4657)
(k 0x1027f20c314811d8a60d96a4ec63419631b1cc28cd5898ae4791d3fa5e1fca32c517475234be361071d23cb5040a863a2f92a4790632a8e764b))))
(b 179
(b 113
(k 0x299553d0ec8110c1e6267ca4c59a267b9029e9f281a0cb48fa048d04b27d274af2867a1d6434ed1d2827595e3bcf5667b13d75a3a52a5a294912553d2189e9f51f4b6828b)
(b 95
(b 196
(k 0xc54fcd548ceb0eba68da9f962919e4dd07189a7e91a3a6ab4c4b646699f289a16650b155c3b898fa45a5e7c9ee8ba3452d17718bbd2e768ea46247873148d75a7f09)
(k 0x24a85d2c9959d6547456e3a85a4a8c8cb213e423557a68654951d848f13e5199f9ab1313f7ca2e12d9199606298d72f))
(k 0x90d34d552ca5a7662b0e9fcf51715b91966ac84754b3f97c0c50d218ea9a8ca92989e292a7e9d86b48d3b4669629658ddd234ed174fe7b09)))
(b 113
(b 83
(k 0x1535ed5b4855750c4760e4f59f4741b0dc6f22d075bd3f8581f6830190cec466128f9f26a84ee7b09275434b42ce029da0f1f85d2d23)
(k 0x38a4ca123ca3255631f27194a4e92a0fa911dc6f2ec9d24c958584a9e4652046f1f642b90fa7a8a29691a5d9aa14128c7d134f4eb0a27194a37d2e168b))
(k 0x25e92a7691897ae55b89bd5194752d1135c82367b654765635881d06770b)))))
(b 107
(k 0x95a5c3477265aa60cb4435ea97a027b8fa3dc6b879f6f90778ba5e7bb8c096c4e1649a56d5ab8485ab0d1821213d53b3d3e52d6a96b1340d01a5844e46319826b87a5eeb)
(b 83
(b 161
(k 0x167279dc24d50ca64c5c27709359aa8bcbcb5)
(b 185
(k 0x5359c2d1740676b52c53144d2f05356d1e2cc2cd0b9ea3a8f9da6aa9c2523)
(k 0x21a84bad2317d014bc10d9093e836aa463e9563b9633f0276b38bc2d3f405064e8ee12180d2d2d57d170559e61623a552ace34856632ced1eb5)))
(b 75
(b 95
(k 0x4ac844348e80a5f3f1f4b334ce3036c2e76808ca1668f97a3a58c9ca5abe58ab647a2e7ba130f)
(k 0x13b404a34252549d234be96b1a7cb10496266f7593e259ee8ba1a58ac68490f0f12f20e2e47962fb))
(k 0x1014bca691a96879d69328cfb15c499aa4fa027d855c9338e16b528c166934251e5a8de2f983272c48494641bee764b027642259ea43a0e968784867aabbacf934c85cfcb11069196a7bc3d270d)))))),
(b 116
(b 90
(k 0x2a4972147326cc30319c8da428428fed941c8b094c3c288293e4b936d9b89944b8c245d094bd4d67c841b4513987dc844ae1ed947c41e72e521818cfe41a646f2c47305f1ce12932d6b6b3)
(b 86
(b 142
(k 0x29a978ca36aececb547d2f13651abea9a2e14b519376923e76fb43c0da4d9daae44d3756dd70d)
(b 182
(k 0x5345355d9da2e8f92efb2d47592f0d3c44d836d75554b986a69175191705)
(b 212
(k 0x4b994253acb1097289264c8a3328ba610eb4d9164c95a588f4264a355d194bc9a4d8ba1a89d97e4da8cb11493d56c973ad054644ed464bd5cca6d)
(k 0xaaa322c8f264ad26c8511f4da5a569d60da9717c7e28c5147ceb2b45f0be83a5f0a65))))
(b 98
(b 112
(k 0x3c4fe1d214358fe789642125fc09064d41c4292e439068f99410d5d3283f9649a45a0e6d)
(b 142
(k 0x134fe4591e4bced1f45c166770943c4b9623095a5190b0d)
(b 182
(k 0x438fe6112e51916551e2218c6ada962ca14595f68b84d0d61a6d)
(k 0x15b36ab4cf304458aa429468284b93441cda4ba0a7f22eba06d45ab4831548507f828da428c18fa8ee2510a32160a56847ab48b369d60c6856657145d5d20c8f3052e65))))
(b 88
(b 181
(k 0x365175955f276a3051459bb4d1175199e59c14e543ca8a7245a7a8da6309)
(k 0x1631709f9dbed0f3c44b9265493e59c144ec93849f6a6a5e424a927e0a16e93759e34b212165329a4612dd2e1a46140dd62c88b8d2512bcb71860a63162758588a4653acd22c96e146692ce0a8f))
(k 0x1fc3ad669330c1960e29a3e9707da6dba1aa42289668b)))))
(b 156
(b 169
(k 0x5aaaf1b162ab82ceae89a9637354bd0f25d5347c8d843b1d0d5cd2ec08a9a2c9b8f8790bf93d266390e3facc9726d4b3f094ae53fb198e4580fe534355d714c4adc5cb14c9394c63705)
(b 173
(b 112
(k 0x45c8915790a649112b4b8c75f4fc1b54d5467e4ca2e90adcb50a6c8686a7a3e94a6ea598e14ac74348324c8b25e7e41c9922e5677)
(k 0x12e6d1864b972428aa678b945cc3af8cf1fc853ba641e4ad3f8b689a6e42a940eead9fa0a139b8994514b425b5f32d74fe4b4aa4d96a91025e56cfacae29ba42b7))
(b 167
(b 177
(k 0x2e51b0b931ab67722ca92d45656698adc15331a9aaaa31373189898c4dd47714c98486a36a78fe1fd52ad9354e55553d735f)
(k 0xb318651a564ba5b2f55c256a326d9b372d54f1574c91315d531fd464592e0c6772d54d5983bd5d731f))
(b 171
(k 0xf955cc3052cc6369f96a2d6af17)
(k 0xb2cfd1b55cb154c4fa369f96aa995209140d65315e569265719ac7c4b656b1a7e2c63617f2b56c932e6ae5ac5ca9a3655d3f22cb928d372d4a1a5a9bad2b8a6251c6e2ef9)))))
(b 76
(b 212
(b 98
(b 48
(k 0x1d64738482c5c11e1a7da0aad95bb28ca48cec4255ab2cbcb4aa2b8c1c276a331df697a5a8b9d645d0930e0b35)
(b 74
(k 0x5f9fcee4d95e31874430bf28c8e4b8c64593493)
(b 217
(k 0x162cf21ca318cc726c276fb2398e878c65704d51936478eee13444a4ca9d966b2a5e2c8474351721c634bc9a48828e76fb18d3f37d1b58e6a839a26b2ae979662c8e293)
(k 0x27694a5a82875074bc4deae82a06a1a5a68884bed0d40d079d93420a9b31caea78c226882cd5370752b41d0d53ceb45cd608132a6cbf70897cad093950745d1b31cd13f852934652b5264f))))
(b 104
(b 161
(k 0x11e41cd44d2b4419fc692049130458e6a9798e7082b9c4391fc4d306766b9de972969ba2e17f95d4d1b0e55b45e6a052269ac573065e106c104dbea045923c911fe76a3)
(b 169
(k 0x15a932fd63145052447f35cef0914f8fe778c38fd3f49c6c39a3287)
(k 0x4ad1b4ec28e6e9da870d4fc958fe9d9f28195aeb3bc874bc439221dd5a759374fd4324cef4b9b30f041add66388b246d5b569824886355cef4154717)))
(b 110
(k 0xb32443bd221a3053bd2e5121ec689384a1a3f10d4b9de4d8ee48a1c848fe59a0a4f9863ad0f4bd3703cb314d2e63)
(b 94
(k 0x2bbed4612eb727cad096cd5f66f95a439accf2389abec734f53649a0425abf2395a609264b9366907d9ad462129f22c3be6a37a129793ea3238519bd8208f17a5a9f3bcdf344691bd3651)
(k 0x9f6794426d9e56877c245f6769abed460527355cd71fd3d3bd2e8113e319360fd26438213351350e31a5c4d91641ac64b83eed33b53d6356551484d66ba7ce2b31a4c1)))))
(b 204
(b 112
(k 0x4acf924cbf3bc1ad3e779262fe7e55d4b4ecef439af0937c26d3e499165fc141369fb58964b91226d5e3b96e5190efb)
(k 0x1442890a3ec779f735414290a1e1df72140adc8905145a0eb4877a8d0941dba9c82d30728c14ef21d09102fb9aa449fa0a959f64d88b3ee4234509116488ee4dbec936e9aeaf))
(b 112
k0
(b 196
(b 192
(k 0x13b0aba8cb18b858ed2a8a64c12463f073ac297714c89dc6ed28ca4217177afa99a8c2447d222d2915f6766b9627591263d7b5fd8d6556d18db4b2abe9d73135d32fb)
(k 0x3ae1a992dc916ac4853b4c9228f8632bc916e96f7d10d6e84c95f17b8a429d9944bcdd488fb3755e3ca1ac108bdc532609125784fa1a8dae2978918fa64c10918dabeaf6e96f07))
(b 192
(k 0x51934591c4519aefb40c3ed2951a728395350d57b4a64b9a528cad24a5697d96983a0691)
(k 0x5a43f27cd11cca3048b847ea5224b2922d5aa2beaaa22f554c912989e4af1328ba52d5b2a989194c6ca12fd9d457d5b51724456e2e97da60edd))))))
(b 188
(b 60
(b 98
(k 0xa3838a23b8689fda1117569dc8b3947a20f574c4f38527667a06988415c2979f7694c47aa8a524c5293cd74545699daa657d511558154d2f83a72dd0fba8ada4dd13b4a5335)
(k 0x7a7112edd2b55d1461e9b28b95a1fc732bc59ae8759f6d940cad28e6a15d40a8cad25d075a4716ea94cf18479))
(b 104
(k 0x204ad3647912e4090643ae42055a328970750341465349fc1acd1af9ca2c96a1fcfb45ce12d4ee91)
(k 0x20a651075c830ab44190243a52b922cca678ee991075c87d9a29ca06992042beca7cabb2915f82aba2f9ca3b9a4ca91)))
(b 68
(b 104
k0
(b 204
(b 112
(k 0x10e5f4f926289e4972bc08b828bf5f394f94d88297ceb3ec1cc8b28c253e3b84593f093e4772fd2e710f9258a24395e1de5121c718496e91)
(k 0x3ecb93ac85414c12a489077c25ba75a0aaf3e4448f27daba7c827e0ab92dc871c275a3ea92d4a22d5071c4590d4a9225ba91))
(k 0x793ac851f68fa1275a1a429be973045c512848a24298686abcf90b8bad0947d593e4ca0a903c5efa08dda5816e9531f5760e1f7712043ee3f695666a91)))
k0)))))⟩⟩,
⟨⟨(b 112
(b 155
(b 81
(k 0x991e44327e15a36879549711a2cbf43c9fa288aaa321ed4a36b4abe518a3cfdfa4bae47da06929324387d92c878ea2ac7)
(b 89
(k 0x1fc3c8e27991a6d14c2a81b9547f5551faba8a7d92e23289469037998cfd)
(k 0x475329328c1bf674989d51a1e47a3eaa9fb1726c1b6320db193f4d681a2a1194e8ae1ba866b31bec368a3319224692697)))
(b 176
(b 97
(k 0xda5090a3898c91234990d98798e8706312e9a6991afb)
(b 161
(k 0x3f95e9b35ca3087a9b1caaa86545196ca066b)
(k 0x2866327d0546c555263f91a519b3171262ce4550d171acc64c9463898e819dc0d6937ca0e80a06e10da2aa26468b38aa8f8ff570f28d0aa3c9ccc655db287)))
(b 141
(k 0x27f1d021a6c974393e3b8fe1ca4307c7f25c9949c3c3b8a34ba2e7ea7e639370510e2930744cf13f44ec0d271b06d45e0e789f2df)
(b 99
(k 0x879c52e8d98c9337c3e6368ea067aa42e10aa8f8da808fe4e92e7e9b28709aa7632a8aaaa4a52a284ebf51940c8d8e8a8c1cfd364e31b4236d97eaab211c6ae93a57c669afb)
(b 92
(k 0x43c275c23ba1e4fc6c511c4df16d9aa3afb25c1ace13f5264f9be7d92e63cfc87112082790ee5918c894e8a26f83ba450e21ef93ed07484e34d)
(k 0x25c13a97879fab9384df12e358da789b272a3a7e850c875c9ca7ec3c416d2438d71b06dabb7c6c8da319464746d35bee9a7f))))))
(b 100
(b 161
(b 190
(k 0x29314f5365215b5651213c98b0724469264366babcb1a81cd43f6a224471264f325eba7a8b29fcd938e431d)
(b 178
(b 204
(k 0x4fc79a7e8d27edd4acd34d40dad97e9122cc84188b248851a348f1cc973cc359fcd29097f25c73077298de1a9fd035d)
(k 0x48535574322692066a83a3a8d0914688d18ca93fcfcae84b9a66a839c6aabbc574ee489755747f349c625a9b4d502c1))
(k 0x3fd44f5095a86795569a29afd28dba79a6f210713fc752929a96a2eadaba87a7e838489e6aed363af93bc26a7f25d594a61ea8a3626d351bc4bcfc452663b03)))
(b 98
(b 155
(k 0x51e1e89a37034c49ac751734d394a451e1e8b92e3ce5b25)
(k 0x12d81c3d1b474f90a91ae1e8da3a7c9fd0503cb165a9ca524fcdf1033b8f240c3e4ac1135879ba7ca3adb484368ce8e9a20d6d14b90e40cf91e681c750731881c3cf91e67ea071d41cef31))
(b 77
(b 89
(k 0x2669b4c47f4fc0cf4d4d9b609a893fc3c19e7e40a062c8abc962eb39baef)
(b 145
(k 0x9fbf441e3e8ea2e86b7d1340d21)
(k 0x4b5dea324c7f112388b2a90e6518369f827bbc711fd524d95c165465481f9c489165366709fa446d498561be9113f488c61fb046d0fd92a5a81bbd720ef27b7c3f2a45518d4677)))
(b 63
(b 89
(k 0x41d36819e4013cc164e62a9de91102488f27f)
(b 97
(k 0x21e828fc0c3ae5367784c6b2be1e628d2499ae63)
(k 0x13d270711b518e68b9b64da7e5737c4d93e96a7e879de0f29b3186d1fc81245be6712168a5a829de24ca33cd038d83cc1c3c9027f59c673183d1e4c53741e4d68b9fdbe77)))
(k 0x1e5b63f95cdf26c1e5363f9026709b3ca1c0feddb0af2799220a8bd4f29aa434d928811a51d81887d4521476630710e7aa7e968f98d87aa6e36d0e4bc94dd4661e13794be52125e0ae5)))))
(b 136
(b 161
(b 85
(k 0x8aadb352324c48d1e5215b62aab02a46fc5b035b8c834d662a48cb45e4dd5762a8da6a989594b4408da34d763210eab4b41d1147190d3429251a6a629f90e3c8fd4c47990a328b9e71d)
(k 0x21e714bcc45352d4b9469a86d28e328d07ed36420af4d28c8d2163228e3a9b14d2151a9695618c571ac853693148835aac571b44d2248ba35213754715))
(b 77
(k 0x27f5557d377cc554b27efd474f143444de2a6bd406b54a448d18c6d1cc6e9b8ce55cf94c4969c5722a46751cfd4dc55952359fa873fc3c5c9463f81baa53f1de8e535311fc9b9b898ae4a93f62f05)
(b 147
(k 0x26f1b7090f150439fc972361efd44c4867e9691a4fd0f3453725d51514235223fa8a878ac0446e9a559524dd151dd4796a3a9fc14f3)
(k 0x137051c2931053faa45261e8a9ba9a9e6870fe8dace4f8ce31882d8d334fcfd4b52e27e2e04c971fa899fc913cd0e53))))
(b 94
(b 145
(k 0xfca33f47f36c6f0b28a91a3faa445602789fa3fa2627e7f3052d4560edf0a93f98e518e6608971cc7f2a62afb)
(b 142
(k 0x4b471534839f68db041dd4347c6796aba9aa9a699faef36c34e0296a0683adaae8cf15)
(b 115
(b 89
(k 0x13f3f51510ce526412cda3b86d219fa2cbbc1022b465de1f2e534e2a3f8a29be6255)
(k 0x9fbf5310597793e35840c5a93388813f95c20ae5968ab1b4714ca5c4fdde38982415ca98896c5443ca2829bec13f4b3a3e96a0698bbcde77))
(k 0x9315c25afb3c92e3387dc5cae8d224414df35b6c46dca379be35a064c8359b52d7db044984e1b92e7d8ce0ee551b56719d2d25cd6448494b2793f45526531131159b4aeef))))
(b 103
(b 82
(b 161
(k 0x1191ac9b16440d3677c74c153494a2a2c98298a068d03fcb5024f8ee44982ab135ad98218a413bc59a691a8195626cef1fc8cb065a6d)
(k 0x9f394532648ba0e8a932df0991bc572f9e6839032646d98c14264c649902368b2298633048d1b459204ae4fc6c0af634b4a61dd1d3c46d4c81acee3755c6d1654719cdeef))
(b 76
(k 0x15c93414e527cdf0c56f8ce3ba0a6f23e8a814b84553f632818aec5662fb206988ee929de99)
(k 0xee891bc9925a811de4ca362ac8d7d9a70303ed02e1969de1286244b7434a9a1defd23455385218e86f265a6051319f29940c9f165e285)))
(b 115
(b 76
(k 0x55cf2378ae9b05f1bdc22ba4c2b932414ef37cce7f10f29a7e68a0a7790f3bcd141532970de25a452626f38e924ca2a20f3f1bc83bbcfd9989b455ca870fe4b8a4a4b073f53146503498793bd0e77)
(b 82
(b 85
(k 0x872ac0538a9a70f31a5c1760e77)
(k 0x4f9bc1f29898cd14b8b20df3184d1543c4c2c843dea71975154050734d2d21e4bbbc26474ef34c9f3052d2ac4b251361e90e4b8778a697558719bda7030ef4b87e8d9524f90ef3))
(b 88
(k 0x8cc4d1548489cc43f9de7aa0a819e690c744c53290a92f120692a3a6fa0a8d9ea90a32d3)
(k 0x1324b98c6b1c51b1bc38a4cdf0c5499dc5e67e988204df0fa49e6870973b9021a70144c9b3f4ab3ccaa43cfd41d154b4fedd))))
(k 0x8a8c66d0c604b36a2a9b7d93e0db073bc41d36778ae9b4d38aa62fb3f5a255b7493))))))),
(b 192
(b 182
(b 156
(k 0x8fa6d5751c26f3659cdcb515b46e62549fb17)
(b 136
(k 0x4fac74d2123cb24b52a48dac6aea9a146c97d9528d1022c8e2168c245d521fb4d2db694c537575f69d)
(k 0x38c2566d30715987dc246d4c512678c25bb243ed6a28f7d98b0a5f5315756d53e129d16d9b8c92756a4d9f6aa88d3249d55e9a167755756d554b68da69a64b69f69d5361329)))
(b 186
(b 194
(k 0x19360b0a0b9db4d7179f9df434ad132fa55d3fb99825a8ef536bf1f56d5509d40836d748d5cd57157b985b4e39f22ebe9d4c96a57d5b5763657d7305ad0cef02cb1f3e37a749bafdb67f09)
(b 212
(b 169
(b 98
(k 0x2beb3071599fc4324cb94ec2be639fa6ea9a8e1f6bccdd5b4c5619d9269d)
(k 0x2369d144c12cc916641e5264b9369d9727796d5985b6be692da814c4934ecfc369371c5664b9825b522262694dc8d08db6a053afb))
(k 0xa517f4fdf69b99aabab6a6a629d11960ab698c6cef1fa8cad6b1a6ea3aaa16b9fc66bf17))
(b 200
(k 0x8d70b4c325d71b2646496aa69de6093257d6d5e45f75ebcd8d4d3bd1b1f)
(b 100
(k 0x10469aa67eada9892ea6a3669045db67e9ba268da62991851e61257c46da652cfd1a5aa9a81)
(k 0x2db3f3f54b4dc9b5348521227a7e8dada40906a6a6234b4c3c966c91b21c8854c89267a920b2a5244cf34c972c50222f6d02fc5cd353546854fc8bb6484afa77a325aa9ab6acca28d)))))
(b 178
(b 86
(k 0x1b51b5d5e485134d915d9f9b205575a683ac2a3622631c2431912528da30cfd4dc69be9d)
(k 0x1ad228d0914ea3f391222cd94696344249d3beba0fb98a121cd744e94a5997f3f3bf1a6d0fb0e9665ba9a22644ce41acfdc6836a36ba4b9a53ad9))
(b 166
(b 187
k0
(b 200
k0
(b 189
k0
(b 177
(k 0x304d34c4f1324b6aae8d204b50e2409225b9660b99f8e4718496a0634e8fe992a4a5324b7988ada65412a4fb6453f2ee9f9536117e4bafa67cc51b5d)
(k 0x84d1d312d4732fc4c9a642ada4690954ccd4e9933f)))))
(b 168
(k 0x16d22e11b469025996ec9576d2a69b5594e4236b5469de22a9b7913f26ca98fa5e4fd3963559525318bb642c42cd325a91b698f88dad48d0599fe7f69525394c62ef1)
(k 0x2648d46d450a55b86d1fc3d11751a148d4cda52b))))))
(b 168
(b 190
(k 0x139028a453946a92d95349908ba737d4693a4cadaa69b41570a9c91af1514092891b5af13ac69a4412dd1a2893232a8abb)
(b 194
(b 92
(k 0x9d8db85794bd0f09d9fb648d85e2f34d4bd1b53d61574aed6d3a58aecf10294db49beac2c28c1b0b3f5dd764fde22c31353d1b50f1b17)
(k 0xd29d244122c18da32bc9e25db0a6c834a745d304712446d2947b5d44c1b54a78976579134914a237434d93238922779941749b578aa3b8ef56cb51dcf145d1222ef14885767ea69b4e2b3))
(b 200
(k 0x64c7d1b03fc7e7e9791af12cd1909fb263e97a368c85aa2566bb)
(b 202
(k 0x46d2b2367e5ad74c15351347c2faa6b273f8f85dc7d0f43547304ef95a7627e89234812465f8112faea56b29b2a69e21c34d0f1c2a868bcfe3f69)
(k 0x4fd034d13f5d9225196627ed90a326d020d26b4e95e59aed1b9bd758d)))))
(b 156
(b 190
(b 200
(k 0xbb66aaf1f4bd1b)
(b 182
(k 0x2a4b55b88e794acbb0a4dcd3753726892341554636a645b9564ca865891a132549fe2e61)
(k 0x615392361e49928c9122cb520e2e5ca0286854c5c8ba64a5556721a48d37c6199e3290a6987a368ee46a66d3931692c6e28d831a65390f218d325d9235d2362e899852b)))
(b 182
(k 0x12ebb2a428e2e256b3a68c2a2a3423ecda6a02959459ba9e9b2ae9ca96a2ab680a8ea7a6e8ba36b5)
(b 186
(b 169
(b 224
(k 0x810b940a949726c8b16628a348d94a5c851d8c7f28a441e4aaaa9a646826a342c9fc651dc931e56699)
(k 0x4cacd4d51d572bd615054923457d6646a7f3946c4d9164688b31c9b9f93f8d81b4c6b310c931e48d0f4c0ae5335d))
(k 0xaec5d374e54526c26e9b4891b4d46cbb8abacd3747cd946c152d97e88b2a6be9bab7173f881aeb0f47d8d50d614e54d5151a80cfc144a53c9028d95e0b32285e81a6e8b9451b48828c3d1746d1ab5))
(k 0x8fd353f2d48d46d2f03fa833f97a6e8dc0d17))))
(b 166
k0
(b 160
(b 186
(b 204
(k 0x8d28a4557274af0b34ea873f4dc408a246dd4234a28c90257d145cec6899a739)
(k 0xb301ce65813c93240aad395145296a55b024eb249fb1a1838555c4cce54511767922a2a7238cfeda4ea35311224c91a9ca8a4da369884ea446326c2453a8d30e7ed3))
(b 190
(k 0x324d32ac99051265396999246aaa27491294792dc1362eb2a66baa69b40a3716489d236baa4a9ad9)
(b 194
(k 0x37e1e8d848b053a4cd751f674b55b42967e5a93a57502c90b8db52b86a8e081a3d7636a0a5e8d2b64c89960a8e1227757c8d9fb4c0b2b32a49d2365e11a9d2ccb18c818d67632a63f4d)
(k 0x1835d4fcd36353b5149baeaa288d5150257b1b4d))))
(b 200
(k 0xcc944b35dd34182852ceca46b4d3116a1c69a6996250d3156cb55dc84ef0e215b87a3e9fdf49fd35494695e10aa5264c314d5652b4c70a2a68677a449f94777acda729)
(b 182
(k 0xabc3d3b61d2b50c31c7d4f4252f09d75aa54707f578474ad025a84693b1325c7f30aec4ed3e468af47c794d9524b881234bb2ccaf1c51e518a1bf52b56c7f44d314ed3afb)
(k 0x549e46d09d3ce053909fb0a6950cb1c0a341ad223694410a512349dba8da4dc6d2dc512ecb32bc40a36bb19))))))))⟩,
⟨(b 155
(b 111
(b 109
(b 98
(k 0x9ac1ca3434dd08f86a0f25475112cc28e0f1306f83a3afd11195ac28d9fe3b4973fc9acf4dd3483ccb4b30f29d1b4ab3764b03)
(k 0x81a34236326a88b1312d4ea0e6a90e6f15d4085746c61464d546a5aed0791fcae206c923c6d4393a3788ca066119298a7a76a321da797e95d1ab3))
(b 89
(k 0x1da6d1850319cb311386a14af11340cf24f503649aa8ca8486a067ea0e8999297)
(k 0x2355113581a5251a8a9ea6423606368fe09699575471b2140f29923e363f9ea5092ed503fa747b1da9aa8e367a90a3792ec9)))
(b 131
(b 109
(k 0x11152c71a96871fc775cc9713b40e0e489fe869ba89a3267111819ba8c9fe86a262646b4ba3c769c6fd25e89a7a8ca4a7ea3a12597a64a123519839fe7b)
(k 0x22299105949fe4983fa9c7b25cfd23e5e9128440cee929da678f2428dab713a7fa265096e839fa8c86d25dda870a74892e0d2a794897498da67903225051155aa5d42bf))
(b 146
(b 166
(b 124
(k 0x53cd4750c29d25c91204bf122b3)
(b 109
(k 0x2ccc26d2746f27a8d2569e8da4b89d1b48d2a697ad8ec8daa6a1a566f883cb51d5f4a9c953d2a32fad93c4ea569691aafa7a27f43979dd0d)
(k 0xef6729683a5ea284f4f29d34ca78d9429113c1ea3a9aaba4684ca5cda59adc266361d4994992e26879204774f542bf)))
(k 0x14d5993a4949d2344f48d56a36913bc1c4f68e9493a64892cbcbf3263227426aadc1a3695cf44f0adaea5650c960e82bf50d))
(b 166
(b 81
(b 97
(k 0xa75b9fe4b1323492263ab67ecbc09b25275674c94ead3244691e3fc8d1b52f4c95b6f9fabf)
(b 132
(k 0x6930aac9d21c4bf2e8d966958fe91)
(k 0x5bd4417f5b8d91b6399219cad3d92550d3d324b0d9e5e8ccb423d560d34b375352043254e47956512cd222a2b331d2f2ad1a2ce6f4ad3a173218c36117e56cac8db74c74cc44aba5f05)))
(b 97
(k 0x97adc4b4f4a706d53ab43689a4c91aed3241b5262696e469be1929693542bf)
(k 0x285112b40f269559924c864a355a509ec8729c9d09ec6c872b4c99d897d4cc746e2251d0d54d2f0c264b1ccf4a65a829b49e9824e843b1ca324d22d3)))
(k 0x2cf1b5557352d112b43765a9e91269a2a17e97324ad444d392c4c2ad49ae857677299ea262366d2ae4aed)))))
(b 163
(b 131
(b 109
(b 132
(k 0x24c7629c6cff3b438d225781b48e2cb0f474cc944b90e4c8f62443b11cff2f)
(k 0xbf14c4ae166fa92972bced125839fea6a7a94a3a89be43692281892c1c978a6b5a1adf1653ae30854c9fe5591a309dab1))
(b 119
(k 0x142e325d0b264cf2d67fa9a92a072b2acf90a78293e4cbb44c82dc6d35488fe44820e369155a1ad3)
(k 0x53b7d2b20c0ec67538a6d311b21d4eff435071055094e71932087a3c6df2b712f829a634d0e869622c44d5a69e963474be36ed)))
(b 111
(k 0x1ec4b8f63b5254f8de4e9cc230f5929da648de9b2b418542768818daad33d325782cdab253b4508daff142c933dca87)
(b 146
(b 124
(k 0x13ae54bc9b2fd1b0ad24dbeb327ca7)
(b 100
(k 0x10726c92a3613da3c6d0b107aea9259c95214e5bead)
(b 132
(k 0x3cc6503093598ee439365392f25)
(b 196
(k 0x5bc5bcf260c5d2349bb0c1d212c30302353e916a95a5856f92a065fc2c2b6deb59aeaca52bba6a979371b)
(k 0x13307304b392a7246a335d13e3c9f21229f5996e10ef9469b22c3074952b4152142cdb4d)))))
(b 136
(k 0x859cced1da4aced8294e44c6c9d92e87394f926cbf)
(k 0x974953d1e45751d6fa5276a72f934c495be4ba0a9a848b4cd73fced4bcef030963997e7c83b52eff354c904b94d23052fc5fbe6523b51b819369f)))))
(b 147
(b 171
(b 160
(b 93
(k 0x16d1b024971264387a8d8b35f8e77d33c25d7e8d93a37d935125b25136498a11b4b34399e4b57e25adf2c63767)
(k 0xa4c6c46cce6fbb4a4bfca307fd7ce3a4a62a292da8af2a0c948d95146c9f2febe4995121d1b5a876a36816f9462375f5e5712a683b0f515064a79))
(k 0x92bfcc91374b9628db74cf4c4d91118aa927fa7a46c8f1cc6f1376ea7a872d4c958bb4e3))
(b 175
(k 0x7b21e36f9136236b72d4ab275f29792e349228589ba7a8da2b9d4bca17fb44f5047b24d58d82148e59942649ec974dc6f4d8670c94d92e47bd4ed42c4c942ff14d0eb1)
(b 160
(b 111
(k 0x7b23c59ec23ca6c3faceafafe3d89a47a1cc928cb5)
(k 0x1dd150f6b797e43b648f4a44dafe399664ea4a33d7f1b52568c5b62d0e9f24a1b48726c9d16ece16e8f21ca72749b2d6fea78992bc9d26cfed1))
(k 0x26f6f96a7a3da8e8888d3253d58a9eed22a0a39ea9e9bbb52558a22ff4650b38cf5))))
(b 143
(b 171
(b 166
(k 0xad205131bc993450534ce325cb3a264cc44b327aed13a378a35f9a6409da4b8c754cdd4ad71515321b56725)
(b 170
k0
(b 154
(k 0x574daad056be4ab369129e92e6491a81)
(k 0x13a4c91a5092e15abf265134a50268849b252f2752d41cbf12544e5a379462d93a3093281344f2265072fca315d4393ab33451305b5085b44d5a51a051ef9))))
(k 0x11b4449ea93470c988cd42370323a8e2ea3244a5ed142c2b69b8994e3b4ee9d8b74649d325037189144cf941c7308d53a5aed4bda305))
(k 0x12d76a6e8cca4e311b2de0e89a324b51b24c974353b76a5ed913296a5e63a7685823e56ed3fd134de3703))))),
(b 161
(b 189
(b 178
(b 185
(k 0xb1cf54d4b49691a4e94a7c9ab5d)
(k 0x1932748d1818e9a69ecfc4f50211b3552a9aa0d8c6353a778da3e93569d2d214b44688a35ab211af956445b1836a34632053a96834a34b71f4b327448afe4ba94245c69692e4ea05df5d))
(b 166
(k 0xc0be462ddecfcb40e26fc086b48d454b40e3551af0296cfd4ab4c742a69d525878ea62a2a6aa0a7b27)
(k 0x20676939a6a4c753d18a96a1206b7c94b2347d3b3193d60855e3e90aba9d5252d468a4a055d48ddf07)))
(b 169
(b 180
(k 0x89d1d235ccd30a99ec630b598cd6ef5296b3f0a4a8277a98be47c9c206a4cfd025a8324b3244f7692946bae8ef1149f2c45f30e4f3b)
(k 0x9daa731365410cdb4eeea9852da7771ad27918177b4d064e69b0285c0d319dcf440cf59d8ee5887b295273249d1deca6994b3bd27a08575631944d3f0ef2755d3b15d8cb4ea735))
(b 134
(k 0x13af90974e9930b24693a56b5a8a1776994c77234819a84ecd52349e7b19)
(b 129
(k 0x2570b08d83c7d2d296b1a3f1940cef057819de8c91aa6c8c9e850457abcf4f9469de5aa6b1313b7794aa3a269591a5aa3e14aef2149127450ad4d30ef1843a71a369b1d)
(k 0x90a5a5746cfc11fa9a2653469de93a460dea5274a927cb523c0de812ba35278ed3503)))))
(b 155
(b 168
(b 188
(k 0x5292f2f4e4a4a269794a87a6207a912745c61aa8aca79264a192d5c576465749d40e5eabb342928140d4ab5)
(b 97
(k 0x1570c46f2c4475424e93246b65030911bd259faa24f5324ea0440932264de8094a6d)
(k 0x7d2850923c84aae8d08f1646d4059a5453f1b61285a465acec9fa123baaeb106d5991d205924893a2766229aaecfd75274a942e321e4911b4991f5032064aa5)))
(b 180
(b 175
(k 0x1025ad44a90a584a7266cfd2d)
(k 0x2870f40c4356a93a162661271cf40a27718eca0df0f58a4624eb118e762867742e3eb312d605020379acc63bb34974b54a132e34ed2d5264e49c14b5f59d6b60e773f52587849eb2f))
(b 184
(b 189
(k 0x40d2d61c4ba0217196a055d52e1b572a680a272701ad4acbcee7ea4aa309)
(k 0x434276a0d5e1a91a1255c771bccda59f527101b6a5aa0a4e9a83ec35014267a9927e6ba7681a328fa4685a0225c9918d531bd3b52d0986acc2c4e34b42f3ca461539ca83574254b86a6b13))
(k 0x44d0b12f849ea3793285a2735141939ea89840cfc424c654ce436b563210d1deaf1f42535859333d01bcef2f86830a7d52cb586cf4436af1385a4e50c1a92bd064e8694a6692e8ccbcb581a1f2d))))
(b 173
(b 113
(k 0x324274c693a4689a5a459aaf90599dd0d4b4fa0ef434b51a44e3ae30e645a26a9906298de5ca4e0f25714c6f2e48115491048a75663790c8b3ba945de42478fa59a26408de97)
(b 71
(b 81
(k 0x25a6f2349d215031574ca466b1329cace1149d4251940e9609d83d5c15e6a96ab7672e50352d4d210e2819c64693a81)
(k 0x526722754d2555cf523292a054334c57cd647b0c4c88b1546b52d535290309))
(b 107
(k 0x14a6c9f24f9872738c528ae11b4d294d556d2393a5a718d677077469aa97)
(b 77
(k 0x489950d22650d7c9f47489a5cb91fcd714da98bf271221b48b10a469175314959e5a812b864b55234c49956d2d9396244d234e48d226d55352f471235290b6092e25ac9469394c89948525325aa77)
(k 0x195ab3902bc847d20cd7196ee3587ba34d72fc9d0713f90aa6a5c24c324a2ef3f55cd558e4296846d5d098382ba34d514b38c94f74253277)))))
(b 185
(b 170
(b 196
(k 0xb3a0a3ae3077bbaca809b64b9ae8eaa53b03ea5eee96aca234777184b95e769f2c41567e8e82cd04fe328fa0fb411949d1dd6a244a1274996d85919484963414d51d177a19dd1a7b)
(k 0x52d4744d5907952b1a468ee648ca6bcd54102cc86ca9a992468fb4d0277558491aaca7e7b598506127b89a42f10a9c96965055389cb42a7092a5666d93e3796b1d))
(k 0x24ad54b4a926411a929ed6150e7e7bc0cf512f929669096b090ca054c96ee7cbd6827ba5a09d92bd65e6baa69a9e313))
(b 113
(b 170
(b 181
(k 0x274677743477063a1972a98fe89d5c9692d534c983a2678a3a25c7318c5deae578fa7b1bc7722e7b632a6868eea0943274e31447710e7b4b)
(k 0x928406af4396a3a4bc3509081a7b2d86a1271a4a8ecfc86a429f8c6b786f13d4693e7b23c9722ec627b0d4852da5cec489252cdc6649b2ab8714b54a4e92f13))
(k 0x38a7455d634763e090d0e736347e1a8486ad5c4f4f68e92e92a773f3e626f508d90892a5a7d3248d86a3a2833d12246cb53547626e3))
(b 107
(b 209
(k 0x12d80be49ea0271c84f141c14b073b8de808d75050752e3e5062608d4bce4a5305133546f3261b0b)
(k 0x7cc1dea85a5ab395c909f271b0d1f13d3662631846ce4f52949d2146f2b871cf5675dd1f3b89cc2d493d58642c773552f3f))
(k 0x86a5c9cc84c341c2575725e0e8fbd423672628de908436733d4052e61c2c0bf6b90c244ae16b3a3e9786ac35014bd860f32507752c851934e134b)))))))⟩⟩⟩,
⟨⟨⟨(b 190
(b 71
(b 104
(k 0x3ed034052141c44cfb4850a3cc7446e066c84853228c14df3d4691e50a8397ef1081ae6264ca026892e5f9bad30e380a268391b828429acd92b5f66d)
(b 98
(k 0x83b74853c51b0b49546b25cd1515e25dc1427ae33ee2e89a5a929054b4df2163703)
(k 0x8d946909164b93e85146449b52d0f44d1ea4faec411a43693e4595a20a29a5d1b2b48b3ed0ab720a1ea068d9164143d52d2122cf52fd1b8ea7a06182a367f40d76a1)))
(b 85
(b 161
(b 100
(k 0x133057e8b6571ac870553a98a4c88b348959ad1b3f54a4b08a3a88258532096991c54a4886d2948934b44474aa9ea7e97aae0f23506c693588ba0b61485fa6f)
(k 0x36b141a4aa1e90e415769ea844b60636a64359b25f86b2fcda7ea9491))
(b 167
(k 0x2998a9d1a4b92c4bb184a30a122946309225725c24253958965c8c24b9769305dbf4551a53a42926489b25c9bc145b2629225b8ea5dafc5ca3a489a69697617707121418d71d4e97e99)
(k 0x10ef54b52152c29507274bb1754e976fd9085dab5ea7ca06d12768ba3e7ca0625a90932d125c6b28e0216251ce4972449947ca57eb7c24d16529ea7c852a8d7e5d93215cbf21dfb1b)))
(b 100
(k 0x1a34d90c050704e67b0190a5a7ca06df13d819fa90a271b13237922349074854a89a96fb1f68393209379b644115539908d305)
(k 0x4c882b649938c9b2d08d93293345221bf07264fb5298a6d12152a2681a0a5f93e45932d3090ab50abb))))
(b 197
(b 85
(b 131
(b 100
(b 63
(k 0x8ccd53d4e51f3e4405bf2542d210558d9f690a4a771d67ca0a52b648391382a3e7c9f71d)
(k 0xb69e9030706a89a0a859f690a3a6b23680a168e90682a64899b27dabe75a0a3ed058e9bc465f67ca168b))
(b 109
(k 0x4bc298a5204a18d9164c8d707484f51e28ca5e90a167ac4c14e329dab635a5efb0e32963292a4301)
(k 0x3e4a11e4912062991e499224b836c0d32b922c20ea53ca3e45b7429926369124788ec152146ce33d501224eb5097e4b829c152116b14e0a8dafc2e6538ca4285bed4ad9)))
(b 179
(k 0x17258da420a9d359f29e922568aedf0529ad665694240a7a6322c41d4a4593a872264e8da7c90740cdd27519495212a8488d49d3ac6d409072743c9424ebe49922ceb9ea4c0d6b352962bf)
(b 167
(k 0x9d1bc810814ea4c970992fc6f245664b88cb7d2b56d3a6b3640cf132cc572654a4891e4b926b9)
(k 0x47c4d0152c8b3ac295667192ebf2262da56819d697a967884e9ae028fb7c2765b2a9026b8c65f8a193237922b32b408cace96ad8d4de9d3585098c509224ed2ceb2fd16fb))))
(b 184
(k 0x45d133d52f52cbf4052106d59a5a569724592e7a8a8a731b38d2d9e88d8b69eb7c90a4cb922d3b072264fa968d97e24c27e3e75975019e883a4d4b22ca51bd3b0b)
(b 168
(b 100
(k 0x2466ad93e5514e44151b42d66968976cd85030f98da5a71a168fcf521)
(k 0x29539236a49ba13e912bc2923f52accda90d3412691369056c91671a072d0419176159aec2a8da4c976175393d56627c6d38d2d47d233d))
(b 166
(k 0x2c32d286b9ac29b9579ea927caaaa2c5c37e6a85a5f1304eda67b1b)
(k 0xc3a69ba59c051746d39524f541446e5245a5e8094d15a5993b3929626f92266c9053765aa297629a9d2e48b4e4b346cd909d7593e499ea47d669aa467b0b)))))
(b 161
(b 100
(b 77
(k 0x3f6332f4f48ea6a90c4c1d63b2b)
(b 59
(k 0x797cc753d12baaa7b2142c2571da8a96968fd8293d3664285c7c189423c8d319)
(k 0x23305090bf4ba95876242fd5294662902571ac8b05d45a3a8da1c0d502439a63a92d364f942d1d2282e964911c4791d40227752a04a6d1)))
(k 0x828ccad02ea0d5e912fc8b2c48286ca3a55374b322c2cd62fd26a7a4b51f35cb32c4c322d76a11b44646d568fd41d1942c23e0e6d4856625a6d2931d484fd6ca9425a81268b31e54a5f98aa3))
(b 167
(b 112
(k 0x35abca1244a514abf05122479528ea5d94263052a0c758da165f9626f8c65702ca0d3a449426f)
(k 0x2bcdb074b4d32eca103ca94912860e25ab9898a55fbe52122608150c647524d2f2991337a74bc902ab8c21e431a36a12460e14b2d1d4af08a9d55c610a168aee42236a52ed7e1fb2f4dcded9))
(b 179
(b 163
(k 0x12d4a08dbc299be5f95cb13ac759425296287)
(k 0x364f2a52bca3244a1374b32742750eb4849a74dd284912ce7a5fc2c9b8af3851f4dcbfb784f4afb9cbd1f2b9494bd1f2bcdf4389d5a4ad284d9244385273d28cb31ac48afeaf07))
(k 0x1474b3f4899c64054b364f14ad132ec6723cf53ac4b94afd909f223f2144d374d4612449ba3edd85b444e4eb484f189852e431f1ae0e2335309da5c851f80815c8759ce5071bc80a3f21295fadf)))))),
(b 161
(b 104
(b 75
(k 0x9da6ab72f474eb45d3b063428da8b95696cc45ce3a8cbbcd31139892251a066e92f8c96715)
(k 0x1474192c4645298a769d03b1cd31468c68a9529d95caf0573c831b85063b952c11fa51a7631952ef07eac4531ccae0ee229fa59a0c961e4a3204c65355b3f47320463689527f))
(b 204
(b 92
(k 0x1ea48a6aa4a5290cf438deb314544ad4983a2a1cdd6d9091c8a26698c5244e1a49e6f906952d2f2592f8a896dad136885723c7f1857340c647ca329085a2a922b3)
(k 0x6c976711a4ab07f439e44395e6d0eb3762a7a9a662a14258c6349461f2c5899ba79a325990e9d06b8a9527a95e4da442269d9e946bc8917c9156e9e61627f28d5b44cf38c85d9569281))
(b 94
(k 0x834ec6b13b20c7f28d1a54d74ef1824591a2b946358fe1e5354748f4da0426e7a7ca9269982f5136369f269b442352d8ba6a8f89ecd4da2a483758419846b15c9b2a5a715)
(b 74
(k 0xb0c1cd94b51512d51ab6dd3cc1eaeb4e8b13ae2b3134c2972d5d582989de06d46902c13beba1472f8a9a31922a36a0e8eaca315c651d3b9684f62a2ba35a703)
(b 64
(k 0x1033e50748483a96988a590303474f9b49a290cf5191de98cb545041a74d321cc613a7cb154b4695e2929b40dd4235a64c9f298a32a2a0e7aa3b61040cc33b69a5ea08a0946accf53150d5b8ba3315)
(k 0x4ea04854c4ab103ada329890268a34ef0612bd3a5097643932778adbd54b3444b47e9a966206d32c46d3e67a4146d8515))))))
(b 153
(b 112
(k 0x454df12c8b3d49b0654894957c8d44d0f08d9ec2e9a2a3254853d3d5b627af94962a93)
(b 175
(k 0x60c951d56c315254853b0b454242853651598a92485494764a127214ace156d499ebd44ae9a03fa6cad393cce643a92f9)
(k 0x29b5798a1af31fb4942c3f4614ec94488fe87a4a4084f522db235314550e2ecaf2ac8d14d7c91a8aa169149a2c475fa048a4c6b85a1adb26e7a98a1e368fd92849a45172347f3cdf299)))
(b 177
(b 112
(k 0xa323c7f1dc3591e5722c3bd4a8aa929d9a67c98c1ad4a459f26982995c831fd628714a5253b256e33f5de7c9221faa56d8be149adac4e32443694aa489a1a9f279469a62b6719549149448be62a93)
(b 168
(k 0x12558a929338cc53e4d113a6e9f2a51b296a9252a067ccac524f9529b29eabc366b6369f2499ba24d49818e34b4f54885f65b5b5c46d928f9495033c54b57036b8cd94889da4606529bb15)
(b 98
(k 0x2462b313f56109178a2a7ecf4515df251e29d9624c5155149371a4b03048d9d3d8a91ab082950a6998d154b56198a4af9)
(b 91
(k 0x4f5fa932a463384c386b1e4711b4fd499c23f1dc4f6929dae69289ea4df33f27e969de3bc3c879f269b367e8f914c6d496e687)
(k 0x8ebf515034ac2d39ea9236aea78a8b034b4245268a946f913a46892d5cfd296626d9e321)))))
(b 145
(b 143
(b 160
(k 0x2cc46a5652c1d312651514a469724d9320e2912048326c7f18d273f)
(k 0x2364278966d3494a54551309344e7e71a5a4cc0d0b1029d93649a5e8aa7e13ac14fd3911a48a4d15718833048d1fc731dd4b07))
(b 95
(k 0x719f2298bf4d4b4d336c95a7a89a1a66d678189eb8d31465037e8fd7ccbc1c7073e4a60710bc1d1542cf5a59153e507435475708d1b48b41dfaa5a16ab8a61168396197bf51540df33f)
(k 0x83a34bb11a22a7445606d344c990912369262a7e4ca2af904ebf60e1f91e89946a5)))
(b 201
(b 141
(k 0x1cc7e86fac52d4eca90acfd4995c8b046c1c6d8f8524a70744cfd528b341cdf3d51358a7687)
(b 173
(k 0x5249aa5e90a4a7e9495991683d3481a9292ab6599193f48ea0f4956d034695644d073c5191f2ab40c495f28fa92fd3fcfc495136f95249916c1)
(k 0x10f190ae4ad57314812be9b074350b3d42c2a6e1d19839660533fa1dfa78a273f)))
(b 209
(b 89
(k 0x4c4a689bcd0d41d154fc839f278824af5909f36b41ca4cbe9a26af53e6628689aacd2544c9977c3c11ab181a16789ea1be4ea94a907fc78d629ac60edb)
(b 95
k0
(b 73
(k 0x5355240c1cef3d4536269ea4297a1af34fc2448d3094a409414bd194c5253e6262748d29483244525de818385767f03375313e5330f)
(k 0xef41cf312d5360e3bd83434d6149afa4b07409570f03b3bca983a1a2b8d6db056319be519de5c90f2984ec3cd72f))))
(b 217
(k 0x25eef0ef2360e5991635932549570f08ac1d3d9dad6859de3be1a2627ad2577434f141cb340c8ea0e9abbe1e4ec1a68b86a7689cc4b9bbde687)
(k 0xa5cfd734ed130b38ca623f64a83a06899df0f2428996683a5e9d85341c8b3e50f44e7f1f))))))))⟩,
⟨(b 92
(b 100
(b 218
(k 0x1224c8d2c6a6a2c86a6d11fa69229a8da30a428d89a9644d38b644128303136a694a9a89320ca322c9a81)
(b 204
(k 0xb08b251b0248a6e60652369a409b0f6cb428f8b244c891851f5d91f94ce45da53211a124632d1a56a7ab69b98544d5b9c913a0866c7ceb4df0281)
(b 190
(k 0x5b57541d6134c4c8da6ca077d)
(b 211
(k 0xa3a6b211af9ab2ac2afac099350edb290e13aeea51e1f3902071b0f46d43758ee9f9137d99a8bd048b89abed1733d073488b92ccd4ca7361)
(b 197
(k 0x1358ca872918d89a9e81d0424513c2abeaea524d5296d6db3919e5d8b21a9a636a0e9a872cdc9994a0761)
(k 0x1b3610b3394844d6a6a3a872914645936812028792e978bfc7e8e6688fa04bb4a4cd4662eef))))))
(b 103
(b 177
(k 0x2635357d2f5a51b4dd3b0ef1b8de1879d92d7e4f96a7d870d2636668526d65fdbcfb0c0e6e937f113a48bf5f4dcd75b)
(b 181
(k 0x14151d5328e5aea731605491222c9e26c8daa38fe26da41cb7d1fd764acae669124d89b4d12909c6f2d68eef)
(k 0xa5c4c536334756d1b57c4ee629aabea6a0294cdc2b74189a369491ba391b5355b9dbed2f)))
(b 130
(b 113
(k 0x17c730fe309123c8e23b8fb57d292f8e6a925cbf16b54d5fbe91f9a8e29b)
(k 0x25e7f7d08bd6d3f47efa1cc9a22f5b9a9e29f3bc06f0f56c184be388b2678ba023ba5e7daa41a71a3c81557699458ee70a521a5224b8e6ab))
(b 124
(b 107
(k 0x3acb5899cc79164670bb8b8f2349c275a527f26b03)
(k 0x45c399b23c8b2949268188315cda0d61d22479144fea52ec8b2b68d8e63c8ce1b51645d5b35a069f09bd6d0226ebb338aa818b2458409acf21f6bb334e110c5724cda9b))
(b 136
(b 94
(k 0x14d6bc6914d8fe055d5248124d8914a8fcc44fd4a83a6aa690f45d1f24d6a32ce452a3629a2c95cab8f87e388cb69)
(k 0x1a497294ab124672d5695255b1cc7920e2fc812d47952a9a4992e2b7495854d4c56911fb4a42b0984d0a7e94a9a5a9a5567f))
(k 0x9b898dabb2052940cb48a52d49b40b022ca329891b81a9a2db192d54d44d375248dd6e5291))))))
(b 113
(b 100
(b 82
(k 0x33c8b8509aca70a691c54d0b414d36498c6518e6814c503)
(b 182
(k 0x9a0ab6489114550736785259014cded2aea52baa82a6a0454d415362661)
(k 0xb2914a54b1847123d03091c2a328d8e2295028b8f489a729483d4e5292c9124a59533d69595530549734889bac1cc371f1853745cfb40a0735)))
(k 0x1fcd24ba94ab18403d3fb654a0be9726c3d5d95614a250f4bb4d5928102ed934925ca3288549cc8b25ca390a6a8905f48556348a2449022289a7923628c9b2a85a1e8e606145a0479558b291))
(b 155
(b 177
(k 0x36902a31dccd1724594649932548c65d92f8b12953d3a559925d92ea485faff5b51d463f0c9295464899e548d34d53a59)
(k 0x4bd4947c17257b699e0dc5f519564b881ae54f0dc8b324cf25c52d261e5fd1d1944c57d3acd))
(b 99
(b 100
(k 0x135394114f254922498161bc3f348da5d95e4d54f4ed3f53502472429aa3e51cac9fa6e0c6d34d46f7581666b1370d7c9a89bd355f56d3b4c496898792268ca42b0cd5316c840cd4409e546fb)
(b 76
(k 0xa4aec912bc99394195762c8f228d324fd5e471376ca9a9f92e70cac4d42575a7e398a356d3f709a24bd7c294af56db2489862775b5a546fb)
(k 0x3ed464887a6995e5503f5c8f25195e30c3d1ccd1164d948994102e1224fb28c7f649724ba940b27f40839b248b30c974494657a9abb)))
(b 190
(b 78
(k 0x23d92a52244d2650303a6ca74d3)
(k 0x1211a4ab184a923c9f22c2cb2130a74512ec28a9252845eb6bb3c4a55d64234a2428de26199e5d84a68a0699091548691cc6f2fc93245566885d9a4794e8d91a4791b54a21f032ed212fcd33c5327f))
(b 197
(b 85
(k 0xbf6b14abf31ccd106459722f837335267298e325170dce13ad523857f8b1521325f1a4811e53a6697e5d9642ed9a528be5497ed1)
(k 0xb92bc9714d4fa44bf32420cda5c92e3b8be69a94618b5c5d1f1b3612f91366a52a1a069d))
(k 0x8128aecc91e491102ab0de9a8592046369976578f29d))))))),
(b 159
(b 167
(b 189
(k 0x1354b4d1040f36775ed5696a1a6890a74d14524a3538959cc85658ff2914f370a3378489bc5f548fe9bb3c2072d5387729d52519b27ca9ec7)
(b 182
(k 0xff18e7fa6ea2b74cb2cc9d1a6398fa96c64d5)
(b 210
(k 0xa12eea93549b244951fc0777f9a4cb4b4955883099ef9364dd40d52992bc18ea9b18fe6a93293acc4d5fe968ff4ac4eaa4cb3c55b22cee2752da08c7214a333c0fca2773d47cb2d36a7)
(k 0x29c9f4349b31c3bae691a8ea9091be67240c6132e8251a6e1f339505475165211f0d18cc726c1fd2763a467aaa5664e54748ccb3d5494dd270c3be672a4a8ea29e329129749e34153d9d2d))))
(b 131
(b 105
(k 0x3e5274b54933d194454513d679fa8cc850312da99cb1510acf9169b936508ea7cbfc0a9a4a45513a67af5)
(b 109
(k 0xacc54285fe8a9c69391e142ff454c33d030dbd637fa2b2f3d43650a9e9ea308c6439f218c6147c4c0c2cf9e9561565323dba4da3321)
(b 108
(k 0x116298fc83394459066f1ea9f27a7aa7297a5a3d642a2a2a7497c44dfe9ea8a96a4e8aa428f)
(k 0x454f5284485fa8306f448a99fd454a4fa3982be7d508fd3622cf51f461484be115a2a144e9fecf29290aa697a4ea118789a42f529aa48f))))
(b 125
(b 176
(k 0x1329b2852f12d6b54c398c69784d8dea325cacb79eaa999e10a73244ad33c7913d299f521b98774bc6128ca72447f50aa41424bb79227aaa6e5)
(k 0x4bede868de6aac7194452d0858cc8503048532cf244a74bcf99c867dcc9b484978baa129edeff1677f829dfe3bbf54738e7a2329ebf642a99cb2710d9e9caf5))
(b 185
(b 107
(b 81
(k 0x86abe3f34cb32c4890ac30932a31fe5793a90966c709b589a6354a19e912fd)
(b 105
(k 0x3f4f51fe4e8fac72843f)
(k 0x18e754f4a301f4ae3fa6c6f7e8d33d4ab2549ea84892984dbfd8f7704ca6c9f0ec891cee6588ae1f828a6c730ec892c54237d7c4f62a7a96211537cf44b16d2d5349d1cd8f47)))
(b 89
(b 147
(k 0x166e9465112f68ca7b15)
(k 0x23c4f56651a6c775ac4f4b3515d27aaa690c3459a9246642a3844accad0bc8351cb1142b9b26b19de7a9abf42cc4bd4ad6a987754c51d5a5094c9d224b126ec627a994857d3549d4b6f6c7))
(k 0x1153fcb343495a33212567e89d86cf44b62ae5)))
(k 0x9d4b4264ae53a26e916f8c98e889ba67c8431d2213b493e41fcbe4c93acf9c98aff1674f4ae3f83eb1ccf1854e9087cd4e2715)))))
(b 147
(b 174
(k 0x2e68738c4eb7ccb41c4c64e57a7a6587d6f9a65593af933cd127e599a624eb3244cf24e59a7a68a9644a750e65956f5)
(k 0x283154a4cf41c52e169f843a864efd09ec1e4e2ad3e8985593aa9abe628f643c4da22ad96f5))
(b 99
k0
(b 143
(b 109
(b 171
(b 164
(k 0x12413f2f484c257a262b89daac95274de5f264a5c1ccb2529c89668a7a0ae7d40996a1)
(k 0x14583ba4d509d93c450314b74a5a04ecc5f35393a9290c94f11479e9968ca3a78832d42dd4fd1351d454c5f339))
(b 163
(k 0x2048750837c4cc109ed1cde89aa65721c4ecf629aa67f4882dcecaf14c7724e9ca3a7f95c4e52f1daa69d9fd321b4871dc89a046912192a7e2765f9c9fe939bd3abd)
(k 0x25ec79ea9eb0a465ebfd0b08f9dbe503)))
(b 164
(k 0x4591e9daaca92269ba52378ee83a0abd20c0a14095e7d265f28189ec4c85374772f66e0de3e93e4591e3baad9f0d12f54857b761a2bca9194971bc8323c8b05f54a8626c7)
(k 0x12904ecf57a908fafd41d1333cc71254649d2ccf98682155e59bf4f9043c75fa78a26a15e91e10550be4912758ed5)))
(b 109
(k 0x53938de3da261d29142d2149ca13fcfebd14754c969f9462175310a2f53a7f92a5592d2309174a5e909fe7a94c5b3784e9fd1d2ac1c5d2913fcc6a7)
(k 0x13d7a922bd17ca733d2f1f4214915e8fa41a4614297a44cf539f2ff))))))⟩⟩,
⟨⟨(b 112
(b 167
(b 163
(k 0x2ed17)
(b 199
(k 0x17680c65290af96536a5831906372fc772e67ea39e71d2d515)
(k 0x475613d50342ca68db1926441e268185366b0b8ca75150f24193a1f885d1c753ccbb18d1e5a83ac747f5d557404b54d83f2ec754a46d2752f55)))
(b 132
(k 0x44c2aaa53d55189a7a4bd49295175451b7ec74f303c8b2a58ea6b0340422f517ea03254e41168f7da2e80a4b15)
(b 104
(b 180
(k 0x3f62e6f1747ea1679abe5a91a8a9dc23c86568f2469e66313f47a1637c8f1adf65aa2eb992f1ddfa59)
(k 0x3f6172545407279839fa8a82de32a4c1d294569a6d09a9e4da8aa348ca064050716579c2d0392a74524f285a867e9173f5012e62a95b3f8ca2af1))
(b 111
(k 0x3ee3a81a169ccac13a5d9fc6c52e7f133f4838de7a83a90efd9c93285c5d15)
(b 97
(k 0x12b9fc1d1725e92a2a859498ba068f5cd134048ba7285a2adf036a1c750fc779797685a02fd)
(k 0x12fb0c1d2b40d2945d150439853a4cc94b71199aa4a80a2e8a8476730b404b52ec8bc54f59d89b3d69289))))))
(b 100
(b 184
(b 168
(k 0x15d0df49932574da5755140a5c3c8da81902a50813c942899e69a9fa95ac4b890281a5e36a572d1333141acf25098b2f9f850d85474e62ee3)
(k 0xa8c5d1b4fc9fc2d4b1754cd5181a96aea5a8ba032f28f13))
(b 166
(b 189
(k 0x38d3527e8db4d05294718f2cc94a27ed157cfd08f349228b26da69ac744fcf2828719a849d7c8f295a72d)
(k 0x8994aaebed0534d1b09db4ca54d5f69fc743ee368ca3a9a89fc4d1db0cf48da3a79a6b07))
(b 178
(b 168
(k 0x414c0aca829a4af245392940935daba369da0a8113f9ca568da5e9da6a6d0a6bee569ea5e5841226b46a9b5d5b53d2867ee3)
(k 0x45c45e0a9684bc167eabc4cfd4bd012caa68e34fe3a11aa51959fd2cb50794894b23cd252d765a2c46d224613f53d2054d2466afb))
(b 196
(b 170
(k 0x12b46de6474fd173153511a71acaa6a763ce6a9f98a5d07f8b9223148d79879a279d9aa7e89)
(k 0xb7511671fda679922fb38d3f4e426a9dc5d2f4b8b0d6e5a8ea3615bb0c5d39069b0a9a8dcfd620db172454b2e4c51e5c707))
(k 0x4c9fe0b2f45cf30b54494a71bec5da3a9c9694e5518998b07)))))
(b 109
(b 166
(k 0x23645bcd0712b6f94a96bed1309978a3a719429692247824e32912dd2546cda23a36c1c46de2991bcfb52cfc07e971bc93268815d922037cb5235f23cbb2dcda6288f474fd24d4b2f)
(b 178
(k 0x1c73d3791691284852eca50aa71893469165889a5d92f244af5251b2949cc5c3794a469765b9173f36c1c20d22479363596e5790a11e6b18d4afb)
(k 0x4bcfd46d01454fb1b41263f3f4da80a368e9f6459c612d40a5d3b08ba5e8d46e0ee33ec8da2e478f185a027e9f66d9ea4424481839fa3090a1330726a0222e80a4425b0748cbca544cdb25)))
(k 0x12f299fa8995e9726cd32c48907966d5f89a967e8494ba789e52d83a94528de988c20aaa50fd0525c874c60e4bdfa45a4415f8bcb5054752225b073f64a08f71cbc46de689cb4f123b053f60699)))),
(b 159
(b 101
(b 151
(k 0x4556f2a4e3344242ab689527ed8c3f5732990727)
(b 88
(k 0x5322ca916e9e7ed2d5710654912829fcd10d35091e41913270fa549162d8be6a912a7)
(k 0xa5c9cf52fc6155cd158d053747c9ba309a220c1f4c22d922539387cc9c5b3f4d10fd1f4a661218929f45d3fd4e24e829527d34c8921cfea1)))
(b 107
(b 85
(k 0x44c544e5fa858ba919fe2ac1da563baa6672262b573d40f933e6ede8fc1469a9e2a6d3226be978b1225fb2728a1390e949eaa982faac6b0e390bf6df4b)
(k 0x14e771ac1dc6b449a669127508ee8705322c7e538c63bc7c44da207719ee67ea9ce721d13979ea2256b34505051a262a828ce89dbc22a1b33947570f9b7a52898ff679ea76d2e9e5f))
(b 119
(b 93
(b 108
(k 0x29e828fd4b0a185a0a7ad5ce708aa85f2739a2909ea82dbc584e750a8a949eb27)
(k 0x244d67733d1329c992cce70ab9ada62194f3c48aa7a929e2968ca26e251212db1a966b29d131cb27978f94161aa1))
(k 0x3b8559ad0d4bc97a26b1abeb7a1c7750813a843f2ad0551851a554e5f0954093259aa697916449fa39d57414454ee349cf6f3d5567f))
(k 0x532ce967e9627f115a59628f28c52d1697c151f0508fd2f458772444ca3e7ca0a6922d1e4b51f67d0509d574bc4f49c5be6e50912429ea8f5390ed1))))
(b 143
(b 119
(k 0x152779f98a1dd563d9024590e51966374f139c9fbf5035097c7e9ca359520fd3bcdce7559667f052606e75596621ae73fd035094e72a3c176326e9da8193b23dce9f)
(b 154
(b 108
(k 0x25cee7f23c9f04b4cb3c3f87e910793fa5a82905479a482a6eb7aae4f87e2d84fa5d0322b053f59e22b0d2a557494fd4b5ce5f)
(k 0x39cbe6b4a8fa60aa49f3947f20c8f2648292a4492f225fa72a9c97a6e2fa0a86905436524f89dbf52d4150d73abc1ec8f73a52b3))
(b 164
(k 0x1614dc21e6eb095d2851324c9f48cf494a3e89c9417d29559524f88ec7c915092643c0c5393e5589f1024f9225f1a48750b7420b2f53829a4a828ba9f55847d525f23c9f4890ecf)
(k 0xb893f3d5152d42d0541cdd09d57a1c1ceb38ea5a78a7a838f1274526728fa4f3d09f41acdfad5))))
(b 151
(b 119
(b 93
(k 0x41d153c5033d50d4150b049ca703308d69ca4a4bb4427f079e830c546b7ca16789ea8686aa4e0ab3081985252250d42e2a07b97ced0d829eaab)
(k 0xd65492a4b8ee558f65f08959885c55055592e7f24c82a7624af957cfd729269f))
(b 131
k0
(k 0x13349c874342adf296aa48f2c4308ee499623f81ed573b47c1412e5e358f65891e4f821d1e4f8963dbe449bf50b08f49c156612f498d659a0a4f12f265fa309da599627f0bc7e9224e9665f27d52d5)))
(b 134
k0
(b 147
(k 0x5f68a7eff055a85fe9f0897c9da1f2af4cd25374ed44d377f9a28713e979da8681572f3bd14e316f494e39787e4fac2a17c835a6e9eac2a129d293b47f7f87f94240be4917aa16bf)
(k 0x4d53d21c29e3e4890e27b2997bfc1433f5393e41a4e4987ebf))))))⟩,
⟨(b 92
(b 114
(k 0x2c9fca126c9f3c4550fb8aa3a8b102818fe8ba2a2a91d3cbe450e3a8ba06eb1174d53e819d6479e26d2028ca1e86a3a90a2e9e9de1df4d19e262871d7584e5f30f3ed210797dc54da97)
(b 64
(k 0x8d8d60a78a9a289f244a8cb512d8a9023ed4675a061f28bbc4e13ac813ec535f31545a846d)
(k 0x96984891c481142408f4d90e628e0a3c8997c8da25aa11fca31e69a6c8b414717225019696a4d8a21763c9b2384773ed1613f70aeccea92d43862a78902818b2339b2a38289b2652e369d669)))
(b 102
(b 156
(k 0x22a9709ea2d2f77a2b17534154e612d19caa8b55dde4d96b0f46ce1)
(b 68
(k 0x13f414fb45425e02779f73d1018a9de1154b9e48b7d8fb7c9fb4d)
(k 0x494554553911477204406a2948e281892c0dde9893119c8b1e4204e6459562a4d06f4fd4d4c43ee9a7cc5481269361e47340cd13ec8129a87a7e97a6e8b9c3152ac753d)))
(b 98
(b 76
(k 0xaa34ac45043339)
(b 116
(k 0x135163391e43912691049701e9fcd240912388cb3911d4551655)
(k 0x28c8145440e0a9ca4a9f90377a62688ab9e46722ce14d4554e62a4d1438a8ca09a792a9f2929371d4f41fe2e3aaea0fe3d9c9c2328aaf1)))
(b 114
(k 0x414a29b3bd210672893e6d3ac3c5464d8be3e4da758a69370f2ecf53ec36916ef0638b9f69ac552e8108ad352e2682ecc45507a9b1f64bc563a7788a92c6327c90a7a8aa6cda79)
(k 0x288829ea5c8b24d391b46926c5509cc54ef4b8aa498551fc511b43867234a5ca34d93122cb13bc7f13d389de27305404fb4847dc3cfea9065708654b9d69092136a6d12bb))))),
(b 180
(b 104
(b 202
(k 0x2d7210ef9fa5256d754b40c3891a2c8f2429135107f7790e7196244a5225eef225292ca0781)
(k 0xf3210189c459c88d2489029adb49f8629aa521c6710c64279a162769a9e7514a489a5e9fc84f3551354a67685a6e2447f56e7f7909fa353b030c75449b9f95a89a06949c731))
(b 111
(k 0x4ec893f44dea69fa76813bd1b51cb31661bc8d2ce7677a36a3d744493a3fa7e45ad51305b9e9ca27e7eaea26819552b513a4a634b)
(k 0xa4cec525024d8875142d6309f9fd2ca32168f8123699aaa33ba59025a4792cca1207023034b2d692894855d13e26f211c216d034fcfd492b5162429d3bd4611f3f5249fad536e3)))
(b 192
(b 182
(k 0x51b143f8d6136711fc9b9fa791b4bfb2a941537e92702aba8e8da26b106f6b8ff1f)
(k 0x5245e5494eea2276b53f49131ca3b4c7d2f4c4a5a1e9491343d4aabc0c226a6a59515a54b40c5de96af96b3d9d863d5e530b))
(b 168
(k 0x8946d334f52f0fe9f9eab485b6a73f989ba116ad13bc0a6cd728cc7a4c7c2058a58aca4793152533133408db6d8f8bed4454c627edb5815c456dba9ba936551d4b21)
(k 0x4db8d474c436a2698a16909211b53b06f909ea6297e4396a1ad3eb10fd2767e708fea4a86bd9ca8da76e3949133d))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x2000000400401a0000000000000000000000000000000, 0x40000000000000000000000000022222023a0040002000000000000000000000000000) ∧
ClosedState 279 (0xc0040100202000000000000000000000000000, 0x40000000000000000000000108020004001a02d0840000000000000000000000000000)) ∧
(ClosedState 279 (0x20200c0040100200000000000000000000000000000, 0x40000000000000000000000000000004001a00d0000000000000000000000000000000) ∧
ClosedState 279 (0x200004c0040100200000000000000000000000000000, 0x40000000000000000000000001008000001a00c0000000000000000000000000000000))) ∧
((ClosedState 279 (0x4c0040100200000000000000000000000000000, 0x40000000000000000000000001208200001a00c0000000000000000000000000000000) ∧
ClosedState 279 (0xc0040110220000000000000000000000000000, 0x4000000000000000000000000002000c001a00c0000000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040110200000100000000000000000000000, 0x4000000000000000000000000002000c003a00c0020008000000000000000000000000) ∧
ClosedState 279 (0x200000000400401a0000000000000000000000000000000, 0x40000000000000000000020022022222023a0040000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x8020000c0040100200000000000000000000000000000, 0x4000000000000000000000000000820c001a00d0800000000000000000000000000000) ∧
ClosedState 279 (0xc0040300200008000000000000000000000000, 0x4000000000000000000000000102000c001a00d0020000000000000000000000000000)) ∧
(ClosedState 279 (0x20000000400401a0000000000000000000000000000000, 0x40000000000000000000000002022222023a0042020000000000000000000000000000) ∧
ClosedState 279 (0xc0040300200000100000000000000000000000, 0x4000000000000000000000000102000c001a00d0020008000000000000000000000000))) ∧
((ClosedState 279 (0x20000c0040100a00000000000000000000000000000, 0x40000000000000000000000000000204001a00d0010000000000000000000000000000) ∧
ClosedState 279 (0x8000000c0040100240000000000000000000000000000, 0x40000000000000000000000100020004001a02d0800000000000000000000000000000)) ∧
(ClosedState 279 (0x20c0040900002000000000000000000000000000, 0x40000000000000000000000000000000001a00c0200000000000000000000000000000) ∧
ClosedState 279 (0x40000c0040100a00000400000000000000000000000, 0x40000000000000000000000000020004001a02d0000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 159
(b 130
(b 108
(k 0x1033fd294ac1de5ef9394ed13258a064a98725465211862f8c32369ca4e77a3c892548d3496e48a433d0794681e9b2ed47d2315)
(k 0x12b81c54f91f43b48d8aa067c8fb5d49425546779725b9865896a908911b4b1254a32d4998acf430c995f96e5390a3e922ff07cafcb750a325c9620da7725489539daf1))
(b 158
(k 0x649626197f253c47e94e619625c8c28f9e2ac96d0ab3cc955529d493c5355f95ed9)
(b 102
(b 166
(k 0x7fad4c346d450415576134a6448a9cc910d0deb6b39561561e9236756cf94ad19324ee4f897bfd4b5dc47906ab43586bf)
(b 160
(b 121
(k 0x51527161414aa3f9ab2d01f43351c8c552509ecbede958c2ff)
(k 0xdd3ebf2d4a92c422abf4f96a58c945393e58a148da2a278c61f5b28f9fe71962a31274fa2a4bdc6409b24c81de368296a7d559627f))
(b 178
(k 0x86922951748d2147d325552053547cd92ac30e4218942c85276068a779773f5531f52f2aedf3d0a5b2616f120a6c90a9399329)
(k 0x3fd2ac930ce35141876f9ea52a8a360fa851e5c725205353c412597ab28fa7b153ea5a829fa649e2d9))))
(b 179
(b 166
(b 196
(k 0x2c47f2fca708155d9c0c2a34a962419725b96a4c94e6903caacd25c89e156bf27c9951cb53f94e254912643c922419024caaece77)
(k 0x56d1eab2a4b15247ca568aa93970ab4c91a4a94e4f2c29583baaca35f892d852b4c9fc55aa297a920eebf2668b67))
(b 184
(k 0x3e43b556a0912b151c951627cb8c2a2794fae244a8248c5456f5a1474b11e4fbb69f0d0995c95e5894e25499244a327ca71a556d9)
(b 160
(b 202
(k 0x1b2ab38ca7214af106278549e4af2169e102ab2bcfe9f)
(k 0x9eb64f12c42c48f3f8da3d9060ee6d1fd325390a5787696c611e4850dc4f4fd6c94a2a7e85d6972906955932408b72d4449493345ad90d4bd2d0ab5f8fa9f13cb1a7842a1c791f481102589a67aa3))
(k 0x1ee2b5b09cb64b19ea52aea6a909fe78bf456e5a28de28687707f5591e4f87748d3c8528e2a21aa327c485facbacf493c43b9b27893e868acdcd6928e2a5ad6e7aed))))
(b 186
(b 88
(k 0x49495579224c9727d234f13242928c91c773e9daa9064c15dab113d3e9fe789928c9aea7)
(b 94
(k 0x1df3d30ca74d5253fc64a325c9567e96c3f47a5c96a578ff465054555677)
(b 82
(k 0x34952992fcb92d49f28c3ea4a7ea06951f22d8d27fa4a9e9924156f40c574549f30d7e23cef11b153c4a330c9f76a42ab)
(k 0x81a641a592076a3e0a69325565a93e579fc951f23e9921f28d1f4990f429cbf46b24d2a30a34094e4687d4c82c4ab76a64af3b8ed36525324f94d4d26d))))
(b 88
(k 0x2449930c3fdf2a33b40fb2571a167c9fe938998a9daa90c37ea2a7ca4e77a3e7fa9c29d227ea420c3939f64a78878addf21214acf454982e3364814163345)
(k 0x55a069ea327c984c917e64864a7df22fe067e8614c9fc192bf2d4b71f4b94a9624f881c152f4547d49521559ca40d251f5327e9e427b0329d565b95e5c96a4c9fa91)))))))
(b 147
(b 160
(b 179
(k 0xb586a84af2ac32542478da678fe55ac52f1562f8b64389e309162fcfe4299e9f)
(k 0x61cbc9925a49add1d1b4c13248d2152904cc952950d115f9da57897b3d255bc5424b6d8a9c68ea5288894a859261bd40fb3d4b561619628ea4a869262b6a1c55ea15f1516261a84932d652ff))
(b 163
(k 0x5fcf5290b74b93f0d10d37d42949da67c9c86a52494ed9e9932109f4a64af502eb0d424aaa25be1a4f926122af284c92c6527abfc4949125ca71857e27a915b8da60962494bf254932c592e3)
(b 158
k0
(b 164
(k 0x48b0d252c425caf21d865c94e58cdc869564c90a4f926097a5d1737244ab8a8b52c4429164b9869babe52ed)
(k 0x8396319017f3d9bce5930c99ba7b2f8ca3612eb721cbf2ad5d2d64b0d4551109bc56366798615e67cf5374644893e4992e67c942bcfa8d99e558772dcb52c4af9bc561aed)))))
(b 155
(b 154
(b 136
(k 0xaeaacb9464b111a57833e2b4f15d92a9e30a324bcdd570d3252d05fcdd565a95e9a963050775897e122a7266362659f07)
(b 111
(k 0xff08786a0a428968a8ef37036cf61a3b90e4291a6a8fe82ca447932439125bb3c293074a61a40855a2499234812167a56cab2262b1b)
(k 0x13d3bc6c4cb3c7d35d534a48527aa7a529b83bcdd2933e5e6bbfc5195257847aa69e5a92e23c992d4aeabe6e303291739eadaaaa5242c54d3524cf137559464bc95030d)))
(b 136
(k 0xa70b92d4fa4965e8d8a9185fa4be16829ea142b12a4f58388546d073d4a12d54ec92bc9903ba4a95245520bf0d3d546418245fa4ba32928a67753851c34831fc8f0c94a83ca564a4491a489dd56bf)
(b 178
(b 119
(k 0x1e2a141c8b42d372055b4a455d2e14b92a84cf234ab3c55da792f4953d2ac20c8f509462f956959bc3505)
(k 0x8122e9739444e327ad541c2a4b552ca38689bce5167193d3c48b38d4e284f183b24096add2b375be1a214fd3250b41de2949c72f))
(b 142
(k 0x11e5ea84af17d11414870b947cb5285fe953248111b579462848b5f9930d12a27aa12559288932b1)
(k 0x1fe775bcbcb12651103268b253b90e13d324ee9128cc1264a12dc852a5c66782fd42cf0559dd2e4a89c9b54e5c952c9788928da83946c91e49933d62fd)))))
(b 143
(b 154
(b 171
(k 0x3249125c3691a3e97e64a8c771024c916b73c4c31297fa6e78a32838576526352d1b9eabc17d1b41881478d63183cd3cc90dcbf1f5254a53e05f9b984694952b4981e9933730c4f3b8691dd2eab)
(b 156
(k 0x97324b724d1b2e4a308d16dfa5c8b91219ba52fd40d26206812629b9b47f13d819dcb953e36ab)
(b 166
(k 0x1327faf4c3234c92e4102cf4ba36b700f3513bc6d339e95d414c37f82e6833bc6c9133e2aab)
(k 0x9e8ed051fc534943f60a959568dbfc831055b97e5c8245febd2248daad3e40c544e67a157517fa8e99a2282a5a8aa0ec3))))
(b 166
(b 119
(b 102
(k 0xee970618ef4b35916918a69dd0d0d454116773246e23a5d5166e1decf1b0ba1751b3b97a45a1aff)
(k 0xa72dd1d28c4f9224696ebd434a293e244974aa864c8175727ea1a9746d6e649dc2cf1b4092aa28c63f98646d1111b9eac2610fec91229bae4eeab))
(k 0x991678d9860b39dc771b3f51d3fcc35397291142c922c099a29dd3728522286775ad3b3f50d4b9923c9722d6ff145358b0d2ceea0d0c5389eb3c6d16b7))
(b 163
(b 119
(k 0xa10919c9872933d5109ea9d226494650b8cf10aba5cee5199f0d)
(k 0x13d61c44495115eb8d5147d0d0489dd294f84f54e912ac8761bfcf10774ba323c94e369197899eb71258681dcfaab2e5e271850c1c7d14cb94a53ec9))
(k 0x292a128d925792a308f282a231946ccf49403aa1256725e9728d92682a661374a97a9f29c035cbd872b4ed7ea18a84f586cf4151521e3e949e2ff))))
(b 163
(b 179
(k 0xb729cab07fadb64952bc48a563090a2989e325563e885578fe9f07ca35da7f90a26eadb652540d9210a5b17c7f16742a1e7ab1)
(k 0x7aa9c1da9f29e522974f86842addc66ca068713d719262c5037f83eb65ea76d5d0505ba152e4f94e0c98fa7d03364e35090d38d272f))
(k 0xa70f994a2a8f864a854b4de072f0ee3f8589fc9ba7ca724dda488c981c6d19)))))),
(b 194
(b 173
(b 112
(b 155
(k 0xc6b3cfc9942c369c68aa3a8fa1c71a9210e61265631708d214c6308e23b907525193692297)
(k 0x6186b43936388871c51b4d10e419166f8ae49a2e3b92e45c8731c8b4693626c714d4c729430df24b9acc73f0934b9868b90e80a0f15))
(b 160
(b 175
(k 0x1494551d5dc0c32b4698a8c8eb4be934d51c5e4b962e5e8ea8f3f)
(k 0x8adac4fd3279d657554d490fd61ada86831b0c8d9598a6981acab6b4acfd54c2150e46a2c4ae9a60986932f046a630d54e927993f595315dd675e65707))
(b 136
(k 0x2427aa0e8acc4485e2a3a96a9840cb60e759fc13af5a692178a168aa5a56c931fcb105b4944e0e8d)
(b 142
(k 0x2651d3ad2134d15)
(b 178
(k 0x3c69225aef3c4da1e34938c6d0b3bbe5a7e984d322d2261cbcf314d5d8da8a93b21077c754779a0313)
(k 0x1862aa6a3a229d6359a67a9c67e84bdfb4934d155150a1c7212652d0f34698a90a2e48987073f53b31))))))
(b 155
(b 177
(b 112
(k 0x42c6d09923d62499225725ce308d589c63f0ee7192e631060deb11b4a57e8c687)
(k 0xa4bc414b07265e2a2aba8e878cfd0b0ce51a5e47a172d9ea45130e34c60e9d25edd0ababf2d58d75574fd4765e27f2f15f8590e8b55c2f9fa719be7a13ae32aeaeb1a6d3c60f19))
(k 0x2271f464874bc9f90f01107898ee8aa564b52b47cf128d1580d9c9fa1695a5a8a8b6cbcdd2cd2952c99454f386863bce2615d44de695cf53127a409b680c660f57))
(b 143
(b 165
(k 0x454ef2f44cde4c966d309d8c9ba38899274a328663212328992d44cc24b9668a9154652d3e4ef3f)
(k 0x4bd3f4652b0f997a8e0f9a7b1db7074850b3c44b889d1d3b24d4f7c9e24c4f14542060e489324d9668abe5c244d0b75c3423a7f97a168693f25e3e9088ecc519484c106d5260e90cfdc2fd))
(b 131
(k 0x23b15485191a67ca0e8cbccc33f50b13a06d9fcf55747e42529226e9e296a160913bcfc853762a7cc0441cda489e27a9e685a2717)
(b 107
(k 0x809bd3ae342d1534c2750d9e9c685a028abac2460e8b901364853acd33762a79879c352b45d1f85d5c8fa0e859fa20ec313d809fa91365c6434fd44df33f)
(k 0x86a2b173e50109ec1e2e89c2c4f616fd))))))
(b 161
(b 104
(b 75
(k 0x3be335d48408331318e2778aec6521839829d2ac2b7035261e0daef304594fc818ccb4ae8dd46479244f996a569890328d57152b69f93a8c9e60f24298c911c66227f0327459779671d)
(b 123
(k 0x9140c318af153cc1031d4853a81a322ef193cc818db31454ae8d2921b48d206329890a8a95e25b034653aef)
(k 0x1fa7f4543f896cec7f18c962c28d7e825cb47718ddea302360679a751529877c0cf34c443318770aead841e9a4b474872a95b475fa5310cfed11462150316491236a61dcef3044e9a27f7e9b2a9)))
(b 94
(b 176
(k 0x4d9b4f91ac8b2a4c716d8c847ced3f9ea3e6ecb4af068ceca654a966f98ed3)
(b 180
(k 0x4fcd114645886548ee164ae8d06fa9a76299be358534a6d3689027f1526f8adcb5a29dac65247f1ad5d274969b14996a3ea585767f195254b71a7aef)
(b 178
(k 0x11661718f228a9696a346b6043bdc69a8c13bf0213577a9aad8d6e3aea3e1df2d23696b19bc0c23f9465a9a92e35b444d53a309823f8d655860a2d5b0abc0a92aca6aef5365a81)
(k 0x25a34ef28d2d1eaa93440579ab8d1a12b25cc5f268856da30306dc0d265b0f12d52d313d60f1f))))
(b 204
(b 178
(k 0x15358c1bc874e82749669469575d13a5090e09d25b8d1b4b214af12d3bd1a5095657c545093a4690a5789d234af36b447e8aea5b1668ac68098e38cd60dae34b4a3525de81)
(k 0x4e9baa49fb071b26ea92989fb2152cf54a4274de7e95e5591a4290259a971d1313692b7c9867e9661f27fa49df0f12ebc8c29691a698f230f2b575f247dbb15))
(b 74
(b 166
(k 0x1150c69d91635a7e4daae9752c474a12ec9d2595662b8c8a94356d755866a628b0c3d4b9f9e655cb4287154f5194751a42956d3)
(k 0x13d8fa5a6ea1e71c1c7190a6cac31d0ab6c9ba4bc54d30bacfdc62ad3f274d3307021c71da58e3077cd4da518fe6ca3481284abae8a926c8d3cc4dd6c26cdaad946ef9688b1fd6d56cc328e2b19))
(b 64
(b 214
(k 0x4ec1cf946427ea18c93a8b93262cb4f5262ad9df1d)
(k 0x12d4f5313e4f552c2973f96a7b1927a81a32a5852cdee3346927ca631d1034ba5aa59ba8c88ccadf2184791fcaf69c544fdf22b6a5cb63269a0e909033e5194c54b8edd51f))
(k 0x3149640a74ab21496a0e90a627ca2e9ea34136b3388f23e51f45d192653a26a9ec1d2d25a8bc0d1946845e5a9aa74a14f51d0ef819369923c4b5c69e8da7ca328d16d8515))))))
(b 173
(b 97
(b 71
(k 0x10141cf929423261369bb5b0813bc53184aa52d24990c0cfd7578a627aa92256557cc4c3bd268a94ab3099498c226455b450d2049b2a97226a9d234f1454ab34cd21e296a2a9934c8d2cd4b03)
(b 155
(k 0x14a6d244245022890e5d9843684ed95754b48d819ba9926c3bacc1e25dd25132ccaa369033491a8b)
(k 0xb91ac5c836711cc472342e4be2389644cd62bb44c10993688e59a065d907608a4a064d0a4be47e819b4e20966d22cbb46a4c9b)))
(b 104
(b 89
(k 0x52c8d3f41b4635c9524698f3f2cc18eb38ca1a899531505caacc63891a7ecc4219492cd074c49944eae468b2ef)
(b 81
(k 0x4b582515c9bc991034c8fe5cb44731075cb7c3f8d61ae06989565c98cfd037d4e061b9faa9)
(k 0x20408aa92044b14eae3999c932cc6b048902b9378a6478fe1bc99498ce365525984cc0c206923f926372ccc717)))
(b 160
(b 204
(k 0x15306b5cb3646a1d4730c4c68efd152619272b)
(k 0x1724dcfd31262137754ae068c92d6269289954274ab3f67ea9ababba636111a609266f9524daee2c635ac26f9bcf52a42350235a4c9b9f8accb54534d415754354e2a91))
(b 132
(k 0x7891b194c41233fa9a2a55c0c9b24c818a924c993f97238891234bb2666260936fd)
(b 146
(k 0x46d3693072ac9d4b51d4542adea4ecc4fd1154b60221cbb7ea3b191754fc812eeda83a2a27f67524c14556156e5b03)
(k 0x913c543374ef44c1b6b64593660a9ab6a028aa2661c6459cee244c1584ef56cda61a2b03))))))
(b 155
(b 177
(k 0x465e209ea8cde9faaf19454dd96c3425b6123cb325e7a1b66238e3223d19294b32ed51a4c1c15d2e9e9c6ae9354ed493c67efd)
(k 0x9fa951547c6f25a71a0683881c75134654a8aa1c96a3e8a8295baa4cb515869ea899155251938e0f570c3c75e63388d21c8111d81a1a99639514fdfa97))
(b 143
(k 0x1fc8d4344fd3d80837b850144df26e886be4914fe0f2d47406d8cc1cdda6a1a78aea13a96c653180c84384b33760e10e91374a34b5132ce02618e12451330df315)
(b 131
(k 0x4050745e3213b17236066ccfd1f3cc798b1d352d4fe024ba92789868b93f30dfb2144c45d2283a3e2ae9fcc626f5087244c352e0289848a7669e1d5f44cc74b54b25ca5819eb15)
(b 107
(k 0x27b073f4f940c40d4a80a7a27a9d7ea1a46cfc86a9652a3e89bd455d013fa067c878a1503374d95298622e8d1bcd322c4552c852952315)
(k 0x40d133c50d404d911748b0e47a9af91a686a26839b22c31744df2f5))))))))⟩,
⟨(b 180
(b 104
(b 100
(b 190
(k 0x9a9a479014dd4d2488e35d2649ba264493321)
(b 166
(k 0x13552d050591a4794d8d61dc811e58f3f46c2d68d1c4d69d902229335d)
(k 0x4fda7545b20e87a268d2c0a52228aa40d543cde49102cabd5d4d435a775142d67610aecddca82a969a8664f375604408b35d4d67f19)))
(b 136
(k 0x3cc854d465474d5615753152c3f8f2488914fd212ea6214db6e4561605794c49a710a8d85caaea329887f9089b9f9e687)
(b 112
(k 0x949c499268b244e4494c64911e45966a77a368f8aedcd559da969bd84aeb1a604c0a42fd59d559483fac48d21ea34917e4da763033b1e5292e6708f33f4dcd703)
(k 0x5453f52c970555192e464555253125cfe219ae449e44d5194c5494854643a14a49c251842a8e0691))))
(b 94
(b 167
(k 0x2969f33cb3265490b31556d45825cec11f699daa69fa968b1699da7e9b70c0c44d819aa8267a9a94845cfd358c86944d2938c99988a5e050b3f5314d440cd9158d394a264cda6c29d)
(b 132
(k 0x1168fc0cfc464d2b49c64c8baa49035d2ba9ec542750e2b48ca92819c66f4545d2049f265174b)
(k 0x13f5249ee050b454d906c97503ae9023ca1640d313653d8a9de9726a1ae4dad5159fac277a9228d3f4c5493be971f2da13f50a767a798b552e926ca6211b6d13f47a76bae3)))
(b 114
(k 0x13f2b4b3166ef115050a3c09c65753f2052e2195b03)
(b 74
(b 100
(k 0x34c27f1950902818f381136728f24ee6a8fa36b5181589ca9fa3e1173d699c74b1365885367f194c53b52dc69aac21374dc0c3116445205a75d06b988aacbd13155b4b0eafced5b059bacfd3705)
(k 0x13519dc090a82c64d3575610989555530e0aae870a848d4b9a65593534d4b5690b03132cf07f50aba5595ad9))
(b 64
(b 167
(k 0xaa89637ac51536531464cf09b9f850afed240b024ca97030baacd3698a969fa429d)
(k 0x13f21e1e519204d940e7e79e051b48426d2e589c60b3a4d46768f89b25cbf40cb19fad4d38f22c59eb695581a3e6ca631513a4589fa848b365812bcd31a69d439c60b69be7e8b1c7492755a4c9474b))
(b 204
(b 44
(k 0xcf1e48530ca32b44fd054d90e58912a59a690a7549)
(k 0x2850e42b64792ac21562448e20b30557479454854d8d36046f1a74b0b126c541e63e7e9750eb3166a59ca719e62c6426983cb8d3134eba16b9fa7698a6e0a9d))
(k 0x1819aa0a9d33cd92fcad)))))))
(b 176
(b 204
(b 142
(b 195
(k 0x9b2448510a59a3e48ada9b974a3134a52d2a1ab6b9ada9b8bb28c81244af297226d)
(k 0x70d5d430efb5a36a5ac71f4dc25e3ebb25270a369b9b245b3a9790746d738f9b41b55e48a5ea594aaa844a2c6d2947159a6ed3))
(b 136
(k 0x5b66b5750cb598e8da96b1c7c36a3248a7e9bc151305760b6954e8608dbc923699aa7eb891f4d55d4dd0f3b)
(b 130
(k 0x4bd0d3f1e52110f1f)
(b 178
(k 0xb189ab4a311a69a44296b156aaa2da3e7084db0c8ba19b4ef105a1839652909aec6b68a5ac6268f9ae859deb3)
(k 0x5a66aad1819aaae9089adad818f922485a69f8243914490b41284714a4a542c21cda2894a699e6aab3)))))
(b 104
(b 132
(k 0xdd2451b26a1ad3baea36b3)
(k 0xc09ae6b035552936455d8150e6a94a6f1909da5cfe608d64ca5248cc490aa22324890b6d365512cd7d9aa521b29728d031e491069369235d98a345450328e768c95a48a52ab))
(b 94
(b 132
(k 0xaea3d1908b8ca374152c8c9673513b97cf51f)
(k 0x4c60a8fd053f08d82a3e8383be3eb28dbaf9a8bb6d4a4a1ac658ce12acd9829de2068d3645d09998b02349ba67a52609b6775d2249a8dac0b12979133d))
(b 114
(k 0x98b953f44cef09f35cd427a633f94667c7c9ba6a989b3050ab67afab6a3e9a8adcd5055b4bb8189fb3c8b2b4853666210a598f335234c52ae7b3b)
(b 74
(b 244
(k 0x4dc9ba62429ba67d04829a6819de9ecbc1b60a698f2678b2cc55d11b4db4d515b5ba6ccecb68abb02bb576325093211aad1e44c9b4d381842b02a0aedba2edb335)
(k 0x2a731374d3081a6da72f414d919169aaa6c99eb6836a36623167b3b))
(k 0x1374c54b545211215da6244a7a2c72f46da7410614c4dd1e6822ceaab2ada67aa234e7b3b))))))
(b 168
(b 182
(k 0x26ab28ab7538c36adcb147c36a3259a92a88aa98a948f99e2e91ab6a329894a6e88cab5814c42054aaeac6c0b74cf4e82de335d374595baaea92c0a94cf4c4db4d)
(b 178
(k 0x10271d2cb51b58d2ed3d2924e899e24bb1749d9e94b8109b9ba5e9998613b352848d5356209d99cfd4d4f537718b30fd4da86569c2219b40836538c29ccb024bd3540a754b5d)
(k 0x15d6053514ab2a927acc53302cec33b244a53666a1366d3769257c6c376a231d81535b2bc8b6a746d2ee620ad46ace926784d6da6c966a4d344ef02b1a97612dccf1eaa5ac62a74b55d63c0a467b1f)))
(b 192
(b 100
(b 104
(b 178
(k 0x2cdd4896044689ac08de05937a34d959581ba9a4aec84165571beea90a3ec0a050b)
(k 0x3cc842dba790a526babb552da5b5472d64279a36aeb74911b3612ea90aa2ae933315e40d640aab3baeaea7795f2d54b4c62697877b1d134c61f03))
(b 94
(k 0x8fa16892055d153576065748d27cb5035baa0632b49eb051615d581348c740932b48c7585ead3)
(b 74
(k 0x2c5291618fa5258bd50526eaaa822c61ea5c0c31b05baa9ab084bd954d585af0de30b4d3dae9020b16080c0f13d58a0b7534f0319)
(b 204
(k 0xbccf4f555cb134d314a50547c0c3699ea628287e9bc87204b5aac84484593360aa590319)
(k 0x14b4146b4ec8725cd32b43d4ea448636285892e795a8ba27b21465029b08ce05364caa2b490e23e9b34deb61)))))
(b 94
(k 0xdb5740c9920569604f542c576ae829ea6ca1620b5d2d4a552e068d47c2d4f54ba3e8da973d07acf566a594a639de369022b55d29606d3)
(b 104
(k 0x1192321672907f3c9031925eba60aa2859b436a06206a342a422bb1921c7142db21e80d63f6c9e5494a50359a34216063d52940d664b902d3)
(b 114
(k 0x8b47c3c91a4290297264ad28c409195853140e0aa4a3e6d)
(b 204
(k 0x2b5ea851e48122462942dd082c84895db64364fd57642a596a0ff051bcb552e32b3)
(k 0x136b32149f36531464ad28c4660694a626ca3420b75574466ba6d819a66e9b207f4da76b37ad840bbbac4d5d34e0626d0b52d610c140836ac51a69d7421505224975ddd63269))))))
(b 196
(b 182
(k 0x6051f41236156e363ed60d6ab274cf949a611f1b31cada3dd51f16a2eaa63698a71adc26cde62a8e0cfb5a3ca331dea1c68fdace551cb15a9fb4d)
(b 186
(k 0x5998b0b09169d75490122b3c0cfe1662a36a4d341767e5593a628b32ac9d58a7609dae9673f315497193723cc70f2aea74fd46da775)
(k 0x4ed032ba2976954434cd248d76765a9eb1b47ca5a670b4bc52e66a3a3697a169f8e313ac0826d3b2f51dc6ab92f699a434e5ebaa4440adebb19)))
(k 0x58ebaa5cbcf544d1b47c9784d9eb772d44cd36a3a3dc6ab9418f83fa6d47829431fc9b1ad135b4dd4653152c853b)))))),
(b 188
(b 155
(b 177
(k 0x5754957d595053955d4759d314ad4f33d255441b51a4893247840afd4a549724996b5b)
(b 202
(k 0xa9a828d25d4d4a56b2a694a94af22415a4bdad6d575f614a64c0ecf2f040c0c975295f47)
(b 142
(k 0xa0d7d2f56d47)
(b 113
k0
(b 132
(k 0x1232f2256725ca89f6a0a5208163d1c10367c0cbd31506069d)
(k 0xad9ddab1024baceafa8e36e046109d83ace615f6678a9c0d6b4ba8ed14e440d4f50d8e1deb6afa5e8cd74102ad68b02948c0cbd2951d41576069ca3456e064baaf2b))))))
(b 113
(b 100
(k 0x102c75746312c9322d1b26cd145c54aa240a2e45a3473153ada9e48a62dd15758d6bc2ae698ada9b87f44d377dab721)
(b 94
(k 0x144dd0f47933c1451f678c22b926529ca8d)
(k 0x79558a997e40a940e4f2408d2ab3fb64528e2468c23c9ba972242352e448c2aea2e908691e48b55b3c2054a3c99e498d20fea5448b25d89f83a44ab77d1caa9a2f0703ca253654d351ac9)))
(b 190
(b 92
(k 0xa6a8f5141d411124eaba499a24b99ebb121a6a2e9cafaa399ea0b64345bba0a8f03)
(b 104
(k 0x50e03655ad5f1b51736440d924e9b28b8809ccda712445ad2b8095b8b9fc9b)
(k 0xa9a8a247910e34a743fa0636a649109d37aa20de69545565d836d955f45d335d0695583cc84dd34d3a489032ec6d4ca4c176d380a928bce4678e23c8da4895d484891fc552429b2453ad1)))
(b 197
(b 92
(b 131
(k 0x4d3fb64a922c9b25c19d369792e9d0bf19cfe498f189a9ead)
(k 0x9b0569276b45ab615a4ba82814d9cb93584232a4b4281b58d695835a76b672ac35d2a4265164f9365689d36491528da274912b4974982fa2ce52b44ba6d0381226b5ab6959ca78848a955339))
(b 99
(k 0xfb274a541d391a6a0a9a83d249bb94f1)
(b 85
(b 131
(k 0x3b8d46b4c926ad1029133c891549715a9d12f54eba2760e758a2c956d5268ea5)
(k 0x60502990c7409269d2a6a92fc51d5b4e5075c97e35aba4e55d54a57571525748322cc71acad2e4de4b843ae46b37c17d324e92e6340881ae4a93c4d9528973ad4756d265fe2ce5))
(k 0x1264eab4692fcc91294093281d74910f932491d0acb39021ea6c95c92e488da4a539565614ea94369265f8be489722a86d52863ab681ab53ad1))))
(b 204
(b 92
(k 0x47cd32f64d92624d5235d253713a3595249d6c276b64899e4bb94c2a829ca3eb0aa232537c086d3ac91525372d675d6ebb2b0815699e499164d92e0e7016054f2453ad1)
(k 0x2a49d484af0a269a053924ce50da4e922d10f12ee92699ca57869d7d3a9b))
(b 92
(k 0xbf8b896689fc8baa48f2c50727c93073559324db3c1ce0e3399e3095210234a94fec9206239d68b9f618cd12946f24c4989a31a82813f8a8c1cce9ca747593a8b8a3afd5345ca93f926ad)
(k 0x3244097649932c319c9d4dca519294bace5)))))))
(b 184
(b 132
(b 155
(k 0xa90915590a44947574694e54ab92c49b26424d7e264b14385124d5107fa3a64eeb311f1fc47c58c233a2e57410e67a9d1d17baa7443a72488d2528a554502689395453297)
(b 120
(k 0x94a94210aea95459490a369a4a38da94ce49707eca53a99097528d24293351)
(b 190
(k 0x574448db215144bce5030ad558e23690a688a35107f9490a308e217e7124cd13693699)
(k 0xd35d4848109d296a24ca42a28923174b3468e9c81aa449d18c97184c2a645293a81ae9494844054a4eacaa5a9b514e4e33f14175a925769a9b))))
(b 108
(b 113
(k 0x13f2cd21274af244611a481364e5524dd)
(k 0x2944fdd652d751f3e489524b2a026caa252c8481926a4a420975d24ca5989f26955da69fc1bea2349225292657932c10932952e8b9621224bd759963551224b1aba3eef))
(b 100
(b 182
(k 0x2a286d5ceb04bd7662a996aa6d951f)
(b 212
(k 0x2af171079f982164711e49b2d487a9860965faa5204135519f902f9534cf0a9c067e6099eeb132a69365a9de204ad24c264eea5344319a4d93168726e7e97)
(k 0x133515b57d26214acccfd71616a2bea2e409e4a895152cb2aaeb6ce4939f96a72936a6acd2b)))
(b 204
(k 0xa89e481aebe4a4902eb040cfeba5aa9257a42b79a29722495820692ad55cb13ac0fe973892677aceba2ce426d)
(k 0xc305b95e59e84fe202992cca54a4e33f166a4922308ee4d9625bbbc5955a5b9233112e579364f92645986c1)))))
(b 168
(b 190
(k 0x1175c53f5944eb75455241b4ca1774946b1a489324ece42352e7288fb24996ea2e17f7d5b4bba4a9b51)
(b 194
(b 202
(k 0xa58da5ea6912609b4be9662cd1267892a68c2c90894da2ef129a8496a608ba30aec2fa6d389174092e489b2245e2a68ada25768d)
(k 0x77c5c9f2a49d5345dcc13be568ba5d1b13a4699289818cfc9927c1de7e849b49159a944e91a59a3672a26b128e9789bd6d3f95a26f9))
(b 202
(b 189
(k 0x13f14a649e2a5aa7512bd4d10281b0aa2848e15e2ce848bc5792069b8113f4b9225d94a469df5d)
(k 0xaeaccc90c0c35659f98284c7d4d45c206ae17e48d5c5e69a77a5ca5ae94d1de27f5f46d5d3745cc126f032b))
(k 0xb2a362e36d5863f3f103649665d8a6acd2f2b))))
(b 160
(b 190
(k 0x6193ad3324ab2921324da44a5304b7ae956b891a4e9b5450a29ca92d9036a64851e48d6984ed6c9930eba2faa52ae9351)
(b 194
(b 197
(k 0x275190775993a69b0a64a9289d942368e97ab2b29a689a336d0992cc913f98210136cbce22cac14e897e849d5c54146d741dd6697a3e8991f4ad375b51346a934d)
(k 0x3ad624dcad2f097d26ba4caeac15b4549a68ca3e574c9524df95d34b5))
(k 0x13a2cc9d34e9b5d2d4c081e5664e98648cbcd94debaa2cfcc1)))
(b 156
(b 182
(k 0xa8c5c9b34c52ae6a296b0a58ba1b7558d7759e9269a3eb288755d1726c97b6cfc5894950d2b4b859a5c8930d3609744acd1b4d14a2948693645a24b76492e4681499fa82632ec77c9a2566b5)
(b 186
(k 0x4fcae8b35d48d614d95b4b5325459fa954d11ab1166b6a72a2a571f052dd4b5144f20fe52b325c9365148884a4460612a52d5034913252936a684cdb45994a48d74852051b4e6121b51ad3)
(k 0xa4cbd414dcb542484a56c0884b4d37aeaea8b96a035acebb572254d0b6ab6bad347e7f19)))
(b 166
k0
(b 200
(k 0x9f9c51924264d34b116a90ab68ca6247cb1a6a3430d512ce422ca9a779824891a4084ba92a526430b532584c9fceea4a441dc8725ddea4a9ab323652d3)
(k 0x1754e42cd2e559d628962a4854c7c51524b146ca5313ec234932acfd5893a809f6a48a4a04b32ac498fe389a26d23ea4a352e16da5a86a7a2d2b1ad01202d1226a92e5d721))))))))⟩⟩,
⟨⟨(b 179
(b 169
(b 192
(b 113
(k 0xfe48946a547d3d3ac932c455d12a4a3e779d6c90adac7161a94a2c626989d69d)
(b 95
(k 0x276baa89133b3c40adb3a335d3690a0da7122469648791c44687e7e964695a53a45de2a52924f91ed6a6e0db6743b1e4f5734deaeb109e8429d90a724f9ba48912eb)
(b 101
(k 0x14b4c54956d3755ca59d698b84296be75ae469912589d68fddc27672a5a7a13b79aea333b)
(k 0x15136a343f26435aeaabad29fa94d34f44c84493248e7e7228cb1408ba0ee9faae6b5e4ad30491192ab9e27f52afc264819cabaa5922258ba3ad3b52cb955cd747d3a26cb92754a87))))
(b 196
(b 113
(k 0x8fc850745cc14a447c794a64260ac4498feeb)
(b 95
(k 0x2933b2baa5a429b949479fab14fc06167d754b90a92eb)
(k 0x4fd252913e41e92a89ca0eba0aca9f21cad51e434b1498388d2ac692bc9d3bc9915a8758a7e13ea32e4872b5a61fc9f2e53b4c5d75d05fa49ca9fa2e275472b57745da6949474a5d739)))
(b 182
k0
(b 168
(k 0x1033b1b4b493f4eea22eb3b40b245a4da44aec0fc8727d3736d7519162a79ca9faca5f4e55753f9d82267ec95740fc8dae88d206fa44ae26d2469339)
(k 0x29662abc5d195056509cca53135972d32251f)))))
(b 177
(b 160
(b 113
(k 0xf3513c45593a469e3295a50703fd6e92988adca48322c89a7cb42053a5595e449233d)
(b 190
(k 0x544244999eaea236a2931a5a8ae246a943048d3cad228849b05221c96e135514f5335d)
(k 0x1515245a52954526af97f2d3423fae2baac246ab214a40dd55f94ad224d5d2367b3f0499b64a29652b48a8ad2931767ac1)))
(b 168
(b 188
(k 0x499b54f20c991514f672b094aae8aed253d546b6ef56456d62275124894ab5)
(k 0x167394d5434dc56e6a9fa4aa52ba9aad2a88a32c5695667b57046b06725767b3b06d51aa2599b22055b4fcb52d2a8a9592204895d88d1b4892455b4fe7a29414aa360966ad9b4d92d45d2eebb49))
(b 188
k0
(b 166
(k 0x3254b312e65896abe8c169c953b5242d47920549264c12e56213f40856a34c1b4a4da73d)
(b 163
(k 0x2b729485493ad390a356d1a3f98277a933515b9f962a8912cea7a1567f4f55956dd6544b92ccad21da725)
(k 0x4c43ae7ead98256e633d3bd3b2942a36f4e4a5318575629cdcd4122549146d3779754f4a515f3495a5fa7b5d6089d3ad6b25))))))
(b 153
(b 188
k0
(b 171
(k 0x27e11b499cacea896a9da3e9b8910aba8d257198be5414841e53167ab6a4ad24c4b562d695754b9fa6f3d149575825aa42a2a76525215449d3651f4de6325)
(k 0x49409d60d764a4391aa29490aeb664aad93d2353e598295b377a2cfe52908af8e29d34d3d324915a55b27eaead29cab69b09ca76bac11459fab68d9abf4b5)))
(b 145
(b 168
(b 113
(k 0x9ed252d3953f09d9fa7a46be44d90625add5253f40a94525929688a2767a7897689)
(b 197
(k 0x2769f274a909f9dd2c13adf7c91a54ce437d3646846ced3e8112f51df2930b33681b526711fc9b6489dd45654ea06235e2a5)
(k 0x96d249d4ac893e447e92969ca9ca569a82753eb69ba6c5251a52848a7cae93aa52bcda81976c1)))
(k 0x52cb44b65eaea7692b4cb50a36989ed3d373c536928369a7254644e692f96080fe8ad32e69bad2f91473d98844cf4b290294a7af93c56b0d4d513))
(b 168
(k 0x81524baa3aaf691dd3728e9aa7a3f4814953da88b0b253da2cfd2d14996a7aa29aebb913204d709da8a7b779a87f1224eb5c9b22e7eb5)
(k 0x13f28ab48f198982aba6e92a72495de13d6b9e33f044b3e7a92c84ef5ac353513598a5277a7e28a52cfc4f70b3952d69a3bf52d))))))
(b 155
(b 169
(b 192
(k 0x43c4c21e5236902b2a3e2e69d235074cce5691196954ab48a50b352ab7295e53d34d6540eba8f9734ed0709d63ab6166a534c97b9a9b2944e72a5cfc9ca76aea268196a978aea9ab394a3f51)
(k 0x57eba9cac6b2a7658ca429632a4aa29ea762a2aea7b3f13a64826566a4df443d74da2c67b398bc1d1f))
(b 177
(b 168
(b 188
(k 0x27a9d2ec9929415abb2356215b575293a811b452a925dac21271355ea22c33b9ecbc468de4094a5a9761b526228f289)
(k 0x15d27a49a925da76c0a5c8ca4aa5224468a496652d748d6cc9f99246e3499369124fc892c67b390b3a7ab69886d4c49709dadafe9ccf4b3496ae2b7354f55d5b4b39d836a34812dcbb11a5da269351))
(b 188
(k 0x146814e454e7b5d2d45c91a1e54689)
(k 0x4e5574051f28d495d5694c551272ada33355542052eba9a69e8575666d4a48fcf535524b9b4e722e2ab1b455c7cb3146d35248909328cadb9c049ea9228cb369bf6a325)))
(b 181
(k 0x2a3256e8874ae5a64c053f13d5264a9fa8ab3c34b544d35)
(k 0x12b929faa396296c1d0325e9aa0eaba4a4996aa5a8f134a49fa8a13952a5a0db7140c815452f3f434abb4cb59280ce89abcfd5d02964b3faba565da5c4e8da46a572d2d63301))))
(b 169
k0
(b 143
(b 182
(k 0x1e29ec5c8fab651ceb52d4f3c52f0ab92c7e6212e8fcf565555459fc354d4d52d)
(b 188
(k 0x11a81a62eb1e270cfd2f47d1702067e4dd7dc261a9aa789b4fc8d97846d34a9a93314d481296689033f8f87f2e53b4ac8d8bc1d19)
(k 0x53409da767e98c962e789f2fd26c1b4dd525829f992788b8bc549494dd98c34306561772f14da4cfc9d899fa0daa51fd3b13a52b062f07)))
(b 165
(b 113
(k 0x234d90c6758e652822a24a54dc6196a74f1)
(b 190
(k 0x4da24792340e26d5689a468aa42972990e26ca9436830b4c893acc39e94a6c8309137d063448e3651e54d4ae5a9d)
(k 0x13d56cd351c2355a4d9124b48734c8926c4ad36eb4ed344f51a16d24cb4d35341369d24cf4f1c484ea6ca51c47930cb92b6e60bf47a7a759fe8f3f)))
k0))))),
(b 179
(b 99
(b 90
(k 0x599e4631ccf14850d0e544e3a789670543c43ea24096672be444e6a1519aa93138ebec2a8ce1491b99c7944c8b6d9f61547956c65245c29da3e3848b44d1f274911e4bb07)
(b 104
(k 0x530813888994cfb3ca069d28cb319467)
(b 111
(k 0x8b234a319c79073408ae2d91e3387d8bc1b3ca7493)
(b 62
(k 0x20e2f70a270547c50c831cd22468ce38966571e27c85e96a16819f6475253e5033c62675)
(k 0x6545a44551746319c9d0b34593a469c43a926839e441c8b3867e5f9f672a0459a0a8593a7d892d253542cf91ce26eb)))))
(b 198
(b 90
(k 0x814853d3c445cf39e9170b4c52d494e5)
(k 0x89a8c8b081c7526519522071d4593a72a5a22d132a4e528a430520a4e90b27516798feeb030a0516116f11849f3c8ce5d87f1e45915c22e3a61469134148b42d03204829e6819053d503899853ab1))
(b 66
(k 0x48bacf540c287058e852a0e163fa06b311282a0651882a1a8195d4a878fe58afc79b945265281a767a9c2fb0735890623e2b5183fc14b1274e55485260b1d495294b5033c51713)
(b 91
k0
(b 209
(b 95
(k 0x29298cd54d13fb0a2672966525250d5134b4813ca62f911a7986eb121e82a16788db3860e89)
(k 0x3fac43f9223baa49f18c295224f93a11338a34815881dafd12731073b99a79a3e599ca89a8c28ca606e791fc8d2448927ca3838a69e4551c56621a7ac85053e5030b14691248c1cc283))
(b 95
(k 0x107a48d5254d53d2cd2d0aa3ca240792dc1d3ab1)
(k 0x589cc5b13e830e6519125888ba457e7295c419521768311a2dac53b4dce644947130454191e4fb84115065d9465f8f940d4941d2d47c893b82aa94ab0f29d225627f)))))))
(b 161
(b 199
(k 0x22e8f8c73b02ca1c86235314d529484fea90318baab3f93b2c9521228bc2d2141c85a0f1f43c868b0b341e421949d1cc969d6162da0680a1e9b)
(b 204
(b 175
(b 99
(k 0x3f38a34c53740c66a7911f8eb0ab3aa69f91f90a6285a6a751499ea5a0a3494863a7c8f289)
(k 0xbe9d2c43f822a44e60e6b12750ea9224bf28c4e912488d22c49122486051559cc911c489378a8cd5293d53f47d2d524b28b))
(b 181
(k 0x2cdac276c670b1c7f4ecb128d01043398b5964fe2f90e48602a90791bd2211a7138c6f17491449024750b4ecea9b)
(k 0x4b44f676a4a0aaaa7f213e408bbfaab3f4c47f82a6e26305485499dc7439886ad9e65ad5b4c4ff0f)))
(k 0x519173b1fd1316d4b40447479276264753d8fa0e9b)))
(b 167
(b 91
(b 199
(k 0x485562c9fcbf4ec932cc730eb2ce3a94a2e83a3e9090c43e9e75a3e9b)
(b 204
(k 0x23ea3384932429b8615ed5f899cc7f2cc3ad1e9f98a588e22ca6ebf09d879d68fa6e7083ae9f13524e14a5214dd1f2ccea9b)
(k 0x2431f395131138fa0e6d9d69b91290962732cc2453e59a16bf1023882ecd455484b34493f53ceb47cb34dcea9b)))
(b 99
(b 175
(k 0x1133747c115222450231906598e26286cd3d0f29f1f3853739ce438522448e25198a08123a34c54e9668f88158d3f23ec54850b25a408b2baa7e85d7cf34d23ea69e290a6218b3183a1757)
(k 0x432cc74714d50b40c122751e6529883ad0d2d42e3abf0e1a1a1a94a6e87b945261e29e572873f4c63a58424662a4d5d4d8fc1c1c35ba1a669da022aea350d4d5acb38f93511d39275433166f21))
(b 147
(k 0x4fce12fd214c55f53c3fa2698c3d3740441d2651d5c1fd5343)
(k 0xa4c860f571c28f946a1acc39a623c8cea191ebf02fd224320d3ea1a26478fe0bf074e966c7041aec9d2acc22ae911e49d2ee0e1392ca448f2c49d28c9318c29ad94891a0b32d2ecb1419ce26a9))))
(b 173
(b 91
(b 199
(k 0x4956341c931fc2add70b1cc59)
(b 184
(k 0xf2ab33c7136c9d204891643e4eb559126d926730eb44cea4ea6c759664893f3ad12bf)
(k 0xb13e4eb47c449d67cd3c9aa5a4fdf31311f838fe989f29ba1641d293acf9a7853d630747ca4be45942ceb89d3503)))
(b 99
(b 73
(k 0x112f10bb4e95b44c1c24a8983a02e5031c1d12bf)
(b 79
(k 0x3c41e486b327489404a983647d4f23ea7d4d772ba030724c989ba90a6aa7aa65ed5754d5fb3883d25214d63f13)
(k 0x11d16c10e3e2ca448102d9c62644902318de9d02f2c9263acf90bd010e4494b289a2444a4c6e1651305992ace3754c2fcb32c86222d3c78a4283c7c8679)))
(b 107
(k 0x2268d06772a44528de729fc44e3e58b3c395263c91e48a86ab)
(k 0x14a8323c8750cbf24493073589210f2b34c526808224974f24d7f0d11248883154449ccbf1bc9f23c5b204872454a3f8a52ae5291240c1cf94eb1c4498eab90e17d260fea52754f44d312fd62e5))))
(b 170
(b 181
(k 0x59cf441c1c90c35131211853a3794a89966c709fa44a52acde46a421770711a48cf4ab30aa413b3d9f8a66e89122479838449e45959a6c3ad3358ea68ba4216648dad2550d070ea9b44e7e8b)
(b 175
(k 0x79a7eb1295253651738452e5a79a661529d09d99a6c276968b9aa2eeb0737983ad3a61549c24fceb4d98f57)
(k 0x2cc38e7a13b5fcfe4a839e60f29dcf41e54a0654da24ab2367b5749643010bf96a4a15779cf525909d70d22c13eae0519273d50d55ab87f5f92c5b9d81bc7fabcf552266eb4b51717)))
(b 158
(b 175
(k 0x529e690a9a7c9d76304dbad1fa4a433345c419f2529524590ea69633f0831ce1a091a4c7ceb3841e5e33f4d8fe499cb57)
(k 0x153ab84ec9536459531f08b8395317394eb1218f8b1c7d29ab97e989270d))
(k 0x17ba1a2d0d9fc5d2d47cf33952113972830c7d374c4bf4e4b2896d2d1f2a53f13a4d95279ab956988aae9d914fcb31639d9529f9e69b3d90a0701)))))))⟩,
⟨(b 204
(b 170
(b 196
(k 0x1133ed334fd373d529404fd3840de919a9ea30aa67998aeb0fb59d534fc8b1bede1233fa588b62a731f)
(k 0x166533547c9ba268f9841bcf3838b294836c1d2916537829c7611fa5f817f372ccd63680a1e799f683845cfe3f79))
(b 168
(b 76
(k 0x1619ea62a4bed8144c5263e709f698c1539089248c23ca863892643c849693e5f916589ca49c3c296929e823ce1a4a7ab0da4385273948656039a48c249da551485bf1b)
(b 86
(k 0x96c153f18c93292bcc3cbf1799ba3e488ee669bc90c042b94a448b4be456d248937a02fb23eb4a5689a4219d1f3ed3f1ae92df)
(b 116
(k 0x9d1a4391045f5248906b829ea510b12b966568864e946438ce19c73448fe490522f9120a8825bd39414f51447aa7e8fa2635ac43a61)
(k 0xb4c7c21e6fd84e237cd22888da3f792487dac48931513605393d67a1d4850510f2aa968fa427d82c6a70f379262a70f46cb17a831a84611c48910d1b3ec1a4863c8c2a90be218d244a749bac60ad9))))
(b 182
(b 161
(k 0xc53652d56d2b4c4525b294b22ada863694698c141ad7e4595214b734b505639626fc4c5258e5895245aba5f99e98c3c2b6b6599466794afd)
(k 0x14952c3cb16cbd51f0bba1e1e70bf41c5b223e2bd2591a3a620d6f34c4fd47d9a0e250b648b2ec6d3f5c3050e2308549be9fb8e7a968a344d2d9899f01))
(b 192
k0
(b 180
(b 167
(k 0x9d89966589c65722cbf06b89a7ecd17959a264ea62eb017f2948aa5132c9424f96615313524b35d9c6e10575eb2b47d3fbca26968f598871da6920717abe5615b52d52652fb)
(b 161
(k 0x8fca56108da0733494c452a528f902378aeac5695851f54656fd02cd454ab4848a93695450214b2b2c5eb13)
(k 0x1eaeb21d3f4b4df03cac66e9f85944df2599d6087bcb94a979c3c4dd1f87a56759befd)))
(b 160
(b 175
(k 0x102ebb487459365410815689248821dea82985496c8da67ce5511058d9ea20a9d31cb31adf6439cb29)
(k 0x62bed3937c2a52d7296663916038a46d296ca5f698c140e58f95ce18297e05195c6b1fe53057d9d71b09ba751b2a487978525b32f3ece32055196a3e17f491b6630f))
(k 0x137a5a2d1b184fb4f475962549f64e8c2256eb9e90f13)))))))
(b 197
(b 168
(b 179
(k 0x40d3d03cc5d265f96235d2452a420569320c531ae929a8f59ed5c8b2925da7a8fa072b053a4a069e8c65f9621025dd253d40cd6df)
(b 209
(k 0x1bc5c874dcbf093599224e89e15b94674ec8ba6e3f856868ce263176f9ac19d3e3f8a51b55a0daad43b1c1fe0a96962a894a296068fa7aa9)
(b 189
(k 0x432a54b56c8b4ed211ad2b44d0d161434d6ad9162950554c5c4162efd)
(k 0x24c43df22032d4aec221e82ab66f4066245d2ba4a7b393ecdf11722e1e14aa93f52b22df60eea931dbe1c2931fcc72c4a922e0b43))))
(b 180
(b 166
(k 0xa5a2d0d2a419d7e45c6cc7)
(k 0x13d13187a268d966f552543384cd45d2f12f87a261515fa04b35a5654a636729c6f9262a4bec52ce5709d68b96622f494c4e544e367d99a07f71cc52b44e5e1c2bf22d2f3968705))
(b 192
(k 0xa1a36fd0fb45cb3a19373663646e7a90c2d2d44c11705a1a5e5143f9272f52cb355e1e89c0d1f)
(b 160
(b 216
(k 0x12f4c68ab0c3d1f5041272f87a26808598d9c73908b829263797e979f729)
(k 0x1751b5134b4e34c41d094c6d0f5f9f672a26569060b2614a4e547d1340d524e5411396795a4f8dc4be1e8d98c9cc7d1665))
(k 0x3f4f56557d0ad80a3e868abc35ea819d6043c35eb1f38d174045f9165488b8dbac9385cf4184fb85a2e868f267a62a4a2682ac2045d965f0f44e072d)))))
(b 190
(b 168
(b 76
(k 0x1173ed2f26b5111743eae82a872d28721095c3d1796a4339)
(k 0x5198d511bc772ed03294518589530543db23f90f819be43cf55d95c1775750ce18290ea89be9ea06831574adf6a4a0690a869c85fc0cbb87ab44de1e8ba96999be969392eccd4be0b13))
(b 180
(k 0x45ceb8dbf50f0e372a2e8da5675bd50322e5da268197ea790687a52226bb708e375c14958aea75515bc8745c3fab65e75a2614b5152ca594aa8a1636fb)
(b 192
(k 0x38e86fd16b184835d9be8d9b30520aab8ba98abf879c6a8c0d13)
(k 0x16548445df671a361d7137acf42276580a0686a368bcb4ae88bcbd1b0f58ba1ebf40c147292b48b8ba3e36becca1170f47cfb2571b1b6caf9))))
(b 161
(b 180
(k 0x4b4f31b2369d28ce114ab0a06ad)
(k 0x8ba0656acb5750d2f46d450a1c84db073e40fea928db27095a81828e171740efa44ecaca93b4bca93851b35e0f2d02b547073f62e276ad50e167084ecdc97bf52d90a2735))
(b 179
(b 168
(k 0xa493f174dd052a4bf43c29a6e879463386d56d5d131616ca7aa48ad20d654f49d70a06bccac224a51b5c2df)
(k 0x22f0543d133ad2f3e445e3a85a5a818da9aa0a75875c752d3e626610e14f881a7a7cc5cfd43d266f9d6b31677ca6e859ea7ea0a4a4fd4853d4d50b4b5c245c8f1cd352b5d6bf))
(b 173
(k 0x2fca0cb50151cb3394eb44d4545d0b4a5211624ea86568bf8ba2675c742b447ab9174e44ecbd432fc54ab4ee20ca92b4cf07)
(b 167
(k 0x1c31326e7592d4749d44dc280ce4166932a4bf708fe79a02669d74310d839e67ca02669074862e75a2757)
(k 0xd670b8c7733422f0bab9d6709fa97a7d1322e7aa164b4613d60e899d672aa421707515034b62e7ea42bf10daba668589ec0642df)))))))),
(b 159
(b 166
(b 179
(b 196
(b 81
(k 0x2baab264254ab3cb4221091afd2f5c6fe25f739fa561fb2fb38ec5b95a539625a88d1e461284959a55655)
(k 0x2b4a32542ad1e7192a4c96a3b1525696a5594f4711f0d06d3b4474d8c2a0a1a2a94eb10ab56936398a1648da539229f))
(k 0x1cc515f2969413b54baea4b614643b592a5a5e4bdf28c9ff4928a5fa8251413369a0a8aa4cb5da2c4a7053d1caa7727e972b2ba94a928c877a2a4b67))
(b 102
(k 0x10b45545584619fe3fd615684fcf5054bd565ba65193244acaa64a9c21c6b6193e1474191ec355823c4f619e4814d92d4953d8687faa52f26d2b434c90ab3c9fa4d992868ec4fd3695a1aa2954eebf)
(b 109
(b 187
(k 0x28c7b27ca959d4b0775592a5193e46afc8aa5a7fa7a67ac2a2a64324d6a7)
(k 0x4cbfc52e2af91678ac650d3f4ae94b48c4aad6fe1898ad74e32d4d335ece06daebfdfa86cf42067e349464f8e255a92c9))
(k 0x1552ad3d4fcc915d4d6c20e6ff9e9f28c8519a4b52c4ab2059329058d74b77f92a26d054696a28b05082d9d329e96e34d7556cf))))
(b 178
(b 121
(b 186
(k 0x4d115509d29e897bf6ba7d16782abaab)
(b 221
(k 0x90c54c154c55b3c2167a4ecfd3e97e5387e9bc6920556ad0faa38a6ced2b0ee979f62a6c8e542c3ebf67aa1)
(k 0x595471a6718394f2d3189a5a575d8a8ac9f5152ae7b454b4509c62ac0b773a59524aab4cf1ca3097eac9815e571564faa12162b53)))
(b 111
(k 0x90cf4c9574a14a455a363490a50a52a329c7294f491ca9eadea39b215a79284892162b25090aae2acf)
(b 101
(k 0x308faad29cc110a5095ad90509e64a308a1489460c2a32441f4f248c955a42c5427b497eabb29)
(b 136
(k 0x15653a8ca115e55942538a129d5b4752452556143155694e5799e77)
(k 0x7f0b7d755a50c941e55a6994296a449eb3c8512d28c91509920e5a3a856a9498242826c776f11597a54a129c1227d4f4c92164a469dd5ae3)))))
(b 160
(b 171
(k 0x27cdaad284cf54cc89db2b0a3b79da3b5866796297d3c4e6ba509d2284edb8c9496823f276f494871be5e28d6f2348323c875f96227292c6ddb49146524ad515299699e10a6f2851b4a5633d)
(b 176
(k 0x4949923446a142a499ae8506ff5d5c553a58a3df55395a5ead4a42e29f5593651aca5c64aa9a5f1b29a2c4f29eb225565230a84ae942cf)
(k 0x1496ca5a7187ed254f94aa2a3c6ccf494c3149949b295a8711)))
(b 154
(b 176
(b 196
(k 0x27cb130c5bd566ba8a5661a97ab4276a3626ba2457daca4a04cab6feb15bee31b242aea8e46a6acf)
(k 0x515434beba73214436a66ba365150d4a4bed2c2c47aa9c6ebb4f0776c962429460ce6d27c851fc8d0aea65b24fa8c91568559635d51d9f2b))
(k 0x5be7a525454d4fd4953d6cc6ca49b2296bbd7485929fa8299295aaa88a430d))
(b 163
(k 0x16146c7d244c971c9529058dbca74d49527e4a08550ac4ad3252909150b0e1690cf4136bf29cb19289ea34c94961661b64cf095ab545929926ca52a782929194a4b594867b0d)
(k 0xc39ea6b0b1871133c29e9a3eab25367b155242adea3e9329e9928d874cf4995c4c9869421f55d2fa9eaba67aacaf27a4cab253a862b25))))))
(b 163
(b 111
(b 147
(k 0xde1aff07fd8542368e67cc94dd46438e8a948dac93b4cf)
(k 0x3cc9450b246d40cff3b4235926a90576ca481a0ea6a5298a3292a929a9354a5db1b20e76a4a42a3271851a14812354914238842d3533259e89ebfd1b284ab3248123606ad))
(b 171
(b 109
(k 0x64a049e474bc95aaa81a92988c94f52b929dad730c0de4b4aa0676945097a4a569ec953f24b2f4e5be5493e77)
(b 89
(k 0x94abc933d4c92fcc313d5fa626ea4a649b281a84a3)
(b 99
(k 0x7925d032445b494cf27aa2942928c97a99e3730d0b)
(k 0xe525c9f28c92a72146d72f45ea5cc3b5a964b08e4b94657986298de4f89727cef5713e4b8eea2a4a06764aac972dd2661a0667cbc16f3ca84972dcab1b4c37299e818de51afca9))))
(b 166
(k 0x27725474326367f9424f5253252f3b5562936f5156e1078d9dcff27ced4bd5ad7)
(b 121
(k 0x2ac494ee278ce7c8c22d99ea15f9da57b94ad)
(k 0x17f1d2628cb5cc901de3253b946d5f883a4a915b9466488cdbc24b0748a32d73e4c95685bbe51912585a328da44d3236c95eb8c24a9f8d946508575371b5784dc851b27ca73b556d9)))))
(b 147
(b 171
(b 160
(k 0x3fcaea7b1b17e5bb3c5f9821036f5590a5a95e5bd24325425b9c64b85fbfced4f96a26d4b23d635b0ff5f9dac31454c92e4f92d2c55611b33d7d4b2d4c321d4325)
(k 0x2c44a69ea484dac5459e99e95857f429e93e6ec6d2b25e4aed3a4f5))
(k 0xaf3fe7ac892267a9294a5a92902a3bb51138d193d45fd152ace34fa4a0c950936479fc791b52551d4958be50b))
(b 143
(b 171
(b 154
(k 0x4c9573d01355b254a6ba90a924699251d1b5767a8108f5592e51926c3)
(k 0x979925f852d5a7d0878d95b2f0875094656afd02142bf61be42dcad8da5661a22648338ef1b097285062851e4d8a4a7e3b3bd6ca2cad7f03))
(k 0x59c55bb5432846d2553b324c3))
(k 0x8cb254912d949495149116b1b6cbb424e5e4c8b0cb5da5b8ed515414652b8d94303)))))⟩⟩⟩,
⟨⟨⟨(b 95
(b 153
(b 196
(b 112
(k 0x1225b974552ec6d0b0a266ab3ae2b4a52a4a2e536428a8b415512428b22e96e274873c8ca470169550e858e64893a8a984a3a9651d0e8ba86b3936234791b4bb1550baba2aad)
(k 0x23442a6a8982c4c2bb28642448f2d92646d090a6e2630b3c56a6a8b932913145a48b9aa2e9f932ab98aae9360f3251045f154c526ccf1cc2aef329ab47990aaba4aa0986429d))
(b 112
(k 0xc343121a6922b0cd5650dda6c554918d5469226d41b094a4e9768ac742d6a2ae822d0e5d1b69a8ab0a365155593f4d55d5c4156ea90d04c3d853b25)
(b 182
(k 0x38cc54333c59dba9894b354dd491512aa6209a16e45b25293b1d0206fb474ea1aa4a82a88b5d2d655c452f17474ce9b25)
(k 0x8aa45373cd491353769a5593a50c944953ab3a628a97636a64cf14d928b3c752522dba70a9236491534e1234bb33c5e73a9cac2b4a766b13))))
(b 146
(k 0x79a9b253944da9292c1cab45479c7455e0e79a42504f347a9222f5751d3b455462d69d5e4d99b9367284cbcd21a59fb3d)
(b 104
(b 112
(k 0x8cd755142d214a4488f22cabb25525034540db431e60e4e9fa6ca934d11750ec2c2a0685a2aa687ecd632f104fc88596bf3f81a9a9c8155653593a594eec21fb292b6931d)
(k 0x1654c5193746d5251d11d799e29fa927095b51d3f55d3b29c4c27f038eaba9aaae559ba36a2a9906ea74859aa3ae5091374aa2d29ca4479232ad264a3368229e519244af5e436b749940d3b07))
(b 111
(b 109
(k 0x3ca742ac762591e611acfd0558db4b0ba2c214794683cc1cf31fd3a438da53206428f227af313d2a8c3252389e788da990533f9320aa8f3f42094c871acf2b3)
(b 89
(k 0xfd364154f2368c27eaccb50b31d936899ca7f20e4c8f20ba791b45f59ae4598ba5d956368d28b)
(k 0x9faecfed92e42d60e4ca42afa969d0da5d9076c84c9b45d5c9ca05229c1c2db953a1546b11c9d13c7f05b1d8aa2c8d611a2ed7c8e299e5669b)))
(b 90
(k 0x4dc1cdd4c5350e5398155e25d8da875990a226f11b5353952251d5d1d113488c25186d335160f389a1d66729333b)
(k 0x2271940c5324ab3264282b356a6e62cf4e509ca7549be88d2ccdd5269a2d3355267a15ead27cb326ebb07))))))
(b 89
(b 115
(b 112
(k 0xb3bd4eb455390c61fb2541cf15289db56559c84f53a637a83cb65678a8b44e91f52d3d4dd493f4b1b59d79306d9dace1fb0e47a3e7e8b0abb254f4f5455d6471154c9d63687718c6d4e9a661)
(b 98
(k 0x135574ab4749d07591d3a559132508558a3e7892227262a7515759c73d)
(b 91
(k 0x6293e8520418c553caac1b62a1e95e788ba15b4b69a4440da618a4736a520ba491b49175a269d)
(k 0x988aebac6392a322aa74b713575b3a1357588a9d36512a49628c9e31327a8182aa44a53699e6c86b60c8944caf26d3b07))))
(b 91
(b 100
(k 0xa591c7a8db1f07a98e7a8ea0ee306ed36265989abd52152d5d9e850d2cb3535215764aeb0f34967a6ea3281966d3)
(b 112
(k 0x13b1c6589d6579367e9fcd309b34c8e122d98a932579acb5)
(k 0x81a346b1b41b6827f3acaf23e368fe57a4455889c755d75a2a8fa0e0d74b69b7422a5789aa12ac6d174615889b455c64889acec798ff3d5dd2112139c4dd6d9)))
(b 135
(k 0xd9484a52450726448a424ca260fe5352ab4e52262af0752907395c69d)
(b 99
(k 0xff131394ca0ecf314e50eb3fa2644913729a636a749d8296860f863ab59c52b649d3583627eeb53c9c9ea8a8ba2d14d7591cfeb3)
(b 111
(k 0xe50a5234a6309fd071131fd152d5425d9320db3c44d4252932226a140d4b0f4491b4d6ad039ab4c22f88e1d8ea8984e4aa2d21515132528e2ad35842a9515174feb3)
(k 0x1b2a51374ea0f3b33cdd5251f))))))
(b 113
(b 91
(k 0x78c7d3b2ac9d014a748930536b12dc0736ea775f4d8fe5b84d53b134c549494ab4f522eb)
(k 0x5984ec1cd952a929d912d70a60b681335214e8c2b133c2253a8f8e52cc164aa40a74f152a8c67853246266ca427293511358c1c294f4894849eb953a294710e47305b758a2752bc18c8a38a25669b))
(b 101
(b 115
(k 0x169b4c534c454f245acc0da99458ba409e2718eeb727422d4d5750345cda8e96607159a2da6788f51b46b1e477574814ea4414cda4e80b536791dd66a5)
(b 91
(b 94
(k 0x4551f1751d224f1274af09aa748da5a7aeb29a46a7a22b4b41d3d3695e52d5d2bd3b3b03886d3a578ea598a5a7567359c2d3)
(k 0x59c7c6b3ad3b0d64e9a7250599ac326e85e70a0662a6c50472408f281a928f98ab7))
(b 99
(k 0x1e53272b3c4d5395260e72aba910b3d7e763881e54a4f16d152453911cd657accc5)
(k 0x14f2942f4ec3719c09d52a3e917290a7333cb718c2c56b0bce5a781b60e472dca518ccd1ccb39d83ca94994c4d312252a74e53582763ecd244e5166a5224d3315c2a3))))
(k 0x7f2cc992e49d16b7a9d64e62672a6c2253644c7335c6b4e9b226c9940c9d2cc7741d72a5))))),
(b 161
(b 204
(b 100
(b 175
(k 0xa12ba051b21d3311a6fa666f0afaae4f47cae37c14b3a769f9be1145711c3faf886d1)
(b 178
(k 0x52c85354ac6f08d9a4962e90e6f8df5d4fc3691269a3e14986d1073bf9660d2358a49e204fe618df05)
(k 0x2d31b4b427f3d8fa0a96a630720e9eaaa087050fd18a95b321052c855d7e852bf48f1be5668a7e2577f23c6f262959fc15dfb1f82c7413b37c867a8fa0b0b)))
(b 112
(k 0x90cf5494643f63a8ca266f0da2e9235d1212368685a5689aaa8e815d123f8e3774ed0b7e82b90c9f12c4f37c7f28e3f05036c1ce244942a5)
(k 0x232bb284a51e407935be47f52942428eaa322c8c8da46a3e1b5469111947c55489a64294add105429425281ba949128d1a44883a441d164712bc8944cdad9)))
(b 180
(b 214
(k 0x1430322444a748d34cf91643447a2e88a2c89d82a3e91186599120ff2d225b2277054d55d234a54ed6c2466aae94b31)
(k 0x2776744d5f11f4920b312941a4feb386e4894656d6c30d0e82a5a4e824a069d214a3364d23650311e9aa74466b72d4884ec65034c54b2f))
(b 168
(k 0x11f364b30a32b9668d294bb312166414fd19b0a9225a811bd5d48a62529b447e7a98a6652a0a20a5756d194c521a184f61696a43699d93b57e7e9d)
(b 192
(k 0x15f3f98620c651328c6d4a4b33d50304153a36c64d27ad851f23609d96d6d635dc854fcb38ca3e89a950b04ec153f23632b4a628fa2691)
(b 188
(k 0x187612b4bb2342a8daa3294a4ab68994652b648288147d0b329a69115b8dac28fa322270369a169d)
(k 0x11908dcc5414e9a68995d4c632f942c2371347d0bbe813ac5abc4d1942d1fb296146d1947ce33e5213291b465a73d))))))
(b 167
(b 112
(b 204
(k 0x25c552741cd3e9121679214949764e9b28ea848d0ea36a16288e63646d2b8aa4752144d1f154c6890792751f7c92f234bb3851f8ea16908bb4e52942d213a96446a7290a0e36a265da1671)
(b 197
(k 0x11af90bb8ca168d91b3523e8dbc46ca928fa33070573a88c8dce1359063f8df1d)
(k 0xafc755741d334853926a85a43371032763a90a0ea4a872f0913a89d8d93250c7c41eae287753863a8ca4213590b64d3554f940cf14a66f5b)))
(b 168
(b 136
(k 0x6d1fcca1492eaf176a128c79234508d2499023c89be0c6d4bcde9d11d4b4ae5f87e02b8a69a6d8d8de8583695cbf1bc55204970fe7e91)
(k 0x1466d0f23692e51942f930c47e368ca3a9885fa8c9f2346f24cda912ec2863a2ae9fd355f8c81b4eb014bd3f316629d))
(b 119
(k 0x36c6d4a4c8ea98a8c25f1b1d54685a3a912ed3f081968da3ca165d92e3a93544d0b47522d9)
(b 175
(b 77
(k 0x1373fb64e125eaf8754c66e75aae9d)
(k 0x5aca72f04ed365eaf9324c4999b8fd1f2be8f92d275031e3319795ca088a9c9b278a064ca63572625c8ce8c8da489c22bf1d11db994d3a15c5313a672e47f6c92f3f))
(k 0x994c4d94b5435263a8fcbc21662ada6e51a922946f3ad574051f13b3728db321)))))
(b 179
(b 168
(b 197
(k 0x2440b69f7095af92ecd90d93f8f25c91633ac4205225db8c1747f59a942be9a48a66bb8ad46a760cf69205b2102ad22c7f36467af9b424d628f829b448715cda23481315c61b4452054a9d)
(b 189
(k 0x2eab74947c489214e9f281b8cdd0fe5997251a94a6a6a8cb0ab8aa26ea5a276ddae84b52252d355d2ee926d)
(k 0xa4a4dc60daa352d5cf914a4e8a27c96f5dd3b3692227d573e577adcdc2466a9ea922745755c1fd664ea1c9f2469b1f)))
(b 163
(k 0x5ca3e4f92213a2cdf26a992ee8fa6a75852b848715d1f1fe9ab30a53adc2bf14d8f85721c7f52a7a2cdf215da72f)
(b 166
(k 0x2055708b48a264c967370bb4b692788b4c752d4f5a72f059be6924e9e21f281274b307959a963b3f)
(k 0x29b21494912cc4e52d3ae92afad28fa6e9593917357ea2b2af2adc753d3c5199fbe53527e9eac2a6a326ea4a09d1b69add5844893a59a4262cf5d70b))))
(b 143
(b 175
(k 0x1352930734d294651d535254c4f13e497ce436c2d0114d9ea4a85c842069d99891274a54e4b3838c5285392cdf33f)
(k 0x15a4b946599222b8fe90c1c2953341e5e4be428589cacd214c63efd3ad0312547dbaaea067c9e298a529689cacd2514d8f8f29d3764301))
(b 170
(k 0xeb584bf2cca547c9ba86d11218fa2654c495fb214dcbf44d3599d3424b33484bf14a9bb66021669f41cd98f8af967073c6273f)
(k 0x13f4eb449f44c4cc0eb92a3e5341c6f4e91ad12ce424f97e51c04f13f45fa0e0a5a4d5c97a9a90cccd134c41e627ca4a8e9673f89bd503))))))⟩,
⟨(b 147
(b 158
(k 0x2c63b253dd310f75893ecf09cabd2530536434ab5bbe44363a55a224b92253a0ec9)
(b 160
(k 0x1113a467962b74a4a13242de1ae33dc495564945351ab74287d1c6b75084bd1a58adcf72ad9f1522a4568e67aee454a399eb12bd0eab8a1125b894246ac4af0bfd2d369f9394f1b)
(b 163
(k 0x2850edf08a9b85bdbd2e10b5ca14a12bd0e9529c53a221d2776a9ee67a7c10b0b92a227b992b10ee5e94210e915b9824648553b8c489625ba6e2453721545929ba7b81dcf2b12aca76499f27)
(k 0x122a13744de5a8d89bc6592889aa2bca14954b43c3493c1c9e895284ab49c9f51e2a969c664a4af7))))
(b 159
(b 105
(b 163
(k 0x27a9fa04ff55ce9484949c64f4f13e5978daae74a4255ce49a84f66b1b7f956a69f28c99e74a43270918d99278956f5)
(k 0xa3414ff40c48ec6bd99eb9836be5033260a7aa6c8f0cf8a8e645522649fe81aa42cead8a9354a4a181a7a7abbc92a0a8187cc151933d3547a9238d034f4f1254b14152f51a431b))
(b 81
(b 182
(k 0x1eabbc95270955b95a8d878ce54d4f50a64c641d5fe4a89b558facf)
(b 189
(k 0x145434e93e5193f440dfb1b1922ebfca49f28cce4959de5c95a1eea65cd1940e3715206514f946d566781860639aad524f9035c95f05)
(b 196
(k 0x136fd4ad0d2bc9116cef1ec872dc1fb678da8e8aae4159a490e2dbf64e91acead1153d4f239992428f54554749cfea90797c9b2489fe67a1a88a72991c6bd95277a3257e1a7f8c938dfa6f)
(k 0x1275348d4b52534c7ca0a156d98aa6a889fe28b7d3fe0767))))
(b 89
(b 189
(k 0xaf2e491494a13650333c0d972778f6ad)
(k 0xa9c54ff40c519fa88a067fd9c2bc9b2dd0a5dd5a5891e678ef4568e2dcad2c5427a842abcb72b4cf51c8f0bba6e4a5199e47a66373d13dbb8ad2850d46e32368ff2559f21))
(b 189
k0
(b 185
(k 0x7fcd5250cf8a9fa819ff67071962fdbba2a86856bf4cf35cb1af91b4351e4ac07f56a6cfafd15a58c348f3d14d0de3227ab12ad9f21)
(k 0x23703535594b52534c2ad0d7aa365151b54e2b3d0cf8699321))))))
(b 155
(b 105
(b 189
(k 0x137374ff4548f28d1114d0509ccd522788da27a9152cc94152a6cbf49b83268ab72ac8703ba2a6e913b845adc875086b8968126e7328c409225591ab39bd5b03)
(k 0x12946c21dfa192fd3fd628d9eb5f13542d0564a22929aa949fe4e5158d89b9fb3952d11102a5c0cff4555ad723685a72a59ea88a0b47))
(b 189
(b 81
(k 0x5cb06549847d1bc8b0559856e6a8fa4c94206155933033f57a3b00f52f035b9561fea1264af2ad7a532b4ab850d251ea8a4a548a9afa96c39458284b22ca12bcab3fd3d374c94947fae2a4ae66f0d)
(k 0x116a133d7a51a1c2defd5b9562068b3f57a08b3fd9eb7445051ccd547a5cad))
(b 196
(k 0x2b52efd2c53746c8321d1523cbd08758a769bbfcf50a92b4faa399e2b52e24529514a34383ba5c8723c9922c6f9b9eb0d)
(k 0x2370335cd52b4ff4143f6728aa1a82835e6a777fa8e6a83fe2b034147fb5c50de292c35175908f5b8a3ac48323d0e239ae5688b57d47494c92b4ef4b))))
(b 163
(b 105
(k 0x12d233771adc93bfca14140ef53a59fe93a4282b243261658a067fac640881bfe4e90ab41b5364a9e26ca066493e588a68294640d534ad494f53949c24e6d4292335484e71b)
(b 135
(b 81
(k 0x730da27a6d1f522af484a112e0db0740d362dadc39836a4a9932536b10259be7a4e6429ba3683883cfd3552492c84b19387ca34c923a6492c7da5a06ad)
(k 0xfa913244f52264a6c236373d93e0b6991bc374d83eb8c9527d5b274bc4d97a579562dc7d26d424bd270bc9127c8140d5a97))
(b 117
(k 0x9b46c9709f4c936838de50a1c284994350e8d8a63983253e53265779792e77)
(k 0x9629a227f99212d3797a0ead12540a4e9c92e1719c9f5113fc4e68a93a5267c861a838e34dc3e96e5697257aee38aae52d5759d774148a0dab7439de5e9b))))
(b 158
k0
(b 143
(b 171
(b 109
(k 0x23c9d570f13ea0e833fd2f11b495397c9fe78a429793d55d034852741c7677)
(k 0x9b122649427faf421dfe0f9439b49746536af04ba6df2ab045c0d3d4de364d8ff55d394b88dbe53743a4e9789ece5254bcff12d8ca4a9ec6ceeb7))
(k 0x7323c81af40ab8dcbcee4b97a9b))
(k 0xa750a6ec90a7949f2d5252ff045ade0642a6f2f07ca648fa3a4283a4e123031cd4f1b))))))),
(b 190
(b 94
(k 0x839ae5adf226f53f423ae3529fa459ea0a319475a2fb1074193e519265f851afcdf12d6c93b1311751bec78a64d7050a3829322b4a3295f614ad91fd7e1fad124d171b)
(b 100
(k 0x1373cda26fa27210da90c1c8b3e41b4c2459f31b11d898611be420d7391b569839071a533050d1b483692441284892a836a0a358de459a3190b1a5a0a68c74d206b518fe69484c52254afb)
(k 0x10ab711737d0a7c8a5344f93f636839190fd346328ba367f4051322df6ad09eb15f21a4a53c50a464f941cdaa30695693e1f6551bd01508fb46ca1224851c46f4854ad9)))
(b 204
(b 178
(b 161
(b 100
(k 0x52cdf574a3081518571b0ae41946b1bf412cd28b16395a5eaba5aada2644ca33cc7f82a7e25a691e461244891b4d30f3b1b8d3f42e966b06d399063f9161a4811b4a6d1)
(k 0x25a7f6ca949f2c49122c299be0a69123c4d2146d185a24187e95d62ad14b4acfd52adea3))
(b 167
(k 0xe135a5aa325d432c428d4a37a0e30b64fd2563081a43a6d20c810d73f838bccfd5711b9c9850b1471d9be269d05558a3e7e85dce53ab3)
(k 0x484ad4b5a249c05133f42cdfa71a5a7cb7c8b2fc52d3f359fb0b0f9499165f81ad3a5f8b43692259a3edf2c438d3a58a3f2b8387f4bdfb1b)))
(b 160
(b 179
(b 168
(k 0x52d2428d8a48a0a5993a2d040cfd5a4ea0a8f946df0a330966368924e5223ccac8b)
(k 0x25a7e8febf1849d04eca60aa4becad09d2c4a382b32b7abaa8a7ab313a94aa27aa7a56916585492465a274574fcb322cad21e7313))
(k 0x1fb294f5514e53f22c4fd2b3f5f6252fb47d3f4bc4a5f697bf4d182c7425ad17d98a7a9169c851b64a0a529ca5a9d47e0b13))
(b 136
(b 182
(k 0x23cfda4a847116438d3a509667e8a24b875c14fd58984379667903894e0a414fb3c8de59a02a5)
(k 0x23682bd52b3ccfd404fb47c68a0aa4a269c9227a9052f21c479666922d1394889f24ca37193f58cae3707))
(b 112
(k 0x1627d94b1d4d5132a20da58d863637a7290c1d01122b094a7ec2c256598e9e28f939484bb4a69305)
(k 0x2171b499463ed13079808ab214d53f4e4913cc6066a71a7e9cc1c4fe2690a3e41e367ec2d3b3d)))))
(b 197
(b 91
(k 0x2cc913d48ca568dadaa49b30709d8c9b259bec48a2e83a32969c67dbe4eb)
(b 131
(k 0x6f9f719053898de7d92230be41f71941cbf24cfe0a67f18493569064b93ed90409fd018c8369fc6b2960e081839fd37244164ff137c92e9d)
(b 75
(k 0x3e46e910f152882a7c371fdc2439624bacc6704bc1cfb9e830c1c9346cfb8c88dacd131fc6f3edf29d)
(k 0x9d2ccfb20edf0deb125cd71b285a7a6fa42930fe568c68c9b29e90e07ca74a67f27a0c248c1d197c9b285ab5265f827a9d4f8c6e1244ad1fcd715a3093d4ea4c6cafc571b))))
(b 179
(b 160
(k 0x106b31fc93284b11175fa0e419f689962a316196a5e8ca7289a529d)
(k 0x49a44a31e4e106b7d8256e3b0c1cfd34ceb44cf39ea7423b17464f152907589d6385491fd1982acc829e2969ea8989693a7f2b5f613a834b44fcac932c60ed9))
(b 178
(k 0x203214b44b5b259a866889c9bd2d4e9be7ec142b4fd3f855d4717358d10d197ac26b44d3afb)
(b 182
(k 0x37c9d3ed052144e60a89a027e9f63c8f13ed4ad9)
(k 0x9c9eb0737d2d3ec41cf97a8a4c1cbf505453e52d44e0a9e8366924ea86569fb070585b2a396be5f71707ca0b615262e9ca5a09eceec2fb3e52d4e53b1d)))))))⟩⟩,
⟨⟨(b 94
(b 170
(k 0x23b29045a36da5b4db35078a95059aa768ec64534dadd09aa960a4b811b5f9ac15654e5e2a095626b058e9c6d90eb2ae9a8e9c61e9ca9ac944d4da4695a615c6509d73d)
(b 179
(b 132
(k 0x115131468c2409827e912a34941ac992362a52ab475)
(b 104
(k 0x41d2547435a4aa4a06126d98e9644c5e20a69319c771fc6b4669b571567881ae326d3669a8eabb15)
(b 76
(k 0x4f539495353c50520e2cd7451982568a32b48f30aba43856dc5655a54d374a6a7b35574d6262a32b4870dd2715)
(k 0x2ab3d033648e9b29e9e2892b4455569a89b164815a5158eb0a468f52b4939ebac4f62aa6a922ea4a4d926e3))))
(b 197
(b 176
(k 0x364d32940d414f41b29f9c9c63c91656834cec9734ce3479074c4d938d4a3f20423d5a4b8f2759c6870a52b6624b99e6ea4a69a7a99)
(b 146
(k 0x569b53d2ad29364a59c2459364b8796ca629e91f1d)
(k 0x1d71d3c4d340c1454b5d2328ea0f8103f529d669ce40dead36835944dd5291269bbc206e18c9e26c9562d2d945d1940c8b3bd498e9a6a6c153d)))
(b 98
(k 0x24b0f41cf140d3338c5753581c153d26a67ada6ea4a698d39e8369e54b295355766315)
(k 0x15d6e9e283c3d314f53338ca4a7a92bd4778da75a96999c6699293c4d982a6a75454a58408da9734e1e999d6718f14f4d37a869b75253644ed1e72a97634d62a87)))))
(b 130
(b 97
(k 0x8ac953d1d4c11e51d1b410ec7394d92e87a789de454da4dadc4e5de8ea7a36a6422a4344c289b4eb5ba342250d23e2a7aa1e0d26777865234811b4412dd36bb)
(k 0x22ab727a4693278a3a5d8da8901e6431b4f936369327abac282a35daba0de4d9124993ebb1b4991e66a132a3225e25084ca8c798ec144d4c124cfe10f0f4545854d16a7a795091e13532b1))
(b 136
(b 104
(k 0x16d2697234891e443cc69fa0a8a83cc74f18593611b152ba9aa6cad376367f)
(k 0x7f44a6c9f2b43a8691952f4cd0b45d1d3d50f44a429738c368f2409260ff154150b24d2eb70f5468da22dc6184b72368591e459fe0a4fc7922d0537512ab))
(b 142
(b 176
(k 0x42d164b90e4d31404a972249a3693969a645d3041560656946368611a47f1746d1952ebb099ae9a6448fe2e95aa5)
(b 180
(k 0x2da8789b8dbac42d424cac47f085c0d62498fead28c1555651a16891767793290a1697)
(k 0x2952142c21697508da90aeca6c1cab08b1b69a699329ca4287a165693f545571a6baaa2a0c6d330c2589123694656c2d2143d5725)))
(b 166
(b 109
(b 179
(k 0x9ed251d57525454455565db8c4f696aea2a6d06155b4c1e26d1567ea5)
(k 0x14b22c26a8ba594a46c2cc71351ad3f31e76bd8ab234d32ec991329fa96971543423d624b9c65284ed6236d2c6725cc711a788f263a967e8abbc8a846d966aab9d6929a70f))
(b 103
(k 0x5db8cd32944d532529a65dc5418a6d9d94b0b09336a9252aba11a61205a71b142699765591a1331d3c84cced414a55d08b85abb35368a0c6cf1555750999daea94c74ab05)
(k 0x9b31e7f1511d45c1557)))
(b 82
(b 184
(k 0xa5a69c4169de1e89a4b9c62baef42d151562c912c536831932ef69a8c34cda409423047f4746b34d4a0d6a51164cac4d321d56ad)
(k 0x10b23a8aa0a1df3d454daa307f8ea428aa360d6ab2349336ab4d3))
(k 0x112bb2dc26aefaf96e3a91546cef11d021de81234c244a8c126695588d902c11851a236c12054a3590ead))))))),
(b 160
(b 92
(k 0x29ae52651740c8a9ca9ea72408da27b1f3acfb45cb525e8bc5516cf1073ecf34fd174bca6262d14c92604b2c8c6439fd16ad19981a9a71a7a5e62a7aa3222a8738672b3)
(b 180
(k 0x5bd4356d154f5035851717526cc56927e989f64cd744e4fea1a06b0a9ab30b32c90a57a6221cfb4d848a6d6b49)
(b 156
(k 0x1599f9fcb544c9916b3d2cd691c24da6e95a0a7996b3912f9ca2eb4cc44c51faca5f15)
(b 108
(k 0x51bec8b3193331464b50a37da5e82a569fa1a758792cd054fcc5a69710f259b1a51d64b498a59cf62f15)
(k 0x25f3f4653645d2f989178a84fd029b264b32bc5a62ebec567a3847f5a53d4653107090e294dce4c50b375a728cc569a6d)))))
(b 112
(b 176
(k 0x11720a71a3b031071b4ad365578ba6f3d4648c872a1cf52367a78c7c42e7aeb)
(b 92
(k 0x105a19653511f718e326cad24e93073d50b4643ca3e77a2e82bc485a9643aba9c9ea8fcf41663a9e8daaea0b03)
(b 155
(k 0xf140cee369f6a538cab57517)
(b 141
(k 0x1170540cdf23e7a94a8705249aeb40e3a9e9e293)
(k 0x474f115d3d21c558633ed4a2d9d623aeb41ca53c5262946d43d344f5d63a94a7d90e0eba4974574dcfb4f4878ea0610f1f788aed252142d1921cf140c9ccf4da9b)))))
(b 136
(b 168
(k 0x45451204f10ea5aa2a309e22ea3b0503aaec914da2ae314629ae129290abafb21d366d)
(b 161
(k 0x815dcd53d1355da620613f90abb294528fd28d364f9b69b2120a5296a8b852a149b98c744d67ac29371fd4d829314f5d61fd4a2b25de141fe0a9dd74db15)
(b 167
(k 0x4746d8fe8b96a24cc3214545089b24cb52985366b2145470c748a51c4c1fe9a8ab94262bb475c223b214dd3f1fdd6788db4562e0a2ab4756a8b)
(k 0x3fd35d721434b543d314d5132951942c21eb9c84a6f139515))))
(b 130
(k 0x14d13f45bc52141c455f61760e428fb07f2ec1ca33d031a155d41d7625f314d5077883ecaa832d5438ec14136854f4ab8e93eeb22a11afb484f13f4db40d3e83883c14f14553d3ad366d)
(b 166
(k 0x55cc54715295452e44c5464c43d71aba52c7451a6211746ab4b9719365a9b670a929fcf4f1)
(b 178
(k 0x454216428abc4ab0ba4091a5aa2b3d1e28a8a3245159e94451c1442a9483851c84ad21c8da6a626d9de0fd909a283c7e7a7d8a3296ba1f69aae282c7e2a6d)
(k 0x42c368fe789f6469b71f45c2b60e7d936e31265ca2aeb2d4414a3789d656a2a9e91a5d9f60a37dcf4f1294da1b53d2355d535350e31ea7b1d08aa2c998fbc52331)))))))⟩,
⟨(b 113
(b 129
(k 0x41c7b54ce33ed1d3e496a16909f62173da9c5c4b5f71b0fb8ca02838fb8e87dcf50b2ed1d32c7c1424694c95475c6328791954a236969948d275f313)
(b 159
(k 0x2ef0fa5c951b46449cfb3d47c96823d232d8c831e7e792764a2dcab7cc4c559ba528ee3e91a0f73d0d4434ed1f2953b21)
(b 123
(k 0x1f30f0f987a3a85a0e808899ec971dd3b3913a50a7a4ba4e23b0f0a71340cfa80c94fb)
(k 0x24a89c2d1b40d073ec485399d93ba1ad632ab68d8a2d0c71d4d273ed5b3bc5c4e82ae3e5344d4154ca51de4a719f301))))
(b 155
(b 189
(b 168
(k 0x1251759290e8b9f73b1dc8ba4b2d03ba75252658e8b90ea50a52346f2658e5da2e97)
(k 0x4b44b53a328de4295e50b1cb745c31e4b1347cd706196a3f0112d63976559c624e669ec974b425aa166846a95f64b48d1f46f4bb1e3b03))
(k 0x4f62e96a3e8e91e899af3949c1533bc3d1f4f52752c6f4ed8e8090e25a774f5138bc94fb0f680a4a1f71d4f5014954b4665642d078b9414748eaa72d38e26cd))
(b 92
(b 123
(k 0x1b2a4a628ca3e27b3f536027bc8496a7e7ac4d0320690c9c20e77266727b9212664f0f232141a695e260774ed8d3b34d2d47e5e87a4efb)
(k 0x81bdd0125a90a0ecd09d838fa7b9568092a6b82bbec4e94cd71f51ebb1178c922818ee809ee6b866bed013dd1735df2b7))
(b 190
(b 78
(k 0x242cd1dd1743d1b0c789a369dc7487b5d531859ea2e819c68d9a678a428085da3cfb3d60f2f)
(b 85
(k 0x202c7089bd50f9cd1c8709987a03273ec40d1e9398e3bcbd1b22690a3e71a328ea5a818c544e36285f6a9976cd)
(k 0x9788de1c8f43cd7174ec4b67eab9c7013ed530c5498ee48abe3d9464b8535091e4a976cd29687976d712f909f68e94787a06c7)))
(b 197
(b 78
(k 0x29cf4c70d985a02789f283d94336175340c1ef2d85a367721683b5c7ca7a8dc743ed8e90a929ea4e899ea80a372f)
(b 129
(k 0x294e346cf93d4fb1f29698a4ec4d1f1b292b0e4ea7a78c2c5d9264a9225293a698de50c640a66f1ec8150889c747d4890b405034c93ac7)
(k 0x3dadc90a5e92c04d755d5f61cfb11949e5e80a8e3388e3ba3d0f28e80a26bb90b14c7793a5ec7)))
(k 0x96b1c8720e979c69693d858ee242d787d1d1b02765b5790a268d8509eca51be165db343de428795389a3a97c9c6696e62942358eefb)))))),
(b 76
(k 0x16d454ab40ca1a068ccd4dd10750d19469deb09366ecb428e5a56a6e9d851c4d373f5bb4d0eb8d9468baae4ba8611960e148d4d44756cf441eae4b87980a6a27cad75a6e22b4d26dc325)
(b 92
(k 0x29414ae110cb24595a9d8a278c652925c0b2a5a1aae4ba5b033ac46d664bcf42d6869ba2e288969d4614ba360d7431c54ad9)
(b 108
(k 0xdb50c2267a6cad459a7a81a5a529d6b6c54c106ebae7a8ca2a82d348a9d644a5725)
(k 0x22b19495034f4585d6a18ea9286cd0d4d5851940c515b4652854a4f4dd4550305959a2b4338c52c947b1d115aba5a6c9b6051194ee7f36d4a1b6d982bc4c1))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x200000040040180000000000000000000000000000000, 0x40000000000000000000000000022222023a0040002000000000000000000000000000) :=
(b 125
worker3.1.1.1.1
(b 117
worker0.1.1.2.2
(b 113
worker1.1.1.1.2
worker2.2.2.1.2)))

private theorem closed1 : ClosedState 279 (0x40040180000000000000000000000000000000, 0x40000000000000000000000002022222023a0040000000000000000000000000000000) :=
(b 181
(b 113
worker1.1.2.2.1
(b 121
worker2.2.1.2.2
(b 125
worker3.2.1.2.1
worker0.1.2.2.2)))
(b 125
(b 193
worker0.2.1.1.2
(b 185
worker3.1.2.2.2
worker0.2.1.1.1))
(b 121
(b 189
worker0.1.2.1.1
worker1.2.1.1.1)
worker2.1.2.2.1)))

private theorem closed2 : ClosedState 279 (0xc0040100200000000000000000000000000000, 0x40000000000000000000000000000000001a00c0000000000000000000000000000000) :=
(b 154
(b 176
(b 92
worker1.2.1.1.2
(b 108
worker1.2.2.1.2
worker2.1.1.2.2))
(b 167
(b 188
worker2.2.1.2.1
worker2.1.2.1.2)
(b 173
worker3.1.1.2.2
(b 161
worker0.2.1.2.2
worker3.1.2.1.1))))
(b 124
(b 169
(b 167
worker1.2.2.2.1
(b 161
worker2.2.2.2.2
worker1.1.2.1.1))
(b 155
worker1.2.1.2.1
(b 113
worker3.1.2.1.2
(b 141
worker0.2.2.1.2
(b 99
worker1.1.1.2.1
(b 92
worker3.1.2.2.1
worker2.1.1.1.1))))))
(b 169
(b 161
worker3.1.1.2.1
(b 119
(b 112
worker0.2.1.2.1
worker3.2.2.1.1)
(b 155
worker0.1.1.2.1
(b 167
worker1.2.2.1.1
(b 179
worker3.2.1.1.1
(b 173
worker1.1.2.2.2
worker1.1.2.1.2))))))
(b 129
(b 155
worker2.2.2.1.1
(b 176
worker1.2.1.2.2
(b 113
worker0.2.2.2.1
(b 99
worker3.2.1.1.2
(b 92
worker3.2.1.2.2
worker2.2.1.1.1)))))
(b 119
(b 94
(b 170
worker3.2.2.2.2
worker2.1.1.1.2)
(b 112
worker0.1.2.2.1
(b 130
worker2.2.2.2.1
worker1.1.1.2.2)))
(b 114
(b 184
worker1.2.2.2.2
(b 179
worker3.2.2.1.2
worker0.1.1.1.1))
(b 109
(b 179
worker2.2.1.1.2
(b 184
worker0.2.2.1.1
worker3.1.1.1.2))
(b 104
(b 189
worker2.1.2.1.1
worker1.1.1.1.1)
(b 99
worker0.1.1.1.2
worker0.1.2.1.2)))))))))

private theorem closed3 : ClosedState 279 (0x20c0040100002000000000000000000000000000, 0x40000000000000000000000000000000001a00c0200000000000000000000000000000) :=
(b 131
worker3.2.2.2.1
(b 123
worker2.1.2.2.2
(b 135
worker0.2.2.2.2
worker2.1.1.2.1)))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4.result
