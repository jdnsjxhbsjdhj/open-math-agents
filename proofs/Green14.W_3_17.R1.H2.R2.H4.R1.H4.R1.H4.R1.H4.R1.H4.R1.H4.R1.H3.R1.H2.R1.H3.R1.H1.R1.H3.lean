import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3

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

private def cellTable : Nat := 0x10781c0a02ff7ebf1f6fa7cbddeaf479bc9e2f077bb5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b558ab5429d4ca55228d44a15027d3c9d4e26d34994c25d2892482391889442190a84419f8fa7c3d1e4f0773b1d4e873391c4e06f371b0d4693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c421f0f074361a0c85c2c15098441e0d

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
private theorem worker0 : ((((ClosedState 279 (0x8000420100300000000000000000000000000000000, 0x40000000000000000000000000000808428c8008000000000000000000000000000000) ∧
ClosedState 279 (0x822000300800000000000000000000000000000, 0x40000000000000000000000000000000408c8008080008000000000000000000000000)) ∧
(ClosedState 279 (0x22000b00000002000000000000000000000000, 0x40000000000000000000000080000000c08c8008880080800000000000000000000000) ∧
ClosedState 279 (0x22000b00800000000000000000000000000000, 0x40000000000000000000000000000808408c8008080008000000000000000000000000))) ∧
((ClosedState 279 (0x22000b00000080000000000000000000000000, 0x40000000000000000000000000000000408c80098c0000000000000000000000000000) ∧
ClosedState 279 (0x8022000300000080000000000000000000000000, 0x40000000000000000000000000088800408c8808880000000000000000000000000000)) ∧
(ClosedState 279 (0x420100308000000000000000000000000000000, 0x40000000000000000000000000000000428c8000000000000000000000000000000000) ∧
ClosedState 279 (0x22000300000000800000000000000000000000, 0x40000000000000000000000000000088408c8808880088000000000000000000000000)))) ∧
(((ClosedState 279 (0x800022000300400008000000000000000000000000, 0x40000000000000000000000000000000408c880a890080000000000000000000000000) ∧
ClosedState 279 (0x8022000300000000080000000000000000000000, 0x40000000000000000000000000000000408c8808880088800000000000000000000000)) ∧
(ClosedState 279 (0x22000300000000080000000000000000000000, 0x40000000000000000000000000000080c08c8808880088800000000000000000000000) ∧
ClosedState 279 (0x22000300800000080000000000000000000000, 0x40000000000000000000080800000808408c8808080008000000000000000000000000))) ∧
((ClosedState 279 (0x22000300000000000000000000000000000000, 0x40000000000000000000000000000000c08c8808880088880000000000000000000000) ∧
ClosedState 279 (0x822000300200000800000000000000000000000, 0x40000000000000000000000000000000408c8808880088000000000000000000000000)) ∧
(ClosedState 279 (0x420100300000000000000000000000000000000, 0x40000000000000000000000000088808428c8008000000000000000000000000000000) ∧
ClosedState 279 (0x80000a2000300080000000000000000000000000000, 0x40000000000000000000000000008080408c8008000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 103
(b 186
(b 117
(b 98
(k 0x266a7ca49f4453f20c4462e5c89eb11058ba929f92f419174113d299f703)
(b 86
(k 0x4f8aefb07ccbd2e9d324cb196369169e8624f89e8f0a4ac6ca7da429e89eb74fb3451f1f29ec168265)
(k 0x1c72f709ecad029a5cfa5a92a3dadccb21c8f27c21d2947ca62b3171c7294ee1e648a0be51132d3d4a49d6ea2d03)))
(b 97
(b 208
(k 0x2c6a08feaa962fb065418ee8f9c6971068fadccb06ea3e77559365787726caf82b0cad03ba0d2e56b8419506659863b936d1)
(b 182
(k 0x11d38d03445292530d504506768ea2349)
(b 221
(k 0x97d24dd42c1b67ad340d0d25e8591e999a31d1065598657a0689a169fd04e310b9ea1a619c729)
(k 0x2965db0aa30d106578832be7a44936a7c5c176ca369a68ea4b4912fb0aaa98949889615548b9485de7b17a093d2e50149575ce89458a9244a7e868adc5d655252569820e5f612bcc34fe82819c787))))
(b 132
(b 187
(k 0x1dcae46a7a3dadc9d23c9b32c97aa68fa7ec30a9b84f68f916b5)
(k 0x59692a9a1a8e91d1ad44559ba5062e9f84d9e4b51648369cf461936559625ba1e25ed3505068fc142991610645b4d175b8a190c890875a92e5304f5ba0d565d))
(b 142
(b 67
(k 0x4795e7f09290687a3c650a632a7a3d93b055c829a9232a3d6214d56970acd2465588baaa2f95853da0a1a87a528b0b0be60a94a429ea4a097a9d052970a1ec3)
(b 82
(k 0x60a2c7f2b497296279163f95a1537c964796199705)
(k 0x1051055592e32d848295e55d4d0d4a407755d4e0a94a1e70a1ac30899acc34b916879966098a569625584b92a830ec4f54c532ac54ca63494b56d537c8ee65a7a6b47e0a8f)))
(b 92
(k 0x27e9b20d0b11d4a5171f1170f38455a5e3d9f66195a45a1e11629aae3e0c954e5e9747c4f2b50705)
(k 0x94ac2a7a2f1d32d530f97da06ac8ca4ea42419758f9c213b32ae47f0ca41956b732c86aa68195e9db0e5f05))))))
(b 172
(b 132
(b 106
(k 0x5ed6f0a4dbd12a9c7cc39215ed25a2a6e948a4d045aca49b3c525b7d3c9ea3a88a933f)
(b 206
(k 0x1956f2f5114750f315291165b898dd5254d8f694bec45816692214d926328f69d1162c49731a1eb506f498663c90e638a6318f64d8bd8a68b31d0f18c9b1ed2ec3)
(k 0x16f30c9d0936193645b74632d430d26c3ade5bc7cb9ace4da765eade94c3cfb13d26cde26c9d24cb54ba773f)))
(b 114
(k 0x9937abce111d495f6949c21c32947525444c399d3d1f090d3d628292655a3e9e888d3e3b3f092ca58e3397a719663ba230f)
(b 96
(k 0xdd55d6f7096282ccd1d40d1f23e12145ac499a79c61e32d4a5f220b675551d4d894dfd55474c131d116067b3f2526197a88861cf52159c656e8352d49d19549638e34fd4f4ed370f)
(k 0x22687ccc5564292bed3f14f1bcab54df64991a1bac52bc8d0df0f2651f4582652647b14264ee4499635aac87619c2a9))))
(b 165
(b 187
(k 0x10f1fcc323eb790d879dea793c65a0a879ae09963dc506a907b4ce2e4ce0a4c95661ac6279c65649d38d3d2d61e9713f7d838e1b4b53d5b4f53b87a868fadc8789e5590629f173ecf62d666d1)
(b 199
(k 0x133296b7a1a9091671a7f2340d3d2669f96e4cdf64ce0a659de032aaede933ed4b4cda317)
(b 175
(k 0x5ecf4dd17a70a1f3354c45dba999538f8bd87d2caaa6687adc4f61e90a4698a6e54e3ed1)
(k 0xdd54499af491a668ba653d3ec52d3a5e8dd619179e9c67dc3c14bc2a7b218ba1e08327d2e468fc141575391a66b2a7a7da1e26d214f62ed1))))
(b 200
(b 95
(b 132
(k 0x112931ec6323c8312f498f6319066532c9f089318448f63290e5e6588718e3e5b906ab)
(k 0x194c311625eb730e0a449967b1163299641a3d0f0ab779f62ad863289ec7cab475115ba6422cca20d1f18c7b5b9f661996bd))
(b 81
(b 132
(k 0x5451d4a4451b5251174c71292d3d8502cc5d0fc4cf41967e7d829aacb724ca197a3a8790761)
(k 0x12f43c8b21e339663d8fe3ec992f51618e8761d2c30de24c9065584bcd73d0b58ba1e531f4831e28e886879958e97087b1e5e1619ec5c998ea3e5e8299ec6d3847d2249949652b7))
(b 132
(k 0x30c7d4f4ab20c2d4c24e9564789d418fa530a9558c6498f68906d20d5649b2c1572347ca61e34f4bcc687897b0c9d1b4ab32d263d887cbd1f3ed0665)
(k 0x19d0f22c3ed8e619563ecb345d2c7f09957916778fe55986a908b2f4ca55ade3d96a87832c0c8330c9ea3b0f5bd8e97))))
(b 88
(b 132
(k 0x30eb78659f96b2314b8ea7694c3c0dad3baa4a8ea531f0ab2798e44b2aa7a7a25cef1e4f6658635947d25d0f329674fe3b2f)
(k 0x25ef14ed0f48d4122c18caf589166b9563f897c14fb4747f30cdd22c4d906639630f27d2c30d5687932419663f916a925e8f9ba63878cbcc747e7e898dd31d2944ce32d61e97))
(b 132
(k 0xde3db0cfb2d497136498c65b9942e91e8308fd4eea9489797a7e4363aab)
(k 0xb7c4d2f097ade0a709de7b2a4cb27e8f8c249a3d0f186459c23095a0f6c3194f15952e65b7470a9e458e34da0a9e996bd1417d986b7a1e5688faacad1ac9b2bc83548419951d4a4e31e56e99)))))))
(b 115
(b 172
(b 96
(k 0x1116e9263d8dd55dcce330d3f22271a1e9f9566198c70a0a61a4e87cc4195323dadcb513747d6b5fd1138e4e47d1d0bb0518c7d264b12567e99862b761e8f)
(k 0x23c386524fa06599ccaf14f399964dd1549cdd2bd62fb24e54b0c5e926038cc69ba793c8f468ee38c8f588f623c7b5595eb7))
(b 186
(b 142
(b 67
(k 0x162889cc8f30c82aacaf2d69d89d9d6e64aaa658a222e72f54c9d445ae2764b3852f325130a662ab2448ef534451e97)
(k 0x8f098be52e559329e912c527c586971132c11e97c2ae665a2e48e1a98a7a95))
(b 117
(k 0x4b9372f30c9e95a3db5c4e8fe56b2c12d624391121d063e9c24aa3c0e68d1949720d2ab7)
(b 92
(k 0x11d29dfc106b19fa3b153a4e14cd3d43d292a639814d6e3d9749b5ac4bb165e9189dc361e15964a1aa99752341c1420aab2e98a719071f)
(k 0x2bc18a374b8fe5bcbd1f09db9aa70310d40caf5890382a5210555975033dbec1ad2e3f9c61065d5b95a6190d174e340df699))))
(b 95
(b 200
(k 0x58abcab23c7f30c30de25ea7a65865aadf6479cc47c634f47b5e91e9710649a0a7da1a5e9c6b7)
(b 96
(k 0x749ec74a3e718ca3da1a3eaf42ea1a488fadd2d4104ee8f)
(b 114
(k 0x5e9f46518471244af2247b1118fba449ab2719e30d)
(b 78
(k 0x4dde34b47d3d1ad6524531099819f6479925ecfce343c47e1e57a0a478f6e92d452d29c2a3a98a4687887ca53748ee613329476c30d)
(k 0x47ab47f44d3343cc32468fa6661a5e8791f2bcdd23afb4bcc315f0fa593c568ca40df64996a559c6610fb4d8ca55897a6c932adde7198715)))))
(b 207
(k 0x23e999fa5c4dd4f89a069f839adef109b3ec5433a5e5e1268f53ccb8fbbc5997a17a8339986578674152f0f09d2a5065584c98ca94c562fb)
(k 0x3c4ce9708f78a3e819965ebbcb30735991e4bc3c185564ca1efb)))))
(b 111
(b 133
(b 172
(k 0x9b36cdc292997d96eaf23c4c53a8996a559c65b91e97)
(b 186
(k 0x651b5153e49b047cbe1afb40caf4cd1f12e47a2aada6671a068f99207962abd037da64584ba09b3caac9d1d4c52649f25c6b8696e9bb4411e35b146f194874b8973e4ad22d5edd)
(k 0x25c9923cdd43c329c654a3afb1238792e8fa5e9bb44688da579e2819924f9f2156fb25c86b450f43)))
(b 121
(b 186
(b 142
(k 0x1164bd3cbd3248f1f5490a4a3d132ad214b95ef921e90a3a89)
(k 0xea9b2acc92bd0b47c22cee57a164d9f6225614161a99090abc8f999f67195b324792351611a4ca2f33414fb4daf44bc754ed364c844d2556d1))
(b 172
(k 0x11690aa4a79492a61e732ac47a669fa62899c655a5c4857a225569b9f6d1)
(b 165
(k 0x1bb234e49713a82c3cab3bc2964bd24ef1f38c0e6bd4ea6e7198e6489dc3d1f4795f3304ed370f47d1e47d56d1121a6a2e68a1afb)
(k 0x4ca2cdd2acfb344227335e9f6249561553238a6c3ed5e4f956479524b9a2292d122c97274fb2cc8f449f343))))
(b 157
(k 0xc93293e5d38c2d11348e1a990b597a4690a2687032c355606d68aac8322caf3bd0e6584b91aab2649f2bd2b431154ce9e8193f4ba3e578c92656e2ada30b)
(b 97
(b 175
(k 0x89a589fd453142c9d584837149c47d27559922aa8643a164e88f975c697d2425e3e85a1e22657a6edd42ce32f64ee9)
(k 0xdf532cc1764e8fba5034343ed6693a4697d2424f01a48829186f74a0650d01869941c62d64ac29b9272bd6174843ec3512c268a0a8fc9e1b1d))
(k 0xdd17a68a3e81a1f01324345570b024b2537224bd6ea3e68c9c14b59a1e1a5792e648c98586ed853740e4f1d17a12e5eb74b53464e1bb272f44bcfd0f40e1642d1525c5d40e3a8d)))))
(b 119
(b 165
(k 0x4f537888fa81a1a0f27794a6447ceeb0a0686b14b5)
(b 172
(k 0x22cb324d0330c50adccb2a4c50a7bee5281a7e9b84c9164e9ed86ab0995489f9d4f1265565a846aacb5495a697)
(b 186
(k 0x88aacbd1ba8896e55a3a8d38d0313d55b14b0a6e869428192ed308b4f90604bce5a6790f27d9164bc35493a55638d6e99)
(b 200
(k 0xf14ba349d3449f284a9264b32f455b2c25d1a167292ad3262812e9955b1cb743c671ed3323cfb414d1285a6791212a67a5a93e5b9a25e99695)
(k 0x3aa7cab27420d6699055b747b2f4973a839aacbd4c8976299695)))))
(k 0xb312f3a8514f6ab2cc97af4a9aca062770150ee2c532caf))))),
(b 97
(b 183
(b 131
(k 0x43dbec7384eb41c5596622cbb5f5395462aa6bcc0e3114a53f1e61e83833a52e13cd3b8d8a798e9390aab28dbf0b)
(b 146
(k 0x3c61e519761d69ed457d5254d606168d99428e0e129c0cf5695454949616791468a9e68d851a7e0e27b1b11351af41a89216a2e168d)
(k 0x3ac3cd155e9be3c839c2cf3234eb454f741d5727051ec294aae1e5fa2e5d8f20a6aeb6168d7d4b54132bc50b455e7131e68397ed7)))
(b 177
(b 203
(k 0x1162d5db84bf20c9383de7e43d65c2638ee3d1c52945ceb0acc9dde6b98e9f971564ef445e67595117511155c2650e127a728d1e6ce8798f4ba93ab29491acf)
(b 173
(k 0x3cee2a8a4e96b266517d9ca3478a529cafab4b3c05594bbe1e33c6549de759)
(b 223
(k 0x3ce724918437dde729e6518f49c8e204892308520f66faaca31e92f3850f6048ba1f39329042dcd78587a9d9d613385a5f595b5c221683adca372a5255)
(b 73
(k 0x37cbf45cc7394eb09f947591e90a94865a8b840f391b3ae59ca4e70a7e88ac23cd2743ceb606a20cf42d3d614ae5243cff22cd728d0728e83b844e64699bceb385)
(k 0x97bcdde3d94663841d7c3d1517ba16651edc3591465ba0a13faca4ab728dee83a52e5)))))
(b 174
(b 195
(k 0x276819c69e9e4df3bc3f60689a66829deb8db44958e3be523297a7ea0a99d6428e1acf)
(b 207
(k 0x551741c25594a4e82a22968ef86944d330a819deb8a1a6524694a4e252d396a4a13b63c0e1a7929a9ea4a968559474f3ad271949b4ae1acf)
(k 0x88cf424e70b1f6d15652b08556a6b267cb5250918f5259ea1a0c767bf49b32d614f65a26ccf49d3b42c6931cf73ac8b3bcb73847091a8999e791565381)))
(b 168
(k 0x552468b95675a766b870c8d75049c6dc3694bdcaac97f3d1caba9a6c6b2e42c454d1e682a1699a4f0d3f4206bd384f3c0c942faaac5d0d5660a929e739051b84b73f57a558f37897f2d)
(b 180
(b 166
(k 0x1110e5b48b7a89529390acba233d3c5553f4a8c941cb337eaa32d0e5415a64cdfa67ae339)
(k 0x3960a94bdce33bd2d3c41c76d234fd9386fc2cef3fcf767b1c293654453d495698585a47a175690f5ca42b2f3d445295560a96b8448cef4ed1138527396a29c9fa2a2c796a4af3))
(k 0xef3f4bd570b1fe6797e93a1699c5c4458ef314e818a4e04b33ccab29ca7a5ec0a4f294fe1652cb749c2dd0397a4e7099f51216228982a30392a4f0b4a41c6772de4e59a2e53b1d2b2fe1aef))))))
(b 91
(b 102
(b 125
(k 0x949c30f3ccfd3fd034e47bc1c0f42d9ac54df226938b2308f2858f151d230bd38c2c79709bf21)
(b 146
(b 183
(k 0x4f61e8d94c6551d15247072ec93a0ef726c56a36aa97a2e31b2f54757c799e8ca4dc2d13)
(k 0x216bb114e529129789369685a9cc3c96c1c16a22a3a66919ee83a2681bd42222d0f4499a87b96cf148d0b194bb26cd315))
(b 160
(k 0x1153142529ea730f41d154d69e79a7ecd12d9ec0d2115d669fe7ea9290a0e8197a8da162bb0f46d039ec9c9c85a7aa1a908c22c9fa651038da0e7aa42bb)
(k 0x3343fe8e8591542cf532891ce50b5dbccdb05c67b1b81a0e899be66a9c12345a16f34f4ca6d9361e6859be7f9b64fd3d614f4a7a2e121b1bc55b4cd3d71b3417a9f71c9c85c0ca70f))))
(b 112
(k 0x236a75bc0cc71cc8b2b4ef0675b9563c8e65691b4e4f5485332b516f30738595a5b91622c851cc5332de70f)
(b 117
(k 0x129729b4fd4849513649a1e6380e70b34c5442ce7070e385c3dc27e90724e8da1e839be889ea69127289ee4a8925dc84136df879eefd66a069f)
(b 122
(k 0x10f1b3bcdf06b21e868587794dbe434f30f2dc8b1be7990f3dc4921f3d26cf2ad0f3779be8aa422370342d6143d3948515328879a535484f538c2732569c0cff9e887b7d36a7)
(b 157
(b 183
(k 0x2c265879966baacbb2dc0dfa7c3d1355a6a839ee5db343ce365751b5f549536162e92a66a6ae1)
(k 0x384cd27cb71163f51543d8122a8da0e693384d63679a1f9737ce2ab20e8799a8d8e143cf3569be3d079ab4d24a5118683ce2b599a9b44566a7996e2368710fb0bcc227294ee1edf42d5685))
(k 0x49a1eab21eeb26cdf069779be75b34348ca5dbcc2b4b7559d67988b11653add271cd3f37ceb3cc9f12170a7e7983e242613c8e612170c44f34d493459116faad0332d0b0b))))))
(b 87
(b 106
(b 81
(k 0x20a6a75485412cc90aa29ea4b0b21a34a6a4d52b4f5514e4ea819454d5fa27b1b44d4540e83051466f9de14f24e171b7089351ca342c1cacce11450996651b8e1f29)
(b 131
(k 0x14149446e8263a170d4851519a85a42719d689a1a7f9be2430b574a3434df87ca4147293c50b8791695a0efd)
(b 201
(k 0x12178c3d254d446c514fc1990c2d4111b70a0e93a6aa0c1515071b86167f828d44953bd273fd2b87ca446de282a1693a0efd)
(b 71
(k 0x6fbf54196a42889c2c70a6c861e9da569fa7a86adaa0aa29aa36f105b15121a8a2aaea1ac09fab6a6b0b)
(k 0x82a09a4533f4771ee8287ecb5210da14ca50587896c3ca73850b23693a1f0509b8d9be0fda3abadf28e1f29b69452b)))))
(b 112
(k 0x8598e79bbcd70328f22cadcf332c4f5387b9e5464fc0ceb)
(b 100
(k 0x24e75b34c725c0ca0e82a06e135d0b043dc6871298794edf31c14e2e65a6e93a0682a8ceb668a716d53e3683996a3709ae5110b7099a93a2a45a0e759becf)
(b 94
(b 102
(k 0x53b6c9733d2744ccb069105eecd1b671a261961665a0e0ba791a451514cf19636e1)
(k 0x1c30b21c2090b1d5053f68a949ee0825d1a4ca1e67bb1ca8a530b21d9ea925cbd11777843cbd9a679353cc872f4f110f0b81885994d326c77a36873cc95145c2a7))
(k 0x1174392ab73342de067999a217033848b3cd0ea70871e61646d050879e67ae120c8b3cc79a1e43a363db1d4e4792a1e4145038da2283b848344d46d3)))))
(b 95
(b 102
(b 121
(k 0xf313d1de1ef72ec1c66fca61e5dafc9b09e3b88dca521859ee4da265da0ee140ca7081c6d074d44d5eabb70a7b05)
(k 0x828f42063d22dee1dc3d485072ecf5455c253a4c2422cb3c551a46170a8e9f0398b5c2548d34f4b22ecd233cc2ab26c7097607af71a4df44cab3fccf8aa06949c6bf))
(b 117
(k 0x552dc790829e4aa45084191743d484a7072b84e641ce5384f76690681a7c87)
(b 157
(k 0x7085eab0478e4591047b558f49b0b7185155593e8397e5388aa2296a52ab87936cf0ce8d91694a1a999be19c1cc8234aac8f27c9b29e1e0338f61eab26ce110f388922eaa642c5)
(b 92
(k 0x414852b87aac45bcc6690f4ac773acf7559764f9e6116ab5fc540de8bb7d9a5b9ee5d97e156cd3947327cb72fc8b1dcad20c56aedd705)
(k 0x236a724e669be45c2573726c82cd384bb83a060f2810f51131636ab)))))
(b 117
k0
(b 105
(b 102
(b 79
(k 0x12390b84bf44d030f14197e49994545118da52869059c845dc27bc6e42c5)
(b 71
(k 0x6345afc3315d0312c3f0709c62e3f4697ba4c46d264585a22a8322d0b3c4d2ab)
(k 0x455568708770a528b9ee5f97407a8717539a7863174ee22e719ee83c867ac5038aad1340c7f20cbb1e8a8c353d0a2c6dc3051ef293d58a69)))
(b 122
(b 121
(k 0x45bbcf74f5050aebdcbf4592e5d11b4b95a4f9360df0f24d1b45c2c2a29099516399565694e4b91e86bcc1170f23e5222d3d88a360bf4b9de1adf)
(k 0x1962a8b27ccf20c8f26c46dee7188db84ef25c6f85a0618cef22e8ab3d0325c7579a4c435de87a361271b2b4ef4fe16082811d48f79837a3c8125c711d5beab))
(b 92
(k 0xef10b3bce303d348ca369e2df87aacd72ec4ee168a9768999e83bac2770f49d0e89a2e6b9b6839de27c1a60a36aac8138dbe5db343dcd73149332a16f3)
(k 0x21c7535c692ec811214597e6b92665236799be1bf293f50d878931d45d90b14858669742d1a5493f4df1de8a415115250d10b879e7216283a91655bcc55b7cca71))))
(b 112
(k 0x1ca73454b731c5681e54f1b5b8aa398ad29c9f83c0c8b08abbd1b5388da2a654595af30aa438ca81a865699e0e645aade616e5d2b477a6d2d2529eaacf30f)
(b 122
(k 0xef21e4dab4df3dc8721e9f454932fc6f836c2d35484df3967a37d3621e4f3bc7937c6132a2aa70616f9de8a8ce21e9b3855a20a9b3987eb7d0b4140f29370c6c5449a9089790521328da3cc3d2eab)
(b 157
(k 0x29ce122c932dccf26cad0df1d52e08dc2d2e3391e5bd15812886d67a2a48419e42971ec8f46d071b4caab)
(k 0x1ae9b0eb4ba06ab29c9f2fc42d2e4f9762369340d5ae137c09382ade2e0c5909ea36aacb73be1e5f99a79837cf355a2643976759266526c9f2b42ade64999a53b962a8f))))))))))⟩,
⟨(b 175
(b 71
(b 112
(b 90
(k 0x9fc648745509345133b4bb3ac97a32ef27e273715752387a5e12f9ece55543d474552d435de898ae8954f2751d3bc612931544d3b0c7a4a76ae96353d3bb3a1a89ce636f3)
(b 102
(k 0x1faab4dd1342d1f424cd11b4fd564d9bb0309bc1d5604f388eeab8d8866693af3)
(k 0x43de6ab11b479fa77a065da0e75b34dd424d103b9a59a869a243a741de778c8c6a1887bacab858773bc4f275153345593b074bde673)))
(b 116
(k 0x1de66c5c51d56519fe9bc0d0b126274ef425a26691678bac28d0b8d99a45a4e6f9de4dca949c1c69d4589b99c8b55a4451e7a9fa4f5d11b55a6e9388b2ae7e6690e13945d6cab4ed262af3)
(b 118
(k 0xc7778d655c641164eb8e2a13e0ef33445d21d092ba6e90f57dfe76a2e83a2693a067088b2752d49ccd41de6a3)
(b 120
(b 88
k0
(b 106
(b 158
(k 0x479faa26fb8c1533d25d8e4e53d52d278fc6d4741c106ba38a923793d4dd1f4e52771c5443cee338e70b)
(k 0xc6849a28aa0e93a8f0b3851b0819c53d3352771a0e68a8c8590b3f61e89a7a668a1c55194f606df))
(k 0xc720ccd23c1c6c740e1666a6c2125d639d6669be4da4c27837e171f40d8e669c2a722c20679b8cd13fd4b5499a3da8c9d)))
(b 105
(b 144
(k 0x12d3bc4b9568d94e418c651bfd194f4a8a3a3498da4afab8aea0ef3f606ba0ab1792773586aa2c6715c55d1634eee2c09067af32b2a8aba9792d5451b426aafd)
(k 0x28d093b41271b51c0d0f374eb3fcef0e340e36969fa778a4bb4eb3bd2d3f6130b0699ea72a5a4e47ccd77818cee38a8c24cee368e29723c49a2e36f3))
(k 0xfd03589ef38d9ba21a127f9d697344278ee21a12669fa7f9a2a31cc1b61684a36519228b8399b4637f84089e971c46309e719927328de6df))))))
(b 79
(b 116
(k 0x3addec357946559c6f112741dd651c2d3310922dd657b44df)
(b 110
(k 0x3acef0c377a0e5689125c7326e124ec2ca30e23b8ce4593a66a4ef303b48e7763a3e6e93666a06df)
(b 108
(k 0x40c156df879de319ba51a06c73344f4e23b99a6e83bc6c6d23ced30c733bc30e9f39064aae3696a1f3d6393af3)
(k 0x25225032847746c9b00e24131c3dc6a333446d9a8fa16f337c4b886938e342546688da798799ad9a18c4f28c971b4913b4d16fb1c4b551425273b503519e64e9debf))))
(b 55
(b 53
k0
(b 163
(k 0xdf42d0744ce30f4aaa1e96a32839a231d41555be5d9b4595c6555be9297709)
(k 0x1e62e93a94a32a0a7a9c83ce7a15b88df1b4bb176ba69136839762ec730871dd865d9b434a744a2ecba1398dbcc2763e85a6694a5aef3c6330d)))
(b 39
(b 99
(b 73
(k 0x3acbf464df1be8cabc14e065f90775aec39aba5d8575673d449be1dcc32a4bf2bc1dd564592ebb1ee2af3)
(k 0x212eb06c1c57e57bbd1b0b39e859a241c653169c62a57bcd5d0a33cce20daef5d9be8cc341ac351b4775d8ab1dcaf1ec9a17f152bc38de675aece291))
(b 75
(b 120
(k 0x18e711dc9b1ec8b335272fce121cbb0559c5223d9c28698e669faae90f030ab85976eb0669a51222aab2fd0b3acee4890ef3)
(k 0xdd56936539cccd21a538e6bf2ec35844ab51579a0e0fd38a7ac76fa3268879b7d76ab))
(b 67
(b 120
(k 0x3cd5e54d4422de6849be93a0e425d74905d91755454e24194e910c7aabf43ad0e45976939bf5d)
(k 0xbb0bb3b93e418455e68b28d0f3ad095992e4894e212972325da2d7ee32bc1dd663897e5193e84942538c62a2ef41cdf4252744d5e73))
(k 0x4b916358a22acad18c513994638b1c3f4a9558c21564f5181dde630b8c7145849144569a48b184e6b31e6519be8984551656bcd56bb))))
(b 99
(k 0x75aeca337d190715d8ee8cbcca88da11579aece284a321b5745457651a3279a366fabb0d06d1c586518a2358eb1c429271145e681c557691)
(b 75
(k 0xc30799c4ee68aaceb3748f29ccd1746b15a0f36fab49f38c4f1beab174ee53951525273f55d958ad40c4fd52ef3c4fd344ab8cb1c86a32558d653afc07155bce2abb)
(k 0x63bcc92488d622d7651ce446d1537e921bf3d2ec77ae88130c79a2d2b4f4df19a77916bba881d7515da44fd4946f9da3f916489463ad76bad26125d)))))))
(b 87
(b 112
(b 163
(b 174
(k 0x12917555cb5435552f5843ceba409da2771938c63bcca6c2eeb3112d7695ea5a5e949a2041559dc83194d126dc751)
(k 0xa0c643ce5e40c454a5c668a961bb753b6822eac73b5132acd1988949eecd116f340c9b374d12aea31b))
(b 173
(k 0x35249dc651052910f2acee4d9df313b41e72f329da759df411714a50f7193a11b2ebcd0376d4413b7179a068a863dc54b779eea0a0f19)
(b 83
(k 0x11b8ea177145529107455e741)
(b 73
(k 0x11b79c74ed11321e8298a171512f4da368584dc0cab116f338e1e7b855dc60f19)
(k 0x3ce0e77d05314a427245879e22ae0e779fe85a4a9481569ebcc8a94c3c9c9c60ab339163703136a5957078cdc4ed)))))
(b 110
(b 126
(k 0x115799bc27dbf0344c3793e8cc1c43682989e6948819ed0d8cbbcfd)
(k 0xab103619fe7e9a2879e32d0c343de68191919c9d779fa1fb0b325133bc55c0dbea910d43d0b61a3a93bac8e93d585418c9be4ea2a869da7ec1c42c9e7e9d664a0e6e9a29b))
(b 120
(b 105
(k 0x39cf73fd073b50b08379a16439462ea5315026c8b7181a0e7b9e618f4117523191036fa1679946438f3544ed4653120c34668208bab8a82c721d3140e362ac4a5569db1d416fa0efd)
(k 0x21a10b77dc54181a0e7ea6c3bd8ecd1fc0674db8c9e8aa3683887b8d466690b46cfd45507087a25c6a09facd7990b40d153fcf328e81b35beab))
(b 106
(k 0x3fd033f4f30d2869facd10b71a061ee6b3cd9a4d9264bc6c545fe79ae2a0a3228f0f46ce342dfadf)
(k 0x96bf5154f4ef40c8ca52105fa81082a88107518ca531b7e9fe81a7ab0a3a8ab8c5191606551d4636819de25afd43561505beed)))))
(b 79
(b 116
(k 0x434df3450b03f65af179c6c04196bc50da085c65af16053d4cd259c8da4ec1c30cf142d27818fe24b033c59a04f619de4599a4bbc5270ed4eb44e339dd709)
(b 110
(k 0x37cef41d0342d310c384a0e85bac77b34425866f946b099a5320677879b0d2d18ccd87861bacdf3bd03336124e8ab839dc3adda7794183cf46f9de789a2839469b)
(b 118
(k 0xfd09b169e4812ac9d1ac13696b8dfa76a0608f98c9b98b8ced15131bfc30e3f03849e62125d4e52340e0ea3)
(b 108
(k 0x41c9ef31e6434fd42503335275580f65a712349b425dac7274669e685936839c2146c742d271fd072166fa6e06c3)
(k 0x206713f447dc681909105d70b335072728fa1a85a62f3216df0d6799460e266a8c6d25e360c67325d27027b35c6a38487ea6cff234cd4e4f3505bec7)))))
(b 71
(b 207
(b 112
(b 163
(k 0xf766ade3c8ce51aba819baa5c6cd104f28c7386851d547196a12465a30f)
(b 173
(k 0x156732063c9a24ea2a2330f4b515399dc3cd467baae4da067790f7593c43de6819ba75aa443dee789da7f8acc55333bde6a09ba3bdd68b)
(k 0x1a52d1de8581df0254dc49d3461f193fced575490959cd03668ce778f365d493fd0f57516689471511f169d60eb689e4632a4cd2e2a0a2cd309)))
(b 116
(k 0xa337d2d2fc1ee81aa62a85bcc819eea0a1278b34d124693bacef)
(b 118
(k 0x84b8411538c3d27798d684aacd126c19a4dc3dc609ecd8188a9c5fea3)
(b 120
(k 0x3bce13350326c7b2167e90f18dfe669c21be7142c9d819ee25b153f54942d1f275e6ab3ac424ed63863aadfe7b8f77099a212914349d8187724c8f42c48d4140e2a71275e647dd6a9)
(k 0x46d467126c9712d38b7c819ee84825e1f2d7eb34eb0cd819fe768f31196899a38bdcff40e2a207713fe1249d6b59449dc68790b43d194bdbf2d50471aab097e9d6a9)))))
(b 171
(k 0x206e13bc3be2e81b1ce7324dd0ef8ca068395693afceb28e8a9be779ce66aec97a0e819466e8ef40e32b3)
(b 177
(k 0x79aa503206539ee5594683855bdd0328c8b7990ec30638c9e651afc14755aa4cd7981c5beab26ccd819ce789debb119459e2519ce778a381845aaccd23cef1cde6b3)
(k 0x4e51930d2d8d99b033458149d5d45cdf0ab65cbb2ce36fd04bde7394b566619a26fc3481956758f128d1929c795f9be27279a8ceb3357607396a32f32ec33a06c099aa30759de1a7e9368c9e56707))))
(b 163
(k 0xcd619b4b3079b1d2d36846bcc7926ccd467030f2ec42d565f95e5499a5997709)
(k 0x56c2d0f0eb3c8ad0eb5995e738592e54c248d030de67d8ad75192ec3cc735995a5d91929ca92b443e32759e678b0d0b2ecdb0d)))))),
(b 183
(b 165
(b 187
(k 0x66d8c8f37c4eed6e735d0b2cc2fd6363966eb28c8da1662a3e8883152b0b51a56e1)
(b 103
(k 0xbf739ef1f08b58dee6f9cec728c3dcf230b8416ef739d078fa1693a2e5f94642c46e2e88a16c770cf4708e10c77b9e64edc39330a929aafb15)
(b 175
(k 0x18a6517463a84bf10b70a54b30a9709e64796681)
(k 0x1e6932cc276e750afd1729c24e935496e2dd66f717d8f94646c9385a2ae10e18d89ade4f7384eb14e7b98a70a163e23f5153e168b93b3850b152eb0a362c5e7b71))))
(b 160
(b 177
(b 126
(k 0x46aac951745d8a3c9c87548ce798fe99)
(k 0xf31fcdd31ce105599de670b0d071525292a284a52cc95216a223b0b9fadc30d4a46abe9a92a4c9762a49f2ac55a34135326391ea593a2c2ad2a799260c29546976ad))
(b 168
(k 0x99b0b752b47c14e792b5ba5b99a85cf4bb)
(k 0x79c2cdd3851333417452ac2adb1cdd42cca94863cd50b49cad27cee2dc8b4752738ccd27cad4a5ce21693ebcb711d4aa4ea54a535042cd6764adc48592a56827b74b73ca367b0f)))
(b 187
k0
(b 158
(b 177
(k 0x42cd72fc2b69edd2ecb314f19622870859954a3892a5d8a594d0b4690aab08b88899a2cdf14cde668fe47a1642dce2ac8b37d173357699)
(b 97
(k 0x41c56ca6a89c6a3a6618f1b106174f47c1172387a369984cc9f076e888c3d078f863c6d071ccc31e616652ec24ca313c732cc91a3a8b3361e0f2bf839bee7)
(k 0x51b750f22ee7052c1dba878e14d48dc76168f97617f0743dcf790e14448b37636b09ce59a8e5fa1a102c72142053b639674f58422d7e49902e78797751)))
(k 0xbf146ac93e8ea8e9a97edd4ecb32dc286993c99a9393e5da16eb384ab)))))
(b 165
(b 187
(b 85
(k 0x9ec3cbf1527d10a7bab660539215d673cd424ef72ad2429cbf7796e7399a27ac72ccb787dc46f9d65f99a5b95615255a4cbc08285284b71f5491558ee1)
(k 0x21ee73acb33845b9264a95251a232f1875f90a5b9460faa93ae7a6682cd7e55215494365e8f05d549463e9c2c3039114e23a813c77288e29ecd443e16599c2499050aab))
(b 195
(k 0x13ee102de5f712163e91a2289942b343411155904f727d5226b114cd1729e9aa5672936a48fb1f0b78ba923ea1e55a473d40a1ac7102c49eecea6a93a46204ea72b9d15)
(b 175
(b 207
(k 0x25eef42c70a2a85a8c8109ea048f4554a558ba38942b3049558e22e94a2c8a20bf77d2ca94bd02c7)
(k 0x712cc24dc23885fd2542538ea42d2a187490d430c541854647cf54a3d204a4a1625e54a04a152cbf5751563a1a6d))
(b 191
(b 197
(k 0x6d2547d574753843c8e744d1540d9d6254d384c29a902a521440dc22069ae5cb30ea858f842baca340c812ce1e2579152d696061771)
(k 0x26a8142d7110f73a16712943aa1e85a1a0eb4795661529c35144c1cf2f40d0bb895686a5685055a848a2d2615290b15))
(k 0x819ac7d0749d2345c47ce1a8abab092a3ec551308fa9d8e598aa4a9465f9c23e875b0c812cc8f28c8aa2ea4863cbd032fd1b386a22570b45d15b49854b3d)))))
(b 177
(b 106
(b 160
(k 0x7722cc7069a0a3c43a84e50e2948d27299a3da5419d868daba3944d115292550f49cbb45a929905a348e54d5162b4da30a341855a618ca5b84a90e4598459a0a92a526a468d2a881dce33594a7a85)
(b 158
(b 116
(k 0xff4e4445474598633a646d2fd1d)
(b 71
(k 0x2928b2a493565811b420a148723413242e14d29ace445854516534c90ec08da4690a105492148d4d6734f19788aba34a929ca6b61)
(k 0x4ca2c8716409516399463da546d21422d4a3488a1330d524e22c8da2234b4bd490ff9ace51a4281168d3494aff41d2f216c253)))
(b 164
(k 0x4fc8704198a3695194458ca8da8d272728898e9394a264858184a69e8b27c4e61a77195350eea546c856eb7cbb)
(k 0x51c9506d50cd40caa370a953925689a0e4c94a8d9ae4ad0b70bc44d4e65694a51a3628c6944d3b42c3890a50cd5c227a9c94edd07388a728694a3d9414294699475bf03))))
(b 120
(b 97
(k 0x14ae570976f73c4ff049aa58e08287459c25dbcc5da366f9e60a370d053129cfa4e5418684321c7b1fd4b03)
(k 0x42b1ccd063bdd52519ce949ca3ea4c7b0329c28779a76478f673851bcce17283cd16c724c7b1747d23deea5))
(b 176
(b 98
(k 0x3fa3678b74df0a0a73974c90a86a6a59c0d2942cef)
(k 0x4c9e7033dd2743c79afc519eecd08529c8f24c9f1ce8e95a4e52b741277bd3d2b6e9de5d8995849caeca5395e68b0fa529ee77a169a8e5959e2e1))
(b 92
(k 0x4a45f858e82e705ba3a3ea1a56e5525ba8796f074350b0a15fa165994a9790eef0a545852c9cad6ea2e2fd1f2cc8d5ba1ef715252932ac83dd1b59264a55852f4dd494c4877388d26576f3)
(b 190
(k 0x1cf0740c8742ce137c5dbcd290539a70aae96694bbc28cc23f91628ce51cc8b4c952228fa468da3890a352a8a64851b6820d28d434a92ecb728e7265)
(k 0x235cb070fa729324fe164397677a762566b03))))))
(b 168
(b 175
(k 0x27aeb0991ec2d5d23c6d0734c8e289a7a12b794f43b952478fe991e82aceb9e93f5d4d52d369021c426dbe51a1a994ac4c93e4695a479473d3cd359cb74798399769525af342f2e0d29536902f1)
(b 195
(k 0x7391a3e94611f5594771055a049f6e9cf354f50a1e6dd39ceb2ec32d24a309ecfceb209f5331d0f34ca66284a327c8f07755a2681a652b26dbb0d)
(k 0x4f41f4999e90369055cd5ba73a7a8504de05329984cda51326c856ec343ce368f92a23f811b48586a565d8baa947d2649a92a518d23ea1a858ebc42a84f4baa54d4a115469236d2e5)))
(b 174
(b 175
(b 207
(b 103
(k 0xf328c214f45d1039f9de45a648f3741d546559064590279895aad6ef1)
(k 0x255e33d3cd854e52d12aa59524ca72374b73bd399ea4e6913d3fdba209520e351bc5554a4ef4c9d650d74216ab40831d02ab7f9d735))
(k 0x27b97052cc2f19ea866f9e6a51b45e5fe96cd5271a46f9e61c73d50cf3789d694d7447e6a23f5d4ca6694a7b39))
(b 187
(k 0xb3071a3aa34ad567398e9396eff3ac2561af709fa36ab29d0a096cd4691251b1643942aacad1545b81050a7726c38ce64b96f2b558ab514a886d44719553516d719ce9ea147d51bc50b)
(k 0xa8b1d0b4b4e75c53d1543fd2b6e9de759e70d0a34c8e711f559c659bccdd4f6e20ab7994620a166a156df28cf3156599e6518599e4f328ce346a1418ea73c94653de69986ce4f1)))
(b 156
(b 173
(k 0x22d7e4994e38cdf4da165d9e69908b7597e79accb7029e1699619d67b9665f8a726ca511f4da163ca86798ee93a648d71b1c1d75143a165d96ef1)
(k 0x40d1f45d4b3fd2f44c0b78dc0c0e6e15394a5bc2d5d98a26f10a72a4c5235392fd8e2dd0342cf35991e18f2d3ace149c8b18e79a4e81abb513342a60679ce53311))
(b 180
(b 166
(b 175
(k 0x2dd2d1321327721c811a4dd548a55bd446d4d421d8e389665184f65a34dc53339)
(k 0x2641e2c338d474ccb3375698ea4a1a4b71852d494992a5279ea5e89d0444d4e95a4a2d2b89845c5e255a5aa8aea853763b31171495bb39))
(b 164
(k 0x519e72f2dcf745d290a96394622e2656b744758e1dcad254a92048321c850a4c769e3292f4455751d1f95911475354ae728b6e976ab)
(b 160
(k 0xe172a731d0dd9c855bcea25ba565da170d)
(k 0x146e370cc55139cdd5046e9e238cdd2ccf1a7976859ce729c289851a4ca93748b18e6e9e2ab42cb32dc519569c96685843cbce32ac459469963d3c54516bb88bcd29))))
(b 166
(k 0x26d1f4cc8528288a7ea315188a3a27e4edd39c45e9e62a7a4f89f1364fa6b1321a37a7692aacad6e9cf39)
(k 0x2571f42c23a99329ce95cbca3a2e85aaca798e2568144d4e5693e12b26a1a94ce54b214a551c085a7cbe731d4950b44d56dd0dd5581be9f3986a6213945897d451f4c996225d9cef3)))))))))⟩⟩,
⟨⟨(b 122
(b 106
(b 144
(k 0xd112d4ca4e4b9470b38ca7061428a89948546559514614ed315494e46c3c10b17688c226d3d22b114b61e53c0422299329123191a42bfc18c4f4c837a770f1194086113cee995491af3)
(b 108
(k 0x11b43d0b3f4f107754967033fcd118c8d035a66368084f1dc971d48f2448d87a4e7fbcc228d22c85262a89244995491af7)
(b 102
(k 0x9ec44ef033c48d8da96e106b4454b4b51f234a9c3e36f3212a5a3e68a4e468428c26898c359fa42aa636e315231a368790aff)
(k 0x273d809e648aa48d11b80a7647a567fa142786742c4791301424ff549ca08799dee4f0ce859c3013fd0a43b44101428d70f3c5ba195fe216a911b3bc3c6f3fcbf265e64253f077849e70f3fdd697))))
(b 148
(b 105
(b 144
(k 0x8b3bd1f42c9b3fca320c3cd274c87e95a76fd)
(k 0x23e90a4e84b446b4cc47c4789e41c6c6b8cbdc93823a4c633145b8da7ef33acff40c49d0b88a1223e8b3dc834253f40e32ef09ea2ee18d8fa7f9fa688127038d9dc5720d32a3))
(k 0x16d669fc64eb45d1142d150eb84b44873cd271fa3bcfd345094563288a2e3de4e22315799fe8b11f31a8cdf))
(b 92
(b 156
(k 0x23e555fa2cf33dc09ebf8b9d67ba16631dc47e021082ab94a918e2a75933592221ef19878b62a44f18e16689d645cbf184a942ceb3de033d)
(b 160
(k 0x498871913c83689e635aa413d6631893c7d1b43d528b10646966ad)
(k 0x42c1bb0f54b7ca347cd100e55227b761e8594e5f9a218c52e2e97a1eaf91b43e7699aa48570c04f104bcee0285bac56a9651a164b93b2b4b38d888a6547475be22e6f2b4bf2ce1ef3)))
(b 85
(b 183
(k 0x13b46d16f33450b3ac22c8513ca93461e4ca4ef728cdf2364b88fbdda2939466f94f01)
(b 197
(k 0x29d0a85c651122d1b28c9734422c2cdde8525ca38c879aa4a3889d70f37c3087a0983be222119cf728d524b87bc650b01)
(k 0x16f2a6366f8de8b1325fa5ca310b3dd52d13c4545e685a367ba3a788f34c47b9e31928e1e09dc6511459475107bd46329aa16034b)))
(b 156
k0
(b 71
(b 183
(k 0xe18aaa4fd264a343c68bac1bd5227a168d946f3047c9ea92cd1b1648d459223cbdcdf)
(k 0x46f2ea90fd4cb7c790d19ea4e879e26f9465504992e7720ca3549663c843c6cdf3443dc9e68c0454bfd17511e27fa02819d709))
(k 0x49ceb43ce137c24e5f459be1273dc8d0b56bcc418ce09ea9235163c8466770f2355af7)))))))
(b 112
(b 154
(b 168
(k 0x55c44f72641e5ba26a7942e7a798ba42d33211024295689820cff3d42cd12652b90b9509)
(k 0x85859c65f936959066e855b8d014cd170f1fce5072986228693284a16879eeef21a4c9568797e419ba909ee728485028b2ac8515d0b43c7942602d1))
(b 142
(b 106
(k 0xad0ff458ee35c6d03424854aca710a7f90e7ba32279e284946d115a7f9463b8f735827a154f07045c4cad2746b8c827a248f20c810ce851ae020d66120d470f)
(b 90
(k 0x20256bdc4be024ea2aff2021fb21425a31339c8f09e7f8fa3fd3a7984f47852eaf1f1a2a59ff7732c6c4ecf713e3218127c65fa8493a7f842a3d3d185152968a996030f)
(k 0x1fea310741879215131fd0228d3a5b23c3f5558da12539ee112409327f1e48523c32a325b13d3ea8e0e16d134dc9f59c8f879ac0cb3d19cf21954626a329e30f2748793a53c1da247a6cad)))
(b 158
(b 90
(b 177
(k 0x12f88bbd333951b21d1d2aca095af71ee8ca6288a6e9a9de91a670f)
(k 0x13d38d3b4cd013fc7f2b48f1ce7ba029ea228ea8e779334845d088a74d6a889de0642448ba809573d87aa423a8939e3613c20cc63bb8c8123c9ea36a3a76ab4ce1e85))
(b 106
(k 0x2151d3dcb693a469022431504f23c650b0f099359fea38224c24e9dc8587a8c09e69236613b90709e894ee6110787a26b19ee809e24f44906ad)
(k 0x1469d14733823c9d839fd7e41a3611b8eb950f0658390f8da64e3519acad1de0a340cf457a748f8395a7b)))
(b 166
(b 106
(k 0x11b35a16325499c1ae2a9aab501394870ee1855746e1ea3)
(k 0x2746b4550f16c41cce1ac3dd0f35bbd3a1d8aeaf44ce3216838544ca610e38794e97a14674545722a9d77a6c27a5e8993a3f93e7f84d9851507987a129921c7b71a8cad))
(b 174
(b 106
(k 0x9efd044a14a3278d63ba12e322a858d622a77164d121546ff09ec54893f61622b2109447c9e852748934632f7)
(k 0x40c6426dde7b8ee4f9e41fa9b719cea31de8a9ee2791e4ea6a51a027fa2caf9de3389e689167f8ae51936af))
(k 0x1ecceef3fcd13dc13cf67f29683a8c455a23dc5d1e535395de8b))))))
(b 118
(b 132
(b 154
(k 0xa8a55df0d13d888ba4a8f3073fc485160ea4c8fee32ac894a893d44f24ec241031f9e80ce3eac8ba90a3d168492e3c95701)
(b 168
(k 0x11f171ec4091e909fd092ac4865a47a7e84956a30849965e790f28a8f61aaf293aca4c9469d)
(b 98
(k 0x14680c3d2147c264f13cb8c9db9ce545d1504f878fe4093aef)
(b 84
(k 0x116ff1ee11980bdc6538c2b9ee71bbd171f1ec445de80a266e88fc5501525ef27)
(k 0x3bcff3f5010b63c92e3bd092be91c0480a2aff4584196c932748f28c8c9fe849fa0af51464894545d80a2cab1f0a38791684a2a909c693832a2d2720c7b38c817793b11)))))
(b 102
(b 168
(k 0x265022b9fd132ad09274339ba8a8b22e9c28493a78a3ce70aa4e91e9f)
(k 0x4c9ce7e92f1f3fcdd45d1340c26dc72714b88a6608bcf696f33fe3e819361fe6373c0411e638f878b8cff1dc9f40e2212e47bc5370f0a5c45e684a1e7393e818e13cd037181dd57111fdff15))
(b 168
(b 157
(k 0x3fcb4674d53f25d091027ea1279)
(b 142
(k 0x2ac351e45d2644091e4c8ba7f93e97033a048f27e7a4ca750913d485193f5028aa262e87098c7713d1e8484c93d1527d3a7f)
(k 0x6720d250ad0f25d2d4242eb1977879274fe4d8972762a84a642ae4f4e92213d1e318ee9789b45ceb4845d4b93ee7)))
(b 177
(b 84
(k 0x49d16a39c297bbcf3225134ccf114b3dd1393b743bd1e1165d1a4610f5134fcf77193a99)
(k 0x1112747191e4ebbd2726c2ae224d91e4ea5c3cd3202f77a3ce73dce32a826467c0c3d0144d3f3181951e71bbd368b))
(b 157
(k 0x1371922c2971126d0945a5a3c9d638ceb26d2f0f06384884c7ceb08b4cc452a26c1329b458fe709ef4b06384a2e40a5e32ef)
(b 142
(k 0xff80a5c265d67b82767b01264fe7ec9c13d3a1fa9909f013dd164045d4b9ff0f)
(k 0xeb45c9c3cd16939368cc3c116f349e229689719c634b47926e320ff1922c9784bbc0c28b26c8f87847e034b77884a02eb26d173f4ef3fd2ee7)))))))
(b 157
(k 0x87b8c7f40cad3752d425072bceb1e64da1212d8c98ceb09752cce6894711878a33cc952160eab)
(b 87
(k 0xdd27a6ca322caf08cc3cdf6e90f09d27c1d274b51b2a4a321edf8591613c8f18ceb2848fa0e51a2487a6da2ab)
(b 67
(k 0x8091e51b844792e51b74e73acaf)
(b 197
(b 132
(k 0x2b4f742c9b464e11e4df28ce73bc479264f8548d244a3d136e8ae445d623e8b2a55701)
(b 142
(k 0x222a944d0b041aa61f033ac4491e4e8ca54ad22a8f296865104890ca7943ca390a4b0708f22cab5393a06188aa48b2252718dc20ceab2b41848988a3e1f01)
(k 0x3ad264d9e673a3c708e143cc27393a4592a468ea448f2a3)))
(k 0x28cad85b8428e0e32a024653add39c0f328cc30b548c63f93675a663d88f738a91e6809ee4daac1211a985528f6e84bdc255c044ae02eb274e738cef3f5a351)))))))),
(b 179
(b 117
(b 134
(b 166
(k 0x43d5713688a3ea3c6d1749d2b1139ea6a95a170706337a36838319bd2e14f1b58d273f91b1dd5a10e3f975873b)
(k 0x37416d4dcee1e959e60f73b26d6549d0b839077bb144ee1e7b87bdad3f45e0e59b5c31a9a59a164590e4edef13056906dd839e20ad26e0edd23c7b47d139da8e267078ba2a146dd45513235eee1))
(b 120
(b 146
(k 0xa303fced2583936bf455013cd1f43c41cc67284db96768fc0c1f4a31ae0e45a1edd05d3f946f7)
(k 0xc57bc7cc70a772a266290ef336c2860e859ee988fadd0c7888f65f94643a766d8a743cdb4d8ff03))
(b 92
(k 0xf704f8b9ae87a261df1f49deebf234db28c11a938794e45d3b5ac775f8bf2cd16f30d718e0e4fa028783fafc9f43c8d9d8b2a3f4b535478b89ec1c7f1f48d20289a8deee1)
(b 176
(k 0x51d1687bcc235471749c9b107819e26d93d7ba468b833a6c8b34676e10a3a3a1e2cb315653d709ee20c631fd6b22d113dd7e65)
(k 0x13d8fa2ef743c6ba7662a4e8bbccdb26aa3a9a8ba0223f157bb845663e879274f5e64d9b618ad14acf74c52709b8392f3b11b0f6e90f455494f441edea3d35c265)))))
(b 157
(b 166
(k 0x9b2ae8dae29fadcaf32cbf21e56c4c2ae7977a2e9593d4ae36a89b60cea91e4a32b48d0cb5192edb9faac43d6ed50db4eea287a6a4f41952b43cc4c58d95ac3)
(b 174
(b 205
(k 0x44d66619c26399477a7689a34545574fd21549122c826dc45d9d8f2c5)
(b 197
(k 0xab059bbd567098e65059b8dde89b02709e4548a8b8cab1137188ada30353ab854bdc794ecabbac741c7815d56e568d759a268d)
(k 0x2a565444718c5baa22c6a2ab2cec3be7ea5966a39ee99a871d4842aeab4d91a4edc26e9af35)))
(k 0xe34c447511639eeef3146296e8f9137b95aabb544d53f77a3a98a7656c5cdd11a27b1b8895a8b9310a3abacac530cbf44626e1)))
(b 177
(b 160
(b 108
(k 0x2ccc7374e152434d8f27)
(b 180
(k 0x276e140ca14d4e52344f60670a4eb7147819c29a942c7)
(k 0x10349cd131c156b3879c25b99c35ce130c52558ce0c33fb85032dcef2ccca1df1f49d43510e12ac9a30cef2cd714d4caa39ae18e871754226b1f728b1add1a8b)))
(b 166
(k 0xab7798e6712587a8eb89c25fd441c70f5998e5f95f3f06eace1e9dab455d6751d66618fa186a3709971b)
(k 0x56acd2349cef47d1b38c2ce1e5b9aa43c8f7095a57845acdbb3b1475999687a6e6a9bb0b)))
(b 108
k0
(b 87
(b 122
(k 0x3143ddde7091a5098ae3484dd3940c6a18f8de7792e72b0c0f26177942368278d6b2c6cba8423099c9aab)
(b 112
(b 166
(k 0x7932d1315c535514ed365bb8c4f4f28f8fea3b54dd0892190b33a8e9e8f2ab)
(k 0x156ef1a283b54a32bc6a9561dee54ecab45a365bbcc2ae0edd2da3ca3a469422ba42898d76a9ba4783d2da1036d1849e959124d28c6b1e5570f))
(b 120
(k 0x18b1b018e369f2adc2276e12ae1ed10ab5449b2dcce206e52aca18d8e545c2c9d8cea888e378aaa292e5095639516dd)
(k 0xe5081a1eab44e169091e71a660c689165a21349b2bdbac54f47b820e76e1395173dcef68a66819022066ae551d3952120616b7))))
(b 67
(b 122
(k 0x45b856349c972028bbbd1b05bb862262a4e3dca34fc319ee8d952b781b8c8e84899545474a9709a67b8a8a3b113dd0f5091172b0d21)
(b 142
(k 0x49d075fa3c46cfe3c9165798ad50a18191622dca1cb4d5b559285254d545315c2c3)
(b 112
(k 0xef5bcf4a147c8f28caf089a8cd63bd13474e54596ef3071a8c54adcaf9ec0c509ca81841a84e55b9514f4f2d5)
(k 0x116c50a8b84f76196e5fa2e7290623ac52dccb85a8c45cb777a1e57872bdcc56a8b2a771151cc548d1345dc2d1))))
(b 207
(k 0x6570956a31346d0b78895e6a97e55b44d3103619ee85a1e559b669b741ae8b3288a2aa0620840cee653bc413c90f2acd535cdd40c9ab3)
(b 75
(k 0x11b61b74ab2dc3cb1ccb)
(b 51
(k 0x18e9728c8f1465f9965998e612066e91e1aea31fd668125416ee58d851acce137461b1cce891a240c81598db1058e4a91279)
(k 0x13f59984551640c28b44902ab16c2256651a061556e709561898e650ab638fe83a76698459dc41204450745f27caf1ac44eea90a256679))))))))))
(b 203
(b 67
(b 134
(k 0xa30e19391a344f372ab3113146ea228ba3e519ee599e268c1c51d7a2f58a729a30b)
(b 120
(k 0x2f50742d5145442d8e5f8bf7995eef08fc05bac51076e9465f98e68a027fa4a779eee50dd47d514ad21808329fe2a92850b8c19636dd32cbf28e22e1)
(b 148
(k 0x3ccd7314a32fd3b2dc2de568aa8e9e9ee65c9c10eb78897ae1)
(k 0x27a9da16f33dcc5345170bd83a2a9eb843967a708dd10b72a76f346d2b45cd136c72b857a789943cd666e946939c20e5839de6722d155fa3ccb))))
(b 177
(k 0xe13c4dd23ca10a180afc23e61329424d90ec732c24ebf6b8bf49d1721caf7784d98701709aa7d28c21d6e2cde6519ba68846de643b1dc28d)
(b 117
(k 0x42c9b3fd114f445b543958e6a9e651a6a7099424ef31e66a7f91f2851748479809313ccd5376167d)
(k 0x709aad1072b76222c855c058e658b74696d404d703095b0761b94793ecf5171de889311b4d535c7d859c2f1))))
(b 91
(b 211
(b 117
(b 71
(k 0x2570b4d52741c42daa709e66ec840a6ab111c281946799bb151222a8ce51890854394592a0dd90a2cc30f)
(k 0x13d26c2551570a1679c8488a7a9da42709ee1c27d254f38ab8c709e64aa3cdd23e7b8f74ed07908279862242c2b61f0349e62d5))
(k 0x63c75650f25991656855a228784d8f3d3748795221ef34fca3598fa4a84f67e95b8c952056e1e6b356c54c5))
(b 117
(k 0x1318ba767ba42e323c79931455254f5c313444255c27ba56909e6938b385a22d5)
(k 0x98bc4475313c50a5192a12aab3553168adc7d1e6c7a62898fa11b98aad131f4a38184c61689cfd0313d3e90b1b2b5aab30f70e842bbcad28c79558ba3e892c6d3d1e44d1467d1fe81cc5c6c7)))
(b 83
(b 211
(b 117
(k 0xb312347c822c9947915d819c26dcc52b5048590323ce18f9aa958329047923e1f3512783a1e3dca33ce264044143dc3210b67790650870bdcdd0bf40cca509bb3b3f94722d6640d0b404873753715)
(k 0x21edd30cc74747944cad42cd309ec04a12a4ce9a91f484a916669c75161673d31cf25d04dafcc74fcce549665185f8731f26caf34cc72a4729e6b345863acd5b15))
(b 117
(k 0x1034d9ba202e1374f39d89b8bcc48ba422069b36e267912185a2a8ba261fdaaa1)
(k 0x1033750b1e418ee38e986509c26a9a20d58eaccf26e97408dbbdc70322d66709ba6595e1c250a168ec6d1361a1489a3a8ba16f10a922c9bb19a65993b4c4b30f4a18d86aacd5b15)))
(b 177
(k 0x384cec35e53f254ad4c447ce15b9ba6a830a557e56b44cb0e16e877a268b3857e6595a799568f1526195611661155114fd3d2a4ca56a62c7)
(k 0x10b0bf4ac5da8c451341d454d48898681a1e8582de031f4c513385a2658ba194794c58f3d))))))⟩,
⟨(b 103
(b 171
(b 167
(b 71
(k 0xf6972cc48d276190681a3e2dcc730c7f07b5ca7ab0952973be5f41484093d0d0631a77613be5e81a3f1d)
(k 0x49cf66898b213bc8e8953c9624598a25f29505034748ba525ca3a5741bec338b2488f616529474953c972c304b906dd629361065c96479949969d))
(b 187
(k 0x23a7908b3d9f6338ba65b74e30894593a608f22c841a3596b30798e875549c64ea022c82858644d85c2c7051b0897a0c7b7d936658834cc7b4e92a1dc9526ca122445936498f76132d86d1)
(b 197
(k 0x8bb84c55cb74acb44b331c0cac71747b7099618ac3184694bda271d04b0a5e7d841c5cc9114cb59a1604bc5cca3091aa91e48710445639731d)
(b 67
(k 0x6ed1549152c6aa232997590c3a4d041968263d9431d86229f68ba7644a168f996599731d)
(k 0x8eaccdd2e7310dd58a3a63d84f912e33826d72b11731d2a5663d8891d459254585fa65689967c8b0d947b2ccfd31d0d068db4ea8f9925cc74f932c6b51)))))
(b 183
(b 162
(k 0x2bc830857eac48d136938f64281650a8b20e9eacb14235614a5fe82a7e9ba1e9ea571d0af548b26296280a5687be44696e4d8353255e8e9414d5294750713)
(b 132
(k 0x40cbd3f43c4598656a848d0814195a319ba4dac423ec34584ecef05225260b3052153620a6541b144595a11f204ee4dcd4654742b50250ca60ae1)
(k 0xc34c4f9b8a6b0531cd926682ac44a58e56882ab5296eb84194852053582a166c8b0ac4f95985853570c151d3dd8f0f)))
(b 167
(b 162
(k 0x2570d22ec547c5b936458f657c9d2926287be47ea82969929aa3e94c4c97a1e89a5264a6a43a3f030f721e6aa0a3e23e7794bbc25ec7b0a528185ca6cb717294a0c87778cb8f9931d)
(b 156
(k 0x4fd1f4d50f08759c4d294f4166b797936688ce638f680aea9e895d454547d030434dcfcaf8ea044a5a28e8ce89a3e43d1f6397225f1d47cf6c32c286a268f82e61f45585019498a9d)
(k 0x8bb84595f29d47c0f723629c28fb0c1517ecbc8b32a529e84ba14c72cd034098a252e13f5353e434552c54e87ea14b09fac70a29766a7eb74515c250ca4b961c3d1d)))
(b 187
(b 162
(k 0x4745865e3ba1aef3dc8b32d0123a65be4c910d474ee4d9f264a8513161779fa8183badcad22e3a4d9f28d)
(k 0x21b032ccdd344f7014586c7b0a3a979fe8ba26ef3e430e067c93a7790d10f6195a99b1c7b3453d45d0b38dc301))
(b 163
(k 0x10311d688a8b0d8e4d9316e88130d612750a23a9740db30f045eea8598863c3d1f32e0626d415442356735898b2e05595a48d20699a1f6113158d463afb)
(k 0x31e7e869fe68c74f942c1754db65799aa82429f21668326c53344c70a943abe5c9933d081779064692a5ca5ed907750882659065ca163afb0fb628708d3355c5419e8b16ca1b01))))))
(b 121
(b 167
(b 110
(k 0xf290a140c6851e4674a92e29926389533d2845c50a7d952a3be418df6509ba409663c844dd29c8640fce627c3d0a9b)
(b 124
(k 0x40d0a4a93efb25c4aac4204b327df64baa4a1)
(k 0x47dd2b90774f9424e92a0caad215261728524c7910a5c944275727b375370d09baf81cd3e83274969de938ce849093da6d7303063588f60ee9d1f495204a12c5ba428879dc8526c0fb094d9ed7297)))
(b 112
(b 183
(k 0x43d1f4f47b2bd0b4ccc903eb255244839a152b43cb14d93afb083869262f810a6c9d2149f24d12d1)
(k 0x10f21e40c3263a86a6caf7d9a280bf4ef017289589c4494f5365495e4f9264ec244f6120ad9ec0d0d879921c4852bc8d10a3da062895e87a1a3c9629b275f731))
(b 132
(k 0x24c9b17c6d0814d9164192697018dda21235123a90a249f64f831ccc73374814b8dab11ec246ed276127ea3aa287d8e23dd444986822612869c42748984d44235534ba6ea2cf642ad)
(b 142
(k 0x26d5e5095256c74e927b0143c0df514f4852347b274837d9864355a4ba1f2112e4e84c49238a5c5d20c93548f625c9d569424488ea55133ed2157822df6af136972b56309)
(b 162
(b 110
(k 0x6f09998d6222d2f3a9929b2048309b90a1295284485314f63a749ec3193e5092a2269b1bc9f3e64285)
(k 0xe6712e47b0f644ab4c320658842572b1448de13d922e503325414848942840e631d2b4f69b))
(k 0x57ae521))))))
(b 115
(b 162
(b 86
(k 0x1373154d2927c4f97423652812528495e235312c4a986acce311212f4ace23d93d3658882a440fce69b2345b598a1ac45350b2b47487996216569ea3a734f89ecad1f455274251d4a55b03)
(k 0x13f82a2b03224b70732dd66207292550d2143263a65a1e43c6d474ad81cc5368d2bc4495a5b810e1ab316d3719c271b4392bc9888e9852f599fa2355a4752d4550933c0d36b1))
(b 167
(k 0x9340c3d8732053664a0654b84b72bc7c96640a06167032be1e20659cbd132b4af77a0c429de5b95a40ac43e50a488ca1c8d28e897bbd13384b14087b3bd0f2750919e0697)
(b 171
(k 0x1270f30cb10328ba372c495ac92698a5ccb08d87a3a749960e70f27a6538ced4184bd6e9b2b562b3)
(k 0x11374ca416a98c7513779ee58b64ed3f50b374206ef0fd81a5cb73b5b27c96225dba2630d2c42628339a7a58c0caf59c3c819067c92e06577acc9742cf9989da137032dc812bcdd2b56315))))
(b 163
(b 112
(k 0x43c4d95a459e4a9204b7344fb16c22d3e4c43ee0686a5275415524d98242a0c13efb3a9ba4396e5691664ac41cd3132c8b2de122272940e1e64894a3a89325312564da53031edf68d)
(k 0xc70fb609d21434c56a56c3d2e57821e9749ad4af102fb89844ab4af174c1286122249f2bd62dd11322caf2a5ba5b8175628b2a49f2bc9b7da06c9))
(b 91
(b 187
(b 112
(k 0x9b1cc44d36459a2499d20f69b7795cb706e2d9d2688ce4291683109909de8193617ca998c3c89a1258513908be81881989f2ad0b0ab61281996c1)
(k 0x109045c4c9325d6a8488aa049ea47093fd5add3bcf940ce3))
(k 0x10f454c949c43d67213a539056c0d66649d208326e06b3166c97d8b0a2ab33243056664cf6120b1bca24e30ad4ba1e3da1a7db741bab17db26431d))
(b 85
(k 0x137085285f6c943c57cef2b54d3252d455670325c042abdf6b1649c24bc844fe064b8979f6b72cd93050ad2d4c15092670a0204d90c835ba859271a067784e9063ca0aef44cc159ca4ed)
(k 0x54a5ce32d43ed62c9058aa6127ca0626303434b187929114cb13158a52a92d4917d89b2a50d2bc912d5deb3))))))),
(b 171
(b 183
(b 154
(k 0x16ea11c4ab124dd17e57ca43463e55543445255b99a992b4a6916a28de4f9071957e30873d0da24c85b994cd4cc9f26eaabd)
(b 168
(k 0x85b84dd474d5a3a176e12fcddaaa654d1c25f8723da823a9ae6492662932468ba1c289a8edd02ba9dbb1f39d43a686f3751717e4adbb4731523446aabd)
(k 0x17a8bb750b11fbc97a96a52e13352b17ee7)))
(b 93
(b 106
(k 0x28c595ba71147290bf3ad1f150dd838dd37a52668a2a6e0705)
(k 0xa76e96e57b24176eb669ba6a95a57a7d03107538e61de83a9c733fcb2a5b135e9074bd463d9ce206e76a8ef1476e9c3074a4eb39d1ebf))
(b 83
(k 0x107399aadd40cad2649f28cc907f539a24794614e738399a739d64dafc3da266a946689ceaf)
(b 73
(b 106
(k 0x146134544915983c1442dd68aa5282897b450583a567b096a64c688a5268936468e2a7037473073fe8e37ae20937188c740db0746e0a959de40caf2dd325195acd)
(k 0xbb334c53ac44532b737420e7328cd126d7e5d8995788ea5a478eb5650b4151f504ca9928d6f2f2b445d4e82932499927093e29d5e5d95a75c4c2ecaf8ba06739d624c8d5696ed5))
(b 63
(b 223
(k 0x1d7595fa84a3234318518b4995f91a498819d649a648f28d6e24cbcc52b45197e5796ed5)
(k 0x385768f344af31451875a3da23c96e73a2a3ae52bf32c4997e3c98a2096e1cc144bcca20e92a532f5b95a57aea99))
(k 0x8396e628e4bd061558f2991051c5560cab74446f24c8f1fcbb2b423f035ba2a85a22689ba37aad326a8f41073cafcc53554e5d87b5b95e5686ec1d152b50b2dc1e4de62b45562d))))))
(b 179
(b 168
(b 183
(b 197
(b 202
(k 0x19d45cbf37ce72b4a70ad8588d5e9ce4c8f6f306b5394655a3656b7427771a1a3611e55e16d6cd)
(k 0x11762b745e9bacb265630bdb5a6a51932bf48c2f5ba5fb445aeaeb38bd93a469b98a2d72d3362ef7))
(b 177
(k 0x3dcab47cbf4dca2a6a7bb8428759505455e95add)
(k 0x4d45b9a26e95e6694e852b4e72fc45ed2baa64baa8e314bf32c612368a49b0a13e6e9923d8b41c2dd5d7465d2366a0bf8fc9c8598ae13cce7057539923d9264f91adda6932bd)))
(b 106
(k 0x125a2829ba3c89f91e51c1515082dd079709ba56b4420a6427690a33846723e0a8f831904d3125a2245ba34d323d0bf3d86f8c6bf2dda22498a4c9b41b52d3496e649225788285)
(b 176
(k 0x4d48d2657ae11a2af314c9099518f247a5a0a3b58ec6327d7a57afc29e865d49118170a8f352357a6293f45d1d49d5edd)
(b 197
(b 85
(k 0x66b745519a6eab48511a1e93208a9916caab734c28cdd39c5a414aa6982a8f63d4c82aa64faaf)
(k 0x1eecd29f0268af4bb13693ab428e6ea3afc265852a9ee5f9a20ba932366ab71924cad22fcd1174991327d2a8bd3dcbf3452342cd71eabc4d57a799762d95a132931756e8f))
(k 0x2bc2de5a991e67093256a8ce718add09f669e68f9ba28d1f334dd6295a1331f334bb384ad27cdd20a5eb16b28f)))))
(b 166
(b 177
(k 0x27705205473dc9f2ac4c8f6559eebb3844d62697922b88cabd0f71a4f31ab714fd32709229aadc1edbe779ce5187366a26bf)
(k 0x3544c97a8fa172d514ab047ee32d4c97aef1ba5e8692f50a93847c6996a7e994156f1b))
(b 167
(k 0x66a4e55c5d3f2bcdd5d51f5141571f3368a69c6d350dd9da364f4d573a3e19b2f2dd1b2b4ab385ef15)
(b 144
k0
(b 160
(b 177
(k 0x1354bd3b2fcaf2acd51134bde6559aaa9a8e95a4f2d0bb8d97ed308f2f64e5789ed8d270c9b1c84ef4ecab5bc7c0815b95532518f64297a9a97e0b793a5e8fa64a351cbd90956cd)
(k 0x8d23eef2b43857a8f9aa11b4724c635bc6cd333527))
(k 0x45caf23655c96ae265a231b474d385a8e89a666e8d3384c92f4b78abcd27344e7))))))
(b 187
(b 165
(b 183
(k 0x4dd1750d1b4f52b42c2dda29ea56eb13d8ba4e75a6e0b7c29a3594f4a78fa56aebdc7ba16a6885d663e8da5aaea56e1)
(b 193
(k 0x519ba6897f3d3848f9ee8aa368ba568f0e18ba3e6e94666aac39c7a75a365690ad5)
(b 213
(k 0xab5653d3547d154375562a9aa958a7c2d2b70c4447a0a739466e9c2146f739daacd)
(k 0x1aaaf2eceb384bd2b45b85b8836d56515534da2a866a22acda45796e5d1a25f96e4d976569b70a690af6a99a409464795a7d))))
(b 167
(k 0x22ebb11155c9d3f2bcdd47c708e157556132b72acad315aa899bb1b)
(k 0x16f1722e8da5a938969d68fb46426685ea34d54bd2745c44ea69fa6a90bac2055d4852b2ac691f53251b362af7374df44497825f115f96ed12f5de25f118da4eff)))
(b 211
(b 75
(b 177
(k 0x9979a064d868ab4931edd62b5071cdc2bb041499d64f93626d32bd11e11ef7404e737cf340c3ae270750a5a4d877af4df5387b9de8b37c9955afc3ad1e3d90e6489abad075586165e211a532b7)
(b 165
(k 0x25a9fb0a689a47d13d47b2e96a3e3ec1c83a4e1333188a4666d7418add8999a999ce17ed13143993ebd39e3f35)
(k 0x132f340c1330b345de5753d374d1839a711093c457e23eb72ece129cad44cdd11f4fa4e88afc37d7e8f99a88aae0f05)))
(b 183
(k 0x1ce4cc047383c9c49b5f94e6698a95c1c7995e7b90726ccd3acf35f94f15)
(k 0xff3bd0b13226c6a91e98a6b1f5fa1656c0426d1f39d5e5395a2473d29cad83c14205ba0de9921c9f32481579465091e5384dc4ceb3bcf741ccd3cc8f28d7f15)))
(b 91
(b 219
(b 183
(k 0xb713d5b817aad7599b3d4ae2af737511049bad5a519926e94e6599a4c824da33d454994dd2f3356f07)
(k 0x5bb9e0f3d44c6895a5b9330b3742dd3216eef6885a9a9135e9bb111ba08f56bace127a55bcd130a37bc0d765384084d5d013478ce6694e45885a4da26909347a06409556e0aa1cbdd032657b15))
(k 0xad8a96e8daba3e97a3d1578584f6d6b7091cf5d666a3f157b9ba15a519ce66aec556224d879a3e6746ccd1e67ab7374168723984fb2cf24c81ccf49b3084fbad110b4e124af60f21))
k0)))))⟩⟩⟩,
⟨⟨⟨(b 168
(b 151
(b 193
(b 77
(k 0x4f5e4c327ced085594ece713e739a4fd1b45867295906369fabca7a5d9ce5d)
(b 73
(k 0xaeaf159269b4531948ca2ee7)
(k 0x378fa8c9266d1949589a8c9ce32976911fc688f680a72c0aba7902447b9c915424a8fa149d44907f4a9ce3c873bad27508925d0eb50a327ea4e1bcc33283a0da27a6d2b464fa51)))
(b 175
(k 0x478b4831ed853029ea668ea32cb8da690958bd439ca2a8ea442467ea3a2e4ee4f5d)
(b 202
(k 0x5e9b154af30cbb1fc515394da7a8ca567d12b8ad742bd763fa4c516569c8ca7e9ce594558ca3a9e9742cb175767295866b432b4dc7b4e62a7383ed5d6b4e5438ca3a6f)
(b 94
(k 0x24f197bd653d16b9c8af27c7d9ec5c6b9cf2f)
(k 0x12747d370d32f3ac4de32fd57422f739c9ce95a329e8455eea1a45973ac8ad74a2bf6b25d474464eb4dd279d9278e8a1a97394cd3d15d5ce7247a668c9cf6b4dd3f8b839c5a3db75273f65e6f)))))
(b 211
(b 160
(k 0x2024dd3b8cb84ab4ac479a24653e5acd72ac7b95c9c4edd69b9464c8174e68f3464ebb)
(b 106
(k 0x3d9a205914991c4195fa36932398e24b1a449dd624465255ba3f4f6a39bc2393626d4235ce24f87b1c52a81)
(b 142
(k 0xe135c792849f1576f89e3c92a5793e6f0939bd4270a041e5d6256a1938d63d9ae8c9c25d)
(k 0x4da4ea109ebb48d2f2bc9f38423cba3493e3c8f611ea12bc9f1ec5a4084faed27384af1e4811eca33b24e5d9ae6a9c299))))
(b 175
(k 0x1a64f4924e9daba9ee04d74d493a729589abf67670a92a109ab749975c7519)
(b 67
(b 181
(k 0x93a86cbd853557d6d4f55528e999436946426576418e74b893bdcbb50a3349)
(b 171
(k 0x49d326ec8c49d766a99673c5c93aaaa2a42a1ced19)
(b 201
(k 0xb5c9c7e9774735d19384385766fa4e8ccec3f626a38e751d766b9c212637aece1bec5c5264e4b9d61ff173dd764ecdd3acf745d9b35)
(k 0x1475da76aec845d9534935c9cb2613baeaecd7a4893d266a7ea32790eb13968c9d475d89f39cdd66a32232a36b89ea731748dc36d1176e9ae709767b853485694acfd2ed199388f464bb9d9cea1))))
(b 79
(b 193
(k 0x6f4bd0f4ad1f08bb45773b15648976998ca66c4c2dad15d956093493c8ca07140aac23dee4faef020a76126cbb3f543271ce75a669fa4eabaeb1d)
(b 94
(k 0x35cbb25e7ec4c97a2f091438b9fa879be95d142edee4fa5e76a12a395d5b565485fb271d693aae9ea8eaaabf1d)
(b 85
(k 0xa3db452702791445d9fa50a8e709ae9dd142922d3cb2f1d)
(k 0x2bcf32724e479c2bb04f23e4e49d763fd1cdf40466a266b9c275aca84a6628adf2927928509255018b8689bb274064637cdd384af49e8e28ee723e3a6f))))
(b 163
(k 0xab6bcd4bb126a38f28c8a3e04a1195379ac4c0d4f2b2942a48dd2042274727f02513dd499aa33271472ecde26e4dd5f5ce4e8caaf351574745c13f5f93a6e97a8e93288d72ec3f84a794650345)
(b 55
(k 0x2736d4245da72b59c26ba1227327404bb464df170bb90a7a3ca33471c25d8f226612aec8c90a722bb214e4de8ccec49d424bb026b8fe66ae27b976272796067735)
(k 0x176a3847944bb2553549a7613c79254de35cbb385474ec79408bb176809bd1d4644edae70a045b71))))))))
(b 174
(b 126
(k 0x3793e51b7c8f09f89a86ad85d22c8f27e762b2fd95a46dd14b9aa461165d2a4a31beb2a3a06e7)
(k 0xca713accb26c479baa14ccff4bd1928c7f9966aaae8f8d1375362b26575a331339c73a5e948ff9da3e2864dc354575c24194556e9ce8fb5c1c4bd9da56ad8ce4655232dd64d875a7d2b7394703))
(b 144
(b 166
(b 196
(k 0x1bd3349c9f12799a2e558ca9922e4db9c22b713795e1bd27618fe7b)
(k 0x3962254a2f3326a3da6e4c96b8b9564cd1757535a3c544668e26ca98ba462bae588a3e65ce49bb0e7fa325e8f68f8a9334bd1fc711eeb727))
(b 178
(b 201
(k 0x6f7edf45d3353b2043a99a0aa7e19a2b2e926a49020769b334f36b4d4279165d93e3fa3e54d1ccb)
(k 0x3faeca920493444ab0cd424de4990288dc49aaea9ca22296e54251d4fd27b589cb94a949e861e51d4d5112a57332eaf190889762b9ca3a849a2a3))
(k 0xdebb26cd523a28ee58f97699a7e0fd54dcd492b65e8f73b93bfc5766eab89b8f99637466a226ed747932d19938bb2f4d51117299a54b74a347e8f13)))
(b 171
(b 166
(k 0x75cfd3347ca90bb73b34a3)
(b 154
(k 0x1a2a1afa49c5d1f51c45dce65a8f330bb66a866192e3c9c323159ad8ada3ad13c9c21373b1434a6469daecd54784caecdd3952926cd5a399727)
(k 0x3340df338ba4654a3ee13452b4ec6ba46a3bfc176cd91952a39fee7)))
(b 177
(b 151
(k 0x4ed9ae139d3547c4664e257274d51f4bd3b66bdd1119a939865183dceebaa3c0c0d297458e2419221175db452747a8e2bc65286ba998faeb)
(b 211
(b 154
(k 0x336e647a1c09465a28d7270d19392e38aed01254255426687bc9d764b032b764ee1)
(k 0x136dd13548e4eff4453b44c2af2b52d3f669a25d9492851f2acd728c5da56a58a3aeb364ef705264e7f02e9fee6cd2a5eee151c13687619763fcf74ee4e0fef72ed9b03))
(b 175
(k 0x91bad3b3fc525d71d)
(b 67
(k 0x44d27385031540cabb35dee4ba26819fc3457650aa425d76708972ee8a25e3a81bac2babb759ba818329fd2b52cbb7b88ec8c9dc0dcecd)
(k 0x1ef170b4e73fe8a3ac6f205350b63a204bb12d35335479d88c8b607710d73587a2071932a024a91340d273454245)))))
(b 166
k0
(b 165
(k 0x25cff2ecd73dce713761a7e45e665da76e113589a5e889ae8fa4675a561fc9f2eca97b84667697c8dcecd14b8b9ba91a569d9aa6b89b7f8a4aed3b47ca12a52b395ee61c8f4ed2b4cc9db85d727)
(k 0x45c93ae6a4a76f726c45e8a9a820e8655a764b94295d164e91bad1f44cdd)))))))),
(b 117
(b 100
(b 146
(b 77
(k 0x15548cac72a933d1dc9b2ec22b3b4a64e51a2e27b2372977212427ba3e8da2e68d594f61e98a0735)
(b 101
(k 0x464464e672a528791f2138cbb)
(k 0x1ad3d1a479124bb0eee328e359065dbb4728b693976629a227b0743e328f119c6a72ae92313252358299dc8f26e4e81a2626b21729295d887a3c68c85033752944e324d)))
(b 142
(k 0x1c47b9ae729273950b38c84a1)
(b 126
(k 0x23c81829c4c7723c9b87b6c11f7e9c4a1458de0539089394c9b9a9c4a11de1ee31da8ca7a5d8a39dd132688ac9ce34d5423f513494ed4f44f64e959768bc84e2f7)
(k 0x89c3c9b1346f1037690949ca340dc67291ec7))))
(b 101
(b 134
(k 0x7badd473850349cf321c2edee7990e6328c40d116ba3e949a2859ee4f0dd7ea1e438dd7ba221ba7d4ed11486168b)
(b 142
k0
(b 148
(k 0x87d65494452938421f2942511488fa79a922165d90d541eea3aca62a48fa85a1e439e69dc540ee5d4a4f32ef1e3f6432510fac8e128d2947cc73cd223089328d293ea9243d2b40c7d3ddfb35)
(k 0x3dd0f3f4465c2272e14652266a62948a322c9b3e88b7ec4d350db8788fb941cc655ba33274ed132edee6888c9f449e32398ca8b2ede61ae89d1d3b3251f4a51743c565ee64a7672a2e9ac55c321))))
(b 102
(b 90
(k 0xe1a4a62325da9a8941bad544c4a2885217a324d9da7d27a359065d8e26e8ae3dcdd42daa350a3b5de66a9ba2b9c27b9133dcff418b30bcff36c6717e1e65)
(b 70
(k 0x888ca9e9c4bb1849b04947826b3dc78754926ced3890f0b49b374cae1087994e16b9ba206e13dcc93750b9e9367d)
(k 0x3760ed744c9ec0c9b03267af36b9c6a78656e889bcdaa4dd1c3562e6e86593a3e9b96ef71474650946d154a5ae243137b93d81a2e4d818a6590c1dbae1)))
(b 108
(b 134
(k 0x21e839c25db5c8b8f26b9c279b74b303ec649e87a4e7997703)
(k 0xc772b740d516f32ecb724d030e13b9760eedd2ec9a24e72c84e144cbb3886ea064d926639e4fa731c279a3c40e1e27a2e5d88b7998eed))
(k 0x1cb073b9165b9de4d4c54261e3ea2608a35c3cef21ce581acce12ec97)))))
(b 121
(b 157
(b 183
(k 0xa72b4c78caaf9c66ea0e98a92a320ebb0a33c91663c2c8789dc3cdda69fb19)
(k 0x51b8c9b334ad374e10a96a9461aa79a48ca55065549363c95a4252944d31195462aea6e5d498c9a48b9c68199a4598efd))
(b 187
(b 142
(k 0x8cae240aaaa49a559043f2ea734a92d55740ad1aa9e1721)
(k 0x93a32a321e51b8c9b23cef21647876c3cad7b9a21faa749dc6c72ec29e3684a2e45a165d9521ad1742c8b2edee93b54ff1166397656890c6d1948c38cd256c3c5512156c4cf752546e1))
(b 217
(k 0x9e3527c1167153a8c9b2ecad032a2d4e4f95a0675395a459c4752154735111549365d95a5515963845a1cd53dd665d864a9d1735466bdcd15195afd)
(b 87
(k 0x22e1632c846923a90a729a99a45a623287bb54f37e87bbf5ab1a632b3)
(k 0xa11a4fd334c7374a90dd4971228d092b4d298856bb5890d531908c747c98b1b0b7e91141d0f08b519ee87c2c90ab26ac7e6a71)))))
(b 105
(b 122
(b 158
(k 0x23ae3065aa916a299a854fc1aa722736b8c9fb651c290a3287a3b1508b778a725cab3848b9fa4693a1e1c293474ab40e366695b3d)
(b 102
(k 0x10f11755a46e13250311b29a529e91232bdcff212939c29e8fa418a7384f722ccae3)
(b 67
(k 0x94bb53d5252140c849fa768ed94a420fb1d9ec9c1daef949c29f9fa81864c45033dd2919afd71a4319)
(k 0x87bb4ab4752107d87cf52b1391a832b8ced484f78a912292699e90f136523e9fb270f793a7e8b9fa8593f3b4ab8191b3bd3f45ce140e1f19))))
(b 112
(b 158
(k 0x21e87324dd0699ea3a8aaac7d27a55a2a438ba429ba8b)
(b 142
(k 0x45b5e7a909aaa3)
(b 134
(k 0x11987ca49dc1c43e0f0b21c1690f0312187a369da0e5da168ea06f7)
(k 0x77a2cf7071bbd0b28e527b90e107191946b1dc893f5570f11b47dee438438fb0f0fa0fb292ae1ee341c22a9ec85714a61e7ebde32cd2ec1f4a34dc2d8c90e3dc875b9227ea1614cfd5597703))))
(b 142
k0
(b 102
(k 0x2e99c1af0f29869538d4248aa7b9fa84a247b8ce2aa12649949e9ee89aaa9c9e29491670aec7d)
(k 0xa13cc6b4f52921c6695a174f345d0f4a443e36849e66ac2cbb21d6e8f1491a8524f71a99c878c86738576328faf1)))))
(b 177
(b 116
(k 0x1e68f22ef71bd2b22cd10e651a7e9a9228199a68a76e1)
(k 0x10f0672ca8d567291e5399a45b1c51e322593648a423d9e62067993d5663acc0cb0b46559558a313ccd3cc32ac29593b3de32689549b718e33cd0b22c28b278ca9266bde42b7))
(b 187
(k 0x8ca8d56c71c668843dc65d2acd58583563693b8ce13dd2151adcdd3347b88cb8c8728e1e43dba6388c93ca3226f71bc7d375aab311b28dc27ba267f966bb)
(b 87
(k 0x4654742c2a98e237216361668adcdd05543cb7b18c728c9b3749ca428ca6a98b56369f890c7d9ab3)
(k 0xa32d99ab349ce129cc922cc711e59919526168f871b4da2b7216568a32acad639ba3e89b374f30e58da12d5335661aad15d8dd4442ae165d9fa939ba3e9cb091667e98e5da923ec971a71)))))))⟩,
⟨(b 183
(b 117
(b 102
(k 0x32c708fa93a1e55174708cd07183a16e19ea628490988a260798bb84712648abdc7d938d46122293a2683887cf5ee1e68b3861665)
(b 100
(k 0x29936eb38cf737cbb24c1272783abe6897624649c1cd122c9b57e16232351074ec6b0b87b841c62e24e794654d70a127e8df28e659e5154a487878709e4bb45c710771c68eb7c9deecd)
(k 0xe103c8d6127b9e649d0f0634d8e647c2cf341dc299085b5612b344cc5334930eb458ee278c6499aa24c4d5d9be10762cf438c45e6ad)))
(b 121
(b 157
(b 105
(k 0x1762e8fa351d4610ce8d88d985e6278ba1ef0f5197665)
(k 0x4daccf33844e62e8594668a7e7b8669e4c728e1e2168b7089dc3ccd28d0779a9ceb079859466686061f0b2eca3709be276859670f0639da2ea6bdde6ad))
(b 187
(k 0x878d4f7051aeca77098e599530b)
(b 197
(k 0xe10a931dee9194688a2e6d9c27591f0f49cd10f33ad6670947070879e56622d524b8651c43551879c3cf749c1c4ea28e2e7ba7664b855b0b)
(k 0xb30d142eba2b4a728e6a2e8f2352247514663a2e8799a7983854663a1f0b569073350f3cd6671))))
(b 97
(b 116
(b 158
(k 0x1e307444a32ccb749c3033d709115264e98a2715)
(k 0x84b8d07024a2c678588dade5e3c95a9f878a22aac2d3f4a4e33dd46e137c216b72b48b31a4e16f0722d063cbac3460e16f1b41cad49d3f1e616d5))
(b 114
(k 0x3ae7a93c2cd741cf7058e2b11799eea3a0e19d97525555357d1e46315498ab52f51d870a7c455751e7aaac6e16e1096bc5c6939d61e275d35750cb554461709)
(k 0x3cc4254693a1e759e61e6f14255a7b9be53838d47092b4df55b1cd532c07975aae1689a327b91627a89c3d1b4ecd77998eb3)))
(b 105
(b 122
(k 0x22ef111949e1ef711b3595684c2ceb11543cca56a6266a4ef3)
(k 0x42aade27ba8e99a7a93a526881561e56b84855554549cd785a12b71c233a2a4583522d4620eeb4bcd5445273dda266aec4f6324397683a16116bb75842a2c6f3dc7d1567b8fb3d79a12b3))
(k 0xf115785a4e89a0e669ee8ba52a3042c4a8399c7970a1293885b851149d4666936b7214a702ade2d5839c628689bde1e15707454236f145556cd2dde6b3)))))
(b 175
(b 171
(k 0xb716f152b4a94b5553c44cae22f5853c6aa690cddc662aca4e859e2c2afabaa4a2765d5c5473c6aa91099b2b6212a4e2f5173862a7895532cb32f431dc2859d697a64bb49)
(b 177
(k 0x32c6567c1945d549665e9a42f7125d996228ca5754960531564df2f44a9110b350997999a9da62939ae0a489d6e2ea65c216ef33ac4fd3251b84d13357655)
(b 231
(b 174
(k 0xb29321aa529eabaa929ccb04f6330b2452d4caba7e9e266adc152356391e68a16438e221c6351b14133752ae16a1a5a66989094c579899494f10694c9573d4a632b3)
(k 0x2631744d2742c25a93bcd196395540d2715ae1859a2ef0aab289238a664285baecad3cca337d327881a67acb5555d3457b07))
(b 189
(k 0x3c58d5546d5953d18d1aa143453d4a566cb1e6429fa5d9a211359594aa99040d9669cb875c1d033cd2240dfabd)
(b 213
(b 117
(k 0x1311948b3442169b81a4e6f9decb)
(k 0xf141cef37ccb43c32d29518354a5666f98e32de23d0c5788ba689b49e83858b0b949963850f2dcdf2b507788519a2bb31cb72e954649961e654c6d0f59a6a6f95685))
(k 0xafc2d0337c262e18597a68a321c3195267a78a1a9ac6c78a7a51a6e9985db8503858e1566326f8719ac1c2aa6d4c90a5ec9c3f5598590b98840e33719ea4f0f))))))
(b 191
(b 171
(b 117
(k 0x26c450654ca2e1286a91)
(b 157
(k 0x1172647524417717356db49)
(b 177
(k 0x2dcca992ca54d24cb2cc5da36779d627f173ac9328e166f9ff71)
(k 0x31c492ccc51c4cb05528d27639760e35bcbcbb48cb368859c3d03525255f459f2eb8a934d0b771a8e386929f84dc3cc740ca369d961699))))
(b 174
(b 117
(k 0x13e519a426d664293e912168184dc56e20e14fc2d0321ca3ae9542cd3228edf4f95a79946fd)
(k 0xad1a20819570299214fd85adccd2ca569569e94694a2a4288c9553d45440eba7ea141568579a168a9326f99552c714779a3285a528aaba3fd3d32c9b0f3969fa99454aa2bb033cc1abf50ab3))
(b 177
(k 0x2ed893ad272f4c70bb8b97a59bccdf4ed350f35d97a77a4e68a36639be5686d1148d94654849abf6d56a4e552153570c2ccd)
(b 180
(k 0x45e72f1214b726cd14a52722e166f179a6aff354e1132639462e3192f67a1527d29d5565d2b32c994d5e30317532b2e2a93242865a6c853444ed292a90ae129ebb0b)
(k 0x272c77ea5251a328997ac53450b2ac8505ec6606599a294853cc681e055d4fcf385a26ef)))))
(b 215
(b 87
(k 0x37c156f38789cbbc4d86aa4f73f4335228c81aaa61a9a9fa81adc4c9de868cb3bceb8a9fa096a66870322cef2ac519e6cd87acc41c37c9a3cc3cc7232e13ad3ebd)
(k 0xd529264c500d46587b1d525d93289a0f390f16293255a4e38c24cb))
k0)))),
(b 183
(b 158
(b 177
(b 211
(k 0x9728cab2dc44efe889ba7bcfc2ad46df14655b346597632af43dd76318b2739baad0ca194559c439204f73744a1572735c6b4c493b9ca5aed13308b24d4993746539c928b)
(k 0x53e2297d848ecc5130abc76174514f8588ec2cbb32d56475ee89cd438535476c251ce13dd763dd9673da448cf7c9b3e0993dd7793a39ceb5885cfcf7205618e99749))
(b 227
(k 0x12f578598f1b47d3339cf70a1c45e2476167ba3622239bc4bd215960e6719ef1d73c3d1310b2ae9e6e9c21031d3dcab165763adce14655b851d16d9707)
(b 157
(k 0x10d0998e9566e9ee9dc1ce122c7b82cc1ce78e9c246d976943c12f111bcb739e1e5d95a14757334ad2acdf3de0f59)
(k 0xdd2366f9163c8dd39c8b42cbb32eb299147a7ac270a16898a3c9d76b49ee738375c30756596bd))))
(b 160
(b 186
(k 0x2dca38391666a26bd5a48531ce75242ad4983cf45699a45845d1e928e8a313ccd19f92a3ec9a2673a2c28d2ac9ab6b315)
(b 126
(k 0x7aa8eb24296f0f0c7bca27352ec4f932789765ec1c2e92a1465d4755919449206861c4ab5a55944c491966b15)
(b 102
(k 0x4f61eab37450d968fa7eb0a3617938c1d1742d1b9ea6ee10e18ac4ce7)
(k 0xaba1b74f22ae1e9fa268aa366399cbd10a639ea8aa969f9baafa2c7f2ec3867a8aa3a89a2e7598e9a8709de1673976ad13542d176b93d45cc739cf18e88aa16bd46cc73c5c2b7))))
(b 157
(b 174
(b 211
(k 0x2b656e137471a8cd7055cddc6759cf3504f559464f95b430bd2b5c2a1c2c5198e568899cd2b25d56df)
(k 0x8eaba66d0cdf44d2d0a366a7689a1745070a8ccd2b68624857d1656b851d85cf46b99a75892288ea43a261257f4749b44d5735))
(k 0x22e89b84e7374b1b7d353ac55a3e8ba76979ce8e9765b856a54bd335d66b827d9a89a8cad055d0d9a89a56df6ec1c45a3e2b53f41dd66fa5e6594623e8aa2cad28dc30b))
(b 144
k0
(b 159
(k 0x12738c939c70f46d0744d1709fa390a22ea38aa6a9e976e1127215495660e2571550e1e8b85552b26dae8b3150f47616dd)
(k 0x474cd04adbaab3c9ce8a93e5d827ae13bc2ce72ed5a15add39d9a19a4f2ec9389e3599a5da7d7aeb))))))
(b 159
(b 211
(b 177
(k 0x7bc3c55bccef42cdd04d42d87bc5562ade69398e24eab42dba8b0e1518e11c4a323d2a79976ad1eeaf9ba81976938a340e6a79b3470a267b8ca4391e799babd)
(b 117
(k 0x70c0d5d146859bb0f3cd2752438d3b1948f26c8787cd5071039ec44f7)
(k 0x10b21e8f823cce63c3ecb35374126ca2eabb1144d1d0e340cf742d4621e7122ca35991d40d1142d8e2067d475bb3d045aad312b4cd474d22b4faa4866c0d0b15a3fcad4fc8b335564dc3e6af1)))
(b 203
(k 0x79c2cdd3c507634bd071a5871a9ce1296ca2ade25ec4449ca75591ea3a5670c5431e6a85a221171149dba28d1b455c33d)
(b 197
(k 0x26b0b454cd146e141c8da169fa0edd24a89851b4d131cc61205718e97a8a8611e481335252f40e2a31e4e3a390b2cc5b40c6e6b03)
(k 0x11792a228eb74f30e19aa1688a4e26af18ea563fcf740cf33848b8aa4aab23a999475e9feb29e21e31d4ae16e3115709467997713))))
(b 175
(b 219
(b 177
(k 0x149394cd06ed255983a3d350dd83aba9a90e75cbd03058e62a749ca65d9315263a1baff959c2658df41cff3ce6aab)
(k 0xaeb75273c4f326a93a867faba8995d594bb79a1a1e755040a9662aee245d78c6ceb266819665e9e64750329cf34bce185bbc47499386161274beaa96a3a6909955a270d295ba5651d3cd4978a6b07))
(b 203
(k 0xe53cd330eb85a2e8d99a70a5e79bbd2717aba96e6689eb957549dba519e670c1c858df7fa6a19636a6aab799e315)
(b 211
(k 0x439ff0f3acdfae9a5033cd0d12d789be5ec1c156f1334df2f4a334c544b72e6f85a5280ab77c2e7b5d294f38795d374a53c60e938559a4f35762a3d087a2af12f45d34881af48f3ccab52a1a6d)
(b 213
(k 0x857f984bd13d308b2899caa51242ad0a21f31394f344c925d99642cff41ce533485454c492a72bbe7a69)
(k 0x1034b41e90b3d38cff3c51d554f31b44f60e20f0f40cf3969022ac3d1b48f11f3d4762aa521e819c26fa6696a165d60ea59d67990339437e06759e6ab23e2b35)))))
(b 177
(k 0x70cf50b3bc97a7b031359ebdc79a5e75a264754b44c75cd5174ec8ea572f075cad9ab1a5a8d9c24ccf60e2aca70ad69a36a39333d8188f52d133cd4f0ad7597a97a360d2935b9462ae0666cf5ef69)
(k 0x6d4b53d49e166fd2420e1e9333dc08ba1568dcf41cd8f374979ec1d13b4c7503)))))⟩⟩,
⟨⟨(b 117
(b 100
(b 126
(b 81
(k 0xaeb12411741ca528783a268bb2140c4a43a1a882691178281c60e4d94e65a0b472cce390a062d0f78ca563b9c64da06fd)
(k 0x20e43277ba065d08ad45c6871fa8a87bc856d8c99627863bdceb32d0e514c40b6fd87a364149b41d1932e2edf))
(k 0x2bc96a227aa627ea3703038e527313e1641a06a0883a0c6340ceb2e89341c7312985c3c6340c42e1e81a82318b45d3cb84df))
(b 112
(k 0x792bd194c453906888caf3107579262656e2d95146cef464f520d074dc0ceb090916f708b9d96e7bbcd4e75926cd)
(b 97
(k 0x3cc26e1e79a22ef3546d94e3296e4da0e283853f4f3033ac2169b908ba10727a43191145d539e6e1)
(k 0x22c9b0133c86b1034d9c2794c51137c8702ec65ee70a0e7e8d621f316fb354e21703111879ee2e8fa4dbbd5e93))))
(b 105
(b 71
(b 112
(k 0x42cf310f46de6689aaab31ceb22287a5a14669264fd0b6362ec0c5b8b7154672aca0a228b79bbc44e76518a3a8d5140dee698554f59dabe8b1f4a708d86eaa89b4c46ea289a2af7799d6cd)
(b 122
(b 106
(k 0x68c9c673bc1a4d6218889a42d3f5461c8cf1b11937b3421f317e83f55dc0c3e22a0a0adf)
(k 0x46cef1de88b25413f4192f3889467b9fa669be45cf73f4c940cef2ea4c46d15c488b46ca388a824192d4c541779be99))
(k 0x14ee13346f34c8886f9c4697884c99c6985a0a1c9a2ab1921313f6aaa8c2d054099a04147946810e41fb1b48467446162d505561af0b20d032ac5d3bd32b7)))
(b 191
(b 126
(k 0x21d87053cca306f55926c70fd43d11799d682946b3)
(b 106
(k 0x1286a5313c392241d5227e8ce6f86a698d24c9123d10f16aba2920a858520c8728a95e06f168330b61879a1621c3d1b22d6641)
(k 0x46c5983258ef342d1937bbca316e43a16648649266b28d8ee1037c2c993f56e79b5cdf)))
(b 201
(b 126
(k 0x3cc29c5a3ea8c5d0f74a58e59a0a411ee4990e3a9ae168788b55d3f5563dd413d51341d154156629)
(k 0xb33bd290b45d1d4d32049f21cc905d638de6987a42d9241b84859aa5796681b5c29a0a9089a7e8fd0646938a324582de422d0e4520e30e4532120f4140d191050cbf41c71b2de4e77ca482ab))
(k 0x21e20aaccd3cd0740ce117427b892086fc9e53051f4464d2408693e85231d0338446e0a96a5268aac8341))))
(b 97
(b 81
(b 112
(k 0x116427ea530f1e6d731ca32dc6748a5352d7e8b754636a08fd83c0c79a822530b40c79c36a2ef)
(b 114
(k 0xd74b4db3acef236969d6838c70d4c482a5277a629689a3bd3d4a52d20b4c4b4eb41dc298a4f21)
(k 0x10d77b4cdb40c6337ceb484206db419d640c61134f115cee206308ea4990536206ab31ce14854ec31f4cb3242a30b44cab3c53329e1e4b5de485055060eaf)))
(b 191
(b 106
(k 0x2230b3cc79a36fd0eb85c852708d99616d3085b44ef2190b338fd2cc69246366b0c6699661557ec6d2132a8c216eb46c9b40d2d3f586236f34552111b278ee15f0b3392145c3d6641)
(k 0x40caf3bcf3324c72427e83bccb0b40da61a66548429438d7485460654db84d736cef20adc146d78d81958ef342c8b77a42b3))
(b 71
(b 112
(k 0x12f43d1b11183a1e8cc0c873acd122c3ce22b6a1a8aa16ef)
(k 0x9b384f30f3279be939d6818a88871b37d21344ef63aaccb10b83a4e27b21435194b5412428ab02b2a7a86a5b11709fa23711605394b54141e061559390f115b5deb7))
(b 61
(b 221
(k 0x435474137d4d302206ef4ecd7386a283c646061e93ca44be5293a266b9c3150771361a7e8a0a530d3f503208fb2d)
(k 0x156ef16a24eb31c9b49c819aea321c7d11361b7c4193320cd7579864b8ef5b9be1bec31cc4319c3d10f859e6b32dd5641))
(k 0x141384d34b4ef2cc16677209be319a6ab)))))
(k 0x870a31e8ca43acc7530c9f)))),
(b 183
(b 121
(b 102
(k 0x1ef0f07bbd4e22ad5c87c450b6045fa2e5f5715741c68f4d2349b505c307)
(b 110
(k 0xf33acf71d6858976da22668ce7ac3c2a8ba3f8f61a3a6aaa5d24837d1cd53888b99d0b1ece53dcf307)
(b 116
k0
(k 0x4f5ee43b346b1ec9315516a32e14ac0b27d0b5c29b2221ed178399a439eed512737c7b4dc9b669c668839c1cbf53c9b1fc18e9e49906d125dd609b85c3cf513ccd1e51b1fc3b8f24d8fe82c1dc29f))))
(b 91
(k 0xe11d61caeb384c945cf73d526ad3341264e388c264a8c0d124a6ccd75885d4d19027d361630a6cbb709469f1135193687a122b4a31469b709aa13d72974e110b70b8cf14c56e99)
(b 151
(b 158
(k 0x51d1cc913d83a4c8712351d114b60e99)
(k 0xbaa3cf4df8bc1d2f48d1b345134250b10b49a7684a5a09b53d1c9f147228e29383b848b84fb44e150d2b2be16898344ba9f26cc92fd47133196aa2dc5d9ea660eeb))
(b 171
(k 0x19abb41cdb0c65fa2e2e8f629a5d5c53e4b5926052d1347d17532e10c97093232885b85366682ab0b5ba649f5d9aaeb)
(b 81
(k 0x45c05b3b82a261bdef4738d9a066c1e8e948e4e33c5c29f0e14da2693976859d683a4c24eeb8399d5c53f44d414a5c29ea6299)
(k 0x4a61eaf9053e2e97e64b840baf74f92682a52cd09927c937099b3108bb851325cb73dd7e43811536e13ad1144d3265))))))
(b 93
(k 0x194de228e2959aa4da9c1be8e4d91e6890e3d8e4a311132a125ba52519743350f40cf2889d65f837c1c3acde819c2e543c41c7287905819c67916894b9511464ba9f)
(b 83
(b 91
(k 0x126e13d40be7a4d8c2a333471)
(b 121
(k 0x2acf51942484a0e710a3e060e94a829890b849040f39eb34af17884c5c714a5316a9c2464ef46d0943d36a7)
(k 0xe26f28d092bd313245d21c42479538ba93041bbce11e9361819ec1d2d1d7093bcf299)))
(b 213
(b 53
(k 0x889746f578cabf1ca1742165ae5579c242c41dc281b946d4d94666a4c870e182a621c329505313c8ba335ca96a229f2e2c088a2e9e27a84fa26f53fd0b9483d946bf344591943d1b622c5)
(b 91
(k 0xc583dc4150d1b888a9683d61ee13de5249455110935b9c210f94a2ae14da226a8e426d0fac82b31570a6ca39890f889aa61)
(k 0xf756aec2e892668b210840d36708de66a4c72e5085b95367b99a64833653052ed2d4f9e465087a7dea93a367fa06859b6838af34622c5)))
(b 63
(b 223
(b 177
(k 0x17622a4c650bb988ca9927c26e637597e709e6e51ee5b9e6879328d)
(k 0x52e22929a2ef14b4c8888f2993948d5156e6299a4fc6c2deeaa283ca65c23bd1a27d8a66c3c46e8a30287dd55588a5e0bf26503237033d8c846d7ccd4cc51b164b07))
(b 187
(k 0x21e8db144531aa2a2a829d6390eb72a643d61e8b9d679)
(b 167
(k 0x45c450c5879be40cc59e9323962b591c281a268b98a6f9eb41)
(k 0x13299d660e8be055143c2e8c9114993d46509931b96b2c7aa3150cda087a708ca2e81cc1dca184f73450f1e51a1411e60e329c246e0445e7a79b955143d3319))))
(b 171
(k 0x15a391eccd2fc3453ec50724d21c3d0e1334794f9924396e2d0eb998f27190328cca99)
(k 0x45ce25696e66bbc24c99b498a889a31b03458b51388728ca2232a630f062cf72e1334ccf425133acc955551505c0c1c0729fa292e5d8ca4c824d5a71605ca28c7b15)))))))⟩,
⟨(b 175
(b 115
(b 186
(k 0x5257b5d40d2b4a43755da596a55a0671a1661a5f151ba579568f96e858585294b95edd09d4196e47af5f2e94343d820a6c8f2dd7a3995657a66ef)
(b 156
(k 0x8697b1f17a789324b91f2f4f132859c7c8f21af158d4481a1a47a524ad3f50de299a2a95)
(k 0x9bb74f92a69496f0b30c1eead6c8264b19fa5e171514f5e9f24ba5250cb34a456dc6d951d151c25ec4f6ba9693d9fa8e674d93e24d3f4ba865796a61c2e070f)))
(b 111
(b 99
(b 186
(k 0x12eab80a649b20d03545474cd152bc0d69f458fe3990657af47c936d11f24b95e25e972bcacc04e11cec23866edd)
(k 0x1376ea3f010c780a3e869673f42d032f4314a52bc316e24ca5e029a92b331ba5e9f259a727ba2a8585998f5d4e5158195f0f13f6390e5e92ea188fd2cbd456024abbc26c95779f2d1))
(b 91
(k 0x1d297254d913f9aa165ec553940c47d43868bd4cd152ae6aef0977ca166cc3c4c9ba52a6e1d2dd648d981a1a0b57ca7cad26ce323d7b27)
(b 75
(b 203
(k 0x43c3bda287a1d3302eb24bd455f26893286c9c5aa1f0b36418a64a3cb52acea0ba8f364b508b5aaf51f52842ad4a1224636c29bc55020dd4c51e77a3ea7d2d6727e87b8d3301)
(k 0x1de99559c689cd4f10ab78a030d36416add4f9567892a6485594c89194c9408954058a16a479a3011754b59))
(b 67
(k 0x17b350f177c34af40d0f142869922ac653748f4b95e16ea12bc55992479ae9740838e4ea795e5ec04ef4c88788fcfd2e3f96f013442ae02ef0dd2f483264ab809dea8c9d4b49)
(k 0x10e90c34af4dd0127d7d365033242ae06869166495e99)))))
(b 165
(k 0x40c294ef2f4d72ea2a4acd73bd2794a064ea8539036a9652429329c823e4155966994ecc4294da21ac72650349d3ac5)
(k 0x4bc3c40e1ea184a4b3acd45032f4a12353977a1ce921e909a2b4a66a8a7274a2a9518a8a9565b9d299c2c1754a6e95694a2a2ae0727))))
(b 119
(b 187
(b 165
(b 103
(k 0xfa9d204971b47792e81a4e31cd1709445b90222c6d3b932a112b4b9f6599169381dd2e9d2dd3231c6d1f49d49dc21865d205a279)
(k 0x1e5c2c73ec771ec8b27cb31f4275565e9de1a94235cabada7a25825c9a598fa79284ee1c6b7275c299))
(b 162
(b 106
(k 0x14a3da34f14ac49ec28a952929e29911a77bdc1165494c991e6a222b4f57d038596129499214e340e4f1d046cc62a818d2528a58e8f2cb)
(k 0x14a8b2867792a93a0c93a268ea6a85a3440e1649d0b2cd03264eea1))
(k 0x50bfc3fd5670a3a97a267b844d32ff9395785a57151e42ccc747e068a9ee8ba2614b4aa4e7750d1315644d2a3c93b2b86bbc03cd44eeef86a9e958b331e069e903859970f)))
(b 103
(k 0x3ec43d8a3e8c53ecba8ed447d822d8afb4751a80cf480a82bd08d8592af1)
(k 0x4742adf70b25539404566a2a4a723aa3a78c344050b62a2a1f5e2972f4085c752b559edf668885c552e569ee8789f3c57a8d)))
k0)),
(b 142
(b 168
(b 176
(k 0x32d394b491504952252b1f519093d052b7e9228c832af54a1859ca6c8951d4d53d193ed9426e8eaca7e8ca569d94b15)
(b 120
(k 0x1332708a9f4f64797a4e89227e7b385474cc64710bd4e8e20e67120d3223ca53e94f2b)
(b 190
(k 0xb0c8c23d36a2a9a55a3a5fa9e658b5a3caba4c7c1cd36558a49223ee3c99296ca8ea2b2b)
(k 0x14951d4b59c4e646a0a2e93a8f1f3aca39c27fa3a4ca72b09714754545452d653995899295652f4918ca74a5a564ad4949c912951bb29678aa3aab))))
(b 163
(b 97
(k 0x52c9749c730eec32172f065458e661a3e4ba4f13)
(b 77
(k 0x226df46c45d5a55a264ea67393352f024b8f44d968ea493e3e91359d2c15ae76aa2655a064e53b27)
(k 0x11713a5a4e89149308e6479869c9f411392d1d129ca921aaad26c974e4fa492569393a4b8935113abd)))
(b 154
(k 0x14a4bc9cad3fd132aa9999a4b95b1708b9392e559863ea5f3f06ac8d5a999862949f174712f4732bc972652f2ae4f49)
(k 0x49264fb1342d714dca546ce711f47a2e97a374904dcbcca55853cbcab2b69614795b7ce627e65274ab4bbfd1514a559be9391f4adaa4ba360f699384a72958703))))
(b 152
(b 134
(k 0x12b0d51f7e82968eeb9397e5bd94225fa9392224475a4e8926cb712693510ad7ea9675a2e26efd5251f4ad1b1237ea2e819f672125b2ac2a8a9afd3ac912ca7588b4faaa8095e48d264e7127f15)
(k 0x47e0e9b52d270249f692a5bad17132759162473740c7ed1ceb4759a51d173ad0740ca55fa746684eb34b72325f9fe5ba569b81883a4c4bafcb73348b04fd252681c9dd6c3))
(b 117
(b 146
(k 0x20e76a06954643b53610b37a072d4c823d32a89953a6911b4cd0b76a3e979874928e11981a2e91c1ccd47ceba29034bd0b44cc323d2396a4450dd62568f83a26a5)
(b 154
(k 0xa4bb52f47d1744c4b48211e69294c33292a99127a3a2e8f883c4ced30d36bf08fd2d1e4a8a58988d245dacb)
(k 0x1474e95e295275657e5bc1c2949d23d7e498a3a74932dc9566a1657852cbc4b62697afd4924caf12da3a2aed8b829d364e994a3b0c912dc12307a3bb606ef)))
(b 112
(k 0x51d3347d491f5decd42cd50d58fa2a4c8fb0344cff1494588fd25076596eb2a728a87691e555253226d1323d1f354faeb)
(b 97
(b 182
(k 0x5bbbceb0a4bfd6e4b99a70a0683994df0e14d96e75aa66fa3c3bd7e75c4c1febf24cfd334ca9d)
(k 0x25e0933ecbdde61b34ed2bd2712d37e5e4dcdf61c0d130ca4e986768b89f64a5289b29626eb057cb4b74bdde25e9b40c4b6b30752dc223ac33b44991f4944dd70b))
(k 0x2922971f4ad3783aa2e1045c9e92bfbac0e749a5845bae4e5bb5451d1747e0e25e55926cd2dc37c5ca577a4e5fd3944d614948b759ab15))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x22000b00000000000000000000000000000000, 0x40000000000000000000000000000000408c8008880282800000000000000000000000) ∧
ClosedState 279 (0x800022000300080000000000000000000000000000, 0x40000000000000000000000010090000418c8008000000000000000000000000000000)) ∧
(ClosedState 279 (0x80022000300800000000000000000000000000000, 0x40000000000000000000000000000008408c8008080008000000000000000000000000) ∧
ClosedState 279 (0x8800022000300080000000000000000000000000000, 0x40000000000000000000000000000000408c8008000000000000000000000000000000))) ∧
((ClosedState 279 (0x80000000022000300800000000000000000000000000000, 0x40000000000000000000000000000808408c8808080008000000000000000000000000) ∧
ClosedState 279 (0x22000b00000200000000000000000000000000, 0x40000000000000000000000000000000408c8008880082808000000000000000000000)) ∧
(ClosedState 279 (0x80022000300080000000000000000000000000000, 0x40000000000000000000000000088080c08c8008000000000000000000000000000000) ∧
ClosedState 279 (0xa2000300080000000000000000000000000000, 0x40000000000000000000000002088080408c8008000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x22000b00000000800000000000000000000000, 0x40000000000000000000000000000000408c8008880080000000000000000000000000) ∧
ClosedState 279 (0x8002022000300000080000000000000000000000000, 0x40000000000000000000000000008000408c8808a80000000000000000000000000000)) ∧
(ClosedState 279 (0xa2000300000000080000000000000000000000, 0x40000000000000000000000000000080408c8808880088800000000000000000000000) ∧
ClosedState 279 (0x1800022000300080000000000000000000000000000, 0x40000000000000000000000010080000418c8008000000000000000000000000000000))) ∧
((ClosedState 279 (0x800023000300080000000000000000000000000000, 0x40000000000000000000000000080000408c8008000000000000000000000000000000) ∧
ClosedState 279 (0xa2000300010008000000000000000000000000, 0x40000000000000000000000000008000408c8808880080000000000000000000000000)) ∧
(ClosedState 279 (0x80420100300000000000000000000000000000000, 0x40000000000000000000000000000008428c8008000000000000000000000000000000) ∧
(ClosedState 279 (0x800022000300010008000000000000000000000000, 0x40000000000000000000000000000000408c8808880080000000000000000000000000) ∧
ClosedState 279 (0xa2000b00000002000000000000000000000000, 0x40000000000000000000000080000000408c8008880080800000000000000000000000)))))) :=
⟨⟨⟨⟨(b 99
(b 112
(b 151
(b 183
(b 158
(k 0x1f4f717ece8fa2250a7b837a2485154651e47115e7d2fe7a2ce7b4dc2b4ef478ac1c8b)
(k 0x28e80a6ecd3751b0f68f9794f5674ed1547c6b073428899ea3695a2a56d1dba7bc1ced42c688dd1c4e74dd2b092448e2a39033d3de0e94916eb))
(b 83
(k 0x23f250714da6e669d694a3642c051d0711143ccf6a39448baca6f15)
(b 193
(k 0x9cbcc1ce0689bbd29236169d70134446d1f51dee6e87b8b45181c542f28921492408e208a8908479214651c67a0f316a6e891c62b07)
(k 0x345019f9ee81aba8d9e623ef740e2a8e896d944465a8ca3aaecf451dba9bc560e55))))
(b 175
(b 158
(k 0x38abb0f0ab9e8e3393744e50f9e8e25fc1c87809f5f87a24711ec6522d1b5597e439bb15)
(b 154
(k 0x19a699cc042a27394bbcaf895ca602a19bb0f156b2a7a38977070ef438e2328bf24d76d1)
(k 0x8b80bbc26aab7f9df0f21c87aa28a90e2af074ed2347cff4dd1b44e02dd0ab9a8aa9e90e1130faea1a10d56cd651b750b838ab3745521e2b03)))
(b 183
(b 158
(b 177
(k 0x6522c711642d066a248b7b9ba438565ef0f4755645)
(k 0x13c112f727cf43d1c551216a8a7645a02999cc7b88a558cd3753b224652ac2ad12ab9167aacc1c86a1e8583240837bdd1a19a7322c2ae6a9d8f266c3c8a85))
(b 154
(k 0x13d9aaf60e7512153d859c695c3d014cc11aab51e16aeb4410a796e94f8597608add4750142e7b07)
(k 0x13794b3447d16dd42d09053c054328d196ec1cd108d9ad192fc7924c8b2be1e22c46e1e839ac1ace6839e5ba4397608cdce2b2f4047915d35c3c21e8b278f31f10f114f28aab294aa25dd1d9af7)))
(b 87
(b 187
(k 0x1d70d3fc8fc051944d0b0a7bae028595e66855bdcaf3ac8d3bccd204d63fd470f)
(k 0xd31554443cd211a7726e1a92dc443cd2a8bb44d5e680a06a887ba37033cd011ee2accd358f30728cd122c459366e834a35560d25922481359463cc3ee319))
(k 0x64426e22c916511dc1dee243d014248b4751927884bada21e6770662a69)))))
(b 118
(b 132
(k 0x519c5291768788f9d63c9d6128ed4515464f7075aedee849ce9490e51c8417729779da7190e849ba8794622e534adff110e2899fe8886f5e4c551d2d5942ca2d4b4e29ec451d06f6ea6ea3c560ee5)
(b 102
(k 0x389d479c44ed395291ce8f9fe3f847dce717293613edd3ccff88c04222ab799ca8190140c9f38cff28c541cf03375114f8f63290f39ceb07)
(b 142
(k 0x1214250f3ace519a3a936878fe2a88927c9b1fc5588c04578fe7991e4f8e23a829937012248abcd2b49e2222690cd53b51d2d474388d257c45190ab168f62793f15315cb07)
(k 0x7b9943cd771141c45e0e7ba4e70b941d70943cea8aa0e1ee4f2ed0727c87909031171d8f69791f0730ccd22ceb27cf73fdcae7))))
(b 116
(k 0x22cf742c454e28e91a83a2e72a064db9caf2ac1268ec55e6818ea8399aa309ea0e423a841c4521424ff42d5643823a313ac24f755d2b4995ed1)
(b 121
(b 106
(k 0x112759370b090c2ce583a1e95813ce70f2b42373d27c1d36dd0eb909ee1122490ae543ca3839be849fed1)
(k 0x4447b85b843f83aa0e22909261252946887c051b1dc751e5361074d8db3d545291948b3fc8d3dc3553b746883b9d5213949327dc240c7b235072054ea33ac85))
(k 0x1031ca429d6479a25193e12175bcc9b40c798719c481195072161e1e6e34592911dc2a31ec42cf7389c25744f21d21395d6d155b0cd7234dd)))))
(b 101
(b 87
(b 183
(b 112
(k 0x21ee315639a0e68ac2959ce9f88c9159a3b95ef7106809ee8799aeb28c216775b98e8d956518fa66822adca3335cef3)
(k 0x18a79986af3848d3ac47dee1077ba35013ac6f64adc314eb689e67ea528a9193ccdf4049b3ad8e3dc9b0c58dc1ceb23616ab))
(b 85
(k 0x57a3b294941bd668ea0f1930c4a662a8aca8ea827384db94e74645396666a1c39d198f93666966a30dcd41517bc7cb3808a72ce361baf7838b34d52933459a324dd461efd)
(b 225
(k 0x1bf4139418e395596e2ea448d1549ac041670fb88206c71caad2280c64079598e4df11441c8a81c6501546e221e22dc4753ac8d988bb0d)
(b 239
(k 0x2cc5d504e51ec752343ad671315146cb73356662a3c09f1563936879d69498ae3232c31070e4770662a2293672a520e44529e024548d37ce51d529488a0aa24da1ca0b1aa8c661aab)
(k 0xe5370d3f5612cce738d1d1667e8aab28c77198662ac248a6b1908eaacfd9a92261b94599c6629ca8e90d3a8ba10b71aaca72cdfb51)))))
(b 183
(b 67
(b 112
(k 0x334a343cf7344c73ac38e6e8098e8590f799a2344774ace7759cc404eb5fa0e87847afd3b46de66884195479055b18f28f3340ef152aa56689cdeeb7)
(b 118
(k 0x3cc1ee83954713348b479c7153f4eb4a41d697809eec720238a22879c683b44404f76687b4650f3ccb5aeaaea76156b2aaaf30151e3e8b8baa130143dd62763c8c77945d093360ee7)
(k 0x1eec73cceb23d15344e711f7b82ac2ceb345013f439e3695a2a232551c5a237bdd261c3013ac3adcef764a0eb7)))
(b 63
(b 177
(k 0x3960ebf051c44cd5f95a4688eadd66f337ce30e35f92656879add664395ef7)
(k 0x68c04f331cfd3dc23f015f96e40a8ae7047e02bf73a1e0d18cafcaf2dce57b9c247ce707340accc5225e75123e75a167b9a27291f3acaf15ae128e0329))
(k 0x17ee52ccf30b33998640b9d2b1667390e6f9462cdca8d079599467281cd66e73860215b0b46ca410731b94f35f95a5983956e6399af7033aac73185664798e45bccdf46c5551)))
(b 151
(b 177
(k 0xe2068260d92f0f763aad031ee83b0d1336cd440d7e5b91a2691141caf2dc5fb0c8d2ea4422d7e569667d0dd2b4af8998e5b888a0eaeafcad2cd1e55)
(b 187
(k 0x23e75a2eef3f447c75a884445abf2cc812a9569cc0513)
(b 207
(k 0x11b2cd1d1e66f90b77c440ab0b8881565ebf2de3e5995701)
(b 77
(k 0x5541babf8395a51a668f96663ce4553f56908f4e6aaa6a6225ebf2b4b346d0b30e92739fa0fabf31c6d4cce72ce6b01)
(k 0x4c8ca929291a59954751f5011565b97e6d11e6e98e59ce4858c746e226fa3ab49fa1675d475692eb1930d414d4e73f60e0d11b693112ce025d)))))
(b 175
(b 67
(b 63
(k 0x30c809de83aba4055d5449122dba11f014251968879a3c73344dd8aafc80a32298c251acc2ce1663992798ef2cceb2fcc947946b7)
(k 0x599ba7338cc32ba0a85a61871afcb330eea408f46390749cc74ccd1465654557e6d11e61873344c323cdd3357e1cd67511274057e5b992598aab75fb09))
(b 63
(k 0x3757f01122868bf2cc7330d3106ed957e59d2602719c55d21229661afd5d2b4a38096f290bf4784a71c545195e5996e1e6bf2ccef21d1e1a2bf42cc7618a32cdc60e6bf13cf31e6b747480b450351)
(b 79
(k 0x28c28c355f9575131c344bf38602849de51ca415ac75597e21b01244df68883a725326cfd3454671)
(k 0x1191142ccb73889437d51435012dd5d42c2ae32dd1dcd11a8df13cf35440b5565f894e21013cd8eab2dcbf23e2a6d))))
(b 79
(b 207
(k 0x4db141cf1f809de8ea1a21ea349dc6bf080b9d274357e799c263b0c61a569d9366f87eb1d9aab)
(k 0x50435474186d128ce72e9be8595709435014e41be98ce581868a4a6b313f602186d139cad2bce31fa48aae12710dd7e82aac2bf334ad2ae028da723ace724e7fa8d0b4061329))
(b 191
(b 63
(k 0x4652b2ea2eabf80a8ab29c421039e3e8b2cc639670f375fa68d44059b7702a8c3dfa1c6fd49cb7346121670d778b32fcaeb0cc51a28180ca417f0140eb24685a1cf592351e3ccbf28dc715)
(k 0x4242acda7e8ee959ce7123480ca42ce1a0daab30cdf3366b15))
k0))))))
(b 87
(b 106
(b 144
(k 0x85c3d1718d1996bf4dd404f327290a7a85c1d03)
(b 180
(k 0x86b851f3cd031a4519063bc1c2261e1468979a8263a06728d6b321c868d2949ca2a30f1a4877e9c4879e285827b8602439ca81a0e9b)
(k 0x3dc42d3612f90b950d759fa51a7e93c04c307593e029c859a2e3251a5a22d013fd2d948969164204f33acc51c7d3b15185cb5fb0f0e534a5a39467909fb07)))
(b 110
(k 0x25c9b43c4da1e7898e799be45946730d277a020d31d155298790f3dd0190885c3dfa8104dc3d264b946c3)
(k 0x7ba2c7340c4adca77a3668a1a8598e459713c4e73ad033bce342d21879fa9b3cc7f9e622e1e859ce83a06a3)))
(b 91
(b 183
(k 0x3f4e13dcdd10f7b9e6839a2b307bc3d8e51a0e039cf61e796e8639ba710638398f3d79ab4bb)
(k 0x550e65392e519a2939be1dae143cb339cd13748f569773141c650a7279be40cb341cdf3f5467992e5d93e06a3891f3d44cef37cd131c3c5e68198e68bb55b11))
(b 63
(k 0x40cfe3450146d0f41d3679acc43d363d96615dba63ab48781fedd87accc21e8e683839c45077092143cf130c40dc67321e90a2327223075f9293f509484ed3c4e141da2a3)
(b 71
(b 102
(k 0x4c21f5152622808b55d1740c70737ce343d0b3b67a08b9eaacb32fde7213c421e61a8a42fd)
(k 0x21e731d68b46c67344fd4846ea06202dd063809ee81a5a219eaca405212e9fa10fa893c7978a9cbb1e21bf514b52139a3612187acd113f47137d16ab))
(k 0x7115663813cfd22aace2108cf1123c9f1f45d11f779d68395a389fa3e84857ea31466f916639de8da9cba94b94a484589e71569762b48f1eca30b8c3e2284a92711b5563e8ba75))))))),
(b 174
(b 121
(b 193
(b 87
(k 0x156b33846b9ce95b343850385a567386b7f92a4fa6c40d2a43926479665793e71)
(k 0xc29b36cc11ba4b826334e73548b386725e9f40413999ccd6e97a156dd2f4db24847a2c3d38a54144ca3a92a6096608f4ab34ab22c25c736ea6cd29d))
(b 173
(k 0x27531097a4f6d554ca38832c9d0a568ea0d3595f53b392543ad5926ce191a061d68f3752b26cd59d9e351)
(b 163
(k 0x21662a1c0c51677194a5274e4ff)
(b 103
(k 0x2ca98d455521430a025493a08781aa53b49c85a8cf413b0b4b9ea54a4e42a3345)
(b 83
(k 0x9e9cf02ac897a297aaa952252ea217974067a4a571a293e8549c9da4e5689b4f5758c8b323c87cb97b39)
(k 0xe654d44bd2b48b184750f4f527a4ea5297a569ca02555514bd59384478e6256eb4a50b454a95104e99c73a2a6247916953d4a94642b3199d9d698c06e269))))))
(b 126
(b 95
(b 71
(k 0x2466f51d59020cbe568ba8e6d91f7109981a475d34c1c66247a5e4ec341ce694ea965e9b735)
(k 0x26b5115676a142570351d3b4bea2899da559030648f2ac37832ed42cc49d0b2489034a447c34d3ac847ab44adbaab988559dc8f39cbd2166a3d))
(b 88
(b 71
(k 0x40c56d0a47a969d9c29b2dc752cc4bdce9d91e6d9fa99103349fa9a9b66b92f3ace1479969d)
(k 0x264751aa47a141b5324796630a6a3a8bed45174ecfd2cc576a27eae3031cf354282765ea8e5d294ec9dbf47393b35a28a49ea76819b673a529a875a06a92acb34d66213ac11c49936c914d6b23d))
(b 165
(k 0x1312cd291f55d2bb3b45c15b47cf6ba899ab23047c8e1a1325d9d93e276193ed64b99366a9ce9593b35)
(b 179
(k 0x3f6ca1134fa15591b4912766a5113a4888f214912766a8bd143e9fa4e847a747d9a8ba549a665)
(b 186
(b 67
(k 0x27422d52489264e5294ea6a13add4f89ce24aeca5514d51f6d12947a6a4e92276d14459324993e4192221aeb24535478fb59)
(k 0x5751eeb35c6f4bcdb4ecfd4ac4e9b656856b54979d9570312b73a06569b735))
(k 0x10373ab4dd08f6e96655d2c35dce6ecac8193a479b66b9c33b))))))
(b 146
(b 172
(b 193
(k 0x9ed448b2b48f35454d4bbf88523eae5e9455465e9b)
(k 0x5d559545190a9698fa5295a4ecf426d7a5693a52a868bd143b51e9495aa283b51f3151536207316a93a1f439a645d2943d0999894a672f440e6291aa25ea5285065aca767b5d))
(b 196
(k 0x2b35d4341870d052cc4ce45996a28710a39a52869164e95a6aa54988de13f3d1747113e9bacc040cb3da9a8b19156619aa439225b9365e93e19cdd5689b2ac9f254db2b51f35)
(k 0x60a1e7a69a966f3ac9b4653525e919ae8b843c8c95405d68f26a9197a9f13675ab423e624390d256c2253134d819e86879ea321234dc0c8f2566adb)))
(b 136
(b 140
(k 0x1ad3a9709d9eabcad0e6b7)
(b 112
(k 0xd5419ba6b2442657ab70d6ab23c2966b2de6a95a76579560cab739e168b)
(k 0x4d53a06b39aacbf2bcb79d93e959ce8195a7113a15a73274a76e90a4b9068196e08b275ff352948f55b04d507fa550b10d5606542bfcd539d168c84ab755ad3)))
(b 106
(b 142
(k 0x651adff3550c95c6426c9513e6a8ca7e8089dc05171342c27d0b4ad3a47ac6071b3c2c954586a8ef0b56c9c0d69b339160774baa48b1d47109b9aa16161cc8532c2af0333a56710e46922d2b31)
(k 0x13759c2d5344d572dc59ab42b51e59850ccf0315152a3d01027c0e86b3958a8aba93c0c57606214a5245673185bacff))
(b 166
(b 96
(k 0x274d7272bcd32a4e72fc631831bd7a33a76ad837af5ce0cb3d44dba9b304b712f6d9ce13aaea63434e44a936358e7519595a4ad3130d3f27616eb)
(k 0x1664da7e4330c9d9d66daf40e69b4aa6a8c9fe0854aa6cb7294a9329866a99c93952759364a98238a742792a899da6193aad))
(k 0x202ff4ecdb4db7426e4e9ea56eb)))))))
(b 165
(b 126
(b 160
(k 0x17b9ed750d75917232c69ec5ce14642e7595753a6ac7c264b324c95b9a2a2adae256995bcbc45d326ec4c2767a6ba5632b128c96e979568989d13a9e8ee9939ebb27)
(b 152
(k 0x4365e75a829a8ae89637a74c54d67695c9c2655a9792e5482b3373bd752f4351e115acc3493cd53907734d753b23)
(k 0x26d2f45d3f27d19099cf4d5479764d93e26a8f464d52b626e14ac4f6d68a847d667659976a192f45d2795895b9531564564da4eaa30d04ca7ca96a8ca2a53d1a559478694ed7646eb)))
(b 146
(b 182
(k 0x5765298a6a356668b1394d4ca4d9aab74653f05d3dd1e4fa6ac3)
(k 0x14ac32b53f062ce5199da97274c53550d33152a592e6095618a9d569aa4dc5c55dba8b8732de5e6a92f354a925c354e2ad175a4a764f0b0c355d3b2b4714d67a6a84bd17274fcc155d0b4ed3713))
(b 154
(b 151
(k 0x8a92e8fcacb713d9993a5bc5cc32ae99a7e619894c54a15ac32753f26ebb230ad9c8d22149956539ae8ad5297a27e7da493b27)
(k 0xe2b35bcacc30f649c9c91a760ca9d60531524ad93966bb1179ea7e434c3526720c2a56053921a859888ba1b394c41a53b495064ec5))
(b 142
(k 0x9daace545c9d0411bc6d48ca54dc4c216a962a26c335c35dce9fa1655a6e8bab4274e53152345d1f3fa168982b48f858fac544d5327)
(k 0x1512ad172fc9d2bc17e55a2cbd2764e56986f739c26a3fb5d2f93a467ba26d5)))))
(b 159
(b 126
(b 160
(k 0x44c5d3e90e629a6ae8d2368ea38a7c42a4e8caa46a95662a54bb)
(k 0x49d194f95a5da871737427e320829f428d2388ea55926548d527ced24c972a5132ad0e26b3d12513574410aecc676d52b4ed4a97703))
(b 146
(k 0x30d368ea7f03153274c52948d3315a93842a5e7e6aabb1308f54a761ab3b3055b172329996e9fa4f1f)
(b 166
(k 0x9233a6cdd0ff4d8fe6aa7e5ec9d331566aa5685a7e5e9dab706741a66aba4eb18875e8fa5db0c4f66685a7e8ca265d9862ec6b25556ad)
(k 0x2ac09549e3eb7559766a98656bdcc536c7f862aae16aba468f9ae42c731fc83314d530c9793a2edd))))
(b 126
(b 166
(b 99
(k 0x97dcd17244b9a2f714e5590a1dceb30d4641823735d43348a26589ddccd732d5b2ece335135cd81dcca729766924435c09535d)
(b 87
(k 0x1ca9f04fcd5191ac8749d336a8cb5b14355a4e8cb6c2aece619ca39427cc735575aa1ca4ad75714667a2a49b2accb3b)
(b 95
(k 0x1b697a761ea267313b388973da2633aace715d3f8ee2f89e3390e4996e5593e9997656932d5)
(k 0x870651ccd21952786a64d34d42b4d65d83daec9b6185d1ac8703272abb3b2b457532bb6aa443966acb90e5493209832cd53d5648745e727d))))
(b 154
(b 186
(k 0x14707da3cad5948cacc349d0ba4e8fb49053b582657781174b0a929da3834e0487174e591811e5dbfa76b35d)
(k 0x3dd2f15995a2e97a8a34cf74bea295246aca968982b35d95a46899a67a9784ec8c7161aec7d0acd75614f6460c1aea742d1514e4b2ac9ba42a44992727d4be56e5))
(b 160
(b 186
(k 0x9524407b56a447a4ca7a3295227cfa8ce0432952574ed48d4427e6aa0ac2a283baacaf44d3daea3285147566929a9814d545247495f54b0ca25a8a28d66ba9d)
(b 178
(k 0x9ea5545194bb1264a8ce3d9323e922e5)
(k 0x159464aca3a9aa473f2dc4aa325b89dd44e54d5aa899871f21a9aace3d8fb2f099274851ae3213b2b5da5e565130ab32cad4152d3d48d194bd2a2ba9a8fad54bdcb47)))
(k 0x3953b5712baba6a8ecbcd518172cdc2b29d6b986a088f3746f9d92621c4bafeaba865fd61566ba9d9193597c9d13))))
(b 166
(b 108
(k 0x9d28d5c4cdaa4ba86b3a261276d9ed566b30c1aaeb4c93abb13a4da26619ce13238d5d336a956e5156389aa7397a4ca2695)
(b 120
(k 0x1b62ea7f1909faacf65ea1c4f8ae9369f9fc719d9823eb94245365593abb)
(k 0x26cbd034e06ba9d4bc4f52f2f6a20bb73a6c733751313b6eaae7e3ac55cdd4d8bb759356dcfc2e70d576b3274ea5c6a872a7a97d44672ae7673a669f9feb7)))
(b 154
(b 151
(b 103
(k 0x33b0cbd22cad2749da469e8ca97a57510653087a489165e847af48b4fcad3693b59)
(k 0x13a5daea665ba7e569272b49923d2f919a42b526618722e9663196e55897c8d2e4ea449f92e618ce99847b023696d5a7d))
(b 116
(k 0x9d071499aaa5ab5130266bad591a6e97b0c2b51e1165d48849ab46d1945d4c82ed750d24c176ba419268f2453a38c9cb3)
(k 0x91a9641c755f4ccc32b51308b438a4a94ab44ced4bd232a24e8ba3695a5ed652f27)))
(b 142
(k 0x565573f4bbfd1930cd709d39c976b9868ba7e4195656a27270a8d5e4e4d861cee2659a3ee5)
(k 0xed2dc1764b95f3349cb78b84595b27123569165b966e56a986e736cab47d13072d1daa23e6baad3b08f8fb956e05dd75494e97a7f2a4c32acaf0aba89cab72b64ef7))))))))⟩,
⟨(b 174
(b 106
(b 87
(b 188
(k 0x11f42c26365859e2e333444cf249d3543aaa949e2dd13185a0aba9ba44de2df)
(b 206
(k 0x9cdb546808f26bc7cdf0f751809e7118c77298f22ca8d017198f29096a8dc645a36a18a3bfd1b1c72156d3b6fbc48da96909c680a527b82ff8171cc5bf0b)
(b 215
(k 0xc37fb7c898f2a194626b27484298cb316fb74e314390830dbe4dc4e6af124e98a7690a5e6b9eea5a2729)
(b 98
(k 0x10321c629bb0b49d0109cc0e0a9b9c620a614a62644d3b5cd1b4a4c72030b38e62df)
(k 0x9bb74ff28d0142d5556d4315b86a8eaa92f4866edf1ba3ca06719754144f3c50b38dbe082f322ccd3152721679147baa16aea429c9e2df0e68f9ba8196637de249a1ccb73)))))
(b 97
(b 195
(k 0x226a1a0a949e4650ee6e8ca7ba06a313bc0a52df3cd01)
(b 183
(k 0xaca56a7a532d5848fa8665ac2988f337e275d04ac0a5208d78d862698d34195464599a30f5953dbf55)
(k 0x4c6aa958f32d4052944d110acea5015565a2ba80e5e62b08f438eba94a0286a9a6fa162b6df42ce31c61ea16cb26c8f87a78d3e5b81)))
(b 157
(k 0xe6f337c2521c693d41174521cc23484ae27214b4df32a942ea90cd5114b4ca12b58627213d68a9499e8114f9686fc4c253ce427aa52b683fd1671aea250f51b2b4cd37c9b137213d66a8d)
(b 167
(k 0x22c812799a04f40cd5452943d3c946dd0c7616be09e8123ca54d88f56656df)
(b 187
(k 0x2ccdd1e44bd2e7b91e38d667a9274c4f54adba8128c49e8e49946196a39a9660f27323cabac2a337dc68d)
(b 77
(k 0x47b7cad0a39aa868d8ee9393e8091e9598f1f302a7a221c7815ccf5989969592b6065a50e430b09593c6554a6a519260caa91cd2b409963c9271e4531dd0b1952b37d1add)
(k 0x8d28c6051a988f280c2c234491d5464086159a722a53937d8e60539226249468d21dbb65)))))))
(b 148
(b 114
(k 0x3cc0666b319b291e6f105ecc52b81a9f0b)
(k 0x1e6b337cbd49c25849d0a9f25c935e9e235b350b0cd9491316c770534f8d6818974fa3804e2089f4f25b3427d9a7742c6593a8c202bd8599a949524b8ce7897e5984a532cd47cc52350342d469b))
(b 176
(b 98
(k 0x1669ac6c731bd2b4bc8727c5e9465f8ce4781ce8e9ba7c4f10e4fc6c8f4adbadf49d01)
(k 0x90d1de6f128c51a6e939be539394d53b4852745b74166f179a3e4999a5e8db27cf74a5474f093a728b4dcdf6ecac5294e7999a569665f88b0a1a4e5b22dba7ba3546cb))
(b 120
(k 0x24c1ba8b328ee3999ea120cad29ca32dc9b27c970df91a6a93927264df4ac9f6ea027b9e6cd1426694642c9f4d852a1d8e8096f03)
(b 183
(b 126
(k 0xa347cd72f55b21d293c4f7043cede2f34ac4ad4e4fa0adf)
(k 0x11f37cf3032a65e68f83ba6f792652742d1f4adba4ae52cf36c06fa7bcde294a564d97e82b1410b79266165f91e5ea5282895a7d432cca72b5bad7))
(b 190
(k 0x37c22ca32153549dba5ba0294b3d3925c1293790e5190adf63b15031316e97a999e2948dd959964da0acd)
(k 0x809e2d73cd0b49cad3341428b9aa4e6695add26c28b274d49b28dba5b9b67984ad9add21cf350cdb3dc6332c4b5ba67942a286ecc59a550dd98a4e88bd46fa4e0badd6b98b39aca3d03)))))))
(b 144
(b 142
(b 106
(b 188
(k 0xb4c6c3d2153948422cde4784396e361fa5f132b6a3a0aa19e307)
(k 0x1394bc9dc9d454154b4952113b92a8e93a0b0712d4ca4293a0b0b4a49da4227c8b13e9e147399329f4da4f13027a069e4b5110a7ce6eb03294f14853222681a6d274860b1b))
(b 176
(k 0x8b429533341d452fc389333949c273173293e2d89d933394844127d1693d3c22d4e5fcac9a84fd1cbd28ca590a561424fd1d2b8d9520469bd3ebd23c65204a9286729b)
(b 183
(k 0x28f0745d0b4ad2909b29e2e95b3527)
(k 0x3353f1742d1b49cad12b49e2e85a6e799ce8da3c3348f54853d1685995465fa5641d0b4accd4e54e41d274e4bf1cd432f40c1432752a06539064fa727999ac3))))
(b 166
(b 106
(k 0xe642cb51b0858dbc56f58d4549ca32fd3909cc348593a2ea2821663755163651a2705)
(k 0xbf4bce71ece330c226bd4c94e5f9ce237554dd1356d594d54582a0e78a6c44d0b4953283a3671861e048510b2d41e8e4ce0a26689a649f234654bce339e72a3))
(b 158
(k 0x8b98a37a8e5f956c72ec484bf66851a34a92fd8a14753e272145c5355854a2c9746d76f108b43a721bd7ee7)
(b 126
(b 178
(k 0x2ac9928d134cc5591e5489f2eca951ca455a62898854c642f10a34ae2646d5705)
(k 0xab1564860a5e9cf0704caed3e28d7e11e9b55a571314628ce741d329594e55cbc2269f2fd3b21e0a99a52639cf27))
(k 0x82a9eab46c6328c45ce5405214ca3650a5693a721171728473214a528d8a1578594ca92427328d6f49d3955cbc7f9293c531485054ece52644cc9b518caa7a57138b82ae427f98e39c152944e4ebf)))))
(b 180
(b 142
(b 176
(b 98
(k 0x8b27abee51fc8533413d6681a0a6594a69a8ca9)
(k 0x9c8827b8faa313949cca799427293e8b06b9a956294a1085a6aae4f2b0b3458a5264791279ca4a94a428d5184e5ca8b0651c51a4187aa31034c9e556cb))
(b 106
(b 125
(k 0x32a2c9e1ea079730d2711a97a966194a45da4555323c90e94ce521)
(k 0x1395548710349eea459fe49d8597a429b9dc4ca6c0ef554e54b4849f519ee568b6438a0bcd0b49c42d02529e34b4851694d3c264f24d50e97a5215f51d174b72a432b))
(b 120
(k 0x1425e907272b4a928ce732c0a3b5aea939390ecd1324f9694ad050f5073d54ae5)
(k 0x395665b4ed273349f11656936429529399a810a91fcb36784cb3d3923d461cea366cbc294fe568459469951cf74ad9e66c8503))))
(b 158
(b 125
(k 0x2de0739b6a64b32944e65e90a347390289966e509cc0d3225b038594a4d5e2ab)
(b 152
(k 0x2ed268ba7659a2c05d90d559e66a4e49cc39ca645199a9d91a127355059e1472f7298af7)
(k 0x8b081cb53245c7d210b781c2d392da9d99e909ee62a4ea2a72c7156f105bb8d32539168984caacc585ab632eab2ea995a47d484206859898aa7789ef4f087554bd42d214c9669c9eebb)))
(b 166
(k 0x9928c5190ec30f1959964c8f2828afa6453139468f2cb51aacb718e4c8995184c6029951d394d4cb9984cc9cab29c538b6a658526e727aa8ccb8f89925ca353ccb15598ade16e3)
(b 126
(b 148
(k 0x262c726d32a34ad372ac18f4f51c7d4707ba8e3e959525b956262993de526589928d294e4a9315cf27)
(k 0xf12ad0527c49d47899562732782a4240851994812dc9f30c4c946ab8fbdc485ae61843a847b31412798a64bb329521f9423f91e4da4e5ee7))
(k 0x4150b36ce735c102e507755c9d217ba9e6da623dd4b42c85a0e7bc84e56bc7ce31019d9b6988599472f315ce0834ca8cc54ecab719fe12b61bdcc5132959ee4ad5662a72e393b1d13)))))
(b 168
(b 142
(b 186
(k 0x4bd2111ea3284bd2b42f5426694656b0c2d88f42c9f4ace256aac27d7a559466691f13)
(b 151
(k 0x12d4d9754b49f55c7c97c5ca32b4bd30ca089926cbd9c9864fa5713)
(k 0x11339aac7b16ca52b40cda3a15565e94a14e8555c44ce681a56ab2b4a52f4f24fcd51714790a2e55a06121a3d7d3545c9f89a8c29cf2214792b556979865197b0b)))
(b 126
(k 0x8f01dd2b93b5cdb4c83db6d471f2be35bc40f7509e64e6d94697a2e72c14bb047afe3ee7)
(k 0x242834bc0ee79405ae5191e72a969798667c7c90847c9ce52ac9f3fd4b8fa2e9792d23d21739e2bf44c10a3cc2ca35589909928cb796b0cbf45dce899af03)))
(b 165
(b 152
(k 0x30d6f2d4cc0cbf13679cbcf74a52352c7193b4bc3354663abe5bb8d234c93e45a97270a49c72b93c2d2104ca6d86a5885a774b49cf7394c340d6e126a111e549332f30ca36693f1f)
(k 0x2f50d44cd729e8ba4289976f336c4ad6e869c72909cb365612b90947270bd9094661b35ee999ae899e6a5c7c47e4e619466d9c605364f2d71cad5728ca78195b0b))
(k 0xb2c9cff0f35e9ba7fa3e99c5cc338cf1094a8dee5f852b2d4f2ede64d9e313090b1dee2629095b5551ccb798d730c2f657276ec2c47dc618ee33759a5b95a37424d423eaf4ad514a33c58703)))))),
(b 83
(b 134
(b 186
(k 0xaf27ca915ea392645a364f9c43f952126715694735c6f4fb7452507aa9ae52af439d36549a6758b3d051d838eb31493294ad37ca921e928f)
(b 144
(k 0x9b9dc5d1b42d1f44d0311b3d91e54878c5d3e8395ecd)
(k 0xa4b3646e73851346c8bc0c456768ec1c48dce758dd8bc044e6369f9d645895b9ce140d5a618e613b384c31b3ad231ce92e516f95a96aaa7e296e11ccc3a4839d1549384ad35e0f0b)))
(b 98
(b 120
(k 0x97b84bf39d0b1016289e439c216d2f25c7372a1eeb21672a8a959bf03)
(b 155
(k 0x10f3ace1524d741c11f2f75b94cd0e5a4a2b27078c5d9adf)
(b 176
(k 0xa9df46fa828fa2aada63653c52922e98aa6aca52a0db4395bb2b515552762b2e5404df9c84fecadd3ace1a0a8b850e1376ca8aaeaa0a8b19)
(k 0x4fd27083cfdba4cb9470a1ceb13f6e9c266c0442e1ea4a563960e669ae73027c2c6541dba939be09ef16697e4652342ce116b72a171f3ac41dc266c9c70c3eb209e85b7452e02e136ceb21e5e8f))))
(b 152
(k 0x49d064b9529bb754b0eb49eb2cd45d0f2fc26f1b51c838fe66953276ea1e5fa0649c934fcbf43ccd51d0375b0caf)
(b 179
(k 0x22e6db34bf40c789868ea8a41d1749d2f36cd35051ee101070a61d2d134becaba883d9513a0a3a44cc323d272770751cd3ac91741d594be92dd)
(b 188
(k 0x2066d9becd14744d4b5b5494bd1d72a16dd)
(b 176
k0
(b 224
(k 0x731ec8b11e4ba5e619168fbac549da6195a39b8472a16669be49a0612f3d95239a5c93335d623c8749ce522d010ba80aa5c265)
(k 0x41c25d869799aeb46d0323e97b84df0a4a95861d74924cbf3351e819db27))))))))
(b 103
(b 71
(b 96
(b 142
(b 190
(k 0x18692acb950d45442e93514c54113698aa2a0c044ee0319)
(k 0x2554148d1346c37ea68baae9f92b3111e558d6395194045d55e966f845a6d6189845c650137ecf3b11e98915465514c55552c366d8b3cec7f36d4bb0a2727))
(k 0x6f8ce5ec0cb743ce71749923cb2a0e1ca0623d52a0a4e42c7b23d4121d3669b844c90629a5e8f829a1d0b1ac955e85264edb42cf60f6e547d0f08b14e5e8797f2742d1eeb))
(b 105
(k 0x47c3cab2168b2dc7f2025b8ce83a0cdf)
(k 0x22c1d6e561875bfd164dd2cdf103619ba4a91f6fa871508f22d0f759be6d8693f9a7270bf6193a23dc289a3e979ae6a8aaaf50655c1c2f4b341daaa58ce619320f6758ce411fe759333b2fe5eb7)))
(b 65
(b 99
(k 0x479060ba774b90eeb04f478ce43a1e6fa6cb3)
(b 211
(k 0xb32441d73f49d2e5689b4ad19839be7b44c73a0e2cd5a6fb5426c973b922c320eaba5e4ba3e9390770a1e06e972b50f30dd68f)
(k 0x1ed231d595554bd1337cc30ee61831b74ab47a8289a5c1ec6f4893661870b54eb2ad0f26d1e2d)))
(b 95
(k 0x83b54973acc5264b71d4ab05baac1225c5d1c9366909b55984bd)
(b 53
(k 0x41a6412e6d1d4eec3025cc2771d5ba12e4d984f648aac3ba0e6997a4db54505451caca6d84b97475758b2d64eb585558381e9a4465c2559b4df549a68f)
(k 0x2746d0c46944cd5114ab28a610e44e9be12f41c9c6f41ce144cc530cb72a4ba23a153489122d0f37d130df45aacc235)))))
(b 93
(b 95
(b 67
(k 0xfe83afc5651e8aa0eb2a52cd0839ed9a5f9d6709aa9f0638c9aeaf2dc97)
(b 77
(k 0xb29ca6bc8cbb55545384a28e67693b033c41e30b54543a2a2aa0a52ab1ba6aa4e39d1766a5e45a1e70897d14632ae0e6f)
(b 92
(k 0xe47536c413acf118c19073b34de759c259)
(k 0x2ac308c67399a6f0634d8b24b8184329b5585af11aa7693a78aaa3aaf469055c0cd50487a4e86f02f0482a4e9140de2f18c122d0d4d215670c0c6f3b4b27b))))
(b 77
(b 151
(k 0x5046ab8ac2ace142b385229aaa898d4310749f1e97a8e9c84e62e6f47d2f31ea4aa29cd1c5a13670866b24ed944e9261ca0642d1b47d1740d2f63d471a8818de558b441d37591743345)
(b 116
(k 0x66bacbf4fd0346ce10595d6cd2acaf1cd031692b49eb2192628d951979554364e95e3c386067385964f3954dd7431d6aaa8a709e2978eb49d2f386cb29)
(k 0x156db39cd71bce12aa9da82949c2a8a5eac8acc36062bc452ad0e186adb9c6141d2f3841bd3a4fb54cb2ec9c98a8a525552dd076b859662413558955c2c919e28ba0622ef140cd555aaadf)))
(b 47
(b 116
(k 0x6ac1c9d2ad534bcc344d0b49cff1a70339cb3132c78a62ea86187473da52659ce21b4748c4354cc347966eb)
(b 86
(k 0x354e725e5591e2e9034ec65290e75b9d683a86e5)
(k 0x2ea74ab3ac6f99a72a5e6b9da49cd7395aa73abce10b66693a275be8c8ed355ca599dc1bd19709ca5b9661474eb9ceb05b4fb94275ba91b7d9a394df3c4eb2cd568f)))
(b 65
(b 55
(k 0x174b31ce3995621ce56aabcacadaa8a3a85aaa3349714dbe9b)
(k 0x1563d0774e95e4b8da4db945688797a299bd3614d565b92e5793e3190e16e6f0f4af3d8e559839abcba2503789e7b3c5364993e7387e1e97a5989f2ac4d9aa359bd1e32cba19))
(b 53
(b 98
(k 0x18c6114c37c516e8f1859766739c41ce6559da619ecbd216559ca899863997a6d23c2ac12c79ba2ed0b4bcce768df42d1e75)
(k 0xc33d9aaad27c99174a91aa558324c8c32e952830e13ace52e85da7c971bcea8f))
(k 0x5451d0757d5d56d514335aa76a8a4e91e5d))))))
(b 95
(b 173
(k 0x9d26c129589d739ba1c964274e7cda0e5b83a1c9ba072eb374db479a4aca26990a8bc59b3393261143b8aaab0a4ebaa1e15b2940d0fac9ce24eeb43d1f3fc61274e7a8a0e71)
(b 73
(b 223
(k 0x1258113b1c60f5943c9711e3902483a2a4b8726da1e389bc23dd67f9ce38b145592eaca5e769ab03)
(b 233
(k 0x103a9a4675d448fa2a7593b5152f83a4f5945c1d68b41cb740d2f17839c8d0331847aad2e76d045660329)
(k 0xa1a5f61107454f647aa7594057d22a83b1abea03414a483a7e91824d4c13988c294d541c45a0e8722e84a309db45)))
(b 77
(k 0x66af4ab22f07156a9a167f936b7085c1d43a2a1e1baa0c1d0343e56019a2d665273)
(k 0x492f420d6e378f61653d8eaab4b84dc7439594e659075c1c9b264e6206bd24d6e26c394bc6f4b994136ab2f5e273932979652adba61))))
(b 99
(b 173
(k 0x23d1b50c544e2478ca8d82ca3d0e9481ad1c6546ca90eb4b9590d4e7669528f047b5561526faac9c4bb270e2aca9273ae291a36a8a53010eb3486a2a53281823e86eb40ce259a36bb)
(b 203
(b 73
(k 0x47bacdd1c49397622dc2559666f83ba76e751ceb4052f66847dace1564eb1ba75c8d2e65)
(b 33
(k 0x216653ad434bc2b2759959a6a8ea70a1c710eb4c8e2bb0b3c8d0766a2e6a956df008fb2c8d4793a6e8eb35ce8588eddc976ea5e24e8f709fe50c97066d0e4e5d92e8f32dd65d)
(k 0x51738b25d0946d2ec9b0bb73a0271)))
(k 0x8bafa9192facaa2859d6599944652e5991e0df1d51d550a98ec0d4519ab3328206e52eccb4538a5371)))
(b 97
(b 173
(k 0x3851e1907f5d8e62a4c35448a769c4759c2379060a961a5e768c245bad763509475a8607197adc40c82acaa64e6185cce2a4cbc91bad2b39e0220e61916eb3857665)
(b 203
(b 71
(k 0xcd35cbf21cdd3acbb12f3ace6768b309449459a4df15572a02439ae26cb730c46ecb2f7097620e8f30ceb669be1b)
(k 0x174334c33ac730c9da70a5e71074611a4250e19785a3b9d673976ba86d0b4eb618bb1a5da35))
(k 0x2523d0edb29842d1242514418c9b3ace6458c28192e1bc931c5035b99a216e1374eb40d5265045aa8ed4046a8e84a0cd3baa4bd37cb7166759365b9c28ea06730dd5c552c08e2c29d659a2cca69)))
(b 71
(b 92
(k 0x42e02e137d2739c49a02384de4102dc532e926eb939133ace7386030d0544ba49c9dd6d308b3864e379b65b96655a0e739be6a893a5d0b37dba69)
(k 0x1231752737dba971c4b3048e7f0149c8343cd36e9ce8b042e62416ea926f9a693))
(b 77
(k 0x1bf173850b2ec28a931a9064121c1078522a8a3a9a470847b9d29564e126c87939561cf5980847bad0339d770d)
(k 0x1a68f174bb0dd459d46110624eeb2ace1479ce769a41bb0d5146a2292e1268f19ce72ec6f25cda4383241)))))))))⟩⟩,
⟨⟨(b 91
(b 159
(b 174
(b 98
(k 0xab37495385274d442d0a3c91e59b8ca3)
(b 80
(k 0xe6c72dc3755a59c84e310b4585a90a4e7193d384e33fe6a698f2ab)
(k 0x2369f2dd211467faacc720411e695594611721938fa70842892ab28c8f1e4819a871aad0b1cc8f205210e390c9c0b46955a4e5697a3c9033529cf45b95645ada3c96616e55b5e172b)))
(b 146
(k 0x14334aac0a38d9a4ef558e65d90213da1c6e4293c447d1367887d51a4f13)
(k 0x10b4752b093cf616f7095c2dc7174843dd1e7fa2e9092728d1b71b1d13156899c6518facd11d72856aac8123ca11cc9b474a78599a51a2edd)))
(b 164
(b 106
(k 0x39bbc6d25c792b53949c854b4dd28c394c734a3e69a6a93c6c474a69c98e8ba4edf0f157422d0e519be6925cd31293537cda938f228d359c845c2ca305334abadf34d0b0f)
(k 0x3bc22c9f6fa364553d15d4656b74c725d27087a8cdf6e9d6939cce309ab5c8187a36b7))
(b 160
(b 177
(k 0x935ba3cdd28ccd26a4ad2f374a34fd4f524d2868e54d59a87a4eab0a39aaba86c4c639d66e9462f64e89817657c9a4e42ab224d0d3566a1f21)
(k 0xe144ccd2dd174bcdd3bd0d4fd3949c08586b34a610a4f96663a76ab3148123d139a813d56cd2f4b72b51d93a170f))
(b 157
(k 0x45bad174bcdd38d3f11d6fc840dd278946d25d56242ab5b97a236dd39c34a3e86a428da26e3518ab9d6ab2b4b728c2dca37188da1ca32b55640b84e79a84f94ecd13c8b31cad1cc4293629aadbf0f)
(k 0x12729c4fe9242c752f13d216bac0a2a97c3c575168d9c63c95a5eb84ac9d689966216b771838e4ec723c9542cbb2cd570d)))))
(b 83
(b 102
(k 0x1be9744cdd49c830dd3c61e8b893c4d3d7ba0273827e1ef546cf11dc9b13187c04e771b340a261bd6263997e8ba168084c8a23cc051f45d1342cf13ddc6e1)
(b 105
(k 0x42c973ac3bdbe93a02bf3742033f5fb5c38deaa1a26052f16f92a48e02cd2025f9c67ba42899fe858ff4141bd1e49dc64f517524e31c72f48503013c58e43d053fcf137dbac5)
(b 108
(k 0x10f62a052720c9f1264ab34d70f16b98add27a9092a093829ecf5409e2e1)
(b 104
(b 98
(k 0x61bbd133fcdd35ce3042e625138cc5809e27a9cae1)
(k 0x66c5c8b31d0b08138e027bb84dd0c577916899ae179ca315ba3bcf7314f16690b43c5e9ca62c05c33d0c5458f6359063149743d8e22f01102f744d9b2b))
(k 0x10b3cbbcd7394bd)))))
(b 75
(b 101
(b 85
(k 0x1c3013fcdd43c14b4be028acad8e829774908abdd8e7a9ba73a0a8786ebd4e7a2829b1d0570cd442dde73a0a5d9c2d3)
(b 43
(k 0x10546c4a8f65fc54e508f55a26ef38c5f8e618a8f1ed566689f2fdc701)
(k 0xbf52e02829ea618c74142155cd408b2eafc9f479867188a5517e85a0a87b4c5f87f9ce7b974ab42e1e708f71353ba92dd3fcc7384e334d132edeb59)))
(b 105
(k 0x1c6ef23c9f1053c50e80b344ad0186a8a78aacbb0ef39e1a80a4e7a9fe8b9ee85837de30f46cf73d5276e823e1aef3d4f70414790a4192640c058ec5)
(b 85
(b 106
(k 0x28b053d48da0a938f25d99677a2b49079829cad33c43d60a72a3680866c06b68a90543ceba281e58f01236f52dce5455c228b0f3d5e335)
(k 0x384bb1054998e6299a20ae56e84bb1cf570ab4f12fc3c4795166a41a264b87ab75ca77870c04f53fd8aa7))
(b 95
(k 0x1baad384bf2dc1bb1b3bcd28a9a6ab11e1ba6934cdf43501559e43751e21421edd384923899a7709778905565d9cec5)
(k 0x19a871c2669be98a7cd325cb7314208df087a9c5a41348b224878c3cf73d52711b9ac04302f14061e82b7ca29e877c34774053d1a58aab)))))
(b 67
(b 101
(b 183
(b 160
(k 0x61b850f2fcb09ce5da8c236932fdc22e693939d69d96687a3eb711547cee5d9c686a561cf1540a262149f24d86cd)
(k 0x1c70f42d2714cbf45d132ece73ad0d0cd49dce8581dd7f277590b314e35845bcadc301))
(b 63
(b 159
(k 0x5f99d8f95b8c7730d130dd85a1e719fe70a275908b6e9a681)
(k 0xf73fc38e1a82c3ce13ac474cd49ce128def1544c216815b8e68999a499867198e70bbc23d7e63a1e519c224d864accd43ce12fdc701))
(b 43
(k 0x4045b2028b43cc349d1b2f4a928c51a02619de1debb39ca93fd162032f454e143ce7434e75119a879de8da8a70a023b94685)
(k 0x3c9c22f0bf80ab2829dc479c661b9cbb079719ba709865dbd48a9c687a4e8987fce4ef398f754527ac90b0d0878948549dfe9f8f286a3682a72102b7375ead3))))
(b 105
(b 121
(k 0x1ea9521ce72048b1017190a7a9e2479be77b343c61e73a2e869be899fedd11e90a0a7a8f53be167fa02c7)
(k 0x71047c3e7a6b9fe77a264b97610566c3cbb90d14812a23c4ef44d2f86a7a7a90221ef54145da4e87bdd0b3ae431d))
(b 97
(b 114
(k 0x38d01204cd2ecc349d1b48477a1a1ef1b90c747ba1e2edde70a021c301909e461aa29ca2a52602e5)
(k 0x1164f2147377bac9f29c970777792e8790693b1c53a0290b8482a0222e7f21479242e11cd4ecd10f4b9764750524e8abdd013959a243014150f44dc2a3))
(b 95
(k 0x2f422dba5e90a7092ea72dc3d4d29a9a60ca3a719274047bc849712138cee5da26f52158aa3)
(k 0x1452cc3c92e7798e11e876688770a9cc508eb8ca234a26658923c9062027b8a6e31cc8f22d1362a8c18a8b384cd4f83d5ba4bb14b71665fbbd13226779be80b3418b2125c823cb854e81)))))
(b 183
(b 101
(k 0x4150f36d0b3ace7093c553285966739d64198e87a3e5fbdc39d112059a17673e1e4e17735265c301)
(b 81
(k 0x2043761e8089abace134e0a868957b9beab15d64cab8096699)
(k 0x1050a44acf52561e54846ca24aaacad2ecb32a60b453dc99078a1cdf428593c52a21ef741532598e1455133750b39cdf43d0275c7501)))
(b 85
(b 159
(k 0xef59c2c43d6671add053c43dafc5d9e2e13342570f30d1b559ca669c20ff559c32b15a85a6d2739696dd)
(b 165
(k 0x3865e71db53b4e54b1328acc409f4b4bd8ec512fa893254d245f887d2c4b56d7147d5620a854e4e370cd44f98a719d62b5c255)
(b 167
(k 0x22654b74df2fceb2dd270a949cb78dda4e10a2aadbe69942629c339)
(k 0x8fc752f16ee12148ebc539395130b6c3e3a2a2a4a84ab25ee5215358abdc52d56548a8c7c854e4c77791d2dd67395138d82dcab1d4e61e93850c74bb30c42a7e87aa2ab44e2aff))))
(b 106
(b 87
(k 0x69c75014d4f10820e6698e46f3c99a37d3562924474e68d813dc6779ccb72198638d1d30cb746c2898a8ec3cf533829a851d1dd163bcf7668809451d3344761ef1415be2d)
(b 97
(k 0x41add393350143cdf2b29710b77a4e8da1e4a9e26fa028b1396f9ee1a41dd8e4dc34d377a0279)
(k 0x438ea45b74c723c314671c50e4d887c2cdf47976639a4385ea11b3d43687299de23d7686a0234cf23a936a10399ea253485bbd4df3d85f9a51e0ae99cd2254556910f34bd5ba95)))
(b 148
(k 0x63936739bc38afceb2f4bb2dcb31ea709ee5f85e90a2d808f2a1070adc973361e10b4d8f2b72cca91dcbb778792850d2a60299)
(b 120
(k 0x1ce5d8ea5490a788d29f25e70a4e8fa1e418e521ce13dcf15b8f628501444f14359a99)
(b 176
(k 0x264bf0df789de66cacf5132cb0cd4c966478e67aaec7fa1e5f9d670859badde385ea9b)
(k 0x10e7790aa91dea1404970b7508de4b98a7b9ae2b4a16e8df3d4f16697605577a64734e4f55f8e5254b308b16a847325c853143798aa99782a2998fbbcdd37ccd3ac27d525f8f216eef4cc3eb28f))))))))))),
(b 71
(b 207
(b 121
(b 165
(k 0xc745ab22d24ca308f709a2519d679a06aec4408b59904c7b891e148c218f7148502353f437469479d6709665588db74f73f516519245d)
(k 0x45cb5c71b7e9c2c70375171b889ee86a16f309329d466fc0ceb079dc6321677140d5d88828c5af306bb88baf790a1a28c23d56c726cd17e9bb0f))
(b 112
(b 67
(k 0x3743dd6e66a3ceb0297b9a2931ce43de6202f3424ff6e9927588dc651d4850d454d14fdee8b)
(b 85
(k 0x1033cc6b113f428c6a7ec3cf71e67bc85191114e52128ce2444f3484f7184eb40c6b01)
(k 0xe28f28cab1cc11f0f3ac6f809467f976273014fc1c55637c3de68b06f3dd1e688fe176f710d87a567f82d3f5ef0110116a3a8a9ee7ea1aa0bcd1669)))
(b 106
(k 0x638e26f0879bd8e688966ea24bb1dc8b07125976718de8f0b73891e799be64976859ba2326f1dc830de9323d8e690358581a8df0f3dc614858e458ff3ac909fe7eb1cbb689ba81)
(b 116
k0
(b 124
(k 0x40c7ca32226f9fa7ba421e7194452122290a06027fa12c7)
(k 0x10f0697ba161fa06209461a26311e2427123cbaf75b9ba1ee41245213447108dbcdee88a06859ba693f446cc61e680c85ba688fd4844149c911cd1d7b9758e93))))))
(b 183
(b 177
(k 0x3ccc77b9ba8591a9310142dee21ec77991e6eaad072ecd7087c64c77b9ba51a164e51d1748d504cd1638796e9fbdde6b3)
(b 197
(b 165
(k 0x15524e919d685e75170b33767675a1649a2f7116675868aad172bec9175c26b883a36e12cd55345bb11)
(k 0x23641709d70b2cce7375274641061e759c25d99a6e98e093859670f2ebdc0b61e2498e12840a8c63a4d410b4f71bcc907ba770f45926b32088e92670a7645c6ccd08b7b91e519268bc3cbaf3))
(k 0x28cf30c92ac9380a16a6914272c7525598097685a0429b0922c4549880a2cbb49d0b28c91386aa5d)))
(b 175
(b 177
(k 0x11631bcd8e819ba932929d87fe15ba81aba5bacc3458e1e637b1cb72ec79a723689ca3e0284d245a1c88aae8ff06ee16728ebcce13441177d9c9c268ac2acc04d2ab)
(b 197
(b 165
(b 112
(k 0x15d4ad3920ca734422cd22a9bb0f)
(k 0x11b30c93045926d170b14bb35cc908db84ef8b9e691a76859d6237173cd3942ceb40d56236779e69fb84eb37d3964b1c8d9168788b1a4499169c9465391f71344839be8dd258add))
(k 0x19276b1d073ac6928d5d37428dba4650f42cef6396e2aca3575665dc0c31c12655638c56ec6d81709bea3a3a8382364149992c70d2209deb39c8126ab20abac718c31aba9cace1ef3))
(b 217
(k 0x5bb8410155a2e3eb345c13920b863642dde938ba116c92ae02c70ab809767e91a598bad10b38d81c85b493f602dd)
(k 0x63b24b3344dd0d19c9baac8f328cb342cbb176aa8483798a598b48196863324ab12f8f95685d556113986956434dd1bafdaaac21e6b32acdd24c5da4e360271))))
(k 0x385467ba0e689fb65474dd43428cdf9c9da7e855c3565849c48ccf431cd23cc8f28d07558ba689ba127033bc46dee3e916f34256715))))
(b 63
(b 183
(b 177
(k 0x64b84e716664856b24875463a87bcc23cba6393e6e95e5d99a28e5d2bcdd16c79b1c2261643add662925d49cad574bb56435b1ce13751af7)
(b 187
(k 0xc739cdd42d0f3b449e1668a8686976eb0d17598e859bb0109eb1e1e27f3d31e1609366b1d3749d172bceb80976f7)
(b 197
(b 165
(k 0x30c45a6bdd2b384d169c1d663bdec670a2f9d0dd7098e75926858f759dc4689ba1064eb14ad344cd30dc311)
(k 0x24d8ee12342cd0b759470737424d1170a2e46a76374b33260e24c448ba46ace1ef309320813b8fc3de6b3324c527c6b2eee2176311251a438c7049a3d6e399864598a6695e4fc3cdd41cbaf7))
(b 91
k0
(b 207
(b 67
(k 0x22e3e6ebf50b126e143c68a16aaa5687bad1d16687a166e992f310f5b99a6b8932dccd475664f992709ba629765788b224771bcc931491119b199a93a4d8ef7)
(k 0xb380946712443ace138a1c1ee9321ce2c51e6739ba759a239d2b346022330f4053b49d597ba3a81))
(k 0x7b974873f4a310e208ba7ec2c126e77b9ba64bccbb1a26ea16738a4b751f335ef01))))))
(b 175
(b 132
(k 0x87bbe1680a2e9327cb321c418c649a2e4381068180cf551629c65bb8421cc749966459065b98a5dbac09ba4b1602dd)
(b 142
(k 0x64a2c8d21c3fd0145a3a95936812b4af101879d6839e68f0c587a564d99a57a742cce294c4c85822d8b1b799be75840a6cb3574c7554c93348f524136811ccad6299247b86033d)
(b 112
(k 0x54636f319aeb31cef10175a3e71a3227680cf51579a2c0f340dc67a7182e28b9ebcc6b9d9d62033d3fce3576530f)
(k 0x1c31543ceb4a4ad22cbb3344f51f4563a46cc530dc28b91694a8c22e77a4e1e459c6318811bd924f830e0281a7c8d89ec3cef8baa2930f35b820a4dde9fa1293aa256b25c2c7))))
(b 187
(k 0x212a3bf50d42ced3ad01101739fe779d72b22b1d08180a127e9fe6eb4411e61a4ced2058e5b876b1d8a15d47903015451942d670f)
(k 0x2ab013f50f45c68a320c3389db7184d9443f3a23e95d54dd51c7691f0f30cd17e9c28ed4487ad2cb81cc8b5d11b97a068ca1687dc60276a3b3d15dce8325c26ec2ce73fd03ac88f40d1946a2f15))))
(b 175
(b 55
(b 112
(k 0x93213f4404f32250f336425d975190f390a7a86a329d)
(k 0x835dbacb71c49b2bc9e8de368fd242648e68497529498d2629014f50b37c71465563f46b1751ac7020a0e7a389925745d49cf342cdf1e68d6395edd))
(b 47
(b 91
(k 0x1b539484948ba51a32b289c9a67a531e6708d68a91693a326f8ba2ca35b84df1758e16f0b689dc4863abb)
(b 67
(k 0x40d094fb1cbb35cdd13d476421ba45c6d0fa8a12b2abab306d0d88234a1a3242990a3a93)
(k 0x4064268a0424c69478e2409864f992574a746427c933ba3240b858e5d83752675b14c32ecb71da5daada26d)))
(k 0x2ac7105d8e28b599366927c156892458e688e26290e6d28c63826599469e8225e68cacc0a48979b1cd128c928d090a34911c4896396e5d9a2234893bcd143c4ede66ea02899d677a2d665d)))
(b 183
(b 55
(b 67
(k 0x44a4c8b234bb314e12bccd1c2759ee46871bf4f33248d99a93bdd26c71014091a4495e43b743ce1e6386715c734256e1ef1b43ceb464bb4587ba57012ec1cdeef34659ab3)
(k 0x17679a350121c731e6c70f3234e78c8fa314b342ce7344c7808833d059c2dee6e98e102249f6025dca404179a027d465662b2f7468c31510b629012856622d0e71))
(b 67
(b 160
(k 0x47c6cf31ccdd4fce12bc2dec687a2668a4e931ce8095e63a562cc298c9768b0b33ba528fa2a739bacd)
(k 0xe141c179a2c255185bac8b334dd15175881709ce66c0428d8a49a8e16663879ce116b331c8f2ee3af3))
(k 0x6b87a02b3b8a0431d0b3753e2028b3ac6b42d66518325e6a34a43de5262afb01505027d0495d9028c9ce3e946063d3ce74553d24de5e68d)))
(k 0x6e9570109ea06028a992439f48d0dd235564396694c3455af29492d404e2fd)))))⟩,
⟨(b 174
(b 191
(b 142
(b 144
(k 0x9b23ccf25c40d474f91e539164ba769ac4d2f294948ea4686a329811b5393894a1574dc0c6f4acd52069da8e6b2949328e61ace80a5e94a2695a326a9050aab)
(b 74
(k 0x14ad740c974bccd15154a366688599ccd46cd342aacc3175b2a3666a4e5ea0213bb7a96a1dd55d49d0142a7313)
(k 0x277134bcab35461a969791349cab11b55a6cd580a7241135baaa2a582dd0d13c0a5208559c649b80819d0a9a8e2ab1cd2722e164f)))
(b 117
(k 0xaae340c26caa7d1c4df1ae62a94971d44e5362da9b49caa1a8ea79a341acc21c835b8ce2288cd1bcaf20c9726c8204fd1dbe79b35da85)
(b 112
(b 87
(k 0x2dccf0571146f85aac9b20c6ba06089458c221a370b558b64f3346a81c63ee355a1c51de65599a8191b17555a5e673b44322e166b)
(k 0x404f3045d1cb779a3333046aac7a4d86b8f56e45c2c2ddc7291da528d23989a389321daa9294aa2a4b740c9b334cb51))
(b 172
(b 87
(b 106
(k 0x11696a36e33ccd5038a2dc6628ce8189593644b8cd59693c25a8b08633a6dc6699aa4114d96a8ea79da4b47134ca9a8a5e09bb39c697926ba28e9b1c4a9235194ac69d3c316cb3b4beeadf)
(k 0x12d545c65bc0c8b116819aed53cc932bced))
(k 0x528e246aacb7045b8dae99))
(k 0x2793e6db34f3)))))
(b 207
(b 71
(b 142
(k 0x276ab275392a4232b3b6a8e9ab5c233815598654a730309d9da568591f27)
(b 157
(k 0x55cb4a923c9326c598e24db3d45042cb556599530325c3cca976aae8187126c9923dbecd)
(k 0x38ccf35c47d0a25eab25ccf9684dc0c8f314998cc2c0cf99a2de65b85bb5606116f313c6aa56a78c0a14892a6330b558f324c872659ab3)))
(b 131
(k 0x3493244952a51c46fa568c871c3519208cd4bce326cc31e66f93635a32ab248f301aaccc2248a3190b355a8a9a904dfba879acdda85)
(k 0x93b743369e81ac225b03156479c6cd36e32850975290b0e3374526b8a31942d14276f1061558b2b323c9b5850a6d9522a8e2c5)))
(b 119
(b 187
(k 0x2149d21d2740429e62a14b3515570b055cdd0a89a565f932df)
(b 195
(k 0x1c66bc7c81a6a4d5be6bb74c5)
(b 193
(k 0xb2a34aaacabcac27121609d939370b37513c0a56b0a140c2855e626678df11379ac24da14ad29702f1)
(k 0x3c4376daa28e32166e9e2651be9b3146ea1678caee2938b30e34dc2ca1b754f3b413b79a877355936f1c0cb561))))
(b 103
(k 0x554cac2652f485314cf18a7884cb3cd5514f13165a1753c58a852663381)
(b 87
(b 215
(k 0x2ce6b33464276a2b8d039aa72175a3abb130cb39315196f99ef128a28a9d071a2cd4d62746533d196fb749a90e19b5d0f466a34cf6f98b29)
(k 0x314354fabc9af2d4348d534bcd15391e210b59b5c50d5585b4686c0ccd969943c5e680a526fb3c9d91ac0ada80819566d73c4c5175789aa5ea173b16da3a866798aa6c0e5b19))
(k 0x4a59b272273525cd740c0ab9aa35bef13cc0e3354eaf4cf))))))
(b 168
(b 87
(b 144
(k 0x1354668ecd42c6a95678a27030a3cd62692a3295853d1c44d2553aac9923d9edd)
(b 74
(k 0x49e5625c8d8992f44d9edd2dc46ca2c65256e895cb519356167397b030dd8d9ce14532cad818c9e2cd)
(k 0xc0a32652e3454953544c96b3ccd06aaae5a8089aa9d016ea829ba2e9395ea39ee6692b47c4ae16d52bcf7156b88fa4c94e28b134b68edd8c93d39)))
(b 103
(k 0x899947b49c8f33c2751333cca9931437d8abd)
(k 0x2728ba4add39d032ec5dbc48ca661ab197399e3a9191134c99497132cf2ad452f5bb4147d0b02adbe20b74b347ce22ed357886fb75011136fb34bb2dd32c1)))
(b 180
(b 191
(b 195
(k 0x669e65bc7cdf3541372f49d9a79b9c25edf6689daaccd799868fbc4798f16f932dd)
(b 87
(k 0x89b7cd542c216aba7bcc166f34596e40d51406aa99055ae30b47d8755cb78188faad5579ac6216416aa9c2ea73c663e6aa4e5b9fe5582a2e343c7e068b9be24e6b2adbb2b)
(b 207
(k 0x3cca7224156dd334c26acac6eb2c08797b3503719da939ba6a838e3ecd354f3374ca99)
(k 0x224c11d5972a4a51e68b99ad497693a6418656788e222d52528aec0c8d2dd271525d9e693a32cd4c9543cde23ccd538d034c97a6e84bb74cd21d272ed960e34cb350312727952dd405293c6566d))))
(b 207
(b 131
(k 0x47ade3e93a1623dbaf714a39cf347c9b428ea44a4e1e6ab49d476e8e28b40c465168184390ae3668d693a164bdba94a64a7)
(b 121
(k 0x1c5526a994a526c54c0d270f37ba564da3e93a0685)
(k 0x7504cb35038c9da852ec09971b34aac0cd52ed0b96878d3d2708553a570337632374cd2cd0319a7b94e853c408b71b363e79976789ba99b699411985a1461819ba939ee21c610858cbdcdf6697745)))
(b 199
(b 142
(k 0x6fa6d4528a143d25c15713429034c94a93952a28e24b9943dd0a9493210b3546626cf)
(k 0x40c3cd9a2ad19315138fa8e94accd5145315364192e6b9ee8faf46780c265428e24c9869b2b59a51465264b7295aae7))
(b 119
(k 0x25a9b85c0d2745d293c4e728e4c89acbc4e5329aa532737dce81b3416eb33297622c858591e1336d33dce157355c5e2f308b47818536df3cd2789a0661814dbe8b32d56dd)
(k 0x6aadc0cb2d8cb35013cc4b63279b143765296899799be92b3d3951438d9e267555b49b51d2b10b53a8eb7c665a92a72a2c0c375325b9aa5e956a5)))))
(b 165
(b 191
(k 0x9c9bb272f5294ad2309cb9e1b030996e97b13049e56d5819e645a965b826656cd2dc8b1034da4e5b916c3739571f23e818d595a4f0b)
(b 131
(k 0xa5052ade3e99a466ea1a85d45290b7859ba6fa1513)
(k 0x1413040998ce0475a08b8b030344cab428335ce99609442659a999c616f03859be4e4f3354b713286982a8b35ce40d1f49c9994b13465ba6511f73a268b9ee79a16c5)))
(b 172
(k 0xdd147988e32ad193560662a2f2d4ac2ae56a893327)
(b 178
(k 0x13904fd2d9a8198b4729d332fc27daa4d97ee72ac988a923581354c552c8f96a2694a8a20685089215aa9799b319cbc44c49d9c91e4b99e97822d1b61505451653051aa28cb3929626dd)
(k 0x1166697e6eccc3568e5597a6ec0d451032f4dda397f274ac10a46a6e8e9984fb34bf40de219e60a2c654dc33516958de469332726c558ca499364ba06a284a5829b53d2b3551b39295bb13))))))),
(b 165
(b 182
(b 195
(b 83
(k 0x22c4d4c497214d71aab3165329aa991be4f9664c92e8f)
(k 0x49d1cd53d524693f43f6629a99e5584d5169b3f45eae27ea9cca85022c9a715e4899a8426b8c29353d35d7934a744bee22cd037eafa91ab299))
(b 191
(k 0x4f46d1c5975e422d4a5f9c23996f510d51cc97b78529b696149369956e93a7a9926a709323eb5296aa2ba8b7375fa85)
(b 197
(b 203
(k 0x14e5f9ee52a24550a76e8c25994a4b9f4bd0aa1954a3996699)
(k 0x5e469155852dc38746a50894b90a7096f35097c0a7e2949d1f64e1ce892656e2a8893dce10369954e30a9423ce67d0e1858fa9939e0f59))
(b 193
(k 0x5fa74839ce7e91653a567b9c259ae2a4d94b73024793a9fa365bde4bca1420ebf4e9c24796e7ea92bd1bab78c27b916c08855b9c351)
(k 0x53c1d2b3dc979aa42a975110738832a94955e9ee0d2b749ca5065528fb074cd645994a388fa5e8479ab592cd3349)))))
(b 172
(b 197
(b 146
(k 0x2a2a496f330974d8ba62a071b09b52a923eab32708f276d22b327398fb07)
(k 0x9b45d1b2dcae8c2b8a0e3e841e077145d274cd542baa4c9cb745dd66aa3697bdc2b47340d3175aa28ba5e24f69525ab2b))
(k 0x1aa7fdc5513dce14dc7d1276aa072b56513097a66aa70a57490d596ae2958997596e14b1b40c7370a4f31))
(b 142
(b 176
(k 0x64cfd1b14f4fe72a5a7a999868d9c33b49d8127e49c7325cfa428e22feaaa73652f66b2d2cc2f34f3866a4c93553e8212fb2a6e729388bd55271173ece44494a1cd393eb867b07)
(k 0xaaa733d1354ea5aa091e6a97124e2760e4bda52d083b851f49030ab49741cfa4ece67b1739d312924d89b4b4ab2754b135568fa499328188f5293b3d4ddc31b))
(k 0x1394cc2dd3381c6c55c4c95a368984f9325293ae12dc1a4a570c4d233acd18415052a52899a4c5e7abd049a6d9a59a765ba46e7))))
(b 168
(b 179
(b 142
(b 197
(b 83
(k 0x12d1556726d176353f49d5751c384c2a386915532ab88f1cd5724e0491a8ea6aca3991740ee339)
(k 0x15a73709a4a7154cb055b8a54708cb384da8eae28918150f0a4b8821cc8f2aa641745547956a50d2a19c217a69266e29a8928ea729d))
(b 99
(k 0x9ca8ebd1254b565794d45956942a8a9ca9c5d0a2d1d394d57abf5d408396af4aa52a72a2b851d03dd9d273865a99)
(b 176
(k 0x26a8db0e4cda4bd4fd1d029cce39b867699a4f750157791ca166a2f54737ecb3908570a724c94b2d)
(k 0xe18ba3ea3d2d2759cc5057a4449226ca14f2d335354fd454751b11e85a36529fa53dd50aab2f4126ca4897a0fa9f29d0a29c831ed32c3))))
(b 117
(b 146
(k 0x19a8f42d4b194851cc4d90647a66c30859ac4c143399864fdc65aa2a729d04f9cd1a3d9064992e0cd4f94e2f25d3f4298a0f6c3528399a53b3d)
(k 0xf72dd1f09d9ce7a4ea3e859ce61c0c27a995793a6194e1eeed5bbcc1ee9f9e89ea651e6181edef472653acd1132bcaa9c8da113418cb3d30d3230d4a1ce6b1ed1f0b31727aa3c9c1bdcea3a6d3abf))
(b 152
(k 0x334bf0429f49981b0d172bc1e71d37a064f565605395157e9d)
(b 112
(k 0x1ee85245571f2649326c9d2bc26485274a51f67b031324e896a1556898930af2aa64ab14e55a14a52767af3)
(b 172
(k 0x28ef3049ab56b2da366293d4eb84386b24e95e818b705539b8439abc9d9ea64ab12d8ba8a1573d8189d2ad4d14ea3cb4b77989d09d52dd473237454742754bb8cb5c285)
(k 0xaca741549d4793e39a373d))))))
(b 181
(b 197
(b 203
(k 0x891242aa64595149185a1cc8f264fb39066894353e8d20d4b32ac3d448cd154df1253f1f53381)
(k 0x9aac3812658d5149d294255263cd666e8d21a4731848529c8d9a82acb273a14b352da4182991ba599327d2742d1a6e339))
(k 0x23c4e89aa75ba55a3e59a277942c4e63e2ce48a73ab5c569136348fa20acf795552b6e96973a1685089dd491a0ae224cb351ca5b0873d0d1347c9d1a5479c83adcec31cd2f47e9299))
(b 163
(b 142
(k 0x28f2f4ad2710a4d8e25e99693a57132ce0fb47264cb555498f9861876795cb445dce93a561574b4be3e29aaaa14cb584a6af45868e93d962739)
(k 0x9bb34bf40d132cd3342c1372f6695e8196e899571f))
(k 0x1034cd2351c1554724561566ba0ca469547124533a4af535))))
(b 180
(b 163
(b 142
(b 97
(k 0x2d6c3056a360649966d506568d8f96a329d0a3d96728ca4f13)
(k 0x26ecad52ad1310a56838ce55d4d9266194a7d2742f6d2a896d47d494952d27519a3819536852743564a32956979c6728b25c898fe529264799a4b97acb))
(b 152
(k 0x9d30c24c999784cce5254eb35172dc4e4e2478459c536629660e3394e94a5b862a7c93294b32750a12659a7691ce5194c532d5)
(k 0x4596ef30856a93a939fe274b32ade60b742a4ed52ae071f37c2972d7ba06659ae6fa8e4d85ba64207478ca3e98a147149dab0b)))
(b 166
(b 179
(k 0x12d55b84cb51c2de3eb4a64cd49d391ec2167a4893a4c9364d4f72656eb304ecd65e899da618e11dab7335274e67abd0e1645276aa264e956136d530c9d2ae72dd)
(k 0xd33d32d7b5d1f499076dc4ab85830aacb71394e8855bace4db5566898993851326cab1394caba98af293b55bb25))
(k 0x2ad4747c2cd6e8ca3e7782adc35109ebdd0a2cd6e4bc64cb0ab5ba5a6091b1d798f3042bceba575c32576c2c0b355a7aa4a271d6e96e8b9daff)))
(b 156
(b 172
(k 0x266baa4a965c53a429be0eba4a64f32165a0c3214891c54b45bcc9b10a4cbaccba8c9496a3e81c642be2e49a7e5984ecfd2d544c32dde71d)
(k 0x1674739c5b9328993a998bf73c74f709d4c9568b9da1873947d2d49cb71cced2ccab2663303))
(b 166
(b 179
(k 0xa3a64a389b85a3e8525cbf2ac56d3ba3a3f2713a9e83ecb4cd4d49d6e91a26a9b3349d73a3f39)
(k 0xa3c4d2d49ce726e98c2cab0a3cb5518593947d594bcc37384fd3639c4c11b394d95e56aa2a2a6693b54c32adbb25))
(b 163
(k 0x9d26a9d89926d3b9c90a5ec4d2d3352f48c1659c9329d90ad573a6614b6551d332744788d264856a8ca11a329bc934ea5f396e9571724e5295e5244ca8e5294e0df3745c5b4bd2742cb5ab0b)
(k 0x9b1328b84d673132269e9571d275ba93bfcbd33519)))))))⟩⟩⟩,
⟨⟨⟨(b 114
(b 106
(b 132
(b 154
(k 0x20f21215511a50d58d274fc41c8280a1a958ca06383d3c834ac9347e42672428b0ca889e309)
(k 0x256713b4a947c257118da6a40888a427122617012349da6a20439a3ad70710140a8e83a2a769e2a8a124d55145cbb88bfc4982b51b214661e03932c8491474894663ef7))
(b 157
(k 0x8fbdcf34450908ec44d231902539ee5191e429513b52d4450b424e30f23e8891a3dc611113ba5644b850938c6c3dced444c253a1307)
(k 0x1073cc24d521e6ad46bdccd1e68786e0e2434647770846c726103234a52a8b844d5c2338d27b9150a3d94f0b2368fa061291cc6c46c82a8a12969128ca530b235c2a3)))
(b 118
(k 0x84a025d2049b90a0ee73b40e25d05d80a2e799ee87b9d4278a3c2125d75a5e4860e39c817b9e2769fed123e799fe8aa4288a12192573448f205174260e70a06a3)
(b 94
(b 132
(k 0x3f43c31a02979e24390294c2ce50ca85a2e2b91e76bbce722285a1a3b6120c70b4a5334ad0f45e4272bac23c5754a2e195d64846520cef4763ef7)
(k 0x2b4814bced48447616819d618d173accd4461e611e68b06319c7717ce521cf185a563f95a649de217214652f4ac6547b8422aa9479da388ca668f611d1947323e42a9334ad739e2f7))
(k 0x33c2ce70e7399da77a0e8d1ec3189ea4263232909ca854b5511ecf71c6163ddce21ea73dde28101e2f340c1e3a80a12459fe7788fa02e7205073c5ee0f29b23cf170b24d1))))
(b 118
(b 132
(b 154
(k 0xe3090df071a44ea420e7094050720c8b73847c24ff435073ba84f109d90b12319e23692e20e7384a628091e3fd0145922ab)
(b 168
(k 0x27ea32b244d3d88a4a8c93d909da5523c6d28f0913d7293278a12790d6558473d8f2a391e4d8fe42521444e29d)
(k 0x1372d424e787bc4116a38fa76889568bc052721a238aa73a325d90f49d172755eef1162428b8fa7e4e956f7252939da4e95e44cab4249d8f8a344c9d2ec8aa12ab3b622ff)))
(b 102
(b 168
(k 0x3cc643d9024f8ba4cc84669e64c93b153fc2abc5090e69f9caa0a4227b213ca1e4ca4a8c88c95d3a66a12dd26ea088bcf6328e93745c5d90a12e7)
(b 174
(k 0x3c4f339d7b56ced35d03222819ce8c93684a527687147d471ac2792e9b78b8c18dc6738ee76a5ea8818d57911c68b27e22ff)
(b 165
(k 0x29699a7b116ec4c9eaa293a2a9999af34a41356ec46968aa6693bfd030b1d2d358fa06e7)
(k 0x14b3350d4cd133c44c5c7032b288a3e4ebfce72964493689a2e768e38199a93844c7dfe50cff40d17739bb09))))
(b 142
(b 168
(k 0xfe9fabc730e6248e24c9e2792ac1cd3e37a8e3acab478f2cd22237a4239a324f8fe47a7509)
(k 0x3fd1f80a2a4da66739e2759e6970ab2748f27c7380a123fc9c47ce67593a223013c4eb3dd56539370f063284ab8a9d60ab2fcec4f1bc7f23273a3e02cd))
(b 152
(k 0x49b948f27ceb4844584ebbc15cba4ca2e3e25c25e530f265d605d45c3d090eb47c04ef205036684ee42cd1e51716c9d4260ea1)
(b 157
(k 0x1c48f3ad095593e4dc3d3311f4c936888759cd5e2a91647bbc3c8e2888f647899848ab07)
(b 97
(k 0x79a58daaebbd274842323da9dde7ba1e93a42759ccab0ff559de8b12d1fdde879ee1ee4f384ef41c7f669fe7991f3dd0d424ed3fc86bbd1715)
(k 0x25d56f31fc554250120ef719a50a122a93a5d916ef)))))))
(b 116
(b 132
(k 0xff0419548b174692748f549024690e3d890a0c9d4348f0ff97a0e632455642526eb1cca3)
(b 97
(b 126
(k 0x71c45e638dee49a0715424eb)
(k 0x3dc5595a4990743546579de3fc0c8b48422283aae363d8fe459ce9f952999be77a4e2ba83aac3ba8c7b0e34444a369ee8b1fe2a1115495a83c54e746cdf1fe42f3090aa60eeb))
(k 0x8aa8c9b2bccd39ceb4ac212f183a566f0eb739563dbdc1471539de68b)))
(b 110
(b 132
k0
(b 98
(k 0x10f75bc4a31473eb74759de99)
(b 179
(k 0x42c3cf71eca303c99307539167bb74cd20e669be879e2819de99)
(b 197
(k 0x53c1d153ad033bc559470f3dccd08a9a55266a063ea64484a72ae0e0816e8f655c1e3a458339be1e779ee668b1a3a93bccef3ac399e677b353241)
(k 0x41dd664bc4559927890276a429928c8390290956759eedd)))))
(b 126
k0
(b 121
(b 106
(b 132
(b 154
(k 0x20f1143443663010a8c752520a5e98913094b4a8a12bca168387141e7b21)
(b 174
(k 0xd29b2a5114f44f63294b7d073b5211c50938c18e52ff08dc65529493af709b39a36848e283a5af1)
(k 0x10759485545294652d4342165e8ba2289a1683c04f111f7f89e8caa92251980820c45212151926e0edd)))
(b 142
(k 0x1d70940421b31549e28f9ee8c9d627b3123e2290c3c819ee7084f11d348caa945c6c14f97276228ea36428692151b596321e69d37d1b90a1307)
(k 0x41e4272a52a8a7e4ba15014252746cdf1e642c908e220c1ca970a7a94a8c4b81c5c69706944471339ce1e4286783a5af1)))
(b 104
(b 142
(k 0x8b40cf147c9b207093dd21068c5c734a47f8f824a2c7b2747f384709ce220df8bcf4e154839c3c4f129124f2d122d37010ba908484ce6312180892791b48f3d93a0e51086718c493ccf53678a1307)
(k 0x1073c47891e8fa1654a0e21e9b465134451b45c0c73b87bc4873941cd3e4988b1cc9b97c0431c1da2e1))
(k 0x9b39ceb23ce11747122c07e31a6d177590e8091e7bb440ca6370a8d2927a4780de9d1f61f0194a828389ec6d0740c1a5c2379a232c062225765546121cc8b344248ca2ec050f0caf74ae42dd)))
(k 0x8a9c4a923556990617891a3ea8c1ee799ce2a84a521e71178a0241b849b39c12124cf60e9393225a2e70916dd))))))),
(b 71
(b 120
(b 146
(k 0x246a940d2f1b72b5242a5123b8f63ca3e758fe35897c451f3ad0f43d0c27e97c6d0328db68aa9252565454873d63e146e32ad5319)
(b 106
(k 0xa342d2f37429e165190f031acdf0a3719a23c936439bf0f1a24394f47d0f85a5eeb)
(k 0x6fc0d364991610bc0c7d2b3458e4385c66296c2dd6ef28cdd0a34d84ca4d8e358c76e90e50c2aa99639370b375d697)))
(b 118
(b 144
(k 0x18cef26c3bdc68393689a6447e2683b7503113549a2a4a3e83a42319361171377c5c3789b2a62e3ca961e60e819c6ab)
(k 0x54c3ceb40c2e91e3f8f64c841dde6890cf3430a9c7dc673a06839a2a323e51a264593f718e76889b55d1f4b61e81889a65172ac2a295585368bcbddf19))
(b 112
(k 0x21edd2450b2a47f50ceb40cd51ba759a23fa1c75840dde2d4d8fa4c9066391616187c65ba7910b43d1f55a064c84fe628ca1f135455740d0739dbaa3)
(b 106
(k 0x13f3ac671e44f11f4fe168ca56ef04dc2cf28c90ed108d47dc63861697a0687a8c34526518a397a8e9b89daa61e4d9badf)
(k 0x10f40ca30a3709a30b1618ba96df3bc385268f9364188fb84994bd46e33acdd)))))
(b 183
(b 179
(b 205
(k 0xc35fc7d134bcc728e689b66f97e65c5c30e2673b742e72f8da9216f718faae89b8454896b9c9e309669d89db754e2dd1f16f2d175c70f)
(k 0x19346d1f3852352455d13709ce9da162a4b78f9714ed2f2acdd8789db453343cb78bdd451d0b8fa5e6e8e738d0b4bd47878b1dd4bf55c5baeaabdc56143e2f2d))
(b 144
(k 0x9722d4ed543cad2bc2ae2e8fa1ec720e4192e4893255afcc3)
(b 172
(k 0x11d385853ac55ef2b4cb57d1f4759c26a95661855c3c9b384d544ef28bd1443ce13e92b4d063b6ceba28e12de9ab4cc43458e61aa2709aaa691d3552b384f349)
(k 0x21db688b844bbac30c2d175522a9464ad114eceb4a8f30f5241175fc1cc343ca3345aa63847d8ea3719b62fcc3444db344ad525c225c4bb0c87344b32a5d743))))
(b 43
(b 106
(b 179
(k 0xdea91b43d23428db62cd22338da469649926c6387a6d8a736c995b8536e26354531504b36891a7a9e42a2c7604dd6d9ea98a822cb0f42d033d5814c541598439bc35548c0d251a164a937d3661)
(b 95
(k 0x4d98a7919c9128ca92b4af0593d8d6338ee36adccb)
(b 191
(k 0x793bc2cdf087548ea48934cb28c8d26c6d1c6368f24896e411163a90e359461a26313cb33c8a8a8c5993646d343ae16a4d94c289)
(b 203
(k 0x22e75a24d53cd0c3ca5edf134cb5444acc2469223ca3e4d9963687726ccb4acb21d6593d5810635b9eac09e461445514bd130b)
(k 0x43e871f0d5519fa1a445519b850cf37137e5a97de454845d549108b3091248dc61625a95a22a922dbe26f3f1be438d72ba893541)))))
(b 120
(k 0x2073150ca4a630b174449531916c5191643b14df18e83b024c946a8826e0671c650b524eb5b835465494c4d5375a279)
(b 134
(k 0x1a28796cbf37c8b32ca32bc4ae0671946a89c210ed71bc8ba76a6a3616b71166f82d936632fc891dc8f22ceb68946c5)
(k 0x70a2ebf0a93ad8a25edf43cef638465dec55f9c28f2dc5983cb146f9de46c7d8e709463843be3e979c34d1c2993ad7e262a8c6d2b2625265e9fc2c18d17a78c745d419797e5461f195bb8caf))))
(b 225
(b 120
(k 0x438ea209564d0d4cb04d1742a2086a2aa641dd2e239c2558daa4a4450632344af2dc6b1fc6a79)
(b 106
(b 59
(k 0x1526d136549be43d1f478b325d0e4a91145984b723463a225b9be91)
(k 0x18491264a94452a3d2347506b1663b8c6794447a4596e5491a352c20c2c73ac4b6323a98cdd47d1111c7a257114652d3693641))
(b 134
(b 81
(k 0x68c5d072bc9b117838fa2e9ba8f9d64dafc4aadcad28c3e9bab3)
(k 0x1114645d1547d0da2e96e4aaa4a32b4af2cccb05d2086a26a447508ba549b4b95e2a29722d0750d0b0fe54b7d8a5696e5196616e4d2551a61))
(b 148
(k 0x68cbe321bec58f9d651b1ce125e8f86fc7d334bcc69590f47c9b4c9d6bf02561e8745e5629f2d46d2b38431ea28bcbd418c9d6b7)
(k 0x22e70afceb119209667588fd2cdd1058e659c251889c64a3384913ad075fa3cb7)))))
(b 29
(b 106
(b 59
(k 0x3392e5ba1c8b0c23696e4a8a4c7d2b32d2f4b8879dcd545c2c12f4d5248b2dcc23693246c6411e3ba5d8a45986df)
(k 0x2dc2091d1616da3271cb56d2cc47cc675967491e9e48b32c0ee8cd24412bc3532d311e9164a9849b2a46911931cb7254b265a34546322dd2ba49966d))
(b 120
(k 0x4649a691b4858da3594643a5c3d1618ea1aa2a9a96a62384eba493679)
(b 148
(k 0xc54fc7d4b47910f2ce326fcec3c98a63813657515256d42d6e870a4c7d6126d7e25b195256e99)
(b 134
(k 0x85adcaf2fcb328c5fa0659a1663384eb05bc74973448b739c275a1c25d2a658b24d91e5495e5696e51c5c87aa22cd4654a0e0973db148b2bca943ccb6f95add)
(k 0x70bd5171d66e83755251b1437afcb335ce1a584bafcc737ca397a3cb7)))))
(k 0x4658e5f8f5385134bdba8f0bf7585258b1f639c24a895b850f5bb8c1ba8f368ea4c9194752d024f2c3069468c210b959bf495841e8db1928c952c823e5a3d2326d26c82ab))))))⟩,
⟨(b 117
(b 183
(b 160
(k 0x2ce2a831dc8f31c23e77195195b91663a849307370a4649ceb498de1d73d45d1f4659a59a7cb7abe9f96e3ba326381cc549379ab41c5191945a1c35745d0732d3749cb731e7aa3)
(b 168
(b 146
(k 0x3891e509765b93747147233ad3505198cae9314d6e8519d6574986694639cf55b918a1de55b47e6a9f)
(k 0x389665b946cd027a6b64a16cb51942568f6f326cd10a39ad961c46b4f9a23d92e5995a3b8a3b2c6f28e4d48d191a26524d36dd1111bc9b344c65989b20c99132cd24d3eeb))
(k 0xe69b24c39b852745d2f28c53526a3873d254f26ced19434692a395b4d09922dcea79da5d8b732d55d70937c4ca369ca2613d51c459670bcc236b773824cae9f51c89acdba32de6fd)))
(b 155
(b 163
(k 0x166f341cdf)
(b 93
(k 0x65ca54541d3942451de6759c27ba2268a532d04da7cbb759465b8ca1269f7089ca65e715)
(b 73
(k 0x3857638a4c32d2681a8cc73349b10791a2a9da52455234450b12666c2529759be7f9ee42e0663a7c65)
(k 0x84a7cb34a511133c0827dd723969be8da8aaea6242e521d69f604355d4654b62210b4c9ef71465294462a55))))
(b 176
(b 163
(k 0x2cb394f9424e51b57536dd)
(b 93
(k 0x232f732c8b1ac830e2a309a84a329b09dc1cf78aa2293a523ae126f9cc22ca32ce729aaba65)
(k 0x1c3819ead298a22949549ea22849968c97657503519394a5194253622cca6910651a2245942658ca4d824e0ee18ca5335)))
(b 92
(k 0xf356cf4a347c46de694c2d494444bc654d672292cd4bd2728cf388819a9f9e9e6518be330719aa49ce77c248b96e639e6fd)
(k 0x4f9a535154650e19f9a319070c0cd22a9d632a160d2388d4657bc543ce2294a0685a327ea2a4ad154c529465093f54225c143073bca3a4c44f74b503139819ee68c640eb34cb53250a9a51c24cb2f)))))
(b 112
(b 97
(b 183
(b 158
(k 0x58c50c9e1d95a3acab3baaf074fc216ed9e9baaec6cae8ca8b)
(k 0x5bb9cf72167eb549b22c8d850d564f0ec77089278e625937478393e45b74ed31c0b7a79ce1691a567ba2a8999a0ee7314cab26cb720e0eeb))
(b 163
(k 0x22e268cb7503354376268196e6691e344852ddab1b)
(k 0x45507335033b4d507341e7a249da6ace440dda6ec24455168396e84a9609e711cc61559036aa443ae0e3ccb4a330746c659ea064581473593e0edd22d033ce2640daa20eeb3cc8b46d15355da55)))
(b 125
(b 168
(k 0x1474b3b50344ceb484b38fa25add7ea6a7686eaad3726e427126a8c9daaea3a09a9b3ce42850799aaba75a3a464fa4d9562acf32dd3747c9f26e433d)
(b 171
(k 0x355792267599a819da1d6d16a9c5212dc15589b75fb29)
(k 0x10b116758e6429ee66855cf606ef3f40b4bf5463c8fe488aad5215ee66a227f82ca8b89aeaaebf511485ba7793d2ac1da859ec8513798aea8ced1da8535416dda6aade071b)))
(b 183
(k 0xb7345aaf741c106d18395a94a2a7ba7eeb31c214b78d9434fe2a3e98ef3)
(k 0x8fd2d1323289a6a8ec1cfd4a5331351f60e2aa1677a07153541f536a58131c529214fd5591e3f4853dd291c4d16ac6c6e95681875ab4b74a5ab09))))
(b 114
(b 97
(b 166
(k 0x911198fad298a72aea4a1545c65ab09a6655a55d8a9fb2f5547786ab88ca0ca8c98d795a4d2455a6ae9973d085cb48a9eb54baaaa63a5aed)
(b 175
(k 0x558fbbd073844e62a9da42f3012131955da8dd3d5f4bdc28f843c6d3f4b5e67fc2c426aa8aa0e0cb0947847e170941e42eb)
(b 76
(k 0x2432f4fcff12f779ff091d668a5f073f427f0976a42485e6b58d15ae5e47c2cd5)
(b 67
(k 0x252d5455ef1b3bcff047bae5f0941c212eb279fa79a0f210fd73a0e7f892d75194553d5553f4a4458af217b85251e90c250b41dd747)
(k 0x236ab45d094bce73f4ff08fc848f84a0eeb3544662a769fa6a83293c632244590a52f7)))))
(b 101
(b 177
(k 0x9abdd0708f839193cdef4b424425de75929465ef2f15d839169ca7e88c8503)
(k 0x1ee8f4e4e731c8e9de8da726a839bae1273884c2ce73dc8b909743460e7e921174d33f616639ce81a147f9de7ba420d197bacab3561329))
(k 0x1a9263fcfd13d36c1d21425a2ab21503174e70ab38424e16f7214e78d8859ef3d32485839fe81a12a3)))
(b 116
(b 97
(k 0xa302bbdd4622d57473acff26c41d464d9d6a99fa7f9ab2308b3555a669bc1570751a7e6a89fc2dd66f9de7f99a0a383c2cad3bc97335e711156518a31226faac7b1562a9999a6a9cf03)
(k 0x2ac8b1ccd54a4cb09cbce2a7ea1289a5281883b84e740d29659aaa31da116ab4850932dd6418e6569aad1))
(k 0xdf3bc42cff444960f2ef81a64f704f408519a2f73fcf33bd031237b9fa769e67f87598cf3334dd3fcfd378ed155093fe220c6ef81a658e899aaad244cb))))),
(b 126
(b 151
(b 99
(k 0xaace57156451ee33d28e8fa3a8bd1445d159c88b8be8a8ea448ba4e91bf46e84d8dadd388d23284dc9d374ad2f47d196bcd44f62e48a56aca729389eab269919fb5d)
(b 87
(k 0xab26c9724d5b4ecc33b45f136619da9f0d74d8de49966559d68f)
(b 93
(k 0x2468fa6ea38de8b93693a5e8f09f4bdba59aac9193e759564db0ced)
(k 0x4d5563d04d8833d39a3a8a9fa0f4dd124e13ad1e99049e7a9f2b4991289f2649b25c1055a8f19c659c861ab49f09b9192675a3cda7d))))
(b 116
(k 0x25275154643ae2a93a33814e51723297a8e9388f8bd141edaaa38f793832c65c249c9d4552327c931ec9575d644c93a4891e3a8f6399eb1d)
(b 95
(b 181
(k 0xad39c5d1ec612641e9ea9aa8e2e91e4c9cc91226478eb55a14604d29a8929d)
(b 121
(k 0x274d3015048fa2e93d15191363493ec091e5584d9cc8211e8538cd50d)
(k 0xd393a6b3d45422a7b09473349a6a0a1a0dd559d7154f52349c13a8f47ce25ecd47b594644d52bcba3e8ba4e48a323293b45)))
(b 165
(k 0x11ecbb028ca72a4a6a4e9944ee92a08ea9a89cd6d3b52519504fac50692a6763883995b3b4c871115978e6a08da654d51e4f8972b4144e62ea3c992329f454fb59)
(b 179
(k 0x28e9d26559475351ec4ae8a26c9f9aa4647a149aa469b96ba3a727ba2e7d159baa2a9a8fd504f72468a2d72751e3a6b1524f9324885668abad253a5d)
(b 186
(k 0x4ecf43f5269ad15495049aaaaa0a931d06d2751e3e97a3d9224cd6456532489261266f13caf36d3a03298b391b5d6a90a4bae8aaeab29d3d51e272411dd591b49d1d68eb2d3e5d)
(k 0x11e95cbd3b51d0d6049ba8f1338497a8f1d)))))))
(b 99
(b 151
(b 142
(k 0x9147459e5e48a56aed1448ebb3d0378b4291b445124312445155f02268cb353f409a9b34aba4c8ee329229a851dfa2f4ad435cce3391659ab025d68a9fa7319)
(k 0x5747b1c4959367b8671bc7123c7f8b92b4649b93afc11ebf34a72399262b31545d2748d39aebac1dcd2489265daba0e6699e85291e32e1))
(b 121
(k 0x12a4997641bac10b879a4e62950649976e14d4399064d8ee9581be8a694a89720cbadd1194051e418f629cba07332a3d765152ad5)
(b 181
(k 0x174384ba6b9570b06b6bcd425ce1349229522e709cf19083095d66a8e6bb)
(b 201
(k 0x49dbaab17e11ebf939063d9564d89a946320d66f37616d73ac574912964e11f498c92ae11d673a2e37a6a19566bb)
(k 0xd55d8d7350bb49e928ca0224f3d465493f42acd64a97735c099449d01174956e849dd68f26576216dd464af404148e29ab549b6b81c6033d4e50d48cbb255c359)))))
(b 117
(b 151
(k 0x329324a922bf11e93a3eb726c1cd0a5b97e4992a4895e22691514ac94b1552448d0a528db3d41bac899365693e3b852e3e8f399267684fa0c992953f2fe7ae1)
(b 121
(k 0x9b6a9c24f09b9c94a4295f0109aa6daa429d64b94a95)
(k 0x5ba965ea291e12b011448f29465515aad72469a92a528a2080864824aa3c9aa16472024ad043292a733b49fac824e164894b2747d354668ae1)))
(b 108
(b 151
(k 0x3b4b73024891e4c8e212747a4c73368479f5139cbac478e64ca7ee10da4c8c5144994794a48a960b64184a709f4916192a136911c556dd)
(b 121
(k 0x40552691d4809c2405ba57a327d1c4bb)
(b 181
(k 0x1cebeeb08f49b844b92a2555641986dd2ecaf11e5494a4c922598fad5)
(k 0x55cd4202dd6b9d6288289aedd264bb9390b44c80c64bb2553970d6423e1687a324b8dd45d0b2bdae0a535a3d19255c2126eb3557745))))
(b 72
(b 198
(k 0x13b4a9eeab3acd520c272a920851e3a89b74af45ceb4ab1480a322f9b6e113b759c2bb04ee5e9b7583fcdf2f295ba5995e8f9c20eb959ff9130556e5)
(b 216
(b 151
(k 0xe65795649bad1f3848f0e647d134d8c62d91e49a2e7095edd)
(k 0x1aad751d594f53b44c4bdba6a88ba768f709d7014742b2d745e6a95a7697a3214355b74b73ae3a4f4d543d8147d2b4dcdb3ad193858a950af759564d9c2bb))
(b 181
(k 0x1133842df4b53c5d2b0e1899ba5797655d1c2dc73cbcbc50e6aaaab31f0419852a20cfa435324891f3748344caf4bd0b57)
(b 151
(k 0x9cb750b3ad2f135488fa5394a1daa0e1ca742889a64912ae731706124556aca271f)
(k 0x97cd53951d194dc91080c7e6a9eb84bb11f4650a4a91f45c3751f19629d618b1923f0b70922245774503ed16bea1a028c9475151714559315373866b13)))))
(k 0x3fa942cd76912dc0927d6e94a9725e2e842b747b3fcdb2cd56769aa1f47b174a52158a0c337cecdb26dc21aa992cce15d842e46599ce9b294dd2bce110b379662f9fe5daadca43))))))⟩⟩,
⟨⟨(b 106
(b 87
(b 166
(b 180
(k 0x699cdb51d07e93773baaceb8a76a9a265753b54dab314644767e14c9ba9a76a3a7226c591dc612a6bb3d)
(k 0x13b288ca8ca173503bb4e8eab947ada8627b579dcc4277351b94a7e8adcd662a0885a6c651dcdbaea33271614f5a64f49fada8627b3150db68c834cc2651dcd546677150d33f662aea6a72a3339))
(b 174
(k 0x4d5fe8cd1d5f46d2b1477fa568594b270c0ca68e8ca7a28f135b66a52cec4d885a6d3b4f66a6a82bd737fa6d5b59c9db568f31)
(b 178
(k 0x4dbc41b6574d92a3287137d1c6706f1a9e2839268f2164c63647a764fa3278a0ed5)
(k 0x49d1b4ad3f127a39e29aa7683b54ff4744c6368aa4e26b1d4553959d0b4ee0e12d274ad1941c3f67293a368aabb473c44ac7e37cfe26dd))))
(b 142
(b 77
(k 0x13572c558123d394a4a39ca47c9c4ea731b0fd4992b31)
(k 0xd33da0e9706f4d8a23a8ee9d1cc8b23c60aba528b21c99a6989b40ccd34c39294d29511d8388ec1c531ed1b23d3693a4413f87cc51d51d374ad273b889bf46947922a9))
(b 92
(k 0x49d0706f1959a388ea4a92717295130acc2d5266a5683a729aaa70f)
(b 82
(k 0x37c9cd50e24e927275074fc533546d378d552a7278c5d1b42c8c859db7434dcff45c12238dfe6a9fabb3b8aa16304a5184cd34c712443894a8c92230a6e4e25d274ec98a7aa2d9cfd2635d4e63703)
(k 0x27681c3d073353903d48a6271)))))
(b 126
(b 178
(b 99
(k 0x32cd53d575190bd2147b46d364adb48f41c5c70216851ce3719a922b0a327eb949ac744d8e25e9264890e2369b4f46f32c913d8b58ac5d24d1f45)
(b 98
(k 0x1014e5315142369ccecf627a9633a568fb54328f15b4e54d50aed28a28a7d369223a9e221c3937428a4d0a8f)
(k 0x5dc4c9e90e49a3cd50ae299da5d8a90e59e9b45b244b0a7a8547d1e11f451840be8e478e2851fc95245aa9f)))
(b 166
(b 99
(k 0x93a7f45565194f51d0e5388a632976359360f651245973513d93a8a8f94756d6148d435ad3b0d3598a9fa9ca375d)
(b 120
(k 0xf6389762da7c5acfe93a8e6d8871fc6716c779d9471ed454fe369b)
(k 0x1b6af27c5753e399763288da2a856054512639ce5371307b3f84292c91a667b4f8de8d9524989c9bd6b13c5767293a7c574f71b19d36d5)))
(b 184
(b 98
(k 0x12723c27dcb5952d1f3551d08f98ab30f0ac934de3fa7a8d9768ea621ed5924d2747b9c4f92725a7e8c9e313)
(k 0x564dd23c7b47d1301ed1ee74ea2657d1d3f08f4f83bb951d46d134e98654cdc4ea1e499224b932459525785768e9f23e268d823cf649a75cf27))
(b 142
(k 0x27c5661e23e9f49e0e8f11ec30a3c760e9da56aeaaeb39fa94a6e8f8a3bf53587825927478da7424d5226ef14f92e1e29f5ac2723c9346d3713)
(k 0x78c4d1f43c8784dc3d1b44d1f4f9cf3b09d43d7e49d4546d394cd19455594c51f07d7e836bc68aaca62137294d5194c50a9cc4d1d4f9cf47)))))
(b 116
(k 0x1c53a4da4e768f6bf03fc5d32478f6d50634c9823d8e64982ba7b4cb0c9d4d9a703)
(b 151
(b 134
(k 0x2726f2b48b46c49e06739163da924e49f49e2e8d9fc54d133fa2f1f42c4e4fe1267f428ce4c91e13a9cb748f49ca50ddb2a069d92785a14672d91540c30a2b1742c45e772723cde9b)
(b 142
(b 98
(k 0x1cc6f4ed0325c574b6288e2147acc1d3b4e5033788fa768d9a52e9d2144566e80a6a1928d8ca37d1e0e324af454aea8f1b9f9031949d25d3524c6f2667313)
(k 0x1169d44c650e793a2645a368ba92ab9fc8f13989a964bc7c1869923cde4a8938b67b23c8b1cd3ac112e398b64f842a9c5b49e2657877194c11cc7b59c1ecde712bd3b07))
(k 0x13a8992744c974ee3e7390744c6507b4d8fe4f91638a762ebf17e39a4e329868f926032d5e72851cc9aa2aae8a64889233a7e428e226a719c87b8da74428ca93a163db0d3703)))
(k 0x14d173c51f898f6399cebf24e08fa2c1c8b09ac063ea5ad68d82498e7e9b49e26abb740c68514cbd3c46f514674d97e39a4e3d835952dd0abcf4ca8e8519a83dc9ca519d1ba2a729b3053b03))))),
(b 168
(b 154
(b 83
(k 0x4b54b5653d4ad133b453e725fd573b53995a6e4c9ce798acb34812667b150e7388dd3352b39d0a568a2a9f2b51d134de2a4c81beae2d9247102d2049238b34991967b21)
(b 183
(k 0xa7ccd1326cbb42ce717ea3a3a859ee6893343216999323475d5654763e2b2b1dab388ad18336fa2b2c8f2389ce56932346c53dc99624cb3d)
(k 0x96a120bfaccad3d4cd378a9328e9545762289ab2a2826cad134dd398aa3a912f280a3a9eab2769ce28e5739cad15950d762b35)))
(b 142
(b 98
(k 0xe7571bc5b2b640c6c37abcad29e9f9462d8e6772be89a3653e4653a3e0b75f55ca759e564f)
(b 106
(k 0x2451d2b41fa6b4490249b44194894ac9ea71439689ea246590aba4895e99)
(k 0x53578e2328ee144714f5153e91b08d93d13752bc3289e2da3a9599a3bd6c688de538b42b64f4c90a38a2a4652b4551b169f4d747)))
(b 158
(b 106
(k 0xf73594e9bc548547c474f729e4269cf41dc9a9e8ca99)
(b 82
(k 0x11910a73c852d3b4bd4443781de9e574668e73a6e28e4f3decf1524244a328e97e2281bc9281314453e8cb3d)
(k 0xdeaf24c7708e9f67a448ca73a667b8af4e4f79b81f67b2d44caf4cc585123ec7428eb69d9ee56c641ddae9d84f2b4af669eea7c868e6b)))
(b 166
(k 0x11942d114544f4993bd1c28f1f4f4fa5fa5659ca1acf475d4994ae32e746c276b3a369bc65239ea3e09dcf68f1948d1b47e2af7)
(k 0x3c96c671fc731ec7b8fa9e8214f6779f4f72ae8e4cce722a9e9de06b3bd1dce4f9f413d5ba3956992fe6ecd)))))
(b 132
(b 154
(k 0x13545bfc1f5da2ee7ba86d508d1dc8bb8d3d3f47e4277c2c4fcee0a8b553fb8a3f0b90a4709)
(k 0x116ff13d44d19a3a6e0ef4755c7b4de368e9214fd5d53d1f8ab5446c51e7294a671350d2d55dfa95a468ea3288a2add))
(b 156
(b 158
(k 0xfb0b445190d38ea4ab8a06898fa25a7d8ca141f6328d9fe45a27390a39f60651d1145a6a5597f15)
(b 166
(k 0x9a9c56f464445a63e87bcd632852368fa3247d1946cfb392aea3a6e0fb1b3dcafb38ef15)
(k 0x28e7746d012228aace22cf75f95e42a971f44cff42c47e727ba7a9ba6680a168ea260e6ff4566a19a80c55134750942cfaeb)))
(b 180
(b 158
(k 0x355ee9b9ad3908193dee8e8ee539ec42a7a0d76f8aaacb18653b47d42a3227b5d4ec7d9c81f48fb3bde2a8b)
(b 166
(k 0x1adaa8c9264ca14dd2ac2bacd7b94e519331526c4653d3768e2baf75593739)
(k 0x4e4428fae75755753d154f4ed44509404a3932808a3a723d0abcf5468f93c16c7f9b95666a1459caba3a3f157bb54ff116959329b89ca8c9b2adfe8aa02dd)))
(b 177
(b 126
(k 0x479de5679bad1f42415b3ea86e74cd3b9ca8e9aaba5397f0352ced1439aa3e95a9e919169da960b7250acb124da5ae69f8fe1bcadd63554b4f51f5acbb2b4466dea5cae8ef7)
(k 0xb4ab34779a6f0b4051f2fcdd29673a066e84ccd6539ee55c2d234dd632fde6a3051c9f57818ab9ade62267d2652b3ddd6ad))
(k 0x9b91695b351303ece5468fbfca387eb9e7295a3e99c0d0b19a4c97e8ebac132eb2b66681a7e2229bb750b267035184f5ce81ce55d66c04f3))))))⟩,
⟨(b 165
(b 111
(b 162
(k 0xaf26e265334de3e6ea4b0943d2b052d4e3e8784ae970f86cc4a79374d5318f93671843d338147ca995a4b03)
(k 0x276c752c3d4f4cd5345d2b324af4dc4962edd05995a894dcaf25e9616aaca961e6486ea94c925c8f26666062aaea689065558ee47906a568c7d03))
(b 103
(b 166
(k 0x10f61b1d1f26a96a5254d0f95a4afb)
(b 171
(k 0x12955b2cb71ba999865ba64972669da928bab296aca2970d94c3c2ae4699a2e94855b146520d298f96ad1)
(k 0x12b03bb0d9654e571f4851110f63a5629f0f49521565f62628fb0cfb53c47cc2ab485a2c50d95b9ba16add364b74a61ed7)))
(k 0x63a5c375861f6b39890a4baacaf2d42570f599868fa230301ce6245abd668192ed70c756a1e819f6c521a999a27d898a12b3344a13ec9794894a5654becc32b53925e06c1)))
(b 137
(b 174
(b 115
(k 0x26239a46949f69595f0315e5694a4396e3b91ed710397a5298a666ea224da5697)
(k 0x98a6e06a29428991246acc972b4c71132b50628a5944d168898e429a24b822ca6639ba975a936117a290ad74456ea5))
(k 0xb0a62a525c23a99c44ab0654b95a82c4d7268ba503095c5cb7484ad22d2547d4a14b97a5650a3ea58e8106aba79ba57b0a95a962623aab274c92d44c60a8ea564dae606fb))
(b 193
(b 162
(b 111
(k 0x958e7134c51d40cd10e6a7a569292b4754fa59a28732cb72dea4ad29094da8887c0c8947525434e682878933134156e475a279)
(k 0xe71352cd132cb543caf21e39a0a95997032068698ac12568ea1e0c245a96ab234834acb78980f29989a0b5d81996a5))
(b 174
(k 0x4a5052b4c526ccb30cd131c13ad7949324bb04b72bc8290e688f299a3e579bab10616e92e6395a61a5209b688c221916b130c3760a5a9a28fa5d0e4682c5a259d44409ba5996e68c151f4a4f2a5)
(k 0x4b95f0547d114e91a0c989ccd625bba4a5)))
(b 200
(b 81
(b 162
(k 0xca8298665aacaf2d42570d40d0555942c112544a5665a9e08fb8ce6ab818992255eb12424850d584f15766296a528fa4a1a2f12661208590d3c89496260aba793d254a606a5)
(k 0xdd30cb734426562948f6479e29c9964b88faacc14a44bd1241a3ea56898709042a9566162836891e8192e08545a94976e8c11666196ea532c972be0b0f))
(b 162
(k 0x21b2f43d6153c10665b1897a955657878932a51ed29a7c242ad4a58852aacaf2e69f130a52bd525590a256ab2bc9e3f98703)
(k 0x47c29562449f22df2f20d0d4a51716f52c7e1274b44172932be0a0e68322d6647830986a52bc5b1cd8e12ea52cc7cac50d35cc1475ba0a563a5cb33e5a30f)))
(b 174
(k 0x972a4b30673e4f24b98e41a94425662652eb935c19c8531d4a22c9b31e1a39897becc7818a522c7313d5e09bbaa22a5688d131d113752eb1)
(k 0x2742c31d528b1a955352d0d4ec295131f849f2d12e4e925e26ca52649d216063791d40c612567b98645a94d12752f4255626f134bd1d4c42ea8331e066ea9e68cad62fb)))))),
⟨(b 174
(b 106
(b 71
(k 0x2368740419cf22d9dd0b28c7fa2ca912b839a28da164ad1b819ae4f)
(k 0xee792bc5f1a4713440f2734090a57a9ca321c1e50a2c90e5495ecd22c1e48a409363891657a4489a566a9a284a161ddae8d83bcad1946e064f))
(b 126
(k 0x2327388d93e3bcdc534adba5b04ad324f46d4b7392b46d1352dba9da0e6b135739468090e9da2c0a64f478a5d0cee45813eb3434d5299595a4f95eeb)
(b 136
(k 0x1034a66eafa765b0af4ca5253a66958ca83a763b93b6a94b46d214a52f4ad3b41dba6b032cd52b1ddba57a168b)
(k 0x16ceb21d3b1014da568cc4c21d368c84666b81435514f44aeb27ed7426e6a8c946af9d7393cc0c8b042cee0651916758aba363baea9b23c3ca9c7d22c75a264e6064f03cc4eb288ae22e995bac5))))
(b 168
(b 154
(k 0x11d011543598e935899e4e71ad0123a39c779a93e568ad809eecd2650923aae95673aec5666a9ca7a28f154e43ca733d39d1d3e8134ee911945d1e4590adac944e7266bae5)
(b 142
(b 106
(k 0x1c4650f29a9cb7728c9a9ca95d748ea32358ca9da363b8aeb965743)
(b 98
(k 0x2b546d70ee9d9fa579e44f14739a568da76b38378ec4f48d1b4eeaee5)
(k 0xa6a18771f4af8c9460fa4f39d2b1951b0fa7705a3eabc51245ca35d35565451452b39c6f475090a193c77478fa9d8de2fb34d747)))
(k 0x15e3e358f69f9ce07b7e93e37a7ae5264a3a36afa6a97b9cbb2ae6ecd26c35c9bab8f6144c38e666cecd744d092666e5dd374055f46556d5)))
(b 180
(b 166
(k 0x272729f53b3f55550cab07b72946559363cd74a9)
(b 142
(k 0x9b05b95936abb140faa39b93655d16d7119a28a3d2d2f1fa2ecdc8773a26cd2268aaac47929215153f4289235d2d956e5)
(k 0x17759d47464475161cb474752f4ee6e8ab9c3955d9ba5297a7619a7d2ad3b1372db951d7bb549b36cff)))
(b 177
(b 126
(k 0x11f5744c0d757aeae68ca8e559770347c8fa5e22d5d1aeae4ed494d4e54ad5d50ca32b4bba3bdc51cfa47a6613595a675902cd66569aa46e5aea26eb)
(k 0xb6689eedd2ecd72b4e705db45ca55bac1ad3f569763fa6703))
(b 171
(k 0x206dd091b75473f3ac7f9aa75d2d1f4bc8b2a53309e9ba7ea38accfe0699a5e8fa26252bb1cd3952dd6cd12f559ba72a76d1)
(k 0x54576eb5751f4ecdd44c376466ba5e8fa768989fd7497bdd334acd7047abb5991bad1f66c0503)))))),
(b 168
(b 112
(k 0x1944d91919556a5ab275902899da8e9049d1398993a769f411b55b765afd)
(b 118
(k 0x6ebf49d4e451d3aa0a6f15474335598a9fa8e9741b49d3347f8a8823e9da7ec0c0ca9196847b74d13384fb759a4f4dd3455d12d3889a914cd3b11)
(k 0x2065699a39b84d139d0b28cf33ac445d64e91b819fa7995a66aac75a064d8c6419460de9d39d9a7eaec4b6228fa3a09ea15372acd2cd038c0d3a9113d669f49b8a9fa68abcdd)))
(b 177
(b 166
(b 213
(k 0x77abce65d95b3d19a8daac335765f9669d3840853fb854e579565195a06d3ea9c8528cad4d93a0eeaf1f4a728d9ac3)
(k 0x12f565314451f0735795a8895646ab232e1459a825698e5fa6231c9b4fd31385867d026abd674ea5e3e8c68986549c73a6c7b3858691))
(k 0x2bcef13f274ab194af0715d93a57a444188bccbf2cc1757e46851cde4893e4994e568fa9d2fc2be5e8ca56c306937a8e49922ab66966f7))
(b 180
(k 0x4d9770b1febaa7a8899a116ab798ab819da4eacce1)
(b 156
(k 0xaf96b1e930b3b4ff076c5e4b033cccd042cf4c31a6071913d6389cc0d51b8b2e3cc75195754e46da4a5a2fd2218f0323d134bebb11)
(k 0x25e93a22a8a9699a7e8b842e5e8ea4eab7fa4673b1c0c64dd1e5a73c0d1f2eccd)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x800022000300000080000000000000000000000000, 0x40000000000000000000000000080800408c8808880000000000000000000000000000) ∧
ClosedState 279 (0x8000022000300080000000000000000000000000000, 0x40000000000000000000000000008080c08c8008000000800000000000000000000000)) ∧
(ClosedState 279 (0xa2000300000000000000000000000000000000, 0x40000000000000000000000000000000408c8808880088880000000000000000000000) ∧
ClosedState 279 (0x22000300800000000000000000000000000000, 0x40000000000000000000080800000808408c8808080008080000000000000000000000))) ∧
((ClosedState 279 (0xa2000300000008000000000000000000000000, 0x40000000000000000000000000008000408c8808890080000000000000000000000000) ∧
ClosedState 279 (0x800420100300000000000000000000000000000000, 0x40000000000000000000000000080808428c8008000000000000000000000000000000)) ∧
(ClosedState 279 (0x22000300000080000000000000000000000000, 0x40000000000000000000000000088880408c8808880000000000000000000000000000) ∧
ClosedState 279 (0x8000000000022000300800000000000000000000000000000, 0x40000000000000000000000800000808408c8808080008000000000000000000000000)))) ∧
(((ClosedState 279 (0x8022000300000000800000000000000000000000, 0x40000000000000000000000000000008408c8808880088000000000000000000000000) ∧
ClosedState 279 (0x2000000a2000300080000000000000000000000000000, 0x40000000000000000000000000088080408c8008000000000000000000000000000000)) ∧
(ClosedState 279 (0x8000022000300000082000000000000000000000000, 0x40000000000000000000000000008020408c8808a80000000000000000000000000000) ∧
ClosedState 279 (0x800022000300000008000000000000000000000000, 0x40000000000000000000000000000000408c880ac90080000000000000000000000000))) ∧
((ClosedState 279 (0x22000b01000080000000000000000000000000, 0x40000000000000000000000000000000408c8008880000000000000000000000000000) ∧
ClosedState 279 (0xc20100300000000000000000000000000000000, 0x40000000000000000000000000000000428c8008000000000000000000000000000000)) ∧
(ClosedState 279 (0x8000000022000b00000002000000000000000000000000, 0x40000000000000000000000000000000408c8008880080800000000000000000000000) ∧
(ClosedState 279 (0x22000b00040080000000000000000000000000, 0x40000000000000000000000000000000408c8009880000000000000000000000000000) ∧
ClosedState 279 (0x80000000022000300800008000000000000000000000000, 0x40000000000000000000000000008000408c8008080000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 99
(b 121
(b 65
(b 168
(k 0x1198bafcab3848ea8c4f692aac8412727a66cbd65699e8f73ac5b67abec5d2f4ee93010e57590a12b1593dba479aa2e8f751a1f45)
(k 0x9b36cdd525213ac293276e97a7394642818653a4c9c8575c0440ea2acb1a86aaacba8a2aa430f))
(k 0x1035e54946413dcb07174a343c292e1268ca2924d6ea1e51c0420f69525060214660edd04193707a2b44a3328eb3e9e423c851f49e1f465358ea24ed52e90ea9))
(b 151
(b 168
(b 118
(k 0x41a446d28b192b27d1e44caeaa293545559516326527c95a669da3aaaaba25e9b4ae8a7392f45511475279e93d20d155163259)
(k 0x3ac9b24ca30b69d95675acd692b42b259498f655832a447b1f4a76eb0c9a8fa8c8b28aa3a8fa2eaf))
(b 177
(k 0x5f9a6b2651f4592bc5f86ec4d032f4b28d95e40a6c4b8ca12b68a66bc9657e3b89a26697195865595a578faeb1aa32a3e758fab3)
(k 0x2fc1de225ea8a445458cc9c49d699ea468ba6a8fc04b32069da22ae97a8f95d40d671b)))
(b 81
(k 0xeb2ac758fe4db8449db63f9d7031be3f83fa645d26c6739c7b8394668afc87a06518d783a928e9a2b3)
(b 181
(k 0xd72ac1494bc9dd681a8685a6a8c9be51b0c839aeb31325184cc64ab28e0e5492e107036f9a2bf)
(b 71
(k 0x15161b84d75b4b337d0105970854cf606a4a6aa2922599ae40d7a49ce1514972ad7f191156e8174b2e140c9326ca32a586349960fef740c972ac83a8c40d56df5f88a93651c0d0722ae13ad7b59)
(b 201
(k 0x5797e8796656b5c972a4eb17a618ba43952e108c8d5023491921cb2659466faac5257e7095612eeb26d1920e6d9d6075564f1ba70937492ccb212e55b0d5229)
(b 211
(b 41
(k 0x38424e7f6b92e838de2e9c2992ac455ae559a4a8a0e6f883cf64e176428c85e954eb384ab1af492ce2a59)
(k 0x87a2a810bf6b90e4b95e2020aa04695593449d327081e8a8367d17421e6b49dae4392e7585197edd2f5c20eeb328d5659))
(k 0x3bbad6944d1912eb4c0c4ecbd2fe029395a2e946e1))))))))
(b 179
(b 183
(b 201
(k 0xab85b743770eb5a6b3b64c09b9d83c5c6e9428f86e9fd1f6b98e41d2745cd51f4c71a23f94661a4e4590b1f628c3564518951f45d83a4e42b15c2f7)
(b 121
(k 0x9dc4c24ea95d51facaa2f73c50f41c7ba2e93aaea3a161ba5d31d2745cd59da1f3d1634ef5f35)
(b 211
(k 0x6bb0b1f44c16f3b44d7532b8423ed77ba268382dcc32f67656bddc31543d0b08b47cbd4fc7934dea73a2735)
(k 0x11521e5ba0e8db5cc730a236f7a8ae25fac2e1226d1b0a9d8b8a268ba4ed713bb8b12a4b845467691a2e55a27939e9074ed139a9e415193bdd01c9a2e20ed79aa26a1))))
(b 159
(b 166
(k 0x13f0b3408db9face9dcf527515514d446d664b96e6d86db1cb356aaca8a4e8793d8d95ad513b4f55949d374551d28545a98c9d15599594555e6ac3)
(b 146
(b 196
(k 0x9fc1cab46c8b0796a9a2b72b5130a4c053db6a268aaf4b6a8a9aac68a88db74bf47e92c3)
(k 0x14783a36ab10f629e28db7487237230db51a3e9a8b5a3651b0cbf2dcad1e6924f45e95b3548d1d83bdca497e4f95a5e98f17))
(b 142
(k 0x454ab083967759aa76a8a8a93a3657b5c838939fd0b0f29fc1e8a2367f2b47926c8b2ae76c5)
(k 0x2768b97e5e91e0c59ac5cab2cd0b2b455b0eb196656cecbd46daa6dc1cc7051556a8c763e18b372ad5151d1b6aa269e83fa3cc704d54aad134f64ef7))))
(b 207
(b 166
(b 177
(k 0xf62909161a84236b72f4c3594b331ea6277935667e65)
(k 0xc306554a4e979b612f30f2662d96570f032cbdb69dace0656196f931aa97b16ca282c33555f5ad3b59567a2831cb732acf93514c59ec6d1d))
(k 0x1ef0139cd523e97a0291a6e4ba1636d3b87a66d75142b255bde2a62a1f270a94fe767ba3e8a8314b79799431cf262aac10f5397a464fd2f526767bb0cd55163685a4ee137d1d))
(b 75
(b 201
(k 0x47e365b8b668bdd0b45c4fd869389f9eec3709ae8f96e6ac1d0f44c26d869fa4e24ebd6f95247d2b2aca94fd3b44e3703)
(b 165
(k 0x2f67697b845055640a9279595932da5e98e65107a4aca6e95663a8483a1e899be5697a6389daf4b7194c72b5c359)
(b 177
(k 0x24ef709fc0e7a9aa276d2caa4a843856e5f9565698e7396b4fc39e7e6f95b3b47c9f81d6483a06cb93b41d9d9ea3e206e7384dd3dc979aa70b4d1f0bd70c1eb2e5)
(k 0x41d4946cf11c281ab22931b4cc939c25bc1cbd31dcb3d03ccf5c2a4942ac827e659ec6ca15660627b039385953688cf51f4cd3527e5ea2e55845e96abcd5655f96e8fc1dcb75))))
(b 87
(b 201
(k 0x2f53f44c7b92b30d3b44d3d81c6d0b1ba9d9b70f45c2f5c25b9356ea7e87a7707)
(b 197
(k 0x55c0c46d869da0e5eb84ba9b6b48e1839e51d2368aa0e5e98e59b9420e591ca1e0e461baa22cb952c5)
(k 0x107061cfdc28982ecfe2a62a3a236e144cdf40d1d0e17b98b07bad044460699855b95133860e40c2dcc341d1316aca6fb962b35)))
(b 63
(b 201
(k 0x1273850b24e8ac0d170ddb595e5fa3e9f9ab0744d0f)
(b 177
(k 0x5056d0b77ba1e81a2615b4970d647b9c281a26a120e12763bdd073851f40d3facac2e5)
(k 0x2d73d72a3b270709ab4972c6c1bac344d175b5ca6b8e18e9ab07070c6d3f4cd134767a72a4e2831d3752735cd544d5983dd40f2d75f9863280ff3f40afc6514997a76acb0dc301)))
(b 51
(b 219
(b 168
(k 0x2ad2735d47314b324ca34dc8f30c4fd56569862767f5fb8449eca081728f33b5667aa2b74aca8ad5)
(k 0x15b3b4f5454ac40c79b1a2e5ec9d334fc6a986579561cec3456068598edf25ea2a760e13fb9593a4a231b))
(k 0x18aa0c0ce15b45b6070f52cdf3951d52413f6e9c2e59aa7b072262932f70a3e87c049aa0e87a3eb38e57098ea4c5413d54c0e366f86ecd51747e0e89a1f45))
(k 0x1031b37cad1141a9423598e22cdd2b51e5190261072b8ab28e89eb74bf3560e7928a515493c91b374c72a58a41e3a7d11611e9d9073d514a18da3a0c348b95be276a4b0cb334cf25d))))))))
(b 203
(b 75
(b 151
(b 168
(k 0x97a3c247759fa5e0599ec6d8748dbac32224d9ce8dadd1f0174ce8f8ba4e95a3e3c9bebf)
(k 0x1aac34ccbf47c22eab47d0b49d8e709ba47d7e1fe85cbd1f5bc0438497345272badd2ad8613d97b84e73556f1b))
(b 146
(k 0x21c796142168da96b7b995646d865f9942f6026190e85a369b06eb0e4e8d8f28583cc9d1b42d012f4cb3d07d3d64ed5)
(k 0x4bcbf0f25e91e95bacdf37414b75cae027aa2e8d8656f9aa65829a0cc32fc9b32c8f3748d9eec7354df93aac4060e6a880c7c8745d6e569bad7)))
(b 106
k0
(b 83
(b 183
(k 0x136bd474e73542f60ed737431ceb858f20f7acc9d3b4f602c51276197e3c95a5e98a25f733dc9b2847945d3d80b84df)
(b 159
(k 0x6ab5c3dd865f95a438f28bb850b)
(b 51
(k 0x59cbcbf2f4ad08db860272a4e568c751a3c315d67298e8a946247070a37bc6d1f70b0cdf05e9e4a383870c2cc549e36439bed5)
(k 0x474d70938c33d80b14df2847911d2864e46dc2c3079629c28a9bed5))))
(b 134
(k 0x16e83b5d1b49c22cca3c96e8db84df15d2dc6332cb38da66e5236519168392ec5)
(b 120
(k 0x75b1d1f1d61ba8b1d4872dc792bcc793a8422cee509ce5790e51b141fe365f91d75aa26f98ee5083bae7e0ef2741dba51a5e37477164991e4a18da3ee1)
(k 0x8fb5d1d314c737ceb0eee139c809c25997e63880adea26288d8f245b84a135c3ae4e8e851bdceb42d1f4bdc273adc2a51651b14b3909940e132b1d52839ce599d6394629ce8b3857e659be8f))))))
(b 211
(b 75
(b 120
(b 151
(k 0x10b445330eb89ad2baa8a88c1c34dee739ba70a7e83a2212f33d4c5922c25e9b32af5d715)
(k 0xd37598e5f9368990e7bc9c26c6b42e623ca0e6faac559274bcf2285ea8a826d323dc9d156fc0c17b3b358554544ecce650f50ee1))
(b 117
(k 0x83afce143c42d6e16ef71ca1cbad118a881cec87878e544cbf839be6524e041cada28089b20e0e56916e5759ae878878e4e524e9ec1dc26fa3c45606d5)
(b 114
(k 0x81c3d151ed0722a509163cb452b09ab1dc21ee8fc550b40dca3c9ae22ae51e54281103394e78aa1683b5425715759327ba16819aa87823e678aa1e651d72b355a2ab)
(b 118
(k 0x1ca80bad3339d133dcf540ce108a954fe4b82ebacff2ad1345c9c80a267f9ce6ba06156eb3cc3c44cce4bd133453d394f2739c26ac1c49dca50895c1d0f40d56df)
(k 0x3ac04170cf55a0ff4bc05034ac386028590e3cc3c43dfedf55b1d1341cd5)))))
(b 183
(k 0x276eb37432b84c735415ae11e98a1c2415e84b854f21d1464b826dc2c325ca33385098ac32fcb3458c72ccdd30cf23906abdd8a0cac72fcd52b5c273aa4df)
(b 159
(k 0x45c3cc744c61c0cbd08b2b5865eb847907baf5c2818f259a16d5)
(k 0x48cdf0eb95a3e8e891cf5c30740cc718e75a8a709be5697b0f0c73ad8659952709aa2a55a5ec5462a266fa02206df474c7314bd93875a84e141d03206df2f62b69))))
(b 134
(k 0x51d151b42cdf48445dea81a166fcc4206bd4da0e75966699e42664e6995259c74938861530b8d8fe4597ac5)
(b 120
(k 0xaf31cbf50c9d133741079d9533d505ba4d97ec5097cf531808758a73d2fe4e8e946e123a26ca34f4e18d86fa862b03)
(k 0x75b45170eb5e95a5798f2746d0337c051aa67ac77084ee2e95c04072dd54c6ce711b6e97f07629be8f0a32b5c209b6fa3a975f95e599ae26d4281))))))),
(b 103
(b 157
(b 144
(k 0x1371f1bc9704dc4d2edd40c47b54af0594b9164891247952ab)
(b 179
(b 71
(k 0xa908f39cc327afc9315673c0cdb10f4ba96dd025e5d2cb6c872652e4586754b84d5)
(k 0x2a2e110499045aac9b25c2a3f984912247d154a90618ea5a16e591f43bc8955986e21b4a90d5b2a2a6115662112ab384db1fca9a88b416e55208fa548e135481a564daad131f4c375))
(k 0x156ef30ce125c3ad2e5b9aa12e65818a93ae1f510c325d9e6a8c36042a61eab22ce11c275d44d53296e044b0e3a479c6eb23ee12bc83b552fa4844b846d1f4af40cd51de819866a996630b)))
(b 117
(b 71
(k 0x1038fa6d433541fe066d93622c971fc4f21dd72709b819ba61a1e6a9165b90e70c641d6709ac8b4b96e43cdd3ace106f4b8f643c0d366ac2c21e9b384879c2eb1fd2e38d2b3856f01)
(b 83
(k 0xeb09775a3d0740c385014d97ee33742069b62820bac7f38442e065fa6d2ec310762906458b6d5)
(k 0x1d61650726c4193d841a9d62e8b2384d5858698090f491de70a0e5b9ba6a85930c9b1b52f08383b546181c6531)))
(b 97
(b 71
(b 114
(k 0x22480a3293a2ea3aa222616e310121e3e8aa8635a4e26e172f)
(k 0x38ceea970820c3d364399cbf49cdf09b5499e7097e939bac324e1ac7b6e9066da0611f80904db41dc21ad0b18c8321d1575a5c3849b8f854c049b6e96625f0138cef12f0b44dd68b))
(b 99
(k 0x2fc175ae8925ce13ac1d65d418d6379c235)
(k 0x49dd71f38449c976e97e839de09793975d68f1273f97e45a1e4992e1072725dd6216ef22d017085d4043d0a4871046f42ce125d6ee3126458fa709271ec631b52e3796ec3)))
(b 177
(k 0xca595ba3a3e997033fc85bac5f9de8f37c619967fa8e939d65fa56dd0c34d9165796e8b91e6e8eb6a9c6e7)
(b 67
(k 0x1d74156d4747d651277597e6ab9cdf42c385d615271adcd559880cbc1955293a744ba06c3355ba1ba6ad2d272dc23dba5baa44592e329065496e30badcf51)
(b 207
(b 47
(k 0x22ca90bf4796e6ab9c6103acef27aae161130f40c913556eb30c3859168ca026f84accf0b49cdf20d52dd)
(k 0x65bace102ca5dd657a063096e6ab9ca904c51f30a24695584be1e8fadc9d1fcd532acc2acc210ba5a4e8b37eee0a985a2454a3c9b37d1920e1e1643097e458826532d2edd))
(k 0x404e749ceb055c3cd559887aac2266283b852b47c2cdf06b879fa838ab6fa3221ea918602dd)))))))
(b 191
(b 71
(b 97
(b 114
(k 0x7e9ac411038a966738e749cfd545c68721e5997a97870cbe3ea8c04555c61c3514bd01a488281807954136e3b2a5e819046930ee238dfb0b)
(b 126
(k 0x12f0e34d8fa61c65133f54349ceb0eb78936719c2599fabb1ce619bab8a26979c301)
(b 154
(k 0x10b2a4bb49c49e1aa4885a1e93a6dc68b08286a5c10378aed014d92643a4ec3)
(k 0x10b39bbc0e77177b0e068ba4e9b04bcbd1b49e027898681b7442d16538c22032f48cf139a060830b4b824ecb0b40cc33c4bb54a4ee1))))
(b 105
(b 157
(k 0x3599d0b524759c2b8916a4aecdd3f423c5a0d8e27ea0622a26df)
(k 0xe1b89ba7ec2cb32ece703f6067fa0297925ba73a1a759012ed67510709be87b773a5d81c24149dc48b52551859c4a39d66ea062ed66738e315))
(b 98
(b 117
(k 0x81c652725a21f033be1678acaa4a4e40d0b376027d)
(k 0x2e24b9fb0b49c979ce4796642cb34057d5954924d442cb0b1ba85c04df21751449c437516308188c2b88b46944903374eb49cfb15030c35764688d6f92e85825e1643dc539524faf1))
(k 0x598e28aaa23857a0fae1789be40d0137cf16ea9c08b30892b3069d44d638a02dd4488f234eb40e2a10ba48c22d37c97235e2ab))))
(b 79
(b 117
(k 0x8595e7d)
(b 157
(k 0x479f56d5442177120aa2a49beed085b852d3f512104872dadf2a4fa49)
(k 0x7d2ac974ac082974d95ae12a26aa723092eb29528187d354fd23ce35452752492e71133aeca9483ea5355545753852b85811a54d1c977ed95516fa062a30d525715d602dd)))
(b 63
(b 97
(b 116
(k 0x126eb479da708de818fe71986350cda5a4e619524122661a068a9c271)
(b 53
(k 0x40cef2dc71a0ceb30c71a0697a8e78b343e84bc8f71399248c9ce85839b74de2e30b334466e2b771dd4071605c278dc616ed)
(k 0x39a6cc349d4b39c384e23bd366e95e1172b1c63ea6caf23c2d8081795f718c93c30ccb2dc831483a256cd404e142cf13b4cb39ce2871d681a1640519899ce52d2726d157188cb84b75451549dda6b)))
(b 105
(k 0x4d9ce7d22c9313e41aa220a02dd0e67696e6aacc24ea2898e659a5e789da71147779ba75880b74e73ae1e6a9e21ba73b34d53c4eb3e8ed3c471405c28f)
(b 93
(k 0x26c49d4b389aae716eb33b475966779ce81c54544b74d9866aa2a16e414b57d455daf1)
(k 0x11e412bc6fa1652de2599ce8c8cd1262a9f4041c27120a323c5be43a4e309198aa029b01cde2939f4a23499632e2a30a34b7))))
(b 97
(b 163
(k 0x49dbb1339cbb10b5ba4e5f976e3)
(k 0x38d55155d447e0285847e0285c0c4b51d865d9e2464b29b6469670b455da09b5e9f4246164199a4b88326cc2412edc7711e280aea21cbb49ce13758619af1184971cd1549dc70d))
(b 93
(k 0xe31ec7125687830aad15438715da32b31da43af4df0e296aca03099c829b2b47d2bc5a555daf1)
(b 83
(k 0xa92cc6b21c970d527105190937ea023556671ca4e70a9209c42cc6b25c87249be69c546a92e7e84db54976f90e5495af10e34d84992f710209cee293a2a9b858972e24b8e69b2b602bd)
(b 117
k0
(b 89
(b 112
(k 0xe70b1fcad22ca9464bb40440ce2789d68ac34405512b61e458d538d6e54976fd)
(k 0x4047b0e65794e568718696e4b952f11a529454d30fd0d552b88f686a0242cdf67cbac04e294855c0c67d516fa0281bf4928a9e2dd))
(k 0x93291b48690e4d882116dd7e9ce7110b434a91aa34d3)))))))))
(b 79
(b 207
(b 142
(k 0x4354923cfd1ab0306a678ca959fa12747bae930b3c4524ba62a0691c044adfa6991e4899e51d013c692df)
(b 152
(k 0x33493a968785d59dd69d40c758a95fa1e48b0c47d2766845a0c972fdd6e30379c64e2c9124f8c24d832c354954922d5)
(k 0x18ad54bc931bc972ad2b43cfd034994e15c4914e8827eaf5032a41532b81855aa4914361ea4891aedd613e4da4495a9286aa5c2f1)))
(b 172
k0
(b 215
(b 157
(k 0x14781a5e8b9d615b4323dc245aec2733737a5645854bf4914768e1364108f46bf61edf)
(k 0x11d7590e6fa744a5faa1b54c343c435163f58d4a59a578459c45d4a5ab2707141cebb2a521d78d2e8824ece71390d50f4a471b2bf51d175036fb740717e9d648c9d3abd))
(k 0x12b3ad0306586c04a5a3e839c623cc338e4e32b9c4b92232af4ed))))
(b 71
(b 207
(b 97
(b 163
(k 0x66c7d0e93b8cdf42c6fa16dd)
(b 173
(k 0xef47ce14fd3751ced48cbb405273fcdd22a4b93a939ba5b9db0311561a1e28f1593a3a7696eeb)
(b 203
(k 0x1c6ef0ff4063e6ecbd4748d273b4f11018f9da919e2e104bd0eef8fa468a92e9989738c9b2de4eeb)
(b 223
(k 0x2cc9d3ac8b2dc40dc275aa4971038f86138c85adc80a16734d8e22071f549041d683549de6f88fb8cdd3ad166192b42ceb40423dc281c64e622a8fa06871c56e55)
(k 0x4bd9aef0e65b9864bc0cdd0bb9191f71a16eb1c26ea4e8f88fb85d61c2872ee7e3bcf140e5655)))))
(b 105
(b 92
(k 0x42dda739ba2ea2c6f3c437dfa859da73c3c554f143e166ea028fb842ab2745a1669a3aeb)
(k 0x10f385034345d3ac3c506378832dc8b2ecbf38849b35492eb9c80a06359d65d9aab3045927011a9be06f6fb4c931dc411a47f9be95a2c7f24881b4d0d2e9e2dd))
(b 99
(b 163
(k 0x43d0b11f49d9a5fa06e74bc47e02958878fe6b93966dd)
(b 133
(k 0x10f39acc9749c174ff44a1613b8ca5d274ae06dd)
(b 173
(k 0x77c7c8f3ac24f4781a1e49d0f51dd6e738449cd52e8d6dd)
(k 0xcd08f8e9c2eb37cdd10b3990b3889239e4e25e76b34dd3ae2a5540c75871c7ceb5e9236e9664ec7347ceb07377acc97b8885af54739cdd48cb32468ea8e93bae9269))))
(k 0x11f599c21c30137dbaa71d6379263d8928188f125ba25eb71c51512566524fd4bde29b12e7ea4e8091e8a9d63d8e209e18c2d1b10c49334376028b5988dbf5493ade2ab))))
(b 97
(k 0x8ccbd0351c21b2f81a2e75a4f150c38c91981a2675a4e7ec7c8199a939d6e712f7ea3253c99c3571524e746602dd)
(k 0x2cc20ee18c8ef40d27404e34d96675af4df1ceb2873a6c971f54349e2a2ea2413386c04e21476fbbe2aa9)))
(b 97
(k 0x77a1d2737d012ec4663e7e9ce80a2e405ba708455763575a3c6ea0675a0e70a325bb0ced)
(k 0x202479c549464ed04da3dde819ba11f272ed1938dce76a448092937d01465ba4d8356ca9f26d297388cbbd038a9da7d))))))⟩,
⟨(b 83
(b 97
(b 112
(b 154
(k 0x1014247907347a2684bbc0d4e681926ad0a5bde2a77a1281b3423e3a079919cc8ec4e7284915123a4cb4ad768671e44f563a4afa8eaaab8af2849cd392b44f53e56a8e95b364307)
(b 122
(k 0x85bbcad3fc8540d09)
(b 98
(k 0x3f4aad12b51f3fcbf08da8c4f2b47947d572fe8faae734fdbb0742cef11941ce6899aa84a7e5195b03)
(k 0x39b55071136e9aaa33bc0f2ef46e7a42d15051e428e9e67a0df2196a7e8ac1c89c6de6848a346d37204279cc7f6e95a10b1b2b5aa46d034e4fd485373bd0142413ce66e90a37c1d9a6b))))
(b 110
(b 126
(b 166
(k 0x12773b0cd547c47dde83cf46190756c97bbcd527c826f8c35cd474c55d055acb567715)
(b 76
(k 0x10963a7b233cc0e7273ad3f45d2f19e2af722eef093bdd058a9aa7e9e677b9c51d378a9864853d49dce8ba5f07)
(k 0x83a7d2f5acd545d4712137d3e23e9f839e673c8c15927e4ef78a9de27a9f3ad4739e0e81)))
(b 168
(k 0x13d3b49144d2128c899e48525c819d6731033764e3d93639d2d42ced4541ce92829ba8a923091edd6c3)
(b 154
(k 0x1039c8859cd5b4e5214bcff44d1540c9784b0c0e70b84a2a8ba062b66f9392e89ab442d8639a06ef)
(b 98
(k 0x73b5439c9e8ac0d1f45cdd35c6f)
(k 0x3992cc71eca30df39863b0c73206618e67928e5a6312e538e63d922455aa1be793bc978f94613d3cb1c1ccf2e71ec9125c5328c5264e8b8f6cb0f2d5969c449cf23392e9f94668893bfe12d3)))))
(b 108
(b 122
(k 0x19ac309c42c9f908c6769e63b8918e6eb49cf3619bc8f026cdf016e9c27984f1cca131a325182b8d6218c6809d71566a04464ed49d019e8cd455194b44f49ca326d8703)
(b 120
(b 154
(k 0x1cc9ca0684b34771e4d53844f60e70a9e658ee6a9bc456b63c83c8ed4f26e0e93)
(k 0x126dd39d0b51ca3039d262bc9cb39ee73c0cef669ec6335422acd28e0691a0e9b15983a8e79a2609b36c551b81a12e1))
(k 0x3f4f3048526e185c1d133fd0912684a166aa2694bac839cf03)))
(b 118
(b 102
(k 0x44cf749d4741cf327c1ff3d8f9a60f2731960e6199a5d0794fc0c93)
(k 0x3cd868fd654722e25b7c9b07b6192e39c0c9308f8b9de81986cd13b5ad47709363c92681c1c1d684a5cca4d8aa22a33a6d0725c24e3a68a02796185d1c4498e2791441b0794f9265518ce6a1))
(k 0xf763cbcd526c3362a84a36aba0e1df1531d0b28d074dc0cf30aec55017ba122775d818aca926510396a8e82a66899a3192d691a063ccf60ee1)))))
(b 101
(b 112
(k 0xad03f4ca5b1cdba425d6689de56c4cf331c0e69cc55094a479215d69fa3651c842b6028488abdd13425a2998a33754726d031ee36d5)
(b 118
(b 120
(k 0x638aa56979c51912575a3a8c9748aa268c9e695b752928c0f2eb4bd2984a0a8ca2ad1)
(k 0x4551348c1c8b1073c9d6d13bc1760e4b916779ea90883a5cef344a34262a650175beff8f9de1ce7b8388cb762675883bad133dd27909cc137036f884a7dba1278fa2aeb44cf53dda2d5))
(b 120
(k 0x454a721273a0e99a528590a8294e68b1420e539c5ba4d9d69f28c8710b31c83b44ef5794693)
(k 0x6f98c710f364871484a326c485d6c740a26ad3543ac7390a0e389a61d936898ad25cdf484a32424595a564aa4dc54d13d50237daaaf))))
(b 121
(k 0x23c39a5a669663ca36908795960ea7040b752647841dbb3d66ab40cd63a7290a9cc25f84a4b95e2a9749b09cb74733bc8dc0cd54d99a1079ca42779be3909b839be4f93c7b3355e85)
(k 0x5d3fd034a44247b1d4e2429a24f9093748516cd13d4ba4099aaf071859463d90264ab4424f5949de81a0e228acc94d540c4541c79a0f213d4e220edd354eb3350a4087ac4d3541d1d4a4a2c24bab3))))
(b 117
(b 155
(b 112
(k 0x232ef4dc9086f1214fa0c91194cd83a06eb1328ca3699a2a7799a45bccfd)
(b 100
(k 0x5d9ea767ba3688a6ecd23682a163356b48c73071288ba9383b84ff1054ae4e68a22247053344aebb11174578ba499372183bac4b63699a4f03)
(k 0x26c46dc27790726d213f42370541e2e77a06cd5392e28e8a9bc20bbcfd37cd157a4c70a064883298c70c84f75b9fa0559ea5b07444fd0639ea2a2e89a6f9a3212455e99)))
(b 163
(b 183
(k 0xa19ee79a2779089a56dd47d3e5095e7993430dba669e731117b49472ccafb898a1ef1f3766a79868b768a1baa73dd473ce9b19)
(k 0x6fa0e47cbcf549d1b04db44a74e52b6e9e657c4c20a9b39e06838bac65136e9e6c3))
(b 179
(b 183
(k 0xf544c8f966669264cbdc9b09b3744d1753e5b8d13cccd599266289f30c991355f07)
(b 120
(k 0x1066690435164c526c8709ec1cd22a92296a64041b74cd9aa4707415c263896a0e830e116a6d27336069f)
(b 176
(k 0x709ce0ea723ca12cc2cc9f83a7e939a285a0a7a9de9b22caf09b3849f8384da7cb3819e67b9167795f35)
(k 0x414f30df9dc0c2655e4d9c2498ba62c1c21d42539366292657cbc22ecd26cc74f9265b9662cde68f))))
(b 187
(k 0x3fcc310144c5a4d0c38da5e89c15310cd829be7f9ee779d73d1ee709d65e4f7264b326a2321)
(b 183
(k 0x9f839051316e459224b9326539c8f9ea7b9325984daccaf0ba3899a9f8393531)
(k 0x41b2da31364f933054040ba9f2ce6a4c93413f07209eb7505dae8e64d87a98836b8cf411544e6a9f2cc9a8884da7cc72dcb32be0a2d097b24c59a8d24892e4d85b905322456665))))))
(b 121
(b 163
(k 0x4dd46d52bd2745d0737cd14150331c9b10b4ad1946cff3ce5a090a24c7465a2f749e3e8293681a0e0f782c6d4b3cd0737d9aab)
(b 179
(k 0x8dc0ce1344af4142be26334791b55661c1cdf0b211e631946d20d563f9366910b59838567558b4af3360f21)
(k 0x2220e89b2bc1516e8b6229291b41e3eab268671760a34cd52111b445fe1ff352cdea04d55cd6022ce0a3d4359099b29)))
(b 101
(b 163
(k 0x4d9a683b0c47d077b9fe799ce8184b1ec812ae36b723e26b1f40e0ea8a660c6f744cdd26d6752d03094adc7b16dee4cb5636b3)
(b 179
(k 0x1c9352263a42ab083cd4ab6493248abc26a2d4095620ec92664248a06b709fc4dba779e66a882b74f30f779a06d58d8a6c1d1b34642b3)
(b 187
(k 0x26a8da2a7aa02810d53fe362acc32cdde2dcd530c55808b4386f2739ea1d77947def21)
(b 59
(k 0x6fb74eb34c1fedf4845a69b1d0732464a0e4493648abcd5242559024c881a6da648adc44556829ea8aa966a89b2dcd58d879c1e42b3)
(k 0x91194a7082a2c5ab7064adcaf3ae4263881698b7324ca48986324b38297531)))))
(b 97
(b 112
(b 155
(k 0x2bc831e643073551b3f4a33fcc73bc8da2a9ca5a90a66107212ad1b2de0e7ebcc1dc5577a0e489fb03)
(b 163
(k 0xa5c05194dcf340d3333422465899e68199aa5894b34b76ac6c195ee66a6e28f1b39daa6384665b0747c8b335ba4b5e721)
(b 179
(k 0x4f55ea5bbcd54145d43d55c1c6a902778ca5506c55936910cd8a9e61e73d4554183a4b21)
(k 0x2435d4151b0e904911feaea268a91183833aaccd3552211b79a0aab698669565bc1cd53ae424d1065b9566399a829460b78dbddab29))))
(b 114
(b 155
(k 0x11b41d19505254a4444eb8aa0e9120efd13d439de92a5a839a294b4c51d158384467ae13dd7534d071c283d54a7859fb21)
(b 163
(k 0x4650168bdcf33fd03044bde8e559863cd02053c7c8ad581c6c2be425598697a0707)
(b 179
(k 0x4ecff0342c2171179820b55754f53f81c6cd111785896dc49133606ef0aa55896c0d86083031746d204639ec1c22f3d83a1721)
(k 0x69b5465225212046d2443562a40da68ea028895623f07406424d10265912222c31b46f2046a414ef4049a1364329))))
(b 110
(b 163
(k 0x81a6d0749cc747c8cb34ed)
(k 0x90b3419b154448120861c1d01909343beba889fe8084190923290cd37d0b81840c2c1067a9795703779ee11520b342ad9a9c9341d1746983826c551339d0b3ce431910b77a420ab0583936689beed))
(b 120
(k 0x134834a46d3b4fd41ceb34c1033d934821d70b76a52369fa771038599a709d61488ac0ceb3fd2942cfd3449a9b11b708fe7e946a39e6638d531da6206fd3853611b7ec14dd4a4ef3cd9aa7)
(k 0x4b4fd3fc9709e3b479698ee8cbbca311977b343f4c6208da66a323b9dedf)))))
(k 0xba49adc8127c408ba10720a04978c885a4dda4199aaf05b898ba1765247a421076e9ee5b1bccd3bcf38c8ca2071b3ad2d3cddab3)))))),
(b 83
(b 183
(b 211
(b 167
(k 0x10f384ad3349f28c75a16628f29392e669ae9b078b74eb4a866bde4e85cac2b5ae378f24bb9cdf)
(b 168
(k 0x409264f94add3143ad2e66bc4b3014b854a59af43cdc2959ae789ce4da2699)
(b 172
(k 0x1750f454f145a4e4db5ca331ceb314294f14595a629d67ba4e4cb84df)
(k 0xe149cf3022d5256c9ca30991e946cd44def1537c36d3b8aa8e8faf26396671851c7d4344cbd7b9be75847b5ca351d1f29cc72cde662870a9ca327cad4acdf10254b3454b15e30f))))
(b 203
(b 165
(k 0x9890271b34a50993c84c616e35ea2a82b84b308b9eec79e8709d78982a3ec5)
(k 0x51975053d4f137cf31ba708a526452af64e28ebd454f1474dd276e7799be1e2a562c1c5692e51a2e4d8f26298e939d62f51b315c30b))
(b 121
(k 0x13d2ccc70739ec2c24e16f12021bb070f280bae7b05)
(b 181
(k 0x8dc2ccd49cdf3cce73ac739e279a2a0a96eb34e13ae7b0714685a4f05)
(k 0x1325eb3428d1342d054997e27b014c82f5c68593282b854a599e470a2a4f5713ae026f9ba739ea79880a163c9d6e13cd4b31)))))
(b 159
(b 211
(b 177
(k 0xb345afcbd26c4795a72b74a30e556a6a939469fc0c5495a5187baf4a32054a4f9cae10f3539464f9cacd)
(k 0x3cb75453848285eb8cd35761e7884f69aa349cf189887b761679cc4e51025e9ee47e06719e67f895b5e1678832a047112659af61f350a728ca51e67a15ae128cdd3360a1ba9542ca3335e31d))
(b 203
(k 0x2897b353cd0b135329525d2cca3216779e64b986718f20a382a02c370a9420edd42e7ae5)
(b 103
(k 0x79ab62a92d15351137091b38d13819e68bcc42070593a2e9a9e2859e71d046d1d81cf5c679)
(k 0x85a04322889acf4b345487414f38ea023cdc44f57a5696689a2a8e9524512b9aa2a9284ba8ca945ce1334f344e3a5d))))
(b 167
(b 211
(b 177
(k 0x61c0d434bca33dcc744ceb0a31e95a3bb8412a4e264a323c7a6fa6acd0c795b0266936709d64595a05b59a04aa1c29329c9513f75a06709ba3ad1ea52fcdae5)
(b 174
(k 0x26c4ae267398640cd58d1558107331a7647a2623e574510e1c23dae98a15b274cf033d)
(k 0x294cd4cd132fc2b52344d1d759ae51826eba6bc8d1f0ad9ec9c3967b132d31d6e88ecf5137093d4749947d1311e89a7d9b07)))
(b 203
(b 197
(k 0x11b1edb58135d45454386369f99ac09bf1d02aab5021e8f24b99a39b149383755a9fa04a32fe0e1b636669bee5)
(k 0xe73ac9b31cbf1164b9d6375ca26cad70a04a31d680a366b9c2669472f1073adca1d673a659a3949b27dc2c3))
(b 197
(k 0x8db84cd45c7088f8b9af4540422f7d8aa0285881a5ccd35e373120251a4e8395a8b90344d4a599e442e36103036f8e622e973860f1d0e1376369f8e612b1742d1d49e0ec5)
(k 0x1c293c050339cdf45424f174da566f861c0e374512f44d038a870cbd2b57d3b42d1739e366fcc428d1e939be39d2741d2b61a271d))))
(b 211
(k 0x14537d1352d27036a9de625ebf55c4bd36ab8a199ccd2b68edd0a556bac569466199ae1838c329c7f1ccb3334a3154294daad8180f58636a94b323c5506d40ab451b35ef15)
(k 0x11d096b1dde6f9470b0730967a2ac1c1331749ce73acf76384594e59cf4a38fa3701)))))
(b 203
(b 67
(b 183
(b 101
(b 167
(k 0x3dd9a6b9b72721cc745ce128d0b051b84cd7b8be9e5d6458e6bb404df)
(b 158
(k 0xe342d1b2f48aaaa04a8b25c731e5328e9948f08ec6e162b2994751712331a2f932baf75ae2abb)
(k 0x42c24f475ea2a85c1d5137d0d11575a3e85888cad1f455c28b98b010acc9c19c8b4cb8445946cd8aa167596663af2f7)))
(b 97
(b 181
(k 0x16e83b9cc73844fdc283a4ef7216539beb7a4e39a0ef30a8e6e2aeb)
(k 0x83b8527127bea83011e688a1649dee3c8cd3852783a0b93093994bb22dee859be3dd2342cdf798cd554f31e4d73756b83d64eb))
(b 103
(k 0x236f30f38aa0e78b5d45415013ac22c2f308ee4150138cf21ef1541c792f50132b843dce3809d6799e28392e6e8a322ca947878964cac5)
(k 0x22cb30d785a0e7b9ba70a9c6690e4f9765f8ea40955328dd39cf133432bce3a18f0b414bf45d073c4415eadd62aa4bd))))
(b 159
(b 85
(k 0x1012fcf177c7ccd45c4fb84f314e7299a7098a2a542dd)
(k 0x365f994c5085b75ca779264b9c66b98a146c5374d73cd1e418a33948b2f53545501314caa51e493ab285a2e7987bb1cf306f1dd4add3358618f1142dc6a1))
(b 167
(b 85
(k 0x72c4517314e71ee5d92e6b9ce709bb1508eadd324f82ed6e6e8e670955425392f0709931e2e8f9ba13254cf5c31b)
(b 120
(k 0x3dcaa9334c729d65d82864ef73ad9a236bb1ddc2990dd50893b74c77294628c774bd1f375c2a5)
(k 0x93b34e13ac8392e9394654cbc285d66f9ce6e8e72dcf731e3616d172dceb1764c952cd838839dccb39ca920254cf55937e4e8f)))
(b 175
(b 101
(k 0xdd4540cb4f476365da96369bef31e67597e3b9c247d0b385c623e3392e992f65eef0996e97a8a84a369c25f90307099329c293a5eaa8da3855125f1f3350b4565701)
(b 151
(k 0x63bbea2a7097a36f3a8a666fa7abaad2759514f6022de0e93a646d0dd839e680a7a374f31950138586a5)
(k 0xd78a9c2f302de3e70a65de52810e6577a943857577a2a93a64eb1c47a3bd5d454db5931a20ef1454dd3ced21e6c349c71c6c295d6799c293a5eefa8c7501)))
(k 0x143512652f77c2c545665292653a8a47942978f33fe366f8992cce75160f1d11f9a870a9ca508fd4436992fca39e98701)))))
(b 167
(b 85
(k 0x8db853693aac56aec5591e5fa16639baa126270a4ea29ce7a9e425e9b8092f384bb2dce783a7ae5)
(b 103
(k 0x136e537c874bd1f25c0b70731dca5f9064ba3cd70308f4d650916439be22d0723c9731cdf72815084390a4f2ab)
(k 0x37c72ab0a461976ac85a2fc24e0eeb34cdb35cdf3751e202511d42d1fe169d683a6c5faed56a1)))
(b 175
(b 101
(k 0x5441c35538840c04f595936c70f338b74bb06579a025d9c3150ff41d01529c6bd)
(k 0x1c4f1045c5556a8a027899429e1656976c531a8598ee50f1376b298a02126c723c47b758aa92f441d0b31cef3867a3cce164cc78a86fa0ec578879bbd074057aa5))
(k 0xe252bbcff25e408e25097a839ce11f3d206168dc0441d0b3953d495174095263a022a30b45cf10656e98e565c2509e680c550752bd50d))))
(b 167
(b 103
(b 106
(k 0x1073d4f28a9ca672b48b37c4fe167290e939bec70dd87a0e6fa3c4fcad40cff8aa1621b034adbe3c8959e4ad37e0e7b)
(k 0x26c1bb0f41c7b3c8a2c1c27f2f1045b3d81055b3d4acdf63c55ca810eb3c9ba708f62227b37c4bdd64fe064da4e9583d9bdbb1572b0c22e2a8792e639066f8c322cc70bd2b4978a906eb2fdca8f))
(b 85
(b 193
(k 0x2fd330e75084f52d8149d566b9c30f394b70ab4d976cb9ca5b84dc4ca12ece5ba9c253c1c21eab286565d9c2f50eb459be5b85cdd67b40cc723d5a39c16aed073854315)
(k 0x5150715a4fa4e55b94df144a127a83873974b39c283a568fb94df8ab4cf5))
(b 101
(k 0x2aa3c1768f9a8b40eb3b9ce5d47afc23ce52e88a6e8363761a93093afd1e5d98689b4c41cf66f95d3d51543cdf95837b7c7923d3640d0723d76ab)
(k 0x66a9c9726cad1e4b71274799a0e2391a60e7a9be0399a8d3073d50f3caac23d9a22b0d11e69559c25d93ea9))))
(b 159
(b 177
(k 0x8f2a4a13cc559ca4a85d34d4254b74c71c27b90e0ca8b38414351709ca81b0dba8987bc9cef21d133cd1ea5)
(k 0x14b0f03cc1d2b3fdba91855bc4a5254792b49b2853331e1e18a95b74f340d3d3c4b731e17352ba27a47d44ad4fd5552a4e69c4513))
(b 175
(k 0x1e6aec2c8a952ae942c74341e6a16995286b7421c95aea2a40bc4bd0a8bbd8e1bf3d6e9e6384f32168398670892c1e0675b74ef1d679a3e2a22af349ceb3752b0a772c1d7aa5)
(b 164
k0
(b 177
(b 103
(k 0x18656b1e06e151cef44cbf4ac4d97e5596e819e6758ad2f5c3070bd458f65b90255840b0c9320d2b3bcad2ad8e12f958a4bf3cd1ef7)
(k 0x3acdd2fcf340c5fb0a40cf7114939a883a3da6a114e818d24f8aa459a62acad39dee81))
(k 0x11ea5))))))))⟩⟩,
⟨⟨(b 117
(b 118
(b 168
(b 179
(k 0xda910a19fcc537964931941fd22148f65d0f63f84f8a506478a395e6f4d94432a6429c8f25cb2268f669)
(b 71
(k 0x51c2725d4885734933150a3c0d22c2c245513b34a720d8aa9ac441fcba47cae22986a793641a7a08a954f6767393321)
(k 0xaea7caf1aca71ec4843a4aa22a394f2b0ed5846d242833f4b20aa832446d3f4e23d88ba9e95a3e9f1ec9a5304acd5154e52b4b50975a0697a3e2562e66b9c2792a418e2498952bc4d3791e9b)))
(b 179
(k 0x15924d3544d1142426d274e5be8489ac55df030b2fd)
(b 175
(k 0xbc9a5213bcf3135074e36120679bb44da6aae922951fe81877c2522939d60d9e6258aa9aa4265)
(b 177
(k 0x256ef39c1c4d24a8ab013cc95a3e3cccd574ba0f338974699a89149bdc0fe690e8aa488acbbc9e9fccb03)
(k 0x9b3bc4da7a8983fbf41d5e4d74f45523c958fc0409ae749d1345e02689da79c84651fe778fe66a06758194d32d244cd739273453709)))))
(b 97
(b 71
(k 0x13e0e46916a308b90bacdd12324712ac9e681ae280a3e8d8aa4e4558c9033ae1208f75aee221155dbdd113ad0940642cd)
(k 0x759bce14fa0c8f1ec7702aa0cde3d893a7cee35a06cd05537922458f63b8819ec6b1152a9bd9aaf))
(b 94
(b 95
(k 0x838b22286c1748b11642490f43846e2c88a508e255)
(b 77
(k 0x28ecd00d90916489a379154fd1177b9fa51d374f52b839de8991e6b91579d84384a6959d6798ee4d9faed)
(k 0x1d41b45d8ca44fd107709a2551c21c27f46447999167b9fa4d8759745510776915221a509485114050322cfd069485473f5195dbdd9a59)))
(b 100
(b 146
(k 0x1cc52ca6b7a3ecd28d093450b46c4849a4ac045754703081dc6129e84ec9a73123298f6cd28c958a906122591ec838c81ce169d89641d65171064ab148ca7a41c8e4307)
(b 154
(k 0x2bd2b334bb23c136028b25410738cf5296690673bdc12129c1d06d1)
(k 0x236a381bdca73448b47c24e7122e729594e6883da7238a56399bca783b7427adf1ed37838a78191620e8dc7c48e2a8ca069a9fa4ac9c1362a76a3e8cc5deecd)))
(b 110
k0
(b 121
(k 0xf67f7094ea320c8b1bc8744453aba908d22ab7490827a8cc31bdc2849fe459ce779a243a6c2423aaed0645a12348f6eb3f441e2e7ba06849facd)
(k 0xf366a9c79976478f68892e4da06379a266a34eb)))))))
(b 118
(b 132
(b 168
(b 197
(k 0x5c547119a398a4991e8ea22691e423ce23ccd4464de328e28aa22d3127b9a6e9da2e4c89320c891ee8e47c841962e8891724d112c8f35d1327d)
(b 177
(k 0x27e56eb55d2f2fa9bc5d1f09b6e9d69b8f747)
(k 0x4e6128b8fa9ad951d44439dd64654747c8f4455d3aeca8e9744e63e24efd5352f45e129a9da555654e52d88af228f455e4b9a8ebcd548f4cd2d53642710891951925976194bb888fa99)))
(b 164
(k 0x13944ced12fa39be5e66b1d3f48ba7e6fa5e99a5b1107947c9662a227581965afd3ad3f4ae8f09)
(k 0x4be2e75bbd1950d374ccd5374df39c7d4852744ced069c9cdd899ce8ca6696a3efd0aba4cef8988b9c412719508fe9ac9c8fbacab8a98af7)))
(b 177
(b 92
(k 0xeb424c312f88a0275bbd2711777bcc8b9d61c4a393a3ef72de9d9364add62b69f3dd1f8ba5e3d897aed3b9ba8609f6b24d4330c6f1ee8f07)
(b 102
(k 0xf34442c8693292a7f26ce71277ba0e899ceae8fa9f1376f9e64bd3f7b93622ee783a26bb)
(b 97
(k 0x222eb3347f40c27976459de769c24b9ae2c31140d5935d471560e710d329dde369162228b5d9943ce067d)
(k 0x89c044645a1fc714ed2a3e9062569d9bc7f3dc1c4d63e2ed171ed3b0196bb35758af8b9bc9f83a123bc24ce24d922bb30c9f81b9cf7))))
(b 152
(b 168
(b 197
(k 0x1470bb8ba76b58951eccda3c85374bd035855947c1e62e379363d8fa4793e9bc6501)
(k 0x75c85654b450d19bca027ea7297a5684a3e8e97517047a6a4fd663e45d373ac5dab7471ee427112157a328b8f699))
(k 0x1253bc77c651d4a52d48428c962a93681c04eb3344ae068ba6ea587128c9b8f8c37599b09))
(b 142
(b 168
(b 197
(k 0x9aa3b69564576f29cc44654b4388fa3c912959064c91e9d83c8b45d4fc842b8d29d93e4c8bb19)
(k 0x112af1193f9752123c9f4acfd1277ea72b0a562726f6754d17612bc89b90834cd52d555654ae22710ca96a3a90a568c825ca671224554662299))
(k 0x28f3b3ae268ba57090fe4cd6547d3b156266693675c044d92e09b34abb114ed1f1547f6f9d6ff464f3))
(k 0x6fc044f55e2ae223ea32ef10190a32819fa32c9c3dd473fd2725a0707202709ee7f84fa4eff40cf33dc3f89e1e48f4f9367e9fe4cc1e3ea3)))))
(b 116
(b 132
(b 154
(k 0x8714c2460e90a12ab076c861697a6e91a56d5055e7b214560e489fe84a0c246167b8ca9588aa22909943727a47c760e93)
(k 0x11aab88cd1d1555d379695ef741c9b12149a2a4daca9da120e291a4d214fd5f45d3b2660ee13bcff))
(b 97
(b 177
(b 63
(k 0xf78bb34d542caf4dd071ad1140c28e4683a2279a1697a8e81b84931694848b5849a768caeb)
(b 93
(k 0x1160d0f441d564595d759aa0a28b6691a6515e81956459023f91a2baeb3cce122e224d)
(k 0x20e7bb34471fc8d006b353341c9a711d66689e709164699440d115595e4587124d11708889c5aa1175f1948f758a3bdceb41cf340d3d0e13b916799d6650f795a0e759e6819359a69)))
(k 0xff06f839e6458934b5094952f3dd173fd0140dd6e70934b9462bceb40c433843b5d69325c48512a3839ab0b))
(b 152
(k 0x389ee81a4d0726c22b074050923d26eb)
(b 102
(k 0x46d16f327255d173cc8b1fcd506ba3902cd8aa6ef72022469f44503222ab3cc0b35d06e367ba42938a89f4f48124c1c53e49903154ce0ee1)
(k 0x1c4693f5270704add70722d5f669ee6b9e610775bdc6f3348395ae149c54c5)))))
(b 110
(b 126
(b 152
(k 0x1199dc9dee6fa0ea39e68e9fad31238aa0e9d852d1993a02f707d8ea5f073f4de7781d691c9cf6ad1398a86b8caaaa39be0699)
(k 0x13e83bdd09404df3cd031090f33e89a51e3229c1cdf06f8ba86978ee0aa7d9e9e60df2751e32f70fa0fb479da326f9de79c0e2a0f783c9d1740cdf13c3dbbd473ce3e99))
(b 97
(k 0x1cf0324cdd047379ec8b2ac374de7995620e7b20c7925c2b2ae067109e908f6488e712173a2a6f25c9a8e8455ce4f1e4931ecfaeb)
(k 0x8a9ee75a1679b9c10b078e9167b8ba388f61c5a277a4c057839d6dd29a3269936ab)))
(b 120
(b 106
(b 142
(k 0x11579bad194ac4d60679a16958e11154d68648a7a136425312734994444d2329269acae0e71)
(k 0x3cdee708f329c833ac3cdda0d24894c9a1e71112d03329c5331513246d2d48515799468ca3a7b87775a570b26c27b0729a127f9c2d1))
(b 104
(k 0x1a6997bb54c526cf33349f15d42cf64fc0c42ce20ca991ee0e7e9e6dd)
(k 0xf6cd23c0f67d73a4c9f07149a06a3384668f67592619a931c4eb27a3da3a95a2a75c1cfadd1156691e103669ec7951cf324ca3384e26a81dd9a38946708a27b24c79354fa99)))
(b 104
(k 0x83c2cdf354f3334f70839edc2d123c069809fc9b02ca6c79908da3284f348fa3dc1e7a2ea12dd)
(b 106
(k 0x90bac692428f9ee66a5245a8c9b09b575354646983b748889ebac891951983a527b9de84b44fd)
(k 0x19a479f46714ca34a4f703ae427d83a127e9fe7b9468bb44f325280a428ca0e464485193367a4923729424fadd)))))))),
(b 115
(b 186
(b 162
(b 86
(k 0x54c122bdacd15613a55d34d1d11d2e98b0d0ee979f3292c297a1aae8ee9483e51f4127cb1a2a942b6d647ea6a1a5303)
(k 0x25e871cc528d639840d0e4f8ae431cd365687f21c9b57ac42655e43499544954d95ac504bc7786d64ba6285d578358ee850d3979ec8f2b4dd528a8c353f06bacd4cad4a606ab))
(b 153
(b 211
(k 0x44caf204ab2b45897a3da16970e6419b2408dd4bcf657a7412f2f4d98a419565b95a4f82893b0d324bd32c7d205628f)
(k 0x2a71f2bd45282274c5505a36046e992b188b12a29453e6534b07cabcdd889a6c4a8a51653130514b2af326ca94cf4325368797a478f67784ad1d6e9495616535b146ec447b4a52f2f))
(b 156
(k 0x4da5c25e9b3d91e8faac4bd5643cfcaf12955aa686a068998657cb41b35947ab4478f65b8c323d3657af43983b94c566571f559492ac8f4187b2952b4fd494d95e9d)
(b 174
(k 0xc3aea1b2d5644f84194b495749b4352e8195e9d2dc09f4dd64af21ce65b86b21d2ebd11e4a96e579066e9b2ad)
(k 0x10335cdd1ecc923caf162b708135a06ad30c56a06ab2d6978ba6193a89a7a818419ed2f3745d47c3b97a53aca5697)))))
(b 137
(b 156
(k 0x11d12f87a3b616151f21a97975565294bc9340e3e879dd1325e398f612e3da5452a064b9dd56598a525c9d49cac27eab95a3a9da2a99a1e1627d4ad0f4a65e9b)
(k 0xd72dd3f4bd1d09fc76569744c1372f48dae9fa6689ba50308f1dd2b6ba7681a270f0834752b47d4a2d88fa56ab26d1d81a26fb))
(b 172
(k 0x11399a568fa5d574ece1103628e69495e5b9864f5115652b4a52f0f)
(b 95
(b 207
(b 153
(k 0x11140a5d4543410b0d7797a61a7244d1f4ad2ec5)
(k 0x10d58ab440da68ea5c12ed38aa7e99a268f8acc7d3144e1a157032f49b4550d0814195639a5e56ef0c55e9a6564c54b95e58a1b0f0ab52962324a56283d90aab23a97a569b8195efb))
(b 177
k0
(b 200
(k 0x44cb131486a3ab989d2ae5657996ef13e5b86ea0c7323d2e57c3c40d0640d0d5595efb)
(k 0x2dd1105bc4c8f418e63d93a2568f9ecad4fc8f5595eef13d39815d8abd4d94a2f56e5786ecbc9d44d2b47c25a3d2f0f16e628a555a068f8a54a50351506fb))))
(b 162
(k 0x3bd0347537512f4c91ecaf3e48fa5e81a1a94a3aab)
(k 0x47cc313f52e5e2ae56579962ac9329497039aac974193b2b32c4767e8991310d1d97a6cafa8bbc2f4e6499c22f52e16281a6cbd1cd0d2bc446ca81ab28fa5ea30f))))))
(b 99
(b 121
(b 165
(b 103
(k 0x96a7b714c52714b8889787a169091120e4e8fd242a49b4798e08f87c9d1f4cdc23d891aa51f1bb274ccef59)
(k 0xee992acdd1ec52e6ab09c29da7226c6549c5f25c7b0732192e0f6ad939deb295c341ce22708eabea6a8f906b89aebd))
(b 193
(k 0x791148688b6140cbd29487af3110755e8f6950978797aad82d1968a21f4540cef39)
(k 0x43e73455c44e47b50e1a819451dce94852e27d7a95054c84d13a4812550daca230b05d2952e548824a8a4a950d4ad3988841a5c9f1cc9b2ac4d956a4c343593e41a7abd0ad32936958ee7baca0727)))
(b 175
(b 186
(k 0xb110d588c381a5265aacd72bcbd13e56843d368f374992ad626195ea5)
(k 0x26281cd5434cc12f9fd454a4a8d24c96614b3f4bc5896687174959abbd0b09b4a5665e82c5de70a1d313e54a57c3c52e1e1572b43e626193343caf25c697c852cfc2961b1f24caf778c32c5c301))
(b 187
(b 103
(k 0x14349cd90d91e906a926c4d65a909b2acd8493b2cf912b989ae8795e418a5c7d3f49dde4855b49df21f2bd43cad305c301)
(k 0x4055731144cb4bc2b4ef3eccb559e4e11c23ed010779ab0d27484af304a19d2cb559033bca9584f94056681))
(b 103
(k 0x10f101ac996328f243ddf4b40c97a1e1888a4095a6097a908779de029704158956658f2d11033b8d66595a4d9061034d9457a20c531dcab5e41451e9b5895f27)
(k 0xb114d014ac4119571114cb0ee5997a57a0739)))))
(b 103
(b 187
(b 162
(k 0xef2c3355ec8744d0328a81d0cf90ab4d9f24f9963ba0727041d2ee27794298a5699a1f01)
(b 165
(k 0x93af53f2b43b890addc2813bc12ebd2b6b249d426593f2b5277ca3c9f9de50a4e27f3b47dc2c311f77a969395a16e8b49c8fab4ee2b5c26489722cb7364ad1b4c93867eab)
(b 183
(k 0x164a143d2d2b47912e5095a3ca54bd13f8eaa40e1688f6da5ed84f9)
(k 0xa14b5134bcd90e140a2661d140f2535b966444951b4c12ccc747843cf2b74fcc72bcad4d502254790ad5ba7e3d0795b9b4855581e6bb352ba27a6d9695b273e586ef))))
(b 203
(b 75
(b 162
(k 0x32cef47cf91362eb2f1f2af514834d62e77a3f27)
(b 156
(k 0x57e22a2cbd314ed014cd2d43465c7c2ad0657a5e69a768fc9cd9)
(k 0x8f0419bab12b51f2742d2b47d3d2568b856c464e68a3eab04ba4f2f384bd9aa229e89b2f5112b477304c74f4cb3e51e06b21dc3353e5870f)))
(b 67
(k 0x93b0c595d50d12f93a3a9a95e8fa67110c39ab12889f265ab30f1f268a3a18c841f37593ac28ea8a65bec44666959f29e9867da422ac550dd195629e98687a428fa2c58a6afb1e64f01)
(k 0xfb11da2962162877da047948426e2e96a3e958c2c9e4301)))
(b 211
(b 75
(b 162
(k 0xf98ba3f4144d450b18794255a068ba3f350b144d2b47e825d49b2f4cb4f52b47e6b27)
(k 0x4bd134d4d91571f0ab8f8ab23d0669a5e57c9c19cd12066a0ce871e5456385b995115e858dd4ad2f4c14451f0f15388849d06b12f50f4791748cd155a3f01))
(k 0x1528fd15131de5892b8ea0689becf943c40952c2a567cc844d646909f29fa6287a3f01))
(k 0x5051d44c4ae3a89a6262a02fb098c06e321))))
(b 111
(b 83
(k 0xc9093c559257936d3514bd40cb33c418c9513d363a87d98cf957952649024f8479651327c951ba814ba06c5)
(b 75
(b 133
(k 0x32a648142c7908f9a97444e2a81a4e1379d505573910d77a1e8a91f4fce93ed034cd0f9a88f1746f1d49f204c94ae4f59)
(k 0x5852f3bd1311e4595a68a6aab43c1952e9aa0413538d64d786bc43bd564da26ae83eceec9584bd43455c44af26e9299))
(b 67
(b 203
(k 0x116ab2841326593a668aa427db24f95144cabc0e955c44ea0e659628ab4452f4c849ccae943d15484c506523e4ed35151d40a5ccb)
(k 0x4ca5d213c4af032d66c295aea6ca225d4d178c341564f4ba066495ed3))
(k 0x8fbc5010af77a4e97a650f44c13664a3cab9a95e0f24ad65114be1a89b152115947a066495ed3))))
(k 0x814baac5661a9ea8a81902789b4bd0c54b9665e9f4284995582ae1b2b69a7aa28559347b1f53d40d8a6597b390a14ad394f61e1572b4f4b37799606da2a5e5490a4caacb37d8264ee70aae0329)))))⟩,
⟨(b 179
(b 168
(b 117
(b 99
(k 0x9926c5f8f64c8ee51922188da6524c8309b4191ea192e5192659)
(b 120
(k 0x17e35bcc9b1eca30359de4e538f6abb742768f27d7e13e6d4d92e4294626c65134f6e1)
(b 92
(k 0x3463e93a8e79a26bf28c4690a3193e5188a954635d47a2eb3d5349f454dae1)
(k 0x93afc9328cc526d1713e6289368a86e107f4d87f535755f92e5196e6513d40d275f9e61074749d176e89ac553d13dbaaca6527dc313))))
(b 177
(b 118
(k 0x16b4fd0337c55484f70c36ecec27d12489323d8fa9d)
(k 0x2c7034dcab46cad4fc9b055cfc9d2b68edd28e81aceaba7e14f3dcadba689369b84ee367b27cab3dcad70b0c40cc37b95690a7e68832cf4c3485c2b7))
(b 197
(b 142
(k 0x79384d11f49d09d3594eb3634cb12d4b8f29faae6f86d13d3a4fafc55cc61e4ba5d53f3695a264ad1b4fa9693ac3)
(b 118
(k 0x265a2738f43c9ce4ca5a6fc84c304cd0c8f909865511737da26d09e448ba2a8abb9c83174b2368fa9d)
(k 0x3dccb30c55a8e3da3e4dcab27566f3314e749d17042bce1609d35bccab59a2e738429bc7927532af34420681599462053218d21689ce61adc214c5559464093a479325699627d86e1)))
(b 97
(k 0x17530c55a923758617e4d5d53b652dd21081acd56419263d93693a2e13a4f2bcab50cf75f88fc856e4dcdd49c9b2dd872d)
(k 0x30cc3691f51317e899544e8bac4d212757e57846e76dd39c9d595865b974709a23ccab12b3591e55b756659d134849d39cd157890bdd1d5b853a4cd128d0339ca3a5a2aaca6594e4eb758685)))))
(b 166
(b 177
(b 118
(k 0x77a6d2750cc344d3f2cc4ea6a9f9873b)
(b 146
(k 0x8da6c8d28cad34cc747c9d)
(k 0x57c6537d3f4ec910b75982db0cab2dee263a9c9fa365e885b4d1b4ed866396f4724e8d96691a869788dadcef30e6a28eb72b5432acc73bd2796831d6e9acb47f2f49d2b676f7)))
(b 180
(k 0x26c3f913354ab42accc5384ad25c47ea65d4f370a6a9fa8e7badd2704db0ede938ca165274e96ebd)
(k 0x28e85b0c972fc2f68e73c9c4ad3f4292f30c972de5a938f725cb71968b9eeab87bd4d6e9fcb49fc9e7aef)))
(b 144
k0
(b 160
(b 177
(b 182
(k 0x10b355149d49d210ca4e82dc9f9d19571b1a5a214b38dcf42dd7a33a5a4e946459df59)
(k 0x345634ec4e9a25595e46d66d52fc5ba3661b8425ac7a5aae468fe569665b859cf52d54d2f8dbcc4f51a2b33d5848d9686195ac728da727))
(k 0x15e69c5d1f31caba16639455263eef49c2f5372ad273867a156a5bccd5344c31e696a762433d5163e97ade171b))
(k 0x53a3ab70638ba7ec7454cb12d31e7a08b42b2cc71ec932acb32dc9fa7a25ab330d4542c761616e995a52d08d6596e10ab72f5c24bc2d138d88dcf55752c08b92ccd6661956638b74716ee18abcd27)))))
(b 99
(b 177
(b 83
(k 0x1648111e4c9022c9675922431)
(b 71
(b 211
(k 0x3dc9922ca311648847bdd07244b2bf09b11e5a488fe0e9a644532c309ecb6e20e83648855385321d63fafcdd384a326c52bd)
(k 0xeb3dc6d22d0310355916519ba6aacc4f5d63fa0669879b4d32c30f388a427b9d64da060f388a06292367abd))
(b 59
(k 0x49479a0e8ba3a6aa0689d85211ba579aa3dde68ea0670da43860e7995e819ee488af3dcd13ac8b59d6425dc25995e355eea1a3b79)
(k 0x1bc422ad84176c24f8aa45afc4290630e3a3ccf72f4bfbcae21deb3474e73448323c8d2f6c259))))
(b 165
(k 0x5e874892644297e17edd4c9c217e459332d5e934599d6374995e9c2629947d31e445595a5712c8b33acbd264e10bd7098a599d7593285f84cfb3d)
(b 183
(b 168
(k 0x3b8f5a45f8fa554ca57a3e991065f9360e95562491264770c4cabd08ea147d264811e48907e448b32fcb24c8595e997133d0a7474bd1f4b24485995f4f2fc8926c9b79)
(k 0x2cc1a289b556661a4e8bbdcdd39cbd))
(b 83
k0
(b 175
(k 0x2fc32af2819aa70c6ceb49c17f4b49cca2690a59841bad0b68bbc5644d5853258428eaccae5aba9957ab4a6637489bc82f71e8e8748926575059c7aba3155d2fd752cc89c49967b07)
(k 0x42de55949cd15843ad0b45cf344dde7b8855842cde46583c74bd))))))
(b 203
(b 165
(b 67
(k 0x11165c23e7f22d7e59a3d1b49c4bdc2132eb385274ae2273b0c5f636ce9115d5855f6a24483863e774ac386faba9bac29957a13bb4a17a73dd756167b21)
(k 0x4bcbf0c7558b731cca40cf40cb11979565697e47a7a99063c45a2709163ace14ad3d47af45f642b285684cc31817b885c1d1731cb3c4883e1e9a4cc867a7d))
(b 168
(b 183
(b 117
(k 0x9326ca337428d96652dc7924e799c2519ba5b9d620c7f244a325cca5d)
(k 0x8eb9c89146618f21d6b330cba8fa64ad05fb9c572cc8f3143cb0cba68996578338fe688ae47afcad384a332c3cabc810ad6e9c275b0cfb3d))
(k 0x1a2b2b0c2fcddaeaea992cc6185fcacc326cdd3691abd0bf36b1a55986409122ecf461a8ab4966cb9a28fc752d))
(b 164
(k 0x236619b461897d44bd0eb4bcdad17786e9b637111272ea371d)
(k 0x13d25f515a51b484b337430cb76a94b2dcb3798992351b13d1956e619741671d2ebce425e8bac7cf35744b5d68b91e979e7252bc0baeb619665596f1d77c2cdf))))
(b 211
(b 83
(b 177
(k 0x98e50296ab411f30a2ca37ba064848f83afc1d63d185023f946329aab324a978fe70aae25b034d81b65a45bdcef49da648cad4b60e11e33cb43d1fc97284611ee8b0e77bab5d6c3)
(k 0x8f1d65f98e96c0481885cb51f31d271b53180a645d0136155fc1cc73cd3321))
(b 177
(b 71
(b 117
(k 0x40c99404e13dceb41c05244590e442e5e959c21d72f384b77b8a39368f20c7b2de0e29079c449b42cf7c79d661)
(k 0x25aa7819d625ac744dee95a0ec309e955ee80a0633a0e3bcf33dd074c9ceb70899563e758c2888612660ebf))
(k 0x5bbdcbd384832fcd526422d86709365b95623c773549b4c8c24d22675a1679861882e12fe0695cc41ee8b479ce5b932568709d68f2657a95))
(k 0xebaec2c8184cb0cab2fd2f23caea4e68a56bd77865174992fc1035fa572d3291e68af60f11019622b74c97e47a262e847afcad2dcc71a25b932659e91f44d3544531070ade5e639957b01)))
(b 91
(b 219
(b 177
(k 0x1ee45bcc146f77991697b1d0305b485e6689d681a5e27ac73452f20ca340d0273adc23c957ba06bd)
(k 0x27b0b083cf5e6b327ac72b43556e0b240a14d55995a23d7b1113d689ce4f4eb599ba658f75e98f21))
(b 183
(k 0x8dd163aaac2cbd13d46d6e8985bc7c5b97b3d44e2af704f4ce5739cad5b9ba65889b84eb23d7b07)
(k 0x851aa92c6d3331d1d44cad0852de2256c1cdf2f44f57a8993d2ccc740cf755844de6b340c79a067badd0315)))
k0))))),
(b 91
(b 183
(b 158
(k 0x51966852acdf31c21acd4750a6ea2688a64ad2ec5da1e89a22bd0dd3dcfe479565ace7569073dd175da2715)
(k 0x9f5e95a669baeb47ce128c1b73d3861e34e0e71a268bbd45651da1a6a28ebd93a265d8a32d651a2e8ec9d1b44cbb9e85d94656e7d853753d8abdcdf))
(b 159
(k 0x1172ad3318e558819c57326d471f0811c4d2dd065518fa4d976799ca6eaf4afa4688a3a046d07b8aba5b6ec45ca206a3394ad2f50744cfa5da4e0f28f9ba56c0da73d)
(b 175
(b 173
(k 0x79c7cdf2b275a06dd)
(b 73
(b 158
(k 0x2dca728cab53cad2ec14d56b9831a3d7715)
(k 0x15aeb11544c2b4bd46c9faecf5cadd3bcb311b2b5ba639469aa2a11d55a26dd6f976ff11b8f95a6e9be4d57a4d4df5662a1478946d85174ad05196ee2aab967b03))
(k 0x63c6cf341c23f46bd0ff40d5715)))
(b 177
(b 166
(k 0x51a5eab1947d1465d8cb130c72b6e28d932ce8d3cb40937140ab4fa15a816997b3d)
(k 0x6e95675abe8ea469aa76979a4709d655b4c3755aa58e651a5e899f411eab44ca334913698fa3acb728ccd4bd3f0b747b4e7af7))
(k 0x40dbb1b37cf33dc4c8dd1f45d8395689a6a69c74bd)))))
(b 83
(b 151
(b 97
(k 0x11f3dd0520add0c33c8e7033cc8b9363cc1c2266739acc3fcf28d9e68099a46ccaa3)
(k 0x1ef1541482c70e6dd26c1fedd3cd1633acc1fedd9e9ce1ef1709b23dbb0744c0b6936e9cf033ce2a22a49bac45d26e1237030e18d89326e0edd44e0aad))
(b 167
(k 0x103384ad2cc7723c2ea0689a2f4535c8124e519c26ba6a6f9035901981a4e7590e70a026b88a14797484dfaccc43dd7a5190e26d665f881a9d32790ad9aa3647a4283856a053d43ccd4bd13808f2c5)
(b 159
(k 0x3c8d2852f424d7b5937438d13499148104750b4f4f54e5491d33497564792f5465d)
(k 0x51a65152b4b30aca653d6697a62a26334a33ce2af737c4993e738ea5e83ceb2cd1e5325998b071134c9ae739c298a2a3a98b01))))
(b 67
(b 101
(b 183
(b 152
(k 0x1af05404eb1d64f927270eb839ee9bc744157e1d7074053224d2730deecd)
(k 0x3cc3acb3839ea70cccf704298aac9ddee759e71f0f7669ae9da26a29c26fa03150eb939c251a020bf75c1ce11cd895d9bf05))
(b 133
(k 0x2ed0544c2ddee6e9d6798739e477839be8f0a381873c151549a226e90ec307b9c245c55ca7a845aed2746cdf0c60a428f281)
(b 173
(k 0x12775a97052ec6513549d2b2ee0a32cbc5d60b13)
(k 0x21f2b82a266fa027a9cc1bb2b39d26428eac3075d657e5b8bf3ae5689882bad7610f08d27bfc151f7398e79a3c539167a8939dcbb22cdf82a2281))))
(b 105
(k 0x47aec7b05195013146ea0a629ea80d251511d4c9ba7a8668f447a3689976c537e0a69062a3eb28e9c70d1274c85fc1d05a2873aeca30bb8a9baf3384c73d63a8084f5ee75b1cdd41c9ec158b21)
(b 97
(b 151
(k 0x107414cd46c8b404889fe8298e80a2e75d25152dc3996e4f4ff415033acf33be221d7078e8a32dc8b8a9a428cd68b916639d625e81c551122a61c1d6ed3)
(k 0x12144ceb40444d465b85dc4ccd40d413c9036d3bd111943350d81aba6988fbccc7434cd778a32eccd29e0a1ee8fb351544513416435927a869766685f5e6e73dcdd456431d))
(b 85
(k 0x6ea2ccd25c3cd2141e3a7aa8a8286ec152144d1d384c73ca02116f546cef41cdf628b345d03414cd3843360e7aa067fb75caa7)
(k 0x2da89a06668ca26b054868a21d2127cd34f4b332e3aa714566a06418ca206d33c897164cd44c871e4698e966242611a58aa3)))))
(b 75
(b 85
(b 167
(b 151
(k 0x18e9f2dc4ad858aa0eab11183a4e6ea37490ad4549f759ae8fa066f856aacff45d276e9c33504f5d670ab4ab8a875ab4e1839bed3)
(k 0x55d6435d3620f1f44d0f31d5670cd54909b8197683a2670b4c2adbe3c8361d6bb699c2a4a02a1))
(k 0x70cd43fd8aa4b75311e46939d1534c9a9de7ba064d52540dba699ce20edd29c8f3cc559e6287076ea2673cd42b5ee83b4e2ae5))
(b 101
(k 0x7522206a8298e3ca3e38aace72f5132280dfbaa6d565fc14bd3acd40f23a8eeab2ec93828e2428ca7398b0d047c55ca13622b950324c7537ce782976d3)
(k 0x13d349e680c456d5146eb146521ab2a7a083013753d62ab28a83361a931a43364e3489b6fa8a80a925daae0aa934cf539479)))
(b 97
(b 151
(k 0x1bac388aac1851d5582ad2f070c330c0e2a2db1545e02ba844557052cd591952fae9048893e61845bfcf741c7955a26819a422dde8da0e3c879a0715103071e56ed3)
(b 175
(k 0x86bbc37e1ab89a7030b37799a5dbcc819e68a84fd7549436022fa66c5577312064bcd379a267594f86a431d0df5590e808799bf0d328cd5d902a1)
(k 0x3c896ab246a12cd2f2050315d3c97680cc40f2e793a2a5d8a12adbf590f38789da4671cc60289a0e7b863a2af33de3a0f3074551305b99c8b8abcce337eb321)))
(b 101
(b 183
(k 0xf340503151d45da6a43b12809026fc14bd)
(b 133
(k 0x116f709b948a976739c485374df1d47926a839ca1e5366f839b95ce22cb72ace11cd7705)
(b 173
(k 0x1badf4cd1f2cc43ab24d9ce2b295aadbe80c1515)
(k 0x639d4712f47b2cc8d87131c852ce227b8639159d7aa0e809ce116ab8a837eea3c8ea2f079ba836ac9869b17ee72063c8eabb05fa3c153c90a818297b35))))
(b 117
k0
(b 105
(k 0x1e673c5437cf388a0210b0162b1c8704db7d591952741c32bce2222af390b745585651eab21cd24290239d0d2ed0162a4305)
(b 87
(k 0x27c8e872038f263a0a1098a1ef2143426e6a1ea62a2a423b98b053a9a6ab)
(b 106
(b 167
(k 0x26a5dab4df0f615f8aab4df9aa928d9a6e51be90a0220e6fa1e639fe9b12b87a0e6fa3e6a79)
(k 0x23e72c452547437ce245a4a222697aa3a3cb75014842cb3168d59888ca0f3479ba80a07710ad479166fcd447b4dcb15))
(k 0x18add20ccd2ec97135599ea69a4220659b148734cdd11356b94e137e0a9b0c7829666e88b1cc105ba5998ead25dca9f)))))))))))⟩⟩⟩,
⟨⟨⟨(b 171
(b 93
(b 106
(k 0x81c14e34452919c252e188a168fa0aa320edd01cc7d0343d0703eb245d5140d0b43d1f46543169baf1)
(k 0x38c5a2ea7d7a5b9ae43b84af374d51077090722ebd455293c5aa88889c1cdd43cef47893ca48f03a8bb518faf4f14edc6bf))
(b 83
(k 0x126cb19a719ae649ba354ea4d85a216dd45d4740d2b23ce346af4a9091b34d7519de4d9a26e90740d3b6a826e1ea371952bf)
(b 117
k0
(b 73
(b 233
(k 0x216b7375172b413ebf51c4caf04adbaa74158a375075f95ad514585aa242d1740e2aa689b47d11504a2aa2a0cacdd7892b385133bd1794aac5184da8d7ea69a2555435b99ae3)
(k 0x44d314545a2edb4e5445195f438d46b09ba78ad2a5a0a41447d472921d61326b31d5044ade2a1a62a08d53843556f1f2b50f94d548cb1a38a8653ccb356534d))
(k 0x2ec0bb1351a1e77afca9314af2dd0b40c37656949654a5153c5033762ed5)))))
(b 187
(b 142
(b 106
(k 0xa31199d9fe95c3caf13f26a36ae8791c4acb366a33642c5234ad)
(b 134
(k 0x555f95aa127ca329ca9063879464d9422428b54b14af)
(k 0x276bf03166aa734c738ca9e4493e6493625d5e56d2ca92f46695a0ab5d4c5273347d5e952579033d10f2357a72846af4813355a8e95257853cad4f28caf26d8b21)))
(b 146
(b 117
(k 0x11f43d5d45d2b59c8d1ee6b97e46b544c6367b91a8f8a324c9f2351532e1ee318550915469ca62935416aaa6c841753e8c92646a42126a329cad2fdaa0e616a8e9f2fc7d24d3713)
(b 102
(k 0x2ac222e34982236716c6ce355add173349f13f46e227b9c6bb0469a63e889764d8aa669562371f33642c50b3c4d9a4daa2bf)
(b 132
(k 0x18ce71f2349b126ad2848baecb72a68788da34ef36d6e8b816a14794858a18d76ab)
(k 0x12110f559164d82361eab4456e5d93e44d1143d5af11eccd2fc2fe0a959961c7194acd55b888c557643cd724d5a8f))))
(b 134
(k 0x8d2eca3344cb334bf0935097ebd47c344a389a4e8b99a808a318c5ea6c55334a987b14067559462ab14af8f9765b90f2ecb72fd520a345b14b746843c6e82b1422ca36291abd454b766bdcd3)
(b 174
(b 106
(k 0x1c4674150b11a8f12154a3ec526cad2bcbf32ccd08f8b5c6659fe46a8cd318a3bd363395a8da226991ad1)
(k 0x9f1245193ee32a4ef26c8129cad22662902af0bd28d1a35c8f4845099ae349adc3c91e18a50c7cef1e5195e9e24d9a6548cd0ab9ac8b1a59a5092ee3344ff444d326d46bf))
(b 126
(k 0x7b2ad1f44c9ea2ebd454812a629656977138ba6a9fa8cef11f5fa2a8b8bf07d20a8ccb26d7a5596ee3)
(k 0x89bdcef13d2adee899137191e156d1778ef142f72fcff07bc2e6aae9229091a1a335575fe78a22ab5bc7c0aba5b457e072c7d56b744dee2aed12b4bd2ddde23aa9445c717))))))
(b 179
(b 117
(b 183
(k 0x9f1a79e98a26ac53949f456b2a68b48724c7d107284c26297427c7214d3ec3cf720c9f4eccd494d12dc9b2494224e6aa8cf32b49f26c8393e56b74c28d)
(b 193
(k 0x81b94651e47d2340b4ca429ca9ea22308fa1251a8f072439260b58a0b51ad5)
(k 0x13e6490e72923852caa6b120ca66a3c790bf4790e66a064fe16b26a8b49319a728ca3e9751107bb86b2688f23dcdd26c9f21d17308d528c26daa6123c3de26d3924a13ea34c5)))
(b 142
(b 118
(k 0x43d3f41cab00b60a7b83aa25186a729e279222879568b11e8b9ee51a4611ea72ae0ecd)
(k 0x20a81168ba458d3351074ee0b213c551121168d248636a884d48a2d66916ab284ad1f451cce939464b95a7b91668abcd3))
(b 132
(k 0x1218b9aa5db14a147d0f27cad32c3864271adcaf046add654445a0496298c9b236426d8720f14444531adc39488f138c43c4d4da22a8b14ad32caf34aac27af78f9368b8d51553f83afcd3)
(b 102
(b 91
(k 0x4758d595354f4ad1851534c7d)
(b 67
(k 0x64adcf722ce13349f1c670a0683a26699cabf0f74d60ac5)
(k 0x24d9a3d956391f4c927c41dca6d99a889a65f8fa811a4c519a72a0620a815d96e7087bb347935cd341d113957e41ce147ccd43c8b0e3a58f283afd560499a9e3a32fd1d13583c158a2d)))
(b 92
(k 0x20e70a9c93335351167093ebb3cc70996ad2165da225691a6999aab0ba64869559ca8890e23ea73851a66adc4853551d3d66a3e4585aa89e2888fe3c9a6bf)
(b 87
(k 0xc4a16909e2ab0f741ccd22d8a64a22121628b55672abccb08134a4248592729214988798d11415353c556b7)
(k 0x484a72b4c92ecaf40c709ae6aa06b70e14d90f46a2e81a2248aac5f95e11aab5ba4207993c853d40cdb384c51079d9765bb549399a27e793360e8daae0a7b)))))))
(b 91
(b 211
(b 117
(k 0x1134458509b709ba93a22613547912428cc2249f42d1aa819c24ad3d26e1e8acd450dc2127a3b84f30e14fb760e71851936e13349f47cf38989d9eed53ce1635c9f09b4fced1521cf70e156b761f21)
(k 0x8b6a9e66ea9c552b43c642689c2819a6bb3348789e8d290aada227e88a62c2aac20f1d42cff55cd45557485a1e8fc85e23dc0d26755c3d273cd033362ab7))
(k 0x176a32b5032dc4856e1658baed0b38daad113d38b74cd0695b9e64599a89a066ec541864a9889216881ab4fa45d0b4f5159aa220d59da2e79c4d113744adba5bc2e42bd))
(b 211
(b 83
(k 0x3248141cd523ccd1ba66abca12a4116a1344ba829e23d99a4782d1046932c9b20546bf1261e95a3d90e64849b551550866afc791692b1c4babd)
(b 193
(k 0x22a5396e8f26cad087a3ce2689366e99a17edd0b4673449b3c63eab)
(k 0x72c54688479e60a628ba6e9e2374913c469888c92fc3908b50954411a62b854c44555656855a3cd1394d26e82dcaaa12e888a9cab62d744151e5d99a5495ad3)))
(k 0x28cc91148132ca92845d0cd23e0a0f341174a16e9a2bf093284e30f48a354babd)))))),
(b 160
(b 83
(k 0xe66188f2bd5a15a8f2cd16f312796916bf05b5690632bac1667f8db54094e67390a22e59a7d4722c9524daa979dacd)
(b 213
(b 97
(b 197
(k 0xca210eb5f9e691ab28195e6a91a28e7330d590f4652748d669a44a89549ccdb4b2614b5e32aa216f2f49eb255)
(k 0x4af474b14b91a8f61605795a41d6c1a8ad32f504939d6a0c4c1d75166ad2a09665bb543d9aa95aae8192f194779396f59))
(b 93
(k 0x1da8f334bb08f768d55939c738831dd66176eb479348399a6aa54cf)
(b 103
(k 0x20c49d1e45afcb32147b24cab2bcb740c5e96e42964d51566a9d661)
(k 0x5103412ab727caf1957a7396610a59a3651c53214e75859a591448b4e9543ad1a1828f2bc458f65eb353a6a9560cab72bceb354cd2550a69))))
(b 200
(b 114
(k 0x148ca108a29925423cba81b2e6a9a42d214ab0955e9566099a59cd41a912479ce678ee4a95e9123e83982a5)
(k 0x1071cd27039c0e0eaf3bc23e2e194ef16c7393a6abf079ace0eab3544e83da329d4ca2e7683db2e9d08b9bd3a979aa993490a55d1751e6a5589f1cc388466ae7b1ac9a8b8b24aa74ed2ad22cd))
(b 57
(k 0x2b32b47d4712a13d75acc6f23c8b1ed3a4696e11f591574740cd371045cfee74e95a5596e4a8939aa9d2acb72b51f35)
(b 252
(b 44
(k 0xed19a9595657bad192fc585194e9570344c4ad9a75966d50a39ee0e92a2e9fa36ab875b0cab899474d52346d1755c8396eab9d6a59ebcc669aa479563356341d572ae7a07bb3b34b7354abaca271f)
(k 0x9323e9e9e68ba4eb0a4a769c423d3b25a7a51e32992dc850299ce714e91f352ac8908f194aa1c8da23c852c8c22746119512a5176479ce08f5dbae562cccd49e328f93f1acb716cab3ad17255aa91))
(b 193
(k 0xa3a26f32acb73552b45c5656f1f)
(k 0x995053b5a43cd3a6adc51f22ec2a06b8842c6569615614ae8e23e993ceb2690a5b3d4f9c855a5682a29da44d2b47eb224af34ad17b0a445865a92a769f92b4fd1f41eb2a5)))))))
(b 166
(b 118
(k 0x26c950e23bd3b54539328598ca7427a7f4e8e61fe26979aa1875d195312946fb54b79d84e9ec9b09b98a868cb0d1f77a6445ccd1ec9713d8ba5e9ba6ceb4e875a7d865b9aae7)
(b 97
(b 134
(b 223
(k 0x28e73b34b742c405363884e5bc6c26e8e8ba3edf11b3f9224e8aa568e60aa835b87d1bc9b1ec77184731ac651a59b3b)
(k 0x15346c9f1946f37c2b51ba98de8594a9dd1c1f53b6696e79a368b9bf392166fa762763b8facd26c65b1a375d))
(b 120
(k 0x1ba7b4dc933cc60adc1c59a32bac9888a3680ace522ae90a329395c5074f5193e94a9b)
(k 0xabe654727c37e8f0b143ae99a57cecb73ac2b385465de2bab73acca49cbc46dba9b9d60738395b474dc4cac94a9ca2697a7a8c88cd1d3b4f5173ac9746d374bee2196ba9d)))
(b 104
(k 0x26e766909d3bcc34d96ebd08946daa4eacc7d0df4d9194f5434e89b6aa2661956dd)
(k 0x734db74a5564cd2bc7b0ad89acc0e257936694ea26499aa44861b549d4896e25c9f30c1ed866aab46aaae83a7e669de4fd3b61a369b3ece4ab))))
(b 168
(b 118
(b 142
(b 211
(k 0x1932f47d4f4ad3b2763fa9664d5c2ebac136c9c284ab267a52ac2a7883244771c4891f48f2665747)
(k 0x12f4edacc32ac13b6997a951314b559929d94b8ba573529e95986a5a3253d194ac399223f93b615762615e4d9fc7322447a767b47))
(b 152
(k 0xa530c2c3698ba3a75a763aeb28ca74b7)
(k 0x13b15c7330c71294651b44a9360f77120d3932a329d13d75a3e9ba76136ef1fcbba3a2e2b26552a642b31f4da86899569b8274ff477996e4cd3b44d2b4dc5299b47505d68f)))
(b 142
(b 188
(k 0x2736755d134bd3d57475a769a85693b6f46e8eabda49fa5e2d6952b54f4fe8e75d849784e9ec734bc8fb38b62ba7b2aeae0ab7124412a6f2ad74a7a39d623d474bd5730cfb59)
(b 202
(k 0x1592b34352c30b414dad2ac8c9b0c4c68eba4aac29a94aacae29c93b5051b2b5895c426d5a30ce4fb3d16b89932aca968d9865689edc56559d593e95719)
(k 0x12faca833d45c4be7a89a3e2762e55a86a727ab3a9ebca6a24535b0c74a1a328994e4d88c9bc8f50c7748a7a11e3dc7d4f55ceb45c59e468bcf4fb39)))
(b 154
(k 0x159474a54e461af2b0a5a2a94aa0aba16966d1c576d232954b35e4a5625399ea645648fa38aca3e5642a3a17f56a3cc3196727d)
(k 0x39d3a55c5d2f14745d1e598c273a3a28e8fa32aca5e8f3e845cde9d26c932cc4dcbcb730d32cd1574bd635389e9ecb74d4ab9c8296cf3d2acc344d2f8e855b34b31847d2bca707b66926992f68ef3))))
(b 165
(b 154
(k 0x9e8269da625fa6491ce4b3294576a2b8a6252a9697cad59)
(k 0x13acd44c9d84d6631f89abab8b751b35c4bd361368f5f95e5b9564ae2eef2cc24e5e9aab2274996ea4e6195e25f2b55c6f49cb36a89aa757e5bb9d0b))
(k 0x4ec26e8e4c9de5994a4bbacab2dca74bcaf474dd11952966a79822a32d4f53f55e3a0d655ab45b3acaf24a7591aaba32609715a5592b5669ea2e8ef3)))))⟩,
⟨(b 120
(b 71
(b 154
(b 182
(k 0x1711e55b13c5d1dd6d0badc662a8a42a4c2d2f2a298a42a49c297c0543)
(b 172
(k 0xb3d9454cef55615494551d087d9662a4a3a90a2b7141c287034fe5aa8896dc692878b8a1f954fe636d)
(k 0x25e934cc790636892e3cd4547374e71ba2e8f273a8e27a2a1ba8739ea72713b87aa6639ba919de73a0701153b0aa2aaa3a83a42544c74cd6539d2737692e5)))
(b 166
(b 105
(k 0xdf1d4a31818593a6f9460972688641809dcb7)
(k 0x104c6ab28c9fb1c36dba0eeab24ca38f91f4dc9ce70f273a3e3d90eaaadc8f9ce5b9365193b42d2b50eca146e7aaac307020cfd3b37ca32383ba44a33190e06c874d93b15))
(b 142
(k 0x2a5570b28ce537d073842392e93831e1e97385b62ad5301)
(b 146
(k 0x8090f2f31c10eef97c7d274cd1551d232fca339507)
(k 0x2166324c87044c04ef858809be8c9df0b1e556439470f09b3c9ce39dbe519cabf10b8784bc2e023c818e1651aac877f9ca27f0b4652b51ce3779cec7)))))
(b 81
(b 83
(k 0x12dbb27384630969054949bac105a631b1c0c6411149ea485a9b)
(b 101
(k 0x5847a2e8aa3507726c5a1546d0f6eb31055838fe4d9a719136758531dc9b3ae3f49)
(k 0x49c8e5b94cd10b7699a283a9c838fe698c60c613689dc2eb0398898b6d071fceb16e68a6c5ab0881b6c1de3e7598c7f2065534c7a41)))
(b 101
(k 0x26a6cad4550749c971fc0eead2ac9e4b9d4b722c1ddd64b98e5b8758ce891dd165d073a2cde448ea2dcdd3f9541367d1dc5d859496f9ba70a0e0ebb2d25757284bdde4f396326d)
(b 96
(k 0x11410c7a539223491e4582641524384c675855c3c7b18cbf3845d22c39dca8f890d3d1f18e16eb3b90e4d0a9708fe498e72fce5759a61d64f1752b4642a4a64139d8e7d)
(b 106
(k 0x8793e16209dc5f1a519114a726ccb1b437515344c717cf6378939b4a911f93a1e6ea0e4f454ee4d0824e869518c6146db2746f3ac9b18c9e89)
(k 0x15ec74bcdd49d071a22e3254752d85a021dc85abd3f4bc8b31cb7455caeb093b94a95787d638895bc0c3952775a0e8196ee1))))))
(b 114
(b 148
(b 71
(b 166
(k 0xd6171b43b1e4870de4d90e4193c8ea5a2e30b28e629d8a35568625a414ee3263)
(k 0x25543464fd31d2708931e1643a2aff45ce71176390f18ca9385276892b43d552cca9859cf0128622d87939c23855543e16262b2aa2d14565eeb))
(b 179
(k 0x25e99c3c97a1e4dbbd3f4554739c53c8269a7e8d966a18acc567620d5303)
(b 95
(k 0x3bc834f224959370b093818c6518518f506e7)
(k 0x39d49175611b49b10698936859040fe53278d624e5341946538d43d90e3582ec9d01419340df270b46b45956a190e51831a848350ca340c2064d30aac9e89))))
(b 106
(k 0x509e46d1064d1a46b0db8ca541a6791e85a26904779d645c8b49cff43c6368946598e13ad0385819d06951b44f0318f5a67928e3e650de51837a3e4d0b49e1e8630eb3d93c651143328c6b254c289)
(b 71
(b 190
(k 0x40cc685952e136c43e1629f1f49c6f68a02ff41c47dcaa1872d25436896695895c7e022929b8594954e32ef04fa182a663438ce3da7743435a259a2a292875463eeb)
(k 0x10149cd7384c743c47dcea8a669391f85a0eeb))
(k 0x85bad0707f5098e3189a879aee7))))
(b 122
(b 106
(b 75
(k 0x1349b1dc278f2879a245d274652f6f88665)
(b 59
(k 0x6523c8310c752443d8779d681984ee48ab4206a93ba3229856488f697)
(b 71
(k 0xef3b9a2218ea35aa4279be7907593cdf4047b1e8d63c88a9723e3183a8f552a3)
(k 0x1031055a4f2441a95e6888a50936319e4970ad209be51a62b09fa28d124d942464772a5013ac199468937ca126c5a61))))
(b 148
(k 0x83549beef10d27080a0c826f8f2d10195528380a3e23ea977a2c19506a3)
(k 0x68c043ad2e419465f870c05032fc4b952709fad121ceb9794e59994ef21606f54b84db37e027284baa5d62033b43d173adde8f)))
(b 118
(b 132
(k 0x232ef274891dd1326c7921e77893a0c7975b8c4bcfd6f9ce39527274a344c6325c7b7f9c612f7fa2c9b7792138c7950dd6650636f9361946326dfe71845a247926dd6ab)
(b 177
(k 0x1a46d44c8f25c6fa269f9468c9ce9784b92b5928e0670b8ceb04f1f5062e946459564b8da34a742c327718a1b8e066ea5e70a2e839ce7291e898977584bdbf1f52543465de65)
(b 152
(k 0x12b083839164ba749b13a4ba3ca31035192ee3)
(b 182
(k 0x28cef1fcdf0656f956719d6116ff2ac9b778fe70d2c22dbe55a026b94670aa43fdca6f9470714b38dd6519c2819be8383bb8c9d22cff27127268fa4651e508766592b32d3a1fe7718cef3acca97)
(k 0x3ac23e02898fe43c97758276564f838df41c970a94592eab7fb750338cef)))))
(b 112
(k 0x77946ab1e5193448339d0126c38d461530b28d0f2b507558ff030f245835a8cd11ca8b39d0341cca28ce541c794650309e80c3d56dd10b558fa4391e6e936418fe152836895a242e543ce320d16eb)
(k 0x1be0e75a74ad3840ad93bae161b62a6e94668aac9723c65)))))),
(b 116
(b 154
(b 97
(b 168
(k 0x3546f08f88a0d2351c3790291a2272a3aaf025d1cee8891e4b8d61479394d2145d3b4bcdecd1091964233b2745d2f5c692888658e9ca93)
(k 0x19b3b394818484f2af24d8612154a929cc8d0366c243285a25cba25dcaaea2315111a4a4294a3a14786ca5515f5034e56528e248ba4bd261327))
(b 94
(b 132
(k 0x1174bc9fadf1d13faea2e97c5491a1a94a2f090ba388a2489032110d48535228a2aea22478aebdc2b1c4ba176524e491474284da569cf494a4eb27)
(k 0xe725c2f4a24595a4bc542b2f71d52973abaa39934a5171a4ad3dd1f270e51d4da2871751d2f7395a186e71493a9ca6d2b51f07))
(k 0x25c8b0da348ea0a6691dc5120c711d51e3cb348a890944a1124711a4793786b4548348502ab)))
(b 166
(k 0xa2739468d9c254a7c13651b7e2217a73c9c6b26d9a9321cab27a9c8fe15d99956564ab93a3adf3862284843556df475335491b076ae8ee435fb274253713d8da662b35d4364e95a6e849ad9a99)
(b 146
(b 94
(k 0x2928bc9d1148c0f4fe3887bc559a4bc6c9b3450b14755cdaa18ee7b8714c93f07)
(k 0x11b21c39826c5d471ccbd12cf766a16071668ad469f4bc46e2251aac152879795683854a2c9741daa0816bc1d4611f170ae9746f45ca635a0e51bdd9a99))
(b 126
(b 160
(k 0x2464b3541caabc55164562e8381bcba3b1ac870f22bb15ac88a3aa527ea564b93a6420ca38ba5e3583b574cb51c7946c146b22e8ea50a8e4e93)
(k 0x57d3745c0ad1614747c9c5b5dd5703f4568f379469aa8e2fa23174f8b797aaba36a1a8e459471726526df21c117239382b37f93a2c1fb1b60e4ea393639cbd26e7))
(k 0x68b9c1bd321cea31bd3e4d8fe25c7f16cf749c1ca9444ab019527172ae22548499fcd17b9ae06b49dae25a641c44e4ca8eab299939ee1472f46c8f2be2e934ec24e774c95238aae0ed5)))))
(b 117
(b 94
(b 151
(k 0x4dc0c465394f60ee139ca386e47bac1d4ee9a9fa8ca564d9322292acd)
(k 0x145c2a325d0321d1137c9b3ac951d6288ea57936819466fa841dc8717c156562f9d48f5093e34843946e723ccb4ac9f28932cd))
(b 100
(b 126
(k 0xfd81a1345265591d437e8e9aa76889ae95a6e879b62be06759c251254ac89194e2e95a6a8f90747cae8df2746dee1593bc1d1946dc20e253759194f606e5)
(k 0x418a4e51076b9ca21ed737ce581abc8b0af20dca81bac1cc8325a1e378e24a946e1))
(k 0xa3818decd22cd520e4b9c232a127294675841b6caf1bc971fceb818ac8ca72bdcd7444709ce7b9bc28eda32a32849cb033ad9a99)))
(b 120
(b 106
(b 166
(k 0x1273cc3486a6a65a7632a33153f50b021e56cd2a5bb0f3943f50eae93685a7a8c9cb1b2721359d9dd4593a3a8d91d1ed364ed358ca7adf)
(b 154
(k 0x88c345ce2b352452124c264ee4da22489cb5d00d29936792128a8489bc932064e24e6b43e6acb)
(k 0x4551b4fc9337c334ee24f4742d0a339a251a0f0f36d1f111a9a768c91b978818fa1ee10ca508d63b9b6658259946b0ca6f1d49326e77669ca44cf71e51b42d0137ce2dd)))
(b 94
(b 126
(k 0x2c8f501394a31ca3c9c49b0f73d9ac1c4d61ce389d6371bcf73f4652e90ea9)
(k 0x972bceb42cf72b50f194579d6738f26f91e4da843ca165691e68a66959be7ba369ba5e6a936e50853c95a5490e72c0ca3))
(b 97
(b 146
(k 0x772a4a73545d1e48f21c465ee5490e8193e8322c3d95aa3)
(k 0xaf0489c5ca548cadd03ca5d5eeb15d938f2569d61d6793947b37d5e20d47031072a45d6e81c55b277b90e519be1ce4b1eca346cdf196061cf3b2b4e51f4a923c6527c877594ecd))
(k 0x206569ec5b1ac8b2a4a33ac418e23d95a51b841c2855395a819463d9d6cd))))
(b 146
k0
(b 110
(b 125
(b 106
(k 0x41ce2879aceb0fd839e4cd46503)
(k 0x3743a932973ac444fd4f8f249a6a3792f0306f3dd03939466f9173550f05d9abac7b05a28b7d094fb34206a38f840e2a991ed9a85a224d8513744d54528a3a811146f1d4932da3ca3a8ca660ed7))
(b 97
(b 81
(k 0x1cc7b91ab44f1743ac353b8fa38a7c75a421fb273953b4660e818ea6f)
(k 0x4f92d1117440ca20967d44517729b75d0455ee7b1cd5a278514fd1c39d031ac4e2eb5c1ae066b9ca0fae5465ee2072735d2f51d0f739d66f))
(k 0x37c794ec4edbea59d617d111be0e7b107728d5464e5289d64646f3c81c4a74749c7d1dcd55186abac1de7693c0d1945cd71e459c5e9e8ee758a7073da7ce7)))
(k 0x133070996d93703424eb0e21c475499d6378259e47b23c4ee06839ee6b3ad324ab342169ab54cd4760e09135907272647b255d66d888cd55d4250f3f606ab))))))⟩⟩,
⟨⟨(b 154
(b 157
(k 0x216994448ea23074cc2651d85c3c25c873c94947d0f2dd3185a0f09)
(b 97
(k 0x10f4752d49ce541ce75051f096bbd4b859ca99a4e83885c1d3a45c4414f85bce1e3c9ca89a1b2125e8f98e3c88b47c7939e4e83854b1c49d5e49956771ece726c792261709)
(b 132
(b 67
(k 0xef43d273b8cb1147447e0283c85410a7c8d0e85a4e299ce87949595414867709)
(k 0x1ca4790e4250121d3610943c851d44853e16774048f1ad448fa0e8ea1e909129390e3c85463f0b4bd234ecf73952741c09c3e033d10f484ab21d3b80a3a729fe83a8285))
(k 0x43c13d7ba9f0f47642989de80a151142427a7bc7e0286a228e85d84a5a444f72ad3b4050987b1cbaa4a27af790a3e7fa5a277214bd2d49d0b524e58088e8ea93d4612e7))))
(b 122
(b 105
(b 160
(k 0x33c544063e35887cf51f79a4f210659ea3635902579328a8852249f0b68fa895b19)
(b 97
(k 0x1de1eab38c6f47c2130f85bbce110210f8590cdf2b4ee4790af33fc4240b3b8fa4d9025790b03)
(k 0x1fa934ec2d13b44c0ce13fcf327c851038ea127fa02689de0ef03709be630de818a9c6ce31bcdf79a127e9fe21ef3429a2ab)))
(b 98
(k 0x84bc4a32151537d0f4044064ee706385a763da1e939ca80bbc3ca2a519ce10b19404b749d1577a1e2aa1303)
(b 175
(k 0x3cd566f25c7b24ca10d178a048b394569464992e3d916990ff3ccefa59c208b4c9947b21c0c4ca1288222a262a202e13bda2630f39396e38cef42cff68a0655)
(b 182
(b 70
(k 0x101484fd42443a42809fa650ef84a02909ef4f37c384f7809e2a0cf4405c2858e342dde58cef819fa215212dc7955c4eda28090b1b51451ea245c55ef19)
(k 0x10efd3bd012027e8571ecaf21e32f740cf1))
(k 0x11b42cff404ef0654caba5396f03)))))
(b 182
(b 98
(k 0xf284afc852a278a1243b842c69dc057ee741c1fa7649a16428ae7190eef37c28c42839e23bd1937d0a84a2a236872328ab7c791196fc9ca341c548fe3cc253303)
(b 106
(k 0x3443191227a650740423a8ca9116578ce5094e851ec87)
(b 114
(k 0x931ec77926859fe519c28198c339261e43f8c649a24a168823a250a7894e224f6f70637b9e25195e87)
(b 146
(k 0xc69923c23cce84afcd14043c61281a0e809ec38de68091b81932a3)
(k 0x49dee1db9c18dee71a2c9721c1c703319a24ca1e45a8c3d8c64590e68abc1fdee7388951a2a7887607f90bdc9919cf139c8f28c405a278a324c9424b8ca4798d16107539e50123ca349cf6bf)))))
(b 146
(b 157
(k 0x103524544878d8e3879de46612a4a6cf3048e1ee35190e99a12899df11)
(k 0x5fbdd0743cf317e4ec9b81a1e938ba45a1277845c45e654a64919c68084ddcce31ec7d27cad81a8c5184ed0e87cbc9f809c6d1))
(b 158
(b 152
(k 0x11b43d1528c7ba2cb72fc2fd4707)
(b 157
(k 0xa3c547f22c112ab8a91711154b70bf96a2307)
(k 0x879466b2bd1116c2233d87912ab2dc214b610b0f1bd565b9ee47c1c7b91e438fa5b8444c2ab21c7d5197e458fe10b5492d112fca32228b41c18d1204a23c44348ca30aa4ee45aad3315)))
(b 166
(b 152
(k 0x4ca8c7f2a4932fc42e1e3da3a959e251813c3f8cc3d2b4ece54283c8fc4f15c27b7c7f0ce3cc25329b)
(b 157
(k 0x2147b8c90e9b3dd07)
(k 0x1471ed5649b7c3b9c63d90e9b41c5490f07754a5a44a646114d569594e8388cc3ca711954931454c23c877c650f4550a83a12994ad370b2fc2655221536132771f47b09971a6e2a5fa6683a8cb7)))
(b 174
(k 0x35a0f0b2fd1128ce7096c2d3b318d17b946b722c518ff28c854ee16a3a029e919789ee83888c2ce33dd0768aac9d93277877c65a28491e9e94683a2a7382767977c650b2ac8578a029b)
(k 0x3dc839ee7e9fe849c6d1)))))))),
(b 174
(b 121
(b 117
(k 0x85a7d112e50504dd752142616273174ad27808af27c56473938c2b8a6cf288ac44f8a8c354d405366191e4595e9e841a7caf90a2295)
(k 0x121162859729725434602a1a4ea39666383ac9cc1274b911e9582c34136b130d325688d14d24e16732b4a94e5664ba4f0310542d3349d3263966af))
(b 115
(b 96
(k 0xbd4ca86874cd2723c4ad6f19e06d91452dd3f4ad3171a22498aec45294fd3b4254349e070b)
(b 111
(k 0x56af50d224e11f68584aee30b8195a2930b16c576068499cad4357a9b2dc2664e339b27d93a5692aaf)
(k 0x730d9aea62a3a8659c0cb749cad06ca75260d92cce64297b034d95a5ba344157a1265bca426ea2bd446165690ee1)))
(k 0x4442f616819829930c932a4b5364fd0a1cb52f04db64e6279533125642abb114e47ea72ae96a3e9824195d46953292b60684acc6395211b0b5b92a5695e2bcc72b606d3)))
(b 162
(b 166
(b 188
(k 0x1272b4b344c9910b575665895116298c2d3d255294b5055c9b29b2860f95209986e04e62a2b33049e8295a20aacc364e94821e0ab9236baab)
(k 0x2bc4365285a6a98a5a849534d53151e4e991358984db4e4e9ea5305136969354c52d366269fa5e18a5cc364eb1))
(b 121
(b 110
(k 0x994145d42c90a6a0e34d2664eb11132a6428b8a8cbd454f64e95)
(b 86
(k 0x90a128908bc8505939a2aeaf44aa263169b6554393a570d)
(k 0x55c35626498e3197256cfc951ec2e64e49c955596654cbc24aab97a9e25f094d4f793a5649d35264893dd2b89858a7b554ac2ae42989629a864a2e567bd3e1673)))
(b 106
(b 186
(k 0x564af53468a1aaca5682b4c18282d248b2d502688de57933292c48282fb04654c4af4c9a27b8ea1eec146839abc8958a5735)
(k 0x2052b85ca427ed1949372c52b8acd52113f85a5697a6eb1a86f13f4b92164ca2e69973091352c489586a6aba86959214dd5d1e32b15d8592b291ee4c9628acd69f13))
(k 0x4aadd2b2b49b1a6419724a9923cc24af2be5ea1a2651309598a269aabef13f5929385ec9cc942c78a4eaf3f50d2cd72b1))))
(b 171
(b 186
(k 0x27ea09a63d95e81c151142c5550b58a0a26d735ca825b90e88af4a88b92bd332f4b7546829ea2a2a78542e22869a69902ae5f4d4358a18a9d69a82d1)
(b 172
(k 0x2ab4f2bc222e15569e13331414d32e4939fa5d0313255972c3078aab4f998c92667e69adc62899444255565e926c518c91b4e9e26ea4aacc54ce7ed1)
(b 165
(k 0x58d3d6f4fe4615f338ba06c5)
(k 0x31e7eb1c8d0352c414d191a5ea68ea88899c8d0d4ca0629f2127ea795e86c8d3d40de2950c363a7a5b97218b1740e0a041a552f3f1cd6f40de259844ade3daad4f2f5a343))))
(b 165
(b 121
(k 0x5eccc49e5670c2c27f179da625ea465789fc34af93c1453d6282a1a41a4ed1)
(k 0x1c268aacfd40cb11ae86a06182d749d3f40cc90b7c2d6e9f95a81b865258860aacd74c4c92ccaf40c263894167e5998e68a1657a06b19a9fa99))
(b 166
k0
(b 177
(b 115
(k 0x9fac41aef7ac96e4bb648716f0b30c5897a57a163da1a9493242d0525e2327)
(b 157
(k 0xab21c4ecff44d2a60cd453e6668858aad3b9f97a57c2cd7)
(k 0x4aa62ab35c45a4e85885b8e7e56ac422d6a22cf742d626096656a3449d31274c1559ae27f27344b32f4ad3651b29022d573f859c2829eea8ac66b853e1682aae4f11)))
(k 0x1e2b516227e952c49d85a5e939ee7faacfd444b3051657053dcff4a85897aa9a629f9cc93436167ea22c5)))))))⟩,
⟨(b 158
(b 112
(b 168
(k 0x106a317e9ba76a7b0ebbace669812bca32b4568e6cda39ac399063399a5d95e85bac5653b39a3610a4f2ba8da86653383ba3445568b5c559aab)
(b 174
(b 90
(k 0xdc8f48cad2471b23e8ea629b82168f3d4fec68db8c5c48d9eaa28ca3f3b)
(k 0x2624f85a3a58c4f719cd1b027d3d1d55a7637a6e077a3a9e9daad573adc68d99c3ddc63b8de9d8ab31e36cd0e66399a8a946498c6ad))
(k 0x25f3342d1d3dc9ca26ababea1a7e8fa669bb3466a6e4990689844c7d56858afb358e3f432a275d4751119397ae2a6a8298a768ea26a92c627a26850c786ce5171b)))
(b 116
(k 0x216eb1ed1b22cdf4cc27271136221528b45cbaac8a32a4e50f74446a8b5651a2ad0718c7b2a418723889eecd24c38d1a9ca1a97a267ba2ccb15)
(b 110
(k 0x15241216839f5111c487992839746113b87a2a5688585a66839dc9d15266a1ab8aea96a9aac93b19)
(b 108
(k 0x1bd8e351140eeab3244a4ec4493)
(b 118
(k 0x19b1539d070718aa0eab1fc11132b8c7d8a992a3)
(b 120
(k 0x88b85c71551c933ad0b049c6cca669c6c712f37a3663832c7cf75351d51cfd7183be1c891ce16ab)
(k 0x18c1c622df2144b8e64690acd06491d4608d90526759952e9da4e057879951111432b8d334ed160de2f2ad1b25ceb28c8f66aa4a1)))))))
(b 160
(b 126
(b 151
(k 0x27c4be3292976574e149e7a958ad2bcbba3a3e59c54e73f51b)
(k 0x31c5f98e328d74317e5595e56c9c28f4d878bac6d598f9ce14746c3e7a2bc196b2a08ba57dcd6b15eacd1e2b190388cb271ad3f45e2abb))
(b 112
(k 0x83b75372bcab07f22ec685a3a89bacc72b49d8b9aae162eabe569164f431ec74d544195164e8f3598c9d70f)
(k 0x23ea92aceb24c5590f127278d68da2d0b30d52758f256b1cc9119638f2319d6af079394e2758fe13b5950d2783afc216eb68a2abb)))
(b 163
(b 142
(k 0x21ea985a4e3f916c728ca7334889463e8aac1cbabf20eaf2148391346ce74adca99a1ea690e41d75345138caa2b3)
(b 152
(k 0x8db1cc930cbb2cc4bd478da3ecd49cad)
(k 0x59afc578a3c5d27444cd46c073a3995570f63976df29a51a322cd9a6f99293893c3c15584a8ccb1f4a57e9b91942c28d318da763f8e68491666c7d3749cdf63976e3)))
(b 168
(b 154
(k 0x27aa39cc834bd667928e57851ce72d27a399e4af4749d13d4fa56cd59986e509d6899a19a9d738ba3195ebb1664255e5591a4e9770b)
(k 0x2ce5e3da2f4337d0b49ced3849b9668f8abc6d875dc6b59c3c936399564ed1cad6ea1693a5e5da2e47cdd57832a8edd35d1f39c791bab31c28eaba9eaea3c9757ee5))
(b 155
(k 0xe3aa994eb123519766fb44b329e6198e9397613d9dc3d2f45c8d6f82a4866529c731e4ad709ae1518793a3caaea5a66b34fc9f324972ec630a899552c317187abdd70b)
(k 0xaf2cc8a32d0c0f31f5fc9c194b363956579922aa652acaf61c2ca39ce4b897995a2bb)))))),
⟨(b 106
(b 132
(k 0x1152248742ca343c8522d093c410f4fa89e242851a0c8587a4e23f5121512ff0674a942299125990a0699ea0c872142790a898fbdc418261aa1e78a122990a50890a5a84884f121512eb)
(b 157
(k 0x3dc8d4252d11933a16299d642a5a7e94684c3c19de651a167e90a84c1c7991a429ee5388790644bcd671b)
(b 112
(k 0xf78d9fe1ac7ceb40d6508fc04357b9d61028322c8987cf4406169683bbce3645a150909e81a1e6ba0e8587713d1d2148b07785c3de715)
(k 0x18c70a1e338c677284a722a0ce6b9851b8790a8187720e79a0222a7785c6d097097ea3))))
(b 85
(b 157
(k 0xef42d17464f713b42dc2a09fe83a2279951505ee8b9fb1b12a5183bf033d4fd2f5852d8c9fb0f)
(b 87
(k 0x394fd3dd0b0e5859671923e7ea4a8e8ef43d018ccbc209ca41c1ae1ef750453a3683a3b038c93b3951743d51464f780cf4216eb80a0e9584f636688dec74adef21)
(b 197
(b 165
(k 0x242eb26c3ae42c71ec3287a7293b90acca31ee72a9298a221a2633dea295a42350c639551484e768a1e818633ad0f639ee13)
(k 0xef59bccd145ca335ce139ceb18e236c704d253461e8bbdc155de1a94672a3a3d9cf03090c5dce72841bdd0f18d661d69528c79445a307))
(k 0x2031742ce70d17590e4d8f651880c650f444e512b80a1f215991f43c633ad2b07bb1e0285a1e759ca51cbc47dee75a8295c846b51))))
(b 157
k0
(b 71
(b 183
(b 177
(k 0x41ce7404a89163d8fe43d3f47c835984ee1f514fc339071f45da2f7)
(k 0x10b3f50135cd118c175a2319ce43a56eb0e73b883599d6438de3d8fe0ba59224a968bdc185d67384ec7f0f405e60c6b33ad1746e0e47d0f2342261eb311f4590e46906c71ed0727e87a3e54b45ef3d))
(b 207
(k 0xef21c40632f743ceb0633adc243916279fe465eec728c0c6438f2e18088718d0b154e54b51543dde394877f9fa23f153f5eed1)
(k 0x46511cbaca5d1541671b8892d464ab3d07bd65a28c9e7153f423f8d31d0b2ea2b09)))
(b 177
(k 0x2b5670742c1a30f47ea20838fa2ed1216c631d5af7)
(b 87
(k 0x39d0b46d1729c8b4ad0f3f4344ee9e885bad8e958b1b9e3ef7)
(k 0x95884255ee809e6612447b868c04a32cd0b31cc21ef0f41cf33d1ee809d60eef7688f6849668d946838eb41d0b49d0f11f80a1ef745dce5d))))))),
(b 165
(b 146
(k 0x4c95485575213148893e4993d174511e44f6168dc858a23721718faa3)
(b 154
(k 0x39acd3b3344797e59a8422d664f90a479263d956cf1357baba5f932978fae5)
(k 0x146c53fcdf4eccf35c991667f9ee71a666fa7e9ba2e9387fb94cf49cbb51afc5c62e619de2f65e90a7a939c611f728f2f743cdb37d4608b5fc7cf7455231370f17e87cdc315ee718f66bc9dcecd)))
(b 156
(k 0x14766a928ba4f1507359a1e444e72cd7eff0a68f8ee9b849a7f1d75a5e2ac9924c8b2f47370c2c42ce304f1cea2b3758774559a738bb47cb339d7f0d)
(b 164
(b 174
(k 0x39ab4a344ca71429b08b739be4d92ebf49c299363b8771e53257c5321d514d47723a9a98a8893dba21d660a38f34f7194ccb1a546ab)
(k 0x45a8d15133274fd332cc2fe3a5d906eb46c28e668986ba6d2f28d3d44c254a339516ab8d85b1ec8b20c8e8eec546d1326c86a3a8aace9ba7eab32dbedd))
(b 160
(b 177
(b 126
(k 0x474a145d471468d33c2e99e14a3a5193240d4433f615464234a9676890a34cf28692aea272704f2e8524690a3497a2499f350a3c94772070a9aaba0a75b51c7b959cee5)
(k 0x5264ebf29c7b234e524ea4a3aeb13567a8693a2651b745d8234bb494754661a565694ee1))
(k 0x127374fd44c47dca8994944e4e54b344359a8e830d9b4f1571d4dca15181c685a7a8ca710aac99e6ba264f9a855c74a385871aad3d0778f8a6a7838ca74f47d3d519cecd4764f0f))
(b 163
(b 174
(k 0x4f1dd466ba76b9a6e4d996e34acb344ca714f1dd1f2f5c6659369589f2f5be6bb34bf24e9da1a08d4fc9c9b37e26a2a56dd)
(k 0xa339d4519673b74a1314bb3950b45c1773926e2e9392b44dba55a16df))
(k 0x24ee35598b0f0935192e0c4d264e42926a325e365683b93e53a14932b46293e559964d8a249a8e1ee1))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x22000300000008000000000000000000000000, 0x40000000000000000000000000008000c08c8808880080000000000000000000000000) ∧
ClosedState 279 (0x8022000300080000000000000000000000000000, 0x40000000000000000000000000008000408c8008000000000000000000000000000000)) ∧
(ClosedState 279 (0x22000300800008000000000000000000000000, 0x40000000000000000000000800008000408c8008080000000000000000000000000000) ∧
ClosedState 279 (0x80022000300000080000000000000000000000000, 0x40000000000000000000000000080000408c8808880000000000000000000000000000))) ∧
((ClosedState 279 (0x8000022000300000080000000000000000000000000, 0x40000000000000000000000000008020408c8808a80002000000000000000000000000) ∧
ClosedState 279 (0x822000300000000800000000000000000000000, 0x40000000000000000000000000000000408c8808a80088000000000000000000000000)) ∧
(ClosedState 279 (0x22000300080000000000000000000000000000, 0x40000000000000000000000008088880c08c8008000000000000000000000000000000) ∧
ClosedState 279 (0x800000022000300080000008000000000000000000000, 0x40000000000000000000000000088880c08c8008000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x800000022000300080000000000000000000000000000, 0x40000000000000000000000000088880c08c8008000000008000000000000000000000) ∧
ClosedState 279 (0x8000022000300200080000000000000000000000000, 0x40000000000000000000000000000000408c8808880000000000000000000000000000)) ∧
(ClosedState 279 (0x1000800022000300080000000000000000000000000000, 0x40000000000000000000000000080000418c8008000000000000000000000000000000) ∧
ClosedState 279 (0x8800022000300000080000000000000000000000000, 0x40000000000000000000000000000000408c8808a80000000000000000000000000000))) ∧
((ClosedState 279 (0x800022000300800008000000000000000000000000, 0x40000000000000000000000000000000408c8008080000000000000000000000000000) ∧
ClosedState 279 (0x8000022000300080000800000000000000000000000, 0x40000000000000000000000000008080c08c8008000000000000000000000000000000)) ∧
(ClosedState 279 (0x800022000302000008000000000000000000000000, 0x40000000000000000000000000000000408c8808890080000000000000000000000000) ∧
ClosedState 279 (0x22000b00000200008000000000000000000000, 0x40000000000000000000000000000000408c8008880082800000000000000000000000))))) :=
⟨⟨⟨⟨(b 163
(b 183
(b 117
(b 126
(b 179
(k 0x28d1451e4a8d4d4991741ec6f1f4a24c8ba85147aca0214750e8d6f3769aa8aea0523ed1e8a55)
(b 83
(k 0x7521c22a4c6f2cc990de4c90e499442c8a2c5)
(b 155
(k 0xdf24e535456f977474cd51)
(k 0x79c7c6faba39d1d0727244cf74968e9d9ba95aa3270bba297e5993227cbb3cc4fb7cdd46934a39ba04f94e2692d1dbe6b996a8a6695a0249dee7392f3753309f6faba9ad1d0183893d1de761))))
(b 121
(k 0xab2b26c1ee8d1a8493e8aec1ce34b51f464b2d510f5991af3)
(k 0x5151449a2e79aec878374a3193560e79a3e88b5c9b2cc5fa0e73a2e4052725dba87c24798de3a8f6439164d86f9c4b326c13e4f0739d7ea111609ed738ca11ecb36aa2e4d87135d1926c77425ba8d)))
(b 187
(b 126
(k 0x89a1428e3e76a565da6ee308fa8e1e95bdcdb0a3c4d7e59a56dd0aec063ee7)
(k 0x26a61b8caf32cc545c6f946509666b8a173afcbb11351a16629be5da4e11f5190b87a6eb32edc6d5037cf23549d5643dae28f4d5155524cb38491add))
(b 207
(b 186
(k 0x3441a359514851c5566b8f25695e5098a51c3d090ca76c2ce7)
(k 0x10b1e68f8a7acd594661ea2b5c329cea29ee5099343ca9233595763ecd3448c94699879acca34ad1f466165f8ab354f747da2c517e859ba9bac20dd32d561f09))
(b 97
(b 247
(k 0x2331f669574f39cbb03ee048dae85d996aa9cc4c17f812eeba46c9c3e8aa1552549e3219b0f405272ed1932d6449e4b09)
(b 186
(k 0x41c0d702328ba919c688d75094046b9c60caa92b4ab1e6b25dd348d)
(k 0x8b3543751a43c19566acb746ac7ce342d571301961edd4056673a165d9e6d7080b757e85c248ca6e9988cc8dce719e60cab312c4aceeab1ecaf8f883b755f38cdf39cbb3ce8ecd)))
(b 87
(k 0x669e5ba68a8a73a1650b0c232dd55a3e798ca5084673b0f39d3342cf36b86e9ef193cce7514a11f59ab31e67b952464df28cf31458caab0b33561558fac5)
(k 0xab2ecaf47ce733451dbe839ee998a2c5dcebf068aad1a69acc2aa5d2ccca4695a578fadd))))))
(b 175
(b 142
(b 171
(k 0x15515555aca5f9943558423f854accab0a5e1aa4f512f47fa168097b49)
(b 101
(k 0x2fc4ed7e5e90b014ac28e268ca570746c4e606aaa762cb194ad9aaec3c43d7a29255114655fa7327)
(b 91
(k 0x16587a37193cccb2928caf4df)
(k 0x93b0d8f4649392d33454c9d134e5561516bc9cdf41d135f88dc0d353cd0144d6665202a4a0e66b1eb082655689144592f632404bf594c314441cbf49d5641d66991c4cb59))))
(b 132
(k 0x11351c464df89c5d592770f47c556166a9be5d8bb8bc2442d265f85962e57aec89a123898abf6f832aadc727)
(b 172
(k 0xdf41eaa95996a385d97b2b93b540b332d55478d8a3cb5254ecbd4d53783a6693883aad970309b28606166d52bdae4ba4e10ef362832a0ea5abab30c58c9ae852652732d570f)
(k 0xd7425074651b2642353250a1e5fab2df04dd9a9971871a1e5099683b34d72bd035eccc2cd4e519425e8f36284cb8d4349d258493b44cdb424c535e0255428dc693a76849ae809942cdc7192f61f1f))))
(b 207
(b 71
(b 112
(b 174
(k 0x18a51cdccd04f6ba665498a6b34413e0668a6c4ede646cf738d9a8b085458719dce61ad5223645b8cdd52d434bcf72784f315a2ab)
(k 0x12b39c063e71a32cd52d0b3443ccf762a126e89981845b8c42bdcdd40d9b1b))
(b 118
(k 0x12713b73a5e6e8e704f71a8cdd8fc25354b5190e3519ee6b88cd645d2a5473fc8f1549b6e82664e38aada30f)
(k 0x4ac96dd26ca7026dc6d193a026fa120a99da570f42d1b23695a168fc25ba51aac11946d566da6da273946c508745a164c9a2bb)))
(b 87
(b 121
(k 0x355664d8345364d28435b091251c3d1b00a59af7346360ab22ccd1e4eeb3224a14cca32f61f19)
(k 0x26ca10464f250c3d66d71198095e598a2c64a14ccbd87c0c0e3a2accc3264a78da060a13bd84af2f459bb49b0999e54b5997a4cc661ecd))
(k 0x17635604d10cd1ab03270af1a976689e45d9be87d146e97a6fa02a4a168da8495a5297a4e5d8bf2f4dd4a4d14bc669466897b0fb082fc6ae746cff42e9309)))
(b 87
(b 215
(b 174
(k 0x26ccd4a556c32848d1a254b143351a5098a43936bd068d966a519e699a1a8082778d6ed15338c86ac4ccd1c71940652b3)
(k 0x22dba9db0d1740c2329961c9cc511361c04b33444d4516cb194cd2f45dba738d71c4592857b07))
(b 121
(k 0x1012acf351503334df28c46e524a4bd3465b19)
(b 166
(k 0x8da3e86db5a355545043d670b404792682cc9f0b3cd012a4a332cb525083accbdb6a8a85aaa5164a7d2ea54c59aca5ed0d4d2168da0f4739e5a6fa4b19)
(k 0x46d0f3cc83a8e94a6680a1679865065b6cb53351471ca45b65b1987acc8791b3ce72aaa5e3ce5a95a2e92a522f54f6f94d41c83a76879c72d8ca8acd))))
(b 117
(k 0x2cb350111a24e8d2852b66c3c46851d27271ed4228f139aa4b070dd739fe879c646851e4ee33759b09)
(b 187
(k 0x11744d010a32859a38c3c8d03561956548b25dc24cb)
(k 0x83a1e0b3651c64f3902669b275f8bb8b9c7094d49ca0e93a1a8085db3492a2ebf84b9c14287974994050740c93a2e50a0680d96720a189afe6a594a3404b2a932740e12dd)))))))
(b 175
(b 171
(b 177
(k 0x9924413343c295675871cbd37b8a775145c7097e75966a389b9a5562f4df8b849d1ebf2bd0b37ca34cd252d)
(b 172
(k 0x256a495426576b89aa9d95643da72532d751039da7e9ba4e1d48749d212adaa24e992b5c355)
(k 0x495475948797b51254df49d5512751ce1aaa5a999d6b284cb84eb2acdfa49a630aa49c2554945124e692ac709572134ea2d1)))
(b 121
(b 132
(k 0xab37cef1570f36d133fc2ee0e93bac3aa1a27b0743529574a88ab0f49c2ab292ca36b4aea92af22485569e87abe599ec8616e1)
(k 0x83aeca97089ea3694a662ab848b49d470b13d5397e90822cca874850751d335961e94acc4acbf0d8871bc49144aa2a2aaced0f08787a0e6fa2f5d4a4d2bd))
(b 91
(k 0x12615f2ae2ae1355467583a95683b85a266a060ab152acd53450320c41dc281a8d32bb12d8188b4b521335e67584f6bb033cd154861e68acc3553b4ca2645cf36695d819debd)
(b 231
(b 61
(k 0x3ce4eab40ccb35ccd132bd0f377a3294a66519a26bacc939d61278ad1de666a06bb)
(k 0x167154345762e43cbf30cbb2f50e1e72d1c485559a521045bbd6693aa299b4c81a2a779a25197a08b79bbd6627707385032aa9ebbd7699))
(k 0x23693a2aab0e16891e439154ca06bb35ccd04cc9d07519a27fa0687afc28c8b5d97ebd0f39d97621e9eaac9981a66899ae68a2ab3)))))
(b 183
(b 172
(b 146
(k 0x930eb23d26518ba40b0209e95cb2a319cad25c8b1cd1a9d9521aa51a3532bb43ca70514fa76759b63281c5269f28d1a4daf406a8d1d4739e952a8a521d4211245d06e46ca5a222c732347b1f57ac5)
(b 154
(k 0x2cd27a7aad132b4bd2bc41e8e45a7e22c53091a2a4c9b689e657aec41d66a38ea7b893cf477235a2a28fac5)
(k 0xd3315c65995f0f1562774749ce345d8153d095d93669893a65ae51d0f37cf71533b45d2724e8bc1d8ad544c2acd75982ce8f0f2ecab35c85a2823516c59da26f3)))
(b 171
(k 0xeb22e709d61c307070a64d538ccda6a4b272568ea890ebd37d0f276938157519db8e1e4c8bb4bdc224ebb1719da8a97a8e5dd45d6d1)
(b 168
(b 177
(k 0x4ed491157107ba65177096655a26132bb2ce76654d44eca255a6a4ec3368e6bbdd352ed1451dee5595a0deeb0a38ba76e126d768d)
(b 132
(k 0x51c126eb48e4e9daed35093b567a083a3aed3b4d45d75b151328e5d9564a946e1)
(b 117
(k 0x1c28d22e9db1413f23709d65f9265985d0832e9647b2347d62cf4334e232865174bb5c47b44c3125d4fb84a222859174551f58a4c87ba7c19af7144714fb84b31eceb26d1b47)
(k 0x276f33ac356760ab66cede65d9d73d))))
(b 160
(b 177
(k 0x50c8509571464939265988a1865d70ae26b99451859a15292ed71288ca1d6bb28caf2a4b31474f90f59a6a8c9e6cd35cbb450eb8785592651aee4e9d849d46bb70887d152728d4b4ed352b59a8d)
(k 0x297476682353f4744cc51cd7a4c95628ecd2f55194c3c24e55946c587a368c91a49e2657b44e1))
(k 0x22d673b48d0d091a35325596687a2f15)))))
(b 207
(b 171
(k 0x5f956d12f43ad32c2a165e9661a6b32f48a434b364c9134d4d2e82fd2f87b45151c30b0959cd67033aee2651c24c8558d30f3852f154d31235d97eeb68a0675)
(b 177
(k 0x598a4579d6799c2511749509dbad767790e6b99a5489dbfc2ee4e9d9ae7799af74d57e045a79e6cd0f787bbc9935d661a50b2cc1670b43cd2869c77112f59a76454d55665)
(b 174
(k 0x345892f47549545175713142e269accca488ab1917155a9e939c299c341e4c31d52728d564359a7092a0a934a558b29)
(k 0x214d31d4ab3849928e3703276949c281c34df04a552c549cf340c2ac934d8e25e9b669b8636207254652924caf779d70b))))
(b 95
(k 0x18a86a2ad10fa0c87a69a1a228f3292f5090a3455769498a10975aecef3852926a94a1a84b15a2578499157b71)
(k 0x25211ab346443cf759933152bd293488aacd299a894b443ad3346a0694ace1a6990f10d77a0e759c26290d5242657686bacd384b44eb61)))))),
(b 142
(b 134
(b 168
(b 146
(k 0x4054349d1d09b399228d90a9e95b354242b6365391e5594a2e92319)
(k 0x12b49cad45d1d46c27b1981a4e79a342957e4791d4ad3659b5c45c675382557b1946d014d9e693b1413d0a84a368e8711bd5aab))
(b 174
(k 0x9f93ced0335cab235431a64d922529566285599cad46c6426b318d9530111a5494e2864f5593e52c2c55842d1637b15032ad092b53615667698d31ccbd22d1a95)
(k 0x4ae764595654c9cf33dc29c9f81a16c3095c9e0622cab474a94248d40ce5859c2ad02da6c932ccc32b6067b98a55847d570b51d1647c9b2a5c31b)))
(b 120
(b 106
(k 0xc2a5244591d46089e8510a489c4087ab5a70b41ce13dcf327a361530f41c4ecf741e6acd1c4d689)
(b 146
(k 0xa540d0946d272b4a926a8ca3626aa527e3f01394f31ca5e94e6690156a120fa9f294bd214c52463307)
(k 0x7d2ea129f29c14b2784a36799169710341d0122d3e878d64b87d40552cd24e4592e5688941d4a79b149594e79a16256a5425391c4914f51d83916e5)))
(b 106
(b 95
(b 90
(k 0x8fb155d18a469a4a5244d3)
(b 108
(k 0xd33d21e69a3252984911c212b1de623d26e1e48a127b9c48f)
(k 0x10b070494f4d2489a6972160e3351a491838699852b1a491464488d2388929b2361e6726a81a0e37a4a80a128ca365f83b92e451861ecd)))
(b 74
(k 0x9adb49c466129ea562769b4f52b33c3c4f52b9f89ecfe3292a4f07071339229e90f4f52f1b0449865637834a25ee5492e47935465671299acae1ecd)
(b 60
(b 174
(k 0x2630b3fc4c50b4491b3d49d07116aba132b5841651a42a0e6698126d1f234cd41d1319)
(k 0x6dc9d2b40ccd47cf33fc53d3d4d51945a3a4da571b26a9589eb963a84a7293a4a53839d2c8d2949129e3307))
(k 0xa513125a0e8ca366294a8903bab67e838a5a7a8b8dbcc306167f847dfe8b386366684d63a89294914ac7129e0ee5))))
(b 92
(b 197
(k 0x41c41e4e45a022b48b1ac6787b5d1b08cd1d2783b9425ca52361e5695215b194d4e51c50183b841f5191746b8780929b49cfae58391a5492acd)
(b 204
(b 98
(k 0x43c8d870c6ccd87c65511c298c044c52f0b)
(k 0x43c0d73587a0e72cac9703599e0e93a361e73147d16668ad22ccd425c2890e52d8de9390f2b48b6b88ba9c8b4b8a72b48b708e1234891ec8b1ac972559b19))
(k 0x1ee95a332709a9c63e4765628f098c9e307045c7d614c4ee1c3011ad12263014dd36117352957141e321ae8b3846b2b52712a9ab36570f)))
(b 91
(k 0x18269225191e6248c2729f4bd1c40e2ad3ea1e2285a698d245a3a95)
(k 0x66a544da4e1a4891f52e4ad9a4589ac3dc33141d450e11a99a3a82eaa4612b4fa2a8d219a4934c3d4ac745392e4d829e6b0742d033352a15a9526c9f25cfae5))))))
(b 117
(b 134
(b 91
(k 0x43e52a3c9dc68c81f49230a546b21e0612b0f22e169b0d74aa069392659ab4f7)
(b 126
(k 0xdef7030e568d9f50f819272150121c37a55c69b2dcb3)
(k 0x11715a4d909838a52149159c0c46c7f539224a95a2950923e0ed747c254c65692252a1210187a3ee3033c6eaf0345d074db8407153c1d2a3a90a4582798443ce6378fe45a54694d966c5)))
(b 146
(b 98
(k 0x1314ed2744d1b45d0341c2367a62a2694a6b192628190a5298b0112261844d0320cf50a3891ae508b8f8e633892818ad1ce8e11946a134776a6a0cf29495132348fc2503405c695)
(b 103
(k 0x9ec4cc34650939446626db0c39aa128988f9ea4b07)
(k 0xdb244ed24d034f4232f7399da49a34c30349c67a4aa322031f36c47e1228c64faa7334359ca19a4f11983b950f428ea43c831dd1a26b0f42507464e52352a9f)))
(b 126
(k 0x18a8739422d0e8d103778d68ba0289898898c3d0e27996851350123643a629a851809f5c6839ca9b2ccaf3cc7513d35cdb3cce60835d768fa4788d21e21e7d46a369b32c3d425c695)
(b 158
(k 0x29c9523c97294539ca8995f1f31439586898a26b98b0713d0a5163e8a25b98ab3089acd168d)
(b 166
(k 0x419ae3ea266d9cc2bdde4bbb4c338c8d10b898a6cc5474953d7683ea1cdb244856198a2544c67a8f887cc5351f6169721ec524e4d48787a728d719ca9b)
(k 0x4acf4ed25d1742507076a0e1e6ba0e4ba3e8488d046a1d366bc3dc6b7314e501f6024abbd367ba1e5650925e0e25423d4a0fa9725536ef3fe3ebf))))))
(b 112
(b 134
(b 168
(k 0x4951d4648547c9b1595163295a12112ab26e3b0b0abc75123e91e4d9763882b60735464554690b3d)
(b 174
(k 0x2a50f032344b3cd47046d1d52529ac234898199a4391e48a12b7027c2d1a41a6c389525290e04f85ab5121c4f348813e8a712250aab)
(b 166
(k 0x277194251d47d334acad085559262b51a4f895a7cad3eb350b0a5ab99a2d8ce489565693610a44a9c9126c8d1c56f1b)
(k 0x11a7d2dd0b0ab56a6632e3653bcd1f147729765b956398ce10ea927c8d66bdd09))))
(b 158
(b 106
(k 0x850c4734553d41c11285878de3999647b3442d124891a38813cd252a248d1c67aad10f7fa7e9e8569df478987fbbd1944e762a31d4f5314544c5128c90a9ecfe164ed0b08d9dcf4ff456368b)
(b 90
(k 0xef8798a8f3fd1b0c5236169ebb43bd0662a365d91a66b8cb291d5053b216668f84f63a9dccd1f4550b1beae18a893346f23466cf45946f99c668f13)
(k 0x15a7b11d2b47b4de7acd27a379968e88f669cab7)))
(b 166
(b 106
(k 0x710698796e8d99a7ea34ad24ca51de1159f99b3534cfd39a3613d36cc2279ad5a890672686a14d0f1bde2394bb3895a910d65b84493dde3ba3207743bbd3d466368387b9c5191bd9a85)
(k 0x53adc9327caf11a9b36c334e649937133bc4c5de8da569a898a147d2367a99bb48c93e22a7324427c6d094d8fe234f746420e868d86b46a56a732d6ee3))
(b 174
(b 106
(b 88
(k 0xe6892349121457e567111b3050a5292244b8d431220873f335124690af7)
(k 0x27b3b71a243b90a10a73184691bd5344a024d89ea349126c3b936854ac22e6ea3a96a995a84a8695a7a898593c42d1a52866bdcb7448514e2671128cb350a6b))
(k 0xef35c7188c9bc15506872145d77a7a0892154ee36badcc508f778d61123e93e45c65c6cd))
(k 0x7790c9eab26a44d293b5de08c9f55313718465567ebdcef4050744e3ecd26cff)))))
(b 157
(b 134
(b 168
(k 0x2e30b45d1f0fa339771d335133f445d1d3399b35)
(b 166
(k 0x4ecc31fd334250b21233c3cbb1764aab44fa765595256976cd)
(k 0x9a9568fa868bcec19e324a95b131138ca6a9996e09570cd44291a539564a9225494b1987b8c55c2cbb1194d59a8e9868596e70976f7)))
(b 146
(b 176
(k 0x1566713f50d293391687a36a2a54cd42426ccd2a4fa4a90a153315292319)
(b 174
(k 0x1c68ea553d1163592a6184dced3d12ae330cce5699a2353747d3d47cd4245566188d1f571244a57191f26ccd144c52351f19)
(k 0xad16e4d47b51e368ba3eab0b7cc51d4394e91976c34cc4c6365da3ea9a468b91e22e8f2ac8da2ee34fe3309)))
(b 166
(k 0x25536a396e7321d0b1ecbb3bc3d90e5ba165db0c608b24491a3695a5d8494a84ad648d4884ac6c6b1197bb350a21e8da3f3542cbb254fd388953dd2b5742ae91acaea28a7b353f4ceab)
(b 126
(k 0x8ba1cab36c4655d55a265dbdcfd047a3f0f9a9768987d22444887aa4fa8f17427c5d28a62858cb8d07)
(b 174
(k 0x9723211f1942cc347d6eef3fd3d44caf3142448577a26a19ee38a7a959fe8389142d353585866a8cced0b11e33a3e9a916e33fc9da3e9abdd0e0a53099c491c52aab)
(k 0x47a5cbf38c4d6165fa3298a12ab315132bc1de8f5f84d52a85976ef46cad559094fdc717))))))
(b 146
k0
(b 172
(b 87
(b 90
(k 0x932bd1f03894d2b46489255564b93657c3ce5136629ee9da267291ad508d9aa7a4f513465518e83f5570f44d1d21e779a74725e62f3)
(b 180
(k 0x9896e53c0c571ec8f30d1d3cc93394c511a629cad50a604fb888703538ce7b9aa18b194f44486a4392b314761eab)
(b 198
(k 0x971ccf344ce320ed50953b4e36b92eb711943a3a838d635cd541cef40cceab)
(k 0x8fa07194753b4c45ba3a6289a9c5570f038e4e61a6e0626daa43cef25d1d3956e11d779870312a2798a1aa321373147d2b3553d46495474cf0f3cd5751))))
(b 134
(k 0xc316d271ccb742462893b8d567293637a2cad2128ea7a5da4f07)
(k 0x9dc64894f4cb4ad1f26c12a8b8f98246b8d0708d1368ca6aef41cdb8784aaae3e72adc3d95a558ab25c51394c51bd1518a8f9a71945976f3)))
(b 158
(k 0x1138fa3a8b234ad0287619aaae1e91b351b)
(b 174
(k 0x19cada9a6a46aac046d8e626755b8c4649522d56569265f936ef36c2ae6a49a8e8b9b69188ca147d49c95234972a5c6cd)
(k 0x45dab091473ea36958a0c263e8b91acd1568b97e899768ca6aafa4eef046d0e4ac7d565f9aa6ba265d95af7)))))))))⟩,
⟨(b 163
(b 142
(b 186
(b 174
(k 0x1162f89ea5a16650cd4795a8593e909dc9ca8688a6a89a42cb18f4465a31b339ca432b)
(k 0x4ad494353525e89a07393dd1105ec868ea7a92a1a22a28b99dd6153d4932d139c89f26657071479097ec68ab39d0344e72284ab48656df))
(b 168
(k 0x96b953542d1b4452f44c2ab1332936298fa7ba152b12189a3e95a92256e528cd73365a9911a728f69a9426ba2ebd)
(b 174
(k 0x39b2c9b435454852b085c0a1a216a19ce5a8895b4d4df50d2b9cc0c4ae5a103652166a9c916a295ad727286a26958712f52b9aa3ecd)
(k 0x223132064f94266a1a117334ae2655a5e88ce50b28e5ec84336429a94b216da50a8a729521476d226a7b34d714f55c0c1beab4c97a2eb96731b))))
(b 152
(k 0x85c1c93824d46e54ed45284c58d9ae81bcd2137c22d7697a0e80a1a90afc8fa7697a066fa569aa46908bf838499cb2d4d4d70934c90e719ae62ce52151636cd)
(b 172
(k 0xa7e04565af2d5146f80e72b4cc1d2714595c3d1b2eccb55842c3d1b37ca341d37034851708b43c9928cca65a42f3)
(b 182
(k 0x49c0eee341d0146d32ab22c8726cbd39472952539c6029c9d3ef738d7a47b342ae3693986599164797af3139939ca2ac07742c3d56e329c46d2766bdcff22e9e5f9e61279abdcf340c5d65936a3)
(k 0xdf1254ae4e718bb264771edbe6b9cacd3cc08b878a65dacde63da2e9387b35cf366ccc9b2acbf)))))
(b 183
(b 158
(b 177
(b 116
(k 0x21cab24cb32042e8de59946668ca40bdc9388b468ce678aca2349545394cce28e939111459575924c6f5c48d3290299)
(b 125
(k 0x17985c7488a6a37a34558cfc95514c8922cd64ad)
(k 0x8e974165c28d2042474b278b2409160b31d264cf30c814d45d85d3c2fc365291a0acc2c3637a2c88ac2468ba52ae24f2a53265093b3dee43a6a6eae28ba163dd172663ae7)))
(b 117
(k 0xa15dab2932cc939c2498d639916991ec25dc2a50f7374318391688a1e8d)
(b 207
(k 0x1326e9954f4cd0113548d4787a76e72eccb143879164b861a36ab24c628a68b1ee9e25d96739770b)
(b 227
(k 0xcb55c7383a26dd2cc5d2ec1cd564caba9a98a4587baad1b5d855a8c9722c7b215970b0f751c2e9331d4d61e4ecdd83a02e7)
(k 0x28ce72cd3b2ad1147c1be2999639c1dba32e3e5d81ceb26593c972a4bb30c8b8591d33c8d42c83d65ce99)))))
(b 160
(b 177
(b 211
(k 0x1ad275255f20d4747c7b1ce95a3a899465252b50e4edd0bb93a26eb1ba1ba9f24cc393a7e24e772ed3f32ca55195ae10592347b1f45a24902284a3474ba0baa354495a5e5754793aed32cd)
(k 0x204334a128d1335f264f5434fd2743d515263a5d2accf19e549322e902a50a3b35766ea1e1472eb85465245a4ba374a548e939393893a8ceb47e6a8d))
(b 142
(k 0x23b0b04fd659a62a6e67a1a8fa7626f5147ce793a2611b4b42d3528d390d327c5dc4c9e7b0f4acac8cb2645d2f686a4a1a49e564ec6b2aca342c327433ca3a91b843594a4f94628c9f2ec9e7b07)
(b 126
(k 0x17483a4eaca8d2b14613f3d24c6f47c7b2560e43a2680af4aca4e86a02e7)
(k 0x652cd1d087ace7a27b0f41e1656bace706bb9e1e51a265dafc2bf1f27d465da368088547c28e9ea4ca58393d93a36a34be16e1))))
(b 165
(k 0x13b8fb9d173152738d0b264ab17e3c94a2959e62bac45e224c91f24c10f11a1a7aa3264a58597ae1)
(b 168
(b 154
(b 172
(k 0x3751d24d6f57d7f1f499055cf5ba4995ae151cbd0c5a1a5623a32aac9326e7b0f)
(k 0x2cd573d4cc955e4e74543c9668a9ce4fcd4bd04fe267a52a9e5689973851d9b2b5ec9c23d9a49ade5f849c5d3b27dce55966bb))
(k 0x234db0a3927272657a2650f08d4fa8c81046c5d464ca4cc585b84bf35cb304fa2abb8b852b7c7928dba938a34bcbf4ed9ae7))
(k 0x71c9d4587aacbb45cc535ca30994b8ab22c932f61e3d95a13dc4c8d7d38d1131546e1)))))
(b 175
(b 142
(b 168
(b 197
(k 0x10b37d1d28d432be528ba9c9396f92aba8494566b031854b55508fd3ce557584d211a0aae24aaf22c84fd3d131890ee2e7269aeaeae5)
(b 177
(k 0xf65694cff584952b2295356153972cac4accf72af28e9799c8e5acd0c959e749)
(k 0x272534b44d6d2baaba4d6728532d2b25ac4ad2aea9266a720ef0d5752b67869cb50d5263a12b55d6ca572a6414e6972ab29ca92bd12faaa5a4d51d46d0b4b69ea491d264e13b9368999779)))
(b 158
(k 0xbf14d392a29c91d22e9f1b574cb1868da4e97893d2d0b3fd1b328aca959715)
(b 154
k0
(b 166
(k 0x42ece6fa36854f411d45e373d4acd3392950d10daca1e4d6569c997272f2619969c8d3ac86994b3f4d67b15)
(k 0x28c23a9527ae544d171b0aca1dae6299e51c3c22b59584aca2a53a5f2b678aeccd1b729364e62627347525375dd0f8e996df)))))
(b 177
(b 133
(k 0x1c2992fd1749ca31329ca7a27a698e8ca4f4a3384bf26cb3acc0c0cb614c966a79c251942f3)
(b 103
(k 0x12732bcc0655fa65e67f9d6194bd28e07590ab2c8d214932e7c5d4cc741e665005323ccb218a0254b3c1c2799944d175325e9d63686222ca32c902e5)
(b 73
(b 151
(k 0x2f499669565f9462baa370c1c50f2e5e9469ca6b031165f91ef3)
(k 0x49e92f342d3b3fc386929aa4e8d40c51d43819fe8fa4e7582ed32bf23de75921eac94f4f6f295a86b0ad2132f33ae931d08b798ff3bc22d56598ab22d763dbcd32cf))
(k 0x599563d9945d79a64eb4d4bf1148128472af28199e8e867c04ff28ccd09967a3a265963690250bce922d))))
(b 172
(b 146
(k 0x1475d40ca90ed4b4d269c3d2704f25d5639a4e54bbc0a3c4cf4d276ab252ad2a4c1d01)
(k 0x52d2741ced5750124e29e9ea3695a14839be87a3693a1a99559962f434e3a8532ca34dc0c2ed161171d8d946ae9962ad5d8785753242aac7b83bcca4a8e80aba1332b8399627b4b4d5015761eeb))
(b 182
(k 0xa337d33434e5334e149c8d996aebcd493ac86a92559ca5eaca9e90a59859c34f337cd339672ef19e8694b01)
(k 0x4c97e9ca6645a1eeb10734a669aa030328cf309f34872cf5274e50f405d6518a54cd4749ca34e606106a52ccbb79af4e1)))))
(b 155
(b 177
(b 151
(k 0x3867a9917e40cd55d0eb4c99a538b8a8dc22bae185849a64bf15da7a8c5754751b35ee69)
(b 91
(k 0x132f303571099174f74d45245d9d9ca1e3844d672f349cf7b08265c2bb334a34d6e269)
(k 0x33de6b319d328aa1e6b6a2e6551692aea1a9a974b6a1a22849a8a3b8f42acbb4c9467b9ae59994d29a90371)))
(k 0x40d3d43c0a3469cb073bd1b3ccd2bd1032f4ab2521f0d4d4395c23cce1779d62e2e129c99839be514558789940d513ae1b0b))
(b 151
(b 177
(b 166
(b 195
(k 0x1748113589a3e9b8999e9ce37686691565994673b4c9711b518815984fa8d327d)
(b 211
(k 0x384558f63e932a19ee4f5c293a4b730f7519325d9ce28ce72ed7ef312fb8a3eabac292a862acb328da7470e15e9023e9467385f93c811dd32a5)
(k 0x692653d03889ad3b084c93459529633de6b7925e9ba864c9ee70ae289947294f7034c6ca583a2f711ef359eda47d)))
(b 160
(b 126
(k 0x159ae8fa929e68fa8ea307b34a6a46851d76694990ebd13e2ba8b1fc7b24c6b348ee3ea6481)
(b 158
(k 0x1869928d0b23c5fb0a6791eaeae2652b45669e9fa72bb09cc6cada7a4ee7)
(k 0xa528c979463fc9ce72cc2d91697a3e9f97e23ca51f5de23a936195aeb0a5559265d849c1cc320d7a5697e032c9eb33d4b53f51a72e1)))
(b 168
(b 211
(b 146
(k 0x1bb432647b47d7f28695c2d2d4e430e573b27c1ed329c9ba49aaf23)
(k 0x26d7f472ac5597e9797673bcc13e55cacf69a97e17e3e932529eeae26d5d24cab29499a3b744e4bf9ea5e16c7d23ca54cc4fafe56eb))
(b 195
(k 0x25ef3334eb374e116b9ea869d856e9543a385b6261950e6a97a46690e2349324dd2b1ba8b9d73d4bee27d)
(b 219
(k 0x46dc24ca173d50cf33ac14add2fe7a9b9673b08f5f94a40cbc3cd4e7097e4c8996744bd1b29dc67b470d24c8b240c741754e374d2248e29b9e61ec951b4a11157f35)
(k 0x75cd5434dd23384474d252932cf))))
(k 0x14faca3a73bcc45d5db4a724c94a265c301))))
(b 165
(k 0x1510386168bda4aa16569384992054abccf43357a8fcd47d0b8acca36163f39)
(k 0x4cbbe3f0345c799c2acc2c5e53d77a2646cbf45c9949ceb3cdfe1d6e74e41d73504c81b48b29c8433d0e139c69b4af239e726ea660f1d)))
(b 177
(k 0x1bb352640cb51868f7166f321c8f349c35928c4d71e206df2ec195565dbccd22ca3501)
(k 0x5c5327d2e20e779dc48742859bcd0321d272ed32a89a42063f01081a648d3cc9b28e3e1a4f31e44556414677839be81a6481d45bb0d))))))),
(b 186
(b 117
(b 98
(k 0xc36fc0cbf3451323c1e44f818689be6f40ce78b895c0ce743932d51423c90e3689a468fa09e791b5211bd32e3)
(b 91
(k 0xc738cf324c8318e8f1f51340ca332cdd25665a7643828e0ecb2b52b13dba68b549d)
(b 84
(k 0x1dce31f48f28d034accb274394ee899c61f46d479964eafc0f2935092e6593a41b743c9328b8de418b64e9a271a2613d3b40ce36290e09f2b22d42d5)
(k 0x1ac8305b2e8da4289e45a0243a849d18a4185fb7d0f40542829a2658bf344c70f7394eea31ecb78f9547d03ca847b1ad865184ea0c971dd7e5b91e0dd4b91c8f1bc83314265265f89ea1345ab07))))
(b 167
(b 168
(k 0x2eb59314d518b4128413abf2aeea5098b3504eb5cdf5f9965ba922fcc3509cb5d0a16e98a2c9be0f6df2747f26cd528c8f5f96f45)
(b 144
(k 0xdd44440eea3da6d492a428aa9465494ed111dcaf55b1c26556728f25098e3d87f9ecc734536bf)
(k 0x31418711275ba4d8f25798b0f2dcad1fc40ce52ad865ba1a63881a7688a92c331eba31c9b2de8b1b)))
(b 97
(b 122
(k 0xcb513446fa3e4790e4195521394509be72a6c37c654b51b4c5012b556a9)
(b 118
(k 0x1071fc195524b896b7dcab6b44a10555b9463f92e174ab395160ca831f4891753a106551dc9b3ca071f)
(k 0x2b46e81dd2e9311f719ca9b819a2798de8991657811c938fb75032bc37e169b41d4223e54c3d0726cd11e4df55b0c4ace781a666882aa4ce535cd540e3e54956b7)))
(b 87
(k 0x3c952ab39c958509569b878de72916519ee40d2b3ddce2acd56881f6330725cab4443ca84a96eb0c85a56439167b9ca558ab68adc1bb11619ca4b98a4695246c4726c8d13646b7d56c7)
(b 207
(k 0x18b0f32e3ea326d3323e6fb9c1530f1fd7e43c6f11c6525c7f1e4e561b7411711509ee098c24d952c704adc70f1e4df558ba639ba1a9cad1)
(k 0x2dce731cab274bf08b61996329564693add0e528d7e47a165496e0cb112a58e1163fb54af055308f23f9ca4bb0c8d274a96e873b0ccb2fc71b1c41dca4e92e3291ad1b2a425d))))))
(b 166
(b 174
(b 142
(k 0x46d36d544cad04e9ac5b41e266aaccc711b4b8770775693c8728d6665aac10f1b6da6e13d56838c6518f2c3)
(b 122
(k 0x151438dec3)
(b 117
(k 0x4d821d4d25c994dc2e62e344d3541519275070631ae6a2766f2b6324ad0e6f9c6142b718a3c8b69b2b616d5)
(b 112
(k 0x796a96c71a8cad274872329784298d0513daab710a6a90246a367895a4e90e51a0aab)
(k 0x2a2c301e50e319429b6184c4f2d538c875b8ea464c55d5354ad2f354b755a1488b02079bccb6320c29b2a4ad2be62992a25ba321be9b4650a9aa8a36d47050c54edbe4696e8392f30e5af1)))))
(b 168
(b 117
(k 0xae9b0bf2c9469d1ecb71199594e4c9966fa16d5)
(b 97
(k 0x181445015d4655b4df39430cf28094630dca5b89ba3ec32dccb2d25a9596632aea5b9965fac719)
(k 0x2cc95996dd2fc2ad96a32dc2329d738c36e96e5d14e5598a1e4a76196e85146256b330e6a5f9bef1)))
(b 180
(b 167
(k 0x28cca78adb415a45d58610ec34c46ab14e5286ca4ed44c29414c5365b9ab550bab0e82137751951309b5e96e59b54a39893b5d09755a76899aa5e96651a5e3556f45)
(b 125
(k 0xab2b4c33946d9e25e93697)
(b 97
(k 0x3ca6c0caa335936b325c263552b556c7054552ab3292d3ca8e13661508c72ae6272b0c509566b885cc525465c651d0b555aab7)
(k 0x5ea827acd52d2a4853946197a3e96606150b0d8e21d6e72cac4d98a137475e96663872c7d2f2acc338cc73c56ea7))))
(k 0x4bc8598731e56132c728ec65e9ba53b0cad088addc64acc761a5f3323eab9633c4374c795d44ad23eab936bd6194638d112051399bd505216222bf30e668ba3210b470855597a9917abf96a8adf))))
(b 151
(b 168
(b 142
(k 0x2cb134bd1b4152b22e8f86a42cb4bd1568f857b0cabab97a8b855d2cbf23d130f296956c32b4bda3c6430d2b2bd0a2b319554655e55d4c97b21)
(k 0x96a6cab484232857b9feb7082afe8a0655fa64bd96a262dc852f64317))
(b 180
(b 142
(k 0x28f3b3fb0c9b2acad0b4c4d21574c22274742a0a0b6d522c9d23caba58d5689eab3)
(k 0xe725e7391926b214ed497ba971f414c30858f8a3a1566a4916468fe4c95665a0a6198a6f82dd74c351c9b22c972b4d108fbdd0ab7415ced508b59a3e5596e0ab51acd4b30c8faa259addeef3))
(b 167
k0
(b 183
(k 0x1aadf4652355d2b2cd4f4dd130c7215a23fa764693637d7b170bd96936598a3b44bd89a5673b7442d66f310baa9ee1ce99544bd42c31d7a3293255844adcc742bdda31f)
(k 0x856aa324bcc52fe2ea897a91cb51304cd66f38c8b2c662ea88b2c64bd5463ef509b42dba18e6ea1673b454b8fa468ba5701)))))
(b 136
(b 174
(b 114
(k 0x852cd33414f1166215e24ca0aab2f43d50a59b5495a5a99aa2236837897ae3)
(b 106
(k 0x146bf13247912418d60ca773d4592748d5189a9855113c99414f20657fc2c4f23459414794586713c5b1aca32250ab3)
(b 90
(k 0x46af4bf264af2046523cd54144691302991e96652756656952dd)
(k 0x2f4b32bcad17e5e96623ef71955f1d546065519aab32f5ba4396c5fa0e568a38cab31d4f751852d469091e6aacdba6b25c3557a51a168295f17))))
(b 168
(b 142
(k 0xfebf1ad012f44ad472d92e3f97a7b997192b4227352048f2ae8e92a668ba8d0b)
(k 0x464b72f50126a8ca0257855c653542cf75bc7c0bd3cd155d9b9e217a4cc645b65aafa6aa38f882cdc9932d4f4ae16d5))
(k 0x1335ebcc5fb74f12dc2cdba73a165b895adcbf3de3f0114b7f9ee8b85b56e59c7d050b74693659b9c5ba224d9670b6a823546d528e28f1326546ab95613c65459eab32a4972b5bb1b)))
(b 121
(b 178
(b 134
(k 0xd139c595058c91e9da862ea3e739e23453b85c1cf314e479ce42a160633ccb4bf07f5392ebd2ac8568946df)
(k 0x12121e909ea83a3696bc56511f234a9799b642a0e739368f17a82a74af11931d314ad0a14ef3089464c6549b6df789368fa0aab))
(b 106
(k 0x46cdf23683a16829ee51b5414f1b78bccdb06ac6cf5405a27998683c7c5186a0794ea6c356898e24296a234f4bc0cadf339a23ccede28284d10b9aaa2a2c65612a42684214a43314150b0f)
(b 160
(k 0xa347caf2fce734505085c1ca39b88dc7ca342d05458d6d5015f5ec851b8fb4676969ea5185ec852f1954f8795ac7)
(b 88
(k 0x8b31d1b3fce728caf4dc61bcd0509da2de6719526d93668a0b0f)
(k 0xe347c3460e71916d53fc38e668995a8dbcc1164db8c8f5fc3ca3a1e639e61a31f43cdf3cd7e5786fb1d0f0f150cdf719ce83b5431cf14592e56bccc73b)))))
(b 176
(b 106
(b 112
(k 0x34521065355468fc6d5704f6ea6ea3a3e51c1cf32b4f50895195213d81459194d499414f22624529ce309e449e50a569eb0f)
(k 0x2a49b87854c3dbe19c7928e0e7aafc1331f799a210744b6d0143ca96e936c3))
(b 142
(k 0x37d0727cc34053346ccb10f27536bd0216028b6197a87936598bd45e0ea111b9b85968e9bc6c08b40a168a78c3e327989bc6d0743c9d5e9528d)
(k 0x45a34f120ccb28cb32bc61851d1a68a17213dd1f13171c3c49c1d7a5788dbdd0728566d51166fa0e20a4db7ce34ccf347d2ebf)))
(b 174
(b 87
(k 0xe323b0ca9041539c6b32342cdc6549123c89b6f9aa468c3210e3209be1370b2dcc72bcb321c52112dd26c633c91b75)
(k 0xb332caf07194d865486a479463444d1a23c8c2132a5675131c31de659a3e809194049b6e8f2216c33447928dc6992a23449b2a5ba2a2a9445be90c148d))
(k 0x3748931da30b3cd173fc36e425f9e661a02df41430d5579a2e8584bb1d2b6e8db829aa47ca34bcff2ccb730cdd689971b))))))))⟩⟩,
⟨⟨(b 177
(b 71
(b 120
(k 0x72bad0742c7297e6a8934fce54bc5d47dd6d140c3960675a4ee708b6fa1672a4e708b8c2c8781a5ec720e3850331936549cea32b27a9c227ea738606898e142ce55453b32d1f759cedd)
(b 118
(k 0x97b7c8c92a6a8d67a9ff3b3ad2728c28dc6779be83a0675aac759be51a87170e1939be83a3289a5edd1d63ad2d546969d9aa8191f40d5197a262c3074bd033aeb2e5)
(b 114
(k 0x31bad432cca33551740ca19ce859aa51a32779fe27f1d46606e3232709ca395d693a0e859472f)
(k 0x3bd1651b8c152a37090b77a767fa4e959beab4bc3bd5675936689076a95263872bad1638cdd35546b3))))
(b 99
(k 0x618aa35134a925cab394b323470956599a41caaf5f9666a9c22798616703a18bf719d68915665946579ba1cb0738c8b50d66590dd34862658b2599a67d)
(b 211
(b 106
(k 0x44d0d1f164692346d4753b49450e067fa4e75d84cb1277f9de83a3e518d2a19bf491de166a732e0697c641b56e479d6339ba51a54112e5255a26595e464e559a0647893bfcef40d8e4d)
(b 120
(k 0x38ceb0eb3eb94d34ecef1d62e9ca348a93e9bc36872b849a374e52c90e51996394eb34cdd1466eaa4fa9709a36818c72e53e9be07d5264eeb41cd3464baa1)
(k 0x1469d966c73ac49dd6978a781a56b709549e7651afd13394dd18e7593b41cef0eb83a4ee528d7e8f2bc13ba4bad035f883c6566519cad5)))
(b 43
(b 106
(k 0x6b63996910c609a27aa48b379463b8d68907a5b8a4b1cb34648b2dd224a9644658e4a996209b444946112a35f9aa819966e95a0ef1f40ceb5990328cdf505493fceb4bd8e61)
(k 0x50afc5b2b4e128c3957f1340cb708d63881a249b39ca128c955b831a857ee30e57596e40ce55994670996d51ba548eb40ce5378e521c459ba7d0da458fa5d50946c3))
(k 0x12d54463aa21a8b234c6438d7e55a54cb30c3acb22e996479874914971a26619ea7d)))))
(b 67
(b 207
(b 122
(b 71
(k 0x21cb2b716c18c135091f4bcb32ca2c21c59158260da5ca30eba58c61b96673a02909e43d4b74bd0e7597e599033bceb699ba911264791623edd34cff4ecbf3ad2ea9)
(k 0x3ac599ba6f9b6709d68f39c1de8b21cc248891418591dcf211948adc8b50b8c40ceb709a6238db2a52e7288913c5549c973c8d314c8b1e4870489bdb62a8f2892771939d42c3))
(b 142
(k 0x40ceb32c7a9527f8fe73a9249d3343c4a91e9775afc309ea689d6b31c2bba4e739fa7a95281868bacf540cc6222f534ca93ae1e0eed1af28cc7c8f9ce70d252ec3)
(b 112
(k 0x1de689cabf0ef38cca819ce2ba4275adc9d2bc85a06878fd38ce75b946d5)
(b 132
(k 0x11f43c1c28743e5e9d90f71adca949ccb354c521e39cef2dcff1fee549e3ebf0953bc9720c631947922290b957e1a6979ca655b99625ee535447e76319a649d2554d217290e7732c69a2586eb)
(k 0x152709032fccb2bce52de3ea309dadd86909c66aa4e3fa0617f032bcb754897314b70a4c75865799630b948775b9cd3)))))
(b 217
(b 122
(b 148
(k 0x5247d494530f549e9292a2428d525b91648994a0a4e9d9a72b39c4ad17a1a4e7f9ce92d8445dea689de97a3f19)
(k 0x115013ac2571f779be70a4e97a3c2a52e81a2275a7669875a1d4d4ecd34654224aeb4adcac3))
(b 132
(b 114
(k 0x27749505191d6729c243b0c951cad520c4bdde4a9d68ba4e445420ebb096506e3)
(k 0x4edead50f5395c24fc97b948934c633553b47dd687b0caf0ff93b0675927584ef3d6768887fcbc286929d8ca44bad1944dca25c8f44ca1194a92762ebf))
(k 0x8938c8b1f4a93150f2bcb718b0b1de5ba329595e859337585bccce56aacc22d0f619463550f5ba2e2333b45d1f1d68fb957ee7)))
(b 227
(b 142
(k 0x1eabf2cceb1466295e13375b957e85b542fe0e54a1e4ba744ddea929965185252eeb3d507729be16772a4b0734e32c3)
(b 152
(k 0x13b8cc0d233ac50dd72109fc2d8647a3e4ea0653525475aae5)
(b 122
(k 0x10b23cef37ce13fd034652f10342dea7e9fe72872c2dd6c3081a1dea85a5e9da4275a9ae3)
(k 0x18af5394af2dc40e86729d61cabf355073acb78facc30e0641cb36a8e328d6e70c2c72a1e3bd1f5b91f42ce56a828e46f5708a2c2d115841f4a1495864e9665bb95d6d1))))
(b 142
(k 0x97d860e88afc12f72a4f073ad7e8090759a3c49c975fa74af14e83812f5593bacdf0d66fc1d1943d7e28d66d52027e892bae4e87a0695a322930b4652b494e57a881c656d554a34950b3ae0ec3)
(b 132
(b 134
(k 0xb78b9c670bd511394495ca9da828bbacb3)
(k 0x1d64e8cabf22e5f906499464e91e6598a5995e63a1e75cbc8395f1338447ceb5f88bc44d33ad6e59b8c88a4e9797e276f58fa0e38d1f4bdc22c34342c5864ae532cd347dd6c3))
(k 0x1fee530cf5314af2dc7a96e708f66595e62c2c51a0e859ca779167588742ce54651f5bacc5fa5e5b84bb6ceb39485c9c42db6f5618aca831f49d115843855599a8e9d9038caddc6c7))))))
(b 207
(b 47
(b 99
(k 0xdd62c9cbf2acb334c598eaa9020d56eb2ccf26f9463a952d1)
(b 43
(b 132
(k 0xb72a4951d4c512a59047c057e5b98e559aa51984909865b9aa708615594654a24186ff8f83fcc689558c7719ba739aa29289254ab195d679)
(b 114
(k 0x224a324503186e73548b38c953ac24586759c6c7)
(k 0x166bf08b8fb1cd53741e57e112ab87baca308956916479ce518ff2705198ceb1fd275f95a578ef40ceb1de95aacd55980f2ef44aaca31de8f49c77a2d8e610c5244ee55875aad124a8fea9)))
(b 59
(k 0x3ace323cc711e639a24aaacc3075b9e965496e13c612458e354c32a5a21deb33ac9537cb749c449d6d155dd485a02709ba73831d566120c475ca89255d721)
(k 0xab87acc2fe3e2ca616ed2cc3051afe3f2731c1e54272956b729a728f2939bad1))))
(b 112
(b 71
(k 0x22cbf206a3013dde9b3c93a23eab459070f354374eb4d8ee3d8fe518dd45906d110f225361dc4d4397e378f63f90f45906b7)
(k 0x3cd1d562d2845538c22e325932c9894938c8f1ae1d74940cef22d56891698469027a25562a8d254a7410fb2a248b1ad566e855ab49d1648b729424186e912ab355032750e4d))
(b 132
(b 154
(k 0xda26aace50ca44906b727c3953e3c92abf32c2ca893949a3c8da21c7b24cdd23cab394cac3)
(k 0x10f2bc21ce1879423f91e449a64f8f649946224f53f5ba579aac32b4384c33fe5e3bcff55a4221e9b34dc6739aab72767ea227a8c32aca9445fe3f9ce77897bbcff10f3fd36893749f37e3ebf))
(b 142
(k 0x95823c9aa987b1413e1e88a3e938fe5489723dd67aafc49d12368b2479c2329423d862c3ce17a8f21c26d134a132d2ec3)
(k 0x3ad8b0f354314ab879c22fc30e065f9c67f95e628b49d8f996a30bf2dc7f8f871adc14b3aa5e3e71a1ebf4d84dc0c8f28d52394b732cbf43dd6e7)))))
(b 122
(b 148
(k 0x244a34644f37c414042de163389e93893a3516385466510b28d19404e74ad52509f44055293946559be23eef8c8de61)
(k 0x80a3d0b244e52b52737ca304ad5aa9859ca8ca4e51aac2a6e28c88a959017094e458a13e9cac3))
(b 142
(k 0x2aca922c539529d354a320e459468c94e8795280acc1fe4e51952809be274e528d254660ebf01466509c9d122c92240552122e549c9d28e0e20e412a4fac3)
(k 0xd5030b14652347d879c23143fdae71afcfd3563ea315680871c3d466a855c0c0c289559aa37c3c7d22e16758eb355cab321e2cd0f6a91621e635b9468b845c7ca943d172dce53ad7ee7)))))),
(b 132
(b 118
(b 154
(k 0xa8c84e549c8b24693a0ebb25c87a0e45a4e7baac9393148d214ece320a8ac9d52728a1c1d3b38c8b55c249f)
(b 174
(k 0x5ba0c9737c779c6242889941f4c65a51d3b444889ff3138dbeab1be51888cfd1943531485524fb142a67677a22b289b2dcab719ff09)
(k 0x9dc2553073952338c72a1a88a265598a98a42829be2529ac55fe848a3c458125b3d504395bf054849f4260f27)))
(b 114
(b 106
(b 154
(k 0x2173149d2f24406742d3d5f85a5f214b50d25a90a5693c1c29f0b90c245153142642869230f)
(k 0x84c1ce30bb889de97a0a485114bc6336d09088cc69e6aaca9ac6cef85a5a13531d3d3712dafa37474fe0ee13fd271c6969ee38a0e7890215370c851a10b70c86230f))
(b 94
(b 146
(k 0x20f274d50d4ac223094c91ae357ce50484ca86a64e58491a829df2f252469763c879234c626c417290e4c80829998dc55d39505215512aa98a9b21434cb0b)
(k 0x2a677c24793dc8d2864684860e8342dca3c82acbd2b49c1ee17213dd3543576eb))
(k 0x43cef04862263204414347970c2cff1ecf7242103214b5ca879e2868f298832975331050d84bac24e8d444ef848f25c48d22c3d3c42a888dc4ca46a5b091e487a5e41c35c2e3)))
(b 116
(b 154
(k 0x1214ca0e632124c95ad509984872439a656a0c0c721baa56932447b08b19e168293549c18d167b88630cfc931ef2f8a8f225f0d2a491594ad8392149c7b43612ab)
(k 0x9daa4df1094fd3b18d2755c1c9788725e6aaaca3a5e938da4e24e0e087548e6430219ee3683a12a32b42baa941d56d504ccc646a8cad0e62246e0e3c9369385b84ff))
(b 106
(b 174
(k 0x1b622a8952415294451b4ed31424444e63c95351b8904a8a32cbaba2a355606227a8c0d749b514f565e52848e269129c08e284a8e97a0b0d07593673c0872548544e64b89e250f4e321)
(k 0x22e17213bd2b43418e5e4d8ce418da41493549471b07338c1c0698dc2d524d9ee4152f3c56583b543dd0b19d0790a4a8893149d2f35612eb))
(b 105
(k 0x1e290a2282a6c85a369320ca341c121a8bc61e84a3688a0a49a0e485eed503f1d46f19d3654475499ee47916eb)
(k 0x9b84b8d070879085a20f252a30d4c5294490b43d078c8839e47f22daa4ec7b4bc93086ced073c9166321d36e1))))))
(b 102
(b 118
(b 177
(k 0x7fb7e2293aac79a5a88aed070df83b9509021aa5ee4da2284891c252d57d474d60ee11bea5a267992f45d277ba1e3dd294bdc6cd)
(k 0x446131738cff0c571c3cd73dce140c44cbb6fa07071277ba126f866c9cb783a1f050ff8b9c67b9be1271eb8c3352771b154b879cb29))
(b 121
(b 104
(k 0x9ea2283bcc82c0c46e2242e0e54b84cd11754a0e3d8fe66b54236f5709aa66a127fa0e9b)
(k 0x28f0f66ca52141c3ddaa8d9fe87a07052349b44419b297aa1e938799ef0b06955926468eb0f1750554a2c2ab2942d052ae3687890c2cf513685a0a3a855c16231b49d5266888a0a2a8f30b4ce0ee1))
(b 116
(b 146
(k 0x4444fe0e2ab2317481444938dc1414b3db4cab234938da662041b839330b093318f60d956469073dcab9fc5449d2185a468b99a719ee96a1b29)
(k 0x206066ab5cdf1aa8d96e819034164e1568bc1d27234c2f7222499ee164611251a6999282a2c42cf741d6e11b076aa267f9be42d1b49c11b852aa42b8c55e620f0b4cd2d49e0699))
(b 114
(b 97
(k 0x20705465254a5150e58391a81a122067944531234e5454216e171a2f094a6e25510b1e48d70a0638e130d10b849ca6b851e36f13dc444e30b41dc321)
(k 0x222a78da5a909ca64a040f2811947170a4c7b82098c13cf541c37318b5c230aac9094e818aa87a12137210b509252551e5c28d))
(k 0x1474f9928ca26729124d9aa84a064cabcab)))))
(b 157
(b 114
(b 171
(k 0x20cab1572f4fc8d107170e370c3cbf354132a995a670341ceb087c4556499361551a2e931104bb445330b)
(k 0x997f91a90cc507242d73dd0f0f28da5a4ca0e46c0c8583c91a43cac234f28893699b8d4b08b95a5f0b87a627b8559e487265294b51111155926439333121a90a6a94a3636e1))
(b 116
(k 0x4cbac45a13334b54b1cc09196a6690a2de66ab7c97055bcd16819263dc6c1bd0575a2e57a067b9e65f821aacaf26c7b1fd3307)
(b 118
(k 0x1164c91e96a070f1ec7f52c2a58a2a496a12712227b55936df14762a122acf6419326b91f07)
(b 121
(b 105
(k 0x5a8b37d0918d86aba5764294a7a1167095442222e108ca2c5509c3c6d41ca8a8b093499c4a61e83a12424fa5461a384f33544f5e66a93633c3e4271)
(k 0x8b389d70f01c61e793de4282a130711b4b8e612f1123c79121128e67187819cdf214447b1b50983aac232f33552e39826cce7325c7d1b45d23c8d879172ac9b0ab3ca2f211b60ea7))
(k 0x243474551346d1742446d064c8e646ce24db84df)))))
(b 167
(b 116
(b 97
(k 0x8d9fc709d6ad11754b7c2a6368a8eb90a6686a22b7109aaad288b028a899c5d2f565279ea4307)
(k 0xab83b549322d474bcf72fcb70d58396e97a420da9f668de5f916eb15a9999a152d524e3613f271d73b48d3383b8445d5e669ee8da5e4da065b9162dc6f22dd620e8db34732adc27b))
(b 114
(b 97
(k 0x10f1e994d71e441dae87a2a70a1210375dc54135d113295428288936e132a0695c34262e132a1321)
(k 0x8190ed711b195c29325683a4e7fa0687872a223924c67205038d872c1d1143e16ab0612b526256eb3dcd52a4db335568f0cd3ad113551b42d0940d567b))
(b 110
(k 0x20ecd4cd0b37c19b672160e9b40d0f2643dd0766a6681a4e6fa1e85932d5)
(k 0x931ec45e0e4b99a87b541d6793360ea8aae33a367a9169383352e33c1ce136d1eab066c1e7a3b9ee46d0f70a5627b07484f71f5aaa9156458959927fb7ca7354f740cf60ee4b916eb4793ebf214ad))))
(b 172
(b 114
(b 97
(b 183
(k 0x4bd36e10e14dc2531394424ab71a4ea7849d1ce35dbac1ca70d54cb111d693a9a4d9794f6228d)
(b 173
(k 0x88aa2651e51b081c1f028d)
(b 63
(k 0x8d8ad65290cb5127a92a52e50e18a865aaa52a8a7b1108ab950938cef5d919495313c93160519544446628cc244c5c277c54ca40cef46c38e4aaac25294551b71)
(k 0x107c08f51554409bb299662928f309))))
(b 87
(k 0xd7394499021e92e3cb84a70e131872a231b1ca8b1c8196ab1b1b6a74fcf70dce51e488a6a8b1691b4d4911050f5448b121839e48aab)
(k 0x23526e122ca7097c6dc275a8e539aa95a4e4581caa5073ae1eab)))
(b 110
(k 0x11777a12909be9922d0f)
(b 87
k0
(b 116
(k 0xab0ab45b54931075588d2ad5a4b93ee113f41d562194b49c0c7115593675d7d33568f61e71b425173acef49d1699)
(k 0x3cc931aa1c30f3bd52939be6da0e4b9d63dc22e1e7138435516708a89a61ea936d564fb149b)))))
(b 97
(b 116
(k 0xad799d6ab2bc9b1ec7f06588a128691a909d68b08d7ba1a848e53dceb38d214a531234aab7)
(k 0x709563d147424e6418aa22284994e5458febf2343dd7172a1a908aca22e149ce5485310872aaa286bbcca0ab094851ab7))
(b 118
(k 0x6f16a132d07125dde5b9d61df173ad16ab2ec9f22e07a710ca91204a390261558ba709764fb3455)
(k 0x3cd5af751d564f99a1d6ad27dc2bb046bdccd498713cc59354cd1d6879ee388ca390e281234064e5235091c98556b7))))))))⟩,
⟨(b 155
(b 177
(b 191
(k 0x2b75d5c4eb1be87a4e2edd69a9660995dbc4852cd3579bfc08b54bccd5a399693a5615aab32d477584dd74e324c5750aab33e1f0b)
(b 119
(b 158
(k 0x42932cf564d749ccd1594c91a2c8c2bb13246b2c5851e428692a6a2ac877a1b511ae67d253265)
(k 0x55c9c85855c2c9587bbd3544cdb3fcbb35cdf02a30d93bbccf4ca0e6f9e2bf09537d1e6da6a26a857bb3411b0b8984bc1cc32b5768799aeb))
(b 95
(k 0x1d6551f569354cd41cf30554c9225e99a3ed645f936579b65b9aa799d666d444d8ca979e65d9aa758715148d669e371)
(b 87
(k 0xcd9abdd0710e6fc3cff12286a7a2cccf9abcceb12f799ae939229aa1a4ba7675879a45354359a0f3a7a4ef73bcff42ca74ac612659f51)
(k 0x1846943424c8f2a8d2a90eb42cf35d9de8797a7fa6a86a743ae4e79a1a67897afdde99)))))
(b 172
(b 191
(b 174
(k 0x65c992ccbd06f2a862b6cb30f57b5d34d75091ae9d6479523a8e2698cb51071e053f94826cab71a8e3292ed3a8a063ac2ca9b949de75b8c8d04590556b329b03aeaea85)
(k 0xb351d514a429f514da4a46a7656952e132cb484cadd03356aa659495753b595750b291537692a4595494d9535134c5ccd54d84dd952691a6a9d9e681a15c31b3acdf))
(b 187
(k 0x14f049a5702304934bd4934cc557ea2e12ac097544c74f5c4216ba9ea932f355c28ba4f1b2bd3f3acdf17a60a8a939de678e10e1ae92a8533f025998a38c10b2ba2b855908592b3c4ab16a30f)
(k 0x24e8dabac109d9c2f3356375102ad157ab499e41c1c35983af4ff274dfc090a2347126485608e140c3cd0a215c25798aef354eb37c1dea2e050a2159e70ab262c3ea325)))
(b 157
(b 174
(k 0x30409155bcc8742d84708a248844d759eaca8b5103158351514629552d3acaea448d4a82a922cd25551304c55c5bf291f44a84ab14cd276959d65b936cf40ea30d)
(k 0x98c5c1c2b713b7999a9b96ea3c353d3fea2a291712a79848a5cb7054e4ea69ad75714edc30337ccd98c6c60a6a429bec092ab8c1d29))
(b 117
(k 0x21f3137d07136779fe40d455453187a26c08d5103315453ae7a779c37126d7963d4183a5420699d750a2073d3fe62a380ca819a53a7b9235da8887bbc468ca488fb0344d2b2d22e49d51879c329)
(k 0x14745a4af344c2ba66a2e1a29d41494c14c4bb5c53581a8e94c6c5d8b0a153d7999b0715da8a4a60a528684c6773d51d0d495e70f)))))
(b 131
(b 191
(b 165
(b 87
(b 197
(k 0x4d46fc0c8b4bd272bc4ee1ef3216256b387bac46e6ae1)
(k 0x1cc8f2ad2b40cc321e70aa2aaa570b09b61916e71ce2ad1544d0339eba91a161371b2cd1544d2b37ce79aa5a4910f9aa1ab9a9e99a3e29f0d85ae295861c3dcf75))
(b 92
(k 0x1c2609c4951d4890e72a92b510aa43cfa708ea44ca4a5070a1f71254aa9a8da3a91243cdd4d4f32cd0b384fa027b74eb099a54b3d2b2608da349124a94b15)
(b 112
(k 0xd28b21e5544c9ea9443e72aea6a52a26890879ce7a8a99a7d)
(k 0x1c60644a6c95aa41856e75a2aa512a44865e1e499e84ee1e9b09dc7d0faeae2858c0cee6b3d3994a2369b1c48f89238a2b4f4e50f0891e8ea369520c2a952cf556dd))))
(b 157
(k 0x151385133fd1740c51e5a5796f0b1e61e6ab53d1f435c27399a6e9fe95a26aea7210eb744c0719eaddc2ab81c6c4a9767fa1658cbf53d611fea7ac31d39de69ca5715)
(b 177
(k 0x10f09a92a8694add5597e619c6ff335174bd3d39c85ac24796642e9e71a5e2657638dce4d50b9ebcca384d68f3d26d2f3997e9c89e90b0f475392cd565d9ce264a52158619a952cc852ad3939dc703)
(k 0x10b033fd2955c6d3944ceb39c5461673a727f847b9d132ac156eb3d79c3c4aa360a3da5514cc2d2b215df0d))))
(b 199
(b 177
(b 160
(k 0x2a3271ce44ab256982f3335352ec55ab28f96e8399a952140f3336ba8508583a54d2255273ccfaa4879ab51b49d5152cf48d9563388fa3cf350d6e4c83ce3e8f2cd174bcdd45879932b32559a65)
(k 0xd6dd3bd0d38d130655da9e5f8accbd3215665294952fc5fa660ef304fb752a59a5e42885559ce5284da64856183ea6cae8e697a1a99254a52acca2cdc703))
(k 0x11bb8b74f72267381072e9ab74e742830da4a5214a95267b071c626e8facdde70a067592a838196372f44d03545ba5da530d))
(b 103
k0
(b 187
(b 165
(k 0x3ad52c105c6770f9ea5e8d8569c455479ce952cc3863e21e41384694ad561d70b61a1a2dcdd2aceb3850d9781c30fb8b026fc2e7a85)
(b 157
(k 0x1c6872ed133fcc34bc7fc6c37582a8c54435134f50a60b021835d1553d1f491434156853889335071208aa16db8aba41155c697d452b0f)
(k 0x564ee6183850b512cd0f22cbf7197689c345461e86a869a9768ba2693866b02951276ea1e8998666b062af737c3062661845b053542cb346d56719d6ff)))
(b 119
(b 177
(k 0x7b84db0cab819435654979a1e690f347a2697c3501043994e246cd46ea0643a029a897b9de67d)
(k 0x6eb7cf32cd5152440d716fa922ec7d83a6535136598f36e9770d07159952a4a0e93a469aa2e86a2701))
(b 87
(b 165
(k 0x10f9e9ce41374df43517115599ce25e412ad03384618f8c386d4513)
(k 0x59bfe1e8399a4da3692a2673cd43c4ef86a3a73897bbcf75862a75a4e8713b87a0e236ab4f47d4d5038ea2625a6504154d461a21a34893514f62af311d6e9ce3ea4adf))
(k 0x116ab39d0f3c49a8d2979e3154743883acf78facd0348d0d376026f823deef343d2f40e2aa91493c51d79a064d9d640d1f3c4dd3ae1a9923e8e83ce1e83cb5e292a1a75)))))))
(b 165
(k 0x156d72744293ac0a647d2fc1f5c68fb844798671839d9a9338cbf97a7a10aab4f4b34be1e1251f70cc44bcfa4e9ee275c259956c5)
(b 157
(k 0x1bb151be55a6a8d96e5dbfc455d642aa29f92a6e96e99c34e10a91481cd5642b152a2891a11a4aab2719a8970e33e98acd10aab47535235bf0f)
(b 164
(k 0xb33bc42c3d2f45d1f39d1b37c454ef4e9bebf1be2271542d566b90662a36dd)
(k 0x17e8f274ab043c5315479675930ce31361671d75a2e899c697c2ce1042ace1a8da5a2ad1d42e1e9382edd75930d2f49d131355599a899768d8abdcdf)))))),
(b 168
(b 223
(b 166
(b 197
(k 0x2c737384ab0a77093a6a8a72cd566715b4fa768d96604143e9e9babf7529f3f536169b06d9948d316bf2d0694e99e55885b46b1cb49d9b685e04cb47)
(k 0x1398e9a57545441ace9daf2c1a8ead8534d32d4944185aace72165e9cea394762a2a67b0c56d0bc090b4e54d4b51a4ad3b2cd2d47d8ad5))
(b 181
(k 0x10b0abbaa5b1f45ce119a9fa5add0b779a2e70cf4df)
(k 0x1aef343d1751c6696e4da6a4b9564d5de4993b42d35709943b832cd4dd3546f2cc9e274ab334e7359be8d1ba79a164782cce6f39e98677a0273b3c599ba4d956156b37b84abdd1f4f5c2c5)))
(b 199
(k 0x778cac2a067092252e0414add6a9560e16a9562ec0cf7289ce1ba9ac0ccb4510d6ea7a73c746eace89881aaeea61a7a73b3ca29c29c8e7386ea32a7a8ea1ac5)
(b 215
(k 0x51451cbd79ccd0333c81a8a76b269199f15474a3a6a2354533dee2ad8f0a29d124c3194998189add50d8eb742651a328c38e99ee7)
(b 231
(k 0x28ea2acb8511d9689dc3cf748c879e66f9ce9396e70c7517355659e93f2768aa512d37d566197a899aa4e82086422b3c34b14654acd539)
(k 0x7b9c33d6356529ab2a7a8097a3dc7d969c2c50594e9ce9aac651e5a6fc741653a17ac3354c52760745)))))
(b 165
(b 223
(b 166
(k 0x46e7aab956b33740cf6f618558d9bf1f13b97a7e6ea369589c994df4c63e39d1b37d3f9ea6c9d9668d85bc6c61bbcdf8f9564ed1b6e99f2d)
(k 0xe305bace1e8f9e6d725c4b5165ba5271bbcf712f799ce236ab6eb3d1711f6a86ea6ca92ae1e77a2ec5062a6dba4c4c58fa6671952e1))
(k 0x95a069c9c22ad44376da206e747cdd43d29a89c22cd032daa8aeb3b4a4e14b6630d1f4455c6779864b85e9f58a558f7374e144c5723d9ea5))
(b 166
(b 177
(b 223
(b 71
(k 0x96aac990ab7b90f4ed4e5b4bc154429aa744c956b384ee730f29d368715661a3637d3b978b72adc73f)
(k 0x2ace3274559364e9aaaba369793c4e55730d9a43d5628a36136e3354ab248a3b350f37d1b9ecc41559655a5e6f82a9653a398928d))
(k 0x16d4443e7aa286fd1e624ea9561504196a20faa8a7b815168e9cac385151b6931504ca9fb4e4ec3428f695e56d98865b0a5a1beabd1d611c7390cd9d986f71c64389e4a93a6fc3f0335))
(b 180
(b 223
(b 189
(k 0x874bcb351d0b166a399151c9311a32ade1662b8cdd23e2361659aa26eaae28a8e2cd8ad5136708dd234d64aa7470966a8a8e9e851194a785a3e16ca721c82ab)
(k 0x10b47cf14953528e8f9e33910b9d8ca62ab69891a535358fdd4558ca70a629f98ac691ab4a722ebad6453158d3f3148d63569083394da8f3d))
(k 0x55cf52d0ab859aa61d149d059cd6ea95ad296cc53927230cd538e3e9da4a9e933412ea19e62b0c2d136d525c83089d3882ab2754a10e652a4cf3170b51))
(b 174
(b 231
(k 0x12d374e742ce31f442e7e719b69da5a23b0b38d3b45e7aa518d5464abaa76b69675d4e35465a98859b8d3b36c13753236eb0b9edc438d66969be778513bc8d78826eaf752748d4b61735)
(b 207
(k 0x55c753b2a52d0dd55a7e4e9662cdc66da56a51ce9da5a8ec3455d36669b633c651050b548d3b156d64e5b71)
(b 223
(k 0x9ac2d5b3c56136c2ce7685cf451e76739de719b69ece458d539e96e9caf2186ef78ade37dba95953535571477195e5b9aa70aae618104a69b234631649555e46172d)
(k 0x29475350c36dd14baa9a8ea8b2d27e2bf3b44d2b56cdb55ce7baa1b314e42753ebcab619b3573a8e6d88ecd539435e361))))
(b 156
(k 0x11f0a796a3e959eeab2f4e710b5588eb7d3739d634ad36c32dc26dce9f95747cab2dea293a1647d5142e5b2f04e5372d514f749e3e5bb8ced)
(k 0x6067b47474dd32c544a529f4eb19969a84f987474f51f4bcab38c26ede8ea8e65c2ee32d033662f11a4ddb8a3e71827d8a8e8cb713e89f29cab26c8d32e6b39)))))
(b 160
(b 174
(b 126
(k 0x14569cab0f19da8e2971d51d2da8a5f0d45c274efb093f351f40d6ab2a5124a9264395e0aa658a8a393d3f71)
(k 0xcf579b71f1716798aa906f7988f38d9e0f8b6a2a264d5deb30f3459ba4996e8d171338528828f435526e93513d0b23cef46c13d9e9d9128aa5a2af754b63a77dc566ab))
(b 156
(k 0x152e147d154d4b35445b513979c28bb3527)
(k 0x8fadc8b2acc316d47d6eb3a9e6e9e6898fa122c0a83354355127771a3a4ecd10b375ae186f33759ea2a269385c552f355885aa48d708a3dc42db394b6e2a0c34955147d44d9b1b)))
(b 158
(b 174
(b 112
(k 0x769c6cd33d47474d73bc0decd9da1622636ab44c2c6ab719e28eab68d84de5aab1bd47234c585855cdd475848f44d573b6768b)
(k 0xef2ac19b472a4c547de273b8c8f843aa463089459beab55caf78cec70b0255aae9d8c6a391a18ccf234d725c399125491aab3165b0b))
(k 0x2a29925e59a7e9d91a5494b55ccb4765b0b334e712d4e5325594e2db1f544dd708a88ba449daa7aaee18599662a271b19a1670b77b022ad479899667a4e89c54df))
(b 156
(b 172
(k 0x4d96f1713626d35255815b94a8b8a994b5127ea88e64aa2b7153545157c098196cd5570f10f4bd368f8a5a5f719682db2f47dc69b296a2e1)
(k 0x12f161545365bb8ca52ccaf16d20a3aa6865104959aaac45c456568bb8d3f30d9a7695e938bb96e8b30c9b24ced2bc7890ea892a96aad1787823f3971bc5c30d))
(b 186
k0
(b 157
(b 174
(b 146
(k 0x1758ecd52d2a4552949a84db153b9caca2a8106a6cf50d574765b7112d48a7a9f9c6529574b48d3366b8109b8d95252a569fa1a1c69b27d9b51)
(k 0x9a91aab314898b344cc52a48d55b8cb709b2ae76135b0a6e2646b74e706b9d84fdc5515ed5b46c8f6f8a8c34911047d13eb6b028adc5c6cd))
(k 0xe76689dd453547d474bdc31b12d4bc97d45c26f98a8ea2b0b))
(k 0x5bc6d0f)))))))))⟩⟩⟩,
⟨⟨⟨(b 103
(b 168
(b 99
(k 0x2e21486a2258a6592e87a8add594e72cc375ae4198a70ac25d0b21bb3d56549594ca65ac2a2c5428a77314b226cbf1ece132996bd09720e3a0f6e120c933bcca99)
(b 75
(k 0x4545d1aa47957452644c91eba9bec787ba3c9b20d015e9ce65070a3d7a3d8bac5)
(k 0x156ad19c972449ea8a62af41751e6ea2b6919422a4cc0ce12f5aa17a292651e6187097e8f678bd44c5ea3cc324c5ba64ca55)))
(b 165
(b 71
(k 0x87bcce12f48a92e5b8fe549b45e93273aca45489264a9b8a7408f67bdde67797a4c85bacc9924cab818971848b264f76e825cb74cc7dc351)
(k 0x2662a309c2551b42753630b14a92ac5991e2e9ba136479668a9ba6913655986a2cf))
(b 156
(b 177
(k 0x26dc65b9e661a262d0c34d9668f8ae798bf47a265782555d645f93655a8a0ca742757e17e9d544e33dcab819515c5814d5652ccf32ae1e65)
(b 157
(k 0x52cb71b44c6068f9c24d61f8114b8796e4c4ab8191f51)
(k 0x16e8f9c75123d691b49d0bf79a4e5796ee74cc4ead2c08655d5814c4cf186819c6979ef518fa2699854a6c8b0aab72bc9d25e169907393a9b2de06a59c247a26bd)))
(b 166
(b 177
(k 0x1c6552b4ab2f46192e9d37c5e93a5592e619c74521e7195665986b8cc47b9c64c8aacf27e879be4c97a8dae20f759932b725cdf30c4be1671c3ea226cbf43ca92653a65)
(b 174
(k 0x195454f5590bda2a624c9e26d06ecb52e59a742a6739c66708356ace7a27a6525d2d20d329ae044b9e25b9ce6989d6ea4e0653ba6d7a043d4daa71add6751)
(k 0x1272f4992a4194aa96ae2988329549d5e9e217b454c4993c6d22aca92dc5ba9c972de5b952e112e5ba6267a66a31b)))
(b 160
(k 0x1bb131c279aa51f19eb749c11f3d3c5522a2ab599ba4c97a6d9a70f07996e7f43cad22cab6b843d1e55152878ab5146d9f15)
(k 0xa8a62e1454194c525cab33cb3a8a2a968da47d2d154e311e62aa5352cf030f055aa5c251cd72ad278a93a62a3a899be1322ac7c3c4ee24c8b2ad1e8aaa4d32f427a8ab5cab45ace1ef3))))))
(b 95
(b 99
(k 0x21a85994690939a4592463a20e69224ca2498ae7069c3cba2ca2a808920e703454c5404d248818a69127033d595452445d83b741266abd)
(b 207
(b 173
(k 0x2dcca991ecdd474ed3145d39c314262a9328f)
(b 133
(k 0xf727a738f62ec0ce323ced)
(k 0x46d330333c40d32693ccc506577a3625c732dc610ca6e97a9b878969326580831602dd42d2d34a2a52c5ea1e24845606b71ccf33c532650e647b3cab711036ea1e718ef43de25e8ba91)))
(b 63
(b 97
(k 0xe315a5bc0cf1334819e277c75851de8097a8388fc04e62070b4351f39cf33dd075b99413d8981278e04c23e837c1c19c614d8fe43d1b4556f03b8a1a8d)
(k 0x107819aed51ec18187a37033dcf349d019ea522b5138ab743851a4f9225ba3c5d21e5699e4f96e46bc422b031950f3bee2838faa28cd3848f124b732c7d0c0c0d36899e24993e6146922bd))
(b 219
(k 0x4c62af345d27384ef335292068aa1a994045d206103839eecd315aa79806e71817b88d99b15819318082ae7a670469f535476e2492445d2660edd2e29aa2a48a02bd)
(b 117
(k 0x3b571355353ec1d150d530a350113665)
(k 0x22b0338cf715662a6a6d91a48bc4691be8a9ec878f6739ee0aba399e2a79a0294815b079edc415a7383a2b35249e2dd0e606523606732dc8b3499a2b4fa99))))))
(b 71
(b 207
(b 97
(b 173
(k 0x23e81b34cf25c989ef1b375270e3789ee4e8e32760676c3c8a9c2819bb0110f47d034d9669c92e2db1547d6e9393aef)
(b 203
(k 0x24ecd3bcb78abdc779eec0c04f13851d)
(k 0x5da16f73bcf112e8d99a939be77c0c47dde8a9e21662abcc166f385bbc9d879be66866bbcf3384599ba71ced41808859de730404e7814d9015ba364b880a0d5241274548e65b9560771)))
(b 105
(k 0x3dd0f0c58da4e86a0287bccdf33419b718097e17e479c68b24de64d96e43c8326e06e71c65ba1a08b8dc05e646e06859aa2ac8f2741db3d208d269a1a8b87acc87847a36c54553f86b0a6fa92f1)
(b 99
(k 0x93bdc1c2a4884b230ab8bdd0343ce1474a2551035397e478aa43d033bce74d887bcd033556669073599ba9ca4e103b6dc62b0d08abddba73839c3d1b49e06d3)
(k 0x4042ac73598627391e3f9a4f10ab1b51e669ee73a06769670d0ab879da739eed3))))
(b 99
k0
(b 191
(k 0xf3549de809e3811e686965435157799a93a368990f3860278a644560678840e2a80a64dd3c61a6d2029ea2a779e20c35e9f4b33c4a922427a612089e9055299819032648dbc4dd5d52d86acb39)
(b 97
(k 0x9ec54df3bcb8c051315225f013bc93a48a9869b444d8d8aa02b2a1b3902f5d51383a1a16f033dcef44e2a39cdd2a47bace0255)
(k 0xbd040607073bd1546cc55ea6c3524c8b25c5d1bab28a74e4cd8a8ba890f32cdee86a06368baa9)))))
(b 99
k0
(b 63
(b 191
(b 97
(k 0xacc5575085cb5de8a9e20fb0f1c71546e0640ce3384a980dc5273261aaa21050149d2dc790b40464e1f153c6b2374ef42eeb0d)
(k 0x10f33cb31de8a9a6454d3819e22b31586a343be1680a066e8735ea4e1ab03404d38a9e27d0e74a6a25e871c0cf33b62ab28ef4351d4b5e291))
(k 0x1ba6145441474a915277a0670a0237440d3647a02bd17529159a4b0ab8c54a28e9f4454fa5d5038e97689a1a80859703071ef155450d159a4c04a299))
(b 97
(k 0x1654e410636809012ea34a5a3e92246c0e737122a6a9862a672808e630d2d354db0d)
(b 112
(k 0x1151a4d343446e0679a7243602125de0e75138d013b4ef87a2481a72549f477a5278a2a91)
(k 0x1f6069b15280b54f3234e31159aae244a72549151ee1af101b62a9c9f606808879868da4e36c0c86c0512dd)))))))),
(b 134
(b 172
(b 70
(k 0x27942473845b9a283975150795b95b03)
(k 0xdd498d651c1c8722c22d429d8f68b91e43bac3cacc2dd2a2794609ea36e90e1fadd45a3437a766184f2dc5b30c9d1f94645822dea3cb44a36e8fd22ca33d51540cb730d0e9b))
(b 186
(b 154
(k 0x2feca96aaaa8ac282cec4ed435052f68a0a874843f9064990e485494b95add14313eaa96a2b17)
(k 0x2931747d413854d3744eecaa69bafd41445d3651d174ed4d0fee37eb9c99a2e7385f8d67f28c976ea0b0712e4692609e8d5698671837cec8738d3622f3351c506ca96a632b414ff03))
(b 179
(k 0x11729ab2a1e70a929196696a3ef141408b6ec8d3b06368c5de2e746c375368bacaa09666ba470712b5ba3614595b751750c632760f03)
(b 200
(k 0x45e92f54ecfd47cb321d0f08d8b8d65bb9c12b4d455558b9663594670c1c25e2e3d8b6879663851755e0e4387b01e54e95169fcb31dc8323453a1c6f5b987031334b84b90e5d23c8313c7968986eb)
(k 0x11f70b8d494bd1b39cfd4141fe2f0711f4d9ba31a468d843d0e9b739667091f4ac8730d0f2ce061c64ba55d751)))))
(b 148
(b 98
(b 186
(k 0x4c61f0339cd10955fa1e8fcece112e70a43171b48d15b75a063ba5e518da871311f4f24a94699)
(b 165
(k 0x12f0f4bd173840f2c7979d6d1)
(k 0xf263264328309324d0798fa562d4a895c0c9d1b50f2dd0f5145c4bd2e5b9a213187c0ce152cd13ad215252f31a5612b4be070f47ceb43877b845bc0ceb28d3216f314852f4ae2f0b)))
(b 102
(k 0x3852a630fa46b9d6123c385ae4b8b64e98e7714f2654747d55819165f9433d50149c9945d03235c265)
(b 114
(k 0xf2531fca742c6b23487046c0d171065631831c0c932fdce70a542fcfea692e4587f8b91a85837c44b34c92f40d0f3848d31895c0ceb2350e65)
(b 118
(k 0x3ac7784bb9dd697a0670a54879a273c04195d64ac99384ff27)
(k 0x133271f439d422092ad10978fa1ea8ae6b0a024aa2c859de80a4e75986216939945345829bac7723526e1022deb0b319d646a0212f75d0d0b4ace108d859d71f68843a364ec7)))))
(b 120
(b 154
(b 71
(k 0x26cf23f91e3db443d9baa1a16319365f8d6974550705d458fe3d91e359372704be0a7b4d8de3f92726c7f5f9ba17e97d2516e523e68a7e15129b4515979ba25e1e8192f3764e87)
(k 0x22c93c090e7d0fa499163d90e3583c8eaa1276c25308b859ca3c8d62830150d0b13cfae706b72b2c0c679a492e2782ca5d0e24e6d25c7b1e5ca9b))
(b 142
(k 0x3ba5d0b07b4b9166532c89a327ea067a9ca7390f32cd18598c3d61e93a26709e225e06db113729c2819427a9fc285264b8c60f3191f4e11dcf607fa3b94d707)
(b 146
(k 0x52d2b328df073c427ee53197f2343d2f09b4b872c553383a0303)
(k 0x26cdb47c630c6ef27c9339c26e4e9da268789dc650f77afca3043a5db65f946838319f47b21c6d20e793d4838f243a4e80946729953703))))
(b 99
(b 65
(k 0x13ee108ca5e025188b599a22db749309e439ca498d665bac21da21d687395034ba0e5188745d2f18add28c9e9b)
(b 73
(k 0x27c8b083afc9ea49a28791a45a6c96845a5c3d35845e32bf12d4bb749e0f5467d04da4ebf34499278f62e872bac4f03180b745d43d160ff2741d4665)
(k 0x518ea831bc971146d09741934a71ec1fdae419c2759467d045bac474b8475f9660424751994107b08da6b658ea24e832683bc9ebf20683a8ceb32a449b)))
(b 92
(b 154
(k 0x21ce5aca4c3962668a96ab9168088b13e4ebf09b77872d25214cda2565534854193c7c49e428bc3c0a4c06e6651ad2e4998e0862790ed149d0f4d927395972f)
(k 0x11741c4ed364051952e2e87bbca349c45dde87b1c44d468fa4e8084dc065e2e2633bc8d85a0e09b85d2cf541d2149c6da3e5053695c062e12e3fc7c9b49d2b2344ae8a8aa9a4fc1dcae1))
(b 71
(b 190
(b 154
(k 0x21e9b04f1b4612cd0e5054921ce54d92a93b450713b82a9eb0a1e20a835847f4b499a1adc4168aa0a0296aa24146320cdd5469210743414c7454dd546c297)
(b 142
(k 0x4ac5056143d518c94683bc50b14d525ca988fa51a1e63868c3c971fea2ff292a589b47d2d43d114ba825998e51c0527)
(b 146
(k 0x6dc0c7f3bcb7345193950108ccfe9a8b9ca29b0b80a6d27)
(k 0x10b21d0112b21e3e85895b461eb0bbd0541c5251f7fa2687949465134fd0f5ec6b5454377afc0de4b906d17fb1c465367290620eef5ba4e639464aca349cb743a0303))))
(b 166
k0
(b 183
(b 154
(k 0x9dc7d61143b8ac32d545411ca31e86b0d1412f0149ce5a58950c64a916e550527405a212e8b13cc750cb755e1755)
(k 0x5fb5c2fde25196e80a4ee7063aaa8a296a342cd1515e282885a5d5335d4180b848984bb8422e26d139d1b808aa8c6ab92e96b952783a1edd))
(k 0x1b6a33acb347d0f07f759c28ca1e51936689167fa4ebf1011fd360c7614660e75a4e2029b1ad273ad2e879073fd7f18cdb43d4625d3f3c56d3fd154ad0f395273ad16dd))))
(k 0x4662eef08bbd53645e0e8fb8472922eb22e0c6b728cc718f2773a5e878a49850149ce50a1d26ab077082ddc229d3cd112a68a4e458fae70615ba6d0f75c8503)))))))⟩,
⟨(b 134
(b 151
(b 203
(k 0x6d0654d8fe38a029919a59936319c2514e291093a6d0b384da3849f376727b9667d)
(b 213
(k 0xcd81a766ea169b4291e27eb7598e49d14a24c9d215369c8275ef476689fbdc7d2756765)
(b 217
(k 0x2a2e75149d14b152ccb7384334b3a38ba6e98a4993652a2e8595370a142ccfdd29c2248c645d4724cad2ccfb39)
(b 77
(k 0x89d0551404c2a02a8a733d3f45f72e47d39c29665e5397e88fa149d3f6e345)
(k 0x1a4a5514b32549d0a58a8b329441a2a141fd4a3e87ed45754f50a4e8753913b6e96666a7a4a9134e5010e14dcf4fd09b3f8c66695659d150a39)))))
(b 116
(k 0x8b51cb316d172ac7b0a3b353e699323db842ac932cd1e4c8f7070fe598f703)
(b 121
(k 0x21503292549653e9163494a838a29f56d5950a7ac64545524e90a2ea064f9670b09d22d524d8fe308ea1a50a10a9b3ec0409f3f9f50a7a8851fe0e95)
(b 146
(k 0x40d45504cd47427dda6b9bb27292b6c649e8ca16f039889dc0e8a8ea0f0b16d4c52701)
(b 126
(k 0x24e932cc35d362033151d1d49a8a4ed0159b9d1711932a8a80bdc2ac9b428fe4fa32598f703)
(k 0x2a29546449dba8e92aa39ee098c2d6e85464ad81aac1fdce818ba2149d1446522cd341e3226e0216cab29cad2768b2465296681a6e1614a7f1943918c3d0613fb4c7141d2ad7))))))
(b 146
(b 197
(b 83
(k 0x76a862923c4bc2d194044291e839da56b1420680a15394d86d4e50154994186923896d27e724c828e83c4a6c6340c714e50ae5)
(b 103
(k 0x2148b09f1ed36609bac312e1ec691d4873391610b4ba6d0736cd321d0aab0596093654a743160243a322c9caa49b669a3c202a9338f6438a936c5d21d65525074b96e459a665)
(b 133
(k 0x55d76169192693a8e2ea3a85)
(b 73
(k 0x13ecd20c97026d0ae5196ba7ab2f471364e9db2315242a0e9c95ac509b4293a568f66096f03)
(k 0xe22a285c0d19394cd428ea80a0e629ea1946d40d453941263d438ca819038590680849c1ccd72a16ba41)))))
(b 179
(k 0x2eab295242a72c5504596a2a4a726d99b6d16b83a06a4d14d3)
(b 116
(k 0xda8f4f93acd40c499524c93aed15112a920f647a6c9db689d9caa72f)
(b 98
(b 151
(k 0x2a2a540c4e9da97d151d51d2312f44cfa349db4114197a8e81a4739123619db49)
(k 0x4fced1ecdd47d3b52d4748d413149d276514ed59e068e84ee7f0397a1c45d2691a8e97c9c546629da9697a930b10a858c55465e61a2e9493b01))
(b 80
(k 0x28f4b4050b4dd270e5a4a82819a72f09393a7e429caed072d06eaa58ba80a4e858a4c045d06554d05274e5039793e6993f40ce549d2f25e81c2ddb73)
(k 0x1ba8b2744b91e45aac870cd7290ec314980a732f2baa4a4e40c9321ea27293aed))))))
(b 142
(b 106
(b 95
(k 0x34a153d1dcad244714a42158b1910348b2c40c493b90638872dd465429841a5828b)
(b 74
(k 0x24ec304ed36a53ba923aa0e69a5ccd0491a4ee38a74830a3c1dca93a068ea44616daa0a060e56541e32514e530d27959a685)
(k 0x1fa83a1503085818f64798a25d032791619c2c3b883cf54932a6206d9ecc5134d8e3012443d91e4590614141c1d2212f41c1c24c829b3350a52d4140531455494f4e2e5)))
(b 176
(k 0x49a753704ed1dca6692e8096c939866693a4b82756747334978c9aca3a329da3e8b2823693acba2a5053b80aba9c89fd7d5351c1fb47b2aa7391479ca835d729a69b)
(b 120
(k 0x35d1d6b48d036694b27464294d63e90656916c50a52d8936692e4187b1aca527e0ee5)
(b 99
(k 0x20d1d145528ba8ea0659b5c93a969ea8a4aa068eb3435a4e2d9263daeaa584f4d92a45b1429a5e8aa3aaea32272ae9a67ae5)
(k 0x22c315163f8da9c88ca146d66a6ca949c394a54d8f6358ba78a5c9e91638841d4a6952cb642a3a26c8b2a5272733d2558a27ae5405571750f1372f2551766a3d03)))))
(b 126
(b 152
(k 0x4ed2715d599261ef6707bb38ee8cc8c9393a750f11949b0c2156647821d162323c8301ba3ece419ec59d66499ad374e832a932303f9c90a43976368369f46547a4cf135d372f)
(b 160
(k 0x9db99ecbb2dcab4641ed47499865d95606b4c9949d59cbc4f4ab729771709d30c9635824e569f1acbba395a4596e13aaeace8ca92e5514653d957270394e3674ea5e5b92a394852551955a271f)
(k 0x4f53a55936e54044d8d63d957271da9396e97a268cc0d0f24e8790e2b49312635a4e8caac1ad563d8a8aba654e4c54754543a6e06db)))
(b 152
k0
(b 166
(k 0x41cbcd7087619067693a21cc34656756d13274674b842e7aa2bb48712e9d47d1944dae5d9ca9b10a5981a4a51ac914b93a7b10e1370b4ec87304a71952e851c5b6ab)
(k 0x49aa556529669da3a6d92e7f829a95176ba1eb7))))))),
(b 120
(b 81
(b 168
(k 0x242eb1275f85d1ec9975a3f1d374859ca9d94745)
(b 132
(k 0x11f1517fcbd41354bf54d3b23edd39c4757521f615b58532893d851f3b9ce6a92f48d1f275274d8faeb)
(b 114
(k 0x42ce13fd0339c3fec29d8ee858a4a65ceeb)
(b 96
(k 0x10e39638a64c8f6db354e707b36a6c81b4c638ee939ce4ca3e6a93626cf6eb)
(k 0x4861e6ea3eeb34c708fea49a64fd0f42d1f4747b758f40faaf4c903639aa5f9ba474991ec73d04a34c43ae3a73d247b27)))))
(b 101
(b 67
(k 0x43c0db6c7385070ee69a9283b741c23119c8f2c28b244ca25d273ba0eeb2dc1cb1d455d6e7)
(b 88
(k 0x1c32f22d234ec6324caf0c74bc0c93a3e97a56a4b7421ec722c49ecb61454ca264674d8eeeb)
(k 0xab374990971e9d4136eb85a5e5b97e5593c127a4b760e73a3a97829d9515474e775b9449e0663a1edf)))
(b 65
(b 106
(k 0xc721c971dc9322c9b134750933b8d643a321ec534d9b4759469d)
(b 96
(b 142
(k 0x1a675c8ce743d1340d0b48545039759a66da332f274758862d8c642ce549cf66a849cde3d1b5193593b3b)
(k 0x13f42d0f4ecd50ff639ab2f0c71edb673c0c0e7a49746d274ea69853584d543814c8fb998f2f24d03355caeb))
(k 0xab9bd2740cd534c8e8b63eaaaa293a54561475555149fa5e9da474932bac12f72994d57593e81840e3e650d1329aaeb43843bad0720f19404a36eb840d1459d4e5758458f6eb41dba81946c5)))
(b 93
(b 71
(k 0x43c0db697b1cd52fcb718eeb2925195283a4e75b8421d8e339d64c9be51aac5160ea4893a3dd669a06e5)
(k 0x8f759bae5354a743cc740c594ba438f63a8ee1ec8f174c718c25e536e9ac872694665a5c2327b19c9aab))
(b 97
(b 71
(k 0x93bad07136206a93ad1552d073baac8b2dc40d8e519ce31d3150507525ba31c2921c089042147dd6970e521dd68d9365ba2a81a0ee1)
(k 0xee728823ebac268eaa494eab2dca90363a83b9b49a4e94e31ceb28cbf3e99697))
(b 125
k0
(b 151
k0
(b 105
(k 0x8708f4b88590e972ac826d0d418e973b9367503764e5d0d62e8ea51b1c9b4b828cee37b751e650eb209c23795e3298e8194631cd52fceb1418085b1aca393b752e7d)
(k 0x17e8f22c971ac9b1ba75a066a9367d2aca3)))))))))
(b 134
(b 112
(k 0x8dced135450f34cab21d031570b3ac569466896ee5)
(b 114
(k 0xe728ce547d472670343ce13452f0f70b)
(b 121
(k 0xf7033450f22d0b28c22e8768a0607f1fc9dba8f94685aa423edd938e51e50b688f62cbac8b8a0a54e7344799389d1e6162ad4707)
(k 0xfe68ab44ba2e07f89c9dba3da067384ba3d191ec7939e0e41c5d47ca96fa1e24eeb2a4e744d0f48d1f1173f9d68f9e52f68afca3))))
(b 106
(b 125
(k 0x4ba0edd2b4d142d275251743c3911d56a1e8a9a2eb)
(b 98
(k 0x4650b41c6d27487a2e8195edf49c0cac75485910425e4f1658e2d1149d2ccf25792ad103498a30d649a4e8ea3c8ca2c82790e6113f6e9be3c89fb74ff209d66d1d58e97)
(b 71
(b 122
(k 0x11928d2711b6e9275cc9352db67fa5c3ae5e9fac28ca6e8ba569da4e87b44809b6df)
(k 0x6ec1d2728cd137c7f94668aa44edd68fa060c693a86eb3d8db51a169588354cff4ad3b42d1743da2b720e75a5ea18c651a0610e80b761eb3))
(b 179
(b 59
(k 0x8325c8b274591b65498e208726d0776396e43a1e6f9166118e839be91)
(k 0x1ec99244873093a5092a22e63a06db41cd33c8b46d8f2a48725992250a0e5492a348e13750343cb23d0db2fcb7209426e8b26d))
(k 0x1cb0744cff40d0f0db819d6a49a683c9c23f3f7fa4281870b1cff40e364c521878b731e4e3ad27839be7707f9ecbf8fa1e2a4c543cad6ea2e81893a16db2a4dd37d8e20edd43d672b)))))
(b 99
(b 118
(k 0x12e4f2bc8b2028cb367d2c227ab2a8a9265065479069132c20e0e6f8ca599d6708eb4ba6441c6a4d812194e726e9279032a0d32599ba688baa9)
(k 0xeb0f254936dd24ca306b26c7943c8b6eacccb1ba4c8de349523cabce1))
(b 92
(k 0x26cb307f8c9b61c87d1755243d0759936dd28ce104da5e1611732c04ad70832a16a975a566fb1ccb09da5e1e688fe9384aa5d4b43c3b92e488da45c9dd63744deb2e51cea34852f0fe75c9e0ebf)
(b 71
(b 114
(k 0x1558bb9d3b22e9383dc35459d88fdcc9b85bac202639a31b42dc2838e549cd7405fe6d849e86db56c20d0e72b0aa8b449b10ea8a4eff12741a3e4d87b63cedd72f)
(k 0x97c04375ce7583f40cff3ae5e9737ca31d640513465216e9ca81acc43d0778868c9dd6aa878b7ca350ceb49c376da8b3462641c459ba25d4663a4eff4651743ce140e5ebf))
(k 0x1078c936bf314cb3ac2a5ce8fa4e10663b9e2e97885addc22a4ad28685936b741c50d6f2775c8503)))))))⟩⟩,
⟨⟨(b 146
(b 116
(k 0x236690a4d662a88a528ea661ca8b8da0219b59908f2990e224c992e9562bb2345d1b4cd1d4a4d2288f2a3)
(b 98
(k 0xe53fc4d4b0729ed5a91c1d0f07b3fcec9da529392e5691697c2c10aa3629265297a4081a6da22b151148c9329472c0cf71b)
(b 197
(b 151
(k 0x99ae22b2991ee69aec552942d390d2c28fa272ac8ee69176ba1027b14c5952c1c1a6e23ea52b4a7620459528499a4a5266bb1b)
(k 0xba991a459216aca4e5194928cba90a2280887165012f47b1a54a3d0698d8ba428294ba2b85a592366951b1462ae23e88a236ab28cd21ba51c1d4a79))
(k 0x335ca69204a543d0148471242529e452a528ea4e80a2a9c955049c2e8a9cb94992ae0e2ac45174a526511ae88ea2af71e5014be921462d265294041e5eea509f518f2509764373))))
(b 126
(b 152
(b 94
(k 0x17683bac9b51c9595b0f404aca6aafa06a395b949ca7ba5f273f449e469bad6af9367e9ee26e5e2ed273968f1b)
(k 0x3d89681a1e2ecde1d68f21c839ecf751c8aa1e8b2eafc1763a518968188f21c4b1e5035da648ea4e5184a4d28f1be1e28e36c5))
(b 144
(k 0xd70345c26576378a6bf32c9b1ec5ce2e8e8ee11f272648b51d035d9969f22e8d83bc1c4b95a264d83bc9d0f45c9b37849e767746e06ab)
(b 154
(k 0x175535b1320f2ab23c9f3950129cacad0abb991e4990e4c8f21349f3148f24c99959dc4d556cb0938386924c8b834b953e9dc1d014791d4547749d391e52140532bb)
(b 160
(b 186
(k 0x13ebd2ec838e55645d51c7946d326294c9e8959deb265a42949fadd0d25e88a4c8a23c9422e9967b06e4fa36948f224d591e5760bb59659faa3)
(k 0x1171ca49a068e98b1b2140bb498ea069aa8e1269a8f4872eeb22e2691f4774d55d72c549f8f6257433968e659762728ecf62f07))
(b 116
k0
(b 142
(k 0xcba72869fa9aa4f0313565a5623695aacad28e064f98b0f1353ca8a4d8ab0faaea733d077558f72b0ee8da6dcb07)
(k 0x10f1b4d4728f6559330707b559264c8c524cd745c998791b4f539455274d606db)))))))
(b 142
(b 168
(b 151
(b 197
(k 0xf72f5155d42d116052748c1a58f528922a88d9a6ba8eda462e22c28fb39)
(k 0x15d4bca529d554757509b8fa4e14f0b4ed47959ce8ba3b4525e739fa0f695c7c773ad2349ce7accd42ba539a9ce7e8fa07b1266a811647d4d8ef39))
(k 0x2feb2a4c747ea56292cb3f44adfa7727e4e50d795263aab0959e4a126e6a3592b93a3ad71564d41f4a51ee575926d393c85599c734a9460a6bf28cbac5))
(b 144
(k 0x146992840ef0345d2b44d1b8a851afe7207b37906a593b9442d2b72a268e827c6d2b42d0f55d365cd0b2071b4852b43ceeab)
(b 180
(k 0x28a7940d2744d1d1498ea06939fa4daac2bb2b558ba73a8473a7a9ca925452795a422eb149ca8a3b9564d946206949ed399ea3ae5)
(b 174
(k 0x1e4e73549cad28c284e65594645936116ff23cad62d7c1e5564d91651a9c256fd8985120c7926e062ea7942c952b52722c516b92b49d294e4d740d8a4f)
(k 0x49dee8e9feab35cad13593986a4936a1095c9dd681a3ea1a2ea5a5e89946e5)))))
(b 154
(b 168
(k 0x17ea149d130f2299263b8e6418f6c52640f75d85a021354d91495a94f24a996ab06f20d7e4f8d64d9665583dcbb4956526bb0ab20e7e978e6b791e1dc232d31d4cd2f2ed26256b32ec9726d7ee5)
(b 174
(k 0x1590abafc4d3b12ba2a7a9cabe9393b2ae6b030ab9c9cec5)
(k 0x99a72e526cab2ec2db0d94a6a9094a1432929511a4c9c3da06149068985d0f4975d82c87a978e89ac9d5d25d422ac7d57533106ad059528fa972edcb15)))
(b 166
(b 177
(k 0x439574511b9ea6b1d4e42cf739aa84b3a6a5da729eb9437d4ac3aaea39260a1cd5be7b1c5569983e8d3472954759)
(k 0x4f4ac97e3f49b514bb4f5572728c4d9569e997390e75f95653a662b2e72ae730f09e9a50a939fa1569749e8a0d2ab1f6731b))
(b 118
(b 144
(k 0x394116e75da265081d9eca322c9f72c5c2ec9e4f91641ca122ccb3dc9d0f)
(k 0x205773305d9fc8b7bc9c97a528b92e7fc3d1f44c25d76139468e93e8785da3c992cdae55847c9d3f4bd374ad1f1edef07))
(k 0x15b42d1335ca72cca3))))))),
(b 157
(b 223
(b 134
(k 0x85a1e712dc7f12b4ee1e85a6c4d9571f3ac45caba19769ba3f07)
(b 148
(k 0x2568da7e39a66e125aa6a66949d70f14b708e14ba36418c2a197e6fa2b1f)
(k 0xe123eeb37cdb41c15632dd1220e65922c913d8c221e59184df41c43cc2eb33895a369b41dba2b54b22c95a167337c48c1d152dce2ab12b81a1e2169b40d0f70885cc5d6ed)))
(b 173
(k 0x1191de6d91e899c643cbb75a0f6113b779c60cf0f759ce479bb51)
(b 103
(k 0x247434fd15474aacb51911e6aa325581852f43154cb61155308ab3104aeca9770a1e2a8fe479aa4c5d751)
(b 93
(k 0xe196a3b5910b96d550f4a440d56309166e8ab18c8f5f96e25b1970a1f610e223f0baaa2a96ac2beacb312068e839956db709165f9c63851d75a1f51)
(k 0x256611c4cb1ec9f2b48f08b1cd364796e9914baaa9ab68727d)))))
(b 117
(b 103
(b 71
(k 0x1de9b1365b964458eb3849b4b96538d6e6a9047f0ef3f83fafd0f20ccb374eb4b86ec04eb458e41fe0645a1e2067f3ad7e6e9aa61)
(k 0x26ceb1d68f2dcdd40c2fd2e093d64c29731536e302e9fc5b4196e458c2d5))
(b 93
(k 0x83334970b26a90e4e93f031d41f5365f9165b92ee30cd2bd3a4f9c25b92e5d0e14f89f374d583839cb22ea759a45827bbc81c1c9749d366f)
(b 83
(b 223
(k 0x6aa5a2500c0f054971cc452642169b3ace64592e339c62d90440e32469c66119a628e638d2e239da06181a6d1a49)
(k 0x29b1f8592406c7316856b549b2c9c6229321c2ad40ccd22c9724694a16a39cce32090b0e185bb52738cc21c249c2da73346ac0ce324e0441f0a399322c8c2719db41))
(k 0x3bceb097818de3acff42ce647a0f2f04dcae027581be870383b5466a668b9d612681a6cd53ae16ed0e1334e61e84dc2d2e30a4a09b859cc8b25d6ee3))))
(b 142
(b 168
(k 0x39a65815c5411326fae285a836540c92ab285a32a3a8315)
(b 154
(k 0x21b0f45d154fd2f0ab9f91e66d2d33355130cbc294a23c732b53132ea615994933615461b27)
(k 0x48d0b46d6510f4b8e68994b3b49c4c61e8da26cd094a5f02988a51cee286c7c4ea6626c9d4b8fe8d95a899be8a81ce534b25c91434a555bfc39a2a4e8ba248e24c9ab03)))
(b 152
(k 0x10743ccd16e86a0eeb45c3ad16818a8c0ceb668cd52cef25d075fa7404d99d2f0f265d60614bbad7e4984dc0d472659a07187a6c24eeb419ae2530f51d9a995bb8c2dd2795a2a49ccd75837c560ed5)
(b 97
(b 182
(k 0x9b02a98536e31254b23c328455de9b7191a8091e8b040ea6759de7f9965eb741c17149cbdde7f92f758b7add315460615751dde9b3ad4b49cff22dc673)
(b 177
(k 0xa3b8c8f4dd3f42d1336d073b51737caf171778ca19a7f13646addc6a0c0c2ed0d25926818fa06593adcbb7194aeb)
(k 0x75c0c930c275a4e8b046dc5514bcaf819261314dc3d4b4ccad49c92c1dc2730730ed4bd3696a0ee10eb71c0cca1a51ab7)))
(k 0x5bbbcb89dea8a3e80a52e11c2d516e879166aa0eeb25e8b97e51d1f24ca3c5ca538dde0cb669c48b294491a4651651d1f5d715))))))⟩,
⟨(b 168
(b 106
(b 81
(k 0x254651dc530e6db07b958a6cd3f409a694a8a6068ca909faa48a2434fd2ca6c9f)
(k 0x1394d44ab44bb3f5191799aa154904d9a49e729ec87a322724d3f5ca20d7621421134592044b8ae879a52a43d4773072a6dba518f74709e9a54924a864b99a6a9fb1b))
(b 142
(b 105
(k 0x5b50b56475055aca8a908ea950774b91e5d)
(k 0x95936a113c7f09e9d48f2c8f634942408cd1cce71cb2b3e827db47928c733b88593c4d49a791393ea6ae528d36ad05d45c7b9e873175171ee326aa560de791cc7d1ed36a7))
(b 118
(k 0x2aa0ca929c9b2ec9f1fc790835d8ba379ca8b9263993ed135c7b8ae7ea1e7393ea304f8ba86979863aa767b02f708a66a9d67397613d368f)
(b 154
(k 0x4f254428ba1751eacaa47b1e4399066689b47ab40eb5f41a5e394ad39d262e93ebb)
(b 146
(k 0x2435f3ac2d1d27d230de5e9265494e2e976174a32ed3f17232a389c9f62e88a7691b9413e835e9260b29f1d4935190af7)
(k 0x1d44797b174dd2f51d3b394a928c41946f729ce710b9d8ea939526b83da9c41aec932a62ed5))))))
(b 174
(b 105
(k 0x94a2ee7384eb2ad213f44aae63aa362fd1b43a322eb4412b592aa02328ba9c8b6ca5595c4fa253014e61a90b7432a1a21cdd21465349fa8f)
(b 126
(k 0x15a8f28c872ac374b2348ea1f9ce298ba47a5c80887479ce8c86546c7927d462ece40f2ad6e94628c8f4a66a2ea427ec9c6e97a85)
(b 98
(k 0x34a5dba1197e479475f03cb6dba206dd5cceb44451559424391e5f9464f2f421c796890a509465e9946e833a54f23e8de43a36a7)
(k 0x54501614fd4d51f0654a8ee569ce5f97a47bac45cad7092601d34a9c936e90edb))))
(b 180
(b 126
(k 0x2b4852f53d374a344c5ea4e0eeab4647d428d62e8bb9dcfd20cd551bdc3d93e47926439ba4282eb748754b84478f65197a2e90ee7)
(b 142
(k 0x9b0aa3e83ea5d494dab50d4844f602818751a52a1f50e1acbaa9)
(k 0x3db6c28a7b465b69b4753d1527393e3d9563f47b1f60651b54688aa0f751d253b21c9f24d033f90a25e819ec936d8939ecab12f394f6d124d57215034d8ab1d4871f48f17552e1)))
(b 165
(b 186
(b 203
(k 0x27d46759ce5edcc6517e3d9bad71e45d0709fcdb3dcea2e9ce329528f)
(k 0x47ce415a81334a994a72223390a94aca4d23ce14152dd3365288c343de521d6fa6d952ba8375ae55acc8427d5747eb29c9b64da2335))
(b 126
(k 0x6ec4c973ad1706edccb2479d6738ca524f215b173dce728cd339090bad1744dbaa9)
(k 0x39c53952569568b8859469b154db2a6aedd054a3ec37ba7699a221374b858a5a8d3f214a98bb842a66611f214fd334451f618f2246dd23d5aeb)))
(b 171
(k 0x1532342d172fcff0a39195294a768b9fe55ca985a26dd47cdb06dc34cda8a8a9c8aa548fb032920bb49255432ee1a859ca1cb17525432865dc868a2930b50c79075868f22ea43270d11faee3aeb)
(k 0x13b3852f47c0b2ab1d52a24c7720d76eb09354a2e2eca9175d64da268f)))))),
(b 183
(b 165
(b 121
(k 0x359364509eb84525d4ac7d1ef293f465)
(k 0x1e66f3ace1374452ac2298e7ea52538ca0f7abb1cc33acba930f7675295b95e6e8e15ad233dd3b2177d4a52d63a041ef1b6e96e83845c6d394cde61174f3ddd6b3))
(b 158
(b 67
(k 0x47bdcc522ce34ec6f35c873748db24cd10f3e837c3d1b44dee0242110516b3)
(b 91
(k 0xee29029a2b568aa7b19)
(k 0x106369321c2532431ea2a0b141ef0fa88822acf722dfaa0a043dc6b24c2256635aacc98c818c6f59a2cc32dccd17cc91290e11b7b9929321c6f33443e7a6e98e85aac8245)))
(b 160
(b 179
(k 0x114d657acc2ea1e49a6e97a4eb745ce12c68aa4e2eb4d545714f61e23f4d51636c7126738c9a9b0f5990ecd)
(k 0x2a3150b7499924f9566290f27063c7ee628b1f5b9ba57a7e3ac8dadd172bc9d49cc7385519ea570b))
(k 0x3ace141cbab8a526ec2ce70d18c90b8799a839ce43a2e938a8acdbafd))))
(b 163
(b 174
(b 207
(k 0x102ba9da71a4c769c6b335c619c6c53740a4ca24896904209957538d0266849194d2ab)
(k 0x4650155423363408826e91a62cb54518eaaa9a80aeb610c5ae99a969da46a9aa28dd5f4df4b502156f33448d376eb31))
(b 165
(k 0x6ed2cc33cc20652a6aaace8e798cbd2744d03)
(k 0x22e93a16999ba64b1d032e28cc1cf751447c824b51f40e326ea8a79893a328b9eec740cf3376822eadf40cf3376623351f3ccc5063c65e693a52979baf70692058e599bad119aa740ea31b)))
(b 173
(b 199
(k 0x73191158c90471089bcd66519be6498a650df639a2ed)
(b 207
(k 0x1c619055bb4f7325710c843d6649949a49489dc6d274ad297698a5d)
(k 0x6ebcca30999672f24c05471be4123e21eb3344691054740e72858c73bc4596c643149d809c72918a598720c91a114c344c9f21c392268d1049240eeb31174ed)))
(b 179
(b 223
(b 53
(k 0x83a523907bb0d2625b3d38d66057bce7b0f41d013455645103879ee79a826f9ce94853b1cb380a0e81)
(k 0x1564d08724c524a4c92ccf74f47242d032dd1a116b32bcb728ce140954c521e11681194d62790e69))
(k 0x43d2908dd04df81a1e83a3a80a52691157b91a6495645507a0a5291))
(b 165
(b 187
(k 0x2570f584eb4f5171f44c4c32ac924e9619ed7427ac78b9d614e811d65baccc32acc58f8c70eb9e956b32bcc31ba34b161f71)
(k 0x312ae9a440e564cd3d8b8559ee811f44f502439be693163f7144c9e9564bd3b1566ea9a99c3c2ad660c98b1f2570bb8cc45d))
(b 177
(k 0x34a7385574f721ea89ef291147d045819e69491b311667b8599a47d799de439bf41)
(k 0xa8c2e1e7bca54141c1c7a794b2e818fa759ee79a0e44cdf1a4f7a08156699ca06f34b51737c79a82209bf0721d2942ee31d)))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x22000300000000000000000000000000000000, 0x40000000000000000000000000000000408c8008000000000000000000000000000000) :=
(b 115
(b 167
(b 171
worker1.1.1.2.2
(b 144
worker1.2.2.1.1
(b 180
worker3.2.1.2.1
(b 168
worker1.2.1.2.2
worker1.1.1.1.2))))
(b 159
worker3.1.1.1.2
(b 171
(b 151
worker0.2.2.2.2
(b 95
worker3.2.2.1.2
worker2.1.1.1.2))
(b 151
(b 177
worker2.2.1.1.2
worker1.1.2.2.2)
(b 163
worker1.1.2.2.1
(b 179
(b 87
worker3.1.2.2.2
worker3.2.1.1.1)
worker3.1.2.2.1))))))
(b 119
(b 99
(b 167
worker3.2.2.1.1
(b 187
worker2.2.2.2.2.2
worker3.1.1.2.1))
(b 155
worker0.1.1.1.2
(b 163
worker1.1.1.2.1
(b 131
worker0.1.1.2.2
(b 187
worker1.1.2.1.1
(b 195
worker2.1.2.2.2
(b 91
worker0.2.1.2.2
worker2.1.1.2.2)))))))
(b 131
(b 103
(b 120
worker2.2.2.1.1
(b 114
worker2.2.2.2.2.1
worker0.1.2.1.1))
(b 95
worker1.2.1.1.1
(b 97
(b 183
worker2.2.2.2.1
(b 151
worker1.2.2.2.2.2
worker0.1.1.2.1))
(b 105
(b 87
worker3.2.2.2.2
worker1.1.2.1.2)
worker1.1.1.1.1))))
(b 103
(b 171
(b 117
worker3.2.1.1.2
(b 167
worker3.2.1.2.2
(b 157
worker1.2.1.1.2
(b 97
worker2.2.1.2.1
worker3.1.2.1.1))))
(b 163
worker3.1.1.2.2
(b 167
worker2.1.1.1.1
(b 159
worker0.1.2.1.2
worker2.1.2.2.1))))
(b 99
(b 167
(b 112
worker1.2.2.2.2.1
(b 121
worker3.2.2.2.1
(b 118
worker0.2.1.1.1
worker2.2.1.2.2)))
(b 151
(b 112
worker1.2.2.1.2
worker2.1.2.1.1)
worker3.1.1.1.1))
(b 95
(b 155
(b 117
worker0.2.2.1.2
worker3.1.2.1.2)
(b 159
worker2.2.1.1.1
worker0.1.2.2.2))
(b 91
(b 159
worker0.2.1.1.2
(b 151
worker1.2.1.2.1
worker0.2.1.2.1))
(b 151
worker2.1.1.2.1
worker0.2.2.1.1))))))))

private theorem closed1 : ClosedState 279 (0x420100300000000000000000000000000000000, 0x40000000000000000000000000000000428c8000000000000000000000000000000000) :=
(b 123
worker0.1.2.2.1
(b 155
worker2.2.2.1.2
(b 163
worker1.2.2.2.1
(b 171
worker0.1.1.1.1
(b 167
worker2.1.2.1.2
worker0.2.2.2.1)))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3.result
