import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1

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

private def cellTable : Nat := 0x854160902803fdfcfd7e3edf4f97c3ddecf57a3cde4f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac460b017ebe5eaf176ba5cadd6cb55a2cd64b1582bd5cab552a550a75329548a35027d3c9d4e26d34994c25d269248a3d1c8d4421d0c8441a08fa7c3d9e8f2783b9d4e471381bcdc6c359a4ce6632990c66230980bc5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582812080381a0c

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
private theorem worker0 : ((((ClosedState 279 (0x20040040180002000000000000010000000000000, 0x40000000000000020040000000000000801a0040000801002004008000000000000000) ∧
ClosedState 279 (0x100020440040180000000000000000000000000000000, 0x40000000000000000000011000000000001a0050002000000000000000000000000000)) ∧
(ClosedState 279 (0x20040040180040000000000000000000000000000, 0x40000000000000000000000000005104001b4450002000000000000000000000000000) ∧
ClosedState 279 (0x20040040180002000000000008000000000000000, 0x40000000008010020040000000000000801a0040000801002004000000000000000000))) ∧
((ClosedState 279 (0x120040040180000000000000000000000000000000, 0x40000000000000000000000000004104005a0050002000000000000000000000000000) ∧
ClosedState 279 (0x20040040180002010000004000000000000000000, 0x40000000000000000000000000000000801a0040000801002000000000000000000000)) ∧
(ClosedState 279 (0x20040040190020000000000000000000000000000, 0x40000000000000000000000000000000001a0040002000000000000000000000000000) ∧
ClosedState 279 (0x40020040040180000000000000000000000000000000, 0x40000000000000000000000000021084001a4050842008400000000000000000000000)))) ∧
(((ClosedState 279 (0x20040040180800000400000000000000000000000, 0x40000000000000000000000000001004001a4050042000000000000000000000000000) ∧
ClosedState 279 (0x2020040040180000008000000000000000000000000, 0x40000000000000000000000000001084001a4050842000401000000000000000000000)) ∧
(ClosedState 279 (0x4000000000020040040180002000100000000000000000000000, 0x40000000000000000000000000000000801a0040000801006004000000000000000000) ∧
ClosedState 279 (0x20440040180000000000000000000000000000000, 0x40000000000000000000111001001000001a0050002000000000000000000000000000))) ∧
((ClosedState 279 (0x30040044180000000000000000000000000000000, 0x40000000000000000000000000001004001a0050002000000000000000000000000000) ∧
ClosedState 279 (0x2020040040180000000001000000000000000000000, 0x40000000000000000000000000001084001a4050842000400000000000000000000000)) ∧
(ClosedState 279 (0x20040050180040000000000000000000000000000, 0x40000000000000000000000000001104001a4450002000000000000000000000000000) ∧
(ClosedState 279 (0x20040040180810000000000000000000000000000, 0x40000000000000000000000000001004001a4050042000400000000000000000000000) ∧
ClosedState 279 (0x20040040190000200000004000000000000000000, 0x40000000000000000000000000000000001a0040022800000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 228
(b 86
(b 154
(k 0x23e869669f2168da4a5d9fa86a5a56966a321e2da7691a2286a2a8490b46d0d4554f7ea8498a5a9c87a99d1548c79334a7c364a99)
(b 160
(k 0x15644a1b1541492a42c914ad31239aa2e90bec5466e9ca630b)
(b 142
(k 0x7da631b495115954d4e52d48490a6296852cb5314e4cb43e5e92aa30b)
(k 0xc70f525214d312da5a167d91942d7b34d653ecef82a4a266a4c6d4d3ed0b4b61ac9244368c28ba5a928f35d55d43d394c52585b5c233318da428790943d177da4acd))))
(b 92
(b 154
(k 0xa7c7e631b35c1e6a29fa7298c2c42d62509725ac3c11158d3dae90a1a3c911435df25)
(b 174
(k 0x7ca1b2d4953943c86a3287aaa92b5c92a72cd24287b6c1c347969ae62a067ea72678c52861f29236629e683a721af4b244db9f8b736e1f31)
(b 124
(k 0x12d35d034e4f34a51b4848c9c286b0a94aab17)
(k 0x1e3256b96a6d36c195066b96e74a4270a248bab2968ca908f2a8a0e206b74a5c236cd792d544de3608363c1494b84f93a56e4291766a4a7aaec7094a22ee11e652d3))))
(b 98
(b 81
(b 123
(k 0x42cd74a52313136a52878f21e53143d9a6b9a3051478fa4294a1e6ea323ee4678bdc97a3696a4a91a2aeb)
(k 0x3ac91214db3343ace91b4f2339ae6d9e25283cad59a7f10f3dcf294a0a788da52b4c9887bc562e90a36878669e43de3e879b6163ddd6b7))
(b 84
(k 0x1be2e51ab4669ae949d73906b98d4628cc319d5a529b27899a7f1ae8b9662c8a345c7b134c53194ac7)
(b 83
(k 0x1ee7969a16669f675a0abd09fa3ebd35cfac73d445d4a5d4ca3c99e87ad41a6793189a20679328faa3)
(k 0xed2b9f46503c9b4fa2c8c6c733ca5063328319e5466797a5a926548b2194de3da441e4fa5494685))))
(b 100
(b 134
(k 0x1173dc7d5b52d0baa162e83a168dcc4b9484b3)
(b 174
(k 0x2dc4c5e68daa2679c28718e5b9f491224650b7589c21497a20cfa48912329ec32b14478ca2a912b3)
(k 0x8dc56626d031e0a70a4cda428fa1e61e8e5073850e59d5421de67aa36678f6628f323270c6c3158f174860a59a241fd0a4998e5c8512a4851f50ec9)))
(b 88
(k 0xab2365596e1ef17549c22ea1e62a4cc127ca30d33ed528732c8b89a428ba62a125b8fa0ef331f4f51345d569ec98996759766b86bc2e2eb3)
(b 102
(k 0xb7554c27da4cd727cb121cc90614793e419173dcfb0b53b906c936ce135d267d0f7308b231a1409e831dcf53851731ce949874b5cf528cd9334cf4387723c86ba4b120cde89)
(b 84
(k 0x18e8b906131629ee9aa2e90a1eb72cd5a84a4cb1176418f29f0795998aa3)
(k 0x42ca31d6499ae4f896bacb73cd1eb31461eec942c1ed6a8a89f17085bd4eea35b9827d0275a8ee4794607b75a8c6f414352fc6d2ec832ac8f5897285))))))))
(b 86
(b 178
(b 188
(b 154
(k 0x11e9b2d432d1e4d8ee56ac47131c9fa5ea3)
(b 159
(k 0x9798d06c92ec162b5649125daad0d30c0c6a31dd96368cb418e29b)
(k 0xd3a5f234254f3c50d14764a5a9d96a4bd3f5ae133716b84aa256946909fa48ca33f69a96c54232ed569fa6ca121ed466384dcfcef27)))
(b 212
(k 0x147274d49f3acf526c31d3664b84b1097cc54a758ab4bd9266ad424f3f4496a2c91e1de12132730dc6727e9b3e5064bc893d5464fd3128cfd4dc1dd36418da2c88e51c9c425279fcbd62cb)
(k 0x93bdd0f1366494b494d44666693a7e7aa4226d2187d844ce92ac9ce49d21566eb170994f9c2699d6132b56494b2d05dad636659c207793b2ca32c5373ace134ca5061aa5a65dad6eb31)))
(b 196
(b 154
(k 0x11543c53c3d88a46a3a1f252452d1624fc6c496228a99626d0542515a897321)
(k 0xdb070b5cf71e88cc6d9a891e6bea2e9b109455ee8ba0a969e6224d78d9eabb484425e6879eed3084d649f52a4a5654749e326d965535274d547485eefb))
(b 188
(k 0x6d2949b5e5154bcf152432636a4b5c7da3290b6c2d7099ba42a6abe86a7e93847d0d6551d3f484a38abdc63a7ea78a6d3e4629b2388a6a7ea3631d672d4cb3c4f75e52f8a8ef31cc927cf73a61aeb)
(b 192
(k 0xacbed171058f5844d1e4cb34ce92ec9b35c7d96a659d264bace1)
(b 180
(k 0x1f3275b4a8b353b4fcd72428d98e519af494d434e6a90a4ef7)
(k 0x48c75ab264ac277a2a869ce8ca92267594d53f524ef7b9b7213cc0828328d193a5f6779af1b0dba8921225ee69a1a4c9368c9de9a9ae5884dbed611219f9d2998b597d45d70f))))))
(b 92
(b 76
(b 154
(k 0xf74851b11f0f1df2523692a1f2d)
(k 0x1f412d559b56e4d28d0749443e4e77860946273bcf398a6c0d6ef9485189c8f2166266a4a213293bd0549d357baec23d2981a3690b4c55606aca3641e5aa89e6c9))
(b 81
(b 188
(k 0x464f135cc73bd2321eeb0e14d912428ba5d8bb668b313)
(b 146
(k 0x45c3be0a96ca50335c28f1548e0a295f2639eb3118e3287c98e8fab5365497313)
(k 0x2269b3ad593e45ba5a899ce819de75882d551334ceb98a1eb535c4c5279fa22879ba7e9ea5cc648ba1ee909b35e4e779d61730754445899271cc4be26eb3a61ecb)))
(b 111
(k 0x98b4c91045dde81a435582adc85032c56aa10b314a5a65da4a90bdd0f0989c2aa9b4c25d8ca0f6b747da71336c34e2e92a5a898fe81b24545f210b0f494ad979d2eb)
(b 71
(k 0xca3e91217b642adb27e9d26b1157990d8499ebd3d44549e92a12939fac732c7b996749c263a3c0fb51384ae62912127909def948cf61d69f3dd13679d2ad)
(k 0x4655a6b1fc9f3ac2e85ca3c6b3a4c736942318f63ad551ecfad7044aac7b28dee7491e6583d55a672f4262f5899ae7ba3dc265)))))
(b 98
(b 81
(b 154
(k 0x45597213444860a8da2afb2232516a63892b1d2fba9d30f)
(k 0x22e9893479345251ae66a243696e82a6248aecdb07913ca51946f1b64e22ef9638c69b07966a3221f2f6dbec8b91f46d0948662969f678a1ed3))
(b 79
(k 0x7d2247143d177b93e70b1c3ead4b10c6a322e328f20767918cc7334c344946ad)
(b 77
(k 0x1e4ae23af48908915e4e23ab4673d418cf2a32d47b8de5a8ca7e8929c48943cad28cf2c7)
(k 0x1e4732249f214b51f46701f23b56c9d124897a5a9bc13cae6c8795683eadd6a529123382b4df0f47c650ccb50717395a208b25295d8e93))))
(b 89
(b 94
(k 0x2b98e793647d13c3b3d4e90ab3c8fa74ab4618ca638f13c9d28f07abb509338ae7482bab5f26798e31827c54633e4c70eda2831293c889c250543d2d45da21ed0d7092545dd277)
(b 100
(k 0x619848f34c4d2445921424ee13b91e639a274a24425153690a699d208d984d3989b5a264a0c45da29398e65)
(b 102
(k 0x1dcd923c891c4cf07793a1247b0c5e98e2255a389ea47888ae4ee749bc425928aa0a69a2648ad421e6d7699e2b889b84b531868ae4ee83)
(k 0x3ca1477224435ee6c87947863418915aaac7d1d61ee7782eb24d38badcfa608ca5d8109e4bb0c73cb14e94499e18c7d2cc5d19522ad))))
(b 77
(b 94
(b 146
(k 0x93a43314b5254a5174350915a63a2e848c71ea93d1d2d52d334ed234250713)
(b 188
(k 0x2127899aa1a33275541666b89bd42ea26eb)
(k 0x76a0c7928c44dea96a767ea2e1da8320ef945ca39389fc3cfb4a51341d1784b2c69a2e829ea7da5a90b443ae1e7da2ee9076ab64e7487caf4e9238ce15af933c67a38aac0d46479eb19)))
(k 0x792ec890b51e4c13a50a20d123894662a7cad2acb323cb71f40899de4ebb34dde112ad3d4b5424d398841d76ad8b9d6689f6910fb42922708911b5a6649ae32868994e11f4d72cd12a5))
(b 71
(k 0xd13bae51731cf73a4b333c5ca6eaa9768a9a67d94a8f1e42c4a53350a3e9063ca7c7b9e66794a4f844a94ab62a442b4f23593e6592f12cb33b9067c9d211365c25155c98e9b)
(k 0x3b91e892ac85083a328323cda42a6c7b89b989a292a2e6b83ba6d9e244a526d251ccab27cc65caccc5)))))))),
(b 159
(b 125
(b 186
(k 0xb52cc50966891513cae2b0a64ef07f9ba262b285a4a46264a891a9b30c9227f51414f2b1)
(k 0x112b32648526c4c547599465a95e912c42652a4d842abc9909557c6c5ac8d62cd2b6938b8a0d4d2c6467782c54db3e7c58aba48de4284b141829e23672acf36515649d47536ce5ca269fd466315))
(b 101
(k 0x4752350d270b59193258ac289c844e54d91a3e2e6b598a4f151664a9224db1c446624aa6691ab2e5)
(b 189
(k 0xad20a61a860fea1b351531c914155b0139531057add06286af48c932cdca5c922e9)
(k 0x2631f1868892a74a8e3a64680d0c9192a5aa2a43a629f97223b794c6a6729d2121a0a72e94c515a1a2c416424a9265c890ab4c72c4b917331859ca121a1ce5230a1c7d2345b95d333))))
(b 203
(b 125
(b 130
(k 0x2640ff452850a20d364aac4bb)
(b 88
(k 0x97aec21315b2a4697cc527484ef08f9196aa39aa5195f41)
(k 0x1514cac4a116213658c26a28894728cb5143b8c4662778a8c253b3a4bd446426724693891dc4596233151d273be2a1337954642176a126cbd29c53946989323fac4b32e65e83)))
(b 117
(b 174
(k 0x36e2a979e49ca8282aa29911f3fac42e7578aa5f31)
(b 153
(k 0x13184cbc8b13321126e5)
(k 0x1df294e5414c4538ea4692a59898c25215054259d0548d311fd620758fd9c9148c8b4c9cab508b1d5565994e5092148d2f5956272a4e0b194a2a9cceca6aa321444e549d3301)))
(b 101
(b 111
(k 0x8ea3f5b4150948d2f35420e3e6a9ca45923730484f309a899a77a6291a2343)
(k 0x445621b6b32e4b72c62a2126b669ca6abdcc718e4c96e23d0931cd5a89b70b035ac6124a8be93850d0709519ca3046363a222ccb72c5ab01))
(b 85
(k 0x23a8323cc35653b51cd522251c054b04cac49d30ea6b51239ca862a34348cb336c919083564e8fabcb95052f4c5cae9)
(b 77
(k 0x20e42a32bcd52ecab31c579d29384aabd8e47956253094756ac319a4354390a0a978834bccd9398eb9)
(k 0x186a335499274bb23c972ace90f758a16639d2b905bd0cdf499625a8b3127a192aaf12f3aa4eb16195626441a747f2129b3a4ab24258a5e6695e63c9d726b))))))
(b 82
(b 125
(b 179
(k 0x4d957514c539564a384cca451512a6cc61229ab2cc54529cab4de2293d9c5164e89a6e5cd13908a8ac4ef94d4c516761434c68b0916250ceea32f)
(k 0x53e128fa4e4d923390b5919da17658d14492e51384cbd11057c24ce5c96a2c8ed097d46124be4688a0caf58923210ed5892748d7a48d6a47a5e28a991454faed235252f2fca126e12cd))
(b 117
(b 108
(k 0x27cb520c2d4873a9da41a472125c4050ea7a6221a9ba5298d4e1276a464252148c7549d1f3b6ce97b3449e6e98a9e3a64697b943de9aa2951285459491198a5f15)
(b 92
(k 0x5aa84410ab5852f5ab0494a8a97a9a9cbbc5593e74897c850d48d1f2229daa6a2a8f294c54d2e8f24adc43a646939aa8f9da86a5f41)
(k 0x46cb729c9526c4550638a42ac882a116791a0272a26869d28fa5f413041ca9f5d983310ab9ba468aa625aa5e74bec21c911d48d26d564f94eef)))
(b 101
(k 0x98c5563114055949c2e53a5f95f0916ea30b77bb548eabe4a52f4c62a918b7848e51fca348c5958ad4c7)
(b 85
(b 153
(k 0x123a696a97a0c671eea1a47210b5978afc75414a52f53e6691860932a0abc0f4831d55e4392e91ac64ee5)
(k 0x54e226aa5e106a3ac9729f0b149d0651a72a089f6ac04559764f9820eab94556250899c7546f70af4f932ac92a6a9469d906b5))
(b 189
(k 0x2bce90e55792ac3404c72ec3b50613a6b2655e4a87f8f261b95093b4cd589aa14584b351d51d2f13163abee548ced5da7c3dd624e8b125506639d2b9)
(b 77
(b 153
(k 0x4250d484505ca979473348ca5abe5c94743)
(k 0x1475d9aa9f2bcb128c2bd8e5c96251c7428e864aa9631d454e4af30cab2e4b14fc249d897b0cc7849aa729068084868709474e5434162758498e4e8ce729da4a9472fa9a46b5))
(b 69
(k 0x84ad515109b8a728aaa672ca4c73a42fcb984a827492651cbc42562519aa7496e88c8424d8e519864e851b0d624389f1dcc75c8773551b31d0d1ee86c755f33)
(k 0x57b7c24d8e58a224197e749aa9f09d8093e6392ab9))))))))
(b 71
(b 189
(b 123
(k 0x20a79a8c2d1b2dd591512dd424a966f728301)
(k 0x2ac48ced56a12ca92339354e90a8a136794a8e2b4c126cb19ba265b9da1d6472121276cbc4c6260b6adb3a025465f150b127d166a9da6f9266196e53845ac52f254b729d7ae5))
(b 197
(k 0x9babea7c45234bc2b59e919234bebe88af480a5ed510b80b1c9790d4f98e5794f0914f4265291a5ee9)
(b 213
(k 0xcd80cdd4731d1508380a1a9c8b5444cb4245868e4c982bd46e6f21212a39de5badeada2a11715a8aca53d4b4dd1588ca442d015e90184996769d32f)
(b 125
(k 0x19a94c25211218894746d2184cdc26673230b2a46132f)
(b 117
(b 193
(k 0x1512c48b9dc055f3a54742cdb)
(k 0x15116788a3731514c73954151d3944c18f019dab6a3a228ac84456222cf154368e639ca08b8aac4bb24488a2a2ae12993a6c72910d848a5ca54932331889d213eed6450537d0d1152fd5674a2e7723))
(k 0x55c8d0d56cec3deba9dc452f))))))
(b 60
(b 236
(b 189
(k 0x156b32e5125d2c41e5424ad4413e755895648976990e55094eb7)
(k 0x4cce5490bd7ba16889d2849cb510e5999379c9628ac74092b14c9664e8f26d850ad4995bc842cb4353d4d4de122e34352d1559622858b75753936d65484c79d84f963330b5589de74af68f29))
(b 212
(k 0x4bcf255aecb7254a70849d56a63a4e5d8a39d5154ec4fc84e55e912a12424b9ca49dda42d278a84f92479454a732e12b1)
(b 108
(k 0xf7109979092dd1146e5290a677153423695358ea4cdca7688d264753b64361)
(k 0x2d6772f4cc4256580a22a39d3295342f673211565d98e5396e20cb92d4a72f46096f214cd849b94255a925393a9796afb0a72ed6a55996939321094fc053a4a97a5156eef))))
(b 197
(k 0x476feaf09b579663c9624156f211095797a5896ecd4354f11d74a22589aa14674c9d4da785e946f7224953a6bee5)
(b 189
(k 0xe9335371394ca8272c051531c4c62a90a0a76a6e3b4af4559aa7857a24796385da64792dc27e02892c5cb51)
(k 0x2269bce420a795ea722655b4466e58c84405119b8bd9d9ca639d329053d4f117299a5953b42c32ece5ec451d8a98f31))))))))⟩,
⟨(b 178
(b 88
(b 156
(k 0x4b424f4d469670f6042532c24e9faca7e67997074f4bcac29ea828aaca61d2743ccf3d6b31b1594153d31ec693849eb29ea7cb532c4666296cde8e152b3aa9fb75)
(b 196
(b 86
(k 0xb508b5196a1d4495693a1ac35a6c465c651a2d3e6908aab56a4da1651a64ab)
(k 0x26ab46f2bc511ec87274cb2249f096a7cf12dccb348ac9944d4cc1d0b2ea4bc8b2656a4b99e4493a559d40f4f61374f96a3d1349d26cd2b3))
(k 0x4fc3d074e48911a214892651b0949a96e8dd661e9ea17415d4e713d46a0ec0ad29cc5c9d)))
(b 112
(k 0x1bc549465793247a0c97041cc4bb0b1754198e7295228a2f0121c2655a549de3d9cab5)
(b 94
(b 86
(k 0x42e6e25a333158541139248be9241c493651e93325018cbab11e8521084e87a4fc95174b4924493205d98ac43b6167a86e8a926728304955972359264fb1c989be5ea1e49898c9d414b53ee5)
(b 170
(k 0xbcd55415950f264179aa9264a8b9624c90f4c49d9ca0c49c92c71314c962e51724ca2ea08a0c65dea6834c6525264cb14662a9)
(b 110
(k 0x1694947b31555395041852ec74f4e74b41314e974615891210898a24ef73a5a8304c61f192e89280a2ee5)
(b 62
(b 102
(k 0x2330f1517793b250832751e67cc42764aa8a2e879191a50f2e4f532e6375)
(k 0x923d0b99296287a75411bcef1254e9de988495d49d33cf59792543cef4c62a1630f1942922436a669d9ca0c494924c9dec709fa096223339546629ea2ee5))
k0))))
(b 86
(b 97
(k 0x368641cb414c4a397a1a2f88314c41459a5251c41d4d62f98e41a64545de9c845bf52792a5a8b9248ba4a55a7a3be0a1657ec950f535355a52d4e66e49c571868259)
(k 0x12520c9721c5a887ac53121c16517255ca749324a418eab0a1a5a9ca9ea8cc728222c493c64a1885e6331b54445892408a298c950f77a2ea90da58a62458ea0b59b9ea93c94ef4c51754492ab))
(b 74
(b 196
(k 0x55af52f5d4f105c9ad5643a1a7a9e3250d24c946b525e869de4ea4eba8879bd169f09f23e5e51aeacb)
(k 0x28c9410dbc8664a8186258a75395040834fcbea263cc25a9561882765e45c9d052d6c30f29a24c8b5a90e24f5f18d614cd0d4f84e96a4b946accbcf1658b92a25ca1e3dcbd3322b0d3c64aef))
(b 182
(k 0x13341164a95445115e54cc5250cf2c9464f8511a4612055263bbcb121e22b515a53d7787eabc8a9727a9247b928327257ec9d39b088ace4fd2a4871ee629d)
(b 170
(k 0x54ac269274b100ab7e9b493794ea1e4c8c228c95170fd3d97224ab91a5526798eef0fd55a7220ce54e516868391a552659e331)
(k 0xfd449529d43c693946545c1de594c9627291e5a9269889711e833f556116e520ccb518ef20ce55d53e0535632524946fd12547862b0932833946590672cc53a5d))))))))
(b 112
(b 196
(b 85
(b 151
(k 0xbd1e49321cb510e57a3679a2ee9)
(k 0x4640f5124c9d2429464dbcca1085a65be3c86d1254274a0cb5112a9032ab4ab28dc2509d24382364d4c8f6570e349942ab21c455e643942a33c87c9a46b1b43f12c4521c7b1bd6a91))
(b 105
(k 0x2da646d1ec97036a4e36910a33da2a499f29c8d25481edc30746d227e9241e5260e1948dc494c9520f2124d28a8513d9123d1e64c9c23d9346548d1420d3216af116d19489d24d9faaf)
(b 89
(k 0x1190a934932448a13cd14315224dd157998e3492441abc1e54674b94b50a948936509122f4f277043a0cc71dd428b9de349125a84196a6943d524d95e6d)
(k 0x122ab28cfd14641caf1b5c227a7a2acaf2846d85a0c21b0b5190b5789e558da1ed6ad921ce903b2c53255828cf24198c6d1dc7b50899244a91b486a842852241953453cd0ebd))))
(b 190
(b 156
(k 0x24f199fd751b5147b097ae9b23d9064dd165a95f011063d98ee12325aa6e2b2812b60af3)
(k 0x97a2a79a6482ac285a82a8905799e43ca7a5a95279a0285c0cb105ac56ba28e912a55131eb2799190d922e2a4cad68a74c5c8697a74a16579170f))
(b 176
k0
(b 202
(k 0x4b51b50448bbd392bca93948c9f2449323c84cd14798282657a49a8c8972c0cb112774a2a6fa325a9de18b012d4ef21e0a28c8322dcb17)
(b 180
(k 0x15b0548cdf051868caa2a0b0b0f320e171939407b48b660a20a76a4c7b2bde2459ca8cad4e9)
(k 0x20aef4d551514e74e41518ecdd1f3bdbe3c9e23bd39093419323291277d04798ca0a5ac0d0d0384aaa8a8b2d39d3218ef1414a33f491a0a730b))))))
(b 190
(b 88
(b 156
(b 169
(k 0x13d4061a202752647b43cf35d6044f65a9fa1e65d14a3a7ee1109998f20a38e9e65af3)
(k 0x12d52d3e9e9b28d8f370c35013f4cb10133c797cc9c21d7a2f4ad2ae02102d920c8f4656a6f99608ca8e5b5d2ad975144055a55c6d0f3c8569e4b52acaf23dc315))
(b 180
(k 0x42c28b465a58a679478d943593cc27f05ae98a8594279cc427e0a28a7e8c996749e667d148d85ac34a18298b0f08ac365a9fa028ca4e7293f4cd5b2850146e0ae1)
(b 196
(k 0x28f2d3cc156732d0d3a41e4e2a0952429128c82b49f829e48b3c65af317a42ab2147564cb3ca1b053865a41632849d31b25a07b69604f122d0f62a730b)
(k 0x147332851b5854111baea8ab09e651682790f49d0cb829190969e60a9ba1a9f1648b3a4cb031e0b594fa328a99674a9b714ca170f))))
(b 158
(k 0x20b0f10d4caa296ac28cbbd1721a28e8b8c8a2659d33113e0f69f37ccb464adbc90fa888aa0a8c97e5a27dca79)
(k 0x3cd45cb0f505171de87aa539058b961e9ca5a81a2e4653931cfd5553745525988e542c24e9f72c3cf35d1316383c885392261e8ba5aa11e225b1577a3298a2e86a0a415cae1)))
(b 151
(k 0x21f273c41ea639aa5d1ae327ea7a70ae445d467495743c4f3f4d545cf38caf40d311464b981891a8e82c65174460e46831c644651a378f3274161e9f)
(b 169
(k 0x83b850b1074bc9fc3ac64ea1e8aa440d30799a1ea90875c93e0ef0b46526c71262129f25cab24972439465690b1475ea3b192f98ef3)
(b 157
(k 0x9320d3f33c8749537296a932cb92bc85b1d6321696a3292c541a65a297195452d85a2ef3)
(k 0x54a728198e10654d8e0f273cc5e9968bc5425b75499e69c89ca46229ec2c25b0b2bd8e77a0e216991c285cb555535754f4e748883c94e9385175489927caf3bcc72a52339de70d))))))),
(b 92
(b 131
(k 0x85be51948c989fe3c9ef150b65283d96c111cc91569074f21618c0ec6352ad44f28e2a758637a8ff48d197e9fc3362a7b9d6ef05690e9b3d4731fc912e90a2163713)
(b 179
(b 158
(k 0x1aeef544cd45cc925290a1ef71ae649220f27d2149b3189b134d342d4a2169b668bd42cd12d5353f4db31)
(b 122
(k 0x1c31740d0f1e52536c4954a3696a3cbfc14ac7419822c8fa42bdcef)
(b 113
(k 0x29c2e94efd32c5b1942d46d1d444444a527a0cf5)
(b 176
(k 0x214792ec3ad367ba826d9fe89a625d0f22b80a668da7f9ee2c8435d0f7639065a94ea1)
(b 185
(b 41
(k 0xf735c7916a738f20fec72d48392a8416aa51b5fe669222167bb1dae3dc5d3cd7513079988cad31174b6627a8c8af6763fd1335cf72468ee1)
(k 0x2b2ff3dd4145d2d07d529525d89a32d7513129a8a2ed304d534f531a7688b84369ae6c94e3995a14ac70c4592b50614aa89eec72ecf21fc6d036d75fe428f2632ac932b56a57))
(b 212
(k 0x294d150c3c9ee69a7ab39a2630797b8da688ca2a93669ab45ccf24d99afd)
(k 0xa0a636b3652d4653b50c438f237c351120c1bdc25a84dc4d060acf2ad03fd756a359ae3c9a22c757434f146543445c263)))))))
(b 187
(b 158
(k 0x35c27aef295367ba1a6b99b050794d9eed3)
(b 122
(k 0x5dbdcdb0e13de0a3cbfcef)
(b 176
(k 0x414bb5f55f09b89cdce952d112d4a6a965f55d9296a74bac5aa6e8c9d292abb41)
(b 185
(k 0x2ba32c5c7939ce146cd740c83a0a75a6e5750745eaa81cc42bac77a9d620ef5aa99b2510392a2e89a3618dc341)
(k 0x438fe3b20c633ac3c85ab4d053194a7f8551f4795695f5554134dfb510f531a868695a1d6b51e4f738525b19fa15b053f4d3296a27b)))))
(b 163
(k 0x4ed1d4198c4c6229ea829491d3da8665d4428ee18ca5a42e4286a2e539a73f1294c6168d9de86b1490a5a2bf194ed0d47662f30c74195a5ea221071d4453b329d24ed4140d05709ff1f)
(b 123
(k 0x1ff0b09fa3e792b98aafa67053f427b1f4860a928f32630f131b59071f3f632f510b79896a42e13151b43cca9aa4a10ac9184911b436992875a84c61664cfd352830f34d1b13d4ceb2f3314f30d)
(b 99
(k 0x47c3ce328fbd55f1138f98a79cdc3ca3e629e6279830d0791d94ea7a1a609fa2785535c651de699e4fd3195b1d10d7096a658fe47cd33c94e2263cc74d9434c73f)
(b 83
(k 0x1193bcdd47c47879a3e3b3fd6a7ec7423eb52e626799a70d0fd88841ae4798e9ba2b8793763e7990f3ccb986d3c41e263190f47d13485ea799a61c26353c6f16c7934e1b3f)
(k 0x2b69e699967b20d112e47f07b20c9ea7))))))))
(b 98
(b 134
(k 0x484f747d412828ba432940d1b15a3b996081d54f241a8a36119319e461194f61e421484d1244a946c104f2858fcc41315a925d67b9a30f)
(b 123
(b 185
(k 0x131aac8d093447bcfc44a2e6888cc8e83471fe8cbd41fee198a2ea88a51e567928a0b9d51214897b9a3151237ba32869fefb)
(k 0x851e4c7150f755e2a96a4a909d73f46449509759fe7ba2e8c9ec92923455eec51d65a885545ee8c850647053d431c54fb424fd3c9a30f))
(b 101
(k 0xf53cb2ca52aa7d8da7596226a0c7b24c8a9d69126c32d463d98a89)
(b 79
(k 0x22431294cf03b449223695ac30fb52912ff028a156a4185244b3443d0e146873c63a20678c767e67903414cd3fcfd3eceb918f53ad3f848224930f15a57106cf3162a79)
(k 0x3ba24851b45889252a1c8b9f687a449f)))))
(b 94
(b 62
(b 76
(k 0xf4bf15cd331c368ae3b84e678c68729c0c70b4147a539a663966279ea7b)
(b 84
(k 0x304b31bc7718ca72fc20e32669fa1bcee29cc67b09f1d82630c8329cdab9)
(k 0x1ec493ec41194d740c2943d51145170e5252427f8a25f87a6b972144313fc6d04131872189fe28852608db312cad743ac4a7)))
(b 110
(k 0x34444da26d90e4f8926135cef13e7da4433c92268a232a241ece70ce624b5d6679ae79)
(b 56
(k 0x13141c04956c64f6528c6489ac98a0e249a6791e613c82bccd30ee328992285a0e6da4a124053cc7b215131e6d336cc687049318f5294f642972e1)
(k 0x36b84c24889e9329c7933ce910774a4a226f5708e1689b67b15224a5a3283d5cf1f2e4491edc20db1943da66d854c4c9135ca5226db8384b60a9bc64d326277a0b3d345e687))))
(b 100
(b 83
(b 110
(k 0x1e99c5522a829e4db44cc3)
(b 82
(k 0x11370d04fb20a7d992709e61734745da651)
(b 70
(k 0x838cc8aae4d346c8ba6296bcccf13d7fa365c861c7e0e678f2444e93d5c20c78ccc5e621)
(k 0x7ab9244d31643ca82709ea6b9fe14f79cc517494fd47d593fce185898bccd346c4f5c28d98e79c15073d4ff1e6c936c727d))))
(b 89
(k 0x62bfcf12a46121451424cf3343151ea70f6859728f9ea67859b44e18ac4c4195ad3090bccff688ca5c98a1993ec7)
(b 77
(k 0x32b8479334b327d1334c3d2448ea7e1f29127cdba78f1699927aa46829f438626128f964a9e7e81f32148ef6a78f5f62d5a685)
(k 0x20c31d1220cc762a2a6795a6f34c7f23c3f8134f23295c510cac5479723184f9b4b90ff4f9c232b1512a7))))
(b 88
(b 110
(k 0xc57ba368aa7a795843dcf28aa1a9ecc4a90ab1e5eefb10f899eeef)
(b 122
(k 0x21ac910d64a2b314f50f504fb1f6db115378b28ba1af7)
(k 0x7da9c5390b0f1ecf30639690a3bc4927ce7215261552d0d44d1444b4aa268f2ad214f6bb051499066b9c2345173ee3e3799e778539dec935d3d34cf74b5e6a9)))
(b 102
(k 0x35cb1184495ae6493744d3130cef30a4c17ad7a088b8e4d13bcb3308314c293649a67d0512c8c2850c97997e70986186933f57262861ae4c53782e5facd3ccc9154c55396689)
(b 84
(k 0xc73cc0f31ecf25d24d769f33cc50797b962a32e46f07b3c8da7998a648aaa7)
(k 0x3342143a7ca31ecc52ac11f9ba8ceb43955155314f50d3ad1eb31ee4393e248b2689de7d05d2c892518639465d41cd33148f2acf21ec790f28707b3ca8cab23cb9588a285))))))))⟩⟩,
⟨⟨(b 130
(b 181
(b 114
(b 196
(k 0x116bd2bc17536489123ca468d8489ac75174794bab43a90a389125c87146aac43d2e5c8b520d5e5946b6389791a7c438e25c8ac9c4854695e16c5152657a4463a7cd2a9)
(k 0x2462f4553409748c6d5a0d546c6d255588ec3d6521e46c6d3e4dd84a908d4f92e4da46188e2589524089b12e9f514f22b31b114a92664fa354d205233d))
(b 94
(b 202
(k 0x92a625fbaaf4b107b63abc610542f4ca389525798e449623c91140d2798d7417d5a0525d27d7a389128d)
(b 196
(k 0x14a38e7cc12b4af2c4b90a52aca15e94e46853a4e38d757257b9c0f6c72355a448e2548919eca929c56a34cf5e8c348d62332c3579751fb5d2c57365)
(k 0x127a6a46a0adb0f39d5542d650fd3bc79aaaba46c946097a42ac25c95321)))
(b 89
(b 102
(k 0x1df252949102927e36778b63692750e1f490c72d60a4fa924842f95a8d2bcef48cf449d862bd6a7489f2452b214831f57b31)
(k 0x972b42e835ab4af8da169094e9121e6398631ca75aa853d2e417c4d1d4792bcc7569126191e4f505194cf31c9f1257aa5))
(k 0x5954252cc4b12e41ee4e284a527d8265a7a07b30cf43dd2475196538f73158837a2cb129c8d0a94690a328eaa525d7289))))
(b 169
(b 111
(k 0x1ec8d244a72b44857a2d68d4fcbe198a88b92367a91c8517a28eaa508590a369894ea11561533dc253e65aec9ea36a2a6214ea931d3d90a3a93)
(k 0x153452c4a50a3bb52340d2f49d535e9b245d2147d2349d8e28b0f1793fa632149d1f45c1da7b5d9625ca3f3d84a3a9f2b46c94e1233ca7ca15e95626d5a8e972cb))
(b 175
(b 97
(k 0xa5a2f4542d2b14552696acc6c8d90a779596054746caca8ea9d154142ef2a6854bbeab252222131b48d11355472c4de51eaa109a9a8ea0d154d2d47ed650b311365e8d6172ef1e48d365764497f3d)
(k 0x45c30cd66c8c32f4bf918a921ca51e6aa0b97ea1ca52b4a90fd7395231353566369e9ae6325048a5d764f5364c54a50c2c2455a7a9312a4bd45cc12bca149a46b5))
(b 163
(b 174
(k 0x287274ad2f245335541e6aaa4af24f45b50d4b51)
(b 202
(k 0x26c2956a449624dc84bb09124d52559625794eaa846d65215154b17048a4c7f21ccb5494a4495e5694f1b)
(k 0x48c5aa474547d2f24650d5415150ad4fe54af222b5165c84a1a568fa422d6cb3a64699a5f1b)))
(k 0x13d14542e7a659fcf512f432455500f2b19ec94cb47e1252e2a87855a245c8eaa51f50f0b5cad27456a2a124617311274f98e117b3a155547d095ad0f4fd7a7a95b23)))))
(b 196
(b 94
(b 169
(b 181
(k 0x1f2d52074754d2747411abd6a9528a9728ec841ab03486be23f2d595472e4ea0d6b929eb6c7)
(k 0x106b9364bd31c24684d464287854c3455ea28f9525cc86b22a563244c79ea7c54ab68a93a849728e8b32c5150a396ab4a908acb6a2bd2e4eacb))
(b 175
(k 0xd6c897248cbc9f15dbcbf53d133359728c9632e67a57b1c1ac575ea77ab6327e83acb53d22cfd575355e9b31517215ec32f6326c875186b92fd3ea9)
(b 179
(k 0x2cd7aa19b267c2c47d5a4f4d55acb5d1d7a93c64146bda8851c74bd8f95e59a32cb)
(b 102
(k 0x48461abb114750952c2ab23486a2838c329c8b2be3ecb0bd30d266594f19)
(k 0xb304655b5581a7a84a172f41d112ce73996849d285a0e96829e7ab319ccb2aca32c5aa4450b20d3d2fc67a8c84183518589ed5cad47e3284a0ec7)))))
(b 175
(b 102
(k 0x1fab928cbd146498ea5c9624ea7c23546619b25c97ab5)
(k 0x17a972d484a665c9ac354bd4f9092f4d662a442e5ea9a9462d5b224d7b1508cae4d64393e62a16fd1195c9fa3c9b25e8b9234752f4af3596ac7))
(b 169
(b 202
(k 0x17b190c78ca8e5bd3548d6b42547909222aeb58a97c25b638ca2b4506abe4b9908b58aa5e848b92d5529d)
(k 0x1d47952cc718ec3314b910619d2f244fe6395220d2d274852a5a6085979ecab11f97af4c33aad4908c7314bd584f242972548c72b4a3354bd5585ed558719))
(b 145
(b 97
(k 0xfd2a479314b931d3d)
(b 83
(k 0xc759c648554463ae4b12a4234af6393a588b95490b3d)
(k 0x8a9fa6731d3f22a639fac51d40d51a31cfd5c9550f47562c2c4551a629fa9fc642cc7a62832accbd1f67a128da42862ab4bd3a849c64ad2f58e79)))
(b 202
(k 0x3552f19566579625ea0cc33142ccd66296a9111f2f5666c9465698b1511f8c96a5798ac706b6196a5988ca349d4f90e2328d224851f516a9)
(b 214
(k 0x51ad54b39d2d11715474c503a9ad8aa897a63c2c5a97a8aa5a61861a8d8a63851b0cbd22d5319)
(b 82
(k 0x30cbaa8aa5ab274a372f29b152325a95228d868a95721)
(k 0x849fe5e8a9d5212ac22556216bd2cce90ea46ad65e20c2cd2646cbd212a4ab0a39696662a8e166bd8a88d54a2f0a3d0f25a95229b1941ca946d0b97854a25866d))))))))
(b 169
(b 96
(k 0x16641a7d192d429d6b1509f5995a14e675a8e34257321)
(b 206
(k 0x58c891528ac0cb110db1a7e5ca2b2d06a3166923552428fa32a2b1716a589660bd2c963795a454e5b75469120ce7f1957321)
(k 0x18e4faf47f224a32c41ad5551d27548afccd2347d4749d8e3282f6be7f21d198a859a7d1f0fecbaf4c32b42156a46cd429d6a5ca669397b67316425f)))
(b 175
(k 0xa1ae4bd0b9438a3224611a484a753e36aa44695a152695e95e5993a8aa9e4498a69a4406b46d15225c8934f8da9195ec7)
(b 163
(b 186
(k 0x122b32b4bd0915998aa734cc72d45191a3e9126398a42830a8c93548b29f15e6384f94e8d3647b5a88327c1651aa71947b59849d192fa34cf22d1f1ed7a7f)
(k 0x85d54b548d171b41fd7a25b45979124eac6aaa44c523613e69a2a3e4395e6284faccb54e91945d632328ba7d1aa9045a356a6ca4e08d5aa3e7f2457a62c542bd3e3ca8a5a828d3ebd2d51ac7))
(k 0xc531cb91b45c8bd2a4c52e4fe3695e21d8f190a78a98f230bd91a429f)))))),
(b 178
(b 212
(b 86
(b 160
(k 0x24b0cff)
(b 146
(k 0x10549cf93d5231eaa3077979065e9465591309)
(b 188
(k 0x165822693f0b1ea269321ecb20c7153d45116506b505513442289154b4f5148b26b24e8aa3e7e8b287)
(k 0x13420a51126622d6bea76649a73148d3704d4c9ea9b9a72dacad45652d989ce909630b16489504d7))))
(b 77
(k 0x979adeac333c41586bd35ca3105518b21482a8a449092654cad4124ca4487a278510e90e384ff2c8219ac9f2d4873d45283)
(k 0x13c33384b528c9f10a2c9ea870b53f834452552b40a4aa2c8865f4183b31c834ed1149c6b134fd164c3439465710b4c90ecf11d425864f9c21fed14c50b38506b9)))
(b 188
(b 86
(b 204
(k 0x134a30a4590a314822268b263a4699224b12a41eb599799adb)
(k 0x5d50b5e52767d7d06b60963611cea3992858ed4264f49051e3d898a96961deb4d0121a8224c9522d5091dc8728c473d44c9b67a9ac522fa995a4855e49b5913241946939828aaf32d))
(k 0x10b4ed11424a349c17d26518ee2c4b528d0e4489dc54fd445273d5071f06b5e99258946384a37aa4e1dac93d4d1425067b0e154912087a3bd5153f50933506b9))
(b 132
(k 0x1f31fa49edc228a9a67b9c418ca909fe5ccb54120a0f6d341d4b3f5152831f33f0221ab52e54b4253747d273d46f33c7aa5e84a6eb0a9e78a0eeb31)
(b 146
(k 0x2823540cbd224999ee8185e90651d0406ac1b4cc67e8fa64b915946972c091f2e682a911a262571648d62cace067e17b598f912e7)
(b 160
(k 0x484a0a42429ff6939c439524190a4ca8381)
(b 111
(k 0x3de0503504605213fcf68a899678136d35946cb44b499839ce10b2bcfc8d2c51f212435ce789524fd1596d66d2124a928c9f1fc7b2448508d96c140932d2151a54a0eeb31)
(k 0x1ce8d264d740d414b4b90519eb31ba9ce8733c2b32d469fe6b8f65c99e9f060dd5416d99ec5b021299fa2a46da40a57a63946c0dd4b996a3e25b3f63dcf0b)))))))
(b 189
(b 206
(b 160
(k 0x126c72b51528c870ad7ca12c336c445f2a8a461fa79429b63f47784aac92bfcf1)
(k 0x81b845566294c64db494f1334d1061c14cd98c2c38662099cfab34792a46325815d52542e5a36c10f118fa168ecc49f48da2ff))
(b 239
(k 0x59e32fb4950312d6b89f384d12e4db33e63074a418f293ca469a9463ba120f68924d8678bdcaca6a99a46a6a52689ee81923454e14151152cf740e62a49114665aff)
(b 166
(k 0x123549ef214d56118a42962aea0f3140cd10b926a66629a28ac941f4ee519db2d)
(b 160
(k 0x1fcc728c41a1cf12e4fd1dc1dd1a4990ec3109236a223483629721af294867eab)
(k 0x96a0692a4319414e9385350b96d9ae9f99f07345290e7a4a5aaaaa2414b16065252d754cd57234b90ed82d46630b)))))
(b 123
(b 174
(b 192
(k 0x2eb3120d55524d71517fa1a8aa8d2915a62972172ff4fd1f4a506a8d1cf311598a3e86a52bd)
(k 0x23f411e73123529494b90f12e5075d6628fa4ad113f94a8a9291a79b9c0df3398a52262ff3dc9f41b1426531415fe669ee28ef7564ff949f351))
(b 160
(k 0x48e06ff425470f2147517f9fa84a1a78c55190a2d1d414ed4d3c62a8694d84c943268e0ae629e4ff8a9732111d4c9ce8ca4628ea0a65514263e5c98b2913154509485194360b35)
(b 188
(k 0x4ccd748cc9335293c45c95210f232e4c57a9a2112aacd4a310f232aad13262aff)
(b 132
(k 0x11f4851509b8aa3a8ca0e84a1af32e41b63e2e50547d1d3d662ff)
(k 0x23e7dbfd4b474d74250341c40e5290841c7c455e6ac8834d63f0520e79c36621eb1f5d4fb05782cb5037fad44ce06264f30bea91f6c59885adff1f314b9565352f5150c382bce5b19)))))
(b 134
(k 0x2c61ae70e93b95241a120aee95196223f07475154450b14720d563c9868e9630510a799a2076baac6573cd0e58c356b310989b6161093d90eb530e52f7)
(b 79
(b 166
(b 192
(k 0x11d23ab528cbd47c3763f0b344979468e90e76a7f05)
(b 132
(k 0x19f15474b9)
(b 212
(k 0x92c852f5ac54f540c17b159f9727ca530b3a41324b5a925589471d)
(k 0xbd4ed1f3f5354750322a8ebc42a64294a928186797262c551d5d5079893f1dca33b52f21cb992d1c4d5ee8185731433929f723))))
(b 157
(k 0x11d424949ef1505e97c772b483988b520e526b99b0b)
(k 0x2150509470ca4c910992a32749a228298a34d14b616db10b415c24150b585194556a6b90e673dc3690648dae09985ad5ee264832b4a32c65279082ad6062d49985962cd)))
(b 211
(b 174
(k 0x2f532518da419a2ff59d791254935d433349125a92841c95fe6ba52db0f64496256946224b128d8a4191d56ea222af94365a2ea8d20db731)
(k 0x3d515344f341d411d27fcb51939c8cc0c6da1a64856b24871dcbd28dff250ff748be519068c87fac4ad28cdb20e4afb))
(b 83
(k 0x779f95c6a368be0ae4d1246d8f8f6b52427fa52a890573a16b122410d85ad66242d2d4c5fed1)
(b 99
(k 0x25e8543515465290f2f7494d712f92b6c465e681a2a86a532d)
(b 75
(k 0x25b054c43fdf6e940d290bd82b844167ef7088d9e7f251b6628c539d299f97a17a8d20e5b0b10b989fed1)
(k 0x17a8d2242b8be9f1f419f472f4be359d27b042dda679bd1a629721549b27cd10b4b917cae83))))))))))⟩,
⟨(b 165
(b 96
(b 188
(k 0x13726d19154ab0f599bfc0f4ae35c3415fa8e56267fa32ed26e8695683c2490916869071514926d61264854be26949cae3)
(b 196
(k 0xee750db89a2a42b2cc5574fb41d1b038e14fb4687d4ac67ba81762795526a24bc8b19e3683c2c8aa22a39568dc648ea3286a12e9)
(k 0x101a7ca4ef4654948432d198da42fb54444e12ac9fe22aff4a5964a88ab6e3244c71b563e91adb5454946e1690ce4e9)))
(b 90
(k 0x1075908dbad131d5193950663cc4f72368a90653bbc1d65e0de5f20c77558f74951b459ca8d)
(b 86
(k 0x8594e9b264929eea53a47713c174f75daaccb07f529769f)
(b 94
(k 0x29d5a6397c671ac75394b13a4cb27caf15a5796271a126f0ed898db4563233a12749ca83)
(k 0x8b29c07545af5ae10ad73a51224a8942cf74552f41a94b711929d5a5593e3a9ca57a421fe839ea8c96e33ab50699)))))
(b 154
(b 96
(k 0x212b54b52508d1d562939017495a84c8425a2ca2d6a7aa129392b15045c956a4cdd27fb9412f2e8db314b6168aa4225b0b46d114564a7d89fa2dd283)
(b 90
(k 0x454bd2b49927c972127695a8aa0cb129c85a624f91a53b1c49622e5)
(k 0x41926ad106569125790a4f89763aece529c116b520c6b468458b28d20c1dc5990906854b95a4fac47515a8a8ad20289ad48d35cf73a976449ca12d93ab47f215132dcf729d0699)))
(b 77
(b 123
(k 0x23e56a542d4ea2a91a6f9027fa7cb72bc38886abc751bd01112328925e9063ab855a539ca4a93e9b)
(b 151
(k 0x589d25aa5caf3b51f38d1d08cb7d7a9da3a2aee33b51f475215ac14495fe82a32f5)
(b 158
(k 0xb5414a0a0a56c04e917a2bd6a5692682c342bef75a9d2a7a0b1d15f8fa3ae311b86a0af5)
(b 81
(k 0x1ff0b38d2f44cf14654f10b466e697c74ed12e9f9e276885bb632a784eb8e5f2705acfd2112a5aa434749dc643a328ec143fe426da0a7695e1fe97bb4af8c996f5)
(b 186
(k 0x65d1c54e1aa393a8ead48bb8c6590e9f9c645af4e904bad49baf9d2568b524e9d578a52343fdea33a74970bd5293a58ad67e0a55a93a93c4dc675)
(k 0xed5ad1d3b25d2704a935da4bbd51d098cfc2d49596d453909d93c953389a528e9f6e3))))))
(b 66
(b 96
(k 0x35a94771cc67226197317fa5e82a1a71a1210da3a125f3a4cf211967aa128595a2272d4c56b151d27fa3a8fa3281a2ae5)
(b 100
(b 123
(k 0x16a85c0c1e2b51ad321152fad67b3140549544fb1273584193e16839f686835a356a1d4994352b2d)
(b 111
(k 0x9ecbcfb4841cb07515b67886a9e9e690aa222b55484f319d324849925513b0cc44551624853c844b3cd323fc5c4b90622d1343505909e27688d25c8b72833af48329cf11d62b2d)
(k 0xe11d4f33a43d642769c683090c4d1f49d1142d09709d28ca023a50b969f6bd45471a2a3a9077293295)))
(b 94
(k 0x21c8b1ac832ac8932c9512141a2e8aa3209963c85151a4be49d195782ba0c42e0e809d2674589944d07113708d32d3bcfb40ceaad)
(b 90
(k 0x733acbcb725d150f13f96ec7045ad5caa7292829b68a84365f1336ceaab)
(b 92
(k 0xe93aa2c338da10d16b51273b8d6c711663a9cbd0ea868909d57a6d912ab08b79a42ac89a6397a939d21c32d49d414e4e940cea1d29096e39bfc5512e579da2ba2a8b19d06ad)
(k 0x7d56a5c3fd0d4b83cd1b0d3ec8355aecc7))))))
(b 55
(b 123
(b 94
(k 0x232af2348595a8e86b3d5272b6328aa0c9f10541ab64092aa7)
(k 0x5a9fc8329c8d04fc5cfa3a902103051d5274194e0a2772d4834289ea5a35bfc6708393a628aa5af14351aa52ecb704b47a46a95e24f88d8696e95))
(b 179
(k 0x27449d3a5db8c7d29d111276da0c20d4a368ea5d9263e88b5653a21af122d2ab50a9a868b338753ed069392aad)
(b 151
(k 0x106f557c953a4bd09b8293ae33b4af)
(k 0xea9522c8d29c9b216769d26d9fe8c911465ea9d0e319d6a4294e5b93612b5e916a52dc9b4181c72792abf134c50d2bce9465054ec842951f445ee80a3a98a522d4bd86a327aa0af3))))
(b 179
k0
(b 220
(b 44
(b 96
(k 0x1dd5e751652f2b49522c749fe81b9489a3a74a4284a0a65a3283)
(k 0x7531cdb2c50e4986a9e858b5d0a7098aa524e2d94e3952122c773cd1731d6a0eea522c908ea89ab50638a64bb06f4590e6594e232ad2948732d069b0a56382a7288bcbcc729cb7709de95))
(b 123
(k 0x1194d92a5aab420cd62356a5e92a21c952b4838ca94a7)
(b 151
(k 0x162418fe4ba94af26c9325415f80ac52e71a3a16a74cdd3a57a2ca7)
(b 158
(k 0x23af146d2108746ebe8ec15110ad21ebea7c645291a589362bead2d44aebebd4252f0d)
(k 0x11144cf54dd073fc3a52e99c64525e3090994b90a589362148b4e83b9ac2d52e8b162cb4694347444e6693b8d194250624f0744d0d0e95697a57a4f6f0774e97a4346756d7c2acee4dc24eb21)))))
(b 96
(k 0x5790e3b9c72116a74b95092544650b9c996749ca90893c4d1942e4a0ee9532e06829f683)
(b 90
(k 0x8339429d8e3dd0345d074516a72882c5cf744cb741b84ef)
(k 0x969f4b12b53d315164998ea529c11675909ae6394e728b6117131fd39214a72dd069914a6595a379165388bab4ed4652d484e921d069b)))))))))),
(b 100
(b 123
(b 117
(b 181
(k 0x3467e3a9e6ad11aed098d1d2d34c34a3abe2f8ff1f)
(k 0x46b449f4cd1513f1f23e3aaaa218de968922fc4d2904ad465694a8e93832acc958fa12f715141b0228e8d96a0e97be447dee3c8d29f8d65c84acb51b0d))
(b 181
(k 0x2bc4b5069f8be46973590b61d84556657b7d065dcf7244d12e51f56d1ca2a06a4a5b271726291a34862ab4b941a3f17)
(b 141
(k 0x18a66a54ff18ab72acc14344f5ee98a2686acc8d)
(b 101
(k 0xad2bc2bd5611fa4abe7af733462bfd2f44c8d)
(b 189
(k 0xab2e41255a5b986259724fe1c5b1317f99a9ea5e7c93ea18bcd4cf94fdef4507fab4b66b986af)
(k 0x21ab93cd0954490a1a8ba4a97a533f46c256572d41c4355a6f9fe6181bf2b71cc4d74a43155af93b53f4249f9730d3fcd733))))))
(b 117
(b 74
(b 178
(k 0x1a33f97c94e75244fed2bacc5030bac965e8a9a2aacb4988caaaa4351)
(k 0x123295247f1a24fbfc65254cd096c65ae7faa2739a232d54908f22432d3292a40d2d504653465edb0db3b8be3590679af21a932a89a214c7f12d3499e79aa2772485cb6c9154469264cb31))
(b 130
(k 0x348a29524424a366d99455)
(b 158
(k 0x4bc1af554665a97a2ef94344263e8aa324353d95bdc2dcf14bcda4592261a1a5986d1246930c8b434ca19d2b31)
(b 88
(k 0xa1077509af1f1a4651318aa428fa5e0beba9ae5a3b81acf4333467e8d)
(k 0x35c4cb318479284468da898be3fc54692543c91a2aaff4c4db44cf910c9fa3f191da5ca7e8fbc62a23e4f5143491a6da26492565e83)))))
(b 113
(k 0x4544c6122fa74e9354f312f1942155547a487a8da2a953340caaf3148d255e611390d2497454ea0cacf66ab42b7133dcf62d8ff16d673364e227214bccda189747632262f3424cd455e283)
(b 110
(k 0x62cc53d355153ccd111a14e65235e689a3c989ee1fcab3de7a8995e83)
(b 112
(k 0xf256bcd21344a122438c6d568aabb9a2508f657a0ccd15657a3e3d8ce4598625aaadc41e987313dde695)
(b 120
(k 0x2127520cf351c4783cdbe6d0849ec926d98a7529d06ab3a48d11a4198a909e647d2f33d513ccda6686fa268306927a263d9d26e876489a34703b4b89e2f95e3bc9ceaad)
(k 0x28b3d45489275213fc789b638c7f3a819d4e652246149c939d6422aa8ca878b4a53d4c4678a81a4cb311e4751554955452519104ca3cbdde6ad1094ab0ccd)))))))
(b 112
(b 107
(b 90
(k 0x8796cf7225131ae3f98636a1e21ec77ba264c913170da4c87331)
(k 0x1b4c72b4878ee56a64c5344b301ae321686e832cd5a629864ba24246426388ea0c8a9e61e99a7fad4464a2c78b9a2448a59a499224d1989f471))
(b 98
(b 85
k0
(b 52
(k 0x8fb0c7118c4f09e2c8c6b50b58b8da619a28f0b24c8c618e623c9a23447b544da83)
(b 206
(k 0x3c8fa2c91e3889420e628bbfc950f24a8fa38a2e21e48c5cb2cd)
(k 0x36a648323c7d25461036b1d2a1a8fa791e2aa9227fa1a31dee2d686590b2688833c887ad48f31cda11f78ad459e3ebd11f5ea2e68a628cb1c675b))))
(b 105
(b 85
(k 0x1e49ecd4c47b124b3034b349a74a24990793e5e633a54d1044a5a4d3c8d28b932249a291)
(b 206
(k 0x555310d4cd24517041974928905563e79a089244aa279891224699884549e5b1fc3d9f28a924972462e7d0c74c52f16cf23399a8ba54d1)
(b 52
(k 0x1f420cfb3124431c913ec5d0f2cc988da3ca1e48841d2d510f9419ed1f2451b314fa59dc4d1)
(k 0x27a82989f4268fa41a1e48a64d10c73e919454911dd1157ce93b45d5e29997ae31418cb1c9a2accd3e44c632c719d2a79))))
(k 0xf28f0923ca0c5991e8922c710c76c8de41898bccc73c879b8d169506d478e24584c4bd36a8a1d22d222cc2d8fe489f26337c6d0d28b3e912a7))))
(b 110
(k 0x20cc71253134475308e7225313153d489214f49e9e644a2b412ad0328463906baa1e4552b5956d79a423acc4f2f7165251138a89520d2f494f21c92224856a44598ba62d7)
(b 98
(b 111
(k 0x31c61265311fc1fd06999e51713231c953cbdc3da2a1e5064eb6c194c31e5ee869b6911fe6da622a3034c53343cf28c9ee48a2ecd)
(k 0x611249104922491669fe3098a20d293c9a2ad36cc3091568951d4126627bb1c8fa9d5b22cf2bd))
(b 96
(k 0x3341d6623392a793445522c7f44c9106d9898aaf30c48a268a92a749fe0951e5b6248db3166ad4d70345872f3687a458aab9)
(b 120
(k 0x7556cc40af6794ecd989fe249c2799b4949fe4199a5e9b62e93e538fa790795386d9e55a8d097c3d21525396d82b4f246d054543cab485ee94a2618a9f29c6d23443cea46ab41e4f662aae6291)
(k 0x2b25a94e6d9e44f8ca2a8a718422c792a8ea98a42ad2e5ee9481d642ad2acb9455b699224af098a7ca75a9066d91291)))))))⟩⟩⟩,
⟨⟨⟨(b 151
(b 117
(b 170
(k 0x26e97c049f3a479)
(b 192
(k 0x80a5ea72849f2a43714e45be45f12a4fae4e9)
(k 0x485314451535c8ac0c45573251538aa230f13b80a461a2f954e2a979d24fc5c3462613e6998a527f8f2589ae24eff485034464a0d29f344631dc79254e98784aa9ce927c5cb8458a34f35562e85)))
(k 0x1251d9864f9a22596e57bf415ce337cf551a227e8f530c95131879ea89b4507405624182fa1c835c93e8b048da29294dea4948f9724f9a331584d72ddc6808634049516e31b44fd518f2a7))
(b 85
(b 158
(k 0x12324680a2b295253d42cd726285a2a91a22f93d448d6e4f90b39d234f6630d)
(b 130
(k 0x13f37456266dab41de952e499899b6f53e443214bd)
(b 81
(b 113
(k 0x4ac4cdb25c4f3b4e1)
(b 108
(k 0x284f511ad142d214549511d249be6ba420852b9d41044942a3626cb)
(k 0x7ac4d072ea5a6d89bc94e14b4f5454db25a979b67cc04921ff0138ced4552341cf902ac84a1184ae9f4c8ff0cf93a6e80aab1368ab480942b7)))
(b 74
(k 0xd2a32e4bd0953493e2e8de6d8654c8939bda2ad046a15fe082c321d0b404511be26949b24a9aeb1)
(k 0x226ad2dca32f4f52c456962db162479ea2278b569965e84951c54929be4f96e919ae1b47f5549f2152324646a1ed17f812d4e5c886378ef4046933c7a5d0b1248ce4293e8d08725c1e26fd)))))
(b 74
(b 117
(b 170
(k 0x7992a666eff36d41226ef092c3dfeb119e42a5abc9e65c8833ccb94c9b731)
(b 192
(k 0x70bbc235322a5de32c4cdb3442a32f345614cbfc27d32328821c8a21c282ab49f349a33135c0c715418ca2b8be4f882ca4ff053499464782b238fe27cbd5a79)
(k 0x1253baac69284b927c7934422aff4352344d1eb1046c4e4a439d270a063f9b66ba0a4f8d23c9a285)))
(b 125
(b 108
(k 0x9da7283a5e94a92ff42d2125e34a3e8091a0ffa888f2b51a49185212764aa0c4cf341447d15115be88642d45fe3d4692346f1ea37885468d24ed462683851c15e731)
(b 105
(k 0x1e6a21a626a4cb4db12f7f8ded10f2404f57f91a8aa86b0a9212c738999a94c942660ea88de09e991251a345e64748a9fe89cb50b3a4d331)
(k 0x44cd290b4447d017f93b25096a3d033493e41cc4f31314e8921d251cc4d24f8e64cabc79019ca6a33c8ee38932ab)))
(b 141
(k 0x989de832bc254d2898924caa44a8e6b1141385613fe5a859b67483cc2c6f4149598962ad)
(b 165
(k 0x10e3b0d1318ee7490e21d563f94610eab25b0c0ed1e549563f89641ae4418f2379d22c5011e4e91592a68ab410713549725791e5195a22649264798390a9f)
(k 0x21e4faa4a32e4b113a678f24f93136ccf44c43dfef51614c51387c1d06132249a23c95cdead)))))
(b 107
(b 165
(k 0xad11d215073b8de438fe56b0cd908090a5d899fea720e9f)
(k 0x8998c732746f43d073849719cd706f56b34162d791bcc80a424e92a1df494c4a336d0f1a55237de666a9c32d018993d10ecb385013a55248de6d9))
(b 96
(b 101
(k 0x9f33477a62a9454a312a98a4a673442ea62369a215cf283)
(b 165
(k 0x533b8deab23c899be54a0c2e902468d29f11a41a0e2628d174de739a2ad1138593e989fe7492ab9)
(k 0x498eead2e4df1074f8f2688ae58a02415728304aac4ef4c50649b64cd024a355a668871bc479a55251956cb)))
(b 217
(b 101
(k 0x1c6a93f479334c10c64689e3c8e6a31bc4c93e3ca0c79887aa4fd3cdc680a1251840a0cfd1e46f4b62a5f)
(b 117
(k 0x242a11a4cd2e44165298bcc4551e5c95651dac2a4d279d541dd52418c64091a508f32d11a5593e70972669522acb179a147796235d32288c6408f307)
(k 0x28c3b3444b2aa1da7cb73a480962799264a9fa066a90818092aab12ab141b64454ce38ca319c773e47f41890a0c631bc8f4c51f04b98d4612c73479d269549e63d42991a7725c9f1ccd955b2cb9)))
(b 63
(b 239
(k 0x15a4f9b258972aaa0ccd3cc4f9be549fe3cced3e60abd1065691f2e50f48501548e36688fc14f979a9c09f83c94ff919be8582a52ac320cd937ca3234d112321a9c2660e46a7e26fd)
(b 165
(k 0x1074a6472527d31083c8e4a68a2aff42ccd2ea106f51be4a81a824494e4fa02348418de42c949f469010f60f13)
(k 0x2b4408d2a91e40f32950e0a7cbcc56a2a14e56c15e6d933423501829be4f890c04e15493148d2544d9a277237988090d731e4ad414873462abd)))
(b 165
(k 0x13748c85a1e28d23929d268a06ff2e42b4ba2346f23d3120ca96583792d3e6897313)
(k 0x1314b4d942d55107919f284af5133d4b907c9bd135555acb083408ee4b8de262e16caaa40525385315e8ff45d131bd0712f379070f65aa44a57af30ad89a629397a8b972cd))))))))),
(b 74
(b 117
(b 100
(k 0x30c794648d4344658686bccff06794a5e2aa262fa1a7fc7c25f137383ccfd750799f91b5198a02545014fc4f0809e5324aab44fa62a4c7e5a5710d98a26818f2729fe2d50b214d141e5e7b)
(k 0x4c42665291555491844361eb0aa2db3bc34b5c4cbfc2ce1e85a4294a626b9fe79))
(b 125
(k 0xdb0f20f32d2ad2246b04d7214a13fca909d119e69784cbdca9318aa4883cca4a9485133fca612e9d2ac791314ea44d6b50ef969a298a26b31ae3c9fe262ab30c7935ca8bfd0ab1)
(b 141
(k 0x2172f0969e68298896c050b3dd4ab32c43b8f2528d621a97a7cc63bc793fd262468fa94ff131aba5a8fcbcf6b5)
(b 77
(k 0xa510a1ac3b17d4a4aad52724cc512141cf296a5eb3096c854a36cb33c9fead)
(b 69
(k 0x25ea53043dcf286a5e6bacd272c4c53fc18c90a13434ad0d4651d5a88721562c308ca64db60a260ae971a479344c3489fe5889395c8d464f312d8c91ac32c44b65e31e328ab154aad)
(b 61
(k 0x30cc12cc934647b9fe2527930d133fe666d9212447931c2ccf23145755bdd1318eff36e32ad)
(k 0x36dbeb0accc12c4673fc166f33c98ead0c65494a4851d5698e58b0c61885cbc9f0916194a62a2a899b67f98f195690a4b)))))))
(b 174
(b 123
(k 0x3e93248bdc8d13d599e4d712e4c8c65994215c632ccf26890e126794aadc106c5195325997a23235ab496af4d94690ea5)
(b 158
(k 0xa8b04b135c4698a619825881ea349924d7a59a94528a8cb496ae33140cad344fa133714a966b7)
(b 88
(k 0x2951f4049d43cd12327096e6294e65887a84c5276526ad1c4fe8a62996839314e94f2f)
(k 0x2a2599e47d2026294a3ca64295fe6da2658a349d0b3558f25a8c5544a15b8b8ab4b31e4a7234a12c459a765e83))))
(b 204
(b 151
(k 0x1b6b34bcdf4f4a931cc530411b6b9e56660962a714a5ab0c7c9524c830caef95298e97af4349063591d3da020ae499ac16e66876183dd5d7a0d28509cdf43cc51f48e98d4eb7)
(b 206
(b 112
(k 0xcd22948e6338c653906b523690b847b0aad1e3e488f662ac687a2a94a4319147908d28aaa29482d94f179f8f6878a9454c720c7b29d0af7)
(b 160
(k 0x61d54a398a63c64795450f3cd15434484f355a2a86aa663a14a392230d8eb0a1a79a2b3f)
(k 0x153033151b52ce13cc30e323d9c28509fc654a5098a70ca4cb12f30cb15296654a1ad71152a61e8da42db)))
(b 63
(k 0x47d7a8abe4dd4fd1d03eaf54a58bcc0f28caccc57b862ab4bd5290ac708551d964f926b594e11aa52ad0d2157a93aa40cb8c94cd95a986638f743d5b2953f41cf35e98a91)
(b 217
(k 0x65984c528479294c11217b9b652accb10485ee936ca668c890a2a672cc830fa418f25498d4eb70d9b79ba8ea8e32cd92c4b52dd525e89eb2e2a1b25ea4d8e33)
(k 0x429226d9264f8f652ad47920cc3464c531c1ac838c8f6106a125422b43358ee931edb2b7091558d24c83ca4d0d152771ed6e3ccf92ac4b31d4abd)))))
(b 214
(b 64
(b 180
(k 0x50aa41271f40552bd1ecad09754906729aeb3087349ca3d8a95a9a2485274fe02b7)
(k 0x2e303484d10badc4f790a26ef0b7314f39aa3a0a99f9ca3dc644f68a59c54a117599a8a73c7e06132c5284b32a64331))
(b 54
(b 112
(k 0x6b2b44b1ec49a42bd29c1a5263d94e202d91e4d1419c35b23a22b19819519088aad4959685aa45152562f4509946495989a289840a9e2ee5)
(k 0xce41ad50a48a64c31e49504cb155a6c847c5f49896851a57aa50f73c9b60f29352a26b3))
(b 112
(k 0x57e3e9aa523ce5a333bc315df210a71edde68a069681e63e9329c7b98d6c47d1d49e62798ff2565a83a4225b154752177d145e8475c2df9894ee5)
(k 0x132551172d5526293a852e2989524e9de911035a93a56966779e6609e4499825a8fa618f64a90a548953cc812cd010e1429ed7aa5))))
(b 96
k0
(b 64
(b 181
k0
(b 224
(k 0x8bb1d6347498c5507095dadb32122a81a368385253d6cdad3390dc49aa3681851d528acc5358b842a7ad990a3a9397c989fe90a0e779e69fa0627ef72dd218bd142dd0a5ea2681a0ee5)
(k 0x13d8fa4f173dd1b40c2a6c68a9cb313cc5e9062dc8330cad126bd63852cc4f73fd0f54a5e7987bb1cb52f4e132cf3a2cfc162cb8a98e16f1743dca08d5ec5cd12c55285063cce2e779968ea4f07)))
(b 151
(k 0x52af49929cb135d0345cb30538f7314287b2565ab7)
(k 0x1e6bd2cc10af349906b71eccb2c45584190a335b9fe6d8c52148d254b52f54a3dc992dc6945d234511a63861d0c67242bd49d4a16a5ea95225f))))))))⟩,
⟨(b 66
(b 100
(b 174
(k 0x41427f2d82cf56d43449e2ea8a0664bfccd07b3592279972a899b311e441a3e3d9f27999ef7)
(k 0x3dc610ff98a4e83a42aca2e1fe37135a2309c22625bc55273e4c7185ef550d1988f2709b6614f1435ee66d045195a6396ac9))
(b 130
(k 0x2dd174f4aaa1f0b3a442d411482238a2e449833136ccb3bc3ae8285912f7)
(b 65
(b 112
(k 0x26ab42a9f21b8de16d0e8302da0cae504fd51d33438debd0ae3e8f60798f8cdfe87839b84f762a8c20e823d87b8ccc922e190444d4289e3c88363492b5)
(k 0x4e45536c9142c491e4ef31cd31a63c9d642bdc28d39969e6849ee8b89197d4e4b51f3cd176993d3fd033dd8ec9))
(b 105
(b 76
(k 0x9aff282f74f4ef24416a1eeb07fb165a819e6639eec9)
(k 0xb6ff3c5312ac6706f24bdd3d0c2db106912c698aa290a72819ee24ee115cb6798789f52d4c523414db3acf72ad0da0b2423d061f28337a1e7b8962d9123984156a553fc7319c5b3dcf6b7))
(k 0x20cbb32451a1e3309c64ae48f1ec386623ca069c9b6248857b9221312ea14793447b12551484f775b04b7)))))
(b 82
(b 60
(b 81
(k 0x6298c7f2e4cf2fc7b11c1f31f1998e5c8f66797c084fe1b8667585d0344d075ee6d99c5043a2ead21eea5268c23dda643cff7597657)
(k 0x58b3cbb1ace1224c729c15cbe17a493d99e749621d8ce5381345f319565733cc529c34cbe5e9ec670f82fc3c87a1cd316e759a67b24c67198feb5))
(b 65
(b 81
(k 0xfd19d153d416ab72bcfc470ff19d6b1d0aedd33c2a8924486a370f7698fa68962649d644be41ee4d0e8f6249121ab1c3bde26388e1f86a5899a3c8ba3bc7934c925f)
(k 0x1fe4d3241e592bd3ac8906a3d90e434230dcab454573e4665385ba1a67a1cab31d0929c8e038c52c431d8a4d124cf224353781d1f4f26b0f7779c20ae0f9344934cc95a8bb324f25f))
(b 100
(k 0x2d4791bcfa2d8e423eb521c9f346aa49c5b414b73c9a64d32449)
(k 0x5da0c9f17c87174791f41e4671bd6a3e8d6162268cd065c8491341fd6a418ccb91db2c8905d7591204eff3dc671ec5b268492ec3b074cb44e7bbacf2c1))))
(b 78
(b 76
(k 0x1553fc7cf73cccf3143dd4a4a5e66599e62934a88667b8427999e62c2c7bb4c85a7ea0a4277842929ee67bac0e4ae5b896c7cc53dd2740cf356996c9)
(b 100
(b 54
(k 0xcc98a4a859557b94e688a40d6558593e7bb5c556b268a4a6797215527a3ea895c7bb3d312e616ff)
(k 0x18e5a95c4c59a4947cb90c43533c555fe6b98e5b9543798e0dec7384920896a3f85ac91172d4e1054310d67ad3057359ae378fe6999e5387f324d30556a68886c5d314a4ff70869cf5ee39))
(b 130
(k 0x490e4d73fd6950490a4aeb08badd064c5ae53972678ab0b)
(b 112
(k 0x42c6489a2d9ee49a0c1ecceb5192359ee2e9bc21dae7b845caa188b30b3dc5d4194e1556a63)
(k 0x29154e14f456b5cff1463d8831a65a98e55318de6281558e7b09e2f89a338622e8922ba0c4fc921c862629e66f07f8ccaa2e892869f25b56972c9)))))
(b 62
(b 130
(b 81
(k 0x45d0f33cbf5a4f517289087c16324f8fe92aec919da848f7879f25c99eeb143759fe1ea76c3e0a3b53f59cf33c4b933e62263097b9f30b)
(k 0xa92da1c7f0cc8f0fea70593f90e479126f0ae4787f3899e79))
(k 0x1d6832e4c935c793fc3aca13c875aeccf1e4ff19cf331d0647912ad0b731d063c8e23983f906338de5aa84ed8785bca5e65387f6798cc1))
(b 58
(b 122
(k 0x3ca94414ad5d85ac5eaab70b5294ad8ba06928f2c916a87b6caa8f25da4630831d06a52ed3e42cfe6d91217ca320ca5096d564e44ab592ff)
(b 114
(b 166
(k 0x23e9f16c4f8f30f127709ecb933c0664a8ba5a3c8b27f)
(k 0x3dbbd0f0e181a2e85a1e16b0542d3d3189eb7304cb15a96a068da4a65b24495de2470f42d25418f2cd10b5461e9ca5a10d779250f928f2eb))
(k 0x14a6b8e4612d4db3a4cb244d30c6659e6c9)))
(b 54
(b 122
(k 0x43c282a590a2e98a5a929df55106db03dd8e5f4196e3d9b64482fa0c8f2247f308e23dc31d8296ab47f324f2ff)
(k 0xc27f1c420dd6949ff0f0de488e2570b54896e309eccf021c6692bfcc294816dc25aca5223887b0eceb0be46cb72ba067999ead3caecdb))
(b 98
(k 0x13c2d8925d87b8e4d31a9d67919a5a8f223912610f2318758b50b669b6489c44a46f528e62d8c2216831848966922759b659)
(k 0x19f25449243136c71041c959a6da629e8334be7fa0ccf2d46f23c731a9126132491)))))))),
(b 156
(b 182
(b 88
(k 0xb5aecf510a7ac04cf10142495599755d90a7a95a5ece4809665a9967e92ab594e5195a5b897c05eb59)
(b 165
(k 0xa1a2665d2d593d4d14352f48c13b39b3af2a5a829aa1a274ad28e870108586ace88a568e8fa97a469f)
(k 0x50c4d62697a529c8b50b6867a85aa74b31548c9f09db3a4613ebb84a66429013d65e5ba2259c93c8cb7445439089b9fd234bcd132d130b1ac85a9c8b3438aa0c04191a591a50a9f5d9465994ec7)))
(b 178
(b 212
(k 0x672dda32d4c727d0a369142acb21178b254595ba425d5d4106d10f4c72ea6c3f5215895a4f9564da3412fac9564cb2d7552c979869f26d625692a689ee75)
(k 0x7bccd2b0993aab29fa665bcbc9fa8e4ca665bc8495a9ab1a6e8ea4e9aaaa998a5c75fa1a3612de4375))
(b 186
(b 167
(b 212
(k 0x428eb052649f0c329e0a5e9164fa6d1105d5694e4597aba946b7)
(b 200
(k 0x5aa7cb9454ad2f4b3)
(k 0x14927d3a5d2649104dcf537a0a9aaa83460a9ea74b12dc5c94e5e8fe4fa6ec37505ca345d1c53a5697a1d425c8a5193e3f8c23aa156213a4d8eb794c9a21f4a31fd0526d6f69)))
(b 177
(k 0x4f54352523053ac5ee5e9233f13f27d62a3a4ea1a2ab9091af53e5ba7e5c99751)
(k 0x272f732d690d1a99ee9194554d3f2e48b5a67a10ab726d7a7ec342ddf25aac67aa3a9189eac4bd2b5752cd1a18e5acad1d3d5155c80eab5429464dac4b92b45150ab73d6a305)))
(b 212
(k 0x9f0a4a7d5e91a131133d3951d2f31d051625194e559365685ec059f15)
(k 0x8aa6c0fd4ec063ab28cf8a9a69ece5112dc06da4974cd1e6029e922224812451127576455714c84759b01425152ecf75bd740e35986a2a659ee4151d2e67a888ac9ecf7454b94456f45)))))
(b 160
(b 186
(b 108
(b 86
(k 0x10b6120d710c4e51c4491d425c924c8aaa08538ab7922cab43541428f34504d338970594bb44ad2ac19c8bb0a829fa64aa12e8b37cb532c751fc45a9cab28d0b69)
(k 0x5b9a2811c4892642e429458496187a558f27533412e5fc048a3a946ba8f25084a4f3092e29fc45055056143429c811d47a4cae68a85))
(k 0x47d66c5b0250adcdb4f48d0ad28d6e9e90a6094207c9bd66ad2bca3284c1b0a242e56e0b982d168246a6429c8a4b9825691a2d5674eca72bc8b2f432d6a970a3808f69dadd1550972d1))
(b 190
(k 0x454f2604ea4a90a508e505cc44a11d6e3154168ab128b414e427e5d5d96e349321455b97709444e52d4ad075609465b92a5383ad1d115c45942d2750c54f351)
(b 178
(k 0x14946ac423532c088d2de7293d0559272d10265a62c9956e6b91b51)
(k 0x4cd391620af99ae53fa091a1fa3ad048d1fa9f982749f2a9d16a32b0790795096e4ad14fd236a258ab29cc9c1118aac68a346929c9322ab392e53ba0866943452ecb7235390a13291a3cc56a31f))))
(b 200
(b 132
(b 178
(k 0x2d4137595797a5c95a5a994106ad10ca34fcbd21537210c37ea667894e0eac33c4ad29d6a08584bf436916832c2189e24b9d5729d)
(b 174
(k 0xa38f9223ad149b224990f4488ea4fd364ca7b211228d1365f98650cf15aa7e2926d20d729d)
(k 0x17b152dc276869e8494da46488216875b2bd235bc242c3210c4915648d1b5424c8673f47ebd4914e8f9514fd50c32c856f1b)))
(k 0x1d28484faed6127602506264aa2a9e857adcbb46e16659fe892024ea827fa7a3f4b7504af2b4bd85a2699))
(k 0xfd32c95a8ac4b30b751512589b626cb72c63e9488fb352f1fb3724d330b0e5519127e9422f5320bd9bc0491bf5626582c616cd28c2c546fd31ed71b))))⟩⟩,
⟨⟨(b 112
(b 151
(k 0x28c23cae8fab251a9cb911e4992e16b4149d4e4d51351c3c127335488b5aa329388cba54624ef9445155554f17)
(b 85
(b 179
(k 0xf285a7b515650344c990695ea525c9aa1467993d053928a8fa7a93aaa23e53170799354e1e4695e9729384c8d28f1e4a32e50731)
(k 0x3e429d124451343e8eaaa451713143d27448b26881e95d0f4a5512e5018baa448e1e519d281a3e9a8afbe50d215558bbcc1e54644e4685a1afd))
(b 206
(b 102
(k 0x61a9503061c0cd331344a08b244892388aa8fb0a94c3c16e6650834a5c7d2057a448a153a322e4bd29d0b17)
(k 0x42a244c61e47d31119a090b0f3468e9145d55020d0f3190e40a84b35e841a655a529720ce518af1f4a418cf30f2e54f1523e81a5287972fd041a94a3859318ba2291a32aa8a329ca542932f3))
(b 217
(k 0x9309748a2aa13f4b901ae12c347898a7a94c25260bf35b0cbd4baa48a9264892e54879c2d550438f8c625a1e5cc54fd47a9c11daaa4d528a90615531c7d4e3d89920dfaa3)
(k 0x13145d0f0bd2d662f32447b4d4fd09fc7e16879527ea729aa4610aa32a42a586a5244ad9481f54b314544f55534aa4658b83cd4652942aa9533154535244fd10f5494a508f2489fb2924dc4a7)))))
(b 100
(b 113
(k 0x13d5248d4554113d6391a448419dcc74550954c4cac89aa89d2a0a9270ca48a8a9144854f486c568a729c245879d14e5455274d51b170514a92e569123e906428ea28b176384d8a9cb31)
(b 111
(k 0xc74fc6422e54a3632c33948311961a527ca12919ca7b08fbe62e91a7e08546c5d2948de68b454416127c82bc158e91831cf62a459caa7)
(k 0x86bcc6747527554753f43a4ae46a4e3aaa4a29423ab1c45d5218f1729c798f8a33da02b3)))
(b 102
(b 180
(b 82
(k 0x45bbd31435133850f234164bf658d2a798e1028692452d1686964695e94e22a8b43573450cbb1891d8d3347c195ea62449ca53916345725d85194e459456b3d)
(b 58
(k 0x2ad5944d2710fa8ca5234cc4fd3377ab24cf028f93244b2f3d071128888a28d349664493345)
(k 0x97348f50f234b944cab3cc40656a38bac454598d5422e7e1df2364d1f5543e53fb18df31ba9554c46f48d3308b5acfc4c61a8aae68b3d)))
(b 196
(k 0x11287a12c33c48b1129143419d1234a1a5e9e2854f499)
(b 176
(k 0x24ec32142148b30caa55820d7285244c3a0a246114d8ca4e49d513cd392a8289174f42b4442a66187494cc8b53e528ea1aef)
(k 0x17a448e130242a1a694e5511d48b266823089224e5168c4cef042a3d45a093248888d24694fd155153923a8aae488a6642d45df29))))
(b 110
(k 0x34c2c27aad1558e419cb1743c5645589a7a9aa16a2a1e4fa62d13bc4f4d18fa620538f68ad15961e81aaa79)
(b 114
(b 76
(k 0x1291c41c52e49d442f4ba42a7a2a31d49a22ab2d4a8a9a9aa7a10b21d44ef4650f94951214f35553d98a8c21551556629ea6a303013cc53dfa63d46522a27114779a6a419ca63a161e9f)
(k 0x45a84b24098e7293e9ec5c455565193e46856ccd0f48a2eef0799752e0aa974f9ca46a7a17c7523c8d22d5650a2422d06519c24690a5a8235ca8b31d0d3f4f34f94299))
(k 0xd136ab4125062626d63a727e9a24895143cfd21535554554e2488b2b8ca4f2bd08118475559ca869a26191d4652b48d0f02b8c751b990f659a286c5535394f2b5)))))),
(b 105
(b 96
(k 0x18aa548436c793fc761e4db519aa751b6a935c89a1e779aa9110352922338aa3c870a958a59a0c40e7ecd)
(b 74
(b 181
(k 0x5860729334e73bd134843bc7955652859fe90d244a52263ac290862d54f21836566cc41e58e90922529216d90366a2741)
(b 71
(k 0x12949cdb484d932d13334898f185a424864e819b2a5)
(b 203
(k 0x6d294db4d4cd078c75ee879b265a0677ca4910c1709a265c4c24ef763a266d99a4892f33533246630b)
(k 0x4bb0c278963da9485a426d9fe790c17b87fa0c7930d4a89862a949136ccd3fc2558a790bd550f))))
(b 52
(b 214
(k 0x10b484a3a5290a0d133bc85a06d5262a8cd42dd0120a32166f7404d64f997172ea85a9294a769aa4227eb7284545fec532e2f710a9818ef908c52dccd2ce16196b913cc527e2f45)
(b 181
(k 0x147aec5d273351546c38ee24899a80a36bacd487891b1ccd8b9ce8da2b4510fa399a9f9174c50f3558f0b)
(b 71
(k 0xc75c515344cb3dc44e4e8da5281880bc4cb8baa44ce2e65b35210b766906939171ac83106a2c9d8f0b)
(k 0x2c66b3c5155c5453647b32d0b147419528b99a9a98e4d46ca031743cd132ee245ccb035b1d8f2ba3e5c91a3dbde8a2dd8b0f450b349185cfd21))))
(b 181
(k 0x16105bc0eaa9e99a9acc4b939cb11525b99a5c9ce62c5c3dd52638f21e56e6d93f3e52366a2b41)
(k 0x11f639e6f72a50b1665b9525c8b709a2ab14f332cb32e42f5509ea949e24ec73592747d1545c94a4e6b2e47b7b8c52a4b7708912a527475973f16635a1641a4e314b7708f2335966f)))))
(b 113
(b 123
(k 0x1fe324f9ee3b477359e253aa441a4e0cb0b34421d071908143c9cb6086874cc971bced435e2538ed485174fca746533084ccd0632b54df10961c34d6a5)
(b 135
(k 0x65aaa94ab2749e99a7b0849ac875287b4fccc43d5266c9c55b2c21ebf19)
(k 0x13f0a579a5e669529f93358d15217213cc2967acd32cd609d3ba151f2dc6b334950a570bb50709117549a285a426b84acbd1d49d290e154c5d1542c1d6168bc854a4cd151865396f217bb8d19)))
(b 112
(k 0x2a4ab1ec4650e6c8e5364f6ad8e6a303c986573158e057938ee84b0cd925483549320da549255623283364e11e485255271ed46930e328cc6528465be8f8d71d11987a0690a2ee372a12a7)
(b 110
(b 142
(k 0x47d4540d1b39d131c6b0a5e90a130f)
(b 160
(k 0x43c87ac68a887b1ca93cca0c84be45ca93cd2124db4750a990a2e24853aa4ab24d8e0f2d951d5423f558b85162ec7454f30933094aa2c84bf3d)
(k 0x35b0cd932c9d05fbca9c6890b29c871ecf30f3538f6d198a0606b2f90f3108d43c5d03018e865f6393a81a9e7aa5)))
(b 108
(k 0x7921c8d25cc503db044b21d19418ea72a7c6f14a629fe549e672a9c1ee3b22e4fa167bb350f4bdc635a4272831c64a751b0c11af7559aa4383a9e4ab30d2f5194ecb)
(b 196
(k 0x5155142d1b384cb43c3b90622a84295060bb19669467b1b249921464f644d9675)
(k 0x206a5335614d549514f3484ff10b6d9ff0f10fa8887a4c991ec216e3213ccbe1b2571eccb29e8a3cd0b4d40f747a0c84eaf7)))))))⟩,
⟨(b 97
(b 199
(b 165
(k 0x2a313584e75053140cef41cff42c2a5c651a062f4a922d0e5cc64e906d22ce23090a7791a31818e3eab20c5091aff2480d626ab246ff2c9033fc85544f325)
(b 151
(k 0x25eb118c43cda9b2368c9da8fa0e791dc22339506360eab12262681857b55272f61e8b)
(k 0x10f3791ee3424971dc3b916a3036a7485185624691943c8b448495ff332c851a2cd210f93bb50928e5e830ef468f29793187a3e80a442cd2343d099288ca848744845a350977972a9)))
(b 169
(k 0x1dae54a55511fa0a1ec7126b19062331743cbd7293a9b2a41dcf65f8de11f3c8d2bd1ed2649ddb2f21e4b5334be2e94a6ab0962ff)
(b 189
(b 151
(k 0x4f6830144d31042cc4d30310a978b211657589da25a74a33613cc3c499da9e87cc44a33b51717)
(b 193
(k 0x92cb52346d0154425c7649a4a3b8496eb13465da7f9d481a46879ff4524a589da448d2369aa24b01544f274a7445f0e5fade809fea7a3a2bf1944dda8b)
(k 0x59e7a55c8d1d2227f9da8fbe50910a45a729e936910879648949845cccff468ea22542a91e40b2ff42952266ff449222327b3c8d24d942c70e38c916949da406465c892d1dfefd)))
(k 0x17b013f50f44c3fd25245314a5199c88ca129320cff2c65e26d252258e425193fdfb0b))))
(b 105
(b 88
(k 0xb1c9d155050f22457d338ba830b22e87ba4455058ba0ee108aa2d2d8da1e449de8389279)
(b 102
(k 0x4091a6b24c8f1fd172849726ce9144e12dc285068b94b3fdc2545d289)
(k 0x44c2ca128ce926c8c91a4d8da289422849b589c25b8d2092ab2dcaf22c5b956579165d26d1248d035050f42c92a1ea887a3496e8d9df15414f283)))
(b 113
(b 102
(k 0xab22d2789a7aaa8b31fe89c9c1166b67a1b1524c94126027090e74c5c45a4e82bbc45aee809c27e9d289)
(k 0x20c8b2cc04992c4d3146926478454fd92c4d175548f40845cbcfd44aac638da7e88aac5ca82a6c44d06449de988f14653122e2a82843a6337729d2454e942c55a32369fe86a16aa937253bdfa9d))
(b 117
(b 102
(k 0x1c31546531051a060249bbc2151a4b85f4cc631b5164da1b25016e6e128ff252c92282886c0418e3286a2737415de98a1ce9)
(b 99
(k 0x1d51a8b9a5253bcc72468ba0a728d28108c98cd60ef8cc550b439d2910c645a5e63a0a0c71b48831c055143dca79)
(k 0x22ce508ca2a5f4e566979fa1631972a6c7531c4092e588f20491e4c71549d0b115808b243c4d1a4d845e2a812347b42d22ab)))
(b 89
(k 0x15286c944362a55c2d0522a2aaa91647942c939de9155bc4e52328da16394a38ba6e92a52869fee9)
(b 141
(b 85
(k 0x12741c052f3f4911227ec2c5497e4ba26858f224a6b1e4854c53d5192315)
(k 0x50c055e3ca0c7321c0f7019390e85a1aab3a422a574086b1dc874195e2da7a59a1642cf67489290e832468aa5e793a4c6a3))
(k 0x1633187a2ee53fc9142c4ddfa7295248a2ea3))))))),
⟨(b 174
(b 90
(k 0x9320c6b0f2bd49cb13f4c31be618fe49a26af2e426315434fd35d133699a7c8fe454833e51d335ee8b)
(b 98
(k 0xa3539b21e57a670f729d625ebf41dcf2cd0f72c8f2829627c865264989e4592c5fe68887ac5013e4af344da83)
(k 0x23cc50831654e8925c653341b51e06398bcc674148314716dbe7f9f2a1a2d462c9f479916538ca0faa76698a418b299)))
(b 84
(b 101
(k 0x22a852bc813346d06371946e53d459146628da202ff418b2668fa8b)
(k 0x70b64fd2e4ab1461066b25c6f3f443d2680b65524903d4e949cd6933f5523f546e50ee4984752ad9418de7a94639abc3dd2e0835caac475b2af3952a499c66891e394f71e6e13d4d11e49520d468b))
(b 204
(b 151
(k 0x41b15324bac41d2fd5797a951f417ae349aa410a4ab0c83358b67e8772a4951f57a5387d1a4c525516a3)
(b 85
(k 0x247014c4fd0a37e92b0d35cf93347f0b12560268a427099b13085588855192a44d0153d2317a51c54f94199a454a1264bd2ac9504b7ea8c9af7)
(b 107
(k 0xd69528c9311543dee7ca2626a0ccd)
(b 206
(k 0xb7314a4f91fd231465492b0533420d422c932589466292a2e50f435fa66952f7)
(k 0x8328ce90419dd4647a1ad921e919ae8faaa949f20f2a17b90d43d2182af407ec554ef72a51e4b81ad4e8f419d218c81454fd2a420602748f28351828e468324cfd12e5594654af4675b)))))
(b 214
(b 54
(k 0x8ea3dee45a9d0126268a2ea13a4af0d994a5a50a2e7292945d5e89a542650a319d2708f225a853bd174586cbcce545d2aa3)
(b 64
(k 0x2ae2e778f2bd384e924c7d20c8f344345fe89a7281872c9e2ea90d283a0680a4289845c9ca1194852a4958b98aa3)
(k 0x4791638a9c419322c9a2a13bcaf10a34932629de68a8c1b5c229cb968a0277aa4419ee4ca063c8559e4c52e4af98886aac8b2bcf744dde95)))
(b 64
(b 224
(k 0x17a43a641cb319ea2e95384e924c8f3443e92a45a26a312177a2e72a26a9)
(k 0xe5265311728a9fa953ccc523c6d037916955e906ab24c3a662a11ae8b9fe10a8398a262651720dcaa30d1a29de7fa0e8da261c3450b936b445ca54e598a72a9))
(k 0x23cab08b4290634a8c1ad625190674a644c4f744d5672898cdd2d4a51744d5e95)))))),
(b 192
(b 122
(k 0x5553afb414db4a5211274ea4228a654853282a4613c8b25d52ff)
(b 167
(k 0xe18aa5e639ab1340c793ac22a9594952ef1158697e939d29d079544a94e4974c94a4e98eff033a64976a9165f83ad2e32a64792457b21)
(b 185
(k 0x9b275964aa32833a41965e4c98e4f9764892a7593a7938449932489d224c997fa2a75898c1d2ab5)
(b 203
(k 0x7925c3d8aeaca4a132972543d9064ba6d9613321455c2bd2740d7054c82560aab3fc898d72f6592621b435ccff28f053d84a9ed16b5)
(b 212
(k 0x3a50548454c447b31ceb0b57dc5452865384194f68a935331475ac85325493b13)
(k 0x792d4c72ec242b583a26911c69d0e62f88e71a3a2d4ee339d21d30d4b897384958a98e2432353c773d50d12f5abb51d19c70b1cf763))))))
(b 122
(b 186
(k 0x4192e588f2f73bc674bc405ef0d414db093da68eb0a6288a66a8a021fb15929f2ff)
(k 0x46503454fd11d74a2aff384f31d28c87fa0d15564977b8db819c24eca47ba1a7e9233f44990658c552725dff25))
(b 92
(b 168
(k 0xc66dab2c59fa2916a6d9944196a37a4a3dbfc9d11598ab247d293ce327ba0231d1547e4a79)
(b 188
(k 0x226b5070c4d15274af514343fd5286a5e9098e1135acbcc73dcfc22c5b5f9c2227413acff4556a1d69531cf21e53b1f13a3cab225e427e98f01)
(k 0x2252950519514f3384a0a725fa0220913210e949d591a53931dfe47cd34e4e1057116b2189124e8d3511ee268c91948d114849d1a491c7d2783890ad4e13a5e731)))
(b 102
(k 0x13e4d912d91414da9eac912819de789562469f7fa0c8b07f9867e798d2971067496a9d)
(b 142
(k 0x1e4f69097e9b2d438e06839fa954e4890f69d24501)
(b 212
(k 0x3d53aff4a4ef3ccf73ec6f1ee4d962529f649)
(k 0x8c9627b24a9d224bb102f32444d93a83a070115608c825fe949e5133bd394d92e7d9293ec8ca622b9f681a0f1f44c2c4794d92a4893a7b22a77a0e74a2681c04ba79d9521)))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x100000020440040180000000000000000000000000000000, 0x40000000000000000000010000000000001a0050002000000000000000000000000000) ∧
ClosedState 279 (0x20040040180002000000004000000000000000000, 0x40000000000000000000000000000000801a0040000811102000000000000000000000)) ∧
(ClosedState 279 (0x200c0040180002000000000000000000000000000, 0x40000000000000000000000000000000001a0040000801002000000000000000000000) ∧
ClosedState 279 (0x20040040180002001000000000000000000000000, 0x40000000000000000000002000080002001a0040000008000000000000000000000000))) ∧
((ClosedState 279 (0x20040044180000000000000000000000000000000, 0x40000000000000000000000004001104001a0050002000000000000000000000000000) ∧
ClosedState 279 (0x20040040180000000400000000000000000000000, 0x40000000000000000000000000421084001a4050842000000000000000000000000000)) ∧
(ClosedState 279 (0x28040040180000000400000000000000000000000, 0x40000000000000000000000000001004001a4050842000000000000000000000000000) ∧
ClosedState 279 (0x800000000000000000020040040180002000000000008000000000000000, 0x40000000000010020040000000000000801a0040000801002004000000000000000000)))) ∧
(((ClosedState 279 (0x20040040180000000000000000000000000000000, 0x40000000000000000000000000421084001a4050842000400000000000000000000000) ∧
ClosedState 279 (0x20040040580040000000000000000000000000000, 0x40000000000000000000000000001104001a4050002000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000000000020040040180002000000000000000000000000000, 0x40000000000000000040000000000000801a0040000801002004008010020000000000) ∧
ClosedState 279 (0x20040040190008000000000000000000000000000, 0x40000000000000000000000000000000001a0040222a00000000000000000000000000))) ∧
((ClosedState 279 (0x1000000000000000020040040180002000000000008000000000000000, 0x40000000000000020040000000000000801a0040000801002004000000000000000000) ∧
ClosedState 279 (0x8020040040180002001000000000000000000000000, 0x40000000000000000000000000000002001a0040000000000000000000000000000000)) ∧
(ClosedState 279 (0x20040040190200040000000000000000000000000, 0x40000000000000000000000000000000001a0040022a00000000000000000000000000) ∧
(ClosedState 279 (0x2000000000000020040040180002000000000008000000000000000, 0x40000000000000000040000000000000801a0040000801002004000000000000000000) ∧
ClosedState 279 (0x20040040180002009000000000000000000000000, 0x40000000000000000000000000080002001a0040000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 108
(b 179
(b 113
(b 82
(k 0x4aa9c83274274b520d331b26c9704e906991bc8f29cd6450d62089a2488a6590607f139b46b2c9028d08b20d3275)
(k 0x338b28d1aa9ea5e7f9ea4199a993f4f12b41253a1ac951843d48e2b9d4cd19c35cb24e91a6d4ca2c1fd1a309165d82f51a593d50d36a5c4396620c6f19d1a4a883264431bcea9b))
(b 117
(b 203
(k 0xda5729c79254b326c5e52e459ca4193626cce55a34a1131358fe899068704d95d1e438f211b792655675)
(b 82
(k 0x2ac8725ca126e9da7aa7a9a97c04a70a13c8b3a85063f8b653c7c4a542a693159e8a97b170f09925cbe13d2d9648b438ea28aad98c8b1d46d55a5e8d)
(k 0xa1a8932219364b91619c7926c9722d1b6b0879b47520d214c96653942247514f4db3c9374d5511163f957790d63fcf5134bd1a5908b2ad323ca5e2acf14be020bf458fe5919c831d43aaad1a6f)))
(b 125
(b 86
(k 0x2d47928c1256a8b2b47326c3ca7a4d9fe8984ca1d673453d46e62f505f5a9424793625f1b4f54751a14518969187a898da2c8a6bdd5116c6d1e4eaab)
(b 76
(k 0x14562d0146c59a8aaecf41d5464092a262475094f51)
(k 0xb6a31cc952acfd27e8f2b41b5323f94221e809aca11fc3d4292ab50fe369161ac4528d0aa7036a85fe789212848f45a5e0759fa8d36131b9c848f46c515356ba4294a850a83)))
(k 0x5ac6b15155bf4af3551d3c52711a50c8d1d4bb7aa7a59824a2c791ad2f49cf1379a2ad2d41e5420c67f2b9660f244acc8a0f56d8b27f25cab16a6d0633f97e852a23890a6d9e51aa7))))
(b 165
(b 187
(k 0xab1733b57a5794653daca893e808f6439565794e9b88151a3e202ab434a73fd1f5fa140f31b569967fa1af5)
(b 155
(k 0x3d6a3374cc4f97246c455b50d2f13288af2ada6e8fa6626e97b2c8b21c9527ea313)
(b 107
(k 0x10120ca8972ad85cb1a55c066e6f26ea18a8b0e267f9568ea3686bd44ddea8f9494dd43564ef80a3a3d81ad3ec320c4348a3aa757285)
(k 0x60430e268e9fe9b91350e1a8510d5cbd456e3a86932a3aa28f88d01ad168d8db0d1d27d1f20ca71ec97b2d0aa3))))
(b 151
(b 177
(k 0xaf35b0c9f3b44da46a7af4919aaa70d693a96768ed2bcb914f5ea8657afa4629e772e57e172af53ca748dea8b)
(k 0x8b2d53f37c1b67ab92869da4e37c041eb2f45a6627f2f5ea9e53986136bd21caf29d1f27e4f1313362e4e25f2113f3fc9ea291a3a2e4b51aca71731d2f4a3aa251c9d0a25f212f426d2f27475330f))
(b 130
(b 82
(k 0x1215aa4e5ec051f12325d7a5a9e28ec3454cfe2473b1fd7a2d63a20e4f0f0835792e2197aa7a9691845ae523284af2d422e46a193ecb2b89fa642e532ed23aa5a7eafa4eaf3594f11)
(k 0x17a4f9d4af2b48910137a1e9b0795d9373d0bd3f888bb5234190f404b94b93a53888c0523434de0fe971d4b917a4b93683274a79fa64baaa288a1a9184ee9e7f2bd4348e031b))
(b 186
(b 74
(b 212
(k 0x50d114c50b3fd0102aa64514d841a6ca31eac32b49313)
(k 0x2629b1fc37a7ca308d9885acfcc216a4dcfc7f27c6f24a644d837a6cb924a6251b447910f35996d3a768f9168e9fe40a1a17b1327ca38083dad4ed26c832757285))
(b 81
(k 0x234850b3c05965c96640942af26c5868eb3a5e99bb43fcfe899ee558f2598c24c5132cd373f)
(k 0x3ca8ca11fc9d29c991546197a53822cd6db2927f13251bdcaa3dc7f36ca73c851b2cb922cbd24a3410d1a4e8f2379429b1436196a18d4e7490d5e8e92f4f52d4a345889c051150ced4c59685)))
(k 0x17b3f28d273b480a7e76a3691bd427f438590a8f9da8693e9193f42d3b2a6f5585273b62675))))))
(b 110
(b 142
(k 0x2b31343ca34e4479023894641814a8c4123cbd1c45947c833c846a5c8f28d0d26ca744c8424e9787ace409729d84d9e48988b942ad9653a4e112835187928c95104831657b15)
(b 182
(k 0x1311247948cc7083448924fa46639ca246c7394f26f0bd3f9125093a5589d5c99e3f53e590a37e9ca778b23f55332c92558acacefd0c3a34cf7ea2331394f2f5)
(b 202
(k 0x2e686c84594e52f394fb0c23c91a4e896338b311041a2cc23891a2acb214f1f2f4beb128d33cf315)
(b 72
(b 232
(k 0x2ca7c3122cab224225564f984203531fd4630d3e639242baf52480f5126b8987f126424f9ca9b)
(k 0x8aa2ca728e869ec2ae2a7ba429fa3a7293e858ab26c9f89a34518834f95e55986cf0e55193e2c98e33906539561219cab24952536146832752131ce527cf301))
(k 0x9b3ec106b23e942519de6b845b94fd27ca34e9764910d4f8ce3f9565915a618ce309763f9065593114789a62a1c855d43d3689)))))
(b 114
(b 130
(b 96
(k 0x37c3d93246841a350a9f)
(b 92
(k 0x2028b48c779e49b5540ba8b419aaaf1fc155062c892082854682f974f29f)
(k 0x2146125c817b90e4988b44aac7923c492d4af07956a6c6b90610835c19ca9744954443e467698e8ea82854681650a8d1ed1f404151151b3c8c72148360512aa95e9f)))
(b 123
(k 0xfe7b2f4498931ec713c4f2a12248507937d1a4091e4293644926ab2d4af2e42ca7aa8a366b886cf551554f2c08174b23c9ec2acb23ca34b92bd01429369f)
(b 165
(b 96
(k 0xf6a3085a390e518d676a7ccf2bc45824975064ca8e4f9d2b9)
(k 0x2aa4d87aad0795697a38aac1e50a44932468591e5da9f0851251a509024ca8caf03b53230a2c79569733b53e438ef3b4891e48121ccf5591b26c8d264855183fd3238a2c852ad5e83))
(b 81
(b 179
(k 0x11644ab4a323c8d3c447a74175729b11a408e24e912ab078b2cb54052f26c926b9eea11024c93a059a3d45428d90a79)
(k 0x22cab3fc8d8999c51b2483fe02494cc2d1f13a8dc4c48d0f9da4e7f9554fd1b85842bbc892749989cbd11))
(k 0xa121c9349c993542357a938f2399e249aac6b)))))
(b 96
(b 113
(b 82
(k 0x1752714349cee4f9acb51317aa6a7526c7aa86938a1c6d5949d334dc1d50e44937477e9e25f0a4965fa4da5422c6b7286b7e8ea3ba4e86ba4174ee3a97e68a2a4a8491b44b234d683)
(b 52
(k 0x1eafd26459454831019a9aa749061eafd688f53f56b20e366d067459fa3686f3d5069b)
(k 0x1ac752647d12a8d9fa4f84ca35ca292a1974e527cea55113bca6c8a8a3a2a41a7e4bde4e52e9f61eafd4541762a7e964fb8d8750fd6b9151d4625910d321fa41bd46f4fd55455a26d)))
(b 111
(k 0x30ca18ea519267b2b42a6493f9268b4541fe2a3589242bc44566a72926428e55192aa7)
(k 0x4464e3da8e789dca3334809eafd25eaaab420d1f7e8519868f99efd5592612af548d0f28d4e748d10fd45a1e6f1d412516538991e5fa3abd55abf)))
(b 98
(b 111
(k 0xff36c853a94e41a64404ea409867897a4931c51334148825e9967d9324a9ca612824a84a9d48131ce5604522023d9d493209e41fe9936d9643d01435115e9a212abd4e4a731d2659)
(b 117
(k 0x8d12420c9366936728ea99344851448a841c3d211118791b36c854694ebf55892499641d4de8d83a905326d88aafd3f28d011646a9fae5538a74047715d4728c564522c9d4c726d5679)
(b 107
(k 0xa74aa6422c854ca0c4095a092ad4499a4ab0c21a81618da419ae8790ac7)
(k 0x3ca0cdb264cb07965a8c7719e1facf4050f4c9a25391a132411d45d1217a8b5c55415650fa8aaa2936cf222c8928c752367aa3a86b1cdb61ab4e5))))
(b 113
(k 0x6b24ab4850bc9255a4a90a8114456906208fa47a644591a4c90a2546d56c4913156a2c9f0d55392a90b94ba89)
(b 107
(k 0x989fa892fc6757410d4095a9892a87b0c2b46d44902a72e9aec733414656a0495619ae4b9d499)
(k 0xa30852f8f209721a64105323ca14ea6d8db264712154e24af46f3d43c97e7e99e6684963a468a91212479234a70db3a9fac332c897a97aad)))))))),
(b 94
(b 76
(b 70
(k 0x272b410d63af4e9424f66b10e0298fa1c07435279ed8e8799e8303b43a126e9f2558be0d5a69688d3cd0f778968d43b074d10f6969058e8f)
(b 169
(k 0xd62f89ebd3d4c705f3d98e498c61d89e378cead08e3d87e0e8be5987631a0c21eca65ac63d9ae75a520f6b3778ce3058e7fa4ea3)
(b 97
(k 0x23c6b01dab5065195c6f18c6399a598c65f)
(k 0x81ab4568c6a31bc2b4cb138762ba3c4a50696af278aaa86a9215187a0ccb3ecef7580ae313d9ac09d568f0ca1d8c635a8c3d88e278ae34cc683989240a4c15fccb9891e779e66b9a291))))
(b 108
(b 196
(b 75
(k 0x21c21cae368e21c8ba07b929245d148c283b0c1853e2f8c643865c44872483f3d4ba8304943aa29f99e6f01067e85b2c928d)
(b 70
(k 0x4391e8588210725359d24f92459586a88de6c95a2f808eb933ef3134197420d72658d6a90154799e43d06d1)
(k 0x174851241ac83668a30b9239f2518372ba0cc3658ec419a24f87b20c471bc3b3446b248cead0cf3590a0376595c6f28c5f4193e63)))
(b 136
(k 0x20d0527c83a16929dc4e616a895287a4e77a0e6d)
(b 178
(k 0x68c24872b8f67f8d13d509879dec30f5879de668c656b3cd9028b2dce15d213fc7b929722e5de67824a1c9f344ad18e1e83051738e70ee046149dc8f0d64a9c94623b2cef4650f248e28d)
(k 0x8cc3c0f592d0c928293e689deeb21e21e77a4a8327ccb24ca44961e4fa0aa4a72ff))))
(b 132
(b 81
(b 64
(k 0x48e4aa4a42ff08ac7cf59299e0ec632b46d87c4c3ced29288fb1dfe2173f3d6268c8f544d192161f31)
(k 0x4c5132b47b23e6da1e0327718e267f81b9943b1ac5d2cc379ea6310935a2aa898e4f989c46d))
(k 0x17a37b847107b98a42878639ec3d9dce25195a36831e4aff4d5211277fa167983b8a61f3130879c2d131bd1f36d22c307998d131b57a56922cf))
(b 156
(k 0x11321c6d35c244d6145062f876319525195b1906d419222346f1dce29f1ce54922e1)
(b 164
(b 196
(b 52
(k 0x1152e4a940c914b4a89b2c11821e8f64798e710576593e748d643a9e3058e5c9a683)
(k 0x46906412a49107b5e996639c41c506679525c8e4c10ad48906369963b9b632d52a8882b049f334c70c74f9dce229))
(k 0x43c11a9f388a2eb555052442f5278c8e265a6a92b6c568e24f8daff))
(k 0x2627723ce123498a326242931ca92e6268328c3b91a4191e3798e71))))))
(b 98
(b 131
(k 0x10b27c58892308da2c9a248ce47907f9e55a688da438ef27085a0c3b5889e688ee7f)
(b 176
(b 81
(k 0x7da144903dce2fb2158e58b34d71b48906d124fe7f8eb2a2949d666a465d0844a55b2d4658e69863429e4d1)
(k 0x85124592c48902fa1cda6395a51912c31949110e308fe6d818dfe9cac47b9645142922b50775898ed707ba258e519662c9fe668da429a279))
(b 77
(k 0x21d7a6395ac30e13fcb258ad4215fe24962988e26d9128324440d1292b5c569464497a4184a56af76984498c4f1646d206092b585a4a16c6d7fa0d8e79)
(b 185
(b 59
(k 0x3bac436964d118e7936c0b2b11ddfe249a2708f2851ee3ca52968ee98a44335627d9ee3f9e2689ae1043b0a41498c1d164d33c9b683)
(b 41
(k 0x2c4fe851ccab27c164da338f29335c2c8da3e59a5198e6b89688ef934ca31253dcc6c7344f26da0c598f20e75897cda2a2ff2c9a287)
(k 0x3b87e36a0c890ee339463f8ff1e506cb01d9fcf22c9a23ba4c9491268a72589ae3dcff3346d35c79928ff33413074312cc4f1de6287)))
(k 0x3bac4511c429124591e40f23b5a8ee329862da1c0b2ff4287f124f7344853ca0c1c59a6d9ae368fe13158bfcf7124d13850a2427bb4cc71fc249967b95a668b2175fe42a0cf351)))))
(b 102
(b 124
(k 0x3fd967ca0c87434628b5a5884bcc9e6b9fe6ea4c4c5f67b9b6242634e5594c52d165fe04f2a90e31a0c592f4711ac1456a1629188d96439de268d)
(b 136
(k 0x44d1a4790e289ea31c772128f1fc2f6267fa349f2cc948991e4392636a524fbbc438658aa8d21e269493eb10b93ce521277b9de1e1468d3dcb91ac874649f3862689)
(b 160
(k 0x51513270c4212b57d9a277906424833bd1e4f9461651346985292c421e639647720d26164fb3bc3be2ab1478879fe6f16cc3449b4418ee2f8e251912384ef2361a7888d545313ec19224a3345fe85)
(b 142
(k 0xb52350f30cb228c942d61eac9fe3fc6128d234264a18662fb1262f9fe3fd0674a4e43946d10526268d929a2949fe819f630c851b66289)
(b 166
(k 0x2c51a591c45122492962288329893e2090617d70cc483448626d11e2c926468b527d195348d093a7e672532df606d2fa4e931ea8f28da261)
(k 0x8943c922881a9651b250b5309864191290b44468da87ad21c8e22892543d8b5556930912ef11a319121d8a24185ca2461144ee38855984db31))))))
(b 99
(b 108
(k 0x20c0cb9fd448324bac4c4eb49529659822cb297b9ce7910e3190b13f618ce97c4d1941cff65b5c939d689845662929148abdd1d465070ef6191b13659fe1ec5b1ac83234ee85)
(k 0x676da2430da24158a949563c9e6913acd73fc488aa949ae7f81eccb42bdcd73fcf2bb0339251a44a062a82fb5c8d39c832245d344f2b3))
(b 97
(b 108
(k 0x6690e3697a3595a6f2d47f1372d4de67a4e829d67f9b2852243ba9e568da1ecf92b4cf0ec2a90a777f8769ec774750933d9a8307b2f8ad2145f23cae378fe678bd17d5132cc923d0e79)
(b 110
(k 0x2aa3475bbd3135c439ee7595a679e4d1)
(b 114
(b 76
(k 0x489bcf9425232465f0fc7f06d468be1ed0a5705f42912418fe47b1c164be4490687)
(k 0x1fe8392964493243d1bc7f99a3082126b92b3431df6ff21cb24795a8d25a94a266b91a9118e478ee1dc874190a89))
(k 0xb5))))
(b 103
(b 88
(k 0x16a6297c0636297cad949d632cc42d47723cad1c5eefb166439967d81dcd629194797b9c2892f42d65a3b9c2599ce38bbc1ee323898ac9)
(b 86
(b 108
(k 0x154eb2146d35c9898a648e2ff07aa628aad41dce72ca62cb4650a6ba16648e313087b150b4d43539d13369fe758e221e5932c631dd0af7)
(k 0x24b5cf736c9288ac95350b2857b8f26b8e264a5a85892964569e4897f8494daa8992592242ca595364a449929892626bb))
(k 0x164792b413d06638f28495a59a2471079448926290a608eb3fcf735c1250e830ee2a8c219b0f24824c3ccb1eca8bbcc536ad422af7b29a6779e5628f36cc9)))
(k 0x454eb3cacc6d335133fcdb344c90f2878ae0c38995da27d91a679de799921de87ca50d44ce75da44b1)))))))⟩,
⟨(b 75
(b 189
(b 97
(k 0x50a94552ba7a5993667a0c2922dbfe3e8793667a1c9302161ec72b90f0852d46d03439666299e79087ba58a439363d99e6f)
(b 83
(b 100
(k 0x428428bd44a92dd2d46c419ec27ea7c4cff929ee96a34cf)
(k 0x81a1e794f4ff30cb70b2929124b50343d253ca844282aa35923696224922112835baa443e2289aa210b3d8ba7e81a5a226151e50f1f45fe1e889064945e4a9b))
(b 153
(k 0x26dfeb12a4a128d1b3f4bf0853d942548de9f820d7e3dd3d3f4dc3c93)
(k 0xa5638e68d474142c72361e889268194a7928c43d8e1e555498a3c5cf93791a91844d2687b1c8d1ee7e5fbdc1ed123c9525f8819e4ff2dd426289faf48d12c9352946e1))))
(b 177
(b 159
(k 0x9cdeca7a1e79a8e67a1c53e86bfabee9)
(k 0x10e46aa421e85af9ee94a7a96852c5cf726cf31e6aad30a8add424491e4892646858a15514f4d14b536eb33c474e92fc2a37342a1e96a1c6f9189ea1cd13a52da7854b459f37))
(b 183
(b 83
(k 0x4fd0f344f341d051d61da6f6310769a6e79a1f3329e7fac69ba36a5a2e81a267ca0a8389eccd4f52de667e441737fa0d7b44e7e82ac667acea79f31f1d69b9eafd)
(k 0x7ea3e0fd9ba8d474151f58ce90ff74d3caf9d0a1b9a3e3a4f64d9a220d1f26d252947fba526358c73f1eacf))
(b 165
(k 0x18f214dd2946c31c8792c8ce913343ace7b9464fa9e53dd31f)
(b 153
(k 0x5040aea3759361fa5254c3c26e7ea3a0ea7a2e7ca7a8dc7d37)
(b 159
(k 0x10741a1d054fc6394a679461373f33c3fe469fa8e92a7a89a1d071f)
(k 0xc74fcf948d4b495434dca308fa1c769f9233e42de673f4184d9a6549924f98a3b3ac9fa3e12d438af1f4fe0a836389fc151b40d0733d0f4dd7b47)))))))
(b 65
(b 99
(k 0x4654131ceb56d4b50d1f414b54dc31ed641a6682a3e8cd1c47e0a89a1e8ca4a35a2af513d7a99e2653d45c5bde719224a8bdd0333c21e3e67b46d68ac7447d557b848cf2f59284da1cb737632fd)
(b 123
(k 0xeb13d9fa3690a670543c69ad6759ea7e93f230874b60a83a26819ee7ea4a4fa2f1d0877a9052a4a529ed63fd179d8f57e864a0a7fa64a51235cca5345fef54193f1f)
(b 117
(k 0x4641324fa7e572f826d07476ec8c445d68cbe41e4b53f8934ec9b444be3788f15)
(b 111
(b 81
(k 0x7fc54be5bace4767e46a8e570a18fd3250be4ed087adc611e5325088aadd4a87)
(k 0x11727ca522a8d2dced2228e93b7c8969f86e359da990b7509471355b8bf3b3d4794444d4c80ee3eff2dc7b34cf32354a87))
(b 81
(k 0x5ee2a8759d8d50d4733ced08ac7da27ba32f9075a6e8791bf4dd4fc1b868c4c992950e3cbd45cd6b6462a8c83fe264daecb72950e67a4b1d)
(k 0x21c49854bfc9ca1e89a6ca12950e9294e225fa7c97d17))))))
(b 100
(b 165
(k 0xe93752331c3f0ff7ba326395c6f344ed10393a1cb933c4394647ccf5451b9399325)
(b 155
(k 0x12727e928debd1fc6b4655f27c24b1340e4e82b1c8f2668ca3e8aa22b5)
(b 185
(b 81
(b 55
(k 0x1135bbd4c7324d31437ba27154144fdea7ba2e968c745d2d4964eff)
(b 45
(k 0x18e5724c8f11cb31d4a3374cf2e41e31331d2d3a810bfcf1072b751cda87)
(k 0x1a3133a421e0e89a6cf71232b9467498e2384c4726d2626115c7d43adc9398e5abc42d62a43a6668a0a639d231c651eca351c1b50e498f63ab464eff)))
(k 0x91ac45c9867497c3a8fa5393e3f8f232b1c1650e2f942788f2619d24693e538f6b50f98ba227a90e0cd118a8f674a3c2b91d3d4e92268da5a8bc9d0e32893be4f6a3))
(b 205
(k 0x8701ad3641c660ac748cf54ed1522a8bc9ce91d211e2fbcc8d4396a5c99f11)
(b 215
(k 0x83639d3191358a9d311414bd041c4d8e678be3d9ea519d3270be5198e1278cb1cb54553b444ae7497251cc749d113d4a333d0e3b)
(k 0x16a4795c2331d418fe37a6691a4e7b91ec71063aa8c931478c9d288a4e465514fcb941a1ccf))))))
(b 110
(b 76
(k 0xf740c3ae1e7ba8ca126c4554675a7b250eb5091a489264793e819030834398f0f41d364149b4f54731)
(b 132
(k 0x1f54650adcdb09ca0e3e67a4a9091e379e61ec871bc5b8c29f8de8323e1e9b)
(k 0x11b3d124f726d310f7638914791a5e9467493d4d93f171461bc7b4d922788912dca313d9c87679a424f64a8ba6cfd438b77481ed46b7184fd3c5ee89)))
(b 70
(b 155
(k 0x4dc9443a328345d3d384929fa8f0f63c8d64191e15d0f12d3ebd02364e890652364e998988cc1425aff7091a2649b9ea33278b8f283b1c4c626133a3c162e81a4a87a468a8eb2de22b5)
(b 165
(k 0x3a43a51e5e95c469367fa9e236929d3238f9378797287092a6d0e46a327b92250b3c8fa328d893bfd1f30c8d2f64ac7)
(b 185
(b 123
(k 0x9b8bb4c7fa2668a7a96a368cbd42d73145c731fca727c761a2f551d07050ff82a4a8d844b84d149451ea2871ee2727)
(b 111
(k 0x2229d9d24795c1ff174c94ef920c509620b78bd04eb17d13135324194e1528f07f2de8289a647687)
(k 0x19a6c932a47f284a70fe2f84cac45f2849b4392654ba4284cf5f86e24f1329ce926c0fd4e5bc74093134d94ef543a0c3a5f23a4bb10f5b94e89a7af53e50e4ed1d45ca75ac45dee92c462a8f)))
(b 205
(k 0x92c3d077aa1c7f3e45709fc3d2d46d1945d0e83ba47485ba1cf934cb988a3c8a9f2548873e47b5b94261ad413f81a6b1982a469385cc15272362ec7)
(b 215
(k 0x473d4bb2a41eb4f43a4667a0c6b05f67af49fad4536267fb1c31d2653906749624485721cc74f9ea126bd3d4c71ea3ca2e6898e874d87f1e46529c44e4e91b1c21e4663ad5323b)
(k 0x8ea468f20cf549ce90a3aa4f5419d21d923445154651e87106cf2f42454e3fd325084cc4d1a5c98ac7))))))
(b 94
(b 158
k0
(b 86
(k 0x4cc64db44d214b4ff2c409913cc56136e1e1ae2725)
(k 0x264265fe89a1ca711d44d1198a5a4fa06839d24551341e4a571061a29295ced24a6f4c97e74832a64510c42250632924910419d45798ac2759fe7943c3c263514a64e8ea3281a0e82a267b)))
(k 0x3ad0e793fc113277fa347f9224498a5d82b9e51a68a8c4491a58a9c0f69189a4a7b9d623427c6f268c74196a5190e5da15fe103aa97694bdc2eca31394e63bfc49e1e7f8f653bacf299))))))),
(b 81
(b 183
(b 125
(b 107
(k 0x1ae552446d10b4cb34db0432ba8e5c8f6c93ec85a4a87a6a7dbfcef)
(k 0x1b5723f11a5c9e27f95c7b1fe0928d898ba3dcfcbf1f60eb7d3ecae239eb231b612f1d9927791e267fc54454fb2b92f34d158fa16f9))
(b 174
(b 225
(k 0x1138893c94a2698aa315374bf1ec89abc75b3cf9)
(k 0x454cf08f973552be9e8791f43e2a263134a59e8393d2ff314cccd1fd291839cc4d059fdf4f90eb4a70267aa22e74f33eaa9889cbacc94cd2944d059fa0e8c9f347))
(k 0x473e51f1dc8fabccf02bc8cf2324af3d477455fe67887c8c8f8af152e47eb3caf75c9413cf62ba7e339f319)))
(b 159
(b 113
(k 0x3b52f08aa2e6297bac23eaf455191ebfce5414ef22abf95e768689d60e6493658c3753c8c996ed3453f2be624c868cbd9f13)
(b 131
(k 0xff0b43cdb3941ce2a97a3f13)
(b 203
(k 0xff1f43ccb4551141482a9c32616688768dc771ed9713)
(k 0x23eaf45423f254f62a658ef676341370f658de04548f6765c4d1a731131be2a3b8f611abf465da47d5eab24619319415077688fc662a68a172f))))
(b 177
(b 163
(k 0xaf29c96a2a7da163ed0b9f9a67595c989f685a5a8a9d68d0d185b3c1d668df66281a72969c31f)
(b 203
(k 0x26292bad3934ca7524cd35d37262ff464709a323092d36962634933e162f9a313)
(k 0x68bae3e87c8c496ce2bc5491b3ccb10f5791a769152b4af3b4ae3b913679cc469da3b95e67aac44d5751d4359e169b8494daeb32cd13fe2ab9)))
(b 165
(k 0x1475dc4cfb325baaf08fa7d0f9ba324cd2913792c4d4326319859a67d9d6ed09f75a6e83a33232324651e759a27f8eb44cd11315957287c65233fcbe44cd132c790db44d73193fe8f15)
(b 141
(k 0x2471343d1f26a96c54cf18d44e2a6e8bbcfdf2578ef0b)
(k 0x2fafceb33d0b19d3f21682a468fbe4968be378af150478a8ee339f2216ed4fc7719cf93781ebe51f48d19374f644d9e48cc934cfb3accf414f94fd154644fe2a8ca5e6ec2caf47))))))
(b 108
(b 75
(b 177
(k 0x13122a15967521a32c6f1750a4f9dab933ca109fbad0b35a1ea582bcfcf55a889a6cc935d968d)
(k 0x8d1ecb523c852e43b27e5c91a4fcad3d94267c74c195a2599e5f942378f25a8f613589cbd1b0429d5724fcf71d35bd448d0b1ad1a8ea3e878f24f9a25087acbd1d3d92f3b53743572fd))
(b 105
(k 0x3ca845522c9b174990f9a3a3a7a8ce649ec26d96238fe8d)
(b 111
(b 70
(k 0x454f94fced1bc76c3c67089a651d3f93e358e6768f247ca7454754795ccf11e85a1e4c4db7d9a66489ea373143c51cce76c95d68d1f68e9ea859233e6767b)
(k 0xf6648ae37932509f68503d914cd2950a7533c1bc67458d60ce231da2b8ce249ed4a8d))
(b 87
(k 0xf61eab94fd1d359b4cd0fd8a9f71901154e673f457172ed3699a7cc2ca504cc54571bcd31ecda52b449f09b898262f54dc4dda789ae9f898bfc9b10a2625d1d49936c4e2acb)
(k 0x97c9519afbb5154741fc8b8a8f65f1964548aa7e73a67254751b4f519359a29199ef522a6793ed9)))))
(b 72
(b 141
(k 0x3249f1dd150c98a8ee7ca1ea8c2ccf)
(b 159
(b 69
(k 0xb319c23d725f8e6ed344cb0b91ecdaaf0732e513458fecf)
(k 0x922cc2c993bcc9119679e433d264597259a468ab441fd157fb2c3447932e2a1730b76a3c648c94457d278ff65a6a3c9de44ceb43cff474cb414fd1eda277))
(b 165
(b 75
(k 0x1374351341c68c8c15da23d9726590d85d1c5c99735)
(b 63
(k 0x15c265727d992778f2a89a31510b174d127cda65abc7b092a2e2a90a668ea469a9f6cf)
(k 0x3b4cf0b98aa1aa7a669783ecdaed4566a472269b9ba99a5e8c8eb4666b5f23267a2b1d11565a325c8ce8583732c732acb9769a28f)))
(b 216
k0
(k 0x5ccfd3553c8b47ccb4ec6b1969d9a235c54f922a2c9327d8f2929962e4cb2bdac2661653a2a7d9a67791565875b44cb34c794944c61a2ea7e3c842abc6d4f846a7e232e5963fd1334ceb68d1cef11)))))
(b 63
(b 207
(b 131
(k 0x2b42493256936a89b70b3ec92a16778fe79086dad197aa3a464eb45523435fa0ab0b4555ad13648a898c2d2543d0d759223c9de529f6b5)
(b 203
(k 0x4f5c9ea8699c7747d1932c15e2a338eeb5092bc4ee8fa667c9968ca468a9eb1106649b6449868a4c751fcae3389b4145d264d3244793d4fb0ca3eb24f6ad)
(b 113
(k 0x214fd3d41b5fa47d0d7aa324dabc6723c98a3a7a9a21a2449166d1f48532dfb15)
(b 176
(k 0x7fa32af3950d37427d194ecae24b2d26519569ea579b32316a829b6899a27f842ad52d42cf598a3315)
(b 185
(k 0x5fc746e83456a88ded673f519374ae7ac8c67019aced1465ea6ea3a6cabc499a224d5a659ea6c9fa8c875bed034a51327a91a3278c96cf15)
(k 0x3e4d34dcfd3ec44cd33f57e5a992a59f7234145cd6a47a22b3a466ca86459fb1502bc8cdd41cf5415195695e3250b465fa7b))))))
(b 198
(b 179
(k 0xad7594a6b99a6c9fa7fc94214794c926b50ef899e23c9fecb036dedea5a95ad11315ca1e5a95b19)
(b 131
(k 0x1d626929ae6d9d6f52d4fb)
(k 0x6597311364f511f7a95a86a22222b9474571ecee6ccfd193f44dd118e80771d4dd0acb3ad43434e123f197aa9e6cabc47cee19911414b534ceb494fb2b9fa8c84655b1d3d4e13f4f723)))
(b 165
(k 0x4349ba1aa7a3eaf1197aa1acf21a899a2759ff150f53ad193c93e689f723)
(b 159
(k 0xcf4fcb91138fa7e33d3f8aa6691dac495059fa32a7a6e999ac9fa2a9899682a6e99a3291ab48aa4a8f8f2879973b)
(k 0x1e4f94fc6721e9fc54cf07b91a2a4559e34e3e87ad48f13f82a1a8f892a073b8a9f611367c549f9bb1f2acdb43e16d946521)))))
(b 113
(k 0xed4551e6d22c67844cda82b45ea769fa77)
(b 131
(k 0xba931ac6f1d4852647f27d190924c942b5)
(b 203
(k 0x264a724caf0938886e379dc8e91e474d33acfb2656a0797fad5b257)
(k 0x1d51f1d04b5ac5477364fd2bced37451caeb39ba57ade2d4fb3f511768479a31d19c4796a738ac7c444f576a3a59d1d4be2b0f))))))))⟩⟩,
⟨⟨(b 112
(b 151
(b 176
(k 0xa7068a9cf285194b324423293539d2891b4458dab10891e54641952214a3284c31dc6d26ca968962214a15a972146c320c972e5d331)
(b 180
(k 0x1072154552952514846523e80b0209f9654eb5404b990a8b550c328a0a76ac688a025c8a72d49928cb990cf421cd1539465c845a8cb9748749ec1ee3ea73cd6b31)
(k 0x82a4283cb42e69e829e65a9f2519d226a47a9c70a8d2d2a53b355112c4b9096a4d465497258ba60f31)))
(b 85
(b 196
(b 175
(k 0x4fd151d25e86951a44b945d0f0e94b9c2a92d4146797a8875e9471e5d20fa549256af3)
(k 0x23288b8d030f348c2c3cd7a88c541c31f48e0e818873d4a3246a3a7ee38c83d5e7198590f29c7921c914f4e18ab7cb53a44fd5241a168a8f2368d24850b445154890b2f521455e6f9))
(b 214
(k 0x11570c0cf34a50d4848093f514f32d515868ca41c5c79)
(k 0x2591aa4831b47f04ba470d248b63fc84e11e4fd07944a444861a9c8a737c6d4362e79a5b3d0da8a890be5153f9fa54a1a242f9404e91e4e143cfd91826a652329)))
(b 206
(b 196
(b 158
(k 0x1e47abb089466da81a5a8b9f46896a5394a85)
(k 0x3ea9c852e44c8f228cfa5994a22f555084554e631dca542a0c0cb0f2cc7d8c866e8f3f8590a68a444f4fa1450a709221414b47a81b851743cb53494ea9))
(b 214
(k 0x793cd2d4841e6972d47b4661a16abd2b4a71ecb982c5ce1)
(k 0x11954c5d0f4352d091c5d52f342c913f482a7273a3648c7f0a94397a569124cc162e48cf42a46b4297650834a14a12656a489d22330f3c9c329)))
(b 52
(b 196
(b 81
(k 0x4316a5283db84d12e53f56aea50c1428ca18595a4c9523e94adf10b56972f13a43e57a2f46912d0f1f27b3cc8aae70f19)
(k 0x23c872b4b90fa5293250937210a53e9324dbcc28cf2449a21c2991ed5a9110928d26749c25a8b53857a78972a9))
(k 0x20d2d244f3415071194da9654a4f171178687b24d5b8c9213cc9182c3c2c29b8b91925d0b2d61e106b1544f27497170ca40bd808f67488356e33218ba5a818f355))
(b 217
(b 41
(k 0xf651b7c28e1274b0c24de23d9467ca32832d43e50679936919234b9265195215654a5c9326e0a1e4e74b50f3a4d148af4fd)
(b 196
(k 0x9730c25d227b2a4b517a549465aa4c1ad225191e7996a54a9ca99c2788a14657a5a8f93cd15244a3539d283)
(k 0x137051aca324c792442d60a3c9e648cf4e10834d8f25a85ac1526479327094648ca44162e7085aa3317908f27992355)))
(b 157
(k 0x4a498a528a9e70b2a503)
(b 117
(k 0x21731132f92a4792450f1558ba1e156793cc992a6630d090a2a9fa1d1f5083ba84a94b92705)
(k 0x25f0b1ed014850f12d858938b97287c34499723dc15233e47a9c62626b45d55869067ca462d60b3321afd))))))))
(b 100
(b 196
(b 113
(b 175
(k 0x73cfc7551d1508b5a8d6569127392af346c1473ba2da28496a599e28caa4858d64996a4f8afc5c951d632c7)
(b 151
(k 0x8ccb51b3c4c344438dc263a3290a5a465d288c1d15)
(k 0x54a430745d1546cf30f34251568a364a9c28ca2254bc454a3641aea70a0e8ca163a893c5d1929c9b42cf16391f47515425e62248d1869e93a7d26c969d64305)))
(b 111
(b 101
(k 0x8aa2d1f1ec6b0838f9214690a3da5e0ce3c97c857993b05085838f28da2a46916e5)
(b 85
(k 0x3d19c832a4125e65491b0d1073d90e8ca2246b9515)
(k 0xb1c34f93cc43a667cb0c833941d61a12e4b56a2a548760f3869d4a94f90672c643b50d4f8ce11a3e8eb05908619f46d214d5254833a4ad798c341dca7b)))
(k 0x10b48cfc972343d91a3abcca3078c2d19469124a8eac72a4b10754f8c66194e8b88da7cd21cf2146c911d4e53da16b3)))
(b 190
(k 0x405171a47b1d4f32c48aa1a2167b29cf34548b96a8222c872149929c6d284979e6909ee2eb504ec6e0a86a4213b05739c228a70a43058b9fab9)
(b 180
(k 0xc329cb1054a2cfe8a8d63dad4df2e42353e5caaa339194cd8e8ac342a5661c6a92b5155c8234cf211458caa52f5a91929c330b91a8a244c8429cb549cbe19a342d51a349660aab330d0d5cd158f05)
(k 0x29d2f2448f9e697a32869230b4553522a86c8447e0a48a5e4e9434664254a2a5158137d233c5e72d))))
(b 94
(b 196
(b 151
(k 0x1a2a787accf309eb8e2e96a5279a3a888f557e1e8aa42b9)
(b 169
(b 96
(k 0x152ad2c44be0e90acc45632b9)
(b 74
(k 0x2c4b930cbf086b0cd258a424c92168ab42b56b32e328a8f276a3e868994b50d1e60e1e71934642bd)
(b 217
(k 0xa72c42f98eb90a7338f6499da3b58e4b8ee4657979952bd)
(k 0x5497e5cb84c331cb12cc242bd33952619e7190ad4897279962cb0639a55a5397e5496211556c64e15c8a3c5d072450f15f8cc548c97321246b5a1a9dbcd7a5f))))
(b 175
(b 117
(k 0x1cf213cc31e329e9a287a2a15b194f4d179a5a5f2a473a964c9d2969525890f689d43cd2e58a2a489528b)
(k 0x4f586b30639ed86839e630ce13a4f3459e20f6c7454f38cab4639d213f454cead31e324f952b9))
(k 0x4e4c73cc4666a619665cc1d292c50945424283ac49d6594e6398622a73c0cd141d66454072152947c9fa2a54a3f173cd0916354a4297a72a3abe7983ce434757e2a93c6429d32348f3075ebe50f))))
(b 108
(k 0x1e4bd25d052e49f274e50e5415726593e6f0e7909e68a9ca4e8f29c85e506bd87a8319)
(b 113
(k 0x930f14541105878a270a249d063d24d52560aef)
(k 0x2251711986a02ef22e779565693a7e91672afc79024c5e42289c2878436928120c5125ce129c791214195a538f305020e0349409222b5e6288d23c94e87c65debd))))
(k 0x10543ce74b4695041d66210f4b9a424e0a22a1e3488121d0186bbd52bd13e96a821c31b42c99236799888092e51af486ab49d04baf61a88ab293a7ddebb)))),
(b 181
(b 204
(b 176
(k 0x12d5b53559417b854d565599725498257b6cb6a5ab2aaebdace91ab7312dc235822cf475c9962452d344832dd661328b05d46a4531344b139453eca56d65c2b02752dd7b13)
(b 178
(k 0x17990b443bd7a5c9662896252852a8cb12e4b35951ac0c953123e15babcfc68c7cb73957a8095ee1)
(k 0x17b292e4555314f5235e98258966579b65cc84e52621d4e139d814e6aa9e891cc4db58d3d1b69ec053f1666dae6bb03)))
(b 196
(b 214
(k 0x15d27e9cababd494c12bcb306dc0d66b933c51d035ea5251dfa71a6af3)
(k 0x2e5fa93b0270a5b1329a146692471f49eba9c8479b6b35cc0d352ca819c694a5a21b4750d5d9ac3c5365a2db0f40e8e9eaba71894d1dfaf3))
(b 188
(b 214
(k 0x33cb329ccb1ce0ea7932d5f2cca121e0253841bfc5135cb329ce18f8a167af4113357f9de6b8a39cf1336d66b9)
(b 244
(k 0x11206ba99636752dfe4eabe77a7b3518943d0336e8e93a869e85eb6c1d562559464498e6095eff3349d9ad752d44c058af4eb3540d277f9356d9ca77a7a51cfd8999b6505cbbe274d)
(k 0x2f4336999a9726d9535d4e4af6043ad94c126b29395433354d2731315a44d66678ab4bcd74a53f36d393949fc4d7a07f7fd1cd554d5f49d2144cb336d7379)))
(k 0x113179909fe93972aace45e94b2d4a4f30bcaccb72b66a96a9a58c3d030f3535ae9ca6a90887e8ce11472f6b287bce5208d96a9b0f55626ef))))
(b 192
(b 117
(b 151
(k 0x45be48f014f48d4c4790f35394646b847c94ed1)
(b 178
(k 0x1792cd25344a54c452892ad99648a3487046c9532349a208d70a64d1bc8652349552922545415a66275)
(k 0x35c5cdf29e86321c756bc8c3bd2180a4a708f2101a0bcd2545dae68d5481879b2ca31ac7960569545591665294656b44877ca9686a1f3116698a1e68a42db)))
(b 113
(k 0x77a7b133950f4355915a89c04db226989b64e9aecb)
(b 112
(k 0x54b6483255170124c989e634b8487394d11e68090e689caa7)
(k 0x78a26a7434df24cd919698868996752ae2672b04db051c04ad32dae929256d9a20cb79ad268be50d43e6224898a1e694948d29452c04d933e26b3))))
(b 82
(b 117
(b 151
(k 0xb145caeab9be31c0440cf398a2e51b8423562709423c94e51c940be935294ed1)
(b 85
(k 0xe15090e65c8cb9075929524396e5c8bb1314adb)
(b 217
(k 0x1a2ff4f5214a412d1e5192e3fc8c485fedb0b19292a6894f131da1a292a34a13ccc67e9aa6698223ca31e646aac831fd965c92b31)
(k 0x2b32591aa2ff554929c3313cccd36c494a1528ba3192679818cfe98a95c25c90e5f25289a1e1ae7fc8d0d4a431c4c973c64a68879b2d2f21ce13466275))))
(b 113
(k 0x58bcc589aa41a2e8791a63c049512a4493a249021acea528589ac8323d1b2513a27475989ae8b9e6cb)
(k 0x8331ca72848d3cca91462341fea14188b469e6a3275964b95eb13846c92613154b84d12854eb7)))
(b 71
(b 113
(k 0x98bc5531ad271ca789fa939b70109dc4d294c4ff36d166f820d67133fe4e2629578a1a3fc2a28d9ba8298a4e9dc4dfb25)
(k 0x156df0c180a7e879e670854a2d6e6884c52a6959a9cb122625a5e6394e579b25b84d602c12ddbe226b308e89966589aa2fc051611368b04b345d294f4e13cde2ad))
(b 49
(b 117
(b 151
(k 0xf30314e3ccc44a96e5097259c5c499720f2df5391e51c94b12625396e58946d1)
(b 85
(k 0x33d3d0cd4b0a141952e1040aa4be7c9465b9425987f5cc042e52e7c946cb)
(b 217
(k 0x4c44361eb59fa5199e4ac95235549191a51b8411a634794653b445594e3f906cb)
(b 74
(k 0x7fc950132c92956418ff2321edb34411aab928d24954a6896313126126b3689564a97215659a5d9731)
(k 0x77c0517344db123419b63c91a66c9420d96469c2498f3310cf7fa1a6f91a78a2644cf148dc229ea5cc53d44d374fd2768891be4ff25c833c50d10646c4e025f)))))
(b 113
(k 0x45ca722cd51ad271e24a91e29d8e849aa13b2729cd6262ff44dfb251134ea126aa4e63c041c6874e9aacb)
(b 125
(k 0x1466943d25344493cd172ac20d231fd4643916b12a421eb1505176c946af)
(k 0x1ac8b3f4f10a12cd16638b3579b660962d908791982929c2689234f52544ca50c6468d279cc5663cc8715281c0472b456ea7))))
(b 125
(b 196
(b 59
(k 0x146aa91a492e4db2848b29caf)
(k 0x6915e4c8ea5c91a1f2a325caf289ac56d46172692351e4594e1fd5e530ad84d4322d463f94e598a75792e63111a1823626bd28eb65c9e228c6325c6b2e4ea0bab32c49929d16112b328d5e67))
(k 0x10f45d3d058c3dbf290cedb3c42c4ab2e64a68a2e57bfc235798783aac4a72bcb92ce4a8192313))
(b 117
(b 85
(k 0x572e4cf0b99e8ae950cc174632f9465992e50973010a132946e1)
(b 217
(k 0x17c8333c11ed18f8762fa4cb910f929a290a626b1215955592a529e88f28c6770841a3c5f28da263)
(k 0x36cdf384f10a568a0625c631fcb9a9cdb2e5be98898bfde25f21e89a72aca0677a621e3313bdc214c6b03fbfd13568d66d95c198f23386e5198e4a750936a8be4192e22ea76f91ee5)))
(b 101
(k 0x146e12e4c7304790db59a542b4ce4b8ae3f906638bed121e8ba7a7f8db928c12e4b398a526b)
(k 0x5ca0c688d12ce4a57ab43a92a578b74991ed9384559e244d3131cb32bcb7568226b3a1c94655c9b26b1132dd5a2cc95354a357a4a679261ac8317c4bc05728b)))))))))⟩,
⟨(b 113
(b 196
(b 181
(k 0x16f2cd599c9c2a0c4c162db9cc2cef0a3dd5796056f596263ac944ce16f3574107754d68e859e6aea9b0f)
(b 125
(k 0x9d8aa3ce948410e9d7e95e45ab666a4208eadac4894850713414f3)
(b 174
(k 0x90a0c99b1cf33351543422b477fa2297a1a999515d5b6fd)
(b 146
(k 0x72c1d11434a93cc53a4e116a961ac313)
(b 153
(k 0x41a2c45a3ee5334f31ed1d4250d)
(k 0x127bac4d054550d484f310f1d6a2a3a6683a5e106a9a2ca712f29c8bb3c9c51d65546cefd898639aca3a66fd8690f1ac838d6a990e43e668b28eaf913255c663bf5cb25))))))
(b 178
(b 188
(b 165
(k 0x2df3749d414bc65676a0a5e9bc041766e46a76b0a93514444e996769c627877974a94a8b12a4832750f47)
(b 125
(k 0xb0ac6427508cc551e90ac283)
(k 0x35ac56b51d15166831ca2546b2a47545d4d831caa731c9794e25897a0ce7359152a48733d17270c7b592a27ac7455aa9394158845cdcc745436e824ed3d06167152bc3bf1e7092ac70f68733e8f19)))
(k 0x20e52d851f1a5494e50f2249ca1eb0ac42c483234e765932969277092a858ea52d442a4952dc995661e529c34125e5d4e193a2a539358c9faef))
(b 142
(k 0xa53f616e741c4be0e0ed90a0ce508b24962a9455ff25)
(b 166
(k 0x831fc994d4cb414e5242a89cab0af2aacb42a4b1144cf458a52c4ea63854a2c7513999a92264b13a8a3cccfd4e5512c5529ed9c1c58e3a93a8a899c9d474b5535536816287459fb1d51d2f455cb25)
(k 0x50449dde85a5b054bd0d39525)))))
(b 121
(b 107
(b 196
(b 69
(k 0x43d554e488a1a7ea32838fd4351987a1290aa490a3287b3493a1a8c8d2c710f8ea969fa867ea0ee5232f3)
(k 0x153133951f21aa89229099a729ecf33a4244a9689e685a1a1cb2774a2c31c333cda2fd18e53952458f64b9c243de719069549e68c81dd62a933491899d2cb))
(b 188
(k 0x1b458a423893a44c4ca54353d35cdb07f48d473f5fe6d8bc9ac7522ccb41ce189aa45288fa9c21b79409ec6b899aec72466d8fd47e26a1a7ae5)
(b 176
(k 0xb3d050d0d758a825bc8cef344e5045b95a27ebfc1974744a02292cb464fd589de47c753f52731da313)
(k 0x3be431913f709a2aca82386a280a3e23a1e8ca0a91d70b46731341cff079c8d133954a18f1377863d4ca93cda265abb2d))))
(b 108
(k 0x37d44a3468fe47bf4972a4e549c226755191e3b9b6729664b9ac518de3592e8b0a8c4d1a7999a5484c646ff11e9095b13414cd3cceacb08f2b6262b5e64592e2ea77c4c93a468cc3d9a7f9ca7b)
(b 105
(b 74
(k 0x6b39c790ff45a3265829296263d98f251a50f3bc51a4e7e92a24f7d42cf642d0f33cf38c90544d9731)
(b 85
(k 0xbe7b3f4972a41ad5248a164a9d2cf05d1ad192f8961e71942d25979523cdd257)
(b 96
(k 0xa8c4d0246bf4cd1a49109151a9c7b)
(k 0x929eccb1313d934638ec4b11940a8ce9105539e6779226695218f257e8799e52514a98b1c972a6321dd1925c3b0f277a4a549ac25e0a48a326d952a719a48d1363a0a8c9ef0e5f))))
(b 110
(k 0xd73bc31dde52c4ce536c09238b1c95276266d9cb2502fa454e6395647843dfae3424f310d49b1cd64649512af34b99f31)
(k 0x2a3314650f40444cfd2fc94cb3cc1ad26939ca7e8f653812cae349d250a8c971dc8f25516b7)))))
(b 125
(b 107
(k 0x47879fed7484b324433562538a2328de70c4cdf)
(b 108
(k 0x91a4a82b5d214f4919fa48e729ea9254a42123a8bf42354641c54a998a0aff3343a8752b47b418e6439563782aea2fd484b0a2a7e93a45c944c55b5593a4595b3939d1b13)
(k 0x274146f348e628ca7a13b314944eb447589acccd2a4ff)))
(b 101
(b 112
(k 0x28d234648710685a3268a7e4395313112339fa79abd052624390f3cda2e5)
(b 110
(k 0x92bbcdb4bd053450b3950f0e77794a11a89929ca125a39ed0f47da31310b349b61068943c6913d44a44c7486264bcf382822a2168c3c7b1a53d485073cdcb31)
(k 0x23f3148cd14f50b485492440db314494b133bc44cab2fa46829221fa8c9225f989e6689cac1)))
(b 105
(b 85
(k 0xd65297ca32c43ac94e93cc2625d39d3d20cef89890ac5b6749e66bacc15d066fa1a7f9ae10679cbe320ae833cc69245c212f0d20dd2b7)
(b 181
(b 107
(k 0x2dc43c7b6ba028fb1cb1494e9)
(k 0xa4ac443d57313bd2501ad1a67a64a12047b3cd824b52544d3d0f335a2a678f73136d665f024aa546c4d828590b1830f15ccf3ce627f9de75125898496f313599fe77a1e9d))
(b 165
(k 0x1159898e57c2d010ff6084ca349d899ae57c94b7)
(b 77
(k 0x3858e7fcc463c8ccd484db06d9d6fb2f12f59c1491a266fa1e7f9c28090182c9c485b68796e638cf304c72bcb78683ac950b254af2dcc73862743)
(k 0xc73a49d44c1e70d989b6124db97885cb60a18eff21f052bc5993a57c4e4e15182c2d1543c85a5e79a2a92a1f0d131494ea4052559a1e6395e5bc4e866b)))))
(b 89
(k 0x3064a63aac24adce5274a918eaf22ce9)
(k 0x11331cb71bc5712c075394fd41626b33fc87adcf331d460b1294ef5993b1336d561a24a9bc892ccb125c9d579ec08d20cc71335d3159887b948337d6e48872ac4df244b3344ff44ca3579528b))))))),
(b 92
(b 76
(b 65
(k 0x2b577233e4b5424a307d2b946849fc8a992799eaa7167454f342576ef0f75563e799ea828f75d881a62f34947b64b1c22b59425037b93b31c7b42440d8ef351e62d3)
(b 105
(k 0x1f29f414f7324f3314455924fa4675d3c62923314f626cbb334eb2b99f271e6949f29e9ae669ee75bbc23f5582a82648134661195c9b0ec613244b8a9eac7)
(b 125
(k 0xa31155da3e3f8ccd32127b1b4c9)
(b 70
(k 0x31c7f15cbd2ac6f0cc34e3e869d67ea129f0432b88fbdc6f1349b19a327a97e759a68f)
(k 0x18e9f13cf709e4da1a0e97615d2729ceb1d9413acbb26c7b0759f64686a7c4ec11fcd303fa844d1c84e3093e215a64da94c9)))))
(b 81
(b 65
(k 0x2bc54c7424262f970a3263bc431a552b87f7c9ea7e88e27870c558eff0578a9f29b33ccd)
(b 125
(k 0x9fc241169e7f8ef5c81f572471987f1521293a22f9)
(b 105
(k 0x3dc9c17536668c27795c26dde899fe49c54f5226cf34c671e27f9ba7aa46c72668fa32749de8889fa6d19334453fc9f33e4ef9)
(k 0x31c7fad519384e907fb4582669d28cbf418f573da2a5f9721992649d9e4f))))
(b 111
(k 0x28d567b1b46f1fc3fa26ff0c70919c5d8ce6995647dd6a0992379fef93c4cf0a57f9d66492218cff1ac6f28d0a11f31b228cbfcf132cff15)
(b 101
(b 125
(k 0x1fea39f9147319cf9)
(b 165
(k 0xcd7bd0d4f3750906d346d64fc8cf505cd0d4151e2b19)
(k 0xe617709b4cd464d127ca513d36a86929a28f8c74fa128c8ec1118aa3d4347d27368e21b49127d8e3f8f65193c1c3156c92308936923153e4f53258e24af148d1347e128ca2263)))
(b 71
(k 0x27cfd3a4ad1ec2b5ee869a2749c2570368ed1e1e7191ad5a319a3151134fe1b0932c1ecd970a1a65a22849d2f908a9f55a7ea4622aad3f5097ba0ac70ad8a8d693a32cf)
(b 66
(k 0xc6a309398e7ca26d97b95a74a4ccb1967b23c47c7d198e6449963390a1ef092827bbe4a53fd134997226cff44c852944655a5ed54f6e1)
(k 0x8fbd5054451949c3e8f68fc8c545ee35a1e799c25689da3d0f65c54869fa8ca4e7a95acf)))))))
(b 98
(b 123
(k 0x1233fd0d1b47f90543d253c9ae9f0eb848a5334ff8a8eb3fca591ad422b315063e868f6e108acfdd678a1ad113b84a2a4152747d093e68e78a1a22e7b43d1f1fc2acc63da1646f7)
(b 79
(k 0x107279fa368fbe4112d73dceb3c90a13f5a9d2413f5fe1f6b53f4e966c8c4c479b599a9f9e309063568ff4fd5f4ed6a339a265ace849fb15)
(b 134
(k 0x7910a206794d8db312450f11ba8a1e8aa4694a8296922eb262878f211f55ad50af7)
(b 101
(k 0x2d49314a3c99a6d9228328c9b0912394689)
(k 0x7b214771b4689c29127c0866f3b946678662b46f33cd7194f615a5733c774993e176772b4a315a2b9467b33cf23348926c7093ea50ad4da44cf1b44f8f6249e50727)))))
(b 94
(b 77
(b 62
(k 0x212c11e444d5a1d36386a0a6f07ca7d2593c1c4c62674a1e68a0af50d35e9fa1f2ad939eb19)
(k 0x1e43454a3ba5ae136c49cd67499a9e8c669848ab44f18dc2511137a93e39d3d4b61a22ee991a0a40e32b3))
(b 110
(k 0x831ac6f3cd3d12337ba42e4de9f33c29506d12628799e75a0a79)
(k 0x45d2144cbad143cf3384e927c1e4fa878d1465e652a9c779d292a322793e2e9093e5151279fa2a30a229ba325726230c3c7cbcc49d7acf68a4c0de8924c833689e529d2b9)))
(b 88
(b 110
(k 0x1d2a543cd73bc3ddde7499f0d02e9bdee41996ab09ebed317b8a2879de6b9d2c322a7daaa98a7a5593e2a82ed951b4b5d679)
(b 101
(k 0x87a24d13ec1c31f10a94d332468a2e799927da1ea91ec4166287a2e7d83cbedeec5)
(k 0x772acb50c93ca7c868ad30c77434ef5499e23ec3314e94354a4f85ab1d114fccf4652755a4ccb1193e5094347096aab3c576384c9628fa1f63d35ce1424d33154a7b)))
(b 84
(b 101
(k 0x11905d7b996799b49f1e4c5192789ee7f84fc7d9a16b91b1cfd3e44fdef093d51936aa4494db7ba2675acc3ccda7ca129f8f65c9094958aa5)
(k 0x8e6d28c10cc51e4633b8fea532cab2fc9f0849e4b14f846d0b4f1fd13414c52cc1e4e1428ca6896727529ec24ec320d1933d525983ba0d27384c50f44f33d4a7493e93))
(b 82
(k 0x1e493314cf1dc6f324cb0b48f2e4a307f8f66f20ccb2e53eb1144027478ee6f308c628992a91fa478344ca4d499c2699923e4a31dd0d414f53f5093d972a5)
(b 89
(k 0x3dc1c3411f4f734cc92c85a9dc4556a779ae709b48333cc21ef253bcc938aa46530445626454c393992639a653864a2af745d1b4648ab452d3a4caa5)
(k 0x294792cc6b8eb4544b1bd0d27cf2899b610936a9d6207da9cda699644112451548c208a95cfa32a1262a9c3e8ca7b1854a8f))))))))⟩⟩⟩,
⟨⟨⟨(b 214
(b 112
(b 101
(k 0x34c4cff45d450a14192242abcf3314449c24896a134d2508fa4381f63ef73ca2c2024b81a3ee5)
(b 141
(k 0x24e1ab552caf1e43fe7e8995ee11de8b9ae8995e6f9ff01)
(k 0x1218c95e409428349c1ae860b6791f44192cb38c835a0d5ead07d568d25095e3189643a2c1e5264a95a459e65982ad6a81264a10f71c9ca79318409e46912461344f337d0ebd)))
(b 117
(b 100
(k 0x3e98c911948506b6b8ca5a9e66884b17d9e70a047925447c8b428c73ca4c404577399e0ae98a65fe7986dc65254060675)
(k 0x116a921cab1f4951d497304a1264548fe0fa49254a145956778ff4c9840ff3aaa4926892a349824ca142862e989a277a8a349e63aa443dd3d484d74b566262f71d5015452d50a5279))
(b 110
(k 0x1bf31404e744c22e2e89a4a679e64a83cddf2d3944936ce73cb5c4590e8c96a928f249a94d10ce569063c93d2a4e73463e24b1f49ce78099e629e6f7)
(b 111
(k 0x10a8b36cff0a14047279091898f2508c298855aa4794f5ee184992849d7fb2ca50757f8f222f2948821a1d4ad9)
(k 0x6ca950d244528f71197b9c2a51f4a12249d2555a539226db147932c2650a488f2498f70d1899732ac89244cb345517b9d4a15694ec1)))))
(b 204
(b 112
(b 181
(k 0x6b0964083aad56c4092643af46fb95130573c966349128b314af1ca9f95f2be02459121164b8798aa7)
(k 0x7ba7a94a9cd944c1ae63434913dd7a4f5316c9faa1a263306350d2337d135389537db2869faaf16b204635397ae5122709ca5a8e1174952cc698991f404c54b67a49c8554c53cfd3750d3d435ee8b))
(b 160
(b 181
(k 0xa52c4e73145991a42b0a2857a7398aab055b155a59913514cf47d7b4f0aec06430d)
(k 0x27a79204c12c4a12a49929422dfaad9f2a9af4156cb59962528f28684cc8c8d15645c04cf5455b5edac5495608b539972754e9e86cfd431826f92637c8b4353d5e95e5398a85))
(b 142
(k 0x1163c93252ad4c12ac448d2528ea499be879a20ea8b4651b1018da1ea73cacc0f2a11a4915a825cc2690ea879e4ab59b2c254b322cd207586a7ab33052f244f20638ca347515c953454abd)
(b 178
(k 0x9126461204892d4952bc8b2cc264c756966204199168d232a7a1a459d57aa5046ac4af2a5964994e4498e5281d48b2ba950d184cb2557a85)
(k 0x86af48b394df30a8da1b1925a6fb0248a868ccf44c57a2d4a12bcc5489be7298258ca41e64608ca363679de56d2333d59a52639192448c93270cc5294bc25e63548f32305f45b957ad7)))))
(b 84
(b 181
(k 0x4d55a5ba8b0f4843fee3390b37b9b67fc9420d665598e0f2b31feb735c8531c9153844d632736cfd6585bca4ff49448c4cd7129559fe4596ea6bdd5b8f)
(b 82
(k 0x22c1c28b539264aadca92acb13047b81d516f72ad629794e9e9b6cb)
(b 203
(k 0xad528f25bb64f70e15b9be4c5fe2ce266b893acdee6da2c3dcf207da3a2d6e6b9b6a70758988b4f41e562ab7b95e1c67ba42b36d922cb)
(k 0x364b729c50db26d9be44cd736d17010b76c94e3cb84d11b6cb0b34584aadcdb21cb16c9ee2cc262f781add2f5386dacc59c4caf4a52f4f59643))))
(b 74
(b 166
(k 0x295ee63ab424aa1659168cad43dd5a1193fc957d4c424a148b65ac40f26dc953150840e7e429b668c954abd)
(b 178
(b 224
(k 0x86a9435c99659b640493c94b54bd033dd4a48cfc6d85ab644696abd529df2d0995e8d27782fb2d626795e85)
(k 0x15105eaad25529966b8c0a94ef4951686cfc2c5965a916304a55e8a2851515289890ac113152922bd2c4d72ce5e494fd4c5358684c582993bcb3262306a267a946bac5578f))
(b 160
(k 0x14f0ef37d455950aaec9411685a2abac2a9b31196559de7e8b13be33294850d)
(k 0x4b58530a6b97d42a1ab4cc53543d21244464f3989c265ab2bead29c90a73aa258a4a779af29262be9254657d1533c956beaf61eb4a42db))))
(b 181
k0
(b 64
(b 82
(k 0x2a48b5a896cb24cb716c22d264694243996609a24caf483)
(b 203
(b 85
(k 0x1253fc58a2ef74e4ef2dc92c4cdb1425999641cc4564f7529de5b9228b859c94b53dccb21e6369)
(k 0x2b686b49ad530a296d6998a463c9226da26d91520b6a91e56956cdf988fe495b648852c962643af453cab7b8a97f9b61529789922cb))
(k 0x4e4f744c89c9543046c4c2d3fec68f98a679ef312427f8ef89a8a7296e1666da2c672acb73fe6369)))
(k 0x35c36d6255a34ff1f495264266627f9ca4c5ee89adc2bd5a499b67b898a34f75e9ca16a8d2ccf73144b21d16a505ea354a9108d204d1264b5529568b9de5798a1decb5894e15ed9116a73456e85))))))),
(b 97
(b 181
(b 199
(b 176
(k 0x588f20baaf48ce398a4a77a141c73134aa4446623cc6c469061bced2bcd66a90e5c8571bc7518c834b82fb8c8704e97354f299)
(k 0x8d6bd04b1264ef0b2cd5fe819fa89ac3250d64392e6e9fa0baa451b133cd0347dc64964731))
(b 189
(b 76
(k 0x80c95312030314db0a828da529892611ba0d85294c50f0f)
(k 0xaf3b416323baa02639da74a0ce538c4c4e2af9823d9d29726277a4a60a0209946c33614c61e74a744c49987a368b9fe0d69938c891264a8d))
(k 0xa0c3c595273140d174f4ed11d9188f9fe8724cb51aced6388724ced71c1525)))
(b 82
(b 169
(k 0x79ca51d5453d4d4739592d49398c6c264b9a2a3646c5c77a4e8da2ebeaa2baada7f858de66a0f31b1d551516522134b32e630f)
(b 189
(k 0x40d1b45d0f069819514c55f53d2f4dd23879dae54941fb4792a222362e3ca0624a7523523079bccc61eff)
(k 0x7943cd708fa65fe3491a80a1a77a12949e64450935d038d86925235a628d9b30d133bc962989fae55844c951494eaba91a2fb5198bfe1f37)))
(b 214
(k 0x419a42488a3a89ec0d0b39cd238a743bc8a3aa4421c492748a2a8da494493aa8a79a249b089a8a7a389e41d6163c9de89a2e488ef3fc792a93699)
(b 71
(b 199
(k 0x5ad4d6338c13b47c262656a46cb3a40d2999191a9a8549a4792c417cea994be1ebd11392a4648e1e77a0a86a12d917987aa2889ce77a26a0a069188d274a926c99584869e64afd)
(k 0x4ca27252a3295151b24b2f4f50d0757fa1a79a1271cc5412466c8ed848d6246d97196305))
(b 60
(b 236
(k 0x264e558c3ce73bd4145d3d10f8f9338ba57050a0b5d128793a4c92313)
(k 0x3b6972777a6a7fa169ba366bc4c58a9a94a6a8d80cc1513a8c3ca2a7a8591aa896b17046e9cd742e265e5fe878f29ea528684493a4c91a4943c4f61a795866f25))
(k 0x1c73794c3c2653185a22ff45d094f42664ab3a62a08afb964e95835d124c9744e932751a66f13034b5d362132b40d2945d1220d321354c61f274acf305))))))
(b 105
(b 92
(b 76
(k 0x8ca16798be2d89277a0b31444ff27e7a88a9a425c3a914145b8cc3c9fa6e8d8b687a02a0a1693aab25)
(b 88
(k 0x9765a173f10f20d2e5791e4599e3d9de46c64f5)
(b 91
(k 0x232611950b32c6591343d1948cba74906448c2371543aa4e7a8ca7482e996165b)
(k 0x20c5b1ace9464898899251a798ca85a1e8295e9b05f8c832c2c5d38cf53e4552da0274a461cf192630b235013bc48dfe899de46c94928b))))
(b 88
(k 0x11685cfc134f2418be77a2f193a41ae4e5a9de7a9eccb1de8ba1687a367aabc0931b989ce77873cf4498ba3475)
(b 86
(k 0x28b1744c5d1bcf543c45e32549fe879a51b2244c6362f8fe008427aa0a7f9e40f319989de27e614662e11991cdc790fd899123cc564a49)
(b 94
(k 0xe78ca0692a1e3cd74f322692898c2d0345d29379ea1bc49cf7192f8989b44944d253bd16464b11bc7f124ef4955e5d)
(k 0x349166d067924b709297492793a5264b8a90723c90b3a4ba89a4c7b4581e506933a4ea892bcb1)))))
(b 103
(b 117
(k 0x40a3c971ed0b2441d52e45923011231864a8ba341c8ea4588cbbd2522cb287)
(b 141
(k 0x4161e8bc0422e9326a6eb50c133d4b89a466fa1b2507b24d17449370b)
(k 0x3da5ce320c928bb0b0fd92c04929064b926779ac54a2a21a24a34a9214b24d91e42d278ba0a11989a344952789a0a94a048f215de9888c9fa868b6459744c61a85a4e6b41512b9)))
(b 96
(k 0x42cf63592ed937c9b245191ccbf078c755f3f90e3d8da4d8e64b89747922cb1e4e922c438f67783ca1c7b459aa8491b4947944d0b4e4e740d0f3bd26424211a4849e48f3a596b5)
(b 102
(b 188
(k 0x8b5e89707f1b57a8b3a4b2d708b44cc423cfe1970f4b96a226cf2046f234972d5166107f5c95e1fd264653752caf48c48d7a5a91f153a51649)
(b 180
(k 0x10d4057a8720c8b0d6459271923c49a2ab537c454c64bb2ce9)
(k 0x23234ae280a525aaa30f22412f0f2e91a248b944a064896a10ecf23483126e932c5cad4ff34cc423291cf50f4c6060bb5122a84a4e349075d0bb459484bb2d0949cbd46626ef)))
(b 107
(b 92
(k 0x3290ed92e41ff0b6c8ca8c9ac458d65b8e6428fe4890e8ca0c1070f40497474c6cb)
(k 0x8392a2e3596492a046cac53132c7124421cf334835ae56277a4a65843ec24f4cb98a52899a4511252507b5cac4ba9b))
(k 0x23c831741648567ae4419160ba6b9b48ca0c851ecf322c1d9166f5ca6c79086a330f35a16408f24fcf621b4522d0e7482ec95353d5611ec8f49c3dba50b5ca5cb5)))))))⟩,
⟨(b 75
(b 86
(k 0x21eeb3fd1729437a2e429fec9054bf59250946cb3ec9b0a59ea6263a7297a2631ca32f65a1e420b519ea26a5244eb35c2792251b267f0b23a9189b759a6504c986ba42154a28ea92947b9f942f7)
(b 89
(k 0x13f5ec35334bd3733c830b541bd42e4d19fc44d90b5509a23ca6a4d93f1d11d549363c94a5c81badca926e7e4f8df09)
(k 0x27cb90a92c4a547886aa49f488e94d9bca3042cdab734c8552976598e2419564f8e92acc53c522344bd20c94ba5367b087ad4794281e4c6451eccf488319e4c51055b9ee6b93e749eccb33d06a1)))
(b 99
(b 77
(k 0x106b12ec154d63ca647b9f6779a2b31d235c853fc9b1e63acb0f22dc611e5324f80dcd6991c461144794d98c1e51e4293632a3e7e9060aa6b699f6a5)
(b 65
(k 0xc93ea7e793146b1c50f26c1c54210838a861e3598a9133c154b74c8229e5425984656e996299e830994d9ae489d6588611c4672c4912ad92464230d47d2f4639acf28d)
(k 0x41c3cdd2cca10794792203cb347c67305063998aa733c1e54e2584716c649ac7922a676594a8d)))
(b 87
(b 155
(k 0x3ca4c592e4fb3bcb1314a50639e4b14d81e44f0b3ecd3529de7b10b98a5a6ba72759f6699de14b174c4ef89a344c5fe3a48d3847fa630b34cda6d8e147c3693630a345d1150f2e62699)
(b 123
(k 0x9699085d5cfb8ea867ea329184193443424713f62a75a9c3c84e528da1ee4b1b4438f84cc4c5b2949f86a4c16522465366882734d327b1524c93652a126f)
(b 171
(b 35
(k 0xc31e47b06f978f66ebf4b91595252936a2e7ba167dc3429c6e3d9724f8f26e8971f09919d72399d2279ba234960d73f3d4f743)
(k 0x23ea744c8d2e4991bc1b4de5cc34fd05ba4e862591a3d8de0a76dc2cf7455fa21675a9c7b2363e778dc3794e6e8f67a9f627a2a1d6a78f97247))
(b 179
(k 0xa52ad1305ba4ca7859a28c8767e996379b412d265c94ef703b8b8de5c8538de3c8ed62196b93f46f4197a4709e5f996259662e97204e6d2aca54682949f1147cfd32d4e37)
(k 0x2270d0bd278f268a4c3b09e6ea9ccb07b5391a7493213f0d32ce9264a7379bb23)))))
(b 81
(b 67
(b 92
(k 0x42e12b5454c734c27f0985a0a3d97e9b8fd8a99ef716ac9)
(k 0x36aa43b5c2639eea50c95490a368c2192b51acf73f54a75a3444d4a8287b0f6e11bce9234cb36a6c639e2759d27096a1b83cadc31ad44f11f3c96ac7828371cce9374cf4e418cf252b1cfb7b996a1))
(b 51
(b 123
(k 0x3b8a8a8c74f748c1323d9368f1927d5c2ac9b2949927c7c7910b8aa3e8cbb49f)
(k 0xe68d3a4de8f94e6287e6e99e3dc8ca38c67e996132cb18e3a5ec542adfa7b8d67093e748f30909f26d1a0e6fd424dd0a51eba4de5c942ed))
(b 123
(b 55
(k 0xb59363f2654307ba84918ea0a8ca8e84a2a649364c852aac9ba1a9c5991a5094a31532849bc1da79509326291a7f93e1de3c9b5367b1424896e5591a7d99263)
(k 0x2dca15a98c18d265383c8b2b5509661e455305324f9363f294425564d94a7b9320aa99284c66f))
(b 131
(k 0x91284993dca51e49f)
(b 155
(k 0x2e23e7b236121faad471ea5582e1325098c6e39ad4e92e484862ad4e943c9e3187e0da8d264a10b84f9330f1e27584d8d443899fe8d3146e6f)
(k 0x6b1bc359c28fa86749ee05bc14eb31cfca51bd6b0927ccb))))))
(b 69
(b 86
(k 0x5e8f65abb412f5d9bd3e9f9365497e33c24cf03da32b593e2e0635aa9e125e8dec7)
(k 0xa5068b1d09294793da6d1533c0a2c7539967699e1ea712f4558df093a4f6910f2378a71b44b0fc271f50d19cbf79884a9ced6297267863bb4f53a409d6a379770933cf699))
(b 111
(b 89
(k 0x4f84a648d284a901bb250b1bceb306126798e7d21a76a2a678cf5e8234a1264c6371113693e1259)
(k 0x509650a6312ccb2943f2ac4f24479031a1509539cccf0fa489565299e3c8294866527ce92c473469bc1e5421ee75a0a5927d1a55823ca44d488ca1d24f1943f1d28499ccf0e97a91d327b))
(b 123
(k 0x3daf46f3dcd113c3791aa92163d8633f5193789e7d27c10d11a4dee279564f8f61223b4649b13cde71)
(k 0x1093e94e3d9764724c2a4911f44333c3b3780dc2e6f07950952674989b24c6f2644f2acf6bd)))))))),
(b 101
(b 85
(b 179
(k 0xa39466517d3f19d3b0834291a549e662bbc489ca8c9e2899d6494e5464f14ed2313b33c4d1b1b1e6518674692a9f9562f8d263)
(k 0x17c47d3b3f8677aa8e870bc5489a4a8be41c8c931418f9ea72a8e41afe25ef5918912a4838e889a44a919e7ea3))
(b 151
(b 135
(k 0x4748740c4be2e819fef944428cc69e9ff15)
(b 65
(k 0x1962e518f242863a151519d06991113fd0614b058b8f28d04319ca51ce5e9ead688863c7d23455113e4f295)
(k 0x18f1948d15096cfd1955e0a91a2a4f3e5110f98da069fa0213f27b1e2e919ea8a91588d0c48d9928e0e8b863c5ca33e60a88a2b1f)))
(b 96
(k 0x2145f424a323646a5a21c734298a2864f09527a3eeb28ccf1502797c7b4a92d3bdaa7d99608dcc612571acda9107895e122f90e7f8cea9)
(b 63
(b 102
(k 0x5ccc6789fc9519c2134978a4291)
(b 90
(k 0x13984a44f948c9fa02999e296a327cb1c19c9a319064b5034941a6e69ec6cf315)
(k 0xca79798ce41a641e64f354da9132cb1091dac9e9c882a9491196671e642212f13e50548d197984f4fd234658e415193fcf11e43fcabb5a5acb0e63f8863c98e2a8d)))
(b 90
k0
(b 206
(k 0x10262a64910834c9223e4f32446731cca3cd6223eb72ca14269aa65962408c60652783aa54198e244852ca342c81665e91214a27f96ea9)
(k 0x2a46d20419d3203731a650654946779628506b98a823383ccdb3182a2a5190177a441f2f13585498c83219463c82c9064f13442a8cce8d)))))))
(b 125
(b 102
(b 85
(k 0x44c4f3d43a4eb1f3cd01244a302728dfe789b6245234dc2f0c648a47153d4144ee308d68ea8e268d)
(k 0xc64baaca31f47321483244219563a93a25d1f7fa1cf1077a69e61dc832790e4b810d06289cc7725c8513c61918d6226673c4ab48817caa854bc4925c630c6ab3fd468d))
(b 96
(k 0x73234214ab298ba978d64b9322ac73214f11e4f67528c2990e1e253469f615d2f3d91691)
(b 99
(k 0x634867e42a5e95a34951a4808aa04921c04fa2f87d8aa6446bcc0923158916428f6408f211a338767f214349e412c630ecfe329033ccbd3243a0c4293234833469564391691)
(k 0xae218b23a88b8a9ea1ec910ee848d6754c8330c62189936e2a752452aab))))
(b 141
(b 85
(k 0xa5c8d0d13f518ea4cc849321d3911f71a4651a4409f3f21e1a71a3a80a96a90be5895211391a94a94392621a6324d4715)
(b 77
(k 0xb1254f938c971dc0fe8d528492647d2c4b718d46162a53ac853914755c9e3a51755cee2763e0be9f2761a9121a45d0d4c96e4352ab5a3ec7)
(k 0x10eab31d1524437a3e9d10ea3081919465498e468c71624a8be54c8ca331a7c1e52a0ef868ee5ba8c9f1b49d4891f27d8e2547747d0d0ec1dcc23992aa32455293)))
(b 97
(b 77
(b 123
(k 0x54e2e9951c5910d3aa548320519)
(k 0x4c9f2d53a4b110599a462b9da71a7635cbc91a427c9c60eef915ea63e4d674a44a30a38e956718777c9da1467725ca3bb4e32565e83153519aa153a5c35f29d916749c6f3))
(b 85
(k 0x96e347d0d475011dc758be41922ed)
(b 181
(k 0x7518d2f31c5f20c3cd467198e769626a9066b0f33e92e4e9064887498c31a8ce331c83354ed468f21623513ca3245024b)
(k 0x48c244f122ed09ec71dc9715231a8c18e8d3198a2349717cc749831d228d1e4810a31a92f2f2acaf43))))
(b 89
(b 157
(k 0x1e486a2e6aa44992548b0e372a1212d4697d229d1f23b9064a86aabf4b84a2a76884a44d53b51f109a59da4f9991618a773cc8b47e1aa9)
(k 0x3bcbd5350d0d05ba05465490e9fc64ed0a93b899c7454c354676a2d09))
(k 0x11a430993a9e63387ab947543875394f6a52444fcce5d8fe8c8869d1ea9192e21af548d192450ea913f8ca02869e63fce545cf32450e11f80b950d464f6a3))))))⟩⟩,
⟨⟨(b 92
(b 166
(b 187
(k 0x7f27c875353d17664c64bf3f49ca1ee91d65f5553ac9aa5a6e10e6d5fc9445662a8a1ed1)
(b 179
(k 0x4f53b51d3943d1940c1b4a1114c53f6aa14726cfcc5649b72506d8f94252972878b1c958a428c5294c9215c331)
(k 0x464e952d5f3f53b11f82896c7d0f8cbd4a5a328fbe412d64d3e7e4fa0a5c99e87c34495194b50fa791f4fcfe88a7337)))
(b 76
(k 0x4650b3bd0f282859a60dac7135553150742c61142d398a4aa5216d72144c616608c277b34146a0bcc7b3198a1f27d3155a7e996c907f5d8fa168da509a6eb)
(b 136
(k 0x32c27b15819eb1927ce14b4eb3a5071921d6673250d31cda2c99a309532508fcf5254c52952a726691525b1f4e43299a86cfd0f33cdb0b)
(b 130
(k 0x10b4944fd094198e67a172114a651255dbbc495d68c8c23d537466170f)
(b 154
(k 0x53c6d3942d5149492bbcb9434cf13155867a7a0a91a1b0f)
(b 142
(k 0x628cb3141d1b0c59ec8482a170f)
(b 124
(k 0x78bcd2541d0d21a14c84cb03e62f6d96a4690a1a0f336ad4cb10d79cf66265098c2d297ca428ba129284f62f3f3ccb94961ae1)
(k 0x62c2d213bd0f16932a52a8ac2aaa8273a06928f11944d21a859e226956699b46121662a5))))))))
(b 98
(b 76
(b 123
(k 0x2950d4151942404b413f4c6569ec78a2ac52467fa1a8aa527ba330f1fe82a164146134c89529f6415554c4913348535e831f)
(k 0x11543c4287212573144ddfe8ca0a3ae1278856a94cb18cfd8a9033dcff464fb3ae467f2144c62a9492206a857b9e28694ad3))
(b 100
(k 0xb521c425e27f9fc8908521c9a3e8ca3093e689124247fc7d194ce167ab1c2156a7b9e2d3)
(b 88
(k 0xa987bdc3de46c353cdb35c4c48963c34d11a2709aef1)
(k 0x1894e8719c9f1dc4934c24a145114e669fe2487fb1cd33850a6d96465242878fe36a6221dae6d9fe16acd32d0a612626b8f67f9d66d887b5cc208aeb1ecdb212cd2498a67863a0ccb3850a89))))
(b 100
(b 134
(k 0x11782a2a88a173d3c50d1213eb847916a4191e498a2308f22692254874b0cb51e50a59cc44f50e36a1694892488b22690a288f259952f7)
(b 101
(k 0x85b147b24c8724442d8a65324f5041b863e4782266221799721c3054558a6d172282213d63e2b9fa1ecfd2e4f50f78ac7e167d)
(b 123
(k 0x18c42cff68a1a8ca4c4f27cb51e48390746ca92163ea89727a9661f479134552cca9215e687)
(k 0x429127b2cc47e0e5c9c23d99e59a1c074ae4ee8923cad3784c6368cbd4488ca0887a41c2d233d90d4550b1ae3cacc85144c943d3c931fe0caff3c4cf42526668f25980ecda42ad4b31450e7f))))
(b 88
(b 122
(k 0x792ad234f494a16f11237db6c8ba1e85a121572145df6f7)
(b 110
(k 0x47d1743d0d35d313bccf0c6378f6ab26287a5a6b9ee79)
(k 0x1f7212631b38507262429f70f0798fa1e8d99e788ab43ccf498839e496a770d3d448d6aab3c4f6bb11f619e2868668a90d8799e35c47d6a87c34cf4391f154f143d4ea9)))
(b 84
(k 0x1d23d9066c9266791ebb28c0f31551accc52e46f0a36b9065c8f509ccf3a4c7499660ef3931cdea90793188a0d75ca1e5d1e4ff314da154ff18e7aa12649b4db3355242515464f936d66a7)
(b 102
(k 0x64a4cdb3dcd73fc3156a68966610fb2c87fbecb11851e3f9921ef0f3fcd73243156a7b9de68a3661499b43082898c494994685)
(k 0xd727ceb05d53976108c63d98a569565193d3ac48dd68aa1a7c892988a77b98a8f0f347d0e6ba7d66790b221aef060976467c9e53e7f85a2881d8f6795183d9e437a226c96a849069f23cb92ad6285))))))),
(b 125
(b 178
(b 77
(k 0x26d3112f50cd7054943b66292aa30b276f513ba592f4f6c6b7a7e26cab53d2f30cd7a89a226e4b27)
(b 86
(k 0x1b4ea449ea379368f29c9f015ca275428e6279ea9fa0ca319a449b6b08434292214643649366b021b252743cd3428ab7a8289ac4449298a5e4320e7e77)
(b 113
(k 0xd68955a143aa624d9153d4da6ba168f3249f0a236a86979e283112648495de751243903b82825aad6193a24c934d0a77)
(k 0x55649d48f0b0bbd313452f3a8f1648924da1449ec20ee851accd1b49923e4a0de911b42acd63b8b68520ccd9883591e753249b10c428ea832bcfc53cab1bd2f429766982ea25072cd36669330f))))
(b 142
(k 0x10308982a4f0f324879924a61683cc44d531a8a363e52f8f9234be1efb)
(k 0x24b0b3ed234148543cf541c9f9e242ca47da0697841cc48d7ca7e2e4ef40d074f5e2c906b3c53f98a1e919f2cd064bc636939ea3aa7e4d84c67f3985a0ed7)))
(b 75
(b 203
(k 0x43c6f1ed1d0ec44e5ee147d290db7da7287a269485965f4398c2c29f0d989d69cac26db44114f558d0b89a6e66a4e8fa5325)
(b 113
(k 0x13141449dc2c927c938da5d992859054dd2742cd310ac9708892153e10b0542cd368c4c9ea163ed134bd1b68a1eeb)
(b 77
(k 0x1294bd4b4949f38454616a5a4a70c9cd13f45aa168e9a29290b979ea6b)
(b 131
(k 0x1370b35c90a3694a1e7d9deeb434979a2db27c24e163a8d65a91a4293f13)
(k 0x216af2fd254e44512c5f8ea22875d9d5e1b72f37c3c44e3a979b68295692826ce7131d4f91bcab2852fa88eb2ad0d41cf94be3e570ae5a9265f8979acb54449320cde8d)))))
(b 185
(k 0xb542ccd1495aa7285a1e4cbacc9434d738442d5187ca416a6d7da169c9af3d083a95a2668ba3c9d61d6259263d9b4a503fcbdb63b5acc525)
(b 175
(k 0x42cfb41c5cac7254fd234a50f02e5a2a5989ce87b4c2373575a6294a4aef0709b5de68ab22d4d187a7e858b55d46b5a53727cc93d49faeb0b9884dd3fb1bd5471ecacc2d4b3264b13)
(b 165
(k 0x1733185a5eeb43d0748d2518697892a6d3e669515d539858979866d26cb3295a313)
(b 155
(b 69
(k 0x217253ad210879b5569f9732913190a4b2f03dcbd6a5c8b95299a8596652d273c5334dd3f2ce4b13)
(k 0x42c47133ac9f36c4965e67a1e55a7e227214a5253c6165ca0c94956258f606d498f61d89637e0e5eb5))
(b 205
(b 55
(k 0x11aab4552f2527ac3cdd41c43e2691a52cf1b68aa5299a7a88a42939ce6ba7225ee71156893655cc6273f)
(b 45
(k 0x52a166199a4f95c6d96a3c99a4f9bb0f0b53693e529ae2cdb6cf1a24fa0ab9)
(k 0x67368f28f28c23e0e9f334e109d95cda4a4f625ad42c3139c9b63d83dcfd6140d073d65e345664bd134552946d4a2630b214992359a6b)))
(k 0x8ebc5054f5231278996a9ea0a919c28d4a464a7a949ae6d88acc5334e6275126693a526d8eb91b3c24b314a53d41d03789d6909b61e3313453d384b53349c99a8a99325416273f))))))))⟩,
⟨(b 86
(b 85
(b 143
(k 0x1013dc10e7a8f90b0d36c22f4fa5bfc49d4f21815e9e9f2f90f13)
(k 0x8308ea7c8d0115ce921d0d5a51f01797c3e438622a822910be7d9fe80a1a4388bc050da78e921ce35052d8fa8c47cc629e5f4fa021992a979d2fd))
(b 88
(k 0xaec35210fbecf35053910d969ae4b585564aa164511543d0d50a4351932d41414e59ec6c86a622a8a487d0a9087cd3eda14b0fc34f156d45414e529e7b1714e46537485150ab2d56cbf13)
(b 99
(k 0xd69721438862670e2951a425d32339171c50a349dc7f0aa2189230849558ce6324a14821c8418cfb19ac90a3dd13a082a9ac7d2162e0d6550c417d3e492565aa5)
(b 165
(k 0x2329790a86a7c0ed42626cb37a324aaac67)
(b 143
(k 0x6321c7f29c831dc9503ba546643aac2f8ae6f863c34ab18e71a132f3192a9f)
(k 0xe324ced29c870635a90e6f9fd0d0637690eab0955590e0352c9bc5f4f94e1d27695c534348717d2e3f87f9fc5f07c471bd0d21c248ae21aac6131c8c77))))))
(b 158
(b 186
(k 0x1415b54952c7ca0ad4aea8c821cdf0d9ebbd39071459364c84f60a6f4648b3e94e16a511844529d0a52c9b3acc452d6e1bc99445099ea3255a1af7)
(b 196
(k 0x2d61a81a8d0927d3d20a8ca7a86c8ce93f4426368ca2e0878cbbcd7869d34b)
(k 0x2968aa06f714b4990e4d92e458a5bdc295b54129729a2c5d1b4e424e1a8c9f28290516aa597e8cc3652ef043d063621b414cce94651594a72d7)))
(b 167
(b 83
(k 0x99c5d1341d0346c18e2a7fcb47f93721090ad62e94a7283a3692a5a81886ca5414f50346d21778511b45d6b86d7fdc4435de909fe750de8aa425a9fe6c88ad3d1f2892e8b)
(k 0x5592e5f9d41be2e7ba7a3a83fad53928d1721a977f82198c8b25dae991222f9364b92aa7))
(b 185
(k 0x10e519964d8ea5124499254e908b48c9128d0e74956d727c0fea3319961f2851fc9122d263388b1b4911a4671fc7543ad4232dd1252634a46489232446d4384f21c9f2acea7e9168308319eb6a7)
(b 68
(b 156
(k 0x2269321c213c49b1065a94e631d498a7afb037a4ec64d9464a92f0d)
(k 0x4f55981945134b51b22a86a0e8d9193ecdb5d6074502bad52624d061470d48d2e0f46d2149b27c6725c5b4384dbed2d44ea223291c0d1143488a1b074a42d4be1ec4e7f31))
(b 203
(k 0x12752d1545b2c7f25ca305b2496a4b90687374910b53f90a4a90ea701fdfeb54c94610ab525519294d50e5a5a0a4f499964b84d944a720c97438871bd1916c9720d1657)
(k 0x455ffa14dd1b424e53e51326c3de127f821bfcf9889ca7e8a721e2a8ddcc1c67a7f9369f0839189e4ad2390c1445d468aa26849ba7ecbc1be467ea5e8b))))))),
⟨(b 131
(k 0x244a50ee598f53da6cf72d4b90419e62a7596aa106d244a1295a27b8a13ad6a86a4c23e849b4bd20c0ff1f5ea3a8498d0d0837ba32fd8a83c9ee4d9fa63759ea99)
(b 179
(b 113
(k 0xa936a9c9b1f485294cb24c44532529362ea0c6f)
(b 89
(k 0xa74fd1d4ec4fd094749e8fa0c41af4b513ba197a41831a0cbd3d50957e3ec7)
(b 101
(b 122
(k 0x24a60bfca53c49141431c833f4da52922f7)
(k 0x6398c8f2457f50ccb4ed11044cc5fa1d94a888f2319223f8d71e46d244a50916398c3fd124c8ab48915071f0b1368fe3c9422ad22142ff2447941c3c9b0f1b5a46287115ad3b7ba323ddfaf3))
(b 71
(k 0x8f2fc3ccc619a64a13144c9e6629ee50936fd)
(b 122
k0
(b 92
(k 0x3f51f0fd3996a4fc3f419462773f1acfd23e23a0c66cb3cc1ccca3f87ea7e10a8cf33c889cfc4747c23f4732b1d0663)
(k 0x3ca44cb0633f87e558e62297e0cf3f2fc10aff1e58e698924d98d0625a848f)))))))
(b 171
(b 203
(k 0x1128f119064524d290cc7b9e2899ed05075dce428ba4a2172978a268298c4cd298ba269c875c2d373dcfb90d0c909ee64a52928b91bc9325290a4a7b89c34243737b943414ab26ccd41886a4db31f)
(b 71
(k 0x16b1ee919d689bf4b93c41729f294932644e559d2a58ef0d)
(b 119
(k 0x4994ea92c4a11e4c1027538f299)
(b 143
(k 0x1d34318d6b3f42a30b7b9b675a631f1338584ca7b0b2ecb2699363ad0a83a0a7b)
(k 0x264f649b1d6747c47d268541d370c386ae4f53a40c6a72c9ea428965c91f498c713cfd3a50d3d89329d0f3d4b3634f31224c9367b0449ad3b2c90ab93a44f6f)))))
(b 187
(b 77
(k 0x31ad71d4353b086cedd67d9c2a59ea8cb1d1f1dc4658e518eea596a9d9c2bd0f7494f2379068c9e655bf4869fa7fa32e9)
(b 101
(k 0x47e224f28c630c61d8f262a3e1fe453151f41936c70f74663efd)
(k 0x27c830519e5124f8eb34c7f0f24f90a4150655b1d421ccb51fc18abb34d8e792de4da0d32632fc4358a558ab3f5324d942418636383a5fea118a9f30cab26cee6f)))
(b 123
(k 0x2333f14785906a7c7d3b1135ae3e98a428d9fa23e931be32f51428f91e79a7e5989f5c8f751d3f4ecb5ad4d927d26136c12ccf72849f0f531a651f324f70d)
(b 99
(k 0x89089659baa14340798ecfcfd1987931896869ba99314b598a8f9fa6ea9c3a6327e94f57d473f61a2de9f98c1308535b2c65bf51f1de3a7b)
(k 0xcc5d374a1099869067b2e42951e4c9baa716b29e3a86a4c1ee3a7ea224f97224431a849b23a749eca39b28896a68a4cb99f9dc47))))))),
(b 77
(b 189
(b 125
(k 0x8caad233fc574bc44e7e8f9fe2a23f3252944c5125a98bfede1631335c792bc74898ae7f9b63c992f9)
(k 0x46424afd2b5367f8fe6b10c8b08b64b846490a52892092b34da7c7e9167f94a56992792a235966d1))
(b 165
(k 0x11d0c9759eaa8c9497a1b0b0b335a0652a53191133fe3acb)
(b 183
(k 0x2db2c5d19d0d4a42d5162e9a21926508c5f2145716c7910d976b05b15d96830574f826096c35830995c670dc433b84dc4cdb3247f20a7910d968c9ac8c8ba4f8f217592a8889a6cff1e4c9659a2ad)
(k 0x493b88ccb22c3c9927c8ae6eab41955a2f8e664906226ad3250517d0d9fa5e27f0d1dccb4ccd6f5))))
(b 86
(k 0x4327c8516c8f1fc2e91e3f994929924f9c40c99fd34f9658961f9c2770dd7e826cc928b74f92948510e4e7a821a6cdb244c9214992963a6b0c9386165a8d667)
(b 131
(k 0x8b2bc7510b75a266d9aeb329499)
(b 59
(k 0x10a41b2c79304670c93eca53850a4dabcad07960a6422628a14d71e4916594a4c9d41e5fa569aea1)
(b 176
(k 0x8c95eb32ec754144295a992ac2ea0a7f8f24c9229484cc75b6cb)
(b 185
(k 0x20c5f3a8fc4b174a1374b32940ecee41886338e6af106a7085284ff1e4246266b9d596458ce598552149132479539141e5fe5983fcbe7c9fc833a9ba7594a6487f9fc7320d5e33)
(k 0x4c4be8528417d0a3a8f299174dd2cc44d12649fe8aa1a8c9a2af116659ae829fea7)))))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x28040040180000000000000000000000000000000, 0x40000000000000000000000000001004001a4050842000401000000000000000000000) ∧
ClosedState 279 (0x40020040040180000000400000000000000000000000, 0x40000000000000000000000000021084001a4050842000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000000020040040180002000000000000000000000000000, 0x40000000000000000000000000000000801a0040000801106004000000000000000000) ∧
ClosedState 279 (0x20040040180800000000000000000000000000000, 0x40000000000000000000000000001004001a4050052040400000000000000000000000))) ∧
((ClosedState 279 (0x2020040040180000000400000000000000000000000, 0x40000000000000000000000000001084001a4050842000000000000000000000000000) ∧
ClosedState 279 (0x1000000020440040180000000000000000000000000000000, 0x40000000000000000000000000000000001a0050002000000000000000000000000000)) ∧
(ClosedState 279 (0x20040040180002000000000000000000000000000, 0x40000000000000020040000000000000801a0040000801002004008010000000000000) ∧
ClosedState 279 (0x420040040180040000000000000000000000000000, 0x40000000000000000000000000001104001b4450002000000000000000000000000000)))) ∧
(((ClosedState 279 (0x20040040190000800000000000000000000000000, 0x40000000000000000000000000000000001a0040022000000000000000000000000000) ∧
ClosedState 279 (0x10000000020440040180000000000000000000000000000000, 0x40000000000000000000011001001000001a0050002000000000000000000000000000)) ∧
(ClosedState 279 (0x40020040040180000008000000000000000000000000, 0x40000000000000000000000000021084001a4050842000400000000000000000000000) ∧
ClosedState 279 (0x2000000000000020040040180002000000000000010000000000000, 0x40000000000000000040000000000000801a0040000801002004008000020000000000))) ∧
((ClosedState 279 (0x20040040180800040000000000000000000000000, 0x40000000000000000000000000001004001a4050052000400000000000000000000000) ∧
ClosedState 279 (0x20040040180202000002000000000000000000000, 0x40000000000000000000000000000002001a0040000009000000000000000000000000)) ∧
(ClosedState 279 (0x28040040180000000001000000000000000000000, 0x40000000000000000000000000001004001a4050842000400000000000000000000000) ∧
(ClosedState 279 (0x20240040180002000002000000000000000000000, 0x40000000000000000000000000000000001a0040000009000000000000000000000000) ∧
ClosedState 279 (0x120440040180000000000000000000000000000000, 0x40000000000000000000011001000000001a0050002000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 74
(b 178
(b 125
(b 108
(k 0x1537d15177ac29c8fd4e5075d49d1155598654da662851854108ba7846aa5863f5254c5470d4544bf1510131aa2baa933955b5c265569893acd)
(k 0x2ae629122d5149455922b33fccd2e4244b32d4b96199a56890a14390a5569d1726b9fe1468561a42a9))
(b 113
(b 100
(k 0x169ac9a2a9ad4b198a2d0b404e12b270c9cfd4642c49520c30ca3631ec972b516525214dc90cbd2d5054f36e4e4b63211a4d4854d4ed4108d5493a68d25fb25)
(k 0x70a32989a2215fa0db41b44593bd16a90d16d8d11fa689dc8d47cb4cc50a8ca74cd10f494da8c93a0f6b52a48f2629d4650ab1))
(b 121
(b 108
(k 0x5aa148d2941514295cd735a8cd12b423285358f68f0a96ba541b5525192a8b)
(b 100
(k 0x15127b0429274a94b448551494c77390146527969526b0c7a98bed1097a8e863dad49512d359167e9529395a4b52a495a341)
(k 0x1093d95606d48b44ef4c4953355e9d234ad50435e4a48acc3592a249de5a8d20e37d989a2a9)))
(k 0x28d16127359c2329ed568791ac1101529a292accb114148892161489fa93b048b4c9190575193a3d9ac51b84af12a12c7ba19258cad54a77962ad))))
(b 166
(b 108
(k 0x1a3492d5231ca91a2a9795a266e54bd791fb2336c95050a9618993a43450ea523c9d2d57251956568aec551d1358aa3b51605075d52537d2765cc44e61ebca5e9999630ccb3f4b998a0b0b)
(b 113
(b 100
(k 0x12742ce1041c9e3e86a3abaa16d12d431cd65496a1335aa64db2a487148c54e899cc50b36c4398e3e92e5a91542d075568c9421b2f68a029288ca67253a5714c5510ee8fa8e63b46aa31e172d)
(k 0x5c481036d1cdb928cb22d2798a5ad1544711a41b53136cfd455a29d31496ac2a8a721526d1fcdb92874a14d198a1699))
(b 111
(k 0x10d25e74ccca309956a5a528f668a169cc648c9061fd4a68a1e9c9468b06d50a5a3c84c9fc69989a2cb)
(k 0x2a4a54c4692741e6a28ca1e2aa292a41b6327ea46991049d92b14cb09d344934c49728c696184b4d6989c2c331c8752932af))))
(b 142
(b 174
(k 0x2627925c8d6fb042965e8c93a9ca627e986a8ab4a106b22e5e272e98cad425e68cc54a96a329c956b9)
(k 0x11930d312ac93a5ab0a92a0a4230c4bcf6b32a4b949e4a7e892b7c2a52ac30c34aad424aa545a4eb93f66307))
(b 130
(k 0x79a655a5596a5c94a476a331093d05825a84c6a2c358af25cc3ce7)
(b 136
(k 0x24725414e943c9331c9295287a1612aa5232a92755e12f85c652341d62c3)
(k 0x2330539c979ca88a4a82a42639fa91a4e0fd6198ed11ad4b385bf0725a30b2d3cd75445793461aa89855557530b513f5bf0b))))))
(b 89
(b 174
(b 181
(b 196
(k 0xc12dcc72cc66c3c4f56631d1b52ce34e51555d6e5abcc20d4ab9)
(k 0x1feb735c5bab231d153cc1ad8e8a97274dc49596a9418f2da39e697b450f3341f4951b5671fc914156e18a91454b96d8a566a2741))
(b 205
(k 0x10524286a5e6fadc2663ed73342de2a4be0a369226b833cfccd3ce1b314943065e61a62db16e18f25545215299a489a313)
(k 0x8f9fe6fabd2f098bce1a669b67fa26494df4152f53886c543ce1b31495371668acbd1753063b7ccd2e525978c70c797cc4cd36dfe6b85c9e73135cdb4961a21a90a94db35c91334b50a324ade0b33)))
(b 204
(b 178
(k 0x1a2911865c8c2709a25aaa435cb2b316a569065494659856a6459205c2152a7135a22b4af264593952ab708db1a7e83aa216398c6d0e173312dd072352a23731688c347c8d305c2a5)
(b 175
(k 0x1d2b754d1b494db27a92ccc2626da55523a52279a2c48a62909ceaaa7a6da4a2b4b93a63719)
(k 0x49c5a96f2f4dd1b47424ee598c3d15334d7098cd5435b986b6ac22bcab2d4b911b4aaa59b194f41198dcc4bea28b92d59a729ae10f8c8cd1b23e2a61e3bb956f05)))
(b 214
(b 178
(k 0x12aef2151f184c10952bcc192a5aa5030dc2399296e9caa296aa49d04eae54ab3)
(b 166
(k 0x23ae531ca90a5a29c2509531f4e45c94a429321f4d1294cd5b98216a995082e64ed152ce92d4a754cc430862a0d4a2c8e24095e608f23e93a266b550849db636ae4b54ccc5099c1d726129d5325)
(k 0x1194444d0c539d315baa26da2a88c852525e77911495214152f29c6fc9e629c9af07)))
(b 181
k0
(b 64
(b 224
(k 0x70c4d7136ce541cd73fd39344116a9255135c854b950d4552149d135b98259cc4266b97f889a2cad52982599af25)
(k 0xb744d5277b452f46d3d39ca54e444d6e8a889c9d3343d8e9c9160a54a942b72cdca24f0744cff0d15c9865aa2d53311ca49d2f454e57f96612754a5e72ae626a19af25))
(k 0x24438626909a21c29922ce934479a5662b7494b311b989d27fa4273a1a898c750d0d22ce54be4aa5))))))
(b 99
(b 174
(b 88
(k 0x2626b61932a52dc872846096ea732cc5)
(b 142
(k 0x3ca9c8b25e98bf44955a83)
(k 0x13d59b7d4922cc30f682820cfb2d0f31f4f657943316f98653adca0a0a5996297a1a1e6b72ce6292b5c1fd325291a6896215152a34b798bfc3f5623084a8f6df5296f13)))
(b 204
(b 178
(k 0x116a51a4c10bab11869518499046d22c32dca22a8ba348c2a916e52acc4294a48996928c28d)
(k 0x22e1a618df30e0f3102587a0e48c1ee3657cc5075561a82853a3683cc4c33a5554f5cab724a16e599e4a92661ed708b8ca1a48952829214952f4760edb))
(b 214
(b 178
(k 0x10ac3134a5264c11843494ab3)
(b 166
(k 0x11fa8adcc5284c72a539132428851347d528e22a4a1308f3250d23e94a5793260853a65426593a214b71855331)
(k 0x16f05455250458f70d4156ea8a4b2102ce4ad791a0a86816f2199c7d2706faddc25a9a32332e6307)))
(b 64
(k 0x4f41eca56fcc4c332d2515a83b5c15b318db6c20cb74291a54932ff045cc5665a9825bc4c21b256d87b234b32147ea4254a2adb989de6b84693331345fe65852acc993be2769)
(k 0x35c30e1a829666bcc52508324636929cadb0969f54a4c98262bfc10acb5896e409ca349664a9014954a2352313)))))
(b 174
(b 181
(k 0x11f4852f16e5295a8a9aa4a9d32d05cb6d625b9a33912f4e562899ae47d6e5154b4119e7998e87845bcd6e11b45a957331)
(b 166
(k 0x315318aa9cc32e422b314952158b2cc713252899285624ea5efd)
(k 0x2e53d3342e4a797b6c9150d3732cd704b566a55399a65973052dc4c55e2c9324694e48895234b531ccd528b32952d345514953b13)))
(b 204
(b 178
(b 107
(k 0x14ab520c99106a93345490a4cac45c962b09195b826ac491619961759a95)
(k 0x14b195c94ea92b4172fd56cbeb132c992d4b71623d821c9ab123cd12a54e939fa61b94132b95296e122b3569a26599a6184ac6c99235620c2a530ca72b48d2d5528b))
(k 0x2c59653a026f9fb2312783a628ab6cb714e839fa8da4e8ab942e501455b66b835d63494c4a9879df1914a5a890c655a5b829662e517cdb2b54f05))
(b 214
(b 178
(k 0x2e64aa529c912b4610af929a25696a53aa49d1255292a4893ab3)
(k 0x1053cd1d4c5234552524a36cb749cb998c1c8ca8aa8a7223ea72b4fd0b54c9a2a932c9d98841ae4ad3145aa7429d6aa108b184d13f57253aa64aff))
(b 64
(k 0x49d2ec3041d16ff36d52829ca669664b9454950746ce539d4ab932c899fa669b6829fe77ae265ab44b8495fea944c24adb459caa49ce90a94ef5c85ca2c695c4ef5699769)
(k 0xb157a6266a549102d662db588e55b922a70ff579ca5a844e5e729feb92d516395133fc7fa5e96a8682ad54ea5)))))))),
(b 196
(b 181
(b 158
(k 0x476675f38c5e8e34565a588519255b2bca75be353d16e96a8e83a92626da688a4b452dc087d4b4e3baa9422d6e68cdc31e1a87a668e81d58f0dab95e1579ed7d598aa7379)
(b 230
(b 112
(k 0x1067b22c3da446943cfd)
(b 142
(k 0x1ecad3a9067eaf4c329ccb0cd34ae4af)
(k 0x1474e4a3bf55f2452131c99a72669727695e7e844a8e9120c752c4fd09bb0d62448f24898257b34ba51d331d4b131da755c49df29fa6f3943cfd24d9459a42489866095e95947435574ad8e5ca1f2d)))
(k 0x4859730cb72bc8d242b918e5b491615594867e6d9fabcc1ccf0837698e8e8b38a833a6e76a23654f5675667e0eb79565554f56567ce413250b36dabc939454a1b298e839670f)))
(b 170
(k 0x96ccd2b25e99cfc2672d35a76f333c63a5e31cbd2e521364a333e5aaac34fd44448a7e5caaa9799e4252d79bc41413aa94c143ca730cb12e65edb)
(b 71
(b 113
(k 0x212cd484c7454f3434751c663b0c4851589a726aa12869e663acd0f22a7fa66718a7a6f13a896e28f25868675d45d1d5b6fd)
(b 110
(k 0x639224e5210c363a4297be4d71fb0d2aa9cbc6ea7b4547516592ad22686a25b2f484c73f6ea8d27297a1a495fa8a9e2cf0baadd153c53d7ca6ebcbcd0f)
(b 112
(k 0x9131ca1056abd8f513f420d5a578569ed8e7edd45395a78a1a7ebcd0f)
(b 108
(k 0xbb75234755450f0757e99a3db0d153ccf103d9748d899f2979e2879e6cb)
(k 0xee2f98e41974679d50f09397ca1baaa24e8993a81e8ba8331ce91351a87895b1cf322c2f9d586ad03d9dcf13b58e79a1a8a9b27e996af)))))
(b 49
(b 158
(k 0xb708aa66a8a4d4a51af4b12ac9f2bca732c9ec35375e427eb32e5572c63a86a5e96855cc686af4b92be2af1)
(b 74
(b 113
(k 0x19697aaa90b8d0d12ac73a42ea599954a58aa287af4a89b69caeaaaacafd)
(b 117
(k 0x7e87ccad274352f3ddd515133529629cb3c4b4d2689062f98e272d1589424552d554c748539598db4b5573f1133e642589fa508849ed567893e63d450f)
(k 0x364af31c27d3a6091e6392ab30d69393e13f516591678ac50f)))
(b 110
(k 0x27e89a1b21494b93f4c714b4fcf955d0d909e212b969ed8f75041d967e7c99e9ece50f)
(b 86
(k 0xc12b658a4255916bd27ca730cb91628995617d7261a1afd)
(b 98
(k 0x639635b2ac5f22c418be6399a8789fa0ccd31eb6678b745af41ed8eaf)
(k 0xcd9f972639652e64a2ca88cfe727ea1e17257c552122c4ebf42e513adb36a2242b13f4a74bcc72e48b2bc21ac3588e23c91260b36ea5d05e9ec675287b19d5e6195634972e1))))))
(b 192
(b 176
k0
(b 158
(k 0x16b4bc5b966539325785a736c2c55754cd4af95e537)
(b 230
(k 0x7cccc5ea67214dc2e4f99999e86891354b90bd869d4a39fcbd2b07b3c8fa2b8d217a5749c6b1a49257897a66ad3c50d1517ca1a78af4af2e4eac7)
(k 0x22acba42b2cfc4c8992451a5c966aa8d217a6795659a3430d5a59899614f14a57b3f24297a2ab93ada42bc5e95e93be4ff63868be4db235132e62b51))))
(b 85
(k 0xb7484652e4dd43d753442951a5b94e175725885d59a0c20d3252942619465c95e59899589d417adb8996250b342bcb72b91a59a442de1a8e9f2f3)
(b 157
(k 0x12531c913442763a68ce41d6bf2f0af5baa2f30b5a72d097c752454b5e96e579720d3395a56715)
(b 125
(k 0xa32451b5b3e45897259a0cdb3342c4924c9d4f3)
(b 117
(k 0x17330d2f3cc83147978c3a8a1a126359472f30db6750f3284b34994e25e7520ca319cc75b)
(k 0x61cbcb9554cd2bcf31115998e748c7619b62cd7279d0c28582599e697946d91825b9665785f6399a799b6a7))))))))))
(b 178
(b 192
(b 74
(k 0x20d5a489825195e99274b35246918e31cb3519aa4197207b28cd130cb9358a44f099b4aaa68aea655e92aa5)
(k 0x418b9544af28d32928e28b93a2892234b845b98e4ea4248acc5c862032af5066b52882288e22493a598d28b9228d))
(b 181
(k 0x18e73c5d21234e1345035044f62e5995e5ba824c8eabc93a0b367c849d385a339)
(b 71
(b 188
(k 0x2f9868d2bce11249d32c235fa688f64f8bab110190a72aaa7e67aca6898e3aacc05512599c2468ea4e94ab9)
(k 0x2c4609ce90a525b963511a4993454101c55f21688755899e5c8d24c91a4ea5297ce42465e95aa2aaa4e15e5d2cce16399b17))
(b 49
(b 188
(k 0xfd5c95e4e974106a55e9622895e5c8b94e9d43a9726395e61b8439eb239c893453f9099eb2acc17b213d9ba6194659824acca38a8adce565524a4d45fa8d)
(k 0x4a4b1075739c2469335112f70d04d113719dcea08d2599322ccb7194a716ee11669d68ce45b98e599c24699b17))
(k 0x5b932539495c8b72455e4e9745796e5cb844864a8ba72b30a8b1d4a9c9ce58a42a49228d2a20a535a34af2cc8b32cb90a2b12764a9ca0675)))))
(b 142
(b 113
(k 0x35e32ad1197e9ae8aa4a66ac432a0e7e88cc852f3a99aa5)
(b 117
(k 0x52cb4455ff250df33a8eaaa727e99a8382962a7e99b41346325f0a52c5255450666a1e349235b0a5419628a8d248a2c4fd216050f345513c846d043fe7f255441951a3dcb54a9c8d275)
(k 0x28da275544af2441e65a7f93a87aa212554642aaa728324acd3f49112590a929c9a296a1ea89d55ac108390a2a66a72b1)))
(b 214
(b 112
(k 0x50c0c112d78ca1a34d0491086b1d39465c2909fed13cc1f492329153cd8797a522ea5141ca5ac9ae31c6d22d2f5d5ff17)
(b 113
(k 0x2926ba24610568cad736a649d1a41d57a9e9cea5)
(b 110
(k 0x119a0a2ed7)
(b 117
(k 0xadaa23a892790969e5fe539af25032aacda48c5c3fcf2495ae5399a489e68ba643ab44969c2798fe6891625aff5051939cd13aa0ea5)
(k 0x3a9b452892449226893a09250ca5828bab4689125284cb5cc3344a73cc7b244511a58eaf)))))
(b 205
(k 0xa8a2f3d4a52552492a7a979f2a4a426f890d453994cb412faed262e92a1b0707552529454cd4f68215ec73362e689e719)
(b 97
(k 0x106ff1e4d70cd868b17fa5e7c9ae9e9665c9bc7c83ccbd47485497f9229c9e69e9af2d01d6f2d73fe726889ebfccd8b89c9fb3724ccd3b53da0c6507)
(b 88
(k 0x3c52d0d73c65a3795e6f9f2156d759d0f5e63268a0f411aeb3ada3865266a7a599db17)
(b 79
(b 232
(k 0x93b5d2524aff11578a82a8ca52f092c9dfe9b8b92c53b42537948b9979bc529fea49be94cb412d6ba7b818aa8226e76a2ab19cc6507)
(k 0x4fd491ae8bbc52141cdf494a49f3294bc5898e5c831e4af103acbcc751e4a8ba72bd9f9fa28eb93545695ec737bfc35e724a692b2929a09a319))
(k 0x13d4e4df02ec966e8baa227317496929e9a2f11513a9f32913f92a5e9488d7ea9227f2549d2940d4963894af4af2e503524ea0eabd3a4d949c4caa2c73f672ff21ea4894d05179c99a799a319)))))))))⟩,
⟨(b 98
(b 100
(b 81
(k 0xf32d21517314d1082a46852ba5a8d9b632879194f66798b410857b90e68898a2ab521c9f344ae6798a4d0f763a247b8f6fb131a898ab6832adcc57f99f0b252428fad3)
(k 0x1e4511350a309223799eb52b45e994344912b99e1a659134cf428f6308ca629dc0f25a89a57438ce568ee5e8f63793e6b99e7d0496399e3d9a289))
(b 84
(b 52
(k 0x3fb2c5b19479091b1d274a5ee49db67a90642841b2cad75c3c18c8e76a12519061aead3accd42d8e7b1ee6b876669062cb3cc5)
(b 63
(k 0xf2cd244ff3dcdb1221d66313c594a4773c9fe309b61e50b0f0593c922689fe6d8c2669ec7fb14438f2cf)
(k 0xc7065ae7b0632e8b2288ca9131418e1e3b98a8533ca88b218e3bbacd70ec593fc858795a20cad19435164f66798a79)))
(b 76
(b 81
(b 154
(k 0x2172d3dd1549491a2a96a528d9e22c842df305445093f43ec56a25711f7ca7e639da91a12789ec98b3c10b2359cf53b47e0682c8b6634b62a2dc8896a4fa4b5117ec2cb4530f)
(k 0x206b74952d344949ee42d04cd43c0bb0f148b24c5fe629a27b8e23e86b0b05bb5c5d94aec08cc3d8e3f66a2a56dfe81bec4a6064a459555eed3))
(b 82
(k 0x319c4b118e5a95659031c3a82d04ae7728c34d462c8eecb)
(b 88
(k 0x3bd052934c5935cf7344fb)
(b 83
(k 0x3afd2d40ea8c4f31cbd0cb8f9f435194bb0656396a5e83b31c1d9fab734d463e98c32d625d96a28305639647b8b603ab7174d12b99e77)
(k 0x3897a5ac14d72ac4f194bb07d2b8ce1aab424f0535c426798a77)))))
(b 88
(k 0xb34142c4a2dc4d0e465aa8b750653170eb879523dbecc995a3b9966da2e3d99ed1)
(b 82
(k 0xb530ac44906158b2c351f44d074d118e548fa588199c4b1125062f98c68962388c2770c730ce18b9a2559965899e5388bb4ceb1b67b9c228d04ff5a85d134b5344b70c7929a2eb38487b4d0659)
(b 64
(k 0xbd2d48bab4631dd410f78b96a590d7249b6668ee3fcdb2c86d9656287)
(b 72
(k 0xec63164770b1669ae0685e98ec335c9268a1c7d83edeec70c50b669a26b8f716cb14c56e0fe31bad2935c1eec77d99685b34d336c9283)
(k 0x92d124c870e4770b78b8ca6d8d1334b74a4ff36d065935cb1))))))))
(b 88
(b 110
(b 131
(k 0x75a7cab2b4f7)
(b 77
(k 0x4852f49c93a5f093d41e5f237a7e6390e52cec42c9a419de52a12f1)
(k 0x52c2cf7224619e27b96f171ee76a62528a51e50e332468281362ab77ba1a225b6212a727cad75c3c8591ea08fa609525d912c5)))
(b 122
(k 0x772244f9123bcc463a16518ef1736c2d5523d94653b24418ca428a20f728aa465378f6a5)
(b 77
(k 0x17c6b20c77224e12dcc910b29e2e1410e64e858ae848f4d7529d67d9927d34c192772a826b84c11dc41982b5559262892d45c77324890793265a8b9545b9924d33d5abb)
(b 101
(k 0xc65f304057529f442328ba5bc7c225530f0c9225526094af3)
(b 83
(k 0x1449a198d6679e6a51941e61a1454f1e4350633cadd469e9e20b75a9dc335599ebb1743ecc92a912248798c6551c45943c72224c9164ba0b78bc7ca5344f73bcfb21b0f10d779a68cbcca2a9)
(k 0x1e66095c4927c2a82a9fc4d09a7956aeccf194850caa505d318ae279da2c99e17c7f0553e4ae8331ccf2255a10d2bad49f384cf344eea9))))))
(b 100
(b 82
(b 56
(k 0x66651e46f2a48f31c7718ca72e41071534d094991220d72d10f6b5045e471f1ed6a609525c9e60ae791ed4687)
(b 44
(k 0x23ea703fb851e18ed11e50654a4c771aca32d40fa6511c57434d133c5b1e5467b16a1d9fe3c96e3d83d5889a87)
(k 0x7b934c90ae5c88309a449e4654982f9e47d1943c906893d8b45921c4f90e4481a6b53dcfa7b29c93146649620f35ad049a871e8a71ed4121cc97082b9f63d1641ea24f334cf221)))
(b 78
(b 83
(b 32
(b 189
(k 0xc715ce128c791461989b0510b1a8923d96e83)
(k 0x35c42e5a94a4a8d93b444d73d41dc14d93f68e5f3cc4f5ea3ccd7154b785a4a949ee7da8c42e3e1ee43638f61856e8308fad56e53a226c9f623f053dd19435233ed8f17))
(k 0x531f02c478c226946938590c55227a6134c6a0618b946573cd6e448547b1243cd5224a4e092b9448206d712aa45c906709251b2f83f8ccb9124f720c6a1a6b53d52728cf639))
(k 0x2163b3f4ae37a3c632cc124eeb933c331ea4f9465a97a1eeb734d1e7b))
(b 66
(k 0x3dcde2bb144258a7a9ecfb0a71bd190f6e162a24d10989e4e1628fe68a4cb9)
(k 0x8f4990637934519a22c91e18a9326acccd3ecd30d4538f68c93e268f2378670d15c9bcf333c631541251f419e62a99e8754854c64d12dc359a23ccf4db27a3d97267bdd6689))))
(b 84
(b 101
(k 0x10f2dc9e6dacc3b2a4b9214c501b9ac6f8488e7a85b9744f1e5466398c47d9a648aa58982628f2414db4f5665f)
(b 102
(k 0xc316ccb2cc0deb7498c36d8aa42c3cd716e252d71550e5f83dd6e933790af309f49b3c47876334d73dd053b96641ae4c5)
(k 0x4f3eadc6509a74a2e6b99e4192415a5d23d763dc8f554eb0f53d36d6642aacb10cd3d81e442870554185f3c9ecb95d99e9f0ee3190e21ef71ed3d36c455eecf31566a3)))
(b 82
(b 102
(k 0xee4f926611c43104198526631261c94e319641dcc212459499466494e51)
(b 108
(k 0x42773c8c218872608b51e4ff1743916cc93d99e62a8c591bc21e51bac5d16596a72e4630939dcb96294e7585a1a83c9dceb1645d3fc35438771641dcc2ff05f138d679324f69f)
(k 0x1ed9277304ff2ac5923c0bab52c8c27f90f1eccd3fcf31bc93314f2169729f02bad4cd4191e3b8329ec79144c551866b7)))
(b 102
(k 0x649462f9ae5f96e28a1c20e32165ee649d24f88727cee9308ba4c393ecb255492698622a8a20398b89298a82165ee779a2933085a9a2933dc8728c833bd6e0552b9444fcc2248728f8e22ca4d927d)
(b 78
(k 0x28c6127c490f24f8b27794e47b5c3c9469f99e5cbac1856a77882a33173dcf93bc921dcf309e269d66e95ced3c8d11e54e0f32b8ee778f68b9a259a1d46b7)
(b 110
(k 0x10cf7066b71ec879ae7ba628f96e6287bb14eb43ccb35d4e8f2b43dc9a388eb3dd066b8ca5d97a3b826bac4941431e2a7cbdd5a931067b8be6b9765691e818d69f)
(k 0xbe51974712dcab5da1ca73141554e5d90e8f))))))))),
(b 108
(b 82
(b 204
(b 136
(k 0x46c873dc6d0a341b2c87bb49545c3ccfd39602475177ba5e1158fc4d054bd9667022d56fd7ba3672a7a97897e2c610e422d32752562725)
(b 160
(k 0x1e48329d134348d1d4519164692e5ccdc27a86c860289a8a1578b87c945594e4792e519d286b144164286a2a364a78e9d247d0d455438788ed850d2e51529dfa67)
(k 0x1066c917212f4a7234e5262184754951b87818c951b13)))
(b 74
(b 160
(k 0xab0671e4ff65a8ca123cb9094a0dfa9091e5c88ebf521938a34862a8b)
(b 178
(k 0x16c8b055bd5864ca2a265726b0fd619b25e841a8c4145c0493b1e5eb44242c35191e264551ad1a41861a3cab4853acb)
(k 0x16583c053132c0a368a4f7d87a46949511dcd122d1528c6398861bd51d3a4b9364bd32c2f4da1475f5ed354597231c564aff3cd21)))
(b 84
(k 0x4abf4d92e45792a358c65094655a0c790d6368c6a7090a0d5e3c9567994ecb0ff92a7a3ca421af1548479394fd80883659e6121808b441914692e487bcca111d419467ec55ee8b)
(b 64
(k 0x10f495133fcb90ff4c9469ca3689bf4264a145972e5116518ba0b2ff22d32318de8313d2adee519a20e58da0f3922a2e9cb253cdaf69)
(k 0x1463d89c94cb45d2914e22a8b3f433aad1a86bdc9503f6269992a62839e6d7)))))
(b 142
(b 151
(k 0x2248b484ff0f589c953941c256363c91b41)
(k 0x42d168d0bda08b24aa165c82cc94f742d17152248da0e0c54ca2cc27f8f246a424051346c793dd21448bd2ac7913183cbd2112180a4ea3a3e8e8a3978f28aa2e1683))
(b 136
(b 74
(k 0x10e8d23c953647f2644aaf4479425187ea349555a5e4cb2cb907aa8ca142c9244dce226cb42cf7255328b)
(b 90
(k 0x7e8c241a6565544e73cc22cde7ea1e893948aa2641a2e879ca79d040b236a2d32619cf0b)
(k 0x196890898f5fa7fa5e799ca1bc3d4488b16451bcc262ab899fefd85a3408b359848732d323dcf3265122245d25c1131cc94f332d1699a0879a6479274c317253bf6166d)))
(b 160
(b 71
(k 0x2550b2352108b629e4492249710f4a932469e619ce53f48b39d123f48d26ef34ce166d284117153152a7292e79a423fd42610ad4692a478d64199621f2738d135054f42cf94cd0d2a7154597275)
(b 60
(k 0x3f9d46141a64a71567fa7a87a8292a34a125c4a92e25d3253853a65fe0ff9ca7b0b469b418aa7a0942284f3455454f61679)
(b 49
(k 0x3cd32509b412afd484f24cc2c459563c9d420d2a309464b8f25091a29c3c91686956fd19d218582351699254c31e4eb6b)
(k 0xa11254692a7292e16946a66425510b98a4a779fe6d079ca5254491e4b894c568222aa72852925e1679))))
(b 166
(b 174
(k 0xfd050d44c57ea4f312f5052f22ea5e17b0f3462a1254cde5311254a6ce5f66295d45fa6d)
(k 0x1252c9066d1e4284613d48d92825ca77a9b3253a4da891a24c95622acb41d393a48a9567a93a6898b25369513a45462abc91b25314d1049bec3cf275))
k0)))))
(b 96
(b 130
(b 105
(k 0x794cc0495202554794c9ea75024c064e379ea893a50f46c07f34906491bc7522495a881a6623cd44cf35d0f4c9d30b)
(k 0xcb035a65fa429067529cf50997ea02879eb0b09f359964c845a66165386b0a43b986539161d53e6797c2154e8344aace9))
(b 136
(k 0x1e4854c4651f4ef0857e86d39d0344cef419ca98a247f86b254f51dc28e46cb45483365564984fbf46d49c4f20c7738572750fd81a721726d1d50d92912156fd28cc3988f30b)
(b 166
(b 76
(k 0x2aacb27c1d64e6c94e830c5448ce7e8de83a1e96822afd98a1e5b4bd2d48c2b8be37a7d051fceaad)
(b 82
(k 0x1312e42ac832e64a989d2519d4a70fd5c9d23b94e2bcb929cd13a5066c94689)
(k 0x51e2afd05cbf4a15464a834b4e904fa655e5c857a7cc34b4cb68956751d26883f5565d064b9454419565c9264a1736b3a55d5566289)))
(k 0x92d84939fa55996579d4a71060be6b28c5320d5645880a2d273f49f5c94e89))))
(b 98
(b 130
(b 105
(k 0xcf45c45837924f716cea3e8c2992343090135c832488a2888b7a833e168b3794e46a247fa827ba168782fc94f72246f39d0f8a9511516dd5489255011bd1b43e0679)
(k 0x539328321e8b872106754c8c29512422d2a893a47905f504f22c843d0646a2e592646155af48f))
(b 142
(k 0x2557a519e49922467a168784a9470343cf2ad085902ad24a822c855606790bd818922c932659a27f9d4aaa24555413c93268a6253c2e5e831466595e449b253824a758791aab5e9a31514ee5)
(b 136
(k 0x196ad3642492a23e25bdd5a4fbf44944d5681ff39569251242a0c2d9864a9123b9166c95e419d4e5)
(b 166
(b 84
(k 0xa320cc549d4940d0f3c9eead1166ca14a7)
(k 0x101185311514b55a328b21a90a790f267a2a57a642b492988a74ca2e304391f4411d44942965264c21275eaac4b45232a0667ab4611647d3cd543a8aaa5abd29c546063286a96ab4f2579828b8b30b))
(b 82
(k 0x41a8ca70f22c8ea4488928cbd4194eab)
(k 0x90b3d5a5e99c75394590ea249a28b832a64d1aa9ca1d541144652f48d384b26d282216a094644906ab7e838906ab282378eaad28e2a17afd28c831518198a12a41bf4a38a9a2adaa9ca79))))))
(b 92
(b 136
k0
(b 130
(k 0x216bd27c12337bdd2519501235164950b4c50f3c93ead0898f8f23e9e646a02a7)
(b 160
(b 122
(k 0x14eab27c0f2f34587e99cf337822c9b15195210558a8ca248c28349d17aa9295ad4149527484ef222939f2959fe86a9e999bceaad394a3)
(k 0x2b422d4e7293e568a0c3de66d022a0d5e51a146c8419540b427aaa9e37a4e7956a1a4294624e519e46b101908da42a2698b655675))
(b 142
(k 0x8aa148b1b4733949f29cb901ad167528d824492a2caac3c84c60e793d4504f3213aa725552114143d8a794e506ad)
(k 0x1567509a2c9b27491e5e8bd728106fd44abd0a092b155b553c840d06ad3084952d3c8da74ab4eaff)))))
(k 0xff3491266844b34753cab5132146190a5c8794541864a282c33c90afd5586d10b7e90687a4a339e5175694621636c5541214af3954e06b3caacd928caf29ce5225b695)))))⟩⟩,
⟨⟨(b 151
(b 117
(b 180
(k 0xa568d45193b51524e9dc042e4d54b89e3b8936394676ccc226d14986b13c95384d14c54f3f)
(k 0x2a29970c4cd71515d53f89829573075453d1daabb464227f033cd6b3b633311a214b0134531898a5354ed8ca2b2d096d7d27505376f89fd4541466ae9891949ddb0f))
(b 113
(k 0x98c5d2d43d2127d1d1018b93e0edaf9ac8351e32c72c499abe76a3263a2ad5)
(k 0x21c7b2cc9724ca92c4c10692c49335b0c1dd8644d031dcd145d66359da5498e9f3c418d272cd3130d46609174c52143c3461e8b843cfd1998a7ab34b5c627a8fcc58ea7)))
(b 96
(b 113
(k 0xa3a6271c85092425288cab6626d9d498aa4384ef4c65e10ea53be4283)
(k 0x5d0ef3d9a2751a48d1033db34484ba5294e96a0e12f96c2ce74650343d0756b0414673b2cad3aac42b61677887cd52d27e96a1e68a7aaeaaa83cc65e40e2a11b311a30f32d1f4053d90acca9))
(b 74
(b 117
(b 196
(b 181
(k 0x15d4850b5d4f320eba98e5c92d79d542b9e6b599695a2a5ca1f47)
(b 174
(k 0xf399dd4b92ae63a5aa39e75143c4ade687c1ca8a56aa9e66890d5fd514a5653ce5b3f)
(k 0x79d2d071e50f2e48747ca8a2684972baa0e8f879909e6cb2268a9e610aa554642e10a8da6428fa268790ad1)))
(b 192
(b 132
(k 0x3cbfd21113a89694ee429fa951543cf3284b3)
(k 0xff566c26ba644561e9493212180bfd0ba89e486a268ca42ef14147e322c31313c795541f26b909ecb950495809555757562c5ca52aee04953ce16a5))
(b 204
(k 0x94c2ce1294cb21689a42878e142e7e5290c485de87a14d10cd85a2628f1387a431929307)
(k 0x5852940cff5250b1015893285a3268a930f4841a3214650f4fe2610186bcc80a330f0ad3cd465281bbd07))))
(b 113
(k 0x20c719aa589acf146420d4a25885a0c9f3586a8972d8cb1ccb052c850f419c24b8d2819de58841c2ce132e62ad)
(b 108
(k 0x32cc306b61879aa33165a8c6f20c38d8683906379fe9f10f4a67e908f342d1998a927fa0ead)
(b 102
k0
(b 110
(k 0x1131466da1e34a2652d05215248c9ce6bbbc12f0f89b444b53e1a50f2b5815a507555213ce16389ce0aacb4f279af273ab6320a3a39b32d39d27304771c50965841a7c3cc6f2347b3cab5a331)
(k 0x1014c49932c545066da627903dcc4e73c86b1ec6932c28e5e7998e792565a49dde2426f464f343c7b6889889e41c2c250e4410a44943c96c045d32c3d9e687a02839e451e1690a3279b4582ad))))))
(b 217
(b 117
(b 63
(k 0x11aed29c1db3b99a3e9ba8e29d473ce7f0b48d150abcc6428a9daa3b847694e798f6d111f8aabe718f61edda5c9ab19)
(b 41
(k 0x13f849aa769528aa4c970ee3c92e41a128a9daab0e125cceb91062591f4fc7710c9746526c7)
(b 52
(k 0x14c6b65aac9f20c3292e9f9064692d4fcee47c7927d1963a4c1dd2625922669063e53f3b509559467b1217092eb9)
(k 0x1444b06899c429332c8105392cce518ee6904854a6749a2a6599a8d126419c24f92eb90a8c2cef9099a659a27b))))
(b 113
(k 0x6f799ace329d3f3b51525d19027a9d0639866498fe3793e42c9f29d193b50d35b1ccb)
(k 0x3dc2cf340414af32f8f2a732c519824fac4a909724db237868aa4e153adc28d1526260a9c95244933393e1ab3129de609f51c84f30cea7454934184f5b29313117d1a349e687a9d8eb3)))
(b 63
(b 239
(b 117
(b 196
(k 0x47eb299a7d154fcf31e54b0afc7d8e3da1e939e6d127eaaa425c99a79c2c24ebe3da162af3fa397319)
(k 0xa8a6a8aa7e9ebbc80a330f3fd0742d03294d10c74a5519da8e8ca4e2a32151d159e8c79989eb1d553367f1704cb5d8e79a4285853b1cf28a84ee02c74854b4fc6751c79465152a54a1fec751da32d))
(b 113
(k 0x76ab515354a1a7e53a3ea3a76c71c651d01485076399a9fc9d19)
(b 105
(k 0x1319fd1d211ed0141c4659a549e6c325aa39198aa0e9f91535de6b3093cc55135880cb54e78887a272d485a277a2ec7)
(k 0x3cd4e418f658b05093549724c20c9f71956799aa4b9864987320c9363acca9))))
(b 117
(b 158
(k 0x85e065aa52c421b3b51e52ef3448fa7e8c8d18aa4731)
(b 186
(k 0x99c5d2d2e50726696c7d151c2219a296d4485c3c2bf3d4b6962966615ac729676aba6f01)
(b 130
(k 0x51e07194f53b2029ec5d0b)
(b 123
(k 0x2ab2d48d3d12980a1f4b07fc05133b6bf3308bcce028aaa287cec4cc879688bc7d0f8cd1c42e629aa5289a0e87aa220f31294a12362e25aff4c5a33f)
(k 0x40c5cc5cef545012327fa7a94a5a899de8b95315)))))
(b 113
(k 0x4852d3595b43455474744058e71a12f11e67195f424d538d0d51d8f331daa39aa8e90719)
(k 0x4b66af31196695278897471018ca7ea394e91b1c484ba838797982365ac74847b41cf3147878f679c655ac115a54982419b2b1119878db19c8d4053d90887c653d1a4a74058e10b96a7a73cc5e6b3))))
(b 117
(b 196
(k 0x54a150751ccd083708d25085cb84d13cd2659870c84cd3dd543e6ea9099aa882cc8d96dd5076381acc749a95e70b)
(k 0x79aa281a6a83bbd0b1497f9dea8ac2284794649394aeb0f1619aaa29fa5e43d514fe522473f4d52faa82e56e83244405fec7a4c5c18effa8ac25ca324f9961017fa0c8d8b9e67787b3fda32d))
(b 105
(k 0x465314d4405de68a1e96aa32113f98a42879de8ba44126b793aa42c67e5c91a77a2ecd07b8ca0e1217c95c6f03b8cf217c9ec375b91a38d195ca0c1be023c93e6882bcfd0111780a1e6f2e4d6c7)
(k 0xee41ac4972627196254986ab0b34993e41b1cd508380a32659c6b9)))))))),
(b 123
(b 132
(k 0x3aab422a792455a57a1a78a8411a79082d44f2379d48144c695695d57a6c255465e95a4dadcb9)
(b 188
(k 0x1253e8d12eb329cd71d47d0924f9023f8626b90aa111a23471899aeaea3a7fa2a85a1e9b2541d4411f4352555a5a848e1e80a1a9f554815d94e10f85a034348d15599ca79)
(b 167
(k 0x24697a870f6045e8a19d61e93b02284bb2345694272a6c2f54275a89e4489764f95e5b890ab4b32bd36ef)
(b 174
(k 0x27e9143c2ce1ea2aa260cc45927e87a860bd9fc3e6293898a84bb554b7024d5b3329eff0512b56d0ea279)
(k 0x122b31e4a13c446a1a4d9fe5c897bec8526d2387a269f2544aa4289ac69fa3a8a84bd7650a3a91a7c2f4b33ca54b787d2c3bcfb86a3b3d)))))
(b 151
(b 117
(k 0x46cc4a32dca73048093e5d96ea5a7a74a64b949411631a353e929a23aa6c9510f4a4633b48b4ec97414d5454f215780c3cf941515255323b4a792911455a2a1)
(b 101
(k 0x1ed46b72748f2e52530495354146a13c8651f56e609224a93f54cb9354953e532b5)
(b 113
(k 0xaf0aec3d1b74a7a223433546a8d65f92a8b92a74b7)
(k 0x7fa1eaca7a80a7c11f61a02d143c7b2549951add251466f931474a3494d54f834b0c997492a23b1309561c451568abc25f0f4051350ea60f69d27caf26516b5))))
(b 88
(b 132
(k 0x28c33cea508ca3ca428aab4f129c1d63e50a021d4a14692a3d8ca27e5f53af43d93e6597a539e24683acbd01134a343542b5142538f6579364a95ab7)
(b 164
(k 0x1ab0f4f68ea5a428ea229f16688ba44be1ecb1433d97a1ee1a5594e45ad41d57a9e82d5571f2cd3d3e59715)
(b 156
(k 0x87af4ad33d390778790e6795e78d2cb721b3d08a9acbb87a3688b2c89a7e67a7a88897b54cb51cbd87ad406b939aa3aacd5a4e5764a98d4ac755a88d9468b4545b1d57b01)
(b 196
(k 0x26e1e4faccbb5644be1e46b2ec0a370b3a422b0f65897c3d45859d2994853d10b8da22c0aba14765c54c4b36b6abab2cbce987a4279)
(b 204
(k 0x11328a46c2d01065d3d665d96e12e56accbb2f65f0f05ad161e9e886d151b143508eb0f35c5aa36169914727ea3d1597555014861642d018d891a87214dd631d2939465a97a3a676337456acbe1e79)
(k 0x7d5bc84196bd2d4f2a3835b05d251c3c17a65164451b47950899994551e5770b))))))
(b 179
(b 117
(b 74
(k 0x10b49471164fb3042acf299344850927da626891f49c9509555a630f414cf21f013ca8492932659f6688952ccad1fcaec15293c8a8c2d214a5355355d346629b)
(b 60
(k 0x4cadc8d29c428925b85596d053c9b6a11fcb3)
(k 0x26d96b32b4ab21487304d1284b7254b5098a8d2529d66559825b92a4c4954149b24d42791325b92a5994e3f84c97d5b22cb34d95629c992ec9526cab045e357e2b93626c93ada84f283)))
(b 125
(b 76
(k 0x3aa54c11f481214871fc8b23c8d29c9b21e98aaa2caec4c63e92a7e2bb3148d4d87a02b3)
(k 0x1134cc3c509a22346d4cde4ef1065991a5697620d794d9242c932d709b599325091a5a84daec34accb54197211a9facd2f2acb92d4eb31))
(b 101
(k 0x7950ab42ad3a4c9a28307956b05271641acce4dae4d511392a6285a0221f0b494db404f2b310b41adc3390a2656e519b64a83f99c45234f2b5)
(b 157
(k 0x1728f2bc4c53a1e5314751149ad42e68e5a8994c4c12844c4ae79418266f2b5304a8cc4eaad)
(k 0x8337ca3304b72bc1552e1d5363f8b60eb313c96ead0d64a8f29895503cc96ab012e4b74f53156898924792dd235a9b64f413ab9929f75528c124b59296f1336ea62264cab4ab2e63aae4b71664e8b)))))
(b 81
(b 186
(b 112
(k 0x509f4b31ecef4044920285a8a20a7a5ca6445936d1)
(b 76
(k 0x3e4ed569324e9d5452d51b1232d6023fa84879467ca029fa46b3)
(k 0x154459825789722d729d0595a87fad480af4d32494e55a845264a6dacc0eabd204cb0e492982491049d56956264495c9253ed669b)))
(b 177
k0
(b 193
(b 178
(k 0x24aecb34949535cb71365996e26cb74ca2c24aef59932750b392a16809a29d)
(b 176
(k 0x2f45199eaba8f4353c59b6d1d2168ecc505065d1d534955a6aa86ed065bb55a9297e51a3a7496b23)
(k 0x51c754761d2755cf54dc9753d3f49427f054caaa49da26d85eeab0151d374fe4a55e630b3b523)))
(k 0x54d4fa1c6c496f2689015e4b735d41a1a7ea8c2cdb48c9b9323f880a9eb0a64efa1a3a16e74a66467f9b70f1664e93611a9b274d74c96e1729d2dda313))))
(b 74
(b 186
(b 117
(k 0x27cf24baccab214c102ba0a608a4cb2ccf238a6c6884155b011fcf29297299)
(b 125
(k 0x7982ad4ad30425f25248f2b32e4227254b8f29b)
(k 0x1863ca7497264c10d55c9462748d264b95686aae4ad1e4c10494f8f2b31665c9aa9ba19ac2b582748ab124a3414fb4c56613a79214ad2ac4fa64c128d6a7b0b3509725596a4c9828b)))
(b 111
(k 0x359566592e5197ab304a9e6a67884a9e5315e90265a842547928cf66a9d29d0ad27cf621e6d1e4c15e9726591699)
(b 110
(k 0x24b4943c694c50b13e3497a51b5c565f6858d728e4a490a34064a17a955749d23ca38799679)
(k 0x21e953c83cbfd3260af4f53549d21e4d93a26c691e48d1469d2549732d8610d50a16469e41e61e9944d315e8264f285c3d1360ab47a92a479aa4f97ab9))))
(k 0xf2ad475112d40f2ad24d665b96a50b5450d6a5f9724da626dba42d64a689967da625b8b52149b4c4493a48d4c8c337d0123aa720acb3ca8c599314154255982468491e50534536bd)))))))⟩,
⟨(b 92
(b 70
(b 87
(k 0x2f5412dcbf36cf52522830d5b8b77f9156b9b64d0bd639191f4bd0b4f346d6e6d99b0b03146a363f9deeb10d7094a3c9d6d3)
(b 111
(b 204
(k 0x8fc148fbe4f14dc3ae1f2305bcd60a9e9b658c542dcca879df0d)
(k 0x15513f8bbfcd33bceb252648ca3bdd66d8789d709415474dc50f1b1516f0d98a1e131b5c558d4fd0d7f89c09b1f185377f91a329176487b31c7f8583ecc5a6a5))
(b 105
(k 0x5b9ae7b1152b9de7911c8d33cd30b7268fa7c962749a66f0454aebd3c87d42cde46a2ec7)
(k 0xeb35d0911cd933d626b1f40774734cc945cfac70639e46b1bcae6791a238869944f47cf64f91f2a50d13435d92708f25b9f447e16839fe8ba1e08f4f3bcc7868b77e9950ebd))))
(b 105
(b 76
(k 0x1d6b73a4f927cc710f5b9de911e685aa283a36629d292a06c9)
(b 78
(k 0xce41b24b736c9f0316494a5b96c7886e188b6910c92dcd397864ce45b0dcd39f8969934f7c90b324ff35d41639de55)
(k 0xb61944d154eb4696e4f992499bc910c935830a34c92dc9126864bb4b7117649550d48ca5329ec19522919f20ff2691a37244c21ea374fcf92dcc9246c734caa83)))
(b 100
(b 134
(k 0x4f4fab51547908bc367a8d)
(k 0xbd184c705aadc9a7f36c4547f3e56a769b284841a84650d58f050a33d8de439063f96a0aa7d1958ec9026a3546508b247884adc7f364fd0445917a768d6a89fa98b1cfa1468d1f48f20ccb0b))
(b 65
(b 123
(k 0x16e7f3fc055418fab51e56e669af0527c386526ba7a9103547cfd48d3f1ecfa5490625b0b4f4cac9)
(b 99
(k 0x872848d1747d1cc652450d192018f6698867788488c87434ab1cc4e55013a1d763e9427928e91a327ea1221b47365099f9f2b7)
(k 0xaf9ea6b2a47d4240aaeb18562268ca3ea124259227e2321cff09a3e8caf93ad0d5bad42d46b558489946b48c4d1f4d32d41956e3eb250e4faf45086e43a2a9f9f211f7c9dab51f309464d93f56e83)))
(b 125
(k 0x14f4bd231313fe2a8ca0a91bd4f90fe9f9da9bba4918ab8a8837cad44e5d6859de69993092de8aa5e849f21d27b09e7f0fe830ec6b4167ea3)
(k 0xf510a3cbad0531c21aeb4157a4658e8b9b21da834f5ea47917435d2848278aa3c8c22ca0c8f079989f446d6e6585b34c9))))))
(b 100
(b 134
(b 165
k0
(b 171
(k 0xb582a362e90cf52909ea356a858f28dcc4f1046cf5234cd512162e11e6d21652f7)
(k 0x36c34f9439428a8434f99e90b1746ad4a30da3e8f251850c550620b3d3e52346b1c47e2e7b828a3ca324c9114b8ba5a8d1e61ae9)))
(b 174
(b 86
(k 0xad20d151ac8728ca3a7a979fa848f27f0bd7f8a31ac8f86a3225af9454a3569fb4f133a4a969fa8ea890d4b51947e7ac7)
(k 0x2b4b32447b21c16506a10c72c8849ecc71fccf4189f9ecdd21d1b3cc6f479726d02863ec7418ce5a96e3d8749ec7f15d1e51994244f65098e5c8d93f4831e68fb1d0e7d))
(b 124
(k 0xa324cc707d639d2419468708fbfe767ea126b93b46e4a4165a146829ff4b464f94547f8b9ee8d)
(b 179
(k 0xc73199e831bc8f0f25e8fe06541bdd8e709b293051b847d8f8c226aa27ea36135639fa6d215e6872e41fe615a9eea0a9e8ca5a8d)
(k 0x2c43e4fe16f234351f43ad4bd11aa30df0904d24d0647c1f6830d3b4a91850e3788b9851ac7)))))
(b 88
(b 105
(k 0x2b9e4d12cc7d1346116c6d33c1fc573c91715cfa678639f25713ccf41a4c6b1ee98a2e77a348f0f5325da6798e7b)
(b 99
(k 0xcab709c8d32cc12145d00a56e79344c6a11f4c5)
(b 98
(k 0x8faf4b52a421d7a6396a591343c5a27d8639b4451745915cf283)
(k 0xde8f2d41e57659a0cc90935a89a3d8c72f5093587b2cd093146515c5d4782cb1c932d48f16a5b9eaed41aac20d0e1a96e2c91721d0743cfb3bcc536996a9))))
(b 98
(b 76
(k 0x504da588fa875baf42366d1f50e84b1c16e652cd0ea32b46388fb4d094cd193f5237b90b34c0e63ec733d093693e1facf48c5745423e63a08aec7424fe83)
(k 0x419b439554853aca345c1fe7d7d8ca612b416e5119cd34190a5191a268c2b11ee6696a759b63996e282b52a4b14283f4da3096e82af45bad4f53648b96e30b1d0e0dac710ab74a4ff36d0659))
(b 86
(b 76
(k 0x1b562ab27cc71f46b046d96eb3fcf72156259982a3)
(b 60
(k 0x21dfa84a0cb531c4556a5ea1a7a86d4ecc923c8342447e76bd3656259aac1fe85438aa669ae6d8c2a9)
(k 0x632a90a27a8cc1084cf4fb7b9fe6d98a0866588a27a8c9f2ad9236966609840f931955460aa26a8c4702ea36c9214ff51b2cc110b6d956ad188dab1)))
(b 102
(k 0x11fa09064fa1d092e4b11fc1eefb2c97618a3c1c863a122799e68984193092f4da59499f4a30bd2ca12588c2419465c8de658c685)
(k 0x4fa1ca3091935563f90e1ae75954f75185ea1c8f4facc1d6ad3c86489a5e9e41fa7931a8cb55b9a21c8b2609f436843576b52c9fa658c23c80c479659fab121d46288c685))))))),
(b 196
(b 102
(b 68
(k 0x42b64b92b49b3f448e4e7e9469f08aa3caf28d0acb)
(k 0x142708724d9c4851d4116577093e429725090e4da248d2643864a4f9063596a65822b65929251a5c832d4687a5cb92d41d2759b8bd25c3a8b4c984b7))
(b 74
(b 76
(b 192
(k 0x13ee1564c710f97c2ccb)
(k 0x146115bca364a8fa8a1472558832deb1d42c2acde50c56a283a06491464f85190e9f2ad1627a144f9965a93a41d0351824aa2acc550527d5a9911258837c952f3f5555696a6393ac5))
(b 82
(k 0xe925cab28c22d32b5274870baabdfa74ab25d60a2b24924a269de4e9f091a7ca31ba3a4b91e23e2acb)
(k 0xa31c4c527c6909f41ac4ac95a459d2388825885f1dc834fa644949f6048908b27d1250d45072489f2c58a6d2752d)))
(b 123
(k 0x1270f6a32bc859565790ad92d4284f24c90a55936930921b48749c4f4154242af4b9079aa8991e48d828da449fa1123c8d28526ca12364e9f)
(b 81
(b 179
(k 0x45a34c52dc9b2d42351ecb21c46936e10a8acb2526c925b932a11326280e7aa8a1e90a79)
(b 200
(k 0xb11361b4f558a6e469c55109b2c4c24f942991a483af285891c9d73554f54deca384f542ea24906d50912708d2b71729293748c7b52d3e1eb1145d076596a85)
(b 214
(k 0xdaa1214579464e9a44950a3687a5b93650a243d98a3488a4b4c52dd42439e4a29c250a1631507284f22dd3606960a7d0a99)
(k 0x4d942710634291a3690eb110a6911a87aa28392742c79a288f9163ca7c932e4f12f5ca13aaf53ccf48cf511aa8c2dfa3d2649f9ca88a467a92b48d2552dfb71))))
(b 151
(k 0x6abc4a32e45a85794733749428aa2cfd1c2bd2468e9d26aa3e879237ea0a28c9748c235463792e3b95e44962438f64e9f)
(k 0x5e93a8708546a8c85b3c40e6f2310b559965190f1509b83842c1d3a859122a2ab2748508592a8c51a7d1a3d))))))
(b 188
(b 76
(b 179
(b 214
(k 0x47ab4a32649b27426b6bb298aa396bbcb02116a2a1)
(b 187
(k 0x2d4418756291a9e932ad28cc71422c91a8083f924993a98ebd)
(k 0xad52d0f28cfd0fd37d453d1640adcdca4f19a8509644562c17aab2c49275014a4d564bb16ca1667a26b193d50f3645931cfd2f4ff67)))
(k 0x7f27d5549ca33d43d4fe28d4f3b53e27ca3aaaa27548c56aaa4dea2ada6624f5f15185bb4c54f8629eb655555191bf45e94625abd28cfd4f837e8a9f5564e919eac7))
(b 64
(b 102
(k 0x12744c4668ea7a5e9fa4e247154cef3655c4315025ca262251a4fcf48eb4ebc9ea9393f4517e7ea66475ea285ad4cd4593a2f55)
(b 179
(k 0x91cd4c55c491d155b4e56911242946408a14c9375544c48d5541cf44693656875589127e8b211659508ad20cb52c4a11653379)
(k 0x3ba7cb52b449e26a348cb112e3f94628f551d53d89876cdd3e918859b5134f52724e9f48c3f93e91a66728315551a26ad84dc8d4fbb4cfa384fd94c53d646fd07b41a16558d65c96a7a946c7)))
(b 52
(b 70
(b 232
(k 0x28f3931ccb27283a269ac9d233f437602639fb0b04fa8a722f64651dfa156932342ca84b126c9d3f66b15)
(k 0x22a62afb674a4a963c85a2b514b5131074771285a5a63a4f6509f7ea2694d842855163c52969526287ecdcf14048fa2b51c9863a849f0ab4093e4baa42bd064fa168aa748b55))
(k 0x49cfd454c7040a85962653e35a268313948d135d561544fd4193e63a342273949d554c881a7ca349c8d33cf57e83ba7d8e0633fa2691a662a548e93f496a3280c9d0d0cfa8a6a91c56f285))
(k 0xa1234639527e8409ac7518c898aa1428556579fa5497a2b41ad2e7518c8d2e5126d1123685566e89a46857e9362f4193d58f61))))
(b 180
(b 179
(k 0x546b2a29c2234a1264851c33d43cc3a71b285a8a5090e80a0a919cab7)
(b 151
(k 0x31ec3334fc8728c202a15e9d25b9264388d1848791a852853f27)
(b 102
(k 0x13d5142dc8cb71d25096f5544c4fe0e08d4f97261a2aa305)
(k 0x2ab2742d294d53d5445ba5696a5e8ca26998ed48d674ce4f395844e53236aa259d6e998af284e11454293246a7e4e10ea11acb508d1a8c24493636942a8a7e0ac7))))
(b 192
(k 0x80c151d5552309b2349382b1cf50bd4fa0a5a9467ab9427ea26c97a7aa4ebca1611f829e52344cb093e5bce50613e7949c37d334f96e5ac14f5638b92f527584b508db085450f9bd84f29f72a64a9)
(b 176
(b 212
(k 0xcb224f52650542ef2191625a9d2b75848e9fa859ea82a462b50548e2a20a854565e79)
(b 108
(k 0x106b739427e6aaca9a791154be8a22aad3f48548d4d3ca720da91a0ce55bdc43f66e0f29f7299761)
(k 0x93a7ce913956535308509fce55ba9a3f5354bca1534c718a50ca4f229b1d48d390e54e53e9b99727b0a64a9)))
(k 0x9f4e42570ba2a2a9ca4627b3939505b0a651323a82a2a9c8794752b85a2751))))))⟩⟩⟩,
⟨⟨⟨(b 101
(b 102
(b 85
(k 0xc71f1aa519c4339631d1b480a3e5a946589cc1b56a23e7151a1cdd)
(b 166
(k 0x39d2cfd07f569fb7d0bc232fd449266337497)
(b 157
(k 0x93ab5124293c3990663d2c8710149e92998c691)
(b 94
(k 0x48cfcaecb4644c59669242f31198ba5233a2289a4b01)
(k 0x48ab4cb214a3146871ac425b66704a3690e4e9064c92610e451a4633cd0a1136b9cc9d1fd451a49117e8fc6c90bcc6d314aa4b85aa44a3374cf3d)))))
(b 94
(b 123
(k 0x2e9ec87053204ba369c2529e68906d1093e40a4a7da42799c271073448a3a4e8ba167a9fe5d4b4f679926ad)
(k 0x633cce53fc405fa72a3e123076aa7407b26c84ce2024f32d1f1194fcf68fa025d488465e299545214a5234f5e6ad03f5bf013e46b3383da05ca65885c1d1f38522438e53e51942de6a3))
(b 82
(b 123
(k 0x4fd4747d013e54f27c67)
(b 81
(k 0x1153a79b2ca505898ca553e7e2e64fb563a399ba7c9547096a31996672228ebc4232b5318dab7020bbd622e932289ba8b)
(k 0x5bbf4f322a72a6238962359e64fb544894a79882454a5268d64c93a23e913ce1216e912746b3cdaa1ca9d58ad41cd22359fa6585ad4c6b3f4cb33916a3)))
(b 70
(k 0x21d8e5a932a522c710ca2690624d2d45c4d4556a7d9de38a447998a729fa7f93218d1b63a24315067994a4b8ce45ac43945742d159f9fa524fd20e3e156fd396029d)
(k 0x15a41a749722cb71c4b108b178e1175064fa243553a5a94691)))))
(b 125
(b 102
(b 81
(k 0x122453a4db0c46d25c73022a8d0a2371348cf44de92f123e34bfc118ae0f9e6488e60af1d3a63e8b)
(k 0x3c4145364393255879b55013a51f4588b944634052947d1b3cd22d7089a02513fd16489e24cad42b8938b6ab10c6b3b9aa439d256891c7cfd3c4ff44ce939a745692297))
(b 94
(k 0xa33f5073840fd3da1274cc4fb4b5014553a349d4708de05d98c1cdb4f5291452144d3a8ba444e52940daef3)
(b 96
(k 0xff164486268a9210845727c7325c96c05fea78f6752153d3c404589a167a215e2369fa11f3f8f6751245d1cc9c8fe2b8e67d0f66d7fa0c1d5ae77a5a7d8f691)
(k 0x1de3d8ba34a0cf30853f4f3175069f2b48a90a5193e7e912bb1e2911b47d15a15a97354ea8f9d24494612ead28d227e9131fd473a4459fe6d8cf1f25a85a2681a0e269b66941a64ab))))
(b 97
(b 165
(k 0xab0c54597617689294811a45d102448b2c51f5fe832142f8f6092b16aa7541c597f97642875215074d847d013a9dcc555a74c7)
(b 123
(k 0x35a469b3fc4350a4cad41acfa3d90a8310a5b)
(b 158
(k 0x3d51bdc16a91989de4496254c5b51c34d726d23)
(b 88
(k 0x28c9ea1a62c65272ac9b0e95a9366a82ea764e559067b05b6ba42379068b)
(k 0x3d916b516c972243598a8ca1a26d0d3da7413275214db1f4d20fa8b1d4eb49e3e232892747d204853d83d9f4c51d4154ae8b2ae4283)))))
(b 105
(b 85
(b 153
(k 0x25c992ed3926cb13f42dcae628d21a53279a0c869ae9123e4b9ae868dea9)
(k 0x436a717153273d45ab54a323e85a0cb108bc2d226a946909fa3a962548911049914a4c9acdb14648974a941c744d932489525a854904b51ad065894673))
(b 157
(k 0x11d385152d49d1014549ea906f8b9121c3274750d45536c708ea95e69c9524ea2a8309cb5e1683a2e79a022173f45cf37092d42d070f63f9268ac5d6a91)
(b 181
(b 94
(k 0x3f9944f244a324c9718e799466b3f4117a3975221e9c2b1a42328de16351cbad7051a3a5ae14051f639e67b)
(k 0x3ea0c757fa744e926264933a80dd8a3dbfc5b1a506a50d691a5c46e26a784e9ed1725d37454a386a4425cfa4c8b67e9461066d18c651fc9716d22b7))
(b 165
(k 0x80a177b54d1d31c41d3ae9244f7)
(b 77
(k 0x62a764267434b731c3a9c2798de42c90a4e89a2e96b850163a6c0bb074e896c1dc24190d4cd6a91)
(k 0x79a5c3dce179a02992c49d086bcdc227a44a931c8a9228098e54c9c0f9419954b15841adcc72d9521470131cf3399d61533f40480b1cc59387ca0c752a4f543486bcceb404195324db1e866b))))))
(b 89
(k 0x32b1c7b26d0d22d09088b15ca798b741d2745ce53fd1d10c79c34f6548859374347d3d3fd0d8c8729944c92254ad516e9077729522173321d1f18cab3e4374189123a2fa12a92dc9d394835aa2af1)
(b 85
(b 157
k0
(b 153
(b 102
(k 0x20f3f45d1905d145065ab14d743449dff011fe5ac7cf3)
(k 0x11f4caec75484a524441891395214c8fab53f445dca6b88088a42b9491bcd2e5aac420e8bb94ca6b865144d7489622140a30b3e8ba42adc9122506a3))
(k 0x1aaf7384dd21c9f9ca7090ea3)))
(k 0x10b7e8ee9d13a72a4ed508772a8c2167737b1c3d9fa5b84cccc977ba4a529e21ea7b3c5c20219b67aa519cb73c50e83))))))),
(b 182
(b 159
(b 165
(k 0x4445462299a5f0b30c1169d5c94ed128c56a465394657a3e61972cb)
(k 0x97a225aa2a8b3a4ad0cf2e6164898e82a133304ece50642e2a449a216a6d4cdca63897a0d1531d533c922a723e88ac659d22559721723fac4bb6682ce6758d462acb))
(b 82
(b 108
(k 0x334fd4dce92be84a7a07946c551f4ad376599c1728b7285ccf59a46a3e8a9fa2e4cd3f52165c4419cfe8a9e245a5e0ee6b728a71ed9ab5)
(k 0x3f43a53a65922af254a71737492ab931cbd0e94c93a558e51e4fd0c782a12cd2453ebb063aec9d3c9224bd21084910a74e99d32b5))
(b 71
(b 225
(k 0x57c44e932d052f4b531d23048b2eea5cc24cf10b5e94e5c9a3150ab5397a5c98645a46fd)
(b 247
(k 0x28f0b4ac51df3114ed373a44ecc76ac25150b98a99e8493efd)
(k 0x3e6670b48d1515f4560b3b1157892265a429e85edd4cb66c24e913d72a421d3632e553669e265c448aa5684a462126b4447f4569efd)))
(b 88
k0
(b 49
(k 0x424475093396a57c84ab22d6305adcea267ac65c9a21734f20d97150b5538b12557a5cb942ae2a6797659a462568ab2d46fd16ac70b5509765789d264a725c7928562cd)
(k 0x1065d946539725aa64ab2545d9865a956669a232c9320cad2fcf2a111522d1a5092a18653c45ca0f29528cc31fdfa2e4691e59ab1))))))
(b 174
(b 212
(b 108
(k 0x57c9ca2cacf51b6458927eb4e2d5134a4793aa8b150f2ba84926c790f520e768b4695e1757f9248d0f5732ac793d4eb21057508ea7688aa84753b4dea483aaf5119f9eacd)
(b 92
(k 0x9cabc7941a849b16555506fd234116b94d98257c84156fd6089b5e9725a95564e42750af3884555b452bca760972cd)
(k 0x4fb34af3f512bb0c10834598e66a7e892e9a2348456b629468491e4ea9b1f4950e230cad2ecc715e9b36ca72ad126688aaf468ad48b2ec75044ab49238ca4f2a1)))
(b 230
(b 132
(k 0x13f90ac491061c84fd3c4c724895d04833c93f48a8428e6f9095e48a5e63a6cb9)
(k 0xcd09b9098e3a99a8907ba396246924f524448a722c59a678f27e893a249d3f4615c4752452f13f8ea56792e81be67274bd2b0b197cfc93652569c8ed4ad2f7ea7edb))
(b 206
(k 0xfd95a5e6f0ad0d48d265765992a4e9a2b92aa939e2a3893cf56b8a9a27ea5ecf1e295a7a88850ebf3d18988ae6a19665cd95478aa5f3f)
(b 200
(k 0x274b3b2a7a5d0d4d136c4ea655515e46a7a5989d266caaa8125424ed955536d713ab3c2d67a789894a52b47424acdab3128aa52d5a86cb3f)
(k 0x36c9d304bb1c4b15e41753a4db44aaa7e4899a67a644f52258acc06dc988a3499db6162db4c98e3aaf248833ac46d1d4c726461245a28d)))))
(b 178
(b 132
(k 0x10aa6ce4b52c430cb1d795a67a6cc1254910831d50a569624a9220f6579d4ad33d3775)
(b 125
(k 0x264db34c137795c9e26dce5650b195a3e9fa42bca7375041a253607ab11a4bb468c10834bd365193255a2a2344d93e41224994550ab1254eb51)
(k 0x1395987a3ab6c990b1a881d56297d443e64e978fd2c5363a95661d2c91378a8a9675605392a28d34c449637542a7c03da8a345450a75254f1588a89d53934cf14c922b5)))
(b 166
(b 179
(k 0x8b2e40755eac6a2308925d9824e8bd29c6d1d532b5050d66a234982222c12ecb51d551235325c879142428e23494f512e4994f43d485a8a3562cb15a214a71d4ad5888d29caf2b536d1)
(b 183
(k 0x16375058abb27998a126422d625d972855568ab4ba53f0b541858ae4a329cb54fdca63cf42e5fa579ca539465a9825698ed1)
(b 177
(k 0xba9d4a74fc675a417e8791a6e14f2368a96fd2e44fd625c95e4f96a2c579baa96142b12646929ea2cd1865e94e2bc1d57a3491ab129ca1a896a27ca78f88b53d72e5)
(k 0x57c2f6b129ea2baa67214ad3f31d27))))
(b 186
(b 212
(b 108
(k 0x9b1e62282a2a5aa8417d0a188f203d4db2c92728e545a344593e97956415153c83c84984a7ecb22d151453675)
(k 0x424214491c5094f9120c1559d449224af658e51d4af68a6cb51a28aa125e90a7499a829565a8712acad3441d61253a228aad48931cf2a1))
(b 230
(k 0xcb9fd1d1f52d230a75997252d625ea673d13da59a25a97305099bd67a5caf242ac6938ae10953a4f674dd5f8f87acf67f11)
(k 0x2e49fcf49113a08b8a9368d05acf4f746a14cd34c61589220a733a2245a34fd184913347534d320b982a153f4549108d5e94e5795a9b68da49e8d12e53d2ce1339)))
(k 0x544c74e4ef4141e59624ea1575655c4f92e48b4fd1d7b9e31528a16555c7cb930dee74a96156c10aaa65834f30cef336a311))))))⟩,
⟨(b 88
(b 181
(b 122
(k 0x22c22e2e529064f9262dabc1a4c644adcab)
(k 0xae4e9420794c9d5827994ead14747d86878d279abc9894294a2e1af154fc9747d4abd18665916539e62e8ca3e92a509aab51477b9423dd178f92a2861e68845db495798d2b7))
(b 170
(k 0xb8b6d492dcdf4dd554344356e629bf31)
(b 192
(k 0x80adc1e73d4554a6a846a94c53566270849f02a54e445284e1949a2f90d51ae6616b5345849addb21d4a12357b0d0bd8aa5e949428798adb08ae054a51d4146a2e6893a229c24a96f13)
(b 203
(k 0xd139c949326896ef744d0f0bd7386cca4cb7b9ae89a674129eada1a979f2949ae236271715b539169986cc55337c9965ea5e6b8c15d4b7898b727abd50cc53661b31)
(k 0xf75bd04a535d1345c45d4301384454c41556e3abcc6196e6c94e999b6c5)))))
(b 112
(b 158
(b 160
(k 0x13154459a3e8ecf41b3719ea7287a2a99a3a8ba421b35129c8b454b34ce633f0794a8d2389123f51747ca8a8f2b4cd1d3e9335503ecae8a22b6d2cd652553398a7319)
(k 0x4f65af916cdf2543e9af554344486a6283c8948b2bd2a4c8ba21a9e895074b5191156fa6681d5486a2a7c90d456336d544fb31))
(b 123
(k 0x14a7ba0c6c87bd053d4c50f3ca26b3106262aa98cf23fa8422eada19fe0d63d9a457544c5989be4751911956cfcc57b9f423ef71ecf28983da245b57a2e95)
(b 81
(b 160
(k 0x8facd1514222a50c7d75314fa4489a3dd550f0fa218b635a4e4851662a663dcfc8aaea455399fa1e4558b19)
(k 0x14f010af125f26fa5250d0ca8a2e6ba869b9a26fa5297d543d9165095131515284fd3e52d7fa326b9661edbf310d313))
(k 0x434b63fcb42a2492b8992250d4658a59cc427e973c9124cbdd13096359be286931ccaf44db22cd7a1f4992bd4e112b329c952851715103aa843aa71f1ece943cc57ba9297a262567b314af21e62fd))))
(b 100
(b 74
(b 192
(b 117
(k 0x8ca53553fc3ce2a6f92ea8a1a7fa533111a8ab6c92816d3315486d251eeaaa845c56a313)
(k 0x961b695157537d5135ca89be6b8f686d5455090d45817ca632912f5571698bfc544c5909828ab6c22d829799ea89563d886a5e9f5a9014bd8713))
(b 181
(k 0x51529c09a299bdd1336c11390e05ce999b668d2503030e57474cdee94a27410a3bcc4aa28d131533386aa5d5b689a5331)
(b 170
(k 0x49eeadb3d9e731)
(b 203
(k 0x49d823dae61337fa1ac544c9936cb6ad2a235b0c9888aab5eea49ae7fa26979a26da2c2a2f9629ee8998e6db644c53294811b2f4c893253454940c456b75189892a6297a35b6bd)
(b 214
(k 0x1e645a5e6385b22c951348962ab4df364365ceb32d43fd1f4c9e6809b6bd098b152f3e5133fcc7569861fe61c948b5044358a61cc5035784bdb27b5a8265ff255254136d7a2d)
(k 0x129a0a92db292a0c4cff40d450c556a2a5a9fa61cc4f3))))))
(b 123
(k 0x9731493224792547fa328981553f2d4fc7f1257a55a340d72d469ee448d2b321c1069f3492a4398613e8316cfaaf)
(b 81
(k 0xff154b52c47d2bc65119569b658a5e558358664593e8cab434abcb17fb15131557c89896c9f4867a06579cf4c54fd197b897b9e26b3)
(b 67
(k 0xf7799ecc32643cdb21ec95224971fd5a619eec52626f9ee196263facc5aa42499e662982589fa232b1618124c679cc4fd035319fadb48473aa2a3a5e7ec4d7a8d)
(k 0xb3314c30af6297a3d08d7c8869f48d988aa06573acc2aa34c530dee3026bcb42328d4357a5798b310f668a3224bdc7af3)))))
(b 142
(b 108
(k 0x1fa539164e87ac514e419be3c95a8d)
(k 0x1d4278ce34ad4832bcfd2a2117155e9a24c9964195e1e475274615aa84418d25aa82928275fa9f29cab19d32c509892ead0ad3ca74c32bcbd22cea1313c9d4833f51ac1))
(b 136
(k 0xfd46833c547f91675225965395a4193eb1019e5f2d496620d3158ba820ea551c49f46d3d5891f2c483464754bd253caccc7)
(b 160
(b 76
(k 0x1daaab429e32a8a345d0755aa84890c3468ba50ac495121a0a5679a9299a62257414553f47527486aa11521c7d3f485454c67ab3)
(b 64
(k 0x9ebcd168a886a7a219f465256aa3aacca12c4990ab4f4d1599825a9622c5865053148517345173f099629a25e84499cc71d48323566314a130d6319)
(k 0xc53448908b4183390719468d22192e44ac5554f51754490982a89faaaa72639e62b55529d8a991f495)))
(k 0x155062d554246a7b314649f45cd1024cc542639327927513))))))),
(b 99
(b 77
(k 0x139e446acd034a4c91ac7e8d63291a8fa942ed0a1ea551751a35936771194d942329ae4488cb2455ad4f727d1a1091199c790fc6b0dd0663087ba6468fa5e2ab2f4fc9b1e63acb)
(b 86
(k 0x4f27c8310c6712c60cce7b8f296a325a8869e51327cf7425195e9960dd8cc4cdb3acf77e83256b2f35cdb3dccb26d0663)
(k 0x890673f8f22d966033bad0632914d736cc52dc9b31a84cf0831f8ce6e99e0b55b8ba4da0ccf1ac7308a793189699)))
(b 75
(b 86
(k 0x89b25250db58a2e9897e96c2cd311342c83414f55a89e26912a53ec931a68ba4a749ee5d821ad4fd649f6a93ac638f225a5a13178c45960fdd29b)
(b 89
(k 0xb968cc43d35cda3298e4fa94bb2d47d06f4fe127698e7a99e4f8e25eaa431cf21e4833cda2928de3d93e9b)
(k 0xc69b27cb90e95c9220d15ca254a2e53e5582ace987885366f0bb48962368e27a97a7496e598fa478449ac852f4653f4c93ecd310da79a6e9528474e9424d6c31bcc73f4769d28ea0d367b)))
(b 123
(b 77
(b 81
(k 0x2128f99c3723c6f10b44d365591a4893e4c93c1e2675086e5592263)
(k 0x1324d9ac2244623a1e8ca3e27850ad4892666a4784cb4e2e4d16aa5889bb53b50cf51be167e9f62ec9b27c6b35dd70906f359565093e7107d4c922479260cb1313d36bd))
(b 89
(b 65
(k 0x1ba84a1a17070a3512328469656a232f51f0629656a388ec3156e66a5e89956469d683)
(k 0x26a3e272f4830e111a3e4196a87972ed0a50b8865587e11a6d1e4713397a5ac341e64b16c83478618f2328a31f454c53f972464de3b))
(b 71
(k 0xa90b98c733b46b0629ac173191a9906b7691282a467eaad191324697252a3c1e3150ecf5ab85aa34c53c4c610f82a26b51334a6130b465da83)
(k 0x8f932830731fca17692c6b2cc20d324693eb908ba24fe212f742c42e0ac543d06558849e4471948288a62850cfc857ba1e89a0d325980a511c25127f2a4bd16a509c24c956831c51a63))))
(b 131
(k 0x7b4d932589ac13f1f18cfe50936338f635af43c9524d9425594a8e93e833d452aaa48962508335568d5d84cc25d6b5)
(b 155
(b 111
(k 0x87a0c9f10f119563792f41a649123c4455650a5e933a41ae1223899749ec1d7254e52d85a2e28f2f0de8891e3daac73899d28d)
(b 87
(k 0xf2930794988a2e9670f384e905d419d228ae41eb13708f26b9567b092bad0f3a44e69a5a77a2e09b7a956cb4949f334e18994a8d)
(b 81
(k 0x55a1e23ddcc51ecb9232e92f40de9f7e926658f6749734712387a0e9693142e269abd49493e97a9621f291ccdd85842d1b131ee4a5c9d309)
(k 0x949ec55837aecf68898a5c9ac05d1a3d8859ed567488ebd))))
(b 171
(b 71
(k 0x55ad4f126c6e258e66e9b2479d213dac3ddba798eb4ddd243e5e62956fd1ba33a7e748f65a95635835aac733a49f23c34b9)
(b 65
(k 0x993f956bd142136dd0dcce9788e1eca107c475597e8327c11a274c942328da358e6498f2549564293eb5)
(b 77
(k 0x8f47c1ac839f99c7f3f47eade7a91c1d28d264794790d4bd6a7e93e27)
(k 0x791fd32419564fafc672cc234ba23906b91ac2d4fe0ec9f8e65c89c5b47956419114351f0f2bd3d4d90ec1f67eb528633a0c9e93))))
(b 179
(k 0x13b5e9fa470c67f2e47324c1ccde65896119565e88fd1cbd49865c45728f23a234ab318de7e8e66597213d1d0fc6f04f8e98cc53f4b91b88d18cab294a13144dae48e83)
(b 187
(k 0x11a2718c3f20cdd11e5e90674874d5d8a7e8659fa7318cbd3747eba537469bc47d7a7e8eb3f5d24f9067b)
(k 0x21a232c8de3f8d61d996b526c8924c8884c942b5224a93749b31996830b7868de4c972359061d9968f)))))))))⟩⟩,
⟨⟨(b 64
(b 166
(b 188
(k 0x36503474cb4ec81af50713e5191a3fad2fd0a32ad7a479067e95a5cc5461a66f51076788d7692e15576a0c7725cea51d8f5553d45d7da28bd27dcb27)
(b 180
(k 0x11d41498a0aaaaf4e94cc5eb0e98a7a37a1e9ca0e2fb313e50548c3a59e5cd568b27)
(k 0x28a87ac49389ba4f7d87aaad14f5031558e9ea555d21724fb44e97e88555507385b20ee933648327c20d3e46932ad938a2a14f5345071bd0f2c4a12644450a939ea8d6597b31)))
(b 160
(b 214
(k 0xef14568a2a4b9332140d390c38fa428aa1b311758fa5680c5c47dc67e883518a36192f25)
(b 82
(k 0x24d3145ccb1bc9f494b908941a1a2d8a266c3c4f4d255a1ae1065c5e829297a98946558928d)
(k 0x932ac92a1e8ba7cd923c74a5c84a1e828fd8aa2e888c32ad2144d3d93a666f126468ce1069524ca31065e9468d5588bb8d09494a3618c3364a32f52f6b)))
(b 130
(k 0x282e543c569864bc04fd11755a1e89b2c3957a6da4611a6f8999687c94e9)
(k 0x3444bda292880a4b8b41e830f45c4be82929a247a1a44956e148422e6931a340d70732c8d40e6223f07434aac84a0a354592886a152f1650748499292c7c9465a0e61a1a5692a6c97b4187b6cef))))
(b 84
(b 160
(b 82
(k 0x4b9acfd18c6f3a421e553869e55b2c1d4aa4983ba0d5686946d92e4289fe2299aa7)
(b 214
(k 0x1033fd011152108a12b34b913934a028f88a94a2e989b480aea289de34972545252e68a55)
(k 0x14511a6194e18d2e55109359fa74871a9ce914caf21c932ac5b25e4e6c817d4e2d91a55334ab0731fc9793b0ed659032d570f248b61287a3fa2a868ce0ff98c9d0945cef504e13ccda6f)))
(b 130
(k 0x3962e89a6e77a82468df4924e89a369c9d227ce92b4b92346f20ccb2164a493d449e7a4a9967e891b2cfd379d211aab7a87ec6ca129c9532d0b31)
(b 142
(k 0x5546a2a88a1286a024299e81c940ff93c9529c7892b2a4960449586559fea5a0a85a4a830f11d47dfe8999646a1a908ab124253a46d1456592a74a2a855061f31)
(b 166
(k 0xaaa4ebc9eb254cd3929d170a77a857c950133cd193d24d90e9939867093e539b262cc4494e927cea50841a7dfa70831c95b25385f5d2689d42294e93b866285)
(k 0x2f32540c496caa4c3d175040d2c3658d66ca7a8d94e4fa1a5c8beb0d79505c331)))))
(b 74
(b 142
(b 196
(k 0x623592a9932c5111aa5a1e7b92d7faaa819a4d1)
(k 0x43dee9940d2d0557b87f91b8f3dd29484b2aa830e4f0f4349ca76a3a5aff12747dff553d45124c9443d33359ee90849524f7484ad938a4bfcf723596d1))
(b 160
(k 0x252ef1c4b1264589bc4951a4b98687a825924e388a24c9ff55083659b25c4ef505652c84cc9d134251150515434de13294a26ef3fd31aa9b411a879664a41a8224eff688518de41b2cb916d6285)
(b 166
(b 82
(k 0x3a5492c449cbd2c902588b943d29554932510674874b1e49105625e93b31)
(k 0x87c9d13544995c5392c489a3aaa85e965155568eaca5a7a896e3d4944d794ce4f2524e2d8d66592e6c8d14c88f5897b31))
(k 0x63c8d43d0d1c424a4965ac4811449d0cb4e96251906d1))))
(k 0x81a62a0a9224a815053109d52531aa9fd9a2928bbfcdb20e7f99a55cc4da22eff0e134cc5134a503030e62e189a9228d050a39)))),
(b 83
(b 92
(b 63
(k 0x47ccf16507384d9214f311f36ad47b24c238921d8721388a119fa1920995c4589994699e46f)
(b 51
(b 41
(k 0x214b728416eb5a09fa769f27f8a0c7c7b8999431b5f51e1a167a5d7d8d1138791a7fd1d4f8aa667ea4e2ab1301132d04d349cfd9191947c8cc9cf94352311b4776893c7d0f434cf39cfd6366e6d)
(k 0x11a5919436b3cf30491c8525b836508f621a7b3e5154dc3e1e68aacea39944e630655b91a464b514749d5f506322ca344db3cda13))
(k 0x3ac928d589370a8c4e6e75a832353d0d3e40e4da5b8aa2485bbdcc944c89876769b45519d7cca5485c0ecca2cd1c08d8984e6d358f616e899b47b32952b5)))
(b 94
(k 0xb741cfb36c85051358be30ac4d1057cd7191dd866c9c222f193291a49)
(b 98
(k 0xb3393fc853ac652447911f7b8da489a211a57249c2124f32701e64751235eed30239b4b207baec667945cca378eeb7)
(k 0x428e26d1dd6213a34b70b2678e2378851c56e3a81c8cc450f4e11bccf3691a49c49244b735cf708ca369e8aa7e93b24d3384a2a9))))
(b 163
(b 111
(k 0x384fb3da949308fbac8d42cc60ca273d99e99)
(b 181
(k 0x4fc2173f98a2e96a675f5dcfb33c42e7e6ea2a498f653d9f4713f33cbe469262dee126c266eea793670cfccf2bc9d1f)
(b 174
(k 0x4bd2751c4b62aa395551c8d1ee4f5159c262658aa2299bcc4d94a3ca8e4ca1a97b3c2662e489f6588db44d4a3c89da94d95ec15ebf114bc7751e633f)
(b 146
(k 0xca992fca12342d73f989de8fc547b17e2949b27ea89a2a102a90ca1418f744cca3583cd9cbe992b8f727)
(k 0xcfa3c5420e772343490ccc22a83264ae498f72715f888bb8ccb393889e751533c9359e771f17e9f8651d475a7e8f8f2992627da3683a84ae05f4d943273ed9e798f6d1)))))
(b 143
(b 131
(k 0xa1378f61d8c61393633d1c4ca32919664892750a1a472a46b12727a1a91a32359525f)
(k 0x28f0b0e14651a3da3e689b2296c69322fc9c8f04c9948d89a1f5f1863c82350b25142549326f7b89968d1caf2311a1acfd635773848e278f2478899ace14cd17436be15c8d1e68eed))
(b 103
(b 155
(k 0x31a646f20cb50c98c9c25aa347b)
(b 179
(k 0x1b63eb53cd113f4a111f1e58d42a227ea328d056d1d113f51a6f49c1bcbea3942142b73c80cd197b91c794695cbf)
(k 0x6f07b234de1ee16f41bdd1a7096a799bc8e0c96ca64a1059194777ba34752947ba32569e4af23)))
(b 63
(b 131
(k 0x2cf19494bf3eceb42c1e5424d94a0fe3cc94a3bdd233cd132953224e6b42ca11e4a508fa657650bdece5ac550d0d63c94a1e50d859276896b3f)
(b 203
(k 0xe1918f222637b84d71ac919e4d13953257434b324c67)
(k 0x508ee3d87b083a58f28fa64f32a41a6a12ecb17ba26549b64d94b672bc8c8f9e6379423c8ce4983cbdd0b16787883464ba79b1a1070f358ef34d193ca6493384ae5ac550d)))
(k 0x4685ea396a671fc8f11e239a28c96a9b85095cb50ae318ce119275f23e2aa7868a6c4f294791fca9264a3ad49167cbc77))))))⟩,
⟨(b 178
(b 113
(b 100
(k 0x121282baa163a9212a5c27e88d8f47568cc42765e9889a1fb6386846bf49539487a4a822cca921e4325)
(b 112
(k 0x26a0d2aaf394a929c2549a70a4280a162a5a28b)
(k 0x1474ea16b2a4f254c4e118441817d166f16c8329c95549324b847d97253bcd110677a1e7e9a29a9dce708bb3a7a8c9a3314ea14116cb5495a4cb34b3)))
(b 121
(b 107
(b 102
(k 0x13943d2747c5246b429b652c9521147879ae70d040b45d2b91d51d494354d229b60d62bcfed23491f43e8331)
(k 0x151529d5013847092a80a3e87a4443d2ae532c8090242cd1404cba8bf4294d660966c7))
(k 0xcb1ec1c2a528cea65ab4a7254a91525388a808d24a9023dadc4a865a830f4fcef39c7b47d22859b69294a80acc174497e9164a852a34b3174cb1255266855b2ca52b47b22c953a9cab1))
(b 125
(k 0x5494622d4e851d4c12ccad334235491d5396b93160a4292966ab)
(b 101
(k 0x36982c7244e522cad2c412e528f66280a1e43d014f522b31c2269a2488834855e7e90e09b313450f72a16b7)
(k 0x25c8b28cb131c256d2a08ab4883dcc54ab313185a0292919304ea70851b053a4a8b3095a19fab757899254c11ecaf2c420d6eb349516ad)))))
(b 166
(b 188
(b 113
(k 0x55485394c52c49d12e28efd20ce94ea7a628526cb472c4d54c53d3a527119a3a4f55549b4419529e8ea1d4c5214e1aa86b455caa5)
(k 0x1b4a52c40ea6d1c235a94a73f4554923a9e58aad22cab15e1626d36d4e49862bf55a74b0431e32609fa53847d16a93f44f63aa3a950b57853916a93f50b1d562c3))
(b 196
(k 0x52ae429ca95b94a49ca9445152dca75cb44ad3047907b57853c7523455271ed6e31ca95cb84b10af9396228cad5b9520a957a9f113950d43d72e925e53845573677ea1e61aa70b)
(k 0x16758c65274550b1495851d58a3e91816f35536ceb0a64b18ca0a05cc9d525194f494d5a22931f85c3d21)))
(b 176
(b 136
(k 0x262af53552c329261a62829cab142c0f3579b632919cab7)
(k 0x1b50d48cf34850b214a74143694e58952b6a42e5059b466aae8dab2a362e31b15f3550d1128f6d8c89aba4d1254b35b55da088adb61731))
(b 174
(b 196
(k 0x79aaac0a4abcaa290a8abaada1734533c43572f35467aa508cdd4f65c8ad15e4a8fadf35c1f6da4aa7b19415e6b70b16083dadcc3569960eaa53f572cd2eaa895e8a94edb)
(k 0xd72c4db485393344bd825b922829192ddae6fd04d10c597c9551))
(b 136
k0
(b 188
(k 0x10d1fa729728ca1a67aea9ecc5a3504e71218098686b6cef)
(b 182
(b 196
(b 204
(k 0x1733554ca74ccf31168c98f0d3a4db4542be6759d535e63268bf4cb)
(k 0x2548b434db16efd3a4cd02ade771594e94bd67a389e9e7755e46d574910cf61aba5badecd9a9b71932c414e5cda1a21b339e9d2097799d28aa2d093f5055b8b1cf59a27ab36d99769))
(k 0x1b7414f505344ef58539))
(k 0x16f0d2442bca72b60286b6c203558c90e70996ef10d7099a6d9d2575415d4f38c99731)))))))),
⟨(b 187
(b 176
(k 0x4a42a3277ba5216f11495d6a136c10a5758a827da4a689da162774395e9b23c4ed273defaa09b608e8d2d46520c79041c7c9a4695caf75a6426dea7d922a4a52242fb2bdee5b9b6a9)
(b 166
(k 0x1f6a1265172a254932578939f6a1294c93449ba4e9923caf3f2aa7ba5a92a727da2f1f29652a7e4caa27b01bd9299be9f65295e509bac5092aeceb4c9368b94a132bd2a4776482a4fecc8cdf68d)
(k 0x37bac3dd1a9fa3e92c64f32a211b4f9295e9fa5a2353f47d45345f64b5e71113194a366899275a5a7ba4b0d11a0af3f1ed1f3842d54a549368d6982b2779f8f6f9544c593846a94912849b325f717)))
(b 163
(b 185
(k 0xaaa7b1741d1b13188bac5296a5491afb0d17f9f68d8912347b194d18ba0f27)
(b 203
(k 0x8bcc4fb41c4c6167dc85290a97da2e94a8270c643de2283a16968a52aaf74a4ff3962f27)
(k 0x93b850d475191528b898a5b0b45d87a584dac67214b3d4c6368d0ff96a5290a368ba869d84195a49932572a47b93a5f512368ba5a6d9eea881fcaea57d85454a96c2cff3ed1b2ab1741e4ec5)))
(b 155
(b 175
(k 0x16e9145c4fd6ea5a8f313fd2535c85a8e97a3e28a9996b250f)
(k 0x24f0b15145ee67ea5e8794f36d0745e4eff50d112862730b4954143cf53ec3d4fe8fa796a27aff43ebe1933d9b8d742d0f45cfb23e7f19))
(b 107
(k 0xa90224eea9264a593a368ba8264b94fb4650b1fe93a9292a429e9ae6d9d68d91f8ca16f51ee6c8ca6b854b0cd97f9d60db93aa4993247f1b491284b73ad068cc746196f0d)
(b 203
(b 83
(k 0x2c4e52a4b507fb964e555494a4d7395174c4eb43d073dee71d16b192f41dd3d4b69e5a97aa3888a8f3116b2d4a5a70d)
(k 0x5cce550d2942d17137a4ab6728c52e4cb7f8f6949d71d4bc2dee6d687b324b92a493a1c3411b1f85a4283a2e88820caeff365374a4eb284931ee3a34cc92d555364f78691d50d5f3ee3267))
(b 83
(b 211
(k 0x92b1284bd194711f4bb2442c51a328be4dd7a9910745cc172a32868be3ea9423adb4651728a1e728bea9)
(k 0x10f444dd08fbde4f1d08fc75ff371fe8ea6e79c643cd1f98a2e87a5a1e9524b50f46da6929930d))
(k 0x86ae427234e528487a4a8fa2e5be3a7e9f697a6e85a0e11a912a4a18695c7fb227aa1a7ea5e6f))))))),
(b 182
(b 82
(k 0xab057c86a232ca75aa84b91225a8fd2353ebb04f91b213bcfdbc83d29ce94bc9f0b935b357598a9219cfd444b5454f2b1053ad4e990857972e97ea2a9d)
(b 225
(k 0x46a9ca3304bb2424592e66ac4484f666a3e31cb51eccb334fd47ce93c916a116a8a9062ca7429d6a91)
(k 0xb32ad2722ccb3f4c13a45d96a65a84468f2b113e5aa929d1223d94e65a4e4c5fa6387ed2537484ab93a91a1b3d222849d27e9969ecc7526f)))
(b 186
(b 202
(b 110
(k 0x2d51f3b52728cb913e27e6b489124d92e339731133c5592e4f9124e8539fcd3225224dc24c73028f8f22f2a722cbd9f99f15)
(k 0x173451eca329c29caa55a62188a73c95a45a34d3046a456a5f9729d0bd829724693e63a2a5e50a9f9229b))
(b 212
(k 0x1d41fc311148d4c6f2854bcc126226693de5312250a16b092b50531cbd248a7454ab2b4b15041fca75a97e58c14f2a1020cc50a248de11258cc479124b96594348da297a7e9b)
(b 132
(k 0x429244fcf2309164b87b2e48d3dd0ab1244c111158d1a9fa3eb0a2aa111a57ad253a82b095a9b)
(k 0x584285ee7499e8a87ba84b326e7e65de4b90bd4693657972262b54e9222e4f7235622747b414cf48d41c584193e7bac4ab30448d435894eb532ef285))))
(b 196
(b 179
(k 0x93ae4bd046ac4912149d53a8e284c122cb34bd7a8ead4fd151848bd29e22a3a7e8ea4e214bb22255aceca444bb2cd4749c919ebdc162a72bcb52cc865c871306aa0eab1304692ecb942922cb)
(k 0x3f52f42ad62d4fd8fa7f090b9429ee9f96a6dc7555021e574f157233b54b7e9d29ea7e02ea148d4f95abb13d1bd3e9b2d4a7071a2912aaacaa10a89d53e4b9424dabab166c44c7))
(k 0x6ac7d113052b4748faaa4195a5ea46a899674cbd2712386b1c9ba4686bf44593a0f2bd22c9d2453d2e48d5a86da9c3fe3e97af4b9688508d218d4491055e04f2489371f2e59715))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x20040040180002000002000000000000000000000, 0x40000000000000000000000000000002001a0040200009000000000000000000000000) ∧
ClosedState 279 (0x30040040180040000000000000000000000000000, 0x40000000000000000000000000001004001a4050002000000000000000000000000000)) ∧
(ClosedState 279 (0x20040040190000200000000000000000000000000, 0x40000000000000000000000000000000001a0040022800000004000000000000000000) ∧
ClosedState 279 (0x2020040040180000000000000000000000000000000, 0x40000000000000000000000000001084001a4050842008401000000000000000000000))) ∧
((ClosedState 279 (0x20040040190000000000000000000000000000000, 0x40000000000000000000000000000000001a004022aa00000000000000000000000000) ∧
ClosedState 279 (0x130040040180000000000000000000000000000000, 0x40000000000000000000000000000004001a0050002000000000000000000000000000)) ∧
(ClosedState 279 (0x20040040190200000000000000000000000000000, 0x40000000000000000000000000000000001a0040022a40000000000000000000000000) ∧
ClosedState 279 (0x20040040180002800000000000000000000000000, 0x40000000000000000000000000000000001a0040000001002000000000000000000000)))) ∧
(((ClosedState 279 (0x4000000000020040040180002000004000000000000000000000, 0x40000000000000000000000000000000801a0040000801002004000000000000000000) ∧
ClosedState 279 (0x520040040180000000000000000000000000000000, 0x40000000000000000000000000000104001a0050002000000000000000000000000000)) ∧
(ClosedState 279 (0x20040040180002000100004000000000000000000, 0x40000000000000000000000000000000801a0040000811002000000000000000000000) ∧
ClosedState 279 (0x400020040044180000000000000000000000000000000, 0x40000000000000000000000000001104001a0050002000000000000000000000000000))) ∧
((ClosedState 279 (0x2000000000000020040040180002000000000000000020000000000, 0x40000000000000000040000000000000801a0040000801002004008000000000000000) ∧
ClosedState 279 (0x120040440180000000000000000000000000000000, 0x40000000000000000000000000004104001a0050002000000000000000000000000000)) ∧
(ClosedState 279 (0x200000020040040180002001000000000000000000000000, 0x40000000000000000000000000080002001a0040000008000000000000000000000000) ∧
(ClosedState 279 (0x20040040180002008002000000000000000000000, 0x40000000000000000000000000000000001a0040000001000000000000000000000000) ∧
ClosedState 279 (0x20240040180002001000000000000000000000000, 0x40000000000000000000000000000000001a0040000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 111
(b 108
(b 92
(k 0x439646b1845f2a47584e3d8be552dc18d1a3796e308f6339062fa147a8230eb46a3e3dceb42e1e478aa7e2ac4b768ef34d4142df20b30f1ecf32350e6d)
(k 0x5063e8798a43c7931467538f66d1925584189a2c9154e528f6850590ff8fa266d1546120d52758a2528f67503f4290621e491dc833ac4d18c7b558ce358851249d9ec835283b88d0f1046b20d528d))
(b 81
(k 0x264bea72946f1dcab0634c8a39bd1af90a5264deed018e2aa53ec7f3bc594680c7158f97d2f474ef3d532cf)
(b 180
(b 92
(k 0x11aa5a1c670cf469f2868db0b3b4469f28f8be339dad32221346d5b91a32a469e9ca698c25290a3c50d6486d325fe57d3f51d23043adcca429f248cedef15)
(k 0x22a7d194931b4872acbb0928d0c55590e3d95a46a44288fa249921c88fc54da282871bcfb488c22265105d1aa910a3d8438ee431bc7f1ac671ed1aa5))
(b 63
(k 0x62a9c931445d21c85037b148733e8ea90d33da9411322cfd1f439e66284e33862d1df208f474d46747d0f3ce2a27209c9318e8e3fabeb5c54f947447d770b3bd9e99)
(b 102
k0
(b 54
(k 0x1251aab2dc22aab46a9411f44557153d42357c8e679222ec65439da990f92b56e469761ec79324913055611aab52855ced233b4628f6f919c3d8b28733c1f26f238ce67ab53347)
(k 0x52a9c1946d4398a7699e99)))))))
(b 105
(b 131
(b 160
(k 0x68a848d03bcc23c97d769945ca5)
(k 0x75a64f24936c891b417d3244a3a7da2e26c6b2449917c369e64f1929426c831b46b05d12898f20c46d9d689924d7184791b53252c2c44c89379264c9423c95252922d1))
(b 163
(b 189
(b 59
(k 0x2349925a790ab3c93641c651f0c1a8a3e0b98a132c1235395151f9f88d29483284a94e4de8cbdc284f223f314b4ef5051354532093591f4412a54152b841e5324994a54942d1)
(k 0x235ba7f2ad194fc770792f8663b9ec44dc28c88a0991244e2f05c4746852b84db1c28aa2ef7629a26f))
(k 0x42c5fa1688a3a1eeaca64a1344ae834640de997b8f2509a2838f68cac43de7e628d668a3e3d91a8cc5c4683d9e48d45cb1316160de8d08d60aaa48e7e3795d331ed197b83db0da347))
(b 155
(k 0x7aa65253248908d374ab4fe4a889ea6b1fe7ea168886489d671fe8e3253d3fc15e5f1948e4e791ea2332f07b5bc4cdd93a1ae1)
(b 179
(b 59
(b 181
(k 0x9397c0b7269e5569fd1c835ad2f)
(k 0x26a64a11ac8d0834c9425296259d1a1264c934f359cf30b15f97ace4884c97e7ee10419cef68e94b49ecea183ca64731d44b2ad1daa99158d2710f444be7e91b67378264de5097e7ef7))
(k 0xbe9320d1d1ace14644ecfd49d4712ef69182364ea3bdd13b3a320928d978fd17c7bc9c124f219d1d5647))
(b 187
(b 59
(k 0x1424ca32939e4831d6a5906a0a067da4e9c8bd93d636453b1476e9562fa236b37893a34c93ecc320e7e0deab20e32f704da0c795f952d1)
(k 0x5f3c9bcd123218a58a32792344dcdd628962f8e63dbdcf3379a247))
(k 0xa13847b344559bc42c9e1da321f9c2688d6418f20b866138de5588d1e4e1344672bcfcdd))))))
(b 81
(b 183
(b 125
(k 0x4c97c9b285233e43a9dcbf0b15386154976649722f92210ab15095c092511b4c92446b18c5754942af)
(b 160
(b 107
(k 0xa72a4ab294332ec7d244a1)
(b 131
(k 0xa1)
(b 163
(k 0x53ced2751d4b0cc9eaa2a5a469ca8e57)
(k 0xb916253952670cd19284ab06631820a329929ca149c2658a4694a50dac7da4ed2af73f2b8ef2302e9654e1987e3190a1395c8c69909ea7284ce17285174a91f4911d48d284af15))))
(k 0xbebb4c942570db2b91a9f8661f899678c65f9562a55e6b0ba6e94e318a957a7f191dcf9099358ee5f88e264bf29c6294e4d91a5095e2a262f37c9136782ea655f0b)))
(b 159
(b 113
(k 0x3aced33caf04c9acfe6895e65992ff058c55b65b993192ceceadeb1afe08e6b32dda9f8ee709a214ad167868a949957c4ce5)
(k 0x8f94e4733c3399e48c658ee7695e67c4ece7308c29cce919da7299e14e672bccf89cfc42cde3b850b459e4c94e8ccbc2e9425f94e3b95eab))
(b 177
(b 163
(k 0x24e59aa4d1264bb23c297297ba5a8bbcc3388e3ba3493848cfd51859ca9e9b691898a65513bdc216e2fa76a3a6491234a12a5ee2c4a7244a16589b284b72a491295a257)
(b 203
(k 0x53a3d473b42ed32529425c95cab06f559dcaf)
(b 179
(k 0x1eea11068e573b45d0fcaf1ace12fc6723c3154e379425f8c6152c5284cb2b97c3dcaf18c8eab0b1759fe72ace56c2a51f4308f3749deeb9)
(k 0x172a7abc344775f88e629c20de470a1689325d9527095ce68c837a3247559972319c75a1693a32a3847c2c6715c770ef47385675ca46ed))))
(b 165
(b 187
(k 0x2ac2ba3e5ed675accf8abdd1b0e6d115b238bf194bd07)
(b 179
(k 0x56ceb50d131d6899567f8eb44d672acb9a3a6f0b08d97572319da578af1909bd471ab384ca86b94797356c6759cb9ace4ca6e5733cbe31ab99cd672ae8ef7)
(k 0x62a3edd24ecf1dc1e63e93a5e2deb98ca66ed)))
(k 0x49ca967a8e22685c9d1751df244cc91e427f4b485254e54133e2649e1e81a3ef79182ba1647e94f905f7f9f218a5f4bd3f85e347fd1e2ad9)))))
(b 87
(b 101
(k 0x3d42adfa65a3a1fafb3acae9f9b323394dd2e4276f7799723389e22317134b12b8f3151677ba326c9c2f9)
(b 92
(k 0x174ed0f68b8d67c8ce2e47b15cbe1ef1338994b1066b3a5e259da6ea7e18b0b7c9bc1bc7b238ae2ecf915c6d34c9a79)
(k 0x2a5aeb91e457088b2c9b588e2329d4a50797e9ecd9246529fa9d9623b9b27a87b1acb92c4e132d366f)))
(b 141
(b 108
(k 0xae3cc5447e4633bdc64a469fa3e0871d11cf99389188f1f2342317cf343e2a87)
(b 102
(k 0x3262ab5c954723ef70668e8d66e8ae3b99e919f20aeb77089fc74af3e5ef27)
(b 114
(k 0x7123a348917c449c243a6c6b9fe5b85d2dc797ba843e4de3f8f22b88ec8d3f3e5ee1ad0e0798a9ee7c95cf32267bb3cbe99)
(k 0x22692956529ac79224a726cfb1c42494a48a263ed31389130b03e64e6b4c912529e6f7))))
(b 159
(b 63
(k 0x3cc44cb98794e799c3150a761926671ec4fcde498f6770e51bd323c9825294e29cb926cd75483da84b9114a52149926d6287262689fe6b9b648a1a8994a26d3d1ac24b441f76bb7a3e0fc6552cf)
(b 69
(k 0x1274ca34894d4b906f5c90e46aa4ab087879865ca7e3c84726c77294a900c49b314c95252a1d1ab1)
(k 0x444d10ed354f50b1e4cb5640ab46b2c6f2e6220c9428927ea34a92e50e3dac4e12265487fa263ca34cf92889aa5c21ff3f2ac7b2e4eb2859727)))
(b 165
(b 63
(k 0x10b10d61982539e64c9528708fac4ae799328c8f6186b13cd0f230f26098a5c9120a3c65ae23f517bae4c53cd53150a3c64e53ed0d48d52758f27ba16cf)
(b 75
(k 0x15e7b90e37a96a9135351e4d142c1e646378919ee8d145070865c9bd0eb1)
(k 0x9ac54ed1672a62a9bc9d0d0bc24b152bce24385cc54ed2be4e97d7c1c50e67952464af33e4e68c741bd328a836c85468df5f43956b1)))
(b 108
(k 0x36a1cbf1e4a1314b9142629726f03ae9eafa1e4a5cace859ee7c8ab19224952872e67e8d)
(k 0x8710d4a57234891364698a428e23caecb91927da4a68864a346f8b82958ae11accb35c8710e8d2e64ea9))))))))),
(b 179
(b 85
(b 196
(b 82
(k 0x8325caf2a4932d4a30891e556549464cacaf3)
(b 181
(k 0x2a49981acae349cf116379aca9c90e2b67e7cd1ce7)
(b 71
(k 0xb39663ca46ad28e4395211a9155972bd054ab45fb39f25cc9c419be5e90eaf962579c647972fd)
(k 0xb29d57d0f4cd5b4f32a4569660e6ad28cea1faad4c90e0f244d44cf3154750972142893cca92cc5b55106488ea789be5a97251857a64a128d973f))))
(b 188
(b 99
(k 0x62bbcb123446a14a928442a52aaa7a79)
(b 102
(k 0x23cff43d0d28486942778b2d7384284c68d)
(k 0x8795e5c96a992cc879664983fd066119a3a9e45954d3aaaa7095532ad0e2419fa668b26a97a588b13f4cd9fe89ad236964cd20d1aab10f554da6b9fea1)))
(b 180
(k 0x15d91afac2cec50a3f552228fa76a9a3a93cf4559423fd0f3ce8f29)
(b 190
(k 0x1e546b1284592642655a5582f4b2795090a5494751384a9a228ea4e70a8eef)
(k 0x287275c5374741fa9947527a89631342c15299a8cf467942b88a1589de93ce489a1e9c82f61658cdd3d28c2f66f0f8f87ec4d5d4fd0f91903134c12864f41)))))
(b 105
(b 181
(k 0xaec3d4d264ef40d1312387a16869e25b8f294d043a83c98aab4fe8e91aba739e331075a39e26687e94249224185de2da8e51d27249d55628e5f5c541535290a37ed94f325)
(b 71
(k 0x49d2e5f08d55932fd2bd05)
(k 0x505393fd4d0898992f2545ca5cc4249523a9423bd2220c9125c754482aa45322cefd3c5534f43a98a4cc95273cd541118796640946469226ba189925d033fc2d659272cc914c5e33f)))
(b 117
(b 103
(k 0xc6ef1e46f28492a3e5912e4191e079b2c95395451a5c9244951a40a468f9464b9225f)
(k 0x12e5920c871264893241a1a4baa406d43a0d6e3fcf12dd2e0be871bc2ca4c630ae23a3281a62833ca84435024896e05b31d7525214f2a3))
(b 125
(k 0x11a48aa410a834cabc4fdfe428a39d493c65034f4f2a311e7f906404ff43d515099a3c50957842892ff1e5195197297)
(b 113
(k 0x47aa4fd2c4972cc3bc594691211927924ef4792eab)
(k 0x3f5192ba8c285e27eabc28dfa8c9e257aac51871a4e359064b559fe9e95e20ca92cca10b526a2e3891e4450949cbe4446347cdf4252741aade293))))))
(b 189
(b 151
(b 97
(k 0x22e9e954992342a2c594a3e8991a08558d351387a2c4ca2e49912cd112428de5091a9198a2150147c8d4cbfc2fb314d5514a61eaaa7aa0a0679)
(k 0x23ea30a6c3cff25d5e6f97e3ca2c51916508f278a4c22e2245d1328d1a12ea1264a928e1ebd))
(b 107
(b 130
(k 0x174711653e85204912a41d53e4892f3330425cea328ba3b88e1fe451750699)
(b 123
(k 0x16f1741912a12646b037305b2931cc2650644a7cb9)
(b 165
(k 0x1169896e328924c8a22ea62a1f477f9de83)
(k 0x1253e2ca14812665b9168910f3fdd299049368b2a13bcab0b7989de3154d4f529505133be8e78a443be7a2449722c2266648a0eaa4c88ba44973a6c6558ad21e8b32c911cd3d2ae8ea9))))
(b 85
(b 165
(k 0x10115f2c4ef8ea8d4f10f9aa265cb8c236a323)
(k 0x7ca84a310f98a2e9c9de9125c38d72438491652520c995090f45dd2a90831e532589560e39aa9e919e4834f952246e94b892aac991e443e4692a26a7a7d1acd))
(b 74
(b 239
(k 0x89a53473fc2ad26518854f972c70929e53e5c95a7fbf41192ba5c77569725889ac3d0b4c51302cd0c76971dd3ecd)
(b 130
(k 0x8d2e4970991dc979fa1ead2c42863b3a52e24ae348d09469622ab254d43f90f0f48cf29f)
(k 0x17c8724c1ed8ea35850f25cad3c4a9079639465495a9f972499394c4a94bbfc11b43ba982988ff214c12851220dde5882ab1d92a82c74a50f2b4f2ab)))
(b 130
(k 0x992b493244b12ac812a4b90bd5587912477568e65c8e34253e8d)
(k 0x45d0f44c379264b956126e325ca31dccb1ce8e74aa424ae355a121e54656bf44b946142975e8a8c5d2544c5f4f52607b429e4a14f972c7))))))
(b 199
(b 188
(b 165
(b 107
(k 0x13ed91334f99a4595650a0cb9)
(b 85
(k 0xbd08ea0d353a4ae3b90e37c8c8fa1ee3096748e6439de50a8cb9)
(k 0x19aad21ca10857f91a8ca1aa31068691a2348720c6f7f84cc048d54485554870a380aa28f90e719d4c53ca7c4d4a3c390606f8491a9f28c3be46832e4eaab)))
(b 130
(k 0x2248f1ae77a1e971e41fe75429014488a5ca7c44e4687aa48e9de8993587a12aea62574f2991237fa2687a7627e1217a4f96479224ad2666a8d)
(k 0x2cb09475133fc4267a7f891c4d03434ff4750f4a6c621b3d40d0943d294668e23f03434ef44d01aaaa479)))
(b 196
(b 181
(k 0x33532f319b75535351323c99b5d0a6ce622b7a6a2dab759d4da3a670f)
(b 82
(k 0xf348c1e703a8ad2baa731d0cdbaa723aa06a6a6a94c450d045a24b18e9fe8fae25c65231ef35d66b0f)
(b 214
(k 0x1e7334a4286a24c923112a5034150d1e6b4aea9c83f53e5694254a243f4f29928ea31d081a0d35448819e4614c9231f)
(b 203
(k 0x42cff58c87b94f11e408385db63a87a6a84a1af30f34caeaae91a48952cd)
(k 0x91bfc106ab25d1246866ce5323c899075509e6599e4cd2a7024324429e5bc3e526696957539546220cd9dc3cfd5acff91a1a6f)))))
(b 156
(k 0x8ca3b391568cabb0f3f427f234f59ab1aaa7e8fd2348ea8e5eb36a3130ab9c855bf51dae9c329)
(b 108
(k 0x1fad7b4c4c1d50a1ea1646888cad1348dff391e4f31813ca827fad3291392a8f25b9e66683fa731db090acfa6a0ab2e96f354e51f0a13c9123aca6e2464b744ccd48c8e9e69aa16830f)
(b 92
(b 212
(k 0x4f88aff2346f1cc65083898ca23a8351ca9394fd3ce1e949c255059879ca5a8de15550a0cad334ca70adc43dca9faaa66a16819e425d237f860d361e30546089165fe750b4653cd5e85)
(k 0x15d8ec3d554f5351392dccd85a26428f29a91a28f1d215232dc51e3b134d61e949c341))
(b 84
(b 212
(k 0x45abcb924cff3c4cd1e4b728405a97419526aab42b483a38837ea6a2d9e26a8834753535516ab2062ca1689a468784b9d4932e4f34291a9f)
(k 0xa3a9a6ac3d3d4252b4d48e86cc7d1d41a7e8c89f749aa9a84f956852de1f41))
(k 0x3cd0f214b74f53540d291fa849352aca12de1e81a1751)))))))
(b 169
(b 180
(k 0x49add3d56c9f90e37996b513ec5077c25479ea1eaaaa4246ba4295220d3248cab2a51acd050a7cab6c9265c97a0ff9aa7a832d63ec7)
(b 190
(k 0x17150450aa4264f26082f4933cd45425cb1c4c9e2559715048ed44f2f3)
(k 0x12b31cf3a0a3b0b3fc4c99a879224496279cd418a79a3ac63a9fe13ec52f4b9638892448d2655d4259a2ac99151466168fa4679435e731)))
(b 174
(b 196
(k 0x3cd334a4fd54539335554447999a122cd04ca4edaf328d399f819532f324539aac74ba9335a4c762a7a132c7334f3234afa8cac9c9320ab9e6ca93799fa63849bcca11ed6e5550f5d58b19)
(b 190
(k 0xff2644c81265da8a84f2c72721473ca86a2a0bf43162e91)
(k 0xb12bc264cd4e4b13ce329ea26a8879ade2e7eccca884cc36823ca86224ff5c5419c962244994e48d3367b1f055a44a1a3a729e88cb150d334b74f68215e4c924752848d1e6a32b)))
(k 0x81a8e87a0244dfb1f0a8d1c854e62662a1f234ac156aac95fa8b9d279c342a69e5596e3c845a8c9f25d392a50a66851c05473a5353ccc545eab1d))))))⟩,
⟨(b 96
(b 122
(b 102
(k 0x20c893a41d2ff2a8fa9929c0ab19434de5d)
(b 165
(k 0x8ca52aa95f48c3d7fc94db41d213bc32a323e8ba22a674650d379ff31)
(k 0x10145442e4281a62979aa7499455174950571ecfa22a2a538de44902288988f53d4a4ba48ce33b56140d19092915fe8ca8c3cc54aa83)))
(b 77
(k 0x4c616839f68992a5d114b50ae33a7223731494ff4a5077e9b42d0f5211947d)
(k 0xa92c426d215f93248d5212f7aa46bf7ea7e4895c930674a926549024c87ca0cfd264e90f4932a57f1f1465881cd2aa73f46f338a75492301)))
(b 85
(b 102
(k 0xfd0e449294893fc1d2d92b857314611b4de6ba64910e35a8de2d62a7692e930ba4a96aa7)
(b 88
(k 0x651e56e5708d9e5767683caeced96a726ba2e5ea64512d45d0519e6323296a74a0e1e4b51747d9fa4c4045d4d8da3c96aa70fe718ae288e315e32145ea7b)
(b 81
(b 92
(k 0x62bb4e31ac4547cf53cd150c599a4279afd3f29c1965e2a88e99642208e66d92a9f87faddd257)
(k 0xed48c894558a6f1e47d26c3154a4ba2a5183c9d2bb1f441314a52c49f2b97e8102ba256e5282bc8d2a5a8f2a7))
(b 67
(k 0xca971c25ea94b52fca72c46d22a3682d4971717ce9329aa2e9fa990e179a3e9f8f69292d1ec6f2c6023584baddd29b0c58aa668fa1a3acfd97a3a74a7e95)
(b 90
k0
(b 53
(k 0x2f8a89e52146d253d49a992949b40476ba453936b114ea321ab7862c3501518ee216797187bbf51954d3d4bc3f66277a2f0d8a86f1e4e92d4a33d646f3)
(k 0x11740aed1b12e4d94e36adc0daf73c9c24b88a4d847e16f745d0d329ae99)))))))
(b 206
(b 102
(k 0x184890615ba96528729327c5125ca70732e912a587218a2ba0c892aa644193f5a9326b9960aaf353a4414e915a9964b93e7492a7b89320c8925dfe69)
(b 90
(k 0xeb15d634fd1f3142de3e4b50346d190e33d98b0b979562f87948ceb8aa0c8f8be8d8d253a44195192050d2b8de0631bd7a792949f19d322f94e10b70adc5f076ade162f9e4f6c7)
(b 88
(k 0x339fc5d6e02bcfe2e29174310e5328d88cadcf67d0d2108ca40a362681365a288f51b3d88b9341d1e4f34caeca7)
(b 92
(b 78
(b 158
(k 0x1cc9701cd73846522e8196e550df81a8279)
(k 0x2dc7b34d1547d4f1a53914aa08c60d29318d030aaaa95c393c9d212e6915e7237c79033328f6b790a0c25b0b34a36929ee908553fc671cd0d2ba2e27cf6c7))
(k 0x41c0cf345d3917c1a457418e65d1dc8904fc0c4b5fe83a068ab15061e5e655935210b48b9a640cff34d394840cf2d15479979eec541881cf4ab45c7979994c7))
(b 84
(k 0x10b328421ea7234a2a26a0d211f412e7d5b8ca5dbccc7)
(k 0x5d4b8859e6a33c89e5a9d207a2b9a44f0ff8c9845504f8b944256331ee2e81a5a4941a4cb12ec1191996a973e8f35d8aa269624fa0406b41a4293328fa2698ea5))))))
(b 63
(b 228
(b 88
(k 0x24c4b57663a427b3d5151327794e132653843ec865b011312da82778266323dcc4ef4860e7d85d9ec5729e2f3f)
(b 92
(k 0x4c61a78bcc28d023e8f67e99c3baa425cfa3294e3db1c2fcce91a9e3f5054dd197fa2a78a0c314675044b8a901315fa237414950363894a2a919fb31465e679)
(k 0x14eb112149a94c71f413c7d49aa4fd0d24098a29c6f7e869548f60f2a72058e95)))
(b 239
(b 88
(k 0x90bcd1b44eb210b79a369929d3d17683313ec4654e838f689a42ef0f9798f62e83dcfe7a8dc5c44e8e8a9a68d9c2908991e4ef44ce18083caec7d31cf72d)
(b 102
(k 0x20c612949f25c539ae0c552bfc6726d0699)
(b 158
(k 0x29c79204bb0ba49902a8a2e9b1f45064281a0e85aa21194dc862e8d9e24550d48d193d4f13f66299)
(b 123
(k 0x25a3da6cb507953a545061691a36228ae247554ce021e4f620b011ee42899fa99)
(k 0x27ec53e49f8ce9b2c43c9260573ca0cf13ac4b4c9464dc540f67919cab4a83dd95514d8792ac6720c496627ba06c546532fd)))))
(b 158
(k 0x1df1b13d549372111d7ba327ca2a8b95986ca4868fa788f24653d1b4672acfd3c53217b0d454a72a4fd3e4f15453731)
(b 122
(k 0x3f54e3e8de52c54a3204930f13f50653aa497)
(b 167
(k 0xf31526d7e672a497242539de8da446f1ec25ab53fc7940d254c8f6c7)
(b 77
(k 0x96a450528d633d51d254ed07ca7e9b8cb1cfd)
(k 0x992a44cbf48131c0f3154c92629d525192a4c5174b5233f11994a0e18f194766231c912a6361ef153f6a2252a924431c914c92a4d8a754cc4226912a68e4acb67e69)))))))
(b 52
(b 228
(b 92
(k 0x8cbfd0742d2946d2115578a1a6d9d6909013f4c720dff2503fccabd63a4221665134858f2709f4ff418ff54cb4196aa948c7708da1515ab1d212a53952dff17)
(k 0xa310228c5188b9752146cf7419f4e938526b719c9f2c4fd0154ae931ed066396289049cbd8a408fa969fa63a9413c691acb52ad269192ea9))
(b 102
(k 0x12e5a8d61d32d4950639912992fc9f07fba5062ad6a6b92e93)
(b 123
(k 0xb53ea4ca50e11ed7a408de80a6c9f092c0cda38483565558b8ca2427f9f4e10d44110baaa0e6544e5a99)
(b 81
(k 0x27e793ec46636a48559ec993164afd45c2a31b7782c5555447aff44e4a28f55524a3aab5146e2e0413da269b2aa20a26992965b2f132328de2a8f6448e64f9563c84ccfc4b5f271a467b4d96321)
(k 0x2649b0d91ed324987b4053665c84b1090bed255453652840e4e339e532fd)))))
(b 92
(b 76
(k 0x7ec6d074452142c315fa63c94d7216909e663a026bd055118e2285a9fa0e465e68dc0c4850620e361688db842d1158e8398b2d)
(k 0x1c26d28c9519ca925c245c254a426b9dc5a8967c87cb549528cce25d8e7d07d33a2a216bd639fa17b07489943e8c22289a3289e4f85b9f46548832c2d07465253fd0335caa83))
(b 88
(k 0x5d46c80c5cfb484db232349522e8fa0fb0b464bd9f8ca931764a9ea7b)
(b 90
(k 0x97a8c3d8ce83bf4e94fcab2a491842dfae341d23979561c6939f885cfd0746d1f555f218a9318e2a8307ca32571bd7a999e202d85a067927c7f3d9fac7)
(k 0x8cac502c51946d1f4a90aa28c1462e45d211e51131d15419f4e95b8ce3288a994bd31d4a11941d2cb53a55293))))))))),
(b 174
(b 123
(b 100
(b 117
(k 0xed2e4e3354f94250d1a44c54195a4296a7af30ff688f2618d3511753c8d62342b9e5da94879869873f0b34191a4a8ea3f8bf1f)
(k 0x13d7ba623a982832355130c951663b8d64a986b724e1da8330cd68cae43c8ea3292a4694e18a752548d194d6ad))
(k 0x1e49153a2e469b24aad4bd129304f26292a25c1ae4eb894e7935cbd4ca2ead2e43151f3ca26b31064a9320498b9334b244b32555a6883ca547d124d10914c8f2249a236a0d42b7))
(b 130
(k 0x28a792acc3274544c13c93ab503baf50f255425583d9f55ab72e42b582544f907581a8a35cfcf35e93aa5)
(b 158
(k 0x132c127ab33549515ab72f4d707c97cc12dd5a5c9666a86513186c249517c9ea5a5b9864abe57aa5)
(b 186
(k 0x98bdc49cb37b94e4e9e4629a298a44488c6598b268adc1727513527569aa84986598a8cc4b944d1f5e96ea5)
(b 193
(k 0x1325bab4952e4a72cc9d05e9de7e16e5cd15c619a124e966a50b6ae31734441cf7313150f248bd4fd09a293a9116a4aa1259a4e609aa266e33c4d5345275684365a6d9ce8fa94b343cd14257a75)
(k 0xed4e598ee8cad49d0788f275609661356e4eab4d511f439f2252a12cc61a967ebd))))))
(b 204
(b 74
(b 100
(k 0xc354b8cd50c3549064ab1cd91217ba5a70883385724a890bdd8aad12d8c9e668a421c3514fd1934626bd)
(k 0x790299e4c750a26b53cc8d3bcc51a4d10a1254bd35d313ca2668accb906d245326899a242b54a446642948de50bdccd3cab4165565aa1a6c9e25e85cbbdaea9))
(b 151
(k 0x71966a92949f354c51a241a3a254a520d1f1e58e708eeb70591a49f385523c8f92e49527d2f1e53f12198b443b67f1952af43e5c6438ae62899984db1338bb3429e3e348c6b754966b5)
(b 63
(b 100
(k 0xc799ae4c329d273c4d918a9ea2a2e5e28699aad0a3954c73b4f3243152367a2aef96189f66a7e78a1abd)
(b 88
(k 0x30d5234a7a4faf4ab0b2b3314d128eada7a98887bdd3240a6679a262a4c3334d2184b3779a2b5)
(k 0x156185425982ac9a99254b363bdc4cb34d718618687bdcb2989a21c9323485cbc4c74652730cb30b35c98679a1e9faf4c2a9)))
(b 206
(b 111
(k 0x9fc5c4d053a0cf2db254c74c42a5f29f9e68688fb8d8e1e2ab8abdc06aa9489023c9824ab342b4d24c8f259c61205060f97bc5cbd2c82ca852a284c72449ab7)
(b 160
(k 0xc3304455063ba4eaf88cb8d1545cf9a3ab4953542435f5ca1e8f9e614790dd4f37caf424f173e51f71a2a959192f462ab43663e8c95ab7a3a1ac7)
(k 0x18ebd0a55e9b666a7cad0bd254a952834aa4955bb8420d6e20d3f474f957d2745d5a3e53f454ed5e92a19abd1e4ab2cc950d68f92a3c9da56add8f19)))
(b 105
k0
(b 217
(b 117
(k 0x8fbb50d45567119afcfc19d3f5296af9)
(k 0x5c906e336495083539725481e63ed94656e4f956c73545b82e54878a44f3334b71d88ab8c16e6b9ab1cf91dc9a3c5aa22af131cf925cb71850610d9fb65151ac66b5))
(k 0xd950a66c7304e330c9f2a4b93544d5e26c8d94552a6aad41a31f5b894a328abbc99549f246d1547d2127a338ee6a9da86b1d4abd)))))))
(b 74
(b 100
(b 117
(k 0x70d44d13cc386268fa1293a329088fc4d27485a33111998a5303242898bea5863c7e328aa7e798aac7d2144da32d)
(k 0x242f726254a32639eeb3384d12541524ab8e62968d141a3234533465033dd8eb91ce9aa2690aa2969a2338135fe89b4503385724a84b632f340c90bdd8aad))
(b 196
(k 0x314952ccbd2849d061265ee0e134b05220c55f582f72f58f3cab4365fe8c8f63587a89869264c14297a2ac3b134ef3450930cbd4899a09ac12858f5f49d2f509254f2b5)
(k 0x50a1e4aad4c72f4c10ad3858281a5a4a93a5097a549195c93e1feb892289ac30f09248a272d39c9abdd6a992cc878c26b93a6695a43cd75998aef1ee5997a5690a9690f7f922838b53049d2ce26d1)))
(b 214
(b 54
(b 100
(k 0x20cc118a0be835c86892b191dcd91e56ec7354315066896e4a8f2ad0b0c0e3268a0e89a421354c58e7cc7cb93cdeebd)
(k 0x9503cb1d13609e65c9065e94e72a64156ff1849135d3210a66922b58b9a2a10e77ba623c9a2b30464aec72f542538d63b855a42993440ae631ec7750c5cef5a82d50640922485033c9c2689255ab7))
(b 64
(b 180
(k 0x1ecb52cc153192f66293cfc31d8656852b0d7a6c854d7ca139d3d5ac7c1a26d528ca3e90a4c9315250d1c72154a4eb9)
(k 0x2e2b4c849ec0d1d49d490a4c4d524a98aef25677a3a7b9e69da2a93879c64a92be54c7d274560607ac51f485344b349e4331))
(b 180
(k 0x31c548d15d4a152af41ad4a6199a6bae4245ee5c9aeb30a1429fe548c54899ab5)
(b 196
(k 0x47c638e254a4e0aec74a8eeb73549d095419561b5523e9664eae43dd725b9a24a93aad01de3eb7509525c9e623f03344954b5210e190a5a6552af41e5420da42a0c955b966798839e6294893ab5)
(k 0xa2c0cad3ccb939c9d5c47f96e79cb42f64293a6a5b92a9e9ce4f5718181f2832f4d7192551f96a9450a26969e6839fed11294e9ae7b841aa4ad2556eef)))))
(b 96
k0
(b 64
(b 181
k0
(b 224
(b 100
(k 0xbd4d4e740d1341c7bad67092a9fa0e315822426f41d2768cc432a6246a92998f7a2a428da0e7096717)
(k 0x15af7254592f4c145cb33441ee2fc85de267214ed1d49e628da06525212e53f13f7f96e5ccce2ea9))
(b 196
(k 0x5e95a68c54b51662548d529326290a50a1e24f3383b1c254bd5296ae505ac5e96619de879fe30cbd7088acf5ee266b947d0f2672746da2a9)
(k 0x5661e9944d35345493dc2a6929ebbc56e6a978b744d2f336668d85148d63a94cd3944fe669396636a365baa67b17))))
(k 0x5aa649f344950b2b307b29d6a709a256adc3649fa58be5c9824195a4388aca517484242c55690d5e9666197dee1f2bd31c31dfe6197c4b5e67fb95a2a5)))))))⟩⟩,
⟨⟨(b 108
(b 101
(b 151
(k 0x7a92b1120e7aa23193fc52e228a946f73f421e0e8aa4e35846bfdaa518ff7ec9501)
(b 85
(b 99
(k 0x226a9235013fcfd19cc5)
(k 0x95091d3d1d548fd5a53f3151f8a8d2d93cc909e61528753e2a4298a758f63485e4bb543392a6a811446870e4fd48d52f5088a5479314fd234ae3fa4e3383c95cc53ec6319e2a83))
(b 96
(k 0x37c590a33d84abad234548728e3e4846742c87454a36f81da225fa146d65a0cd506f09c5f849075854f44d19454ab2b8792054612b0b28d15339fefd)
(b 63
(k 0x27e5299e428d0953384a99d234698a51c544c51a06a46629063d946f32463f91a4392e51aa40f2573684c69e5722a674a94629e790ff39c5498a9e6728d1afd)
(k 0x20d46671cc6f27c973cc448630745912331946f3428cb3d4d52945907f3199683468374d66310acb54d1495)))))
(b 97
(b 74
(b 81
(k 0x3ec4759692a4291d443fceb659bb1f242f3090bdcff2b9dac514a439da41cff214ee7b)
(k 0x7e90ed90be8fa026283b974450a4593da741edf61e7093b4e39490e7f88495c5f21e42839e417e1282a1a3b9e674a32939aa759c66f))
(b 77
(k 0x2047938c7716c6f0853bd31314f26bbcc552549b0fd5d8ee2a9fe125365282ecbc554a81d9da3b90c550ed659e50a83)
(k 0x48ca917c42662869fefd0d497010d3a45a146f3fcf3165fa3f5071bc954192e8111651906146d73648322d524d93a87)))
(b 99
(b 125
(b 86
(k 0x3dcff4651b44c854bc4c4f24d90af322c0c4ba248219c4494d8b64590a831fe0d6511c516a91f21ec6355897a050a2f9d24593147d434dce97a90b3e49ca8e97c4d053ccff1137aa1280c867e67)
(k 0x17449274f69b22c45aa47e81753a248ed065f9164390285))
(b 85
(k 0x27e8d07136428aa519469ac7b0d2469b2419e47e9e63398a419520c6a913f8b9fa152ff3f632333cc7946ba40516f90a8d549368a9e687)
(k 0x6aa535a3479136870f27e93a1e48d3753f3390e0a5469ac851e487419ec7e83148592bf5027490e8a9522a483234c6d9)))
(b 153
k0
(b 103
(k 0x43c94733f46f1ed0d1ac0d74f439067e8f68b09d4d92a10e4aaa47b1fa9d224ea4083664684821a1d151cd1919daa230b2eb1ec90a4624267759e63dbd446e12226ed3fcee7ba328abf51acb)
(k 0x83c8db235823506cb4043f4ae43a7420db2973cd16bf))))))
(b 100
k0
(b 112
(b 101
(b 99
(k 0x404d68120cc51fe409e63198b451e4314818c9ee314c6709fee501cc850a488328c64b4fca91538aa9ea39ea919cc9e0694d9024292c912a4732e838aa50e20cf28b)
(k 0xf962c650b3dcff0d522cf3438c635890b648b355ee1fe8b1ae02a9))
(b 99
(b 141
(k 0x1999642730663c90674a045b254690a2cb61640a027b92a5f98c1e5763b84f548c74a90a930c641841a04fd0b485198f21e52a7b041cb4f7409fa54886aa515498f68b)
(b 85
(k 0x49c74671cc49a4440a0c8704dc852e4891741dca7e8ff41ba4a9)
(k 0x6b03b318d68749cbf3f41e4ce2067942d8e10f234750645d034747d4851f3f501729ec4b4838c92e27e6b3b8b64cc5b0833ec64c53191f16d2a93)))
(k 0x7498e4ba4c6f2548722c2057638cd931c954990e54aac9b39499)))
(b 114
(b 97
(b 85
(k 0x13d5279a1c833f42ac5f21db20ae85465d21f67495d072308d54ac63da5e11b137ebb410aa92451a4e8f241a8c42de6889fa139489fa8d899f6e3)
(b 125
(k 0x11aa91d4833f43a8de3d92e0c51a11b7541cbcf308d7e90679a6c235527e81246a8d418beff03da0e5e8fa028491a1ff254a51b7e8ef41d0346de679)
(b 65
(b 165
(k 0x28e3291a3e8da4a3a9e46f0359be1224a495198e8d)
(b 123
(k 0x4a6123dd0d1751c5b10d468f6435091fe8d3b4d73348c849fe97823532a3cb5552150786b651f)
(k 0x1c7474247727a4d851c64435132fb668e364e3424a397a444ba3274a4671946246a34250d6caa44361271a46f3)))
(b 75
(k 0x266870f237932244ea939acc720c24e696395297848be58ad9010cae794cbf43f4de449fe4b9324d893bb49b136ff4189b3f4752ad0d2453a7b)
(k 0xc717e8e7943449c251720c3ac854651a2449749893a44a94bcde5191f31c83234f3438854e41e5f2f338ca349c1ac922f9061d87b9e4ff2cb1cf6d5)))))
(b 99
(b 125
(k 0xfe4d8ee4b16c633a47911a4dbcc2151aa905d4d8690ed327990a4584d9fcff22d1a204490f4850ec5b184691541f32f1b9e4f643a0c1450246481264f24e9364587922d1a91)
(b 85
(k 0x1fa81364912a454c5e6ca4c8321c3963a8ba5e799228690624d52e9)
(b 89
(k 0x86a5c4f1dc21a63b09e47b464ab2142167a55922359fe46d254b4f281)
(k 0x3cbf632811fa6316c2350279906429fa081639fa371cc5f3c93a7b0429edfa4890e0f77ea1a3c9ed150ab1e64a83244e921d0254842cff63a2a7ea64a92349126cc6d9))))
(k 0xc663a5c7f20c8722c235c61b841c54f31ec273bd093ca1a244731ac6f4047d9067ea2682a1a8d03ba6c8d52d8e41a3e459fa7b084c358e54916936caace9)))
(b 102
(b 125
(k 0x1f239936831acff19cfd1c60ea9ea3a572352f3f4ff1a5069f1dc398ee1fe6941a5c2653a061a48c713414f93fcdb4692eab3a47f90a5393623a693a52e2f9560e2ab27c1a4559ea151aa3)
(b 101
(k 0x8498def3d04d98cbf0127c19ce528ce64da549d)
(k 0x3dc5186749c5b435d293404950a392a025591a7492a21cab3a4954193a1094690e74a3a8a93b3d22aff3141a5bb0d2ad26d93f44251a41a4e518962d88d164ff7e93a9f)))
(k 0xf533a341c4a77e8ee459b20d62f9d5151c5965184fa3475315069d0ce53a5e6c8898851f27d15418d66288d29d1f1ac8322c1bd3e5391a7b9163c9075113a8990645c6d0d264c57ea54f3)))))),
(b 186
(b 102
(b 202
(b 86
(k 0x6ccfdbe3329c1450ac2ad230a2eacb27452e66fa665389f9ad1f51559115516e7699397c9393f28e2a99a6e91a228b)
(k 0x2eb0c452cc6114e4492657838955665fc7c851438496682a6e8ab1642ae41647a3e94ac5))
(b 130
(k 0xb924d3348c9194e44972bf43caf31c0b2bd46a7e5897e579727f)
(b 166
(k 0x3168e99d55235342d68e88a473f)
(b 121
(k 0x21e61286a0b16c0af2b891224489a2ad23d0e3a1b360ff3f919548ca2355)
(k 0x8dcdcdd313e48ba333f48c27f233faaa99a3e28f3f454af47d338ca1e88e144fe86cd84a11b474452342a626389fb7eaaab)))))
(b 100
(b 202
(k 0x7d0b4890541946a3e9121fd7267acc2b4ca51b14166f2308218ce5f0cc3ea2cfe2e5128d)
(k 0xbd2acb92d41d4bd2ccfe1068bbe53747450d72c2a7f1548d16224a75598e4248d1d51928d86e70ad3a96257946464a348d274455b4cdfe5c986c5))
(b 98
(b 82
(k 0xbd11651c9caf17e57962df314d52d42c5fe7f0832c57e51912a7)
(k 0x7398a7925cbf0914498a3f80d314b12fc7128c89344f36d5841fcf26398668af222c7962d543888a9e58a578eaff18e3f8e25797ecd))
(b 110
(b 202
(k 0x5e47d1fc8d0c7568835193e6113f5391f518f608a83449e46288a2a8ba3086a91)
(k 0x539cf1559c712e4538c25191213f2f93e4b9fca33c8f43152244956454c531c9728c715e4d13cd541e45d538455468b7392eb0851a2da24895655))
(k 0x1168b8b2b505d1d5566895a19aad46b04812e41127bbc98a14e6703f9654e4195a4595497468c228c4654655314ea27d452bc8f22c7522417506878f6971be4ba7aa3123459463fa6244a9d0ab1)))))
(b 102
(b 196
(b 214
(k 0x45c5430d125f96648c4452851a4483a0851abcb32449738857b0cb332ca722c61ae5131d)
(b 202
(k 0x49581414a3a468f8854fe2b0909fb0cb364c6196765534af44c4541)
(b 206
(k 0x1118a90a91a1e8ca8e939c43090a3a91ab110f30db643d0a2fcb966a248aa4f41)
(k 0x8ed4487a7e4fd0f174453163b6564d5928e42a1295a1a2bea7cad63889fe1fa6d22d8143cff51c3f57e5c8b12be1e858e82151afd244a8b030f494c58a8c557cfd2bd6f31ca3c5445a2a57b36334d))))
(b 176
(k 0x12709bbfc8b3354f8e94f4dc853353f3fd190a39b4b28ca7e42abc57a7e8a8b1a7a2e4f4d47d1748c8ba46a0a6e8a8536f34f3a4bfa86c7cfd3702cafd566690aa7a7e7fd264f45)
(b 188
(k 0x14f10d447268ba2b3d215414fd191195a853ecb1145d1942572869474553d4348aa469fa9f112d655a9e869867ec251746d1418b3d8b91a5ca3e5554748d335a54b62d495f63aff)
(b 206
(k 0x14f3f4641a5865ca866591a8ca7f2b12369aa25ca9e9fa8f33292235159e9fea3a468c8c0cf47f51e7f27)
(k 0x51c598a262a7e5553f8fa464296b6ad3f65d75266caa7f712151b3d0bda3b16be9234fd1f9ea66ff)))))
(b 179
(b 196
(b 88
(k 0xa6af40f5665d8da6691a42d942254b3d1823f9be5d946c5)
(b 100
(k 0x6291a7f2146296620d1a369fa4488423a833f54e518935ed54b913d5998a5c96a1fa8d2157a3d051b155a599625a97275)
(b 98
(k 0xf2b1214248c217a411c4f244d54306a27515a58912cd)
(k 0xf2234853f4795587a51aeca70a3aa87a3a8a7554e7315592833d3cacc2ceca0a7418f545334f21fa51b6c6d46888c3ca33f4cd4288b28ceab1))))
(b 188
(k 0x4f4a1a7a51a9a8d55446aaa8eabab2bfcb316652926519825089fa8cfd2cd1b45)
(b 202
(k 0x143059a94b15391b1f2ecb94dccb2f44fd4e5eabe11abd2b4cb2ba48966a78fc5c2b28b5462ec0a8a57966314b92ce7f27)
(k 0x5294351315274651d47d3f29a9189f95f430b1bcb1e60aa3455064eaea3f0f0a79f852d44ff554c595a3a14aa7d464f17))))
(b 130
(b 98
(k 0x49ca351089a89cf1713f2368a7faaa8f9ce6ac942d67e4492e182491e6a26a95e58cc44197a5696a589ab0f)
(b 108
(k 0x9f97d12a721e6a8d6449724090f4c5453aa7c4483f9e4ba8787b43d0a97)
(k 0x8d2ac9f2bc2161e224932455a8ba4a2e48543c87a4492a2e9e97a849254f64e8d2055610f2ed35254f55d10fa790e92a7a91a128d4faeca7)))
(b 165
(b 176
(k 0x9bcd4285372c4b29885453ebb2e50b1d1bc1566f3aa9e489515782cd35162c25195ea7d350aa2c9cb3a6319)
(b 196
(k 0x10d62c952b47c235565fd9c2cd9e588ad2c51a5292b47511629ac225423c830e12af2f54b5115152976b9)
(k 0x11a8f96650d25192cea0aa25297262cac23632a690aaaa1a4250d2e4cf28511a2c948fb4eacad6a2aab35)))
(b 123
(b 100
(k 0x39eab1f42d4545d253fd0d48c2f4fa84a4a918539f4551b4658fa1b3d464569262bd4ec5)
(b 98
(k 0x8fb9cc50ca87a455126a28a6253a4e6d5141c55136bfc5161687a3291a4a514ff938aac7d0d43e6a79)
(k 0x53b14b509ea4c814d531464bd55898c653d4faecb92b413d3ea5cc30f47543cc218a9ea1f310f52226b1f4753d48d19494556cab1a1e62cc4f2b3)))
(b 176
(k 0xaf36b167123253b14bd2b4a12cc22566db0ab6097685)
(k 0x4dc4ad8a8fd053f49c95d1462a3f3d23e8491f869aa88a8b3508b5295a50946559125784fe4f3d5d8bb28d8b1718a2226f4346098a86c652e18a5dc65054450d225ab31))))))))⟩,
⟨(b 100
(b 86
(b 192
(b 90
(k 0x848b19c086654caea75236e5)
(b 111
(k 0x1167f246488babfceb2f58c406fe7c90691aae86a3f2128c8bb94135062c889a0c7f329225392e3394715)
(k 0x10d163d92e51845b8d0d404f90cea3909253fdca146551f4591958e6b05198e5e0d70d484be21a7d15)))
(b 180
(b 82
(k 0x20cca990913ccca359caa291658897ad4334353d22cb24fd0449)
(k 0x7f9947d3a41fcb2b544c9f0436326b63a5e3ea2b3d185411e2829f286a5e98c6c418be358fa2d46b28c7d1bcaa218c2052550558ca448b124ca99))
(b 188
(k 0x1a98f210ff4caa26ddc53d16b6d9159ea7e7b81262636e2d1b0eadb19eb229063c36368c826e2d2f3f48b2162672d043383d8a43114449419ba7e8eab1)
(b 196
(k 0x1d4831ace9254fd13d7fa1616a756d962a8cfc9f0754f50b3cd321753ac4ca8c2db60fd4aa17a9386366f175859e62eb0b565413f6363ac648d91b269d21087a708a2798ca7d96285)
(k 0x2330b214fd3cc8593f1b2a285a7a2d73d1412c8ce45a1a8508449909caf70fd8ca5e4f4ff3de42fb)))))
(b 77
(b 74
(k 0xe10b52660e89aa242cc4fb093c4c53251b635a030312f80a4a72a328f89e41841a3eac91f7fcbc0329732c856b2d)
(b 151
(k 0x9b81c64929e7213dd2949cff0e14daa29696a4a85560e9b22d0a74c5c4065e8c9f31b)
(k 0xb5244851364193245896918b23e92286a03210a346daefd03e8aa334c8921253645882cc50d4048b35d0342bcc95)))
(b 74
(k 0x1255449589a0e34a0279a64db04acc5254cc0cfb095a5a428aa32929d2ba8958f8899fe3292e90a66032d)
(b 89
(k 0xe142994950e53592a63a8b3f22c28c83428db1f24441870a0d0a968e54a93620e96a14ca690639bcda144414292e5384cc5d794f551124caf3)
(b 101
(k 0xd69108335a6c9f25c95027bc46772886a28a285)
(k 0x9b06a2b92e7d1a4e13cc6506f4f8ca0cb4151a1409b4b8ca4292dca03ea7c656b98c6f25d8e237014887721415d2e319f44c546657991607d348ca4dccc570ae32937212550699))))))
(b 108
(b 94
(k 0xf32ea5c8718cbf0f66b90e28843b2c7b419d43b9063a8e921d16729fa8d)
(b 91
(k 0x22e909e68d20c951be458469e4711fc6f22c692c8ee4a88741c8c29d0a3492a46c6a9172142d4144d1a41bac19882bcd0a3692a4588d414953a5ca7b)
(b 97
(k 0x3d4090685077218f24a916438fd4851f3cd0a75)
(k 0xd622a5f1ac7932cfd3f8454f2eb3f4ce438493cc32ce26721c8b1dc3b8f275021a04ba248ee458ea43a0c7fa827d890bfd137b96a2d45d3ce2e5955a3446a2a378f2729fa458ea95))))
(b 101
(b 151
(k 0x3e45062e709e68da0698a143589a25a8b98cca20817e02792d48b9f26b36a645a9fe8d0e18ba2a8893345511319fa6a9075d51722f01234f38ca6c3392e63a0246a2a7ca2295)
(b 90
k0
(b 63
(k 0xf3055888867f8f28d31c3e515488ff24d8e7e9b449d197c8799c48d3f483368455bee14046390679c6502147abbe4a33f4464f280c54c69b)
(k 0x16a851e48128c9704f38a3e4188a349469920e109069b146489564b98e2ca343cd320ca630692c9e64890eb7428434699745))))
(b 103
(b 86
(b 192
(k 0x25481124750634f90e6592a7122c194eb8a98e909641c6329e8f285a026596a9108a458ee638f23692a2264d254e10657f9c3211e4ea99)
(b 60
(k 0x22e7b132224ac6cdb524fb09ec464697a4e8dc5d21)
(b 181
(k 0xba830f51b25421484f327a911d418d225a8ea5192a990899d5174550b484833ccc6408da244834592a71)
(b 203
(k 0x141929e4834e46736d213cc751b691031a44ca3ba4a4a9e663a644a996218ce4190e71)
(k 0xf69918c5317c7111690a2a418ce431063c9223fc8b44d3d204e231c928ee75435173cc914c883125389d52a6f)))))
(b 92
(k 0x12d22994da3da440da7b3c8c64a92e37b1c4c51132bcc1ee5a92a0237a062272d4451f40d1531896c4d411ff2586865254f25655116aac8ca3ccb5390eb4b9c663a128aa3f25909e675)
(b 90
(k 0x3696e339060aec74348336d02332fc495aea88a8b5cef40d3138897a633f565454a5516d875c952941d132065a75)
(k 0x246419469703190ebb80a3e109e62e8813b46d3d8ea9127c978e2198be329963b95b25c7b11935a0a8f8c679a0d025f90e0d636a0e2f9e47725c3d99440a3208677658d64f9c4ea9b))))
(b 99
(b 112
(b 85
(k 0x7b434fa673cc8710291)
(b 151
(k 0x4b3b83c8fb012d4c67fa64933cc256578ba0e349e68108b994ee8c8c64a9be939fa7b)
(k 0x9719c651e4fd2448703e9227916d324396a6326c1e493639fa951e62eb1746d2d3fc493cee2899fa27e488cc25a7919b1cfdad8639ed17454911a48bbce8a81)))
(b 114
(k 0x9b3cc85204971a49321c991e42191a2347f1943bee2794092ec7018e06794c9264b91645cff46b944b5324b91628945364791148b43865499e60c60f1e45124c8522d1a91)
(k 0x10d394631e42aa440f2631ec8b7290e95)))
(k 0x4982ba0c868633ac7797a06799d48b4c83ea4d22126911e49726c8302fb758e1e506759fa4892e99075354e22f886b1d2f3ccfd3189121d164e52f3fc4f5f67fcb4f33f51b2ca35769f)))))),
(b 81
(b 100
(b 185
(b 132
(k 0x44cc753d274c44d16d368cab71d44dc9a369121eac749ceaff)
(k 0xc7264b70c68904cbfd8e89a4e5b95633146208fe5bba4752262147d24e751b5377fa7a66a7c22552268631345f3e8a21e27f9428da0ec73ccda07fcb4aa1f1132a9243b164ea87))
(b 165
(k 0x3dd132dd19344e548d25154cd1155c89f6299eff)
(b 155
(k 0x23262b1ce94247b)
(k 0xc72acf4873d4519eab72165b912a0a6e3fa26649f67a90e0f18abdcd1638d128c374445f2ac859a2c73d51921e86630d1889b29b889b449f8498e13f0b21e3a3849f1fe20b14cf2e64e77))))
(b 92
(b 65
(k 0xc9055649ae47d22f1284eb0c98f8b642942ff19c0ba8521d7650996cd2128e879aed0e7c82ac2ca11345d6390ab7)
(b 125
(k 0x5518bfc5902abfc762f8ce2c8cc3fd7650c3ccd0853fc5b1fd76b90aa64a7a7899a10a2abfc4343e4e3fc8519ccd899de45)
(k 0x50c391d4a90f78f8ba2f90e5b85ba630b4642ea3ef727c873d476bb21e898ce7581151275a15fe788451315d9d685c7c758ea858bb0f3cd9a48b04c9)))
(b 88
(b 112
(k 0x142bb3441a2f7166167789aa0872449d66498cb3)
(k 0x773ecc9089aa62e7db2c45e3679a827d96662cf4e10c611359aec631b50e3dc590da89324baab098c2cc92e88eaed0e8489fa126370864aa59677bc4d1))
(b 98
(k 0xf7639dcd73acd107d9fef73850b35ceb639a26d0f7465f63fc8c9eefb504b254b34db036c2c4d8b831bac6d43da2b7)
(k 0x43cff2c8e25b95649aec7d2cca70da1eefb28c18d0ec91ace932ce23e8ea779a2a90857f9565983248a3b954b319c7f8aaa78ce789b4ab12552608b329d6e89)))))
(b 99
(b 84
(k 0x219ec7314455174673040ec43438ce3db2c1145d10d863d9dc05b09a1a1a8e83294f8310eccbd4cf1da32216c347c7b3cccf26c3d5c265b58b9a870b6c853a65fa63)
(b 92
(k 0x553f8ea3e96c154fa488e6a72141549b1d4731d9fe35982528ce65994cf)
(b 88
(k 0x1866094a87075618e632893b84f713cd132cb67493e7721a61a1e7999e21a6529c9b1f67ab0c7630dfa6c8c93456e63)
(k 0x423a8f628a94a91c4bb3245d284650c63e96e438ee30c5f18c871454a65a6c9f0c91c95250976249367d9820aae130cf321c38466439447533d4a85))))
(b 123
(b 189
(b 75
(k 0x26ca513ca1214910894d926e10894d94a870a5429369f)
(b 185
(k 0x2241ed365394ad11fc264e64886618a6d29526f70e63d9ae9f06d23876388be1526d244a553849bdcff4f4ca87)
(k 0x1127b244872e421d524d9325293e2249b264d62849127c992949e27ca52449926c8aae4c51dd0c43e267b88793f5f72a468cbf4384f6358fe438de62a1eed)))
(b 72
(k 0x13f11d9ea1a26d0d68a1287843ece648ee32f51e29e9928c9de23e9329c894346b3f46f7b9a315087a25424d9fa35bac9f048cfd1f48d477b99a8c9924f88c9b536fb)
(b 171
(k 0x324bb194a52849926c851ac9f0f75394a8a9c24f9ea7d9d6649f4455c2279b276a3e7ea1a21a338c6931fcfd1ec851bdee29d3e1b49b14ea527cd689)
(b 180
(k 0xd6549264d9b48507bbed3b54a163b89a912642771f8ea8699a468ca1ab59927d042e3ea79d9c23788ec2db24fa320ef1d454ed434d689)
(b 63
(k 0x1b50e42a943ee468a9fa8f8c3869ea910de2454e868c942cbb32a64113237a844bd61a429328c853a249b2962b3507721e1a8f88ad0d3347c384770d466d648d150e70d29676455b347)
(k 0x991424d9327d136489dc9f11f538c6379ae8ca24d90654c8529d67d8ecee454ff35ceb44cd4a9))))))
(b 75
(b 84
(k 0x1eb44d70689d54a4d90e2e88a3d956c336421e452e517314cf549442e68e849f255831a449b2acb9889b248d0d74817c8635aa47b2e64e6f)
(k 0x4261674857244879395679a941650a4a4ef3dcf132477a2ee1488a249aec2e49b52893b845d21cd13a5263f90a50870bd5273dcfb34461ba522a9))
(b 69
(b 84
(k 0xdaa70f45114e7ecd51727ca5136539562c89e5994a4f9db27131329524d9864fba41bd664c94a27f133dc733e4ab5393f09)
(k 0x2490a9b304a921c3a4ca87952849e65c99e19a379fc4259e32a14c92dd7699))
(b 63
(b 84
(k 0x11f42c8711f619fed13842631370a168cc340daa789b2c3c4ff2ed2637b649f0c3a19967ca327f8c3868fe8fba4549fe53a9e33a1a4d8f64f956fd)
(k 0x7d94aa72141fefd3dd4e328e27590a3a8de992cc1c5362c8e63a8fe7490a4f813e4396d9a31b646f4c996bb09b21e26669fe7084990f4786843c4d960e6912147f7e83fb0dd2a9))
(k 0x449b499294c127c1fe7d4c94a1224ca1c4f94292932711d5763f838a4c91384e91158f9d287295520ca931bce90ca538ce378fe3b27d12d9)))))))⟩⟩⟩,
⟨⟨⟨(b 52
(b 154
(k 0x1512152d4faecb1085495963c9763f53f31a1a2795a9683cc545559a8c19d464199a08392b1cd32c4b53187aa24b14b55a24ac72d4b12ca8485a629ca1e0ce31ac4fd13cad3350d929ee99)
(b 130
(k 0x5e424ef754a2e82a24f5294449061799296489528e2749ee1277bde51920c20def2546ce90718c9ee77cc51754bec7d93e2d49f8b9963c932778425df311664abb)
(b 142
(k 0x156f74671e8d9274564a90a24c90a9978f755a9efb)
(k 0x7da150b21ac29f692a5a78af221b174b52542878a0a8cc5edac92445297685885a2f6d325852ab5c5894a789522a61a152fb43519c28fb42eda14ad31e4c93c50af7))))
(b 41
(b 100
(b 174
(k 0x414d7524f72a29886a22ead2c48f28d8a20b4728d273e52f96bfd1b39c47d8e238d65691e0a4613e87a28d2d31cca22eb523cb2117b3cfd6b2e4a34b46b3d)
(b 164
(k 0x2446a6b033ad5062388ec34f9454db3b4fd424d6511bc791849e8aa548b68846a7d1151a9944196a8e91e5e88bcf525639fa59)
(k 0x8bcc4ff0a0c864ef74947ba4a20b3d3de2e8c9852d0d68e92727d253dd468490d5a98ec9028ad519154848d68c8fa8290541a4f3d2b62ed3)))
(b 60
(k 0x18ecd3acdb0f7668f70c45543aa47920c9105b6b9ee669b6309229913b2f4c676a3a238ca37a125da4e6381850e7b98e63419b2478f2ab0ef869fa938dd474f941848cc687434f95e87f98d8e9f)
(b 105
(k 0x1fdae2eac4759f6913dccd0f42acff4f4ef14a2e00dcdf717f84532610fa7d86b5d81a9ac7d7588a96cf71fc9a79)
(b 65
(b 99
(k 0xdb244ef1c46b8c2991d61ea7a989fe7b8e2b10eb388d6489ee790d986ab682a8697a6e10e1291a3227f05464ff4bd0d31deac9)
(k 0x2a41c50e4fb1c45d32b509f64952288f250956bd2c4244611550e7ca12639526b055588c255922508fe638850d53283))
(b 110
(k 0x38b6c519e451)
(k 0x5d9c54145cef1e4379760655a946c94c8a2478f25086493ea907b1447119d92488f2a32aca123c23dd67b8e241992154eb1c4793dc8549426bfd46b118b2c262bb3edfe6d8c24899ac1))))))
(b 30
(b 154
(k 0x32576910a17d9641663659a5a0a52d1c542429ee649e43186a3b87b964794295ab1)
(b 166
(k 0x4c4308b20c8a258896c14f2bb3dca50bb3c863c5d5127c5c58a96aa33152c2c165623889e569823092d48cf75454afb099419465892d28ca74e4c7319793b88ba64a94b54ac9)
(b 130
(k 0x8b9ecb23caeca53dc8486e4388296461106a58c9d23ca1a16517285eefb)
(b 202
(b 124
(k 0x11c4f0a927946868b23b8ca434611954a431f685a2e488b2539ee8c88b9ac873dc611954a51)
(k 0x3ed0b4c49934c8505a9ee27a1a4fc5da61ee511052886a93c5d2d0ca30cc61650d3148d1922e93a5b0517993bddf6a5))
(k 0x10b528c23ccc41e4c285992d714a9886a548a95044dc2992f705929479a08e2b09224ca92236b1504993dcbf648c26097685)))))
(b 100
(b 174
(k 0x1e2c51550d3dc21ac9414aa3c9122c4291acf54b4a27b917264b53dcca23f173ecf74b5272c832b3d2d0f1639465ecfc6b3d1718fa6297b1692aa22e22cc5d314c899cc4545719fa5f053265aff)
(b 160
(k 0x45cc9505254450d14e8a9fa86bec0a90d4a33d1f44d8bb4c113099e986789ff27)
(b 188
(k 0x2161ac91fc9f48d2736c6da1291bed41)
(k 0x82a4f171058bb4cf512782a4686bec25e7fbecb241479269a69f1058b9fe7aa1288a428aa1a0b2428aa91a1b176993d36c65214ff1e43e5099ea467fa228e9b659435f6b5))))
(b 76
(b 124
(k 0xf53598e631347d164939dc89)
(b 160
(k 0x3bac4ad0d44d3149928cc115175a621e86a2c9828cc2cd3)
(k 0x1630b1f638b34852444d24a27d313d5155d856cc52d264c127e16162632b5f6ff34c3b9664f95665a7a134710a46b0d48f5d84d4c87f164ad4f562eb)))
(b 124
(b 75
(k 0xaa55ac45919cc54b47121491028a8d965a9ee154593fc7127922a9)
(k 0x109358b2b50a9288f6488b283194890d67fa1233a8c848d6439324f9562646b27d7a1330b27d8e06b63c35054bd2346425e8385a32f501aeb70b9fc254663))
(b 88
(k 0x1946b2a455156ef05556a64156a96da7a77a2e8584fbedd659)
(b 82
(k 0x3183b974b51543ddd6cb18982b10eb2ecc11887b9d66b3199a991448ba4a1194750966a7cab4f5f66984faec9975855ac4a12a5ee59)
(b 58
(k 0x449d65b10b3ad05658ba3b9665490ed70a4c65122c835ac5f65a9d6db)
(k 0x33ac47127c0c6a71dd624489e56966558f4163312cdf619c871ac9f4493149416562fb32c9f18b6c284bb3ace22882a556fb08cbb51d48df675a7c7f264b2284ab0dc5905393c77548f46527d12cd)))))))))),
(b 102
(b 196
(b 125
(k 0x11d30c38962619462fd11454a334d45070bed9e461a449185471f1423790a96c3cb9)
(b 153
(k 0x90a56a7c452f4951f0da6c91651c74ed48c93a5e9683648b42c751148d2fa39370f)
(k 0xa54455d0b1b0e3a90a0e8fa1b2515986a8e91858c3622b3a4a5563a8793d52d2343e4e9f08b30ab26c97a085908da7f5893ab5)))
(b 100
(k 0x99a7c27d05a38b591d64545274ceba5452724733acc5c2d4b9ac91a628832d0555d35d2bd4521e2e5aa433d28eaca7aa2a5a566466d862e4cf545cbd485594b6aa2327f49d1756d3d2672336ebb25)
(b 64
(b 202
(k 0x2352549cc52f3114155d5150d47c66eb2beae25651acbb165caab17)
(b 188
(k 0x9fa2e93ccd211fc232b94597a345332f6aa6c9174351f4fd1c08b93bd4ad5c96a5197e6c9965eb6c9fa8e8bab323)
(k 0x2cb274bc2fe4e919ea86b1299d1459e4f4d155a3a7e99a5665a4e247272e533a2c5c4668e9bab69983468f2fa6a961a2b9364bd284c54ceaa4657956c8cc8c82cceb321)))
(b 208
(b 142
(k 0x24f1d4653d1728ca8e8396a5e9968fc945f63b0f)
(b 70
(k 0x4cd893d50749d3d11962aa29fa3e83cb461899a4e8cd76ce5fa0a16a53cbd2baac5c2ff5d93aca97a2f0f)
(k 0x3fc5c9294e8b8bd274811c47528cb12253e08151cb51d828a3c5d3d47d0f3fa14aea0a9eaaa8381aa049d2253e9b)))
(b 52
(b 192
(k 0x9f9b4c7535475658562d0f1b7455441471f5448aa5a8b552aa5ca9a5967e8785cc750d4650f32e8b79)
(k 0x8ccbd27564cb0d197a46aeaa31741d4d28ea884664668cfd5132ef3214cc24f4748d33aeafab88a3c76ca8b86dc7517a285cc353347cc52f517566ab25))
(k 0x4564e9fa0e86a47250bd91a5e99a0a9ec84102c3164a722ccb2e50a0eb3f369372d))))))
(b 123
(b 100
(k 0x2f42247d5785a56aeaa297a3289aa2f5d46cf4b50935c83fae4bd1acfa6a94660cb4464d66c94e5788ca8ca72e53ec5)
(b 94
(k 0x7b93aad514653d28ca714eb9344750f22ea464f83aa35a29e8f6a8972ad05d4493e688923b9b2af)
(k 0x28c4694625a63224cd1b5514f96abb2e4af29c30d6a4f8e23f83aad4ad309121514fa1693a32bb232ad176bd29cf2a1)))
(b 130
(b 100
(k 0x22f515aa16589fc494bd3fb6cc3224c1)
(b 98
(k 0x42cb505ac55262d4fe5f9126a9744b95e5e9c41b27f5a9126095e5f97a8516a5ea4e58b6c216f55897a748589fd6b51)
(k 0x4c4ad4992e5788d5445e50f88a3a92a2e854faeca70f236853a24812bcba27c872e47b22c8f2aca72250a11142a7d4922cad494eab1)))
(b 179
(b 196
(b 74
(k 0x2b50b14a4e962b52e4529624d9b638af49183cac49d216a26d972cb)
(k 0x4d4b528d6309d5a95e4d94a60b6428e165aaf414f355895e5a97260b2c1b4a5438f262ab214ac5364bb2e4284cabd859472f56a1629d28c58a6c6136cbb2e59683))
(b 100
(k 0x6c90a6d9fd0b315274642f5b6aaad2ac9732514e569625ea8a16a214690a42d8b3d)
(b 76
(k 0x4658a4da0cab24e4d8fe5391abd0753f9266294e46ad459e6a92a7abb24292a4662a9aa895d315232367a65849e47458789ea9cbd48d052a282b2cad22c919d66ab1)
(b 64
(k 0x3656aa126d3d2fccb314b912e4d916518fe2d5429190548ceab1)
(k 0x92a7a5fac4ad1d44153a58a1448d7a5c8ea9b058b4468a47259fa5e85826e42b12ecb93167b7905c9b4cb4e95a60946bc887b2cad22d1949cbd42d422bab2c95214d53649)))))
(b 186
(b 74
(k 0x98ac4ad3d5234142c53e82a329f9a2bd2d42d4b98ea3e828b16ca46163512e59651d2f4dc2e6a72d8c8bcac4a55457a7f13f8ca5682b7c2f3194168e51cc59885ed9e4727)
(b 81
(k 0x2f4b12fc9d29424ae4b52b4af1679895e5c94a628ed828bd2b4af91c9c57b7c4e93e57a0a2a29b296465ca9c0fa8d5297e5788d26ca1588ad29ca325cb52bd8a18a4291aa5345727f)
(k 0x4145297e4d9464760aa72e43663aa3a7e95a6e8282d63a5ea9cd93a4cb354b9b9896c753f4dd2b2f505a993d4fd574de327f)))
(b 74
(b 192
(k 0x136811497a628c552ab4a10fe519425ead427f225696a65902a8aec25e8e939964f97ab9)
(k 0x119098b3f0f42a3283aaaa6c755914587a47272f4a4a62172c5344bb2d68e2d4b9275b70b0b52f61eaaa0e364cb8e9ea9385ad564735))
(b 183
(k 0x216eb454d549554a4a62c516adb0a55a9772d09f5d97e58d44b9)
(k 0x3e57a7f28c42dbad948c177174fa5a5f96291951464fee929c8fa1e8b8f98ca0a918572fc9308d529367f29cdf5e9b3470a78fa468cbd45e65aa3a6e9f9ea45d595164727))))))))⟩,
⟨(b 105
(b 76
(b 123
(k 0x1de92a1e10b9695cf524c6f98a6c494924fb3490a4ac92a24f99227e064150b1965a68bfc8ca1a85a3a24e6f20ca324e2a87a6a15c6717c6f1ac2f8762098e7ef7)
(b 156
(k 0x87ca4f7544eb33cc5)
(b 189
(k 0x7b91a2291ccf24c4f1eca305b3d4931ec9a3586b1bc8e1cd466687b95c7b314c933cbe27)
(k 0xff3dce948cf91477c8b9bdcf950d194162a3acf73fcc9315259197c98a52929d6a310f759d22169f325fe669474f))))
(b 131
(k 0x3e4eb44c7f9366d99b191277fa5a8ca1a1892275b4427edb879fe89a5a0daff3acdb26d1398c2c455fe5591989a1a8e9def7)
(b 86
(k 0x9f1ac4f12f87956db1b41f311659d25abaccd222708358829b27dda0a335a6cab11c4f334619296b130554d8da3083128c6111c6d31e4a0826126d2d27c589b4e198bfc2c556669fe3fd46f7)
(b 81
(b 94
(k 0x2abb4667991c4f28c246130c8e6308071889e098b1c62ed249b657)
(k 0x87b6d1302b9cd921bc2095c5f3453f3e4a331cc2ff1f277a1e9f98ecd064cbdda8a9f278a525198e28a9cbb4f907ccb59287c4ca30e196b1dfe669de55))
(b 71
(k 0x625719ccd3b4f926cc73244d99af306d7f9b6c5)
(k 0x6dba4f744c3b5929f8ce519ee93b84ef06726c4924431d3731504ef40dc2518c2759b67b99a650ae05523956279ec8f268d6339f203e554540aa574561a369f291b1c07e8e672f86d99ceb3fdd2b5))))))
(b 65
(b 123
(b 160
(k 0x9fc34216629a882cc67e9ca1f1d09fc163a8690da3a131f494414f27fa7f2316a3f8de389462aa791850715)
(k 0x5aa0e96a064364ac92450f02f906c95a841a5ac9244f570a1e6b93f13087a3e9fc1487c556a2468fbd5c2106f535c851e46d92bfccd1e2868a8a0a790c53ccc5fe36a266bc2cd1))
(b 99
(k 0x9c892db1850d35c910db5a922ab0d73d912419540c5b69c88330a5aff10b384ca06a6b469de41a6c7f9a67b9d63f9de79)
(b 111
(b 166
(k 0xf93b515037418be679f258ce422b3158841ac4c2aaac21ec8317d93131371399e979da7a817e2b474ee7e8e8ce2c5f27f)
(k 0x3dc4f8fe5f1943da26162551e48375821c24836d8db2f13e6485887c9389c341e46d2f8d606f9dd1d114d469c25ee6d803a1455109328d649184cf89aac67))
(b 81
(k 0xef147899fa8889b848aa44e3a3c95c1e6127aa3a509fc8900fbfc314287cbfd0933caa2787fc4d361fcf25f)
(k 0x109364c13d4472a48903f9e612239fa589ae3d59e7c97c1f27f0b9561bc9f1fe123c8f31ec6b2386f1e47f27cbebd)))))
(b 125
(b 113
(k 0x89a3c5b008d6226c4d1e8d1ea2fa4e9fa1288a0c65)
(b 86
(k 0x19cab3d49f1cce91fc3e4de212b51b913455094451d23a0c3ae167ba12908e97f82adea88bb40daf558c551d151494927799ab1a5e9cc26268f216899fe25f0944cff454ab138cea3)
(b 71
k0
(b 77
(k 0x2d48f8313fe3ac384ea307ef919c7ca5f09109479d241bb43c91e1fe7951844e126704c4313d6a0dd073f)
(k 0x8f17c3b49c4316c7f1131ba0c23dea849d203b3f9e46712d460a37f8ccab10d6a0fd2324e1fbe44f4fd0928c48d425f8be848ff28cb57c8cd071f)))))
(b 70
(b 111
(k 0x1fe3f8ae379ee869de4695643cef3fcf659011bc4cf3f866558861e23b43cef4997c5889a1d97a1e2868ecde3c84f0dd267f811c86b13da3c31d114750904cae052b112cab13c4731d1d3d93e6b)
(k 0x2a4b131cbd07baa4fe4491c8d1e40c760a34f62d83dd82ab27cf26b0e13dd0f3782a779d2278d60e92c8cc165627488a6b13d1a6885f216c724c7f34cbd3bce9134f28f))
(b 120
(b 76
(k 0x1465f3b4f907b24847c431895c3509e7b7b88ac70912f91e2630b75851c8d273e5092122fa4e51b1dee27)
(b 160
(k 0x2d44eab046ad50b1320c37906c7)
(b 196
(k 0x8303299db666924e116c8d020a34f62d906188de1da1410d2fc4ceb0c56a46a4447c4f17c7b4183d904313a51a9b)
(k 0x896dc3ceb26c4850f6d9d63138443e168ca266c83dc3d6a7092409d2d5056a709a291))))
(b 188
(k 0x1bc6b1e48d31c7d22437a3c8f889c2d1143d1976a467597e83)
(b 174
(k 0x106a8bdc2c67263a5247d29a8a4f0f1da2b70f3f4f3544651d876a0ccf444f35449f31)
(k 0x35c24bd17c41506c733c39e5298851e2abd3d483083a3b1e1f1924694ba41070f4e5355d8a8bfd8e47843c7627aee26f7)))))))),
(b 100
(b 196
(b 113
(b 74
(k 0x2a30b25aaca3245ad4892c4e1232a945486a0e979e2459c2419331348352515486a213b2f25d211872722c78a0eead1)
(k 0xdac717c9d4545a9061e25f4cd8e4593a464e14cdca868f4309624e9666889b210de4291a348c2a9))
(k 0x1522a47b06b1a8923d9d46d56b0c8321ca72c404354a3f634f89d1d4f653acc0f63d4f8da5391914b1ea9c249eca330c15d86a946851a34832b486986a395a419ca7b08d26a2ceab5))
(b 180
(b 186
(k 0x344619665caa435134b71723d90e539c268a6c59264232c75c9625a4e7585754f56a8d)
(k 0x5aa2d470bec71ed2f29d27097a9d6a6394654a4ee5045ad52f5493d2d4a72b58e589ca8d035cbc8322d6a30c1ae66b951d1949d52e1))
(b 192
(b 86
(k 0xa331ca90ac93e024393e54ae451a6625e833d9ca242d520ca34551620ce553a32b5)
(k 0x18e72e054742c30d5a22c8521c7b5a94e4185cc54a931ce528d6408b80aa5022a9191553630c4593eb531c68a8e85a32b93a94f210812148b29d6a548c327cd1598da454a94849f13e7542d729d))
(k 0x4eab2589672f09a95a671d6b3150569d6b21875946b1c564ea5caf213fa4ae424ead619d70246827a7f5c9868d1272d586752dea321))))
(b 112
(b 151
(k 0x8caa48f2fcc32d43490243a8c9726421e49a24b18ca22a591e2228970847cda995a93f43ca31ec633f4b147d112d5a2a7)
(b 85
(k 0x2ca9d2108928d175696a26a2a389aa5e9627e99c132572cd5a539465884dbd5152c4d15ca0c0ca8942d015694614e656897a91022c5d02173214b53120ca244841b450121cb12d61e08b312e5c2a9)
(b 217
(k 0x5196a478eea93c419d36519324c52243ce154af4fd03bb45524bae40ce8f4093649922a7)
(k 0x32c647b90ab40caad98a44244e1554d145432a2e68a5a87aa32156a0c344e14992e8096a61aa287aa4fd))))
(b 94
(b 108
(b 125
(k 0x4911e909d51543cfd0ea11551c652f318a8c3c9ca2a458db314789c9d4fd0746d22c8da48296492e8ab614fd4914642830126c3212e8da16190cc48f39cea7e8d29d)
(k 0x7297b3110610e631ec9722d7a6f94625c8722d731922a5e9068b9ce3d5192f642549cb0101d506ad5990e5fb441ec3d9bc693f507599729f))
(b 132
(b 110
(k 0x98a0d012b46f29c9722425e62249024488ece559415273d5494b53a7b1a427d8f525314e8d2448c25e996184210f4551c465225070f)
(k 0x1069d2ba1e348c2cb29c12191a04912ba02348939bd0f1a4fd5fab4931ec41834a5c653a8f653a1ebd))
(b 180
(k 0x112b92f42feb645a0265946539660932122d728309929c8d5e96644b1c4c4925c94e4c8d22fc092631a4bebd31c27ae5c2a906b465725397ee5)
(b 196
(k 0x20c8c922ad856b848328d1927cea45af4a9048acd3a5197a0d68a9c32d5453d0f46756831afcbd549a41ed3d0844939d665f95222a639ca3690f19116e12a412506cb27d7289)
(k 0xad2a561244242b35d6f2a0952819ce092ad13a419169e90e70ae49f30ce531ea28915a070994eb2d5e94e6395299)))))
(b 108
k0
(b 88
(k 0x5f2a48928d6150411a9998af487a82acb024e865a8ca924c9721c9d08da5e8b34a7cab98aec28ea08d25d4b61e07a9d2a4bd20c5d134228a70765587b539763208a9729c8b2ac3d1d59685a2662b3)
(b 96
(k 0x6b8193eb932ca70cb5aa65490f6539965f8a88c559585490f541a6aa3a121c6fdafa2b3939d72d10f65d97e549565388307633a1a549163bb44e53557331)
(k 0x2b3174c499072c5d2d504751c51a879129f069a0887ce4515454168ab23091a2ea9cb8445d6581505695562ea481bd72d10cb3a92653a248d05ea7cc325c833190e23d0f28d965c9a662a9)))))))⟩⟩,
⟨⟨(b 99
(b 65
(b 86
(k 0x1eac723a6397a359fa8ca1a13a5f6f1ea8e98e7ea5e84c548ea127ea32dd0f7388faa1a1a0c97fa271f5e83fd6aa53244935ceb32c9b464f7418b9a87094750d31cd73f)
(b 92
(k 0x1e58e5596a41c8d9d07b8e98f6f4248e81e65a21b1e3e8ca5e55c5439a3acf0d63c8764893931cfa3883fd8ea144cb751d073f)
(k 0x1e4194f24d84da44b707fb1e3e699e506a133c3c86b1948ca0d367e99e4f8fe3e9ecc5)))
(b 77
(k 0xf746c349b3f48306b468fd3ca0667acc416120fa5b1961a8e86ea3a837ea9421ee991a3e979fa1e4b12848d324b38ea8ecb)
(k 0x8343c3f9073f19c0ff8ac74e93f8b6a137447936b3314cf29419d4a388f23f84e05b20c6b8ac74e922a7aa0a918b6af92374a8f3f2ad968d)))
(b 87
(b 155
(b 92
(k 0xafcfc7084d4662675a0e85bd442c239f896399565c9d70925efd1133699a488fe69b1c7fa1a8ca46e9)
(k 0x35cb92c418ea5629366f0bd20d36548bd529729321242cfb2c4f53bd365b8b23e9d20e9709070b529ec3895604909c4736ac4c73ecef4d8b2548fd45d0913163a26929fb0b3a54a8d))
(b 123
(k 0x28e935ac7b1bd234251514f48cde3da32fd08a96c67499320f24ccfcf70d)
(b 171
(k 0x2752c2cfb3ac99454949ba33a2a1d8b91cc6b12cdd0992c9ec4f4301bcfcdb499ba265d655c7c6f0f75f9b6759134bce937a2afd14a87a4a7d92345d1b4a5257784bdeaef29517496270d)
(k 0x4351add2acb9265433d4cb0b11edea1967337a3e7d9bb2311346a3a5496a5e9fa379470d76589a38906f51071d17efd45cbd4c94b15))))
(b 81
(b 155
(b 92
(k 0xc63fb1ab3c24fd3d4659ccb91fee91258aa3e949fe42cb782a5e7aa32c7)
(b 94
(k 0x899de4737bf42166d18d62f52f40dcf65f89e599262529291d1718cdf0913e85a0a8fa32c7)
(k 0x59a12910424ca249b5768d304bd2c42d52606728c4cff3ed2d45d1aa90399ba6f7e96a63a7c213133d98e318fb31d090d3849fb1312547e8e74a327ec2d1aa5)))
(b 123
(k 0x48d193da6ca52128ea2a8ca84b92642951a5b966628f6488f74151b4953345542630a17f94a5a8fe1f8ce5593e0a5b78ed268a93223a99454912ac8aa0a919ae7a87f5bd1548dfe78a84c71f)
(b 131
(k 0x1d7091366344cf50eb84a3a7a8c64cc7c4c9a2fd)
(b 171
(k 0x7b50cfd11f5ba5e48891559366311f829faa18763f82dd333f374a94bcab113b5a6d433199cbf0ab5f9ba1eedd2fce94bdfa47)
(k 0x89ad63a6350ccb0234e6fd37c8c18afd18d3fa39962ac3711c6f7a8b52fc9932e3a4997315)))))
(b 123
(b 89
(k 0x1867119476599fc548fa3897aed09c33c34a5)
(k 0xde0cabd1347d13c379c5365a9ec7f2949f0792d4fe10d35ad4652f4713d831c8d150bd3dbb47137a642ad6a509365493e0f6592947327c9a1bd7a388631fca5434d68d))
(b 111
(b 92
(k 0x1da498dc9f091c35093b5566f19c50e1221ae92adda8fa3a679ec0c7099f8154d7090edda8f9968e9d27f)
(k 0x8e8a99ea10473da44651ac09c6f1fe7e1b8e623a465485e98e2a4f8d62a4ab1cce91adda8d1567699a609425e87693))
(k 0xb148c7f379b25493e470a9454f53f94a489369fa3a6795614ab10b13694a318f69926c5daad0d849ac9302951b091da932a4ce023a6646e94fc6b109468969f1da933781ecd70911d56bd)))))),
(b 102
(b 196
(b 111
(k 0x30c6122c9d3d41d57aaaa2aa399a0c28d4593a7f04946886a352f34a1ea3)
(b 125
(k 0x755c8d29b2bc2469734a8a6190a50a0ebf2cc425868a8c387a3289)
(k 0xc2b32e43f55e5395a0d293234a34357a1fa7120d0f2f573192fc1a67a09b7e907195c89e9c57a5fa1c2fcb32e4e2468fa3a85c91a2930a1e4e93d30c75274b12e4b3349129f)))
(b 176
(k 0xaca5f850a3d06329f82cb465f4921a15668afcb52f646bc830dd4a4b45594fc914b65e49ca32f4a7a5e66a0d0532e3345)
(b 188
(k 0xa3a4e1ec650d42427c7121c552159ea494a0a2f540d1d4450d5ca47451638cb1ebca869ba4686830de41474f20d1697c64cd8c30da294914dc9a9422e4e5197a849867a8d)
(k 0x1798cab2a0c0d0d475236054d2755147d492342d7024687cd55071b25ec352f03fad68e0a3475557b19ac82f53f0d4451518f86a2a9ea2291ad4187790febd4f51a30cbd67852de5731932e8b2d))))
(b 130
(b 108
(k 0x42d452848911fac9360f745929e4b903ca9ca1618849ec8b2f4b921d364296b31)
(b 94
(k 0x464b9939965fab40eb0b529724690a87a7a6594e4393e0b9c5a930b4f5252340be795294f318caf4af)
(k 0xae8591e46afc1fd062f8b2b52bc109539fd6a4991e0d7414952727c42515978989d61682a467f5e912a5)))
(b 165
(b 181
(b 196
(k 0x314af0a395906b3a2ab301e9ad66b10ea81a2a51af420c2f9069d2b4af4d962b9)
(k 0x59cbe8b0f2c4bd48d074ad5553457895acd4d315466797a5ca2a91c6c46d665694a2569b5ea460ed5c91a8a99e7f588c54dd2f43ca9c54cf48d4741))
(k 0xa0acd0d43cd142c8d9625e9a283972136b92848d274c543e172f0a3565665e95e3a972b38294febd314af0feb98588faccaf2249d2e59731))
(b 179
(b 117
(b 94
(k 0x204b32e48d232319224094a5f1963f9be4894f5b2aa4191a48a2c1e61617252d555d989a287a6a75)
(k 0x7948a9cfeb32147522cab146459563a831a8c5920c753ca8424a8b4690a328ea86832a2ca71d4b928d0d5a8499648b28c6165a98a069a9d4f2a5))
(b 111
(k 0x10d9aa4ca51fd2f2e51920c4d4f25191655b2cb11478ca462a68b17c9d4267a24546359261ea832750997956a7)
(k 0x24edf5fa16b1274d1464cb0419b3254654630e41a342c67b1f1148cc3cc52454e11687a8c8926d1f65acc26d626894a465311d4d132d3ab9)))
(b 193
(b 74
(b 111
(k 0xfa7b5293a50a8c2e54a519424ea127f)
(b 117
(k 0x8ca8c8d2441455a678ca0d681ab49f28cab3c91a5ca6c43cf285aa28fa8449e324250392a6a0653cd648d4b616a5)
(k 0x1432d4650b49442d4693a6ac5093a0d094f9564492641d274d50f568d114541c64d932d5943d3551acc718d6929966893eb9)))
(b 88
(k 0x7ae4442d1a53942bd12756a6a849264497ab33145393a49946b5)
(b 96
(k 0xaaa385ab4cb09b98828e32293c92652acd0f2acb9)
(b 85
(k 0xa7ddced48c48e068797347464465f2719da91c9c5a9725fc7453e16f5)
(k 0x1273cab4a531484a168ca1f7129cb906b5e97e58a328e9ea3f9735b05a9e6a25891a52a325c8a50698c9ea838d967a8cab284930f30f2e56745)))))
(k 0x9f12e4389d4f9128784bc3d96b32aca3093599462053687af41a61a149163a946b5))))))⟩,
⟨(b 75
(b 125
(b 163
(k 0x222a69d4b32853f1bc3265a8d11ba6a3a7b)
(k 0xa7ae56f1ecff2a26d9fe15c54531b795f131f52525aff2fe9f1d414445fe049b3c951d32626949b73f10f7fa5e29eb94bc9fa6e87aa34d50cbf89bb4234b1899ae3d9fe3c95143e622268d649f723))
(b 146
(k 0x91b5cff2c29289281a5aa49226b93677c4c0eb2d2362678a0a7c9fec9)
(b 97
(k 0x13d8f936af33c6f0578e9f27b29eb9)
(k 0x1d693284ff13f889e2475fe4753f728a7bd52f3941ec6e5ccfe266b0d6127552e47b1acaf175078e97e3c8a7ae5374fd43175057684c566cf2347b07b64d45f30b))))
(b 81
(b 59
(b 183
(k 0x1fa9f4f4794648b05d45aae6695a3cc2c2a93624922669ae3e513336623c8fb7fa4acb)
(b 63
(k 0x47ca526c591e4cd0557c9363cab43e57e509728b)
(k 0x2b4ed3742b53268be456a5e1b8e642ccb345f22f2e4a50769cd960f2ad47c3b3b5f26e97252916471236589e389425f9c24f8ba3c8f60494d8aa66b2ca51e4992fd5b47)))
(b 131
(k 0x2eceb899ace50f937a7c49626759b65291336c79294cd126630b0bca6e266d9165ca5e789d6d1)
(b 107
(k 0x2e5a28599a4fbf42e4d63dbb53f1fe68a7a66a626494b1f11da7a62189ae7c8bb1ec756684de3e2d0ed234fcf91cdfecb)
(b 155
(k 0x249bcab2e42e4cb7aaeea38dc558469ccab3e4dd13c3b37972170dd5f8399bcdd4651a7c88ccbcf68f97247)
(k 0x55a1e6f1ecdd08f97e7e4d9568ea5e7f8734bcff0e65fa34ab11329cbf1f1fa2eafe8f86d6885d65ae48f150378661baa2ad4683dab67eb1865c44932ac7f474371ee3ef9)))))
(b 105
(b 63
(k 0x1e5323f95c4747c931ec3c9363d83a95c9b24e7e0f2cb3456724e3ef92268c8fa2325d1e516369224c926cf)
(b 59
(k 0x124f29b0e4d33ac7d13e6dbeca50f2368ea3d922d101b4f65d1fd96688f245932b11940da9917479458fe4f9223b)
(b 131
(k 0x36cab2fd0b27c93)
(b 51
(k 0x1427f019cbdda8a9f26f0919ccde1bdf268a328e9ba7b)
(k 0xca7f1f46b2ac731f69f8f62da3e588765fbe43d8d65882e07e513f8ca2d8765f8358dc4951a989923ca1e588bc650ec75a7e878763c85cdeed)))))
(b 141
(k 0x679e423aaf3e47f8593f708e63b11a7c99e579ac9f059e3f0b8a9c2385f21171367a1e9193e5f)
(b 163
k0
(b 63
(k 0x9311cb94652307f9ccc935d963d99a7096f8c9b675a46af05fd16d18999a8f8f275b3c45a4a65aa28f9a2879fe91861a171327c51cd18ebfc4f9731948d5e2171305745c6529395231ed9efd)
(k 0xaf10ba89ce99bb4e54dccf08cb6cdd4cdda465130eceb3fe2a7291ca895e4f9a267a331d1161b855b2d2f2e4bf0ec737687f6785c9ccab39cbf3355ef5))))))),
⟨(b 86
(b 124
(b 49
(k 0x97a3293d3ce51524390a248ba2ba72968e31d11f4769eada5e99c343e8ee318ca2e8f238c8c388c63c906268cb15093cce168b83189dfe868771ac63194439c6273f)
(k 0x125249e4338ca3090a3c9ec5d2a4911c42c6261698a9ea4a8d843aa449175ea38835a7aa9314ff1ec718c8239550a51))
(b 52
(k 0x3acb53a4db35c197133ad6252954f7087ac5d66d9ee8b849deacb42c651c4bb89d4432e267b9767d9b6a91d63f8fa3c8c6418ce328269d48319c65898e22f51d49c4f20def15)
(k 0x4f4523f98491154eb0f73093642bbc0d6851887e3f8ce7b952b10553d889aa4c23289a3390a0aa7518c7b1946b2447f19ca2a510f1fdd67f92209b151c4e7385ee79)))
(b 77
(b 76
(k 0x10d0ff87a1a929c281c8d193e4b3294d71766b9667f1d29e9e6e503f87a1627f2940e3a7ca1a70bdc11cbb428cac9)
(k 0x3d4ead7184a126c5d2148909b2e9425890a7ea9ce13241c9de4494a2943e54a44c9d0b435c210e52a147d2259265051648392ecb11250a1a67d1954ab5))
(b 98
(b 76
(k 0x1765d214490bd20cc628876124ca3e8cca70ca2e9ba53996428b12247e6891417576cf1293ad559390a7f9a21ef411947d3456e57)
(k 0xfb244751945d2dc7b9b67d87b8cab74a4d78b92415d0a48b441c8c2289aeb1106489b6429ae89))
(b 83
(b 56
(k 0x1ae49094451c4eb3dcc91e44d154911945d30422679b0c92579ca2ea6c1ead7244716496e8984a6994a4d8eaa90e232a1e678a52a4131943b2b84622864adca57999685)
(b 112
(k 0x1c41f47123a1e0e4ca358cc03a79429360a8fa571741f4e21947d3c8c2429143c90a388d605445184faf3)
(k 0x2e9e4490791f8fa54854a44ba3288a19ea92c479388b11750a5f04db3cc2152d711ccf3894a2065dbdcb1294f243)))
(b 101
(k 0x2a49b21422552428b7a2b1d1ccf98f84497c7d2cc792dcb19f914428fa0fab73c9fa571157b9ca7c9b2f30c94890a1f32744962c5)
(b 107
(k 0x2ba947124439122758865d1d41cc9e41841a44ba8913612513529f6689d66b8a9648fe1ee64aa464adcfa0fab72249b3982eba4e113ccb3452251)
(b 74
(k 0x1f98a830f2449a252b3c1254a4895c93a3a8a883ba42309c66258f7798027272abe4272bb2c63)
(k 0xf31f32d0f13d7b8fe249366da26cf2dcc504db3c493890632865528d920d12124e52dc1cc869fbdcf263)))))))),
(b 176
(b 154
(k 0x8eae6627728d2923a88a5a9da534f4bd0d0444eeb998a52a1ace86cfc51e526d8a3c7d214a68686c24b396a7fa4b23)
(k 0x161449314be166893691b6cf52ec793ec53efa9c8db4c52f85829e858ea5b3148df6a583b57f3136cd10d136a226dd252393bfcd32450d))
(b 164
(b 166
(k 0x47c4b6929ea5e9294b554852703f97f518ea2257973313b48fa2247c7728caf4fe3a8cb248e9a323)
(k 0x2351f3250b26d6123a88ac68ca4e9e93625ec98fa373123e9aa7e14f8fcc53548e229390950d2f48e3692a5aeb))
(b 188
(b 154
(k 0x12d649734f7fc752f49d1b0778fa7f113f52315e0f65cd549ea5a4c95a88b269f0d)
(k 0x4448597e12d64c2cf558e9f0d3352f42523465271474fd51344a39ba4627e9ba8f4f1fc3fc7d3b4bd1948dea23e57a7f1d938649753f14f8fa7f2d14f8e9da9fd4616ff))
(b 196
(b 174
(k 0x9cbfd1b4650d23a76a12b93e453dfe88a86a3a769b9fa84a4e66d4433a4284a526d9653ad3d32d0d8ea5e272db4f6333f)
(b 170
(k 0x25a3db252709969a4f1f4651b03aa961a7aa4eb9)
(k 0x2e54a7ca12d34e5271ea52d373d47acfd23888429dc8b2347b085a2a6e5f9727a83f66ec92eea23d5d48fa7e7a95e3d9fc55cbfa295eb4abb278ebfd190b96985cd0dd67ea5a8c9eb1b)))
(b 192
(k 0x10b435d6991275c9512e6165991a8d9a6a5047deb5526ceb7fa3683b4411af91f6168e9ca27f4f216b48dad386a468c84699c42d1f36b74bf127a2aeab0a72476a2369f5fec9)
(k 0x94c2d0d3456154427ac9345d688a32909f2192f57fce507))))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x20040040180000000000000000000000000000000, 0x40000000000000000000000000000000001a0040000000000000000000000000000000) :=
(b 109
(b 96
(b 153
worker3.2.2.2.2.2
(b 171
worker1.2.2.1.2
(b 99
worker1.2.2.2.2.2
(b 189
worker3.2.2.2.1
worker1.1.1.2.2))))
(b 85
(b 99
worker3.2.2.2.2.1
(b 153
worker2.2.2.2.2.1
(b 117
worker2.2.2.1.2
worker3.1.1.1.1)))
(b 107
worker3.1.2.2.2
(b 151
worker1.1.1.2.1
(b 74
(b 100
worker0.1.2.1.2
(b 92
worker3.2.1.2.1
worker1.1.1.1.2))
(b 206
(b 86
worker3.2.1.1.1
(b 92
worker0.2.1.2.1
worker2.1.1.2.1))
(b 63
(b 217
worker1.2.2.2.2.1
(b 228
worker1.2.2.1.1
(b 239
worker1.1.2.2.2
worker0.1.1.2.2)))
(b 217
(b 41
worker3.2.2.1.1
(b 52
worker2.2.1.2.2
worker1.2.1.2.1))
(b 52
worker0.1.1.1.1
worker2.1.2.2.1)))))))))
(b 124
(b 113
worker0.1.2.2.1
(b 107
worker2.2.1.1.1
(b 105
(b 74
worker0.2.2.2.2.2
worker3.1.1.2.1)
(b 117
(b 102
worker1.2.2.2.1
worker3.1.2.2.1)
(b 111
worker1.2.1.2.2
worker3.1.2.1.1)))))
(b 154
(b 192
worker2.1.2.1.2
(b 188
worker1.1.1.1.1
(b 176
worker0.1.1.1.2
(b 164
worker2.2.2.2.2.2
(b 196
worker2.2.1.1.2
worker0.2.1.2.2)))))
(b 164
(b 160
worker3.1.2.1.2
(b 166
worker3.2.1.1.2
(b 142
worker3.2.2.1.2
worker0.1.2.1.1)))
(b 134
(b 160
worker0.2.2.1.1
(b 178
worker3.2.1.2.2
worker1.1.2.1.1))
(b 114
(b 160
worker3.1.1.1.2
(b 130
worker1.2.1.1.2
(b 136
worker0.2.2.2.1
(b 166
worker2.1.2.2.2
worker0.1.1.2.1))))
(b 119
(b 94
worker0.2.1.1.1
(b 112
worker0.2.2.2.2.1
(b 102
worker2.2.2.1.1
worker2.1.1.2.2)))
(b 159
(b 94
worker1.1.2.2.1
(b 84
worker2.2.2.2.1
worker2.1.1.1.1))
(b 169
(b 94
worker2.1.2.1.1
(b 84
worker0.2.2.1.2
(b 99
worker0.2.1.1.2
worker3.1.1.2.2)))
(b 174
(b 94
worker2.1.1.1.2
(b 99
worker2.2.1.2.1
worker0.1.2.2.2))
(b 94
worker1.1.2.1.2
worker1.2.1.1.1)))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closed0

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1.result
