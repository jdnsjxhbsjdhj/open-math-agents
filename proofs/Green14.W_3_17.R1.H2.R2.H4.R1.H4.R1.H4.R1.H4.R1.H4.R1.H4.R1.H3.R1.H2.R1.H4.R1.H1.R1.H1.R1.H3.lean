import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3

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

private def cellTable : Nat := 0x105803fdfcfc7dbe9f2f87bbd5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733598cb6532590c76331588c36130580bf5f2f578bb5d2e570b75b2d568b3592c560af572b556aa54aa14ea55228d44a15027d3c9d4e26d34994c2552893492450a8441204fc7d3e1ecf2783b9d4e873391c4e06e369b0d6693419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c12080381809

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
private theorem worker0 : ((((ClosedState 279 (0x40004182000000000000000000000000000000, 0x20081ff8000208248000000000000000000000000) ∧
ClosedState 279 (0x100000040004180000000000000000000000000000000, 0x8021085ff8002108021000000000000000000000000)) ∧
(ClosedState 279 (0x8000040004180000001000000000000000000000000, 0x21085ff8002128000000000000000000000000000) ∧
ClosedState 279 (0x48006140000000000000000000000000000000, 0x85ff8080008000000000000000000000000000))) ∧
((ClosedState 279 (0x40004182000040000000000000000000000000, 0x288a1ff8000008000000000000000000000000000) ∧
ClosedState 279 (0x80040006100018000000000000000000000000000, 0x89ff8080000000000000000000000000000000)) ∧
(ClosedState 279 (0x44004180200000000000000000000000000000, 0x20081ff8002158000000000000000000000000000) ∧
ClosedState 279 (0x10060004180008000000000000000000000000000, 0x20481ff8000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x44004180000000000000000000000000000000, 0x20081ff8002378000000000000000000000000000) ∧
ClosedState 279 (0x42004180100000000000000000000000000000, 0x20081ff8002208008000000000000000000000000)) ∧
(ClosedState 279 (0x42004180100008000000000000000000000000, 0x20081ff8002008000000000000000000000000000) ∧
ClosedState 279 (0x40004180008000000000000000000000000000, 0x28aa1ffa000002000000000000000000000000000))) ∧
((ClosedState 279 (0x840004182000040000000000000000000000000, 0x20081ff8000008000000000000000000000000000) ∧
ClosedState 279 (0x1060004180000000000000000000000000000000, 0x22085ff8002108000000000000000000000000000)) ∧
(ClosedState 279 (0xc0040006100008000000000000000000000000000, 0x189ff8080010000000000000000000000000000) ∧
ClosedState 279 (0x58006100008000000000000000000000000000, 0x481ff8480000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 123
(b 110
(b 154
(b 153
(k 0x41c24cee10e7d4dacd03254e52dc8d1ee85a222027721e0e9d)
(b 149
(k 0x7bc144e626999de27693939f70745c99a2e939174867696a2703)
(k 0x3ac4d665e9532d47d0124e80a568bbb448e1688a0e9690789a428b849c25134446f3ee5647d134ad1727249b32b1a1696cee06f1)))
(b 160
(b 149
(k 0xef8f8df3720afb21c2b4ce4383d5531f414fb3ba4d171f643a9c0ee3f8f88e498c63790ea3)
(b 157
(k 0x8897b55254a339d2b2740ee938f9ce87a8e958935ea2e21f1f54d2423cf24a9f6378811bd462b69da567738d2657d1751c7143c944a90e318de44d3b5189d9dcc338d2703)
(k 0x1491038fc754d2542a50e9092a5192181cb5010874485698cf28092a16689037a44ee792550151851c7c6f40449a1c9545cfb54c9410f1f24a5aaa83ba4cfb414a28de3190ea35987dc4d7ae9)))
(b 178
(k 0x8d1bc7f0c3408de9b28c1a4ae8f43c20c7e8f91a3a8d24aa9c78841d0a73478e2318959ca7ad253644c3490a819cc3b49d4e3c53b2269dc0d0687)
(b 148
(k 0x1dc934ea1ef13d4a910f4e9267acb4e913ba3a6e41855de28389a3687087c0d094788e748fa7fa5424d294ee4a96849c0d0f4b50b534a77888724c7d535d31f)
(b 184
(k 0xed4999c126639da560abc4de32b41cae833fc44cae9d88e519fe8f046ba62215d464a8f6a71294edfa28e0e7d92a051964ae8324d6347de23b60a77)
(b 196
(k 0x3dc241f9e2258ba8791aa3040bc506399fe870731a8ea3481dde28131a2246883bb4a3946f13fcfd43892c4503394fd424ed414318ce2cc9e76a5643bc5269b)
(k 0x5251f3c43b4ea788d246c44fd1fe9390687)))))))
(b 116
(b 100
(b 91
(k 0x7540c1cd173ecea81b94910698b8f692a0617a9939526f5)
(k 0x3f7b9d2933c49b45c7a90a3d8e94b4ea809e246c4415e2e8da669da221eb1f28e752448d11e12244e603d72a672d3d434c7ca93c50116d266b))
(b 103
(k 0x3ad174b4e506335a224aa3c768729da3f0e5319da6b07778a750246883b94ed3aa6c2a64a8190b1fc969029d195e20737b9d66b26c9d7280ce2f3b3c472badda87)
(b 101
(k 0xeb45cf746c8890e8b8894d92a3b932718de7d9d6174e31648f41c516222da026c912f73ec83bad26f5)
(k 0x98bdc2447b4e835c6c1de3e3c890a8a80c7d2b35bd4788f2e324283a5a48a02eb3b52f4984890e02d3cbd441c9e914993b3b45c47cfd3add292a0e76a02754dacce525499))))
(b 100
(b 113
(b 84
(k 0x3a493049bc4668d9fa751cc8d9ee49a444edae78a2e93b9c4ed1f839e28b907394f189a0c51d16359ee9d85762f1340cff3988f96d036b89dba517075a4c4d031b50618475244731b52722d26f5)
(b 91
(k 0x1ce7b093789d22492239912752644b4ea289024c8749d451265b21327522526f5)
(b 175
(k 0x44cccf1404f52444b50a4987bcb5017aa36113aaa0d1b3d4f149d091ac1e68b419e299a127acedd275)
(k 0x7549912f542d01285171377ba56116e98d8f18b9fe848475f6a393c8338d178f8754241d66e7a9229345c73266766b))))
(b 91
k0
(b 107
(b 84
(k 0x4ec690939cdce8d8249550122506e92a4910f72aa0624925155528090745d1d40cd2f52762983bab546256749550649a2e10224ab4206768349626f1)
(b 98
(k 0xad13b739e27a9ec4963a7e9d22267aa1e9995a3f39de281)
(k 0x47bc48140443de280a4a3aa4c244ee3d8e6348e911e4989e41bc4891a5013ac448e9ea80833a4c7b20de21a47b214832451b888811d4e91a52f1ee92bc517968751ec8303ac7de2349529345e766b)))
(k 0x1ec83245ca5d40ced24a72a068ea167e9d2489da22d091ce766b11641876a14614949109187a065691b2b4f7244fb1f9cee540a023b532a3))))
(b 98
(b 107
(b 159
(k 0x7b936499ac8322422e896c9268f087c9502809121267922443e4a8ea05ee4d9dc309063b92687)
(k 0x5b9dc9310276a1cd90571bc63478f6202f71e287a04ee3c5173dd0ee746c408f13ba768d889bac7745d0e83))
(k 0x125236378ad1dce743ce946d0231a0244c0c911ce3b90675873a36570e7288c6d943c419ce774092b20cd939c485ef1b37b949902bccc83408de35d3b45dce15e36ed))
(b 107
(b 84
(k 0x3c4d6ad3d43c4fa448d2238ee8345c4b5e292a021db3b44dd275)
(b 72
(k 0xeed746d070f5778ce95a368b9b27fc441d62633922eb)
(k 0xf504f1ae76778ba6746c20af13b9b21c80c66788cecff44d053add28d9d4318d2808ea4891e13d1f44d5b3650746c3a9ea1c9128e9fa0d67978cecce93)))
(k 0x7e8d99c87126f5394f124411d123f81da3d1fa055a9491d394fd1bcd92252213b7ea268da021de0ae50ee74bb4eab7))))))
(b 112
(b 93
(b 155
(k 0x43c246f141a1e83a0529174e910751a2b1b3d4fb)
(k 0x1012453926e41d094550f406727540c20f2346d063282f636b727515345013a8ce27652e9254275098aa4278a1e3a60210b411753981b742729132841c5de647986f5))
(b 81
(b 159
(k 0x92a6a72a0676966a718d01125879da23a89acd0b3f48b23aed117a2a1e3c92325a1a06729033b4e59a881ace02a3)
(b 145
(k 0xa359c553943d010a359c0c28d668184891d3a80c2ce5)
(k 0x2169d41c1f53a7280ab13749faa31e28b9fa9d2f68a832cc28e0e08353ba474a8c9ba2a1f1b09b3a88bd15fa8ea0e1534ebc4d117475768a28fc9d21cfd8596691)))
(b 87
(b 159
(k 0x2a94ee5344c34042a9e6618ca80aa49b)
(k 0x11eff028d22f720e424b4834a420d3a51c6dfa6eb9443dfa1f71343cdd9084ec2441a133737616f10ea08fa2a0c754e92a4d94644e526eba42753942de27e93194894a74a942dbb01))
(k 0x5d8b91ef53a4df4da4e48acc12cc37a922a920c216ff44dba7d9ee20cfb4a5173f46b3a9229d))))
(b 116
(b 154
(b 96
(k 0x45c1ea7f18e0f3b4ac7d284ff1d2a1a3e849ea7fa564591cef11fa2a9e979de424f13b4e540c76c0440566f595915484fd41cf142c2f68aabc24ed396766b)
(k 0x20e45a64f1394771acb72349d284a92cc3493a4a90b549325e9423dcf5444fd40cf11ad073b4e556a1c7a885a02dd256909de84a02f5599324e94293))
(b 160
(k 0x88916632647b0732a4fb2f5ea12d598c6f54dc8d1d4fb5693a7493250a1c0ef257a9423a98e488d64e8105373a9bae91029da2625aa4a06a1ddd3b35a36f559a4cb7)
(b 178
(k 0x3d473264ad20453254081a9a1d5a5096e1e28d4042aa3e489ca81bd53e6b10b409ca6e8ea4ca0231c871d5112349118443aa42e8ea8091230acdea9b)
(k 0x1373c4dd09976a16499fa8089bbd4ed0a9499327690239c1c46dd2fd3c6769b))))
(b 100
(b 109
(b 153
(k 0x20246b9c9913b519113f499638f25ea16830e53c841c453926507638e6599d52909d9acf22d8fe0ab1141cfd276839fac73950341a4e7d84267699a427905ecee12899d481264e69f)
(k 0x1e4244a610b639ac854195a8d204a32729909da0e1646a427d93240a029c9d44451ae5))
(b 87
k0
(b 107
(k 0x51a168141d214b4693cc2264a3c925224ea22707205e6f513a448f2348144e63b90e9f3764e7988709f399e5131a49d3ccc73aba463a227a9460aa8ba8c6b2f5071a502375174bce727d0f01)
(b 113
(b 165
(k 0xdd1d5393d4fd45c8342c0bb234fa8a6e9ce7ac44226f1429fa859eac7)
(b 159
(k 0x2768b92a87088d753b424f2750aa3493224a99398a9a55033514749a2ef3)
(k 0x525154452d4845d3cc993753549ce5041d3e79254ea4387da7c43a0d0b22cdf4e9320dd849cd1b21ce793888a4c8342de6e9)))
(k 0x8343c2cf5)))))
(b 96
(b 109
(b 153
(k 0x1d4e65185d3f50713ca33948941c8c6b1273f8a4c1ce540cb33c8d69b03ad145164285b1e125191b5151342e06e30a4d161259a2ab6a567f8fd4251142d7a47dca090cdcfd156933b2cd4542e06eb)
(k 0x1ae4b39080c951afd3445262a6893a3c98e7513a13717639c675851b44631068ba26849d52143e9245e070b1fa3f4a3446029da92e5))
(b 113
(b 88
(k 0x155d2752123c4e93aa3e9691214475499e40e51a4c9ea488aa951ea9689622edd85902749f6870e9406127aa5e10b46bc5033f4fb2042a695a2a5a25a6688885cd676f58b9fe6b)
(b 82
(k 0xd6dd07aa562e858c73acea8107491ebe91881bacfd9d9c6729093950342e2e9d1073a9c6ab9134b4c78b8ca214fd41d1742dd701)
(k 0x27501425073f50b3d481121748817aa228a9fe858b350d2b424ff42e026b1e2749ea3a4fd4d50b35917425131c48928602e3)))
(k 0x1e30b08abad36859fa8138c8390b49dd66ea2e7190342d173ad3a23aa88eaf54bd2d1091d4aa96a0e0a283d15214b487254f2e947828e5e88a3d171ea63a2e8490e34926e321235bae02b3)))
(b 113
k0
(b 98
(b 87
k0
(b 109
(k 0x1fb0339459080b95d2e72cc9120678922994a4ad)
(k 0xf77a93a1d67b9cee91a280bd49b274ad438f6085d0deea0a1e7fb74ed3f440cfaa09cf0141c27713a192510f92a3e8ed0c92c05ee206928968f44ce34ee2e75bd502b3)))
(k 0x993d52d83a049d3f4f10fd1d4739d8ce4ea026e9d60e77aa4e4316c630dd74a74671a47aa4e75c050eb308bb9e1696902728ba75a064c841b1c792743f67675a0e752cdd2b7)))))))),
(b 153
(b 102
(b 148
(b 167
(k 0x474ac8f2852929c41a5e94a7a968c52e4bf4a6bf57)
(k 0x1229ca040c59cc74db3c53a3a97e44cc5114a4f5272629ba8da520c518a8c789ea94afd3149d0948c9484aae6d8f14951d4a5515facc909114952d84a1e8d9fe3dd3b445eac7))
(b 160
(b 112
(k 0xa8aee832362bafcf519ca71ba948ce6298e7a9cb5711d8dad6fb)
(k 0xbb9f65390e08391ab2afb656b4452b46e6eb9091929373ed57989ea72b142a35746c5f2b83c4a6912e4f543afc1026590a5a9294e486461a248c84dd494a4bd499315e226e96a3691236c549622c7))
(b 112
(b 169
(k 0x98e1d1140d39131afc9ca719d493d420e469ca362632346ebf09)
(k 0x13b103ab9eaa312981c9cf348c9da47090a2c0ebe909227a8b4c0cf59d9f653bc4e52461070940e767a9ca18b0331c2ba5963a44e5af91f11))
(b 184
(k 0xd988a0c9b4ecb519d0f18a419a2ada76888ae47c1d293ccfb3fc374b9399267da6e949b25a99aa7)
(k 0x42419c934251118c736384999c24cce9d3458a9b2fc8f16a12667374db63a52488e6598ff2cd1e20f373354f2f)))))
(b 112
(b 95
(b 117
(k 0x519bc19e76478fa949ca83944445464d9069c89194a062460e7503ad2525afaa21252cb335f1f48f98a0e3dce541e520cb075b5573de7263)
(k 0x3a9446340d390834492293a1c20ea34a5bab50875c922b4a523aac415d220aed124506478d2bf))
(b 158
(k 0x6f20cb3364a722cfb004d22b34391e4596abf)
(k 0x6e9eb4d20698c1cd1236599123a94a5a9628194e2069b24298a06a36e8a5364f741d7212275224e52c483c9ca77aa052904398c91589462b94a419728f)))
(b 114
(b 108
k0
(b 148
(k 0x1cd724396c2463a889e2948b37aa06669bc276427fa4a84a22789ea9a9328194a668c683)
(k 0x2ba0cff106252f323cee7d8bf2346cf507aa36a32b88f2e4fb264f33b8276d647942912e50e059a25e67746c2664a5295c09289445255998e6893a5ca1d06f7)))
(b 108
(k 0x4ed46c53751d26481424408ea66a4f233d4f3075838ce7aa126e9e67d83ba750f5ca9c1f6b94098a116471d4871113aa52fb1bd3a7a8b921c4c5f623936949d4f566932eb)
(b 110
(b 123
(k 0x1312628191e94b8ce541c51926274e531a1e43bdc41cea274913950eeb)
(k 0x12620cee8d93633a0e75a742b9c68f49c71823cb6989a2eb4393631a46b110e40a4640dc64d9eea529c3dcee9a8205070929c4884653bdc9b4ea4ed9))
(k 0x474899cc65986321c672457ab101d59a939ccfb4dd092641d4592859a799ba935ea9c83294a3))))))
(b 157
(b 117
(b 108
(k 0x8b2065197ebb16cd924c4757a499b25185159a512ae0691a6c3ed7a3489328c6b428de2db5c1cb354297245a4a26c414e8da8398e77)
(b 98
(k 0xab1267ba4a419ae385a24895d3b16d81a4a68a1ee310f319767d88789c930ce9695a0a24a4fe62f74650341d351f6419332b2b86bb048f2049d40cde770ab98d368b9ee278de0c627a047524576d9)
(b 102
(k 0x918e848c45ee4da062af0346525246766711e419aea9cac31e22428a2dee06e3)
(k 0x11ee310a772c44e9265e90a688e62566f40cd958a6c214ae479224d8e10d420db242c44204c6774eaec818ae26c8f71976239ee6895719c931d4bb2044f15db2468d940d35494e1345193ba1eb9))))
(b 159
(b 123
(k 0x1ee89265650b93ddcb2530430ac507070ad5368397e879ee6c86cc5c812d4d73ec9d8b66ba4d4ebd)
(b 102
(k 0x5fc95032d41b53248962a89f6bb149409265aacc1d522839bac7)
(k 0x2f51e5a936518e7432fc4cc774ed7e5391d21ebd494e15a98ed70b32d64a6e98e6c97210eb344424c8153b6475a2e6bad57a6d9212568eacca70c48b1b44d94e18853bdd214fd2b4996abd2ed6319)))
(b 123
(k 0x30483021d02e55f962ad047c0d027b8e283827526e319c6d2d49b58ae45384396b0343c8f20cfb3dc2f94e43b6471936839ee47a4d72bd)
(b 147
(b 125
(k 0x19e2e9da455645906bb2f49b28c10f195895647ae4c1)
(k 0xb11025592258872aae1e3b917424a36c932bb0e55683bab49d215224996abf1f642a1e3b9267288cc25b2b911943d265390a969322b4a721d3722c932d5b2bd))
(b 105
(b 125
(k 0x1215a5228caec93047a1cbb36502759f623936b9)
(b 167
(k 0x49ae4dd2d56935c7527b2d)
(k 0x21d76ad0f74388749a1e3ec931cdb25aae44edee8796a6eacc19c878e9c65382ae4271aecb91315f9727da1ca77b8156bb1acc5b29104b5ee7da1c6f2d4b638ca723cf735d260635da1c931cdb2bd)))
(b 183
(k 0x5eab5453747915a729465aa063c90a6097a2d4bd6e966992442469210a9d16cd15d9660574895ae32e44f5665595a870838c976609ae3a9dd7e2e475a2f0343d6a81)
(k 0x6caf47931cab07555a326ea4a5ea6491)))))))
(b 145
(b 117
(b 167
(b 195
(k 0x5ac5cbd2e48f2ec3990228cb54ca1f3507d5a97631b5c45dae2773145ce31cedaab)
(b 219
(k 0xbb49d6d2d44f4ac8b9725a97719176418de39a66d712fbdaae8b8e6ab)
(k 0x25719525272ac3d5129395624e732ec8f55c9d2aef75d07331cab55c7d41f022d5271cc9d2acea8c9492ad6d2da95c64bb45)))
(b 159
(k 0x17655b1c479365aaf4576528ba76e5085759298e9569e8bb6ca1e3b9ef19)
(k 0x34468b326da62a4875c9ca39c9c307072bcd1d428ee49a5684a0e6cc4428ae14e53d4ce0a848b526cbb46de6879b20b9b8b451d43cb19a2b8a3a87da44d9d631a76156856bce5fe272ab28def19)))
(b 108
(k 0x1194cce4e1274ab35d1d4850903bb5d768b926f30bb9d8a62ae2e79a1249a4e5e95b758429dc6f2acb36bbd493a2e538a23a9624c93a10793ce4b14849d5d82650abb5585b2adaf03)
(b 102
(b 112
(k 0xf70e18c9ea83ac6812c4245ea8198ea5091395ea688b6bd4a74860657def1b1ca8e9a22af197ba1e83a4e84a0b2d)
(k 0x40e1e42f72c509414ff41c38d178c9ff2d0e57b9c653a066dbd4348f7969268286981a8a88a0e4b48543ca740c937ab1ce1))
(b 105
(k 0x126b308f498f740c9d43ae48193a489aebb087319b25c9360f32d9725926526bd)
(b 99
(k 0x5395c9304dc0e4e7984ca8e32c10f7a1a060d93ba04a10eed115d0f38632b9119409124c8c23c848bd5053cdca0c79ca047935e06bb)
(k 0xbb1c27a9261ee653053319081a8d321cab950ca326dea70a049d))))))
(b 149
(b 159
(b 160
(k 0x156d733421cb956982559766bd1446c895d9726697e9da329594e88c941d55abd)
(k 0x2fcbd4ecc10bd5dc44db25a348b5304bf2ed39a298a19b034e4c5485114b52b5ea4a040ab68ab94942255679aecc5445b317))
(b 117
(b 169
(k 0x99c0d0f4651110351a22939768b9d7692769ba4e8b9d626d6b4509a9de76799d7392ace1)
(k 0x1dc3ad6a5dbed3b3650f3cc28eae4097a50a4a17abb28eca9dbdc4e4f73ad7a156712763ba56eb4e45d9af17a293b3ac772ecd74b66b031395e9b29294275a560c7652adef11))
(b 123
(k 0xb915345e3a94a4675bed0f0b94097a8e84d502b92b4bf8bc0c1dd5a48a3643982089b2c75215c8a75ebdc9d97a13981a049158d722b56a94a3707)
(b 147
(k 0xd92fd0517275a42918496525ac5c2ed565ab5e3a5ebed07)
(b 183
(k 0x3dcfb3448d156812d4819f62b49107dab5024c9b725285ee5aafc3de4a8191a15683474eb2d4a72ed2340ae408756a057e6ca22bd)
(k 0x6bafcab2d542245199283adf6b92466a2ad1b1d4bd0615197e509825ea0d33390265af1d4a5233adf657c8d2ed453048c8ae8d90ebf2f5ee172a1266072d))))))
(b 159
(b 133
(k 0x3043b956529365396ac7474b11495694e5896abd)
(b 169
(k 0x3dd2540c9307792a9281b14d933440d36889ee6c879ac576bd)
(b 117
(k 0x16158a32bd0889dd2914655bdd176383dcaeab2e4a326d11524529dcd948824daf1d43ceb45cf73657b2521503)
(k 0x22e40a9c478ba40932bf26c2652640972cd09953902b50b555cbf3ecb6264a73ed26b1))))
(k 0x48a329e9c6c28e3928ee3cc74bd0c5988ab2e4bf2f4b547632db22e5897a146eb6293b38cdb4a4fb45d45425720676b9e6ab2fc7738c9b28e3ad109ebfd1736cbd9cc1d03))))))⟩,
⟨(b 125
(b 130
(b 196
(b 157
(k 0x6d2ac952a444d524a94646b144aafc38acc4549b8fad40d7375a8ee89956419ceb7)
(k 0x40e2b1705a5571fa4c1d19033c1d5a409665abb4b749535132738f2989dae93842d279254ab2fe06929035aa26829ce54966dd))
(b 188
(k 0x4d51351cfd3742c5e25f9668f48c495fa74ca41cd5a4d8952dcd62fc474790f17)
(k 0x56b14b7b582b5db071c4e1256463ba5c3ba0e94a2e7d83bc1c4de9a474a4fb47d178289b9195ab50ad23a469488366c4748cdd3f4ad839c28bc6c8f)))
(b 124
(b 109
(k 0x31c5ce93f4405f68b8e6246ed45906db40c20d560ea834ad1763831cde0a3ed172068c9cd62f1)
(b 107
(k 0x15a871ec6d219024aaac771ac1367b45d56631054d9259195a3b9fe4e9cc0e29b0fa467f94a83)
(b 108
(k 0x6b2049b22c06b3ba4de29d45c07d62268b2358ee4e882bed5a73)
(k 0x20a649d2040db07588a24891a4ca6c41d273a93aad1ac951dc26ac77881053a83244275ba9523d563c473254491ac9d23d6223c9d2ac9556b14a5))))
(b 178
(b 94
(k 0x204162433a906338e640aac276e739ae48f0739da369391a95b140f3271ad0227679204b14156b4acd9398ceb51058d9e26d81e4869bbc4e74056a18ee71e5b2b7)
(b 108
k0
(b 88
(k 0x1c48347ce72b41c36b2dc5c9665896f577885e5691c9196e95b646721c9a95a7a84a8ceb92b4b350c2c68a9badde33b)
(k 0x11e2a439b283aac2b93a9a8e128d5680b14276f155a465291abf11f91a6e9d9ce769b6b7))))
(b 184
(b 82
(k 0xf12ace941c993f5011e47f8f28092e708eebf04de56ab7884caac758390294b1c1453cbc53546525455573b6764ecf13b60eb7)
(k 0xe6ad2ac365e26d95684adc559fe3bae42ad4739e5636dfe51cee398cebf0b7036ad5b6559b26e9cf2719c8f218b523d263fc41e92a29326d9c255d1c3fcb7572770939a6cfb))
(b 190
(k 0x1733fc7744d3b09dbc58e7f9b659a0c931b682a76730bf9da2618a87bc4dd95828d5add2fdfe8f)
(k 0x16a5595a5991e9a873ba56efd3b5190c755906a38e67f87ac7c7393927070635b92682a3ea38e623d35464b72ae12f1))))))
(b 117
(b 95
(b 153
(b 148
(k 0xd7589f4830fa991dc8f1ac2764747cfa3b94651d1e1f4a335c3c3acfa35c041d9626ba3e4192aab)
(k 0x4eca30ab9db1c9509dc1e46a39e288a3c6b07d1ac83a2a024c9fe27745264ee47bac5a8fa73892ca6363b9291dc479585256f451b51d23f0f1443eaac0cb078f9da999d91ed7))
(b 76
(b 145
(k 0x95aba5c92438e1e319c335152a2d243acc6b891e87a0ead041905527594699)
(k 0x83154743ad3287c1d010829898e76a3283a028784ccad3b4149da8c95408b748bc4232f1494ed40876c750f83922e1))
(b 88
(k 0x71b84ff40ccf3c42c5e240c636e9d6839fa11ccf3fce3709a438cf1288c641dc2809fa93206319da8aa4a7ea02d9)
(b 124
(k 0x1627d1cc878e66b254fb3ac83065708fa208d64a90693)
(b 82
(k 0x13b1355add404ed1ba0d6ad70a0293056ceced3f68ad9)
(b 130
(k 0x206ddc5a56ad1f5353c4fd0c6839c240cf13e96e4ad241da928f33b46d6b5696e789fb1d2640f276c0d5a7892ae3)
(k 0x206ad3c5573b4fd24d01384990d24a8f140d253e9d6948559a4953649a9ba929f48e49856bc535404d6e3)))))))
(b 155
(b 130
(k 0x535055ad171255b95a47a06e339caa91e3ccac1033722d25154879e56e4a96a21f0740c2ae07154955b3b)
(b 148
(k 0x9523c79494ad2aa2a9d248a1e43cf21d27f92adc58a4aa6a2e6d91e3c9272702a9c5624693301)
(b 154
(k 0x1193652328e819b33b3fd01)
(b 178
(k 0xb90795691e5592a48c7499163034050f)
(k 0x1493a4ab36c93c74990938da4f071065891e359e249cbc0f2b131902388e618db64c874c1c934192519c74a0e7922d1f230932d6320c6879ad6e47a02558732447f2049323d0140d62cf)))))
(b 167
(b 145
(k 0xd647ab4ab2c4cf055d055a87aaad740447957204eb2644a95a8f9a84dac60238d1b47d130959a55a74a6aa4ced05405ae79)
(k 0xd749471204eb4540f3455b8809e4a5039b1cfa678d64d91eb1255c64cba41366a809ae63a8a2dccf31d62f1))
(b 119
(b 153
(k 0x10138c8326c5711375ada419c60aa6ba4835bad231f4a8b8e4ab70c62c8fe41936ab11f1e52b5b96216f252c4fa5292ad7)
(k 0x95c94ee49956f507e95a3ec9526e1364162e38796eaa8ee6cbc441907204ee589b301))
(b 101
(b 185
(k 0x13541c6b3f5112aceb08f3c8d6519ae265d655b750111e1c66515526154aa9ba9599481244ee3ea1ee1)
(b 145
(k 0x23c7d1accf45cd741c33d3b45e56899ae82c64eb1e43851e7a9fe75a4e4c9563fcd94596a0558fbc5af49)
(k 0x3d51d3f4839c3494e531464888147439c90d13a4956458aa8c8654c41f46a6c8d6409af4958bc48ba627e96283a6b01)))
(k 0x2add2b124cfd4bc55b8c6b45ccf384384e92acd924d363a4fd6783baddd628e559c3353f4398fa478d65ba8ae971c9519))))))
(b 109
(b 153
(b 119
(b 124
(k 0x10951d273ac830eb0322c910e6758d63190725)
(b 130
(k 0xa4a0692aace7)
(k 0x41bf441d072f3c43c6127ea0e93884c45070fe831cd373b0739d8c63b8f141d066da4e51c8c28b099da9ab6a4e6db8c0ef691ac833a92e90a028288fced2536d2f1ad0540d13a29feeb)))
(k 0x23ee333d3b1c63a99e5393a3ca0f4936c6b3ac84a8e5197e75836dc6b929c6b3ad666b823e4671afd3b2514697a7675c0c18cdb9ba0e5c97e3b9064d8a3ac4794453b719aeed))
(b 155
(k 0x2b4992aa9a9b63b9321b72345e0222263d548f1de2a48a4b2b0b148824ac4db1e4d23b9331d13595a02719d64ca4a27663204829c6752662b0314e8b8634259e1e525405c63b9af0f)
(b 157
(b 167
(k 0x28a71554752765ca044eada36937514f2b1)
(k 0x3ba057e8aacd0733cd91546d244a90812a672889220d7094ea2673d24b1155849ae41833e92b15561e3b87d07353ced2f38ceb09b20e262448373c5db2c72aa87a7240a026c90f58a0f19))
(k 0x189fab30eec71b47924469))))
(b 119
(b 133
(k 0x123809024650149ad4bf2ac1cc7753a2a489024048149cac408ee8082d9cd4f0f04dc8ccf1cca75a94733c831fca75597ee9)
(b 153
(k 0x4dd3653aaca699e758e683a461e33b6b8d73c4ab41d4e0f1368fad71cc811099bc0536b113b1f4cf559ae5f9d63b8d60fad71dc6b38ca733de20ff55a029b29c0cea7559ce359063b97ed733e0e99)
(b 157
(k 0x13b1541d0108093a519a9ae29e0e99089a9d56910e34acfa22f351f4cf13581a6ce6568498d6cf3653a1f4cf45d0305d9ea9c8ba069b5590324c9b2565253538e06499f5aeb1)
(k 0x4d9b253a1e7aac4ad1dc99081b8ca735c9b365623bc0515))))
(b 114
(b 133
(k 0x6b092c8d3b5992689a328f23224a7144c7959922e3)
(b 145
(k 0xad10f479ae808d68b847c0c7735d32b31a44a8d62389da0ce935c694ca7424b1d1a51e3b8d691276478ee7191d50cd792a2e38d0123c2d31755e7695a0287a3ed72660679)
(k 0x4d479102b312b38a750713a912464c9064d499719aee9)))
(b 110
(b 101
(k 0x3da9c474c6409269d9b69b3ac2125b8ea1e519d638d268f1e24da0e53a464e91e1ba79174db21e8e80892b84dd405d677)
(b 105
(k 0x3a4749462ac3b2562e498e675b8d470e97f8ce23b3b0d2439bb2b4062e499d6156a3ba4691cc9371a3c24f1d768f278a063fd3b36517399c674834bfd2b38d1e47d2b424eb38e029b)
(k 0xa71dc9b1075992aa4a4a1dca71f5074e9e48f0e3929233add28b91e1e4953ac7778a0e4da44928f2107349d27d2548094a9b2456647902db)))
(b 107
(k 0x35922f11022da1e81b743aa6e21b6c2330f789ba7f9da0e380a8edd13d8cbc60692ac4223373191e4090639932819d61a49936ceb93875a6eb136e02e9)
(k 0x6d11f205e2808fb1fc731bc9958a748f84ebc526928de2d9ba45aa4e9)))))))),
(b 112
(b 181
(b 95
(k 0x40646419e73751c10ef388a0283c9ca29e683931465ea3bc5c46de64da32808c709089d15231dce71a49ba4673c66d6083afc4ce748c59e6e89a2e91c6509a5835a1c7f087a28fe851a636fb)
(b 103
(k 0x46e1afb08522e4eed2cd1342473a227696614b73a26fb30c6415243439da408a296c6920c7748893c64ed1850af3)
(b 107
(k 0x4dcfb48d17425274351b0694b94a5084de768dc45454893239c9146cfaf3)
(b 99
(k 0x1dc2d8f33d4fb3fb94af10d7995ea911e2768d8d31179a0221b357a87a9e6809f771216889fd2f26a44989ea809133ed2346e2285)
(k 0x7dae4d5314af0d57a9f61069738d1b185e6a9045bcd4e4b89390284dc54554b04799a24c9aa7e9f6539ea1f6f549c46de68cc455285)))))
(b 125
(b 95
(k 0x233094dd1b6e90610e838ba8ef528afb4d5234bcff1138ba5e7fc0446e4e7fa4291a2e49e2a92a02fd)
(b 87
(k 0xfb14c8f20d273b53542cff06d869527a9068ba16a09325995ef3)
(k 0x2026da0922a10fd7a9fea9047bc4fd439c67f9324d97a4592ec126215cf3a0a5e909fab31193d50940a4e79a4a7f84dacc912660215281285fa7d)))
(b 104
(k 0x2c653c5c29dea80a4e849e683c4cdd3f4849fa10ac5434ad3f4dd2752e2b54f231233f61231a8e56cf35162f1b)
(b 97
(b 95
(k 0x24edd3fc8ca4e6ea6f0110191a2e88c254709138bec555e649e4a7f9cafd)
(b 158
(k 0xdabd0a28ba75a08fb192a4e54345057a549ca48a341ad2e3b886bc5193750ead0fe439224b8ee7f94f312325990a1235337662728ff25ca71272997e8717a42ace9bc6eaa29e8f11)
(k 0x7e9ff0d46425df67ea3c869fe729fa810315988aac85dd23092fe6240a1a233134341fdfebd22cdb01)))
(b 83
(k 0xf52b5112743f57a599234507ea349b5ecc43d55a76a2a809fa8122678a2a0aef349d198889dbcdfaa9041cede68da2a1e6e57e97e515173f4f34d50b7d83ccee53ced1b84d1cff)
(k 0x76ab41234591acce50fd84a0e123454c6469d))))))
(b 148
(b 113
(b 90
(k 0xad8abfd0d3bcf13d50742cf351c28ef3869ea77a0e88a168da4e5b088a85fe6f0dd4d8be4a9de97a16a3c7c4d5197aa0212f98c053547c814ad3b7f9de858a9bfde683)
(b 97
(k 0x8d3bc1b5064391a478aaa0e22f3274eb06d8ca2a56a4e4e84ea0d2b88bfca2822755a8a6e8ca7c8f1bcda2293a444b31748709aa52766301)
(b 125
(k 0x11e7fa3246a0c95274282f552a6c4788cbd54141a4e4d92a399e20aca94da40a0e029f)
(k 0xff5ca0c40506569fe9aa169f24e8ca164e88380a6c4e6267fa02404ad2548f1cc20275aaa729da8e78a1679a0d3e1071347d0b3fd3685))))
(b 110
(b 165
(k 0x464a111975cad0b445434dd1d23a529428893aadc5c8e94e26ad12149d2850713)
(k 0x22e89a16f1494a3a2e8ea3689c1d1127446d2b304912a61a4e824d5a8ec34a523a9d8f9a20838ca151f27626f50d11cc832766a958a144d334ec20e7699b452b47e32ff))
(b 114
(b 158
(k 0x1fe88a729345c444d24a9526e94a49c741b47d2448d4198211d89bd5524c92ad115a80a2a5846d234954d53186a3a15242d5622a1)
(b 165
(k 0x98c3522c1041965a24990a85a3aa513148a2613f1341a4a8eacc24a8c9f6a2b0a1a244d11b48520e62a1)
(k 0x15b3c4ef3b4f509bd450b49515446561ea8389a468f41c2ce0e7aa261072b284957f91f19)))
(b 97
k0
(b 115
(b 125
(k 0x11ea33fc09178a8d1f0d4d44de2686c04f3)
(k 0x45c5292e21a8f2750122c75375467594e2dcacf32a547093bfe0e8aa0224f0b406569c9e6a3848a8ca7116a91554723e9ba422ab452564e97a8e792cc99bce1a93))
(k 0x409dc6d24c4b9e6ed041a4e0e9d2141ddda7fa1a8592525d117994620c855549f4744da4e02b3))))))
(b 154
(b 95
(b 164
(k 0x20c9f26c15a9b5ea6a9498aa12329da469aaa72b16ad1)
(b 170
(k 0x3bae5012cd3b26ca7304b52f448d2ea38774cca111c2ccce5c8ef479d8df19)
(b 176
(k 0x2d49b2bd592b51d20cbd0de8ec1d352844d57264aa69496a7aa42fb)
(k 0x8ebb429d42918ee8e850906b925c8f2d45ccd52929d2395c6493bf45ad271dd438c84dc74b32f4b52e4c14d657014ecef057a5ca7998eea19f65a9df07))))
(b 165
(k 0x18a97425254c4a719262a1a9894e599825ec8c27cc5294b3509823e886b04b968bfcf506d5c83b9da852e58a9884ba6d825853159842a244fa6c8f3d5352d57b2b)
(b 179
(b 113
(k 0x41a949b20465224a91fe52a84af2d4b3147439fe1f7273fc9b95a544ad0e339367f9426495ead)
(b 117
(k 0x81a0a14f507d4babc92acc19d3659916578bda3d6b56d334ed2ead)
(k 0x2944ba76508a725caf3d50b42ab4d104ee12896895a3bad52b3fcb312a23c89194ff548ee194811dcff4552529d4a1dc95598fb1dcff195353c54221c8f29c611dcff10a83494a12cd5ab9)))
(b 186
(b 113
(k 0xd185c4d3b023c8e9f60e1a8a9372b41c436aaff)
(k 0x92c74852bc49676959ea899fec53444ba3a95926728935489596c8125d4e59b0410792d1d5b9da267a9f686827df67e94257a4a37c3513958d1284774adfeb9))
(b 107
k0
(b 193
(k 0x4746d0a17fad4e53b4852bc50895becff5291e07951e570d0fb40bb48556ae42bc9756a4ac504d2846586a2a83a427a886becf53fd0b46895c350b3fd5abd)
(b 108
k0
(b 164
k0
(k 0x20d7260a1c971dce503bae6563052f0d057a5e1a7d8c53049b1bce595a5e99a768386095b1d284d12bc7a95ebd89925435132142132b42d134955ac534468b043ee56b910e85a2699a0e7daf6868f)))))))))
(b 100
(b 115
(k 0xe54ec868fb2349720d3a08340c34fb3b4b313546a74d32b3cc435f6769021073b4cc97798ee8096628b17425231a53b1d03cbf51e76891a674725c83799fe8096693)
(b 90
k0
(b 110
(k 0x93c7c8314241a022d841ab4a116e3a3b88ca0c5b49420cee2988e9d9595f170a141cfd4092b47d1e849661fa833b43b942fb4253b47)
(k 0x15e2d906a52a4959da928972a632578495f7237988e9e53aad))))
(b 94
(b 113
(b 178
(k 0x2d4fd3d44adea50a7409f4291c9d9596b01)
(b 184
(k 0xa3a124749c0fa4e238e6959ceff)
(k 0x7388cad270837f9e27e9de93a841cf277eb448f073c1dde93a56808bba4f557fa4c5691f3fd09889a289a4e85819d669d23e0e2235104999e3e2748f738e72720dfb3b)))
(b 115
(k 0x4065ea32cc93aa272a627aa031d13a739de84a027f9012cc7e9ba9d39646771525991e107073f4dd475094ea6a80a4c93a2686a167fa6a78a12244814c49d3d602d1)
(b 117
(k 0x2323cc1d1342cf13bd0d3fc95a3aa3a46155429f60212a8ec1cff4053ab3284202859592b4e9668988bc05092129d28c9349d1b919deaf)
(k 0x3b4859da56ad44d23294ef2a4a13fd010ad4e95e22e9d1cc1f5138b8e673c04ff425a2b5))))
(b 88
(b 110
k0
(b 184
(k 0x465f69d992579dc2fcfd239ce8f919304bf15a23af4a97dcac1a53a7d94a648e69594268952518319a2a516d82122a5214953ccc107542a857e97)
(k 0x77a74474d144d4656926c12a48528477a56298e649af52711180a0e7695a23a68c2ddebf)))
(b 178
(b 76
(b 188
(k 0x12ab940a3284c3476856a2e32869ca92becb34450b3f4316329aa4aa988cd152954e3a8895f7ea129d232a09ea86ada92ac2515194ea2301)
(k 0xf312e5f96651d2c9f142629fa60d6c47e024ea3298ad47a95a62a324f91958c9f50cd1285275c9665f852b4539305e73b))
(b 188
(k 0xa885e91c1f4af6b8ca82a9bec5f9725e93aa9bd5114ecfd0bd9a942519662f622a993b01)
(k 0x3ec81404f32848ea0268a5c9d05cb44ceb1d2d4711d2f5e627572609471b13a7e8ad4e4a12f4d151de73b)))
k0)))))))⟩⟩,
⟨⟨(b 153
(b 167
(b 148
(b 196
(k 0x408d2859324494a59b7428d3a4a92647b14849ae9f11fa3aae94a4295a829692d84a0c5adaeb69262face8488ea0abf1b)
(k 0x1724fc3d094b55355c536628598694c7d5f14d989467eace45a8e50a531b040cbd462cd534bd29316ae8da1313))
(b 196
(b 82
(k 0xa7374c541c3c63e79a0a8992142c956e834c44dd5998b7746c3460e88912b7033a758a5996f290897e93a4a9669f)
(b 130
(k 0xf13e94add4e52909533b14d12dc3390e409163f8aa68a7c89)
(k 0x166dd1292c91212a8b14a8923c87264a36eaec9f0d27ea225b932449e20d295294892646d2cdbaa71074aa527e9a244966255112247f3f53e9b)))
(b 130
(k 0x1056fa568729d0749d293146724e94bfc2854d88a525b8fa57d4537e0f1b)
(k 0x25a8dada5bc44c73fc34a665b933073c4dd08789a4e1cd3e20cd94ad37444952c4934787f19c9318e509fa59a528353cbc44572534ff6ea0a7e98a29c6151cd11565243d293752f3f636bb))))
(b 125
(b 160
(k 0xff0eaa296e7e94a59c8421e268d9fe6b94b310a389c2c899665c9fe2aef3339af29)
(b 169
(k 0x21d764da74990bd48d1e5b9ae4e84cb642cc6727e62949325b8e73b46d360833fca4bd2e48b5d9d419d663993b418be47972226b946d7695)
(k 0x12a4721c9b35cbb24227c4dc8e8319cf385a733b2e44ee0a87885aee124ec4eca52f35dfe79b748d84eaee525ca129b84dc7cff4246746e76fd)))
(b 113
(b 112
(k 0x14941c551095ca764ca4e0b29d6ec2c8911a418ca44bf447dc6a2a769187fa9b313cc8f6e9fa3cd093f636272992e481839ee75)
(b 119
(k 0x6e9f4831544ede24fa36839ef0b14e26e691648141d066ba367bbf442dae7196e4ece33c4dd11b6bc1d063c427d325bc1cff3dc1252d4f4234c9ee80a2223ce42dc670b5654e75)
(b 84
(k 0x1f6269302760f3b41a6cdd3fc49d2f7f85266f07899be3c54546cdd27cff9da9c46e169ba227ea3a449e24edbad713e85a2680b8c0a71f374ea8d972399f66b9fef7)
(b 168
(k 0x19e764115cff027cee6e6ea6c41e366eb5cf7)
(k 0x1327516e3ea0250ce43a93e8d9bb0b095c051a36912a496e5985ba5ed946c26edf91a5627d2f89a6611eb73c4899da9c47cf19ba5a5bbdcea1065b912752349b25a3aa84bb11)))))
(b 119
(b 145
(k 0x5353b3cd050a73a93a32966f13fc7d12359c042733d5262613d469d4b325662f7)
(b 96
(k 0x9591cd915c093371fcea338e69b0599d46944d064589dc4ce633a9c485fe0832193b4984a36e30fe14f0b338c6719fad7)
(b 180
(k 0x2beaebdc0314ca9e0e5d86bd34b77ba7a7538c1a6224c9c6833f44f60e9894a0eab7889c6285fa59)
(b 82
(k 0x84a3e96a02f14e5213f43f4b234943110957896e4cc1c41e269590e48c870f3789fa672ce76425013f4a10b73aa262e933073cd4f37)
(k 0x6378cec9db5c5951c3b08d5f4ad2f14cc309d96622124b7264952273942e0ea712189a0e80a1622c9353932f7)))))
(b 107
(b 82
(k 0x34a7c20ea789a0a8d9ff2f1134ac9e2b92a51a0a33a367fc8c4062684b8c1c840d5531155073cde252a5a13e753496e44813c9275204891a54f3b)
(b 88
(k 0x2ab1352444c7d58a7c156269b9fe43ae4f304929a764999c9696e278aa98824a925558889a4d0e75)
(b 100
(k 0x20e55374f3274b919c8127c1260e204ce949ba44a549b9ba6f93e4e97287)
(k 0x226fb254a32e41d50e278cf37095338e64990e5197749d574ed094a626e313e6e8ea78a227e867033ac4f6751cc711847d27493226769b))))
(b 197
(k 0x4ed06838fac51068729cc307d284491958a788c23891240a544dc8e338c54d93e0b28721694bfd2b6b89dc2d294050971ac420e6346d0b3f4b993859195463390b1d5393f4a54187eced5f41e12bb)
(b 112
(k 0x1ee311f5413c52d41c47652a0a0283a72789fa6e9241d5e22493294852964f71f4f162a0f550755c98a2c9069c94b6d)
(k 0x12a5311d5351ca738c14f074a90e0fb1d4052d71818a54a37bae4d7107918fa7b8238ae6b9c6833dc65295461c7413dd074ab143750e2547d41d552f8124eac54a5364f84fa1d1b2528ebfdaeb1))))))))
(b 145
(b 167
(b 99
(k 0x276ad62a427f044ced769d40444a02b3139404d2c71369d966d1)
(k 0x17699515214546925434a524a849bc4894048f59ac431c6590a2aa4822f991648f8ad05668106da292a9cb1432966408c2809a24a8bd25527264b1348829a4b1274c5264fb0b))
(b 171
(k 0xb35e44a5a259bfd053dc146f789a1209dd1e4f1d3ddff4940444ce348de284887c9d3b51cd77fa2e4dd5745cff7bcc4a3a3a6b9a29d897a8d377ba0b25)
(b 165
(k 0xfb395993a409e73d0205ef132f67279b1c4998e328bd598d254cc51d)
(b 157
(k 0x24d094449513a59cb4456929693b82a2287c84c513b43e4a9897b39)
(k 0x14f0f31c8e93b495499c8ae9d4a594bfd171614f672ac93a68925949661473931d2d5752998848a64b313a6898e7528e6f93a639a28ba9692f714a8ea726293b43d1d799be8ba0b11)))))
(b 117
(b 167
(k 0x2229511e23d0b4e55a612647d1245ed9a19a959c93e5d9fa9d)
(k 0xba1ace4551d51125425675889c651cc45192a88841e72df3dc55928faaaa747e8931a4268ca4ec2c5d4e47d37e927b87ba54653f662a9))
(b 171
(b 194
(b 160
(k 0xc329d0315ad921cef4152b25e9199aa1848b64c379a76959de819af49)
(b 196
(k 0x2ce56639a4f34c431cea30922989529193a20c6721d66930ea4898e4e936184a91fc5527a9d24506d914dbd93b0308f8b8be1d49f4d90e0f633ac4756b8c72dd2335d1f50cef3cd06d1)
(k 0x1224d94e292ef4ad1f2f0a6c0d0f3462623e56d70bdaa3496ca572325648d433cd2b6c98681a0b17)))
(b 201
(b 167
(k 0x2753e63cf42dd024e92a56b448fa5e8ba76276f356a5661)
(k 0x22331154b119c8b3cc7518455626958aa988ce245e66bacc4ee267992f4ed094ad236cb1c22e9120db2958b97ba749d92b4c4f74bcd7486264bde61e7174bcef41cd70b78486a45de66bcee92d1))
(k 0x8f68ac4b32f5554c45393641b1c8728c2570347ca371976275035bd2329cbb50e767ba2eb9)))
(b 123
(k 0xc2b319c551b49d37cef36410e935e84389e9337d0328d667da0c23d269ea2e849f63dca74ece3928951bc9381ae42cd263690e0c2589b459a0ea094e931669daaa92cb606ad)
(b 195
(b 75
(k 0xbb06fa052d3ed76912b46111121e2a808ceb306fbdcd14ed764995a4aa7487a2e95a2282a1247d099d9de2ec51d178a933372b5bebd)
(k 0x24d52338c23695a6885d4b57a4ea345ea64b309d5c8ca248da10e832b57a10e4fa3c4729c9292a82a7651a0c5190ead5988ba341357a6528c9d23eb32552281))
(b 163
(k 0x2749dc946d2a4bd5250547d0f23c4968e79a621668f4ecd111d8ba4503211233a8bd45c9bcecfb4b63e638afcacd916d40a5aafcece3929e71517a5b966afa2f01)
(b 107
(b 183
(k 0x1a65a49ac48308f499ee689d4ad24479a268ea1e6f8d29e883cbcb74b6061f52541c690931aa44752de922dda281)
(k 0x711d4f71749b09f38cb4e329d5d12b4ed493dce32dceb150759893e41a820e34fa2e712f60701))
(b 91
(k 0xd5034f525444a9149495032a6632d2455d030cdc9d3a97256a0e409221ef0f244fb41da22060721)
(k 0x2d31524a549325e9023dc692645d48c845d9a25b87dc848d2649345545638934b51127d7a54413b83b1d26688de2e96f150bd2b469499a24096e09b63a4c812ecb748c84879ee6fcb69275)))))))))),
(b 95
(b 82
(b 196
(b 179
(k 0x2428112983d14a549418eaea2a128f9ea62a36e923e9ba0aab9ef15)
(k 0x454b724a61314a51512594a712045460e47e2aa288fc1c5f3951540aa44e5ce92a3e496422871f51e366289ea051b5552518e8a07ebdc7cf78a904bda8e8aa7a94907554e5416a22127746e86e9))
(b 180
(k 0x3ec104ba3a94a3f92e438974f15d090676ba2e9b98c92aa279a8a8c8a2c64e54968ed3)
(b 168
(k 0x92c7d194a5154f420525a5aaea7a5f1d3a427b5540a5265a026292974cc49b902628718caa2a7a5e548ea749a745)
(k 0x1174846352c0fec6558aeb58c63b9a71f23a90a4a8a8c67da8605767b7c638f892c752127231a42a8c1cb58c7459bbdc23f21a7bfd09))))
(b 66
(b 180
(k 0x4c6cef709db9f4a8a8d73712555c5d0923e8eb5c14b8cc8d1fd29ae43a2f27)
(b 152
(k 0x25cf721d535ac1d8976964e839ee43a0b3b26e8ca768f93b1dc8793a0b773fc47696a9a3e91b5c2050eb58971de7717)
(b 117
(k 0x137262127839d28ac652f234252554cb6a627b874c667a25cf792d2c23327515154952f3b24eff)
(k 0x30a5c20a3235dd28b94a891167111f9da9652cff0e98fced25949d4f723e7fa96a9a4e49d094a4cb41d1745676f5))))
(b 86
(b 187
(k 0x7533c48c8225a2e93a0eb50e73094287067208cb2850e628195d230c6517344974b08d2f82e99c75208749850e85)
(b 152
(k 0x25c671dc470fc41414b510c852dc5f21c48e327da96a4a4a8ea0a233274dca397c0417482728ea494433951752c9645cfb49cf541d0ecb)
(k 0x1a67da027acdd153fce5020c5d1d35e7a80b3c4063265a4ac5)))
(b 70
(k 0x1ae8142421d9e2598a51d3cf504b7a9f69b85a9031d32c10646fb6781060b313dd2532d8a771d44a4f346e2e12394a6f193ccf57d9fe0af2351e12d3097416522329762a86a990e12e4b21d9edf)
(b 92
k0
(b 98
(k 0x11b738eb3b1397cdf15c812622d58a93a527aa761f8ea77)
(b 102
(b 68
(k 0x4294d471d47935c7f0a3c75f64951f6b95f4f021d1e12739e68f81032384db5194dca73b2ee218819da460a70942c9c38873a05292085657a12df)
(k 0x17ca71d51b15c1f71d1d9ea0873b678266f93b214f753cea87))
(k 0x818d8eea714b73a0aad84b9d891a8efb8d9fc1199dc9dce215178da1287))))))))
(b 102
(b 83
(b 180
(k 0x1e7151277c8a710c678a9d2a50c221875339a244877292bc0ece55384e439524498e689e424679395272b8ce63)
(k 0x1f2611fc750711d54a30cecd115c39c673ece287224419167a83f3dd233e4ce7289384d071e4458ce813ec4ed2729bcdcea708b40a221e6f941c813a9f64552921da231529234c2cf))
(b 77
(b 119
(k 0xed0e53b9c8b08b30b3c2f0614694a673144ed4a83)
(b 203
(k 0x93ad4a73cccf0878b9f68aa4a67a3ef707529ccf459122f8ae14cce31c8c3a96a62906678ce53cec0c70d21d4a9381d486f942ce5469a22c65749c87449471b)
(b 227
(k 0xcf1259ba3a979ea62bdd2947cb549c4599e3394f2318a678cf689eb3b)
(b 47
(b 239
(k 0x72c750b4eca3ace20e3e86a1291be437e868590b8da77253447c99e539caa1a1653cdf439519dcf501)
(k 0x41c49d0e7990684a368f92947d2146d2748eb6f93d4536828da4ec0a530d0e76fa128da4e9da16296df42d1b4ed0725))
(k 0x116b529c8346c6315c67)))))
(b 101
(k 0xc693a253b0be7a83e72902082e745ad4389ce4186fa929390c8b3a9ca87079ced0e3291a408c61f4531945f071578be2eb5c7520d16cf)
(b 119
(k 0x419427f038a0d4a1a471124392043e636949069b9851a670c2a4a1a948fb33ca7419ea8b)
(k 0x232799fc1d5156788173a8e9496a8b0a14591a449063195e116e733c6346d1937cc251b942d4082cf329062f90e8aa052945827ad4872bd12d1)))))
(b 130
(b 99
(k 0x263014f43f95e98aaa63a043c9529ea3257a62e921a43a7a939128c9671519e3d8fe0a98fcc54b063859e4df4194725)
(b 98
(k 0x409dc1030da5bfc91ad40f9469349f1b)
(b 100
(k 0x1126711b1b39c12c3f8fa16832469ea2a7d9ce8b049caee774a167d9029b9ea4183b1ee3685)
(k 0x2cd1b077234ff2d4853d8fe678a7bfc774dccf4195e2964b3a50b20c0e2af91a2e49d4b31a0acf3ed164dd05454ff2d4e93ec93c6c0eb058ca0e0eb078590b2907942a6e94a4a8a9d241b9d0ea9))))
(b 158
(b 180
(k 0x7f7db4c1272990da6872bc97115424434dca672845646857da167b9ec5290e57869c552e50afc7b89e5fa12949f6215295acf725da62949729e7683)
(b 196
(k 0x21c949428b10b2198a7392e7b29c214a9949ce6299e529423f8ce24ee742d294b90b4dcf539ca5425174394c9492e52afc10f0b34c8153883c2d3920552629394954a83)
(k 0xa920ca7294fb1ecd3021a1eb64bc9c284f61f6755397e28a19cdcbf2c6fb455274bc8d0b152739428a94e52a8e629a60ef1725c67ab7374197ef725e5094a4194eff)))
(b 109
(b 82
(b 100
(k 0x7da7af747d7b3fc928f272a8a9ca333b0c79290a7286995cf31b)
(k 0x13b1dc4b204d33ed1b1aa5713b3b8aea301e9de9667a36429ca0d38d9e485394aea52bc37e3e0af6352dee1845718e0a3e5472bd194dd253963618c1e4961d90a7f204d517b31a0a8d9867697))
(b 86
(k 0x3e8d64289694a5d3b284a93447f22e3591a205151ad2949d5250b3cff29c7d9523f9462187dd2ca31b485284c22d54ee70299e6467f821884ff1dd522399e0f942ca4e73dd4e75)
(b 92
(k 0x10194a2b231371d8ee6fbdc29891cf4429f66149d1b454c62d80f2df9189d2f47d054251b35b3c0c6af428f91fc7b0df12861429acc73cb140767b1844b3c9cae7)
(k 0x1fc2d4f2318d675394cf06798a433fa943d9091ac3c8863ab4cdf33cfea1053284f27290a73a9caf0ea0533a88e259e4af344e5408f61ce578f27708b98caf1b29cff3950aa3))))
(b 165
(b 152
(k 0x22ca36fcbc0aea5495063196a508df51c7d05043ddcc65094e33ca7205064594b2d5473714a51a326390a53879979a327)
(k 0x1378fa4aa2c5d314bc4956646425d669291a508f26899e5214663c652562818d669722d9e0b1c2663294dd4549d1586c8c978fb92a9ea4890b7d253450d9bab698937106cf5ed0d29cf528e3ef7))
(b 179
(b 81
(k 0x939b44f68a83a2a30aa47ba8cd10975a90a5099c5153d449a20634b94e67aa4a17b94642a2c18e3e9e94ac490a27a8346cc560820d2f1f455a2af0b5d35ce32b12519a228e7a52942e5)
(b 60
(b 99
(k 0x43a6e752bce51f2629ab110c54ba37250e998a4ea38a3c9e365fa2a89)
(k 0xa39ec77394af20a73a4e870858da467ba9cc52d446d7e8baee4188317e9b8c71b424579cb2369891d1515246e92d4c56f88d98e4e97123429278d96aa3))
(b 99
(k 0x631d46710c87010d672718cf64197e89)
(k 0xea92acc19d7e4590631a24348eaa31c425c8b3a99e3d82d516431fc614949747caf216522244ed377ba3e57a5c57b3c22b372bd2f1b31aa41fd0d26aaa3aa4a184891d6526798aa1))))
(b 186
(k 0x218f54a4391a579ec1e4c6929ce578ce2da5c850754ba8c1d55251a4a988da63912429424395e8b0539e4673d90e5788fa5c852bcd13183a9e4af5187ca1531434e73fd1681)
(k 0x4bceca528c25d063b8d63d9be5096a18a77519e423e833b9466fabc8ba1a12f0d2bccf284df7b90a51a2c13144a0c533ed52579426f94ae5)))))))))⟩,
⟨(b 94
(b 163
(b 156
(k 0x2ad059da8f154744f58e3ca5a5ea62a4a3a81a332742c41dda52a165e9528ccbc1eb159da5f1f)
(b 102
(k 0x45c3088fb9418d2283b841029d184c6db4b98e2793f2351d4354c429024ba2e6dcac123237098e2e8db4b9122386da5d02548ff3b)
(b 147
(k 0x8ba4ee707b1dd270dd526794a5e93f2324a24a9741d525e94252cec2b4ee2747735d235497a35d3f2b)
(b 201
(k 0x12eb727cbd2a44ee0a4f9532915b41c7b42c9327e468ea2e3aa4e67a12791ce56cdb16ccf11c8339e468498c275da0d7175b982d9)
(k 0x127135455592288fe4d0949e3a4888f995525eced0b09742d1d3656e5e953231155ba0a98a1675246828ea48ccf11d3b16d4719c7e4b8de6c83052e33a7667ab66cc8cc757)))))
(b 169
(b 156
(k 0x51e933d54c772dd050ab94a0a8c85fd574954e373b0ed3b9ae8c9521cea64e8475db5d36d6f2f13d7084abb4a9274b1474c146503ae9ea1cb3b40d313b6a727)
(b 196
(b 102
(k 0x9d1fc4a93a3a4172153d0c4c63fa5c4f0c77488dd15da70882ba4ed46d2a7a99ca9)
(b 147
(k 0xc7464e518e4eac4a12f5270776ba4ea9)
(k 0x10309572a620b71f9328149ddb7b3a4f5474a90b73b9523a88bcc4d95ed675bd1f49d1b39478aa4c7691026084e47572c0d29304f15b97a589b649d233651935d057695345)))
(b 180
(b 184
(k 0x385ab245154a52536ce50a4d0cab496168ea8a2b71793bb519)
(k 0x1272f93e85a3b1713a40b3ca95141ed2e559da1786e499b2278cea3a5e6793d5a5452a4bd264b72ad3f6b0812f49d93a8a54a6a5b95753))
(b 132
(k 0x775bc4c5ba8aadad71754d271625b9323aa4f23)
(k 0x47ced2de477b35c6f39d27414829455ac3b5023d956748ea28aed4dd154250b2171f31a0b7b91a4e9723e8c93a9785166a76ded433a56391a4ecf)))))
(b 157
(b 176
(k 0xa9cb5374cd3547d2b13e778ce304eea9a572f36caba9655a564f9b32312331a564fab60d70b28db3170cd274c649848bd485255562f8f52dcc12a4933b831a8db33b)
(b 170
(k 0x2acce928ee5497a63c8c4f8ef2b3bc204c75693a232813349d58b3c25d566396e16e974e9225497a274a9334ed19d032f44952eabc084e96e7736ce111c4f2ac672f6ab3b)
(k 0xaadecab4d4d1ce6771f464145b692a3931a724f9db1704fcacef8f8c147e5e13f434ac99384ab52e2e56c8b4dcbd19cab0ab31cce459cf4b27c2c6325e99a4eb3c19cc7a292a51b66470b)))
(b 178
(b 159
(k 0xb149527335154d48da766ca5a51a642c63a338deb2a2a31d1f4fa5a54ccc8eb8440e3619e7689a3eab)
(k 0x11915619d1d3193e3c833aac974cd15828db454596d26dc6ccf85bb4d937455899c6d8e8aa3e51a0a408516833b415151464092b3927dca2668acec991bc9f4144756263aaddb03))
(b 145
(k 0x42c1ce1289bd4e7091aadd3054552f1139799e0c79488ed78da0b03)
(k 0x4c455a12ed204e103cd25db0b2f51939d134541debe9da166d8ab425d26892329309465da5ea2a4ed5342d1b7a92746ced81c74e5))))))
(b 124
(b 96
(b 109
(k 0x1353b0b63a4a81bc48784b98d62ab9de2b5253a5076391b48cfb6dbb4e50f23193a879defd)
(b 95
(k 0x81af45e8d68f9b67096277a1ef14a4ed3f4790fd398864588e54cdb41d293f4d63cab4a5)
(k 0x3be8e918ef07424e5374859c287bc4568d63c906fd070af5e23c9de549fa729ba495170f55ec24fd3bce681cd4459263190745cfd39c9c1ade220e65494d156912509ba6d94a0da432a45540d6319)))
(b 90
(b 105
(k 0x299fd27070cd4164b83ee167acd5193b4a6811ac2b60e78a743b61281a1e7bb34778d67da6673)
(b 103
(k 0x3c49d194951cced2327aa4a9a88f9dc7357d23789eec70cd879fa24a7690a811da9d2f47383b84103197690a5ea4e929153ec7dc1cef3dd3adb)
(k 0x4a9ba06583a05ea858817e99a4550f3350b4640e2658cb1de2a936ce1)))
(b 109
(k 0x1cb1f1e4b136c8ca06729da3f1035884cde292ac46b3f5da749ee2168ba12ed3ddb663)
(k 0x1ac395c2731b66698d150d64eaa4951bc7b30481284a50f1408ea3787e2d91741ce142c951ace612578c250341d0f10f768e6938ed81c5c6b3dcc6b1))))
(b 130
(b 102
(b 156
(k 0x9ec150b2851370c751525618f4d43cf789a768abc4e5038b964e46cada49065ba6a7e9373860b07)
(b 92
(k 0x1f6aaf14752942d1b2368f88a9dabd964479d8fa2fc0d230be3e88e1493eb94e94555f47646fd05d3e946768ad9d963070f13d5178f92a959faf7)
(b 68
(k 0x54d177ac4c20c7d7ec8c292a9b7606859d28e842d8ee93d60e31ce57ba0a919c31b04ab1c9143d1545dea0eda48d53d2851b0ed63ba60e15a8b254a18181b6528eba4dd204953860b3b)
(k 0x4fb0294916fd45cf708ba2ca9394bd7e88aa8dee57017d8f1754d1f6ea3a45c5f4d51d11d152447d7a9c291874a1691b1ca32c5173860e8288fc550b41def1b1fd3b))))
(b 96
(b 156
(k 0x1c2ad3f41ae165b90b40d62f1284ed4a4e5093896e156a5a35a0a3b897a0aed5b89e9f56307)
(k 0x54c140c699c5ed6bd83b60ead3a4b191a5d1307d45d1378a0a0f3452a4ad20ca50ee56b85fa58cac08ea9b76069aa2a94a46729c2829d2514e119515394912a60f1b))
(b 92
(k 0x1e5db0745d2b374e93c4f512b4ecf30f4cd1b3dc14b94c3dfa2f6ed83a3623f07464757ba667ab948dad610f35a4c8311c819d92a3b9ef03)
(k 0xdef740cf54ac2ddfa789153c5ee8984ca5e91a2ee5374f538636574cc7f4ec52dce2771f878de070c1eb6a5bc4f58983f03f8fb950b3d54b3f46f7b94b494e93b53b3dd073760a77))))
(b 160
(b 102
(b 82
(k 0x27c7d0536c45dba959b69d9de7891c414f5395174b54731cdb8d9fa78878a8ca93f50536c9522e56571ba13b8aa0678d750b54d8e729fa175538f9313f5b61ca32cf60a67)
(k 0x892553736c415bb3b51cf11ea859fa949cb2b44c8ca8e8ba0e8ea1628c957a9b71b04abc58e729fa6da0aef))
(b 76
(k 0x13256a2a72a74fd40d0522692b34396ae9daf6125395532b5ad054ed324ecc7192462970331c6378a0a2571547d07414fd4951908aa16727ea3294d15cab7)
(k 0x478c9063796f1b1193f4dd9185e238d62dc232a941a647578912298e5274b736ccd8d95c3368a359320d6e55b9063a90297)))
(b 82
(b 156
k0
(b 184
(b 102
(k 0x7f3ece92f4429464e8be455073a54f424fb8d91cafa2e1465945d1f31cbd13dfa4592a1078ba4a74ae294bb4dd8d95c54d1778a0a45d1f415fa6ea0e748415db07076d449583ba4611c282bf67667)
(k 0x24a8fbc4ed3f43b60e031c5db29d789bac71fa76af699c1415dfa4ba36e102768b0b45513789ba74a0a274b72043b5824ea64d90ed5b9d4e1838ad92e6ca77452743952595b85faa3))
(b 102
(k 0x1127f40c9f0fd3c53e89a12998a1bb49f4d43b60a898d91c4897a929ca76a123d63683a9681a2699a0a57139b5ac6ada668283d58e4e8d43861281a0a619daa667)
(k 0x733643f2051b17c6f08b9596e54a665711c818e1424fd2dced95a0a132ed4d63618f0941d033f5b29f))))
k0))))),
(b 112
(b 179
(b 81
(k 0x135134754d0b0c86769c9138aa3a6134489404237213d5379dc94518d64ed13154c23f94e929fa44a0345)
(b 169
(k 0x1a47d13b5699e6ca028997421ed66cbec3650651a8a89c6c37d324a90a51a9e9da26c5)
(k 0x3f4fb264c515c8746c7eb655d48422eba56a431340420c6152a3a6c882264ad46e26a2a03250fb516269d93b44e367a99e0c2608ca99234854ed8a2771b2b48920d313d54b15)))
(b 102
(b 163
(k 0x81244a732c18d024192265a027f0878e8c6569b252a3692a026598a6111b7a8c6409d20bd0689)
(k 0x14940a4a7aa028a996629d26504850e611ed2231890b4489236e93d4c545a542a345309d2989b2809be1f68daa3453a4c53d6268504dccf1d309ea319464188d95c834742255a4198b253d4fea5))
(b 116
(k 0x21dfaa92b48929c22ead7ea2c95264c12948da3a98a0a52a869fa1e9d9ec7e83ee4afd568aa02250337a2bf507455524c861314f55298263)
(b 109
(b 163
(k 0x51b2d494942b60eba98a748a318d258dcec570cf46ea29ca6e92c744e5524b94e2367f92841c6d2318d2545d128091b3eca337d1740cc345)
(k 0xa2d35214744ee3e8ea6f1126490a3a8a9d265ac6a79be17545204e94550a48d244ca922ba3a4494e39cf6494e941a9415c775188b4759e25815cd6a34894e529154951322d451478dced0739))
(b 165
(k 0x14544c102fd83a268aa4aa93a4cb0ee9ba8a7a8fd12d8aa310640996a5)
(k 0x18e4afd184552143190643916ad2642b4c641a944e53129cad51ca532ca61dc8b5fa2a89852c551b2052111773aa28ac75072368297eaba8f3b0c5abc4ce941bcca3))))))
(b 98
(b 76
(b 179
(b 81
(k 0x2aaaf014144d344516928fa0a95c74569b641c4c9b9ea5c81f95487419cf3b)
(k 0x2dcc5020df6a9314ca3e8da42904490b9839a27aa8a24ae74c96e4ed8a5115a9d9ea8fa3a83a6e7d9ce18ab733457a2984316265c926a1))
(b 165
(k 0x11f0f58fab697c4d114142660e3a90a18a8565942314e720d0331)
(b 123
(k 0x813f50f3d440a0a899f7213a4879d282a8b1d0973ee62819ce2b7315163e89937514e747e7707098df53783a267aa3a56d614de0b25)
(k 0x314e7089c0ec60c2fd1d5b3454444de761997e4e4fd1d47e318ae7f062d7e768e875475067da3f05))))
(b 100
(k 0xcd92aa4a120232a76813a444d069da6e458ae0ae8b739be37d198dc8c455198da03111529d9bea29b63c892b3489a771940ab4214b773a761ce7f04d133ed9a6f92acb)
(b 82
(b 196
(k 0x1cc37e363d9b2b721c81040ab5becd)
(k 0x2228748c6ca3691d3c2ba62959025ba028b0a28bd514851b2b8204ca30d651143c4c9708cb16463295a439f69fa2216e972ac29f19a89564099a90a4a5721e36df))
(b 70
(k 0x2b6cb4651357c8f1b4ec8ba3621ecb44d1b5951147cae7db6446d5a7aa6e62a0297)
(k 0x4ad5b4ec56a3a45dbe959379da02973ec2adbe6685b98c572ac97afc6c44d568f8fe278be739f68084098c5744c8b6c84099aad1ccab1d501244e74385695c7aa36df1ccab4052e53)))))
(b 102
(b 175
(b 82
(k 0x14b44cd93bd1b1268097247d2b77850a94e989e2447dde9b8a52f62674c845769e9ba96929d2679b263)
(b 100
(k 0x7a8e6a551ce913789a4c28f1b659268ab7c97)
(k 0x31cc4a3a6e6f98a53d3751d2b49a2e5b54f149b6a32df475138d97ca509ec3cbfbbabe284893162e294b9314f546e8e0a7c6cea6730c9721c850913190e895466e53)))
(b 133
(b 176
(k 0x7aa2c8915c4597cb90a5569128ca9c52a36a89128a9d222a40984a53a6b283)
(k 0x814c4d137c891d48d8be3a90644849c8d316798ca73bc8a9125694274a9422467409178d9264394b2b56b2a31b21e3ab9))
(b 168
(b 82
(k 0x89678ae6321c19c4f6788e3f8ae43d3c41ed63394a9590edf17a83a2aef)
(k 0x2b53721d2b126ef0df319971b2e418e365694a74aee4998a65a9e21cc37d9de089acb0ccb17c44a5c879b94c779f6498ac94d175c97745cfb1f68bc74c6cf))
(b 91
(k 0x28b0332ce948d0f14319074c4cc265c745162e74a42778484c22fa1c571ec6319d2215d0a18d2f1f1d21d419e4629ae5024590a568d224331475220be9122d036591349)
(b 182
(k 0x25c2376b6f9b277a26809725f29e899bea733c486728c9127ea4a808c68311b6f94e1d99e8ba263d4752b46715a91224a925ca628e44af4912b4df2a50687)
(k 0x204651a459344a9244a708abbe9e619bead1fa87a2a469d28910f499be81a2ecb))))))
(b 100
(b 175
(k 0x1015451b30e6e5302163e4b91656c6d6e8c9eadf2aea8a3a989d289a2e6f9cc9b9d28ca3622b1b475133a56e5ea028308d8cb3779a2613750a5d8693)
(b 196
(k 0x116b71cc87294f512c4851b3aa3e569ce819ea8aa3289a4cd92e441c811ece93c94a2065d668e628f0779a2a10e81295133663283)
(b 182
(k 0x4e57b206834843ec9398a3a8ba9e4188389b3458d7241a9e4988da0dbea2c64565f68987744d0691a2f01)
(k 0x1ac4c61e81a32733a48394a6c9723c83cd1cfb294b936502214f36591b5dcfb4c4cb37d0e5bd2428f07454a546d139896e909be54515474fb37c92a2aa55147a96e8dc4e32db))))
(b 116
(b 175
(k 0x1fc5466e9f9d262a3652d1c2866e8bb6422af551e568ba7645d8a74848ce5513146b3a66e2766f98cbf24cb2a2e31a769b9ae3697)
(b 168
(k 0x12614a892b4a63988e485154652b474eefb1ac62849b3cee3aa36328499dc7314d120c7151cd5141d5a97)
(k 0x5fa5d4737c934951315a3b8666c82a68e772647d1946b25c298e644829d0df6ada4a1c8ba1e238736c8a54b88b2e5577d92695)))
(b 110
(b 123
(k 0x319fc48a0c4763e0d2911849332d2a77047489128705f8289dc9507245473b83b9750ea9)
(b 165
(k 0x21ca53bc47d023f8e6898f2a1)
(k 0x4397c8313b87a2a7d88ace4fb8f9fa3ee0a770611952a0c241a55028881845d3ba4cbd13b308454cadb20c873ba055220436ce677444875293d1dc778ee88a76a39cd4319)))
(b 114
(b 103
(k 0x102458e68324c4551341a0e92a62a295c928c683a3aa28ae2228a935de9f94a7f3ec414fe13b9f9849120506244b72063e47d057d9dc2252250a325e8ca399f6106731dd253ed192250287)
(b 92
(k 0x9db9cb723645a62444a5030c1476b750ccd205471ce76295de833d4828a5cec29677059ba3e4e545488ef7a8ea77)
(k 0x4ec7f2448b0448f31b245061d248cdd19454eea521c3cc612450e4589da0cee39a36a1)))
(b 92
(k 0x126a11acef05139498c639912db21c9503f41a6e50d261da2e2dd171268bc14e946cc71d11b329021196dc6d234ad175152540d3f1e4fd5b99adf)
(k 0x11f45505111458c60c26520a8f9dc8d4455250c643ee0a4a8f2cd23f01)))))))))⟩⟩⟩,
⟨⟨⟨(b 109
(b 153
(b 124
(k 0x1eca50fd3594a21e634941b4c703345629722c10b39c8d0358887bb50b103aca167529483516227ea7c99)
(b 100
(k 0x123514e715c7b46d0f2641d513369227e842e0f1b514fd2452544cb2ab21273a268d88dc2d452660e879073f4751fa88d1499137839b70b43e469f)
(b 94
(k 0x10b2946306348a52414473aa36cd26420e6d8d92eab1fa8584e676753460ed9236858369d431e1697b64e583a127ea069f)
(k 0x68c1d3ed90889d45763a7694aaca127477264a525c1d59a027cf3076c92ed1444ed4ee468f03ac4606529074ac914ec97559325888fc6d2b4a4f13b51140d051dd3ed7))))
(b 157
(b 105
(b 124
(k 0x7b0879ee06409da228bdc256310f8bcccf742c43d0b76c8cc69721e999f688899d4632a2a062567347d4345d0f3be169f)
(k 0xef1b231a3c8b1454da6e2592297022e16ad2458ea710b4790b77891936638d697c2d2540db24b82ed654522e4c8d656c2d4e9f))
(b 123
(k 0x40b04752ac40956ad39c43cd64686340932cf10b39d2530a6a5687b95c4ad1e7bab49721e81a167bb9d02a3)
(k 0x29e16c726445420d07288fb0b639024c91e9f0419323acb58e9c95a5188987526c36a9e2e6b9ee77b1c8f85aaccf)))
(b 149
(k 0x7b94b1527cd92641fa9135cba1fa82ced29474a53bd1b4d9253ec102831d68a9ac0ced09ea468a949567d94afd51b351129ccf)
(b 123
k0
(b 132
k0
(b 155
(b 105
(k 0x7f55c1c634acef25c1074f95717474db4be370b10b68a3c0db1b43c994ec8183a9c1b51d4250306383c3d574cd2e7d84cdf6db45d0940cef43c2d8c64bc1d3ecf)
(k 0x205320818da6cad35e2a41b1c29e0e6880758aa6e36c72462e6bc2c8f))
(k 0x454d12049b0cf919464d92e53a1e77956a5)))))))
(b 115
(b 105
(b 157
(b 100
(k 0xa903f4891e54a1e818e67398f35242479024c8811f9b319)
(b 88
(k 0x2067a9663c9ba3a8ce9b12385a1289a2251a442452e3c820527491bce754a06cf)
(k 0xcecd28c7b896a06cd20440ca932c659e972448b0d9489ce95881b9cdd1d4914b835cf2633b4912546d194cd3391746465334a907983a059e9b)))
(b 145
(k 0x40c1e60640a6a9728c8381e59f27818ce91a0a9b135549ee8392126606a7121839197a89b81a6a8f)
(k 0xa723dda9139d19019c79265da9113b76a3677b9d2140c752429a90254bd53609b409e418dda8f4650367893bb4f5046e7ae176a0654cd51953c1cf7)))
(b 99
(k 0x4ca8d0b13d5955570942fd09d1c4817eb6d191ea222f529cfb22efd3bd05489428c936e540c2267723d46738a331c79394817a84854f2728c3c9329b23e06dd)
(k 0x1ea8142cb3375033f4020676839aa644d51a4c926911d5e2045cedea814841e606996ea9c25aaab3c511851928d5276a0607aa64c28d8f708f878de3bbf4fb46d22a333dcacd284db)))
(b 119
(b 102
(b 100
(b 133
(k 0x338d250bf4614251541c993dc9085162f1385aa6f13741668e78a6a6e9faaf9372554546c136228392a8993785a7cdd42646e9)
(b 157
(k 0x26a61455253ecf73a4898ad0ba753ed163f9264c8fa092d46467d41c45c4d3eb122e1b50b45d6d91a964a8b26b887a2c599d9ee2cc95544751b42cb842c717b6c2e2691)
(k 0x264e122c6d09f889628d9ea6b887ced2b46d0744d2216d859af1b44c858b236a724ac8d32e90b19694a84942819ee4ed1345d234b4a53dcd2dd)))
(b 130
(b 157
(k 0x7a8fa8bced0f3dc951559da1c9f15c42cfa41a272b10b4f9364a9eaef)
(k 0x1523390eb13f4ed2844a5fa859ee8382531b7bc551326c46d5a859de89c1dead140c46c832460e4a8fa50a567eba413b40cf60683843cec59059a6a0e94a2f1b7a952dd))
(b 94
(b 196
(k 0x2048efd3b5090da3a96270952439027ec1d1140c7e8344ea6d46d452041b4ce4aa660ee9107254ce84a227e90e8aa52529dedb08999d22569ea245233bc515138399d0921d2641cf54254521dd2f1)
(k 0xa9374081456171b4ad074a5da2a627294812171b7ab444c9fadb40c5890e09f9bc2db2f11071ba1282a567881b692e93f517444b1122f12a5b26e84ca366dc1d173842460ef128511374fd33c8cef))
(b 82
(b 184
(k 0x4541a60ae93ed0b384ed3f43715cd9264103157ea127d9ee6ea0e236a2c1dd2d12a4a288e859d21b8ae10768c2c93265154b4a96c9baf1)
(b 153
k0
(b 160
(k 0x25657a395a5290e40b44db4452d40c22a819d8ad8d9529690edd24a90a5a4c89dbd62a51d1345e16f1)
(k 0x24a76a16a2a5a409c29ab44409da85a0e43b6c2a636dd40c89ac6226d152e166e9b654932968def1))))
(k 0x1171b3c5a26d90e4aab47d234812a446dea8ab74a1)))))
(b 105
(b 100
(b 130
(k 0x8da7c796ec0d254ad1f44d233850b043bd4b2458da42d0f514a4b849940cf28995307045c5dea959ce4fa26f1)
(k 0x3cba5072a481a0e1f6592a46d78c6405343ba6228ba6a85a320ed91a7d191b60e0c4451b4993a4919ce89c64d9789ee73))
(b 94
(b 157
(k 0x27693109228cf46616778da73047859529199e9d1133390e8193e85a56d7)
(k 0x1ce16ed3d509036d350b3cba4679ce8c849ccacf35dea19e8920606dd0f52cd21bd9de4ca8a16b6bc6ccf858205ea369e49976a32548a488a369e50b48c4faa5c307))
(k 0x10edd06e91cf13dd0e023d26068cb747787491cfa50c1d2b48d1110377877a568991d533ea0ef14fb5c0def1058a683a5e35952375024e90341c81274ed3a4af95a3c854c64ca8b8b244bc53ecf)))
(k 0x1b3170708e640c1db29b01cd3f07265b2a73dccf35c1de2a8b9b633dd2819c253853a065941481424a93dc2ba958b9ee6dab5baa5)))
(b 123
(k 0x81a8d1128a4b956710832a4ee2392e4790e5699e810f52ac97479369b9de0718198c8142c9b1e59e49ac41d483889560753ba44f521ca12c51b4d8818ef1148cfd4759ee9)
(b 105
(b 88
(k 0x1093b50b3d50313357e06a8a868ca46859cedd03dba646258c6379ce43c1cef2168ca763c93a81a1ef1)
(k 0x87204226061e30320632a883d9c53a970f135a4631a222d83ca0727274f139a7c376067a9529ea5a859a28ea326d93a769e29b))
(k 0x4ec54a7285193d48140c7aa32859024e9eedd08891e9b27d1d93902e9)))))),
(b 93
(b 147
(b 179
(k 0x2841ce264dad4cf27c89a9cbb0eb6ca3a49a750b4944ed4e5099e4797685af42164e538ee759ae1dd26a9)
(k 0x1d73b474d7096c4dea809398395585942bd09f3ae1217b13809e613b1542d474e4a17fcc44151341d261d7093fdb29887aa4e3a8594325))
(b 102
(b 112
(k 0x8b1fc61274a915381a3620ee9044c6ebf034064e8598c464b267a8e8392a94a1642c24f708199e76415ee8ca5237a16df)
(k 0x718ed170334297aa712981a2e33a6c1d3254648492703284e567c1471a2e72840ce6852a4e5678729850309e934d84ec6e36c0c67236e54b50b4954e95))
(b 108
(b 154
(k 0x948d4de6c926599dc7fa2627619af4e544c792fa1610b032ccee730667fa0e82a8a85a269b)
(k 0x4145e932d84392a1996e2e848e69b0f5899fe859e2809ca95842d19a3bfd014550e0b6ff4a849672949298c96e0ad7))
(b 100
k0
(b 114
(k 0x12a8fc0ca138c439428292e8f821687a3a3e1d599c67727c42cf718d3b45e3e4ba3c0ee79599424a9fe439d2d7)
(b 112
(k 0x164f741c8f0ff75a268724e31a2c20f2540e4e89a6c7b)
(k 0xb397a62a3a32932b47345c24ab37b8878b9be939fe8492a39a3c20f138ba069b0ad45896ab493224f122d1e398b3464a91cc1ee81ced669322cee0b393c1d0140d36eb)))))))
(b 102
(b 112
(b 146
(k 0x4ecf74141131f5e9224aba50b)
(b 170
(k 0xd28526c11d3a811c444c5d74a44a90e910cb289)
(k 0xd9839e68d9ea82a164050b1ec877b881c4d0546d0b112f731cdc474a9205fe79a024642f4a99cbd429c050a20e3a902532249531dd227abd2551d4060727)))
(b 94
(b 178
(k 0xeaa12a51d2ec0488a5a4496af50d254c2c186326390a4aa1681)
(k 0x40c1cff1c2809fe85840ceb5739894c150754d1b49cbc15327475c263a168fa067483ec749340ce984b8c7a9fe848858ea0a85a0606799c7d0346d26112b3255d2cf))
(b 100
(k 0x1d676bd2cd0b2442052650a0656849c4d1742d7a0939daf480a84ad42e225d112206853d50b24cdf408ea508812cc590e5033c48974a540d2931d6269487d3a542c7113398a39ce128d889af526e1)
(b 124
(k 0xcaa9244405ee713a43093a7292254a55030e943902548ba4292a4993a89111809d27192a405c2a1)
(b 148
(k 0x7aa24e940c5497a8192650c7c28502c723a3e89dc65114754285926e10859a63a42e06969177b9420bf3b4a4f77492695)
(k 0xad454c71158ba8e81404e942c8b902859d2950a1498ad224e951d0b0b344923492a50e14301474e942e0a2b58e46c8145d0b2fc9351c98a2685a5244ba52a53))))))
(b 108
(b 154
(b 188
(b 165
(k 0x16b8c98281169428818c8ee70a5345081ada4288a1331)
(k 0x1824b9cb03082a12b3449ca31d194844e9666098f0340953151317fa2212a7957cbd2cca1818b32849584ba48a854cc6128cb840d295639660f243a4303409c22557a44d52f5))
(b 176
(k 0x813b8f55bc94ba536455424f9c24703ba053a4f9ea609523a542709bc93)
(k 0x4641159e9cb49938d697abe60c0ce10d60d675384f12a5b2a3c243b94242c4781a9e4d92e499d20e64738677050778584eeae3ac5474c2ca913150b868e09d809c33142c792a5b2ff)))
(b 130
(k 0x13a8aa0e813fc28952789663a97b0b082c751141d7a40cff415114ea16e90b34d89daf5134a92e449fef511d509364b95301082a26f354a4a9593ae1)
(k 0xb6298819ff573992e6c890c0d0141526090d25030314589a068ebd42058e89a168ec062e9b)))
(b 114
(b 97
(k 0x72a5519081a3d0272a2e7197234a531520e94a4a88a42819c684ba45ea2e98a3a1d5314ad1d6b9d218f191d5c7012328085ebfd0949515475c6e1)
(b 103
(k 0x797a93e4492b03081475ea85b8ce11dc99903134778f9c28f37c2449521c449231f7a816d2b03087598eb154b4329223b91f21408872749123e16f7)
(k 0x8947cd28f45cb9254f724c9731c0d680a04511f47117479244631d5ee4f83cbd4896b84049540bdc910749e45d7ba02933b87ba06810977ba668bbd423e935ec0421d018fba51eb3)))
(b 132
(b 81
(b 112
(k 0x49422cf3030c64a922b3464e13049b404e502033760a6ca64390723d0b4ecf731aa4319724d8d69d)
(b 154
(k 0x1d5ca3cc0d2d3843cc2c9d89b5161698aae4c51980842677494ad3170aa41ea898aa1696a321de02b3)
(k 0x9dc0cd680c5c839ea81a169b384773fc1192ea1d5228a934041dd268b84568b4929a02875981ae2e8722d5af7)))
(b 90
(k 0x4049b1668483bc255250827e12bd2a4989530195bad1b44c23f015497a3a4890ef0151d66f7)
(b 96
(k 0x222bd7a89dbd4c6808e62a50142c754dc5cff3a4e1112599420754798c3a52d84a227fa022770950e166b5e952eb)
(b 153
(k 0xc64daec216ff75a0e9d93744deeb3)
(k 0x3fd3f2cc569124a9225ebd5012a43ad76979ee4b0bb7fa2e6f0a92ed3b3dc733adea5088ea84a98097445cd64e91d59936809723ad3b45c8f3dd392cd25548e70b)))))
(b 97
(k 0x4ed114152b0bd398f254896af4a9445d6ff024d11aa9b57a44dc66b98e84c051d)
(k 0x2924e95a06b9acfa47aa4a71cc445d639a02bd959a40e6e35e89d58c817594e29dae8da1423e84bd50b415074057a0b73b404eb35c7107a92e3e99a128f4155293)))))))⟩,
⟨(b 171
(b 167
(b 77
(k 0xe392cec7d4d4c145c28f2545d336d13b8b97682a6a71a431d3dc4a5d6a394e9d9768b894bad174ee6a3a5494ed3545dae44d095b4d745d1f71d348b97701)
(k 0xbb0c49f03bc7cbb3ace326d32b30f455))
(b 179
(k 0x21dee4d91e9918a0eef706d329d0eb978eb9da6aa3a2e28f253fdee28eff3ad213847bc04eea9)
(b 185
(k 0x3a4f7534714b4b3045bacee5694e5d93a0cacf2ed6d24ce335c9b59a6414f3b7484ad35d66b936978fa147489dc5329d512eceb7b9e42bad751cee6c9ea087a192739365d61d66324d212adeea9)
(k 0x3dd0119e7ba641dc713a69a8e8cf23cf74c847b5cbb38ccf364f51b2eb37d173dd5349))))
(b 181
(b 167
(k 0x276312742250a409caf54144fb1a4493214142d64e5ab8428636d31499b4c54174a121d11429325dc05212542ecc64c8ad55cbb47dea9a8b9a0a854d4cf264bb8093b6c5052ee4279)
(b 165
(k 0x4cde64c9660aac4d2771a564db8505444bb42c6479)
(b 164
(k 0xc6f32741536955e2a749323cd25551ae35d5f51e72a0859ce5ea62aa25493a88c945da4ea889dd1d332b4bf9ca3e82840a765b19)
(k 0x119645c28d89d99f1b38d1388a8e8ba66f30b38f9ca8c91f4ece3464e12ec446665da3ed789a2af52ae8aa5a5da3e90bdc27a8cda5577b9c267936465333a53d47dae97a2f05))))
(b 101
(b 165
(k 0x44d551196ba2289cad2945cf7)
(b 159
(k 0x4ae22cf0c6e309389bac8fbdc24d9e7b9c67587b98c5b3ad1e24ceb424e13bcec485be4291e4c95717)
(k 0x1052724bceb44d3b18dfe49a2e849be9093b544ab7bc64416764ed294e4d77fa2e6f83b976df0879d976eb55d1751cab7b9e71508f499fe959d6829bf11)))
(b 91
(b 167
(b 77
(k 0x37e9b393143d4eaad24f351c49485b666b4c95354f67688ba44a5ea9ca649d853ced13565294d52ba693b51c9b2ed294d67b21)
(k 0x56ce481164e91c41c47f1ec739988ba22a4da54d4a5393ab1426a997a89aa64c5286722a89949d1356431164512845590a22e5))
(b 149
(k 0xbb90bdcf3445474cd29099b7e2e1b3174ec9335e26f5)
(k 0x37d2d2242434d3ca2220b2944512e93dd191139c855b152d486328ba12252df0ee749ee55927134d519225ea4f5394852d1e63ca1234ba622c7)))
(b 81
(b 167
(b 196
(k 0x8b3aa42ae8b63d8c65591ce521c18dd60e6eb35d0e4c9c67723c2d844b5c991e4c65ca723da4272aeca7)
(b 186
(k 0x5f175248f29d1f2ec4f626aea029aa4aa98f272a969083045f6b4847723e56eb)
(k 0x2328a976aea42f74cc425768b9ae3dd176388ba6c772eca735cf272842cf54d264f55751f3a52b4d42ee7a9a8f295c85d713)))
(b 179
(k 0x7789942a39ca9ea4eeb424d9096a7aeb2ecc793851d32771a53d9dbfcdf043c54ee428c2639fe1772121c899ebdc31e56898858b9767bab301)
(k 0x9dc143dd129e8524b29d709ca79a8315092bae266fa0a79844ce6f772c8422677364f79290a8b9be425131648945cdf0872ae26f76391772bd422f139ca427b93a599d301)))
(b 211
(b 61
(b 167
(k 0xb6a249e9274445d4951bb4aea4c888db4c74f52527499396bac50eb274e54ca7a388aa0ebb69d48922cb521ca12650b15018d767595685628872ec7529c893c932e914d3caba93c8497a2701)
(k 0x85384e93d521084ba622909427b91282b1cae9d2969c290c950107bd762675a0ae51ee998c67a90e908f7809d61ff55414b2984185eee54053319))
(b 41
(b 77
(k 0x1290756396650a93113dce50e29c8cf4edd256a6a7ac0c1d303a6a2282c8488c04e1)
(b 147
k0
(b 183
k0
(b 165
(k 0x176889d727)
(k 0xf546509414f740c40cc64edd663a0a9e95610b6d678729d5ef1512944566e928488879c4513284f76393a18cf78c82159e7191e7595a7b98c5d0c7388ba44aac455122e9d2389d606c5)))))
(b 77
(k 0x24b1b4143a5253194243a7b110cf6290e194714c98250a43030a133e4f01)
(b 93
(k 0x1054548a96719484f54046793a1129d92982389430320682976899e67aa02e5)
(k 0x222e51420ba38b3d8e7b91e80847c0cf72850142b149d2cc88a4a4ea0210555a16323dcf5405ca08513c5d9d804411c4eb21ca1494e94060689)))))
(b 221
(b 61
(b 167
(b 196
(k 0xbb84aba851549d1e4990aea250a2a8f2f50b34c8aa5a4bb38d0b150c63c926638aa4e90e55932e9)
(k 0x505293ad1546c45dae88b7d2f51ce91d68b93d4bd47525156b9320f7295d9d255529525153a62327))
(k 0x70c941c71395bd4e5101389120f59dacce54c87acecf31c2759ae438c6ff1c689c04bb4150b1937ce905d7aa02ae9e61128cbd5093acf342a0a0cf7aa02c7275d311))
(b 165
(k 0xc795c5d2947c4ad0a38aab11111ae912979323cc4ce9)
(b 167
(k 0x11763a14552745d2842764f2ed0a2890e4ea244cce29a9ea439d279136449421267723c9b599ca5d9254a5393c93a99)
(k 0xc79cc54275fe79842bad327298f19042bcd3362831b1cf2599cb1104d9858e11199a15122ed3243888b3d2945c993c9caf5))))
(k 0x11544d2139444dd27b9caf538496a7a72a4e5990b110e5aea7a157b4b15213949909751ef71507a4e9e632d7676315154852518e3293a67a2e88d764f03)))))))),
(b 125
(b 181
(b 130
(k 0x11514481082558fd5192a52b14899f6439c69da167ea36779e6832c4aab9c1123bcad3b929629f113338ee0f73b46c932fcab82a2a77a1e2fc7724ca92ecab7e94691)
(b 148
(k 0x33d45454ef2c4914d5273f4489625f90667bcc9f)
(b 178
(k 0x146813cc8da127da2680aac9727c7dcd425556439165a93e116ab4492ecf1015496248835ad48379833c4d1b041c6de69155946bb)
(k 0x24636ab27cc11f43ccfa8d96a51956bb02072325528e6939e655841a04ab2ed22cf))))
(b 163
(b 185
(k 0x38aac790b49393e2bf1b4d52798a02679f446d3e5d8ee8599e9d8338e2298be44c8cd71314ec9a2e902bb55a44a4a4e75823a7d12262cf4ed2735cee277233ed2f4acff4251b45cd737d06a5)
(k 0x2fa810812090a448f34dc2c9ae678ef495285dbcd3735d23152f420c895592e5184f9c4fa4ecff37cd7224a347c9727d2233d1f19f3142d4b35))
(b 165
(k 0x3152926ab916a9a92e85b3c87a467f9e68497a9a89f135389627d2ecc189b8c91a4e7197692a6a1768b27c26502c297a92a6a52a0e2717)
(b 177
(k 0x1727fc64f34d52945d0b4bd0548cd719e9aa268484ecb2b933e32829aeeb)
(k 0x3ec3ba765ca4e67bac28ccf759065d9ae91a2e7985abad291dcbb35d237d93e87cd42934d8cab26ba523cc5197241851a0e327f9253fd9eeb3049f9aa7b0b)))))
(b 113
(b 169
(b 100
(k 0x9acf51b49d2324e929bea4a12fb0cf4fd674267651cb993a367dbfc4968e88827e76b1a0c8b14c938c9bee744c266cf93a26849065c9cf01)
(b 124
(k 0x18a8b2842863240a7a3ca029320cb513393a3e35a7a41892b1632286026fa7c232a12093e3590616a6b32a0299)
(k 0x186a12b4a921c910c592a7c994045493e80a36a3a5e4997e55832a7cad4467646c9f2fc573664683)))
(b 165
(b 124
(k 0x48d114641948938d3e58a4614244a7cb1889fa53cc5170fb4f92627c9338d425554f27)
(k 0x1554fa9d42448d7111062382ab114fcc542eb04fa0cd62fcc518a49a7d272e542e3030a0d3d38c898984497241d15373163317))
(k 0x794f92641c443fe32858ae93848a7d86eb2ac539129192256952358f38b9321fa6942d13264894642ae7685a4eff0a14195a67bcdc61ff271526794d224cf4fc6456b0dd715)))
(b 101
(b 169
(b 185
(b 130
(k 0x8596b7b30d3753d2750d3344c629be4fac6a7a4f5b0ee4f90610ebb20c8b24dcf3b2768b9f6475fa66a931b)
(b 112
(k 0x18b01524fd2b41ad2256b0c265ce1164b569fa8098a6511b39d324654956a027e98a81)
(k 0x998ca2e9d99a80a0c28e40cee321947793a225753949c9961a02eb0ca3fc8133483106e7a3a0239d014a4813351b91825a0c811fc8b1e55aa7)))
(b 203
(k 0xfb2ed230bb619f666a466f8418c5234093f4d2ac8ca2e30c6b5d8ff53ce42ed0261b04b11197787258a263b982d7)
(b 179
(k 0x27ea72ecd72028bab640adab39be0c25d31483214cd05f3094ead9fa2cb58ee41a3a919026fa5ea3a2e88a7628c7d8ba6f9851149d3b2c46b5dcdc2ed0a3b90e5391640a2e2ed3f29d234193f13)
(k 0x203295a5712053933489a2e44d4e6f8df44d760790f672588e260b9d136be444590640982538d74046b29c834cd840a718b9dae619566690244cbb20e0285))))
(b 165
(b 179
(k 0x30c956b534b1142418d694c45711f495895d35299ba4aeb1374f9429f89ba7d3f94902e309720cb9b293e58a161747127e8b17)
(k 0x41c5e267ee44448e291b22408e31a54258cc4a2a3a94891bf5454a72223b293f54b25038c4662509fa3ea9a758304e3310a798a854d91850cc491942c52e5c755))
(k 0x27260a448b98281444a10bb79c647da5250a7617719888fa3ee2e2fb3b535110599da22a68fa94a2f1975877294830d7388c2248ca7d205fb25)))
(b 177
k0
(b 165
(k 0x22707445172251d20525)
(b 117
(b 185
(k 0x2371739cf31359da530b48d0f424ff061b0898bfcf34ed059ac44265d64084fb9dae559770712945d3b558ee4f9863589aaac7727c6b4459e252ab30c9728d7645c7d19c7730d076bbf519)
(k 0xcf45cd761575554512045d535339820839caacbb304d71ade62aa4415a314f4771caaa15d89d562240c1c79))
(k 0x1641cd5a9915479)))))))⟩⟩,
⟨⟨(b 178
(b 180
(b 112
(k 0x13289204b13d50f42c1d62a19d325890e13b48c54b11c46326516d1)
(b 100
(k 0x4f5112548742d1d204cd05d818ce0c31d2dc754590eb1)
(b 82
(k 0x13f3568b1d054451d2847a94641d1582a6a88b7c20f33496daa8a6a216699e863a7d35544b750e2b3b)
(k 0x2de06b14ecc743ca10d1319860cc8793820621dcc8e7f2546313d6b30c876f87505891c462785b62b87219fc630d1589326299e769b))))
(b 117
(k 0xa320cdf2c4672ed0502eea2df2548f3cca135c9f339473b05dc14fe4f8de3191634a22508e629b0c474bb2d8d25887f28c9581942e3)
(b 159
(k 0xaa9c695c745255731e56a89f6ada672737d11043d462ab6aba9aa3a1154fc7410f278ab454b85a4b3b)
(k 0xb114995ac6ada4671c54cd39463973010753796280ca50b1be4ecb1034d46769996e82ac6818a8de9c93266a0213eb9a9263a96889a50543c26b6313e8726676a5b461737))))
(b 148
(b 180
(k 0x28f034251d49c40d62a12068a9d27a98f290c62064aa4ca318d092f90e1788e16974a1281d1d1528d073b)
(b 174
(k 0x10163c8c913d43cee71d4bc4891636493519e68f08e955629298ea118a5d9224395a2b58e7ad3449cde58a7a5192612a9d244a3628a349d572934735dd32904fba6ee073d297e8e978a36b90f3b)
(b 170
(k 0x79c75034d5274a44f57291a8a938939493eb114752e3a93aec4a602c7)
(b 171
(k 0xa4c9d2f28d4d2ecc714931e8aa6c8c106ffa3a5e49aee6b94613f473d64f3b)
(k 0x276f358a0291a4e7e874d1ca349cd70a3509764a87ad5cf335d279db15ff1d0a3cedfe95a5e07ad253b74bfe4e6b926488afced272052318aa1364932454715)))))
(b 130
(b 119
(k 0xb777c162a92a4693c1d2b3fd03444fb27688a470b3f4132a7919fe7ea2295ba4f5)
(k 0x474ad2cc7524c9d284b742ce913e33a0e1e283b15224ec14122ff2763a59a541ec712b48f204911f65623aa7a4e9db147d245fe7aa8c87))
(b 112
(b 169
(b 184
(k 0x236338ae13ac584972e93653708b7497327244a314ea29024898adf)
(k 0x1334242e6e92464e99bfd3758d0526e93874d3d1d13953dd327af82769e93ba4d9a3c6cdf0758da1641841b65026f93715d6cc6d0b4c8df2758a0b25d19cc50c6849d4276122ea9e6fa0dd33b))
(k 0x82a0ca337d5f13b84c8cfb21658a367aa3a40d8a1749d314752dc314f54496f3b74c4437d224482aca5d22453b2dc752048f62a02fd))
(b 184
(b 100
(k 0x1267da16254b32ddd311055424738393e859f649ac442e0e2e9fa7d849bf60209ea66f3073f50b405d2c7)
(b 82
(k 0x1425d3a54937d2b42c2858a1b93e238ae5ba567fc141fec583a16499ca789a24ca5427c5737e5613f3737e36a59fea3364205fa7fa22a89f68d92b858993f501445d2c7)
(k 0x26ec75dc8db7d2731420e37426367f0b1399229f1b2848e649858c74a1344c70c51a942939d8315633b46dbe67095319be499b22764599cb33fcb94ad621029f15d468f)))
(b 100
(b 196
(k 0x87c25153f51b474e90737490e499062c9e25b93220c3a4e6368fe33a64f163846e127f27c6722c9358c1c1762a3d4692c4c71cd260d29320e165b87ad348346d6d16441addd311)
(k 0x43c524e999820d494cb1c878dc1d2b3f43ec5b612e94a6667f883d74e9284e5476371120e959fe85874ca429ec74196293c1e372f))
(b 94
(b 196
(b 175
(k 0x668d29346d1d23af52dc23ac32ccd30b0f58e8ea5bba40ff1d3a5032e93ac5)
(b 169
(k 0xa3ccd37033cde2b050c5949d28ec2424d5a1f9227a98a43c9c19d322c60630a4e27d7b9b81325d6f906849fcb32449d1f874acc911266899c9dbfc6c51612979fe8a8c32c64e73)
(k 0x106c53a48731cff49d0947427e5679a4af1)))
(k 0x5155150a36859d3113c47d13e6190e8da0b071268f))
(k 0x122c521d2725429926b109f5898aa3)))))))),
(b 154
(b 108
(b 167
(b 182
(k 0x29b015d4a5524c12543bb341ad8aa697281)
(k 0x9ac653b25d1102665357a2a5a9ba6b1348547026c8f5b629824c93e039c558a6d2549f2052f2b16b838446ff5d54f06958a11dc9b254812e6b61829ba38398bac52b49527d2f27))
(k 0x40cdd399aa225bc540e6971de56569724fa7267adf1948449eb62ca94a2a9ab16569089aa52a107762cac813463f0151c466b629e6f89a7e88a424ba76a38689bd47334c5484974664f07))
(b 110
(k 0x8ca064da046f2a4285024a9ee88850c0c4ee0a89a4f194a51f524eec503bc154299a4eb2a52889ee4889da3e774d5298aa949ca0680a3e3ba0a9f)
(b 117
(k 0x28f2713356c651f404126abcad2f8ca2660a6693a3e88aaaa39b20ead92860e062408d46b23c458eab7294a1306069b1274ad0527632aaa3e899c228501554d988813b194d48aad2dca5216069f)
(k 0x2b60694a028c90a48982b72f44ed074183fa568324c89385b29f25ccf))))
(b 160
(b 114
(b 81
(b 195
(k 0x8f1dc99254d72349d07523a840ee838fa0a6d90ab7)
(b 85
(k 0x7a9d4cd1152ea5a3592b1929501)
(k 0x19b034842b60b190a548a8a5c890c14f54750740c4e8ea52c555a7347c466763ca0e8a856c851b44d3141db61dc834be0a0a72f24c5f51c11d5aa3a0d0122aa29de3f7b)))
(b 91
(k 0x465ea66ab4ab595072841d5427a9232d0cd81aca82a0e2f6227ab1412ea16b9ea66a32a5)
(b 76
(k 0x174f29708cb14baad36cf5244b94b49308f8aa320eb378085d4b51f4158a6da842845d88a3e7aaaa989225651d3c8972ddb6a5)
(k 0x4548f285014649d2dcab29422aad4796edb17a8c95687c448891a4e8224ba62af4b7245564993218a4b1748d23c9950894a3a8cd14bd41d1105d62847d65494a4873ac555a6d))))
(b 110
(k 0x62843aad111dd3bbbabe9311f1d926a4aca8288667956478acc152d364694ee56912b5c7ca62ba80c7c954ed491592063290a0f0541cdc73)
(k 0xad4646da226b88125688a3e8d99b4741414e3e56912909216da0b372068793988a0289b5d7a4a947046c9f4f51dae5649595a3f114dd0562aacc1)))
(b 130
(b 175
(b 117
(k 0x4faa4ab1e6a12f48d9e7472542962a3b90a83a6a2ad15525353697a2f52a2150714a42a85152553f032b279a6aa991e5589aa5cab4a9530f06d9a92a5e8ba14a5d8a8f226a854a4c180acb2b)
(k 0x46d6aa103d63aa524d4748aaa81a5683852a7c1654a5a8ba0baf33692a96ca4e714b1b50afc7a91a5594280af4a9))
(k 0x2767a9570f0812d5ea4b93a55942bf27cbd13b40856b34a5285155f8cd608cd5ec0cb71326698208150afccd2a49f1e43b606c59d824d428796abf334ab2a450a1e54a8a76a32c570c1d01))
(b 124
(b 175
(k 0x1272acb951ca381b54275234a93d41d62b474749593a0ab51528193e206ab1dc9f2549393906ab8a1142428e65492aab1dc3995654a4e8ec5)
(k 0x9904fdceb53144ed8b2f49827d7b3d54c77304b72d66e126c50959ea6eb5a385c956e12552f4ec2556a70d1cd140e4f07))
(b 190
(b 94
(k 0x1266b1109b902e14060e8e99abd24ea3a9208b0351c954acd92a4c11555493e9388a0ac5)
(k 0x40849a04ad2a5c30740499254b70e14995927ce1256228f8d639b14cd30427ca11c26d98a49ab4b71de0e206a5544774ad47116cd8ee49a8e95b150f47622bf))
(k 0x26ac12854a1cd6a5b9b255d0351cb7115ac9524ac9cf362c448d926a399a1b2a9334bd2d4b7304398f288aaa70afea3b164f07))))))⟩,
⟨(b 184
(b 124
(b 186
(k 0x15183b950916b849cb3d52c5157a72aea74a228ad244e92a318ee26e4f4f91b498a594d2f19)
(b 146
(k 0x3cadd0724c7f46427a794956e58d5757d1149492d2e329708cadcd623315496be9f)
(b 181
(k 0x13d577725c09d4099d563d8fe24a9ba328faee3b1ad2e6b927630f249942275453cd370934ea4b5f4052e5c9dc5ce4a8ca728fa562bef34ad8b5de7a58d5f18c1e4866b08c932ae6e9f)
(k 0xc779d7d0929ce51b4396925264aa8c2d19))))
(b 100
(b 96
(k 0xd679cdd3d49cb59bf19107a2b952b49492c2d1f13772a3250a4a95a3f1d)
(b 180
(k 0x28b0904ec968a598978cb4ca4abeb1a8ea5ab62931541ce52bea3d163327)
(k 0x1ac42a328f9cad32ac8b0b5c655fb19154651f39525bdb7c839ca4b9d72722a92c2c79a4a8c8ce0b283d8dbe4653d3cd4951d4b93a3e85ca44668eb9)))
(b 146
k0
(b 76
(k 0x92b151d524e542c9f11d465d73754d2903a6d71975c9cf309f72a564b96612e9d2ce32849e745)
(k 0x2931b4652b2e446545315555252b49d6a314315a68e93e92c650b4ba3eeb0ab4763292a561e46756d2b47cf34f916d7)))))
(b 160
(b 188
(b 146
(k 0x19f5929ccb51cc52ac25cca5b95644a0283)
(k 0x22c32d5692a030b35d190a2a75515acee559966b83ba0cc532cd745c745b956809ae8c9510e9acc64b732d0135e3b4f03bacca33248b316325b8834649d2255932d4ed3))
(b 194
(k 0x80abf254850d47d1929eb196e434b71dc9dafa022e2acd2c52d2f6b21e331d04bb3ed692a1688a3e90925464ab52d4edf)
(k 0x2db1d5ce730d50d15484d35049ec64a5a8e23251b4cab2dcd78da02a1c94df0cf6fa7280a4a559ae544acdecd79ea871f)))
(b 180
(b 130
(k 0x2db1f5152529292c75192921e41e692932a47b18c9f8690a4e85953ae92f4b34563252e4b27)
(b 124
(k 0xb1bcc32d63afad71d0f354d5f4352524d974f4640533dd674a65a222930d3962e49874c650d32ce5afa4b27)
(k 0x4acf34949293979895a1a8932d6b4464e1254ed8d512dd19041a74795b90a40aa2142b744632d327c42afea793a5eab695a4a1518c8f78b72c9e8e8fa9c5f)))
(b 188
(b 130
(k 0x53e4b2924ac51d5530359dd2653a1643b3c5058b85a4e14e6d18d275ea4a2fcab45c3465b224eab6474e9a4a4a9f)
(b 154
(k 0x51e1a5aadc4bab25c94e25c85a2ac71932d4327c25d0d51c9f5b9515153728b4758d1f8c9971d1193ba1a6785bd647751ce55a95951d0d538a4d1d253953e29d3727ccf455250ef4710a4fdad2f27)
(b 124
(k 0x3954b93aa280a8a85c5c6b60d8f09721c9d29ca68b8d6a2a164f84e9cd0b49cef6b13e4990224c831ad3a1e52539556cb)
(b 178
(k 0x23a7d4b58d0b1a6970bc5168ea89968087ae249793a9c5f0abc663a85a867aa4a80880c35192768a5150d1ea4fb950b2164e77)
(k 0x92aa30b27c0f30d29886b4c929ca3f4193eb70e552e1b2727486a3a14b5ba0e8a9393e7a9728aa4b19)))))
(k 0x47450d25a2a528f9dc1dd199b98a4fa3a94bac47e3ad7119425258e8a5ca49f53d418f89d3ae6ecf))))),
(b 165
(b 173
(b 190
(k 0x53977274dc9712ebf27c45a662c92e6290e4f956a316d5264e9892e93135aaa62b1a3285a9683)
(k 0x16f4cd4d2462fa569ba668cd95314a535093999562f97651899a8cbf24cab50d4c0a73593a6295a1294aae2c7455253952d338ba9c2ef35899e694a565dd0b8ba1283))
(b 179
(k 0x13e38aca89284949431d24e949264faee5ca1251a9d2f2ee9ba2e8584eaac972ee4ecf0a0afdfe1431d2f62e849455856545c812f4a116422e0eaa90250ddd0b4be2683)
(b 191
(k 0x2aa712848e9534be2a84889cbd354743d63a889c533aaa740e29aa0e2694a46d11267a9565c98a6784de6b134453342d2b41a12bd)
(k 0x83d451d43c4757d3fd068494267d5427ca79391789a6e848b0aee979375de6b1342d0941af49395e4f94a5f926455fe91a56849412825566a8aa5e4fa8a8330626d1))))
(b 158
(b 173
(b 82
(k 0xa520452e2ea3aee9b903514550b26a8594358d4b8b9029ba2c218b0c654b644514dab0d545aa1)
(b 100
(k 0x968b93a125300c355a3c9cb693)
(k 0xa3c9c93045c5d7648d6554d564f9267125c18d3e5f92e0b69f2fc979a95694a540f3275592642cab51c9345a672f1762890213f3530926116bb2549358888d5493295431d)))
(b 181
(k 0xf587cf47729d11524b120c4562230962a942ca101ed771b58a6241942b314f9da6ea3aceb7a72b5a1612e4fac4834e6c699c64132bb87906d1)
(b 177
(k 0x49cbf2526793e7124cad1122695e498d64b956598ee2f4b327ce34124e4f9272f0a3a2cb629a1e8ba1289a9c2168b5fa8e84a6e83)
(b 193
(k 0x254ff089a768356ca73d57a8dc45293450b08324dfe8993e8da1719)
(b 201
(k 0xa3a0d414a6125849348d297fc648da330b0a75fce258aa6a0a5e3c849aac49b06831ac894e57b11)
(k 0x11b44c4ed0658a827ac447d45d09020e36bda0c2c4ee369b9ea94a2285831c9d374a49f24ca73d56319))))))
(b 164
(b 95
(k 0x7a96319276888c651a27354252709ea564e41a8f0713b9aa4f15)
(k 0x14a51c351341cf5099a4cbb86a2a8397b2708ba39a65997a84845a4cb3939468984996ca34098941c714354d5541272786cbd15329074ed1521abd25e9d9a28991681045afe7e84a5e8995d0719))
(b 159
(b 179
(k 0x1558ea8b1116593a8a88c5d1546c88a6a4f67652d638ec3c93a2a9da7a8894f4fe3b13)
(b 173
(k 0x15e6343c9322c9523a8ba92565395254d93a62af820cbeaf29d3125ca34766a8110f8e97a4e62654a6251e3617a932954d314612a64eab)
(k 0xab1278794e41af4d147420e768792a43e3a53a7415327559a29da2e8e82aa5383c9c41c755f4453b45d3b13)))
(k 0x11d0afcee2a8898aab504bf17b0b4d41073d5597e4ba4e598ab20ca32ccbf89c1c24ea64aa3a22d27544970aaa4d275788351cd5025f817e4f5f51d774d4a314c555073cc7430a3e84a0d570d)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x80040006100008000000000000000000000000000, 0x40189ff8080010000000000000000000000000000) ∧
ClosedState 279 (0x44004180010000000000000000000000000000, 0x20081ff8002108040000000000000000000000000)) ∧
(ClosedState 279 (0x1040004180000000000000000000000000000000, 0x220a5ff8002108000000000000000000000000000) ∧
ClosedState 279 (0x8000040004180000000004000000000000000000000, 0x21085ff8002308001000000000000000000000000))) ∧
((ClosedState 279 (0x2000000040004180000001000000000000000000000000, 0x108021085ff8002108000000000000000000000000000) ∧
ClosedState 279 (0x1048006100000000000000000000000000000000, 0x85ff80c0008000000000000000000000000000)) ∧
(ClosedState 279 (0x3040004180000000000000000000000000000000, 0x20085ff8002108000000000000000000000000000) ∧
ClosedState 279 (0x60004180008000000000000000000000000000, 0x400030481ff8000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x48006100000000000000000000000000000000, 0x8001085ff80c0008020000000000000000000000000) ∧
ClosedState 279 (0x8040004182000040000000000000000000000000, 0x208a1ff8000008000000000000000000000000000)) ∧
(ClosedState 279 (0x42004180300000000000000000000000000000, 0x20081ff8002008008000000000000000000000000) ∧
ClosedState 279 (0x40004180000000000000000000000000000000, 0x2108021085ff8002108000000000000000000000000000))) ∧
((ClosedState 279 (0x48006100000020000000000000000000000000, 0x1085ff80c0008000000000000000000000000000) ∧
ClosedState 279 (0x2000840004180008000000000000000000000000000, 0x202a1ffa000000000000000000000000000000000)) ∧
(ClosedState 279 (0x48006100018000000000000000000000000000, 0x491ff8480000000000000000000000000000000) ∧
(ClosedState 279 (0x44004180040000000000000000000000000000, 0x20081ff8002118000000000000000000000000000) ∧
ClosedState 279 (0x4000418000a000000000000000000000000000, 0x20aa1ffa000000000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 117
(b 130
(b 102
(b 180
(k 0x4dcbd4648918485067a390a3097af928d312743c9ee4e912a5abe3ec940fa791c5264f91219c6315d071f)
(b 156
(k 0x1274544c57a83a6e8ea528ac34850f293a5282a3a8abe49d22a98a0f25)
(k 0x1232047132c4a9123f9464ead48311c4952a42881494f220af94c50d52d164eb3c27cf24590a07d23a2c83a393a2d502106bd276632b)))
(b 96
(b 182
(k 0x13b1b11b67886258ce319e47128c851fc7706b4e98e518c28e8e23e90a2bcac67a0a9593a83)
(k 0x1ae4645a364290b9586fcf51b4ad253e6b61f31b3bc8b2152ba391c217258288595ab6798f9465258d93a83))
(b 98
(k 0x1df2f4ac772d40ee819ea3292a622567795cb523d6d1b0ef4adfe8aab69b9ee8da0c0f2b5a78ae4ac9d3b9bf1f)
(k 0x1477fa0c9d106528f23f9169311c671dcb72cc1e52547cfa8c8b596cb30d63b92659a36791ed2a1de3b8d76f4953ab5))))
(b 124
(b 182
(k 0x27caf09d3da5c8116ca5254a11fc1946b4f8fe22a974e8ea408ae65a0c14c9d3384e985069392eab09399d250cf016395e05313aac813c880c8d7a194774951106b3b906cb2844ee6e6fc8d3a93)
(b 197
(b 102
(k 0x338f26548cf91d43aa228532cb307d7c8ea418ca40ad6389426598432996418829d)
(k 0x5b274af1e63f8d64ea7ccb284a509dc64b639a4e9313a25eef415172753e832127b82960b194952b424ee79884a752b4151988a4e18c934dc276332737e4697))
(b 177
(k 0x20c611e50d3e4bd12e869665e98e4e92695bdd191113093a578d6498e25e99685)
(k 0x3c90af941c8c8c2598f24257d4ea4e772ac24cab28497639663aa322853a2db39184e942c8c105254e90a30a1acb))))
(b 160
(b 102
(b 82
(k 0x4ec1127f0b88eef0c25990a2791b3c93a3195c566768d91b4351f464496373ba389dd1d1f3be2267)
(k 0x37c18d129732c8f9469bbbd1b13b25eee19c978b8466768f99c979b83a52a2099c7d1ec3ca5e8e53))
(b 92
(k 0xb728d250184eeaf4956e79be53107728d6ec7044abdf20633bb051114c8942947192cc98945474a141d018ca56799be8a87720e4a9d)
(b 98
(k 0x7745c15e3277a86471193ba224e9de8346d0104e97dde3f888bbcae7f8ad95d3b3bcef1f)
(k 0xeea505731aa28332d0105292665254858c84199c471318f9062df5b23e41cee3282a96774eae413b1f7788e1d71f51cf9464eea5a36202ef464471dc3ba7506af))))
(b 154
(b 182
(k 0x49c9f4ec20d5e5b93a649014fbbd2309d28cbe2796e2b93e1d827c8cd6b50f914d3b91912959de93a5c4298e59885525252ccc73c880c651524f2548d4b4e53a77)
(b 202
(k 0x3ca556a7f9060797cc8d2e9595e42adc5a82d91d3e45829be52e4995e95c9c52e4a8aa74ad92795ad6b1992a193e5a827d72477f906183513d5154967719)
(k 0x2577d46485434f92321f28531c9d5254b434a14bc8c2b72742a6e49e4aa8a029584ba5625e76858ca1b15)))
(b 178
(b 76
(k 0x14b47d3d23e93b1d5b4c4850a39e48191a4a27747149c0a775b4c52593a3ea8be44ed3e5192e45a469595e1f3295751d5350141d3d42c6450a8e958c265a0e033a392f4b5de4a8a89cd450150e3e9d)
(k 0x4f6d69713a1195ea7cb3274b928c8b2b91f2150b4ba972b54c4fabe4ea86a89a679c6c4b9665e93a92a2a8ca3f3b))
k0)))))
(b 177
(b 92
(b 160
(k 0x56d2b12358df2b394945d1f4bd2b6f9d6cf3d4ef12577a5e2a2afbbe568c85758e4679c3428f397c9de92a764e89dd1e331b)
(b 184
(k 0x24e59092c2d3eb711f2253ea28ce3a9dca146c214df3a9e67ca1692a3e2ea809643aaa30b3cd258684dcb3273e4f349636a713b2992685aae3988c8c78d24d0b9389d06b3c8c24eadca157dbecf)
(b 124
(k 0x1170eb8c9e685a4a14cdf3ae3f5913b8fa4e929e6afa0b11)
(k 0xa3cdc4ed122764ea32832acd324c730ae298e727a3c6cdf3cc418b28290a8f8f54de76434f38dc5c5ecef8fa1a85a2eada5e82834dea9ba8b1949656eb))))
(b 102
(b 82
(b 196
(k 0x7bd1d5b50ccb28ed0a8685c94df4ad37236aa9dea193e2233751ef71f0b4c6e8f19)
(k 0xb19eecf22e19f4f8f9d2af9ee0c76985a332b0596baa6a39eeef29e95a6e79a4a8c82752f6bd3d632155faaa2e15f6bce52554d1f4dcc71b))
(b 100
(b 180
(k 0x49c85274f3085a4ab68692792aaa95a324e9e67347c42a4a24e671d57a12f9393cf279a4c495665ea3e6393ad7)
(k 0x21ef747c9357d2f4dcd742cf31be8c9f25c885b7d3e23e42d750b1be338e610a75459264ed1cae798f98ec8c48e328fa2e6f89b9eb193e52527e8f3b))
(b 124
(k 0x11791a228b23486a327ba3ea10c29293a8f90a49892a3e9d1d5961758b984751179da4e9d40646711f2639168c9665b91a4ea3ed7)
(k 0x339971b3d49d9de498c66f972892dc1d6364e9ea4f93727d1b5b96a10f2b2328fc6cf53dc524b2ef3e512d7))))
(b 97
(k 0x27719435170f9adb3d1b3cc3e56e79a328305fc34b92387322c8724cbf34e8e494f33e50d4643e54e869734741bdc5aaa25ba4e8c84ea9d198da0205bd1e7677a0e6e202bd49e1b1f)
(b 82
(b 130
(k 0x33c7ba172b54d5b4dc4fa6e8699e7bbbca715f92a569b94e8f8b8a5e59aaa331b)
(k 0x14a594f52b24d1b3a55150c33e871f1558fa6e8294a92c0428af7959fe8d94546c894a48547d379dc650b09bb2e367f9def3))
(b 100
(b 182
(k 0x48d190a63b8ce4f8d68da749343424f1b27d26d7)
(k 0x93bfc35d0b214f32dc8d3746cf7246aaa7a9ba4a6b9be958df7ba175b4ec4950d2764e126ff27daea890a7b824d3e5b3dde61fe8da4b274ecf72763347))
(k 0x236369f214712e4a321c08e9d214e23990ecf04fc9dd66b95e869e613e7b21cb92bc5b67a32770eb2957223e4745cd71ad6a8d8af51cb916d2689))))))
(b 182
(b 102
(b 130
(b 180
(k 0x5b53118c2aa9d98a7283d8d25564538be3193e2387924c85274953390b274af11cbd03cc45f24e99d2541d3c3d61abaa0ea4a4b27)
(k 0x93163436466718c42d6395a0d2704eca6569f09d3390a3c9f24988319e9e2bd3e93b3cf5))
(b 124
(k 0x16332d01444cf1713a9390a2748d53cef49cce1031749d2e53033b2dde1de508fb774253729a4e9327c275de9d827cec2a502ef3e4ca3be22a793e0ef27c829d2cc4f1e59683)
(b 100
(b 82
(k 0x2174758c9d3dc13b6d1fcc74668f1b139b6aa24f951448a5905960c7a3db5191fe373b)
(k 0x3ac5c0bd2c93e8e2369793cce932e49f12327e92baa1286b7c9ba4684a2e7ba4e075a4a3b374256f46d272e67653))
(k 0x28c9319cdf45cb91464ba7628f1b2847d3d4ce5c94c3d67616346e766715c9ba369292580bbdee65a0c9f))))
(b 97
(b 95
(k 0x58e129ba36a73aca324c2a31d9d88ec648c904473944deba693bae414d6a3f94e4b820dd4534751148cbaa3a7749b3c9daa61d280a9e52499de05d4bd64464ee934459e34e3683)
(b 165
(k 0x91b1d0d3dd1920c2ab0d31d2948eda79159778eb29ccf34c83598aacc48363cdc3dd2333d6648d8f2516a538d649849a7cb56797ebd)
(k 0x5d4eb51c2e5ee67c649c8ce638c7434f20eb214e52743411351a6c65ca814940eea92192931e4a7c81b506a733c971ac6128dca20c972d4cf02ece51b41a9c610535393e5a9d4f2b7)))
(b 130
(k 0x1271dd4e5b18cbf28c2d61a0f30d5395e3b8a71dcce931059499e4ae1614f078da0c3eaaa82a0e3b94e65880b2d0d42e5629307496369f)
(b 95
(k 0x9f075a25724f9dc932bc9746c299463593e49c770fc9f15d7249e36a711a4ed27202eb5d4df3db3c2bb3d52a0e809a68d883c04bd46e324eceb27d7d46dd283)
(k 0x1724f99eeb15149d2183841b3d7a535aa19c8346dd319126659464b93e13e3b26ef715d4b54d0626e674349f20cdf49d4e2f49f2346141ccb25d9f01)))))
(b 102
(b 130
(k 0x27d128752c25f0b929f298b3c3c96e5a91212585d1c854649d4c54f232167ca0a9ba4e87a1aef2168c996929065fa8a98cac578af1233c8ce857c96663a164e94552d0b92a571b)
(b 124
(b 121
(k 0x4ea4c7c94a4e849cec751e46148eee432342953a688f23087349a1a46d2c3091a388ea52c2ce9)
(k 0x84c1d273bd4b42ce9093a2ca60c28553830be54541d2a4c509508a5c9d0945c9393a92a0284ddc49e327ca8a850853391657c2ce323))
(b 100
(b 184
(k 0x10d0ce49893c25253c9094e9be74964f921a1bf6d92a630b08230aaa9ea026a9d20f27519df285)
(k 0x163a5a17171f292a1215142be49d4668f1b1e6216f9494f2339163e50b4954b4649d208b31e4f94951224b1b52c79c2d973b))
(k 0x11d4150b0f9b1a4b1b))))
(b 130
(k 0x42d4e4f913251272154e578ee679464fc1c469264487f99c7727d4b46c7b5392a51b2c4759683a6e10b4fc960a14eff3bc9f4663683)
(b 82
(k 0x3fd0546c4154546d1d20a0e74874d2d4746e329d1d68299677c050b084a9e768da2ef3)
(b 100
(k 0x1e55b0a2d3525a395115ce944c650b24a13793a5d5b918f30108d9ce8e12f193fd1ba5a749d8462770b46ce6a59274ed26f3)
(k 0x8cd15434050b49c3fe4e9292e8088cd1caf25d12eb3cc1cd2a4e87b1cd6a1ad5e1e69398c5b1cd3e494952852ecf)))))))),
(b 132
(b 81
(b 163
(k 0x4752f345470f51c9b20c1ca9d70a2b170a1c5e8a8aa3e8ca4e146913147721ca529d6f87cec15a4b459c2319364182ba8cad23c6729c15b43789ca5ba0e8b23)
(b 169
(b 184
(k 0xea98a1660a32f114ea9ba454d2253a8ae1093a66a69b891264a72c4e9a2bb4dd)
(b 196
(k 0x13922a89a7e9ca337b4244e66a59982a8a334549ced076a8cd6539170f0918b9ea5494e589dae1)
(k 0x15a1896e8cbc539374b33d4a29d29c9327d9ca8ca1e24a9170889aa50f2cc750a34cc5d157a8a9a8ddb43)))
(b 157
(b 178
(k 0x13943d534dd3140cc5123a292287c2d19091a1a32f5)
(b 184
(k 0x4e5571d5450a2a64e941c24e109aa2e72a4c3c9b131a297a4ea1e76a330b)
(b 176
(k 0xc1a4abb0b3a4e10f560a06878f570d4c20e927081d662fb519824dd7c7a9824d5c298915545354fe333b)
(k 0x87135a2a8698a5a8caae99a7f0954d0b4bc4d696adaf609d35a8c8b4cea68c83b4d743454f54dd031ea9bc66770f))))
(k 0xb326a2bf354648a9d29c94a4fd458ccedbb033850b2269a92547caba32afc4c9ac3e76a3892b14515468a9324db444e66ae58bbd5233b4fb))))
(b 109
(k 0x9d9c932c52448d2941d60e85a1288a3a488b2e92c421745419328ca2a349621146d2c5153a826d0a4549b42c7d1dd3a6308bc0d0b31a32a32458af1)
(b 95
(b 157
(b 117
(k 0x7f3b41c25374bd3340c1f6839898245aa29dc4c4d46b9d8fa60a3231c3d0b1153f68a8792317)
(k 0x22f0b3ece912d6ea8a74a2e5150945c1072360c2d228d0d643922378fe8b93612325c3cfb45ac444cde22b23465537da768b9d299))
(k 0x265113eced4250b276264264639d8eac581a4694a2246aa29694a90a16dd3840da91728a2c8d1d4250f305176294afd))
(b 88
(b 184
(k 0x1f6a91d408cab5e24b444dd3ece9458859d4c6b13f4a5)
(k 0x11742458a12f13b4e903755af53f51a83a2a708ea4c9d206387bc5035894b3b3ec43dea26f0b26418d6251c3de217a877e87dbd4b321ce12b50b1d4e9117789667dac60f43))
(k 0x146ed83b144be2684a16dd45ce10573751a226f541cf13ecad2953222e54bd4fd41c9b1257ea0e08578c4d232ba8ca56296319)))))
(b 117
(b 92
(b 130
(b 66
(k 0x1074cd1752cfd49d0f1da10f6ec7c4cd13172955781a5223e93a1e3921f153842661eed83cec47eb69dbdc7e84c60e8bd8d4b42d7b769bb23)
(k 0x454ed1d4e13f5034cc11641c1d4b919ee3dd0328d0f2068a9da5b1031d63e76a0e763f))
(b 109
(k 0x9d31c64fd09cd15194748142de3031e49110745e0628b0745d057b94a18dfae510287a0e8e8ae0d70745c8122d327e81ae1e93af67eaae99ced5b5ad5f08bd4527b4a1ebda6eababe99c8cc6ed)
(b 95
(b 66
(k 0x4cd5f042d253545c8cc3d7b78a3e729d2938514630945d1543dfa58d1f3a50f2f72745e0f3b074a150f42de22d331292bdbb60e72876d8d4b4d51955ca490660dedfb231196dabe81aaef7)
(b 48
(k 0x4b14c3b4f254a6ce915c7710745c427ba2c17d32998ae3a9d283)
(k 0xa6f1414fd3dc8d3a48b893a1f073f6768590720c994650f918997b90399891a0d174d4e98292c41896829ee29933414d67e9d257)))
(k 0xc72345cf7254a54cc91aa443c634cde281a0a709b6152634cc52e2e83bb64e36d550dd6b514e110a769ce999ee6343e3281))))
(b 124
(b 94
(k 0x7eaa47aa3276a167ea0437a7503)
(b 86
(k 0x8ba4625a053340cf70638b8de99a46a9063bd8e540d324884e99adc265ee76a06879fa9d)
(b 82
(k 0x40d0a52adc65234812543dd338c9faa92441253b4ccfe1e2993f4fb085bc5323a9fa709db2340cae2650945cde22ef73ed033b50b3f4465ca858ea709da7ec8c7e9d)
(k 0x4cc7c6f0ca5691249d4a4c8e52b4ed40cb12956e63))))
(b 76
(b 204
(b 95
(b 66
(k 0x449b7093750b3ecfd2127ea172320685bdd0f)
(k 0x24a64531ee91a8a708d61fb23099789ba7ebdd465743c8b02b22d327e9ee35a1e4b11d82a328fa0685a1e979f642d197b90b22cfd10b789fa8343e463f))
(b 98
(k 0x6b6e84cc8d2f2b94b190aa1a8d6769fa3f5b64651318dee810c66d9fa3a8ae465037badc1ee6f899fa3a4dd82a1ed7)
(k 0x206f736c3c532469129aab4e9254dd3f41cb193f922a5232182813f50635916a9)))
(b 196
(b 168
(k 0xafa8c12946a74ad2dc7e54d14a509d839065f8662327f25a644eb850f)
(k 0xa32949d063519525282bf079198d0f4edecd713f8ca86145a4a7e9d849ae878266071f48ce93b48f841cfd554e44b19d3a218d645c1cf543ef63f))
(b 168
(k 0x2755f35ced2dd353f4afa8b2343ce1)
(k 0xd73d44c5d26bc1ce136d0b4d41be8625e2ba8daea8a6a8596ef139c09d31c1cfdbd89d031ba53b0713afd4d55749caf231035b9fa5f896319ae138de20f1340d2913f1f8de31c550b3f53af7))))
(b 68
(b 95
(b 196
(k 0x3a6be1fabdc8d366ba267ba2e8798d330cc4b1ad051023c4fd3b5073a5034ccc683091bf4c694a065461e99a268b)
(k 0x283033b50f3dcfd0f7afbec2aefd36cfb3dcc61321fbc4dd3a4fd41876c2d1944cfb3dd1723))
(k 0x22c0c6d7194fe4a845e961fa2a76b5d3319516ad244a515c9b))
k0))))
(b 99
(b 145
(b 167
(k 0x31a24859624492a2c94b09ed7cc643ceca7505028ec647904babf3b319368ec9c20a8725cb210e794748929e76d7)
(b 160
(k 0x3950b3b85342d0e47d0c455ca92a3a9d0878594ea5a76b38bf2055725e0a204e509731aa49542e4319)
(k 0xc7270876ba321aee946497204bf9da470539423e1217e770bdc7c766b8f26328c839d840a1c6715ca70aeca53b3bb5e26f5)))
(b 153
(k 0x73c150942cf540c819ce4e922949ea4edae2069498ce75bc444e9ce409ea5b99efd)
(b 149
(k 0x9d098945ee81a0a40cfd40a0c4ca42819f67eab41449921dee23b517ea44206327ea228b851c951525c3790e916b94ef5)
(k 0x13b82a4e91a2e89a1e8a90a48a16848a91c4671d4e71523196e288f23ac944ea4423b37b288318d3a8a8ea33a05fadb))))
(b 105
(b 84
(b 130
(k 0x1c282a16819e2e7081d24ca4a9528cb74f72443dc811b6924aa168c922f5)
(b 81
(k 0x6dbb4e90a1c5dce9e9d28fa32939667dc1d1340cf70ad8c90b464ed484c20d4752ce7a39dd2f1206a4a42858a94f632dd21e2770f464b378a4ea383a6873b49e0e7d89ec653f7b868c9e2ef5)
(b 95
(k 0xdd3dd03166709db07133b29cea79ee5982cc64b32565af1026ef7a491de28e9c276c2c27663738b28ea16e908cd2de268a4a8aa0e819da749cefb)
(k 0x40c9b39ced42cfb097318db1904ed9eb339c67318b20557aaccfb548f248a3c8b))))
(b 92
(b 66
(b 159
(k 0x4cd1743c1e60e6891e12cd6748a4c9d174d51987ceca8a32f7)
(b 145
(k 0x232f141d05262849ee82a169d1e4d70aec9e76afa1703)
(k 0xafa7410b25a75e242ddaad3a421e8f45de274a060e9b5c26668582163f5bbb519919eecf11fbd9eeafa7e8186bd8e2ea5883abe9d45e0a93a1ee7)))
(k 0x123299ae811e46710f40a2e7b9173ddae5ba2c21e81339192d9ee5b8fe08178c8d053d4a6bf1ac204ca5b91e23ce740c532dc8cbdcf50f59da667396f17458aa8f29d0ed4cadc99a3cd64b))
(b 100
(k 0x107409ee6b10b91a2e6b9ee8b)
(b 124
(b 94
(k 0x3c43f41d1749d2323c1331fced5352d4384a0673a16216e92a5193b64663)
(k 0x9540952632747940c99a3e7da2283a5e37a12a19ce1eab358ced49ce7085bc57a549db231bc3eebe8ba063ed033f8cf3331a3c3f))
(k 0x3a4465fa746b26c3ed028b9ea7b88ebd5ae81a2c0c6bf4e83860e9d35c5ebd4e940ced4592a4d88110f789ee8392ce90d17aac68793a81876c5e667498d1f3b)))))
(b 109
(k 0x1db4b48882c550b569dc48a8a87a5246896998c697)
(b 95
(k 0x910af8e5ce439a210e592050b15d22f111ea581651a912050e2b92ee508b488b22b92e48d3b4150f1079da1dcee910274a162b846bdc9911557cc68110231932e94b87bc2c8d2249912982ba50edd)
(k 0x14643a648923418c876e9220ae770f7414ee818aedd39d460fef13750701b4ecfe139ea839dc48a1d5a81089ab497b5a460dd81922102f53849921dcaad344e90877a93274a2681ace768f)))))))⟩,
⟨(b 133
(b 155
(b 148
(k 0x156a124cb34a462a571146c2528dafc9351ccf79c3c24d62142e12c5354b5015f96e1497092ac54a52d55c242b58aa293e122c52dcc755a6a2871d4d53d43d630b)
(b 124
(k 0x43d3e49b1485a3684a2243c2053a48c74fd2851162aacb3079a44b33fd018ea1e5ba22b123a8792914e6e8d87720612b5)
(b 94
(k 0x24e49b14b5305393f493a8e55c44b142c24d221ccad2dcb524cab27c4fc9d8a59c7424ec5839fa82a02858b110228e8b254e641926126794fb163b2f)
(k 0x43e6e8893e39926c514742c8b3fca14050f8e9fa94879d550b2c622bf))))
(b 165
(b 125
(k 0x11d8fa8a7aafcb527ceb16e59893b9c26e533adfa9ac7d2f5ab3c4742966ea0902a29eb135f99e58a12e3)
(b 113
(k 0x4198aa108eb3d3ab513971a5e909fa62a6285a22ab04ec759e589c6759562158a9b17e4192647d9e2fdc64acff75a169f)
(k 0x9c98ab5294f730433d42369627393e38cc12628fb3ce7aaacc33d070aaa4e3eeb5aa5250a22558ab3cd0971840c7deec7)))
(b 163
(b 94
(k 0xa92cca127c1e4e7498e69396675ad4b70811de7a142b763922c524e5593e4284e93e55c7cf3499d623d1d2aca13ac9d18d8abd)
(k 0x41926558a6bd0a5489112ad7a59afca904de7a5ba055652bdcb51dc24cff3456a82a0e8594aeb11f5297a498939ce932dc733ad1122a7f9ce8e8e688a756a798344a75944556cf))
(b 159
(b 113
(k 0x47cbf58a04f31cc8b20ceb2a40ba931cd629b13675ad428ecf498e64182ef1149a3d131cdc6839d69f2728e847aab0f09387c7c8ec4dc6688102875fc4deeab)
(k 0x127490a538d02559825a9d6d131424f075a9c67b9e64249b444e344d2b102f734556c7))
(b 113
(k 0x8daaceb4d4cf4bc126ab71c2d211fe09379d1d094da728785fbcdc60734fbfd9f1108f49a129ca2675a1f07)
(k 0x935fc44b13accf23a1570f444a12d449c1d8a8a95a759829d13a8e9269093e529628595660b44a9))))))
(b 155
(b 169
(b 130
(b 117
(k 0x40d274146f24ca125e8796e50a0abf03cab52e4d92650a0a56c9d41493284eeb52228793782a628ea4eab25ea382eab6065b9263b9a25095d1dd4923e1e21ea11e60a9f)
(k 0x4f9425595a7ab440eeb52ada29927491204c11378590255932b7384cd))
(b 124
(b 105
(k 0x172ad26c9a96a4783cab5354f91d4551b4ed2d4cd3709122408f63f90e478509cd354f9a34706d1e49d1ce8680a2227e6a93)
(k 0xad559424f92ad10eab7244e133424d3645a223996e13a9b5582d957091e49b22d5a09d49d0c22273799c263926ab3368ec5))
(b 94
(b 196
(b 195
k0
(b 117
(k 0x795fd63272129393a79a6f55109af9e65749fabb4554ca2aba9593c0ca99268c99a7eaba39a7e2069bd74f354d7f93c747f92a3ba4e1cc9519c4f49d565b91624eb12ad3f47)
(k 0x24ea3a4d3d4252d15d4d65a4cc0ccd0b993a9249a8e79c74206b193a12a3a16b7)))
(k 0x31c1534fc9d3763ac49119a93adc830b18e9b2398a1cb51156e4e2ca39a049524c7728693a7e8ec5))
(k 0x39ab53e408a65b8ee9bb1429281a39533854956a6a14733b14b1888eebf))))
(b 181
(b 117
(b 130
(k 0x56c4419ab72b4f211eab4a8ad70a0456c547fa441ae06809c2a1)
(b 148
(k 0x3ca052725c9f2e4b7244277094892aa2a5a88a2aab0ab70a5a9396e8099aa10634d93d51ca15582ea3d7e938ab4986b33c9519aa123ce615b094053eb1)
(k 0x399262bb555fc445b48f49cf33055f8893751d27149a2abe8cada79a8e55c46764aa6c465573ce22418ab334f3a38a4aaccd84a6ecf)))
(k 0x429fabf33c5084bc5d50a0495212e13d5495f99e2649f33d6a56b4425f015fadccd19e13e80adccd2fc9322c2dd014f92e4984723c975fb45c6b1))
(b 148
(b 165
(k 0x97a12a142d1509f95a4e24cc54650b9786cc252740e52b1)
(k 0x2c66a7ea1e81cb45f96e2049f10327d5635c44b913cb7629664c90e13b5592650a5287b14d123cd91265096e689723466a6ca048b589c315))
(b 175
(k 0x2c4bf2d50b147559164eabe5b8b3c0cd94ad55979e628eab43d9e1232b40c40d3e45ab456a85aec5)
(k 0x12f80c651b059b5cad31da20d6d733d3b5b8cf35c979029da8aacc1433c8156956102ad6bb1d8b15)))))
(b 147
(b 169
(b 113
(k 0x20672ab24c3295a88a7d4714211f114d46511d3e5cbac20ca14f9ce24e329ba1ecf09fa399a5a98a464a927d420812a6ab2f1570939c4f95262c65269b)
(b 101
(k 0x24e5899a6082ec25274e4ff39e7631d09a3a6c49e269c99a6c862995634e4d98cbac2269f629826696a2c49f2d632d7)
(k 0x11d5c9429d03ca7d4287a7a6cb1c1963aa38728786515693a6c509ced76384ec74a150632c5)))
(b 125
(b 148
(k 0xbf03cd1950c257e0e6a127cb13d50f5c99f1d057d7a9f9d9627a952609e667c553511e5c94a549e6fd)
(k 0x89a7c4fa1e7aa16bf20a89ad42fe2a629ce549821571f4542d63e4f95679cd59e46cbf39daefd0859dc3598a49840b3c775c91e4592e41cd6327a9fa1028f973352f48b25cc72a4c12c48f35e2aeb))
(b 113
(b 154
(k 0x5acad47284d9096c9c8e256fd3fd0b4799e508beced4d366329f)
(b 148
(k 0x21c9325a50916bf33c9911208349c2676a39ea87895a76f542d0947854c6d3146542ab24e49a2224d114b6129b94287a6285a2617daac26329f)
(k 0x204d22c9531f54d5f13ecf4b484a6aafa4e979e711)))
(k 0x4fac4595c688858cd4810cf23cd23ba453a42cf4286ea5496208984b8d2f414cf48cc41354ea6e763cd9e2d4a126ca527cab534a911e54ac5af19))))
(b 125
(b 154
(k 0x4655ac52022b31940d0944d0b2a4b15291eb941c9715383822527a6a77158c81de334d89a8e1fa80c563e85a12b5)
(b 148
(k 0x8e95a59a7c4994a80ae4c701273b8ca1d668991352afc89a3a7ba7696a3687a5693a3e17e811f471235272a632b1)
(b 160
(k 0x1dd1925c17f1f409ae449064391ea52f41194794cd75fac4a92b44f52d89a76a39479585ecb419606b131e6e4dc894542f67b472b63eab)
(k 0x8ea9447e4f153ccbd13b2ad032c64e292c7849cf072369381dd4ab52649f314bd2b4ab0ab59ac5198e863accad2ac56ac60ed7))))
(b 113
(b 181
(b 130
(k 0x1112b49b0c1a393244ad4225117faac85912478aa103032d5828c95a16b3d40d2ab1)
(b 148
(k 0x12b61135390815593f1f4b45a63e4aa068ca5a9ca250123e55a4e5f849d9d278cc4433536478aa4aa4e266bf11f11a4e32b1)
(k 0x3fc931118f9ff472333740c40d5579a328f9cf2728e1375539d1f3fd0327e4e8c90647d26cf20211ead20d015f99a26e892b4bf44556f7)))
(b 169
(k 0x22b0940ce714c832b455a06f71116ca065c96a89bac28e9379863a14954e61275881254cd3160689a6c7b9ce88a4e5a9e68789eaacb531606d7)
(b 165
(k 0x4d65681bacd754c9ca566099f110ab89a22459522ae3ef7)
(k 0x13b28eafa6a24e8caacb99d9366798227b0358b8c4ad1e7199e799af1116a678ae09b239829aceccf409b2214ad28eb14448fb651e6bbac5885895abf409165488da568f926b10899dd1cc744556f7))))
(b 117
(b 167
(k 0x1554d4e314d8c9c66ba6a15a5542cb9304a5039a6d6a4f95a8575c544d63e0ab1942cc1116cd58c74950814d9725595a5899a304b14aa2b07)
(k 0x79c1cb109b7993e49b8cf720eeb055d1e229a9fa23dd60ab4fc260f49152889ee2e92a58810b4d4d4974ee2b2b3ddd66bc64214fd1acd70536269dcae32eb08b5fbde2a0aba4c24eb3dcd7839c6c7))
(b 105
(b 169
(k 0x1490d79e9367bacc39d134da1e7bb1c5692a4789f67a3a12b27204c73346d4d866cf51d1b5af03)
(k 0x4ac4ad82eb4d5291831d33c6088cd352947c977584097f2b44c9371c0c102bf598a9a04d747e069f98ef7))
(k 0x1118fae4cf454c72d53509bd363288a6aeb1493cceb5a8ab5c84daad8e7398307)))))))),
(b 113
(b 102
(b 159
(k 0x13b6ba2f1b43c5708cbdd119bb64ff4ac4dd77504fb35dee839c61e2a735cbb9d8f73c56540e2f131b63489e749b26887d1a5628f)
(b 145
(k 0xd943d0145c6cbdc8746d2511b5dc0d1149ce912f939c66ba0687a8e7ba76ff36c49c835d9ee538e66d926719038b9af13)
(b 180
(k 0x49c889c66ba46e951d17)
(k 0x41d5e26a3bc4405c2799fa819ee6c95b4507bc4ca7299269d8c68b8444f129a9d170d91b5e2bb2dcdb264ea6b83ddb24794e43bc55a20295bdc23a9d233840c32378875444e97bb650737))))
(b 108
(b 124
(k 0x24c1a5e695a1e8185562e93a6da27487d1ad23498841773791a1e95a5eab8e68bc04eb)
(b 154
(k 0x1232465da7689932dd24ef5)
(k 0x5bc1a8edd0bc6748c10e688862ee707574834c5c73364936e9f607d198f279d1dea1e69348d1749d013edcea713a89a0228ef520e80b74db4de4e3d5f61a2f51a50346e2ebb)))
(b 114
(k 0x7191cd73fc9139c671c4239c6348ea8f2dc8e9ba418f140c9321edb7191e0878991f193ccd71e4b77b9c2ad)
(b 105
(b 100
(k 0x246d92ecf351e6e7aa2e530f77a9b2fb2f6939e67da029303a9a5ea6e9b27888e8095a730694047d3fc7524dba03f9dc75ea1ce693d507749f6d7)
(b 90
k0
(b 112
(k 0x276f34646738ce73fd1b40d01374e9043cdde2748e91a5ba9d1d6239fe1fedd245b23d8de7da3c3d4f746ce91a4dd404ce374209327aba4ad7f8693a50ed7)
(k 0x4716cd109d91cce3f51d2b0cce31fe23a568b86e9a5c6739bc16c8e749a287))))
(k 0x3d48892a1d2348851343a9c79265012dceb11a408ca8092a041c4ceaf11e243b74ad1a51b4e87bcdcfb20c10ef19b8e6939f6811e240a326e8ea3999a938dd80a4d4ed9)))))
(b 109
(b 153
(b 155
(k 0x4b94e5ac8c28ebb29e0e2ad479dc6c132bf91a76e70a3c8c6320ce32ed56cf)
(k 0x244b533c67a6e41a02ab25e0f755cacb589a3648cb573b4428d1b528ea6796a73962132bb2c4754e818d06ab0eacf3ad8e14eb138c9914e679068d8ae8e91b71aaceb48c944ee3673a527599f03))
(b 155
(b 124
(k 0x176ad40557036c5cea46a224d4712b58e4ac135023ac5db6ab334eb)
(k 0xcd2fcdb2d4b13ec3ad0f9d9f605262ad13aad4a725e473709ca47178a8632d4bf334992ad4783a231b0bf95896aaeb58ba8e6ba764c8689d50f40562e7))
(b 157
(b 152
(k 0x11940ecb173dd3b3452323214e95c5d3781922919174ac974eda2b1)
(k 0x9dc0cc703f53ac4772d4bb3445567616ad1244834f626162419b4552743c9d4c134607451564b855c4d4e3b81dceb235aa073704ede6ab8b8f32d53748d8e35a227599acf))
(k 0x33cc72d4a9244bf46419ed192a94ad264b1))))
(b 105
(b 112
(b 125
(b 159
(k 0x2369daf64791c35e968ba4e22e4741e367996a5d1eefb)
(k 0x10f1336478a46479ae819f675a024c9ee20ed94ed228ecdce91d2929e680a0729226479da799f69393a6bab47b9ae9d891bc62e939f6e7292839da8b9c31b))
(b 167
(k 0x4f50f7381862e5d9ba5ef14a51b5ec26a6d80932348aa1ae4749c811545d3cb74fb)
(b 153
(k 0x1e5313ac44d1b39e7a92a026e9e29d09dc6e4e73a46ed)
(b 132
(k 0x489e68cbc4293275493a75a02dd49428b2378a368ea02ed)
(k 0x1196ea2e9ba367aaa48ba3691bb4fb0ff3c54954a4a808911a53a14331a4f07405db0f1025491e799ae80887374a94f5014e9ea0b4d25ba9d3d4db8ca4af7)))))
(b 115
(b 167
(k 0x959844c90f9abd4f335c754dd0123a3fd173ae02ae93278b75153b4fb)
(k 0x9abfc4aea2f1334f3080b653628e6c94c933ed4e6b92ea90d978b1c3754e739ee499b24b98e8d8db191226d9268b9e295a1e3d4e7479d671a02ed))
(b 119
(k 0x1e64dbc41b3073c4914d9ee0f1559d4ed35d4f37264e31a32906ba6cf774c6c3dc3b1cc1354e71aade26bab41228aaadee4ecf141d3635ce949d193cd4ef5)
(b 114
(k 0x21c9546cff25c40d5a23a2a929d26d8f2489da80b8cd11e24a9ba568f268b5c3dcdeb1a961bdfe7da464c895c0c2f0f58bb5ced44473c8d2e13a6f2ac471e4913b5c68f)
(k 0x3447a88b9d57b09dbd62e7346c404ea9395a8c93b233cda29b1f49520281952a7)))))
(b 108
(b 125
(b 124
(k 0x10146952569332339ca546cf313b7a8baaba929698e6dc9c2a49948c9d39ce21cc1f16ce74d8ab36d2339d5a102a92b4994fd294049d5dc5ceb)
(b 112
(k 0xe749cdd1ea4da34a3404f305d195ea409ce8ea02a9276918e73d4f32ae2e6e9d63d493b74eb3ed2339cca990f58ba32799f6117939d4612355675ab489a36738eb41d236e95a9d)
(k 0x376262651915c732a444dba9d3b828c8d5a80bac0b791e5edd89a36738e6a3840b74992b4e7274738b89bc9cf30e68bab51b0bc679d8385d6dd13a754049939e469b)))
(b 101
(k 0x839ea63a9cdb3743d5027993a73a023651d264693d4eb6eaec1ddba9b873a56f13762e808f1494e7499d6cf)
(b 133
(k 0x7743c7956a2e4a98275bb433c5780889bd4cf39830a9c952b4bb558ad33ceb26d02c7)
(k 0x67bad3b48ced13b8b9d6918f339d1348c9d3acfb5d90324ceb67bc43c419582276bf49d7639a64ad12740582798181a4a6bb26ceb33d25087afd7691a568ba653add))))
(b 114
(b 125
(b 99
(k 0x30415e569d8ce9a89dba646831172b92e6ba3c3d4dd7ba4677)
(k 0x3a697233cd1744c3a60f1b1c4fb03bd6dee5da8c0918fd1b33b1c266528d95d064ac9952d3b204914790e13b4e932673d4811d4dd08e489331b25576ab))
(b 133
(k 0x232f509120ce9639da47aacdd11e639ea6ea32a508cbdd8e7fa622467724c8143ddaad)
(b 145
(k 0x2ec56a5a78a44d71355689955aa2132f73a53a6bc950113234a5687927190409e55a4a93a1198daecb2adaf74ac7345c8f4053303)
(k 0xe376ab4a321c1ef1956a8a809aec70f77391e419c69d043aece34e8f73b5563b856cec7738de6910f128d761e6f75291d48cf715c8f5587192a52b1c8d8e746cf71949138d3abb28d32e9))))
(b 112
(b 102
(b 125
(b 124
(k 0xcf2318c29a46468c68dcdc18e372705d438c611aad76a5280a0717)
(b 132
(k 0x488eb2f48c2187ba44ad234f529cdd4711383848cddee0c246cdce991a0d27)
(k 0x8bc8c2462692bdd2922e4787ac5cc6949e689cece91ee948c68b9da8981c5eaad25481245133a48f1b0ad2e91794a027d85345e2687)))
(b 101
(k 0x4ecff1fedd44d0120cf546c13743b3de27a9ba7fbdc185062c9ea2e922d9)
(k 0xc5ee928d263a04ad3b43a5068e89bbcc9b9e6d923c6c93a98aae74a2f13789f611387b1d31495b69140c11b41ba4dd18c9145dc613a8335ced17c6d33840de2c71b4910be9d679f699)))
(k 0x2b513409f63ede647bc469087bc491408d2dd40446946246f11d46349ceb3ec872b51b4a53ad1083344dd46a023d9ea0dd8cbdcf341d233acff49cfb40502a9))
(b 115
(k 0x43a04931747538501334a30a74092680887c1c814c5493f52d2451d4059aa936cd11d69a946488f5245b681a0224f4908abdda2a3a5a3493a409b71939c7940428cc22c8d23c90280c0dbaa5)
(b 102
(b 133
(k 0x11c4dde2a3a223d55a80bdd4548c1d27aa462656ad68094aa704d44deae34a48ba1e3b46391a52529c68089bc9547465177b8a3c8d1720e56cf)
(b 125
(k 0x12b455ea5345c4ee2a7692ad708bcede291a5222ef5569269392acf091bc51b11e2e7ea0e6c8ae95a52104f11c5013f51b41c3666ee97b94714d1725691bc59e83)
(k 0x889c74d3f52f41d3548c9d9ee6c94e71a564ec0eb5d9bbdd3545ce389bc4ad1ee4a99e83a02057959d28325c8ba4695b3de299038b3cd9245e2a9)))
(k 0x35cd93c4db20499)))))))))⟩⟩,
⟨⟨(b 113
(b 148
(b 165
(k 0xf555c4acf18c90a81cb44cdfe81c441b4652145d8ca4adb)
(b 159
(k 0x43d3349a4a8f4ac3457e2166a8f956ff46d370c688a4a166b118dfe7ec9d1740c4ad7e9392751e3e9ba2e5dd6751d6345c939da7f19)
(k 0x12d464994e4546720b4a3e92b6c46129392ae923218b572ac992c458c6612f12330304251e9696ee9a8a6a8ca4efd)))
(b 124
(b 165
(k 0x1e291a0a88912222b1414ab19040c7cdafd0368f29b1aca73ed6240906b3)
(k 0x40c84f52249d2551906b849f6992067491f4e447a55ea4e9e22149d7e84d9eaff43c6b424fb41cf13f4216224eb6d058cb147492aa1a6a7da9278a064093a15784a1ef104a96d1ef541d053fe32b1))
(b 100
(b 165
(k 0x25a999b717444ff05d888f2046fb24d274ddb723)
(b 159
(k 0x8f47cff36c446567f8d71921eab87faac8fa385b1ce4e9bcec8c90a6ca36999ce41a3f17)
(k 0x12afb3744e6128aa42f13fd113f4db0e64d4478e7192acb378a0e7f9b6b11f684a767f9fa41cfd3fcb1276358f25892b09af891bfd1f4ec51d570943ea249855c24ff3ee4ee9)))
(b 94
(b 196
(k 0x735a88f464ab62a4243926f10ab62bf52741cff058aad45848e6499fe41e4ee920e7f8e640a7239cab47dfa1577fc45178c92af5)
(k 0x73c9d01414231cc9321c48c8e101819fa4390c838b8e649cac3f5ce7aa0684c6c23dba4183161231b742ae62e920cfd919eaff))
(b 88
(b 196
(k 0x1ff194450f62a5a84932dd20442519629024c90ef124c0cadb62a5a43bf4628969aa4ef507ea4cb141e46439fee9)
(k 0x3ec4063e50cf53ed014b4fd8b814622e926501204465f683a02b191b647ea229783cc4434b6c6b2c60243a067a9033ecfd0f23592a58bd62f2b1066d97e74880c65212553944646a3a067e9eaff))
(k 0x314a2439321eb1f80cac265ca7ac6c315fa819e28ccec255ea4c8ba2a8ca5ba02d9082c64994b5fe789fa1571b2049d156ff1fa4ab65d22860323))))))
(b 117
(b 130
(b 167
(k 0x8fa0b6b15699ae6266f58fa02e33f4ed39c5a50a529eb1b2327892a768f25290b2b05d8c92ac094a788ad1e43ca14ab3c6d296a2a10b69464b14d5ea4ccab39ddb3b)
(b 155
(k 0x7956c1c28c9d4947987a0250b8c772d4fb092b86027ea232b055c5d4949cb728ce91de0e78a2a5aa233b)
(b 185
(k 0xfb38c97244fd1c27a9fb1b04cc05053c452bf5c274a232b2526e9e270a32839eb3b)
(k 0x1c3053ecf548d074048f1dca4a0e7acec1fb4978a0a7aa0e0d6b523ce341d3b4ea031f20e808ee689f62c5e27e9eb19))))
(b 148
(b 165
(k 0x3449b942589d25bbb442c0cfd2a4275da529a2549fa13ab12a4db2845d265c325)
(b 167
(k 0x1eaad9da4aed2147acd4fd28545)
(b 163
(k 0x344ed2ace11e4768f2708d69d11b9a852b84ab93a8b25)
(k 0x70a3f3504d5232547d5187956f54c5494556d04ec9485a884ecc5d23c9a25ba4e05558aac9e9c3271e5db091694e89ca529d1e5d29389ac95ea102ab494a113a3c9472765ddaff))))
(b 124
(b 95
(k 0xe6819568292641a02dd082f14e410602289563cbf4a50ad99a1e55ad280bb41daad49a8e8b9060ef1915f1ad27253b4832adf6e1)
(b 167
(k 0x8cac53521499021a148b448e6ab294b7)
(k 0x465e2a9384ed43c2ada25b9528c9543f51978a0208647957434650176cdc102ad76922549a235a2c056a060f4376952809e420552489d2449324a9b67695a528fd2b5514d4b7404f325)))
(b 94
(b 196
(k 0x41c790e61fab7254b1156e11564a49a44174e11e4ee55aa4559e282a32479ea3c9fe83b4442855c1d57456867aa227f88522d258c8bf91d4739cff3653393bb40ab2adb4814cd4576a3303)
(k 0x47cd946ced0b1939066dbfc7f87fba4e148a020c6ff38552414f1405a241d195b4ab3fc7f9fb271073cc05db23040cf32b344a936486318e633a663b5093d5038da0b17))
(b 88
(b 196
(k 0x46446491214ab2a5e276c24e723e8b9da84a8e939d3073d44888e928ee519453c823c3c514e9b254bf44bd1949cab6e9fa49d2f465da7abfc26ad93c62e4c95703)
(b 164
(k 0x1498c956dd3f45264e80bb428cab4cd0f49c736e94974911769fb2f)
(k 0x8cc3c950ad91bb4dd404e93d4fd40c515fa8aa220e12ba748b1e60213791c065e7aa06202b115cdd1f4d9424fd1f6808fa5893ae112a589035192d70bc62f2b)))
(b 82
(b 184
(k 0x3f470a6e7694255222549a28b0d1789da80c94405da79125789fe20ee128dfa6c916444ed3c42ad46fd1257eb86769d)
(k 0x40c1e3252b9ea819427e86e16ead2ac9d23cad0521292a071b12578b6415709769e2a884493a978ca6a6c8b72ae073b))
k0))))))
(b 114
(b 130
(b 153
(k 0x4ad3b39c3f56e4c9424a94b2513b839f695b9425646ed)
(b 149
(k 0x70c5c77515f690a232b0819f75396c6c0f2a581a2278a1f3b)
(k 0x25a451a5da5bc042660e7da0a819fa52840656a54140ce971e60282a4aa14ecf57096e4ab44205a24891e45cb73848f958b326676f112b73a328383cc3dea8088fbd5214152b40606dd)))
(b 148
(b 165
(k 0x2944bd4ad11a496a6476adc1031952932db1373857f4e56d76a125988b4dc871ae321e64a55a06a1)
(k 0x5bc0ce94249d0a4acd09495d2789a27ad4440d326e94a7e89dbfc793b52d444db749c27acd41030f7aa06529427084cbd4e16e96f19))
(b 88
(k 0xfb07eaad2138411cf2888ee8f9c30191a064387db95013d4349ea80bc62f2b0ab376a2809b68c840e02dd43cd14865e7abfc265e2729fa81903528295a2fd41dc2345ea1fe9d4bd0f425d33b)
(k 0x5096b224f12dd531015096e5293a4795a0a1f6e541cdd40cf58d868a0519384a51ba40a74295cab79d874cdd2522c495d29d145749ba509e64683))))
(b 110
(b 148
(b 165
(k 0x4ce4aa324d034acff13658c244cdc25888e5b94717)
(k 0x212ab294e13d43d68e7e9268b9e2166e9384d13f6135140c24af187a227689dd1dfe3d606145769d2b129612243038bcd410258c3de27fa0621e812c4db7a9fb19))
(b 100
(b 74
(k 0x7d9e557174812ac951c2959b65096f171d2508f2839c21c29d494ab6d9e25bd1c0f2dd3854a839e21fe1f39cf12cc951e2ab4096f3b)
(k 0x5bb650110221ce136e8e819caa984396e2e1d29d23c92a2f012dc46fb))
(b 94
(k 0x9348509242aba0a849cc3a5fe631097fa566ca6f010739590e2de3680873404b76c91f170289cc8718cb7529da839e214584a42f141cf558883c64fd42439dfa84c9dc33b)
(k 0x1f62b8809e46f1945d3d4698ba072b1cc671012ad62ff043de27ac5d62102f1709ff3b24c77))))
(b 109
(b 124
(k 0x72b6d15076a04555ac043edcae92cc0f5192ce024e9d2a52643fa5213a512ac1e55a2298c1e4aa3693b017694ab1)
(k 0x4954676c052136c404093174d9b4db2b47d76aa22ea426bac4e50418eedb43dfa2471920c9b809ae849f682a06a5))
(b 108
(b 124
(b 74
(k 0x1c280d5c588df092749949d1723274a067a9c34704cc64e53a4a12c6567fa024954738646fb)
(k 0x51c1e49b405022064e3f9168b8ae4304e9dda2589123c8461013bcacff51d1b3a4d6fb01ddfaa908fbf5427925485408592046b2c4951a53a93))
(k 0x24e809261e4144faa54ec6b1b4852b4b309e35a0a8c9c299101939feb139a6c1ad05408f21f6ed4c962286021f6a11dc8fc151b4edc2d7))
(b 105
(k 0x6b08f1f55635bed172049d1f65590e348de2d9023593a212791bc91bed174790c3a47d3ed17558f235874c945b4798c7f8ed929e27aa3251cfb465278193a73)
(k 0x133251e48124a7a956789ba39a064cb4480a746b)))))))),
(b 130
(b 114
(b 176
(k 0x15327d1d60c3323c2a6950151e2f8ceab12b788c1a72a14ad5f889ea83862acd0d394c12a466e229ba5e92aa6a58ea16474f542da283)
(b 174
(b 102
(k 0x7d599a2429429f125439ca3ca54a5)
(k 0x4ed3e36a5e3f89da1d53276a99fcb76f0e5838ee5094a1c45f5492a1ca714fd6c2b60e4c51d2561a24ca91dc52a54a123dca1527d255292b48f2948d4464b47))
(b 188
(b 173
(k 0x3374f4745bce5418b69b957532662671d729fb5f1ca4592a1f4ad42cf2174a12b49347834a3c9311e8316c245257e9064a9dd4b47)
(k 0x83829298898a3e95a8ec94222835992a3e95a768a2c74a52c5cb0b))
(k 0x25456a6a7a96262c740ada94a91f4c12c6aaf38885255b1d2cca92160e688ad3b5252a5314dc4fb44f385cbc4c63a2855b4bd3334456c764a7696b4de1b05))))
(b 117
(b 173
(b 181
(k 0xee5896a9112255962950c1488e2768ee3ca941dd4a49a62489364aacca10b4c9535348c24587acd48141d455250b36966ad)
(k 0x445626d204a11164a8da9994279a6f474c5711dd1307d78836cddd6929167ea620ab89d4e232b0813e92a94ae256a630f))
(b 185
(k 0x1e48b88a0ead10f9894a9121e719d67ea0e0ef418e8554fa931a448c753343e22b3126889fa83895878691dd0722ca52863a9d)
(k 0x23af579ac42c4f5489c6789fa8d84ea2c6d2162287cc50b41c51622969fa0b1445e6aaa7c778e8aa9b5374f60eb30245eb1d878f35162224f4728297c3d0b13a5990f56a671d83942ed)))
(b 115
(b 108
(k 0x21a3c92a98a265b28c9d2cc970b325ced56cda9321ad112987a0a9ba56a38a9c3c954153744e1a77)
(k 0x811a49327444e3a8a9a29a8694d45d63a9aaaa87a461aa304cd1b51d2711cb659c7536878e526cb32a49749ac41fb2b25e1a11654b949d3b42055a0ee9722d4a51c363ac9))
(b 120
(k 0x284912549d04ac35428588f2549d2150b8e9eab1075c354242a0e04fc1e5e89b94ed0e536a0a069afb954b5b525959e6a4a6e89c363aad)
(b 108
(k 0x2cd052dc749d1dd374bced13786a9258ab64e82dacc9592a630f2a67aa0a98a568aa5e3d63a758a6a6a7d1231d3d61a8d8a54947d7ea16d1)
(k 0x42d0d8e936951dc9c9da87a169eab698a924e92d4551b11bcba8f1d79933088d4e1e93ae682a666f1118ea951b42e4a9f))))))
(b 154
(b 95
(b 169
(k 0x2bc24a9720d5a9eb24933041dd5e2a31d554af92a12c51664190abd)
(k 0x8eb24c52f4fd49427d9e56a4e59a5260a26ff15e9596a689826798a949fa18b43324b59285a993134ac5658a9ac95318ec141bd6a589665e98a90856b24c58ea4b09))
(b 88
(b 113
(k 0x14b1f056a4cb64690a50a6c830436a283529527a95ac919e7a89391a56c34fd3d54a21a40a4d0b62abc47e1a137a1c2d0705b54cff49c34f5a39471534182b96c8328447a3c353595a269f)
(b 117
(k 0x24a839fe7eacc0af36b04b3256a25894214b93a4b1d0da9acaca156c3509)
(k 0x24b5109a3e90a469ea0f23b952368a89b4a950c342871f49e1ae52155ac924caf15e729a215ac92c4d124c51e4eaf86966c1)))
(b 81
(b 113
(k 0x41ab6569f3440ad8fa4f472d59e067474d8afa3506930ad1d85e11a932f85f16d274d88d32506af)
(k 0x24cff8fb3c255061430d345625490b5245463a9aac250c34855696ac90ad26a9ab08ea58b1456a6224c46a4ea3aa241abe1a6896ac1))
(k 0x62c3428eff92a5689ad427e8e92a4283a1689af406d62ab61a899a267849d1d075e8ad08b86a0ec12555127c2bd4a83af4cf0ad2bcbd86b14cb27))))
(b 148
(b 114
(b 158
(k 0x11d03aa8493aac44955052542cad50d370954b9154a51112b1d41a1655c24f525a8a9ea25aa14e6221eb514b63a85c4c2aca623ab6118770f)
(b 102
(k 0x26aa9a3a889514d5414be168acac2bd0ba7c4d070af1dc2486ada4498a428ea58a6a529530f)
(k 0x8797b4744d5b4bc2870d4741f4550743d2fa384de570d9989aa172b4b84d61a88cac2bcc268c4c308db09285068f)))
(b 117
(b 173
(k 0xcf1dcab14656aa65597c3b11e4f9e6409567125679a8ea1a6a55902830bd4ad3e5195616cab28e1e50a541268fa895e5894a5090250c99a6ef328c5a4c3275687d255571d)
(b 170
(k 0x23ab3204a123aa09064eabc9892a4ea0e5997a78a1692a22ab)
(b 174
(k 0xde398b635a7c9a93a939e69313a9aa4ea30c6a3849bb4bd40a4a51892a74b32453128d2aab)
(k 0x8ecc42767a3685090649a7de63bc4451d7a76a8296a3a79a269a8ad2554792c2c8e82bca340d0c49a8e57c9d117697a28f272acaf4464b07))))
(b 113
(b 102
(k 0x49a051b6541d11083a6d26879435315579cbc9da0e89a2295a5e83)
(b 96
(k 0xca47a6e20e3b4aa164d98c284b64aa1e7313a7981ce1a9543d1e9308f868aac451b42de64ea0e83)
(k 0x22d3720d1151d09102579623790652a6c7305fa9a5e5799e19e78c350941d2a3cca52748141d0693)))
(k 0x127869277993a9f2bd372950f08f95a1a2c541254a51e684848a55419393a63040bd5da2561a5693a93578435aa8f274954bd46c1))))
(b 124
(b 108
(k 0x2ee55d0c9b22d3557c2449a9aa7e4a97a979fa3c83cc1d053f43f6871f3fd114eabe122ad255569323ab39354765e8d856c752f2f4b3344a1a38ee73)
(b 107
(k 0x20c4ea6c8d2645721c950633ba3c73031bce4e51c9d3f50723d06569e223a93d5c3ce5e7fd1ce69f1118e8e6389fa2bd0628f1d43cfd4a9a2ab)
(b 113
(k 0x4a906af086c4473369160ad86ac5021477f917113f53a9306f5095e998a9bce8e8f9a287a6e11e6f1c45b2232f47c4dbf52623ef14d55751d2f3cc978aaa76ff47d25a395e9cc45069f)
(k 0x1229f2744451d4e9da86a4c4949f8e82564a9d22d2721526ad1164a9421258ea227d48888a0eed42888d1c51ce71d27c49c3d3aab11d47d26928c6939e60ad49c74833f61aaf))))
(b 190
(b 88
(b 114
(b 96
(k 0xab598d30f294bd088c2e563b4bda3a1e852628f90a769caa121652b4436a660f8e6278ce418e2469e693)
(k 0x31556851229ba947690aad1257ea6a42d0f7891a1db1d1a4855855a95111599ca79a6a1cb072f50f568fd509a26d))
(b 117
(k 0x28d1d3b4fd3fc2b63a12556a8e1e5e84ec95553fd374f4bd49c1c10aab49d0f45a3a399265994710c8ea8cbd16ca10bd42a56830bd37a3e419ce99a4d3f11)
(k 0x2b4a32ac5b20ca90459da72a8cd249952c1284d12cc4d8a6568c90ffa3a7ce6739153c40a57fa5a9fa3a731141d0615aab09d2b60e859e28f8b3a3f7562d2b57d3388a7d26bd)))
(b 90
(k 0x2b58af32049d2d4ab08dbcd277e862a74ab83827cda1bbcd774e52b2ae22bd)
(k 0x9396673062c44e69b83cd5ac92cc5693a98902c58e9a48893a5295259836bf50704f9cc9d2ae8f115ea143b58a369525996a05ad14db11494a93c57aa1)))
(b 113
(k 0x212559e69349cff42ca1024d5327a9a8e4ac4e9e747425071108593a6e419e69c827507555089ec9c8347c9d2ad26fd)
(k 0x5293b1d2d44e52b7695255d2772ab40c65b4793a799060a59398cb33cc833b83cd66d5204a949b0484a164960e768a3a7527494ab3ce220fab1095559eaed0934facc848eea49166a96652a763ac5)))))))⟩,
⟨(b 130
(b 96
(b 117
(k 0x2172b3950f34485885989ca8e90542da31322a58a0e99a7642875c54b195a3b1913a4292a16f1958a22aaa0f03)
(k 0x89acd3b385191031f562b723c83254a939cab20e2327d43c8926d4702eb44fa448f30358b1ce508aaccd243dca6390a49a0e81885accb7255a20d182adc95214e5275154087ac4d5124d22bf))
(b 108
(k 0x24272a046d1571345412abd899a260a323bbd4a9036a3b033465e879ca0b14bc0cbd264ab26c5ea54819dca99590316c930b6952a41370341d0a549dcd10bea9aae26c5)
(b 102
(b 117
(k 0x11125682a1e8892b0341d150fa7088f216224496e4ac64224de33893224472169a4ad03415313e90f839114dd317b8a4a04e125485444386d2a9abe4a895d3d338893d1f13)
(k 0x1214ace54546397a4591e59c4c819a25996e8321e524bf31ce1415118996e91464103035899a2924f40c87465334ed115e98ef5))
(b 114
(k 0x40a5c20c954991e489ce4b83bc4c0ef2d89a769327696a3c9740acc2f4b62751e59881a3d2e4890b21c8f25c276474790e499cf0324502256971d481a32e7454673d49144d16b1)
(k 0x83a0cb32a4bd3d408f49cadce2323a9ea61444b781ac48ca068e90212b30c0cc724562728a4a16931751918d52c5)))))
(b 154
(b 108
(b 182
(b 90
(k 0x40cf5194aaa061628aded3a5e89dae4f53045ee16cf40c6456e729ea5ea6a8a9fa5701)
(k 0x445011ea8ca028513a5b8d64ba6a4c92a66880a6cb71ad03030679ed3a54972d12c60fa6a89ab69d840c0c99404d11da562dd352742e63266ced0126a3da2aaaa06a3972cf36ef677))
(b 188
(k 0x1eb1940d013453f51426f5f359724d8e60818ca22c53d446606952395b5b42440d5a4f9eb4722a10323abe9db146566ef58ca1297)
(k 0x24281cdd310eeaa88392ec527e068aa7298cbd471a228f4954d3b4ea025b93b8ca7e88c2496aae10737b165e9b8276de776892713)))
(b 96
(b 117
(k 0x44d4931c63c7c11ef55e9fa80cace517a2752f525b28fa26ae9fab885ebf4772dd112c6571913542a162c4bd55d134dd354ae3303)
(b 113
(k 0x13b57e5aa386da749b2668fa8e3aa3ccf49a16e113b8c8eb0302332d848d6768396e107094450742c8e8088ca0d0945424e327a8ea40cad1ed9)
(k 0x10127b192b58eb10a98f92b5888eb9063c2d627ea72b7)))
(b 110
(k 0x12b09da6e0689a0a85a050723254935465a24a91f256061dc9b23c3791ea995b144ae3e37a2624c8723c471be06b1)
(k 0x465531f4553340c84a8e81ac5050204ad81a3254adcb32f59a31cad51c693642557a3a983035892247c102b795c6555394216611de322174541d355bc0c8ca22a39b29aaa58a9b))))
(b 124
(b 170
(b 102
(k 0x8acdd1911958a751131c16cb35896a5c8b93150a6385531c9120519275394988143d1947c8331da3491264f96e4c98a6898f03)
(b 96
(k 0x2761688aa48540cb70b616cd611936b5119638f28f906bd0d18aa228e89dc750f526160b73b43e32b1)
(b 108
(k 0x50e3a87a336f077bbad6065bbd0d2681c7c23ea926d2d4089ca4c671fc1f1bd3a5b9494752d444e747)
(k 0x23cb111d6296281a6c2b53a5ea228ca061319aa04894049d1cc296818f8de9fa671958a7293))))
(b 182
(b 90
(b 102
(k 0x42e8a61245354449ea0420d72a398ea9)
(k 0x103772b4409529a919274bd4f91280a22c52e4aa9152a5391b435a7d3a4053b26aa186580a1777115a4a6b4740ad41eb0f42d024fa0217729a047f19c591b49d27e3288a06b1))
(k 0x7726c8711a0773dded01474b94e936b523c51ed687a027b972ab17a7e9c24d9725990b0b36890a7bcdce540d5683))
(k 0x2d52659d1504db36ae55c751172855d9e070502756b4723d7740cbbc64ab4ed270f0f740e0a80a0e8592d40e1e8a82a5ee81ac4bd4d507455574cd3b20e3337)))
(b 160
(b 114
(b 81
(b 179
(k 0x13b2b52d2e421d6655a5635aae96cdcc50bd41a2a628d6aaa025cc7c478fe4592e6295a4e966b1)
(k 0x13782a1eab2dccd096cdebe80820e6f9990a8e4b51d5d54542c58a170195c0c2bf2d545652dcdb418b629287254b342d57132aaa0a26a4a3a98a5a7aa1e8a9652cd3d4e6031f))
(k 0x10bb6aacb716262c04568d64e96e41c64174992ce8a7aa2a8c88ac64b71e55a5c9227713a4b5114852b545566697a8f847af4ab2e4c51727aa5a62ac63295))
(b 210
k0
(b 102
(b 194
(k 0x57d7a4492a932dc588c64a9b68fa3c254ce47d2140490ac4afa332d2330b5e99a47d196290b464f54b5014858e53085903495750e8299a4158a6d96e216872a44063e858859850e8122d7a83)
(k 0x31c8396c4d2f4153b40c2725f5e98e62c7c88a0697a1e445034e5214b50f8fa1747))
(k 0x4b53ad93b83dac46f274a642c9d234954b46f244c54191f372328998a58a3e2c51e80a4c73))))
(b 148
(b 170
(b 96
(k 0x96adce1544b32c412b3147abea4b141c32b479628faa687af44b5628ca16c72da257114e6be17b2d4c515a8a164e50b9a85e9636142d37456333b)
(b 110
(k 0x66902969e4c513b8589d40cd162a540fa478c5521573b4ac8f43d7a68b844ed2b3492611db268a1eb1)
(k 0x830b2cc55281b15192ccc724451d62568bd2dc9d41afc40a8a31c95a5abd23d5a5482f6232b505154d495cc51d2564ac0d8aab)))
(b 114
(b 176
(k 0x43ddc331514790e45927330abcad6324cd1478d16da0c1b72f57d0eab)
(k 0x1372b5152c4b91117aade85a02ada6e216952c5732b4cc66a3a85a424850b3d52d3154587a6688885a3cb94b501314465015ea7cb71dcaf8b16256d4655f479823590b80a065703))
(b 90
(k 0x47c9b404d90e1479223e9066daa6ab2624da0643d134f8e6c530457d7789a1e5590659cab4e4b327e3eb9)
(b 194
(k 0x1b3130b75898e5997b0345440e268789b6289b5891eb9063ac6265b9722070f4058a232bd2dd069f)
(k 0x4b95f4fd5e5690ace878629626ca6cc72de2673096caeae10aab2e63e3149b27cd12ccb789a0d19)))))
(b 94
(b 196
(b 170
(b 167
(k 0x1352d4bd2e49f05bab68a8c9197aaa6b11353b902aa97a2f53ec5)
(b 113
(k 0x9f88b15530c527ccd889029b866c44817aa32850735893e4782fd4c832d48f19d5693)
(k 0xb6acc3162a589c285a329c99a9d0c795a3a8ccdc2ad8e4093e2c5723b840a32934748e8ee4793a42aa58b49)))
(b 194
(k 0x11941c630cd3c8c70341442e3e81a328390b3651e1fb1f55a0a93)
(k 0x4644e61681c7d0557c40e3a9790321c9f2168c9724f9b2889cc8f958c6a1d5c55e3a8890385aaa7ea2a0e785d0d034d5118fa0f47)))
(k 0x2d40ef2b239164ab149f36c8f222959cb4739c3158256a0e59956830cd8198a21d1e54db20ab23b14cd304b32dd07370c19a9564781dd02c12acdb27c8f9baee40c8f254a913a549dd194458a93))
(b 114
(b 96
(k 0x10f40d1324d3351c3160685b0609ed110d5688926a3cac4af0e85a031f)
(k 0x88b14ad0eab136c9110355a328397a42a54932cc47d5a59922770915b8831ad663c9b64a98a1a2c55882dcf25ec0d1922c912cc8543d5a81))
(k 0x3457a58b154705555d7a35a8e3a9665ba0c13e6e549629d966930ea6296e102873145d27ca9254b3334b7418551b4ad314a949aacc1)))))))),
(b 124
(b 175
(b 186
(b 202
(k 0xa13d98a5596a254a11e5265cc0c24e2a5e96a748e6f507b5a85abbd16438ee9d92e0aea752cab3bd6b4fce6f3)
(b 190
(k 0x7330c9739ca727cdf1de4ba66405ce93)
(k 0x11b6fa5c9f2ac559de8fa5674a660a139ad477aad332e463a982d5cea141ce952415f4aa492f5b455339194c5a94e3d886998c64f91b4b87ac6c971cd561571b4cd275f)))
(b 146
(k 0x9fa7d234dd3b47d033d413b42917072248d2b4a9244a153c9f3bd6e13ef525d374fd4f2852f61c6cfd)
(b 202
(k 0x8b4ede65ac8cab24d1b30c24d1b4cd565aa3eef)
(b 194
(k 0x57d0348ce74cd051234f9d30114f3f63681c74918414c69729c3f6362ea7d06458748fc63799725aa32619273b)
(k 0x186974cce747c8fa661430130cab97a42ef0c399abe32a6a8fcec40646998d695873bcc9f404ab3be5e4bd234ac25e0a5393f3b47caabbd0757)))))
(b 169
(b 184
(b 186
(k 0xaaa9d616dce589594cd305314649513d7e9169da9eaaaa2a1a32e1)
(b 146
(k 0x56d5347d3d50c9fc64e91f67693eb7)
(b 162
(k 0x5dbcd5147ce116b3bac7190b94a96a539268f93f31)
(k 0x11f2accd1b73119b3b1e50101dcb79d8ed2e559764bcab4ed26272db594795250547ce12983a51b1f9273b27d314cd0541cdc731499c9c2a8aa6909d2272db3a66216af33a4cd2de7747))))
(b 202
(k 0xfb4cc9090699bbcdf2672747c66a9e1b6ab77a325ba8ab19865d9f60e140a9dbe8f91f93c6c9085b986df18632a4e36999de399e627303334b9384734664f3b)
(b 186
(k 0x4bcecab24c5347c47e7629a5f352366d9c277ab477)
(b 162
(k 0x1778ea3f054dc9ba72a2a3aa9c6c1198eddd535697733)
(b 146
(k 0xada4c8347c5b986418a4bb4834ee6a8fc6cbb)
(k 0x77a6a3ba3e27aef30d3b11f829de5e4ed2115a92a7e9a83bb9d4f4cd358cc14196764fc7eee9326a79a5e8e9ce99a3ea98a4a5f1b415531ddde0eecd18cbb30cb74d49aa86a893e8c99a833ce7737))))))
(b 163
(b 180
(k 0x9dab4246e1989760c28140e3a8f8569269aa469747c5da46839dcdc0c723b19862ac9353cc327e3afb029c8d354b90e9792321cdb5587f5ad3521df65ae3f27)
(b 168
(k 0xee9727cab48c1d33b319565c93f370b925ca14093e74956830b92ac9f91855c8c9f8eabe61bec9792f1dc26aa2906ef234f4e99882059a7753cc33a53d8e96f39c48d2e9acde7693)
(k 0xe76dc653b12b80ac6a79266f89393849c9e771f3cc2852e5d9be2e8f26da768ea4f23)))
(k 0xa39bf194d51b385211025e89a9fa4a5c942143394955191a2b1d09ca4cf3464204618ca4a7996efb8ec14e9))))
(b 112
(b 169
(b 196
(b 82
(k 0x5d31430876cdd1953a8ea1a045191b464fd415233b5390fd2e6c8ed2645d3a47b53adc28b33a397ef3)
(k 0x6b2655f254a912e22c6b29c5d254995692243986df3cc3f9320fee74b9823592a43afc1daad409326292215a2329c7f12cc5244415da8c9fa9c9ad6ea3))
(b 146
(k 0x22df661d0c3f56e3f4ab345b260851476832ad4f2344c87)
(b 176
(k 0xa39cb64872d51b18cbf244ad)
(b 206
(k 0x8351c874155b50c15e8f232d42b67b9b97e3196ee70a4beced2fc6332c57c8e2ba8d6e0ae6329ccb1fc91558fb61a331b)
(b 191
(k 0x59d3757ce747d471b2afbed0f1063f916a3956688ae3198323)
(k 0x14755986af8c71b018ebea39bc8d4347d190a779a0a5a8a72d54791845aac6328d511fa76a72b78d986056ad68e8b21d0558cd92bf1b1378db0df71d))))))
(b 163
(b 196
(k 0x1192dc46d5135ab430a942055a4890e7a94adf3cd4703fc6c8e68982338d643afca708fa3681244d6d7a8c23691cd4d12250218d050fca728f1b32ca51dcd95b8d2c6de683)
(k 0x80c7d4343c404ee61c14c11e655ac692a6a618aaafd4530ca34d65e2dcc15168e65c6c1858ac19228d91b6d9456099723))
(b 175
(b 196
(k 0x44bd4c32727495a52912106c52b49139e0ab7091569d22451b2aee94e50665a8ef3)
(k 0x9cc0d1f43d1b51d230a36295a4890544cf325c9130cb537cf5083a7a271b2c88cc4c913ccd75f11346de6db08dc551379a02c1))
(k 0x16a6fbec2b57e879ea9b9461eb130c240c6489c6df71d))))
(b 100
(b 169
(b 196
(b 82
(k 0x2f6e927d19334336f64fa669aa326fc8c7344c145a8cce8ef31269b94f4dca348d9a4f9be12c545fa889da97cdc3fd1d1917b1db7d6f1b)
(b 90
(k 0x65b361e7993f3711f4093232996ad44c59d9a939862548130c7949c654668f1b155a3947798f2e7)
(k 0x49c6b1ec1ad6e49cf68c9871b21c2365697499669d20d71b1ec7522c995b96a1dce708d9ac8e198ee43ab53548d02a33cc799ce74b0e51ace6f9cc9f)))
(b 184
(b 98
(k 0x938eb1b2ee93ae5133ecdf08b409261992e398aead03bd26628ea32e717b47477bba9e899be8d9f683)
(k 0x5cd1c9924cbd37c7932c6fa928ca8b1f20d2759437dd2bba9eaea263cce993a43110e749e7288a4227d3137c4c673277e87dce52751d6346e32db2368e9fa7da4e8ca02899cee1))
(b 202
(k 0x13943d633ec1b74f79a1e74ac6619c288cccdf49c2acc38e87d90749a7a223f4e136cfb938754d52722d1902bc456e8ca0c8f92a6d9c242aadbf1b)
(k 0x11f1378fa4e6d9c256c4c49946a2ac6e737c458a3939069a93e618a4a6aed194cb3651f6fa271b))))
(b 163
(b 196
(b 180
(k 0xe759d2716d6f47c8c99a61d1c39ebe97a4ea30aad455d494e95157f4d66e4951921c8b3368e83)
(k 0x4856f3748ce73d5453cc232a1494e9205ce9ba8b2716f28c9356a4ea38a3a3e939b849bcd2747c93b7d3728d197a9730f))
(b 184
(k 0x74a6e80c44e151519204df1278d841a05465ea3e6f8f27d080cde2251a367dac62629bc464e6fa8439d1b50b043ee365b9e66fa325951b1cee905ca0637454f64edb)
(b 190
(k 0xa127e228fac6e75153752c88870c75114dd26a39964448b27d068f94f32d462bf11384db51e4f1b)
(k 0x3d96a2b86649c45635cce147e4e7db9d4552d0f070aae3a8f9b649986b1a8a081a4a3e88d3429b6cc193c6cdf))))
(b 175
(b 159
(k 0x4ad1b57ccb464f337c8c9865e82f519a3c3d1337ce73b)
(b 158
(k 0x9397891b6d2f54e4eaf906e752c1ce9330e5eafc6c5293746d274995751d066cced13)
(k 0x12739d2f54d334ad1308dc556e6188da0cc31cdd28ca6b3b0e998a26137a6ba44c5d29ca3270a84c191c04db)))
(k 0x7a9ce5ca1e39a768dd1d1544c49820643130df8aa3a93a422dcb9a2c65f674c8d2f))))
(b 158
k0
(b 169
(k 0x829dc9536457444127054449547636ab25c276b73f9567d92a4988dc151f365be70a7c416b64f8ae26e9f1d29fb7c814b9f629eed4dd1d335194ee361dc9f4ec15ddadf404ab44db2a3)
(k 0x50b2cee6c9c30146c9737ced464c14ec4151b558e14f8f20df82aacb93e92e1571b1dc9f3649737d42608a28ae609427737c8cb649f15f4fc6d4620ab7514cd2045cc6e76fd))))))⟩⟩⟩,
⟨⟨⟨(b 176
(b 112
k0
(b 91
(b 125
(k 0x2e4c9434bd11a648b0a3ae34657ef348475a529797e262b92ccbd8ca4291bfcab08cae4bf52cd78ba467596255bec15f0d6493e7d820d92815c9ae519825995621b514a5614d531464fb2ad7ef1)
(b 181
(b 159
(k 0x604c9304315ae9c9ba7182c5931735cb538d3b311841c64d6298206d4c6eaa2a44796bc34037ad522d760b946295a5a9725f9c719)
(k 0x92a628ca1ac92ccb523227b054e95a51a1ac509f718545668ca62e35f93a60a3653992f31458c9ca9aa1a27a9d465d62fd19316463247752c6729c2970d4893ab546daefb))
(b 174
(k 0x246a72fca8a7a62a4a98956599e68c839a7d7a5c843556f14c424af1bbbcc2b57b195fb8c7a8a1304c54a49d3d4e5465e2919bad7)
(b 188
(b 159
(k 0x75cc53b1d64893a94cf4dd28a94c64e5434545e272a1a5e9ba324dd2f63317)
(k 0x13515196864e25658cab29e9ca94c5c18a77a2a4b2354d05484dd38d0910d4c55612255c349ea7485a89ca06d86d44e512386a5b61505319a8c54c541324b14b4e56b9235953550632f1))
(b 195
(k 0x5453b0c584a1aeb35d2d4c4e34bd2948ce548426a86a4b173acee5ebec56d8a579666096b070eb839ae10d2bd22c12762e9da320bf57b8cad274b529d7af5)
(b 104
(k 0xeb464f541c7aaf4b33942f5c6539ae91a0a1c691304c919cb920cbd29ceb35c465231997e6bad5e238c9d12950523313950d464305ca5e8bd8ca3e5393a86a6641c5deb63)
(k 0xc93fcbd2d4d729ce317a94a2e5a91e53a5e91c34e511e5f8ee5c94e1dd6af1)))))))
(b 113
(b 154
(k 0x2630d4847dac7192bc813d49d1ea4793a93a6a868ad48cf1485413d5f72b)
(b 82
(b 148
(k 0x2732d88afa8cbcc446aeff45d37504a7aae88a56788a8ccd418ba3e9b879a15199dbd50722e9bafea7ade409314bc36d0481ab896aaa6d54c8158d394deef01)
(k 0x202119238b36b54e2eaca6b2b0429eb2b8ba9c15195c5dea82ced0746cff))
(b 100
(k 0x691170ea149b28415398a23013ccf5ab87aa162e5b0f1428ad50646909ea88abefb)
(k 0x3b274652fc6f1d46d2346b05147685318d6ad2847316b52a1eb1a6e95a462ef412672f54d3b47d235f8e68f15e38a6e9d836a84e668a6cfb))))
(b 117
(b 95
(k 0x8eaf2b50f4741c6f587a567d96ad71ba719ae8e895bed1f759dc25ee3879d6464f5406567fa3c9595e7888283)
(b 107
(k 0x771418088e96ce69b3ac0774dc946d30a0e8310f3cd1141dc6788ee9d9d67d9fe8f10a3e820e23011dceb3ee5656826c061e09b012b4fb1dd3b2c63ad7)
(b 83
(k 0x470ec9b1c40cf0155b5c47a7618d1d4d9f61ff2f4187dcac776b856cacf53fdd719)
(k 0x62a2a0ead08b509061d6af43d11474d72c55a6d04d44a3a979d654545524811431d2023ba3a4d95f313ea4519))))
(b 114
(b 82
(k 0x82a768b95a7721cff0fa05da89c566839ea3c8da9693256850a3a36c04ff3d54ae3)
(b 130
(k 0x8d3790a369f6a104beaee337a3a475f6a52acad037b8cfb4796a35828a6f38b8cb53ecfa1f63b4751f3b95ab3)
(k 0xa52b44d1c4f30ab56a5e389a21ad428eb8c29666919f650aa69d887ab4f3404a53fe5e8f)))
(b 120
(k 0x3acaf3449d23cd73eca72ac329ae538b626cd729d4a0daa73adf6b120c20cee106770eb7a906409fe14f177da163214e97a466b9e61a0f17dcac833aca89d69d9ea79c75caad)
(k 0xa15c967170fa7a9f616b37a763b9f48d26de2979ba8eb5cab23c83)))))))
(b 117
(b 95
(b 76
(k 0x7aced2b405053ec87a76ed0fb38d9e9da561f6cf3ad2b8294b251235aa2e879ae929ce202dd49656107053d67719)
(b 88
(k 0x20e634aceb5ac574bc2c5263d8de399069db3c4ce1e92a0297a6295a3ee3)
(k 0x4148392a3e8d6e32d416273499024283cc1c814947f348929a52ad70916b8104169338ceb1ccfa3ec571fc495f6839cc8b56b3c958568da76678fe239aa83)))
(b 107
(b 158
(k 0x4dcc5232b435cce5892e41cec48cfa98a8e9d892c8d1b4ee22cf01861f793e94aa28da5689ec3d3b35c834de22e3)
(k 0xcf7d937193f5110fa41936ab38c3ad119d9f6959c68f09bd05dab6a927e882c4507605514c64ad724a4d8daa48cf4ac7d24695c946d524e7a092b48d2538e624652b2462301))
(b 83
(k 0x58a22f34042b60e7989b4c6028d9f61839da36f33ee22ed0ee3acd73d50595936888ce79848de71143d073d59e2b4ed43d113d40c37988bce7719)
(b 89
(k 0xe31dccf058bce62928ee3ca54759e67aa2247a92444f32c50123e62202cf1dc652ac4c602799569b23e4a7d)
(k 0x4b7952479a0f254455a1c47d0944d1847a8f5309e61af3588ab4951163e92a238cab136c341e60e50a628896219e812c443cfb40a4a6b8679fc8f26c8379984445e6839e55aed)))))
(b 114
(b 148
(k 0x2467ac1d1906f5990a4bd194ad4b0121e54d014cd0d4453b599321270f56899c3d5320d114ed4af3)
(k 0x4644ae02569dcab4ecf348c47cfb4be568f2764293241447cfb368bb2b3cc88ced667a886a0288cacf5414b54ed4a08f2b2d50748d053cd5ad7))
(b 120
(b 103
(k 0x8ca9408176dae2e72c1d2309d39cd7b5c1525048d2e73c650db586b9e4e5274a748c8f95becf3)
(k 0xaf2549d09dc5d36829174ac95579e69191ea53ecab29c26d0e6b93a95850a1ca75292e0daa72547d3ac9d25df6b1))
(b 110
(k 0x102809f67a9c717)
(b 108
(k 0x47daf013f4f53ec9d07d9cda21f67b528b616cfb35d5a0e6fb037c05363d9f6d716d661f66b12b39926a39e447077359bd3acf)
(b 162
(k 0xd75fd494dd1944435cee76a329d2469ea9e93a6ea3bcc1dd234e899ddd5a8da8248e2325)
(b 158
(k 0x379ae3190682d8c80a0a9da4ea1a461af23405052ed44a3a772d13b418c691a9431a82b7906083268f24bb5c4349f2e106851ec5b26d4b1b)
(k 0x1c66f23f514b523494295256b8e656c151b4440dad78fa2292a36fd0ee4cd2b26d234968296a3e38d231423892292b5e624cd254bd4954d3150c4adaf1f48ea22962301))))))))),
(b 167
(b 160
(b 196
(k 0x4b57747c24edb474dc5994a62a72167534e65a8dd7c23c875892d5994a5e9123f98ad7)
(k 0x15fa9a926bcb44952da39c71b15396a8e8daf69cab28e9df1f27292a3a8aaaf170809b287cc890d4ddead986a5a362375f4054eabcdc55ebe4ddde619f68b91755d4745a4b2b))
(b 178
(b 196
(k 0xd151db52712a688891fc8720cd127cadb6c6c990939863a4cc2c102b3456da9aa94399129c93ec5)
(k 0x8b41ca537cd130c5298653c4cc53650b051c76964e53389b8c16681b6a3a8994a21c9b29e4e62a172b2da8aa9a83a4a184a32ee3b1b))
(b 148
(k 0x4ad1f0ef8fa5651a3c24b4587d355f1aeaf895a5b57a6a731346c35e26a393e619df2915708ce677a3eb39fe879e61851f3cd068d824d1e612247f1ce8e216f12951b2252d315af3b)
(b 130
(k 0x1133751b0ef59a431d2f4c74d44763693a2707102348b144de252a5a6291212ab12cca52263b3b)
(k 0x49d1d3c483a268da3a78aec2366d6e97a528991a48142ca52cc9c962939264a8c30708fdb5d2f153858c1c95264bd29481184c5225373b)))))
(b 125
(b 112
(b 196
(k 0xf14b4f70e96f9e693a129291b41ce932d24968ca839d339075139d3290a321c8b2e8d23a8ce7997a26c8328c89409d2fd24e79893a44bd23499bc8a3234f349e930b)
(k 0x45e3b774246721c22efd425336cb7cf349c7e9e685a3e84c6c93bfc1f6f73aa9278a4aa08ca8ea0e9ca162973942c4e4ba85b64893ee2f13))
(b 160
(b 88
(k 0x4dc868718cd74ecdf08789a4a7fa56b129695a6e0868789916a3)
(k 0x31c45a1d172242458e4b5174dcb32250f133bc53df69bc7cff0969c491639467fa3e44892b1c91224ef37d0e59b5c53d3b929fe878a3c965610f0b2c4752648122e264487d9ae8728e3e5f))
(b 130
(k 0x18f0f46c0c77ed3d274ee372525217a87ced0746cfd4a50e59c7c09b8ba0ec74a4ce378be47a3e518ae77c4c9297a7ea52ff)
(b 178
(b 88
(k 0x1b2a342d1f00ae7195a66b352caa5d29447d4354676205254b4a595a164ad0b16b5994a2ccca85d462687)
(k 0x11a273394ac7204958a6928ce6f94a872262a71363a3e8d86fcac8580e4094aa9c4d0e21c44d0b439b3514b51b494a519c51a361fa872ccba4694b6d3ce7683))
(k 0x1667547c22a4763a4a5ebf42cd62488eb07)))))
(b 119
(b 160
(b 185
(k 0x1893f4811d5492cc24cea46bc49542c122572c49338aa40ce539d6beb6a5244df685a6501)
(b 176
(k 0x7590a650b444dd41d294e438aa4aea229baa283a16f1273012be075a48d38948aa2408a50713aa448d204b30b2499164c902adaaa025484ac44dd134b10935392a48932469d6db2d)
(k 0x1f6f10a790a2f2d534dd2ba9dbfd0f04554f2d45dbf2b50c8a93233833d3e5a53883c841d687153f5294e46f8ea77cb6db1f42d01)))
(b 178
(k 0x15b1353a02879a52514a409068581764b3b38c833f885bc525294994054ed9071969e2277152456d124a94d8a54b44e4ff1b205060ea992a4f15d83c6565d2644cc6d4edf)
(b 148
(k 0xf174c4d254a51b3f4ff04cc9513a6c3d01)
(b 130
(k 0x53c3c10b74bc6771f4a49dc943c507969264ca1f13404ff)
(b 112
(k 0x1bf11364ff46d0f4e4fd51c1d62707088c24fe788a4c24f344dd2132e94b4816fa1f3b)
(k 0x548749d4954c8c3070e98aa4296a162567542e2692bc424a998d8d2788119066ea12499a5292641265d42d33073f41bf6d74a1620e12a3a1e49a4af19da02a7))))))
(b 113
(b 112
(k 0x818b91a15512839ee7dbf4a4a222aa4b0b1258da2a748b6c1d174c9f62a33b44de28592745d474e53b0f7a49fadf96a0275)
(b 84
(b 203
(k 0x45cf7349d449aa4dd25a1652d45cea4091a3e9663f45d1eee92aa24206728599a1d2df1649342ceaf1)
(b 185
(k 0x44b34ba253f4ad1f4810df7b9b28b9547ba2e9d926b3)
(k 0x2165d2b47f9fa668f13ade411744cb4ea8f8f14b5173fdfa6d0693a8c238936498aec551147512b3226469023a8fa809523a4934e453acc349d63f61)))
(b 175
(k 0xf738954931442cd12549ae479a424b2d3c5fa8d13b499ee3dd6196a4a83a2e44d4947d2578a02752bea391d0f156a3a15512a70e2349129b2a67614ef126c692a5018b8552b50b2a4b3235ee5d)
(k 0x1618eb8c4550b4e5e2549122cd0b8ecec3a5499da8ea9a366cc1c20d4e3f93e6cc5c0ac67539ae3d8fef7))))
(b 107
(b 185
(b 160
(k 0x2a71d4452d42c4a94695a2243d3c338de408e6438ad8b9f688c4c0868719d26399473b)
(k 0x45c47dc624f0b9d9f658c7438e2694a22112a723c879da0e3ea4c1749b8b839a1d4e4992a518ab947134edc6d9))
(b 203
(k 0x7ba1d172c4e335c3dd632d3740dfb6c5ce38a926555d26b9ee44d173f65a89102499d27b841edab11d51145cd72463e162931a52d2049d90271ba626f111249a2e1d93622a83bdd1747906a9)
(k 0xf1088a6c319da5a44946588ce6b83bd1f1f7b94f373fc7baca8e9e28b8f1475178fa0e1631d455073c42badd8e97444ba6763dd3b45cad26e5a3dc8920c9b23c5744638a568bcec248d238b5e2313)))
(b 101
(b 203
(k 0x1113f98a58a6c24e4e51a2ee320c45d15528de62a3685a72969ba789fa83aec58892aec5f468df24c53226220bf2515c87519fef7)
(k 0x46dbe9b1264a946e336483094af289528a542d1722f2941cba0cb179c9fa7daec1bc872985721d1e3f425194b1334952f89da8d1342cdf51cfb5d858ca50b3f55d3343f45db8a24aaf7))
(b 112
(k 0x8bc3c57df651a8e9bbdd3b051a248d9d932899023aa8a85b643f65a2235d2054a37aa27d98adf)
(k 0x11d031974a344bdcf1204931be15d44a3a9d9749552493265ee4db0c38d3b13d172d946276a319c574447f7b926c5))))))))⟩,
⟨(b 101
(b 195
(b 83
(k 0x55a02f3414f13dcff2229da2675a2ef527a79a8e9ba2e759bf0706bbfd015e9ee828a3c44e14ecbb799d719)
(b 91
(k 0xf69924c691bcab)
(b 67
(k 0x319c29b05d98cd28f24cab3dc4d8ee4788f498fa99)
(k 0x2ae925e9327d043408d656a16132770d28f284da3c8d73ac6b3e8d4c71ee508f60bb01479263c85ec6501264fa45136479262026b23d073b856c650750875bfd07404fae1))))
(b 96
(k 0x3fa6c6b2126c98c8099e63a7682a4c0d6a180b5c194a1aa87aa0288b8656a39326cbacdf)
(b 63
(k 0xa4bd4954950107ac965620b498eb84df3dc39622494e1525ea82a0263ca447a2e4d9d66b835ced01516561e6ff44d0945d058e9be1565318def19)
(b 206
(k 0x4e92e47bacd71767b0855daacdf2640eeff5d92e6f85dca50b7b9c263041d3280bacee2994247895bd59e23c6b1ddee93)
(b 217
(k 0x1ac6a2a82a4cc65014c5112542768bb64c6559324ac2c849d650a023ea0ea3926e1)
(k 0x1ea65a4c4525404558f6808c72920e959422930740526e1035d25269591e7bc2c3acee3d97a7b849cccf7404e13ac63388ab18cf53850b19))))))
(b 113
(b 91
(k 0x49c1d03385191447f2b48b174571ec9926c44cb64d8d63788e6ca2eb5081b3d2647a126f97e8b9b2239323d835944e141c474da7cbb)
(b 171
(k 0x23cc63a9be7b9564caec9b1ec931367d1c4790bb458ea0c66b1e51e55ab4e1)
(b 147
(k 0x12b47ab48b2ac9911e9311975a02679c615571bccff3ad0951c9b88a84bb)
(b 179
(k 0x8535c8f24c4750a22a8e8fa6cf711382a221af054460247a84991324f926aca0213b56a56a3c0d01425053de8aeb2ac459561a53a3d9320454eda45d4e499429eebb)
(b 195
(k 0x5dc1cf144440cd2559261c7111ad424596a75022a6e3ea2a22839769885dab4ab3689f284992ad012ee3a85)
(b 203
(k 0xe999c4507111b48ba41d35445ea85074a76221769d224b58192675)
(k 0x13a5691e50c0c23d42569ca67c452d09b2ea6288a5a4ed0347511405ea41d2d404eb18189a2e8da628ec0c3d6b68ea660746b989451a51d81c46d285)))))))
(b 95
(b 147
(k 0x8511a846524c9f1ec82a9e9893e92c74465d68592650a032b)
(b 171
(k 0x5db8d2f4654933d173ad2540c94a82928921c647c0d4f5950745cf756875da434a3cab33d0745e92808c481a765ca2e7b8c68090555893c0d134ed0937cf75d91c2d26b5692a5599e9f)
(b 179
(k 0x28aad2b296a6a80a8a4b4ab4d5011094450b4526732451fea4a8a559ee80d4442842db4d698a3a1a8caa48b208b033cd013dd8e4c9094750308922a3a8537cf75d9035b52b164651eceb3dd2b69)
(b 187
(b 75
(k 0x206bb38c9b2072b40474a229298e72c547b)
(k 0x2ed162d1f48927c7b07b5a60674a0e9505dcc451254610aa14990eba2a2296a0a83a2a31a021ec41559323a50726441cc680d3cab20674a4a8aa257645))
(b 203
(k 0x11d3c49541c1a45a0b369515313ac44145694aa8295a2a454a2831aec6b2b62a3d91e3155479574eb03)
(b 91
(k 0x42474a66aca4a3fd25b4c44e541c3a68a5585a3aab257475444ab0f63ac944ee5688a2f45476d303)
(b 207
k0
(b 211
(k 0x31c2f741156c727c7922b03032651d4052d0f78aa020e342aec6b2855d07588e6b8a94247ab6064c9d465)
(k 0x26d563591141d1d3dd015dcc4eb1e4093111e682144891e475a128ba223c8c49fa28c74442128499144331649f98a3b03)))))))))
(b 119
(b 103
(b 160
(k 0x2326315c7f25c1d662ab)
(k 0x83a5682a12774455551d170d645d2b7a9d6829fe525315560e8522e78b7c27dd6a10773586a2a84da7c8111722ab2139358c68a631c6ab4286b4a85146a35a2e9716d18902aca0e4aa6c8922ceb03))
(k 0x10a2067524d2a70bac4250a4a9d249a6cbb1267b9c65d812606309e64506179a0489a8a498c53621249b3cbb38d133dd174aaacbf129465ae71a0214c9b559c2a1))
(b 149
(b 91
(k 0x1393d4f7414f120e7ba0b19525311571122e89a6682a3644d1749dea09f99c5ceb3dc4fc6c0733a926bb27b48175d6b52b4992ecaba28ae9d535264a14ecbb2e67303)
(k 0x1034144c8ea88a66a11e4ab2ec06b95bac79818ca40cf74142660682bae32ad))
(b 167
(b 83
(b 102
(k 0xc64f38c67a6d0714c41cea9d916bb285173dc7d)
(k 0x1112ea7c331e44e4ea0558a9d44ba228ba369998c813593e5a481474f24aab49922e4743f4ec756ba024c9391d53b136994046c92e254972babe11c9724e1226d334575ad40d23122c8f31972bb))
(b 77
(k 0x4aa242a8ea07741dd66b9452ab52ec28a6da082bbd4694a9028e8aa25c5123c952641c9d616ad)
(k 0x2aa3a8ba8927c1124523c9f1ac1fcd7b6ce6322ec6b858359324491f41083553aab4b9022d76522ea029c9325582eafceaa10a127d7e5c8ea16d7b8c4cf1255695)))
(k 0x4dbacf70d638501264956ba3a6ca8e15cff424f54049775ad41171898d333592a0d6eb18c7370ab4679e68ba0a4a9eeab13b558be458aa4caec79))))))),
(b 159
(b 125
(b 148
(k 0x14b0f26d1724cfd27c7ea3687a5280a2ec5)
(k 0x8aa04ab3145261226d257ea8e4584daacf383962cf0c57fa929293b46c872d5fa5881755643ced332d55f83aec7991e9295a73919495362ab1b39c43a7631c95195dc5c4960e21e328ba6680976eb))
(b 174
(b 178
(k 0x19e6d97a38e031945543524bb39c4394e5ab9439ce347a8ead99e5397725)
(b 148
(k 0xcf88a6a296bb2ad2514979d4f4a532e290a229a9194d53d6d98a4460292ddc536528aac2a4a322ac936da4b47)
(k 0x5323e88b4aa6a527eb3d0704f66aa498d762d447eaa79a32adb74fd1358fc1eee72cec464fd6d824d4ef35847747dba3ce0e929cb47)))
(b 90
(b 154
(k 0x8acad3d09daf60e80d553952451e224e60e40a0325080c44fb3f5150db7dd1d5995a7719)
(k 0x41cdb46c872f4ab040af4cdaa88cb6c5ea4a99c1ce5a3a02a72768088fabf2b4edfaa3a520ab8dc7d098389b57d192f5250ab8f9ce8cd1ccd40622cf0bd4ae3e79a4a7ea02e3))
(b 188
(k 0x10951d3b1369da8e5598afd1624d98a80957111ba629b692a02e3232929fa1c75b57d114951f4d602eb0a6c05492f63213655af4b572a4b17)
(k 0xb9394c52f44ed5662c44ff0ab9d99e5c8be3b9c64d8a675a2edd3044ed7a79957071119d8c5394db6796a8094e1cabd4d4dd4062e4ecf38386e9cf11405073b9d739)))))
(b 163
(b 147
(b 117
(k 0x13110f72a3671a929ea136505772d14bd2be3b9828fa130711e4d97650949424ee0ab95c251b51dc725)
(k 0x29d9a68a44c7494bd27666a2e479565d9fe8d94eb92b4409d683a2e6394e7188f1a4a138c9306949902a75e9ae9f))
(b 149
(k 0x33c1dd1a959d6126cf809aeb543cc11723ba9422f2b43946759723061ecd11146d3b3ad1f9c956a38405471946d112ad1f4ee561de1ec5)
(k 0x5149f0a3c656a5b9766098f1541c914e4e71452ad265e9768d087b05214e5095250221c77484ab2ee4a06f5c9572b3fd23304bb46e2aa5)))
(b 165
(b 145
(b 179
(k 0x45ceb38c38556798e33851149a3f55088b3e468b96a539ff390bb4bd5b45dc6539af0f0eb609767097a8fa22d915518a6b93e5e96b4d4cdd612ec52c4b5364bd60e2f2b)
(b 195
(k 0x1533ccff5ad5f17a7f862c44b579c8cd74aceb1d69b97b1f45c18b2388a566798233e3ee5)
(k 0x47d275517a52c4421f2345e7a88b84b30bab68919c679aaf0f41e7a47d0f72ca46390a5d9d68f88fcd5233ad8218b1158cd947ceb94838e1ec52e4c75c4c12ec814fcd94adc331)))
(b 147
(k 0x2f43e94e14e9345d2b09347b8d7a3b9a29f334bb1fe958ee53ae4759234452e839fe5d84da232b48d073b892c3ca14c54d5c55524d2b445c6c5)
(k 0x8ccce2e94a5e6ba8c204974ad8a5c99eeb39c1b3374a6469596e52982678d94d52b5558b11)))
(b 169
(b 147
(k 0x2e68e91a9c4b85c93f4725e762c4bb27db2eb46d0918a91847a7ec52e43157abb9c94e09d4db149f2c426d8b3f4968e26c22e7e9ca52bb48d1b27db2ff)
(b 149
(k 0x272cf2acb9304d9272999e66c9f691a36cd13b8c9468fb02b0aa298a22286a9a6aeb444ab9ca1ec5)
(k 0x79c643ae2a5e98259875b3c194eb6ca3279aecc136e729927c4a61e4ee324a9667fac479a2227675da55145632b0a4a9882aebaff09b2ed56f343e72c5)))
(b 149
(k 0x935399e60c44db048d8a67a8e5cc65d6539ae4ad292565399e6c8c71949433e726cc862efb)
(b 145
(b 164
(b 177
(k 0x60ad34738ce14ecc72955148c71a5691a9213e45a925abacd738caba39e687c642ad8e7094a1c33f3cd4d8c85f2169329)
(k 0x132eb4ec632ad0f4a495a5e949b6ab95691d445265eb28595334991a4a2d4874ccab9dce424b474fdd67195627cbd48cc74a4b94d94e0c594d1cd13652536d76e1))
(k 0x315a3234ec52e2e99831556cf29cbb9dc3c8ba4684c553917a46833d6b0f2cc935290f31cbb33d628a82adc70f2d54726c9362c44eb))
(k 0x17b2d0db959a291a2e53bed2f4a4e343d091b67d972609d696c4428572889825da2e84a1f15)))))))⟩⟩,
⟨⟨(b 186
(b 112
(b 102
(k 0x11d3da5e852bd3b21e8889d8e91d7d93b375ea8395e1ce8551cd11d50f2bdfa8712987a368695e8e8af475ea85a0ee3)
(b 99
(k 0x7b0ff38c576e83dced1754cef0f35d2f053798ee4e9f67ac7417afd86972af)
(k 0x3d4fb234f30ee2d9e65095e871c6479fa7f8ca428ae475f6539ec1dca14745a3d498bf4634750a57a041ea8743de67f82fa1c7b29c799eb1d4286326c7b23c973fd2f68838a3653bd55eb1)))
(b 120
(b 76
(k 0x86fd29c2bd2f233ec95a1a7aa3289a7685a0e4ac8b7dc5c9595ed711d8fa26579ea198de4b9f6eb)
(k 0xad50bfd1e57bac974bd1705b429e6959a216d2b0fca13452e1b84f8a74758d2b3446f7fa6c3f55e4390a83a7673942d71365792e1d67b10ad72d942a7))
(b 113
(k 0x89578a62f926e301be5eff4f8b6959725095e02096d2643a7c6f2bdc68f0ff2750a0ab2ca1cff27c21af34acb24fb8cad49a6c478f63c95a3a93a40942a7)
(k 0x7e8ca9b2849523c1bca325da25c86f35c8f498e35781eb3d8abf44db74953b89326c65204d723d0f1bc3d52e439ae53abd62c1354ab))))
(b 181
(b 158
(b 112
(k 0xfba8c4c1325ca70d7a79f68b9571b27a558c25f962528abc4e22e31ae719565f8964194e0a673c447d164f52b44b20d0f3b02b4ba8590625ced7e3d8608ff3b5293a2b9023794e77)
(k 0x12e6bac48f4ec2222d2da9c8315c991dc10e5b6b8ee8b9232b54ec938c1af3343a229792e918ae26295444418de7d42c3b90649ab4852c5c6bf))
(b 130
(k 0x4fab4e72ec0775da95ce5693e8d96b052ccd12fc295826496a48d1b88a422ed3a4fbf43963e8993e8c9ce0915ac4ce590886d2e228d8465cebb4e8872d549494c12ed5afb)
(b 179
(k 0x5ac5d09434275765c9064da4656c14bf42d1115152d76a3a5647a46538afaee22758c92d4a70bf3b90ebb56bece302b57ed58b9d65a94e21ebf71a22215452c4a52755537576f5)
(b 102
(k 0x2fc46dea7d8888c2873e96a10a872d53a71aecc9)
(b 114
k0
(b 95
(k 0x3b936c104adf683a867a9de2e84a5e4796b2b49b75a46c929ce31f652a0a92a86839fa8483d62e35abe91886849dd6abb)
(k 0x1dd72eb20c106e57383bc34a37aa12bb38c3ad827a9725693e0c97dc8c8727d3b24d2fa89c68f)))))))
(b 176
(b 125
(b 159
(k 0x25278aac712fc830f35fb8cc126c177531de8a7196b1723c40a326491eeb)
(k 0x252bf86b8cd73ec2ec10719a89dd537d9c65ac5d3b05ac14fb8ca1646bac20c5d324ee5593e232bf0e25f9068caec8cbad0e434bf71848aec435316b93a8c9f56af1))
(b 104
(b 154
(k 0xa52f41ea409dcd7ad94e5ab248d27c83)
(k 0x79c255f43aec8497a789ea9b9726082ebc41bea69498258bcc6b5fb8ca70adafc9d3b956799762e4833d52b27cdd7196a53c5c05da9bc51748d075f992539ba55976d7))
(b 97
(k 0x4eaaca72d4425c63b94e13a754356a7f9babb3ac1dd6a799fe15b194c49d4e5217594ec905f465e21173aa1c8ba0c9f7996a0fb3a8ba4f9ddaebf)
(b 83
(k 0x8cbacfb2ac29e464d95671875294ab419d6bd35cb30f5464f3718776ba0ebf1194c5ba83a469c94e97a22bb)
(k 0x532ed531ad234bcd723ca707dc652aa994e4184a906bf6b9ba4ec435ae9b97e83aecb948cc1879d62fcd72ed3b414f51195f96a84a0a409aa7ac5d073749d96a6bbae7277)))))
(b 125
(k 0xa5485312ad253eceb464ff3cc5d9e68d)
(b 104
(k 0x27de28db5c35e1a55a368c9e71729c17e832ede294972609ba83b8c494fa7897a609764794f232325e982479726b96aeb)
(b 174
(k 0x4a57e8c97255b8c2470d499828f27660b5c1fb379da1a8d9fe6e95abb)
(k 0x3cdc6bd1dc5697a479e6ff29cb546c29d625fa0e889e66e879ca53746cad3757623d192b5113cd7a850649dc9f2e51e10685558dd2f52f45e322fd1f24d053ed25215af2b))))))),
(b 117
(b 112
(b 98
(k 0x1b48b25475055a49162ba149d9566ba443590a368fe24a7f2aa0435a024ec571d46337d6e0eeff49cdf15dae79)
(k 0x30c792d45d08275031238fe0c87a42a4a93a04204fe951ae3b916368f60f24b10b4e41936adcfe992440aa3cadcc66089ba2e99adcf34145d359a23aa5c3a90a4a87f1c43935c571d522ab))
(b 130
(b 98
(k 0x1230a4cc54f97a4eff292389065a83ca4b0543cef3b)
(k 0xa10779d86649942b52dc832445085d3bce14890a45aac20e5e99899906ef1de0a8b9ce75a4624ca1154990e23ba443ba1483035ab5de39cee4bd068b9e6769f))
(b 154
(k 0x4661261a5f3b45d25444cb1465a92e4fa6727)
(k 0x27cdf8d86725e761052ac64b912e40a329ba02a3082a36679ba4a45ab67faacf3919de8309f3b8ab0e6559e695404799196e1ac9527cc3414ab24d5a0f33cab4912ac4b93e55a1622cf))))
(b 125
(b 130
(k 0x5590eef2fc773acbb28c42d0e499de3b9320879f87cab11cb71ac931dc834fcecff04ed5a5b1dd325186b4f956b5)
(b 112
(k 0x25d1907b489064596af328d1b0332455a1171b519be0f30b4ecdf2d4394badc1550a3f90e33cb51c50b3d5330bf339ea4196f1b45826f512ececff0e52713b3391745c6d22ab)
(b 154
(k 0x2771542ce68ccd44badc9996b27)
(k 0x37cd95192e3b9fe7790e27c03951c6e2eab464f39d926830792c4b79a90e4996a828ae809e62a29aa16952dc8314c875593b42d192dd0515cf310b4a92643aad5acf))))
(b 109
(b 112
(b 180
(b 86
(k 0xdac690613b36e96ba4c8651d08eab4f2488e24cc94b28c65f833cc73b8ba8e9381547985d258149ca681)
(k 0x569fc830409550a30a4aa330c4953215483408fa970cb9b851b2e4a9106b14d4720d092fd2e9383fa054679))
(b 171
(k 0xb7c8d3b14f9dab64c96a12335264a8d2647372768b94745e46e7)
(k 0x12eb129c679ce82996998a3b3cc33fce78e93754e4e2eb37584cf0518dc6322d5b39079679475139e768113b459324b946679ceb5)))
(b 154
(k 0x16f4dd5b50ccb49c2b52e8596aada8e99856cfcd72d50b51d3f3b)
(b 98
(k 0x12e46df27d2f476367f80912e768304b9da1e8591d42cdf919fe9391d20d5357d1749c25d5a41cee36a72d42668156a16489234ecff73a524f96ad7)
(b 105
(k 0x16d5a9f12329a2e398f20b2731e46b9d83cc6d231cdbe9703094cad4ed2e4f8399854914d16216ad14cf2a7)
(b 77
(k 0x774095b3b14d1d4159e97244b535c0e235cec961396a9f06f9ad2720e36084ad20c3f2143f50656a0676a7)
(k 0x55c6ca11c50b27c55a4427e1e20c8525d3b45c918d9fe999de6b2365f93e3596a6192f05))))))
(b 105
(b 112
(k 0x9759a042ad223f90e31a3293c748b05da8848975029a9e4539163cc0499)
(k 0x404d925c4452a389230e65c9564092349ab49f8ea6a48e020ad8ea5c933cb3c990672e8d2798399fc812cca324e3a0936693f23496021fd324582ea6a569cc2b51baea4681404f2a7))
(b 121
(b 112
(k 0xf303cc6cc23f96649d0120c9953a042c922ab)
(b 100
(k 0x991fe91a36799e53d07991a6649a371110a8eaba5192a4c9e63cd0b24c2754442d0e9a9064293249b5d1b23a85a729eaa22670f45cd939c8346eba813cced01)
(b 154
(k 0x15d40a8aa8a1679264931fe939ae9f)
(k 0x668e623691cf4a3559e64993e4ca02831262e820a7797a4eef5ad23042a1cd24c8ad2647721535544238d63b9075d4f4f33b4f9fe4cc1ca6623843e92473fc4a60a773c9573b40546d7))))
(k 0x10526f231e4ef04fcc60ad749c99a8a93bad17))))))⟩,
⟨(b 95
(b 82
(b 169
(k 0xa1c5d3751d534bd334949ea4b1b425133fc27f1746dce21e12899ff3b)
(k 0x1193ecf542492c04464c24489dc951915c7fa768dd54e272c4489a02929ce0e25d3149ea060a8d9ea22c396a273a044a6be67a3672c95f71d1253894547472c950120a2afd))
(b 163
(k 0x4ede73d49d312a4205ea52aab7713d5568a8e8c250838a95553164b4b11b2051541c6133838aad9e62a140ef6b8ea76aaa62285458d9ea31a4ae5)
(b 181
(b 159
(k 0x72c5d6751ca588e58a36839cb65227390a5ac6328da26fb)
(b 162
(k 0x52d13092d2e4689b155308b5a90e2471949547a5b9c3190a53946358d318cfe8995f53d2744c6343c6c1dd023f9625590a38a4ecf)
(k 0xb55ac6345a371743d4749ca312552aaa2531749d1144d71426330111b849160c59da2c8734ca506155c6ca6f3)))
(b 169
(k 0x1179db9d3d44c31a9292d4c4edce7a8811fea6429c4e50b5c5ccf459472f1297d9ea899166f8df73946a7)
(k 0xaacc4ff3ed091ce7d94e10193984af9498b19394515f679a124ed098aa6a19f19808989c5154ed39405357ac5c556622fa4a22d55414ff9794a24a611654e729ea236fb39cff42505404aabd4e311)))))
(b 158
(b 82
(k 0x46cd344c29e266991673a371142c4be36a9a867fbf406189a1c8bb599e92854d7d3749492c5d0944e371d1119aaaa11345549660c2a929cd12ae4b3b)
(b 114
(k 0x25e8b2248515a7715caf2ac4bd5a7a85099e3a7ea1c3f61a97)
(b 58
(b 100
(k 0x1174cd47127bd9cf230e7939eb3b15f4ecf63390e3fa2f1b)
(k 0x509eca90b15996b1ea258c2739031d2952f54a1c2b6761cea92b50e10aab679f68b0763bac693a127da2e1f71b49d7758d0945c54cee3a97))
(b 162
(k 0x16b29c8544c7f1dcff48ccf0feab25c5156653a4a4285de4f1991893c6dfa9a92e2bea3a1c30962851fc978e9ec8b8a3cccff44d4e7e92e8b)
(k 0x529527b2ac43a5e67a2d1b15f8da227ea460ce7b29cb31de764bc244eda61eb1304d274ed0e678ee23a9756c7733c21ed73b4594f17)))))
(b 165
(b 125
(k 0x8baad232ccb524673a527a906993fc4163a22cfb49cbf919069716a7f9eaa3)
(b 107
(k 0xa3284fd25ca52c423afb3d94697b9d07044a5c7131893cdd77494f6cf12589876739fa83)
(k 0x24e3b17c7128cff0a373cbc7fa0c48e5273a9caa8e28b942589ea8c94a949fa1633142da312f93d543fa951991c3525)))
(b 102
(b 83
(k 0x1178cc150f49c40a36f548d0b4248c83890f4b8e8768390646d1322d4e67bec205cafd)
(k 0x7d9fc6344caf28c1ce8b8ea26611023ec8d33c893f5164195e51b448d87aa2c595a8bbb9d130e77dc752f3f50e0617da1d06a9))
(b 81
(b 149
(k 0x434fb4d52342d05041d0e1a82889984d10a7a2962688c31954df685c752f0838e830c748346c898ca6a89c1c555525094afd)
(b 179
(k 0x141a2bed0943505089bee8a9ea6b174ec899ce2148b26f2341458c4df657c752f0b142856a14833095e8991307)
(k 0x8ebd4fd1137ab44fb42cff4d445e2645a4622dfa97a0e1faaf08ea5d62538a697a16519b48e9fa83aa64e474ff3466b0d)))
(k 0x3d4d13fd31494fd214839163b8614b962a9054c1ce5346ca7fa220c35f4ed174184357e93bfc9721d0b979ea4ed050939852e5a8a1494d11fcb121e96fb8e86f9eb1746d2342d09414af19)))))),
⟨(b 160
(b 76
(b 109
(k 0x28d8b032450b36d193441d55a28a914c94a47c971fa8cc158ae5)
(b 123
(k 0x103518f292bc49124a4884cd152923e9151851d152511fa2c151956b94a1)
(b 179
(k 0xe595a8c71295250a5205ca85a3aad41c28d322b902a29de4bb14a1093599464b91a5098a52c51474575ed4a51c9723eb328d32dd)
(k 0x11543a0a28e16dd3f4414fee510e8aa8e379f612a52b44ad284f114a5195a43b96a28f))))
(b 88
(b 156
(k 0x2268891f4553b4455ae542c2ae6e8fa7683a228ca264bbc428f155592e232f141e6e89943344f12f4ab2c63ef5)
(b 84
(k 0x2228ea3e8ccdc4856623a268fcecdd4bc265227e889395ea73858bd4b32b458b9ca37885339cad47dbb2b)
(k 0x3ecab8a842d1958bc4e528cdb374de28d1147ce7146dd2dcdb2bcac7aa6e91ac66e8de0f1738ec2714c4b3765697)))
(b 70
(k 0x1bb7b3f96e45c6cf124c1cb1b39d468895c47d5a499162392259942588aeef1669b9ce50a862c4ad3f4e54e99a87)
(b 58
(k 0x8fc64aea33bd4357ccd18a8c94a4e9621ca81275de7f1cc334c67782c58f8dabe633be3250a5c2556212ab142d3a508e5668952b49d2842b65e73a8d0287)
(b 102
(k 0x414773747d4716b0ee6e8744cad15c44ebea3a2a8595b2b0f53166e8895a82a268fbbc095b6d1dba51d1147dca5e9b71b)
(k 0xcd0ae4e99a8d932bba8c813bd4721c4ae8eaf99a499b651a3639ab4569e245a22859fa4b9b6b7))))))
(b 184
(k 0x3f4e7385a913a3e6718f7da224a47711cfb7e9ce051c2dce572b4a39ce3babe97a7d3758de26ecac36e527496e6e93738509454e90cef1076dd14ec60e9a2a44dd04b9b8630edce299bb07bda5d33)
(b 156
(k 0x27d7a509224b96efd3b4ad40ce50ad70a8e58ac69da229692f074cc245624eaa642d4747c994cc93569835453347d3ef1)
(k 0x4b9fa8991540cf124e3f3b057466de8f85191d8347d152b4977ea3a76a22a3a272b)))),
k0⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x2040004180100000000000000000000000000000, 0x202a3ff8002008000000000000000000000000000) ∧
ClosedState 279 (0x48006100008000000000000000000000000000, 0x491ff8480010000000000000000000000000000)) ∧
(ClosedState 279 (0x60004180100000000000000000000000000000, 0x20283ff8002008000000000000000000000000000) ∧
ClosedState 279 (0x100000040004180000001000000000000000000000000, 0x8021085ff8002108000000000000000000000000000))) ∧
((ClosedState 279 (0x40004182200000000000000000000000000000, 0x20081ff8000008240000000000000000000000000) ∧
ClosedState 279 (0x240004180008000000000000000000000000000, 0x8208a1ff8000000000000000000000000000000000)) ∧
(ClosedState 279 (0x48006500008000000000000000000000000000, 0x81ff8080000000000000000000000000000000) ∧
ClosedState 279 (0x2000000040004180000000000000000000000000000000, 0x108021085ff8002108001000000000000000000000000)))) ∧
(((ClosedState 279 (0x840004180008000000000000000000000000000, 0x20202a1ffa000000000000000000000000000000000) ∧
ClosedState 279 (0x44004180020000000000000000000000000000, 0x20081ff8002358000000000000000000000000000)) ∧
(ClosedState 279 (0x8000048006100000000000000000000000000000000, 0x1085ff80c0008020000000000000000000000000) ∧
ClosedState 279 (0x448006100008000000000000000000000000000, 0x81ff8480000000000000000000000000000000))) ∧
((ClosedState 279 (0x800240004180008000000000000000000000000000, 0x208a1ff8000000000000000000000000000000000) ∧
ClosedState 279 (0x40004182000008000000000000000000000000, 0x20081ff8000208240000000000000000000000000)) ∧
(ClosedState 279 (0xa40004180008000000000000000000000000000, 0x200a1ff8000000000000000000000000000000000) ∧
ClosedState 279 (0x640004180100000000000000000000000000000, 0x20083ff8002008000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 117
(b 113
(b 175
(b 91
(k 0x23e56e13644792683bbc49c3cf7)
(k 0x1364fa246d244bb2d40c70f24d1e4daa411b0f35912ad38424e162c99a448ca70a741ea9f2c9564d89f2aeb209f83ced2b4b4fb4e45d548a0864576da8ca5689bd63a4893941c913866285))
(b 112
(k 0x968b04b4788d214f626aa49125411ed9318967ba1e9d37c6f93a81a6c4e46a11f31a14e1a9a267b91d3f4e14e50b37cc2ab)
(b 91
(k 0x4f9ac9dad247a4cd911e6b9d64251343d266f9b3533dc8c872b091292a629c9328d)
(b 147
(k 0xd6cf04e63f099da3224e2685a6c214d613e85498c28f)
(k 0x30a6c7f35cf710171a6695a2ea9899a3cad3661e7b813a3cb50930fd524696a9b06d155262d9be9f8f9ac1853681a02879ef05031cedb28fa2610a9f26d0b81847bbc992247d1ad26eb)))))
(b 185
(b 101
(b 76
(k 0xd64abd418532b4a1f19515014c480bf43ae0a8f9762e92a879ef3921e89a0a9c9d67d95f23ceb51c7d3ee56e1)
(k 0x1198b984b71d12a8ca22a2a629cbdc4a91e45c552557675b6419f099d93ea98f6959ae7b9b2df01a91e4f3291a3d98e2c8fe2a92a378c7254e127ce293))
(b 89
(k 0x272b71542ed024c8ba8ebb43ad15424c74451d4145da2bf426d263bb842746a95)
(b 95
(k 0x1568aed464fd41c2737f1a9327e84ace4fd386a65691d5b99a51272ac98ea2863d15fa8883db1dc2668fa61082bb4e135972668774a8aa3e9561332d1f541454553f57681)
(k 0x95a0a87895414eb43caa28a8eab4992dcc28bbb43f489a2818a349f5ba625d83adfa891fd5a5581863359515321d6b52ad2ac7))))
(b 89
(b 155
(k 0x1171074b61e9592a888bb2ae2b3b0b955d14365773113b95a5e829e68bc2c2ee868ba662dde67da571d)
(b 191
(k 0x385e689aa4709fa9d2249927c952ac498929c9c209b55bcd0a4e9fb11)
(k 0x1ae268fd352b3cc22f3b79a568fce432a267e8ba44d451750a4ac440da854ae22969c29a9fa26abb524952649b27cb72aa5da7616c7)))
(b 101
(b 179
(k 0x23c815a4772aa38a0f014d421f3b3f62a7ba2e28a6a83a7495aaa9d9fa1d689cae2a9ca2e3ac775a5399a9844ce92208c311)
(b 203
(b 175
(k 0x47c3c9331c13b9b8c51f329fa0c50a79c544e6768fa2707)
(k 0x226f51c50b08185a5a7eaca44d0b83a3a9893440a5a4d482479ea0cb15838fb390359dcbb4098e96855204350774e46a7e9048f1662a3e93943cdf1ee0e9d))
(k 0x3f4256994ec2d014b51144ce141cf307189a024e90b384bb408aa9062a8387e90a70a067331)))
(b 155
(b 169
(k 0x272858b92d87a8b3b4148baa6aaa6249a9e6ba8b33)
(b 177
(k 0xbb50c6397733414eb0c7569d65c96f2b22e4ad555b4ab28a99d26127e8eb829b20d61091eb72d4ab2b4d92e61f3b)
(b 201
(k 0xadd365a40c3d050ab42c451d10f95a12277094463a61)
(k 0x9dc651d3f5014153145d2d1694b6b2989f680884c64a4cad438589da2e84cb4f34bcfb405034c51923a6f818e9655a673b8b9ae979f6bb3ad0355))))
(b 119
(b 65
(k 0xaca8b1f4ad093cd13504e103da747124c7daa91b0b09d4ec6d8a91a08aab276b22c89d2b61719)
(k 0xab2dcad25416e7d8592a98a7489042c44620ab88a14895150f40ce142eaa4a9c444dc288a8a98a320f755524ad1c6170703cd0b5588824a353a4ca024490b224a4a16ad2ac991594493a85c646315))
(b 167
(k 0x8b5692e6b2ecd72d4b92ac934445159a9aa240c53983a545b52a2d213b22aaa6988a024fd15594652d4d4e22e896d55012dd7551502223334c52d5160e8516d4e495205559a9391ee0e9d)
(b 95
(k 0x1768510535524fd14455502e12551116e9690213b5bc55017588588c42677153dd764a9c283a2319)
(k 0x115448e36d2050744444889c44895b4e245d028e8a35509b8a9355d8ba79a264ca3a5593570a2261)))))))))
(b 89
(b 132
(b 171
(k 0x12f24cdf3ed47424eb04e9379127e6e0814ecf4c727c5d93635a368b17)
(k 0xbb3f4929d7391745d9d6ed0c19097687a1275a342ed824d9d63adda49a6431e268b8ca4a9fa9c843902ad2a420692952664a60bd435a2697936318e6a39253f50775926e1))
(b 102
(b 160
(k 0x25a8d087254bb40932b4927211115998e5252a5dbd40a759c7cba439764ace42c717aa9bea1a563d53744487899730b)
(b 124
(k 0x45c2e6567d92b424f3212b9858c66917240a1525092a358e9c90220b253b5c28890e93)
(b 112
(k 0x26e79d54fb44cb91a50f42c40ad6aaa668f8de7da16df)
(k 0x3f9752f24c30a5a18d028583107c2f1fc671cd1349cec384fa1be8d42d13254818b8879cc85204236c6df06763a4e76a7042cedc2639ea88913136164ed26e3))))
(b 114
(b 160
(k 0x2724a8a492b2521502ad2644c9263ec309dc4725c9340acc959e6899330b)
(k 0x2b4d6859c24a8d24e89d4c9ea8f02ebd505445151a5667693a4a9c2d708f27e5a7a9324b8de2cd261db453cd1324e16e3))
(k 0x88aa44d013502934d91ebd3b43588987c7919cfb499be238e6a7))))
(b 113
(b 159
(b 196
(b 90
(k 0x4d96ca7384b527c225665392a3e96a0bc6727c9cb85154dc7c53aacd910f2d8b32d48745411b39445c29f42e3e29c9f999b26b)
(b 108
(k 0x81a6d131ac8fbace1424ab43cd9)
(k 0x27c96d93349929c7b2ac12a6b4f9664c9525d8f64d94e4655126c6129c7d55974309b26693e4c9830b133479364c94e4f8a72ec8921cf7559173ac95264ab3ddb281)))
(b 176
(k 0x21495bacab43ca72ec16aa8a165653c5cd90872cd7e1cc8755bdcd7053598a8cddc65382663e88acca76b9362a6b54add693)
(b 188
(k 0x33d268f2247d3055f26ca708f5f95680a3e7dbdc3790e5f93e5aa5b1736423d3eeb)
(k 0x1571d4950b7bcdc444d78ca4a5dc3d093ac176d96fa3aaba065a94f170e38e9c2a99568b97e11e35afc21ea69345cd77b96b1f))))
(b 124
(k 0x25afd49c7c1ae3e2da16218c70f3ed050874d8de4082da1c992346f06b21c6f95a4d527d88110f9da669345cfb404993854ecd)
(b 123
k0
(b 96
(b 100
(k 0x212a9a4e7685a227d9bee1)
(k 0x4adb26b08ca357e1d88ee325a3582276142676e140526859be9b12606b8c914852565a8aa024049340a161b26b37c8125689a5e878eba9807d3625c7cd916e7693709328f))
(k 0x2128f22c2768f31916813dc96902859c28710f358fe4386b2349521d0b3851ebf26ca711a38c9b29d07409ee43912ab)))))
(b 93
(b 124
(k 0x1024da427aa0e7da32a906343936b340ca727cc70c74e9f6428e631885bcc9da1719494c222a38b1c612a52527526ab)
(b 159
(b 185
(k 0x316384a248c253a55454748b9ee499c65d9d653aa44991e409121ef491852b38ceb3b976b3)
(b 167
(k 0x1e48f1dce309597d6aeb2ec5129c89a2e53a3f07)
(b 179
(k 0x1553aca926d1710f3ee6eadcd41d659a69ee609af15)
(k 0x44cc33b3dceb0f749d251745447e8a75a0e10130ab6609131f4ac3acc26091313aa89dd348945e925dacc3066a2ab178aa5a9ea927b9615249542cc129e0ec7))))
(b 103
(b 65
(k 0x5ace4e125659c2ca9254cd0c78aa4a75a2e8ebb4254bb409172edf6384c72ee165a9d719)
(k 0xda7f22459494a92cc23c874e94e511e442d3a3c952599c2769c48c9c675a2e5d9365391e5ba042326d1e4c73f87dbdcbb29c774e95307))
(k 0x8baacfe9b13a8f3ad0725687883ad50a929bed7073709f6a7))))
(b 101
(b 96
(b 81
(k 0x32c960e8b8b69b1f41fa3ca029335dc28f1011a45b37c9d709accf)
(k 0x1018aa7285a8a38974276d94d94e478d6690eb35a3480a62a4a32232a4a3e2a53824e3e82cf549838df09d1e41147a0e2c94e2084b26c6538a4e4ae1))
(b 159
(b 185
(k 0x46517194e126ceb05d8c85d4a9264d9c2ab2ccfd0d6b50939da1e95a2628a80a4dee7d840974fb1be2ecd)
(k 0x4d443d02aa96a8b9b27941c558fb41d9a2e91a41cd9225172ad025ad2442e768b9565a8eb38cbb2ab173dd0217b8fcee0e1d6d945e2b3704d8cacd51502559178394e465535262b13))
(b 124
(b 123
(k 0x4e4aac2d1d4d51141cf3484069858ab7d4b5029aa2206988c7e0f4909375a5a438874ac9d29d0279c64414dea89567d9074b519408231e4a71952725)
(k 0x1a5e68723489214438e25d93642832c152681))
(b 110
(b 123
(k 0x4b50745d1d088d16aa90a729aad2968aa8383bc2c71277074d6931f13b859c296a0e75c4c568e23ad027b89d93e0e53c645dd3751dee8388f8ba127d94f25)
(k 0x85d251726c23612439f6909c2bb092c5d09275135d9c6ab3ac23f3b44ceeb5))
(k 0x23421e2a70a0424a8d35810b269a6926b49507409f6cd11542a2eb5)))))
(k 0x85aec1d6b5858b324a792eced40ab41256ca73451c46d46a2a13a7131e16839da5986b1e4eb364e329c8f4945540a7ccf)))))),
(b 124
(b 179
(b 175
(k 0x5e8e52541cdf3ec4ed7a30893c0483509be83d0457cf393a0e7a9fe0837acd525515079da9c49de6839066fcbc309f6928933ed62a2a02528414daf33ed431d)
(b 184
(b 162
(k 0x1b4a72652513ea092553b7cab1425592e498ab1ed4f270b172a9273a6e5a94212a4b9427749d3a333635be4b1d)
(k 0x8b5592f2723a5392e5596b075050b4145e8a0cde3a98a8a2ad412bc9717aa74764f01147a0a5e4f8863194f504254a1118b6358ef7729d26ff))
(b 181
(k 0x274f54053749cf3083c153a79942fb1029394283a4a256fb414f3494c2ad095a9f0552d337da7685cd41727ac5dce49de6a5a568589293aabcad4b4cdf747)
(k 0x1333cd0f28b0537d3d42d350e6ada56b5a9685a6a82a66fb16b99a16a28ef0116b7da8e8d8a3bed3745d2f50d014f5be9989551d4129c772b54346e4e15a53c5c9328eff49c45cee9aa8e9d2ae7707))))
(b 95
(b 175
(b 82
(k 0x29e973bc9f515072f53337c8f9fe82a56509be8da6f550ff49a3644942628ba2a94a51e663fd1b3cc798728aa94c520cecfb)
(k 0x1272717d172acfb37c1de9322cab395426fcbc52aaafd1ac50a4e72926a38d67dc749ea4a2767379a0e5ea027f9f6a7))
(b 169
(b 185
(k 0x13748cfbacddd47041a4eee14d35a3962ef129a1b029fa7299cec405ce8da7691b7c106c28d9f6a8a66a99fb27)
(k 0x272bd1dd273fd350df4ed3346cfb259de7fa47491339390f45d4748dce7d81dd733b27699c9e3f3d11d8fa4655a6a1378e9dcef59d4737e8629c953f64ee5))
(b 163
(k 0x93a76a72aa529267120ce523a9e9552964a87a2a276a793a024115550a7a8a91f29567404e5929944164a8f9f64ee2e8a906938e52855543c8bc549ba4e8b9f725209dc8a9be8b9f680a4f23)
(k 0x93a2f01414f54ecef3ec7da0222e80d65273d547041d8c76fb2990129d27284ef4148312792a929eaaafb208aac7c5ad0649a2f0549cf523e47d254ae0aa98a8b950191bed473bc74ff))))
(b 165
(b 113
(k 0x1949f41ca74d4b094e41a8a4cc832266285c440fb859c53e23e939c52649d4f23)
(b 125
(k 0x1591271deb31d42d1751529454b14bc14a418ecd424afd2089724c9f3e892a7c98a4e932bce323)
(k 0x1fb913d555163114a43f4ca889234bcfd939e4284a7aca5e8ba0e44830d54890a598a85078883ec950b4c48913386c9e46b3)))
(b 158
(b 181
(b 125
(k 0x1f7234d4af20c1068e9a962ab)
(b 149
(k 0x1f64a9f20485254992b4af2ac53a22a11358da0a85a2a1433f545478893f3ed1b929840c6ab4281b50e39ab52eb1)
(k 0xa588cd4b1284a718192aea529eaaaa22509e485246a283ee47772964a5087d51d62b3)))
(b 175
(k 0x39d1c6312714dca8b8c697166ab294fb28e7d9274fd4742cfb39a9caf0ef5565e8da2e9b94725c8ba8e9f2ae7683)
(k 0x2c49786c9c18c25e3653c9c8b20e1a184b13453550e171714e8d9a2528e54350b454ca24b3b49cee4e5371a3273ee46fd)))
(b 102
(b 149
(k 0x12711d4996a40bd4834bc2ee938ec152342c12756ac5354949195a9a90a61344a18ebec21489255de7da4685a4f0712320925309a250a22fd)
(k 0xfd4450742d31224859fa8ab447d9fa04394e3a88bec4ecc288a4efd3bc83a2567250e23292a44a4644471225668383095a91c75111f68e9fa88a0e91c9cf30d))
(b 186
(b 74
(k 0x72bf4ff0a7605ff470fd539fee70a78babea9a56256e557d1160d5351d3e49a467fbec1ce7ac5e1a88a5e91a168387e9f7174452341dca97)
(k 0x474fd41c29e0e459268a9ea85b94459721e4fd41d266896216b7dc75233f52f0d10a3c872c5d2e929a257a22979fa298fd27d160957dc5c7b41d723f5074945860e88b94f53452665))
(b 193
(k 0x8972ac2429ff07474d11773d63aa9a5e919ff0d20e7aa1a09f41af5fe91a0a4352b4950548d0b3fdf673)
(k 0x77159729a2a3a1f1d37d3b4bd2342c5e9624a96a579164c9064bc1c20d4a578af499befd))))))))
(b 100
(b 184
(b 165
(k 0x1251265ea4e8b845943192748ec95f69f13f8ca62aba9e5e849af53f4c64ee7093579e616e2624b7d46493555661352dc4d0b51591424f21cc934257b0d)
(b 158
(b 162
(k 0x46513494d32c28c9ce94a4a699fb450e78cad68da4b1d)
(b 90
(k 0x4eca7a7643d194353e569a7474fd1546c869ce8d8b9b9c974cd199789f554e74f51d39426755b093e3ec368f27)
(k 0x1331292ca8e569ce21a73a953334d1b9394c9f2768d84fa1aa52fead9cf1b4664e9f93f0b0c564e8ea95452068e73)))
(b 162
(k 0x44d350e58ea052939d250e783a2685a2284a6a57e4a94aac2bf076f8a2a4a9f8ea4e9d1ce2af1349d6f39d1d46ce6949494a51b39d1d558a2a7c9746d3b19)
(k 0x37d5f28c932044fdbebba8aafa2e51c6410b4fc64e684a1a519029a8bd41c408e65e93b1942d35149399168997b0d93bfc2770937c9f55872a749f436a228a72d253d4a4205130d2a64efd))))
(b 178
(b 165
(k 0x88c651d2324f8a5ae64a9aa227a852dbe7d86c4c22319b09ea9295f644f54661b2b)
(b 158
(b 176
(k 0x4ed394750d4cc50a969ea6aadbec52e1a8c9ea85a0d25)
(k 0x39a635b5ac16b8ec650d7da1f3342d4b2929293e988476d3675cd4154d4b5ac9793a1f1b04d7ea228ca4a85892bf4f54450b3c85ecf51d4954b3b))
(b 159
(k 0x276bd18498d7d8922298a267da3a83879205131f4bd86c9c3ecbd4365698cd4205629da2688840dacb94fd3b275294468a1f6b1cae6b19)
(b 162
(b 179
(k 0x4ed148ea8ab1b9cab42c8ea9a94a4a5ae8a9acac4d5729495a55a2313)
(k 0x2270d46c4ae1aa2a7a839ce0f29f92c9c52d355f55157e1aa09fa85a0e5ea0439e7aa4a3e95a269d1359589ec6d2b52e4e4752543626ab))
(k 0x9dcf4a2a769eaad3f0b99d82bcfd454eed6ada23192568d842cace552d1b42d5114b92aa29eced56237254c455c352908db94e64090a98a7ae793bf535)))))
(b 202
(b 158
(k 0xad927275ac87a1693a4a7dbfc0c38b8cccd09049bd4fd87906929fe07e675142332739a7c496527a93e8339e233b)
(b 163
(k 0x1073b46d513951f12984a3e435258daac86902549724297a216b32f48539c21636e53993b27)
(b 169
(k 0x1094ec26b6d6fa327ac6d0f041a7636879027db9d27020ebea8a753542e7649a367d8494f27322e4eff)
(k 0x49d0f2ac9d08b2ad2586aa6999ce4e93f24a184b14951638a932b8cbec4ed563985ea0d275163209d2f66a731454ece641c65517f91949cab7da1711))))
(b 162
k0
(b 190
(b 158
(k 0x5b11b55eb6c19117392e7313f27d0b88a0c236ab0456ab6751636adb9d533fc8388a6693)
(k 0x11b0aaa0d3a86a0e49a4e40bfd1d2ac23688c9dce959fe8f906fd222263114fa4a94a3211faac4e1a131b697b11495cf01))
(b 158
(k 0x12588a1684a3a531ea94a32b3aae8e9cd3508894d278da328782384a4c8c8a2c451d849ca9a9fe99a3683)
(k 0x4ea0c14a49aad195ea3a1cd274753af52050b1568c9fe9a8733d64e37d0941c1c20e1222309559caa88929ca895ac47dea929ce534464efd)))))))
(b 178
(b 76
(b 179
(b 82
(k 0x5156b2053523a80a2285a6a869ce7acad071457a9e73b)
(k 0x89beca139c95b12711353b4d492a8a40a6a38a0e80d046254d495f64e52524a613cd5a80c74799ca7a8c29aa7a869a29291d13a409a3451a68ec95f60999db9e0e95))
(b 158
(k 0x27d35284d342d1d20ce7205154942fec652a173b)
(b 165
(k 0x41a04b322641c945292e509070d)
(b 95
(k 0x1caafa269ba1f1d4442933b73c1d09292afaa293a8a2952792a6227d4520483285cafd28698a3ab2ada20e6a89a0ef5)
(k 0x11d86a46a1bed5b145494f539a0e257354943965692a96737dc9d050957aa0e21afd49d614c4e754a6a21a7d9fb4339d356890a2b4af49c7387da54a127683a1ae49728c86cd5ca81)))))
(b 196
(k 0xf5083d44f543883dad2e33a229aa744f9ea84a17190a3bf5113d5193393d47511455254650e9aa16ab2965f90e85a362231b42d3e24afd4452ef3)
(b 180
(k 0xb1a4aa2a74275f6d342cdf09e3193e4388e859beab11dcdb1669ac685a22f3)
(b 188
(k 0x14542cae43aac9d444971195147d18d0e178be103192752efb14386a323ee6a89bd42f6228cac685a8a5066a92a3b01)
(k 0xf3285051392fa66ae919a8a0e85c4d093f434de6809be2760a4f8ae27dce97080d4d1d325354453d496266f89ad44df2852543901285054b9fb4b)))))
k0)))⟩,
⟨(b 154
(b 132
(b 178
(k 0x40c564ea669e288a7290a0e48d4cf72773707541e767eb14fb4a5010275e2c51d56e5e92a4c9525d83153e6b3ec535683aad50750c914544cc044ac7562bf53745)
(b 186
(k 0xc57ea8e50a2a949de88c643162294c044f88ac448147a6a3e8ac9db154867694c0c335223a9266284dad4a94d4912f49293ead9d89098aa91d49f18a40ab68707)
(b 188
(k 0x62bf68a909c27793280c6457cea2f537294c50c535ab6762b5f61329b809e31514a98a5311)
(k 0x1435164292becef40503445154ec8c8a9a2c934862a8084fc850140ca9936549324994b15062d4f169494a50c45df2f))))
(b 160
(b 99
(k 0x3bd2145d1340d192042b9332540489856a648921eb2409725d82c6774ca932954e6315)
(k 0x486aa83ab49d2649305dc4cc61f8ae1194c8fc572845153281a227e9dead255163582b4ae5d3f47518d394b83ee32a944d3944526c5))
(b 167
(b 117
(b 176
(k 0x2749f294750ad4591e1ad3e5d9266d13e4a9264795a5dd7caea7299)
(k 0x2d5171d42de32568eb2b4a433e8e8ba6b2741c8b8a2256a4c55173a84bab49b2f48f254b924c4fa768a073569d5333b44425d1597a6e13b071d5470a5a9a924aa6b11939192547523c9d24e56ef))
(k 0x1b542754a545274b9254ad4840d69f465398a835a7cb928642810ea4da642556a514113352da0e7da055a5eb34277213bd02948e280932b2899405214acad5088145d3b264a13062aa5))
(b 188
(b 162
(k 0x1dd8b09962a3ccf14c571bc8727c07a8cca4ee4fa4211994a9a509dc9f899828ba2c6291ea293e5a84a68a52942c5244ee4659e93)
(k 0x8149d2d3849f4e5174844f8de03f4db148724eb667835a7ca528a77b14cf2652f05111778de0a149b152933eb69884658aa103bd6d8b2713f3107762d152f01))
(b 97
(k 0x9fa72c554d4348501294fd45c8a95b4e6768ba42a7a2277c14fb070b14998393e528994d5f688a4313)
(k 0x15ba2b152750cfb2944158a16b074c94b13054ce521264ef27d2f839f618a5acd4b927e2652a021dcc54ec9b27ca533e0a93))))))
(b 160
(b 99
(b 112
(k 0x10138a368e8a23c93a30d546f94e3d8c72510e558f6888afce5514863a912be4fd438baae87a9e97a76a388d9ec7721cf51fdaf15)
(b 175
(k 0x4ec611e42a4aea49c4874c49547457526af9fa4aa3a9095aa1096a42a4a572a10e972ae6231a76293512ae3a91)
(b 91
(k 0x29a50c851d23a50a33652268ca3a7aa7694a8f25)
(k 0x3ba05592843ed231d0ef3b1474482862b3b1c4916b95240848ab4a959489284a643d2d45451e2b3b44cee8723a44ab2a1a7a98a6e4953b485154c4b9474ef05))))
(b 117
(b 112
(k 0x28afd464df046c65292e97a11bc5d15faa922c22cfd31ab41028b1f88cab4fd318ae9d25408e9d4592a3d8feab0778aa4a558f638a023288b1dc651ec458c6618c92a99)
(b 175
(k 0x11e4aaa40e295779fa126bd3f4eaa111e4b8c6a7ab45692aab)
(k 0x10341c1d4fd508f23b83a8f391569f64ccb4b92dcab12d50a8aab9321d5074955a44d569519a568acc94ad2adfa7892a22a772acf19ca3305)))
(b 123
(b 103
(k 0xee30a242265a38a927d92a30c947dc1c5faaea4a0a55a423f51d969057da440eeb94a8c6398d6224734394e81)
(k 0x409e48706b4b92a2246314d0e1edf611e8d4ec5310e9da0a7749aa451d267da2635a368b922a717a8293248854c94912252aab))
(b 102
(b 112
(k 0x728d11754a2a5ea8e5d2b69b9eaa3c6c90a2a8b9fa809ea89bec45d1a6f8a6308659c8633ecdf7e92a81)
(k 0x149449025f2a47d0ea531943b285010ca568a611b175c8aca26030529c22a4f50a025495a7a847522ad1d48d252a1404bb1108d969b25c848ab5ea29a2295))
(b 114
(b 103
(k 0x149409751b5bc4705b4aa4a88bd41d68e1ac732250e23c544c8ea1d48121c95244993988711c29287469325b44cb41d52a1de0a8a9164548d4b4774150efb)
(k 0x43ae4972642e51a11b35a0a88a4c8f3a90e4ca84f5))
(k 0x1f65492a5ebd428afb5d88bbf5195696e8892a508e68d2329c88bab5ea399fa80a041429596a225ea4c9691b22c651ed763a92a3992699))))))
(b 178
(b 112
(b 132
(k 0x9d3f5012e491040ab4c68f0ad469ea48a1c4ecfe32a64952941fa636291a48932294817aa029b2064b5fa839137aa02ab)
(k 0x11d3d50337c13998c6e066fa65134048d040c550f21e76455033d5258ea2648840bd5bea50fd3d53131956a2831a5c9b0811f9f69d254a5266060fe2ec0cfd43c6f2adbec5))
(b 168
(k 0xa2ad60650a3a316679b145819bf8304c96d6a5280d6b71fc0d8b3b46c559423f63a9db3d0f)
(b 175
(b 117
(k 0x23d1b1e4951ae6791e31ccc4cd3981a373108f256066c9eb1307555e0625c8f27e1e7a85b62a9ac0cf13d6673b)
(k 0x12d3d496b650119e1498ac9c954c63680a26ab050c0e2a809eab50a7509be6ca668a82665950c547925606908a180899a44a9365eaa5))
(b 196
(b 159
(k 0x2d53652a2b030a581a5c2060635a1e2d4a54394f5b052a1d3581a3289ccc2064a4891e5ea069aa2ad9)
(b 167
(k 0x2b56b1546cd91394da6410ead40a365ab349091e455392553653a949aa8a4e49f264d91cd334aa2ac5)
(k 0x1193cced454a702e5e2d99c9da90c1c1be8743d9a5f96a9093e62826d8b452947543d1b485b2fd)))
(b 189
(k 0xd943d33035a86267aa530146ced23a6c8a11ad450ad35b64ab95bf41274a9a65625695509b2fb)
(b 91
(k 0x14ea2c3d3149d1d3b4f34842ad4e6cbec0ea8166a4216a9b29d320e4753b58a52c0c8e9ae8793544d290d94da5745818ad94e2fc4d351acd74cd0f7a99f57)
(k 0x6ca7ead2aca92d42b6067a99e6fc6c33e56fb08f81922a5)))))))
(b 130
(b 175
(b 117
(k 0x15324d2744d394dc774ed1b4cc4ce764bca14fcbd2551b7783aaf50789c0c2854a808d64a9c2949da9d9e27ecaca4a968da56a99153cd754d5333c4bd26a52bd6770f)
(k 0x11379a84bd2dd0146c385019992e37a369f3d4569ea3aa02348a9bbd1346d42b504ee669f2b48dc55392bb014849150854dde914549ca1f1b4dde62b70f3bd137a9faa5))
(b 169
(k 0x2425fcec21f3b819da799f6939dec54049f18a99a4e09f93b14bf7796a13eb5314ad4fe260935adacbb29e36e1)
(b 165
k0
(b 163
(k 0x295533ec1535a9aca5968a55d853a4dc31b)
(b 181
(k 0x7da55153b44ed0e9913b569825393ef504ede6b52461e2b51927d1b7db84bb27699a2a94a3627b354552546424667137a815a7950cb51581899cb4e149d4b4ad1b455f6a5)
(k 0x3160670983131534f8e162976a28e12441ed764ab1521514f59d9830f))))))
(b 112
(k 0x40cab44d0f4ec872351d2067ea94991ea83a36879e6d951c15a87294c52ae1edf08ec6e0e628ee829be52a26fb)
(b 124
(b 175
(k 0x49c14a72b41273abbd428e9229ba5682aaca3a6299a7682a5615577a852b24e4ec5)
(b 169
(k 0xc58da553349cfb14e242934e53337d1d4fdde9d96b28527474fb37c5592650d1d538db8412554ddd2f4752705)
(k 0x2eeab9f69ba57054650300d69366cb42ae4e2846526d26e18d8475526297a50a4cfb829befd)))
(b 100
(k 0x11b1cccd27cdf098c6d2d7e82ad4b1b4cc9f889e293049dc2fd37c998d80a17eaadc31b7d9e678d1c3da261229ba8afd445034ccf53c4788b69f499bf3b)
(b 162
k0
(b 94
(b 196
(k 0x40d3724c4f98a5ca6f0551cdf3cc46d7a6c9e63aa2a1e6a13d54a18d274ccbd51d8b1126e62a8a8e9e6a39b22874749c974de36fd0c546e4e398c55dd2751d294dcd946c366369f499bf07)
(k 0x9f41cc53f4509fa83b64774745092728556444876c94c13f0344e22789fa829cc1d6061f90e7eb7c27cf344d0170a5a78a0a08f33a94ab244508d647a66c5888ee93))
(k 0x9acadc296824d3ee13153b364b778c3d1318a5f92617e39ab4932a43655a9f70c1c4ce1e779b249933235011d53e3bd153f5012454a285473cc9f4e50f3652b4ed8b11)))))))))),
(b 130
(b 117
(b 159
(k 0x72ab4d14551d4951913347e7688a3b1b15c770d13c91f428e67dad440d5a809a28e92a788e24888ea447992a2ae3)
(b 157
(k 0x146951dc5502ead303558b4c0d495a95285087aae77adad69d95699a3a0b1ae91d01455510a3239dd3b95c642d5f624aa9464e58781f6a6b547535504914eda20d6b12ac833ed531f67744656e1)
(b 147
(k 0x16b070a9c6c778e9d691a22fb38d0f068dad531dd6a88a3a0a155a6ac71e53d494b8956a97180d73568ac4830eea92ac9aaaa6ea165701)
(b 145
(k 0x41c23277549625ac051f254a5525290aa4ea929c92a429990454292b695251f047368f2338e631ce55a0e6ad18d015280cf1b42b1c8f224811c45d1b48b28d5703)
(k 0x12b41c4450b011951b294954a53b088a149538a52108622084acd542408855153983a2b03)))))
(b 114
(k 0x70a564ca3681c74b744406f49535215c65aa84e570a225b903014550716a23c77475174ec832ada288bd50511e0fb4ca027aaccee338245eab3719c22769d2cc952156af1)
(b 119
(b 157
(k 0x24499384514d211c8b1ac6f819f6b12a41192e9f562d124c77)
(k 0x1628ba0ed129ce1037b8c28ae39a93291ac47741dc3012a4204792ccab2da2c9c6248f2b181a0e2c4448f268ab45909358a9c951ddea54819d5659b8ca52a41f48b58a9c7780b74b7))
(k 0xa53c43b9462b82056670bc517358f528c0467d51bc4de498789c2770b1c5dea0815991de26b8f83c6a63ba52959ad237dad4e3))))
(b 148
(b 165
(b 147
(b 113
(b 178
(k 0x28ac7565254d4a112bb0ada68a7a9c842db5257ad4451561cf971284d1b68b1aaf6d9ccb44090a5098ec5)
(k 0xa0c252f4dc26ad196a1e283574dcde408a0bd58a4cc4f16d268f085ab8c6bb9a29b95725aa8b4506db36462a1225e6f12d371750693896d5d091bcc539839cbd3554d26a1))
(k 0xd12c44eb6ca14953515ba8ac6aba6e9ca7b170791f4852349d2647168afc2a27d45d62106ab2fd42c710f54a6a9296250835a84856383ecd49920c45d5271214215529aa85a2c5))
(b 133
(b 179
(k 0x45d66b931cbd10a348fa4496e5993214240b454abf)
(k 0xa15ea15251941075b5f90a4e93163a5e62a9408b4194297afd4a9293a5598a10aab294a12dd8e26f310ea408cabf49d1d5ece43a57e90a828ea4a2951d516720a568afcab2f662b3))
(b 119
(k 0x1395ea4aa29631712d5955549632f11f5352848c942aea6235b74314a1296d24c5113c56625e7d1acbf28672e9)
(k 0x8f5fb4499374a9464b708723ce91cc935c98ab12f44c54a68842ba57e629523585fa146b151475ea97a9b195ecb46e9d2628a15f8d62ae5f9268f0755f9ac1d5b29cc5c155063aa857b11))))
(b 159
(b 179
(k 0x2a5bb3b4951d454db11740b440b3b2a047168afc22562204892a4d16e9b2c715f9593f8ea1e107774dceb9da4e544db3746cc955d4e41c3955156d95840a0da24aa732d4762ebd)
(b 186
(k 0x6daac4955a559a2c5515153a4b31b60afb465ae1479561ce2ebd)
(k 0x2c4a949545454db2fcb33a42672b88a8268a728b91792a2a2724aaaebf8eaf44298a6394681922549d2589665c8e90ed0f55c835f95110a5ecb50347442a0692b162eab)))
(b 157
(b 179
(k 0xbd235212e4d13749bc54126bd96a4224ca387ac42055217e9bc3d7a5898ee1)
(b 147
(k 0x13d454ab58cc55156d1555ea8a92d440d6bd96a4a1473711e35afe6b0f)
(k 0x96ad28543c4ae5aa2a1e589a2952dc5453a55a1e58a6a5bd24b30b790a6a969325e855b1cbd2ccac966b77482db6955a554943d8b03)))
(b 167
(k 0x204b9294b31e48caf51d3449908a4e92a272959a8aa52b1425a955e97259a525f8c72fd5611f5f3ac3ae2aa2adb2f2b29c8ea32966c4ced6e2e4b71395096e52afceb2ac4096ea292a55b1e6ae9)
(k 0x17b192ac9d294812a4b131cc54248a88ace43ae7287c64d17fa42dd2dd1d15f51956939d62fd512dd5f31cab49e42172eb2ad27948a8c7457d62418d675c845ea8b111399daae12e9)))))
(b 154
(b 108
(b 52
(k 0x13a42b84f5374bd2dc4d58a4e97a588ea939ea5bc0ca10909ad3a939725b89d2e49b22ceae9)
(k 0xb747c3a6c65092695a3e9d9ad230997498a4d9720b73a932e93c4e5384f58f8e6232db3942763270abe74a4ec52ddf677))
(b 188
(b 162
(k 0xbda29ea92c651540c28b895e96e92a42e51355bab291a52e91355e98a929625998e3b96ef1)
(k 0x2dc5b21c438f5a28b97091c1c31957d8a28a88a2b833c57a9a96e819d259a0c3d4c723235abe81b14b73a4b92b8495eac521d1e173512c4e92ccc7294b71ea50a06429d24591e3d4f170b148f33))
(b 164
(k 0x18aa911ebd274b131d031427089accc2a673194949d629665ea5add2dc276429998e5998a4c57a40d6ee9)
(k 0x3a4b9214a11dc1ddc250a6a8c90731c9aa326e9eac52cce59c92d2953531cb78eeaf9339ab16065b84798a23ac4b731dd33b))))
(b 178
(b 100
(b 165
(k 0x36ca1384419620e6ab50b1c81394a92dc8c94281a728e8d6419028f896a0c87204fb6c8fb2142a65d42ac67d9432b56c812d458e4a0e6f154ea25ab65c2bd)
(k 0x484b92d51d54cad72a06fb31cb74450941c1357db86568c839ac5215142f65ae16ca06f10f1489725996a409622141308c5b204d923d2703c5c32d959198ea06465116c9cd7af5))
(b 88
(b 188
(k 0x4658add3ece114570abe81a3258bc4629ba92855b15a2728e53c51d4453b4957af52222390e5994a588812fc37902629f6b1aa6bd2c5c301)
(k 0x54572f53ed032846889990ed1475ea7289ab1521394a53d6073b))
(b 82
(b 132
(k 0xf5174ad2dc40ca94e96e83a02c50f196a06a2aa29ca423a9c22b311152a2ab210361516a2e18081d6230150cad2adeabd)
(b 188
(k 0x466aee54952d444db424dd05eb85f63ed8a5bbc41bb196281d50aab5453b57c732057a5997ef51c25f95b55d6b62a725996e4398e2842d6e144a4678af51128ca52dcb323aa701)
(k 0x1f68ea065083edc250a3b6b4ed035e94a87)))
(k 0x404630c58190e2d9a33b2dc10ac54248f2b2568f8f1404f52da12277033d50139ad44094946503485e26e9c2315ea0b18c9c239ae48516a58b1cb72ce02d9))))
(b 184
(b 82
(b 157
(k 0xab88af4d14ecb746410798aadd249b1c36632b4a923ba0e9db144058a14e934ed7ae1)
(k 0x2bebbb745157a6e82ad7ad92ccc5839a25f9fee90572ad8a5b83ab645d1e4c710753b845747cff5e9a25997f01))
(b 94
(k 0xd949cab3847308cc9dba74bfd1d0bd8e9b29b932bb8ab26418d8ed993a3e0c76c9b51d49c0416d4e3b96b09)
(k 0x2ad475716d3b41c770b91dbed1f23e7d9d29397e68bfc36ce12c4c756e027888095d2731d269b8444f16c9ce127f810abd2ccc780abedb394558118b649d7cb72e62294ba43ea327091e6dbc5f6a7)))
(b 190
(b 157
(k 0x47c3d033147716a2054e47a4c2396ea315668853c04d945519384935e870cacd962a0c5bc832ae568fa66bf)
(b 169
(k 0x62b7421d7ee949d012c4e10e988a6a4996a3b95aa705ea9dd2405263984993e4e9b)
(k 0x119aba4ec526dbaff05bcdc8f7482b6324db144991f27455356e97f030bd49c9328dba35a6e5f8ee53829ce6bd314a31ac931dcbf07324d7a749625b98a99a3e2301)))
(b 114
k0
(b 94
(b 157
(k 0x1eb5f18a2f4c52d4e6688c7573a409163ba48f2dc934b4c64085ea9cb73150737133629c241833af4c55596b09)
(k 0x3d40c5559cd3724dea5ba0a8484257aab2ddd31110310355a2294ba4939ba32708e62ac31d5659ba5193861307))
(k 0x55af50317a11bc47891e63a4cb73fce94dc3c6067a86daaeab0abaadeaf14d4dd5e9fe830ab445077a855cd42de6655c44dd74a3a4cc1ad8e2d926d9384ab17b2ad7a70a0de309)))))))))⟩⟩,
⟨⟨(b 112
(b 95
(b 66
(b 155
(b 169
(k 0x13b07fafc9d0f0fc11bc0c9dd208618dcc188f224a769b19e7287a1491b7c4ee46a19d69ba1e77)
(k 0x1d31b474fd38d2323671a1e3b9bf2923c749c6849fe8790f4452342de223635afe1faddfb3b3ac4ed0a208aa9ea4a30dbea09ca87a0317))
(b 153
(b 191
(k 0x1234742126b119ef6d23d290e47d41c9d94ab49ef152128fa4e94a3685884d7e7652a1e91d04212479da527e94a3e95f7b91f57)
(k 0x1fea3424eb43d2746d414a447dfa94b94df035c7e767fa527da0e878eb9394149e3703))
(k 0x1014a50b495113ad0937c4294a2aa17031153f45592a2283adaaaa82859093dd072554942cfd98845d0a7ece606f1117809f68d91f46e06878abc8cf737d0328b1b43dfae5)))
(b 155
(b 93
(k 0x1073b8be35a8c0ef3b839e23aa1692a3a8d8d68ba0c8f0968b)
(b 75
(k 0x425fa4743c948d647b649b107458d641b7c33a558a8426763b8fd4f49e0e80a149da5291a121bf2349c57839c6e9)
(k 0x215e26b10f3b9164d8fe338be259073b21f1703bce5231fc1c46c3b419d63b8809264e8b88b9c6a3879be6f)))
(b 153
(b 72
(k 0x8ebfceb43caa90678a2275a0f1346c71a0e79a072720edf)
(k 0x4edfae51550b1063ba95030653b91603f4297d0b13983995060aea337cfb3594a991164d89d8fd1341845bec5337c7f1ac4ee129b037198ee259be44cdf2ba0e6275))
(b 149
(k 0x6f57481a1e6fcd43f11180a0e81a1e850df1deea2ba024ed06fd)
(k 0x2161e80cc51d085378eb110f792c2cdf0a54cc0c20a772345598a221a92a1d48523451a4a060ea7713b92b64854750140d0f7ea160d6772154142ca340d32f1)))))
(b 101
(b 165
(k 0x1fa47b948326c8b265071f50b2943e9ca8394a85)
(k 0x7ab747a9fe428ae0d64b1ec6f184573b87ac94e541db28f0dd719b27abcc3ce12988aa898fd9293937c0ba993fa1f253edea11e631ea991adba11ef737c7f2949526dcac3))
(b 98
(b 155
(k 0x6323c9522499125879c67ea2e818879ad1757e3a0d73b3660e72a044ca1e7489d95463264ee719be2363f26420f718d9fe7198d0ab7206429cb01)
(b 149
(k 0x40cfd0d948a3ca5083d14a4c3d13294ee28b033dd0f3f636444f745d1343c87a8afd6cadc3f56e948ca36a628994b01)
(k 0x813c53110a529322b831844a652974a1e7e8493c44d1850f3f6728542ca55b844de2852960303)))
(b 99
(k 0x46cc680a1ee50b731a0215d0172a1491)
(k 0x272f13fa1422c7f36820e0e358b27f22d0aed01e5d26fbb4e53656e468d948a024c8992e4425865c98c810636cb953d4c4dd1d40ff9398d6e08bae60663619e647932809b2ed42a6c95)))))
(b 110
(b 154
(b 167
(k 0x27ca145c9aa5666a0e8b9420474da148928495a2e8fa269d1fa4f4512750a7666ccc2153e4e8fa50c0427e767e942ef)
(k 0x9d2a4dd3a50b3d50113983a762770545d277e8829de02999dee51254567649d3383a2e13e4ec550145d119585153b154953322a93a5692c0542ed))
(b 148
(k 0x1869f23c932849d3b442cf1494dd4e8637a8f13a51d7689d43ca13bc633360695404749ea81abe8b9da16f033d66641898a74ed43d1749602a3)
(b 160
(k 0x1871f274632543351c1dd3afb1528d8ce2a547254fb40cee77a4d1711e2f70158ce718c474142875b299bcfb3ba36a3)
(b 178
(k 0xc69d13b3c89d33a0a8085d27c951e44718d869b28c3ca1e43d2a3a94251a028f)
(b 184
(b 82
(k 0xf6549425104a9dd3a7509d889fa50a0e8d878a0a779d9fe3f0e94e9fa789fe63085274ee958ae549ff01)
(k 0xf2ed284a92743b89e930513b8aea339413e6739a029b84f1dd0149a4e2394619833bb4e53c5012768488e739dcc69b))
(k 0x27485394b73d48f3343be062670913331c9d0576c1c40d2b4247e8ea3e1393cbb51f31a8efd0674987e31946f1))))))
(b 98
(b 101
(b 165
(k 0x5f42b95250899ad07729ea52889b5d2301518dcaf7989dc216622ab64e34f4ff)
(k 0x1ea7741c41dee88a2e759fe98a167e90746cd945d0f72b34788777a9ba839073d5b27fa3c3de8a6e89938d0f12b1fa164e6622a9dde27fa66d7))
(b 109
(b 155
(k 0x10117c9f45c6f2653b13b4d9bf1b43c8f0de93a5e9193275a764f8c647bfc207331bc9a0c7334291e41b8c88a3a31ad21ad074c9f6256eb38d07416022764723ce339e1e77)
(b 149
(b 132
(k 0x4ee73073ec5159a8893a52a1e1b481274a543e730309d8c7458ba3e91a3623e1efd089a15ee91a2f01)
(k 0x13e4d2763f37c85206889fa8b9be31a1e57def1b1ae0fcfd3dcc49ef0137e565727228a522760e928c6888275ef5b4ee1e25240954712946d2760277))
(k 0xd649525072b4fd17481184cd1544291e8393236906276853f5ae2566b41c0c6774ecedd62373b155c64ac993f4552745a622808238ee5da2a5a47d179ca150b78c0d3d)))
(b 155
(k 0x41c511044b0b475a4d0f03f239066c8ee9f09d3b91e71a3687a2e63)
(k 0x216145e299a1e839fa9d0f549ccd28a1e13ef5295ae4e8f73ace3274c703020d3e9d102cd0aed73dc7e246fd4ec7741d1146cc61ae9f1de1ee5))))
(b 96
(b 101
(k 0x30c931dce32743ca02830691e5262ea3c42cfd4ea02eb1114953178a027e83bc051b41d3b3bd0f72b5c7a8774ee72779c62a88bb96522a26ba62f13d50185892a0287bc4ef4f4691172bb95fa6b)
(b 109
(b 155
(k 0x9d13c4ed116b9ac8f38c35a563bbac4cd0f9d9c6859de4bc7f4463a13b83ccdd279)
(k 0x13a9d8aa6b13a2a9fa529e3034a507445014f441cca94a222731747d1b4151143d0103f758ee6ba1e47a75fae5))
(b 103
(b 155
(k 0x6b47cec9345c7f4148891e7593a71b0c1367f4a8f3270ef3f9d68292a1df1d4ad0f3c90ad7)
(k 0x85bfcf12144a8950d6b48aa2573b85a82479e42392a47a14a56e9e3033f424e7f4d93a4d49b23d0f8b8819ad07758fd14a4a90a3c9eb033edaee5))
(k 0xd73948f244eb4053138c9d))))
(b 94
(b 101
(b 149
(k 0xfd1dd2b45d134ccd93d44ecc661c4417622ef075cac5d3b9b301)
(k 0x3fcf323c52c044e831c45254c43d90b39618de13a956ca460d6fd4e4951de31a462e8a24cd24eef11b2186df1dd1118676499d6f5))
(b 109
(b 155
(k 0x3fc751b1d5094cd170797786b318de236e93ac442af2b20e7691a7284a2e77891c55171edbe37c14133159ca1681a4e37a66eb)
(b 149
(k 0x753c90a6cc1c2167230a024e94b031055a51b55e762571722f0546e8a80bf41854a3c91a1053bcecc33bc2e8f2d93a93b3bcd94cd0b11)
(k 0x1d4ee6cbf44e4553c8634450a8094a4c818e2245e72809d64ca5a852750b78c0d3d)))
(b 89
k0
(b 103
(b 155
(b 66
(k 0x1079ca546b0c388916398ce2e86fa4f074440b53b1d45cf33b24e99a468bbac8f)
(k 0x107759d4612747911c8f1ad230204d69d9d9d63ad1166a2e149779e5056b883c15174ccf14951d265863f06b2f8fe3b9d693))
(k 0x7537493524fd21475926334851849d24c5d1f932272851843bd1b6ba7679454c70308b9adfa99a5283a222566cc443b9b261a36fd3a9ea2230341d293d5de0abced2788b645064e8bc0cc6e5))
(k 0x1264ea144cc5d889d6e5)))))
(b 88
(k 0x18c18dca3484b3c8e6429daad1bc7b2444f24c99254a12222664ac45ca4893aa50c624a569e6632e8de4a9f63c8445ca693d4fb4993a10192c7cdd3f4e53bc8b9bd4716cd6a9)
(b 90
(k 0xeb395032149138c951ee75832bc4953d4fd404ee509c606a75bc4fd3dcdd38cf535aa4ed)
(k 0xea42bacf73a49913b4cc81818ee18cfb255ee16c31c0c2f8d6d91dc9975ab41d4914a92518cf52650175a94a1)))))))),
(b 125
(b 163
(b 102
(k 0x13b47c10f1546d0b41a6e65bdd0511b92abe94916839ee5a9fe33b5c24a918296e41b3c20cce4490e6789897cdf459febb)
(b 96
(k 0x38d473b1cd011ac48db682a4e80b3c39e0a8d9f64184320e939be3e9e4912163ed7)
(b 98
(k 0x4dd02419ae7ac7c4a6167fa4e7a9236fa367922c3de025b9768d9434d6766fa4e7a891c6cc53d5af25)
(k 0x5cbac6796a808bb939be9a85db9cdf33c6322c9da467ba527585da047967c956e9735c4ecb97b8103313bae47f24c8b20c977585ac7dae71843ae49724c7922c80a0c45add9ea5))))
(b 187
(b 130
(k 0x13b52843a44b75d8874946722d56f72d49309da36f792a0295892cec797f9bea327c1dd6a488aaa48ea498f2236df4dd313fd460799db9c1dd0e5aa3635c7d3f07)
(b 148
k0
(b 154
(k 0x9dc9527089a167708389bfcb541d46829626792eb7092a95318591701)
(b 160
(k 0x7789a3e65a8c97414b123f0104aa0d7ef32e43a92a29a263fc8719d767999e04aa46275142d1b47cb740506ab)
(k 0x39c94f33ec2248b55932bb26a5b8f279a02277273cc5320cdf678d6979491d4ff2c44c52245a924f54922d0aab25d01264b310e4193214e4e7dbcd7707)))))
(b 171
(b 160
(k 0x14af35fa0c9135c8b2c48396248aecb70106bf91c956e59a7a98a569726e89a0295972629ea8d9fe6ba2a9ea8cbba5e5466eab99e4968e6b9ea44d374ad47495230a532a8f3b35d06ab)
(b 154
(k 0x4d4494ee6da132341d271762390e359b68385dc9d6b131275c96a5dbfc2dc8e50dea44d1f4198a47cb75acec28f2593a12cf)
(k 0x849772527d454dc28ab78f879a76b136d494159e359133cd6d20d2351d5509189cc424556739e7495d813b46e931f414f29f1459da8cbb2acb13fdaf07)))
(b 191
(b 169
(k 0x24576678caab226caacd2735c246cf84a3e599ee315ae399cf49)
(k 0x404bb052c05b64a8cae33ed2f414d724e828a549e2a6b91f80bac2964a0a551c95ae598e64b88343d1b08952a8315415562b2a550602f7))
(b 183
(k 0x7984b3c80a128fa767ab8d474bcd70ff3ce7604fa1676d748cf3254cfa496693c1c08352a8c952cc971764aa36ab9d8087519dcbba1a0457292b73cc20d76529222f96eab89af2f7)
(k 0x24f13226176ab4962aa2bdc28c85514998f95659a2693c1cf3))))))
(b 113
(b 100
(b 175
(b 165
(k 0x227073dd2b4cce733d41)
(k 0x1073cd234ad1349c3a99e4fa4e6b8899af4983d3457e6293851d9af53cd274c6ba8903cb0d3b20c9f284490fb42df4aa19e98a8eb0c24f724af342e82166791b495225eb1d))
(b 169
(k 0x123aac2cb358427b0b3c99a4ccecfd1869399a48e02b083cc2cfd4c5616bc7c2568e559969184cb7d1d07585a768ea46796b99b49)
(k 0xa6c2c3d4c3899e61e6168f99a47e02f735c5066285a1292ac2be844b3561495ea80c743d69265aaa6b8d63d51d5b54d3ca02fd)))
(b 124
(k 0x18d129521cc32849903fc44fd21d42222fb3ad2ab522c669123ca025a9321311564b113ad0150a4c8328e938fb42622919c68ea167ea8641888a0e029f)
(b 148
(k 0x8eb34b3264a149cd70f559b0d010d6899fe85a1293a0241a7c2174d2c5112c888893cf5fa8744a1262a02ab)
(b 130
(k 0x21ca14f4793148920d0142cf522c9941c859254452ab53f4222c541a027f8a14050e58846e4a873fcf54ed12ab)
(b 154
(k 0x3164eb53d49120c41e6293a7c9906b4f9421ea9f2851280932c3)
(k 0x88a4c277257e84f46e2280aacb31e49925483a7c11349a0c6b2c501438be3f8cd5c91624c244d63f8e645a84c53d4996183ec7421e534388e2ba24c50678f8ae7fa02474b94450143a0d56f7))))))
(b 107
(b 165
(b 169
(k 0x93a173d4851158406540db5625093210eb13886331)
(k 0xa10acc2d7d4a64a89ac23ac891ac8329ccf38cbb23ab112510b6e627d4442530b2252192a26b0a22224a133cbb3ad25154991c529129388ca18932db98a94223316d9fa75a1755))
(b 133
(b 158
(k 0x88a62831294493283aec4ee228da4e10741ced2794a9c46e6e8ea0e93a769184bc8c772ec8394852a9d6941e22cf)
(k 0x12ebb3ace32d4a31dc930b5ad8551e54e2235541d9e4b9cc339c624a44a26752e4871cc9f5386707d9191288c94a541d9e44461224a7554e341d06ab))
(b 85
(b 185
(k 0x91a45592d266aa22771d44de7290bf89a3af50f54ed3161bad2713b50dee30d76758eb93bf45f4aeb3cf74a54a12e939e6cf2eceb3dccd4883aebb13514f349deb11)
(b 191
(k 0x52c44eb3dd1d24448aba8e99d3d055bdceb0e47d5569aaec4c0c69720ce78ea2a12622f3)
(b 197
(k 0x1133dc3dd86559fe4199e82977295450945447cf233a0a41956fd)
(k 0xfd0c3899fa55ca50933d4502ae53137a99e84c443d46215d75c4c55bf4fb414f7949e619ea68ca7bafaa51276faba8999a79bd433de6a6a46221f419e1d798f27ea463b49))))
(b 93
(k 0x30bdce32eccf0cf75977274a4494613accf3b8ca41d7671b0c24cee41a4621c6120c6b49576f3)
(b 77
(b 197
(k 0x30d22f73d48329d231f4bb33c1c6934894a7aa4afd0ee65906678a75da4707)
(k 0x1e707494a138c495fa7aa0e0e6a720de71112941e1630e227e8473dc6b1231133cfd41c134eec329e92085bdd23470a550c446529cbb92d34888d64a9626794e0cf30e225da4529929eb1d))
(k 0x19e7a92976b11253ea8433d2a718ce06191aacf3418d620d76911ea7ba527ea16798134ee9132c6d214a12947d20662252f72c414dee3b97635a52913d64a49))))))
(b 89
(b 185
(b 163
(b 109
(k 0x23a319d63c8f48f9760bb4bde4f25184bc2d4575894415ae5d8d65186a3a825c62c328dd65149f1aca31d4f349)
(k 0x12335c57e469aa8e072836b8d60faab5dc74eb04ed067b99ccf558e65c92e3b9d64f94635852c74c327c7d6bb143b9426793e5d9ae529e423a9f2edae7ba4e9d92e5099a4c53b2ecc322d5689))
(b 160
(b 171
(k 0x1295f4c50919650255d35112a25dc741d74f4b97e418949aceb5d956b7)
(b 187
(k 0x47d05535492654520a6198a5599abe8446ea555ba7a4ccec146b7a49867993275c4c4ee0aa88b1c153b6ba9ea19f71d)
(k 0x89aaef33144489a224463a79838d754d30c59124412651d98a94b71135ba62bcb3411b98a24813369aa2afa44d6e4c9514c63b49)))
(b 154
(k 0x88a62a53ed05111424ff4169abed24b709a987059da2220b351dcfb265232ed3189ca42558a9399e1dc7926586408b25d82a9dcc31474fcec25e0acf4a56f0b)
(b 175
(k 0x4a4ab2dc3ed86798ab2dcc39daec0ab294760a7aa92989e63ed3b4c4f34a54ad70e69babeb382254ac32dccd42d2384894ccd237d947524fb4a5e6cf)
(k 0xff13b505fea4a946b43ccd08d9875f0c3afa964fcee0a10552b0d6328cab14b98af22acedff29)))))
(b 85
(k 0x10530dfa529764a8e66699cab0bb3adfe8b05da958605721def8d55c4c1ae872ed053153d9489fa54cd4163a0cf52d04f7083559ce5dd7622f3)
(b 181
(k 0x48dee7ea0a0957fd25af4d2ec9bac2b4a9aa48bb535fa4d156528f73ecaa276a57991689c44798fa2ac672ec7b976f327c8b4aa26b1)
(k 0xb13cd2944ce314d52a1658a655d3f4754441f5fa0d6fd28d612ec951c9073f4bb1ad49269e60fd5d9c623aac771cc5d94683942d73ccea12a4f94252a6a671071322c2ed4a419ae35bce22c5))))
k0))))⟩,
⟨(b 173
(b 77
(b 169
(k 0x3045922471524834bceb1518ea5288ad2a4c7ccdcd419f338e96aa2a4e23aab51d3f4cc834e54977ddc92a265563e88a6aa7053a7e2761)
(b 209
(b 97
(k 0x9ac4ceb3bcc8c7428a2d368d297a3a1b4a720d1d52c4529)
(k 0x75d2420e26c8af28e966445354bcfa7e9ea6129429cdabc956b09523d55a608a7474fd52a045fca51f56988a9a6091120d513f566c883e9fb2530501a48bba0d4d51d234bec271))
(b 159
(k 0x1faa2c9d1d4e449e72d3ac275a9335)
(b 79
(k 0x17553448e1650d15174f5394bcfd5245118442e468b877e8e22293917ec944a8da539d6284ef42c42d9f75aa64a946f297a9335)
(b 99
(k 0x2a311535610ef889124aa168ea033530460a03153f425483a8a223b91253ac28a92947511585427e96953549474953f4e325)
(k 0x226ebacc5535254514a5111de41a843152a1ca2223a85a54a2254a329e6a42e2a10f1d50da48e8a72b42bac2954464a2c37d3f62a1064a9466a20391445355854269))))))
(b 101
(b 169
(k 0x2a238ac28da3e2cdd43bd0644a2645944304e244d144e63a89a047d9de559c64597632902b1)
(b 79
(k 0x1e67d9fa713acef0e4779e6a10af2d8fd5da3e739561defd38d068109f7da46979c6759deb1)
(b 99
(k 0x18ca2831dc2122c871fc5d1b43bd1d4191275a042c31560a4a4551271)
(k 0x1b4771fc1c4da8711d38a2a83020eb26d8eae2b0a04539623d8589c50e3ad021d72518d7d2050655053bed16578a738d1b79c64fd))))
(b 107
(b 79
(k 0x8f8a30752d4542c5911383aaa49a16612264aa8a203255151f2bcf34fa0e7112544d11809de79a841ed4e49a2275854ea30114efb3ad3e839deb1)
(k 0xee33a845905513e691843950897a7d1928c5511d26a021df55888aaa538a0e830e214e7b58b462a3252c4d20e33d1de3241a5453a5e759fa0d2a11c54a29e0e89))
(b 71
(b 97
(k 0xfa810f38e8fa52a027f0aa9c4f33ea0a7d9de096238a225528d24d44d404a7584930fb8cac4aa8b)
(b 105
(k 0x931f49f16c8929c671cc7b2ec438476664b09c870fc12d299996d2b539d6719de8b)
(b 81
(k 0x7d1067a9160968352a0e44abcc90f6419be93a26a7089bd5768f9ce226a721d06a3)
(k 0xa32b453a2493314a5052a2c692227d9a94429d1603983a2c7f4550b5691f44449d0b4595e798546eeaca2e2735464fa6109f24cfd41c894198a8a898c049b95e89d554a71))))
(k 0x28a0c598aa6a3ea94ab27c952f28aa32aa9842ad2a4f946711771fd563d4fd2ec7d254eb1d683578e61fa83154ef254eb51a0412aaf1f5264f946b1)))))
(b 179
(b 169
(b 95
(k 0x5dcec49dd655976cf38cb546c39ee294a9c7da3e719be8d89fa37291967688a2683)
(b 101
(k 0x13329cfb56d132d51b2d646c8b21e76e7)
(b 83
(k 0x15b16333a7e75ced012bd130834fb8c584c2589f693a22cf13e7dc6c525ceb695ead9c6516269da36a7)
(k 0x185250cfa08ee5f95e992d4ab444b128ca724c73830cdcaf5253d4950b4f9f48995e5592689))))
(b 165
(k 0x58b3c832940618eb3cee1352651a2214a50a97410c31141891c9d12555175051106d38c474fac4a299e41a84fab30919f511111a29ea75a5e9198b553883eb9c9f194bb2256285)
(b 162
(b 181
(b 188
(k 0x68a2c4a54258a7494adf25)
(k 0x94ccd2748d4e50e2c1e68799a0a5162691dad250b5a763ec5a4e13e8562d4924e4612641a7666cf116418fe094a75163f8f66720d765f8e74391320d4e5a9452852539cef4b))
(k 0xb2c8ca49d691a52bba22a7a17250a742a968da173513393845cac95c4e2e94853c9cad2554191a6a14189d562345))
(b 159
(k 0x4ec745549d53a4e2ab3b2c63b113451504f63a71aaa2b13)
(b 168
(k 0x4ed234f5294d4276aa30a4a5995258943110cf98a265a84dd6f41a7cb59dbac0c2839492b62a9656852c9461284932c5ce09d5d9c42764a612ac932c4a16796b1d)
(k 0x4fc8d13494cf236858aba173b4cd138ea469289fc4c6793e41a9662cece70e29aa7b1b88a2af3))))))
(b 185
(b 95
(b 169
(k 0xef4ecbb1c51b11b739f625a9c2a271bb9fa938938fa6a94ac224cab2eca79d87158a22cf0bbcdd2f77a6689a362c262c15394cd3547e7683)
(b 163
(k 0x11b5a49885a34a22a2a2b55077a58b2189064745920ce298a94c5)
(k 0xcf3bd4b43d1b4546784eeaa95a968388a6a8ba4624c9f514e746c27d06a53163b05106077a594a692ee94d5511105ccade62a8a94da63afb)))
(b 107
(b 82
(k 0x416169f14b6789db9d4b5145947e0a8d8a585c7420b3b7999e958aac15df11216a59ce50ddea994e9595f8dbf442d9e7789327e7707)
(b 96
(k 0x4d24ca12647b295072168ea227ea0e770798ea829513388877c450144eee7d853c04fd8f87dc05621fa7dc8d07446167d)
(k 0x9558c750b41cef0fa5592a4c946c501dd328daecf64989dc1cfb3f54e77b9c559323d81ed571d1f52a4494239893a767b1cd4e8394acf)))
(b 101
(b 169
(k 0xb31b5840b65f7794e7da36ad2c49fa369da3a2c33f46d4ee709dc2d054fdde5393b8d9f683)
(k 0x1de41c4422283aaa7e56a36222834754a5a8fb0522691a368b9d6fb14b155693ed2b1f50691a3656c2c20d0b46c822568346d4afd))
(k 0x1f67945489254833ac33dd64aa464fc2c7d0fa418992c49f4747911d3ba959f0101f4b2794f95ea5916859460ef490c45107920a56835292afd))))
(b 125
(b 177
(k 0x23ae782aecc1224ef42c5293e67aaa5aa528da16fd3ac4de2695a162565942d1b7ea76831de89a3a9da360ef134ee3e5a962f5)
(k 0xaa9eb3d4a535236679070b09f919be8ba4e8584093f4148d35899ce94c04418c258a3689aca4fa5273a8a1f6b1101419ce82a8a810cf809fa7d85a71aa90144d4513a8fa7a42af298a0489ac5eb1d))
(b 107
(b 169
(k 0x20d3e498ef371013c93a3b8fa57a224cc7c097514f956a29765a94e8dc4c0ee9f8989da0c7d224778f9628d841a7c9328c1ed3a3ca9dcf4903ca7dde2c288a7c89899628f93b3d)
(b 177
(k 0x7e942932ec711dc2827129d1a3cb3c890938894e29dfae7202b0a368f8ef47dfa758a0cf61683)
(b 165
(k 0x123674b12868a7d155491e56d584a51841dccf29dce0839ba8448e6e8ea923ba22b0a8a711863e51426683a08a2a7e3a29695a0d5b23622712c62755)
(k 0x7dc5c09f799f5624183ee26712848342d05a29cf11534eb1315568afd0855392aa29424144162220d3a4c9c482ac461316ab1d))))
(b 165
k0
(b 101
(b 169
(k 0x27f1341bbc4fd1614e44a151f584f223b3b29d3ae709f46e268aa3a75a1613f3b8f9fa7d96349)
(k 0xb198905054e36919f73d388c2f3aa943113ac5554538bf407dd153a8339c81176b12b461aa8aa50c74415ce75a922087ea244c622a4ac283528445de5396271bcd6147eab15))
(b 197
(b 169
(k 0x3f53b0eec5877b5a3620dde3196224d634a4539071b31676e727eb2a3a7789fbd50713)
(k 0x83798828a9de739631d0b209f105065dbccef33cc547eaa58c4447e3a4f9de41a5262a8afd22644c71254b13ec418e955515135dd352c622949faf5))
(k 0x11b8a94311205132c42aa778ea46a2c14eb28afd0aac4cb18e9faf5))))))))),
(b 147
(b 112
(b 158
(b 132
(k 0x117164911dd5349d113d4ad)
(k 0x99a2c22eab108a7a4e575296245c6c13d8a8491245a2e1252eb14a52c54f2264ee329c0fe124794a418334b89635c832950e53cec6ba2e1ae7b1ad179d896b508952a469b9f6b1aa6a19ce77))
(b 185
(b 132
(k 0x3d517425235250746d27)
(k 0x414fd46cab21d013ecb107d8da64db1168da76b522e849ce91a0a1ae45bf6364648351d0935e764ecf541d019396c405467d9ae1f6e70fd2a8fa4ea32c536c25efd73a9696212c54167677))
(b 149
(k 0x40bf5153d51113a7ec1c55c142056afb)
(k 0x5aa2cd75b527154fb05ac1e7a809f69d0fd3ba4e0aa813ec432ae928081ddb281375072c4fb294b54ec24629627a9ba719b2374a7204db4e87dbc6921bb01424b148cfb1f66cc1e6f19))))
(b 117
(b 148
(k 0x14984bc52753d23055d9612a7a468fbf41425d48e4b010634ba6613b8498c23e93274051728556f3)
(b 76
(k 0x828b2c2527176769b127739f60ba5aa8695c949d82b5c2b91e405094648f49d074d96b23)
(k 0x24afd20cd712b28c8524d06568fa22cab4797257024e5337c5d3720c63424184c62a8b616cbb3b4d946137298c69b28e4649895a4b01444f13cd3b43d076ba5c1fc7b508beb5)))
(b 110
(k 0x66bed2719a6c94e5a91e55ced010ab8d88926c83439096c9625a841b64b521d4f17125878ab3f6124950f4247753e02e3)
(k 0x9bc8cd739d1b0dd4054a669ca7a92248db29b079c8cfb58a0272a9c0eead839e280962509a26e9ceb538cab))))
(b 159
(b 162
(b 112
(k 0xcf4cca72d493c6d4b1dd25364f73fc539ce5a9eeb18ee6c9ff19)
(k 0xa3066c5cf35e85eac4d92d63292a9cab1dc6695655d452ae328dbdcff04cd9a93af63e7289921d574ce325591b798ff4ad574464acf))
(b 107
(b 185
(k 0xe355ccf2b4fd1fb3b444b12641ddb25894a7ea4e9d907405274caec7ba2e51aae88a76cd)
(k 0x10139ccf49ccd4f57f24e176d9276cd2d4a738d278fa56558dd45d3b34633373fc27ab15da3229d19344bb9da22f3))
(b 195
(b 113
(k 0x19e47a149515c9346c8ca3e49a7688b6493a2e29a02b51ee9d8ff23d3b36d0aab)
(k 0x9ac64d90e58c8f755a4e7f99eb93cc3961e929fe80a0eb513b8ca3e7ba2e47c2adfb3b3de4ac51e69bada7fac28f8a550dca3fce54dd458c8f743d3346d273fc2adfa4a94a8ccee4abb))
(b 206
(b 124
(k 0x10b1136ca63b846aba3f2718a55a0c73a329d866c94bd464ab49e3e93)
(k 0x19b272d41e666af68e6ca029320c8fa325599a18c8329d7ae31012ad72b3aae538cd404b13145eaad2623cc124acd2ad0122d46f7))
(b 85
(b 113
(k 0x1173dcbaab24c319824992ab13644ee3e7ea028782dc9d1f8b94e7b9fecd)
(k 0x10e813649ba4e9daac1dd46c110246c49546939e68c9742aa055624afd3fd0f45d1552aec5da4a60ac4146dd5d8ee3594e299198b92658ad44edca5a96260a7acd))
(b 239
(b 186
(k 0xa710a94aec770ff2c499295760c73b38d334058a8f0f35da223ba2ec11fe0c655bce7699a5696a2273a3e809cacf)
(k 0xcf3dd3b2ac8f10f47a3eaf91f464ab7b843d8a8f2ae76a33cc4ede65591e3bd1c495ee55a8e71a7611b9eaed3b7991f4ecf34ac5d69696abaa2bde3337232589167997a409194056a12aa323d5717))
(b 196
(k 0x26d568bc955139424afd8f9ce7fa568bc9c2f54e8ba4af312551a1ea297a8b9e719)
(k 0x12547ca351c7b9272b4fc404b922c29aad637ba8f3746cf324a9ba324fe3f17060ac54e39d1f394f36789ed5d1951dc727))))))))
(b 149
(b 123
(b 162
(k 0x55cad1b2d48da664ca9cd715782a424a89555932cf)
(k 0x4b927513c51735d1b3cc4ee7279a7e90a668dc1cb510612641a1d4528d639d956112bd53cf748e5a4b5275a5398fbf42ad064d95a4984b24c772dd9e8d96b05))
(b 99
(k 0x7b9dc8335c9b0874090f414fb3b8aeb93ccab2d421f3b9c91782a5a8a8102a33761f394b48dc55ee0ee8718ce743d217e86321cd9296772d5f6bb)
(k 0x828b933c2759e56972b54b53b7e9ba32a932117610abb195152f5561771b41515374d75ace51907da0a79b3cd75a9ee5587bb6531524854641e7076ca0a236d97d9af395da64c1)))
(b 157
(b 117
(b 179
(k 0x1014cc406468bb64f71575d9ce7ba66cf092bed01919ee770ee147574b565496029fa66b1cac0bdb4ce6123cd3945d4987a673b)
(b 195
(k 0x404fb7919e209a245d848a9e66ea021f57b310778fa76b492211167c8c446d287cede7491fa202cf2ac654ecfa519b26692b25)
(k 0x14591a7628af33353f52cfb47d25b4a57494b50122a7d88580a2220279c8d334eed331161b48a2bcc3cd2260da505a4a5696a6217a7d8082ee027d2464afd)))
(b 123
(b 124
(k 0x4ee13494f4a75552d0935e8ee88c7d2b0b1a79fa9c9032506b1bc9318c995e83bc7d024249318cfb2056319)
(k 0x204c14e4fb2ccf306b53af492ab4b5164b113b1557a40a562a3112064a21f3b50d334acfb45cf72b632b9))
(b 105
(k 0xa8b05e6559724e9af494b4526a28aa5a4a951405052d4d7b4cc4a499e2233d2cdce5c96a95a5a7dc845e93a7397242549584fb6657121e7db3ce7a89320c6cf374b915188ad273af60319)
(k 0xd2cf3642cd9e6ba2eb51155c92216f150fd8aaed2d4659e465156c88baed3b0fd8091649a76cf5aa04809829693a13d5aa92f390a4a212c12accf077678fab59c830a5acf2f4c12b4e73763299))))
(b 123
k0
(b 145
(b 165
(k 0x9ca14b30b55daaeb490e34a22117232cd6331294959232ed3a218aa9ba223fd0533cb5445e6445052ec8b58d6f364e749c3fec693c7d7b19)
(b 117
(b 195
(k 0x35d1983a22e747c2ae925e8c65264e29307464215764a98ca56b8f2ff1075d96a828c68d949445054b8fa16a992ac9318e76f3)
(k 0x1493fc52a9247c44f70ab43ed282905a2a7e95a67190cf88833e931549dfe739ee82882b3cf728cd78cd3c3294a7fa0a98851692a8a66f355d058c9ef23))
(b 99
(k 0x10f39c0bb559af498aa322931935e7260bfd21139454c12d59e909272c515093c8e932126576f3)
(b 105
(k 0x149067acde67f91291cc4bd065a48aa5ec4412383b0529255e7210bd838b1b3ca738c93276b5798305b6f33fcf74140cf55bfe4e829ef4902d677454cde618dfe55a0a43af6a319)
(k 0x1666c96a5c9831516a94a625e98259a322ecd9464f745d0528c9335c24abb39d1983ad67299)))))
(k 0x17690b3c33d3a9c976689568cad4c118213aab4844ea1e4396a559a28cd95021575d2ee4a1feb933c2cbce2aa5)))))))⟩⟩⟩,
⟨⟨⟨(b 165
(b 154
(b 186
(k 0x4cdea5ba8ca116a4982ddf68b495331e50351a5222c2aa847940d254bb142d66e95996589fe99ae40f2b7238fa3b87d65a4a5544940c79495429f)
(k 0x125515030a11a4c3be9ea5bc55094a5191358481a5429bdf62aaa9059282a9dc8d28c89344998ccc51703cb153545e469299f0b))
(b 178
(k 0x13f1425d96e4f8aa9754763097386c6629f6aacac102a371a56508ce6790e6194e4f85392e4591235d8cbb58ccc27ab1679969aa6f0b2567096253aa62e2b0add2912ef529c8754d765cc9d05)
(b 148
(k 0x26f1d3fd0b16e3cc8d2708eb156e7aa528caec94932629020494d73ab6aab310d230a32aa8925c93e62c752750a16e10cf85a6e84a1e8ca4e2842ad26cf3d5711acf322d0b8e82edf49346652b1)
(k 0xc53844ad8a738f25aa8c8724ca727c2aa611544970a6aa112528d423ca5e6b9125b99653862c74b749ccb5dbf4b1))))
(b 125
(b 181
(b 130
(k 0x20495244fd455033fc4cc8e7f906a30f5245fe5aa528baec568ad2ec835196e4492610287558819e53e4a9233b)
(b 148
(k 0x16251a4e45a06a1a0428dfa81adc08b8dac48326576f3)
(b 178
(b 112
(k 0x10f6722ce7067559e62926393a869a9155a4e1594f52aab4a6ef34d5171b16a319465b9964188b112631fccb0913099d573b)
(k 0xbeab2dc9f464102875596f3b3cc225564a962122b121d5a12b0b3ee6acf))
(k 0xab2dc811155b9023e8cf2b48b4d5271e46748aed19))))
(b 193
(b 178
(k 0x9dc151937d2927c9ba63033cd2719e93a36fb0ab4891a409625b9764184bd8d3b13b6ba7e6e0915de44a4906b727e370b)
(k 0x13b8cc2419f05918e3020d57519daed058da32112412044ddae67a5279a44698abf50342c2e676459fe67a4e2ec912e4cf22c978aa0613b48a8c6b2b51911982b3e16eb))
(b 154
(k 0x29a7722cb90eead028e9b373f50256933190a356902599124892645b5c16aad9392e9d99eb7)
(b 178
(k 0x5daad0526e95845aecad8da0a4f9af0b0a39599edf045adce15cca325e366ba572738c3d5169382f92265aec5caaa7aa0d5610ead2ecb56b818e36bb32d3f2b49f2d56f3b)
(k 0x35d57051aca348c938b7244839d8d667aecc117694a8a989de204a350d2735c932e676e3)))))
(b 121
(b 181
(b 112
(k 0x91358faa329c3c9324a922f301ad8afd42cfb5191258932b71127a8ce62840c5c7d0fa4497522ab)
(b 100
(b 196
(k 0xfd4250b1555f1060f8e6afadcf511b8baac2e90285a364fc9c39bcc9304b7fa7e7983c91c352549985926d7)
(k 0x5b95d171702ae368b19c7f1cce78b9423cac416f178d8aa9fa174914550a168d9eb11))
(b 130
(k 0x674448720ca11fc89222458a291d173c9664490a489427da7c4ce1e959ce3b8a491ca14a5fe0872a8e64193ead2666b254205ce419de76a3)
(k 0x276797e96e3e811d16a314343cee2e79a0c4f88dcd51749d464999a798f321c8b5244a9122171745ac4c524c46e063092240a8d56e3))))
(b 185
(b 178
(k 0x256ab27cf504594647939071b16e75976819e66b84fb15ea4ccec1033b5b9ea9faa22a8ba7d932a7)
(b 154
(k 0x774d4ae9323fd3b3658a7aa8c7da0a6c9fe9f2ec1f72b4f906568fe458ae4c976b7)
(k 0x15f6ba76910a75d905454fb5193eb709dad35d3c98a315232ed221fe9db5cbb7a89d9069f2acbb3fc85a9d6e50c4499)))
(b 109
(k 0x2ec92ab03aaed0a08b91c6b4ec927545a9ceb03abac992247324a7c2ac81569322c93e41862aeca720d0aa30358aaeb4f9560553faad7691)
(k 0x5751279a9a11641629335517651932539d6116892eca32ac9259bd422d4e4f95a588d675932509a4409561ae24902a32ed8a5508baece322556519d615d62c44871549da7aa3265ae0895daade691))))
(b 117
(b 185
(b 154
(k 0x50d2f8592e91a33053f51140cf54cd173fc534fd959fe1fb1950976a9a2f2717d2a9029197248912264f551c89618829ad33264835b845b0ca32d5af3b)
(b 178
(k 0xa315c672e4970799e67655b3d2730c9d9565193b5a98682b5c4edea8c8519e489234830f297265295b8338fe418aeab25d22bb)
(k 0x444611e40473ca2c97204ab234995b9ea23a9dbf49726522bb0835d830d75493f6228cb3c550f24c9c24aa56a49223cc26479309224abfc9f9d9420799dab49527691234a188848aed05465fad7)))
(b 177
(b 154
(b 186
(k 0xe6b50575696a8b214bb1ec9110299976a308e3ba7c7ea7681823ad6564f9ea71a6697)
(k 0x117897da072b4252f09791a326b9fe61c2c22e4656835a7c2db0330aaa48a5d6e12f031d4770ee932e4610d6ac8eea3a2c9161848a7ca32d5af3b))
(b 112
(b 89
(k 0x9a9704d339e64587b19c831fe52ab264d9)
(b 98
(k 0x6b9043ee067f9c691a52b73d51913b8ba5255)
(k 0xb198c83049108c233c4135d233fcf5464c65a8aa6ca2c770615b861030adcf58b9fe63071448ea2aca516ab018cff175b9ea8c8829905562e3131a327996a1b4449026f9e661135291556e97)))
(k 0x1ae7ea45192dd3f2e52f06117556208e24f91a6b9260316196e6b15527cd6490c367916612ad5a50842a0c7125c9f2852311055a2e2e2ad49204774dc9f718209234922c81cecb51ddaea3)))
(b 89
(k 0x3f5431e4e330c2ee2e9bc9c3f4f28890f3fe92d722213b41984975d982499ae3592a4c942f3)
(k 0x176973f4932149928c2b5e6519331922e3c92e099359b46130455214975d80ef3b7f9c68b90635d551915546812541e7191a5c22b4aa5b9faa1))))
(b 154
(k 0x1497dca53740c4adf69f25c0ff034f946244c3408975acec20b254ec9145d2f6789733c9156c1ad3e51cee6f0b)
(b 175
(b 89
(k 0x33de71b37d253bd3b0cfa4a6b0b)
(b 83
(k 0x9499e8bad45da526f94e9e9594a51733d3baac6d3f)
(b 65
(k 0x1fa519d4a125d3504cd76754592ead)
(k 0xfb20ab45193e711a4a1097568ea4f9169fb0ab0a520c9426d08bc6d1622d1b4a46b4f92e129538e27f28c9d96a85a7e9291a8b5683aa2c6925c1cd628d2859e49))))
(b 112
(b 187
(k 0x46d3b4745537d25)
(k 0x2aa0445e76919fb1b214fb27667aa248e36af96a489f633c93a6eafa0b1b134b53ee2f8109d9b49133d022127ecee365a9f658d3b544b542cfb2ca645655ce3ac4845aae76c6c6e2f55))
(k 0x25cfd1ac4ecc6a9a364884bc244314ca72168b2fdc694ac4d703ee4ea725cb58ba5e9d83fd031d2d5ae3b881ced0b45dc6a3)))))))),
(b 102
(b 130
(b 159
(b 84
(k 0x1b4ea1d4748114983a3a8b9fb6b15a4088ea1a6611d12418fa37043749260874940a168f)
(k 0x45d1d41d1156cf71062c91e408f645878c7d1d3dd134b517204cf3b4cc44d1541d668598e88bbc4b60e07583a9c712247d3dd622173d639ca0b33d396231b))
(b 145
(k 0x2163e3e93349414f1021e373b415d22ec0cb308dc8d628290f0b)
(b 153
(k 0x1d60f374cd2b3f4223373f49153a562baa723277050a1818206d6c0d249948d1d23e9ec2e0f1b)
(k 0x1031157ba0e8e92d7ea1c3de2b1122216409f3b3aa9c6f25a47a1648a1c9da2658a168891e679bbc505))))
(b 100
(b 160
(k 0x222f12c5153a83ac4c10afb89a1656a2ea3a36597a9321ea85bc4e5454fd40db42b6423ec931118e9b445205eb5f)
(b 184
(b 163
(k 0x26e9dc451542c8110b3ab6cad1024889ec1cdba295a78a16e1)
(k 0x21683a4a72b8428b11a49668aa728da1e8593121498a8a2eaa34946c3ace42a24f9ba3f0b83ba4484ea0b36d749029685d9c808e9f4d6a681709ba4440eb11a4aae8f9b73762e16f1))
(b 196
(b 159
(k 0x23a1d11596a06545e24ca926d112889e28eaf68d8b3224f12b42e9d23991249a16da5922e83a3a5696205d9eb84b34e5e281)
(k 0x3751b819454253928f1b49e0e87ba410f74d44e1368b221f493850940bc4409d28aa3aa29b6fd))
(b 178
(k 0xe540b8458d1385a8ea59c2c592da9bc4dd41c3c616969ca8e896bc4e52251d4953949e26f540c0b36d42d59475eb1b)
(k 0x7aba436e12a68faf1394445d240843a3e16fd222059bda4ee90694d8b2f527ae1839b71b)))))
(b 160
(b 88
(k 0xb110b88a7644bd4ad40cfd39440a2a85b6cdd0fb375e22055a4487da1640bc493102ad225ea87)
(k 0x12d89a0e819d4fd42cdd0879692685bd4a3c6c4089e0b87ea046f3d45d2399a8583abd4c736cfd234cd42ca92b889c2cfd2151f3350533854902f5234653342baf544885bd52d335e256c4d0e83))
(b 94
(b 196
(k 0x2043711c205fa7887654a1c630f177a448f040bc5c2ad1114dcfd2451b748425e29346dc25899a67027a4dde58a3a74a366885d1b4d12c4ce344932a4890897ea050ef5)
(k 0x9f21dfb2b081224d195bd4dd41c23a223398e43c6d034141fa9f46c8e3f51b33c8cef))
(b 88
(b 156
k0
(k 0x409ea874cc1c243cdde2a9a12a28709bc8142c42e22877a95b2b04f7ea162b842e0f3720517122e155ce543d2d47c3968a88bf5096cc8c4b5232b5e26ea126d848e6e96912e13a5fa10e817aa073b))
(b 184
(k 0x23c2d1f0dc5719d3b395053742160e9da3619d1b828ae8f89cc1cfb424fd3c50b63ba440a5a7da1282a16889072050b15d4b4ede2e1)
(k 0x28b2b4ed6142c95ad6899baa5843a067699bc55340d1b0571bc81958449750b6c875184892050e1cb1121e36f5)))))))
(b 96
(b 124
(b 109
k0
(b 147
(k 0x24a7ac444d6468fa2e1339a9ad235de1ef146cef11f4993a68823ea71f959f68b88aa4d0b1d55f1947309b8f9068149cfb91bf49289abed3791a7ab69de26d239392746d233c68707)
(k 0x99a126e92183a1e40a06e936c20f433a911566a281a1e9abc43bd433983ac44f147a6af50fb399e2778d63193a2a3473a4fb3bd1f0b)))
(b 100
(b 184
(k 0x1cd2a9aa3d624096ef1394fd0479468a5890b0552c51e28a835ba63112552d3a93287a3e4eba4db01065578a3c4f52a54a8a4ec1d0ba889343cfb42d1b9a884bf64ee1)
(k 0x3852711e849ba1c351789f66d870c250b49dfb2b04f66ae183c6c236e744c738389ac1d0b4ace77890f39dfb2f0e778932409ca8d895c2c73205ea7e9352052754d1346dc317))
(b 88
(b 132
(b 184
(k 0x1455b8760f11424ea28ba4f14b481093318ea952640733ac1dd21114a9cc4b78ac4b1a1e738932052d5150b7ea12e1)
(k 0x83b850b444dd40c43e6695abe43a865bbc4087a1d252d789ca99835d0d114cc894b5ea81822686fd3d44b4b40e6173790285a6625bc5c317))
(k 0x10b83c4c7d9ea2bf2354d473d53536d0903d6a3177ea128792685bc4fb709d32b12da8a1e4de16899ca589511bd4739e0e8ea06ef))
(k 0x10ba1cad1b0992052d789ea1534ebc50770b643c5028d814574c1c8988adc9d0fd41d02e16ca0b233bc3be0e44870ac54349cfd48d023996e9b))))
(b 100
(b 105
(b 130
(k 0x9985ba48743cb30ea0db5d485ba4aa1696a3b0310b73a5689bc43c61e88a0e8ea1673a2e0b3a3c1d354451d45e36f5)
(k 0xe909cf539c3ab641ea733ed2a87073a060e819b2095499cc8719439e7a3095a8178a362f71f1ccfb39d1b45deb3509133e0e709b66e9ce0e6e945d07476062263d9cc9b24deb27))
(b 81
(k 0x24ee922ef54b47a9ce9da1e56a2e91bf413987cedea74a169696ef122e27a7ec8d1744d1b83a1293a2a1eb2b48de2e1)
(k 0x48c2475174847dcf07709ea8f039cae2e89a4e498ba1e29d749f6870732a66a749c24ea64b7)))
(b 132
k0
(b 60
k0
(b 94
(b 123
(k 0x77c453b45d132cc4ecc6439ae21dfae9384e508999d6241a1691a2e12b37aa4812470b40d9ef1)
(b 159
(k 0x11713c24f0767a768119c205e270966859528f031cecce59a164788e46d113c5de46d0ed7)
(k 0x15123c1d0b23d030d783893c2ccf8191edd043c1dae979076e9669191e48893c1d9ee91de3784aa74d742cce56845e16e74388f4ed093bd332752b47d9ef1)))
(k 0x1adc24a90e811bc135c29d12b7892a74a0639d2385843d02f13ec2cc1c9570a3c084cccfb2cba4a9888439ac2666b2051e1f8de3e90eb1789cacd)))))))⟩,
⟨(b 96
(b 125
(b 87
(k 0x12347af4951dd172763ba0cb53745993b48cff5e9ba5aa6c28271599bad7)
(b 91
(k 0x17321ada76599dc8f1b411d7e8bc8c3997acf17a419569b06d38962d7)
(k 0x3890647a462eaf45e91e678435157e9ba6d20d366ba945c4dd98813727529b47735dfa8e83ccba5eb3c2f646789ae6ea3c202bd36a6e82b3)))
(b 113
(b 104
(k 0x3cd2ae306d389d6cf2ac24de67ea3e56d1f2ae2ea391f75a6c7e90e75855ec71371a3683)
(b 174
(k 0x24c4692a328d656b3c3c65ebba8e7f892ab4713751171a3c21a6d2b4b65dc5d404ad49a22a7)
(b 188
(b 83
(k 0x33c1f6a3adf41918ff1ce5e8f45c18cc26e9269b1177da8e239564da9c950f13094ec499ea39ba282f13a9117e8a0bc67683)
(k 0x7953d1ce31ad0112739a6c2028d8f9f60a3d84c32337527444da8f08d47a0283202246fd3ece347a2e328dd3fc404dafd4d8369cd4e56888bf46538d194d53b2b50669))
(k 0x1d646b3c3fcda40a6cf307d9cc518ca6a3c90279a9c3fe32830ad308469e31f9d9f6929fa88919495414c51124e8d7fa3c49dc698a3ea1951465313ce768d8a723c831949526cad445fe85))))
(b 117
(b 103
(k 0x1476ea6a8395f190eb589670d444790759f52b41d668795f2523aa091da295e528f29691d50d191260e0f2511864aed)
(b 79
(k 0x1e73d404ff4ad132bc8795e9ecc44ae0258a3a15edd30c644d60215e8e8d35158c341d6af4c52243d47474eb35d2b4456725)
(k 0x914792a41acc6ea1411eed428f24191d515072bc833756711093528ee119a0a22b34786eacc8b4ec814188cc1c6b8e6b13752a6d)))
(b 107
(b 124
(b 104
(k 0x4447d15c5062e41c04f351ceb10a5595a3586b18cdd3e846a56632466b12c77388388c30546d06d7)
(k 0x2151d0c241a1e958611dd2b43c87370693f511959474463a75c9451d628aa4a106e350c30a226bcee3af3))
(k 0x15e80c5c89a761257da3e23cae468f3cc4adfe55ada5bc838090f79b8c91a1ea3a86b5a0a4ba760951f6467e9bb255154145656d7))
(b 103
(k 0x15eed35c731022d88172a4a6ba32246ed3ad5e07995bb4eb4151f3fd133ccaf0a758b950ac90852660e246ed38cf213795bb438cca41c64e5309babf)
(k 0x75c15232e48533c911c64a838ce32b51d3b4783c9a5aebf0fa0fa88a149b64ac499))))))
(b 91
(b 125
(b 87
(k 0xbf3748113b33d4abd11e67936729aeb1)
(b 71
(k 0x17e6ea6a93841a3d7a6793679a94d7264b3075cd64e799aeb1)
(k 0x43a44dd2fd252accf26412ec975ac4b335c4d6464099e589ae929ba17a9aa949b2644dac4b32464daac5fb5c7b21047a457e5e9665c9d63b9ba679ae5d)))
(b 113
(k 0x29c15d7e629924d94e2ea14a52d48d08ba3856b3ca726c5d399064091a2fca52351e79a4c1e6838b841bcdc66e99e0c932c648f49dd6af)
(b 117
(k 0x92a45411253fc7730507376a2b35c4959baa696292cc5613b42628f48a0e59a329a8f33b56150531589ba6d0a2a6a83a16321464a5051d49450e3a8cc1ddaad)
(b 115
(b 155
(k 0x86cd5274dd4523cd71028341c40ae45891e40847c8ce31dd4a6496a91)
(k 0x78abd0f4d4f302c49a5b0f662468c248cc9048ea291478e2a5234932d4d70d279ac4db0d16a1f46d2356283b9423caf589266e91a4c96ab3))
(b 107
(k 0x35c0bb4130872469baab26423aab3acfa478e6136f3939fe46ac4770a8c8d1e48c831de32b69e649461244b1374f371830c95aebf)
(b 105
(k 0xff328e693ae4af2ac8d076aad3d11cff25dc6185ae7291abf0ad8e8329569135d5ec9)
(k 0xd75fa32dd0b940bb52507733d5e6ea4a0ee97a3cf35f9c69139406157922ed5a8da42830a46ed395250474790655a44d75f9ba2472b4951908ea05da851028cabd92ad)))))))
(b 103
(b 113
(k 0x2fc4ac76418ae2f8ab3cd4e6ea14eb14e75a4c44dc695a46af)
(b 155
(k 0xab45c5b3ac15f3548962309324996ac10ab488c647aec4be5683a1e12b9ad0522588b7cad452c63abf057c650f4090a247851e60e9294ac5)
(k 0x79afc2fd5e8e9565a82bd02a50fac52d4da6797696840a9cb12d4bb2ac41afd230d2142bcc25897e6e88eac475144a5374cf162309ba39902c542a4b191565f962609e621f3b51caf5d9d6e5)))
(b 115
(b 125
(k 0x4dad4a3264489d65e93b418eb6e9aea5)
(b 173
(k 0x91484933fce309151a46478792ed4f0f0a54d9467d9064b96a14a792048d20d4e12eb16bcaca3a264ad4749dc611f472ec973ae466ba0aaf)
(k 0x2ed2b1dd4724ceb3cc49dd679abc579925a92652af51d184790b16b9e62469da3d22e52561dc4720cbb0a7919d646a8f4538d2233a1e256914451d2958aed)))
(b 99
(k 0x1b4cf29c2bd4e3b9a2c923c25e912c4dd4789da44d7374e341afc928da3e9bac51fa979d6719366782dc3c932bd4e4682bcaca733ce32bd06bd)
(k 0x5daac852026490a5f8c9434b53e891515374a475344d747423e528537576b133c57a22214b51236790a75abc8e922b13eb1420d565895e6299e4d841a76919c66e8beab15e9b24ceb33d1abd)))))),
(b 179
(b 82
(b 196
(k 0x95d1cad414b7cd417aa52a5724b830aa47f4d53e650875c916689524b89764a048ba7e84a8eb8a6aa2935049c1d6bd49de0a51d1538d2551464e67357f9ea9d)
(b 176
(k 0x146772b4892bcc92d6a7a6a97a6695a9c99aae92a5eff2c69ca8aa8a16e3)
(k 0x1078bb4ccf0a7cfd43b58cf42d314dceeb1c14b1a129fa1697a3e99b8d2513586a8a29e8eb8e02928b4a5d4558c1868e55e6a92c75f72b12969a92858b95e93e28e99cc52f45a4aff)))
(b 103
(b 67
(k 0x72a77074d472253154d489a764f92f0730d84184a983a2a9ace42770b72a265eac49d9ca9397a89a1725)
(k 0x850c23490ac49454490b9296d39107938c285a5c28a895497a1e8a20eee544c9322c1de2685abd392da042f5f60a726af4612c46d214b623ae54ba7273))
(b 124
(b 164
(k 0x112b524c772cc0fe35994735ea7ca709dad5273ed25514ee26b311cd3e53a749d8b624e4342c8516e8e8b)
(b 186
(k 0x13b0939992e7aa1a2569f7ddad0b13e86a669dd1c24d0d4050b3286324d0d42d2ee3)
(k 0x27e3ee34ec9da162260aa39ea7dda44cd05839ea80871c7e167d9841634ecee3e959477da022fa975152541d0b4d4a7bee0a77)))
(b 100
(k 0x22c593fd634ace31235e9fe2b9168093a23a7c7f90289a7684a168083bbfd13398ae28e7318477225012dae422ce34cd2e89a76f5)
(b 85
(k 0x12b127459a65aa6af5324ff44d3b13a459354b9fe49b142764396cb52f8a613a87284af1fc8e2a4239429d494af394eeb90d64396a4ba7612e9d3b862ced13294fb101a8a1a7a94a62cac8e9f)
(b 97
(k 0x12b05aa4c7b4d48b25d3ac538c2f9fe238fe1edc61fe9d414fb495134d4e53bae48712e7f8958da6523a7671913394ee9f)
(k 0x4b985472d4ff0972b8be2996b230479284ed45474ed3983a4608eb928c99bfe6a7a9944fa6a5e962949ea86a8ae304f8c3614de0e9aa52a289d629a2869ea77)))))))
(b 165
(b 173
(k 0x932bca327c77285830a497b4d4a64e95a2e9ba86fb13f4bdfea1a0a95942830a14ae4e9aa6285a9629479554af4964682a5d1f)
(k 0x20e2c3358f9ea9bc9d0942c4a5fed148c275098aa3a4d427ed6949a32b2cd4b4ce3e919230837fa4644c7d093d57b3120a44b1e414834cca7226b295898c7ca54747d41d0b9a8a73164725))
(b 95
(b 169
(b 185
(k 0xefba91ca713b5a9fe2f8eeb907b14d122f8d63bb14a3a7699a728e841939f6cf1439ca6634cfb3166a44ea283)
(k 0x107352cd1d4256d01069f5ec7e761528329cb51de268ed25272664f96a3ba3e5392e097a1aa299cecef6793345c43c4cef45506e5))
(k 0x13145e4a84bf4fb49d2347d350a2d4626679fa106b928692b3cc582a6e8f8aaa0e127ac74ff01de7747585fe7a92e72852c2494a6292bfc44b94f5418a2afa94bfe4e08340b94a53d66b15))
(b 186
(b 173
(b 81
(k 0xcf0fabca7284e51264590ea90cf4994653c7d8114e4395264946a1bec439164996c3d5433beb2b594d918af7199e97)
(b 67
(k 0x3d926af2845ea7c30ea377c7c5e9265190e58bed810be3baa42f53e579163b9265b107778a29294234a463956297)
(k 0x3fccf534a70775c94e4fd1d2312b5393e49aa6a1a467796c50eb2a5a6a5fe4697)))
(k 0x5f57ab0a4aa0a527ac55173ed1d23e8ba4a8ebf438e622c29bcedca8ea6a33d61194ad92c2c29d1fb084cd02b933c2b6c267995ca7f9662776133cb354ca94ce4b07))
(b 193
(b 81
(b 173
(k 0x5ed44f51139cb4e7aa165517542ca5a8a0eaa9ea6d14a226265192ea69fe91d2417b1f779fea1866ccafb29d1547e2691d842d54b38d23b787acae8e3bd2f31)
(k 0xa7414d12df0b45d234acfb5551d041c4d1d8288fcec5450644a7299c4e0e98b94f5))
(k 0x83b0a2b1351d2f48d17474fb42d2927689a3a6884aa94d185c952b3d444dde91a0a2da5e52cef14e5ac4ede7f84c67effa3852a3ab1cacff24a9c942b093ea1aa64496313525f70d))
(b 173
(k 0x95d1c9333c4722ca315e899de959fa5094645a0c44ca33b95e678a6b3ca31dddf1f3ec3bdc64591269a461cac922461344ee97)
(k 0x2725ec4e93074c41de131d48d2b0ad8ea5e7ea568f92e9894547616919f6e5)))))))⟩⟩,
⟨⟨(b 154
(b 96
(b 109
(k 0xa6c2d454d4fd445130655891208e413ad647ea8a88a264ecd72254a4153b85894a9a4733c195063fced0742cea79)
(k 0x1259da2679089ae98b2706b208e24a8ca0f2a51046b44932c313b4292b03fcfe3e93a173b3cb5c4ceb2a0a0aa2892cc65233e1701))
(b 124
(k 0x8b044a956685c04b7256a2a12719fe85b0d6304bade4a8a9122848961a425999b3b089998e64392a50986295722ed16264d1224c5405262763f2254b18c4496f334052f27)
(b 110
(k 0xab134c48149cd10a544a02589a32914a8992a519f50708e3b90271844acd86a1)
(b 117
(k 0x1131277fa26359c68392e093399de76a328422676899424aad44a894a24754b93250839ad526c3)
(k 0x16e772be5b9424ba02b538c08ea54496ec3023d75865d92e6894658811679aea956f2914a216774ac15d6f130755b9ae3d90f3b519268312a5292e1279dad532519965e96209793ced2b44da2f5)))))
(b 148
(b 196
(b 130
(k 0x47cee8da8c8919cc312f23a8a4a8fe9590629ac516ea6a6ab6a8a795f420cfed18f9569f)
(k 0x126b321213e794997e17ea524c6b2cd12c32c4a30c53faca2393e08c9318c8344966ab34425e12112bb4196257c835197e344752c41fe36879fa26a8952a42a28aa858239077b3a9e53eb7))
(b 176
(k 0x1379aa22a10ab9792684aae99a6f5f157518a6ada6e5ea8a20d574dccd979eb4d0bf66926519a329)
(k 0xb2a8d494450914d9a98694c7c11c9f42a7a222cd4d4d72ecab2553d4493201654b4d51b5da214a5dc3e033108da8e5e8f9869a9ea59b0667a0295851aae619af0f47e530b)))
(b 169
(b 196
(b 130
(k 0x53adc7927c3c9164987946c3c9d5466295618aa31cd0a0f2b743ccb3453f49053c450acd2841d54e9e8fa5096230845942b71153d24c61214c52c4f20aa9f28da329)
(b 112
(k 0x106b71d4991841d56e4caca589e42ad2a4b932d11274c90640986b3)
(k 0x32c9cab2dc4a64e5b906499574733427cf24acd4429869a9e65095666a4e59c448996294839bcd329aa222c475444444ba855b96628e653cd2716ecb20c586533509f5b9e693c44f2a7)))
(b 112
(k 0x45add312ccff1a22dcff26533949fb2739cdf08551a4e5596713)
(k 0x1633d49c418ea253113cadce70a2ade22939629e93298d1c18711a2a624464e669e6739fe9ab3c4a5499985bb7d27029d6e4fd25be9e9e4c534636d7)))
(b 175
(b 124
(b 109
(k 0xa130c9722c99827eb3335555f4dd3f43ce76f947284a71cc6328e97938399129729cb528420e1239a4e9f9d9e455556b69f661a8a6f8319748949d2e0f3275b484ced4e85)
(k 0x6193a8430d4239882aa94aafa6a79a02285552964e79042aed314ec8352882c50a3c9ebab486fa62cd2ad353cd010a4d1d5faec9e8210b313cc8da02aaa5ea3a772737d4a89))
(b 130
(b 196
(k 0xa12cda44fa955551409f99a9529105435d0471fc61529425596ac50aa9fe520a329d077b1273fa8a9f3c83ca9cc31dcb51ad0ab7)
(k 0x1315152904fa8666a2aaa29aa15b636794ac20893c6cc35296ac515f93a0a6f851c9c9f20ca18da56b7))
(b 112
(k 0x895041ec571fccb42811cf63f9068544823ced4d3ca94b12cc5503fca54a1652e45846d4727534c5a4f2937c419565394684ced0ab7)
(k 0x2f45064e14ac320d359da5e809e4cb15593a9a0475537ca553473155a3a9a839da5e80a2427ca11aebea692751e520a3bd9d45ecea25956528f683079418d632a7e76b7))))
(k 0x8947cb711b519123c96e4a51b8f93737d452dd5f82b5c82b3c1f6625b894bfe4ebb01e6ba5da26aa6893d4954d314d152824a97329e433c46c7e833ca9c224f25594a53a12bb28d6f3b))))),
(b 149
(b 112
(b 165
(k 0xa7a72e740d0f45cf730d13)
(b 159
(k 0x13b45d0f37d1321ef31038b9f689a1ec3)
(k 0x39d0543ce909db9e0a5b91f1127643a5a61a1f0311146dce8b986488a387bf4f308b98e365381662e3e8ca9d23c814184191efd3ccf748889bdd0f3cdbb21)))
(b 116
(b 154
(k 0x7bc450327cfb3a43767a4fa8e7dc8501)
(b 175
(k 0x1218ea2e999ea8f11746e767e8c679a0277a6c4ccea749fa909e680a9c89a56a3a768d894bbcf521d1b4eeb643cef21ef546e66d741421dea3d91e5694e48a361de5721e8ef7)
(k 0x3d54946d0f13b4dbf4e93bc0b6d7a4bdc7744cfb121819f68792109baba1e9994e7dbd52d3ce2e242ad4a4671d51b40cdd039cb6268ba928da1ef57ba550108ebeca69d8ef05)))
(k 0x833ac4f0eb74a2e809a2459524ea7cf723a4283fa0cdf274611ec7340d013de22a704ed06517e9ee8da664cd3920d1b18cad476061aefd3dc8f3acfb4141653a8390811d3f2b39e02a3)))
(b 145
(b 112
(b 167
(k 0x318d33d43c87474438c6b6a6a42a3a8927292a64309ce879e701)
(b 185
(k 0x2449d4f51d21e639ee5993a891ea879ee4ea421ee632762a79aa4939864e9e699)
(k 0x10543d11475010ff3dc8fa4a2679a02a90894d8ca2c8ae0ea55479051653a8090279acc3fcf78a9e6253273cdea3fcf3888e93de02c7)))
(b 116
(b 167
(k 0x31e4234cf4395b45121d1d10a2145d4f4873de2a8e9ea74a249da6411d88a0ad74291663a7b01)
(b 119
(k 0x31a25ee75c551145c59129449d654a2e24c877bbd48b9ef01)
(k 0x21c4e62a264ff3cd053dc10cb687a4aa50107723e22449d2858f73d50b4391180acc8aa5a8e8829dd324453a20a8959857616ff3ad093cd053dc0b2938aa164da655325)))
(b 107
(k 0x1de22d738ceb2748f0776b8e64e91e43a6c888ba43a9c479ae819361dc8f318aebd50b414f73a49d40e1e1063ba0481a749b11593a167f9ee8f43a8c429d2223133ce7a4d82164f73205053a60701)
(k 0x26a8aa9d2d13b7ab449b444f7))))
(b 159
(b 107
(b 165
(k 0xfd45d1d14189a3b034a4f3023ecae33dcfd5193675b4511)
(b 181
(k 0xd139cdf1121ae90a8da31319d111a4bb19a2ea430310f206e299c94f3)
(b 189
(k 0x92a9c7535c8994e9297647c448124aeb40cd1043a24a76fc5c1d487619466b9def7)
(b 185
(k 0xc6439846b9d6525ee8b9fa9d87a5da2443890a04653f4eb35d46d1)
(k 0x112eb38d2923cfd3dc3f546d1088a9c9b24ceb2a4d22267ed55112aa93952a89026b8778e2dfb6d25033cd1226c4edee7e93641a528ba8c933ada315)))))
(b 119
(b 116
(k 0x92a2414e239d8b26bc441ce7694b8d0129a2ca02eb07f5d889264754d9163494e44e031722644a067484ca2c871fc4cabe9196952127138082ea2462466994064af7)
(k 0x4da1c9327ca74d4349367b9032d3cc22e893dd02799524e602bb))
(k 0xf747d2d1128726421d12eb1128e906bb27ca30554b51223e71a3d173ac9b92a268d9e623f154d42251e938ef2544d013cd76a940cd1)))
(b 107
(b 96
(k 0x10e8f97b450129c690a73493a809431110351a0243b8c5ba024993aeb)
(b 152
(k 0x4c53b47483222202893da3a43906bb3445ba0291a3a9b2ae809ee2aa7320d3b13b39b7e22a7)
(k 0x1129b23c931a50129cf33442ecf73d93623c84a027ea6cf738e6e10143a9cbb26e52689d4a3043a847728c8f9b84f21d1b539760eab74b51d4f498c04f33465283)))
(b 112
(k 0xc673a02850b27b9ce80b1c8d93651843c63519dd1b19ca721c9b7384a63a492dc994056d4f5069d)
(k 0x1d69f9d91e9d4a409bc0d014fb8d234a4f75193675b447529c27dd69491e8d833c4488a027193a43a7e0629cf7265013ac9b3f4e32022c9d64da7d8ec3))))))⟩,
⟨(b 148
(b 196
(k 0x24e41a8ccd424c327c2b6489aca38790e4c92a5092661b5c18d2e08388a16792c4974f9866b88abf5031fd46b723a5b92294aaa9e862ad859314ce44844bfd1b42d16236f5314551f451ade06ab)
(b 175
(k 0x535232dc9bc251b3d53340d29)
(k 0xceab099b5cab87a1693a8d091378e9ea87a2a45a0694a4eb10798ea522ad038d98656c8b93aec57d318a93d07928dae61a8aa8ca4cf2de1e49e1219eb71e616154b71e451dfe84a1e94a463b49)))
(b 169
(b 112
(b 186
(k 0x8da44990ccdf205530f248a5e6ba66a3aa7733d42456e8dc4440e36459ea48ab6799673b)
(b 184
(k 0x9525c91264948f2bf28d0118c4c6c628a832dc6357e77090a37f91653b5ca292e6794edf)
(k 0x799cf2f3fc18e62a7cccc337c28f157fa1e2530f6f9e61e6b3848a3264b521c8b29daf3b0a32067697a8e53c972649142d6e9a9871b)))
(b 130
(b 168
(k 0x1159da8d5b30d3304199c879daace70a495491239069984a4da41cee6e9193348cf29f)
(k 0xc33fc1e511a49fe5ac8cf349c4896a539569189bc3d034cc8b39d46266a32b6a28ce7aa9ce728a87a668ea4e97a7cf33b))
(b 124
(k 0x9ac551b474531e447676a48f27996f4713e4194e49884a92ab1cc814a85096f378284aaaca70a1298c6970e655a7c2a8f29358c8c558f212f374fca4cec834152f425335ba6311)
(b 100
(k 0xf3114d4f34cd273fc27cb15ba3a999ce4cd1c1d4aa8ea0230842e9258946b7475453ca7a4a933230ee659621d47327c830c56e0ea4fa8f270e641bcd11149918e63badcf33b)
(k 0x156a337e931b1dcff10b9b9bf0520a5193e3b92f3b)))))
(b 175
(b 109
(b 124
(k 0x459d66f234d5254bc0f29f7da1279c74246b14b9124190a619162b94299839d1c28f0b8da126b20d3e5db7c1ad2e459065089722cda0c6974284bcdc7322c8348831a129729c849069f2d4f33b)
(b 196
(k 0x3ca7c1d54641956bb03ca7c83829e655b5c0fe8391946359123987320d3ea7)
(k 0x24e35a8c0ff1b93a9c24f4773a56a98a725c27d4e4dd2e59246474d0794f9ce419aea125691a9e48d033ccd793a5f29)))
(b 117
(k 0x1e6712548917ca155a44125448ba5da4485255564fb3c411dc6b13b4f9765a94261956d7)
(b 85
(k 0x732ad693cc474bd1d5f523244558f348aeca11ac55aba209eaaa9be43d053ed096184ed5691555e6cf)
(k 0x24b2c615f46d067925f620a84b321435d56509e63ecf351ccd67a445094e33d5d7997693853c9c911277aced234ad1d122a12d5ae79))))
(b 163
(b 112
(k 0x3ea24c51e4a32ac0828b40e5267a3a92894c74c533c8d1d4f2b7094c956e45891ca53b12368a76675596691)
(k 0x11d07d2847791894c747d6ba06a31accf0915096ea39964490e3588dadc8937d154252753cec2dd223c92312eb730d316799697855b7c4c61e91a7daf05))
(k 0x2172343c628448f2489646b5d899244ab25479a48c6ff053bd4918793e5ba2a1023ca8ca7224992542554e55bd45d9463ca45ff3b))))),
(b 99
(b 191
(b 89
(k 0x2267da64e547d05424894441dd727ba168491142d09414c75729a89a164ca6a7d9cb21)
(k 0x2e4728ea42892905098090ea127439515948b24f99e25313173053fcf7424cfab894c152b33e028924a4e9ca494e59490a4950322d9e99))
(b 171
(k 0x246128f93b4923e7fa5289cf41d44762932478abb16524099e80c0c1473aa44f74ed2940c794d49d6283aa75295ba424390210e48cec49b3d294ca0325)
(b 176
(k 0x1215252d4553b4d5594a40eb032c90e508c740c874ad74991394f972172772548f26cbb90881a653d495ea81)
(b 196
(k 0x33edaff3dc593945bd2992c14f5031a5e4b092542664a9084cc552122a3e0eb214943ba7492a24b21d4994e4894a89b9367a9d50303)
(k 0x19e71c54fb3d51f19e90a52ff2550114767897284994855f95a5303)))))
(b 108
(b 196
(b 94
(k 0x11f01ad6644c7d7af50d6239b24ca7c9d1038fa16ab90342d3289a2ac524e8f94283b167e925829fe8591f4c91f849ea75)
(k 0x226470ea4c92e731fc8712cf527c4489bc7d290cd473b93e9308fa4c9d6288fb65214f92e524411947735ca157cea43849af5ea6b))
(b 176
(k 0x6f27c935c4446bea12645c8b27a8be4a93e4d89522c36a6d211cc813d48e109a2b151f484f535d3417327ada6e0ca752663f072ae3584a933573ba6a888a68a93729)
(k 0xb942d291295092a909325e93f2706b4458311d299bc144f835d1480a4ec54dcb9a693245521424792f5454953727ce5509ea0998fa6303396532b)))
(b 117
(b 110
(k 0x1370b55ca12549f40407e9d2564a11e9b2860672a0f45)
(b 109
(k 0x49d2e632647512781a4a7edb4133259da275922672a5207e852569d23ca1264959d60609182bf4415fa9d13a752664b4513b8fa4e4584a6ae79819322449f25c5722c8f2642668a29a764b0b)
(k 0x1d4fd085514c693a0295a7c9526426e8a49d2944d258592abb)))
(b 123
(k 0x10e9d07588a3ea11293a93a48972859020f547a24a14a49149acce5)
(b 96
(k 0x10b318d71f424266a693bfc07549af51e2134557cd6949372b01d642b7226067aa1642cbd224a2c0cf52663e0bda29acf11ccb3266133b)
(k 0x1078191e94892c2c994893ab72f48724c673d440e76949fe95a12858ce0eb07424994881dc898fa1247cedeab3))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x40004182000200000000000000000000000000, 0x20081ff8000008040000000000000000000000000) ∧
ClosedState 279 (0x40004180100000000000000000000000000000, 0x222a3ff8002008000000000000000000000000000)) ∧
(ClosedState 279 (0x8040004180008000000000000000000000000000, 0x20aa1ffa000002000000000000000000000000000) ∧
ClosedState 279 (0x4c006100000000000000000000000000000000, 0x81ff8080008000000000000000000000000000))) ∧
((ClosedState 279 (0x8000040004180000000000000000000000000000000, 0x21085ff8002108021004000000000000000000000) ∧
ClosedState 279 (0x240004180100000000000000000000000000000, 0x20483ff8002008000000000000000000000000000)) ∧
(ClosedState 279 (0x8000040004180000020000000000000000000000000, 0x21085ff8002108001004000000000000000000000) ∧
ClosedState 279 (0x80140006100008000000000000000000000000000, 0x89ff8080010000000000000000000000000000)))) ∧
(((ClosedState 279 (0x40006180008000000000000000000000000000, 0x202a1ff8000000000000000000000000000000000) ∧
ClosedState 279 (0x100000040004180000020000000000000000000000000, 0x8021085ff8002108001000000000000000000000000)) ∧
(ClosedState 279 (0x8000040004180200000004000000000000000000000, 0x21085ff8002108001000000000000000000000000) ∧
ClosedState 279 (0x400000060004180008000000000000000000000000000, 0x30481ff8000000000000000000000000000000000))) ∧
((ClosedState 279 (0x460004180008000000000000000000000000000, 0x20081ff8000000000000000000000000000000000) ∧
ClosedState 279 (0x8000040004180020001000000000000000000000000, 0x21085ff8002108000000000000000000000000000)) ∧
(ClosedState 279 (0x44004180010040000000000000000000000000, 0x20081ff8002108000000000000000000000000000) ∧
ClosedState 279 (0x60004182000040000000000000000000000000, 0x20881ff8000008000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 155
(b 100
(b 165
(k 0x49cdcf128d271099192693c1cfb09f95a6f17)
(b 169
(b 196
(k 0x7acccf709045c9d025bb7c1755a73a8c9f1323ca4c4fa8a43a3a2b49f87834a7c93424d92851799893b1cf31e53273)
(k 0x22f0f49d1d37c933640794ca7ce6519be4983cc9ccd3ce8b23099668811d4995ba8b1b24e3987e4f91613f3d5094614ca36c91d49dd213e7919cf322d2733))
(b 157
(k 0x45c3c5160685b34813ecdf3cc93)
(k 0x1454550b1291e53bae99a9e93b4cd0f37d6f112642853d1a4b78aa1eaec5c99a8a1f74542c659393240834c5d9a216ad5b9e61268f4ed5f28cdf034ccc5b37e07173edeb1d))))
(b 112
(b 88
(k 0x87cdca674b8c5b42424e8b689d27f98cfb22edf12783927319be849f6d9)
(k 0xaa811ecf3265010498087640a2cdf2dc346768ea4e809024388dc9d117481e58a91c1c6746db26fa6c46d161c66322cfb21dd287862c1d176f831cec6b26c7d4a50121db29d))
(b 94
(b 178
(k 0x40d0142c6f86e8e9331b2a2798de73a02672064e90327cf5408b4c761649e0287)
(b 154
(k 0x9f4452542d2309b98ad93fcd183a4695c9c27e2a9289f3fd0b939ea5b99b3b)
(b 184
(k 0x11ed942427693a3a566ca4e6f8b69d5d311093a38a3a4ee94fd0b7f9cead9be51c6322c9f49e361cc458e64cc9ccd28cdf4044066e6f99db307)
(b 196
(b 169
(k 0xdf8d96e81a677b49cd923ccd4243bcfe0fe4966932738794cd7b479744759a3ca4e79acc848b6a3916339b249a7c13f337f88ea292649db26f85b6670937c2b5264f98b2742dde73)
(k 0x12b3cd09125629beae9b23cde21ceef515333d432303a2c9c1758af38e96d474f32ddd311))
(k 0x126ef37d2727c39d1577a668f2dc1d64e43a360ea5d314e777893524994fc1cf1)))))
(b 88
(b 96
(b 178
(k 0x206339a287a6623cec8590f2b4041ce66e33eca3)
(k 0x3c4ff0a4bc4e6518c674a6a4ca02d9043e66a3405b23390e778a4bbc93bfd2b39cbc26f0f3fe6693a1213791c050b49c398d7096c87b24d271099aa4e51616929ce8ee3))
(k 0x12dea37b8d2b21c21e2ee724d2318a939fe0a2791f4631ce46d93ec16d0e9192607b4cc478793dc67d8de7fae4ef))
(b 148
(k 0x11c9d2669345c405421be1e919268da16315b28ba8c4266a93a528086f8b9d6364812750f13755e1e75a130146d1735863204a327485c9d090d951a128ba4e68c048e9f)
(k 0x256c521c5f1a25093a49ae4670993993a2a72b80a865b850bfc808d250a6b2b20e20a0284b648e9f))))))
(b 159
(b 125
(b 88
(b 148
(k 0xa38ac7ca28ca3aa4e49c4cf33fd0140c39889dbd330ca31c7d46a50d725a4e5d9722991f499d25bd3349d1711d2593f1f40546b3)
(k 0xf745cf322f2b35c2171f44e7628dee958551cc65294a3146299beb38ba1c83bbcff))
(b 130
(k 0x3ec4d2746cff17c24aa52ca168713b8d9d6899e28b9fe9b11d41e368fa260e734c6d1d3c51347e7613b81c3d2745c3e8d649c4c35c7dc69f)
(k 0x1f4b927c6b032c4d46a1827ce2b32949380b8c5f3cc3295243aec216814ad0e22ef349e768d9fe9b)))
(b 167
(b 107
(k 0x23c2e2498b8a779a4b1d524e94b4f110e519174d8d67188124c8921d4ecd11b19d361a4ef474711253e4a9127f849ccc3f1248910244b343c5032153b5c3c63a5b6524869a9295ba0853b368b01)
(b 123
(k 0x43a8c276f123a2e8da529b0939ce0e8b9e22d9f649a9ce3049a3ca378a0208b2590ef124d4e611477b9261ee871ac8f519d61d66745d1b3fcef4a53679)
(b 91
(k 0x3c4c224a6c39a9cbb27c8f)
(b 99
(k 0x8ba6a894a5013dc26c8729e3a48559505354a60261)
(k 0x1d2d723d2731c61124f323a12d78a3a7925a92a6f4d6b8719e455e2f1d23d2d9a89b4d48f5352d09b3c9127491e4fb5c7bc06525504fb5d353c83c49f3c912d74d527a4a0265)))))
(b 119
(k 0x10ef72052b43d274049337c11f749adae23a2e9f1076f9e24094a598e694a6a95a029b3cc37d2544d073992628e9345de6719e280883a4c69078c4676e945c46e2287a26df6b9eea7)
(b 107
(b 185
(k 0x4ed0f4ac871764394e1f88751bdc4ed368d90e23d0171a56224811e4874054e93)
(b 165
k0
(b 203
(k 0x3743c9ee8a9c68b869839ae6ed343dcdf479e6a9049c4ca37b9ae6ea2e93cb43bc87479261373b15289a9cdf3bce36689343daef1)
(k 0x4755b08f6694e4fa0e6f90e40cdc35d36409725d9524f843b7d1e11ea949c4c26e3a7b9be6e8e290a0e2232d42d074a5d279))))
(k 0x12af30559492652a3c4d6167b994df0877b85d22455539be4db3438de614e8b9a44328c630ef3292a9310edf4788726d1738c3d92644a9d9b49)))))
(b 153
(b 167
(b 148
(k 0x47d2f4d51b29a80ca45ba9a6e9720d6a31cc9329cb92848f9a98a8d95794c4c23dba5d96e6b83294a5bd7d0b29294a173526652a1690a562750b5a63e4ab5cb34f99b3b)
(b 154
(k 0x10b226939165db753b33493226b9078acd27afa6a5b9ae85a02849329f)
(b 130
(k 0x13b254cd3fd0b2362771b4394a85a8c374f27898e838cea7129878c69390e90a62ac887529058592a9f)
(b 112
(k 0x31ca49523c8da8e7dc1cdf22cf11299394a2a96679a02dd)
(k 0x1fea34cc931016c93e1f8dd23c9f4393209d1f8e66739c873c44a64e9f9da6c23e5a5b99a0f32927c3cacc992560e809e224e792cd016ea9cb9)))))
(b 125
(b 187
(k 0x8735c9f23cb319d2324e89a4618c991b4751ec879da6c51a02799aef712735dfee3)
(k 0x4ec1c8f3dc0fa9d23de21b23da2a9b2ee0e7b9d46546ca51078d871c4d075c94a1c6f141d0935d3f211ae20e47265231cd3649a5e519727b976849d70b))
(b 119
(b 96
(k 0x202e341c9b2950935c124d7275013ac4480942358ca3ecc423f056ba8e97a4653a02759c70b)
(k 0x14cd741d114bd233ac21d0173a3690888c152342501374eb46c16f1ba4967073a94a9b38c931273d916799ae0eab735e3611a43c44f137dce1e2f3405baa7))
(b 107
(b 191
(b 100
(k 0x40466a026e954f31014f99c80902439126f84f99c693cce675)
(k 0x204b91014ea7c952249319c0ca9d43aec78a0e938e607b9d8c6677993e1fe4f4ae029b0393e8ca78a0e224195b4f12a855225012949214c4937cf118cea8f))
(k 0x38e16790ea1e51f112743c91e4ea5b2910b48cf790a3a8da0e6e893bfcf341d0194cf43dd725da4e669e64981e53b1141c4a4eacd4d8f31d4872047953885bc4894f52d1073aa1e4f9ce6f9e51f49))
(b 191
(b 112
(k 0x4251b3f98cb90339058a24a029b0c6949f68b14a3a8ca949f687)
(k 0x6e90e8d98a66bdca5047a1dced73ac479fe43ae49d9d652a5283a4610b78954652950747a7c10e494aa02669293a94a018e4667209d45541d8a9b))
(k 0x172f727c8da02879ee829e695a27292541add6479365da520faa37b843a7c9b2ee0f0b))))))
(b 157
(b 171
(b 167
(k 0x9eced452f6a298a9b9cecd45c1cf1d4dbcc27ae338a428e933012766e94e3bd3b4ace738c790798f9cf494f98ad7)
(b 125
(k 0x56c754d57521095dd66e8ecf53111e27691a3cbba89ee13ea339cb7a19e61ce876b9df49)
(k 0xa735c5b9ae9f28c933dc7bb2ea1a5679acc66a3e6b9e6a90d90c53a5494e599326ba133118427e1e4e92671a12a3a3a257134749d5c9ee1ef2b43d4735d1d739e73d)))
(b 123
(k 0x47ae4a941c21d21275733d08f5c9b271a82275214d94f2511e22e8f6c9695152d21cc54d966498b19b513154934b4b353843c4c8f3bc1cc934788e96ced7303)
(b 107
(b 183
(k 0x26c2ed0e4d93b479deb929cd708fa1936539c60d14091c1746f3e92a47c0d1d0de8fa4cfb6ba7cf3)
(k 0x10e88ad2a09c45d0454053e479725190e664479e64a8fa40d14a2c04bb03126799de40a5a3193a8aa1e438eb49))
(b 203
(k 0xa89f4a90c4f33445d1546d35c7320503043bdea253ad28186ba7cf724cb941c8f29c35d3ea99098a650f35390943cf74e8da11f2126c9f175a275)
(k 0xe30c790a7c9926ca704853f254ea7a79ad26b8da105bc97321688569849d4b60695)))))
(b 167
(b 165
(k 0x1691150b13fb4a82b34d46548459a9499)
(k 0x9d0408b4a59e98e348ba62a3b15534ad26535099154f24a82ecf51d3cc9d24d669ad1463a524a94b210535ae9f3c9feb49469384fab46355d35515218e9330b))
(k 0x216ff2646cab285c055524d2d4749502ca962294cf4df09d88a62222ffa4aaa3fd013dc7bd2616a9047682494b66254849bce225555135d31858155b33180acc24d4e7b87bca6024d9bec7)))))),
(b 165
(b 159
(b 113
(b 181
(k 0x444cf3dcd745c0a68f1ad262569b8b93e67a4e3197e6bc7c45d56bb)
(b 178
(k 0x4ad5b88a67135651547d0336426e567ba066c9763660e2571f9a889a3e854b4d940ceb2ed1345)
(k 0x11347c4ad9f110e18984fce52b88a6a55976e304ad1f358fa12a0ab283a06eb13f55e2609355a24a735e3e75976f7)))
(b 101
(k 0x8bc7527564eb0556228966a3a4c88b9051d40977450eb719ee8bc545863e79cd48ba267bc1c1862e759fa939179aa0e3dce13347d2cd2755e3b25)
(k 0xbb4cbb4792945594ac70e345d3540895bace345e2a3b60e85)))
(b 160
k0
(b 155
(b 117
(k 0x41c3ce0e7eb5c8923ccf18f17050aadc2a2a1693a2e5b8a2a858e8ab8c26ca149c972de5684a0eaca168bbac43dc6a989ca3ab738cab42e2e759fa829b2bb)
(k 0x3ad292fc20b293860e7e94e41d9e5c8bf1ac2fe1e84b84cd49dc68b84ecad2554c673644ae62a2a7ccd38ccf75a84bb))
(b 113
(b 124
(k 0x9371a224d9d69f41c24e4ea28e64c5d6839f6a1)
(k 0x42427f068384fa4d36609fa539772f14225711415094fa6e33a0e608ea5dbac2669326c4743ca74f89321244e5a8c8ba22733499d69f126968aa92a12c550982e3))
(b 101
(k 0x424eb444bb41c479361074cc75ae7e8a2cad25555d6514a111d94b0649c953171b141d65b4d8d67eab25391341d253f5056b90924d134752508635838c65266ba85c69f)
(b 97
(k 0x55515719d67ea6a7d88ea6a949fae392a0e53a7418a61445ae83895d149d7588e99c9d7199f1909b3f65e6b9d6212ab14e89a6a9f33dc6c7)
(k 0x294931e426aeb9583bc95c65da2283a7440a0e89a32889ae38a3a85)))))))
(b 169
(b 147
(b 101
(b 130
(k 0x11f1393ee3227293898f6414fb929fac50195f725275263490a899be9f)
(b 154
(k 0x4e46b3345b542b516c6326c1ae2242a7c9915b3ba8e8f91e9293623e92ced134453e7da4c2a9395689b4f9ead9)
(k 0xdf1092ae729790e4c9b29b926a38634bc6b23e97a4d3e9b3ec7d8495fa934f932979bea712792a8e9b9be7d849d7a9dce51d4950f13adf62a26bb)))
(b 113
(b 112
(k 0x14555ce4df1fed944d0f)
(b 154
(k 0x1a68f1f49a7cad11f4f8a3a3e931d58a439f696a8499047c7d3e569fe5a932d9)
(k 0x43bbcff137779fe6f884ce4fd3fcdf286769b0699e9f64c9fe89a9c285fe47d26879be14273136a3a4c6918d0f1f677b7d3ecf)))
(b 155
(k 0x3bc5261297a4eada4a82a6c4893e4e942cf1fe93bac9d888cbd274951d56b5c425279ca1e265bebb)
(k 0x44e72eb3fd0f04ebfd0a8fa1e50855a6cbb6f82edd73928626c7474445392050a85a3a6151d5547b4ec645098e858f23da82879be8e89b474ab2852325))))
(b 159
(b 101
(b 185
(k 0x26526b69bf3b13717444265b2eb10e4c956f70954c972408d655aeca7)
(b 203
(k 0x9b26cec8fbac772ecfb44d1719e899d68bce4f70c547c939d9e6899d6669ee6fc44a7)
(k 0x1368bb64933dc4eed29b9827ea9e84a724e6276104cb1d36679ee439d6166d95d9f60f2b3182bd2ee3e0852ce3e799a51319ac588d54444cf9dac260a721ddee53862c4cdf2ad7617b1f4e5d73d)))
(b 117
(k 0xbb0ad2ed0a40932282ad1ecbb4ac0d112ac126ab4d9760ff494555ac706b4a9d65a9ae3e9762552556956bd24e9981ad5b332450f264d704598d5a4caee76779d6ed)
(k 0x136932fcd925447dd69f29c359364f9565397626cd72ed024acf42ae4a60855bdd033a99a1b2c14453942cd32d1564a9ae5d98266c746080c2b34e676b54d9ee6791e22e753657699)))
(b 117
(b 112
(k 0x4cc9b31a144cc8f3192725cdf1ac772148f3a8aead2e4912542129b3a922ab12753c621b45f254652ac9b9ca6443cee84a4e8b893dec98d3d1d0920bf3d124771ad021c96e4cce50a5ecab415be9d)
(b 154
(k 0x2650b092ab4ea4ead2ada86a9c9d17414365479dd14b9)
(b 130
(k 0x4ed3313cff050ced0f409266fa163ba8ac710f9da5e9fa6705)
(b 94
(k 0x2d65e6b09355972952126fa1693a2ec741435af682a124a85ee12c746c9f4e5055582aceac7414d94ca3a4251708649d1d5547527366673b)
(k 0x2b517254b913c770c7a39564a84fb1cab2748f22d5a49b3d05)))))
(k 0x9f2b4bf4cd1b4750b))))
(b 117
(b 155
(b 185
(b 154
(k 0x12b3fd0354d173d425e0a7fadea39266c9eb3b049cee4e97a0b0b119959725a8892849926cb92460a5d9c688a1745)
(b 178
(k 0x3d676c71acab3f51143d1d3ed0503f44a3a878ab6f9f6bb)
(k 0x4cbfce10a2b1d36479ae23b2737d76fd43c81942a3a3aa99b293a564cc6324d4749e77112060b695384c72edfe4984bab4ab2e44aa8b292ee1ee3)))
(b 177
(b 154
(b 201
(k 0x82c0cad56d473ed0938c4ee065c9f6a39fa22c555a4694655556cacbb)
(k 0x127819b33b2ec2569d40d5b54ce393a0a1363f41420ad5090aaa5d3aada9220757426daad9d9d41ddfeadaa671a162063f4149f364b59d97699))
(b 175
(b 97
(k 0x11afd1c45d2b4c72ad55)
(b 103
(k 0x131819251d13b474c6a3a7e52656949b23143c53e3a959b26122ea39c68790b959fe0eb0322c63184ab0a2a6c7e6c93e55a16312767755)
(k 0x9f36956713f45d12455a4422d6e4f8bb0f318a6c591c556851aea49fa7199e8b91e428189d555245769d)))
(b 178
(k 0x1334150f2ac25e76359562ad035650b4aca14db1c4293b4e51d26cc6829be40e661be634c88b8786fa048b244224aa96a1556bb)
(k 0x13b2526b8d6a98eea391e6789dc9c632ad2f5dbf443d2f4cd5a13b8ec250f5d9e6e3))))
(b 89
(k 0x5d38556f31acb7274952e43ce128b9f66f9326b916bb)
(k 0x8caec11e45b86225dab4b52642ad0f709fe7da06479fa8b8458c2ad2649b21e42a74553f57681066a765a2ea06aa8cd1762209d56937092148b3edc2a1))))
(b 147
(b 181
(b 185
(k 0x296da9b7e850bcc93719f60eefb42d05284fd6baa42b4c23ea0a33c7d38cbb23ca17e9029d20a5090f71a7635a5e4d99e5d855a6c7733ca535c8f2edfa91)
(k 0x7e957114e4fb2ecb90917e891889c6a694289aa42a6229a88f0fb6ba6a4da725da14c240c647184ee23194f4e32042230f98a45e611fbaa44bb5253533cdf515fa0a18cb5df69d))
(b 163
(k 0x20a9d91e8da4c0e29f42d367189d4790b1d70557ccf3bcaca5a0a95aa6a3a4e7da5e67a3e85b7c14784ced3667855c9d4571a22a1)
(k 0x93a4c774e4a13cd09256514a951ca2a0a7fcae3251d3b85bac244e25ea8e122f595848bfe1e49d093fd473eca54cd0543d2b50c44df)))
(b 185
(b 181
(k 0x8ba655733d3310f719ee6ba0638cf733d173cc7c7e94b114642af1728a3e48a6687a2255a543f4fb2545555d5244855becfd26522bb)
(b 101
(k 0x11715b290cd5272b1126c1ddd67d9c693a1e6fdf41ae22639365d9f6265d64aa2f4d3f49d9d671a2f35)
(k 0x133351e42b4aa4c8f2bd40c2b63222ec7529c688a927e9815e9649109b8b9ae5d9ee8c903759fa810759dcd924cdf3dca22831387a6688956951032b70f2ecab71849a65d62acad1e50f2f5ef0b)))
(b 177
(b 175
(k 0x87a3f3b3fd3d3bcf73cd1d15a13b8fc750f57d2b3ad17429eebd)
(k 0xeb3dd1747442a321aceb5489b638c7489034d1358c90aa68992aca9045bde9a4dab58e8e98413b5da336d1850a2eceb46475bf4f75e922256eb16dacc5d2910252bdd8e89))
(k 0x42c0c2a6221e6073525479a456509b5495a4a9762a495464ad9c9564f45da068c8d6852329533512224ad136548d65a95a5d84dced568513b8ca5622bd)))))
(b 113
(b 159
(b 181
(b 175
(k 0x26d565d94f3b35cc108955a5aa2a2af733c4d92211f4daa4a72ccfb4284ecbaa94a81bd0aa92acf72cd12cd0936794e7d9b2112f72b45324ce326d565a9ae69)
(b 112
(k 0x464fd8ba727ba16ab2cc6b35cc1)
(k 0x1aebf0ff44a72609f693a2f2d2ac5396a4c97e6b93e2388923ccd9988f6c9573b057556892fc6b232ad7b93621cbf136ab27cb58b893a2eab1e49523c6b27dc60f28f02da6682b529daf1f)))
(b 85
(k 0x439b255976f738c2b3039da9246a5a6fa4f171492e9264f96a277176cc444ed2610a9f2cdb254932899eeeb)
(k 0x1829b4444690aa92b42eceb305327ba23652225495a4c983350eaac855c5d7653849b85c66b84fa3ca72b62259)))
(k 0x13f31a9bfc538a92fd1e6c97667bf4990a17f9324995351cef3f4934fa16e308756826d271f2144706b1d51ed906b54a853e5a932eb))
(k 0x2525fb5c813f4990759dbace32ed1d)))))⟩,
⟨(b 125
(b 169
(b 130
(b 98
(k 0xfb495ac4c2b73f4398a498899f51f5acec8988e81a3e08e879da2f1b)
(k 0x24e538da768b244851fd5a598eebb24c3b95a7797643a36b511321d163d8fe4192642aac162ad8da4e89906358ee08f1b1de3e42c71214132790f90a1a95749486769f))
(b 112
(k 0x5aab48521c7ea5c8593b45e727da648ea2659c054913b1ad5a41a668990a59962116b51dc6296b3b15c7f4cbcc4384a64e712a4b11a47545847154fb1d522272c53ed0aab)
(k 0x27623643ab5eeab1dc1c50e25d472acb112655c7e4e03b95a439ce76b579a02cf0a395a8f9fb3b44e4eeb)))
(b 181
(b 130
(b 112
(k 0x551b47921489081518ce5a90e458fe9910a518f6899025893291)
(k 0x2d49f081ab5564c93e871dd191265f95656922276792146d4fc7c89956929328cb843c95635ac47fa32898ee55855caf134dd0327d19418f73fce31063ba771340e3ea3))
(b 112
(b 102
(k 0xca812a41555a9122e9ca142448b7e90a89)
(k 0x8b963194051532c91091438ae5a96606b195171720d323bbcc8196a1f66b25c8922d395481ad6693c5d32489622261f49c8b57d031543662e7ba767ec654681))
(b 148
(k 0x13389a6ea1a8ccf4ecb12f5270519fb652f5029f96319126f3)
(k 0x4f9562b5464ba367982050eab25ca327e760899dd1c3cab59f171dc464bf25e3e40565103191cd3b3ed465895a17a894eca346d0b32cfb2c556f7))))
(b 165
(k 0x49c1f4c12ee2681a5649e528c9fae33bc4565277bac14b1f77a52a2841c7c56642a0a8a92a32a389bdc759965193e5d870d044c85a9c64b5190e5894b6527e2717)
(b 185
(b 154
(k 0xef130a394a160ef490655196a3bab4fd9d9771910e7ba6e5a851c7e267e9f699976d72b61de567ea86a3a664b88596a779d9475f4fd2255350d332ed9f27)
(b 160
(k 0xeea92943f57952596a325c3294a8d9f618a7dab48151a165256242d495daac2fb1356840d1cad314892967719021d16ad5d9125f9225994a37c41c6d63514ff42c0fcee8dced46d7)
(b 178
(k 0x2eea2d0c55a966c9ae5a855d2c8723255b65771346ccf13e678568fe4c9471b2d4975da2695c9c8c912659e6a3a4e358a346445bcc46dfa79a3262aad275d8a5575131adaf3b)
(k 0x24e871dc51e4e0a393a048921cf32445dc8eab9daec2bf278d946d7))))
(b 154
(b 179
(k 0x949c6b1d24ef3dc16a8951c899de9a569ee94cad330ca719466b8b538d5906b5a9468135cee14a4bd24994497a2cab528c8d2255b3b)
(k 0x13b7196b1f2ecef4cca6a3e9da567195a0cf56d654981c9d09))
(b 178
(k 0x176ab35c1ef2b55b7c818be678a4c2686aa828e7e52c0daf3b081c6d764f92e5a9be71a5727)
(b 160
(k 0x20eb3134ac51c893ed0e65851d248747d5a42d1b3ed76ab2761768b1dc83899be2eca0a7643a8cbd8fb5c55d29568ee719126babe5da7aa3aca8f82b556bb25cb92941074d328e66ba8e7719)
(k 0xf347ccf11b50d275dced2b051b5d5720cbb899fa8fa8e24ca325c62902bb47e4e24f1f11b51926448832fc9328c5292651d95031927c529265fb5e76e3))))))))
(b 113
(b 181
(b 175
(k 0xa789b5cff11d1b23e5588f88d3746d5749d4e8a89542d1909353accb54e5af3b12555a3e7d99a2771f3ee3280bdc99a4e12b0b27e8e8da3e4651f3cd277d844b348fa8e7dc648339d26cf)
(b 105
(k 0x15653464fb0ab3e92a598d649b8c1cd2a55b5c40926cf27c24f1b29a3259885c5ce62cccd49812f2692c5df608e44b3439acc55464952f26692a4388e45a321cd3f85cedaea7)
(b 91
(k 0x81464254f485a7281840cecfbb096a102a7264932d632610d75a4cd819669cada27693314fb8c96a8910344a6a6693b8ca8e858c0a7e89cecfb3ddaf25)
(b 182
(k 0x106a935c42d2641a9c9f2b4419266b840a0c532d4935393e7d95a156b333427e577b99e932d51287126569525a85ac5c933ed4e30d3e6b)
(k 0x24c6b35ca3a4a49a9cad12559ad281a728c99a89040acd267e89a45922549325693e24ab39c99a3f4cd2cd1279)))))
(b 169
(b 130
(k 0x4ecfa792b4ab21cb116a41a642771b265274cd0e89a0221699525015888dc7cfb43d174cd1149c24e3e99c4c24d6623a16458e692a724ccecf2a7)
(b 100
(k 0xa4c5d3315699d1ce73dd010f2cb2b5130932a53d619e66691780c4424de649c418e6b6a933519acb4c95a204cd27d520794fcd473186399e7113367b3b)
(k 0xab2223155666bdc9f2c46b265011099aa4e8099a13ead24c7d61bac928a9254992c66a79986494cd3cc832a62227c79204a921cf356a02cf)))
(b 165
(k 0x8fb3ca735c2264f111279aa2235bac7585495653d64cb8fa8211f77a8a9ca4e22f71339396a4f8e3444a72d4d78999717)
(b 177
(b 85
(b 160
(k 0x1033d5b427743438d658d244ee3eb296319)
(k 0x222386766199e79a329aa9cb11acd72223582ac8e35a04c335e7662b8c30e56998d689803f1f619ad2711cd79dbac21d11386ba9385ac4487494452c4e1b698b17))
(k 0x2b45393254b8cd731429e3e5895a65bdc26a815493e4cbac5385920c715486b629af11))
(k 0x4ec3c9126b8d665c447d1478ca1689a226b996eb0871e54e4f9324ecc31ac832e4d72ad8b1714e61956f7)))))
(b 121
(b 167
(b 165
(k 0xf745c3dd4a36a52a32eceb24294a3a499d6b3)
(b 181
(k 0x1174a845c5de6afa9c4aa42ab27c42e2f352cc1e55a529264f96628d354852ad7224224fea2956349324a846dae8ba8cf2cd)
(k 0x14d1ee758bece52914d2e5eecd42cf259c943369a28d35314195279c9e6993c96707)))
(b 107
(b 185
(k 0x4f92ad72e4f7244931faa72ec2ad0622e4b1cc79538d63b926334ab7b9ae75a2413b6b977711ac9214681244ab1e5fa0caa728c7966c741fa811c5465888ba95767593f01)
(k 0x224ab29c9311f3cadb073342c55653a22518cd3c9771d3cd01))
(k 0x8eaac1e481315463f9164392611b449465f5594a4cbdc9f27652912669fa56932498f73fd1d21d4b2653b11dab9dd46d7256939026b932eb23a15c75558722a8b23c932bb)))
(b 117
(b 185
(b 89
(k 0x9dcd4891dc5190261912eb08d95c47518ce9d9266193b224711dd113f53ed70352a4d69387715cfd254996b9864486715c891c556bb)
(b 101
(k 0x44428cee56bdd355247d09dc1c933c8ad888e2cf3841c67688841984712055a47d134e4fb49c9f3bbac2c8ca4694a12ca5388fa0cb07204fb1f471358aabb)
(k 0x19f3b75a2e8e88bc9d3b42c1565252a72859d6ad12975a2e52a3a85cd4f303)))
(b 167
(k 0x3047112775a763597671cd53d13e0ee71a2e6130546a4844a2e855d8ad1b430d1280a150b305d715254176c335d354a47204d64e393cced1b44c6d9c89db5c7325d8307)
(k 0x9da3a7938d0110142c44e122280842b05014e60e8ea6abb1fa759274ecab45e220f335b3c3ce72bb1de0f4913b88a2e54a6e8fa0240aca11395bdccf13bceab29aa9229a2540552eb35e2b19)))
(b 165
(b 101
(k 0x8bc4471474fd38c20f137b9767ea5293cf4eb11da29ee8aab27ea3e129535172714da2cddd6113aa9c623194d48ea6a44cb196644c75355d9d725)
(k 0x5653f7ba5223b657199e9a97675c0c1769925c9f9f844a9d26b3))
(b 101
(b 203
(k 0x9299e3f45c88a768b976ab29c27e3e3ba6e3e9f649a268b89da4d113dd1345cfb53892ced133ed76c3059a7853ac420cca89c44eb599f6cd0bb8499e4e62e499f6f3)
(b 185
(k 0xc31394caba6696265244e110ba3ae61fa652ac3bb3676519c2758651ac572ac715d8f4277274cd8442d5a88962408b4c7d11669767095424e3d9d89da9ccf20cab3ae8e1c622276f349d76b3)
(k 0xeb30994bb2c5112accd1117b90255a4e66a6aa39e60c19da227922d9e1e640b054d44561094b32c5773d)))
(k 0x132bb3342b63a0ca66a651d2051b3ecd73097611b4f4cad7102329aec13cc0c388a4a04cd9e92692a4229d218e8d7484713c83daec6b35d32b3))))))),
(b 112
(b 168
(b 196
(k 0x5894b194d48e936628be528ee57cc624ae712cc541a7410f1d529167696ad72fc0bd9ea045943916314634748b3f44f5fa8c9068ea04ceab)
(b 108
(k 0x368e3114a4a91dc55c748135cfd071ad8b6a0a3a0fe33164a9558a1a05192ac39eca9ca7eada6e9d2b51717)
(b 92
(k 0x23301505354a413b4b8c9cf1d09d62a32a0a3a2bc5c52a828ec8cfd)
(k 0x1ce6135c3f66e94a7a85a6a9ca8a8ec5c2acc576a3a7ec8c233174e95aad892a0d4a4697e77052c95fab58296235b4a44a4e74353da5c76be2b7511cea5906c5a7a8ead6a52b50b4fe2e87))))
(b 184
(b 163
(k 0xbd9d44c4634e9425192ec523cd7234bf19e4ea8626d1593852cc6976ba4abda942758a4694a2b94eab)
(b 162
(k 0x6295c6b57c2fc76bb89a35dec15667a08eebb93a4949293ae78ed2d5304798c7f588ae3bb3ca29021d55633aa6738aea7)
(b 157
(k 0x2174158a3cd326553234c52a69d29c18d41679224c95a2b5191f483a758a53a04a0a169d88b538be238aeab)
(k 0x1a6572acaf95653a868c856a8a93b1551264bf2aca783a2218b1935d5b1378c98a6ba4a9aa5cab14aa70a8a056262b3e16ed))))
(b 176
(b 157
(b 108
(k 0x164a922c6d2f52919cc5156ad202469562e9023a840c04d72acfa09b60a04d73695a59a44316ca2b54e18a83a2c9b978489bc671dea69d)
(k 0x9d08da095a4d93a20c2628138906ab26c6d34cbfa991613a8cb148d35cef4b083a58ef3b4bc45e6ea2a52276a941a1a2c53b2755b97a1c10b53558ae8c9324e9aea7))
(b 196
k0
(b 165
(k 0x4dcc51535aa7452d8a0b598a46a6c5c750d16129c874cd51b5892d4d4529d1d43696ad89156e83170bda28b52f416b55a9cc52221c54e5a97a62b586a3311)
(k 0x156a714e094a764b4b4455307d5590243ad6bf1d))))
(b 152
(b 162
(k 0x464a5c74ab4844654754e3b27)
(k 0x15f4bc18b2f54cb3a5a230f2f50d12d9da5ea5892b5d2f52a8e628a1a74814b52718cd7098a265a8aa1aa58bbf4a1aa6558a89c4a70b5d453ac550c0c7639daac276c251a6a4d86e55ab6b58b9a707))
(b 196
(b 163
(k 0x11f4313a52952a1862d261e28a8184aac2461262c9ce5)
(k 0xaa91e8b4d4d70c5a4aa6ab29c2d4ab276d624ec531a7e302ed4a48f4f4e529e1f07040ab4a5524ce18a94d152d54d3a5152923d2d2044ed0c29d5a41c65e309))
(b 162
(k 0x14b33d5326ebb99ea9c4486a8e10f37394a320ed6c5aa60d6b3aa292ac4c528499679171d)
(k 0x6bac61e8ca224792e84bc4834740a9a74d6b1679431654ea22a0cdd1d0cfa8ac2a0a23190cfa8a970d8ba1301)))))))
(b 124
(b 108
(b 165
(k 0x54d113ec4e9fa52a9a839669491a9aa5e88c7c0f2d78f8274cb615051f8b84ec7e3a1b531476232b)
(b 95
(k 0x5464a8b8a1bb56912d118da1e8fa324fd211e51d4dd0f4a511464a99264dc7dcf074ac909de88a7695a1e4551124cd78fbf44666e958a3ca636bbabefb)
(k 0x20f175dd2f14afd51c4355a859e27d91a42c8d1f68b8da97ab4e73557c3b60e889e31909b41d0f59a4a8c9ca86a1676a364450b46ce5435370adcbd532dc3dded7)))
(b 117
(b 95
(k 0x9f43de29ac04fb1367dc74e74ed1b48c954bd293bc2f50198a4afd07727c9b255660d69f0772fa4c9549c9b5691b1dd5f07)
(b 103
(k 0x76c744f9170d26c972bd251e4b32f5170da398f29396692891bb5256b8851b47749e3307)
(k 0x1014fcdcbd2bc135fa85a0252cc4839624a9425297a10cbd41d011e53e458f14055e6d1fa86a6a92a168c88fbc5174650d809f67d)))
(b 107
(b 96
(b 95
(k 0x222fb3f44adf67340425c6f7e92383a3299a3680901465077d9ac22afd8fa2e8da0e83)
(k 0x41d193ed431f62466b20cfb9b841e1a88d45153c891c1d110fb91a22fd5ea3c3ecd64193625f1f4751145c7395c04589333bca520e6e8386b4cc9b20d5e8d8fd405071de95c452346cf2d7))
(k 0x88bec13aa73da2a378ae3195efd0da98898b5c778e97a978a12f623010839c541444da4a880c2c6f275364054e0df0157837ccc4b2467d98cef1144f2551eb1))
(b 96
(b 165
(k 0x23e8bd4d35505114bc47d3aafa5ea093698a6a42e232b)
(k 0x88a3d352752f1069aa4e50d274dddf074550f45c41a6a21e8d2b4fb4451e0df0f4ebc406b91c7d1e778e64dabe88830a6d2393837a348311d3afd))
(k 0x8d318da9342c952bca71270121677923444fb20437a746550dfa13136c449b45e02a5)))))
(b 130
(b 117
(b 95
(k 0x918ba4afd554f1525133b519089a8e5e8d92e938ee25eb5a76938eeef46d198e9fb07)
(b 103
(k 0x76e45df1d505354a517214b3464475de42a329297b4ec24aa397a769bbbd052d5db07)
(b 79
(k 0x788da3c9fb0d2027e92ab30a2d553d59d041671342de22ea92a45fb31)
(k 0x83acc85244953c5253f51914a0a34152a78a024d488a342858922311545d59cc441d66529551134c501585830d464ed42c44dde8dc1d46262892449514698c35192856a6d))))
(b 115
(b 108
(k 0x167073449d46c3cab446d2e3c8ee448974092b0d10da9a8ea0a7697a3e8ba228d9da4460a2caef83888d6c44663138083c93a72a8b2b26e9ec15fa91)
(k 0x216814150106f7792e3ba027695e82a4421b1319c8f77a025488dc1d014b95eb1))
(k 0x5053e4891a94c04ef27448a3e87a429ba528ca2a8b854c4cb386a16f109b4fa521f52286bf51b)))
(b 100
(b 113
(b 165
(k 0x97c44a5274f14d5274c45062e88a1b2b222e7)
(b 102
(k 0xb69648143d1b4f44849ec451b4950942e4641a1afb091a153e292814248356bc4222a51d4852ca16229021029f2953afd)
(k 0x9fb796cfb46c27dfa8395b2720c5690693a042c5e25688895c87738e744c7d8e7222fb47c47a8a4f234fa3c7d9fa529e29d)))
(k 0x162ed0912d9aa4996236cd4b321e7d89ac6d23769ce54a04fd09391a263d9f673872a4f2344d3520ce72ba3c529f6769e22d4812660e9d1064ea2e76a52a5888ad5cf01))
(b 94
(b 117
(b 95
(k 0x276f14a52354d45494246ed3bc152f16a338ee4192f0105954cce0beb55192e2469dbb64e56c929673b3bc1c4b57a18c81284bd98a024064afd)
(k 0x2db0976a32ab405253f449e127ea033113148a0e928495fa9142d071fb0d55a3222eb519c971de027d09dc1d5677a3a82a4e26f075150b495057684ae16ed415072ce32ad))
(b 113
(b 165
(k 0x9f43996c26d141b0c2c436d67396f47c8339e5699a972f)
(b 163
(k 0x2469f0ef4fa7691c9c18d1a9194aab2d419da65a922239069d)
(k 0x15f2751511755a4a8fa5e91a7b074348f49c49d5a4e893c4d2597a7a2ac912b51b27c8f39d4788a1aef26a839568493a2050942d2356885c5e1af1)))
(b 115
(k 0xad294b122e9d96a73a0a45d0b41523769df35083c250d4bdda295fa73c9c476768296a245fa9a819e76b5204d583a749584ed4d6a99a96282ed4362f01)
(k 0x2750542d2f474235418b93e73a3b0109dc14e74e956fd))))
(b 88
(b 184
(k 0xe705748a567384e9aa661ce7eb4ef69719d3b22215f7e95c8594757cab11dfa7da6a9f95a128395ebd15651c0af0ba3a3f514d51957d63424a8a32fb95a661fb7b4650b4d4bdabe8eaee97c352ebf)
(b 114
(k 0x2a2238dea392f2b4ed07085c1d0fa89a6143b4ab5374f5533f48da3a2627e3e889114ba66ef)
(k 0x529dea31d46f204993549341cb112b85a027ea86738b4c2d0f0ad276a249c1c41ea2af90685c45de99af53b)))
(b 178
(b 82
(k 0xa528cd30a580a5d3b047809e289a6673a0aa9a365782d6477ea1680a832b0817ececad54c83c6d56bd0ee4094656a362f51b4fa6220282dad2b46cad4ba762029d1f4f152c4eced052b456c6d56c5)
(k 0x80a9499204ad39c13ead78a0e9d9ce829fa45a024150125c466823f53b4b2b55ec5107304ed4d51912cd14e90220a9d4d43f53ae7464e669851b047316e02b5))
k0)))))))⟩⟩,
⟨⟨(b 153
(b 102
(b 125
(b 160
(k 0x26e94a9e97bcd6d35d234c52b137a8ab26b98e149b1a7691a3c94299465faae55c5450f374a42bc8d0713)
(k 0x1a4bf11348aecb92cc4dd133167695bc4db043906bb9799e9ba3ebb89ba3c9b44c6721d2905d43a36831ce77070ce6ea362b972949132e4675d9b64b8ff15c672e4d9479494953742527679af23))
(b 89
(b 185
(k 0x48d1e949b248ce35cc74424ea39a529aa3ac514a628c62c72338d7289a52db)
(b 191
(k 0x26e8399e5da7633a7a6938c534ea9da467193a5260ec5374151a4c8d62718aedb13b849b25c89dcdc84a6eaba9b232ce26f1)
(k 0x29def1333ce3274a69b6679e21e67327463638b349061639723a9e62ed3b3c46310789bdd3b3d2a29eab63393a799b2ed)))
(b 119
(k 0x89c6ce33c537226f70c2cf35c718c63a9067aa365286738d2389b6c09b9d9d52318ada929ae27711529ee0e73b3dd251254ec8cc64ecf719c6d1cce389b14d9)
(b 107
(k 0x8f069539e228ef71a5c6b94a49b3d483264838a39cd27425b6889ba20c7318d32cf)
(k 0xb6b154d20451dc69191e5d92e23c7535ca31cd070db71ae58a30bb41eeb99ea52339ba0e3a08c4231a4988d292bdc26e7a24c1c26c9233a9281a4a7d62a7499)))))
(b 108
(b 130
(k 0x628f3034f5232641f58a3c9ea0a099e3e931fcbb1ec9196c879daf4ed)
(k 0x3eb14bd194993cc24c7549c99629033b33449d3b1e52f5e9464ca9c79a121e4c59394641cbf4a53abb36c0da7b24e4e8499acf17a4ca6a1253ab14f15b53a6d99aeb))
(b 114
(b 130
(k 0x8f0ff478bd43ac5291e4831dc3ca0690932a5)
(b 148
(k 0x24af510e4c98e76d0d030f2589da639333533418d76379069090e9d)
(b 160
(k 0xc6d121c790637398a5c90692a744dcc63ba461074b4ee2695d0c43d22cd091589661228725d763b88d90e4cacd06f3)
(k 0x2770f47d132644e887ac6971ce87a4a5747933230d16e8b32450344c79478914bc8346de625c5720c34a1d3abb))))
(b 117
(b 110
(k 0x2f4a2cd0ea8f07b2890723cbb3dcea3dd0746cc69d)
(k 0x3986ca74918e62d88e379b2634da1e47926b120e48851a451e9a9e6146c73b5032f5ae051489066f1fc65164671549b1f4692522c91e349ee3de0e2a8fa20c771f47941c699198d3abb))
(b 105
(b 110
(k 0x939d4eb43c931c66799a939ee6314f758e6718c687)
(k 0x1cc6306321e4e84a6ceb23ca71ae9390e21c99499a2378c633d3721d1b1e2f5374914d9b2bd09d759ae3452121cb32652943cf60aa8f1fca09ea83af4973b50323673a74c6bb))
(k 0xb2931ec3cd27498e6d92654ebd0d1409e6106914e83dcf263a04f3529aebb040a75ee9aa4e125310eb3dd02d140d4a4997a478123478ec94f14f4874c4eb40d9ab9))))))
(b 145
(b 125
(b 102
(k 0x1372e53147c28d77132744dd72929464e91728e26f749cb30b96791e7b9365f8abc4c4ee6a9d5d9ae59bfc49d9e6ba2e7b9194d47b35c739d96703)
(b 114
(k 0x1dc295ee81972a1a3c0c6ff5da74b304ba8dee1e33b3fd234790e11e31a8d76242f748c99414ef1909d9ce064e966d7)
(k 0x8b9eeb90814790e70922348ea4eaec4d5364782ba8e3223243baccf3dc3b99e41a2e4d9ee8148d72a535c1fd5a4d8e64994a385724c883aed2f385194d51743cf74ec759ee6335c32a6546c5)))
(b 167
(b 186
(k 0x6d5d9665ea648b9825ca5e5d9ae678366d75d524ab55d359dc7455d3b3ad499aa568b8b4af6bac5)
(b 179
(k 0xb159c74b5174a514471164bd0a4acc5955a614d502f104f28c6d5f847afd666797a9913b1249d51ad21cd7ac5)
(k 0xc505fab4f25ea3a292792f58a5196655962d726478852ae4bf3c956156736293216a5fa049d2642777f3cb14bb3b86294a79265465897a172c55ecb5364b121cab1825f8d23697a99475ff35)))
(b 179
(b 113
(k 0x18a8d2ec9b2643129cb509d58932398c2708b5468c66d871bae4e933fcb4a5a588b28ea4e18d8ad9)
(k 0xd924c74771495fbc4db23ab124a2d8ce49a64125e2189622c9262fd271dcf1184d23dc6cbfd4949ca4a56879dd8a9d))
(b 185
(k 0x23deea52ac2931d36cf752ae47521ccf0409e4ee55afc6c8b23c85cbfcf72ecab6297e9d2643c88797e55cb42baab248bf41d5aa4c7502077a1afd326dacc13abb6c97e5a9eebd)
(k 0x91164f11e435cee9936c1cf69499327fa4e3fc8f49db27baf4690993b962879b20eef13dc691353c4927bb15074e9b60b955a04bf10e559824e9a47536c3c5b27b93ab148846bc50f3dd7b31)))))
(b 157
(b 113
(b 132
(k 0x9ba1cb13147b0815d926918f60ea9d418e6b92d44ecd63aa263d8e621ecd465eaa7)
(b 90
(k 0x23d0eb92fc834accd15cb510f719c24ca2231b14276bf4396a91cdca71c68994795a6a8896a4251f27ab490f199dbd4222cd5397e5a8c6e7)
(k 0x4ecb929c38e324d98a5d9ae4c99a47844d3b58a1ce35c830a1d4e044e1ed79dbd4e75a96c23d622397e08f1cd724d9aeb1438aed1)))
(b 105
(b 125
(k 0x1378b9ce91a3c6b35c47844d566721d226b93a0c7177395a46aecb309d5a52e46a566cb148c90e1175d99d563984ee2e87479d6b9)
(b 167
(k 0x59275454dce723244ce33dd2b43d175c9ae0abcee2e95c65ce3a9174ad3b1175ccd5ea61)
(k 0x13b5c9551126e614f41ef13204f31a8ab16cf30ab1ab651176a448c922308d22431973830c6572b307bcc491888bb047cacd2b9164673b4c201a6924cd933421c939d91e7bae67a9d)))
(b 89
(b 102
(k 0x3dc4ee6e319e6d129c9d0889a4aab90b9279371a58e31946d9098c453d7b8c22d84dceac72e5b2205071175d98e20e7745315a313)
(k 0x135344872b413589cc4ed40ae4c70694e8ee2049d9a9c60b37ba1ce31dde6bf13a5d889a3c1de929d519e6c5))
(b 125
(b 169
(k 0x51475106276b9348baab22e3a9569aa1e79b14e7)
(k 0x156ad2fc1c6768b902b9304e7119518ab28ce2738823bb145697e12e51b145ca353d559663b93511391a562ecb99d9eeab35cc20555caac9b274a30a36297659d050345))
(k 0xd2ab304b3514638c23c966bf04d5eb033083b55abf3c81855aa2afcab5982bc1d450ec4908cab4c23aaacd763a64d9076bce0eb6a3251a069a8b6a04063b29250220a8a774453ac5)))))
(b 133
(b 155
(b 102
(k 0xcf23c48e4ab924e8e8c24791a6906763972931365f97231d3d41d9ed1)
(k 0x49ab52716cf32446943c23e8697a3292a0e8b9e6bf29c92a4e7589b41d1d45ceb49c6943d02b50632e52723e3a1275c9548f19cf334893ae5260879aae48f2fda2b1))
(k 0x774c4c13d47907724cf7409e61852b24d56c709ac3d625a86270818d9eb126ca72d526bd26a06d58bad72609e655b44b3))
(b 125
(b 160
k0
(b 147
(k 0x7dcd5453cd3d28a5d9ae274f358c75251355189499ebb3156252820d4b355c982eb)
(k 0x8bc9c9151418cab5898a4cc7445d6248ccf4dd1d55cd42937b62879d154958851b153251d170c5a8c8c991e6a8ab643ca3a4ced5707)))
(b 117
(b 155
(k 0x2b54530a9eac499091a4903365d61dd27364a3aca81cedc624e7ab8cd7464998ec9447a3a9390f3496a51867c8d0f3cc8f49ceb499fe28a93ce51d2930f3b887d0d273cdb307)
(k 0x15758af4c72ac9116d7182ed327128c816396a589563dcab18cc7524d948849c750f364f75ec9429e8cc767a21ee313b4ec74eb4ae4ae1))
(k 0x11d494e1464d911d87a4e6c976b8a464cbb4f71196ca1e24b5d04ca4e8e7bcf45f99a81a8a288c613b43a9cb518db25150f18c23ed27b92562464a735d2523ce313b4d94e933dcbb4cc75eabd))))))),
(b 160
(b 102
(b 202
(k 0x19f3129c5163e72844c7ce543cc51c6631142c4959e8d9025098ac70879cd2d4e4fb3fd2198a3685839cc50b92a54bb)
(b 194
(k 0x222a72545f18c5dcbe82a24327115390e0f14e8c23aa4525394812852a47d050adcc5e6afc451253)
(k 0x3a97a80a24a131e3e534eccf089119fe7299f57021e3e534a889a1d1b43d574153b44afcbb0afa8725829059598e888a4ca4b90bd5da23453d51b8f84a94d5f31ca7067afa86bb55e26fb)))
(b 99
(b 191
(b 89
(k 0x47d6b14d1d3ed5f38c8fa6e8797eabc44bb08dc3d768290e8e9057d8319548754d378fb5c94a2296a3e908891ce1f47)
(k 0xea389020c6bb0533a99e8744acc18ad75d831aed12298d2408e29d25424d9e508bb22c93284716294ec70991d52a4397262abe46d76e5))
(b 181
(k 0x47d0533c82a3e5dcf50116994a1e9b91b7da3e47e032510f4a9f643d7688a0ae5)
(k 0x23e8746c95415110d758e1e82a36e512982a6e7aa428dc9414d0e63a225d9113ed4955c53b1cbbac9252440f45555dea4cb95494ac4c4dca6a39ae12699444bb35cf52dd374064b0b)))
(b 114
(b 107
(k 0x3ba6443a2479077498d23190eb92749701f9dd264b8c60d65d18d1e12a5351c890ec8f1cc634ed0b1120f9ad0e91)
(k 0x791fc6b2f48b23c990893ed0e4b89d25c8b21444d16c76289525c9303f25ca63591f4527aafa1d22a10959886324d3a5bae4f5))
(b 117
(k 0x4a4c742cb90ea03ace63e7da0a935e90a63a848ea22829f61d4bd4aa166381fe36632362631f46cc6d751d769d)
(b 130
k0
(b 123
(k 0x3c90e7706b47526a123c971225e9117d89110f44a268e9e2bd404e549a9c3d94e3994209735cdd0e23e3c9dc8f29cf140498a3a8988743c750358c4aa22d164a80a2526b3)
(k 0x10e897dae40ea531ad264090ea125cc7264132fb92adc11e997d8e606735d5cb914d4708931cdd0e1d443a263aa02892549911348a4a8aa0288898a64555b479475018f9dd26b3)))))))
(b 148
(b 170
(b 117
(b 196
(k 0x13e4d8d61fc7cb18e61f93635a5c47262a587e35aec18d365d92aab)
(k 0x33c2aca192a2693b1c8f1ac1372b55b064b8d6a5c448e91e35a269396523c9d1ac274bd31a2662bb29a4f9363594b0fc9f509571f))
(b 96
(k 0xa9aac955bc2ad8f4725c54d7aa39ac142c7558f235cec4ec471f)
(k 0x4453b09b8f89524d7e5392e5b9764c93147d4a284952ed569115612aab2fd115091e5dae43c9665d92e4c9361769140d3b24ac7558d6cf)))
(b 182
(k 0x2acf50c53a94b3711e55a524f852a3c9b274b99b8d66351c23c9f26c99274c65094e5eb5c5990f27cb929c99294ab455ea4ea62474bd4c4ab7e8bd23c6b85832a245292a50912c542c992ae0693)
(b 176
(k 0x9b050b1e22ab4ec8f0ab8898a4fa1680c9c18e6399cdc4a8b699a7619956931ac4eeeeafaae4798e254a10cc5b55cd6bf)
(b 164
(k 0x13128e988a3afcab35e3a94a54c70795293e0474fdbd7e255573b2ec5d94aa39ea4ca526693e15f62aed3b33cc727d5727)
(k 0x4892a638d694bd50151c1ad295faee9da4ea39ae80bb4bb252639334d4c735c9698f01a28bbaaf114a4a518ac798855dec634dc27cd64992e4e956bf0795b92a47926d79d97703)))))
(b 130
(b 99
(b 181
(k 0x3fc9f20a18c1657682bcd372548b989fa913d4628fb0a14aa3eff46cfd0ee9d9770548a03250f346cfd87a564f9f6e5)
(k 0x81bfd050915dcc50b394c711b256067a9227288dc0d2b3d4e56f872a7c9103daee6682b1662859294953347d31075ac92a72831ccd0f1cc9f62c0e7711))
(b 117
(b 112
(k 0x858dc0d253b499474e52443791d3fd3b20f1b4584ce3f07474f13f449d3383bfd1b31a7495)
(b 109
(k 0xa49fb03474ed02ac764a83c14494b223f0b4e4ed83942c7216328da3a90a031ced2e85286064889dc152b769cb11)
(k 0xff4aa0a08f3aaf525394ed88a8413b07474a18f87546c7988932475074c41db07adced0182876c3d11395033c52ab5)))
(b 108
(k 0x50c44fd01e677033b56e3b5424a9ca809329f04d92abd3fe3ef508957dfa4aa9a4ca222de0e5084fadc95476771b0414a23aa7d6e438ee4292a214451d4951e5422753329)
(k 0xd69d46c9490e2728dbfd07414ed8ea024ca8482a068fa165090a7298e4a9da4ca7cf5))))
(b 124
(b 175
(b 99
(b 167
(k 0x16d0b7224798d95f51e67270b716493ac9424a84a9e5133b10a508b22144944a0331)
(k 0x225552163c942c74749d87dc6d3348a0a80cc44ce3a9d98a508b21f73151d0f2550b3cd2212684ccd053c96f25))
(b 102
(k 0x46c93b5a54612629ba0a8da562a9160c73b79839a6c95929ca91079a45da126063098e8090572a4aa12927989581905929ca1e691494e541662424f312982c945a462aac0e7689)
(k 0x692261279a4e8d9f6a711d1e52210e9b18d12b30a39d4875ea1e4596680a844490a0c66b2069f3956e175424a8eac5)))
(b 157
(k 0x13b04caad8e3c977093ccfb089495035593e5b97305)
(b 169
(k 0x51d572704cb1c95244b3559ca7699a8eccc292ab4d8d629976216ab21cbba3c6c132bb1d56e6693659884a64c52843a92694a5484aec8755ced05)
(k 0xafc6c9b524284614054a4893e5994e5bb1c6b0a54b9363155643cec48893529ca7d9725997a5bc1443cab629666f9f6bb))))
(b 112
(b 117
(b 169
(k 0x10a9ba29323aadc950ea4c9220ea9b51cfb429beab20676a629d876cc447536af831d167739164958497b4250f415be1571b7d8ab42531116fb37d3ba3a169d)
(b 175
(k 0x156fb46d5344c631ac0ed8dbed1355a12359361571b44c8f26cc75f09b3189b1ec3596e5298c31aae133b)
(k 0x57e63094e50b13942d3a79a0a87a2692cec49e8e37c632ac448f652957093d4e59d9f6fd)))
(b 99
(k 0x206b9081c6ebea39e689424f51257daa6a3a76913942ad228d9ea72972fd)
(b 102
(k 0x51d3b076a648584a8e7292b070858383ac455f41c995e9da469ca4abd4274ea42913292e4515f66fa829a9fa067788fedf9da8e9488494d3b53d5f51c230e5b5bee0e91)
(k 0x48c9c952be9da529d0fb3a9e299))))
(b 100
(b 196
(b 102
(k 0x31c1d53203a8c58e992f4814d8b23293f0722441d224a93ef11ea1126faf63699a2652a52848e609e932cc8908c734893f11)
(k 0x4447325499844a84b32551d889fa78a4c224fd499ea3986648a3a25a94225267ea7c99))
(b 102
(k 0x4888dabebd29452a369131cb24252b04981c6d43113c41119ba4529474b999a3e14542d8e991a481285112f51d3963707)
(k 0x2372d47c8185169b0949e6695a3b112667ea524aa368ea942133388a7cc73c499)))
(b 175
(b 117
(k 0x10947d332955712639a66829d44263e4b9e68da4e6caae5298c3f8ea4490a2e92a9887f1d461174892f49f8484a93f0944ce6ab)
(k 0x99a94bd142ab4244496a5592a4694af52dc2ccd228ab54c4d92aca5255122d56e7507b998ea5086918d2d11334bc5290bd2ea624aa25565ba441d526319225b8e60f27518e129f))
(b 169
(b 96
(k 0x49c28a4cd947c630c755a3e76a12489ca75)
(k 0x24d568fa640611eb1d565a97a8fbd49d0214b34cb1d563599a4e97a4aa44b70254b6995a9225b8e6668524627696699559d427606272992149d5aa62769425e844e8a754141d6ca39a547f13d56c5))
(b 163
(k 0x26f450a2a4e8f1b4acff0ea1992e52c25210df3a9ea2dcbd476d290c7c2530548891274851758a3a90e26e94c1512ab)
(k 0xc540cf5414f318a55b0e2f49d2ce6f1337c28b1f4cd8a122c74dc673d49527d5709))))))))))⟩,
⟨(b 145
(b 179
(b 113
(k 0x10ef10a75895643c7455bdcff11e4d98a31972708995a9064690e3fcf7559a418d2767956708ba4396a53a4c1c2e3b491e419fe939d618c834ed273ac469eca721d76d9)
(b 95
(k 0x51cd73ac4ed4745e1e10ec12ec8f2b5b36512b524ad629620c6ad4d5455d8c46c962829d6708cf1dd6a524d93dd054d5215d9c723)
(b 176
(k 0x837f849bacd74ecee879eec538c87364b309375ad4a70419dc87ad9265896a10ef75588ba8c87385236cae49d8812d4e123c99689358790e485ee20d3b3dc9b21db2bb)
(b 185
(k 0x75956cf1c26ca461d65738d233dd4a1c73b48d571750533ce13ad02b905d234ae6b8ca558485ee2da94312d4525eed93ad0223aff3dd32bb1fe9aaca7084ca960aa4949265d6c5)
(b 194
(b 41
(k 0x10f4054a23d6253b04ab2768091a58a1e36556bb15a8f9d69da0a0eef1a4b144ede2759ae55a02b5)
(k 0x538de419265890e47ae49194a2e9ae43aec4edea759aeb52029aa92c516a67976829ee3dd2b4167216aab1dd7d544d74050f5986caeccf2c41dd76b523e4643))
(b 203
(k 0x594b18eebe9565f2cd8b5dc7ba5e93a2f510eed719e5d9066c90e314d9478a349d566bcec1dd9e439ae8b8d6b508740859ced4a4788eae4f758831c8c7724d3b628eb5a9ae55)
(k 0x1eed933c1dd464d96218d0e758b149906b91024990656a6ac522e499d6b5)))))))
(b 185
(b 117
(k 0x994d47d21eab932759c295a9243e6a8f2127b9d63dceb919269d099a3a5e9d8d9265d670c9c5a9ce8294a7fa1e3eb5c194f64192a38902498faab)
(b 108
(k 0x40a8d0948c2ae12cf24c20526eb0995d9d6d7)
(b 102
(k 0x2648999e919fe9dae53549c7baf49b35c6c9fe8e9a291a0a8385dc9ea33fc6321deebb)
(k 0x8d47aec28af5a1a0e93a6a70a040877b99e813ad7247821dfe5b08ea3d497fa0a7727423dfed936ca190e4c93af75d926a5))))
(b 203
(b 130
(k 0x519de3ec50bb2ad472ce3a5a90e9597aff)
(b 102
(k 0x9d9a57f444f547ca31b31349cb53dc919b24799e419eeff)
(k 0x2470921c3d61251d0d1f54447d359d9b213b78c251fa89328f099aa9fe133553fe46499d67ba9e9d0bb7f98a499621767aceceb48d326c96a909c327)))
(b 191
(b 176
(k 0x1354045da1e7bac4d72026b91e9c9267bb145d9ee41a2e6d936599aeab0a35d9ae75926b5)
(k 0x49d014acf72ec1b2e74796a9aa4e246e7808bb55cdcd7067d1d2f4edfe75855aec5dac4e12d2aab14c118a0e26abb24ce1264c10bb9a932c541e469d147939e29d9d6839eebd))
(b 209
(b 95
(k 0x939b2ff24cd13acf710647a268f8fe4b94e49a565a8ef23)
(k 0x12324e6b8ee4396b135e44ae023e91a4d4d923cab7f9ee1a49b21cb52acd924c48e027ba568dbc85b26c8d21c931232ee02d91c67fa766c9267baacdabd071195624c8b1574a58095d559aeb3))
(k 0x2ed1f35d35424294ab5986296a8123caa6b85a9549941d3b6d))))))
(b 157
(b 176
(b 117
(b 76
(k 0x15ac70f738ae2839f73112baaa2b1933424c816099a4553a22b4335d0768a2349051c8d8230a02689f735)
(k 0x20d475135c4455647972555464d8a4d5447c8c6f49b8c49ad42768a518de4982fd15365aa1ed9))
(b 110
(k 0x2049321c21e32f741d0f08fa49c695ac40839bbdd0e8b84e2ba465da1eab0eeb529a608a8beca343dee838935dd0929c8704f4990e3848740a0e762cb514ee2ed9)
(k 0x8713b5d88d206467d99ad92cc13b6893abb6c966609264f59a4cd141b2815d9460bb43b44b138c575593249a44b50c26692624d6aad1ee53a2e4c96a2ab3b3dd0745d9a256c72f51141d56f5)))
(b 196
(b 158
(k 0x1b248d25555bc55841a9c5d6c96666cdc3662ee72d4345366685898d56a396a418eecf1365591e318913dd0f4b92624d6a2edb2c5)
(b 179
(b 113
(k 0x5d50f4e4f70ab2ead246906932b4c51ea5697258a727398ad9)
(b 194
(k 0x242d9069234816c90e4c99a5acd4b3304c506cae69295c548aa128ba4621dee53a568784dae5b2b1)
(k 0x5ca8c8318c93314102b92698a18b15688bb14647ae4d75889cb14ab2c45598a58b3c8baee9cade7ba4675ae487490936796218c774e572185156296e9d)))
(b 152
(k 0x27418d024389ba5daeb15542767acd2727ba46d9)
(b 170
(b 203
(k 0x26eab3142eed958e4745454f54e4b48baa6ed952e469c9eb3506cadc77a296a7ad0c23d356294e5c96a8f84bc3d9a5b87729db223c9b20d577b)
(k 0x4d5553147910f679b2bd0a2b4543918a8cad3545531366f737))
(k 0xcd9e8554ca8ab14b709340a0e87b36925edec2ce6e5158751d173ac456d259b2287cde925ea7b43)))))
(b 76
(b 117
(k 0x2031912398a3295a2aaa98f371c69ba46668aa9aa3349232a2a6a4d4c2384bb4647d41cf73ad029d)
(k 0xad304f72dc20646b93d49bb9c4ad1f59982839e641cf3304b94ae92102a31552d55d1f18337274eb3ce32cd2462129bcad7739d9e3c9e65da5e759aeb5))
(b 206
(k 0xa335c4ae6e719f6759ae690b19b94e7d9ae5c94628c833cc6335d56f70836797295833e56553cd5651b443cd235398e979ae62972758e72c4ab2759e93020d767bc64e79b97251a567da1ed9)
(b 66
(b 132
(k 0x464f708f56f169baeea590671977173eceb0832ec8f84ab6a19cf23)
(k 0x19af709da29ce39e6ebdab679a5c84a0a73a2e879ee22ee7425234750f9b8314b14bbdc9b79b3c21f09a59eea1a3e3dd0f62d6391a62e3))
(b 216
(b 56
(k 0xc705596f23a29ea8f99e2470935ccf95d24126e7539c6679b2bd0e78ba5ef31197ba5624d6a293233ddb337)
(k 0xf6a708367b14e12e44d94e2599e73972b128a5c9ced914e3dad44ad066284de3f23679ee7197aab))
(k 0x4dd56b99b253af6f74152f38c67a12738f2106f779d2c3351fa4a32989ce364b59b95723)))))))
(b 159
(b 169
(k 0x58c576869e99a33543a4a4f3b11e9e9ee9d888af59ae711b53888c3dee7d9d69397b2acf7525694d6772522e1363192727087aa9b317494839d8ee7dbcc9b8bda8d379da7e272ab8b9e675a4f13)
(b 125
(k 0xf308151e4a1e655c95159dbf48a893c951544e767ea52eb0bb92892aed1e115aca8d472ed375163212563a0c44d3b2eaed56f71e6389226d843b6cf3a288dbce2b17)
(b 133
(k 0xab2265e87baf55617b3b79a6b3d16a589ee44d5679d244569a60a8a5e851a7af745c79c75353ad6319)
(k 0xa3bdd353ad174ec8b9f631926479561ef1138e9e444e393893644ab28e55d3d399dc74465ee718cf3ee3a75a72276eb475472ad0f147a7b8c4ed4755a3aa6a1ef792a2ec5))))
(b 147
(b 125
(k 0x4a64a47bf48da525aa76d70a6a77256283bc65012ec8f5cbac9b0bb489f641937170c1aa922929625a847bf5713052953517629b723)
(b 117
(k 0x38b8cfd2f4252fd9587e9d6310b2a6a77233ed272545c691559da268da1f07191466ca91adaaa8b2bcd23a489da5d1b38c5553c83a77231f4fb10191a569d9de4b1d)
(k 0xc14dcc74a4495c6b9474295225a85a9dd7255b6c92a3a0eeb94756a60901465274dd135244058f236cc1c808eb38d2329d2656845e028346ce72e5b2bd)))
(k 0x1270f18e5c90633e4a5eaacd106897315246923ccb70837b99eab92982a5))))),
(b 130
(b 100
(b 182
(k 0x5acae41b7cf9475930af271dc1e4ab12ed695a7cc904999d56469025e8bd495311f5372750614980c1cf53cd8cb1a9e7ca8e3ca4f1b)
(b 83
(k 0x15b4dd2b03ca7d07a2a6280a32a7c8d630409e68a7dc5c8ca8a7c8f2409965ec9c2aacb33a525e84fbe4c749cbd3c93b1b)
(k 0x495d2df53d633ec247454dd3ea3c6c46d56598b6a3a4b271454fa56b19be8ca02908b3276621e4bd2764e2cd27444a92f4614649d4744ecc6378d)))
(b 96
(b 76
(k 0x3bc10698cde0a7c898c655f51e4e7d9e75b47c8f8864288cba5454553a9ba4b2b)
(b 52
(k 0x8da14a31ec428f23d90e892dc8b0da459ea145599c4f9a4a4a7d28e3a51f4c6560f347524f953d253cd1f2763683)
(k 0x659068f9f31b4ac073a4a548912e362562193a8fc6d0628a953bcce4585c1f4ce525313452555547474b2292f92551941d1d42a572360c87)))
(b 102
(b 84
(k 0x778768ba56a59075315b93a568d877d7494c6cfb2ca861d305bb97c851022195224ec73c8714293acf23a8ba62a1841b7d31958cb1e636f7)
(b 68
(k 0x17c9d33c8122c850934ddde58e3e749ee0c6f78d9f68321a3e6367aa3a74a4a8ca5431d1a5ea36598f27d)
(k 0x178416ef2f4ad1b05cbe93bbc10d065ecf74591a1069d20a7ba2d1f2fb3d4b10733e5e7ba624288b3be4e0fa8b9197a8ba3e0d165a2c93494bd9584f24c8549ca33be3657)))
(b 98
(k 0x11c20e4a3c9be3dd4b20d16571fc2707d3c88e4690687098d4c472064e2cd39405254565e05f9ccbe36ef08fa0d4a40a1a498734e50d6289d5993747d272949321cf277)
(k 0x3bc850a53b8fe1f8be3183e149de4391a1dd069d434f929646aa46897a368e2458fe428639e4485be3b8c68322d523380f3078ea2a249dd21234834ea4cb3)))))
(b 100
(b 186
(b 202
(k 0xf339acc9d16c3a58e86a4a792342235b4a51d7c8cb9e966988e98c97a850df46cf71f08dd47025287350a7a469965c8ad9cd7b58c7b2d49303b1ef171b4f4f2e5)
(b 184
(b 149
(k 0xe9afab65727d1d13940ad45969298a829da9ea89271b)
(k 0xf28125d1b16c9f24c12e3cba4ae499f6ba95d5a93e51531435198de344ee2a4b825f535f4dc1f6bb5b2b849bcd3e0f99ca528ad25314663685))
(b 178
(k 0x1454f5a109e94cf3594a511276cb19695a627ca3285125204f246881294a158cb9ac8a18888dced3d4c596e5)
(k 0x27a4b9e6465a58d94d530206b38d298ee449960e71172d7c46d563c92e6f91b225011e4e5ac91b395961d35b10a49c6e232f))))
(b 196
(b 180
(k 0x28af328d8757c831261024e89c7912cb71e69293a3caaca61271114ccb2044b27cb7275073713116549c6aa242ac7171194190e275253992747)
(k 0x22a8723eaba8e6fd449f45c4ba8eb193e8badc9315f918a6b1906499638baaca2a6245d6b48d2e888e951551a3864a0d632851548d031909fabaf69b94a7ab52f3))
(b 146
(k 0x4ad374551105bded19a2c8d2f4840b788dee46a893a28b238ca150114a5b9234c53741d564552b4dd458c8cb4dd2b44602f71638a8bdc8c83446a29084c622cf1272f80a8f1f)
(b 206
(k 0xf386cbc23a87405ee9196a45cdd1f59c3ce3680a4c0ab65c6e6e8fa0c79a36fb0e6a89063956e4992379a3f47)
(b 216
(k 0x1378da3280916f75ad2b065c6e6e51aaf2f1dc262535596e8c8a2dad5f3e4ee2db1b4c55127597171258da3e1071b5163347)
(b 96
(k 0x56c7324c28af37dc8d2b08daac9d3cd0624665d552b39c5c7da32749268d96e8f9f347)
(k 0x4c52347d3724628b2b8ca3f473cc1e68a798a509c872d4f3c5c5c26301919458ba2a7d9f24ac15198dee8eabc8c834bcb696b177288cd1c834bcf92a317474fb7ba2d1b)))))))
(b 124
(b 90
(b 184
(k 0x4ecdf2f77753cfb52d2f17b9da5e2bae64eeef27)
(b 175
(k 0x9bc65014ad2f53cfb2b6a58a727)
(b 76
(k 0x47d1918f0153cfb0bbc74476cb1f454ba7da742970d08d39bbc9c73)
(k 0x28633374ac1e53a509571f3ec40542468f29dc9c9ba32bb8ef464bbc063e3bd019788cdde4e21a83c7d054ec4ddf69dc66d665))))
(b 102
(b 82
(k 0x152813ec9d14a409f27d994e9131529f7113bc3a9f64094a4e9d2cb)
(b 178
(k 0x27d8c52ac61f8be2790a4b8e73b15c48cce889964292f2702bb2d2a4b98c58cc232ad642a225aa4624f235ad6332cae8b)
(k 0x65e2d172f12a11d43bdc65cecef47c8ec8ca697cdcaf886abe614ec85274a69789d4359622c97274858883394c8b18c3a6fe5725e47271378ea569184f54c9721c2790e4bd7e4efb)))
(b 92
(k 0x45b7c2dcc21f90e3f94c5b127a59ee8b9423f8ea45d27729cc14af349cee6303292c1e2a4b72047e8290e830fb3d87d9947745c59204e61742de0e309427b21c81294a622a5d1ec8121d069d)
(k 0x20d0280a947310293a8421e4e2055749ca5102830838ebecee9d03ca74a9254653b8fe10f2748cdf234953d8a510c1954a72c5cdf4581053a3f8f2a12dc651f48b234e6b5))))
(b 160
(b 76
(b 98
(k 0x13a5357d170adcc60239a2e9d8908c6411cc8cac73b1a53a5b8fc1673b4e9f680a2e8714baf8a5cc5079b9028f8ada062e57)
(k 0x5094a5ba0279839dac39ced4b404fb3cd2ec914251c9db963247c8fd1c52e8f3b4ea2eb9))
(b 82
(k 0x33a7631a7501147276368b9feb911195a764450e8da8cb5a6288846ed7379d9f26f8acd8cdf445772b8295be8daef5943aac0c69dc653a5ba027d94697)
(b 58
(k 0x2766728412a9d404ae286a143a8c4ecfb236ae90abbcdc7d45cce9591211d65a233728d1743aac8e8795ad3b55818e773745d12a398252a02509466fa5cb9)
(k 0x4ecb921c9308e2b90e8da8d0125c113634b8ce4ad2f45d0e0af6353e36ab))))
(b 178
(b 76
(b 108
(k 0x3ca04731023991652adc286629d13d5deb6a1a3292a56274a316c51235cb27)
(b 96
(k 0x969d0a298d3a5ba328fcacf309d9894a799f6514f9494e528e4f5b1251e4e5328a518c3b12c52a0d3a0bb637984eb14275968509d52b94e73b)
(k 0x52cec5153b1cd3a45a5ca121c4092a10e8115d4a07e439975b4c56b192208963990e52ced3ab92c61a4fb2c693abe91a869da72811f8814ed0e32c2750259d6d235acaea3)))
(k 0x23a7ca32ac4fa56873ec11d3a459ca799029719c0caab3cd3e31972178ce4392e2fc6d532c6529162389f2751941450ed679a8f634b84093b77464593cce5438f32ad6351ce550e373b))
k0)))))⟩⟩⟩,
⟨⟨⟨(b 165
(b 113
(b 100
(k 0x8938c5de46caa166127d1309f919c624c8398d4c216fb91bfc348aa58820d5531428f2448ea27c4fa0cb54dc20e32fb3d62685c4422f3367a5e4f895c5c938888c9cc9f24c49b9d0991849bd5c727)
(b 96
(k 0x11f98a2444c8e50b8c318e6498d6223193ed12cf04789912779fe104651d489679132847542dc683)
(k 0xfe41ae43bcfe7590eb51ace31196796a41a4c8b11a0ca874adeea991291845a12833d51971a4e5a9deab)))
(b 125
(b 112
(k 0x2059e7a9068b0fb39c41e4a83599165a9ea40a644259e5f9ea7390b2dc814c4b51de6e22ce793a5c103192d6268fa467da1698a52929fea3)
(b 148
(k 0xea835c926a5184712c499812e268141a5249a8c205278ca5c2a31925a2a9b926529629f)
(b 184
(k 0x49d164f845a94932c49f3e89f13e932345338b3ceb3045f0795a9724291a458b95197e1cd3e77)
(b 76
(k 0xb9264972cc9f09f7d92e49c1c2fd1552932226814dca2bed46f723e5c8aa252ff5192e4590b2649325e4aeb)
(k 0xa343a6b1325c77a6aeb04dd0e8347cff25eb273bdc9f16e5592620f1942c8c9ee8ad65173293e24b1d194ef42d314a66acf)))))
(b 107
(b 185
(k 0x13785bdceb33d270cf3094a652645f471265eea09427ea528e9dc3de6267a2e94a245392e4994675830a4c891c4ee4cc8c12c871947b4c8fa4494607198a254abb)
(b 209
(k 0x12723474fb3fd093bd1724e8ea22308ff838e2792627ea228ea2e262b533e4671cdc22e475c9565a942978d615152b8ca14197713)
(b 77
k0
(b 179
(k 0x24e310ee52956ce93eb69c4125763e91249ac419e73938ee18b3a0d7371f48924a844c879ca45090e3bcdc932e4838ea2a0553ccf655b3cb9938a720e2661)
(k 0x4f94a7129c9924c7d0fa49ac4b68d22a906189c6498faa10a73493307)))))
(k 0x56c7108171a2f133cce7111559463b85cc9ca32dd03451133acee9797629e46146b94c49f4a55949dc71512e3fcc5205464f92655830a63233fd134452753c1d25))))
(b 159
(b 179
(b 113
(b 100
(k 0x28e7ba24ad38c49e7244a27174d4859027dac31d044b86762a88ebec5746d0b11)
(k 0x30aac952249f44428aad5f95205741a2c8946d56f707313b39a4d5a3e952419125a8851c4894fb3c223455697254895224834f83ec2c8920556e3))
(b 101
(b 177
(k 0xadbad0b3dc12659a48aa4590253cec3edee75c4cf3)
(k 0x45bec8927d0b44c45a2688a527e9d68bd555d0a72adf62ba165a88baed471dce3224eb112fd23a51a2e5540d143cce38e97667a2e0ee932228329d0909f32903179d9d735))
(b 125
(k 0x7d47414afd9d9621ee9d9c6818ed94103138ea527e99f553ac2253b3dce33885d8ee5524cab25c9940d144aceb4a62685abea399e5d9fa2b25f3f43bab256bacbb2ca52b8e7715)
(k 0x1831d08160a7e9ed14512247f9e687840b8c8929d170c588ac68d9867675a8b35055cef5a0c2f738d273ae9a0e6a360ac315))))
(b 113
(b 102
(k 0x4ec8746c2150b89912f74d48da3e7ba2e7da128588ba04fb42e26a7127538934550f8fa2e8591b4451d45e26e3)
(k 0x29d27474fb45d133acf750c33d26549122556a4597e21c49e3e9322d5a0a68b9c639c9d0944d4e810aaa7711455132771d3f50b24e9da228da273d5397ef3))
(b 125
(b 158
(k 0xa395a44aac83962227154e53d085aac755241d1d55aec93)
(k 0x51d262a8bc4d0b3f42ee267191667c74eb2928ba2624285c4dee8e8439165188b5ac4d76ab0fd8aa3a83a2e0f6a928cab44c8b45d7727))
(b 203
(k 0x67c44fd45ceb2268a912a692747d0941d179a9fa810bb33c939da4e225c67b85f2ee26ab044a0d5622f453ec89c55075d926204893ed4ef3)
(k 0xcf1079c9ee719129aa0442e26ab10653a16529269c831d3d3967bcc9f)))))
(b 163
(b 179
(b 201
(k 0x9693a24a34442054ea69125589327e2279a14eb0834086288840b04894585a9c45d46e4a4451b7999ea902e54f3b3ad1291851e36629f68528622bd)
(b 177
(k 0x176cf314526be2e68ea1a4660a5e5dc9c2f49f758735392548d9e5d98a06167d651b4dd291765393e62d1d073b)
(k 0x49c5c97a83aaa50a4b214a51b15553502608a32a44a50a4f952d12f4818398a4494288d4419ed1b28b19ff2792a0e3690aaaa375d)))
(b 185
(b 109
(k 0x22c6513e209e4bb1f4311c45f6169484fad51b20ca5ae83f8f62a079a49068d2845d1f471a2aa4c5)
(b 158
(k 0x2531b5d9f6a9284bf24c41a16599f6a719e68a363c90b33ce746d6662a2aa5)
(k 0x1173accf12e758ee152931e59e5e994388cf0cf7da368322c9f5494e0faa75a5075e81f4ea52a9c328fa30a2244a0d66ab)))
(b 113
(k 0x40aa48389ba0cfb39d2746de6a71949f043994895551b4450629a461073acdc894c51b27cbcd554eab)
(b 125
(k 0xa50f328ca52ae3a38a6230d550b49c1a4a327ca95ba62498cf2ed5624de70726e8f93727d6e7fa4e19e5daad2924de715)
(b 107
(k 0x13752433c674194eab4c41df154754a3ea8a12e49ce5294c60ef3)
(k 0x14a93a623eaaa1dd0749e92812620e2a51f69283916ab0408f6728898205112c542067345a4adc739767b8d63b88b90339225114545dc6cfb2950612e3590e4594f3922b112ad9ef3))))))
(b 179
(b 113
(k 0x1ce467d9724996a509e6cf2ac7f891c1d134d5f6739061f641a3673bcd0742622a70838897e67841b3cbf7fb8c938ae2b48910e95285721424aae56a4591541d053ed0b38d3eeb)
(b 125
(k 0x818e9624c93ecf44cbb46d29089cd5c6ff424246cf55a363b9c6f30e61053b9ff3b49cfb083519124ac4d724592eeb)
(b 101
(k 0x12582aeca748c5d9464194eff4248e94e5162e22c7729e464f97294a22fb1265190622a7721c83494895c92e1dd0b4fbacab07fc94814551b2c57639c4b1ec9328a8ea0d4ef3)
(k 0x55903450494494e40932208ab44cfb3acdf474c33514d7f8b0bfcc28da731513b9ca6e45a265846522c5744d113095707))))
(b 158
(k 0x1450bb8d9a297c553b33d3548d2505a5d94a9e9564283f926e32768d9f64995a738d210f2724d1b3eeaaa75ec44419f6918ee499c6569565290a2ac83264a524da31d)
(k 0x4595289c1d154741d6b9898e69499e4fa4a14748dfecf204eb1252055a53c1ce35ecd414685c549727dd67da228b976719ce8ea127782b5724f88153af4774f4bb83c9c41a16444d1494a97d99eab)))))),
(b 159
(b 112
(b 102
(k 0xa4b4485364f70f751a2e6c8f721cdb41da25d0878b9ba20e85194dd6889b39043c5cf768bec20485419c65aa4e849f609e2fb64572d62e89)
(b 132
(k 0x5751bdd5341d093ec92c5c4a64a9d9c610757292fb7b88d514bd21e2f1908941a0e849f6f32a641a7260a9a88a0e2a683974b35ed4d445219ba12555072cd450659c967252d62f01)
(b 108
(k 0x475532053b3ad1743c328a6589127d9d68b21c80a6e84a329ca3a10242a8e2e799f66b)
(k 0x11736d1d3948bc9471c54272817ba1e21de693a02dd068c048f319fe8e9f69c84b205011ac23ea68ca4e6f3ba363dcfb4753946d172bb143451e4da3606359b444d16c8943d0e7f94eb1))))
(b 148
(b 102
(k 0xaeb90dd5c98b7765cbd02bd3cb341d5d2708f2e99a5e8de6398b17)
(b 110
(k 0x1827715d1717c629268f10e528ae759265891e41c64a6a2215c878b96247c0420d7778a02ab91d8b9d6cd)
(k 0x66a1c4458259a4cc71ba529626697a0ef7b62a6c465a280849b05626c88ec7c8315147a4e409bc933658aa3)))
(b 160
(b 102
(k 0x24db28bae4570875e94cc746cc53ec0fb9595d8e5c85ea24c72ccd14398a83)
(b 100
(k 0x4996c205064998e598ca46932d9051a04ee167773ed2611259a1d06cd)
(k 0x19a77405173ac319268b9d608966b65068743c8c9724098e7d847b05620fb3bc648f3fd1b444ad62862c64525194090e4c94a776c844a0507078ddcee41c945f3ecc12c59aa3)))
(b 154
(k 0x266c52e4689625e93b669f6870a4a044acb31941d8a6696677095bee320d6fb4995b3ed2747ccd41ceeb5)
(b 178
(k 0x223554948b0b38e9569c9f6418832949b304b168a1cb50878e9f623afb47d6a41a9c1028715c5f3ed7210eb931ca52acc5081608ba4497d3617a87334b33049931c8d5396ad9)
(k 0xc517c8710760b34f323cab20e3b8cd2ac8f9ba729342410687669625a88f1495997a8e912cd3cd26a7))))))
(b 147
(b 117
(b 76
(b 169
(k 0x9b4057f5c50f2ed1d1535257f245d739)
(k 0x94bae0b193ed234b5093951d2aa8c9baa2813a7d40d24dd8ea221a27d9275f4ecd71f72b43ccd92bc41e2d7a99ba16b534ae3a828b526c9320e5e18353284b59184bd466f20dc701))
(b 108
(k 0xbe932ec8b1ae5d9ad072847d)
(k 0x6b88bc052f08f80946d73acb91ae568395c20d236ea0e2731975bfd3b04dc263a494934453178a5a519d67f8285029b1f40dea118a0c1694a3ea3c11eab91a4e02e3)))
(b 110
(b 154
(k 0x13b8cb44cd41c378ee66abeb5)
(k 0x2a683a4a6ea227fb64a50d94190e5a9267fced2908aa4d0f4fd1984a5a464f124d118094a7fb8cfb1b255a5a256ab106409425590e1365d21c89a8b6602528a77d96b17))
(b 108
(k 0x35c83976729b66bab51707714c80a8c5b5d8bb759268b81ad2941ceebb2adaedd)
(b 112
(k 0x10e9116d1b01ddae838ea95390f1719f63eda280a0e7faacad222838ab091a0e128ba32519ba8178878a0de628a812349937602d9)
(k 0x49a9cad41c375c62465f38d062b9aeab077529061b30141d454a49138cff46d361bb013352941d1b3ed4ec11264da360e350c04d93c5073fd0656824d06d946d4e7d9d6bd)))))
(b 145
(b 165
(b 179
(k 0x2465795b14ab38ca52ccc10a74597262ac4d72f4b522f05057629265a9b27194b1109b20d563b94e5ab1c62a1e529075a9b2bb)
(k 0x162c12ecb50c55e96652c448f97688962448b12656663cc4294b94097a639821766b4c507364c762883aec7d45d6b39))
(b 117
(b 195
(k 0x41cf716a7ba8cb924c9b23cab136759569a92f9392f4451f55d1543ca16bbfc2adfef3)
(k 0x3b9eef141cff0d9b4a571120e79a8a8e9ee82a1eaba5621eff3dd0520c1c54a42aae2b290ee7b9e6106759aeff1dd093c50f4aed20eeeb2d4a143c9323cd926d2b4bd233de2b19))
(b 183
(k 0x16a55c3ceb42416ad720d764d92653a2ef33642ac93c39b29f83ba048f3055f344c72acf352a36f7)
(b 177
(b 179
(k 0x3dd76b1a051b36d053acb331c9313bc394e9590e839ae8dac53f0b9759367991e43cf75d9aea52b66b976afa765594e97a46b5)
(k 0xb52cc99305691767bac4eb23418e93588bb5a9b23ccf723cd752ca43dd7682a6a759e739))
(k 0x8ec44f705597dee8796a6cc641ef3f2f5b220e75d6d295a9822caeb48cbb45cf746d1d4442d4bb8cbcd4b39)))))
(b 157
(b 117
(b 179
(k 0x3dd012e428e469d9ee18c4c8c640a2a8326d76d923cab035a8d76b5256206029aa1e5da0e3ed0f3dceb4062a77)
(k 0x42bcc653050735d2d3dd2b4ccab40420db23ba56cd1b23b96928cd71ad0a478aa719ee959511dd11235591f7694a89a9dc404ef510855d92651da58331))
(b 110
(b 123
(k 0x12d92954fb2d4a2d549fc1c6c9eea28f7408d2569cb2143c22f517da1e58a0296a0f19)
(k 0x88b644b5565aa8a8aa024b52540461456328d101428f74052d8ca1ea296645cf724e428108cb8d264d9763785dc6451a3c933ac9b4396ab1))
(k 0x264bd2024691540a0e79aecb722a90a8aab2cc29e328386f4868a7db34305b2157212ccc71314094649b04d758a44b5096903195d9262651924d6a0a72cd02a3126b526d9aad)))
(b 149
(b 117
(k 0x9d9f68b9b287a03193cc9ca025ca8a92a5222c4ae4a8a902a34b48f4ecb98c956f73328ca527586caec20b01ada76779cc1c6c8c65586ca152b80a6711)
(b 110
(k 0x2d47584864ad98bbed3b43d29445071212ad1a20d0f21cab5294e14745106872ad0f3eceb66bdc3de728ca4252a6a8896a1195197688b662f01)
(k 0x94a24777ba8d053ac21ccd29cd94195abd048bdd464da02c111d7d86ba429ba95ee75a0a83a024643194611992a6529544a541bdd11103016caec7da36b5)))
k0)))))⟩,
⟨(b 184
(b 155
(b 153
(k 0x5b93a5599e5a9631129ea2aa24ee6e5882badc992ecb1aa893aec952c6b643d510d75b97658dee930716e55a8edb)
(b 203
(k 0x23c9d15cee6c902a307f24c81a19aead09d6799a3c9d693ad44991e488e2ab0632ee861b34347a4e66ac41e61e4c9228aa4a21f07495153b956b7)
(k 0x4bab49b2c4d1057a5a8c75ad447b6420ed1a1a6e8ac5c28a6123cb7244ab2c5e26b8a19d4998aa4a23d452ac932c5b72b)))
(b 179
(b 147
(k 0x15575a4cb14d5074046ea0292c74bd28a78a6a52a56809327da3ad13fcdb)
(k 0x12b13283a8a5184ccadee559b62a60213f6c8ef4524cf725d4775b744ac5716cb524d325892b33cbb23d566c9d64ae026d828caea5bdcb50c127532770a3aab46aef1))
(b 185
(b 153
(k 0x3eaaca52dc55e6a6ba8e3aaa34902992228aed3a518c70fc574449555a0cb1080cdcd773adeaba8f1d1565296e534db4d58e99)
(k 0x3bc04ab24d4915d3aa8aab9566d9323ae6a959aedd13a4993b404cf15cd73ec9968a0e6da8e878274ab48a02fd3ed5135e3ae1))
(b 191
(b 153
(k 0x122ab08fa4ac50124cb52944a9566397652b4455de2948bb2fcd74dd477ba0e9d)
(k 0x55d46889a25d96352cb50a355a6a3ba02d1202d924e26f136cff1eea49329a9574ad014d5495484dcad7a146f1689b6dd))
(b 203
(k 0x1a27741c8315cab364fb09da752b639b20a3a2a7415d06ab205a249a1ef12a2558752ad57244b6aa29d1e5d26d9c2ff063748b6879b2498b13a4dd49cd7385a2e7)
(b 125
(k 0x5dbc44cba4fd4ad2d40480b84749e2809f6256751a4773ed3a3c4b12d4eb368789d4572acb530499406db13)
(k 0xe94ac991fe789d6749c258de4559c2789d25a9b42ed13749e270a569d0a32adee6d8446bae909d50d5d5b5014d5e22ecb715cab74d5626c7)))))))
(b 160
(b 102
(b 162
(k 0x7a9e25719d37)
(b 52
(k 0x1134dd1706f41a6e1f8a68b9af2b4ecae97e6ba568bc6c35d477b)
(k 0xa39aee9095c662e9da5e51a8e276f333cff1d32b49463654dc2992e478be4186398c936787faf68dba41b3384ac628324c6314c95a8caf4f06d74a966da561b65d984936792e25f5751d1735caf39)))
(b 112
(b 93
(k 0x749dc63a622a49d8ca4b65077419ae31d3c6397a8ca8a4e8da48ce4fb)
(k 0x7aaa4ad054bd6bb191d4fd3a42b5e2f312e569fa74b5c0eac778adc18d5a6e8239d45146318a0d1d43dd2609f69d04ea0dd2549b24b9b67ea2f01))
(b 98
(k 0xde1f9fe87a768d8c64725e3ec4048eadc5d3f5ed4f4bc5335e568d9d257101275195ec7b35c7e49820e275b1ce7dcacae202a91e2b723c9d35cde7708ad0d5ad9)
(k 0x464a5274b71fe95a369d96e08e9d264bd464b7b295a40cc72f49d2de720aead1ddf6bf))))
(b 196
(b 132
(k 0x9b799d4dd24ab4bacfd3d4f11767991e75d142932f1ad470f)
(b 108
(k 0x1171579c84cc5ce6a29c2899469b43cab21e5f9fe8c9e6aba3aa3879ce4a343e4e8195643d3f1e5138baec9311949c77ad903a3926eb)
(b 180
(k 0x9351d1709b91cc69ca8e9b40c40dea799ce70b5c8e823a4f03465ba88a6a8ba1e799c241dda7e92540cf33b5d2bb)
(b 228
(k 0x12e9b19c7711333a1ebb20e888e69790695b3c1dd2eeb)
(b 204
(k 0x43d1d5cd6739d1349443d764b9574f1178c9e674a267fa4b3910319e2e7f9ce6795673)
(b 216
(k 0x76a1e8cc5ce94ad273fc5f9dceb08ca87173fe3a938ee3cced4661e9292611f1749e563112e478ee7599e559cc45d567992e5d9d63ba5e93a560e768a07174acffab881c5e8b39)
(k 0x1173ad2ea39360f35fc3d2735d0345d762569b3cd1725d4743c3ce1e6ba2ebb3ac7f93)))))))
(b 178
(k 0x33c6925d0f13d76c6d5b52c768a52accf2d4d280cad132566e92e67a3a80a2aa59da8d9f70301fa5c579596a4b4a30a1bb692aba96bb31ceb9ca262acbb2d5f6d1)
(b 154
(k 0x24eed094c0c833ed4762e7e6c8a69baa49b67e9d5572650104eaed01c58ae4c99e58ba64e70bfc3a4bb7f95b40c933449b36cee09d749a38326c4d4e93c4dbad9f677107749a29aaed6b13)
(b 190
(b 176
(k 0x88ad43a495c0cd1146d94d956dd1196096aad9b2f136c365e2939065fa226b9b6bb)
(k 0x78b645719c7725cb533d4b0e95d99e799c27ec6c55ca31cc203835ac9ce14d9561833b9bd472ac5b52c58b651e2dea32fd4711eab4a5ae5953940d7b36d4f1018391e94ba451b6576ff))
(b 130
(k 0x51d76e9176b5c75297f9f64ba8689c9d3f4dc2fcee23956475114a4ab3c4ae4bcac749ba28ee73a60e88a5223a071b)
(k 0x20f0f3644a56a5fa22419b27dbfc7ea5239ced3660e88c6c81aeeab91d3fd6b36ce941d11938e6499274ac5d8e6ff2ac384ed83a231ba3b3d13)))))))),
(b 112
(b 116
(b 86
(k 0x266ed31ab4ab44ca72649121c3f47e4ec654e4fd264c64a9831b)
(k 0x30aa4569124ca727a88952a0e7f0cf7ea02819ea52a5c245fa6283f636630cc9121d2e6b29c0fe8d408fa5292a5388dbd4cf204914498aab))
(b 196
(b 158
(k 0xb5294fe4389c12ec60c3455aa4299a1e5fa368b29c596366294a83)
(k 0x83b14a52069c8e1485754e4a3112f58c85697e8b17cdf25c7394a5698c25d1283a1a04455050f84c87c89031a5c3e8322e0673820cc63587c894e5fa09ebf4c697244a9264a52d686b7))
(b 176
(k 0xf542b647d8a9bcc488f240bd5b2adc9421df680a7e7998a8b061a2a4a83823a2c6b41d8a22d252adeab5)
(b 165
k0
(b 146
(k 0xd918a408ce6cc648750ccf29ca514540d334b9b253adc5287abf5b29194eab)
(b 86
(k 0x1071f616ae73ee86539ea9aa050332c2739750e3ab70fb8ea46067b698c7ea069a9daa1b2e365aaac5aa6250d31b59962ca87aa67dc75314f51544636f3)
(k 0x1f6a7364b509abed033f5893ce3673d8c58e0e3651925ccf20c870ad989064bd0d0246d453f4835b83f8cf1b20c893d4c533d5663)))))))
(b 100
(b 162
(b 176
(k 0x26ae14e50128c9ca0290d4d1f13955a4a66a3295a4ef51214a96a6d9c29a8db3864a2255932d355951745)
(b 186
(k 0x8b1ccb70aabd519959e692a42db1353ea8a8391b1e64a8097298b841ce4aaa8f25c946aca46364b95e8a32d43f1e47f13cab364b917c4d6b6bbaa6a3a1d0349)
(k 0x1354ac76999cf630abcd656739e665a2c959565ba7cc31634a9168a85c9f5c26598651cc44d4cbb19e64f96e2336b32d168098745)))
(b 180
(k 0xcd1dced9757cab30c4d5bef55153149c3367698b2eaf8a3a2c52525515cea393986fd02ba8eda1cea351e4eaf9566191224ea1224bd32e2303092b85119d8a661a4ef3)
(b 108
(k 0x40d633f5233b5773d4f34049f073888662d93e56e466c9460e7473d503444ad3cdcf2710139a6e4f84094c897a9e71328e12776d6d0351c894d4adbcc08e895e93256841408f2f539a3f3b)
(b 99
(k 0x45a22e74ec32d0eb2a2a2baa1888f2585999ac0c40996419720ae43c9c9f32dcefd22293c049a8c28a9b65590e4d4e7475334ec8337d1340812556956593ef5)
(b 81
(b 216
(k 0x27333514515cea3a72fd44d0f2ad1f4549ca76272cb15c974d54635a3e44c0c4d5c30126aa3a66739120ad19a8c406b29ab847936ce6f5)
(b 225
(k 0x146e7145a49ea70a2c465fadf157819fa1fa8740dce91a0f2730c51ccb2b5354652728e0e296a28fc518e6739965c906871063994693972d97eced01)
(k 0x6ca572737cdb32d1f43d0740483a3f1328e5b451e932730d197e89c8fdea8aa6b3b)))
(k 0x1cf3924a65a6e8fa32fd44c575454a96e4c9423c91303454565c301))))))
(b 124
(b 96
(k 0x43916430653f87f21c793ec751055a3e98d010256773f8198a509ea7e96a55935415237da027326a769ea829fa7da02831ea09db0e7e632ae068085264e82a3a637d96a89)
(b 102
(k 0x8b4c43b554c302c515868d906b90fb9882263afb46e0a6298d1140470840b6d0122516404e67d9724a87ec8d11318813ec7302cb94050f27)
(b 92
(b 66
(k 0x1948905d6892244a2241d03314f346cc2ad20483a228aa6680a064491558e0ab7)
(k 0xba88a026121cd11d48909d9756e80a0a43a0c9f8f2c8826974815b8b1c8d6b56d2b52c445425b9133b25a022245d2b50e73))
(k 0x43a8e8b1cd053ec7d8205ce4491a8d98c4b568fb5093b418893ec39cc608173c9df6ad43ae450850c9c8722511414e64a91114c7311cb71f48945a02b5))))
(b 196
(k 0x818c99aad14a102ad4388e62a36b92dc335194398a8d96ea313507d4605d1dc0ced3f4a55ba5c314d912cfd4145d21ce652a36a191b05d9f94b031d452bf56e9f09ec4636f3)
(b 96
(k 0x44c472d69715ce754d230fd404ae08f6d465017d92f2b0ea8ca22a1a6a55a02d908b318ea658fe6ca3a20b1d37d6f1b)
(b 176
(k 0x3ccb92acf54aca30ea558ce2f9f6d9414405725295650840956d17d9e687)
(k 0x52d231312a4a55c891c6d566325c405462f8ce0af1d4c5113ccbf8d92e8b0fd4d4814b99a4388dc0d2b4cd232b8d9295033150511181a0a9aa867ac6d56df)))))))⟩⟩,
⟨⟨(b 96
(b 165
(b 156
(k 0x484bd41d15294a10895e8ee8aab319)
(k 0x12b2329a99641a474547d332847708ba2d12509723f850cacee142932254367c9c429323e8ee0d72b6590554ce93f47d57d122232b13388b3c5ac8c9f9dd4331))
(b 116
(k 0x49912973bc455594d4e982a068ba2683a222570341db26b1059aa2a89a0e20a6b888416b31545d1944cfd4491c0c68967a8695a26fb)
(b 109
(b 70
(k 0x54657131f683a8b19524ed3f44660a22aed81a26909d28f8acc0dfb3b)
(k 0xa9a0a83bbcfb3b4fd06532e068a8778395b3b0cf32a321072b7e95a891f69ca22679da2b31528545818e9515257e95a32cad5260e75))
(b 179
(b 67
(k 0x1133b9cc555d53575062c56767dc95113f4829f6899de93a22bd13b678d2629de5e93292a2307)
(k 0x4447720cdb24a3fa6441af44acef569f689a4e3ecee91a8433d5a928fa4182d9064bab47d83a463b9fa57))
(k 0x5be770544d113f50319e89a56831dcd9113959b267bec8aa667e9f61130341cfb31440e767d9dc113338192e45a4a7eb3ccb27)))))
(b 110
(b 76
(b 162
(k 0x4654347d4952c8c99723293270874650713)
(k 0x15f44c47405112032316a2d8ae80a46a49fb2720e8ca86918b7472762973756c24e3240cee0a2b852d274f91883ceda93dd0389a8e83028d03499d9fa89a46a18cd2050641cae3bca115e031f))
(b 82
(k 0x4142f4618c883d0d0274c4ccf102398762f8fe1b88f3b4044094a8fa0688a0250bbd23)
(b 84
(k 0x2a40ce762da668294f7dab44ed5a44a0a898ca5f29444d4644a6647)
(k 0x305425291d4739ad42f9de2ba0a999f67b05e6190547cae2d9f69189e3ed0533c2056b3b2fa4c13356c9cf73ed9e2b8474158656d3354d3541d3b415de7f))))
(b 124
(b 108
(k 0x1ce5627bed1f1ec7f02250afb398f7271118fa0aef22c81a4e0ee818f9128ba0b3b)
(b 90
(b 186
(k 0x11f95c6515025d8a73568a69a8ee32913030a3ab55b47cfd4d539306762b8496baad99c1c3ba66fb)
(k 0x3f48ca4215e3e88a660fb43c650158d3340d1f95861a847318d6f16c834453382cc41dd038f986909fa25cad1dc6520d3382cec9aa228082b4b7071dd0520d4f4dcf78c82bc663eef))
(b 92
(k 0xfd95c650341d2145c95902829d33147d3308c984a14d6064093347c8183919544651dcc54d44556e81829d33b10356a6aa38ee44a2a18501444fd204893a6560fd03445013a66727)
(k 0x1133f284b6549f68708722cc699a0a41aec7b))))
(b 103
(b 116
(k 0x1174c5767f4ec4ee0a93a0e9744c1dcb57d8a13dd3b45d073152e731fa50a069d9193f503444fb44dee0bb40984fb83a2c22a9781a4277a228388ac0d0749511485ee1028782a266b)
(b 108
(k 0xfe8121416efb29a2ca125c4ecfb409deaf92e2b9ac4952b45e7683a4e3ba468984d6268146525184a141df673)
(k 0x4cd0f271ad3b17c416762f9ee5ba469744c8305f4ce4e82a467ba262268b4195c5ee0e4b9ee91a0a2b88395d06232839033b48db2226b74652736ca141df6771074650289a6a5baecef)))
(b 117
(b 116
(k 0x359024c9cc454823a8d64a9328b18c0a6fd1de328ba223a8c6232ef2228aa772b45cd69713b508fa2072b4151324e89bed113ba4cbb)
(b 108
(k 0x8aa5d1f0518e64782a06a3a3e83a2f3b1079ca220d63ba8c8b264c124e3313097398f6459263e92a07d7e982970f649a8507254a61f6a3214a1254ef27)
(k 0x11324e107134051f49cae49db25da764451f2068ca0aa5c4cd92567d9b3271fa819ee3990682ceceea308cc152347cee0fd29adc5f1de4e5da5cef)))
(b 89
(k 0xb713b2dd0283aa639a2620e77668fd41e4e2b8833f5071ac5f21c25cfb82a0e6c9dcbba2a8c92a2e899534d62a49d47495132dc998395b88976c3)
(k 0x3bbf526a10c34aa024b8d66696eb5127194ee3fa765090e358be4ba8c365528996e4b8809dc8b334b703f3b90f3b10e3ba020ea775b874c4d3f2b9131d43bcecfd22c6b40d1546499de83))))))),
(b 124
(b 90
(k 0x12ac50a3d1612939f63adc27347c8321e709d641a0475041badc24a8ea7ea7431a4695a4236c952c46f87834a74812548d155c23aa3c84a5e71838b845b26c70a0c7531ca7919d701)
(b 125
(k 0x91a12710da8ba129b2b44798cb724e84a468b843bc4ffa38919c5f67309ab74fd11946bc5c283)
(k 0x1d67f1cc83047ac5ea3291a3a9024ae027d96e7588cac5018196ce10708de737f9fa8f9f6418c620d0f4251d809d606593ac4f5819a42226f938a3a3c812de1251dd61ad06e9)))
(b 148
(b 133
(k 0x3d51d0b1a4a3a87a6223b19809a480a3e933ad25)
(b 88
(b 145
(k 0x2ab5143d25464e140c149abbfea2988838f935819d66923e9da4a3a9069312591a4e8f878c652540d1f50527246764049320ce149e56d9)
(k 0x34d4501035c24eb78a2a8e8d2162697497f6f202095a8c2501749628ca074515788a6a8ba8e55a3293893588eaf5))
(b 178
(k 0x404c52da89858d5b70b652b2353f51e3298a3e4660693b7411add8ca2693bd51b)
(b 196
(k 0x2329549c55a6c932dc6c93a748ea2c926830834e8835596e9384196f517491c40c5b3666a1e2ad3fd1b514f58c9d26b)
(k 0x126f13d4ff12f6ec04eb3a420d4e8c8b149cad2dc832fceb239264050943d1f46cd74d)))))
(b 88
(b 196
(b 132
(k 0x48c92a0e178ca0d6b78890ee9465352b5030b5d355d474ca1a50312d0956a6a88b741252a9ac8756bd451d193ae460c6e750d2b1ccf58b82a9d50f464ab232e12de12f1)
(b 153
(k 0x1092ad4721cbf50ceb10758c9cb7)
(k 0x10323a839ea81ac470a12a720ceb13d889c27ea0e81873a3e41bfc8cc0ceb6e9a424747708c6878ea939ea930ff9190e9a91d384db4d88d156849ce6708ca362e87a3e872dde2d1)))
(b 184
(b 132
(k 0x445012c4534eaa2bac096b19ba5a88bc458e1227a4e425175894d495d6dd13a58afe46a227fa4e689e229add51612e1)
(k 0x1a4e1424733ec830db80afe6896e888e7555192dde251cbf74cac3c8d2589b6a39c2ff))
(b 188
(k 0x23af53a4db07fafdba7492688a6e505e25ba8f2f26c2c6064da02709f6739fa3658b39d373d4b778a2317)
(k 0x1272f3ace728e1e270a3f1706b6ea6a78bae8688b642fc836e9b2538282ad6cb75d6739eaff))))
(b 100
(b 178
(k 0xf144c8356c1cd1d7aa0678a0241cad2346ce743c16e7540506222f539a4ed9)
(b 196
(k 0x6b2dc1eaab34a0e78ab6b7a062330f40ce92dd272d835c25b2734dc879c23aa4e932a20753ca22b77492692a3a81b127a9b66ea6a70834b763283)
(k 0x78927131ccff1fab888cbfdb61ce933fe0e78d1c20de27089bb647349c80a4e933ee0e405774dd4749db723)))
(b 94
(b 196
(k 0x3d63ab144507384db0398c6b155ba4464e6a1a4e932dc1ce329396e7f9ce3390e418c60b13691a3744c6d98d56d1)
(k 0xd149c7324c6b023bfdd22d926eb10e8d858cad1b384d208323cac8739d1b68c5c5887fac5d28ba5616b171ccdb6892723))
(b 82
(b 184
(k 0x1e28d91d1d3754d41c9312b7095d0120e3489db75a23abfc18ee93853a1787280926a6a0e29ab72ad173acfd514d145525384dd18e83c04ead9)
(k 0x11950d354456b3fe1297b645721c15e3a818fe3a93a8d8465e29acac44d573b46ce7405a25ba225ad134fd5b3d4202f1b59eb2b0656e98e70a7a5bd0d1b1036e9ea3851578a225bcedb317))
(k 0x8ee916cff24c45cd6918dd3c4e1514ad3d676809fed9)))))))⟩,
⟨(b 132
(b 153
(b 184
(k 0xce950615e922639da4ed148b0ed2460f290afb460e2150942d7a52a229293add)
(k 0x13b83bd5294751142d331ea3746324444a72839d8cf09252338c6418f140d079d88525481424672451d4a44aa523ac1ebf13))
(b 159
(k 0x2a60f514b481041a069296a66a1c240ead1224a59dc3c17b53968bd374d1409ca52842cb551344a5af9531342c50d4a96a0ea8a328198e858409d57a0db2d2a50b1223a8fe239128aa05a317)
(b 157
(b 178
(k 0x40ce53321e9095b5342c244a985872bf4ad1d48540d03450759c92290a2a969435ad1352e1737)
(k 0x14543d154852d54d33115385534095396a431342c41ea696a8a2c8ea6ea6e0759cd8d51424fd4b4dd43d020838391e45cdd0f5de1723))
(k 0xa540cec265ba91a1707475174a51101b65a912b5c22ea165296efd))))
(b 100
(b 176
(k 0x789d2592348b17c07633d4811ea6e97a819f6589b60b28b254393ede21389e40d2c4c9222be133a4e141d064a95c1d30341cfbaf8f18b90687)
(b 184
(b 82
(k 0x52b743eef6a594ae50812787e1b8fa2b8b2f10374a60e85a12e9)
(k 0xf19b9226e878cdcddbda9614a81729fc5b2f436dfa76a1626e7578a0e749ba8ea2c570954b5e27e85e9323b7d9ba08d4ccdd298594a2149522dd22450267))
(b 160
(k 0x83294810f5a5c5d0b3ec52adaa8a1694a3337)
(k 0x45d0f21e7a93747d09465e27e9740f58bbb60e22ebd2ddfa818a2c25373d51f5ad0346487789ba810db409eaa51032ca527e87519e1e19c830fe12e9))))
(b 84
(b 196
(b 153
(k 0x2448b11383a0a87a05292267aa428ea8a76a4e94a1e59)
(k 0x912b495474db2f41e291139ba7a8ed5892a549123d4fd41cdb374bb2d041cddfa56a4e899ee81887a45e22270341d056e832ac4751fc897aa041524319dbaa5))
(b 160
(k 0x10640b943463e89bd50b03b9ba26dd08cb765a819fa9492d4451d46517295ea45c6daba8bcdd2985dac92a0a6ea52908a536cf13d62e0ec04cae833ee274b)
(k 0x22f033c4fb3a44a5d223edd41ed6a7af69ba961cb45295298bc142076b749f61d2f51eb4b385e2838216d148bd50740e2f13)))
(b 68
(b 196
(b 153
(k 0x2121fe4c47e4689a1e7a9db7b4a49504a6ff23839e281a7220f3948cdd84d8c4e612879daafccc4298a4a9222bedd40a62314994c65305)
(b 117
(b 168
(k 0x13d094d7e0e8b8c2ed294fd)
(k 0x2c687a2e84c1d1d184f708bbb60e292ed54e1230a627ba3e4c6268cbc53309158889a2c91205a23fbd46ea128fa72879ee8b9ea76c0c0c323318ea388fe5ad0252922fd))
(b 81
(k 0x48a8b07344f709d344619bbf553046c5da2f540c17d5a688bd7a81da3d4b0fd3323522f12327ba0a839ea8191e48830c0d4add)
(k 0xf146a44dd3d476ac438522949ba4696239254489454b4dd245328e8da4a82460eed5883abc4f55e883c55394b519384dd1224691ef53f5a25d0b2a5))))
(b 133
(k 0xfb48d0945cdd42c08bb5ac646ed4a4246e17da8a9ca1e90a622f52385bc45e91a4894afd)
(b 160
(k 0x90a2ed123242cf54849189a061236d8ba4662bc5053f43153a4c8ca3e92a52890c4d22e52324852d4dd5789a8edd)
(k 0x314599187d03ebed8e40aa23ad7c9b35e2685a1ef13f42c9a32904b6cad14cdea85a067e840b150540c48bd5ca0b2279036d12385a724092a7ea447d3b5e317))))
k0)))),
(b 112
(b 99
(k 0x28c833751d3d4fd3ec43e36b18c62da271709119e36628fe519ba22e51a463a7abdc89a06879297ea0a749f62431341517315eedf)
(b 163
(k 0x46a0f1b23c913d4c54146f8ba7a98a234c5a19e680c5c235725390e7a9be5496e628df3154f3d51d28d22f7)
(b 91
(k 0x3dc3386330c9137c9d3eca340907210f733b1445e366f9f62baf745c8989bd446cf58883ed478dae4c583a1ee9)
(k 0xe9909ea3a4dd4743ed1b9098a315d2f70fb4891a8098b179c99422ef77a87dbdd0774880975213ec7d2dc9d3148b29))))
(b 160
(b 91
(b 117
(k 0xa2a5a9cc0d073a415e26f529e33986778b6c6d2b4e44730ebb11)
(k 0x2368b99c8712d46ca67da9c5263645867499d21eb1343d494452d3a4e625a749f67346d112f87dc151120e889eb3744c88a5b1729b0cd7))
(b 98
(k 0x17e36c5066a456e5695c532e489a1cd9)
(b 84
(k 0x143235ea569d2fd404484e9a4a0244d173a51b7a9f675093279de899becd1f622f493ece93d511071498eb3729aaec30beb9)
(b 168
(k 0x1fcfb19c6324d7709327972126fb4dc6745d8653)
(k 0x5266eef19c299266fa9cd70897a853e366fbf51a6284b51274af42374f7aa44c5284b73a8398cea7314712dd4a2a4a12f4b72b4913144796e44ab2509bea49d424d867a8e6338fe48a94bb11)))))
(b 130
(k 0x1393f52b46d032364896e918aa7e94e0ef47b15074a4a12ec444463677a5445dfa888c541d1143cdf8da2678a967aa8c90a02889ea819fa8b9f60e983d25113f63687)
(b 100
(k 0x19b034a4e93c4fd49cdf3d41be754a48d749264888dbf5011426f9ea752e9172dcf3404f552c44205013f4f53ec7a9fa66c5d7a8720e5c9f6242fb40c814b495a066cbd4df8ba4695)
(b 178
(k 0xdf88c6c255123a89e40e0a8db0c9c8ea4497a4fa1c37e0a4aa5651881c148b25636226753f49f2850e46d2d6ca0c7a94652a22969f64a98a1eafd4b4c5406568f)
(k 0x49b0e527e8ea43c447d26f052540eac588a0b07077a0e228f92a498d951a3c364fd889462b8ce4aa0a445051117ecad071fa829f71b22283b650723))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x40004180000000000000000000000000000000, 0x20081ff8000000000000000000000000000000000) :=
(b 111
(b 149
(b 154
worker3.2.2.1.1
(b 160
worker0.1.2.2.2
(b 178
worker3.2.1.2.2
worker1.1.2.2.2)))
(b 153
(b 155
worker2.2.2.2.1
(b 167
worker2.2.2.1.1
worker2.1.2.1.2))
(b 133
worker3.2.1.1.1
(b 155
(b 169
worker1.2.2.1.2
worker2.2.1.1.1)
(b 109
worker1.2.2.2.2.2
(b 159
worker3.1.1.2.1
worker0.2.1.2.2))))))
(b 121
(b 102
(b 155
worker0.2.2.1.1
(b 149
worker3.2.2.2.2
(b 159
worker1.2.1.1.2
worker0.1.2.1.1)))
(b 105
worker3.1.1.1.1
(b 117
worker2.1.2.1.1
(b 99
worker2.2.2.1.2
worker0.1.1.1.1))))
(b 116
(b 145
(b 99
worker0.2.1.2.1
(b 117
worker1.2.1.2.1
worker0.2.1.1.2))
(b 153
(b 154
worker2.2.2.2.2
worker3.1.2.1.2)
(b 149
worker2.1.1.2.1
(b 157
worker2.1.1.1.1
worker3.1.1.1.2))))
(b 146
(b 112
(b 102
worker3.2.2.2.1
worker1.1.1.1.2)
(b 114
worker1.2.2.2.2.1
(b 117
worker0.1.2.2.1
(b 113
worker2.2.1.1.2
worker0.2.1.1.1))))
(b 156
(b 157
worker1.1.2.2.1
(b 149
worker0.2.2.1.2
worker1.1.1.2.1))
(b 171
(b 96
(b 113
worker3.2.2.1.2
worker0.1.1.2.1)
(b 86
(b 117
worker3.2.1.2.1
worker1.1.1.2.2)
(b 101
worker3.1.2.2.1
worker3.1.2.1.1)))
(b 176
(b 96
worker2.1.1.2.2
(b 101
worker3.2.1.1.2
worker0.1.1.1.2))
(b 181
(b 96
worker1.1.2.1.1
worker2.1.2.2.2)
worker1.2.1.2.2))))))))

private theorem closed1 : ClosedState 279 (0x48006100000000000000000000000000000000, 0x81ff8080000000000000000000000000000000) :=
(b 111
(b 130
worker2.1.2.2.1
(b 154
worker2.2.1.2.2
(b 148
worker0.2.2.2.2
(b 112
worker1.2.2.2.1
worker2.1.1.1.2))))
(b 146
worker3.1.1.2.2
(b 126
worker0.1.1.2.2
(b 156
worker1.1.2.1.2
(b 101
worker1.2.2.1.1
(b 171
worker2.2.1.2.1
worker1.2.1.1.1))))))

private theorem closed2 : ClosedState 279 (0x80040006100008000000000000000000000000000, 0x89ff8080000000000000000000000000000000) :=
(b 112
worker0.1.2.1.2
(b 152
worker3.1.2.2.2
(b 162
worker0.2.2.2.1
worker1.1.1.1.1)))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3.result
