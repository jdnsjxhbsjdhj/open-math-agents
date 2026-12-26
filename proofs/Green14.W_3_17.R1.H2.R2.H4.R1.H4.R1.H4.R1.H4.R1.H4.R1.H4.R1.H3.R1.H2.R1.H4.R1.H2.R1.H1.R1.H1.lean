import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1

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

private def cellTable : Nat := 0x219088341205007f3f5f8fb7d3e5f0f77b3d5e8f3793c5e0ef773b5d8eb753a5d0e773395c8e371385c0df6f375b8db6d365b0d76b355a8d369345a0cf6733596ca64b218ec662b1186c260afd7cbd5e2ed74b95c2dd6ab459ac962b057ab95aab552a550a752a9146a250a7d3a9c4da692e954a249208f47235128843a150883409fcfc7d3d9e4f0773b1d4e671381bcdc6d361acd26833998ca6431988c2602f978ba5c2d964b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f070361a0c8602c150a048200e068301406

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
private theorem worker0 : ((((ClosedState 279 (0x400040100100000004000000004000000000000000, 0x40000000000000401000000400000400004c0004010040100401000000000000000000) ∧
ClosedState 279 (0x400060100104000000000000000000000000000000, 0x40000000000000000000000000000000000c0210082000000000000000000000000000)) ∧
(ClosedState 279 (0x400040900104002000000000000000000000000000, 0x40000000000000000000000000000000200c0090000000000000000000000000000000) ∧
ClosedState 279 (0x4000000400040100120000000000400000000000000000000, 0x40000000000000000000000000000000000c0004001004000000000000000000000000))) ∧
((ClosedState 279 (0x40000000000000400040100100000004000000004000000000000000, 0x40000000000000001000000400000400004c0084010040100401000000000000000000) ∧
ClosedState 279 (0x400040100100018004000000000000000000000000, 0x40000000000000000000000000000400004c0204001048000000000000000000000000)) ∧
(ClosedState 279 (0x4000000400040100100400000000400000000000000000000, 0x40000000000000000000000000000000000c1024000004000000000000000000000000) ∧
ClosedState 279 (0x400040100100000004100000000000000000000000, 0x40000000000000000000000000000400004c0004212040000000000000000000000000)))) ∧
(((ClosedState 279 (0x4000000400040100100000000000c00000000000000000000, 0x40000000000000000000000000000000040c1024400106000000000000000000000000) ∧
ClosedState 279 (0x400040100100000004000000000000000000000000, 0x40000000000000001000000000000400004c0004010040100401004000000000000000)) ∧
(ClosedState 279 (0x400000000000440040100100000004000000000000000000000000, 0x40000000000000000000040000000004010c0004000100000000000000000000000000) ∧
ClosedState 279 (0x4000000440040100100000004000000000000000000000000, 0x40000000000000000000000000000004010c0004000100000000000000000000000000))) ∧
((ClosedState 279 (0x400060100104002000000000000000000000000000, 0x40000000000000000000000000000000000c0090000000000000000000000000000000) ∧
ClosedState 279 (0x400040102104000008000000000000000000000000, 0x40000000000000000000000000000000200c0210802000000000000000000000000000)) ∧
(ClosedState 279 (0x40000000000000400040100180000004000000004000000000000000, 0x40000000000000001000000400000400004c0004010040100401000000000000000000) ∧
ClosedState 279 (0x400040100114000000001000000000000000000000, 0x40000000000000000000000000000000000c0000000041000000000000000000000000))))) :=
⟨⟨⟨⟨(b 137
(b 121
(b 154
(k 0x84b1433d09b4d04f921294a8253899c5d295ea4e45d444bcc584a268b9e66aa7e93a534713384c6c29cb6489366794245cc450612408c62828b16d9e9e94218d4f25)
(b 174
(k 0x4de2296d3c22e8b1d58d3d0cb589de3b8ae17b133949eae6a2c24ff2ba91a4a99bdd2757)
(b 189
(k 0x3cc72ad481162c324443516cf26cd935428d865a98e6c9aa31a1ecb1335895e4e9868ea1e97a16a7)
(k 0x2c6b118c9d22c2a3455ea9c1969ec46ae93a1f05216a8a7a938215973355d1d29e2297a2ef112d4ce228ea168da4b0d))))
(b 173
(b 115
(k 0x16d4e459972754c9fa3aafa2b2f08a8a4b65099733162aba4e8e9ae84a1a8a8f9455eb450b6458fe166f59292f5399741)
(b 103
(k 0x434a7122499de709f2259624e98e4f42c31cf2394ef5e99e1573dbccf55054e5b07b539de86a4a8aa8425eef395415e957515416399e8b)
(k 0x62bcc88825d4f274bd414953315788a66a0a05ba8eaf50937ccf0a33d5333c57ae127422d666c9964b878d5d053d57a86b1c3cd8a598ef435bea3a2a6b9169282dcccef4957ab9)))
(b 69
(b 115
(b 169
(k 0x4f5770b650ccd2743c2d9171d)
(b 136
(k 0x11f425312132546d11)
(k 0x505254f429de7314bd2345446d7a8ba4b47092a848b4989663996283254bd1d91d4447df67984563b5188a366f83cdeb514553d2764a5153d506135d133849e6d10bbbdc8f2d87bbd5426fa226f)))
(b 109
(k 0x17a93044b4cc62b29d0b097499364494e379a25b0934b8de5a94e79a842a2f75eaba70a1a8b)
(k 0x3d425d8a5987eb2ca74452528c975e96add11623e9748d25444fd45d7a5d942e110d6296610d4091a8b2c4f52756a10a9b9ba81474973cd7ac7)))
(b 225
(b 115
(b 174
(k 0x17a5b1ec8b0b645c74a108b4ea4a6ea5a86bd4cb)
(k 0x12d26ea0a4ea8c7d0d45d1b4953d4bc2f6829382daf4a122d5d4c63e9e9f2868a09f69fa4f5164c50cf64a8dbd4158504debd29cb631ce154d2f45a7b1d))
(b 109
(k 0x3dcbd2c49e3dacc9b18e6897a5899c1ed36498de12671224971a42aa3a6f1d57a5b0a768a2a37837bdc971ec6929d7aa10df3ccd963a2a9794e25e652bd533857a8b)
(b 118
(k 0x15e550ceb30b69b10acb063159962daf4444855e9b27ea3e7b9e6469c23f5274c51f57a1a8b)
(b 111
(k 0x8b14e4bb74d118c8f9fa1f68b16c6329dea729ae78abc4ce127ba4a889faa28af8f946e102da5dfa78a3a145474de5b4a82a9ed4e6589e0567f318af4bd27474e14587e9ece118cd13ac6f32d02d5)
(k 0x4bb14b33bc13a3da2ccb5d9462d9424d8de68b5442566678848b6f53cd8a69abce1)))))
(b 251
(b 103
(b 84
(k 0x28f274bd0b45449e9692a6e72aa60bda3bd4e597d445de8aa7aae8aa4e5ccc478966539fa8f863accb9929af41)
(k 0x141475570bd1e4c64e87625840af5264f42c25c7b3c8f52c4d74940f4deb93f57a9883152e7b5396c1ed4e619627089e0ee931bd72a1))
(b 136
(k 0x16911da285ebe65f5158cfd0c3a9a5eb1cc50b142285ea285627893a21f535151741)
(b 169
(k 0x1314f5335151d445250b5629be6a99e5393d4dd314cd8751)
(b 125
(k 0x88b54fb2e45ca62f3040b557a63bf4c31726198b1f1316192e5193a6596263892a9d7309)
(b 70
(k 0x2b0c51115ea55316187baf4d726d725b06ba62c3355eaa1)
(k 0x6f861c251f3554b3cd1744683a513146d8e8885ccc5334953784d5c18e930ac6365a161e4b63f87715d422d4c333cb335ca70f798a5e94a6e8fae51751))))))
(b 198
(k 0xaaa2e88d4d2f0f530d7a659bc7c9621297a9cabd29cb6698b91bd4224aa3af49d12c4957ac745abc2d9ca849a6658fe33942d11253d6a6aa850c3e5e8fa16e1)
(k 0x2af1d4952d4a50f58c116c7abac62ae5b1fda2658de86c9ca5af64150b32ca1abac73305b2846fa3ae670a1e8ea232f)))))))
(b 127
(b 108
(b 178
(k 0x51516b915c3b83a8aa7a199022be1d4f42061345759bd2712c4089b3947114537a5cd97594e07145936bd434d9345726323e7885a5c8f2379362772754d3d869d6688a2c54d155c4b22c9b1e50a9d)
(b 210
(k 0x5ebaccf1123c902b90eb519725912266b449705ca3c523b8cd48ce528cb28f92e6888a8cce53ecb9374f13450a9d)
(k 0x2745057a4ec650d58d332670521a37a671500f42972258455029da635f31a82198b727019a746f8fa228694118e4f45)))
(b 121
(b 84
(k 0x2aec709d869ea539e251a6240a142754e86bcc6322a7aa6278898c54f1434c670b3c214e1679ca5e9313194eb9)
(k 0x455453d4f329c29d725e9e64d90d3c4a73cd96631ea4a86f4549b5c94ea10f53b85459e950f5a9ae4de5b))
(b 225
(b 84
(b 109
(k 0x5ea3a85b85273bc3fd9e42a745997a1e98c47e8aa0aaeaaa2a979da7b)
(k 0x84acc0a786a143917566c73cca333c29e3e6791a204c71ec451750abb075c25ca6e9e206975b1e3a6781f5664f194bb40af43ed66469c26e946c3))
(b 60
(b 109
(k 0xa362a6c4bd457aa3abd1365ea5ea2942679d67b19cef)
(k 0x429eca330c679362aec362a2a04b7aa5caf0a3a0a2a97a0a789bc949e28fa1e7b5e9dc22a91618961ec4763e679bc2d214753457a6595e951ba6287d3a9e2688d257862af4e5344c326d153d91aa7))
(b 96
(k 0x8506f5e95e598d1254551d4b326d86770849ed7a0f7454f586eb0fa2b90a4682aa549b214de2ae3b9549b0a4f6b9)
(k 0x3457a2799f7b42c9126c13d7a6294e4d8feeb0bb19d0a619e659a165c99e12d429675730c9b13d689da8799dd67b0bd678ce5148129d0a122eb26c7f29d1f3ccc6cb))))
(b 264
(b 144
(k 0xa9cfd475cd6b58c7d85e86e632ca939eda2b9d5c8a83dcc53b285a2b9d3c47df6b9a7e3da121021b8debd2844646e769eda341)
(b 123
(k 0x3950d3c43fd0da985cc968f0907b2d9173f)
(k 0xa114ea09e2abaf42d8f6c50663d8c6166bb4599628cc526c554746f2dc7c8d9f64d9ca18aa78687aaf4c568bcc8e8e10cd424086e5994e3386338516b9)))
(b 144
(k 0x1292d4b930d0946ca310994a6ec548c96a3e9ba468dacc6192a254bd50a36318f6659bc63986599423d9454551d629970d0978e8ae63896a12bd3193a1547929d2d4949b2cd1b204f6d1)
(b 109
(k 0x23d8a309bcdf13c632cc9d29c6721a23abd434c6938ae7a9de28319515c28b)
(k 0x1ec8b2849b4445792a8694e829e231b142554e579a2204cb285660ee5b31cf52546f474cb18d8b1f1ba72a1a6893661886a9cf562bcc2f53f2cd2a5191f3c50d729360f65b18d8acf)))))))
(b 157
(b 109
(b 117
(k 0x1195ec7cfd2bc436265a9b2728c65bb7c86bcc0f2f1a0a769895e11d9dbc52747d7a79bdc64e8aa9a7a99a6216c7b18d5d4c5363d46f1ec633acb7a088c98c935cd334f6af09)
(b 108
(k 0xbd2a9bce13445e8f25198ce5)
(k 0xeb2141edbeb324c18da6859d651af49b136378f6499274648e9ea93946f73ad453957a5b0f75e8f63796a61a842127baf4a32d5ae17a856c9e2798b5728855b465464af3845163aa7c35be8b)))
(b 144
(k 0xc5276395194baf4b12ccb508b6f872964b332cc534445a4e6d5a8a0c6509119abd145058aa9c757ac723e9faa668a128689740cf59e82f5a28ecfe8a0d14b9431d24d576243db1c8b24af52de32c3)
(b 151
(k 0x18b1dcfac42bda262bf4b733437ccd639865096e688a2ac58b0d)
(b 179
(k 0x1eaa36cb2cd12dc505135d5c2215ba6396ebd0f55e85ecbd27515093f58e196931dcb118cfd35d5e5bb14989ae3b8cb888bd2cc3bb5cd1a09270acf9284cb142c99f265bd58a25d6ec3)
(b 88
(b 200
(k 0x197270918497a9da067e96a6598a6fa4ed72c462aa27ea7698a225ecf96f8bd314cb34682f5)
(k 0x127ab9e2c32c4df434fd069244cd598b6212af659427c9621eaa13e4cb3658a1eec543467244f91276b9e27ab2d86125abc6527276f13e44f6f6afa261ef2f53d73a0bd57b51))
(k 0x5796d8a5eb1cd72dc16f724596ec33841bef1638af6b93a9896e7e8df2c53149cb7274fd1ee6b9be5e98e68bd458a4e888286822d9169dbdd037a93a98b368a85))))))
(b 167
(b 117
(b 109
(b 108
(k 0x4f463)
(k 0x2350d0dc672c436ac6588ac9b10d21526588de3dbac1275f8eaf6b1a8ebba66266f5475191ee821453bb1c7b414ef466ae5b12e4d8ae6191a3d9deab87a9544f2eed719ca2a7b1510ab9d5d26a1))
(b 121
(k 0x28f0d3a5ea9b9e28531c6303796dea5bb3c4c4c6267174451b7abcc26763589e2828c68a92e93)
(b 118
(k 0x21af309179926b141424cce1e29bd051d4ccb6770b272ad658926a9891b955346682319969ea1aeb)
(b 115
(b 88
(k 0xf189bd5234353324689a5e9ba66abb5c971ea3a92ea705a4ba1a7ca2a9999621af12cd1148dea6d)
(k 0x25ef34cd412c4ef32cb73ac3b9413d4b667a66258768a96e589966f19e25ca126cee2332329dd67b))
(k 0x16331415e60b71f18c435425e8d765a4deaaf)))))
(b 97
(b 108
(k 0x123669729d16c8b19a6328ae1)
(b 84
(k 0x19679abcef1135eb1c3ad9e6c9a66f8df998efaba82b91666b9e275a1a23b0d6fb0c42a624c4d76ca8278a1a3d50d35d410f333d97313c55ecd)
(b 60
(k 0x1367b1b433d62828eecd3cc67926f50f15e926c73bc3dd7a4d8da77872b9)
(k 0x18d8eeb0bd319fc668f2589224297a2b079a7435d0acbbd4f14151f2586607aa1437579869d455267586cb34f32f4d33acc6cb))))
(b 107
(b 121
(k 0x13b72c354155d5f4c51506bd7d31456a253a4d050429bd624cc6f2bc8b6b86d2447d4c53a4694e22deacf0cb98a22a3a0aaba82f306b942931bc674284f4c557504d329d16b9)
(k 0x53b1c9b086bad1f639c2e546cc3186d704e99d16509ae2e8b64d912b90ae4e82ba2d72378b66d2dcb3))
(b 121
(k 0x1db454bd414cd26d7266f1414f50f522d765e9865b94e318de54d1d4cd3d30d2f789c2cf15e4594e5b9a2f3)
(k 0x14565b5cb37a9a279abc345667995ec707ebfd1b68936369c2898a0bac8b16c13dc28aaaea0a4dae59b0cb7)))))
(b 117
(b 187
(b 121
(k 0x35d3731c630f758a0a8a9e299a4c3c4e2579d282b3c93bcc455d28b8ce7985b1bd7ab9)
(b 108
(k 0x4552e8e9bca3214f3)
(b 173
(k 0x3c5275dd334c50b5ad1d131939d685a6667a3b573e431d2f8f9e2999be76a1675d045882bcc758d5e3e938f3475d6888bbd053b2cd117aa1b45)
(b 225
(b 109
(k 0x3dcaa6f19cb121a75aae27b1950a8a26f2755d45504b68ea4c1554255cd72d9e6339ec63)
(k 0x3d421526468f6318de868f74bb74d10f34ba663a8c62c46316deaaf2a2759d23b87fb5e3e9b99ec30fd9ba3e6597a538912149579879d5dd6c7))
(k 0x37972dd3450d24c8f9e665a1ac728cef0773c63e6b9e69b8932857228ef532ca13cd370b649942b933f72af)))))
(b 103
k0
(b 197
(b 151
(k 0x23a93a668fac49525cfd0bdbaa26b92dc4c58688b446309325d8e9d9a25197732c9b44d376196f0d)
(b 143
(k 0x5eae45b3acb12dc23b1f61b44f933c669ea6b9ba75a3e19f514ed5947d7285)
(k 0x1866c842b74cd24e8aa3a6b98e7cc35ef510afb35ee78a22bd0f532d2667850a2b1d33d727588ebde1b173445d5ba6382d9bd1f1b531619f26796efd)))
(k 0xf144cfd0f56198e89c7c8fbcc4dde67ea1e6f9ae8aa2f3121a889fa11f53bccfd3a4c331cd148eaf4508fb96ae79a66f91baac9e677a1b1d))))
(b 177
(b 107
(k 0x7098668a4c639eaeb3cc2751650ae41e6a3429860ae8b5c9d64e9b44eadc10d8ea6293a8858cc527275e6cd)
(k 0x23ecb245b35145c8f9b27f9cabd3ac2f4b645a8a429a25ba1adf26e8ea1a8f9ea5b9d64550d47ceba2ba432d625c97a75a1af3))
(k 0xb3384a32bcf30f36399ed10f363b7421ac745942b913ab72148683ddae8694e72d452688a6221ae940ca767a0a49de621a45a1472a849d126a734d72cd))))))),
(b 127
(b 102
(b 100
(b 97
(k 0x98a449b25ce51123892eb70c24b92a3c8e245b7c0be9b4b9064591ea72b253a0e7ba3e96a4e85)
(k 0x9b38c5d1948d254c103bb065e9385f4084ac5cdf5f10a97a4e64cb453853c2d365091e45a0a719820898db04af29d0b0d))
(b 118
(b 184
(k 0x3588e3c91b6320e96a0d0d17a42a5a4b88d3f54e8b)
(b 208
(k 0x13920c5b4350529c29e368ba468b)
(b 220
(k 0x12e46902519dc195464b90a8b)
(k 0x12e732946b2549920c858ab074e629907834148b02da0ab1e0d5b8a95b95883e0d0556e72077429cc5b28c53879428e26092a8b978214d71518325c854ae2a9c9dc5192e53a2e8a4b))))
(b 111
(k 0x1024aa533945d1b28c47e8aa9aaa839072dc5b97a667723e4b90251a0ea2a2c12a458eee321)
(k 0xc91dd2f22c47d0a4b9b42056e6492e45a2497996b591685a42ed0df9d9454bd53989d28589cba52d416362724b83a42a3))))
(b 123
(b 108
(k 0x47a9c0ee8f5791a609165293244a142f9823a8de91a523e8f24688ac25233fd0d36a5c10ea531a1a548de7f893cbd23434daab013e3ec1215322f97e478fa3b95e52956bd)
(b 111
(k 0x5d92a7b26cbf12a949fe55847d2a3babcde42a64972048b2024581f55f294ec971e45d4a8279bc791940f63e91a429522c13d7e3da1502a5)
(b 110
(k 0x86a162a7b42445456858869387b25ce74b48145aa4848ce458812a48d2fe2aa710d369160f70d4f4734a9ceab)
(k 0x45956a926c892448d25c8f29ca508aa1495478da4c93626d270634292b1541d524844f16c671cd0952844a94a921c973b54ebf))))
(b 111
(b 179
(b 97
(k 0x8d23c8326c26d328b0c63d932379065384198c571ec6f45b8c4591e3794a5da143d532458f6418505f29923cbb294c65b0ad98cb6378f6419760f6615089f9bc105069f98d2726d6e77)
(b 142
(k 0x26ca12ec8f4848b29497304b716e5792e851418387fa64a7256a2a392e8d)
(k 0x31a6477294a104f4a90a7b0775b9064b8955094a042afd5e4f23c7b1dc3b90ab725cf446d1a6097e4892a4790a3d9164b94a6f10a5092e5285b4a9822844530499214a50ae93d4ae32553681)))
(b 137
(k 0xa50e75654a4c94289204a312384a868d851b7e2e7ea5c4dce77ea36a70e790a129a83d92f3d8d840b7e4605d52a24971bcab8bd2c9095e4c9064d89ba52df51a2e17f214251748d2b28d4af7)
(b 165
(k 0x1154bd1746c10a4dcd54e3d8de33517819427bcf42266a7ba069db9c14f35ac8afd749b9d9277b84bcc653c55174a606a3)
(b 186
(k 0xb6a7041a8cee938d227896529335f05bc5d1b3183ba84f73d07710c674c8f6215162da420d33d1ed425ba5ee7)
(b 193
(b 74
(k 0xf2993795e93adcc71ec9525c8b2eca107b50b9c2654e939064593650a467b82162a6346c9b48d273dd6ea3)
(k 0x4258906f4b90253d655111b9e9027ed2c296429393657946f7090c15454bd5f49c86264a573a7b3b))
(k 0x97a6a94c552705bcf6b31b25422d365195e4c92b23))))))
(b 108
(b 165
(b 97
(k 0x20ca71277aa1c9904ca1d0a8b16c6f07166a5e2da4e8a956133154bc44a771f4298c27e85a2ac654a5645d55978a2a14714ad4158ccd93841cbca7215593dd3b3fce946c2146f97c7e7a77)
(k 0x43a6c8529ecd2ac5385462ecd215014493655a5b2f13f97a1aa2846c9c632a5ce5f8854bcab9681fa34af2ac9b1523b8c62fa167b15))
(b 81
(b 179
(k 0x8abf49722446d1a288de5490645a4ea30de408ee469125f9529b152438ee658c6458a318c5f1462aa7)
(b 186
(k 0x8f0519c4ee41a5ea9196518be871094b94e7ba767491241a5e1e4a72bca34ecbe63)
(k 0x3c9471b4bd2948cf729e82a5e84cec2973d8da5a204a97e94f4be7652c5428dd29fa5e4d8be0be9b15c634fd161966351d2f9384b94f3f4bce92fe2b45)))
(k 0x1368f0a96095e489153d44bdca8718d4e112a923c875141128f1c4de509531f4d8832449b1523c87e2ba84ff29c43a62cd2567ca5e4bd3d5048b8fa4ea2b9546772ac97)))
(b 99
(b 112
(k 0x2a4f9132399f22d9131f20d4504dc86120e62da962ae3152529123990e2d90707)
(k 0x83a842154a43916c738ca911f3b88291631cac42c7e1283811a5f458b6398ee63033a1696afaa62a23e6321c8514c972a42a4eea149d4621a4ba2c871cc5b20e236dd458e6869f2852ad8ebb))
(k 0x9f9dc8f8da3ba6ccd1e4c922c13b7ca1d474f5425583da8ca12ac8b5d94a6397e4551f31cc11b49522ca11dca32bd36df10a47c592448fa14891e49551902458369fa9126c47e2a97c1d5ecb))))))
(b 121
(b 111
(b 88
(b 96
(k 0x1e42d50c7b94e974048d0b9c86a29fa2280c0c72a0323)
(k 0x909dc6710688a2e8486ea718caf090c54e538a0a88a7e10336a8caf514817b91a2670954d133dd05267174844de2a9dabe83c0d4e5b1ee3792e3c91a18e5b539768b))
(b 137
(k 0x444bf14ba6a2e4b853a0622a52eca105f509064794e5f95e12e6d0f9379464ba4e4598c459062ea424295e50a054af7)
(b 165
(k 0xb72fc8b0c67ba06638b65d97e47a8c595ee81a94a1)
(k 0x11131d23254bb23cbf3a44ee122a31348dee0c622ea740d3f48d2751adc40a849731cef370a529d16738117ada8caf50d233badc51a3c84a94e7319432b))))
(b 99
(b 167
(k 0xc663a2c31e5697a2e90be493049d44e3978f54ccc72a44cd8a93a58854ed519ba0715)
(b 163
(k 0x11508bb04bfa895e9305ceeb358aa2e1173890ec19784f56f352fc939fa528091549e5b07)
(b 155
(k 0x63cacf924d372563b9267691252d44af45ce312644a7e478ee38a566395252c5431d278aa5231e5a9ba269588acb55f07)
(k 0x115515370879794625ea931e5b0708aa4d5e549a64398e4f5274bd2d83c44e3))))
(b 155
(k 0x182d310a4ba7e388f27291252adc4ad5222b45424f929463c1d5ec512e25ca131c3ba1aa99584f552c98394ab3)
(k 0x41c45e2ac510d95a0eb324479285033044356e699ca50a6e3053f284a34b50183b2491a0269896abca94fd8a545114cd015991a07750d15514acc710ab3294bf2a5cae9))))
(b 133
(b 99
(b 118
(k 0x95c9cee43a5ca52645b05b529323f51b3a53f4b51147d16852ac16d5645a4c93895bf55345d27444f25591a2acb6ad)
(b 146
(k 0x21c854548b0c148a4cad)
(b 97
(k 0x1dcbb2dc9922c8f0777c91e719324598c16cf2319f2609c645a1c6595e932fcad)
(k 0x8f2848538cad24c579c6428c60fd65b052656a242dd2e5d95e1452f8ce9732cb720ca5318855f8818977e8e257a2e6fb04bf4995b15))))
(b 105
(b 143
(k 0x28ca1264c70c74552b88831a8cc796863d1d158fa14ad)
(b 135
(k 0xf68b284f926451a5e8aa5a63cac4bab422b5142946294a13495b1f)
(k 0x9aa8e48a5d31544ad47c890bb1dca0bdd2d2650112f31c7cad4bbf42162a919367c8e309196c8ceda388fc8d2f32dfa2a251a2a99a14973b52f8895aaf)))
(b 135
(k 0xc74b956c92fcb70a17b91a3190a8095aaf1161f27715145a4d428a96e112408f2932346f2bc9128d5ac1)
(k 0x91ab4a325cab0637699626c4d90ac75697ec92465b95a6491f214a12b4c17e9d24acf709b4992d48c8aa47513ed0acb15191ab622af))))
(b 118
(b 111
(b 88
(k 0x314ab2341028311ec646a0aad264629f67b9ca37c7144485165468191a45d4e4c96c28d4a4a90a4684ac5d4e609768b)
(b 97
(b 84
(k 0x3196d41093a65c7112b448dee56aa23c83cc5e3edf0ee46a1416c9b3b8c63595aa7)
(k 0xc531856832fc49c853190623f454cd3f5052b2563ca1632c9cee1dd1f504f92950707774a468fd152b2da64bb0e22d8a996d274190aad))
(b 79
(k 0x4f53a64a522c315324594b1f18a84a7e85a22958a72656b54d8349c8ba8ab420d364b89745827cad1750499c2d1123e5b22d32e3)
(k 0xa2a658a42abc950ee3395a45a5c5294e468f910cad16c8d2153211aad45974132e3578ce3d9f33d))))
(b 99
(b 119
(k 0x12b13c872644ae1a8b2bca31162e92e4d8d2578715190aad)
(k 0x4fcd251c5d1110e2d88faa4ee8387345422e5b388fd1e52e869dd0549d5a12e734345b49b148515a2e9461f2812be2e4ba1212b8fa165a8d852be48b16c932b61adf))
(b 117
(k 0x106ad72a8c9904dc355211242a5a811a493569661dc5b26c9326546df21a03bb95be849fa67549824c8e624c3fcee498fa2c9eedf4d509264fd56a5cab0a5389ee4b9820798f9dce31ed072ad32af)
(b 135
(b 105
(k 0x8f95a812bc22dcaa34f4fb15a458ad254a37294b2d051c7d114b50a549362151f25d2d49d5b0d)
(k 0x1469338c854349910d4d9125190a4593207148ea28f9c6814351b0e2a360ab4bf2ec12f0d568f64c9c660abca5))
(k 0x42a0ca922c99394971e592ad0445ee9771888a8cab26d92b3)))))
(b 112
(b 123
(b 163
(k 0x2ce474741cb7424a7059a667e3d9ee729226094e5292715099598b72946f4a926bd)
(k 0x11514e218e67ca5c9b2f4999ee5ea02af3b41664f4695252893579362cc9b2f5212dd41182f954d03230a2c8d5b7aaa69ea4e909474861253a0e1668f2dca92962b0d))
(b 111
(k 0x24f3b3d5453242155e51c7cb7093a34a316e070706d5191a4092a57a4c2671f7da7e34a2e5792e04f52a04a37b9ca13d4ee3)
(k 0x2bc813944555e849caa7244b70872dd0a5492e48956519cac93a425ab3324c12ac5162aa77a9460afa2946f522a7db8cc94d96edf)))
(b 142
(b 111
(b 91
(k 0x76699322191e339172b2142654660c7cb704acfcc14cb3c0873f2848b4c831a94bb23c935748b7b94ee3)
(k 0x8b14e8f96e7baa68898c24e9323d969f9168b93264a1274d0c51676719ef230992de2a91a229099303067b2e86252cb8194eaf))
(b 123
(k 0x48d6653a34993dcc113585c3451e7e0959fcb566ba98a5d8a3c8d824853b2dd471215dc2527129749928498b1586a5c8699697847a9d0d2949332e2aaf)
(k 0xbb244fd29cc12128a936af32ce922a7b98286851a2aa3bdce34b9960ee65a8c1ef3d5091e5296e3d99649c555ec512f264a322ccb2de5612e43add0ac9)))
(b 111
(b 88
(k 0x405110c55163ecb45517088b16668aa3e918c59796d27)
(k 0x9eb8ceea12dc285c69916ccb081a294699a4e9e88128c5b52976102519dd6e6598c38c952e95132d01445021458fc045b32d467b0e331a024ca0e3b9064790133d6e6f))
(b 123
(k 0x28a89a8297c25074452708d2acb3659372313d5494a6584ab2d3d3d9ee27a8516d2715)
(k 0x25b0729d2f3a44de127ba2e8888ac245b45c8ba22cb49896b260e213473e4cb3dd1141d1545e3ec50934d9f228cf91f3234363e10b1f1ed4524e2adf0c54554784a1a91897a471f455be8ba0ee3)))))))))⟩,
⟨(b 105
(b 167
(b 169
(k 0x16f3d4a53327aa8c543275125cdb2de7b2508ba9a7a53986b58f72b0a1a65de6395345a2b21)
(b 174
(k 0x565039fa96a1a8e99a5b2f394c34ad490c33d9ce31d1446533495fe72cf521)
(k 0xc34952d4852924a66a06d70a1a8e6397451cbb0308b51cba51d352d72c7d1312fa39869ea82968a3c06520977f94e8192a3ef5)))
(b 187
(b 174
(k 0x1135194bdd474948d4dc2ea7363b94991639f9ee99a4a2a25ea3499526eb1327a6793349d5b42ea24f6430d)
(k 0xf549463394494f72f07abfe8e3196e56916a30ff3e53245b6c56a4a5fa4e909f20c72f5150d49d2145b1c2448f5fa727aa02428ee24ec33d5320856398c7b4595abd))
(b 169
(b 174
(k 0xc329c51d0aa352c92a86a5a8a7bd952130eaea8e61ad290cfc3190a2ba4e6399a54a9627e713d59e6181fc9c330414c98d2e22c73514f751)
(k 0x151225454cd1942d27495211469081cd0aa525cad05d5391249d2e3d9868ba8b1d011163d8c64c952db))
(b 179
(k 0x20ec731565089d457a48aca0995ebbcdb83a6e949ae6297448a7e62a042667ec31ae1164ca5cbd0efaca162638842bbe0e40c8b72a8c27e8b639465b93216f15404c736cc612ebb23c993d97edd)
(b 173
(b 207
(k 0x4555923cbd1ed4d40c4564e978da6697a3d97f5f43c5197a53a06ef1153e8f65283b8f7274ad32c3)
(k 0x51c0cc339d4953565147619465e92e6794f430e7525478a98e5e8b4c54852f426586afd1d079f8bd1ec8f22c49e8e83a1547591baac8baabf15b298725))
(b 183
(k 0x27e9710266a6e5e9cea1bdd59053d467b0730c39d2e679494fd024fd86ff)
(b 185
(k 0x12ee729ccf3bc8152c22b3f40bf4dd0a8c9ec6a4849e96e75248128e2a7ebdc5264303)
(k 0x12f24e9ba43034e52b43d19127484564a7a8986a490267c566eff042ce66e9589bb9e2a0a79f9eee793a0707))))))))
(b 193
(b 99
(b 111
(k 0x27a645f1dcad0ba8b20c22d4a5f96e518ee4790663093854ce45857882354fd2547c83484b693)
(b 81
(k 0x14645a1d1522441d4684a2a6336c28d1520a12438ba9325e8a95a3396e6daa4498814264a72a268f9f28395ac7)
(b 91
(k 0x109339b51522c19d264c8aa438a8c9c9345b1c1268b7e90e2a8c6db28cd7)
(k 0x41c8942449612839ae519c423ee78a946849741b62a86a4e7e95a8391651bfcf931c0e2992b48b2358e4488b21c831c5152b48f51b94db))))
(b 111
(b 92
(k 0x3fcc95145068ab1a431f4f519119518de49a7af51079ea8ab19267396e90c5413c67b1a422a9b60df414591304f63d8d214287bb9d6f27)
(b 88
(k 0x2095e62a7e5b22d012b4938b645c84db)
(b 84
(k 0x5ccba429ce90986a525c5ba0290a8cad)
(k 0x1465b23caf97e41a4e18c6f27a420f6318ad2d2f66f484e730cce2c739273195153312d7aa155b47d1522b212da9477106ad05d28d064791a73889214af20c8d27ca30aa973795ab7))))
(b 117
(k 0x47d3b33cc3479b4f911e469126183dbe532679de73090c651e1157fb0c894ca02669de672b4349fee507ea26a21defd464ff9da128f91a4ecf96788aa64f93f58685)
(b 123
(k 0x4356e39a42116714ca3cf9394a32b41ce1a7795a45986971ee7a846c253b4545d082e7529764a9de61886b0cfd2a3154c87ac247b1a4a32dc4667692a8293a2c8936c61c555285)
(b 129
(k 0x19a8928d211ca66a7c7125c25ddead2bc44cb25790928cbb212af1a4ad1051222aa521d2e85)
(k 0x39a5d0736c25dfe838aab71eccd093a65fa9d84bc35073dca32a42a4874092e4ac956e435074553b097778d2379eefd2a55a850a944863ce5232ed5a4f946e5))))))
(b 83
(b 169
(b 99
(k 0x24aaaa2b5125295a2a90a3e419374936c10b4594a8699a4b09)
(b 123
(k 0x50cdb24a94a425bd2448eea8acb44a50a6d91618694a2e46129a2a162a56d450114d25e42c69ca42890cf5454a6ba097a2ca54d4f525a8842b0e8f09)
(k 0x28e8510a9ca2a84845d450172952ad08523cf57e9e6a3892c25ca5fadc4256ea390a2096a51a026d97e9b129a88932b62a549ce519362b49b2a6925fa0250d534cd2d5752551d3d849b6d7)))
(b 185
(b 141
(k 0x22add45d1f3cc4e5e6a6a4751404216b2a69e66ba2b091395291658e4e5495a3162aa8ad32d)
(b 117
(k 0x425013752d45ccd096af5233e54a489365195a455555255148d0af707bd15ea31a7a6e9de93a64a7)
(k 0x545eebd0bd73ab20bdac994a728cef48cdda8c1d093f44ed5f1154928c8726dee919fa92a1257839d2521215de15e8f4846f1ed5925c85808aca3d4ed7)))
(b 165
(k 0x48e32d74551f1598fa4692d54db15577c052f23297a4a1cb5553559614af2163e2831f4be4751)
(b 181
(k 0x85139baa822aaf747d4762a43492dc2b4bd7b9aea3cb451e827e9ae92c2433612117032f4c5215ae5699f51)
(k 0x4b4f340d1725a4ed494b52f8fa4266a4a84a4e40d1722e80aa296c7d15022c7aa38fc268e25a93c0d251ee4a90a80aa31f14d8fc26aae5)))))
(b 72
(b 174
(b 88
(k 0xacd3c8b62c5694e459b64dcbd4925ab3a865453f999294255147d93a4c8453936869ae96a068fa0e6d9873d091b14a74295a838c57299a4f4e75953745)
(k 0x2355a53b1c9904ca9c91638cc7f8ae0e54bab499175072458e6b9373d12e6294a47a0e729ae2b2dd4f4e75398c2652d3758a86a0e489b647976459ca7b))
(b 194
(k 0x91d1ccd3950d1ae9d93672976979eca72b43955a83a4a5f9024991620e85125a8c354e48b1c4967a839f2db)
(b 154
(k 0x1f2a8b152f29d0104dcbd3d7fa2666a467ccec7796e67a1b47049a9e5e48936b9a66a0863a9c9b2de7b2509ea4d254b4f610d5aa949f26ca7849194cd2f50646d7)
(b 84
(k 0xad31c87109a298e9793e631bcd736c4ce42424c7a29b623e9b3f4a797a4c48daea7a66a0a56ada5e7b)
(b 74
(k 0x12161d5550cef4f59b31cad1737292a394ef3750748c63428a4aedaf1f121cd98eb5ae6859b68c8ad10953c94b726cd741e7b0d)
(k 0x27b092644f532c74bcdb10733e3e25f25538af6b899a5295a4a979b44292a4994ac719e7ca5e43976dbb996e63))))))
(b 61
(b 201
(b 108
(k 0xc5434cf41c9193e8ba0e711035ea1286a2a6d92e9911f41a124790e3ba5e91a72e5)
(b 117
(k 0x9f20e8ba5a849863199ea50cf77a0272aa44fc926da4c3fd8694a1299)
(k 0x90c250128c42a0e48936db1364b909488e245b5c77a424da1a42b3c4b91611701485260866113c8b48529215015298612761a071320242a531f4b50948532bd)))
(b 165
(b 207
(k 0x42a967b8c75654f2908b539ee21a165b9b691a1b271555195e8690d5650a4f92b1f)
(k 0x4642b31f5e8a1af53d8aa82132bd91b9d2f11f4bd4377a9701029ebaa3aaafe0858faf47990b27b1955979b68688531d034362b3f))
(b 207
(b 129
(k 0x48d0d1947fa268694f4d2268abdc0daa55a97a519162fd2e1954f29)
(k 0x659490aa728d231549110d7fa2672b3c4a6127ea267bbe429ccf86a46619ba8999a48c5447d469184590ab0a9ab2a8c953362612f5929d4b47e52bd))
(b 213
(b 129
(k 0x213214b517137013148510d5a8c28098a4597b2917af711751a12a7)
(k 0x12d29d2f0d1214548522e1acf3e4212c78a99e4bcdd4d9f25ba4696b94cd091bdd0a7c9467299ac51ee7299a9f828d3341454b729e2614af747d0329e52bd))
(b 159
(k 0x4567f0927eb298a6bc8c5661291a4ea6a9696c34bd47c2f68245ac28a891314a72f71b29)
(b 141
(b 237
(k 0x94c25174b53f4e52349d0b09128c9b8f9ae9ca4f411fe9489b86a4e91c844b5ee94a2f15)
(k 0x11f3e4b719c9b4348b10d84a5a9fabe93c850b23e94a464d9af411039fa46b2ac294c545063e86a4680a166b93f5862b81))
(k 0x11f45d435350b48c3de5291a3f41)))))))
(b 215
(b 50
(b 81
(k 0xd741d1348c994a55525a92a5291932a3bd4e532463097c4d2661a5a9e9ca31a0f150bd51d2541d3243976498729ee412d431a9d17270af2d5ae4d9b68382fc554928d0936d4f0d)
(k 0x30a5c7b36c25d469106d424a390a826d8f69b07ea652ead0939092e579224d8ee5692924eb1aa2ff48c5548532bd1061f4835e8834b90ea7))
(b 39
(b 99
(k 0x42a2a6b97d0708742a8cdb0f389a0ebd)
(k 0xff36cd73941e89e66a6c39526279160fa4f4852d2554a3fd2d544a34852330d32bd2b43fcfa418a66692a154991b4e54351e43adc34a32319ca8696a548bd554ad35d0d7b98685))
(b 99
(k 0x115484854952742d2f1e686a2a6d0bb4292ec71864bb6c2425b7fa52bd)
(b 108
(k 0xcd5ea442f5fe729328f21c17cc64389cc8cde97054c55ee4393231a149f)
(k 0x1b62aa44ad434265360c6a5264775e95341049a6dca4c9b656891bdc994a4fd5ec8416d4a498725495a1dd27455ca1051542d2121cfd434f54c8c685)))))
(b 50
(b 237
(b 84
(k 0x935043fd7a5dc042b13ccf14a3d9023a8a21053b51c8749a0e19f3b514872b8de31a1425d0e5e946a7)
(b 102
(k 0x42a2a2d94ec710a63a421da4c6f)
(b 99
(k 0x18d0a8720cbd25c18c9e33a641c4832bc872da4e4b8ee93)
(b 93
(k 0x4f41afcbd31487214bb1dc42a64db0c530c866d89e868b65f9ec17af5454b66d8ee93)
(k 0x22a7b28c8324c5290651849dfe7d1a483a8c8d4caf449927094551d532669ae4ba4420d264392e10d7a95e7b24c0b7297ab148713d4a6d894bd50749ccf3950d4953285)))))
(k 0x4cd27270ac3d9064984c9b64193976671362768526ccf31463529221f2f541c9136ce533c9b4c90cad0ad2f6a224c9949d219da8253886d15194cd414861210aa5264db29d0e33cad1ecdb29d768b))
(b 184
(k 0x51e27591135ea8e1e72951e0e4cd1991853a2e1b51123a0a76a3a1a83a42458a3c4d0d41db73f07ba0d7a3fe8e85a1b2d)
(b 194
(k 0x51d650f4340a72f6b313a8a1b294cd1742d191f285cb442a8ea4a5a56a8323)
(k 0x8c90c2952b6ba4696a1a5398d33484ad056bfe32648cf554c714f0936e1a8b1594b6a2a4a8e86a7ea0951504c52de46f5)))))))))),
(b 102
(b 127
(b 68
(b 119
(k 0x9129cdb1546d1dd0110ccb184658ee8524a8da5a8c92558e4e82a8a0ab6eae31b41cf349ea6eb)
(k 0x1cc953c4fd2446110d728e6a7214222a3a9a4e8c9e62c71b4452d5267aeb0b23f5053e51f4a93ac11be4aa3e7e9e248a0abf042a7c9525dd6539facb))
(b 80
(b 101
(k 0x10d31c95112b92d4c50249b471194672462262b243acce2a8e6a7)
(b 156
(k 0xc51dbc41bea123ae53332d11254a7)
(k 0x75ae4df564e519275ab2c518a369928892a6d93a1ccdf5c9962450532d592e52752dd6551831c67a72aa676a5e0551d8cf5318788a3e86a5b3d509c3310e293aa682afca7)))
(b 72
(b 74
(k 0x27ac1514f918433384a70a49714e1e882ccc9670b143cf0623866b9)
(b 44
(k 0x9714e4aa52c5274ab2d43f52a788f2c11561990a79ae458d3a5c9f282a4a81ae6bf23e60a1a828da25c4319c851744fdfac14a8c75388d9c4952ac8929d733d)
(k 0x434a88ec5304bf08c389565383a5fae432c96119e25388da4a2394f3d5cc1412f062294e5c865a7c6d2d4a724ab99e92aeb0e25c956268ca148710cd7e4b9960f2b92ac469d)))
(b 96
(b 74
(k 0x15479164511bc3d1843e5fa3310c252f10e876c5414123318fa060b21d10c3b428878743b494333cae40912a90a47115450e93d21898a8c6d21466c9)
(k 0xaeb52c8c2b9224276a61fa7a308664484f9563533886c9007556715c8988aa42866590eb388da42aad921823d214334e91c7888516a791245524572889126293e3b))
(k 0x42bac19dca951b49d29c471e67ea36222e53f5033ce627c9c4972f612d23ded0d4f55757e0ab1886aacf10436f90ab927c406f6b18de951dafc77)))))
(b 151
(b 171
(k 0x94ab2c9494929625196a649ce62d6d3321afb1134cd9292a0a414b149d3165cb4c112f2feb612d82b1cbfb1ae601de1d8e99b3f639e894b2491305054346d254fd0ec773aea73f)
(b 94
(k 0xbf0cc4b0e26596260a4e5fa146b105c1ac693b7c96ac64c632ad892ae519304cb9e82c73d1c9363b0746b0cd7e73)
(b 144
(k 0x47d3113b96a6f193944de5b25)
(k 0x31c20a73215193957e639be4358a9532c4c58a839ca42b2493a620c563a7c9733e6eb0823afce6b1085244cf238ba2630d465be44a4a2323324c25e7e8cafc33c8992a0e8ca5eb1cf4e6b9))))
(b 133
(b 119
(k 0x54c5b0a70a4ee14f4527519435253588e9720cb132c1be9d1f88324662a283b984eb2aa84bf101888aa2393a35911284837596236c5b53aac1118dd4cd64e92d11ca7588ee85)
(k 0x10a9f2e501444af3c4913ac4294e5ca0e88a5a7ca025097ee92028898e5c9d646cc753996fd1d63b9f64a9826da024e96a5f823c3533494c11e25597e41c0572df))
(b 142
(k 0x25c404b65590a53b2519304b932d074944c5012bc33d2f256ba3688c0c29cb64298a508839cca72152528572e9)
(b 136
(k 0x9ac35252d4fb2bcf1060c6de25391b4b4952761adf1626b94e80c0c53a02628508b75386a32fd)
(b 118
(b 187
(k 0x29d2541d3158c27a737e9d262aac8d9f67898a86a4a53a069732c28cd62c477399923a4fd3248665a1437cc9b494e489114c5d695996e5)
(k 0x11f38d112d4fd2e4af32503039cf4b99ba869188894ee94ed1f518444a74bba454d2edf2d4cb3f4b9868a73f4c149533394cb81c6c536668c9927e8c986a4afb))
(k 0x24a81c042d5d680a1afd25c1be3251a7a4984725e1a27b4b4ed03494e2df1254650d3f57244a3e8893e0b6972756364962494609ca4b9271b1269eac73f404b1a4a2f63b809cb2d81afccb)))))))
(b 96
(b 109
(b 183
(b 127
(k 0xb529d0d47c7b5f421aa7a9a0a2c9d297a3f290617e8da42b2437e3e989d6428c26183e8ee41bf4e953cf410c774299a608ab030f34f875846470cc430ecfa54cee7ca1a608553350679)
(b 94
(k 0x13130c972d4792147e90a4883cbf4c340caad30716d96a7db7c7e9c68d9ce5aa06a7)
(b 193
(k 0x3ecdf40c8541ce9)
(b 215
(k 0x14938d1b41ce939c73c0c3f6327590a819befb)
(k 0x126df3f51f25cc329ce93bc326fd37ce96dcf5030c37d9be74837dba71c340f2e36ea369696afd23703119699866fbec8e20686b7430dfb1b4a4e738cbb8d)))))
(b 159
(b 163
(k 0x91ca40c2a76aa031b35cfb)
(k 0x80c7cfb4b50d46c97a62aea1a9585ab54ef54cc38dcf486a36c906acbe3e0c2d54bcef5a9d32910d94a3e6ea5a8d9de1c71f4c50d0776ac6e9641d31404d51ba5ac6d293beba79))
(b 135
(k 0x8fc051b3ed3d1f6809de8188fa0675435aa539824c99c7da1a8fa061bb574b50d8d9e48db5c27753869f64ca06f9)
(k 0x2530323e53cc4fb51c6a9f68f94e2f6a781a8671c6c3bce9435ce7db5c54cc99d95e968b25a94e081b1b553b2b680a9dd24a4793552d2d5e64fcd54b51b1d3013ee0707))))
(b 115
(b 129
(k 0x2b6eb92a5afb29cf13053b11ba9a4a64bf48da4b03)
(b 183
(k 0x1d6fb058a9c85719d27e8a9bacb17de4c0ef0d3f54e3ed1b3f547354e34c5d67908fc34e94dd4e799f63eccd46ce375cf479c0c2ae3689a221538d99aeb7da1a4fa06c9)
(b 159
(k 0x4fd4747d230793bb0495c35030eb1e6a6aea3e60a071b)
(k 0x28ef33c4a71f679ced3d1e4c91478fcc4e340c2a9f678a0609753ba4fb40cf24d9f271c6c2adf63b93a202e35887778a1a4d9f255c7928cf9538077b4bacf2abbecf164a0711))))
(b 107
(b 151
(k 0x495caeb3154741d1f3f4334856a98ac94346598a39a4ab10c1699be9d)
(k 0x66cb60ec909299aeb64bece7274e304956275b8d073ed9a2a6eb6e9ce4ec4441ddefd1ae4293e669270304f4351f729fa495c68293e102cd46d2d374a3475d6d5))
(b 113
(k 0x1252bdcf0327c28e3680b7cfb125539f677bf4444592250d25d031e5053b93ad51254e9f6f3)
(b 104
(k 0x4c50344428de688b14fb3f4e1111799d253b344951b41dba7798a19621b6de61baeb41df6c9)
(b 103
(b 119
(k 0xf309e7581f9550713ccb7993e21b6c7712d889fa8681554e629d75b83b5420edd88a1a929fa81a3e1ab07779c3010eb3f68e628eb1b4495d680954c583becd7)
(k 0x80c1c9f3cc47de27e9e675a8e6b83bb54df3cd4623ed53f4a7949ca0aaa788b149d))
(k 0x1e683936409123694e1fa8941dd6d5)))))))
(b 104
(b 120
(k 0x13e30b34e5324cf20e6b96a4f94e67c0caf3f43982159eb947c97445b64c96a2d52547d113349771898a451124e98aa6a2a3a8525dce2c6974c4c549e5af3)
(b 132
(k 0x21ac91223ca4a579931133c0859fb0e366ea2292a1a8399e5f972e90c32e5566e923374b93ed0afd067c4eb61e4cf474ada5ea99331125d1f9f947998b1be61a0c6731e64af3)
(b 72
(k 0x20685092c0d0ac315e61946728a34b51147cc3748306229125a8fafcc325696a3ea379b141e52540cfd6195e7798ea7101075861d2b938dde10d729f3633cc96d1525102968ce92d6d7ecf)
(b 48
(k 0xc930c326067e93e74a140ef42b272d1033bd0a93cfd7e12d83bbd933851180b3ceb1e6429f6839fa1d27ee34f32e88dba4c333c4fe0ef39b8a2c050d394619e67d9ce86d8c4353f5fbe622c5)
(b 144
(k 0x4044f395251fc911550733cd7)
(k 0xf33cb14611baa724ccd0936294e6b9fc24c9f6292e6b9221c64b24d4e6714e23e5d18d8a6ba36488e346cb535ce5244fb1336199e7492657b149e38ca7374cd394d73ecfef9))))))
(b 112
(b 93
(b 132
(k 0x7ec1d1f33c8538c9d37c435567ea528f9be928df4e90af3)
(b 72
(k 0x11f44cdf4452535ce30ab9190afd41d1b111719fa4add2929be82c3456d3aa4a3e7e92a2ae7ef3)
(k 0x6493c9d1fcd71aab292a7889f9f9ae8da92f903dcfce537d1b4044a9e2854f92e444c53a4df3f5566b90c0fd55a05c678a2211d37444f19f8225df0d3353730cdd3c6025b)))
(b 117
(k 0x1ae971ec813247ea569b9ca649ae86886b260e71888bd50d1e44bb25e6ab07c9bd0d4757b4b481789fa838f282885154fd3e52a1b667154434f22a90a5b2024c9caaca7e51e1a7790d929f)
(b 123
(k 0x1cb2d1e4994fcdb19cb51fc9124a789f23ca1a0fd429c686a0492a0e7ca54e648a7c215b60671c9c44d13e71838cf67e6d8ec339ace6bd8fe9d)
(b 129
(k 0x103274b92bc649d26f873819c6ab)
(k 0xf25596c9d10a4b93a79982670ab5c95e4b90c7dbe44951f7e9d28885793b3137d117987e992ab27c9d838799fa3c99283aac970f34e9921539ec64c17ea7d0adb)))))
(b 94
(b 120
(k 0xf731799aa21a39bcdceaf46ce3079245e68d99e4c8d540c4ca4a98bcd1b3c47b428d520cfd33ce6b9)
(b 72
(b 109
(k 0x1d27ea14df02abf64a31a3648a0ed3266d73bc74a628d9fa839064ba9c465e6928f341d0d3bd03495ce5196acf)
(k 0x3540cf7e93692b6d563f4ab27ce353b0cd70cf739aa7db04719e6a29be839de3cd366b8ef3f5033cd9eb5))
(b 132
(k 0x222791114c8fe198764d946258d60d72538c9953b0d07122539ae678da6f90a338fd41ca74c86f9fad3098bccdf0fa442a8ce678f28510d92a9cc6b9)
(k 0x67b4ca716a83304d72449b12c83883ad54e6b99e6b))))
(b 92
(b 120
(k 0x125759fa8894ed530425471279a65392eaf1077994e16af346ca74950a4b99eb9)
(k 0xab0145b055c6d073bd452da9c2d4a76398a609ce519d607992d927926cdb18aeb3e55e7887729cf926c81494fd40d86d3))
(k 0x28cdf304b526c232eb55b15252368398a2aa924da4a33a9c28ce77998a8899e4ba3671851cc4c53f4e329d1b40cd739d6acb)))))))⟩⟩,
⟨⟨(b 137
(b 121
(b 111
(k 0x24af729d111f24b8de31c54a90f74268e4a5338891192a370519624e5b31ce12a5ee3194ef10633de6608957994811bc8516cc33e64a6294ef5)
(b 99
(k 0x494c3368eab89623e5154b95e931626322cf5)
(k 0x1ee5ab4c9744479a6cd91e6cb244c3115659ea54a5e12942bdd25394cb45493588c6cf04bae53d41612498c64aa5e2129318e2a126b533d0911546b0c37942af18d62c5)))
(b 115
(b 69
(k 0x2f48b4950d10cb132c4b9ea21884a2a92bd542659bc7a9969d3841ef2715a6677a5e75aa4a726ec188a9c64a8483896c3d66a38a866625ca135d2522cf34461a17a4f2851522cf5275de1d59693)
(b 173
(k 0x284c5109456669398e869f2b1946a29c42c5667ca4e50821ccd8a8d4bc4157a98a2a6ba5e5152f45bbc4eb2c17b4549cd14cc58d4599a3b1523d2626b27515333da5ea7)
(b 199
(b 120
(k 0x4cd27495154350f)
(k 0x1f2f18fa3692cccf322d11115389be679170d0a959a62308b63d9422a47b2858af712e50922928c26fa224e9161731f445155ebbc11538a8484a2a0ea5e6716c8b345260dd152bcf6a7))
(b 225
(b 154
(k 0xeabd269169ec7c1273d5ea132528a9e9df15)
(k 0x1231f4d50d4448b4b44cd7aa39972724293c549e97263a4aa9863c94cb4ce4e13388a4c7b8ad5ca91275e94e8ab2621a7a909267c8a98dd1523ce1459d71d))
(b 251
(k 0x155a0c7c4fcfb8f93f4d61a97d443bcf78fd1c47dee9994ea3c444f63e93a228494199c6c7f9e63894722dee889f68687531d9731)
(k 0x49d094d4df14584a3e93a671b4bc8fa6a779968691f79a5e1eb454bd5384cc42f63a7794e86a2a4566711266c991e939338aa5f25))))))
(b 118
(b 111
(k 0x5cd171d3f40731d22c817ba6665c9c99a43051218ebac7ba7aa1a8a96a5284ab29aa36899def5)
(b 105
(k 0x45badca46b7cfd0f6319c290886f74cccb)
(b 117
(k 0x24db2b9374952148921a3d952498869724418cf2af11d58a0a319eaf3)
(k 0x25ca3086a2c976f9b244a4a434d910d2d91690b7cfd4dae4a9214cb058a6ccb33834a6ca3235163c88b34c5b32cda42ad44891d435167a886839faaf))))
(b 109
(b 111
(k 0x1134b4dd3cd3f0523ca421e9be329a2a73ece10ca828de7d9c2e5092bd543849e6908ba995218fbbc92a3a8aa4247d214bd15ba91d4dce118cdaf7)
(k 0xf31414f4c70929d251ed634bc57b8412efd8aa861e52f799be126a71e49b3bc16dde9722612c506f98cf212eef53966d1))
(b 111
(b 133
(k 0xa72da5c8b1bccb4cc1b5964b9ea4ccc5105531b49753a4ce11752798a75a225392e63)
(k 0xc68b04090c8b79aa4933ec1d54e72858a4c8b18dde549fa789f61df1f49d132ba89a8e689e27dccc3ecc64294e9b9bf257aabc41cfb3dd276b9e2888f77e8ef3ddeae1))
(k 0x10d58b846cb2c973ecef3cc245627784cd4758bcc4a666868c69e87b24e2a93bd55e0f51bdb2b11ecb51faaf25dbac5))))))
(b 157
(b 109
(b 117
(b 155
(k 0x2245551297a12589bcdf11ca10b67b2cc44936a19be57966633cca9)
(k 0x47c8d2c5273d4f317a6f9e2a595e3b52f7e9e62635f3d46fd1d2155e13192767996a277134a5556f9127ec342257a57a1a5a9be759e6e5))
(b 111
(k 0x24f331864b9e692a5b192c4485ae9386f35cf59d962f7116276f7464e59b9d6599e2a3)
(k 0x838f292b4ca119a61946b326c279b25192e1c56a3195ed70459eca15ab94465464b53d475334861292a5e24e9b9e28b26c7b2cd8e0633cb4cb7285a2df)))
(b 115
(b 144
(k 0x1db35a9a8a7ac34cb21276b361969322d8e688bd7ac6503)
(b 88
(k 0x37c3d4b67cb143713cd34947cacc7aaf435dea3ba84a891a5999a5197a8b0d72898e2f4c57a9a6cb)
(k 0x314b6c71ed3d2a4b740c258f64584b9ea6f31c459ecb64e96e5482358e5b2847b2dca93bc7c315626591654863b7c44d2ac532e1af3)))
(b 121
(k 0xf55892a8890245bdcc74c50327422612a2a4cd9093bddae92a863ddea98a2286c1c699964d9226297a31bccf1)
(b 118
(k 0x852c4e526c3adbe13a8b2c5ca6890ab50eb5a9ea6e9227b962789a27e95eb324e8ca8a78953759fabd031c7de27e92618cf74352716dea839e623ad92bcf358896af497224b532dd6c5)
(b 111
(k 0x464f5364f13dcdf35d25394a93ac0cb42bd4de4b88f8e26d35c7722cb139526222f547cd73f4a992eeb2dcc6dd107214936b842bdd2541dea7e9cae1)
(k 0x1a6d135c35dea8547d5e4d96e5996acb16275832db2b124c976e82a4867c9967ebccd704342996508f6f557b14e1))))))
(b 117
(b 167
(b 109
(b 93
(k 0x331337a962468762196e9e9bcef21a7b0f321a425b98ca9)
(b 210
(k 0x1153be874511382ccd2d47424d42af8b65b9d719)
(b 197
(k 0x11aa91bc30de23797a90a4c791ec10ebe7aa2a31a6e97097669de638f685)
(k 0x25b454c5152dd1d4bd213bc1b4474990a4ccf518d15bb91a24d664cc8f18c85788d48906718d1a428579b50d4cc46a15264f))))
(b 121
(k 0x3d5453798e85234972a463048bc55209121bc4c62db3ca70c65398e549134dc857abcc454ea99a0a3192e93)
(b 115
(k 0x98a0a86bccf129c7b06f36b3cd7053cdc4b1bd19234b60dca13d96e549dc2a52e509224494e2349b3d996eb0e2869e21427132c67435ae0cb1f1ec971d54e1e2a73bd153f48d35c799fb0d32cda93)
(b 118
(k 0x58a4cf518c1caa32350d8f9334650d9b9dc55ca78f8a2c7dea4ba0af303cba5468694e1e49129de64492eeb)
(k 0x1454dcde5b284a918c2866e86a5a937aabc0c77725d05088cce2686a7a8cbd55e434b119d112dd52f3)))))
(b 187
(b 154
(k 0x9eb74b9514d13cd0d0f65e8863189e6588f9ec9350abc436329389bc652952e7a28f4b3bd3741d41a2dd41e3637ca4ea29df430cbb182bd971f25e8a869de8aa32454bd3ce6713)
(b 118
(k 0x7896c634650d053c74f12d8c68c89365c9c2daf679a3290c1485aaea287c9c47919d0d214e58fa6665ac41e7572a8f2788a2a335772a1a83996eb)
(b 109
(k 0xbd3de4e5b0eca123e99ac5150ce4aa323c91aa91157b98679a86868df3a4f32ce267b0bd4b9ca4694e86a2a2ea89c65be99a4c1e49e2197a5b91263)
(b 100
(k 0x678acc34650b2dc25f0b58bccd73acef)
(k 0x25c658763b96e8a9d623e7999b77589de6f03acb6971ddba99a860772dc7ceb619ec1af1f3bccd3a87996e6635c7729d154ba4c3fd222c4a724ceb6ea864b96e19eaf2f453bcd0d669de63)))))
(b 177
(b 151
(k 0x9acc4fd3d5271627aa4e31c7c28b3158a1a93c453b17389a6a768a331c9530e3f37)
(k 0x3a43c57a6f92e86b1cd93f41bef5789b272a868e9deb902157b3774b3447db26f9665aa221ec93145332668c9f2f574b743f66e869e27aa663f57237ce9758e94ccf11eca950d0f4363ec3))
(b 151
(b 171
(k 0x3d547314341e58e519871f3b4d14752f)
(b 193
(k 0x1fa8fa544861a8fa16b10bd549da61bacf5)
(k 0x8fcc5355c52111f7a94e3196287a5e9084d5ff313f52105399f538ec34f521b1f2e92b8d266af94e23f454edea1333d627454855347562136b132cbd41cd14ee4f77)))
(b 115
(k 0x4341b57a489ea3aa1aa1c7cff36421ab950d211dd7135d114d4e24897af722a7fa3e7894e759ea90ba41b632909279ba5e26e398f96efd)
(k 0x489b24ba1ac70f57ba3e788908ded9435fa67849a146f74ae46ca76a1a225a97a11acf29d352141460ebd25dee1eeb9215353c51174b3408fa2a319c6ef517b97a4ccb91731f444a7748b747dfadd))))))
(b 167
(b 97
(b 108
(k 0x56259bc22d72829d6a932c330cd65a667297270a740f2b979a1a709e2689be63)
(b 120
(k 0x9d18d9a61b3cd3048b3461158636997af30669855e9318e6ba2a828da8f9e21b24b16c9335dea85186eb)
(b 84
(k 0xe531c6f8e111c633959e63ae4f12cc829d67a9ee789aebd0aa6ca266b9e2469eec30428accf434ba4454d3c5313955ecd)
(k 0x30c36a1a788ee82b4cd7334b10f5669865c98e2ccb931c3d62275af4c64306b92cde35d26198f6759e22f493639de1aef72f47134cef37d725b))))
(b 107
(b 121
(k 0x1eb0d4542c5caa2a2a53a4c0fab74e962428de2d8a9234af3646d45b3c2671b7aa8e464ed55d4798bcc284a7498de5493a69872a74a1504d329d16b9)
(k 0x75b0d0d2ccdf214cf13126c6d61b5c434f36788b434932c58e4b96ee50a9275164d912116e534ca10e2d725e861169d3690ab9))
(b 121
(k 0x2ccc36b93378a0a933d44156e6b98632c1b55231c6497152498c7334bde2cf0b75de6288a5a94898b0deaf3)
(k 0x79aa4cb3c49d234ef2cc3cdca599bec72dc3b5553fd47789be3699e8d936899ee6c84c606cf046d0c9a388fa688da932a5136b9e6c3))))
(b 107
(b 177
(k 0xe586a06369d2429b2c7384435d68fb0cb70eb3da0e5e9265bb7429dba7299661bcc1be394594e6890a5086ba2c9b29ce5a1ae408b74d45265c853a4ca91bcb9275e6cd)
(b 121
(k 0xd74351129d31455052743a61a7fb3c16ca16b8e5539a6b908d34662f312763926549df07)
(k 0x70b5c434eb639c2e53cc7e9c27993ad1038a2cb163b743958e53942b91be689fe5e99e838cb3bd072e5ae5385163e75b1d1d4f52f3bdcb431ca6eadc85)))
(k 0x42b34df2e4f316e5c98ed90798f9b2116b3749723c50d234ef6f886adccb79b0c3a5ea6b97272a0e1ba713bce58fa2237cc356511789e6bd)))))),
(b 60
(b 109
(b 180
(b 174
(k 0x45d2d3f4ff56d0940c7e9fe29a5d84a067b8849ee5d96d9c4268a4a4ff4feb71d)
(k 0x3cc9327f1d0d578d7d9b04e44abe3c8ce2792a379e28e8fa631ca378c644a4a7eac4495fe1fe94bccfd3ecf140d3218c471e45f13daa4b55f1457dc753353def27))
(b 81
(k 0x3c447d1978a4a713cc40d266e912518ba79a2a990df9bbbc4edf667a2a2a33f3d5394b499a5b1566bdc515fa8fa566e9e296a3a1ed1d1742e93e4e1ba671be2ad5)
(b 117
(b 184
(k 0x1194fc3a5123ea64f3256a8a76f7063448f63e8f2d5)
(k 0xf723a95c7d234cc354fda28fd47e3295d7c515eeb1044a668a77946789e66a874d1d3b8cbd489a3e7ba76919d27ea0e7da363a51f9b9193dd1f788e93dd1339))
(b 135
(k 0x1e67bb8cfb46c49a724ba8a8f9364ca324951b3de4e4709328c694192e3a838a4c973ccdc41bc4d5)
(k 0x74a648ca728f88e4cb94ef224454ded519a719f6729aa175e28a818c6f175327d1e4264fa3ca4c6927d441e22f3186f4c82e9e3397286f6a87ecece325cfb394cf27293cb47a1bc7520c7924c9f41)))))
(b 104
(b 141
(k 0x3ed153c55340c972aa818ea4ba8625c758fa5721)
(b 155
(k 0xcf0fba892e4d8ea3ed0a4cc631d49790b8ce905d498fe0fa631fd2d4a828bc4f540d0a4bb3449dea918ea2a3272148966927485f6c5)
(k 0x1751f1d4fb3c4618ea9540c788ba3aa143ecde6e90a49845cde3ab8ce940cfb10a88b74ff331f668aa6749e6429ba18d113ecf325d03938f338cfb47e4325)))
(b 89
(b 154
(k 0x6a9ec315ee929de8c9aa3a97c6a92e2ea2a3a9865191b889fc969267998630c993dc75214712e83a9e727465aa4f)
(b 174
(k 0x33c857bb35034dcfd3fd073451b4b481b94909868f90a0c63fb3489a7e91b0d0788a5ae31a27f89fa5af747dc612166b3d1f789cad5)
(b 149
(k 0x27e27c851d40d1f0a0c7e321ab1f90d7d3327e7ca3247d117da07391f699aa2819035467e3ed514dd0341dee17463545ab27)
(k 0x222fb2e98691a06d133ce938ca2813e3329486be7fa561e67dca51b3fcc5939c6d5))))
(b 149
(b 64
(k 0xfb335373754147446cfb9ca83730a371a6e67a0e6eabe3563b531418faa29da368a99e83c643de22579be6a8fe5047f1f49e2324fbeccd3558b2715f8fa9a519c66e94d3755fb383eb8e3b21)
(k 0x5d2652928d734853f40d152bc3163e9d98667c644259ae5))
(k 0x126990e2e313d2518c38d466fbbcd13cc315d26f9f719)))))
(b 48
(b 109
(b 180
(b 64
(k 0x109b9ab6a2aaaa1a7e8123c894ac205363c92a44c7c4ae7e47abe44c142bf293fd1f6a8fb4adee99a4b27)
(k 0x204409324f1f47909cb14141ee4f174799396272ace3cc713de0a671277b9aab390959d5f82a3e6f))
(b 216
(k 0x27a4f4ad5f06ac7e8af526433a369f9ee4a4f737a6627933390814c8f68da6647819ccb1f6a8df27)
(b 184
k0
(b 200
(k 0x3c88e47a6f1f2a2f71bc1be72afa3a7ab548f9234b4993dc4f9ca6623f4d3543563e7bcb5eb7b)
(b 196
(k 0x8fc24f7495933e53f474224fd318f6788df5f06ad065705151497262a32547ef739)
(k 0x7accc4951b31ce51d08fd052b31a13733dc92a6637cf99586325d593552d3e682628496129dd051b315514e52d3dca68c66eaa237ccef705))))))
(b 104
(b 180
(k 0x17757d674ad2512e8fb95331022e8f1349e671a5608fa167f7757d2b38ca27f0f38f8b9cce567e9e2b387bc9cf1396be09bcfe3f7759e8a63)
(k 0x1115051d1bc445e6749fe4b9ea819e26e9ca6289ca5663266279fd1d2146f7cd6c7198a42851d8a88bd4fd7b8de315cb4549c47d271bd394cd2b7b9ca51442a4e87a8278a733f4ace54ccff63))
(b 149
(b 180
(k 0x82b546d081bdaa29bd9d1d013d0b671a5aa2f9cb5f0f74fa0a9399e8e871bdd091a51f396be63)
(k 0x10501467b18e3f7bad830e137b82ccc7daf60fb8fbe6b68d88db0cddb1ce55f11bb3abe13fb1af71f0d5bdc6e7282cf51d1518fabe2a281e5e7e8da6727))
(b 154
(k 0x1f6cdd0559133546561a32d125a0aa29cb8ef68dc1471d8c1c6f9999aa62d6c4ccf7958db271c6212e33ed113a66610acd4b4c57b838cfb4ac7dab45)
(b 164
(b 89
(k 0x13f68bcd33123888e23f863176664bb8cc50b3c867e96aa262bdce506f9b99e50537334c53fde6545114851f504974cdc6d5)
(k 0x1fed5129909fe9faa26e946889bef313f66b3c25ad156ccd6a9ee85222a0a7a7ca4248d2150496ccce5bd9231fce518d94a6eaea7e91b54f724288cce56e3))
(k 0x13de683b453737424e278f2d12adaa853dccf27242a4e4b89cca6227b91f1b4fb25e42e30973fa4a319217b92918c62a728fa573d1c72713f719f642c85aa95))))))
(b 54
(b 180
(b 149
(k 0x19ed53dc3ddc684d7c19e95379c640972bd8d538cf727cc64c86a92c990f76a98cc3af899a04b92146d3950349d9d1f)
(b 109
(k 0x20cbb733f4ff3dd3724c47cc649c9cb1212ad9f61c6934b5373fe2b6724a4c9aa3de2aa1a131d)
(b 104
(k 0x2e8ea6ea667d8cc233946f0e3414673f6ce4b0d17999a2cf4756dc699a3e729f66307b9cb15b388e93)
(k 0x7d9fed13741f77331a569fa3e7bb8c4cdc67fa6e9f831a66e3394f759cff95c151d13f829ca3f4ff6aa368f825a632ec14ff4751f719f695))))
(b 156
(b 149
(k 0x48d154f4b9c7458d32729ef393d447dc67d9628b95158d3955d5b3d53d8aa3733)
(b 154
(k 0x47e9ae3a0c953930d674552d20c1328171a367dccc93)
(k 0x2c7394c8c69ea567ba2afd394175c6499caa8a5a1c6633dce54aa3705088c7d055ccc649ac45ce3a7ea7a998632662a4987d27c9b254793dc8524e72b9)))
(b 216
(b 149
(k 0x11e2ea14910c3548967f1272ea0c8ca3ead91949d5f2529bc7c839f9234cd1f71a048fa32b389bcf4ed65d1959c56999bc59e7a99a322733d4c9ea93)
(b 109
(k 0x1029924c465e625b137b9fa8d9ba72a3f61079799fa748e5314e98f99e106c538d337b97447dc67499e81a5a8c939729277bcdc3783b17c6f428ea3c91e23e811d45d1bd06d5)
(k 0x258ac4c8de49bdcff40c096d56883550a2b7182eb44e33fd0724d2afd20c4a91e3540a27f25b8ccd408c50552641bd4a292b47dde93a66728254ba2b3f91f3dd3339526b1)))
(b 228
(b 36
(b 109
(k 0x282abc7d3b514f74b5330a933bd45453d4b632ada8b151ee4c88dcf5063a9024a8c739)
(k 0x71a0b4154515444cf22262891829860e331c44ff41e2a95095799aa669863a8a0a4ae33ed37355153351140bd45787d20c852e9ba6185459ed51119ea828ab8d02f1))
(k 0x854d4fd3ed5111588a3249a0a951261c69b9f6df5451133502f515f8ca7a8a84ae3f3d4cd5b54daab9093999864c93959c8accc3190242b567aad9510e49337632f1))
(k 0x9bce4afd049f3bd1d2e47a84a98c8520c1fd0a4a9c72546c6f9cd4c204fd2e672af9dab9a0b3d1114a9fa1118aa3ca0a223f98d62254ef18deb45)))))
(b 78
(b 104
(b 180
(k 0x1d5c65f0f1678fb56d33719e610b714568a9587d9d5034cd4f0759fa575b8f8cc3c59a3ed4d4b4891e4dd71a5654c3963eada4f7759de663)
(k 0x4444682ae663214050954459e254c57985d0ba95718174a26e9ed0a2b05433))
(b 89
(b 64
(k 0x11141c611e627311505c6268ac96a8279be43c5aa329e6688f22887bc550547d0f71a5721)
(k 0x21499028a14373ccc33d882a2b11378ad21186378cc22a14975864292122a308aec549b4ae427a98ae307bd7dc61ee2b47daa222e340d1f78a14a21e2b28559341419acf38e2b213e4de4b))
(b 79
(k 0x319c721444dd3ec718c290a2279069948a0bc4613d5510c67ec85c666a0e051718ac0bc2b2692c908cc232a50a5d)
(k 0x19acf28c25cba1377bd7e42e33746923e4fcc541527719caafa328399e38c7930cf31e279a227d97412d0a79b15ea6d))))
(b 180
(b 104
(k 0x59c8f9fe71bbcc53ec7f9727d87ea3f4571bdcf11e68a926a185d8f9e2e5)
(k 0xf2e3454499c62585642c141c7153190242926f1106118562662a1996717c470ae0a2ff2731d0512dad9458ea7b154acc6b9))
(b 216
(k 0x214f11b415093205de7b9e26abd5272369f866a15aa3ccf70ac71464d59389908c3565a408ba6e8ae2a1ec81534a920cef24deab908531456a991f11b62ce50f445150972b24dde78a4eb1)
(b 228
(k 0x88b541c65d15c1482a721987b974c6f10938c8c614542b8c1540bd44c8c677a32a9a0a1573dc15454f4bf86a4b51b48d7f41ce4416aead8839c93955e7aa2c5456b9)
(k 0xadc5541092e5d5b4fcb15055146e73535cc457633d22a1ef153d572888da18a8f972f723ee53f56345))))))))⟩,
⟨(b 102
(b 137
(b 171
(k 0x4b662b10954b93e798ee58b147ea1aab0816c9be27af34fb0432e0a758ee458a32ace50cc3b4ab5425e5a3a8ba2c485798eb6e84b1ac3b11d173752316d0224e814f55b5ec6b515530a28b16e1ab5)
(b 135
(k 0x2544a8f28f88b5a93a8528cb908b799ee928862db648da1a9ba8e919eea5a2695a5c3ac953988613b254c5162d97ee5)
(b 159
(k 0x12eb9364b535412f98e4e3294ae6ad8437079311ccb9e9cc365824596a4f91a1988e21a146592f32d054dd5349c8da88c1cde7a21a9732e52c523e8c90a9ea4a2d556eb)
(b 131
(k 0x205624aa4f072e52546cab4143953a4992a829963dce510d0b146cb49473588b731)
(k 0xab0e54aa6255a0e23e96b95d63084acb5053c486a0f1f42b54172c54ba627092230bdc225723c8c292916588e542a0a07144ae4ab2541cc8b7290a82936b5989772c58af3)))))
(b 127
(b 169
(b 101
(k 0xd6a7222431944f4ca8b94e734150b)
(k 0x10a8b0431cd2a448ee3884eb94714195454ccb4f846388ce218e61d8ee23833b9506811064a9ca3896a60cc4254654fe7a93916bd842ad51158ca7a9a0a659ac1390623886bf))
(b 133
(k 0x1069d42c433f4f12142193e42912359e2cb029b25b209f2592a1907d0a1d92e5aa2c56cb2a4845a54b520cba338329ace94b81ae7e29a7c54cd695074334288ba4a8da326b10d56eb)
(b 97
(k 0x10a106e91dc53165d66cb950522ca715707324165ca4b8e621a0e1cd5653845a7d0af1)
(b 151
(k 0x13d32427636c11d49514e83b14465faa99d65597efb03290ab51c4893a454e36ab7593a1174910d92e5)
(b 157
k0
(b 187
(k 0x17b94bf507085c9a36bd9565fa4e95bc4c90a7558c92acea57835bac7742898a2c7310c9ea62eb2fd2ae5)
(k 0x11f88b94c53f4c148c3c58a6095683860a2d0b8304a6ba9bb15fa7b9d2314853ae0e0e6a722e8fa36a4a7e55badcb3d)))))))
(b 177
(b 101
(k 0x86a9cb910b54de692a2e81b94648b11ac5b53a2242a1a4e9fadd0fd2e582929ca6489ebcd4e8cb64f1021a1dde6a6a72d8e6588865ad3d1ad5328c937593ae9)
(b 131
(k 0x116c92c4a3414a713d39879b04836f94eb923e6494688a0e629ba7499653d1460992519720c98ccb5537d82167ac1396064653d32de731)
(b 141
(k 0x206c15cb7c5f98274a9c971ac6f895214d658972b525a0d621c354916dbe1add688879994472e50ac9)
(b 135
(k 0x374255725a9e653ccc53992116855c9c3190f15c94e74946116971c56364c3479886398d64281d954531ad16c1)
(k 0x20c4f8b93051129d92f33f50318ae92d42631f7996a889d27082db246b2d52e116c929c91274b932d0add)))))
(b 157
(b 131
(k 0x8cbf4306228cd14e542c97a1658a4e8c9197e95439a22ab11fb9ac6b5a8a99aa6858fd24ca33263331)
(k 0x1531e65592e434eb5ab74af2e42bd7275a3e4bd1947ceb2fde6e50f38c9d672a16a3a4a3892e558c14fce54b50d88b242770d58e4e88a6275af692ad616a8b3acf1324e5a98b5434fd28ec93c632df))
(b 187
(b 141
(b 169
(k 0x92af6df44495a628894ec9)
(b 81
(k 0x5ab2c9d1dc3aeb693ac40a7270c83e21a2cbf)
(k 0x156b9324df1125a98a559926529c0b6c95395e629be7514e8f9d2419be359c257956a3043aa91a41996172812d46b2aca7ae93142e9225d5e7097e95)))
(b 117
(k 0x1313749f444af3f51f2d52937c102859fba41cd2a518ba3bbdc465be539ee65bc458d7b6f9fb0d)
(b 133
(k 0x2d4c93ac9f4442550d6fa229728ce1364ab15d97a7e7090f51a3e5a88b1ac3312d2a324e12ae1aa70588cc7711d4e22d927497e3595685)
(k 0x3250d0a76c892c4d8d575234a5316f996b917b9d95e95a0e98956f1))))
(b 197
(k 0xe9539e6b9304186c6c92142e4f76c89ea6ed93c5fa5aa0e07140a8cb9234a774a1a27a8caee731fa83cdc85aa697c45e6c5)
(k 0x20b1313d98a6665c7d0b15398a66b1a8e9b99685c5c2a7171da1665a0b0d)))))))
(b 117
(b 120
(b 104
(k 0x2a311395434d4af41d17374fd12d8390a47c912168f9fa9571946d925e85a3e2a6b547d2f989054bd53409538e91b1c45257696c7e8af3)
(k 0x23e12efd28cf1408da27d2abb0951389e4c9ca369d6b530c25a9f7988e39a6e449ba519e24c9cab923e4993247c4d3053f434b524c38a65e678a9caf))
(b 165
(k 0x1e66caeca33a4d5304b510d4a9d6ab10b398b649a9caf07bc2f2e9f8ce77b06758f74fcef434af399d2b10b12bcb529c9e0b979a7c79354af218b929cb6990b92c5e6579aa3b54e8f9d2bf)
(b 93
(b 144
(k 0x4fd1f38cb537cd5)
(b 149
(k 0x45cf727a61bf50b4d44ab7caf3543f52e579aa538c69ea171f)
(k 0x3cd764fa0b0d16c7702dcfd1f5a53755d7b42de6a71476f9c698a2e9f85253f98a3e95a17774ede68da6eb917e4dc7364ce35ed1f318718868d8ef632ae959ce7a09bcf5b33f4357b3bcf735652fd)))
(b 75
(b 144
(k 0x89a3678ccc47de696a36e538cfb464d5)
(b 104
(k 0x38cf32645319c932ae79c2c3ed576c94542de647dd243051bdca7799ca869d273)
(k 0x8f95e619824b926f12acbf2d426f1f799d278847d86f13a4d93350d1378fbccb6a71176c9e64b8d93dcf34f8e65a95eb9)))
(b 66
(k 0x812d87b9650d5c92a9f3ac24d02318b6759ca86aac3cd57398e92d92675a9c1ee43195226184349b634f9ca5392629dd6b1)
(k 0x26e7b9d2b93cca735489bc44f96253c4439a2271a5693a462daa675bf478972579d62e5e63add26a81e2854f956bb2bc4c9d2b93dc28d3e619c67b9cab12196b47))))))
(b 99
(b 177
(b 112
(k 0x6b0ede6671fd073a4e52647997283a56749267305ab35e688a3e819fa6f9e24ccdf515ba5b)
(b 101
(k 0x26407b798ff7b4c87633c2c734ac933ac1e6dd41ce53a56a5b)
(b 178
(k 0x20e7342cd5264eb0d525cc137ea631ad6ad9321e6b5a2a168b05acf553305e6cb)
(b 200
(k 0xcb255e6a340cf135479860b2d0722d0d355ba4a838b0de31f1b2217072e4c179936a5a2281ad430de2e9)
(k 0x45a65073c46b3551f2d45b3943044f3c8b65c8ce2e4f14d81de675347d0542d160b6992d4d565cc4e9)))))
(b 127
(b 165
(k 0x1cf0e855450d3759d28ccd4b44356a979e30b078a15771f)
(k 0x1cd56f302163f31b2aaa7e87ea2ccb9b9d6067b1996f39488586b748f8e67586b4752b4c516e508b4fa56659faa28215768b27ccb8f9d6f1))
(k 0x669cc929ca66ac65b4ac394b6bda0e3984452579a1acd37c4a99a94a1a0b6ed83b7442e068892983a1a95a3ee55a9e32d)))
(b 120
(b 137
(b 107
(k 0xb126de731494d33dc9896291a4a8d854516f34961ae53ac1aaa3458a3589224cc1c06d27cc5e6759a6fd09e75821a9b9f8f35d4b4e5459071e4a8a5a92ae279a144b66286b956311)
(b 109
(k 0xd398a44c3039a24d372816576912649f26e62f30613ad2e4c93efd)
(k 0x3640e642c7ca335511434954e9e24f99abb3ac9930c4b9e64299a2228525ce51e48d24448a223c8daa36c93e23e7ba442551f42c452d46d86b1)))
(k 0x11141c10b511cd7275b94fd43411251ae4eb799fa618b1394f3265b24a84c56260bcd072e43ce625cb94fd5ac6cf104f9e238a14af5d9ca4892e4c9364a9d6075a8dca4fa228292a7e9368b5a986d5))
(b 126
(b 107
(b 84
(k 0x79a228fa1ae541c305be6c9d2475cb1b079c76a675ab6938d63cc7327511a2bec43536728f23594628b3141cfd494794e93208129896118d67f1c4c126622e3)
(k 0x2165ac903dd1616358ce1c74546cf33f50d39a74eb))
(b 143
k0
(b 137
(k 0x45b7cab25ccd27c3c9262d8e66c9fa12a9b27cfd45ae43ca164d93241c97a3efd494e5458b6af)
(k 0x1828b6f9b24da0e72956a31920553b9e6951c485579567e9e27589528d1d4353f65c3ca4cc347c274c1388ee3e8c34aa2d72fb))))
(b 135
(b 84
(b 107
(k 0x123394dd0eb7297286a8b2d13a51972988eb2e5cb1b2325cadabd91b4650d475474468afb1fa6aa227b8c6a5d7b869de928a9c35b15ec5b3adcae3)
(b 109
(k 0x38a8a9943d1f25d314749d049a5d2a878c64c8f34351d27c9338bec264ba6195e3393e4e8f3264e2254994bb8ce9)
(k 0x3c48f9464992ac130c9b394c9264fb031a55f625463395c674a3e4c9466c982af)))
(b 93
(k 0x5aa74eb0435cab98fa1e4a9aa5791f2550a4b8a3a4ab93f531254eb5ab8c12abb2fd53869e2649d64346746485364930675a9069726572fb)
(k 0x17e4328c9d0b94f94657982790c14f831a7572759aa67)))
(k 0x64afd1b3549d05aafd726a95e6c9cc3cd6a64a4a57a142d53a8d8f32d53f46d9278c440e55dbccc92bcc37d88bad4af71860c538ead5aaeb))))))),
(b 115
(b 137
(b 99
(k 0x9ec6d312cc4389e3daad1f44c7d0f64b9c2438a11ec973cb4422695258f249cf6bd0d55e92e09eab4e8ea25c7f2842b0dd131f4f715)
(b 111
(b 144
(k 0xca4a92e6f0d59392e339ec3eaa493)
(b 149
(k 0x1fd153d4888ca3e8aaaea2a9093c0de4993e3e9092350d134fd15889be950ae95a428b23688a268ea4695a2a6f857682a39bf1f4d51b1619c9ee9aa971193a4277)
(k 0x1f62691a5b110fb4a8c24582da54a29f24f4246122e82255233edbef5)))
(b 105
(k 0x3c41ed3a7889e0bf511ed254ac8c459433d4f14ec2445896778f6759e2498174a299b6478aac4cc67289ed3b15)
(k 0x95999d64384ba748b63b2c12ad98a9d650a447a8ee4e98e51a2a3f92a1468ab6443aaca145b7c1e61a1d63da54a322c4f91891bad1168875a3e98a76120ce3fa7481244931dc4f22e2acf))))
(b 157
(b 144
(k 0x4ec871ec3fe46aca12868abc24a32563290a72df0b3255da2430d84a369d9125eb544c53916e328da3a90865aaf2326d5b28c4ba76bd93bc4434fd3c89da557a48a36d1)
(b 74
(k 0xf2952442463eb722c4a946499e6a2a12df09bbc50e3da6c3c5da7e946b33d4819367e9ba6884a946f51ee3e59952499e6bd)
(k 0x9b40b4cb32426596e9d494bd0f52598e8b17a3798e4396c49c8b6f82ab44b74e97af3027af4cb3d4f94a922067699e4b31ed3a93)))
(b 177
(b 144
(k 0x42cf651aac50d6628c9b50dd291813e1251aadbeff24681912dd25651a7214e978a88ac9cf6f103dd9d4e7ea4e8a926489a65196ed1)
(b 74
(b 149
(k 0x1390df2a8f284942285368a866e7255475095ecdc4755b5664f2b1197aa2a17b274f55bab8bd4c6731f)
(k 0xbd26c3fe2a86a465e9eab326e7faaa9c9ea136bd8fa6286b741aaa77f87a87a2aa9dd22f51f26cb7285fad1))
(b 151
(k 0x14eab2750d)
(k 0x22a5d234dd26ca30f57f8d17e9b29c8f978a1a6f85eb749b344a32545e8aa849f22f67295899be53d8abc63e6904f59833af49d789b2689ba4888a9e26faac388eadd47c4ba3ed12cd4e93))))
(b 167
(b 149
(b 144
(k 0xa5aa42777b3d9528ea6f1924d21)
(b 74
(k 0x47531bfa433d4cd1f4ac55e3e95895d8e2a90d6c26ced4f66ea8abe2f79b3b51fa0983274cf456af19)
(k 0x13b7f94659a8e8e89e93c8b959a45389e699967c97a93039aac6713359a6e7932cf94e916cf)))
(b 125
(k 0x1d686bf41363dd15d66797a9b9dc3c8aa1fa5525c6767a2a5ba748f847dfa773adfe498aa67a62a7)
(b 161
(k 0x59dfa8f9dc4da2ca32ac4359ea2a62499238f9e69d2ce90a7aada561669d29c9ba2c549583bacc9b5068a79bd45053b4953151d218c92b49515486b60aea360cab1bc91ace959ee8aeb)
(k 0x1dca714e7ea8e4da2a409160f69d3d4eb354ab22d670d))))
(b 127
(b 149
(k 0x23abd37d510df56d028ea8f2b2ad311fa4d9bea894651c953fca35ec7c10eed938de548a73d9462a27b2a57aeb1367fa1a1151e4e233bb43b886399eca0af52acf)
(b 161
(k 0x5ea9cdf2cc9d45429d573f4b53108fc94dd5396e48a8e4692a48d66989466fa2a7704a9eca39fa5a454a722d56cf)
(k 0x255e674baca704dc7dfa4e9ea26efd51cb37597add28c3cd366596e7e87b9dd665194e67879a6c1ede6a732c8b2cd570d)))
(k 0x1feeb2cc93))))))
(b 118
(b 111
(b 149
(b 137
(k 0x2831d1be8fab27ba233913927a228ba3a65a2b3d4ac144a3889123ca3e23e812bcdf28cfd3280a9dd2f27)
(k 0x3ba8d192049312a6ea3efb07951a3a4983493c794e46322c93cad1f6ec6d070819b853c74814d840c1d465592a2ac7ea2a9da0e95a0447eb71d4250ad5))
(b 154
(k 0x20eab2d50946cdf09da1546498a36f9aafb0f33fcfd4454741daa49c21597457d8f932c5b0b6a722e36dd1020a856d58a09b55b2d8810ca6fa8279d1516e3)
(k 0x514da45b746525441daa318ee45c9c09b9a4b6e521493539460c64993dc7153ec839367d847cef1b4e4ff6e89c8ef631b463454cb1414092e499bb27093b3c85c6fd)))
(b 99
(k 0x375073650d37c22de6558af4dda27f9bf093c447e06799b224cb51c42b0dc8532c0e3274e5565b22dba3b9e26fc6c4748142a1a3a95e3b9b24a9e23d9e66e826de68393c3c4d23a96c7b32d56d5)
(b 107
(k 0x1a6428e68a9aa489ea8101b9ec4f1cc913ca749b1466f8e27491a096a32048d275ca10e853f4e108693e4ed3719ba8b)
(k 0xd3024dfa42a74816c9a213c736a8b6cb07732c914e92a7a9b26a9ca22dbe10b22e1a25b274f49d41c737e9cad3719e2af))))
(b 111
(b 127
(b 144
(b 76
(k 0x571149b374ab38cb316fa18ee4a90d2b1c63c92a17c5d42966254a728c81374ca3709b255e6379ba67)
(b 100
(k 0xf2a31f4852043c8fa2c90a5190243078a14ee671bc205368e9e6919f64756612dadd2dc64f)
(k 0xaea04af42471ad66f28c78883c746f719ca11f7e995ba027d2d2af139507156688ca53b8d027d8374b66506f33a552e1c6792dcf126c20c2617a2c0bcf2418de3e96d4663)))
(b 149
(b 79
(k 0x26cff5448f89b9b94e6faa27705bb453f22c1ccf04fa08c26fa56950958fa6a83a7620f7d4fd235452b3ee521ed511e4579ba14a308ad8dee83a4684832cf52b41d5d4863ee3)
(k 0x255211747b10a2e9ea143093d85b9dcdf3d0973bb7433d1f41c6129cc60b621d04e34b96e429531d0df47cb7319512dcdf3b90aa3))
(b 154
(b 79
(k 0x212e33cc10b5d948f39ba06d128c56e3e92a069da22dd11f5450a71bec8faa216f1f38eb67d94707)
(k 0x1ba9e9dc9b2cc954651b2b63d9f64bd640c77b9ec2451aac51936254fd38cff68842c7ca71edba0ee7b7d8519dca71fc851be0f45))
(b 159
(b 79
(k 0x41d56ff031d05fe5bb44fb26c9507b3f8ae279168a9de54a6e7fa1494a7a8f94e8a90a9288f8f76322e4e1bb2b1be42e3)
(k 0x41c1ed4e428d2d14dd2325ca926cab3ec3b95e71a125592e5497449cf6f3139719566f0773d9fe55916dd))
(k 0x11128a5a3eb8cab0dee5344719de4ba728a95e1a29741cdd2ac5595e8f92ee331838e2b0b49cf6a7)))))
(b 133
(b 137
(k 0x11f2bc97384539c2498a74ba2245bf523025ec653c9e3e0797ca5c1e52f2788a2ef1031a5eb29fa4a49bac2050a2044fa091647dd6236974954ef5)
(b 177
(k 0xb671127498c6fd66c6f28c0ef2b2151f4b8ac93c7925cf949bc48b2222cad2aa9e28f83e5e66d2149e9f2789dd2e27a65ded2714e5b3e526f5)
(k 0x47c2228fa4c9778916267134652541c214da8896f1f7a831a5d0347c9375beca7)))
(b 136
(k 0x37d46499fafb0853f5f68192a8d94ed133c12753c1d293dd0944cf53ed5157a468b82b29c6349d2e54946e339423ef97da12958a725d1758d273eca91bc49e2245a3a9aa12a371926f1)
(b 103
(k 0x1fef53c428a771b519204a74f5ea77b44cf107539e67e9d678816cf93098ca89f29e93ca122c28e4668956df20e92bac18cfaa77ab8ca09b23b9e205b51cddbe838505f333719d679bece5)
(k 0x8fb8d1b20449cf571889cacb53edd6859dea929cf1)))))
(b 120
(b 127
(k 0x2ad4644a2cd14f4331ea5a9d66f254a70eb22d4614675a2c4f3f4f55aa7a4b95e10ab55392a8712e55945085348ced150c5111f38a8d095991217c146d92b8259041d29c332f8fe8525d6e9d)
(k 0xd14f5ea67c25071a2839fa59becf13942dd465592e53b74e3))
(b 108
(b 127
(k 0x15709224b30ab45a8d0707fa060e249367983ad368750a2a7a841d4e2198c574546f5593a21c1dc962ba2a8117c0665f538d2438ee2ba750ad1)
(k 0xb54e9a4a741c85051c253acf0414393a818d2489be5a9f640b74d925cf3))
(k 0x10d4b428dc64694e1032d7e82ce5a9d0a384a2ca786b8515071a05d6559461cc43aac8d4e93611ae528cab3b516d5))))))⟩⟩⟩,
⟨⟨⟨(b 202
(b 177
(b 102
(b 127
(k 0x192e52acbf0ab609727d9765398a315d33d0956294e5c9c664cb41ca6b649964e9fa7c9e25f972dd17275a628f9d25d94ef322e5c94e6593a548ee52e0a0ab5bded9f13b60be59332ea70d)
(k 0xc12fcb93947c97ef33a50d32c3ae02729765c81add2e5435353cca7365927c8f33f5032d51f6084bbacc529d96dd))
(b 120
(k 0xa73550330cb53345ab8c6e96af33c445dca6e9c678871a5dfa14e9947de6b9)
(b 108
(k 0x182a1334a726cf10d5729f678c7c4d9861d29b4959aeb1f26ca2e92a068f986b9)
(b 96
(k 0x14e649e6b50f37a992829ae81a3ec13a44e8ee4d5ae26cc1649c6c3)
(k 0x6b95264986608b54ea445f956339ae7c9725ab143e5725a97e1d6e9364e53cd769b2640e6d55d9720f37caf61b8fc6e9c65c9e65d96d1f5f932549d6a7)))))
(b 183
(b 157
(k 0x9b2a49d3249937c1d64bb0dae799aa6fa843057264ab42b51f3acb96a99ab7)
(b 137
(k 0x6abf4b514ebf32cc3334e5079b2e6205365bccfd53a0269ae5230b6569429e8cd65a1661c34eb)
(k 0x1ee79b342e54e7e833602cf2b4a7749826fc349b98674a5a869fa56b5c2e59a0e6b9434335728fadcdf1525099656badaa609aee5)))
(b 189
(b 179
(k 0x1473ecd31967d9a6c1254b92067d95e5c97ed738c172cb71bcc15acb285ba4e93751daa549dee5)
(b 175
(k 0x38d030adb9b3e43d855c503c99d6b1cf4b50f138ee6b1c2c38d42628a15697e5ba020d77353c832d597530dd629967b9866796a7899a26cad719e72f)
(b 181
(k 0xe537cd71e2729be7199e7be2d2f3f457daa6e9ae35572669d6830d57d9ee5c9ba66a1a9b)
(k 0x514ef2769a9e7531ca7e9f6949df0f4bd0b03e5c6b97ba5a6f99e6490d3e52d38cbf799d67889b35cf962d6b4bcf33ac759425bd4df71d))))
(b 201
(k 0x75ca5e674c74fd40c1fb7b97ac66fa0a759c674c8c27ae54cd01749ee719ea7ea1a82c5c32dba729ae5c8c171a3a0c972ab4a132c910b97296e9b6a99e5f878b54e12e4dd4750d2fd8b1f)
(b 195
(b 185
(k 0x10dc5ad51f5c5774155b61cf911f4dae2879f67ca07630ad8699e79b0e759f67cd4c26e46729e27da0614f5337e1b7b)
(k 0x7bb5df71d5350f5d5170f1679f66295a6f9d28f9d67ea0640daf231455edaa96a2e9a8a8d4d458e9e6142d5314d73963f0d))
(b 207
(k 0x13717362a169695a99c34e53c5031c6aa8c53c4e39b91d86a03170d77d9e272a161cb0b86c7c4368a32d0d2e43855ac5534f10a186b5cfb7e9ca1fa8eb8cfb0df629e667c35f329)
(k 0x19ef75ed0d067b628197a8ac287b32cb9948ad32cb9718e12e4cb6ba1b1f54c3c4e58bac6ae9ae0bb80a1ae51c611dc19c2e53766f69314719ca6aa1a5c9e75d8fc2cf9)))))))
(b 188
(b 157
(b 108
(k 0x5693a648eed539ce530ccd041ce23b6c95e2489b494f766956b9)
(k 0x4fb5ca9394f33549525cc924cb52acaf098b0586629aa5596a728c12bcd76499aa12740e6fd58d0135c1bdaa2195f310dd7ec4582182fd3dd1f3c51135d8a202832bc72a333151ca949592ad))
(b 162
(b 103
(k 0x2dd7b51cc54946e9e2cb1423bab440e468fb5ca6a468fa5a92a2307)
(b 70
(k 0x9b5ca0eb730cc947ce327cb534c9332c5c84e789ca648eead)
(b 59
(k 0x2850255b54c12a42a4b778992cd1365395a64956dd1525b98a5599e71b0c26cad7ba5a499520fd6e6e996b9)
(k 0xcb61bc4e939432dfa78b75070ad32dee7ea4ab90cd3995a658539927eb75437316e739762d6ad2adba779521e2a9374e335d860ab6e98696aec67aa57243))))
(b 187
(b 129
(k 0x314ad1ca7bb847ea0e929ca5395aaf)
(k 0x37456a22f15d523056ae5fae34942e6765a94e718b929d5a92b94889fa5b90b444fd38d96252fd3c51156b140c5a8b566e394ad3145baa2538b92aec6d5948c5718d527457906a73259b07))
(b 142
(k 0x12962bf4f3334494cb7eb8c91b5c2de56ae9aec9af6b1a4b5b18a18af7304f156af68899a5b9313f51137596929253f5af51)
(b 137
(k 0x2bd831f274c3494b92a4334dd60987110cb5c95267956709ae5798662926374af2d4cb334c3354f35083163ee1354f349ccb1e6b933d5b51)
(b 207
(k 0x56cc529334f329ce940c2b52a6694e8fb942b62e94a3e9ebc418ad99ba5279956152b93e4a13ccab6094e1172cadca73159b07)
(k 0x3c50b4ec47d6f470ad72a1647e8e9da06799fb294946294e579364e89e0c921b1542548cd06f8bcf4434756f07)))))))
(b 181
(b 177
(k 0x37ce330cd53c42b4eb55ba4cb0e96b95a659e23f5724d074b15765f98c2b5d269997032845693a54982364d55c9e2e51b238a0e559be6299aa7a1e7296a186eb2b507435d2b7)
(b 162
(k 0x5c4c52e5fa83ca4e5434255377b9ca75ac25a8fb41e3e2f6b7495fa78c64669828682b6634f789c66b9d61e2b7434ad35d0738ceb4a8b935d6b53)
(b 187
(k 0x1c3973ecd538c62ab46b9fa62a1a889c7053bc172e57b9fa86c64629fa83a2240e624c4fd41ce35d4d7abd1438e0e66883b8d9e2535d3a4fd62874c34b9728e53a45f997032b5af63)
(b 157
(b 242
(k 0xa3b7cd938cb9314cd494c135c246626fc0c5cb94354f75ca3e729be7589bc7cd97ea4ab7)
(k 0x5698ad540c206b96ac1d4735d2506cb056e629aefd4442edaa6f9d6719ae6697216ef72b48398a7eb552537c5698abf35ebe2a6cd494992fcd78e8cd35cc57391f3f4c537d2535d878d))
(k 0x262ad3c51126c789d27eb3c49606b1a62d71fa65942c5083ae4956ca1a78996b7)))))
(b 177
(b 109
(k 0x1aaf1364cd35cc93742f70d475aaa6a3e92a5ae52530325253a1a8f9224c84c93ca7659a6f3)
(b 151
(k 0xc96eab4cd30ccb3943255a65865b34bf3754ec1)
(b 133
(k 0x3a4f932d451925fc1ca6c7c5dbac609d2539ca2a697649d66ca06ad)
(k 0xc586b7cc939ce93646fbec1d51d78a5a8181bdd771729f63c5072ac9b3154586b543edd6869ae2e31f2dce97899281b0c41daa72855badd25396a70a1acd))))
(b 157
(b 179
(k 0x172d525425daac13ccdd09761b5d29)
(k 0x2165b95aaeab6a9ac696a62f74cd251296a9be6e9ca6c9ae12956ae4d760987610a9c36534f09d869ae4995a5c9cab518a609ca81a3a0b7a5aa6d55d4e593a626ba5b0f))
(b 187
(k 0xdd2babda4a85d550715d78a2e79a0e7ba4a85b343de0e78b5c546eeb8b06d9a9eafaaea2ab6bd86ac1cc53a617292f614f6abc4f735d07ae90785a4b0d)
(b 162
(k 0x147a19cb1f2aa5cc1d031174aa8e22f478fb752520e8ca4acd306afa065ca8666a4b2910b6f95aa3996b5a0eb19ca92aa70d)
(b 142
(b 169
(k 0x2dccd324cf053bccb76a96a67de42dde27b996c535c2e4cd315962e4f1374c583956bd9af51)
(k 0x4bc7cdd0a8b65725096f073252540c750a8ae60e98b3423f5183b5c58e4e1e70f3a6a6a28e9496b729))
(b 212
(k 0x3768f1749d25334e518a669e67290b6eca441ea6858b754d7b42d4f94a2e2e4e5314dd5c63e12972ade4b0d)
(k 0x15ab92544760e98b35750dd839e72947c47df25098a2a683304a142cc583862aecb7284a765866e4f775ed051277295683d8d450ab94a6a609e24ad4d5b0d)))))))))),
(b 127
(b 108
(b 74
(k 0x3367aa290d2f078d1d9a61a2412726d0ac5175ea45a8c10cc5428ba66a8ad1033e667ea3ec527545428baab89e6cc544098a67a3e539fa0f3c5c9d6354c78a3e4d9f7197aa8abd)
(k 0xf57e9bc08962bc59e0facf5e94668a8a7998c3891e6890a19b1513cde9d145679e642a5e19e4f5e9468b))
(b 84
(b 111
(k 0x7eb753733c9b47c195e64aa0ae50f542a4e79bec3f68a53a168ea5e8fc1c2149e9b99a4a99e10aa928ceef1)
(b 118
(k 0x2cccd1ed073cc32838acc834bc650c82a0184c632b31ba144294e4d9865b19c8389f47d1d43566619dc2154e5a9869881796a857a99a57888a145d334c32be1b45)
(k 0x42c54a33b4e508690c513ed071dd9a76acd2f1ec1edca8399610728c559a2dad43762a84912519e2c3)))
(b 120
(k 0xa9b1c8129cbd49c22a9f47d5f5999e41d5f13d4529d7a7998c4d84a9857a514af434f147d052d50a629bc638c63ed314a44fc7d077aa369399c2f55e11fb18ce3189ebd4a98e1d48520d4e5b)
(b 60
(b 111
(b 89
(k 0xcf3f53746c3d68a378faff0f537bec25f1d3799ef1)
(k 0x11ea325c831f4cd1638ca828f88fd8e4e6891147d0721515a284a5f69b3fd0708fbd68a93a5ec57e851a3a8fb144f1466695e85789dc4a60ea8a129f862cdc8f1d4857fa366683bb1de2a7))
(k 0x9b1572bca331cee7ab15151644f18ccd2d4639a24d91e67a0e5a90a669e2a7))
(b 66
(k 0xc7154156354c5ec9d3d4844557a538b34e821af5637aa4f45041d1fa0a7aa2b1d66678455da3dd8c63629630ad1518d1f2a4f122b0b3357a77)
(b 48
(k 0x12f57c3f57a59a0a7b16441de259936485053d48f8def15e98c8311526ccf3d9220c7429eccd5989e14588a82f54652f41446c8347deb6342d7a77)
(k 0x16663314a91bcc333c8f15e5992253936619dc33e421eb3747ceebd)))))))
(b 117
(b 154
(b 66
(k 0x4c53b3cd2d4a41971ba9a3e96d05150b6619265499a30c9365c9c1bacb6399a0f7158f7633b8c3214f9499a33d23e8c8f38694e4b8f74359a7791a4b52747d3d4558745)
(b 60
(k 0xa9ca51b47c89ae682a528fccd0f1e6a7a660a39bc6d2d5e8f7192228c8c39698e06358b74444eea3435371ee3e374cd94d14444f366a5a23ebd619260f766a0e5e9dc38996469117b9bd463d9a327)
(b 54
(k 0x224a91524699e63079b34a95b98e7717a7c98693)
(k 0xa290cb711c66856799861226d5b95232cbd25cd7254b118cf910ab8a265492e66c9c2348558d14866f31c7b0855898e5e8f7669276188caf485234f90e99bb356e4b9dc93))))
(b 118
(b 74
(k 0x455e279a333347d053f43c62a7ea12a29f6829e6f70b35895e5eb941e29f7b98630de67e9bf0d07b24cce7c89e3e6664ba3e85857a248ea5cb6a7)
(b 104
(k 0x6914e488fa3896c1524c854842b10c16e5ea98f324e42658f732ce54851512179c368a67)
(k 0x1262dbc424de215e2d926f18f9b27998c2249f24545318cb29c714852641c547b0e96e9be7b9e242893255e705)))
(b 100
(k 0x6f12e7733c8f24c7b893bdd0d589f6849074ddae82825e6d67a1b0949c2de13190838ad0a3696e5ebdd0b78b349b92f43467395335896ef3)
(b 115
(b 91
(k 0xce7b20a6b96c35cce2da4c538b677)
(k 0x912243389e930f6773b424dde8694e3b8f7859be76d0c162513ccde8299e1ec4f4987b24c2d3bccc798ce37859cb7371bcb73b91e0dc4f1dd151c48f21a278ee8a99d2675))
(b 121
(b 64
(k 0xd9444af3eced2f41d57a57a8612d78955153e53e286b167bdc25a90ddd1b44ced4bd62f3044d63454868613179a52b1a9a6e9792e465534bd211f24bb3de309)
(k 0x7892a8a84350afb4fcef32d626f083bdd096b8e9424f73cd62829e27509f7ba123b99e97))
(b 133
(k 0x1270f77dac50529c10aa3589263692a5391e3bccc1625b1b5268a8ee8f9963d9465b9d42449f3f4a323c895894e5e8d913f53af4df3cd262f4911f49f224fb1b55e6302dd151f6b94e97)
(k 0x2c45888faf4fd29c0b6bd32d626325d0d79a2a789aeaf)))))))
(b 107
(b 157
(k 0xce40bd41264fa2a0e7ab5cb704bb2cb726cde1e68535c9126cb30cd4f9e649b94ceb1049accce6199a6b96e9d1ae66a1a469ca65886acc9d37cf53f58e8b)
(b 177
(k 0x334dd40c8d30c2f5ba72996618b329c8b66a4c6b874b34dd8a842b1e1a939fb450d76198e72a1a659df1f19a63a8674a4e7ea1a7ac1c659ca539ea3d926136c74e83a91a6cb34a339516f3)
(b 167
(b 121
(k 0x1e70d454a73fcd70b386a0a215af3f34422ebea2a529794e09f458aa0a79b9431d16379b2659ae418b60e527a2ca732de731)
(k 0x61accf3434cf162869ea5393ad11de196b10d279a2d8e829c2e50936195ed7))
(b 84
(k 0x1ae7d41c434a3639e6e510727d8e6196edd0af11d6240cb1384ed20ea2b1c9ecd)
(b 129
(k 0x76b34cb30d265493a4f93c15285279bc1ee83ac59a6199c7b0857792e6e94e5b)
(k 0x42b44cd3943956632ccf2f507378f60857b996cd244cf18e4b926e533ac4126dd639a224c836691aa70cd499a61264894ec733cce3356e9d))))))
(b 157
(b 111
(b 154
(k 0x27b254cd1f23e47dee49a0e92c9c11166c9dee99a3f450c34945ba8a367eabe5ba3f19)
(k 0x1451866c9bafd32ce54dca350d1f12154526619ee69a0e3349f16c471c4f72a4dd126c33ea3e1166316cdf34d46d704f7ba6649996464f722c8524ccb1a66e1968cb0e3ef1))
(b 115
(k 0x13ef134cdf32c49acc24d1665b5c1bd6e6b9960f63bb5cf337d16a3116468e2266d749cfd3d4cd57d3e7986baa48b32c6f31cf53463e91)
(k 0x10a4ba8ab16e9267a96ecb384a937cb3045ac546688a2b7cdd3dce559b1c0897bac5ae6992283a224d8930825794645a069f245665b86593672ac5e6cd)))
(b 167
(b 97
(b 108
(k 0x1cacd4550d3c51f0cd3b8c679a740ef191767a99a82f5)
(b 111
(k 0x22dee8ac4d0533cf332cff47ce50c357d3e8fa6ef1)
(k 0x42b5c6d0acd30e567a2c72b1c4d9ca5159ea09ae027cc6e598b34d135d5e78b2c4598e222e920a6b9e2af10ad907721916cf66accdf0cb7a9ae599a67881b59ecd37cd73c516c3)))
(b 121
(k 0x5bba4a717179c142333179bd4729965993e61b5c5e94e659574bcbd5051d484464c6ed25d9ef1)
(k 0x1e663996af37ccf26cd7234f12dc23e8d32d19789be8993e7ba366c8388ee4fa2c5b11a38a4ccb6b9e6c3)))
(k 0x34cb740cf3394d732c14579ac596d937c1c4ee6f9ae869961fef579b0c1eaef749ba839ca1869578a226c9e6bd))))))⟩,
⟨(b 149
(b 180
(b 64
(k 0x2bcb9344cf12ea3afcdd35c6299ecd2a2a18919fb5352d0324e6a8f8adb54a5bf4cd40cdd47e6e09eb92fccd3745f9726e99b9b24e76bd)
(b 112
(k 0x6bc241bca28f9324997241af4a7)
(b 88
(k 0x14348daec32bcb91422fa0641937375033349dae49ebd28cad)
(k 0x6196e87374ad33cbd3344245b3b884b0ca12dc50af4a32b4de41877284a733ccd35c83136b72b50f5304259ad751d866a95a30d7a4b))))
(b 176
(b 64
(k 0xaf4fb15072ccd147d233ece737433d364f96e6ba0ebf14791a7e41c9b9b97b96ae45ee829fa16a18cdd066e5f821d066abd)
(b 74
(k 0xf66795256b54e7374b32dc33eae8394e74a5acd1471e49b1ec4335e124dd474fcd755d2d7684da84d728c732dc4391b0c2527b2dce712e829f926a99521726f26497354932a66e5ee6abd)
(k 0x62b54cf05b4d95abf32c4dd47268f23fc796792665b0c1374191a6e9691f4b5a250612b907b6a9ce499865499a1ecd52a4933466e1ee6a5faf45eaa62a6dd31526679524382f5ab631cd091b57e4f)))
(b 206
k0
(b 112
k0
(b 186
(k 0x10d1ef230b78699a61c2563)
(b 178
(k 0x9b97261d05434fd314eccd2a49fa4684a6ac997a276b913d420852fced414c5074d56f53)
(k 0x56c4b01dd2f1f6195e5c99a0a13b96f23a99bc5caa60aad5051e2e3ec333d533b9ec0955eb54978f95e7d99a89a62a9885af4b732e466ea6a9698c93)))))))
(b 129
(b 54
(b 111
(k 0x4d52b3753f30c932fd373bd6306798c6f22d9a5c95358d2658d7f1905cd04c649d144585cd1c9131a6a9b9860fb9adfd1953d6347d2951537498b0a4d3718d7f21)
(b 146
(k 0x3956a9318d9a6ec64c3094bdd2d669c28f98745)
(b 125
(k 0x1cdc23190eb911f6785abed0a74956bf17270a06c3)
(b 167
(k 0x173212d52b46503123a0a6a98a8e64d5350632218e6b1894ae5314d4b390a6e5a557505374c50356c7ba065ad1e8acd0ffa9a8e96a7e9b889cb5314dd47a2a82c3)
(k 0x895050b4a54f2fd634ac66866ad4bf9ac851f0b96c9be6797f19)))))
(b 84
(b 111
(b 52
(k 0xa999b1d4acc33bc62e4a9aa5a61a7e9bc644d5f691c843dca2578ea77a0640881a8d9a49881a8d8745)
(k 0xa90411792610552a29025f29c7517271a564991c174e93e922a98323f95e11996a8a2f174475198c4666a9fa6e24e42959de57))
(k 0x2478d224239cf0932c17c8928ced6c881c8d095785721d6a53b344d5f68f9fe8184b334b92a50306ca8c96238864f972e123a8caa6ada56a09ee12c3))
(b 64
(b 111
(k 0xb9bdc640e1abc648fd14bf158e1859fd1d4ad2104bb84cd2e68a38541334b985a56bd8e7334819097e43)
(k 0x425033dc9f59b3454a466e9a2c53b428d236999a7699e6894e24684b147d344ed2d825da345485234fd0b26d5b504e6b91095c9223994e958fe8392d48ccd28c516428cc259ebf))
(b 111
(k 0x9721015d5e32a95147b02ad14f62591243)
(b 115
(k 0xa324c23074d13b4331ec430337384b9e4913790948c973b49619b210cca70750e29cf65b14758cd125e42212873468a76a8273)
(k 0x2a411f9bba546c53b4e1344cf049acc7b699da688ba56851bbd233b50928a909463d9de892d95210990a823324ce6b9))))))
(b 159
(b 176
(b 133
(k 0x2acad47cc34fcbf2847b05cba65a8fa96a0af451d1f988c52f4b751c8b2fe8323)
(k 0xbdc28de91ca52d30c385b24091a4b9525797e629be0b991d053121d2d6abfce924647c47d7aa5ca5256a9be61bec5e839afcb7709476195a5148118daa24b3152d4124a96a97294fd72d1))
(b 180
(b 111
(k 0x26ae348cdd12b515ba61a6a919aaff1ba71831b74b948d63514937f9ef371725f9f611637b845166ea598dab29)
(k 0x31b15292b462aaa9ac8c0eec37f966919167189dc354d4952d2cd431dea1ca5235cc2428ad5a98967797e10ab9284514871dadc832fdc20cf5fb845d34cc6d1))
(b 200
(b 179
(k 0x18cbd39c0c6c52ccbd6aa9aae8da46936ff3a44dd72e32dc505aa5e9c6fb40c448319c3372dd2d5ea06dd10ecfa0655d9f5c8b940c9e17b293ecdd2e4ef3b85057ad5374e140cc6d1)
(k 0x32ebad53a4cf58cd1))
(k 0x1231dc6316c8b2dd31424b945c5eac694a1a4d55b52d1758cf748c1735b86a465fae6629c709a9cad4f))))
(b 169
(b 200
(b 167
(k 0x5fe7c7631a6c5fab4b719e3b8df4751f4c5360ff4dca52d4c44fb49314852da3ae426d86669aa539668b)
(k 0x13685abb1f0c6a9e3f294fd0751c51dbe7291667a0f2d4c535061a9c1171fc6ae5be04da25ca83ea426dca65a8e83c7c8b6aa6b3b))
(b 180
(k 0x186d118667cece90b99da969699e91a865191674ca433d4625d3751da245c7c1c23b18d369295a1cb4349472cec2d5ca6a90b475c86354772b34e337d1709)
(k 0x147494a741c8b08b50e4a1bf099da0e98997535ac4edbe37d35354e9072ceeb69aae70958ea6b5cad4f)))
(b 179
(b 109
(b 200
(b 195
(k 0x396866ee35a33a46ea24396aa51818d6ebd3648b94aeaa3b5431a127b9fe1a5cb37)
(b 111
(k 0x175729fe629d289cb41963aa098a74a0618c8b1edaa59ca4219424b82a4c9d25f96e498b4d05474842b318e545872a64e93149f37)
(k 0x33c633a4ad1e4df0e98399e6fb444a58a7d9ca7fa0e81bb48b0df6898a7486298dcb09)))
(b 180
(k 0xff9baf5033a5433ec495fed14c41cb4352ee68c9feadc24374ffcb8e1426b61fe77357173b)
(b 176
(k 0xbd0ed3f4dc4dd7a4f4c48b14796a62213314b69692d5ce90f65096e39884b36433442b1ccc6c581ab793de6c2b2dc7339c932a4ee15231b14e11ccbf24c9e3851741)
(k 0x346aa9da175b58d730797f9ca4d91674d054f))))
(k 0x5eb84e731472afcb303db85c6c31da619a26598a4ba0628a2ea6f6540d7add03a5f8b62f8ff394bf2ccc52587fafce341ccb344b72ccc617b190e62d917454acf6d5))
(b 167
(k 0x719b2a0c4c147abb55ca1dd5a45937194952b0cd4da4a16ae5a395b21)
(k 0x36507056c95436c88cc954b224a3555aaff3951740c3551d9d8f641d2122d252b64685bdd131fea2816daaf73952d5448b8ca06ed))))))),
(b 188
(b 109
(b 183
(k 0x1c6fb334dd41ccf20e7197424d9a73986730cf3e8c67d8a2718e33d818ea68168acc1c6fb4a50281a0e8904a502d17e842986817d9298399ed5)
(b 179
(k 0x2f48728cad354548c6c1a8ec51866a946186f14ed7a2eb5b574b2d4537cd8c328cd10a341926bd25eb2551076a9ce61a9a57aa33108b41cca9d88b13c2d4ec5525cad28d7a810e6498f63189ecf)
(b 173
(k 0x17a9da0e6ba62a3c0c30ea26ba0e9daba9895ef727681a5adf)
(k 0x634b50328d435341f7517b9be7e9a29f9e29d86ebde0f194ac4b5be1ab31394cf2b495af4df7b867c1d47818f74dd3f33cd935c67b072915aa3b45fb23))))
(b 149
(b 115
(b 179
(k 0xdb4725ccf122d7204b338c15542a88f2459eca30d751cee9b99ea89260fea91ec9371946bd)
(k 0xbda89be96947133f4e34ac989be2872b7ea9651a5a81c8c2a2cd4990e3d93ea38de689465f5711475eaa251d64be9026f947230bdacd0dc711))
(k 0x57d663e67b1428dc66795e9ba06bd35c5596e0b0a5dc71137d3b0a3b8d2e51c7d035eb744d99e659294b4a362895c8cb2a6e94a8e51c7d075eb54204af2f5ee81a26102af33c4999e31af622cd))
(b 159
(k 0xc5091b3d376b892bedc6e73447d97a9198a0bd91a05a296b542471f6ba6e68a8e5599ec312538c98a8f1fac903a685eb8d2ba985ec7ccb3159b9b87bb2cd9314b7256d12ae46dd)
(k 0x44586e341ce510271a2259929aca6e314d598b7412ec38f9ca67a0e08767b3489a3e67a6251b0dee6f8af39ca337494b4ab8b34d11318fa26a3b0e06d7))))
(b 125
(b 109
(b 64
(k 0x3f496966df2dcf12253b25d0740ce91fa86a3e74a0ea71c292b3ca28aa6aab6254974ece921844d14d55b86ad7e16bd)
(b 54
(k 0x86b7cfd0fd599de3c9ae6795d031534a503509ae679bce916c21ad33ca0e92886206555099e8709920c566b99ebf)
(b 74
(k 0x1d3372ce277f0d58f9d28590cfd17a6f9c2749fa086a9ce6ef43d8c16d4e0aaa7355422190b0ac995e99e7b)
(k 0xfdcda3217519b18cf3996ebf42d533bca120c33dce57145398f25e834a14895b9066f0155d26f9cc5b10c8fb5557a28b7286a68ca4a870a29cdfa74a166a92534d421d27d3557a7b))))
(b 149
(k 0x15e6eaf4b728c3198a65885a057a57b5441d6e5eb3423e9f8ca067ea1a88a3695b0c25d9e56a368885e99c9b35cb72b4cf8ca0ebf)
(b 159
(k 0x48c3b8c65b96ae14342b54e6597add11f7d9de23efb40d113768a1f71946ea686afc21a797096e2570d46ea681b0c9495a1655ed1531565478fa1a91a5671aa6d5)
(k 0xd5a2c7c6197e67ba53b37c186ef25830dd281d150e2f4c6354c3374f6354c3374e51aae937e1aa71ce708972b4854950733d7e16ce36181ce3ec332c58d0a5690e67afe06d7))))
(b 111
(b 149
(b 176
(k 0xc374d44f73f4cf0c37e99e9aa77230f791a16a3aa28d8c350d5928ef733efe5c543354e9b1cdc12ec34dcdd5949bb54b90894e8d97e1eca92e4dd2fec71f)
(b 168
(k 0x37b0c58ebe5c99b2944461c6c10a81b894615921d8c4b03bd8eb22a9ed3b6195f1f)
(k 0x2c65fa6b130855066e9d95a08b54d5dc61ee560c6e730c6f24c7b6789d8544f5f854a148328c5739ca1051c45c69babe6f1eec723186cd92e519ce7d818dba932e47b28d5610add1bc9330d7f1b)))
(b 109
(b 216
(k 0x6191e8a4315c10cf6739c22b8855499cad0692a4866f20c3790b3f4dd40cf6899d2599cea9952499dc779523b8a98acde4189b815264f)
(b 230
(k 0x89a857b2dc4322d6b3a4ef1ef0b1073edb28985fc95377b90744dd319)
(b 48
(k 0x5ec2a7162bef7cd87dc96d647d4b614ab556f6899d3192fd7356c7ba26819d21131f46e7745)
(k 0x42c5718c13cc6859528b24c54c6f509327797e5484da1601318814ece72a5179b28a859a691aa69d91f264e938d42364d5374af2ace938d167b))))
(b 129
(b 84
(k 0xa32bc89174ef374750475195eab0ef839c69595a8103850389dfc9618651384f745)
(b 216
(k 0x4b54c13c3b4288626f0341cce56906bf15c408ee2064f12ce730cfe2b896bbce730cce41886a92cc218ee7397e519ba7b06299c4b11c2a1d2ef3850354c9e93)
(k 0x7b03bdfd523dd4c835cd5b5141bc9e4180acee8c8762bdfc6f20d5215113ea77f499531dcf77b0de3da325490c1c6973b8e32a5865799b0b)))
(k 0x3942cb458da6edd2546e9866ab8c1f7294dd236a956598fb54dc67499e1634992e5fba426f71a297f1f204ab38dbafd))))
(b 97
(b 109
(k 0xe77f58c1edb2749be1999e5b07319867b14f6430c55ba0e6786cb14cf3c8f745cd53a536630d96f9864fa2e749aa8b)
(b 129
(k 0x66c0cb537d2d3dc81c5c6f9b31923e6f8839866c99f35a9a2f2342c24eaa25902219522b9b267986598ef2fcc3384e641874b14b30e62d886acb0c8133cef63)
(k 0x71b3ce90e966a2c7b97e6e888b2d073a59a6f8ad314cd22ccb205aa0aad3054cb22d86f1)))
(b 181
(b 208
(b 76
(k 0xdd6296a2d986671fc9b186a10376196a8b)
(b 83
(k 0x62bdc0deb7214677bac68195a459fab94d41fb679a9ca8196ad738d0d0f7669be2fccb2e5aa959c61c6cb22cdf35d860b75735ccb434b72b59ef1)
(k 0x1030cf92a76b49bef741c33d13819ca6f986d74344fa6e679eefd44439d9e6e9666f85b2848b40cb71262db3d86f1)))
(k 0xd77ea072947ccb38d071ecd5125369aa33cb31ecd5214a122cad37cb77b88bcc48133dca09ad937ce56b8c530c59dee9fa3eb92fcb733dfa23ec3354bf18ce52dcb93347b07ba0b3de319))
(b 76
(k 0x3763e5fa9c1e2816ab3caf364b534c33de2c323e88a1a8388fc2cbf78b1416cbf11d8a508e667867b0de24589b19c7342ca707661902a123e72a2daab9)
(b 109
(k 0x33cb742d832b41ce3e8da4a6995a86837a6c875b831b54fb30d0d858a945e6c4c5078ca1a8ddfc78aaaa3a528690c8fa1a42e523563763)
(k 0xaab74a70df8f95672c34cd1ba20f1b4a52b47daa23f7546d864659af1))))))))⟩⟩,
⟨⟨(b 111
(b 88
(b 180
(k 0x7705397d868b11ccd20c0a79fc251747c9b99906af8a89c53f2153b315ee4c9ca5b09b208ee1eecd4dd038aa8618674cfd033964e8299cad)
(b 120
(k 0x1851f26cfd06f4d8c295174790cea72bc850e2539127e9f67ba4e0af9e9c4992253f09b3795e4c8cf278f906c5)
(b 84
(k 0x309c41e45a3ba9c9540480936939bc105d285)
(b 60
(k 0x236711eb1f2553f0a8ccef6e91ee31abe8ba5629673530c5729ea8a8af524854fd4f2f099c262a8da7ea395b05)
(k 0x11f4f51b4ad534152f404ad0ee9391a5688e579323790a59d012640eec34c9ee6990a7aa0215414cf63)))))
(b 92
(b 115
(k 0x27a427723c5b23e2db1cf522c9388da3e4f4cc95a891f49d8a3de428095cb1a722d8ee13e429991622d0b5042073f4dd4127d8d1b939bc12b634e4868a91f4f52b1418f9f68dab674c9c9e7b)
(b 142
(k 0x91bdd03424950cf484977ea1281cfcff097a4a2a9dc7c48d1fa291f9391653861cae8f93d0342ca725e7ee9)
(b 70
(k 0x212504e35763e81bed073a48b23e7ca4e9ea36f5)
(k 0x81c551b1ea47d0b45d234ac7ba3e7ac9d21a691f40e7a8d974279f68f83098d272153d454a722c2db069e94e4f6391747d3b49dea8113b89a1290a3691a86106c72fc691ee3e8b8484b645ba606a3))))
(b 84
(k 0x24e850a7408865190ac75252128a51936569bc296ba428de519ec0b58e219664b9564aa92428de518a9a5e93addce63)
(b 98
(b 64
(k 0x18a6716cb740d3309eb14ce5b8f251bdcd325f0115e47906a7)
(k 0x33afa4e729bc72a0242afca71ce54d214cd0558d2f394de5b0c1ce53363827974a315deeafa0219af7394ad3794e830f7629a69f90a72a027b))
(k 0x539364f25c5d1bca317e3795e4d9ea2794e0a37d9bcee73adc1bd06ad32c15c4b9bd0510c775b84f10c671bd7e618c33d840acca329cc68f)))))
(b 123
(b 167
(k 0x2a63e91b0c97214187339da46958a8cfd338acdce5115a6a5691a42a9bfc619321272140cf5998c67392347d9672d1ca3a668aa5a89aa6918a91ec8b54ce732c859588aa4c8510b534f6430d)
(b 146
(k 0x48d1549c2a3274ca5a4394e8ab0cad22d21)
(b 174
(b 207
(k 0x931ee9f8a294a46a3a66448c386a3cf93fc28a5a8693748d3b44d2d25296c34f773a144c9ee65a1a7b)
(k 0x62b0d1f4852911f7a8f68192264cfd0d13f25d6e53a1a9d9ee8f9560c19bbf53b4298ae70b74ba8e9998a53947908cb4fcf5428e9869cb2d))
(b 181
(k 0x1ef215154122481a42699224296ea089b749eb491fb010a3c0ec274a8290cfc6593290a02869ca42cb411a73a39325b90a59859a25961030d214ab264b34595b51)
(k 0x8f9d30d3f44351f73861a1b1349cf664cec2a4f539cc55949b8fa072f)))))
(b 99
(b 167
(b 177
(k 0x1614dd1709b398ba7f95638b0d21)
(b 195
(k 0x9961cdd550cb4567a90bfc2bac395a3ea5a2690c34851218a916cd)
(k 0x4b4ff4fd0d10d4bd751f4dd2110d61a6e719fe297156695642d4430e6e7faca96a42fd097cb5455751f8aa8222f3d436564b642e5)))
(b 143
(k 0xaa93214634344350a892fcf9121214b6569f2a325ce51297ca768f84998b153f4854ee7e86a0e47c2b62a8f8d2854cea2c7)
(b 159
(k 0x23e9db745790a5f9129d84798c97224bf73a06618418e6972ac852252654c544fd82ed03ba2d2e579564c90a4fd394552f4b4ad4ed172652747dbac7)
(b 175
(k 0xcd0c14dd026697e31ca381a1ae541cdd46c1c5268a915769f25582ace6932644ba2d8ec3)
(k 0x2cce351096ced13b0a3e09a44b345d1444b5ba66a9683a769b9c4e5a8bdd1b27e48a1690a0e22b3b44d1f13b8aa3e9094671a895f03)))))
(b 143
(b 141
(k 0x22ca9314b32fc5990a4592e102853149356b1c9b)
(k 0x3f4ad4050743491027cfe2a27f518fa5289a4228d4780a0e12f091ed1f30cc71094490a8f9475141e1ab308f8a95a276639ec84a24a34fc2128928d1ec34c8cd30e02c5))
(b 119
(b 188
(k 0x202b332c9b2b4c508f65a02fd22ee5)
(b 197
(k 0x4345b8be4d8e5548f71540c5b92e4dbb4c72b4214974d932629ca56c243dd8aa3)
(b 80
(k 0x22afd4cce543513132839a699a02909fa629cb2d085839667e98e629caf713d95a2e969532fe422972b4dee709)
(k 0x22cb72b43dd6e6595a728c52dce532cad11e5496e56bde9e5f26490a0686a0e224c34ee36215074ece516e4595256d3d05969c509))))
(b 115
(b 117
(b 167
(k 0x25d013dc2247952946489c4cb04f8f9153e53738a427fa644cd4a24d969087fa3d32979ee9b)
(k 0x38c541469b30922a39f21524c94671206a31f04cd663e265967bbf407b7cc354a659593e5327f95317))
(k 0x2a51b0f6558f2cb08ba4ca5225476987334d3b404994861223dfa7ba6c254fd3d98e4b8ee0e28f2a27e9f2849ed3210d4049e8f34d52b3))
(b 103
(k 0xa89eeb325689a2e8fa0e8a88f92e73404852b4cb3dc9b0f7aea8e7984b149106eaccad7ba025b87b3159660bf503)
(k 0x2b4dd2dce330418f1762966849a64595a09b86c24b73348b34e76504e32b5294dc853049b7e88abf4c547ced4253b304e548a0ef7)))))))),
(b 118
(b 84
(b 88
(k 0x429043356a60a045d1dc95029ab4713c9864fcc42150e528ee434c1388bb450ce61a8a569826b)
(b 64
(k 0x21de634a8abb2cccd09fbe5829f13e4a8394fd454ac49d4595c7d075d9511e53f444b327d8285)
(b 184
(k 0x446565f13ccd14c6741c9f04f4086e52a0e298ce850f2298d6ad074a3416186289ad2e668e277)
(b 52
(b 200
(k 0x18685394f5334971024b95a4fc34528e2279e64392f1f)
(k 0x5d0f32da0e56954974ac2150e9595a4fcc42153e798b65d9822155a811517e9173f4f754e6e7a9e682a0e3dd051354fee659ed6a9bf656f9))
(k 0x868e24f810ea2b7e1a7ea568882d0a669ca2155a0bebb4145b4c4873f5e753)))))
(b 102
(k 0x9b4344bbf53114c6b16d9b54c358ce21a672acb7390ba2ac692049b1fa973990a08e22cf4d6156fd3948549c545e4be3b9fa72a5e51956338a727)
(b 88
(b 66
(k 0x838ef6318d7b0734b956f516396a7e9ca9e95a93150b70549c938a8a067182b2697a2e2cea4d462b21)
(k 0x6d2ac9b454790e2558be370b526e0a3c8c67a8ab394858a96c7741c47e4a2adea4d8e52ac55c5d2b0952ad2e668baa52162a73))
(b 92
(k 0x47ca521d390e93c9827741d270ab4fa0e3f4f95e53949d1f26d0742a2e13f0d1547949d1f26ce24f)
(k 0xa291c43656514b66d98c4c5ca2da567702163e632d97f390b69589f0508d1d84353e672548d319564b8be42a424388aa148121c632ac973cce61c4cd2ac874351f1155fa14b6a5)))))
(b 174
(b 88
(b 163
(k 0x4fb34953fcab09ad459a8d93e7fad4ad26698a0a92a4e97a762db314fd8d28ac5a7ab9d457b41e6a276ff5556539e42c1)
(b 190
(k 0x3fe92a8a6edf4fc8938cc1a92bd93fb9ac693a7a5453f4d68af708da5d865aba438dee9f96a579d311)
(k 0x8d9fe9f9c6889395466ec32bc13171a8ac17b825d82512b5fa559be5f96a74d9489027a5f39a9586445824295622650bdcff294ab6596af5)))
(b 102
k0
(b 112
(k 0xbd99c5b1b5034cc27d9a7183fdaa999450a73041e06719ea4e90a6683)
(b 64
(k 0x1c6a325cc50a29028538cbe338e24495605ba8a7e95cbce3116bdd3c19e573d08fb8daa8da069fd151ebb09faec714b9061eecd0af17a224aa96389fe853f4eeb71075792e8f8b3719564f8b6a5)
(k 0x9f13cbb1cc8322ccb1866692e42a945b85bc7c778183a939165289625e25ab6369468f0e32f96e5996a57946a16a874c6d8332c6b2dc4b2948322d2ee7)))))
(b 132
(b 88
(b 102
(k 0x3f50ac1)
(b 120
(k 0x23ec302f31839b04d61fa5ca1093bdca1608e27ea065f1fe71a3cab)
(b 183
(k 0x13382a3c4ce0a9ca1c9112a719fe6684abfd2e7719ab52bc31a4e207613f537334f745d2b444ee55823d4d374447345d2b24299c150ec1)
(k 0x7913382a1a9ca4e7ab0d312acb53044a90a5a99a4095111c871e49f609568b))))
(b 102
k0
(b 82
(b 179
(k 0x12b0b75198b690e65ba6d310c131a2c1b5763898650895cf49760c943ceca8ca0a95a22b1898bcd034467acb)
(b 164
(k 0x2f7394844de73253e4cb15350ccc27f115acc686a672b)
(k 0x27a85465734e43b9369ea72459967ccac1c54265916e30e38ca6a9ba9224ac12eccb97a425bbf44e5825b9f23cc4dcaf799c72543e7a3fe5ef5)))
(k 0x1028f13ccb1c642a56928f25b9464695e669567c99626e972cc8b071a5d1f5db2cf94798ca1))))
(b 146
(k 0x15f4fc948b5144f62f074fcad08b49c9c3b95e2d6a11078ba4a458c69fa22b746caf3150e434c3499661078bcf45ee721330357e7aa093d275f95b1f)
(b 97
(b 154
(k 0x1d2668e25dadc8f28427a5316d420ee4b0fc5b41d6e13b7ba147ba5289a3660bcd9687038abd964596a93)
(b 184
(k 0x214835ba765fa166326c428968b26493196ad)
(k 0x3894287083b9d424d9dc438b64789a9668f1c4af25d964c98c21d6e479de49a2c18d1e1f2f314c6314954e6295a227c96d0e4589632ca122d27052fcad)))
(b 83
(b 202
(k 0x7ba2cfd21c9b32cad2fc206932fcce24cee0e2cb5a4f91dd0f39086ad4cb499765f8a15ec9b3e43cd82cb43c144c61a819e67e83cd96c12eccd23636f5)
(k 0x3199e72bf23ca122cad065c36a23aa5a8da0632dea66a4c16b511dd424795666a5a8d88da84ab335ea8714a579ea5088fd450738ccb4450e4595a182fd3cd0740c60bd5272f))
(k 0x25ce344424e424b8c73741d2540cd51063b85bda4a519c4f09ecb41d0e5947749842a3cb720ca52bc9331c7c24c8f6595a5bc9c3f60289a6283aa27c86aa84b718c7324e4af5)))))))⟩,
⟨(b 108
(b 94
(k 0x59936d933c33394d13841f49e5491632966259a28f19a1731559996489464d9c497019a3d720ada26e9464b9e428832a2a4b2e41d2cc2b22c823785cb44f24549b32d0f4746685)
(b 64
(k 0x655e94eb928ccd0a3345d66694e7ea441945d1f57253a1a489ba3c96651a2c7e94e7884a612bd345d61c4891bc651e5729b1e226cc51e5d68699a7e94e97)
(k 0x2f64e758228aa893b946146f1119219c2b91f4fb434b30715c8eecd4bd16a92147525c216be2249b414a123c811e5155c91f3f42f476158f221ae505454ee4650f2e509344810cdd66f)))
(b 121
(b 84
(k 0x5e974af29c5b2346915f27a4e539029d3bc8a97a2e8eea29b24a94e1673729ccf5792c4095e5994e24e4f29d726323a278b398a22a9)
(b 60
(k 0x3d527639dc3ec953c4c541d055e8137097ad4d05455725a9966f)
(k 0x10aa2a74671a4f304552a2b3397a10d3648aa4a70cf29c5685a4e4d89b254b9504f14152f49c8629caf2cd96630950acaf2d4dea1)))
(b 199
(b 109
(b 84
(k 0xae4ea954d2f3b4ef0195e6791c57a47902518ba8698ca2aa697a4e7095e7b)
(k 0xcf3397a2b3ac3ad1e4d90c29cbd278c518a909d6bd2cca737cf204f40af44923d36630c53accf29c567b0bd41479c9c773d96c21a9b3da3a779c2a1))
(b 111
(b 144
(k 0x28ea65b204116a32cc56a911171a0e7d90994a1e7b096b9612475e28783aa05a247d0f25dc663)
(k 0x266799ca84a367fc14205f688bf5073143fc8a3a92a4da362049771a9c346127e98a425fe8882831f32b8cff5160e23f3d7dbd48da3a839216788e903274853d4bc06962a6c864598e3ef1))
(b 117
(k 0x1fec33da9ca913c10d523799650a5419c97158965086199cf6770eb4894e839e64d8ee63)
(k 0x7b45b941ed165788b1ec18c7b72bad0738d66c71ca5a84798cc74343312d6637b2ca11425999e1365b22ca1789467f9e611e8b32ca129dc6c3))))
(b 225
(b 111
(b 144
(k 0x23b534f4c749d1f12715aa441e6a43c9737d3d949f62d7578f9ed2122aa2a5aa0aa68e887ca53540d3f3ecf193819bb64263)
(b 84
(k 0x1740ae4ea9aa4e104b57231388810e4ca3e9466324e8aa6a97a0a8f9ec3ee4e539ba7e92a828a316de24b)
(b 60
(k 0xa342a5c6677062a5caf28cee4b1a4952e421f533ba0a77a0e1d8f54151f455726f05392af5a293382a1e26a14a9c8528c9593a5e7b)
(k 0x15f0ac7b2a4af8a0c154523e7e973213190c204a731b2c26c0aa548f1f4de29cb9454f6a1))))
(b 109
(k 0x4309e218921598c8519c539ec1367b4294e76a2a3891e339de5b10a378664d8d2469de70a845499e3da5e8b)
(b 115
(k 0x4319c7b0a34d87f9ed4e5b096cb0f67593670a844e8f6719467095263a5e8b)
(k 0x1e28531ca7344cf1d6318f623ee511f2590234a1467175161d66312cf54359667acca10f61dc858a8b6214a1838ce4d88aa444f1dc6754996c5))))
(b 251
(b 109
(k 0xf221a3c773ac314b329c9e4d87926dd66f98c6f11e5b12aa11c20bda090cdf43552a2a5e7795e07a6f9d6bd3194e8b)
(b 117
(k 0xcf05b3d8c6a70a1798b63da54258f65097a218c6549dc4263a122a98f8f60f6b39681fabd2198c6f1ed0943652eb)
(b 111
(k 0x1ee2ae308171aaa7fa37053ed07081689f64a9baf50e37da8e9f99e8394efd07eca51b4d5c6f1166729e2838b328c659f92a136a941cd1374fb0fba8a167b2a67d9a21892e3298e52eb)
(k 0x7b7fa2c0f69b4595e0f6eb41ce3598eec7038c7ce35995e678b6cb2842cdf64d9e29d93f52d3b33e1a1c71f4450d0f650bae8e38c77142eb544fb4cd453ce36c3))))
(b 117
(k 0x25c8f285150dc6713d273bccb0ec430a33b92c2e51e33aa40ee5b2aa0e3c936339ec13e168ea3297a8a24f5f3f53b52cafa3b2f1664dd148663)
(b 109
(k 0x3ac3ad1e4342c279664d91e6f98c26d2a5b29c5e9c24e831af5be75a1a53a2ca1)
(b 111
(k 0xf1092b8d077a8689ddfaaa831b8d0778d051508b7ea2a6ea0a83c4438de240b7c49c63395c6789e683a9c4fe4e25e5a2a6e33c5079a872aa43331c859ec54e1ea2a9e20e816898e52eb)
(k 0x394f68b06fc351657894bace359b1c4c4c6539d65a8b6cb28426cb659996508a331d3b4bd162747b38d4e2327b2a48b49dd6c3))))))))),
(b 111
(b 200
(b 92
(k 0x1cb2942513324df3c478966710f15c9e66fa5429dca1bd72889664289e6fc7c10a571ac635184f15d2948c7711c6f243094b572e9)
(b 88
(k 0xf738b94f10df389ee239de6090a3345f53a233b0ce238be6f9e2970e5909be8890a0ef2f8ef2144485518b94fd4ee9)
(k 0x5593ee5234e926d41444853bc08ef30dc2755b54226753550947dcaa707ba8e0e7d9666f846cc2a326de207790a8c9b047cce757994626e5934a425ca9dcac7)))
(b 180
(b 88
(k 0x5b2acf12ec771670795c9707fd7dd2729025f00572f49c98bdd255f3a45ca7f6f97a4e4cee647)
(k 0xff2ac7727ce53c5090afc25ca7f9e32b0fb6a84cee6bdadec727c4a6124f8ee971d5ca6b9e31f27e06f7dca4f729637a92ff4fdaa6498e3fc40bdcf147cb3ae7092adca17384b95d2669aeb9))
(b 184
(b 92
(k 0x6ac1c28dca5998278d644683b84d464ba566b10a813cc6f10aab081278ae7490aa08deb9)
(k 0xee132ac09a7b559024d91c28373cb97627ade338ae10b330ad4126cee4fb1ca7a8206e85204ab29f061511397e6629c5194f5f5cd332ac3a51a609ca4bdbc8e93))
(b 188
(b 88
(k 0xab18c4d94e5a99cbb1dc1bd364f94e3702f5593e570295196a889025f03e97d462dee9538f14455647)
(k 0x9f26d37445073cca7204850856a93e1baac2f90a279f6789e6395722b8df50511214ee8393ec7))
(k 0x545335bd735ad6737c929fe8da7e9a9e2918df8fd2511404949e265e3e5c9574114e1b8d6559325c98b2b847d665c946358a4ee37ce55b)))))
(b 105
(b 118
(b 141
(k 0x29ca494eb98e627a22516421ab0995a0e690539c5ee10da29c4f78492a92992b914537d2a448e22b9026489e8509e889224b888a55093fc4f6a90a11fb7c2d254c509485be77)
(k 0x1c427d0a071a8ae5ee5aa22838eedd424c90fb3b8e68689e539fe98a4209efb25d3e95a0e28afb3750712d95a4aaca3eff1ad0ad513e7f8a293c654cd251ed0adf))
(b 110
(k 0x4a4f147ce50fd5c9be4293e3d825e3ed537c9fa2c8c429ca28a8541cb96a91f6f99a4fc5423e9fa5dfa13f133fcfb6f96a6b99a12a852ac888ee7b41c9f6acbc25d724f84b9dcb99785cb968b09)
(b 100
(k 0x9cc54428ef49505073565ca3e2bf314cdda83a568ac9d0956c95a0e1aa5397c5713d726f86a95d0a4249737cef2f)
(k 0x212b90e56a92e9186aa5cda324752149737d126728ced09704d46769dc28c677290a559926191257))))
(b 99
(b 118
(b 141
(k 0x650a46b0ce94a7e6ed153108181a0e428348cb452a5e6c142423ebb609fe8b8811c5ee21b45485d228abb17d2f1c612b9)
(k 0x653ccc130c7125c8d2549b3dca337cd50b2388d61315c9c49e2992e0e2b93b45ca15072349316cbe1e62daec93234cedd))
(b 110
(k 0x1fe55b54fd434f737c3760e60885395725f0a2b95724d8b64f9570903a4bab9238be4091e4295289)
(b 109
(k 0x515da9791c9904c2705b1a93289354e92a41c4a94490a9084e979da4f28c0e3450bcc6298b6339da13a3c1cab9cbd4956d2716a1a3dd093a5371093890a60cfc89102389da79c9d265f)
(k 0x305e65f214674ac7685497c476690a0be6535cdd4558251986932648f))))
(b 135
(k 0x7fa4c9b28cc707b4f879cbd275144992ee527c1ed0a4fb5556bb47c2469749a8a4f9560ab6acbde6b5)
(b 115
k0
(b 129
(b 107
(k 0x4bcbe3d892c9d491035592f2f07b7e9d284d152b23a4d0727ca907ea15525151b4950d3a455c251f12ef73ed2689)
(k 0x9f2ac47d3e7ba1254839a7d0921493aa54123dd2b90d2549ee1123dba4f72053e81956bb))
(k 0x4acab304355018fa4a8ba12425d24b8e6b9)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x400040500100000004000000000000000000000000, 0x40000000000000000400040000000400000c0004000000000000000000000000000000) ∧
ClosedState 279 (0xc00040100100000004000400000000000000000000, 0x40000000000000000000000000000400004c0004010040100000000000000000000000)) ∧
(ClosedState 279 (0x400040100114000000000000000000000000000000, 0x40000000000000000000000000000000000c0000000041001000000000000000000000) ∧
ClosedState 279 (0x400040100184002000000000000000000000000000, 0x40000000000000000000000000000000000c0010000000000000000000000000000000))) ∧
((ClosedState 279 (0x400040100100002004100000000000000000000000, 0x40000000000000000000000000000400004c0004010040000000000000000000000000) ∧
ClosedState 279 (0x400040100100000004000001000000000000000000, 0x40000000000100401000000000008400004c0004010040100400000000000000000000)) ∧
(ClosedState 279 (0x40000000000000400040100100000004000001000000000000000000, 0x40000000000100001000000000000400004c0004010040100400000000000000000000) ∧
ClosedState 279 (0x4000c0100104002000000000000000000000000000, 0x40000000000000000000000000000000208c0090000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x440040100100000104000000000000000000000000, 0x40000000000000000000000000000004010c0004000000000000000000000000000000) ∧
ClosedState 279 (0x400040100100400044000000000000000000000000, 0x40000000000000000000000000000400004c0004010000000000000000000000000000)) ∧
(ClosedState 279 (0x400040100100000044000000000000000000000000, 0x40000000000000000000000000000400004c0004410000000000000000000000000000) ∧
ClosedState 279 (0x400060100104080000000000000000000000000000, 0x40000000000000000000000000000000000c0210002000000000000000000000000000))) ∧
((ClosedState 279 (0x440041100100000004000000000000000000000000, 0x40000000000000000000000000000000000c0004000000000000000000000000000000) ∧
ClosedState 279 (0x400040100100200004100000000000000000000000, 0x40000000000000000000000000000400004c0004012040000000000000000000000000)) ∧
(ClosedState 279 (0xc00040100100000004000001000000000000000000, 0x40000000000100401000000000000400004c0004010040100400000000000000000000) ∧
(ClosedState 279 (0x10000000000000000400040100180000004000001000000000000000000, 0x40000000000000001000000000000400004c0004010040100400000000000000000000) ∧
ClosedState 279 (0x4000000400040901100000000000400000000000000000000, 0x40000000000000000000000000000000000c0024000004000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 178
(b 174
(b 200
(b 127
(k 0x1fec540c9d2dccf434630b7c1ab6b389dadcc52b93a0cec52dc9b31ae442d1f7fa128da0ea7)
(k 0x2f4172e96293240d6e39a433f0b93fd3774a36719373fccd848bd35d1b33e06a7054572cf7497e5b98b0d20e247615ea3e6e966618a8accb94859e247711c6972a2498c64ba86b3ae58af7))
(b 212
(b 60
(k 0x214869e23c572cf41ca10e3889e25ca067fa0ebd063679fe66a0eb70435c7354ba066a9728391343507a1825cc388a4ae35450347d072425fae67ea7)
(k 0x24245b3ca1116a890abd0be31adc2ef3f468a118daac50e39788bcbdfe89a1a83878b3cff495034451f41ce329ca19fe5c445860f6c35390a83885445210638594245a9d7a3bc43354a147d8a77))
(b 168
k0
(b 226
k0
(b 196
(k 0x62a423981cdc6f740c47d43074251bcf8c3484cf2ccbd62ca1b79dc218f6318e63c56e0c6b930c2e58a6ba6e839aa429ccbd0bd5c92e6aa84ef7f)
(k 0xe388a1281a3e16dde22c22337c1a3e5b315aa2e28fd75550b6c1d454b7b83fdaa6ccdc62bdd1140c28ec378b3c4c5ee8482e516f7a8a8e1ab5d50d4788b8ecf2f))))))
(b 184
(b 108
(k 0x4c9bd2f5ac31d4c6a8f135541b7b164ca1a92afe538bf972cb9e263a9a0e1e28faf52f2c6b65b0f79da5e5889de7e8e0cd7bcecd5839293fd1b254fb2c57b45)
(b 84
(k 0x1eea730c8728cb933c6b8a0aecb9679a73b111539729da8e6b9ab2f0f7446de2e463354a7a98495fe78a9d1106353b56b611f49e2d73354630b98fa327fe5e82bd)
(b 60
(b 222
(k 0x1e35362cecd756ca71725391e699aed11ec4c572a39a6a891f6bcbcb107ba5d43789621ed7f4bd4e23e6329daa086634ecb15fca3cbd72bd)
(b 104
k0
(b 212
(k 0x92a166297f90b440ff6aead4e7897f90af52f)
(k 0xfb5fd0d35f573b46d4721b215444a57a53a8a9dd049da8214f3b4455151d2535d2113b83a4a88a42bdcb89b2f51117aa735d250f7719e6a2c86ff53))))
(k 0x3da76772de4a4f73c4ceadc84b1172aaa16599ae6999e33cb93ccc3355a22b7293c5414651f35d7a5890d2f))))
(b 104
(b 200
(k 0x10b3bc1bb3b538e65baa217af75a55935e82a39df1f062bde76a39d24ee170d)
(b 208
(k 0x3dd0d41cf10f337a0ea124cd30a72f496619721d88708c9323a2c4d6229da4aa3ad2a088194f3f4947dbdc929ee314a779dbd41988799bc972848b0a779a22509165bdbe1a5b)
(k 0x5cc378d729cf14a54359c38d7a5cc9466c36175b4c433f3f98a3e5396e0f34d9ee7dcc53b35d47b3ab61e2bd4ecd751c539ee8f9aea3cc6df2f)))
(b 94
(b 108
(k 0x6cae676788f18488d230cf5c99b2f19e8f93745)
(b 84
(k 0x17319109434b36796a6997661d4c2e59e8f811b0daf2f)
(k 0x18f37211ec97a8ab995b51616869a618c932fd2f9099c47d0918c230af061af0960d6f9ea16b5ae6b389d99f0d51d071ec33e12919867794ed7a282e63ecf2ecb30c38cb5e5e73)))
(b 84
(b 188
(k 0x1367ba3e5eae43556e1ab474453156d736783189649c853b5ebc42f63e67a06d7)
(k 0x10778aa20b6bd60d6f8f9e7190ef7324d6b19b5ea435b59d0d091c95ae7b9aa51ae684865e469da8ecf41ca313b94a6a9faf5e233ebfc8c4ec87669351e6b3ced3167e6e1b53))
(b 74
(b 224
(k 0x12f0c5a0aa297879cbe6284ae44859e6294f0d1217491a5397a979ded7)
(b 129
(k 0x14142c85314a74849db7285ab692ade97a427796c92986a2a3e869dea12aa97a129294e86a8273)
(b 149
(k 0xa390acf27683a9d2123e7ba0eaa94e86ab6c513b83ab6858a9ab65b4f47b2668297a42bd)
(k 0x15333d2f51d2519cb329ca1119a099e283834bd5b628d12f4c538c734bd4f1f24250a7619eb9a2a16b7ab70d))))
(k 0x29cf10cf8698a237454c53619f1f83ae433ca7a292697b5c28243a2a426b926bd)))))))
(b 218
(b 174
(b 200
(b 127
(k 0x7eaa22d8e653a621bc7f9ee869d2538cd6f8314e668e66199e599324093a14ecd3fcc55b92c2ad8a538fe2d97a4b99e0895e9d2b929ccf4353525d6e6304dd7aa72d9421ee95628e67b)
(b 163
(k 0x4caf4d74c42fe6aa7)
(b 155
(k 0x62aca9fa8667966a3a0f352e4b891e50a8e568f66c90a4b97b2909b56cc42f4cd5b93f62ac659a6323)
(k 0x50d8a5e94eff4d50d12e6c9726bc243fd074366a62a129d9722dcbd3144356e498e662ae652172bd33cb74fd1b1729fb14c391ba450e6a2530d4ba5e3a53746d72619352349943646fd))))
(b 123
(k 0xa1b34458c6a194e4bb8ca92e4d135d0312d54b3666888b34b9b2a6e14ec3819374a4c5335aaf1)
(b 137
(k 0x146bd2bd092129fa2e29e9a970bd7b9fa9b8bd84ae41673f618a3a6e5b1112b8968b5eb540f6b3619722225b22d7a3dd8b43)
(b 109
(k 0x1ab250a75ea626bc0c2f4a77f9e25696f0931492a6ea8a52a3a8696926fd252629fea1a62f7)
(k 0x97aea76f10c3789fe0b765669b26ad4424dae6e96e3dcfd3fd4362ab4849fa818c53c5474c4dd4449b2ccc329cd1335ab37)))))
(b 188
(b 159
(b 111
(k 0x505252d87649d7c25e22539266358cb72225c9e6a28fe5bac433c93288ea495116a8c615d728b)
(k 0x22c449b26aae4d71b49b2b4b12d4b701ccfed73ecf14f9252c48b5c9e6c328e4b8c65c85cc95516bb3c1dd120ee972e4d5569aec5))
(b 149
(k 0xd5a3a63230a3c24c52b7362e416666d0e1291a179b6785ec25315450bafc6418a9f61937504e342d7a5b95b171735e833562a8af4d326cdd19acf25c9d2b4b72bdee2b4e33354f11)
(b 129
(k 0x1354c424a7b6196a22d252f5b2ff14e0ad545ff2508cbed1639d06be9bae6a392529e630933c29e6214eb94c4ad9290703)
(k 0x1e7193ec22db256c254740ccf0a77f9a65b9366784eb35e67b95a7dc94445861437bc45176294e0a792bccd945d093ed9ab1))))
(b 200
(b 169
(b 104
(k 0x19af73a4d13cc669fa57a12799d329)
(k 0x7bced6357c20ef3b185cb3ccd35cc5346772946c9da326994e9aa5a136cf2b4d79889d8d96f0925a6ba767b874afcd57e8aeaa3ab42c74d8d7b163d5a759f23))
(b 159
(k 0x374d718cc53542f73e1aa815ce0eb1af656a8e6b8d55ccdd35cb93bd7b3b8cf2dd3a1b2c535cc351d6323)
(k 0xff91b648dabe25d5f91ae65894ee93ec64e32a1c250311b58d3615aff919a20eead2754784891bedae9f891c252958ae331)))
(b 196
(b 164
(k 0x4ff47254c51b4ec19a778498a1dc6f15cad6886f1ed375ea841e6434c76256adc8b8cd315292e41af099bc6c354f6bd3b8bd4c4b946d5b63)
(b 214
(k 0x434a5173c5190e687a2e8c8f731050e8e126bb6ad9ae6c596f4112da3a76345093ed434ee4b7b)
(k 0x11b1315cae67e84957243508f6236f15cef63f51715a539fb1b446c6772dc8c9e27e91b1fd29b1828ec677212b1b5cfd3987ec957b28d6e9d)))
(b 198
(b 164
(k 0x6aca4dd3c57b51d311628494e4b9aa9d8e34b4a74dcd55ec5c719aabd9731b0a8ca57a98a768d82f5e33735e13190dd2e57a9d99e35ce35ad3f534978485eb54bf24c7b33d1125c4b9aa5cbcda325)
(b 159
k0
(b 149
(k 0x2868b94f9b1ab234443d87bca4e94d5174242132354686b2b3f3619bb8af44d59e6ba2f2334448e8e6b9479b88698c26bf195ccb1)
(k 0x4ed09cdc65632c4af883aaa7da139b4dd310d97da0e74b175f33e32b9962d7))))
(b 208
(k 0x1092f756afa8e1ab071bd424ea0a15186cd42b6a33b19a5c9873145e6c2a2f1948d93cca19895224c18af19d89b2b6626b96ca98293b63)
(k 0x317266313167a7661a2cbd29d631259ba2e869e27b83a6f7234dcd51639bbc676798cf3ce6305)))))))
(b 170
(b 184
(b 216
(k 0x1133f47fa0e899e6a70d73ce7698a8f190dd38d077ea868999e3f50754ccf44cc579a473f074b3e8e9d9fa4494e5995a98a5b0d10d79a8e7f8bd38dfa1725bd4e0ed5)
(b 222
(b 188
(k 0x62bf53144d1110c3fd7a66a2261a328b3ec33cc6b7)
(k 0x30d110c34596eb11ec2a70753a8e88833d4daa08ba9b8cdd3f4e93fcb792af40cf53ead4731531444b654d113ee42d1023a4b35554d54a519a98f69b8873b))
(b 180
(k 0x434d55cc7e9e67da7b7f69d8b67c1e70d689fa919f74f252bfa4a74aaa919f75f)
(k 0x22c17aa74c4cf4598a6a886495714ed234bcfb5bd7d115cc3ee1a5fc8b0b9544d192a1a496625ba7ae697833de73b107436762db5467916989665697a17b07435235bc96bfab))))
(b 188
(k 0x56b64c345d0333cfb13f98b1e4c5094dcfbb799eb9898bed3b40c5460656c96bed7444f30e35ea526199e6b9632c55f314bd9f8770ad629c75f51c9d6a9f6fd)
(b 104
k0
(b 196
(k 0x2061aa63425fa17a773be3e98dcc465aebda629d050af6229da9f051936ba0abd96e539fa5ee768489fbf4829af29426c62bb9340cd1988ef274a7354e93cc6abf6435f)
(b 180
(b 214
(k 0x17b2568bcce94c429dc70948cfb25a8497a539d2d7092ae3375ea12fd06bba59a4b4f3344e36798a7e852d666bb3496a76a3b3e130d)
(k 0x10342492bf58f17f4e9093ce76b9c353f09fb8cfdc7a8e9ba6a8d9d291a069283cd5b3f52d353a503b7c149a891b3c47f36bd3bcc345892bcd1129cfd125889d2869e66340e0b4f))
(k 0x9d93b0d50d4f0d794a5a9ba4a98a3f5f))))))
(b 200
(b 104
(k 0x79a5b0d505473f42773f6b96367d47505fa85c8c7ba1a28ef330c56bdcd740e2685cc45f93b505474c50d42d8a7783edef414ed0b3bd7a0ef98e4ca74350b505af1f)
(b 94
(b 129
(k 0x3f98d63484931ec212c39f830e172342632909fa212b986a063a5de73)
(k 0x7351d212dcfb42c14ed15c97641d6e48449d8d0b38cd11ed9f0d10d67883b3e463dbf453868a9d9341ce63fa1630da690841e479b33d6f1f))
(b 64
(b 129
(k 0x1313de7d6f2f54121b0b1f6819fa5ec8448ea2a0909434ef90a1773)
(k 0x2329b4fcd50ff9dae61373b5cd07424d10b79da16b9aa2a3af5731f0c57996674874ae6b9314b76789b41d7353c3490a7662ae621acf316462dd2313f719f72151d7afd))
(k 0x38cf25ba1aa751c2b50e498bea397ab917253b069fb3e77a1a2f642fd))))
(b 198
(b 164
(k 0x11747d2121217b634262e68a221e75324e42345554263f3f0bd90a2e0a971af63ed50a3e6e428b9628f867ca4e34b4c547cff2e57af7094a2f715e9ae899a29aa625c53135e122133f3fe3f19)
(b 176
(k 0x5e99e83bc531094bc4ff5e9ae7dc7cf30bde6de253aaa8f891e6dae9d010cc63f916bd8f93a678cf41c12e7f214f61724311f5f99e8496d0b31926bd78847dd2a1aa28bc8cbd11f31c25af5f)
(k 0x5cd3f91d7c17b292e5aa1a25eae6d58f9626bc2c3ddfa8494e9f93a2bf294242f4c6cba9ef72e73f789af21)))
(b 104
k0
(b 180
(b 214
(b 193
(k 0xfd77dcd0d3dc519a25f840b55735e9de8ac7c3dd7ab1a468ac14789ee98a1a6b9f68aa3f19)
(b 191
(k 0x67a74fd29cc53ec2f606a99472f5ee5695154e32f10fb8ca06d7)
(b 195
(k 0x10d3dca3335474c51535c5c54f554fb3bf36bdab71f0e96a8f7ae9ae77aa729)
(k 0xbd0f17bab72935cef4348ca12a39ae85a065e886ba4d53dcfd35cef4550394d0c3de9e8a8a1d75535c6323355d33cd740e1331))))
(b 208
(k 0x3c415b45b3d55347729d02f5e25c9af3f4a4c6459261725e98e1256dcc4c6c6789c6aa9ae6897a1b66ead833daa5f3de6a51d63344d73cc16d9e6bc24fd0f32f87b89763424b649af67f05)
(b 212
(k 0x17a84d767e9aec4425e2b9a2c424cf789ae19e8b2de1a9d09bb57625f879a126797fb19fc142bb3b437625f83f6ca8fa1286a2e0bd8bc7ce30e39699a8bb3cc6a1d767f15)
(k 0xfd4c4f147c5fd26bd1194ed353bf368f92647d194fd7a8b2465c67e98a3305))))
(k 0x869af3b29c546a653d7c9d58cc54141171f4d95aa9a12b193b3142d15)))))))),
(b 212
(b 186
(b 169
(b 246
(k 0x29c7b5ccc710c92aa6771537cbd430d423996e92ac45459e135554954e6396e8b0c34d9ae45aeeb282867ac39296231a26b898e0b6c32a46331c8b2c6a6eb)
(b 254
(k 0x5093c27ac31cee670853b0cc58289e9cdea4f5d61ec4f5891cb704dd4dea58a4a54a7b331534959aa3aa27ca42759be6b86a9cc4f3349b2dd8a63)
(b 242
(k 0x187534fd33051e43b9a9ac6929f221ac4770f926c8b3d9ae31c14b707c9164d5390a6bac61ccbb6f96354cf9629535bbd454ed24da4a618a9b54c730ca9a39aeeb)
(k 0x18c2eaeb2dda5a3851d8b534f6d20eb2dd4c631cd3d28e92adf1abde8c1fd620cfc6a2c436957558c5bdab6e829f2bdddcda83fb0c6331dd67adfd33))))
(b 127
(b 144
(k 0x92b454728d1b4dce33c426e3655946c318c9ba4aa98c6b911ba9a7ea5896d2e8eaba6ec5)
(k 0x4a4c6b922ce33fc57d723b8c662bf431a7a2972151d3daf861d4d16f114b729e2bd916948c59b91b3964b05031c6cf2678a7334c54d866add16f5))
(b 141
(k 0xc6eb47c774b48b2c40f269c7d725898e10c6354ccf2dc8b2a5d6f3384d70b9bc6cab89e69e94b4f5254a5474ee0acd)
(b 190
(k 0x3fd86b108b28ea6f14f4f31137491335d86315e66fc143e4af629be5b9a26b8c529cb767d3d6689b67cf935d86f5)
(b 183
(k 0x27ab90a771a3e829fa1fca7142eb22daec31aecd)
(k 0x18ec5344e126e52c9b8da26c3050bc586d7079ae58a6899e18a7f29cff3f43fa6ef1619c22e6a757d056681fd62c357ceb4f463204a92e4f528daf3f))))))
(b 178
(k 0x31572d51162dd934fd2157e8e53a22abbc4ef4944951667aa239942628a3ae73f496430d19a8d98692870ac46390aaed7)
(b 210
(k 0xb99b9d662a7e96c7cd73bc14e778f8ef494e547e0a6b818e6f1f5742e5aa7d8ff619af2575cf426e8dbe73626f1135d290cda69866bc960b33)
(b 154
(b 190
(k 0x21ac34a4d73343ce1ab1af69b9e21aeb9898b73150d22cf98fcec1f2f3669c66a8f916c733553710cd7629bf1b19a899867d9e26899f11)
(k 0x86a5231a5a77dbd1128ebfac619e433e4435865c9cca3a5a8dadcefb79af3d0ef356772f))
(b 188
k0
(b 226
(b 180
(k 0x414e135c7f4cc3cd8a7199e669c26b851cfd7b40c8b4ccd75c98d0d0c775863bacb931abe4e9066b9421cac74fcc333ceb4596353)
(k 0x1375461b2944422daa869aea8c7cef0cdd44632e4b158d057c84a6f6a8c14b13c62333))
(k 0x21b294b475b26929aeb1cf4d886333ccd35ea69298670c8419ad752e4288a369291733)))))))
(b 222
(b 200
(b 154
(b 120
(k 0x11f3ecd74a4d13f4186cd899fe6c9f68f936689af31)
(b 117
(k 0x4a68e77a22539f2a88c65b26686a326aa84d7119a5a2688a6e9690d7c9ae2bcd5949cc51e329da7e7b98688a522274735d7b4a4f95466643)
(k 0x10d334266a3cc52d67a52509be8fae5112668994e86a6a968df8ca22c3)))
(b 146
(k 0xcb46cff28eb992146dd6afb148cb349099a7b91665a8e8d9fa0eb3c8eec529c8b32daa30d474dc8b6fc3466986d7)
(b 210
(k 0x2e71b4b4464ef51d726299a6b99644d627dcc48ca7aeb0b16594e5797222ceb3145c98daa6ba331f)
(b 144
(k 0x26d131171935d1132d21)
(k 0x51ca735c90b5e51d216bd728b31ccb23e319961aec331ccb3bce688a42135619eccd18c4b0dcc732d169d0636290a28ec512c66b5ce61aec33354221acf459de4c52965a42b1)))))
(b 188
(k 0x1113944dcc34da22668bab5519a3bc49fa768faa2a3996d70cf7e9b2669c6728545cacd30ccb6b9e70f)
(b 196
(b 154
(b 120
(k 0x5fcb5354d135cc52628f98a75a52af11f62946669aec3)
(b 108
(k 0x3351b2150547c9ba4a25c853348719)
(k 0x49b14c33341195caa463629ae6190d2519a464d729c9b58ceb37d724655d0cd53c94f935d864fcb4a8f194a4f935d8a7304dae4433e4d7628a3c7d3b444a74c4d70e3368be21c9586a1)))
(b 146
(k 0x2dca3b371929d256bcd732c639ae628861aec35ed965cdcc6f99e2374b5cd8a5b9ae6188da6c2baf1629be67d1e320e71946cd718d96eb)
(k 0x4950547c2a7315c9fa10e0a65851cc4e93fdd68dc6529151484b7277360a13bc351f10ee66593f46ce543433e1b471cacb35c1ced2889ae65dcc3c4d5a3ad27dc65d71d)))
(b 190
(b 154
(b 176
(k 0xc32e4b731433e1a9b9e65ba6c2de96aaa9a8faa29bcc41e58a6596f1b05ca14cb6296e214b732d9f47)
(k 0x52ca89968896e2855522ccb2c4b78d8315431b494df446e7530b9898cd889aea886b9c6c392c1563))
(b 164
(k 0x89e0d114857b0c5bd9975117b89d1cd729a7195ea8a06519aa8f8286e6e34651f61842c6418a5bc1aa6bdc4de757)
(k 0x21b2155ea6bde6db960d6b3e5630a1a3886d2d16658c6aa84d9e265e6d0d4eaaf19197445e21899bc4ced98a4a21a72d2cd749642b19df73)))
(b 180
(b 208
(k 0x21a94a6cf922cd7494af9e2589ae829d64584355f66ae6aa8ccecc30f18eab2929de8ca1e22d865bcd433ee6758eb35ca122d725b9873f)
(k 0xaee6d1d52d055cd254644ee1a989ca21ac32e536434cd9298a435af0f))
(b 156
k0
(b 176
(b 210
(k 0x4c492852f6ab93c55398a6b5f0f39a8a5dc6626fa8f051ca9f98551d7b9d9f69aa96899fe296d53ccc744e62eb)
(k 0x29cf12e4fd57d250cb2de6a2a25bae4cb2be6ef54142debe279426589b58cc32845c9e6b713e2d9e649b2deb31))
(k 0x13b2e4a12c4cb274cd9bebfae68b13567bc45459a5085b65b5c65887c353f4a68eb4abaabaa26b9ca88831adc16daa5396e792846f9ca8b08b6a9f6cb35e76eb))))))))
(b 242
(b 200
(b 129
(b 115
(k 0x51ca747d1b4853115d6992b4c4e2669fe47a6f0d256bdaa281a37331ea5096245823a2d262192b17496cb)
(k 0x21ac523a7a8471ec6326c7322e1a53ae50332ce109f3f91a8191d65a425389dbeccf8684ae7f1d51d3744deecd))
(b 169
(b 93
(k 0x1eb3346c22e3abdceceb3e4fd1e6bba26a3a36919eb31031ceea6258e65b9c277c840c731d4c4b386e61ec8b32c637a88b7596f2b)
(b 120
(k 0x95b34d146c4752b58863759f66ab14fd)
(b 84
(k 0xa8b7ca33351b38cfd2ac2e4eb7990a55b128fae26f9c6cf)
(b 156
(k 0xc333d7318cb102dd4e5663b14b7)
(k 0x28c4d5c9621867f75b3c679aa6f96223aeb1dcb13d486c518a6899a67adc256b96f9aa156c328c5a53395b3ebd8c6b967a3624258ddd7b13cf55751b13f2c44f799de7a912474776ada58a79)))))
(b 154
(k 0x6f94ec32eccd44451d72465fe459c67c92b4453151d9acf26295a469ba22465553bcf73acd53ee8e48df2c51e67f9aa7d9a213189ccd9acb)
(b 144
(k 0x11b61cfcdf344fb1316399e2474761a371938c18d8e619b271a56cb262ab8f29f8c57d91608b98b0dc66585ccae36d5)
(b 159
(k 0x38d9e629965bb54ef5351b38446e6ea39a2172d5465fe7b996c3)
(b 179
(k 0x4dbfc30d16e31367d9c66f99e5785bd5c7b18ccb68a741fea334596146cb14e658e2c36296e67ac409b6a98d3f629166986abfcd138d4e679deb9)
(k 0x65b8c196e36198ec533c445e699b34fb0b710eae679424293346521354ef46cf24cdf2484df4fd333bd3611967bccf73ecc319ed53bd16b9)))))))
(b 188
(b 214
(k 0xd57acec28d36b196f31394fd5443ee76d71fe6b96f25)
(b 154
(k 0x116cf38cc535ca110c30e4b47cf8a8b0e576b1ae95a4a2d99e24a8529d163cd3364d2b5b9f3530cf799a27198aa393f6b9de6aa3f63)
(k 0x4eca3a862628b32cd595d4c6bd8d7b5fd9b030daf43102f1474f395a969ba9a7edcd33)))
(b 190
(b 208
(b 154
(k 0x9305658aa8ae6f67c8b9deccf37cd76196c6299a71aa2799be6aa8404766d459e6b946889be8b013abef6958286565f1bc4f61962cb1a20799a428decd962b7)
(k 0x171079c86e64e96e2e6c33ccc7459f26592b123abd85554fd63310b9459f250996b8a42a6890ac49d22d55116888b68da437361bc4486e62c56e928fe4e9f2659170d0c589879cc511669c66ba4b05))
(b 224
(k 0x147081b0e464dd032e62619b4d92d5cc70c59bad253a226f9caa1a4b2b186869d281a4a77a9b21)
(k 0x28f19496f6227373cd1947d3f10a9ba4ab9c1c142d2b97aa3698aa221a5ca4a52d7b51d86f57caae959de22d713bd0344d2528f2b82dad21)))
(b 186
(b 208
(b 169
(k 0x78dcc61ae20eb61a6ce5334b1a3a6e41d5465ae24b936419bf61)
(k 0x186f135d711e2ac9ca92996b1045e7daa6b8c5334d751cc77b866b5dca928f12c597731aa79ab2b8a8e30e4a1e6cd3fcd13c596f51735555979a4a659ea32d8610a8dd2d5528daaeb))
(k 0x3cccd30cf9037e1b13b9a7e74a4a0cb6ad0d13495595445c4c3435d272cfc30e4a669967b9cb4782a3b6b484065b56bb434c513079749966bcfc434d76199a549733782d8d4b))
(b 180
(k 0x5a696bbc357f55443537313bd194941d6375c9e68296208bbbdcc76bacb1679425bcfc6ba62a6a3aa586bc74b49aebbd4d639d8cd2149d3dd5309daa8c6d55cd19a3872c364b5f)
(b 156
k0
(b 176
(k 0xa3a4af53f4b1abebb917314140e6b998851de32d0ff8f99a3354744d5d54d7331af892a3f3f1e68fcc4df8287dcfd3b2869697291a4a9fbfc394df638aecb5aa49a9a2475d495874775d5d1d)
(k 0xb90dc86a7ea3a4ac9a2c4f16ca132d43))))))))
(b 210
(b 200
(b 144
(k 0x2bd96c74652326e98a469fb0d0323e919c63999698916d5)
(k 0x51d1b48c30e466aa2296a32fd1aeb994e3bcd551d7219ae34fcf73bd2d29d628ccc426ec34fd4e18ec535cd165a32708314ee4d9979b0a771a2dab1f))
(b 176
(k 0x4c48fa4a2971f14bdaae6635f1aa62a464595e0b6c529c9b34c8b5c845a76f366c1467a760e73d22d3163872d94c5042b15e272947476a878d1c52e6296a7ea3bfd86eb)
(k 0x75cfd730d79b862b54789a26ba3e71b0c45a266596ebda52888a779b360a63cccef58c2fa9fc95d687a3e3ad1146c61c7e0b3d)))
(b 190
(k 0x514d7037d17133e5115457ba2ddcf158d0519aa3a2282a5e29a9d8cf316a32fcf9964bd474f5252335146d110c5b494e6f9ae5c91745bd89fcbd474f55532ec6f5)
(b 200
(b 226
(k 0x4a5111239fa521df295ed378f8bdcb53f75d1c13f79e7e1a7ea6e758afe7e3f3b0c5336e61bf0d3ad4b464ef47ccb0d789c0f3e11677a279b40d531966abaf2731)
(k 0x28f234455f3b59f4ed1b06ad7dd62e5231be86862b54c33cdd7470d537ccf344c535e1a659633b4473f1d3e57b))
(b 196
(k 0xeb63943730dccb2dd8f086bae4a5ba1eb1996c9b6628ec9c651b35ccb04c58642a1a732df3f257a9db7f3e57b)
(k 0x3d5474fd233b5254dd0f4a435d2522ebe47d4764e3ad9853662a384956ea3e7ca1a9ae62629b51ec77f0336969b989ae0d789e7d1f9daf63357b92d7deb2f))))))))⟩,
⟨(b 88
(b 72
(b 99
(b 62
(k 0xcd3752f37cc1314e503de7ee55c8b9144c16e96a619bf15032ae4cd9ec1c267098282e62a849c55f909ded7)
(k 0x6ecf4791ca42c5497c1c9b0713161260a5e06566cf5da1bab5314b93051261847375211ace937cc36399c90826dca51374e922572619da8f))
(b 117
(k 0x7bc5489089478aa9f41c791d29b0df22af73bcc14b93eb50ae288631dc4715d154481de3b9ea8a6f3d899c850d35c8d304ef41cbeaf12e8b9e288a12728994cdbe638c779a0eab)
(k 0xab0a22bc7b424c710d3dad5be9b41ccd3042ec9b3053e4b9be4288f9121d3a43f50a6940cef4240e28f288f64ba6d5e072851447b3b4712ac1c9da9b27d6ad7)))
(b 60
(b 180
(b 111
(b 143
(k 0x18ea34fccd3fcaaabeb9a9f233c447f46b9ccc3de467298e8194e78d148f9fe1aa524d9ce2e73350d2984a8a3dca79fa5ab9)
(b 141
(k 0x5cbdd034a53f1fe7ba7e4f957374ac27d069f9e244956af937090717bd1422e818c4ba5c9231f)
(k 0x47cc54a4b94fd3746cfd3ec24b3b7fa7e7da124fc754cca37b8f729e06d7052746b99c6664693655a06f1)))
(b 99
(k 0x24a749fab937cab3143b57263956dd09fbde2ae52125a912479565798a1ca76a7ef740ca33fc99a8aafc2572d7)
(k 0x16a05544c8d5e55a4a27cbb2acb53b46717d22d731cc30b9729565a9da6191e63a6c2e46d578a22bd462f8ce4d98ec5)))
(b 200
(b 99
(k 0x1d238ae43356a558b53a4951aef223ee54fd314dccd3899c38a3e6f9ba9f9868f18a66a228987bae5ca6f9ba22af70b95eba44de2b0344dae5f)
(b 111
(k 0xe50f73090a77ced110715793e788519cb7b2263e4a96ac50919c6f646a7e5a93e5249f72936276c541c215471b1eb114addee9)
(k 0x1d2af2d50a5d93ed709b86b7cc34449189a2fa3e4a946749360f7479c40f3bce911e5f5788911cc717d6ac5)))
(b 164
(b 216
(k 0x57bdc505ee77af49b18a8aa56e5262a0a268d9fe72a3e3ce56a7)
(b 228
(k 0x1334db7c3968295a3678aa29ca22bd1567796a9c9ee2465ea3d09444ab2d666c50bda098eb3a56bfa2aaf872d0472c54fd4ad1ba4a72a7)
(k 0x18af31516b97b3926c98d255f39462a660bf415e936bfa466b894a56bd35e9373)))
(k 0x41c9b16a4494684b1462972a4a5653b5c89a3695a3e5554f5252b72a2246d2352533445d2bd))))
(b 180
(b 99
(b 129
(k 0x1fe97435093a4890a8a7e717b8897496a978cd50e124dae42a289424e303)
(k 0x455fe7bae47531c892d49540c9b2acc137c172478a9da8ba6e9584763b742065fbde2a608f74256550c4deff032868fc5d7ae5))
(k 0x1d31526cd7205031e4c30516292281986ab086a5dbe094a253f7e9d297425033ddae66ad447de24aa067d9fa7b84fdfe4a90699749125a9ae0a2e530cb90c4c55599abd))
(b 216
(b 99
(k 0x11746c41ace449de559826b8b5010e94266e88a265906d74a646697a4698a4492a619564d90a60844ae50731c8d6e9be172ed0b92c8ba46af485225ae15)
(k 0x60a5c9b0ab5c3dd32469864da02559de44982304f7015015ab1420d32049d0ae93ccf74cae4c14051137c2abd))
(b 99
(k 0x13950492a367fa1e8f8b94ad0f21f0947ced5ff2621b2547d07444e33d16abc92a899295e5d28f91f38d150123e958bab09fa44a0684a265452b5166e336232f)
(k 0xb54b936d730c7939437d566198e7b9125c9d24d982828f3304f74052f5ab145fd3282a565a93688872aae5e10aab26d5137d11a2a02bd))))))
(b 92
(b 111
(b 48
(b 180
(b 74
(k 0x84ae5fee93ecb347c8fa6e638ff3a53747d7240b941978fd6d5f5fd671fa12408fd52d1f42541212e940d72f1)
(k 0xcc810fd724f0a34287b9fed54b56753cfd40d0947c3fd09afa6ee95c95c1a5564b81fbec25c7e47d12e532426f3f426c6b39568197ef11097f9e25fba57267))
(b 168
(k 0x74a92bd8e28f847de2719c95c5ca4e172c39ca9e674cd411ac58e7e7f9d2b9a3e3a5433c462ac71fa481fd8cf33fd1f9395930d9f59d872e478e2c811e28fdee7277)
(b 184
(b 74
(b 46
(k 0x56ced62d2b27f7f3169fa3eb9abed891fd3ce4e91478fa7e74a26394b9214c546e9610a3cb54e93966f97)
(k 0x2b71f1465c9d28998b593fc40d4657862c7ce944d035c954970f66b078a8c16504513fc1281))
(b 46
(k 0xff3da3eb33c4b93cc23eb33db945cba4194c23e9020b27b20447daa74a26b94295c12eb341daa252d53a4f744d031c57267)
(k 0xd25c85cc7c9f3a48544d293d93c3d9e2349d24b99caca466a9021d33b41d0344d7257)))
(k 0x47c4f41d1315c4e63e1726744c6b95a6763))))
(b 66
(b 109
(b 180
(k 0xf726e2bbfd3b2551f2241361281a1e4d9924aa521c5ee4a5094493b50d2b5cd5b8fb943de6e419aa8ba369492a7f841dce065154958d5b8fbc4818aa114659490a4a92b4ddfee9)
(b 168
(k 0x23ef13fd1b113749aa850f474d04e529d01)
(b 216
(k 0x11b44c891459f88330e3e4abc4ff07e5390aa280a1fe9499494a3f4515b540ca419123f0a84fde244c8d1f41d3d1131fc9c56e9)
(k 0x47d154252915cf146c3163e91a2648d1f4a5d34524a8fa367788f8c6853146fa2a0215))))
(k 0x8db54f34952b47cef04bacd151f8f74511f6f9e64ba5620e60d1c5711a4280aab26ca76a9d36310aa2a3e78a0e79c2c4692e3b8849a44bbc4e995a0625c8d29e3f21))
(b 180
(k 0x1fe6fa1457bc49f26e3bb94e925252cf74b52540dfe504833fde28f83fe77551fef71c4195672d47ca77287fb95232153774ae4c1)
(b 216
(b 143
(k 0x48caf26ce53c4091a1767451379fa267fc9c564182ab9)
(k 0x2e51f304ff23e63861c7d374ad72f140d2311f3d9e64698e40927455415149da8aa0c7d2b5cb944a51f158de3da56418e2172f7304259831f23e95a6e83bfcab939ded5))
(k 0x92bfcfb47d1b1257f82a8dba48fbc424694b151b3c5d26f9f659983455ad5b)))))
(b 105
(b 66
(b 146
(k 0x12a7f9eed51aa93a424b9bb1f2427b91f1377bc8541425aa4b94e6eae507)
(k 0x23e4bae4850a38dad537ec61be85a2a1690c8c648296b97fa150747c716a98a818899fe8fa152b6fc543951f9e93d394d59588947c7b4fe8b09))
(b 54
(k 0x6ab96c6bd9ec58c7b485ca55c247f852d3742bfd1f4adaaa298a64847ce2511edcb1510349d3e57a42618434853d57d7b1e5251edaaed)
(k 0x1216ac55250fc55224ed07b41dca7683dc9d215c851a7c76a0e1fe3f8ab54c937d0a43097485da0ff6a93e4b9866faf67b1aa4b9ca7f9866faf685a421ee3f4e4c337ce264a8ca3a42ed4248677)))
(b 117
(b 66
(k 0xed4b986ab076bccf1b1886a9225210ed619e66481f9ec434846d7494e256f3484e929c38d15378491f424dd3c4fd3dc45d0972ba512b9)
(b 72
(k 0x12e61a0e4faac07b3c886f31b489a38e98a863bce0e4dabc849864d9e272a0e7b91228a27ab6e9424fd11c9723e2ab9)
(k 0x48cc71eced45447dda429e63d89b30cf74dc6d225726094f632ac172f78a98e79a824da0f0b05c9ee4e9087e0bab92ad0703f41e4e9081fba62a852b8ed1eca30f193a424dae4ee43)))
(b 99
(k 0xb931ce541cdd3046e9827291e388ba4d9d26f9925495e618639cc893b5070e51ce429ea8a31907155c93c30ca244a0e649ba3b582042ba4db151d4f3374486f6ed084b951b289d2895c99ca3)
(k 0xab11127daa749526089dc7d091e28489228a8499c7b23c8544b541ccf690a463689493c4344ba5722bcab6fa6ca3)))))
(b 100
(b 48
(b 117
(k 0x1ee418ce72ed5333cc728e227888a7cf32150726cde19272decc13cccf2f4150b)
(k 0x3dcce915c956579824b93ed707120d01214c7304bb728d617242b94ce9b0ae35a4e858c64b8255aae530c9b37c97095a55aa7ba14ceb3))
(b 66
(b 168
(k 0x29d725990b1510a539ca489be6b9366d1aa3ba3e4893683b1cf3)
(b 216
(k 0xa7234b314e6aa6c95244425728b9e695a0a4ae2a97a47671bf010973dd661ee972458a7491e6a9be3cd07334d75254e3cce9354df0b36ab1d0a2b)
(b 184
k0
(b 164
k0
(b 228
(k 0x14eb931c854ad1f1724291b7684bacc952458e18a8f244b31dcdf35d0f848ac5c936429be79862bcd07214b9538e535c9130cb91ca4b90ab3111799729b90a83a9c572f)
(k 0x2637f525595bc3bbb49118646923090cd539ca6b9665c91b2f))))))
(k 0x4243142b8492242ace63dec11eb9bd98a59cbc9b4152719a4d84ad370948c85454b3b3844a140ff6aa4f153254e3a58a61a3c6f158d780d8c29e89158c680a82b398e29c852249b1be5f0b)))
(b 86
(b 117
k0
(b 111
(k 0x2ac2b12cbf4841e2856a936334834f9564f1ec48e92a0a0a9586ad052bb1ab603fb3cdd1f9088fa8cef29e8a5b)
(b 99
(k 0x1726d0743312c891ac234a24246d1c43f3a431a2572619cca31fe1a46f972729462a29e8fae51228ad7524d558c9b3a541485465b)
(k 0x5fa7caf04fd3d226f92aada56a28ce399565f844bf4e92455e4bb5cc9145399be5790a5d8ee838ce2d8424d790afc5b0d572912733b47b5c94655a6cc3))))
(b 110
(b 105
(k 0x4d2548551469224b523491084d05395260a088bed2a84a7e48ee65e9389f1157ba5cff2bc712449512a7fa123fc9f8f9ee93b56c64306947cb52bcdf4a86a9cb2f454d70bd3e73)
(k 0xab1ee394729cd011c53e5a9564692ad725c671092bc1352e42a0ea30854a93e93aac861e2ab3a461444df35ce527cb6bd))
(b 180
(k 0x5cacc912549f0849649f1b5ca4b90a9b07293e2a4485cb95152248533a9ca3074a8d724a83a49b5391259ae47f8d2429e297244ce4f8de1ee4dae4af2440eab372a7c9ebd)
(k 0x53d24224b31c4b53385389eb94dcf49528c72a4e57866a354e6b8394bd5ccf5071ec6f2bd361d2a7304891a4f341c913390b6304da564f92e2757c6f0a74b93e3f9e9cc17d7a4d9465b))))))),
(b 111
(b 92
(b 54
(b 196
(k 0x7b1b4691dc1d0418e47e2f7515052b3d96e4e521378c463139739060e88dd8cb7484de3199447de6849ee2951f78cec2c7738fa7e8a9ee9ca1ef9)
(b 184
(k 0x13b50525092bfcc63d8ba81d7d1f0657e9c67ba772d15b159f68f9eac308940e52929fe58e9646cff47e82f32367ba528394b58dfea0a3ee7)
(k 0x13f163a09df1f46d254550943cff4a425387af96357e7273a5a9d87998c7b4ece7a0c642769b9bc391752daf9df21)))
(b 64
(k 0x3796c6713b38d034a9e6839fe23e4316cf9a09842eaf32b8ba8511f47906458cea703519482174de3b95e27b157f90ab7)
(b 70
(k 0x308b6f558c3d4ca519feb74848b)
(k 0xce9523d1f4e4a511c1d3bcf50225e665104cebf22c45485a89169c9f25ba16b1a422ba92a968554478c853b0f1afadd459395c24ef330cce214a2bd4c30511941265c9c867b))))
(b 108
(b 70
(k 0x832248d0824192244ab48b05941916a3023e4f9b9c5297b8d2074334491e9b027bdd363e81d9050a19a828cc6511b7a8ca4f18d12a505b4151eaf8862787631a722be9793d16ab)
(k 0x3cc7722c8312741a8caf065c9d0519916e74f426c5f4095e1d9e62e87e218b6bf032aad16428ee0ae8322d46041bc4ca3a9475d5291a4895e63))
(b 98
(b 84
(k 0x40446dea78a3e854552724f212825442d24ef339d53404a3b9a5a9d83c984ada3ea893c8306516882a7ae98c2835d308411750a7b)
(b 60
(k 0x1e49e95454a720ca994e1bc9e8aa248f0afa0a95224de73a2b210ff425ea96a0e7b9e28f9461ee2a73a0a85)
(k 0x2725f9062b18d1549d2117e1da72779ea9383a19a3e2b95f089158de8faa77b3193d0b13bafa667aae6b1a72a2a4e41905184854051951447e57273d9ce24e4f4048f3190cad)))
(k 0x25a819ee4694e4f090bdc9e9b3cc1366f45a4e49cb35053d2149b27878a3e633fd4e82896a1481405211bcf35fa3c7711612b8320d3d4e50110c4e4852541690a2cde4794ead))))
(b 108
(b 97
(b 82
(k 0x20c631943a5ca3c8ac98e0e7116c2460eab22c218b6318de4b5093c93141dee85)
(k 0x22c41d0a4d8ba77434a50ccab39c0b27742916679024883dd06853c866571067292254932529162955615c773dd1f4298c20dca428911c49b059419124da12e52148fb3cba7b8891c4f26f))
(b 83
(b 70
(b 188
(k 0x2529cabee53f49b20e4d8c6853040cd367c8f245b34ab)
(b 195
(k 0x353947546d233cc869368d9c48794aab30422d5221efb21ce94d8f257b34328be1a882459565284a3c93685)
(k 0x7ec653343d1f5149b027a99d2b19f33941413d8bc34654a5ca7e95666835174654d8f20bb29494af1e50b090e586a9e7e9ea78a7225285418f54161e26e3e10d3bb95d349)))
(b 82
(k 0x21b1741c651524c9c44344f2da4e398ee1e4a921a3c2d886ab1360922ea6c9129e527c8f2cd)
(b 64
(k 0x1e48b66aa414ee5869562195e175329793c850f25395e4893e7720e2499e2ea8e53a2a7e8f2a5)
(k 0x22a8fa5e82a3c8308a9cc9b4793241afcad22c771d24195e198f23894a3cd0d1c44363297a3c9e24e279168f114c13cc424ba79b34be0e92e94c3f4b44f2bc41cbb0d204eea9))))
(b 167
(b 81
(k 0x2ea3c9b2b4832648b15e1ca0a679166f29c770a9a5e8b2095e8a88b1b4eea93dc63051388b2328ee2f8c679076528ee4d9325491631838bdc69165291e48687)
(b 86
(k 0x2a94e4d8f305166539363cc546794e1bd36598f251081549565797e4f86f4d96b3c90c7aa7a7391682a2a7ba466d)
(k 0x9f136538b26793e5d2343dd3646b343dd36598c298a364690e7e99e7110e145163493e46aac79)))
(b 174
(k 0x3dd164db34990c64c902468da48a067faac29552738be5f87e853063684f4da4cace3f0f7a2a4e7face869d29091f3dce93fe7a3373878c7d070f24d9665f1b57e2050d0cf86a0ee940cf13f5528f)
(b 181
(k 0x136812bca504dd260a1370d9395e8f20e4595e182691c53659922568c6850e99d9fe2acff819073049f8f841e4ee715a83a14f9335ee6d)
(k 0x2adf7253f43ce7e7490b070c4c9cab929fa83a06ff0ea429077f9831f))))))
(b 102
(b 100
(b 81
(b 84
(k 0x49c6eed1bc571b4988de89204a3)
(k 0x12f1b9dc5315c27b1f3b92b828f3938538ad8c4bced3ba720ef3d8aa4e27727454774c46f0573b8dea3b18ac938ee369462b8a60a6f78ac2c58e4e0cf0d2062a97a12af9461c495224de43))
(b 86
(k 0xf328d0143449c2a459e651a9d05)
(k 0x2768942467045bf4ee3790620c8b1de623f52d10d8c916969ff3138898a44fd26ca733bb44a8a6338da12a392d4e21bc5d4487708b8ca5e6f19d0d808449dc830fc812654ee5)))
(b 184
k0
(b 174
k0
(b 70
(k 0x13d41cc4769061d88624856299dc672ac991cc1b4767c856298e65588651933394841cd122daa690c1455aa61cb012e8f2158e690a2c2f8da4481dabc8925506518861a45d1e51685)
(k 0x4f55f1493b8e64c847cc5210da51a12852ad165720c33)))))
(b 120
(b 86
(b 174
(k 0xe73d5252b61d675145749c8393e519225988fa8d0a47cff49d0d5254538d4e6358c25e9f2ac9959c9ea4a7aa28f2489361076ea7c9b10795cf44aa7b0d264e67b)
(b 184
(k 0x518fc8706d279460435da8d0a25e893fc86bb4e35398c3b4b327916489464d9327b)
(b 164
(k 0xc6a30c69da6239cf52346451a7691ccc8f8df4114691a360c72b504a78f8af49)
(b 84
(k 0x25e0b464ef3f51f434e70ed28e8a4489e538b31cca713c854965e63047e824fae836398569588f8e74586a927b)
(k 0x53a126d224ed48d4f50486a8214f4f9e9da1471f29cfd3ce5e23e979b4852cc952243690a67a8c1361241a4aa0a8a449da494f197a9ee663)))))
(b 92
(b 76
(k 0x958ae8ac9c3fe623088742a12a0bd423e859c93b53d1550632c1ad622a8cac75f9e91558c4566283ac681a4aa08869b6775f0fe4e4f)
(k 0x3d6328a851a1515939da5708958d09279226f22c224544ba53bb509279ea51849dfeed28d0a87))
(k 0x429b4a717c10a632452729d46579168701fabd2a1e69122c869b4fb25556212e52451f434b34f883984b32440acbe8fa15467b)))
(b 99
(b 100
(b 84
(k 0x10932a3ccd19c8521a2e90eed07729a8c334ba3190622902890ba0568f334205ca2e99b5d16851b96927f832b94cd224673b4449761a5f)
(k 0x10b2f24b093349b42c0c3b1a7a8f15a171502b9ea0a0ff36a3e2b8aa768589cc34ff4552d49cf37699ca3))
(b 112
(k 0x852245b4243fe2a52847e2a76974ce992ec8d9f21da9b515253e4b683a4239a1c19de61f263849ca2fac64e5da90a4e83)
(b 82
(k 0x20e4494a73264a33b447a5e2f87926cf919cab335121368f215467696c17e128b)
(b 64
(k 0xb639c54e94ed7b41d2f28c89086b94892ae2a84a2c0ce6d1748584a160ba4d24e85a7aff8a9065192742c5b76a644599a2e8f2339560ab39889435175b1ca55c2e2aa5)
(k 0x2d976e704f0fd1e33a648b)))))
(b 105
(b 76
(b 84
(k 0x2ea944f05d5292a27d7439d24a309e529868f97680c3456d4a3e99285)
(b 72
(k 0x15cba9511f8aa0a8f30c4f26c4bcc68288fa3c81434858aa9440cc38a89e99)
(b 48
(k 0xa54550556c52a2b451465291f2f0a597a8a14b4513ea28287fb0d2d3dc4f204dd3a6837b176a097e47be5270bb294ba47902619ba8a932294813743f28cbb4289b2648f2fc9f63)
(k 0x4aaa48f09e99374bb132f928d1526ca5))))
(b 100
(b 84
(k 0x212769468692b3123f01066a5f312fa824f0718499e3694685)
(k 0x6d97a3c8504cc2d0a47c5448cda8590a0da8558e2a22b0d49dda8099ca3027a0dca4c897a824f47847ce92ba8d0913c3de1a4aa1221acf4b5d28fc550a43))
(b 112
(k 0x1068fbb44348d0917c73021c361282a5ab1a4276a4e0862798d63484530a2869ce2a8f)
(k 0xe709478be3b946631de91a2a418e61984551e7ba3e3c97ca3022e8b31478f2469070931a943dd1e18c749fe853e4e58a810a63a2a7b31505634861224e5751a64ed))))
(b 123
(b 84
(b 100
(k 0x1494bdff3f24e51a1aa48ff5462a849852321a72a5e22646609fe49e2a8493c3ce528481dc653d8db2f7f861bfe465188cc255128c3087238882348a33b14b7ba52998829dc561a85)
(k 0x7b144732250915384a5e8a84e93819513514254128cc6545314552305186a4a91a150947d413da946f26c14685438a22792a3783fc89a8a4698a564f4254152424eff27bb46d28cc699))
(b 92
(b 54
(k 0x394f119d4741c6d304a890a36c8cff00a38742c367aa0c24939369ea42ed11e388f64d895ab69ebc4545e27ba96368f70d30c3a5029e8ca61bfd0b15)
(k 0x6726c3183298c411dc873fd092187b4353921c6333833c351f424e53dcff2fc6316e2a854843e47b2246741cc673))
(b 100
(b 48
(k 0x7fa548f40445d2928dca48d49455fe912729b11f378ce3c89dc34ff4268e24f2f4ed09928ff1ec63434a5216b199e2a85)
(k 0x1fe48a3c952250d42c48e4a21a2b18c7b8aa149b11e8a9090436162ba8c550a4d99ca3))
(b 98
(k 0xb68f18cff20215a8e4d9ed23434a303b8489e288f22b9468a92545432a1a8ca3e3790d273da14799ca42a0a3c50751e5e7f8634e5059184da8f0d1e4653fe1273)
(k 0x912ac671cc8d10a5d9223691276a1c770633983290c7b2445b57a0e368f2214734da3ca3)))))
(b 100
(k 0x10c37214184ba829bc871dc212431bec6869029e93c67)
(b 112
(k 0x2134b3b4491237893e648933b3a44361291a428aad4214b68081ec936310d2327a1a4251539a431f)
(k 0x2be4f1cc951dc8f22c57d1f22e4239a1c79105b1a0213ba2a3297c05160df3947d0d22d153987309cd8df24f49d327b))))))))))⟩⟩,
⟨⟨(b 117
(b 174
(b 127
(k 0x28b0d30d1d49c3b92d474ce4a8fa61946468bea905d2189e39828a5489339466308ea5542448e615cce6f0ff3de1a3dcff3a586398ba37821af5a2d6d67466127b)
(b 115
(b 76
(k 0xadc74f7424fd0dcdf38ca294275a4ec1a5a899f24aca15ec77ad99c1e31d364f727ee9049be7e9cc23ae99fa5a6f9fa8da1221274a5a09adb2e43)
(k 0x25cee0e9cc6717c38e2ea19be7ea3625c4499cbd2861212ef138cfd96889cb4ff7495c1dd2e1ccbd224f933a4c2f4895b897399da3a54247475c9c932a4ce6f))
(b 148
(k 0x2f5c6f7434df44d5b46cfd11d9ea664ceb709)
(b 118
(k 0x1dc8318c2b84198c332e97b4991a4f1ec4ad45198a595c3711e7a31a3a28b1d3d84725d2673)
(k 0x13738cf74352d56d133c4a2a7a2b9b2548de7bc25171098ca4eadacea2b7c27b2b4ce12b28f149e5a8ba46e9)))))
(b 111
(b 83
(b 70
(k 0x11d054b73d50918c4d96c6d14184a367c939b1a5a9d9da83a3a4f)
(k 0x2796c1b4670a8be1c8b62e86693109759ec38c528ea1241830e134558d2d4f4833e51d2795c7188e8d45d374b64a89696c6d0e4b710cca63))
(b 76
(k 0xa730c3ccc3474e3364d5759e267055618ba6a8426a2c33952b4a5d67aa84f9186af8c6155459c89b7a8775164e1551d42513365d643)
(b 74
(b 149
(k 0xa3174330392d98c8e92e6f29ca924c3792e1994649952c3)
(k 0x1d32946ca31fa7bb8c71a527ea37091c60a2851c4951545d6c9ca3fdd227efd394fb8f8428fad984cdc218b637a3e848662b952429ead5))
(b 80
(k 0xa924d5f1be7a4f09e7b8de5b886789ab2715249bac49d6e7594e33a424b827c9c2f5ecf9484b663)
(b 77
(k 0x1ea2f0ba4f11c7a8b66aa4e7b9e25b9f275a3a571d65096e248b61ee314de4e26f2d3649396ec3279bc7f9fa6a9d249dee849e263)
(k 0x5153958c5e1b96c799d66385b17c4f11d264b816e4e6725c653dc145b28f9ee4f2dcae85))))))
(b 167
(b 154
(k 0x4fd2959d195055b25c8904325d86578b244d1c3d83ddee8a33a8e5096e9595b284b74ae7a9b10d56d3f3d8b7cdd4159e7af9)
(b 144
(k 0xf745054caeb621a3a8cd1c4c586a0a8a95a3b5748498a46958c679a528ea429b)
(b 74
(k 0x1647b30c97071618ef30eae554ad210c33d8b1aa47b9ea3290a56672ce3996678a6ef91e61c9862c99e1ed4e31c631ece29b)
(k 0x10db3a3b4509339936bdcf495be421e7a779524990a21d7c0f69ba296e21a7a90844b64f9086d15f276a668eaae959c47ca5c262f3a2ab6aba829599ee663))))
(b 118
(k 0x851c4f337caf29cc30f1969ee7e9d27993657986430770cee69c926214f97a83ea9c89319573a5079396c3cce242a7a1469e8c6d93b9ca10a5518e72498f64b93d0f69fbe56b3bd1941dea73)
(b 146
(k 0x3ce168c98d3d07ebc58667a6e579be16c434f4676a9dc7e879c6682a7a42eb10aab831974432a46f1ed3615137b0cf30f3a0aae54a7a3db54cf27)
(b 181
(k 0xe9619313f4c33a4ebab954d53d5270465fb5750db27b8971edbe8b99e24e7b51daa7499c146fb45db27491b3ddaa67a6c544d91edaa7dc1c7aa72f9)
(b 195
(k 0x1aaf73649730ccf0ad98c6f339f64d90a7aa246a8734fc633d4372a8ee2b6f54da4e5153949c7730c30e8eeb3d4864b47749ccf3cd1d18c3ce8a6a99e8ebacce7b)
(k 0x8942b54d937c749366f9862159e4486f155b24b9f363))))))))
(b 111
(b 177
(b 54
(b 156
(k 0x4ccc74f47a9bd392b6c1b368a96e9ea426322a93)
(b 65
(k 0x224b63b8cd1d3cc1d05d44aa4215ba2c9e61092ed452144878d44df485865705d448fa630f13b9062137b485126f)
(b 195
(k 0xd2851141d0f5559e6448891f5868e95c2d916418fa63093b74f13e90608b0744a426f0f58ca4eb1a4293)
(k 0xe24295c511a4a918c6f0f59ea2a282fd3cd031039fc74df9383e98c8915c850fa931bca905b93a428310a3192621952dfd08c51f))))
(b 84
(k 0x5d20c5b0b730dc2778abd1527255be9095c115ba2e8a7329464a9661b2a3255be63)
(b 74
(k 0x13b02e994567b25c1d24c15c6f15945198aa0982a1183aa1484f9127639be539aa3545d184df3196c3192e2b90a7a8d937ca3184c33d90c788ba708ca0e82e9f4deb7)
(b 154
(k 0x429bf7b0ad273e442a4e63a823796c428de2d906b7)
(k 0x41a3e7c8fa1b9be2194542cdf20d1d3e41745eb79c98c0df0b11a562c72b2194e1583715c331bc475123e98ca72d8131bd6f272843190a498ce6194231c7b2854e3789ec250b0ac376f96f15)))))
(b 137
(b 156
(k 0x92bd4e10542b0dc5b24d1522c22e3e6f94e789fa8a98c4f4de0ba21c7cf73c4fd31ac649a2a4f)
(b 91
(k 0x22aa158d4137c6f484eb1d63e92a3b9263191267127909de20c613194e758330bd265b)
(b 65
(b 167
(k 0x2e72159d1555d333d52b3ac186eb2ba666f94e968aecae3f45282758eb619be1c8d29094f5b)
(k 0x8ba2453ca53f3c52344c92a52539e26fa2679d2c7e9e6a2a2a9ca272d13390a2a9ca8a538a5c8d256fa16f70c6308b633916116c79089530dbe06345d055156d3d454408df634849e2054f1f))
(b 179
k0
(b 39
(b 247
(k 0x90bc4f33f426f21a89bef729c56e569e8ef4f64299c243dea284a16898f7424a9ae884d668e72a2b2d)
(k 0x252f33f49e951504ebada43171594de5291bdc4868e9493d9ba2691c2475a4e8ea1689a2b2d))
(k 0x163282368a22a8c29685516cd218d4e830d2638c2618e253a2c348c2388da539ec6f8da458c2759869694e0db2345d13494c34b4a708331c849e81))))))
(b 157
(b 195
(k 0x28a7e9e29ee6c04f72d068a7e9e2b5ab685a7b5f1bea0a7aada66f509e4a95b5165251ce48483dd155b486527fa26eb24a9ba8a8e91d3fd294fdb22151d4dd3d30dab27)
(k 0x7ba54b31850328c6d21437946968a32046f4866ed91fe949be5190a79818e8275c94df68a5c12ae53463e78941495ea12d6f98d3d3846f24e72f9))
(b 167
(b 149
(k 0x633ac456665ba868ec656b5ccafc8447eb69b91595abe8ea433d)
(b 161
(k 0x486bed54ed1925c14532b553dafbf44f6a2a2a82f506aa9e8a8ca4a90a3a72aa315119319263d952eb)
(k 0x14723e7eca5150812796ea09d7372cca29454752b8aabea082b9e74575c4c1165d28ccaaa813cba653a48b94966242a34a62a0c637994a324c7b2cdd6e5)))
(b 65
(b 212
(k 0x15541cdd4dced063448f62b9ba33a96818b637ca423b2981a66959fa90830a048b19d1d16e3ef10be3d8c6378633ccc31bc9eff)
(b 197
(k 0xacee6715cb718c5b00de823d29cc68b1bc208de42cf654bac206c61988fa047d20cc6484de4f)
(k 0x11744b95033dc8ba9694894a063e2dbc40df634649eff079dd5078f9568c851563838de892ae5247dee49ca72dca9215450cc771ecf51bdff2d)))
(b 195
(k 0x18c7b1f6b696a3a2b952458ee1f547291c48107b288c2318b62846116cde951523d8ce2d878b74fd4b4f33dcae85)
(b 39
(k 0x8ec5d0307d819fe839e63dca478a527b9157fd443f4f67f8fa78902429e61f4d92560620541484b77bcfc4a50a7b9020c7277f92b2d)
(k 0x2066caa3292551928694a4aa8bfcf71563b8e245906374f342895215033f))))))))
(b 123
(b 167
(b 174
(k 0x42bc46150a44c34a30ff768f64bb0c6f)
(b 144
(k 0xa3c85575ad634ac36a8e8e92eabd15252422a49b30e56aba4b5b)
(b 84
(k 0x13e1ae11fe32838bcc65279661295e6c9466321cc3)
(k 0x27a7310d19484f92dc7094e398fa4392628ef34296618c872149b1bc93af93c3d8aa39a4a4b9f21ec93339dc1f30d399fe519664288689f3d4755716786aae8ed14ce9d))))
(b 127
(k 0x26c3a5ca7ba0e8f9e20ce9b41c610aca73acf73b3fc338f65994628d1683937230fa057adc343317d0a6190244946052eb70d4290cf637c548f84ea147b19c6f789e613a7710c194c643a2dfeed)
(k 0x7319c9d4548b)))
(b 125
(b 99
(b 167
(k 0x5ccce3d95675d5ca125c20556428ab216be7092f2507b4f5ea31be44092e2e82db1c5d4294315)
(k 0x7fa1afd0857e83d8cf25455fe749e21747b102ab21ca10ce3d90e854360ed50fd709f25592e6fb8c195aa6f90a2e956818b6a14ab3850d49481be4ed7e92f1b))
(k 0xb521425dd63b8867ca7adf30d07454348559840cc864ea15aa7491261adc4b50a0ce69175094b4496a9427ca4a7485d124a157912b3))
(b 118
(b 99
(b 177
(k 0x2125d13c279fa458819c5173cc632db7413e127984498cef24d172d88ee51e67ca2a838f31c4ef49d1d25c9345cb6d9065278b6188319948736516df)
(k 0x4f3948b16c195f24d9863e47726cd93944706ea2a567281e1585e23c54e60ef4556c4292e6cc54f53c4b628b0d214d915b728b65d30d1709))
(k 0x4b4fb28ce538c0a52a5a9f67c8aa0e612409c4144be2b8d2939f63b8862da141e74127886458b64087bb8c0830d389b23dc2469374a36f9869b))
(b 105
(k 0x22c6c8f6a8c8c894941ff2571a3689a1a819e27e9bf153e4fb033bde7e7dbb4e90ce2249d22d252a5b27c92650833886159dc733e49d3acf709)
(b 99
(k 0x2ebfe2a05550bc6367b21ce30ee279f24da2a33856de315494e326ceb3d91709)
(k 0x8dadc4b9466c8ee37a2a249da70833c8ced08d218f6408ea3bc249550855c241250ea310d16df0a38d9f650a2a76821a84d9384670776f9ee129b)))))))),
(b 137
(b 188
(b 207
(b 224
(k 0x9d115b398eb59ea330f56694e799466ea4628daa5798e7292c1868940972379464e98ee11160da63972f737c97396ce23ec765a4c25dba6a99615edf63a227099e3dcc533cf14459a63)
(b 216
(k 0xdeb59ee639ca4b27e7a9ca9308aacdaa539ba6395e729ec5993a9cabee132c45e727aa0e88907444ab4c62aef)
(b 220
(k 0xaac951d47d2b08fcc5fe839ee066cc6e39f3ce4af542d11)
(b 214
(k 0x42d2567d1520e92a2e8fb66858669dec530e2bb1484cb)
(k 0x14f7a95e5c98ccb31cef38533504d888ebdd175c4f33566288aaa7e90b3f73670830ccdd8c95ea0a1c454dddd142e4cd6295e6a8a1c45176188563ec62b67)))))
(b 187
(b 216
(k 0x3dce541d6731c9d354cb3bc3160ef530a3d95665840c1d11779f315)
(k 0x22292e4d5f372a7ad2c9c554142d2151d450b1889ae85a0e90a4a51dea3374145d11485fa2bac0cfd6950dab53c6151d2af639366c2af627ed1e2b67))
(b 197
(k 0x13128e8ea6228b438aa42f7006d61d76cf435962a639c2b59bb1115550d4dd8a7291a82bf939b587ab34dd354b9afc944e9627a9e25c9ae70a8290c5c928b9274a730cd531e62495eaf31ba7098efd)
(b 183
(k 0x1aa8124cdd32cf31aa5a95657b1c22331589cacd09b799ee559f2b9)
(k 0x79b7c57a3a98931919ae5ca6e90bdc316eab1ab290a8265a0e6b99e3bccf3de631706f98af3aca0e6793953caf5754723b4333dee99c7c1de78b34c75886aa8cdd8a9c311)))))
(b 200
(b 179
(b 118
(k 0x632bd3312bb4a0f0d4544e936d5047589724593a0e926172df3ccd531b942156645bbc315e6969ba868b36a92e31586cb)
(k 0x29ca32d4bb24c9d079a8d9657b7439441e2a7b5d9a2d507b628c68a93a6992677ae428c9d198f5174714549609147ac4d177886c8d1d345261ee432bcd1434f6c3))
(b 155
(k 0x17131e7eb128e570d4c52d4845ca1a6f857d1deaa1c8c98a9a8e86ecc6ca30cdd4ad1d5c4cd4852342e7f15)
(k 0x13137d4b48d1b0f595a36f3256fd123989ae869fb2d099c45867a9de799726f89730cef364cb4458f13)))
(b 180
(k 0x3dd8658a666ae6cafa2a9fa3eef2e44b6bee11412fae6bfac618705066ccd31b3bdcfd37d1f8aa4caf84bbdcf362a8267882a2b6722ad1b374f5059a63)
(b 216
(b 194
(k 0x545867b196930f751b8425acd2bc9621ac3354f6196a349c14c725a798e56399a5c9aa056a370c2c37d2b899eea3a0e0f398b1cb941e3e31e369190d5c46f9864bb0b2d2ae2aef)
(k 0x167cda8691bdcff4dd3f47c32d269193a63d04679867a861a04a32bc61ac48a9ecb908fc35625c966579bec7779c32b))
(b 220
(k 0x11f42cb12af0544c4465a8f8f348e2625a5ce4cf992a9677ce448e3e92a2615ecd2e4c30cc172d1929baae9ee0b2b31d1d)
(k 0xb131d3355c98a6625caf2e4f3356728e9ec9ca66e12661bd33258a8a82c74cd3f454d5319334e5c212566a268f98c66b84c37c926222a0aae91a4d2b82dccef))))))
(b 127
(b 197
(b 76
(k 0x9b0a2a54855d936689565c898bc4ff61a9c47e8a9798e759a261956b31ea988c653936839a24295675b1447cb9729fe788b93c6464ed2b48e1acf)
(b 64
(k 0x63c54ab3ac9f33cc50bb5198e628ac518f7a2ad655ae66385cc54fd5acf197d1caba0a9081c58a47a8cc7434d1a2c7c26e466898e9ca5e19ab92dce52ae2b0b25ced)
(b 136
(k 0x1235cd6b58cef13683cbd21)
(b 148
(k 0x4e96acb30cc5040acd0a62b1cb9)
(k 0x11968a74c742c8b08fd152f4742cca722e8a8ea5f1563883acd1955d63484639fa8f9ca8383350a3b93eb329c9b8ad14cf4e858deb1f09d5b986d148d2f23e42b1c9742ed64b)))))
(b 177
(b 200
(k 0x7fa1a539fa5ce6ceb0ff59ad65c98c2761a4594e7f9727b3bc275571bc632e73618715274eb3d9de0d163ce6d71f)
(k 0xf6b99df3953d6b3fd332ad2107b5ae72aaaceb9a3ea0a430524696a66a8a6ea0866d456b4ec6397261d3c3f6cf41cd878adceb2e4fd41cf3ac8b33ccb92dc3b5e69f336621e6cd55c651d))
(b 187
(b 200
(k 0xa3c7cfd0a3bf662d1196e53342cdfb2313a62a8e9882dd3ad148dfa315197abfd11196a3b5ec283bbfce9b4a230d0ff91862c8d0d17581b452f3be3f07)
(b 188
(k 0x8f9fadd48c47d72e533459d5f7ebfca3a2a7a8b1ce63f075ac456fe22d1551ece83831c54cbaf883b8515b1ad6f1)
(b 176
(k 0x10d8aabea3d9d6313163ac621b778aa4b39196a393713e2a92827d0267e6d6351ee34f23e7e9e6759ff57)
(k 0x86ce4ff59c9ca4a99a176b53cef23e82a9e1caef3c4cb41e727fa1a70a8eaba8363105456ce22b1f414efaf847e2a45a4aa3e6ce13be9f21))))
(b 76
(k 0xf1394c73fd0d215072d442ae4a32ac7aa8a919728298e61888d14c386acc22d6a1ff238698611976b0de2cf1fe91a1a4656348d2fa38f147e0e3dd07434f12ae2ac5)
(b 118
(k 0x3d4eb09d428ff334f130cdd28b0dcd8cc8b14e838a32549762847dca775983fd6745314cd3c50a4b18a579668ca1a5583ad66e5334aba298c2cdfe7298aef)
(b 97
(k 0x67a3ee15ac6f32c65bbcc3314314b3255ea40842b2cb333d074e857b34c34592c5d99a679729883ae8a97b14b92dcb6314b32dce2335de1d6c52cccf22e4663)
(b 146
(k 0x1e2c33fd0d32c7898c3c586e1)
(k 0x19e4b98c811bcc3334ef384f10b93353a379de6e9734bcff5150d2ac9731c540cf91a05077092e7795e334c506290c66b93acde21ac52ac972dc4356e62b3448e16728ce838f253ae4c689))))))))
(b 177
(b 97
(b 200
(k 0xc765b64cd4354335cc31ca869dedf18a58865ac4ef3963e47e1a31c7b75bcc50d0d1450366a3e3d8d7779d64b8e54348b3ad8ee9)
(b 176
(k 0xb778b7d4327cb536455a0e8f9d6e914fb1acea0aaef3)
(k 0x3a51fcdce53f62d4f415673bc0c3749bf0544e568ea736b0c33d9967290d4998e70886cfc6c9be799d21b4df55ce5df633365c986709df21)))
(b 117
(b 118
(k 0x2e6f94cd392ceaca82b5aae43557194740a76ec55d2a19a286a220f6b129c4b3bc8fc35e745)
(k 0x1bdd2cd3d4fd434f325c7b0df8a8c67e8de3d9f28e9e6b90f93bc96199722c6a2c550d48523499432e50d4cc999e25ca1b153ccf6c3))
(b 109
(k 0x92a84df3cc9b06cc7d8ea71e60e9c249b945163e8c9be8aa6690a3aef)
(k 0x21a7b25ce172966435a2465bac713a55a1a3fd1f6e9626893e2869347c6d4349f6b9e6c32329c8b179a561ae932c4c73bcf3a2a0acd))))
(b 187
(b 117
(b 118
(b 200
(k 0x31ae410af32be3eb1113cdbd444c85799beeb24cef1476f95e889870d)
(k 0x5ac262953d4b177d8cb924c633ac66d638a996b39d6b5a66a38fd3aeae77c6415f1557543b3a72bfa82b588aa4cef3f51f2e6c72f))
(b 148
(k 0x5f8aa4cd12c47b10a0b957456666f90659abc0f5aad1dd26193e799b2419bea30f78a9b2338ee97)
(b 64
(b 121
(k 0x10521a829e2979ae892aa6ba8c8cc545153e8899e515d2799b2b10f167a8aed)
(k 0xaaad67aa5e3893e449f282a324b972af4844c55f9088ad9cfd97a3a99a56a0aaeb5a0a7c88fae4b13f44bc34ed0e2479d67e9ae4babe8add))
(b 88
(k 0x1bb332bc7747ceb3f52337c455053ad2e3b9be4856b51666c33cc2c719515ba2f9a25195ef514782a8a7ca5e485334662ab9)
(b 76
(k 0x2c40f7a2ac5197aabc9525c829ae8a85158919435d6c308e1454be3e6f91d6742dee1bf4542e1a4bd459986fb5d4745632b9)
(k 0xebbba8ab39eab58cc4558615e7530c8f4cd6212f454bd153e5394cdea4b))))))
(b 121
(k 0xe54c433dd2839cb0d0a77b9ca83c545ae5667c141ef39a293a679fe83907778cf7087ba24973fc7bbb526d7)
(b 129
(k 0x126ef13f4fa1a759fe8fb0c3dd86b941ccf121869de7b9cae1)
(k 0x186b341c31dfa83966869be6794ed111f708ff28c4add68aa14e12bc74c358ee5086a9d2b3ad8e509225b93edd0d33a61a7f9fa839ee10d6eb1d4e10ab5926c7385cab9))))
(b 118
(k 0x6c92cf725cc31ecd124cef042c7d627aa3277bcca73f412f4558d177b9fa061dcc9631d15634e5193bde70d)
(b 109
(k 0x4bc479e66ca3e7e9d25187e97ca33cd2e630fd4292136a1aa39e68f8c333cd925cf94554693097c5d4550d0b7ba0e7899e10c8558dd247d2b44cf94651d4bde67b)
(b 115
(k 0x958abbc6b8ea918a31c48f25cef7a92c29c768a962919ae48dd67b145518de97a4699a0a28b153ae420eafd3a5a293)
(k 0xa71ec47db23d8de1eeb1779260eab13d5337999ea350c970e95adea0969f33c6d3cc953792e1984abdc9104fa8d62d909558b3ca725cc629c9749b34fd))))))))⟩,
⟨(b 127
(b 118
(b 144
(k 0x2827bcdc654318ca7c848face7990a7692f451baa39a296a7e989c6599ca94a2a838278750a137094fce938d293c507a1cf4ab)
(b 74
(k 0x466839b5ac29d3147f372f16631ad74504bc7d43629ca668f750d673d)
(k 0x19a8a9eb190b38f90b3d38d214bc90a5e7896c8b20e8689b29cb341c853353a434e3374c314f3d8a87dacd0729cdf38c4d94ea18c6239bf1f315eb45)))
(b 76
(b 117
(k 0x414b94f4fd136f54bd071455ca1a42a0f150a3a8283abf9b55e3220f1f4540f46d29a2876c651555d674a67aeb)
(k 0x94a3e82b94ff38d070eb5094e67a76999164dae52f4541368fd153a4a9724355f4593d4ce0a0435cacd0d27e2a47d2d5ad1b42c9f93e7dc65d6c3))
(b 64
(b 108
(k 0x3348fa8c972329087157e7aa2c2427dc255a8ad119a4bc5443f364e91d8a9172f)
(b 109
(k 0x2768fb1433e8e44844b1536928f2539166fc244794e6fa7a21a0e3cb4423ec5479ca539164d9bf1528e53a2a2258a11ec54d9172f)
(k 0x41ceb5151f22a51a0a68a5e2129f1a52f6699eb32ac518712442131541dd67e94e8f578eb1dc9f4b9365592ac5)))
(b 94
(b 125
(k 0x568550cc325c9f2acaf3344f4851c99ab312cb52449b0562589e1995e55b2c7099a3f43312c6f57c5f0dd0ab7)
(b 97
(k 0xaf92c5f26ccf30cab384ef2d4332e4b7)
(k 0x4db0ccb2cc5c90ab72aca5a8a4dabecd04b4f59a619c6559df150388e5726596672853ae4cb26cb3668759965b9728ecf62a5f0f13749b3ed86669ca42956579c2ed)))
(b 70
(k 0xcd7a98650d7ccf18a1c95e6793e5599a95062c54cb26d86eb1096c45bb3a3275ad625e3b70a8a05b90e12b1bd51d414a33acd10cd62a3b154be7ab9)
(k 0x19b15f86905454cd30dde62828ed71953d411154092e518a32dc33d2ec33bcf48a9466896b457a92ceb))))))
(b 157
(b 118
(b 200
(k 0xe52e533464cb0e558aae65c7c2bdca619e66f89dca511486cf0d0df434f6b5bac86a32062b663e4b65a22f5)
(k 0x7bd05330b118b7399916499fa759bf2132c21a23172a0a3e773f736498a09278b062bccc3a0e6d215add719336769fa659621e6b93c63b2f))
(b 115
(b 154
(k 0x96a3299d142264a8f94665cf4d1)
(k 0x465d67b2753d24c7704f6e693658ee75c0c4246f9e8714652f49962688a2a2c9d3ac5de8b0d344f6b906b9ed624a8ee5c9e245b3605d2595476926710accb4f53b33))
(b 109
(b 125
(k 0x10d57955250a2c35be4fa064b9e663)
(b 188
(k 0x27af7335253950f)
(k 0xa2bdd334851921a7bb7c21af7a2a3ec5a269fad692aae87a668ecec507367c8b9d064210d89b4d67485573d56b24e8a092945a6498f76757d73242aba4a5ce3a631bc92bd67b09)))
(b 121
(k 0xcb4fbc49d4c4b72d4212b34f926274935ab5c12e6f4bc96514af364ed4bcc6b1119a2a0e71962f5)
(k 0x18c4f831ac53a379261bafd364f52cc8513d84b5ce55796acb07aac5460f558a321d8da7b35c7aa4c4f1dc4b0973f5e658897505334653d7a9ae6357a5ec5)))))
(b 137
(b 118
(b 196
(k 0x24a78cc5433f441d25b9a3b0d47ccb55c658eea2c545a9fa5799661baca28ef8face94a4af5)
(b 200
(k 0x3be22b10cb58c7d575cc3dbac6f9eeabc548f9def50df8a916579de619ea839970d)
(k 0x4cc70a2a31a1b0b3ac8492aa7916a1a3e7e96275a828ec84cb15950e4a788cdccc32d2631cb5438a8e5455375653f41d1f5454723ecb8e9df2f)))
(b 115
(b 76
(k 0x21a8b314a711fa2a3a979d47b99e9788acd50d50d4e9704397a8a8fa7a3793d869a2b913a85ad69eac69788682ccce1)
(b 88
(k 0x6ba4a77b44cb21a7aa8292a3a29ccb4967a909454157399c244757278cbc25f09496ce7aa7a1eb3d4bdde25d964849111cef32c25ece7ca7a97cd66715)
(k 0x12f086bd67a67a4a1996b4f5961af152c4cb4bdde709bca7079848667b8aa1599626692a3a65c24a347c7a92e48a6665c552f9e95722b2f3d42c6ee7ad15de9d)))
(b 109
(b 125
(k 0x2843f61a99a5a8f9bea72d4973ccd3)
(k 0xcd3644daaaf33f40c63dbdcef24d1f62c552537ca322a799b26fa267ea3f2f043536f33dda609799bcc7a8c63dbdc4492eef62a4a2ae934b44a4da28a4a70a5ecd539bf09))
(b 121
(k 0x126f184abc6f32c4553ab50f54cd6b629964e83153ef749511204af25c22af5a2a829993197a9c4c68a90a5ecf31ac4e1)
(k 0x7eb746f24cf32d4af12e14ef53bc6f0a77a9de9ea5e829d66b9ec7e9e68488aa5d1f1ed417a98d5ec5)))))
(b 167
(b 109
(b 117
(b 64
(k 0xe2a733c673645793e53a3cdf14779a6c55d9a8911f79a6e96a1a97)
(k 0x8acbf36335141c8fa449073d133cd88ca6d679ea5e8e9bca391d4b93e25c859f877d1519ab92f4f5051143b3bca74d9ec9ea425389e23a7e22b213d632ab83bc14f599947455de93))
(b 97
(k 0x13151e32cf25ce53bc7127c5999e6f9ae72b6428f0d679e2689ae26f0d3bc716f91d4649333dca79)
(k 0x344a7334a126c68a1a66a52a3b3cf712631c93868f6379868eb7c4f59a7093a388473d94e30d26d70de3d9de8e9261626f24d9a137454bd3d4758ee5)))
(b 121
(b 200
(k 0x79b2cd90c76293a459da4bc349329d5f13372a7a319ef152ce3792651cc64f66676b5c86a329da2277851c4e6218e52f5)
(b 151
(k 0x4f4b1232445194866694ac69ec141971999a8294bd52f)
(b 123
(k 0x9ec351d22d0357d194bc97384a723290a66379268ebc490926ababe9ec149ba2692a82f5)
(k 0x92cf521434ef4bc2767a37a3299a5e2bcb1319c212f81b5d1929d0d4cd275114797ac67cae62ccc5434a79e9df37))))
(b 115
(b 129
(k 0x8f0714fa06759ea9d1d4130cc1c4cf4e92c75a067b07751b843a8aa658e20dacb819c23fc714fcc544d0d4de6693)
(b 117
(k 0x758ee86a5c892c4a30eb9e9626f3bc2c5e6448f51dd2e67a2a4d91e4b0f3539627b0f536a0a7c9d6ab89e3c596239de46c753fd374354e93)
(k 0x10d3c4933449f3cccf4dd132ac47ceb33cdf7f855ba4af8684e9267926c4b385e2a3)))
(b 118
(b 117
(k 0x5155e2dac4631469b9268692e7721ab5a32286af25e7a909beeb051e628fd15624b88dcf52118d4775a5ef3)
(k 0x37c14e79a3f4524c26d8f9ead68c95eeb5ab95132ac0af9ebadca26d312bd113d5e66f9fa53b44f1))
(k 0x27d8ab137cd12d47a868aacd944c28d56d726277b959678823c97318f649bcc1ee32498f31bc6324e8a7791f4a5119ebd58aaf2dc15e86b3d6ae1)))))
(b 117
(b 187
(b 118
(k 0x2af1f3dcf341d0d0429ee8a8ea5e909deb124c49a9e839de8faae9ec5424e32464f74368a77bd466e32b587edd4a7394cb435439ea42eb)
(b 64
(k 0x2c4ef3d49325c11ef73b4976e9a2728195628f28c9325c9f799e2af09ec55ee72a5e7f9b21ff3b79ae42c511789b22e49528ced25dee415e6cd)
(b 88
(k 0x25cf54650537d33172868ee72996a30f57794e79b452f0f59ea4297a668f90d1c44732ca76199b15)
(k 0x22b3325c28cee589a2f5334518af2e4d17a9334f495232b93ae2a9784cdba6692cef589bc3d5621e6a72c45156253bd5435792a22a9735ca76183d666f33f46fc34e911f6e876829eaf7395727b))))
(b 103
k0
(b 177
(b 118
(k 0x13578b0cdd41d0d444e51578c9ca77b7c1d68f9c5867299a77ba4aba665c9fa86a3e8ca7a46545485d6465eaf3)
(k 0x13eb16e9b2a325cfd50d0d058bcd153792e49b348684761b4349b368c8de77878c54b19989e9c4cb504ef7ab0c37de26c8c618c7b47513799fab9))
(b 118
(k 0x3fcf1086ae4e29a922f73ac485729ba1afd1ba5c94e61ba49092631945485628c9314851f30dd6085a2a7b1f7aa5ef3)
(b 109
(k 0x4543752f7ba3e7e84bcede66798ce903d6c6f333d434554697a4c1bd3e86a864a51f475d26787ac7d1d4bde67b)
(k 0x74ac5ba06377ac5e667a86a325c6c85aac49f3794e678664b9261eea333d2f3b49329c9731b344cd261270d47cf13a4f73bcea0d7af92cf31dd2e11f51a7a4b21a933bdeac3))))))
(b 177
(b 97
(k 0x3a56a81b3479374b7254d72e45cb7c1e6b135ceb65972d909bba4f38c838bc61a37cd7778f13cd96c3)
(k 0x24dae24dd6369624f9e6c310372890bad1f6e9ea689faa19861badf394f386b1ce122a869ea838f579a0acd19a6b9b28f9fa6888cb1dbeb9))
(b 121
(k 0x17283a06d70b199a329eabf0d0ef839ee9e97315414f3)
(k 0x15eef24ce52dccf274434e567b84dd1d66e93e68b0c2c5ca7ea2a7a9ba29cf3364dd8386ea9ca2a7ae522ccb75b1c6f94e7290d29d07394d71c83cb94d133cd7a193eb9)))))))),
(b 83
(b 177
(b 179
(k 0x54cf5390b9d656d9ea767cac69ca16831638cb6d450c2a090a3c95ac91ca25d3ba0a1aaea4b27)
(b 167
(k 0x9ee53bd43116b9ac277a32a2cc55d50454e6665a32f5)
(b 185
(k 0xa0b24a0a32a7a8ab1ace292a7566e731053a1e7a106a732ea6f51dea2a82aeac2b389ebe4efb19b61f2a734cbd15acb36ea73915d8c932539da9d9ca127634ee8327)
(k 0x54d3338d3d4952d4c4b5155929927ac3ced07ca0cad609925e9b69895629dc739))))
(b 169
(b 99
(k 0x41cec8b4e5194ccad32d2738d753bcfd1f2569ee719df3147c13b27e3516659fb5d11f36dc72542d07)
(k 0x13156bf50b4ad47334e3494424b5a8a7641842506854ed5a9389e1533190f093ed1949d07494a35bb94a48f70db2095b29a896e878aecad4552d3b51d3384a4acf))
(b 185
(b 141
(k 0x4bd9f09465255bcfb1174909296a129da923e5474b54952d5d4953b31c7c47e120d4ad3269305125adb061063790f2f4eea225f0f968992b6933928e51d5197a62099a8c3e7727)
(b 123
(k 0x25b0f)
(k 0x915453b41cc91b4fb2f5473f5253048520e4c64a42a6604f49d4abd7b91a609de24a2d4b50941d4ecd097d651f989194bcc1495fa494cb03793d2718e8292a64d35e86d2f51f4bc20e4a8fcc54ee3)))
(b 137
(k 0xf796af5170a0be63e82a4ee508fa657a9395a6dd1c829f6b6abaa4a5e24f2f47d49a38cb244bd29eab251738b9a67e92547cfd659b68ca4e0837ba5f170ad97c951f3e52225f2547d4f31)
(b 165
(k 0x119a8c9d17495314b43364ef751c87a32a1a568ba4b55)
(k 0x29e2e93a4b313ecc933d1f3045464a7d8a8c964e82a2e64a1224ea351d494b4a3a33093366213b60bec42676969922798355524849065189e93d1e3ee5))))))
(b 72
(b 132
(b 88
(k 0x32d0d29c9ca8299c9445d2918a92c7d07b9838c7d67425297aa733d08fcc59699a8e838a74c4774e64b2f)
(k 0x9e89f2bcc6828661f8ee638ae20a9522c92a329f47cf6bb0875392a55a0e4fadc2831f3188b4e5074ce32b1ad60e3093fd253d5074e42464a3bc7e7a99))
(b 167
(b 123
(k 0x12f51c6590a9495b3150d2b15a89a66a3a5277a970d)
(b 117
(k 0x1732d68ba3e89c14ef1971913f98a3f4513147e82a3a7e77ace86a363132b46cf56352daecf429e3f2f)
(k 0x2651b1f289abaa7214ad097958539d4b552e6281a5e27e9f244a72d63e4cd3b505474ae0ae5)))
(b 118
(k 0x9ca5c4e4c35283bab52e488f947cad41d32c522c9696a2d65292907495fe8d9828f885a1c8b47cc1278988b49125c853d438a650d063a2a2e7ea7)
(b 188
(k 0x3fd073052b11967ca4e3060ce59f1309faac97294713059e71838e73795393e5ac9429dc662c7c678c61aabe459ea1c6cb13955b3cf53167e8f89e7b)
(k 0xddb2a7c9134c4c5fe4fe3ec530d0522c21b2955932389054fc994c5fecf)))))
(b 215
(b 99
(b 61
(k 0x4fccf3051f374ff4a4fd0b5429fe5199b3125276aaa51c1d0d08baea266093f58d493f55547d270ab499327c90edb6e9867294684c6cbd)
(b 28
(k 0x264772b4a92125e9528f20c38d969320e2d8c77c96e6d86d9b5555253b4bce34259687)
(b 50
(k 0x634094a4593c792ec7731c4bd072dac6939a66d99626516872b45a8e241a4e199563b98257845a1c771e5b693)
(k 0x116a924ca523caf2641c4814591e3e8ea609524f07122c5316e7e6389e93a1244d394351b49dda33ce34c5b6870ff6e88dc24bd7195e8398283))))
(b 111
(b 92
(k 0x2bc9512d718899f481256828f93c97037c9d9eb71921fe4ac9d9e2ca364b98612a9709f1f719843fd9e2e92a85)
(k 0x1fecf2bd5d46c97a268fa36ef042bfd562f96e419c64f849dfeab47b2c7fa264b9469da3e71bdc27ca5256821269f2548b28cc224e8323c7722d6ee5))
(b 123
(k 0x1832783a62a31ed493b4db2152d0a0c9ce58cca50909dc660a7e8a9c24db2152998a5610b51cfd4193bfc3e9fe608cb4c5094292a07d4991ecb3dcc126423d9642c9d4713)
(b 141
(k 0x45a7ca32049525c932144c92e4fa5e3c96a0c29751b2cc70836392ead1054ba4e4a992b7)
(k 0x8b4cccb3bc40d925b99a6996a15b193cc1ce30972b5924f96a61982304dd5ba1a69bf4306366686da64b725c7903a8dab592619a685)))))
(b 61
(b 237
(b 189
(k 0x14b83b24c30e33ca06619ba7ba44297075aa3e7b9ba64986c50f76ea128fa06a71ee83a1a84a2ecf)
(k 0x7ea8e72cb4979ba719ca95c5c254a338cc129dca7e9ff1f084c5cf747d3f95a4e7ec34305caa89c6649fb290f596a5694a1a0c981cfcff3dd0d93c1c49cff3051f53a124b97a719871b))
(b 188
k0
(b 226
(b 189
(k 0x1f31f40d1333c3dccf8ba3e89d247c95a45b1c19f1983aa662a4e11ec965bb48c94e8999e8398681b6c315caa9a8a428cf65a325395a2a72b5151f4651709)
(b 201
(k 0x849b689c1433e1a89cacfd41d0310f82cb425d9281a125aca47783c984b722dca60a1b1f16381a968f886bfa1676a26869b727)
(b 165
(k 0xf75ea53395550d36d19226ae9b686a1727504ed)
(k 0x5ec4c8ba1611f49932bd4268286b945ebf432e1a6399e94a82899b693a1613e72b350947d295e9fb5d0f7554ff9684299e82c4c19ef9aea270d3fe567e913938649eea5af65351))))
(b 189
(k 0x11f39d2d44ce35fd1b2268f95b4908356a3ea3b1c47e8e8dbb5271136594e8ca3e56a06db0cf8ba1a127055694e27b5d0e58fd05457c8ad1059f9065aa4ca72659709)
(b 184
(k 0x8dafe51adcad3b44fd4741d325694edb)
(k 0x16e89d1cf546d194350b13f51e12899fa4251352e0b2b0c58294e7ea3272a36aacb45053f3e50d7284f5f2a09dd7b3d636859fa122b74ac67214792b4db2f5454b68f1f))))))
(b 50
(b 237
(b 84
(k 0x5057a4f28c972b42b1563c95a5a89f311254ed293950d6799a61a628f9ba64982851096797a5db4c1764d318ea3c9ce0f27147cff38cab49982a7)
(b 99
(k 0x63a1c6702da1cda6390a5ea95272ecdb1dc10a632790e928ce3aa64c132cad11f2d9b682a4e20af7434e349caf389565a98293)
(b 117
(k 0x14107b264932b61aa5cad074c5454cd2f1c6849eeaea966496a262e33fe5f17067a973b7f9eea0a0e6496b1915e15ee33fcada59261064c9272bae94612ea52bc5e92233a66831f)
(k 0x20c9919c792ec1fecf1c4cd488f233891264935694b310cf504e524a67aa2bd4c93c5e97651b4c13d325d90e579b61bc93569826994a5e92924a5d94a4cbfd314245293292c359e85))))
(b 184
(k 0x15d555632b467bb41c693266c624d16bd34c3fd324996adb)
(b 84
(k 0x1459d8f243bbc2f54aa4992633b4db1bc95a92a2a825397a769336da3e93)
(k 0x2fc830c54b94e429060c6975ea76a5244db32c23e852d9ea658ce990a329c94a3ebd4cced2d92b6d8b1c1495d24ed36d3b5159683a4cad))))
(b 184
(b 132
(k 0x1192ec56a26a3a0ea929ccb038b3e1a9306f89a0e1f8c63890e99)
(k 0x2bb07505691e4ad51d0b22c949927fcec438863155a1fec565bb419ccb4996e2191616e832648b294e34fcc6132c942ce305bd8d327bc4cdebd))
(b 185
(k 0x12331185070fd76adcd30f2519da849066da9c5261a76a5ab18ab254a9265b65a90d41612cf14a479164c8cf49887904a53194ebd)
(b 189
(k 0x9fc150d15395c24b553cff52d4542c5261695aa614ec736c839ca8a14ef954d453b67f130a733d16338ff4253f44d4b48889d453f52e0f19)
(k 0x1b6a8a33054350b18a27f055168e53c4c83a860a589c2d3b4fce350672829fea39fb2d05ed54db4fc5399f0589a7684a867e89cd4d1351ccf5149dcfc20ac529ebaa2c261b2b)))))))))⟩⟩⟩,
⟨⟨⟨(b 200
(b 121
(b 169
(k 0x88b8c26f1b4a5515389b5a59e545ae9da8e5c51333c9b72c245a90a88ad267894b3d114cd474d9164385cad46325c872cc5f92e43b3daee941cfb)
(b 189
(k 0x9b35df696a26839c6d90637d829cc689a6b71719c257a5268a671139471aae45936679ae1de4db8e6676a8f0904fb2db257a0e222873959e4998653894dc499c25af03)
(b 171
k0
(b 129
(b 167
(k 0x20696c742072194a26a0d7d1b4cd3713f4856db8b3a819ca7fab64fe3676a2699a6f43)
(b 163
(k 0x9bc851b26a9ba7296abf130bd9692651a6a57a5e41ee329)
(k 0x44cff33d2950d1b39425b5525e368e81c5b34312e5993f2d89ba5070c603850b71949f649d7d534fe4299a5e4fa0e95883a5371067ca507576e3435463a2cd3725d6154418eba51aaea8d0e26f7)))
(k 0x5ea066c99e9dc4d1b)))))
(b 115
(b 129
(b 163
(k 0x4c5269bc8454557a1a62969971325eb4aaeafaba32f374b55fb1898b651325cbd24ee31f)
(b 159
(k 0x4dd354b52b0933cc6c3ed72a69c2b8a7e1366f1f)
(b 167
(k 0x23b1f05d8f9ef3754d5d4fd1316f9aa7f0d08f8dabaab9b298931575ff43)
(k 0x4b51346d0d17164d433154d0e357922a198a8f2e5fe2a2bd21c54517335c5f71f26ea18fb5c45c6deaba3e3e544912f626f7))))
(b 137
(k 0x65c24ff46ce13ec4ce130d51cf74e4bd033cd54ea192267a8e21d960f6b94fd4112d133eca724d7b1f)
(k 0x4c44c54617afb316362635732cbd7fb650d0b3898b386ba44b9f68685d51d11435fa67a62d1)))
(b 109
(b 143
(k 0x23ae72530d2cd213f42158a779a2399671f)
(b 159
(k 0x12e77a428fd35033ec6f12e8f9b297b9c47d7a679a27d98b2d097949a267a570d)
(b 167
(k 0x26d1f364e339d031cd372cd31314f73442d4cf70a6e7b87bcdc895e9664f9b2d7)
(k 0xff314e33950744ccf14322694af5516b9cb0313e12d7da26d75e90257896c86621aed333d1da1bdca89ee5f8ff2bd436798a6893e226e11ec933bc1bc861589e2eafc2ea6ee75ec7d0d))))
(b 112
(b 129
(b 163
(k 0x5a92a6892f1f4752104383ac62da4298a2447ec684a528da43371464b8a7aaf1f4c529484a34750a73)
(k 0x1d30d10ccf043b3c8615abc6716c7315a44d37338f631a1a748e92d92639a5c4851f44d7a2d92efb))
(k 0x206558fbed7a67a6286b44ff29c9b0ad6784dd2ecf1213aaf4c58f821b861ae5))
(k 0x47caf2f4d1314933950d25c96a3e6c9ee7e9a20438fabd7a86a06e733c1ca5aa8d9e15a3389ed738ce51ee899f67e89ba7ea6bdcfb26f036ba5c3ecc61e47b24dc63e9caaf5ea1ae1)))))
(b 188
(b 115
(b 129
(b 88
(k 0x2f4711719099c7b25c8f1e2238ce4b83ea3c971796c23ef140d7a7e9fea39f61f51e4f)
(k 0x1dc970cc8f086458e62791e870be1f4cd3f8964392e4788b25c8f33aa4718e667a563f8ee29c47d1e7fa4a818d48e99e3394f714fcb67b))
(b 149
(k 0xf6b313e3c9fa4896e5094e45da5110af8f93e3ca227e92224c7b59d1c2db2c9b8679f448d1fcbaa2e31dcde19c8b3da561447d2cccd548378da3e93d26bd)
(k 0x14733cd93ec33da26291259926a1bfd3733428e65a83093dc2889aa1947111e4fb989474945d19cd925ccb26ea68f27da46a38fb53523a8af63ee3)))
(b 121
(b 149
(k 0x5454f694eca8a628ec0d07242898aa91a5628f214ae128386bcdd075ce3af70a7b495e13337b8d7aa38bd2bc8183c444b4fa5495e41d0e4998acf)
(b 189
(k 0xa6c94af2d4ff4d53b3ec838a9bfc8527d1324ee25ca86545f685b647d837b648729c7524ca97195e72c4428db27d926a3a9f03)
(k 0xe66324c6f40bdd0311d33e06839ca2e2cf24c43c75ee7f895d4d6f58d5b39d334dd4784b5d11)))
(b 123
k0
(b 109
(k 0x126d33ecf13dc970fd73a1269b64e511f4990284a3a484811bd2d475f67885450b3190cb722dcebd)
(k 0x13d5ee3314d1071abd7ad73944455e6c89734d371fc8b27c93364ad07f7d9023a9161ec6f57926e35e96ee7)))))
(b 180
(b 112
(b 149
(k 0x3342bd0a538e61095392ecd54d9e33b5c545268f8fe33a6e2e4631fd1f24ebebd14f81ab49b)
(b 129
(k 0x9b84d1d4315b3515fb9adf1f53d3f15f13cc64291e498ce33c852d84721c6f56d84218964790e498c6214b6158a9cad1f33a2425d1f214b656972bfadeb384bbfcf7af9cc47ebe94aa737)
(k 0xad33cb9314cd2367fa1a66ba41757a869d28199e9ba62e5)))
(b 136
(b 129
(k 0x25d9caa97f38ccf2b66a5fd3759e7f532527fa3a819434fe135b47c6789e5692645d3c495fea19ee9b8cd33cfb15a6f18c939a8add1e135f)
(k 0x29f2567986ff425033ece5109669a261c34bd29e67ac672926958c5b8ce540d373eebf1f071ae57a67a6eb8a5a86986fd))
(b 148
(k 0x4a5d2d738d17394a997262c24ad40cbd0935cbf45e9b26ba9e7ea06749cb1f)
(b 121
(b 88
(k 0x10351a14354fdae5b0476ba2cb32f4b896a718d267084af5e298a4a678a71035e93e619f4a7aa6afad5ae4f)
(b 64
(k 0x1313c4b94cd7338d67545371369299e4d50951d376b97b5f109afae20fa4f4fd7128de2408d933e6214e67c261b53)
(k 0x5cdcd6753c0695ebc4664d9ae26ccf434893c4b753116199ae870a8cd6e6aa8f1a7ace9b878a144f2f4672dc2149e87a9a564b)))
(k 0x24e3ebd364fd56c870c533cbd19ca1a9a3e719ae0f1199175335d0e3148754c7716c8b23c67258d722ca723cc52cc1e3539599c23d663c47d2e57a5393d26c3)))))
(b 208
(b 194
(b 143
(k 0x1731345d0710d669865fc94ad12e669871b)
(k 0x91c1daf0310d68a6efd45d1146c4c52546dae68bec6790d8897a7e9f6e3098a6ed7819c6888b1b5ce3678cd4c4b9445b31325698838d7a67ae57192a2232cc53ece50b740b344cd72cf2fe46f7))
(b 186
(b 167
(k 0x86b3cd138c16eb6989468e95f788b54cd4725ccf32d3b86a22cd14245a8665abeb8a6209e9316ca132ee6c3)
(k 0x22f553f58b5854b3dc5cebe989ee78a231359c659c25f8cf4c507554d13fd3b3c4f766878ced735c58735))
(b 178
(k 0x505437fc9438ebe2d99735065b8d519ac353b16ea08b72f4cf9d916116cd16ca12de6af119e6899a719961076cc4cff2d430c5665b8cbfb891140e8e38cc340d1141df731)
(b 190
(k 0x1c6a34dcc5832dc65bb995a1de618de5f9730952f2ea7cc4930cb37a22519f6284cb22c4b2a487619265fbc41094db8cb522ce53c53b66a2228f09445253a5867d97f0d)
(k 0x30d373b9fb1b1ae709ce5f9f666c94849fa619eea1a26a7857b345ce7e9ab0de25fc8c5c84d5c77151ced44cf1394fb6697e33d134d53708fcb8ee50b8d8731)))))
(b 168
(b 100
(k 0x18a6bb0ccf26a9cabe3c53547ce98ed6d33)
(b 76
(k 0x3163f1d2e5393456333c4b56f8fabe9daa271ace98a66a7a1a2f6724e51f48ce3436c614178c7d1b4e5174950d40eb6c3)
(k 0xbd25c33cde71a72d88cf2f48799b0c38ccfa0a72d89ce43a9ecd02e57aabb9f369c99e5789cb8d3327299b3c67d6d9a63)))
(b 216
(k 0x45d1305eafcb956986689971f024d7ed77497a619b24a4d77ea96888e3394d12bcd750d5f8fcac4b57a20e65972d7364cd3460661a1a3451f7e89b8e71319d174351b205d339)
(k 0x18c674ad3706bb8d865c9ccad0e35e98a7299a99a3aa1))))))),
(b 84
(b 111
(b 58
(k 0x22290b8d2d0655c902990e35cbbc254795cb94eb0f1518ea04a6528c754092ad5)
(k 0x1270a3058b234869218561d8058a5533e4ba773bc930a75c946499ca14eb928c9349c4e5b25a3c4ef519e66e9f2194e34087129d265f1028aa267f94e455ca839f66e842b8cdd7e8852bca3255e24b))
(b 81
(b 58
(k 0x348f251b7c8927c749f6849c646abc8396646ad41325123572d91d67885acfc370ad2b86ad6415de16a6527cf1254af2584f82ca315e51883965022b0b386a5a6e8564ed5)
(k 0xca708ea0b028daa6ca1e4e432041524c2bd1a2bcba5a8e30850229d265f20c730ef579b24a9e2519ca2bcef1c5662047728c8327c8713e438ca190874f957328ea348ddaa4b))
(b 71
(k 0x204fb3c446dfa7f83c97c871cc5b6f96674ae42d5027993e6a96657b8c2e4be218e625a227592621b655a854cb615ae54ee5)
(b 61
(k 0xf72cce32bcb9424f301954eb9849ee889ba59922e512a59896a2ad6518224b64a9664b3adca77b543c90651a22469224a93e579aa46c7d2349512d4ed9)
(k 0x539565add03ccb572599467d95e43b7c3f5115a95ee34242354e3cc93204e35c91137ce516c8d51b64d5)))))
(b 104
(b 66
(b 88
(k 0x242e33a4d924286b14d1096e5090b14e5366ce849a2a7)
(b 79
(k 0x4b72ad40baf72cc96779ca5c9b2e3)
(k 0x3dc215ba5a9e67b9665c9de693950d0b56e98a729d26893e0e59ca42333bc4b799d42e4561c6b53a4f3364a72425399642b743a4f37299690b44661e65ab950d374953649697)))
(b 74
(k 0xe903d4b90a398965c9664fb7509046a154e25a53ba48d3cd2e4fb44fb1c4e30e938822546e942b143151a4b90a25922409363c93e3151123485131158e6ef06625b9546d9)
(b 82
(b 50
(k 0x444e2399a2a33a4dd1b23890ab910a689e6749726e839ccdcab527284a5a3a9e2a7039a156a449467494e1467324ce2c5)
(k 0x3bc398736893e05271224a76292c33111289a24f8144e2d91a48d6297243))
(k 0x485637cb144e7138c5d024dd34458e5697a8a239d69097c130794b936448d208ed9214977783658a53a149b254729ba6884e971749673))))
(b 74
(b 92
(b 109
(k 0x14e42b64d120cdf0ac0862da5dba2f4853a53f29d0940cdc2129720423384090541328906158b611584a5c66732729398a19bc410a1d28853c24662b9272d9065d)
(b 99
(k 0x484510ac074a22e8dcd116c23e5b394fd455393c52e348cc194d14b95e788789ba972d9024b)
(k 0xaf25c218ae6898a17466214c525c5412f2d10e4ebd9f29084bb14dd3467afd0bd409be6e9a2629f2ada560816aaf4c525e4ef1)))
(b 60
(b 99
(k 0x1e662c24d13fc87234d51e299aae1a339c1a8a12ef13464e77cb4938ea4392e8aa721e27fa5c7523636dd0a2c25ca388c50e5a2aa695c25394ba4f0d)
(k 0x21a9b24e4b9de97a72c5234d10c57297a4f9364391a24e95b7c9b3f4bd1851127293946c54bbc43c9b22e9e6439d25797a38ce54348d1c5530baef448333dc2b1c48d54c485ef2712186bbd2eb9))
(b 72
(b 91
(b 65
(k 0x1367094e3b10c908566aa8a333bc29da26e946579c64b)
(k 0x14572bac78a2a75a1a330748ad6b2b8d2308ba708ce0d12299c2095c3a5386ad14b93bc953f4a7199e42e5c63fd0d38d8a89896369f6429466e9a251))
(b 81
(k 0x1575c95e570e22e90e0a2575782cacca74087428de21950d3f55e539b24b)
(k 0x1b295204832cc4d92a628f22894e6728c4193640857bc459a55aa1454e5d0b915e7a0982ba243a438b3254fd38cd929c9671)))
(b 52
(k 0x1de2a90a21bf415ea98ae72abab6f1)
(k 0x7e9725e97459972810b91a48d3397a26ce53449f2f42bdaa869ca7791ac52e8ec969021d6710ac859ea66709464390c224ba469665197a6aa16788adc9dd633)))))
(b 144
(b 88
(k 0x12169c4f3d0cc0cc0f0753da7aa6aba4e9c99c830b7c6cd19e92549c1d98a7da1219c66aea9a425f11b424e3b7aeea98396126e98a7dc6471454e354d27ab8f146cc54fcfb38e7247)
(b 72
(b 196
(k 0x762fdbc27087749fa6fa0e8a8d57188ba3681e4d9f72ce43cda26f9ba4a49b3f50721daa718e35705d5c8264a9022392121290a5c8138c5d395b31390d1c4c5395092badf67)
(k 0x1ca812af07392ce14e57d945d20410257ad90ed5c1d152125a9ca9e8582e5ca53ce6b6cda4221ab929c9521d1928c2552e2e90e51b568a33))
(k 0xceb6438da98956139021dce59b21a6aa7251c9c394e2559394385c97413204ce11b7498b395bc388da0e32d09d72719564350284d9c8f3d)))
(b 164
(b 88
(k 0x2e50a5e8b6e9042cb5095c97a5992adf3cc43572255ee8c91a6582ec34f1424e93454ec5090bccf72f57265890d9d02e3)
(k 0xb510ec51b49b28caf2ccd10939de972acbd5c93919cdf12cd15396c2f44321c5590a59d7a9091c3b0bd2e99d7225886aac19d565ea4225b8cf13a50283))
(b 174
(b 66
(k 0x6e92e398cc69097374d5198ba951b483077c353db292a4491a21906b904b3bc3b39a041d2952f48138c8d37ece93)
(b 72
(b 34
(b 91
(k 0x13d12d7b8e22e9ca74a3221ae44b05161a9095466052c5258cb4e52b9ea5427a956a894955374365a24d3d848ab34636a7)
(k 0x1666c97496579de952e48324c15ee54a94e2733d24d72710d2538ba4097251853d9d26ab))
(k 0x1be53902259aa850f2538762298a77a7a2c89640a5caf3646d1724a81f4f2b92552e12d3d464ef4d50a571c45d))
(k 0x2cab90df3c8ba4c8da126bd3649709cab1c419538ae5b10c17af1238862d8b22430910cab1934e65e93a7a1ef9360d7759ec624e42475ca0c95)))
(b 184
(b 60
(k 0x5eb14af09762821dee97235be3095e24c995e95638ae4d523686857bc4d9968876a91b2246d25a753547d6e8e2a7)
(k 0x71a04562183a0bd3492edd0bd78a042a10a6585481485265f21c5e8bd3f4d937d029086ca42475ca0c57))
(b 109
(k 0x11b0ac679ed8d0b24c21d4e236df19cc529ea60e8bdcbc0919d265b0239552e13d72a1d562e8830ccce7086c97470902799d27124c4f40e394f73ecf33c4e938caa9713d72a32ab139cc99)
(b 99
(k 0x6711c333550b0742b0ec9915612c3b204930ccce04878854932acf309724ecf0d2048e46c97354e5175452044367a68aacd9139cc3aa1a49a7ea98a9b74e53ccf124e365b)
(k 0x544dd0ab398ceadaa6e337cb30ce49862a7a272ac2bc976898a0e52e956276ac34e64ca545b04bb14aa9884295e4b956732652a10639b54af2f502f1))))))))))⟩,
⟨(b 136
(b 111
(b 104
(k 0x14e259ca7706bcb5ee689ba7299c2272d3ece57b9bc25af7909ca242f74cce5379bab91ee7c8a2bdc5f0ec6f909165388b3bc3decf2129c8e72a4c7f)
(b 184
(k 0xdeb92bca71727e9ae53a0453838d4e4bb1a640ca51b549778837a64d510d7253adc081aadaa5d40a5a46546348205e283a5ad53dcae09878a04d729c968b)
(b 194
(b 109
(k 0x25c611e23791219adc9315197ac637c4e21a0ce3264239ee2dcfb46cae71aa2539268b)
(k 0xdd09dbece2539cad7444d50e353a227d96e68a36fd0f7518d25792e4087ca4c8b1bca3718a325291a568146daaf1))
(b 84
(b 88
(k 0x11daf453c45746521)
(k 0x212d747c35ca72e8be349bab93c438e428f8ca538e378823abdae811be8c9ae90a8c2cc853c4af4cd026b93b485334ad575c95c3c50a35cfb2ccf1424e5578df3c52b485464b))
(k 0x8541bf4a71fc4b17c9524c20e42498de8cbc457eae9583de435f284976b853b5485264b77e841cbd194cde277)))))
(b 123
(k 0x1ae8b3fce3345272c42c5466a91ab72cc51a5e839da21a774e4b141cd935cd144d2737c484b71cda297bf65a090a5ce75f2dc485ee72ac41e4652e94611d264b50d2ba2e12b9)
(b 84
k0
(b 125
(b 109
(k 0x16a53a4e5b8eefd25c3ed09aca4a86a32df145429061cca71e4672167220e4e20c73224b710978a627ea14a73bb54b1)
(k 0x4e4a219a9c46e1a0deb11ddfa096a784a347528c175461dc4e476870cd4ed5))
(k 0x7353a245f284952e4285722f8965b94677)))))
(b 127
(b 82
(b 146
(k 0xeb0869e67f92a5b938af92c832845b49cee0320e906afcf55349dd6c52041d9422da32199d6b92d48b)
(b 125
(b 109
(k 0x2cb7c8f10c5b1746f91a077054e51941ceb3c956a149c2b8765b8863494e11c0333943e7a3b3ace685)
(k 0x439c906abb142acde21adc157391d90a759969513d4b9060af3950a562d96e772d413d4b9cd0d23d8a0667323c3712c775b906a7))
(b 97
(k 0x32c65825c9673628ba3092240c14b70857896e418b677019adcb29c92a1bc831cd96eb0832186647a4e2d95642ae48b)
(k 0x2acc5414eb2dc9b32c1ded69e88c9c49b1a5775c9024309396d760e6ab1754e1cdd63b8a28cd3d05d55a9d274bc1d89638a5438a124ba469783b0cc43509dd8a10c7323cab0ee9396d7289))))
(b 70
(b 109
(b 196
(k 0x2dd672f4ed010d0a83286ce4c9da7716eb7ac687c14b1c54eb015a0c3b10cc52657a236ab21507285634c5a2264a11ce2b39)
(b 208
(k 0x44a0b67087a728522476b73b5213ac13b4a9e4b59f8d24da840aabd2867276a1e33a4283)
(k 0x97d9d45094c1e8abba1676a324ca5f1515b5ba5e41af64ca3250ce45b9da9c9d682ac61cca1979673ac8ca5e399325b8e9a2c546f9d62156e399473919e0c1d6a1a2a1621ab639a6682a5f6b)))
(b 89
(k 0xe5215113ac0ef0d4b8439c946558515da334f5d6988258869ea5c991dcef8ab15050334f62a7582b2043c53f40bad115088682876232f14fd112acc53f4b6bd)
(b 79
(k 0x11528cf133cb50eb7290a788ca0cc99284f14151555946bd)
(k 0x1c4b72f49713d4694687a96a9b1412e75214b71557a469366785b4e4a3454ed04b96d7397a72273939ea2a5bbf41159e8ac439cbad8a77))))
(k 0x2f45e8ee12d16fd1121d91f45ae4a30a36289894ec522c812ec965cc143dcbb4a9160f751a145b22c81265721dccb41cb3081719babd09539b149715)))
(b 109
(b 88
(b 157
(k 0x37e72713f4af163093cc7596a5590a4b88d1e4976fb446fa3290a4a49d25485ee83932728e5465d6bd)
(b 167
(k 0x242c522c19f0d95aae90c14eb4652f0c58285d8aa8a97a4245962b2bbcd1)
(b 187
(k 0x972fa1b15464a33949929cb109729dbe57b441f532538f2bd08cd5cbe4596299a56b18bd3460a1a3612267205d5e9136317ced4be4ef3)
(k 0x74ad4dd1213750abd185171e4a750ccf01e56ab12ea0e75a769c8e649e5ef31317ba3e6ea4a6f9fa6884166693a42bd2732f1cde6e309729dba6c8839fadd45cf14946137d035e858e4e9caf5e71b))))
(b 70
(b 157
(k 0x93cb512d92d4613ccfd2bc6c9ee91b7c0ef3daf9630909ccf52f465276f96e4295ed10df2de720e962758b12641db5894b9519a9a42086770eca1264eb9e91913790a165bbdd252664ebd)
(b 151
(k 0x25f094654f4cc85ce55b3ac628764c96e0e8e76b087b15615dd399f9c68dd4c59cee71a0a9ca5a8d932759db3d0a37b9c64caa22dd250838ab295ea64f796a3727)
(k 0x11b4cb7c25efd49dee728f28f96a22af749c993951b6f82250a8acb5d2c5089968eb1033e913271b5324090abd)))
(b 82
(b 125
(k 0x86c2455494ab214a3374154731848523bcd033a4cf05b968eea7)
(k 0x13d4b48b2c5270d9448ba798860e6d91c483224cf3a54611c7316c7da66774144f60aef848508862d9ddda03cbcd6a6c9d24710d62c5))
(k 0x9910942a428b22a2d84b9b277414b53997a749e61d932c5))))
(b 133
(b 82
(k 0x9ca3674a9cf337c28db253829e8aa99224b4bc3358b2cb506ba26720baa73f4ee51844cf5215146d28a9cc8c1ce7aa2bb5d60fd448d25192ad92d4a12141ccb26c8ba7c9429f58b148b)
(b 88
(b 117
(k 0x4b8da892d4af28cbd1147508ab7d2e3c9b244a540759396d7a1d9d62f5173f4e98aa9c0b5123496a4694e0e52daf48f214eab1)
(k 0x429f6af2ac8129cd11fa484e346dde788da40836bad32728339b45f0794b9171b4b411cf27540d4ebd))
(b 70
(k 0xa311b589a2579facb38cd72acb50a2519021b47720407532eb25ab14baf4225ae518b2368ea46889235624a87eadea2bac0e71548dfa4f9e6955643dd129f9da51a528f97ad73e52ec5)
(k 0x25d5f08332c965e87e8aec54bc5481242628e665ac48b))))
(b 103
(k 0x27ac53abac812547298a81a4c1d73d4e5273f50528d8a679c6870d78aa1250c3b41515424539163792a49b8cfd5e8ee4380ef095392c870897e9424397a71b5d8aef)
(k 0x21496d93986637ac412e0a8f842cb4df20dae84902bd434bb1d21ee9f45cdf2f5ae79a1221ce9224f735c21c968a8de6bb6562c5)))))),
(b 123
(b 174
(b 100
(k 0x2cd3297a7a8f12e7fa7e7ba1a4c9824302b9e8f621a16559826704ab7daa389666094e8b)
(k 0x5b25a9425d665594e992ec5291e36afc3b92a4b95645886a5d033548b529767b0f743467368ab6598a459822668f19c45a5d4e93))
(b 111
(k 0x9b04f5291a55cdc55bfc1032344d1152b8c405263d91124c8f659162a3234852747d3f25d3246850642808f6a56aa5432d4a5f91a808ee25d0309190cee7b2fd32b3)
(b 181
(b 84
(k 0x9526c14596389aaab304354ce60aa423d523dacc99)
(k 0xaf658414f74732c915297654a5414a4ab2d564091a4892e5797e5d9526d3044a8aa3681c51ea9294ce23d967c902b32029fa123b83794a6d1dc8289e3b9eece434772cc953551e9b))
(b 167
(k 0xb346d1d373e4cb14790a6a8f9ea54c3413d1e398ce3d596a715221a932a5367714a5395688a427f93225ea91ed668b)
(k 0x25ca92ac1531f2252a55982254a91c44aaae1a539ff3b1115594e1968724c894b47b4041ed2ee32ccd53fcf552826cdb01354c111199a2ca754cbc47893abd32909562aca726d26ed)))))
(b 137
(b 111
(b 92
(k 0x14388a2e9f9c52346d1329c2233940a669ea943d6822794e59c7c2974344e229b9aa8ba7e1bc6713c9106bcb9de3e95)
(b 84
(k 0x222931bc7b25c1754a51bdc26b1128b2c51a9c91a3e51a2e8d8ded5)
(k 0x12acb1ec971e49129cbb0a72d8939ec571bd965fa3c1dd2e4099617380a36f5484ae26b1f45d134ad15575112bcf6a104ce226d388aa4b98a25e90a86024a91346d1147d4e11316ccc36c8d9693)))
(b 99
(k 0x47c96a627ba6e89a8d0d46c3dce7259425f91f44425dbe88911509973349c548da2a0ea9b9c497334abb099646c974ad1520b335293752d458f88b24d1132cab2a65f09)
(b 105
(k 0x20297265153e4cb0a9454e2468714ca02205968f21248c4265e9ebd5532b94607797d1d52102f7234cb264f6a11274c9ce3d8391c4c15498e8b)
(k 0x4450e91304a32ac7c9233e48d28cc1255422aa8e8a828d832f2948f2ec990ce2b8de439263daad16df0ce52912639325d9568b95e1f2a5284af2a49932e1209786a94994fcf732cbb2be2ac5))))
(b 88
(b 120
(b 99
(k 0xe23aa862a5f2ac2a3038aa128d9b4870199c4be26a6d1c51ea311e3390eed26e2889bcd6067a82fcce36bd)
(k 0x1226d28c790814898a0899ab149148cdaa52649b038b148150abc5458a4d82032f91a36fd36aac2954611f1f4253726f1b48cda40881a228f8a454e461fb4d2abd))
(b 99
(b 174
(b 207
(k 0x2fa84f502da8eea4853d4fd9a9ba4f0346d0d15633b1c28c955e91e6684aa428f334e615e66cbd0548447d5e86d154333)
(k 0x40d474505f4b91e730d29099c910979b99b2d03896d46869339ba427fa3f0904da5e8a9ba0a93c6c358e233ac69098a4a81ad82973348f254e64d52b47d8943537485433f))
(b 111
(k 0x10347c47cee2d8d6aaa5645a8cff13f88a128bb348ba5e8fa7e0cf495464293cdc08daca2ea6a2a0a939eb1b)
(k 0x63ce48f9a6438da639da88911424ff3b51b31ef67949c2acd2809463b4979f8c78d90d47d3784a6c358f28484b284c12544911c5355546669568b)))
(b 111
(k 0x1391115195e4a9025b22c315468d9f655a8450a7e408ee6992a57a34054673ba64545420e31151a3e9b9a645bdc15333ce42a4ad454bd421de42544a32ad2b1464a8cf452051701)
(b 117
(k 0x21a54954811dcbb3dc992bcab28c1dd42559ee4c92a9b0869b4af264e6549ee3b8f50529b4ae2f88f332554315)
(b 135
(k 0xa312a60a8499435150672861a469824e5534ad2180a6c2854a54553808a128e1aa28a8c8ca34dd155251f31d828b)
(k 0x18277294ab28d2719ca89523c87ea554a3f55684860c45468b1095d87228d17609ee469329b))))))
(b 74
(b 179
(b 96
(k 0x16b58d392733d05e8cd464b8ea62982e726c306d697a7a8727a404c526cd54ce5e86aa458d7aad93628c4a96651937014565e8683a5464aaf425d4674a468aa06b312359c368a7b)
(b 100
(k 0x2cc4f49cdf42c42d7b4ba9c552c68589e9b059a3c9b97a4e8b)
(k 0x9fa5ca3145a4a9d0d3045e9368691a4a95e1468f53982bb045a9d46639da3d97b0acf5598504f5269d2b33148d0c73889a4d9163da8c10cf63798e2b95e4da557a99)))
(b 186
(b 100
(k 0x29c18a2b8a92a6751c5526c1c6b284a5e8b2a62fafe2bec6ada7e8a8456a2a74065ea1)
(k 0x1112f48d97a25ad6a70bd3d98a21d4e69aec12eb35e9461172725d8e43899acd455ec2b3da6421ea6bfac691a5e8a8a9c8c9b264a3099d1567154bcd5132389364a9aa51af4f6a1))
(b 111
(k 0x594d9cea72548f2bc26c953d94ea11bd210a79f92149dfe23693a2b45485d231d3f45c7b4f52a99)
(k 0x3054251a2adf0a1549154cb1425532639764792e69a6c2a6369798e22ec74bca1b4a4e9088b39c58f2e9ca5eb3aa62aa7))))
(b 179
(b 60
(k 0x46a94af264438da478ea46a9c8b0f5479425f8f645a6c2f54a5794e438a13d9a65fa5423d4e438515eabd4588b3d97ea3)
(b 84
(k 0x294a11ecbd0c75ea8c5298eb330423e026094e93a16a9)
(k 0x86a94af2a4dd0a944acc8d304112f52eca9508f6284f7234cb5290d28d1e6d14a5490d32d8a2a45d23d361527b2956637c7b05597a1aa939d4295095548bd1cd3212aed438f52a50d28d1ea7)))
(k 0x1333d54d272ec8b09b45956c724665a929794e458a74148b8498e871364a91e17b154c86d25501264d55099609eb3295167b127598565382a6290d48d094bc478be33c5542444a720516a9))))))⟩⟩,
⟨⟨(b 115
(b 76
(b 200
(b 163
(k 0x47cfb)
(b 127
(k 0x3ecfd4243c9164dc6d2d1539aa6e98a5b0d)
(k 0x11b38cfd3fcfb4c414eab5446e374e3434d7474f24d81fe131b446a6871f67f9098d9ae137354b61a518e94b51b47e6e970bd718aec7d3146dfe7ed0c3fe3221b1d46cd784a62769f6b9)))
(b 176
(b 210
(k 0xd55ebecb34244d5da96ac62a2b328c9b35e469dbc428d31a0a5a92a76ff)
(k 0x9dc6c9ba76a1bfd313ec519fa7da4b231237e9634ed23789af39475091ae26edd3c5353ecd7cd89bbfcfb548f1424ff3ed722a28dbc4ff4c68626e8dbc4fb6a951354c5424fb3fcd71e284a8e4741))
(b 208
(k 0x3fd1b3c4a345d09098d9d7d4361231b6767d939a9472b5fca1ace86a7e3ec38cee438d71bdfc3152f6740e6b1d0445f667bc64698a56929c674a2f39)
(k 0xf11239aa7e28cc5344d7354e98fa2f415fd5f050d7af18fa3698a2f39))))
(b 100
(b 111
(k 0x4d53784b8d033f4e923a85ab64c8de276a351d378cbc438d1948e82959726b9668f9e2ff)
(k 0x769b12b788fec53ece335cb718a519ae4d8519b4fe4309b22c6791851e3b5384946246c52249b2b64dc2486ab12556dfe0cef150632ed))
(b 88
(k 0x91dcc6fb545d97146a5a6b2b59d7f071af66a4d51b35d3f4354784acf1d051c8de2819f698a2e9296339051d0dfe5c9da6b8bdd0d39789f65ed4f16c732846722d6b0a37f9f7574e64719)
(b 82
(b 146
k0
(b 208
(k 0x13f1c6c585097c8bbf9af350436125b9175b2fb16b1cac848a10d74ecd19a8777f8d9fe98a574516339)
(k 0x68a6e9d9feaf9b298a5a1631f1579ba5b09c1d15391099fa3296a6281a9685ac651a468e847d42d128c5765698c2503a28ad90e736b)))
(b 70
(b 208
(k 0x1630953c25ca18da765e9da1ff7d424b7929461425bcfe47410a107ac7390b75cd415be6a26b9b286131d)
(b 220
(k 0x3fd3b48d194b53110d634fced4251d11f96a12989da81d1428c8739)
(k 0x508a3a79ae5ec65730ff9a9e225cd18f9475b11f7fa3a86a628dd141cca12dcbe8e84264b5b48d7352c4d9423996f1958e820ce723fd2d4750d445033b45ea9a8ea6e81c7e8b83)))
(k 0x1ff23a7c655b58d2b05f95d4cd1))))))
(b 127
(b 76
(b 111
(k 0x4954154d174b56b58d2b4251f07eca6829b93b495351fa9aa76a5ca47d9e284cdd2d1c878a0509a1c649ba5a83a221073ed02394b51f28cdd94a5745)
(k 0x4dc349ca8a29c79214b333ca38ca5686ae48fae2afa6a969ba2774f57c83a77414d5434b5091234b6127da0e6ed5e328684266296c64175fa83a13294ac6ec7d35083aae528fc368ac5))
(b 100
(k 0x8584ae4ab28cb52cce323254d4147408685abc66129c872955071e50d26d46c50949be82b89e28fa56232f13ed074090947d461cb094d51f5ad0b8ea5abd)
(b 64
(b 111
(b 200
(k 0x72c247da0f1f3f51138d2b1f67eb0640cfd444de8389da049768a6b29)
(k 0x2dd3926aa0a73534b52b1028f9e28ba1251a0e9a9295ae722d64395d6c282fd94a4a4266e9ca5a9a8b590c6f3456e4a4f12cca35ae8719))
(b 117
(k 0xabd151941d5b3741fa83a2632a9c8c8ba1a83a8c11d7da1d568f92ed12fe28d0dad996bdaae4b5418c92d4a51f4c51b4dc4a5cb0da2c241fb458ca3686a3eed)
(k 0x1468f2ac4b60e9c91d4e519558f26792e659b2b73b4516528c946748495568ca9da26ca72b9)))
(b 70
(b 208
(k 0x135474cb5153915b84a72b7)
(b 220
(k 0x506128ca3a9ca84cb096d14669c91f56d4146d1948cf143486b7)
(k 0x28d6e8c97285ae7411095c95a5ed14cb4742f4be8e86293729424cf47caf015a5d3b5087684906bda08339c996444c52e44d96d1f0ec7332c2e4b646d094751f19ade8b83)))
(k 0x212c5464cb08ba2aa6bd0a5c253b60e3295a72066a133c19942b5886c521211b74e0d6b3ec8f2ada2b732c8ba282de6ac52d4b932c2de37453b48b4e6a687)))))
(b 133
(b 111
(b 88
(k 0x2732b5053b4dcff4fc9da4aaba467ea5a8f8b1dee7245cfd47e8319)
(b 76
(k 0x89cad4f4753f4e43a66e8f9e24da5a9f848e3f3b4b6ae3d4b925cab9c889b7c973f51f1b28f9e27ec8e831914796a0e25b3737c9789a568e9f68184bc4e220daf52849f4ac3722c7540e3f45)
(b 64
(k 0x165cdca45cafe5791325d6521cad4f4e44e64695d4c47e6e96a4a9cace8e93f4e53bab989125af9fa8fe6e831911d44dd2889f67f9fa8183ca6489244973b65a52ca338e3f45)
(k 0x3356d2b33602b4ba84432656ba0a3a9c847f36972651d10e8a5051da99066f))))
(b 125
(k 0x18c10b4554d194e50ee927c29e0e29dbe448f24f95e59a5a0c63dc652b48dfab932cb5)
(k 0x3f54554d0314581a8c1732d74a3e45db24b8a3abd0728c4352e5c9fa7a9263da3aa9a267623f0d365da3f4579fa98c652b47646c5)))
(b 109
(k 0xadc5d3946c37d5228d0d44c934e6a72b0a9cae129da6e7ea0698d152d48c7e9be0bd7fcecd1425d319096c65536892308e78af4968de475453daa631b45befb)
(k 0x1139aaf4c53ed0d424d158c5e82d9eea654926b9ad72b4b5230c56fa726b9f71910d60e3e8ca569688928cd14652d04389af51131896c651f0a3899f6bd29ca11cc8b41cb3444cf2d4f745))))),
(b 144
(b 127
(b 64
(b 212
(k 0x4bcec32946bd19c49ddaab33c8ba3e728ab86c54a3a1a8ba368aa4228cf34365709)
(b 200
(k 0x3a47941c86c549b25251af46723e398625b8869c4d13a53f3c8b74d8a0d5d6f5dd1d218cf09)
(k 0x23aa0e0d6b4d453cf2b3a0e8aabe4da7ea3a3a66d8f45d0926d4341cb7a083c65a6eded1dabc6422b5f2f49b19f37214ac41db2558b65b92e65d6f5053966c863b4ce41cf13ed7b27)))
(b 76
(b 200
(k 0x84af47929d153a51b1e67e9d28fa550706e338ca2191a3793677)
(k 0x33d411dca70ac2f8465085ea7a72398a19648615851c24fb3752d0aeaf194ac2f891b3d154a4ce5ea0e3c8ae194671dd575bc559648727))
(b 100
(k 0xac215e2918f2519d28490c6f212ad9da93a468a99c3b4ce4290e37a54174f2848be3f8a0bb509144114bf5b339dc1b3078a9ca7992a55842c257a4f)
(k 0x4aed745043214a311495b594e2d89e0464f15c5f10a5192a4393a1c5147756c4f4e43a6f))))
(b 115
(b 100
(k 0xff434fb424439f61ba12378cf1907b2f90e378ae56cce27a5428d7a5989e388fe4b8f64d8974544552ef1254ce77)
(b 76
(k 0x1174240748e22aa746509158ae3b88496486970863ca1c4645984a368aaa271a1a9f8794554f431157f9fa7da1323)
(b 88
(k 0x19ca711c5717d151cc0cf270a9dc4f)
(k 0x5ec9d2b454516323b89e2b61d1dc4fb5a7e4a87aa86792dc9b19c7a9f691af43bc564e6f0a28ef09b59a2769464a81ba8c9b1fcb7059519a2279da3c4ee4393a1ca7))))
(b 133
(k 0x12ef337c893a4a72d4059a2cb55e5a92e7b24c4b95f230b23795e278ae369265386528cfb38c71a5cc6bd)
(b 151
(k 0x3695c750797a8ee369eca307b1b88627a1c44d553ed0d56cf23fd7a14796a1a95a629b9e4bd8498ca397a8488f8b2ed1b4a0c244f2f4ba9d8ad99c972c69d9da9f9e4af33c3cc242c8da8faf66ea9)
(k 0x24696d14fb37cfd43411f2ed14c686a2ae3)))))
(b 154
(b 74
(b 156
(k 0x97acaf40f70947e8a9ca82cdae6c19262530938cd14567aaf)
(b 200
(k 0xb6a325cb312e2225b5e85683a2a3d86f1ed1550abc12747399425e879cfd09889664262ac30af848ce3d98e4da0e4dca3bfca128d2b0a38fa127e8de3dca5075e8971fc671ec37a862ad5)
(b 196
(k 0x433446731c553647b2844b51baca565baf452dee1ab738f9feadc5451d8615cd530c87508a330cbd5b91f1b537444d521cb74aef709)
(k 0xaccacbd8bd9e49baf5151eede5ee72afc657350418f595cc9ba66a0aa2aadbd315fcb6354bd5ba2b27))))
(b 69
(k 0x8fa36bd3bd3f2bd0902db1d7a659f21965d0556513d5e932a4434bd63b8c5e865cfd313e58e88a4e68a7657952267314f53b504a0cdd112a612f3)
(b 99
(k 0x2bc23e736392e9d97af307b57b8c2bd7a439a21d4976396c05e9e68a938ea2f2d9128a8f6454ef4f5073e4e64385f454d12247b3388faf49e93)
(k 0xe6498b621a4e83abca93540f6431cd8e6e85ec9cf31458a97a2da4e7cb8c19c73bfa4ca96187990b452adaa95))))
(b 99
(b 118
(k 0xe28709e6349c066ab7995e41e4e7897a3896c974544552e2d8ea938ca368c68b8e2931ec256376195e0962eabc9e6a819a5ce60ba5eabc97067273bcb677)
(k 0x2867bb8c18e12768f6f33c52704f2bc973f47b5e90edd22a0e6388ef330738a8ee971d52676813539945c67499f153d8ed1e45f38c7b43b0c20eaf2d9de3a85593d0e6780cd42329dd0b1ccf6d5))
(b 149
(b 115
(b 74
(b 174
(k 0x66258aed5144212bdb1aa49331c848fe6782b24c7b3388697)
(k 0x9710c510309ee3e679d2d111faba32afa4295c2425d273cb1c1e6329382e9e4a11ec978f8ceed23e26e8fa3339aca42cda3695ade4dcd546ce32a63a1339be6d214ae12bd))
(k 0x6713e729357ca91ec5b08eaf5266399e76c9c25cf66395315))
(b 127
(k 0x4766e67aa40a39396d7a3b5091e4891ed9e63079388b65096e518b19e44b99d523d81be7284d652b49c93a16ada5683c757a77)
(k 0xee79444f7215468ea56839c68a89ebd02da6e775ea5d0d1d41ef0b718bd25c6d038a8e5a719e4eeaf)))
(b 89
(b 174
(k 0x17aa3234899be7ea3e7f9ee1269731c7b113389449171b0c4f66285a32ad83db0c673a68a15331429560ce6f10c186671fc863b9ed9ed5)
(b 159
(k 0x5e92e798eec73bcdd17a63a4626eed2f5233b99ec3186b499e2ac634d81dcf7455e996d5)
(k 0x6392ea9224cf1176e838c7ce36f8ed0a95dd4793a22279e44398e3da6cf979b0c3cc86678a91ecce429561563db0ca94d996d5)))
(k 0x4baf48d3bcb3454fb2463d854bb47b4d8a95e92e152d948cd133e2ac311a5792e5bc5d16d095e9f2c71a23d886639da84884b0c714d84de133d49c378f7455e87fb3d3747c30ca13dd162ad5))))))⟩,
⟨(b 200
(b 148
(k 0xbbb14a7274cb4ccdf03459731394b9bbc7c37e6218c8b2768e639970d26e5ca4686bf4196d99899a719be31d6330ccb37e8ef5)
(b 127
(b 64
(k 0x334ab1165599a51aecfd3449b09d869fab71d614ee53463e668a3d2ccf26d1f37e1a7eacc8688a3b851acc97759fa4db14ab9be62a1a4d859a2cc51e4891a466a6e8eb9)
(b 76
(k 0x9b86a741caa78f9728b4ac435164dbd4c521a639865ca3662aae4d8b8cad4155e46eb0c37194e869ca4d8afbad8b15)
(k 0x3d47aad622a7d48c91a6d6b4e8cc8b045c7c8553847accbb22ac57a95e37853b34a3344339ca51d9ab319a9b2dd3a4b)))
(b 118
(b 169
(k 0x59ba4e31ee29c975dde6cdb1459e662d4a725e564da76e50935c9664494e3d9026192e4ad36df)
(k 0x8ab1437dea989d679c64e30e362a46f706cbfcd125cc35893a7589893a4b3adc649b2c262f32bd8a429be68a9ca3812d6249dcc9d3463ecd87922c1d0afb498c9b32dd615e25946b89276718e2ae5))
(b 115
(b 88
(k 0x22b1902d485ae7abdcfd077629162ba551c5336b9a70d0f54cdc66b9fe669565c9a2a70a34e9167a98acb)
(b 76
(k 0x2331f29c48e32eb3dc7f9c653c542e5ee719d653a06d71be719d65999e6288b4d8b94ce2b0d)
(k 0x22a7bad79b147b5a32518569d4cccb06799d628a835e62998fa5144c9b3441c61a7b8ff2304d6ba2b031c6974e859e6363455335740cb51d8e628fa66226f995dadea4b)))
(b 121
(b 88
(k 0x14722ccb0ed729ee8697281a66d72065a94e719726292f15)
(b 64
(k 0x17109f88bccb936418af732ee28c94ea6bd55f0e34dd4640a9aaf94f150cf51972d709994626b393a9b9db0d)
(k 0x4e8676b3d4973b41ae8526d628a9964b9021cb234c5150d798c0ca738c86a5d3a2cd234453b4ac59d1c977a92d33)))
(k 0x689cacb0b199b14e30ab65831be46f35d1528ccb13c6ba4d8af5066379ea15762bcce351c4db94d73dcdf4ccf622cf349843536cf38c27d1e21a7b4db14c6b9))))))
(b 188
(b 214
(b 129
(k 0x24af513724ee29d906cd5049fa8249a3e6fa06c3)
(k 0x355692e5173147cf1504031b373ef52e6628fa427ea829b0d57a9c65ca3f2506ab15ea779ca4b871a5cd940cd51ed861bc4b3bce339453a4d9b15))
(b 224
(b 88
(k 0x22aa718d474943c67e98a4aa09153d4fda6a6e31d25394b94868f670c38a9eb3315e63a3e9992ecb)
(b 136
(k 0x256f551ce53f4d7)
(k 0x147282b598e8a9ae330b338c4ad62e537d8e2cd3129b154959a6b84559af7354d14943c4c529ecee34cc38dead76192c394ab3cd8e4b91d3cd726b833de253a6e8a9ae5cd9d2b3cd9a63)))
(b 216
(k 0x4c49d2e4fd03bf62e32e686a38b93bd03a6c552b3842e427159aa3793a49a2ab5861b5d473552b4549619ae3344fd37ddef5)
(b 220
(k 0xa6b273135d1d47c2634d4da4a28d933ce8eb4a3e22d4795bd59b)
(b 230
k0
(b 174
(k 0x9fd64e35952d5c5334c49b93738cf14cf62b2d441c775dc84ed0d1d4b53b2e461ccf6290861d0d2b4dcb9c9d1c0b9d8b15e2729de15ec7334c30c7579863354e7eec5c74d)
(k 0x61d04066d1c96b135f6251f366acc42e53a919626ba6efd1268cb26a38b127493d89c2121b8d453b4752d56537cdbc49db6291a4aa38a3cc525c9b36f5)))))))
(b 180
(b 214
(k 0x3954b0d58aa8731384d74943196db3a4ab1cec91a4a729ae49d043352631875d0459d9a77a7497cd881a8367b9ac62d5c347)
(k 0x554f330cd733430cf32e6666aa629faba92a3a95dccef3844b4c32e4f3cd9c20b98aae662a4c3ccc5544b9318967786ba75879b354e199d9d7f12763))
(b 176
(b 210
(k 0x131a18c6eb3bd410d7968ef50e62a0d7c2e5de91d8d331aea18c375a3678867b349326292a7ec33ce0b6b)
(k 0xc32e55152c316963ddad772be669aa638c61965199a619726bddc30ec25c9475f0f15198e798f35ca466b867d1cb93acd761d9f3741))
(b 178
k0
(b 216
(k 0x1866f3e4b9143b3a4d23354102d530d0d3d866b2ce52e5272b384ef)
(b 148
k0
(b 220
(k 0x98d2d474950d544aba3e719aa5caa305086a8cc69889613f62c34cb495337a851caf86bccd138c1ed3f12eba92b544944b24e8e9da86cd0f648cb93d68e98a7699a86c382cad5f)
(k 0x12347c49586af9e68f97749c1431e6e435c2a5a827a9e661855d9ab3a4e0b2b0cd2e52551cc3457360e3aba2aa3aeacd3d429e2a929be659aea0b0d2733))))))))),
⟨(b 108
(b 125
(k 0x15f4f9ea79a0a9ba042046397a0a9e9dd452be37a8a3b9ea82a7a31ae48f99a7991ea28b929cfd14e9b0a7b28cc250fd0c95f514ae2f9e50a9d)
(b 97
(k 0x22a4d92ceef52e46f0cd0504ba7de27999e459726310d7980ce2abb429e25c99e4d9c29d)
(k 0x23ef57d9e29bcbd57414214cd26d3a37cf455d7286d144e99a2751f42957150b925cc62e46f434f325c5156684a464d8f278a5e854e9c25f03cae49b318963b9864b90a2e4cd214de89)))
(b 121
(b 174
(k 0x85ae5470f7599fe539e351424819ca78a222d9de16cef53937370af539224db8c9f9ca91a367194e7fa6e98891bdce34bd378885cb960745)
(b 164
(k 0xabce52513b3d0774eccd5f)
(b 154
(k 0xcf51c65095052938d5f11194a674510992a8e7da2f2f)
(k 0xb37fc8c55e3297a7a4dc24339a339085d1e7253a4a8e826cef674e67a658b932c8ead253936a3a74a39da2b93a8ba2c3418d8a4594e4bd96f1))))
(b 95
(b 109
(k 0x14637b14573bca13849d1d2539be1e54279b4485a8e0f2c5204a7b29164d89b204ba7b)
(b 117
(k 0x9637a547705528d1e4a92e633bca71d63392a2ca95424a78a9367b)
(k 0x176127b2cce3075b45053d50d3b5661cb093ed5e53b2cf10e34291204b38a7457518674e5252af0521a11a8a8b14e86902789bf153daec28ef14a9420baf14d9f665946c3)))
(b 109
(k 0x11e409548b26ce106362a2433cf262916a3125afa8262ac6aaa3618a59214e1ab80f29d679468f21489a3c241e51e4950a798ba1e54715d42d10851bdea10ad14e9028e847d1ec529c9b319df15)
(b 117
(k 0x631ee3e659368aa9c379e63d8c367a548509763976518489e55e771094b84e1990a2b93d3788aa3c972ccc62ca5542484c55315046726cf6eb)
(b 115
(k 0x23e9d3ec67bc5311fa5399e591c6284cf1ed2a6f1c678b840f695539966794633d663c51f1dd094dc342867a0ce92dd4554c54ed1)
(b 110
(k 0x8696a75224912bccf0f667a54a30459ecc78fa2a67acc28a9d2047722d8e519c247d3f435233ece53c4f685)
(b 118
(k 0x7194e9b32c5d14e45a147590d215ca719f6af1ca0cb8fa2b45429fa11fa2a15c6282e510d729f68dd14435cb3d4c5d6b3)
(k 0x8526ce328c214a34750d33d3a409da5a92e3783968aeb47cb30de4ea155ecb))))))))),
(b 133
(b 112
(k 0x9f29cb91255393633a36f32dcad147489366b89bc5d113f44995a95c6c4ae3692c354eab)
(b 110
(k 0xa724a5b9164da369741cd72b4c519c8f847cc6d50fd01c294e23f0148d0d4087ec7d1341d11ac8d64363a8514e3c90a869366b95aab)
(b 118
(k 0xfa852449527ca30b91ad2e0328b42ab451cad42886c943c95b1b4ad1153aacc5)
(b 115
(k 0x8553a2c6b0a7459f23fac53d37c7924cc526c42a029daa26fa4a538df51e1a192ab27c771e636a114e388ca0ab4726d0a3592ab7)
(b 117
(k 0x15e5c8fa40a849128d113cc892549f29cf924c888da8f94eb1)
(b 102
(k 0x106888fe8ca8416caa32a5c6b29c03a553b96235a141e50a6fa2222e5b1ad4eab)
(k 0x45a14a72ac558863489e32888cf50641cdf2153b51cd55ca847ba3629ca12151aa3a0eb10554b97246922539024a93611f839549b56547428d651d1b29d2b0f28526d0d2e556b7)))))))
(b 109
(b 169
(k 0x30ab49b214df1861514296ec367936284c76fd1d010f367a3f0735c3996e4d9be5089730c22f6dadaacdf4a54f25)
(k 0x1298bb14aca02406a29493a14ea34a6764068e2529d929af130f3928e239c8551e3280894a84cf2acd94dc2c99ea308b28cc98fa15ab07))
(b 117
(k 0x18c8654cfd011627babd191fa53b1c162f751d332a6268c829e6f3f8dbcc28f3f829fa20337464a78db0c2ad5294a3e91a0a4a94e5f850bacaf18c772fd1f83976d5)
(b 129
(k 0x43497404af)
(k 0x42aec8da9c22253ab636a3a4ac93f410af310b4752e36808aebcd5192b0c8b845d1d25404a72c5865195a739925bb3c15ac726c8d2a4bf6482155a4e922c92dcbb2a49f234cf2fc9b6a9b307)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x400040100100010004000000000000000000000000, 0x40000000000000000000000000000400004c0204009048000000000000000000000000) ∧
ClosedState 279 (0x4000000400040100100000002000400000000000000000000, 0x40000000000000000000000000000000040c1024400104000000000000000000000000)) ∧
(ClosedState 279 (0x400040100100000004000400000000000000000000, 0x40000000000000000000000000008400004c0084010040100000000000000000000000) ∧
ClosedState 279 (0x440040100100000004000000000000000000000000, 0x40000000000000004000040000000004010c0004000100000000000000000000000000))) ∧
((ClosedState 279 (0x100000000000400040100100000004000000000000000000000000, 0x40000000000000000000000000000400004c0004010040100401000010000000000000) ∧
ClosedState 279 (0x400040100104000008000000000000000000000000, 0x40000000000000000000000000000000200c2210802000000000000000000000000000)) ∧
(ClosedState 279 (0x400040100304000000000000000000000000000000, 0x40000000000000000000000000000000000c0010002000000000000000000000000000) ∧
ClosedState 279 (0x40004010010001000c000000000000000000000000, 0x40000000000000000000000000000400004c0004001040000000001000000000000000)))) ∧
(((ClosedState 279 (0x400040100300010004000000000000000000000000, 0x40000000000000000000000000000400004c0004001048000000000000000000000000) ∧
ClosedState 279 (0x4000000400040100100000000000400000000000000000000, 0x40000000000000000000000000000000040c1024400106000800000000000000000000)) ∧
(ClosedState 279 (0x400040100104800000000000000000000000000000, 0x40000000000000000000000000000000200c0210002000000000000000000000000000) ∧
ClosedState 279 (0x408040100104000000000000000000000000000000, 0x40000000000000000000000000000004200c0210802008000000000000000000000000))) ∧
((ClosedState 279 (0x400040100114000001000000000000000000000000, 0x40000000000000000000000000000000000c0000000040000000000000000000000000) ∧
ClosedState 279 (0x40004010010001000c000000001000000000000000, 0x40000000000000000000000000000400004c0004001040000000000000000000000000)) ∧
(ClosedState 279 (0x400040300104002000000000000000000000000000, 0x40000000000000000000000000000000a08c0090000000000000000000000000000000) ∧
(ClosedState 279 (0x4000000400040100120001000000400000000000000000000, 0x40000000000000000000000000000000000c0004000004000000000000000000000000) ∧
ClosedState 279 (0x40000400040100100000004000000004000000000000000, 0x40000000000000001000000000000400004c0004010040100401000000000000000000)))))) :=
⟨⟨⟨⟨(b 117
(b 104
(b 155
(b 66
(k 0x853e54747d2141409f226e34bb1c9ced3ec485e6939f65ca0e9ca5753047dfef34899a5c890a4c854f98621a7db351345)
(b 72
(k 0xaacad333bd05256998aacccc7b3a3eb79f68ec8427e2a99a127698eaba0e96879cfd514b63e334f347d0d544bbc248fa1b2da384db356941df745)
(b 60
(k 0x4fd391da9c871a6d475466683a575307dd4d36ab842d4479b1c9c448f21f69b1fc8938811de679224f641c9b1e48942d14668e2428cd214f9b3a3b21)
(k 0x1e56323c8513342be49b01588ec622acd3cc8555642839f67f05468f4b93a661f75f59d4b47642112cd1e48704898c87255e666912710f33c9228f0de3fa6643a168a43))))
(b 141
(k 0x1f31f226339e52d09f1e63e888ce9c9e25cba5150446ce82a1a794561274abc3e52a4f8ce2e5e64895ecf)
(b 148
(k 0x33b0cdd214fd0f215922908fe1e418e629124cb933986f3)
(b 169
(k 0xe34251747c794448899a7893e7f9f6339ba7eb0c13f096695e0c24fb34af215c67f9facf038b0c8519ccfa389da223398ccf4d851c7caf33cc37ca0e2227d07d2e90a5b0c37a9cd071fc4f99cf2f3)
(k 0xf33cba4ff374e33f43cc86c321410a2ea4231a45e60fd4d92af3679c678838a8ef31546748515619fc3ede2212e316cf91ccdd3ed86425213e59e2c67f4847355c8491a8dbe5d333)))))
(b 109
(b 66
(b 127
(b 83
(k 0x11f76a72634152d1474ed1d2da4291c9cf5109a59ee7ea1a968df15)
(k 0x8fc8c7927c511ee8f8f24ae0a3d8a2cb5eaabc243c50a7f9fa4f9ee23b091bd37435be6e8851ee3f150435ed5b8aaa68c8b60f7bfa3aa096d1555e4eed))
(b 83
(k 0xe35452e8f9f6f7374993a5193bccf)
(b 123
(k 0x20a72a2a8cc25233b4f7)
(b 91
(k 0xa89fa9d9093f5518abdd3703ea14e31c87138d261c6733c49b86b7c5d21a9da727fa4e899daf3)
(k 0x3dd0a47cf13dd8e3691f849da7111f38d8e394854de12769e4e90e53ccca669c67e9e24dcfd3ce1a3347b3b5ee9f)))))
(b 72
(b 174
(k 0xe53f49995e4489f1452e7ea3ef70f7a5a669ba1a89a327782f17c594bb7c3d88ed152b1bd1e2899a0512e964691bc794285f09ccd1bd12d5)
(b 167
(k 0x13e972146792ef93dc83225570e2319aa335120ec634ba6c18dca479ea1aa3b3d50a1746347c85414a34dd1d3892e79)
(k 0x555e69f224cf3a421a319ee8aad9de23ef33be7221a7b465ea4ad5782a433b1be749fa7d92e6784dcfcf93edef230f73d52e10a4bce4f56f8c6449d2c7)))
(b 60
(b 75
(k 0x8f9eedf27ccf177b1aaa9d9daf322421af7769ea7fb54112851eebe3887b7a92f09)
(k 0xe2cf27c425f29722437de28f9e684aae839f227a14334f34f8f749c5f1ecf3425aa749460e28d1748728d9e18c7b146714b831c346f28cdd38ccf3a5129b))
(b 48
(b 75
(k 0x25a57c251f21af34fccf113a2a3a18e429ea2a93bdc892527b9fe1ff1549dda46d154752126e12d5)
(k 0x67a347d23c9f1be71a5c86a25150974386f234e937c95224973893210d7ba7c9733cf33a5273da6c7992e2c8e237896a1af13ddbe11a711ec691446f0be3d8df156a91285))
(k 0x10a831bc1aacd4d8562e83562a513b47931cf342dec214be7690636876b54f33cd8c67a3e74a72789eef9)))))
(b 89
(b 127
(b 174
(k 0x27a6f18c1590a7f1ec1edee8f878a5cf733466bfd9e1fc7b15b67a3e3f4f7a29bd0a430f62969d9ee691ec794292e2a2f73953e73)
(k 0x78aae852aeb9a727aa0a8e9cc949e2484f11fcf549c4fa3e7aa168e8290c910f368879c35ee749fe7909f478b66789d9a5111daf74281db1d9fa970d46de61bc7b3448f48e3e9b))
(b 72
(k 0x11727ccf11767876bdcf94fa0e25d734e53b31de70d09f7992e619f2fd3a4245464b93e61874b74c391c1425de661a6614713415ee7e9d21d3478c9def503365a6325d3e7e8f738d173f58715)
(b 48
(k 0x22ee33fc9f111998c33349778a0e3c5cacf374fb18686bf48f9cae907caf6b1a4231c347f9b9ca414f52656739622f312d8a98ea88f33348525e22769f61f69f30c977884bb8c853ed12f7)
(k 0x3cccf3dcfd3a4313c4911ee8b9fa749e6f90716190a489fa839d241ca3799fc45d8625de61dac378831bcd2325cf97e9d21e6790c49b30c91224f11e667c1dea5b))))
(b 149
(b 64
(b 123
(k 0x22b0d21a2249126d218a93d49d1576b54e326a4f84f4868cc25228690e1338ac25193b512cd)
(k 0xbda428ab54f90976ae4ebdab67cae69096c2b6ab345156ac1c43612e306526c3292f376a9ee5786a99c870ba9b1c61a0e273519c61eeed45cc728d093a5112459a9f))
(k 0x48612c32bc5555d1939425ce29f8fe4c9ca67212869329f98e72be484a6e6f94686a2e0fe9bccc59e667ac351f465867e95f15))
(k 0x5c58691a6e7d9ff0945c67a2afd44414661cce127d9fe15194a5d2347c854ed1186b7c46d86519f294a4666ba4a2a3e9ba3607984a768fcad394461ab3a4e4fc735ee32f3)))))
(b 123
(b 137
(b 104
(b 78
(k 0x4092af548c512d421269208a24a820a6c2b40b341a6128b8a2a192a10d07254f91cc7b21433408f2a312a19ca324a956684090c33478f6c3)
(k 0x33a04c328c2059a1451e434ce3d8b6279ca9b25c454f14d5096695e2a92e51a5a22a928b6cd3d42b12b7ca8a6786a1423dee7ca424292e2c69b48456d639ca428ea9ef941e1a10d99a7c9721dca73))
(b 174
(b 78
(k 0x10dea288c6519b4d5163a29f2082cd319329d0514292e6687bd8cf937dea811317aa2218e4a8b9fa0f742d1511485aa95)
(k 0x9890d1e6fbd4e513a97484445024aa422d9310cedf56c970dc66c84c64e835502cd3d48d4849e9b0674e92a3dc21c352516dea1ec9d09f3d89e1bc5f19c8690a05aa85))
(b 167
(k 0x4f6429b3e467054d4595c35474c54128dea6d04d99daa86a669284f5aa86a6cc328ce632f334f5f29d)
(b 181
(k 0x4ea5ccd28c28f2721a4220b334e5417ca0e9504bcae0a4e92548486a3e7ba4af9515074a9cc205ea86a3e278ce0ce5f4ea1410599d45f2a38ce72861acb0d92a0e6d)
(k 0x1072748fa0e8b9eef51ea7e9353f4df495214461a429cad1414f1)))))
(b 167
(b 109
(b 72
(b 93
(k 0xf34cd3148d374a4a3475253dca2abe98a32c1a66ad848e8b674aec70d)
(k 0x484d5214713943344390a56a0aaf25464a290aaba3249912670729961a7f8adc364aa08869cba53cd3d28c851ca86cfc69a3aae79121496b6b992b9e8e5a0aaef9))
(b 81
(b 66
(k 0x514f116727a3b0d464fd1678ca8295bd459e569ec1455e7a95a6e8eaa315)
(k 0x577b4849326449932f924a8ea32a2a421ef89494d58a9325b2562cf2158e666aa3aafaae22ad54348d3968a4c858dab1555d674167a43))
(k 0x13d297299451dbe909caa8c3428ed5279ca1ebfca3071235411a46f2787a448f2438f60e30d21c6f48c9728dbe9b)))
(b 149
(k 0x48a1ad12828d2ae618da4692e3388aa7a6348c9d504674751948b3490a7a8ea5a91a328684f64296b350d7c9aa85042c75aa22af5869fe9b)
(b 104
(k 0x98a42f3689470d494f72143f9e626d2186a2a09b9fc347d44deecd15e799362e921518ce2629f28c9766895d15534861ae5)
(k 0x4c5a30d4cc4364679a62cd5048d214a3073869460ce398bb0d214a3689f247c90c34ff50d31454a372941415253e467215314842426d72c542426d4d9127cc359a9d))))
(b 197
(b 72
(b 125
(k 0x24a5c92e5198cf10e97a8852549728de67f103829e2e522279a5698a430d)
(b 104
(k 0x17339394f1504a0abe95c14a3a6228e83d8d3186a3e7e9cb450f151d9a72874c35363ca4b21)
(k 0x4ac150d18382a8aafae44345f3fdd27287ca149b485e28f9fa102f14346d3f4ff4952a25705515215cc8c1761a8f9d236a0a40a8c255e2ed)))
(b 81
(b 149
(k 0x4304fc3562369da24763484874702dbb481145216aa6cd11234f92e369a2f90354bb6315a4258cf540cd524c6ac855f2786ad6d3d40cb949d5f0f766a6e7ea06afd8c862b6d53349127c819b4b715)
(k 0x5cc4d0d010e46951115893b0d2e59a98bdd1f1b4fd095205361fb154957236bfc3d502989724c815467b1a745d7eb4498a3e7c840c8c7b28cd18283552a40c44ff3dd1f2e62ae5))
(b 54
(b 121
(k 0x7aa445f4344a8a24891136c54b903e9c48f25536619725a93eb108ac0de2ed)
(k 0x81154652344d8ba7f903729c28396279a550d11521832bb50d1b6c62d9f290a46b921a619e24897283a06748631e4951fc5d244ed799cad1))
(b 78
(b 89
(k 0x4896c3305d218b6908da589463d0b63d8cd30c7916d623c64612ef33f5a212f111c4913f4d58a8ac729e622af10c59a6a92e61)
(k 0x9b1864bb45074a4ff3941b622242518a8b62189b58b34445028283364233205620c619b353aa3))
(k 0xe528c18e2a5196291102588f218c6f1e52a869726126c2c5ca7884ad14a34f43d4dc44455e2519a2394cd589732122a4d962689463c86f26c7b1c4794a9725b10d689e27f858e1a2b5c836a459a67)))))
(b 187
(b 149
(b 81
(k 0x3b51948d215ecb1162f93442a8fe2f86e6685cc64b12d85ee7a938acce7c865d9b33565674348715)
(k 0xcd4cc8d46467394b134419a633452e5884bc55193e4e5435073452a7f1578ca4221acd7ca0e73))
(b 141
(k 0x2770d076a54a38fa1a9d23268a3f15083a563e86a427fa2ab1)
(k 0x48e0a469aa79b3413b89ba51f4a4e63c8e9354797fa2ab941c129aba8efd8c84de4e98bccfd13a5cbfe4a99a2a8394719d1541c5513d114861ad1)))
(k 0x952447319c8d2148f90549e469090d0861c93e338b6858abc47922a3999a449fe3ca8e49d151e5dab90e586a0e47d21788f17685cbfd1140cfd26a8fa76f141e2b5b)))))
(b 135
(b 93
(b 137
(b 109
(k 0x6984a2a7ba7247b94f30d47b8f27b28c8fa1a7b94647e2a47c513d541849767108ac34f73f58e21b294dd3384a2697)
(k 0x9ea3cab115869e26d097426529ba628faaa789128a8f525d155583d4cef321497689468110d9ea728a84b3447fb184568a8ea1ad52be40a1a4bb44e6519f29d))
(b 157
(k 0x123514ab2d45927c631214ebcc6d16c252b58683dca4f19d94614351c844a4f651aab3b44d257b84ee8b0d4c45161af51ee9da46a39ca3d9194a5254bd7e12b9)
(b 167
(b 109
(k 0x4f53744c4dde28525ca34a4474ca519e28ba0a22b1d94a46e51ca47a461a83cd152b4f47b0d4814dcce0599d8e5375752551d2b4293d5152b464731e4a2bd4e92ece20726721c63065439cd2f0d)
(k 0xff0949a5aa4b9467f98655a0423ed142a745b21a23e3893c856aa2e4b95651986f1))
(k 0x47d3a7abcd1555482b94b912968a3e9ac348f9728abc45b))))
(k 0x429f651a051b3944b9ca6ea367f9f6619469d15e4f8cef1))
(b 127
(b 109
(k 0x4334d04b51e47b0ca7892a5aa1447c7b4e682b1a2a919cc1e44347e1321)
(k 0x909cc4663e8384fc451f4343ca228fc252382a04868b1c36764151527e22719e222355505218fa5447d0a908ce639da2f909434e3455073c427c7ce69d))
(b 149
k0
(b 109
(k 0x3293e20a6727c5990ac642c25391099090a4fbdc079b1c7de692820cba4293d150f28fa3a8a9cd0584ad42ef1f58d4184a7627a46e9)
(k 0x90ac4971114359a4e9bae92768689d96305275392551121a71a7e4ea731f689baf31098f890b1de60ba6705d6392e5b09779a66919ba519cd62b5))))))),
(b 188
(b 171
(k 0x20ed532c3560e629ce1e6c141cb54b53130dc6a74fcfb057b06027d9ce45cf7628b732c9d619d2f10c540477509e27d9520852ae0ed506f4b94242a0edd3c52d107b9bed5ac9)
(b 165
(b 127
(k 0x3bb14106cd394ab215e2b733cb52ec2ec7121956284c51ccb749cb2066a12acde15abb42ae40eeb7669ca5d85aaed0aa70af4e810ceec50cca714d0150956c9)
(k 0x28657bdd3f3a5033cc32ca75a95a62856abd932d0816e96a5799e47d92a19e274c045c992fb))
(b 189
(b 151
(k 0xa7719ce6295ab947c3dd7262d24f512945d132b57262cfcfb)
(b 155
(k 0x8fc0426d82e34dccf3ece71ca629b26b99e61d445090a9faa2719767a99ed50d56294e4293ac9)
(k 0x1aa629c661c7c0adaabc4e36a9ae6cc5cb544ccf3246e996669b25c9de7299e9f8a718264ab4cf6a9f703)))
(b 195
(k 0x35cdd2e652f73946b9cb0345c314f547ccfc693a5c99272c4c19ae9899868190196a3e45d1f575aaf118a6ba3e729e6fb)
(b 201
(k 0x6199e7bc4cfb2026a99267c0c395ef1f)
(b 207
(k 0x64c4c3ce268ba3e7d88fbe4ad45de2c540c3c55a4586ac5d1f5c9f6e507bc0626819e261a4e879f63ee3e64a2ed7)
(k 0x11f3ec49dca1ee7d9ddae4e872b74e33c4f3356d21e31f3cebb0b0c53de2672a86789e60d578b14e31aae53ce3e33ce73162f2b)))))))
(b 202
(b 177
(b 151
(k 0xc31726198a5591616a9b64a8426d72758c6779aa4aaec7c97245af66fa747494e214c529d925dab447d3a5a91623ec12247d2d54e15add6485396b295844f6631f44d72cb)
(b 143
(k 0x1565398aad04b9acb75684f55a3f3e4ab62b54d72d4ef080b5d761d6795b9924db340ef01355d64a9924e94ec3)
(b 163
(k 0x41c141bac141ae4eb584759aeb50d575cfc5ed72a2a6e6ab2432cdf304d53970a0d9659cb3d9886ee068b1f)
(k 0x21ee54b4c33251347c192b96c9ba5aa1a435be72bec325ba8f8b74ecb925acb304bb2b6a2c7daa32d1f3ac9b3e586f1))))
(b 189
(b 179
(k 0xe31e689a066a9e27d8f3ae9de3ed63b8d14e50d58b9f61eeb93566e7a9e2b89de1cad535e073d14e719e272a0645d3b6a9c30b)
(b 175
(k 0x1c763355996cd0362d6b065b94df29ccf26cad6a9c679ae33d3062ed9b314a7336e6a796b0b142719a65b86a93501459e63acd93cd5a3dce3364e53cd9753)
(b 173
(k 0xb9bdd034fd3533ce327e9682b4e3772558af3)
(k 0xb579b8cfb3543ee7a86a5277c3cf142c5cde67da763560678a5ab5a162e6cb2d48b2843cd8a7199f3f7ba1f1d10382a6aa2a6e679c61975cd4d454ddef23))))
(b 201
(k 0x30d1d33cdf4ed3540cfb1e6819f7293dc7ba0674c8c3563a85a021d30b414c93dcf562c5c26f17266b61d2d53cce33bd039ea171f)
(b 195
(b 157
(k 0x8fa1b4535ceb28a8e9d679d4d0b)
(b 127
(k 0x1653cd1740ccd43cf74b42f71f6e9e32915a8f87cb7c9b5c99e32dd7230aebce3e8e9f2246b933cf3a99cb0d)
(k 0x1af03434e53c43c62686a5a81a2eb19caa9a47013cc2b5d27b9e68f932659055151747cf3399d63dd0d4488fa6cad32de2c5)))
(b 207
(k 0x1d28f9934554c32d8a789ca3950d38e3e7dc2c948f33dd2d869aa729d20833a65a7bb162678a06f9)
(k 0xdfa29ae6599f1f54d234b47b9d27999e72a6a8ea0626ed7394f1354c54fe2e26cd74fc3962f693c54544d4d079b168a6aa7e72d763f0b))))))
(b 216
(b 94
(b 157
(k 0x916195f1f3cccd37c47d36c9)
(b 177
(k 0x45cdf47cd9085659b2669be6b9df03444659826f9b256b9429d8214e39b2ca13945334cb2284732ac4b428d65553d86832e8aa74cbcc559765b986e9)
(b 137
(k 0x30e27314a54748d0726ea9a8e67a1683c5c20ec13995e5c97607b6aaed964c9871f19e609766191f30d964c95b11)
(b 142
(k 0x53434d537517365111139da1ae921a6b9d307)
(k 0x1e71f444cd3a52323e5c99656b943e55b6f9d29f8c1569970d2228ca2e91a4e2655d8fa1f0719666a1a2e51f32dca435ae89872b2d5a47d0b2b60f2d)))))
(b 144
(b 127
(k 0x96f34dd0310c3147f3ca0e1d283b14c921aa405764c1c4629a8423eb5365ca6ea3694906558259e44320c6b74adc0d641b744295707649ca5b91f41c8d94229956e9629c6ad)
(b 171
(k 0x10135ab4cb41ce50cb5d96e53b34cf30c6597656b8cfb)
(b 193
(k 0x8dbcd07395170c96294e6199f3f37d0108da7ec5799cb1f23614f7545d8a6f99e5c98683ba4e3)
(b 83
(k 0x4a50735d23314659ae6f9b272956176dd2add31b38c64a3efb)
(k 0x3ce8f1341c3cd5a8393265cb4e3147899865abec9fa0e8fa4617303334e92ad0739636718c947df761074c6d9a71a26839f60c38dd85033a51f44de65d)))))
(b 154
(b 108
(k 0x13f62ba4f726e8f9726e8f783a06d51eefb)
(b 96
(k 0x64ae5013a4ab17279a0e44956c53ece30a63b9ee719067db0435e621fa0e409f63d906808e6b5)
(k 0x27d8a432ac8529ccf40411f9bbcd131f289a22e9629ee8385b38d0753898bdd016baec6e9b28087bb750746cd736576cb)))
(b 164
(k 0x4dd034b4e93cc3a52d42c4c3a58a37a5a71c4450996569ae728ad71abd1b206969ba6a8c5799be719ca1aae532cdd304e388d7415b1171856b55be649ca444c526d7b2d4f951de61871b445d30d)
(b 74
(b 119
(k 0x29c3ed362a9aa96a36538fb6b8d52e4c129ca983a8414c5b6c92e8688611c5b10d42428d6ad)
(b 109
(b 127
(k 0x531ccb72a4bb182a11bc851ec9918a5d90a5b93243)
(k 0x365033dd171039e9cccf2a65d9e65496e890a78da6291a5a72a2e83a1a7b88db060667d85130a8bedb27b886c7cf76f93e67cdc10c851cca92b58a5b942e9))
(k 0x2d8e6c52dcc318a698b65b9d20f339b04e5334b730cd53a61a1c6ad364d32dcdd2845b33cc30e12d8e650b163ea704059ae93dcc347d7650952d7)))
(b 109
(k 0x1969320c73106b71e65a9926f9aa4da842b4739e8b65ddcc7b05db65f674841ab47b79a7a77a0616a44906f327cc333d975d0c5799ee679be399aa748d55b8df1c4c91aa831f4ab3a5430d)
(b 119
(k 0x18acb18a5a9070726cfb35cab0a76c9117da1a1c4d9629ae83956ad37ccf)
(k 0x1970733ce537c6299660ab444d76669ca5b8f33560e8d83cdbacb2b450976af2dc81b84c38f8b52dcf92ec9b0e36699e6ab2c6aab4e986a9c2d5967b9d261870bdce910ccb2b51f5d99ed7))))))))
(b 195
(b 157
(k 0x61c7d134748eaba898c14351d8fd14434e54feba7585dea29feae3a56c9c30de26b9b26f8df3dd7279c2c35cb65c98a759165698216ac3304f33dd421eeaf30cd937d6f53)
(b 162
(b 208
(k 0x26d072b49595aa88749de0ea12a41d30778a1a9595a6cadc214c37892a869726499e6cb2c20ee96499a6f9b272a1a0ad64ba5e28b0e989a36eb)
(b 200
(k 0x586baf12d4f741d132ba789ba89a0f1f0f18fa22565434b62667e36e9)
(k 0xb2ae2f13dc5add3130dd568f67097275a3257d1f22cad384ebc1a1b0b3bc20ec95091b1e31f33d0d858d7b0e8990d0760dd75b)))
(b 142
(b 143
(k 0xa714eb72b54510c732857b19e62818cd63ea156e50b544e942ef03bab58a679a683a8f19)
(k 0xcb6bc0c5396b47d458e98a81a260b766c34c92e4c5286a6f718a465295ca0a8f894d757b19645d4d1f4761af31539fa06206813893216f535ecc932d0626ad54763ef1))
(b 177
(b 212
(k 0x4eb0c39aecb5187b5b3eb2933bd97b67ee27790c436167483a5179f3e5072dea6779339b)
(b 232
(k 0x15147d45364285925c9968fbcc1d2a1a99bc23ebb2ade6789be61a063556a1aabb324c374a14355e2e1087ded07a9a3aa2a3f0d0df3c4f38589547e8a99)
(b 242
(k 0x3859b0b2c2eff4540d8741527226abae36b0f1a1ae2cdaca89ad68183564699a15d37b0e5749e23793f3cce50b7b0b54cb3c571429c20b926bc4f3869d753)
(k 0x1572fa3a6caaba9a72a1b7b3bd1d53d270c2d5d0aa2a1b6b10774a1a78a1e6c8d93253f3a4c1799d753))))
(b 187
(b 102
(k 0x3a4f3575034343250a85a1a3a4f1436bad51e2e1)
(b 212
(k 0x223293c46bc4d0d216aec1c41daa72a1b7b)
(k 0x2d54555d1949c86a0eafaaf0b23289a8a86a1683dec629ca1cb1d5750d44cf14b903575be74883bdce95ed0d85eac1969741e3a40eae82a266b8e5435133c507bd8b94c49fc1d134361783)))
(b 127
(b 212
(k 0x216f193a7e9ac34e94cd031079ab0b17083d4e227897218aad2e4cf3cd07869d7290f3ae98a74899728bb57571788995760f1f)
(b 197
(b 208
(k 0xb73e42759e5ba2c5c9e6cb05b9b50a869830716eeb1d2799e283a1aad)
(k 0xf75f5dceb21610779d744599620e854356e75d7cadd5c9cef3e5052e21078ee1d0355f2e86893aff5d3e4eb1ef576b0a177865eae3a56845a64a1434e11be1783))
(k 0x3dd29444e549d1747c2663e81aa6f124ea2b063e4cb85878c2ef63e48b32d0fa9c34cc9ab474e9938995158b49ceb66e163071fbd88ca53613a6a707)))
(k 0xbb2855b4150b19aaea1a709de73264649e685ab682c4447d1761992f1)))))))
(b 181
(b 177
(k 0x13f113552d2d43c5869695a6cb7d0740c315d66a95a78a1a839be6ba065a8a2a6d0d37d86e9)
(b 162
(k 0x7bcdcf53acf10f75b996869ae5a9421e2952d4df445162237f75d4cef)
(b 157
(k 0x1be8b26cad3e4d751d071278f9d67caa711)
(k 0x19ef747d2b51d071d2a396e628f73a55340cc535e0e0a9d15eed53653545e622a70d414c588b9c3a59e789aea1a2e818e354ceb88cfc0c589a0b6b514ef9588fd14ef4755d9886595b0555e232d))))
(b 143
(b 177
(k 0x215926c956ad34ccd1aa54ad4335d69aa1ab729c9d0859fa1a10a6d2b5aac19debb0ab7890a26e1a6f94ec3)
(k 0x95ddd3741d17444a382863b5145e0e0ada85930739622d50ef95a2e868c988a4ee727e7b9ca6aa1a394c588cb4a9a525da660b7959775b898316a72b8b97296875b361701))
(b 107
(b 171
(k 0x14ecd0a766a1a8b3e4b726c6ac1cfb20ae510b86a0a7a992cb)
(k 0x172a1869f6809ee6eb7c4a6168bb5c81a1ae511d394d77ba2e202eb3cc8539607311be86a066a9ca099459978356cd33e5e71b042bdce56599214275b54e57996e8b9a707))
(b 170
(k 0xbdc6d2b86b7d07053ae5966192d254c9629be60bcc6ba0ea3c0c44d8a609ca32dc66f9f711)
(b 89
(k 0x186628bb2b54ef318a6f9ca86cb4659be6aa7e80aa2839cb030e585b5a899f295a3aa9a6e1971d42d134dce198a0ef70f3629be6c9f6335ca839c711)
(b 80
(k 0x1aa7299a6cb2cd337c45d6e72a363562213b1b404b96f83e5e71b53b0441d4e4d9d6489be29cf32ad5a6bb243c62e1932d799be9a878abcf388832de71345d116c8a8c354f54deec5)
(k 0x117083cde32a9bdc98cb4c340c81c6d2712760ea296a0311061c4de6819ba53a0e222c34b50341cad649ae71888b54cd324b910a4cb15ef3f)))))))))))⟩,
⟨(b 157
(b 120
(b 115
(b 144
(k 0x1455bd9755ced4653d)
(b 104
(k 0x262a9c750b53c10d3e71a3a314f322c4f2dedf2703992c4f444fd1853e475e6445c745)
(k 0x4bc78849dcd534f5ae88bb4c705b4a8da5bade40927271ae63a5e8b11671a465b8e69ea5e19a742229f47d46f5)))
(b 103
(b 222
(k 0x27daecd37491344d33f4e50a1799eac50c57b9ba8f849e0eb16c9ca131519ead96b9e285023b15e6eb)
(k 0x2231d55d4f0d1799b262a626bc9c54e1f2f06bc760e7598a7ea621aea3ab886dfd5788d143de3aaba9e23eb13c4d73464e7c8dd334c53f4d73b4d123e6e99a68c468a222b197e5d3d))
(b 107
(k 0x9e39ac43ce8aeb1ae819e688a4a24b3128b1113c7358b34fd)
(k 0xc542a3a83b64fd3ac8d254f1394e3344bb25c13b6ca8d762a66cc7427dea799fb454cd62dd085103218c6278e698ac53e5b92235c4081c496851cd3e719e6b126c912ddb2cd))))
(b 117
(b 155
(b 129
(k 0x89a7d3525e8f8b190a4f451358faa685cc4127cb9c6a2b88c35166a9c9bf1d)
(k 0x2ee515ea449e227cdf3c4f32ad1d1d47c3cd5e7889dbccdf5450b485727a9e431d2a7884ef1adf5756950c9f5ca6c5791d54c8fcbd0b49d6210aaf27d7307))
(b 176
(k 0x1e49f2d4f53acaf272aaa46073b7b1dd6689eadf41caf847e7aabdbcd175a4e9cbcc55d3963a4668a5e52cdd4be0efd)
(b 141
(k 0x7c962d93acf313e3cc7d11)
(b 169
(k 0x1355444d49f6196b111aefd07fb5c5526e765c82aa5c711e58e7c9a2df13b7fa6a8fa26688adcdd1d47d3d759f213ef941c13d6a8f9fe7944d62f3)
(k 0xf102db5c951dcf561c7cb90b935ea29ba229ab644ddea5cb7c3e562f3)))))
(b 115
(b 129
(b 78
(k 0x7e9c71f4c5252044fea29289e1c47b98a4e9f37c4e64aeb)
(k 0x3f411f90e5d2f50a362d9a2be91e9ec944ee3e6891f3acd123c344be4a11650cbc73988ed4be4269bdc2e5a640a8a47cf7496624edbe47d2323eed4e47acbea333))
(b 93
(k 0x13578c7c435beb910d6fbcc9f3f47f09ac353978a4a9e946eb)
(b 135
(k 0x1f245bc41c73591c941e2a3458f2a39ea929fa4ac645188ea767b2347145a4a3f96e449430d)
(k 0x465a27955d394f48b38c1e279869e6929ee8d84ea8c9522d225c88d2547f435fad3092b7479889e23c4eb4888d7e972b7))))
(b 118
(b 135
(k 0x632d49289cc3533465253caae7cae48693a2150d25cf35c9465da6c910e32d48d2149f28e1a389fa78896a14a33dcf31ec4e65a5ac341c4f731a3278c75728b)
(k 0x23ad5112acfd3dccd364434e33cccd364e557872bacfd4e43adca46a2d6a0af9cbdcd928c93434fd090b94f245bcd72d3))
(b 121
(k 0x3dd42e52148b4446c90a9292e72872962890219b4f9156765aa4a68a230d79adc911516ca4a24eb14bcbb2d42d68aa8a4a44c85eed7)
(k 0x13ab5384bb2bce51be1366bbdd0d145458e293946df15390a7a9cb96768c8969bf9724c6fa4a8cc74a391834d0d3cbf503214d72dc28f19699427ca7623b19929aedf68ae4b1))))))
(b 137
(b 118
(b 120
(k 0x9709f42862cc51f41db27e92eb10e63690d1cc43622854587313c0db0d668ba4b25c3311d62b5086248e23152ec3)
(b 117
(b 48
(k 0x1334f4a288eb5a4e1b3735ad7b2acc62229b39547adce50f078d5dee86ab71d)
(k 0xeb319e49b086ce4c6b19d6429264f0f7788c68393625c6c9be791a4c32246127cfd2bd725b02bcab315c9e27e8f74349541cfd9c9071e4e55893d395d673))
(b 126
(b 109
(k 0xabbdc7adf3649f23e92a6e96a5278a26a392547cf145c9cc35ca4b50d7e9e51b1e67ba1a3ce4a8da2e9099a9b)
(k 0x9e40839c35d6828b621ae51d4a323516b50fd1ecf21d679398b60fadf234f739516af))
(k 0x7915e0af8696b1d3d93e5198628a9cae4e23948d28d0a8b11f799d67e8c66c88692eb52ecd9215be9b))))
(b 125
(k 0x434ef32cdd444fd384cd21a57821af953c4481669d66b93a779bab5024b0d69a8e797982acaa7abf54eb90f97989ac359e47dae50a364883cc364a15e7933c1ce7b25092be4a22a9224fc454ec3)
(b 104
(b 120
(b 121
(k 0x65c3cd8a9299e88c9d63088a0706b7b2f454bc0872fcba8b1d11b4c4a7799ee85a0e1cb979295125d454cd0b88ce44ce228ba4a1517bdc61b2b)
(k 0x8fa14d93cc0da9147db24f92e28a471cc4b18d1d4bc39a5d3353b74cf2a23c94e2f89e458e61989695946222431cd2e18a30ade4329c4f1cd1ec3))
(b 117
(b 48
(k 0x3ded6dd434632a51d394679124fb341ef571089a3c91ec3)
(k 0xa73647f42cc32bc7b23c85484eb0797988f1ecef5788f18c556e8960634f95ef941cef12d9a10d7c9ec8f12d86730f75796a7993e1ec55134d743586729dea1))
(b 123
(k 0x6d0558694e7ba4a29d1ec339443486494f93fa0e3194e21a5539498a1a92a169098ce610a471547f29d16cd)
(k 0x889ef3904f7ca16798f941c473994212d16a710c5440ba4f23d4230bdc791b298a4a7f6ba2223c7f04f368be198ea3da843d8da7322d4ec3))))
(b 181
(b 115
(k 0x1b5f299b7c9109d4961a489d63e49d3ad253f886d4516cf10d7cb144fe2e968226a16f8e35123e1a92b5c47ac68898a75887c35053aea2cb)
(k 0x2a2023945170d7095265b3c32e0a5d95e1e2bb036a2d6a57c359e6cb34dd1077a9aec50f737d8ab9))
(b 188
(b 115
(k 0x88bc4445ee3f8f2c54948889e4eb2c8b1969288ba4b514c53d28d6f7ba4289b5c4d626889319291f4953d444f6a7)
(k 0x1eaaf28cf312529cbb7ab3533394ef32cdd079abccd539e29992a36996779526bb1439672668475a6f33c4ff44d2d47cfd539ae1eef33f5174dc1f3517b9fa893c58ab9))
(k 0x1decb0fe659be88b0cab2bcb90369fc91619724d99a35d053ad9763))))))
(b 177
(b 117
(b 151
(b 104
(k 0x4dd1d04314a3a1df1d3996e7926e85c1c4cea623e293751d44e8a93b2c4ccf6c1ac6a2926f9)
(k 0xb913e4a8559f333465ea6592b4dd394edd6a329c8f853c7cb9b98866581cccb86a9cb99c8cb4e51975b1c53b468c99699a4e88a6eed))
(b 115
(k 0x3a51926cd71593fbc5113e4fd22e7c9fe1e5d26e9faa708ea6cf9789fb0d038b1de258a8a75a3acb)
(k 0x55ba54686a0e7ebbc365fa8b9fe68a1a28eb96fa0e086b12aceb474a774b1c13f1d6b9ea7c9fe8ba0e72a22cd26a8b875cd4e56f9fe23f635c55548dfa888b1414d747ceb475d2dd)))
(b 107
(b 129
(k 0x49a06a2a564f9cacd0eb7fa1ac323a868e27294eb9)
(b 109
(k 0x3f40b645bccd163912818f6a7284136f363b9421ac728ce545a4adf)
(b 121
(k 0x1e68b10af528531093a6285365964c5ca30ac49120e1c5070c476a2de67c9ca68a9d05)
(k 0x475b26fbfc7081d2f345c34b111d79a4286bad8e82b942dd86819de659ca6fb44639224d96e5096223a55916eb4151f3454edd))))
(b 115
(k 0x45b4cb9344eb3a43a5d68f9e65ca6c459e25ca1adf07137e66d70e6788b64f9d688a1acb)
(k 0x4358a14b7244972acb9344d70b72249f25d9a779565898ee903752d42ac44e576eb49ccd6589b5c9aed908b5c96edf))))
(b 117
(b 197
(b 151
(b 104
(b 156
(k 0x8eb93da667332c430434f94e5b9226313c93)
(k 0x19a428e331374e90716694642b3c476628f861c34a33fc7bb48b930cb71fca31de733a68e7915b8e8fe5ba8e76c1ca1025c7ebab1a0a85a5ea9a4e25f6f54e3acb))
(b 109
(k 0x86710b6a3a0e5b942ed1d612ec74ed2f2147b2d89e23a7b21942470b621aaa51d073e44f0f643638afcc527978a751dda5d10d2aa5e3681553f5d474334f4ef18d2f51838c34eb4858e73)
(b 99
(k 0x2da6ddac33753702ae6eeb9a996668ee278e69c87c9cc6341ccb0aba88f29c96e1ac7)
(k 0x1c56e218da979f29d996278c63d9a2f53b4c705ac358e3ba6e4da0e9d9ba688c6eb21a20ed933cc39b84dc347f55d073e4b78881c6e6c341ced3649f25cf9374e695))))
(b 115
(b 129
(k 0x11713e8ea5e76bdc859d6a8a56f14dc3dd724fa3efd)
(b 120
(k 0x9f2c4fd3fceb29c6d0b124ea275a568f9daf1)
(k 0x38b35eecf3a4ff3acb93744b5e298a3e6e89bcd5fa68874bdd3545cdda39548f9b23fdd28ba8e6e9e427cfd2a88fbf49f4a9ea7484b954e9235721fa8bbc4f73a54e9b)))
(b 133
(k 0x75c4cff22e17298a3e869af514d4e24ad22266b148d214bcc74fbdc9d962919214ed475ca221e4a78f847d3eb148daee911f2a9f23e54e4187c9ed2e6b922fd)
(b 121
(k 0x41e6af12d4a1a6a8ba22d90b15a9b225ca72e45ca0f433c4e28b94345c5129ced67815666b14752f48cc74fbdc27d62ab9e2163393c5f24d845ce2d92d5aee9)
(k 0x1b2b12a41c49f7b9fe839ca789461ecb128dd2b93b4d11727ea2e729225a83e4e2b949ca726e49bf5b2689d613eb11dd3949d0510ab93f4f129dd2c7)))))
(b 129
(k 0x65c7c7f365072d4b93d4dd13761bf4df16a619fb0d3a44bd13574af8ee5cbb586474e9226789f297a7d9a1458fac4ed23b2f4f5baf70afa2a723b93e58858d156356e563f66e56e0eef)
(b 120
(k 0xa2c4d8e689fef3364f1334c303b4e2f16192e6c9fa950716399a449ba6c9a2a708fb74d266a5699a1613ecd374af3c50a24e294752b3e52f04fb763e88a4e7799b45799d6b1)
(b 156
(k 0x112b930cf54cc1ee775c9e2435eaa30f78e853ae60a4a9fac712b7ba1a8583dce6c730d0d8f878c7d2110d234a5110e621ba50b4be66b1)
(b 165
(k 0x9abfd0d23a859724764e7a9e21eb455be5e9ebdc20dbaef)
(b 75
(k 0xaac4ca73a4ef51d290adc4d474a5d653972e525258a8ef70b12e4a7799a27299e61bfc2f6c7345be7bc345783ad5ee5434f76394e6787fc64a74dd4714b2ac3586f1)
(b 57
(k 0xdf3ccf52c4b944456dd68ca2258a4e8fba42bdea86a4ef71d213db7bb5867a92ef1145989fa0df98c650b3cd114de722dca7939de4cd0b47cfd588dd3cc799fa8f9e2a3c65d757)
(k 0x61bc4df3cc799e2e50cf789ca6ec3415e8558a62799e2f7))))))))
(b 129
(k 0x162cd4ec2e562f7344390e610af733d9a689a6759bae505b669a2a70a74496283bbc4345b3ac5d61876c1cb116d3124a86b3d9a689fc3955e428ba40ce53dc76c1c9f669a2cb)
(b 141
(k 0x42c66a6267ae4ff08b29d8e6599f1f08b6f94b679968fa0f0d08ed5539194a3639ba7fa1aeb)
(k 0x22c85639fe7b9b274ae4cb08598972869ee488495db31364f753b343ddbe4c50d3fd4edd05ca9d0d7e9e677863bf51133ca765b4429cd96399e519ea29dba7b853ce47f32cf7434ed3bd9b07))))))),
(b 224
(b 64
(b 109
(b 188
(b 149
(k 0x18b6926d4721294a265ed475454191a3a95895d2d4150d4d8faf507)
(k 0x4a50348d13424818d97b9ba729f73137c38cb35e9ee6c9be3999e41c8b26c20e8b32af5ab1f27e98a8e9495150547918bd2ce9afd))
(b 200
(k 0x8fba43de5286828d66629c6bd354d1434d98fd55313f57f23eed1438e9faa6a662af1d4cd414ae3e8988fd34d565503988acb5d3f4cd314acb351c72a3e99a8e4b9be9b22e1b09)
(k 0x12344d2b4fc4acbf093457f3bcaaa3aa0878ccd1f91aff0b3b498a3ea1a56a39a278a962474f949da0cf78c8d1f3b67e0bd35e7ea3a4a8eace95d4d2914d66cce1321)))
(b 111
(b 149
(k 0x48e677b46d0b4a51f1268fa9a81ab62e29fb3ea62eacf99c85074743372e4f8d2579466e8a3091d2f2ed52f6cd4cdc683848d44e33ec9739cc549cbca99462232f47dbb2b)
(b 159
(k 0x4fd411aa8fa4667cbd1b4a46ecacbf13f90a82a3a369aa5745)
(k 0x1076ab8c445c690a36dd2fc28d3e25eef54d262bdc65f8e94250312f81c1cfb4ac70b8e860fba2b850348cdd242bf0599fe8a77a5e91a8e3ed7)))
(b 112
(k 0x19f414acfd084a7ed7679be629fa53a5721053b961a7e86894686b3daf45)
(b 110
(k 0x1456bb3419acf78a62869fa8fa57231033dd9a7e99f2f)
(k 0x1bafd123445074ad9af1364819dea29f66ea568fb5c7194657881a4ccf48d0743424711579d27bbc4a73459ab31fa57873aaccd6b867946cd25d0d3b4fb39de2c5)))))
(b 84
(b 88
(b 188
(k 0x54d1f35d7a5db74a30af819ee7897a9994ecd07d8d44f035a8c0d3f6b8297232ad450328d3350de2c3206619b27e85ec851340d259fa3e026c32f49eb9)
(b 146
(k 0x2e63745)
(b 111
(k 0x2ff4f0448557f3a5af45112425fa89a2223884cad35475035fde353)
(k 0x57b2c475334acbe1e37f4ac5f2e53390a3f2315e2e42ccb5a9a66d7434a7668a2dfcf15bce340d1d59d575053328c35dc290aa67897d8709))))
(b 82
(k 0x17353061c86a69995a95c8d1f51454d7217295d4c8f9c65cd1587090d95c95e6e9e26a94638d1f2e4fd61cbced)
(k 0xcd384fd4354547c28b0d8492b91a6651a5ec307ecbea65152b434ed70897dfd1d53d574cddeb93c4869965d845d133ed5e9199a819bad73543bd5efd5e9e20d797a4651c7d0d4ac425aee33c5864b)))
(b 74
(b 109
(b 88
(k 0x43419dde23f454494676aa615074198ce2e97a419121d835cfab32f49f2105f9097aa29da97a844bd8673)
(b 72
(k 0xcda1cbf851a4a873f65e918cce1)
(b 60
(k 0x3146f28c365de97946873b4331362b9468481d8660503429cbab18750e8911d2fa5e768ae5183cb150d2851d2b4ded5)
(k 0x3bc1fa89354bd979da833856310c1fb531d8c51bcbd15884b14d12f52f0e8bd29ce91985eb9d6647c8fd151d4acbd2a637cbdaaa1))))
(b 129
(k 0x3741ce06679ee2d98acd25ce111f3349734ca32bc3738526bd0ba669de9783f6a65d43813d676319c33a7ea1876d4d2f40c9e99c8526246890cc258aa3894e66a1c571da334979794e93384e6c3)
(k 0x375c2bd21c17b2f71b0c3555a5d81e5c6a748ced28d870d0b3ab58a598a9b8ca2b75233852b5e884cad4121a95a3f4509359cbd86fd)))
(b 109
(b 88
(k 0x17d213c48947c55d334ac895fd1d4c68aa0899d8d7f54e430911fa2874c251f90a52bd05ecfe4289a3ea0bb437e8e8fa4a166c36ba0e7e99e1e27d47d7b2f)
(b 112
(k 0x8f851e1ae537c39b5e126d354ed3c4d111f90a8295a3abd)
(k 0x11f2cc8954d0b3bd214bc4316c831cc05fd4f09a9c84b6b188639a168e861a3a5b1cd7b9788111fc6b0c5fe130d3751d3b68a30e568713f66cbd90a821294cf1b093b68ab181e58a5b2f4831ce5e6f)))
(b 129
(b 112
(k 0x26b21078b3ea61eecd40e8b09081b3e8a83a56d12a690a0e3f51f40d0a41878c8526bd)
(b 115
(b 88
(k 0x1350a2a3ef63985f90c251f58c4fcf138c7d9098abd048bc6a6a2a3eed049489123c8e67683992cce3ed0947d0348c734783ed4d7b2f)
(k 0xeda996d45364e32f428acf398a73b484b349f4bcd94ad1f34cb6873bce1))
(k 0x81a3f21384cf32cc521c2d9262597a7099e39abc8d086b3d6a4f96683a565e9091b433e42ed3142d50390af526cd)))
(b 149
(k 0x266a98debd15337b5417a5f49a1690b344bd964fa3e5ea422a65b4ad21438a3891d4d4340d7b2132d1d5041568e71891b8d7b2f49b0c266bd42642bf)
(k 0x126bd314425c6c328abf1236199e5f9aa24ac3334d5099c9586749be72c2499bb54f0d0e15e9267798a126bd6e848e3e954ac76a5e91a4ccf6184a68aa0b44a73b57efd)))))))
(b 84
(b 244
(b 200
(b 169
(k 0x23e72cecff3f5353b45c99a709ae5b95e59996998a3cdd3b44c4b5455d4c4874cd8709)
(b 159
(k 0x4de3ed51af2d46c7d88fbfd1b5cb0c5ea320c62eacabd8f90e98a36dd)
(b 179
(k 0x96a33548132c8d21c17abb6a9aedd098c24a7374f67db0c6e9a6132abaf4c696b427490e6185e986650c39bcecaf3a4f6b9)
(k 0x12d424e540cf737428d553bcdd5e883b64f72f503668f7424a3375033a5315c91b3dd313fcfb40d86d7))))
(b 188
(b 179
(k 0xbd6eb2ca907b5396a5b83a90a81194a315ca95eb54354695e88e946bd53e76b6ae45ad1dcfb1ec1af61ff434dc788f643d1ede718a32a4b938e821e25d12ce315c872a69ec3)
(b 159
(k 0x17a56b553730ca915ea1a4696aba90a6e30ea6b9)
(k 0x1b2cd172669ee6e8c32e5373de621c6c3334fb212619eeb940cad41e86d73541074db557a5b90e7382f5526f9a49b1aa7b21d720bd5493e4dcdcaeae53114691b8d86f1)))
(b 176
(b 198
(k 0x4fd0d070bd3da0ef13f41ecbd6a9c21e27b384a9619971f04cbc51f5e9525198613b70a3ec3554f6b9)
(k 0x13713b839ba6fa1221d86f13f4619ae92923989fa1bef19dae4ad0f12e4fd47e461e2c332ccd9d95a26d4330cd73f57b4f))
(b 180
(k 0x9dd54f10f171acf354cd1f043572cd9194625a3e3f4573bcf112d535e9db4f)
(k 0x11f65d3362d6b5fd3159c78a5291a869881ef16d52e4a32a4e18fd050d1097ea36989e2186bd28e6a1ee78d3d35918b921289a6af119784a766f9d30d376664c42f5e2a8cd53b8ed4cef)))))
(b 200
(b 159
(k 0x354fb21c90a5ab907b4bd7a6590e70b741aaff979f66ba361731b4b54d4c612c3)
(b 179
(k 0xe357af4719ca6597ad528c5ea129db0c0c6991ed2f5e98615171b0ce53561228dd20f6d530c8724e76b9)
(k 0x3647491d4a5334deaa61a62334c3979431334dd0e9893349b344dcee5c926c384b5cd54453b)))
(b 188
(b 109
(k 0x1b2cd30cdd3941ab515ea5a6f92184986f1093d8b06fd0f1619ee8f88623ebd35cf139d3121c93428bd3bc93909942d6dd3656f60ce58f99a49827af55d485e33b)
(b 149
(k 0x24c23e936e88f9ec6328c47d3b42aa5076aaf438c697b8918185798e22439aa96a76cd05ea7c967191f4ace35742ce86af3d8b5c7caf5455d38d521a4af21d032425593d26c3)
(k 0x262839cad507f9edaa9d90edd0d9669666fa5a7ba3e545434dce361881b34c347cbd214cad720657824e46c36ea86549c60c33d97add2acfb1113db8daafd)))
(k 0xf6b5d056f0f14cf074f5fd675ed1d0aab86f625b2e76926c7acebfadf2107eca6422132178a6630c5bd3390af47b5063f5b))))
(b 149
(b 188
(b 115
(k 0x26f2144d230cf26ed20ff5d485ae5ed0c9bab28fcec566ea67a46aea626b9c7410a15e9663d869a1c7b6ba6351109a1a6a7ba5a37cbda889b5ba060b76f2dca91ee3f47)
(k 0x25a6d6e4b8c65399ed51eca92cc1ef1d839aecd40c3168e3c95a83842b5536b91026a9712e4dd3d9469096e1ce97204d526cb9474af3745cadcc62dd52bd))
(b 198
(b 76
(k 0x91b54af1ba2471947daa7d946bd2cc155ba85886b911bad85e94262cdccf8c8ad934a32863ec3)
(k 0xb1c64147536299e136c3151a98868faf507508964c86ad6d0b5b9bc355535e95e919ba6685cb9caf374d533e3263))
(k 0x5bced0b4dd2947d6b0356cebb2e45be6e98b0cb60bdb3cdcad41d43191eea1a62aaa121cf7f59e6b212262f797486a6b5ac6546b694a3f33)))
(b 169
(k 0x2ce8ea269ad4c30cb7adaf685ac690ccd2947c394ff6a986899da9a8b3ca51f345134d5be25a9ab45555fdd237ce5334bfaf6b49d29995a33ce94dae410ee9669c273b5e1345)
(b 129
(b 72
(k 0x849d27ba064bb342121d438664092e51ae450d45738a1ad72f58d5b55d0ea0b0ce1)
(b 60
(k 0x10e57b34dd47cf740ca72b49733c2129ba292e8fa663a5095454714573d0d1218b1d28e6eb928ea2a66b7aa2ab89bd1d6355e3e4dd0940d3148ce33fe86c3)
(k 0x1730b0675c97a99acf212125da829795e2e2cd374b928d7a431ce6189ea9ac69988fb0c4f85aa4a28c355d4533a66a085143a8526c4db0c867b)))
(b 179
(b 109
(b 210
(k 0x4742d86296cbd2dcd3318e6618a7284c528c37224b326d0b0d55e98a5d90cd33dd1533)
(b 198
(k 0x3165eb5886ad97a4c96e6f25ea909b44821a257a2e9666358c16c996e9467d8aea6d0b10cbd214a16a9ec73)
(k 0x28ead86aacb3b0e33557a83d0c6aa12729be81d1edf2f0376775b5655d97a42b1b16bdcccb4acac5b2ead8baded694c55d10f633a66745)))
(k 0x2dc7b39cbd025ade8a9797add3bce11098d84da1c7b7f966c3))
(k 0x51d55484242f78c9a28996d84d4d0b4a55727696a363961281a266e9a3452067b99e1f69b495472b5ab2f)))))))⟩⟩,
⟨⟨(b 62
(b 127
(b 84
(b 64
(b 109
(k 0x74a3c29c5e7b0a740b3422aff41d0d67859b3e12713647f9663c9464d9121e92a296f111d5b90c93b84ff0ff969e66ea3a78c84cabd)
(k 0x8d1a4952bc9b2dc26d6e59b34a30b35b9ca4693651b3c41cca7986966a3e599464a907394f16781472b84b94f1375d6bd))
(b 76
(b 123
(k 0x95a2ae50b98a9fa8f92aff08540bc43c4b9429364a946619670d)
(k 0xb342c34dd204f31be05e8508142b754e4a884a14fb0ac8141d66bb086cad4e102858a92b84a8297ae4a326c1730d539be78b0c8f9e2214652ccdf44502256a7504f544612bd))
(b 100
(b 36
(k 0x19eb3394953c4a308193a5e6f9da84a82b924e95a1aeb)
(k 0x4344ceee75833e12710f16194640af6562f1d6a0a669799e3fd073c4e53345b9d6cf9590c08b095e99a8690233c3930c8138888c9ceb2e88d1d))
(b 136
(k 0xb74eca3274f52cced059a04d25191d47d095c8fd0f193ae51d41caebd)
(k 0x10acf1274290275af4282f500bcf9eb2ba9840af4eb102789ba518ae8593b1c21b451185c99ef5476a675842aeccd2dcc326d073ae4e9d)))))
(b 64
(b 108
(k 0x66832ae4555e98a38946890cd678cd2057a274e27ea4433dca668f262a5c365021bc7128d0d155123e8eb4b8f29b)
(b 48
(b 111
(k 0x47c2233d4ad413bbd51d49d2133c949fe6ea0e68bf4474d25192e40a4267bc44da76a086262ae494a5a85af6cfb4e92a7676b2ebfabe4d51f3c64e1a31f425353c517a0a4228cb3375374a656eb)
(k 0x17278a1a7f9465799acf0cf8a8ee839d65c85c99e713acf2172d93348f25d36c50cd3b8711e4815c88fb95d6b3))
(b 78
(k 0x3752e4aa9cb33344a9ea869fa758678ad213ae2ac53449b0a73f4f195a2a3f5073cc953c50933c5647d15858345e6813c642bd)
(k 0x425d6b32bd070814ae2a4487f98a713c8eb484e14dae42e55f5ec56959e68e8f119e1e25d3cc815c994d14ed5390935254753443452259a05d6bd))))
(b 60
(b 76
(b 99
(k 0x172acabf2b4bd4509c1ba272a97283a8a61a1ab7c9ccf0b93c98a338939557a4dbd4253452f5ba5ca1a5a99e4358715)
(k 0xf55e98b6508526d8a579274ac950a33c666689baf55e9dc1dd7a12abd285be938679dd153750d49d0a47c47caa84bd447d46a2c9d8ab9))
(b 70
(k 0x18af526caf334eb1461454cf06f50f199a3b533b88ac74f53ad2abd2d4b71157ab3e0bd45e5e4be2a8da66f5c184ce52f5a9a0e8eae4ef)
(k 0x10abd079758d246a9d1d1223c91a0f2972148d5384b9e53609784964852bd1d1457a77)))
(b 96
(k 0x214e112b475c277414eb0c347cb9435153b941255d6bba0a6f29c214c58492a11a86ae4958a8752249b2cc9521418715aba2222b5715954ee7b)
(b 76
(k 0x539dc7f3c50d57c0852caf4c34083d576855398a0bb33d6395c145c97a629de4abd50b2752730c2ed2bab93d8aa16a0a4e4f50549d8a7a9dcce2b)
(b 154
k0
(b 100
(k 0xee7f0cc9d49c670425732b2785cadccf4eabe3f84099c254cec52f4335e24eadcee2b4143960a59862b3d054aa0e24e8f2255f26d055c90c1729b3385e98b5710d3397278cac560562cb14feeb)
(k 0x1150b966aee3c93683a3a4b878c547926d073f50a9d1fc434aceb))))))))
(b 117
(b 64
(b 109
(k 0x1e5ca9fb4d0d25abd85a0aa16869d64f0f24d912b70e9368849e48f235ca4d884a5ccf2261a43)
(b 151
(k 0xaf1334848685a1ab12dc970e54fe228699e95097869ca6e98eeb09e6695ea7)
(k 0x2bca70a73952b6399a23e432ddba694248498e469de4b9527e8bd1fcfd29cb76e8e5579dc6ea7e7e9be5e94e5492e869f6eb099c24b13fcf522b0d41c9b6694ecf)))
(b 100
(k 0x10c9584bbac4f35cb11dc33e6e8d15c343ac772bcf315b9408763389626b9e272a1a1b9152556f330334b8d219af1679ca839ae759f61eb0d3f57710d1112b84a66b1799fc424ee79a3aef)
(b 76
(b 109
(k 0x84c144ae1a77bd53357d1d21a77a7f151de72a0a4b91a5390d4262aa149d0b1ea6e95e619e63785063e778e9093c51d374e53cd0733e1a5b)
(b 154
(k 0x77638ac7f10d6394620ea73ed5e67a125b)
(k 0x79a9d0d35cfb28c2c4b63b9051dc954bb74425274554e23c51589ae19c8d4cca73bb0c8284696ca75886e7892a08d9b954f934c7294e4d9de4696ceec7)))
(b 118
(k 0x4291a3c8ac3ad8319a0a7a8b977a4e186eb46878ccc55042466f14ba9c0ce3ee50790e9ca8d256ef3b96c43)
(k 0x851dc97414b71832d83cddb270b98fa2a46ac425e84ac6712dbd6661335890c46ea68ea42758c33cccd4764e5b2668aa3aa186933285de6f)))))
(b 157
(b 141
(k 0x1e6b5334d72f431e4aeb3641ecb96397a549b26e9c31f)
(b 169
(k 0x66ad435e12759fa929e650b0caf27624e8b1ec63639d6689eadf)
(k 0x1fa8fb0c6ba4e8f9d67a9fc2f4d737cc39b889ced215ca222763faf4b52dcb931cdd3463e79ccc31cdf2e5d68f87598cc3284b7689663fd09474df2ecaf47cb56b99b25)))
(b 167
(b 97
(b 141
(k 0x70b3c549e64590acd16ceb09b7593a589a6428b6c73bc69936385164e966428f65b8b6b9)
(k 0xeb54b0c8d33cf3344b935c7a96e798b1679be0b6c32e5e26889faf4cf2e5af330b37899a6b87590ab9334c32dd9e116c326cc72edbf0d172ef))
(b 107
(b 141
(k 0x3d91611685868a922dd657b1ce135cef1164296e508b66bb343c9622d9421a68b3d952b9)
(k 0x3da9db28dae4df2cc8da2a5cb34539ded105cb0ccd38b5c1eca9274b3679864d9a21424590ab9345be1ecf52a4e1335af0d))
(k 0x57af40eabd7294ec72dcef09fbadae234eb789bea6a26689e6539dec31ca539ae7a90a152f13d4d730ca76792b3d5e62d9decd)))
(b 107
(b 177
(k 0x41485434fd3d4689ba72c7cd70a966c1c9d0a77a9ca869da7ebcc3a4e54358e61bac29cf645542469524e879a149d43516b9)
(k 0x14e77ca42f4a779972599aedd0dd538b92ce4a5ea8e6b9deff0cd779ba5c94f0711f6f9664285cb359e83c342c5ae639da9fa5eaa84ec0cf3374a93be3e3be2a08bc1b1dd6e5))
(k 0x5bb34f337c99b64ef23e6b9de868f12e5be748b7799d6c30771fd379990a839e65ca8aac86fcadca1ea5b77a3abd))))))
(b 117
(b 64
(b 109
(k 0x5396ccf424f90a36c93e848b27895e7499a79a0c7d12d395be6797a9511d7f9e25799e7488acb43955d5926ca3474ef84a0e7d9fa296719fa4dc261a89)
(b 118
(k 0x4fc34891a45792a51a1a4d93ef13f4ef02d9d5124f9e648a2aa72425792a8694e1d32d3ecdd29d0d3f512eb)
(k 0x254759de79a1aa33f4f129c3bd2271912849f6af1112252d7892a4b59e6c9de869e621b093cd4ecd)))
(b 76
(b 109
(k 0x4551ec329cdd49cf3214219e29ca0a79b944e4b6ef18653884cae0a4484e0c32d9564e9c81c586438a99f0d)
(k 0x9b61b5c4cd86729ba7794654a544d52741586799ba9ca9caf0a743586519ca7d9ba5484da9cdf3f49f1c4f32bc853bd8e77))
(k 0x146215052e4ef49c3a95e3e8753bce528d12489dd8e5b03bbad0a4d92a47879bac8f4544f0af429ddca0ee2b7790d334fb28c0869f78a66869d6c33bcfea9)))
(b 137
(b 118
(b 84
(k 0x1a49d2047b4741951d5e9be6310a4dc3415f2b75a4288896d15214bdbee5)
(k 0x17a772742e49d72a4a82a4e77a1a7b244204df6986fb94fd5993e79a220e56fae4fd3cd361724347d274545b3f44490272bacef5ea1a63))
(b 64
(k 0x22acd10d344fd539a6799be519b2b9088a0a8aa04a7668d73f41f512a73c4dd579d623e34b942132da09e68eaa66fc94ef11279916709e2a73ad7223f4137cef3c515105454ff113ad46bd)
(b 100
(k 0xb9334c33bc5c9867599a57966999df0909e1dc8b334c34ccfe759debd)
(k 0x29d9a9d2f4a32bc570ee3f88ab0cb93853a518ae8b3bc5b072abcef3757a1118a9fc7511545c34ef3842bce1458b686a6668a9d860e30d184e51e62a97ad33bc3f45684916859e68aa9d727b))))
(b 107
(b 76
(k 0x61c146d49d15085869cab9042a4e8296d8e79a7270a9c42d4e4d9e63f93e83966434f367a741732d30cf333cfb6f9665e9ae0dd20b1d4e8b)
(k 0xe519a618fb759fc572e41ba5d539ca5b2dc2a49d6682754e4f19c9b5c8b675a0c19a05c24e128d154bd3a1fce53b4a32f552236df3fca326cfb2cc85334868ce548b6e515d8e8b))
(b 97
(b 167
(k 0x3ade23db0c9d384414f6548a9458b635c7131cb93196f33166679ae6f88b2ccd726d870d0f15ea0a4593a679d6256eb2149b4358e20c631ec8b5cb9445572ef)
(k 0xe92dcf32ecd91e66fae44a9e23f9ae12a5b77916bd0a91ec9f3f8b65c9e63c61a75b0c47de217b1f37c4ed7ad72de6623ebd729d6116df2dcd135e1afb))
(b 157
(k 0x78b1cd13cc9b34ceb3f4dd394d73644ec715c9c2639ca548febd0eb548f60f6df3acb786b0c384a95e99a1e2a961892bad8e91)
(k 0x3acff344ef274e12ccf135c18d024e95245867aa49d204a7789decd066aa4fe6b94e758ee688b6c3))))))),
(b 137
(b 97
(b 171
(k 0x93976e73ccc143423e2acd25e98826c1ca121ca9ae95a72a7e116b39b99e4db548a8871de625491628493264a922b3589b0cbf)
(b 179
(k 0x3bce741cf537ccf2cc479424597a59952c31fe7297a3691a9f85da3cad21caf2860e4db54bf)
(b 167
(k 0x11326c2f602f532c46a264193672c545c62a41976579365fcc4ad)
(k 0x45b0cbd39529098b564e30cd586a7e94a2626caf33e0f3510d989ea729153d60e669de5fa272d1293e9ca105a09eabd89821d9645b0cad98bcc93a5286a0e7a8712fcaf3bd413cd0b98a2af7))))
(b 111
(b 127
(k 0x11107eb1a819b8ea94aac3ea4a1072918e223aa6a26e1210255c941d58655cd5097fa3f5d46c06340a64c3369368f8eb3f081849e6938d28d8ea77b942bc895f8ea569424791707)
(b 115
(k 0x62d0c973bc7a91e45a6e3a8ee4b14abf066d8626369563151b495152ac759b89ba5d3354c25cee408e2c52ae2293)
(b 121
(k 0x1ea4f0f54191615e8923c8b204c6a51ac7725ca124e79a124b9ee9ca861b5333049782a0e93)
(k 0x13f5352d26e052be4c6992548925c93798eabf079c94c6259fea19374da124987e9e7374a58a1fa7d24d1f3bd092fe9a0b2d052b31bccbf494ef89812dcf1f2fc935360eaf))))
(b 132
(b 102
k0
(b 115
(b 100
(k 0x8b46d3144421aa1988fa0fa36c9cf54791725)
(b 88
(k 0x889e50d47d3104d46c6d43b2c0ab93d453d4391e1f8b0c16660be23a848f7aa3f25222479ea998f512f9accd1353cbe5588f15)
(k 0x8f91698a225252b54d114bdf21118fa85276589eaaccd086aac9a3ca2646a841ae4e7aa3e4a87)))
(k 0x10d60843be5e6a6a2a4dabc8d2125594254982cd32cb3)))
(b 167
(b 115
(k 0x92bd4c532c1cd4a4998b1522d1f04d668f9628f2479524590a22aa513d0547c7722d1a5f1eaa1a3e9b8b0c954b4dd5d32d1f868bf286b0a22933562a6d)
(b 112
(b 174
(k 0x6704f9ea428324d335144f5aa1cc6313c5ba2a429995ea5)
(k 0x1b59a4690d55c947125ce502fc14e6bdac69095e1b820e1acd214af27a6c66863295068f92e09f3d4854943932f913d31a3e7e91f3e5ea8ca42173a097d494860a67))
(k 0x8d3bcf543418d1e549ca4b836a1cab235155d93656b549312654b342851a5d93611ef52848725ca93bcf36295aaf)))
(b 174
(b 127
(k 0x99284af3d4bb03fd568b409325295e632b4890632784b9cc6316c892ad4a35976bf)
(b 115
(k 0x25d7e47a94bb17e991ac7722ca124a7f92e9fa3696a3e06d989cd617b84bcdc434da16d0d2d1462293)
(k 0x7bb04479267394242abd1112c8d02955ef5428cf39d2ebf017ca53991249afcc523ca122deecd)))
(k 0x2b497039a14a15db54cd098c7d251cde6c31de5f9aa5599a97925304af4c5e6629ca83a2289))))))
(b 141
(b 118
(b 169
(b 84
(k 0x11f1092b48a0ca85a58b643936d51c47d3342348121d0a2b72b5151942d1f4c5e62565b1948d49a0eb5)
(k 0x12b3b99c5b0bf18ee63bbe49349c33932548ee49c544e4d574a3e96c1c1ce726285b3152b3ba4ead))
(b 174
(b 88
(k 0x18290a929b99cad097c5d825a99a27ec1334e24d9cc212cda2a2e96a6e5b)
(k 0xb48513c214e62154d2d902a528c6b11f27946958e69904b8fa4e5484f42a0e518a309ba8d7a4b09ca93ba2c81839b5497234999e9162da6e47d372649b16d02524991c49522c859682d9dd46ad))
(b 184
(k 0x42c3b9264ca16ad21d210a8c0d268f95a83847e424297cad518ad6a83baf4ad1ef2b41e5a8b)
(b 84
(k 0x2541ff2d4fd1b3a91b4a87751af4852a442a527f936b50a2c0cd2518eeb30819f946959224fde6c1)
(k 0x2da94992f43cc9924d822d9aa5991a5190a632a4ad095799462a2ef52cbb6a84da657a3cca4c5c9128d82599dc122a9bd8e64c8b64d97a1527714c4a982732c66b5694739)))))
(b 127
(b 112
(k 0x6323ef92be8fa6ced4e5271e441af50704d47c9e548be3987316d4b15)
(b 100
(b 169
(k 0x3bab50722c06b1f5b96aa315aed2327fc54aea622a68b95a2b09)
(k 0x13f4a509335374c51b1098a8320ee8b47cad519db5d2361dc9b8fa62318ce19d0522d0b8ad241131f23c83568519125d458c6278ce1dc672d46b8aa1499))
(b 82
(k 0x28de683a847ca7a97a42a4a7221516bb2ad27146458be93a5e369121131f485494e52f7c810ae98f96aa383adced)
(k 0x116bd0fcbb28d392653120e8f96617a33a3485434771cd7610a5d22cbb13d49264a51568faf56e63))))
(b 121
(b 167
(k 0x4cc9fa96a1cad4d4ed3157d211335a8ce95a262272b7c9370d041a7d7e978b9ccd452d52715)
(k 0x4bd1720a89a6227f274153149a5b034a50d2262dc892f64e7ca728697e98bcc41d0a9fa0a8b84fe569341c9f2a62af7))
(k 0xc10cf2b67e42a8c994344cd168fa8297c242d65e82a1a0935ec150d21d392a4631055e96a8690e59a2d46ef4547ca0a8f9663c93676a0e0e6c133c5b4b4818a8f311f81a0c972545d20a935e946bf))))
(b 121
(b 151
(b 169
(k 0x12643b1d2715698a6e44a266098e8b0f79593194841c25314a66e89a16f9060d853f5192976a6a2373945d294ad8f070ab304b54c66a292b53565231cb57fa2725)
(b 184
(k 0x934199c7721ca913392952db42c44d462be51ced3f0a5319063bcbe0e6d831a0c775eadc3067698ad2498a976a4a6d89f98c811ad7a8b)
(b 154
(k 0xaea0eff4443e4bd88a929d9458395f294d497a7e89a333112252a7e7c82d90f294fd0f4d6a689899c253b31e331b0db31cda9997a7fa266095e0875ae34d52265e12948a7e8731cbf44e9325)
(k 0x305265fca4c55a52b17b3b3e4256269b95660c448995b1b5336d9129dc944fdf236a4a0632f98e8b4966731))))
(b 155
(b 165
(k 0x4a6a295c341466339c875b95222d8e49c9ced10350d2939d2db782265a8324d1949d7e578c72fce724e8b15)
(b 169
(k 0x57484cad0b3e44de7f1122c213452be264f84d42477224713053f27cc54dcec4aed2bd913314c77c91a499133149f304892362b51)
(k 0x2f54af50134ef059fcacc51254693662a4e9322aa8bfc528ee8c8a6bfd090775ea1238cfe0a4fe4f3727c494f5b09fe9f93e9c9455852b4e55b52483133a2aa33f3fe2b13)))
(k 0x778acacc722cbd09ec55279a95f07)))
(b 127
(b 161
(b 101
(k 0x21a8536c244dd7f1522cf317eed41c09931a050a618ea468b2a4a81235e683af4ad04c93ca549e4a8aa0e20a6b1cd5ac7)
(b 97
(k 0x57b7c65a6e3ea568a95b5d33c2162a8da5610ecb6795b3f0b32d479429064782d50a871868f6595b310630d63e45a7e2845b62e2a16343adcad23e4f07)
(k 0x12e6d234ed31c6911f8aa4a84892cfd094c66e850b78a8ce4589a3e9dacf0acc550b07)))
(b 165
(k 0x454fd26a5f843c358e5e91a8aaac8685d9431f4352708b4f44b8a95212f5b98ca931e3e01f8bf5f31ade4e857497aa3)
(k 0xe94b8fa42cfcdf4c49f3b418687849da6395a24a849da871254395a85b1ccb79916ab)))
(b 135
(b 161
(b 118
(k 0x4961af31b479a3e8a986a1a4f134dc256a942acd31035ab57a8aa62a310d95a2eb28ba51851a2e86d263e1468ad25654266e9b)
(k 0x2a5825e956f326cb30935e9828691a59946bf06952a56798ee5187e2129b4dd314eced49d1b22c16d36a34384d0d29b46ca31f5521b6ab28c23cbd34a2a9b865519174ae129b49d26c3))
(k 0x1d2c3214215865f95130cf72a2f34be26c126ca30bf3ea6289936518a89f242916db26c49c55862e838bccad44c9b043b0cfa5aa36ae936856388aa26458fa7ab0c7cafc28a46a2d0a4bb1d670d))
(b 143
(b 117
(k 0x2f62289cdcff0af83857aa62a7ea4ee713238b1c8ca66146792f63e56a4e83bccef0bd3ba4e4789ba3e2a4ddfe8490e7a9fa28a8fcdcfd49cf521c9b3e636c3)
(k 0x21b094b9a64297ac32361e64708d49eba89cdd7a868ba4d96a116c34559e5688fd0d3949c2b67ec73ccef2fccf83a8c4b9467787ecdc1f55263c351f2a250867c548b2151f5494a4cc4d865fa0eb3))
(b 151
(b 117
(b 193
(k 0x32c6d424bd1133ea1238a1a609b6af2126daa50739c13b38b2c7941dfe0a1a4c4c4b18d2a126cb2b50760a8c2f6975494a4345b4397a83827a4f86be51f155072b4794c85696c731c47941d26c7)
(b 169
(k 0x12e848ce7ca1c6324c88aa4e708760906478e23b92aa341c16d265493243a264adf285a0ec7)
(b 177
(k 0x4fcee1975d7aa6a89a4fa315d8fa122a4c328e2711)
(k 0x182c72bc2551faa9827aa4e47aa247cc14d53943c8349d4697c4c24d13638f547d5e47c4d3d4c14c546127052648321eee54a4e20acb49d1f41cc72e84bb2cc741ce6ff))))
(k 0x21a939fa12ab39ca941cbf043916c37f9f294a1a56a0ea3234af))
(k 0xc339d3f10d54b14ed21c933bc9b304bf4a408776a2a9b1f4b33158657bfd0710e479166098a56a0ea3))))))))⟩,
⟨(b 112
(b 72
(b 174
(k 0x819be8f25cf709097ca2a72d4334812bc97429c6a516a7ba066f91a60899a14cd25d4e93)
(b 167
(k 0x1273357d1f3e549125afa83211c66787e829273d0855294e10aaf2ccb52aca7505eb45)
(b 181
(k 0xa2b7d033a447e72a08858c91f37d033a68a71abd2110a8fa06b9a4282ad420a975996a2c68cbd50557a42202514654acf)
(k 0x86a4a8fa14cf40c4990ac5906349364b99e10d4bb3c912545aaac2161a8cabcf73b))))
(b 60
(b 98
(b 174
(k 0x2f7333e5032127b9ba6f88981a3f452ce81a6721)
(b 194
(k 0x112853345d1ec4890aa304fa894e29cea51a067c8f741cf13952328c28ea303b1af487)
(k 0x91d150940c8956d0f17a8ca4242aa6b1a1243d7c3b4cc2f4a3a9817d2651a1632879f2ad886946852f4fb40c33d0b23a2bd52b)))
(b 88
(k 0x163519765a8f6448ce5390f390f655946778848beaf28ca78c84255e51a14a7a2bd5210f5429be53a662cf034ce4315)
(k 0xa309b908be51aa6338cd28c891c441c9e51af54e832ac6f0854d9be909126791a3d54e87)))
(b 48
(b 81
(k 0xc933c712ec9b0638fa12679fe3ca02af254ab1ec0df2357a1c970811bc87389ca14693bd46f21deea50fdb1a0aa9)
(k 0x93aa4870b1984a54057a28c694890f07484166f74794a224969127b8ea4b8ef51a3d7a43b8c969468b8bd26627b26b1a4e8f21cf9a883bec651a3e624d88f8085992e579468f21e42cf))
(b 97
k0
(b 54
(b 111
(k 0x27a53c1c11acf4a873c1d2d2ac83a34fb3c55e8f1746f071a0d1e2e8de0ce3a92c7d9bd0aa5)
(b 76
(k 0x1232a49120cc9214b53e49b)
(k 0x33c85579368f2d4872a44890a15285679366d0cd4196a349c667956599363588cabcb316654936cf47c545594a11a4db3c791a4ab2451e4187aabc515eaa51b4b52ac58c56a921d0b09)))
(b 180
(k 0x14547cb52ac2729d054ac2ad7a488f252936848da13879175378aa4c87)
(b 156
(k 0x33c5a9564ba14df10a4490ea4a1aa7)
(b 216
(k 0x25d7a418143b0aca91ec4294e7ba33274242594a3d90a5390643952106bd49bd4375ee609526fa06224e32a54f15)
(k 0x14a97214b52448f3d4b34147b2a41752682a2a47966429535483d46f4299ea52cc3da2aa910644952a715ded27)))))))))
(b 121
(b 88
(b 111
(b 163
(k 0x14f0a57492a538e229e123ecdc9087e8aa4e9ca265a9354f527358afc853d84d4429642338b65094f45)
(b 155
(k 0x16c9f29c8494e509f67526e849424091622a5ba2ccc5158a4594297)
(k 0x2bca73944cd4ef127cb512d8992e45a464cd1325d233c68a92942e93ec3c54e4496a91a5a2673b8aa0a09f9698ca129ebe9bc2507)))
(b 107
(k 0x4544291b4498a80ba4db41c7794e98a4a809ca839b7033ec1c5b6a8912af94e12f514ad0283851a2ca749e8af70e52e87607dc0e8a474ad1662a0b09)
(k 0x3dc0f236a8c1e489729eea122dd2bb2049b294a7084c650174a1a92a2e53a06af3b4db25cab)))
(b 100
(k 0x29dee74accaf15e8502256ae52be120d25ac25852ecc57bcac24ab57b9225781132d3dd0d28d064591e35acc4a9124890e45ad4ab64c1c4dcbb2d48974836d8a51dddee539929f)
(b 110
(k 0x3a4892844fbdc8b4b50309f968e6598424e29f7b91655a06632d406384a7c9b74a2e2129f26dee8195e87)
(b 96
(k 0x974650911c8d2f43340ce529cf714929e1a8498a558aa469ca87)
(k 0x15eb316c8b28c448ea41916bd2440deb521e1278a0e9292e5387a96c752d4574248125c877ba1428dee628815a92e538de1ee44906219bca292d21a167c8b65398c8b5e90e9f)))))
(b 133
(b 88
(b 107
(b 72
(k 0x14522ce54155f3ec0fc5d2547d073dc0e2f78aa7d0327aa2a5e87)
(b 83
(k 0x21a72a46e90a7a8a03033ed0747c2d9da438e214f0d47d313ed2d5092ef7)
(k 0x142f748d1f243031da388a307542558f7614548b081cf52f4ad458a850d45ea43aee9384ba8c43bb5274acdb1ed16471038a9be7b91545d1f768f62a2f7404a76d90e5d)))
(b 113
(k 0x112a11159dab24f956972b4ac9da55848bb54e8f8515248946d42df0df225421455146d4f0304090e8525d4e292fd29c9f224693ed42f7)
(k 0x1fe974048904bc55be5391213edf1c5133fc3291e3d8e2509234488953ba55ec540c7493623ef72b4cb51956196732ac3dce2a122ce54f818e3e96a4a468e28532d5ebb)))
(b 102
(k 0x47a8c598d65183a65876198e6970fc146df3f4f7429ca15344b24db32cc51cd2e559bd15)
(b 110
(b 82
(k 0x3a50aa32ac0c6734299638902459ca559129f40cb512b6d91238996819fe728ce55916a7)
(k 0x2bc53895ba51f40d467ea465588fa24a71ccb35798c3a4eea1047dfaaf429ee4091a50a06558f72bccb0ac5b0c6469cc672853e5a9ec8b))
(b 96
(b 76
(k 0x12ef73f49f10d4489da1d1925d256493e10743a5ac93fc9721596af40ca52ac16c9e399be8c9ca3dd3eb5)
(k 0x892bc3f49f3dc8128dea4b95c332d423f0d56485648418e2c965a665589f112fd21507494970db4f8be959fe44bdd031035392e4f8da13d126f8bf1f609234bd2b54d3d28ced27d6a87))
(k 0x8f9ee972ac1234fa3c1bd128f8f68525ccb579ee5383da1c975a956a5324c1)))))
(b 142
(b 100
(b 99
(k 0x293151444f22c5d4bcd32140ef035090a890e93b8be698c64591e4b90aa3)
(k 0xc92d4cf40c62a1a4b9926998c23ec57491f649164b884a159e81a341d2672bd1740ec613cc93148651842ad516ef10a4b886a159e5a992818fd40d42c1))
(b 91
(b 88
(k 0xa2c54ab26ca74bca527c40d827da1a8ba4aaf33ce919650a1a4d90a749167dad4a301ea858269a4a2394e819de31891bbd16bd)
(k 0xc6bd32c7338c7720c8722c6097a8187748d1529cbd0e9033a4879e8e932cc52f4f6a1))
(b 103
(b 163
(k 0x14e8f0876091a6589ec54bd4960ea1294ef12182a5e65a8a284734862a93)
(b 82
(k 0x73294ef24ca723c4313ca1304cb)
(k 0x2725b1bc6b1dc8323c4a5fa92a8415969d8c5b49919494cb305425d84f4794e6787799653a4c7320c2f54e8aa847f430853d9064788a8747b234a713784a5a8fc64cb5099e75)))
(k 0x14338cf18fa2ebd2ccc92d4cf0bb53a325a90e919de6283ac1d1f42424e33233c57ae907d2d526479665d90732c6b2d48722c93539566499f03))))
(b 148
(b 97
(b 163
(k 0x17a8396c8f2a4cf04bd16e92d4f712b135e9569332477090a3cb308fd16aa97a6abd458a74c60aad)
(k 0xad8b891c7e0e8da6abd11b48caf2d8ee4190e4796a5488659854a3c9756a4228a8fa4683af4c92d51743516e906b4298a5485d5a843521a4a3d668b889a153f315074857af7))
(b 103
(b 111
(k 0x145544b7071ece3226afab458e06226e945cfd11323227032da4293)
(k 0x49b4cab3a413ec6528e665926748529ccc932d039d9ec47e0e86a4a55a62126d32acad81a2410b2db185450a8fbf4ff5299e036b1596fd3a44be528f9fe749cd265691e13939a4cb323cad81c8ce3))
(k 0x5447b8190249a2f2f0972559e629564893e74840d8d6b23094c8ce94b9ee47cad24e0614942ad4c92ce1a89)))
(b 88
(b 120
(k 0x123a8aa69bbf5174951341cf13ec25d4e3995680c0c5ed37416668c8854de7a2ad612d68b09)
(b 72
(k 0x84a0b0d10992cf4db23462cbd634042d64684a5e4dc64a7)
(k 0x44e0230af485434b529c24acf2252d429220e942cb41b50a896294e233154ec8d29c4dea7253c5075e96c465094b58a74a066fa4a468b540d820be2daf4871ad4ea1)))
(b 96
(b 76
(k 0x2324f27c552352d2150712d4f9fa8188e518becb1094fa8a5a9c6839bf0d)
(k 0x7da7d19084d4d3f0d41ca34b457df64960e314df71cf465844d4d23869b697a5a51896bece341e7a870c13ba0e478d6718864bcbea9))
(b 100
(k 0x21512152028cd8c6792e4790a2161a6090c4bd1e42a1adb)
(b 98
(k 0x4641529d7a7c98c718e24b93e19eb327cf6939064290c87036aad9e4190acb0cb378e2478428af094567a4548f25cc633c9f214f6419cc214de5e84ed8a6fa9847d1492af4c611296b14f65b)
(k 0xa310cbd1ccc613d869cca74399605b96a470115471235254343fd224a93ecb145afa4a86ab6b1a5e8c91e7349cf6bb)))))))))),
(b 72
(b 174
(b 137
(b 200
(k 0xa33566bdcfd374b930d112233347cdf028a1467aea6e6e99a55b5414586888ca6f9fa97)
(k 0x1c667054e55f64c25dee88a12afa667cd8d1d4d49aa9e06a7e9c896ce55f4d50d4cd4d95d6c3566a9ba4a96a8649a7e99ac7210c9d5d334999f64c854ce573d))
(b 88
(k 0x2ae77c65054ccf964d21107ab9ca78cf46e9fa629ca5c99a6ba071b0c3788515ca6566972ab94555daf090e2669ae6e8668b5216185e4f9fb3f)
(b 81
(b 127
(k 0x3c47927c3760a7fcac26cca3c93e5c55b4750d5dd141e71209ef117ca35f)
(k 0x8240ae427dca78a069aa3692a22cd2bc27f714368a96a6e8fb5cfd013e130d5ca067f9e2df0df5d87bae52b53e5a88a0627d2b1337ba56513b55f20e7edd))
(k 0x145eecd3747f9ca839e29b9be164c53fcaf434c337c3c8a2dd959a447465449023c9be4e8729e52e14506b912a6a8ce3d8954351b7289f906f724495394d52259a9f))))
(b 167
(b 129
(k 0x17382ccd3d4752156c4859a419be8fa3a8cd7c40d9a499be71898c0d0d42a3f45)
(b 156
(k 0x56d412cf3d5fd775cd0f4841c686bd4b1396b64dcc333d3d2e4e923ee537c38cdf9bc36e72b)
(b 93
(b 200
(k 0xe5b9c7cb13f4c333479ad266bd4bea56bf99a4ba66c1abe7291d59d3158cafc851b063b9caf1a4ad214ed5f4c73f0d)
(k 0x27b5765d4121a2caf3436b6aba3a61864c7666dce7ab1cac42a56b9ac68e8633bd5d395294752550642085719e29bb54f333443ec692c367b5f))
(k 0x71aac4d33c933c475027cf6e6b90893192e49b1438e0a4299a589e3571c655825e1aabbcc75628afb94e313171d5d722e90a7925655842c34ab6f99e7b9867499a2cf2160d730b9afa0b3d1b5c725))))
(b 146
(k 0x58d9b24ab992683892c7d0d41ebf3d2c413683b763e679aa66879334dd394df3561b45)
(b 118
(b 88
(k 0x9c8a23ccf51937d213e4f5)
(k 0x65e731956cf913f9ccf4144b55899a6a9be6e9729e9762b64bbccfd47ce909ab151f799d31b23ed537ee72b079b14e533485338b9374e5434f20c58f99af337cd54d86aaee0f45))
(b 104
(b 200
(k 0x62c35e688a3e7ea073f46c8fb94e930c27d36dd0f74fa3e3c9fa0a24ba6de661b8c3dd9a819c6d7)
(k 0x4b4ef57d731c6aa91f25ec72b60d0f53d1d505054cc26cf99f9d20fd28cadba27dca049467b2dc5e6679872b5051d4cdc6789af5b0f3b2a82b3a66b1abe6b92f21))
(k 0x27307334789ee7fcb4dd3145cc6c4751fa2ab611f6ad14f935e7210d4d9af453e5ea57d2b6e53d273834660a7b))))))
(b 66
(b 180
(b 88
(k 0x2ce4f4148917fa89ae82c2437c4bb389e4e9ca8fa4ec71032592e6ba3eb100a1c7450e85f15)
(b 186
(k 0x5ca6447ce537ccd639c65e98c4f496418c64498f2735c56d7a13f31b74f33fd0d639070504bb8c82629ae3344b35c563c9ca38c850ac66b1)
(k 0x2129d20c2cedd6386edde2a6308aac44f159ae9393a19a9d0e33cd366198a8fac43dd9a71c549621a6697af3394d731a84b36aaa765e9128aae44762abba5a79b8cc745)))
(b 156
(b 174
(k 0x1eb2d4d4930636ea1ab1986819273917b9ccf51d17f9e86692cdd37c834f4991717b9c6b2a7a2bb98a5c24dd3f6b72b)
(k 0x20ce4890adcfd679593a8e9eac738cada820dd4f9e66b9ca3c98a2b25e56b1926b10f559d354f6f649b2e87838eb258a0b5b59d3d54c264be588765c88131d3d31dce5709))
(b 216
(b 36
(b 186
(k 0x375ab391eb09334e320e628516e8856b92eb131c35cdd4299e5c85d90a4b1edc715)
(b 200
(k 0xc55cd39274b145458a2acd19e42a3e6192e5cb5c8f9627aa6286a0e4e53730e2ae3)
(k 0x8563ce4176a3271ece312d9ca4f153d459e7a53e2a7a831e1a899e32d4a55b38c3c5fa799be749c71b9cdecb1)))
(b 76
k0
(b 24
(k 0xef465270cd2092ce3504832ce8ca82b9847d8e3b266737b3d4b104f4e57a849ea588e325cd741cc5224bb234972b10a7199a0ca8120ce32788e469ae272bd434b13d58a272dd35ce311cf293)
(k 0x20c59e7a17279a3ecbb1cbd9c9da58886ae4c5334d738cb14568a8c8ecf50fa4491a12ec5334d71c258912e3a292c234652585e93))))
(b 184
k0
(b 228
(b 36
(b 174
(k 0x78d450d3fc4ae1a72a529b9e3092ae9ca9a8691f3c4ed4acff9eab6a29871b1054650a67972394f1335074352b9ecb453dde204c34456560e8a5cd4f1ba4ba2286ce67ae3)
(k 0xed5151f56d53504426566b9e28f91b275db73464514f6a0a5612bbfa5288d15418498ef529eab8c49ecf34d682869c61cac99ee5705236799c69d8dd21a799bb3b3c4e33d878ae49f435072158f39))
(k 0xc724e37390974ac770547c7aaae24cc741e72a095784c64ed08dd9dfa8f895c24f14a51fb991b31d1f5c55521499434e39ccf55b))
(b 200
(k 0x7edfcf547c9d5548fbb4669ca6298625cc36bac4b297281a369b98623aff6a816b54cd53411acdae8c39ba2735215c715)
(k 0x153066c951582a2683ce53547d291159ccf4ff46ce327ab98c67aa72a98a9bcc85375735882167b2544d3759d358acaced)))))))
(b 54
(b 156
(b 167
(k 0x2f6abccc9354d635cd214f57f0e32e4f3318e33cd06429322c5154852767031ece31dee0aa98e32e50d456b6bf8632e51537c31d730d30ee72b)
(b 174
(k 0x56cc7974dc832065c99e7ba3f3f46c4cde27bdecb9ab72b18382af69ea4c12c83b39ea2fa564c8869bb674acc68e875334ab21526e3)
(k 0x3c429259fc206f6830d24f97227e5a4ac5f66d395fdc66311fb1a0a3aafe9310e19a5546cdd4b4e513795a364eae4df318b3c1526c7079cad5753d1d4b5215053331871d8d26b1)))
(b 180
(b 111
(k 0x3751d1aa1372b258567f1d4b91723e9363f8f24a84c88e32a047f254797198c9f1724f9e68e9e2428e358c755fe568306e9d65a9f9157283a92dc61b5e293)
(k 0x2e5694940632393a6d869fa8fa0a9b3c4958bed724c376f69299a0dd82cace52e4d537d36c70963ca4a49849cadaeb1084a0ebe49ade9e81c6511b4c641b344cca2853940750a369c655a4ecf15))
(b 216
(b 80
(k 0x2e49b38c85335070cd40e7b1535c38e4e5790a3741312cea3c4751647938cf518526bd)
(k 0x2c60e2b31d152f44291530c1c441428b2513f87a3293e4b17217add3550a0dd429449d3f90e9908a9d59a439026b8f217475164692057a35d072ac790ea38d373ca0e78af42a93))
(b 228
(b 36
(k 0x4d2e90a99334b91d48d0d78497a3aa0a08577944ed8aa0c848435c68d254918a906709ae7989aa7d7a63)
(k 0xf38c98cb3cf447e7a6bcad3324c559263cb1d0710a2f9e249bb4354b956d194c8763a85ca0c814b4951399eaa699b8cc627b094151946c71c4471bc526bd))
(k 0x1450bd2f840ca28530e2a175627f31ced0ed42515af884cad3d27b15668e327d7a708669db074243dd0966c547913ebda298c82a56bf9e670aa613892cf5da334752157a83)))))
(b 64
(b 180
(k 0x162cd4949705d336126ea6cab1e40e320b359e8698a6e957152be348afa0c813cdc6188babd)
(b 156
(k 0xcd83934f337d094544559a8692acf19a6e85ce6f2b4e553869e6e3)
(k 0xf73fce5384973ccbd3743352da2aa66e9e6e30ab44881374f35e8be17a890c5090fd8a9aecf115668f65e9ba79aa670b8c577b)))
(b 52
(b 174
(k 0x13d41ccf38c619ae7ba066f9aa729bb450c32359e5e80a097c48b48135475718b24c8374ba7192a5120d0b631a41bb5b959e28f9334adc6f919ecba3ea28bbb3545355c721)
(k 0x1ea7b0f515a42799c695ad2aba0a92871e5ccd7cc244d9e6668ea2ea0e4a85d254834282688238944830cdc6bd))
(k 0x5e89d06472c42f879974e3589064e86e428ad151152f88a97a4dac64233115bd86938ccf2c48e428c34ecb1424f30ca0ba6e9443d394d72fa14588ca8a8c21eb4549cc34cc752fb8c567b))))))⟩⟩⟩,
⟨⟨⟨(b 72
(b 200
(b 123
(k 0x7fa1a899fa83a772d3dc2e2f7589fa277137aa3f3f0479fd865ca1a2bee5464f74359a14791d8d3b505eb09)
(b 81
(k 0x1c6ba3fad41fe12578e30325c4b8fe2cf234fdde81bf44661296a6681a2677b7c24562899be44a2a6687db7ccd44e12f7)
(k 0x1033ecff394819ef072bcdf4241ee84c35ea2792227e97779ca9304bbf5094d95e9689da5dee8fa06b918684a5a44a3e9f96a779fa22a977b9cae3)))
(b 88
(b 196
(k 0x92d5c9d09d5f4657f5cd1d0d1b1ce44f14f466ae9fa7315)
(b 180
(k 0x1054fc58d3aafd9d1d1c6afac715)
(k 0x9f153e48a9c67c8e28dce50947d415cc60d3937d5725da38a884b3d1f5452d38d8b1ee66afa830547455c12eef96ce4f5d59f684a66afa820979ccb5574255f4fec719)))
(b 60
(b 180
(k 0x19f4f13c25d9a428e215e85224911c49799ac421333429c7150979b9f63199e33e135f)
(b 176
(k 0x4df369992d33ec661abef54555747c47d51c1a36c58cf4fd1f46d07b19f739)
(k 0x22a8daa33955c7b84a59f673be6683a3eb9abe87896c0ce33dd3f23e429124b9c661bbe73634748191b47d153be6692837e1a4d39555163749fa8ba06ef3ed259ca3b5b)))
(b 214
(b 123
(k 0xb1c655b0ff929c672c853d0b3b847146642618fe7ba1aaba7e3367b09)
(k 0x242f74bbbd414f4e5494af41cfd3ed194241ecfd4d91240a12579beb921209e8fc256a4492e77884a5b0d1fd1f1099bc65be4550521d3d33409efb1c99b2144dee85))
(b 123
(k 0x90b0c39672a09a29eaae224d18ccb48c8f668a425892151a7b3f17390aaead871464e5a0a7b09)
(k 0x28d6b3912d6fa0e7ba121bea32bd098fa140e309adae612f3f4b672a0844ce5578c8fd6c4e937cf758e421ef154e67ab930c146f77798692973998c390a82e3))))))
(b 60
(b 81
(b 167
(k 0x2b90a323fab6b1a664f081dde8a8e82ebde425791ab14ac1e321818ba86a6f1523210d99bdd59a995e81ab696886bdca35c52d40c8d2be8af5)
(b 187
(b 184
(k 0x23e46c6425d9e6fa067f115ba9be09740d7b714575640ec690bdd0d)
(k 0x1231fa2c6f740d7a5799e788f73937ca307bc4e8a95ab66f8bd3f63292bd41035ed15637b99e7e95e92ac490a066f9ee998abbdcfd3c6323bd033c6b715))
(k 0x83372c4a366bdcfd3749147ce32bcdf40c4657a21b3b6f9467296a47c8d3960612144962928e33b23e8ea4a40d5193837d9ca390af5eefb)))
(b 180
(b 111
(k 0xb11e47d1128f972489bc59e2a831677ba2aaf8589755f72a4a8c9de07d7bd9d1915f3e9222e91cf127a4c4fd2e3e93f47d2225cb938d063ed2d3757144a5663)
(k 0x4b98c79109669f6728ba8d9c69b2ac13c9384a4e8f849d9d3f5151f8a89719d6291))
(b 117
(k 0x2b3093f53b3a52d3bccd47c38df2c31be3897271a3e97061a4c7f47e6650c932e4638ca0e236e93fce377af42252e66a123ed2d49c7dc1ce312796a7f2b47d7af7)
(b 135
(k 0x1de3faac9b2e471a2a5ca5c2bc977197209eef155271c526bd)
(b 189
(k 0x2249b0a2a7e96b34fecf2acaf0a3388ce212cf6695691)
(b 207
(k 0xba6f2ace52c47925c28d9e5a92e619fc498fe378cd25c5d44906bd033cdb09668e23c9561bcc33ed031e4dd2e4af20c3bcfa3ca4d7a4f)
(k 0x5152b38d6f23e7e98678a1281c6c4897a679e26192f3f0952257a4b922579e32d)))))))
(b 48
(b 81
(b 155
(k 0x27af68a28b1d939eafb051dc52e4890357d054e4f549d7b2d037b357a4b902788f651a2b3f17399abe5ca0a7a8fb4dd035c68b09)
(k 0xaf37c424a243a7e33903424cf379c4206f13fcfb99a1a7ea7e8d2122125d3c59e4ba7282a3ee504b5eadf40e669292e7ea4e9f886bd5093353f40d9e7f))
(b 123
(b 180
(k 0x1033f1748d1e446cb44ccf2870bd3e9d296884a459a449bc2becd4cd3d848afb965a86838d84f14de7e63)
(k 0x19af74352d395030a348cf19f8bab8a2a44a1a11a8f1fc953346727e729e2910cd488fa4a9e238cf740af49f5127ea29ca8281e5eb33109449467f3348d40c91396c731))
(b 137
(k 0x3dc4b9367da4a7bb7caf21a849127b8713dd8b13d3f4952725cfec307b974fe3c83d666c33dd1e1847f4b9271865cbdd12bd)
(k 0xa8a4a9faf43dd2e74912424e9225368195e1ec79071928f2485ee8f06f7ba257ab9))))
(b 78
(b 81
(b 36
(b 167
(k 0x2067b912a302ecb48127a0a58af4175ea3aa06b5)
(k 0x2d52304557acd7ba3e1e2cd67cfcdd314df40c4e64a8f96a9ea3293bec122897b8be3d96268a4a204a325c51246689759e314b56f82caa46f1945113c1ef19548de32906939757b2d))
(k 0x8aa0d6308c19e9d20878cfd7a629124f52b316124b22a41899a74f50f789a468fce481a7b151097a9ef2b25962f9))
(b 123
(b 36
(b 216
(k 0x8ba1b511c227a1a4ba2a68a4f2d22a4e9624689eaa49f0911a4a8615189e146f51b47b2a5022552f3f)
(k 0x72cb4919f251cfc4891a51a7f092129f94666a7b31091b950d1a886a4694985313c6e213a619f891175152c48f1c430de2bd27a4f51))
(k 0x612a48a8f658a729e82eccd3d279094fc231ed2da0be531030b34670f446115b8a4e9f92a6106d4091a2e8a23893c9763))
(b 137
(k 0xa0ac6b5093bee3e8b87ba549e62af44d9565e838c34f7518a34544b4bb7c0bd9ca2b634155b514df49d41494962f44f23c974147b0f69997a92a82b127458e6686a7e92c552715866c3)
(k 0x47cf73ed413142045da89462a4633746f2791f3dd8abd))))
(b 66
(b 180
(k 0x97058bdc81a2a561052e2e91a4b20c112b17d87baf5154b91a25d86e3274429060ea0a2793a1185fd06bd37c7926cc6b905e93cc50549db38be95a0a18a8921495a4419a5d6293)
(b 156
(k 0x48e12cf10a67a126198a212c5455bf0d141849d2489a28ab9458ac68ea7a24ce32e62af7)
(b 216
(b 36
(k 0x96af47797a449fa4e8ba4096ae3040bbd7a6fae45ea32212b986b3c6f85ac34ef7ea068488fcfd2b4dd2704baf5de9ea4e95cb5ee85)
(k 0x8312e4e9121b51a3b07409771af5ee8ca1a4b18a4191a3ca4c3dd9e7791a6f871a5cf747d076290d4648d25c834aca907bcdd7aef428851124b986469d28fb14471e52615))
(b 228
(k 0x9e49af5411197a92e5e9de5484bbbca98aa1477889869ba49986c51457a8be3d99e8293a48827af792a46fb1398c93a82cb455e32a0a7b0942842b7c779eebd5149147cb5424c333e2a2b)
(k 0x1074299f3930cef15b4e62b3d3d421509adae6a9cac3dd2e8a93a40912489512359e2747ba3ab1425153d50b45)))))
(b 111
(b 88
(k 0xf73c412d77974f228a3e379076311c282b1b1aa67abe42bf2b77813b941508c1d0fb3c9866f8f741a065511ecf21)
(k 0x335ca4ab3c791f42e867be51f48522630f72ea0c5f2e407113a0d023a83a198712597b38d212e4c68f03ece281259520fb2ebdd0626e78b34ef374fb40cde85))
(b 81
(k 0x2bc6d33c2be5a3dccf40ca236c54b50cf46a06d10af90922158af1c42b67ac48c8e2818917ba1a72838ae4af051388ca269a28d6796b09)
(k 0xc3109175c241926126c306646b3c5d479e4cd0289c4e95c8cd4246f21c5d23d0d38d9e61a6cab2061211bd3f3690ecd344b10ba259028f67833d9a6d2c52691)))))))),
(b 76
(b 188
(b 110
(b 129
(k 0x25602c3384b9103619726ea9c659c67dabc65a74ab)
(b 99
(k 0x196dd2d427e2a956dd458e6d509b9d4952c9c2c539c989e69295e6a85cc94cb374f97e8d5839ca27ad530cdd38622e3)
(k 0x71ae49534c35596e52ac8512d215721cefd3bcc371b3cfb097354f54a8d5254975c8eec5)))
(b 100
(k 0xe735d0b1117294e73b243cdaa7dae50108b789727d9012547d40cc91dca73c4b56bb0c3ecd5279e604f649dc9e8aa79a3a3b0bcab5085c9f4ab061bc72e95324187013552a6b9927adec86c5)
(b 96
(k 0xfb35d6ac938c799c26e83265b3735cfb3dce538cd5579e2c5047df6d75a9e2558d729dc6c307b9353d4a4c3324e562861b7602789e67d87d314c92d4f3214c327daa3ccc3494f7354af71956b9)
(k 0xf1324214e32ad4e6bb0d07083b8d9eb53ec1f4192544720d966996a679f6b9))))
(b 181
(b 117
(k 0x865fa7d7d264ab3a45c9d6a92bcb535ccb2842e5ee364977ea221068fbf5aa5f85aa84bf749f729152355173a572e5)
(b 112
(k 0x5cd8cf10b996a1a4c936cf30c1cd6a7499e4ba02d7)
(b 115
(k 0x54b3c9932cd71f6759c613ae33c59e658e33ed016b93451de27d84063eb56ba3703)
(k 0x1ce659aab5374992aca9042a7daa6b873bc52d38d113d4ef404d7679a6bb0f1809a6718309365793e4ca0275b2daa6c9d20a986b559eb9))))
(b 112
(b 129
(k 0x1373107fb0a14c512d43cb63fa4a33a9c21b5b5a95673)
(b 99
(k 0x7299cf12e4789726e93c5ca0a8ca8a30d2a5a9cc434b97999e618c37896a12b5b20d634651f515ba5b)
(k 0x64a14732d5010f35c99210a9f265e2cf24427ca956d2a369728289f26cc92bcb92d89527cb9414e6c5)))
(b 110
(b 117
(k 0x85789ae9f2ac5a9d28f9ae86a9c618e60f35590daa6e99695)
(k 0x10a4f92ad539cd92d4d33ecc32ac9121a3c43944d4a956928db0d6a95e6181169586b54c35cb3c10af12d5aa749b211f86b55ca11f42a5286ac6d532c5b39cb56ea9c24afb619bad7))
(b 109
(b 94
(k 0x46c292f321495659861f2bda8acb156cf4961ad534c72986fb)
(k 0x72becc519e799367594ed54047d9e294a36809d2649ca1925ab15ba7981aca51b30c4f8fa5a8e30d214ab6aa8433de61e2c33954221a8d9ca4f3c4eb2d4c54059699))
(b 115
(k 0x8db14fd35d033a4236e950a3e86b75130714c95618b4746c42d8b0d35d52f10a175881ad5aefb)
(k 0x86a8486847d3b0d255014a5ba79b2cd32acd733c33dae21ad5729324d875a85ba65ad4fb1ba0b564a22dd394e13ece73ccab051649064fb55427890d083a84ab2561ad53ec88a16f335d1d3ad52c5)))))))
(b 188
(b 127
(b 96
(k 0x1e33741b141794e5c956c930cb50e5659ba7898a445561d8ee61a14474b9418fa409d2798f341d56395073cd6acd0b565b8c7b95a1dcad4f5fa62837ab485789e61566f4fcf3445014760ec1)
(b 108
(b 81
(k 0x1cb0348ce9123569f67ca6efd056bc582a3c7c305fa649f3111fa919ca7dc941270ca7e9d0ec6f2a5826496a1f54e14ebb1bd5707)
(k 0x3266ee125ccf41cb90ca3499e1fb3783972ab364205fa3893a1f9ba548ba70936c1103788e93dd7253a223dcab364a72d60ecd))
(b 102
(k 0x429823b053aec765a871254ab609ca10ac12ad7273324cb0b96c956789926598a53a0c5599e204f32ad11375827284bb74852ad928b)
(k 0x619cc6329c14eb99e9c2728c61fa8545aec4b10c833144aa1645a0e729366694ea905caec834e94ecb))))
(b 137
(b 115
(k 0x19ebb22c5388645aa49332c4954ea1)
(k 0x1ce972a4ab2846e9526694232ca953b0433dea538a725ce17eaec1c5254c5ee12ebb29dfa558a71f4ab79ae428572669ba799522a4a132ec228622046b911d3ab5))
(b 157
(k 0x7991d6ab92ec9d2acad3f41cd3a5096ec3137444c550866a847747ce125cb92ad6e6b8154b645942dd1dca92e55ac9)
(b 142
(b 149
(k 0xcb24ca931432d5e60ab45450a88a3e19af760d014fd9eb7)
(k 0xe94eb3c275fa79a0653b04c9117749ee889e6c50f33a572cd0854e9929b8ad888a3adccb305377eb74406269da2e3053f4049faa3377ea4ad7))
(b 94
k0
(b 162
(b 133
(k 0x192ad057b256e609725d92e1b2c92e5253a55a53954172975b94e0ec83568cd324b51c48350a04839764d853922c1314af569725a857b04a730c832d54331)
(k 0x6792677abc3a66e6c9cab912583867c8d07495ee24e22cd11f6ba0689a22748cf284cb2ade2c3))
(k 0x7bcc51f3a4e551c72850b25e63bdfb3715256a3ef10fd918e93f5868b833e52f74dd72569e73f)))))))
(b 107
(b 216
(b 163
(k 0xfd4fcfb334d74051b)
(k 0x2749926ccb2b46fa2e7e9d246d01aea221bef750d0745d11236e9be9345c5ce7b9c66ea2e6fa2239dd27dca54b0cf7c95a839f6b71d2a19be6aa228f86ac34dfa5833d369535ee2e5))
(b 202
(k 0xbdae50540d5d64cef33c1cae398a369d8df46d25bd96f5347c3dd0d9db2694a0745)
(b 230
(k 0xfeab2a49932c5c9c66ba0e8899e65a024d0d767c0c22d255c996679ae83b94a2a0eb7)
(k 0x6fc6cfb0a18d9f64d32c7dca501111bd9f6a3a7680b94a29f6809f282adc8882e4ca3fb4c9b33d3a7397e2da026598a304c520ccb1cd0156953134df404e540d42304dd394cd1d256c6d013ed6e27))))
(b 108
(b 127
(k 0x715c89a80ac27dbdd350e2669064dbc50f0cf78a0e7ea1aab13f678b2348fd21606889b2839eec10f142a1a2d73f5151960a92b1c7c9f99a869474969221abb8da0ee9)
(b 157
(k 0x19af13f4e537cc5)
(k 0x1470a3bc57e5ca4a7e9ee6c95b3f13f6797266a2262a4a838495fac14fdb22e4cd434ab74b9c7b9fa679e23f4f733c33d9a4b9ee9fbc507a9c04df06e986d97e9ca818c52add31b)))
(b 115
(k 0x3550aa92e4679beab35cc132c3ad52a497e6b942658cb285192ae021d69b2a57d285f64d2026aa7e7d9428d99703)
(b 109
(k 0x25ce519e739ba569ca7dbdce30e64e8405fae75695669932d90e38f9065f8e272a3681929475f6df0df6086fa74ad285ee4c9560a16fb04cd1f4ab36606719cad5085679ca509492b58a759bee9)
(b 113
(k 0x73bdd1f38cfd1c51140c2adce6eb6454a027089d5f9326295a8181cd769d2a5cecf08ba998aaf23ea59ee71838a749526c992ad9e88a0e10af73c4fd405115698ad5)
(b 117
(k 0x12a9735433d2a6aaa47d284990d5749f67ea526caac3f692319caaf)
(k 0xef354f13942555e739c6222b1b9d3f2a4af3bd01679f66f89113a4599a579cacf093a2d56ad6aaec156ad6a8af6b9ba7199a1c6bb1ca809aa7ca54e92659ebf)))))))))⟩,
⟨(b 133
(b 102
(b 118
(k 0x20556428939e4854b8ea6b24e728ea4da2ea9a0c5b28c4892a348a612a832649b2e89fa650a28ea58ca6b4b94677057428b6299da409461747902f944aafd1ad2e8b)
(k 0xee9757c7505b22d1e4ba8c3f03b9949132d271d43b22d0a55a061955f25e8fa7e8b244cb1969d93651a1e76ce49789ba7ea3bf49b32db68d9db274b9bd15))
(b 108
(b 146
(k 0x418be838ba88883abcee6326ca123c29de629e0e0af3bcdd258689b2143962e8ca4a88c1d3f9c819a848f25c852728ca8b3f8fa1d15)
(b 132
(k 0x97083a0e7a978ee570854b8ee6698c0caf52351e668f347d054b9bc26dee42a569ca4a82850c949b25c858f899d1d2b4bca74651b7980fd424d9233d2152b4be0e87)
(k 0x37abc9b1ea8f22c1bd1697284899fa838fd47e6e81a4a4dd0719525305036a841f0b3988a1c23eaf3d4970cd1e0af25e6ef527cae10328a3d7f15)))
(b 96
(b 76
(k 0x12b86a0eb52142a9fa0a330b2e0e92a1a4d90732c514350545494a1a9ba5ef525d8a41c8a9eaf71ee8aa5ecb222d54950aaf)
(b 82
(b 196
(k 0x65c7d110f557a92868a73ba25050237a8eea301c59692a224193c5f11c445ea3b579034dd1111b7ac1d2b60b6cab)
(b 208
(k 0x3054e579dd4516ced2ac20c6760912579da86a7cb528c32d5e62a9251a3645bcc7ea1a8992b4be228da4a85)
(b 220
(k 0x182894acdb089979b61da7ca306ab065e304c5a2a57071077681685)
(k 0x97c1cc314f8ca9232e5e98a42a2b04ab2920669dc64ed9c8767aac6ada6623eed3d68a518608608ca4f1dd5e20edb4950a1d9791783))))
(k 0x41c46d074951a6192e88b048112f62883c7d194bd294ed259eabcab)))
(b 112
(k 0x870874f98e9b23d152bca30851c49e2a693bb515484f94189ca8a9d883c65da90a925b43946a7)
(k 0x43a8c3a91a439823b90a4f8551ac8d16c751a4f927d86a71ec8f2acaf0658f27b26cab25d5e4298e489ca6f83ba8c13d3c93d0e4bb6c8b0873e49e3b92e4d8514968745a0ec719d4e99)))))
(b 141
(b 118
(b 102
(b 84
(k 0x2ea86a62753548510d388ea42a5c4ba04262a73a92e8890a409be12ef347cdf4461a5d)
(k 0x21c549915213a2a93a0c5317c5b29c852eaa585ee96b1cf62a4b443938b6779ac12aa7264ea4d9f688886a549b4090a488d221a9b444ef0d6851c52e77))
(b 84
(k 0xb69b2a447e5a83a1a42835ce4b5304a921de6a72049905d95a3e429aa8392b41c8543d4b26c9586902b3)
(k 0x9b2796c43042cf979a1a4f1d54e991ec7720cb308d1dc89205661dc4f539e64c886c1d36a9)))
(b 127
(b 102
(k 0x1022ec248915376a5e36912116852dc45a0b094b9bd27454206220ee89112a71e5113b5154053645886cc5151db114052aa9)
(b 108
(k 0x42c7d25444278ee31a5e47c9b4bd073784ed36773cc97c1d054390a89095c370ea28832d53f4bd25afa0a1d54b57c5d5550d087458ee852ce3f09)
(k 0x112f320e428f27b25c79aa48d1bc2be838490e21b1f4547b3b50709593e125b4d9e6bf11f3ed1141d0d4b443548184d242c25074b442a5b1110a88c34f6b3)))
(b 121
(k 0x26ebd45521254852449721cb523c3b90e0879b9dc852fd3621d2b4badcb30b57998284a8495a9216e3bcae1a768de2853e21a5a49c6f4346b2fe0e2128b2850719c7929de6a9)
(k 0x97cb53b4dd4908ba4c344fe5283aaaa3ab6b29f641d3b12a8da5ead1e55551d2d448f64c8ad4344322c3aa25114be12f33b51511f3c9225ba0a4d8f616dda0ea83264970995b89e5594ef35ea2abf))))
(b 157
(b 151
(b 117
(k 0x3aadc8f434a30cb43a84ad39c8ca4e6da2289a129791926467435079b982a9)
(k 0x186db086bb56e63c1cc128ccb34c186db8ca1a579966a8b7609a6fd24e97854ab4cb30857b6cb72acda668992bccd3cc445592e639823a8a166897c451b4a51f49d3734d46bd))
(b 127
(k 0x13e9b088cf47727e5e8f855a7e12b731c1ed073491e8498e1daa90f661a1a40a84b73b82048f979ec4b18ced31d3eb315f4b9fa4598224a98bb51b425115495654c9763a0ead)
(k 0x2cc4593651c1ca10e26397a1374dafd3e34822d469756b7d1f)))
(b 165
(b 151
(b 97
(k 0x5397a992a418542369b66999e1533f4ad5a4297a7714e0d6a91ed426798e4297a3797e20c6f3548556ce45097a9785b5399e62bd42b55265c9c2b4cf548f63190e4c8ad2f58e8b)
(b 121
(k 0xf2db08993942559ea4a95e86adc852fc50af4c726a94843ade5e4791613f98addda5e834a2d8ea7)
(k 0x6dd94f54bced08d9ba1a232db4aa36a929cbd0c65fa0677a1a7a91a16f2f13b33e32db22d521edaa14e3ca64ad63aac5785be5ea71acab314cf549324590a5f91a5e842ab4bd22d8ec1)))
(b 127
(k 0x25a5d434cd08fa84f63189627a86aa4545d296a227b8a88b63accc108f3a48b32ca903b90ae93da84a75990e639821acf92848f56956a3)
(k 0xef13d92a3286a2a5a8a92de4e95893b6ca7454a32f4859689da570d494853d52d27b1514e5bc9e7ecd15e2865690a59906c72a5468b90e4d98a5fba4fd)))
(b 121
(b 151
(k 0x464851095b8f31108528e269fa1a9d89cafca923c8710e548c68b49d0d8d889aa47931c5fbe4af98a9c214a76391a4f8de47942bd)
(b 189
k0
(b 155
(k 0x5c50da3cad7d5351127c5391a4ed29425254d97b3721a2a4a127d665e84966e50adca32cd0b3f084a6cee518639d29f9dd665e85eafcb34f847afd1517d0936ca32850b13)
(k 0x2f56e12546aa4a1599367710d4da266394285))))
(b 169
(b 151
(k 0x46c2a516659f2a72351351ccf0a16596e568b7678c753aac1ed4276a760f53d8be3ea8596569de11b27424a11ed3b444613b44328c424a251a76ad549cec5)
(b 135
(k 0x4da8485089c7cee42accbf0fa569365182151a5693e8b2a566c725cc5)
(k 0xed98acc44a6c9729c4de12639da56aac4d91f484cf2352b455511f49593e5699e77a973159a262a58af707728546549aa8f9126d9366795a14f132b58ee9)))
(b 173
(b 112
k0
(b 151
(k 0x8da7d7a7cb1caf21cd332cb7284a933c28e8f6d8f64ca120559bb6c1566f47255526095a1eea13bca92b5467397ac5)
(k 0x424f728c9b9de73828d529fa3695b0ce731c30d8e779ce8533cad5992e5eba4ab)))
(k 0xa35397aa692e4298628d56f337cbf23419ea928ca1214ad46dd2232a395a3ccdce7799bec5)))))))),
(b 133
(b 84
(b 105
(k 0x115054646897783dcbf2327ce3095a8a9f97d0a71c54c69730c52a3ea48ee2c9869a9d24f84297c27d02bb1dd2e559ec27dee8f92a749825684d2157b27cad15c4152f05496359dd2ec7)
(k 0x294a1354b7063b54971bc87428e2489864991207a449226f88e4fa2a3ca4d42c1097976934489730cf64383050e9f1829338db65696eab))
(b 74
(b 105
(k 0x4298c8130c8912f73a2a9713211516a5c4aa64834fd033a4861b89e7c8d525c890aa238e31540d427b12b2ec6b20d2ec7)
(k 0x9726b6c4892e4f9123ca4cd50676280c14ba4e2ac550a066aaec9901ee46a18a9be4d93247976af31c4c8ce7792e4f8dead1234a8da629824c9024d93eb7))
(b 89
(b 174
(k 0x5792eb30b32bcf69f97e49c64c31278ca7f0d0b37195e2bcab4996e56b2c0cd425b95ac10215c67b23d66579366f8ab5697ed5)
(b 118
(k 0x853d8e641accc524c992fcc108397a4ead)
(b 132
(k 0x8293ec126cb7186ab12f439264c99660abcad)
(k 0x196af15e56a3e892fcab2ccb718a578f659859b8cad47cb73fd254fcc14b8c32acc18180c6e3599ec8f2b5ab2f0936595a7496e93a0a27e7e09f5db14ad2bc3191e5facc31ade3f23))))
(b 174
(b 197
(k 0x25d23304ad126c740c5291e1ad5a50accb708fa22e35995ad5)
(k 0x9713b7b8a553d453a66b0d40cd547c2954f9aa7274a561835d8fc8d2f2a2a4a569798e6abfc1669730e6a979d27fa3e2b5821c72f47dab37))
(k 0x912bc5795671a6c2a9fe5da844d94257b142ed3e3dd5e1c67b5589f60b2c2155e4b9b64d956b707bc8d0a314fb31d3f2853e1eca123dc6b310a1132f48ca12ae72779b618acb31e4ead)))))
(b 127
(b 89
(b 157
(k 0x13f1dc2733b5a98e93952ad0b5569425ebcc6265e8ca4aa5b8c5a881485272a55a6f9422f4b5799972906f568ada824bca4c35eaa23187b18d23544a8b0d671f)
(b 137
(k 0x1312fc0f6ab97a3e9692eb32b4af2240979f9025d59936c711155a3e96896c451f25d219f8f2bd)
(b 161
(k 0x4ac5d5995b3f0979752d43567312f46a44c65f1f2d56625ab4a7e4bd41a8ac28aa4e908dab367c8c246659a6560e6c7569e60c3959ec871b45d2a5154359eab)
(k 0xcf91d4d4b129679667695a63aac10a9fab61a4b99e5097a1518f8ee81acc22d525db3c10b5f5493b4a4dead919e6c1))))
(b 84
(b 101
(b 76
(k 0x21a7f9be5ebccb30ff619125aa1425ebb8892ee31277fa9298a6e9190a94a0e379194261acf)
(k 0x1664b96e449824298cef2b4c30cf5b95a5e90a719bc678a276a1d0712f1450a8aa0e16a85123379cecf30cda7990d304e3449daa9))
(b 113
(k 0x42adc514f33790e638ee679324da5cbb18e48ab4a10ad3b4ba4b99e1bc8930c40b1ced16f9399f0d4287da24c73b5e6a9)
(b 105
(b 137
(k 0x1f69731c9b2a69790a63aa488a0e9f9f64da927b)
(k 0x67a6d232aaa58f69b98ef70da54936b513747e1256bec7d0858fc1c4855a0e25d1f59e15354c24c70ee7b98861cdcad1352d5451f0812e8fa4bb3e461ee0eff))
(k 0x1f4f65095a4b8da83af4224de719ce83a1a63a6ca92d4c3))))
(b 74
(b 105
(b 161
(k 0x8a975374952d2044bd1e56902489333125b0725a47986409222bf41524ad544734552f23)
(k 0x2b4a12648326c4d095a7f5349d1586bdc7d0a9509024893261b04285ce54a5a1529b39d2d9798ee3025d532360a0e968205427b31dc71f))
(k 0x2155abd15e8f95a2b5c67ba6ca930c136c72f4fb21d02578b72649b549764b886912a920c911f4791d4af25cc339d42c1))
(b 137
(k 0x55b1c9733c242a58499e639822155a65a6ca104de2296df55612ec723c7b4867e8489b2848f98897525f6b30ab529424caca7f8a12ad21ae90a222ab26c8323d212867e568a0a95112b4a1485f6bd)
(b 113
(k 0x855ea6467a6d313ccab3ecb31365584d9bd27414a9919f6ad)
(k 0xad26e17a434288aa1493ab61a25abd05b63ab4c337dfeab33c9ba5698a4a67a46545371154295aab47ccf15a23d9e5096f234c5fe4d8fa14a84a15f6b3))))))
(b 137
(b 118
(b 111
(k 0x3ba648b0857da4d110777d92e425172d08b60a4a88bcc9f90a92a4209e9ba6a5a2b4c120d8a81)
(k 0x116fb2ac305e6559121174c88ead232a93048327cf7294bb4bb144b54d4bacc56a4a869361367b23290a5e93ab4ee5587ba6cab49502af))
(k 0x92cbc5ea4a60912af32c978c1524b34bcbb22d091ee65916598da4daf52e1f72526c954543162aa9890a84995ea5e549dd5ee7052aa66350c755e99e4ba1a609bebf))
(b 117
(b 151
(k 0x9baa4c7444af1f45697aff0af889524bb0486a6a9f96a8f9822a4ad2bdfe811fe86a6288a365ea0e1ff0d304ad41e6e95)
(k 0x4a4ef749527725cfb0306a32325d02969f67b83bab4f957425e527fa133786840a65d2c71377fa6a8fa323fe2a7c854bfc81254f94559e779154dcbd03bc54954cc8c6d74996c3))
(b 123
(k 0x1152a5232ac4fdee55b0cb52bc54967072fc549de5992e5f85497523152409168a96791a6e4392a9b24a6faad2d61bfc3a9ce27cab2a5314353f6192ec1)
(b 165
k0
(b 135
(k 0x4ad376197e559e65abfc1172326e1a1dd014649961a5a818c65facc4f9366196a4a9e65fa0208b79c650155beca892298a36579e65f93655847cef234dc9189b2ad163ca2a933cd86c1)
(k 0x4353f2156691b0c95))))))))⟩⟩,
⟨⟨(b 111
(b 74
(b 200
(b 143
(k 0x13748d3f41d1146cf103f486863aa3e81a46e5)
(k 0x714fd2f30490a541c5ae4c92347d3f40dca184c16acec2cd86668ea79a065799430499789ae2432f47d3f26d2372a5c47d326f9e6839ae7d94325d2347dca7e83ac7c9748deec5))
(b 180
(k 0xe51433c5234cccd305275101fd8de274cac40872d0d333dc7e20ae53c606266d7394ea22ee53dcfd4bcdc20260a5d33788ea7da067481fa8c8102e8bc26518d222a5cfb729371f)
(b 188
(b 127
(k 0x23eff26c4ba6ee53cd071518ba0e9da529ba46f1)
(k 0x9ba3ef115e1fa22c126e7d9374ad231544ed4662c7de283c05253a479a3e276810fd073cc7b1091987e972188bc7cf34dcff51cfb4056541d2511f38c8cb2e5))
(b 196
(k 0x72c7d071e28da3e929d3511ca8fa0e8d9e67d9d3411174c830c7e998f8e27bb144fd1f789aa7d9d311)
(k 0x394973551b47d2b3fd0348c3963e84a8e92a568883963f41446e6a8ccc3fde647d734a5234d682bf8a1944973569212a38cdce90b1a5eb240af71f41e730b)))))
(b 88
(b 62
(b 200
(k 0x1e2512352311a8aa5a94a46889838313f388fa6091c7b9692453f6298333)
(k 0x394315e66bad6a8cccf10c57b91a92a7e609cb3d0c3b78aa468c3236b21e2c384cbc35cd24b8289c4752363e564751b66f21))
(b 66
(k 0x314d4e90c5389564aa4a2396a44982808b49724653a026096440ce21cb373c4972352bb39825454f4ae0240d434accd25c8f21)
(k 0x316ca82a8b333a5830e58098a46a4a889829f8c5185039e891bde8a0f71c6e323184791a4389ca60c0e4257)))
(b 151
(b 117
(k 0x13d4ad1b4bc7f9828da5c47e6e8d91e7507d2347b2f90733)
(k 0x24a94b551b23507324e944c0eb41445ee0bf4d4fd1353b34278ea2f95e4192ec112f4956347d1b309292ad1f255be42d1b43d2f538339d4831ec9743c2f4cc4b8eaa2abe5f26682e5))
(b 95
(k 0x5b1129b8d23d848606e535ccd2ccea4f044b5d1a81986668d21f66137d013a95c97)
(b 165
(k 0x691ec3a55e468f75942c348f72f4e52b1d45b1aa3389a2b91e2daac8795e3aa16202831ee5e9598a3f07147916394a7354ea239353d91a23d5e22c7b13d3345)
(b 179
(b 67
(k 0x51bc50351c9b44c81936448ea60b940fd463a9aa449033b0831ec9b729fa899fe97047a8dca46ba499912468ea1ca971d506c5)
(k 0x103494143c53f3ec9b6a9ae3ac852b4cc15d46579ae3a9f73b0ba4a9e246ba44790241912468f7224eac5))
(k 0x8f35d56ff334c544c3fdaa60ab280a66f1)))))))
(b 105
(b 74
(b 167
(k 0x1414ac2c6f195992729ae66a0721355371868fabe4dcf4389be729aa4fa4a6b95e6498a66cbc264d5269ee72886c8ce54452f4fd21314e345)
(b 188
(k 0xf1030e8f1f78a267da2292a0e64a0701334d70977e986c12268fa0664b9447d257da227e982b492e9581ed171f7f82a2ff3dadb1f4460ed5)
(b 181
(k 0xa4c7d3306adce56a4a72b1c149aa527f9ee9fc844b573389aa4a86a92e8698a7b8f84ba2e7f45)
(k 0x3dd1f3f4fb4942232b789fe81a26243757b84db7cc30e2d53263ea32821ef2121a6a92f1fa2a0e92a06ed))))
(b 95
(k 0x9e4257a0c8140c511a49922c495013dc621072f6a9ae27b093561a629ec20d12368d23c8c54091612f6e88d0d51483a0aa2b54993d95c97)
(b 81
(k 0x10707979ec752248b514a90239ed0d6a9eea2c549191697a8a10da2b562a668f20f651b553d3f4c98395ca28f6289051edaa928ea4b87941d234941aafd9f94e72c547e5f)
(b 165
(k 0xa33dc7babc3f11178b25233f448e8a9e8d22da1f93c6907e4591a5f2ae5ed5)
(b 186
(k 0x2247b2650d12f789ae6aa6e609926698a899ba67)
(k 0xa32253f425050df45512a29457687e5054584a5e6707b38ada4698a375128693c449ba9f9e218a8925c7b234d5ac92128d2f1f886a24c525cd5a288d396125f))))))
(b 113
(b 127
k0
(b 151
(k 0x22211f33a5ca9448eae541ced)
(b 129
(k 0xea126b51dd1f1d47920d5e0e676a46448ee932152efd0977ebdc6929c15e51839124b80be5190a246d29d2703)
(k 0x147072bccd26a8f9928ba222465f83841e06513f4832144f27d4e3bb74c33ec454ea49a424492e25d2327d1f7b877374fb14592e5))))
(b 107
(b 62
(k 0xcd35cfb14e48d517ba6645840c8e91a7f4557d414bd336ba4d01494d518a538ea7b8aa4a90a6ac7c51d8a97a4af31ee869aaa0a7aa5a1e768d597a4a91a0307)
(b 66
(k 0x21ad714e62a1a6ac7ccd0dd435be749ee7d99a20638a129fe85253f49b48c48e424d94e38a7b0d6ba4c4358a76912f30d7389da368f707)
(k 0x1078aa0c8148c3762a6ba0e6a9b41af453abb44190a799528909f6e90a3a95616c8527dae7b1ae6fa02929fa819f6669d2a29e622b2341cdf20683b5d257b8dd28daa57)))
(b 115
(k 0x4da4e6ea36f9e6ff10149556fb1464d956f13342664d2a45f4f4672aca3a389e93ca33a5364794e1fea73362ac5)
(b 117
(b 100
(k 0x23e2a6d41c9322a51a0e5726ced10c434da2199c3dcaa99a5e809ca7704895e7120c8da39ae3e8ee4be0e5f)
(k 0x33b7cf329d330519dca735cff374df3ccf125c8dac89ea8af54ac7525d23455078689b37d078084dbfcf123c5f35e663a45547c431dd2323f0720deeaf))
(k 0x5f42a0e2d946dd))))))),
(b 174
(b 137
(b 200
(k 0x3de9acd2bcd50ff4466a7ba26c323e17a3388a0edd1ee88a6625629849be1fb37585113566b0d073b2a8612f0941d0d6a9bf1d)
(b 212
(k 0x4b91b3599a7ec349507594596228fa4add16799a72a19eb0d2969fa3e3da26425113c6ca9ca0e12e7d3c4ab3748d1ee6b2d25ab29ba869729285ecfc896a87d25c8d1ec89356871d)
(k 0x26e97594f525a9ba6612e99bdd130719ca9f1f425df632e6535354dece86a868eac72127e7baae9aa4a6f89a99d5d4dd25a7a6727)))
(b 127
(b 200
(k 0xfa42c251f72a371d33413b8ec25ca395fe83a7e9ac34c327e94a368683fd6d1f4fdfedd)
(k 0xb3bc557374ff3bc96aeeb1a9e9fa3b2141c2bf3f53de29a95f7f8f183c9d2b11d72a7e6ea0e9a93f4b53541d1d4cd1f78895a0f3f4853350dff5b))
(b 187
(b 212
(k 0x4fd0d2accf335072128fa2681a0e67b95110cd9f9ae99ace6e97272a0ef1)
(b 216
(k 0x9fa15baae97af746d372ad033350733c25cc79ca665ca4295b9444e4ea7a72999dab392113d9af1)
(k 0x19f7147c8fd5d5f4cc3359e5c9ba7e9ae6f9cb7b089e5cb925f5610af7464d733eae19af141e9f271aebda1a78a4e72c84f9)))
(b 167
(k 0x4ba6f0d3fcc3234ab099c853761bc4f7042d1626869e290ab6cd1439085ca4e6695850cbacd565715348ec0d112be8ae510390a3250d034cd3747e8ad7)
(b 197
(k 0x3f90a41a22399f290a2ecd23e67a065c890bdd374450366bc4ab17a8b91d81b9412789bdd9a61a3e92b5c40d0695a668ca3e5c51f40d113f68a514fd4451fad89bccd1f51642dd)
(k 0x11d30ce266c0c47eca99a06dd43410aff6e9ca4b98686b7d171376fa3ef1))))))
(b 167
(b 154
(b 200
(k 0x10d4a43cd8a559e4853340c694cae1a8ca3e889869b1fe71af421b5395a76d7)
(k 0x58c25b41435337cd6cd74957f43d5f252227974a55199a629a9e6bba1eaf886d6ccd38cd74d4435e671a26999af7395afeb3d4cb3878a6d7b494d7a9abf19))
(b 104
(k 0x505635cd0d086b34e535e568e9e2a0d4c4cde2729c66ba1e8f92e3cccd3c6b6112cd38d1f3cc974cee7210cd55cce1daf34cd3147d367e97a2e2cd6b92f45)
(b 214
(k 0x7b798ba429be559867933486a3aa0a56909ca7883b4e30d2ac76b347b31a6c72863788eabd0a231986d7)
(k 0x5590a790cd61a3a0fb2b3b52586a6c47de690be44cde2959e68eaf42f58699a1a2eb5c2e63e719fa78a3a11b486cf4556d253e5330ab639aa4b8e32b869ae63))))
(b 104
(b 137
(k 0x854344d5ba799ea86d6c411e6669123c95e468ea15f134d4f15e9ca0acf542dc42c6f53d90b1f135495ee8899f3315e789fa97)
(b 197
(b 180
(k 0x1e6c72f499b3479394d723447dba7509b7997a6691a6319a97)
(b 81
(k 0xf97b9e6cd26cbd12ed7092d46a67298e49e06dd)
(k 0x3ccbd495070f7389e2cd35c970416e92a3c8fe35d1a206dd3c4e535c9716d743fe8a939e24687f6692e7c8dd6bcd426de6679e26e9f24b8976b9d30d)))
(b 187
(k 0x2b6f1374d725ccd43431dba6b99a86a4b2711f41dba729036b99e66a1b451fe799ee729e22151f25daf21)
(k 0xe3353fcb52f4c33a48fb5c79a1ae525c3f66a87a26729fe94a0676a660c6718fb742cf376e986f1))))
(b 146
(k 0x8ecfd33394fd494f108ed155b504c62624f3c50d4b6335f0a0aaf2d949fe98a4a788f33f4bd5056940c791bb259f831bccd537cf18d86e9e48d90a66d5c789ba819eebd496a327)
(b 118
(b 184
(k 0x935c9e33f3350d37c41dfe2f5e24d99ad5071928f64d8f283847e7e931f4895e87913d0add)
(b 194
(k 0x12979d7447dca77cb50d41c1c5ca5e956669d278886bccf13a4df216a71b)
(k 0x21b5b47cf10e5336f28b8e25e8bd78886aace5334f12f4c73f0df86a3e788cd3a4df2e4376571f3c4c71b28a669ee9688fbcdaa789bef5)))
(b 111
(b 184
(b 78
(k 0xafc1d1335d1b10a2e8ea31b74e30d52e9baf1)
(k 0x1e7d1c41931a645d1d4850d5258275fd2131a0c38cda428d23aa4c7f9ee79a0e6a92e78a363ccdd2bc7515ed5948d73c6061ec8925479a5ccd1ba208da6fa664ba4ea25f))
(b 154
(k 0x4a5e6e33c5134d5071c6839fe20f1fa2cb51913338afea7a829c9e68c9e31b)
(b 194
(k 0x3951341d1910a1ba85a9b06b99333f0a2c7cf1b88f1a9b8c318e25fd729992e81a2e0bb532e4c378c6c3c63e88a5279a0e81a2e3750738ce540e5a0a25cb74c31d4973cd0345e3763)
(k 0x71c7d1b3f4d50b98ea66f10f147dba79895c7cd73cee28e8e335cf1bf98c376ca8fa5272a864b88cbf4d79f9e2253070ff3192b1f13790bc5ab5f))))
(b 76
(k 0x435454752d35c79a5a868b935d351bb0d2bc4f391e28cb36bd9aa09b67cfd1b41ea618af335e8af506ec94c546cc63c86346d36a88f38392d40daf27)
(k 0xc70d3346b9ba7f9e249d9a79cb43cd563890b1b))))))))⟩,
⟨(b 167
(b 174
(b 163
(k 0x4b49ea5ea6a9296a9d5f071a2acec5a96b1a5eafcc45f92651abf21)
(k 0x18d252fca9031a94ba868a75491627ef7225265ad2c49a3292829b8749acf335bd2d50e5eaea5605b53a948b18cf7a28bd99c9948493187979ee929ce7ac7))
(b 164
(k 0x7348493024e82a7b0a4ac2a064acf74852540e7e133a0a56f717b99d2d474ed0352839a1c9322d6acd049ca5314968216acb2b423f6349a4a439ce7a23e92d353d99a46ef)
(b 214
(b 169
(k 0xad98a774528e98cf4f91172b19ec2abaa594e6bc845699267a92b093e59a5725)
(b 179
(k 0x1364495a5b9925993e519265abec2428b528ee569525d89b49890ca5414fd2f4c4baef)
(k 0x133210a7499525f9f6909413ec9f26ccf40ca727844ad50329d1656b5c45ed2a59ee92851d359e968549f64f24cad5a85ab5cb33b60731)))
(b 224
(b 169
(k 0x90d2c9b13d92c7c5152b27926b50939ea42cf15394a663be4209f5359e56a7)
(b 179
(k 0xaed1549123a2a66a0a8d434ad2108bc1a8a90a4c99a62a3a4aa4ac67c85e98cefa0d341757e378e61de931bc873b95214b7b264731dca924cd332cc73d)
(k 0x17e49a374348d0345d2f49459912408a3c8d254cf06a1827b3d03514f7324b5a6845ed281a9d25324b533e7b31)))
(b 84
(k 0x15350d2f0fb5359b9793ba2a5b1f4ac05bc1a049350d9b97a568c857647834b68a1475d24d4d4846fa9cc48ca4209eb522431e5698a66a7a999e23ea72d68b0d)
(b 74
(k 0x25a9eda5473e4c91418ca8a9da42296fb9e9f31f35c2b58e6499f0d282136ef90b06b59f22ecb724e5e958ad20d2f2dc8924c2a2fb5254d97c7e7b87)
(k 0x9fd4d5550d0d5ed1f5252b21e49afe95cf428d1e5396f2f)))))))
(b 155
(b 133
(b 207
(k 0x94a3e9da244b94e38a6e6b9124fbb4b3116568ca4490ec70818c92290a4e32cb33890aa3)
(k 0x1ed31225072428193f919827fa0e9ba768fd8476a6e63a2a96b24485da96a62ada2a4dcff4a52b4e5313269222aa728cc927e7f170938a90aa0a5a9893e5a96f25))
(b 118
(b 187
(k 0x29245abb1f0aee6e1695a0ea0ce52548414e8b24532929672712159a163aa52718a52cc972b517aea4b15)
(b 97
(k 0xbd318871f2b5154852713753a628b)
(k 0x2a31f5052b48c9b45543325310bd529324895a50c39494e73d05066e9926c9e568972b4e64dc995747521c893049b53a0426c6322ee624292cfc5ea4292d262a4864e93)))
(b 157
(b 111
(k 0x1272148d251372792e51a5a81a4b1f31448536449664f8824ba5a518f24998b27)
(k 0x11f4ecb548c890d7908afa426ba5e7685a62b4927a8a0498b0293aa29da4244a7c5063ec909ca05122bf859197f25))
(k 0x40a9c911ed2328d212dc4fd2d9b8f251966bd24a44aa2a193e8b8a19c49f45dda648205264491ea72152522cb32a4c58a829c9b5fa0c13d154191e40a947722c2262a82a4e45a4d7acd))))
(b 163
(b 179
(k 0x9528c24351525153892231ca32458245d12a74940ba7924c95a192e449614091a2b64a5845d1bc9348ad44a92e2e95a5b94e519267faf4226a27d92a9ba7e8d8935e883b4c79244cb2dd469f)
(b 161
(k 0x25aa1aa2a746c8da625aa44cf1ae67c5d2524e90abe8aaa2bd)
(b 197
(k 0x8ab04bd49ccf2450525424515b0aa292ad44bcf626293b2d464157a29e2a9f)
(k 0xbd32cdd1b25a8d921204d3494cb2b44aa0e9127eaab50894fa4e8da2a1234f923514951baa9255251b14f2750d21456c2c1))))
(b 175
(b 119
(k 0x23ec70dd7698f774bc54502969bb614542b5ba5e9745e9364b95a6296f3733c569de6092a669298d98e31e5a89)
(k 0x4a4d74154b4549bbfc17696b4a5a2798aac84cce512e30c54092a518793fc9f25489779f31f0ba80a7e5e9fe05d8fcfc953fd46cf434dd))
(b 179
(b 119
(k 0x29aa8b1d3b1bd1b4b45256e569529093226c978eabaa36890975ea628da4337494c13798efb0a8d252544a6e2dd0b4ddda12b1b5458f0d)
(k 0x28d514fc0eec74ec9724dfe2ea5a6285291cb3264934949f254a090292a764992e62a24206829e9461328925c3170a9f26cde90927377daf4dd))
(k 0x4e48c8dea4a1693a424cbecdd4bd1515a44a1663a2a3b515a5c34cf2a2037ade5e63becdd4b51b05aa269296c35927fa0a91a2b25)))))),
⟨(b 127
(b 81
(b 159
(k 0x94d15472652b47c374828fa569b0638fa56f92768fa46ac8b2c7d1b8196596c1c648e24e9833b956ad18655877539364c8a7a5a5a1bcc34b5925963e14e5d3e56b25)
(b 149
(k 0xad96a06792452b51c3950746cc228d231f0de409ba51a5a81cec47e36a4a0696ab6568faa7)
(b 157
(k 0x13b47d253d483a74ad132928f25695638a8eb9)
(b 163
(k 0x47dbb072ab25395114148d9564ca3e318faa7)
(k 0x1464dbac6d2751f29c53ab6a38dab8a3e968eb47c08e8a35b246d29c6494eab3e63640ba4b904cae5ba3794632622ac8b27aa5a9a83bb74998f81ac66e956d1f2652d5396b07)))))
(b 101
(k 0xfd0691ac5d3754e21ab44f18cf5122539366f9ca2a69ec6d297ea3a51bac81094a36df818da7d92274a1ab913b44a2226f11649ea5ca064a51b435fa96831ca51b174cd1554f07)
(b 96
(b 74
(k 0x1532652526cf941d9f3840eea6adc048da227e91147cfd4d89dbc5113f50d3c8028163f0520fa3e3b13ca3aa6b1a3ead8760f83)
(k 0x15d3a3b324a720cc1aa6ad93c6493a538fc990e20e8ae0af834195315c460fb534f476eb0f28388613c430ecfa1180f23f9ee0d5313ca741932b9))
(b 121
(k 0x8dba4af1a50d275033c4b93eca70797d9469a92288a5a4b54e8193707)
(k 0x31a8c9111b83a1aa749421aa73b9225193a4d81da9ca28ba809dc3310c3f56b84b903ccdd46578d24893a5c88ea649d2460e7e8789d696992e51470d3ecfd2e55a71)))))
(b 157
(b 135
(k 0x7abe4232929e5baeb1c2ad2fc928aaa393243519494e2b9)
(b 159
(k 0x55a8eb92151f172f912257ab42d532579bb07081508e25595e4a90b25)
(b 119
(k 0x8385ca84ab47e36792b50351c0aaa1335d68fa1a25b018395b11111334957583ca7572374af2e4225424ea5acd8395b25)
(k 0xb188c1cad3ac256028695a8fa06af2e44287947c853e6225c840bacac93ab93350d2564ac3))))
(b 177
(b 115
(k 0x75a85030eb5090a4aa4a8f93a53ba4f92e428e4dd15427c892d85473e50afd)
(b 133
(k 0x2b68a7ca4a44556fd2d41a50329d0a24956869e240e2266b2537099284f25194eab8e156a4a55b7c1dceb50814ec980d149b429f25f829e22eb3f4b14352b17556e9)
(k 0x206b52461bead47e1a968df2b606e10c955ae4e901e68aeb214c9435d25aa06cd)))
(b 162
(b 159
(k 0xbf123a9a1ae12e4246c192a8ec323278a8a86a3edd)
(k 0x1c6a65a866c95374b59272c1c4459303384cf30c33d1f61875a8b1147d5e25aa9c4592f109b215861571141ca14ad2d4a5033d4b9434f147dba7283acab114950d2e59ae9))
(b 187
(k 0xe913343622989e4a7394fd32c10ac93f5ba708e272ab429d5a5ca6e8699b25064ad59a7e892b250d2bcfd6e99f07)
(k 0x7eb0c509c23c4c90998f99e83bf4ad10355ba57f3f1253a53747d1143586839be1bea1244af4eca72acc314e5590a8fbf429d568390a2ae7f116e99adb)))))),
k0⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x400040100104000000000000000000000000000000, 0x40000000000000000000000000000084200c0210802008000000000000000000000000) ∧
ClosedState 279 (0x4000000400040101100000000000400000000000000000000, 0x40000000000000000000000000000000008c0024000004000000000000000000000000)) ∧
(ClosedState 279 (0x400040100104002000000000000000000000000000, 0x40000000000000000000000000000000a0ac0090000000000000000000000000000000) ∧
ClosedState 279 (0x10000000000000000400040100100000004000001000000000000000000, 0x40000000000000001000000000000400004c0084010040100400000000000000000000))) ∧
((ClosedState 279 (0x400440100104000000000000000000000000000000, 0x40000000000000000000000000000000200c0210802008000000000000000000000000) ∧
ClosedState 279 (0x400040100114000040000000000000000000000000, 0x40000000000000000000000000000000000c0000000000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000400040100100000100000400000000000000000000, 0x40000000000000000000000000000000000c1024400004000000000000000000000000) ∧
ClosedState 279 (0x100000000000400040100100000004000001000000000000000000, 0x40000000000000000000000000000400004c0004010040100400000000000000000000)))) ∧
(((ClosedState 279 (0x100000000000400040100100000004000000000010000000000000, 0x40000000000000000000000000000400004c0004010040100401000000000000000000) ∧
ClosedState 279 (0x440440100100000004000000000000000000000000, 0x40000000000000000000000000000000010c0004000000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000400040500100000004000000000000000000000000, 0x40000000000000000000000000000400000c0004000000000000000000000000000000) ∧
ClosedState 279 (0x400040100180000004000400000000000000000000, 0x40000000000000000000000000008400004c0004010040100000000000000000000000))) ∧
((ClosedState 279 (0x400040100100011004000000000000000000000000, 0x40000000000000000000000000000400004c0004000000000000000000000000000000) ∧
ClosedState 279 (0x400040100100010044000000000000000000000000, 0x40000000000000000000000000000400004c0004001000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000400044100100000000000400000000000000000000, 0x40000000000000000000000000000000000c1024400104000000000000000000000000) ∧
ClosedState 279 (0x40000000000400040500100000004000000000000000000000000, 0x40000000000000000000040000000400000c0004000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 164
(b 89
(b 151
(b 111
(k 0x26f1146418f1aa6c9529234c1061c95296a91a62a3eb0a8e9da9aff18a9fa22a1ac6a9a7294a4e96aa22be4aa0a33130b75f99a4492954503525aae5)
(b 132
(k 0x6eabccd30ce331cad2d430e1a8cb14cf)
(k 0xe533d3108b2fc89729fe6099b3b31445886a2dbe7c9a656893c0c6ac7d174edca18749544cf4b53b6289fb951f4a4dd38d1388a8c2b4d56fa225599a6e82a4f64324cf92b58ac7)))
(b 141
(b 127
(k 0xa14fca32fc4a6229da972b3fcbd22a5d8a95a956449175e946cf2365fa9688966e31112256a8a97a51ab44349f28c7b285762a3234eca35a9365252343566545415250346d234857b1f)
(k 0x8fa06a34ed25444b51518196688afd0d11281b34df1154fa568b847e2a8bd25bedd))
(b 137
(b 171
(b 127
(k 0x2ae46cf15d3d97e54accad0a922cdd5993e3c9be4db1c8da964daf28f856d8d2347d5552e7ebd)
(k 0x10238851cad3348dde73af4b337cdd32d0d0a9c8e4ab8a8698a826e92586845af5de091af54a6f21d96c3))
(k 0x12e318b99e92966bd37c234ef32e3e5a4cf8b9be1ecbd48e4ac319e11692cb51525a90c8d666f94665891d446157485504df47d7ad5049646c36798e8d98a2a4d56f9370d))
(b 135
(k 0x47d1b44cd50b3639825252b495863195e5699e4c4ad2acdd33daaff44415e9321db6468c64b9526a946116852cc9b294a911f38ab58f0d)
(k 0x15aa32969b95a81a3e40d1f8a84b55b2547e46b314b42a425a986a0a0648e3ebd07b5594698a929083ec0d2552e2a2634952cbd54d2128c6d91b3c097a8accb74f9fedd334c544d11)))))
(b 79
(b 137
(b 171
(b 197
(k 0x85b1b1d5a4d996d5314f730c32d86db33c30ee6a9aa299c8c3069ea5ab32fdaa6698a2ccab2858660c546199a22ca524d3d638b9cad2d485416a8949b4ada9849b1e662e72b54e46bd)
(b 98
(k 0x12331c0f77b10ca3555aa63acc93374ad32ccd19e59942c30ba4da262972b4e53391942bd)
(k 0x62ab73718617b339199a4da26559966e9ca86d842b4bd9e8932a68291828d835132e730f29652d7356e66aa9374c50d9e8a12a493376831f)))
(b 183
(b 111
(k 0xbf27a948b26cb32b44595a5595e4db1ca10ff5593650a7ed5133aaa9aa9a869fa7323)
(k 0x23e6fc2455a628ab0cf72bcdb374f333ccd2b4c1042d446d36ccb24586609ca14b095cd2b43cff4fd395995b23035b555a2a48b5999ac7))
(b 189
(k 0x29696c251345d593fc96b3c454cb84a2e7fb0cc10856195a266a52fca931cad59982f70a16297e529ca5694665891bbc91b54e537513599831f)
(b 207
(k 0x48cc12b4af30cdb34ca132cab3945698e61952c518691a267f9aa67a5a0dd8fcfce57bacc23f3f44d4a5695e12e8f9eec730e9a18eab2bcad25e6e0f763ab48f519423bcc335646bd)
(b 198
(k 0x2f52d063af5e713049a84bf5e98e45997172ba4d966628a37294a08b7ba94932857b1f1caaeaaa3555d4a63e9ba2709)
(k 0x29b1f4a5234fd3744ce5079a14d533eba728e686863bcd09629a60d5c0d2c2a58e5f92347d4b4b5ab5d6fcac12d4dd3f7bd757a1865fda5535759e1eebd43452d7ed530dbe50dcb21))))))
(b 141
(b 127
(b 167
(k 0x141484f34c529129ae925aa95a86ad72b48c4967ea0a1a94881acca32249b2f6ab1f)
(k 0x95c44ad40c40ca34ed3e56a4a7997b3f05ebcd1288a47290cf92a6295a86ff13d51a76a08a0bfc5e96651d5529ad95528e7e146b52f4b35053f26e931f))
(k 0x15b094ecc11115297aa088b2ccc1315494255249bbc48d9e518b724d7a4d966bf16613eb73dd468a89f24cf35ab742d646a497a4ae1286a268b843adca5285e6cd))
(b 133
(b 151
(k 0x8fb14df22c8931c4456a659569296edb)
(k 0xdf434445259b9234fd3149656f740c13f38a7d664890a60a1a7f8ff4ad0d27dbe62d44a8888a1427e7ea4aaaa8acd29305ee5aa1a7f98a48d0d26ca33fcc5305bf1f))
(b 135
(k 0x14987a26c131484a3e898fa3891f30d8a7985458e853cca360c341831f2b4cf434a313b57a62f3a48bd2fcc12cc22d66628f64394a49b1ea2206a5c8c91a8d411f4c12adaaff)
(b 151
(k 0x4ec24abd55931679b69dbfcaf44c24b3f6ab04122a35b9b6508f216a52d753f284c15eb3428cc1445194cccb47e264acdb31c6dc44549973b8684debabd31c3057a56ceca94c5fec5)
(b 117
k0
(b 173
k0
(b 155
(k 0x445513042b48548d664fd7aff1499180f7155997ad52bcc32fcc12629b7fb3c59891af5114950909f5997a42cfe5617b59c8d4d6355d4ec426768897e639269b1e409baebfd3f3b90a52af66ecd)
(k 0x47c8507750ac6a0a425b91648d1513f95a47251e50a25a92a14614847356acc25aab5750a90a3e08559c8cab2b52da8af41ed4a4b982569234c546cf)))))))))
(b 133
(b 105
(k 0xa53941c5aa639225296a242c74fbdcdf40c4552e778f6a498f1f)
(k 0x8750b0ca325c9b31c2251121d425b9aa63b043cd468a9866daac24d427293e8f9361fe8fa4c9f13163aaa47e9293bcd116f96eb5))
(b 127
(b 141
(k 0x12b4842de665ea426f15384a2292a92f311f529fe5a881c251f206b526c89aaa8c525121672b4ce12519fe28c6f12b84a9251aa433e7699a12a49ed6b0d)
(b 161
(k 0x93a8cc113f63a56a0a9223f5191acc5451a9f8daa08fabd15195a7e518fa90a82cf1498aa42a0a4a5547b1b57a86aac4b47b4554959956292cf4ad4147cdf2b54731)
(b 137
(k 0x22a84acc9b2b4ab3cd114345552388a4284a6256a1aa526ea4a4698863accbda0c7c28d5a0f71548d66146c7284a526d492ac6f4857b3f)
(k 0x88a5298a1281b342a73131d49485515989da22ab79a4a19e60c8ca326d1f6fc351b))))
(b 121
(k 0x1095aa7c5985ea42939acf927d419b96a495494b412f3f49af4a927c5ce46869cb0956e56f70c71ac972857ae34c44ed225a9424ed0972a926da4a638c144c6b4247b8fa6096a5093f3f3957af3)
(b 115
(k 0x84a7e7faacb330446a1a11f91a27513fd1b60a12df05ea8cee4f92615d429890e4785461e43a4d560e2c724c7b434875291113c8531c38b7ca352552e3)
(k 0x16acf424f73fcbd1414c51151b8c0a551bddc6e737c21612738ef30460b9546f305692f0d28d66214f328d824d8a33cc25ca579a5a8483bbdc5f18d0951af531435c6c7)))))))
(b 169
(b 84
(b 127
(b 105
(b 76
(b 200
(k 0x23f0113f3141d692ec9552ccf23e748ee268d27b99f5109b5092a8fb7c246958fa6a7ba2a9f9337499f11)
(k 0x27267842c25399589f5356d1526622a4f4cccfa89bea98a9a7ccf59d5f53e6319077b78852ecdf408a5a7e628395610b3f48d9f27))
(b 118
(k 0xca971747528cc30951ad2e096972a4e2ad1117b8ba6f94631a7d0711174a4a9a9fe9fa1214b7549d3f8f84ad144f6191f445450d640d469685)
(k 0x27c95a5c7528d071094f842cfc95c251f27c2ed0a67c8d2e3a82ca149f5198cc33b467a4e8c93733cb53a54614f8cb3cad56d072a29fab7274ae2a27f0b7688ccc612a9)))
(b 123
(k 0xa9254a52b423e9f3d9125ba125295a4ec952328aa9284aa46f5a8eae526c15136aa646c11157f9129d8484a35318d458491930d5b294cb1537fa4e88aecf6ab0ff5596a7290226a0e74982a3)
(b 135
(k 0x8926c9f254bb0428faa928dc6c3043d150a799528f95a0f71f6ead431d3e4d94210a8154946c1)
(b 141
(k 0xf71f28ca92ad293fd093349b02ea8dd24da9694a925592b46545849feb705bbccc7a982deca8725a4e1318cafe9f4ad2747c51543073d91f41c36ab4614ad52b5)
(k 0x28cad2aca10ab28d6e639430711155a0e1f6a925c6f2aca356891a5c9f2ac839e67ba76559fea34256e61a140bf452a50712ce71097b92e55a1c9f5b8f66198e9b)))))
(b 115
(b 135
(k 0x22a5aa6c49a84e32641edc64994243a948f18eb30e24a8fa4da2a09e8560aa47198285952598a121c7b25e6e7498e126b52550913b8ca4e90bfce931ea6a3)
(k 0x1279ab8cf334c3cd565a9526999692a2a51a147b9d29b090b1ca90577784f54896857499a34acc087c26a251a7e88aacc179966267092cdd2222a928c546129aa628aa4a88aad13235c6cf))
(b 123
(k 0x2aca3444c1109526a659a561e6c12cd0951bbc71966212852ad524d854accf351926e7)
(b 135
(b 118
(k 0x4fa251f4449b28c424e274aa67fa3e28c974b51111238c7c954284ba24468d62e9c55a2668112a974facc25c715693e4394654846d763e3d84da34972b49521ca327cc1a2849652e528de6b5)
(k 0x2a6932cc9727c4b82aa5d4917c8708732bb4db1ed26b52a4a3))
(b 107
(k 0x2ce367ba0e85284a93ec889a692bcc9f24cc10c759a0e6d9423093643926dd0ad28dd279879a1c9341d9a8f83361288d4d0b49cb3548959e6854252126c2155b114c46113d8ee5)
(k 0x1dce260a5ce316e2a2bb02eb1d11409469f5995283b3441d6e71bcce50974d844a5c9526d6e5293e638632347b36ca33bc2b4774b902c759952e9))))))
(b 135
(b 118
(k 0x5492e5a912308e60c39baa51f2d4f933b14af0e295a3e5d94ab30ff61a3e71a225aa6c2a6671ad450a8862e3194ad5b3988526c718a8389ac8319e4e465275155325ceead)
(b 115
(k 0x26ca12648f294b31526096689a4eed132499422272724b3946442a6d52db28c999fe0f713549aa609c715)
(k 0xff2d4c133d1315a2155e4f93696a2a0f75321d6a5983daeca12dcad4bb74509365995a23eb32b5da1eca98a946d5)))
(b 123
(k 0x8596c8ca939cbf3bd1745511394a3061c556651ba53b056a8d25a4830e26c52bdb6f325279a92568a5c94e532cad4ed293a64612972a146d3a62a4d946d5)
(b 127
(b 105
(k 0x63ab47b3b46948cc30ee91a2b2d22a4ace994ada7da7e76c4424f5d3d96949547484f926d8e2d3513fe471f)
(k 0x27c96728aad5112ace304c56a559edca6195e88b2c6102a5f6c748d1542956035ce515548e6b51ddcaad01a652bf47ca92b5ca44982659869b))
(b 143
(k 0x91c1c2b5ba83ad49f0895b9a64db34bf28cc30969ec816e95e619de319ce5497eb3)
(b 151
(k 0x1130794cecb55b9a6cd2b4e330c226c325e8e7c851d875115a4f9873b3e66e83861a76a2c7e22c5)
(k 0x63899a5276a724da2aaf30517205ba9f93f11314cd38c2ce3e7fa5a4f98a8b84562ec57199ac3)))))))
(b 127
(b 161
(k 0x98acc850509be8192cac14b59b0e4a4bb8c1c4a940ea291ab42bf312355b4dd5d599465e986739ba91c7c72a62a4a6e90a4630d2145d039f93d1f4ab48ca33a6a2cf)
(b 141
(k 0x1032b5254b5234ace34a40f6e397a72a589b2b4e333d4b9fa47110811ed115994627aafa927b5d96a174735f90b4f549215531f)
(k 0x12d599c53f032b51748c0c6bb145555997a5195a4d9be059a14f6a517c7718c1dc573d942bb2b65ee3465293351b)))
(b 133
(k 0x31d1f2d424b3747d332b5be8bbfce341c137a8b1632598cd2ce4a167134b5cae92467492e5a95e609cb1113f4fa3e0c3929bf1f44ce92b56688a0f03)
(b 141
(k 0x2f42d60691a2e60a22519c624289584b35eb1c515d281b34cf)
(b 143
(k 0x2f4e72ccaf4b5034944ccc5598cf7fb0c3166e9290a4da22cd)
(k 0x11326e60859c953761946ff465110bd88857c7d234b507235174958e6688fdc54345c8d32c63a8691c946592e918999997e63c4586e3))))))),
(b 151
(b 89
(b 183
(k 0xe3098aed4e4d92257b751b44d0d41c8937cd3364cf14e5597d4f5517db0c33d625495e12936ac4bf4354ecd0cf4f5733993a4695a2529b244ad6a932b9)
(b 169
(b 208
(k 0x2fcc9226769b3e46497e5c91262c1c29d565c9c6679bead)
(k 0x1473e5190f98da568399e7ea621f6f747e8e25311315073dc94b3cdfa8cdc2e4a7316a28fc4c58d92bda0e989f29e8cf41cc55cd7b3e6a34b))
(b 176
(k 0x13b0cd3ecafb490a60d532bd13596ae62cc4549765c97eab95b1b08533d725f8ab2bc8933d925d98b07)
(b 127
(k 0x4c48f99262a8e15b115f972dd26447cc988a52fb17e5ca3b1b)
(b 155
(k 0x26e6ecc44fcfb41e6e9799eb898a9886495f07a9c445966220ea3b34a8b14df93aae41d1133cc5a99f313)
(k 0x62c4d1b23507334d933c88a267198662a9cb91866299e8894e7ca644c62662aa29da8e15ac9334c58899f33))))))
(b 179
(b 117
(k 0x27cb128c38d0dada7e8dc44236b94f9f686b544c8a75895e41829d534d1e5924c4f951d573545529d3f37)
(b 109
(k 0x13144d2951d250a744c342c6627ea4a0cb3129d12e30f96157b4e9123e4a73543c94e8937ebb1b)
(k 0xa398b24c72fc852ed2504cb1d5e13a9fc44429633109aa749586e32ca6a946177314a4e346cbf4954e759622bc9b46c852c4bf1319ba369fa9d92dd)))
(b 188
(b 109
(k 0x4c44659209dd950b196ca5a67912519970738cfd51c98a0e4edaaa3a672919e0a7c1cc5075ed194e98a99c4c44eb6a38a71546534e522ff311e4d34a5c725)
(k 0x4c4c5092aad766198afd2b4cb0c530dc66ea9c9294e659b26e99e13ecb22325234f7092cc4daa73ed9a32cf74cd8ab110a7e856b75472a4af8899e4d8dd2a58a374a9314ab10a7ba2241abe0ec9))
(b 80
(b 117
(k 0x10d2568eb24fd3acb9053aa66b1b27e99a227ba1a2fcf95399713)
(b 109
(k 0x83c7525364fb4ad2d46c6ca3a5383cb24d546ccb366a66f855a9d594ed3f92ca45cdf2a99bf13)
(k 0x136ad8698eab37c9497e5598e56b74d914e09da4b3f4d5564f9eea75f9a6889425498e75b343ad368899a6999651888d4ccd4351346d4ec9)))
(b 71
(b 197
(b 173
(k 0x4657311bb9a4a98aae14e83a14cf436c69d54c315f22c6cfb1593a384cae60f770c3519c711)
(k 0x4651b1928399ea3a1b1d38d1110a315074c61a88d2c4465a8399a19eab8685cb64ab444c38dd74335566e94e8897325))
(b 215
(k 0x236fb3250d41d353dc325468db742bc9f83a363eb3443507648dd8d9be67aac43511a9a36e3)
(k 0x24a7db35474442335d98a8e88b8c366bb1b28e8ba6a95aba4d63610db6a0e7dcd4d93dcdd2e64a1ee7ca0e99ddd2546c38e4a8399e6fa6286a7428ec55195671c462773)))
(b 197
(b 53
(b 119
(k 0x1429b098b0d3683c74b9444cf37428e0ea39868d94e88aa713111839164d99653aaf37)
(k 0x352c3585292ec1732954d9e2d292a9d1130c410cd89a1acfc884ed9aa733ec2ab0bb53932f70a75c98e24ab9214a75d9961295390acd314cb58b64162cd899aa6e97e618c55ca367e94e9f))
(b 101
(k 0x3267b2a4bf4a4634957309dc373e83a4b273e41e63286aba83a527cd8c4359e62a628da0e928ad4962246d11545574954f5323214f29475534dd11c9a56ab90746d254473f3d)
(k 0xc33dcd529cdd334cf1ac18ad95498e5097e5895a4b9f42c59a62a7a0f3195c94e9f)))
(k 0x98c5c9a9731b11b38e3294996889ef5d2c43258e5597e5d96261865c451b53cdc5fa0e6e9aa619f608953ca57325)))))))
(b 155
(b 188
(b 123
(k 0x9b9c691946c32bcd541c4a93a53916499966b8a6a87134451748d62cd)
(b 189
(k 0xaf609f6d935c45d1f535256ba4608558c7d2548ca771b0c41d927d95a32507204ad60b54768e32b49f54c931dd420c6bb314b12dc2b5225793e6ab0418d6e58a3e1c46550b250add)
(k 0x1373ecc9354d93352b4ec649ea6a96e535515759a5d98f070a961b5c7184dd4742b24af4ec2166e919c6fd6e9b237437656c9628a8c4d01315af59030622dd7e9765899af9)))
(b 179
(k 0x35c304e3465426f92a6b92f2533cc53e4d5165305ba62a1a7d8dd30dc67cab66bae75d19b6eaaead861dbb4735c66dbb573ed259e888b045a5479eb7498b5ccfb19f337)
(b 197
(b 123
(k 0x49d3d354f528ce7092b0d4e629465b838c355d49562cd)
(k 0xc5355714dcbf4c55d44d250a8c4d252fd5d61b5cf911195aa691a6e89a4a088a154ebf7cb742c5535761a898937c952928325369f1254f8e24190aa72dd7ecd))
(b 89
(b 193
(b 242
(k 0x92be52360c86a467e9bea8888b750748d313ee4b530cd838aa1465bb3551679ae6f9f7271518394e6fa4b19)
(b 224
(k 0x495312a32b66d5719392cf563067c1e224d9ae539fa929be7dc9d232a26a99af9)
(k 0x88b0ebfd8d574f4f956d77119b2aa6ae888e0ec6adeac15f5f625835e64a42a23931478c99a0d766b749b4c5073ee4a33cfd2164761)))
(b 183
(k 0x1316bb0cbf2bc29d2e9896e5fb7429d7e5496e83962409f2cd)
(b 173
(k 0x2b72b50c0cf58c9d9a869f26ea6351324a899e15186b3d07669f6629ae7ce5cdf)
(k 0x42ac2cbcc51123293c346696e67c8c19b073161a6e9f619f51949f26b9c68c81ba85cbc666219f3144486c1d2b91d4c12b65d45473e61a838af3554f949f69689b38c7ec1c30cd5a9b3e475d))))
(b 206
(b 193
(k 0x183114149b37c48d8271bf43364a98a9c24a9f6e842c660e4db2454a2e6697ed71054099a1939ec95922fdae83)
(k 0x20ecd07ab8e62183198390753060bf502889ea53d74d7056b05ba4f99e15f0733ca766882a2cd729dc725))
(b 215
(k 0x12564b7441d3653b34d7050cdcee4960e569ae91b041af0d95a4a919f651886a62a5a5aaea4aaf35e0e5699e10793a635348c3ec95c671)
(k 0x9baa6c9334c7077354f539d42549266999a355f2c109f66afc9384d6570d3ed0748ea64f6ba3eccd41cdd3252392864a8d0d09d29e4e64b343359e959265095a51b5e2671)))))))
(b 159
(b 133
(b 101
(b 188
(k 0x42b1d370a74fa4a56b24e30b729e4a91a6e27f3738e22c1)
(k 0xc1c3d635ed0d45d2354c27b0f60a7e75a6a2bb3f62535a9c6c4d55b2e54e5689fc15d680c94a5b2e71b0a1d671b0856cb61e3074b54d5161d935de7f19))
(b 179
(b 81
(k 0x9bcbcb0972c12746199232a0ed54fca3a9eababec9a5e9eae22c39b2fef719)
(k 0x13d2266e551d4d738c4494e8c8f226e9f1e4899eb048115d609c68dab6203375354797814f59abcdd1b51d3f9ea5cbf))
(b 119
(k 0x16f254dd1146ceb2329782228360cbeb224a88b051b1c50d98a84bf09bc6d2da5aa64a9114c65e85)
(b 113
(k 0x8da9c1c54e4dd514449a419120e335225119e96e2b319444f2a10a78ca6a97a462b53748e228513f97a4a25f114d66e7189ed2d114fc4470b512de3697)
(k 0x42842c652546d239fa7c6288525d114954e57b8cb7)))))
(b 127
(b 113
(b 102
(k 0x174814450d39c2ad36b721adf22294a36102fb8fa4685)
(k 0x26d373645d1c49714b8da46948aea05234dd314a53d46ce78fa142a5024d93250c1c4a55255a0e4cb3c5b9560c3428ce5ba7b195492221532578792151f1f4992ac831c542b9))
(b 101
(k 0x4dd86fb46cad12d30e36b933c949cf07137a38a71955a7ca4a33e0f0d)
(k 0x15ac90854ab0d0d284c72ecaf11b9b89bb0d078fa46152c929c952fccf94a1ac511b2263e868e2a58fa284c29c4bf17430e1a855659212962cf4e730c30e627cc6db2b9)))
(b 137
(b 118
(k 0x102bb09940926569a6464cb2652e86a5a92ae427c898c93260a4aaf098a4b1740a5a5c87986a52ab)
(k 0x9bc7d0d4b52527447d5925d4212f1f34d25435f696ae4cf0a7389f64a93e43d564fcfb435534f5194bafccb))
(b 129
(k 0x86b24869965699e5da4a214af28450a5cad60b9c9798a65a3e2029315e4299ee743582b92ba9fa0292afc46d826490a9aa4680a4a4dd0148d3f4963ec3)
(b 131
(b 109
(k 0x91a544fe468b986a8aca31b1f48c30d165690b2f54df6c108fbed829faa253b0692cdc12efb6094e80a4b2904cb9c9360d8280a3292a9a1372ab05313e553405871b)
(k 0x1f6c12b5074943054e8395a7db1c9d3d48fa6e918a946c9f937372dd2360a4ac3))
(k 0x4657efb31c9ba528fa96b9053ae61a8fa462370f47d86a5b04cf))))))
(b 157
(b 127
(b 179
(k 0x13141d42c12546d3744d5316497e4f9825c92a2b4b7405b29b0a16493e4a9b2136d928572c50dd4f8bf2ecb92b49b4a90722d3b2541c986b946d8285)
(k 0x444b7314bf30c94a6a87a7f0d36462892a84c518b114f96e25f114c55a1572f224d983b244b98a3895e6192a56a7e8898eeb12952d2f09fead9b93ad71d57676a189fc750d30e4ab9))
(b 135
(k 0x254f5314eb2ec5864aa792a87b0cd90559c5ba639865484ac655a86b243e65a9d9b2a5a020d942c6d31564e344e322529553c715ce4ab9)
(b 131
(b 109
(k 0x83a6296b249f2bd010798dd0c24f614095f3b232608c12153b4052d83883c658a266c1405af51)
(k 0x389767ac7cc53047c99a9f8b1c7cad41d82aca0262ac44c4cd28cc53f95e5d898a45352bd8256a02d715a8d9364660e15b3341e2262a02c9))
(b 119
(k 0x465bb1b4c42aea1544d746dba4bc7d47075a451f2aa5a8382be3f07244ab2349f30d421867f1c48d304972fcad6b9a7250b13b99a304773ad424b9562d8a99fd5a4cc44b9)
(k 0x23f0d3d4eb10d719d61f210b512453388aaee33151b26d014ec4ce629fa1a80825d82b94cea2d78f91f304eb2ac9f0a8a852275b8cb90c147ec29b9c68089f25c8b04bb06c2a1a8b5e4ac3)))))
(b 165
(b 131
(b 127
(k 0x2ad06b70af4d937559329295a4f582c93d51f09b5b90a10b2f4e8c120c85569321069b2655d27e3eb9)
(b 121
(k 0x9a8e2b7234851fcc531d0120296a2e9aa4ab132c32ea23690696a4aadabc25f175896e8890a9a9eac1)
(k 0x2bce72c4f532cb7314a908dc7e3210a73a04af60a6e969ea46857b9d9f5cc9945d2d92a02b9)))
(b 127
(k 0x5cb043062242a5a5c97e56b24325064293eaec7cf9)
(k 0xa8b049932d1f40452ea2808a5a864a42886ae48ca4a60a0286a85350d28ca1a858f886cf65a2bc5091d2852fa9d44496a680a1a5fd6d2d88b24e309fa4a86ac59acf)))
(b 137
(b 171
(k 0x182ad14e92a62829d69fb350d37482854bae4a809826593218482ae697a4e43264545228fa1535588715a5355ec98be4988f63890a4bb2ca8a6e9ec954e1519aab68eaba7147ccb4fe1ac3)
(k 0xc546d174ac85404a74c418287d84954cd1f53a026bc949a85363ef9336a29fa628ba022550f47e4acf08fae4c76098a4b99e0b98fa56f946d3125c95053be53d38c9586df))
(b 179
(k 0x92b749b28d1744cc513218d92a855d1aaaea151b6087ca3a854aa2615d7caf6c1254ad1f3253749d44ce2b9)
(b 113
(k 0x544f535483375733b4d31519dab24aa151133c44d2b215866e9aa51853a2d17495728899e3555a71)
(k 0x31431cc538c4ccf5845d9866296e5699e9528c1114ad4d5a5b8714751325b370a14192b255c98ac9)))))))))⟩,
⟨(b 137
(b 159
(b 111
(b 88
(k 0x2dc84f729c3de4265a0224a6d53a2f5320253a5d2d0f794a3e968464b72949d2144a5e0b6a79b996c5)
(k 0x22d8e5fd044c8f63197f5f29c404c75297e5688fb14971bd324794f4d12e38a823198a22d63315328c9966994f2d031a9d1e928de29d163b87bc851547c9715c8b18d32e7))
(b 91
(b 188
(k 0x1ba7b18ca529ce720c4dd4e809b66082d1bd9669890c64c132ce693)
(b 174
(k 0x4b429e529fa3e1448b2b4cb29e5b5d0c790a329ca8a95844b14a79397f4b196a2a1a93a4337)
(k 0x4cb148b32c4995a45922598e63cb1c5063ea5a8686a2e90818d16891cc7929e5a12132c3c28c7c90a5a939e49f45e6e141485264cdbc86926ab3e652db12129eb24852b86a0265a3309)))
(b 99
(k 0x424a4a128f374a1a369ba5a86a9a3692547cf5848a2a4cf98a9c4db18243926305128484ca04933695aab)
(k 0x1150793de2aa4879848da4b5b669865aac832948f44a7cc722a0c715314d726d1e7fa5e24ab335c913d98e6d9560f2936995aaf))))
(b 155
(b 111
(b 183
(k 0xde9918c7b2248b24c2269a94aaa9b9068ac2429d264c93621912bf0a72d8f24591259a0208ba9a94a713793a72a0a7a99279a681272f9)
(k 0x26f2109b8fa4e6ba429bda50b4541f74194a5aa5a7e2433f243274666f5120a84a2ab090b4844a513153d65a2a281314c324d2d0832258a69916973e63f5d))
(b 183
(k 0xb29361c4934c4f953923152b4d734c13782d855f454e241ae70908aa42a0a3d6669c8cc7)
(b 189
(k 0xc58a916248da4d95a659ae3ca3cd3020cba7fe1d1e8fa16569f29129c5193e4894e3c95a6b9366295e1516ea3d0b8a853a83613e6126998e71)
(k 0x109454d307363a128aa7e973fc47d2931e924fa7e8b8b4c352d45e2a15aaf45c9191899d2d5d534aeca5234b541849fec50e24fa2e84a2ad7))))
(b 167
(b 99
(b 179
(k 0x24b730d4895753734c3bd0db0a9a599867118a49af4576369496657a6e97)
(b 189
(k 0x9ba9aff34d2d30cf92b421a8136aac22b334995210d4499d154948aabd0645a5acd)
(b 183
(k 0x5e92699956f5334e7454aecb4266817a99a57a5b4d30c2c35352656908cd998b0a3d332b4a92aca534e7b0d)
(k 0x4559a6ba836912f4a57a80a5690d74b0a863355994a329ea4299a964a5334352b3366f5109bcf5ea8aa86565ce45586535614cc26779a698737869ff1b))))
(b 111
(b 179
(k 0x23c932b49ea32990c392be43bcc22828b808c6699969708916d3237906318f280996c5)
(k 0x7939c2c27199ab28cc150132c8326429461266a227a994652f6282da4c671dc8f1bc13e7a9925e821b69322c9980bd4908e28c99715))
(b 115
(k 0x2644c92e131494e2a9264cb4551f47acc23ef94caa24f996498174e633d44914b9523cb14ab)
(k 0x2acd308f3ca6c6152d2d25cad12ea3912489ae7c9367784f51e4ba5af53c95ac505493d1e8a8ee319327c9a611e4c9752eb3))))
(k 0x102971c52529a8ba6e5990129d374b89924d0103bd06a2973e497c95f62e98b1f048d1dfe6294e314fb22c8f294935e85ea368abfd514c4918b82648f59bfd0d1b49114a30eff4c94e49af64ac3))))
(b 133
(b 159
(b 161
(b 91
(b 101
(k 0x1967310cd722cad2dc48916438f256a6edb)
(k 0x2dcad24e96a5e22b2f49e6e24e9945431adcad35c7f6f0738a916568cb3d86563829195373045d6dd648fa967ba9ab088aaa3214ad194bd2747cc59d842936413166e116a72b4f72de7e81))
(k 0xad12f3991e9ba5a132cb3dabcc736cab08b55936c325e58d494dd3b4bc4de7ea4a9aaca771542843b6cad12656b1d56a7))
(b 179
(b 91
(k 0x283853042cd2a429826db1a305af3f1661aa7e4285bd752aac8aa4fd834709a4a98209d9564edb45545b28a2c04f7968a4c55234867f370c759a7e29c8b2dd831b)
(k 0xbac930cf71c46b9669796e9d98a9f29c59a768916e27e8da9d82628994dcc5649664b4c546d1285))
(b 155
(k 0x4840c54ba261ab6cec7145d254fc126a71cd2e4d98a3db1c4ee42a5a4e4852549c25e4ab35167ea6a0f1515a29f2d5161a5966eb089cd2537505455981ed2eb32dcad9f98323)
(b 197
(b 95
(k 0x9731cb351c434ec8f2ad23073438ce378ba4c9f29bb6c389220f35d658ba4c93611e81d25667b)
(k 0x1e424ab71e5376d98e28a46972b4c31160e6db1e4b71852e429ae48843b04ad1264b90a4cb1d4eab08b639365b80c6875bb6cad4bb24b3))
(b 119
(k 0x2dc4b53b4a86dc6ec28ac6425c856d860956db5247b314cba5c3c15ac198a5aa6a0e12eb72b66f2f)
(k 0x15485244a710f53c6d0d0db6195146d1953a069184be469bb6ca71b71b4b88513746d0a86a1e41a9d032dc2de369ba5e48a5e96c1))))))
(b 155
(b 81
(k 0x91a76a4a448684b6468998a269b9fe8f94eb0889294ff4553949c9b47e76af4fc2ddda5195ac914e388a364a6e5998644856c548928cb348d442fa4e3d9f25f824cbf5394a7326cad0c6b31ee2b25)
(b 91
(k 0x2470d35c51a1a64886b25369b8736bced1508ac358a3ca529b96e4891610d9f9c4914a56623e7122c87295ae56d440aac7539ae599f29d8f62464725)
(b 86
(k 0x1236129c488f635d17244af495515162a73098c5d518a9da56974a30a35395a4d848a8d0d1c58a27dae890e21c5254fd590519c53e61923518a9da0f657a4b81245614fe46b3)
(k 0xa735ca34dd232cd251f259996ad9ae8f9ec3fd4e4d9663da4662849ab48b26d07324c52e96e09fc36a2a72dd37116d73fce2ed))))
(b 163
(b 99
(k 0x8bca51f2d4c13fc3fd1f8d982839c52523694a3e0daacc951b7f96689a5c8d89ca1cad264ff639ae1a88dca512ab)
(k 0x2c23c8e645a7cdb25d252b4609464b9325695609547a7cab28c97659fe91202d71320f6cb265250973dcfd3e94912b3))
(k 0x126a73e413657d1d0d8f886d1e5a4ca4a1554cc7caf26ca342b2523093538e645a0e5698a29d1f040a1c85539372531586ff))))
(b 129
(b 155
(b 111
(b 88
(k 0x83538144ee32a9a5682a2a5b2b42ea2d2549c24e679b9a6629fe9495b21)
(k 0x13c8f2b48b0ef458b612e2e99ca35f8851748b49d3f574f60862e93c59256a0a8a93cb4a34f4c610c1d49c831124f4fcad2c64496cdea5))
(b 167
(k 0x5645a9f69fa2696a4a9ba149f10398a7e929199ba868ba567112542850486a52a33724d3e14a49ccc21b2944a0d3f3b54ecd)
(b 146
(k 0x4f99a538ba932b4a9)
(b 174
(k 0x29c4a531a2a5a9e89fcf64af50bf2254e929664d9264f952cd)
(b 97
(k 0xba38d25213e465ac656a5c2252285)
(k 0x15194c35034b4fb4c50b0854c69e7dc9462a1b1f10d33d4a48a4a969f60e6494f839a6ccb314d322d2e4a51f09786a0e98a068f90b512452509fa2a3efb0977a9a666cb5133b))))))
(b 163
(b 99
(k 0x24ca347cdb304ab2d4242cd20525949828f8e28912689a3ebd10e1ce713346697b3d4193d8f95aa2820a5b49b348f22c8128e6709)
(b 107
(k 0x3bd4a7925c24d564b95291097bbd4a448de39a2cad)
(b 111
(k 0x8eff242999a70944d1f04f7fbbc90a5e89a3f01)
(k 0x19677a247d1c4c103dbbea260a528fa2680a5a51871234cb849b6cf1252449332dfe0f69124d566d839a4d822029147ccb305121568d32c4792671334d38495aaf))))
(b 159
(b 148
(k 0x4b96a9d849ad49f91a1a5ecfc90849d052b918a69cd5f2cce797bfc892464ba7621c8b24c2069a869ed6a10d9da5c852ac5aa1aa4a76bcc8d1329097a948f7397a13f232d4bd225271f)
(b 142
(k 0x212af25c6327c8f4a4b509744953514d384a728793e7fc3425eaf69a2a5d88a9cd1ecb0854993617cbf4b93ec1)
(b 157
(k 0x9325c9f12e4d90a598f29bcfcbd0b590a323c8cb96c2414580a24de5a9820f2972f48ca0260a24b54991f1f)
(k 0x4bc48e7f194dc9f225094b429a9397a729ba5aa2c041132942526cb025e8ab594a5a929ff0d17e5494140526c1))))
(b 167
(b 157
(k 0x1418ca7690a948d2b443e32166cd928f24348d1e65a65838d04cb435252cc9f8f95f28a8f9ff0d4bccb9dabc2154a499164495a549464f8f2b5)
(k 0x12513b97a3e65a1a90abd53049d4dea45a1a4353692ad44da2eaca8690a5a22f4150d2f4c52d57841b352d2ce4aa712d97aa6cf))
(k 0x6314a15e7123526894fd2544ca30b6398ea56916538c26093692853afc7d1c477c7cad494ab5e966151b0ab2afa7af55350d18d97a7690ab680a929f8de9ea1b170cb3dcb59eff)))))
(b 155
(b 121
(b 111
(b 88
(k 0x93814154148b1059da72a296cd3)
(k 0x224224de29c971bd7e83174e712757a2a2b89b5f8c68f31c49e5a5ba2c174b6175162a25d204f515cef41939204834f5050bb273193f13c8318c4d89e41ce4434849d8c55ba0e31c9cdea5))
(b 117
(k 0x2262a539370d48c2261b1741ca9043906c786a2a226468ba2676a7c638f27ca2a30a89456768babc2249b25cf92bcb58696944e2b09)
(b 105
(k 0xa1c552d0ed4fa12549923c9124ba0e1074b2945761a712a62b5148c8a9765f98e4594a84820e2ab731c18d5e449f6a54095325)
(b 99
(k 0xaf7fa7e5aa049f2250915122502288e24d8c6d853f8498d3e55f0d12984a6e7f9122431542526969cf250b0c9e2a8c9da94a4b07)
(k 0x107020d2e8ac950a64adc9322c1c55e918d27fa8664a7e12f0934e4a6391283a6cb527d51)))))
(b 161
(k 0xa0c7cf54ec3d6464857a76a6252d2540d218aa1b3f08b3d851bd57a599da8ad4426e3e98a4a7e9234c5257a87aa153149521458216c2c38a95b49)
(b 169
(k 0x32c8f225432bd174fcfd14ba8a7e89a165ac54f934c54dcea1a7f2313f34cdac3a66455194dd234a5454ad0a7c95b09)
(k 0xe31573a3e51a0276c1c85159479da9b8b0c55093253949c28d931f4284de32f54e52949d3f5ec4ca7a3e908f530692b0a523d61224a6d47c9128c71424bd738852ce7f23))))
k0)))),
(b 137
(b 118
(b 200
(k 0xb542b2cb937d390af84a2265bacf728ef505aa14e5589726f9ea759664595f1f1b27b9ca579be9ba67150c57b8cb8891669a364549b445bf0d)
(b 196
(k 0xb984b14e5172df445252cc6f9e6d119a79a14fd08ab14ee75abc4262a3ccdf495368898643d970d)
(b 188
(k 0x262c54cd111365998af715e799622e63e88b941cb4d84a669faa2314df7ba23153f4455ca429228f9fa588df2bcc359c944e562619a2789facb)
(k 0xf34348fa2aa7916929e275a1a0b92bd2d72b7c9699a70bdcc33cc37d3662c36730b))))
(b 121
(b 174
(k 0x6f58a5a8b98699a12928c6cb284b92bc515514bd1d7b865b0e2e5a97248851deb2f4c53716997cce12c509d6192d2ca99c9545435ee15f2f1eb3d11d4ba6e99d1612a7)
(b 154
(k 0xa7123a2a6697a8f0945c0cef791a6286b3c2637197a6682a7a424b15394325)
(b 164
(k 0x77067ac4de869a257ce4a5a8e424b188a5a8b8af2c64b33)
(k 0x8197b94213255396a1bc4b1d4ef2e442511a2892b3ca79798d633109f67867a7d17315ee5395e25f234cd3d55d1d84bc4263294468a9ea4a85a3a2c6cb496730d))))
(b 115
(b 136
(k 0x4cd39053d9e4aa39e22831747d25425ae88cbc8b)
(b 154
(k 0x4351398d153958d1b2373d0f747d13a2a7b4113347e8298a8e779ee8bcbc262f7a2a7a28f094fd3145e5e6fc541570d2267a919629ca82364af2aca11be5f25)
(b 181
(k 0xf999a74931ec4e65e82c943e4de59bdc2831f4c45a9c9e2589d68aa0a075dde128ad152f4153937b2c2a367a2a730d)
(b 190
(k 0x2c5961d11e4b9229d1dc3ba7268a1a82a4c4e9ec314cb444df29d2e559429e8f715)
(b 109
(k 0x4550962bdd25284df2629ca7a92c34d11157b9a225c9384a5a79909344f6a7)
(k 0x13f1be53cb450a125191f3128275a5aafa7e78a0a868b13467211165a1a53cdc86a272d8a826f11c4c54f129cd197a5d25))))))
(b 109
(k 0x8b886b75178a9629191557bdc8ab7c12f7cb762afd25ef325e77a8e8aaae8ea66a08df091313edee99a4a212e54955e267098681ae2b495ef2f425c2d307937e4a5a92e6b91f37c973854ed1)
(k 0x2d47525c27ca3244ab2047529c934cc97658b525d8add33c436465db8421a92bd59e23ea74cce5434ef48c84a5e9ea827ba8e7789ec24fd45d1f8abd58aaf)))))
(b 157
(b 200
(b 109
(b 141
(k 0x52c4c63291d9c506333947c3ae8eb4a3633e4da83a99da3f1d)
(k 0x47cdf0f3aa9a215ed7344f58494148dfa3450946d313f5bf194ec5a63a2533b4c5be66a5a8f9a28d9fb0d02771da0bccf55458a15791cc5393d5be598b0ced2d47d2f4c5aef7))
(b 118
(k 0x196850a330d625a96657c7cd102463ed92bd96f537c26dbe12ec518d9645a7e23adf46c6d40d1147dcaeb11d72a2211d4ab14cd345e64a55d4dd1d4e5bf0d)
(b 115
(k 0x47ced435674e41edd65893a498ee97196589fa75c0c27d9675832c7116a7c6f0cc282eb8c9ed0308b65a4dae7bc8c48d968ca3e868a8cbc57497234b46f4353b6b9a2f5)
(b 121
(k 0x10d888c64dac49322d39049b2db2545ee2624fc8d1d4353b84b5c5049f7ba064fd3388a62f5)
(k 0x42ac4c525cdf2ecf33f4b53448c9be8fa227e9ca7b97610b1f434d93953135c44dae6ca228fbd596af)))))
(b 196
(b 144
(k 0x49612799be8e936b9374f532ced40c24ab9849da688fe81996c3)
(b 109
(k 0xbf8de3188c34d09434469d47c7b12f9ca4a849f2ab9ea9321a979ca928a0c74f549557849a277)
(k 0x273514dcf366c3cd8a619dc4e6664b899b0e3e9ba74a09264258a6c9be5996e4299625ef12bcd98f9a2f5)))
(b 188
(b 109
(k 0x37e628fa6c84a6747504fd14184aa281a3e6f9fa9db5cf92066f9e68fb94126d77a8813ccc39c9a27ea3f25)
(b 179
(k 0x1b331494d1444fd1627ab15391254c54161b5ce5)
(k 0xfd109a0a4a70a62d737ce526c186c57896670a4a7e8bb12e1695ec3214cb385ae0b361bd4cb57d390af6598a5d8b2429c2d73f527511be10357b0dae889fb370fd65a72f3)))
(b 176
(b 194
(k 0x334282f75c9ae7e9b3233ad1f3cc3f57261a3e79b4418a777b9fa6c9d61169355c89badbec7)
(b 198
(k 0xd747d25cd9dc35ccd918c67990966cd728d551ed72709a35f1fa79892c8cc734586eb)
(k 0x3ad8e9b12d5becf4742c759eb251473b93a7accd1d07ed1d2547c2e69661cc6be172c51312a8cac725c6375a6757)))
(k 0x778fa6e92972799fb411eb334344cd315ca1aa79d61a29f08ebde7668a4ab93ac24b0d4b51d3cd7275b1e730b)))))
(b 167
(b 200
(b 121
(b 154
(k 0x18a979aea8a7713434869967994e5c9af2946451cd7a09f323099c4d0d799af31)
(b 174
(k 0x13710342a6e6b84ea149399a1a5cd9ced12e819731d)
(k 0xe52e279a66ab8c6679b2b126c8b29c24e465ca0699a625ccaf1dd673b4c628e4da637759ca3d7cded70c59daeaa89ae7c97139662247774768f0d)))
(b 109
(b 117
(k 0x8aa5cf51ea931bc633bc2b9268e8de319de4f1ea35c9786889bd50a77cfc475e6618de7a9de9b2be79a5a589d68aa6f57)
(k 0x86b7c9b35c26cd3639a2679ae391ca9f0d726c8b454f6379b451d9e7b9be77a3621ad3455ca37daea3))
(b 115
(k 0x2ca6cb32ad130c758a2a247191bdd650513555313fd157ab143f4fe7a9de53b442add26893667ccb2c4f94558b0d1eaaca6e1c4d11ee0610d6fd1d311975750646d7)
(b 118
(k 0x2cc0e4a726d3147d6aba966e52ad1309b32dd626e1a8aa3e599be53b44042c7de6518e5628a842abc977a865bcc8937ca705972a5c9b75926c5)
(k 0x3d5b2cb086b95962c4eb629de599fa6b835d46cb34488a1a7ca4624daec57aa2aaf)))))
(b 196
(b 144
(k 0xa39eb675fced4755740c2e5be579e62bd8f689cac72ce9f8f135d960f162d1d5735e329281b58a659af6f4958f67e1ac3)
(b 109
(k 0x9d08acbefe06a6694a368fa4aa0bd4d34747b4146355c5cd866693a0e2c5595ea879a6336ae9319e729366b80752ecd26c331366330c9f10d7aa7e8aaae9320d8a77)
(k 0x344c5799de72a2a6b9e2af0771cb1cb704ec7cf31194e6ba0a9b88accd0329d0513e3699e79bd5374982be3ec533c4dc3451b5d373bb0c788f167a0a8a88abc5059b9e625ec326ccf52d29495eacd)))
(b 188
(b 154
(b 198
(k 0x61bc4cf28cb931cf31e6999ae53a4aafb34d1)
(b 214
(k 0x3369a9b35cfd1ae6194666cec2e5b2669ae6fc546696b25)
(k 0x5366219a8ba8a4a8f9e6c9dac536daa39ae8f89fa8ec32bc70896cd3bea279d8c98a7e5b68eaca4a1fec528d234a448d3f6198ad73cc48d9e78b36a367)))
(b 174
(k 0x2bf3f35d47099a06cda89de63899bc66e13778b14df3945396acd3457367)
(k 0x9fb854115f37d720c34fb5d373cc536a240e8ea0a6e79ae6cf31049b5d868798e48cc55cbf46694662a6e7098e5c9378eabef10e55ae8f1f)))
(b 198
(k 0x4eb0cf55ac3c4f56698e799737324c2e7369b9e631e3e7e83b5ae8f9e3234dcf3af8c528caf3cdd719)
(b 190
(b 164
(k 0x7ab14e937ce535d5734444d1151ede8a886dbea292a6e24cd1abb0c3ce968891359e8e9db2e92a2a9b84dd46cf18a88bcd252e6aecd)
(k 0xa5ecc7a926b5a1a58d9da35dd571474ea6252d477a830ea2e944d1f4fd555362aabc6573))
(k 0x1c35f91875d1d1f454f1969e625aeb47ccd3ce760f1a69c2c33bcf31e6cd0df519e68fa8eb2ae66319))))))
(b 117
(b 187
(b 118
(b 144
(k 0x214af18eaf1908fb2de6a39bf4543455e328aa1b3d)
(k 0x1f2f13dcf3215475146fc345c857ae4f1ab8fd65a1b39042d163e99a5e9c9de7ea1ab12329e996435f23cc853e50da2bd43c66e6f9fa089b7ce3512bcfd5c8f92bd1d3f63f15))
(b 109
(k 0x97c5423a1d8a9bcb13e4a30a382a46978aecf4f94762a932662f9464b86f2bd0d4483e5d2f737d1d3f62a631e66b95ea39f28aa1a23b1535d33464a74353e7b)
(b 121
(k 0x10d35d150938aa0a3ba5c7502c4aa9f7ba6e6c8676798cf3)
(b 115
(k 0x49c54b11d4eb1ae4f92a7bc8c7721a27c3b6ba0a538ee679a275a5c28d3e21a9f28d267599e589a2f5)
(k 0xb122aaea0a4a9ae758f54346329d26454b54bb7428a1d12e46538ee2b9261d68f2249f25cc611e5898c9779923455de21a1d35c7c92e679e65598cef115789ae7799653a4deaaf)))))
(b 103
k0
(b 177
(b 151
(k 0x24ec6869d6a30b9a2ac4ed23eaa9ea9c89cbbccb4289fad61ac7)
(k 0xef74a8c970c735d0547cf5749fa4ba1add45c4dd053d5d2cd1d24f9fa24d2331e6e14ee937cfd759594cc7531d0d8fb0c86a3e6c9453e5fab9))
(b 151
(k 0x7b25c829ea4b9d6a33b42c546829d67ea3e4b91347d72850c389a3ed10753d58623f472c51d5c996669f2768a2c75334658f0d)
(b 159
(k 0x1446f8a9623dae4c7344455ea68a1a1414568a6f9198ec3)
(b 143
(k 0x48dea8524cc71ea4f92667b34d116291b0c2b2f745e2a9da46246b54298eb9)
(k 0x5c63ef13fc47d2337a1a4551d33d1fb892209742972dd534c733422add5c9ea5198e66c36a2f705cb74cd7b9467a9e2162f73d51f33c1f28ec55eeb93acde454ff334cf3c61b17)))))))
(b 177
(b 107
(k 0x72b34dd0e166916829ea932143362a619ba6f8a8ce61a7ed1434606619bb1f125434d161881b94dd63a72eb075a1a9cb958e669ea6ebcc3664a1a2d37ea1a6e9ca18ee5798799d4dd52d25475beb9)
(k 0x78a3e4f9d65c9fec3334d1394dd11f35ea29ba2e75972d90c34a98e5db7c2cd05434973d59a758b326d86e90b12e5b266a1af3))
(b 121
(k 0xe9a299f0d414f3072c967298a0a45a2ab9103a8a1a919fe246e1679032c572d7)
(k 0x1d6cb374b933ca714575b94545ea5c9d68a99f0d0a37098e10a86a4a8ab1ce135dca0cb8f9d6c733da23adba24b0d2154718ee5454d75c8e4395c2b727e689ee6f99e81a8e42966519d2799ba9f)))))))⟩⟩,
⟨⟨(b 137
(b 111
(b 84
(b 127
(k 0x51d41494799fe84a3f5d047c954140bed1b15d51c1c6f)
(k 0x50424afb3cd0a51840c949928cc16f92528c993bc27a0682c740440502518ba3790acd0fb48dee8ca36899be31c571a46f92897c4cfb4e51b48e02c3))
(b 96
(k 0x97aa69eabc970c5a3a268aa364aa4ac312f54e029e98a8aa0462a0240525409fa102fb404ab41daa4a9ec3dd124055e4aa326094693)
(b 92
(k 0x47d4a633bc7b23c671dc869e85fa047b11f9ea8a96a82af27ac327dec2fef677a826398a618a54549547e8a5b49c5195e1bcc718c4f1b64e4ab6c27aaf408ae37a8a3d92e51986f9)
(b 88
(k 0x970792541f578ee368cedb25e8ca664aa6ea086f9466d214960fb44a6f2545d1346ea62bd8a5b)
(b 98
(k 0x13cbf015a259a6a9f25798c7b1aa5fb2606592a050164cd531ac67b9f29390c3dd86799de0d5579bcc33bd2a5b)
(k 0x106af25c9f28c8c88614177a66431ed7e027cb57eb319ca31465b3e4db318ee41a3c6f))))))
(b 105
(b 115
(b 84
(k 0x51dde989be23e4a8da2a9395c4552e4792c8c9ee939439287260a26a9)
(k 0xe24aafc338478ee712568e8da2623c7792aa47fa124aa647ba12a8a62898a2bde2a7caa644d532553d2a647a7a6d92a362123ba24792149520552a1))
(b 155
(k 0xc72a5230f6af2fc8a9aa4688ac7cfd4b94a63b748f88fa4e3190cdba3a0e23c97215168aa8c988f6509364b90a7e9518a8a909e9ed423991eaf1b4dd31e4a81)
(b 127
(k 0x7dcd498c252941d1b494dd28c25e2a7fa4a8d8c783a62409462ae132d2125295e5f88b6384291707518a3a54a32949b0b8cc50797abaa1085a7a72a4ab693a8a8b22a97be4f61bafd3ed2f1f)
(k 0x23292cb41f32596a3e8125c12d6ec65014dd2e0dd97c7c8ccb55efd12e7da4a5195e123a1abe3e234af264fd96b7c48d7e469465284b4867b1dc7336d0928d5ecf))))
(b 117
(b 103
(k 0x1312648f2844c91e3dbe43d91e4991f50a2f1508acce3296a4eb9a4620260a865e18e9924c4268e8aa84f98f9dca5)
(k 0x1ee9f26c9945c91424df33c89294cd084a85764a9f2479321cc127157b899d1e126d1e54a3bb0c51cff3dcba86a2e7e9e619ccf099799e4fd2849b9ba0ea9))
(b 123
(k 0x8b3d9024a9524d92e10c4a8e67b57aeca31232bd1e4b9564a94610b2536c551e552262a94549728c25f25506128aaad16c30734a842a94af4de2a4488551a12187231368ac34d528cdabf)
(b 135
(k 0xda5f9564b946d52a4c71525594251b044550242942918c64aabc2a50a3b8da246f94bd09247475051746c2ad024a842becab234db255085091ea50e260aa425f0954aa6379268aaad16c3)
(k 0x929fa8fa85bac12bc1c66257a023c956308a1244a9428e6c3))))))
(b 133
(b 108
(b 97
(k 0x4b50ab33ed2346c1c6224b9f64453b37d317b9ff3703bc9dee7ca5f0709759a221374f9aaf72bd0a6fa0f1f11f62aa29da3645a0e0da9d8c71b47d076a893bdd1f4fc94a3f3d43e22f3)
(b 132
(k 0x11f5092aaf25cfd37c57a7cab2d447d5e4b92a4f9568384ba54cd9296af3)
(k 0x1aa8525c9b92a7ea0e4595c27d0a5592e63141466a280a9211999d451f18d4956c8c9fe7ba0f3d8a9e641c9f2d31f3042d64af30c18196a4b9fe3fc4f8fb565e6d)))
(b 105
(b 165
(k 0x546467ea5eaf28cc70852bca34f98263b542851a91838d447722d4658d234552722d5b3d98ef7)
(b 95
(b 76
(k 0x21adf2b28da4ae948d3122a97a7e9191665aaafd125545aa65933032366aa626f9254060614297264cb7ea1b1f099219426591692886a2a89d452548d02204a122e62f7)
(k 0x730e8864c946418a34595c22d4a4c8ee4b36c4b90a41b1c1125190d1e639326d85458e812ad3128d1663))
(b 179
(k 0x2ba2c44e8a97a7a2bc953da84038aecf64322c734b89e8292328d2f45426d15a2a7a97a267b509dc3d83da84997e94a65a260e2a326523454a5495ee08b63a94a11ac3f264631464c942459edd285)
(k 0x224fd0a17e9122862266a264cba426c8b4fd2e578918e27b50a4af702ba2dfa5592a92a5a8988ac34455fb2d1e4f94945158f1146dd24c5491172318cdb27e52c55257ba1503))))
(b 117
(b 103
(k 0x3dc86853cc8f0f6799966d9f29941c3dd1f429e632c553e4f61971f40a0e4651544461c7d293ba840ca55454c150922408f21b8b66d99608cd4543151e494a3e79b2cda93)
(k 0x11f7b9e6a1036c35268d99a7fa948108f6f9026192e798368b67b2043721c9332c8a8f6734f89f30cf741c36ba5113ccdf11f8aa0542bb0934a9e67ca0eb5))
(b 120
(b 103
(k 0x27cf311f4994252aa279a1447d0a7f9229513b83898a0ea10fb92922857b92e6189bbdd1f3cd273fdfa6d)
(k 0x1b4a3284972acfd254519fa7986d3dcf32153ec126ca506d21511498919b49f529364c956c3))
(b 135
(k 0x25e47285563ca2a4a9ecaf086c7d424a95e7f956c336ca331c1ec9f255423546911b6aa3292bcc4d145868aa5195646a4d16b50ab28d164f48736c9522d5328c4351636e4a8f8f288a4d42c1)
(k 0x1261ee9f47d071268fbf542c13cc3f51f205424cabc4450745849a446d50936b5))))))
(b 127
(b 165
(b 69
(k 0x2373b3fca3445153dd315147b9e65453f51c9c2f67a49d3d4fcff51a1b1f13d929460cf51bfc9b8f9e72f)
(k 0x51c7cff11f3d94663acc8927ccf13f3fe7a8f9f23fe5eb711f2f68a77a2a14151bdcc7939fe0fd96accb71bcfb3ce5e8b))
(b 157
(b 179
(k 0x429eccb087214975b8811dd7a6397e4aa6cc30a13f5513d85053e88a0492cf612869863e58e0774a9ecc332ca55eaccc1)
(k 0x4bd6e9b25c868f69eacc426328885e956afa04c12541eebd40a764acf49dc366e85131a2a5e16f2f10d4da6f0992a4ea8a228d98e9f))
(b 161
(b 123
(k 0x12a8b23c6d2f4972fd092dcc10772950a4797a65a8c4792a52a2a5181964b0928d1549d16ab)
(k 0xb70da469ee4b8d2b30a3a2eda65a2a928b727aa795197a92b3306631f2ac0389e5295bc6c40e36a3b7d4646c7d0a12dd1b92a5aab51d7af3))
(k 0x5ebcc27ef79485ac6d252950914abd7993ecd33c8a9be989966784568a84a3e9b9fb3f0cf7b93f31598212b742bcd15444b35587bcdce947c5763e6090a67b7d370d))))
(b 135
(b 157
(b 193
(k 0x27e1a7ba2ca93149924ca5254448e22c92abd08127c8555966bf09ec95194365297a6a24d19435fe4f87f9dc53cff49569268ca9b295eeaf)
(k 0x4d5094b5293dd2f15e5e92a0a57baf4c315e45aad0d146b52568a9349417f095998a5596a54892cd4f75792a9f))
(b 169
(b 117
(k 0x1374919d394f4f32528fbe48da53534543fd2aaa98251cf98fa1337)
(k 0x125a4a3e9ba6d152dcb50c72d50a4f97e5794624ac34c523515425bb0454c859b97e31d234f9523498609b9bd1d6911b253e63e1454798709205233e4db1cc77254a522d9eb3))
(b 161
(b 151
(k 0x36c94c131c57a768db148d4c4a391a989ee22e32a3)
(b 193
(k 0x8131c852548d314c11195ea02a32ac15f3bb1632a9a7aa4a4a4d9ee12536aa71980ab6af)
(k 0x2bca32fcb50a35e97e4d98a8b891af49b52531455254f55e11a7728cc12542bceec51012c9829b61c7c4657e48d464a98a55a0660851aad0946586cf)))
(k 0x6397af347c809fa33d4547cf7a485495e8511f5ea8b03a8a37231197e828cee4cb0ca9848c77ba6e6089931cf32a501454c18d8993dc1d277224c18faa29ba22af25652c5))))
(b 143
(b 117
(b 121
(k 0x88adca523c95284f711e509029f2a47ba32f3)
(b 103
(k 0x28b2d205331b42ccee42c7c2335f214ee40a233708a8f2779b902ff115498da7c97a0f288cdc931465090b1f3bca451eaa409f2252bd51cf93de3f23)
(k 0x46cef0f3429765e96a59b1c4a90e529320f65ea22ef2d91e7c96e50a8c15315429465e91e3cdfe3dd192664647c773ce36c3)))
(b 121
(k 0x2151b1e52508951a2292bcc4692e88886a2c814951b42828d17134facc9b044626594f92a4da9a3684ac4c9f0b78c9ee809de6e4951328511255e6bd)
(k 0x89bcc8526cc312e5192a5496ecf2d4a892d12d42a8c8d2fc544858fb0c8143626949fe10986b0d374b48128d9eb3)))
(b 123
(b 151
(k 0x21b0936abc8b254bb2f4b541cc11318ca1a8390760a4a88912a92fc2d3197f91a608f7839964cd174661aa3)
(k 0x23d7eb32d493234c5304549827f80e2c54fd1ea959b0cbd10923d662158a83abc1ec8f2047722d66262431dc6d22dfe60a0ea3))
(b 151
(b 117
(b 193
(k 0x147869193c902a9304f941ccd14b8caf4cb10f8988c9b5fe3fe3e60a0eaf)
(k 0x47c3dcc389cc5173fd074b42770d8ca82a3a5a979828393f47d2d54460cbe264746c426628f85ec7e3696a5e83974a399a6396a97897c4d1f3fd5e839cc47e1a8da121833f47ccb2562711))
(k 0x8b54ad4af24446d4657a4a40a122232542519305220ab48c9509444c143497c1c8d3dd12b7052a9b29369165091a60887d44f7839114ccb094af746626bd))
(k 0xa35baf5014453f11651d424b9464d97e15e814949726d0d4fe6e85092916812ec8f2fc831dd666d94262a7c919de2f5299e86d2f64f07)))))))),
(b 111
(b 127
(b 149
(k 0x24f1f45c8fc052f03cd2d1a51a3e9d956df0a5c6e8a2a32341e4e99a561ae3e97a1412d162d92a388be378760ca8d204fd25cab214cf21)
(b 161
(k 0x7b9666d28507264750976fb94fb081919ca9506113502848ca53a344091e0ca693dd0329d32b9096a64ae3a8de10a9923cd64852729d16ab)
(k 0x469465ca3f072249548c2556a8491a7ba3e12a854851f9f912242f72251f42572fb04cca54e978e2808958f91f4f52f40612e5)))
(b 141
(b 162
(k 0x22e8fce54f4a5234ac4acb98fa5a81cbd5b)
(b 117
(k 0x28a8d2053b4ac5247244a568f081999124dc893a84497c434ba841f45f2269237a36479564aa4c22ec746833c5d2e959262193710c8919d7299)
(b 135
(k 0xeb3b0e48d25d1528d2311b93a5e94a468a99497a6eadc5c40d3348ea24cd23a4c144b8863491a518ea514b72b)
(k 0xf2930a296526a49125b03a864272da924791226ec720493224be4c8751f48943c7123a2c328d24992a2e8454b879d252d3a9093a45947d466b))))
(b 129
(b 163
(k 0x1510fb6f8c2f72a2ef1563892a3e91e44a9c97a9e8fa6a35a7301)
(b 155
(k 0x51cdc8fa5a93a668aa267514477942458d6971214dce2459123291e3b8a4c2d51494293375de7f21454b6b9)
(k 0x26f0945c91c948fcfd073ec8492e9f8714ce3e8d12d7e92e44a6e92a6a8da268388fa8cb925c891add2ef25e8f8de23f2f45a164b8d7010478b8ea24c7507149ae5d26f92ea7)))
(b 143
(b 109
(k 0x338552129c6f0779092a539128596c430378a50a90a2c514474291a3b91637a7a538653fe4299)
(k 0x4591e7ea73dcef48d1102da3c852255e378ea0be935191348d0b4551b41d1ac525c0a3498d2711bc9799891c6d1af1))
(b 135
(k 0xf72469591a4aa6e2073329d5689a4eff1fe9ba228d91a79a262d9057bb1428dee92bec25f01919f68ba862972b4dd1741666f1)
(k 0x46d0713389a4e8f8ea8d8a1cfd33234759ba5ec53ec3de428890a4c92e0932d8df3311f195323ca02b925d8a9191af1))))))
(b 118
(b 141
(b 119
(k 0x95389363baa48516c40922349520aca72152e6b0428fec62730b0acee10b42944ae9903ab7c6b38a1e299de2d87117c6b538ef2e50f4ad0a8b)
(b 127
(k 0x25cf1424ff2048d2cc195d2991364690a748d64c9167124411fb1a8cd64d8b6458e64ba240a71590b635ecd6858a71c4851ac57459324d92b11f4bacc8d39a541ad0a2d881234971944341ce6ab)
(b 135
(k 0x10f45c9116c388fa2c9460737fcad174b87152d114a8732651744b149b1223b821a5489244d6071a2da486a5b2b399314b52f47d2544516b3)
(k 0x959028b9222da9c973dc449ee544771a4891c5d284922988f7424ff3a52f42c8b17c9953ae419ef67ba2e272972551f798b611a7729c7d2644b50a218b681053148b68974b14b3))))
(b 101
(k 0x38d454e933246b2e44c8e60b69326a7e9cd0d2654e46b74f110a3587e238ce3aa0e468661d94e298b6102992549710795a34e6d5)
(b 81
(b 127
(k 0xf38da227ea0edd235294c52326d0d2cc4a93efb41412e6711b2d41d66ff0959da5a8f91f839d2f1)
(k 0x27cc90f24fa0e46a1add28cb32bcff2d4f113f3149f6ea465a95e64a1a519e227e9315c694b44a58a86a0e5121a83a3572e93ec375fa7fa4689a4a799e27d81ce7b2b1dc6b49c3b9270522e1adf))
(b 91
(b 133
(k 0x444a74344861a93c3cf70735998b230ff6fa6c22e4295a5efd)
(k 0x32c85250b358ce6a8a42d53cd113240e267598ca649ee8d8fa4a946898a2c35274bd1b78932df29c0ee39cae1a8281ce1b3d799de7b819d5271265e2c5))
(k 0x10d2649538b14dd224d5244af27cc9)))))
(b 97
(b 119
(k 0x35a14df2a4e916cab0ef429568b121808e2749aa12f80bc4e943478b545157ceea129c355d27ba0e4aa3e979be15288bc507388a2a5f0744d0d779f68f)
(b 127
(k 0x14c9721416ece389de199528f2ac430ef478f24092238956272a2cfd274f50a6b0a9428b63094e218a7214ab45936b92844588527c42a0e219c4ee3284fd0af7194d6b3)
(b 135
(k 0x8f53b5cf71c4ab39497089388890a62d88e4b9c48d498f242902394971d4e92351e23e97c048d123979d2e5434ee7bb148b12e429423e844a848525cf712d50a06713b83ea848525d16b3)
(b 143
(k 0xa7214e548cdd25c2da424b916839363b8a91dc9322d0a30ae4a1444af0a6429260e2e5509de5385394ca93c5113dc4496d1ec5)
(k 0x225113dc97214ab41cbb2449f3ecb340c0fb03538819225b2149727deed708525dee579425593edd)))))
(b 83
(b 109
(b 141
(b 143
(k 0x4ed2b4550d48c8aa7639ad2a3cb525129aca7697a475125262aa309)
(k 0x4282161b3b4b5019494e26c7329d0d8fb548fa5ea5bcc4571693a46f713b42a2e85ac68aa5e80816e8b494be5a92b24292a71ce0a0cea71ce7a47e8a29e5f09))
(b 143
(k 0x29daf294253751cf14341cdae4da5cf31217ba6e92949869e285)
(k 0x192973dcf310d195297e9365390d4a4f748c4a63e929eeaabec4abc50ad5085265017ea065392946de6868c53f4b32d5eedd25e7796a92a063894e86a1217cb52627149d097b9f6d7)))
(b 117
(b 91
(k 0x80bf505445090a4c35be7890d848a68fcacf7109869fa7b9e317)
(k 0xf7424fb3950d21a3aa024691e38d0c3c509579ca0e2df4261a1ca81374e98bccc7d9ba102a15451528a97a3dbe8b92947d5527dca4bd453dcef215d323))
(b 119
(k 0x404854b966f12546a8ea429113f54746d2e8b94e48b7494853bcce93ed2d424ea979474ed2547d1121f1b4b5014252e488255bf173ed0129c2867a82c3552e5)
(b 107
(k 0x972ac888522ea069a9aa8b9e65592253b748507eabd427d95281929434e940cf74b922d7)
(b 105
(k 0xab4bbf447dfa7bb7491424fb394548848d30d3751b3ed428188d558671d4fb1a50d2344261a7daa5ca1cb09375233c51b4b922df)
(k 0x24caf06727cea7d9e22567555b548d15653810b1f39cac97195aa8bb749b15e479ee539ca818e24d956d7))))))
(b 167
(b 109
(b 141
(k 0x2c6b9ccca5cace912658ce63c8de2f8ee48a633d0e28f8a774a62819374549429ca2498863a45929d5d1bce72f)
(k 0x13d86a5e789eec5029cdafd4791a4db545384d9dc8f90a7aa2ac6a392262ba41cce2469ee5596ad7))
(b 117
(k 0x14e28a46931e42f886289ca79a0472a468d142829264c91e11aa123e5e21aa45a942468e91b532218ee4d8af479d42970d37e7a7ea8a979ee5754b1cc6d10d13728a5c85334ade297)
(b 129
(k 0x53a34812bc9b244ab046b7d42b30595569348ca24d922b5)
(b 105
(k 0xea8b2ac1c61a788be97244c908d9e9561172195a8a868ca27e434ba0ad508d2892212d9790d0317d0212b82a5edf4fd2ee5)
(k 0x1025a936ff3ec8d12f46b94e93c48fa5e869f6929ee819e689a6e78b24af)))))
(b 174
(b 62
(b 141
(k 0x40ba4f7444952ecd735420adfa4acc9114e6aa4a81838a9c954b4913146974ae43a835d24854b952c9)
(b 127
(k 0x8d25c1952edd29d072448f10729c85479165492ab9)
(b 133
(k 0x3dd4eb9244b3254a1234b5172919fa2e5ee999225991a97)
(k 0x7fa9d0709fd94e69ba153310a99a4650b15110e27b96689a1adf09f9c5727e9be8184fe1a975a84cd1e4bba50353897314a70e6478b6b92cdeed7))))
(b 55
(b 127
(k 0xe91ee86a3694956dd132479ba59957072466e88d29c755591e57a0e46c2ae4a7ba14b341d72ff1564691147cff5991164874a151f29d72e5)
(b 141
(k 0x1c572a727c6293e4bba4b340d11095aaa527fa1a8db7c215ee8ba3686a22c9)
(b 133
(k 0xb5045ad52e6493e4292a4791b0d2ac0e7033f5115590a47972a70a2a3d726296a888d6f7)
(k 0x9b43507324214e6c546cb507bc84c54994e14ef7478d612e7127ca72d5030975cbdce6d72cc8982cea33329dfe2d61a7bb7d11))))
(k 0x25e4afd40c5796a81b75110e281b94c90dd6292e88a6e7299213b4294f3716c471cd72e90e24b9925a9424792a11164ba5ca5584bacd0729c952bc2151e5594e46ae5fed5)))
(b 181
(b 69
(k 0x49502b52bd4516b0327cc50f72bdfa5aa064893edd3944fd5124572515494fd6a8da222bc8162ba41ee97599e27491e72a0628af75c842a2c9525c8d40d6ad5)
(k 0x11a409226b9ba57872aecf71c53f04d7f9eed54bacc3f4856e8734fd5110a9fc85d2938254e6e5215aab91021ee8f578df3dd2e4ab1402a9cc8194b5d2e5992a3a9aa468e23a50ab5))
(k 0x9772c44af3a4d729cb50a972832c452b6296a92bcc72ad29fc0c819ba799ca539073fd3744d0374ae44dcdd889fa2ac2164a889673f23df62628523cab83850accb929c8f25d277f9e2d5))))))))⟩,
⟨(b 117
(b 171
(b 120
(k 0x2066625f3347c7961b8c1367ea8bccc941cfd394f52bce72b414f3f79a568fa8a1229547cf37185312d5add)
(b 156
(k 0x186e33ecc11e6aacfd234bcd93a47998666bdc7bac6799d291a5f33)
(b 102
(k 0x433845a9928594e3f8ce5bb7493)
(b 165
(k 0x25ef3334b7284dd0b77d9db53)
(b 201
(k 0x186e345cdd3ecc92bc809bae92ba858e66093225ef72ef3f3048699942f3)
(k 0x27ef33ecf739428de67190c7b8da72a02236f33763e769f64999cb71376695e61a5a85885cfce36e881334e939421a16f32dcf73c8219c2669bb63284cf57))))))
(b 193
(b 143
(k 0xb1da6367ccfc2fe36e541d47079a38866b9fa83bbc3128b987638dccc14369aba2e8d9fa56a0f01)
(b 151
(b 179
(k 0x98b2cf956d2f25f472375711b3c9925195a46d9672a8f63)
(k 0x46c8d865d251b29cd92b4f955d1741ee696b2e7155430ccf89a54a9c3c262cb89a2e569f299a0f2f0f9a8ad27e9638da2e051b3ca789d8d553b60f3f))
(k 0x56de5bb173ed074d4d730c71a3e83b3c649f68f93f395318b9c6a1a6ad909fa7a3e609928792a3893538d3f3051f6e853aa26496edd30cfb2e4ef6c99efd)))
(b 83
(b 143
(k 0xa3c5d1f35d233f477c1c0ad72e15ba559865f9f31b)
(b 155
(k 0x262a343420ecd389fa8b97150ccd45ee695033b36523c9f25b9cab50fb98a0e968fb918a4cc52b8bcbc33aba729f71f)
(k 0x375b307056d4d0b4be2ee54d4d730cae99225aad4ed314d5b2a3a0efb1236ca52869de32d29a9891b5ce397a9625f1747d23435bafd)))
(b 226
(b 72
(k 0xaea3a89a3ef7395173f423f45a5ab61939fa1e8fd1d2b2b626f315b51e26569ae8ba52e921a7997266c2c5ca2e868a3c3513799faef)
(b 50
(k 0xef3ac930b1bbde67d9fa7b8bb5ae3e1f2a37490d0b0b57ba2e729f27e8ef7989fb5dd2a1025a9cc92d4a16e9ce47dc25f926ad)
(b 39
(b 201
(k 0x13f19cc328626f3217173bd2948cfb0f326486569ce6196e7d99a0f3b190ccef7)
(k 0xc38fa3af932d170f794a267dc2d2304cbe4ce5687ec8d1f65cac7ea3e72a268b85453f6ea54b51c4fb47dee47cad42c8fb2de731))
(k 0x96a3f5d0fb8fa1693a3a8bd452307bd761a8ba3e74cac2b5fa729f68f8b547dee096b53e51f2b5e73108fcfe1a2e2a5bcce98ba5291986216b53a51f7b9f747))))
(b 237
(b 72
(k 0xcd434c33ec33d223895ef717e57986fd0f76695e5f9de83986e9)
(b 50
(k 0x2d62ee34b4c33ec6e8f942df691a52489c63760e8bb64564d7305298fa1e91a1afd1229fa3e578dd2bd6a5199228cfb094cf24caf38bdc28c8547c867592653a1627ed72e4cd30d075088539d5ae9)
(k 0x1f6c90a8b05077da2e72b64c333c23ec94d4912d5ba42c4367abaf705cb64ea45ca747dba67986fd0d78ba3e7ea0ee9)))
(b 148
(k 0x3dcd916382a8af311badba4fd)
(b 112
(k 0x26a3ee3394aea26b1a0af308dd6df2e9)
(k 0x2268fd252d79a0e749ceaf36433dee3941d234cb15b9fa3e6379883bcdd2b908992d1b0f28da1a659ede67e91b74b0c2e30d4fd83475e67d8712d53f7b87bbe5d2cd))))))))
(b 123
(b 137
(b 121
(k 0x86c448689a8ba4b3f24689a2e88a0e458e6951237ba4a8b891ca6224056383ad41ce2e42a0253a2696892a2d3132e232f)
(k 0x929cd7e852a49728c16340b962e4292e929634053141d2586bbd11021ab5112d44fb184fe1aad13d237c84294f7144516e115158e1a97a469aa4a8b91f15189a7e92a6a4d88956c3))
(b 162
(b 141
(k 0x436c651aae33bbc44dd685a1a88a0ecd2b4e1)
(k 0x12598a2665b3429c934b59b0712f6087332d9a51a16f743424b1366a1a83ba4fd10d44d1748d07b18a9bdd9630cbf399d685841ec665bbd4544ceb42c97a3e92aae64cde06d7))
(k 0xcd279ca394d72195b632c6c1a1a730b979a0e749ca919aef91312e56a8687ed8cb529d0732d0d2b5ae4cd113cced47cad1278f9f2899d2928ce56afd0b729572d)))
(b 129
(b 112
(b 72
(k 0x10530cef2075b57c3dd03779d261abf632b447df65aa0e25471819c62e5d345)
(k 0x14c9311a3c94e4f30c471869987ea14b5244e924cfe33be4245f26192e8088523f01434e9a2a4e1c4ab25cad1377e891325ee202c381a16c643))
(b 115
(b 157
(b 162
(k 0x8fcbc12f5d8fd150b23e97aa731)
(k 0x2076313b51a06851e4c92668fbac4750a39860a15631cca13e48e7b925998accbd271778fd148fbe4ff5123e92a067b82152250b05254fc8e6491f99847d3e9293d5340d35324ff31))
(k 0x428fe65b9c46e8b013e428e3e92a7ef744c75a5a51832f06a2a147758dce7b89bd152f48d1380c0c2471f2688bb0571495377b8f2e3))
(b 121
(k 0xeb3fba48ba1a72a6223b5b83903494e9434e58dad4215429291683b9c8196a6ca2e839ee25ed9324f72568ba36e94fcaa3ac7941c6729c7355c042d4fe11701214f91cdb27289795473495eefb)
(b 119
(k 0x86aac8532d1f2d4a108b4dd538096ae12b4eb0e9a2a5e184eb5a8396c2eb13d0727537185318d87f23eeb25cad7db744dd0a3f95a658ad053b2e629da4a852ae062c69b89e852b47f749f6e7)
(b 143
k0
(b 120
(k 0x7bb74af40cb901c626af42a3e4b8b97e9c64fa4a8bb9cf9)
(k 0x8573a02449ba142e74bbf47d92e80bdc41c867089dc7d311e51b1cd0b3e51d7da2e779ee72b64a7098ae525428e68d94e10a431de53a84ad0b1bbd5e734947f7385850aaf29c972d60303)))))))
(b 141
(b 112
(k 0x41d6311347de6f949d53079be54e5c92e748436493ead)
(b 121
(k 0x749f6c93acf328d311e6e346cf9083c4523409113ce62759f2445513cc733ae4a8dad44b5927b9d220efb5aa367cadc24af74b4f34c5495a9f28ba3681b2c719027ca1a80a0e64a067ba2ea7)
(b 119
(k 0x19b87d4d2d2d52f56b74992a4af3bce110d77c0497a2256a028f8b94bd1f2bce15b9d6fb)
(k 0x27cb50b511f4be6239b8d1b79a06b92bc146917b94e5c9b27795e8b88bcc4fb4451f6e8e33e4ad244ab204a7445e6c1))))
(b 99
(b 137
(b 171
(k 0x3ccbf09565a5ead96a5fb752d39cb089aa7aaa2044d5567e41d3197b3433a7e8f946978f20a140c7c8fcd5254349ac3)
(k 0x1254352d2d44c65e5a97e6199a196dd334794a4af92bdd1346c1f2c336a3e1496ec7cb5335965691f1f265a92b1d84c3554898d894934892d52f47e4af311f3052f2edba578b9be5635f9c2fd))
(b 133
(b 177
(k 0x28b573f4f328a79a6e88b1a8b3a4bf156a297ead145324a25d97f071035f9e66696a889d261be40963d8c7458fa1e8e9f2099b187ce2cb)
(k 0xad58c20f5b5fa165096e4599612f64a1529434bb2fd5b2d304a309bc956e7e942284cd83a22618ef12c3b11ccd4592b58d2f47cad23e7ed1596e7))
(k 0x2ac39cd9799eec12d48ba5a7392540489a7697982859db077ba36182f94b4a34c43056383a62e7107a9996a29da85ab6929f232d313e507494895ac6de6cd)))
(b 120
(b 137
(b 107
(k 0x13133ae41224d9891a3697291b0cef28d070a38390d4c4a99e622cd)
(k 0x1222231f245b244b74ef1e660a8c950308a5e67b92a92ae49f107135b24b9e6cd11f495227ba1a4aa362549128c79113a8a5e9193622c3))
(b 133
(k 0xcdcbc950a8985fa8884aa4af75151f4299ae704fa15e623ea36c841ce29da22852450f649871b)
(k 0x23a858d8c2b918683b64f7131808da4b5018390712b015252f4fc9727c7928d2d7b860c1d314452d012d47455a8e27cc6de6cd)))
(b 108
(b 133
(k 0x3fab47eaae4595a182bea0a20a14912b64a16acd1c60e4cb9c428514968b2b52f18d53888c1324b52464a1ee632bcb52660efb06d41ccd6c96a4888fa14fd619d20ca9141c8d08d7493283a15931b)
(k 0x2e446d7264a0e11f2b4b98dc0cf7131429fa5cbec0a29d73c1d82d91258082aa1b1107ccdd0a759571b749727d840572889f6857b8204feb5404808fe7ba4ad93260ecd))
(b 102
(k 0xdd042a22b5719fa2d4dd7994681820e61798e6819263cae4a3048c45f6808c292b84488fd444c21348dbe56342d1142b75b2c13a4214c12fde642cc141d2543421a163fa14eb6ea02c9)
(k 0x44446d867e96add404f341cb93a49291a80a66cd))))))))),
(b 127
(b 174
(b 117
(b 109
(k 0x599de3ca149503ca15eab39128e9bc1c51d4493641d093fd29434a34798c23f073950d2a9fe4a48926e127b)
(k 0x9b27c9707fa3e7b475073493ea72145158e3d90a7e9de3795695006697c1c7d8e3fc973c4af3f49677a0e254af25cc67721a11c6f9e886aace945d1f374c694a0eeb))
(b 109
(k 0x42a746f0853d49d5baa2759be2154e508cd1d08592a668e8de50cf4214aeef3949b06cba4654356610d40b34ab23ce54754e22536630c3599ca5086ed552938d1b4b455c34c3539367b)
(b 115
(k 0x8fa0659a8e7e8ee4fa22dd055ba5d70d0968fbfc3ad2e508f6a8a8e7e9bef10285bb3f88a36849e2489bee3)
(b 118
(k 0x2d49b3ac0651788e85a28b627b3f4a4f13fd1d436561baab3c5d6a712b394966e82163a9ea5ae58f8475ca9d719d61c4ab1d6a3a527f94e8546cef749fa13588a152d3f49b52e1ab3)
(b 144
k0
(b 110
(k 0x4b0dd4299a789c655a0e9d1025999a5198c7288fc0d2938cfd46c40c1d0d599e24b4f146d0d09f408d22d8aadd2ac2050a55c1c428aa86a1255b8d4e7b)
(k 0x334f44b4e946852ac6309d2dc612460e428de579424d9ca20e9d4aca720469214ef59b347b)))))))
(b 118
(b 144
(b 196
(k 0x61d1c792cd2947c912148fd5c55c94aea3e9a8898d90a1575d92895e7c634961a9b)
(k 0x13692d9c811574e622929294968257e0d0d0c529cb54ba1a4a9227290a21a8526d664d5394952b558cd211094a5662249110244a6d5663))
(b 154
(k 0x799be45da4b338c8546c47cf32158a5151f38d674710d8f90a71a6e8ba369b)
(b 179
(k 0x63244475452053ab30b33b93a42a4aa7166539ca31a6c1dd665a9f6789c63192a579464d9868b)
(k 0x11d215369d2046316c495664d9dce30852cc9ba2a2c3167a71a4a908ab5ce56fd0af29cee429164d9c6f1))))
(b 125
(b 109
(k 0x1bc41d024e819a75393d50a47adcef1eceb12d2aa12519ba40a0e748a3954813a43bec7078fa1ab31e28da1a11e9d2045d21417e0a4e9ee4a204ff2ac5d4360ea7)
(k 0x4352526c25d3a4891b26c790f64ec94eb53b0cdf2bd0703bd1d86579de5395f414f13d88f114973bcfd26cc6c504b5187ece50510af54085d2acc620ecd1e4114f24da8a2fa153ab7))
(b 146
(k 0x78b7c57cc6c5494b3334b513d6195e679665abac8b)
(b 167
(b 117
(k 0x518de948ae97a56f510d4da0a539ec1d68fa392e3ca3a257053aeae1294351eb93c53663)
(b 109
(b 93
(k 0x47d2946d254747ab852b1be7b484ef0714799a2e8f663)
(k 0x10d95a373f484e116621b2b48529679be8dda40c7458fa5295a3b570c3599be4590d47ceb4848967d1c9e99e428e3829ca909be2573d869d725))
(b 115
(k 0x29e1a75aaca311babbc4fb09d679f63b9d6b30cf789f63ba3e8d9d6519669b)
(k 0xb52acb328caf12145a8e928b74ae0a2369b3ed477a9e2cd0a7319667e90a7a831abc4ae1a7b3ecfd3c516166fb29c8eb942baaca34eaeceb))))
(b 97
(k 0x7fb14172c58f888b14cf2cdea4a5d697d1cf10b97fa366e9ca7883d4f6b93acaaa1a7898d8a7910d599726f96e70a2c5ca1a729c678a6c47ec6979e25c936459d623e774e4eb2ad0d3bd8b07)
(b 188
(k 0x1366798ab920e6298645bf43160e4593661bc4a39367da5283bd412b45d7dfa619e2628c509b7298ab918af11164d98b074467241cc533c9b45dea7b)
(b 76
(k 0x86c14ab04360ae56794208fcd5bb454154ebb12b789bac3017a054e509864d894bccf130d9eb923e829e2138abc15454a8553cccf2acc6c5)
(k 0x2ad4e812d4971bc9b2bc10786abcc637b14559ba62b0c70a72a2a0a77841d8b293c47929d1f0f367a6cc6b9)))))))))
(b 117
(b 148
(b 174
(k 0x10d0e989a368ea2e86cac57c1d0909561a2e6f95e186a71b4c743612e30e99f8535cb2f4fd3b4f53384a0eb9)
(k 0x8ea575f0fd4351da28753f455474b995a5e99ac446de66ba5a8391b7ea3b3913b2a92e848c65cc1435e5a5ca2e0b9a3ba4fd959c683a5e137334be12f5))
(b 64
(b 109
(k 0x84ba4f347ccf07fbf5ba849d24b884a5d2f79a9c1e7393384aba47933c972268e23b1f4e5f222f2d4262ae50f34a92e449fa67a2a12f674ac891e64b99a9b456130d)
(b 118
(k 0x11f48b94f13f50d2bc1d6e574a1a6f9fa33a24d926c3355e4a9366e91f244fd435e6a7)
(k 0x3a53325c25e7a479ba41de63c4dd3ce667d9ca15647bd5071e47d4449f1a28aa129786abc1bdb2798e24499e5792e2bcf333dca1123ac251145c9f33c97538892bc9f3cc9b2549729e1acd)))
(b 118
(b 99
(k 0x9b25c3ccd20f93b96c674552e448743cdeab9a4295aae0f34bda55775884ae4698a8cc334ee4b87ca44977992c4b8d27992a7b)
(b 141
(k 0x4e5724f084d1d727c9dc42896b112b799d257819c3a973a489a3bac1ed623495e2c5c61d33d7584bc2495224b521244ba57315)
(k 0xe94e42c5f29cbc43a5e26fa36899bb1503ab7d0a4484aa8cab6184292c47154835783312bcfb0619bad3912c57866259dd2e0474dae40f29b23ac4f70d)))
(b 76
(b 109
(k 0x2268dbcce93ecc30aa51aaa9d9be67a3a26d2b47612424df8ac344bd097aa0a47cd9424e98aa9c455ba82a1ae5)
(k 0xe204747bd54e7d9e2369aeaf16228a7e4b8aa4a8e24ac272c54e1e2a735cb15149599b0ce5))
(b 141
k0
(b 70
(k 0xf5455873f3ecf3374eb2c422af5579092c59a50c973ac25e5af513d2accd21475860f59e8bb0926623c55212c539475730d)
(k 0x61c549728c99a2a958a5a139f4dd679ec343cccd5192e109a3a2a7f0d14ba9c47e8a958ee51c35864b)))))))
(b 137
(b 118
(b 141
(k 0x12d2d51f1215c9a6d94340414bc7d0d4da4a6695657916f315e8f9d67d9e64b90278a1a23a8b1ec8125d72df)
(k 0x3f407975abe4ad3364c33bc172f3929de4292e26c7b25c8586b7c24aaf38a227e96ab3))
(b 115
(b 99
(k 0x1eacd23c9715668a6a9c9fe788da97a22e10899730925cab28a5e92a6657892b349768a742e63a9a9a2a1a669291d455254ad3f4cd114e61a579c27b)
(k 0x1c30919e3da2a5c9091edae509c33307ab3e663d942709154fd17424e11c3256b9fc257094959e50885d8d25485156ba230d088d7566509aeef))
(b 109
(k 0x345fa799bf251bf0d01ee3e97bcce169b94ef07bac9566f851274f5242e13bc7b84a3a79a9cd9)
(k 0xa370b3c12e2a5d95e092c249b7799e4b27420eaf2054e2570d21b2541d174852f6798d6270b34b3))))
(b 157
(b 141
(k 0x5ca3b094ed2f3b5393ac1e6df94a1216a9ca6cb38f92d505214e5d6c7)
(b 169
(k 0x425125aa22cd374c705c9c4eb18caf63b7c35e3e59936639be928b98e91b4951199a42c3)
(k 0x35d2ec3374e10f1619be5c88fa7cb9335ae79ccceb0eb6f9fa166b92dc7f6899a27ccd2e4e12ecb53adaf25)))
(b 167
(b 97
(k 0x19e8ab34f1384d71ae788e23c95f3331cb916666851cf24dbcd9e136c32edbe335af0d172699beef09598d9a5c976198f633dc27789b2c4b9173154acf113631bac8b2bd8ee5)
(b 107
(b 141
(k 0x1de70a74970858f879a748175916116f38699a57b1c25d364e9c24590222ac73d9deb9)
(k 0x92b7e36b933ce911f77b44b313379a4a77b349f9c224a8d9c53f5c95ed7090a56b9679fa61851d9eb92ccc374863a3ab9345be172c3335af0d))
(k 0x8f9a2759e6c71e67884fce29d1bc756b9dec3105729de33ca77aa4a33dae29d2b394632bde2cd)))
(b 107
(b 177
(k 0x7b2d9ea7990d75b0c4ea8a86a56799eacd3843ce3e6f93a7a9fa26cdd435d6c71ae539e6389866e9be0f363a15ca8ea1ab9)
(k 0x18ea751cef12981b5c929faa3966172cf6bbfc669df0709d6f9725399e172c3345ae83c344e53a7995e6e99a7792e47d0d51cf921b154958ee5))
(k 0x58a7c8566ba4f322ad937c37cd969ae43c4d73f9be79972ac837de2798688fb5cdf779d6c3)))))))⟩⟩⟩,
⟨⟨⟨(b 127
(b 84
(b 111
(b 149
(k 0x4544ae124299e5d374bb2bd21254538d245dc6254858fa3683a065199f1d)
(b 165
(k 0x1d55ee31948526ccd06ec7e8a6794545502f50854095e5996efd)
(b 141
(k 0x1e684c1419475474695394640c7ccf)
(k 0xb3414fd7f9f51b08153a128a9fa129a2bcd5d4751528d36242fd454a79fb8c454f57f9e6194e33fe3e828813fc752bdfadd1c67a8719d4b38f9fe8492a61a3afb))))
(b 118
(k 0x857d95e518fa6e93e4a97661b7c0b67b215ba1e6bb0658f90a7f9e25b7299aa70ff9f9ba7d9ca12ae58f9fa7184fe3b154e4f52045163e96a22a5c35053f50ab3)
(b 115
(k 0xa73dbfd0d3753b3ecf338c7f8f6ae9468d91a4d9b2869e315)
(b 110
(k 0xf12dca72cc7199a599ca888ce3896f1537c6f9073cc516569ca5ee549cf153a827b)
(k 0x434f6e541d2f2dc2eacced3c48a94e145090cf51a2a83974855b9b24a95e10d679cb150cf9fa57093652f3ed07599dacd)))))
(b 108
(b 94
(k 0x19a892145f28c2ed46449fa47c1c23e41688ee6ca6c1fecf669ba4d9a2514fd3349b33d0b15)
(b 74
(b 111
(k 0x10339374ff29c225027fa0e429466ebd4136a9449464284499a4f21502f1)
(k 0x107127ab848a8e0e42bc5254244299a978669555933e0ef53f43459a729fa428e28f9b251a6c2460e7f88fbd4f1334cf429b315))
(k 0x44b95151129706f67af49b1075e90a8693620e78af4cf434cd8a8f32149b1bc8f43417a5d1c4c64acbd224fe47c1dea810d18a9c25e92e3a8be2348926c9707d4baf4c6a7)))
(b 60
(b 99
(b 111
(k 0x4d58aff46ce326ef13447e9e6149e36f4ad071e242a528198a729e683d649387b8a9e6af9293fdeb4520a79936afa2a0c71f729e309044abc7d23c7531cc6778729c663214f141e2b1d)
(k 0x8a9dec32d4af0c349eaeafa0e4d89530c5533cb526caf8a9ea7b18ccd097154ee7a8a28f72b8a8c34d90ac7))
(b 89
(k 0xf52449b07b2a8c333a5e4db151d344cd214af252318ff394d18a879ca4fb7a8e333cff8292918d7d28c5d4fd1d26ce53ee3e11f679bd0b18caf23f1d28de2bd)
(b 74
(b 111
(k 0x2b3294152f3fd4511b629a3091c64294668851bfc5192f2962a0f1f0fa6e9fe6888ab75074a4d14289bcbd2b2bf2949d8afd4742e95e2789bc74c3545070554492e51c7d8a424cf22b1d49d0af1)
(k 0xcf1fc9b0ce7e9367aa0ec539485))
(k 0x972bc47d223e8831f52e6781955f1d1bd12bd))))
(b 48
(b 111
(b 149
(k 0x47d0a952a44f20c4f62e8fb26859dd1d48432a0e0ca8925dc6628c542c9b3b99e33c811be4263)
(k 0x4fce5334d13fc27f11719a27fa54c53743ed366e9a2272e34a90a8398a0c72f139b3d8d4549ceefd111a2a56979069e93d505454ad07068d14ef113188d9ba7720507516c6f5))
(k 0x24261b3cc72149b10a40a2a5489e319110349dd8e1dd86859eccf2a52a90acc13e3fc56be33c3fd296793e8f9ec85474679667e9367998d2a83867a146718c71224911fc8342cc326ceec5))
(b 66
(b 180
(k 0x31c4762a78a3e79af4ed)
(k 0x27a7b51417a77314f73947453888b8d075e96a9599e54987150e32cd76272775157a17a7729d8a618cf2f4c52543f90a67936272855eace7754d8c22ac359877539e24e4633c4a95157b0b))
(b 78
(b 111
(k 0x47c95414456baa8a5ea3a823ba3641bd441d0a215e2828f67a9065392b6322a1031f255e2a2c2c78902718cd289a25990721)
(k 0x394cd48414e638a8aa6f966bb3450b26c8a9524db0c3b88599e631de2a7a936c5))
(k 0xeecd4550737ca733c123155494ec52d4c3067c856661a6c254a2418ee428de548415529c9ea7729c95b183965678841a9d057198d6721642bd)))))))
(b 117
(b 148
(k 0x25e95bd57357d1d41471a2283a868ec5431c77514ea46a12378c33d92e3fd8c2731b7e874af4fd2bdae88a1245d1b445094bd2941dea5b)
(b 99
(b 118
(k 0x162751ec0ac633389e5792e770f50f15e9dd394b8c62a88fabcdd435124f8f325cf14a4691d48918d365b)
(k 0xe35ea0e5b12e3f8f612f31a3447d2e3daf53b444f92db742d8e33cce53c50d162cf15382a2a7aa1a4bc24c6cd078c249a47a22254753e422acf9a8ee973d962c3))
(b 169
(b 115
(k 0x19f15224f907b19c7f21a549b13e4b9ea54b5c23cce3dac43d93d59dab33a160f6554da425b878d756742e2a77)
(k 0xa3cdcef6342d072bc4552e57962dd2764b822a8522612f128c214de339eab16796acd077429364b9062d4f91b4632d8b52243ba5c9f18ccec7))
(b 141
(k 0x18f11414a905eb34af318ce2426763ac42d946749095784bc5ccf15390a5e8ec259af1)
(b 190
(k 0x444454c77491a47de67dac47f3e42f4b68a82d8ee7126d213e586f10e33f91a6e95e31b5c5e858ba4f325cbd6e828cb6772348f0ee5496e8a966889fd86f5)
(k 0x58cdc7f4449508f9fab12551add35cf12123b9624a9ae031c559ef149cd7514953fb342d8ee3d8ce35c9513c7708a9dccf78aa421bd5213fb0cc7))))))
(b 137
(b 111
(b 99
(k 0x3f47e85b889a2dd50cdf4b5093bcf3095319e6849ea92b34424b6788ee7089e408e145b0c11263278f61d4971253e9ba8399a633c4b623f073cd13394f130d16af)
(b 148
(k 0x2231547cdf4141116199d627aa126bd8c4292a6f8c688a0a5b)
(b 141
(k 0x47ccd3c4fb28c9748478a42279169c92d28c8b2063ee145445d124ba2ac7)
(b 183
(k 0x639f6af02eaa4e16ba22c33ccdd2c4cd08163844b5cc73cc953755e8891512b4099f054259a63)
(k 0x9731bc493a0aa9254d70f193a8290a2297b844856378a2a969ba2c6c37a87ab8412adf2da8288a42c33f96333)))))
(b 115
(b 99
(k 0x19cef344212411d4ceb122a8b4949d07733a16929f23f9161b8dd1d5352be2a7b)
(k 0x8a9ed252443882ed44a345423cb63db7cd13fa42d74447a9c248845c247b28c478f64bc54d13fb3cef03fc54f6339de2791a4951523516b3))
(b 118
(k 0xd34bac4b522c11557b951648a66778c6df3f41caf1579fa5a9deb3)
(k 0x10942a4a22290a6c8b86b3cf33641de125792e4091e1c2413647541d253ccce2bcf545a9c8a9a608b58b348d454af6793668ad4223153d59e6994ebb37cb3))))
(b 157
(b 111
(k 0xa0c7cfd445215141aec35153e4847f3d66e1ea7f35cdd8fccd073cc30d3e83a3e7992a66c9447daee5)
(k 0x459beb53d4fd3c4dd2447094663b44d3364d71ca57a06928b1799b2cd0f1518434e31126cfd5b8951ddbe7a89993c4253e8fd04df34d216b966c3))
(b 107
(b 167
(k 0x26d86679e6ff0cf869e67a94e779b2cd1de8694ed107d3867e61b5c2bd9e778a92c4435528b3cc5b6688b08b5893b1f1a58ee5)
(b 177
(k 0x77ba4e50cd74d14fd344c30c73d5d27e8c786cac6ba067294e4e9ea86c7c40d9b0714e86853b34e5589faf3)
(k 0x10b0d364bd3f4f310a79b44a737c6f82d9554e59b744359b070ef669fe6899e86986d7042966c78f99e31ccf8688533daee5)))
(b 167
(b 97
(k 0xcf1d267b34bd3bcdf0c33fb44116cd679e70d01dd7a7f6195e599bef11666395e6796e7897647d7ae5072b3d3b40d9a6f9b27a86fccd86d7)
(k 0x47d4ee53ccef384fd3d4cf3c4d71fe789366c9be67a8e59a2611af13fc5b13e67cfdae79b0c33d3a458ee77a860b779cfdea0e55eb3c9f6b8cf0a5c54636794e59cfc8514b4b65697b95e2cd))
(k 0x59ba4c72ec3cd9ab73bc0b6f18f93e6b8d737cff364ee79b0c30de27792a6f9b2838f1729e6bd))))))),
(b 188
(b 115
(b 179
(b 161
(k 0x14d5ad5d4957b50d4517b634c5695654715956f36b5952bd82f55f6349d0424d7a5086a90ecf4c481479162bb4533d4633d6f4f)
(k 0x246bd3ed134c4dd1266c97ab33441274156589789bb470b3a88f26c9164b8a6da52551c7928c284de4989645d457ae3))
(b 183
(k 0x91b3d9af7354df3ec499124392384a7e5a88492d6d2e4e6d72b295aa64997154d9eff29a999512f5f645a262d94e7f8bd424fb29ecee3)
(b 181
(k 0x1473f493093425ae7897a4a94666d45312e61ae9337c9b2cec6a3947364dfb5cac04ba8af55d84a6262ad25f53552d436fb8c2f5ee4a9fe519664b854612f140dae7e9becf)
(k 0x51d094fcfd3fd3110978b3d350f15b8a3a4cb959854572f128d7a0b6f72e419ec6458e6936b850ea2ae98a53a630971850e0696b5cf738d9f13))))
(b 133
(b 111
(k 0x8191d44fd4dc5cc4ce341c2adfe91a52899f681a0f25514315261581dcaa369ec4b21862ae4775096e459461fed54ecfb41c5452532b8c932d5031f)
(k 0x20f1f5bb54df041e3ea751c2b28a8b10cf6bb35c2cdee5a9b2cd0432be3e919f68983cabcb327d7120ed57b91f7e96ec5))
(b 121
(b 97
(k 0x6bb64bd3553b20e4d9ae0819ba6d7af70bd218565b8e62d9aecf)
(k 0x67aa2f74ec7b85bc949b679425ea8a4252541cd93ec5b94e5a886509162d57a6b966f740dc45e9b22d2cf4c52551e129d853c4d2504da1cb5b897acf1254cd9e4b9ae38d7a817b9f74d))
(b 127
(k 0xcf8faf4b70839ed761417d97268c7c3ac1d375ea0424abd7f98aaeaaaa3a6e78cb47f84db144096e4daf4d92cc7322e3ea3)
(b 109
(b 187
(k 0x1478497ac535d073f52526678a0e6fb3c849fa6f97ad1)
(k 0x284832dc8b09e5e942629e2458e623ec5494cf0a162c8d031cf069317a17b238f95181a76a30fd37d3678916a39ae40a0e68a4a1b3131bc7ba12c53444ae3e89b8c8b2dc6c96e45a8d7b4d))
(k 0x89a8cc53f5072ecd11265a946688932446325a431f68b2845088397d1360cfb40a6e13d26e31c621a266ba0e78a8d7a0f14dc8651dc44f2848fa4650a4cb33ec33de26b9432d62abcb7))))))
(b 200
(b 179
(b 111
(b 133
(k 0x18b631fc33264e115c6f12c3152637b2d9b1ec1b4be3b8811b4de3f871c4c6d3da84195aa5792651a2c3854237851a2c961986aa145526cc51b44da8c4acd2e33d8519dc8b1b45c60ee327cc643)
(k 0x1372e5fa7b947291595ca86b89aa619eee34444ae5ab8acaa68da28d5b9ba86ff40c51a067ba6e5c9fe4ddc688c4c102e328d2d6aa86a6a07071719daa2267555652d535134dd3ba0a06fb))
(b 125
(k 0x37c1ff693cb3d111869b214b31ab0751c51cf66190a4bb14cb)
(b 167
(k 0x61b7cb9434e933c749fea3a1a9bb14316f6a3936e3)
(k 0x33cdd07b6e9aa5f95e83b14cb30c2582597e9b39a8ebd8c66282a0e9a3a0ec52fcb60bf4db3c1aab93d8c65fb1486458854ed631c49765a8c5198a5c9d25f8c52e49b32d9eb1))))
(b 173
(b 111
(b 171
(k 0xb89d251986cd365034b4d13ec5a5d283afedd)
(k 0x5c5eecd4d495b0cdd0e9519866e9f72d29a6e951969a2839f671a6b6140c58ea284a0640cf79497f9aa861d35158e5ab314728dee25b3b51dd27d9c737))
(b 167
(k 0x4aee2a3b350333c30e8e4d94e9da222cd2d4dd8ae90cf66986a3b8c2fe0686903669b2969c24dd594b57240d2b4b586d7)
(k 0x1d2c51112cd5e749760f2e93658a4d97e61972718b8c0c5c986f74d5ae445434dd2d4ed9ea314e95853946cd315b2678b4a6ec52cdd25c9f671ac44c60671a227d851b3cb3315d2d1)))
(b 176
(k 0x5cca468a52a6aaafd4fccd4d53735c3765aa894668a869fa52989714b53737cc337676ff0bfcd52da3a62fb1729698a9d9ae17ed72f4c59ba7e66a6b09)
(b 171
(k 0x518da9ac1d0d0bd68a0e6ecb5334243a52d41d835349724d8a65a1a5f9565541bd8a98a0e5edc50d66824ed2bd41dba1ba57af4bf32da329)
(k 0x277534d4df19eb1ba57b172b8aa2314cf38cdfae851ef797a9997090fd5ed8a212c5345be669d217f5d345ae5991665a0f29)))))
(b 176
(b 194
(b 97
(k 0x9ba3edf364cf48d17113a899e98bdc3de6ea8a3efb)
(k 0xc547ccf036accc51edee2e5fa2c6bf6f8334daf767c8c4ddd24ddee1d337898b944d3747df62bf3547d3b33d2378af42e5f6af9866a84dd7af18f99e25b7b27c5ed0b1f5c55333dfad1))
(b 206
(b 193
(k 0x1eecd1ece93c4c51fe6789da6deea33ec4959e7d9ae789bb2325a8f99e74b44429aa6fa368f9366698a6b9a247df667a2e1f75f26d237b87ba777147d4d375e2bd)
(k 0x3dd3f233c51b2153128d3f58cd14ec1fa789d32da38fb989369f86f90d519dae4173253c6761be7bc9646cf0d1a58f19da7e91a624b5314ed634feba4ee4b1f))
(k 0x10919e7b8cf354b933613313ed1b1ae51aa266a7668cd43767668a121bebdd343de76dd2dcfbb7833cdb953ecdf1d2929eeddbf87bd8d55344546f6b1a8f09376bf37)))
(b 208
(b 186
(b 167
(k 0x434bf7b64cb730da318f2858628f17af9474d58f6ce1b732aa66902a19726a82fa4c77296a3a8698ae64b6182d9165f1ecb158d550becb2de1b97)
(b 194
(k 0xbd319fc8b21c4f15cd10bb458b6689ec1eecd3fac445d5189a1a13b51c4d0745d0dcba3763)
(b 191
(k 0x8b3de7c2fc5faa8f62fcb74c6e38b0a3659a373)
(k 0x10d374d557d9367eaad19174ed9fada4aff445733c4a5aaaa099fadb6a6894728cd1b9a760ddaa986b897eb9af488b44e3147aa9559dac6a34372f13))))
(b 190
(b 173
(k 0x1165bdbd9f17b2fdcd3958db362c1425f56e12e30a12dcde25996319264582e4b650997090dd9b9c6bd344be1737b22cf797)
(k 0xb8aaaff4fcd74dc19eff6f9ae71c35311d29a9c62d35b38da35cca12dccb24d5584c6c21aa6987095c72ed1b169aa9e9ca7725))
(k 0xcd71a36619a29da1288cd5134dc3dee21c67ddc66a8995184c94146b8c4e6288a6e8683ed26bd28d31344b914671972ab2a249a0ebf8d883ceccf5547b20e499ba8d986b887bdfce37daf64b39)))
(b 186
(k 0x2e5933157b16cbd0a8ce53f4ed4b3f517435d217ae94ed1750cd74fccb7fa2283861a9ccb1523d92651af47eafe3f63)
(k 0x30d7b2f45b286a8a769ba7e74861b8e266ea5a91a06888b338cdd344e937cb92fe3f635ac9db56bd82f66ee945cb93f4e341d230bd749ba839967e9b271c7ec739))))))⟩,
⟨(b 111
(b 149
(b 176
(k 0xe928e9ac1d3f17e6ac6c9ba46f7083aa26da0c5cfb2caa8b26a3a362cb3b4554723751bd845e2d516ad4f2beacaa38346c51aa28ddee831f)
(b 155
(k 0x71c453b3ee47534dd154d53d2831d47c19f159fa3e8e8ac9f691b8ccf88cbc48d115475647d71595476acfb546821294a9465bc8ec727)
(b 127
(k 0x5ba5d9f232b54756d514750720e56c5ca392e56c6cbab5697a7a0c79322eb65084098c571bd6f1f)
(k 0xa0ac7795451f56c54e3681a2283a6a23f154ecfd44517aca9c88a2e8192e8f85492e9f47c56e227da3f59058e5f1171a3e812b425e468f99acf16388a2e93a2a8fafcfe58d333f))))
(b 171
(b 99
(k 0x11b3355b25cd147c4997e318b6acaee49dc2102772b5aa4bd1d46d2ee3)
(b 104
(k 0x812fcd1374cd0d1799ba9192771a3e7dc947d9174dd23335513edc68fa0ef7)
(k 0x1aae34f47b9a294a36629aa6e891d641464bcfcfe2b5aa950de0fea1ae90a1b6468171c15073ec9947c4fcc59b84b9fc2ea812e956205bad5719f6fd)))
(b 159
(b 108
(k 0xc6f72660eb912e5c932dd31420e854084d9bc8522cdd46d723f98ad5)
(b 117
(k 0xe346d1748c9ba2a83a2eef47d2925a9fa0ef70b994aaa9f95642a36d5)
(b 99
(k 0x3551b26e8f88fafe3655b749523e8d91217325454af47e6e838791950718daae3)
(k 0x599727dc9441e4a91b543ee5e8fa4e8da461f6a93743ddc69705b8aa52b9096c551f71a468db56ea1076aca4dd48c992e4f7b1a1408192cdd4541dae5c89925c7f2e5c6d3))))
(b 165
(b 109
(b 64
(k 0x3e9125b1a66290cd1354a726434eba4ca2c928de6a932b7)
(k 0x86852b85e9914209d6e6290a6f2c4a90dc3b24cef11c3bc764c8ae508664999c7b88ebda7ead87b9e4938c945779274c96c15d269393221ad63b8cead826139528b))
(k 0x3343de4e66aa649cc6b140cd508fd94eaa18c68181ee3f5b6a99aa728ca907fa9a8657a5a8baeaac95292a468183dabcbf5395b47d8b22d3f55dded7))
(b 157
(k 0x1c7ab92c9d3f11f8d8c555d517ba7ea391d154bf92ae45063e9f8e347e4a62a5a9da06d7)
(b 155
(k 0x22676b951c5162a92a8e28ecf51515276b991b34a723e91a8e247052e64ab1977354b948e2ae3)
(k 0x55a8f372b4970dd9bc7c1aa42ae5ba6994e0b6d329daf0338c335aa4ca6e1132547dc66294e1aa8fae636f3)))))))
(b 125
(b 151
(k 0x1cc852fcb1444445865ca1ad3125a096a86898c349949449532a3a1a735ca2261b3c2c66293a3e8c9aac5)
(b 143
(k 0x51c9b46c25e36a7455253351135cab2bcb12b4444ad35d414bafd0721420eab5694259a82276ef494cf4288f96c97494ab11f19a846353ae4255aa6b9de468c65894ec5)
(b 163
(k 0x6b9a659ae4cf085495728da626796aa7444bf)
(k 0x2327da3698a4b1f2e4e30c530d2d4ba46579c65397289a4acf286928c64c86795f5386821d863d8b633d2e498c6e32bd4f1112e142a71e5255c95e4893615aa16296a66966d5))))
(b 174
(b 117
(b 127
(k 0x96732a425d1250886549dc41db25592e6329c19e8f90d2a166433b93e7b)
(b 155
(k 0x17e8cded833bd5933d1f4c51d5cc25ea2b2af6a1cbcc4b36b2b16aeb06ab8bf4b6f73d056cb5592a839bbd7e97951988b967d8c3f543c69d259825d9a7324c24d0ab31eecb45)
(k 0x20f3f1198fa228bbc50d3bcac93d1bd732167ea289786825ea2d72e5defd1528294e2e36356cb9475dea28b2cdd0747d1b0cf2318e32e9)))
(b 121
(k 0x97a0ea735cdd3550d0cf9fa1a8cbc4969665ba4a16f1367a2e8da22e91512e5668882892f515150753936082510b9319266d51d9ef7)
(b 123
(k 0x27ed73c50d1ece32ccd91e33112e869671110d4b916a715238d235f9462195e819165984c90c8b226789fa5b5ca1492a0e7b88586851214430cc5b15de2b7)
(k 0x5b819c6a725cab2d42d50a3982da9d6381a2e719e28cb5c74a3625c7f2cca76e93d25de2558a147cf129dae4bcf13dd2522c9135dc6c3))))
(b 104
(b 121
(k 0x53b8cd914777a22e930d1713653916f33ec29de674a8e31a0e5b92e7dc944d8aba062262945a38a9c15515ad2f51cfb9282de4e812fd631f7454760ef7)
(b 117
(k 0x435ae56a3efd444fb252aa95a7d966f70af69a0e3dd234297256a3ee90ef51c9a86aaa7d8a75693783bcc3cc431bd079f856cc52744507475ee1cdded9)
(k 0x539fa71a14e92b42d8c65f936799d23995ab9284b72ccdd088a9dc68fa36a389f6b96e5c9f6c3)))
(b 97
(b 129
(k 0x12347d1711f7d88bced0746d1f74c650311b41d03749868b9b28fbbc51dd30d)
(b 109
(k 0xe6ad2dcd31596a93e61a3e4ba862367341d1379b148b094c35e66a91341c5d7ba06cf)
(k 0xf767a22cd38cf347cfb2b5073143cd8a839165a9c62235d4ec41d3a7b9c76367c3441d22698f24d95a5984bbdcaf3a415a853bb558af1)))
(b 181
(b 69
(k 0x8196ad738cdd3642ddb25aa2e88b3435e7e7ea4a8d9c688b0c4353f7e856bf5ee8c9f6c5092b34e37b9e258d714d4fd3a525869ae8193b494fd4356341d1740eca1d34750cd75a53b45d2555e7ecf)
(b 76
(k 0x27cd347cb32ece32acb541cbf2142ac972fde286a4a8393615d6612ebf2d5aecf0b8d5d474352a83874d9c976b9f6c5)
(k 0x1f69b2d4ad28430e5ab32fc17533b55e27191158d31869eecf0ce829ee86a0e1faf73a5727db142e5b27490d67a366291b3349b41cc56aadc26afb6c99e469de868ef64d297ea06d7)))
(b 188
(b 83
(k 0x1293f51740d1147c315fa92a62e318afb11967833517517b867a2cad6abc47d9fad7)
(b 76
(k 0x1c6a723e718f16b9bac311f494f77195d78b3cf33ec286c345caf7889735dfa7d9e6c5)
(k 0x62bc4cf364f335c7d9e3191035cbbc18b474ec81cda228e8c52e66238cf12e488b359ef707bae59e7ea06889f725)))
(b 76
(k 0x2aca73749f2fc78b0cd92bcb50c37899e819de86b5cd33ec9488ca5cd530de241d0d26c7925d4e10aaf25cd93ecf130daec5)
(b 129
(k 0x4651b40d253c4c33f462c34fb)
(k 0x18af1354d956c085cdac6b9839e26eca4fb0f1314b96a986819f679c6c33e0e5f96a4d9ba25cb962a4b0d086b3d72459d25388b788789726d10db1af6831e35b3ee0ecd)))))))))),
(b 120
(b 222
(b 144
(k 0x25c47de686a3683a8cfb13d5aa8a93b1c218b6418c64bb442d4e6a9a8aed)
(k 0x4b31d0a76a2c4f067a54e67894245b0c72a0e789ea7e99eaf3447ab14869fe838cd578c662986a71ea459ca829e204b4ea15a22d91267a5eb7))
(b 232
(b 125
(k 0x38ceb205310592050a4794e97a8a66adcaf)
(b 146
(k 0x10d3c4fd314eb)
(b 118
(k 0x1b259394cd05b4bc34af05ac35164a94e4e9e285)
(k 0x38ca2c34fd3c4eb43c4f99e75897b94cd3ccdd3fcfda88f18d94e71a248fa1a2c9ea444e54099e0b72cbcc23e337f9ee853c4e34e842c34f147cd91751638ce53c53958dd6a3))))
(b 242
(b 125
(k 0xa7214eb16caf2549d18cc510275a3e0b27a92c5b10d0a7d8c6b7)
(b 146
(k 0x14545c34fd3c46698a78c9c515f6eb)
(b 118
(k 0xcd539245d1c4f1414eb0eb398b69712717c4f4591f13c9d4e505259d61988685)
(k 0x1e296b34dd3951f21b1b3fce30c69ca4e829114350747cf140a3605f429764b18cc32bd3a2155547ce5174d94586349d5375a8cfb))))
(b 146
(k 0xc70d3c54f54ceb14e618c6258cd459e327)
(b 125
(k 0x53a14af2846314e66854c669d3ac5b3ed0ab7)
(b 118
(k 0x8545c9c28a9d8f9fa78d5d0f18d2f0e242a1a8592e75ce4458e6258c71d)
(k 0x42c9d2f55d453ac4f98a759ca678c53c4ff434951e253b36a23c5238d9c6891764aa0a93873145798e61999eb74bcc32bd3a16f27515232bd2f3182d676854588fc9d195156375a8cfb)))))))
(b 84
(b 118
(k 0x3291ab52bca326c869e25196a4da14d9174cd05d729fe4a9b266856e3a5b0bc7b1cc0f2044b42986a7)
(b 146
(k 0x2141e68d67a367ea764d9be3290ab9434eb)
(b 97
(k 0x38cb72151b2bd073acb5394b926c2161a75886934eb5b874b94ab5c986cf)
(k 0x66b3cb526c5b8815c95e4d9ba25a145d30ca121a21af3215235c9d6789c64c55124a86a155b44492a768f9e685a1aa755455a3293b7cfb5d8b948d032847926ccf4bd867b))))
(b 93
(b 108
(b 125
(k 0x3ac82f34448551c102852095641bf4f11023b91e50c7ca39fa4194e78a660ee858fc6c799ea27a3e789d610d34a3ef341ceb4084b284134cccd3b89c9e6ab5151d47cc75b)
(k 0x1e277274eb2043360e78907869ca7e8262b994b34f13f49d7d8b948cf147cf38d9d6890f36690a83a3e78972a3))
(b 109
(b 146
(k 0x759424f0ec3715b0ed1f6289e3b89fab6c5939297590c988f69f9213ed3131a36ada669d931174a357cf34764e5b)
(k 0x16c05d41ca59a1cc5b10d1e89214a10cf399be98aaa85a467590a1b82ab1486509ec7291e6c90aa3))
(b 115
(k 0x1558bbc41db3d398b647a3e51c34a11377e84ab3d3728de2539e6508ab1e255a9ca10ed55942eb33ca386cfc3c4f29591e4fa3e799471b26e8f9be28b0d4f5d6fb)
(b 96
k0
(b 117
(k 0x449faac9b24bbaccf3cc1f669444f33a4d933d566691e9510d2d9e6419da68a9c77)
(k 0x16de678a0ea703489e51318e64b94e3293f5153541ce52dbac1ecca1d6e5374cf41d1b38d4e829ea3f906b52a4cd))))))
(b 165
(b 108
(b 125
(k 0xab25e8c95d390859fc7ca9a8a9ca3242bec51e5e7fa320a796a151918e3e214b5334ab7de5c4acfea28214667f93a5e097e7c667f9c8811259ca4eab4bd1f31a3b5b)
(k 0xfab910d9cae221acd7da3e43523464a3cbcff5551fcb866ca53919a9ac351f11d334c67acbcebada24135e24090a8f84d2153a2add65c99ea3))
(b 117
(b 144
(k 0x2768522523284d136428d0d449b22c90d53aac21a899d98e68a3f1d)
(k 0x2d946ab1ed0b31cd10a17e8b63d90a858867711f20d1223da263886aae16a710d10c5933cf6334d910c831c45d1ed120e2429cd46b9))
(k 0x515194f4cd17207b9dae4e691a223fb3cc72445585b2569da163f8414bcb69eaaa7b0dd764194266810b59ad9fe66ae5a242c86a3e7312ccd11d8596d8ea7)))
(b 75
(b 117
(k 0x16e39a8c1ccee958fe2d99e2790a5bbc43b9e6a72329488eba4f18d8c68b94e28aed4c51d4852b43d3f4a61aeb0899d9ee7f8591c49f3dd292628db654610c630eca91ec4b5e26c9fe7b96ddab9)
(b 108
(k 0x33c1f4b97f9ba78a8cfb0f51cc5b10d7270846cb253bac4368e799feb9508592760ed033ee4ab9444b5266a7428c6d1)
(k 0x16421a7ea328e91992bad391dda2b9394f5244c705b4b8f6429127695e5a8f1085789a27296cf313c636386f942d1224ed17572a71461e30d28c21546ff3dc7f8c63d9d6ed5c9c6cf)))
(b 183
(b 108
(k 0x5cba4d92d455972979fe53a241857266842a5675a9cc30fb42ae4aad1)
(k 0x40ae49103da54cd3992242887c34eb919dacf31c21aab2158e9fa628d91a76a5e679c6669720e675b1ced082aad8e8f9dadd284e30869cc7b16d86d109cd6d1b68a5eb9334aaa7))
(b 57
(b 210
(b 108
(k 0x334c50cf789727da3628a0b2310a21572395d68d83ba14b93ade2a329c142a72163e828855c94756d113edd6d1)
(k 0x4e986cf3443dae4cd28cc70f116d76559d6279427197247c42a36b9445a266912a7123828ee639a29389e0854acede2508fd3fd4e4a5233ed723cd1f48dd6c5))
(b 108
(k 0xf162a2491214ab2e41650a759565ca8c429e20b2c52add647d72d1)
(k 0xe65c8f65dbc4e3394a3284d13349131c1ed0d1c48f2ac852a52a2a28fa5a951dde250876c7ce928d721bf0d276fb3a4f3252639a276d6dd6c5)))
(b 109
(k 0x184850f623a7321546475da33512c52ac918e651923429dacf)
(k 0xab5bb3c9119e0e2a32158a6898ead9767e9dc0f12e8fec3244856798e0b25d8d2679cc911845b2a4852ad8a950b728d9e42831a8c451fc950a92ca158aeb)))))))))⟩⟩,
⟨⟨(b 174
(b 127
(b 109
(b 70
(k 0x18358d5b0fd429ee389e25599b394355f15ba2c744f0bd318664490a1ef454b48767)
(k 0x86513450d09b1e51e051478cd0a732249916c3349e474895e9ba8698c3299a1644347a1a23a6e904790ca5d4350a5f))
(k 0x345072b4256fd68a149727ccf33442a0e479ba4f92e9d03fc1d5666a9cc517a8f84492ecd679564785d5693e17c732745b1bd0af1))
(b 133
(k 0xdf38ae4c340c9997281a9c2753e7890a156429445f3354e5e87ba3ca721441af50d5ccb4255865e95a4e96a05f3aa14ad2f46327d4e06341af48f3dd733f)
(b 149
(k 0x59d9e9bc25513d50314e0852e9fc8f17c6f679fa819bf2d03dd72bd6688f6195a1868f2141b51a3e90a4a9dacd0c62f90a3f8da9704f668be4291e37a059f3f)
(k 0x1fc7518cb93d50d17217ab913c953145162686c248390a5e98a27481234a76784bc94cf2f5733f66bdc4b5a27f93a53a1adf))))
(b 94
(b 125
(k 0xdf0df869aa84a367d9e49124a7091a3ccaa4c8f3728fe5d26c3949b79b342e49e4d85cb54e68389b2593e8f06f1fde62f857c33399e40b98ed1d1f1d8665f244371fc4b27daa85)
(b 146
(k 0x3ed330dd7b99e799fa61c655b072d5e3e6699e78a0e19b3141cfb33ce5496be7ecf46f821d6b1f6e86366986679fb45)
(b 167
(k 0x66ba4e519aab9caf951443cbe6f92e278c62e946793c46aa1a6194ea2a3e749e27296a6f837a144f37ce9334a725c4498c5d395729b)
(b 97
(k 0x1cce533c79374df30c990663c8966f19e839363c90a5f123679be63)
(k 0x42972fb2f8c62a9e2d530c950be318decd0cf4a9365c81bde2cf46d072e4fb3680cd0a9b30c155e2cf07d214896a9be4bae4bf23)))))
(b 154
(b 125
(k 0x3a44b16c8323cf309e4191e8d15b43a640f319278e61cc792f50740b546790a838f25e849e0e4b1cd027f1277999e838813cd2d4cd7a63)
(b 111
(k 0x8112c5b0812e49e83464279e69394696879c6cd541cc53c44e7d98c3c54e7d8da0d26316c9533c4e3145b3c6c67f)
(k 0x2acc533479a1cb92148f18a669fc4359a61a369698a7b9f66fc8c31a82c19f243533314d5505473c6b68c866a0c7f12c8f19e63a9c248c833c4ecd37cc63c8e242932418255f2cd3147916cfea3)))
(b 164
(b 167
(b 186
(k 0x59c21aab98c7fd1827b6243b3cf4102cd434f328cc6418ff7b0e59984e2791e4184dae4bd33cdf29cfd318ff5b)
(k 0x1be8227e6c57c4f1cc4f214653d2b44091e4953350521378f3484f14ccc643125bda7a3c63256a664648708599a7a6897d7357))
(b 125
(k 0xbd4648d46d0d394254fe10a7f395025ccfc043afd6de68f88f9bc7f4293e12537a151b37c835cb5424b5f7997217a6927e7e67892bcccd96a3663)
(b 111
(k 0x1e68f4093c12b40a3c951997ca720c3b1aa0ab233dd722c9ca279e236a366f0ff6a99e539e24a93e8d83cb74d54ed2322690a472d46d7263)
(k 0x1e6ab2142b5e23350d3c65a3c63617296bcccd3c5473b1723992a3f8cd3189e27ecd3692159d4f2b5334e496ded572189fa1f5f4cd4f10a5cd5cbf23))))
(b 184
(b 111
(b 149
(k 0x4dd1f46cad29d590c38f99e838409bc7f2148317ebe25c5d1bc254fe3e98cb656cfc5c8fa4091e3f99e5690ad5)
(b 109
(k 0x1d45d27a0c449024797c3b0897b8aa278278ad326f0891b9ee20489174951e4d5218899fe8d93cfb354f7bf87f9e49926c97254be63)
(k 0x42ca4ff063495a2953151b1fe6692a4da268d818d324f17c7f6ea9c6f)))
(b 125
(k 0x9b41c753fc4da4a8508f264637ea22819d2951074790a56bc43c956819d2679e6838ba1072fb550a6691eb9)
(k 0x86a9cfb37ccf3143560e4f90a4d95af10f366831b14876a9d2b91e26f9866798a669ba868102856a97d0d1bd1b5cc8c315e6669ba6f831b15e2a3)))
(b 194
(b 109
(b 111
(k 0x9916c3ed12408f217483204d546c5e25a99254fb3549e6315b46f364489b20ce546c5513826dab4556c86056993dc1ef3f46c76d5396c66f)
(k 0x3a41cc6310daa679d2890f76fa06679d2a31196f881aac7902b67e6f7ea4a8520c4f6a93e669d2d1))
(k 0xcf3a417b295592a1ab290de8518c2ea325590a956898afd0836e8fe44a9c56a3e4fab68388615a9551a7a1aae5215a215a278b68d9fc8c9026f09f33e7e8d8b67d98d7af1))
(b 149
(k 0xbd51ccf4c53d47cad41d6355d4f56d410b1af4de399da2e45523e4f92abd4b53133c9fc1cc62af1f29d2d41c9f1907bbed362799e09eb94257a4295b21)
(b 159
(k 0x4a4d12352b12967d676acf4953dc47d676a94f450732e547435aa768da5392b1905eca495b39da8393c6a93655a0e799d26798a6e92a769213b4f320eab26da22e4d526ccf3a4c53757a63)
(b 169
(k 0x1e6c5374d13a4cf1128c8be76a3a0de4317ceda2a56419233447926c25d3692c2441de6ed3181e65309344ed27ae41caf337cad848f2838f341cdd394df76a4aa7)
(k 0x3b4e51e69f9a253a4a8b9ca6f842bb4a37b8ab334e52322fa145d848278de2fe0c214bd21c7639c655b4845192e768ba688a31d4811e4955e98e3eb9)))))))))),
(b 104
(b 180
(b 218
(k 0x38b5cc518a4b8660496c4f92e6794e731a2789ba7498a539fc7090a1aefb3c4dd5e9bc0f32ea9dba5ca1a7485e9fda23dc9740dae0f742af49f2258a67)
(b 226
(k 0x3fe0684cccfd3ccfb0dd3f92e679d21fadd3ccd753cfc8f98a749aeef18baea6e9fa6617ae34fcd7b983ee06d7374c5a299ef7)
(k 0x9fbcc7497a81d3ccf49d7312d79d7d9f2663bd7369daf49c7f4cec6cf8999fd9fad896bdd373bebe1c6ef43486c26a72b)))
(b 216
(b 117
(k 0x21cbd29ce51c5091bae933c29e4e8690e72a3ef3)
(b 111
(k 0x3ac7cd740cf32e4d114edd3c4e51de6b9a26e94e789ca5d)
(k 0x799a288a5c6127c852443a52ed7374174856ea06849e6749c643a9c1c66f23d02349727989b29cce3950d29d2e1c7313cc7f4b4e529cbacf)))
(b 72
(k 0x10d7989c79ae7395bd153bd5f55d3318e5c92e678e5344e331672a7a2a6b86ea9ccf99d6c7b92e6b82eb754e3959f45)
(b 156
(k 0xba670f7378573953d8321a2390a8898a8aa675b)
(k 0x96ce48115a566717c8f21e0a11b53a5667a98de19f31394850bd3f98a5385ca14a7314ce2ba2e4c1e65eeac9746e7214ef39584bb3cc53747b94ebda286294ebd3b42b25e4e5b)))))
(b 174
(b 127
(b 89
(b 70
(k 0x13d21a143dcbd3fc71258b65594459e7e82aa255a66779399e8ec82956889ca7697a9ecb4b1a42a89ef19)
(k 0x5f05f144569085da5cd1144853fa325392c09d2d064ba6e96c3b04b10f62349023f8be0d28f12d2fa5cabb2888b94a717cba73))
(b 79
(k 0x850ac6f08578853a14bd719ca3792c1be5a478be8383293e5d2acce430b9338be7293e7686f5592e73)
(k 0x730a22e8868f0560acde868461b8be8523421467224bd394961ba55aa27f1e4752d8174ce85224e6a7)))
(b 99
(b 72
(k 0x17ce509c5d2acc512e57b8cf10c75582899d0a719dadd)
(k 0x8185125c5d394712f4fe4b24c112dd314e3259068696331c5d1d866670e549896468ba57a1a2bd0d7199e7889c824691b47d0648309c5f1fdba5b))
(b 109
(k 0x2ae5f41c5d23c330df0e926118666715e3391a2f91e430b39eebd9099e98809ce255a4c8d25dbe5b0866b9fa0ba5f1c4851bd5e1c443612ef394b392e436f91273)
(k 0x779564bb8c6d33cc516419ee5819ee5e98a0fe37a42bd31cdd3f4cf71a541fb2d5e8ef6f8bd7b84fca2fd13f62bdd2e8499e3bd3d5152746e06d7))))
(b 164
(b 48
(b 180
(k 0x86a66d3b3f5b43d9363d7b0e3254d12e5ab5f3c56f086a55aa6f99e519a23698a78879944472046a9bc8d5cd9cd7)
(b 184
k0
(b 129
k0
(b 228
(k 0x1bc7b85c9a26f205aa72ce54f048daae38886aa05be519a32b)
(k 0x236abce46a9726892b2b0ab254f32e4a325d3395dcc959a2b998b3d24aa89be1c685394df95a6262a1ea78d154531394df125abae4c59ea4793)))))
(b 72
(k 0x2e76584cf5233440a76aa255672896cecd14b91e3552342476314d1258ce0ee6c5d0d181a32a79aa91855b45239ca4217309344e528e56270e334533466ae2135b55c2e43b73346565f)
(b 52
(k 0x31cd1314a71116898af93c4d70953ce5663946689e2314e3344c7b39af21)
(k 0x4ceae0e8ba7c97c6702b2e8ab37cbd2bce528c6d07995b3663879a1ec790ae4d135ca72386e830de1e65f4ac830ac5d1bef64b90e2a73919d4f4cd2b17df23b))))
(b 184
(b 180
(k 0x246f71fd0d17acfade6bc3da717a7b9726ba062f4f12e5ab7731c3dd0d4a86eaf54e6b84b5e27fb54dd344e31b47bb5c0b67f5ea9eee27)
(b 216
(b 99
(k 0x5ed946720c2b0bd0a9e68192ced17a0acbd224e333896438ec31d2e2e9e602749b75031757a5b)
(k 0xf711f5e99e255aa62bc4f337c435e67197a678a5cc5ee83a0605d158f24699c4496c876aae46f9ee6ea06d7))
(k 0x6285d25d512f43561ac54a9be1aaed2f47118421d2e76886df5c8df375036b8ab1726aa063a95ebd1b43550e6eb1cd5bb54e5b)))
(b 180
k0
(b 194
(b 34
(b 72
(k 0x1f323072bcd726ba8ca735421ac5538f737ce94657278b1cada8a9ea32789aed1)
(b 60
(k 0x17a953444ba32b1b5ce531c2ac972f6a6a29ee66e320e2e525cbd466c6b905ca4c975e98ea7)
(k 0xd73e56329d830a7159ae0bd9eae4d7b1874ae4a77ca0d19041af4d12586bd14867f0e2709ae1aaa290d5637cc5465111fd7a6f)))
(b 44
(b 216
(k 0x1cc370e53758e5e9c6a71bc2057a369a263bc425ce60ab0cb1c891750e4297a10a55b54f7394de17ad53dce325ca7234ceb90bd33a06d7)
(k 0xcdaf70d4643edfab9aa6369ca8cc8d3d0b95592e428da469e2729ae21c7319cd79ea32d10c9bf4676a9f28c9264194ebd0c54653d398ba17b2396d3d4397a2e553464cec7))
(k 0xab31ca32f46d314430bd258f15947310cde4986e9504b90e7a2d92db18e6d72c60b64b24d7a3983392d8ea7)))
(k 0x21c4c6c6bd8b19ceaf193bd4f12347d2951d1341d720e7674ed6329e1a6ac7364c5f21d577ed149f8399beab374c51b4d17e97a212ab17c852f54e15683125b3ac66f02ec3d2b849cd733d)))))))⟩,
⟨(b 112
(b 108
(k 0xc9514254a726dbb1f1e2cf0f73c8868f9064dae41cd2a418ab37cb9304cf1d93aad0c62790a4e86a8687e558ba27e5abdd0333d9a222b52bcb9019318d64199a42b25bb07)
(b 72
(k 0x9eab61a95334e537ccf09fc355a67a7447e8e8395a8cbc49fa8aa5a3a9ea0689ab627ecd83a4aa7)
(b 60
(b 99
(k 0x13f56d2d24e56a0e8ca4a4fd25a9eac3750d56a36669ca278dd54e0f6306ec7e8a8c9fa799cb7b)
(k 0x9537c17b11c64998f9069fb14b507998cdf4f99e5a9ca18d0146d19495929b0cf408cf37d726e88325592ad))
(b 48
(k 0x4b52af137cc52b44963f3d4fc23f3d6291f2553623f3d56a0f6318a9e9aa678c54a9cb7b)
(k 0x4f992c527483a7e389066a93272a9c10d4ecf7068c932670dd539826283067e3b47c1c48e835c82384e33a0ca91ad92ad)))))
(b 127
(b 102
(b 113
(b 176
(k 0x4ddee6c88db24e36115198a4a8bcbc458e625ad4545fa679e662ac73f)
(k 0x46d0d2468ddac3b8524588b4a9b20a70d5aa2235d54c199c8d897c8d3d494f354d277e898c8d1b789ba0f31b0799d9ee852a6df314556a3114961a3b))
(b 117
(k 0x1c4a127c7329cab04fb2ca98f956eb0a6398969f9dc29d563b04b65821cc4a693aa654a161a47119c7323451194763ba545ce4ea7864c465e75a3e53894a86a626c792349525a88a04a72ae7e83)
(b 119
(b 141
(k 0x22f0d111978969de16a9c0445a1435916a710b88a4a26f3d60d735ad8554e2eeb)
(k 0x23698a3e8bae5254a5033dd110a3986323ae365ae2292beca728c4de3286a8e4294b8dbc420d369288ba373147d257586b428678889f9ad4edd))
(k 0x262eb729fa53883788d6cb))))
(b 120
(k 0x23e50b94f130cbd8e28ca8a2170d5aaa64183f61a72af64f3ad1b4cae4cd)
(b 96
(k 0x889d6c92d51b434f128ca70774f9fa79a7e8f93f47dd653b1428b0d6f8eec1094a36c92a8ea5190aa9a1a6083dc9b314ece50ec8346d3611f729e67ea07832a56b56d2f20e8eb9)
(k 0x2e42e54e7299a3fc2cc119e609cc236a75ca1a579ca8f9928b09b21857e02435c93a539e6064a547f4db0ccd0958d894bf67e27a678fb14b5758ee1730b26ceb29d16a9))))
(b 157
(b 108
(k 0xcd20e72841d83512bdb248ae4f1172fd3ad1f4452523e1fb1f4d53b4d919a399a92b0c96a228ea5e46e3e0ad6ecc5478c99a1538ca5add9290d088d4e1a489b257b7486a4acd2ae0ec9)
(b 102
(k 0x24e8b2856323331494734051108cae5b2889ee6e95e78b14eb2228c95ea9898cbd1f5a547314eb46d251d73d0eb92a33536e9012851b10c8b3ad72c9)
(k 0x193113941cd6a5c82d4feeb3044354b5c232f3758fe7899288b142d5e616ad7609e25589298288a3e75956195070bc5311d6add2a44b5cab920ce164911315474941364a6492f98b5d86a1)))
(b 162
(b 115
(k 0x4dcdd92dd44ca737cfd24b0d21649b5c285d6539235b99e1272f254eb659ae19cb7142cb1425b9334735e3ef1)
(b 121
(k 0x7bcbd032d54514e7baa445d4e26ec97282ac9583d84892e5b241cb97b99e20ef733de2b7)
(b 120
k0
(b 123
k0
(b 133
(b 119
(k 0x1d6408bcb54c49120f53514e10eb8ba2292aac830a9c5dca8191b7888dbad374b62228aa72841fd4e0eb70f185b06ada8a0e92f56d6366d652074545d192588dc0d1945ed624ab73ad2f466a6ad)
(k 0x6fae47b96e86a0e6ba2e92888bc5424cb04eb))
(k 0x15264b7cd9))))))
(b 177
(k 0x15af1324d7364fd09b8fd8a4593a55bcd033942b5825b883942b52ac55b36a2906ad6493278b743962e6fa3e2d6064c850ad4c946499224c5799e2b932c5b883c75453750d0bda754ef35a98acd)
(b 117
(k 0x11f3c4f732d230a2bdce544d422d9d64c96edd3f48fbcce1334172f750952799fa78a2219ab76583dd72b4a22dd32ce156cb428e4a9af1f444d961888b25ba67a0e668445baad264898ba88aa5e73f)
(k 0xe564b74cf32d234343dd9a799727299667c1c3ad925490d41ce54e996d708fcc53b10b86c1c85a1b11306c9c94f32a592ad))))))),
(b 174
(b 200
(b 127
(b 99
(k 0x23f1b0e34de6b0749d034c4cd11f9b81ee0ec516cc39aa62ff)
(k 0x1fe7eaf4c518ccd2dc3356e428e6688f69d0c5c193a042a84c519e0c992b95a1b886238ce07bc9d0a8faf49b2b4cf09cb60aec509c9d3987faf4fd3dce9344cf4c4c6b9))
(b 155
(k 0x9aa524b95e5e99f6547cc35644d529669464b99e61d0d3126a98c0c2557a67966399867e91f3f4955c5434d58a98c8c94a4648d3b4ba6217a5b15d5a314cf2f63eb9)
(k 0x44d9e68ae446e6e0eaaf334dd25e6a4d4ff3f50342440daf1b23737aca9c099a1b65fe23f3748dfa30ccd4dc3196e4c9272326e94a46b974853ae4d93f4bf33e073f)))
(b 196
(b 212
(k 0x3159347ca70dd8f9e26795a2073f83add63)
(k 0xb74943c56f354740aebd5bb26628e71f46c7bac22642e64a81a14d120c979faf60f19ba0eb725ce326e71a0e78dee6b7f092add373f4c54274611f62e4d5ac1ac705))
(b 164
k0
(b 184
(k 0x44c991135c94ee93f4ff2a29a85cb0d377fa23250fd94aaaad9e210b4de0ea73fc9d3166ad524a89a96aa94355458d8a5e9725b99b4bcb93552ee6f7)
(k 0x9fbc423e4b41d4f8b092bfcef445072dd6d9324d73)))))
(b 184
(b 127
(b 108
(k 0x1072e48fbc4f713a41cf75c88578c8c10ac55ca2240a0e277972b51f16de2a3031bfd4e132570f28f9ee635c8fe20f3518b1f33de2bd)
(b 84
(k 0x5dbc459973235fcc3554ad082cdd2948cb97199a1c7352e4fd3de0e156a77f8a0c7d354ec2e63e9ad45e2bd)
(b 60
(k 0x51af430e4623ef11fac5544d14457a9510a67a46b18beaa95a015428666711e44932635e9a2b920a2ab073f53b444f346c9aa3ef15eac61e46323da2a7)
(k 0x14e7f05e9fe3e94a6a1b95b0b14158d7a2f47b42c634a85ec7d6320d7243))))
(b 155
(b 108
(k 0x83b34c50cf4292e66a8c33d3a669e27d98b230856282f90e8510c4b16c632e59a8f95ab102db356226ea325de27d841f126323d72bd)
(k 0x3353b58972568a2ac4b95fc58c8d8a06366d94fb0f1889fe7da5c25d632326e9daa2a0ae57a5b2467e8bd314cf48de2538ad65d7358a5a1b4572b573630cd6796220eaf335233ec15d0ab94757a8b))
(b 183
(b 108
(k 0x11a2dbcd62cd2f5230bf83a3689966e909bbfd115eb74fb)
(b 84
(k 0xd90a766ac47b2cc3659a5c99f230af258ae3d9263188f9fe6315d72bd)
(k 0x1fe6358af4cfd584d6a231eadae334ff25d1338d551866692ed15383fd7a82a268fead5523e7999ed15c96c19b353fd4ea8a470b)))
(k 0x22c2f72e519a25995a57bc47499e429fa1fb0f3c57ab913558e764596e85a3e26f0f3c51f5e9113a5a2a7))))
(b 164
(b 181
k0
(b 196
(k 0x14309d1b27254fd552dd0f4ed6317e1c6bf315631aad13997a5b942ad)
(k 0xcd16d1329d353542e5fa425aa4b9d31b1099b9ee6eab2a183dded095adab1f2a69d86edc4b95e99e1aae335c42ad6a9ae6121aa7b2fd5305eba4f3bd98da325)))
(b 104
(b 200
(b 179
(k 0x1070d9629ae5ea12819e6839c61e6c52f50368cfcb91235e9d26e9714b46308574aab2350d8af7)
(k 0xef0cd3f9724694ee930c89c0c8dc245f9865c87baf4c30ad6e91a61b1646fd053bcdde81a36b395a918a1a8ec530def31))
(k 0x24b975cd6359d5b11f53846107dc96c8ba9863adb06b5ae649c754f43cef))
(b 94
(b 200
(k 0x73899b46751cfb1a667bf43bcce5392329cef39b5d0b4741cf366b866d72731fd4e374cf5b9a71f)
(k 0x27f093dcfd4d5292dc355e30b59ca99271d43cef56c8d8ce39a3e24a235ed6eb193f43d292dd1f62ebf3d))
(b 84
(k 0x23ecb972539af4149444f2ec5a7e0bd7896e3a87d4cef)
(b 214
(k 0x354c71f3dca74c4fd35d2526a1d8fd18cd78793f8f9e2c5cf4252c533dfa899ae779aa8585eae53f27e68a9c314d35c94e689ae354c529cdd344d75e98e3f45)
(k 0x42d1d2862f4c54c4d791a6a8594e8e862c8cd134ca735e3f45))))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0x400040100104000000000000000000000000000000, 0x40000000000000000000000000000000000c0000000000000000000000000000000000) :=
(b 124
(b 102
worker3.1.2.1.2
(b 96
worker2.2.2.1.1
(b 84
worker0.2.2.2.2
worker1.1.1.2.1)))
(b 109
(b 127
worker1.1.1.2.2
(b 149
worker0.2.2.1.1
(b 143
worker0.1.1.2.1
(b 151
worker1.1.2.2.2
(b 141
worker2.2.2.2.1
worker3.1.1.2.1)))))
(b 129
worker2.1.2.2.1
(b 149
(b 115
worker1.2.1.2.2
worker0.1.1.1.2)
(b 119
worker2.2.1.2.1
(b 99
(b 133
worker0.2.2.1.2
worker2.1.2.1.2)
(b 154
worker3.1.2.1.1
(b 159
worker2.2.1.2.2
worker3.1.1.1.1))))))))

private theorem closed1 : ClosedState 279 (0x400040100100000004000000000000000000000000, 0x40000000000000000000000000000000000c0004000000000000000000000000000000) :=
(b 162
(b 144
worker1.2.2.1.1
(b 154
worker3.2.1.1.2
(b 104
worker1.2.1.1.1
(b 194
worker0.2.1.2.2
(b 214
worker0.2.1.2.1
worker2.1.1.2.2)))))
(b 142
(b 194
worker3.2.1.2.1
(b 210
worker3.2.2.2.2
worker1.1.1.1.1))
(b 112
(b 108
worker3.2.2.1.1
(b 102
worker3.2.2.1.2
(b 99
(b 60
worker2.2.2.1.2
worker2.1.2.2.2)
(b 129
worker2.2.1.1.1
(b 111
worker0.1.2.1.2
worker2.1.1.1.1)))))
(b 102
(b 118
worker1.2.1.1.2
worker1.2.1.2.1)
(b 92
(b 109
worker1.1.2.1.1
(b 117
worker1.2.2.1.2
worker0.1.2.2.2))
(b 82
(b 167
worker1.1.1.1.2
(b 127
worker3.2.1.2.2
worker2.1.1.2.1))
(b 72
(b 212
worker3.1.2.2.2
(b 232
(b 127
worker1.2.2.2.2.1
worker3.1.1.2.2)
(b 222
worker1.1.2.2.1
(b 167
worker1.2.2.2.1
worker1.1.2.1.2))))
(b 212
(b 52
worker3.2.1.1.1
worker2.1.2.1.1)
(b 62
(b 186
worker2.2.2.2.2.2
(b 222
(b 127
worker0.2.2.2.1
worker0.1.2.1.1)
worker0.1.1.1.1))
worker0.2.1.1.2)))))))))

private theorem closed2 : ClosedState 279 (0x4000000400040100100000000000400000000000000000000, 0x40000000000000000000000000000000000c0004000004000000000000000000000000) :=
(b 125
(b 108
worker2.2.2.2.2.1
worker0.1.1.2.2)
(b 132
(b 143
worker1.2.2.2.2.2
worker3.1.1.1.2)
(b 118
worker0.1.2.2.1
(b 104
worker3.1.2.2.1
(b 146
worker3.2.2.2.1
(b 97
worker2.1.1.1.2
(b 83
worker0.2.1.1.1
worker2.2.1.1.2)))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1.result
