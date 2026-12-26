import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2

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

private def cellTable : Nat := 0x20b0481401fcfd7e3e9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aab552a550a752a9146a250a813e9e4ea71369a4ca612a9449a49228542209027e3e9f0f6793c1dcea74399c8e270379b8da6c359a4d06733194c86331184c05f2f174b85b2d164b0572b154a85329144a04f27134984b25124904723114884321104803f1f0f4783b1d0e470371b0d46833190c4602f170b4582b150a4502713094482311084401f0f074381b0d0642e160a848200a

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
private theorem worker0 : ((((ClosedState 279 (0x20040004180000000000004000000000000000000, 0x10400050081ff8000000001002000000000000000000000) ∧
ClosedState 279 (0x8000c0004100000000000000000000000000000000, 0x4200bff92a2010000000000000000000000000000)) ∧
(ClosedState 279 (0x2000000000000020040004180000000000000000000000000000000, 0x4000010000040081ff8000000001042004008010020000000000) ∧
ClosedState 279 (0x800000000000000000020040004180000000000000008000000000000000, 0x1002004010010000040081ff8000000001002004000000000000000000))) ∧
((ClosedState 279 (0x20c0004108000000000000000000000000000000, 0x9ff9090010010000000000000000000000000) ∧
ClosedState 279 (0x20040004180008000002000000000000000000000, 0x10000040081ff8000000001000000000000000000000000)) ∧
(ClosedState 279 (0x2000000000000020040004180000000000000000010000000000000, 0x4000010000040081ff8000000001042004008000020000000000) ∧
ClosedState 279 (0x500c0004100000000000000000000000000000000, 0x2409ff9490010000000000000000000000000000)))) ∧
(((ClosedState 279 (0x404c0004100000000000000000000000000000000, 0x2009ff9490010000000000000000000000000000) ∧
ClosedState 279 (0x20040004180000000000000008000000000000000, 0x801002004010010000040081ff8000000001002004000000000000000000)) ∧
(ClosedState 279 (0x400020040004180000000000004000000000000000000, 0x10000040081ff8000000001002000000000000000000000) ∧
ClosedState 279 (0x10000000020040004180000000000000008000000000000000, 0x801002004000010000040081ff8000000001002004000000000000000000))) ∧
((ClosedState 279 (0x10000020040004180200000000000000000000000000000, 0x81ff8000049041000000000000000000000000) ∧
ClosedState 279 (0x8000c0004102000040000000000000000000000000, 0x42009ff9280010000000000000000000000000000)) ∧
(ClosedState 279 (0xc0004100000000000000000000000000000000, 0x842009ff9080010842000000000000000000000000) ∧
(ClosedState 279 (0x8000c2004100000000000000000000000000000000, 0x42009ff92a2010000000000000000000000000000) ∧
ClosedState 279 (0x2000000000000020040004180000000040000000000000000000000, 0x4000010000040081ff8000000001002004008000020000000000)))))) :=
⟨⟨⟨⟨(b 148
(b 176
(b 132
(k 0x4e4fa83a7ab52cca72ba4693e5396661a4f2508dae8fa3f93e24ec95383f9f49129ca15a9860fab32b52723687a4ec329d2f55)
(b 102
(k 0x3ed853e418ca1d9038546d3917d4bc1c8f12da9a4e61c942067293879244219f6026c81f4bb3943cd949dce256c337d1b47c409230f1869599273c9d3b55)
(b 114
(k 0x15556447a5a6b25aaecc4e708b5d9b2509ce598afb0d0f4c51f45c95a2e96d0cb090e39c9d3a7f)
(b 117
(k 0x358fe9d2a48f01dc0582274d673a4a3f9223991e0b560d566297262358fa399ce9f)
(k 0xa928cbb23cbf3cd27131aa91eb508f3a8a32348f2b68db6d823f9b2598aae05315aa84155809ad2e7391e16b5523d252752746e62ad)))))
(b 170
(b 102
(k 0x60c6c4f5752b1fd2349c2ce3e30e4e9597624eb51e4cd609b291d142a26199b1b5852e556ba939af2505ad84e74acb6668b533527a2861d4d27584633352e3b4ff39)
(b 132
(k 0x1cd3b495854505b56ce54124a38a4ea322c93)
(b 202
(k 0x4e9fc4e53a509222469d39ad4cd24ca347c0e2a365891a3d8635a3e1be7b2451f50b04116a949ca12b57aed)
(k 0x1da5c9d22c186669f49123d5a59982509aca32f40773d5042f4e56a274735854149c274e7395e9467f1862a5272bb252cd43b0ad2494f13b4c1a084895293a87611864e95a3b1274e92e56bb67293))))
(b 186
(b 117
(k 0xa7a7a4ea2916fd09d2b49f2fca928838bee4625d76788a92048f1e29d48d4f13048a9d453a5ce6bc243c51e739af0f)
(k 0x236bb35cb32a48927c6c9666498a1134ea1cdb45cb33fd2360a844e93e679ae4792646c7135ca936d2e2364993a3b3b49122c8f66ab4195924e99a7f98a10ecd2a5666c8a950c7136cf34e576a7))
(b 164
(b 202
(k 0xc15e95a0b7395399e518e641c4d2d0735e922549965f95a5d966519821619ca754f170ad29d06b0a5a2a4a128ca70a15e99687123619ce65b06631b)
(k 0x1fc97274a32d48730429e36ac9ce8490f2d1be8998687a1241a3673a3e6595a2c273ab3551fd4f39067c5ec243a3e7398287833539584c1b593991d545697a609776521e3731))
(b 190
(b 156
(b 102
(k 0x166669be409431347d0949c895451743c8f)
(k 0x404bb15923c9389854b061e84b0c459864792ea11223d90643916a2926ad039a848f6187fd0d0f46d2b47c8d45c78a02aca1f274e8566571343d1b45d52bd))
(k 0xd5272b096198af4a351419b4543aaaa7))
(k 0x2aa7fa9a8bc6d5d51464aca43c4d1f))))))
(b 154
(b 176
(b 111
(k 0x3ea84c121c9d23c053619cc8311cb54c48616d99a62a494c4cdb2833fa7c0fac34f85eb1)
(b 153
(k 0x61b0428696b52ec4c4c6ad49c2876d20c71218fab1)
(b 167
(k 0x12eb3274272b53e9521c56664a84bb05abb52e41ab41cd3a0e7494c492a6696a8eed4b8a3a5ca96093ec30a1398388fa328e6434b81c4fa971cd3a47952b1)
(k 0x16b3112756a3e162b35859625a8ba635b1532761a74a1))))
(b 164
(b 108
(k 0x33559039ad5426195a5496e226b71cd2545c694ed14d2a7a2da0ed7)
(b 110
(k 0x3033948d4d4944954256876419961cd0743d1345d6f452466197665942a38bb5ba1e8f9cf31)
(k 0x36e8a61a84bb2a4182a12b64e5d9521391da1c7d244c11cc3fbb45f1174e9ae87cc586972dc1ccd761849c4339a6251494d727248a5a989d56e5fa7ccd)))
(b 186
(b 192
(k 0x21b5c8b061a4f12187896b9ce5d96a9705f24d5265856d1e49aa5332cce730d6e24eb7244bb48d1722d5acd)
(b 156
(b 167
(k 0x12f815e539047b368a509178924c24c976199b7135c20af34b9524e99a1e6ad274a93356359)
(k 0x54926b735ccb25cf324ead2d254c5cb551c4992e6b8a92c4b333cbb2dcf3334ada2c4c498972ccbb32cf32dccda295a274976b96b0f))
(b 175
k0
(b 196
(b 132
(k 0x226fb49d474050910958b6d1708b974e64582fafd2ec3)
(k 0x2a58125e02a3e257d44d615c4b10469cd332b526118734192e0714b90d332a5622bac35903b60847ad41b24d9a11748d4750552b541825e247351ccd5c4935656345))
(k 0xa2a4f090bf4b96f05)))))
(b 170
(k 0x1271762c4a12dcd78fa8e89a5616260d14d72d4b72b4a3d064eed05161f5147d473348b769273148c24e6216e934c5332c57d073589425696e59d14d7939312d4d72c42852658b064739)
(k 0xb312e49887a5d5284b0c30e024ba84878d266ab4cf0835490e2cc43498e63fadc2026942547a292625c9d2dc732a4cd33eb2b1)))))
(b 130
(b 176
(b 212
(k 0xe67f10135a5c9f28d0d18251a3c4167a5e90e608535191e9cadc4093e3e9b61cc6936d3aa89e65191eb1)
(k 0x589865ea04c116296a5c912355d22c59825ac376c6d5a5f8ad4f97a25c69589826b06b5993e39846ce63ea748d2457a299462744b5fa9f3b427b0529a8d6e7f))
(b 168
(b 196
(k 0x30c548f6478fe0ff1b36c8f4eaf43b5666591e56a5c618751ec8333d015656e9f0812a636ac91b6d823caf1b5664eb1)
(k 0xed5997aac95a6191e60d7413eb7829822dc972b4bd2c4c18d9df3d434152b12f49123ce57681cb495ba7ced09d15edab139858c9d812dc8f1ad832d))
(b 174
(b 196
(k 0x79a8c2dd065e9822b91e58db4256a94196261982398c679d64418ea64982618236f1c4d4d6245d142457a5898259859a8e5f063ac9c678d4d8693)
(k 0xb6d452d152619b7450835491660846d3ac330526a88a927562ed))
(b 164
(b 190
(k 0x2769f0f33d0947c939daaaa928fadcff39c2db4f2b52b769ca49dfe5b63e53d453956f1b)
(k 0x12784a264fadc9d56ccf4ace747cdb09d25cad22cc127c3f90660adeda2dc972f5ca519623cced2c52745d5551e8b1b))
(k 0x5ba0c879cac8ce5795054915987aa272a2625c2f0c34eaf47d12d395996e0868722c973048323c895449354847c3c2ccd65e9271b4255a2742063647926c32b48da1ea8aa562ed)))))
(b 124
(b 186
(b 202
(b 175
(k 0xb72c4a7274ad09d20562488915696a13ae753cb3424c31464eac56ee509d5b96656865a748f2b5620f6812a55b1623dd1ccb2b586ed)
(k 0x1092b4df47cd92dc29c7629c7549d6216edf4cdfa41aa2988b72c49d30ccf0914b94e45962ad76c1513))
(b 175
(b 196
(k 0xb308f6eab55901cee5a9a4f4ab74244b8e6acafac307647a9cb1)
(k 0x1626b2b48f2dc5489eae92e4895aa737441ae2126b72b4912ce926e959aeaf216e4ba3ca30973996e5995ab1a8b942edba5396e122ad2dd1e16f2d738ada5b0139d8731))
(b 94
(k 0x395f665aa4b51316e898c6ccf23d013760aad07d729da82ad29cac425982b087647962a7)
(k 0x25aad46d5d3eca329c4f1628387ea9cb12de367f95a2632d82a133314e11e9ca9c93061a4c8f5b962e57d95a98829dda9caa6179272d13e0aa9))))
(b 170
(b 196
(k 0x2cc11f3117d521cd0f2cd26c32d42aa5f4b82fa2e6212e5f0ed26ad28c7f10f4794629298c3d1b49a263fadc2dd3a4b8fa89ac48da2698a5691823d82979396a1872744d094ace72d68aa7)
(b 192
(k 0x11f0b7609bb0f10f7689d54cb739d8243dbb511863e9ce6596e15253b0ce72cd828fa5745)
(k 0xb740c73a9e8fc6cef4ad230ed8d96e479e253d04fd061a5cb727430ea693a9cb33052b11e4b8fab122ddb45)))
(b 168
(k 0xc15a425cfa6094e5ba26938e73912e399532d14e0fa9d29c1c7394994eb77d9de0e6b72d42d672a7304ad2c4272b117cad29eda98a5e3755)
(b 164
(k 0x1965b9b6302ac9465695cb0a9ce54c67214f87d4c30e628f9fe95c6ce74265b550a7c3ddabc8a73b484a26b139d2b9c8ad95b0f48c7d45d1312e6091643b0d2b39e6345)
(k 0xe728cb1aab961e1671fa294e22ea9056c7d1e53c14970b7274b332cb12b4dd82a267faab1b0b36591e08f29d525996229ea7454e5860b143923452a6469b23aa3c7f5b9ba23cb7244dd56c3ddb2d)))))
(b 190
(b 100
(b 152
(k 0xff2ccc987a847d584a923c434bf41ac2ad37cc524a4950598ad26c9ba9c878c14c90e74e9b27ea730f41ac2b7086add4d3fd6159886a9a735853a0d9a2adcff9295ab1)
(b 187
(k 0x58acce746d494c42ce8a56838acd6e7f9cefd14e4faab11)
(k 0x284fd4444c61a88ab4929be82a5e8f9f6a70b729e2256d0cb1286478acd7d47868fe8d8a8a1cc11f4a19891b4c54520cad7e841506b7284b121e8da9c8f4c622a9)))
(b 94
(b 108
(k 0x39480888d56366791ea2b0ca90ad8d97e889ce67a1c3b68a80821c45255148f8db04769ca6916d8da8a1fa6f8cf5550ced23cff618c647d2537ced3fdca73)
(b 102
(k 0x7ece4324f6258c621a72ed40d1104b76a629ca06218c31ec8f49636c1)
(b 105
(k 0x7ec4493494dd23c7289d23c87b7662348cb15587a4a6eb0e36ed)
(k 0x166712fc7e91e6296660a84bb182304fd1fc932fcff1d88dbf4d614582bf48f374939888dc3c7337498a3c7f2841bafb4e5454c47f1d8e2b32eddac3))))
(k 0x935491e4f8d6c320c5988336d3124c8f609b267a84ad061ce526a49e2888d63f9452a460cc5111fdfa21e9d2b433e8e59838c3d3a4795a77b0c5163610e6210f453f8e647aa5dabd)))
(b 196
(b 94
(b 170
(b 102
(k 0xc12f9928d20a77a5659aa4a133cf3364325f695a4677a26888432845f2461ec31666c99e21ec12456133d8727)
(b 192
(k 0x6532c8f33c2464e92b0c30e0267bbcdd39ca1099d155a659ce2cf514cc9d39d870f)
(k 0x3b4a11fccb2b5a705fab4be1d8375666faaa5f50ced61a4c8f2c424f61134ee585be2aaa1a7ac32ecad1d859b2ca12b5da0c33ed55a518c713cd273b56345)))
(b 186
(b 175
(k 0xa749c47942a939cb111b78962f335c35ee2aca8e53acabeb12c34c4b511b509ce478d73b53156586e5)
(k 0x1dac344c45d526bb12a18a2bb589564d76197ea896a0b38bb5d613b5cafb2868f893a351b65a56849be236ad2c5e64c56a2e67996aed02b75fd2c6ddaad5847148ccf2fd8705))
(b 176
(k 0xe2d712747cf36ba029894e1875d2c445d864695a58b5dde6c8b532c53e2e489966fb0d27284f3182a78dd548f)
(b 168
(k 0xe65894e60898b0ca72c4ad8dd94588fa778d23f8619345f37c3b2b5818da62539cf550b353a36508608eca7618fe569cadd)
(k 0x2b63661c151755498817d3129d863e9431b33ce745cb1566aa9e88db2c8daaa988eec339d0937ca10717da368bac449d3a8d97631a9e8afd614dd)))))
(b 202
(b 174
(k 0x10514ea1906a92c45f9532c4a1879ae6493347d5951e0af30c9568bf509623eb6c0d5963e8e307d4207d4e2ed62b5)
(b 170
(k 0xa1b5cb1127659ba478fa609627119656962df0653ccd987a3659adc87a126c9e689a36959cea7)
(b 164
(k 0x1cab72ecad36c2cec25aa62a715a659091fd6e73a0c2756e3e90eb1)
(k 0x79a9e8fae63e9670503cd621f0ae0a84a1e0e24194e5bc3c0f9630542712143894050936d1b0a9b5d47c49965bae247a630f72c9513))))
(b 82
(k 0xb708350a123ea2eb09e2050add070f405793bce71f43cce7878fad788d54dd0ef3e898acd3b324d93ec7d1d51b5b8b74252b39d613bc7d2a54f07)
(b 214
(k 0x43dca3bc948f3c51141c53e1e78a225a9b621e7137e0ed7179325618396a54a22a7)
(b 70
(k 0x4c60e8f15541a0ead3744c51eaaadcb1222838a8c355a589665bb5ce5)
(k 0xe61f374a1594e520c435ae588db2a478a3679ab27ea62152a12c4e788d5565539ca4786e1962696e789526f9621f24e0f8d))))))
(b 164
(k 0xb3236598ee98a84df2ec5dab4879b2167051d47d125439225a8fed92eca6b708dc956e5a996649764955a831925b93a2349d6096649d0ea70752ee4a1f4832cce60e592adcad36d0eb1)
(b 192
(k 0x17344c870cb23dde1434d5461e584d7624c182a570d39c2861eb09666da4f071be80873a754b2fe1e3ea4e6260b25)
(k 0x18948cf14cd1b53d2b14d78859c163e95a2f592f299a2f610bf8791b08347d425696ea9c3c80d871238d614350949cd936ef21e50936c2ccb729a125c562478b72fcad41c3eb3255a53d))))))))),
(b 123
(b 109
(b 82
(b 148
(b 161
(k 0xb0ad49ec44ff50c56687151559ba56a894b565514e523a1c741762a88cc43d92a38855d256e9594719)
(b 153
(k 0x52673232731134531068d573a26b31baa8a88a731d4b49598a88a1e29c719ca3b19)
(k 0x1232314e85344a309ecd61e62a4626a5ed4c5f24e2a83bfca1a0e879a2889153450f98a5652d314d52b48e3a26b1147561127395454529e3305)))
(b 202
(b 156
(k 0xee434a6869733429e9d50e52127432ed231f5098ea630b04bcf61f05)
(k 0x4d493564cd5e53103598f0b3992695a362999a5dca42f2f78e92663a521263b66ce42997a439a21a27b4e52e2dd265596a13943a9c933759b19))
(b 175
(b 196
(k 0x5ecf51913da186a45632f73452b08ed3e8698a5629d1d8cc14988e28c94e45aaa3398e2be815d55541d46e7)
(b 180
(k 0x115525355754b56d1b1ea8aaba8da0b434ace7)
(k 0x159455350accad7939a7b110873471249cc423b113dd233992698a5a68d24cd1767f85ace2aaab698ba5ce498be83a2a91ca41d31d9ea5291a5a8299aed)))
(b 103
(k 0x94bd51546509095975eb2354c44546454e994a62769f428e228c8328e23ea5e730511d51a9298a2a49943475232852b4c47d9c828e87494ae32f7)
(b 94
(b 196
(k 0x21b1d191ec4568629e322fbdc8cb1a688be5398e76a6305039c76862f94e4458e9893129e32e7)
(k 0x5e69676c45074f5055648da1693ca44454394ab2a49da82a6278851cd6332d24c7f8e67b9261a2438ca0b151297f83ec2dda519ee34632f5))
(k 0x4ae16f521666aab294e4f70178bea9d85ff150a8ca5314b52774847616a31ce2a8c91d668a1a4cbb39e720456c2f591bfd191f474b9ef685))))))
(b 124
(b 102
(k 0x13d0f1da17d0539e7294c1c87122549ee09f391755d17d314a61f25091739da629ee0de912249522c960df053dd0f45)
(k 0x952d4a128c558da91a56244ab385394c4a373a240ea37c656e34a3a3392239a0e0e67711d859eeb721c916e873c952b4f49ccc4e14a4be93))
(b 103
(k 0x29ca31cc873447e9468a95b53d2b7ac8ce908ea8ceb579f43d95e459464b87325c5f498fb050e1a1a628c8b15ba5621d460bee12c4a32dd4e03ac7686b7464954ad26f7)
(b 110
(k 0xf54e53e73284e106b39a5c951468788a9f52339a321077395d1d70a720bee13a4f74e5194b9293849546539a2a244588abdd1d07782a451970946a7)
(b 75
(b 102
(k 0x429adeb0b3dce713d3905ea30758ca161d4f734a6a7fa0a454be972728890ee1)
(b 97
(k 0x1352dd470f3b5192f4b1081558ba3d9165897a05d1465a6b3d5394f9cc5eb8410cb13ea72023589d5a2769c25781660a81144e697)
(k 0x4bd14d21623ba5ca38cbdd0b1025895670834c65351628c9c22f9e2754bb9c50cff48ce73998e5e90a05e4f9cd468c9c226b053fc28e164b539399c28cb9d2eaf)))
(b 173
(k 0xe7152c5193d439912b6a8c1ea858a9daba9ba92a4c3384593e9d1f4892c4e65394622c7e94673a8653a628c9da58a74af2261e286891ea21a323a5da588735fa629d28d2e55)
(k 0xe12ac4550ea34ace719cb127ca1a0a53a562cf3129dee29dce97)))))))
(b 113
(b 124
(b 82
(k 0x2730505f41922973748722c8f0d2438be7b90523d22ab041a14659c92a43a8c4c60e3de324c6167692a8e95159cf73a51d1312fc3e3617dfea1)
(k 0x4c43b6a62fa630b2dc8510f475d24bbfc9508da056e508a1458ea4492a20cd51316e9067f8be6728d2eaf))
(b 82
(b 100
(b 86
(k 0x82c44a113588b147d19cf74e44a56ee90658794319)
(b 56
(k 0x9abd482ac3311d32942d1913a8c8d242cfa7f92a50c441f60a23d051f4590d44660ae7428614a94339)
(k 0xa8c740b207a16868c9424a82ea0c97284fb3942c43cca829aa0c735629d24e5053486e272833e9ef11)))
(b 130
(k 0x25ab31d0838ece4ff3b43fe3b29050c6cff70ab2475099c831d2e53c6ddb3512e9894e17ced3a65296a3b0b2364e97a5796e0eab720d561d45512d5d1a51d11b3ace54f19)
(k 0x2f66a8746c910859e9fe53adc4198e87887bb4834655642841ca450bb4f741446deb1926a8ca867bce52ebf)))
(b 110
(k 0x870b106a31ad4522ce1)
(b 173
(k 0x25ca11437a8ce8aab605718e7aa1b05d298a74509162b6832c50a5f956438fa48828636a9a1cb71071d1dae94fcc515b50a453ad502bba50a1dc6f494d521c21daa47cc53a14287214831a54ea3)
(k 0x4b8a72f48f70a7e9d0834295e2cf1b124754fd3a4494248b542a8ad9551b3dc954753a1b49d9065098a7b89cc3e36552554ea3)))))
(b 97
(b 165
(b 173
(k 0xe922a74a76ada861d2419f9d52f131a9a7e639d60e7692a6959430f578f54b5332149529c50e1e99cc58aa3043cb5517e8fe7a9268e83f9cd6d24e5225a5195662d5)
(b 82
(k 0x49c54f523a98a528ad0c4a51539a6243a0e8889abd51587a8c1cd1d7aa224452750e52d513587887049abe6ad12862a21eaf2f62276a0ee1)
(k 0x8ecb4346869b9d2bda47150ea9d89ebd6a70f4fc2a31d7a9fa92a6238a2a83a7f27)))
(b 153
(k 0x57a8c87a3a948e1889fc2b711958ea9dc9c4e6761632b2f4b70b73a9633924ca36a829d8b3b4adc26092f1915e8798a445d26088c9d5294c5756a92f0b)
(b 180
(k 0x54b14a1415231ea2847570a1e51d6cd505bdeca29197e82c6c2aa9232ace3a9424bcec70a8698a36969472b)
(k 0xbf4ed231d459d2aa191195c9c9ba364951b3d428531256be8dc548da6f11ad80e4eabf1c45d48e56a9))))
(b 153
(b 124
(k 0x83509d4a30ea12b3aa771943d0b48c5d48a9c7f24c1d67e4894640926b70a9c8d4783a5a4665641e1e518c1285d2af)
(k 0x20cb125cbd27ca12325896a20b0f3a4835b9422884fa3a4b8de839c411622258a9d0d279c9fc632d4c10e2938fe9ca6232ba55ea3))
(k 0x25e327f12b4489753862adcfea311d50a325184bc65514c52d4752528d4e5596ecd2b6388a5974a3509d2174e924d8a137889fd430ff194960a8d8e14e4a724c89494478fea33a656a9)))))
(b 109
(b 111
(b 82
(b 148
(k 0x4653d53c8aa6268a223e98b515354f6328ec1450ce2758fb0b4247b8faff1024ca32a589f44475244992ae84a3a9b389fee7)
(b 175
(k 0x8151cd44d50b519273d3349b08a91e0a7ba17191028993a85922d10ee288cd28d19408da4453926ccd464e2e7)
(b 202
(k 0x31e729329ce72862aa3294aea84a6cd1)
(k 0x2729333439e26239a284a2285a8c24e5288aa266873a8c9b31c7d9c84d04db09647d8a89911d0548c5d34427ce2e742c7dab9cd19081519324a9361f640a9ea326cb2858206267ba8c9b8c8fa85))))
(b 92
(k 0x24675a1e488fa42c2c43c671cdd28488527dc28ca6c10b3d4660a8487a2547520485899fe7b817e0e672051928dcecd)
(k 0x4fb847321e70a6c09e8766936488b63da2a7a81d4f69b244f73fccd205c23ea9c85)))
(b 102
(b 75
(k 0x48b9d130e75187b0f0e74393c21c7f89a0aa91f428d2a7aa72409ee273193d4b128e264641d633394c45f3f54573a5c17e6e1b47d849021fd07455fe13f4da523a9230727d0b28d11555cee1)
(b 81
(k 0x1fc4e45d455698ca167a875c4d527f8fe970374d9d6548fee1)
(k 0x386126517c8715481244cd1137a81ee6e9b1ad092c4a34b9fe668103193dcbb373fd0942dc295051a6d2e408514ee9b28dc24899ae7)))
(b 124
k0
(b 96
(b 82
(k 0x1ff151c4c714c2124374bf49356511545192225489794aa298a3242a1ea312e0a295212713ec598997625d4543dce7ba573921273a624aa32e1)
(k 0x4a42748642952212af39ba4a303a9c5ce2e8e72553a971fee1))
(b 108
(k 0x3a5ff0b)
(b 120
(k 0xe715514e925c8495ea949ce71c41f4862544aa723e91339c7d94a5ce62981f62b2907d89ce53139d261ea734251321c4b4e685a86a8b9d467f)
(b 82
(k 0xf51357fa52e14c5394644e4bf3f4e13fd2a2f8fa3f47b16c1ed351db85391498a9fa1ce6b94a727338a5c252e94d5ce129749c2e7174f71b527389528ca2606d1752e333a4ff0ac9e9fee12a52aa3)
(k 0x2bd2b0b04c446a1b9d2b3fd2e93a32548fa71))))))))
(b 113
(b 82
(b 165
(k 0x8551932b729c0b29badd464ba048f2f4d11f44cd461e92f092fc25ea31aae11f66a0fabf85843c4a9b2dc876697aa1)
(b 173
(k 0x3ea9c4294e10a6151adc9d2a4952fc1b455126964655754c5f91a6205f32d9e1e20cc74c57ea1)
(b 93
(k 0x16f1339d374250250a8c910854da2e5092e48a12cd226bf)
(b 153
(k 0x1c2b729c28e32a1081518a3508fa4e994232559192948c5d4dca725eb643ca13549710250a86a31269675)
(k 0xa19ee085ad8aa30a3a7b8ca84a469b66942023eb685a1a04f7194a148d464eadc2499a5497e4e87dadc9da46544bfa5a84ea2321c862308b2a3264d556c9d1f50b13)))))
(k 0x2aadc970a9a84954391e4892e5ec2cd117a4cd0b254ff385467d9027490a4ba6ca9081424632dca13fc9d6a93614b414ea84954351943a9430b3fc102e7424ff37a6c9551832c4ca354a9ccd))
(b 97
(b 165
(b 173
(b 115
(k 0x5e90614982479941c32d1fd515e9f456d53278ca999c2a886324d3f54e5aa1)
(k 0x4b4a7384c11341c34f8abac95344bd051adc9e28d152dcca0fe51b447d27e93ade5aaf182949267aa22419da3d83fa147b7094e2635b4bc329fc7b29d1d54c60a4d46a1))
(b 96
(k 0x1d33330485184af204a70733f9da1fe52142814cd27989ced509baf5334d62283a460ff3529e2ae1)
(k 0x146b72851d08abd6f617f2999a62879ce17b2d4cd0f708949c31543d1d3f68616ea123cd11664e7f)))
(b 153
(b 173
(k 0x232d52bd230f48c3561e2494e3d92e74a7ea1)
(k 0x91a547529d2b43c879c274d0c4ce7287a564adaa4b8a1c1d0f4ad1d70a6c9da1e1424eceaa71423aaddaa4a92e2543a87f28d3650a22a72bc9daddc319))
(k 0x7f54a760bd7aaa4a329e56a115b4da76a1a4eb726ea1870caca148e4e5f80a27f9b9425fb84978c8a12fc5f94289cdd5295)))
(b 93
(b 153
(b 124
(k 0x1cc22e848f4ba49942b725cb1071398ba70abca307f06a3ba2694d14ff17c7a23307709460dea31ac378fe9b20e2492c174fe4889247aea9497d2ea7)
(k 0x8c91e14238c667283a5ce11393992e96a324d5c2508e285aa27f))
(k 0x1cca90a993a32a30709752e11e929c4369225d669fe2482aa326693697232e15441c522a951a9c4668a98a0e1428529d460e6cd5f97a49ca8a0e7aa3a8ccdc8e9ea8cc4d527f))
k0)))))⟩,
⟨(b 99
(b 178
(b 86
(k 0x2a491070a7582588b15a4c130859ac45f54b342757e418ca609620454997c6367a5c18d4e0ae6112c0c4a2308ea532c4314ca3e98c5ea30e15e99a518a62b8d6499828b)
(b 88
(k 0xbd3249f1267d0d7718be3299e88a941f50d404bec1)
(b 94
(k 0x452e8da30a0c192d71b8710dc650fd82258fa7b2023aa22488a56e9926b041a74756098c3a99e4196a368e2358c65f)
(b 100
(k 0xc69d24c831f4b5)
(b 112
(k 0x1b46b11a3ea7c571d4598da388fa932d43354a5a82aa94be830b7598b71f4da1e9820c146a9c7d1ca8c99a5497cc33081158725305227b)
(k 0x2fa4c60865a7ca73241c54e3db05457a87b07db09829344483709624f05d1ac7d2954e2f8f6152599446d29d0118d26cd))))))
(b 154
(b 88
(k 0x61a94b93052f235452a4cd)
(b 94
(k 0xa51cce70b13e9667fa4e1f57ecf0a94396a319829d)
(k 0x13a4f906609628893c3690e3d8be588eecd060bd4a54193e46ae42991a5c8ea678f60b73ec74b932cb34f847cfb1165492d14b90fa8093a7ac756a73)))
(b 160
(b 202
(k 0x53c641f49e4590d1c48d36ce6bd)
(k 0x1112e41f35cb74e4872ba5255924d1f20e5aa0a3a9c9cc1b66c99ea893e3aa4a7211f39a7e5a53abadd0388dd263683ea44f6538914590e13c73a3e46cb4b5574e6bd))
(b 148
(b 170
(k 0x7d15cd71accd51431a9cbd139aea82a294e93111404ba8b202738619ac63678f64e94e97)
(k 0x8cce51d15d35a5a45c448751413d264451643824ddb2d39af4144ba3d919304933aa8e8887b1d559444be438c348c1ec9e4b8fa39a36510735ba36739ae7521d3f25))
(b 124
(k 0x1015a9261dc7b24ca214ab924c9733d012f820e36a522c4b9ec7e5451b2a5a5605395a54543c94116a72792629cb9aea02a28a53047d4bc1c3ec4f5752617c7b20c634ba5a518971f4cb2cd0edd)
(b 112
(b 202
(k 0x4e47336d0f0ea8787e39a469c9166da032514edd)
(k 0xc127c2fe326d9f68dc94dd14a8d93e839ba97364838ee3d94e5a86eb0cd94b93f39266075739af253f5312f507879b29c87b27cbd8d9bb5d029c34b74fa3636d7a475bb2d))
(k 0x1529f21a8daf4cf51427c6b3757e5494e589820fab52fc2fdba7ea320778db0c710beb50ee2fafe4a0c6a717e0efb9ca5c3a96a14f392cc75435ba46a5aa3)))))))
(b 117
(b 94
(b 75
(k 0x6e5d144c941c7d07d2295253b3c4461e988be709274890ee707da8ec18a93e39a8a749c25f90ed7)
(b 87
(k 0x2eb047d2fc73144610c11ccce3ebfc514d6289ba6bbb4262dd49866319fa769c23985facdae5f)
(b 81
(k 0xa39d665174bf37d233fc2fca21ca7448cea213153ecba6d9221cd7e144753ed472ec92dd0a2223334fd1b455176fa26759e6cf)
(b 69
(k 0x8dd3d0f424df5294e43984b32747594a4e94e3999e51212658f6309be53916a90c26a94e91)
(k 0x92b8473174d73b90e3d93aa5039afc77304a7124d7288c20a27318515354be8d0d62f88a1cccb374d539c9a53a44a90dd3b835d665112491358289cca9244e72f99e75)))))
(b 98
(b 76
(b 59
(k 0x35b2ce908d3593a498beb33841968d7a9c2532ba709d245cfb7a93a869f41c5723e8768683658926445254b4ef24cd6d5)
(k 0x174fa29af4613540e4fa248d23893a1aacc5b9264e8e20a717185221f6759d4fa3d0673e916299960be38b2c7d7a871748bf1dc6b434611c5aa8d))
(b 88
(k 0x1249333c533849d14ad7)
(b 112
(k 0x38acc771ec16ed5339173740f62e3dadc8d324c2890a5588ce599aa8708a984f6538e21c46b6aa44679ea2a8ce1d90e1152997c7b24c875b9ba7d)
(k 0xbe910fa0fa9d2ce4ae1374359269c9ae5899c870678c8dd1f487359629c83589e33b7526d5))))
(b 102
(k 0x184fa87194711dc8a9665b9ba8d1aa388fa60962708f69d0e138a227a99224a511ac634443f5928724daa5aa441f4ca46a7265952088aedaa6692d1504cd21f487389253d4cf39d228b)
(b 92
(b 130
(k 0x17f132c4912342248a658d25f8fab31c48b05f86aa4092655e8ee9d)
(b 114
(k 0x65bd4e1073388d23ea74912e4b1)
(b 108
k0
(b 66
(k 0x8cce531434167079c9caa0a6286ae4272b383a328eacaaa8cee13d40eab9338eb0c4492fc8b32d6638922119338672eadc8b4c4dd33d5315)
(k 0x4e5828a99c1ac896090e3b8fadd24a669baaea5a7aa2a4f)))))
(b 97
(k 0xba891c4cec11cc6915c1a5aa39a1cd71dc7b07d244e63b4e1458d68a8f65dad41a5123dac4cd)
(b 101
(b 88
(k 0xbe3e8ce3a91c5b1dc398be6ba340c25f5c9aa489da4359636dbe849ae65)
(k 0x39ba5150ce48ac46b0e6329125b8ce359623a8fa1447310d339ea228aa891946aa1a83a8a913bae4cd07d05f8aa8a7498572299aa87))
(k 0x24e5c9d4cd454464dd2451b33cbd2f8e612432a36751ec6915ccf4584656e17b04cd514e504559a5f0ecb19c81eadd1b33e32399fab94c50ea92d48d)))))))
(b 111
(b 81
(b 112
(k 0xd929ccd2c48928c22a66a325159a4c1c2471c59e2a471598518e6b31c4a29f1172f9aa4f9be48cbf7d845d3e494148337d5205fce62a8719c4f3a4f166a94288fb48d4744443afd4a748ea38a3491)
(b 130
(k 0x59aa4a3294b13cc912343988aa8c83728ce9f1667a93aa7)
(b 148
(k 0x6729c9f28c1cd3a5194e8a93e9fad417d264ea0e74922cd0a327c93474912fdb2f3)
(k 0x549cb0504faa60b3944417e4a4cd1bae8ce968b32951ba2b3421ca7998c20c2874992221ca7548438bc9327c169248bd0ee54454715096b95694f8a728ccd1ce8af51453991a0835aa95524453ee9))))
(b 89
(b 171
(k 0x2a420d521e2671b57274874b049f39a94498e64f9d20532ea8e919443d124210d4289c572b3)
(k 0x27c931cc529524fae4355721a93f3d334a70a76696a5e9523393e0a69f24c8321c7b2f4bf5c83b982b916c0511b872b95286a4fa0c631664186a38a9dab19))
(b 91
(k 0x1e6e70d48a9767393a58b8c3896a651b4589e2518709754ed901754f430d4658cb3c465465e93e355624997275)
(b 87
(b 103
(k 0x11567b84529666ace4d90672e966769925dc25030e93390e39ac41d5ba3ec33ea23a9c62ec557228ef345cb3708a51d4c9174452ec6533ca7275ab19)
(k 0xa332a74cf2c49319e5993a01f3da9c8719c9327e32711467094e2d8ce5d8e6879d2f32943d5151854a4e94eb5))
(b 92
(k 0x2e8e239aa418473719e24387b20d9aa50e3388ca5499a9d09f5188e4e8b62f8e63189f798ce27ce214c184be328e2b91ccb13855275)
(b 86
(b 103
(k 0x5cce4e9434ed2726c8e27291511c5f599db0929c74ac42f5c22f9460beb90dc5b19ca38a8414a6751c46d067298e2b3275ab19)
(k 0xb91d4e2798ce9f08aa32711dc6511ccd59976a30375f93e21e655196239820d4f464da22ae4b166a94175060ca6311e329d))
(k 0x2d4a7144a913e399d283982713340e6d528cea539621d4e1394b9354a319c650e6369722894ecd0671c8ae3a8cb32aa54a7386d18c53b34472a417ed572962519d4608ea4f9c53a83)))))))
(b 123
(b 89
(b 181
(k 0x27c1cd3e6099a3d56a6b2a4a32f4a70cd28e2a3b96a4f97a1dc6b195ab1914b48d4a7d)
(b 160
(k 0xc12fcb528c51646608fa6e9aaa50389cc6993834c9d2384827ca273184710732e9f63eb3)
(k 0x4655325aa2843c647d8a9ab0d25cbd3a43a52e09ea3304529822fa5e2ad7052c557e5493a5d9665e94edd)))
(b 101
(k 0x1dd46d53749f2fc2fca34548b3553e58b9497304184fa51962a91062f90e22c9721ca33e94e58b34398be20c9722e2a4f9d217d394f4e9515eab5)
(b 109
(k 0x348e671274414e654a2cdd0ea930698c8ea54926890b154912329ce66873464e7384e2870eb5494649a02a18e210ea311572a7ce925ca25d8b52a5232fc71274933a88707372a7cb12d4ba7d)
(k 0x329123aad41963284aa47d065929625e8be609ba439164494ebb0ff28a2e07b53947190e266aece53295207d28af4bf2c4ea9d))))
(b 108
(b 81
(k 0x273153542a50e5e99a4889e245aa5728ce917a4f94a6a9d27339c27ca55c99a5f8db2d539334714bb3c489f66f9d68b83d2cd1734888c64cd3a4a29d)
(k 0x4554a268d2548da5d99edf02e53eb343922519fe539aa419261fe6939d45454914e9c43a54a739662731519c973a4ed13c693559e0e933b046928d3a184b3354e689))
(b 102
(b 81
(b 110
(k 0x1224eb849f4953928ccd3d46697a83d14274e275a124488093cc218d2315)
(k 0x166e12a4f52eccf2741c5665493a6d9fe79b5424a8c44952288e237c611c622488289c4db294f311f7a9ba8d249feb90495d97a4e99e59a2c0fe4a1749d11f59b3e2acd))
(b 153
(k 0xa2870d5439c48b184274b38c88738976708b95a9e68916a668a27998a6c99e91)
(b 171
(k 0x29403eb928c976b9aa459b20b32ac64db18cbb2d46d7aa250108b3d5923498280952489b2711927a90e349666aa026e8234c25ab5d4a294c922ccd364b54895265)
(b 180
(k 0x2368d05ca94bb454ca489ba369aa54b7c28eb3324a989a3e6f922710e12a92e519ba5988fae4a944c6d13c9767818d2f15384df4e9b249cfb575171aa8a9baa294627c7dea89)
(k 0x334e14eb7c439764692271374f3)))))
(b 114
(b 97
(k 0x499cd3121c3550f1910e45906e70897d8a27f97e38867c5c712fcd522e3e7d)
(k 0x172e50e11cd664482459eb919c489cc8b3ea7cd52ec1d50d2e4dd8488b4489a21275924fb244710b9469ccdd3e9bea9))
(k 0x6096aa53fcf32744e9c49f39c2962e7f9164697e4b9822329728cff39d6679976059c2572709467fa949130459a5d6a89)))))))),
(b 178
(b 111
(b 148
(k 0x4fd1b53d3b0a7cc636a3849b3cb39fa76cd2343ae37191a93667eb7d0c9e8ea079b0dbdfe0baa73fdb327)
(b 130
(k 0x873948323448df71949c465ca539223d91a93c6cff)
(b 121
(k 0xfe9f49c396363aa4e59a8cff)
(b 103
(k 0x93975233da4c8d226a1b3ca529e8bb64246cbb9a26e30cf8ba4622ee3829b35b05d8b9d689a4ea395f49c7b51cfba79bf1b)
(k 0x1170cd8bcc52517e7f95aafcec4190e26287304b51ed27668ce59852a36938c6871ec831d47119cb32d54628c4b184232b351b7414d4666a1cff45)))))
(b 102
(b 180
(b 202
(k 0x12b0dd3149c13ca5be9232514a5999651b7444d9e5e976870469b5c6334a34e9766da36c1)
(k 0x93ab2a9a1287a374944c38e4a37d4f95a4f474046ea128099e6fa1f4324e30f61564dd62571ababa51e1f310c13d4a35bc87ac90fa8a4aa49c33b))
(b 192
(k 0x7120c1f8ba38b04930c5319067f0c9319ae8b031a1c7d1c45e1f4871c4b52789d1f4bb21cfea316793a02325e6a1b848096a5293a10635a1e9d60966cd)
(b 148
(k 0x4045f21c4adea96a9e6baba79c452546c95a4a24e9d33501439012745d60d246d86fb6e565aa1289a46808df40686304c9236a53664f61)
(k 0x60a02973bcc9434d533c52546589823fcf38d8ff1f4ad2ce025259e16a7f234f36bc454525aa799684923a1943544ef354a932656287511fe5296664d64294b395a367fd845e992549c659d264ef5))))
(b 108
(k 0x1ec3725cff12e3e93f2511b8e9ae4894a67c4413a7d46cbb2cd2e449223d926c11e68d8e5868cd679fe87)
(b 114
(k 0x45ab51920ca913125a750d0ad4993e5a88629a326a8f641a441fe928c84ec64936a822ec2db234f31fca92364ecc51970a1c44d0154a3686849e2695a2d1920d3ac1)
(b 105
(b 100
(k 0xff7a8ca98a1c9d1f4269fed73744b8fa6e9262b2ff32d31439ae3b)
(k 0x1ae5f22c6b017dca8b648fa439aa8ca7c630a1b75318c8ca7f93a262dd46cff6686b4045f708c92d4cb1c4b33fdae970cd599ba52825d7e309aa45b74c533cbe4890e93))
(b 99
(k 0xff4e9ae9727ccf1fc911b4d928ca91266494ab3095b3d22659667fad4115924e96a419264584c53a6ba0ca54b966166f546d3116698b748d434bec1)
(b 123
(k 0x19a51a947791a4e845a34cd28c9752b04438f5274d7519debb25627c7d25d23719fe1468325c6b22d4ab51ae989523f9435199a5a9feb3)
(k 0x12eb528c9f14a5f9825da241febf4b9827993e037519fca50ff2d8f641a5d6a7d))))))))
(b 190
(b 102
(b 82
(k 0x1767d2dc9f0c97091a4896e51c447b0e1a4a62889fa61832af4e330e326799a870c3439663493a679121eabd2dd1a7f88b92576ed)
(b 130
(k 0x3fcc3070a1cc63891a6da743b5fa81a22b0c147695a0caed524871e48d61a2c11ab78d9c611a8b2a47b16e7925d862dd661e54b27)
(b 124
(k 0x14a8322c870a94394a58a1e0d6e143c61244791f5828f)
(b 88
(k 0xa49c2c32a421dc20fa8d18c8776af48f)
(k 0x24c9f21cc10c14651e49d1424f0f416a2c09511e527414d9479ce9709d4185e13a8724c9120d115e8874f8f611a4eb04bb3651ee111982843c64c11f5111e4a93651ea3)))))
(b 114
(b 88
(k 0x54a0d553d543584931c260a1e44a1a6ecc4098bc53b272372e15a2108710a758622e8ea9f975143aa254754bb4435fa3066249a3a4050d43d1d425db49)
(b 130
(k 0x792cc8d11ea92dc8ca8673a7aa49fa2234f4645b6bb43525c29d)
(k 0x1decb2ccc10c3609064f8fe78966a91e261a867684ec9c712a566730877a9065091e43d1707f418e6f10ce47b053a5696616ef54c5190b389a1e8da2eed4993ee1)))
(b 108
(b 130
(k 0xdb0ff87a326da7446d2ebf13a5293e30ce649947050971cd8652878e251b3fd3b27)
(k 0x8db053a329ca808e69707fa949730ce69f334928ff334732dcf125cdf72866c95da60a0688a3cb49fa12e9d33c730cea93345659a8f51ddae9))
(b 111
(b 98
(k 0x2cdeaa91527d9ca7aa8cff22224c7f7aa0645cff72a4a73159929fe93b8439ab241a320770328ce1464833f881a330549d1b3fdcad5)
(b 100
(k 0xe53742f1053a9fe5993ad524c7f992568fa6c8a91cd4a334e53aa3c38de26c8ea0918b5276137566889fe7f)
(k 0x1869d2ba1c67294514fe6089e70a4c3853a2a2c145ca9105989cb251251247d5293a73668fe8f)))
(b 105
(b 90
(k 0xa1a8ce10a4cd23266c348b14666bfc359ca66916ed)
(k 0x3fc8e8724c445fe70846d3a34b544f1c48d76846daaed6e99a1ba433f46328ce1294cd324769708b518fa338866ea324984328c871d8ff3248b374d69f))
(b 117
(b 98
(k 0x25c430ec532327aa4c3fd4a3eb84a4a86818fa12e6b6f9422b27ea06889ac7d7fa1a73)
(k 0x116528a61d8e63d8d65d966509bac11fc21d7e8da025d9ce6e8609c47f2fcbb2948d8e670976529fa5f9ced50ed59b747697))
(b 99
(k 0x871d4db33c7f9ca23d9aa53641c52e49acca904f4e9d27a9ba10f869fe939da9d294ad9bedb3251ec1)
(k 0xea9f10d3354635a324ba9454893a1e66a3cdd2a54a3a9fec13bc2351e3f84150e8f1fd46769ba77aec25ce2469164999a0e6713fd3eb3))))))))
(b 202
(b 186
(b 148
(k 0xeea30756094a56a1c8996e66a3cc31fa84a3211bbe8fcfa7984653afb91976a7)
(b 124
(k 0x28efd36c4b9173b6b643893a8cf337ea249a630539454d8671a7e30e8ea186195aed1daacb94a74c6b70f)
(b 100
(k 0x13b5b36cfd11a4e84eadcb12cdca649fa5abed310b77294e5a95a458f25fc6ca89fa1d4a546ce31be5bbec6596e7da2e84d6e3305)
(k 0x7704167aa3ab4fb768e6609faaa9be9720cb720a7d952799475464e6dac4a88f24ea0a1e6326da9c7db12a39b693a62a1ab2a889ea8e79a5cb113a82d45dae9))))
(b 192
(k 0xa78cc14ef0a7839ba59a2f0f0a7c1d17829de8791945ca71fcfd438a760a8c22d2ee93c429e4e609866696a789da80a32e1)
(b 180
(b 116
(k 0x237272fc9d2dc6f94e6596ea3142cd17a388ee4184693d47539425997b49d6e284dd2dd46f5)
(b 130
(k 0xed20a7acacb150cb728c7d9ba9ec8d0f0a56e9465b8ea186b5966692ddda14ec32fc75294b728d0f27)
(b 102
(k 0x21cdd1a4910dc5ad0e6296a76976599b27f1da9390ee112743b3421d768d9666ca4e24eb76ea8c97)
(k 0xfa6ea8ccd01ba7f49a8d6e7697ab325c1fc3738546105528fea33850ec49da6e85baf4a33b5eacb))))
(b 182
(b 156
(k 0x10132d3d27e84a1e7d93d939e672dac9ea4f4f)
(b 116
(k 0x3a45450fb9a865fa4ef53bd4936d1b076539d20a7a196f49479aae1)
(k 0x2a2f5959ae58b2286a86257595a4e5052b2d075139dd41fd46354fb25cdb45ccd7e9d22567ddad4f45deb610a37a99aa8a92dd)))
(k 0x1d3234ac2ddd3173b50f182b39be53a3637d3b13aaaa8653c8d09060a8ca7b0c9dc24ac57586a7ad66c94e599e3272eddb07159544fd1598b982b8bd6561475ebd4a33c6470d)))))
(b 160
(b 198
(k 0x1231fe48c6d134ac91b2c1ab3f95c2450cc18ea470f16bb3a864585ed9d82aa9da7489f7f9e21831d2944f94ab73b4ff2b5ab27)
(k 0x3a5751969faae21c9f2debd93d544fd5191a570d595030abd6686b6a469da1a95c6495856d8559294e107381aa2c338cff93814f557ddacff9d88bd0d134ad4f17535586a7d54a1d44e79fc755d))
(b 154
(b 192
(k 0xaea2e6ba8f05070ad4c3274d78bcfce7061c5e024e9ce7f9670f0e14e8c36b8e15b9ce7f92727)
(b 186
(k 0x2776927b0f3854951c25e227ea92b09ae2ddc273a8f3f1470ef0254a3a9ea0a49843e7a54bb449b84e73feb3270a1c3eb293a3a24f4353d475662351)
(k 0x22f0543c49e029da1ea1a5689c1c546020b130e86959ce5bd44549ce5b9635593a2f1127a70a86b089396ec1a48306a270962b0d0e224fd2b53d3b50c3064eb7ad33d585db1d)))
(b 148
(b 186
(b 181
(k 0x1e6c10dfa4ad2988f2c32dd511be7da2e9d16fb4aca9eaa27fc9cbb08f24d3127861a84ad2ed2ecd)
(k 0x153a8a630f4ecb733d615a56f0bf6b96e0fab76699f3f0ad3a84eadce77f952234b73fcd736ca95288cb5ce72dc931d58727))
(b 192
(k 0x31af15750f073c9d0f88d555147447a1e9383c6c38d3fd1727cc18dabb6511b8b98265a9e7fabb75)
(b 182
(k 0xa9a469dc3cfb0df45e7a9dc6c2a30760c9c20f6b76aa28888f2dce76085baa4ad29dab3f)
(b 180
(k 0x2767b1b1e2839da30ca52ddaa2baed524a521d4f27)
(k 0x1270ff37d4753e3613ac12dcff3c64e6b8a8a3660c8d2b53cfba4c1d172de91878b0c2de86959cea39ae52d564e77a2e8d8d54fcbd48d1743e7b11)))))
(b 130
(b 187
(k 0xbd2c4c15649e9fa8dac22ddcaa8c94f12eaa8a7ea1ab31d1be81a86a39e2aac44a388dcf4dd54ed273a56a1861c6ced50cdd2dea319)
(k 0xae8c0c055951e1eb79b68da9eb4a0b250fb86837e3b498db0282cacaaa1a169829cb5b5464aaca062a3115bd032fd058ecfc8ca3a4451d40cb4c660a9194f465015b51323281b9440ed2a8c76373d))
(b 186
(k 0x16949c25d31ad9014fea30551d5d147ae95225ea2c092bb4bec9888dd1ce74c6ba405594746090f310be4794f5d13180a7e8da8e73a5ea30f)
(k 0x81a571b4151343d1749c4ba4e6ea1eaec65550dda4a0eb0aeaa188cced494fd2b3fea31d11982a7e8baaeae9ba11754a3e36aaa4e30565196dd21d1b435555761f31)))))))))⟩⟩,
⟨⟨(b 103
(b 155
(b 184
(k 0x53ca42fa4cf907b9a6723e8be971077b98a87b84212755984eaf49731c8fa28c74993e1d5f2730cf628fa4e99218a3a994ab2f84ecacf9424534388a9c2a4bdd39212c527ce67f)
(b 178
(k 0x2b3534cd2358487a6e91a12e147c5a96284ab26385aace8a8f859b1d262135f5395f4dc8347d3d1f5513fce4369c28d966a893562539544c1458e10f78da6695d7d0b544ff31)
(k 0x2750f3253748d054242ce599c3398dc1d1f42cf9)))
(b 188
(b 119
(k 0x48d26f5254d3274872c48f38448d665292a6993a47a5c528be3990e4b91e7f)
(b 167
(k 0x53d8f2c47d4f53742453e468eb16ada1210976ce54951d1da1acc8a9068ea1ed30ea8e839e251b4449f305eb2b)
(b 173
(k 0xfab322a84a7c833d450de68fb1f1d14f26ab70f)
(k 0x99c44c94250f58c8aa729593e8fa3662d2b1fc4d87c8c2a32ba9a1e84ac64ea8627d153e50791abc04d3ce474758d1b4ce22267472460e8f962167434ce12cf))))
(b 67
(b 190
(k 0x23b054243167a84c44dd105a3a1f2311591a36938a9a761e1eb158fa6ef7222afa1e9392754d47b3882c454959d0f54d35a7869c750f4166e84c0468a7a88a3e7a9923e98258a130b)
(b 181
(k 0x2be1e9d1f4f712a3ea9480b4c1a9ee1e6a9ace832688f699c2cf)
(b 208
(k 0x8f1cc8b0f94f48339a729ba0298c54c13b455891c1d1d43d117b95e62876c8d1d80b8443d068f87f5a5593062a769f2083a791c7d23c91047678fa7f3e622f5)
(b 217
(k 0x23a91c14f7405373c4f94cd1f4250b43c6e9ee85a46809c29b88ebcd374cd0b2c59f15)
(b 226
(k 0x41c45014252147480a128791ee13dc5299e999ee9198e97123629a687a0282a450b036a0dea1a693908fa768368c6cf254751747d3b4a59c992294f733cc543dc27f)
(k 0x87b150b414f74dd0112e63a0a5a9c2cf))))))
(b 210
(b 82
(b 76
(k 0x1214e5490af68c3ccf3e5090d425deb0b1598aa3a7693e638b32f4c54e4c77a96b011492c88e0f552a02919f4470583ac046b11)
(k 0x7ac441f4d17a99e2fa0c1f21c2762278a0e7b84058e7d33d073918a7b9923e95e5293a6785ac04bd68b8413f357aa0e84896acccf59c9d34e02ed))
(b 94
(k 0x3aac495294d306a0d44d33cf718e7d324ea1d54e4496c6896239a3a13ac533cb11cc6a6d0c51aa442c4711f4ea708be5794eb3)
(k 0x2cea2d4d59485413e51d2728ea927cab3110a55e84450996d653e0d54ef508ea256a1654e488cee128a21a0e88a622b9f25390b3dd23404cf1cc1d5c2b32762a0dec7474d113abd29e5a8b)))
(b 221
(b 45
(k 0x829930111e59abc6495e85a4675244d31238393a48848d1d2353e0a69a12cf123498ea29d3a4890a6991ec5)
(b 82
(k 0x42cb3213451509f1d97a319a653a626388f3942417a592e95e528ce3a98a84b844f63a88a1683a12ed)
(k 0x68ce4e13b4b11159c97a70a426998e0e297588f547a13451ee3a9564f95e3851e62cc422d124b829accab27da22751e69a131d080ce4c133cc52c962a7)))
(k 0xb343c20b37678be9892a768d2d1126911829ca624994e589da70a56750e65e94e14e6d2752e5891ec5))))))
(b 130
(b 173
(b 156
(k 0xfaaf314bb21e528f553a3657962155a89fca72c53f115141f4bf4f9765396329)
(k 0x54413a8739caa6eda47f23a932bc27b1d24d27456d212287cd4c54fd3da4bd4b114a5594e5798a2747d2bc852956298c442be225d95653a8673a1258829dcebb8e8a7a9d8b29))
(b 159
(k 0x14e91b75393b5313e4384734e47d11ec95797e5e96225c832c44e61e84a9cff5dc7411ec52549f0ed4f9f41fceac95797e489620599ca9caf0ab8e83ec755b8d9d4c52457711)
(b 82
(b 176
(k 0x1014ed6d233dcf112b4e92b5295ebd3b41da9d5e92e4fa0a3e956648359cc6d325092127d4155e1398498ce14c4ab3b57735)
(k 0xed57c04a53c4bb47c3c5292ee6b09314f714a9c85dbc5237a95e3165264a6276c3d053e41517f9cd31aca922adc25d8960e780af50f4249f2fc84aeca59c884abd012ee531d))
(k 0xaf4552b294c529d2947c9ca3e76c140e6bd4e99253a6294c3c43d2b4e9928298b11095a45ee738ab57ca5204af4e99217a9d2ac95244b11626295e649231131c9cbb))))
(b 109
(b 82
(b 148
(b 110
(k 0x1d48b224a725442576919ee424e71f60267a4440922d1)
(b 194
(k 0x358e29d122a533ceb24c7f90a438ea4989612c953d85f0ec1b21c331ec21e1e68a3a889ac7538a5c8e83ae1f491ad1d389daab)
(k 0x7541cf124c872ac4760e87c8c1de0a91a3aaa9ea1ccab17d3921cd18abdc96a1e989614c5555662a95a7e3b4ab1ccd112c938e91d4ae5301)))
(b 156
(k 0x23687a3b0148d052ec82a3a15545a7d0f474d180cb50b09f88a3e8797684894ce5274452343ca1a531d34602252aaa7d0f49d4534413b739e8fa8fc7616f5)
(b 92
(k 0x63c544767ea1a160c585b1c5394bd467a4e9198a7b8398bea49dc7d10962ca487a19d6292739dc9542450e3a7d21e17210762f83ab1c3b17c63922398be338ba77a1863bd49541e4f39)
(b 76
(b 196
(k 0x9aa034909ad24ee17a5c8727cb507b21ce25e94a223356447d4f8ea0714f9f4755a8ec2890e888eac7)
(b 188
(k 0x91358beab31c7531418b091d9ba7aa6aaea5a18a3a8ec6ba283aa3a3b0c5389ae2a97159554d64d642ccaa2ae86b8aa5a9f)
(b 204
(k 0x2bd3a488711acd112c774b93555bd40b2c71c4351f52e1dd567c9a215e1b3c487204513ad7b21)
(k 0x11508abdc35aa8ee8f9354fa22919565a98e4751148cc59fbd44267e2c3153fd09446aa13e29c3d094456131cab3bc84eb))))
(k 0xf99fa8a1d8faf514e1d95721bca2a988aaa5a8ac4487358b52441d4becfa2aa2a5a1226284443e8e62b9d230d52b16642a70a51f5ea4387d53484a1cdd2054390a7ca729)))))
(b 110
(k 0x1eb4d25c5f4e41ac754bbb45323a474bd0fa9f7a9f21f47514c8eab268a24c709f949ae2a730a29dd4a5148b046974492a57888bdd074a4e748d1d539a2e1)
(b 75
(b 173
(k 0x679567394f2108ec8516087214ba3f293b425cd64597a4fa3a53945475232f450e3b3576bd531)
(b 194
(k 0x1074451d4851512e0814b9562f4ea227c89f25d452f48b3e55e253153e4d1524bd474ed359cc4591d17d311d627a22838c51a4a53acbe6b4b97ae1)
(k 0x23b214a62a57a5a73404ed4e44765288a2a0d2ab06b96a7ce6f541c405ce0d69f44435a9294c54e683923405da788ab405071a56297)))
(k 0x11d4552658c849f3b42f5da4f86eca52d45526f5))))
(b 121
(b 82
(b 148
(k 0x11152a0c8b1ee3a90295224445ce7ba02448b232a9c9d01c54b4741a0210952a0c9d1c52b8e9eeab)
(b 196
(k 0x84aec9f404eb204ed31c4594e248e24b8259069741d1e33abc0e67d4b9021071d4851e5394ab5)
(k 0x9aca44a5565f94e5dbb50b08355a6213e734b51d43d2b041d3d563e96ab098f5194c5409d8791eab29cbb3dc559ccd114e925293e5a91d2acc727c42d094fa1e5d94e5321)))
(b 110
(k 0x27c23ce64f83e5829523cb6f54fd210da8094e4494a14e4f47b841c28f368b690a720e23f8a93e8b106112c120deaba823cea6d9c9da9080fa493ace67e97)
(b 159
(k 0x8b5392a4baec0838aaaca7a892ea52fc1eb234e5169fabc9f)
(k 0x972ac8113a4b91eaf0529cd2716c8b25c9d3ad5623c29cda8b3444b5fe83a0a97579c4bb27c94891d45297aa2a23cc729c23cc694a5c9f16c47b065b0b))))
(b 115
(b 82
(b 97
(k 0x10567c750f4a5394ac3d6aa9cc044fbac22c757b9fe75a1e2731d455311dceb80a0e94d0c418e6768caa19269494920ceda9a0b0b)
(b 101
(k 0x13e269952b4e4a99e6859f423d2e76a1629aec20c96499db0520af7)
(k 0x2451f391cc7d3b405d3ece506489a2299da95041944fa7b915224eb2049103ec8692f76983e90c835daac416027b8484a6734e4833b59e474eb405a69f)))
(b 110
(k 0x27c34ce29ca2d05484e11114a5ea2555122c9f8aa0e7ca425b22a176951f4ea87a566893e7bc6c42de61e91291)
(b 159
(k 0xab11b48aed3b2549342c9f1391ad1d5d8fa82926a5)
(k 0x4ec144ad56499154f92f012a651ce182a943d5124890a4aa0a3a83e9ad530f4654154a129878928ebd4b392a8f9da98c6c9141459c73909ea60a2294cb53b0b))))
(b 82
(b 114
(k 0x20a88c8c628bb0133cf720a80896c051187a0e33d277b880d0d0f4458b6b1e28aa0e9a9fe4d51b41d15808914ace7485531f62355143879fe7ba0eeb)
(k 0x47aecab09639a7293aaa6288ea0a9768abceb))
(k 0x10fa8a0c9325cab2443154e38887cb4958e248c04ff41d1b5ec9cbb))))))),
(b 178
(b 108
(b 92
k0
(b 86
(k 0xa71bd2754450a8a9c8f349c4f539fe37b34673a43ccca3888e74ae42ccf15461a37a2eb4a4ea18b31bcf31f4f151972e5)
(k 0x79906a713ce907cd528c3719c4718c04ba2c94939e71146d490dd46a0a06608086bb79a8d5130ccd079ad49688a9e726f)))
(b 102
(b 180
(b 86
(b 99
(k 0x1fc965f1eca3125b8a82aca7243)
(k 0xa3c6c1d3cd334bd4356d3b05346b24df30c66ae251cfb4050fa48bed6c611c481405773eea628f234cd0f7987f334911c4669721592216b0ece5f08da9834bec6d206ce1e81db0d4b7996727))
(b 66
(k 0x2725d92c5d2d427204384b6468562eaa2142a930d727b2c2708269c8862c2f138c5d10d9a93)
(k 0x48ce32f40a566b047e1b9aa4697a355ba831422e4f3172c31f96a4697a7b2029186e3d8b6167b5c8c695c5531c5ba2ceb32d4f33243c49753286727f)))
(b 117
(k 0xc117cf6e121c5303cd027a90c4f16d0e81876cd31270827a1c3b48c81669ba93)
(b 99
(k 0x2a4c12e470a624191aa495260a067fc9c4e4fe92892a045d51982f300fcdaa54182997d310aca310d0ecd)
(k 0x3ed67432d41ed463fc9c0ecbe1f89693b347a8fe5aa727088748c7f444d99393149d4746d394ed9b4f1513f85643972608b63d8860c2d720c71244eb4c5e64982fa4461294c11c4eb1be75a1d9a7d))))
(b 100
(b 54
(b 86
(k 0x92b95110ec29f113fd248baa266a4e798f652d841659a22f5b37dca206861bd3d7996b1746f93cc42ccfe9e9929394319)
(k 0x3c44b15c5d204931ecb518cd503d250e32ec4b98ad2a89aea488b9021949e2229e6bd0c509aef3334e50f35d90254d86726f))
(b 84
(k 0x3a9ba59284b51f41b821c941b3e839175426f)
(k 0x8a6f09ea4eb33f90e6a99a0fa6aa1c0eb6b599fe323b05093d3d49d430792196650c650e091989f511075acb1293a84de45c7d0811e8b23aacc6f1663aa84fe53)))
(b 92
(b 180
(k 0x3c4b92ccc114c599c2218b62797260af454878aa47d798cd718ca46850e1e93a9e812a4086590d50230953470a95cbed665f)
(b 117
(k 0x1663eb34c114c670ba20582239e20b2cd3ec21d9a0845d809e293a05235997cd7)
(k 0x2cc3f9e6549ca022ab4b36697c17d9ae50dcaca62729c21ba9292c9e9e4730453c9d3f8ce549c216156966a197d9a59172a188b984df3ad9a495e6388c67d)))
(b 84
(k 0x7896aa52f4c10d43554a6097b3d3340576aa95725e9224e96b1907f6f92254a2e5e9824e9f45296a668fe3a8de6089ea1)
(b 86
(k 0x4354942e11f4e5152508b6298f719047528218fab330c3b18c1ab19218c66f91d5248ae430c262c32194d512e51903d46cf34c5862c9c65f2f5520a698b34e12f542c1)
(k 0x15a054230c24a85522397c279ae23a4a378e1334beb50c660af40ed9a6b8c603b6b8faa51663a8721426d4654a549122e9224694d721649d1192fa72a11f57a7f)))))))
(b 154
(b 179
(k 0xa7a8658a7a6ca62a91265c982919ea5da62c316d44672aaa825164a1f4e38e8e120e62b511d76a8a7aa8e93a46a0a8628afd385619288f24d0148e6299b34a9a8aa0a62888a12c68eada66f3)
(b 176
(k 0x14344d6753d2317760c3c4064a98d1d330b93ccb1549b2999cf27)
(b 182
(k 0x1ff2319a599626097691c3c89bec3fe7a769e692a92b09cf2711359a66a19e6126bf7f9aa24c8f2858301)
(b 177
(k 0x2c5074f4f52e493535593b43edea589c29ccb42e6c259cc419b2f50879a5e875f89d75861a87597d89eae4f354d515352f3364e14bacc9d4336460927392ec1854a50b368f25)
(k 0x1e7333042cd62a08936093d7fc9c305077e8a7bb65a08f66a7a79d6527153aca8a66bb4d792810ee766c94ff989eb0f)))))
(b 160
(b 179
(b 180
(k 0x56443a874b5bcf148c78a9ab7a8ea59bb27043a234f5e9bb2d111a78a7d75aa7291e8ea9a6e8bd2e4e52d6cb39050adf4b24f4759e2610f395958938d23a7927a1ab745)
(b 117
(k 0x1fc8f3049d2d4175829c9faa71036e8be93)
(b 201
(k 0x23d0d24f1d0bda791e72a4e5aa3ab2ce545)
(k 0xa10a15e8be9188e47d3c7d1398ea9a86a9223d6da2ad447a7e1fe8f969429197ba29bacd0ff96aaaa0a3a9cb945091ea29fe2f5a518d3940d1d44523a7a9327))))
(b 187
(b 219
(k 0x182e753d111395eaaaa2a7af11ce4093a56b54819cebb9f6808f121ca344502b3)
(k 0x2cc516329ec4c3067a6ad3cacbfc81a32888a3c3d1b4469e20291c6dff49143889ce8d8633c54748e267f83feb31351d1d3f5019e9bb3f))
(b 163
(k 0xc32829cc6d0144c9cc8d4343d510a9b68fe919cea1cb4e50b3aee7696a466aa5e72c74518a7cbd4348c24d6653ce57a29e7f48d5b1f5432cd2da28a72a5ab19)
(b 203
(k 0x29d1f0d4f52d12381945504a7334c150e1a6acbc284a75ac7d3057a59e8a6e9430538f7395e9bb0f46d2d48d6629eb3cbdab19)
(b 191
(k 0x21ae353b9d4f08aaea827890da781ea05fea114a509b2809c6bf040b9d4e6a97e2077b544f150853b54c12846153e3367)
(k 0x9ec6c3f94e3497f1d4ed23246a4a7a53d3b8c9ff77091a9377ada860a1a8d031d087d0d028d9aa91c66cf01))))))
(b 148
(b 180
(b 130
(k 0x8baa43ca8c16cf25188641a964ea72a7)
(b 186
(k 0x444beb91268f28e4786e968418fc9e888be28abb5f561446baa7)
(k 0x16f4ecb641a9ca319c11f3921e2e1f6b3a2e27a1c3f3ccbb3654f45444b30775c8f6479665184993c9d4e4cd3654f0710643966498a69d83fa0cb921c13d3a937887daec4b486872045f24d4ebd)))
(b 176
(k 0xaeacf331fe89a86b3c04619fe98a4a11ebfa1c3c37d525098653cfc4f56aa191e989aa92c5c4950e3fa364797e8b9aa13d8baf48f9cbcc285e283a4a51aaa1e67f17d0723d4e2c2a329dab27)
(b 170
(k 0x78c4ca73fd331674ea9e5489cc4d9a7fc6c30686a0a66a79f6a8c7450d4e548a766c94619fe80a4a5389ece54144cff495e327)
(b 182
(k 0x479fa7545c7f35445d6a0b68f1fd4e51aec4ccfa2f9666a98301)
(b 186
(k 0x24efd334272a7438e63d8be3b90651972498d94b414ea12791f27274fb78c4c478a9a3ca1539465c9262fa366b9cf0f11ea1853bc5e6126f1669762397317)
(b 164
(k 0x24ebd29ea28f359d2798a8f1b07f29ec29e85390ebd98c4c98a7a2f821a1c63284f35e9ab17)
(k 0x1270a149d7aa2c4c23de69c8fea2c5c26317939861832730e2666829f5347c3c5e91e938cd49ea7130a953d7a66c5ddb2d)))))))
(b 163
(b 130
(k 0x1530344d25475513948b9caa0a9251a3a246a781963272fc1fc872a5725e96247821d867948d4e2cc52d5d729e51b1fd4719)
(b 112
(k 0x19c7f0878c8ff2d494dd0e592a0e142772f4598964394e7f8c9bb45186539523188e3392528517294a72f817d26c328c83285ba10ea929d7a40d433c48396653c64ff39)
(k 0x18c7947c64fd5547f045dcb25434de47a0e3f87d49cb323c87305071e6334537411772953254351339cde0c7272a4e547892c9dba22e59c64fd375553c4ff39)))
(b 175
(b 124
(b 202
(b 180
(k 0x60b9c7b13379a2e24af35cca556cbba39853b0b345d46dd)
(b 153
(k 0x588de47906a4a4f2512550a4f3959ca39425994e93cc4eb)
(k 0xa74951749c1bc8753926c320c2e4ee1027f21d4ea110d4e582539ca0a6e592a3a29f4759d5b3cd3349dda8f053ce4de47a2e24ea751ca3ab651cde47b94a1a8eadce64ab1)))
(b 186
(k 0x14758b94a75a4936053109e538b94e53129cbe6e8de262ed47d743794e1d88e6e841b94a714d1f2d)
(k 0x304ae6396bb486cc4935244393b1d46160c64262a72c5fa73a3a86d546094e78a3aae82f9fc672668f03b3fa9cb19cc1c21a8f60a2e8e860a73654cc60cb54d54632dd)))
(b 112
(k 0xeea290e72853ce4a12fcd90509dc7b8cd74bf25131938be2c4ce53c1d2d09cbcce573b7424d665394221c7b24d458caf414f457ea227897e1e2a130ce729e72272b329e327f)
(b 196
(k 0x10e1f8cb7431a3ce52d447050d74a92c6aab291e839ba08bbc5b2f32d4e5a29bc465ba788de23241204a1538c27f)
(k 0xde47b95191fc478fe8bc9cdd1fa79a2e509ce788a1c5ca14e9253c52729d190adecdca8cc5db345))))
(k 0x8ca8ca908cbcd464697a464c353ce4b11392e4b1465525299c395be75aa246a329d1194698679afc51d1a274a529c8d51cb2489e606979905033ad17245522c4a33cca718d023ac8d204b33fdcf27)))))))⟩,
⟨(b 99
(b 125
(b 178
(k 0x9f22d2507b53916c91d40eacd4996a538c9134753fadcb10f55e94e669164b847cea97589f43856e5e94e9c854b3497384bd98829e739747e3225d41465392a56287)
(b 154
(k 0x45e2296c4cff3b53316e43a23310bf7999a619925aa6725)
(k 0x92a36731f46192e3f94f2d41c1ce0e2a2b12d47b24e4acd2f40ff1d4352d4e5194f83fc62459cd7a64bd43fe0e498b73fc4522cb31d47d4f90e2272d4c43b4873ec657a10ebf30c8b24cb33364ae1)))
(b 77
(b 81
(k 0x26715beadd0d79b64a932ce753d230f5277062ea366dc7c4e4a2fb0e94556e7a9f68d9b74711f2e9fe4e97e3fdb701)
(b 116
(k 0x4eaddd2869ae7a8e6870e29728d070571eca62f92e39aa42fa1a4e8e6930f539a2abd)
(k 0x4551b434d71cc9724d0139c30ce6588ca4e96a5c85f27c7f2f56eff0246bd7a9cc65619ae7393a58b2c19aff4397a768fe2f926388bd04f589268c9ea7093e5ea1ce917c4393e5e9fd6eb3)))
(b 89
(b 181
(k 0x17a619726f906768be8b324b52dc2e87b5b8c22f8bd43a9c1cd7a5196acb083a9cbd3d85e9ace63bb047d)
(k 0x3faa6b71cd1121ce33a423edb5c8b929cb71f4c18a9c2d73645eaa266a1e22e5a51d2321c5cb8e2b0d06194e9ea387365a3281a3e29c5f2f47347c77608faf5))
(b 65
(b 117
(k 0x38d26448d62f5166bb049f2dc1ea8b5e8be4b9cca89ea4584eb362a1cf5b7492e87)
(b 109
(k 0x9f24c731013e96e39aa4cd05e098a8c5eb715c9d8a97a4f9ea873a4b5)
(k 0x1ea9dc7ca90b721cbd53996399d24b9161ec8725ce924c46dc27aaf5829d09ca4ea72893e5c87b21ca325e3212e65549d2c9)))
(b 59
(b 80
(b 117
(k 0x27636e1334c11ccdb35d2d0455b93b150734fa2af5)
(k 0x15238b8c4d08a9d1ccdb0f46d1f44552e4e8fa5b9d23f994bd04f9f4a75b97ad907f5b8e61c8fa21d9a0cb015489d35c7d0733fbd44e4fee73a4e2b3))
(k 0xfa7109d3892216739494fa08ce6930b7369b69f324749464e8fe399860a960b0c2a47a229b27492573acce287))
(k 0x49acc3053a49994870fe4b9725b982518b574864a8cb91fcbd17c9f2d421f89619fe809e6c18a914324ca1827b4e8da0faf521c9d6c8c10e28744586c5))))))
(b 111
(b 98
(b 81
(b 59
(k 0x39b3cd52355108fc55391cd1b599b27fb942e5b270bcc2664f2e9c26aa8ec3)
(k 0x33d11114690a92ec043f986228d2418f23f0c22cca930c453491a2347915275854a8d96b320cba8705d32e12759227d91a75))
(b 77
(b 123
(k 0x1ead739c39d07392a4930536ac64b1)
(k 0x61afd09212385153a43a50ec34b64a613ac3d9d63086262a7a9d6a3858a328724e4e7094454984a62f87f30d7eb3044587592983948e512a506588a0c25594e42314761afd113ee32d5))
(b 89
(k 0x7a91d1b29cd527a028c148f2743ceb8c82882253124eb0d4bf84acc0c4ce538299cd196a9f6c3)
(k 0x3ecbae305148952453546d02895253224ff1523fa9cbad902e9fd4e6aa743f9520618aa24448fe6a9b4798c962cf0ba3693a3cacc3f90e3087ac5d220516a9525d3fc288d24527512c3))))
(b 100
(b 130
(k 0x2b287395155a4166a98a8fe4e89d8da4f390388f47d5997643c7149ce73eceb19)
(b 82
(k 0x2ce5a3ac3cc91f416687238ea0758894d3984864a1e32166871d4fb15)
(k 0x2747d2e424d532d07d5d94e3d9260a2d9274bb114750ba228a27d07dac8a6239ea08eb3988c91d6324f4396b1507d7295210f2d4e429d523e8cf153d632dd)))
(b 102
(b 130
(k 0x30cbb1f51920c4e5daaa9eaa09060faa930c9d1e4718ca1c24aed618638ca9e88aaa8d)
(b 148
(k 0x21238c442347196a7298af51d07d464e74391a4997725043c65666c9762cc5d1ecfa4893a0fe8d2458715)
(b 112
(k 0x2a4c12a296a725e9ea6e8b13344c59a58b0c389923d8c917d9e71c662a8708a8e28727a726e9ae889c68d)
(k 0xc3064d9e726eb1ac4c65111f50f0a9439262f8fe0fb312628cccc8cc3e2acd03f992c38a9baf5))))
(b 92
(b 109
(k 0x1de1ecd4e4bd1fc1cd7a3b8ce3fbd4438fe3a9da7aa3a80b8419c875c8fe6682eaa47d1fc8d2f9631502fcc4f5669da9c8fee9)
(k 0xe1374b1053618ea679623ec54bd3a47f23411932af4876588a3b9d21ccfa608ce9d))
(b 97
(k 0x399d43a86a5d9ce3ea0c1f63223a1cc12d4e91dcc3334354eeb1)
(b 103
(b 86
(b 178
(k 0xe3310ecbd4644720c24a5f20d9e6c91a1c4424be23c653d599190ec3d20c150e48d114fa60ae4494ea8c9111f438acd72b1)
(k 0x33c9eb907c5f5d539384464e196af467554dd1fc10f61c458207182ae632d5))
(k 0x235aa39af44e62a5a9fc3f97a5c8fa8330cb1))
(k 0x10f)))))))
(b 117
(b 97
(b 75
(k 0x53a443725c9314455196469666aa2273049bc46e4594e5d9a47d1273ec394fceb2e891bed1a1d2e72a4a222d76c1)
(b 147
(k 0x144fa971cc79244694cc438fb152228db84194a23e843aa4d28a8f2d5)
(b 123
(k 0x4494487244210e4bf17e448f63294e8d0a73d916499120fea7439747d)
(k 0x4c5d6a726889bacfa22c384a248a9cd52fcb1b384409a6719522348621d66529c871f4a34f18228a1a4897e7d85ec3cb525dda24e5145dfe89))))
(b 103
(b 125
(k 0x12734bcc1862a39a24fb24414e92a87154392271)
(k 0x1743adda6f8e67d4c4658ba759be651124992266875304ed45838ae47319d0f0d1121cc8727c910ea89338fe5384b8eca73d82fa5c9332d091fc60a3276a24badd))
(b 102
(k 0x374f53ca1c9719e458e2599f49f24c759f66f99607dae4ba7d3261a6088c8e2fb2329caab094b4cb7a83f92f15272b9232819d67db55ba8d07187a4ab793e195ce6e899a9e38914e767a3691)
(b 98
(b 81
(k 0x2ea4cf510d338ba731d6488a27d996d73fc22b0d46dd67fa5e7d9be491e6cf)
(k 0xe6ff17c69124438ee348511437aa1a6b124e6236bf1a4be8d04517e2e679be8682fbd59645a44354c91d87f8ecd74392217e45174691d4be89))
(b 94
(k 0x1c52315224733b51954ce733c6b07192a2a6a99e39892b3c651ccd7454713eac4dd0ea3b8d6328922e828c24fa234751944539c5144893b5c651f4871cce2b3)
(k 0x399dc238ee33a248710d849967d07d348eb2fd125f1391e49145526668ce748e6b12ecb5))))))
(b 123
(b 109
(b 81
(k 0x5d6691a1ea4ca905f9fc71a5a5c8b10e3491a2ea8c212a386880974752363ea18be9f)
(b 86
(k 0x21ab11ad09274dd4648a93a0713aac4114246b27603431ca8c8e2e7)
(k 0x8ca9c890a73b63280a1a9e8e27f9a46b2c4e708d5396a4f8d6738465af1539d2e45b244246b4693a389160f535a353e6696a5496273)))
(b 97
(k 0xbf035afd4f468fa249531b18258bfc52e326095258994305760e6651c4289f57a46d6275)
(k 0x7a9c63aad44662aa91447d08939d4e588fa4883c9fcd5195466eaec0a76bc56324f8e635a126e9521ac43d76a72f4a98d8fa8d)))
(b 108
(b 81
(k 0x10541c9f19cef555752f46d93e36d2e7393a51cb4236973ab342324fae4a3194cd5998a5d9ae28d3a071a99e69727d9f152a66d9e654b546d9264f93ae9)
(k 0xa9609d48303aaa5726692e5f9765e9d226a1c9f24c3051339d2e41a7422ab5329764e9be73a4439d726a9ae0cec11cd3a1e7152a4733a4ed3559e89))
(b 102
(b 81
(k 0x194ba8da349d144cf07aa125d6c9ce4e9fe37c913ed9ec508766952469ce22b1347ce217471234d73d419a498c91a9c94612b3030a35172486a679ce6fa86798f33d4e733ce2bb)
(b 153
(k 0x1aa4e8d2629768719479374c11847193a5a98a5d81fd0f0f599b267a241956a628e2719b22f59e91)
(b 171
(k 0x17621c5735d667f9b2489c42cdae6e9aa969fe6c84650eb33fcd936dea8922a62952809ea599ba6c864d2d013757665)
(k 0x122f337c1ea875993a0e2b33640d522cf0f55999e3886b13448455c6c92ec07143c55525db3cd97985aa74bb6fc64ff))))
(b 114
(b 97
(k 0x1c32d194df4c5390d2609c43fd7e0cb1b6f86091ce33d0e3191274596a6ab9c5f9fe38828c5c75244bf8f9ce7d)
(k 0x4657e89147469d6899ce7f9f40a309314913ea7cdf1c4bb2d410680ce4ed84a328d9ba0e2d946c913ac5cb75013e9bea9))
(k 0x5d992a32746d99e4692e5f96a4e98212e8d464e71d4b5599768905da347725d255199e439224f98a4e9827d)))))))),
(b 133
(b 179
(b 180
(b 82
(k 0x17a3454d2156e2fa1e549677f02fa9d8a689765e966a11335b6c294a92c484ecc6d1a2b0a39c9d44d3b4fc6158d0fa6ad417b2baea9a9a85adb55d44d6f11)
(k 0x24c852ecb30812f5226297659a9cd12a4b511329d5d445632229d5b9665496aa3))
(b 110
(b 100
(k 0x7361d1556c7d2a41f4e6429527f)
(k 0x88a6a949fc4591113350d3b8aa9a9ad65455e4255a25da2254ca4fe832b25093e549664889da0d13185320bd59942e7089becfea1add5e1a2711dc8f1f4524feb72853a73))
(b 103
(k 0x18e932f4c52ed132bc44d26b31115ea6a1a2c714c8717c73949267f1768996e4995ea3)
(b 159
(k 0x9dda5294458aa71cc9f28c20ca32788358ca34cd3b524fe2773334d431471349adc4ec855393b51922bb)
(k 0xc72eca72bc2fadcbd073b154ea19a6598b32dd3a524a3578c716e2ed8eaa967292f541584284e6ab8be87a66b0d64314b7539265797a59d24ff35)))))
(b 185
(b 180
(b 111
(k 0x28f8f2f49327c672a4b52cc4564242a9a88a66648d1446ba54a8c5355d17cd17da668885ad14859f9667f)
(k 0x15ebd44c2d5a29539c44d8a5799e449765a992a70916297a5ab4cae9227da366885f2a4bb2f4d12d4af3f966a1))
(b 194
(k 0x3fa84ff3ed295251b038b14c72f4a63aa365b95e46d45a485bd5d4531c2dd466390639d64bd087a8d6e5ed24ff09)
(b 110
(k 0x7f050b45465392a5b9222f845642d14fd4512b8aa7e7f39d6428d153f92a488be68a86458a134c5062ab739d2414f47888b73fa86a28a29227328c12b858aada849fda329)
(k 0x2457a8d122bb1498aadcc917a345293f8c6af0e644473a49664f926638c724484adab32131b9494f424b724c5b5427511a8915794a1250c4c38abd46a9))))
(b 176
(b 100
(k 0x1139da665a94e4e952b73241528750a12a3843a85093f8a12a54e2853abb099c656e63a264a95261d191fca944d4ec50e75ba269591a5a952af)
(b 102
(k 0x628a67f635350c53f98cb50a98a96a458c52a53527899b14bb2a4b73fa0c20c9e4ad1f44d334dcbb3fb1b19)
(b 114
(k 0x710cc9f09d8d83fabcf35449f2a6b29aad2732ecc521c113389fd095292a4f83fb15574e8a9c7d3d4251312a4e92254cad5e83)
(k 0xff199a98a57952b70cf4f94ac734c8b2ec2de762d841aeccf244c7254fe69916b5))))
(b 182
(k 0xb56885ead4a9254a12deb279a6ab49cca716e6297a9318cbb0bba69a2d38a62a713b08a1adc79aa713344ffbca8c9d9f668a1ea39ba99ac319)
(k 0x46d76a93fc712353b0266bb3fa9cbd84926147592f61f3505dd9d0f51e768fa568da5319)))))
(b 121
(b 100
(b 185
(b 126
(k 0x22aafada79d652753419d527996a8aca45256e44aba4a8e257a3f19)
(k 0x11579a331d14993aba9aa3e425e70f13a4c9593cd3557549465123eca93a97569d494a51957cac3cca15393a57a127f96e29d2ac5))
(b 167
(k 0x9bacd52aea669ea765aaa7135253511d49f0eff2529389499d754f55d56552546332b)
(b 182
(k 0x68a4f2f19c4ed43bcc84a91518fadb2b0996897688ac255af3530a8a9e5652bcd350c55b9a6959a253a3f19)
(k 0x2a58b294852f16d4be2719041ad5fe79a4e8ca664fa260e2a532ca129c25283538c4aa4f35658e8c996af9584ed7ed3056ea683388c64692aa73fd8b11))))
(b 163
(b 182
(k 0xd135ab2bc9cca718c4f8f3539569aa0c29de65aa6ac1079a9c9f19)
(k 0x1453993e6098a9081cda315a4af3230a7628a29e65aa86b6c8cdd95844a0254ad49d2ac6721c9f68ca4344a79585794f2b2cc8927ca12de4719))
(b 109
(k 0x712d4774748729cc527c6593e5498e4490e0579132968c8d1d27d6a730eac1032e4667558c5538d64495e5a98319)
(b 208
(k 0x3149f11256a4a6a4fa3a689cc430b55a4a78e827a7cb50dc5b095bcd5d27a9e22831568e93e44da25398a44c5b6571149d1f535072912b19cda9d86e12762a9c9f4ecb52d9a319)
(k 0x1e693c8c3164614f49304b595a7b1122b1d4844c9125f91a6598a5097652982233231c48b4a49f15b93b154e106b710694ad493a6a80a22ae9e6a72ac3166e6597e67a7680c64b763)))))
(b 129
(b 100
(b 119
(k 0x11d45d2123444e529a95b1d50f99bcc87a3a88a428ba269592a99831d6cff2554f2709d9d5515753f484c29585362f2b0dd3a94288cee1e4a8479d48e9fcd142c6452a664392653a22a9)
(b 175
(b 179
(k 0x90c9c56643434ac2ce2a5f977490b7338ff352caa6abb19)
(k 0x1474f43fe8ea5cd52146d434ad271325ba323f9425996a5f91a2fca15dcec2bb114f6f22bb3d50c7f4ac33cd6b2153210a5c3ad4934d6932314993a4695a7a8e8a4d45113066a2cb3b4ae3301))
(b 182
(k 0x1854313d514d45396a5e5012ccbb3f9f41fe666708560a42930999d94a28e5b93cbb344b51a2ab9fd0a339173043eceabb2fd2399c640b3809fda2528ce5f976a9)
(b 126
(k 0x2af598a966992a4dd0fe548a92d642167134ee3207f90ad53b184b30b544c64f32a53317292ac9272a6522fc612a63301)
(k 0x14f171195b97e5480e24f8cadcbb2a622276992eca946c528ea5d91b2348d1c2a62229582468fe6596a5f84650a752a6032b)))))
(b 103
(b 92
(k 0x45d232cc52c3d014ad130cf1d095b1cbec5)
(b 82
(k 0x45d230baad63a9a9ba9ea268314c17a738b88d20e466ed2448e9a8e9a2809422468ba02d15ac642fa3a62845cbf4d41880a468331da329)
(k 0x22f4b33c406524699f2b0b355a928c96b2301ce570133ea21a32b33df62ac83465298da7462a523188688a3a4584393cc533d06a7)))
(b 109
(b 82
(k 0x3462f2924cdd44d012463aaf68e8b2339a2852328ba526ea6aaaa3b2113b44e330f0bd488ea80959117a2ca5a273)
(k 0x94b455673304751a26094e19e1e42c64919172468b93250a427368a3a87a32b5))
(k 0x232832644ed4279b04c713a50a4c8b1068ba3280a3aab1268ea322531747487a3b1920283559fc4193209d689cd1907f5592a838097613a852551943d1b33e2eb5))))
(b 125
(b 103
(b 111
(k 0x7380d0c46ce64751741a228cccc930838ea52a4afe539260fe9f20c910baa0cfe489668ca24a49228c966a19d4464ea26a4e8f23)
(k 0x734fc44954651b4cc1155aacd124f8fe4a884c8d4347d174653346d06d124c20e46b4926244ab24c4ac9191a368316a419ce52c70cb62a3aa9a86123295251920d1d9181fcbe43ca48d20e56a7))
(b 109
(b 76
(k 0x911353faa293a7c9305927eb2bd05acace748b1c0ed3e93adc48e2aa4a4e809272ac8d5b48731c0e37b3fa2ab554652d1)
(k 0x1a2ab10c8727cb50659a32131ca63596a558667f08553a424f853b9ccb3454317d1f3fc6410ab791a3684a568f9fea1a3a93))
(k 0x5ab2c10e915e9430b788ccd3f191335b89e7f93a8090e889562564f1193fccd435ea0c4cd6e11b2b3cd7a6887132cb73cd3e27c8920c4f922b709d8eb456a7308d5e9fea1899a7d6e93)))
(b 119
(b 153
(k 0x87a9d2924cc126a99a428791a242b743e3229d193ccb71c55748443d765b966529fe224a9a2a3)
(k 0x2956e5092aa329c94926a889badd0f255458c8519c4953049354acc29e5246a4e6089097643d4a429427f0a74e8ce49a34951c546ff))
(b 103
k0
(b 153
(k 0xa543cc13451915943e3a8cc8c5393e5788d2949d0febb87c4488a1e93a3224f1143d3546646b3)
(k 0x2dd470f474c13cc46a465f8a35d92a3aa02938a9abc4766a42b1a90a4f232ed660e75308ed64e693a527f34454e6a8d18cc12ed3aff))))))))⟩⟩⟩,
⟨⟨⟨(b 121
(b 100
(b 201
(k 0x48d315250162447602fd1d680a2a8ea3f2918a409137584ab4d7e9d0fd628a5c4dd65d894bed37424f59185bca4fd4c505809d4809fa9090298a528f91a89)
(b 194
(k 0xe74752548d5b0b752646f547ceb44c2476fbcac2b4a3a1cceb1fd0f476b25dc844952126cfb58cc14ce272926680a7695952ad95e97a3e44d012252f12ba9a766cabede12fa5b9d5b4cd0947d7711)
(b 159
(k 0x21ef754c98c8d2f15e8aa3a99ca44ae7e5da5ea594a26ef73a98a16f1544d4b39d5f11)
(b 110
(k 0x88ca5232acf512991a0211a927aa236f0fe4a52114c8968a22119060eaeb4752344408e0291a248369894c0523495055bd643f996bb)
(k 0xfe6505148d1132abca53046266288a2684aec2673788a3a97a027ea0a2267f56c1fd8e80a5298cacd3296bea9)))))
(b 116
(k 0x4e9c4cb0a57a9a61e64f5092a4ea0c2866a870a19aa92a09fa94976a196a8f2229b)
(b 164
(b 110
(k 0x9f26c9d0b72553e5b2ec8f0b0b1e42a8a8aa6a3a949fc48e4a8ea2232cb72249d48eb22427f2768673)
(k 0x9d405235b9965094a598bf14c7f20c735495e9f2423fca1af8865d83fe030f4851117657c7d2ba88712ec1d58a449025d9d64eade869b))
(b 188
(b 96
(k 0x15eb70a89956e298567f44521091c4ede1d4a10a2af2a489294ca0eab748e86730eb4556e62a3a4096a226b7264b58083fa84815da2243)
(b 110
(k 0x1dc6b3442d844b44fe532dcab23c10da2888465da0c5b9961a6eb08d0132d11b787f32cd134c8927523ac8b74068673)
(k 0x1ac831cc89a46f32a453404418960769920ce643880afca67f05bc4c9532d1a508959cd520d7237987fa0ccb1ac39906a123cfeab)))
(b 84
(k 0x11d27cb531d015a417d5615e9bb48ff315245b956469529992a0e621aad8e69a92b484c96e9194a5d8b64a9a7595a93711)
(k 0x2de22a183cd6e3b14c6b31c2dcf5468fe359428892a2984e99c7f63aac2255b919d665a3a5ba821c4b72249d4dcd332e22b5ac93673))))))
(b 133
(b 108
(b 176
(k 0xe7274185e65aa4299adc27d124eb3c5a8245ee7549d1724eaf5b8712d4f36791a731234cd6e0ea99add239ba5295a268d86749d3a8b95ea9)
(b 188
(k 0x26c3fdd624ab5919365d83469323a1c54e716e4895293c6d1f153133cc9395219d360b542b9d2357976099398b6b526d3b17)
(k 0x1cc93a8a8da668fc9439a668dc75510448eb537ba129d884d7dfa0e7095c57549d79345a10a2ade12fd52421c738496f59918ce9ce3a21c9b2a65da26af09bd65455aa4e4da762f21)))
(b 111
(b 92
(b 179
(k 0x5a58f350d19ac852521c9b04ca7686919ce28de64da4f31146147794c53744cfe48d13548a1c9c56547137984cdad691753548d3729)
(k 0x3fcf744c994d51f46d09242a4a2a92ae293936bca820a389d7d4994a6323))
(b 100
(b 103
(k 0x875dccc4464ef746c49c3637c8c28e515290e40a244dd5f7ba868994344d374264675)
(k 0x15e7312388a261027f8b9ee8510ec38389fc75275433ccf7399452112944531484e2242949cd363f99c5a8511d4bb21c9955cfe909127d))
(b 164
(k 0x93cccfe2671154a36a8a7c218a9275172da8a908f60eb112949951428abd2112788a2e4ca74e6b50aaca642a8a66418fe24e85485690758dd155121888a8ef726490c8ce69b)
(b 84
(k 0x1769b3d5232d47f5e55152426e2aa2a4e999520a99cd6a50d5f26e46999767f1764fa762f2909b3999e9990a6384ce827f5a9131cc3531c8519d5311)
(k 0x266c548c8927445ccea2aec5b0f34d4769098e0ec9d31d211d448d5e3fd256a4793607f3895e3b17c0e2991d99e528fa4084648ad4247453f93a3aa6e5273)))))
(b 120
(b 164
(k 0x136e746c9f2940ff4d88a8a1424324642b528c2869d51d238da8a67a12a9)
(k 0x1352d62f592ed3d095499668a9767fcc4246a345ce64d826f598b87391a8e7aa36a9499772104ec5ca533c8327eb24d976274bb1337a912a93cd4711))
(b 110
(k 0x20cfe7fa8439a42bc84ec85418b9d67b899a751747d097e815283918e28f9fc9b2468d9428fa267322c1c5ce4a9423e8d65d91f284954ec5e52d1)
(k 0x3a9cc9924e7ea622472954891a35352a6427aa8c0fea32bc8f508fa7393a4a966c529421e666991e4e84a546b4a84f33f5094daeccf)))))
(b 115
(b 129
(b 92
(k 0x89ca54546ccf3d450e622365d3d5528e98301)
(k 0x8094c7f1ac8f2a446d1a237294946b4448b5abf4c705b4f8fe549ea4591e6393a8311e4590e79b044ee228fa26a593a8289ac061e8d9132d5354451b9088dc0552a3))
(b 125
(k 0x16eb58dca454a0a68a0c23694b45527aa42930b5959e65ba127f843d0c71544b590a0ab1)
(k 0x4d50512f4d51aa18e25abfcf316a7fa529da0279a0a62a26bb2a42764288ab2a4abe38982518fe629260c165a869d549e6f7)))
(b 109
(b 129
(b 110
(k 0x7d04c94e52d149423116c144424721688fa54a8c0e2996893e3a942284eb4ea22253134448aa2701129939f675c8d1273)
(k 0x1cc8b274c70879d602919d61323aa038756e4ea30ee638be43a6a68894c05230f74068694c9c87a433547546a89fc48c809027f444bb5199e12398add26a9))
(b 123
(b 110
(k 0x8b3f4a30ff949fcaf1ac43d1d738fa46a768d9117b8ea8f9cd05)
(k 0xe6ff0ff90a22b14142adfe21f01234bb51a0b351fe445011fc8d73a3628cfd445ee94c9c8d822562b74048b2ac7f112a346dee57a0aa9))
(b 99
k0
(b 125
(k 0x22f295aa24ff1ea849fac721c9f24c2528904d3fa7d515252721ce64d48d4c5272428d9ee82aa54949adc4c93a224545fe84c8511469262432312b8aa1288a2552b1)
(k 0x21e71254fe549432a49563a8c10e9aa0aaba52889fd275187a97d2646982b7043aa4e249ac4516264e9ee82a1250d2344d2951d055b890ca51d3f4a3305ce9b)))))
(b 103
(b 125
(b 108
(k 0x929cc338562d8286898acad012868bc8c8ec6ce7291ee55aa297a529ba368e8a1a262e22f4707568c8d1d84c84909ee93aa213b5523c87958398ce8999a3711)
(b 111
(b 92
(k 0x90de62e84ccc45e62f7234d32d305067bc90e7aa62a4a522524d39a4b23)
(k 0x7f12a3faa64489a26f117b91a69808da255a249f31e46829cc438b646976698888e69f2acea1b8ce8287bc444552788c8d1b50cd14146f0dcfe83))
(k 0x710a1c545344894bd50631ad4872acbb068a0c5b202419cd6ad30449cd6acb1234cd013dcaaa4683416b24f9d64cc9f7e8d348484bad26c7)))
(b 129
(k 0x1274ccf744d6ea5404812ec080ca5a32b46cbb2956a4f84694b2331cf7314bb475467f1235a96e62a74315ea949ee80a3612980c6d3344d6e82a3a93)
(k 0x954e843d6ea523d0146c23d62319829d65bdcaf14abb)))
(b 129
(b 110
(k 0x265213d4fd4744b534a52ec0c2832156e4ca0a9092a509d42dd0a52a5e90880ca521444e689101265a29d)
(k 0x88cd423e2214c8d94c9c4a51e44926f30a3bfe62262ff50e4e52875d0d1b295594051d20298a1e5e643353f852e4b11475054cd354a43ed4b2346de6b711579a1e9a8c2809fa88a42bb))
(b 123
(k 0x8ea4e7e92a8296a94bfc2426793bdc2948d3ccb11fc9d314b72ae3a4c49d808a5bcc9d234b512757a951b88b9c1e63f93b1b88a0a5a9febb)
(k 0xfe42a0a87aec274a55ba229dab6f704dc3d761853326d21414b131d4a2427f4a91ae728689a3a30a0a252a1a6d3549e6609d2ed6f318784eb44275764a94a9990a9b1c4e723642ff)))))))),
(b 190
(b 102
(b 82
(k 0xa35d4cd564e13f4ac8a6a49fa153acc554533e328703dbd712baab20c93d90e5ddacf153e8aed)
(b 148
(k 0x585e2ac9da5d93c633040c68d60a4a8c992459068f1ec9f2e21799a0f8b8af4860a3306a68d1c4ff2791687)
(k 0x12e43c64515fa8cab2b8880a5c8715943bd48b8a93c3d6c260ab2819fa8caf47692641831d452e92860c6487525255185b9826321c570ecff40d9a45a3c9f)))
(b 114
(k 0xc1152833c43068a9327c2cca97aa22789fc126b33064e6da2e4f9593b5492dd527319c10f76a229d658a65093e232935983b6a759788b0a4c6723d82e129270ac249a222cb6138cf1445da8b)
(b 90
(b 116
(k 0x86a8c933fc3361e528e67fadc4668a49a4e6f9b6126db7fa84b1)
(k 0x3fc5347c29546cb3c48b1f421d46bb324ed2a44364a788cd7f9163348b76ab414ce62a4e50a5549ca531844164a8bc654676852c5d0f574dd08ea28e72566adc39a4a415461fe733b59a889d2b1))
(b 98
(k 0x59d0d967333ca92247d324c51253d926ad1267f9fa292e13f54337ca681a32c3087808e53999eb122241a4a278ce23ef5494e658a1e7081fd92a33d41fdea619fe649cd0f2c288a4a8bb84a6b7)
(b 82
(k 0x735ba4cbb284872a48b14c83065d84e26f9fe8c90638cc927517364ff1436e88e178e688acd6ea3)
(b 94
(k 0xb124ce5204ad30d614048cac28d9ca4456117c54e75542cccb0bcb12b476e91da65906dd)
(k 0x15acd28c5307c2f3a4c30e6b10a11865493a0f9fee9515826e94a568e5125aca8aa19ca4f3fc1f3048cb75464442f3a56287)))))))
(b 186
(b 148
(b 202
(k 0x284ee5b9ae17a8c8b24ccd0878aa4e669063b8b0bc47724c832ec9e45a9c296265495a5f9768f)
(b 187
(k 0x284a52fcd71aead314a927652a36b73642945f4b93ea196ec307fd655351e92a1ad6a89e2aaabaa7)
(k 0x6bd1cc392351d4f54d494eca7b7ad2a1c5551143aca9230dae8e850d826193f5929d13476a70f030dbea7d9ec2a8829e0f47a49fa79a3a5da2f1b)))
(b 178
(b 180
(b 202
(k 0x2b22cfa15642ba8617d4d0ea3334932b204fb3df5615654615aa266a9c0bca7a99be8da4679a8e29c276a751ad37d566ce97)
(k 0x2cf3baca9266dbca3ae26b8a3d9d43acd44b59014ed2753d3dac9af69))
(k 0x147690b14f8ae27897418bf590c33fe7e9d946d722c5150e4b8b651c8317c37d2ed7a89aa9d84ec532793e58a1c47c9e9717eb2e529d49))
(b 154
(k 0x169604a3d64a48aeac92ea3bf4cd24c9fad249927093a1ab70153ccf54eb2a8bb44fd275450f6191a6da8ed7)
(b 130
(b 181
(k 0x1470e751dfa51e328fd15514f4a3986a48a8c9d6ee5)
(k 0x30c8ca8651ea2b487949cbf0bf2d94691c648b3968afb4f53f16e88ab22a35323e9eaa359444e57695d173acaeeb8d457b8cc3c23f454f4f353eb2515fa51ac22871753d6b3ed238ca2305))
(b 124
(k 0xed3ed1f5454f36d4951d3f0ff72a32a8952b4c6c5668eb4a3ac082ce8f776558144d4f46559476a30f1514655937e0a7ea128ba8e24c2c52e5a916418ed5395a4993c5663eb58acb96b6a3a3e1f45)
(k 0x161464fd1592c5ca64966469527e94e5a9bafb2b650d0937cb72b41c56e84d6e3279a3f05))))))
(b 198
(b 130
(k 0x17dc29328c8327cb154549039c6e92ac9da5898303059e2a76d6553d6a1e7aa362fb1249d1b3d42f60c643849f28cfe58c446087fc6d0133d0f4162272ad28c9eb1d)
(b 178
(b 116
(k 0x16c5ba1cff294d7274b120cb51c22f996419628ca8a6ba5ca3)
(k 0x931caa32c48b0e5498935d48b70a325f0e1b0a324b962a8a927a9167fa1c0a6e13f90e4f8834b9623cd436548dc5cff519494751711))
(b 154
(k 0x12f2748cc13d44fdda24eed3d5831d)
(b 160
(k 0x11951a228f554870bc5f07fbf6ea2f95935e228c90e9f1267ea228fa320b639c4493788819cd1960916bd)
(k 0x17c650722215323d6b1130517594f117e3677aba7ea4ea283fd6a45c6d1d575453042ce91b0abb2783a321114e9fc93514c145c8b575273f57ae1)))))
(b 197
(b 178
(b 204
(k 0x10947c325eaa292e70a9c8b051d92f53854f4f4448cade938bec4aea12f696eb2c325ea519c21fd0e4992eff16b80aa6509ba8da9e7fa12869aec1)
(b 180
(k 0x75d3ed2abd4c196dd306aeb4b3eb7d9d05078a9ea66fa3e82a1aa7d442cecd6759632ca76ea1ac48c354d43425a32dce34358345)
(k 0xe5029e7ecd305ea8183fd06589826be0622a2a1b550ff609ca88962a1a1b510e58f8bec49c22a6b3c7ccb53e2281881a9dba2cef53858359)))
(b 180
(k 0x46d826ed95072923f93e5ea1ee110fb28fe78bd4849da1475699b053852724ea3bd54e23ccd21d0f384ed2f4dd658b5a3c5b19c9728d8345)
(b 182
(k 0x5acfd40c46ed6398b5d14e9609c66ed24ff44420c9f28cb122ca7ba9073a511609bb51)
(k 0xa7aec9dc28f8305c2fb3a53f0cd8f9da75a8e6fc6e9307039af5eac39967f9e30d078c9eaaa8827d869397aa89fdc283860c9dd311))))
(b 187
(b 202
(b 180
(b 116
(k 0x1874316ea8a26d50b3c56e6f539d1b51c38d4e52966a3)
(k 0x28ec25bb2cdd02e76b3fadd464bacce13b42d82db0d59625477a94a21dc26c83fadcd938d46a711a5e9624b8b3c054725926718545868d9c6a76e91f5adda38c16d4e49b0d0ed5))
(k 0x2ce76aa28eb84e5524286c17ab12a89ca30cf538d1739549b0c54fd))
(b 204
(k 0x14ec346d5d38c619ea555aa4b9466bc446aa228d9c2809c71d364ff1436588bc04355ea8b983594452361a9e29d176c86ad0dc637d192b4f3554b747e36051b86c3595d4c160dff15)
(b 201
(b 180
(k 0x4fb0cb37aaa35914e1b36961cc3d9d8d55eb271c5507474e106abb5865996e519835d)
(k 0x186ed1daac9ea4f947552c440d11c0aa25f501384f5374166d57a92e518ff2dcc170d86b315060bd4dd2c4ed386b31d))
(k 0x2b3037ac7551584e9155899be79a2284ae6a8a3e7fc555d41c1877b46eaaae94f16189a06aca23558a9fa8385bd75594551f3d63347))))
(b 199
(b 182
(k 0x8ac251f3d4ed1daa4a9c21eed66876acd597aa234f3a445606334e917d15aca8a5dc5c525d2a895940ce77aa2230cf529d518ab047ea2260881b04936187ebcd035894e46d5b47d0339d1537692d5)
(k 0x292f5445593a50740c53e226ba8a72830e2f4344d473ceb3150d55461ab4ab281881b3549053dd5ea819bb592c4d78a9fa15da19b75937d1335cef3a6231f))
(b 202
(b 180
(k 0x51acd1525c0fec9259eaa70a77dab2d545ce10a38aa2e1ea7f28d4e4b9511d4fd6aa1c197498aa0a59a2edd02debaa37d8a1bedeaa7a2ec1)
(k 0x3ed5d4751545ce5374f14345861aaca92f5292b0a123990efd))
(k 0x23ae1575191598ca1a8ebd48ea92117baea4ff446b315))))))))⟩,
⟨(b 116
(b 117
(b 102
(k 0x8d38a751b1e45d10e3c93a3e90248b3498a1e40ac28184ecc48138831a46dd2e92297)
(b 94
(k 0x2369307d224712b8864981c5c30146d45598ec0e3019ca36b10dd3883d8ea33926a9202b51d943310713fc7a0e2a1a223d59cff5a9421471dce4135449d2848b18e62d7)
(k 0x439c9d243a623d93145aa479244b5234d70ce5e8b226259359623d87643a740ba8b13d426a8ce669621f74355531434ff59838c05313ad0d54854cc45f3a56e93)))
(b 99
(b 145
(k 0x2a9f443d3a7abfcd74ac445638fa2ea3a568484ebfd1f809943ea8eb3ab60cb551f435152a2a363e95b8c4c52e499ea419594c54675)
(b 159
(k 0x8b1ae0794680880cc48354b24e11d47d)
(k 0x750ba4c5458f89d89b8d2b22698886108ea95acc831315192e6b9c2b5131519164b9662628da56a722c8354d44549922e8e20a9fe2a8ea23e454aca9154834ec75126ff4e8b71464b916713fd6727)))
(b 102
(k 0x424ba910a9519f45536cc51e46d2048903eaa47151912bb07d4adea1c52e32d091f546668f51f4b771a342a56e44996358e2102b51c4fa07170c947d22497959629d)
(b 108
(k 0x28649acc389b66ba5c44cff4b81d56a975f96e83a74bb)
(b 111
(k 0xca2fb34a3071a1c833ea1208684a1c9316566a93ccb524e54a7a2a4fa6b96a9d)
(k 0x23e89599fe6da5c831132b91a45a62498b51c4351ac7d3fd3abd3cca30fa518e32345d3bc9342552359761acbd1c4cd28ca91f53acb))))))
(b 111
(b 100
(b 196
(b 109
(k 0x13d6aa8a8794264b94a71f4cd2c43e94221c2324ca1239431947b1d47d589caa9)
(b 133
(k 0x5fa128b9ca3d14e8bc3d6153c1e2714188e408651f62e2e922a9)
(k 0x122ad3249d2843955a508fa352c42d666569e68d87a309aa54847424a93cca1649943ce66176594cc549f506508f327562750a16496299898c6d454ccb135cfae3)))
(b 176
(k 0x274325ad0d49584d5325512366cc9cb1109285926c8faf3106292533f8b36254e58961142409223e94cad2c410cea3e95a83ac8a1acd1b38e62a9)
(b 152
(k 0x4f4a66bb74b14c446d92719b249d3d4254359d845096133424ec2419b24ee248f9c64e9666b95b59a289d8795920d9325)
(k 0x117375276250f20cc935c1f55253c11d66ad9c6a950ccd929e69e892e25690ca71967331d406e51598ca3a846a9153939e6c9b0cc4b1))))
(b 124
(b 92
(k 0x4f1daccc3274b084eb0cad98906a0a07330dd98a127ac3c598ea679ea6c9251d4e33652743cb350cb215ab358e120bf610752e8e3312cd4140d86a9)
(k 0x9c95a83274494864e8f63c906b11fc05b3ead52743d22598f26193a588fe4090620d454c53343c532c50ea7))
(b 108
(k 0xea4eaa49f3a4a135ca724ce5)
(b 92
(k 0x49ca9394e910c6714359a661b9ca4394261811eb29f284c39c8fa7f)
(k 0x1f4a92857a1f49c9bab0896889fc5b538ce6a98c0cf6ea9cfe186c93a50f395113d53ed706d2a48733c916a94e509d25a8ce38ca70c98fa463269e27d3b1114e4e8fa38c351f53e50ce4fe83)))))
(b 86
(b 108
(k 0x1e68d9ca9728ccd05fb952e1d44329d468100e2a921877594b91f19ab4ac2a8a4a97729fe53b3d0d)
(b 102
(k 0x174f56298c58662418a6158a8c44c914527424a13ce922eca12cd091f672a324c4e992799b63f87fa74ad364f52058a6587fb6ca957cf35d85d59b84c308f9f4cb5993a7f85f4e586cd)
(b 114
(k 0xa4a4d593544314ca120ca90934e8fe458d55496650ce43f95a49922469661fc8154898b6c4c6568fc9d13112568fa95d0c833fd3ae1)
(b 100
(k 0x59b95027d20c653249d234a90e5599be7f906a131419526219614e9ea08649419baad)
(k 0xdd50975523598c086a193a11ce47093a6b3185ead32cb301d8e25f2858605d1db0d666293a286c31d731504e13955a9314c83)))))
(b 146
(b 102
(k 0xc6a999250ce4d7505030284c73916d5110d0162976299867f3d495ac27a8652cd42848faa3)
(b 100
(k 0x564a1151568fa1c4c5325cad714cf5)
(b 98
(k 0x1432cc289063aab4c514c17d899c8fe54ad2729aa29b0c2892e17c7f22d666798ad7)
(b 84
k0
(b 94
(k 0x1899ca4cbec3139618c6a11acbb0864e42fcf318e727297d26258f6a89163582c3255fb951f08d4903ac94d661876118fa9ccc54166ab41865f36cc5324692355a6584e4bec3234691fd66d7)
(k 0x1312ccbf1619ca8ab48d6a48999458f1d4b398a46ad))))))
(b 81
(b 196
(b 132
(k 0xb63fad49f19c9308d5d93a5095a59a8cb1059a3686799620be1196c7b28d310b2568ea3b5a803ec28d0fbaac4cb16194e97)
(b 108
(k 0x13a932a4e928ca70cf1c9524055929d862ab175aa5ccd0b54e879c4c4b36409725a19b20b9be2ead4a74b8a92754745)
(k 0x1ec83284431fc9f0be6593e0c34e8be9733c71569be8690650a4c20d028693a50a8c4ed0649912509664faf4628c62d8fe54cb36697651825b347f20c3bc9611a8d6aa7)))
(b 176
(b 132
(k 0xb670ad4ad30cb10508ad6a629665882d62e79d548d2d88697077aed6a6da0250a2e8495a599e6a3)
(k 0x9f29c43354971863f93a4184eb153e4c56a5755530cf35854ee1071219d26a9522d94eb10419fd9658925544b12cd4ea3))
(b 186
(k 0x4ead49316a999665d8bb548b12a4cb2cc5fb5cad72a8ce903a9caad29d9a0e35158ad21865a8ac4316d6928dae970d75198a5d94e59875c6c9d27d86e1)
(b 216
(k 0x27bd439566a894e5da8c5b25c2cd9653b34d50b55197a4b99ae119a11b61b84cd4ba62a89ea5e96a5f097668bb51926175625e82b476932f4b135c2048e0ba8d6637)
(k 0xb32a4cd2d49f1416ba9281a6297)))))
(b 108
k0
(b 121
(b 102
(k 0x6ba5e226320c2859e4ba133930c888359071117d2535c86274fee107146a12488ca0f565a34914249d3fcad2c854994ff2cd42a3)
(b 100
(k 0x93b5d66444812449d2a506cb1ae0ca23445062c92e4eac248ab435d16599522a5063fa2246922a1)
(k 0x1c2c311670a02888ea2a44f22d06ad1312fa920e28d2b5114e4e518cf36ba5c7f2ec2b51612567a2d06b08be298d6b5)))
(b 117
(k 0x11a2e72888a6bd3342d52ed71313849316ad7524571ad2e5e9166697c21a4a668a667a22a7)
(b 105
(k 0x17a2296a66892a0ccd8d95c5aa7418c835a994165b64b9ca53831974bb5a8cad705f1752529d6a5e926cf)
(b 99
(k 0xcf6d9b2a7106999b24b99e4fafc70a72bd32c29d46869ea1336fa35ae708165bea34ea024e4e14959eb5)
(k 0x4b906b53cd0904ad06bb5193e448becb194a91ac23506678b09ac6fa4c4325688a0d3abd044b3d8a65838dbe6796480c256aa7))))))))))),
(b 102
(b 130
(b 187
(k 0x234a52b45514649acc7ea3280b06a387e98e06c3)
(b 121
(k 0x46d1d47d134251911b48c0430e4a8ca268fa13230c38da1a8f9b679a128186798e3347)
(k 0xe14045992e930cd1912c430978d99e2a9223ca3a630fd5ea028b1138cab23f51945ca53bd5943a3a0b365d0d1b51ce73cd134260353)))
(b 82
(b 158
(k 0x2328741d455542048d2ee1e5992e778b7424f330d924b)
(b 221
(b 68
(k 0x234c52ec5856a5d9cf1b36c5dbbc1756e6296ad91daa4a3287a2a81828a3443a74812eb0c22e5a69d135256150e2acf)
(k 0xc927c2d3147b1025198a6793e204f70104b4091a4798611b8cb24cf364c310ced3d9445a906518cb649bebb064a8c76458be2d8866b9da87))
(b 179
(k 0xb348cfd46c5b98747364ef4742d5fabb21cb09da6ba0759)
(k 0x87aed4749d230fb91a5a7aa3e0c6973247b2d60628f07515895c6335d454871928190e8ca0e0c6c321eb30b754992cf2d68e8e8258bf1521238b25774f))))
(b 94
(k 0xa78609745b35cc91193cd9211b50c95867b8a9762f1866b8e2204ad809765f2363885a5698a798718091b31817cba9316c08715289ec40df682a328a98d865db7427582569b22354a3cd768f)
(b 148
(k 0x18c1d91e5f495071dc1f0a9c545e4f8be4320c0f7151790e0f90121d3e24a83a2b611ec870ecf52f816f658c87d1d4796c4f880d84f535cbe319e24391e8b)
(b 100
(k 0x21c612a4ef11b438e2c98a8bc6c9665da367783d87c873bcb364b7421d926c90d779ba8f)
(k 0x44ebaa92d51d35d2715d6eb24a397b4502e00840b0cd73d4be0f8318dc5f21d0f5e9e25a91e8b04698c8712c5b8a83e07d1e45877c1c92c055921c1750e87a76186872ce02acc54becd))))))
(b 130
(b 108
(b 181
(k 0x14749c934054f47d3d44c30ece7997e6f9228fa4f45444799be9ea4f1d)
(k 0x80c74809e71547d1923a8ca8e8f8cf79c1448e8aaca3a79a2250d1d1ed593cea70f1e66fa3e84b6c1cd665296e1cc9d2dc9161c9cef))
(b 114
(k 0xbf1959a4c91127468ea619163f83da45138d9662cd6ea91cc54e326fa22a788ccf5118f8769beb3b0c1fc8761d0ce52dd1f44e2e23ea1c65032468bc6e4e9d)
(b 117
(k 0x4322ca5113294be93234772449d2068c84164add3b5191cc810b32eeceaac6ce72f887c751344450d534ec5d4748c81a3276c043d9be49aaaa2a3b1b1da5c103b69cd6e3b8e22391649a329f)
(b 111
(k 0x19d528321d272cc20c86076733f843d66ada36737291a8ca7c0eaa9464652c28cace0a11ea94647f2ecb311e36a3)
(k 0x51c6c9d1d4ef24cc9234a9077939264687151acc1d63645926628ca5293e50cc91c50d315465999ead37cc1)))))
(b 158
(b 114
(k 0x1cc2a69d708db3995a77a4c8323d6d3943991f50ce13b5194e8e11cd427785bc64ed20d527f)
(k 0xd7618e28ca3e97334b70399dc670f9c2669170701d897451ce4ab28b67aa5a498ce709168f2aa619ae8a90e45976419521af1920d45284775191e7f))
(b 116
(b 90
(k 0xc9274274ea5d9466f96f3b0e65ba8a5192e799bf1b1458c9be92a1a79a86e33bc87a3650a2e89a3284962a29ae385be9184761ecd5b9b6a5)
(b 114
(k 0x49b847119c7b454b5284b120c8b)
(b 66
(b 99
(k 0x3347b5650337d190b3669d27092e1cc71464491ed8693)
(k 0xd4b7235131f48939c1aec34591a3b912338735ba94872ec286711ec8b1cd86418c306746986935b9be44aa4b50b58d915404712d586448c32d5ae5d9ce97))
(k 0x165a4c74b135c5a8e64388e499420f893588976b8875b8e741ba44995537c772841f35d2e5196edd0cb5192630d2e589ae2235510eb774a1a04ea5c774335ca11c50d2de2a2f))))
(b 186
(b 94
(b 132
(k 0x7d46accbf46ca52c44f91e2fad40eabf554be38a263ed1356ddac3)
(b 117
(k 0x15550cdf3b422e92b099abe893455ba5dab27397d45)
(k 0x14abf2cc4051b23cfab139c13a7d3a943599ce1ca5f47c938dab4df13b5ecea5d9455294343d4f4ed275ed66405157188e97d4f1055a92666a8b6737e36cb)))
(b 100
(k 0x3bb74c92a4472d42dd928aaf6b48e69f1523988ec1545309168f)
(k 0x39a3c30ce6499529f2d5150c2acb84878770b3878e6b4ae2b0ab24050f5697d268e962a28a91ccad28e508ea569844edf68da1ea2b2cb147b34406920c38a97c474f83e2b90e4788f5aa8a8b)))
(b 88
(b 114
(k 0x39db545524091618a8e62fa0e9320ce5)
(k 0x11f5f992a10cd5284f91ea51fd6a469de0eeed48d554451545d0943566cb12e7491d35d3e53d1e16693334ed35cbead01f5a93e292aaa7d613344753f4337ced2fa1ac3))
(b 123
(b 214
(k 0x50cfd445034b44f60e88aaa406072314380a1e16b037a9c2a29ae77c5c20697499072dd553b4fea29ae51c6c146773f91eb28e55953e43d7b19)
(b 46
(k 0x4e9fcb13348d29487ad64686ec3c5f6695a0b73fb34712a4ad19e2a9323a3f880dae0e1195f9fe8a739ae1437dafdba15b4320c7137cd78aa5c515be5ba46939de8b906236bb274a2accef3fa1aa3)
(k 0x21e41b747317c8711eb107f6495a52a2a39942b505bafcfeaa874add55398ce9f03ea2a369ea5aba8678aa1aaaa0e2dc871ccfea3)))
(b 109
(b 214
(k 0xec48d463896a7f2b4e90935681fce6f51dd6e508b76ba7c186734b93e6ba325f11949942549c2469ca3393ebd)
(b 46
(b 92
(k 0x5cc409427395b6749c44cba5fa4e56d0c1fcbd5b9626bc7cb3a1a568cd2f63e76854adcad2f6871705bbecea8aa2e8f82ddf68f975c615a5133e8f4f)
(k 0x5e9cc7716e5e96a7f17c05f409cd865696297))
(k 0xfeb71ccd717c67334475152756e44942a305f91cfe3b9ae19c7f2fa4cb1)))
(k 0x1cd9e5f99a5498aa12ec1529f67871a3c871c6cd52adc4f94a8dab42f8fe2ce734f90ec3093618a35b976449fa11f8eba4d75145f4556a384735e854adcb533cd72b4e146cef2f53e7d)))))))))⟩⟩,
⟨⟨(b 98
(b 76
(b 60
(b 165
(k 0x3d45139471315112de73a672321d3d25ed9)
(k 0x7d1fd0925a8b8fe9999ea11593ea2e6b9665f83edea7d364bf4948b4cccb26d0c1d49e729baaa9f2928f57497c88a46438a20a1945f69ebd4e7599c432d7e45a0adf))
(b 132
(k 0xbb433fc2f1fe4283630996869dc7fa3c4952e4789240828a34812e8b3429165f2841f75d59996929c2a391671)
(b 48
(b 228
(k 0x16671289feb9274b547474db4bf0511a82f166271965986ca907ce22c9fd0d)
(k 0x2ab036541fc367c8a1d760686d65410fa1eb4343c5f46d11599be43d433951d3e4df6585f46ccf2fc9d23cdf8b85993ae75bd03365337fa1b49))
(k 0x1f5725f0bcbf37c9d23c6f4348b08fac9c20ff74a3cdd39d0dbc8bf1c42f1168d97e3a8f64792e7497e92230c2599597f91f03))))
(b 132
(b 88
(k 0x1c5c63a9f5253249107156a1c0c2a5234eb2ccfa5f1a46f)
(k 0x759f55a9714c8512c4454a389267f24487021ce23b1d45d3f8b33b88692821a15173fc758e27da2a21a127d2f8a19f4ff07d27a2a7d97ca6b9))
(b 60
(k 0x3548f24ce92e47f38448972458fe2e4fa2fd0ecf23243b9c1c6227f84571293464e52f87f4650ef508516c7fa18b96faaa988e20e538afc5364e89ab27f4b4f94c632dd)
(b 92
(k 0x7194b391d48f244458ee47c941724f3e8b63781d9f4713f877464710eb48ca2224711f5c628eeb4e5193a8edaadd05cbd4fa0f4492e48513c754c4435e5233d45b465ba7391e5f)
(k 0x1d8f67f1723b9aa1d8fa7a8f63f90c8f0a23a8ee3884e88c7743a226f88cbd5312f8ac97c8bc45472aa874c476fd52498886458be2da22ac8fee1)))))
(b 94
(b 66
(b 132
(b 210
(k 0x5f9cc8d22c43916a5124752146312643d0e2298a91887a1cc63aab49ca223a8c6b5)
(k 0x375674751722d6d3fca0ba53119684a268c83aacc93294b918c8ba188bce6627fc5450c73288ea22c1ceb2a3a223aafd09528878a28aafce15bc8ad1d1746d11568829d56b25))
(b 146
(k 0x32cc641c1a5acace871544c4e6875d266a3d54ac9beaaad283b132549d844760eaa8968a97251d253651b45d1d2cea1a7291c55274909cc552631abb3116649a4a6fafa8389631a6319)
(k 0x524cd18d31494d539519147929d69fa5ea4a7a8b9257f852b552541d196f85f9fd135b51daa955495174f5333c6631b17213146a455a5a8e6e7)))
(b 48
(b 76
(k 0x104104bf3e9122cd0c47b7d670b523e864e952cb1c45260e74bfca28fe389d22e85fc0dbab3)
(b 86
(k 0xa29d2ac9baad0374eb39989fe3883aab4651c692930bf4ea36fd22a659e26ac640aac6cc6b69bd5ad7)
(b 81
(k 0xfecd13a669fb6123cd72ba97a2e1fc9d3a45d5d48133d0723e86075119ae6f1feaa6a8a9c6d3d6fce46bc440eab337d55498754ed9a0bf56a4daedd)
(k 0x989bcb335cff040b2d6a549ba789aa6303f8dd11328967f861478936e83ba4d193f5aaa5))))
(b 132
(k 0x56c5d0e6f37515494751fc8f087458c61cc7d1dc21d5acba18a12947721c7d22eaa4d166398de45831ad4dd1cc87658931bc4f22cc9116871cc8f929c421eaa2675992a2a88a2eff)
(k 0x6792273ab49d0ba2d846258ca40866a53243fcfe389cc494ad6faaa5d942988e259b74496327f8f6a48e245a6209e7d22d9a1bcc9134df374d51c5113fcc60cb52b7c7140c6f14aff39a3c87))))
(b 110
(b 76
(k 0x7d0ec8f434ff0613e8767528a86aaa7fb8c14cbe38a8a86a84b312f7fa1a88a2e3fc476b82e2ccff18d110ff171da069d)
(k 0x514e913c4349417d4a509ea3193a7b05b659fe928a674a3c388fa7f992478be0ed193f4ff155659727fb5c32e465d8ea7f9f653529fc3e8ee5281953a88d251e23ca68b))
(b 112
(b 86
(b 105
(k 0x1ab190ec3e5166e9e21a451234bf6a98c3a4dd238e23286ec546539cbe1ead55d5453a4ee93027c164a74a8a8b9fed7)
(k 0x1152fa04fb3ac077152fa1509224308fa2d8f6399aa1d884ccd2737c6f8be1dbecbaa51c46691237422cd28d8fe6a974455666aa14be6784959add0ecf53c48b33c7f388e6a9))
(b 78
(k 0x17d0d08b8691a5d91215c5f194e948992ad0812f9fe319e23a9bea10462fa4a9c82fc34cf499fe1d3333fdae22e2e944ff38ce6a5)
(b 82
(k 0x6a81215ba5f05f1ce863eaa4df3fc8b2347f8ca6b878b7c893fcd529844d26d51848b3fcbea5071374a67f8e608124d6645a33674c4ff2f9bea1)
(k 0xfa931ba4894a408e6739661cc612a4df3fd421ae54aec810cd35d7639a94e32cca145873accff1ff155751721b2508148b548b8fb4347d9d4e305d27abb234c5663aca944d796ab75265f))))
(b 90
(k 0x32c658ea7f916a11f40c2dd1ee6608d161d9fe928ea49ab422dbe928a61d86f9f4be868e26592624a5318ccb24d0e0ecc51bc5f21c514349339aa41ccfa3d8a64582f9448722c75309fea5)
(b 66
(k 0xfe8991aa52448b1c485091869baad24a45a2a659e2a939caa9ce8690e429ea1f4f52062a04f92abb6114792a1aaade441df686d2519215312b243a6286a46aec55bab3)
(k 0x4955259b747317e50952871fca5073598fe3b0755992243942398fe77))))))),
(b 119
(b 93
(b 100
(k 0x758ea8f144570dc4b26c551dc50919849fe73a6e6f109758368aa6314c331ec3726542256a13fcfd424b326e7fb9ca27f)
(k 0x94c24156129b8562989231b84a1036a3cc60598ce73193d4ed3f4f697063508f22890e548ee4b9663ab347ea2a709322999a2a231c54fd39c53212739d6e12893938453335427f))
(b 99
(k 0x24e6336a3c871ece11f4164fe3ebfc5d07b5490e7099a464739b654d2ce13fcfe6508ca64cd1750f3850b7396e28c7f7f8cd1dc970e7466ce939f67f42ca91f65655)
(b 81
(k 0x42c05173c656654a5cdb212318da4192b54a622bdb6544434e536d51193f52926d316a8438a8fd46515a88899ce95b549916ecf9c9667f109a19669593b4ae325483fd6ed53ae16e1)
(b 153
(k 0x26e125118410ba5adccd849e4970ca7da742aa124646d25d9e1a9fe6da6428a754b9c228cfeaf)
(b 111
(k 0x2160b2d54d9e49d1b48f01563284d0d133a9667f8caa310b3a8ca309f65793659932cd1668599e2734333d1e075859674344c658c83cccd0b1b6127f)
(k 0xbb059c8d364191ea912d4549d49c792ccb2ff))))))
(b 77
(b 189
(b 123
(k 0x214973548eb347f0fe859444d5eaf112e4a8fe42843b34975993b19097aa9aa9499a708fea9)
(k 0x232e703d144e184a4e7daa441152a39c251816d66513864e668b528ccd3c4a97d9aa89019b478c96a6d18c8b05751aa50b10b7a99a9ca32fb44828d37393ec149fcb5044c947f8cb35ceaf))
(b 153
(b 196
(k 0x52cbb1fc79264109a5cfe3257d3550d5754d0532cfe939f6b736c26d4b4b90a7091627767195055acfe67abc448fe459c228d9ab3)
(k 0x2528c8fe49c9b465463ccb40a398c756e2128291d9fade32d50cb8796e789fa7bb342329f96aca98a8aaaa0e50d455450b49d054663ae1))
(b 171
(k 0x6ac45151fced152e112da5a666dd1d232f6a589fd7d4b515238599f1d03f9477b63ccf28670996b3919332cce152e26166a34cdb739)
(b 123
(k 0x246b34fccd54d4b4ed333c4a93dc50ca27ba46358ca47a7f4f1664a887acd7b4fe163293b2cdef19)
(b 177
(k 0x5154a55332cc4cd6eeb42c8c9ee54aaa3e9da949329d8a7ced192a672fb1664796e858ca52d1d2cc59a8cf53e8d6af)
(k 0x2a6f7393dcdb1ac7d23c8ca0a7ba969d91e999053e8414ca594cd232767d0a9829f719232578fa309f70ba783f9f50b474829468f276859f659c6686b7))))))
(b 98
(b 148
(k 0x4cc24af142849ce98a8644c2c4fca1948a196a62ff0a2558fa54cac0ff09579427fa56650e7579f6958b2155422da145482a56f092852b2e96a42acc95)
(b 130
(k 0x4660ab7224a10cb8c942899ce7e9db0b0a276912a8906ff09c9fd5e4c9532b1514e5193f8b67d83fabd526d9941fd5e6da724da14329125585d1b4651f56ecf)
(k 0x50ce44e56e65c64953fd0914c4e55e224a97e8a933dda143298aa2c218d641841d752d3b44e6bb192d92d4d5292d4cf45516f5)))
(b 84
(b 125
(k 0x84c544e4dae73d499164a90af9c89fcb4f541d15356121ce7f13cb5958b689119369f68a9ea3ea127389ccfc3d1947d39cfeb7)
(b 85
(b 82
(k 0x4647d39d6e5d196691bc511ce992852b123769ce7dabc1f4ba378d24c8a2508cb9580a496af164612dca11bc51265cf39)
(k 0x196bb264a11ce7fb6c514ac5ba6c23dc251ad439d2513ca336d5e4c8b6479aacd))
(b 69
(k 0x6d8fe60a24ff2dc7d176a94ac2127fa565d3f84f051369fc84aa5153ed46af)
(b 61
(k 0xfab70ab6aa4687a849d2240db508f265aee727b9d61847d3ec41224a14ccec1456e4e9423ebfc1fd322e8fa4e9532b)
(k 0x2e8fa30abc6939c51274a91e473a12a39d687adc212bb1763aa1044cac2a2dcaf61cf2284792665e4e889284352649d15e7f2d4a22658f4fcbb26d2b284faff)))))
(b 161
(b 99
(k 0x3c40a2b32552b3daa421ca2cd444db2ec59c955d8a22e90a21c3f952709767b3345d5982eace5719)
(k 0x1395a8a2608514ae4e6d854cdcc11746939ccf184bb8ca249396a66952214b38cadc2cd524a976668a20d2b3274bb166958a21ea5632cb))
(b 175
(b 63
(k 0x32c73942448f2a18ab0b4dc6544c65942ff1272a47f509972b152508d27396e3c912b3)
(k 0x6524966cb11e7396e32abc691395991eb38a207f1b4aa85abe56890958ab0b318ca599196d90a1dc871a59a216af2ec39e32b33fcfea1))
(b 125
(k 0x2656ed522c44932cd)
(k 0x2244a90b2b414db0cb42c2c59942ff028a250a3c8ca549420f645b2cb73fca15997439d96899b629ea1424db35485858a1455febb0518ff7b4a88aa5aa8945fe9faa625509284b2beca395a0a99))))))))⟩,
⟨(b 119
(b 160
(b 111
(k 0x12342c850748ece6cd34c3a9a61854a66a327392a08f1dba5194293ea32166682ca8c4731c5317cfeb3)
(k 0x24674a2aa30408feb36d946939e64f9aa1d273254ed3045f0e9238be6554b1c830db2fcd552af4b399a4b8e67f9a63a5460ea85b6c9534d7e7683aa46d921c833b4f70fe951b4d323552a1))
(b 111
(b 100
(b 184
(k 0x18d251bc4f27d153a40b2856992a165667f)
(k 0x39e4ae90f7acc540ffb0b4e2a1e6d339d334c4d1254b374ca40c305529b223d5d4550a59c643a9a6185333ed4a4092a7b84d598408b27f344829f67ba3d0b39))
(b 124
(k 0x1f7212b2e941c7b9fe839d24d507264ff3c50f6c9fc4e5d28506fa28f6909d67fa1e4088ca123d4c90ab3)
(k 0x39c744a539749ee8ca5a7da12789fc5b129848398ea73a624a90a9b0ea8d748fa40a325152956557205414b5314641452a468ea738fa40c850f214feb3)))
(b 153
(k 0x74b344e542a3464bd4b4b14842127f9aa1694962b3)
(b 188
(k 0x6698ebf042ac5d24a94ad91b47d234455075492e1f68f1cceb3fc49e0e8abcd466cb4c28cbf2a4a53360e858a3454c7334d57d84b4e6a1355212c5fedb123328ea4c8922b8b24a902b3)
(b 90
(k 0x1f6a911d364ed42c955497ee90428fe39a957ad50d9549fecd08eb4e726aa5a3dcbf909e2a3)
(k 0x3a4549d259850bee6a5ec85153b4285d25fa2a6097a58890b1c95518955981fce9698eaa92ce8a81354cd))))))
(b 133
(b 111
(b 161
(b 83
(k 0x51c85314548bc64548cd5984863274c9c27da2a93354607150a871d49caec64ff5910a6688aa4a4f519154b531514fef1)
(b 160
(k 0x66a329e9448599afb18454946278e628c7f2969baa5392894a85a8454a3a9c92d515398c90b17)
(k 0x14528d31454788e2438285e3274dd193ab84e91597499a2ba7128547211568b94202f8ff5faca84393a84fd435948d6709cba5528ccdca31d)))
(b 179
(b 95
(k 0xa2ba4e15854112974a323f9394663afb08c924fe7491ef5)
(k 0x146f358d2d3ed211234d55984a6294ba4479ba3fa72594be48dd243942f5119485f60e2acc2529749c22b3294b5374e543585197a896c64f5485e281))
(b 173
(b 77
(k 0x12312163c72a2bec3f8730959c8549c13542918922e9fe3090b7724e9fa4299a861c6ceae8549c6ae51090d5ca230ace4fd2d48490ba46184821a8c7f13d435f)
(k 0x4869679abf092841cca271076ba4b3289e67d97485))
(k 0x284fb1c55f3cc3d471789e614666bc4f3508c22c3353c4f57da64485f6748b317b9c93590abee98488499b7b464a17a82ce42fb3b439a1e90d7c8519a7fa431d1458c94274bd53323))))
(b 109
(k 0x1563a936549328bb1cf705f668d28586db1d4a1fca542cea3fcf54ed32a107a952c78b8c7464a9335ee81)
(k 0xa30fe8b9027b94aa11c43de4294885ba5314a47f3b55622f073c5028d9215153d4b43a64739455eaa909e969b61eb0b3cc989ea769aa9ca46354f51c54a7f36d4269af4cd)))
(b 153
k0
(b 129
(b 115
(b 161
(k 0x11f432dc873d4a1a2aab14655874a155259943593c4205665091e8d915285565b87dcdc4ee2af51fceb19)
(k 0x3a5193d539146f30f18d9324a9ff2f1193ed358ea0a789a2839e64fc5c8391a4e48f5149990246adcab9a83aadcab43e32eb))
(b 109
(k 0xaba047d8b2448e94c95295a1f2307dade3b1709a9fdd23393e9587d9d632eb03a9656e63875508d24d9121f65e9fca18c8b70f52deb2afa2a513851914287232ab3c552f7)
(b 114
k0
(b 111
(k 0x1d2a5204464ea79bdd170e2509a240a3287a2e550fe409d22327f4d51d3a4b210e31a04991d5a2852961fc8327ce943d4a8d91a1d3372967da4ea524e8e9f6749ea85285eea9)
(k 0xa11d2979028b9f6508dd2ac6ea429ea2af546cf17baa4db0528eb3b5088f184e921421dee3a839c8d1a6da846e8ce2788e9951936c1)))))
(k 0xf53a9fe59a84b1020d9a992f63aa52347f94b2f08f2f63a959a27495640c5c8ea42689d20d32b3a5eb0b))))),
⟨(b 113
(b 165
(b 99
(k 0x1aae91fc8720cc5060cc53a3f9370f3441fe22129a294894c6d31495d255525095290fee913788c54cd87d6c475aabd)
(k 0x8929cb134547265091153d52e459123f9d28496210ea726cb151843d1d7ea9c894a4b16aa04094a5ccad14e912bf1678792aaf))
(b 153
(b 130
(k 0x246769d22e1067f8ca1e92a3aa1085b151d7e879284a3274992246956c8542e32a7)
(b 94
(k 0x1191368894253a3a254a78ccb4a33443fa2e8ea4a88a926094657962e9)
(k 0x2cd0f28a50858d150b2630f214954e916e91393fa1e599624ab34a70751a4af9c820e764d8fe63ce498ba57b42cc28e92a1fcb129d0a15b5095eb3334e942e1ea3)))
(b 171
(b 93
(k 0x7a9fccd4cc52cafa28d63fa3a9729ca3)
(b 69
(k 0x1429b2f53923c8aa3a74a72892c4a30fda3851aa54b2cd5b9c9eaa7)
(k 0x8c97e167ea726389cb1d667f046c9aa952cfe8c9d4a72722731b2cd193f8d653d6c74911465293d616a188a9c9290f54b13ce925cb129d66669aa89)))
(b 195
(b 93
(k 0x45a748519c24566309fcada6642a8ccd0c2bda2a59ab62c57e5ed5b508b11fd2297)
(k 0x3fb14638be53c3d452326294694a3a68d2c45632a29111ab194c4f151529a59d425c86a2a727a99a5190f21e9c9346551487a2ac73f93943d5b17d4eb3))
k0))))
(b 119
(b 165
(b 97
(k 0x5fc2c65344e7204a70a7408c2b39648394e73894cfd354c449c9d5385860cc502a1)
(k 0x5fabca33449b334d50a212e58ca4bf3d526a11154095e5e962399291fc0b2c4af5f9f431d5e609365e99a51a1412f296890a879364dd313d49b499155395eb3))
(b 153
(b 109
(k 0xe92749b1ac754b4b10977493aa2a5a49b1caf3341c63227a8a1f52ea7)
(b 77
(k 0xaf0973994628c971cc912758263a843994524d2d4452eb13441be7613d3b51aa23f9392baa2ad640aaf194cd0f6691d177489f640a6ea3c65aaa7)
(k 0x8c9aa85a9c284d54b5451fc7325ce99d95e5ea74cd)))
(b 99
(b 61
k0
(b 177
(b 85
(k 0x98b0428c7120c736099a334be3eabc9495e2fa228c9ea5e826e636b9c99a7f)
(k 0x1b5829d2a47328ccd29c18f0b4e94e6512e9999a6a97e26636a335759cfb9d83d344732747f4c4bf858a5d9d454cd37545314e55275))
(k 0x9a8e94698a4e94a669d9d45920405fb5946919fd5285)))
(k 0xa3162a9334d51fc549266393e4b9464da140974dc654e39962b31b48590a5f83ad2d52588b129d2e12939a5c9b12ea72c5667d))))
(b 99
(b 77
(k 0xa5a547aa7ea5a5a4ac2c1fe727accc476968ca2a599f69dcdca2a2aae9ea9fa5a748c759c4c398da11d7ad5c734c6163d47f33666ff)
(k 0x932cc9d216499067b8ff4e8aa29ee93ec7327d45599a47f9661fd2a74a64859395e53109239ab69553d260e7133dc9120d3a5d))
(b 93
(b 171
(k 0x3f932454fc1542c9316a4f8d659839aa5265d10625c8327ce98ba3a59abc2a54658a7e75)
(b 195
(k 0x7ac5d114640f48a4e9620734e9a3174fcb3b5925475197ba04438fa8c88ca7c9d28cb522422d5274a4da25d13989854c54ca888b19fa3a398d14654b8287a75)
(k 0x3a994445ee748eb3f4742720aabd0674a16204151197aa5a94926a28bda257f9c9750b145a2146651d305334eb13)))
(b 165
(k 0x1ea7cea89126419d24e92e599f41f5ea8aaf44a50e4fa22a39ee99ac425d4622b7b5a53394832a74b37a932d1)
(b 171
(k 0x272e98bb1c651d232c2c34512106a92c4ca3e9d44a519688aac2d123e83aa5c7492e7d13440a258eb3)
(k 0x31d1746c651d232a3a85832ced1b24d0b689f403d40a25a249a3a4f97a38962b313940874ce489445628c91e4fa3a2167ddec25d66894cca9415a275))))))),
k0⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0x10000020040004180008000000000000000000000000000, 0x81ff8010000001000000000000000000000000) ∧
ClosedState 279 (0x40000000c0004100000800000000000000000000000000, 0x842009ff90a0010000000000000000000000000000)) ∧
(ClosedState 279 (0x4000000000020040004180000000000000000000000000000000, 0x10000040081ff8400000001002004000000000000000000) ∧
ClosedState 279 (0x40000000c0004100000002000000000000000000000000, 0x842009ff9080010840000000000000000000000000))) ∧
((ClosedState 279 (0x400c0004100000000000000000000000000000000, 0x400012409ff9490010000000000000000000000000000) ∧
ClosedState 279 (0x20040004580000001000000000000000000000000, 0x81ff8000000000000000000000000000000000)) ∧
(ClosedState 279 (0x20050004180000001000000000000000000000000, 0x81ff8400000000000000000000000000000000) ∧
ClosedState 279 (0x2000000000000020040004180000000000000000000020000000000, 0x4000010000040081ff8000000001002004008000000000000000)))) ∧
(((ClosedState 279 (0x10000020040004180000000000000000000000000000000, 0x81ff8000249041000000000000000000000000) ∧
ClosedState 279 (0x20c0004300000000000000000000000000000000, 0x9ff9088010000000000000000000000000000)) ∧
(ClosedState 279 (0x10000000000c0004100000800000000000000000000000000, 0x4000842009ff9080010000000000000000000000000000) ∧
ClosedState 279 (0x4000400c0004100000000000000000000000000000000, 0x12409ff9490010000000000000000000000000000))) ∧
((ClosedState 279 (0xc0004100000002000000000000000000000000, 0x4000842009ff9080010840000000000000000000000000) ∧
ClosedState 279 (0x1000000000000000020040004180000000000000000010000000000000, 0x2004000010000040081ff8000000001002004008000000000000000)) ∧
(ClosedState 279 (0x20440004180000001000000000000000000000000, 0x91ff8400000000000000000000000000000000) ∧
(ClosedState 279 (0x10000020040004180040000000000000000000000000000, 0x81ff8000009041000000000000000000000000) ∧
ClosedState 279 (0x30040004180000000000004000000000000000000, 0x10400040081ff8000000001002000000000000000000000)))))) :=
⟨⟨⟨⟨(b 100
(b 152
(b 186
(b 60
(k 0x49afd4b144a51e47d2151b324e32ec14b59438de05d8fa328724d6664c5497af2b3a4e8c9fa7d893c5450d670f52d2f3feb209e8727c8f1dc91214739d4bba388f575595162ed9)
(b 108
(k 0x8da1e9d51d6f52d2706f1b87d4650f1507547813c863ed6437114ff438acc3d1746cded9)
(k 0x1f30f11c6c97e9ca3d5d0d9278de3ea367c94513d1f310a3df457aca7a9ca36a283ebec753651eaec6422b955e571564de0e223c3c7d43976d7)))
(b 146
(k 0x85a394b7915b52829cf6128fa7607f82a947523e327390ad535c13cd71f68e1793ad1e127388bc64e71055ac69a39cf09434a6b3)
(b 86
(b 130
(k 0x2130569ce73e53d46c1d51e9ea8abcc6515)
(b 165
(k 0x13faaaa3755348f3e5314f51b)
(b 179
(k 0x2ab1f50d794f539464d74c4675628c9193e53d1fef26bd151b)
(k 0x28a534548a9f29eac48ac64aa88fac43fc24e7a2a7a8693f790c22e8b632992b5976568f2228fb47dc628a8a94d31464f959b2c10558de531a2aea3fa32f1))))
(b 196
(k 0x2ab79019accee16709379e222f7947d140df176b9e31508e47a36d5)
(k 0x2cd3e528ea5d88e7f2c4246a5bc9fe3aa3cf109637962849e2aa9fe20a7fdd51e2368f1dd3d6ad3427d3d1fd453c46f0eb552989ebe57527d0d534ff5556273)))))
(b 110
(b 186
(k 0x45419543378f67527c29d312793e10aa13e4b11458b9ae989f67d37b8c4547d4c4f92c53906e538ee29d14debb)
(b 176
(k 0xdf1541c7d45c9ea12509fc29e2af9)
(k 0x1ec7d318f23a90a9c8a2ac5073e4dea6832a74e31f485294753f8dc3e4753d83ea9c2f31976145c4b8c4e50abb1d4de142e3294bb1d4fe4b1f23f87f3e5c6838ea73)))
(b 103
(b 133
(k 0x57d2f43d43087599421670f4091e429223ed1c1746fd19428fad6998408ba3dc4c8908738d0d6727043ace4e978d2a38fa99c2423e912047daf83e5030f48e8684a3317)
(b 109
(b 201
(k 0x1ec2048e588a26f1027d9fc734240a271218ba82a1c22ab1ac9f3110c3c55457d8a214e12750d2388ad288b252a46162713a885204710d23fa1cbb27)
(k 0x20aeb45d270a8d150e262b5c54f5416be7c81c54e1d2b64f1f0ea3f9155156b0d32743a2291c24a588610f92c568e8fa7e8ba727d88bd7dea1bc7b2046909e9a45d219624494240862871ce4f13))
(b 101
(k 0x7dbc41fdeacb46d4b1953349c2723d18b5414cfe3e8c22d8e66a8cb1711e408ea21c3d3e8cb05)
(k 0x10222b2464a36a595a750a8cfe2a85142228ca51d766fa26a18ea2271542a2e45cfb2864282ed7e66a887b1546c8ba47053eb8d27))))
(b 180
(b 82
(b 146
(k 0x999f4c92eca51d43a93a3cb5451ed2758ea999ceb3)
(b 86
(k 0x26b8c41164274c6650cb28a663a83a9a46559a2e6a9e23b2b296a9a4294a3aa7a0bab3214a535475a294c1676b4e62a47)
(k 0x39d0932d1718d3329cd50812968a3ad340eb07918c65d853c6cd52cc851d447a692c3c62a539aa45ca7a2852877453c4474547b29c6f39)))
(b 68
(k 0x53c548f535074e45ad4e428ea2791edd10a0cb1b5650e6e91e1dcead5)
(k 0xe31ec9ca4a0aeb329dba3d9267c9dc4b077598ea9f04b539963a9aa8f043429e20a2756a99624b0f3edc603adae8f152fd2727c51662a3be5951055ae8edd0ea70b556687)))
(b 187
(b 82
(k 0x1bbfcc90509653a7d9aa850ba6588e3b86e7f851175051e4a6a50348ec4724d0e2ca221a459175e21c4a104743cf4dd48c3fec29e9ba5942448c9e7ab9ca22866e94c770bceab3)
(b 101
k0
(b 68
(k 0x6aa2a8720447922279ba75286789ce454e77fa140a2ff514ba999458b9423a8babe4a178a0ad9)
(k 0x2141ea0a1454e5083abe53d2848f78b64d5324ad0acdeca297a46508e778bfccb0573a8de4f83b8f505105a19d51109ef11cd02428739f3474c434c14532c451df273a8684d150eb3))))
(b 109
(k 0x585093fcd73e4349027393d288ba7ce0c4f62e739f6411057ca62564a67dda4848fa0a30939ca6a4a626b9f275)
(k 0xfb054f427aff1f4ca7ca750923ce713a7f9aa849d4a3a1e38df66a9fe758224d29d8ba14213053ed17525aa11c511a4656584391d091e4752981a5960d047348ba312fc750bf659fe8b944faa5)))))))
(b 82
(b 102
(b 68
(b 97
(k 0x65a1f1b2d53b2841763250b8ce73ad43142ff49c39d1a479767da1e5a9273ece737d333fcbac3)
(k 0x123058ca125d994e73fca123c7d05d8c8fa5a91ee3102092f510c5d0f51a8a9424880d6468d2365d3fcf2c30593f522548da3e8f55091e73912cf))
(b 60
(b 180
(k 0x1150d5289f641d15919e3610d5918f6789c6409774d27c3d4bda68099e68a2b23ce3451ec29ddc62a870a2dad418a9aa82a1eb8a0edd)
(k 0x14a793d4594547a96aa11eae74148f0cf296125090aa49c2514e17391f270a2c25ea3ca0a838511e4bb3edc26ea2ac3))
(b 132
(k 0x8aa4e4b28650e1243851d0a6917632aa96ca1)
(k 0x4b47c146e9391ee2a4f9aa7c9e296adaae90cb910e5d96a5c85d97c09d28c8c9617d854d232939427fa1cf61e466888875553921bf5490b0ad622232854393e2928c86e133d866e1))))
(b 98
(b 60
(b 146
(k 0x59cf4c349c598a252ab22cc7d175c67292720a5fa2ab306cea9327a87afa7a9aa1aa51a6a462d753635872fb335062b19)
(b 86
(k 0x174b3a6c9d3d4647d0cf4669a3ea829695b7fa3e9e8e147d3d46566f50c3a4a329eafc30eb3050b367632b098715)
(k 0x72bf43f38d19143bac8c2b2b32894a3e8fb2fce52847d414ea1f6c339d1f395054f5c65b452456a1a7a7fdd5615564673212178e28aa3e509ce9e8fa1ae2b525435b64630dab11)))
(b 48
(k 0x9c8c2888b23a8defd3747d186d702ccf6591c5ba9304e9bcb213a715994a4683aad4fa73)
(k 0x22a931c4433e44b05d498b605d308fae307c3f398ea77464d51ae3d9260de1a8920326f2e8e29312c5b1ecd56ea2247)))
(b 92
(b 109
(k 0xbaf151c3d4652748c48e32a18f6848a65fa8e6790a59284424be05f431ccb2508fa750349020d2f99e3b8399dc549025f2e8ac86efb1446e8632338ca6b9)
(k 0xc3284ff1f43e8ee1da661cde27f85d3fc6254a94cb0fb429fe5091e3e843e3e73bc4ff08f39b2cea9d))
(b 110
(k 0x1d48cb8c7345c47b3c85048d1e2db2c3b2ecff1e891b2cff464d72585e0fce30f3172ecff298eaa50ffcd8ea258f63192281a721cca54447d204e38ba8418cfaa0a2e7181cd7a7548d117f9769d)
(b 112
(b 101
(k 0x3d97c3d6921d9cc874e4d5464175662330945cfad73c448dae7d9e28b9ca6a94220a3717d074563253)
(k 0x59a24852f43b11c7d234236323a8fa530e63a8662b896468c67f8a206d59bd4631d4ff1e5153d97ea1))
(k 0x1fa5303aa1228a1d111bc7b204a6448e62cacc6319449ce7299fe328de8b8fa0ea730f643873a3f1949cea5338566a10852cc16659a19d47d3fce65d839cead51940d4cacb45c47bfca11f4c69d))))))
(b 112
(b 86
(b 180
(b 130
(k 0x2e32508c236bf27d1a29b4746d4e159a1acc3d24aa6a73475b4a3c6d52430928d8ca6190a63)
(b 178
(k 0x30927252b5332942b26992817eb32508c4f1947ba3a62b30b192b3af124451d8db8ac228f25caa62a2830e4a9dab6a890c634c6faa7)
(k 0x78b2b4d071bea5ab33e44f27c2fb0514793a0a1f57fa5278b1c165b2505b498ee1d94e1f8466b8c745)))
(b 117
(k 0xc2b1294912a45f4c48ba4e739b25487d24c59aa4a74ccd26b8d949c7929e6224a4f3e4d58d9742cd5213c69588f26b8e6499c41aa5f5496253a14115ae1d9624f8e646922789aabf)
(b 103
(k 0x5f499f33d5240ba931c5670929c7c8c67d08ad6d1350ce9678fa09e711ec5d0a393ce23dc551b3a566b1)
(k 0x59ac4e7244ad3fc4898ca511c0d511de5fa29dae39a34931254f545454e7499aa7c93e0e27d3fcbf24c9129562e5))))
(b 98
(b 117
(k 0x29acc7718414d5230896489ed110538a84990238acc9e1e8c24897e5f11230a32488f67f9669c94e2f92644493455250756ac64dd2996c0eab32f9621a8c2678ee5f871a048d144e948d6d298e273)
(b 89
(k 0xe6e31c45b29cd50e3398e26a94cbf)
(k 0xb6cf1f41d4a69ca4eb324c733fc1d5267f8a3b64fa1c4731dd666a81f4e775374599263ec94d529b94464a607b2fa4c6d1c45b1cd660e627accd94e4d51c4faa9)))
(b 92
(k 0x4664a4f24a74a4678b0c7118ce50511d5667881d49eb3468e6388c6bd2a4528c2928ea428a17f892a2ae530cfa2122e9d4691cc89204852844549e1d473204e32e83b42b0d665f)
(b 102
(k 0x8d928bf194e4b11621672717ca1549864e51a719ecd7119285b2618fa4888d806653d47902f3cb0d1a63)
(b 78
(k 0x748f6c30c33d922389ca2b2711ec63408faa12241f67961902428e6a52b4529f2568c6748b346c75295aa8d)
(k 0x14c8959aa4910a959a84ff35418d0a598fa5694a0a689294ad073718c67d115298e6b35497cb1))))))
(b 76
(b 110
(k 0xff23d4351ce145cb6af46f5546bc1c22ea538476299ae58d14f9494298361dadaa48865887d445238e8a3c45610ec9d524e348df2e9)
(b 98
(b 152
(k 0xa70fa4a1a6ba129e91f75)
(k 0xcf084accba5f91e93a6692aa28d3e43eada8e85e11e3b498d97caa47fa5a0a194c875935c093078bf597a9b2ffba893929f2166931f4711a4b151c6f0516c8c28f23a6b94dd2c3))
(k 0x24eb349a34a10b32e91e3da3a7caa448a4e4e81bdf2d92753954ac4e5)))
(b 130
(b 108
(k 0x11e7527c3c847a047b1e5228296617f1d10d3e3794a0df171ec63244eb2fd3ac30598f49d3790a14a23444852751ea9)
(b 102
(b 68
(k 0x38b0c8123c891b461a4428e2da345d204916195a5d8ca7906fc663605d6f9d68d1ed869d)
(b 180
(k 0x14d5c523565613742e35921ac2b6a8a87059c8d1a479525290a0be8d5d9714552d514712a5495b45c5ea21d350e53)
(k 0x469ec0fb51ec281e94f6c35442a50e4f8c32a4bb3db84469093f552738f2079d2a1c9f07928b849140d435258653)))
(k 0x8cc6d274e8fd464530b67515929acd5287244027c3cea9d214a931a3c16e3a077acadb191ed034e4e12191e0872d8c221d19548da6ea224324a25a9ea1d478ca46a4b94a69f)))
(b 148
(b 102
(b 64
(k 0x50d1e938a2ace123ea2a31a3410a59b09b236612a908f88ad4454be5d8c68893ec32725d8bb92a9a3197a4f84fdf56d5c54d18d0f19)
(k 0x279dc10c718ca4e6c8715491e870ae2f89e932741fa3210e2f0fc6e479ec1e5264391a263152193a1c491274872791e63))
(k 0x16c2b24318d522dada8ca8a872442cc4f4690e9393a930911b8ee5093a2731d47a22b5075235268890e059a1d524694c932189605361d651d49561464b69f))
(b 154
(b 108
(b 110
(k 0x11e8e8bc9f1ec371bc5164af90de43)
(k 0x7fb6424c4316cee3a9023086e4890a45c531e4ff1851e1f424a23d0d27535264f2450e29a9293d3927c38d269d37b0c348de429023a8f61b83648e935450ea9))
(k 0x7e8dc24a5b4747b4c4d77e89e9f23c2a525278b609f2316d252758638a7293))
(b 64
(k 0x395fa9f2d5155148f27a2fa325e86e43a729335c17d86938c60c7619caf27e96a49dae28edd574beabaa6b42bca2ecad1632a7)
(k 0x46959161acc557935c8cd14c6a72ea9f1ecbd374186852a62a4f97a72a9a0852fa9d413fce535cf121eea0cb54a7dba93))))))))),
(b 133
(b 165
(b 114
(k 0xfd1cc39eea4d8e7212c4ed3744d5da7e896338d66886dd64ed4d569544e6f50c6888e63fa627e88b1ce363f5ead5)
(b 111
(b 92
(k 0x90a7616a326ce73d439a5a7a9fccd)
(b 70
(k 0x630fe47a8c733345dac4e749c309aa648631752339cc93c8e69b)
(k 0x26d351239a93679032a8cfe3993626d9b53315271367489e66814cf28f13d462a6d526cc931452dd296a1e8a9ea628ecff710e939813d1e711e473518da18b0f1847319a51a4ec92ea93b54fe51)))
(b 126
(k 0x730fd5abd4c93b4ab26d695452d4843d4e676a5e7ea424d8c697171a99fa98a5e2e3234be42a32c493)
(b 99
(b 191
(k 0x91c9c9b15146936c93d42429b519eabb2d45d48da993691a2607f94aad920d24da8d76cd)
(k 0x1169b354d22faecc527cb12d4cd0bb4daae2f9da919fc93825d9abb1cc9d236be156c955c9d2ed1f49e167387ab24e746e465101ccdb5366a4e8591a2f93693))
(k 0x973552122cf50f51fc8f64a8ced0fe7ab347498a519ce6e8e68a96a6a834ca49b2ac6748cbb66ac493)))))
(b 171
(b 153
(k 0x714b464a3296a8d272d4db43c8b17b9191a4d92e93a6b210515a9368cb8490a8a58a4e6d992e9)
(b 111
(k 0x11f73a2ced4b14b66851ba6168ca1ebb17352e168ba7687c4c43e8f43107909213b4fd66828cfefd1b4731e5aa3349b2d51b0ed3f5365a92658d15d323)
(k 0x5152909ca268a669ba94a9c4a5927147c50e528dae66488dd0e466dbf41c68a58ba4479563fa36668ce5e9d223c8b5cd0f10f1c5922e9fc671cccd3a41929722d1e5e8e666c8e8aed)))
(b 153
(b 163
(k 0x1276897b5513628ec98caaa92a9ea71ea9cc7ce91174da4248539519ea51e32b7)
(b 164
(k 0xa293290a731746d2f05156ab78b9368c88b5ed1c4ed6e8dc4428ab526c7f5b9213d47f5e92e689c323)
(k 0xb505e9cd6a91a226da73134d5431519e9425396e89aaa2f2b52f4a72dd17a1853ce6330f051b151a70a2e8d9d20a3b0a9321514e95a8e18c9b707)))
(b 111
(b 177
(k 0x7f85bb40e6689fca2558ce5e90b48ca3479261fd3b1c33f545238cbd50f1625a91e28aed4a61668a720ff399a8abc5d2351632fb)
(b 201
(k 0x51cf5193253f47d1b48d170c6ac8ea4d91e22e7f27c8f3553211e7f26cbd46c5f5d8484a6a333423d464da32689fe46fd)
(b 183
(k 0x2ee1e64bd5533b5070cd5dbec2e69d7aaa664c2c399fa519f68aa1e6a847dcc6527f19334d1255eb23)
(k 0x48c5d8e9354cd15187a8a6a9fe46fd3ecb1a467d9767488f2a666a8a7a9fc7324cbd1452bba5db0b))))
(b 99
(b 177
(k 0x1072ec9963d594d4a28e2919a28c9568da3e136e94e473335dafb4450f047bb4e1859265a83752e6b14ca724ced6683fc451759c991d4bb48e32f5)
(k 0x19aa2c1c1351a5dbd4156c92edeb0b10b769fa26abd2d519324cd255eb231190ab539da389a30b4bd6745dea2331f7ea368a8c92155952d532ac64a646694edb0769fdea55c8df72b))
(b 93
(k 0x1cd195e96b13236fd2c4e941ccd)
(k 0x2462d1a57af541c9b2c43f51e749f6465432cd532ec5e6168c8a651b44cd7a8464c97ac2c76a3294bece936cfd2c4cd958aca7294a3266bec464932ed7a12f191fda266bd5073a62689)))))))
(b 121
(b 111
(b 173
(b 100
(k 0x33a3c1d8a2918c67f06d5d8e233a0c3cd1e128ce28967739d47d9ea79a7f190857389b0503fa0d761067f1e6671cc775584791cc63cc54e46291c4ea13e831dc7f414a27d)
(b 104
(k 0x26c8307d4f91a6a9cccd0ee8523c4653e1a91e3890a0ba42b85061c28f4251939c713a9fc11c353f8e24180ec72189f4471c51a429ce18ce13b51e67)
(k 0x8538b84cd4198a479aaa71cc9d344670709fd066a8ce9f047d14e66a99a19b09464e7338e733519414ed3f9fe9b)))
(b 165
(k 0x6d0e641aaca72d49b11a4f96a4d976e928ea48c67e8739cc63909da7f09b339425a94e41b34a5a8607f508943b1f5059d9e693a3e194f33150591840b147d127c394498c168ea3)
(b 197
(k 0xcab0a8afd109b0bec23dfaf503aa65232aca9ac335345f683a331324e8490a7db9c5447f50dc28a9aa1fd9a8c82732d73c254705)
(k 0x13d4654f50c139c3bcc7633a33130a3a39d27da270507ac4ebea39faa190a93a3e4f50751cf5466460e2e714e853548d4646533451dce3290242a8e0b4b))))
(b 123
(b 165
(b 160
(k 0x2aa8faae28a970b12b559a32349c4af469aa7a739a24f867356ab47106339aa479a24f8a8cad61334c174890a3e8f27d472f)
(k 0x33a3cc125c9f07f909d27686766a2aab19a88b744d642a39218596a93b9ca18cd50c74ad247cbd562875f334a8cbd7608f38ba5274568f29))
(b 173
(k 0x3cc9d3b428de68c891b35daab087aade676ca466a2a7db744f52bb5a329487d3cd233b5193092b2cd2d28eaa908aaacd21a1bd41071174a32458fe9092d3a44465a7129d46e7)
(b 185
(k 0x4adf69728c212a34aea629d2b47df6a1a3cb312b7d9da3356647946ab051c7d4a8c9669aa42bd8fa76a86a584fc4656f5)
(b 189
(k 0x1d251a32f508fa3abefd4ecafc25151317499a7ea32a2c142165eaaa3efb)
(k 0x79c453b0659daa6a5a8709051bced659a9684a4e97a330f29652c1c5465a9e6e72ae8e8fb16a1884994e73cd7b0839aa628fa96a659d472ac384fe51b9d0943e7705)))))
(b 99
(b 173
(b 104
(k 0xff4a4cd3b4e139c3f8be3890a5383f9c4a33fce73a5065103fca506769a3450e13f9471909690a7f418ee2f839974ff4f9a27d)
(k 0x11f452327a919374f53b4a270cd44ad3a399da3e99a539ff231ea3ea5a539ba3ce33111ea4e8fe7389d23d06688fabb))
(b 165
(k 0x544ab949ea73cec7dc8d5714b316be3ee46959447d8db2be7a9bafb2ece79da3e7d49c54642106cd2348149cd12edea52d2d16b7d932aca3e5dd4527948e94b5cf2f)
(b 153
(k 0x25f1152d0f2148ccacdb424b349c2be389953693a327a9b73b)
(k 0xa5425f63d5452963e59c8c12f9da6dd2848a579855a34f3464bb2cdea246a52cc418fa55cedf7130ab445ea7ea461d3118f88cdad354bc9947c3cd3255a6b531da4193a55c8df72b))))
(b 102
(b 153
(b 100
(k 0x1b485134652ec991f412cfe27a162b907289328305104b47ac288a4a4f38827a5cc65a93612c7d0ec35194fe75)
(k 0x9ccd44b3149f0799b64a4f91ee1484b309b70906968859c88290b3b42cff2cce28b28a96a429c9e64d859ce4894bd2d3fd2138a5c18e420ca8318e724ec1d4e29b44d6b42d11555c27f))
(b 160
(b 189
(k 0x20e235111279c2cab083519671f07fda50666a5276a327e9664fd1c23c5d2646579841a2c852cca33e86a1faf351d3b3894720cc13b45f46512fb)
(k 0x135e70b194b352d3b36c21671a7ae6384fa9dac28cc4c23c71a7ae6448cab08baa0cfaff))
(b 90
(k 0x3ec1e67d2251f4152b7da2cff038c25f67f9e697038c4d2b7d9525da1642d39799127f9fc215061e63b47cdd3a9fea3)
(k 0x4ac75424bb022d0709464cd389aa7f93e0fb70a0cd510920df6798ed4f9667f9fcfaab1398990b28d2b7983ea0ca3355fedd))))
(b 100
(k 0x1132252b50c7143c6541cfd41442ef30908acaed64ca465591e32bcc4d6268484d9d4850fe9a9c60a97a56939e620b474b53585b9c13e47de6422ad2d949fa6e86e9dc714548f18deaff)
(b 94
(k 0x23c4b4fe4db9c415ce369f63ede6652cc3ee5691a969d839955321cd66892127987a9da8cbecfd959568289aad7393d4fd42dce3d473484ab3b4fd18dfe71)
(k 0x4cca4ab27e2a479369ca42969cc3d4e73cd3e2164947b843fcfa0e3294d9e6448f34851e137053ec99484ff3f52d739ba7f)))))))
(b 145
(b 99
(b 113
(k 0xa9bec46d2e3f91651bccf5274b3053a3cb32747f3a92a2fb9c1fd466083aa3daa308a4e1d4b0b5c3e526ed3d572897aff)
(k 0x1ea9728d731ea4292e4ecad3141c276fb3a8732053b3ed0af327651a568593ae710b9aa523d5f66e90f73a22ff))
(k 0x84a24ff255193d428a90a5ceae703d632479d47d79a16598a2bd5212cc3a9eaa34e47d73b142127f9ce7f908fd4e4bb0cee7375162172b39d430bfacc4cb3049dd57eff7a891315aabd))
(b 123
(b 153
(b 100
(b 82
(k 0x9089761121bc8a6419cc3fd559090570b445ee4682966a1a968d90b3908f428fa3298c39aac5e53e748d22956e8c8963e813d4a32c3c79b85071129c348ce7f9d21c3754e496bb)
(b 154
(k 0x9cbcd0f57d1b4c4ff038cc60a7a9f6849217fcd5270e64298cab2ec5e60a7aa5290a930b)
(b 98
(k 0x50cf54e52d0968b50a828fa4e96671)
(k 0x2a3234e5595a4bb0ee318961e739304ce5acd44689e5d9c28ca428596b07135388289c53a938fa5d9e6294651e467242398ceff29d1a1c479a6a46a0c63065146ea27b450a8f))))
(k 0x10f50c7149cfb46405f49a5c8b2f48529d1a1cc6724cfe8c9c213e7325ce93856a1ea289ccb529c8b3f519384949fa70a329710539a3270aace2b3))
(b 165
(b 97
(k 0x4191e33a8c63304b1068bd4e6908289ccff4312626238a3d46a4906768d11cc83524ed3fcd424721518fe3a9569da526e97b2712151a929d9ba949761eaa34a68619cd52ccbd24ea70b)
(b 109
(k 0x4a547051cd4cd3692682d4cc542c0be2d7a8ea06b339ccdd43d5688a34335f6bb11a499467ea367699b23)
(k 0x6728a35052a62895388ab22428f1b51b91a52a31d412c513a51a4191b828fe3a836bd55346e46cd08f589164ba523f8f31a50b18c8d3045b99d461dc9718267669a2bb)))
(b 169
(k 0x8c99c4bb349d27642a3641a1610723214faa31d26a92e3cd464aa5640898d4d1f4e99a0fcd53a49d0b9d1ca285a76a9a8d6e29f31425674ad478da944ea1235a62a1a3268956b3)
(b 173
(b 113
(k 0xfe6092ecd214a72c48f232669624a9163e90a11a4a8beab33b549d222259828c87d3a4c133966a3)
(k 0x3d419af539a868d194dd3ec5cd437aa22518a98bc71559f42adda4994688a7455876d3cd147d2b465eb23))
(k 0x42b55fa51a0e74a34ed424fb0977ea127db340cea38791e3a8fa4a8d53ed1143d0af3)))))
(b 153
(b 100
(k 0x3fda27f43d190909d5fe918c69b0a73fc5a0e2d129c9b318908ec5325cafc14e11cd191fc673aa34879d290838984831b47924c4b4a23a93a369fd6ea50e2538ea3c9024991ab3)
(k 0x539367f2752d0e14d8e62ea5c8f244673d4e9))
(k 0x429aa89adc9529d2b0fa4aa1682936b3285432741ccfe969d26e92e9483eadca74148525d9a136fb5187f29cdd4a56624240aa27f26c1372151bec54e42889ea5ba8694c2d3aff))))))⟩,
⟨(b 154
(b 176
(b 108
(k 0x172b720c5f9e6872a46710e549e65a861d1cf34f9967327432e3a8f)
(b 98
(k 0x830fa59a6245b3cb947c359067a91ead0d6299c222cb31f4e647b0c3f9fa2d886298712d4a939b2c524e63e8fe47879c747f45d4f2a5274c5061cd1d3853152449e928ba3e99a467f2e4a6b7)
(k 0x1023fb0c3f952b739ca107d509313b516658b707f29a84b9274e62a4a50e67aa848b4184f1cc659fc5b1ad1eb5)))
(b 182
(b 108
(k 0x5dadc8319c9f1cc2dc73b99e699ce5493fc514ee28a398b4614793aed)
(b 98
(k 0x928a6b73fce135ce7073bcbd5394c43fce73d5fa708916ba721eb0f426b27513149a92399c21c3094c4ff3cdaf231516ba724197e98a92e3)
(b 110
(k 0xe69d32c633d4ad22456a2c244a15ba8a73916530ed56a46298c6719963985bd14f5509dc17b327a9c6399ce3f8e33d54283139118e6a48bb38dda8f)
(k 0x524830769f55a65871c5d3332d6e8f08d3356e8f8e2419fe988b330ca91dca53fc833f861bf493385494c5610c352b5cbeb9))))
(b 186
(b 132
(k 0xc32b471439225894246ae49381f572db70abab4a829891aa8a7c8f)
(k 0x6b1dc219fa39a7c8b23cb50cf61906509623988d27c5f20c9399a8714d6eb924c2a51e5c9c249cc4499724694a4e91671a465d807d9a7eac4e124d0e1134c43635b34934782f4c56b45))
(b 164
(k 0x9690e45996bead68fc9c51662a99febe9eb0f0b9939526199a58a725ac4c2f96227a734c5613d4d751d3e4599a0a14ead4b131845ab4b1275761ae5cb0ca93d54536cb13350f17)
(k 0x24d867f33612212b38999647853d72b7554ff8b854a1c8f22c7f24ddb2d)))))
(b 160
(b 98
(b 102
(k 0x4592c07a32433743743e5b17c8711920d7588b4a7190e4f10e1ced71ac21a0c46986531f622819ba35c532a45b10c29b74e121e327f)
(b 123
(k 0x57e3688a3287a474f14388a72978678cb5c4ae2297a7296839c35394b5864be335925687a468ca2e96a860fe618a7594641fcbf30ef68cb8e5f1d2468ea7abc9fa9ca220ff118c9af27)
(b 165
(k 0x8ec5cdb2b4d71116b9c2ca95a3aad42de3a96926709af2725e2074f3f51d050cbdce81d64e6445c21ac5f4990d445aec3)
(b 109
(k 0xce5f1dc93a322fa850d06b99d5d2fa32438fe498a6111939cd23464873850f38b0c25afb45cd76190f45d2da1aa22234935d0924d3d9384999ca335c4b523614ceaeae411dba299fe32b7)
(b 179
(k 0x2565a94a5ca845aab40fb4318539274a53f8a51451b114e33645d274718ba919f4ad54adc2e632198b71ac5f39916172fb22dae498fb17d231c69690e88adca6c3)
(k 0x247034351d4441c5725a85c94c5f24c6b35d0d61a2d19))))))
(b 90
(b 102
(k 0x10f6cadcbb57484ace8ea7693aa27389cad54349e1e4450339ca3c3d1716dd449d7989a3a8ba1e9c8a35e4533b4cd868649c65296cb7334c33645d96ea3071adc96769fe3345)
(k 0xfaa9152cb284116ed8ea8a8c9ae3fad4f11fe5da86548e26498a22ee33fd6ea310996a56939422ecd73fca12b445d4a3e9e23a9277fadd4628ab735c7f0094189e668fecb22d6a59))
(b 146
(k 0x48d1732d1d041a956e5680a72d49adc7159ae48b11945d2343d3d4e51d5b916a32728ba7e95a5ea1aa2a3a1e84a4e196c951ca928e8ba4f4528e87a5e939967f2ee32a7)
(b 82
(b 202
(b 102
(b 180
(k 0x4696a371ec1f667adcc31f4c51b9da63294bb17987a4693adea88b72945948df62dd4f2cca5a392ca3ad68498673aa2ada562ceb7e855b8b80bcf6a154d2716ef287)
(k 0x669da159dea9c4c9399a419fa76c25390fa959c2739db1d))
(k 0x35c28ca1299c46b0bb285465c9ae8320a89a3a5a9fa6ba7248ccb43d27146418a691ab7178cadced))
(k 0x40c196735f9ae2a50f4e56ea322c3bd868e893c45c281888accfd4e483475035485e64e9cc461ea7))
k0))))
(b 148
(b 114
(b 176
(b 82
(k 0x2dc3656e488e2a722c7333c6c96a45a969ca4e73a8430ce732e1e999fea1a564cd1b6f9192d62e1876745cf132e4e9d)
(k 0x8b1acc320c8d2a4912dc730bc439524192245986b92d496a362784f4e8b91e49d5b83ea7))
(b 180
(k 0xf1caa751b2e4e70cb4e9664f8a641ada0ff4f49adc43a363653b49d6eb09cea74c439dd68486329c935b89c9cf094392345)
(k 0xa4c3d31a99ceb0a12a2cb407f9ec3d6e969274c5594b421e625dd162e25b4f514244ea65a2e538f336d0f311ce36fd)))
(b 98
(b 176
(b 132
(k 0x3e8d65c9075d1e4a307c8714d270b53e8a61f56661a4e539fc6196e8baaa67)
(b 111
(k 0x5996c7f1f42797d31038dd47f21cb6a71753e94e4ea7293aba96a0c671fe93a9e338fa53)
(k 0x23f176794cb91acff22c20d924e9fe59a36ad03e298ce3f8e2238be738b33fc7d39b0c0ba5b1c48310d3a298289fd1949dcea7)))
(k 0x4b53124a751cd391314956e73a1ccc8a4906ac9ccea53850c6d0991c74575f643d6616e919454e8b862966a712d59a4a79a2eb733d0f19))
(b 82
(b 202
(k 0x146f3b5cc428663175e5090bb84c75233b51f02dd96b57d9265c85ba8e2e4ac63424bb09d165f65d9d6873652353c64f1)
(k 0x50c744e597113fc9d0b732d2711ca12ce227ea8c8b11b2de3a9c841adc535e46b2b6e71276fd8403d06298c6d788a9c93))
(k 0x23249906458a11e27dadd1b48d721275bae45320c933350e116e7274b70aa2d8a645886871ac8324d4e2dd61116aeac2a735c931ccbf25))))
(b 124
(b 90
(b 41
(b 102
(k 0xdb125548a3c64634e68b050b776a330f3bd032ba92aea5f0ed318b62f919278a658aea87)
(k 0x30ca11525682de1f45574ad3ed2d92a06a09842ee4a50a2c4760a8da2698a32a29de868a2c351d2b5092de661ce2e20b455752d929f42a5865f96e274c38297656856afcbb2de1e4353140ddecb))
(b 186
(k 0xa787d750546c1850635cb47308fbb60a16e873b45bb8cbb878e745)
(k 0x10e61284ad11b589525d9b67795a7d22c3be56968a2c651d829764ed034c6369382950e5dc645b94b313961ecb21a87a7203e8717c518ca3a819dea7)))
(b 146
(k 0x232b3409dcb92349127417e7251a4a8cab41d5665ca84c332c47e72a497586ab296a4a09f0d1fc5f98832ceb0f1f4c3087ce545a3ab291ace3293)
(b 82
(k 0x39a0630a1ea128c40df68794678adc9c8c277a9c16ea3298e62324b28506359e276843e5aed13343ab273a8efd2d40b75ab8c9615b2e8a2278da4b16d0e52c654f45)
(b 186
(b 190
k0
(b 58
(k 0x20b194cc3b5cab4c3cdb46c22e1e5293a5190643d4e399275d0e6172732748b28c98a4cee58851b94309b68da0a93ac4534388b1f4772dc8321e938e2509164c5462999e8724d4f45)
(k 0x2e61e43d4e548e645d7493)))
k0))))
(b 112
(b 146
(k 0x131053c3e3e89ce5494940dda511c9f30c549b66199e72a09cb0d1b630c20d5a3f93e509f42facc50a9e7303)
(b 114
(b 202
(k 0xe5043b0e7272c35695652d11654962489064146b36d4efd0fa508fe41912469524395a48843c9d053654f19)
(b 190
(k 0x664a137cff58449d0e48b9c8c8fa5f8d2568a748b3c7ea62a4a86b0853b6449acd6114d1719d058cadc24eb75999e6d942619fe73)
(b 196
(k 0xa16d95b1f30ca720cdf10e4895a4196249b3c4661e418fae70fa7894e444f1938598dd5d20c930a7319fc678cadc5495a5096e45c8bb6f4ab6a330d)
(k 0x4463749564933946788facd173c56e509cf19))))
(b 98
(b 111
(b 169
(k 0x2fcc2c31c4d91d43511c7f23428c538ca0698a7a84962b310d9ca4a7e9464952d28d395f6327d)
(k 0x92d4440ca79ca4a1c7516152545e32fb14d5d4443387314c6735cb188a5a86892a72b34b51729e330f))
(b 132
(k 0x88dd47f4c5193fc14f0f29f0dbaaca3fa33395a5251b67e88ca24a11c4779f6235d)
(k 0x3eb3d0d39c2247d8c8e27ea1aa70b188aca81a32929398691973a8407d289fe53a231b40833a1dce298613f4b114c4e5b67d22c936788b4e4fd3fd031f49cc34e6c3)))
(b 82
(k 0x2dd394c4a74b4d713150887cc509539aefd117509660fa93075498965335c635b90e4186c8c62a85a9c8dc718c66c9764b48c18e0a51a1d4f19)
(b 186
(b 66
(k 0x4641ed22448a1398a14191629daf5d21c93)
(k 0x21f190bb8d887adca78ca4688d741628cadcc33f4ad08c8329f5f2d43443d62298e6499069891b695892d4ad4c5fa0ee7121c830755890629adc4090e93a9e3345))
k0)))))
(b 100
(b 202
(b 180
(b 90
(k 0x3662eb735ca12b4c5324193055d95a6d9f65898aa71c65d94a648415773b2dc2d878b72edf6cb)
(b 82
(k 0x14f14a2470549c7743cd959a36b737c831c6598fa5293a1c6b77db2c649c612c871f57621cfb599b238cfb43c40acc1461e7db656ea7)
(k 0x53aecb32d4b10968d9f641a1eb70774961e8b9be8f90609d319770f16e599770546d4edd)))
(b 164
(k 0x16272a1cb5131539064c47d5856e7f2b4cb)
(k 0x87cb4f350d614ad0908723d8987ac26b9b68dc94879053c5254cc8b479af0d10947cfe898cb2dca7479622c61a95ce428f89868b73f86249616a66a8c34c4ae686a2e89bc51e959af31)))
(b 190
(k 0x16115a0478ea32a95ba7cb129c8d849e375514c7d4256eb0a327f053c651d3252544531a993147575494e53fe364c424cc653c647f10f78a4ae55ba3c45e32dd)
(b 146
(k 0x21a8b23d13284b745cb316e0bb879fc37538cf19)
(k 0x19c438ce3badc7320c8b574b10b33ed968b9de458fad704454f558d888a9c7d474f14656e19653c45ae7f1534c4f124cd7396ca868fe5e4a71765baa66bc44a7a62bca2f0d396ea8f))))
(b 152
k0
(b 114
(k 0x131439ba39ce436dfe0dbada3f1b33e62849cefd50c21f4f4e99e4795a509de0734ec3ca12b48f33cef61898b747f21d52ed)
(k 0x1875113161906aa9fd6139d494e43b5868f08dcc4cf39dfa56ac247a929f24cdd))))))))),
(b 123
(b 173
(b 119
(k 0x39a7c831ec7a9aa931d4632ecc11fe3191988a0e688a4c85194c6460c68f1fd76a3)
(b 59
(b 100
(k 0x59d6e9f2cc931190ecfe4191e5f962a53441fd92399a233aac7b07f5b9ce889926aa4abb)
(b 108
(k 0xff22290a2a9719c90b553f3b44b622398f6a1976e9)
(k 0xbb1aa3faaca52ccb7344bd23c8b27c7b1ee949fe5b9cc94a2a4b9694a5aa7d929748e62fc974a419d92ab4fcbd7aa0c0ff46a957e948f55ba4c99aaea7a865ea8a9f9352ad3f2edd2ed)))
(b 215
(b 113
(k 0x484432ac3f9ea8c97a74a0c7fac47a9d2c103b3f8ee41a32a3)
(k 0x1a9ce7fa3420d7e58a325b9267f9d41fe934694658a321d92a4189719c7f1ccd53fcea0e671252831f4b14654aab33cbca32a4a63232324654954ce94852d7b9ce28dff11))
(b 227
(b 113
(k 0x4644ba0cd11dc7b23d213a5290ff6aac423ce93d57ec13b47aa42949da7f0fea69ea94aea60a2292a0a98a32a3)
(b 77
(k 0x7ac7deebf48ced39c2c4ce2532d3552149876ff)
(k 0x17a83166679622e9823fcf5464ed46c8c465ea7f9db110833a4a319c591115f946212451a6312d5f8924894617aff244ba2cc5d1dc834147a9fe76a0acf28c72ab)))
(b 239
(b 47
(k 0x3fcf50fced28c23d828c9da58906abc443d6c676946a1aaf230399744b19ce2418ca0eea320cb13b54aab18c0ed6499c5d5596e499821ff2b50cb31957e750c131962768653545d4183fd8546bb)
(k 0x1ea76a62065519da7f5ccdd88a941857e519213d4ed918ca20c4d1ad73184ff1c46588a3412eed5998258841bd4ed5f9d4519623b97a6892e768a33b4febb))
(k 0x2cf194c55747c99a76abbfced039afd9e2fd0546d0f4cd1f468eb1118c7aa32ab8e64994659a92a79db350b3a7aae95a0b23))))))
(b 161
(b 180
(k 0xb347d693ec1fecea192af52dc4b9064f92658aa22a31155b54495568891ee11679ca5a92a2220f393f82ee227f2adaaa3)
(b 187
(k 0xb10b159952609d4e1314bd2c27f9622c3434f4bd3554539d4f7e87fc851b386932314339846969226e9c2ab1565492a6798a8d9c26096311)
(b 103
(k 0x2c57b1f49526f1b33c1d5a3430e1af83e7e98a4996260819eaa91a0d3150c5d4dd1b2b)
(b 201
(k 0x384bb1d5154e52b565231fa499153994670acc398ea1cd5660976ff1463988ad84832f531ac976051c56c268c869218c752ee72176972adc27f)
(k 0x5fccd2f2369889b4f0a39d95658b9c60956599625fad71f2b291a2258abe2fd31444e138cac2c4479a2a31cca260847a8cab524e733823deac12c4d524251aae5eff)))))
(b 165
(b 89
(b 208
(k 0x6b39afc432dc4f906bd18cbb088b25064bc832f4a1399ceb09a2ab04f5fb0425e6d2adaa74ac45291e589a2106bf164bb19e5e62982a3)
(k 0x51dbcf55d56b2ac182bb94cb5230bb94c54584b1398589cca368aeb2112159a5e19ccf4bd565b98a6097b27027ec2735a5ea688463190688a921ea9f2f4e97689dafd8211f2130559524f53454735))
(k 0x1465597a4b9da6092693a0ea5106939aa49962cf18cc52ec0ab598a2732f59e0e641a93351eaed52814546b74c46b1d48318d1162a5203bb0a86a33b4d14a5767f))
(b 169
(k 0x19ee915662873a56832dd251cf3147c8fa572346d444edce95a46678a58f97625f695649330663350851fd762e8e267d0c14ae733c929e99288a4719)
(b 163
(k 0x8ccada69acbc69b14b308c9fcc94ace752851b4d3b2cce746d1b2309db9d1abb0a995a4e62ab25dabe9a8e14ae32cf)
(b 164
(k 0x1468d88cbc3553e58a36cf18c2a7438daecc50cf54a4e13eb30bab051ea32f416ee78db545450760b851b23)
(k 0x41cacbb2ccc934ce749c4aea254c8c4f52191a3297aa627abb50e370f0afaa31b5d9a68f99e939211fd195153f3b64707)))))))
(b 129
(b 163
(b 185
(k 0x144b550b04b72364da325e912649824895670a94d10e126d66cf0fe7e9ce68851d45825ea4ac5)
(b 125
(k 0x2fcb51447d23c8326ca9314bd0b3688ee3591e4d849a2d7a5acd44647720d7eab)
(k 0x8ccacbd0bf90bfce1364106ab64a945ea3626abf514c1385539596b57c7154d661c2c152c5c7504bc5ca329475959217fabe6c83fa6e8536d732fce707f4d97e609465e8eb2b1464d8fe93bfed6c5)))
(b 160
(b 179
(k 0xbd40c4d35143479fa5e8a92d4bd4662699454cf)
(b 185
(k 0x50b04a92d4bd0d93f9c24a943571323f97a62a6a549668acdc296fea7a22446328d99e4aa2aa19ff27)
(k 0x5ea04910b53f966608a1ad5191fd7e48956106bf5ea649d847afcbd899ce17f3549dfe54b145a97a7e8fe49956cf)))
(b 165
(k 0x17e6d97b2f33cc548c28ef276cd473a532711157e6eb3aae67a4693c543f97aa4a524d84d9fd26132b549cab28497afcb324e5fb154721091b256a9392349d82b39660ed2356b2f4d4c55f99ee9)
(b 164
(k 0x9f2f49b09933c815e9925996a8b304136c1338fe549665fb849d98a5ba4e4d8db609666788fafccf1339bc8c6326d6ae909f23cc588a2e3f81fd6f073a49f304834c8b71c52726cc5244a191a32a3)
(k 0x464e71214ca466098aa349c46d8255a46e145411ec14c8ea7698a1cea1a4ea8ce4ed9199ee913b5f9ce52a327085296660a6481314b58baae9199f05)))))
(b 111
(b 119
(b 82
(b 165
(k 0x5cd3726c41026d27289d5463d8c6a10b0a8e42a9a92fb)
(k 0xa38cb650713da194393a2642a2e5ad11214bb50d3b9bbdd0503aa8d4282a1e276992ee2ee72469b8e18ca9293bec1251321542919ce8ba870b))
(b 96
(k 0xc63b8e68f10c3f0dcbd11ed5384a19229ba2644df63edfe4a85dc5d0f48cfb3fdce67)
(k 0x8bb554301229547b56327f926989c2633ec3ed3e50a341ec734f91e469065e8c641d0f2455749c853fd233ed470b)))
(b 133
(b 95
(k 0x10738a8cd127cff23c464b62892624e7a944773fcfb5191e7f07dba4f518c7a0e7451fc7d11d198b823ce67f2c4632447d289feb5)
(b 113
(k 0x23e32a3142749c21d25b47ad423d4670a6cd52a4bd1f651a2e0f69b14463509aa5e9227f)
(b 101
(k 0xaba4e3c9c56742c48cfefb0e748e4e89a165103fbdca317)
(b 77
(k 0x1631924c8f3449f0e623327285467f14227aee4894610872a1ad41473157dd27087124c913ecfe8ca6c4fdea1ff232150f57d42309237da6248a4eb3a870b)
(k 0x2d4932a5592f49f46493c442c6466891e0ff2708c8f1ccb14f9425e84798c8cab27f2a52651)))))
(k 0x3fc086b528cbf9d9fe991449b09b7f96a2d56b3fc99465f6bb05dcdca25aaf617e7d9d47daee762d5277fbdc3ecea3d97617e7d9d4bb3a56a2fd3e0515f9f6752ed470b)))
(b 99
(b 119
(b 165
(k 0x26c0c6fb1fd7e4da5cd50931d4731446347822b6b6d9452ec106a9ad1e1027318cfebd073609a22b9063b88f4d8328b20daec0ea294d944d518c7324cfea3)
(b 153
(k 0x3fc2c973045d1ec8d24cdb26cbd)
(k 0x2227dc8d0f4cc2a52a51a767a9d270bdc36662859826a90b7aa0e749192a493304734a885a5ddb1303fd54957a9da12e833847f48df622abf23cc148cdd2f5ef2b)))
(b 113
(b 165
(k 0x2d411d35518c63d52128d6a0a399945872f6166912e9684a3f916c397a9b0e9468e94d9460b234896a31ac633f4ed3fb2460896238949fd36359066884d6375f5bd6b2d73755d1f2887ec3d7adb)
(b 145
(k 0x4192b1742d5f48cf543cfb04ac5d3120dfa8aa1e7dcdc8aa162174555c8b1fcbd7a95283946879ab1f)
(k 0x4be27514d439cab193b41fcc69aa54a90f747c9548e262695f73a9e7d9db0b1469baaa43d37769aa5a87ecb5153a4f507f7a9d2b51fad507f648d228a8e3ed9)))
(b 121
(k 0x31a3c6a9d2518e640831a3c513fc957b818e8a88a3e16c108b3b946419020e75911a834a4e1464653f9daab)
(b 133
(k 0x12320413d464b8fe751157f9028b9eeb524ca92ac126f522cd21fc8b40a466a8f51fced18c4890a3f91e769aa389cd1abd)
(k 0x69388abc44e98fa429892a1267518cab234834a4c17fc2c2424a9b4a99590b7f9f64fd53514ab45e3ef7)))))
(b 114
(b 130
(k 0x4152ae733d112ec4494a549b65d82566e512458a4457ef72326c8fa4aa866d9761228b73bf412d1126d9e1ccdb2052762982ff)
(b 160
(b 133
(k 0x5d8e2479561764345bb4fd4e476a4c5aa46389fe4de224aa6a55895c2cff50dda73)
(k 0xe6ff44d173dd0b254106917392a7faec738e65f95285a324a926c53b4b3089859fa8c9f62667d0a225a224a9cc8d8f83fa162591a68afdfecf))
(k 0xfa8f8364ab3cc54e4fb3043fc83888c6498953f46324d1303b39926ff90a32769fc46932242e73fd7659891bf4bb6c8933f5053eced081769fa24e424cbfd9e8b)))
(b 108
(k 0xff349a2288e289244a92d41c62217e897ea1676a0e828a94544d9fad52d50b0e6e94a9f60b549ce7153ec814b46707393a165aa4a76ba49b22246a4e308f240936d57fb3ce7)
(b 113
(k 0x8b23289a16419b6972d4c13840fe834b916609c2950e17da0a609fa7ab9c2053647a2a3d4bf419daff)
(b 115
(k 0x19e999b67bc7c3d4894ca0e7bc4d0542ced2166299e8f9da7ea2e83a0a9aa5447d9e62a5e1cd433dd0b314ea12f2cb6cb54c8a34866aff)
(b 119
(k 0x24660952950a34d98285b9c9909b51a629492e7e9da609eaff)
(k 0x950ff7a844c8dc29a956cf3b49928c3ee16145020e28b112389cc8f1ad321c4ff4b497464ed25556c90f7558e2918ea7f8ff1fe8b96a519c53b4c9232ac810ab7b9da890484e759389daff67accc1))))))))))⟩⟩,
⟨⟨(b 184
(b 100
(b 119
(b 82
(b 153
(b 180
(k 0x2945868e91aba755b5491233a92aa114e83a6ac9)
(b 194
(k 0x10f27689a1e8b92a5ddfe8148c3fe5253ccc1379d1b8b33fef29da231d)
(k 0x131026aedfe4a8ca9988221e75104ff2a8e212f7fe1d7343e3a9b524649664e92a13b372bd237f9a61fe91c1c5d67683a3b0520e8ec3ceb43)))
(b 111
(b 165
(k 0x28c768652a0a5d89761042d0c768711d48e8682b4511153a88952ec851d4811570e3ee0a9b)
(k 0x43e46c934ca7a870524c465277baf682a54a99a62a7354f60a7ba4ea50f193a0a7da2e84a9e4d51d26d1989a8eb3123339ee93a2e50d2644d474ce32625355e51944c2ccdb4382a233b))
(b 146
(k 0x899c4c919289a54a50a74392a2a90a246a952a56d3)
(k 0x1a34329c19536bb1348d284950ca4ab2410991a22c9328325429b2cd7f1c5fe69a2f292944d8d23a90a6994a8f10553a266584b69966095a1a6ad121ca7444338ae2587694a6dfe8b94a9d))))
(b 96
(b 97
(k 0xae7b3b8b234896478c61f23228839f124b18c2315eba6f10c870ca0f895379422b90e688dc4ccd929455474955b96667)
(b 102
(k 0x16eff154b30658496ed92526ea54c91193a86e0ab431d511aea6a83882d46ea5d63ae7)
(k 0x5bb6440b24b307fa05763894a599ba829924a91348d474c507254ff1438392aa3c156e15d2aa666f3448723d1d0c28e99dce75)))
(b 103
(k 0x89a04c90ecb1344cb34c69a3c9504aa86d92cd4e8995edd)
(b 89
(k 0x4ea3c23e0ab12bccb24c950839a5fe54de25860a8c8a99a51941d1d73853255196e926a7)
(b 75
(k 0x1dca7584d104b4794f5d04b5395e529a64f0c93a8c267137829ee69a260eac68dc676e848d47c59d4af73c643654e64878c8c6d294b33dd133fd6e226c92dcf734dbb27)
(k 0x6c9a6b7284cb4ac3754e3aa7633a4643b9c0ab5b6ea6e7f89d254c934cff5b95e9896231a3badca708faec942554edd21e3263))))))
(b 133
(b 111
(b 107
(k 0x372053113c919e32746c19de2988ae328ee9b055a191b9dabe5264689c64b5)
(b 77
(k 0x1c41429938cec632d4a911b50a6ea39f67fa1298aec51e323896a54850aa49d26e6e0e2d3144a92851d93bdc2a94f4dd52a4a125a92657d495763323)
(b 92
(k 0x24e7144c378ce2390e4e89e992a420e6738a94ae84098c1c68eb59448793a3af7)
(k 0x21c3c42283a048ca641034f54936bb0788f67127c8726dee0cea93c44721c9b52923464d34ca249394a5a8fb5d91d4c9434d52715da4c662e9d))))
(b 113
(k 0x3a89b5b4da3254a84c7091b7542438424327d21d024c95ea700ae3678a6d194c44f50a7467)
(b 120
(k 0x1cc8740a124dacc50d233a94a7b912112eb3dd02a9)
(k 0x2647507145d023dc9390284a349b449520e323204ff424eab324c19d123b96a54d232d4278ce5ab9ce258abc205a648ca726a8ca848f26cf157952c9))))
(b 121
(b 161
(b 97
(k 0x285764d96f5149c5f55957ea2a496e292af9037d4967695c64b5)
(b 82
(k 0x50aacc729cbb1d4bf224b749c23f5940ade789ce558564eb194f5496e94e7108c84ea2afa929eaaabaa4e8713d5bab26ea4f23)
(k 0x8d21c375a65494e13b3890ebdd45274f5335b9ce7509bd655243936576329196a89)))
(b 126
(k 0x11a9d10538d0c875645f9324292a329132f0fb5ba529ba12469561f684a64ea32c8c4d96a48d192d49b1d4653b9ba26b3b4a4e73f5593c44e96f233393e144991d4fd4a45ba5284a3b233c4feaf)
(b 182
(b 82
(k 0x73c4476247436ede491d25310539d6a60ff5d9665e23cd30eca74167608e9932c772248f254d3284a791d8448d6e1425719c4b5d94a9b)
(k 0x15108f29c9b0f965231233b9a65391e751612dc9b579764a9a69199c9f))
(b 175
(k 0xa79114d54f5791a4c93a52d4c2f34b9abac2765678ab62ecaf73cbcbcb1a9e8a8e758d4f579445493f89d09bb7adcab4deba27b13284d36e869aad37374b71d6eb3b13da9a4e9a9bb23)
(k 0x31d5f11424fd21cdd0a78884da9311466762a311979e215933aa543466472b2eceb)))))
(b 129
(b 82
(b 126
(k 0x20445d3a9951cf71d4c710245d32be8ba8ea4694a6a3aacc289ee9d8ba45d323aafc10287475ee91849c753320532b7)
(b 146
(k 0x757bd0d1d4d5190a51d6f2a4a3228e71525237badc87a8e8c902bb4ac206869585e9a93ec7)
(k 0x2dc49c7519d6e6596a54c745d94a294752ed1d5b92cc70995baaa2c8ea958b72ad597b9cc31d3e127baadd1931d514d61e2b2a4df55131d3d7ba5287)))
(b 110
(k 0xeb750bc265172248b0fb44a703c9f)
(b 113
(k 0x4f439644890e751dc67)
(b 111
(k 0x2771d3ad230aa4e8a38ec553a94e27af73451d0f71b98c4f49c9c4eca51d6919d68e21c7112738d1d237bc6452926204937b9a28d94ea9)
(k 0x3dcab2249d2947510e1197bb749d68a3a4f819d35639c4ea49acc8d0374eb197ba6a4c93a2752b344753dd1b46afca7)))))
(b 161
(k 0xbba34a9464952cc9314e8c96a5b92a389273b059c963254a227f96a4aa2410eb33dc9c2fcb149d1a318feaf976564565a292d455d526329d)
(k 0x11d2b295a8ea54bcd11238e96a68a1e256a548cd146a4eff0892d4a72451a1113f8cf59194915288ecd55948cb54652729d5ee73ac2dc673f825a1e1e8c922bb))))))
(b 108
k0
(b 82
(b 121
(b 180
(b 126
(k 0xfd14d2f48c5bad4f1515352ec9b)
(k 0x37444eb67da6673a9c3ed334ece75ba6c1377d9da6b0f136919562a2c54bd23515baaecac6e80e37dbcb7487558a65a80be5b21ea229df409671c5d155d5254e1cec517121adcb348d36f7))
(b 164
(b 96
(k 0xb709badc73a8d65090b757d2b5483aadea26549c555520ea40b156e0eab7579d7430967b93e8eaaaa70c542686a88c25095ebb)
(k 0x23c50c5f5a92a4391eb72bc7d2246513a2d952328a64490e4ab45312ec2eda27b90e9395e2dd3f4fb1ca124ea890ec4825d450927d33476c2a7))
(b 188
(k 0x27c0a1a79f6bb8e93e758ea95889adca71f4a11c481444e741d8a9b1361d63a26c2be265a95323689ba731551953e539ba5d8849fe93a7699a5689a9ce734d8a0af7fc2543375a253)
(k 0xe78e952328e24492a3b14cd32852b43cf72ac2ce46759eec7075919511c5ee5295e474f768a6c1971d5d9a6508caa19ba107a8b130f0971133c875851d3754e21f5950cf73748f399a349))))
(b 115
(b 92
(k 0x28632f72cc1d5a27f92a8c90e9eb3ca490e2f916b09428c843cea45d0d196e98a22ea122c75689fed3)
(b 76
(k 0x16af72752902deb29f1d97a2869f2f4952982457a68ad692cf31c27c76948ea9a95663855bdc2756b173fd0fac8a1c5d0f1d692d3)
(k 0xec3fd9e10e9f46cdd69a22532ac6e8865a8d33744317d565e8dd2f4b529c6427cc769a2267896b085a9d4a13fcbd31da2fd)))
(b 109
(b 119
(k 0x14dfe8cb44dd44429b1c5f524585fa21a5221d2933c89b754929a22a71133fe3a246cf8481cf7f154662fe2e3229eb74ad373fd092a4eb49dfa9b017e86b74a51363894bfd36a4a3293)
(b 125
(b 126
(k 0x2d5093fc75524a9a2e5aa3a2198e8d9fe2db094dca45e6aa5baba54a4e1f4891c56a5eaa298844a134349d36fd1275b8ee5e93719)
(b 182
(k 0x2ace2733f4892f4930ac8ece6b71235bab2a38ff949f649a6cd3)
(k 0x11173a8669ca434cea931ba4dc6405391ca6224dd540a788ca6aa499fa246b751d368ca7c849fa4dab2baaa2a4926939498ccac224e62993649826d6e758c8a4c5d1926e4ef7)))
(b 96
k0
(b 129
(b 76
(k 0x22ed131c553dc44d174ed47ac93e7e9d6810998ba1e4995749)
(k 0x8e9a24f94c0cd6e2997a5a93e10da31912240ac22f9765b96a4fa3a2dd174a49d1478da2e8168bf431ec2102c719d0e8e9324d519525ba93))
(k 0x87a775351d1b4140ff5a9271d39a4e2d6924465323048d6b4939bdcbb3ac21d497ba4719)))))
(b 125
(b 111
(k 0x123464fd1cc934141cdfa94a931d0c77e90549a4e8cb44564e631a22a4926246fd5264ef7)
(k 0x3f52b0c65a9a29547c732465798a558c68c926cb2ec5396a39976d30754d899a246921275a6dfa49848c252b46c7334e52c7))
(k 0x126a556d96959fa89bdcbb12348976226c52ecf71497b97689d2d0a18b293dd2a156f727cc5528733f529958a396afd4a45dd1a7badc40a928ca52bb44e36d3)))))
(b 133
(k 0x15e3731d692cc285272a48929d7a649a229c735a9274926c237231c4a726d17638915a992152a7274a12d57657ca409ba7abca12a47121c98936a2ac28b9769d5e8912a48916a5497648a758efd)
(b 121
(k 0x11ea719cd109d44d096893e8eca40eab3639515393efd)
(k 0xc741473893bf64649a76828b524ca72a5ee75accbb14e9491239a9249853a9230c6c932cc46e2f2944d52d31fa829761fa5acbceb224754d446d529369afc9b))))))
k0),
(b 111
(b 77
(b 187
(b 153
(k 0x9cc0d25564e1109599fe81c8479a42b3a46ac8f319)
(b 163
(k 0x2330554d6737d230b391d0d09)
(b 203
(k 0x4151b069e656944eb1c4f91031e58656b7c910e2488f343)
(k 0x28b0cff46c1fe0a429153c87a7f992810a1acce26f9d6829222b4c34fd4b5cc5658656a96f328aa488a068ca4244521235537088ea32c33e5e733))))
(b 169
(b 203
(k 0x676ec644663686923435211bb19ac90c43e5a91a4210f06d6ccf2cc30b0cdf50e327f0ed96a124f6425a4a31843517c7f4ec6d18681a5aa1ce632e511991a36f9)
(k 0xfec33cd3f14f54ab699836c8d334eebe40b7c7129ea2a8625a9290d21ac923485caeb404446969f8b291891944eb1b6b69d8f35b4f999c2476a42929234ce323ae86fb))
(b 178
(b 152
(k 0x4f49da4291a1e79907194fc2a49d1e5060f8de28f0f4ed1b11cbd31ce410cb28490f378f63184ea3)
(k 0x16753d433ecdf2c43768e7dc64671439c8ce2126720c638c96345167a19e69e939849f71d182aca4228f254ce32f9))
(b 196
(k 0x14580c652143511109809026fc7503564e51599290284a8a8e92296849686968fe486b288a7a8690e8f0f)
(k 0x4b503474e1146a3c8511091b9df687a12909bf190feaca8a70a1a464e18e99c4451d708a5c264275a4618703159aea0319425f679070c861e81a0288a329d)))))
(b 101
(b 86
(k 0x1390e524a4eed3a521053338ca4e8da308be1945f04c673fc65113e44e884924ca8891130a8c213193ca4e4e8ce3fa7aaca22e1)
(b 176
(k 0x84b851b204f945ca7069938848ec5f18517204650fe72368a60f49d398ce7f)
(b 185
(k 0x17c831fca319c7324e2f8e6308ce3fce4339064e8fe3988314c733c8fc14cbe3b9463388ece4e60be39c14e949cfe51)
(k 0x1051158fab687c5d4b37cff07f248ce39a1ea59ff2707a418ca0c22ca9c673e4f2408e61093ccb52103d188ca0ccc229c64fe0cea91dca31b47329c93a72818a5834671e46d8c9fca347))))
(b 125
(b 148
(k 0x9f3b519485115141650e80893d353d888ce7f202a1a7a8b8d31d)
(b 196
(k 0x1524d04343a14ad2cc05fbe87c8372a3a539621cb195648127c7b21c540d2871ed5222e593c843c247b368e627c730f50305)
(b 180
(k 0x599a48120c6503250f15a38a679aba349b403d21c550e8da142060a2f8ca7f10282a2e9393ea882fa1df612721a1c63909e491)
(k 0x43c5427ab182a3a0df598aa5b035441bdf32144453d1f82a1aa8a069ea22ed))))
(b 89
(b 52
(k 0x1a8cec939c790df22a8e2c9f6408464c6fb21dce851237d8ce8881ce3e73c9c5928acc3ed0a10a919e49d21cc6888a239915465113e4cec3)
(k 0x7b1bc4717c2303753b84832143ca4643a225308f6186a3ec353c992488ca1c20d939729f21f428da630a3c651d444367c99c48e06a2846e72638ea1a889697c88e73))
(b 83
(k 0x3cbed1b3cc7f90a3187cbacfb4054732b2443cca30835398860870f3f9fe18c8703433428404b2348f6198a639a14f2c3)
(b 71
(b 109
(k 0x338e6790909fcf939527a38ce27b392a50346e027b0fe76946484e1454f9444ed46c86338a64e412673474854352d331395488b2739d1b3ee3287)
(k 0x236549149388b965337f95273a74730d46d1ce232e70b2738f27990d0e7da140f50e448f25648743d3a2743d1e50ac3))
(b 59
(b 109
(k 0x8c9e46f1da819d6909d28aa12709151c42d194a9139879b68e8d9ec274fe74a0a8a9f24657714cf93068e0871970a3687)
(k 0x21243994ff49c7093e32a36ad033a1c7b8d8fe22e8737c21c8b2739dfe9d22a49d1519d223290e8287fa4682a8ec13c8671bc7f21d3ac3))
(k 0x3249d304c319cb31bc9f1ca73a12619f287))))))))
(b 117
(b 196
(b 102
(b 68
(k 0x2aa791ec6921c551f4612a48b244276768783f458c22a952488f281)
(k 0x1a44b088b85022593e439fc649da408663b64e7b24c70819d163245a06869dc6792632a1a5291a11b197384648279c04875f4e740a225f))
(b 147
(k 0x3123a40926b13947f51d451478d9020ff116793a439c691a948684b944691e49d24e6628a971e68ead07fbe93a4391e21e4a919c6a2aa2a9)
(b 174
(k 0x54bac692349f20499ab6b9c751b51440a123b91751c81244be0eb31d650938ea693)
(b 156
(k 0x29f0f4651340d7d51443e2e95a4ea3ab624d19b39e689c0509)
(b 201
(k 0x20293a12708bea3923333ac1a51e2f99e4889a75aa428a80c5c76489642cc9187b9c1dd268e8a53f8879fc43268a92f9d681)
(k 0x19e7f24cb31e475214bd08f8b99e738c2ad24459e228a9d61cb158ba0610e1203b49c55111cd1b484bf55))))))
(b 148
(b 176
(k 0xbf271336f91a4797a5993e409ac5564e9e93a5be5a779227f24e48ace2a6ad46dbe84c744f91a43d3b4949f408f2a7)
(b 178
(k 0x1b8d653d857148418d4f454740c6a725c674e8409bf5550d2f44d3f244eb3fd9f5928649d45b38a79f89329c93ace7fd6571aaa2701)
(k 0x49e2692a8ebeae2a6a7a84bb4a1a267fa36a2945849bf2112787a46a2a263a927514a71e68e1dcc527c75206031924e50d273cd194f53f80a26849bf1d)))
(b 156
(b 190
(k 0x1bc7f3748f1cd131f68baba7910da89d287895d451145d5d8da2ca9a2e2b717879d275a7488a1e4068e6e885405f681c9c1853b1ce8e51e12469f66f886a4b5975a0705)
(b 186
(k 0x8780e049323d693948b2b24392647c151b043ab4d63987f450fbc084092cfb46ea2a7)
(k 0xe5b4a831b0ef4bd33a2a370d15d99a0a87845e7ab4e56367495593c448daba999f693a8a14f5d21e89c9ea319)))
(b 180
(b 147
(k 0x28f1b4ec8148c575512a93a1ba75184818adac4cd5a28f0540d3390927a893a77147569f69193a8d)
(b 102
(k 0x11549ea23318d052741035d2a8f24ea2a13aa28dc7931c8421d5249d0a39cf21851a4e92d665154853b49d0243)
(k 0x6e984792cc892148123515079318ea46926ad244244812a6d67d92e3ed1a3f8f21dd991f23ba8b2119c79204762cc792a4fb23491204bf43086acaa23ba8b0d)))
(b 116
(k 0x11515580a1a434751b042d0d473fe022ab1d8da1b11)
(b 108
(k 0x9ec5c9f9bf154b50512d35c34584d64788123ea219c8686927474f903f358868139c441be8f7c926218ca739fe0fb269be7925d9e0eb0586a361ec6f1a4432053b21)
(k 0x4950343452a4e6fc44fb02628705424ff02a8d433a18be0f2e70b29d17c6e27b054354749d5d21de515043215ba488f210a5f0dd051e477868fe4e9fe73d6642338e693)))))))
(b 114
(b 97
(b 147
(k 0x49cf94b51d4351107558927150479ca06908e671a4688c6c5662a96a868da723a9fe2574d4b53929e22e1)
(k 0x1031521c1beba40c7c692347d46d5b3ac758e290a1ead8da328fa8fa368bc4c4862e40a4e455174b52770a36ff272908485670f93a06869d6e7))
(k 0x21adb314cf1f48d051e87093a82267b288ea713fe0246a3621a8f9f4ff22a8b9d6891e5272127da4e51c7b8f8da7167829c5f8ca42fb4e4eb1214490a3c91b2773acc81))
(b 116
(k 0x19428f0d32a360eb391c5ceb323ca520443e268da2e40a74913cc7198a0ee4b9168f444dd204ff52922384a53fc9ca06a8a3288c6d3adf)
(b 119
(b 105
(b 148
(k 0x3fdbe95a3f1514f45cd68aa4ea29268eb3d1943ce7424a1a3228a3a214799383cd0d192a61301)
(b 159
(k 0x4b9c46726685184cf0cf388d23e8c242aa4e7)
(k 0x246791f485037a76466e86f89d1740cc623e221e49345c11809cf5d21c6fa4e49ccf0656f9fe67a1e33e4f5931a12738df45d2710b1939d0e2750d33e2269)))
(b 102
(b 97
(k 0x113594e47d20c23481ae8fa34c64ed39c0d7116f9021aa323ea3e449cee1)
(k 0x2948d1f48110e529da3eb74e1071425670111a296fb4e4eb59902488fa7fb9c8a8711f4812247f246328880e2f354923151fe7276a0acf))
(k 0xa524e88a74dd)))
(b 109
(b 125
(k 0x27ced1653924cff39c89034d0e12739fe3ca4e2727799c974492d48527475194e51138a36b13841c29f3ca4e348ea49821d2669164513b61251cb110e80b852149ce2ad)
(k 0x80c247146c9c90e4f95a3ab9c73))
(b 89
k0
(b 91
k0
(b 108
(k 0x591a46d2247924c6f8a20eb151bcf2498aaad1c4810433a8f637926a90379a4478a84465a81b7cff8da2e9d)
(k 0x1471bce2cf18428ef338a021850d2a4e733c7184a367503aa1d33404792148cb9e4e1e70139d193b50d848959ce753bc20cea538da3cb3ca546e8e51))))))))))⟩,
⟨(b 186
(b 113
(b 66
(k 0x4546b0f3574e74296648848cc2852cdae8d90cb799e7392237c6d245392cdae6ca36370aeb7d9e39c712b490a2adf424c36ba368b0d6b7ac20dedf3ed176794e97)
(b 90
(k 0x4e59a0935c571ac3a46f11dae272d72b8d68b)
(b 74
(k 0x1dcc4572049d37c44dbe2b8d683b3c1162a7e9f68da7284d1428e463e89259a723683e4e8ad1c4df30d16d7)
(k 0x35c5751515014a70818a90e54864a9c8135c7d184b32192214516668a715c810576fb3c9d5852e3f))))
(b 111
(b 86
(k 0x2f86c1e54a568ca3a99e669666c8dc9d2b24f86e0b39ed657d464a18a9115f5d24323ca3)
(b 77
(k 0x5c1f309ed3e389f62b90ccd021c56b2565475859aa1922399f65f275450fb668a68f)
(k 0x2d549ec14e7b9c99e79244851c40e2b32f94a6199e4f91e09edbe275d4b5450f32fc56b2510be3894647c449d)))
(b 117
(b 185
(k 0x2749143d4351cfb0cd509f64897d454240df3356a8a47837d6c591dd3adf11a3d93a37a8aa7)
(k 0x4ec9d2b09d93c4d2f3ecff4248f27d1d15a204a7514cf15c6f9c8a57d8df35ce7514cf29c538fafb28d1c939fa8aa8e8786fc6df6aca127f91e7524e6b98a379ce5391e06f54c9d3b11))
(b 109
(k 0x569429d51ceb15c7142415c7d509261da3aa2a32424eb53a86e71cc1edf6888ead706f5649f44487509594c54575891c4df6a185beb2ad284ff286874462ecf)
(b 116
(k 0x52a3c2f91e539bf1b28a429fe53b9c0f6a71f851c8c87444753782b8eaa15151e9d)
(k 0x29cf652945230be7523c9d1454586e8703cc6dd6938da4e94248a126f19e6f8791f46518545093bfc6f4b8aa51b5c1be4643a755a06f4bab4d920428cde9d2954ec5))))))
(b 178
(b 109
(b 201
(k 0x1010a7808fe6be152b3fd1d0cf10d01569128e96f1730c35e7238a3aa28ea439391c4ad2a4d928d6f09)
(b 180
(k 0x29e80d1c16e8789a6691bac710874e56e80c24a3a72b4aba38a46c2a8b1f)
(b 215
(k 0x1174f4c33ac7116b438e2a7c4c1055a508e32b2569e94261bfc1136b8bb0a614e28e8b72751d35c1d6b298a3a38b3d85515431f)
(k 0x750758fa6261ac2b74742b2718fb3c61a128fc048f986a38e28ba7a7fa5789))))
(b 165
(b 117
(k 0x14311c0b13554b5655c56913a90a7a93a5a2fb2750e476113a9da02a99d693cc41e501998b24293e315026c9765b85137ca12053b59)
(b 221
(k 0x24ecf5e98a6496aa110a6499e36ab41469e5083691d092850eb72628bace87a765ba7a8da12bb262be912afa86b38eb45d272267a87a769d)
(b 52
(k 0xc0c453d4ed014b5655c569056d75698897619aa1bea4f310db8099e3f8fa27576449925393e27b2750d533cca15b90359)
(k 0x18913a5d88f115957143c4397687cc49f4ec19d0e4e97a6093f5909d88acaa791145cbb98a769185bd0cc92f4c5274a1306b229))))
(b 179
(b 111
(k 0x2945911ca127411e62a191287a974f10a6c94a6793b3d)
(b 113
(k 0x33d8151423ab55b28680c2435e622f94e87bcc7d0d79886bdad4595ab65290a10b2b6053f1f59edf)
(k 0x9d0df4e9b21e4812247d2449f67af4cd294a2a62a3898a74cf88a3a80a46b509d5e982539b252b142393e2d66f6294e66a1ead)))
(b 116
(k 0x23ea149d2b50d093cc7143c285e6849674f459e73433cd0944c6761c0489161448571bd42878571ec6f1d66761a74277272853a84867529e616724a1e6717c8121586b7)
(b 102
(b 207
(k 0x8103b0fec2879869da749f0c5b0a728888cb7cf34253f5db5c1773b2948530cd9b38c311481a9a7eb7)
(b 221
(k 0x227614c51f3cc569766f98b19082759025e98a64a3656cad090879948d144f38c9b284adc4e9d680976628a22749f21502c3)
(k 0x212ad37c891f4bd08543a12b72ec2053e22a1e4e98a91b0c5651927f0a4652b2193b4ad2221f673149f48d875d)))
(b 111
k0
(b 193
(b 117
(k 0x2b245a5650d55091224593b431f42ecde4e862bce0267cc44f9023e8de5d91a30a8adf)
(k 0x509f422d9e9d234850df958ca9e87550a3246ad5093cca3324a52569ea12bb08b5a8c23390e4e98a4f86722c6b3350f27d3b51493244dead))
(k 0x1d57a9d048cc5455eb3c57474d7204a514a40840c449f48c7567a8a6bb0c2bf614be5687a7e205e68da12bb))))))))
(b 170
(b 165
(k 0x13311b509d684a465847b5be4f3d16f9daa293a465d897b7d27ae891976df49eab21)
(b 102
(b 202
(k 0xb33d8fcaea8c1ec7e7927429b346303f40a2c30cf6a397659a9e62a467f)
(b 214
(k 0x8690d54e754439e5e99a4f19186899cea79166bac23ecdf49d6195a3339)
(k 0x14f466a2908de0fd27405614448b232aa97e7297093c8551aaa3a30d7939d4f0b25d8099ecbb2dcdf4247e378377d586727f)))
(b 109
(b 183
(k 0x16f3ed1927b5d51ccd484334eaa3a4745)
(k 0x2132333d1107b28c04bb14289a1355042bedaf4312b4253380a1e75bb448e86a7880c752184a76203234662628ec3c06567105f3c93a6689cb34ae0753dce53d274feb7))
(b 116
(k 0x5f54433aa29e9acb724c17cf63391f390a987ef27e847a5c67a8aaab4c7407f613586b1dc6f2d46e519132dd1f4752324ccf45)
(b 111
k0
(b 193
(k 0x33e3e9d1428fad4cd28d09256bb294c9314425763ea3e28b2b4254f50c6b24cdead13d2fa02a28c22234f425da738fa8c8889bd1d33d2724f4539e86c3)
(k 0xeb6b2a44454a3ab0cd748ca12b4c9474a2a3a91a22b50b3ce63a9fa461bf454e656bb)))))))
(b 154
(b 176
(k 0x60c9d17204554c55096a849925d896a72c14c47d554b361c041c4a21d8ce3eb9c076b345e72398ceb7)
(b 182
(k 0x10f2cc8998299a9f2345c28b4b8b982619ce878fa99966bb0c52de2e619673b4c350d0f12e33d458221291abf394cc4e6bf3d52d2b1433107184d0d6701)
(k 0x2128badc45eca61c048f24e8f96691a5a999fe9884f50a84adcb34ad1f3fd538ba1efd2da16e8fc4ca2c24eb5982dd0e5dc3ceb425237f8b0adcd72ec8f5b62f21)))
(b 202
(b 180
(k 0x71214911e51723c6728c30d0262a9e918c95d94a6ca6613a5299e898b87144cfb274bb4052316f17365667f)
(b 164
(b 82
(k 0x2ed3330cb727290a4e91a3a39e12a70eb1c626b3095a26494f576849426296717)
(k 0xc345cc521061a2d4ea78e633c4c48626798fa1b76b95a13172421ceeb53ca149e624c4b329e2629e126f85a976df29cd92b4b38b9bd1d))
(k 0x15347d0905ebacfbb58a39bd230deeb2ed660ff6b8491e2d650a7b134251f8bc842134f459592ec4e9cf0145d23608b3425170a15994f0153c22d4e99966bb1d4ff1d)))
(b 114
(b 176
(b 82
(k 0x16e752746920445d3a3396e389664b4e46f053edf695672a22ca72ccffb6ac29ccb43fcea41a2e9c91637cf42ccea2748146dfe538df55)
(k 0x6b2cd9e73a725b93a378ae15d55564e647d74359164786eac94f2d0b6c5cff9685da44853feaa4b4ff554d61334ee547d45cff2de6267))
(b 180
(k 0x1b3311f48084059f2d5f4808e35d2194d4f4bb3facc16e85a6810c9285968b7ae96aa7)
(b 184
(k 0x4c57330d2b584e74240ff898b849d0e7f45d237f91699cf42a771b696d625795672a98a9b2d16e879ce5659551c8b1cd7d48e2647d7444e5a99aba13b1b48d597fa1355)
(k 0x50e03315b54d6242ce2e87d6509127c6b4a9995522e22f7b49e378d4f662b686099c8b06ea730aaa94e7f9c83feb2cf43ca74c4596628fc6ce74265afd))))
(b 210
(b 82
(k 0x1fac3444a1484c52dc4e56e918bb404c58e861c4d094ce422ecb730e22a713a8da029198a13b5730d092de2293942ff0755ba4667850c3d4733d09909da5da0213aa12dd1b4263a16e7142622b3)
(b 74
(k 0x203315648f83355a509771b988ae9eab2fd35c8994743d665da6611475565232edff214246094e25aa330c678d9663989729cbb30c67808df29cb319daf11)
(k 0x1cc1f4c51d29c67574d7404539169683e2cce65b8b722ccf11)))
(b 184
k0
(b 218
(k 0x87d4d012631742414d6f1935d3d2623e829adc8b8b861add1b48ca509773a2ebb60c7414eb74c65a0ea434046745e3aae88745c2dc3eb314c7d19e329f)
(k 0x2ba8b96653c442ccff19086cc8cf1d07388a323391f2d)))))))))),
(b 99
(b 125
(b 88
(k 0x39a7c7d2cccd244a72a424552c31b6709e6a2a6672af4c9)
(b 76
(k 0x27ae1127495c28daba533ed454e52d0a9669e66c9ce6fa667f984f512e5e91b10199a3ae12228eba5033d56a7d11f809b28b952b3)
(b 94
(k 0x17f252ccdd29c9104f498ea5a8f64f98a5980e2878ac7ce9588ee539f4c9)
(b 124
(k 0x1473fc9d23c912fca92c43f92254a9cb3027c956e539520e127adcc52a4c32fa4c309665393a478fe14e7154853c54b13fcb3072ac4c2598a653c949e87)
(k 0x61a9cb53fc4393e5aba4b3324a911fa293e749f664952999261395a8f6a72ccd727c4993e5a966538a9fc117799f4fe488309fcb34f8ee3d817c533f8f67d2cd6a5491ee1)))))
(b 77
(b 203
(k 0x2dcc32e4a921ecb2d4bd1b624c971c4a96197a8da965fa3ec1061c257e3da465aa3eb3115424db5f8e279a02999f68da467d)
(b 167
(k 0xb9a371f38ce732c1863e73a9691acc7118292a2a2f96e1cd7a4549d39cfaff)
(k 0x276a5c251b55d333cd3f49c84a4eff2cc246c3659ce6c8fa59873c9d094fc7d7f95239d090c32eb2c65a7e99bfcb710e3d1f)))
(b 89
(b 117
(k 0x7128b04bf29c19a8f609724b5163f94f47039afe5e45a8e478a2cb)
(k 0x3ce8f4b1c4db15451d8265c6c7d0c5539c2548e65a9721475cc34f353cfad91197d9e64ce1e22acb44cb9978cb454f3087c558292a7274c4e8ee3))
(b 65
(b 117
(k 0x28c9c43c5d1b4244fe1e93b9c3d4e122c73c788740e2ecb2464586fc8d3b60996227238ba9efb)
(k 0x14b0d45523e1a8fa999725b99673992ff0b98c9ca65952799b6e3091a03336696a10e80b349f2d59610f15154b58f848e2e7d19552b3))
(b 119
(k 0x1093fc7d10e7f8da424db3e97e91b649d10f73a5e919f68b9fec3)
(b 59
(b 80
(k 0x1e71b1f49d1b4a92c4bd2dc232e76096e7f93a36952e30b73e8be4890e399ba47a365493ad907f9b4fe328723e8e74250f47d9a54acc73892a39fe3649d51ca932cb3919b6c3)
(k 0x713fc6509139b0c891f47f83eadcbd2fdb20fe651f47317d6604b9dd8271245869305b9fc736c83994c7161916649669f06c9b66551827994bf3fc7d49ca95993a478e222a7132c533d58687))
(k 0x1ccc90ca871fc9d1e4d92cc5c89a4e8f2309b2599ec4e96693060c661e0f719809ea749f65e9be4f926116c3364b52fccb9787db0cd928e2e45)))))))
(b 111
(b 100
(b 109
(k 0x8b8ee7d05a4a67d8a8ee87a1c9d0611d50e3c8f63ba1ecd224424ea3d88a984eb384fa32aa408e87448ee298533a82334b2893f0900ea1ca3172a4750a98abacfa7f)
(k 0x192752247152ca91e4e71f4bb22a64a1e7d8ff4e8eae30712e93a3f8d23a8f27f8bf385333fc712a4fad9))
(b 98
(b 148
(k 0x21c59a2e79a4e51d871521280a2f1d03eb64a25950e3a9aa80c6410d527f83d8e2511f58646879984bf464eb2514e3e8e23f85f2d91e212a92249145c8f2341fcb3849226f9f4a711)
(b 130
(k 0x771f5723a8911d451e2a7da0ac31f4468fe8ba4e5facca7190389e59e4893a59ac4ff)
(b 112
(k 0x753242a5178c88e58b3c115123a8e27f94ec323414cc246a1e8bacc19cd930e12679226f836697093cc67b7cff24417587178a9d2235f67d)
(k 0x6e8fa6194c930f399a1e649523fba432566538c913c7f6b87f49a72f5))))
(b 92
(b 109
(k 0x6199c5b1d2a9464e5031448ea3ea2e728424be671d465548f230ae43d8fa0cf0f262e93b97e17e75424611153849e7d2fb3451cc3288791d6127399e1a8fa0bb332a5237597e7f)
(k 0xfae94546729ccd234449b2328e23a83051267194751f67894e878677491e7161aa47f07d1963ea3c716697a338fe9d))
(b 102
(b 148
(k 0x8baec6ca74b3244212513fdb20faa959a1c30dd6a58e28d)
(b 160
(k 0x890d5318e2872d461a3c6c99e61a448492265a3449d66739866c9761b4d92ee2e7f)
(b 178
(k 0x272c34391a6314cb1046aa46d3d81f45f21c654930471439b2b902fb0cff1250914cb14391acd0cd2e8866b8e23d8a6266df2e44b24471366327f)
(k 0xc382a1c8d1e4d9067a3d528793a4891acd08d87966449223c93ad5))))
(b 97
(k 0x3e8feb50e13ea1c7719ab10ea19ae31c4ff1b58230daa658fe2d9b28f)
(b 78
k0
(b 103
(b 90
(k 0xfac32ec8d19ccf3c4cb1fcd5)
(b 86
(k 0x1f4454a6b338c0a7091f4eb5981e9d2893345f1c53161b04cf038c659e8491a719b20e3190d53062a7da2e74a1e5f6188bbac5d364e13eae45c87d334d933c7138e2a2e5d2b1)
(k 0x589826715c4f2d443234bd244cd05f3d8fa4896a7f)))
(k 0x1152e4d5))))))))
(b 117
(b 103
(b 75
(k 0x354cd314bb22c9f24c870a29f9d66fa0a9d11343922ab9f675b3c438be8a889a4c911d4876693e21e9327daa1a52f4fd1538d170d)
(b 90
(k 0xf69129c66a1c8b17c37cc22e91673043984a766913184eb6a8fe33465459a41a5b689a467d891b15d67d)
(b 125
(k 0x6153a1c651cc14d0e75a2491)
(b 174
(k 0xfa2fa1c8909f3e91232a2c1127324d724882fce493334ed4599c0beb9459625393ed5)
(k 0x3ac4d37ca70ba878ca6f84f5e76b51d231d53175c6c0cb3a85d44a5c9327c765e9be12f0735519097759bea18fe4fc54be18c97244932e54edd)))))
(b 97
(k 0x759a491224bf12f3eb7c3fca23892297a2ed92ce8b9aa538a26faec28689608faa79be12328b05253c4c91f4e2fb1172e8e2038af5232f3ac891151a115759f72350c7f8fb170e275cbca2cb)
(b 91
(k 0x1c48f17e1965f9ac613547d268cb6f99e25ef523ccf35ce738a7ced2ec59e366f8e28a8a3ae61a73ac433c7148d093648aa391e87891a348f65898a330f3145133dcea7)
(b 87
(k 0x17e659d673a1eb3071608e6769fe0eb4733d2f5a9ba17f093ace743cff59a5c3ecfa6a97e45819f2530916b92fcbe7f8e222c9765a7cbb)
(b 89
(k 0x144e634d9c17eed1c4c217d964583bb7566970df6a85f3091e349961a48705f7aa1a969be6aa06735f843d96a3a4681a4a7325ce29f2ec22e1a22a4e849761927b1a5966c88b3d4e2a7)
(k 0x4244910930a5c1965d5994e5d96a4790932c512ec714b93e7d))))))
(b 123
(b 109
(b 81
(k 0xba91953090935fc5c8d0a22e95246846a4c972d57f1f11586a36eb)
(k 0xcd27ca929ca32742994e4e9fe738be35a1c9714e548ea49a24113093990917c6b878d246dd6918146c928c3d271a4448d30947c6a8d))
(b 89
(k 0xcb0f2fc7527cb50ca1a93a5f97a5d8fb1b14660a4628c972456a5e8f550d47434970e2a35f952e3)
(k 0x38d4e3c92eb51c647aa47d05ac6d2e38a1e3bc791f51b13cd519546bb3fc0baa7669525ea765d8ea9d)))
(b 102
(b 81
(k 0x5999f47314e744cf30ba799b6a1a27173fc335fe79bac1bad91948d1155273a767f9760513fc642eb34a3ad5670908d7793a08b5d98b153359edf)
(b 75
(k 0x10949dcec90c5739de6c9e671a4444d9e4796284aa4424da229c66ca347fa3e6ca743cdaa70972a79464586a358b9385156f96273846a2a82a7687ad66536612bb)
(b 87
(k 0x11979b24bb37c9d2c422b1f2e4f58ca2647b3cb33fc1b6352d50f5d952bdad69d8aa1a455234a92d5667fc240ab4b8ca4e5a9d6e7)
(k 0x369e6912a4021a5aecc53ae128f8a21ec8f1a48b47d526f8b5087bce3246a3e6d952c922cd9489949d))))
(b 108
(b 81
(k 0x7fae4cd2ec893ccdf1c43a926749aa3991250cf3266ff46c33d6a6d8e23ac7d2ebf08fa3db277a369110d6c8ca8d966a911f8b97e5a952455be3a9f69d)
(k 0x3c9e6489943053adf39cff0b9489263a9b2399824b9fe3fc694e9c4609de7f8ea1d2611a4ff6796689))
(b 114
(b 103
(k 0x1ce1a479be6508b8691e8910e478e6609c41d6b9869e68da268f9f6414e27d)
(k 0x364cf45c629f4ff08d47cfa4f9fe739194496ab32ec37db67f9ca5aa260e6ff37ce28c94f1c41457e489f65a85138c7cfa9d))
(k 0xe2bb2d4c108b3fd3e4697e5a93a608bf0bf4696a76a470945cff59976891be4f96a7f98a4e9821beef5d9ce22a7f84cd46bfa19db09599e67d))))))))⟩⟩⟩,
⟨⟨⟨(b 105
(b 86
(b 100
(b 115
(k 0x24a4f15c3d62a37a4a2b91cf9036cfa8cc949e1649713c4737b5c494b38c9b67f9e2229969393e3b08c8ec9e2d8de31855235968f)
(b 192
(k 0x37a4b0d3e41bd929d27c3952787b9c514ded718a8f)
(k 0xcb50c13d66649c44d37c778ca38aeca506f92a2e478760e2756a865658714254349d661eadb23cd77f9a41bdae8a9aa47926e11528f9b68c9ca7f9bf1b)))
(b 90
k0
(b 112
(k 0x8accc11af539e9267876d53fc355eafd03bb96121dcfa8d88a9ba692fd1b3a48e989ce930b38a82fa8ea6a3ef546cdf39daa869f31912537d1a49c71071928fabf46d16d7)
(k 0x4c4fd464f93943b35c8c9cea49fa708cf1651b1267d394dd424e726292a8a49c64760fa8d0e2649ca8b5549331432d7e7f98dae97))))
(b 66
(b 92
(b 124
(k 0x2b27d1d62a83a46aac342ccfaaabd462a3c92b9c8aa66929728b9252fc7532c63a3a462567548d1742566dd)
(k 0x72a367d119ac95d72aaadd4b91e78afc11986b54a23a9d283a4a1447d738512f2e52cc71565236eae4c5))
(b 94
(k 0x334631c2318ae479ca8c837cfa6566c6c4652266b9c4e6625c9ca0fa3aae4e50e787a668bcc59a8ea32dd16a028d0cfb153a4234fa5a923252d88d45865b74c6d7)
(k 0x1ce3bb3427827ccc7b32d9a788c28f4549f1ca98a927e9c246a2ce93540c651489123494a39cdd4c45293108c636e9cecd176d710cfd458eab9)))
(b 90
(b 124
(k 0x45ce491294ff0df3aa8e5292325049c349e378662b8bf45ccb318f60c62baece529516dd)
(b 100
(k 0x144933e87d3a9926591a37872a946f5d98a230469d463394fa648de6a919394d5245766292c47cc25d91631a2e3798a6a992dd)
(k 0x7d3d4cb3a48b1455aa4ae1374d511664922286691bc6122cf1444ff4b98c13dba93)))
(b 78
(b 146
(k 0x7137d3141e328ea5c8b0691d526258aa4293a5091648b34f50bb929ca62a2e59834acc752ed9a212b34353337d1f45e32a3)
(b 56
(k 0x70917451193e9aa5291666ae413b253ea0e8c9ce6aa5c9f)
(b 46
(k 0x3a4d54888666ae4c92949d22ce10de3e9226a94a5d9f2a3125599222cdaa529d293)
(k 0x669e28ca4c8b51cbb27cb50435c9268ca44c906fc6ce95c93e1e24bb243f5d4932e42463e519be4592eacb54cd3a49f9c872a8cb9274cd1318fa2ea3a326fc6e4a23))))
(b 94
(b 48
(k 0xdf31152cb47c39e0e71424164dd3a90a468f2a509d2599e73871394cd2d6720eabf51d311bea3c6cbb39e4a8885663272c95112d5ae0ea934e4a335d191edba7d)
(k 0x1796c3e9bc930fc8b18ce927c36cb61787e37a22464c9244e24456a72c941f519118c6dd))
(k 0x1ba7d2244704ea726e8ecfa488df274c90db2ee4a6598a64a4e192757288ed7519bc13d9a70992529313251112ca5459226bad4458f67099e22cfa52a32499ba3745b1bc760dd72a2dae9f))))))
(b 99
(b 110
(b 76
(k 0x3e555515391c50d0ff678ee3ea3e868ff47a8a38897b8ca92cc7d2fd24434be2391e7cc0c928c286996598e23eb5ca39f6102b3234e28b9fe4454538e1a2365f1c50d3fe4653)
(b 81
(k 0xcc12c5f3a88e1f92ecd38cd70de1b896a34442745f1b8ee3f99e6b98c28a778f8c691a227fa1a2f93e3ec4d33cff1c4fe53)
(k 0x19a7b0cce311e91a1a7194cd744423ed714cde888be47e2e14a5317d9691)))
(b 112
(b 66
(b 146
(k 0x1d64a8b9667322c49d666d8ea930936cab2918144f747598932cd2b3a8c6cd)
(k 0x11f3fc668eb251fcf945c8a9668b99aae8e53a5157fa32f526672a4a54a2a159929459a31a330d1ca3da323e8ea31926166511d59ae7))
(b 78
(k 0xcd584c9294d70e24f9d34d4346fa1a4fce4396368690d668e28cc94929e281af224b5938c8d18c52bc5038f9453edbe49d03335fe73)
(k 0xdf1c49715c3754a7ea326b87b45cff24cd74ccfe7891c630dd929ae2b31f3fc92a1a7fb94df35ce68c852bc4c91f4b34c40eb6b599c5171456db7c529ce40bfcfe53)))
(b 109
(b 124
(k 0x1f4399ba3f8fb2fc3548c4945439974812fa4c531266e8ee174a31c45e2587e3f81fca2409c4a6454be87)
(k 0xe529a2d190538c9fe7f35c2fd272a4a62f9cc10ce23f9fe8c8be54a5c092bfd450b9bd15728813f9ba548439ca37a4e2b8722e8f678952c91d4e2a3))
(b 115
(b 100
(k 0x553fcb26f32c71364729b64e8ba7d07d37c4d378e26e8fe1e2659cd1e8d1b63e80c5be912346121c7d92829a4473789fe75)
(b 94
(k 0xfa931d43e916d723c9d1224398c0eadf478be0eb1b27418ceecfa48dd81884b6dae73)
(k 0x30a1c08cdd929dc8d2943ea367a9ba3a97c28996498ea6781d48730a94a6319168f03ab7487434a6478be7f89644487375160db45d245647f6d8aca95ca3a9ba5340ce69f)))
(k 0x19f134f94c653c4854ac7d0858997cdf)))))
(b 123
(b 110
(b 101
(k 0x399fc4717c8b2368685e3f84f94d0d6b8970d4bf1cd1d48d0d174761ae973d4cd2f9f438d46258a62f9c2459451fcf90fce63a9dc0fe5f6b8f612ca66691624a3b17cff434e68f)
(b 81
(k 0xfef523c1aef539a2a749169f2ec5163e8ea6211b430edae9703f8ed6612c6f1fd761af1521afb3e457e8a7cc7dc6a3)
(k 0x25c9f2a438d1e3fa4a74a8a7c8ea8d13e3e42f1fc77518be4b869224752349f2ed1ec90ca3b9021947547814d46e34687725d7691)))
(b 109
(b 100
(b 75
(k 0xa237a048d25c0fef52763e6b9f4204fe1f2511f53e7308a94e1a05f0f7388e939f287)
(k 0x87a19fce5234a925c179929393e3481e238e650cfe669dc14cde4fa327c84f1bc770eb24a7d11868fe6b8871fd11234d7334767d))
(b 98
(k 0x465cad525c7f1cc394e6499aa98a1a6ba323f9f407f93b76326b91606a7f4145308cf923e7d3ac2f2a4e671)
(k 0xeb0bf178ea5f1fc10d3ec949e3f909435ba7f9dc50cfa2f82f8fb430d5193547b1651a7f9524647b1a45f22ca191a7321ce297)))
(b 103
k0
(b 113
(k 0x4394a971ec531c41fcaa3c9224693a1bc4b3543b0716b8b27f244fa4b852c65251f49133472a1cee43c3b2347f0818293a46b7c464651c9c4ff3349147a8c5f)
(b 101
(k 0x30a1c7322c0b6d746a5c750734b86e94c73274a335cfe439dc1cdca3b8349fc7d1cc87518148be3a9fe61668e3204771f47da4e889e26921c6d0e64f99a519451a8f)
(k 0x232dd1cc8f24ea308f468fa10246cacff438e20e2731dd3e4ba74ef))))))
(b 81
(b 110
(k 0x1257d8ec4d17ceb1c450df6e70b0c562e97976ff12e0bfa3d0cff48d175991e5d886c452322aff494bb5292309)
(b 112
(k 0x8d0db6f9fe8b9090a3d0e82df3fa941768b9bf433fa4a868e27fa8c9107559a2e6f92221ab3469258c81468709245b69f)
(k 0xa3b7cff10e08a9d5b73321dbe898e236dfea345c11a8f494871bdbe899ce8b9febb27c25e268b89f0e24b94a469165197649d0e12b3)))
(b 87
(k 0x5322ca32128c90922cfea5234bf2ec9d1118b93a5d87f1cdfe73ad4424735a81c612dd47d2e7f93a458206867f234b51d51951926b3)
(k 0x2944694a7fb7c291c41be6f1c64a7f8febb0ff4b8a6b53249f)))))),
(b 100
(b 119
(b 102
(b 153
(k 0xa3bcc8d4848793682a444e5e717)
(b 162
(k 0xa8bcc7f07f4385f54931c9d0755535235bb2125257d473ce229d8fe9a8a4bcd294d47f2062ef5)
(k 0x245529abd52940451cc6dd1fc2649d1864e235d68b90213327234a96e964469024882ebd4c9548fe8f)))
(b 82
(k 0x1e68137487090c1501474e240899202712548726c81938939649b26ad13e4878baa4eb11e8ea1e80a5a2549d374834a62a7c81ddbac91cc5326ad121e421531d405174d5eabf)
(k 0x1ea593ad0139d1d1299ca7aa9ac268a030708ece5e64da4293b7441d8296a02949ea90a3c0f3478cf11475ea90be426e3a5f9ea8a8b27ca74a9107799527a88ac04e211ac14b5214751e93)))
(b 113
(k 0xb5249f41251a8f16411f479ca2a46936914046108f8ea5283a2a5a9f24188f4da04152838b8f229e549e67d26c871522771141d17799373940a9c26e3a0dd8e88f41e727d5f8f24383aa6d027f)
(b 115
(b 82
(b 196
(k 0x87c5c3762a8ebdceb0991d74e989028ea6a8bc1c075a1cc4838aada0ea47d0e3b01)
(k 0x2590e63906204c4820737899ac0551235a240561949bb1508eb45358090e0ac9c6569ec551d7bbd50702cc3c7d759328b90f439a208a7d20489075a19c4a1a1def21))
(b 77
(k 0x111304393cc631cc8796a8abac5463e5aa0e6e9f2f704ab462a5aa5696a5299aa301)
(b 92
(k 0x23c11ef739838a630123da243aa4591f4f913283bcc11e81448b2438fa1016893e81388ef35)
(k 0x23a41a0447e22758e28d087808f93cc7d2d443a22f709aa2f2d54898aa62a83c05027589c91cb54c86741d11068c1cce8791519df32f115aca0e8e9f288bdd1a89))))
(b 116
(k 0xa2f7404751ee3a9662249b4ea044da4429d27454c641d1a5a917454917c93699)
(b 110
(k 0x2341f275388a230a64eb105404ea979d67b8fe81054c74f5809f2a88f9234f7909d6d1)
(b 109
(k 0x75b25327f093a1c5d7baa414328b45ee4c8993a93a7108ac04fe7b9522929ac04f93ad1d2a47aa2a26f154c6027f9d67f6894e81)
(k 0x3f9dceb25c9f184a93dc1fcea469d6809ee8aa0406e7f27d320a3b44a29ba4c24e42ab1498ac052907f8392724ca78b93e9944552c7)))))))
(b 148
(b 103
(b 119
(k 0x14f111fcf72451d3443fc144adeb0f1ea68a7a388b2949e717)
(b 113
(k 0x47d1c879ef370b23e9a248c5c4bd1b43d29489ee8993d3dd0f11d2f9368f11e8eb466e12339164d121c891f5353ce2e7f11347902a7)
(k 0x3266ef733c9909d4ca224084ecf47d23cd18b845deb2d4dcb3244445eaa713728a8e8b8e24f5027f7baf44590745c930ab89aa2f72d86ebf)))
(b 109
(k 0x4fb3c9d2650f2ad1d0f782a0e8da5289a1e28f051d51d43cd127cff9a9fc679ee8b84760acf264eb45c33e0a71275229b)
(b 115
(k 0x13ecf222115b0a56f73fd0f559a23453e8d048dce3a29f114f926f3)
(b 113
(k 0x7f44cd4a745c99042c45029b)
(k 0x1c5ee8d11595a0e3ad1d3f93e79a64489927a92e2653ac5344275323c92e4290248b04cf0911024c98a3164f0712293c4462a4e4cc5c48a42829078aa3e8ba2696a1eeb4e9eebd)))))
(b 160
(b 103
(b 179
(b 82
(k 0x2528f585130c7aaa524b58a5acac29ac794a929a97a5a9768ebe449d2d3998e5a9da44e72d1)
(k 0x63cac6724c76906399261ccbf31e5622da32d2aa9ba566897b1b0c77c92e559125d8fa6897a912d444d12b3))
(b 167
(k 0xb68323a96a669398a8da236b43c2d9124b8ed20c9731cfe4ad4f5529e2cf271db1b24e7a4566e6111b50d0695a6f29)
(k 0x68c74f9041b467278a530f11d47a567c8bf89b14cf0da0832dc9c9d1cc976292b2ecbd33d2259a3711256256bf14944c9d1b29e2a4994750c399273d87a6e0b393d6493ce48f54626f7)))
(b 109
(k 0x730d6ab1d4f726a948d676a5c47e2a80a3a4c9da9499e10f5ec044ae1f179a85262af74053943ced4747513987a3a994a64e7f30406b9490c733a91d689eeb5)
(b 115
(k 0x1cd1a8324d173142a2f74d62a7c97a4793b45de6256f7405174a51d3b45d6028b9ee833faac445134584a5151d53283304d13dd39274b61152da0e3613941c75173e51f484d144d153dcfeb5)
(k 0x2529ca656b1703fc5c914454ec52268b932308f2629129b922bb3dc22271314f34ca027b8952644916c8d2756ac9))))
(b 178
(b 82
(b 196
(b 115
(k 0x164d154af4c70c554966638ea4c96a7327c0b2bd1a9434a9e63ea4c4e8e6678fa5d91b33d6a83)
(k 0x20cd929cbd2ec6781aa04af93267984c92d4d923529a3880b1cb533e6e33cbf98a5ea6e5aa575f2ed358baa42057a9488133cc726c991d4eb2d4e6b3))
(b 188
(k 0x143a3c1c6297640922202735fd3c5fcacb50d9399768098b6111d5593e5d96af9)
(k 0x62b7506a92ecb32fc631615f9529387bd84b526cc531d1739c84539a2274a72a4d1a89160beab31cdd29cc590859c84951f4c549805eab246f6f745cc53990749)))
(b 76
(b 109
(k 0x2ada27131cc127c471d46b1123a9f2359327bad41151235a6c93)
(k 0x132b19569693e4e98a60b24bd13e1069d1ac9327cf7468c6445e609f2dc44752249d4e56abf08bc16b27c8f98d8f71b4f94492211b5fce41ee634067268b1d26a9))
(b 94
(k 0x2a4bf1226297641d24c12ccb529e54ac2599365aa56609e72909ec5c49b1c814dcbb54868aa57e648835a9823056739)
(k 0x4ea7249a523192979982106751acc15aafc9b29c5384aa4868c04f78da5229d292d4d124cb622522a904ea529b4497e4890254a7249a92b3))))
(b 184
(b 82
(b 188
(k 0x62aa5134ad1b474ff17e8ea1e2a58a5d9cf07)
(b 196
(k 0x166f74d5172ecb514524d669a9925d96a2a49331ceb4d4e726eeb0526e2445953d52599cf07)
(k 0xa98bb44591d49127cc509f649525ac142a6be5992f0f3fc23d8a414f902fd0d563994368a27793fd7e4d893bdd7945cff59a4c1eea9324b331cc529cbb879267f8f72a4b0afcc92ed4f3160f49)))
(k 0x54af5450a77bce4176a92d5f3290f92fd525e966930a7629528d922949665f9072fcb55649f314a939841d8ea92cd2697))
(b 190
(b 94
(k 0x1015f9fc0e30176accc12eca71767698262a6c9a830a0d2909f639022ea4e599925d98aed80a267b853d548f4d622a9)
(k 0x204993249d31cc108ea66027b9e28889ca641ad32ed374f14dacc5593e1da9ac04fe9484fc451a78afc272bd41a524dc4d5a287a3a949294f91f0144dda15d31474a74a622a9))
(b 170
(k 0x2ec28a7f478fa40912b5244933049b0da4983162ebaa3cc743cc949c7d3f88f314cf31d222fd1733cbb2d636a9089939521267717c7d1d49b39cfe5396ab3)
(k 0x11b43c126a98294e7b882a3cdd5d982598bf43ca939c39d665fcde031d3c42d53e989662a5ba23af39a88f3149133cc931cc12cd4f11))))))))⟩,
⟨(b 165
(b 124
(k 0xd520cb719d0f3741fd364994e958d64a9ba26b1b494ed3f4e74a42fc1c4bb7542d9051b256ea38fa4a99612e4dc85ce6eb14193295b92655ac273a1e67996e9)
(b 130
(b 133
(k 0x222769267eaf48f224c910b48d8a88a365594e6e834a8cab2051b3746b25d76a107ec2d353f9561da47384a323d36b7)
(k 0xcb485511d40c953c2c67948ea6d8c96ea370f10b658fa639361c3113f50b4b4ab374a36497e9f0cb51ba425b0b4e99613b0b325472047d5b92a4547f4459e42c3fc452350e52445bac5))
(b 148
(b 133
(k 0x1fd3aa9a851b33c89254e729c9389f23ca7859ce49adc8d0a323e164692e11b5ebf5353f926d108b2751b5e96e509ce2a71142d2948c2ed433539cfe324bb1fd1e9b)
(k 0x4a483324cf088a16b764a7cbf1d428dfa3f891c849d414bf4559e28d1523d2d2ec8139d92d1028e164dadd920c9859fcbf25d9e13568a4f0b43d114b53a14f90c2d114d5cec5))
(b 154
(k 0x73a77074151351d1f3cd1b43d2308f64a4e7398e65aa27993cdb1237ecb40c99ac55d7591da9188348d367e9b6bb)
(b 184
(b 100
(k 0x21e4b1d416f0b29ec24da3673b64a1aa6639965389aa5dce40ab2c509ab24ba92f4383a4a8a93e2ba5a278fe7e8bc9cf755553591ab2d1)
(k 0x3159263364eb48d0726cd156442e4653ab25d9b22eaa13452541d2efd))
(b 178
(b 100
(k 0x64cd4bb51cab09ada53a55c2c9718a689564bd4c366b2a1a1665a8e53a1e5dca51b)
(k 0x55b25baa8a0c43d422d6a15452b64ac2689272917e1832b0a19499e8326d928b18a9599e65864a0c63304935082ba7f21ca493305a297))
(k 0x214a314788b255743cdd1477eaa66da36a199e75a46b2a4e769ba97)))))))
(b 169
(b 123
(b 154
(k 0x3ce2254a0c88bb4fd073a5c7d43e22549fa758a5d1c5d29687977075659b3ae6aa31facd)
(b 126
(k 0x1fa9724d152ccab30521046c1d0b7393a1dc971fc8f64a46a3)
(b 119
(k 0x1ac9d28d2b2a4b31f4cd024a8c9d1fd4a146715999ee7)
(k 0x22ab333cf148c42dce55b2407f35b268a5b87f28ca54782727f51c1dcf0f11e8a9c22727f384a94b873c65256685d5cf394d5194547d4ad46832363f9664b8d67383eb24b3295254e52351a2a9f))))
(b 111
(b 121
(k 0xa7c2cd127ccf3a423daa465392ec8f3f88f749a21775351d6f19b68a1f0b47d46551d219a5d8ca9b23cfe42888b9d192154681)
(k 0x8ea31fccd1f49d1466692ae72044da329c9d2075739229b214ab24ce9669a2cf))
(b 153
(b 121
(k 0x146814d50b304a28fe04938a5e72272975d50627260c1e1e059a8ce2971e48f1f58a4fa9c28e0e03ac2e42a34e52e708d6d1)
(k 0x9ca5cee2593e30a9cbb3a4a30598fe71669a23c9472543360e689fa713c5111052e339224798e4e9d229e752cc8790428e97598da7129546c5))
(k 0x27656c72ae979538fa8653a8e629b67d46ccf0a9115689aa66cace167a26749769553c28cab6497640a361aa9ca56a7454e13a59ef3))))
(b 164
(b 153
(b 94
(k 0x55656c92440e321858be8ba22c512f45d0b6299288966749825da851b0a33261693a728db4428f2d85a0e66a4e8ca8a27691ce636679d2cb)
(k 0x19290a2c9b27cd91b64d992e90a785a4e8ba36e130418b452454e3f9d2cd14a6d9b2293393a4db3050a0ff2d70891b1483a04e936c9b90814cb52747d1941ce930592a3))
(b 125
(b 189
(k 0x37a2c5f27c8f222e92f42f52a8f8964493e65b545153668a7248d9674a2297)
(k 0x2167f3245391e8db54a7b342a52e45b2c48e8a9ca3670bcc42e4270a5a9caa60d54ed5539334a954c978d8a991c7ce9))
(b 145
(k 0x91b6517a2a52a12551b50c4e51e546369499af3)
(b 133
(b 111
(k 0x27c8f354cd04da755b7088f356864f99a64a3e354cd919fc5da3e8ba1e648bb8597535441e4e749ab5b466461fc19d3a428fe64a3d1908f23b5686a3)
(k 0x42c812551b1945e92e09747aee3612f4528d5345ccd46e56a1))
(b 121
(k 0x15b284f34a4d13a4b347c23daa154bb3f90a43d3b194751f51951adc2a32387a3e88cac54e5a50a3e12b65d14f328cd13851e13e479aa7f33411cfe688ea3e83ab152d47a8d6f0b)
(k 0x51a166a99abb4ac9f3a4c5))))))
(b 170
(b 153
(b 154
(k 0x1474bd1348c28f0f64a0d1f45c93123799b690a3e8b96f294b726c9145cbb36e1ea303f4d94665956cd)
(b 124
(b 175
(k 0x147393045f0854b946a10fe49adcb3169928fe59aa260a8aa724464aa2469b65d9669b)
(k 0x8ba9c912464b946c51235b9222aebac8d0b44cdd629b34509153a5e898ea514413049736455d4e4d92e752464739))
(b 184
(k 0x4649319c365264d9a29ca5c6c98a192c536c91366ea11f7513da24d81c58b0b47d2345c912eca13652ea3)
(k 0x609e689acea48d98b88d36c4299233bcc52543a3a5e91af68b9fe1e09b51b14c932c0fe89a0c7564bcd2f39))))
(b 154
(k 0xd10ada3f295084dd6cf323d6e49db23cd9f23276db0a16c96668851cd4ab1294d91e13b9a966a151dbd9209b519da9cb25760ab4d8bea166c4ccb)
(b 124
(k 0x465e689a169b28d6e65942c91475ba72a1a3ecf28adb0ab5b9d6d9)
(k 0x3251944cd91b73916f213b4216c979a428b0d6509a2909b2226f3366729703a9e28993a9dce52108ab15755bc2d29648a16d890addb2a3))))
(b 173
(b 158
(b 130
(k 0xa2a56a133cc51b208f89b6536a49561d54d4449151adcc732cc1)
(k 0x3253668a9245c5535555255a5450a1499968c936973b4c11a296a6a8a9b260aaa55a36a3068c4e8a14f3f94e47b64d11a22791ea3514933056e79a36e1))
(b 184
k0
(b 190
k0
(b 156
(k 0x7f5bd151b1296c99e8d89f03fd3e8a9fb650f314913356ee113a389920b3c65b27f2148d23c915b8fa4a99607f46db2a11d4915d88d91e3eadccb4ad9ed5)
(k 0x4fccd25c1ba9fb2632d519287a8d1b17619e8b0dda49fcc138487aa6a364a365fc5491)))))
(b 159
(b 176
(b 145
(k 0x14ecf193392450f3148f25c16f64a8d8e47ba423d466099ed5)
(b 121
(k 0x9f43c2eab791853aea6e9fce125eb591e4fa8dcf3916f508b5c3d2f295ce67ba5152de8a9164f91e33ad2375aa14f53355155189cd4d2933dd32b)
(k 0x139025d075514ae9384c565b9c912a445a724b9c2cf2fd13)))
(k 0x4ae2e73992c52ed1b0c94954276c8d3b))
k0)))))),
(b 100
(b 188
(b 133
(b 113
(k 0x8d9bd7b2755150c672bd193cc2a51b3ccde27a32a705ba050a48d9254d1748d527f)
(b 111
(k 0x7f444a51333b18793a6688ac68d9531722ea1927466929095323)
(k 0x1427f2649d1528ba463ad1748ce6b3127759124994e9193ac70439d47f3293a10ef3254931fd4ec509193ac52bc45d9891aa6a640a76c9)))
(b 121
(k 0xd191abc952dca129c812ed1d1235396e1fd2a7fb147fa3a62aaaa4a8615f49919e64503b4c97688a669d9d62875520cc525659b464753)
(b 129
(b 126
(k 0x7149c9d1cc8d0e6b53cca924e1793e39a4c91b0a8ba668ea6215253ac899c5d23aaaa27f)
(k 0x7557d330a91cd334f98253d545393e3f96a939fe205331fd06040e1d06b72fcc13ad1ca1a32659665a9832b0fe259831d1338c95214a373f9e6c5))
(k 0x246b512648c2a3214d90a9d7fa327991ac52a4544614da2646a32549e665aecbf))))
(b 180
(b 167
(k 0x11312a5bbdd2346c43d9650aec62a46a49ee2b36752676c92a2acabaa485250af73150f3264a13b82a92f76093b286a4d950f2869da7f592a5a2d3)
(b 161
(k 0x4be62a1a67610aeccd496590b1b29ea1824327bea054946c8dcccc1a38acc15673055152676b7)
(k 0x113b7a6e8d9b33b0b751cc52edb264a5ef158453d99ae899c94abaca429b982a484adf4ab5951b18a525336c9924fadec323)))
(b 176
(b 129
(k 0x93add3b4053348c1e6f74ed175b841ad6028946cb496aa4aa246a7418b5b9383a9066f5a88dd3d2331552a7)
(b 121
(k 0x14f273cc4ddfe9da5691a022b1ee799fe451ee55a6f1f0f3a4ab26ca76152b732dee2a29d564a749e5753)
(k 0x12a3fa6d1b24e1e3272a50146d33659fe5f9e6f704dd7e6e5995e5896a79952398f38d9274cd474ed1b48c3de4f1f45c48d5248e4ea8cdd093fc29327a9a7e8dbcd6ed9)))
(b 184
(b 111
(k 0x364bb51d3b3acd306cd4e8699c5cff1435a53658a92159afaa2938dec31d093e34f1a49432a6b32313f4da8e99a76276a3e254993840c9c754eca9a1eaca2e91b64ff2fe86f7)
(k 0x2ed1740b6505325230f19da5e8ba4609b68976d907f53b14b518e5ab4ccba98a19ef5945c5aa4ea1c752fb0a742bd96508fe5a97e1d9124a8b7afaac90ef748d17475a65d98eab))
(b 121
(k 0x11d4eceb4bc2ddee8e9e6a1a57534dc21eb7829ee93a7626dff01)
(b 129
(k 0x12742a055f43d6e8dbdc46de6a193a16f5346e4f174ecb49831d31293ad2b0a4a609a230a6621cd149d5301)
(k 0x7fa1a66b709b8e893a74bb80bfca94acf320a1fd5149c9d7ba02cb21e5488bcdd8a14f375d95e287174750f49d3b46cff22e5a50f7993651d175251d54bdd6ed9)))))))
(b 76
(b 188
(b 133
(b 110
(k 0x7fc8c4fdfe958ff34e4689d64f31233896e4dd0c75a46910d348cfe50a663e94334c7d2853b17)
(b 108
(k 0x4cacc7148d1724467a3459a36a8aa4f3)
(k 0x54cfe679c41ad32648ea549429b3cca520c932461c41d9067f255513cd3e43a9222f5350d4707f45c91afc8cf34dadc26d32499023a850d0ea89fd665292345d431238ba4cf354552c7)))
(b 121
(k 0x276ff48d334fcf350c26e265a9e6a1c742ad018989fabdfe0b3acad4a949c59a7ec2a93433ce46d10b568936888a1adefb58d3f57e472b)
(b 129
(k 0x754fa568bad49124c2aa63b44ab24d49544fe48c0d67f4c9566793e508be3eb456ab33cc499065a87f4fa0209d8dc5cb31f659c8da2a9)
(k 0x24f232861fe95d8d435a92679845e364689a36adccb3cc9b9e6ada8648c8c2256a1349d225624d81d6a66d4cc9d63cad5229295b2c4d96a93bfd090ff8ea474359b3d13))))
(b 176
(b 133
(k 0x2451b2d4489a624e8ba74892bd7a6496650d24275515e942549e623f514fd3b4253345c8fbcd6f591429ba360f33abdc9948d172bd6e2259eb1)
(b 121
(k 0x524c14fc7f123799fe959662a71f4ad0f4bea359)
(k 0xc7afaa4bf3ccb53fc58d1a799ee4e823e9d5ad456218f552549b03fd2646a892299add1b15336ac552257593dd4916e65c9d66cf059c06b28b98248a4e2b33352491549e6d3)))
(b 212
(b 201
(k 0x5ed4cb72d47d9e28eb24ff04aabcfb45d3a15f17474f75bb645faa21233ae65226496262cf72051726c45d6f1d42566cf)
(k 0x365234ad133fceb34c4fdb23f85f3ed925f89361d9f5f0d94ad3627462d66b12fc7f7ba3b51))
(b 204
(k 0x3dcc96892a2f9fe345a63faacd912b13af73ff12a0a3abd05bbdf12789fe91ac42adeea3a2e919fe69a82b5)
(k 0x67a6df7273dc62566153514744da3a46a46b36788ed0ceb45c50e83690917be25b2b134cc9)))))
(b 82
(b 180
(b 126
(k 0x535ab3d2b46ccb2ec6999e5aa025dafc2b2d321acc3de82ac96a94a46d924210d512cd36c9)
(b 96
(k 0x5b98a431415c4869485b90cbba2ac2ae8a0a0ceb4a6a2d91416b4fb3aca120486246b790ac22faf120d2f3ac334a6a2c9)
(k 0x337b9660997a299262d93f6117a5f45f1d4a15997e6749f2ad9249a1cd9)))
(b 188
(b 121
(k 0x246d94ad2122c48d364fa42d10a65396e558be286b313332a469d91da1adc315fe8ea566c8e275a9c7da127f942bb4d90c28a67d4c5f4d857eb2bea829da6cb555486195162271d3fd114aea283)
(b 133
(k 0x2ecc72d4215365aa0c4d9525b95ec094e5a8acb096c7f9425993e0812eb14cf2cd4e499a6142d15a81ea8a50d234292354a6cd14456e430bb20d3653a8b51)
(b 109
(k 0x33d2b4749f0b0c853e63952d126c2a4a6538be88884b3d36430be4da3a93)
(k 0x91a4c4320da243b4c2d8cb4cd1b2ecd329891a6d112d486a88b72d45f44506cf0a1a7da67f88517d0655822e862fb4d26bf))))
(k 0x286d90bab2537510d95a956799526297e808f347d094ac95d459f110d957d6e1667557e4279a4c4454e11d5ed45b255916142ab1754451d90916a734592444ab6048b4185fb44b35845f3652749)))
(k 0x2cc83444c913a65ac2b4a8269b052111b54996106a73ed927f967491660ea5fad4f327424d3e5a9665daa5a64d8137554fbed3f2cc26e472b1365ab459329))))⟩⟩,
⟨⟨(b 119
(b 160
(b 82
(k 0xbf4a9a6479425b9cc1da4c6312a45d6ea31ce859525e96e4aa4e1270b2a4bd2ed4235b1c1a2a94b9465296e5e926142a949cbd51672830836992a31926509462f4fb45ca13556f19)
(b 92
(k 0x10b2a4d327cd523c8d2f42f542419a647a2a7fa52db11e5097b19)
(b 72
(k 0x5b51918d293b49f)
(b 202
(k 0x18ec14642849568a5c3b4e631a3c7b12d25cc75498217ac125d396d91a83)
(k 0x54a84c736cbd1ba6098e439d24b9da8c9aa304835e88325cc131ca33a4876d08728c2552e733b4571ec63508fa8c96e4f854a84bf18ed528c9f4182a65a46a328717e6da3246a0d7b59)))))
(b 100
(b 116
(k 0x26c8a91a4dca4f11d3110b7acc64509fe82aaa9a9aa78a0f31)
(b 83
(k 0x34c9526c1fd314d92a46a32a1)
(b 193
(k 0x1079497ea125519344e721678a0e0aeff3ed05464f110d36273073eceb565113c4e71f683c64feb7)
(b 39
(k 0x262f141c285078aca4fb0b778c642856e7d83fa84e9414fb4d9b646a3321)
(k 0x2c8ecfe5b5372106abc61622aff3f9b68388f10d590de6a9fd373116e4da624a9f6419ab290454567f24deeb6a0a7da0f19)))))
(b 94
(b 99
(k 0x304bf3a4749769b13931926399fc4a5fe83b6c485f63a9d29c9da0e62ebdd2a31ce93b5b2a9)
(k 0x2fc433eca53124cc1464833b4e72720289fd26b327239886a93e98276b1c8f17e549da608c6951237d9b24a97e7f982d3))
(b 154
(k 0x15f34cc71114a4e676976988c6408d69b1215ba624097e998d676a4c126a136e528889499d114d952c1)
(b 130
(k 0x1193f98e3181fc87194ccff3b53647adcbf24c6b096bde32989fe888e6a8a7276af4222ff3de5a36a32285b6c1)
(b 156
k0
(b 82
(k 0x3992675a0e40ca5332f424d6e4a90650a0f19267391a64f8ee3e97a319424798e18ea127c7d1dc143591f8ba2c9029b23ce60a4fb4ccff204b32dd2721)
(k 0x1fa6cc72f5330c7499064da0f290c17dce46b))))))))
(b 133
(b 83
(b 113
(k 0x1523f936890d28c83fcdea3384973a5361c2ff5a9da31d52a1)
(k 0x22ef5aca6a78accab2652f324a926c9c9e20feab073acaa4b57ba520a3acc84265d27bce529054c44ab74a526893ef58b9dac70f139834e3254bd5078b9fe2427324d190a196966a1a36e17b9dabd))
(b 99
(b 113
(b 82
(k 0x8c98c989ee7fa0e7ab852931c889c298a3299a0e385eaa30755187e47a0c7fa167a8515369791a1eed)
(k 0xa305190d0e3d91e458d6384a331c2c974d420d8e4391e3daa43d4f6b50f14c5462187e358c723d2e9b))
(b 77
(k 0x25c949da4b5ea51b1c55e669184a4fe98bfd073c52daf90ab73740e954d658e51962121518e75f4e4f5384295b88cd7d6af7)
(k 0xe27aa4c7b2cc871acb125c3898e3d92ea90a963966389115a96228cbd1c4b5146126ff949da388f6c72c61669)))
(b 111
(b 160
(k 0x8cc8d5f2953b0f407fae9a69f944b3919677bcdc48e164ca8652976fb051532735856a8585353e7f24ca35963317)
(k 0x5dcfb54cbb0e2148cb0b159749c28c9e285a0f1703a4baf78b9327f8ff4dcbb45c1ce7f939524787f28d378c962f728870d5c3f3a517294445461f88bb55218c875445c2f738d7c3c62e9d97733))
(b 95
(k 0xf52d5a3234ed171c4b1059a24fe3e88e319523285862e7dba445d6af53b4f138b1cbb)
(k 0x1c4f734acc3887a9c47a9fcdb5e962a5324288769fcb1465f6bb0969c52f2edea93a0e7481626549f1e9b9c5ee12d3896af742cdb41cb12ee2ea9)))))
(b 129
(b 155
(b 154
(k 0x51c84bf2d4838aa4ba569996f393045f8a32cc9b304937fa4729)
(k 0x2c298a42ff01d677335b87f27d6a4b98e4656660ce43fa5a28566518da99c3c7085ea05193052d3760a12146afd2726c9728cb331cb5305f72b))
(b 179
(k 0x4e418e59dad5b465a2494454a55395854cacb75154afb4441528c9b72b5e96e5f96a59817e7f43dad5b2acf14ec56d666d96a8f9529968bd507)
(b 185
(k 0xffb7a3e54a84bd184712dd271827fbec5481fce938aa5ea8f9e27f82dcff39060d451928cad5f7da947fa6e30952388165a3211c52b2a5373a51f7a9e299)
(k 0x1e259389193a4f51ad053fd7e99256529d2689fe812843c5821d3075f96a938e22a47152a0a152e93c4329e27fafd320c72fd1174c1cf140cbcfb))))
(b 121
(b 99
(b 161
(k 0x3faac972a454ce50b07f55b842193655c6425d454190e839c225d397491ec105190ab2469597aa72409821831523c7f41ce998855976553d48130632a3)
(k 0x83ba53347cfb2044ee1e08aff4ec8174a32eb1a4954aca90a334956609d6304f509b4695729445d30b08c99459789063d443385a226cafbfc952a447e5251a229092376c2dd2bb))
(b 111
(k 0x2fd233ec9d8c2bb1441491a7a9d25dc2c5dd5f2fd3f28cea1ff2728976f70651455f1fa167489dbecff4150b2a83ee733b3fc5142e66eb)
(b 126
(k 0x15344bed271d4611a4f72ac7daa4a32345a8fa4492a811194aa0e08934ca519384bb4c4ed85932788cabf)
(k 0x76c3c8342cc128ce70eb3e9cf390e740952f707d4c9ee739767d854a55d61da3eafe16e9014582fb4487d9eeaca5e3faa47da64e210b529c475254655647f2657e1597ba76711ace71f4951fd032b))))
(k 0xb13c4f5294ff3ec3a6232f2c28c9e2748e9264a57ac5c2532168a8a78a328881d6528cb44bd20c9f7a8f548511515d30b))))),
(b 154
(b 108
(k 0xe68ea5b5924c3b93e6a90e49ce439ca14396a418fa0e76d20c4ceda79add1f2d53f11)
(b 99
(k 0x1dc8b304495ae3ea1c4190e3e8be39a7c4c64a76a72931fcb50a6498e63f992999165987f9cd254c56acf)
(b 105
(k 0x20cb922c5f0e74442317c7d41a7cd718ccd0425c23b92a4c2fd061594c48ea8c953d3d5729ca1ced)
(k 0x2fa4c7721cb90cd27526b71fc8332cd7244599ae444391f53108894c767f08494d66888fa71a34ff13984ad56e22f3116e989aea0aa29ca0b2543d013d44b4762db412fa7298c45869f))))
(b 130
(b 117
(b 102
(k 0x24f113f5034cd75374870fd446bac0a332505b925da4387f21e232d232649167aa5a81a46312575f64e0fa6321e2339)
(k 0x2f417d8224b19304533f52d2f50ea92c440d0d21d195e8ee9d087274cf8ca5a4e4694b4c15661a738e66ea4c4b6727ea1e43a7a3f64a374df25a9cadd5d436320b7ac94c671fe229f))
(b 108
(k 0x126a9093549e686ce4db14e4fc449282dd3b051de728893f19)
(b 102
(k 0x9cc34f53f5030bba3a9f114943f59e92a1a889ea7796d5053924d670908793a7279b9c3b4874465a16692c053339ccf3d527ae9baa086349c5d94631b24874467319)
(b 105
(b 86
(k 0x173113f4e73d42e3019c9056e93a7389eae5ea678b333cfd969c319)
(k 0x33ce4a92f45ea2c5f2746301d63273a0cae3ea1a23a22a30ee469163e83b33cc5272b73d443d19324eadd2fd069f032e03053ea12869da679ce93))
(b 111
(b 98
(k 0x33c4f62296a72819fc3ea72879ea93a7aa91ce59a344e64a8ea4e7ab9443d0e829254e4dd59a221fd9f19)
(k 0x59b044e4cf2384448ec1077193956687049e32739d506319829d23a4747f3ce7293ab296a1a7d83b90f391cab4a5a8eab2ae93b053ee32a3))
(k 0x72a32b320c892a40fb058ca3a4491a5493a88a1aa32324650154906458e6868e721c4657e759f4df3053abd))))))
(b 160
(b 114
(b 180
(k 0x1667b17ca72ca874f4dd0fe16ee554a3a5093e5382dd667b29c96a1d7339)
(b 190
(k 0x142753fc9c87244ad27ca73047d0e15090645a866094e56a7adb0e6142fb2fd27898b91ce2ec322627c871c48b1d69e56865a8f1f4051345cfa24f1345d860f6ed3042ccf62e9cd42a9)
(k 0x15947d7549c7f48c5d61f3d574284e686ada728ff391594e71a10f65a349d2b4bf0a99f97eab9f4a70733d916a1ba839d65435056939d3d03e9cd3a50ce4ff1d)))
(b 98
(b 117
(k 0x2233d435193740fa73ac94e8ccb40fa3b395663f9166594f39)
(b 99
(k 0x5ba0c771fc530471fce5baa1c23a834e6ea5f0aaa8a4e3fa5e7f96a73)
(b 111
(k 0x223555453937411d6654cf4939ca7fb9c2a65a8ba1a9e96a72c2470897b2c1756717424ad545522a5ca7d072d74a79c8a8a731d6ea7b19)
(k 0x464e735cc93fcb52fc03f9ce3e2f9f5664490653b2c273094f519648fa0ea831f4dd6597ead))))
(k 0x5990e87adc2dcc3889275052d05d88ce52f47552a7334ed3bc7303bc65175188728d5a459826188cc754e65b74b5)))
(b 148
(b 98
(k 0xc30fc94cf1013996e3e8b36b94f1d5f44943eaea031902bb7d29b3c5f39d423e94e4e97d24a96bfd3949d172cd6e568b730cad2d4b319daf11)
(b 114
(k 0x1f4a13b4c380cb421d539ebf4e71139ca4f071265947f29c1f9cafa0ff3d4b50f19)
(b 170
(k 0x284cd091809ae2330150ad457539808fe16b096ba4a2728b1fdcea7)
(k 0x5ba7293917112752d24c5f43b3355a609521ec17de243a4c912a4830fd6e4e9ae21c278e21a942be87b61adc3eb5c2345d2a99a1194393d5d389863db9d4f25))))
(b 124
(b 146
(k 0x2cc93416324e9ce3e9f6b7304b911949b0c3b90d474e5495263d972ad)
(k 0x9898250531539468c963074b44250d4066696843ac4b95a52d5748328c9315d8ca9df62a24f29d2d4347382872a1c7b20c0c2b78c9875d4c56921b2d1ce1f25))
(b 112
(b 146
(k 0x10d4c52d39d3d30d253943ecce79a7a73a4a15a4719ca739c43afac386a5b394255d0ad24c9f29e7303)
(b 186
(b 190
(k 0x5758a1c8b11c3b0bce7434931cc1f61a399ce448c31cd6e9f)
(k 0x54eb30f49d313ec6b94b464bf4c4d78799e1bf193ccc34c60a4f15a5394239cf1474d736cfbbaa0a86ce44660216f19232c347cdf33e0a509ce1018cacc4f94ee73fcd7056716b78cb0e1f5d))
(b 114
(k 0x21a43a0281b12a09cf2d4c41f6028194261a1e899ce2ca8739c3e94e147d2a1c9f24d66b78c88cdf4b33c5175d61b39)
(k 0x1866727b5d40d31475692232d1862f962448c32dd5d10133d94fa4594253ce43e9ae589fe1fe7335d425389cc34a7779ce5b82fc3477224e72c4599868891ab729e1f75))))
(b 190
(k 0xc329ced3047f37482a027e86dbf539869cebd16e8c85b90e87aa53e223553f982778b32b47d4e5baa3)
(k 0x6087c3b11cb135c16e1f8ea1a8890658a7c8729ca8a0e739ca9ea4a23a6720ca78cb7432ce7839428e90e465ba08cacdbb1d5556e7f))))))))⟩,
⟨(b 111
(b 109
(b 70
(k 0x474b6a3a14766c268afd3e56150d1528e76d044ceda64c4491a2ea3a228a84948e3e759474551d4441d4fea3c8e13391d699a3e73a1e6ba0251cd948e2f31)
(b 82
(k 0xa7bb52350521164334762c9d4a907591992309d654ce449c76439527da140d4f6738caa199a23e6539d43334ea71)
(k 0x6114c214691d9265f0fd3d90a499dc545fa98a7249a1c51df21eca99c90a439da8e87b1dc8548d45152309bd0f04342a1e62cd051468ea1bc5f3e5450fd1d15ca93da2273)))
(b 165
(k 0x4748ea5a84a4e83976ed1f292a4e968a8c8e3afd45445cf28aa4ea8887c5d5133893c04d7184c92192745d0f1859b310fe13a9390dfa8b9c6b49626b8a538c7552cd93997721)
(b 116
(k 0x6da2a1ecd244372a443e5a83aa2a0a2a88852ccca9044c8d5299b0ce39c99c39e027e99a439daa096a8891e23af33f4e7444ce85)
(b 179
(b 67
(k 0x139668cebb0734e6be798f24e51d4c52366a945da1e428bb919529eb0c2ee72909fa8883fce50a44e46d9)
(k 0x6cbf5313b4cd0a97ea4639a2290a944c5fab4ac290926a09da88a145493a39a1e36a4203d4493a671e444672733f5216195a6f))
(b 186
(k 0x98ccca93e50f0f93aa02889c67335c3a976369514295a618c3364652947b39854aec1cd4a3aa3c80a1e852b59a61)
(k 0x3cd4f4252144439d5b1952d50cbb3395a669d487a46e32128aa22d913149d159c9da96a227ea42c3))))))
(b 132
(b 113
(b 88
(k 0x12191a728f242289667121e44a268fa122631f38bbc30e6284a3e739fe0d5051f4e26110221ce2286e71f4c37d9fe85)
(b 70
(k 0x41cf3b4c7428785b4c55233f41c68e8a92221e30c562f3122ea0a1279a9e99842b04b344e3a212c14acb344e0f39)
(k 0xff369c47d21c910c138912619e63e9fe852b49d13159a820fb418aa2e828598fb159c91e47cff4251723e427f)))
(b 109
(k 0x246a8c7cff1f4ed1474ae2a87a26769fe854c4a107b98a02348eaad123a388bd0d1f425279c9fe769fa45e626720e8ea2a87a62314758fa120cec14c475a3a4271)
(k 0x339f46f988ff64a0e58916ad0918c4c27f9623fd0a37942338ff184970673792230cc4468ea8b56b0c24a52bb52e8ea2a459e6838ce11d50a5c1e67b1f8de33c54274cf0717e72c1)))
(b 153
(b 116
(k 0x6783c752520d1f11fb6a3afd3e50f16d99a3a87aba93c44ff)
(k 0x49d393f47d1113fc437ead48b131669faae8fa7fa42a0aec8891f4446192a0e8e9fa2a293c75feb11074e59a1da8690a227e939284492b63e1fb27404937f834ac41866284a5aa0b34e2b3))
(b 167
(b 196
(b 105
(k 0x12707474456ce61c5c2a702348c2ae861b366249c9484aba23aed83a3e3349310e62b3)
(k 0x11d2cd1f24cf309d5a82152f551c51f608a2c7c7f4c49342566a11175a9e624a66508fa5994323d312d64610799d0d674948bcc4a117db622eed3cd3159c92ace79b0444d6728acd0ac3))
(b 192
(k 0x45d5b69117544b5569925995b4cd51244bb2042a53a8b61bb41858a429424e8812b4713fc615d847d5a89944611c566cd)
(b 176
(k 0xbb050e064a59a5ab6a668ebb48fa5a92843496a28e9e6b11474b58699a2679a3eb6a3a28ea115cf3476a2c1)
(k 0x12f5a533166619627f97656cb57119a2b46b51f02187895c68a49c944cd3fb4a7a7fa971d))))
(b 202
(b 90
(k 0x117089c951d45cc1a1892ac63f3954541043e668bb0ca147d4766cc4285825895a43992629163ed0f425071fd76ed)
(k 0xc12c422eb57ea8619a539888b76b0c711f64492322cb35690e5d88bbf4bb3b48748c4b8ce43977316189cd7507484ed2ec619665dcc6263f859a863e9d))
(k 0x44e733154a2276b0cff324b530433a22499f2b11c434902589fe568e20694c6d6ad44dd6082ad294a9304b32c62e7d845c8b319773115acd2cc711ccc1444b111d45cbb7e98239bfec29d)))))),
⟨(b 76
(b 103
(b 117
(k 0x10eb31f48b32c0a69f1ec877a9b67593a32cb338d0c1762e659d6df031ae5170d)
(k 0x78cfc425b64488b6fa868d44d1732c22e856f99638a3e32e569d10d8483ed063e389e2d9049deb13389598688d1c4286265d8f8cb2244f9c48721686b3))
(b 97
(b 168
(k 0x3fdb638aba930ff4291e8f9be388ff36d27789fcb5)
(b 204
(k 0x8fa344d164893fcf907f2ec9c7d1c4df20e7fb6c7fa8a8e9f2b51170eccba18a232e1a2228b3888f3853d4cd6f7f9bec3)
(k 0x4f4fe658cb49dcea29111fc6321d176185fa2c7d39c3ac8f45b0c467cde495aaa6d8e25a888b841131789996888ed07a1a1b61)))
(b 99
(b 145
(k 0x8fd648dccd475ac8fc5d0313f8fa7aa4bc447dea8da1aff)
(k 0xb33656114d0305d7fad6368ea46a0699a2e658819c4ff1756619e8b3fdb3271172fa1a0bf2321cdf435160bb2343475598e2818556925f17f0d40d9627ee74cd3d12f49dce9ea674945cacc0dfec3))
(k 0x659d47f1f45902ec8d472fa1a10a5f3fc49174ea43b0c1c48f4699e6f884d05b67f96a7c8b34348b1346f37cff0b33a91a429164897c59a067105f1185e218e27d159218715c90e7c94d869f))))
(b 86
(b 148
(k 0x2c26350c2c88ba86659fe639391a9d2cc5327c710fe4595a47cff4ad3a4991e4fb6c8f94314c717aa366fa6213131964a14ad3a47aa42a4fe49915988b5d368b19)
(b 92
(k 0x42b0e26759ce488eb39d1636ab4d91fc8988b354b26591e3e9426ca329d1fe8c81a55ab917c531d68b618329ce5f50d0947ccb3f942b3)
(b 180
(k 0x142468fa739228b9964e9fc2a4b356a2e4893eb911e218a65993ad5)
(b 164
(k 0x47d172e481244ff27cad2753339ccb172a2ac27c9ca1eaa2a84a645c8146d333fe628b1092b5ea4ea3ed5)
(k 0x73830de29d39cfe3e83fd848aa1aa29bb3139d1607fbca748f46daa236509f2a295222b314ea2c7382eb0d3a7f11e2231b4e97267b569263)))))
(b 91
(b 92
(k 0x50b7c508be469024e8fe4593e6e9447108b119962f9aa75037468be0bead73902186714e9b2f1)
(k 0x3ece49f1aa4c42317c4345bf48f1113f96a1114e9fc5f08c434593ee111a408de3d91e1ea7399e7f22d425c8e14f9ba53))
(b 81
(b 92
(k 0x8cc35724f1bc4710c0e29d9d9ce1ca46c35667f8dc1c45b1b8c62cdaa458ff3921a38b74144854f846bd4dd3ace7568fe11328c642d204753ac50df68b99684b0d665f)
(b 88
(k 0x47d12be9ceb090d23c61a753b1fc5f39ca1a498c046f5aa9ce6795a7f93a33c9d98bf41d4fe09d5a92e62e1)
(k 0x27a345f5c9aa7b16c6f3849d0b094d7270a7c8d99e4796a7396602b2580e7586a6310d3a7f)))
(k 0x1d4be72ae56693049ab4be2991a3889634a2c8f))))),
(b 190
(b 102
(b 202
(k 0x19ab73249320d5938449eb270a866d9cea896166a1cfd1513fa4e9da0a59a1aed0a8a8cba449fac1)
(k 0x444565dabc860aa4e1278533b47b12cfebd23cc928ccd12260821d66a9324634253b3f4e751828d528714670c448312cfe07d43aa59b55))
(b 114
(b 103
(k 0x573044f20c8b084a34db1f68ab6870d16265b9cc0a160de48314284bb6da21d913b483ac90c14d0e5b8f63e85d399067f)
(k 0x13a469cd573bce12b49f28a5987f0bf6596e479ce7f9cd3a5687133cff22443ab4e77093f271fe569264f922a2a12434ff0b6a8b89564e660c7cd9509dedb))
(b 111
(b 103
(k 0x10eb27323c870a6c10ca5d992568ea10e3f94d6647a8c3a9c6509b267a121cc532028ba3ea391c89a8449eb2a38a7095991e93)
(k 0x2cc468b33fdca9f33cc1334109acd559a4f8fe93166c90e64782ccfe5321a8bb95467698345))
(k 0xa94f9f491274bf23cbb11a5d982669ca54a8c3893e629261069d2349f5f9da152a31ccdd3a54505d39a0c8f60a84384fa6691e20d4f32d612cd174450d3fcdd519daad))))
(b 176
(b 187
(k 0x2dd669f32cd52b4a72f4305424f83faccc15b95a1794e9427f5e8b33854f55)
(b 183
(k 0xfa54ad45096a5b85b4fea92d57a5195a16cbd1fd95539af5d4342a55d56585654d55ecf45194e0e6bd29cfe5083fa9cc16d9aa1495e9fd6d29ed9a1295a9d5355)
(k 0x153435b4ad13d54c6cdb4ec8babe15987d76866daa2b69d21d36d534d536e132308bad4dbc2850d1dd26aaa214f09212658a35683fc255d53aa6ab2b)))
(b 174
(b 202
(b 185
(k 0x2134d584bd45c5b91ac132cb5084de55151846a8cb5b08bb2d4a8ac28d5658347)
(b 189
(k 0x176a9544b528c5b672a6aa2e31caa8d64585faa8860d44a91cf12ac9db47)
(k 0x2da7dad54336c3656e5497aa194e5d982678305cee3364a12b4cf5a9b72f1426b97a4994e153417696a50cdb051dee8eb52867238c54abe1aa1f47565432fd831f)))
(k 0x3992f696cb493b4b53058530b39535510a9539826b9ca43cdb2f4566729595aa9394cf550acd0d395e93ed5))
(b 168
(k 0x97e556d554d54ac44d59aec7c1ceda60c9c2467facad25a9aa769833d04189e942733f93f595e95a47982b681fd275e9535936c672b56d4996a5554f39)
(k 0xad87c9d2347c49ec2bd2d45b64687a5e8fb0445e5684942a798232ca12b4c92ecc128ece44d17aa85eb94a92d47f8f854af4b528c47e2e7f0754fa368bb956e0a3c9e8a3fd848328d4947d4f39)))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : ((((ClosedState 279 (0x400c0004110000000000000000000000000000000, 0x2009ff9088010000000000000000000000000000) ∧
ClosedState 279 (0x10000020040004180000040000000000000000000000000, 0x81ff8000008001000000000000000000000000)) ∧
(ClosedState 279 (0x2000000000000020040004180000000000000008000000000000000, 0x4000010000040081ff8000000001002004000000000000000000) ∧
ClosedState 279 (0x8000c0004120000000000000000000000000000000, 0x42009ff9282010000000000000000000000000000))) ∧
((ClosedState 279 (0x20040004180000000000000000000000000000000, 0x2004000010000040081ff8000000001002004008010000000000000) ∧
ClosedState 279 (0xc0004100000040000000000000000000000000, 0x80200842009ff9080810800000000000000000000000000)) ∧
(ClosedState 279 (0x1000000000000000020040004180000000000000008000000000000000, 0x2004000010000040081ff8000000001002004000000000000000000) ∧
ClosedState 279 (0x20040004180000001000000000000000000000000, 0x400000491ff8410000000000000000000000000000000)))) ∧
(((ClosedState 279 (0x20040004180000000002000000000000000000000, 0x10000040081ff8000208009000000000000000000000000) ∧
ClosedState 279 (0x20040004190000001000000000000000000000000, 0x491ff8400000000000000000000000000000000)) ∧
(ClosedState 279 (0x400c0004500000000000000000000000000000000, 0x2009ff9090010000000000000000000000000000) ∧
ClosedState 279 (0x800000000010000000020040004180000000000000008000000000000000, 0x1002004000010000040081ff8000000001002004000000000000000000))) ∧
((ClosedState 279 (0x20040004180000008002000000000000000000000, 0x10000040081ff8000208001000000000000000000000000) ∧
ClosedState 279 (0x10000020040004190008000000000000000000000000000, 0x81ff8000000001000000000000000000000000)) ∧
(ClosedState 279 (0x4000000000020040004580000000000000000000000000000000, 0x10000040081ff8000000001002004000000000000000000) ∧
(ClosedState 279 (0x10000020040004180001000000000000000000000000000, 0x81ff8000008041000000000000000000000000) ∧
ClosedState 279 (0x20c0004118000000000000000000000000000000, 0x9ff9080010000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 133
(b 111
(b 92
(b 184
(k 0x54d4346d3344c7da26c50e7519667d8fb89a668dc5c1d56638a8e48a36f72fab8aba1675d4f545564914fdba1235d2cd1d5153f2baa2c6ec20a3478eedd1524297d4f1d6eb23)
(b 180
(k 0x374b1a2699c5c3f86e6e8eb23033b762e92a7e8d9f64dda41332ec4e2ea3a3628f0f4cd597b82fbd5254ce475d0991c62e51dee6282145dbfc5e4745)
(b 192
(k 0x2eb0747d1d3a51b5140ba6351dee3e9328da6a2d25d2150f3a5cf1728a87a3683839e6693c5eea7fa3b23)
(k 0x123143b0a93173fc2667f8dec31d0e744e2e28ab19cea1a66a3c5ca244cea137475d3135a532524137173fd15474cd0746d794956191ca4f7))))
(b 102
(b 185
(k 0x1093fac292ca4aea2ea2a362f9ff31475071121d4791dd36429464c91f2129a25a8a929361cf173ed274cc9baea4319)
(b 161
(k 0x3717c878ea6298d4526c51cc2b798a9d93678ac31904b4090a4793614738c949b17ceb21)
(b 179
(k 0x175372656b62d4b46d531b525020d5f25368f5484fb9da1e59d0c9a9ea90c4c20d4a578f24d92242838923474cc8510735679e22b26321e67cd4853c502e7)
(k 0x18a3fc3d130b0b146e25aa66783fd44574da4abac7411925d756920d494c5295464a1329898eea3fa8b07))))
(b 82
(b 96
(k 0x43ee32347d1d49d5146c2775d8792343d335162f311132ee3a8ba469999e8482be2f232651b204752ee8b290be9d5fa789aa267173f52751c99c8eba1fa75354c92ec685fa99c8d35a29f719)
(b 100
(k 0x11d5351943d5120d493d5354a4b0a7a0f36111e5283aba179e29aaa2a490623e41d36324b08cc3deadd)
(k 0x534fd17d07565355155120d49093a65451dca45156125c64036515d5061987605331464f63187b3d5234f5352a3194a5ba14a4c8eb29544f54d5073dce68f)))
(b 107
(b 96
(b 70
(k 0x45d0f46d2311b4ca8e91a125dca45461e8ba8b3111b0f6867fa264a88dd7d75424ff919cf21)
(k 0x174f2488e630932770f11ba46ba9d2309226792345d294c5aa5f109a2848e8b1b4fd4728e422431b51e5222f5d4ed3f44d2346e326f))
(k 0x6f291dc4194a509cc2472548906379ba2b317525533f52344d1d39ac4232833788cc951d46cdd3c4ee2b890b74c943d1b4c4cea3))
(b 179
k0
(b 77
(b 96
(k 0x817ba470f0f72cd1d48d1b8783d3dc9546d1d48e2667c8446e3b292427fa4699a8a15f48bdc9951c22a0636fd24e89899bcd1b355459d927205377b95d919f648c411c50f204613ee8f19)
(b 90
(k 0x3dc233d507485293f561091c65425f08e93cda4655d2554698922dd127529f64891d485ee50889d864673)
(k 0xa94a9ec991bc508767325283037c664a94a0eba846265ba8e84cc1cf72452339ac41bb194a5070bc23378ae41d2113ca943cb1338c684698d351d5d48cc952112187b74eea3)))
(k 0x4d8f723146679e2898a31e45f91aa6a518c424912053652952bb23a0ba7da669b338de838f31b4fb44d3f1451e99)))))))
(b 108
(b 188
(k 0x245cea523c6f2344694a538ce349d61ad1d4cd134c8ae1fe8f5da241bdce4d8ce279ba899762b8e71449944c5163690c8ce6af12746dce8f9f6095378ce738386f3752526cd57f833c762675)
(b 184
(k 0x28ca71228d99e37912075a3c1d1747c94379122b88dc8cf73accf474ea9b1125494a389ce4a9421424ac6d5e73)
(k 0x736791f1d5150739c99a362568b250910dd4e338de4785391f5d5441d5ee91d164a14347ceafd28b2345d1d4d84c8ee578af4513ca123dbb19)))
(b 102
(b 119
(b 160
(k 0xe75840bf9d9aa2717625753fd0f095a266b584ff1baeb1d)
(b 188
(k 0x45d095451348c26cbf2114d91a0f45)
(k 0x1250e799a8a91c5cff47439cfe51c3c99a267bac250a4613378d451748c26e2e83d15cf1913384a262e25f478fb2559e7f891c4c91b1278a6a51c5c0977d92c1dcf21)))
(b 107
(k 0x3fc6d5cc354ca389eb43212c91298ba37132128da9228a8dc265292a322eb09284ff47deb2322e0bf0790a8a7a9224da629487ad5d752449b43c20f752fc8646e7)
(k 0x2126139c8107d3a8a2a12641f69a2faa4474feb4aa283a6a9284892e8abaa42a50eb3a91a7a8a96794a2267d53cfb0e2279525f40accc9)))
(b 110
(k 0x41902469cd1928c5d4ae0dd2317dce17d1e408eb3ed23399d44d49630975184be87891a0c6b14ce67f)
(b 107
(k 0x22699354468da3997c07f8cb74ee25a8c575313b9aa91a5219291ca4bb39cfe9b)
(k 0x7503fdd67528c71265361dc6e8be7a9ec732652640acc8f3244d88dcc529374f520cfe308d6448be134ff05f3c8da48a8a752a44c61e3fd454a536a6906279aa47d1b45cfd21f194a5132f9fd1ebb))))))
(b 125
(b 102
(b 91
(b 111
(b 66
(k 0xb4c653115d91a0aa94a493a367ba62d51318b9fa83a6a92a5333)
(k 0x2626f18c418c637484a2a528fa3aba96190a0e4b107418ee6a91e498c5354c72524e46666948fe4cc710753b8db23a283bc5d316a82a9dc751b45546a6f226429b))
(b 153
(k 0x2590a92d15695d4f54ccfb01e9c4afa3aab21184d50a2cc62e94899a2e3d355013ee320973b20a7553e42c5)
(k 0x4851907582a4e7bb151b23262a662d9aa949123ecac484fb1f2cc3f521918fa5991a48c7d99a0b09)))
(b 119
(b 82
(k 0x8ebd521064c852a4b22e94aa28c9fa2a3054cd293ed92415094ad330991e8d22e9023ad4c1d9fe949924aa1273a8b0790a6c635333554d8ca2ea4a6a949ea5f)
(k 0x4949511d465211b896486eaa8a0e20af308352992e74cd2704f4185625add099288f254af1f5332048d2dd092f9b49b2124d84f498be54902b3))
(b 161
(k 0x2cca911748d1b47e621b4812cd494cd1b8ca3a092752046d18642b7)
(b 182
(k 0x2cc6c545068daa41d69ad2a4a136836a87fadd093cc2bceb31ba9b409e935b912b308fac2b72593240912598354ea9990a91adcb3099a8a4244b25367f)
(k 0x2248126c59895224da91a3e7d847e429b5d4feaf03693d5e429523ed1b205275d4368fe91a6c54653255b8369925490aaf2c65683)))))
(b 108
(b 87
(k 0x514cea8a432b09099cda0daffa89671d04accd2594a3a849fea8a92e9)
(b 77
(k 0x2553d08f74aea6a89e3bc951f0e6479371d099a649e8f9aaa29d214374ace33add2b3749b47cf38dca41ba955b91eae8fa0df8d2a4d54dc641cd2a47932599071b4fb3fd1b4753721)
(k 0x1297fa361cc7d1b6427399c3992a42a3a54a0c1bd23948eee9)))
(b 92
(b 154
(k 0x5342f3438b9ff294144952382848d5230a674d675255a5898b9ff31)
(b 161
(k 0x5160a7548c3fa8a9286eaea373109b3f96721)
(k 0x48eea7f3d48cbed252464860a48cfa515293d519485ce9114591a0a428fb5d519496661f7234cce749642c51254849e398ae4a4585f68da6321524f533899bd42a8ea2eaac8dc735e5fea4c84ff1d)))
(b 96
(b 82
(b 184
(k 0xf4bb133414bba787fa6e374edf61f6372cc919192351d596ac7493a468e90299bdc3ee462eaa6286af4dd4f828751945d1de667b8a3c151748dcec5)
(k 0x13362b26eb1d5551b3dc99a3e355338b899b55518ea37312668ea36212c53551ba2ca47d8475930549cfb356a28d94720a91a66c547e8b19))
(b 77
(k 0x11baad1491a6680a3731099b160f29246828da59a3648d337bc6439e0e7b851d22c53ecf782a3e7fa37210850291e11f93bf5333eca89f68da8f213388299dab1d)
(k 0x5445d8de912cc0fb3c8da678e851cdb232ece748abcf7)))
(b 90
(k 0x8ba444a5318bba5214643ed1b415213a5328c8185ee5f559d43a55694a324184194b796e874ca521524e67f)
(k 0xfa73489dca94648d294f7091579eabaa32830e6488be17c83525194852a7f0f57482266239ba4ee238c62b83b4c4ce7ba3208f2117c99cc5513d549464733dcfeab))))))
(b 121
(b 102
(b 119
(b 153
(k 0x20f314050544c1c5753f8c647c8478a5eb59ee9da027d96719)
(k 0x13514559a667dc8c25532578ea549663cc041c4a1919fe3e8a34a966f50757d8aa2627d9fdfe59adc2949591a2631a023a8467f8574db2318c750953194a3a9fcbe8f))
(b 161
(k 0x85938a22bee72a51f4dd333aceab72321fd4f48d56519665ba02a1)
(k 0x12320ca920241aa67aabd1f424a11642ae5e2ac1fcb27d9eb3b4c890c4cff578b0c8483919513fd75256031d3ac739164285ba6caf3ad233f9521d6b72bce73d48d51871165670f)))
(b 111
(b 77
(b 96
(k 0x13b39ce91030f4a52747d33474fb3ac2a27f8eab278a0e7589bc755f52ceb94c4c5d9e28fa327da5299828a8d2b2311f90a6299a6ef7)
(b 100
(k 0x8e9fc0ff1d199dc4a4de830bc231798ea9294a32418de1185e4b23c0dc663791e31c940ff1d41cf748e423141f0dc4f1fc3b1bc838ca52dd)
(k 0x4ecf73a47f0fe91a543b8be75a46928e67d9661cd321d3374aaac20a734c8712fc813ac233ed56629068f)))
(b 82
(b 96
(k 0x75c84813f52313191ba5290af7f890c8c59355320a17fd3cfb5dc742325d20556f711340883a64857f9f673966102994252ac5)
(k 0x90ad5193a5233dcb32bc2c9ee1dd8a17a1e0956288f214a5192591e4181d8c691933216ea8c5263a989fe948b0c4dd252531215192cdeeab))
(k 0x8f2ed0f09b8996b0154c54932879664ac8c0cf1d468156a27d99c8ea467eba5366290a1fee92144b10f329d26299d465aabcf7)))
(b 82
(b 104
(k 0x1232ac7c39e1e91822c4d1f7ba62710529c5ee959d29497c2529b8e9ee9aa92989baff)
(k 0xf706e23b152b43ce90bc8326a15b87cc529465133a5768f2cc4ace2919fe419662428e95c5112c99205769b))
(k 0x1febb22c9b28c81264a50d5404270bc471dd82832cc31457518e6252e94d84acdac126d0645abcf7))))
(b 153
(b 102
(b 109
(k 0x1d50f13ca309b3a94640c84f5)
(b 101
(k 0x1171230fa420e317485232787dc8daa6d43c38a1e911314669a1b936418a8c6535107baac32143c967f)
(k 0x83c8d133ec90bfc15548974562841762e83a4455a28f23f83aa47194a5aa7f93b48c9b1d51327683a0a8997cff90a550f)))
(b 108
(k 0xa3246415574ce327f89e8788f0ceb3a6e4792a7fa6e4275)
(b 99
(k 0x2323a922c14851326cbb43c60a1e49a8cff2bc388da4692a5184dc844bdff0f185455d95e7f)
(k 0x419fc1d4e2418c24895e4aa8c2429512330a1e8c8e2a5204fe7f91a4ed2344d333fc9d9f6899ff2112159a330f3aa6c20a279fd4a4a848eeb2128c7b5156693))))
(b 165
(b 109
(k 0x7d94e932144a8ea5390a9b494c1375012c50f)
(b 113
(k 0xa39856e4aa8cbf2842425f509325290a06199adc2f8ca0a68f5090b21425367f)
(k 0x90cc451d6e49e526e9ea246fb08ecec954f5515b9427f2164287847a9c3a8fd4752906191a6d35374fe42ade66a5)))
(b 161
(k 0x25493294b1047a0224cdcf148d2a52a9c1367f90a469fa8a9289526ea52cc59a9ea21360619be2d4a7f4ee66b7)
(b 169
(k 0x9b92aa72ed013749b13b28d2a26d3744cfd4c48f3ecea4c8899d4af214932329ba624aa2626f3b44e427f528854647f1d4fd4251329c4dcea5392691a9e1434dcee8e84c8566b7)
(k 0x294a117c7d264952fca92c485090a956e45d0a4a9529b0951f48153893465513d50f03fc7536369023d8be4a96253c856eb3)))))))),
(b 86
(b 82
(b 117
(b 60
(k 0x87bd422f1b328370542f4085afd33d1537464a4e2f8a2d6d157aa36738f31919e40a36739d60a1328668acd)
(k 0xa290b610dd8aa9a6a8ba7e90c2b33c712e53122d491ce1e4a12743d1642851a548f22f3d8288b29ca3265a74611f4791195242d288562586e3ca04ba630c6258e21b85e42886cd))
(b 180
(b 202
(k 0x11b05094d665d9729c99b1335c425126486496dce65966315436b1ce7da2a44a2e65bac1058a548fa4299650871142651f4410ed66a3)
(k 0x2f4899ce2f9428dd3417c3707c2f274e7a6e5482be4dd2fa2677d33d95b0b3a78a92a8a8228cbb2ccc932dba7ac54d7))
(b 132
(k 0x2d745554593244adb6bb32ca1)
(b 124
(k 0x32a84e74e8fa468862994ac50679c496328be21832a84a6b3)
(k 0x1cf273dd85310cf3f6c25d939739f2988fa50854b3c9d2ec651f4a1a498cb0a36599027ab841d659234c93bce762832be4e75d8fa1c43b4242f0767d28566a30bb7a9f28d8f550893accbb7399e53)))))
(b 124
(b 178
(b 125
(k 0x153091f4b13fca1142938de0f8c2759fe45b0c8489890cfa45854d1d42b3)
(k 0x32c9eb32c4530a6c3195b0a8aa881fa6229dd459e56b2a08232c45994c494ed1925f31bec346284b14c435985485e2794c7161bd4508d242a928c9c29d))
(b 202
(k 0x45accc514242ac4a92747d059a8c925c99e8d962618bcae44b4583bb651b19eb130d424f029b9d664e8b2549963698608587a05626f051b1542939964994a122c321562368928f)
(k 0x1a74b41f16296d54b92cc2b2b122c30d165f14c8fba85661a3f5c42f18a8f22e5a11b44f4ab8a776123d49029a3ee25cd6531504849be7da768fa4ea4887b9ccfa39c2988df8ddf49f25)))
(b 180
(b 130
(b 187
(k 0x1a5acd85a7505156845353e5c91f953856d)
(b 121
(k 0xacc3c515eafb384710bcc3e8a96a2a89d1d09)
(k 0x18653409f75937ce146c6568a8ad1ca3ab28aac28da5ab6a9a166f545485294cf46c9d37efe28ef5414f94b452a565999f15ca92414dba8dada276a5a37a51e5054e69a5f)))
(b 100
(k 0x11eb8afa4ea366ec958d0bb278beb1455144b15651e59859a8f7d685592edbb4506ee76e2d0a92a8a8a5845db74cbca8cb494f913a649c65153928465545662f16662b76fb15)
(k 0x2b31507d924531a6d627d151b1a5a687597b3923e8a2f93e27849cb69d8ab84f9051dae4f46e4a5eb1a49d052c4d7a29ea56571434f55143ad9e3898658df62ab9)))
(b 117
(b 88
(k 0x98d157a1ab45a498c525aa1b8a6933e49f07c4f10c2274d555aa2136d4c68a92aa2fd)
(k 0x29a4c516f2454fd5e48a95a3da8a38d24c646c854547b1c562b916db0af21fe9d49cf52aabcce43fd3a8a8f234a8f49318a3d65491e4ff49854922931e4535ea93bf4a6d5))
(b 145
(k 0x18adf2b47f9728f97a7d07fa62c5519ae70a3c48915938faa38e12ecb935dbf2b07fa745343d8a54a8428cd714c8b5d94a6799228abb324cf2f68e0897aaedc309172b1)
(b 103
(k 0x89a56849f2a8a1e479426315a9312b7a93a3e94284bf45d99295a126591250909285663e847a56711f4a132ea2a31428d9154ac7d0d5b6c25ea9282d964a14e8a2aed1ee10cf92946b1)
(b 89
(k 0x6594c633acb923c13d76d70b9449ce569965091f2746c226fb448c5738ad384d723d963894351)
(k 0x17285040a8ceba3accd933c28d6673cc456b84b123c142e14e9728499673992478a2a2a6acad093e48f5696263))))))))
(b 146
(b 180
(b 82
(k 0x5311265d1d17285090f72328ce307b918d21c67b2194d144d531aa6c8ca622a7b2046931b0c29893a128fa1f6b319f20c69d4557791a0ec5025b2e1e83a2a518e235e1228dbebb)
(b 130
(k 0x147564b88298c759505512ec6197747cac5451d865d8a5c3cdfacc945d8c930ce747ca619a4e498c4ced5949cc74d176158461992e2d8a3c9d262595139cad32cc92ed1f1934746cc745)
(k 0x15b45451ed74547d395c40c931dad8a599c651576a32722b2712ec4b4e64a4e98ac69232ec5728c9312c5f0716198e2a147649ec5728cbb0fc4b16b0693a5b10f6498e8a97)))
(b 132
(k 0x635cc24eb23ce732c16e5682a3e86a37510635c8e25999727051c257650992db1096783e9443f38ce70a6a15c8c6167091647d284e76280e2b387a26829be8a8fb435d9967f)
(b 100
(k 0xa1719ec630f6284c62d8a684a3493a3e73b245991aa19b6324a144cdf3650939cad31b141bead47d5246a5673a12649b6bb)
(b 92
(k 0x1c68d2f4db2060be0bea92168e3ba463c944938be54b8c5b122636a81c6b2a48f51b4c52341c176724898d2ec3)
(b 68
(b 204
(k 0xad20654922c342489127448c928527469b2b9044cae2a3c9b227679174d92758697059629766491e659421e49d234f506d511a5867f)
(k 0x1528b54cdb49cc932c2264e569772b17293a84e71034e8b61e531325034b922508fec3))
k0)))))
(b 81
(b 176
(k 0x544430a896c4621b84b52e549084dd4fdbc845c5ee1b08f522c9d33c8f05d7a9fc30dbed5a498c525525c96aa303fae6a28ba126d9074556ad704f354c647821a052eb1)
(b 186
(b 113
(k 0x259bf513f443384b135c28d1e8d8be6bc641bd46b5)
(b 149
(k 0x7da8ec32cd1735ca3025c7d9a0de4b518b68c9aeb5)
(k 0x27b345b2e44333ca33fcb135c2859a6d922569522366bc64cf19e5cb34b121a8d99ec328d1c2c4934b89e4597251811681259264f04f8697c3f2c48b9f66f9bd9af1)))
(b 196
(b 110
(k 0x3351522675a2e508f584c8c226ba112eb45ca147ed66307f9d9124594619e7f23e12bb)
(b 132
(k 0xff071760feb98387f8a87e4fc64db)
(b 99
(k 0x636dae48b2a4e124c9d2cca32c417d663f98acd)
(k 0x51cb92cc49a12aabd4bb10766b9c5c97a5d9861b66191e2311ecd1fec22a4bb30cb323c7f27e9251ceb30d1798a2c58873b354333c9d1d6a3b0cc620edf39de353))))
(b 206
(b 130
(k 0x1faa488cff47d090cc4328c7fac4e107748cbb2491e318f539c8f2ed4746cbe4eaa719)
(b 202
(k 0xdecd16cbd2e48b02d53a7f22cc6518662d8f6499623704ead5aec499a09d7daa2669ce8f9fe32589e24b)
(k 0x38467b2a1fd3ad798c93434116478fe7a98c9fa487f6b946709637514917c5b3f93e4597a5894755)))
(b 216
(b 56
(b 124
(k 0xba691fca2bf5472d46f226a2a12b34ece7)
(k 0x892449d0dc46a2c2a8fe4e9eb1916cd50cc186bb458c530cc6fd10745572b10e75d95a589663fa862cc9d39d6a6da8c4556a5191527d7236d1616b4748cbb50cfed7))
(b 46
(b 68
(k 0x37d0950c1f70761a26509ff3b061bed17a2aba6a9f2fd0b52e4d58c99ae7)
(k 0x1869316c7b1fccd049b0ca3599fa3f87e66963472d420f19499625199a3f91651515475075ac8c335febea7673b8c2d5466b9fabb))
(k 0x1fd156b96c97364f50ecfd0368b3547b23211e7a93c8b61a4c1ea895c8f2709b2478232ecb90d43f458c52d4fe630b38a91ecd)))
(b 226
(b 66
(k 0x8da2c8f276f5086a2cbda498a9339c525ea73a62e1091c6cb912e92818f15661a9888f73b3422ab95aa126d98ad7)
(k 0x45afa4793a7a93c4493a7f03fc5712839aa47a8d0310c6196ab115d5aa0a8a9b6d703fa2813a6383d24b139cb340c9e3d43b46d0339cfecd))
(k 0x232d541c8b3345763266b9d1517a2b30309318eb3498aadaf51596697a2b3956aa0f0d)))))))
(b 91
(b 176
(b 108
(k 0x6a98c8f)
(k 0x21aa1986f518631b9cf911e459fa2aaa1b84c65c866212c52d547610c511884b14ad4acf93198749084b15ea67a865a9277391e212f539d496194ca19072852539d726591e19f092852b39d6ad7))
(b 186
(k 0x33d9ab52c48118a5499e6491a25cd523c5333d86510a139d725886dcbd274cd4750ce746c47a1a8dc3d86f135c12787b54cd61837a8d6a649aee3)
(b 66
(b 153
(k 0x2b48d08a4698cf103c4e2cd62b64e311978a1291898ab48f3150d46523319c6c3)
(k 0x47ab4a137c7cb0d2b0c638c6330daa788c36691f0d2325082ea848f2b63e24ec9284cb2b6560ad28d661210286a330f3f50927d86f518a5a9c6d7))
(b 196
(b 68
(k 0xcf0e733d42c52b4284e762b24cb22c1aa8d3899ec32c433cfe3791eb5)
(k 0x23d5a50a94e705bb0962648a130cc9a399e5135c959868d9be1bcb547a122949f24d9e20f09454cb6b88ca841bd872773c8c096a12c68aba97a3f916f1))
(b 206
(k 0x1ce8d0e225a7c8f186259bc1fd72629625499a47873c9d865117af119a8c98658b8c515ea05d84b3c9d554811948d3f84618b1922ca308d1e212c322cc96a96263)
(b 216
(b 56
(k 0xcb424ad30ce71ce58a0e869ab471158c99a6b8cb37d3356d47424e7be897b2d098e86bd74e7838c346cf535ce77ec8c2d5966f99a619cee322ef1)
(k 0x5a8fc9314a2b92620e932d5cf230619fd077e8cb37ca12e883b64d57398ce3))
(k 0x2d4e26311e20f7d3d41fd6a8f31d2423e4eb1142849cecd16a5098a65962849ced7)))))))
(b 101
(b 82
(b 132
(k 0x5db7ce3444145725a9965dc248898a8f06d91a7288916a1)
(k 0x4b05b449862f9422ec6688bf48f1ea478f6e1032cba41258be47876cd1198d97688a4624896669192cc89315092eccb445ea284c33c511678536325f4451e53))
(b 124
(k 0x4945712c53186298ca289c691a2c21ab94597c142c5369168f)
(b 117
(k 0x3dbf4b123ce114c9313a4092e495267905f5d8a617c8f27dc2499c68b)
(k 0x13a5b23c8505f44942258b6b924c285726a9964990a3d95a47a345c9622c5fe08294d73192c5be1768b234971e6120812a916b950b6c0ee9f5c823cbe5b7085345962b5))))
(b 68
(b 89
(k 0x4ac9d0fea149cd73ad1b3e48f2568fa1ecb0fe32c35596711e469124a14e8be32c9747b0d09)
(b 87
(k 0x1f6bb3bc7da568fa26508a284994553fd270fb959b693b1425e4ea38a2458fe30942cf)
(k 0x8b0691751e4baa4c51e44e4fe47a842ec69478c323d755551541ca13d8f23acc3104ff08261a851132cfe9d)))
(b 180
(b 80
(k 0x13a73a2684a3e3ca0a9c9fc73ac30717c28b3925c549f19e709ce5c9464f8be47c94f5)
(k 0x23496298f23692e8f10c4291e4692e5f025b551a5a9f24f93a519dc5a82997d1a2747132cb346ccf1455db9d0930ca12593e7f))
(b 100
(k 0x11f270e7939ecbb12b389117399684ad424ecb166567c9d68f8655091e49e128d)
(b 132
(k 0x9f36c711a48b11e50a128d)
(b 148
(k 0x739bc7f23c234de3f893c453a212bb27d1e5b1526186e1451b23cbe788e72764a7b0f12e91a289768b)
(k 0x2a5ea4e9ced541cf63786f0c3b0a0e7b17ce74b8a29ecb5444bb45861d84cf424a1195111866ab9cfefd)))))))))))⟩,
⟨(b 102
(b 130
(b 196
(k 0x4e91a3d8fab73bcc536cbb09d62a944e8899c4eb549be48916cf093a5cf64991a88acc8d87ea1b1b758f2389221e55322e2e0c69d1ec87374f539e4ec3)
(b 187
(k 0x229fe9d2943f91a389ce4e94a49acc22d1a7388d244791ed6e545196e8246b315475117a88d21c8b11932d1a632c53ac3)
(b 190
(k 0xb0c5454d479290e3ca0b193fd0322c45d5d70b023c95382851e1ec345bb453e2e91a36879fea1a0289a1311)
(k 0x109889ea8aa2f3f10d7e870b24fb46e328183ccc6c350519546227fc8c22dda52636798a1bb60a6da2a22a4eb0cff2cdc251d1b4454128ce1a885161f5d414918a9d9589a3a86b8c563325))))
(b 148
(b 90
(k 0x2341fa94d91f545051668e23f91ab72a46493a288cd52b04b3a7e79a2e289bebb)
(b 65
(k 0x246369395277916c908ba456ed90cd36916a5050a2c7f1f4eb8d9cec307d8b88d2a471849428dacc0feb58d986349fe9296662861a2d4a1ad8209e6510c7f2f50e9d)
(b 75
(k 0x5dbbcd927454922469ce0f127a34a14eb0c468d23ea02b3)
(b 80
(k 0xc38d96f1541cd93d4ed1548722c4590e9f1168a97c2358a509da619667f)
(k 0x234224c63147d3049e598ee09c872dcfea330ca50b734916549065d9125096620c8b5281b9fc832dc771a4ed17cc13ad1ab5)))))
(b 160
(b 202
(k 0x28ec184a727da9e8bc647da2f1d1098ca02a19db2d22e3ecb51c5475462665a92a7a1a1671984c8c3049127992668325833b5193a4596610ec52ecb32d4ff1f)
(k 0x304bb30c7f374910935e98a4394a5d98211f679f4c12948bb0e2a4f0a52ecb38f99617586ef1559da4e4fe3a8c893a8759544a1c6491d262b0f1394f9ba8caaa9688cb052753d4122e2ac9))
(b 124
(b 178
(k 0x4c4a5274b75150f07e8785e4b8bf254042d5222f91a3f92e528a577ce42356e4192e4883e98c834ea02c116e4ea3667892975523085d3bc5f1867209ec143c5556e62aa4613be6287)
(b 186
(k 0x1831b1f6438e271aa4db404ada368fa8f450874e8d20bec34696611e8321d4b0f)
(k 0x16e8d21c49d3b8c8465830f96a3a0c6979c84e63a939752d39eea8f0b59c90e0a587c65054745b94a5898aed2d51f451da98aeaa4abaa0846bb4c1a28fb46d1349e7307)))
(b 178
(b 100
(b 180
(k 0x192652ec792dc7f1d64ea465dc6c7d0a95bb64659765b8f364a86e307b6496eb3)
(k 0x53cb724f6107d17b0427551608fe870bb808c63e96a4e91a6b864adc7d2ccd7234c53fc44dd0c9a89663e8e23bdb6365e6a196a2847d274872dcff39))
(b 88
(k 0x43af4b505d6196a64ce4b3374d7)
(b 82
(k 0x2dcba2faa241d24dd2c22d8a4a8b99545bac4c644c6229da8aaca928c8b6b0831c46a2d7025b25ae12cc92d4374190e145619747d3bc91224a10494393a4889d64b3cc739)
(k 0x18dbac524c18cc3234f23eb042358249a0271064c6e4a08d8db24bb30c7d29582348962a48d314b31f4a50a16094a3eb0dba7b))))
(b 100
(k 0xb782a3693c945b9fcc13bc4e9666c838d7659c155d3ec6eb64c936e3277d146086e4b8c52ecc93051e314c92edba598ef2d4b32dc8db24ff39)
(k 0x272769fac3043c34ba248ed4e9ce67af48f1668d93a49d053651e7391606e8fdf6c32cc713bc5f1fc2368d6193a6294a599b282974bb08d779b252a3e7297)))))))
(b 111
(b 130
(b 98
(b 152
(k 0xf59ea865313d4e54a8a87f59a8cff524276361d54a6ea0c9ca4a8d9ea96a3a73)
(k 0xb30e63e91ac320ccf0bc4e5063d9225f8e2398731ed871d2729689cacc7530e3a6787094c478888894d1b11c754e4cf20e327f))
(k 0x1e8a2c32f4183232fceb45e363996661a74ff33ca5106318ee618f6488e6b109d2ee36414c9274ea3c84660a3d8fa3cb948352966a3))
(b 148
(b 109
(k 0x1114e4fe54a7c8d304174fe4688b9f50151c756698693)
(b 179
(k 0x7f1a9b29d2a40baa15aa325499acf2ec0a2934759a518bb5a93ea5)
(k 0x1092fcfb3ac614fc4e9b26697a4794a46bc56710f46c8f49d3a16a652354acb28416a654e93e93a7e565534fd0144542ff0a928946509221d4632a4712d4a5194c34e82951e9d30d1ac1)))
(b 100
(b 175
(k 0x8a64a447529e1a8ca8b88a65822a84cb45dfe9d0a98297e41aba339ea9393a24a98a1d9a5aa9405e753f99a338d2528f6548e2b3)
(b 178
(k 0x52afc71052b947550d5118d191c50e07529acc4b21cff450439754a0bb176c8e20fa9f599d6a90cb8d8ea59b24ff)
(b 160
(k 0x2d54a3f8ea4799273374729ba8b8e22cc753f96b45)
(k 0x45c4ea369d9b2152a5324f11fd173667266bed314b5110a565a4a23c731fcdd41ed214a7d194752cc7f0659754a1f567393ad521cb0d13c7f474b33744954a328ea6c87f275671941e8b05))))
(b 124
(b 103
(k 0x4891ab519c6e838b0cb31176196687a4e5d2f99e9304c4e2c324ccf8a9d208629ac53120c5f1247b92a1c45d4a7193a5d91a8d9b2414fa8f)
(b 175
(k 0x469ec5d49acc24a8739906a5244438169d51e388e63b88a599e25896a9d)
(k 0xb349afc671dcb52c4831fc9109d7490e3f83f8bf3940d2619ea11f471ab28e8faa5479cc2c5224394a3391a3f84e9664f19c610ed2645c45d4b053d51b14acb23e74b051f45)))
(b 160
(k 0x47d1582399e27fa74b31eca528a5093a878f6469223fad450ce6609865281c53a59b047f878c293324618b3234c3878ff2cd923e8bd9fc1f63ab50b3968fa9cb9445d26879f63eb0ce69f)
(k 0x152cb3c4ff35cb32842cdba3e90e9ca7c5a5669c97a9308d608e60d739a7c45ce693619311fd4511e3e93a735a992272731fc445069f2cc8724a9309cc5d1e43926b10ce5293a445c659b0552e9))))))
(b 108
(b 130
(k 0x38a36bb09354acc73126549223d93e434e63cb0c43d8647a720baa98da4ea5093528fa5f93e39b3c88a4e7f849ce275b0cd2227273fd7e8f8cb49cff45ca93ad1f8d9b69d)
(b 154
(k 0x24a9d4752720d1f23e47850b6e021532567c442962e4e9668f861a5c872a4a5145b3a868f9ae73928bf404651ccd723e8f3cd833917e8085fb047d202ff32d3a22725474b33fd9eed)
(b 178
(k 0xcb33a4433d52508e50bd467f8ce872cc8924c9d27cc111b3e8766c9fe598752d48da8665a267fb053a30c7d2cc69245ae97)
(b 114
k0
(b 124
(k 0x78a5c2943f439224e83ea752f25196529fe4eccb4b5171590d9cb253fcfa8f)
(k 0x6938a37250ea3e8e68f4046197e3891b839ae2753e1b27d3051f3909f8ea5a7289e8caaa12e96c150f929e2838d9043afcfa4e4bb65a3c9d2cd07a29fea3))))))
(b 114
(b 130
(k 0x8d021dd6c38da0259aa4e71cccf0adc5d86a1ace7591b73a4625aeb45e2625b3d45d0350d136f9432cd1b8f860c4c499da43a8673b0ccb2cd1f1d64e9d)
(b 148
(k 0x1169110e8ba84d91d48d3c4c132cbb08bb663645a02a9046b0ce70ca43c4d1f287174589dc654330d96233173eceb30c713e91f46d2744c22ce233b0d1760a7411f45a749f4c56a61a3246526b3)
(b 160
(k 0x17d0f1cc0e71733c7d488935991a9f2ec3b62e45e3e939ce658c3305172cccb879131fd2739ccb11771a4e43a46c336ce69d0a630d163f87a4396607565a4660b0c7f1c4db14ce6a1)
(k 0xe659942c31fcdb0c382861bb4fd87a7446dfa60a1a6e8e68ea261d4871eceb44ddaa9043548fa4199e5984c5830d40421cc69c90649a74e533d1715))))
(b 117
(b 98
(b 76
(k 0xf593c0d174150f384e91bea1ada38527aa9fe9ec4440d0535a2650a1e8bcb4b39f6798fa8b838c9e8622ef57f9ab1d10f72a22a89d29c9ae43d1b445c3252469ca5b0d)
(k 0x1150ccf51f45f04c5d26b4ea72738c9355eafd0df6a9fa531229c8be3e8ea0fb154e4671fcf56ea4c22d3a3e9cee108ba2cf53854a598ced7))
(b 94
(b 132
(k 0x70c94b33fc22eed8e852c3d17929fee906152982389227982facca118e623e8a545dff15)
(b 146
(k 0x93d0ca1915495199c9aa72aaa5f1198aa0e81b7c05d6097c631ecb38acc492a2e8ca3a968d6ed)
(b 153
(k 0x21eb32ecb5)
(b 181
(k 0x14adf1fe399aa6496a5d922439ac1f60ea29825989d9f4b38a81d73932bb4736a8ec1e54a3e9aa5996a4891a2465d1d4e65da625f)
(k 0x6398c5582398ec35a94870fb35a7e0d6a5314c11464e17f153547f1ce2f61092bece28c9176f8adc3cfb7688ba94873066345)))))
(b 110
(k 0x70a94733a41f9d28b1fc1ccfa8b98292a2a0e6e9385169d)
(b 92
(k 0x13c872743a4be731e4913741154e9ad82438ee0731ab34672f9173ed2751d136aa942399a0e3133acbe6caa47f0ee17517284730d44932cbf2f9dab3)
(k 0xa52746b2850d39cf52cd454c4d71dc17cf2458e23391a5d9aa4893a87)))))
(b 99
(b 116
(b 90
(k 0x18c0f0ff66a7644ca371a7455035c6d3a8d025e371f28c733853a6d9fe750737a9c29399a46916a5)
(b 94
(k 0x27afd253753a248e6739d2832943262a39a027397c0e3193ce2ad7)
(k 0x11a7b20c3d49e519c2334e13d68a7719a274a34b49e15c9d8a9ea1d4e3235d28705d5996a439060f6c92cccd2951617475294e65f)))
(b 109
(k 0x51b94a917ca508bb3cfe52ad4cd0cd7f82eb34be549da93)
(k 0x45c7f9c66c8658e69d184dd3a93e47c8b061438e71746d9e22d17126ff44ccb4644b91e89916cd52afc45d9e658cd1c266b2cdf33d4a7f88bd141fe929862e8fb3ca937ccb39ad4c9)))
(b 123
(b 109
(k 0x5f2d4a92247f2741fc3b43477398be469ba2125d1c4fa9f0be5a9cea19fe3b9520d27343ce297091a7cfa878fe295fe0a29f234691f4e2a3)
(b 110
(k 0x65548fb1b27c89244e708d8a9ea399125f976e33fc829393363693945709234e53d515ea0fb17234e31946b8a9d2a5)
(b 113
(k 0xd51a9d046c3d3a9748ce51c4f31fc1950e38a4a236831c5aa2367d3f88343d0d4e4ef1de7137d1ea3)
(k 0x47a349d236a93bcff1f430a3222e5f23d4766878c3d2322ca325d1a3ba947f8ea3e8e30837a821d068f519aae525c2752e418fa849461851ecd529e6bf))))
(k 0x22e8fa0d82db37cbb2244e88b9f54a778ba3a87f23c3fa2e929de7d5d98a64a8c9f051a2491bfce35293a4697645cbf1d48ba2a4ba3682a948d244bb3ead49397e738a349e127f8a3a330939cfab3)))))))),
(b 111
(b 124
(b 92
(b 154
(k 0x48c928ba73a672941d1d0a787aa94782ed0d339e899c8e124a5cf39054c8d1e8292599842c95cf31)
(k 0x135262999ee70a9207a2ea3d051554f16499c2427b172aa6684b9e73070be41892d158a2e8ad8f505155090fe378be27b9e7241d457bc648c839cb4fb47a129e9fe273054ccf73fcff1d))
(b 102
(b 91
(k 0x28f053dc18cba3a87a918ad98c5316cda2f9ee8f11d82ab66a92541c5f514d5a1c6456e669187b0909cc260e2670792a4e969aa2725542632e7)
(k 0x7518a23d33474592ccea7f0ea4191ea922449dce91a6624aa956ce7184af419438ea127f887185ee28a8f185694ccd517d8a6d105368a3c1533232e79c892984e77ba3a85))
(b 82
(b 96
(k 0xea36976834a533131838a2b16e750e3294a12c512d6abdca2891a37459eb0a9aa9e6a83d4d6324cc912ec6d84ce445e668283ac6447164730ba368b2d5a1a125d9ff1d)
(k 0x11b9ca467ba54e73a5091d273a327baac8e92a9c91d1cc0f5da82ce4ff4ca3c87))
(k 0x26d39419b46705ea389b23dce6aa443386d1d51e3b906279fe5ac7447686091a1aa495426461172eaa4ab11736c2527998ab73ba41071948873264851d4792256222491558424df451e51d4dabcf7))))
(b 130
(b 82
(b 96
(k 0x46ced48d0913991ca4f713999c44e727aa8ab29488639a6eb0850ce73d5854f9ca22849ff1d0ea32922428ba3687527cc52a873b15058ea121522c8fd1d4240776d517128eb9e7319)
(b 98
(k 0x11d3852921cf50fb1113d85a6682a2284bb4730e741a4e9ea3a3ea23390ea88a7aa8aba8ea7319)
(k 0x176911199ea4e8ea22993dc475117088ec4632439d239aaced11148a3a41935769ee73888b155d20c5f476321518ca12939ce634753110ced1194c8da3e8ba5da0e72a7)))
(b 102
(k 0x9b0372aa0c5b3dc0b66d4f8f610e51194ea273051952741aa4c50a9464a6199da3e887419ee9c88497d36212a1ce4fd39c51dce3687a3d5ee849433dce79cc64c691)
(k 0x11973c9cf72c48ea7d3326452e6e2c66622e8f2c686b3a12a903cc75ce54873c5c4336a129b08eac51e2871d2453e318828da489e536af)))
(b 107
k0
(b 103
(b 154
(b 92
(k 0x13dad9294e686b9a62a79741ea6e84966a4a9e98c8c45e72f722a8e9db05)
(k 0x4748ea527a8af43425172ec5ce2e848ca338af334c414c8e5a98e55906246ed21e7a0b69514c8768855bb4731ed1e1757b2ed4348c652ce127f))
(b 82
(b 160
(k 0x3542414f359cc8ca4bdcbb59c22ef7554be4f87145e7223a9f45da343)
(k 0x73a1a67294f5053dc525ef1924c50d06a7ac2a4a12439364f94e49a3288ce40bb1d1d4b31350b2ee8627b17465ee1195a8fd310ba96b3946c7f3d13d5a936abc760ae1))
(k 0x49a73433dc439234cd3e5a9660f731c6450e36999ee5b5391b4cc8bbdd26f5414b39764751953dee598a1c5c4651da1a9e9bc14f549d26e1)))
(b 109
(b 82
(b 148
(k 0x8ca7c85a3265a6f0514724e7af709b4898a439263a9a223a7145d194fd0c8593927e32a4848cf49f4463ae7)
(k 0x4f926a293c9b0acf53dce727205949c568685a0a749ce850aba6c932c8fa6893e4e493244992add22129327dea73))
(k 0x4a5d2ab26cf713c1c2749f505174e7246161432fb850919d367ba4ca7))
(k 0x50d3f1cd1713f3307d85a2e74a4c750fa4a9327b93e328ab264934e49f999433a60a7f))))))
(b 123
(b 103
(b 169
(b 155
(k 0xacc95315450b454e13b4a18ab19)
(b 67
(k 0xe147cc5253b54b28f1908ea33479ea62a89d292d9c4b6228aaa28ccdc14f1d1a92e418bec58499c47f29c8726841abc93244cb4f)
(k 0xa1ce5114c4ed0ff1910e18f393b5193f9624756b465263154e35)))
(b 189
(k 0x5f34539292449fa3aa329695e539269c9aa709741d697a19624185597c714c483464fe3d5261ea5f539b411d709feaa58a4a9c92653a628cbdc20c9f689564991e5898e1d683254713994e9d)
(b 161
(k 0x50d12b3274c5131689635524ca70ca163494658a61)
(b 185
(k 0x4246563c1955e1eb448724443a3a4f8a74886a03aa5c9a892448722da2b303a8e2d12452e6390e5894e0fe38b44a72446193909454a4bd5313b4fd544d5384bec5)
(k 0x68c6d3d4e4c5154874bd370ca2cc7f1958f5ece927652b59d662d0c3d091638da1e8a723c9f31c932c58b33)))))
(b 109
(b 148
(k 0x35b9e6a5e956711a2489260e2752449aa3a88a2a5f3fd562863a934244d19a8ea711498ea2298a2a5f3fd2e7f08ea565f5595eb5)
(b 94
(b 75
(k 0x495cee93d45f4553914585a3a252e935a2a4a4f5514445cf39454fe730e994a72b12d22d9ea8a93116ca79c90f19)
(k 0x8928653c65351ccaf073638d657ad4930be49a2204d39d0d233fcc739e5298816a7d1d9cc3e8e6c74c6725393929c6b346327f))
(k 0x91bd49313c9c8e97690e689fc5a9163885f48c7d3fa0a739d2850b2579124552648827cfaaf2444755615a729d3883eabd6a4e4e9514ed524934b42464d4fa8a44922f5444fe73)))
(b 130
(b 107
(k 0x95c15273888e2a9cc25dd23e9164f92627dda98c2d1908e9c46b398964a4be8c8657694e7f)
(k 0x89143464713f8959fd1959d312ed22ab112b13148e98a13925e3293a169186a36b152258a9c3f87f1c46323c9320d7e46576262889fd0b3f515474418fa48a728ec657a3a4ed445274e5629d))
(b 102
k0
(b 115
(b 97
(k 0x455393a47a8fe8ca3a12f0b74a733f0a19c52e45a1674c14e1085af5ea888c69c9d28c9c32b)
(k 0x266ab464f727c399c24bcac25ce28a9c2931054ba2a949da398a20e69120ce93dd05559261054ba54853dd3e7f))
(k 0x7324cbb2ac4ad05388c559d054452723288cacfebd))))))
(b 153
(b 109
(b 148
(k 0x8584c66a4d9167f27e3a5ab451146493)
(b 94
(k 0x4a4faa7344b109b53a24555fa4d8e6589c40eafd2bd316896249ba43e922329a2448d24ca4e579620de890ec5f3156731d314d9352bc891d488b1d312c51902d8f7191988658a9ce339)
(k 0x2454efd1cc24d8e5596a4fba40d2712bcc521c4f2254ecd)))
(b 124
(k 0x27283a543a4e6559254b9451cd36af0714b90704e6ce2fc652e429d4610974a8e230b155e7b9121458ca5292a5cb54fd33184d520e7ea626a8c20d63ba5c75194618c83aa5d3394b1522a7)
(k 0x94ba4a7244d12acbb31c0998ece419522348fa3ac6471495314a4464be2a9363f5390a395465b48ea3eafe9ba131948b154e4e47d1cc9b2ed62d52d4e1)))
(b 165
(b 115
(k 0x3fa63153b4476ae1fe667bbd40e32b4eb544e84ea0c9f8596a7bb8425cb5948e64cd9a88ac425b1d3f8b58a9d2499c224c4ace220a9e9d2ee16d1)
(b 109
(k 0x4543a5471658e4f97a4d962730da0e67f2c4a7389763ea5c26c2867d85936d12ed5e9b9d644b84cd)
(k 0x7d3c976af2664c839ba5623c9565a976137232ed5e7bb348b384136938e285b857a5883897b0b344955798e5a9769d)))
(b 171
(b 145
(b 109
(k 0x94a4e8a91194bf2641cd4752d5742cfe579c445539b39d291a96252d13a616890f54e5a2578ca1157aa32d142d2352d124989153962a9)
(b 103
(k 0x94c554512b396396209ca26534342d4b46ece510e9588fe6524ca71392c49a4894e07f48b1ce94a8ca3a4f522a3f92729465a317)
(k 0x94ac5a2669aa8929c255d2669aaaf08bce4fa448ca45c996889c9a31725c651d4e90f52abf18e156892f4932bca78b8ca91)))
(b 193
(k 0x1227d2a49b334b52c4c72ec7a99a48a72749260eb390f4931b40bcbf2d4ba4e529629fd529527e969aa12ae96684e52268b1ca3aec6d2c55289)
(b 185
(b 103
(k 0x28b2b33527354566568bae253a3a62cb51b04aa5eaa3087f46d7b0713facd2b94ce40fe71688ea589126067230926e9)
(k 0x2452e95224b109157912d52ed1b3a44e557398cfcb457913394b85794e7d1d49909a5da16891ea749351ea523e8ea71a299ab3))
(b 201
(b 103
(k 0x2733d3fcac46ce995966c73144ae36598ea62a9c4a62a74a364b53946ce9959b4bb)
(k 0x8929c5524425abd399624ad2e74afc0daa74897e58932949129c976d51153a6161a2f53a5154e493399761130b4e4b11fa7aa329c9c52eb3))
(k 0x895995e549230b29d39)))))
(b 189
(b 87
(b 193
(k 0x244b531cb133426a9d5e99a5a8352c52954c5ceb12e5e8f54b61688aa25899abf)
(b 103
(k 0x2c7172fd273ac25d5e5a97e749d66d30e4f5298ba969baa248c8c2c64e9caa2f707f4b9ea749d69d)
(b 97
(k 0x452c4e12ccbf49cb51513857a9396a6d012e2ebd70a544888a75a4f0b)
(k 0x9751d23036d1d22bd42c95125354da74ac4c72d42326d3ad471f4b113517a18957bafc246f54287142ce64d87d1b50b48d394b81fd36d17099ab3))))
(b 115
(k 0x8cb44e92d41c2b53a5a23197a13b70b447324ce29d1394b97a999525aaa2749fccd)
(k 0xb25a8e27f26c9f2ac0d4774a53f489623a4a70a2c952e6d0f55e49b349916a1228f25d2d22d4e759260e29d5881b5629722cf55798e12e5ab852d29c7ab1caf3f81fda239926c72c529475d2a9)))
(b 124
(k 0x232919c891515330dc5b2a58a6d962a7)
(b 103
(k 0x2c48b4b44b60a4494e2c5156d9229720ae109ece62a4ba3a8c9c27b9fc22e9d1fd29414936893924d6288a3ae9)
(k 0x30ac44897625d625e882a4422d222da2296a4e8caf5c29d082b453e6d97616d6a748454e6db58afca7)))))))))⟩⟩,
⟨⟨(b 100
(b 180
(b 109
(k 0x4f90ecb0438ee1ead4c47f2843d612569ce7599693a9c21e1e729528388e21daa1dc7d4f883ce421e8a534450f20a8797e3b1dc9989ca04a151e1e9697e91b74feb7)
(b 133
(k 0x53a44b150d1339cf105d9034553a4a78a0e4f917385333ecfab7)
(b 149
(k 0xfab11c489374c9051d928f608fa3fa84d506491ac12fd1e6ab2c48e8a8ba8ea591d59448cfb4527cb92a4c982a4a07a7d324b91fdf6204c92761eb7)
(k 0x47a84b12dd0521264912488c136d427da2e588fa6f8673256e0fa8f374d5569942b4f250996182a12b47d354ea13987b24ad2ece13281aaee0b3b))))
(b 176
(b 82
(k 0x5d9f4b32aa6491ea73fc3d6aaa12a20a6f541cd54168607629ace4eb7)
(k 0x50b8498c1c672c55516e599ce6d96a588b92d4fa9f08fa9ca9baa4a96831a9e4e989fe23ead424df262ff6da3c4755a5c85daa28f53962d5))
(b 160
(k 0x47d45391825ba8e5d97e569974555453a8a9185696727849ba29ccd49d5189a1a8bcb41ccfa4495a11f59adce73fc733f9822dc4b2fcff324731fec14781fd4f1f44dbb1d)
(b 196
(b 170
(k 0x1421f0b35b9626b99cdd059b2d6a569ae5b9ba7702f6d86e93a0aa714e6d8ea7da0a1928d2ec6fb6e7629db24251337ccb77a3c788fa59887acd05194751f56e7f)
(k 0x11f4052d35421ee5a29ba80a124f9ab2544c4799a6e84ed4e98a3db64f96b0d082b8d96459b60f96e6c9822dd23404bf4f94e17847dcca129cdb6e8e536d276a811d66b737c3e9baa7354ff1d))
(b 192
(k 0x4b43bccd86a5a93aa270a3c7f21e50887d0d5136d273668b0708f82887b968a4faba70a5b25)
(k 0x1fd255447faa28f848d6a4b306925464b072a27396aa99ae5ba023fa4f1d212a8a467189999a8f869fe7886aa1f5121211f715461f455764ae5))))))
(b 112
(b 99
(b 82
(k 0x3e96f39154c90a79ca62788f129cb38c92cff3a43d4a6749ae31c448e9d25f0ff7a9d2a2a72819cc45cb329e3add)
(b 98
(k 0x929ec931dc969d28894cf50c32e8e23b92cdd03eb8525279266e9d25f02fb0cd9458fa59873bd533365fe73)
(k 0x813b82dd867f9c27729cd92790f5a4e10cd8092686dd439e1f5d2fc9436d265b9228794e31a2216645b0cf339af4435b681a4a538c37aa5add02cd02513b9fe5a926e9)))
(b 102
(b 117
(k 0x1ec7d1c4ad0fa669c28b116739ea6ca342a4a6a396a388631fdce911162ea2e0cc8b4fdb66c9d61c5473ae0a1fc5d3544993831a1c913061e81)
(b 153
(k 0x465111163f93e6cc249149c4668a4664ef53ac439c6939b2389224599b0f)
(b 171
(k 0xa58be3f9aa653bcf508722d522a96a4699ab309182a4e96a4a779eacf15292a8a46b64dd)
(k 0x2b4f32049137c21d666495a469c6b736443ac41b2a92b62e75877c5ccd366266d833e8edb7982e8cb053bdbe7d))))
(b 105
(b 86
(k 0x10d3f5114646a9ce7f966929ba6bc3c18e8ef52c41cf317ea22e91139297a879e28b952599252ce32e1)
(k 0xd54698ccd0be46a4a489ecb52c42446e3349e548aa739ba3383a59b253750d354be930f63b825a22bd3a4fa2f5ba6486ea4cfd384cd2f9ae8b))
(b 98
(b 117
(b 81
(k 0x5752d3848ba8e70ce4e92469fa2ef50e284a2f050f538a2ed9)
(b 83
(k 0x16e7facd2521c4d0e67f9c4bf2248b11d7fa4a458494e70f1a4e159a325f04b5b9ea399ba818929ccb74b46fbfe2253)
(k 0x17eb72a48d0b729a448b16e8ba4e339ea2f9fe45a24929ce7f9b25489c896b7374871cdaa71)))
(k 0xf367a24b33fc8d1c48b8e26f9fe8c9cebd17eb11521c47f46423aa4465c27d678f314c713d4e543cff49db26491a51c8c9ca3cc5ce707d549cb092342c5ca238bf273fd66b7))
(b 132
k0
(b 110
k0
(b 108
(k 0x14582a1c4358643a440fabd9ca4a5ba4ce9)
(b 103
(b 117
(k 0xceb7374f6891cc1ed7a23a1a9287ab050d2f99e8b0dd338e212559add0d2f8e6930f519d120fe9891ce21ab193d50d0e966a7293c94be87)
(k 0x1b27d087a24fb49ce333cd93d8494beb319d2648824b19a1912b313513234e33642127b599c67d43adcdf))
(k 0x466025f408fa44a1ac33fc0f6cd17e4a6e97a3391a14cdd43d2717ce940cfeb7)))))))))
(b 124
(b 90
(b 102
(k 0x1393e96c5318c8b1fc18681318da5a96245bb41fe0e629ea8c845ce64a5f07783e6d46986c10a62d83e70a5a87)
(b 105
(k 0x7f9e45517ca92443da2c8f9b6a3a2e5491d24dc223f1d48d1345dde7d)
(b 99
(k 0xb71cc1cd7e5ba2e4998a6111acb22c0e6517f91aa29ce328df275314650f24d86c1)
(k 0x1a516c304f1f4ea6c99624ae11ea7b18c5b7f986b71cc52cfa678da4e91a4c52d4bd2748d0f116848fa9192725618389d649b0c8d65aa41864a399da298a921ced1cd173943a45e72c94ef3e9feb1))))
(b 102
(k 0x2981f43982708b621c8b1f4933849e5d50f4055d39ccf2fc94469229385497ccf51526778919f517071865b99e469662848b18c5b5550e7f)
(b 108
(k 0x1d27713c7b15c671452a4732464a87)
(b 99
(k 0x1ce4a870a2c1c5f3d874a031d17ce60be7d3fc63404feb53744b5ba3982627093e4ab31fcee6082270f9ca4e70a630710f9ca4e999c239c9444e7292ba4be93)
(b 105
(k 0xeb4e9f40ee696e8fa748ae1f474a1eb330c8b2a4ef2fa4c91)
(k 0x5f3eacc08c99d025f0ec7d498389074345d33cbe931f5525f976c3244b50be5a8fe3b8848fab30ec0f7252749e309d2338fe771c4494f16199e2771949d3140d0d3a5665f49922b7))))))
(b 148
(b 102
(b 88
(k 0x15a9152cc92125dbbc2ecfad90b5b6acc4e6467aa5a879da0d2bd1f62292976c3)
(b 64
(k 0x50e473949c0febb9c93a6c922939831d21cfd11a4f9223e89cc1d5527cfe43c4449d86849ce598faa2c94468e7598e2548fa4896e4e893bb5111453f8f7391f5864e51117c9149db319)
(k 0xc31265089321e323e9865a8dc8f24416a8f3690e1d830d22554993c9d20e7686e438ef30cb3038a84875b922d92993a7f)))
(b 98
(k 0x2dd272521c734e4f5127194042fa2e84822e028f35e7223d23929012d4b335ce71d0398fe55298fa4491e1163394c5f16c2ce3a736187f16d1d5b8b76b97b11)
(b 110
(k 0x9f1d0dcf6488be298af0709660a2298a321ae8eab4b68f05093cbd83a722f9d2478c3224d723ccb8e9cc23e628388093a8f3a4a98ea2c3e9521f44b1ed42479167f)
(b 114
(k 0x4645714d59096aa4ae8ca1d312628b08b619b28b8731c47d4e96611f3a90e5322d427f226919b6799e28fa2e98896d8496bb416caf395163293)
(k 0x5bba4d522d86a9274cb0c338a3c77047a4db64691609339a3c8b61966a1)))))
(b 160
(b 102
(b 82
(k 0x186509ecd7232509ba48896a8b1949c8d5b9036194c1f63e8491a739091f5765146533c3d21e8cb656e28b194b50325a8cc2439e8a8ec9d1145d8663)
(k 0x8f0de32530b78c9866308d3051912d1e12cd54651d1828c8c18ed14c64f97a4f11d4651e0e3472452721daaaa97a4f96c1f4c93196a618d22a30d475da2ccc3299ae8b))
(b 98
(k 0x1fc3f9b654827c35ca09e6ac746a9fd5d8c94c2f8fe45b5d3906bad59623ab52fd421667f435171234fee680a5e25e535fa2f1d6197a73)
(b 114
(b 76
(k 0x1f48136d173ec7d97e8bb0ccb08d65a26388fe53ccb45d86a939c1fe3aa295222f135654f4fd014450f0cb5fc75862b2a2c7db6a1)
(k 0x7d232c106729a1ce511f4888c99c4f394299831d549ec2fa8a199da299828b08b7682cd6f1922ec3298ed22e7693d4b5458c94cff5093a7f))
(k 0x474872a48b32cd7116232e328a7352cdb3fc8b47a8439a8a183450d260c75114651e0e7412ccfeb5))))
(b 154
(b 108
(k 0x632a276a4aaca3cd721c93030c951e4f830d1f1d24cce60a220f86e43ce449e0e44e4aa49fe8fa2eb6a5aaca223fc9f2a4713ce3a73)
(k 0x14d45274a10ae6b9428b0c34696e5493a50a4c61873509268f03f94c737e81ccb78ece52611639acdae9f1252da721daad45982514cb0fa92a72a2a84e6b5))
(b 130
(b 102
(k 0x61c3c791ec230ccb10495da889561e778f2819fa232ed1fc9f24c874960a5b059c652658a223f85d986939fc79274cf31ce43e876c3d51474fd619ce8b)
(b 108
(k 0x82a3c732449f09ca3e0a48c7420b0d7683ec167293)
(k 0x17c7b2448f22c9d1054e49d23caeb71cc7705b499163e91a3f9ce5b880ce4db2dcfb0fe8b435523981870f9c98c3ea4cdb30420b1d40e86734eaf42b63239882bf46ea4c8e926736188ebf56e9f)))
(k 0x60a3c932b47681cd3aed3f5110ed80c3d8623f1d6d818cfeed444fd43552bd2222f48f769267e8a8bb4fd24c53619cea7)))))))),
(b 125
(b 124
(b 111
(b 82
(k 0x8296b19144a5234813eca9a728f09da0c33768a3c1cfb45c967d15776936ff13b4c91a4894a409130928e7fa66829224087d465f675)
(k 0x4b26e8a3f0ea3b90a40875499324f03abecff42506d505a9aa6d298ae1da419b49e1f46d3fcb68f))
(k 0x3ecff424479023e92a0f7b1a5475489fe04b419fc7513d12b53544484b9f475185321d552b107d4087f945071d512b3))
(b 130
(b 108
(k 0x1d5f64bb9cf742c9d1964ea227e92e8d03a9a672888446a339464fb42bcc198d21f6dd3aa22a9)
(b 111
(b 82
(k 0xa2886cca5aa8a724e51119c64ff524298be25a32a888650e7219a22fd1518c9fa6e9eaba830a12e73d4fd3de7283)
(k 0x79bf43cc912a51e5310c426329b1ec7d8fb1c48d1d50b3dc9b42885da5228487d9fa82d3d0920a849d489549fe83))
(k 0x20cf3073a648922cb24184c97c9b444813f87fa0d3a1cefb4450911140bf522bd2a41ae3229952a4a721fc8d0b2a9264164f6458a6811f5fa424a9212893dc42b2cff1f43ccaa3693a54a0506bb)))
(b 94
(k 0x212813dc42552fd26434d524089cc25124e8fa30a0ccb2ac07548b9cfb8c95224539444cb495fa4081546e548be752ad26b328a468e2859e61063a9a48913d52b1)
(b 82
(b 184
(k 0xe784a167fca429844c8cbb274c9b09525562216f452ecc92f5554dbf549)
(k 0xfd2a4c928a5d992ed192425715652b94aaaa8a92109548fa839cac315464515da9496a9c9b628b19444ff4e4fd59a66418ed14c8305f44632b72ed52f5))
(b 88
(k 0x25a4896a9c926d9325152accb05ac469e5d93a3a814ceb213d515488dd4e4fd17ced6587ec851524cc93b512b30279a4c92c8be5d80a67559beced848464191ea9)
(k 0xc9264712249d244b52424291264acc38ac28ca56a9035af5b2648835496a4f))))))
(b 121
(b 95
(b 197
(k 0x1cf1911991cdd572563d5fe8793a5ba0a4ad054ddce6c9c47f956739eaa11c25596e7fa525152d07f82ce5cf090cd8493a3e9420fb2938556424ff5b9ea1fc9b415354e4db285cefb)
(b 185
(k 0x613d4ab3fcdd274b70fd4a9b27fa2a959eb371067a9129ba32959e6a11217fa3e508ab2249d95bec55a56449fe5b94709)
(k 0x3eca14244ade65d96325c7f184bb28dce5b9123d5ff4720a284f3225ce38a6e4e9a6a187dc549d3f5059584e9fc4e8f22fac2f5335ff2f)))
(b 113
(b 99
(b 100
(k 0x571a46525c952347708d4e9ec13a3737519318d2218f611f314bd19259fc7d0f634a7613a8d7f8ba83)
(k 0x2ea34a3c1b67da3c9a4ea5c3710cb306d478ba6da2c4246a9b9e6248bae1069418d6112d94853b254c67f8e73b44b464f67f1fa8783fbfcf53cce1419b2d5))
(b 123
(b 82
(k 0x2c2ff425294e4385f651a167fa528f3b428a4b7b9da6ec6420a5f70a528c8a1c14fb3dcf39c9fee7)
(k 0x2351913a42846bdc8347b84b3106849ce9696646a2c468f6464fb20d1e59a5c1ae32829e67fa1604a8f3cd0b2764ac64c6d520a2748f469e65992aa3))
(b 171
(k 0x6509ccecdb3fce142d1e2868c9e74742dce8928c612ac6a879224753f95221683194ff5191ab7)
(k 0x82add4f106ff23e7f8fa549ce1fc4b5fe8c9ee215e6892d4a32a4a337232739fe859c210b6c9f50528f195b952fb))))
(b 161
(b 99
(k 0x4ea351931b049f0fc2d444a516e4e9ea6695285a22599446908d1fc691448330916ab)
(b 123
(k 0x12f53d3b42d37030a35565993a6b121a499a0ff11709fa51cac12ab52a6d65594a19a6d1c27f25d1a235468f0a35ab9c5151e4b9669693e6e83ed1a4a906ab6a8ab445614e49d39cdd3f87f23d4719)
(k 0x12b8ca2483952889fe224e273825667194ace728cdc257231a45139d12174210e56efb)))
(b 101
(b 99
(k 0x20c972cc7b22c7f06e66866906254584b20cfeab)
(k 0xfeb33d4d513c8b1841ce47ad5162d8fefb0f53686e3093a1c4fb1452e334918da8b5a9aa04b66a2c974649d03f45a0d563b519335661d412d06709da358be30aacfecb))
(b 89
(b 185
(b 99
(k 0x1fe7a99a95a6e519fa849f6191827699a51dd485912e1)
(k 0x23d12f507096689288c33708c9d56e585194ad2f144b3448c2fb05171e8947c243eca3329517f92a334c13b4a3c78c111ecd53ced424a3ba8559d49d425c21ea591d566cb))
(k 0x12af53ec3d512ff364355068c99a70aac65a9e389da798ab848ea0faab3b4f5464e17d88923cab0f51a8fa7fade8f0b))
(b 77
(k 0x29691adc79a565992a1ceb725c851f4ed23cab254b3a39c4182f52a6565bbec1667148d6f091197d895cb5197a9da33566cb)
(k 0x7d9641eb4f2766aa12cce727c4d4e75a93e6e91e4ad1c3346127542ab)))))))
(b 123
(b 113
(b 130
(b 82
(k 0x21ef339d190f526c2c42cb30511b2fa16738758c94af70dd94a922fa2252896ff)
(k 0x85c64fb424fd4146d28c853fc2160a9d8ea919ea7da161e51117c8b28dee1647512c5f3ec8328dfe8d0833c82ac3e364a9fe4285f1546d22c8da14eaf3))
(k 0x82c6543073ad5167a92e0859494d3907397cea8cb84fe58accf31618a82d4b28122c8520c9e11932964632dc6920d1e1448303b419a5192725b92cfea3))
(b 161
(b 109
(k 0x5f2249d37411a5fa1a325a94666c8c0e25f7092e66aac545c28c947110977e8b5514a9465c21fd9a4996275)
(k 0x2dc1d51b464a373a2245a350b2d4cd2a40eac1478be6ea225597a458fe6aa548c9451fc83354915659a8aa22709ea4592ea51aa5e885a34b120c7b3fd6e51891a3ca925d829d))
(b 101
(k 0x1357f9fa38935828e741616d508f36916309aa3f891c6cab0ff41ade0acd34c24c9e48c8d385162327b4b870c64ed3f84f20a7f24d9ab3)
(k 0x1fa21ea321511738a37f96a1ea853ece10a3489ea3f9164b93a70b9c4ebfccd414709265ba0a48ace468d02c51a4eb55ce252e70f5499da6696251a349d1268c99a589da7559c2c95))))
(b 133
(b 113
(b 99
(b 100
(k 0xf3478f6063079347512cfe4c93ab73ecff0f58fa6e849e67fa4a6a8f67d)
(k 0x769eca906347a5cb327515464247193ed594a5ea1f69b9e6848fa6322e727f2c41fca658b549ba167a96a08d9369f0f224997993ae1))
(b 171
(k 0x11b7997c272f38d8f3a1a7ea5a2e1398da8af39da041d5e65a9fe54adc16c9b4b9523cc9b45966246ed444ff3f9b689)
(b 165
(k 0xa7bec4d5eaed28c2c8fa3ccb71649b5193a76a04b1)
(k 0x51cfa2f936891197d9ea889528b93287b4c1fe2e07f47a333745d0b7aa0e1fd193550b7dadc4cd0f46d1728847adcb1465f64551b053dc25f478d68cc3d173ec6aa327aa8a7dced02f3))))
(b 111
(b 161
(b 77
(k 0x14f47c0fea913d4653d1f709ea90a8519146668fe388a36723efb2727aa426a90f53d19709f737)
(k 0x48ad47146567156fb16b170fe91942ac8e288a94275426a84ea8517524fe5199a7f944a7a6e799aaa199a8ca2e7d9fe81))
(b 95
(k 0x1fce719a8cbd439e2e9b93a66bec0c30f739394450f3ee768dbcd43066c84a2ff)
(k 0xc64f76926f5123489f63fb350904f7aa127da8c525fe79a624db541f68e8fa8684b841cf0f79a12a19ea811e67d9666a93611f231f59a4e839dea5310943dda7db34232e71f509a395688b84fea5)))
(k 0xaea52a4d50a2409528492a4c8fb1f43f91e26bcc954ad0952ad43dd02559eab33fc17d26768fe8a9525291124d390fe468f62e902ed7a82fa8489245392a463275aabd)))
(b 124
k0
(b 129
(b 113
(b 100
(k 0x13770a04a91fc792dc508aa5992a4292c50812cfe610e56e0feff2a5112d4fa4da0c2156e4c9fe236612cc5521502549641367f3088cadc7d50a0a4dc7d4149b4650275)
(k 0xfd73c84f525ca146426cf6e114f8d86a508b259aa461))
(b 111
(k 0x8d1192a5ee529fd152744d9528b94a4eb8499222408fe9d8c67f8833fca1464654c813c7f466769907f5a93679bdceaa3)
(k 0x145127f0f546a32889baa927499063278465f6f54b9ee2042464f46a0e8aa2ea10753860e7aa2a7fa6546c1)))
(b 99
(k 0x484a922c83454c10f58ca2a90a5c41852b9dfa8fa167d9fed507fd4d0b3488d9d5521bb398c9cea3)
(b 171
(k 0xa922c7ea5d150759ca2aa30ffa98a99d483409464c952d5)
(k 0x102fd7ba54fb09dc65451ac59409f67abcca953c0fe8f2cc97274a340bfc0974cc5d7730966a38f27d8ea21e90a8d453d48ca8a90a5c0b3053a9e68ba1e7db5502e7)))))))))⟩,
⟨(b 130
(b 187
(b 117
(k 0x2f399fc4590e4e8fea92dcb329448ac4ad2068ca7292a22465392c4e14463a9f13a23235809fe899ce93222829fa89a32465ce818634e831c75eaa7)
(k 0xff6090e4998a3a9969d36cad324a329c14643b956e7194e569fea50e75e8e24f9467f95a2468d1c47f538444fe5329c7b3fcad2a4a52f49d23288a8cc12c56eb3))
(b 185
(b 196
(k 0x53b0c610cf5e95b1f2dc59e1e829c2a3b2c5b99e59a8f0944c16f3d82a22df3ac2b5ce5894ef3)
(k 0x7093aa2e4c5153f8ea224465a87a1a43d3b810e19f9de30ca550df6729b67993b6f25a88a929ea8a72a06183438cd744465a9ea32a082deb719a2c1427d225993a5295a84843c6543525115054ef5))
(b 183
(b 102
(k 0x54cfd454b4630f24e91654d4488b6cf34648cb5280863889e65291739)
(k 0x20a7f3949ca22399cab320aa3274c13fc294b63b8c643ab493119679524695a778935996ebd1da4f51d3a67239a225f93ab1))
(b 190
(b 201
(k 0x14f82c44ef44c414a788a7289a1249a33015b438612ab9be5fa0a87c7545)
(k 0x22c9d619c4bfabc4cad2dccb37cff425051cea2a9e848afab2b6c34519ba9cc660a6dd1c425b6899fe1cf0f44cff22686a3a88a7c45a9d873f))
(b 186
(b 199
(k 0x54adca736c474935161e82b0cff186e5)
(k 0x23a2a2b121e8a8994e80c3c1f71982a26759fe88830d1da99d430d7e82d64575da82a73014461f431197d9b672aa20e7bd91689d7545186bf0e5adaf68994ec0ce61f47))
(b 182
(b 163
k0
(b 199
(k 0x4247533cad3bcbd3049137cbf2c43cd7ae30734f9625393a8992679a0a6f839c3d7ec3)
(k 0x2af011577aaa30f38480aceaba0a7997e6f8f3406267197b55d8359459e0288d0d7757c899965fa135387ce541)))
(k 0x59e0b4753ce136cf337c51e03130a7a9a262d74732d7753d4342567a2a230f)))))))
(b 148
(b 186
(b 102
(k 0xa1c9d0f54d3b4fc3713b7da1f7527ea3a4624f079dab35d0acdbd273356f2d19a8c8f3334db528cd5988f6c98745)
(k 0x9d01d4735859a5f5b93a935145b90ea333cd720c3fd425292736cc92b4bb2dd46548a3adcc12b559474bb4c59a8f0b76493a738fa599ae28f0f48d2761a329f))
(b 170
(b 187
(k 0x274ad08d5baf65095a6ba9489916d909d5e893404b76083fadd01539aec3126ff)
(k 0x13b12653c04eb37d4f14344e726f865a2650a133980c74fb4441e33b87a8aa0c7c0c1a1d155129e929eac288a321174523c7f35c9311322eba3fa9e7323))
(b 176
(b 114
(k 0x27db48723c9f555590b645aaaa727e91a32a08a79381dd54739ca62186a1cfe5a7f)
(b 154
(k 0x8f52ad4a121c619665ba7cad)
(k 0x2ce7ea32a48b12d9fa769ca4693a9c0a79cc7d315aa7a549b68b9fe96a3c2325b4754e29e5a339468b85aa9cb34c4b730d174b6ea7f88fd74f30b58fcfc4067f2d49eaa9f)))
(b 182
(k 0x1463e99647916539765162e262b345d454b53d80dd447976a2880d154e49bb453906459261970145c93748be3351722c5da9d1e48c1cd67012dca74fce41430122dd22ecb748ca13bd0147aaac1)
(b 180
(k 0x8b94eae84b21d3e5a9476527a9682dde29320ca72ce7298af412cbd9c9da4988f14c931ed4e518b728c7f2f50f45)
(k 0x21e3ebd3042f62ea2a468f9d287cc5093b5414e42a566565274ed233a4fd27e1214ec3284e787847bb4a727c80a8666a4e61cfc47ba6260fe5ebd56151527304ed3a474b362f2d))))))
(b 154
(b 108
(b 196
(k 0x28a8f9293e5b10cd724c24e0254a8a6721c45c9f3ce3abea5a88a0e73)
(k 0x5148723c23e8b2512d4fd9a79a4e5ac742a3453b90e10f3d27d254b43190f452d4e654bf449eda9685e23c733cc678ec4493))
(b 116
(k 0x35c8932cb728419cd752942830a216e53549e65f93a8723a83a8276a8a9693a50a4c23aa55b9ae83a223345136ce33fc8b24d428f)
(b 110
(k 0x14541a6245c944b11621eb741a4f11061cfe3a93bb41da8b308b65b9922182a4fab7285073911f49e229281d93e52b0c7194a4eadc891394fd9e54a863a73)
(b 98
(k 0x21ec3494a922d314e4388fe5fa0c16e619ca4c2ccfe5291e6494262838acc532dcff619cc27292add316181cce2c35995ad7)
(k 0x16e7f8ece4870a532c76ab57e5483ec754541d31039a4e722f661a2a1e7fc956e8f)))))
(b 160
(b 82
(b 102
(b 202
(k 0x16ea320ced1139c8a66692776c74fd06e299da1d8b6518f64185ac8d3b54c4f25893dad0f19)
(k 0x5aaf4c32ec247119f9da9390e8c814eaa872ce5a0c65d44527474b328e72a90bb3e98648bbc8eaaa939868c86163aaa92e730f))
(b 114
(k 0x12ced5140bd02a190e5a9cc14e1e4e4ed14ce645a84ef0599edda17d0643859bb48730ca61f4cb2cce6a9)
(k 0x50d14cb334285667f9ae1cca943ccb0879d68a54accff5ba8cc322c1dca1398fa419ae1661d9ccd761854c5cff2749c91d4b539399ae88acd6e9f)))
(b 114
(b 76
(k 0x618a6a11c4b72cc9f145475174e942b511d29a2e1d63ea3a4e0d2713ed2751e26a9)
(k 0x1825b13a538ce5998211c0945c3c53bbc72a32939418eaba2848b3bca749e5a22cc129c83a293c2267d14ccb49cf6374c14194e1127b27cb6438474be939ec8720cce4e4534748330516a9))
(b 98
(b 76
(k 0x4f64ec320ca105ab2ee65faa26d8530ed871d0aec8d276190d4756ad7)
(k 0x43adcdd32cc317c2735d8ca7a29b9423f3b4f5fa8c9ba9c8bf2b4dd45d471d04f5b88629a326ea9c8686788a8243a4e23aa39ca7ad7))
(b 90
(b 202
(k 0x2dc49d965b85343a8cb50cb5b9e27322ced1da3186346546548876696a45a9c10f32a84bb9d96eb58246cb47d4650a8f1922ccd1cdc67785bb352328c5536d4ac1)
(k 0x49c96b34a92d42f232e535c28cad8b9ae509161525add4cd6585297e50dd52d19d831d18952551565418f8a93365a9382d6e64f22ccd8e9baa7))
(k 0x16650c65462f8ce4e9525690e45851e771950d515748b53986dd)))))
(b 124
(b 175
(b 202
(k 0x8720cb11dc7b05bacc9d3b926186a928c9d4393c7314e76a3a39a3f07045cb38cadcad5191665b744388cb74a721d6e4897e5d96a399fc14acb439b25694e3991629dda2dc9d5acef38d828f)
(b 146
(k 0x30410e6119d4a3053a475254b53159adc4696e5f8931fd666ca840eab3499464c516ad)
(k 0x139076c365aaea3c22d699887f284b123ca710d39f1a3fcc673070734994729d59475694c4e7279193949314e8f1ceba202a75665b25)))
(b 157
(k 0x1f63ead32d1e61c350715a588fe53856c5ccb3051f1d)
(b 169
(b 202
(k 0x599dc8b9969295aa322ca92c44644b3f9da109b9d4c8b49c2f92a9c730a3a3e7d3663245a5a938e68ea2e0bf76c7e4a8f)
(k 0x13947a9411751d1ea52cccf1fc735b83aa3c912348b5692558da4c329c12d71adeca8e99653d3147d4783859addba28701475594c44767298cfe4aa9))
(b 163
(k 0x47c7d17113509669dd5d274942dc9d4991e588934754a107b4c7d1345ccf4946ecb5427313947a82a1a0e938acd0d2751e4aa9)
(k 0x609853f478ee438fea12d4c32c4a713c3fd3a61c9c5196247880c95173c47f50861c05074254f45)))))
(b 100
(b 196
(b 82
(k 0x1ed66a12d47d2ec8f10f5d8399c566cb0b3444dd3bd923e90ea7078b8e0a7d99253854a9c736c88cd14c92a43c5194093a50a22232dd3ac3d66b7)
(b 90
(k 0x232e31ed151d1cca936414aa95b99214a612a4c96591653c140a764a34752de76106cb2dd4a305c66cc3c93832984a78fa1e8ba86848fadb0a75697e60996ef)
(b 98
(k 0x56c5c7d11d3956e589deb336c8b0b7648e628eb344487879decb)
(k 0x1197d9de8796b4511955596670ef6096a5b9626b8ae193312dc7320a5aa326dd14d73bcee1f0ce0b35bc650d41cfb3ccd73b9de36d0f23aef21cd92ed4edd))))
(b 190
(k 0xa1a4a54c450d3ecef514dd087d15273651e4f8fe6ea765652527d656245995add4460b19)
(b 180
(k 0x246c171a3cbf41ca72cc7f36d3b3744ed253651e22ed96eaba3fc3c2cc6e32d1e192cb1fd0e32cb729e4a0b7adc954f45d4747dbb05)
(k 0x12c8f3751738d0d22e8785e6c9ba6dc9482a4a938fe1de9392cdb3060f31))))
(k 0x1b6a130ca92b43f829a7ced6191ea704e9cd0561a866d9013f50d87a2210176a22c377898c3447e026ea1aed3f552bd))))))),
(b 184
(b 82
(b 109
(b 75
(k 0x1454e4737db3c3a93a14509829f6b73fc177434661e89a7e8fa12298ea7e9d639a4ee715137a22349c60b5d15cf0f415095d850e12bb2dd1f3a9fed7)
(k 0xed1b3ac733749d284ff0513685a7d93a0a2828430f3ac82bec9d3fceab716e73a3295a86289fe6ea140eb62b9d4e3ea120ea43164790c56e509fea3073bed4e051849d4791b4315b9127f942cf))
(b 113
(b 132
(k 0x2a2df554425f65ba3e6fccd0f20e73a5682a1e516128da9c2268b17116ff)
(k 0x7d828c241d7f374f96544b3254520aa2a723353c642dc5510d392754e4588d94ccf8b9cefd3fc0714eb9cb741509539be45887ade2e3e9fea3))
(b 111
(k 0x1f261a7b0515b87986679f6328da4ec5c8507eaa59e4293a52a9c9ea4eff)
(k 0xa50e74e9126d94a7c8fa38a9c85284ff084b3db642849bfcfd29d194eaf41f6a53e9162cf1b27414d7a8f09aaa9becf374d78b9fe1ce7b33c9f4e4205f64ebf54ec3))))
(b 94
(b 170
(k 0x2628f9f48b11938a3e2faccdf1faff4940775d8fc5f8c9cec484eaecc539c6f30c5f7e946a7)
(b 146
(k 0x53a8c634c43edaeb351d1b0a353aec7312553a622f8de318e6c3)
(b 186
(b 66
(k 0x2ec733f5315641855a5298a415664594ed7)
(b 74
(k 0xbb46e8a72a8cc34c48d97615a2361bf5690bba2876729fe38ac462966a38e31d4915a88bcc586d7)
(k 0x309cab135c8b1cc5a864976a737e32628bb2b4b346cb57e838b94ff46c46e3e7f8e25758a620d2b3274ad324c529c8b21dae3f)))
(k 0x2b2732628dbf4ad11b67ac4a309d2c58650992629665691693b5c2c63e30a621fa9d28cc535c43ce282a3eb32c5091626ba0a53d042ed6aac9fa50d3161a3659c5cdf45))))
(b 88
(b 132
(k 0x1be8a8727c7541c147779c4de4f9c6b323c838de4f9fe2f966c31227caaa8b9be424f94947d37c6e12c5f1c4770ae25a3c45d5a7f9128f9f6144e26f9beba14e4792c630ada889a259bea19be8abb)
(b 164
(k 0x9893e92b0cc92cca72ec5f1311bc1c15d6187d3aa3adeb09cef91f283a3ab6aaa46e5abd06f44e2e95a127385ebecc3539bf45)
(k 0x125969d428aa76e94537ad27c8df5151ebb2d42d4e60f86e5185754e988de0e478ad1cd070fcbd091a3e2eb598e8b39)))
(b 74
(b 202
(k 0x2276b4ac5da1e6cb9d091f43a96a15f829d56e5898a21ee72dd0537cad42577250d95ba12a18fa50a3f1702cb9d4e144755b8821ce3c944871d4e23e942b3)
(b 214
(k 0x63284e3144752cd051f4a937c38a26568d76fa2e3e9febb03ac146a4e9f2568f259871c147549cff2cca2b7)
(k 0xfafb6ba36729cf254f44254e989fe589ce47a1a9ea0e1b8276ab174cdf259e34496e22ab0d2dce753892add0572a632d)))
(k 0x2d67aaca4a2ccb52ec534968a176a72ceba14c6c98a569925a8812751b5da9c3ef9176598939ec21c8d2ce8a91b14102492b90ebb53a5add13945d4a569927f976514fa8f)))))
(b 190
(b 88
(b 114
(k 0x6251147662c126286ce4531cc3fe3639a1e53ca74c61a212fba29cefd28a8d8a2c351f44c7347509404cf7da6228e8930cb33ed097785da3ca128a86886c34261eed)
(b 116
(k 0x145339bc98b751d28a43d1d98a4a9ca228f)
(b 117
(k 0x5948699e9290a21a854f8ae398a63fbf48f19e28aad33c6b15c73494de428a619d453f85a4c6e5435254e51eed)
(k 0xed4944960a7ea22729bc872949f0e733dfa39946b31fcdd0fd538868d6ad4c4849bf4539cde3f4df3f9254e51e10d6fa1e84bb5babb))))
(b 114
k0
(b 98
k0
(b 82
(k 0x519faa70a74eb0c6193a3899eb30b350a4e849f6b7176378a8c15313b42569d51bf483538176fd5ba8c7330e2ea0812e32232fd5b942a31cd674508cacd865b9ca98976dd)
(b 94
(b 146
(k 0x4c446d828ba1e59c6541092c158662a1e50a2e1422b6051d10d3160821bed66ed)
(b 90
(k 0xe6c32c4ff05639a4a9ca62519f4096edb48c6399466f10506d4347e8ab6a728e882d9662c1)
(b 74
(k 0x21e88a63013f47eb3c19d31888d6538c34ed317ec6c04dda519fa398c329d319cc9443ca72c4bb2ccad39595505da495174c50f425fb45)
(k 0x131086729fa7b2c453a8a8306946d3a6c9068287b564cf414711a5819c95c5896673))))
(k 0x16660c14ce29a37192aa151a294eb72edfa46d25564df39cb1616224354546cef556626e82729d879fa58c950d31505729bc308360af45475823ea72494c12ed1d98830a94c52b4bb1f5ca7fa228f))))))
(b 196
(b 114
k0
(b 98
k0
(b 94
(b 170
(b 102
(k 0x14756c152b3ec5f4244049d3d9763190a2f905215021026367b0c45a1e60a36e7)
(k 0x6188b495da598ff81166aa9425d8c16f843e67551f47137d432ccae1db333fd14125809dac344ece2edbe849ce102c31f4c1a1c743ad86959e6a39be081b3b0ce75161e678b3daddf31))
(b 186
(b 181
(k 0x37cfa571841f12c2d4ad2edda2ed4e6f9bd551175095a8f9be1023aafaed37d8660830d927b33cad5381868f0f45c5a586fb5d8fc22ec35a9825396656859dca98b0ca739d765f)
(b 175
(k 0x3949d1868c9ca398de30c8b3051f4521261afa8fab6c483aab4a52ce8e34b5ca38b3d1d5b618d3010a76098698976e7)
(b 169
(k 0xafb7d4342437d766794e6ba126947c287536fa028ba4e8fcc475902a9a025399ef3)
(k 0x1af19404cf2c28094eb79ce2035d48d1751dae8e8c4c4ce737d4323d731bd0947e8a3d1458ca3a8b9ae809ce69))))
(b 202
(k 0xf345d1b30482a828ba1e21f3146cfb1c583191868d94246e562dafb899ce6f9e6849bc1767d618fd2ed4e518de0f6ed1c41d5ae768e31947d667f)
(k 0x60c6d054c414ad746d82b69cb1922c43cc6d688dcc4f360c742cf1b45d273b4c12b917564a77e9ae2630f45d1f37c7149ca78888daec46dfac31fa67accff55))))
(b 82
(k 0x5bc44a74acdf44d091f48c8652dc811cebb53942378ea45882a3ab747d431096b9ce508d948d6f19598fb451095d8629948546d4e77916528fa0fb739c4890b2528ea73adc7d2856707)
(b 90
(k 0x10f60a3b3102ee3ac135f1aaec1da56152510d3798a495765899283a3a0df839450d3251618c50a1a3394a1b142258ca33c748c95d8345)
(b 74
(b 202
(k 0x5652345d0940445dbe79a2684859a3651114fb3644950982a36752ed6e73bf4ef093b5d6699a3620ab31951b5b9de6f9094ace753c1c3a9f6829b63190e20ac92ce8e21e8487d2b1f4e72c5770d)
(k 0x4f6631129c888ce2bab30d1cec096e1670f1351b3bdae6f98253c1ce505bc3dcac082861e5da0b5d6ba1a9894f25))
(k 0x6faec672d45088e33b0415c513d94a34a1a0ea5d9dcb5414ef38acd25)))))))
(b 180
(b 82
(k 0xa29d21c8501c53a4b538a6bb3647509d53a4e8fa36829420593a9ec8748cfb5bacc7d)
(b 90
(k 0x5b97630c5c829f4c910f15542328f23394a8d86f9d4651c60ac1)
(k 0x7719c5725c53031a9c670675ba2e608c4c9d4e9287e1e15b4749d1714a598ce6c8eab70c10fb7e0af90c12cca7274d9879768d85da9cb714c7519c1d5bec10755bace0add)))
(b 164
(k 0x13109887d1356c67878b719d0982be4db3ec123a7a12b33ed6e29d767f22e6094e568a759a0a589be0675995a51204d912532a4e489d56e4150f36d766f)
(b 192
(k 0xa8b1260c34a5899a8f4f5852b39e1a939bc7f24e297673cca149e1e29e8b7785bacd331f4c129e0b0705bd9d173955150cf30df8987843e8f6945c92a2f8948e0af9)
(k 0xff4f45c2cef247c34f91177d820d92939b26f2ecdb23eb325)))))))⟩⟩⟩,
⟨⟨⟨(b 105
(b 153
(b 187
(k 0x10e209d45f2f429c5f27cb33fcd546c9718d92749625e944cd2d48d3ac53a369f9aa9daf6106bd46a5691)
(k 0x46592669ca46d2cf508cb24f3879ea6aa7e4696a7499a7146c2ce5518ca20bf0f6694e3896a43cb9334b54685cd2ccd53cd53853b55ce979a441c60e9190e15b43c94b33350748d59879feeb))
(b 113
(b 179
(k 0x46419aef459fe799726ac34e938456e4a79a1f0110e7f9ca66a565496a488fa76967244ed3f5e71b11e43ace488fa256b550ced46512f5)
(b 147
(k 0x4b43362688a466bbbc8e9ae8cb844657251835c94a722d3d11dba2d4a76b96315)
(b 115
(k 0xd522cdd21c3b1dc35a027f9da2ca1e41a5cb10f343e36969de749c28f3d4d7)
(k 0xcd2354f0ff7aa1e6e8a7808dd798d528c693746e8b26ba9ea72c44ae2a809e67da39c48aa1a7aa36144291861e8088691f67455e691))))
(b 103
(k 0x53bb4cd104b537cb92c4116fd464715e98a1d96611731314a33d5192cc9307ad0ca28d9ba869d66fae48e47962870b26697258a44599e6518226f98a18c6921cc5759227d)
(b 63
(b 203
(k 0x22cd50a2a723ca527c7a8e28b8439c5aa3e851459d6bd184b12cc28669a9a568dafc2954e4b9163ead4294c23e962789662cdbacd)
(b 213
(k 0xbf125879d2919ba86a2a494ff8dbad013c4d50f55e962294f55a85f3c5013759b17)
(b 223
(b 187
(k 0x29417eaaa197a47bc47a91e80a36d52cc479aa7abb40f56496cd22891a5999aa712570a2a7a87ac550eff)
(k 0x12353d2b4b4bf4fce1119899e6a1bacef3d44adb6729fe2cd25668a55a829f258ac6d0d515e717))
(k 0x53c9d17444f32d47533419327288e30119a48887b95d66d97e22ab536c7894acd3162e144a711475315132951b11543cacb31da6b9ea8dbfe4f83))))
(b 73
(b 90
(k 0x5fba4bd25ce52d428a2c2d4d22898a5fbd43b4a231a02928ea6e922cd)
(b 160
(k 0x1cabf59c7107d38922a78ea52d1c22c8e538d662c9c2899a5393e3196b17)
(k 0xdb334f34ad190a766a33152c50f19424f19288fa628d5145273887d5f99a48c04939d6388a2629be5f9d2d703ebcd726aa321731737c9f24ca78a97e0fb252cc474659add)))
(b 53
(b 213
(k 0x4049111997afd4f1158da1e86bac1ad1a8693a6eb7c2f5ea6297e809ba22a5f495013759b17)
(b 193
(k 0x49c65d67224dd8b92221e4e9fa032b21e48a2a86a374f1ba8c9ae7096a6da1a2e53f2d4cd45e36df1190b391e728cc6ced2b8d6123272fe0233498a3253907154acdb6e962f3)
(b 160
(k 0x7fafc0d367238e23597e17e8795c9c910475e93e7299a5996b17)
(b 178
(k 0x29cf33ac8749d010934393a6ea1aa78df6b91c9fa2e315be8091b40513799ae7d0f1929ae6ea02599193850e6b06fa74fa439e6b1)
(k 0x4ac713ccdf41c91092ae4cd288939bf1918c7d3b4932c5aa35c6c11ca25f9be233273ad2b3fdae799273cd1727e02e1)))))
(b 193
(b 33
(k 0xf352afc0b6bf1348e1a86e6494a79124374f24111e911f413e7d629841f44149ceb2fcae17e3b80841ae4cd2fc476e962184bf3aca30c680b351e69)
(k 0x3ac668a2315d611572a5ccd5fd0c21cb53162e1cb152d51975cac18cb533522465d74f28e21c7d465d686a02116dd1f57ef3))
(k 0x5ca95be7902d439c47d2244918454eb64350fa5a4e22b2553cf545e5653c28cb93c91a66b7c8f2c63669))))))))
(b 108
(b 159
(b 178
(k 0x434bb46cbf244a50e252a1a37a22489aa7f98281272b394a3c5be86866a954e6ab3c519224b982d7)
(b 154
(k 0x2ee8b1320276c753b4ad2349d3339d0f41c4968ead9cf1135cff)
(k 0xdf4525cbf10c4f46c671cc50e729294e4f9b28d97a3eae44651e86a3a8d8de28b1946c29d471968a869cf0f1f64acd1225f9b6678e6d5)))
(b 147
(k 0x3ebec2ee8a8d93aa307327db65eae4538decd0db679225f9de869027d952d50d75d4a5259222d4d71be7235ccf8885c99acf4350f15)
(b 153
(k 0x46466a4a88a325d98248c3cd909ca8d769393a6abec9399ae9)
(b 165
(k 0x1252e51b09d87a372d204d54cc8eba4eb22e5a8e266c543a515408d53a5152c912999b327)
(b 177
(k 0x1f69d74a2a5194eb5144633ac4e5f6a91398bb3413ac1318aa6794a868e60e7273ad528906096a973361e6a8d7354a92d5f60d7a1c64b53062a16b25305d205160a747499eb329cd93564e71)
(k 0x86c5c14745479da39a1afb24e83ba435e727294a48a2315))))))
(b 102
(b 153
(b 187
(k 0x1c54670b047f1a4b5051609e65ab24cd33c14471649ea66912b3)
(b 163
(k 0x7ea1c7f0c17a9c2b540c12ce25996a4e8b32e4d74387aa7582154f538d9319)
(k 0x11902233938d1d765a91975b84cd364910bb8c99af51471fce15d9927a96a759316692209cb0502bb1255d9666eaa671166eb246330f)))
(b 159
(b 178
(k 0x8137c614052707b6490ea3364eb0e260992529226b1472952e8696a80902669525e90e6781fdae8dd3c40cac4e62687a62a0a028da47195d9642d4c130952388cf37cd745d76759227d)
(k 0x7164c9ccd08f355764357266ce4515722ca729991e668fb1b139514cda785da04bd35cdd8c88b2d4c147c3c102a52ee36446026b8a2aecc9445258c845c751933487304f1495453651ee1))
(b 147
(b 113
(k 0x8d4b47f46497272db1da839ae1ae878ca3a888fae10d73e8b2819526d9c2358e344c5f4ac4acb36b2363315)
(k 0x10e9d03f8d4db1ad4a43952b93748f1f4cd19a0e10ed1d4a7d902469524e85a19a91295c6b5))
(b 165
(k 0x6daec1153ec06ae6099271098d5c51206868da1e968928cabb1f4b9225b7173ac11e595293a389d6cd03d54ac1324b327)
(b 177
(b 81
(k 0x8c9eb0116a11959c04e3389b277a3747334275c2152892ccb5335eb1716654bac0959c496bb2e5178c8bb54aa6609194941072b5d96651ce4c13b56afb)
(b 75
(k 0x1f6c92ec10f25aee8e325f66cc64eb1272d5922758243828e8f19354e15d964040c662a87599821eac9384d5454dd305766b09cc3cd515d8cbd4e1365765a9169399a8f)
(k 0xc9304bb184eb23c3d4b27d91eb5)))
(k 0x16a54a44bb2325a9c22d62a96a667787d6d9bb170592a4a2679c7273ac598aaa19235aa4e5487a8e3191f4a95d9bafb))))))
(b 114
(b 103
(k 0x7d1cc750eb608e653cf135421c864193e2b8fe590f543983191aa8f388c53ac8953d3f4bd173ec4c23717435aa489024788bc048f709ba39bcc3993a11510d3a87434732c8e1479badf)
(b 97
(b 147
(k 0x16446cdb3c4b2329ca47a1c819b6458633f53d3c507709ccdd)
(b 153
(k 0x87d0d193ac4198270916449ba438d20357a9cdff27)
(k 0x11176b8515354bb116398fe22ee150cb5454fa40870bc4d51f4b5081234b25aa325db04e313081399c299a369690e609d66aa2a182f5939caff)))
(k 0xb27d49ce53ac892343cd16378e25987a8d5fe4891273838ae48b10c733ea7cbb)))
(b 81
(k 0x2fcdaf352a6673ae4e51c4eb3eca30799fe2a8c90e77a363391e7a91674aec913041c49f8c9fe72accdb274389763092e5293a51cbb275be51d012ed7e75922b5)
(b 87
(k 0x13352ae4bf2ecc12cc2cd2e609d64897e4993e519772b0bb5f897a9469314511b64e75bfc4e99260976e7)
(k 0xb98a9d2f31fcbb27437cde5ca8c0fd4ab50bb51b9c5292e7f86fa2cff5187fbd56a8f27cb3))))))),
(b 178
(b 196
(b 82
(k 0xc3428df172a66198aa71f47522ca129e899868487118485508fab3)
(b 66
(b 102
(k 0x19ed4adcc5294792343508d5baa6ad2448b11621c811450ac3)
(k 0x18242add0d0c3a3acc232855b986508569d48559a4c8b0a1599822846f304b30f330a156e679162dc610bec350ac12b4408368b2cd8731))
(b 74
(k 0xad6f693ccc35841d56e61a4cdf22c1c566899e66f8df6190954c7530d6f4514f5b966958fa02bb4b3c491ed8731202a7)
(k 0xb28e8c20906d2e59850b047d25c30542998c2b5a1ea7a2e59d151d1868b2b8a9a954e3f))))
(b 180
(b 102
(k 0x5ba348110e61966629fc214b34394a08742b0cc540982568fc3891a409821028540571618879c448e66878c24367690a156e5f)
(b 109
(k 0x751c50d4c4c347c4b0511da3e2147121cfb5b9fcad049d9d5a67a3e86898b750d6183d984711b43d1fc99a156e5f)
(k 0xad30d45404ac8a3be57124d61504bea2adc988619763f4388e7d0574190e5b8b70a961a1a5da146d25c712fb047f)))
(b 192
(b 86
(k 0x5850d3747d29ca90fab311f1e982a89066e98aa110a0bea745c433fc372c821dac615447f50adc2748a2c8a60c49d1e48b25c1fae2a9678c2144165420e9ba430b2086c129d026e9665f22d0ac3)
(b 74
(k 0x1c58a3aab47d20491274df0e24ea567999e7faecc10eab08c248ae615a38a44b33fcacae29d7cadc246b26ea8a4096e248a63d891808a92ed8a7183daa4bb164ad4ea8ec3)
(b 66
(b 174
(k 0x1063a92654d95995443c90229cc1494b3428a14195359)
(k 0x812ec7b234b315a8d9ba809821023ab3cad2458629ea9244a79428d922855456e45101568309436b544915b9c430e0256a2e7f9666794ec5))
(k 0x2348124c5322c1ed865d8c30865920c6922c7e38a5c470289c5666184eb7c815d94a538b32ed8a7f))))
(b 184
(b 212
(b 82
(k 0x19eb0acca5204dd2ec2ce1230eaaa187fa16c2b7)
(k 0x2043ea71ec53059942cf07159adc864ea8a53ac210c7d6ea1c0eaad5994e5d90221271214c33e56e5f0a94e94e599626e95a30ca92b4a7026b32459e1f2a930c3d2c4a30848f59e6d27491a456e6f))
(b 174
k0
(b 202
(k 0x29c876252513a849625b9866f1fd17)
(k 0x2c4c30fe53a3b6114ea083fdc6a28ea4a057a8dc6aa061a9e4fa7be8a71fcff24d1db0b3c1f39d2ba4e9287cd77121667f1bed228ef948c87be8625f23fa3a37b0adc44d6695a3ea1a4add))))
(k 0x3fc74aaabb8969c476ab6943423a7f598bec4a8e4bd857d0b35693a1fd6e8e902b386f67a1b41)))))
(b 202
(b 74
(b 184
(k 0x2a4a72b4a38ea5890ec31053a90e6196291adc10e91b9c591d4b187a0a95947849868bacc08f9d68f0f929be848c38b966bb)
(b 164
(k 0x98c5c495be56a1229f274956f051765b9e6ad9d673c6d1305d9ed8638a122a34f4255b4c4999d56f0f)
(k 0x2fb2548d170c391a8e5bc3d0124e91a5628f0509cccd86739670f98a828da3f074b42dcc32b53107556976a599f252cceb4260a7782cebba7add0916284ab4408eaa396243b0e1eed)))
(b 82
(k 0x1454a43b0c29d4a29adca31d48b05bda62e84922388eabb28428e3b9894e075208a30f5b8b75083a90f0f38976b3)
(b 90
(b 116
(k 0xdb30c811f4e72349d2151b11a3a8855b9027684eadd4a1d481295870f3bc289224b87a429b6848e2bb)
(b 88
(k 0x122338a24087e23b39434ae29aeca5)
(k 0x10ab7131878e6c31b442aec15b52ade1e588e610e1dadcb12b46b1475290e349021865bc3cea3f929841eca56188f9d4a52048745d620565714c674cd2545d767d)))
(b 50
(b 102
(k 0x8b314872cc712dc4b98a5ba04c1)
(b 86
(k 0x566eacc531f4c125c8b)
(k 0x2ec2dd228b90260984551e47d274144617c93a3c8aa5d8aeb30ad7ca2c731865da2e30cb11ccfa30d161ed82970939ed663e8b3295824582de0e38accc137cb13a8b74e5313e4b33f57667)))
(b 146
(k 0x304af19484731ad3122c2ce1e0b30f95c3b24c6b25c4b8c916494b322e427714c305da7c8bb3050f0a284a4eb345cdb8c916670b34856e618d6989da3e91687)
(k 0x176b325c389169996e5da82572841ae4680882a4e3aa3625c64404750fcc48b2463ac84ee7791914c0f1f48b33be487))))))
(b 82
(b 109
(k 0x9cbed1f545414c48da1f1d3bc1c5f65b9fe84c85030739d50151cbb87a4677a06f91ce5b93a918be8e3394655d8099e5dc1c30e5a989f2838a8c3d338c898c3d2b2dd4342642dd)
(k 0x19ea503b3e8dd30a1e40840bbc9d244535390ac33fca3133678e63a861c5cc24e9fe42890d5475544ed475194e4a741e1eb70f90cd6e1dedd4ccfa484614585f1bc8b184df1f62e43dfebb))
(b 162
(b 184
(k 0xbf25584b746d6941d1d07ed8517379fe73aa22dd4e28e999ff3114d1d45d071be3447ce24ea4e9198a979761775b50e2e6f8599770f48e8f5d)
(b 214
(k 0x4c424b472ec7396f332cd2747e3223e8dadcbb142dd16e288ce6198a5db9c2b50a5d966618cf0198c3d073bd03)
(k 0x5644cd666094e8dc658141d033bc21f6559a9a06f0dc6773c3d1d23ccf3fd2345cefc6cc525)))
(b 146
(b 184
(k 0x7d2aa49ab292a6286b0c438de2b8a68eadc8b15d37e4a2ba3abb0a1879f64353196a3ab3)
(b 192
(k 0x10d5a51d37d1749c546360bec187a2e77a5c50d740b760a3cad2cce725c871be1f2d)
(k 0x569ad07434575a56d1f684c74152671acbb2b70221b5110c6bb68bb8e9662a2c14cd252cc2858259c3eb32d0c1ac92e9283092e3ec1433c3ea28d849c9487a8e429b64bb047d46c28f5933ace5b19)))
(b 170
(b 214
(k 0x21db419d6e47a3293236a7a268f9fe73a025719e9196e73861ce602a7)
(b 94
(k 0xde7d3143ed9e928459d6364960273b0c102cfa398aa71315094ec13fc1be8292a6260a3a459febb)
(k 0x21b0f22cbe298f62a73937cc4bb19e908ded285f18d2ccbe932eca792657246a79ca3a3716e8ca3a8da02186ed474c12dc20286b058731a885b9bc7d22c49e673130453df699c7455566939c9fe67)))
(b 186
(b 94
(k 0x8d90c6139ccf1cc1b2628dad31d102a717610182cc55a0d8e2518c353982589bc236ad61886539ce60a425f0c19881f8c3398ea428f)
(b 182
k0
(b 190
(k 0x691ac1218690c6b274834e6b2875c48b1ec29c3e236a75c6426f0564df71908d6a8a82299da9ca3c73)
(k 0x10f05f2b51b49c85690811de1e7e9f65484c61f7d3792639839b3cd936d3116f210acc86fa39ca1988d6498e70f2f843cd69c8241a7be84d7187cc51f5d))))
(b 90
(b 182
(k 0x8bce5510238ce1f9cb04ff14c7f9625b9764595143d832d)
(k 0x43d0d0c145e72969fe35c0c1f65aae8a63582de66fb2b233c3c9760c648daa29ca4e99896c6551434978292d02fe356e96a1ac125c6f22e1f31))
(k 0x13187c6c5b6369c94e87861c6e62fd5045b9274ccdb50531272ef6781be7533ce52d2ccff4c4ad8dc0c9884baeca72c4b36792d5756e22698b0cb72c63721)))))))))⟩,
⟨(b 133
(b 111
(b 96
(b 180
(k 0x13f88c4d4315178ced47099d1d373a94a26e93bcd02f74a4afa7e50a3b2306f51902308869081b68b43578a510cff17)
(k 0x3c712a30753399e528f6379321e34745caf47547211cc2c6a27492293a36798863f823a1c7f1bc4ddeeacbc547112766299ea3a122369fa435f9192719c9d48c3fa4e4ca8745286cf2a62f29))
(b 100
(b 180
(k 0x29c28f1b7e87f91a2e5392c7711b9da6e94a268b840c9dee91d3451d4e7ea2e91a528e88e0ea4b204af4751e3bc948f8ae3788e538ef11)
(b 103
(k 0x5d04dd12812946f88bdd1311b40a12a3a2e89aec8794a08179c45ee84a26144a191a5275)
(k 0x22f314a4f1099445291d4fe31845e527f22691c44a2153a7a271178c9d9d1f446d177ea7a8aa4a26e9dc6d170913a902448faf788bcd21)))
(b 108
(k 0x28a747122275154a533c3f4ea8b95e4ca3a918a89be23190f748839a46228bbcc52a22a9)
(b 102
(k 0x49d15485434951d1278ba4a830cc4b1ec5b1321d52345c99205068ea2251d1d3ed3f49c7ac8d891474894d3f8f240a4f171ea9d91da8c44c719)
(k 0x4e84dfa41c9c176634e8b6798f63995e111a888639bf48311131c64febd)))))
(b 114
(b 176
(k 0x9ba6c6349c4ea367fbf4f30a8a6d3ab129c1eb5d3f93a5893719)
(b 180
(k 0x50a4ca718c5393a3195e5084e9424b5d92691d3439e2e52a76579428ea469b)
(k 0x23a730a98b9e2919368ecc4b110e2748748cf14d953211428f8545425295e7f8d82ed1b51584f32a63a0c69d2a642fd)))
(b 108
(k 0x48c6c2754279aecaf294e726c732324e91a579361f71950c9b3ccf21371b44552cf)
(b 120
(k 0x6351a6cf30519fb1b7993abb2943de222627f29c8324e3689a46a291124d3a7a87f24d094442ed17459271b22e2b902a354652a9)
(b 102
(b 113
(k 0x8bca48d54463444438bea88c641a2ea9040c6e227abcc102f39b879c45427da2f19)
(b 119
(b 180
(k 0x23b135acfb4a54713a132b4d8ca3275ce93a2650c5c1fe269da4a4da432315179a6689a5311)
(k 0x73da421e2e8ea8cf55442a5468eab2a893673c8448aa24e831a7547110ba99a261468717c739fd3646892aa45f234489463f9029ba18ff4251393aa329))
(k 0x1293d4a3)))
(k 0x94a6d1903f90d364995e4e9ce7f906c53cca508f418652048f0a4833f9fe5793abb))))))
(b 125
(b 108
(b 154
(k 0x46ca52118cf32a44a9529993a3b91b11)
(k 0x4b494732325486d2a4fb4d929444e72b175469528c847c651b5d64a3383ccda8f2362249cf3398732f45473288a52674dc740f32a6a289888e62235145c3aa23193685baa47d32cbf1ce36f7))
(b 102
(b 91
(k 0x1294da0d2123418e668da3e46bf4930b788831c44b77e92673a5257c9c3f9064392646a222a2f74ac8ba02e71f53b6295e20291b9d1d4ec8347c5466693a42f746d6f19)
(b 119
(k 0x3ee324693a6d10e12a5f21c8324cda48cf37daa49b15188a3a4185f247094051154652515a117d274cc80a2351486327f)
(k 0x1fcab07f545277e8fb8c9371d242545117e886299360fe2dadcc92ec0c23698d6f5148632f724c3f9925d90e928f35490226c939368caa2853dd1f16c1d6362daa27baa48e8964d9eeba9fd6e83)))
(b 114
(k 0x2dc734749126cb49ea79a4ea4a0c21e427a9e6931061519892ca8c44733f9e6fd1222596e2a27f24d1d3dcaba68c5274f74383f923633ed514d8914762319)
(b 96
(k 0x8eda4733dcaf48446e3a4492228717545213f95f2918c48891bec59dee913aa2e28a434cd21474fe8d95f19)
(k 0x24c14d223ac64af3a46718c7303f83fc9ce7498881ce86118665497e5207554ca47a8e6989fcf3418a88fe8f0ec4708c4321c8347632b7)))))
(b 121
(b 102
(b 119
(b 180
(k 0x738aa3acec18ed691a22808eb2b11d73a9428d519ba52939ea95)
(k 0x484b73d4835a44b1ac5b10c5308893a7f9ba02959e65b9cefd26c54936a8848647094451339d513fca41dd36389271d4a93f91a7987f1dc6315d2aa3))
(b 161
(k 0x1512a446bf4833cc46823696cb224ea959464294a4a95319)
(k 0x949467eabc5455f0120c25641e26628c875545198894a194ff294757ec3ceb2321febb265232c94a4d95152433176a33f4ea09b4cadc465f6baaeca9295071d)))
(b 96
(k 0x4494301234990fe50a32ab3acf7314405468c87f31c7594abc3de22809e291a3a41862cc44851d519fc4851d4c546752beb21fd1d19d2320c95039d455f89ba6524ed0f475012a240bdcfb2be32b7)
(b 120
(k 0xa33ccab3a4f70a38084a54675419ee4e95633aa46241d552579d25dc45464185bd0ca9404e7515fa446527f)
(b 100
(k 0x8cbdc9d0e274abc891644650f5d982579e65488f27483254ff629d2a11d482a969d92a23d3125444519b5bccea7f91d624fd545595247fa0b31062c76872914b79c4408f1da8c64feb7)
(k 0x8cbece911d5b9422dcf719c734ac9528483a485b9d4419fc9549e5212ab721cfb20ca107b9d56e32a5638942419fe32ab)))))
(b 119
(b 153
(b 180
(b 102
(k 0x28d514ac545699d99412317b49429190e48569544be9502d95522308da0665b3f9364ea94147474760a7da1e948aebed2191a0275)
(k 0xa10c14a942438fe49a74991d48d04ea0d7a60a94bb12a13b3aa54a548d6e49996a3))
(k 0x90add4641a527f23c9323a2fa5205f8ebfd1a28de6a7304a508bc150f51aa290922a09260a553c5d51406529b))
(b 165
(k 0x2dc939593f5513f91a7a92688a950150c0fd90a62949fca35398e5e90a52942bb1ea5b82054f5132d1a2030f48d1d14729444fe3ad314051d3049baa31149c9fa66a1aa293ca5369d)
(b 161
(k 0xa508caa28f5154e9504aa8c4cd467ea953d3fadd010a5538fa14a7f2156e5f927444c13f44dea24d9821372498d465fc64932a52a9d)
(k 0x1069f9f71931c529424aa22a308cadd464a97a639524e81fca35bc649d52c152b))))
(b 161
(b 180
(k 0x49af29d47d1b2ec7f2a4a30ea952227388d925769582dac54a4aa9c329ce4e90e5292a2d8929d4a55886529546b7)
(k 0x29c1628da8c75055141d4ff58ac25f90e558be13afd54926b689da75153fca32564f21504f313a16251a36a2274a9254a3938ab29de711))
(k 0x11d1025282f6a675a74a349d2346bfc9114e4ea46474b72ad0f46858a3448d23194154ae72543f61e339ce3f4b128dfe7481d54e48962579d31b415e621eb7090ced254be1f1b4cd2341632bb)))))),
(b 102
(b 130
(b 187
(k 0x16f1b146498feb30f64591ac1949a38f21ee06c3)
(k 0x2f51b2ccb712e469223cb0c4e91a67a2ca507d319d65b8cb80a1252925454f328b194250f5303dbad4761a02a7a12958cf46de6c9030d1a6788c3b40cc68c96311))
(b 82
(b 125
(k 0x22f134ad4f54a12f5222ef41cc9041add52779763cd2b424f16496715)
(k 0x3ea74352dc3490e2ea1e5b87dcad134250f6499446976ef0e15b9424697679a1ed91463e8e22d96e196dd03550add0f3dacc21c432e8192fb32ceb469525d3187e2d8763748b10e76bd4e13d976c3))
(b 94
(k 0x274a5324d70c92758256967150f6808d2469824ec1c3ea02389196b97c27582628c13354a6ca3cbb1de52871235666c8608c638bed0561976dd)
(b 88
(k 0x12b49cf66d91a79b2446d1a1ec87549e667af4cd2948f0ca3e8d25991a0fc8f33d921153e8fd4ab5069879c29294ab2a8a838f52f93ec3)
(b 100
(k 0x2d6d283db24bb274b31f4b78a8bc23566438c66c9de5db7419a0f9950e1a8e23c9276c8fa8f)
(b 124
(k 0xf26321c2dcc62d85aa0c41a1cb31f83f150fa9290e0da932462a5f0a5a38ba9290e1c29d31a1e8f)
(k 0x53d1786dd55511781a335d2326ed143c8da438ee4183d87f152f48717c864f83e478aa87c2346f0705fd2c940fe0f450c95d96a6ca3c3191a6d8f6389ae79c54b6e1)))))))
(b 130
(b 111
(k 0x425172cc425d289852bd62f7b0c34f966469cb3f0e58494a32966678b328ca52c68661c14528ea4687f6196256c9c21d52478864f91a30d274668a30d278e94f44cfe2b69f37dcb1b)
(b 108
(b 92
(k 0xad2448f2941a60a8da268aa748ca2acf0f1a9a8f0d)
(k 0x43511275270918d8e66791e4ea1b6d2024f834a748f075549f4a5244af591224b8363991347a1a176972949d28c73245272bd14808e64ea363d94b1d))
(b 114
(k 0x439268b1fc1ed82319be3fa36468ed47a1aa920c73089c66869fa468da9e9589eb0d2b20d138b88cd0ced44e4e257151cd0d44dbe9d)
(b 117
(k 0x52a2c671dc8d244872cc9d0fe6e8e63b8e26f8be1c34359cbb2b6022fd2745ceb37c778da5c498e69f)
(k 0x2749728cc92a43993e51acd0d03ac6cc67986346d2b44d47425da468e2aa93e325431c4b346d46ad304df)))))
(b 158
(b 114
(k 0x24c30ca14995256966e11ec4e9267323c24d425493ab6a2ce50619bee14e876c3d421ec632dc831ccb3549de7f)
(b 90
(k 0x4bc65310ad4b9c68dc95071fcd93bcb111746d2e2868dc9531194ef36ce51fd466cd14cf)
(b 82
(k 0x7d4998650acc8722cbb2a43e96628ab32ec9d3256ea3)
(k 0x15a618e25090652a5ce11623cc7120cdf50d2e5b9171528c244b7518e64588d9862f2c52f070a18a91b494e105bc6cb34059b1535cf54990130d593953115a8a9668caaad71cd2e5f))))
(b 116
(b 117
(k 0x48ac4bd17c7707174a1c384ba3d8ae3b90e7485f3a4ce9326283a8a749ae8b1315151b83a4a6b9ba1c51b4c4dd35cbe97)
(b 111
(k 0x22acd0b55199b4549d1b1ea669cc5ea2a8d8e648cb374946a90ea3d91e5296ae1)
(b 99
(k 0x6d46c89acc8d384c936c405d2839c28a9b679d5423d4628e6544e1e28e2b0d11b7988c99b13194a387a4f31047995b67d88a7194a4b9badf)
(k 0x14779a126fa94bb2cc1fae14e9ea5da2a49af42d512389e6869beb128c235c65197611a7548d1749ca94e9de1165f25c831dce916a468f32361e91a3d4acb))))
(b 123
(b 186
(b 175
(k 0x566a77b404dd51451ea66e97661a035b)
(k 0x2df1714595a77150b9c9ed6ad851b2497336760e297324b32a656fb09f399162a5456697691843b247335cb5514438ca71a3d4612b80ab4bf54ceb48d2f051666696ee1))
(b 214
(k 0x14380c9d1151d3b3a55b40cf53bc5163270a0e7d9de7aa072314a7d8fa4e95a5d9d27094f50d452a4a338497599df17143809ae989ba7aa330f)
(b 88
(b 179
(k 0x1869f2a4b528cad4549d0834f91ea5)
(k 0xf384a94652f4a12a48d27484a86b320286a3ac3212889c28389d8acac2032398a7a799be4f4c35ce4e15b0148d153bceb43c8da183ac55274148d95dac22b3186a3a8891141e4f4f))
(b 46
(k 0x872f47f2949d2348797a3fa8a839c24047f2dce119e2a9307f5f82cce36b4550f809156b84adf6bf43dba970b341cfe878e3294b32750f8a9ea77a1aa3)
(b 32
(k 0x17cb71cc8710d529768f0e6b13d4e1052b351e449428aad43d5525697e4ea1e6482d54a59986f539a1a9f0719f4829ea8aa949d43c8d3bd3e83877d9545435074785bacc8d2ecc93bcfea3)
(k 0x4991ecd10c9f25aa2a8c3a5151d9ae9713a6190e77946599920a12cebf0143dda3ed1749d6e7f))))))
(b 109
(b 111
(k 0x3ed520c91da8cd7384fe9f284b12340fe7718467a28a18ba7f30ce539822b254f9ec7f54884945c293)
(b 201
(k 0x43c8905d3993a70a1e5fa8ec32947d33c548fa4bab509)
(b 156
(k 0x284399c24ad16bd35cad335092c492a9e8b95a49cfb95a0e3ee2687a1297)
(k 0x5d619cc2b5266b97a12749465865f28c1f70795a1e8aa061870149ccd2f51740e2684d542d49356845b75423f94644849c5d865ecc4b1))))
(b 88
(b 114
(k 0xada8ee1475153bc3d4fe8ea2aa3aa4e50db365c2619de1947d2b4c3549cb17)
(k 0x7752a4cd711752a360eadd27c5f649de6799a0fa3bd3c475da8f5aab45a87e262d74353e3f86b99b251256b8e69f2fb0c83))
(b 179
(b 81
(k 0x8a9c24bad425e36708ca679dead50c28ae9929fa448ce518e64fac4a1af4a3a36afa861751b5488dd3d4370adc10e4fac4b5748fe2fcad2d5311ec9f37d434b97ac3)
(k 0x5ab8c5097e6195a284c32b4894556acf0ad2c522bb039a3c895a8b5335625f8a921ccd24d6e0e6972c586a5))
(b 81
(k 0x51e12cd30c1ce8a54a2ab135cad27c414a95b95a5d96aa314a4fb841d55a6f91b4158680a1297)
(k 0x66a94d728c8d2a4c52ec1cd9e3a976b13245d94a399d2678a92959a70adc3351e499d2708f34bab41f682b5d2e5899ac3))))))))))⟩⟩,
⟨⟨(b 165
(b 160
(k 0x1154752d0adb34c12f65a5aa3a95c5d0f19a5c96a4097a60cbc4b67aaaa065554940d3d788aca04875e9db27)
(b 178
(k 0x11754c8bb06ad9e699c6c4191651a070d1b64396aa899a9396749d51334453cd8301)
(b 154
(k 0x23b2f45c2672576a3b01)
(k 0x1031b49ce7039ea30f92a3a3fa0e93860964e78db344b8e6518fe478e76698211ec12c4b96d97a6ccb424b0f4bea641d114b602263553f5074b483b34e74963616598c6d2d494d939e4ee1))))
(b 147
(b 178
(k 0xe316acf17c5145c6511b5c98a8b9168690258a9435d7267962519b61ae452c4a318d6a669527d06db857a5f99a395625394687079a945318d7266946dd)
(k 0xfa62962a313386aba6b90293a8ab912586a06cd0fa53916629625e96a51bec226bd1f53a838a7314bf44dae16b173c5193ed1d31507494cd6785ec4d192a5172b453a2eb533636e1))
(b 159
(b 178
(b 174
(k 0x43b34d7282a3aaec3a1ea79878bcc519147334b992a0245a828d8bbd2d738bce49c8a9e5e62a0a9e4c5414e6b733)
(b 192
(k 0x1172054515799a96a3902adc0422d7a5a94ecf0a799a22649166297e2b641a5d82d71171f5725f94e05fada5c812a582dd)
(k 0x1470114cbd053679c430602298866697c33d6a60a0c25d82d7057ad902466022c59e257115054f4cdae6e8cf56d19404096b96b99e80e752b0c16bd5672a7)))
(b 154
(k 0xa8d147099f4743d01099c064a60a2f1d0c14c67276c1c8ba02a8906a3820ca2c12c531739db11)
(b 148
(k 0x2968da467ecc50f45c1454e8b933809831d11798a8a0beb953c6445af253b0a5e9da93860b9c7f46eab1102fb05ce4091e5f98aa299f25)
(b 175
(b 124
(k 0x1d63283a3c39d1e98a1b255547f15b60b740789629d0e838e6769bb45)
(k 0x1b2c504597f31289da8c9e253962145869ce6f35c60a3c60b747f5197b3902fc95ce3051b204d73f5113754e46d452045f304dd9885464a5f2f49f5161ab9))
(k 0x28afd93a1a4c45161a80ccd5b51d9a88829c3e6f10760a3cd7182dd1fc3060e53a1a58b34bd07d56e028d9ba4cd1786ae672db)))))
(b 153
(b 187
(b 102
(k 0x172c9244f53845ea1ccd0f58ca3a88a0698aaa4b99ac1)
(k 0xa392c3c7ea22979e3131e319475030e9609725aa0cbd103465660fe5f789114651d514e146d836717a96a3a929625aa061d31140d835516660a325a9e331))
(b 175
(k 0x4c498ad4d922d393d5452cc51972e53c4227079c843a9c5a966e53864a7a892c1cdd17cb321e62cd2f4495722f8c27897a6e829d47454e497159929ba86a62cd609b319)
(k 0x183073a4b54b430632a8a3af5395331674696a66c6c305d266a72969ca8cc04868435ea7d23a86b056a96a72929ca575794cd2521c5149e5cb0632fb)))
(b 177
(b 187
(b 156
(k 0xb5d15074bd2529c608c6e1374d90a2c9519aca828baa6fb1165397a609bb4740c28ac1708fe3999af1)
(b 192
(k 0x147204cf324a299e53a36479ae870b98ab7418c8b3355951e2a9689d709465c91ec1)
(b 102
(k 0x2462c944f11b52f3643c54a43a043d58243a229c9ae70a0e928be6c99f7920670860c55ea889b355)
(b 210
(k 0xe6e11c4cd2c539374d740c24a73379e28308b9c99a5f115a0a22708d62fa06c1)
(k 0x102b33c4c92e45f0ae7a8865c9aec140c515ea6793e2f8fe74a0c103196090e6ea065e9e26798a6ca5e18278905451c678c95114188bbd4dd22e62b3cb946c7a9d28a99a709195ca04bf67)))))
(b 124
(b 175
(k 0x91a9481404dd16b5151940828a0240a76b69795291b044565ea2a0e96a1af10c159886c945f3b53146d4b47)
(k 0x43c94c114e929832314e929c2749ea60d1d1b11552bc44c68a6090e768be869ba3a54521cf151deb171151cd9e409ba114812cd8301))
(b 180
(b 160
(k 0x3048327c5f37409e71609bb6714560bb44beba95a5a87a76788a2cad2d4be2e27345304dd3b68ea7)
(k 0x28a51a9c7f25d2d14e96972fb2fcd90a55c96a5e8bd4e88ba1d7e6cb84205015c878abb2f98871494833745c9ba43a9c25cc63590e2790651b06cf15))
(b 110
(k 0x14ef53a4e10ed59a8a929cd151477aa02539da519d27087a8e670b3d7b4362e7d13aa29f6519017495d515513a5ea4bd474062ac1)
(k 0x9f29c2061e7aa8a74a9e18e8e13b453a5157db04459c23f94e8d9721db1729cb922eaba8ec17a8c52c413d062f9d258b06a2a9)))))
(b 189
(b 163
(b 180
(k 0x25cb928d154940beb928ecec11155c9c27a9466b91aa7)
(k 0x1cc8d23a9caf67aa1a76a4ab545446ece8091522cb9869db5107f8a91676b944e5ba24b1740503456ce16b9cc1cf5456aa17b175149740ddb27))
(b 187
(b 156
(k 0x4cd872f51746c748e670aa519)
(b 102
(k 0xa555c973741c4a24ea22548bd3050e58c5501)
(k 0x1b5011c440d198a9c222b192f4be8105f67a8b331c280a228b9ea10f172cd251eaa29aec18ad544cd0e5851b5162e6b9ba21ce959a0228e8cc55072f48f46d012a58331)))
(b 179
(k 0x1012a474b350d464e52b66694e709daaa9ca548a2c656d554e5a3bd498b12ac96b1525a8d9eab3a8a3d515a3a1a4c54543666db)
(k 0xa3c34e13a455e9e2334f334a962582929cb1532eae9ea8dab6a3a4b0136d33))))
(k 0x16b152744d1c45f21e8b9c2f541c2d48d3368e54c6c49d2e479d2459465c99a2fcc422d7a17d725a847a959b0d))))))),
(b 90
(b 186
(b 60
(k 0x4c0572d43a1aa73ec23f4587b94439cad2838f12bede5615c68a2f)
(k 0x728664f1bc13c47438661da8c5f04f4e91b728e506187d14f9179ec05e82cc43b37809a1c8e2f82fbec2f274564c2158363e85e8727a4c1dab23e9ca589f273))
(b 146
(k 0xa62767cc150d5253199aba7d052986ce96a3b1706187a76468c65d952569c6cb)
(b 226
(b 165
(k 0x737294e3fe357140d1d)
(k 0x679cc8530ce321c246a53990e5317d6f9f2aca760b182d0e82ae8295c628926738b9ce7d0a982a362e7050be56d0950d8b398f54a5690d3ab2c0ec4f918279f46d1fcc6589460ac6314d174350ea7))
(b 202
(k 0x53b5aba37a828b96212731a9ccb1d672230a62856b18c49538ea0eb0f6590f8ba1c299474256d3e54950c67c7e2e3a87503f1e8eaa51459673)
(k 0x7d3993d5d45d1d1fcff29c57672538e67fc1d2d53487)))))
(b 102
(b 86
(b 178
(b 230
(k 0x51d414ed4550c4ceb27fa87614e47d093974536189294d433102edce4e495273fc6918c6faca72b11428fa46998a314c4ba9a86ad8432fa7719)
(k 0x1bf61545754ed39175a4a33414c492a62cbaa27fa7771063ba85d18c6958a3218ec2584c693c911fc5f0b3278fe9ddd4a759))
(b 186
(k 0x21f4549cff10c1b44321562514a129a32b08923f17cbaac2d29815169ace8b9ac9052850946cffb88714c42b28c2f06c466364b013509fe938be1794efa4f)
(k 0x31cc5614b4ff4241f49cb15d458a4e8fac224a9298a36848a114463124a51b4ff45)))
(b 66
(k 0x194811e4a51fc2949637a14378fe17885085919c67d9fc965487cc6cc331a34b095a5492222a4312461388b0c8d2539d0a93)
(b 82
(k 0x174f903c1251a529425999e4288d2945d18e72389024b)
(k 0x10aa1234b50b140be417a4d1541d2304f4084ec543f1e6c2499454543f9ca9a6309312e9aaa90a01a3683a2a49d075544b21449454b59c9f21e28114ca324c432c47d93a5890ae31464a6f))))
(b 92
(b 66
(b 178
(k 0x2856656a4e429220ea3facc7b12471215234e52561d245994214759b758671cc5031714382cd0f5992abb190e3659e205d71aa47513c8592a4e7fa46262871d4e349d233c56761)
(k 0x1f6b30ec6f2b48539c5988b9668c8de9a9890faeaaa42b74f128e50a4e84a628c9cf07039974ad119aca9271ac27de946e28f611f4a1ae8fb2cc2b2fb599e25d0811f47559942bf10e852b49f25))
(b 78
(k 0x3aafc47451fc733c4370e71dac20bd5951ca32b49d2857109d249fee32c21d9d49f2524a379963081f64aa332c9e3f9421595f93d311fd450a2194811a49e3c8c23fd1d66dd)
(b 54
(b 82
(k 0xb33a9e3610b3b0aaa3ea32870ed4d41c2c81d4b34344d094c56650b7473)
(k 0x2b3a50ace342fb0a33154b5551691ba32a4aea868988de5a4289eaa87d184855645f93e4add2c2564719e23aa8f6192a622c273aaadac6a0e292c34e5555a4c6b1298ae2aa8bf4c547cad862a6f))
(k 0x2b2b34e6c3151cd5539d070a396566429cedd13a3e8a23a8ad73a13250756e8e6166a3214e73e8e27f))))
(b 100
(b 86
(b 82
(k 0x5855549ca13fc38cfa7f8ba3a942429ce05d17874a11d56653)
(k 0xeab11f5668ba13455852d053a28432c4158877112c9e0a627d145f2504f14d0d3fd43ac97d5ce62aaa72a4a32a28aeb085303ee9efb313fc5f15117a2a4a218599ca4f4b51724e8b9423ad14a6dd))
(k 0xbc4f4947c809e7559a05251edba770715d9664e8b0d1555495313b90a2047d5842f10d092994528a42c9507535626f011ec29d1d4531b83a88e9d1f453284a5258ee07673a2684acca50bdba7f))
(b 108
(b 86
(k 0xa28bc14cea0710bea61d23e93a8a179d5527f9455dca39f66c99e4f46d432524449cba03d2187493ae54515c2f09287e43ac8561188e0f8de179d552215225f9fe086b31e4bf21410d25ac93d4315)
(k 0x1451ec4f14c370279eca192902022c3e8b25489dd1524a8baa6938713a9fe6f))
(b 110
(k 0x4ec945f15a529421f46f4953a488e52841f2e31d552912f9ec0ea7d4e8be488529f5427f0a53e90a3a8b09f53a075298be7d3fd4273)
(k 0xb3408b58ee811d4f13da84ad2948d07d29871294c348c7d234851dc0ef0f738fa7518cff509fc454be6e9151c48a83dacc712164a5f3c5527f8fea28ee4692287)))))))⟩,
⟨(b 102
(b 180
(b 187
(b 86
(k 0x15116ed2aa2518b65ca5b614e4388ee469464084b16d125296f4510cb7a367392b44ce7a39c2f5)
(k 0x2942d03ca3d3e1ac8f4688f40c44932de7da3e738e72dccf20461a968e5111a4894a47b8c2758a6e91e1aa265195a5b87aa448f05ab73751a63))
(b 160
(k 0x7dacca7aa688a2f3946c124137dcac21ce72ee12a39033b18a5d91a8996e61861a34a533d2351cbe719593ec7151ce364aa72f)
(b 169
(k 0x27430d3e6794a469f6b7081a2a1a4e9ba3eccb37d1a4795451d39a785bb246312c33a2a76bb16e8da72869ba9d88d2ec692048751e8aa3)
(k 0x3ece12a67d9c296a368891e19f135146fc6ce1ae95412324b0cb338d4b54df66d9e46589132d1f10e1e6fa2e70a7447e22a390d17d534461e738a9c3d118d9c339))))
(b 176
(b 68
(k 0x438fa58ac2938931b23645a3c49d0e659226f887ccce1619623ea7430e0a4091a8da4ea8adc3be729693a2064e21a6682b3c61a86a8895d464ef5)
(k 0x23cfd28d273d4db3ccb1061a74d643c6b49dda5188f58d442931b585fa47ab27a829adcf51277a93b6170a721c2b73d5da7f))
(b 174
(k 0x5450f564f30a2aed163c93a0bb51cb645d160a77bb40c72b54a4609131dcc931a51b61bd4db1767e8a93ccc331946499622199241aa739)
(b 182
(k 0x1863fbf5274e4f3384234912dc817ea9244d499c9fe49cff32539386b2631099c926b08a658a9270c8c2375122d6d3cdfaa0a920be25a2d099c95150cff7aaece3)
(k 0x24f1744d512930f1458ba3693aa21768322d49046259061b916872c493916c8a92619627698e72fd48c24f515f55387a2e1e7718299e70870b0cf308b8d9f682aec49df6969c28da1dfb25)))))
(b 108
(b 90
(k 0x44e8a86bb40ea7d2949119e8aacc64734443cdd28d88dbccc32de7216f050b6331d)
(b 98
(k 0x1d47139c7493839a0ac33abf5411697196e918eb1910235886298b64146749d195b807922c31c4799f4b31e4e711)
(k 0x912329336c632a47b05baa50611d0bce6811ed3a23688c750d4883abb5266728c122c30c7277e8e6769e649886922b924c2dc9d529460eb0f36cbb48d163277)))
(b 114
(b 97
(k 0x444fd0ca4798c231f44307f769c23ea2c32821c3cea3acfa48a0c435da8c922931ca879e2498d6708709ae2210c4d3b49320c21add138ca1c619e270a1a21c757e816586a1a3e7f4762273)
(b 103
(k 0x2443f51a40a2c890fa871ec10cbb4391a328f60438ca1c7b4e566b72327691a2a90e5b9068f)
(k 0x3ee327d1d4e521c1d4914596e31831bb51e244459230d23d260d7113b49310ce511b5c8d64792621c650ead)))
(b 98
(b 111
(b 180
(k 0x1592d90c4b23a21ab243a0c6723d11093b0dea96a36b68f548c755c8829c2871d456456f55752d294fe53)
(k 0x10d23c0eb1d1fdfa7aa1a159619e63e9cca9384a18fa385869e9fe2253028c8e3a869fa0e71d13c7f3a90e83))
(b 117
(k 0x86bf48f444e1222acaa2b4a8270a4e9ea5a928ff21cf31f50d51dfa499ac1fd593851b88a5a2b325445fa4994c35972212f54bd0f3ece24789c9de1a46cfb415bf19)
(k 0x1192944667a959ba8691e8d06b388ee7f8fa86accf3324a9021b3c1b418ea518ce479162d8968890e385113d420d925f9671935ab4b9)))
(b 100
(b 111
(k 0x258a621bf40a682b94f3a297221c651110e3a9762c992528690599c9d45d419fc7b18c72a723ea7a86828ab3728868728a3fa941f74572939218c63f93a758c9dc0a952c147f1e5273fcb28f)
(k 0x464e27708cd14ee2327120c7f47aeca902768a8dc650d24cb93b848934c93151ead))
(b 105
(k 0x124a29f9ce89a4cfd1ac3d526359fa5b9ce5fa1c0c6c8ce5fa498630435b9228d194cf1d4a505f32a1a938c9dc0ef195289e31852954a918cb72f9ba4644657eb710c0874746e32f539d0e83)
(k 0xf53fc0f58ca1cdd2fa1aa922c8d00da2ce6199268c8a624a651ccfd3ba946b01ea438ca92871fc832f8399dc8d1fc7e91a3fa7a17c2d8ce871d4f103c7f8ca0d4ab7))))))),
⟨(b 76
(b 165
(k 0xe55d49713c8f1594b90a529869e8bf45d4b4ed81425276dc94b5afa78ab29ebe4bd41c0e27d4e97e44875144cf5088db951d41d2ed913a619b20a1b9b3cd72764e6da0ee9)
(b 147
(k 0x1f59a619f33312e4f93a30df31709d2960a4b8eacb2f507083b6e8a5e9f2f1)
(b 183
(b 81
(k 0x16b053349d61ce92a45aa8e710752859acf10d509caac99e92850b368a8b93adb1025a866a5cbd05cf91cab53aa22bf)
(k 0x1b2a133c3354a5493a5659e2e97f250ca4ec5c710de1bd3a329ce3897a7c94a47bc46693a958ca77a3671b2c4399a4e9125492e083a747e8127ce2b3))
(b 174
(k 0x8754af46f0b9598fa3b8ae61a226b96a37c948f09d7299acb)
(b 75
(k 0x4fa5c5a93e3090f2510e12f251f8ae279274fa0e5eacc489664e93ecb09792a0e5e91ef1)
(b 201
(k 0x3a4226120f974b0e2ea09bd2509f6191254acc25e2e83a4a4fa227385fb3ca527e127d3c42061e5f94675b2c30dd24482762e4ba8e75b0c892fd0937861c5d2f3ec5fc254539cfa788a5275964d)
(k 0x83ccd134245653a30a123e887a126fa29cb251674b9224fa2650952849b6729131719a52a4e5f93acb)))))))
(b 86
(b 124
(b 90
(k 0x10d494ff0bc6585e93d1457)
(k 0x39d4617d1409f0d328861797251409f0f72a84972e42f245ce0e2970e2bba84ff67c94570a18694a4b886278de7f85e5c8df1c4ff294530eaa92cc5663e869be7fa26caa8a17a859f15))
(b 94
(b 181
(k 0xc324ae55b51918d452a4df)
(b 115
(k 0x24b43076618de6f8d2318c213c27acc630a4ff114f1184e2cf0aad0c713fcde1fe711f4cf0fc57174612164ad7)
(k 0x19e2ec7d4330cdf10a3884d09a729bcdf0b3379c45718c6167997473fc08a93c86748de71679be738c669)))
(b 100
(b 202
(k 0x72afd434648fc5cdf2a5271277cbc4a1050c34ae179ce328deb306923dca3895a1797e8d952cb)
(k 0x15986a7aaa8dee515cb901d57ed72795208fb66eb0d35d1b72a4f252ea8da7aaa9cef91ca3a8ae509ff15))
(b 112
(k 0xcf4351f2fd1737c8d99e869438a9cef114a1555a279255f8f6318e2549f4112a967a36738ca428f6434693a48127ce738acc4549f619ca528e2ff)
(k 0xff61a3c3b1942a42f24e86cf24aa8b5c67986739967f96643)))))
(b 81
(b 94
(b 186
(k 0x8bd15133346262eacaa675a8e45d9e17efb51d1144dae73a0f434245f96a669ca8dbfc6d87551c712a4cda2a0e8d972498514df1546dcb1f)
(k 0x1cea3d0cdf1e2ba972aa9fe8ea325a9ca4b47c2b96a6b8e251c8f117a29bccf1a5073c4d527ce7a185f95ca91c63e0decd23c3ab54d741dbf3902bd659e15c9d10d866b91f35d6b11))
(b 100
(k 0x27c4f3fc7137c3b1950d35c6303d0be8a7387292c230bc434e8ca13ab56b9bcd50752585e6ba0e7f9f21d4db3364a6aa228f)
(b 130
(k 0xaa9323c67b6cbf495111390dd254994a4f81d57e2b4151e3a4ff4452f4eb0c2951e378eaa9)
(b 124
(k 0x13c3a89e7720507454230cc3b10c5315c3718c1d63e389be7f8866f23e0787cc7d0d928e26f9fe8f)
(k 0x45d7e9d294912a49296a9ca22389528f07fa7d863890c2748f619525a9512d5fe889ce8f93c3fc6e3d8495224f3a4ee6f8e21ec4f4f952b9)))))
(b 74
k0
(b 91
(b 130
(k 0x752a48db6d271c42fe4e9d39c3ba364e93e47a120eb0f274e246dbe8890f4461ac3)
(k 0x1ce7725c8f0ea6ca371f2866f8c23293a47a3f171f24b9024ea2a6f97a869461d4a347bc4938e2668f647a3e6fa36869ae8a97a4993e2944f2d49f5182da047123d2ecb))
(k 0x5ca049309d8d99e7b0f14944f2cd724e9967f86e13ac37486fb6c9d24c570934e8aec36a9dc30869184cd519b212cdb2a5aa8f)))))),
(b 182
(b 109
(k 0x76c0429c9635c1c7323694be41f4953bb7429d164992a629313d539518711cc7d3b5567f)
(b 113
(k 0x3e48b0dd338fe45aac832c4359624247d42cff416760fa6d44a1e9730455a36369064a8a54e4fe58a3c06747ce509164c53fa1e7f982a3)
(b 101
(k 0x20c186468f4acb11f50529c4ee1298aaa95a523d529375fe6d15141ea6858fa84a1e7bc6c3a91e288fa7b98a46cb51f48f3164684a0a11c6b23d29559fc7ca3640891a4d1e559aaa3)
(k 0x60a8c7580a24ab1f43aaa4388ee53906548671ad2e4a4ab1f546af055b2523304a93a902518b3c04ab4adee0736aaac831d47f5781ad1ea72bc7f62a54b1))))
(b 170
(b 196
(b 102
(k 0x2cd0146c3152a5490a8f0a387898a96468db9cb1)
(k 0xe741a5c7d23c106a58d91247d14952cc39d46448ea54967310bb2d5067b8ea6297e03b47a8c4b1d4b5529667f15e11ea35297e3e8ea1d69497d6693))
(k 0x76c6d311ce9fb3b2928c55820ca752b045b1fceda88c1214798d8a2bb53124d6651c3c0e2259baf950cb190a8208f60a94972fca72a4a32ce62f7053b052a0d75124c835544b5296676946c5))
(b 184
(k 0x48c59852d14953f96249bdce728d3542423d0e14e8f2cd8a58c2cff08f5594e0bb98aaca70a77391ea53f82faee36588439fc8f3e546424e74f5312c44994e5296345262dd3e5670f)
(k 0x2029398a85a3e5da46324bb0a778a46a52a49314e49acca387bd47b8295ba8f22c933aca33061f31052c6e5691a1623cf962aaa14ea2b24e72ed4d4f55587ca539))))⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0xc0004100000800000000000000000000000000, 0x1004000842009ff9080010000000000000000000000000000) ∧
ClosedState 279 (0x20040004180000000000000000010000000000000, 0x1002004000010000040081ff8000000001002004008000000000000000)) ∧
(ClosedState 279 (0x800000000c0004100000040000000000000000000000000, 0x200842009ff9080010800000000000000000000000000) ∧
ClosedState 279 (0x20c0004100000000000000000000000000000000, 0x9ff9288810000000000000000000000000000))) ∧
((ClosedState 279 (0x60040004180000000000000000000000000000000, 0x10000000081ff8000000001000000000000000000000000) ∧
ClosedState 279 (0x2000000c0004100000040000000000000000000000000, 0x842009ff9080010800000000000000000000000000)) ∧
(ClosedState 279 (0x20c0004100800000000000000000000000000000, 0x9ff9288010000000000000000000000000000) ∧
ClosedState 279 (0x8000c0004300000000000000000000000000000000, 0x42009ff9080010010000000000000000000000000)))) ∧
(((ClosedState 279 (0x8000c0004102000000000400000000000000000000, 0x42009ff9280010040000000000000000000000000) ∧
ClosedState 279 (0xc0004100800040000000000000000000000000, 0x80200842009ff9080010800000000000000000000000000)) ∧
(ClosedState 279 (0x20040004180200000002000000000000000000000, 0x10000040081ff8000008001000000000000000000000000) ∧
ClosedState 279 (0x400020040004180000001000000000000000000000000, 0x491ff8410000000000000000000000000000000))) ∧
((ClosedState 279 (0x8000c0004102000000000000000000000000000000, 0x42009ff9280010040000400000000000000000000) ∧
ClosedState 279 (0x8000c0004300000010000000000000000000000000, 0x42009ff9080010000000000000000000000000000)) ∧
(ClosedState 279 (0x20c0004108000010000000000000000000000000, 0x9ff9090010000000000000000000000000000) ∧
(ClosedState 279 (0x40000000c0004120000800000000000000000000000000, 0x842009ff9080010000000000000000000000000000) ∧
ClosedState 279 (0x400c0004118000000000000000000000000000000, 0x2009ff9080010000000000000000000000000000)))))) :=
⟨⟨⟨⟨(b 177
(b 133
(b 160
(b 111
(b 82
(k 0x29b19445290cea0a7a88888d74bb94a3f0b4e48a90a7492d455195b6ae15d33c65aa2334d344ed4e68a87c8c48d6a96ac288a724ed394b42ea529ca47458ca8717)
(k 0xa33c42167ea29ab2308f4293e2f9ab174441ce4651a328894eb50dd51a8a5a94e78b34509462f4a74299a4e885275270b))
(b 99
(b 180
(k 0x1da479acab28c8319a9312e859569191f450e1648be6696651a9cb399a68906769765390f599c27f)
(k 0x384a31c4ed2f4b324c538e22f906769667f0a32897a49b6c3857a94a5ea294e8bad41ce2e97a162fa46769e2cd))
(b 126
(k 0x41aa42a546558d631906893fce72544aad40852d5072318cf14a9ce859767f)
(k 0x1d45f3155545539444bb37438aa27d91e519cec9159454e61ce72969066e9da16ae12a420d52358a6769fe2206b38a148f24cb32a417eba969daa2a729e9fe32bd))))
(b 158
(b 111
(k 0x1cc4793649b84a709b29cda3990a83b346aaa287a0ea2a2257d3b45d3541dc27f111495357084f5750f54515356320de4795642a3)
(k 0x232ab4848f242e74451b07f7093a8aa428d9cebd28ad10cd92ac24da2214eab1c51b70866aac9739c53a8c8d99a96a2a7f8c88db84cd15f8dcb43891e92a6a39d15daa1))
(b 170
(b 154
(k 0x135091c2d51a2bb5274f4cd041d7c93a58972c55fa2a4e3599b290973f96e5892649d353368b39)
(k 0x4541ccb7b091e9297a538d6e125cd12c5111458789ad152570a2226b2f1c53b54d5136c4ba46cd9cb9c388652aca72ec3f94ea11ad092cc977093546c5b9563fa124bd159aed))
(b 165
(b 188
(k 0xa799451afadd671535b98a49ac52f07f8a9d259a4249b44a588ac8d4b486be315263a65ea1)
(k 0xb711ebe822687535354155a6b21544ed1534b5c29296e15725d37530a79aab361536432346cdd13f5190b2c65aac95990846ca2a12f446d42968d653d4dc311))
(b 175
k0
(b 163
(b 188
(k 0x2470916685a569d99a24697a9a251f246589c4538e22ff235bd1752c419da38adb5f288cd498a3334d548ced8ca3ea10a1c5d5352f169a92684a46b7)
(b 184
(k 0x57ce33533457cdb508e21039b2ad6f17044aad4e389352ad6f0b089a1844aad4e38847dccd14256f23)
(k 0x1353a41368f494b73447133646ed45ca292d9aaaeb8abebe84e547573544bd162e1cecd07f9cd14d12de4719)))
(k 0x4fce914248c892de5238a6b453340ff294465a9c99a17ba2c8ca296285927213b4246b7adc45d270c2515)))))))
(b 121
(b 102
(b 119
(k 0xe73a94a369e697234fb184a91947d2cc4a56e6ea72888908ea71739667f0738d6161ce7f23cf532847adcdd20e88a42e73d4eaa3)
(b 98
(k 0x1f4a92144b6529ca2cb31ba88a4273a320ca7d9c9da7f)
(b 84
(k 0x1154ad1912785bd5113849483fa5d0728d1e8a823de6976e83fd4cdd26a9daa26dc1dce445eb39)
(k 0x13983c8d352ecf5484e717719071bc8d684a325492973842e3321304cd3b43ed0991a172914549e1691bd656708fb4ad1942491bd42ecfb518fe7091676a3c3cd0726ccda9a327ab9e7275))))
(b 126
(b 82
(b 188
(k 0xed42c5462a74bcc3a966639329581f48539c8cdd204452ec752defe0c7a2a2b232bbed4b39c5564296a2a9aa96ff)
(k 0x4e52d3a54542cdd3c44e56e6ea162ddfe84a0a28de3210a342d6e419da6ec64e7))
(b 100
(k 0x22ae108374a2aa1ca441e536d655190ff909e66ea76979d684a3215cdd4ed2f3a49f7ad64f1)
(b 94
(k 0x835b5594849b1ac42cf326c9939832bcc9b21957290fb21c64514e994a6a83a72ed)
(k 0x3fd3991d642adfea28a926c9f7dca448e727682d4d67320c21a6c8194ba48f4642268a41a1615359514ed55a728c9ba2324f3750b4f874d151ef50a2a0c9b3789e3d53e5151e788d6e1))))
(b 111
(b 82
(b 77
(k 0x11efb0ed4a5d23ec8f47e72879542ec8f5f082c3e32810c583a5a908c585a769cb9c52d465da46369f613e1709)
(k 0x18a7d1464fa3e5d9f63e875a8cab27e126539c8f11e3150233a14415d63391e137294e507334ed4444a54666c2dd209975ce4ff42d3e55))
(b 100
(k 0xfaff20c3ceb6739d48113e445d26a832a7ce920c41a143a6226e9369c9d6b24323c204a688862a3c67146527083a9567257)
(k 0x8343cab334c519c338862b9fe62a167da6c7da3c398f5124fb4648685a7c5649f39a52668cd2348520d5620f394a53647894a6c9f23e16e9)))
(b 99
(b 154
(b 202
(k 0x479cc6b083ca52138a6c25c9b336527aa0cc7079a5e528591e5599aed)
(k 0x2b711485593ad074bd3912f83a16e723c1467d88a2a90a7a9cbd4565064b8d64f91e979360e66b27c558328323ca3071329769b204ff29))
(b 98
(k 0x799ff593b4f54644a5ea709da8c9666b0833b4c747d0b949216ea32409ce7f)
(b 119
(k 0x733349b08a479fc6d3b41eaa539ce27f9f6769020fe8318c43334ed42a5c41cf13d4e21ea4541894d6dfea3)
(k 0x26b39334ff3b4f5485191eaa288a01f9243715c4f4b9ea7152879ce4a3444ed42ce14b4cd085d1656f5429fe83))))
(b 154
(k 0x39e16aca8c9590273ce45160e85bb4c10ab38a12839e68f89ccd52f4ad2d73a171104ae4697d451f88a2a9e8a385a8af5)
(k 0xff29252f5484196421eb09194f3949cf0f079c8e5296a2278982768a327cacb75151294596a55d15eb2b1da799ce107555b5457aa0e3ed09445073cced20cff39))))))
(b 113
k0
(b 119
(b 109
(k 0x7f39a54949fe4aa329b0caa33c4ed1394a4fe0e67a952428db2349871204a924cf521546c7035ca4fe408e75184e546e74b86694755455451f5eaa7)
(b 145
(b 99
(k 0x41cf542cfb3c4353fcd523c9d204a30cd3f9ea6a8da39cf53c546232fb3c4516be91a76e7274813fd2e750a2b06528ca22409e20be97335ea85)
(k 0x2741468f31cb126c9a75294853fc25ca9205e6829fe859e215741cea971cc7f7383aa5ca931c852f48f7a9c43a8fe6a9d27f90a18ea929dea7d))
(b 103
k0
(k 0x1fd0a82b540fe9b5b92e5894ecd01fcdb055ba8c07f4ab54fb3d481123949829a9da88c2dfe9d06d3887f12e539b54a093071b4f5484e919d2a0ff0f20c9b4848d42c653d442eae90a749729d46e7))))
(k 0x1ea7527d210ea4fac48f2f4295063ace485a2e9c9114a4ab5891ee9)))))
(b 121
(b 102
(b 153
(k 0xa9a8e753c50f3d52f4d4dd4a4ff09acac9f7a9fb0b1557a9c2bd93e1eb355549f0a5799fcb39c9b311)
(b 189
(k 0x272fd4b53558479c4488aad154641475388b74ff0fda295147d1546622315e25acab29b1151c55cd52d85bd427efd3ce128aa327fa163c4fd42ccd1fd12cf)
(b 165
(k 0xc51746d216b6b74bcdd0d93152f5092147ca450bd41c612cf)
(b 171
(k 0xadcecea5999e4f95323051adc7f3893f0b07f78a1655a96146b791a86d9)
(k 0xfb479ea8cb2c9193e8aa0e3aa1ea9a86f33643f9b20c67521462a8c4f1e4e1479eab715b9ca1e6ca3e1b34556cc5859b6a1)))))
(b 111
(b 82
(b 165
(k 0x1073f4a1c8541524ed4b43361227a8696ab32939cdd)
(k 0x5ce32f34247da0e84d0c2a88f314292850a848fb23d093ad6c8382ecfca18487e9db5b41d4f91aa61231487a28bf515a1b644f59a849424f9a2279bb0b21e84a16e7))
(b 100
(k 0x41c2456d3b3a8f10bdb2455ff5941c8f42c3fe0e33822a0c55052289d46d1e68522281ad847c8d0b39de257)
(k 0x1367fcfcf5354cd27c13709284e64793a4f9452ac9f23ccefb06f4d9a2509ea3383fdeb5942d3e6d)))
(b 99
(b 165
(k 0x41c9f292ad2d4bd212048f26af539cdd)
(k 0xa99b5090cb5ccab0e86a0abacbceb64ec8cb347c839f678a46d928a8fb363c51f9699a559bb0b1baa29ea8c9f6848f5788a2bd4ab376172b0a320c9f7ea5e8789f859f6e7))
(b 123
(b 189
(k 0x15979c44f114587abea3bf5093ecff06ba491e519066e99a24387a28ff0b)
(k 0x20d4b8b3b5552ccd14642adda4e91f5b11e879667a93e1a3292748f41d193ad0c0a359bc61e7a9fa9d9f684b9c2cdea78a8a7d93e3f9db0b10f47ac28488aca497bd4dd689ceff))
(b 126
(k 0xdd0a3adb1e9592350d2b3d55312d479eb0b849ba094a5e4655947153f4dd1ba8abd5077f9c450d1e4259e409ea62e166e8a3bd4f195a24564f184a166ea5ae7)
(k 0x45cac831fc8a81c5ea518ff1195a0e84bcd0b3fc0f57fa7cd613ef533e120fd45b3c1dd165193ef50fedd95a2488a5a949fa9ca420ea6f519113f9bae7))))))
(b 133
(b 111
(b 153
(k 0x818ba8c48632fb3a43a6468ca43094a553384ff1454d94526dd24f91e1d27321546213232bea4c5d1954cfefd)
(b 185
(k 0xa185bb51943c5f5078c917464d527b750ff497ed6c525197d8519547f335fb4312974a2a24e4266bfc4e6ea909d2a2a6a05d6aa45073a4950d54a8e2369fd8a28a519b4954854309)
(k 0x22e85515f6485fa70a1e7fd0c1e30f47e763b49347e1622e78d268642d6b7fa7509)))
(b 153
(k 0xbf214647f28cd10a1a33213897a44a368fbece13a511122679e292a3294a23090b35d642ff05f78a4606b9292ecd4e52128d624f91e0e31726ccf2d4e1485a288896a12e13c5114857afd)
(b 99
(k 0x6b66c1cfd1d68ba168886dd1553335fa6ecad23096a3e46b19b6559bb0910b5cd3a559ba16b94b15b6213294552d2f646ff)
(b 93
(k 0x8d22e58a3e669a2fd48c564b18a97a9692d8d94e669baff11b469b61fb2d33521354e9919bb09)
(k 0x4ed0b059d6d9ea1c8d634acdd073274b194907090b453b236799a6d94e6ebfd5317aa1848d7b450fda19b6cf3761242cfd3c5113765629cbd375fe89)))))
(b 125
(b 153
(k 0x1fae926ca709b25dfa12ed127ca75549190a320714fb2ca72443f93e5ab45ea252712d47eb1c9f2ac9374acce10a73ed0b48a565890942dd28c8eacd)
(b 145
(k 0x389fa58c2d1b5953d56d47465153ec1fafb2565625dd248c2409583d156222aa7254e94b8fe255112248f26daa7a97a63916f3)
(b 97
(k 0x20eb31fa8f9fe749a2839ea950c53a61683a22ac9ba8c896c2cfd12d5937656a187fc8cfd3c50724da2cb)
(b 185
(k 0x1073ecf550c5cdeaa1a0e7db2c5662262d558b907a194e16f11134e96a89cc1ce966bcc9cab296879d65d244a86539222dcfb3a5aa254833a491669214e46d32c893a5670918a0d1909c489599c2ff)
(k 0x5499b090fd8483d58f113f5528590966cac12b1b7ea0e7f9961398dbf51541c83a127fb3521384db43)))))
(b 145
(k 0x23d4e0daa325c4523c3aa04e2f342c8ca7619b5b429173f4551d50f3c41fdea34c2e565282766b0b41dfea1)
(b 123
(b 153
(b 109
(k 0xfd88a3747425354a5193ecff1437a9f67f9fa8ca23231ea66a4651a223a5fa499e30b)
(k 0x7f33c2cfd3ece92168da1e74a94a8a5a79a368c9fe7e9d2852168d8789fc8f27ce9528f208379c45233453529c344fef14649f24d0aa30f1879fa7f87aa2268cb6169d))
(k 0x14ef5374ab46c5d149174c739946499ba76a7419a51b151b919290f58aa428dc8cbd24d0b375664bd0709e3a9566ec2c3993e908586b3154b5a283c8d3aff))
(k 0x85b54b391a8634428deaa143d0703a93c638592ab73753aff54cf3))))))),
(b 196
(b 117
(b 130
(b 108
(k 0x13e399527d2249d2ec6929c2b8d293)
(k 0xfe17cb7304891c50ea923421d1660a7477089c657a54a4c92a323ba060871eddae524c3f6368cdb47697039c3476448145d67d234894656e9f08698c8b5f5da1d9ea889658c86381976a7))
(b 154
(k 0x9fac84649e4492bb421c9f25eb2b108bcccc43122fa5cbb27e4ad7)
(b 94
(b 146
(k 0x53c9446dda6fa87034b499a4a8dc64ef35d31)
(k 0x1db010cba18c235cbe45a7cc129c5f99e399ca989c2176a71dcb1394df4c6360f6f13949f6bc9433cfa5398253d252c5034653d125a3a9edf8d8ed4249897665d0ca144d673ee0307))
(b 82
(k 0xd3a323e91698af41da7c3d5da81a32a7)
(b 88
(k 0x2fa4b313849f3d4ed4b43c66286a0e399eabd)
(k 0x608b6438cebd2d429e32399ae9f00ee5a7a8e6bd498f63b96a6b8ce1f5254fb84b110d17e0e3e96a3391a3d90e53853a1c6317d5d19c735e90324c671cc9121dba2348911133a1a929f43da9d3eb9))))))
(b 99
(b 125
(k 0xe6b52a4399d32513e749f47f2f44f92e3f8beb30bd31962f10735e96654a2c0fe638a916a7)
(b 77
(k 0x519727d2d4bd071848e62f9525aacc0fe9d5f96a56b2c455625e8bec1)
(b 109
(k 0x7116e3e8ca538bd2dc87389445f27c2dcf554974b5)
(b 133
(k 0x2bae473274f50f13d94e4fadcb5)
(b 149
(k 0x2ec54972747143cf53a4a31fcbf36cb5039adc7d5e93e929965a9828d)
(k 0xbafb3247d1823e95a7a853b24771f636388be9d914db064a9cf6628fe5e82a592a72f4ba5a8a72f45f3d47328c7f2d51a65))))))
(b 108
(k 0x10d3ea4a4f96eb90b32b4891f55527c7e970112cf2b55238ae50e4f9b65a8ce2b49d33c631c4d72d52f150fa678e632d3a598b55bba43cc733495209779ab4db2a4891b69d1cc9f3e8a327d6ed5)
(b 81
(b 111
(b 103
(k 0x28c753ec6746cd92f47f17a4fb84758ea59b5410f25569b22e93e2868ca1c8d59843da4c127d3d718f33accb50cdf53ceb15)
(k 0x98a331550e66a323473304bd29c2352556846a9c5f2462a7d9462353eb91264f94ea8a360fea727d5d24e32e108ca9d724e9ca2cd1b518eb4253ed5))
(b 132
(k 0x3745f56ae4c12cc7f2740bead469ca79a5c19d761b92e0788e3b90e2ecfea33a4235669f)
(b 102
(k 0x6a51122491364c1314b32ec56c042ed16dd274569be2e9f6849e638d4c1e6895c8fe4588b5d966cf)
(b 114
(k 0x6aa128a9de389228b9c2ad1169f1fc730d58ca8689a741f67189996a9)
(k 0x11551c04a92350d27c1babb355461532b274e53bc652631b11572b3c8d17e59a3677996dd4ba1a0ec2130133e4a59a2eae97c3b9464590ed51159885f21c7541b7572ad)))))
(b 171
(b 105
(k 0x99d4d0122ca9a026b88aadcca7acec709ae869eb2b083b5e667a9aaef1ea3894e76a026b96ab324a3cd172cd338a9de4fa0e7a9d22e48b25daacf)
(k 0x44ad4bd0a3b5d12b32ec5a8ef468e28088d1c5666c8b521c6924e3f9155aa44f367a9c5d93e5a8ca1fc9f679264689f2247112670a2a99a3566b7))
(b 180
(b 111
(k 0x1bab32f4f129c15359aa4a73fc552511553aba78a4a3a99e5ab8429cf18a853926b35e8a74fae451d663a8c63b88d538fe236875199e0ea8333d3ed5)
(k 0xf335cdf10e899122292b599b21a93a32922274bb6fa9c53d2224a8751d155988aae46917cdd53820d2edd29cb92d2b2a1daaad17a5d8d25994e5688aacd0d3747535d0ecb))
(b 189
(b 123
(k 0x9738acca9041b26026eab4388ca1aa750d070c1daeb7aa681a227a8eb3ee1a8d)
(b 105
(k 0x3d5528725cb52347688e6b9064f97a2448d1c4be8b122348a2388bd455525da9c20ca2aba2e5f91ad5)
(k 0xfe8b20c27582469065a9224993e59af4773cc1a5be48992799525985486acf2ccbb3ece2a7)))
(b 102
k0
(b 198
(b 111
(k 0x59a4c7f28c599aa9f1aa8d9c64697632a2e7893a609466c856912a92349f39445e8672a4d6647)
(k 0x176df22422cf35486a4f92241af47713a7197a17c473b56641b2c17d16239013743517cea7a96745ced37e3650c3517d66ad))
(k 0xb37a9be8daf4a335c8327c1fd66519aa3896a1b3272d4d54e88acc49f3547f3b48324e7154adc1167546d925d966126b320d1b5b8459d5174350ead))))))))))
(b 192
(b 178
(b 99
(b 132
(k 0x2228d25c7f24ab516ac1)
(k 0x548ca488eb013047d2345e88da9d82488fa9d3641c50e3f8ea469821ecb518cc117c176667f99a60a1efab7079a7cb570843a9d9a8c92645b3c305465c8a721cc166a330d))
(b 111
(k 0x274a324e5199a870a9599b29323449946439c33d29cc117270843a9c9d28d33669ca14ecd20cbd19c7f27c21d5a71a8d527d0b34ccdd43b1319)
(b 105
(k 0x95c449117c6b4053d09766a368baa64ea02889ae659f5192028c8f31f5694659e86a1c4ccfa459ae2ce320bb3ea5d9add)
(k 0x2ccbd1f4911c4df2eca9464375138c889244872cca92ecdd95879c5d1923279bac913ea9c2a5825d9660fa38acdba08d95b04b34653acb))))
(b 154
(k 0x49c10ec34b99a5a9164f9223fc1f50c044f9172448b49d5a598972d542cf0f356986669225d96ae71054993a8883ceb3254453eb7061c952e43a2e5b892e24874f976d7)
(b 148
(k 0x12d52cfeaea4f11053d56028ba1f7546d193c487305651275b887bb6028baea1e296d953d5f5758daf4a7a4e79aa649ccd739aeae8c0c6d755750f61aa325)
(b 190
(k 0x76a9394c3baa7ced3041db658da1a5caf4e7038b0cadcb9466690d39ccd87c942f5da4b9868c8fe5c99add)
(k 0x3049f41435e9682c94ef1aedd15192d74bd0cb14e50b04ef1f60e061c6ce7436a30f5a575928cb43cb349d1b2ddbacd)))))
(b 208
(b 186
(b 148
(k 0x1731b142939ceaca3a972dc830c339a7c39e227fa0e1ecff2ee36a708d93a3ad7)
(b 180
(k 0xa78aa1c5f20cb527c769ba3e9062f9be2ed4e8e9ae970f3284c32b8ad29c7d3ccdf6783593c5f21dae1e682a1c7727cfb5b9ceb9)
(b 156
(k 0x1870122c871ccdd2a443d0e548e6489060e7013750746ca74bb341e7014b96e6796ae9)
(k 0x5c9cca70ad4b93e5396a8309f1ceb22b94e51845602574b96ab122a8797e99a8e6fb5c644b521d9a10facc347325d060cd43c3c7d27c4396f155884bb25aee5))))
(b 180
(k 0x88ccf0a9f0ed538be3396a3d8ee588fe51c1c53ccbd6893ae59d55d0f53c542cd9a65832eae87c554edd)
(b 178
(k 0x35a9c5650e2f879b2c5cadca72d6228308b4f94e14f95a9cb73c4ff88850a5ca760b5c438972cc33d72a7888f360a1ab1)
(b 176
(k 0x8d53b842568353a6665a7a58a1a1ea70c04cb37dfe51a7c08d35a5ca770c1c166659acc1a19427996e1ccb32247d33d62e9)
(k 0x10f076bfd1b39e1f2d097982ed2e5c30737405bba4e68317c70b5ca7ba9ba60c746b99a7aa5696c34b1)))))
(b 212
(b 178
(b 111
(b 180
(k 0x10f2f4ed3d4cc28e5aa1a7a978eb424f399b7427c756aa66668f6498be16fc5a8ea5acc28f533cd0e4fb3d5b5c9c725)
(k 0x12725445a7050a1c7f70887519ca1f4a92353e4994c939434cd27889aa6692511d3d324a1425ca830e5419523fc0c166875493e6aa06b1))
(b 146
(k 0x9f09792843d1daa4993e65966ad3042cd9e5d8be499065197260992a7)
(b 116
(k 0x3893a53b85031425390e44bd4f3434b1)
(b 86
(k 0x2b4a132c2b5c265942599628c9e70124b0d14e95a323fd19568753fd42f514e899fe6fa1249ca7a8e99c655a889192f483508a3c953349cff50cf30f393c4562cf)
(k 0xa13247d2a4cb4349f2cc2b506539c37515a5da0258952509965993a64a1a70c942a592679723a91a659661d56311)))))
(b 186
(b 148
(k 0x12743ca107b21c8d539264fb9c61a4e8bb3c5c82ccbe3b49a5a2969394d4e3fd3eb7)
(b 154
(k 0x970b74f906799474bc44cd10e609263cc9d4b91aed)
(b 190
(k 0x4157251a1e871ec733749307d2dd063d98219e57274e73750e39b545b9466aa1a6e9ca30ce539a7c6f9da0facf274ad375067f94e97)
(k 0xc336d0f3944ba66b49ba6d84bbb4fd829ca2baed87b342de326da0286a221cee5604b14f5198785bcccfd0f34b94eed2d25bc660ad5))))
(b 190
(b 146
(k 0x976095a5ebb459986166a33d56e5e99719)
(b 156
(k 0x4b94e29d6e67a1ad51cccd09ea5e025b99a67ba4f509daa95286a32226e1465eabd)
(k 0x5b98635a7c934347aaf4b121a2de323f9fab29c2554e54ace143cb1ba9d287097aa8539acb7464b16a86f9fedb2dd3d0e6b68a69ea1ac34653f1105eb8722c1)))
(b 180
(k 0x374b916eae9f6809ce869b6d543c0dced55d7aae89f3b449e7a8724daa14f5ba7ca329dbaf5)
(k 0x16ee93d50309f938c15549f2dca76a94658972ba8972c5d3113750d1018193a869ce6e99a26711056c9d2eed305d2049ab4a180ba4a727c29e86e7708ff4fca12ae8ba5e7da7f2b1ba60cf5eb1d)))))
(b 180
(b 214
(b 111
(k 0x25ebd4f51150c4693e5c946d54cc20daa7083a93f1530c8d4cd7325)
(k 0x9756b54f50c35395a9d33c8914753a22999961ae99a374f49ce7404cb92a4480b124b53376a2a29cd524ccd28c9f1ae808df8d9ce99ae64a7d))
(b 190
(b 220
(k 0x3550e7695ca3244931fcbd023a4a8aae50e338fe5e926b727c28d155b95a4b97add)
(k 0x1890a3354976e8b7aa680a9f25c88a1c954b2853d14f27097729734f5b713656b431b5f80a5e1cb4750e4a28ea59d53d6edc511))
(b 198
(k 0xa35bb74356d25e96e92b8437566889daf50b765a366ab1216e9f6e88dae501374d738d5352e4b15)
(k 0xb7a36c9b0e939ae6ed1d331ba8e9672dd5f3851b9d9ae6f8fb49cdd4151ba788d9ae6fae51d374cda5da543))))
(b 176
(b 198
(k 0xd781304b583a4a5c90643b849f28c4fbd417e6b4b9465893ed50835a982519815891d1fd6e6f848ad4b3305af15)
(b 210
(b 178
(k 0x20d6b692025b93e93a56e10d6c1312b10b54896e58982d7)
(k 0xdb27630cb72d4a79fb84a3202959ce9da8ee928e9fa3af52d2053bc702c31d4cf70946589ae81c9c1d982312975895a5b9166254e36ce1624a72dc832c5694f9472d))
(k 0x56d3b4cd4b1d28aadc7339c41b224f8fe0e69f22cb1304a71feda92cb453daa186e14f9ce519822e439d728328cc13b451f128ab5e4b5d)))
(b 220
(b 186
(k 0x15346cd724e6ba1cbb0735a9aa16b9515d1d4b9ba6bbb515)
(b 198
(k 0x2c4454734191520dba58c0ce935cfd304e124e8d9ba60849bfd4f374c18ebd43552e8ea5a7a9d2ed)
(k 0x103334dd3843fe5650bd40a6e543a066b983155741071b2dd557e84bd478da0375819c2609ba16d8db551d3a4dd395db2d)))
(b 224
(k 0x60bd4e1334dd1ea97a667290f1541ce9574839d27eaeaae9aa819ba182fd374ed7a8f58acf49f99a7488dae4d729eba2bb053351b51ce94f5da8ac943850e60866a1ce52dcdf3056d475fa819632d)
(b 168
(k 0x454d560cf40b76aa7dfa4996260cb4cd0c16aaaa2f45b4e6aea7ad55550d45429deac19699b89)
(k 0xf507f9d4e65ba1a53d556b50ead9822ec871fc9776cb50712da79aa16ee14b4d549e9639cb7a386ab0ccd36eaa749ae53d1b51cd73953b0fb89b9ebb25))))))))))⟩,
⟨(b 119
(b 165
(b 97
(b 99
(k 0x2468d1d45136c4554697a3a6e98cbd1fa9487a1b9ba4397a7f)
(k 0x22a9508d0b1157a9fa8e9da949ad4f2dc5ba3a8f41c4a642a492e7e9c21f72142d293850723ca224285d84e14a5079788aa8c83384c1494ed374fd12e90c1eb659))
(b 109
(k 0x38d6c81146dd1214b99acf24c0e295648fe8792614649d852ef5)
(b 100
(k 0x142755b8ba3c932d31ba0944d3746e95542c90f5499026ea343d582949ba95)
(b 94
(k 0x954a4d9252dd34c8d2052f24cdb26a6ea5276a928a92a11d6dcd5211fc954fd2d556c2f511d7aa424da5a989fa929f6cf)
(k 0x5ba94db05865e717a96ec91d4d31354cc8f669c226a5b85f478766ea942532384a3a46b3cd936daa0a15bd6c3f612cf375927f)))))
(b 129
(b 160
(k 0x21ea336ca9154a533c28e2e54a1e6e90f25ce13249d889fb2b14d6d9468e9527ea2319)
(b 100
(k 0x794aa1e5b902f723c496328ea2efb11efd08cc8d116ca969d9322b68f4eca128691c654f52ceb07)
(k 0x23dfa7db240b764c64ba67c54244c97b93a7e9f695952e1023e8b398ca2a6ea62949e687847ce4991d4cf24cc136e0e70a2297)))
(b 125
(b 93
(k 0x247091117b818dfb191ad0b489e684b54b106d839fa959ee858a1c252224b34256fd6aa2a859ea19a7ec8d434ce127f07bc44cd95a6e79a0e2c6f732cf38c86d58848d9b393ccf525afd2c61297)
(b 111
(k 0x425eab34cc4f23c611b43550c424ea999ee4095b4886aa199246b54b120e3dc1b673074792324699a8b078c836c8c914cc8150e12cd)
(b 123
(k 0x22a5f2daa48c9524793a7f1ee4689a1ee711d44d5993a9710b3f47f468ba7b88d4ac5d425434883fbdd3ad5)
(k 0x1b55b4ad0b3643fa167ab24d5036c1d9a1b4993648d4b9026a87f1b552192a53548d36423cda4091a265197da5c16daa7a8da8a9b2a187da346d324d995aa49af3))))
(b 133
(b 111
(b 82
(k 0x284f105193542f742d433ec445e30915d91a1e9d8591849117511205ef19)
(k 0x48bdd0b41cfb424b30ba5990950cf742cda87b3456e461b45d79a163893a213234650b54c1b4e28f788712445d0ba8124deea3))
(k 0xfe5f479230709d7da1e409ba13af13ac51c1ced375112044b632909c288bde6ea12467692a78943409bb0907f83a1ea9a22949f61748d5195b6d8da334a33ed290a5a9a8a3f947074251ef3))
(b 145
(k 0x246564d56c5909738a94812322a8f525cdd5293a85836a16c90a32a9aa3fa7427616409e60ff0b7a9ba7595a84b3)
(b 121
(b 111
(k 0x1090512ca867da327503fbf686b35cca10d4f721238a623f9e2518479d4611e50902aa85463f9c6b70b)
(b 93
(k 0x1fb7391cdc1fe46a10c50b02dcadea2b84a60f2342d1e7102dd151e3d9c24c9aa51a6e3fc24eb)
(k 0x47c2d232942647123e560e2f525c7f5291af32741c6160db5b42c35479ba4e8a9374455463d92e47bd4fb1fc87a76569ba84b3)))
(b 161
(b 93
(k 0x11eb09ea6eb2cf30e1354a34e8244aa4eb54a32a5ea6ecac6a946839e225c9d354274baa92ce2337)
(k 0x46656552dc2747f334f11b497659e6145479b4793549d5ba94a9115959026e8164ff1928d6eb3))
(k 0x91c249d212b7))))))))
(b 125
(b 124
(b 111
(b 161
(k 0x12559e728f46d0b45c185e659a8678a2f193fc484da3a8e242902e7)
(k 0x10791ce53339c09e3fce60e48e127a9ce8342c41cda4693348e12858fb3f5ce913fc464fb849e6859fe246a1ce5294c5454ce0ed9))
(k 0x8f5492a2f90a46902529ce1257ea5442b9d22b50893a892c850e25ac43f5ce44a0e549feb3))
(b 130
(b 111
(k 0x7ba04831f67e9ee751ee588ea46a16ada861ef1973a140f4757e90610739366128b91a1239cc250b7391d0e730a42a8bdc8d36483425398c9fc22e5db991aa1a121217d9eb1742475235ce91)
(k 0x109044a96564291a0d6814e932849161ef113f46b3ed092327eb9d22bd2a4468d279902449b67b890bfd3a4a87b9a552b1))
(b 94
(k 0x1097e956c71ee54902659261ef1f2a44adfacb3fcd31fae72046b3a83b9faf736c8d24c6b1073ec6b8cb4c272fb8c9257e926e748acc6320c234ea6e834bdc89549324a93a6d9b2b1)
(b 108
k0
(b 160
(b 109
(k 0x2726f3749f45428e6fa297a8e93f192ea5ea8a8a9ba8b029b9d2b489961ba09c6494856658e253908a2c652b32d0a448f70d5093f5527f)
(k 0x27cac556125aa32469a67b9062e68d34d173cd435baa4e7079c656e3f483464dd2d916c9))
(b 88
(k 0x38a7d2559bf54924c8329284c546c926599ce1b309949454ad257ec842262e0a991accd93261241a0f39)
(k 0x325114ac545f62b367545614ad497ba13190a6318d21228f1d56e4f98e4e84fadc890e75bbdd1d6483ee46292b7224817b9fb190fd9ca570908eadcbd7ea52408a2c651d29b9d6721)))))))
(b 133
(b 111
(b 161
(b 83
(k 0x11905948952e1284e709ca3e0ecd0f1475c283a2a284f334e327f2cc284513a8da2e9ce23d4f39de2153a7bc4e7888b31b45d45c26bcc7db4e32a3)
(b 59
(k 0xeaa90b69d21c24632589ced5122548e2cd2cc90a32499ce2747599a22242934663aa31619ca3aa49e2738e78895f385454cd49456327f)
(k 0x8bc64fe612847b0e178a2a8e9aa714844751e5e95278a22a7869a44f345d338c9741c5266a9525094539ca14c59a27307164a1444e73fdc21fcd328d7b57cb32852159e3275)))
(b 95
(k 0x9da1e519e2a2bcd23484cd454ed0adc8d4366a2a909927093a69c1cd508bd0cda2e949466464e891c65cefb242ff)
(k 0x57d091451f3fc175e6698853c5ce811073ed0a85a127996610747bb447bcc9d3eca4a6709222e734cfea5)))
(b 121
(k 0x22a83a32959da788e2739e67da64669323b9aa1b48d2469917cfe3198ea142489)
(b 114
(k 0x3f93a549aa51046646e715c873b4dd275428d2cc244da6a891284fe769ba4e8e2a51ce3f9aa79a127f9a676888a84e74ed4345d2b3b4d341ceb3fd097096681)
(k 0x23e4283a72259cea12327da1273a949911a43839d1e912254a4a93254ac4295ce39cfb41d094092254acc12eb34889d2aca5508e74c952272b34b47f4547ba8ca5424ed35502c7))))
(b 121
(b 161
(b 180
(k 0x6696a95a3ca934cb3052b2e8a4a9664f9aa50bd41975159a56dd3cc235664a8e24e87f21495509e6ab038accee3088951a229db9c246a5b167569af6246468a37362c7539d66b39e6b7)
(b 153
(k 0x144a3909e30f07ecc525a29568e9e30b0a3509e311)
(b 99
(k 0x19aab274b747515374f544459aa44551f7a8fe4793a5196ef10f5369ba7d9525996e3d4b73fe1651)
(k 0x3d4f12752f584513753711a6e8235ea889acb35593a3d4f1514dd276560c2a51e489274a307f385567a86d1fe8a28de28d47b2c0e3152753723e566eaa4b9a164283fc2c853545b2a4a3479feb7))))
(b 77
(b 173
(k 0x768d56123c8914fa2952289e27aac28eadc5bc249528e7a9e2e71ea7896608534a8ef528cdd4493a28838a24cb3ec9d549db2b)
(k 0x87a56cb4cc993ed0736c3ec59958274e2559f72b13984a22e74ca0f3b0d383a9e7996e514fb3ccf156d1e5486ebccf53ecb72ce3222447a55532cca92dd5b84c8c1468f3ed234556eeb))
(b 98
(k 0x853fc88a12958f54a9fe992cc465f659942a516eeb2a43accb5591e6e9ce2cca97a96f0b)
(b 84
(b 101
(k 0x97739c4d3424668e25a8d25593a3fb2c25d1e739ba0517aa2ce14652f55a8489)
(k 0xff123388f57f96e1a912289d68d39d2b1a42ad092dd079d9192dcfb4ace74287ac75fe992a4256553054214712adc97bfc3d55654cad1a759cf0b))
(b 175
(k 0x509664e9d65bc2c1c6565b853e16959fe2550a328d1667a83faad426a92e4ea9425642ced32599fe758304ff39cb35090a692dc276568d858374b627bd52d1669736c479cecd3554a59)
(k 0x1fb3b3ecb34bc51e46ff54cdb4ac7e90a97884d14e7464d39d9213d4e77fa6488a567da5e3f5ce8492f335fea500d2a17ae1e568fa127fa525b9cf0b))))))
(b 129
(b 100
(b 111
(k 0x85489d681083c650699036c3d1b289025491d2050af71079c93273a46164e7214937b93b13b8aa0e3fbdc9948e3275)
(k 0xa97bb1c1074ca145546d2b2c8813ac99489fe1549510e288c64aa85ee4653b4550f0dd8cbdceac1))
(b 109
(k 0x20e07b5b9cf212adef193fc204f63aa462e94afd040af5fa8b2329724c10a529fd223aa1e4995246448e8a9c9522ea2a7f2d4937b92ef5)
(k 0x294c122e5e9fe528aa6588f18c9160936e11ea4e9fe83956973dc8b10a958ba245175b92a6596a6385731cb7204b523deea9)))
(b 145
k0
(b 161
(b 109
(b 94
(k 0x1566e922529c44b17c7f2a4c724ca3)
(k 0x1257ea323f90e15a734528c9c9468ca2a6e911465397ac3c83a7227916494816692641d4607f2e91b1924ca32d9621cecd3d47b16c8b24cb13ac841fe324996266946a9))
(b 101
(k 0x2352b0ab388b63087a444b7464fed5284f322c9708b5a96e2f9073f8ab5152323487479aacd)
(b 93
(k 0x18345669164b9468f374f52ac9d2f4c71acd509131daa6692e519532b14566a2a3f93a4b9ab19)
(k 0xa2c6d0b09158a363ee329cb551108758a8c6085ecad028585b8d4553045ebfd1a548465c273cecff4acf12a4ea9d))))
(b 153
(b 101
(k 0x475fe7d8717ea12d512b7e9fe848f13ce1ecd444126857a89e12385a159a3f52eb3)
(k 0x1fa66acc439aa4e8a2bf4f124d667528c8108588a1e7f84bd1d7ec6d114250f1ea7fa8a8492e87ace461fb2128d2944458656f54745eb56168d))
(k 0x848eaa393a4d4ac692564ea4676a525596e589ba8d1219193aad97a4a8d2979020fe8d22c973553327448d9b2f2f54aff))))))))),
(b 121
(b 102
(b 107
(b 75
(b 133
(k 0x48d131ad4754ceb4ec94a22afaa6a3cac9da52a2a7e758ca2727f4b53b67c2444ea695a3ee7)
(b 84
(k 0xfe5d3ec7d1343cf31b43763e11127dd5ea55caca391e558a92ae527a92d454e12aca3152f588c2428e727a9c285851e1e89ce60e7c88b25c4e47e7f04f9ca5aa3889bae7)
(k 0x55c252b116369ea47b9c849474a5113ad0b374cf8f91f4252b54870a2d3918c970fe27aa66ea0e94a569d877105839e24f9ca8dce75)))
(b 81
(k 0x6686e8b1393199a7f3541fc76478f373a8c0867f484f59483faac8f70a7c11647c8cfe5199a739ea36847c7e329ce6ea027f10983a6a8a9baa33d67283)
(b 87
(b 153
(k 0x334a3051a6cda27916968809749933c653fce4b3)
(k 0x3fd1347c518fe329fe3ca72549e68f23e9195278a8e2460ca8e6d0f945646a34b5272cdea2726d80cac43e5276a427a854a3d0113f3f8da79966cf9ca1709))
(k 0xd93592979a2647a721fc0fe754b9364f91f397386cb548f20d650755191e1ce75175014eca527cff392361265))))
(b 103
(k 0x859e67d2249550d2b0809465691a167c93248de667c9c83a263a99e5da1e4ac957b8fa0ea9580cdc0eb394a9c296966eb0bba38a24c9d6328b326e2e8c275264eb20e021db2d4841feeb393359f09)
(b 87
(b 171
(k 0x19f531ce67a64f11448ec2c2956a4c88f3cd0b3d5767883f91b352d4b36794747051ad4ea679768593f01)
(b 187
(k 0x4bcf94acb50a360a3ce71372c9cf0142ccf10128a567b99eb3)
(k 0x23ce72cc479e67f9ce22af54a4dd33c8f38d1d0108d1fd763894659a1e1cf0f0c18ea1f2f33c2d8fe59c8c83bdca20e15a99b1d4560337)))
(b 75
(k 0x274a31c2e74247a92e8799a3a9060768fe3a41841ca48617964feab)
(b 171
(k 0x5aa547f1f49728c2727f28dce8f86220a0c4aa7c9491a4d939668c623ae7484fe59)
(k 0x739e71148d0733521455011b22467f3348d2c9234aa1e80870c1d13485ce1b2950fee727cc33705979ab689a3e959b20b2511fdcf270958aa268fa1eeb))))))
(b 126
(b 100
(b 107
(b 75
(k 0x4e509739d4ff18ef21bc74ab48cf13e43fec21358e9e27f23c51e0a9dc1dce12e7ca0ee76ea4721095be63a3ce1678a12f5)
(k 0x2727f42c9b41c8f080bfe6246952798f3384f53e53126d066399448531899fe83a729187cbd5e642d652753948e3e809f44058e8fa0e859e222a7cbd64689))
(b 87
(k 0x5fc765ea3a3422b597aa6e83bdd090dd39e424551d7ac2c2fe3a70a5a455ea2ce6301)
(k 0x1c4feb32ad212748d113425d685a464091f388759ef37404fe79aa48591a405394752142cfe1f495a0282a3e85a12953a9e6bf)))
(b 148
(b 98
(k 0x4c61721041ad4fe98c5420d125983ea0d5e4a901255093cd7f1d)
(k 0xa27f2cca923c39d0523e3a78a020e31d84a267f87fa027f8aabc4257555535859ea05f5992a892749b8a844aa49d0714193a448814a9fcb326e3ab5))
(b 160
(k 0x11da8a34514b6b525cf342c20ea21132dd6509968ae7caa41c62a9693a448859c5634b91eaf046abc47cb544d5289254e642ddab3)
(b 184
(k 0xe28d44a5c9b599565f8953dd134247142d520fee73fc891ce5a9567f9c4c723d5e73)
(b 178
(k 0x1593fa0c2bc8b3696604dc2512b3544e64e8af25c9f18cc72d433e0a5da02833fce4ab)
(k 0x15309414f3038ace1280a26af1525990238a620830d9b55e5f93b07057a12b2a5c9f9c84bc05092adda85cb4f13e551))))))
(b 82
(b 196
(k 0x952a54f4ad01194af2251f3cc039cdcea953cd5259964415139ba8688a0295a3e7d0446eaa357976e70e7579157590727c992cd9e5d9294560309)
(b 184
(k 0x14943c7539d090e695ca49f2be4ca46a3a125d93e75a16225eea3)
(k 0x21f013e41e70f57a4e5d97e2135521654a12a34a65b1141c12b41bccff88a0275a12095cc54684c455122e921e74f4252b109a49e654656b09cc526127cac22a31195a8e5315)))
(b 100
(b 162
(k 0x54657293550f05455f2b88a769ebd4f7112878de7b9b24f90f21)
(k 0x7a9bd2121224ef527c79b755115ed5889e21baa99088912b7a886558fa6eaa49195ef321c9b8ad650715e84896c453d485ba2785795339839aa57041abcde6a9124f8a9274894062b31))
(b 107
(k 0x833e539041a24993695659bd41b4fa44b549588238835a24ce7c9e63e915419aa3d53e8b)
(b 87
(k 0x2d4a926c2a5091c4b5598da8b2749f16c2d6722130133d664f9765fa5c7984bcb49f548e208336c549f5a837c9d0917cdd3e50b59bd4d5)
(k 0x1093cc25d661f2f55a93e398fa1e7512cc5a89259c552d359aa4ea649b0b60fa4a9cc2132d379f28b27c12b2d378be4fa0e36a5ceaa9)))))))
(b 125
(b 153
(b 109
(b 126
(k 0x179849fd07109525393f962839ff214c448a3a9cbd48b2628287f26c35936af4dc812263a7a9fee1)
(k 0x714e4932c473384cd19c891ea9c936588e270c742727f7aa4226c4e60e93a22a8a167f2d58e44885a124ba3a8b9f288a032924d4e91))
(k 0x14e40ad47990210955cd54349c9b2d522bd26483ac405f50cca7f385075e96238abc294bb8ea2e70a5a9893678a527c93e12d82a529958b545895103add4f19ca527aa42a757976cd))
(b 159
(b 115
(k 0x1567d4e49327ce111a11b518e9764bac48f041672975463a10739159a1a7c7d2bcbb2c62ad1)
(b 103
(k 0x20c598aaec9197684a927ca3607f8aad5eaa89dad103fca6229c8a8aea833450946d6324c84ce62ac73348a848d2e93a2e84ce4da9491a6ca36b1)
(k 0x814197abb2bc1b4e246a2a5d9fe419f276ac40da7ca0d5e48ced4a42247d4c8ea529da113395dc74f958b34e131c0ff309b4c74c84454e811f4b525c9945c8f2ac7931cb15db64d1)))
(b 165
(b 126
(k 0x384815ea7428f233893a409dab32acb1234bb07aa353e9aa425a966589c2bf)
(b 133
(k 0x1d61c307444eb44af493ac43360e8a98e9908d2648126cfe4e9625a99abb0449e523368ba5d94e246bd174caaf)
(b 120
k0
(b 182
(k 0x7f57b348d204ed26497274d52ec2349d1fd06599dabd1365f96757d4349daa5a9515241cd33213b59ab1)
(k 0x45557352d489334b1354bb26c97088bd4a74a49b455211656616b115f92e6a86aa35629f)))))
(b 171
(b 109
(b 126
(k 0x11a134af1d47f5ce42969cd0511d0fe44d0cf11d57339ce4bb23aed)
(k 0x1212444353ca43e93e45653473b4cd2c450e2a4997a9699a45426d2f435cd052ed11589db1d0fe3a8fa8e9da046c1d1da19d5624f99a1d47d33573414910eaa38fe6690e2a47d809e3432ed4f39))
(b 124
(k 0x1123eabc1326d8ea528dac4d92ecbf)
(b 103
(k 0x23ab13d425d76388ca9115982976469da948ca1a31750c4d54c8d196727f46c344513b48d5da8658868a34ca38858ce4a731e0b2d)
(k 0x42c8d5da24a531cb50fa20d434e4713b47aa428d5e95e6389c9fd76912c40ed4e4ca912ed7a26d62d514a1f5224c9264493e20c9f3b5394689f588712bced3d4bb42cb12d5a2bf))))
(b 169
k0
(b 81
(b 173
(k 0xb195e4f8e2b3334469668e962bf3acd913a08d9aa92f54c4934b5210b590a6278a2246b857a242933b47ba46b1936e15997691)
(k 0x5ea44bf7b9d646c553517e364f731cf929d6a4d86c91abd3e66a58c44cd))
(b 173
(k 0x7f9aad63a889eee13342e6e14e9761c2d12c5ef210915e93e59a3a0bd96b85496894ef5)
(k 0x1eab524ea8a86344bb2c45a559a1aa29caccbf45cb57ba6b150b9c9d3a4694e1ea837c96215559b1cb12fce13553f7bc44cd))))))))
(b 113
(b 87
(k 0x1da918591af5274dd4a53726e9a95e4da16abc4cb153ccd1372ad1a409364e95e5899aff070976168793646a6e7f95266c241393fcdd0b8ea529da0ea9a5e8883fa0ea714f114a502f3)
(b 107
k0
(b 97
k0
(b 81
(k 0x47c7991e54a6e308ae55c5c45d8e7991e4d96294a9e6ea6e9122e7998e106639fd226ec24ff0a35393604f455464ba9de64891a5499a81)
(k 0x4dc990fe4c917265ea5585e89a479fcd126cb11d5220b27f14694aa2a290f44d174bcff2ca9d02f3)))))
(b 107
(b 114
(b 153
(k 0x1368b1cc672d42229146a2e96936e1091ab3354b5ea123a8c1cf54b5c28e84466af541e727f)
(b 75
(k 0x1c224c4c814248d25add039b84fe9fa560ff57375fe8fa74a18da4a836a7e737fa2e84a162467345d0b3c626f5)
(k 0x26d2d4ed4d09088a6dc284a728f9fd0b2a4911fe88a1210b3f4bca58989d0fe95a3ef52acff91a5448d365491a385114e4468ba1ce46f53f92289)))
(k 0x1454721028dff1d389063852af54e489a527f8da40956838f54a53984894be521038c86eb0728dce0f9a89ba51a132907383b9d62cd))
(b 103
(b 120
(k 0x991d47f11575a468b88aa4c45526a35447d1323a8fa7f949cd2d3dc1093a9747d8aa8a25284c54feab12d9b9d695a429d0a8c8e2679a1e858a58484b657132949d3dcd14262ef5)
(b 114
(k 0x58c85633b5393d4225ee8494a106a5205eb2d2344add65391a79a44103394462a76889bc50744455c2479a128170885a228d44d0909a7690684841c5cfa47d3744d0938a95ea7f)
(k 0x76c1cf91461c495274475e64aa6a7c9fda288ad52d)))
(b 114
(k 0xe179a149c8a7255c2989da7f1f4236a2429e6858206a2f50889c5ea834c4849aaed1ce408e249e12e13fa248592a848da389ee4e91a28e93a5e8ba47114b4d5485ce91)
(k 0x11d485294e48393289a2e84ac41c56a519e62d4f3489aac7)))))))⟩⟩,
⟨⟨(b 178
(b 132
(b 100
(k 0x28638a32085378fe375b9ff61059adc854ccc94656172c9450d274682fcfa38d0d513f83e9fc6f2dd515a83fa9485325e711)
(k 0x123098b6a5304244be14a5f4196e468a09f561464a13c5513f91633ae49d2c4278598fa5f45cff5c8963f87d0ff44962508e211a5b8e3433ea7ab920e22459ca9f))
(b 111
(b 100
(b 176
(k 0x99b654b3fd1b107514fc2676154c3245d4b245526ad0c50f12107434c6d20a252e2d1b2c2d918e9327045ea7256ca629395a9199252883185274c47d48cc132cd5a5891d25314fe36f3)
(b 180
(k 0x93996371f40dcf6a708c9f3546155359e8aa8b2ab4859c9c11ecb334bc59a3671a9ec2873c42e50ec10a90f88e2b8bb29cb527d0611d05524e311338ae6c5a875303083f45be899d2eb2a8bcd0f25)
(b 192
(k 0xc48ed7d07f53ad2059a04de470b3a1a4e7f3cce519c6f613c41848e3d94e2147d0bca3a0d6937c94214dec1056ac8febe8c607749939597996972aa287)
(k 0xb4ac59d12c12c57418f666813db26a81e8327c47acc9493a7a97a4b61))))
(b 124
(k 0x2464a142c198ab2469ca5f1bc2f9fd030b4df545929727f9e22b281a62a56093a832c450cba8ca6687a8a92ab2a882eb044893aa298cb91fe62a7)
(b 116
(k 0x52a0ce916c16d52871eca702ce3287284832f831cc43190b1953ae4b5)
(b 108
(k 0x2e5030b94f9526ac44632d4e52a250454a4f195149129d7287)
(b 84
(k 0x1f622b5565494648719cbd29c0af519297ad5098aa50e3f9cac48be48942538539523a9c6529e28762632b9)
(k 0x274d52f4870a7438f63fae46714118d614947b5393e0479290c7b1715f531b2aa224e1daa6a717e82354ad29d7d31a1d723396b19))))))
(b 125
(b 108
(k 0xdf2527c4ceb229d271d51118d7272a1cd5)
(b 124
(k 0x17cfe7d509524e94ab5091319068c896a7)
(k 0x915ca9ca121cbd15250a925e94eaca0c9f1421062da1d6110e7f364eb6247b5393e08348ab49f09118cbe3ea4a3d90602f655c41f51412579d0531219077d43a9d7319)))
(b 167
(b 116
(k 0x38a8cb11969d214b322cff0bb27546668f342a9c4c5466691679a845c9164e9222928753962c3)
(b 86
(k 0x17241d24166cbb4a925254e1d9062876120ca711b79cc55a7fa8c28ed272972b10f32b4c349d4e4f97a50996142a747c64a6259b2d4950d4719)
(k 0x4fa84ff30ccb22c1174928506142b98c996618a15885aa9ce532cb116b195244254e7997e5694311519f41e6a7495c623e7d50a12176a32c5961955a464cd2c58691)))
(b 97
(b 116
(k 0x1068b40ccd5041475d53c640c65d43d4e286bd4590f31)
(k 0x142a304b6699211aeaa730c9f20cbd2c412cd55393e458b5564b15a5490cb4fc6547250fa5896149c3b2c54641c4429e92b4ab241898d254339453966629765fc654687))
(b 181
(b 83
(k 0xc34fc64b5334653046b2f4830a33e90e7f9164199a3354f21d82a11466a90e6099a1868751ceb57d4f4be32a711f466a29eaaab8a928183ce92a34f622609feb1)
(b 69
(k 0x19b0354487305490c1525e6a39be99c45250f341942538fe19650ad4a76687990ea115f53b2cff3ace537d47310ad54e4a98a3e60878d44cb3065f19)
(k 0x60b347f1f4cb30cbd22cb121ca4906539621e6ad284cb162df47cff62547111822b48351830a1ca32454f19)))
(k 0x28c4b2f4a70b53788cae4cd53c9416769728599628fa8ca144d415663261a928711953942378d65e962a491641a82c1)))))))
(b 154
(b 176
(b 108
(k 0x91a3a3a91a874b05b5a93b3f16fa39533302a6ab4747ce66aa665cb032710192a568f96665859d0d6f244cb93a6751)
(b 116
(k 0xa3996a90f3505cea3a4e99a851f127a397eb7)
(b 110
(k 0x4cc9fa4ea1a66732e41f4e66195a65916fd1422128bb64435ba025fa4e7391683)
(k 0xbec308352952b739c49ec21d9ce1667150c8f1f4cb1493399e3e8a3acd331f5171dadd1f39819ef392a6654add069f))))
(b 192
(k 0x87ae4b496a24b695c91683067ae48722e2e8faa287bf4142b73b9163f8912847d32c1d8de3badd6a0b787a447d0c58ba1e5f4741f552245174055a50880aa50f5bc951ecd)
(b 164
(b 186
(k 0x212c31625ad154b39cff47d33246a397222f45588be45b345e67aa282f2a1a2c4e8e7fa9327)
(k 0x47d6e58aa42f68791a5689b0cb090e22f7916d62459793fd721528730d83271625a93eb081cd869fac8b0ad576919831d))
(k 0x8d424f345c49e0a8ba7c7f))))
(b 130
(b 181
(b 180
(b 102
(k 0x24a9d3f54d184a99656264e828c3454457152451d6146b12519762188d2ed7192830a14912f8c4c9e235d)
(k 0x46c7ed2bd30ccb37ca55440caa55b9222dc77244832ecdf2955ab90754e94a60a22b112756962b39274bd455b9bea3))
(b 176
(k 0x4acaaa7aae9674fd17a4b0c60962a494ef32aa6094678ace53a3f2712b49d4e5b8e614953aa4df5196f52c29d03275897f51)
(k 0xb72e51d0ae986c15a67a15ab91ccb1a4c0ca75143cd7695a5e91a4e53853b0cf332cb149e4a8fa06fd)))
(b 169
(k 0x49e4aa6a8efd4f54108f609065c96253c0c10d6e4e98228f61305460b78b9bf334ad1f536d22e4b72ccc1274b1494a51968fa566fa4a93a8e8b19)
(b 168
k0
(b 175
(b 180
(k 0x24ea329d01274bf0a761aa660847c952f29c8347d335bd74a3a664e96e3134b93a3f45)
(k 0x4ea8d5a831cc8b23d1d3f4bd29cc12c53d24ea1962619e650ca91334eb0cb13cc16ea952986a1c9ea6266c349e0311))
(k 0x19ec3)))))
(b 124
(b 175
(b 192
(b 146
(k 0xa52e48b2e25cb329f8eec0ad241a2ead2cc7f51441847a14a5ae9b23aaa23f9663ba8aa1)
(b 116
(k 0xa15193a4f22c831238d93a8fa0228ca715b91ab2a173d74518ee7398630d4e4590611ec32d6a3a46e747d4345)
(k 0x47ab4a72940bf33ae891d763616ea72e4b5274b3738ad29418d4e41adc9da2d34808a92b4a329ca5ae88f16a53a8e284ad51d4d5c4c347a443d9065cade8b25)))
(b 180
(k 0x17d49c17f4b2547c11f25278fe2f9e2539235112f5b87b244a30a74194a8f9282f94e41a848d294a30a14294a8f2751f60d74999baa19968f94ea68c120d4d28c54e8ea72d64b45)
(k 0xdd16e518418ef4928eba5a9622c54920cad5648f8e68f17956483a39e25ca92b72968b2516e8ea9afd)))
(b 157
(k 0x8f6594e29cad2cca38bcc5071cd51)
(b 169
(b 202
(k 0xa741c2de3e91a2e2b7a7294b75a42de3f893f57192847a9ca31dc8b20c18e3e918de3badd833114e45c612cc91a9e9a2ddba28cb529c8f56e4a11f4793acb11f478eeb730d8319)
(b 192
(k 0x14d4cd2508b28c65a4a8f278ff6910151861c04cf123bea9e4ea4eb799a360a3a0d6ab70cf30a9c6716e0f841adcbe33a3d5375)
(k 0x2d273266b4d85433755908f99917513040eeb7bac94a741c4cd4641982159306664f4796249c51a4a53ccea319)))
(k 0x262a747cff040a9cff3c64e4c5335162eb71318f8c6a2a8e8c919919e2a1))))
(b 112
(b 202
(b 169
(k 0x49c569be125439833d5bbf4a70fd4394e93b120ee3f8a8de50eb751893a9d833139421d625195a14693a04913254e24ea72cd253043e94e8ba4a91a4eb7a1d6f19)
(k 0x4c62eb739cbd30d1f29c2de921825ba2f3d7ea8656a3e5394921c532cc2dd66a308751a02459277e9baa71865b97e4590ec198853a8e8bd34a396a3654e5f90f2547ca39428f97ec18cc3d41))
(b 214
(b 175
(b 180
(k 0x98d6d2f54d434cd1f0c55395a78850a4ea760b9c27d868fb5c2ce868f853c46668b9e29783bc94f13046ca9e8eb7)
(k 0x41a0e9ed241cd8679a8618241a84a77385497c672f4f15b861a7c5094a7f2b5af11374222635b92729dcea1aa23a9760f6c31fe0220dbb31))
(k 0x149539f4a50819383ebf5194fadc464bfb29ca7fa46a108bc4692ef304d70ad419fa9294ea885bd34c1989ca49cf32b51f304df09f3e91a59946418519dd8292ade3305))
(b 169
(k 0x2448153c64a330cfd028cce8159922418fe28e93c654e78adc7323292b5cdd)
(b 175
(k 0xa5994c31cc832c4672b430e327f95b0111651839d2c8b5086cc653153b9c28cb1464a399d665f851c9de248893a63754654eb724e8ca4a0ff11599fe45b5cdd)
(k 0x2dcff284f16c95a2332753c6cdd494d7)))))
(b 180
(b 169
(b 123
(k 0xfb312b5232cc8fa8e9594791a4f4d097250649c51e528f64eb041451f24a1e568a5938b76b8f36497e87)
(k 0x2d5bea7294c92fcb335c8b94e59992ad07d6f9668ba4e608a71f4b38f8719f4ad1d51b36443ace8eb7))
(k 0x2dca70a749d47a6a668b865d2cb314e65c9d0e23c52e62a72fc2ce4eb76085fd6d274cc9397f473664b0f))
(b 192
(b 169
(k 0x2ce020fabf3947149d0f29d023953a394c147b2c21e021f46132c874794ead05fded6a389e69189d2ce4e1e34d72979544f33c54307159c9d0eb7)
(k 0xb78b9df1b0b573a3e59a861e6c945cbf2cd5a194a52b4bf274b316793a2e79a1cc16582854e4b2cd5d09d50c94fd24ec10fe549caa894d79a1d6f0f))
(k 0x6cd1d62b3b626b8a6de5060b76c97e83ac8a70f1962c241a473d5ba5653893d25072b45320ca7878a3aa2b78dbf4ef)))))))),
(b 119
(b 100
(b 196
(b 93
(k 0x2a542f70e20927f4d98250b9cf50adbdd056ea6e8480c52edd7a85ae6e713cd094d5cec9)
(b 109
(k 0xf513ce269097325cf0710f13c97325ce7a9527f)
(b 133
(k 0x1ee38a84335ce7dadc9b2a4873d44788ec3d334256e439eaf3)
(k 0x88cde96e73ed5b204a907f349e64daecd310760a12759f67ab2448de63d4f33eda63edb615b38bcceb4ed05276fb648adc45233ecf52b664c1dce75))))
(b 160
(k 0x50a4e8599b533cc95152259294850e5b9fd1d189b0c551923c8a8a95b527949b690a32dd)
(b 184
(b 146
(k 0x1fee7595755521282d4c95)
(k 0x1feaaa051526c95354584b221c7f465429d42525096438b8ac33192a324aa528f161324a68c9a65d93a59936585192748f2cc813f96284926b724a829ee7d9aa84a3aaaa16e7))
(b 180
(k 0x3051f5d073cd49347cb410ea13296e829ee79b54dd03a9fd6e469023cdba4a82cee2a8a6e0eb092715)
(k 0x22af71378a9e23fa84d512596a3d2b136e70d5a9a4a9a9cea8ada83c44dd1aa0ca40bcc4ade67fd4d3125443a4e2a7389b5444dac3152a4bb83a2329)))))
(b 124
(b 109
(k 0x204439ea4a8874097439d367a90239d194e4ed4c5293d50e71)
(b 82
(k 0x294812c298a529ca322731d41db2b725418c5f9ca3c28a4b6caaa90a3a6dbd494a42b08ea4d9e298a6a8c8a6a6b1965531554f12f9359c847ce5314a60ee7)
(b 73
(k 0x14542d0941449e46f73acfb204b1992858de28a43d8c99205b2b70f3325f72936c305513b51eaa894bed631ef1d6abd415d2fc5d4a849174252a468ea40852cd4d93545d18cf136c951d542e7)
(k 0x4a96d1e7ab241c47d47b648103aa5a95739ea2728f7d838942e72648d205b697))))
(b 94
(b 196
(b 109
(k 0x4d9ec8d1fc1eee78c902769ea71)
(k 0x1f6c939c710da3fa6a7da4e4693679a94a90e742632548ba79a2e93902063738b6c92a4e275a54285ee548f739cf53889979936232f517d8ca6ae7204fe1422e9fcf32047526df6d9))
(b 160
(k 0x585b6c13b42a5832d1fd214440fe71859664992a79ca424ebab6a3a9d96696831e2523183295646aa4d1da2a2319)
(k 0x2dd152920d79585594c5814749307bb7632056fb3ad0941cf394ac3152227684ea6ced4c45613aed204e71fd31a99272d0fe13592b9d452747bb76322a72558834b6d2721)))
(b 130
(b 82
(k 0xe714dea4d9d67f8fa2fa23290f7535ce7d9ea22233a894514a43b9c65275295847bb742467529496f5b6884ab2e74a51d06373ac2a8abaf5374bf190a5829ee2a3197a9d688a5339)
(k 0x1ea7115185a7291bcd2936ceb3dc8d043ca6163a8424da7da3c351d592469ee6e9513dd2a1eb514b5b26daa4464d6418da1399bbdd053b4ff3ac6d319b69d))
(b 82
(b 196
(k 0x918eaaa94afb3dc7da12409ee59c540eadb3184668aaa98c3ea0c876ca4e52966f5)
(k 0x325fe2cceb3fe4279906167452a4dd17dea83ca417d6e549ba5993a534c92747bb74649676d1ba7397e421bab698cb30d93197d1120deb19))
(k 0x4a4dd4649f0c18a91e9c93c9389e304696d92a9d0a294d1a49acc14c83969f64792627345455b611ec928a754541f5b6d90c996a2a950e23eaccb6a9))))))
(b 133
(b 83
(b 113
(b 82
(k 0x4a4f53b54545426c571941c5f1157ba3a3ce228ca1294a2e83b843d67e9b9f6a9a2e45e122ccf73b44bcec3ce3b0f31d4339)
(k 0x1e6f507dbce7276a5a59890a731b3d4b38ca5c4296a4eaa22851b42437548971b55179b84384de8c91e929ba454e1375362727d838a9c540fa992791e4292e8ace5e6a3))
(b 161
(b 111
(k 0x6e8513c7890acd454fb13988a628ea2a139aea8632479fc0caa11f5520c8da24a4f3755546e4249c6d1fd174ddc2075208b2a11950aa3)
(k 0x548fe0fea146dc2bd28ccd242ac97a8c95649a728896a63946b3))
(k 0x2799a7da942859a41cf53ccfb3f8428daa151a1259adcc70855e9332f0e14e60e8896696a42242b722cab2147f514977d85bc652d4e4c72a454a32b336ca3335eb17)))
(b 95
(b 160
(k 0x47192945f324cd0fe5a99aa10c92de461771928cc7324cd508a2c64a9334b58bd6c1176ac65395baa664a5ea8a465156a5499ae1)
(b 163
(k 0x4a4233235b976d51395b9ba9485b8ce3aa316a23a7f45d195bb345299297)
(k 0x5bc84e1051a2eb739c9788bcccd23a0a15ba8c7f3849791bfc25d4293aa21cf3951a2e0a19dbb52554529668a12d4466769caddc307)))
(b 113
(b 99
(b 82
(k 0x4a5154645f20cdd514c7a6a59abaa8bb41db4594a3a51a2a0962b35632f5155888ea768f63550e8eb8452d0f4ddee76a468ba127d95128b193cdeb39)
(k 0x23c92a33b49703aa8d1e8b8ee3e893194d412f194781b51f191f54663139324924e52e7f89ca3d1b4a4f551bccb3146b50b33d8de3a9066a87519546a9))
(b 87
(k 0xbf6797944d34b49b54d3f2cc7aa723d632909aafb2c44fe16599e709)
(k 0x7d3c4510cab3a2f092149d3dc613cc09db3d7ca24288cb55394848cbd5f60f33a94465324612a61205d8c8fe9d1f4384827aa162eb7)))
(b 101
(b 94
k0
(b 99
(k 0x7aadce1324b31625983b6468f3548524cdacd19a59a2c3d4b58c9c294a726e9924796611d389da55b347b384384e24289283036bb59a2475d7aa22444877094d6e7f)
(b 88
k0
(b 111
(k 0x22e8505b5990ae122e38b5428906938be3a8fa4d90e599264490acd0f57da2e7087ac8cfb45d353c51ea78afc9c516328ea6294a729aa23177388bc2d354453948e127f)
(k 0x38bd420dea559fcb3334b131cc9)))))
(b 77
(b 161
(k 0xe1b091e8ea9e589678c859e32739635f9385abd4cd465f6b731c22b194e51d3f9669090a63827b84f54846d214c7519620aeb30fe518da42adcf56692ea1)
(k 0xbef523cdd2c49d324519ea3ccf5544b38c88f93a9ebb9621618ee3cb37d859a8c108e2274a27f154611b485508a30389767e96d7c70a434b48e12b7))
(k 0xb510e308fa232fb8e8711199ca8b1759d3b4fccd7aadcc70a95e8e11fca92ccc728ccd509622b2d5070a33274e8fa10ea31c5435f07b509568ca4688c742762e669522747142ccd50bd56e51))))))
(b 121
(b 161
(b 99
(b 180
(k 0x2cc4f1c42155659b347d9669728a839ba11ebb9c9fc839ba8a96e7a8d2a3)
(k 0x834c511484144a990a221a5157aa0ea30a360976254b354ce40aa8f858e25290a515e628b250dca3468ab3f93e59851bd552e1145559ce789eacd))
(b 111
(k 0x3ac8d474f5335392144e5f67590a8f0a27db9c3ac7159a768590b19)
(k 0xa2fb0517d8c2591397d8e28f051583574bce27db9c52cd228aeeb38b31fc9728e6e4e5451a459cddf7192ae4e9f68c9a6799ba1c4952750f3ecb22551e32aa4eb)))
(b 77
(b 155
(k 0xab2a4b327283856e0b398c89cc3cb33852184a16b7)
(b 173
(k 0x3d71e71474dd42415773e1ce26da4684870bee3a8927c385f67399a8c93e7aa4eb7)
(k 0x54c248907dc7576273093d4f11c23ea72b0a0a78bed333b1513ce0e23a95cdd5b7a9e212d76ca55b2dd213c6121458cac31d1664c9c279ab7392a4274fa4496654cadf723)))
(b 98
(k 0xfea11192de4e1432f42ca92ddc259a343fa940fed5509c29c9da8cbac215aa16aff2149b3cca9255c2284eb3ed394249539cfe99)
(b 84
(b 95
(k 0x71424fb2acf50fb8eb9c759427a9ce7da147abfc272714b9aa668284d2bb3fa943eca53894273a0a79a132b)
(k 0x116ab3ac50a5e939521aaab859d68d01fc8d2f368fe7d8a2249125aa94225f6289ea879e67fa16349521470b4e50f3cc3fbfd42bb))
(b 175
(k 0x277093ac7106d52966349353cd76a102472bad9553749d094c871284cd4ed09529fe5987aced373fd762ddd659)
(k 0x60a84246a14bd3b7088959a34919825599a9aa94425121fea3354b35093642aec3cd429b9fe4d8e17d9ce848f5424515c23fa0afb2867699))))))
(b 129
(b 100
(k 0x509d47b9522c846dee8750a3abb264b50992ca56879ee1eb1d41c465ea479baf750b040aa8f264eb4187fa04eb2c8465eb3b48c233339cbacfb3a83f9d4a12a4b3061a590a2c952329663fc65eeb7)
(k 0xeac11547f26cdb11d7a9c2973dcc72d4bb22c4656e348485ee95a727f4083d529299fce150acc5d9231393ed1ebb284b54193e3d42151e5b96695ce47a97a4bc645b90a5eb85eea9))
k0))))⟩,
⟨(b 93
(b 171
(b 82
(b 188
(k 0x5d44caf2cce72ec2e99a6a91e638664c8961d82ebd545484c912499299527583a9769b39c991c546a7)
(k 0x47686b0c050739c57d3550dce93a2a788a1c7515809d73937428ce14b54e399065e9ab113e4143afa8dba73a2e66a17211358b9768982e9cc93334a335722489117c8548babd28d06f5))
(b 102
(b 100
(k 0x11550d1d4d4136d59cac280a2e88a5a859e270b9cf9056ed3219aa869da4edd0af9c547889e280a169d922f511a348aa6492275847975520e7889a4c912ce20f26f1dc371253729)
(k 0xed2a49330463244405296492240552e10c64a49b4e5273c9da1c33348b541eb49319da355c24751111d444c6e741d013ae720ba9b0cc6b2c4c194a5c22ef59aa028e88f2ce424d48726652cd))
(b 92
(k 0x4a4e715384d539ccd)
(k 0x9102c65315484e6a92eca526cf5324e135493a5245507374f52ba6a3763a6a9297ca8c2e97e248da598f52c5051b4e74b9f26aabccd13e3384b652b14b982709924d91d669aa6b))))
(b 159
(b 160
(k 0x2267f28c751ac1fd5e518d71142c28e223251348d1795a1648897c449173888a2ea348cc9244d5335f2a7)
(k 0xcd204146a783a263f828d63153555544d3d88a6266b74e13e47c88ba8d232460e859c209aaaaa39ca9e22e7073549c26681cd628ac1d11386a222a7c9d439c8f9ca2a7c922a724d4729))
(b 153
(b 75
(k 0x28c7f55d171ac25d66af24c22f296a92e42d117094748d0125698a6a91c5cff6684760b4742d1719241cf924a6cff1354ad3698aaa85c4546a7)
(k 0xa355d0150d074851328e24305445234d8b3a8e1691334222d93f92e48d9a48966af1a228d5f384d53e5367a8a39aa494f6165cd232c59b17))
(b 177
(b 160
(k 0xfea955c222bd28d5285aaebf2053f3342f622859a3170528b8a728ca92f4b242d2f5053944517b3853a8d394a4ed2f4e327)
(k 0x454d518cc125c144814d97e85a8ced07396966a89aa769272059a7cd142ce721079ca9d1151a626a99add10b4baa290951668f929d573fa2e24ef945cb155d4729))
(b 173
k0
(b 165
(b 187
(k 0x586524ec8d333254359c13aa7949bb070c948dea4ec74286b359e2a6699301)
(k 0x19259a9c204f25f9662d94675a349d404809c26a9ba0e2a7205469b0acc062a8e9ba90888cd51d7a8eb31d15546527f25258a42cd))
(b 167
(k 0x247353b42a2f55496664a521fd9a5fa471d4142762ea889d4ce4e5797f11)
(b 176
(k 0x1aa9c555518aca5351cc8f139539f2dd054a74af2357a518d60634bc9c5b24445cc6519fc2d9ee51ac6919c54ef5)
(k 0x66ccd27060b1d46a28aca6d4554490b74a97b80e35993bdd4748dea9ac54919d6908e2b7a3a14ea34e5bb05)))))))))
(b 153
(b 102
(b 75
(b 100
(b 121
(k 0x2169aa5c27a1c28e4d9a9369da644e52e4789aa0e22789ba41d36af)
(k 0x13317424af12c5526c812429ca0e989ba24309439c207c3709536087a3dd50925c810de9b386228d09b83a726e91a4089613127cd4dd3e50eb3))
(b 124
(k 0x48d132cce13d4f13e424739839667fa268090f311138390e7fa1280ca41f284dd4873693626caf3f92326d6721)
(b 148
(k 0x41cfe88b642663a88b240be7585a3a8090e88828a7784c1d36b3)
(k 0x23a6494c4a52223a836490246a1644566f524c2429690c93516522945288631b24812349126cb39ca5c2d3473d48d1fd518e850e8f1d94b54b1))))
(b 63
(b 171
(k 0x2167ac44e103fb25325291a59ce4cd14666a8a96a166a9e64fd3933d453fca42ce8666a2e9fa1721)
(k 0x10b3843fd1a79a16a30a3a5f1151a26812cccd1e6309aa6c8da21c97528f20ba9b1853a6796717))
(b 69
(b 124
(k 0xa5146af404514a5131e4812cc4d5755160e7a9e309)
(b 100
(k 0x46a442349b18d0b5790b1d51148d9c8110744461469023fd3c4d849c84f54e51146993090ea4e4612051a57992f3)
(k 0x424e104da463a79b54c92cc19321514a641a5aa88444c6f532672109a2c7507445c27f)))
(b 171
(k 0x26aa3889c24dcb4d551404f51c766a709aa809e27aa0e89a2e28ea344d17445e73933426b395192259a86b1a66a2935669ab29107518a3a8c7f26cc99a9c233e162cd9b21)
(k 0x1fea34692e968da5d9923c828e228d4093259d1ca1a5697a0a8089aa8e16918f579a443f9e64099a4896717)))))
(b 108
(k 0x20e26c6f36642753cd1106ece63a78a52839f210926c1cf903ac1cae219f27190a8c0e27583a721f2a3909fecd)
(b 124
k0
(b 114
(k 0x22e6a9fef5529267f204bb4849927c9b111708445c283222ff31d43484fe2ca169d)
(b 120
(k 0x84a172111c711293fa6d51304d9354909369ca527aa22799267c8106168ba744250b90aa296a227aaccfea3)
(b 100
(b 109
(k 0x475fe269fc28f07909e28b9f2919c296842e6a513fd0148cf945cf13f9ea71)
(k 0x9d13626cff20c474e8c6368831d523469e6137073844dc84f5424f3328879933910b4ba1ea4a3a7c9fe91a2e84c84e13d4e2af))
(k 0x8e93ee110697274f52ec8d244c107094cfe0a49fe3a3aa0e714ba624e90e09ab84e27f3fd314d9ea60acc93)))))))
(b 159
(b 100
(b 160
(k 0x31c752344d24c7f4d5112ec8f07108f88a12a92bd92409221f3174d47523d7612f88934ff4545942d1d44c5262a94c251aa7)
(k 0x29ceb07425174c4d52b66a963113e4cd23a5391a588da2691e2a48d8890a529767c936dd31ce10ea9c962469764091e21e8f4ad09474cd384f90b26c9ba468e22345d3250932c554f29))
(b 91
(k 0x12925cdd2ece13548f11a9191e45c8d43d1148d4e8497668bd4b1)
(b 82
(k 0x27cc7272689c2949b24d99246aa4bb29411170aa493265eabd354cd23c376a23648d20dea47883a64f566911515c22127aa571141c20cd9baaa266a3e72152f533470952669935123e52a7)
(b 73
(k 0xa5041926d167aa4c923ccd0ed66ac4d507cb3c11e7188a3a8aa168991a5791542e12c97a831a65aa40811e832c67375385294b8972649ca267aa522fa3c8121d9aa7)
(k 0x272a72fc134bf45d9ea914a4397a4f91a479366a9925484ad324d334e15395f51)))))
(b 165
(b 75
(b 102
(k 0x1237ad453f485154b4dd4055b3844a51a2d9c252a5c810c96c94a709fc6487aa1d29364813751a3a8aaa30974094666a460fe4bca4b128e8e70a02b3)
(k 0x137151ccbf2bc833b48f24646a8c931b24faf4cd29459835acd214b88d485115183e51b2923d9ab1))
(b 63
(k 0x9b63accbf294bb2348f3d4cd146759664097eb102ee1329519c21d6d52cc4a62a7aa8ce146aa214735544147098aa427aaa32909d4db84fe213214759a1667f0f51da3441d01ada469d2964ea7)
(k 0x5f892a390284af4b129c2bd3a64a6c21ea73451a529924ea8cb31464e98e2949d36543484815e96620ca338481538d9445514a4a32cd21205361b299a9e127f0a34688d1e4a353966cd)))
(b 171
(b 75
(b 121
(k 0x12f153b521384a33d44e6b6243074459e969468a9e2859c213588d1ce149c9a9670b4edea10f0b1fc9915f54a7685c441febe59b36858d99db07350cf59b06b1aa6a1d1e52a7)
(b 89
(k 0xb33a9a2971ba579a2a33d4e13342f966859c23c9b248834bd4dd51a9cbd)
(b 109
(k 0x9c9b49f3849b0fea33b475051b746da19eab1a16216f5515154e62682b1c4552eb10e143843ca475a1867d1c81829110759aa23293b53942e26a7)
(k 0x4d2bd4f132c4910cd5784d2422ea2a94d0d525f97a58850e42a93360acf094962cd2a50536946252a31fccd2fe26a5))))
(b 102
(k 0x94b34d94b4e144c9b174a3028d23332eaa44a5433f8da8599ab31223d49154892368a99fd9a21e54d4cdd1d5468d0fe59936384a31fd1a28c8d3847b33c949fd52c9)
(k 0x2a5367f22ab33d4456025991aa33b4294fe6c9aa4d87a9fd52bd334134af519225991d669dab1)))
(k 0x42c97374127a8b347f0af64a8d1e1079ca8dba146f925ccd12eb394a9c598dd4a59a8897e3752920546b12f428d5e3f90e5f83faa57a6491a6695b15164c9c81081938fe7cacd4ef5)))))),
(b 154
(b 103
(b 92
(k 0x26c8f204550e295184a119e3891e429125092abf2cc96a6229f1548d254ae72399ea20acf13983a4a98c6d233087a94268ce53d495455e52b4c626c713d154ba2730549d1b4cc6167902429eab7)
(b 82
(b 156
(k 0x26e5d99f234742c9426892b1349c5658e91a3b2b272b6a7aa1a6a18efd5265a2d6528ea6227d6e59cbf285771b)
(k 0x63d64834c463a2a8e89ea64bb4c4b727d0695ce45309cd6e46958a1db5454b547526362dd6127d2b8ebf41cc872992e2f91e176b541a62458b3314bb20c734ad3729))
(k 0x635a92e69314c93448705fa652e8326c15d8a95a36949ccb708a5996a3096e98a528e8ca5d90a4a91d48d3d50d29345314ad9e89)))
(b 109
(b 92
(k 0xed9aa2ac72dce74c487129509ce8ea4a98b6c2156e338e69b)
(b 82
(k 0x9b3d6728aa5cb55445310e458a64f89cad49732c7133ce608639194732ed37290c9b08e66898e87850c3d1d2ed36fd2525098e4e92a1ccc95453d43d3e28b1b49c3b3d53147435ca52e28536ed)
(b 97
(k 0x6b45a1e3b8fa76ad46721c0f6a11ea6c9f06949cb57693604f15d8e689c4a126d8265a5c05e814b8d64393e4d8fb139514571ad8e8139d6a73)
(k 0x73254c70e660a4e6da5ca109e508509024315c6b399168e8609da9c8ed2e6792ab528a2b89cb04ed338ed4b8c94e422a229cb04972ec15d822f92e5dca4861ace69b))))
(b 115
(b 110
(k 0x4f27c8b129958d6768fa972541f71d4a5da8a91b344a14ae727f1023e916b792aad92e25d824e52556d1b43d15444c69d)
(k 0x1da4e9269ca7c56d265b823ce44f63a94aa2ed4f9fcc118c27a894f9824c92a4bb6cbb))
(k 0x4a4b5ab69da748b2151b3241027f23ca12649d7fadc08176a54b707dcac86096cb4b8e64aa468964834a84991434a8ea26f159da4a8e885959fe8da053a67ad4bb))))
(b 160
(b 103
(b 82
(b 126
(k 0x12d4649731c2d532628e663a553336cbb1942d65691a66a1b3c4a58e5aa2a8c87ec753d4e5195e96f1b0e65e8a68ca7a5098e45a52455194e56ab3)
(b 189
(k 0x155639da5e9a43b5195ea1c179069ca6a5e86a73139b59593b4fd476aa20e5289a325f)
(k 0x3b4b25f2ecdd1f4b715b9e8ce8ca270f2367699e3e8cf4e4be4a9ba5b8e6830899cccf96a3a8d91537632f711339844ea29533cbe508fac5)))
(b 92
(k 0x1ee95b1cbf3142531b6396689a728c97c8f0f78d99eb7)
(b 102
(k 0x11b43d2b44c2f632f70a8a54b6c505e96e36278ca429ba83)
(k 0x2558a479a36b56c50db6cf43c5ea3a33a1f1b06f4b843a0c8b1a4229cd7b2b042bded62dd3936d132ed5348c73599061eea2a3b434cd9e16b4523c408babd4d65689))))
(b 109
(b 82
(b 175
(k 0x17c513b4732c88a36a64a724cbb08a5da323aafc9ca568cb2c4a58e369965388a46576a1)
(k 0x246f74d48c9da49a731d1498a9cc3462a8eb3e376329a9da9712b3490e2326921cea5b8e616e43c64531cdee0998a9cd193b42b28449e5240a323a8f650a5da345))
(b 110
(k 0x1ccd117d3511d2fa5c2f2f41031568a3a4ba74a7)
(k 0x4eafc9529c932dcc92840d145a6a3da2868aacbd4d4e642a32454890d7354e51d04368a2a2f9bb194b9c4126bd25cc98e896a5273232448de948be6e8d6973248b474bd6894edb)))
(b 115
(b 82
(b 180
(k 0x515a27bad4ab24c55a370f0752f8d6689394189697)
(k 0x1d4bd2ac4096e23a831d52b4a5574322e2527587a368e9da1da734750f4a450ce50735135454ea23aed07d4a94339455060e729474fd43da2b5))
(k 0x3aa749708f5589e4193f3ec9d4ba365ec6428abd4e8ea4b956db142399564592e6792a12b8ea324f4540e68f36902d12f49543d3ab5))
(k 0x8abfd8aa72d424e9bc551746d1968a3a6794e132d14757a7d84294247b047f29d8a9d1193154e5b9fe9584ae8a9da246d93a4adf6659d42da54ff5ab24bb))))
(b 178
(b 82
(b 180
(b 196
(k 0xd5d9e7a9db3aa8ac212f67324a1becc45ad85d0a9250a6a648d15ad144ed925a966a7)
(k 0x9f344db324bf43c2379925ccf549921baf727cb893e9b12c5f16a4db4566435846b6b227ec2aea8a8785fa7cb32f4b56896c17c435594e3198a5a97a0d619acca94d90751))
(b 196
(b 198
(k 0x68906bf31c932ecb727ca126c9732445e86adacea492615182a0c736797d59d518daa416f172fe86878586be3b5f4bd624286be38a6d4939aa2b3)
(b 126
(k 0x3245866a9ba621069f2de86bf26cbb23689aaaa7a929bab631d9ea904dd0c37524813c4c739916b3)
(k 0xb50994197a4f9164d94e49d0c1d56a5393e4982faccc92d416a71a197a732c9376109f5f94e5a857ea71b5499e0be3ea4c2c9ccbf1c5674f05498d8e398adcd5064d84dacc839ba9218adb54662a1)))
(b 188
(b 126
(k 0x27f02a1afc15ad4c726c4322c21926228ca4a8e6a92ec27c9b22f020e24ca6cb5218bea48206278717ce6b3)
(k 0x9b3fc89a6eaa93626e62a4a851d0549cd8a41a1e2dc83315368ed3c143acd8d47165551d4e68e91761))
(k 0xa909ba7a7a9332463584d15441430fba8c724c836e845aa49d6896749))))
(b 94
(b 180
(k 0xb340b446b20cc527c16d7e9c9b616cf74e491a2687a76a3a724359a24224a14ed7e285665599660a4c679829c966a7)
(b 196
(k 0x1a2b30932da5a7d94e9a8da59912a90a121906b5)
(k 0xacafc8929c18d4e39d24b3142c106353844b45524d9765984dacc18a9d508e245b6d83310d649ac2629065494e4d8c5224a903ab15b69329d42152734c46b24cbf073a2912219523585f49b6da329)))
(b 180
k0
(b 76
(b 92
(k 0x68aa49f2cc17ea127db64d96e17cc72855339)
(k 0x2b2b32a4db06b5985156a4a952b326da329054acd6a5e97e60ce42775fac982a4835a7cc131c4f827ab26b5150768ad49b94863ad49f2f49b18208c1b26d6a5ed16729d))
(b 196
(k 0xbf2a4b31825a93617adb2a6629d0d12fd52599825ea4c20c5933cb354992a7)
(k 0x3061e9d152419565d96613a9b284936093e53cc41a2a924ca12ce625a94f4916650a8e54a3ab092617e9329c6b26d3e24c9d2ccb5515a329))))))
(b 94
(b 196
(b 109
(b 82
(k 0x1d47d3c51d0cb499649f12c9b3445091d1c4a12ca6a3ea564f8c0a5a731eda2ed05b1d8be769361429b2192719)
(k 0xa126c0f6d176817c1d824d8e64f9c4cb02f1cc77a2825c649b8e85a8eced0be9b4c51921a241527b8ca9c5095293))
(b 103
(k 0x8abf2246d226934c45f9fca707b18ca71758a34a5465106308da9693e6394e4487346435344fecf2523096a0b27f28511494a7639960829d53ca124d7f1b)
(k 0x276508d22e90a4ca9c1b4fb4492a2328132cfeb50932755b8c88f5aa364d4ed50d2d13f1d4ad310834fa2e98a8f193c4febf)))
(b 180
(k 0x936da5660b14ab2ec20c93098a2a8468a7d1110725594dd2192b4ec9d93a3f9269f2dafc7692527cd12d9ba4d98213e6b62511494dd29c9b0fe4d942d124c86b3)
(k 0xdd3c4c1125aca6a4d983111fd4906b4f85d9fe3a5398249ca44d4bf27ce211b9aafc9a8408e2d11d68a508fa8292678acc9b3f98a0ba2c9fc9f20cc507f229662e98a49cac8f25552ed)))
(b 103
(k 0x474953dcd1076c74fe7bacc931173f93a4994e47b3c2057a5f942659313f44f9a2a4a3a3ebb4fe27c8353850bb5271b272069aaa74897ea268e94e49844d953557d1d48d1324ddb2b)
(b 109
(k 0x8eaf46f1d49f04fcd53a6b26235a3adb29c2f46f1acd1475129b24c9c829c3d457eac26e9a249868d149f324ab26dda7f)
(k 0x23a5095664a744f835a7db64a932499a250894a731d1564fbb4febf29cbb)))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 196
(b 153
(b 125
(k 0x13719334af41d292551131c8f)
(k 0xa2c652944ca149c8f13293a5289a222124fa0c8f2040868e84a6ccba59d428f3550d274ed32a5a54204755186a21293a8ca131d194cacc1663b50cf12db19518a5984b32853685))
(b 177
(b 109
(k 0x11d424a11641d716fb0f608e2cd0d355199a81)
(b 93
(k 0x75d0d67284a92aeb3ced3f4244791d8c9a2919d6848426868c9be2b7b05fcccea50976949434a51940a3b4b)
(k 0xa14cc3ad022a428cde812be96653ec2650961d1940840a3cd11f51923a40a12a9a59f6751f62f29b5ad5d1bc9940a3a5084db147d2866685)))
(b 201
(k 0x12727a4c5614f62a998fa6891e0b351de54b26e3a5ac8552ccf2cd454ee3305424579967d865d4cc53ed0a2ed9e5489b944cb3ad2a27ca342451b2d6723)
(k 0x98a33054ec14331878a5c75154ec52e3ac5c660a13f1d4ee674f48c133a7a7b1143cafc74b3c65eebda2a2bf1562d4b54d5982865acc855ed191f466a5299a2a9591cdc628cf254b352ce991aa709))))
(b 180
(b 100
(k 0x14b4d42b4fc0eb13a58d59d9eeb59714d5515245685cb4416d62622b9da4685c555d23a9a9ba51d132270b0968eb9e5aaedb44ed8a8eabb07)
(b 124
(k 0x8f8eaacb521c4b696aea1e7ba76828a8cfe0e414e73ed0f5766a276814750b43cf748e8a9b)
(k 0x1d5992ad515748351496aa2328869b0a655887d44f74dc54d12d43460a9fa3a2231d5590e62873a0a9aae2c53dc4b5aaa2aa31d4d92947482aae85cd5155453ee1)))
(b 192
(b 100
(b 126
(k 0x5b5554d4e914385af6599fe32ab31548d27)
(b 176
(k 0xa5ba53f57533454a9c2d270a3db616a7a4f2d)
(k 0x11ec50451d41c18b15a1a5a99a4e91a176167442dfa143754f62ab6a1c78a0e4cd4743d0b3dcff41e2a2bb29287154b4e774947284ff48caf42e3a9b)))
(b 124
(k 0x764c9422f98a8f15183a8e859ce7b89e9cf4b44c99c8cb3255d213d7491c8f2863a9b)
(k 0x8894c8331d454b51514b3b5d241a5a7ea8a8aa6cd10fd15906768afca5d2a4a2b8102d72376ba5365585da6d75418c751096c2d3550ca612d85bfd0550ce73dd131cea7a171d4d9a2e1)))
(b 188
(b 153
(k 0x9fc1d55334d55748e9aa9acb44753668d142bf4b89a929fa667fa3a1e61667a86e9)
(b 165
(k 0x41dc2c5554d51ab0f27c4453e87cb51d34426d8a419a251a3b1510e9e91ec49420a34f475361513cc750742ca3b09a2e9)
(k 0x5fc52507a1a7a5161276c8d4b4744769ea2a5a27e578488ec5555514a58f2e9a1c2c83ab2b6a8a849a28e96db384a96533285232a4bb42dd313)))
(b 176
(b 190
(k 0x9b20ca59aa7fbb5093f50b39c3153611c8314d3e7b91ee11357fa0a89a162a34f3fd3d4250ba58c561d53415cea3)
(k 0x2173f0a8c4d76709ab354ec136c5a8a7a14fa3cd53d70a12a485469eed4dc73d25d33349ca4a7a9ba6b15))
(b 164
(k 0xa2c252743c4eca13461e0a959cf527849ce2daff5242bd464393743155c0936a4abe28cd5b6c26172d13799a124daa2a4a0a27acd4b4b0d45fe27c371cc5f1ce4ea469b346871d)
(b 156
(k 0x13687c8c82852e6ae95550f3462684cb54942d2713599a7a4d9815261642d337084f5333eee29b5843fcf250a3d9b1d)
(k 0x4d450d8a13551d3c9d2868593ec5b0b224187fa8e931517541867cf54f2cc2162667d45094da16688a5946d150e931d))))))))
(b 99
(b 165
(b 191
(k 0x88d75074743f59ae910b7ea229acb441e629ea6a968c5888a326d7b49e3b51)
(b 81
(k 0x2ae466d39c57914c509f2798a6ec2c2533574a2aa898abb)
(k 0x99c7535544e11d299abaa8a7e70a0f2904dbf6169991641a6aa89c32d31226c5f94aa270c5474a227082f99a4dba652262a33862a21ee94cd2d1334d9c296aa32916b989c31509b3855e59c2ee251)))
(b 189
(b 196
(k 0x1a5191315198e4dacccb902939968c9e27d9ceaf18e1097e9186aa9)
(k 0x4dacc20d524d8bea2bf4f1334c70ac99a5f74adaa2ca431e5a419c26ac4442dfaa4a4eac82a50baacb55d544d5518a97094566cc4559322ae464e9aa5f87d9955eed0cd6aa5a519c29a898db68b19))
(b 173
(k 0x1db1d1469699b3125519076ba576688a22293e4a8bf1f58b09129749b6629314461e42b9c8c93e709761c2a34a49f8e9da66876aecc71cd5120c7b335d21064aca5192158b13)
(b 109
(b 177
(k 0x2ee522f9c3552a519139518e629a54cd19a4fa329c92e0a64b26c2f3446551cc425a9f3d99aed09cc554676a52c7)
(k 0x12a814548784ac75199ba2af74241452a84a9e768fa4f95e4cc8c4e63a94a8a63a5a9384fa5632e7))
(b 93
(k 0x89a64336267ba12c5204e711973a5e6da669198e146e736d0948cc7a58519db1357d375447bc6676bb)
(b 197
(k 0x22673abc812fc2ace784a621da81334f7464bf26abf8b268a1e7b9678caee2655089b1d5e7ba326293759c87a46ed554c736d765197e65)
(k 0xaf66c4cdb3dcc50a8dbe2673862a6e84aecd12fc4c52e8c97ced2ac9f040ba62687a467bb1ccb4b)))))))
(b 123
(b 109
(k 0x8170a54ab035ba6524e63242dda9f10b48d4576a3207d639cd199ca5ccd0c7408d27f89a0a22f19d391644d31cd1448651558ea168aa468c8ec5d3e81193db45d6512ed2aa3)
(b 104
(k 0xfb231318ea22849058c994ed1ce22b3146511329db3b143949da8c898a8d193b4fa66c2c4451d4ea0e8aa1247bfc106aca8ce18882fba55d3854594a92668a8cc6332b)
(b 107
(b 189
(k 0x8351c4474ca4dd33451c645f06588a862f98f39)
(k 0x47d0d190bda7335464ca29ea1a160a0cb4f91d2ced043e8673a160a28c9f414cb3b252a19123e98e2f99a8c8cd76c2c27ce743ca2849a2222a33291eff))
(b 103
(k 0xa1a0ca28cc2c653dc31c833a8ca5192b2b)
(b 110
(k 0x4e416469428a23e8ea40a5ce10bb4190a7fa8c475c28a9da889024fd6720488cae7295)
(k 0x12b4a9fe689ee8112d76a2a9ca0a95a2212b054ae329f0949949509b0b3fd2e08382a141f60b0b061b3a54ff0419f511a586e4399546bb))))))
(b 120
(b 178
(k 0x10689a9331424565717fa92b384ab461289ca4318de08145b46262c8b333d3b84a9f39)
(b 196
(k 0x13d444204bf8895f2b15e239a21775120f333ecfa40c4c94a56999764acb33a4fa8883aa56a9204bf2ed2b0913588a527e8f20a3b6c450957a4ee7)
(b 190
(k 0x2a52e73ac8959f45925640b9d592a49542547111d29b844c2d119590b7383eabca92ce12fd0a8cd62694a22a3a1e153093ecbf2be56ed)
(k 0x1ff113f545076cf64698a6a4cd374ad494c42be9699aa2e742622e9))))
(b 93
(k 0xa3758a34c8b63c9440a34db14a2a9224bb00688a9ca8ceb16d668110461042481a2c64289031d708b38a89ac651d455379cad4464b674a2a44d193a5159c91622aff44d2b4644d51589ce546bf)
(b 165
(k 0xf2518fa4e93270ca51d1468e885abcb349dfa76cb413e7d5797e5994715)
(b 153
(k 0x89204b528c9d1394c9e2749fa7d91d40acc217294752b49d35565064753549e721fb2d3853943e62af)
(k 0x2d4992ec8ca2a8e9daaf1f66295eb3166287234655e8a895b85293f4e94555276c248ea8a969d28ca2a0fb57ceca92ed1917f0b0be76ace2617e51cb529515193845f0ed949e27da628cce65689)))))))),
(b 97
(b 165
(k 0x183154a50b1b6f55441a51a6e9024aa0e4da8c418571ec63519fad511594aa27aa42285fa2523726d467f)
(b 153
(k 0x31b24142c99ca5d1142c478b63d8d61190660bd420e0a45dfad52a292a2241d4d495118c91785a86e12ea8ca0e70a16969aa20ad513cc64d8693741923bb0a22370757da6cfea3)
(b 99
(k 0x6cbd4fb36c0fea39bbdc174d2709fa8883faa4a37bcac384f7959db0b)
(k 0x45c233117bcdc1b3377badced415433ec70a467a8544f66dcaccf4d5537da1e88b4c1ee554d50b2499e0c63fbdccf888eacb))))
(b 77
(b 82
(b 153
(b 100
(k 0x13982a32888dc3ee424163234b741446e0a259204611d8a69b)
(k 0xec536a936a8bf4f520cdd4443f4fba8ac296853535117ac64154d5198848fd066c90f4150931ce4a283dc6483a6ab2ba8a62ea531ecbe8387d8ec2b09c5d1c45f14d074da22e1))
(b 165
(k 0x2a2fd4a49b364b32c26ea2282936a30facd)
(k 0x2473750c951f50b4152b32c1a7378c9963ebec3d4dd33e9e272d5334a347888b65422a3112d69dd14dd1ba679f69bce632545054ecfd95bcc3867682ac28aaa694890bed9e6ea1709)))
(b 100
(b 153
(k 0x3046341c46856609261e739838c6126f51e684ce4634c66a4f0db82a3279aa2dd26c465f682aea79909416723cd196e83b105b098c8307c514da16d5)
(k 0x5b98283c54212f35b9823fd2b285ea4f0f35bb5436daa318661d9392b850b6cd92ec913249e8f0977f9f68c8ff4e51982952dd))
(b 94
(b 153
(k 0x495fa28e9ba47454ad434ed0f4cd3f4b63215b548cac2a2bd51126a949fa589372109b829f6839773d4fb41d3f4ee321f6d979ce450d0b26daa83aaae1)
(k 0x7da12d93fcd34143ce8a5da1e7ea6e4b5fe69a0a11179cddb68f10b36de665a9e879a61b735555fe70bd479992319b254a0a8cb74b312b7d884d1505455e6136b3335fecf))
(b 130
(k 0x39df6c91f67f9b6094bfd36a52548d205ce659e423282a12f36792a859b2a913779a121637da131942dce91)
(k 0x95aa50b464b33fc8484268ae76484d8e2e7599ea54a2ae123c246cf83943829b695a1642cf31230543cc9479fecd)))))
(b 197
(b 100
(b 68
(k 0x9103546b54bb0bc95454c93d439d02509fc365226491a308fe8f09582a1e849f6799fedd)
(k 0x9e47c44651e45b1fc770cc571ec4191a3f8f65b91e4d8a12dc9b1ecff40aec930f33fd6e6991a4a8ca0ab0524d1941dce99))
(b 94
(b 95
(k 0x3cc388c21a9b28f1546ca045d4fb799fecf1196a9ea849f6799b2839fe609c2e7)
(b 113
(k 0x7d73954952948d2727a9ec3e92a52a3c9b0aa3e93681)
(k 0x15ce250926a50927a9ce8d119389021994a0e73886cbb111ec25592599b267922308ba1458cb9cdd23ced445350ee833354a3f08f36817c5573934f323d0932d1a1b28f204dd071245aae73fd2a63)))
(b 82
(b 124
(k 0xb74d8c63f2043ccff4d9ea50a648f)
(b 148
(k 0x2eca526c950f5799ced92127d8e2c92cd231e69ba56849cf11)
(k 0x43e2259c64fd16152529908e79ca128cb2482888bd539546327da527f8254bb1ecbf4d2a3110fd397e8b0bf4f5444544be3e92a64c64799ce84ce4c6d5)))
(b 124
(k 0x16e79284145769b51e409363f085b64da4a98c425926c8f2489b6829fe99)
(b 130
(k 0xa13ed091192ec635ba123f5297f9b6136a548c63234fb36c82a127da6427e638c9b6bb739e4f307e299325291a4192607d5b9ced9254c691)
(k 0x2851146473b24952ccff1113887151c63265924656691976e1))))))
(b 67
(b 165
(k 0x20cd91067e9ce5294249a52d51217da5a28efd24db667a5c234f23f96e67936cd12f509a640850b6c9b5d91e324e723c9326d1aa3)
(b 153
(k 0x11104be32a542dc29bb24cf36c914844465a4650f48d351e7116c9769712f4fcfd52d238c8f387a9e4c51952e0a119b1c14f54a616d511a328aa88992a3)
(b 159
(k 0x1fcc942ca925cd52356b34c1c6166da5e4466e4caee4ccdb87a52d9163a3a2e7d9b69b9ee354fb32cf54549791b3ca3)
(k 0x1b2f748c3dd9e087b35ef376c864bd61651add05066bdd4a08f34aa4912359e51b2c7d94a6ca2e878464bad928ccf7ba0ad3))))
(b 207
(b 37
(b 100
(k 0x1770b234e7244811227394284b6439d3640acc4d8f2348c92354235502ff)
(b 82
(k 0xb7364a92cc910cf88b2cd31f5090e2c90a5859767ea846a9c284a2264a167eb9c355fa9499aff)
(k 0x2a49139c5b2cc44522648e75989ee136c649664690248942cd3fc1426d798fa849ce529fe42cff424f2364f739d22d5)))
(b 57
(b 82
(k 0xa139cc91ce6a996508624899aa5192368fa5491a40b3c222f5414c973acc2861e42d1139de650e1291b647e946599922ecc99499aff)
(b 100
(k 0x490d4c90e746bfc791b47a96e73a127fb643891ab3)
(k 0x48c2cc92ccff031a45b25289b5989ee10d9369226d99e599fecd2163699273a127e8f2829fed504dcb4cd529523ba52469226d8849b4db20423de673a45b20e2e73747b3d49132d6697)))
(k 0x7ba16653252b06d4891a64b3c222f748a12d91093c873c252e6584159684b54d9444c93f9b62467144522a5085c45233888d42ca341596b30713c992094c25aaa53648d3f9b651828a5d66ff)))
(b 217
(b 57
(b 100
(k 0xfe6504f9abd52535442d424a8f26c96e48a3c3ee0e7fa0a87a32a39228ba12dd12e70a0e47a5a18c69264f5384fe07f50a5463265aae7)
(b 130
(k 0x4650b43d173f50550ca10fb67a16f303f52f37b0bfc465f6b399e7ea528bcac91977091062d8f25d8c61372918cbb4d5393f93518d22e7)
(b 94
(k 0x7fb24d9254574a4296d67f9b64685dd9c6317db28f2cc235e64a966659facf1199a92570a86a289adad5f54d433ce72e7)
(k 0x28b193fd2b252599fca90e73fa12508da256fb50cf342c954dd92468244e2e759952e114579a129b9fe949ea2446d254cf3fca51fd1ecd))))
(b 165
(k 0xa53891ad53243f5296a99a84a227f1924aa8cb30e71a66e39cf5a3a86a4a127da5297)
(b 176
(k 0x28e911197a95251b2c57dee79a57371cf09)
(b 121
(k 0x7d34c712dce70a552dce85a470943cf7)
(b 66
(k 0x3667259a5c7a9cee10f79b96e95a12266a552ccf4152b42dced5)
(k 0x2cd334ad0507159c2c294956a99a14a99489525196633119a3a6eb0a4a7ea569a9da1972345d053cc91cac2ed9673c2d09bf92b415470a39e5aa5999e5db9c73a8e65a125dc2ed249))))))
(b 165
(k 0x11ad52cc599f66691e408485ce816d9e6970dd3c92a479420d28d26d02a30e73f6427aa8e96aa2a4a2a2659a15164a64bb356527f)
(b 133
(k 0x51bce1e99a4648bdd073ed43051bcdcf09)
(k 0x22321469aae72a4c90b5cddee544972123fa0aa3245ce9519a084b859229b9d053f922a50971fca373accdb19a2a52d2ccdb2352e213354bd3748c425ce829929ba64fecf)))))))))⟩,
⟨(b 102
(b 160
(b 163
(k 0x48dba5d13e2f8fa51204f12ec516328aa927e8516aea6c64fd29a1c5049e5ea5aaea8a479bac1)
(b 179
(k 0x22a933b4cd3043062a4fa26a910f456ae5993e6ea04175e2d92ecfd2464f891d153f7ea1f5b)
(b 187
(k 0x4058324cf10848d10e287233752b3fede4e94410f3f3d8e2226b334a56a911943a0678a2260b9c3c5826e9aa23628e94dd43a2281)
(k 0x2470f2045090278a466c9772f13f43d0288a768aa46435153c4ff43d1d10e60aed0148e5f6714240889ce5232453b27296a06029585333c691dabb3049310d73a3287a065f57))))
(b 148
(b 167
(k 0x174be7b1bc691f4bb2043cd02910a212f072f515408dec1)
(k 0x92a0e8ca3d1d43d1548d11127609be759f63ea749128e6f9d67d87e244eb064d549c9d3483d964f13f46523c9d4449f2885f3b4914087dd1d771b051e26fd464a20a29117c55466465d90f49e22e7))
(b 124
(b 86
(k 0x4b5d64aaa87c07db647cb4ef1fc4b4fe869e27e849cde815889e28d1434916278ca4e8a210c5713d0107c9d144652c9b2131458a65f0be8c942434096315)
(k 0x101434be8124c6f1447d101408a29230f235e2289a44561aaca46a3a027389c88ac3e022897c6f4091ec1))
(b 178
(b 116
(k 0xdd2ea02591bc8d2ec2725f8d9228108c95d762e8288a6218665f1ad02b9)
(k 0x4048b54cbf391395cac50314c4987b2056133c9354d0d2f83dc046b3548d27d512ec53093964a2809765b6e85b24ca09babea722b3135c5aaa882f8ed72432c50f19))
(b 130
(k 0x21a88bb4fd4649d045edafd4588688a0620632589271b1263c90e45992fb0878da068885b14c438c96249c9c8c9de589163b48b0cc9340503464b144453e8ead8c2999ce21d02432ee3739)
(b 112
(k 0x1035d24e7da5afd1e44fac4206ba96a8ac13741443f0f876199624f9ba1191fc95070ec57434872f4dd218fe45ce4d9)
(k 0x10efd0a69289eed4448f08613a6f23d826c926458fe0b2c92ecd92049143c515e21034741df65da22809de6eb067297)))))))
(b 98
(b 76
(b 130
(k 0xe3033d51123c93384fd4e50d0a1c052381a1a49a3a888ec8da721728188a4a7e9d216c518e9f6b1)
(b 160
(k 0x14c8f17c7d0a250ca681c5c3ed2738a1a3b840d0d172facc2f502939262c9b23ea2eff)
(k 0x2025320645a1a889fe92a5a3ec513e8a4a5b113fd2529ae447516599fe6bb84495661398ba4e6cc44d7a19fee9)))
(b 86
(k 0x3397e323e9aa4590c7f2863f9fa7fa4a459d29894c434b31f572748a6b101da5cf53e847458a6d7)
(b 146
(k 0x8b9aa3fa724ba5b190b93e8b3131599725f262538a83ed665f7a8144aa3b435aa9321a1843ed72b31be2ad7)
(b 66
(k 0x35cfa45a22b924d0d14c3ea7212240ae5ae49c540fab96b9fa45a22e911933a8248e2e889fe45bd422ab9b0899916b96b9ce479ea599fee1)
(k 0x1992621a1a7d3245b1c2378d23d8866b91e589264584714c7722c8f3ec94868fa6787a9f48ea3292b5cb15843e8e339918435f6389f4811a4c93fe024b0fe5c9166b96216229c5c7137cfb11)))))
(b 108
(b 130
(k 0x4352681bb4fd4651523d254751125c0d939434e7499125491e1643d3ad3ac12e412e4d4091e9110248a3a888de3a91e73)
(b 154
(k 0xc121c910499fb0744582147bcc4d1143e4a7108b8ecfa24c9723d1d6090e12f012a4cf23e234312eff0694e91e43c8f1be8a13388d0d3d4ad1345c3058b1d0de4b91e49c9602ed)
(b 178
(k 0x286514d73fc71609be6790248a5c204eab39be8daaa869fe87)
(k 0x43d56366f23cff2fc910c1478fa43821a1cdf3b44b304df3916692922838fab91cc939524b8729fa8737a1a838fa2793a7f8911f47321d1ecd))))
(b 94
(b 66
(b 178
(b 125
k0
(k 0x5a9645118c75098c5d8249a3266a04bb16a508599d45d2c810cb2b316c6324c3b4097701075c652656886a0976508d65c99a319be7286f30424d02b32ee62dd028c9cb25f859d0d557d9222cd02d7))
(b 196
(k 0x4948f3bcdd059488a31b384d722c55531608de45a84a19225da2e3ead451cb26e8590edf6145ce0b30146d173b4dd35d02b3)
(k 0x24b1918c933f4cf35cdd2228c9fa5db54262816095a5d9decd12554dda499826b9fae911b83a328ea22928e72d51b2e4b360976e1)))
(b 48
(k 0xa2ad0ce7da2ab3041144bf4555a598e2870289ecbf5990e4e9765c96a7d1397da36709d24c4811c4fb8a8408e31549c8f5a8f25d8bb204714e99ac1)
(k 0x22c6f3749113c272aaa84718a9d2c1172384b960896269dc7d0b548916204b53ec2906d4335cff1c4bb60a3cdf1e259a866f9fe769766e86faec5d3e82fcb2ad2cc9d2ed0e6b)))
(b 103
(b 116
(b 66
(k 0x2e4891aa173434c62a03e577a9d2871bc7321a5ca6202d5c8444d10d0275a2c334a22e87a404104b632a05231ea2e91292a1a748e6518991546c87758ea93)
(k 0x9346cf51cc7b0713790e27972338e63d8ec8b05090ef54e4ae218de8a9c23984c5423a96516bd))
(b 114
(k 0x7d0f5489fc3e9ecdd2e429859c65ea7e8635c89c9bf1b0a676bd49d6aa1c0d29d438811a5da3a9c28b10e8b9da378fa7083dae4431d51673)
(k 0x50e2a869165f37c71131495454b50337887c94738b9d6869be8f3c41be733f8761165691c7d43a1a038b350e7d1cc930938a8ce3f9d6398f6b3119439be3f8a67e8f686b5419b154394232a2cbeb9)))
(b 99
(b 116
(b 88
(k 0x11521c22a5d98af51d0fc7715c4b23d4535ce94bcb9)
(k 0x1f64f165451dc8735c434543d51e398d62fba40a2571cd1e2f8863db8451e2a408eeaa9d2a285f39c8d51c75464358be988e286a051ecd045502989ecbe7fa1ab9))
(k 0x444de48b8414d1518cfe709334e4175172c9fe27bd4e60434c65a8aa1c8117d16bd334e90f122cc60e27f1664597cf1375023a83f9fe811ec753b96ab9))
(b 97
(b 114
(k 0xd50b26ca2c1f6e1319f47f8525ff1b6a9ea2d84c5d65f9648145a1cdd0ca4391e338e2408d60e28d20516c11f6102c145cd93ec7d7a8fe03b83b04ed1f493c44df7083b6372d434384b31140daa73)
(k 0x1d2aba2e45a3c811ec3a4e61b8473d4e9458fe8a8708b2cf3e88d20582b5334ad21c93))
(b 105
(k 0xe7289dd72910436a92287133318b65d9ea7096a748968f0ae439be3a91a8b08d3acd2489ce1da69334dd19cb24590e93)
(b 83
(k 0x8287164dd19c691cc7099a86a4e43d010ed0d44e728c8b5c75ea49d470a18d5830153c75041899d6873c62a5f)
(k 0x76413ad4702f9cc7d3a4875544f19c65288ea46bec0e7274047d289f63a846c8c44dea8a97e3d51593944691d4be59)))))))))),
(b 100
(b 74
(b 196
(b 111
(k 0x8ac92ec2a4f6439424092265064c94b2e307a54b64c2a86b58b272aa248942609d42a69ea8a268486aa187ab3)
(b 132
(k 0xb2ad2d4144e250accdf2c423e6156a12a18fa08eef36d516f93343de6bb)
(k 0x20c1b15aa737c71976a8966c0afa0d83e8d54e58a630d1fce508baed5a589663ea1253c0437d7650992810b56f9426495a9d)))
(b 192
(b 111
(k 0x3d92253b24408e248aec2448a2c86a5da740d459929fe509d4a88b23a88ab3)
(k 0xa143462a1a60a36545665a9766f9941f57664a040b2ff1f54e6f9429d0ad6291a5a8ea489e66f8fa1890237cf3244711f576d7))
(b 152
(k 0x92b1475acad2ad2c4df054ab4e33664ab70b59c6122d63d184795b8fab3)
(b 176
(b 132
(k 0x64c9479b229592550d3d4ad47c4d54ef665334842ceaaa19fe99a4b610ad2cd8a47d4351cdf36cf35dd643feaaa3a4b51)
(k 0x3e45b9622373d2dd477c892d852b1f54f89084a567fa865895f024cd432c5f3690ad2ccb1808a8944272c5055b9bf59))
(k 0x1b691d3b5c99a0ecaa3e7f9f369545710975dae2c0a2e599fe2ccfe176a3c94ff7c80df40d44aabb324b32dd4f89095a9d252ccff6291f37d433fc91545761623d325055456f59)))))
(b 82
(b 111
(k 0x5db944e94a5dbfc7554511465390a2409114e5195da9c388d2308ca03b348f46152807612a950c32a86593fceab3)
(k 0xb29d01c4376b944f643acc7d204752941654e848c20c28329cfa087134255122c2335d47daeb31516bbfce2117451f4309fe388b253b5dbebb))
(b 146
(k 0x56656a71f4532dc2ccce6296ee53042dd6616643adcbb20c532b8863e9ae10e34902b72766c96643b141c4ae3190e6baed4f19)
(b 34
(k 0x1fe3d9663707159aaa25a1c8b14c97090e25194e56a570b74153147551598a6459826724234a3a43a62458f20df8ca74592dca92b4b3474f6a7)
(k 0x184195767f8a63895c8d304692cc791f41846e218762ba223e8c6299828716e7f992298fa67)))))
(b 88
(b 132
(b 113
(b 70
(k 0x14795d5428922afaa2308a39858638cc4a7a12a19e6a8861225867cd0459c8995a268f94359612a884d17d8739)
(k 0x1f4cf2b4714241f4711aca2238ca309fc08235b7c7142a1248830a0c851c55a6197c4498643c4e68e8d98661569e61df414f5094e4f34c4e26f))
(k 0x14f271d47128491038a12ef67838b24ea4b8d2429425291ab30713a94a509e6c10792355a3a9227d902c3))
(b 196
(b 116
(k 0x145474b510c71028486bd4296a1f8df31)
(b 109
k0
(b 84
(k 0x24489678deb5404a927c812745f00d4dead2b83eb3d09204f32753d1faec7f09d5490267af4a1)
(k 0x14f0e59984ed3ca1206628eb0c8ba3aa28de7284eb7ce5a7aec186971be8a1863f0de409774f1451bf131798ad42151d2186faaa857299ebd19e5e986a7))))
(k 0xa79be573e42a57a5aa0264cc4a1374556022b8ce8e887204248cf0d019e4ebd428de9d374a1892329026e9c662c1484e5)))
(b 94
(b 132
(b 109
(k 0x1e8d23f1c41963e1d8e2007311c51b2c8d26e9ec6d1ac3a8e20eac31c461284f67f0c32b4763e9420b35150c1ec7cad389fe6f07556912232852c834964e25f037c5e628f81b1d4692f88d1d4e267)
(b 82
k0
(b 116
(k 0x5faaaa2f35751b0508eb5520c711f83e0f4de0eac32fd04670bea8c64274711f83e378be33cc4508a3a94853d9123893a09a46ad4a71c4de0eab52f8cf39)
(b 110
(k 0x690a5308d2389065718c1854a619023a91a4897c11a5095a488fa2b48569aa81fe811ea7491284ad0982ca747d23489284f313398a9ea0a2ea1b0e726f)
(k 0x6f0611bd5a3e902799925290a50b14752340694e9126f67ac40eb31309fe3391a3184e636ad37902c3)))))
(b 116
(b 146
(k 0x232618e2a7284544673ac856181ed8a13508e331)
(b 181
(k 0x3ccb114517e721ed4e3789d3ac81989fec347c8e8491945f9885f214aea1)
(k 0x186509fe38a0e378284c6388fc389bc673ae629d2b2218be1ed4e37a0ea2a3a10a3d41ca70a761bcd0947c719c84e8ea3f29c5f3cc6f0c6338592d4672167243b0e6301)))
(b 108
(k 0xe54381a4868718d9e4e81a47119d9eb318430a0437244890433a9221286e308ce389f4ae3f1ac0e35f678acd145aa86619be5683aa24ce2cce3392b838b3c81274df46dca7f8d66f)
(b 180
(b 102
(k 0x28ab4f6c9028bac612043748675964d93d91a2fb0c318e2408a8d652367a02c506e8cc57bf99e56a7237c812f992bb)
(k 0x30c6b565451c4833145d89298a5d98698ce437d86435447e7d1fc388f6358be3f8dd1c4cf0fe56c7c3b46c7595a50cc486b3))
(k 0x29c7e431763eda4c91fc5d8ad2ed515041b314fa3f8c61865acc4e52b4de07e31b3cc32b50153ce4b3)))))
(b 132
(b 109
(b 75
(k 0x484decf31469404193274e521899fea1a3e511f68f9d42835746626a19febb)
(k 0x5bc24ff1f4a1131504862dca142487b0d439c9fe7b11f448c2988fa545fe0f4c95b99c30cb793828b0cb709f6196f437d9fe85))
(b 113
(k 0x10f1311590930c6196e6f9e62499f179ca42a89bc851c410b13186827d06a848cf214712c8faa703ecc5be90a1261853ce357a8a2eff)
(k 0x4494ac50c9246c33789d7f86d6794a3890a0ca4294b1953adc7d)))
(b 180
(b 109
(b 111
(k 0x8515c4719c143549d64236926a793e5294d510da3d90a4993e2145f34884aa4eb215231c42a4e27dd0cea43)
(k 0x4e476c310f184eb619127b0dd9894ea1a141f54e50acea1b3c89ad66e854c4c3d47cc96793a71))
(k 0x1d676bd37c6faec09d4390d01628ae90d510662f9936b5d89f5443d93e4099ea890c206764f94d8628b2120c438d25d902204874290d6ea7))
(b 196
(k 0x2dd1733c61314bd1f44e9422145919ca15b8fa84acc7118a4e8fa8da023256e9e94283)
(k 0xd209af5510a5c08ea37aa2b7514dd18a5d888d3c6f5bda47f98654880c0d664cd313fc0eb236194238a13211856e186b3314df1c410f17989ca2a4cf2156638aded293)))))))⟩⟩,
⟨⟨(b 87
(b 99
(b 165
(k 0x1d2974c51d27ca349c5da2a598e6709466aa6c20ea3179aa3eb6c6095e5d85db54872cdd2cd)
(b 109
(k 0x1166697c8720e97344348523ba8c0a340977376da56938aa85837aeca31ed52c7)
(b 173
(k 0x43cbf1749f1443992e429167099a87946af2a40c7134b84a66a1ebb)
(k 0x3a6269b28cf7226a9176db024c4d369b8ba519b65f8609f65fa331339c5d2acec73a4e4d9b65fa1412e6b20c6328e321aa6d3ec851cce128d3610674b04a366832a05532b))))
(b 111
(b 100
(k 0x5a8ec7d4644c6163ed0b54cea4a9027f8a41d2b57fa9693a26919ee3a952b38e9859441d6128ca622637b91a3a7b9fe652127b8a91550226e84aa49b1dceab3)
(b 96
(k 0x1090439f9f69691e3c966e107dc1cea41a1ecd0af2051d21499464cf36b548ea121331d2bc81399aa98898c1d0942c98c75292059a23afd445394a53120486e9)
(k 0x4fd32216a97493a4aad487083549c22a4ce5a9193a50b3ec8623a2ac2c4759e70a16a92da7cb3)))
(b 123
(b 110
(k 0x41a5c256460be973348395a2a7f9b49f12b1d4f7554354b952fb14f858834e495959fe39ba4458e6272733a44b464ed4b9fe4a99ab313983a6a92a228ca2a09517ba51541d194e63aa3)
(b 103
(k 0xb363d730a3598bb0b4ccf72543a817cc7949d52e438f62e93e17546479072b)
(k 0x12b28c630651548f8c9464f88eaf254ff2ecb30d24b92d27d5e60896a8753519769892a4ec2c2573f339067d9663fce92fcb30c133cc49c97e835192acd)))
(b 120
(b 189
(k 0xe927d4518c9c9466a9f69b1454b88525c733f51174916b509794ac66aaa27d84e4ae6f27e5a9885664a9ca22574c5d213f393a4d50816a95d46a9)
(b 171
(k 0x12d4fbd4218d71515c7a9074535436d2a2ba8a2d4db59a773913591a2a5489cc55253f5b63f52d85a22e9)
(k 0x59c54b51ee8792e36cb38a9463e9aa216ed4553174bfca91d2272b52cca942d3127cfa1eab54a4d63a4f536cb54544a9520e645aa49b59ce5a313)))
(b 110
(k 0x8b4e4594e6f53f5193b44765685a6a8c966a2a2ae104d3993a59ba49504a6275974a2a8e89ea3)
(b 100
(k 0x8c9953b42ca1a164acac32a7641953858329364d11c5595abc2bd274c4993ec9a4a902b3)
(k 0x4bcae325536c8b04b91709185314dcfb4daec859f684a86939ce4f9313ed153a536af09733cca8592a07545bec6d16ce94c48f26e56a90db39a327692a9886f3a53125536708f6b3)))))))
(b 107
(b 111
(b 100
(k 0x65c8c145ce82a463e91339d0b4b07d3a8ca8c9ce82840c4ce798cec2146d9f902508ca3ebfc0aa8f2b8509c24554e3a4d83ec559b142428fb2d26cbb336630b)
(k 0xab20ca13a4c727425a734c483858749cd6a9f08ec2df674a3c3a8f2849fe7391e40833a7d394b51511d27cf2d536889a8eff4250548c66c2dd29b))
(b 99
(b 165
(k 0x1169f36c8f154368de9b33465896a0d1d4c61651246a5a7e25a9f474a385a567d49c74a4e16d96bf6167a90f3a59b2f)
(b 189
(k 0x27dab191cce922ca320c7aa1e42a8a2628523c7d4665a6ec2c4b5d24b8da4091641a6c21662215067d9667495651916cd)
(b 173
(k 0x26cc5344c727d1d385191458993eed26a94a4a96a5e8c8739154f44c858e842a5c9b36ccda2a0c4b93e73a3a8799666a9f31)
(k 0x6532d4f36c6381f6de40a6c6d9d90666836cdac543c9f3a4fb4289b27d671305f2ce9693a7642906e7))))
(b 123
(b 90
(k 0xa38ca141483eba4a3418bf0b10ab3851a14691d6861a84b9532d3a6632b12d42bfc65)
(b 84
(k 0x5aba4a90a98596a8b384cd0fb3a8e72d50a748ca54a5c50d0a257394659a688fa19552a3)
(k 0xd51020ed7db54732d4fa9f0aa42823a7ca931cfa32a8ccd12b42d1d28cb53e89f3599a7fa2c3199a5193e7481259a768aa75214631a4e9359a297)))
(b 120
(k 0x2046893e51896c2dd20a374d64137514b5d2ed1314d953394a6260e69b22cb328e127d051cc6228388596a4dc45d294a8ae7)
(k 0x3cc54e11068c929384a33a5154dc24419464792e11d4bce4ff23ae120c2bf0f98ba536e70b5399d222ab5385fe7386739c10e6270bfd2b4d88acc51d2ccfb2a555136e713185bfd467d)))))
(b 111
(b 100
(k 0x2851932c1bd368c85a9d4c54cca1bda54e7047a6cae739428c88ca86626597f3b0c57594293bfc4b5294956d2b8cb2fca11463a284511d553414155d6c5988fb0b)
(k 0x70cb4e985a7c1f685709d27f8a24aad44c485748e68592a7d9c29b))
(b 99
(b 103
(k 0x2698f2d85c4c0836a8965a7492a1a91f2b)
(k 0x1450c12552b4b84aaed4670c64c72acff14607fcb47b31b14749fe69608a22e85d4b4dd55870c4cff5dc2c144de329d23d84bb14e9229163a5023a5562270b1d297bfd37385769b))
(b 123
(k 0x1d49d9ce919ee28c6395c64ff06b4ad3e18c750e45911461144339f495559820b34320c9511ea9ba4d15dc2c12a419d6567593e2e91ea9)
(k 0xb539d0b03ea056aff194a91365a9322a4ff42ca33acfa1d29b265ce32b1c05168a57375489bad4e93ad02075959057f3fd434dc7331d7e95)))))),
(b 82
(b 196
(b 109
(b 180
(k 0x1d6cf3109b3a85f0719c2dcea5a8cf3527cd10ea64942688e2dd)
(b 126
(k 0x43eeafd375294d482a6a548bb1d13127a1ea49363a8764b8e715)
(b 153
(k 0x2847591a2f0716e648fa4d9771d)
(b 189
(k 0x13539bd49b5d4dd)
(k 0x3a93c590713a93e238ce0755b99239d0c64c4cb36126c89a0e204c71f4a726d370c94092f315262a1f4473249b36e3b4f2621d83250fa191ca1259363a842adcc903b389ccb33d)))))
(b 113
(k 0x4dcdc50cb5464753a439428f24c9425fd6c43e9e8ca2e50a673b2a4238fa41a1e107432fd0f9e89b50a331b)
(b 111
(k 0x13d87a66329031b4645504748e592e8720c6f74084f4b34349c31a3ca10a1adc658a8508182a324c5194cc8cb9e767d887d0d2948d3549ce720e9ac66b675)
(b 115
(k 0x8ad0c1527d2ea9e4191f1b2851908b955ea8ccac2868cdad929dab69586e04762dfce626228a64c5465174742a86e39a04204c239975a29501d9f4651c4838a94287a561a2718ca3a75)
(k 0x22e38a56992041422c9d53a0a250882c94a847a1427a733888274a54a121cc954b14254991d476a481db450653a32b5)))))
(b 160
(b 126
(k 0x99db53d17f1d2d450d95a481dad4c52dcb3acc552d0e2aba1f190e2319025b90e5a89ea2a8126519474572d566a9)
(b 146
(k 0x83524c508354cb52b0a16261e51e92b0cd579029c56c2bca7b1d0e2a3a3a59a1e8ba5719)
(k 0x454b7ab92e9ea524b464c54cca943c4a55274ac2a4a7a1d361314838a85bba44af12c52cd1b1d66a7312b54a7a50d3d8a94918f2b1f53d9a88ae557d4b56d4f63287)))
(b 178
(b 180
(k 0x53992f727c9db3a9aa92a8a1c3dd6e8798a5397664b741d56e339065c49759d5143d8a9b192ae96eb09522056125d495996a0e2b343ca9326b2d1)
(b 192
(b 126
(k 0x1270c99da36ad8c96d89e998752543124e86bf43ca921e4c92e40851285920e28126552b3)
(k 0x6296712508fa5d92c11eea6598e448f73e94e204c52ecf71d542870ea5d942649669498e3e9522eca12a58a9b))
(k 0x1379d151ced3d431f47f93e399924d87f9649b62d84c0ab215293325574cd1db082dd2654d0e92d1)))
(b 154
(k 0x1a33d5556d26d6113d5c5371d10f7e8bb41cfd62555575362bb0f68cc5350a1adc73b0b3a5d814cbb352373d5550e075afaed2d324b34d8452d45d24c972a53325a8da0475315a329)
(k 0x50d594a54910f4d88daa5336888edb4e74cc99a1e73a7b43babf4dd4d451e7673a3a314c995a3628e8795c0eb475998a7145cc921e9597662b9dbb19)))))
(b 102
(b 178
(k 0x1bc6096a279536121c3dcde5485e7d127498fa41898bdcc554a849d906a393240860a84a9106b5325ee16e64bdc9db324a9052ccbb32663390b8d6d6e5dc3cea28e4aab6751558b19)
(b 196
(b 170
(k 0x31952ba8dc1d6324d9ba479075d0bb316320bd52970b52c902549066288ca9f3b56cea4f)
(k 0x11946c8da32ad96695cd4833153112b54a9e4dac273a622cb19929bc1d4c13190a92976549b68f0958e8970c54b992952a51b8cabadd))
(k 0x40a6c2f5553523c4963262aa51d24e6ea3a47a5a94a3243c83152c51d66a5abd507)))
(b 92
(b 180
(k 0xb2b753d0a94fa0e60855304a9284854785f9d4972a4b3305bb39055478a94956e6598a608c12dcb32a5bb2d0758797e4b8ce5499659a724f98a2fc970bca93149f2dda315)
(b 103
(k 0x12ac531cdd494b30731bd8e4790e65ce53122a33a3a4f81aa1c651cc55215d2b72368a8ca94a5a8ea56194b7254c54ae72d1)
(b 145
(k 0x169524b35651d292988473457e449564aac259c54455428ebd4525313a450c55827aa4a8e8a123cc519c9f3a57f39)
(k 0x9717a531541d2d1135fce52b47443e2a91a7aa1ab64292e95bd427b079ca525862a9895621e988c6ff4e44e51e74a151b5bc9cb3))))
(b 97
(b 182
(k 0x8f60b6ccb49cc92dcc52d659a5719075479029b0c1409a28a93e1ec773a936b5)
(b 192
(k 0x3a97e8f5549f204c1060e34ea6290259aea99c1c958e24daaa92cb4272833790e4f90236c9b62827984c94cda3151275b90262992e9)
(k 0x439a24f27cb51bc9b0f56d9fa88840ba5114d83a5372d3452941eda570e29c9365aa6a233351bdea1395fb6c43c64c126c9ca324db44b58a850b6c952fc3b92a688e63ead5d359)))
(b 182
(k 0x119184972152b2a47d26c41d2a7491ec12acb70f59a93693894ba56aff0672d51926d920ec9b4b9524e4712a5191ec992d49eb3)
(b 192
(k 0x92bf419d825988e3b91f074ad552324fa22aaa4b2d4d433843d0eb3254633fd332a45e21cbf2dca9278a94fc549d96e192db2649b1ed6699952e9)
(b 62
(k 0x6e9eb110b594893d653388ba5070b354854accb5689824dc54878b31d50f8aaba95adb19)
(b 212
(k 0x1254e4bf04f25e329c952dd2d44ad528ca7cc10811c5665b9821a2515aba44d65a25b194d5514e5ba4b859c6539929825a85ac453536c5d2a5d23453b1192ada2b33fcb7304632a62a2f)
(k 0xbf439ba4f15296a7c89ba507)))))))))⟩,
⟨(b 82
(b 196
(b 167
(b 194
(k 0x39ea6bc8ec57d234263b610715992a698fa68d24bb11d73a125a97e6297683)
(k 0x14757d538e9eb793c42a2a94f4e788a63552a223ac94f4bf1547d2d68662a4f072ecd505d3249534c7d2d6be11db091c3b525091758eab2d129e8715))
(b 170
(k 0x1064b1f55ec91a4b50513390698a9488b14988691f5357393a9ba36bb)
(b 176
(k 0x7d204af2945b531204769f08f54bdc295ea989cec509a992e75783ede4c5414373c54a5a86923c7d5d93a83)
(k 0x1499aaaa41bc4f74a44f54a399a31d31d3105db9d358e9e305236176e75863a9b9ea949d7090f184a0a919ef15))))
(b 176
(b 119
(k 0xe7398ec533894eb3102bb1dc8323c638e64191e9d2543d4e24193a1c5ce1ea833fc4b47a62a5)
(b 84
(k 0x13aab082b9d92428e13ea127aabc9511e32a123e8e71c54f545e622b495d52d38551958e182a949182eaacfa2a8f23493abb)
(k 0x7c9c4812ed3129c5da3c4c55648d0f5d964c723ea9a624f531b392712e928281c5672731e56f7039d4a71254bf2a4c94c4a65652d22b31354555f2a7a1298aea1f65a6ade47615e808cac93dd8e9f)))
(b 184
(b 126
(k 0x1e2629c421d66f73fc954ec579e243c2c739ee629fe47912548fa6492b23)
(b 86
(k 0x75a564facc7d31c3898ef729c39d4e29b14bb)
(b 76
(k 0x14c5914dd3af29f584b0a7aa6aaaf731c4ea127391ec5)
(k 0x1565d8b2858e31d07d559f2f71fec553487a9220447274ab26275a16919eeaa92ba48ecbb3145295e629495da3ca7ba8bb07157a465dde5494ac1667134d5691976f711ec529ec24b))))
(b 160
(b 126
(k 0x217550a4c0523598fb153e4316b258579808c71d)
(k 0x256f73143fd4aa6c750f123a484fcfb798e9e2949f2246a547529584c59a92c9a93e418aca7e46204a52bc7d42c838e9154f5497b89a9524720c8f4258a73))
(b 148
(k 0x10543d090835d4f7a4a6218ab3438c5404ab2eec23ac565619a9530148cb568c544f5ee62c1c828e620c7380a2a83a127b98aa6862b9c17598cd566939525ac05a31d)
(k 0x3eaec9668ab3753c4f941c0fb017b880b24a53c4bb2598a27b0127cc53dd0e4dc54ce23e92a62a0aa4c051b68c5443d2b314730fa5d98a39a5691d84838aa9b29))))))
(b 173
(b 192
(k 0x8293f11345895c53f52561555533c42bc1f5d44f314a76260e4393e0ce25abc873151e37a9aaac8418aaf478b23e9ced50b3274bb2c8ab274fa2024ee25a315)
(k 0x2f28a95d0929cf347d4911d6aa0e79a6b2912daaa9a9e93d23d1f3063aa4a521268ed0ca74f62a23cc527d1d9abd411e0e2af27687791363a8492a63a3ea48baa3c6f41c9f3452623c9d39d4f21))
(b 110
(k 0x12108095f398e9013d62239a529f2a6579c2a894e94a4248c1c485a24f9ee94be46895e299222950620d4e5d96315)
(b 103
(b 167
(k 0x4c42be3a88a3d290fa4496669a529f02f5792653cd429d924792670a23070835792624da63892a3254e344b334d3d1f66315)
(b 161
(k 0xf923d1529d1109f24ca78a91ef5)
(k 0xbc4f41c9f23ceb02ea7ea68291e20d531c52941ceb20a1961e7ca128fa568f6482ea947a91e7ca0e82b24851114f9f646af29c54c7323e522470f4cd097aa0ac5)))
(b 159
(k 0x44523294bf2ac1e4852c8814198abb09f9c8c6478fa55a2a43d767f9aa2ed534a51583864c74ff41cbb414f91f41f54b159182b641a1672e72ed1510647b244553e7d35622af)
(b 187
(k 0xaf274f725523214b134c17501ad92678b141e2817b962838d206934502b3809929192624d8a50c48d0168a7454e0e959e2c911191a0278b9d5e71)
(k 0x12b40a8e34c9d80afc48d4a80880a04eb4eacca708759b1427e0a83a027c89d3e61e62887a22f54c50540539959394152148d07272889930f7388ea3c17c1cf9082c761e91b9c8ac05a2af))))))),
⟨(b 165
(b 124
(k 0x3b4feab2d4830d51fec26290676a9c1d27d3989e6a8734b91290ac4324b7484471f4fe58aca39a4a0daa7324674147d6aa6cdd)
(b 130
(k 0x127035af6a2fd524971494b96e479115e9cc1c5969314d9092e39a4eb10339e642398a3d4d2154652989269b)
(b 184
(k 0x13e5e9cc932c42cce649c2c344b1398a6b50738a9169b04db45faa4854da3593f549399267f)
(b 94
(k 0x3993658ca4833a4fd4151b039ca49ba1a8298a9258a1688a6b2d0564fe7320da2499faf5)
(k 0xf512d45af67493a612cc5ecfeb4a3620c9d2c62a4593596a4e4da0a74868a2aa89d296a7cab24c8aa6c89599cc09b39ca48b8a89aa2c732d5eaa49da10723749fac9)))))
(b 153
(b 94
(k 0xd673166859e60b31d9cc833f4e13fb44b5464db0f5888199fd2722e7249a42a72545aac47e838966a720b353f523444bb36672589c29b)
(b 121
(k 0x1f4e67f1b56e9f1c455a3c6b19ca53d48909f0b71b9fcb34948f70a5a9b22c107117aa42a7)
(k 0x74bf4fb22c9b4245b9fa889d283a127f03fa15ea0eaa73d4344e24da72499fc67909d20e27aa7c932ac9ca6ce93981fd37053d4fb32dc2b3)))
(b 159
(b 130
(k 0x9306b399fa8c8e297039a54fe8da0a9f091a3dfa49af48926c2a2757ea7227f51185054e63249a9c4e60a8f97653a864154329cdab10b13993e232fb4794e11929a7ca73348ca861aa6cfeb7)
(b 124
(k 0x3a4ab24c9b035a2926558fa5a9fc2a4977d83f374da8d891bb477415d2b10979c885a0e8ab48bace5275443ad160e4246b1f4851d4fea7)
(b 121
(k 0x2648aa167a9c2a1a7c1fe161cd154b96a7a9123591e55b441ce164b870c2cb73fa566d8ce9b22c08b8a9f5067e92e9c91e84a32a7)
(k 0x7f3ea2a8d9b6a1a0a22b05589d25d9c20ea97264bb2247d23c9368afc246fb46cc2948834e4cb2549b2c52322ca78a9b62166d32c9529dea08336c2ccb23c892551b7081628f82985d2a9))))
(b 171
(b 154
(k 0x2a409a73548fa20c95669aa5dac4c90ab648832d4ab2449366adcdb)
(b 156
(k 0x59c8d4327e112c93f8e6599f696a3658b34a9)
(b 164
(k 0x1216848b354cd12d356866d99abb2865b552bda325aa4e649554f6426d85b9fdaa1aab766c8d11)
(k 0x1534ad6b4b4db09f6a99a6da4719066a9d66a99b60a74b994cb2de0b3912eaa9624f91e5e9963e859b349f2c493538669fc9127d6f21))))
(b 123
(k 0x1194ad1f20d073a43d4e135646fd0aaaa656167194ae465dbec3b66aa1a22232f591a8e25d770b0a3a0dd2709666a86abee3285a8705)
(b 111
(k 0x50c733b4e941cfb04fbd4fb85a0e7ea0a74b24386167e88e47962829f64db5426ced54d2783a2e749ea7d87f47ca750cb12ec1fddaab3a4938584990a48d3e0acd)
(k 0x3fbb61614e898c926aca2a9499af52c4e91b24aa368bbf47ec14fb20e70a5a17b192544f9125e8a2889764ac2dea8a88cbd539384cd4b5fa0d58cc8d534edf64fe0b1f))))))),
(b 161
(b 184
(b 77
(k 0x11f48c712a4a7254d52c46d13b8fa6ea3a66738da58a3b750478bd4a6a9767f92b510ab87a6e919fe58acc559aa478afdd64653846dd48f1cd631b)
(k 0xa346c3b8beb30ab64a364882acbe259b54a49566a71ce6e823d7752a3a82dd561308e659855dd4952cd6193883dd429c632ad495e559ba97c730715594259b76767f))
(b 180
(k 0x166932c4a319c24cab23d1b87ac299852a9c9360d7429a6755962378f65a8a6a8cab3f8912544b2948d53d441dcab489424a9820914ab051e374fe16e952cd262349546ca52cd4f45)
(b 192
(b 102
(k 0x8d55b24246c14791648a949528d01105a8a02a2acd1b)
(k 0x2ba228e24a99c773a52508c2f15cc10c15096e0dd87d7575515568f2ba5196e59823c5faec3d754051d49d1b55a8a7f0756096e548ab4151b43d455290f5156693))
(k 0x955a96283c948b5452747d0f0b199c748da0e8ea9ca3))))
(b 153
(b 175
(k 0x1472516624a8152a365da93470afc5cbc9794e609ba2de031948c2baab6e9826294659848aaca329cc18085d94a9146caf28cb391cc4f5)
(b 119
(k 0x4cc0ff2390a4aa8a52a528cbb2cc167373fe43054ac3ed4a59a0a95c6501)
(k 0xaf465011c48d414ff48c5392f0b18da4f4717d4a21576242259826ec1c2ea8d5160e32967474ae460754ad0b1980a445da0ae9)))
(b 121
(b 189
(k 0x2963b2f464fd4a47507555983232465182363a9199c755594eaf2522fa624a94e232a7254eb01)
(k 0x4ed0105da265e80851abc8b23cceff1d4559753a967231313f87f2ce46404af1fdff0f057bd4ab979fa28e0275a0ae9))
(b 113
(b 165
(k 0x949fb1b47cc54842594a5895645912479333564a19dbb1d30423dba7a982909fb0f)
(k 0x11d4c4af43cfd46417d2274a623761e3a50f2149557812b451e96e9113c19d624792ad502fa448fad96f0f214eb1b))
(b 165
(k 0x1cc878e655a34dd03ad8642929baabc8c24d2f8e8289571d0a30f4698a0ce3a9271d43cdd0fec59984c56e8dc760a1d4abbd51b5754907f5d48f62a36aaa5639c852991a9501)
(k 0x90c8c813c4fd15b929fa8cc04731234ad4e3395e0fef148e1e08f90a8b233c5193f58a28e932aca716190957530b09fe431b8e9d2a5))))))⟩⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0xc0004100000000000000000000000000000000, 0x9ff9080010000000000000000000000000000) :=
(b 157
(b 123
(b 124
worker2.2.2.2.2.2
(b 100
worker3.2.2.2.1
worker0.1.2.1.1))
(b 129
worker1.2.1.1.2
(b 119
worker3.1.2.2.1
worker3.1.1.2.2)))
(b 162
(b 124
(b 123
worker3.2.2.2.2.2
worker2.1.1.1.1)
(b 130
worker2.2.1.2.1
(b 154
worker0.2.1.1.1
(b 160
worker0.1.2.2.2
(b 178
worker1.2.1.2.2
worker1.1.2.1.1)))))
(b 167
(b 129
(b 100
worker3.2.2.1.2
worker3.1.2.2.2)
(b 121
(b 102
worker0.2.2.1.2
(b 82
worker3.2.1.1.1
worker3.2.2.1.1))
(b 125
worker2.1.1.2.2
(b 145
worker0.2.2.2.2.1
worker0.1.1.1.2))))
(b 107
(b 182
(b 125
worker3.2.2.2.2.1
worker1.1.1.1.2)
(b 192
worker1.2.1.2.1
worker3.1.1.1.1))
(b 102
(b 177
worker3.1.2.1.2
(b 187
worker3.1.1.2.1
(b 119
worker3.2.1.1.2
worker2.1.2.1.2)))
(b 97
(b 182
worker1.1.1.2.2
worker1.2.2.1.1)
worker0.2.2.2.1))))))

private theorem closed1 : ClosedState 279 (0x20040004180000000000000000000000000000000, 0x81ff8000000000000000000000000000000000) :=
(b 96
(b 130
worker1.1.2.1.2
(b 148
worker1.1.2.2.1
(b 154
worker1.2.2.2.1
(b 124
worker2.2.1.1.2
(b 178
worker3.2.1.2.2
worker2.1.2.2.2)))))
(b 184
(b 111
(b 124
worker2.2.2.1.2
worker1.1.1.1.1)
(b 102
worker2.1.1.1.2
(b 108
worker2.2.2.2.2.1
(b 114
worker1.2.2.2.2.1
(b 117
worker0.2.2.1.1
worker1.2.1.1.1)))))
(b 162
worker3.1.2.1.1
(b 85
(b 111
worker0.1.2.1.2
(b 117
worker3.2.1.2.1
(b 99
worker2.2.2.1.1
worker2.2.1.1.1)))
(b 74
(b 178
worker0.2.1.2.1
(b 160
worker1.2.2.2.2.2
worker0.1.1.1.1))
(b 206
(b 130
worker2.2.2.2.1
worker1.1.1.2.1)
(b 63
(b 217
worker2.1.1.2.1
(b 228
worker2.1.2.2.1
(b 239
(b 196
worker2.2.1.2.2
worker0.1.1.2.2)
(b 196
worker0.2.1.2.2
worker0.2.1.1.2))))
(b 217
(b 41
worker1.1.2.2.2
(b 90
worker0.2.2.2.2.2
(b 52
worker0.1.2.2.1
worker0.1.1.2.1)))
(b 52
(b 228
worker1.2.2.1.2
worker3.1.1.1.2)
worker2.1.2.1.1)))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2.result
