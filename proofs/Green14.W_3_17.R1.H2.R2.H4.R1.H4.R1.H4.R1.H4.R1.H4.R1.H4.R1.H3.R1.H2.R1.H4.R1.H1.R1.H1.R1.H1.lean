import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1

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

private def cellTable : Nat := 0x2150682401fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab556aa54a9d4aa451a8942a04fa793a9c4da69329449a49228542209027f3f1f4f87b3c9e0ee74399c8e26f371b4d86b3419ccc653218cc4613017cbc5d2e16cb4592c15cac552a14ca4512813c9c4d2612c94492411c8c452210c8441200fc7c3d1e0ec74391c0dc6c351a0cc6431180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c34190c05c2c140903c1c0c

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
private theorem worker0 : ((((ClosedState 279 (0xc0004100011000000000000000000000000000, 0x1ff8200008048000000000000000000000000) ∧
ClosedState 279 (0xc8006100000000000000000000000000000000, 0x1ff8080030000000000000000000000000000)) ∧
(ClosedState 279 (0xc0004100010008000000000000000000000000, 0x1ffa202008000000000000000000000000000) ∧
ClosedState 279 (0xc8004120000000000000000000000000000000, 0x1ffa090030000000000000000000000000000))) ∧
((ClosedState 279 (0xc0005100080000000000000000000000000000, 0xbff8082010000000000000000000000000000) ∧
ClosedState 279 (0xc0004180800040000000000000000000000000, 0x1ff8000059000000000000000000000000000)) ∧
(ClosedState 279 (0xc0004180008000000000000000000000000000, 0x20001ffa020010000000000000000000000000000) ∧
ClosedState 279 (0xc8006100020000000000000000000000000000, 0x1ff8080010000000000000000000000000000)))) ∧
(((ClosedState 279 (0xc0004180000008000000000000000000000000, 0x1ff8000059040000000000000000000000000) ∧
ClosedState 279 (0x10000000c0004120018000000000000000000000000000, 0x1ff8200000000000000000000000000000000)) ∧
(ClosedState 279 (0xc0004120018000000000000000000000000000, 0x1000000001ff8200000000020400000000000000000000) ∧
ClosedState 279 (0x100000000000c0004300010000000000000000000000000000, 0x1100100001ff8000000000000000000000000000000000))) ∧
((ClosedState 279 (0xc0005100800000000000000000000000000000, 0x9ff8082092000000000000000000000000000) ∧
ClosedState 279 (0xc8004130000000000000000000000000000000, 0x1ffa080030000000000000000000000000000)) ∧
(ClosedState 279 (0xca004100080000000000000000000000000000, 0x1ffa2a0030000000000000000000000000000) ∧
ClosedState 279 (0xc0004120018000020000000000000000000000, 0x1000000001ff8200000000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 125
(b 176
(b 93
(b 86
(k 0x1ba8999c4b1d5370868ccced11badb2b48ea82a8a8aa6a3ee5)
(b 76
(k 0x554be3d43d130d26ec14e53443fe9226902798f39b896358dd898718f5a272bbc47d0a2923d44d5b2d9ea0852fd5546259ca9105b6ab6cad)
(k 0x21a5b1ac43037c47552f9ea2b8d640a8c4b1b6519ca35872bbc75374da9b)))
(b 147
(b 89
(k 0x3bc1d54626e1a3be6e5f0ec3d4f60567751a0349040964771b62e3e8ba95a0a28d0b130d554b6c4ae3682a0642976e5)
(k 0x7ac6c1b4be72a26a128c525ea79a0311040ac6265491a72c14bb04590552438624d88d5d86ea1a9b2a4a340bbc21e299aaa93d93a4d861a04751dc9d215465d916db))
(b 165
(k 0x1169d1f48d2141dd46898be428b640876bf0ea2b6912057e3e96b0540cb109b28e6e8984db44a324537869aa08151a748b2fc8d0bf5190a912ee92ef)
(b 183
(b 81
(k 0x3acdd11344a344cb519c809a2db09b97a7e51a0691)
(k 0x1171f28c852a47d2fcb126ca12b50302a5df4971936415425d87722c5f26d2211f3daa49b28db656a343d54948a6e759e62466d405426882456aa922c9b7188faaaef3cdb675))
(b 75
(b 97
k0
(b 153
(k 0x47ca6451ad4d05a90ce53d916a91ba9b029cfcef57dca9885abd4ef446aaa3)
(k 0x1b4db08172a367fa6280a1a75c0c2a5b67f95a4889d394f32a428e3a6e936db08d56ceb9fa5e8fa444cd3a519b66ca04adb888288451a7edb344eb2b6beef)))
(k 0x1cb051caa49b6e32b4244db4690223e8b2a44ea45c6568dd1137aa026ea74bf2f50d2c43951aa39d668962a92b5de87))))))
(b 180
(b 86
(k 0x61498932bd26c0eafd3de625183f662a49d4a71d45c7bbd4df0b1a72f57b9fe8190338cdf7ea0a79cf41e6533c879a36797aa6a3d4ff99a7a46cf38f9fa3f4ed3cdbf0d)
(b 126
(k 0x468ea488fa530869901da64435e87ca74a1204a625a1c7e8967ba3a809ea97091215be40a3a4b9ec7e9eeae83d8678d1de7b94cb59ea32aa84697cf72d61a9b)
(b 186
(k 0x38c779463f92e750ef1d8a604d36870764094699)
(k 0x71ab24caf44b9ec7f26c2a4a37a97a4c9aa23e40c04aaa1aa33547bac93c688263a84c90cdf80aba1d9aa3f43b5529dc04f63f8408ec671fd7a1fc5f3f54731))))
(b 184
(b 165
(k 0x274bf2ec6721533236df39c8b0a65193a3f8ce73a0245d241de022647946d22458284cf3b22c8aa031b38ceb1f11aa3861922e51f5be5aa2a58a3f0513a4d916cb)
(b 147
(k 0xa93cc9919d2b4ec8da1ea10a49ee027b9da7ca44236533e5ca7689dbb6026a9e67bb6c548aa368ce26d7676848a6c9767875c6ced264e53b846b951345c14cb)
(b 93
(k 0x3fd1d4050328c728fe359464f091728d64b8b6cf3d447e0282a068a9fe8ea1a7a9ca2071f36d05519dc43dca79a0a769fe8b)
(b 183
(k 0x13adb26c8b524cb47d052b4a1142a48ee459052841e4a645936912ed6a688f36da34406267ba1e739da6d9e67584dbb60a81)
(b 75
(k 0xf31817a9fe45845a8ce5828a6aa49b80b8c38e0a408f58d9fe33d5f4fd016d880b6c812444053651ad67703)
(k 0xf5415231d68f95a6dc0c244771365193a812b42356a569b66893a5181891214971228d09181a029d2c5c73b))))))
(b 164
(b 196
(b 187
(k 0x3550143a2e8d0db6caa6919c68b9d44eb7c17b0f3b8da3fa3a809462f93699)
(k 0x265de8128c36d323a889a651b779498b93489a029d946a6a460eea321c9b1eccb8ea2e7937c21d3a4d946a68916f95a89d2c7e9da80a3a5193735))
(b 186
(k 0x2a25b0998f9de82a77793ec488fe3ba0a339511dcf6e532c779aa7d9321de77519133fd362ed5147cfd3dd54264b6299de40ce33bcf73d)
(k 0x1de9272a7a6da0a87d041eeda10f9ea92aaa2f813b93610f8fb959f35354394f64d9aa51949245453951f3b8536795b15)))
(b 154
k0
(b 196
(b 170
(b 147
(k 0x1b73509d265de489371b40c24677134348d842bcc91274be6893b6d9ef1f)
(k 0x9bc7c23677658f623e9926cb51ee7703475490918da1e8ea9243c871ed1d6db8c6d8489dc9b3cce346cea40871a74ad2a4bb152db24481439a246d374554936d32ef))
(k 0x2747b5b4992b47fa6c1aaeb819fa56868b8d1b3dd133cc475365197a6abfddf1537c16aad8191b2728d9da45532ff37c811be4592e5191a5495af3779fb0d))
(k 0x7d94d464dc5426dba09177a264ca8d0516c4b3b95b0d1ec8b)))))))
(b 133
(b 146
(k 0x10b4344d9be56c048fa0a8595a809c62c5f6819370932cdb)
(b 153
(b 107
(k 0x47cf675033a454e7bb3c1d5124c8960a6a72f5223e5012748d244996d9dccb)
(b 95
(k 0x262770f998c75494453d0a4bbe127c8ce48a2a88bd42930935c04d5)
(k 0x237014891651ad44560e22e4f8893f7c86b80847d46551ad012f50384aa50f0425ea809d55241d1140509488446064d42442546808f2753ed32c3)))
(b 97
(k 0x109097aa4aa7b93a5d8da73a34b106b588f29916248bec406364e9f67aa1e2b49d2edf2152ad2ec91274db84b7c3ee0a809f2296b1244798d9e6738a5be51539d0f3ed3a1497a8db4b3cc993ee1275)
(b 181
(k 0x132a91a4b537c3cce74c922349bead0db37c693ba165dac436c914c9021ea993dcef349469d)
(k 0x404a9474a34348b1e49d0799e4c3568ce689966d8f332cdb54946454f33ed014891b245014ec640995aab5ea61a023cdde6a9a26d9f709)))))
(b 127
(b 145
(b 176
(k 0x38c811ac7722cbb2a44c9123b8f254b942a532d52aa2891a3a87537cfb30cfd45d020eeb15549b17c9d1e4fd12d32a3)
(b 170
(k 0x10a9930ca91194dc74fd0e32f52b3112a4e95277)
(b 164
(k 0x4f51140d2346d131165e946a69aaaac642a5aa5183bc7cbd28d326fcc428d025d95226c952a4d5438a8bfcfd7d83ccbcfd22d134c53d2ed331d)
(k 0x38dda879e71906bc6d0f779da147554f4bd42cd57ec44fb))))
(b 153
(k 0x889d49d088a8c9b274eab532c9d9164e83cc452abb3ec4e9624547907998c6cbb22c214ee8d8f25d91709778773e4e53d51965858a551b1d49d2ec7913d7a9465ea128b3562299)
(b 113
(k 0x22d3281bf51737d1b3cc3550e34845bd501355331307fa2c7b8e9ea469be72b2cfb1337fa5675a167d8694ec8a9f2849ea993ee26ef)
(k 0x85a1b1335cff3d515464fd0cb21532799f613a428da9ec2cff3cc3ee3ed71fefd3aad4265965a9d6409e68f9ae7d91b3ad0b1318da0284bfc1ed0a6bbcddea9))))
(b 119
(b 153
(b 93
(k 0x20a7f0a74aa9272bbc135464e8fa2f93653c44cb13165840936228c96a8294e6b09b404860d68b7a8b629dba0fd88a628cd553b5188b465ca75)
(b 75
(b 101
(k 0x555471927b11524cb36d3115584a3a85a2a9e9ba72bbc254f67da9b01)
(k 0x25e7e902950a36d9ba8aa7a0f2f9729ea75a020f2ef405273fd230ef84a368abad2a910fd26c5b4a94e429224e909464f53e515445315183ca54a727602b5))
(k 0x692447913a8120282a1697a0e769ee8a9ea8181e5769525ca327440d0115d2a3f90a589ee88a46765104aa9d7611675a74a7488d6088a2c9a6925509274db54a1c409522071952485424b148996fb)))
(b 93
(b 146
(k 0x3fdde5ea1651917313d4fb0ef29dd65a87da2c5f29e9309)
(b 132
(k 0xeab535c34e50f3bfaca989d68b0f3445052c842c8277255092048b3a85389a7715d22a3)
(k 0x5abccf93bce52160ec8b2d4e5425e67d922232fb4244252a519ca8ea02f33bcbd053ac8f9fe84a16409762d4954150b2124abce22fd)))
(b 165
(k 0x3ad24b510b3b9cadb32cbb081519f272a2a80a1afd1092d48151a324293a4d8524ea4ea8c8b47522d7028e92912aadb2d49b84a3e65a02dd)
(b 147
(k 0x51b95013ba251148d0510a075519170975a441128545902bb10951a1a5e9ea80a7a23f096ea22a9)
(k 0xb52ec1097eb6cbb85a04a90876d9d66b952ef21a6e844c2cff54d2340d52429fa40857414eb46c245056b9166e8519dc8b4295b0b5a842eab094452f395054ed234f4f9465b675)))))
(b 115
(b 145
(b 167
(k 0xef133e44cc74fb0fb3a91a97a066f9ca20349475554cc2437c998094711)
(k 0x17a51c443ece52ee0a1e4df3ede7190d78ca2289877a14d7264fb8ebe41dc8d3ee3277a6213148c4dbe4ca17013747d8205e677c5d230915190280bee664c8a14061614691395bf09))
(k 0x8b3ac147091560aa110993889c05050ee29d491ddba0775ec9d3f1b50589c25d628531375013e4d744444d422dada869366bc25e691222082c05227b1bc674246b50837c25babb))
(b 147
(k 0x88c050d4244d4a74a93a4d8da258ce13acf48a843ccf5889226d87b33cfb24433e7adb80844cf5ca85053a033177a0add)
(k 0x1524a91a4e962ef2853b0ca4687ca2d174250a588f915f28c04f73fd2ae323a84bec1094ab8d0e7d8255371d40532fd))))))),
(b 111
(b 185
(b 124
(b 95
(k 0x1197dc546944c554441f27da0cf7208d229efb38a26a512620c389064ba65ea85a0f0f)
(b 107
(k 0x14b4188a16f704fca6328ebed3d41c27e7ab6a2af904cd5d1387a2ab6a0e29c3e8e231a7c73224971de32f506a9c4d21ca711861e1848d254a73944125cfa07d419c54b03)
(k 0x1879fa96a79f5115cc253575bd47289f6a51f6449661070f4c95e5591a4aa0a818ab9cc793dd031f681abce2cd)))
(b 100
(b 95
(k 0x8361d4b0837c9ea95c3c0ae831645312ce2a5)
(b 107
(k 0xf530a7c534151110da0ada72a252513b98a0aa4c1c90a0682a5276a62d5202297254a53f51d3b828399267a9f4a51a53f19)
(k 0x40ca37353c5514f2aa7e7d1f6ab9f272a9455df685a769fa534b079ab8aa025b5984553e8a220ced4442ae2d28bd456c0e1ea9)))
(b 130
(b 82
(k 0x1db31087a7deb213dd152aa7ac440832d819caa49da85a0eb9a6e7ba22e9)
(k 0x2ad1f424e53a5033b4fb12c3c8d24a858965154a53f2bcab3ec14252e982aa290a6288858bdd0f39495818a8a5487c44a17aa7c899ca819daad))
(b 154
(b 82
(k 0x11f43d3b7ac850140c80a066292e4fcc4243474d54182a4a80ba4425312b6ae27b31496069aa7695a2af9)
(k 0x89164a54f44a84391d12498fe274a52542ce2aa09eaa140ceeb71f29085ea488923a62818426cb05454f52a49d3ba7c2db0f40552748d252a06ad))
(k 0x12f417baa24f890c3d19455397a9da568505ea7dc84ed5247bcc42569f76c45070d)))))
(b 173
(b 97
(k 0x52edf6b55c9d8a7bed2b2253bb792b4ecaa1f72b5ed3b1217da4a8ea2a9ea0261dca94d2eae79094d2d634ecf21dce125c6796852e8efb848aba95dab1)
(b 81
(b 125
(k 0xe14aabca32ac9712b3292e5989555a52cb0ef2aca943c7d2186a894e14950fa5851954ab25d0f95a0683)
(k 0x495074f4ac5be96778aa52e7e81d0c950ef86a325294929d193950995a4a0b4a5a5d5c1074b3083ecfc552950f3be8643d12a9))
(b 65
(k 0x32c832b48934ad75f055749f6819f4146aeef1c50f0a18d2833debe0a73c8b696569122af3d2a4a73ddde2261f0b)
(b 73
(k 0x55c44ac51f2a50f1064a946558c3bed07224f21122a8faed43d633b1521f6a54fd154a50b4ecf22486aa0e7d147839ee8358a1f4b)
(k 0x10367d075bcad25489294242ef5395a72a4a4a967570a1934f2188ef44c2d5b52d6b3eccd)))))
(b 179
(b 177
(k 0x27a98c050332cd549519)
(b 193
(k 0x13309294e897ca5e20e0eaba0651222394a720d117ca5e1574bdca514cd1320dea819841851277a0e29c57cc2e54649544cd57aa7444dea449c26a9cacd)
(b 201
(k 0x1ea89284f928622cf53b429ddb072bce285154197194f47747d072050d7aa02989f272841a24673b5429d40c3e912095275aa3ba1af5394f9389c2cd)
(k 0x11f50a03133bcf954d4311f7c841c24f577aae0837cccd028095a50d2d03))))
(b 125
(k 0x297093dc1df09a5c4d1147d03083819f277a021f715404f93bce244cec729ea26f0932df6449f32b)
(b 107
(k 0x11341b5489906a12ddf6809ee65d2c3ee267b9420e34b83a033b444419ee44a022129f4b4cb232f73a6970b)
(k 0x8590283a59ee4494aad8fa819071aa539967aa56a53e44d4c280a2289a121ab095553d384cb85bbd3b33))))))
(b 114
(b 148
(b 125
(b 159
k0
(b 164
(k 0x9f2a499234a324446d2295a769512582a3e95a468ba1e2770f48c84c152a2132543d174ec6721506a1)
(k 0x25a8495274962eb2525895e4ed234351949542ed04fa1b6d49d49509068989195737a849984bec9d92a4893223e6f06f9da3e83414935096f01)))
(b 107
(k 0x3e44054b9683bc0525465298da4d093b41de022373784a32af10b425d67ca4a7693b87a2e282835b46f494954f636404ed254f9464fb109a5c960aa12024ed0b46d2976a5a8489f2453b7d96f13)
(b 101
(k 0x42c4a9067481db2552a0e969342446d2a85a064043940c6141d06af20e52ced8d92942c4a9d32382a844a9de1063924c6f215db13)
(k 0x52cad1850b40d013acef0a13495a308ea469124ac151b20e89889a071b48c93569f64c844df7094044ad127da2705107404fb508a4bee2657a7a81c6d4a91))))
(b 130
(b 125
(k 0x43d153d4ed04f9f5f6879db191dd034c4e912d509ea8fa0a41a627492a819df09)
(b 107
(k 0x76a7c19e8a2787da853e31c64771d6a89ea59a270920e84a0a94ba531)
(k 0x9290b4b44d3349d0b36d1b1073ee4e504e9829ee7aa44185da8d9eaad052a5d097691b7ba062131f525ea20eed425054a5d2a9)))
(b 88
(b 184
(k 0x82a85414c4af46c29527415426e90a57a445793212af919c9750b348a9d67d9da7a83ab747718d2e09e87d3f1b425f2b1)
(k 0x85294295228790aa124c36a2642a7aac88dba4f949ac4132ab819f646d097cb34dd))
(b 178
(b 76
(k 0x564509f67aacced11b8aa7ac0a7e7a95a76d047dd44227156056620d2f0eb41a84a52b4af44e821497a9decda8c24a0a2a10aeb80a1e84a06424a1295db31)
(k 0xa5424872845725c3350e7694a899df31))
k0))))
(b 120
(b 103
(b 173
(k 0x794653d16cd5494db1d20c23936cd2879df13102349aa4690b204a736cf2236419a43a50681234c2af077034d29d9574089b1e4611d45f1dc7d5489b3acf920ce913d7ca824bb94daa1)
(b 179
(b 83
(k 0x85c050313b8ca52ed4848109b509069094ef900e6569da85ca90a2669840cbd4ef5)
(k 0x97809ea559a48920d0b204f90f94d902418ce20ce53ba84236f53b857b9525355312d913404ed3e52536d42a9))
(k 0x1130a17a936919f25787ac4c0d2e580a852148caf3e53a81c6c85)))
(b 101
(k 0x3799ae522d0128cf529cd516c424f54c4ee47845d42f93d4406627744dcab72ac1b677c34ee20af7425aa53a0221a82b6dca7496eaf)
(b 125
(k 0x26c418819070d405194a9d2af28c8f2acb310d419361cb05599da7a9f2879564c49b1014aa127ab956ea1)
(k 0x20d0f254a72cc9b2dc6a8a64da4a539065b9e4ab82844b94a72ad0aa50419cad32047aa84f95b89b20d5e5594e9d))))
(b 110
(b 125
(b 91
(k 0x3d5313e50540ceb4448f384424b6759ea9f1097a996ab)
(k 0x27dee7a8eaa10f915190a1eb342542e524c0ecee4f90a54a6c8f20ce1077a6cf93e9c29932cab089208fa41a760de49b949b27ceb26483385425591e6d996b1))
(b 101
k0
(b 107
(k 0x8dbe6427a9dc5382af0d1463685c84f93b9c2cf2ac990ee70a4c909060753bc850520dca8a83bc348353a2220dc2a1)
(b 95
(k 0xee8329e430d3e47a906989f2e523c7cb843e4fb3d4ee56956cb)
(k 0x46c3d4f92d906658832bcd387a1255857c85113e4cb82ab45081de3667c84af2043fa85133ca120cb1de430529ce11ea7c9c21f2933ecaf65c6d0948a1e58d2d284912bd0952d0aa5)))))
(b 129
k0
(b 108
(b 125
(b 94
(b 95
(k 0x21a8abbcf732cdb43d1111f465ca1df3b98a1288c049e9ca6d8de40996f9)
(k 0x212ef1f27da0a849d6a14443949348880b3db64f996889de8d3dc0a31b82a7610982becf740d013e4e240cf7405096da22b1))
(b 124
(k 0x732653e46c6c6716c7b1fc871b4af224ab244932048b113456427ba2227b110777dc55f29d)
(b 130
(k 0x84beceb46c893bd0f414f704fc553b7d9ee889de87909284912be0a6d9f503)
(k 0xf71f648a3e82a8531424db3bc47dde7aa12919f27b88dac60a9584ed2301435134250f11b4d602db1193e9f284c1542e5))))
(k 0x16cad0ee5692705374f53e50f1ba56a747a91b13d7c9ca7a923214e4e94c4ee464e557838c85bab1))
(b 96
(b 185
(k 0xe53d420df27d9ca7a9a4729ee7d94a185ea8887dd1cf53dc29633035651134c4c0698cbddaa9ea3a7d9ca4a5194851130abc4452382837a22737c8f248df61c53d1a60621e711dc953ddeacd)
(k 0xea7d9114151340d9a057c862afb3ad0f3e696710fb6e9da3b60a7ca061bd1141d0357a44348f2a8838bdce53ed5e4e8af20ddb0b048d5efb8a9f242a066692344c66c45dadb))
(k 0x3d9c4592450b46c9b1364191e579d2438ae772360e2970718cabc7724485375aa2b912632069d922185ea6d86144cf53a5310cd7b90a419eb1107ac6d418cc84c6ab))))))))⟩,
⟨(b 113
(b 145
(b 147
(k 0x8bc05294651d41c52d1b80833c64889f33d3960aa118c8090610711424c654abc72a020a4b063701416522632984899cc6227d953265051b4fb1f2889329898e3afd)
(b 192
(b 165
(k 0x82b548333c7ca028490a1f26d509bb53)
(b 167
(k 0xed54d1105276a2241898a0f5331b8d13)
(k 0x1692da2ed520c46ea697a56a59da8ba1e99a22ef13d839baf3089aadaa419420f6d520dc615713414839e9caf927a1caa13762e20e50c14aba9e31a0f1b0c69ec3dc701)))
(b 167
(k 0x98a06a0a8e6d38ca9c442a71398a5e84a0a8715338cf99895384a5a8a842b8cd520d2d8898c08ed4e0303989e284820dc7314f62276a641aa6384ad2fb)
(b 197
(k 0x6f20c8ea626e98227b0120e22ab12f9ea3a88a02afa8ea981ed8301474dd71a1c2be533be22799ee7c98c27b05789ee80841c15091bc791a485405da0b3374b4f120c633553188c5c0a6328aa12fb)
(k 0x4c61ea91f31341c79a1289a0e7b96b2f13d42c0d05098d5d434dc8da6e97a1caa5583050e55be46715e7a0c7374bd0588b8c406e6879e678911a1a962def182c5c106f121cdafb)))))
(b 181
k0
(b 109
k0
(b 147
(b 173
(k 0x11b4a484cb45b4f4948c70d1f253c751107b7b8de43831a1d2a5385fc452b09ea73dc41419caaf23a8690e7c9825387cb3ca7306021f27b72a848c9065390edd)
(b 165
(k 0x10929c4ae1286a0cf73944b61280a3a94a1afd21486906dd08094f4b30522a1)
(k 0x2650b3d1a4868a4cce2287a12fd10d98a32dd079abc9a729ee15b1108898c9a539ca99131446028692d444e141a3a72965fa548616e9430b)))
(b 165
(k 0x1ee33a6c9129cef10b789521f27f16c85374c612b78afd0283)
(b 173
(k 0x41cccfd18c5b28483a365388318c9ae3)
(k 0xda319532f26610198a333323afd41c1ee1e2a60f296584a8d22cccca91e5077781fd32952ac9b194f70f54ccc63ca0ca728622e3043994f229d32548990e36590a63374871b478aa4a7419430b)))))))
(b 119
(b 145
(b 165
(k 0x123404fd41d0b20e7c87ea052d7897aa0a9315097aca8a7c83cb8e0a79a031905591353429e297a6a829c69582cd4c9bc14b338c475014b5fa71cad0309)
(b 173
(k 0x37cf73d2acd52f4475f2508f288bf44b63e85a1251a22f10a976a667e88cc2d014551d3c8305aa794046347652e3)
(b 101
(k 0x8da5e78bbd2b11578a5a77a12809db0b032bbe369782df018d9952f11b54ccb07948445295060278c6cf721e6620c7521c794a55385b8cdf)
(b 85
(k 0xf941ced3dd010853d9464d906569d40f6d560903290f13b9aa7e8f6809024da1c405fa40b7c08798c25ba7ca56859ee2670943de2256df3dd1106ecbe12809f217485888b2a0d4dfa63)
(b 77
(k 0x1fb2b3dc3e463e53013de364a509445fae30e3809e27e90b0b0f742d0a80a563bd0b3dc21c5320c5285abf0171ccc77a0e27b1138df26e931445ef23)
(k 0x8510119d0250a522193ae341d5f37c38d22509e6879be6ec8c37e363090a2130b4bd2210b77c6d4b43cf33e507918508feab18c8325c9d2147537e6669))))))
(b 153
(b 89
(k 0x993ecdd4cd033e511414830b2308ee538fe3a92a1f66721c8a405831b14e4c90654a0aed019e92ab309ca539070904199cb23ba741d52a3b8b24e94e1fd0679)
(b 93
(b 82
(k 0x404eb1b3f4406b70b094a2b31808b187a46237014a6162b69d84bbc8aa3294a130513a3a9522c880d6475355451194deb2f53194f11)
(b 124
(k 0x26a027a98cd53947e9563c90e1fcf63ba54405a26e8fe0c6613749a9b)
(k 0x254631a24a9ea539d4d512c18d0a12afd344f6438d5539640e57d99cfe1ca4a904a7164eb051a246c794aa160ce772693a2c8c11e4771654eef)))
(k 0xd54147f3ec4b0ea659364cc7556c7b4152a12e24f0946d334a9d4612747721cb21450b1644e8223aa22ad9f665105354b288a16979f63fa564e9e506a9)))
(b 161
(b 93
(b 167
(k 0x80a2a8eb2ca72543b882419424495a4a8b31f063a492f4aa164354f11)
(b 97
(k 0x29c72a22a4a0a869ba5e99cad)
(k 0x898da1e7da46112ef29c910ee44a0cad97a0a511113f90a6e895224a720cdd919f615b09444fb97c7c869068d94e434a76ea12df08c9dc82538d73c4dd525128495b0b)))
(k 0xef54d113dc9142d051056b8d309083435056bbb42ca567d91225aa67b842bec891252221ca72247f82a84ad))
(k 0x11b4251542c32cf940a0a20a6542cd18da12488accb4f94143de2a8593286c6c82c2506f108178b743d860aac77489024b8963f9360ee971e47f244672acc18297aa1))))
(b 127
(b 145
(b 167
(b 93
(k 0x772244d165530770c8378daa69d031cbec67d8b259a1454d023b8c64bd1f4f5371dcea13c63374778d8aaa047b0971baa66328c8798984282e38da22899f679)
(k 0x2671d4ad0f455113cd1b4c5130859d4fb42a3626309444fb71a2425df6598ea8da22af8ba22a849d51113757d1f3aca5c679))
(b 161
(k 0xf3230d476a126b9e3173ed0f20289a1e84889c262e7da14dd)
(b 179
(k 0x45c7c9da8b9e291a14b11e27c9da8d96281a644adf28b898c2de280a2644d2f3c5daa9)
(b 185
(b 101
(k 0x44cef4a4df3b50b4047c9ae6ea651710b4c95697a2ef1)
(k 0x80b8d5316471912206e33c4dd4ca7410e774042ae1294a1680a2e5940dc62e82696c6716440cfe809dc4f305329106ebc61222e4ccd6068083750f09264418ea438c7033b5174a44f53294c05c679))
(k 0x1133ec2a731444b3354df849da0c69d425114ad237c845dc69d1e4754c54747cef37cdd2c602204a97dccd03)))))
(b 153
(b 89
(b 185
(k 0x13a595ecc110e6e9823d8ee3aa240ae0284a3e8185960a641d52a3b9062c90e7905bd2a659469a949ba3b87740ccb4c8136de594bd292055713)
(k 0xc20b23ba053a3accc89212859e276a3e449ee424348ee6ea7495356272710999a165bced426267ba463c8693a90921cab3dd12f3))
(b 85
(b 167
(k 0x70c05154242ce128ea6294c7c20e5260abe5590e1558ecdc46d6fb490f313dcc711)
(k 0x10b20285a3e77cccf73ec426267ba027d9db270635463e559ba5b894c047b544fb58c6c1e6de859da84a4e263112529ba9f1b3dc754ad2349c426260c67f85c7caa212632aced3ed0af3))
(b 93
(k 0x65984b1a3e18c8347d0999a74fb3bc318ab0fe8312cc13753a77c6c46e6285a3a94a121d5372746146c8323a60cf40635a9d6aa418b23090ea1cc622fd)
(k 0x3ec3f842c24813b5014dcea7dbcc9d0cb2dcc67d897c251d4c50b4a40f3374c4c7113abf4304ea79a3e2c8b73eca7164319d4f20758898c773ed3b1b))))
(b 161
(k 0x2ad231eeb8a12949daa3a14fb1e431a7a309f63ba36a5a266bc5c195ae3d8c23488744e563b9f67886a236f137dee0836bafcb7374793ec49d231b8b89120c55424b71e50aa9)
(b 89
k0
(b 109
(b 177
(k 0x424ed25a84a66768f18d9f6a91d48793231a361ef1b3b4ea7dac40994195c613b8a234846e22f131a741dd3a304774c5111fcea7d8854445540840adce132d290429647531c44c2fd)
(k 0x429fb4b08f8c5e22d830a65fb1b))
(k 0x21de32d4255b2270b1852b15732e2677a3e55c813bd5349de31b))))))
(b 145
(b 167
(k 0xea948d3050df828d2613dc9d131b1a0a10eb742c774bca330a643ed0b2b4ea958fb42d32889ee79)
(b 173
(b 77
(k 0xb6f135d291d420cea7d8c6690f18ba529506378b2c8ba467da52dd)
(k 0x6ea850f06918d5e6e8ea12e7b2048f254dd1a5426d1da2170f3a9ee6e86d3b68ea9029a84d7969964a837ca6a1768f128612254e50d283424a3578f1425ba91))
(k 0x216c3c5c5d3e4fb3dc2ca023c9f27b9f69d1321e30b265030954156d52468a27bc3ca1109488da1f71754a1e5095a0c3092a4914c9ee254ad14265aa26ec5d2b3dcf2f3)))
(k 0x72c144944cf710557aa49910948a22a895a6e9f61fadd44ccb35c77285325791220cd742420c927babd5154bcc9d))))),
(b 130
(b 108
(b 176
(b 145
(k 0x494a13b8a66f1325190a05b4c9227727dde7ed44a91deab)
(b 89
(k 0x4f85b284851347127e92fb3a4ab394ed03ba4737395493eea226e7d52d318a9562fe2675bbc89a3e48d2b44c1de262fbae92559caf5)
(b 159
(k 0xb120a247d3955b52c93a46898b923499526367107d9b9362f91589956728379f4ab16e9281)
(k 0x6750bcceb4ad032be3ea4a87a469ba63111155895e36952559724c8a928c4b3e8cf050f346837bed053ccfa4d895bed253f50544c89bd5429f))))
(b 180
(k 0xfa8d93651bdd313bced13740bf50f40d053d48d97e3ea5681942e915125d0579b743d8db3dd054552b3d4f33e8a49cd422c533235369f)
(b 184
(k 0x11b48becdb15e7b9f6339db0543d033d5312760af3ec55f676a1e142fb7aa069f)
(k 0x11540c9a9fab0a9207f9aa65de759da81c351f244f73ed053d4434454fafb52ceb43ce924687bd5034f84da2a57a569fa2642aaefb4889dbf5b612eaf3a4ab4560b21))))
(b 111
(b 96
(b 82
(k 0x23284a37473cd154c44ee2a849de7b8717d9e6932be8cbd44652b52d3744e423a66303042692414553140e368985960aed3de5623e431e50918ca4c54854c5e711)
(k 0x4ecf2fd3bc3bcf2f31ee89a1ef54143ece27b8ba588a2ac80f9c526414f74ae22485114ed0f7a9f50308198c875591a4983cbcd1b1dd2121dea95))
(b 102
(k 0x10f2124acf74147121e34bce226723e82a44779d240a5679a62893ec849033d642aca4aa4a2a989e6439092450f3bd3174877c248dbdd3140cfd4ec2933d46732b28c698bce2283)
(b 98
(k 0x3ecef08f053cd031fa7b9e64ac448aa12ac9153f5053dc2bc0d2921e4220503424914a4ef74874bdcfd2aa8aacaf340e2283)
(k 0x43aa44255287a06989fa8a9ea833cc95081498d63b91a3e92a4f4f510f1133887424772348abec3de23054883ee12a0b846740c87081c150fa2ab284c85291151f8c643c4506af))))
(b 114
(b 176
(b 76
(k 0x106952347a8de91039419227a93ea90a8bbd058dac48a90552525378ba96a6a499454d52d50531419d2525eaa1)
(k 0x206835595e4f9eaa899c1269f948af2448f24cb114d495429b9229f274ef37891c1450a4a95bec29b238fbccef41b848292250a56e9))
(k 0x1da7dd84971618792ef53f413f2982850bcd05869de7bb850313527ceb869da435353b52b48dfa8f92277cc427d054564676a1e8190527c9340d157d9eb1910343e4ae9))
(b 115
(k 0x4392e48c14489ee7e8a12448748c97829e6779053dcfd88a8c1d6127e89092e812846f828509e7234dcef1a53b8890922a37becf544522af)
(b 107
(b 123
(k 0x9bc24fd44d1b3a4eb08f26c7b224992ac9384bbced3d4f7084a0d0311093508de74a220af90a0c974095705)
(k 0x888de9b26497204445ee419324d8f610a7641470a223ee428aa62834dd0207daabf52343cef6d884a0afb3b4f53f5429f))
(k 0x3ed23194249911d7b9e71121c4c61246c9111c8190a923cc31bdd034cd313f622833a44c50e748da1e7093d44ade682c44eb3a4cea1))))))
(b 115
(b 94
(b 108
(b 145
(k 0xa8c253d4441173b926a288a66bca424bc34799da7ca0319)
(b 89
(k 0x6bc34f74f519394226ef98a32424f9404a33747b2f8df6d133809d67c9ee51)
(k 0x11398a32928ef46bcc1d6465b8ee11a6d125918aa7782a8422d119991a3b9f2415313e51177872c24435fa80a128acc56e81)))
(b 126
(k 0x3f50507582a22a1264ef1447ea523792e3ba4225c7720e1a415113f43abdc957087725d113e632a3)
(b 132
(b 110
(k 0x9b88124d0321e63094453d4741e6871d5053acf73f47213a060c7092bc5b2545f1cc8314c8740c34f9)
(k 0x1377e9eedb4453b3bc13f84a44ef7da0676a22799f21d40bf4d3a8da32a047b08b92a460a212f340db6a9072907231bd1a3d831a45264150d4a5193dd113840bc5f86c2488a0b1d1ed02af))
(b 129
(k 0x40a12f344d15222f7494ed464e53ac444e1409314256e379430108ea2a89a47315b8de9485f4c53d49622fd)
(k 0xf6391d5523c95e3794646bcc77a223a88e4392e709fa7c8b222ae1474f9404e54f483485111bd6e810772a8b20ee551660a7c9fa9b8cea110d84a027ba32729f2889da0d721444f95b60a91)))))
(b 148
(b 110
(k 0x49bce7b1107592b2d6b97aa8c243ce6e4a9d648a4677c344ed377e9094dca31e5e6489de7589524ca3245ef15)
(b 98
(k 0x1bddf093f43cdef114acf919e798bd23475509325c8470a1479f6a5b3c7b25c992e4e24a84fe2acf1bd2305)
(k 0x105037c25f68ba567b9e67e837926588ca4baa47d91e848be4a8caa6a860abd444245f679a7675a2a49d17445153ecf7779fa2225f4ecf70718682fcf51d49b5ca121a8c9eebd2560aaf)))
(b 154
(b 173
(k 0x2049149490a4aad9b74f2840df214555e7c96f3d4ec4855eb5942929f284a240d3034855e4b99e12e48d2cdb2856719)
(k 0x455fa86a072313b8aa5a7796efb27e8aa5a419fa485314f56e8490977c4c8aa0684a029e9de8c9f2db))
(b 178
(b 76
(b 108
(k 0xef2bd2b28d3b25682a2aa0abea12743993a7e91a7791657a4251b6c27715a49b6504fb40d3b1f675c54f513b75cae7291)
(b 132
(k 0x75c254281254fd2e48d24497)
(k 0x813d424695ade126dd448325c31a067b9de4adea809d60fc4b4bc841159aa857a454f348d6e95a07310f5318961990941891254a15b9b6679624c8a920c9525cdb264809e6849fa82a852d2c57b41)))
(b 108
k0
(b 88
(k 0x20c6309ccf4c420c6357a425199e20e628704898d4194a629091a4c902970653191a8e99ed7)
(k 0x3be6b315245f15c2632b4c8a67592250add1922c213192b90ea317220695c251918dae5ea22af256909d68c935989ae97))))
(k 0x829f241a84db25c4862a84a0a1ddf2a304725cea6d9f26b8af25cd733e0a103988769dd0925e8220b097caf4416427a8f388a127ca8cd70096495e9ea409de824b8eb424f36b9a688abd07192dcb3)))))
(b 111
k0
(b 97
(b 148
(b 114
(b 173
(k 0x4241690647ca4495f64a99427e7a949623aa96618fa4a50923cde0deeb254cf174c341d34a08f791a2e7588d0a5139d86f48d2a91)
(b 176
(k 0x48e3e2ea6a5b96c4fca492a3e89a2e94a6a6f4b4648f33ed132c8f352c4b4281ca349395891c7cfb4a5354b4de83)
(b 170
(k 0x25f1345d0f46c898de8ba1e7dcb4524959aa624fa1f1f01ca550623e6f4d69a2551345d233b)
(k 0x246b727d5725d2913587a731f54427d1349636fb095adc27c83b6a833b86bf4e908dc7c98ac69f19cb787be4f7))))
(k 0x7db3d068880aa8351b3e0a4944ec8a87a0cf74fac475848d030d24de644df6889117b87ecf52109523ca62fa5a1fa771fceb3ccf941c5423d2a41c359e8080f92639c4c80bdc478e6954fadcd3))
(b 154
(k 0x4258afd4649b2a4af4049ea3212189a1f3b80a4a97a4686a1282accc3)
(b 94
(k 0x51a64c33dd1d3b4c510ea098a57a425884ca82f309f88bf4f759a530d1012c5f26295e1e70d4244cbe446c056719)
(k 0x1057caf44c57a579865896620c6b91a10d214fadcc30fd3991e7baf4ed10a7ea12829ee76a02b33bc344184297a5790661c35014248f7996220abd2acb37c82bd665ec34ab45501445ef19))))
(b 108
(b 184
(k 0x1e6993b482a1af71aea88b6f90733bc04ab)
(k 0x10f2042770f7ec85052a30913f88a064ca0a79a827b9da2648127df32511a2c87640ab22793e0779e92efd404ef35e420ee9916c9bafe238fa8bd445f849570d))
(k 0xd7484e50f33dc93193b4a9082a462223a80be46725e32c326433911465214f90eb108146c5f6b8877284aa04e5909f2b7))))))⟩⟩,
⟨⟨(b 129
(b 110
(b 100
(k 0x9893b0f10d399ea83bf49139c13242bf4eb125024895ef32624e810b4798c3523445fa4451d4251921aeb79a2a79)
(b 94
(b 161
(k 0xa6c251d3c41dcf257a13190af40a2233932528de2767590d0e2463d14d114c491bacf30d)
(k 0xf1031c261a499067b896c2541535154851d0da3090a4c99b317ea1c9139d191f67f93a3fdce839d6031a1e7f0d16a439062981a90a1fa04992fcc5fa79))
(k 0x1223ca9421e5f43a74a10794395e4895a3b9424e815e755a5e64f17477514333ecf74c50f8c9d27ca0d15084a1cbe299068392d45507086a74be96a62877e9f21324ea1e1e20ca524de6f1)))
(b 100
(b 89
(k 0x205153ed134350b0953ee4e1dd337a9e23bcfb61c244661627e81154af86875a04f545d353be1209b3cc8c9944e22f3)
(b 103
(k 0x10291c3c394c2438ee34932fd069264eec3)
(b 159
(k 0x3ae0e42a2b0f03d92685266127aa2ac33941ce128a9ca579ea88916f3)
(b 180
(k 0x12343cc33c49d09da667548cf222c7983a2a61bf45a839c348b24d2f3d44c5fadd3c86ea6d073846b5541cea30d3d4b21030d3d506f3)
(k 0x8543cf13ec30ceb42a0e22c9b3acf2fd1fe87827e7940c351742c8b43d07799864ea420779a84acf33113d0261c34f57e8c339d313950d3ec2658643898a05073cbf65a83)))))
(b 104
(b 148
(k 0x10235c34556223fd153ee5a4ecef4461a6308ebde22779227d82fc75e693)
(b 94
(k 0x41c445d2b49109ec45ee6ea12839f656a5b1906f77a46888d61ef234b4ad3bd030d)
(k 0x1fb25244f33bc18d224a876278862d95a43c3421d5a1e73913c4a5e67d9fadd4861a0ff91b9c73c1c116eb23676a281e52646cec8b6ea167ba1ef33ee3283)))
(b 94
(b 103
(k 0x49c1c81214cd3dc910cd4393221eeb41902475eec33944364a8ea2285a2a838d67ba261028b265cafd)
(k 0x408cc78845a0c797e9ce89887a5c6f3fc853356a7dcb4408da308b63a885bc4de2384ab0cf71e4e73f4ce3ccfd20d2142d6b11244ef))
(k 0x2052d4b93a116fd52a0cef0833952e43ab41e7111dc8f25ae54354a7796ac1)))))
(b 125
(b 94
(b 81
(b 159
(k 0x44de682dbc1e56f5b2627bcccf92344860a86b94eb)
(b 110
(k 0x3ec3f676759e60a77b7d9ee79264132fd40cc695043869d687a3a87)
(k 0xfd72986fb32511145294b4729d62b7213aca11960a7ba1e79a227521c9948c8ca125490e5098687a2213b89bf50f425113cc67987053dd6a831057c8319e4758193210d9dcfd052bdf67b9d691)))
(b 93
(k 0x7ec8d5a610e5829de0eeb37da44829f27da849522682841254795b942f3222439524191e458ce3796630c79284b10ce3c922b31bcee0dea9728424725f2a4b14a91103b3c922459928bab59eff)
(b 87
(k 0x2d416b2318d31489e48720c16a918188b829de7eb3c48a0a50b94950795b95e599f6829ca2cddef3)
(b 123
(k 0xcf3a9524390a4a96a5bbfc2227b1bc755489e9bd6a59bcc1e62282a5a5692e578ce45a84246b517cdd3c83cad59e499061d52a19c6f1055798d3122dca91)
(k 0x56bfce53dccf0329dead2ccfb2a4b520c957f856b94f7134831ac95488c26920a778adc550910d67a628e9ca8a9f284c0d117f94279830e4a72a4c799cab32d42165a829e658b3df675)))))
(b 110
(b 148
(k 0x1cd325f07da861a398c6770c6569529e92a39a1caf13d3b843b250f48519455173ecbe93)
(b 160
(k 0x2a4c656aaa98a1d3d1cc531ea5692a50a7a246a12e48d2561a399dc3acad438814a9421330d67887a65e683)
(k 0x44c5d2447933c8d3f4f31154091aa114295099799424a95e05f9f9e7091333133d0e09e991dc3c95e75bcc264f296b3e3283)))
(b 160
k0
(b 104
(b 154
(k 0x414245fe77a26798a3c74ef23ae91f721829953b090bbd1d829fe8910548a265ca1e7e9420c7153a5fe46ab427705819e628f054edf719)
(k 0x11af382a4c4088aa05033cd2331c349184fe928756418e76f386a22103231d4b925632830455ff6d4444a90f0d1acc620a7117c6b23af325526e1))
(k 0x1de7727483284126e12fa4a7b903464912e4fd41887c0c992e4fd72ab42446b56942399de7993a23297244ef3ccff274a11167f926ad72a22b3)))))
(b 109
(b 119
(b 93
(k 0x414e67718c7b1d41022c9ce227d88182885bb46f48a6c414eb53888ceceb3ecf34153683)
(k 0x1ec69105418f33ed11244276593c8ed426167ec14854da0420d4e52cff09196a0afb41d0f3b4fd444f30852065a20519424f1494913ae0a88c2d3675))
(b 173
(b 89
(k 0x41c64793c42055ee549418dca5099e0da8d0f4452cc7507e3aa04f29b)
(k 0x728c2af14241902a92dc5b92e1428329ce557bcccf0814b93b1ec7509d9647e749213aa053652857a04970228eb3b48c1a2687a9b2e54279))
(b 161
(k 0x284af4e4f14a4974c47f8af08ba6cf21366357cee1a76a45133f509039906852454e5992e09140cec1e4af9d9d4dd2653711232469d61d68184a2245c205373b3ecf213b4dcc5fab7)
(k 0xeaff4d91e4b94e48cb41e5f6b755d1121aa59f609530c34fb48d139da2214f072dc9b395fefd))))
(b 157
(b 119
(b 93
(k 0x244c125cef0d38448d22829de4aa6c2b4f14650d28536830913ee1290a4e768ea799fa87a0a0ee9312d2e99e831ce1621a85c25dea7)
(k 0x82a16752b41753612d539d491414c581a46a92cc892840913ac254e59a76fb0935390d424ff54a4244966ef))
(k 0x5b9fefd0f305091c255f3d4a75bbcc10d79ced0641d4b39cf329cff8290aa110340a0e21aad41cb748c957f9de09353a1c7982829e470d10dafc15133d5e6a9))
(b 161
(b 101
(b 123
(k 0x14e9322c8312a418a6107314ce1253adc72a268483cc5d153fcb9c9d2b44d0986bbc41afa729e253c140be914d91926d065c829c749320d4f11)
(k 0x14e85c44424ea4ca1e52c14869da4188649916849c2ef))
(b 93
(k 0x13141a6c97394779ca8c92ab323cf1384b90aa418e60ee7320d860f5226e8f2a70be4d94e4184d9e4a720d2ab7)
(k 0x11721e4628a122326b4bd2b49df6c942c8695e338ea839873b053ced1364a5e468793753b13653907238ba163a9731114e3ec1e61a7294d29464106a548e32dd0f7394f24590653ced9285c14b7)))
(b 165
(b 97
(k 0x152c31d52739d3b072d252d939869119c394ada4f2352d523599e24686a6d49465074dcf1394f273829d26419a49b1ec992058670c14b7)
(k 0x49cca911e523133969deff02f8ee60c94ea2454e264dd41a92709ca42cff4adde1254dc2d2b13392a1662a060ac3))
(b 119
(k 0xe50a751d339690214e72cb61670a92752451148c3154e49902ef41424d4e0f291ab47520c1ebbc6f415114d9c299)
(k 0x9b29c9994e9389e82a4b0720c4b54e9e8833be1a870911e8a2212ef444b79994241a54579f22be0a539de41916e5)))))))),
(b 124
(b 125
(b 94
(k 0x4990aef2447ca068093ee33ecdf036bb49e7e9f633926253013f4279fb1119cc6990e34c9f27b9be0fc4d14c7104f9898e0679915265f681)
(b 82
(k 0x10119440480a631148d15bb8e340c65a58a6206b5a663f3d3ec630444c67da64821034e90515445032b1de7d9c6eb048c05c63dd2b2653b3fceb296e381840932718ba9f22df719)
(k 0x11b22cfb25c25e3281214779c61c68b48cdf12d8ca4298a4a0eb3f38c999ec0c9a1328b8f88e94c993acc67106195a3691895a648118e06328f946c0c68195c4521465c695)))
(b 153
(b 93
(k 0x475110c641be41d65a88a06858c301484fb12f49863444a53a888a6c8b309f6fd031c0cc27d90140d113ecea26c9520c5929d4b1b)
(k 0x11b0f33e4f74ccd28da463d50b40dd6911ea81a227b8a50938cac270a9242d299898e02d93ec3e8219069f18c18cfb8ca2ceab5))
(b 90
(k 0x42cdb09181a167d880a7502d910f389fa8d9f6539064a9fe990e2778ca408997f9b67982963645a5a7120483859f6a9)
(k 0x256fb204912942049985a66919b6758b57f9f279a148d9d66d8f57d9e612145a0c9d29c5318e16f10456469975a16529b6fd))))
(b 82
(b 153
(b 180
(b 194
(k 0x3f5550c77eb22239ef253c4631bb194042950e19aff42cf73f4ce4f96a424fd6b80fd1669164b51b54f31)
(b 90
(k 0x265813749e932809b331424a7)
(b 64
(k 0x466033152545554f10f1a2aaad5384408b25a8d24c8eb3d)
(k 0x1556aa653d27a98b34e136509067265aa7a867634d73ccfd4dd21294873667a80836c045953819e8ad5375013843749f34a626c93243cf45795))))
(b 176
(k 0xa8bc529485553fd2b14e264591a49318e4ca9c58b35df314944f9e27090e27c4753d2492a32439a1484a6a1c9f98a9221cf12167dc65ae2946514c4f2645d1847525eff13a7d8ea309554f2d)
(b 184
(k 0x3e50136cfb385314850b35d0316a7b834d2e064c99a1598ac84e17d9af3b081bfe6218eeb2d49922afb53881cfdaf2d)
(k 0x1313e429cf181c84ed5252b49d2949429e030b3d4fb48cff24229c81b84fb4f9ba319e213e991d65a9b266d2c13371564ce630c62ca944e8d26696a9794a4cb1e6315))))
(b 165
(b 148
(k 0x27643011beac8c28194a779030d514409de429428194b09)
(b 184
(k 0x4ca9c0691f97455539f252a8493334810578d93a5da5a23a1209aa12ec992747504ebdd9a1ba053f2123640a1281926126992a55340cb52165ad7)
(k 0x29cd796c24f91f2256db849ee9692d47d4945642d540484a829790e66831cbb096b831cea45a924717c4f98e50a9e430d121969d6f1)))
(b 93
(b 157
(k 0x2126149cc54946457084965baa71fae113a2b8c27a927210ff42d26d7)
(b 169
(k 0x424a731d490dc573e40c26798a327c8aea494e849aa1534365ee763c444453663a32d7)
(b 177
(k 0xfd14931aca9e9ab1140419dfa7794b313c4d7)
(k 0x912847c8f53e5aa6b881be4f58ca1aa4c6c4460684a4218d317c8ae6bcac86a0270a127894e7ab64115de7c9fa668269ea7ca964622291a36451d49381b1cbb))))
(b 99
(k 0x4ebdc7163c8c1e67b9fb2350d8e0670fd4db61a9f269057498fe1aaa433a1a9094e92946a483f8af3d21ca778881bc5c2d9)
(b 81
(k 0x5931cbb184f935c1550e909f26baa4e1216b50f18593a3a926d91f2174a97988ca57117b891ac52f4cd0f778f13dd11464d913186a7688a332b3e606cd)
(b 147
(k 0x1b522eb164db284451d49d08a174f7404f53e54234845c6522cd111799b6a9)
(b 159
(k 0xc6d925440dd6498f740cd24aa44b11d4388f740c40e1a429751f48b346e9e2349ae70926a9)
(k 0x27cf51bca7274b12a66382b9627166a1646db24aca901abad22588e254b349f4450b2d44c4c6d90cd38a56c73497703))))))))
(b 100
(b 93
(b 96
(k 0xbb7a9ec5d9fc911f45d3545701dc55c6a4a627ea127ca1a670393fcb28186a5d8f5405c673)
(k 0x1c67b24c7d1fc186626aa1a8da3e63825536e331e22671be368fa529c625eff42ceb42a4412a614cd1b7580ecb69b1644f0bc6eb54e1718498765f1fc5713c13c5b498fe4d1658e75))
(b 89
(b 153
(k 0x4443a6ccac9b2d44aa124583aad4da1d5431a53380c6429b84d512d4565291a428592d819ae8d87ac9cff175033be12eb)
(k 0x3acd26cc0c3acba6c92621323364eb34bbc10baba365d215d66db7c48cf7638b22068b6c90aa5))
(b 109
(k 0x73718b27d2144d8e62990a40ce34451675)
(b 97
(k 0x2146979c8c4ce22e33fd0b13ed90ba6d81f5c23d90e5d3d53e49a02fb)
(k 0x13f6336cf30444eae336d1f4a9840ea592c4611b5c6348933bc6707514d1669084b8d114345d459654ac703e9a5c66f9de36c5937ceb0b2ef07aa7c8b3be5efb3650abb)))))
(b 94
(b 75
(b 93
(k 0xba7316c639fa4089a7f424ed2443107c6d05e6f1842626d3a65a9086e8f9f2609c20c693cc5194f50d8897c48882af98e7d841309f21da8acc5190c7113ecf9385c667)
(b 109
(k 0x6d06d819fa7f214fb3846f04c5c67b218c62d8e61a9229f)
(b 133
(k 0x7384b8c7792e869c2633ec9f1033890a799f681)
(k 0x38c8106430962206d72144c5fee3489deeb04ee06911467ea992a4090a7d8b0c452140d014249d9f688c6440e5a80a124053e1ec7119c85246233171b34e1))))
(b 159
(b 125
(k 0x489331120521474f90da548e222819d0ae31fd32296f7244992150331)
(k 0x4098662d905e3f8811fd26529c2a93547183749b1106742a36e33a4f998a42869ae70881bfceb097bfd1b40e62e3309f699))
(b 145
(k 0x3e4e33f50b48cd9294206527c9c60cf418ca02fb)
(b 96
(k 0x10a99204a90a9285f61c6b52a5026c92210c214e335c8673974f91bc6d19d327f0da7183690a631fc5b1cd32378aa0f66d1cd02cd)
(k 0x52b651133440cf9669b2638fd0bb1c5fa931f47f0ff42a32dd434d53e6229909dbac5d205be6ca46708a2335033845d2d5c61037190a6106713d25609d2378be6ba4ccd1fd3291)))))
(b 130
(b 97
(k 0x1f6528fedb244df1b4e938415516428da3f8fb71a7c992464c9c699a3e85885114df39df667)
(k 0x85c453b38cfd36cf30993aa42439c29dc0c296468d9d666962ef0eb4c976549b60ea993f4db245c60e34fa64bb7d9f440e22759de799b640c01bcfceb6166a064ca36779e7112451971a3e5295295))
(b 148
(k 0x7dc3486851a7ae348cdf2cc4453088c05c69193d47d3b819be91040a74a92451b364f33e92a50a7c36606638fe86bbc1230375a367e9f6799113ed6a3f509088a651b244770128cfb14dc675)
(b 58
(k 0xd931c7d81cb51f3eca142c25e657da16db11b1232384a1a4aa2a85a7a7ca1eef)
(k 0x7ab8d0b47c31e064aa5e858ca9136cfb13f81a462d616869f62d4eb222849f685b1d32750555492a3a902868caef))))))))⟩,
⟨(b 113
(b 165
(b 147
(k 0x1c26b3bc2253ea0a124394b4053740d0b709f2830838a9124cb2c8c80ab1b1a693194f9121ff156596e7081a6ae9f32e96435dea7)
(k 0xf158bbc8c8d64f9266aa9c15e42789f26a879214ff154195fe9f1ad4e74a0c4394e4c926609620caf74fb2c19641a074b54942121959f283285192253ee5))
(b 181
(b 182
(b 85
(k 0x932ac21d569da0c1ae929f2cca7087419e24094e4aadc7e8d64086b7a962cb2de18d623c90a4aa5e2561eef)
(k 0x16e55b84bd264952cc9f09549b2c509564396e549962f5324a8f24641e49a2ab853e8325a0a7195ba76659de3588ea4d011427ba0dc27f81e52641bbcff19daaa7))
(b 91
(k 0x7aa9c27ef508a6687cbcfd0b724c83658ca29a1a359653d54e78877a9cb36ac6c53a22659065b9ea319845b93e599c63f55f43cef2ce620b4f50f4412467e89)
(b 84
(k 0x9305bd0d5770a0d2f19486a9ca111b3f54e87b5420d117e9113e50958a16a3899dbd1b7b89387a5e890539e47d12a7aab9118d898a0d654f4f751c539966abd5133f)
(k 0x142932dc23a7c24d627ba0697a9c065999aa3f53880d1d0338d3d24d3e83))))
(b 185
(b 85
(k 0x2c53b04ac067e9799258cdc41053c45c67d060a4d626492a9137c2df09589ee8683cac67e9793f4a9ca6fbbd0f)
(b 93
(k 0xd6b365a54a10f97f8fe5e8c26a9268331c3f53f37d193d5157fa9e22b116a89f9958ea7)
(b 101
(k 0x126cb27cef0a76f90e079329be390a732d26817fa0c7d)
(k 0xc71747f8ca8743c53b7c9aa32539aa95065a556650906404e53f4f53dcc740cef4353e4dcc752d7354c465026aac6c1ae63e6a6ff0d57fbbd4e79))))
(b 169
(b 205
(k 0x4c44f906848d254a5a6093248b944f9268c93235880acc994ab2c10e7d88922d511988a5a8ea4a80a526a8b0c4525464d58aa120830e4f24392a549332b1068aa0234b1d1935662a7)
(k 0x9f853cc50f454c73553272a323bd0f42d5229d155fc86cfc53b7d1999d5c5387ea7ea74ccdf464f24895650854dfaa7465332ccd518e419ab3f4c83ca9c87355532f))
(b 177
(b 85
(k 0x54dfa2d3dc99c3d2f2343d1743be66428913bdee978ba0bb631ae1f150ef2c6964761ee50ef7ba1edf)
(k 0x9908798506e13bcc73543f65e2aea9b1b2643d7f55d2f21666264691c413e2534a1e489ae8715041c3cef54932e50386034326506509dedf))
(k 0xaa4acfcf3432c4f72241439bc46622662a7292a1060ccc4411f41f54f15474e552d0944bf4ef0539644fc4a7d27ccb3945552c91a19df03))))))
(b 153
(b 167
(b 77
(b 124
(k 0x29e892551d080ca4832d53d98c44ff)
(b 154
(k 0x4849529493304b5264b325c46d6a44aa6929f68fa3a81a129f)
(k 0x28c2d47e43a0c6727c165128f8ea252934f888c951f46d2b41cc42529f4ed633ee2a57d154fd5b58d1b0a327e6e52d0cff88b54b723e09f9da965aa5252a83438a851ad4455314f94737889f6e1)))
(k 0x1c3113ed4661394b1115539f6588cb29cff30a641c27551996b5041c453f2556242892a9cb53ecd58a8a7c2d1f18447d6e65ac5294edca89))
(b 107
(b 85
(k 0x11f14d8fa163e52d8a9f67bccce52227b891898d66592a72cfc1f5e2a6877c250b32e628ca0214eef4653d8a8b342cf73e5013ec9120ccb25dcb1b)
(b 77
(k 0x53bfea73f070a46061d4a73bd1345d1f2ccf79fd0cfb0937094628d066e892bfc83538f96592b331434894289841a4632a794f1b)
(k 0x709428746ccb29ca308350bece510643926359964aa7e28ce52551932e367f9f699)))
(k 0x2ac572dc77444971e42ba8cb99069eaae3e5114f62a233094453d9fbc42df014fd2a5a90e7bb2c156264c9924aa7e3cb545fd3f28c9747cf7a1881cf519224a35a932e5)))
(b 121
(b 185
(b 77
(k 0x2c415c7748aa64c840ac5de1ee574445d2655341a8c356629fa324c8ee207432655372a7c9da6e4c899933317f9537796aa7)
(k 0x22b3b40cfb394a51420c2b5124a151912e7106408d627c6b8ae418fa43a8cab24df61c820d4e9fa1d12b126422556728ee1ea81b956a4c8f11034453123a1a418c2b535435a654691))
(b 155
(k 0x4343f4922a9220ef1921cb713208386d4c993ca9cb52adff313ec4c5210ee909230b3e53ee51112456a14e83474f908353933117f82ac650d3fdf6a3)
(k 0x4fcfd0b454a307953a16559473310951bec4bcd588a1a8a9ca4c84cb94a32c61621a8356c2532d53c540929f42b95f6fd)))
(b 165
(b 101
(b 185
(b 154
(k 0x1574b52b47c552d4593fc3d0fe9ca5290a7c8fa965a9127fb2cef)
(k 0x7735e326a9f2833c4ef0ff5393e96a3e4b4f10ff5393e4bc65067783bd24accac9f0f524eb3193fd1d65c54969aaaba1a5396e8f9dedf))
(k 0x8384a8c9f32c5b9fe779967925a56c9f2dd2b1ae127ca3e658831e41fe4bdc632749ae78cb51f8a9df33))
(b 147
k0
(b 97
(k 0x1dceaa32dca539427e56a999209f52a3f2b729c27905570a326a878c7c834354b10651c644193ed58a84656e4fc6cfd72ac4155065a9fe2570b47d0d14b85a3e8d96a9dc65cae7)
(k 0x854192e08170cb51f518cb7293efd0e54fa5a70996e7))))
(b 169
(b 101
(b 203
(b 130
(k 0x1d29f0794f90e51c44812fca7)
(b 124
(k 0x1297a8a66b08124d7e8d9dea9a5e791297c9ea0ef034a62ae513d8a9d26e9da87)
(k 0x4f96e438d65f9268310395820a7cb79e8a8add5b4f44c56f1545cf53bb942dc7720e6288a4a22aef3e4f54250d9587ac4515102b755e32a7)))
(b 185
(k 0x163173bd875dd6b51d5756c4f62e8cafe29e5e58aae87865c0d174bcee6acc4878f981a12a4aae1950f97a52e515398a925387baa6838ca1a445aadf)
(k 0x81d0d17084c0d1150d7f354b12145fd5e624b5098aa5e11930a9cd56fccc4c6a24f94e419aa8ca226f85bb9511848426a68ba5e94b94df434a744519969db0f)))
(k 0x1e53e539dc39e2248a2a4451b3c99719))
(k 0x10b0f3dc10a83224e1bd9eefd122a79ce0f530a0c7529c41b9e3210288a0652a124fbf4a9245c2a30612a93e25a832067ba44c12ce3684a96ab84fa32f540cb332dce1dc992247527cc12cdfae5)))))),
(b 100
(b 111
(b 82
(k 0x212e50bcf94450d1f290a52889de7ac1d010f53961e829f67ba0277a247a9f20d2f93d636809dead084bb69a77a1e8aa02e110b7ba1e95a0688ae62370121f0356880a94f94a5154449340e0f31)
(b 159
(k 0x8aa4cf539484a1e82c34f740424e6652d0b8396d3e65731)
(b 162
(k 0x10f4fc651110f44a56569ee819f73f08cc3d3e56a12a4a2286ca501)
(k 0x82c651b10d2b8a649bb4297054563244a228ebdce14a44ce0e87a3a72a0af91267ca0e6ea1a5ba120ba3ca946911972a3a949c34b2260afb1119888982a52262ab56a0f01))))
(b 146
(k 0x86a6ceb09b4fa0efb08155c0480cc4a5a0b093d44551b529029d9d66984ce0e9f404d37ac6511)
(b 90
(b 96
(k 0x2970520d3141d033b5111194761e81a9288bd442942a4a6213c5b474834c64200bd1e694296c12df62d9ee7aa947d8c234ac69715)
(k 0x589a7153d44c55a88916ab20c1e64209efb3b4f7445013e48304560edba5cc4f53685b2ad16a5))
(b 97
(k 0x6d314ab087bd50a39a7c690e62989e4187da96531f683394f53684adeafb0fb70a0c473953ea5)
(b 108
k0
(b 104
(k 0x204418da80a3aa52c47b)
(b 83
(k 0x4fa2afb3b4f7075cc557011094fbd5110ef34886bbcf540cf74c5012054a26c7343d073ac1df093d68e7ba0d034f84fd348340c45a32f5475073dd5721)
(k 0x832ac8734c8d8e6989ee7293a9f22c14d16239567aa0256811d369f204333dc5922d06a5))))))))
(b 124
(b 96
(b 82
(k 0x3d474a0e125f6859d67aa069cc550f12681a1e51d034a62a8bbe4f707cc1e8e7b8f98193d7a9d72111b7c9ee7aa6ea4912839c26ec4427a83cedf27b9152e461082cd4860731)
(b 162
(k 0x9bc6c46e328ea5a66c0d1711256a3232a6e42c3d07)
(b 90
(k 0x22a712149509fc0ce209b82be652729f6859eeb28891b49523c610610f922369ac7f8aa3441e2a81a1e0694689af93ec9d8d9167b9bc4f63272872ba51143d0b3acef071469cafb41e2a5b)
(k 0x8922c9b037c44a540e3a9098c6b16c2da4251d0f4450b41d039e90a73094be5155c95e15e6b16d2990b941038cbdceb8aa6e52a3a83a22dd))))
(b 108
(k 0x878e6b922ca516caf115254f97493a459ea9302da4e2add)
(k 0x20aef3ed0f2dc4560a8ca2283a1e769eeaf3d4b103d4c64395ab91bd6e4d90518c9511b5c9364a9e45922c3960a8ca1e779f67aa0e5b0c63892a6f08dae507749ba3e4f531a0d26a5)))
(b 148
(b 82
(b 164
(k 0x22ab926c52525a5a6280a4ccd4f41272582a6a93a7a98a028184f6633b4ad258789ea8636bd082d964a8aa6224b0545483a0721a694b40d0f485314567a9f)
(b 170
(k 0x12a40abc11b30d655e49a2252a4263156769a652cc4a12e4486065252d29616242ab8394b25636e9)
(b 165
(k 0x335215053912f86a9229a9f2e4a59ba4a13f472948126e5b09)
(b 159
(k 0x16da5a9290c5427a934868e2f85f41d724599b0520ea697a8595642d729794b09)
(k 0x6462aa5cad2128e8aa8296a5288cf5034c5251294352182a12eb27a8d8b94ad2542492d2ca50a5a86533d82827d73254460eed)))))
(b 91
(k 0xeb2029dc3c2de031b4452b0ad1cc0c22d5e5093e8d94a257394cd1b51c0e54a77cf52613e910e51124c8151d9b05)
(b 94
(k 0x614fa4a852bc2b6b66797ca50ab19d268894266816e528aa4d3e71)
(b 97
(k 0x12725488ce2f95abd082bb64aab0beb7115498f91ac4d11d0b294e93ac5e926fb928a52f46b1cce29f)
(k 0x935cabc9d0378ecc65e8d649a7cb1037bbe1288a0282926242ef2faac13e9356c2960a77cf4e20934f53e5b95e852c4a59b811b3b3e526968e69f92a3c24dda82a36080d2526ab215152f95ead)))))
(b 154
(b 108
(k 0x3bcaf464f545417a4c4148e1ac9327e2a7aa1e8908946833a35264e96e7786d9de8d66a6c8daca7ca2a95a12859ee7d9ea292fb3e53e3ece94ad093e60aa1)
(b 96
(b 188
(k 0x9b52d3b136a59df4745e0a87cf5293ec3bd02498ae7cab214993d1df7151de136e92260a95a1e51df222a897da0c46423cad6150e1e8b9f6f5)
(k 0x11d21e0677cc44f51b8184f506b0c54475260a84ba5293ecf5050becada5a0a2391b3ed055c81051e9343d2911c833d41a60a9d9b7034567af9))
(b 94
(k 0x26293314cd204f92848d2bc21cf940d5a66880a1cf92454257b3c202870677490e7ca3294a4ca19e816c8343a4e42a5)
(k 0x33d06a114a43824e3b3d7ca72a0a122128315c4ae1e8da12f95c99a21c0be9d5c94a8323ca190adc8b02b50e5c9ac8f234a520d2b456428198a3388f50cf705b529068ac1503425d2af))))
(b 94
(b 196
(b 163
(k 0x10a5bc0d2f3bd4b50c46d3380cec25ae9419df0b13d2963711)
(k 0x4f408d96b349375a2274a768dc0d0b122888a510e9da229319ca14199a5b967011065689340d074f44d67a49a0e76f9107b6a422175b4dd2f254f9115a5a662fc1d26849372349d66bbcdd))
(b 184
(k 0x19e617ba7d0136c672949310d4f493475ee80c443998a6794a42a028a8c613c0a50fb6cf713c379ea7c63404cf49be47b84fadaf7498db809f2b3)
(b 178
(k 0x1d6b0a1c6dacced3dc5f13d82a362f99e77a026ec44294f74045f2aceb43877956874a46f095779b60c695235ee9f2948e254db404eb3bd6721)
(k 0x3dd3e43c8529504672cc2c33d829db1121688a0ea5a12e913e4194a9083a506c528e888e69f9e96627a9f455652cce944526f9))))
(b 108
k0
(b 88
(b 184
(k 0x18d569893e7a99c27b0524d2d3ad3e7da02628f711deb21142529262da9311c415213343e5090a8a88f3d13b50a3634bd53ef9)
(k 0x375310573dd3e4398a67c85293b5410a5cf50b7683362b2d2b60684ba44f53e27d3d40c8134ccd418a613e52a85035ea3a107a584543e67020c1e76570bc379ea7d26f9))
(b 196
(k 0xf740d3e470ab5b97a75a06670f75ca6a9e94a4e881af59a6e96e87)
(k 0x1918499d3d564573745e54a1eb5355ab27591b3acf74f8635251b40cf7404eb17d0e14acf08537aad2915a9ea56819f683887d5dd652a7c8f210ed57897aaaacbb53d4f96e809bb11)))))))))⟩⟩⟩,
⟨⟨⟨(b 110
(b 161
(b 167
(k 0x813c5274c511070c45c67d9e4db)
(b 176
(k 0x37a05171aedf44435cf2889c640a5437e1a8c9e2709b295a2f0f)
(k 0xe16fa22a11be7c9ea8cac68aa020e3286ae7f254cb45e227d9e52720288aa66f88ca05f610ea9244df3ec21e266f9f679ab90b38c31364a1224df3ee4e1ae8b926899bea92861f1b)))
(b 133
(b 185
(b 76
(k 0x2186248cf49d10349841c2d0e2b8c6551e52710372a4e80a2a7a8f540479274733de7b4d07ac85092aa4e809c2206a9244f54067a7c8f3172a265a2a72a3e3caa68cbec2a2e55492250a26df)
(k 0x65bdcf544ca13e4a7384fb13e659368c9f64e84fbe5c253b8c384fe3a9f621e832550e538def1))
(b 179
(k 0x873bc2c36d02318a1205be97a1442d2640a5e6d9e2b180ee8343cc612a91e24090a389be9d)
(k 0xfb42d170f11de123c4f95894e659ee3383c5031742cdf0a67cbdd3b332a27b884c5e02439be2a31742547214a17c90907098ca69d285f727)))
(b 153
(b 167
(k 0xa6ad62a4392a7db8422642288b23c9217d90ee5)
(k 0x3ed031548c3ba321f67759d517293653ccc7f254225ca113093dd0148c9ccb01bd6a4eb94a691a9a439964a89ec8c2562621c6344d35174888cc8ce14f420d7145dc2789f71529a8190e8bb94f31b))
(b 145
(k 0x212870ef3c5528c96289a1a7c8a17dccc0c68942a2e0e53ba7a7c9bf3154c3c4da029ea064ad3d395f28c854d077148c4f4ef3bc5d1378c6c11271859033c942205f6fd)
(b 89
k0
(b 165
(k 0xa67e90a81274550e57e9464ec6c454f121ce54085332ce5939be0a6f121c9b204e137c28de248519729c26f9de36a92327e90a86936538ba709bea1)
(k 0x30bf51b07e9dcf170a1a4da8c48533274ee7881d563218d8429dc81145fae5)))))))
(b 116
(b 161
(b 180
(k 0x4f48718c1e5c6439165a844b8e7acb4946ea027aa1aa7071c051535e629283f527319e87e9bb294f4d71842f29e1a9b)
(b 124
(k 0x44d254f4ed4e5313e47dc5442dc68b844b8c9b4f652769f701)
(b 145
(k 0x48de272c250f3750122695a464b94e78c353d15299a267d876c34e584a1e3ba0317)
(b 159
(k 0x7524c8718dc7310a9a2612e53746b9530d)
(b 187
(k 0x912a4792d438d22859bf1b0ed549c66f9843c98e4a49b5aa027092275061c8e7aa6a5231a4e4550971a2478a1afb)
(k 0x1e2933e52913d70c0431c344354e252b51e4a937cfb4d90124d3d435c2126a7374e54f6929f))))))
(b 145
(b 167
(b 77
(k 0x1130978aa1a4d8e24cbed3d3b511115539ca81a3e849314f49b889f6e3)
(k 0x77064854ca1cc7534d51a4fb2847d8a9a14fb4492e8d94225c8554c9b4cb94215330afd4c3e3b8a242c2d1221b53284977db0c95))
(b 119
(k 0x3948aa2287bc4df43529097c3daaf909eb8e36242e52261687c041cb213c4e38aa1a4ac8926d251de12fb)
(b 179
(k 0x12342a24df0df849628d8b1b953a07798a1cdf50d5b254c2990f1989aa1333d25c63729da355bea9)
(k 0xfb093396120d2e53bce380a1a13b15425f73340c424e5435de11754c2d030e58aa1281a6513435e2949be76824d973153517254df80889c0d230d548a02e3122729629937df31b))))
(b 153
(b 119
(k 0x216ef165111244f606918e22ca44a146c3a9e450bec40d013b936a48ed77a1206798a6c9128459524f18882367726d270129cef3c4ed3e4fb3d59699)
(b 154
(k 0x1154249d216809ee7c9f7270cb4493a4ca022650b3dcf53e50940d227dc6c448486032d47cea6584d996754c9f6fd)
(b 182
(k 0x3ba452677a5a7dbc41d5268093a58a4ee11014f5fa8da4e7d93a77a6c24d223c90a252797e9f6d5)
(k 0x733f40d57abc4a732e2212287386127d8224f253c45fb2310958a026e92a27b0121c95354b1276362249511265a7a3b9366a9e5fb31))))
(b 121
(b 119
(b 165
(k 0x774bcf119cfd2849b164292fd6aa2a8093672a7c2aa1aef)
(k 0x1528754c751643a9de88a64849e27e9d27ca7a7a9ee4ce1a14efd26d3346e232309f448e2238891d536778494cc19d129953878bbcf73f5013b4ef0b))
(k 0x4bd331222a9fb1b3ec13b338a9fa22af73e4f5434fd8d9277d82a4827794d0d21a92a3cfd0fd33a6c1dd3a2a9de429fad591a1c0ee912a6167d9237e9de212ef4b503404fb27cfd26636e5))
(k 0x65aa4136fd3a93ee53848d93e26c24d360e31b6aa7c773c4155260f29339636cb548b126c455863a90a258f31f06ac8dfa10945b549b405869f50bec91)))))
(b 109
(b 124
(k 0x12e13f1171a267904e9de16718a644a1ee509f8da1640a1e459c64790a53b643f42227546dc67d9e4a94f88929d167691e1fafb0fd949f642cc26329d2ef3)
(k 0x53b1c1368f916f3639467525c222a3214a92c58e3c92e539b247c75215173ec6379a1e8308ba8d3a2d8d2548ba7183ab8de69f))
(b 115
(b 145
(b 167
(k 0x977d9e55312b3ecf24e9469928471)
(k 0x84aa5013b4913e442ccb26c85b94ed5490250a470f21653936a9890b2cf11a481285f6c31f6077899ae792a656084a2d523094219713284dd3ca636f8b8e2f3))
(k 0x770ee24d2722d96a93f4324ee0792c9ec6724e227d8424ee9126c0f641cc536ef1da45926cb549faf3))
(b 121
(b 98
(k 0x4ea663196446cc285906a90db3f50e888c689041c264270a3624a9f7e9de499e2fb)
(b 84
(k 0xfb041bf4ef36d12495f69b109374833e4f5092fd448719551b3f5f6a7)
(k 0x671dcdb3f41d28392884cccfb34a7cef0fb2490a509268d87d9de891d48527c774d844924512140d2e341926428ce789fafb53b0c8f)))
(b 124
(k 0x48cf2439f6a9932db03b8c2c34c93e538a726c773c912e301c5c69f3748723d013a8ae448404ed7193e75274dd4d94ed9)
(b 119
(k 0x20e4a2ca9c9b2a41f6833b93e18c9f29cf185b64ef2440d275264fb968c688877244465f6a11046526d3e40b8c46ce326e1286a0287889404ef3b61638dfa0a6a726c97205f6db)
(k 0x1c653a0c9128ca9)))))))),
(b 82
(b 66
(b 178
(k 0x10189a053331ce72032b544829fa80a66a4a62a8bfc1ff51c2aaa564b5b4a5a3bd57525553d52bba9e31b13baca0206755d66ea4c52b2aed22771f4aea2f3)
(b 194
(k 0x12b384f750cb54cd3744d1b022eb68182a06899fa7b87b945532d636f11ee40a368198e9d9fa257337f96b31)
(b 170
(k 0x46ccf4947d2b4a515645355a59508fb467e9da82959c75532c2787ed556933a668a80783eb4e145ad552e4394119c8516c1f4ac07dfe8da569721eeb31)
(b 162
(k 0x23ef93f5413c51b355694e484a1e719098d9f29c830e8e71a1eafc2657553dd15)
(k 0x7c9c39d25c345fe8fd15311e67ea364b9ce779e282d551511b38d35789f21092bbc62a7e9fe0f3a4c24ff3e6aad5)))))
(b 176
(b 196
(k 0x10113d22ab03c5f5f407a1cd7)
(b 214
(k 0x13c4c93a25b6546d175599cf903c1714738ca60f880aac86618be87095d7daa519c6969fa2371f51e0257)
(k 0xa2e752d1456aa6a7a90e2676596bc50161419c2e3d899c05562585b1655590c2b12d0e6b9ab49)))
(b 126
(k 0x2ac6cff2d44880e87c953c916ad1fc218961fe751f8f72b820bdcce9d099906363092212d357f9e697)
(b 86
(k 0x23e5f19c0eccb17c170be7a1eb7535c31c3e1d85f3d33a1aab25c0f0be25b0f47c794b9aa6b8fea49964b069b288cc6d054ecd53fe5ac2a62be84e6b66914cab5461a3f)
(b 196
(k 0xb50349e5566732c3c84887c48a5e02338d25a9aa3f1fc47c79719fe48902348ba33a6a8735c8097a7687e658ce6b876bdc8f8f2bec050f3cd153f4c70fd86a8a76b5d564f)
(b 206
(k 0x2ccf479214670fe3c8ced140c1ff153c9ea8f97a9aa5c3e67a79a367aa92829fe0ac1f0043f12c57264fa1fef5464ed3dce146c819fe79cf62e4f)
(k 0x4f5eeab1ece10f28f9c231d5b9e868c6eaa572bc578ae3387e19c7512e3e3d880c65554f4b53ca5cd715e549325183ca54a935ca3264fa11f58a5423e674890aab2a6024f)))))))
(b 66
(b 178
(b 161
(k 0x8dcc52b47d1726a94a62aad1c8d92ab395f391de3a92a5a8ce568aaa8cad19d573f1dea39fe8ba57512be15b5b4a9120eb3f2156b3b)
(k 0x7d9dc4d014dcf13bcf731c4d52d31d022d4f19da5295c144cd4773882d1d3f26459345faff282b4aaa788a4d4cb57e9be8fa021af5b5451f7788eab2a9bbcf12928e92a5ad05ef1b))
(b 214
(b 127
(k 0x71a54a91fc1550aab424f30fd80a5c166127f9fa424eaa3)
(b 181
(k 0x3fa2485185533fcfd4ac7c9fe7ecec3e636799de3f5fe991ea7c96a6b9537ea8e81)
(b 109
(k 0x2a41e6ad7e9f2829fcaf0fe568ea40a8c7ea0a7f90a97)
(k 0x274e323479cac811018f895bd4fd404bf493c41c6873fd3a5792e78a5651a0b3710f416562a6fd3c63643c8fbf4f1415017186195e6725c7f28de6079d25eb830ea2cbf4852c5fe95))))
(b 130
(k 0x15c1ea579e2673cd2a44aacad2a4993fc2b63a1ff453ccfd65a129a9ea254ab264ce8b08abdd414e5318e857a3679bc4ffa2a6a87)
(b 58
(b 208
(k 0x35d163f93a5190e77c74bd5d43be3e9589fc55757fbd45655701)
(k 0x22ab54aca0a5696bdc3de5a8fa2695a2a7aaba80d8537614a284ac7d2baea6e4ed1b1ef2b144c796a26f12667ea2a2baf75d4fd8ea12a287ebfd1b3dd2b9685f1a4b52ac7b21e0331))
(b 98
k0
(b 238
(k 0x25c2319caf3f5150859881e56a2090e0f87e33cc52e5784701145788460993f8ecaba4a36f5)
(k 0x969fa9708da572dacbc495a3a3395665a02475014392d3f4f13cd1513baead2baa5665c052f31095aacce4ca2a5782bd9f013ccff3d50f49)))))))
(b 86
(b 130
(k 0x20a2f9faab1224e8ea3c8f7569a28487b9c66517d56470ea4e9324a9221e6791955a8711f8795a76a0a7e94584a6a67)
(b 178
(k 0x4ace73fcc73dd1f4ec4ecea89bf456c9a9d98f0516956cc77aa667e92a9a9be8fc6c1944b77868c5d1b4ecea3395a15b5a9d56f55d5351cf757cf21d4ef4ee3ef3)
(b 202
(k 0x3f4338ca3d9223e8be2ccab09cd71ec3b17c5999cfd1183ac6d0f3cc86f541411243884ea3dcce3e96a2faf447d525a93a489ae4a8fd44d1b3ccb556882a36f740d313fcfd3cd5653)
(b 58
(k 0x1315f425709a4bd4fd3b4257196a5ee7fa264aa6ead91f4fda935cfda49133fcf347c71a92fd98c74f10769ff333f6c26b8f73fcfd988f146cff3f73b2d)
(k 0x4c43f6ea23e4719f0a84af56510d7d6a4a4bd51d)))))
(b 98
(k 0x23f3105abf4ef21aaaa365912c9e7f42457098965aa426aa7aa3a7b1c22b84edf279d15aa0ae599fb091eeaa7aa1a5f)
(b 78
(b 130
(k 0x2629126498a12951f4164429aa12a9)
(b 58
(k 0x164f24a92d45c2d49f014890eab16a488ae6ba26439eea91fcb107ba44f2969fa97)
(k 0x1312641eeab2a5122c90e0f28dcc52b3d019d2b591d84aaaca9264879e89dabca9254470125c614765493205555952131663388eaa4b901236879ef4510c12a6709c742355ecf25e7af5)))
(b 102
(k 0x693c8aa718ea23a3e9523e47c513dce31c67529826912f40a6693c92268a3444cb20aa534aa14989128e93a488767f017e124380a7a5ea1a6aa6287)
(k 0xeab5254a6cf13d1d0ec5b0268b6cf4c535075268ed7a973544c47609aaa9e92a9a8f280848d84ad1e4d52a4a684840cff4e95e3b2442b0971d8cf3110c0678da74764c92229b3c226a929c257a87)))))))⟩,
⟨(b 124
(b 86
(k 0x10f3514199a268fc0d291fa76a06a0c74b3081b568294966156d57d9ff19)
(b 102
(k 0x2041a475319290acf20f59498d029514c134c629a328ea346a92a31902468949e51918455234af17dea299ec10c760b621a3f0135662a29e287)
(b 78
(k 0x94bd42522f40a5531454871028e96272a52579c69e90f0e5579fb294548ec65ea97129729aa57902226632bcf14654917cf97aa64b3)
(b 66
(b 92
(k 0x81a1e899fa8fa2ea0bc41ae2672ca5394c413187ca4874d51f5a476aaa7270a83012c2aa88140ce398ae2acaa29c9c31d)
(k 0xff7a91b293c4949f2994c499a527a95a789ca08701252f540d5287252af))
(k 0xee2264e9dd294644e9027d91a43a067bc55aa0ec34532439027ca8e469c62b9dcad4a56d2be024b81324eaccef193c52d4a4877a91521d053fd034045063278a5dba6b)))))
(b 103
(b 169
(b 167
(k 0x692553f3dc23af9aba1a95cbcf523a8a9c251a9245887cd513456633b)
(b 207
(k 0x55214a91d47d21c8b22412a3921c89214423089540d1b21cd255d0322b3f3ce7679094c54854b91651)
(k 0x8b2654925489a064ca1286a2e7b88abdce54a49522a7ca367bbd706790e5c19aeab9ea1e51728c958aa135b)))
(b 161
(k 0x1293f50f474dd354a31418f9f27bd1c4385061b1f395168a894b94634ba027cb3c468fe5592e13b8c9cb1f45acc395294396a89a322928b4e5661df0943c43a5443e32b5a083ca1c7f28df2f5)
(b 185
(k 0x7912f7e9ea81a5cab3e4b30f73ca067ea927ca1c328f2869ee879317ea2c4685abc4e5206f74b9561e2f53dd3109fc65ea9ea63034a51651)
(k 0x5ae8ea98d27b9f20e596b5c2ac7e060d6992147f1f4773e44b8d67e9a4ab7a815e06953947d11f7aab64ac3c8a9fa8ea328791694c14818f28fa027c83fa54891ce7d7ec4e7661))))
(b 159
(b 153
(b 182
(k 0x3953d25d612745f1ca9e9e29b8a098c7f354a398e741a27bcc5465795672d9410f41386129b9e24b07b599560a69d2a4852c50e3f9ef49)
(k 0xa0a7b0147d353b4f13fd0f45d054e40a368be60687a0a7fab69c9c2a4c74e53d47fa0a87ca40b37ad263e8da3a94870a6259a8c8b14da28781ec995050e598a651c7dcb09))
(b 81
(b 181
(k 0x9728c1952e428aa103549ef1b25caf1ed9c9d08dc35be3290a7f1464e9633b1317b9be42aac96a3a98a52275f28488ace5094a531518adc14f74c48559d35426670f)
(b 185
(k 0x4dc4bceb15504f12c484a5278b950f40c4fd524b86a0d70d40d0f51884995031e47d43c5f4cb442872d455e27ca3aa4886b450345662f7)
(k 0x94b461a8ea66809eefb084c35f7151498aa667b9b22b6bf79a869dc5c435434ed33689ef0f40c1e2d7ada3a0a39b9cad7384f78aa5305)))
(b 121
(k 0x81a8c86a3e7f9ea81a7497a3e81a6505)
(b 161
(k 0x1493447b28c97282519f28995e4b96135c5f3e532f52ac44868a148d1948b548ce3a8f20ea42c253151898be50922d324bacccf)
(b 169
(k 0x28c99384236b386a020f73aa74a928c998acc44cd154756681c248a9cb29)
(k 0xd146912a904b2c8be35a7484a6a818ee98a8c3dde2972ac1f489548f22cd463396207981cc4f54352e292872251354c4c4d23c912f74e90940c425ae439f2f54c43911f1acee4390945acd3241))))))
(b 173
(b 68
(k 0x232814a47d4748d2acd7424f92cc80a5a868be84a3a9da52206653fc4d1f47f89a643096255a56799fe2ac849f22830d949c26314d0295)
(b 75
(k 0x38cab2cc7f4a4b108d3d8fe8d9022cd1699a527f88fb8c814ccff4a50ea908b438c655a549dab29aa06599153e5c60e1298b2631acb3464773e52940a8c4355e1464d8c9fa15f37789ca97)
(b 61
(k 0xe32ac892cc13f2aa35c67faa4c32c4425f28186bb95154653f2bce140a52a31fe40a5271831bc5fa9707b7085798c7b28c534b9562050e95)
(b 92
(k 0x14d033347e5af12768e84d949ee9ac34e50f73946247d169495f19)
(b 98
(k 0x22c3e4be72a34599c286932948fd7ca2a789f4475293e49a14cb51ad294edae81)
(k 0x3bc34394f644872b5d094a5167c887bc51d4a5093750ea906b578fe7c845c656694858c4ce522c7f3745f1f50e99))))))
(b 187
(b 68
(b 153
(k 0x25482f93f40c6f94652a1131d7bc3c1053a2aaab4a95f09)
(k 0x11a81aac992027ea1f3b52cfb1442f9ee558aa0f23ba74af2ac507069522c819ea6e92a9920c6c17cf74e95668b1c2acc2599122321dacc954ca6af3))
(b 153
(k 0x8db94f921cdd3cced3ece13c4f54a42d5564e95e4a85925546146b321c95729bb09296506a69aabe9d8af5aa521464ead4af25c871eaf7b087ccecbf0f)
(k 0x2756afb0b33e5b2a3a0640dee0fd5aa1e493dd03a9c6c6114687956166a328ea9c18a32d4a97d95e4a99e1e4952248518676f3)))
(b 169
(k 0x8551cd1455291a4cf3d45ecf74d4f5428acc367e8dbec4fd2a6896a2d50b3b1a27aa2a9899f17095a39a23de6299a1303)
(k 0x3c61e81a042d50a4dc689b25ad2c8b85f28cb5869175b409ee13b372bd8efb0413f61a87a2e33dee809313dd19366071b))))))),
(b 170
(b 84
(b 153
(k 0x13352a7e3ca44bb43c6714e4192a1530f9990a75855a0cbb29e2aef3f42a62a4891a508ce3c9fa266a910c634290f3f4634554adb)
(b 99
(k 0x6da85135252d2dc6320c267492988631a5ab91da3c9dc2255a10a591e4996d96e1e506fd)
(k 0x1ff3d4cc4d94256bf51f10a5d953130db26c86a48a93196e0a95c99a3b8ed07350839aaea8991b1d67ec4d29a49368a91b44d0f4a4ef99829aeaab2de3a8106da14915088ea14bd18c435696ecf)))
(b 192
(b 82
(k 0xe305c9e49e42aacbb1ec2143f3c99a4c8665e94a09a5c294b92f47638cb9214a547d5667)
(k 0x14e3592ecf2ac528973bd2a2680ecf2e3284fd5396a2376d2953d2844292e50bf4cd6d9ecad03353873a84cd3f4e34f40233fbf54adb3bcf65697a2da19a9c7f31ccd1351f07929a955667))
(b 204
(b 167
(b 145
(k 0xb5234ad20c42aac3c8cf4d4e342986a707b3c8c640a5c1067725cc6474971dd0f3d956a5)
(k 0xa705aa5c9b264ab9da0ca12942a6a551c813199e5588353ab4c104289cf63187e4187d23467a64ad26c4750aa53384094cad23a89a94eeb7))
(k 0xa910655b34549e713284a50b7295e677a7f150cd7794b3313b8ca1e50840ab62696bac8a80799988cf6a71dc6325dde12a52c6d3f2155b51d3d6d854c3d13294eb07936d4e31a765d8cea4c5506e3))
(b 216
(b 82
(b 48
(k 0xee991565392e214ee5d26ca90fd44c5a8aa042154e6d84550a87a9e76e3)
(k 0x25c214a514d2e2149e358862f8b933852a14b7244a93b9ec370855c9c214ab933aac3b9c6278ab214b92b4ce3f852ae452a15331a4770b99db8d2e63))
(b 68
(k 0x2649b5396e0d88c4309c2963e469324d88528491234b72ec9b2642161e5da9495119ec811321b67b25c7f529ee1fab74d92a632f421542669725692a08529c4c794cd4a4cdc6ab)
(b 110
(k 0x7b0fc009bf63a813050a4d86e1d89e3fa9ccd0f62b45d294cf298260fd42a94c677)
(b 194
(k 0x3a9827b2ac6b26c3705309c3f3da9c3a9021f99e5e8d64da5cef04294a53304f65e86da94ad3188677)
(k 0x9b04c4ce3a8da1612f6d8f86dc3d1b42ca50857e8f31f119ecab0a56d95a1faad214794b9de4a9564d98cbd02cc7c77214a51ace13045090a3b9827794d153d9562647b304a52acc61b97b49)))))
(b 240
(b 48
(k 0x2ad1d2dd5315acf3bc9b20c4d9564192e569522dcad89d1c5593641b8c142db3d92e568772350738d0735)
(k 0x3d98ea138c81254b90a5ba99a71972ab384474f6319de9aa5c36cb7509024a82dd6afd46c7910d4a4b9de77))
k0)))))
(b 178
(b 167
(b 110
(k 0x14110c630c6ab12c9b29ca32648305584e4d338852b44b3b8be53d64538429dca34099e4d856506674c8fc204c656946539564c906d7031a666a408ba98d4a5594e87)
(k 0x1534ed4733c14a992d6b2157594d49b264a329ccf9da0c35d57524be149d61dccf2048535d3529626089ac92e6321cd71dd06282cf25c85204a50a52190ad75a851c754ead))
(b 161
(k 0x16eb5135a496e3bcbf2dd022dd4b130969a841cd5339d90b77ae443cef4096e3b8ce56a46cd0794088da8d3b26c8348842932817783ba9426d7e529e56ed7)
(b 163
(k 0x1233b54944cef335394fd574ec6fab69ea5a77a171b0a3c4dde46e168bc550f)
(k 0xa96ba7a99bb51543ce709ab348344f1224f759488abbce7438c33352743c4cb9d1bac854a36ef04f215da8329ca32ddaeff))))
(b 182
(b 167
(b 82
(k 0x1d52f3b12d1f82e5c63f42d354bdc4978b538d354ba164b54f590f65ea5a53d0467a6a7197a96a1d29)
(k 0xeab542d3d09aade2667852c4ce333cad334872985aa5cab2949b21cc71d09aab4cebd04b25ee22b4db09eb294842ad4a54d452c4ce3335aea3))
(b 169
(k 0x226969425c8fc969425189735b0a4d99a41d642e9025e99f3d066d1d3577a7a8eb5c36e7e3187928d063397a5da3ae3)
(k 0x6d9e73d574a33bcbd3ad2d23a41a7a899ae06b92d464197a9eaa5332ed1377a5a2e2834b5e3071b69689fc4cdb50e3a33cbb30d2f35cf385a36f7)))
(b 160
(k 0xe345d3f4cd067bcf54d10b9ea8ab6c3ced10f30cf79183dcc31346d7d0f75361e5f95a53a572351dfb2d)
(b 184
(k 0x4194a9a9b31f4cc52c2ced36ceb44d4d39d2d23e43d2d85a5676a3691a8289bdc6d8d72dcdb4d4e333cbd9e95136e3a5186ba3ae745d0b33e5aff)
(k 0x5351321eff3852335cbd574f345cef07b7e90e0ce6daacef0ce779ee7a2b32d4d93341ca543ccf2ac9b3dc8996a558ea48d5a4dbf4a71d))))))⟩⟩,
⟨⟨(b 100
(b 129
(b 103
(b 167
(k 0xf126459444a548c93044a0d0a9f02bc95122c9ca8b)
(b 157
(k 0x7ac3d2743531484429264893e7a877a4cdd535233d51709)
(k 0x14649a8685c252b394a3a4624d1b22e122631b4248b85bc4216898dbdc918459d55241932f503099552b1a16a18922ca4693a1e84932ff)))
(b 111
(b 180
(k 0xf2ef224f510d44a56789cca3384a90f3548f27e9ea6e898bf4f33d51283)
(k 0x8b3ece13c4f508b448b2529eb1f0850e5ca52a7c46e1a449fe46cff42cba8788952896c6521435ea8321a84a168aa66ef))
(k 0x49c26621e9e48b2227da4471a22830833bdc69183bcfd98b76227d9641e5c6264e3418f622285384eb38ce69f)))
(b 101
(b 165
(k 0x20c651a4e326497a7e753249297305082a857279a4e8ac7cef09146d9224c91718e52852d46e0ab1)
(b 153
(k 0x4f9ec932cc99032bbe62759058ca22126f13d4ef136710a649829cc536729c2ff589d483)
(b 169
(k 0x9394a06511314a50e3d98ac92cc21aef3d557a9854ca2ad3bce181896c64c54a616889d41d69342c751e55a990533be5a8893e3bd1127d164c8ed444f542d06b9)
(k 0xf1289d429298a4648a17092370d4ad0556bbc107094ac28e6a7aa4686c6d5ac90286abc2ca2754ad5b0310d779321ed091de82a228b3b412e2297a0d72f3))))
(b 97
(b 111
(k 0x11127d33224465168ea2b05236968aaa393e7a88cb9cc90829763295a0e5542506fb)
(k 0xff2444fc1507093488d22153e3dbec5910d3264682a8e9da5e85891a7dd61194fa0a2a974c924df60b31914ceb3849309e6e94f324a596a0dc6ab))
(b 93
(b 157
(k 0x106369ba5d24c7125427cea4ab8c3d53e7fa0a7783aa7cef1150f2561ab30ff2ea46679921dcf1425262130d42deaad)
(b 103
k0
(k 0x86a7c95c7d0b2244c656a78179ce324b9c31b4142567386a0a85bb4779268293e889ea41c244f966448ee9590670bf43f5254da127289127d058c83f4b28c8be3f509399269b3c4e12326ea0d56e3)))
(b 89
(b 157
(k 0x699f9944a966e34ed1f08584bed0b038cfb55c25059f91f859ea7539c8c90e849f613f84cb499c34e720d213755703)
(k 0x8ca0a510a4ff4ac6503ccee32fb109584ee0ea794d8e21f7433fd098cac4e1051368ca3fd033ee5685a0a475c212d458f26d2554d25add20d1127e32ab))
k0)))))
(b 103
(b 129
(b 94
(b 157
(k 0x21e91c35073f4dd09c48e1e8f9068597494a321253b8ce7184a4293)
(b 125
(k 0x10f3c51b1941d63678a1a92bf4e53bc24a93254e53dc72888464ee93474caff)
(k 0x713c4ff0c2f71fe7e9ee59244950e58583fb9483494528ea617e92a50a64779e2419ca25476898b95258d9950f42dfea9)))
(b 154
(k 0xa90fdb18ee549f2669fea30f9b1a423fd528aa7c99)
(k 0x1ee9f1949121d0b21a247091238697cfd42cf7558eef10ab869ee22af751b8429b0f315e27f827e0ef93dcff37632858ab3dceb3d5233c4ed0fd21496409ee52a7e1a83)))
(b 125
(b 123
(b 169
(k 0x1191dc87314972cce10ea319264190e0394acc51d44483ad8877b83aced8321c832ad29314a3929154753b4a5ca9b)
(b 185
(k 0x51906f119c5f1fc871dccf2cc9322ce112a508ca4883aa0cf72cca24351d3f431be4e29b)
(k 0x8ca1a7e9c44d9e27c9ee739fb23394a10993b89b20c8b395230510d7ea0a7a9f27b881aac997887ea4dcb2b)))
(b 159
(k 0x2ae46f109b4395659c34e139416305868c33b10578a067b93672a44385eea4a7a28cab244997884db149f2ac911363bbdd3b869034550d72c6c2b67b945360e275194ab524f78684cc55caff)
(k 0x2567ac350f285091ca739c241922ff1e21f27fc94fd18c39dfe954d87ca6d05434f1419eb23041bc556499225990e11975cecf13948c8cf72a7e78c6c4ee1a739ca58bfceb03)))
(b 157
(b 93
(k 0x3f5053fca69ea829feef09384a1a879eb2301d5370f929cf0b)
(k 0x9b3c420e161849d20d22738f3032242367184a0a87a064aa427fa1609341ab68d92b0942d0548bbca116b78a1a7aa5691a06829fe21a87384cf3d542c9))
(k 0x39472419d4455caa49c24abbc194ea31946459064990ec9095979924196299131729daa49070b))))
(k 0x7da7ca3204c9082a0d464fa22879eeb934ca504c964837993e529113fd1541dc60e69f19df64453a8284c67b1147515434feab))),
(b 111
(b 193
(b 171
(k 0x1324b904bf2448d2ac43c61329220774ce367ca1e81184852093e83055a455f2aa6642a6e7e857932612361e950414e92a469664c8ca20d2116cf5579113e4fb4655671)
(b 180
(k 0x18d2d2acf546ced09f9ea3a41be49709f3e93a3c92212e3520d02f7)
(b 179
(k 0x8aa4d053cc20d324fa5240956f92be7caa296a6a24d132cc958ca66a087127c6120652f5)
(b 173
(k 0x1c411d8aabd2925cfa55a964498693264455f6b31194a51d57956a59864ba0535)
(k 0xd642187192fc651c4389023291a3c95f4b0419553e57a7e7d8abec475d27a87ca524151c712cc1f527378aa6afd)))))
(b 161
(k 0xaf2ce330509fbd63298a530f3f47e9c2829ef152b67b97e264792150621f2546d1f3dce289857c14fd20b0f2152a1055592f412151311)
(b 185
(b 73
(b 102
(k 0xfd40c893e4f50f98fa0aa98f33d0f7889ead53ec7aa06b6899bddf6a9a1f19)
(k 0x4393b11454f94645b244f51d2328f27e9f6468b6932543d67a94ada81a2a3ecf58c9d2af081a0c799e87ac0d294450f1052d37479456320f2fd3eca5c0c2cb218ca52f56a9129f))
(b 163
(k 0xab20a0d023ed3c952441f622d50106818ad64b37d8498b74b81a2319)
(b 173
(k 0x9a9f25c1f495b9a4a8c92e27ae961cefa184b9de2681081c4cee2c92a910939ea2a349864b92289)
(k 0x812450f54cfd3b4ef3ecf90417d92a899ca749da779122833d224e5455fa16d8fc3d1921f137a8729dc5530c692460699))))
(b 173
(k 0x1069f2c48d1f27ea54e5041a7c6e59a6a729563182ce7e8da59c499119579560af88cf5292ac97ad8af22c972c6968122692a3e8c92e2be52166b6233033b67640d151669691)
(k 0x12d8cc55213f40e2a5cfe329494b7d9ca749ee8881c53a41232911543d6970f3b60677ab608a9c66e3eded0f1453f54dfb13)))))
(b 108
(b 162
(k 0x95cd5494f489a067ea1e8d858c6caf24c959ca8d96189a929d236913bc84448e2a29bb111ee279324883dc4c793dc5b2353f19)
(b 164
(k 0x24b0f45d192ad0508d4f8f242902449565f9222566d36c7927d333d0ca55838ba443d3a7727e7a2da4c132469de1e4892608191a751b8aa0ae5)
(b 182
(k 0xeee9244ef3ccf727cfb0ee13b4b245ee4689f7d9de4c9e6d50525f74b414ef90b740654ec0dd27e9f6e5)
(k 0x275ca4f922559267bba44e932779ee7dc84899ee798ab7d9db1937427c9b544de2d956499ba136369164cbf4ef3ce7b11))))
(b 115
k0
(b 107
(b 96
(b 145
(k 0x13e229e8ee8cc744f455274797c9ee3b9da7313d82a3240a2283091c451b7b85549e9bc45fad5)
(b 185
(b 73
(k 0x9b558463da427312113cde8c896b6a0604f7c9bd1945481a6a0c09f059da228190390b5489a427ca2a7ba22f5)
(k 0x3b9367b9cc631053dc9a81a26d53d455521378f78888cdb52544e062336d254f77a9047b92a3b91e03427a3c7b226fb1e50681))
(b 81
(k 0x22afb1e4ab0717a9aa2c9ec5b1cc1050fa5827d2e0a769f225b197d8f283)
(k 0x1130fb053ec1f7218aa1e4650343dea7c93d18c6f40c454de8889698a0cdd0fb8cbd4465f62432343d377e890bf4ed81b567671))))
(b 81
(k 0x1197ba54533bced3acfb3d4f92247ba0a7d9f2712227cada748c63d9121f2828dcfb3dc9e83)
(k 0x206852427ca3a4781f35343caa991a52b1b232474634c5f24748925622db103a9891bf50352d053692147413d0642c45055b4c671)))
(k 0x10558490a228e8fd3e6632b0f590a6281cf52a1da7ca0a4ca443dc824c9f682a042627b40882a067d8c6459ea414c90a1f303415228323e8893a879fa82837a6d153a4f5464d54c9c586ab)))))⟩,
⟨(b 167
(b 93
(k 0x694c4954bcf37303bacc7a5189258cdccb11d728979a5518692f4dd3f92996ff0cb9588b23ca732c4c65a9b9dcc24950b44c1dca245cacf2a5)
(b 77
(b 99
(k 0x26290d1d5b133ecf727a94a2699a96a794392c14496da288d298a867da1614728c55972b)
(b 108
(k 0x88a127329d0132c4164284b9430d363ba624c5ff0d)
(k 0x24caf034a0536ad4ad374c4b70e256a0a7ba56a710956a6253894c15314ad3786a06c520a58d29485313955a43469455112b4ff1ee56a573153b3ccb)))
(b 124
k0
(b 81
(k 0x14a4e89258cccff2b5730c2248d2b99fe9f89fbfd5b131ca14b2b5ed331249b869f2fb0975286babc832dcc32cc778694e5887cb0cff1a5cb05)
(k 0x4dc1de7a3294a4d8a556c4cf7090c368e93a4aa7a9705)))))
(b 173
(b 132
(b 190
(k 0x45b055a5094ae51dcb12a4296f945a42348ce3596248aa6b683cbe5192067e3ee5a52cf9534913fe129b)
(b 154
(k 0x22b034749ea46f9079c3c84293753ca5a2bc9122ca73495319)
(k 0xa78eada9fa129689b29c932448b0c6af4b4a934c64424ee05698c4e59a44992a6ce529fe20455d639194aaf9e52d3fca927e84a9259a5a9ca44a615e7d92256a04a1294ff2a4d30d)))
(b 202
(k 0x2ce42773e493494599e6929da24d212bc674463207759c946922df29b0a524df267b941e4b31dc812bd264d9da5b962cb)
(b 188
(k 0x1093e54d29d0119ed0a0214781bee5a599f28aa131907b9029720d8a46a068090e2324dd1d3354d2b5293259c34b0966579326795aa7a2ae5)
(b 181
(k 0xa7948d35f12976c94cb3947288ea2ca119747505033954a5e872d956719)
(k 0x1967c92294a948d2b4b12a50904dc25414a64a86a22538aba124bc8d274b43b48b91d2e32a116794996083658ee4aa94b38c9caaf)))))
(b 161
(b 178
(b 132
(k 0xe6915991a419524392e7723c4aabc990e62a899c64a8cad573ca7e5793254a9c4ecf2c0aba8aa82b19320815394ca11249919cb310cafa8840932912846d226a91e6129b)
(k 0xb3d44fb54d272a4079a8b14a9ac9234656688abc99131b092e57a225396612b31504ef13))
(b 184
(k 0x166899dca5404a32f4295965692e5194e54a4c0f29552abc89a469a8f2bd9667684ac4e2e569ee54932a1041c252a29a7ea88a89ce7a2a273053539ee9b24d3f23e3ad7)
(k 0x127090285674d24e128ba2325226cb4053d)))
(b 101
(k 0x434ff3bd1340ced21abd404933e49924213185c041dcbafb13af7999f281a94435de81841c950d44ca9c65037da161ff3f13f8ab95f2d7)
(b 119
(k 0xf2a70797ba5e256a52052f7da7a769f2773fc7ca024087bc2cf922afb3fcf284a4c295157d9da809fe7c97aa1)
(b 107
(k 0x910776b9028495e509db2340412603133fc8c9421dce29f83bcfd02fb1f657936469ee509263ecf926d0943453a1a7cbddae79077929ca8c9424a99699)
(b 95
(k 0x404f93dc690a72ce3292bec859ee494f7465f68986baccaf294a744d027f83ee42770cb52a4d3d3e4465f67cb5cf222aa728d132bd3d24c3dd5ed72f4d333)
(k 0x267193950b3bd09264f90a8b5cf78ca4afb)))))))),
(b 176
(b 187
(k 0x89acd0526446dca76a2e86c0c5067e8990a99a2e524e520c9535e564cbd4299566e8ab14d6a1dc87374852d506166533e487728751ec575052ae3)
(b 147
(k 0xb22f906fb344850f59f9da7793313059a5a270540c598a5a92b2ccc7d0d4b37d828df6813e5352ce0b2b)
(b 171
(k 0x3ca1a98c552b0b57da36719fe95d1c55a5ad126e95a6333)
(b 195
(k 0xd1a4bfd1b0535a906fb05f8da26999a2ef04ad6e267d90a8b89fd2656f5)
(k 0x113226599ea9581ec14ffa3859a7547204f58bafd1b38c56ce37790a4aa0251dfe95a2617c791d4292d4ab214837d8a3c4d2b46deb3f)))))
(b 173
(b 147
(k 0x6b92f0d40428eda76be428f2b7d9da7ca6a116e544d666785fbdce52bc72c4e0719)
(b 187
(k 0x4d164b5b59543abecf7254466364a8aa769f30304b8f4b34fe32949f2e3)
(b 197
(k 0x7b9cf19119738ea8a97eaf40c8c9ee5fa6a44e0667cb4f914773a067c9664abb49489db9e3289a3a7b92a81a2b3f)
(k 0x1154fce7129419ca9ba568d89fb956f2bcbf8aa3495a2a78d6c953dc788f139c519ca41c0cab3dcdd8c9f22552b2365228839637032fc188aa28cfcff3de2b47))))
(b 170
(b 82
(k 0x13b37457141559bacb4a4973e48738433a6a95a368f90e2273f4acf74089da3f134d4c74ae063dd03465c731)
(b 78
(k 0x55cc47c8ee0f9ea578ce9490f493848da3a70a2e8ca532d0f94c556579c33b152262ab599324a99f1f)
(k 0xaf0772bd7a59846729ba6596c530a095d5e1034ea3f31439ac23e5398829b2d492ccf909540e66268f26fa8e9492b8fcc4ceab)))
(b 171
(b 164
(k 0x7741cd53d2f4a3151a5a2e8dc6451c7410f1f5e8ee3d8d651a3b31)
(b 196
(k 0x1ee969ce51c650d44d1d01ee3b133fd372d4832997a52d2b227332ce1aed046ecaa32f5ee8688fbdd3532d0715)
(b 184
(k 0x12d6ba867da269eb9cdf47c12ee3b1a268f89da5aae1fe799fc54729ee23ef738d67a5a7e394e355cb6a82b8c7ccb26b2d4b845bdc774f4e30ee67b940e4ee658cf2ba0ecb1b)
(k 0x3951d0778ac352b04aea26b9cb1b4351f1de5af1))))
(b 169
(b 182
(k 0x1e42bf634ca8e8bafc752bd1b22ea3bdc851199a9de708ef989f73f)
(k 0x11b39d5765c59042b5dda06794a15f26ea374756c9f89ac4d1d19d0a959c67ba3733098aadda9a8964a5ea7183b6b28da6a5d1daf538e321dccb475f2d1))
(b 178
(k 0x505e28c92f1b39cb304bdae813d4df8da5a99a3ea3bdc439ba4b9ae079a5b5d5125e2a598a8c7d1911f7ba7f412ccdf8d9c2fb)
(k 0x12958d1f1549792a7ba3e9d0f599a8e8fa3aed23e7bc6c5be328f9f25fa7e4289d4fc751478ca36a0a7ef711b4fc793dc9d2289fad4eb1f2162afb)))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker1 : ((((ClosedState 279 (0xc8004100020010000000000000000000000000, 0x1ffa090010000000000000000000000000000) ∧
ClosedState 279 (0xc0005102000000000000000000000000000000, 0x409ff8080010010400000000000000000000000)) ∧
(ClosedState 279 (0xc8004100020000000000000000000000000000, 0x1ffa090010010000000000000000000000000) ∧
ClosedState 279 (0xc0004100010040000000000000000000000000, 0x1ff8220808008000000000000000000000000))) ∧
((ClosedState 279 (0xc0004180000000000000000000000000000000, 0x1ff8008059048000000000000000000000000) ∧
ClosedState 279 (0xc0005100802000000000000000000000000000, 0x9ff8082090000000000000000000000000000)) ∧
(ClosedState 279 (0xc0004102018000000000000000000000000000, 0x1ffa220000000000000000000000000000000) ∧
ClosedState 279 (0x4c0005102000000000000000000000000000000, 0x9ff8080010000000000000000000000000000)))) ∧
(((ClosedState 279 (0xc0005100002000000000000000000000000000, 0x9ff80a2890000000000000000000000000000) ∧
ClosedState 279 (0xc0004100810040000000000000000000000000, 0x1ff8220008008000000000000000000000000)) ∧
(ClosedState 279 (0xc0004160010000000000000000000000000000, 0x1ff8200049048000000000000000000000000) ∧
ClosedState 279 (0xc0004140010000000000000000000000000000, 0x1ff8220049048000000000000000000000000))) ∧
((ClosedState 279 (0xc0004100010000000200000000000000000000, 0x1ff8240049048200000000000000000000000) ∧
ClosedState 279 (0x1000c0004300010000000000000000000000000000, 0x1100000001ff8000000000000000000000000000000000)) ∧
(ClosedState 279 (0x10000000c0004120010040000000000000000000000000, 0x1ff8200008008000000000000000000000000) ∧
ClosedState 279 (0x14000000c0004300010000000000000000000000000000, 0x1ff8000000000000400000000000000000000))))) :=
⟨⟨⟨⟨(b 82
(b 196
(b 157
(k 0x80c84ba69a7c99204628badd21205d4fd2d034bd35809ba93)
(b 197
(k 0x3889a2ca7c20eef809ee81c842eb0d566522ea9f88a5681bf4868a68ca0e20f01435117f8ff11177a770153512b9052c05de7fa8e698ba454fd3ce22dd)
(b 101
(k 0x4053f1134c2e5de8892c3fd728136d03041e02ef85a8611f0179847c0509454dd7f9b693)
(b 205
(k 0x3f493455210d242926529072b52f2253e4c8a4a22ff42d7290c043fd115c8d2629a64c94add)
(b 213
(k 0xef25279a568ca2e858a5bfe0e8185cd645924d0722cdd40e367936c2e5299aab21fe7eca50b46cba16d4fca52689)
(k 0x88bf437622aca6aff3e4db11b1957205d42d73353749f1e66ec44d351c3953e7f9ba9344a0f63))))))
(b 146
(b 184
(k 0x1331337abfd2b41d17294d346d35505034449da6662a6a404f5a494a21b49495454d622f306940c397b94a8ba6b05030ca22ea7d05aca8213ef5a4a6aeb)
(k 0x3ad81206c0a6a52ab29bc955512b7d95a83a0675851eaafb41549504eb86c842ae929a933414f392a3695c44f5))
(b 96
(b 188
(b 154
(k 0x4a54d45cfb414556ae82d1d2b4553b0fb12e2a408ba0a905099de632fb2b50b80d64f5)
(b 178
(k 0xfd1dea52055940c1deafd3549a3bec8d9b685a6605d12eb2a4ad3477da07013d4a4942eb)
(b 162
(k 0x1090a1ac90a8a93ba6b2a95b024ed2746ca4cad37b2bed7543d03)
(k 0xf93dcfb3ad031598aa8e75c94858216966194a95a374740df6a9a8675c64525eeb2a6e818b68aa9a2373b3ac1428da9b5718715ac8b2ae4a55349b18715133aba168e81bee3301))))
(b 184
(b 111
(k 0x2774b7ca22aba12ff40d0f25e26bcc3d62281a127294aa5c6c99a362ab332b2b89c35740e020baa146cf94543513465a5bec94a9a81ab212d293eca546d1140e0227747126819e4a94a69705)
(k 0x1f7010c37dbd4d33acf70ad1b4858089a03f150a530df76d1643c8e256902759522c86912cc336c04f5a5a4c7a820b5716ca50b3d4455f72f2e852df65d3d50a5890b093c0692a3a56fb52a22a1))
(b 192
(k 0x25b84aca1a56ada43502808c3888e54350552bf44ad86b69592961aa5a028dae4f51477091275a92809ca7aa8420af992a3675a0224a9b4552b41dca7aa9293)
(k 0x5355916524d4992be4f512f8687dd952f5664a1fa97d34933d69309080cbcfd4cd59869eb11))))
(b 86
(b 99
(k 0x4150d21a82ca51129682c644360a7d936959c292aca7a8b321)
(k 0x10d057c163292a0511384819ea88aace514b2b60a26b414a50940dca7aa2270851caf294447dd061a296fb0811e69686adb053d5113fe32b9))
(b 176
(b 111
(k 0x11b2dd0b445333bc5261afb10d94a6a81a56a09ca30ce5b292b495354a69705)
(k 0x14b82a94eb2ad2f3ccff22449a1ec33f4559054987e3d91275a8424e0aa90fd3ccff24c892a4eba384cd4aaf8da0499))
(b 56
(k 0x1f290a0a44b9441572e13ac3ece55c90249c65490b929481949d6768a59c2b97c9ea1f6b92bc15d71a5a5e938cdb5110fb52e427caca7aa2252ca52ac811157d8b98295244a4cd326632205d759)
(k 0x3ecb93ac2e676758ae62c3428f053eceb90882c851b4d549708ab204a5164a91477d95a51cfb2950382ae4db8cc0545)))))))
(b 162
(b 184
(b 96
(b 157
(k 0x5b5ba2852b4feb294a9a868fb455652050d5d5535349990d5c3758649a9697894d2d2f3cc618e64cc9d4349)
(b 165
(k 0x2667b943014ad2724e8080aa85268beaf2f035a8612948ae046a124e034b46c36a9a0d6a48caa6a778580912869322aea59cecb21)
(k 0xa112ba9cbd7350cdd2869f8a9cfd6d46d51978329732f5649306b80b766615b5350c814ee96ff)))
(k 0x10a5984f20526799ba4c89635d248b159279222c9016ec443ad8a116eb5591b4994aad))
(k 0x41e77294cd0f45d3546d414249dc84799fa569f6256798bcd346c912b4ef8483fd17334aced15944c6d2f49e224ae428b850a7c87c85d70d))
(b 102
(b 146
(b 184
(k 0x15a52898c3622f3102eb40c102ad7b94b05)
(k 0x13efb23aa8a8275bbd0313e77a0e9595a166ef75c84999363295a83a562960b111fe489ee99a7685a0e7ea122669b88885c1c6926446eee892b44264e8ba368592683baddf31))
(b 90
(k 0x13701155a58a6888ceacc744ce2245ada8e95a84a0b2504f36916808a5e851136cad8ec642bafd3ce2214db6569de223552b40719e0275836b6ceb244979d68ebbedb31)
(b 178
(b 111
(k 0x1fefd224f309f7f8ce2c90252ccc424e680c14226128293efb)
(k 0x13e81194b3224ad36d111f65994a88a8409f17c14d240480a7df6988a493e99a15d7210f25b9126d82f829f65683c90a269f6509cd3efd))
(b 170
(k 0x5351127d1d4548e9824fc84b913e29a425ca13190fd4ca669087627d4d0cd3675ada056a0686fd22422269225feb9284eb484a731)
(k 0x10713190c24a12e4ed20e84a067dab275c9413ea17d972569ee6d9d7191024da628894b565114c64a445333ec50d2d053f52145c3be6688cc4a71d)))))
(b 62
(b 90
(b 192
(b 154
(k 0x404db5b559016666a1a95b64495afd1126d95a83a36ff090c553e8ea3645b02fb)
(k 0x4c622fd455073ec20aed928a67daaa98c74eb0fb4c53e29a12c8a93010a4bee2a3ae12baa2e8ea1e83a627789f4c4b9809052b531405fb6d))
(b 182
(k 0xacc15bab6a7656c951d36cef4448ea228491e60b841730536d3b4beda6e8a4b744167695a67594fce14bd214fc642b2ef85877ccc894ed43b689f7593331)
(k 0xdd9aa1681c14ad92a6277a0272c24267255cd05555fb113b417245c16da605033dcff484829ca93a6690937013b4eb4bd3e88a6319)))
(b 146
(k 0x75a2afb4144fd1b77a2a16652a2b05524912b64b094045296622aa521a8aa0eb377cc44560652c648293ea193298a1a77a2a8c8bfccd1945d49455e711)
(b 154
(k 0x42d9422b597fa02859deb2a07312bd4112b7e9fe2cab936e07091594c6028da12578b0bec13efb1651b4c49950d4adb4ec892b5fb292521f68ad1d3e4393216efb3bd2b46c999f680b6cad4154b21)
(b 178
(b 96
(k 0x9759465490db3b66679947829477d9d61037e9e490bec592cc994451756442baea273)
(k 0xae5ba0a88ae4459f6348b24ca0aa534d151725493244a2e7d87e9cd47267113ed05949d68aa1c989d6779524ca2ab3))
(k 0x1494c41d7514f9c2aaaca6da0aa4c24213217d972989ef190aca7d0592aaa90a22988b921d11565213f50329c741424dc65494f8768ea521ac9b5b42429b5b53e198a643c54eb2ce6301)))))
(b 182
(b 90
(b 77
(k 0xa6910bc8f21c7b414db1642c9de8895c3bc3e17a32889b64f0ef4055d989ca94a3284a3a7099c26806223254a456ae81f3591e4d8f60f41f080d0e628c9c2230acdd3389e9f)
(k 0xdb051a491204ad1222cbacdb04b5ca24388aa8893e448c1489b627829a94da415190da89374eb384cea1))
(b 146
(k 0x4fa1c77a226993e6b2cca552407d113c8ce8ca0a7b)
(b 154
(k 0x1723cbf4852bc1023f7ea6ca120a509b64295e909ec12d09829b6569ac242814d9423d8909e46b564469f)
(k 0x2e416e79988d64c49b1213ca927b385111ad3e06b3c9364ca6675cc4e147467010d31eca516e8eae4a13ae62439662b24b2ce1a53))))
(b 192
(b 90
(b 97
(k 0x911122db194ac2f7d9529f14c55e32db16405b6d4ac598cc14eb)
(k 0x5907c811a4893ac33898c055552459474677780f866bf488458bc596d895b947109a9b1ac135ca136f94250546cce178d6b691939471574ae0b3ad3e79))
(b 74
(b 97
(k 0x4368f05052b860a233577d9322c9d688a7cc1)
(k 0x8129482826cf3474fa222c9822aea53843cc34c1909a43109f3c89f36c997e9127d843466fd3bd01909d6852567da0e889fe44879c34b177846d4a2e9e55a203194960ab9))
(k 0x9b2124d94a105baa95353bc8145a230d1ec465161758894a5ccc6029093104149775a3a228b26e1a5327c2e53e569de3bc8b3ec8ea6c6b4ae4204dbeca122eae9f13e1e48b529124cb6dfae5)))
(b 90
k0
(b 52
(b 212
(k 0xa54c5091ec87484b3575111fa9894a7d9d65983bdf7094764288c34212b93c8d2779123be427da32e527c3161259936488409ac8b4f87f9df33888f6dd)
(k 0x24292a027310992a629aa022e632e544488a4a6998a4fa4280a92dd))
(k 0x8c53485114947fa12dd5247c84c5726dd4e1250877c2e427db94eb1deb3a3a98ab236d117e9094c57208da2dde339e4ad6e9430d))))))))),
(b 148
(b 98
(b 82
(b 178
(k 0x817ea3e88a466795451d72651bc3cd724ca148d9e677a944c5fb03)
(k 0x46cfd4b415b2d7ec95173fd290b9829fe679e67190a52a07190b97e892bf65a8d95e79c442ad864294a5c855b0cb9214a5b6832cfc8548ca5968214bb2f47c6f13aa53ae9b09))
(b 109
(k 0x7ba44fd40cb14b4a51fa8d87eb0dee7991e0474ebf54a1ec8f58a7c3f54a818c65c99a4eab41e2813dd9a5c922448969fd1b5293305)
(b 163
(k 0x1d2889acab2950510585a228b9f614d8dc55de71ac44660a90a2a889fab911591a4e909ce7ea1646d6d4760aad)
(b 73
(k 0x2066b8d9569d3cd0514a829ce7eab4a90e785a3e7d9de818c347c8cb9ca582ae42ad1f77a761ae065c89b8f52514c872ae0a26e8292421a818dbbdf6b1)
(k 0x1cefb2c4ad0b13595a91a22fd0fb589727395b050e77d90a55a068294a548fb39d114cccd40c1adce9b94b055c835bec42e4a7dc14ff38d624d)))))
(b 104
(b 161
(k 0x1195b53d414631171145410e7a1dc743bd924297e528d70d)
(k 0xa39270947410733848c68ec34439269ea1a1da934154d424d63dd0310d35b2505214a541c8c35a3a1ff6d434c6748f716d82a167ea5ae93fd094752715))
(b 115
k0
(b 102
(b 119
(k 0xa4c250314d1118c414fb40cfa3295a0ff21c4505244be10f053ecff29c7419ce21d93e5a89f3fc341317fdd62281a42a6830974e384a4a7e9da205332d4848eb032961a83)
(k 0x82c7458a0a3189f23e1a39873ae5067924c3de2a4261a98909419c6918e649a1c0ea918894a088c75165d08388a4422e2231a1a795c926f3))
(b 109
(k 0x1032062070d6198ca53dcb13cc8e8ff40c3ac167a7ea122063bb0cf3869cc3dd3a81952828fb3f4f713a3ac0d867994a83)
(b 101
k0
(b 107
(k 0x1f72516c06b40cdc7623acf38890cf4fb445ee731ed1524a3b99e268ed4c55d1ef15359f693)
(k 0x416ae428c281a0d1d03b1fc9d9ba3a077373dcf340cc603fcf472f327488a1279a0682a42c321d06b924c73))))))))
(b 160
(b 98
(b 109
(k 0xa513ccf18c20ab127922810634895a414911e4fd4250b555023d9327744446d221fadb414c3424910b19dc6d022453207a91415726b)
(b 145
(k 0x216632124788da5a4f468ee38cef4ed3342c35a4a98a1229c8d022165352ac499)
(b 103
(k 0xfe4105cdb50e3f87495cd652481294ee7123c1a4798d9fa27e9dc6e0af7)
(k 0x1032342d1f444fb0ab408d31b7791b24e91a169da2298bbdee1489ab111541511554e24883dd0291038a0636829157bbbcee4143dd0226a441f6f740a0aef3d4d6b9))))
(b 126
k0
(b 102
(b 58
(b 194
(k 0x116714542f8ce79244db23c8da0a56972669fa20e7513d1b1c73145d6245a1c40c933894a5c9422db033ed22c3)
(k 0x21cad555415243ed8627c5420b0361a7e889e613e2a98cf40ea39b0d224491e03ae8693095450f0d))
(k 0x46e2ab521d194c5254f4455ee933cc4c446d86515317993b119e88fa0e81db4c33f55596a1292877995031de81db4fb3dd265f))
(b 116
(b 90
(k 0x42cea2920a1d64a2fdb67723cef44424a756191e8a9e642d074549127af312d43a2f053f4a6a51ac0ce879284960a870ef3ec531542d090eb113b4a68383edef15444416468ba06889b72542cd6b1)
(k 0xc306d94cba9e8e67a85495a631cca586a4a8f02fa0e86a0621cb4f5548a9c352d4954a3588298c7bc34a54954d3d55a87))
(k 0x13d4b410ea9318e70d4c525107969ea8b)))))
(b 178
(b 82
(b 104
(b 161
(k 0x7510a48a3e449563a9eab948cef0ab48c692e9ea37a2241523465114e46f6e9d6c90692a9569e9da88929445234cd3d49dbaa5)
(b 175
(k 0x7ea329f505814441534729652dd0a9649564f9055c90552a0709)
(k 0x9175d1cfd3dc8f2130305d5c93f325027aa06258de5289e2731b4269a47a8c10ea9849ee08f5fa04ab2960a0915b4c2c92963723)))
(b 102
(b 119
(k 0x99a09fc4e941979117b821a7cea919744f93a3a96a99a044c4fea5067849da90a0b03)
(k 0x76ad4913349d3f4445722794ab6a328185d84a8c4a5475ca460eab552622848a952bcc999d67b93a7784fae48d32503274a57e85d294c93bde731))
(b 98
(b 111
(k 0x3cbccfb3fd4b4b5093f4a520a3c8617e93a665211e67bce4fb8dddc445fa3ede619b4b1642f45e36819040f2f330dba4f94a4e99e84ca455de655d3b7e99a819df31)
(k 0x77b148140c8d294570224aac34c51b4c9ee40a063f46f424796484ebf4f31fd4ab5))
(b 96
(b 111
(k 0x9d21c262ff7ea36779ea819e4fb4140f2752167e529eef30ca3e8d2448ea4c8fd42d053ec7f1f682c0cf32e83f5130b3cccd3ed0ac3)
(k 0x90a1cfd414850ea3fa0642832a164340d3a194c2c30f2468ea3ec991f6819d4891858652897c6ced48d310eaf71fb032953ab5))
(k 0x9890ead294f3)))))
(b 88
(b 98
(k 0xf707e9855a4293a5588911d4aaf2a4236fb1448d3f4e2528fb2b48d27ca52a6909f666bbdee3bcf746cfd1eea56dac41855a378f736cfb21491408d2698db528a52b469a753eb5)
(b 102
(k 0x2c5153f4cd2442c4868727e769de819fa7914a94a46a0bcc1855a66923374532956254922319e731)
(b 104
(k 0x21c9691a924ca32dd16c253618aa8290a0e7986eca50e11b64a049d26642a82758ca756798ca5)
(k 0x15a39a1ca93cc7907948ced569326b03a9e44552340cd69d2956a11b4fcfb358f562439e69f0f38d96a7e84fad43dd5a873ccc63c8274b146a7c5aa4643ab4a135b04cf))))
(b 98
(b 111
(k 0x9ca74f34fcef4c52d1f67a9ee335317795b1b03cc6c4e8cc14fd0f5a4a5a8f95a77a0a4164b09)
(k 0x14a71028bbd0e64891bdd053f50312536d379cbed02b12642c505424fd4094a698914c81f5f6c3264b12953eb5))
(b 96
(b 74
(k 0x1ee793f4f33bd0513112c567aa0638ac4db264a509d229722a91a52932b5)
(k 0x1155a8467b9ac588452345540c651d440e7292a9298ae49891a8c8f5414ef3ee72b13590a5490c3d62a619ee7993f454b52b4b1081ae67e779624cb0e721e6b948cb10b576c0e6263))
(k 0xdb2c4ad1ad09)))))
(b 184
(b 82
(b 104
(b 161
(k 0x631d42e5ea9f0cea52ae10b52a7d59514a1a49ee6dada69088cf4c25ca664989e93d0952a16ab192eb091c14b52a49164a161225d5c93342c4a4b2a0a17053dd4add)
(k 0x64c6d0510564a067590a79294fb0f78da228489d7d8e748ce32960a81a8c275d68da063d53b40d05739f707))
(b 102
(b 119
(k 0x445727da46859749d0757f9ee810993edce8f8ea7ba4c979e6829eee305779a941ef218da7e3ee5a71a0b03)
(k 0x7da74a9081c1d72919e4205729194a889c62632d81a8c0889d6af3d5c91a51adaa6a467190952926f3))
(b 98
(b 111
(k 0x3fcfb0bc370fccd3cd0513c51d6d2e94a3ccc3274cd7aa7c7fa5aa699e849e67b89dbfd116e95d03)
(k 0x1ce81294c31a4cd0eb274f652855274f73ecd31a48140c28a94ae478992047d2b5031a4792953eb5))
(b 96
(b 111
(k 0x13383b9cf93eccd4143ed032e9ee5290a2771b4ac99215097ab0c4f4d24281a51684d25eaf3)
(k 0xa903cc0cea349ee7d93244b0c610757a9ee81a741d53a8191667a0a7381d6c3818d275264f2ad214a5))
(k 0x1e4b522d31294f3)))))
(b 98
(k 0x36c9e4893a2193e2acad27c476d04fd3481375620a6ced02f75781baaf58a04695a9ac58a067f9ce7c87bc2d0356848d0252abccf2b53f2360b25)
(b 104
(k 0x13b10d054b422a3d35a3a82a5a6336d2516d838b12947518e0a569b6414ad67a4c16a96c1cea7b95a6d83a94af31e418d924c9ac0eaf364b3e0add)
(k 0x398d6b52b41e4e6568ff5ad293ecf558932679e69f0b1838432c52d08c9340cf2ab))))
(b 98
(k 0x11b3fd0526256a42fd2528fa0a6da5afb1f67f881a04fb32458bfc8d41e364fc834b448e2a298ae908d6ad3fdfae908ebdc497eac64e891a06ad29413d1a52ac63650916f9)
(b 90
(k 0x8a8b46b20a9b9fe838e92acf7919047d294bf06b3247536c7d5893a699325086da0a293b54a7fb04cf105b69ee7da727f9da2471b33d1f15b1523f0774a3aaf)
(k 0x25aed9894c4f1acc121c8b27caf0ad3b662236e927cab918749f227ad476abd0539cbf83a0ccf)))))))⟩,
⟨(b 94
(b 145
(b 184
(b 108
(k 0x20273434468f24fcf40f2934fa124596cab)
(b 164
(k 0x14269234476b254aac8b2643f18c90851d4b053ed5350a0610c7320d9a9f052c6327aae3a8aada8490627a1f1049b92224a423d89c230bc3720d3e93)
(k 0x295f69e9ca9f19cab24c406b28e99e3dd059ec44c5)))
(b 178
(b 188
(k 0x129294fb51d034444cce5034cccc24499a9dbf4ef0a5a3bec8e9f264c508e8898a584852854a1437f3ed0118c8f67a1c14b337e9de809f6b3)
(k 0x2a228e52bf4cf94a6e66a1caf56417ea2bcacc33da5239560ae8ce7acf2f94a4cc914144f8c666d8ec311))
(b 154
(b 188
(k 0x499f634d1c4f85b43a2e8084e10b330c6693ec8ea508391e027da0acf20e87a0aa89f6b3)
(k 0x10f456c28712b52927092cc26b0f6296609f82c951b4251d26b29455fa26ac527cb350929495094553b475354999af9))
(k 0x27d2905b5358296a4241c253d504ed4740cf90cf5fa76a0e798498ec443054a4f81e48e9f17d0615652e6452d2e3a5988e84d092cc2f22a9f17d26f9))))
(b 103
(b 157
(k 0x1c27121c204c2953143853e4390283030a7d9e5598a40c9425b1942455c85c22ac712352141c950318e451b192290a0e6293)
(b 173
(b 90
(k 0x16c673e52521d61424ab4a5110ab7cc644b5068ea4a949224b642e1)
(b 69
(k 0x1e45b20c72c52ad430e94858a08f9ebdce520c6767afc3f64a0daa527c817b850a433d72811e429f2ac392050661)
(k 0x2042057e70a948d33c1862290a32dd314395022eabc228ba4f8a288a6a5583c8ca2ca1c9f1454aa1)))
(k 0xc6397fb140d2ff4858acf0c2a524a3c9a60fd88c95154a61680a628ca428d9e7431029095e6e9061cb0b1317fa42833cd2650835994831847b9ca418833dce530c2d3ea9)))
(b 115
(b 82
(k 0x8790c150b455093fc33df2a0a1274a223a4a92fc94444ce43c341264f18ccf8898a90c6423852a4c990fc69334a1374ce0b2a5204ff224a93ac3f33c692850e7c98b31)
(b 110
(k 0x7fa54a522a3790f0d3e4f73a51d4f44dde6859a64494275a420b6812359a2233d10e338c62fc55273109896ccd439d22bc93284cd1cd66e5)
(b 89
(k 0x445a6e12c4a1374e51ec46962cf264395823786f284be9311139899bfceb336628482da4e3205b6e97cf72544d1461a0da93335cab3)
(b 159
(k 0x674446f20b214a487121498ce97a1a66b841e73d3dd0b17d2605b59a55373ddba66cc44c67a8495e6688aa4ccd3ee42e5)
(b 173
(k 0x2fa4cb1125438f64993224c8772a844f5ca928f261acc21ec23c926178de2849370a32a5049a95c22967a948a5284b3374cd2c68aa5293928e9455ca67)
(k 0x1426ed8c1e49549a02319bb4326e92a17331e6cd28692a6e9992a669a659))))))
(b 82
(k 0x262ab22c415fa759e67f9f67cb3ca926280a76a594a49a4a08661968309748d1a43f2969a9f)
(k 0x528cf0517cab4ec325f68289a91049c152d1c53b92a029f2dc3ed3e9da168ea5a24d1d4b4ab2360af7)))))
(b 103
(b 154
(b 173
(k 0x21cd721314b708d9091e9f1214fa4c6096e5792652c544aeca9ea3a4f8c114c4f9268aa3c5f90a325b092bf53524df22bd2d257154d51774852abccf13b8aa1630a7d174d5414ae4283)
(k 0x1273d36cd34848dc2c23687679724595e1750b4f81cbf43a5fe90c6d0b43c7ea3698a0e879f2933d51252d4c43df213e8524c4c6aeb97fa4269877a7d313a4c185881ae4af121749f29330636a9))
(b 148
(b 173
(b 90
(k 0x2325b4851d255290ccab14b8eada8aa125e99e96a4a5f13e558613a463030a7e776d4245a27b1b4960621852d3f2d4e52101cadd9eb69d33d4a62a83)
(b 111
(k 0xc68b0a1c75567f2f43f90e459acb7063558d65796e45a24a197a4595e4f81a68e9f2f45f284ab2dcc222b1151d4343d1283)
(b 104
(k 0x41c8440d3d204c2219129f1038daf51d)
(k 0x819129f21ccf294c123c529821ad0d18d2d061a691285a0652a0d3e21a810e4a54446355823cd244d357afd08f5e8be3f9064387b9ac2e91228a0ca54f96ea1))))
(b 157
(k 0x8b9aa7abd40c87204ab0872e8ff4f956a107fa0e5e8591a81abc52e164789eaad15485252f90346d15484912124253e9a90231c2d0693)
(b 177
(k 0xf33f4ff56d253dc225724091a5091e13d2f96d2640cbd0eda5a369341aa44c5fa54898bf6927987eaf51d928349cd150ab34a4cbd7b842b4d4b1e4ff3f4a50935591e1ee8d9853e9a94a679a50743)
(b 169
(k 0x4f99e4395743284509a61a53e679576324420d12109548c68317c7248a4c4a543475073c86155c81548a1bf4f74bd0f13587a128ca22c193f8aa0d12b9)
(k 0x27a8387a4a869227b9fa892fc34841a86d357956454f9424593cd26535fb1b40d07)))))
(b 88
(b 190
(k 0x48420d3e5e9826789abe60a0db4fa0ccf304ab909a4eb0833497a1c91a5590252a1427cd2438727591a484e967956a11214f98294a32dd1154490e10bafd0d0f749f254a0a0b6572ae4293)
(k 0x3ad412f49f15c4f9ea9e94a55be4af24c419ee559d66994a6798a7ac847e833cceaf284fda09ba10642b14a127c5b3f4ab9883d61eeb36d05296430d))
(b 156
k0
(b 184
(b 164
(k 0x8de0cbd12b449b60b9b6a263681d4c87a7aa5a3690d0c5353e4997a1355edb50350d0f41d7305)
(k 0xab0b9828bd75d04f524c570372ad72528b91729e8dc472953e67c441a4f52253e46ceb424a5314ab3d4af21))
(k 0x1fb055242a53e55831ae4dd2acaf82c44eb07ec2d1222af718d031de5d4055382884a7dd7211fe10eb9314ab27c37448d21feb95486e99dd731))))))
(b 115
(b 82
(k 0x3a51e69374b108cc15213a4873ad1ea105f8694a499d24793a50adca90a5828329d617a434114b11868673244b0fc8d24cc534c8b05c4748632af)
(b 88
(k 0x24249a7a779226ea9424ce5126929caa533e0a759b6a1025a8652379ea9e93a6e9dec52c47788e748ce4384550252bbc91709b6af132679d27090e1e4e51b4f93a4f5498deb7)
(b 148
(k 0x5f10d45817dde6f1ad054441c50ea53196eaf14ca133cc11cc0cea1529de4546f304d65b8444b68aa3aaf284be93)
(k 0x43c14912349913250adccd3148299a3ec9136c871ac03f219ec154245acc2ce2a12182cf4b7060c154b153d45c4c14c62ab3299052fa528ca4c10ea5238ce2330536cb7599d2af))))
(b 148
(b 82
(b 96
(b 99
(k 0x8dc142534d4952b1345afb)
(b 165
(k 0x90c650d2cb254a449eb2a5a76958b91746f4952b2168f4d0694686124c6f33c5b2d)
(k 0x95c14799fe4851b234b12e458d2e0b291d67fa5aa5cbc95aee798f27fa1311036d2c5d8299a469133b0618885558a5e8d912838169850a368b99350f4ed1b0b)))
(b 126
(k 0x264932348f0fc7fa1e769e67e88f464595052d1be0abd)
(b 114
(k 0x42c414de94ab24a8724389317c595c953094ec40526759fe8d94ae910d4d4722ea0a8594a8b0cd2e89646884c14fb134de5292d414e929282c25264f)
(k 0x2a4b91748d2949921ca4a9a988b9414a97484149b1145aac4b))))
(b 96
(b 70
(k 0x809bd290de93455111267dab6588e67120a8ca1a968e688882cf4171bd2725126888de8a91af7055829d68da76168b97f92295)
(k 0x1bce69e92a6108c892dc4a90c3ed4a02d5896c6f9286f4a8e225a4c4345d1bc8623c8b3accd254b724a37a257a47))
(b 110
(k 0x7314c8f25417d113f8f239a4d0d)
(b 89
(k 0x52a22ab0d6268a5bece2759ee4aaf47b982268fe1f6c1388a4ca53d454d63ecbe93)
(k 0x7bd8cf319c2db154f412e2a8f0bc6b1bd2614a4721c12a5930a3c478ce5c896935e849ae44f526928fe6723c895595f05)))))
(b 154
(k 0xf94144ca1e8b93d82994fb023d1d3e6790e89049df682be53e59c643e53ea098245cfb90a964856707)
(k 0x41ccf3127d094841755652a42578fb4f92667c648a9f243a4217a6f24d1213e43a8298d2d218389899e8729483c861a484ac98a24d3e8ebe5412accf8ca3cb3)))))),
(b 127
(b 113
(b 83
(b 159
(k 0x10b3ace344c1354e34852405d66c96e54cbc38e0234a2637966db10997a2a8e966fb2663cce34ccb34fcd22670f42cba89)
(b 180
(k 0x18d134244ce266dc5cf7364f351c8d16e5a8d22c9230b099be53d7fa1679b7c5a9828989e4584be26691f4b54dcc6e3)
(k 0x1f65d4c4a738ce137c573e48b9ee6f836c24c197912910fba39c614e3394c6340a62b72cc7f9be84a2e4687cc4d01424910c62ebfdc6db)))
(b 153
(b 163
(k 0x23248c04f92dd1547422c633496a5bc44ef)
(k 0x424d297912404f9224fd3ec8d245b6a7845a646918c425ea30509809fe6a8f5404fd3fcc73f889944c5b641a02409225b8f952d0146e3278a125751d2033d44e2303))
(b 146
(k 0x7bc2c8d264df0697b9ea80a12911096fbbcdb12d8c8a0cb61303)
(b 147
k0
(b 160
(k 0xfb1bc43e2e7ba167da0487a2a8496ef521a7ba5e779aa4353185c4443e7698a366d887cc5093ec7dc6e5b03)
(k 0x2a932ef0c66a8ce81244262f74bdde329b6889329f9f622adb4652d244ef4460669031b6d0b979ee7d96e1a4992d4eb46cfb2224eb6cb781bf48d))))))
(b 101
(b 83
(k 0x1deeb43d1337cf745cfb16e6ca1e5a9227d9df0b0b76f9322dd3a659f677bfc44469234ef2189a2a916409f6f30ff8b90f3fd09405be3c6163fdf625a45c4509205dedb)
(b 146
(k 0x185066bcb45730443a522ba12ef)
(b 132
(k 0x10330a44205e67f8bab7264fb081c75f2849e67db6c2066595a128b9033e5093ecba4cbbc759e6859f67793216e32c0c55084df2650283)
(b 160
(k 0x364813cc9936c46cca87bbc2625587c2cfb083918b7408ba65a5a348cb7d88db1ddef714b84a5a87a166d8f54b4818d9ab03)
(k 0x1b455144779f65d1116fa64299b6659aa81111419de3bcf940db6659f669)))))
(b 95
(b 153
(b 89
(k 0x25e3490313224d92648d3ac425d67547c3e65e7b8eb1b40c2c8ea0d2814a8ca7b98333)
(k 0x4ccea593646905546a244a9ee428ea81a042c9b681a3e3e88faf44117c999951b418419047d47c23e7f0dcff319824097cea99))
(b 133
(k 0x1d485234db24442dea37b7469226349ba184f7214551d5e2739f681)
(k 0x816b94e859fe83106cb1e2849ae424e781a44b71663c5033ecfd05942a066fc2c91408d71ae81374852cc6f1a4914cb6c7aa063a9f63dd033ec754083a9042071b7e8ea7d3fc3aa4532c7)))
(b 89
(b 91
k0
(b 121
(k 0x2ba8c3de5e9f9e70d04cc34ea102b57b9ce20e06d711793a3e46dee799cedd)
(k 0x19d82853546d22d1f1b6479ae8f9167505d1a8ca6ba3e35cc122ceb1b0d74edd6e70da3a88d1d4f3165c66b8ba1d423303718e33aa266ec6c4bd0a6eb9d02b5)))
(b 93
(b 83
(k 0x196ff47cef4453b0c221a1245966db2567fb9ce30ea2c9027d9d69591f1319fa3e9b97430996419172f23e27eff4f537889d5c61c67f9856343db6fd)
(k 0x2d4458c61066328c71a2cea269ce3292afd30488881c3cff444c72d4cb48dfa939d66d))
(b 91
k0
(b 145
k0
(b 109
(b 83
(k 0x1d67b2346bccff16e0637ec451f35ced2cd094b4ea879970b0c265873c454b45cea7d898bf50918d6e8111131af684a3a8f89fc457b51d1f424b744de6e3)
(k 0x2348102233f29a2ca3719026e9d4e740cb707bbf50210b2ebf4e73a9126100bf114b5fa75236167da7e879ce6d))
(k 0x44bbcf1a19ee55)))))))))
(b 91
k0
(b 121
(b 95
(b 153
(b 75
(k 0x23e8897c833fca6a162c699419f61554e6da6e7f9ef270338ec823e8a64053d08c532f94e08c9914d0733)
(b 163
(k 0x5bcccfd040cccf2449fe2a9313850715123939fb11)
(k 0x8abbd1736cfb3f40fa4097ca75b8ca424849fa75a168a955193e5063ca672f1339b9f677877aa4fd184aa3cc7c4ccb79b9de538f94450922d19419b703)))
(b 171
(k 0x283014f52d475234250d444db21af13dca91d4378c63aa123e90e0ce6341abc434c69e9464f50d41952d7)
(b 75
(k 0x3b4381d90cce021a1e2e5f1bc80bdca729a841e5ee31906af26431906779eed708175a168f9de3782fd4cf720dea13175c9cf54a50b47e46dd)
(b 81
(k 0x11b48d0b244d92167ea228b9bae736cef117489966da76a98aa7f912889de42c353f46315646f7)
(b 93
(k 0x2126f18cd720d234f429dea379cedd2160ce551f47aa227fa0e5e0831191bf4f1)
(k 0x8f9ef271baff48c3d5ba22265154f109ebc636f72ebbc7b9f66d9066b9de1b2f7889fa0dd2fcfd2b45ca1364f1088bf4f254bde468d))))))
(b 167
(b 59
(k 0x339072f4148dc0c9b8ce6596e82b8c184898f898bdca718d6e425114552d4150723)
(k 0x264719f636a1682994b50d47916e6d976418d2106eb46d113ecdb1a4a748cc3030db5a8da308384ce7920c894c646f7))
(b 153
(b 113
(k 0x11181a0cef2dcdb1118aa66f7)
(b 101
(k 0x7684a7520d111952f5bcf7041c251f3bcea6d8d27bc9c2ddee0ff1d21cdd0a6218f6833acfc47e0a97a4e7b8f72dc5f9f8f34151522b113e50940d0655)
(k 0x40c4f49a29846319d427eed4446120cf74bd273a883a5f2925e7aa7b114556f3dd0513185a328aa0ab6a6e7ba1253c7caaf3)))
(b 146
(k 0x6549e5e7aa453f3cd05141829ea489d496a2a989026ba92a0a3a1052aa7e93c8e32809eaf7)
(b 132
(k 0x13d819f686c6cf71d4a30ef40e3641a467daa422f0d20d3d2ba8bbde227dbcc1d67e4085518c83918f14746328d0d20e0705)
(k 0x2cc7c652dd05246549227a9d436a9699a4e8d9f67aa02f721a08b1394d054883aaa56a7984163f2d6d9760fb93c54445ea96c6c96c14f315960a828886731c35eef1))))))
(b 133
(b 101
(b 83
(b 180
(k 0x21ee33bd4748cf726687c2c5a9de899da91a1f1f0e37b96a41adc3cdde85a665a9e420dc6879b68996a5798c20e9278a26989ab09)
(k 0x4256e488533a84a60285b8d036da1c80a9279a260ea834f50d475dee11c6859ea8a9ee81889b8d0342e1e0a71d20c633de02cb))
(b 87
(k 0x1667536c40a0684841a1e22af109438aedd079cbcaa5a9b60c36d2d4db81885a1c637bbc4385de6d8553b4f58f9ee81898c05036588f954ef454f136cb522af740e22e3)
(k 0x3dd113d4ef12f789ba50a3e2e9b6284db3a901375be205de0caef47c445066d8bb0f222f7106298b23bcf73d515464e12f9d5c69d)))
(b 103
(b 81
(k 0xdf40ce706187a0a4650b7990981b74a1103829e68793af107799c8b53a0629d1336e1e36d0b1d461799ce85)
(k 0x1e3033d51339cf32d408385a75e2819ce799763bc5dc0d1337d0a63284779e20f377a14dd42ca17a882bc50f214e7819668b))
(b 113
(k 0x85916349f66e9be50a742068b418a72262898dde2128b445be05333a9cb507b954a631adc25f1d538b2a49f631bbd0285111819de349166e9ea789661115799cef214912cd028d)
(k 0x222e3204e70e72ca44a12bc36c814461650a061028d739f62223a94e989070b22ccb3ec116cb3a9c253b8de685))))
(b 79
k0
(b 147
(b 83
(b 145
(k 0x47531464848c64d9069ec44b3)
(k 0x59224fb04c613015ba7a8ca5a11275c2cf53e5433ec9b370ef549227dbdcad1f619819a049b809094450d465ea13377c25196ea9c425c28c9166ea7a40e6296831a24992a62283))
(k 0x34ccd53104fb0ba548d2a13ac41922dd16e509ba444632049a20231c45b61ea634c48122cdd41a34424fd40a067ca5e8c9427aa22ad))
(b 83
(b 153
(k 0xf2ff3ed07425130c660c3c3e5aa18e627da265087960c5494a3a9b9f29e8aa98e2287bf43c8721695d4c48b2e8c62268b13c592226313f80b04d333)
(k 0x18dfa809f2994ccb305d564de59bec202b3998692655318d1388bbc7c9534c5fa46a3303))
(k 0x11efd065349ee3f457d5334a267d9524c9ee65718694553d81a74719e67e83e4c6e33bcf187a026e854b8d111b4fd7b89eb8e068d))))))))⟩⟩,
⟨⟨(b 132
(b 110
(b 81
(b 94
(b 196
(k 0x85aa50384bac4ed46fd3dd1539cff08ecfdbe858919dea9d350d84a2a7ebcce9)
(k 0x4b41befb96a2a798fd44cefa6c24f74453d0a37da76819ce879d67f8878c69fd34797992b1911b779ee06f17e128db7c6321d0b799fa484f33f48d97e5a94309275f70d))
(b 100
(b 178
(k 0xe67929a3a9d6a3174951d6870eb79a366d9eedf13346de65893a7e9d6fb)
(k 0x1195b52d474848fe2b8f639a8cdf0cc454ee8e8154eea37d9be5314d8ca628891979a1e6f90e07f231d5311d6df06a5f93a71a1e1283))
(b 148
(k 0x7708dbbe125aaa4e73dc9f2c448e12cd274952847ba1281851c55fae309f8694287853646a92fc9543d0b849faf30a18c96d10b3ba8cf31474d848f328e1afb)
(b 160
(k 0x7593a872841f64f5097e589224a94ce9079509462fc9d2550e8312d4392a98a2a9ea167989aaaa7ac252d4651518d4677)
(k 0x37c5f21e1227875aa45f9892a236e30ee3a89ea32a4212b551a1a49a5a4ebee3283)))))
(b 87
(b 161
(k 0x9ead50f3e515464fb136218ce299e24194e2550f8dc3487936a39de719f678a22284831dca73adbf09)
(k 0x21e54bc48c851a0de27c891be53670b3443e328692b46cf53bd4d37c48a372384bacf713f4e99a819f2e31525093a454df8d9cefb))
(b 75
(k 0x10338d3a913ecf321622af17da1a9892a6f9fea105351942868ef385193cc892fcfb434a14d922419e2cd1363c94e3b946b5)
(b 147
(k 0xcd01fcba937f90e75aa49d224a129c26a77afa933ed2d84a22819eee1070bccff4c4eb29d520a92e99a48a6ca74f93b0d)
(b 153
(k 0x1e5624abc45f20c9b334912740c6a3709e64aa7a9f09d2c51209544c25c28ea7a87)
(k 0x36c9f4d92249ac4f303ba8d268692d46ca74f440e628dc350e4aaa41e2a343449a6c9514ca754870a84b5087869c279aa5f65d))))))
(b 109
(b 96
(b 75
(b 161
(k 0xc33ecfd1e4f745d3f2167ea12e3)
(b 119
(k 0x11b40e5eff3acfd0409765e81870cbd4740e36fb04cc6dea2229b7e9d67fa070b212465159f9f68584fe5b194c5258188cbecf53ae367081fe632d1dc51b85493adfae3)
(k 0x71c251b3dd170c6359ea2e9c31510341a1a7a9ee8b9fe35a8d0b090bd616819fe9f90b7e8f2e5)))
(b 171
(k 0x38c98a2e7da3274cb51129ce1046cf2e3618d24891a28d3f30c38e32869e59a4c4c3236e528d3b3b)
(k 0x7db8caa4e9fa72986859331f12379a164e9030f1fa1fa9b394f945cf529dc61aca330ce57dac430c5148d178d84f63711454cd45dc67480bb1961a2a70c6df6f7)))
(b 75
(b 98
(k 0x859c67720627909485f648a227f9e62629b53d198594e81)
(k 0x1f69d3b53f424791c6f33f52d304e5096c0cf222b033fcfd42dca888ba42d3b4450d4251f1bcf93acfb1228da127c885485f61fa81cb4ed85a05860c7113ede69b))
(b 82
(k 0x3cc9b072c0d9a4493b1e57e3cd4e2365504561bdd094fd0f51a0425efd518a7076c2cff978c27da14352fd864b92299)
(k 0x40c8d26497304538254cccd3ac2fe1af34d85fa5a9b236a33a5020ed4d94ec346d3291))))
(b 107
(b 121
(b 96
(b 69
(k 0x22a43a6cc31154990ea713d988fb869ea6b1fa498ea819dee5)
(k 0x1f47909230c711ac9d214456694e72891bf50345cf2e30e98194e276794cccd3a4d643886a8c7324ca7395f6810e37f91b456067c9ea86a1672824b0df675))
(b 90
(k 0xf2e3244ff45cfb12384a0685a2e7d8fb8dbbc8b872a2616669334252747d170a784a071542ce571896b95f675)
(k 0x489ac28efb6da06334fb10d7d8c71b77a8c753947e9f653849606a329d0b71a363392219a5310944a9c671e4dd244a91a4c126dde109779ccc10ef819f61dee5375c69b3d4ea87)))
(b 153
(b 116
(k 0x30a65092546b22487029cb53d438a1224794ec8f264fb25526f10f2509f61fb0b44826dfe7e91f1546d32e5)
(k 0xff4c9de77444a72443190e1deff42cfd4c9f688a6c238ee50a321fa819fe51104911fa7fa64a13ed3624d4e9f))
(k 0x5149bbd1129c9f20426ce53a95286a327094e4490251bec395367ea061ca4dbbc3c6164d9f69940d8251b6c236ef3ba46818db08abfd0398a1aef445361f6774650d40d3ecd)))
(b 98
k0
(b 153
k0
(b 115
(b 100
(b 145
(k 0x22afb42cef43d033fc185323c9f6fd01e5ff1949a1a2470d44c8b13784bed0f3f502f3)
(k 0x91a04fb0ff3c8ea50a64ef2067da2212731434fb09398bcddea91da2330342d0d0919de774c8ea46a066fc25d603949b7c6f9d681235e691))
(k 0xf1264771ec0eef16da4d111f685830e5e9940cdf45dfe889e625e994446f3e51740d22206e53cd1742c349e6fb6d83fc8784a2a81a1f3112b264c30d3e5de9b))
(k 0x22ae53b92e631f672898bfcf13ed093ba229327c435de4693e4c8f63fcfb40cdf49a3c40cef1ca16919f623c77244db49a220b6693ec891fd3e09577922ff3ed329b)))))))
(b 113
(b 90
(b 148
(k 0x14b4ce2a66bdceb13d85a12f30eb8d8eb20d3d858d281a1e7bc0404f41cb51d84816e431946d1d80a06fb)
(b 94
(k 0x27ae91fe7b94f113ece54044f5ee7d9ca80c8407cce102834554e8e91a236fb3cd971909e9ef01575210f880c6d113bcf3474b68482eccc1f4450941869224eb364a11ef4b4852f3362b31)
(b 124
(k 0x1217da2281cad0f42c1c5ee178827f8b253aaa9e820bed064ac6494a0685a427dbac859f689)
(b 100
(k 0xd6eb80a3b31424f51495b62a94a3a14911e15557a83ecba792a40ab017d89a691650719)
(k 0xdd3d4ac085348aafb4448d2ba63195246b19cc13ac90912a7ac2949d69e93d98890c54f33acff3d6328f)))))
(b 125
(b 148
(k 0x14777c6d0f23af90aba5a40c25068ebecf7040a0c6f7d89bbed3b8da1e48c0484a0311)
(b 94
(k 0x1f30f434f74046f023642eb32e5a6d89eb2c837ca770309ecadf28688146def11)
(k 0x63622893acfb0f52a882348f388a6251d117cc64e9081c85d67ca7a4482422f23a0c738ca3c889554f5197aa5a6ea2a8e9d2779d628f197d9ee3ac9518c6b10446e3287a0e06cb)))
(b 146
(k 0x3cc83404ef3ac8f40cf53fcc10ef88a0644b2c1130d79a12819ea08979a05030eb418e68dbd632a7)
(b 97
(k 0xa751de67f974385e66f364405e67c9ff111192a8afc35c24290d26ca5913190838cb84ba20297a96e137bec485ca4794e2968da9e329e9e6f5)
(b 83
(k 0x47becf532c8ca02a71cc953ac40a227ca6c4c5de7c9197a9c27b9d683061c9d0f42dd67c9ee6d8831124048941937472046f0a78cbd5f7211962025d20536729ea1f25d4448d1a5073d)
(k 0x95c0cf54250150d331df0b3dc1c281359124188cc550d4252d1cce5a392b81820e972b225eafb))))))
(b 124
k0
(b 110
(b 97
(k 0x93799f239a1a53cc4f50f587a36e505b4f5e67c9f6e1)
(k 0x1dc8129c79244eb1014d94e3848f3ccff1f46f3d4a7428456629b49898a96e544d213841f30f729c2809e67acf4eea92540812d83e2391a48cc5362033d0c649a031511d11709eacd))
(k 0x1e6a1264733d4dd2741f6a1404d6219ca2d8c64294e7a817542d5395314f4e13ac3d4f284a9c0b6511aa2a9b499baa9))))),
(b 82
(b 96
(b 171
(b 153
(k 0x13184cb4e503ac14f28d93a0ea5529c9d2163490c4f96c64e1)
(b 81
(k 0x3cc653b3850b11990a163dc142774b3aa42ad)
(k 0x8cbd55a75335053acb9043c9353425333abfc3ed0b3a8c66280d4eb0b3fd5a7b9726110b1e4ea7d9c21167e1a8fb7b8798283adfe7507ac650d3a9ca98c2d5a51)))
(b 153
(k 0x10755c968fe9b0862c93636c3c4f622879faf709b6293a9520e0772d70a161fec1cfd0b166321053ca1719444ed4253675)
(b 177
(k 0x613ed3226d572e4814c44997954464864ec3c46672508f256a22989124e972f71353d4818ca1a94a4a90a62889054444363e8ca1288a4a72a625d4d89cc34de75)
(k 0x79c3c3d50d184ed7fa3284cbd1f275051e62e9ea7b8f53dc87a5e5d7fae455c810849928525484f34ecfd41c2331b2ec7caa21b1b3d51f3cc810ff84a0e7acfd053a89cc35eefb))))
(b 102
(b 153
(k 0x4269b050f2628ae8494f1907f13e7b110134d9da4f4eb41ca77885729c4313e332d)
(k 0x8546cff54ca14bc511d50548c3ac2a192f13ee363889886215145117fa0b0342c9911946d728286d819d6918c64c87f29c638586326d09524e17d9742787526c43184ad2f9c281))
(b 100
(b 111
(k 0x13b86a327abcd214cd2d4250f40c94a768490d88a4a8ca068d9da7abfc888ea818f27b84b5fa79a4287a96611c50a76c2c2aa8e889123a99e3ca0705)
(b 93
(k 0x13a849da770770edfa3ed3a229da0c49e2d8eb1f67fcb4ad414aacf)
(k 0x10ae31f67aa120ab0546d09274798c9da889ec4d4ee7a98a85875c24c53f49d3b47971a221117fbf51b3b476c0c9d1e52f0c9416367fbec46dd63c9fa76b8d9e75)))
(b 94
(b 75
(b 177
(k 0x21a36c0c6f18c319ba3b8968fe6281)
(k 0x10d7988182a222126f444817fa423cb249da0a8da4240c0c12186c6d9e40a067fbec92a428d88297d093ca1e07b8c9e3053fd294850343dd622270cb505395fae3))
(k 0xf24e8c6168ba7b3ec2a8f6218c644b246142c114559d83de165f4483ecbef7308860ee0d1ed0910c464ee98a130b62a04154e6276f33ed0b308b621855254773f8c699))
(b 98
(b 111
(k 0x10d41ce144478882d1d2d8c9fe85a226e9ca571052aa06969fa7ca121e31b414ff2e9093c50d409dc97)
(b 93
(k 0xcf224eb425190409d4864ea121f70d1f6f14165a77)
(k 0x3ece10438c9e27ea12c94a4154e343ca281870955f694a0470a129088cbacae9887e3f9ba3da162055b4cd1f40c78bac789c2fd42c9e41486bccff07fcdd9efb12d27c0c7b1e28cb8c9dc2cee75)))
(k 0xfb4c48112d5cbc4e34a4f54844e88fbec3dc0e367f9451e52d829e719))))))
(b 96
(b 94
(b 93
(k 0x2627f1b4b11ec6f0913a8de3b912630613d8d644879cc4fe4081047a2d9fc612c4ea4308a9784acbdfe71828cbc617e91f7da0a262fd3ecb147ceb0fd989ca8cc2cea73)
(b 153
(b 75
(k 0x2630b1221c2794649196a16634f43ca227e9da849cc25aeb8c9fa84b7410e2a8ea0e949f241636859e687a420e7294c5fae5)
(k 0x2445d1fc2aa067b92a810aa1033da16539544d0d4f7254a20ff2f2e87cced073151b13445676fb4148a79))
(b 81
(k 0x13f2cc7b1b45d10d9f9197ba4a70becad010e965d3aa069883c8546d155ef0b)
(k 0x7f9e65e553dca12441cb3b828c2144cf27610cfc91385fe21a7fcfce154c309fe3c9225d7d9e60e5555fa413b50510f2ea06798e54660a8895a6d25a88a0a31ca61675))))
(b 100
(k 0x3ca440ab15729ed030ec7f09948479455116e931465ca489acab05d2a9323ece326475384b275848c34e53860673)
(b 148
(k 0x1f681c353d4b47b10338cfe408f64891212584bed15434992e4eea30879757291a0a0eb2f7d9ee3fd1d8182cc251528d5d7198c978de4093b1ddc63ece34160673)
(b 154
(b 76
(k 0x2e505204f32644167e7ea5a8d92d46e32fb081c65f21327f1d46d2363a93a7b8aa3ae313b60d039891b4b6330b)
(k 0x3cc6440d19155c67d9027f9ed0b16c18cea7b9028908dc2c8ea49e60fb97c351f4143dd05a7a3f0b448a4b8d1b4160e0ea40a530b569033e50f3ec7a9f68597181a531b3ce326b))
(k 0x1311d442dda7ea650922a82932b911520932679d6133154163226612fb1727f89fa05f64c4f74167703)))))
(b 75
(b 94
(b 177
(b 71
(k 0x9ec0e0a889e45360a88c24f315986a1294a2231bb43b6067da0a87a632d)
(k 0xfd56a1e8147c40a3e8880ff2d7ea0a81304f147f024104740ca416e6260a0a8fa5a2488a17cb116cee379d62625f444f1464c699))
(b 153
(b 194
(k 0x28f05212ff46d0f3b503109ad9da1f7154a52f465fe78a360849b68e1f10d31819e41fecf3b94e378a6b10a71de3290a36879da78bac3ca4a3f8ee0ef3f1ece1264889fccf9894efd)
(k 0x11572c0cff1099284fdd7193c4e1a6a524667a0f3193e55b3f453cf32172890b94e1464fd8ec148e8f2319ba08ecb9473147555385fb11))
(b 165
(k 0x10d0464270d8d9e71f475074250320411f28b3d0351e368e91d409e7053fc1fe512e9223b848c344be1a8fa331b1538dbfd9e424914bd2140d032d)
(b 171
(k 0x46ce2cf1b4e14fc912042469656d02758da2c4eb3f6770510267875cfd5396922889c2ff)
(k 0x1be5a409e6fd098bf4eb8da0e19f3b244991fa9d922813ae0a23e86bf4914250579828d4cad41511264812440a33f679da5992240cedfec9)))))
(b 100
(k 0x13b8f8f285264913ad0510a82922214917fb2430922829464ea370311b3da3e79a0a0d6771e522fb08895c6d42922569521eca3264ef0b07748a5a5193ae3)
(b 98
(b 76
(k 0x38d0512596bec82c0c1be3e118535f685c164a56aaa102fb40e5af106f82ac67fa06415723d92225a812655585b9464abe1e7392e6763fe0697840cb51f11b48a3e6f2c4517d9593c531606170d)
(k 0x1bc096c15f66f38cf340b850b2cd314642060a819c6888de869666b))
(k 0x2446b2647f1cc232869cc432b52d374be29aacc5))))
(b 103
(k 0xab1a4a70915594e0ee38b3462a04a71fd3651b248d87e9fd6329c6b25c912c5fe9905b608ee5892e319568183a4ee3fa8c229ee3f4c28da6d030b)
(b 89
(b 94
(k 0x4ececa231b8cab0f24a90a812361c9f63781b5f66f44876b8cfb46d054248120684a0a8698d9a3fb2442962228fe99)
(k 0x4b8eeb31acc9264e10d6788819931b38c1930d8da04ee2e5c2449d64ca8c13d789ccbeab0229dd662e83bb245b4c8d6a7))
(b 173
(k 0x969fa770fee140a8c5c8f27e88a2aa1e8f9629711b3594e70a641fae3819321fa7f1b4269e4a7649629b02b8d681518ee25a7729d2513f5c9c640b952e4b)
(k 0xfe4bb84799c6a71ac1bd32598c6558ba66a3640a063f47b334ab1e4634a49d29dc69b)))))))⟩,
⟨(b 173
(b 89
(b 82
(k 0x51caa4099e81b9c65afd1f3dc40ac43d8b22e8aaa5)
(k 0x3f934ab088a3a233d99e7c996438ee55c04134f71d54207581c74574a4a5559625305aca48b578fe55a12439e2dd1113d8ee1117bd650335a8c27aa53d95e1aeaf45946e5))
(b 77
(b 102
(k 0x22ca7719026515b4196ae7044c46eef714645c0c174c64190e1c9ba408ce22c404aa873dcb520ca675)
(b 124
k0
(b 146
(k 0x232a32847fa2a84a827890ea7)
(b 201
(k 0x4594c9619e531650e338eea102c9ec8b118754b4f139501298ce21c252c4bf2025541a9c632367394e5897e2b9eea3)
(k 0x8170a8c8715970ada8e911809e272a9c3d8ea23a875391a1196a728c641932444d715d29519fcaf)))))
(b 107
(k 0x1d48909e8309cdd09692d0ea123418506a305312d0e2c9460d62aa8c8719d02449ba1123d234751543937506a7)
(b 119
(k 0x31a94ab0a781942328ea409560674498c5339444a0d4a7f1295096a449328b1034c94a276251fc5515d02a3)
(b 65
(k 0xab1548d1f4509ee72a94b520c2fd023a8aa0a62ea0c755591a47cbf50a2c0eb333f51632a3e1ed4aaf08d2594722c653dd027194aa3)
(k 0xa4c74b522c7d222a31d4249425f83f8e532204a528c51cfea1129539468895e45a65ce55))))))
(b 165
(b 89
(b 70
(k 0xf537458873a84752c69281934a315e6e9465f27e3a90ab515e429628323e65a92a2a5a9f9c281a02f7)
(k 0xdd14c85a1a8ca2a8328c46dca20e028f9ba519ea868fd091ce20d625a9c242a16174b5215033de66ff07a2330b4750d7391a5882faac8b43422e414ea0cdd2c4b528e662063d20d0b294752c63681))
(b 124
(k 0x30a948b39c493ccaf106b1234299ba459ca4651545d069d)
(b 159
(k 0x1ae58a12a4a3e52a827ca531b0a532a168fb0cf3)
(b 82
(k 0x1fb0d39d013e440666a8a2b191ee739631b0858c861c64f9a98a8c35153e501374d71f4248a839cc3acc64406a69fa2f293754e4368223284b0c205869d3f5ae13a86ccce7294c347dc32d)
(k 0x13330c8b46c8912453ac48d2845a9fe61a7e1fea70c6b5124f799a7453880c64dd39cf9a98fe05d50b0c752d4af28c991f4d71f)))))
(b 197
(b 180
(b 82
(b 196
(k 0x12d40cfd21499595454251538ced3cc559fe79cf41e491559324e90f01)
(k 0x12d6141e7a3808c64599ea2c647fa72a2ad251a129aa2ac685d5fe9bb0abed648780d240fed2a8b1abeaeac0c3419c3f459324e8ae6794b3d))
(b 98
(k 0x214d6b51a42982738cfd3e4f53c4d63f61a59)
(b 66
(k 0xb53f4c32c4af15e3fa641feb521d492bcab2c9169d)
(b 58
(k 0x912847f22cb539ca52147f95643a74b11fe5a9163487f9650a1fc8b17c8719cf2a7)
(k 0x1ed4eff50537029cce3b04d85524f60eb3d29d162bc9908cb510d11a9cd6f5033cf4a13d51d3d90e435164e8be1fc8b2c4b52bcd643)))))
(b 124
(k 0xab2744c5565f0ec8b2643d6167194a7ea06275333714a3c93af7091559325293ab50f5839292bc99276029687bcc4f98a9da0baff3ccf70755590a4c93af538e3283)
(b 89
(b 201
(k 0x78b5d313dc4c606419622fa92689ce465317bc6c45692689eeff)
(k 0x73cad0d214f7084bce9286cbd5f47c989f21ea6b295e7171ee8f93303232739da80a066b9ea1027fcc4f33b4f50537a9ee86b5e930b))
(b 82
(b 201
(k 0x1eee746c6103ca9dcec338c7508d7bac45a87e9a4e33fd4e7c95e851fa819ea719f28088ccc4f9455fe9d)
(k 0x7581a74e72c485098c0dc6791038da64b523298a061fb313dced464f585a1214f2f54d35042b9cba7bc2cf540dff2d))
(k 0x10aa727499294979c68925e819e6425c68090140c4c5ce7b9da70a070b116579566196250a06ff969d4a3)))))
(b 109
(b 185
(b 89
(k 0x830d5032bca339c50e0673c5c4942c68902b5888c54f14c616f70859acaa738ee99)
(k 0xfee72747923429e524491a5787f1538fa2d3a529d41da7ca74fd2e9ce5289d9e4a32062ea74a57b8fd30c228aa1ea746922d328302ac7cfe3c95e5281662e2ba0d3acb))
(b 161
(k 0x25ef51323c90a48912308a542ce34d4eb1f0835295645b2c122af214f60c6a5264fe0533aaac994594608571c7cf745c614bca51d50711)
(b 177
(k 0x419e50a45a9c1750631a229d264429ee91029e9d2cc452f429ee968175ee9d224a565bf410685529023c92281901659ea14f4291245933631ee910a7429e622e7)
(k 0x4442969d32e3e1134330c9da744e9127988bf51702ea1506559464c996488a9c451940d3d475ce4552d08353d474bd0b1139ccb265faff))))
(b 93
(b 185
(k 0x7f88bcccb40ca502072d3fc2d4a1fe3e5087a458f2c30d6910aa489963b8f252888994a7394a51cb0332ee6a982abf4425de653d4ff0ab03037328ce31a95069d1fa7fa0607a3fa0c6334622e7)
(b 161
(k 0x2125f94a85bbccb3f5174fc8539c1872f269ce0fea539d065fc4420d4e779221e9971f)
(k 0x81bfc47d2f4b6c676a0281c2c888a4bfc5940467244dd3961668a3e8bb9c4454358e7665818c8388a752b50ccb7188acc5292629da5ea183fd3d3b41a6f110834eb2e16fd)))
(b 85
(b 213
(k 0xc33fd0938cf94fc11153c054a0c7114351d7fb9c4194e659def3017506c33fcef5391f3dd3a29c83589a223e6718449394d12c54b1b)
(b 205
(k 0x3cc3ce22719ca2168541a94ff4fc3c922ab22258a36619ce7e8445fae33fcc346d06a7)
(b 177
(k 0xa717414b4983a3e65922853c4d139429d872b13b6ba1a9ea728aa5a22a5d988ab12d3d20d2d23622f7)
(k 0x4fd2b21430e5e77a57110859f9de9585fcfcf714e859dbfc7b832b0c611265e3c9ce5887e986f741ce79da8f1b))))
(b 77
(b 213
(k 0x20cc250a2ce3214b12bc3d9ba779ca22cb130d1b19cef3cca63fcb14053f21a80b9cf9222f32931b41a9c222e73cd06779c6a30e761aae78a0642c7ba16ef40d3d4a51f8da6e106e7214f77f9c69d)
(k 0x754acaf45cb1124850bf489c61ec3f15d1141a8c214b21e8ce7f90e214c33fce745d1b3a82ba14445867ea3ee346d171a506a7))
(k 0x493fc914ac444ff42bf51708ba9c834fd62819867ec6c20d46538a3a154a7ea16f3)))))))),
(b 173
(b 190
(b 104
(k 0x3ecc92e52d454e348c13f1520eb2b2c0c30e81859fa4dc7d136359064fd654d2d5f68bc84a517d564d641acac0a8a45a3b39)
(b 86
(k 0x10b04699d0b568de5a52153afcfd08b94d4a46a064f932c128c909e29c94a0f2834fa82b9)
(b 167
(k 0x234b160559264a50cf589863f906a73151d16aa304c94aad4db049fa42589ee9f)
(b 185
(k 0x2e51d2c43dd6a58a7ca5091a367e52b0424d624694e85972cf)
(b 203
(k 0x5aa44a715b3aa2e91ab41194fc0cfb38cea13e33a3a3b9c6754d94eb12e4a30935894e569825193227d72c3)
(k 0x126569d4a127c22ea13e59222ec142cea7b93e619e4b9294326b25398291858d652357d414ed26529064f99e85899bc6072d))))))
(b 201
(b 104
(k 0x325151478e99e73ce52338d035641cead1f455408792b4912e4b51f4a16493242d5b5658345461d028e96b474cce715b53a92cf3a9c7211474082d9e5722067924d1533d834ccea50a467193319)
(b 111
(k 0x7ba32819e4c33144f6067ca429f08cb9c554fd023f6068d9eea3)
(b 103
(k 0x122bf81a04ef0459e57e7e99a8d24c55144e7040afd365194e49b2414586a391a50853a2c8333c466968aa163c5194867aada6ca13c92675)
(k 0x11a8ba3c6477c854145499474fd3044fa0685912489027b9825194e7e8449ec9129d9213e6b1b43aa9c831fcc13f4cd46932b5))))
(b 80
(k 0x169475490819dd5a5c8b52e63a9984cb04b91824fa933f8a9173929c9ca1a0a59ca6d8245926539722b4a526cc328cc929cb996bc446d822b5fa9f9722d4b98ea66f9)
(b 58
(b 188
(k 0x172570815696252ab29b33d4912625a8b3f54a719f6c123a969168b99ea7)
(k 0x9326ca53148b28cb925aa09825297285a46a4c34a7033ac5263a491305414dd0b4d9723a45cab3395194f153e41f691294e942d365196a5c94f1d))
(b 223
(b 47
(k 0x1326d22aa91038aa8e9195467126569724091a3387b28c46a6ca758cb4245722428145d0b58c6c51bf45395a409323a9528ba2c245627d811e42b140a4636952509c656932af)
(b 188
(k 0x2368d1d491204fb2e43069a8b9f68b0ef3ecea5c88ebece92e502af)
(k 0x136f1695916157d5d56d6056529d0d5351d524f91154b53741146589225c95e45851c548b2bd0d36823c747750ce440e7e459722e481284ad2955f19)))
(k 0xa4c8d0d1614d8be4f97253c74f142c3c5364f95eac874abca33ecb927cc19c94ea0c5427ca73c91629c8b27efe3e98257c77abe85a6d154dd2b0b13ecea2e902749337f0fb649f55f21))))))
(b 167
(b 103
(k 0x46ce736c73ac652c2c9794e6da061732f40e362e4a52648185ad420caf22d724db341ac834869213315535794750b29c85cc45360e98c84b6454f948531ae8a4c551b4c65323)
(b 96
(b 107
(k 0x91ca41e6161ee59919720d7217dc941ee818591a9f972485574c53371a0669)
(k 0x24a23a464c94a9d3044566292a1a9091a23606235ee08324a74612054ab501a5ff4716a4cc2d1ba48a3c95f612b2abd67652a06b9))
(b 145
(k 0x33d330d40c42ca340d310818aa1a81a9d0ab52425f93a81abcc102054f3146d6a5f95ea510342d0224b214c5c6b1)
(k 0x90ae48d2649d3149326c92a1a90894c354eb5242af0af90aa2aca82a49d2988acca4e94c56b2d))))
(b 185
(b 107
(b 159
(b 69
(k 0x27e7a51898bfd0ba494e83c54f554cb1a2e53a632113698982629534c53e5794f0d)
(k 0x12129c9b4c49f24c8aa6290903674a440c6f4d9025797262839cc54e52d449ca92a0a5a8ba420a5a9c350398a5253))
(b 96
(k 0x1231ea051741cf93fd293ec858811d517818c19adf7252e4529ea83a2e7c9727f846529484d7497d9394c5194b60669)
(k 0x15f033ecff24b171f657a169693653a0691206db091a4cc58187729ca324d1a28caf21d02ad)))
(b 103
(k 0x799dcbdea91c34f90a92665ea3a9e919ee73bfca507aaa4f797aa6919de529cf0b08d24c8b6694e858c2739864e83d1d50b21d522e4c52a49f45d0b11b232044ed3e439025cd4cf303)
(b 111
(k 0x40dcea70792754e4583cc0c9d51a924694283264a50e7358aa1ef0b20d03579324694a50a440f303205468591a4c94a628f52950353bbc1f72fa39ce858e77a9ee42d4a27e9154e069f)
(b 99
(k 0x1d28329d0d40c36e161130b77a064f932c10f74f93653aae309e6b5)
(k 0x3dc29e7f03265174899ab5136216812641ef3b48a5a919defb41c8cc0d5e020def039da2e8d0f50b2642428ca5a9f7aa7e0f746a2f3b42e067536cd35aa740ee754987bbec9b24481a7e752656ac3)))))
(b 182
(b 104
(b 96
(k 0x1d4f735a74719fe819b6778349ae4606b99926697dac442bcca9)
(k 0xfb5b51914e2fd653b0ef358ed3909c90c740c991d250b48932569de047b0ce5195645f4842720fa44ad359524cd24d236cff3bd0342c4c97ea21ad2117d199d98c3ecbee9))
(b 96
(k 0x3bcff3ec8512953dfe97a667acb5033dc3de162533349df681a745a85abfcfb244654cd864295a40cff3ed520693a94eff0eafb274db58cfcf3)
(b 100
(k 0x1deff245234ed511867947440db677a7440cf13b864e7f71989518ecb4f3)
(b 94
(k 0x2d427616b28cead09fac5f67c96a5294b819e6db0f3529523c99a9f883d2d3d4c4839fe98cfd3727562ef0b1719fe3c87f9deb12d5073d87dac4bf4bd170fb58a6703488acbed0385a6f2d)
(k 0x12256a62a92743bec61d47796898cb5524c93a932943ed625c93a3ec4fdf64493a43a62b1778cd1fd2321d5aa3)))))
(b 161
(k 0x26b194e5313fc41d3f245722ce4fc655e5f9834959452b6cef09b54972a49461deb92fca736cf2528ce127529929f9a477d455f0d)
(b 178
k0
(b 164
(k 0x93ab5172c413d9fb6e3a9da5692a468ba67034842c5f65c95a918ad2e6764fdb707)
(b 177
(k 0x2929f5797281c65272b44fa920859da44ad54c83579824edee8381373b4ad1757a449d304a77dc8531057c76324faa69582bcaa8545d53274c32fcb17d95a94a067fa632d)
(k 0xaf9d95b394cc4a5724c9f699cb425b2b8ca6692c0d2145d07)))))))))⟩⟩⟩,
⟨⟨⟨(b 123
(b 173
(b 154
(b 104
(k 0x11f47408826109dc8491494ea53a6d07142929061ac9b18d4720e7719)
(b 167
(k 0xa708940a8ce341cff2cc242813a9fe9b)
(k 0x812649b2a44b20cad29d191193aa441ed4e1227f284b1484a74d8c20f4b14947f152a151cb4172811dd46489124198a3ec4d1ac890633a4da07e911ed9e419d53679)))
(b 178
(b 161
(k 0xa747d3f51cb70a33b92e479326114784a7e3c850ae677072444cd29a3a0e4c9d68ca6a09b94a32552c69fbae768f9d42669b57a7e94a3efb)
(b 126
(k 0x90a8c831297f8c20fd519849b9d9f66d040a8cee4dac4a10a126ceb3a8c694972269127d88f26c833ae36791f6ad892a595e7f9da91)
(b 98
(k 0x99beceb0ee4890275d6cf73f4999e2409d6949ee7e9634b1e2509ee409d69f896a0e617ecec9ca1294bfcb69f68fab67e9ee3f69a9a9d71b)
(k 0xacbb4285f69ea36a39e5291363b8d67b88d9549704bac9adf7153fc4ecb1309422471b5488da0d3f4a4f307))))
(b 160
(b 98
(b 194
(k 0xac9dc29aa975a328394d56d074ece92aa0c630773a8fe4094e9b)
(k 0x48d1b09dd1e9b193f420e32ad81d6328dc25d67ea3e3fcd446efa9da6e7ea1211b9d9aca71fedb154443783f4ea8f11c7f26c6f678754fcfd46cef25))
(k 0x1094899e9b0798ca0e8309da6cab8c82ae46794450692cf51509b838ee031aae464b9e5064794f2d))
(b 184
(b 82
(k 0x41c2a9223695e819baa30aacf0509855e9aa9a84bcc0c33d79a36819f6718b6c1c4db3d4140dd679)
(b 94
(k 0x79b755e751ac142753da8c971ccb70f33a84a5b912358e66ea441d6cf39a5a1d63a1ed15474c60f33ad9e889d5ba79)
(k 0x6333c1e556678d675b747312227e4f33ceaa30478f76d1dd0351956758e6a7)))
(k 0x174eadd33d1d1dc6b4d81ddf28495e751fc1d4ee90a3cb90832061288a9d4725)))))
(b 161
(b 110
(b 178
(k 0x15f48d19132488f3414c446d364c95657cf4fd12a48932ff1579aa32236a3d5c79186460eb1b3f6768113b989225393126e3711)
(k 0x2229b1dc834f44269ae12229ea2aaebc4f93d409eaf9e9468e9ea20ca3474f58483bcf51d3d4f319))
(b 180
(b 100
(k 0x28c753c48341d193d483aa28fa667e841b3dc21fa754cd5146d370d)
(k 0x75145435e22992e5787928c1570d308eaaf33e328313d418e63d92ee12cc262591ecfe4352284a3a03c9b6627f0fe6e9ecaf4251d1023695e849466ea44ea9b))
(b 89
(k 0x11b35a8c2be1a4196655c64e14247f1338ca12a704d9563a8c9f68d8286fe999d5573ec19f4170a620f3578ca8f1b86cec26c8cc6d613ee1a26e131f)
(b 82
(k 0xf34da8a5299a6a9e9ff190618ba467e8f27d8538f2cf204ea0c2a32bc792e4978dc344fd0a9483aa153d3f44dbb51b25e1a9884da14ed186131f)
(k 0x77219367e91941d173f51535a14868868dcf453936ed)))))
(b 167
(b 103
(k 0x1027908186a4291a126129b1b246358da8690d20c9b51b4ce5115478ee419c24b9365882626b30c5445502a320d4eff)
(b 110
(k 0xeb0409b4635192a89a6d0746c28d0796a6a8aa22f10e2bf87741da64a93126d1340a22081539364ccc5ff0d096b8e128da2a7fa2209588bfd4b44d1b3ee1ae1)
(b 82
(b 77
(k 0x12331c1d093ec4c60f1b44c1d68186a2644a0f3b1a711)
(k 0xe3889f69b34c0eb2d51bace109dc1d23395fe4c4e5445c6445a68546c14689868276b92565aff2ad233ee0e236f1425210a3679024aa9a8fc35d661))
(k 0x27669a6ce121a6294e558319d68f1e286a127751884a8d3b4751541ccf3ed1b098a9d378aa3a90a36e34d872b8ceb1b4ed46e3e0cb9b6627fa3a8699e99a369b3862275))))
(b 185
(b 89
(k 0xa6c651111935c0ca71d4e1424f513d479368894e525c2ff136968774e46b525215061a2a30d70a4a0c70d1750347c7320cf54b44ee5eaba928fb3e32fb)
(b 107
(k 0x67a9c8d264455f68fa6c8f20453ab421a893b93670add11)
(k 0x29c9b384fb07751936ad44451a1a2f92a29895708a3538fb1e5434dadc7a8f2154ed3fcf583a22819f607578bac793ec4b5e27da06889554683)))
(b 107
(k 0xeaf14267e76c1d133e5033dc276758aa3e5084d8ee35c5522fb2b41073a9232d8a851cb4b799a222244a5c67da767ca1275445313b67eff)
(b 203
(k 0x4ce0ef53c4f93ac919ea7ca0608fd4e12f1222ed475213760e72b8c424ea28d227292efb1315b9f276831ca5474c65a75a220eb96a1a752b49125612ff)
(k 0x10734c28e123cbed113e50344ca48b73b4754565a88bfce5)))))))
(b 129
(b 161
(b 110
(k 0x41a05693fd3d0813050a9b444a7)
(b 96
(k 0x1190d620c8d29557629130d4f48a94ae529ce10831c4ea3b8d62494e8b9eeb9)
(k 0x1ad1128d4e4f5114d95e709d44352e3c91a4a5310c6858f31926d0a5288ca152f43d1b3dc3d4858c9ca78a6a98a7b1f1462aea71848946e1a7ba7a1bb0d4f50a78c457283)))
(b 167
(b 154
(k 0x1d49723441cea9d1e44b93e15a6d41a944b61a94a3a91a3e850ea0fe3b90661568f24ea0e15b3144d1d41d4e1e4753dd3eb90a54d93a8f89abe52126d3ec1)
(b 178
(k 0x44a0c7527c52a6c4fc54ad075538753b93e4ea8ceb05d4e95a8d89f1e48d2222ea749b2b4ea54d1125cb736cad46d4b07)
(k 0xad2e51510788a8c7727cc10ad519ba1e5066291e174754dcc44181d53a52cb60e8a95af1)))
(b 179
(k 0x8d2e51528cad0ea60a548321641a7e9187ba54f93fdb67595a5ba141cc9b2e4a33a825ae378c1cb928d06609b64f96e9d)
(b 163
k0
(b 185
(k 0x13f2b429ca320d72750ee4d906a508f3193660a541e3072dc9f8f982889b656851c649b11f71892a7c1ce12b5113a89b2dc8328d4a0f141936c527d2a9d)
(k 0x3149f294182f93b51183936759f67503ba8d073a94a7c9da419ca4a8852e4ad2541eb3326e0e7d946729f2419d67ea9))))))
k0)),
(b 153
(b 75
(b 180
(b 66
(k 0xf29b20c9522c8128c850b2708be7992a3ca1617ce14deb6990fd3f9463c916b5)
(k 0x2023b304d13f4609524a96a459aa489464d20c264a341b5c525ea80c244f486999ea4585f418cec715b9eaaa0232caab7f7aaca9882fa74b5256025395b6a8ac90c4f5524f4250679))
(b 176
(k 0x12950d2f4cd51454438ce518a68086b97d4729d07314742aae1519558ec14267234550b8ca52087aab748398b6c246f54048718eda0cedd476aa23a9522cd727485204a61ae6321d0749)
(b 184
(k 0x4543c91613c7f18c5f15d073b03cca5fe59a0e858ae7db6c13d52489360f29919cc627b7145b2c252f93cac228d6615283475af05)
(b 192
(k 0x6dbfd1b2030729c8b414459026c9f6639054545262b0754d1d0b43c4060e7fa3a7ea0a76d84266022998e538c6c107ec75fe8da161833d32ca718c31ada838091d4056d57e0a79)
(k 0x319c27893d609ae6eab31527a385550a931efe3ecf5f22b94e59ab26bc747e9f208741cec5460687a4e85a3697bbcfd8a8955644f31c7f20c20cdb5492a8718e0331)))))
(b 91
(b 93
(k 0x135050de3c8cf110f2a72324651d4a4f565a2a1075b63c97cde228494e61)
(b 109
k0
(b 81
(k 0x3093b331336d9e505)
(k 0x1051033384224699966126ba44611113549d41aa4475b63be128d8db46e2280a06829e4444a16d94e9da36818b2659067788332c871ecef548ed46d0335d05067b08f31149c829de5ea2241c252269))))
(b 83
(b 145
(k 0x592eaeca12d44ea128130422cba318a21c90279)
(k 0x1f2993748b0c133a450b43d1d42404d185326313d064d8ca53942609025a881cdd49344a72d4b248c443f4831e532cb04ca7506488d2409ee3c883964d92454eef))
(b 67
(k 0x18c31c792e9b297a7422db6a10db459423e93628a0a2746941996a928e289ee2e8b2549f6109459a4d93ec7997a4442d1126a0a2a51b4fd052ecfb3fa1e03f489065dcbcc281)
(b 59
(k 0x32cd52d47d2ec67414593bc20dde2ca74aba7a9ba0a9fa5613131c567642cef26c7d29c888f26c8a26394e85a0cb597a64a1)
(b 163
(k 0x11b4f4f91f27792265a931d42cf53c42a6624096aa48a9489423ec5420d3a409960be811e52250c64489424e850a164d2747d5488318cd53e49d3f4f311)
(k 0xa91a41165d185065a94e348f6828fa65a6420d525a94e05928a0d3a164145169b934811f4b54887d2229d3453729c45a0a77888c65314253d41996992d4475168897a6ea446b03)))))))
(b 93
(b 132
(b 180
(k 0x3a98efd3e5050ea41a5a9ea1aff39c1fe1a518614192a28d0d20cea73bcca7)
(k 0x8331a3e42c2cdf06784a3e8ca0a48bec16439244fe5694e184b531d064ac8c374be435de8595a8284d8be753bcc625eb5274279d50541a041df0d9891633946b3))
(b 146
(k 0x20e12869e24a9de4a5f611930bae063acf13bcf39899c21b4994b041e51f2f89a0774984acc464b33a8ba27a067aa121f8ae3c4fb23284c8c7d4742326175c0c1d632f51feb3338a099c3f15d06a7)
(b 160
(b 180
(k 0x97c24c740d052553729c86a5e9ebcc0c2674194f0b)
(k 0x1f70d32d0f1970b414a73bc4ae5e8598253bd4950ea4a96a6594e37865c64a7385093e53141c8c23e83a6a628c9ea9e88329cc186853a1eeb4ccfd2a71b4165b03))
(b 167
(b 180
(k 0x10aff04f42a16b53049528418cc242a3e4a831cc50d4f4eaf329c20d3a73a3ec7)
(k 0xc27598e8299c3f94ead23a7ab2c435d67f84d47d0979a167510d565c27a9167c8e129e1240885d654148d292066283))
(k 0x4dc9adf3bcd940d0b08598d06779222094e3e831a0c7d7f92a254a71f419cc68379cbceb1826a8c25381f5f72f48c6f174ad0a4bcc9a4a94f11414cea1)))))
(b 81
(b 165
(k 0x244a132c6d9222f8b242936509fc7b9ae7e8ca6f90a5d9ce611196f9ae419c27ca06739969d05acfde2599b233817d5231cb4830b548907056b84db6d0a75)
(b 177
(k 0x232b332c36d42849e231c449998e54942a490a214f13bdb251cc450952d710a3f9061069b1fc636b996b5)
(k 0x15275042cc666425e2db2ec2153a3ab647e8d2549422860adf2d40ea4eb5d8e20c518ff052ec852b4cb5a8f1109789bb33345b303)))
(b 147
(k 0xa320c236a78c83096612dd36c245d67d830bacdb1a54314984a328ebed0a82aec1d491415ae7b9066daa42366147dd656a224760a548670849150a95a0a7ba45f6246f9304874c480c45b6a1)
(b 159
(b 69
(k 0x9d42aec951b64a8eaa907abc5ee4a9661b675a9d0a3a87abc5314f60691)
(b 75
(k 0xb23cb743acba914149536431cdd2e9e26c92aa92b485)
(k 0xff36523414eb3ec3c4fea92b4215d67da5e7ba0a6c952910f2548ca5692a09a87174831bc7f488591e4bb2b4952a5ba10363a74a76b87d9d6bb0c6d91fd0a51)))
(b 165
(b 75
(k 0x15378b1c79035e1b2d4d946214ff2cd16b5414939ae7faa427f2778a1aa4ace6ca5e6e90a91)
(k 0x2a491119435e2f72cc41922a3a143e47e8297a4e997030dd418de3f9b25d8fa348f236d527f96a116bb2d45947d0a1538fb6cf7435055090d454f9475013748aa32809bb274247b90a6ebfd225d))
(b 97
k0
(b 171
(k 0x35dda54a440da854fcad444e17fa0a789fa0daa9b5cad0c68585ad42d5e242922d90299e5ae4e9526c906c720a1e32d2b531488a75aa36116b56c841c14912b49d5d826a44a91d58e69)
(k 0x568f2f131c91414d70be41aa41e25d4d916379ea5986308691e2259a2d01429fab5)))))))))⟩,
⟨(b 93
(b 82
(b 164
(k 0x44c1d62294d250f5049ba36a4a528989d8fe323f52998d348fa32949fe89a9282a82e5)
(b 180
(k 0x13770bf4ff2067f84917c974dc2f13ce17ecf549137829fe798f3a4c340cf3dad9fe2375baaa3221e92f5)
(k 0x7a9f7193f4ff1157da1e8ca07515243ce1a8ca0610f03465e34122e7f9f6789c69aaa2a4a82739e676a527eb5c27b414b5fa7f9e21fe7de2c7ea0a7fccc7f9e67ed7e1ae110d455fe4f50d7e9e331)))
(b 154
(k 0x20a33a03411051f887bd4fb404ff36e5248a5cb7116218c6489e2871b67e9ea8295aa08fb8c9e2d709ac15624e9363a8fe48846d0e3dc756ef9)
(b 145
(k 0x2da6ec7410edf9492e0875bbf497989370135cf1)
(b 91
(k 0x222af03dc4486578869d4f13e531318666722c18d1e072ff45ab41aef53f8391011d98ce71ec654391eb7)
(b 181
(k 0x18cbb5893a8799ca11f43d4d63b95e912140be63438ce3791e3f9623eadc0ee5b1e8aa3e91e328d6282f540cf987881d05baad)
(b 199
(k 0x43d114ed2d07f3a8be889170d244b713b8fa224d9764896f010ff8896e8a8f33ec5f869e263)
(k 0xad4e4f54543d656769fa7fa028a937113e480a0a79879c3646719226e8509d4917d88698d114f486a32f5374bf49)))))))
(b 87
(b 183
(b 82
(k 0x2b9548706e3390e9b23c8b2dc9106cbcc57289b65d9f24385748ab4879f29d)
(k 0x5dac4a13ccf93bcb710d509f3490a4c35014de22989367c97c18cc2458a64d9ce3d8674087f1ec8b50a5422301799da78a06db098c0e3a2231f4a4d72dd032461a3e47b2bcad7a84dc4602b5))
(b 147
(k 0x958d9028325ce5019c9b115d9ca3aabc912dc8d92277a926c8a4a37016da742ede68d9b66ca56489ca4ad117e887bb5113e4e53f60aa1)
(b 171
(b 84
(k 0x4349511d6b9e2e54445f36c5350629a3a8692331)
(k 0x3e5310b2c6e327aa028aa1a16aad98cec974444ade28aa2228301435119898c82872ab4c75353124636afa2215f056d8e52b44153656a6288ad49536e7616b313c45a95e4ec65c675))
(b 153
(k 0x13d11d4654d8f9de6da6294c3c19c9521c975895f0526243a0a7c96f01)
(b 189
(k 0x2567ca6278c3d19454878b5284ad799df0d0838a9f28ea622b622fd13d8aa5a8e887a1e2272a327c888bc4ed395193e4fd3a876cf52d3765305)
(k 0x7547cf3444f925c9b2bcb10f3419b70f0915696305))))))
(b 75
(b 95
(b 153
(k 0xff2450143c476627ca1e72bbcfd1038a829cc6026b90f475fa78b6c1caf9466067aac27693140dfa6e87ad35373661f1f)
(b 165
(k 0xa4b5ce186c6cfd0538f9f2a4c55011196b9ee72a92b09c32d)
(b 171
(k 0x9dbe42da4a8e4e525a8fbdd112098e25a39534c75a91748c6c60e6288bfc455ee7ea3691a766f9ca489e2db)
(k 0x96a2af73d4222f7509b23dd01444f924636474f7465b6df3fc3e64610414818cf2394cc829b9024458ef7166369d9ca48829c054945d153c5b613f3de62b0c55113d5feef))))
(b 103
(k 0x1fe4b9e69dc551f2248b3acd95342d5d622c8f8d92e12a8cb5cf9445fe262fd454974f4516dc0ca1)
(b 97
(k 0x4dc4f14cd915179a32759ea93a5a6ea1e7c9ca505314443bc6cf980923175fa23aed4b4fd375013e4e582b7c42a368295e3dc43214e1969fafb)
(b 107
(k 0x5118c8138ce507b8d9fa830594188ebdc83124b58d896c0c47e06f720d112d58e1317bbbce5414492d5fe474b5404e54a5194ec4c62a8ca0dc69b)
(k 0x3ed03384f9444910a63c9023d89230916369225b84392411c928b2dc8f19c19dca198de9b20a8d9b67f9c66357a54bf)))))
(b 81
(b 95
(k 0x1f686bbd01070bed067b9f233a02394444cdee91a7671a527d9fb3722a43843ddef78ba76948f94050f6f9f6d90958b9f63bcfb3e5be91)
(k 0x82b7d165b8f21e6592dcfb428faa1244af105948444c6af1ec9b14e2e7e87b2bc67244b76fa54833bc888414ce7b22e871bc14d0e338ae948676fa22834a95e7d9de1de630fd2ca22833952eb1))
(b 84
(b 147
(k 0x44976b11b4bf214910a682896202536d8809f27a94d226e9ca588faa12dc089bbc82591a636177116c8ca50901444d96d8f94050322cdd395229d)
(b 97
k0
(b 153
(k 0x27a4ba3e72a928296eb10832bcd28fa54911ca13180a7a7abdce57792a10f45603314f4e540cf16d870a9298c54fd40d069d)
(b 159
(b 95
(k 0x6524c551b0db20e627bccc4cc657b9b2489a51f10624a3e4582b48b038da1e49d2344d333fd1b43dee51)
(k 0x11d7b9069b0488e62a5da368784887c77474d27c85262b313c51d444653e4d902fc55067aa0245a366e9ca42a44a2ad))
(k 0x236832741fe7798a3a395f288ab446d3a58bed17)))))
(k 0x28bddde4b92a1caef25c41a55c6b12dc5d244af2845b9366b92e7095efb019d1230a6d621fa8c9ca774b4473d52938424602879fa8fbe4d71fa7caba9ea5a27a4780c4542df)))))),
(b 121
(b 93
(b 95
(k 0xe33f4af23c6f0775a9b68b0428ea3fa9e765d86dc2cff3f5ba6b0f1889f67e9ca40cfb3c5b67c9fe5b98c6b9f67f9f23fcf9718f56e885a2b29217115050338cf912f86a0695a46999fe71cc5fa83)
(b 83
(b 167
(k 0x9ba9cb5252889f28aa0c41931538de2f90e7c9cab70b58a9e28ea22db)
(k 0xeb97c04f13b4f91037c9d66da1688aed1f11f80a0688888a632d859f2e71015ba16869061d49148c434eab520e3e10d538cc4318c83889b6f3))
(k 0x978da45ad4b706b539e41956ebb25e6b88a32a065ba441bb0521688a0a6da06fd3c887444db20d767388316cdd4bcf12dd22bf)))
(b 87
(b 95
(k 0x85bdc1c73720848c2ce32c9133304d48a16419c638dded92066d9c68f9fa948a28888898e16b50f7939da7c8753dc789f31718ce39987bbd4871ee7aa071742d298d84c50688965fb23)
(b 100
(b 83
(k 0x3b491374f94042d4798ba52f303499e52fd)
(b 107
(k 0x91c5c1e62ef1404671a54b3ad0b365050d6dd3f4830f220a7520caa3489e155291a4cee3)
(k 0x919e26e9b41651694bf51b22e0a66ec14ea43a225b8ce7e9e45f9e693a5e9fa068d8415e23510578a5e80a225340cea91)))
(k 0x3c469339def720ae5374e30f943a2283035cf305214ea6d9167e97648ad43cd0a8d9761225dafcf7829faa1)))
(b 75
(b 95
(k 0x38dfe6e9e43bd033ca3f1b3643c606809fe1ff1d405c66cccd2739c29315939f235dce5088cc7cf1284e13e63623278c6d011c6f939e66fb)
(b 107
(b 94
(k 0x8dc344760a99a5a73a2b03404465156b9e233becf90838aa027c8ce7295ee3)
(k 0xfb1c6578e53da84b53bd0320c1dc670fcb625887244d610ae328487394f13d83ba4438cf28da1cdd19ca610544b8d06a7))
(k 0xfb3cc3ee1a6ec152215148a5afb42912a711f39c913adf6af38c71a851b)))
(b 81
(b 95
(k 0x22af70ff999b29187eccd1b4bcd939d0e48c2c58a466cbbc1ef333ca02489b2779f27f9cf170f78a9f29fa36949fa429224a5cefb)
(k 0x1428bc14e71176ea44ef2dcbb1f65b97e738fb2bc9b4897650a143596e4887a9ca7b0fb45d226b21c48a0a91a2e719f63394c71a0d4e31ac47d))
(k 0x14e0d2a77da2e48a14ef0448d2a7719f65792250ac511091285f61c622a0c671b4852bca1245623e894cdcdd3c4ff0f73ca4e289766cbbd231ba7c96e41841b8549285318ab8d3a87)))))
(b 133
(b 107
(b 75
(k 0x10556d4b18448e1a7aa2281c6c14e7bc6d0f6f8466027cd2d053c4dd7da8429e02419f691a66769ee7ca068784054f195b8465ee41a3676c3cfb40e3ee3)
(b 93
(k 0x2171119c7738cf90f67c92e3bd7430a16789bb31048c0e265a95a5b888c0d0d3ecf941c6ca1)
(k 0x2dd0120c3d5f26ea025ba1c630915095e184a1244dd20d0edf14e4b9424b4837d8c62b49111b819c698a0d0e690913d90a418d23b853c341a50e8378856a9c834c4f76e823e53539069118dc68d)))
(b 103
(b 75
(k 0x10f46c79214e70f11562e77bcd03)
(b 93
(k 0x2064e9e27cc6c2abcc6d1e4579bae725e738da1dd1320d3a6d9430f)
(k 0x87bc481a26979a4af36ca1176429d6779ea7ca0a48b7cdd1ea79a0a739d691887a146d184792ed31416160c2a7414912ecf96fa0429de20ce911e4bb6e9ce5084a5e66b49ce74295e8d)))
(b 113
(k 0x16a849b2d5033bc7d0916f95e318ce779064d96a8d1e23483dd0e85779f27d877a34a1375be9d)
(k 0x509547938c99081b8cdd47d4e50a0a912bce70b7408d2468c60f2fb39d0f3a875184db39d033ec1f31f71a1688bcd32851c68ba66106a71dd1f3e5327d9232848abec584a187a023cb8d113a9ce9d))))
(b 115
(b 145
(b 93
(k 0x42cf140cff3ed151ca78c14dd12950a2a78a22809be87bcc21f034ed1d45483989caa89ae7689edd50f3fd1d889e2fd)
(b 97
(k 0x123799ee80a347944c693fcfd0fd2363a729e30b048c64bb829fadf082a0632969fa8a9e2fb)
(k 0x10e69274fb043a9cd24a9364e891c150142c85bf51a79069569f6808391a4f18293a910f2828d240505489363ed013750f3c47d9bb05262949be7dbf54e1fe80cccf73ec1e46985bf53a81)))
(b 113
(k 0x8296e5691e4a93a7dbf4244f660a2256853244fb4450e5b91ea1)
(k 0x435ae833760a4c6027aa44464ad4896e44bccfb3f4809f608b72c65013e4fd82a22569fe5b848c1455204992b4c11d4973f4b779a849d)))
(b 147
(b 97
(k 0x3e4c182a34b7296889ecdb0db218f972a7a7aa1a6ea2287)
(k 0x43cdb264f33e4fb06982936428694e9f64a85bc349b9ff113e46941532fd089568fb4e9324da32dd10d8090e07b44a349921c952de2272a32af))
(k 0x9b2543592a4d880ccd29224693bcfb4ea06579e256a2287063438fe418c121d2a5087ec0503444f13cd173ed0a99043e033171a5e799da77a0e8c9e282a060c6af284f13f6228d)))))⟩⟩,
⟨⟨(b 125
(b 165
(b 178
(b 89
(k 0x40d2b2fc41a368a8be4da3b3f14657c14b509d8dbdc85)
(k 0x16ea9274a10a95b9de5793a47857afc9d418a92849d2c4853dd1da68e420d5e46d095193c27ec352cf78296e2c4a9779942dd425888dbbd2d415464d9ef37))
(b 184
(k 0x1dd6f2d41451caf26e0a3ab949d0ee82a7696815d86e53dc85488eaa30a38195e4ea9215ebf829ee83)
(k 0x226f1415295247ba2695848deea34743b14d2d2be9315048cae5a829de49d2b44cb178a3a0df95a7e51cb51d3d44ad3f96a0eaa6e87b18cf53749d2bca69223da8d1d0ca4e946a6a6e3aa0e9309)))
(b 147
(b 173
(k 0x5bc348d23c8b394c32c458a8cad87615f0d524f9465066d88cc0dcaa90ca8ea9a3d94672a847289ea1a8ca0ce5474f75f91a3e9ba91)
(b 163
(k 0x1df0d46418d369e9224193a2370d5154711)
(k 0x4f4ad37254a346ca10a6419b62554688856e7f0d214db4dd1377c2519394959d6869da436128e96e88c0c556567689b8881f56f2b30cb186a627293afd10f20e6a84a361554aa8c9d44656f9)))
(b 171
(k 0x4548ecf48acc4eb3c50928e9e9ea969d66ec645895284a1a4e8e560d31489ce87086cc56a319154655e5890a1ac8520ce34e887bc50d10d3b8d6419ba45c651108396a2a86cc5473b)
(b 159
(k 0xa6a8caf8ac1489a4e9193a98936758919d9e70d3e418e5a419ea51831a7513374db2a4d12c4aaa2626a1e3aa8c75a5e3a8a92761e83a6c2511083aaa0a51a1e7ca7a3cd0543ceb4ed13869cb29)
(k 0x21f0539c7ea1e249ce4292220cb582cecdb0e7419b672923290639495b2dc514ecf118d3121d29879223d54936c3c61e5bd35298487ec74f52452988872ac48326c912be0ae3)))))
(b 121
(b 165
(k 0xaf5fbf4ef10951ac4e72843a94e859b61ef1b42dde73a741cb0b40dce274a38a885a75032c6360a742a7f2730ca32c6129108e9b55e46946309ce17ea122d862770d375094656305)
(b 173
(k 0x28cf261cec5d1946d1f4e71d41d4f207545cb50d4754e6e8c6245033acef3755ebf0634355e3d821af725ced46439cab1)
(b 159
(k 0x3ca7493a1627ea7919eeb113a7b91a1475321cf758c6ceb)
(b 171
(k 0x1066ddc4634447ea363a9867388da9ca321c75489233ad3b3b)
(k 0x88bdce3028e628ab8e76fd39ceb3fc7542442a52318ce3dcc32d5061eeb5274f148db630cbf2c4f748841bd4b1244e307999bdceb0b)))))
(b 119
(b 153
(k 0x1e52220a4f1fc915190ab52c4ef21c8b254256569d03953651c1482a0cea3093a88aa4a1)
(b 109
(k 0x9b2b4910559d95a9496242896a0a9b21215b557e906a33ac2c4147f4bc833a88a7b9425890afb)
(k 0xe528df694a1e3fc141d5be87a5e95820e16871d5053943960a6890656b7dfea6841c242568384a168da2a72cb4869fe8aa7e95bbd03464b38fe41c15f6a9)))
(b 127
(b 101
(b 165
(k 0x12b93c250da39e619636b7212db1e686a36ef)
(k 0xff96c2d1b444db0f96dc0cf32128da2a0c709a682157ef346cb143cf994bbc46df275844a370d1248b799da42a1621443612889f33f22d1b185fedf))
(b 109
(k 0x29bec7520c4290610d859f6fd43d6e9b23c2ddfa71a5e418f77da06236e3085859c688bf4793aa8c40c9f9d5298d96291)
(k 0x216e740c848ea1070940d3a7ea7688a52e337cf33ec42dfa45a1e9f92a4889198c425de3a9fea340c913ed623f50318d0f394f937c85bed3adb)))
(b 145
(b 66
(k 0x1e4fd21443a0ab13ecf31f68a9e687a0a20ae58ca22af0fd43e169d0ff829de87a7e6e9e6a9)
(b 146
(k 0x293274fdf698c252943d0540d19)
(k 0x424ef3fcf141454a0a4590a589fafb1367c9ee589fe818a129de6879fa98c744b4f67ca1e799fa1197dc15033f50f42d16e512d82a225148b275f254cad4fd2b4161283)))
(k 0x21a838293f029d6e1b0584942eb394f73b4f904fd070d285d645bccb1099cfe121070d79a3a819da8595a21aa744c8b3fd3d232dd0505d70986896bae3245a2276a7a83829f272aa4fd)))))),
(b 186
(b 202
(b 78
(k 0x44c7524489bbcb539461887c8d3538d424890f548165db0f52b6c0db0f44d420ef0f54889bf51f52932b7)
(k 0x3f132199520ee3939cd921a1c2d63e6d9fa4ad3f899de7fa2c2455a779b65b8db2dc33a465ba8e52d34568ceb939c86ab))
(b 154
(k 0x53bf4cd46dfe4ad3f50529335812ee26ad1fe2673f898ee44c7723c75234a529687265fab704ce6afd49d1b7f93f89a5652a32db13f89aa31f)
(b 214
(b 110
(k 0x226872947b28c085518fcee3f95610a81294a72a4911dcf6531464693244d4a63)
(k 0x18cef36c5b28d1f3f4299562d8fd3bd13244f627f13404ff439af811fa438c63f91f36d13264a53f4f60a630bd495134cd36c6d98c7f2266d90d5667))
(b 226
(k 0x23f0f21e8fae487101264a93d8c65190ecd087cce62678c6519160cf198f96ee30ad4547efd08fae516478fe5288fd04c6040adc7e70e2477a3f293d847ca73118cb743c4cd7)
(k 0xfda098d193d4a722c87053b8e3e11fce9ff518c9fa89889d5c910a771bbc3f6eabeac2aea824394adb022efa3f33e668fa2a5594a43e766253)))))
(b 182
(b 126
(k 0x16d0a1a494c2317666a32f5534bd03f2650a8d8f25296e6694e83)
(b 116
(k 0x46e927b5494e4394a55c0452854a1ca15b97653b94f5)
(b 196
(k 0x55af415240a6a3b2ac7ec8c04f15745b66ab4af209a02071a1d063b2ac7f23d5d4d427a097b3d)
(b 206
(k 0x832b47930c912a50f334a31ca13d44bd4f41d8c6788f238d130fcf154a7b3f1914187e7ba5e78a7abb)
(k 0x8f9b6e51acbd0d77ea523787ea329c46e52789fa37976832a2152b944cfd0f556b5ca3a4895aa4ad15a549768f48ca5a682b5cafd4fd0f254bb9a98d3d)))))
(b 184
(b 132
(k 0x13f89bd4633940ce9eaaca9295065188b728f3452269d8ce3caa22a48328d176d)
(b 192
(b 86
(k 0x296b6bd4a344d4d36c89b944790a284ad2647e408f67184e20d1f36d573d)
(k 0xba9e53f0831f8f6a4c6cbb27a5e8e319ced2ecc341d142acce5391e35838eeb012f41c63755cf50651cc48f9228095acf))
(k 0x21f6d5ecccdf9aaaaa689aa0e8b3fe7a1835a9dce55259515a1fb3d2b1525699a50db5eb71)))
(b 192
(b 181
(b 82
(k 0x52aed1b25476a8e5d94b4511b489764a82da454acf0819e90a4f54a7199e8fcc4a69565eada70a620ceab1bca99e9ca8b)
(k 0x1174908b4c51b3f70a17547a2d1bb6af433855c7c8f3f5173d2955508b8faaa5299e568b1d14ed3f48f90a5da96999fa8ba4982f50cf8d9fa47cad245169d976e5))
(b 175
(k 0x12348a2d2f1e42557a3d9463588da553f9eaaa1173f72855cfd6f244e730d3333d5143c0a5808ee6267c6d06b9056cd5caa6aaa6094ad72ec20e3e56855a0c48cc2ad4599e5d982fd)
(b 179
(k 0x3d4ce70c7cef36cff0ce51b22a696d534cd41cc419dea20ca548ca92f6622b4db10a569726b95283459833d)
(k 0x3dcf42557252982559352950731394041c6e63755ca96294c12ae7a66c7cff22c23ecf3fc8b20e931748cfd))))
(b 196
(b 204
(k 0x1333f51338c6da0e20d1346e3e13547ab4ab7eaf42a71f4191f1357e9527183fc6c6752a0e1e0a58d97b1f4ce273d0a98d82a61ee32dd3d9995652a8f01)
(k 0x28ebe843db6fd4cd1744cab5e8ab28e9a0fd3551e038926687a2e8992346d1747d13135b6bf57a3fd1f1fb130b98f9fa086a919c6d878fd89a0e7a2771b37d3541d4709de666a52c7e0287))
(b 198
(b 179
(k 0x47c519894194e8096e6d98267d54548f65096e60b22b683bdeaa90855e90ead285173d)
(b 175
(k 0x1428b0a1ab63ef335c6d1e4938b9254794fe3ec3151939deaba7e0b941a2c791e33f49e3ea90395e3a58fa4eaa854b5d6f2953d0ad78a9250c7cdfb6c6cbb1725096a1066d9fd4a22cb556976fd)
(k 0x11fa4b03013d4bd28c830f5395fe8fc5d6d48cfd)))
(k 0x11f7aa36c113fa4887aec2dec713999be9e838ddf2b44d49294f737d2f18252956b6cf63741)))))))⟩,
⟨(b 66
(b 178
(k 0x654ef5245d5ce9b99c46d89366ba73ac21e66740cef4146fbf6d21bf234dcefbac742d25bcab3ac4b0a6ba5a46d134acff4a4fd4ed234ceeb311037e9fe919e62bef346cc348cd94ddbf59)
(b 214
(b 147
(k 0x47c81256f92ed37236fd095e3c854a9125d91a292f5475134cbcd05)
(b 153
(k 0x12b061c26568796af54c53735c3a9862a7374a93a8791afd075849fb1f)
(k 0x95c250508d849eb174bc7f863c7d537ea0a789ce1d51f17d318b91d544d74051f1e6a9bf65e99096b46128e9ea15b0931d2354c9d2663eef)))
(b 196
(k 0x3f53f43cf345412ad57e9ee6b9467388f5d5150920cbd11356547456067b9be54dfb2d071dd49e5d48eac829a5410ae33beeab48d2830994293a46a6ccf01)
(b 208
(k 0x3e5aa7fd14565aa7cd75093bc30b1f849fa7b9fe779b28abd41758da0ccf010e34a91a4c9de239af1d)
(k 0x7e95e96a6cf55148b1334551f4168a8481195c4719c4aabe3ad540411f9b9ee7aa4651b8e8a5ea8254d174acf711bb4a56b2aa26cc0e5af1)))))
(b 196
(b 84
k0
(b 68
(b 91
(k 0x246612448a34b7c1a4c22aa6499a127e9e68ea042a8d28d133429fa84a3ee3)
(k 0x11632a644358e84a3e911649b0992050671a3a219aa50936c3026a2c3b4c8b237c814cd424da149ea667ea3e9d2b414e022a97a3484f4b50d2f93610127b1cb7425068d))
(b 52
(k 0x10117ca32ba146c73f61a96a7a4d8765e9fc254869684f10d5531cb7809096a9467b0f79e97aa2aba51a5a47daa2447586a128b)
(b 132
(k 0x5f22c4f28c0f7bac349e2d9362f8767f1ec2fa131f846eeaf728d0d3b4fd4249e83)
(k 0x10a9b3548b14e3a4f4b50117c195522f87ecf43beeab4c049e8316c21a5b4587e08d9ea02269467b4349b16d093549e15521c74fe1028693cbeb3)))))
(b 183
(b 176
(k 0x161a0cb54508f90f7535d069bd249b046b55e696a02719f278895b7d0f47d3f7a9af55)
(k 0x11347deb5511f7a9ee8ca0c271ee79ac242a3ed51e612b1b43ce77b91a2b70f7acf41ab19a2854606f13d4ff39e5abeaba266799347946cc747e1a1ef0f3fc255e30540cf311a81b9e7a8b))
(b 170
(b 176
(k 0x47c9ba5e2ab133cdbeaf9ff4940d6138d2b)
(b 186
(k 0xb0a6696ad2a3a83190a74904ab8d1f7a9de7e90e2d9362b6e337c9fc7c8755)
(k 0x2ccf5551919e906e31494aa0613d9b922957198e671064a9a227f3d818672449b20d1b2dc816f8468ae79204912dca931dc64f)))
(b 222
(k 0x1024394ca31aa4a9464c91a1c6f15648280adaee337c5da7e8dc0e8a3ccf4a32f5064d93c5565a95b22b09c6c2a930903314cd596b3ab09465eabac2a921c71b40d8111b053ce7a8b)
(b 176
(k 0x83614d50998f90a719bf55)
(b 186
(k 0xfd6756126c19d2a408fea4aa2122ef264e74dd170d0ef869ff551237e9e687a2a57a360f6fd3fd3312b0539eea0f6fd3fea33d)
(k 0x1035241d6468f90a97a070d38cdf1fa77879e350526a06718fd3c84abf63f3d)))))))),
(b 167
(b 181
(k 0x8b30ab4cd2d4bb2848137c99132538d23692e519425cafc3dd025d9324b912a506355aae2694a51d5730a3e2e57e85)
(b 109
(k 0xc69b164505eead1364ba944c61679a761cf3f99a5e8508e95d4653a62608de204c133c6b14ca71bd3621442ab442a9ca314cc12651675)
(b 100
(k 0x1723a94a531168930416c66359469903ca147d204ce44896458305fead892b3afca5284eb33)
(b 163
(k 0xa52849b28c7fa362849b294a32aea68908b569464d942cd)
(k 0xb9234a12b463d2f7fabe60a641bf1b4c94a5d90a8584ca2cab1bca34cc55b04bf490a142ea62697607542a84a32ecab99818d7e3d2ecab1be5da164d4c94b37)))))
(b 161
(b 181
(k 0x17f27254853dd1b042c9e8e45ac68db7c93a72c0c7c6f8911f41ea54b9afa3f331334295a6f8ad37cb96684cd9d7f3f)
(b 163
(k 0x12356d510b59da6293a46d73c446e770b02a263c2d6632a4a4eabafaafa8eaea7227eb92bcd74e51ba0c7c9199e5792e2ac878ea2e98857c7d173d)
(b 109
(k 0xa54fc5c8de3cc7d3312385a7e56a2e2fe595754722e3e8507929d0a219da8d8d718d0b4d8de1ad1d042e72d7ac98d5e2831f59d5f27a42ace78cfd1675)
(b 100
(k 0x28ccf22c45aae2ad5959d5142a82b923a98b5c19cc199916f1)
(k 0x992a446a3ecd4ccc12ae60ae4116855594622c871bd5e1728b21cc135cbf493c419d566b982379460758eabc631a4991464db5cf1bf89f93d634f4f135cb9605334c51d306b695)))))
(b 155
(k 0x4accd492d53141c22e7a5592a0cf335c84ac8d9a47c266b2a096b1b1163199f3342d5ef517e5093257912668117331e4ea855a8558ea792d499284594abfc5053d47e46a8ab6a99fe16942cb616f7)
(b 185
(b 163
(k 0x1417ac753b4b4d74e48ed454933d313045463a609173d08eabd5261c2c28d75aca929ca764599f1f)
(k 0x13142cff37ccd47caca6e5abc51309fa731d306eaa0859e3b8937d4f47eba27eb944d413c6d215c671bcb51aca709531a5eb2f5))
(k 0x27f133bd2947d0b49d330509eb27919766692937ca535e263dd272ee16226f541d3129666ed)))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker2 : (((ClosedState 279 (0xc0004100050000000000000000000000000000, 0x1ff8200009048000000000000000000000000) ∧
(ClosedState 279 (0x200c0004180008000000000000000000000000000, 0x1ff8000010000000000000000000000000000) ∧
ClosedState 279 (0xc0004180000040000000000000000000000000, 0x1ff8000859000000000000000000000000000))) ∧
((ClosedState 279 (0xc0005102000010000000000000000000000000, 0x409ff8080010000000000000000000000000000) ∧
ClosedState 279 (0xc0006100010008000000000000000000000000, 0x1ff8200008000000000000000000000000000)) ∧
(ClosedState 279 (0xc0004100018000000000000000000000000000, 0x1ffa222000000000000000000000000000000) ∧
ClosedState 279 (0x1000000c0004300010000000000000000000000000000, 0x1000000001ff8000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0xc0004100010000200000000000000000000000, 0x1ff8240049048000000000000000000000000) ∧
ClosedState 279 (0xc0005100000000000000000000000000000000, 0x9ff8082892000000000000000000000000000)) ∧
(ClosedState 279 (0xc0005120002000000000000000000000000000, 0x9ff8082890000000000000000000000000000) ∧
ClosedState 279 (0xc0004102010008000000000000000000000000, 0x1ffa200008000000000000000000000000000))) ∧
((ClosedState 279 (0xc0004188000000000000000000000000000000, 0x1ff8000059048000000000000000000000000) ∧
ClosedState 279 (0xc0004120018000000400000000000000000000, 0x1000000001ff8200000000020000000000000000000000)) ∧
(ClosedState 279 (0x100000000c0004300010000000000000000000000000000, 0x10001100100001ff8000000000000000000000000000000000) ∧
ClosedState 279 (0x10000000c0004300010000000400000000000000000000, 0x1ff8000000000000000000000000000000000))))) :=
⟨⟨⟨(b 125
(b 180
(b 93
(b 82
(k 0x33a744f6348b0674599e438be278af350cf1d92a458fe9dc7c226a9204d52b9c2a4a624e9162f8cf0912a2fa6632a269684bcdc390bc4f1c6570d267588ef405033e4f11c69d9f2879e3374e9ce63)
(k 0x4c40ed12258ce329521a23d2249d2346d19c69214c63ea5c4f0fd8689e679fd09063328be33a8a5499e5092a48a1c278962f90e7784297cd1339228b))
(b 66
(b 153
(k 0x106a921c8b2d4af28d5508398a927b9333fd2b32aaa8f8592066e9d26e6daa28a9aaaaa3e7e81721d1f17cfd15c8fd550695)
(k 0x455e337364e71e291a0a7e8af2d523799b68d04b5b67578a1a276f143503031294095e468db455295489bbfd1f3dd172052944d3aef))
(b 84
(k 0xf940a063b09ab09228f93347d5250cc48d26e578ea33952489428b1065786720c9114c653dd3a23542cf1227192a12ae3aaa06468489de9d2346c8a6a940d0709)
(b 75
(k 0x2792ea9274672bca31fc0fe534e94257b3c4ed3a269463392e8b12a4e9225095e3391709)
(k 0x2045122d0977ca42889d254ba588da3e84ab8cd2508971fc0de4d238ce8b20d1a2bc7f09123a2cd919c8311641c250317)))))
(b 164
(b 82
(b 95
(k 0x8108dcd6da9898c4081bc54ef5259e9d8455c71f4ad3119cff3191418dde1030f4c9f713)
(k 0xe3468494089e3488fcc50545d13465154a471c2413d02328d233a123b99e89c6d32b11154a5318d903515194a5da14d415c49944c1f0922d8a6874a612a9))
(b 98
(k 0x1f69a89c634652906b50c2531)
(b 84
(k 0x25472db1da64212df489b633a841b70398a0294a2a898255234984a7aa908abdd13778ea18db60573129298a7a3b455229d)
(k 0xa2a6a94a75192453d2d4771296d9de138ea3796a22e811bc912148d5088fc244a5b69898d3a8f))))
(b 148
(b 176
(b 159
(k 0x102992c4af234911b48b2928f9fe488813ac8b9b840bac9138cff47d2941a269d1c6408de5791623ee337c8141a52a9)
(b 82
(k 0x102874d5474a52f1d42748d2465afb0a9489e6df10291a642563e7da6ae3)
(k 0x94942fb37d1722e91c7ce31f63aa526f93791932718a6c8c5938d2b0501be5af18b9da9a9be809fe94a5e0df43934b54a5f691)))
(b 178
(k 0x8158a0c8b0df7e8fd22c917dcb426646c092a6794248c7c2568e11e95919025b5f65ac1415ef3319025452945a62679a2ef)
(k 0xa982a0d5509182a1eacbc53126a3dc2452b1b284f343d056f9024f53143dc67da2f01)))
(b 196
(b 84
(b 153
(k 0x6e9d3f5491b6879de489528ac04f10a91c8ce4884ed24b119491345df09)
(k 0x25af140c5cdb09120cdb80b7c1070978a1a7fc8c40842c24593c51554a1a6792e468cf3dd492353aef122409629d9fe6d91a122f1235153fd3b03))
(b 68
(k 0x204769738d194348d3b509077cd6027fa121b6463f4ff67933818ef2450221e6340cfd3b50971a743b93246902a1)
(b 92
(k 0x80cecdf59416b3b37e0691cb440e5a8b47d292061c6ff4b4db234818a818e768347cdf4a60278a7438d014ed066fa5278a1afd)
(k 0x819de2e84e31a2e11a8371902a9284435de3a90284a8c3ccfda08a31f9da99))))
(b 204
(b 176
(b 84
(k 0x284952a499204e3013d24d66892a284a929a4454aaa589c64c9224e8a92749108d24abce3788a938c912769283)
(k 0x3ee928b2c440abc3ed22589c620532830409d55e5096a18c8d2c438d2aa92145122cb53ec8fa652d41810afb26506a92547540ca12d52277))
(b 184
(k 0x15e5b073ced068b14c106af279ba3ed0341516670fb404e340d224c8265e70d3dcfb8f841c04f13cdb61bea9284993ec0ea91549328b19c6f92a1c902719327dabe0a77)
(k 0x22d0521c47b3d2d27b0112d87a9286bd446d3b3f5f681a1e488af6051b3f60a8b81b2838198c7545c91083318c24680f9adba87123829fa8787baa4b12d497264db819de5a71bc515)))
(b 92
(b 184
(k 0x1f72d19c4ec992040f1d8a75922c22d2d19c77291dc5651f3ee06799ff510df38e0a7a91522df771)
(k 0x564ef4153d6046e87da06dd43a1a8aa2eac846d070345d0f3bcdb246a32d1de8a9f682a0219d51106cf204913be1b29))
(b 84
(b 176
(k 0x85a3bec81aaa868cea4c7c7195e38d494dc815353a6c9220928324552ef1d691a3e339ea4a84a9d60a4ca0671871d2513344f3778330acd12548b07d030818b9be4c95e50a063b38d2361)
(k 0x47d153bcf54ecdb4f53506dc0eda488ee779f612303414ef265bb2d0cf04e1a1226d93241c0d0d96d44e30fb868869ea8b3ed010ec4a9226db3ec329))
(k 0xfb236489fa245f72d3bcdb048bae5a799fe4b5f6b89b71906f7d9e2bcac28ca1aaa8244a6a32bc41a65df09))))))))
(b 133
(b 101
(b 75
(k 0x11b42cf3464858a248a14db2027092ea10b58b9de85856a0477a230b4b50643d0b6dbc4a08ae4b90edd)
(b 147
(k 0x3d49140d053dcef38457a1642a0c98b6cf9)
(b 93
(k 0x445492c4853bc7795a58c4c234b17890a79a16898fe23eb11550f2147f71a0c1de027c9e2db)
(b 87
(k 0x8b20c1fcee7198d0336c9712f29444269164b8fe1f942578a4b547f3b9bb171222fab6084c7dc678955068188f955b67b9ba87)
(k 0x2928544c5d3dc3e5126192258a2e3eb8d0336c8590e9490f45d0321d5a09a3fbbd0a81)))))
(b 107
(b 153
(k 0x47d314191e992bca32844250e22932468ae88a4419c874c95e0c2991bc5721ceedb)
(b 93
(k 0x19d314b91e439ba6d0d643a26508eacf11b899ba2373b4b4db7898c789f22591f245ea6d878c6d0b2460677)
(k 0x37a446320c19e874890685a06569466906ec0d1e12d6e8ef0b36d2e4883b1b4971f62599e239dc67509d43c52e418ee4892336c891dc692455e8d)))
(b 103
(k 0x50bb4f10aa10b4598532348da10f45cbca13a9def31ea4ca027ca06e71024c942c308d78a264096a44dce6d91b39cdb21e0646d136fa4424506899e6204e14448d21e16185be85)
(k 0x8da440eaef78922819c611b88b44851dce337532c31226887cc7d1139c914284cc44222f3429d4db4154608d799546d09979a148b4bad4215326d9c64896a46a84af))))
(b 119
(b 93
(b 153
(k 0x2929d24477255050c20c6f94ea1248a167d95282a0c45856e068b204852c49a4a8459ac8384840da243e167ea74952c4c711)
(k 0x8da5685a5ea49426ebec4c50e8ca0250850c25fa7aa0625a77c24fb40c41c2de2eb4444d5424095a7aa22222754bcef4a9113f506f3))
(b 101
(b 153
(k 0x22c834144e9b688a1675a0a6308332bec175b6778b24a8b12552287)
(k 0xff088b6de2a69bb0b57ca14a4206e22b8dd3c50e4b9c27ca2294bbc4bdf2799ee419badf043cbe927b9094b53f4ac3513f8ab6c8abdde23c5bafb))
(b 97
(k 0x48a1d2a33916848eee3225054a41ddd682882a2db6df0db34848a2cdb4392e1cf053dd02fb)
(k 0x4450b91a0a1fab17d8ad37c751a4dd204973ecb1254772627ca22a344b6c859f63acfb5190a4b9620873ad2a81a743f25cfb2c5c6569be91))))
(b 127
(b 109
(k 0x42c2cf339c34902589ce061188eeb10e3189167d9ce854c91a0e3889f681a164698d3a830ee8d93b42c81445fa12d70c2cf946c7739d461fe854e9ba750993b92e8b91a819c65893a91)
(b 161
k0
(b 93
(b 153
(k 0x46cc61948113381a7e9398d1b8886713799a3663184dd8fa7491123244d64a8c2106ff3bd1b444693193b3bd1b244eeb1)
(k 0x12311b20cecff42c12dfa6e916339029d28c13384a050b19d62ef1e22c9167aa060d71328cee911f27892211b91a1ef14ea027687ca630346d0b4a434c45fadb))
(k 0x28c51246087a6a553b44b8cff1d4fb3ac692fc21e1288a167d8404fd71a24693edb66f9fe3a9d69d39c789465883491a3a9be9d1dca3215d611287045c9cde4089522d0e1fa75c691))))
(b 145
(b 101
(k 0xa71540a06971313ee2a6f9da80a06771318aa028708b898eef907577a164c8c711)
(b 89
(k 0x132ff4051742cf13dd030978c9f288c147ca2a4ea5a809bafb)
(k 0x3f52e6d2b50b13377a167dac41a6167da74878d2899fa4648d45d0b82834c149d7da84155fa4b94621efd2543f606773756221f0b13167a2240bf53a99)))
(k 0x1e62327710e3b9e682a0637c4ce148bac1f72b3ccf7489623cd19384fb3e60aa101de627dc4d2221357405fe7c9422269579857a12e146448c4c833e4dd82aa4fd)))))),
⟨(b 124
(b 184
(b 90
(k 0x237010aa30a364494a11152a7b013cb648d93e339167d880a7a7aa7cf2cd07acfcc93ddfe87a167d90b3ee36a907bbfcf2878b34a92243d127d8fabb)
(b 108
(k 0x4a90d3d458671d1570127d150e34a93d4f8a655952f5)
(b 96
(k 0xab8ea7a4194b5922d1b375010ea6ea364588da0c8b9ec4427f138e9ba46cf780b8c9f8f25d91241871cfe36f5)
(b 100
(k 0xb538c22d564b8f23d8671d0e641c044588b1e56a54912dd0752aa363c976f5)
(k 0x1dd4a3faa41123f20ca53ed522231d374e33ed0129422e3a808eeb6912635aa5c950f5668c2488aa54831c052e334ce204e3334893ed16ab)))))
(b 180
(b 202
(b 90
(k 0x99912bb1849144c19556cd21ed920429636418d6458f22364d1e4caa9)
(k 0xfeb32a43f4f69722c449163a8ae17701134f547cd69f042cccf5218ca29a02ab12e52916152459124f558fe1e4a91fc8b4f97683))
(b 148
(k 0x126ab5949f4a51520c454ab556628ea8301)
(b 193
(k 0x2ab1d585311ac8322a9faa28d90628e87a7cab24eaaf5112608c671ac235a3a27cab45663014945d93e324bf47d854c55287a4add)
(k 0x817fccd25474cd2529f9e22d73f3657330ae342e3e08380a1f855556198a4a89))))
(b 148
(k 0x454f945d0f18c2adda45c74933ecfd22e4ba3a4c51d55a2a22f3d4753f01)
(b 192
(b 193
(k 0x97809ff472ac23ec7aa602ac9fa87a4c8aa02a51128ba26e307f2155243906449224a94a5599a0d73d334d93ed3ef5)
(k 0x54c5d0f14980a2a89aa67e8fd9f90b44dc68911d405264b96a1830119c8b5588da246b3d475117549b26522d3f3d))
(b 196
(k 0x1134947f9561567fbe5173f50f9ec750b13d8b97e95a266e9127e93d2949341c5447e768e8a3a2b1d4ee568582ce3f3b42e7b01)
(k 0x52c2d1743c2369f7a8833d4534fb7aa032b4f62a03da9e569fbd495aacb34948b2a6254ab27e268a9ff3d8ebe541))))))
(b 180
(b 130
(b 101
(k 0x872ac5728c2acfa358f2428e250a7ca711f17e365d90e98916849454248717d463c88dbdd0921449c3d3e26a551f4691e51f4c54e83)
(b 125
(k 0x11683020a149541a3e672cc1291a2a8ea424671c47d3fd0a0fb5f3fcef38c713c92a9f12a3e83f12c8715c8d20506a3)
(k 0x832ec50a868992a609664f9a4a31535f946419dea18a1a0c7d1d4ef5395338d3e792be77a1e6090a07da8906a72ad762ec9f2852289)))
(b 148
(b 82
(b 202
(k 0x98aeca127adc1851643aac9713f8c9fa459de9f)
(k 0x28b0f282989092ed0f9a88fa84f7a2af49fab2a0a72c085ae7f5f504ed5f53998c345d662b2ad29ca6aa4a124f93f505494253909f5d9525b94a4bcc6bf01))
(b 98
(k 0xd73dc7946481364ef42d0f0abaaa4a35c24fd)
(b 114
(k 0x11c87424bb2dc932942ecd69485dbf48e42a7c5d91633aac459b26696a97)
(k 0x999d4532455653c740d631ad33f2ecfd5553e57d132d4fd0b498e62c0ccd569cc340d6974553e5382d4919f8eca7159339225355c041129f2d92e6c83a9de89364675599a93))))
(b 100
(b 184
(k 0x404676349735ca3544859568093e6bb744ee028da1a8ba26a0a1e07929ad469224bb44ca99fbd42ecdf348935494613c8528c8b5a84cea70d404f547c6ec5cf738cf283)
(b 121
(k 0xea45ad4891065aa14ef2dcbb28c4c5fe8b9c65a9de79)
(k 0x27cbb05589976434532ecf2718ca24a860a586d5db24542f2fa7fa363ec35494950f54cacb507b4ae0278926aa82d469afa5701418a68e8dd92ac27a8a52d4376628fac295d7cb1bbe1a89)))
(b 160
(b 82
(k 0x1554d53137426a8b5e9466ea8a98c646510f2949e5e88b19d1521c92a369996a4f0677bcc5175592f3d)
(k 0x2ae330d2dc9331c28d224b9ac51956112ab25e1a6ea2a5310d559265b97a0ce932445f1ac7b1fc8725cbd374a73d))
(b 184
(b 96
(k 0x1c46945b34b546c9344c24e3645aa4a1089498d2bb075af9ee37d539f9ceab8a8aeab48be76544df16b3b2ee3679)
(k 0xa99ea024f18c26297244ba2b976669262792a52af4dd047459526b844a2ca908b86b75012b8afb34694ccce0bea92945522c670ffafa1ecd08b2f92242ad49eab0ae27815ea30d495ba98a8aa3))
(k 0x17599cc54155416e879893e4b94a5acf415f4f947915445eaaab222cbe2eb2951d3d4cd7d296632b52413c57558f23390e508a49e4b54c4892ec854cd3e5b94ac7))))))
(b 159
(b 148
(b 178
(k 0x106d9334a917c91254a735497095a9d529fa04a308b3098e3ec75225b2a5)
(k 0x6faeca9294e309f9a94a559468bbe4fb1357da164a50b53662a49aa8ea2a99a86294a32f4953550f89943056d9aa3a8a8655b8ca93563f09))
(b 130
(k 0x51aa689c3429c9528e26f9069224795398e24cb32acf56692309)
(b 154
(k 0x4b9af29504b326e80a368fa7e8ba1e2af2b224c786cc42a2a33b94a4f9828f9174dd1f59a5309)
(k 0x1b28eac27711f80a1e8acac38d6d54d7d84a3a2151b5bd0b45602890f2c70c76b92b224c7296627a82aea9989f72b4244c61e89a6e8fa7e8da247db1d4f0d))))
(b 110
(b 148
(b 176
(k 0x14aa3cac8ca3e9bc2ce31067194aa3a7f1743c37c9543d065ea1b35)
(k 0x1350839aa161e4fd8fa7e8bc04f1099a0e028589dc050b9ec64244bb366026fa1e4095266844cf4cd7ec544e5f618c9f9a902a0a6208998a7c83204ab28e770d))
(b 184
(b 100
(k 0x3eaad0b294ff1019da6aa69071513f40a2641bd51f)
(k 0x504518509cc932a47f59a82e535ca0956528ae157091fc67294797c884aa4796ba0c9f27a2a7314ecf58d9ae59820e67413d50f4c45727cb335e1220c954ecf277))
(b 160
(k 0x43b95066bc24c713185a2e9d97eb098f1508385a1b3d)
(k 0x4547312b11c044269a8331c439ae84a922b832d5d612254931d4f0d13d8da1e8ba7e8f89fc6d2b3fd0f42d1f8488aa05534ac8aa2e85cf4c733662e5))))
(b 96
(b 148
(b 201
(k 0x224cd1e5294951d0f25d912509225ac04d93ec215125d9f6117353546b2259a4896b0d)
(b 187
(k 0x28501424cd0a9b5c5d5f37c225526cc2c4de1a7cbec455fa8ea168c9f6e3)
(k 0x9ba328e9cf0b3ecf91159aa628ca3b010a3d36fe8ea6a7dc249ea128ea4a8a9fa257472961a8c9be284df87a022953744df614254a950f39c912ee1757)))
(b 130
(k 0x4feaf0d42d0f44ce3106639123ca629d83cbd56671c645499a26a833d4b3a4a1e42e3f09)
(b 100
(b 184
(k 0x2a9ec2a5be3f9163cbd47aa4c0ba2f5096a15580bd4f26c9cc5a90a5d912548a53d53538d170ff17cecf283)
(k 0xab8cb091dc8945493374586ae448aba84650aa3cb1c6b47e530d03928513364b5399264487922495c050731))
(b 154
(b 85
(k 0x831ace74fc20c6b3fa124ac7d0f0f243cfd22c9724485989af3b)
(k 0x16ac7364a103aad58e2b90e4b9426c9768316a6c952252d932879639f66b27e349528aa728c9b27d9fa22b3145d193ecf21d4d954e1277))
(k 0x50a1247c794f52b2253b6b9572253d31d499881dcfeb5214891357c9ea9d92e45b348d94a49aa4292fb45ce37c88b9d5ae7b92e98886a5e76792ee3283)))))
(b 187
(b 82
(b 100
(k 0x6c8c20ca84c70851dc72638c2b51c65a8c28903ba34aa3eaa40fb1fad4ba38d4a359732d55f3653b45caa6f8fa79)
(k 0x1dc8938c2329730a8493354d9254cd0ee509b2549be4b8d66a98e488c215c7721c973c90d4d4e33ecf51459aa324aa0a127aa1a949ae1f75924ce38c852b648924430aa5c2ab))
(b 89
(k 0x1093850143452af4b521a709c69703baa4e384a264ba8c225527196aab)
(b 101
k0
(b 68
(k 0x38caaa731c38ca553a24b3094b65135384997a61709e26a852a9cf20a8af4c27d21a94a328aa02557da84cd)
(k 0x1f652ccc550893c90d3b4772254e1c6a728453a949370b647d0384a27d51b34c701e6337f2348b2254e7298250a7a5e956b5)))))
(b 108
k0
(b 89
(k 0x11522c8aa1d4135d0d4a4216e14386ba04a524ceea30ce869e22f8676a9824250b11ce319dc2ab0436de73a86661dc86a328da5cab0bf8bb856b3b)
(k 0xba9ac64e15a91297232224b5365c26b90eab1e426a40ad632709f61030d43cff669b2719eaa31351dce1232853dc8b51d6a71a566c9766a85d9a5123f4ff4051746c1fa6a5d872499c7193d4f2a7))))))))),
(b 113
(b 147
(b 148
(k 0x7dcecef1473ae02779f27ba1e7990188a142229f4496e549b248a850308da452180a06849f601fcc507014f56e8e880ba4f38882267b0b3edde93)
(b 100
(k 0xf57da7c833bc3fd02889128c9d609f7abed0b3acb743c91446428505e0baf3448b21c8a66ca841329b2266290959205118ca4c7f9d61d68d912ef3ce621e73b444ff3ae32dd)
(b 94
(b 180
(k 0xc293224dd13e4ca624d1a4265266d9b3610f36ea32634244053e36ac2849ba868f73ccc6cd)
(k 0x24d0d13e9d92277c851d504f904fcb643190c60698599b4b96a1242d3b335222053e7988110b30a4d2f3351b779f331))
(k 0x5ba073108e7a90e2fa9298ab281c841231b66a426ea7b110acbae6207dd25ea2ba7e423d4db7c827a4cdd18c911a623193a425a9341a1a6ea7a3eceb3be421d70d40c93989ea4b49f504578c9f28f))))
(b 133
(b 159
(k 0x8d121409134bd0308d81b36629b09315502a713381b840813e98489879ee46bc44850647a6244481425360c229a04f55390b3edc285)
(k 0x20e22f710f78887ccdee9f9e6812c426ea5a0d0a296f72d45510b0f40c2c0d29f42a4eaf8aa7b84fa02f72150258bec184fa16e99985114fc23de24db353b40a367d9b627e48a7670a0c9f36d1b03))
(b 161
(b 123
(k 0x4649146d1314e70a62b73fc34a367dbbc424d25a8a98da26164a946d6350c7d2d49b11)
(b 153
(k 0x8955c44a871145ccd0b58896e48a6e77a26851f28c92746d138899a8b96ef7)
(k 0x1531127c910f743de242a26810aa42a1e2e843e22832dc9146c2cdb0f1435192e902fb13189a7a444f94ccfb44ca7429c2ef)))
(b 84
(b 196
(b 153
(k 0x17c498ca63a9c7d0ef49a3c1a5de2253e19a6c10afd889f2489de85915444db81b548a86e7e9f24f8614784e9fa7b8d244c54f9638ef24c593accd5f4dd044a05622daeb53d5381cb61283)
(b 171
(k 0x16e1fc4cf13549d266368e24e8fa48a4cdb11347a867fa12639436d9a446936588ca488552345d27cb14193acd)
(k 0x77c2444d92138ba6e91a85c4429eda1526941a3a0c77b9a5366a888bf48dbfd92930e47ba1e8ba2697a367599a7c844bdd0f3ad2f21421536cd355de81)))
(b 182
(b 130
(k 0x18f11279f619b3d24c8577d14db1226da26205de7dc7478a22dd)
(k 0x1b63fcfb46ca13dd4944507250834f8bab69826ea070d05f49a1a7a88136c446367bbbd133eca65b53d3ace944506f111377871a25065ba2223aef42d2675a1ae1))
(k 0x7cb24f53f4ff040c36366d9feef236122eb3fd029d9de469b628edb354d21e333494d54451d26d9b0313d225f227aa2a3a45b54f13862275892c0c499eaf126cef3fe12e3)))
(b 148
(k 0x25ee33a4f13e4eb236ef4450f0b787a96af9df0b09389a126396e7e9d703)
(b 100
(k 0x30512c92050f1321226540942889440aac9448fa489fe0aa8340db41548141922b51129f09b4c9b64484da06261ff31758aa5b96a1366d27df685)
(k 0xa160a4c27df21d68d28485264ce888ae83182749f277a22112e33acf93fd031849790a308feef98a6c063419fdf209975cc485444a11f4fb33a42d5)))))))
(b 109
(b 161
(b 124
(k 0x21422d0a3aa043abec2167a78b241171989876c2d173f50aa511144d1b448429d5c292842c2d01324a59e8a8c2d0146e32e3)
(b 180
(b 148
(k 0x10ceab72344515448caa42a950f39c1d67e7b9fa80a12c9)
(k 0x4353d27a262c94f50b29551869c692864c8d1311485295173b48b42ce78ca0c0ba7f638a63d92e4590aa71c68694e92818e913fb24e3296629b))
(b 110
(k 0x849e31913d7abe5014551d3f440cc541013ca70940a36a7216719fa8488dbdd09114e74094ae1)
(k 0x11926ca711929caa6ba7a76845b84cd9d9028302bc649b212a71c691b8592859029123e1f6cd29ce13a9ce9f))))
(b 133
(k 0x10b429c6cb0815388d9d4e721685659531921e8d9cee126c404e94950d299e215c9714c246067d93e7ab2e3208181c44fb25d36cd)
(b 98
(k 0x9164d544653e09f6693c636b92e2b96e0e29f31c972de1a8f24231d114c431cba40b5e1a7c815e42eb788572c4850d7719167ca222287db5c8f40b34e78ca0c27dfa46c7518d0d11e812956ee1)
(k 0x27e75a16a916e1c26326c8310640a9c574892f1b3ec1d4c73687d8c2892153d5b93e6592efd10348a4a7896e262473a506888eb3fcfd3ed96cd))))
(b 110
(b 148
(b 133
(k 0x11b54c0cfb454789430d0e33194a9895250c043c54a5087da14f140a0614aa3405c709)
(b 101
(k 0x8dbc4c9043a048d3261250c9d81bacf9040c26464250d6fbec4f90631946809265348145cfb42d118494af3)
(b 121
(k 0x48c27526a692286a1ce7404fb109499fa71a8c3bd127d9faf3)
(k 0x51c245d4049522a84a22fd3cc226f94e8a3255018d9e60ef89d3501849094550175a1a9109d4a89196436913093f4817986fc2519404a5155f6a1))))
(b 124
(b 101
(k 0x87081819e6649f22a91b3f40419b0340502789fe7dcb449a7414a438a293389024f4cd24d31418fa4791b1b)
(k 0x2c902e31e66d9fa85a24ff3eceb27420291224c64082fa4d012553ad9019df30f38d1948c4fc2f40c0cff3f52acd))
(b 160
(b 161
(k 0x212830d78498251db410c67889ae7c9833d084e8646a394a9e891c24fd46c63a08c14f6230d)
(b 133
(k 0x4ce1e8118d3f1c654c6c1069d3390e5195210f173bcfb46e1b09)
(b 98
(k 0x2628343a224f35c2f86397c17d5266a0d0e29c2463)
(k 0xbea92851338c47b348308358889759f66688f19a819f6859b68354847a4d6d4550d63a1c23309719425484fd0303212e3669fa1c691435034c5d695))))
(b 100
(k 0x449cd2b364eb31c0ff299eae33ad2a0a0bd4e384a84a57982754a81184913d49f6cc6436502799fa6386f902f31548d2949531d430d)
(b 88
(k 0x43103174fb37d9a4ac8467284fd1521743bd1275906329fe7ea1d9a50cc428df2a0871a44d928c932bc64e9)
(b 156
k0
(b 184
(k 0xe32a4aea303971884a04754c59a4291250a5415cd78d88115e1223481294cef3)
(k 0x4449f590c7438be33a8233437d02a9294a16bc244acc7364ce23912758cd2a5ae0813bc5d40d9a7593c3b3f50f31))))))))
(b 116
(b 124
(k 0x80bcd1b36c7989ea024aa94b13f48771a2a893fc9d3acdf3ec46dc66fa2a7d8ba990f1439e642852a1c5d25526a9)
(b 100
(k 0x7f3f4853ad0f14a4c9d61fa8946c61284376629171a54275d6df1b6234612248b1cd8e4a85d1c2851846922419d2680c44db50878b842154b131d44ad4a246671758e4d9a41754a7790a893ad22f3)
(b 94
(b 196
(k 0x77c6dbeeb27c75224872841d4d244932c70c948a263bd12429d60936fa449f54bcc0eac7799328d962174f34893ae3)
(k 0x21c6da2248a4c8d3e4f31cc470ea549b630922888db4a8ef29450c4541799330d38c779f61269127de6e1))
(b 148
(k 0x9354b1c99284e3048c04fd71952953ec18542779522954937cc910d9ec8c80a3ee33bd3b4893ef3)
(k 0x54922c73eceb38c4f5b6950916394271bcc2a455449421c6b1244a909144952309fa4eb1ceb4393d224eb2a52a10d52a442254b113ece336de653)))))
(b 121
(b 98
(k 0xcd40c44e121c9f1c62c8814fd2d424d524dde8f10943a227c9ba7e94a2b992719c283)
(b 196
(k 0x869b64f90c67384331cc39a1aa706e91c5b19cea9b069819de309926ea221c94a324a57e9f213c651351115439335c683)
(k 0x192f129c83484e10cd3a8ce8dc5c779f6999c2f70eba583ac249d2266666b8c206368b8d20eaeb818759d4f73fdc73f0779c59a929c67c9ee1d469539fa0934793c0eb33299b633c24e9375e323)))
(b 130
k0
(b 124
(b 133
(k 0x404fb0ed4c8d3031e254a947a8753b53142d2949c893192a03f4a6328898e02e3)
(k 0x11b244ff36cfd1d605381cf4e27d86d38d3632912cd046d362b8c2991959a7791213261224fd034c0e622c24ccc5fe91a3ecd0c64cc6dc695))
(k 0x52ca944a1cff26491))))))))⟩⟩,
⟨⟨(b 178
(b 196
(b 167
(k 0x2bf3355d1b12f4ca7cbf3ad2d132769928194a968a55591e2acc9294853b48140d6a8310b4297e4e9628195699b6c3b8d641cdb40cb1a964ec2c4cc6d6a21503325d6ad)
(b 161
(k 0xc95a93e52d24b91e4db1532a57eef17e16ab99f8bacce361735f48ddb11)
(b 158
(k 0x58ccc752e4ab46c3bd3e408ea5c932889cc1d69d838f2277032e4992958683)
(k 0x4eaacdd49d1b24e9993f33c8336d578da22f7091c25628aa7e17591a5f094fd2b42d2145586548589e4993aca923e36ef))))
(b 157
(b 119
(k 0x1a46547cd32fc2fd5a819f654a1c8507daacba9a99e087afc253b48606699d42763e0e65d1448333d7e3690a99)
(k 0x1068720485374cf10e7503695283649224f90a0d69d3cc853aad413a9b28e7ea687ed1d038387967a462472f33cc98d90aad13a9190a398d6678ea7981ad1a4cc8d221fec9829debf))
(b 209
(b 173
(k 0x4890ec9091c6d5a81a34c327c2fcf25891a3fa06b928e77a7e648ef9a9758189dc6caf3b59e750e6769225895ea5084c568e44a469f8ea0f25320c735f8acbdcb13f63681)
(b 189
(k 0x2c636ef3dcf30a9779ea4289d7b9e7270c3425de7a834ac4c92a4a58dab430ea2a4a52ed)
(b 109
(k 0x1027fc54ed056ca616419b67b986fd1ee7a91a5c94a409fe769fb1b10ba4a3ef3)
(k 0x77ae50b3dcab2c4c9083c25627b90a798b146d3f3dd033ccf35309d41922799b6618f330cb1348752c4813dcdb40cf33302fd06ef40d0e4f91aa9))))
(b 183
(k 0x424ed19e8493a8acccdd0ef849ee7fc9c1d6125299e88951424a5445631b0bf84a3e76a362a7091e4ff49e92236b52bc0734cafcf28dabadd27e22f3)
(b 53
(b 161
(k 0x16a3490e4cb2457a94fb30c3a9f66994abf10e4c9123c90ab9)
(b 119
(k 0x2169949c9d8fd4eced49d2d85d8d534245c9ff3312da3a667ebec1d6169d97e819f705)
(b 126
(k 0x9d15f4c9727dbf49149cef0c94894a5c843a2477bed631b1925297e5c93b40cf20ea7946ced4b56305)
(k 0x1fb1f3bd051198da12810f756a0664a0a2068121d635b1fe938b9295fa778c9294d34ee36324b92960b0709b3b896478a62d8266124883749082d65024b21cdd3593f15))))
(b 40
(b 248
(k 0x10afd2c51b454162ef46e46819728a9fa790ef589724ca8c2990651a36578fecf1725794a298fe51956f30a567a6634a46699f626656a0d3e0ef511a53b4447f4c83b5224c9cc30a0d56c3)
(b 119
(k 0x3aced2934cfb1cc448444f23b3b4732950651ae4398f27e9f697a36518d23fa643c876a44e62994a09f1129506ab)
(k 0x1b4b121515039ac48540932a32443f56276a3657b3c0358dbbd03588ab204b92660a2646934dfa790694182960b535f9da4fa220991e4aa34a0c612241cd3e855c956f3)))
(b 197
(k 0x752147f26d9f1147c3f502519eedb27c10b4930de64e909445fa819ee83)
(b 185
(k 0x27e64dad4715a618f32f13264cec30e768fa2230dde7f96363162fb15e529867b8f24251127d6323)
(k 0x212ad47c48cfb1d5de819ef3f3b4222ff4bd2b47ec61adf67bbf42263ec9a564ca167d84cc4646f3)))))))))
(b 196
(b 82
(b 176
(k 0x81cb5d6c3274a3534ed49cdd46c2a57e17175a46ad2e4992950b14ae361bbc29323a69c66ea1688a062bf0b4452396bf43b4baa9a6a519c649a22f3)
(k 0x6e9ef1f3ad2d0dd9dacaff40c9d07ecd5baaa81e6061baacef969ef11236b687f9d51146c9945cb99699e79a52ed))
(b 146
(b 180
(k 0x4dcb41c69b61a7eff4747346c5fa369fbcc9f9c6698359653255936fd)
(k 0x2c5c72d3dc9136cf316217e58bbcad7f93a1a6db42ce31651f7ec542174336ce347d237e8438f27fa4e91ac51b0aba39fe85a3652a46c31addf09))
(b 98
(k 0x1fb554b4b5236b95f51d34c990f1215024e91a81b6cf3115091d54f635926438f309589e6ef091b0c611e5de8a9ee0f2478ee49ac6364e8eb738b540c8d34cb97eab491)
(b 90
(b 107
(k 0xab3cc4423454f10f27ec74ef21d095f47f8237671e6aaef45e12999ce48dfb6d24a198963d81ff3b144ab139e48729855bbd174ed253f49f2d)
(k 0x27a64849fe81a44a1065849ee76a0642916207093b5d6ad3f41e6798881ccb3117e9d654a2a848ad9fa75c25154cce7476da2167fa446d0eb84aa4619ce7910e3cbf65abf))
(b 74
(k 0xf34451b155264b276bf5032321329f245491ac8138c3cd6a36b6c46d623c9c6939e64c9023597275bbe134d)
(k 0x237034cd1139c22e22f30db67a6691bf4871868a8ab1863c9524592275bbe128d9ce246ef3b51b444e747477c55fe1e5153b4914cd1b39c286ef5597e5cb0e06116ad2c4c31b5fb2d))))))
(b 184
(b 146
(b 161
(k 0x93a171f36c1554a5ca1705135979a685a2e42e8a8e93711)
(b 169
(k 0x30da6bf1750b44481216ad45d051116190ab92c4e31c638d0b3acf56199e8289fb8e2a75)
(k 0xbf14d8f91b45533096d8d0a8aa22c3859ce8b856d25114b473a365ca1210a3396a0e0ef510548e168a8ea529c68b986f7)))
(b 162
(b 82
(k 0x14999c1ca6a0e13ec3a8a5a95a420f2f7679d71b149a8916579d68fbcc55de651a365687d9d6a99d4a938d8709)
(k 0x16d4988c9f11558b0ab6916cf1cca30f649a5a8490927ce65195b552ca79a4217e7727e2a246bf47c61a46ad3cc9f84a226b))
(b 98
(b 194
(k 0x2770540c20d7258bfc4564a48aa234834b0c8154506fb061c256aeb)
(k 0x7da4507424f13acad0b992932468ba7199275c14456067f9165688b244838485124cfb2641e676b92360b6d22284892abc794260b1d))
(b 82
(k 0x15e7dc251b2363acc33dc7982882c2d095451f79d34e705cbfdce2459e849c6a69f6132e70bb031a4b9294485492e99e71bed872d)
(b 90
(k 0x57c14f34247d9fe4f95a758ff22ceb2ad1b27675abcfb8286b3fcf33acad0fb358ae279c6c384db4215157fa067d83c963056783bafc7595cb11e4ab1ec54df678a0a7593d872d)
(k 0x829e42e50a45bcd27275091f68d88fc248b1e5e60e34cb0cc92e4812960b4d))))))
(b 160
(b 194
(b 98
(k 0x46d073f43bc155544491a4a495f6a5a2e719d709)
(k 0x8b0ad21cf28f9da93a228d9fa425598a90955446cea82db60e20ab940c9b056c0d2345aace36194c21d52489053c829c244250e4f58821cae29c24569dc1deab298962ba2c1d556829da8893d8693))
(b 162
(k 0x5559f1b04ec44fdaf9228d84aeb30b77c548b12349e928f9c69aa56838555870b46c16cd645c8d5a0eb93b0d430c3a4c8d2f38ddf09)
(b 98
(k 0x16982b3d815251f244a489e2b54912cb967c547e89ebec448b040d0d6205377a1d0b40d172e55a889c709)
(k 0x30c6b5542c5de6da932320447e1646c8b828c388a0e79827ac55d8a82a60a48a1c790ef41d23438f28aac4f307593829c6ceb15d35569c625b0e1293))))
(b 162
k0
(b 190
(b 180
(k 0x33c7f1ac919fe67a068a9ee474b11e5fa1d4e32651d34d869320a919fa3f4e36189939d9e84a0c132c3999c60835cbfcd348ce37ea2edd096a7ee7455097f8d324c9920c8d0795aa6682ae5faa3)
(b 176
(b 98
(k 0x2e4915243ed62619264c91b0547c20f4730dfa8da06ad)
(b 82
(k 0x40c911d67da5a7fa070746c4291696a0a50a3723071bf532126bf7d9727685c67f2d8194ac3)
(k 0x2474947cb8956206753ad2338d0f2d1ac41dfe7d98648a46dd0ff569221fe7ddc505565038a875ab5053ee0e20afb2b4ed3ad1b91827eff3acb43ed63053f51f0d24cab49f3b58693)))
(k 0x476530545cff40d0708293eda90ab2a48ad485595251f245463edbaa0a5b15)))
(b 182
(k 0x3dcff3f416279299fa5695657a4c6b0849adde7ea06569ee4b51d2d4a6a3)
(b 176
(k 0x29cb41d67996a9b23474779f6919c68e9fe95a06c310a8fa56b692688bcc3be5e1f6595895a759112451f2b50a30e06a3)
(k 0x82a0d2d3fca4b3b1d40c076ff41aba7b8aebf4f75150551a067983cd7291946538ec456d))))))))),
(b 146
(b 160
(b 194
(k 0x4e6712c20e826d95e8a98cbd0a8cccc6282cb5455f419565710f91a361768336c9199a0a87)
(k 0x13db8ab2832be1683a264da1ecb29d0921d414c45451b4c50f85a068994d3ec43d9698c5e2adb4342ba1a848a78aa3705))
(b 176
(k 0x11942d290539d476299463190656a36f5415030a719d2d488ea869b6292df4de0afb)
(b 184
(b 60
(k 0x7b8ee7519ca70ea739e653c140a6977b94edb2ea96aaa809aa578b6cb)
(k 0x4063ef70ab829366d8965ed0419e5ea0a25d04fe7711b5693a7b84b4671daf46d9e68da0a969a2633a9aa970799ee97224d52ea7ba8281a026a9fcbb2bcc6cb09e678ee338b6a7))
(b 196
(k 0x264838bc541178da172d869968e9b6f738d290a4ca5e61493cc6c9d41d137191b859bf01)
(k 0xa0a170d0a0cb50586becdb38c1074936e823cce346d4918d6165c0447d13a0a0e2267f099d560e87897d56368345596f5)))))
(b 160
(b 182
(b 180
(k 0xaca0ccf574f54b4d5131969465e9ea6aaac3cea2b4aba96c5c42e4e9ba6684a5698a0a5665a2ba96e55718d9e663)
(b 216
(k 0xef0837d94e078de1384ad0d4b53d41aca573b89698cce5bd456113d5b9de7bcc50512d2986f1dc5713d06cb)
(k 0x631dd454259125ca7584f932c8d8c63bac270877a8a72414f9546126f4c412d06478fe9884e20ce1318ce538ee5e99e5456d36d0518d1b137a694f092bdc52d)))
(b 177
(b 180
(k 0x2668d9253157c7954420e1ea29aa93a628d8fe991ea9eaa284a628711b98a127aa1aab266aea4e6aa1a575953d50d8da0a63)
(k 0xc6cb29c4159ec0aa277c346dcc4989ea1c2a312777a0a87a0e9a5b9ab09))
(b 197
(b 180
(k 0x40c2ad067a93251d142757c25aed81cc5171ea96c2420d0e8b9eaae97acf13a849aa3d50d8d9b625e4d9695e63)
(b 176
(k 0x15ca68c64ca5b0f1bc272ec0ae832f6e237831a7553355272f68317020e828133aac0a6a7409b69382daa4274622d95e81419da87)
(k 0xbd534d54f487a0a51a7b193d41dd074c55944e36a6abe7b8a0c5c635155982840bbd5f2db1740cbb87cb42de8243ac248aae48e0b0d)))
(k 0x93c25114352d29a9e9b70f3b445e22f3111518fb9688bcb67a86c6c2568761a268883be8288c2495a2f2d8784b5f7412b296b2d1733c56556b8a2f118dbd505))))
(b 153
(b 176
(b 82
(k 0x47c754a421f1f1d6e64451f8d9575530c46d567a98749202a690119c639489d534a92447916d0f31)
(b 58
(k 0x5f447eaa779b67dc75134c41b72998a82899228c96f01111539228cbd4bd)
(k 0x34a1f012acbd21e8eada8f96e55855d25ea5e8eca31564c53380840aac777a8775187ac44b747ca319cc65ed54809de8f8ce5b94e9b)))
(b 66
(b 180
(k 0x163133989868eaaa57c0545544f92c6bd95e99a630f266a8a3a9895d3dd513c95ef323a267374655580a8aa8a3e6a9f215694d65eb1b)
(b 164
(k 0x10f58ca930c1d502619e4d50db9496e7aa2a1f76d8fc6c8aa3298a3e8ea529d)
(k 0x11b0a8b2de67ac653149cef3ed0338419e329893152541275de7a96f1504a4eacb8cab28e8ee43aaa419de27563094d8d3a21c978db6c1fcf285b2e625b9c301)))
(b 76
(k 0x3bd1d03a99cf7011e4872745463aa49498a88d9ecbd5451f10f6aa1e621db0f44c8ec6c792767af91016d996236f514d6e36d4623e9115d7b19)
(b 101
(b 196
(k 0x4343b6c6d8f27f2741350e3f93a83021b6d0e3f9360a6870dcf913d0675)
(k 0x22ef94a459880cf5192f4f7355492027a9064f889c3590aaa7af33b62270a1e8ca060ec8344df34511b37912268ca1ec9d3dec25782b9ec9b32c9721cf2236f93cd0f3b6271d))
(k 0xff0120d1f202b13d4a3083a8b0c19d563a90141a747c833cc6023b4378a641a764e10b3cc04f93ed03619314051944cb72bc3f8f23a95ea89ef117983aaa28528cb730caf0ea9d87a051b)))))
(b 104
(b 180
(k 0xb743aaa8690c2ac664f5095651d554f701112bd28c21d0276b5413d567b90e6a8875561286a0c419de869aa829ce819b62168f995ee63)
(b 176
(k 0x102fb0d5a4ac2aaa0286906799dc435de80aaab0a1ced1125b8872750689b840ecf6096bb56529418aea7)
(k 0x4f4634b4ed45418d3b1d21a539063199619f4132e03293dc36cf718cb73b83dcc6572752e5d956354633dc7b65819c054f19)))
(b 97
(b 76
(k 0x7f19c1f65b539129110c465f66a9f23fa7a5eb6cad1153cca64b8fe8d9ce13c4319c5516d0d35407696535889690c6733c5b2f50a75037bd61e1387c89d011bca6b7)
(b 126
(k 0x8796c214433a96e488f27b23c3b47926c8f3a96e532ec2d93621a1a259ea3b4f51e686aab113ece13e4a67f)
(b 71
(k 0x1016d9ea219aa7b27a7b9e67a9ceb72f421ef73b50991a161ec27b1f3dc2d0f2f5e61ec9726c7f09d09829d45b9aa7a825c665a868708972d2ee3a053539aa829ec9b8497afb)
(k 0x7b9fc4b07b488aa3f87b429d41d4cea716e2a9e6618298aa750799d4fb1d9ee6d99d0a0de7519c7f3d4f281))))
(b 181
(b 76
(b 196
(k 0xf73bc8136d0b3cd1710f77a067b917799ce80a366fd044ea128d9e66facc43e02a6a3a9e9aa8699687)
(k 0x46c9d4b4ed39d0f42cf3414db1224eacc59daa7d9e634a3687c24506125ea02aea9a8e89147d1d6a89921e7af9))
(b 69
(b 66
(k 0x11e3c92ed53cc1067979865bd4ef454ad3e4db5da0a7f10f77a369d)
(k 0x2ec0767f94a16539f6512c4992746d922df0ef7d9069388e9f6a745de64ea1e829056fa051b041c54a2859be2b841c546542c7937cfe5893acf))
(b 83
(b 113
(k 0x18d02948a479054e0f6f7783d4c6d59782524db7bbe8e7b9444c4e15590e7ba530b0f5a39f2fb)
(k 0x1653185ccd0f39c0b29d999f24ce1e569f673a04369da338f939cfe910f954a0258a16819f6db0949fdda848792050b3b556425f6f3))
(b 113
(k 0x2046320d4d21c26307799df0b106849da8294f2922a84902fb)
(k 0x264e746cb1111769e67ca1277996a90573190e2994e0c6f339c8346cfe7d9e425284b56ce8d8d56588155883194a90ed0d204d51e4fe91)))))
(b 83
(b 202
(b 177
(k 0x7bcc4f5404404f599c44873852949c446e23c9da5d90e1e652f3)
(k 0x205034452f37c3ddbe43aec3b5ce63a4ea5a1f231f2a481bdf280db4cf1dd068887cc3da32b22221e7b20df244498a2255a52ef80a5e81b6c94a1a888f987883ca4f54451d454f743e5ef3))
(b 161
(k 0x2ab293ed0b08fd8e629c976aaa830143c53a9298a526d9ef19029bb54e31ac6a8831d254733d066d9ef11055bd69241a3e6d8632f47721e6309)
(k 0x21aef48ce740cf749d0f07bc558687b6c454c340a4e639b673a3efb077c260e8ca1a7398e818637bccc4ce3293a1e80a521eb4984a630b)))
(k 0x80bcd0f4751b434ed0a4ccd1b7a90142dee769b61230142d51455277d91f4f5155451d3d5e719131779f68d96e3c840bed1f3b53a3bd1f3d4fb488a76154920de709))))))))⟩,
⟨(b 119
(b 153
(b 109
(b 75
(k 0x5193b114148b19688abe7ca127da06829033fd1b4162a791154167e81848c5637471ea41a0231a0a489970b1314ea0a519962748b26283212a34f622fd)
(k 0x2527f0a34a90a4e9561fcf51e51d31c444b11b3590a4aa440c6977e8f29e952489168588dbd52935956cb1fa29d03839f67b92a878a72544a9e4a9204918d81e6522326315e2b3b0ae31c453a83))
(b 101
(b 82
(b 193
(k 0x11143c7d294791544e94e2ba92658c265)
(k 0x10f44503233053ecc19631b22a85842e7b573a9ee308999d4651861e27f15147b98f329838a41e6223e9ee87a06ff0ff415193d4fb9f95b8782950328dbe3653cff13d4c6228dc0cbdc3e6659))
(k 0xb107fc262a27f0794a37054acf713185a6627eff43cf742c4ecad1b32828a9c652cbbca108ea1e928d9ca4cd16cb27e2c835a1c8b10f3aa065fad94214645c3c7f1e54e236ef4fdef11))
(b 93
(b 82
(k 0x4cca5154b11e458a1687881ac6669ba56611114ed198194a18c41294611361e9d09fd262afb0952883a1a8fa2237506358b1695a87410fcfb208a540c55254b31b)
(k 0xf63f96487a0a58922779347d15b7e922779968290a7da925f11b77a1e65b941eb113d90e3b8fa3c90aa710f19d0388a0a1c9de1fcef29cfd4163695))
(k 0x1d45292a404276228da13033fcb33351d0b1564a94b052c41e63281a3a94a12a3962fb0f77da760871fe1e528f259888b143e0aa1))))
(b 109
(b 173
(k 0x8d912f74d54739c9504ad4dfe50a8e85922216f739d071112a4c91248acc1fdce8592a2aa8e810f24c92a1888d9546b135024ed230310b8888b46d3b254a281881a2aa3255022027b28d2275)
(b 177
(b 82
(b 180
(k 0x2ad4c5d1e5092ac57262f735c424ae2f81e1f92e3fa1403e6b4b90a4e8ae63)
(k 0x5503f35e3231bd4571d44c5ee4caa678a1303204185320fc7715d3a76a123c956212554c4f14a54e0829d204794b9225d))
(k 0xf27f31a5c8b02a9fcc645a64ab035bb4f63b93a3c8fe4588a9129c539224e9160eea322d11111808aea7204912ad0a75))
(b 165
(k 0x11642a8eff152812528aa327b9152043dde31b96a12832844fcf71e8f2739329d90a81a44489ee4b9ce819fa55932cb07b8d55325e363c9ce4c90a799431f)
(b 169
(b 180
(k 0x2c9ec470122c2c8d6459565090c166aa3a90935916a306a4e92e2a659429ee1fa0f12d3263147428f21fa9f9550f3de768484c5fa854cd57a9a0683)
(b 124
(k 0x9aa3af927ea3a0715042cbd5399a071910f464c68e91729)
(k 0x21421e853a8539068597a2a25922b59ea14e41a14914568e4ce072d086bf5154cc913a9ee81894c34215fb0f40cf71337aa071927e81c55073b)))
(k 0x47c47cfd429020557eb2c8112c914c9432f0769d49946cf70f63e2229920cf712cb34d4817e9433b)))))
(b 161
(b 93
(b 82
(k 0x2df2b0547d104548aaf52148939c812544a8288fe4d44902228d2a5)
(k 0x7a8914aaf9ce42d0997a6e0a1339167f8fa1e65934508721423ea1f5b889ce409664490a5f11248a0ae50425ea7b4750d374ce82946a707e98cfe1027f22cb33394695))
(k 0x1ee8fa24959f67ba448123a52a529aa228792a409ee73a0305109779da1a820d4a1a94553204fb43e5628644b7c551d4a543e0a42c8b54d057baa485))
(b 165
(b 97
(k 0x12953a370d464f93dd151096f94a455017ba4451d1946d2b6f88173a0e1763e9b8817b83f9ca949ecbd2ad4b05)
(b 187
(k 0x95a450b4140d4c23a8fa1ea83524b2958ca0ee911f47919425d4a819ae7ca0c831b)
(b 173
(k 0x14340cf72b6df295292c50b)
(k 0x236df2c4f722c26719808b6c64f1474f78da0e3e5193962acb10d8da167f9ee3de56ef232978baa392f869c28188cc6d0ba9829e126ec34f150d034767e83848a96562571540cff42def2d))))
(k 0x27ef509977a5eadb7d474550b43c3bd2f4caa682902834ad0308388932829dea715396a0a7792b4fd5394b94102cb81a5ea9a161e51588a0af7)))))
(b 127
(b 153
(b 89
(b 185
(k 0x6b25479294754acf722258a3e7b9562e8ea9f87e890418d69781a16222977ba124cad44c92a55a6a849ee07f406ea84dbd035054b13)
(k 0x1db33212891e4751433ca1207585c7d6a112a54253f28e26f3))
(b 107
(k 0x4a94b3352d0b031c46a6fd0634a87a9ed4a7da76a58fa53c6c7781163689bbcfd449f63c8c27fa64a3)
(b 167
(k 0x111529467900e54f4341a148b2040f311539111fd4a2227912546750671c9960a52cc44cb30a6494a3621283294611e63e14b931851b2ad3325c28755529069ea764b9e62289)
(k 0x42bbd4e1df1f185567b88f84b1121233a154a4b844a3e7929c8d22cab28c518a34fc8b2a87a2483b6171f4fd09429d56af3))))
(b 109
(b 161
(b 89
(k 0x22f6b4ed5f204e71250b0ae3a9028511b308961c8eaf7)
(b 124
(k 0x474890444f33b7ba7e8ba5c753d4b311b1d62ea5)
(k 0x27e8b0799fa021ac8b2050a6ea9c28e7da163ea508585a7e222859d9f6a30ea309020f31b0c23cc44397b94a03353a8e0e4fb52c7c31912208f2188d230c450a83)))
(b 89
(k 0x30bdc8510b0b1751f265174ec7513f819ce0ea817b9331b)
(b 169
(k 0x7551bdc55040c45464b9e42223d7b8aaa926497952879ce14e751850f08131b9ca988897bf4e722cab2a59685)
(k 0x869d6763ca928fbf4cb2a47b8f2738eb1b07ba5a834451f32d0f294c2448185970f205575493211676c3c30a22e7424979027a9662c996528a7cc5774d48188bf50b0b))))
(b 101
(b 161
(b 159
(k 0x10989b7c8da870f02a8cb6f5fc5c22c79889025288d954ed879f72b47c2871f4348910cfc21e1ccfe863f81c95c5118c8b449f62571145d0f4cc3d91699a057e85)
(b 124
(k 0x3cc462ebf1fc61224a511180a3aed10b7ba3e87c6cfb11d88a168790a7d9668b)
(b 165
k0
(b 89
(k 0x10e8b8bafcf742c851172a9ee42a171f0c197d131a67eb3885294f7a38a8afd3f4251b8ba1711)
(k 0xf59f8c2550d4f7214a50a595a3e042b98a255204410caff1a67e0637adcd3542a1e1fe7947c411a50f295ef11)))))
(b 169
(b 89
(k 0x40a1461174f70570465e1c81c9028322c6b5fcfcb109fa65be359ee588ab1b)
(b 124
(k 0x6ea5c771fc874f4e5214408fe4c81a98c4b308ae42a0c43d3f46d32439f66b)
(k 0x1538d98c1f7594b81d92d2922cdd538ed465ae4390398a12237454c53335d0f4d50988a0c88a1240a964a5114567e7d8b109935994251445915636ef)))
(k 0xa5a05072d26685bbd1f1573090252835894b1205961e841204f74addf1b)))
k0)))
(k 0x134ada7e4151120d03374c144dfe7b94285aa4fd0488e60a7d95a116ff50d2f44cfd4dc25516609965505f1e982914c91221aef44d1926b0513f2f9167ba2640c4552f3))),
(b 145
(b 154
(b 167
(k 0x151097d4d3f8ea5289a04a9a944694ae3)
(k 0x95719de78a7e910df89a5e9f9e28d88bbc54a11f2ac6c0ae8199a3e850ff99a368fa55c6a92563bcff7194a78b0c545de33a027f8e33bd234392f47ca34a5f2cd))
(b 170
(k 0x2935921c7d88eb8ca537c95bf50f6142d35052bf53538c95a4b04294c3255c66f93541d134adfb4147d290a771a5215385bf4a0a52e31ad0f31)
(b 98
(k 0x205fb552b8ee259dea706f11be531135b6aaa7f93f7da6210aa938d0f2547190a5692b317794a16a85295314d5fad7)
(b 186
(k 0x1c6454d726e53bf6927c94d7908729dfa8fa32768867cdb49b07b5099a5482154eab294f915c215de7c9ec47ca97199a7ea1ca61fa872ad5915255b5cc755)
(k 0x43cef2a4df4bd0b564a530cff3ec85bf49f98677a5e66a6248d3f454a9a2e9194b3378829d7e52bed0b2b5317e94d35)))))
(b 110
(b 154
(b 113
(k 0x57539ec52d1333502549c687)
(b 212
(k 0x1e271c6c0f68d3b90a509fe6091b4bc33438aea9047dc6a9779f27fb3410a8121d4e4d94a0fa7b50871dfd32fd)
(k 0x1528d3bab22b9ec6f3049b08d90d527e97e870fd5f4ae3c4fdb8897a05f26094937852922770a53b8775091e669227b26e8253)))
(b 178
(b 100
(k 0x2451a0f22490b554089cee5312c14121502533b95c672c28716cab)
(b 132
(k 0x1512ad0f4ad1b3aca12a42661e439571304c9e46f1d4851dc892bc912857e569525597c236551bd1a4d8771bc6342956b5)
(k 0x52ad41be263bb0426cc660852ad444d4a6f1124698cef4117d3105f294a921824aed1b4c45497cc687)))
(b 162
(k 0x7787a9cb55848f524ab1122ecf1439425591e3b1413d9565254e0a71d84d0f6d)
(b 170
(k 0xa48475942ac243a9c10a3b284de43aaac1226097a9ca68143d2737ccd9996d555072d5137ed047e8ef31)
(b 98
(k 0xaa9dca713dc45554e571bc14e813bada318de4d831a147b26d6ad7)
(b 186
(k 0xf335cff3e43b8539ece3294ab3e49b14a5392255b5ca643846ad4992948731d547e853d0429d0ad72448f2986749)
(k 0x9921e9b2b4a9294ab085899823d852c4cee5a8ae0a15aa148d245ae085469dca51e46715c9126d4e53)))))))
(b 159
(b 100
(b 162
(b 83
(k 0x524768728ca4a1a94a6e8f9ac890bf89a3e879d67b2ac47de693a1f43)
(k 0x770bf6b8aa5195e789863c9acbb19cab1860aa8d37c65255521722335cf13c95e7b0b9a0a52254c3395297195e10f417885063f6d4b5175954d4d5ae8b))
(b 153
(k 0x7929a53012a51f0a94692a3c90a0858f95eaaa303c9527b214bb94a4e0757faa6662a63ee5)
(k 0xf6d7394530ad468ba4284b2350d21d1d4055255977472e43d89680a1a43cd426c855061a94a668e8429edca244a92b4bb0b9999ae7d9d689a14a615c851dcaf085549e63cb5d4681)))
(b 91
(b 75
(k 0x26546c31e43d5327895e56a5ea915f83a5e93a8687a3ee3)
(k 0x91758d23cabc28cbb89a7e878a3a14ad4fd537983d87285264bb998174b657aa4c30f554b5cb98d89fa6245a1ea9043cc553331075548754c6dc689))
(b 154
(k 0x25a2c1d5413d4df3d847ea2754bc8537d0ea919aa326cc1)
(b 181
(k 0xa937c991524c8da4092251ab4bb19a10f0f1ecbd2ad525c9325da14116f54d50d568de3d9364c946bf)
(b 199
(k 0x3357ea32e4ab1c25591abb)
(k 0x21eaf38cd72ac9b2ec5661a8aa6a4da62809eacd066bd50e1bc6b1d4318d68754886b5d5e38d560debf224755654611766afcc34bd1f46ce32e41d63e47d0a34aa4bb098a8ecd4297297aac9b49))))))
(b 103
(b 100
(k 0x2048729a151b30c5f0857e87ea14bb244a986a9a4a602226912a4b935c61089d248d1d4268519dea6b394214811392210a7ea04ee2fa8c4690255835b5d297a9ca0ee328f1358cc3b0768e94d0e8b)
(b 84
(k 0x2f46b1d4cd3d43199a298ea428f535d240e552489720c7230ca45bd59a950194c7417aa4696a6a2446d18cbb21a8b5f87aa446344896a04b0bd56543d4d35c4c336367e8ce369e648976e5)
(b 132
(k 0x48a0477046d25ea4a9563aa2cb507540a2648912458d6a3)
(b 76
(k 0xa4a8d2d3d495395590a65a9faaa846d2a759faaf319cb41086d5de67885aa26af594e5a0a5a57)
(k 0x3189c6b28d290e53d44e94a2c205163588ea469abccf131b842ecc6359ca04f410ed49458be4a8850274299a5c9845f0e556670ab5050a5e9462f9ca3595e57)))))
(b 89
(b 208
(b 162
(k 0x7514c6f23caf22c6b2f41bd421c7272bcf64c94a77113284bf3da3e19d5651be42acc25f8d61755094d9a0cd5e8705f9dc8b2ad0eaca9c2fc95119464094e0a6bf2551612b26afd1f264a344cd6d7)
(b 170
(k 0x1574103ba8682529ca609ec12abd57982299566f29c979c655835df4eb2ad7a3d94a44c814bc6f282e3299ca87)
(k 0x1aef3304ed22c6f14a91a3a434812a4ab295137d9da379c6533e4138be37a264a9d63b94e1acfb1dca53e4953ac6f6ba8c21d7e9f9c6379da4a843c54b6a54ab47df2bd0e3334f6e5)))
(b 187
(k 0xc30ec7a9f2559d65f10b13294e308d86946157277aa0252a9c21d9a5094a6fb948d9133ad0193a2e0ee37aa4755e8e30ab38e828bbd50d26ca34059a95)
(k 0x48c27f332997b174d50137c4d52a89a46eb42c4aa266fa32728eb44ce541e7e9abd45fa261d9563a94a49cbf2954efb)))
(b 187
(b 75
(b 153
(k 0x53c8c2a35579a9699a1ea4aa67ec754d3c4eb49c152b53d95e519d62aa54c3ceb53845946cd54d2af514354d7d2aa4e0aea966932e5)
(b 162
(k 0x26691a977f2f5273351b364bd9d64c92b490a75c99a4c91b14d0f54831abd2b3f1864283650aa72d4cd878c37598346d2b53)
(k 0x2aaf33f4e5054a15e675d1c9521a4cea66f9326c92aa521a9fa96979f2057539324ac35e2728284cf531acbd335fb23)))
(k 0x6131cb92842254a0f6894bd422aca126457539ca4aa144294a4d8fa4a8294a187cdc95449ca294f529c953c4e54cb0c79055bd4b94595e4d850c3407929a1b4155a2e57bd49b404e34a9cacd))
(b 167
(k 0x3ad4f0d4dd5b4c407b5394ceb28d0a3ad334939426675a154e193bb9f691a156b3f035eaa86a156a3fc697287b28ceb22c4b2949b53a6353)
(k 0x42d013fccd3c40f6f6938d71fea73c67e06b5c9e2a76184dca6b566bec4dcc37d8a393a0e85a46eb0215ea8699b3378850bc4af35dd67fa170f))))))))⟩⟩⟩,
⟨⟨⟨(b 119
(b 82
(b 162
(b 176
(k 0x8fd251b1d68d9e663c8c5fbec9ba5a9a893a3eeba4a5e78c2cada9e78a32e3)
(k 0x374ff395493c4f912d859160759dbfd2d6eadb192730d3f438e1e7f9dea2a463fd16858799c685d548b514f1434c711))
(b 153
(k 0x10f7fc651b3f50b0534c73150d49255df0910baaa764aa12458c711)
(b 180
(k 0x13197bfd0b4340ff5acb5fa779f2212a379d544c5fa869da829f33b)
(b 81
(k 0x10f414f113b7fc643bd9a7f9e67d9ba4ac2456dde7d89e9dc342d61f0b)
(k 0x11b7dc348da6a91a3e82c24f94650f25286884b7e6a212eb91bfca4a32869fa989e2829da43c2c0ef2d13e1a7c92f18e6ea1a5aa165f0ef75a460a9acbacdd7d9e32d849ce6f)))))
(b 66
(b 180
(k 0x10b5a9d42aad17fcb4954dd4910baa9377f9f24aa0a73c741e65ad54f61c695a3685d546b3ccf13f916f50b585885ad4d14dd053f92b0d)
(b 153
(k 0xa382a16754bc851650f25467)
(b 162
(k 0x57e5a85a1a7523675ab484a1a78a8299a1e799f2ef)
(k 0x829fc3fbfc672b45195aa48cf0b20a09b7dcb505146ef42d4919eb26f03b3fa0aa483e2c8519d5de33ad656a049b8ce0bf0d3fcf1254a33e5de5a87fc355b23))))
(b 98
(k 0xe5204e30fe3d916829fe739bf1107b278ae212d13587587a5d3b8deef0df308d673a44174fe358ae3b8334083ce2223244e742ceb378279fc571bc771adc675)
(b 86
(k 0x768cd251d4151106b489e28c8ea56a2243ce33bd0b9ebd43fe3a859c6949f2e5)
(b 78
(k 0x71a8a79a56a49ff1142d194542d4e388b056d0958f83ecb2338ec6ba4c248a9f24660a77b9531)
(k 0x48cee330ec4f2047f4f44303addf09538ce56b741d58e1d44308184a222197c871ac67869c63783784c59244671e2c1729de0de8aa1aef474f33f51919dba9b))))))
(b 125
(b 162
(b 82
(k 0x78a730f22687c65493ec5063676c34fd21e1da8a2372f514c691a2ea489ec3d1648c445f87a3a9de8fa3697846e7f55465ba38cf346d170e322903234a891ab6a6c6c8bcac95b8e1f09)
(b 86
(k 0x751acf1444910ad4a9a289cf44665ae5)
(b 66
(k 0x4aac410f0d4aadcd13945f1238da767fab4ad90d8d98e9d9c6729feef1de879e27288dbbd5f43e1a1cb39435fe75)
(k 0xfe9519c5f1bc4f10caf1dc358728f4753ba223f96e4aa8c2b23b88a5a72a9277ada8c9223fd0f3bc67244ee5b8950ed0f44e127b))))
(b 153
(b 82
(k 0x2330f3f4ed3c52928b1137531023e752bd551951a9298887a751f2dc9550d494669b09)
(b 154
(k 0x758ec3c27eff43db648c548b3c4ef46432a1f05)
(k 0x4de22fd16eff3ed0f414c645c741fa3d6892284a0a5b8349f2f13fc84a62fd4150f1ddb626d1f0fd849fe8cb6c2b8c6b74aa8c5f03ac26628c9228fa928da3a879e67da0add)))
(b 180
(k 0x665bc743c6127f9ce1fe7ed563aa48fd3ce1a634f48b03788c9e4d91626cf13bcdb3e4ff39cc6a304f84a6a555053fcaabf53b39e5a76a8aa48f39e9f211b77a62633b61a83)
(b 189
(b 82
(k 0x17f053b44f68af9464ff3753115131b026ea630d1be548d28792a15cbf2148d4c43b5b9ba374df43c85254a6cc46f92b1baa91709)
(b 66
(k 0x1053e43fd5a51a5aa6c54b737436dcb1d5553123a9696e988ee358be56c2412af35b88dc24ff525314ecc73cddf0d)
(k 0x3b9370d1056d916878ee7795a7ea1ae51b648b74b70d62e92a4d922458ee0f1aab6c912dcdea3)))
(b 81
(k 0x21a8ebf529464e54140e587b6e6af93b4799b64250f7ca329da5a739da86cbc9107d41a7617c8344d2282bec4560a20d5143d2d376129e9ca20c20cae31a8d494c61aef)
(b 72
(k 0x45cf94f4ed18ce50efaca6b15374319ca82a7aa49c31d1558e845db63a92b555191f6e82de923d43cdd08d97e9a6ea5a3ad548b2550709)
(k 0xef544954ed0d3741496ebbcf384a0a7e8dd5c4ef4ed177fa0c46dfa6f88d9ff0d4ccdb44d0f779da7884ec6d052dcff284917d813a8354d13779fa99c243fc1420d465bbfe6a5d)))))))
(b 121
(b 83
(b 180
(k 0x9d9163594ef526c278d63f916a31e6859fe2931d3d5fa96a1a7398c555fa86a12769f24edea83)
(k 0x3ccfb42d234ece71ea067493cce7358b64da44fd1597da5e8ba4671a327ca7612d93c24ff4353b39cfd7aa0c3ee1238d3747c3cc2dfa8ca2e79a46db))
(b 115
(k 0x831ea4d8b63ba44fd1eca119cc122c17dea318de439226e91e3b87a9cb4944516435114cd0542ceb25a88a168bbd506a939c1add6889b631875c250b3f5069d)
(b 95
(b 155
(k 0x1230b)
(k 0x8dbbcfb0eb488ca236f53f4f941cbc1fa556e8f5195161226b1bd460bf11194c60ef8dc2411612fd3e4fb41c7c7d83ad07094443be3f0b2464e38d0b9988fbd488a16631ea5a9f22aa0e3675))
(k 0x24479a361fa7f244eb97954fb414d111b235228587a7fa3e249e62a8da3c9fa8299410b2ea0d46e70c6458f268897bd5220aa8b043168aa83549ce75))))
(b 127
(b 145
(b 167
(k 0x25e41212ff57c6943c43d4641c448ea9228e6272962e3)
(k 0x589f284bfcf1274911c67f9524890948d13445f26ec9c3bcf9489c658a169192a6e9ca1de651d4951e4b17fc6c146f1849fe13adf48d3d475f30f))
(b 153
(k 0x757c86ec263e9d10932a1642a44fb3fcef0917c9fe237093fdde7dac41d4d69d842a8c0c6a3aa936459d46714683889cafd)
(b 157
(k 0x10b4a442eb2769e32d3bc0ea918d87f8c248a0c7542e5b0912f7ea12859271ff1b4ed2287c341534984a327f8ea869ce9d9de4649539e36f5)
(k 0x3a9231b3d4ed162214444c6611246d3aa1efd0369072f7e96248845dea88a0c27ebf97a2e6fa4446d4e86bbd5273bfc2370d4ccea54a12939cefb))))
(b 162
k0
(b 145
(k 0x84bed1723a0f148a0cdd3fcb184889b95f32744445e1248df258c3c22dca31a1e6ec14465fe87a0a1028b18c6f8e88388a12f30a498e129892f4551d3750220e22fd)
(k 0x56d23273fdd658c24f9085c2529465d650c14ed444fd02abbc811d552212632a56e6086ea0d22f3))))))),
(b 125
(b 103
(b 111
(b 154
(b 98
(k 0x829fe31917475155947451dfe8da5e82aa6879744750e3f85e3fcef44c513b906f513b8a9fa20a1e39d0f3f65627f1543dfe1fe79144289dc833f51f1963703)
(k 0x3f61ecf51cf595922144fd314208d248c0e3651d1d3a5297f9a6970794b843e7698c0d053fd167c8beb31038c92e22a82ce5214649146cd62728cc0d06af))
(b 82
(b 126
(k 0x82c34ff24446c6cf90d226af94e5114852d3fcfd2ba8c7fa36959fa97)
(k 0x40c8e788ee7ac34e125689a1e7ea062070d7f8c29503ca7cab1c8d64384f90cf12e88dbc43c9fb0d81cc49585743486d6c962630d3c4ba1ff197a88cc6d134ecff0ba959ff3118606a3))
(b 148
(k 0x21afd41422b2d444c635a3a4595eff0e2222f744d3b255fe489a6a3)
(k 0x8aa62631397aa627b8bab725c2dd227f92e7bb3c56d137a9de4e5eea310d14c8a92a7ba62775b810f039694d563583bbf4911ee3b922928d72b1441467e8992a3bd0f38c6d46f1))))
(b 108
(b 154
(k 0xf9046be59e3692645a4287cecef2066da0a7c9fa509157f9d41adf27e87cc3cfd43515979de99)
(k 0xef2c648932cf1954d10d3b83bbbd1d3e50314c8d1648b27c753c8dd4943b91a9ca430d265193e59e9b))
(b 120
(b 154
(k 0x1353e42ea268dbf4e73bca6c150f1fe8dbd42351e0690f3f4a91b48698c723248d18dcf232361ff1b43d3b3f4514151f3a99273873cad234151b03)
(b 189
(k 0x6b0f5495034fa62848da8321ca918c7714d848838ca6c23f039681e50639a69eaf104abc612988ef3d4f1a68358c6f14c43bd4d4d9514a507091c88da12ef3d6430d)
(b 196
(k 0x41b4c435fe7b9de78a1e5d11b78a3a4ecff86896c650921e7ec350703)
(k 0x40c726d8c6909ee7a8bf0d2063bbc434d3f2e9e2232837a9361fe7581a5440d1ea68b231ab64d812e8e8f243034249b3d61a10331995e2a3))))
(b 110
(b 82
(k 0x132988e48d24c5d1b477206a482a30977922698e4f53b9467ca1c7f91a3f51b1faff36cf94ca0648a54439de818c649815ca255244674687e97d053e532cf)
(b 94
(k 0x11a630634985798c7f4ca54d328c103868e4ee469f251a3a87)
(k 0x679b68d254d3084b6d39778ef4e5ea7e9ee8704c98c754c4be0636d92a8d0aa98c4386a1ceef124c234ee0ed0d10c8d0cd3d4388d519ee212c945526e1)))
(k 0x3c8ce47a84972bc10e9b91cec438775192e3595e49c6cab12624c8718ca34d80ee69499326539d2372956ff)))))
(b 111
k0
(b 88
k0
(b 97
(k 0xb1067a7af33fd363e5cab33dcf134ce13eca92ac4d9f221a82a34d3789ee7f848c838b9d28d0ff2fa645199efb3ddc2b7)
(k 0x4348d10d428ca54831a348745c9f1e67c9fe7ea64934aadce52743c872be4546328bbcccf429fa21af7424fd3e53ab308786946599ee3a9ca0999193eb37192ab1)))))
(b 123
(b 100
(b 101
(b 161
(k 0x1d5113bc3ac34e53ecaf0ef22d191dd467a886a13353d486c4506b910d98a3208726c7aa3474833d4eb8495eb7)
(b 173
(k 0x25afb2e94c83084a4e4a41a1c465f69687fc94f184916212b7535293c5d6a3232e5)
(b 185
(k 0x3d5153eca6759749320c12d49ac4a6868e32e506870ff5b92695172719e220e62bc50d7589147cef7da22818a4a5b194a44556331445fea3)
(b 176
(k 0x3aa4c1f6b748ce3299d64997483071a4d628ea1a102eb41a1c3fd6e49a544c5de69a260cab73bdf6205d65095a24eef4950d3ac195de75cfdfea3)
(k 0x58bed2741cf54753140c525f689a4695931131c996f3f4451d7f9a6552bc262877fbb4eb)))))
(b 129
(k 0x244f31153090a7391b3acfd79a04c522c9522242820e0e897ea2a21b1179a26b9)
(b 97
(k 0x414418155da84a0c8b5ca2a248b28f966f307da8cee912143c60a8488aa441c28c9d636968f6cf425f6b1)
(b 89
(k 0x42421e127da6679a0a24b0508c995471b11f8cc25667695e0aa82a36933d4731aced2050958b8cad)
(k 0xb30da20afd7296e326409d4ef12d2a9dd461051d62a553bced67ac48310d7ea3662877954af1d42fa7384a2a88a3a095849cc4f33e1a41adde699)))))
(b 103
(b 129
(k 0x3dd467cc6c434b92dc839f94628c9b1dcb73c4b920e36a93944ec6148d8a78972fd)
(k 0x10d629269b28c8321ce12c441e2a9391297b94839fa40a3630883c65ce08121e96212957fcfc4a9ea51a26828779a54752e0e0a2957f90791c6d52eb))
(k 0x41c3433df6b124caf)))
(b 129
(b 111
(b 100
(b 161
(k 0x1c409599c445d9f9e4a52a47a84b9cc6b869c272844c34f5445074110d77a3270c544650672a22f1099b85fe38a127d8ee07188a0cb73ee328f8833bcfd47d091168ea1b112bd1285)
(b 167
(k 0x38974c22573f4550afb124ad051c3d5a7b93b13444174f7309ce9f90a10aad20c9d72a2444814e1a5d204f55ba529d93e1532e94b0d3d5060759894d3308398a262279)
(b 155
(k 0x17428d0711474f7164e516d839caf5085729fefb)
(k 0x51a2a712548910a21afb44428e126ebd4839f9caa908978a2698a228c9ca3d5f60f32b4fcad13f4551283ab6509fe2c9d41763e9f995531b051c44857793a89915214508ea5690a32aa5ea7fc3cf7))))
(k 0x51b9c2250672a1e0f772c4c857e820d6e870eea323ee554ab4f3))
(b 148
k0
(b 116
(k 0x13a4abc507394ff3ec4461a5091139484bc55222b0b41d11529ee9b)
(b 161
k0
(b 155
k0
(b 103
(b 101
(k 0x1e3073b4f93d41ea8f26cc69529c0d31b47a8c1967e97a168f9f2e5)
(b 167
(k 0x48c6b10d4d9e21028326d3a8718485036c4c9b20e4a13661224eb868851654ea32564a49985a367fa3e83a3a06d52c2e4607f52984692049d4fe26e5)
(k 0x234690e489a1644cf52648148e3675851bd5070ba4ac8c994c61e9d)))
(k 0x4aaa4b7294fd)))))))
k0)))⟩,
⟨(b 154
(b 94
(b 75
(k 0x2430510d9ab4d0f2cc82902fb11b4ecff8a8fd87a324fcaf2c48d82b8c8f93a9fa5a8d9223c95f030af4b60a25afd3dcff7191f415f612d8cc6cf94143ca4606cf)
(k 0x1034ab1418c9d3d90adb244fb41486881828c68f80ee31956771527f052bd22c92c4ad0fb489fa5691b38cdb2b6064860a8d))
(b 104
(k 0x242475248f22a8d99241a0647ab4478819f6cf2e49543cd640d594191b19)
(b 98
(k 0x18c7b07948912588f641a046f2cc0eafd58c9e2328336cf6082cd4aac9489dcad13141828e472ba44838c87fa5cfd3d5051443fa0d5a3fd1343d0540c40d5a8a9e479a371f0813a93141bf4eeb9)
(k 0x20aa9274fd20c818d246ab4105819ee32236fd47cfb3dc40e37053cd729733c262a929897569fa4e9052849d2b49d8a6911cceeb3))))
(b 148
(b 98
(k 0x2547f9f64e9ee4a837bcda69f2b48511b1bdf62767fc5509415c6889d47e9a67ba0a1d4471ec53484857da46811097da1e889fe0f29f43d0579905445ee07588cec96a0a813ddfab9)
(b 96
(k 0x750ea2e9e63f44da3ae348d1b3dd2a633ecb11c68ea1a7d9cc97a1e67a0a7d9ee0768e5fed32e4fd38d2a83)
(b 110
(k 0x88a128da547b24479a1271a0a7b9d28133cfb28421b1b38dfa829f6106a11cc6326de68d)
(k 0x7bc5511434f31ec3261a3c8fd4450d4252a8333c88a12869fe7b838dfa632127f9d4ad244f74a886d35e67da0a1fa812b5053ec21afd7f9e27b9e6415f6751bd9e9b))))
(b 160
(b 98
(b 111
(k 0x8db3c6b8ca2a9695c20cf59d8ad20cf5176368293b40d0f3f4999fb05409dd11)
(b 123
(b 76
(k 0xf68145c3d47c2a8a22365510cf683096c150946cde2765140a44ad09fb8d3b204cf829fa7988adccf551d194b63675)
(k 0x7520c07b8d95d0635c643a88113c2065b09418c65bbac19e9137a628896e41a6cad))
(k 0x2ea0cab1a46f22e233038d9e687a0a3c9fa449d6559d42dc853b92a0ef193ac9b81a04ad)))
(b 94
(b 126
(k 0x8ba1f030e705454878e74d3ed5d18c3187d97c83605033a91f0d)
(k 0x18c8f83d9dd314259246bcd2d03d9b50639891c348aa1275cb4c679156408f6103628f7311dd06468de2070d455114c55d19771902489a72d1bcc695))
(b 102
(k 0x13181a55053a52d2b54d0952795ab6a2a84c344b4c68f044c45e671a06408c523c792244f5d25b97c730889067a7593d2a83)
(k 0x63254730989b71b4a95a829e69733c3d831a5415a234689e48c347b4f4733b84aa8506b7))))
(b 94
(b 196
(b 171
(k 0x96bad6b0917ba3e7ea5b1b0754a8f2ff0488eb0d7694667a368aa433b222518299d49128ccf968769fa9528d06e3)
(b 167
(k 0xfe95968e64e96267a9a51b8cad0814461a3d8e631836c4496a04b30ff88b3cea0f30908106c3506c9)
(k 0x45c9190a3a923445930d0e3ab88dcf4cf44d2343c813b622f70958884fe5a951aca3425c65999e4895a424ed4b592ff)))
(b 184
(b 126
(k 0xc928c1464bfc3f2048ea2ef907b7191b033dc215224fbec3acf3829fe488a8bce2e4e8f29689fbfcf73cd2d71846cf2f707971bacb181846ceea314d1d1cc833cdf675)
(k 0x27ce7234243e67a8e9ba14cdd8a9e41d5fe7ca9a21b1b5351d375ee9504b5c67b3b884be4fb40a8c38d2a598d24f90236838e3e752dd111e59215e358e51af3))
(b 178
(k 0x1a5ff0334d4d07ba0592a3234484817da267f9fa94c540c9b9c84f2769fe27d117bc8c0728d919664089da052944592f31b675885799fe7b9f6276f340cfd444f72f248ac294beceacf)
(k 0x1f69f424122c93691a3de2a40a4279071d3511419ee8e9f29514d7c9f690b3c09da44de551a5924292a569a629a84ab2a8a7277585032052923d21444eaa3))))
(b 178
(b 76
(b 98
(k 0xbafb1ea7991b2cd377d88381a62699fa7514d3a9ee97a469da067e9a6811152aa3656a0696a0a46d153ce321d4f347d0384a624c47520dfab9)
(k 0x5691e953cc7533c1d5424a85d254eb33cfd40d053ed1ab7014d1b392159e399524eacc262799acf733c59c182ea55233eccfab831ae48b9f73f4ec6d44d3133e2a5451925523276489733136e069f))
(b 88
(k 0x1d69548d030c64195e8d1fa7b9f67988ca0cad918fd4851945606ab0ea4192a6d9221f7193ad46811317e8759db314e4414551948e06799f69f013d927da5a7e9d4635191a07551c0d3ecf)
(b 196
(k 0x4fbccc9234ed1239e8e4eb246a39da7b8ad7e9d65d0867e9d68133c27dda7e9b703)
(k 0x76c0cf75351b3f55b21275a9a425021d6952b53ea304aaad924293e5691b231097591a4493e5ca820a327a12c904f57a349f1098f93eb98cbcc1ef192b4853ad464a93a3f88cc0cfb4f8becf))))
(b 184
(b 82
(b 171
(k 0x13eeb3d48123446e7a8f91b232e42e4f2719d7310793a95a4893a4a91e1d49d2353ecf)
(b 161
(k 0x8555b4cfb1a45d2040f67751a3e4a98a1d7454255e4bb2413d5e5490a8d27c1ea9f219464292eb9)
(k 0x1e5924690b2310f889fe7ca12315ea75a543fd0a7c9ea4081d5eb093dd92325f61f67ad3572a303a8eec91f67b9feb95193e4a91a4790acf)))
(k 0x237034fa9a734b5054542069571a46799026791a649a6dd02c5c7254f99240cf734cfb40881b3c811acfb4b47727ceaa3))
(k 0x11581a3b311f6dd3e43c93e206e927c6f4aa0ccf0e93b9d620b4f3ad025689f94c770ad2989ecf3aceaa3))))))),
(b 82
(b 146
(b 196
(k 0x11b22a4f094b425b59436168ba4ef74642aa2a719ee43a2e5dbcc36d0b8abf4e712f42f06aca822ae5301)
(b 184
(k 0x1af6396a2b0b524e340454e164c97686a2ef341432cd785a0248e2ef7)
(k 0x45c80896d2415e7aa4c04fd42ca4c5596a89ae102fb3cc2bde67eb5ce786ca435ea6828a7838a9a4e7da0aef8688f94f4104cc6dded7a4c24f7)))
(b 132
(b 102
(k 0x6779cf5314b4ed3f4989fb0d274f90a927505778ce868c37e9e709)
(k 0xf34a5111fa79c34f910d779fa798ea43c2441522538a22b8912a62e21282a450e1094c4862a89ea91b50516cea530674c8ea2167554922579a4414752661a7c81d9d4994b6227f))
(b 167
(b 180
(k 0x292ab13e0294a135921c7d33c13d4e3f90f310fe86a3e5a833d64994295e63)
(k 0x86cb54d4d53d3b51506337be4ab21c25abb2ac9e659014550d564c61763fcb59f291dc829025d9866da3e082ca54f2d93c2442d3297a3e719da7ca129189eb8d1f32e522c69d2ed2343a1b31))
(b 153
(b 176
(k 0x3cc2c4a6549d5051a4bb1f677a0aa4a22c30aba695243a667997731)
(k 0x197013850509d31be4773b480a0a20275415967b9f3192024053a578fe548ab30c7527a0a2ecaf31c4413a879e84eca53321d0b06388aee0331))
(b 104
(k 0x3ecea3b8c670b2c0f07b3b8ce539c3411bc8710119cc64394f29012e4ea77d956177074ccf53cd05438ef090ab565961d90e1eb498483ab2cc711)
(k 0x237154b55139cf33e53d525174348090e7ca1b3111b8b93298c2439e5a5da121123abcce7264f92a83851996becf393901424f94b4e78886f1fc658ee7503bc661681a469495cf99ea1505))))))
(b 66
(b 180
(k 0xb573c2cf32ec3de3a7c85dcccf730cf380b8d0546c3d50d8da5a82bc42ca8699a468f9237ba0a6d865a24ab28d0d26d6a2d459264673444cb6d233dd0afd0859b8ca82932868ea3e9eeaf)
(b 124
(k 0xf1464dd3e51d2328fa3a94c1411eaf3751f8c90e176e34bcaf94c041c731809ea1eedd2be3246de30b252caa167da92729ea7c9e2217373c5313de4efd)
(b 145
(k 0xdd3bc6411999b8e53011e2f917680a0685880b74f18d871d060a16489265057e95499a02578af828e34151b42dfa81)
(b 173
(k 0xea94abc96a2a57bc5193e45a5c28a9e272982939f28ebf48aa52a4a32dd)
(k 0xf181c6c3c62afb39d01072abea30b1ba71885b74f348ce32a8f73c47738cce57c7c808919554b8a95e7c8fb5d885cdcf74364e15171954af798455ee34cc421aa9276f285a62f12bd298dbbcfd)))))
(b 102
(b 146
(k 0xf7304a71bc571f6183490be366ba0a20af13ee5a7e9fc8f9f6969ee548f782827b157884c814c5b687133489e63489136d0b4c9fa7b9413c4f7435f6122db1547f204505e2a73de0a67)
(b 98
(k 0x48a24ef1fd0d23c2b8de3fb6c53)
(b 58
(k 0xfb6098455043a9cb2349f6bb2d4438eaa90ce439529d0a72c8f729cd25489a7d83acdc6729d4291)
(b 162
(k 0x89889964895e6f03a8ec868729c438ae5788e2bd96539ec186752449a7b94e67)
(b 170
(k 0xfd464279fb0d2bc874c44c4fe3da6c1fdfa5082cb8c671a58257cf4a0a320cefd16d3d566627c93d285592bd1f54cfd2d62243)
(k 0xcf115b4cb35d492bc7ea2277a0a57d5419e627c91b3ccfd88a0a73cf409ed7444ef3f90e2b8b2284a7164ce224591521a9325095e479d4889326899c870d))))))
(b 78
(b 154
(b 124
(k 0x1fa99ac90f1546c3f55e9eab2a2ca539)
(k 0x13d38cf1143091f6fd213050853aa0a4c9dc2bc4ea8a820ae99085139d6127e8af36cbb3f652a710b8e9e254d2751d1b214a14bd51849fa8711982a1643932949fad7))
(b 58
(b 165
(k 0x284f53f4f1127789c2429fb2d)
(b 75
(k 0x42cf140436cd25a953094144750a948e380a0aed1336b922548b52a52336d0a5093d3c60b2d)
(k 0x9ee32848516c6da362182154e5936ccb4c5da3f880b8cf15dc5c215b60f196b6d52919ea248fd4b4f14060a87)))
(b 98
(k 0x3ec4e2326c77)
(b 162
(k 0x33a9d17244aaa4677a9206785a468ba363b889d4fb045eaaa788aec1dd372d632949e27e9ee3f476cb)
(b 170
(k 0x6db8ca1214ef24438e66829428d9d4fd0af82bec36e66859fa778234f6520ed3d10d17889a4338468d8862a9da262ed415c6076997e9fc8281654e8b88e222528bb8cfb6d9debb)
(k 0xcb85a0b19424fd21c4c90e23679a1d059e9fb11))))))
(b 98
(k 0x4b0db25a227e9fc691649b2442462e3f8ef245c2475097c857c5e226f099166a28ba6213a6f488aa77)
(b 94
(b 84
(b 146
(k 0x1094b54e82896cc5ee689d426b2c3aa022da2a25aa778b6c6da62849e267)
(k 0xcef1284d7214176db72a5a3fa7a88a623332c153311fcea848476a2133399623a8538cf18890c19c611fc9d1c8859c675248850e5520eaa91849d29cb253))
(k 0x35d328b9f67f079ad4a94144e678508cc10596a2227218222b560c34e53e466d73f9d4444fe9487f37509445ae809761ca679246921459139f66732c435ba78909374ef265ae475f21eef165a226f))
(k 0x6742a9c788f1435056ea1c86866829229e91b414916e97636d053f5ca7f11b2762e949f61b731479172d5231e2fb36cfd3f87da74493bd112ecfd10d6b8ce7e9766ec150e53)))))))⟩⟩,
⟨⟨(b 110
(b 101
(b 185
(k 0x8179c4c84b5c950f5789ae235e64a9fe9ec5c24c9570879b5d362054e4491e424eedf1e6899d67f877bccff868eb28d154b53d3cde287296329be5aa464683bc83789c32337d132a9fefb)
(b 161
(k 0x43486a229f9e279455013fc930875f89a499e2bb3ec536266f8ee78a2e43453646bea233151d176b9f709)
(k 0x10f090f98a926af9ea5a92b13049c0e2a29a8145e126fbac7c90e6b89fc55be7486bafd2f84bfc91849aec87154ff8a9befb)))
(b 113
(k 0x22a7f2346f0e37998cfb37ce525440c102ef89c35113fcb6225c67d9ca8708dbbd033f4f2799fe488723dcfd448e57da4c3d9e61f8ba44c3f2150e6f9f6a7)
(b 109
(b 98
(k 0x1073104e770fb3ba1a6f18c7d9fe3186f3ecfd3fcee889d43fcea4c53b4363624286a3b3b53509444637e9ce81)
(k 0x758aa047b0e946d02198c67391a3781f66d37bf5ca35c632346f0799d8c68ba05e69b))
(b 121
(k 0xf303ba8c938da44ff38ceb3ecfd098bac9b44526729f65389321249bace53ed0d43898bf45145c930ee6314e3b906249128708744bed46b1)
(k 0x3c820ceaa30c13ca4c6f18c78a1287588404ea899e5271e64d9130909518e269d8ea9190e22b3b28c8744c6d22e3)))))
(b 109
(b 98
(b 75
(k 0x3ee5ab10816ba2a84bcce7131425c68d9e648531425d6fd0774665a948ae3cd096ba367cbfc1fa6d4da3273a1a29d19799e311)
(k 0x3cc7b3c4990777587737a228481123f9dbf4f339d174081246142bf51b4ca0c0ee813fe365f9ce1dc5729cbf799c64493291))
(b 100
(k 0x773dbf4bb063c6d22659064353126c531de2a6b1960d70d3d4cb1f8cb7d842c44831b473236848ee9110971a2ceaf3)
(b 94
(k 0xf6793cc891bc7f0318ff31176367f9ca129127397e1aebf2348b9bc5d18de691071cb46b7ea3648a227382631118dfa7cb8cfb3c83fc44e31bd09374849dc8b38463205e675)
(k 0x7eca4fb18c1edfa31a027dbcc99))))
(b 113
(b 100
(b 84
(k 0x116d508ac4e1a29a5a215aaef06aa2e264c91271a44cb0e184a220a63d244309646b8aa4c09394c55454449e1a4a93cd1b2243f52d8aa1ac79889322686a4246dc6ef0eb98cb4a14461283)
(b 147
(k 0x3ae5e7da14659f68092284a2293)
(k 0x419269d8fc7b106fb444ff2622623f4084d31d114c9827d875933313c51138c65bece1499ac77889bbcf61fe994547d49922951de0ef898fca1246522056b3bcf18ba763bdf6f3)))
(b 94
(b 124
(k 0x1c687043a0626378877f9f63fcfb3cd26a9)
(b 159
(k 0x7943a4e3731434ff394fb099c54e149a7a6ea028e9ca7da1a379f2a9)
(k 0x1ab312c426ec12c66293119338de74849aa4893ec43438fe113313ece13a6760ff43aa4fd374e322ce988a0c0c6b18d9fe276938993291)))
(k 0x4c4eb3ecf3035bbde27293265822af149a3c951ec890d61217d9ff15394f349b2d1154844dc26b3951150916c1)))
(b 107
(b 153
(b 98
(k 0x1f66163a0c4c5094450e3d884c9511464fb3a8c62628dc25de89)
(b 84
(k 0x3a922934f4cb1093a9111d4ef44cf73e4fb44a3665a6c448e63698e6587ecc511077d34554494248c2506a7)
(k 0xa77ec4448831a443ae62754d902789061d6752854e7dc541c2891dc8f49849c051120c5118ccb1a4fb1bc46e029188ad2ca17e9f6754d9e4224ea47844c7c426463c9d4fb4d996e5)))
(b 121
(b 98
(k 0x35c938d9ba439feef3f4fb02bcec7e379f60f244bf50e83)
(k 0x19ca935a1c1fb23454eb789f61f675729c2930d677a2243833a24a92447b9fa75a02794987db94790e46f4447f9f27dc8cea9b0ce154ea779224089312d15444fd1094092688a0d0ea7))
(k 0x1234329c6114e779971b0ff8aa46146919d41dd26378d28350bec103098d9f67f848e6640cec7ebfc42546659fa7fc6d32eb)))
(b 115
(b 101
(b 161
(k 0x933050928c8b06f28c874182aa4d4e106d724ced22c49c248748c4424d0939536538899be1a70bbc1033f899ba45888a2d26cb)
(k 0x4ac1a542fb444ef245130ee8494674a224b48148d3322ced4452204ca4537317781de5b153b596ff))
(k 0x14efd1fa08729e469102a9654f113ede6a13bccb))
(b 101
(k 0x3cc21de2209f6868a2898c27fa6610949cc50d79bbc1e26b8da1272849c6d0929dfe7688fa234348c538f6319371b79a4412675c6e2a89849a54877f9ca2369321de6cb)
(k 0x63c6cfd3fc12701489ea86bccdf44cfb3ac99))))))),
(b 153
(b 187
(b 176
(k 0xf95643189d2f44b3b8ce3d95f4113aa68ce70946572ac155522b8ca4a95e558f20cf3146c751e53a87)
(k 0x13d2750e1fa2e82a52f90cb5bcb14fe0a1ef413e61e988f31907dd452e879ea7e9c27c8f917d81cc5493854d4395133ce13e5313f68315))
(b 182
(k 0x70cfcfd46d091f270a1214b564ef0345c0fd3b41087a34654e92e3ca1cab4a662ef07fa74b143e326a90ea49e228a9d46ca32acfd7c8a32bdc20dc9927446cc63ca0697254ab0314e8f281a1e633b)
(k 0xa0cce029acc4a09f3173fcf13d49e880ced414d662ac9ca709e30f4e505098c6e027ca1f2910f346627aa52829fe95c247ca1ea08ae4b9f68189fd1e0a05780ac4a92ad2927f0543d9719)))
(b 81
(b 173
(b 192
(k 0x19c972bcab234992a4a322d47095a3a1e6fcac870fd7099715)
(k 0x4ed1b1396ba6681a6b0d405175247ebe44ae660ceab264a9a0895cfcdf40daf092e281aca9e84bc0d33a0a8e7c82aa8d491ec9dabc67265af190a390ecb548af70971385414b94715))
(b 201
(b 179
(k 0x254a34fc5d25c9d45cb1364588aa99)
(b 178
(k 0x3ec87384cf22c770fd4bcc446cce3ba62458b11dcb54bd0463a561a932d7)
(k 0x4b5e22064ccc6031b12d709da949ae7d9ea257297cc4c0a0bd67f1b4ae0216b3f54d2b819e68bc643ee7e7c9b2959e627f1981a2e7087ca823725c772d5fb15)))
(b 159
(b 181
(k 0x212b1365033e5172fcdf0f99895b2762af7)
(k 0xd786bec52e2a99c5d4326279c3d030af4693a588f251898a12b18b817e7e9d22ca325c6a7ca1e2063d0d49882265ac4df43d3222af10a928da28acc5ef1b))
(b 194
(b 165
(k 0x6bb76b70d40d153dd1323280a1aa09ee4662b4b0a0bdcb1788b8bdd538ca9294c6c7b851c0cdf2fcd29b899c0ce7195862a4fb2b)
(k 0x7ac3d0307bcc6067aa1278c4cfd0f5849fa7b84c666f150519426072b08bc3dea7ba621aef1544f7133809af31456071b))
(k 0x5718edac0a07014e4f94d4f14c41eafb8c9e2799da15d310fe03131034a626233137ac3c10f318091981879275f715)))))
(b 162
(b 132
(k 0x46c0f2ff3c4fb9ccb51f5054944c0ef1b33e730d1036ea1e8b9ce7ca267da667985193ab59dc6447e3679a7e5a93a8b9f699a5b09)
(b 164
(k 0xf3a4aaaa0c7d3d464ed0a4ca68a8cbfc18e52a090e3b99f2b1298f99e8c8ee9ea831b0264c32b8fa268ca6a7798f09)
(b 124
(k 0xb4c6c174ab3ec991eeb21324fa082751b9aa66a0b75133ec7731cf34ac2067b9053f8d9e612f3f4acf7265ff591fc648708da74a9214952654945d011d896c3caf3f50119cc729)
(k 0x45d1527e8da7699a1e958c28f9f679c641e54b7988230a024e84ee32611444ee3231c6d2e5598e11b4c9041f184d53cc4b656a4a028692b52612ab338959e7094550f44c2ab2b436131b4ed0f41))))
(b 126
(k 0x434ff3e44c5fe99234c72d425c57959f2828a21f2289e63626a9eb851915c873e5e62627c9e52922dfead1157d8a09f70d0b58cc0d0f3f5290f2f98d8439c315465293e5fe9d)
(b 171
(b 169
(k 0x8abe4d74b53d1157d9ae86a7b191aa96a129e9ae454874ce1b31)
(b 121
(k 0xf93ca8c4563284a74992765193331)
(b 185
(k 0x2d284bc5013e51527e7ba0a5691a7c933190b54b93a4c91a6bcc428b691dd59425e280a2a0a88e47e972e2cb2cad715b418c94d4d53d7c897504f91dc5a9467c93a3f212d71de3ba1e6241)
(k 0xa0c260a2a3195050907331969f24c441132c33ed4b8f91343443d056bc64ed3e5014546b90e95cc67661))))
(b 63
(b 169
(k 0x4ed0d3f50f46d013ec4c677294547cab67ea52079a2a633b8a9a335424849468ca1a5792e56843ca4a31fb3b3ee2b47)
(k 0x16b473f4fb0fd989962b90ea09f31309d7d9327bb1c465f67c92a7ea1e789ef1b))
(b 54
(b 198
(k 0x2b2e51ae2726370c3549414ed25a7ea0a2a2f346e1af10d77988db2df676a1e35dff190ff4ea3656946f9046d3aef4c95a459f26b94709)
(k 0x7bc64f1234435e67d9ee7c9057faa53b21a6e9f284a8c2a8a0c3515799ee25315435fead))
(b 169
(k 0x4ee7e8ba748b1a4872540ae95afa5e4590aad2b6979a29fa664cd0a4a9fa99)
(k 0x1f2829fb2b3ecb521c0b2fb4eb1c5112980a1a7c9fa84a0a424f956821241329beef3e4792c4954dc7d4cc6c0ae43c7dba3f90a3496af3)))))))))⟩,
⟨(b 132
(b 161
(b 110
(k 0x2bc9918ca91ecab3dd1b2da7da0e879ee8d21e8e8eea5)
(k 0x41d148b17e0ef0d48c10b59babd49930d0671cec0834a8ee31dd61a041a546386dd551b6a7a1c73d5b463a286319cab8e89fbd4e3265171f))
(b 179
(k 0x3dc8108fd350ae343535294338a99d44aeee8319e5a578638e916f5)
(k 0x96becf75153f3fc3d4ea9f9c67b98c0835ccb5397aa4652a0e9f84ad072d3ddfee7083acada72a5a0bab953df64a9fe73891c35453953d42ce3295ee16d41ced2d47c8fab245a54a52ddeb1b)))
(b 204
(b 170
(b 68
(k 0x3d575654a518c9987e759ea5594aa396e10a57adcad3acc76d13328692d59ee3ece339d0f3acf315af7b188abdd339f89ed4d154fd4913f71b3aa9cce375913f8995eb7aea6f913999b71d)
(b 76
(k 0x419e4db10cad2dc3d8665693b419eeb29b65babc9daeaa4aaa1073b524db2deb31b)
(k 0x2e4912b471b6d575948d95acf6051d11b419565b8f557820676831acdb09fccdb656a925b8bb2bd1b2e5063bac89b1ee3a2bcad46cb71e59ea7)))
(b 179
(k 0x2a29ea2a5b9bef308daa6668ce6cb8ccf8fbdceb056abf028aacab19333dca15ba36066e05167b9873f2db1b4563ef5)
(b 161
(k 0xa744ca9a6a47d3d6797a152538a94a94b1f7185ccfc419161076d25513338af54cef75455eb073dc4cd6e8d93fa4891afc3ae7e7530d1b14edf3de7604adce7f8146c2bd9e3191653d463f0d)
(k 0xbb33bec11f86e05274acfb7aaa27bb9cf110d8f88fc35497d88fcfc6333cfb435eb1b))))
(b 100
(b 228
(b 162
(k 0x27f070afaaa6b0f2ecf110b8d90a939ff751722be1e459ca41a3667cb44188da0c4f43cbb15caf4fc2747eb215f0f46d9f15)
(k 0x8d946fb43cf114c79a2ae5029c1de71d3fc43d064552f214812edf6758e7455fe8399f2d))
(b 216
(b 170
(k 0x14e769695e5716c40aac9b11f8e96e6784299c792ecaf1d9ec7983da8547b19366191f4cc9b96841b8d7667e051b)
(k 0xe785a366fa2af70e796a3641a665dbec0a6e74565aa8a368ebfc5251f5463a2a33b2e5292be1ab6a2af30a14561e619ce79aea2ae3cac69fbcc3de3e5bc3cf12ed2dc0a36f5))
(b 192
(k 0x8ebcc558f7013fd1543c524e33ee3a7fd45451fe7aa1e899c67296d27ea4c74c351535435e614271a8f6d33e0381)
(k 0x79c752d406aa1c71db0b221c71da8a9aa29e28d91f39d0f3d447e3ac0a5e9fc04f146c4359ea28abbce3b511ea789eea399e8dcb74257))))
(b 92
(b 228
(b 194
(k 0x95bfa1683bd4b536ce54540c683ac96a6d99eff1598abec5662a87a3a9d88d2e48529616f7)
(k 0x18d5e8dbd4e5106799fe7b85cad4e505cbfde687a3666a0deb3b3ec14b1d4d4cf799ce395151fdf675871cfd63564cd4cd2746cacc55757ac7c33dfe8ea0e7d9cadb))
(b 212
(k 0x23e319c74543742106f33ed9e1e663394db8e95c23f2386a5a8e82ba0d1d13b86a16637b83dcaf2d474db7dd641e71d72906769ff29)
(k 0x2584a99cdb03b61cb4c60128ccf2f4ed067cb4e543742809ea2aebae84ed8e83d55a630af9dc051d1ea999d67da2b2d3b6b25707b7a8969da7b8e8358cd9e72896bd50d3951729)))
(k 0x3b54b073dcfb3fc25a6b4f4e585d650d1fe8ea0e7da167288ebcce73c4fb1070d394edac8fc2b5da8da1a759ce435f67290d14aad5944f50d8fa0de646d0f37c2a646518e746d0f52c2dee57))))),
(b 126
(b 202
(k 0xfc8706722de65da1e7e8675bab44d31c79254b526c0aee742842c3de20b6572e4331d50f46de61247f25dfaa5)
(b 178
(k 0x99b9c7ac6d134e52711f6690ab3a82a485dce5335053f898a8ccde2f31555392e505325d936528ad294b52eed20f2a72b497296a2fd)
(k 0x45ab47f99a8990a779ee3342d5eea9bf51598a332d5246688539ccda4a4e5da3687a5a7e82153f79a1eb93345694efdaaa2a27efd27f455a48dc55e2f5)))
(b 86
(b 202
(k 0x8f99c972bc4d0992a4f93a8d64b97e408ce3f07be05c26f0b943ce746d33544fd3e63e2e58e3caac0ea8d1f9321ce6717c428fd56d7)
(b 178
(k 0x5a662a0bccf147c2aed26752551266c6a3ea89e276a6a9729c5074a1578db493769497a89da96a92fd)
(k 0x156857b9fe7cd140cd70bde3e7c9da1e7073e4fd3c66abd0a7879fa8ca725d418d0a379af454e4fda4bd47fb3a8c9ee7e8b93f4559fa76b5e627a933302a7aa29aa0efd4c5e32d)))
(b 196
(b 170
(b 84
(k 0x66dd43f14ab903aa9476e3)
(b 66
(k 0xa9c28fc5287eb48ab57c42a949526c8acceb2718992ad3338ccd26eea6716a23eb94cc85ac87e7183f41e3f8ec1f38eea97)
(k 0x1e5724f07ce10a53c99a0a599ae495baa7a6399cb72f497097549566391a266b944d5f0797ea66e35396e3f)))
(b 194
(k 0x39d0b0b4f4cd042a56e77fb5d1312b8aa1ef1099429464d96e5293f5390e4b855946d72949729ea6fd)
(k 0xfd4cc3f6aa8a97a43df4f13b44e5fe0796b8cf755a50b4a5e6042b5de775769811563190e5392f755f5417ec3435c7e559767e8ce0cf1f25c87294e735c5d4a57b9ff1b12e52bf4773d)))
(b 66
(b 206
(k 0x1f23395f1f4551b3fd2d3c471a6e899138da3e48d274548739e927b88dc3d2d4cd3f455e2f5)
(b 178
(k 0x12d85b9ccd2ed2715593a32a0a722a29715cab19d55067428f257dd63e5dbcccaa02a8a5ab48a8d5cf551d1f4ac9bbaa931b11b30c854c9363a95e528a52d52efd)
(b 170
(k 0xc297257bd49bcccdf1fa71a6e8f8ce16af547c8d19ce39fd55150c6bde4e8fa2a4ca6623e8d254a58dd24292ff99a5a85a3ee1)
(k 0x31afd1aeb488dd55192bc1f25d2b3c6ea3f4f125e2af53847ea327b9c226efd4fd154cde32d))))
(b 206
(b 56
(k 0x615555243863e51a92f3454d73b4f90b98fa265798e27f1f44d1b6b852abcf92e4a7a499af50295ef1b455eaf1)
(k 0x57aa5ef1f3e4ed10a7bcb4f1054bb4671e51bbf92e66a2e3e44945ceda488daab0f78bd41e4a57ca5a57a3621ea57b837a94ad214923de2e1731f3c4f70fd2f3d))
(b 56
(b 170
(k 0x2644351a42a66719ee61a9c6f52423e95668855394a61aacbd25ae10f74feea42ad2ce84cdc7834ef0a9693b47ca58696e14b131fae3334a923e3c9fa85aa9c257)
(k 0x57bfacb1b8ca1e76956f52f47e8b4c6c7fcfd2b7ad55493858d07ea15fe3fcf58ca26708f746d474553378cb4265fa4a9527388d294958d84dbf4a514b1b39c92264a929cb9294953e9570d))
(b 170
(k 0x7f1724a90a5253d7b99cc32f47511f1aa7a7088527f3d9985cc653d718fc4aa3e0b9bcc28a3cfd1b2948d9ef754b4df8c844e7f4746c8db8eaa23eb9264ad2543f5c63c90a99a967a57)
(k 0x2eaa7264a52a4f111b789ef2d385492f438e1e8d9fb3d0851f887a5aa53797a490957a8f13d43f5553d3c83c65a531d4955554a97))))))))⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem worker3 : ((((ClosedState 279 (0x10000000c0004300010000000000000000000000000000, 0x400000001ff8000000000000400000000000000000000) ∧
ClosedState 279 (0xc8004100000000000000000000000000000000, 0x1ffa2a00b0000000000000000000000000000)) ∧
(ClosedState 279 (0xc0004180040000000000000000000000000000, 0x1ff8000019000000000000000000000000000) ∧
ClosedState 279 (0xc0006100018000000000000000000000000000, 0x1ff8220000000000000000000000000000000))) ∧
((ClosedState 279 (0xc0004120010040000000000000000000000000, 0x1000000001ff8200008008000000000000000000000000) ∧
ClosedState 279 (0xc8004100080000000000000000000000000000, 0x3ffa2a0030000000000000000000000000000)) ∧
(ClosedState 279 (0xc0004180001000000000000000000000000000, 0x1ff8010018000000000000000000000000000) ∧
ClosedState 279 (0xc0004300010000000000000000000000000000, 0x10011100100001ff8000000000000000000000000000000000)))) ∧
(((ClosedState 279 (0xc8004110020000000000000000000000000000, 0x1ffa080010000000000000000000000000000) ∧
ClosedState 279 (0xc0004100010000000000000000000000000000, 0x1ff8240049048200200000000000000000000)) ∧
(ClosedState 279 (0xc8004300000000000000000000000000000000, 0x1ffa0a0030000000000000000000000000000) ∧
ClosedState 279 (0xc0005102000000400000000000000000000000, 0x409ff8080010010000000000000000000000000))) ∧
((ClosedState 279 (0xc00041a0008000000000000000000000000000, 0x20001ffa000010000000000000000000000000000) ∧
ClosedState 279 (0xc2005100080000000000000000000000000000, 0x9ff8082010000000000000000000000000000)) ∧
(ClosedState 279 (0xc0006180008000000000000000000000000000, 0x20001ff8000010000000000000000000000000000) ∧
ClosedState 279 (0xc0004190001000000000000000000000000000, 0x1ff8000018000000000000000000000000000))))) :=
⟨⟨⟨⟨(b 202
(b 114
(b 86
(k 0x8ef541cbf334f719c3a8ce7bb9c284ba249524c90a7c9342d5e69fa362d4a14cd1325dfb3511a7a9ce5aa66838f72b4b528513265f22b4a1225fa2a4ad44c95265e71f)
(k 0x1225495e4b9424ac7d3523e55a7e8d9faa2a6219d31584af43a6a19c752152e3b08f8d68719d5e0ed2e5a8fecf))
(b 58
(b 86
(k 0x3f5431d08d8f89a639023f3e4508ea46b5d2d2c28e98e3c885c750f3e55260936870fa6399a6b8f2ab)
(b 102
(k 0xc16dc04b75151d4c410b133096e6c8236955c984a13c97623e98a5481235454759a67)
(k 0x3ab3c286022370139c50bf50f67a94ad35c48a8a1e49511b809ce405fa87a95514559e98a1c970ce9687e1faa54c48d2fcbb2550e14afd2ec67678de9b)))
(b 162
(b 86
(b 132
(k 0x39ca9244af1d495137879ce79a643de36ad)
(k 0x55a54b5524608662a4ad17c794392e33891c3cf93f4f326d845095a5c8de4c846a64ad3f8b52b4998785d264674a8604faae91cf95146755c7c2454254956c7))
(b 92
k0
(b 102
(k 0xc104c1e476219bc470b7549724294a238592180e7f0951d82617a2e3e8529fc7d2541360a8a67)
(k 0x46cfd5299a4897656952332bc2484e578262eb7f4e5811f63a236996099e87033d15425a95a549ac95))))
(b 170
(b 126
(k 0x2946b204b7075508d64a9fc8d08c0eafd3f95e11a6c87)
(k 0x2e4f2672dc6b0fc9b25c26f121987e12a1999cc704c87558464b96f31048886a94394a1192e0865090a1f82633a1c231ad360a51d9fc570a53f91a4a90c1322556c1))
(k 0x579fa6d11a5c8da4a90a234b921c851ce9533aac39cc77b9fe549fa10b0b3f50e4aa6c7ba6e859ce2adf27e8ad4dc7d39d0e8b)))))
(b 214
(b 162
(b 66
(b 75
(k 0xa9294264f2951377192a5ca92a326e970b51adae3392eaf)
(b 103
(k 0x9fbcd2b2a46542cd93f4799fa9f8d98da4f13)
(k 0xb92aca9255370fd8985aa14e72fc87a94924a87f28c97146fd12eaf2f84aa8d372948725d86146b930ca944caf226a50d73f90e4b95e958d96430c9a4690e5783caac7f4a92e67)))
(b 70
(k 0x911fc1daa4992d4ad0b54297243abc4c9027e96a5ca8c4067e96842ae48115cf1a290e09c28d023a9325730cb921cbb8492d46caf1e4fd67a9c97)
(b 98
(k 0xd7848166f11c424a65f29c97)
(b 102
(k 0x954495c7d304850536688660a1cad29c2e63e61942158765690a529fc4a8863c8fa42a8a8e9823f94e2550104c50ade7e886852f4763048539cf13f4bb11380b34a667)
(k 0x1fca1254752d43f90a3c9faa72b41523b246124b8ce3faf4af)))))
(b 170
(b 167
(b 181
(k 0x993197a37afcb90493196e568875da944c692a9a3e5aa7e85)
(k 0x6dcc421cffa4a769f86b2166e8fa6452636799fe4ba3ecd29c53a926d95a528bf2e4991d4a536ca13066e8fd4c9790a9f93627e852951b9b91b8f825cfe3a95a5598e62b5))
(k 0x7fcbd1b236cd36c59c632ad3f79c4cd94dca10af73873cc53729d722c7314ae5e26a97a6284bce270b2c6ac8f316b3f2b31b29d7209faaeb2f357a1210a37aac9726c525e6636688be94f989c7ce3))
(b 114
(k 0xe34a5070e38496a89a52f33fce73b4f1186879da08556ad5e673c2c1b5424283199d32899725a88996a634255afd)
(b 98
(b 167
(k 0x28e57bf937091f42b8fe408ea3ec7497059558815f4d62192e4d87e2fcc4269b613f26706429647538cad36c4b5691d66e9b8eb1a17d315244d36d1326eba63)
(k 0x1bdb62f94e4aa270927e7184ab5c7918dce6fbfc3ca128e8c6f906b9ac5f38c4e8dab24d8de8995e2165f35c9b8e81acb98fa6a98df6121aeb546c9544caf424c6f3))
(b 186
(b 66
(k 0x156f939d0b0b55ca92899be5251385bcc19d4a4695a226a5439412148d22556578b519cad17c891d4db4b8b4a7ea9cdd5d39d36fd)
(k 0x10a6d2542863e6794a7f2bc2f8a589942549b64aa1c4263e214a51d5fa7392a9b085b9dfe42cab2a671a7e9b7992e7c853a94b72ac8d2d45aaa69b25dfa53))
(k 0xdf0939d0b3b416a85a99424692efd1073fdae1b6afd4c1b68526c75a9ad507235fa63))))))
(b 94
(b 170
(b 196
(k 0x7f33c8738c3f075beb220ceabac96a21487254cd11333556672d6ea430e36099e2333ac8b0aae84299c75254972d4b7ac87538ccd21c5d9564a99eea63)
(k 0x4d46306344ec31d26e6f9ee8992285a3f5912d5d5415a63ab28e32ad1f0fd2951ca733eb319304fd))
(b 186
(b 196
(k 0x3ce16d73bd0738c122d779a1e4fd1b35e2a73a1696bdced0852266e7b97eae99a5a94ea98631b53f33ca73a96efd)
(k 0x1fed74b4a318c7fa129ba5a76857c54ed4b5ef6142c37cd718dee42d333b53f03aabc917b94f5179c64fd))
(b 194
(k 0x10b4250744ce73b4769ff193f44cdfe84a0e8594276844ca6f754dfb311438aa26a8a8e8384aa6e878eaac9b24894ec0c2666768afccd133dca77ea36f1)
(k 0x18c138205ef393f45f13ebb314d50958519))))
(b 70
(b 170
(k 0x185604227656788505790a634b89e9987e3384e08d1195d4e50e152dacc648730509085509823f99eac85ccfc8753837df4bb4ed5918d5f4908dae48533d2e5250e1187e08d608fd4f31)
(b 162
(b 160
(k 0x515153dd2d2ec9fa8291bf48fa3247e8a8aa5b1b08faa52e4395e6791684884a3487264cf22d4f0f)
(k 0x8998c3de5a53d64e335c0ed4e3cd6539cfd459464388729cd72be8a14e535f4af10e53aee1349))
(b 194
(k 0x21229a9c4c5ce6fa2af744ced09729eb21fbf429d1584a361726329dfaf1)
(k 0x1ef4507f312bd5122cfd585490ff5388fd65ee1e745a49f27e87ed65393dcd798d742faf343d0b7b9fe849f25662a7e9491fc6723e238c67ca9233a2c43dc2afaeaf4ed))))
(b 58
(b 238
(b 170
(k 0x5c8ae26285319427f10a16a859897e6691a9703ba4a521fa1c6f)
(k 0x159455455c51915c0cf1fa28fe4ba2a7eaf4f13b41530f9f9fa89a1219ef745489a3f458d818cfeb292f598c842a1c7f08ca70c75935e92f5))
(b 250
(b 160
(k 0x8dd76829b9fa84a2af50f5879fa0a745c24fd99a0f2d)
(b 208
(b 125
(k 0x56aea8b254a15f5655155d405151bcbd031c051d33aac3f63aa3)
(k 0x80a94a70a75c840556f33c9474328442946459fa5d842a9ca32ad15304f3331015c9fa5197a379ae55ad422c873a9ae3d51d454ed404c13f884bd54ea9))
(b 196
(k 0x2850137c694cc80a3685a1e969ce27ef34ad8399a1276ae5151158e8999fe025eb8c9683199c878097a84a2a51b341e73f46d158ea5a77a1276b5c235564b94e5185935ca722cc11d56afd)
(b 167
k0
(b 184
(k 0x4dd3f5070695a67757ad654513f7c9ce99a028797676c752d1013facaa292e51863969160f779d44e749d012ec1eeb94aaa297cfd2d3b63a85)
(k 0x7fa15452f515575011ff2d50443d1546d2b8e97a76a024565af7))))))
(b 196
(b 194
(k 0xcd3dcff284e7404ed1daada17131073fd16d707f528a54b90e53916fd)
(k 0x25c2eaf78da7ec0a1e1fccf8a9da5d4ed4fd49097ac94f5d21d53455fb1d59414a7f0e33f4fe5a99a630b9214fd33aaeea8aafb01))
(b 208
(k 0x214cf33a2aae9aebeaca3794e35c849fa429cf752ad16f50609e6ea8499a509c68a9fabe8df0115d319093d45694efd46ce742d171d)
(k 0x266f33b4f707fccd172d4a4bd4042aeb2b283d4c759969c66b97a80893a67755644ceeb615c50b07bb5d163f99a4bd463b19454fd)))))
(b 46
(b 238
(b 114
(k 0x2b26f26236922428ce7e9e257a1c10a67578ea50a5c142671d63e3e4fd3c66a8b)
(k 0xab19c6f10d1925c46e1e95a66849fa1fd418c95a1564a99c874269263057a1e9225456512a52b4af054cc6ea8711f5ca66679c20b57e964891e49519c3f9895e9731c048b))
(b 114
(k 0xb9214ad458de672a4633c4af15c4ce6a67a8a579e296a62870ea989e219c753c63e7a9fa97)
(b 66
(b 92
(k 0x266b94751b38d2d45410a595abf417341216029695f190f73f65aae92af1)
(k 0x8d9e5727399d2a44aac2255a12a719e4853c4a4bf54a14afd30d2d3344abc4d72b532549fc0af54c04e3216927aa5a3d5e287))
(k 0x1fa8521cc10a71beb223741465612ea84d25164bbd4cf))))
(k 0x15647059989fc6f3e43f15c28a633f94698a6a578ce19d353e4fd2635d3c4ed45af4a70f1558ce678141aed65e27f2bcc6f507eb05132e49508960a94ad2bcc701))))))),
(b 119
(b 145
(b 97
(b 173
(k 0x874d9623b8d56094ec524c4f53654849c95aa869060d28352d093955a53a7c4d80866941a7c1ca6d5a14d4e87890a523bc953d60a9486a327caf426df26aa825054eab)
(b 165
(k 0x3054a4f957376ac251f474e54043f50a55acf0d3e4f7153ac962529527b97b19)
(k 0x7786d8d214f92e05d54e1b313e57a4d96253a242e902094a6cba34906ad3553e13d7ca6d565eaa410956c34ab444c129de64f4a7464bd7c8aec448313155c354b2f5ef23)))
(b 167
(b 85
(k 0xbd0635e842c8372cc4396c7214453ead11527d4a8889e2c91649a9c9b32c4859623a2280a625392eb3)
(b 77
(b 103
(k 0x13d4352542ca3a7f111478694f2911b53a2a9293743)
(k 0x111294931aaab4ac81314cf22c972750d2cc598ab214fb164772cd4a8686598c932cc27b0b829f69d9ee86a7d629b0934f93a5986ac45154a50522a84cad1d4354aa7))
(k 0x88aad31394b31dc3952126e0aad)))
(b 188
(b 103
(k 0x91a030942d050a73c83ca0d294553e62966f924645a865490d123869069f3049b202b33ca96f7)
(b 100
(k 0x23684952ef22440636f94140b6a55453b33cf2548d2f7029a94f25496634912fb)
(k 0x82a7cc108129562499664493acb0933c9521f6c11dc2eaa5011354a409126299e0fb3aa447ca1282a1a79225669b)))
(b 90
(b 100
(k 0x691e459a243fcfb414f23495a76952878651e43caae134b)
(k 0x1fe82b95234450b1064b9f682a92438ee94a6284982d50911267a0ab92b04774641de7ab33c8ab30471424871dd5244a6c27e7a1ee793ec8b55912cb))
(k 0x4dacc29df285a2a86840a0cb384ab442469559123c85392ccf2cc91204395682adfecb156404f93c8929b1a4890b33c93e52a1e408d255ab67a85)))))
(b 97
(b 165
(b 148
(b 173
(k 0x1571956d0d1195c97a8fa566a8fe55a0c4b6ca80bdc29af97eab26ba528fa972523255a821573b86a5660a02a7)
(k 0x29c86855c6e0296829aaca34b4bd8499e910a6c96128092d465ee868ab53a7c27d1f80855c6cfd1732d4e61a14934a4abd2ad1b2c4a326ca72a61283))
(b 100
(b 173
(k 0x12511b95a2a67c854921b29404a5a56aaa928695636953091095c94755d1535d292ac4995652d2e3719)
(b 96
(k 0x2af0d52d1b3e50110d95a6f09079bd6a29582765da9933578dc64455aa8c9f28081ccba49c66360e65d2944b24ca92661349)
(k 0xd5465294ac24d92528ba4390a9126419e2a8087b932958962cae6371f)))
(k 0x4fc550525ce520a4bc64831dc968a49bd29608eea8c244990e4b894934e5264a94f956424b921c972ad0721)))
(b 157
(b 100
(k 0x36a44cf1ec8735cc532499041bd50b405571f1214a5ea8593243c7aa76859234ca5757308998d9129f23285a42126c194a1aa0a6b05)
(b 82
(k 0x131425211ae85a422430543d0b4488ca44a4cc50b29249c86364eab44257a55a1e80a0a2365d48c894844d4f8b143444a77056793ae1)
(k 0x4fc94494c21ca026293a9b1097f9ea13ef549549268e24843b1360ad50a35684fc0523454a317b05a4a1e8685ec14a327e4ae1)))
(b 161
(b 173
(k 0x23a92a1a8ca9cbd26d3d0995c982129baae54b3050953934ad07baf5c26a975539ae89)
(b 85
(k 0xc299538929d9236310d4acf78faf4a923e1d8be7b93542c1d47ca954d06ad)
(b 101
(k 0x15b4b84c8c8494e7bcbc107575255a889ae8fc6c39)
(b 93
(k 0x4254954cd711b6aa5e9188dcad23464e153c4453afe9b872222d517c7726d2f0e13549a978ee1ca9ec71f020e5f09308d63fa3ead)
(k 0x84a4556e11224fa9c114c12f6ae54e365921297922389ee85ab449)))))
(k 0x29c9115353a7c25ee54d97a0bed71dc8349897b94654fab403956c6cfeb395692a1f05))))
(b 101
(b 100
(b 169
(b 132
(k 0x4151113186a3a88c6c729ba8e94715125524a349820e6aad6e9c215aa386a3b09)
(k 0x2cc146361d4c90e4fb32912388f29326427c3384a32418b388b7444529828f211549cc4f5444e17788a994f51653e237053d44ca2b1140d06b9))
(b 161
(k 0x4244948384a4c55262dd22c22c9f329120966524c8941ae48ca1ad7)
(k 0x46c2cd228ca3e5962d0b11f5ca16829228950c858c21d4e21a50b27c6124c910ad6493e2c93660c6e42455013bc833d4996e828e0a8f9c298a93093b48dc35aeeb)))
(b 103
(b 169
(k 0x4fa6c830ee6aa32a48e22f858e629f424e925dca934343bb74e10204e26542c3946d2f4da921271940d11435062af0f4152f0289943949966195031b42dcad7)
(k 0x414910ee4192626a7780c6cf540c26e4b0b0ee2229f41a1a7092e76bcce5))
(k 0x96912a49ba84bec3de22389da84bcc2e49124c753765a1eeb988bfc24d3616cab17c7719471165730504f9d66eaae428887daac8725c9f4987fa12a0bccf540d05059828ee8aa8243bed7283)))
(b 157
(b 89
(b 100
(b 132
(k 0x14d374ed09356a922b4dd264832ae4a4f9c30904c947095993a8d8591b5570d)
(k 0x8dc044ee031940cf53ec2da2755962328a241a530921a55a12499ea8084c9dd3e42c842ae1a92a16819ea8088daae32174ad27d2b26612dd))
(k 0x10990a9274aacbd1dc0c7194988b599823b9626eb2ca3384d70d74c96649877274611564993b571964dc6ce21af032cc9392849a06d72f506ad))
(b 100
(k 0x10b1853341425c833b9eb1b13186a82419ea1e51b8c8164c2a4aae12dd13e8295a768ff4149f3cc6133e1ad7)
(k 0x8dc849328cc12f4909667a98242d1555b2cd70d786a4a4990624a9b32d498594920d2b184f540e42ad)))
(b 100
(b 167
(k 0x16ceead32ca495a92936869c311)
(b 132
(k 0x2631b474ed172769570d414e11311e95709)
(k 0x2ac1355693144691dc832242a8b61ab1b3d444a5cce4fa0a76a1221a6a99c551c47738443e57093b506b9088a0d51464ad1f4f53388fcc5412ac5263e9ac4636dd)))
(k 0x1110839784dcbc7d88aac8921c971dcc12f43d4c2608fa3b92e44936598712149b1f4fd55b2c1c5366a817e1693375564b9491dc7f3e46e8ee499848941ab4d7))))))
(b 145
k0
(b 101
(b 169
(b 100
(b 185
(k 0xb149ab5053bc6b95a579629b44477a9650a265b8ef6ba2257c544a662c1)
(k 0x173050896ba5e5b9f245a0a56cfd3316e8aa0aaf25e589015951111d70bbe66262ef595254a4ad4bd119f89ac652548d294fe0b09))
(b 103
(k 0x25e652c488862459ca89889a26124555f050975c9063a8ca89888a2a43a1862a6cb920d0d97cfc24dc24392e5896652ca1564b92bcd744e2a6084096ed7284932bcc12c5371b)
(k 0x3dc833cd1113541a364d909889e63a5132cd1182b54e53bcb723c95)))
(b 161
(b 100
(k 0x60a44ef12356a228f96e165132b4c148889c35df0915a599ae60bb44357248a2c30513488ea41a0a77892c15725523e8ca2222cb720e1aaf)
(k 0x3ac8cfb5ec7d11119434ee709825994346d2f1a4ca29683385722371923ce126d2f44d22ad12370a927d8af0835e9671f2b6122850982851a0c48a1256acc9726e22d5))
(b 165
(k 0x1051c41dd7a2f52e4395e912cc0b32c91289c24af489232451f304b78da9c10709a5a3e0a74b69709119a4a267bc6d2248cd5119839634b3dd1f49e0aa1)
(k 0x15a40a2682d2c20f4b1560aa1020d2e0a8fa4621a539366920f233855a5b84350689c241861a8a9eaa741501255df1b))))
(b 97
(b 161
(b 89
(k 0x2923924ca70a21cc14754ec790723aa3615784b8583230c15388fe1dc2fb)
(k 0x86972e108591a1a53a027da263ec7c91a2660c440835c986ae3a8959aa7dae4aa9398305059c6e9a3e97214b5e973571f4ff3f455d7b2330a26ad))
(b 173
(k 0x14b083a5a769089a277194254e8bac4243255c8ee919ca0cf8c9fa84ac4c1244af2cd4efb)
(k 0x4edfe90a0292a2e89a6e53ac410970a42428f2837e91b3540de777088c9de766ea0d628f90929cd54dc2f61253884b858259c9c24cb38c83baf4b36a936609274b53b2c55722caf47dc31b48bed11)))
(b 93
(b 161
(b 100
(k 0x8d9fae12bc1d61b091093990731033cadde7fa5e7e88da232b44ccb465052a8889de3942ae4899ea15491499fac1)
(k 0x84a0cb9414910ab4a8e24d906899f622af909eaacf54a90698c456ecb049a446512475028da48cb73fcaf08334ae4ef304c2ad))
(k 0x15e4083895aef32cff8dac52b29c85))
k0)))))⟩,
⟨(b 148
(b 133
(b 176
(b 102
(k 0x47cfb48d1140cef1de2f912478ae5bbc414b1b4890a61962e3)
(b 82
(k 0xe50abb264952dc24636879e661a942372345df2a58ea76a5e80a5a748a5ac47537d2f48df6a1)
(k 0x594873b9164c8589ad652ed033bd3e5b16222e9137d425a9de529f619afb3cd134bcef38d3e6f03ad5d3e969df29)))
(b 170
(b 76
(k 0x1bc973ad0f30c95122a5524b50935892a23e3f505173a4fb50a0c8d96243d4ab7)
(k 0x3a51f3d0b51da5c632dc4450a5b942ab08db8d2f37d1f42c0cf2f4298cbbac93540d112952f42e620bb9ec4d0b47dd283))
(k 0xed46c294755096a3097619aef2851f25477a961af34b4e711b4f85093e79b9d391431b2c4a586976fb3a4222ed899e21e33b47e367198703037d9aa1919de81a2e47d2945d032dca53be26f9)))
(b 161
(b 97
(b 180
(k 0x4a47192a34855935923688b52d8c811d444d169993e91192e710f449ce5f90a5289f214eb0b)
(b 187
(k 0x14a85176c68908d8b872cd4cc84b8cc908b87aa22c69f55e1a3a8acd15555951753529849fb230fd86a32809c6fb)
(k 0x19b096fc8c3abece3089c2cfb80a1e8b9e213e5dc2e323ee1a515355350d4e53127e12b709ec6e028783accd0f404e33ee329189f48cc95854b20419d1ab709e4fbee1b3b)))
(b 109
(k 0x912dc891d48b28cfb234a50ea7d94a71a7c518be279222168122d2e7187bb8d3f11)
(k 0x558afc2d4d44a2e408d27da94c327ceb27a3bcc306f4f8ea95519064992ecd0ef6a96e468fa479f6236ef42d19425113f5132547ba3684a16e33ed3ebb)))
(b 125
(b 147
(k 0xa105349649a853e518a3265de9ac251743ca4a3e519227796e9abe4e93b4f709d9dcfb46d4210b4724c6f4f92f01)
(b 98
(k 0x1df0f3f51138c7787d9d4e34440e27758bbcde4c86709)
(b 91
(k 0x46e124cc5c752353b3f43f5325bc8c4262280932e3)
(k 0x424fd3e491046d629fc25de7ba227e88fa7e7b9f2b1719f609178c24f73f4b791a1c389de10afb2653e4489f1094fbec6f1751b445424893ac3))))
(b 153
(b 176
(k 0x850de24ca127c9d4196e4955548d5687014d3a6f489fa58a8c4cd3a5d9628fa7e77844ac49d48e3627eeb0ab8d93a8b8c73348a541d66b48d224c85da7cab244a515d06c3)
(k 0x91cf622f7048cce225ac0ceb09ba1d129184aa0d325596afd3ec1331b9996a23695058a1e3610f1f4e9773189a467d9faf9176999fa4ca2e09155c4ceb2663623699a651950ceb3ed8701))
(b 113
(k 0x1032064f9329fc4c9d0f158a1e3490a06941a05fa46c2ca111377a367e93250a54fb0854f9d6c3084a4df675a7a13efb50a06df)
(k 0x6b7393a84a372337c1170d425062570946d19404e74fb0cb710d444ea7b9e2489ce8183b9d49f7dad49504c61e81589fa7398608178ac4fd8d8fd5a96e091c5d352650b40de3094bce740522eb))))))
(b 130
(b 97
(b 165
(k 0x237193a4f9129608ef1542438d8643a9225ec3849d29f)
(b 161
(k 0x4cc91a764ba2a85cc4e31dcc1504f13e509066c5d0b306128c9f244dc71f1173264634aa640a7647dc61d61711)
(k 0x3f4bb454f9255231e214121d2288c4d1730df2769fe107237eb8cdf1fe1ff312062ea9a8e9d89f4248139cff3a419d32f9919096f9facd)))
(b 99
(k 0x9141b0d133ec892149d3f4226227c922769de819327db6cdf)
(b 107
(k 0x4c8ee4fc250d444f936c1326727e62609f288c546d877a04971a4712259a55840a0ceb2449f42d32c31065d9de6d8a219a571dc9f36d327e8d295)
(b 102
(b 125
(k 0x10287244819ea78a320f748b0cf388891274997c9d2830875da24989fa3ccfd889d23a612488db245f295)
(k 0xe3204454953cdc66da12912127192a6da64fb1d64c9f626434932c313c44e22f33a4fb419124781b5128316c8522d0ebb))
k0))))
(b 160
(b 76
(b 89
(k 0x4944cd627c92d4c4b5466370349cf34543cd16284b1264eb2963676c2c919325096a8da16295e614b4947d3f23e9944c2563f1914d4b4de7aa2b61495c6061439465fa649540cb52ddd709)
(b 97
(k 0x247094551b36423e993ed9a71a161fa85c7cfb425e62132d6ca0c6690b45d3b7982aa537dc25134b53b43db24a9d2b71627ea1e1631b43cfd85a2edb)
(b 107
(k 0x8da061296a763a8d65aa6446d464c889a5aef25c9540b342661206184a65067c8895ba265a9f6e304cb8c932965a0a584b8d0342d6ed91c64a9124b926529f63eca56c8fd42d23454a53b532db)
(k 0x5d264102c377a06649f67186f2dd6a25b153d532a30fd6d90a879b24c8ef36d0b3cc9938d86a5))))
(b 157
(b 110
(k 0x1093a55687274a318cc1)
(b 159
(k 0x13120d0ebb244c309143a8c8685dc2e2a4a81073146d02318ea8715ca330612b1)
(k 0x4548725c4e86313d3b589034b8ae5a822eb140cb5d245a0cc128c0e35893a51a8e878483aa76b185a5e035ac6125acb60691)))
(b 85
(b 177
(k 0x10d21cc6409bb51020612830ed0e4788f316048b0ea849326e858a1d3128cab11c973750217d1630d1520d0f2ac41bccc71122a619b2e91e6589f63a91a5d9de5a9326194ac1)
(b 165
(k 0x8d9e70d3e4799f260c24e905721c97318bb748778e58315)
(b 153
(k 0x60c554d4652522a1569160917113d4157112ba9a988ab6082c502ab28c99254a12dd0f09)
(k 0x2ac990265631b2edde9d91a48b34a523691a26a9a5e265fa86a76db2d421e8da96464c9b69db648891af3))))
(b 184
(k 0x8f1114c5f23c41922559160a54ab0283889b25195c2460620de6719f61563193359504f345cfb6d84898c8b264d93762297)
(b 202
(k 0xf350c4412287509626b3bcb736c1ef113f49e8592e3e497459d2830bb4a922348b138d9a21f0338cf942cb76c99425d5625a872791121dba142e31d4bb609d253)
(b 109
k0
(b 67
(k 0x11544cb74451b08784a2241a3677b8d0b1137c90f42d112ed173ee9edb24e7da068ba1e5d838d62833bcbb2de9ed9)
(k 0x10b3ec212f3918d220d157d986a10815192e7488ba0542cd07529562469025d8753a542d9))))))))
(b 178
(b 88
(k 0x1df4766c2497564f352539464692848b4f43ce32ac9d64ba7a4a90f413f47d9e6758225e6a12d4eb94b0480a267996a6d844a1cb53adfa123449b6f321d420baab0eb4a9469727c4691232a1d9b31)
(b 196
(k 0x5daac993b49d2943f512470264d26110948b34b7235564e8f337d423cca15299c14af3509326d9fa669195a9d69713e509025b93a08185bf4ef0fd3d44881ac5132449d3f5d687)
(k 0x11f3ecfd2946309fa7a52870a122c81264a58c8c62852e899fa43d0414b3d79b021e7194bd133f53d4fa923cca136446cf38fb35133f6b311)))
(b 184
(b 82
(b 76
(k 0x4c88fbccdf05d669263a9f661dc4b7508fc799624c99a5b96a572025b94a6d8a137df67596a2943ee129da1e6fa85e7411868d92e98822542f30fb50b34aa9f)
(b 92
(k 0x7198c27df64c8c6c3142df1c65288937cfb38d424999af3)
(b 164
(k 0x454ed23c8b254078fe470f3265c67d9b6669be1744f22cdf5099c52932186631565ba2ea6a55c67d9be570fe5d93a6f8df3ccbb38cc32b9ce9f)
(k 0x1424f986528c63b4db2d4bb5a523045a94bb8992666bccaf110cd81a1280838cdaa1798e3066b8d56f3888132e37fb0cf7404295c6509124099a49bce6267))))
(b 164
(k 0x36455a7a7aa44750ee07b6cb70476d96e3b9ea9e95c1531da85b68fca4a6a4ab28238a8ee564e3524bb7a90338e7a9f)
(k 0x4cc24f32ad2937d3d1271518d010b75092a4c94a6d9dc9e88e206bb38c99285564f4473bcc4a319a0eaa140cf36c9025a92a519c61da6ccecdf28c4aa066f94694cb52214af32c4dd335b697)))
(b 164
(k 0x1c68bc4d2346d091c61dd3d454bb36465a4a7c668a6799c628491264ef1f1134ac461d5153ecdf264eedb)
(b 156
(k 0x1132ec45576931dc7f9f66ca8427df68ba1e13f9dc550943cff4ae06cd19a5d9427d96afd)
(k 0x3053137c7721c3f5824f885bf4e340cff081b8d1796a92eb98c5448838ec2875c4fb8aa3e21d569490709)))))))),
(b 161
(b 83
(b 187
(b 180
(k 0x5f2b4832d53b2647919c2e70b2aa1e61216849da9f9de97a8e99ac61e676751565a85a9ad4e0eab5295474195e39)
(b 99
(k 0x33a2479154632b4425c63ca5e3b48343616b19f675)
(k 0x1d4a710d43e52b8a167da72a089dcfd4728cfb265f229cab2b50b26612f500e4eaa75a9124b95e4cb3c19e328e9da7aa5289a2a16b193b54183876a9c832f541849f6e3)))
(b 180
(k 0x94d568f070f25aa8e34a5668a273f3dc52a9299a1285a26107475550b5a9ef2f14a84aca8aa527aa7b0f)
(k 0x41d1543c3d60e52a1e45509282f551e5e4c52f46453c3d1385ab414f2983a1a8aa6e898a1dbcd187929425333d65eef23a71a527ca0ea38972adea8a887a16752254acb)))
(b 59
(b 187
(b 75
(k 0x222f94252f0972890e4584bc6483385093cc2c5a94e4b90628a7650d041fd425494645854a348b5a888ab4a32950643053e1d1a4b94652a2e71888b8d835053b41c5438d4a45a163092ed1)
(b 65
(k 0x12f10997a16f550559106548f2569468b94246c4422d42658f24690743ced42506e3)
(k 0x7f0a74195a50a6e022ad104a12bc975a9a28d294359061067f19ca122c7232887a0c6722c7f0c4a126a64258a55694e68aae8da0a2175b50596222d529c9926f1b2950679)))
(b 195
(k 0x296629b94ea0c050926284acaab90788a77150cb87a925390132e329ca2a0a78cab47520e125055b46d154ad0988bd48aa32a4a767aa12515195253d4c509456230b)
(b 179
(k 0x22d52652de99294811d418652a1a375b09dbd622a10f19ea328a852b2c819bc2c14681778c28da76d1)
(k 0x7b0a23ca0d5f0caa9a2e0f30777a0a5694346e16509fc4ddde88a0e10717286be750ad28c8632a365382d486468cb0744d2b7a8a725ca3205a33f))))
(b 77
(b 99
(k 0x8965841d1e22869df7f0495a9125387f418ca8fdbc1f4720895a5088214c691fc81144ea168cb57)
(b 75
(k 0x3bca1a7646cfb5ae1e3e56cb5978f54b57c20a5e4b9063190245abf571a414d56569464b90616a43912ab2a47c966a3218417891725d0146da33f)
(k 0xaf2aca13b51129cb51de1eaae8894355e3e449a21164c9134944c44daa8da3e98a5244a0c77b467e6510165a0a0f6228ca5ef7)))
(b 65
(k 0x11b7baaeafc44af22cad424285867b86a1043d30cea2291a4c95b1f41445d5aada0a3c5058594268884d6cf715341b4622112328eaabab6e34d63f0f)
(b 101
(b 75
(k 0x20caba5e78a7e2da1f0925eed1c277a5278a2c8788f97cf7088e0e7eb5294439c68894a83108444a5a3a0ca243)
(k 0x47d12f708344a94ad2344491625a0a1fd5a22d967b89890c8b18caf46c719eb1f0576ac240fc9a2b8c7114194a65))
(k 0x40942f747c135424b9126500ae5144a0cf7284a73392e32a9429d125192e4090675))))))
(b 173
(b 65
(k 0x26b57858fb8f9528babe7537c505f688952f70558f88cbc6160fb1b56d5754c0c88a070f0259ac7b32d1a508a746c7d2847518d2e15250934f129d0e13729c2d4b1f50f1a506b1)
(b 77
(b 177
(k 0x4466e789634f5bcfb2d46547c222833aa86448753ecf13754ea50f126a328dc0c435e28aa5af7)
(k 0x20d4a81d1cf756d3b103558552c4f740d4ec73ec76a767b8d214b297da8499a9e1f62552a762a8add0d15819ee81))
(b 101
(k 0x295064591a3aa0650944df3dc4591a8d94a29d12439423c4f743d573ac2c4ce06448ea3bd0bab9be7b8adccc849ef0b37e8681)
(k 0x7f29c971d4b52acc721c8b28c7d08a9d5033dd464b9120fe41cb54a8114a7ba843d8a2468f74b95e4394622414a7b4499c7890e218d27515542b1))))
(b 185
(b 180
(b 95
(k 0x19c2124343aac9728c42cf24398e8f8f5849ac0f135bd48754cb2339417ba3e7c98c989ee8592b4353d7a8425c6f50799b96b0b29553789f283)
(b 119
(k 0x1492845295250a1c448be972aca311f4cad42b26b1edea80a9c4494252996f721676a027ba2a06385bc68a8189ebc5034cd1f989f22a4f52aca728e1283)
(b 107
(b 82
(k 0x21af5405033dcf90f24c9123e9e3370f1aca1298c3c54c822b8724c879225c6788d2a5)
(k 0x6753a341d66e2a86b3e94a34a5c43d323494e518a6508893dcfa0c689284533554a7b1411da06689e231a1a1eb453594e87))
(k 0x7aa06212f53e5061a276c0cf93e8206cbc38ae7ca0d4a809ee063468f2971d447dc6858721888230a0cf72856a4c4f13449947d3d21698884bd5e2833de1ea9))))
(b 124
(b 95
(k 0xf11ba8c8eef5475014c4f92cc8b)
(b 101
(k 0x31a5e32f73b481a328abc5291474c50645a3af9018cd7194b9325590e07931a7b293c506f5)
(k 0x1033fa64792ad6a0ce833dc9925d4ac3106789f27ba268095e1137aa067b4047ca6280a0d321138ca52f54f5314051d2252eb1)))
(b 103
(k 0x4b98887c647f20d0921deaa896623f0351cdf43df2a9)
(b 82
(k 0x1db098fd5414a81cb5e351524355c6868267a32953581a1a7dcb5e2a4a2a80d049d92d17535294e380a0e85a52849174ede3311090f6a2618fe4e84c552e38784130c791fc8b28c45a6267a7676f9)
(k 0xf5539ee81c654110380cc4112f58794a21aa73b4f73e586294f24688692d093b4fb404f94e867a52fb3b4097a0db63285a1af54c443c05032528097a22e7a4ebe4eb1f)))))
(b 179
(b 153
(b 95
(k 0xb333053439093588ecdcf7318634248acc50711054995067ba2629cf756d1399bbc4495215489214b2308412845516422c877a9f231984ce0be61104a1164ea1eb091aa9ea22f93dd071f)
(b 101
(k 0x10b84cc5074ad3d05f41a2683b2cf7089328ea3de66ef0b23290a779ee085bda0d123d4ed3bc5f56d3f3dceb1f)
(k 0x4cc4d185074ec1353220cea47c8344ac4ef053a0f1f42d333097b2c5331377a9ef1f3a9de2f6835845f3dd1285)))
(b 177
(k 0x9ba7ae10a784a7aef464969969c95a4192b4653d88bd414b3d88bdc9ca2a77a629d8a518d5d4252b4c622f1)
(b 201
(k 0xea8123eb141c1d50244a14af1543dcea0a7429073337d029d)
(b 193
(k 0x890c50712455083af9324294e3d51210997912f54ccf940a3ea92843be667c9429d1417a9f213af540d962670937cd188a3e61)
(k 0x25b2f27428cea528cb3b4f75483a94a294eccc7a9ee418ea8995b4b044553533aa5e4be26a1)))))
(b 119
(b 177
(k 0x1191de7b831bc6a27d9114c65b151598892d4ce63010f58ca92949e2ed088a9dea5bd1f779f6819e309)
(b 187
(k 0xf93bca3071f299c0d013ed3b0f73ed3a5294614aef40cf9264fb41876c1d033e5093ecdd53b1c7a9f6a1)
(b 197
(k 0x44420d8e9d9df071d43e62277a5645a5a849e3034343be2a81a1af7)
(k 0x7da5b194447ca2284cac3bc8380a120a57ccac9da12e33eca14b60f2913f8089794a834ed4b032cfddee32c60e0a73cac73b50e06277074acef525f6509ef15))))
(b 107
(b 209
(k 0x1967bc650925a84bec29d8e719c250a6259c0420e76f9)
(k 0xa711583a067c8f98fb8c693dcfb4dd130a10cb7a9e30b3e5039b82be027c9da84b8d0731cfa106a7053509061ef2d20e16289d48910b419aa4eb2d4b33))
(b 101
(b 197
(b 159
(k 0x2233f40d4b25a68a2a7b9da1d6130b2ae4493a88909a4a160ca9d8988ec05eee3)
(k 0x1eb0940c98c2ce10f7859d4a147ce33e4afa56409425aa164288208376c2d094acf92054b11095c5e0244d5b456068fa0e3d4f7455033c616cb))
(k 0x1a28388d11180a2a42b450777a12a3a272b3dd1f103958ea8481d62a32bbced51ccb839ee89884d2d15154a5be44d195133de3ee3))
(b 159
(k 0xa51066e7937cf7088c7e1280abe405eee30f12161695a229fa5e6f9157ba2681)
(k 0x10b445070815296a9dbd4e3041ad4a585a12ed033aac6357cb588a76658889d507011377199689a76f903ac663e419028590b659c6f7)))))))))⟩⟩,
⟨⟨(b 196
(b 171
(b 84
(b 82
(k 0x2341b93a6b9e253202671f2549023f1157192a12a2ccf5457c95a5d8ed0d2fa153b6bc65a56a1a71a9b09)
(k 0x30a548d18144e7ab6a5a6d832a74db234ad2546729c742463e9695246a2a84af48d9b68ea261962ad5099bb52256a3a5ba130d0e32f8b25d8ca3a98e6195a46848ced1b36d1f38d2b01))
(b 132
(k 0x137244a7154f48da125184dde29529a2677a2b2d1da568ea6d96f1d0accecef76a2a7ea125bc348da121028dbc52b2a69585f0996813edb09869c683)
(b 108
(k 0x19c911e440a1e769f28da02ef23adb0fe458db1f2b509)
(b 52
k0
(b 68
(b 204
(k 0x8d63922d13dcc3274ad1fa4e922db101999ce8d9fa30b994f5f284895c04f94250d46a0c0c4aa348821a5b68484089d2295)
(k 0x78a3b7111b234ed96865bb63a8f92d2dc9139e1a12a46cece346d33086984c64898e4acb47bc7e0359))
(k 0x4f5855f56545506478b684846e7a8f26c4f41083564d58a9ce7e9169e9da1da8f1b4fd22e3a318235063f809f2cb))))))
(b 153
(b 170
(k 0x8d90e48ced1d43c4a93a42887a54fd27547234d14563a10b0f20d5f51e52db23a4aa1e7591a68863256367eb2c0ea871e58625e7543d1a08732cfc9b3dc634e854bdd294247bc3d0aef)
(b 176
(k 0xf6d710e77db4672cd2909e32a2a7fb740bed76e91f21d2f2550f214673e5074d)
(k 0x4542f92a948ea41be4cb2149991d7caae9f9ba274951d485879de938a927483244952d4bb8abfcf31618793f20e2afd)))
(b 189
(b 178
(k 0x9520ced12240bdc8d2b425ed78d90a96a4e46a1e79821e1349235be94bbce7)
(k 0x3f4ed474ff464a0a52be84196f0fa684c9de9b8e88d44cb35067af91418fafa599ae94aca0818bafaef6e86db7d1f5ed533652b3fcfd96820d0e7cc5cfd37ced22e5ba9220d0eef2ce9b09))
(b 108
(k 0x11f339fe6d36c8b11f849ff173dd47048cee0286b7c4750a76a1e7c9461ae32bfc8d2448186a3e14d0f1ec67081a5c6c14e671d0b31f8097540421c5faab74438be33c3612ef)
(b 81
(b 159
(k 0x1bebec6cf944c4565e237494cdbe68a52a3a27091f24693abec3c30d7d8d9be2757d99a8ef7)
(k 0x10d3e4cb149869f2659b61f30f46cbb36513246760a633c050d3e63adf1ee84a8e65848c4ccb7ca5317))
(k 0x1071b3b4869ee10b3b21e02b59b687a12df3e42265193832a15fea9a7663bbd17))))))
(b 164
(b 186
(b 202
(k 0x1ee8f3027b9de198a689a1c36ea28d96eaba0a6f20a899ee4a99c46e0640a2648cef2060a11b0543cef3ddc77f1057786d9b5053bd138184eaa5c74b)
(b 214
(k 0xf5319f72f47d473bcdf4145aa3eada267a9be32d1f275a256899204b72452b170ff42a3e7e93a1ff2f4151b4aa1ee3)
(k 0x1b677a0a95a52688ef20677a2e87264e312a4c9764e9bec2d526c6aaeab09ae94a9a247514a53719)))
(b 170
k0
(b 176
(k 0x145282a2a5e81a468a906d54a42531faaa321232f37c5d6469588371932a08c71fa4bd452446292ef415036a93622e93a46f10e3a3ae3190376b90e379c7494a5074d)
(k 0x2aa7da3e9e9c638d614f5490856a8c6bb45e2a8284a69a818768328c7187e27a0633b563345))))
(b 176
(b 108
(b 208
(b 75
(k 0x7633b74a322c8753438d163d8cef517c43916338b70d0be3db55010db46902103374e9421f66d1b6ef4895a53)
(k 0x13aef38d0536c552b422d320a68b1b51b1f1c67d9b619d5516c6f21d2f7795a850409646d7790a284813384d1b4a916d22df))
(k 0xeb489c78110d5ac14d105dd056144f02ef59480877b74fdaa9166ab6c5f2b42148d6aa026e86dbbc8138cf5476aa29a5f3be1a67))
(b 132
(b 178
(k 0x4890a41bec215feef45c1750e17c95338452149537d0723302122834deb28e8254ce91a08ff4aea3030333389126c872989e2d96e518ef5054d52505318b74bc46bbd055250681)
(b 214
(k 0x48a8efb46d29475170fb6f850a14952ec8c256df214b77d9e62474951dde8108f94e3a0beef6e9234a51f149779e34d4ad06e3)
(b 208
(k 0x23a3b22c2316c5f21c7b28d8507548cfd3ac9145c679687dcdc918e9c65305f48df6778a690e178ac3b0dd0221dc683)
(k 0x246719474d40c9f88fdb6469593623f234ae072d0fbd0ae28e9c6b2a9a51840b7ca30fb91d34e341c64dd))))
(b 84
(b 220
(k 0x21b4937d1d0a66f23495085489e27e86d31c6f7792b23117aa828c4dde869f6f50ef245a28e9b703019c343b969de16e928e9b6004a169281a450536c3be931d29a041863ba4829d251f4a9bae3)
(b 204
(k 0x14c96c0cfb3bcf504ac8d1a40896d0d1f4ae06830860584ac74a65e87792b3307591a350755106378b626e813d4913eca749095376465e866818b2329ea408913c49529821b75070d)
(k 0x79c7cbd45cdd3ed6520cf153503117a495a4aa3e6f9234ae070d)))
(b 91
(k 0xa13ccdb46d053ac9145cf105550a0a8d91f3d5e66d9232311f5b48d959b703)
(b 82
(k 0x8b2b40825d77a741a5de1b5be42a442a88a5690a63916990354e8c21798694a04174c63698ea4aaa4ad297a9028d)
(k 0x91091779321491cb7cfb17503428ea18d0322d1a4d204aca4677a06db2b4264ca4d829a3c9b46886c0d494bd1748d22d1))))))
(b 184
(b 108
(k 0x40c763d8ce7d947450753d4cb04c433d891234ce3f9463ee8a1818fc34a34554d4f4c08cf01ac93c1227b8f87b6d95aa4996132f52048d33c741960a7fa06a681d60b81544678695a3031f525ea8b)
(b 132
(k 0x8aa0afb082a0d0d455f687a051720a86a2a8e9ce7f87bc35bb232768aa1e7d827a0cc34760ae30834f68a27ae76e9058ea2a86945030a0e0a73a2cb52debc9cedd4765b03)
(b 124
(b 86
(k 0x5068f053fd231ab03)
(b 186
(k 0x11f053d4fb40d010814e95a4687190d2a67)
(k 0x1aa3d83d74e9541ac24795c19deb710f75d51b7aa8f41103339c696881d05069ea5345103478488f64a8edea19a9a9e8f53fcfb6a9362049d37c95264e303acfd4b0a8ce40dd63c9da4f5950759)))
(k 0x41becf7082bddbe37df6811ce7d86fa0c953de0b2307db9e1a6e93b37e02f51ea80a0a8fa361ba8347d0536d1a47e3b03))))
(b 108
k0
(b 192
(b 124
(k 0x5b5327198e1e8aa2ef51327791b7195f014f40954db8e027d89121c6712a219aa7b4045b4f6637ac748b)
(k 0x51c6e9025b4e73be470d4744351d4c91a7da02f508d22df67a9de76a2aa2a0221af53fd01234fb8e87aa036171a1c21a2a7d8fb0f3619fa20a81ac98c205f68b9d677a0add4761ad7))
(b 178
(k 0x81cb472dd204270439691640d0f414f33f48146cf504ac16467a882e052d1864ab76073333d04505f681891d05174ed4d40c4b5f68ad64c6d7)
(b 182
(k 0x96bed5109d13df6cb45ce35c445ca3b6a7ad7)
(b 171
(b 132
(k 0x256b283095234a60ce611fc3f41a2c82a368ba7e95a6e63)
(k 0xafa648d26c95244256269ea5733046c7dba11a530ec9991a1db76c2116530c24692adda0a1cb5091afa8a1bd163d90a4c90e5a91a234af2a49b1b48522cc6cb))
(k 0x25647053dc6b9de7ac3c14146c15166e9f717)))))))))),
(b 101
(b 161
(b 180
(k 0x6e9af0d2e53109557b852528251b54c112a97a4a1e5ba1bc7b246269e8dd52a162624192a911ec4fe1b136ba6c5ca12458f28a95ea89426e820c9986a6c8b232931edaea7)
(b 173
(b 176
(k 0x10675c6448e7f0d354951d66ac4c0c542d4357a5a2725)
(k 0xdd4b94f29494f94fd014f44a61a8e89392b851535440a264c97a4d572528a722d2620c771e4a76e841a46b3d04eb24c5ca9ce1578932bd3d1364fd2353b75af19))
(b 159
(k 0x24d013851544d3d374544dd91a4e57a729ea16a4927899730d)
(b 110
(k 0x86b853f44ca73e44cd134fe1a2470d24d4b98a5f09)
(k 0x8494e76b24d70e13185a4990637abc496967ca2a86aaeb998618a49d2e161732f4a51d50d1744dfe27e912bd0b29c5e8ee14ec95793249d5e46ad)))))
(b 169
(b 173
(k 0x5b1bc772048324cbd1179aa3a8aa5257d2c9910e709d2889833d25274a2292c4cdd27a929118a9824b9ba94ae4bea2a8c9c2869065381be5b0d4f5d626b0961d174751148d534e52d929bad7)
(b 203
(k 0x14f1945d1112f4455a5bbe51309b37853ca52349513569135b93129d1341820e4a86a6ce1524a76ba230912d2be969e97a13181b94a73ed7289818d5ae52ddae88c54465ae60a6253a22dd)
(k 0x96ab32350d3d3746b94e7bcbc25ad78a8ef2448384a027cd2cb74443b9ae70a2a6ea221f7154249922d57445221af0d384f73e4a74456e093a59ae8ab85014f51144cdd3dddf33)))
(b 157
(k 0xa741ae70511377814f036bc652582a2a80d2ca581b626b5d2d1760c818296ea12641dcd5ada96829c225b4b434dd3b4409c2a4a7a8cc15ae91132569de14ea12f49320c86a4a53b5e0b0b)
(b 173
(b 97
(k 0x1a6bf0d49d2562d5342d4f15f92ace909c2939ee8cc8c1a52383ace0f26d61c831d64aa39ef4b)
(k 0x9392cfc6d464b10c36b95e35d2529d092be966ea0424b09a59ae4495e6e85c9ae6ec34e513f45a13253deb6911678c9aa70a1aa790992a4f0b))
(k 0x70857c34e1464d529cc115523491278594224b093950744cf7544b7a59ba35c3b20c71394f72671941c38b85232d26689a1aef)))))
(b 157
(b 89
(b 108
(b 100
(k 0x3cc5521504d73d4ed414499162a28abccef191498b95a498ea4ca0a7a8772c4f3414b709)
(b 124
(k 0x6ec54f5)
(k 0x84d2421757a4a76899de4a83cc84d782ce491a3292a26a0bcca88ee9090d4244d4047725662829058c8f30ed052544d92a6c79a421dc5f55c0ed422d837abcbe1232fbcd274152b3bd2612769d2d5)))
(b 132
(b 100
(k 0x22dba9fc14ed0814c92629a070912b265e677a06909da5688d0533a909a3a92812660b0d)
(k 0x49a625f2b5253a4ed23caf25a4b84b507055793a50c6408340c256e818de6792e4793a0b6ccd06a4a055e4a9430d))
(b 188
k0
(b 126
(k 0x1dd62949e70d3b505083a08b6a4d252545f44d2e2bc64e9026c95264aa1a979dae111549a268284bc3e9f9e45745551296ed23e32a7)
(k 0x2bc5092e8f087286828310da08a19892a82aa220a9544e32773a4565034a926e1)))))
(b 97
(b 173
(b 119
(k 0x831bcd71ec9903dd2e3286b3c93)
(b 169
(k 0x1254ed171ae9d957539c259c641073bafa8e53ca4e9)
(k 0x4518485a4ea3ad634dcc1ae6d38676859d28485ed04d71196ba12a7384e92ad7c61c413c86958a261ec9333c8d2044953962a8e49845a9d25679a4db4b)))
(k 0x9d2dc93272b47955c08384d5dfe8094ec31413ca626b898925175b98692892c2cff45d2f56a26f3))
(k 0x7f93b331e50b4ac6109fb75fe30a1690996c3029daec31a455858c25884261a9e9bb354a5fe89c145b8820b76b9e4dd7f905618aa89996f3)))
(b 161
(b 93
(b 124
(k 0x2cc2dc8b9ea2a932b4a725c830551e4ad88a3253b7453891c4513529fe56966fd0734b9164192220af93ecfd42c7a92659c544f5828a906898ff3d4dd20e566ac44f2b9)
(b 146
(k 0x809df3102cd3653bbe630d41425ca782aa31914a1223cacc8b6a98298859c4c244795997c6f20d194d8194ce61059244833295446682959369f9e54f11)
(b 91
(k 0x8494a9b28cd523c77304a708b2d906508ce551134d8a71d60a9b84da9ce1355de519060fd98a6c8f29d6e79)
(b 190
(k 0x3baccb90c397a7e7e9824b89130cff1e50d3f6aead14f45d2759d4289a7e24573050a37e8d526d265097209749943575390711)
(k 0x212a4a6e41cbc70bf44db5c22a5f70a6e9ea321229bacdaa1aaa341ae4425665696f1303cc357212b39c35196b9fa89841c447754662a7)))))
(b 173
(b 190
(k 0xb2d2d69385294440f35788a968b93d52d177cd8c5e9c24765260a7a59a22ed1795952b42eaec3ab6a9a26b7acf09)
(b 184
(k 0xa0d653d35c1757a468ea5c90288967671e42e94a3d926599028ba5420e5295a6a45d2740894abe46dd091539664d9715051129cd74585ed0559174c529c7b444b3579873b)
(k 0x4443fe3a949234451552e56e13748aa226aa3a7ccf51304e5f75f95a4e859410d737922469675f1ae94a2aff30e762ea93ca54f59d0913b94a12a0d5e470d)))
(b 180
(k 0x12f4acadabe2139b42d227fc4c4f5674ecdd4c48344d3655d096a90d35d3d708abcad1944c4adae2e9ee8b9e54f23)
(b 201
(k 0x4de1a92924f7464418465fe833f51d42ea6489e44570e61aae0d7b095b515d61a7b9fb2312b48a029ba16929fafb)
(b 110
(k 0x164af18448e2a8e895c352f84a2e8994c869c224a7a95)
(b 103
(k 0x20e16a522421291288f240c4cc3113b3884b0cfd9286d3f6925440a45d3c922228c32520eaf23)
(k 0xb385c5c71325274ac8912b8ca5e64a4a93bec368aa339da8495e0f38755d921ea869aa773756723)))))))
(b 173
(b 190
(b 209
(k 0x41d1606e1c116691645dafb0d4f3f4849fab10a5c38228eb877e96261a7279119459eea78ce2b3199685ed94d72cd7f5bd078496d50529385fa6d)
(k 0x90cec1213cd7d679da4f634ad4f1c290cb42455f958d791986a9c242d6a593a9e9596359e46fd))
(b 184
(k 0x29f2b51c64e8eafa1653c20dae5e916539b52da59a44ae12938922a95f670b336872905231549157a4e6181b696aca5cd796883245415251529f0f3b)
(k 0x52d2b48437a3a839ae94b853b1627c9eee537437652504a0c843765aa0c8eb625b09485414e656858a73853957d15036a5ebec39fab3c86770d)))
(b 167
(k 0x12b909aa53a927ca0d4b132b7)
(k 0x119a9a0ce526d073842f52d48aa67bac6b3a762e932c32dc4ea2a848ea495194b484a332b44cf71198a8e1464f71928c8e27bb1f15a5a16167193856f35d8337657494896f27))))))⟩,
⟨(b 130
(b 145
(b 125
(k 0x262f33f47713a087b96628ecf5514c95255be41be4c9dcde0ee2da64dfa89265495709)
(k 0x953ccb114a7e90a58a12769fe81871bf5233c9de6f9f67982dbe4df548f92c4ed37c7c9e49d4cb044c8f2549ca77881a64fd4a956799f6bb))
(b 159
(b 125
(k 0x1e6810849ddfe45cfb25c9f2ad02b12349b9097f93e9da1e42487a12778da644c4994d91246956bb)
(k 0x8dac421d4e798f23e91a22ae33e51d3a509394f33ed360db134fc6b394e34c89ec44f51328898244d0342c8998c5526237033e5093a52abb))
(b 96
(b 125
(k 0x455f6811c4e3234f33fc3ddbe7f9627d9527991a7d11b425be8926c43dea3ea2a4493628c6b7fa64265ea7988abcd213f4e9425f63d486a12fb3a51143dbea1)
(k 0x71982992a4719827e8473a519425f6a1))
(b 180
(k 0xbf1e46d50bcc0892650ec14e8da79875264f2e3071c558279a2e5592a4c9d22bf13102f31e495115439e63cb8cb2bb0e319d0e9189e6f942519e65481f552df38cb2cd)
(k 0x113325e6609faa126448d32369e63a9f671b34a9)))))
(b 154
(b 145
(b 176
(b 72
(k 0x1524c99a65246719de4c9be8903fa6a429b45c40682518a09aeca5ba4223f4d4951d59443bbc10c570ec9260a66a277)
(k 0x26ce6438d66692f40cef45cee08952bf4ef254a337c818ea779be77286a247))
(b 184
(k 0x1333d2dcee5dc0cf325d1709d9de7b0142cfb)
(b 188
(k 0x48c6f02fa6d3104e87f4a779e93f0111cd7544fb4341533aa5e87a26163c99a4bd0b1dd321376125d0b4ad011ddf6fd)
(k 0x21e774352745d2542c8593286bf4338665b8d64b88f0100ef5966c3e6a7faf2a095135d0f4ae3aa4a628083bc0498a460ef356f90eb8af30f4741dd0e0e699669b25d8a654c0e7af9))))
(b 159
(b 176
(k 0x1774b23e8d932619fe409b2799768bb8c1531b38d124c87faa4e324c7fa36993ccee5d88acc5514351d48536cd)
(b 188
(k 0xd93ec2a6370b4350f09ec6d0d7aa028a9c6cd049a6689859329584dcad517d9c6bb)
(k 0x12b5da171545cff4750f19a8d90f434d7799c62ec1f25cf311ce3808933cc58e7abb0bb49b6446d524c87fdc4bb46d3649b362b31)))
(b 110
(b 125
(k 0xa6e33bac40eae337cda404bf3e5194246f40a6c0f995c3dbe2571503b8ac65f674a8447df68490f405033edbea9)
(b 153
(k 0x7725484a029d3cc8d9f67ea167f9e64ae121b3013ec6d8ca844a9153ed36bb0f94062a9da3a3ee3206d8fbf51b404f32ee1289)
(b 97
(k 0x11b224f34cc7948c8d2943aa029194a28a760ee9dc04f56fb644ae2a7488da2a892ec5f26d01908a8c54f34051b2ee32fb)
(k 0x3fc52e2a7fa129e9e6771522364eb7c8d93a978f2a510915552528f273a04ee79b64fd0fb4d9524f844a429b14ce9425193d526bb))))
(b 96
(b 113
(k 0x1432b38d3d11203e35a4c7b8a9329b0fb35a928c91647)
(k 0x1525aa4224289719ac08f01508399d56a9b2640ea69264fd26ca985892c54994ecfd7d8fb42d0946d036c9e64ec22b03486767ea1684ad41dcd64da65c6c3))
(k 0x1f6a1264d94642430160a166181dd271b6c87da84d979884ac4b546c9926d19719d48190f40dbe7da020737ca127722c9b4c84dc251922d0d40d0146c80a12819e61331513a4cc25c6773ab34a9)))))
(b 100
(b 184
(b 162
(k 0x71c456d424774ecbb19c398205b2548ecee5dadab706c9cd4261926549166f9025a825f497db0d17205150e6df5d9329f)
(b 170
(k 0x18673364470cc3656eab47c38d6f15)
(k 0x1be61bece32a2f343ceb3e405d95e2afb4fa4c5306bbed6d454ff1d4815ba22a30519cf517da1e1b65b7c81d622d72acb72ed13799db1d12f2ace623a2a518661b67327daf0d)))
(b 196
(k 0xdb2251d3bd0b264b5364ff574e33ac2ed6d719e6549b26d8ab8e9d6176ef8aa4c22592759b25a9024c9b6a306d8cc993283bd56734482d866bb4d8bb2dcf34ecfd75c341de36aec95558d6118ef01)
(b 178
(k 0x1e6d72acf51137aa2c9f1425a9164f87aa7d152ad4922d115d86bbf5b6524ef75c84525d614cbb44ca93acd93fd6e2263e44c813fceb7785d96cab14c8928444b5db709)
(k 0x23a4994709093799b27f9763393f11))))
(b 94
(b 178
(b 145
(k 0x3bc17ecd44cd77993f7e947113ec2067dc74a57e9de80c842546fbc88e11ca1484fda89462049528dae55c2417ed7335e64c94719)
(b 159
(k 0x8aafe26469f6bb1c48146c893ccd910a58898bfd1d22d1b4c83cd3ebb3651a2ed214248d40946cd)
(b 110
(k 0x6f9e5e6859ce7e8792045328c4f305f67fa84103133ecb65091abb0f36f9b28a90e1e73b35d1540946cd)
(k 0x8d0da50a124ca0275254284cd7987ebfd0b20266bcca3364eb110757983abcc1e5fac339d6a6c8df264893ed7606d1ac8e278d23389dd45091e680aaf31455112d90c989e6ab9b26fa3e909cd9a9f))))
(b 184
(b 170
(k 0x1be6d2541c73b45e7a2392e8e95684976db4543b84ee625b9e8778a9f6b70e36192a799be23816d9a5ddc62a9f)
(b 186
(k 0x1e67fc450b0cd7c81e666bf79a1edb2ec1fed7668f9364c3254f31ccbb24cb69f0739e6a24a93a8797627abb4fde6b7)
(b 202
(k 0x206459e6db2623cadc3c9ae6f8ea4ca7c1769f8d9fe75885aece31dde66d9da93)
(k 0x2dc16e768f96e6d9e6558fb0bb7d9c69f264ab8aa4c8b03ed42775b88b47d091027999a5d8f227adc1e56e3a8869f39d3511))))
(b 196
(b 110
(k 0x851e43e53a589e6d93f4ff3ac0f31d4292a4690e509fa222859b290a3b3d08175a266cc5526bb049a84891d5be4382dc047313c77468f924cfd4248ac047340946cd)
(b 159
(b 125
(k 0x43ced0ab84a7a88a1e8da42ae9da3ba4c264eea32067fa367ca1e3994679c74484ea8d8432ecdf8a8f35592f01)
(k 0x80b0c8d93224d0142d0961946e32fd0f0e38092644b64f30893993d484e32ae02099b1c45213a51d3b5794256510940aac1d29f2d8f62f91d2784cdb4ab33c5526bb))
(b 96
(k 0x22a9d8ea792c4a1364bb22c475f27322466aae38cbb46e766fa3e85807d9ae342ce937e2b0107950838e02b137d9a40c3fcf2df474e345d7693)
(k 0x19b0138d150c10fd719e685a4e7aae8466c99b110b581a126ca163360222acd3cc1fb3d719e693364230da45a8c0ab71b0cc121c062275))))
(k 0x12384a2a50a16799d426693334e3b094711016e2290cf4d74988e848ee399f29f0a37e851d34ff3ccfb24e12768730cd518e66f98677304530bdf2db))))
k0)))),
(b 160
(b 178
(b 194
(b 167
(k 0x2db514ec18d833516e8d9064ba569d9d689841e04c153d6446af23b95a5a94a20cab25c8b5c83ba0cab22d4f41)
(k 0x15121d33384d73b4eb2eca0a3e6bab27ba2a30d07304f7a8c6cb09233de82be9ae60ab30f))
(b 187
(b 212
(b 185
(k 0x5f59f474ec10e8bb9cd4a3ada3194a3bafb410b54b8ee4896e539823392b59)
(k 0x10f304cf22d33276b5aa6aca5652855d64cf0eaa57dbf4258de9a8438de33a8fa54598204b98c72832b46f2aca7306b229ca52648396aad3dd9ef3))
(b 204
(k 0x3df024aabb3f045e05ea918999d48941cb53de7f0f1337a853ced9e1327722ca71d6cf25cad29702fd17dacab623c8b33c77564b529cb75f6ba55af31b)
(k 0x1154fd134ccfd2d5351bc3cdc28d9aec0a1f392728a8ce6193b4fd23879c2ba84edaf4d4d5fa1528d684e15d63759)))
(b 159
(k 0x9ac552f30d3951d0b050572f53b8a0bd5155451a83a171b)
(b 201
(k 0x10b0b075a66bf8b853ccd1551cf72b646f30f7a887acfe82609c297c6c22761568ad214bfa8867c6cbf44d3325f81a0982fd15d7aa2aa89ee16b512b4a722cc1585817e9430f)
(k 0x42de68ac8cfd4ac91a6a97c6c4e535504bb79aa227f412950b4d5594be361833d18197d05fa2b3154e5810c12b63687d4446e4697d06aeb7)))))
(b 182
(b 116
(k 0x1ee879fa838565eea926ca525cc72d1697792e96bd43f90e7e92e0973aaa4a531976e5)
(b 126
(k 0xfd0575283cbf54e4f5c28326d6118cbd)
(b 216
(k 0x7eac27a98d5d4f4bd0d68f9ca15c3b47d06a8a9c318ad1ed2d29cb77a9564d8264fe4d98ca772a7ad7)
(k 0x834b4e104d5867ba9b6114d7ba0f514392d70854cb4ad6b98c5b9ae0cf0f8fa762a2ad1ed6114ca72ddca9e87d90f7119d9141c97419c345))))
(b 179
(b 162
(k 0x13f6b982c8a26959ef5948d17099cfd434a8d75aa56305ee898d76107635856a1cd719ca72d5165b8c61ef2b3acb54cd13aca8a2b35344d43514c4b232b18133bdd0741)
(k 0x814bd535052b1bd073dcef2951705adfd0a66a0e6b9d69987b69454e836d5344ad4e368c759305fb23))
(k 0x831356b8a547e826ca2691a76a7c6d3f3ecf70a75fa368fa7e0c3593053524652a6a60ab27bd841855a0a9a0f1e615f899cfc30bdd0a236613dcbb52d0626fd))))
(b 192
(b 178
(b 116
(k 0x7ea9c952ad1305353a5a43d2d26d6a4a9d422c6b44c664d8a11d4b9294a691226ef)
(b 86
(b 148
(k 0x2eafb3b4ef15a5ca7a77a3e2b626f3)
(b 100
(k 0x873d4b908567a26f3106468cf3a9021ca3f5697643bf433d5a33922409df1d0ad409eaab)
(k 0xfd2b45b4fce7285334b41faf5c0a5a0eaa92bcab2b495b08a12b4af256a28715a8992a969de4796a1e751419da97)))
(b 126
(k 0x15e8f20c2155a4db846f11ca1042924b64a9324d83aa154212abd57a1c0fd56b94b6358429faad4195e970f31e572899420489d4d633578217026b19c9b21c4b14c790851fa0dfaa7)
(k 0x5e906af2ac9529410313358b92bd060819da0dfaa725ae113f3f52d419227d9de8ab5c2590651aaa298b6559364ed2d43ced70877a8c3b67655a1e836bd640cd4a7a9fa77846218973f546295371d))))
(b 170
(b 116
(k 0x2154a53047718ce489721d4852e4fd298667b08d2a4f6439ac4a85ac6cea55854d252d4dd2243c14aa9878f28bb8c5093255bf5b73d)
(b 220
(k 0x1fa538e89ea73953d1ac9b029a450e3595a6d9ca4d84a8ece54b84899c7b3954ecf)
(k 0x38c47ec6968d64183dc75fb4926cbb05b8389e11b3da0c2be0e8d9cacf0a72995f1da48a4a44db3f50f2d67b41)))
(b 162
(b 116
(k 0xa66733c8d91f339227b0b53a91655a273d)
(b 100
(k 0x71c1d1520d5917147d1651a2a41bf48da8a7e8fd5d54520e3e779072155796d542eae383a2e4fcbb20caf8a9867391d2b4831068995a8ea2dfb49)
(b 92
(k 0x14a1314ca31ac678a6830ce8999e29a6e5e8d65a80c2b987a0e3b33d4141cf4514a18d9fe898ad47dfa73a2ae5)
(k 0x8eab4fb226719ce508832b5fb071138fa5b0f45422775aaa5a7e97544e92729068a8fd41d0f25aba8c0c3cfd4b67a8b456c287))))
(b 158
(k 0x4ed1d09ec2d1d2986bd6506fd2f4ef0755aa92898db524e18e856b857a25b0b46d452b5492f47097a9ea2c876044f33d06ff)
(b 182
(k 0xefb69f67e9953865a531fa77a8c5665a832f412eef838c34fca946ccd25cbb7d8e35855135dfe13f8eb6d4928c832b5fae5)
(k 0x504544ef46ca5719fef3335332ed2d39d0b44c3fd1f3a84291640d4d2b38db60a721d9e40d4d3f5255afd))))))
(b 167
k0
(b 148
(b 170
(b 216
(b 187
(k 0x951864895e3c9068987b29c832ad0a4d9528d97420ca633a1ea5152579426f)
(k 0x11342d0f30cb9037cf69286a82719f67b89542e36914744d5d68da3aad0d64b86698d365295a53826dfe5d245133acf628f0b49d1346ca543cc33dd072d))
(k 0x1bcc14b58121cad4742aa2995f1d20d814398220c6330535604a547ca12acdf49087a2e8da2683294e3b6a3a26c38e2ac16052d0df3dc74eb488eb4755b41))
(b 178
(b 159
(k 0x1a1624af4f46f35c4d51689906678ae379466bce447de68da267dd04469fe42d1d5455b29cd72553d1324295e4ac7de759)
(b 161
(k 0x246af04ab5d224199a48d3d4ccd7a0863244ad2e6b33b44c21696ba99a9ea269a8cd4dd1329c8333e822655b44d3f0674ca54a710a67932832b6b31f)
(k 0x1ce568af545065ca6e6b94e89bfc46eb25645a94a5097267b9e5a899aefb)))
(k 0x525071d4ef10d3335cff2b423f1d11d7199e89bbe0e9e88ea7aef38ca37f94928c6313d87cb54d1232b61e19aff779231d7bc54fb)))
(b 178
(b 66
(k 0x54a5afb3fc99254ad47d3b42d333ad2743c1df6d16f593797228eef4ed02f30af79a1e4a9069395a23ea92b4a32de36f5)
(k 0x9b304b73d46f1ac830a56048152479518234871b5b8b6969da05579aa4a32952d1e42b23d548f248c6d0677))
(k 0x8373a370b0c69e9830f39439636859367da1f1d44c319365494257827f2d474c660b95fe85a1f15))))))⟩⟩⟩,
⟨⟨⟨(b 111
(b 82
(b 96
(b 85
(k 0x1197dc551143c445164151142d194ad860c288ddce58d9ea15232a6a5a3fdea3d6224598c1cb0b49a2331)
(b 49
(k 0x52c7999a2221cf54cbfc7ea06cd12b8a83cc563252a0efb)
(k 0x3fd3b4450f40cf742c52e0a1c4695962a81bec1e6367f92a7dc1c4668e88a62498f74c62a9087ec44f7294fb96b841fe992946996a8e14b2d7d8fb2950b12c0567b111f6a1bd4f265)))
(b 90
(k 0x7d99e2b49494112a77fa0b1908da960a87a16839fee90fd8a99a819153a5fe7c9e7310af7da428899a2c9327091263)
(k 0xfb031c44e98d8be455113ce629911182a62839f690a943351a348f620a953ecb7334c652912af1213c8a683a5244a2222cdd1a49916505226322db1546d073ce62a7)))
(b 100
(b 162
(k 0x1942db3394a2244a3a2bd2926632ff48425315329128391d27e32fb)
(k 0x232474c521474530cd151153ca1679a427da3282a3a9312588898bfcfb264898aa3a82b74485fa8387cc551d08b7ca3b2916dfe2528abe51d7da0ae5))
(b 85
(b 90
(k 0x216fd3ecf50f57fa0a9ea169289a4a966015cecae0f8e29f19e2a7922257a327aa2a1c4e518c4d0dd3e5b)
(k 0x4447b3d44b2dc7f21c7327420a953d8d645a6239acc63092a2d1d889113196622aff46cfb415ca4551116c6b1f71b4850743dea9f))
(b 103
(k 0x6b09f3f90e7922c9306b4f84a4c27918d165ba2a0e2391845918d2705)
(b 91
(k 0xfd2642ccca2364115f1945465093a9c1ce13c8f9455114a519384b14cbfc9ba067e857994e13e4f387b341e52639824e227ca333d12549ca45e464c705)
(b 90
(k 0x13afb4140fb4154b292be563ed158c853464333d4ff9e9e4e110b3fcf227aa5829ca7a88ca7c53385f65b)
(k 0x8b2746b2c4c11cc872947f079398c60c6e51ad192383ee32889cce52da2a287194ac194f6398c6fb7a9c29f)))))))
(b 96
(b 82
(b 188
(k 0xa6c2cf946d0f3bd075f52d052c662a6ea5a49becfd444eb1fa46cdb414797c912859d73d044a4dfa77895bbe0a7b861c55f6e50938c91266a7a75a1ef5)
(b 180
(k 0x4ad1b1ee26343415fa4dd9b2d08abfe92dd1376689a799fec6a1682861c2d773fd1b58d373c8859e4691254b3d)
(b 184
(k 0x8dc0d052bcf34bc3ecaf408ba42cb4a510252a073d12d40a8e52b7429e2a42ceb6e852df70b0dd073fe5a989f21311b9ee7a930f9455fe7d99a79a1e127754552d5a5555954d3e636f5)
(b 182
(k 0x52ccd42d592369ea9692acaa6a2e7bbe5393ac1fb6d8d9c225693414eb3858683895bf50541ce1a3ca410749ca4c3b99d670849ca6361fae1224cda39ef491fa85a96819d69790366a0f31)
(k 0x3a616fd20e87a5e66a0aa6a2ef93d446d0f414cd45d4d7c883a36ff3eccd7a9ba85ca539)))))
(b 162
(b 184
(k 0xff44d2537242a72544ab34fb3dc389ee4a94e224713dc953ca4c254f29089557899a7a96bfdba43d9a6b)
(k 0x11d95a869ba0ea4a36fd4bccd4f422b2b2253d7f9d61fe993ae1e3eceb838195fe389d76d29d5b50d5541e37290b0a65857f99a0cd95a567a7bc440e5a5cad037da369ea1e9b95a43dd721))
(b 90
(b 72
(k 0x12a7b94a920159ecd7299ebe50b13d94c85394b436d12234a5414e24a9ef110469051e268d6839073dd2a7d849449d66187b9865b2246d2553715)
(b 62
(k 0x4a450dfa7f9ba7baaa66a0b1110b9ec64eb3ece90f24a91e3dd6123d36529f63f4ff3ec465e67db764a1ee9129cfd0a761beeda42cfb2b50772826a44e52548f1ec3960e38c2e7b15)
(b 182
(k 0xae9c4464a91e5700f9a4c2369d6489ac7f11a2948902c8f29c950e25292a2b2b87e61936216989ee618da1f254af358863d8fe79)
(k 0x95a063993675a3436e42829f6489ca75905294c329c8926e6d8d6618c35394a7291b4a82cf329))))
(b 146
(k 0x12506b50df683a93215b4eb4dcff4f53922a799d6a39477f8eb81a0f190a4bbd25829431bc5b079a4c556527e4ccf5057f99b11)
(b 154
(k 0x1154f4f913d819f674a16aca5a988b641c5d2951594bf440a527da1644ab2598a3c142dbecfd2ce2b21)
(b 74
(k 0x66c65214a4ac8de90a071d444468d25693a4292a10b3ca0afd269d6222f94150323c207778da559b3d)
(k 0x2246523c4449a908a59850a5799a9b07ecdcf788a0690826dfa5799b29445031114d90a44a426f8e98c5b)))))))
(b 108
(b 146
(k 0xe2538b2329124a83cbfd0541d51584fb505371512526d3d1124a936588cb3341dfe2ff3d525258299b11)
(k 0x26c135167c9d242cf53116ca713d3a4cd4d54145a627c931334af8ab941d6853e49e1da42f502dac68292285a429bc452512af94667a46440edb313ece51ca3892ae98a9ea93))
(b 125
k0
(b 99
(b 165
(k 0x72b04484c641a3a45bf519032c764245894c650670abca5826ebab6c54e5609c28c906464f54746f41cc645a4c26e4add)
(b 173
(b 90
(k 0x6d234c10794a8e247c54590f73a62a5b22c1c6569292a8382d4d9bc378da198b6479213e44d5cc254f2268c22c8b71b6081fc5e9545cf4a392a31a426ea3283)
(k 0x4f4a720c8a906a58c694a3afd0438e894afc634653d41abc7994e465ee8d9fadd))
(b 177
(k 0x1c52b2048b041abd7e1fac120d2653d0c2af2b7ea0e409166e8833b4f30c63895afda19e418dfa6ea5699085319ca4194e10ea76e93d0ce5390e9e96c389bc7ba0d2659)
(k 0x1069e88dc450343d26f92bced3dc2532b8a824df33599a7a90a3aa98319062bccb4347532fd049be5326ea66f3))))
(b 104
(k 0x4584dc751924d2d445024a87aa226524d32ff1e48ca2afb08cb75024593612b153945b498c609eba5031512940927194450705)
(k 0x637fbf423a637ea6c8116d2112a4c8c69322cc11a4094bfdca7a8d2657e906409d6263154448349a9cdd))))))),
(b 87
(b 125
(b 153
(b 98
(k 0x26f1115584a1e8ba0a7eb6c9111694a76e501d6124f22d5294a2298a0c2c9b67ea524183f66e2d43cea95)
(b 82
(k 0xc64dc24b722c91087d34dd829f294a221638bbd48f8ea23f55318de8790f4d84aa481821c63a6c7d3184a229d)
(k 0x116a910c9d2bc21eb514d524a8526daef45bd414945bbe1281a0add11954916949f2e50274be5796b0943dea4d8b519d1126edb2dd054c63a0f657c54f94a5ca63)))
(b 165
(b 178
(k 0xa913c611952b0299d5524db1d370ea5ba8409d365190691)
(k 0x4de1248a37491239ba2b3f40c8488497ce520d228e96f2b05bbd6128e9158f81234d75a5650c265a77c5c8c8834665a7ca2a2d63a23ef1045c8d5e8dc64f9729bb05))
(b 189
(b 66
(k 0x10d84bbcf540c1ce952b4929898415e832796e4d9ce9b946f311b869fa2a60ac7078d362e819f225af182abadb)
(b 183
(k 0x1dd6f0d4153d40cf912a6d98ea31493b9165b55509129d258143612f51464d92a509b6dd2da829e2889ea4c519819f2274a92d4c72561283)
(b 147
(k 0x41c34ef212f9394911226dc0c284da54c14fd)
(k 0x21ebd95a9fc25050da3d8a6359366e946232e545856c0cf944487c153128cec2a49e6e91684ca4951ca4d9ba359223d92a124a92b4a61229d2a5052b50687))))
(b 171
(b 201
(k 0xeef99ab951744448a730d0f6419ba4d9461233f8d92b414ad45c64275068695a4aa2b31)
(k 0x72ad7050a982a6648a6ea1b1cdf1168ba626f9314dc8337ce548cac9f841aa4ad2d4a295a2e1068745d3148c6c20d5a6f884bc4634c6564b52b43d1547d1b245378293d4b62edb))
(b 183
(b 162
(k 0x237393cce724549464f915b63a9214957d8de69592b17cd12d48346d2309)
(k 0xf1106969230912b3ce12769227ca369d9b60ea914dc552d4b1829cf471161e26f51a7a3d9367c85ae9a878d24ac248b3ccdd435073521a41916aea7b11))
(b 159
(k 0x433f79922639d70d10d799d65698e99843d06ad2c4df051a69ea68cfe370904fe36519aa8e88a6e1be833952305)
(k 0x773f61f353b4284a39a8a3434834fc8588bcc913ac08798552839aa3a18c83889cb05)))))))
(b 121
(b 173
(k 0x3946b3dc7b111434c68e9ba4583aa124594cdd48a6c830dd395163d9da3591941a1a88a9c1c8318f6729d5c6af83aa367f81a46589f6a914e32a3e2a9161e4612446b156061f7154ed1d445eea3)
(b 165
(k 0x27eb4c54834b4dd22afd435093cc0918aa76660ce914fde63bc2c612819ea918d9fa6b1de429e6246ef4dd3a508ef20d52524854ac5d3dd2327)
(b 153
(k 0x8fc243de465aa66b11de819f220ca336d1184aa42971f8392f889eef30db8491d88a2afd)
(b 189
(k 0x2a44ee06849fb3f13a54a525d1060a779c44db949221fb1136c919da1421e1a3191b889e67ebdc84942518f254a36424f940ca949d1b21af74e88da9c63394a33756317)
(k 0x1e7430a9438eb1b4ed272c4f70c1a1e362629fc6e76afc0c26e34c444f54381a127ba44db3bc3aa063d906a98d9473bcdb03fcc61b113d5e61e7071ea969df0940dd717)))))
(b 127
(k 0x91a1b270f799b8c852665fb6cf33ec4ee06489d67da6616e6329de6b539d0f25443e3614387bbc352dc8510d5396f1779a0610adf45c95c0db6215f6a9)
(k 0x29c8c69829b4435d67d9ee72906914ccfd2c4892743e61e7d891b94f382848ca7094450301a5171d299066ec1522589fa15a6ec15093cd113f4f2db))))
(b 121
(b 153
(k 0x84a0d1d3aaa4475b6829ba3486ec24e51ac7b3d4eab12128e9ea7c9ca2ab09394f53e5de11f75c25069d)
(b 75
(b 171
(k 0x1092bc45cf23492282ac43c9d69d20c3c65a8e9067ca1aa9)
(k 0xfb96c542a5de6ec24831826ea128b9de41c351d0a9419e28aa3a7ccd449dd6839f696a767fa1a4192d05894d27a4c251d4ecdd20e16f5))
(k 0x1b6a9053b0c85488375069d284a91ba41a44bafb2c41a53648916103689542ea0a75afc6d2c5523e95e109918e5033e4f5123849ee7aa0617f09759f27d9753aef)))
(b 125
(b 153
(k 0x23a9b31ac47a9de4d9ca206db424394c4c64880931fa692a48c250341a741d6928290f4196e6d92211f3d9d52aa9)
(b 171
(k 0x23a6d58a6c1d4a234869144ca73ab425af1475318d8afcb51d1a5b686a6e9d27a3d9e298a1286a56a90a686906515e27c8275070d8485694e6291)
(b 147
(k 0x11d9abe4ed4b491922549ba50c2410a4ec8d351c8a9489430d)
(k 0x509749143483274212a93b9168ebd4dd18c0e6467a912091d34a263164db4e95e3d4e53cc83434db042ccdfe8f9ba6da26588e55220cdd22c3a90aa92bd22ef))))
(b 119
(b 101
(k 0x833fcf52b4959ff0348c42dfe6e9da2068386a3a7cb7c2b51b8490b8683d4ea497992a2930d4a4953b5154f4f57fbbc21a6377a3a3a9ba7a8849bc753d506fb04192aef84a7a8e8c6e3)
(k 0xdd5393a4592a37483719e658a447da1a6e9ea71a8463))
(b 127
(b 101
(k 0x1234250b214425d6f53e4fb40c425d6799f2428f3424ef375133b50b3ed031cb7c3fe067a9e61f3036d9f669048bbdfe859f646d0f42d093edb65d)
(k 0x9d424ef29d0b1e4fd0635892a7cb6cff2fc693ac40cdb4e9620d641a75c67fa44f3))
(k 0xf375a0a9121a829d683a262ea0685a5a106fb435052451d3ce1276aa44151578a6a418c694a6226a3940e12122e510ca14c4638eb6cf5))))))⟩,
⟨(b 115
(b 167
(b 100
(k 0x15a83a9227656a047189ac6a9984a127533081999a410d88a5cb73952b67982929363ba645cc9b2dd329d8e2a99b62de5679)
(b 154
(k 0xa72336d132642427920e5a6da8c246a1294da408c29983d4ca264eadc85890c1d0b2749945646348e9485311248b2044d91e4b98626ad)
(b 178
(k 0x14ab9aa685cb5134c427666509464c8611e4994db6c98ae6a9a42243933cd632826189ab41dd314494a5093a9983bcccf720cf24cadc2be925187fd8c21eea5193313163b0ccd3711)
(k 0x146830529266d8991640ab5332647913251a7617d234ce22102611648725c692655a1533acb41e64630a2699adc9905097c8391840a74871649989ab6629b))))
(b 161
(b 104
(k 0x246022b6127b91d4f622e111248892459eeab8408daeb56844a269b20e231913b49d331dce12492a2044fe768ba44952ddd61065549c6d4493345d5313f889d65bc8cf30d)
(b 100
(k 0x4349337435e126e916eb50d3330c155196ea126b9d6991164fd093051526d228cc4c9d9d63b859244ef2dd1520ceb6ba4a4650d48d513d525455ba79)
(k 0x9926a269b084a452612f0d6ea26a3202848425363bb5e1ab7077489464b9164bdba0ef314450925e26ad)))
(b 119
(k 0x1114dbdcbd3ac992741de1a709f272a16a316386946349ba6b9260834cbfcf74d9caad079809f27ba467a88abfc56c25d6a7)
(b 95
(k 0x3b4e536c932342d0109b77a32749ca395197ac4c809de84840c356e0924cc250148bac7a9b6499013e56e889067690120ca7384ff579ae127494ace529c6bcc49944d3d77cccad)
(k 0x9908bbe4ef849da3bc8957cccf71f2b3a2e8688ac65ee6ea172305b809da7b88329ce526ca334888bdd31396ce07757c35073949b28d2a6ea4b13053bd4d728c6f2861226ca726602eb)))))
(b 103
(b 119
(b 100
(b 167
(k 0x1d422d0a2c8834fa24cf0a4c6d2fb1a56a9a4699)
(k 0x809dc673cc7f93a7ab749352c3ce5e9195275a967fa2cd71264c8d244a2a86a22918f91a50190a967a820e6a52bccab2a6f5485ba1de896bc6c185267f91235cf53fd0b75a564ca4709))
(b 154
(k 0x27d2125c7ca1613f0d455fa84d8c3f6563bc9f25e368fa649fa128f86ba04043989953e4ba42938d9eaa9)
(b 148
(k 0x97a853d50e1ef93acef24a41bccd709e9a63680952f71ae9e906978caff)
(b 94
(k 0x222fd3fd15465091fa7b9649148435c7118477ad83bbf64a0ee7f1d5069936c1ddfe50a2274a4286a126e9aea9080a135b98a32184f392a42eb)
(k 0x4f4d721d21314225ee7e9b69705253f63889352966246cfd6b8f73f642484f748cf33fc79c2c80849aa5ee7aa422423f7c9fe6bc6e3283)))))
(b 120
(b 101
(k 0x504f52dcd71293592e318f96b90a2da3c3fd133d4d78da02e5025cea398d889a1239195213dcba7982d9dd029b09b4b9ae2d9eaa7)
(b 161
(k 0x4052509730a628d8b319224f91313092f0d08cbad5e2c9fa8487e964892bd0aa7)
(b 167
(b 181
(k 0x74a92909254b58c242db24a968529d1b1424d906a48ee5393f4a5097283b9a48918c5127d2314e8198a7435e1a46d5d4051d7494e26e428491b54c6da975f59d4726e6261)
(k 0x2164b46ca50e54293a368854ae1b635cc53842d0a4da124910a5194e599290b3e5354b5410db314a424a5b42c25cb23))
(k 0x14e8948c4861a98c4d2511e538d2485193d48135ca1495d6404f529d313fe264048148cf929cf511e7294e7aa26369d))))
(b 114
(b 148
(k 0x1131139a95249a1609380bad2342d0b0f24457a2649849cf52920d531b1264282eabc8524487216932d885c65015050d41956f3)
(k 0x50a7477246458eefd214dd122214a9245f223a1621e3923c80a45095450b3bc647e821626fd9892254ac279aa22b83d682af4c52f424fd44cef0d))
(k 0x1064d95247cc4878548f4cf8da02848af7990a06190b3c897e9d70d0ff46d265086144c772249d7e90ae5))))
(b 100
(b 119
(k 0x8fa64eb2442c922445c2778ef75a2c28427166229f1fe7cada849ba7e8e6708933acdd4452946ca13f477242e1809ea3bd093d4f93fcfd72b0489)
(b 116
(b 154
(k 0xa940444d3a428933d55309161809ee7c9eb2113e509321d53afd)
(k 0xf33e479244445e68da42b6854c6c794456d7c81ad520b1e4ab16e127ea4c9d1157e9de83a42dd2668fa1e89879244a983849bcca9274dd4d8ee275d609355a6a9170c04f5))
(k 0x25936a92949d20c1ea3c9d6752763e6dc640fd419eb2167a12549512a43f4fa809ee4c99254c849f12254c250f8683f59f150fd1f90e830fd4cb5e6275adcab)))
(b 97
(b 148
(k 0x1f255a0291075499564faa49d0a992875a4602869f20f98f9fe89a1491a761e7b87bc7c44e0248deeaba450f1f29d3fe36bd27684a02758837f888aadeec3)
(k 0x77b1a156e3cbf491274a920e86a1e275fa7f8917caf4226fd3e4bd3fe4a226fd2a5173fdca7bb044dac6a99527c9cac3))
(k 0x2a52721729ee4ca52c10934ea1ab7464af))))),
(b 178
(b 109
(b 75
(k 0x46d051ac25af1274bb154c440e0e7b9e4ed44421703769e2979fe0ba9f205f6c31177b84ec6d15484b17da060b1a5b24fb4b60acf28e7da2e888f25291146c792be16f3)
(b 96
(k 0x11a2a8ba79294a92441f6433351ab1041bdd02c3)
(b 82
(k 0x11a47204a533c631bc1e58a4e94a77)
(k 0x3dc85234b1274a5102529e64693a588a33cccf1e4817b892db11e3c8ee12f40a22fd30d1b3599a4e855a04a5314993fab40ba7f6490a819620d6c11bd1a3253291))))
(b 145
(k 0x42952829faa51e454a0a819faad0857ba067d9fa79932af1ee819fa529527995ebf01ca1dde03c98def233ed1a8581328d4ab1)
(b 163
(b 103
(k 0x58c8c244699199b1b49cfd276358fe6284859e793a99b05)
(k 0x8a9e682b04829224ea221de9d284a561906ab33ca30bf20d02378ea7999e4293eaf0872adde06b1ca2248a9b2321cfb4688752890a76cf5350b4c4a5444eab1))
(b 82
(k 0xef40cc5414fd3ec7d20489264a12448d3248528ca9294f300ce135b19d5a21277439e6bf4dc27e0e628bf7988151a32af)
(b 73
(b 107
(k 0x20a8d217034dcc9216fd08784a36858752960a55bbc20a7567a2a51a46fb)
(k 0x529d5110ea889224e842de27f244ef21d86ab27ca30ed839fa81885bc475bf5033364a07777b0c79275311d6fd336b6ad03f69a9b8f4c62d8deaf))
(b 190
(k 0x1f64314cea3f8de33cb47ec44af088b26be7da47050ee8a8de5895e3f8ce4f858becff3f4f143a220877dac4ad678414eb5f1568fa0afb34d3b07575ab511618eca3)
(k 0x8eb0c4eabcef31477067beceab1058bee5a7995e88879b05de2acaf06b7dac4a31de0a4d)))))))
(b 190
(b 98
(k 0x1926b2647f314511a4a52c41926b2756a6f234870fd3250540c6139d025289d4391aad)
(b 82
(b 119
(k 0x14a7721c10985a4cee8199e7c90e52ab4e313220ae342cfb424eab508197e124f8feab)
(k 0x2f84d3a42ad417d3a7393e82abc2bd92204c95684097c775f8b52ac9327e0e0eebf0fcab27d11989e40f93cab5055fa1c838ee829f25283f245051e49f1bd6acf))
(b 146
(k 0x3f50516290a0a57bec276c34b5fe0becf38d23829b71905697cc37e8af1acc32c4877da63091237ea16838fe37a0b11)
(b 90
(b 119
(k 0x6f1dc7f1c44394c6b16c42d524e97c1d556911c64ca529d9d27d942132a5334eb3ec795599c3ecc13aa7c10b439ce819443d1fc5b388859fa992a50540cbead)
(b 126
(k 0x4cab4792fc9d1bc8d27ca1294124ee1d4de4388629882bc5113e51d4b4ceb1)
(b 84
(k 0x82aa4db2747919c1099f85cea3ba62b10a928962ad)
(k 0xea5697c7719cdb27c8895e56a0a3b93f1505f428c13ec7dc8d0941d313a46958848ba49f5755e6b0af648ea5f9d23ba624f888a0a8d1a4c9244e90ff338de478a6989d56279))))
(b 186
(k 0x1fe85ab43b60f1f040d8648de5f30536c98c45091fa8da0a10bc0ab4db27d113c9ce414b14383a902771615599c33a0a874c4a6a621dc754c90e9f61827cee5295af939d9e43)
(k 0x5f1fcbf182849d23a4f18a83aad4c51fe62790fb2f8dec3131849d25288d3155a263093a57e87))))))
(b 184
(b 109
(b 146
(k 0x19ec975a227542c2367ef3294829063a95e8a9fef7)
(b 194
(k 0x83c15d68321267a2afb3c49fa0627eeb2c5033ee0a63)
(b 186
(k 0x20a61a469fbe4a342c82a3e88a16f3)
(k 0x829dd023d84263ef3484f70ea5899252a13053e4e60757bc6d093acf90eb1e4ea7b95e52c15074d0829d4db67a62888793e4f32953e4e88d9dd3127c1d53e3b9e49d4195f3d))))
(b 163
(k 0x13a3c94ac3106829266eab4a30dd9e823a8d33c8c9f3c88ea7cdd679f661946b11468a8799e89139e3a246c938dbaaf)
(b 145
(k 0x58be4af46cab41452bccdd)
(k 0x57c0cf33ec7c9c65494a14a3c99e799dd7e629461bb0728d4d38d5e39c38cce5693ec333ca53cca928c20707759e6afb6a0c3ee5a8e96235a2a6794a519e65f9053acf3579bb37))))
(b 160
(b 194
(k 0x30d52389d491234a110eb1294a311543a123c9fa4254681b6c40d860eb311ee0e1dc7f51a12b5)
(k 0x37a456b1536d110ef859f233c93306235d05ae762a3987509130ca38fad467146db2fcad84d341ef058a9b61e682b0455a0af73e48d9e698ad6233d))
(b 109
(k 0x13a83c84819fe94bb4dd3cc27dc656922859e7150fd27d06518559fa833fe5a6ec2427b1b7b9fe8a9464ea66819ba76a5a84846cecab4a4992b43da0c8ea7dfb11)
(b 163
(k 0x13eb12b42c5de8f95b150731fd3d498f22c63a4194711)
(b 82
(k 0xe30993aa07091fc48ceb40ced3fe12ad2940813cab612839fe79a22bf)
(k 0x29475244ef3cca325a8884c9d5036195242d093751d5697c3a90344484bbcfd27d565183aa0652b0ce75683750e7ec24ed109b6a3b034456271))))))))⟩⟩,
⟨⟨(b 154
(b 98
(b 185
(k 0x90cfcfa1ea87204573ba62b712f849ee27e774b51f81a44994a443a626a898c0cd74d51d3d4ee4ba4294bbc8c92135c573b89e949f24383bc0d533bd298493b0d79d90e96c0cef4a66283)
(b 169
(k 0x94b9cf93d43ba527c8ef4ecd538c833f663151659fa5e77a5309)
(k 0x276fd3bcf923e7e9f2043cc65a772dcf947cef8ac0cf713b7e8a5ade2a7c9defb43c2ba06599ea4084267f03489329484c5027722c4b0962bc25072b)))
(b 108
(k 0x2f9971b3ecff21e809ea848ef2c51f1d4cb8aa4c732348b11b90a1243d1b3d5210793bc5596992428da3e97)
(k 0x1153fd293ecf52067fa1e95881924f7264e38da5c1418d9fe933b8e2239f65acfb0409dc651c6067dcac20cae4394121c5d0bb0308713926f53bc6d52b7)))
(b 98
(b 130
(b 82
(k 0x1f7213c4fd081a1e627b9c2409f7150ae3bc2447c9e3c9fa84be41c69f7e9ee459ba87a7689a1295898a7c877f9f311)
(k 0xfd45c443de22959fe7e9f6719f3510cc425f643a227192a909f32909f88922ab0ff719f221c7748a127d82fa1cb314c6b15d093848d9fe849f677778709acc721c3c9ee7f9f6772553f15))
(b 148
(k 0x3bc5454b50ddf1f47547255254a4f74ace744d0f08ac5e12f94ed0d21a49a26aca1294a2208398c449f47d09535c6fd0ba9d93e77a560fdadc24e74ed02499c6fb)
(b 160
(k 0x40c6ca65f821cfb1b3ecef43d3b418d74f0e315e42889ae4bc6423eef849f61ea531ad038db1c20c413bc718d98e48884d6cfd0ef8aa769fa1ea487bc565b1b4091f1157790e969062bc25c677)
(k 0x1ea7d8909ea88c6cf71fb316392e2067ac85114c656096a460688bdc21ae7a39c6ff42454515909aefb046df65da6902a4a3e259c688be407c791cd514f9f2849ae13ba58fcf90ccd73bbd63283))))
(b 147
(b 185
(k 0xf54f956a7a562827ca22ab1037c9ea889ee9f8c92e8312141a22599323b97a3ec90a32f51dd034c53ed52564c9ee2349f254998192e07d4fc65f620cb30f53c92239a7df2cb)
(k 0x899daac9f0ed55a129126413f0d70a4a8a81c5769f8ca3e89bec43d965b887bd4f73543d61e2ec7124606833ed564b881a1e832447714b7da7e232f5879c53f2b))
(b 182
(b 96
(b 130
(k 0x7f1dca93ec91254319528d9fa48a1c90a623f9c26b0f58d842bbd037f9ee1ddf6096fd3bc3bcab033ec87719c279)
(b 148
(k 0x404f93bcfd04acd5fa7b9dee3)
(k 0x98b1d0e2b92e484973e42371f7c8ee4ba62798ca0c4643b2adea0aa772249516d261f31b3ecff2ecd613f8c9eeff0832b2241327940cfb208ee8cc6c1ee7920aed06cb)))
(b 102
(k 0x10f1b4fd133bc3a9224ab544287fa567d9c50e4bb2c0c6952b87895d31236cb27a1274827cc440e62949d36d42481c7ce30dd0e83)
(k 0x236574aa0c959fe7da3658a4cb51e47b1fc708773c4e138d2a236831dccb4ad0f3fcfb548feb70794c9124fcd51acfd424bb495194991a86acc46d061e51b3749365a56719c297)))
(b 91
(b 96
(k 0x2361fe41154693d4bb8ca0c749f23c8417e9ea39d0f3f4419dd3f3d5fe202e312287bd4ff8db2c1c695cc5fa7c922e111b849fa71a06d5)
(b 102
(k 0x246325f4ec4c606889129e9e2202a695c0e3309566234922673e632832327a9f27ea0610f40c05113f40826398c0e562073f45d1f082fd718654649ea761c8c67190f317fb2c19e36959c6489f2d5)
(k 0x13147d091dcd518d06658ce7f88556c43e7e7c8831b0eeff3847ea367fb8d6eb1)))
(b 84
(b 196
(k 0x25dc2bd4747324c6b01cd32ed8ea5a31b2cdd4348890271922499963f52e1fe7ea070d38d3e40cc72245d073185128124ce355a0c23a06419c6599f2489265489122556d5)
(k 0xff63a7ca92dc9126444483245564c887bd50308f114fb5422dfae125c4cc8955a26589324bbc443d137a88eb8dfa8b87ac8511236789d33d47606374e91dd293d5fecb))
(b 96
(k 0x86a0249b841cdfa499ee0e73d18c6b27a5b80b2d0313b7fa068da12d52562e9f24989d872e724c8545cf77f83487c412d6061fb1140cf9425c683)
(k 0x1c4e6359166acf45b4345f4cacc7b96697244b7)))))))),
(b 154
(b 94
(b 164
(k 0x207352a27ea0a3394b9fc741d60a7d94a3ee42c11358194a8b)
(b 188
(k 0x2877340c2d5316ad351c8d0126b2fd86a168c83ca5b594760a89beca545cef)
(b 184
(k 0x7dc353f45d0b063968b28d292b3cf23395e87851d228d204a55349942d1705)
(b 160
(k 0x9abf412d22e073d3ee4a99a46a09faa3a6b053cd0b1390ecde33b02414fd20a7ea95822b4c1214912746767c34296664696b15)
(k 0xffbaa5b0511d82aa30d099a04c64391a23e3b1509f9f6638a8b0a7e57c35e645867c3553575474d48b295fb29)))))
(b 103
(k 0x43b050b040aa6064c9df0f182f94844bcf289a06529a6a999afd27a8ba3290a2a8ea167e8f94b51d45c1e4ea31c660705)
(b 184
(k 0x1573c9f78f3e53f0a987c0d5345d0b0792054e5298a4c952318a29a42361f0345ca557829c0d3342c2bcd2fb2651705)
(b 202
(k 0x265f2b321c2f25c3e51542d8259a425320caf)
(k 0xf2a52c4a905ac75fa3c9e678a0aa710d79a2e81829e7e81294997e84ccbd03878a9c860a7c850e430b3fd3f40d533cd171f681a16a93343ee2a7ca3a90c169e65)))))
(b 160
(b 178
(b 126
(k 0x4394c54506234a1294eeb70f27e8665b93aa708bbccaa45d053c90f4e94a294991f64cad5fa9b)
(b 161
(k 0x14e793ec9ba469da042864687a64752a48484a9e62e4c9faa5)
(k 0x1092a4992044ce127ea54b1b02a8a7e9690e99a4e0ad43d444cd2a589429b84c8c4090e6092e5384b502609dc99234536728bc2446a9a9d9a652d653715)))
(b 194
(k 0x2da53425313f4246c182a6222f4f4ac4ce63232a54d2b6128721e7ea26a6a4695082b049b43e2e699fa26c1036d5392e4d94d257da7715)
(b 202
(k 0x4cd1145d033e441842b3c8b4d98a4b90e2c69fc8ca949c3c9f83c9d59e79a2b05)
(k 0xf3255370943d3103490256c254e8791e42d053e42a50e4ac2536834555d084a9e667e95a0a77da469da2e538a91113285a2e24f4b7dc56ba93))))
(b 178
(b 161
(b 94
(k 0x2a294a128aa662a3192bd0946a7f23049ea299b791a2769948cf2ef3f495a6e91a663aa52468fd4a5234553340bec264ca154a55095e99909468b78c3514ccaf455094fcf317)
(b 76
(k 0x9194a4ce2e9f9e4fb22e5a8fb29499255664190e14a4c9e4fb539535105bbed175394a6084cbed1759c24fd)
(k 0x8129632af4f4cf4c42355e5494a8f2cc6b039a64a523656213330f27d9324ed0246d45158c9faa7)))
(b 167
(k 0x26b0951d030b340d36952944a4d61f70923537150835683c90639a0495539661e4a53048f25c8d254b314a59a64ef310a5264973b879264b521c691d485235033ed4e1e499294fb14e52ca536cf)
(b 165
(k 0x1633f3743b821503334da568cc54cf1294668e99a9a95825cf28d17436962812664623ca725ca6adab0ab29ca6e7f05)
(k 0x2127733d364b95e59b34a9091a9c91ab69b2ce132719a2064695a2654c3c1e5622674d45e2a274d345caf4cca587a7e10f234560af7))))
(b 184
(b 161
(k 0xff9e94aa6a2687b06999ba46cbc499ba9eb0682a6607a93c151b23079a8a7a4f5320af6ec151b171518e926fb)
(k 0x2660b2334d3f40d1513d81a2e8590f4169a69867c3e3a13f828c7033153b45dbaf71478282b34796c15271ad4d8aa3a0a734c159efb))
(k 0x15b2c5333cc079a4c55deff4ad1d42d033dc3762287a1689a421a6dd8a8538ebf53d0b12bd260b17da067f96b154451d1098aa5a90a9a8ebf41de9a60ada48e3af94da6325)))))⟩,
⟨(b 113
(b 100
(b 85
(k 0x99bdc0df20c7a2d9bc6c95a7eef0839a92678898c048388816eab11434837a9030f)
(k 0x10b30bc4ef212fb404436624fa4a499094c4f944506242fb4450929cac215ea409166e8fa808cb0bd263dcf5404b73eca71910d84a3a49a02405f64f9f2e1))
(b 96
(k 0x43cd72144bd5033e4fb0fb44b843d61e89a16779ee7d9c2328394cb0f3ed12cb11565a428885e989d2779ee1ee7ac853132cf9445123bd033edc283)
(b 102
(k 0x17d112dc6706181912808ce7db844250e2b86388a924f4e915c871d243a25e221303454e924d013edc283)
(k 0x142308be338ae831fc1c283438e150a32729964292ab723443cf778a067a9de72838c3c853dd967da4c8b1034a8fe399de06b7abe4a924d011cc8d22d96b3))))
(b 125
(b 185
(b 124
(k 0x12689a22411449938c3e92e5ac041c6322a883031323e92a4492627ca92c4952dcab7a9ef0f)
(k 0x46547111dc255ca3d487224f1254ee55adc6727c445ea7d87c8ee98a8c9325dca9282226515e9ea32ac8925de283))
(b 153
(k 0x47cfb05892b1765a57013c4ed09fb85194cd2b519f64c92a55c242556e889de26709395068f93e2ac992559703)
(b 193
(k 0xfb5ba8c674442ae027c9f6cb3842628351956599c233a2240d0f1f49922c973e4fb65a049f)
(k 0x3ec4d17154789c30f146226851df0f4093f4b47d03090c0e0286a62769e2196ed3c41ca8b90a32f587a22464e53bcfb3c43d4ee789170f3b489409c33b))))
(b 107
(b 185
(b 184
(k 0x25444aac572f440596972849924ca327c3c8ea24c73405124f87b1cc9327cfaa70ea5b94a5e9465987aadd264c887b953e77)
(b 202
(k 0x98add0e2b926f12cc9f1acf9096bde627a8819eab778a027710b3e4575b841c0d56808e64c9034b8f51d53ecb)
(b 85
(k 0x4461680a9cfb3e45bb94f52223ea6e7da7687bc47c9f680a62cb)
(k 0x12ecb3096e7d0f2a727ca12220c359445e2849ca222712a49727c9332a0c99041be501988154e2872649325c2850e4c9264bdcdca1263acb443d0649a2ab71446b32de277))))
(b 177
(k 0x212f157c849da3c4cb44a943a9f6a89ea13e53dfe134b1541c686232f5444e1424c2232f53c41854eed2cd130f)
(k 0x2dd330f94250f99909465137da84cb4450321e389da78a067dcec3c9098f8c252dee769127a8afd5e260cb29c7138479999f4a526563819f6e3)))
(b 165
k0
(b 101
(b 185
(b 124
(k 0xb27ca95014bd1f0aba961627a614be1ef521e888fa52bdc1065adcd1a1dc61294ca294933884b984fb03)
(k 0x14f0f2246b1ee35a067ca7c1554e08781a2b3d16cb5bd5013badc212b73b93e869da28df24ba220a9c3cee859f2b714a9ea1e44c4497788552d47d2254e83))
(b 177
(k 0x3b4f110aef40c3d6861435b94e55096a297912083789852f4952b464e184897a9dda185191437a9ee8ab2d2f0f58c912a73865b0f)
(k 0x4b5572847b884c3d032950250ccc20c7d18441818222cb80a1a50e073f7794a29cf9444cb404ed13d7ca5f032ae979ca86845954ed30bbe1f2b)))
(k 0x2a6617c81854ef92248b77cac714bc0e50244cec2ac9f29c65a2238ccd12ab865ad4ab1de7a9e2a730c2d1b)))))),
(b 162
(b 184
(b 76
(k 0x8da7dbecd2551508d9cd323ed0f4ad1b4e96a8592a529c654b6452952f3)
(k 0xf6e31fc4f5023f84f334f627f5543c9ebcd271d18511aaa9e8f207166e14e31e44c82e3e96b3d398792a4254ae3d8e67d8b6bb455269f))
(b 188
(b 76
(k 0xfb4eca1a922969d89a045490f66cacfd1fae342d1b0132739fc3c79669c67ea160994ea3652c3d011e5b33d039a04a92c40e6998da56cd2d61e4f6163c9c6e5)
(k 0x12b4f51b42ce52d4e30f6499521d87324d2b72840d02cd44d0b38c959ec74eb1761d92609d38cf4e62d8394795854d4074a0716a5d9321f9ccd69f))
(k 0x10f05b958ef153f4e34041f72b3d8e6b49571d0734f8ab8e9bf3d0f61187614c931b29f9e73d2663a225133f45b3349d8f6278b68b8ca4ccf53f11)))
(b 170
(b 202
(b 156
(k 0x36526ef4ed270bb6cc5cfd0f26c92a52c4d1f0bb729b30b)
(b 96
(k 0x1c679989cc932ed4d3cce515c21a224d8e6a69bd174543a9864a81e5373b25576529525b)
(b 76
(k 0x12138cf342d4d45c12135a660677a768be5436495289524993a5294d26d3540cd942c3ca4c8fa6a819c6859cd3331)
(k 0x9b038d029d944754d86ca04754994a3f8199cc6b4c95212a671ccb5364a955cc517))))
(b 182
(k 0x16d3f952656d3a4b714ca704ccc5393a48629a6d1d2ac1033f2ee729092f8ca22a09caa489da6c35a64ab324e542e6293)
(k 0x136e92aa1b29b8c9f2a086b1cd3e4ca92b68275b339749276547531102799b24aada365d2136812556d98aace5)))
(b 154
(b 182
(k 0x47204f6cd2645da7ca5214952a4b713a7d96a7f87da748d669fa8d9e67712b7d9fa85a367f8fb4c576449e693)
(k 0x1fe773f53d10b7e87ee041f546631d5042b30f12ba8a1e7fc74de1be4ca3b0f38c335325d953033a67a8bbe40eef942e1e7d9526c9ee5d9c677a2f21))
(b 90
(b 182
(k 0x3dd3a368f2d93fcfd07f9e51b4c9020719dc0cff12b74bed3acd3cc4f5fe7b9f68e9e6a920688a929c89ea67395c54923662a29329087dbdd0342dd227a535b42728721a6e3abb)
(k 0x8ca629f3a445a2298a4a264a946e3aab4844e5fe8e96342d19799c6909d21c65d9e698c45fb3d))
(b 186
(b 74
(k 0xbc9d26f46426d86799faab1dd2104c9fe87cc5da5349948df230c877e85fa6de73d)
(b 58
(k 0x2048b0cd369169b29c872a422719459627e8da4eaac1766d1e44f3d90e548fe7e8ef15)
(b 94
(k 0x3c9f66cc54ab38c3cd0a9084459b033ecf338cda4aa1c3344f9ea428b01e5fa9921d9a6c93a7d9e677)
(k 0x3bc94928de5b8f7511323d96a438fd3cd12ab4543b8f63793a748fe4f9320774cb0ca92945d86695066f336487458951ec4c96a4492a8b3645f21d573d))))
(k 0xa8ba521066c6dee485f679c642629d4649966a42898f27d9c679be413ef346d0f40e327ea4213a4fb34892d4791d4fd38cff44ce906ccd59a48cff3ca64ab3cdf33d))))))⟩⟩⟩⟩

private theorem closed0 : ClosedState 279 (0xc0004100010000000000000000000000000000, 0x1ff8000000000000000000000000000000000) :=
(b 129
(b 180
(b 82
worker2.2.2.2.2
(b 178
worker1.2.2.2.2
worker3.1.1.1.1))
(b 176
worker2.1.2.2.2
(b 164
worker1.2.2.1.2
(b 196
worker0.2.1.2.2
(b 184
worker2.2.2.2.1
worker3.1.2.2.2)))))
(b 111
(b 125
(b 180
worker0.2.1.1.2
(b 89
worker0.2.2.2.2
(b 82
worker2.2.2.1.2
worker0.2.1.2.1)))
(b 133
worker3.1.1.2.2
(b 121
worker1.1.2.2.1
worker2.1.2.2.1)))
(b 99
(b 133
worker2.1.2.1.2
(b 121
worker2.2.1.2.2
worker0.1.1.2.1))
(b 102
(b 125
(b 180
worker1.2.2.2.1
worker3.1.2.1.1)
(b 119
worker1.2.1.1.2
worker1.1.1.2.2))
(b 108
worker0.1.1.1.1
(b 114
worker2.1.1.1
(b 126
(b 125
worker1.2.1.2.1
worker1.2.1.2.2)
(b 93
worker2.2.1.1.1
(b 81
worker1.2.2.1.1
worker3.2.1.1.2)))))))))

private theorem closed1 : ClosedState 279 (0xc0004180000000000000000000000000000000, 0x1ff8000010000000000000000000000000000) :=
(b 111
(b 161
worker2.1.1.2.1
(b 133
worker3.2.2.2.1
(b 125
worker3.2.2.1.1
worker0.1.2.2.1)))
(b 108
(b 124
worker3.2.2.2.2
worker3.1.2.2.1)
(b 114
worker3.1.1.2.1
(b 102
(b 119
worker0.1.2.1.2
worker2.1.1.2.2)
(b 99
worker0.2.1.1.1
(b 123
worker2.2.2.1.1
worker1.1.2.1.1))))))

private theorem closed2 : ClosedState 279 (0xc8004100000000000000000000000000000000, 0x1ff8080010000000000000000000000000000) :=
(b 133
(b 113
worker0.1.2.2.2
worker0.1.1.1.2)
(b 113
(b 124
worker3.2.1.1.1
(b 100
worker1.1.1.1.1
worker1.1.1.2.1))
(b 125
(b 124
worker0.2.2.1.2
worker0.1.1.2.2)
(b 129
worker3.2.1.2.1
(b 115
(b 145
worker0.2.2.2.1
worker3.1.2.1.2)
worker3.1.1.1.2)))))

private theorem closed3 : ClosedState 279 (0xc0005100000000000000000000000000000000, 0x9ff8080010000000000000000000000000000) :=
(b 121
(b 154
worker1.1.2.2.2
(b 100
worker2.1.2.1.1
(b 94
worker3.2.1.2.2
worker1.1.1.1.2)))
(b 115
(b 145
worker3.2.2.1.2
worker0.1.2.1.1)
(b 109
(b 119
worker1.1.2.1.2
(b 125
worker2.2.1.2.1
worker1.2.1.1.1))
(b 119
worker0.2.2.1.1
worker2.2.1.1.2))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closed0
  · exact close_prescribed hq (not_goal ha) closed1
  · exact close_prescribed hq (not_goal ha) closed2
  · exact close_prescribed hq (not_goal ha) closed3

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1.result
