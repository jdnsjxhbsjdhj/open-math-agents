import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3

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
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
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
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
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


lemma br {s : Nat × Nat} (p : Nat)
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

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 9 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 279 g j c s)
    (ha : Bit a (560 * j)) : Bit (unresolved a s) (560 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (560 * j) = true from ha]
  cases eq : (diffuse 9 (Nat.land s.1 s.2)).testBit (560 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 (Nat.land s.1 s.2) (560 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 279 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 279)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 279 c true j r) (hb : Fact 279 c false j b) :
    StateOk 279 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_512 (by decide : 279 ≤ 279))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance (tiles g (low 279)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private def readCell (table : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, bits => (0, bits)
  | fuel + 1, node, bits =>
    let entry := (table >>> (21 * node)) &&& 2097151
    if entry.testBit 20 then
      (entry &&& 511, bits)
    else
      let child := (entry >>> (if bits.testBit 0 then 10 else 0)) &&& 1023
      readCell table fuel child (bits >>> 1)

-- Reconstruct the branch code used by the kernel-checked propagation test.
private def unpack (table : Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, bits => (0, 0, bits)
  | height + 1, bits =>
    if bits.testBit 0 then
      let (cell, next) := readCell table 24 0 (bits >>> 1)
      let (left, leftLen, afterLeft) := unpack table height next
      let (right, rightLen, rest) := unpack table height afterLeft
      (1 ||| (cell <<< 1) ||| (left <<< 10) ||| (right <<< (10 + leftLen)),
        10 + leftLen + rightLen, rest)
    else
      (0, 1, bits >>> 1)

private def cellTable : Nat := 0x40016a001e1000e13daf64000f8f5bd47b9e98002c1e879e0014d000b58006d40007e001fc789e1800711e077cf1bbc791dd3caee1e676e000c500047800491d875cecbad000d480078c0044a00022749d1800839d073e0020b000ff39ae61ce72e0003d0000d80000c00426002270010f38ae21c670ce3b84721c1392e04003f60002e6f9bd37ede1ca6ece9b74751b9800519b86de001a500033800184000acd9b646d1b136ad81b66bceab5c769ad80063c002ecd5b55000ca8004f4001c0d3b4c6a1a58004b9a468cd4b45000ba800391a067e001ab0009c800734003b2000406699980009c00054cbb2d000fb32aca19864ccdb246719133ac8400194c7b1c6798d342c61ac62e00157000c9312c44002ba0008b0003f30ac218660cc3b05000ad8005b9805fe000a1000748001797c5ee001a05e9792fabc17e5dcc0aed000a180069c001d8b9ae45d17180054c00308b7adc5c16d8005240022200053000ef8001c16859cb4acd000dd2cab216a58cb5ac50004a8001ec00108afabc5815d2c2ae16c56cbaab46295980061c00304abaad00066800234001f4a9aa4551512aaa840023e00059000248008240042a0021900000292a4400438a3a8c52945296a2400038a1a85000ee282a014c4fca6a7d0002a27a9e4000d20010d000188007b1384dc9ca6c4e9352769a14e4ce000a50004e800219304bc98a5c4c92d29e964002c6001804a92980053c003aa000630002524a9212648e000984892124e9012847e000f70005423a8e400182001b10002e2328c4001d6000744591522e8a11a44c8da2447911256884002fe000f24390d8006640022e00045001038000b10841e00202419058007c10440e00046409012128010a3fc859fd000af1fa7e10c3ee000b7000cf1f27c4001c60013b000f41ea7a0f63ce000883c8f180067400120779dc3c0ed1ee760fa3ae00165000691d27440036e001e5000ed1ca720e638e00188388e1800248e037e00081000d9800208dc36c6e9b4378d91ce6c0ea35c879ac560d580039c0027e0004e348d1800094004086799d000f719a6640028a00012328c9800034000086398c320c58008a40044461984310c18008840002c5f97d0000a800040bc2ec5e974300b980085c004005b96c2e0b51965a4003a059964340b18001b0b02bc6995d0004b800298ac2ac569550005c800288a829e001c900021800190a428c529450003c142504002c2001c02789d13e4e0a626c54935000bc8006f4000d44b92c260958003209424e001910009b8006309023c4891d000b680074c0037045915000288007d08821e0003b0000f10a424000320000700115102400821fe0020c1f87d1063e400066001eb0001c0f23c07a1dc3d8ec218751123a08c1cc468e4248711323840017e000d41b86d80037c0035e001ac1a8698002a86819c358cc1b06580030c002d0318c5000b98005c06017e0009b000378006585c16c2e8b4178590c22c06415c378ad0006d8002c85414e001230003980073c003f2001e61384d8001340006c258941304909e2405011c2888d0006308a2205210e000af000a08001dc003341f87c1003d0821e4001de000f00e839800598380dc1d86c1083580042c003ae001f3000140621840038c1785c0c82d0661640017815855000be0521440031600134098258003702408c13845000d18003d02007e0014a0781d8002e81c06e000ad000bd0320c40013e001cb0002d800844000420000f000050220801203c0981d0001a01a0601402c0a815000df0120401601c0b80c068050420203400c2a80435001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk0 : ClosedState 279 (0x80020b0100140000000000000000000000000000000, 0x248249609e00000000000000000000000000000000) :=
(br 178
(br 94
(pk 5 12 0x4bfa27eb9376a17d6bac86f0a6d3f27fc9bfe6f)
(br 121
(pk 5 16 0x6f68bfe6ad745b7c85928e50c8d22399b1cf2611810f7c26f96915ff35aa55c9)
(br 106
(pk 3 3 0xc9fb72eb64f)
(br 181
(pk 0 0 0x0)
(br 113
(pk 4 9 0x20bfdfbd36921a6d924f00503)
(br 77
(pk 5 14 0xca45550b5da5d611f0b66571cb8486ff9bd368b)
(br 82
(pk 4 10 0x17d9495ba8153a0de182da64f)
(br 73
(pk 4 10 0x1926b6ead279974abe2fa5da23d)
(br 209
(pk 5 16 0x1ae61b3513539ac0140c160286ebd32a5f240340cee3d)
(br 119
(pk 2 1 0x16e5ab)
(br 111
(pk 5 15 0x6888b5c8200bed3767895d67d033b9ae43d63d186d17d9ddd7be81)
(br 79
(pk 1 0 0xa7)
(br 146
(pk 4 4 0x5a624b3874911e3d217b3)
(pk 5 15 0x9e89e572b4374dd4ad5900c0117fa541668c0cab77fd20b384ee234e55ae1ffccdeb))))))))))))))
(br 114
(pk 5 14 0xbffb2db24ae8b1e9ca2642c42d56d6dd2ae6dff35)
(br 182
(br 94
(pk 2 1 0x87ef93)
(br 102
(pk 4 11 0xce5f4da2d93059b3337fcd5d6fb0969)
(br 96
(pk 4 7 0x1a212bd6981f88bf4725f)
(br 92
(pk 3 4 0x5a4ac93f79335)
(br 115
(pk 2 1 0x3565)
(br 169
(pk 2 1 0x11d3)
(br 180
(pk 2 1 0x6aab)
(br 197
(pk 1 0 0x41f)
(br 93
(pk 3 3 0x3edd67711)
(pk 5 9 0x155cca46bd5ca392aca60b3adf7ff1cce749a494d5e4c648ccae01b484de3a641747))))))))))
(br 106
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 181
(pk 1 0 0x5f)
(br 113
(pk 2 1 0x87fd)
(br 119
(pk 1 0 0xa7)
(br 198
(pk 1 0 0xfd)
(br 179
(pk 4 9 0x2fb10049340aadde61b669b)
(pk 5 13 0x1dd0597d0e6f6e80e228100edb77d0354b6b9a6c0105fdffb))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk1 : ClosedState 279 (0x8002030100140000000000000000000000000000000, 0x2482c9609e00000000000000000000000000000000) :=
(br 163
(pk 4 10 0x3c31a625dd57d836bd233eff4d6d9)
(br 179
(br 102
(pk 0 0 0x0)
(br 74
(pk 5 21 0x5e3a326f32e1b85e18e1bbcaec4921584ac6ac628a22e7d36ffa8e9f9a8ce73)
(br 115
(br 118
(pk 1 0 0x9d)
(br 60
(br 106
(pk 1 0 0x45)
(br 120
(pk 1 0 0xa7)
(pk 5 17 0x5ebef7c9e70b441320bcc44c7f673aae7c475611256ca271d73a6cc96471a25c5b93)))
(br 88
(pk 5 9 0x2dad99c20bec52897c30be92258e9571622b66e7462977c6efdb5)
(br 106
(pk 1 0 0x8b)
(br 184
(pk 3 4 0x319ac4d1c2c45f)
(br 146
(pk 4 8 0x14d257b95548191a168852a739)
(br 208
(pk 1 0 0x8d)
(br 173
(pk 2 2 0xaa628d)
(pk 5 19 0x620566a0627ecc4d30da214925ced5995f331d52989e6cb8529c9bf1d7265b51601)))))))))
(pk 5 15 0xc6d515883a4b2d6568b234d5fd364b3df0aae75da6ca8b2baaf1b993c6718c745f))))
(br 155
(br 192
(pk 0 0 0x0)
(br 210
(pk 0 0 0x0)
(br 222
(pk 1 0 0x31)
(br 196
(pk 1 0 0x63)
(br 208
(pk 0 0 0x0)
(br 198
(pk 4 12 0x319a81fa3f7fcee8727a2c45ce8be3153)
(br 176
(pk 5 16 0x9b656ef17d0a40178467640487e72417fcd49e5763)
(pk 5 14 0x1fabb19dff3503f73a3fa99fa5f105bfe4895cc9ecad0e41))))))))
(br 119
(br 74
(pk 4 7 0x1c3766a158f47f93c67)
(br 114
(pk 0 0 0x0)
(br 224
(pk 5 13 0x63708bebd7f05cee8fb5d165333577366a6b)
(br 180
(pk 5 9 0x19a66d5350791a5d9e394e1501216ef69aadd9547097d168fa7ec6d9b1)
(br 173
(pk 2 1 0xc68d)
(br 80
(pk 2 1 0x4169b)
(br 207
(pk 2 2 0x9bbb31)
(pk 5 9 0x68e347c17274c65f2f6ec292ed1b7aa836f860b8d9fa479adcea3e338fe5f1372a658b))))))))
(br 87
(br 114
(pk 0 0 0x0)
(br 200
(pk 5 16 0xe4c8eae30ad23d3f0ff737fcabe73103f47cd9656083d0597d368739)
(pk 5 20 0x155ae8b2190924e444d9e4c1e82ce69f81fa6dff3547da68d63)))
(br 74
(pk 2 1 0xab4a5f)
(br 114
(pk 0 0 0x0)
(br 167
(pk 5 15 0x1a38d549273416222570bfe9b07bfbbe0adaaecafb44d17306d2edf38e98963e8d)
(br 83
(pk 5 10 0x787f6348d95169fb7cfdfb2a97c63766571)
(br 94
(pk 3 4 0x2562a6c68d)
(br 200
(br 182
(pk 5 10 0x147399aa52bb7e82f55de39897f47f89b64ae3330e91c05)
(br 210
(pk 0 0 0x0)
(br 176
(pk 1 0 0x63)
(br 192
(pk 0 0 0x0)
(br 190
(pk 0 0 0x0)
(br 222
(pk 0 0 0x0)
(br 228
(pk 0 0 0x0)
(pk 5 24 0x7d85ffb1983d5f73e2fe9fea0576fe0ba7eef7fdb2a39ccfd5a33a6caad4aac303f3772b))))))))
(pk 5 25 0x1696bf48da272d7727541d656c40fd1f0adff6ca7e9b51c67352ab99ac731ad363))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk2 : ClosedState 279 (0x88000b0100142000000000000000000000000000000, 0x24a249609e00000000000000000000000000000000) :=
(br 166
(br 106
(pk 4 7 0x432683a4a33a364955)
(br 118
(pk 1 0 0x55)
(br 120
(pk 1 0 0xed)
(br 164
(pk 4 6 0x9bd7df3840b69db444d)
(pk 5 14 0x77e376ad1373efe9bff66241b9d47cc99db929b16e5a3612ff62cfdcad0e47ce1636f91)))))
(br 70
(pk 5 13 0xb6ac16ff956044d25ba98ee1b2b1ac58948a0d0ec7)
(br 235
(br 123
(pk 1 0 0x2d)
(br 120
(pk 1 0 0x45)
(br 92
(pk 1 0 0x32b)
(br 115
(pk 1 0 0x1d)
(br 69
(pk 2 1 0x960b)
(br 106
(pk 1 0 0x69)
(br 198
(pk 1 0 0x11)
(pk 5 12 0x18aad650a8b2ddb21802629631aaed77904ebae8721c164d9a635daf0a0f9eb24aa67))))))))
(br 118
(pk 0 0 0x0)
(br 164
(pk 3 3 0x6fa2cde9b)
(br 74
(pk 0 0 0x0)
(br 64
(pk 4 12 0xd9b8570dfb1a9b5b51f135956883adf)
(br 182
(pk 5 17 0x20a223d60ae1a6e12327f648b445ddaaed37a2dfa4aff9ba772545b5)
(br 198
(pk 3 2 0x18f19935)
(br 204
(pk 5 10 0xb7a9f5aca58261b2420b2578ff523c92254511)
(br 188
(pk 4 7 0xb505a5a067720a3f35)
(br 184
(pk 3 6 0x6bf0e3659242429)
(pk 5 15 0x18db494d5ce924ee8fb2d9231ffdbee7425ace13ba6c290e904decad2c7099311)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk3 : ClosedState 279 (0x88000b0100140000000000000000000000000000000, 0x24a249609e02000000000000000000000000000000) :=
(br 97
(br 139
(pk 5 19 0x134e122bfe2fbc3359af8d8e4a4f1049ec71611ea6fa48449f0369a6cd4debb)
(br 119
(pk 5 12 0xed9bfb02ce2d67d86ba883ae8285ffd279bc43752524aedae4f82cb866f5fb5d1be1)
(br 106
(pk 2 1 0xc6bf)
(br 117
(br 166
(pk 4 8 0x258fb19860e9c2ed6f9e1c7)
(br 233
(br 164
(pk 3 2 0x1a3371ad7)
(br 120
(pk 1 0 0xbb)
(br 182
(pk 4 8 0x7d909e1de2fd259565c95babb)
(br 189
(pk 0 0 0x0)
(br 187
(pk 2 1 0x1e12d)
(br 173
(pk 1 0 0x31)
(pk 5 16 0x1a28fe3414d9a3fda41f3e4340159c4a4d4396d2543aed14c65f2ce81402b679518a988be1)))))))
(br 164
(pk 1 0 0x6f)
(br 189
(pk 0 0 0x0)
(br 203
(pk 1 0 0xfd)
(br 187
(pk 2 1 0x34c5f)
(br 173
(pk 3 2 0xd78ceb8d)
(br 241
(pk 3 3 0x1d6535e9d767)
(br 146
(pk 2 1 0x8d31)
(br 207
(pk 2 1 0x3018d)
(br 178
(pk 5 10 0xe7fac86a0c64a57373ae5cebd339f3af4d68dbd16225ace01)
(pk 4 10 0x86edc6f58474393da2cab7d8f))))))))))))
(br 187
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 102
(pk 1 0 0xbf)
(br 181
(pk 4 7 0x35c069b92cd645c4d25)
(br 120
(pk 2 1 0x27683)
(br 96
(pk 4 7 0x7a22e74a62fb1d7e8d)
(br 118
(pk 2 1 0x1bec7)
(br 115
(br 192
(pk 2 2 0x18fc2c7)
(br 146
(pk 2 1 0x1aed1)
(br 182
(pk 1 0 0x63)
(br 228
(pk 2 1 0x37d67)
(br 164
(pk 2 1 0xb6b1)
(pk 5 16 0x1a2df317db752bc28d856c305664e27852d2d8266bb848225ed129344b12f7efcbf87))))))
(br 61
(pk 3 4 0xd3d44464e1)
(pk 5 14 0xffca5c245820eb1c968512c97744bbeea2ff056bd229e31efd68971e75d7))))))))))))))
(br 117
(br 146
(pk 5 16 0x16bad16dd656269add5be4a4f22a051f5d8ce8d)
(br 198
(pk 4 9 0x2171baa1dde68917fd4ad02bb)
(br 118
(pk 4 6 0xc733ff31f7d549e75d2b75)
(br 49
(pk 5 14 0x87fa45636488b069d856c7385ff27a05368d)
(br 57
(pk 4 9 0x46bfe3be30537e86829bfa6817555)
(br 33
(pk 4 10 0x1071f3592555ff7523e951a9beb)
(br 177
(br 95
(pk 1 0 0x2d)
(br 82
(pk 4 9 0x2d8fd0da5be61a1d064a224f)
(br 166
(pk 3 2 0x30f35c287)
(br 180
(pk 4 6 0xd6cab664bc7c45768d)
(br 241
(pk 2 1 0x32afd)
(br 190
(pk 3 5 0x12cc331d1d0ca645)
(pk 5 10 0x42da209b2a1680eab7cfb2251d3f18d3fb37d0c82bb29b2a8a23e6b5c3c6cd68b2abbef)))))))
(br 95
(pk 0 0 0x0)
(br 201
(br 182
(pk 3 4 0xdbdb63bfe86fd)
(br 187
(pk 3 2 0x28edf20fb1)
(pk 5 16 0x3a8fd1f73ec6d3bf31fb330cd663cac293752a1cc6432583a14d1c21b7f1a78a3b1c7)))
(pk 4 6 0x3452e63fd63aedb663bf))))))))))
(br 102
(pk 2 1 0x1145f)
(br 119
(pk 1 0 0xdd)
(br 82
(pk 1 0 0x77)
(br 72
(pk 2 2 0x1bffadd)
(br 115
(br 164
(pk 1 0 0xd7)
(br 146
(pk 2 1 0x11add)
(br 182
(pk 3 3 0x4addd26e89)
(pk 5 11 0x2d1173a326a4f636d4a6b73a8fa91d95ef904c6dd124ec0ed1fb463d745))))
(pk 5 17 0xbfaab4676c450e4a4f1ae9af516acd027f3892467))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk4 : ClosedState 279 (0x8800030100140000000000000000000000000000000, 0x24a2c9609e00000000000000000000000000000000) :=
(br 155
(br 102
(pk 2 1 0x102d9)
(br 181
(pk 4 7 0x737346d94588a5dbec7)
(br 82
(pk 4 11 0x1e98c16e66ac9388cec76993c5f)
(br 91
(pk 3 3 0x1c37e43a38d1d)
(br 87
(pk 5 17 0x8429778f4d7770150366fe93cfd464316e5a04d4cbc6aac9)
(br 93
(pk 5 16 0x65b65290dc7acd76b7d5f5e8c85375fef5219d5be6b8c47559281)
(br 121
(pk 4 8 0x7fd196aa8b87978cd12218eeef9a9a2e1)
(br 119
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 79
(pk 0 0 0x0)
(br 106
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 136
(pk 0 0 0x0)
(br 114
(pk 1 0 0xfd)
(br 92
(pk 5 9 0x6fec97c97f4fdef11dfb19fb9aff8ef46e1)
(pk 5 11 0x1c25f2338e5b3582ffaf5d5030ff38596b41b))))))))))))))))
(br 161
(br 207
(pk 5 16 0x20b4a4665892d19cd6715664f73ecd5d905e56ef17d35)
(br 102
(pk 4 10 0x129258a065a339aaceef0955)
(br 199
(pk 4 11 0x39f3b9ad558f279553b8d36c050e2f89)
(br 111
(pk 4 8 0x8909cd8a0b336f4b4d467)
(br 143
(pk 5 17 0x624a8d05914de26a063271cb2b38fb9d385be6a87248ce4f)
(br 123
(br 114
(pk 3 4 0x20b6207cdb442b)
(br 94
(pk 1 0 0x6f)
(pk 5 13 0xfe45a214b16567f18564310e1c0a7f51982dd31c16e6ff8c17310e39b01e46c5365f)))
(br 210
(pk 0 0 0x0)
(br 117
(pk 1 0 0x63)
(br 228
(pk 2 1 0x245f)
(br 187
(pk 2 1 0x8e3)
(br 101
(pk 1 0 0x73)
(br 97
(pk 4 9 0x94d6e7ff58a3f1af19cc9d1ffc3)
(br 82
(pk 1 0 0x19)
(pk 5 11 0xdd08a139feace6577f9dcd23b8ee8ff4c7badffb234e3c044862961ce7e3f236fb85))))))))))))))
(br 146
(pk 0 0 0x0)
(br 166
(br 123
(br 111
(pk 2 1 0x732d)
(br 119
(pk 1 0 0x2d)
(br 102
(pk 1 0 0x2b3)
(br 94
(pk 2 1 0xe12d)
(br 82
(pk 4 6 0x1faa2c56d69c2eb21)
(br 74
(pk 5 16 0x1cf77459ab86eb21346b377a7e3d25888ff3f5c212ed69)
(pk 5 9 0x775b6e39a5a065b9112e7e6e9c281d6625359a7e0f23eb1c30611c7)))))))
(br 179
(br 82
(pk 1 0 0x87)
(br 102
(pk 2 1 0x96b3)
(br 106
(pk 4 7 0x73f0e4add65248956d7155)
(br 118
(pk 1 0 0x1901)
(br 120
(pk 2 2 0x3fdffd)
(br 180
(pk 5 13 0x3b852b7fd55458e1dd2070e38488e7b641aeaaccc3)
(br 110
(pk 2 1 0x32b63)
(br 200
(pk 4 10 0x1cd95e1b6485c273ab5bfc70b2bfbaab3)
(br 228
(pk 4 14 0x37df611d8f4fcee41134131932d4690d25b2b)
(pk 5 10 0x737eb1e773890f3e014e7d86259876d6566571c6268c33f7291b84b787))))))))))
(br 102
(br 111
(pk 0 0 0x0)
(br 99
(pk 3 4 0xedca70ab320bfb)
(br 98
(pk 2 1 0xdb25)
(br 174
(pk 1 0 0x259)
(br 143
(pk 4 9 0x4bca4a61cfeed82c9b339c53f35)
(br 145
(pk 0 0 0x0)
(br 91
(pk 2 1 0x1bd1f)
(pk 5 17 0x7da1f28b63ef088f47255f1fe772110f59b1c969b338921e82c44c9708840635eb))))))))
(br 74
(br 122
(pk 0 0 0x0)
(br 119
(pk 2 1 0x12f1f)
(pk 5 13 0x4d5bb9d63dbfc5f5f6f330c9b4a4df68dbea479a36ce3ba223241ab86ed1fe9b3bb53af2b)))
(br 228
(pk 5 10 0x8fa503bcf98675cd128753f2d7de6bccf889cdc24de56c9)
(br 95
(br 164
(pk 2 1 0xb735)
(pk 5 13 0x94e6d90e8267d3b49be6b4d2c53624345b43ac33352461db96d47c1de7cdd268d72b))
(br 82
(pk 2 1 0x195adcd)
(br 64
(pk 2 1 0x53c61d)
(br 178
(pk 3 3 0x96268747d)
(br 200
(pk 4 8 0x42d5079688a0b4b363df6e1)
(pk 5 20 0xfdd90afa2faca7320bb3aaf6a8e5a14a7edd03f31623c8681d61adcdf311379f)))))))))))
(pk 5 10 0x20b2370d677682ccade6591a184f37e5feb114fc2654166f8d3af596e417ff73)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk5 : ClosedState 279 (0x8400030100144000000000000000000000000000000, 0xa4a249609e00000000000000000000000000000000) :=
(br 164
(br 182
(pk 5 18 0xb6da966159d7d678e73f19b2455e74b6be73a0fc64c72170070d1c97d1258605d4de1)
(br 181
(pk 2 1 0x176cb)
(br 228
(pk 5 11 0x325598c4bcbbf09050e3fc011bf2c26e298a1755)
(pk 5 11 0x7de4d66aa0ace3faa39ccd49a2fa04c92c31ae7954262ffd3981f924962fa0e82eebdf))))
(br 186
(br 120
(pk 1 0 0x4b)
(br 228
(pk 4 10 0x176b5bd069f91aa9fcd5be61b9f)
(br 196
(pk 0 0 0x0)
(br 187
(pk 2 1 0x176df)
(br 197
(pk 2 1 0x7790379f)
(br 106
(pk 2 1 0x1bb901)
(br 212
(pk 1 0 0xbb)
(br 88
(pk 1 0 0x2d)
(br 188
(pk 1 0 0xbb)
(br 264
(pk 4 5 0x377340bef8481f3f2d)
(pk 5 12 0x27ed57d41670eed928fd1a6f8ad23dc9bccf99bba96259763ffc212df4fc8fc3)))))))))))
(br 180
(br 111
(pk 5 14 0x216fcfc2728360f634b3afa39977a24f8a6c4d5cebccfdb4c37d8250fc96e348c21d3cb)
(br 224
(br 54
(pk 2 1 0xbb09)
(pk 5 12 0x39332e494dfcdef08cb757a49fea6cbb13e63940faccc99fb45be39914b26e8c76fe89))
(br 102
(pk 5 13 0x85b662e4c8593e417476ca9a62d661238e59fc7d)
(br 209
(pk 1 0 0x137)
(br 181
(pk 2 1 0x1e7f)
(br 188
(pk 5 14 0xfd7119c80a0b079193a972342eb681fbccf8fadf)
(pk 5 15 0x3474dfa7365393dd64a0b23078e2d49266bf887e7d6fbc3)))))))
(br 228
(br 234
(pk 4 11 0x131adb31655764b1885d541d3149a41)
(br 244
(br 179
(pk 4 12 0xfbb86014fd4c3c5e67c8340b93566b64599d7d0756d)
(pk 5 14 0x469cfdb79f7b6639aa68de4d23f413efc2c7adaf336cdfae5c397))
(br 274
(pk 1 0 0x2f)
(br 111
(pk 2 2 0x268753f)
(br 212
(pk 4 11 0x1d469be9fc5638c8f01d763fc9d41f2f41d6f)
(br 74
(pk 3 2 0x6f5d82b71)
(br 84
(pk 5 13 0x13f38abef320e684b151a21f83f47e38b1169ca0b72607fe9c72c1783ffb)
(pk 5 13 0x20cdb30d96b68943f075c49d784bd2f20ce246fb6f10feec0ea7e1775b))))))))
(br 196
(pk 4 8 0x37a490fcb5bacc6b6d659fa132db54b5bcd)
(br 198
(br 212
(br 88
(pk 2 2 0x2edc41d)
(pk 5 17 0xed17b35f6cb785e1a0dba9f9f613079e1912d6eec4fd779016ff65a74dfe779662743a6ed5))
(br 84
(br 121
(pk 3 3 0xaa0f1fe2999)
(br 94
(pk 4 8 0x1fe59b2dda26fda1e24717b442b)
(br 88
(pk 5 11 0x678a5e6f5e212812ad66cb2dbfa6560732c387f91)
(br 76
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(pk 5 12 0x7fd5d9bb9d908c83cab96ed107e7632ed3191d3418e4ddb95faef2f156edc9d1cd36f))))))
(br 151
(pk 4 8 0x1da0e9c5f67f5d9882649)
(br 179
(pk 4 9 0x27774460ce2fb768261ad9776d3af2b)
(pk 5 13 0x126ca49bb4b9e1ee83a68eff111c5b2cd623c1d39a8ed37f32e0c4943f0e3761755)))))
(br 97
(br 212
(pk 1 0 0x71)
(br 252
(pk 4 11 0x960b6abdac6dfef0d95237585283)
(br 178
(pk 1 0 0x4b)
(br 234
(pk 5 14 0x46dd83683eb39a21d27536f0cfecabad23d2c29)
(br 44
(pk 4 6 0x38febf993764e9aa0b55)
(br 224
(pk 4 10 0x1fa0bbcd1f9c4aceecde37c1852467689)
(pk 5 17 0x45f25fa5a7e86ce617c169b6fa59091aa891c91fba2ee769b4e8e3067f)))))))
(br 94
(pk 5 13 0xca0aaccdffa0f1be96fe7ef84df0b8ff7ac93932f2b3bb35)
(br 72
(pk 1 0 0x83)
(br 84
(pk 5 13 0x3f7f5be566b554abd6121fe8343afb03f1fa2fed09cac5d9938d16bec64dbe9b43f63)
(pk 4 14 0xb5bad775aec24015667f3790fc64d1a62fb)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk6 : ClosedState 279 (0x8000030100144000000000000000000000000000000, 0xe4a249609e00000000000000000000000000000000) :=
(br 164
(br 209
(br 110
(pk 0 0 0x0)
(br 208
(pk 0 0 0x0)
(br 201
(pk 1 0 0xf1)
(br 82
(pk 2 1 0x27b93)
(br 161
(pk 1 0 0xfd)
(br 224
(pk 0 0 0x0)
(br 198
(pk 1 0 0x195)
(br 187
(pk 4 8 0x6cd8770c64c8a2fa41a91eb6a3f)
(pk 5 14 0x2360b6885640d0d6d864502da47882f3e3ee4dd6b6a1ccf6b20bbb)))))))))
(br 161
(pk 4 6 0x65626a9b3baa811cb37fe9ceb3)
(br 186
(br 226
(pk 4 7 0x155599ab2d88f5b5a2df)
(br 123
(pk 2 2 0x9f98ab3)
(br 197
(pk 4 10 0xdea74fdc9aecd557ed9426e4ab3)
(pk 5 16 0x6fa0b0d9248c4b4f7fdc9aed36a6b2463e0b27b934697ae18de456a356fd51cd933f))))
(br 62
(pk 0 0 0x0)
(br 198
(br 74
(pk 2 2 0x6f72d1)
(br 123
(pk 4 9 0x7e8cb92172615bfe8291a0b)
(pk 5 13 0x4725b82c460b5d8c68e9dbbcde771bc9fa631737fce23f5cb52f)))
(br 111
(pk 5 11 0x1a7be4f6b6583611c6e889d24eec1172d4bbd704577a277659aa9abeeb)
(br 98
(pk 2 1 0x5efd)
(br 139
(br 173
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(pk 5 15 0x1971b86ae19acbd952179847758cab4e5e8a3f2494c221e8c9ace25eeb079bde65321fd))))
(pk 5 16 0x32439004cb1fb69abe3d6492423c9aec32e26a46fe979f62f7e8c5bf2c5bff)))))))))
(br 184
(br 200
(pk 0 0 0x0)
(br 207
(pk 5 15 0x3b4ded9312b9adbeca83a46c4c6f2f90b24a1cfe77)
(br 192
(pk 5 14 0x3045fe731e738e5bec0148f0478713411eedaec54fd1a2f)
(br 179
(pk 1 0 0x1d)
(br 212
(pk 3 3 0x496cd9eeb)
(br 169
(pk 2 1 0x11ae7)
(br 120
(pk 3 2 0x326ec6fcf)
(br 198
(pk 2 2 0x67e331)
(br 190
(pk 4 11 0x231af36280a8985242d0e81b66cf)
(pk 5 14 0x35cbd2cded98d6cc95d67581b8faae790b33e1cc68455e7772b95592c5911416ebbb))))))))))
(br 182
(br 64
(pk 2 1 0x39f2f)
(br 143
(pk 2 1 0x5553)
(br 110
(pk 0 0 0x0)
(br 197
(pk 1 0 0xbd)
(br 145
(pk 4 12 0x65a309b7f9ac2392d7a491eb283dc4cbfd)
(pk 5 7 0x12fae226fe9453726972c5ee276e567e895cef44b9b))))))
(br 155
(br 90
(pk 5 22 0x37c658ad305a05cf986125324a3e268e755069f889a25f235db2c9e71)
(br 123
(pk 4 8 0x2a82fb2e22d229b416a727f9e2f)
(br 119
(pk 3 3 0x46bb29a0b)
(br 102
(pk 1 0 0x20b)
(br 181
(pk 2 1 0x5509)
(br 74
(pk 3 4 0x67f466a735)
(br 145
(pk 3 2 0x128c53fb)
(pk 5 21 0x1becfaae69b2788908e6b41706c29778cceec5539fa8c82f9306528bcbe6a71))))))))
(br 151
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 169
(pk 5 21 0x389cd1fb6682d0aca2bb3c367f44dcea7e8705ca62f9bd76d364bacc3)
(br 192
(br 234
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 121
(pk 2 1 0x8e3)
(pk 5 17 0x3f59e9b3883d05956b310c0f3b669b6cb3cb58a61bbd3fcb39f9d0279d4c11ce376c9))))
(br 196
(pk 0 0 0x0)
(br 179
(pk 3 4 0x566a6cb10feb9f)
(br 181
(pk 0 0 0x0)
(br 188
(br 186
(pk 1 0 0xef)
(pk 5 17 0x1fa71cb7127d4cab03786c5e1779a81f8b7198cfa37b67ccf8c577b373e27d77a273a7b2b))
(br 173
(pk 0 0 0x0)
(br 185
(pk 0 0 0x0)
(br 191
(pk 5 11 0x3935327c639ed13666665e377a508e6793ed9847aa0779f)
(br 161
(pk 5 15 0xeb56627eccdb3cd41721f93c1d38b191368bc396299b79fb214f65e1bb51c9f4a3b9bf9f)
(pk 0 0 0x0)))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk7 : ClosedState 279 (0x8000830100140000000000000000000000000000000, 0xa4a249609e04000000000000000000000000000000) :=
(br 113
(pk 1 0 0x20b)
(br 82
(br 106
(pk 0 0 0x0)
(br 94
(pk 0 0 0x0)
(br 136
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 92
(pk 0 0 0x0)
(br 110
(pk 1 0 0x73)
(br 120
(pk 0 0 0x0)
(br 210
(pk 0 0 0x0)
(br 117
(br 83
(pk 0 0 0x0)
(br 118
(pk 1 0 0xa7)
(br 91
(pk 0 0 0x0)
(br 88
(pk 2 2 0xd9cdd1d)
(br 146
(pk 4 13 0x3359ec5219dcae83e9744d7662e7ca6c9)
(pk 5 15 0x34bfe577850a425e9964e36398a26bf43ba8ca82e41a07e336ca47a26d683ef0bfe2b))))))
(pk 0 0 0x0))))))))))))
(br 197
(br 181
(pk 0 0 0x0)
(br 117
(br 114
(pk 4 11 0x8325b19bf6e332bb35ff45a76cb11)
(br 121
(pk 4 8 0x2fd54bccbea5bab9df2d8ce4323)
(br 105
(pk 2 1 0x19643)
(br 110
(pk 2 1 0x2df1ad)
(br 180
(pk 2 2 0xaaeacf)
(br 123
(pk 2 2 0x5efd63)
(br 183
(pk 1 0 0xc5)
(br 178
(pk 5 14 0x14eb69fe0db9f6ead6955312dac05e6cfeb0a42f028b556063599847)
(br 200
(pk 0 0 0x0)
(pk 5 15 0x1796743d30158aebcf01cdf17aed927f42269d592d219cbe1c2f8f96fff2fccccf2f847))))))))))
(pk 1 0 0x63)))
(br 166
(pk 0 0 0x0)
(br 164
(pk 4 10 0x32d76cf38a76813c34e6a338bd3f)
(br 119
(pk 2 1 0x19ea7)
(br 102
(pk 4 12 0x16f9e49409fc95553f19ce26aef31)
(br 106
(pk 1 0 0x55)
(br 118
(pk 1 0 0xcf)
(br 94
(pk 0 0 0x0)
(br 136
(pk 1 0 0xd9)
(br 117
(br 192
(br 151
(pk 5 17 0x1559fda15986ff81fa3e7705cc5a62694c5f44d0e4f)
(br 175
(pk 2 1 0xfdcf)
(br 111
(pk 1 0 0x73)
(br 91
(pk 3 2 0x1873beaa7)
(br 180
(pk 3 3 0x5f33fadf)
(br 200
(pk 2 2 0x2dc6dd)
(br 228
(pk 4 8 0xcb67dbbfe732bbede6a7)
(br 242
(pk 4 4 0x2df2dcd3d3b8e90c17)
(br 74
(pk 3 3 0x636ffaa7)
(pk 5 11 0x29d9eb58c7ad29d83ff1a76962211c9e3167e3cb59c0123aa6c52de9c1730c53effd))))))))))
(br 195
(pk 1 0 0xa7)
(br 198
(pk 2 1 0x4911)
(br 169
(pk 4 12 0xcd6cc0505dd4c34b65347e09924942b)
(pk 5 19 0xfe82ed75116fb659fb3249d63e0b9dd8a6cd8667ffcdf531fd293d0ecb)))))
(pk 4 11 0x18a563784664345a9db22fbed3f)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk8 : ClosedState 279 (0x8020030100140200000000000000000000000000000, 0xa4aa4d609e04000000000000000000000000000000) :=
(br 164
(pk 5 15 0x1fac5a49ede452b82e817794c5f54eaa3f58e580233)
(br 118
(pk 2 1 0x55cf)
(br 102
(pk 4 9 0xcf62941d2d59d4e4565bbd47)
(br 207
(pk 3 3 0x21f92b664f)
(br 195
(pk 4 8 0x189fc948a008beb9f75847)
(br 74
(pk 2 1 0x475e1)
(br 192
(pk 4 10 0x79d3b2a0ba262692914c4cf73cb)
(br 209
(pk 5 11 0x6db373ecd11c62fa55dd33e6c7ff1a2626bad37cb33e3a4f)
(pk 4 7 0x123f2d13317459bda2dbda4f22a53b49add)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk9 : ClosedState 279 (0x8000030100140200000000000000000000000000000, 0xa6aa4d609e04000000000000000000000000000000) :=
(br 166
(br 177
(br 123
(pk 1 0 0x2b)
(br 195
(pk 4 5 0x18d0f9ac65e2ed2d2897067f)
(br 200
(pk 3 5 0x18cde4147e64e3ecf)
(pk 5 13 0x19e2f7984743467e132b8f8c986767934e7d23d881e9467a1f8c9d523e30ea874f0e3))))
(br 182
(br 180
(pk 4 8 0x176227f68bb5fa03a3ecb)
(br 84
(br 178
(pk 2 1 0x7da3f)
(br 244
(pk 2 2 0x19e3eed)
(br 66
(pk 1 0 0x43f)
(br 200
(pk 1 0 0xbb)
(br 232
(pk 0 0 0x0)
(br 123
(pk 2 1 0x656c7)
(br 88
(pk 2 1 0x31e9b)
(pk 5 18 0x2db76d37ea0aaa43f28eb4835ceacec524b7402d8a96617cf0bcb77f96d6263b3e3e67bf447))))))))
(br 178
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 88
(pk 0 0 0x0)
(br 111
(pk 1 0 0xc7)
(pk 5 18 0x2f51ce633884db0db9319c7f093a65bb2490fcbb33b773c9bea2fa7db0cfd3e98e073c217)))))))))
(br 197
(br 82
(pk 5 15 0xa72b3df6cadf53fdba924fe4a1483a5e3369845ccead320b74c36699cedcb)
(br 98
(pk 5 16 0x1797b4d675519b15fb8f08e4105dda5b875e663f199ebb4392f74b717a5)
(br 110
(pk 1 0 0xb7)
(br 100
(pk 2 1 0x19ebb)
(pk 5 13 0x1cfdbe794dded3538dd33acf904bccfaa3aeebbc5ee6cb32c87fa6317aa81cbb49)))))
(br 164
(pk 5 16 0x650d64b6cc5ae159cadc786ccff3e7717d37fb0c1d62b2c4d)
(br 186
(pk 4 13 0xc319de66226ada8fc92bb51c8692b202cd)
(br 185
(pk 2 2 0x756edf)
(pk 5 14 0x3b4869862f73a158c696f0e6b9f12c38ce2684bdb30e3e63b703c82c7be19c96b7d7)))))))
(br 177
(pk 5 19 0x3c24f6566b62bed0eea7ec7e0ba3e32645135a466a7004efaacb)
(br 182
(br 208
(pk 0 0 0x0)
(br 123
(pk 3 5 0x6fb77780262fb)
(br 115
(pk 3 4 0x1a2c356d5521)
(br 111
(pk 4 10 0x19efb19d2492c451f5d976225bde6233)
(br 174
(pk 1 0 0x29)
(br 151
(br 246
(pk 0 0 0x0)
(br 118
(pk 5 18 0x21a47f365c3d994c057865297699165a283e2fa6b3bffcc331198b701)
(pk 5 16 0x45c7e61bbcee03b4d2926d6926269ff41a5dd1d70ccafbcf1dc1f913a7)))
(pk 5 16 0x21f8bea3600914c72866b46f11d9581fbbda67747d4e73)))))))
(br 174
(br 210
(pk 2 1 0x52cb)
(br 175
(pk 2 1 0x41bff)
(br 102
(pk 3 5 0x655a96d4728f2cc67)
(br 232
(pk 2 1 0x7365)
(br 187
(pk 5 12 0x65e7e7b2ee1802574080eff98f733f63f03ca3e531112ddb09f9fbec9)
(pk 4 8 0x29a7e590502ffbcc27c0ca7a2c59))))))
(br 123
(pk 2 1 0x1ffcf)
(br 223
(pk 3 3 0x5b4ce5e17f26c5)
(br 244
(pk 2 1 0x6f6ffb)
(br 198
(pk 5 20 0xcf7db6c1ed11c344de6fd0cf6dcf04ce6c53bb781f9ad54077851f)
(br 115
(br 197
(pk 5 12 0xbccef0a3a33629188845263ef3e3e8133ea899f)
(pk 5 11 0xc053df667396f2362ae19e7e112e8e22d510d3e796d2f))
(br 119
(pk 5 14 0x73e8f83ad15b595fd8d3fb57e3f17aec1d35a3a867c5f4c305c66ef3bfdc4c07)
(br 221
(pk 5 15 0x1b79dd90aaed9048b9464b45f5a6ef070e3f1bfecbd1f)
(br 210
(pk 4 12 0x6de8d531cf3ed0417475768995d23d8a45)
(br 151
(br 184
(pk 4 8 0x5a6b6d83acad13551103f)
(br 111
(pk 4 11 0x4a73cd133a618527705cae89a4780e33)
(br 121
(pk 3 4 0x33cae61b4467)
(br 207
(pk 2 1 0xcffb)
(br 100
(pk 3 3 0x1279e787666b)
(br 110
(pk 0 0 0x0)
(br 136
(pk 5 14 0x1bde17da9dde1486741015ae7705cc31995dff)
(br 114
(pk 5 15 0x3473d4e05b6ccc32b908565b5aceee4c930cfff39353852ef3191e8b)
(pk 5 10 0xcf37b473ccfca673b9c9f8473161599e0fcc3)))))))))
(pk 5 18 0xcf5d8e182e6190914f08ced641b9ca2fa5a3314ea99fde7d988be9ce1da632a7))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk10 : ClosedState 279 (0x208000030100140000000000000000000000000000000, 0xa4aa49609e04200000000000000000000000000000) :=
(br 82
(pk 2 1 0x6eb93)
(br 146
(pk 2 1 0x2b365)
(br 113
(pk 5 19 0xcf57f3c66eae7389fda5dac794926391fd01c2f6a4f7fd3f55)
(br 123
(pk 5 17 0x7ed66c57eef46b4de176a7e2ff7519fb9eff9556b64454ec7)
(br 115
(br 164
(pk 3 5 0x6fcf33efd167233)
(br 176
(pk 3 5 0x97752c9dcab9511)
(br 188
(pk 1 0 0x25)
(br 118
(pk 5 20 0xe7c1eaa2fab68268d0165b7f959bcc332b88c980e6a4f6ccd645)
(br 195
(pk 4 10 0x6fb1b351f094683ad99ac8a4f)
(br 223
(pk 4 8 0x14eb36a17c7d8d1a4f6ccd645)
(br 179
(pk 2 2 0xd51acf)
(br 184
(pk 1 0 0xcf)
(br 182
(pk 1 0 0x63)
(pk 5 11 0x7f134d45e634b3ce9d0e8f93d9ebfcf18ef83a836cc2f0367ff0e3539249f944b6b))))))))))
(br 114
(pk 1 0 0x55)
(br 145
(pk 1 0 0x67)
(br 99
(pk 5 14 0xacf6c968711199c6fd8e5fb9c677643539bda41e49)
(br 101
(pk 1 0 0xcf)
(br 166
(br 94
(pk 1 0 0xdd)
(br 120
(pk 1 0 0x4b)
(br 111
(pk 5 18 0x1958b9f7843a5e9fb34dfcf31ad19c4b326fb37ccc244bcacd4acd9f8e34426b32b30ea3)
(pk 4 7 0x24d56d67b1b3413193))))
(pk 5 16 0x1c8aa17bb8d45b7d0e8e849558b34fe5da56eb1d662f)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk11 : ClosedState 279 (0x8000030100140000000000000000000000000000000, 0x200a4aa49609e04200000000000000000000000000000) :=
(br 178
(pk 3 2 0x97d56d71)
(br 146
(br 180
(pk 0 0 0x0)
(br 186
(pk 0 0 0x0)
(br 179
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 123
(pk 2 1 0x2351d)
(br 163
(br 139
(pk 1 0 0x67)
(pk 5 22 0xcad983c5df5d920b1e494db5d2f95a6c98d364ce852ef44bb6b047876e9fa5e4f2355))
(pk 0 0 0x0))))))))
(br 114
(pk 0 0 0x0)
(br 161
(pk 3 3 0x6de7a3acb)
(br 98
(pk 3 4 0x227d5eb648a67)
(br 102
(br 145
(pk 5 17 0x23fc9867899aafd3ed311d662691a92223fd9a0e9c84b3ccbdb)
(br 113
(br 90
(pk 0 0 0x0)
(br 136
(pk 0 0 0x0)
(br 192
(pk 1 0 0x65)
(br 111
(pk 1 0 0x45)
(br 151
(pk 4 10 0x4dafcd40300bea72a73250936e28769)
(br 67
(pk 0 0 0x0)
(br 163
(pk 4 10 0x196f337e4a0f8ce653d329911d6e53)
(pk 5 9 0x2fccedf3f19ede665fdb8dfda37bfe488d3384bb4e56e3fe9c47f299))))))))
(br 163
(br 74
(pk 1 0 0x65)
(br 182
(pk 5 16 0x1e6d717af11be2c6a9729a30aab926492b16b37fc071117f59924acc8a31be9c9bcb)
(pk 3 3 0x656cc8ab7)))
(br 90
(pk 5 18 0xde675ba8e7104d1b4c669da0e2f5ea6dae32496555)
(br 93
(pk 5 16 0x14efb19e6ceeedc925396b889181fadc8a7f35)
(br 192
(pk 2 2 0xcb236f)
(br 123
(pk 4 7 0x33e053b53aa80eb4e22f)
(br 111
(pk 5 15 0x4eca67eefc76a331f4c48ab72fd2cfe224a0f10fc0b)
(br 110
(pk 0 0 0x0)
(br 119
(br 151
(pk 2 2 0x18e87bf)
(br 174
(pk 4 9 0x2d7f9e32776280ea76f25)
(br 101
(pk 5 11 0x8eb36980e9678e7f237b4e263c1f34dd5b347d3b04dba717699ccfcd)
(br 91
(pk 2 2 0x9b8478d)
(br 200
(pk 3 4 0x46e54dc7f89d87)
(br 186
(pk 5 16 0x235e3374f901785bde64598cb8fae37c75dacac1722b74fe8725)
(br 226
(pk 0 0 0x0)
(pk 5 11 0x1ae91961d1b2b4dcacdbd7f94866526b2b22b5cef8e0cf16fbf6cc8f2a1588bf21a3a7))))))))
(br 179
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 186
(pk 5 15 0x51c92e741345b2857d60b4e3b79056d6282e57)
(pk 5 19 0xd9f533a269fb9d62b2b4da4e28747c8ad71c0fd1662b7))))))))))))))))
(br 179
(pk 3 5 0x1545f9e7f11193)
(br 200
(pk 3 2 0x679c4db2f)
(br 151
(br 115
(pk 1 0 0xbf)
(br 186
(pk 2 1 0xc725)
(br 139
(pk 3 4 0x1348242a3b5)
(br 93
(pk 0 0 0x0)
(pk 5 17 0xd483e5ad71d371cdcb936bde262a5366670966f2464cdd1cd6dd2adf8d5c46b4e694b)))))
(br 119
(pk 3 4 0xeacf44c674bfc7)
(br 105
(pk 5 13 0xc727c4ff56cb75a6d4d9ff98d66327157d16fd)
(br 88
(pk 4 6 0x36dc7b4b57ea6fd21)
(br 95
(pk 5 16 0x2ff3c8aa625e3b5cc46b36d907905035989bb3d4d8fc99c9675c4ace9c6f5f88e2dfd)
(pk 5 15 0x18ef355196e955a92dff5b9c8cdb36bb641725))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8000030100140000000000000000000000000000000, 0x248249609e00000000000000000000000000000000) :=
(br 157
(br 151
chunk0
chunk1)
(br 167
(br 151
(br 121
chunk2
chunk3)
chunk4)
(br 122
(br 166
chunk5
chunk6)
(br 155
chunk7
(br 117
(br 146
(pk 5 16 0x67b2daf2ae74fdd166a9d67778025775a6ca65abb31d5)
(br 161
chunk8
chunk9))
(br 177
chunk10
chunk11))))))

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal ha) closedAll

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3.result
