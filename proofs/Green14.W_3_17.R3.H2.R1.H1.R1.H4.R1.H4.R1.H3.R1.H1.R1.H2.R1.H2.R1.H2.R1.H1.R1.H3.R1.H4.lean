import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4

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

private def cellTable : Nat := 0x1000568007cc00074f5bd5000213d2f4400056000290000d80089c00438f1bc50010c800009e077cf0bbc791dd3caee1e676e00044769d93ceec1ec75e00134759d5800311d474e00193000e48006f1d073e0013a739cd3a2e61d272e00163000ba392e44000be001ca719c5800739c470e000a4709c18002ac002bcdfb7c701bd38ede1ca6ee001b30001b800771b86de0004d00109800061b46ccdab6500103362d81b66be0005c6b9ad8004e4000ca00059001018007c1a869cd4b4c6a9a5356d21ac68cdcb4500066342d040029a0019e6799d33ece4001ea0009866999800444000e6000766599532eca19864e000d5000be322c819263ccdb1c6e98d80023c0026e001e262989316c44001260016a6198530ec24002ee000dc60981306c040015e000e05f97d80066c000ae001e7000208000b9785de001e85d9752f2ba17a5ccbdae50005e2e2b817c5bcbfadd000df8006896c5ae001a1000922d2b416a59e000f1000418007840008e0004a589612c6b016457cb2abd000c72baae16656e000b5000c68004b95855cacaad000a48006d15454e001c50002a2a2a8400118a7a9c5494d8006114c52caaa94569492daa418c51e000b7000718002014450ca2a85000b8800629404fca0a7d000658005c93c4ee000fb000a28001e1384dc9ca6d000c026a9a13a4cc9ea65000a7800504003ae001cc4b92d25e961304ae000b10005c2529412a49e000ed000128000b12448e00204489218000840003c8fa3c4811d80085c0003a00014469198008891845c8da2c471158007b91444e001e4449118007091043e0006b000ea21a8610e42c92a15000d38002e90841c84a0c4990526282400166001db000e3202804000ea0003e3f8fd800220fc3ec7f9f4408f98006ec0004e0021f001141ea7a0f63ce000483c8f18007e0f03be001de3b8ed8004fc003a0759d43b0e91ee74400180739cc3e0e58003ac002d8719c5000c88001bc0035c6f9bc380dd1c26e0e436e000d30004a800690d835c6c9ad000dc8007ac0007a00032348d11a6684000b46799c350cd8001e8cc32e00194328c9800624001bc6398c320c51aa620da30c81984518c18006dc003a6001fb000f617a5e4003e85d9742f8b917e5c40028c5b96d00079800258b42cc5a965000858001f8b02be0009e2b8ad8006b4001dc5595500073152540ac29c5894d000b280047c000d851945000d4142504002b44f93c2909d800584001144d935000c31324c09c25c5292d000b780018c004420021b000041224840000a000002388d11e4640045a00224228891164409221e00030218858007f88420e0001300007102404000443f8fd0010a0fa3e4004183d8f50001a0f23c0821dc498ed000290ea3a4000f8398e425071800308701be00091000cc0da3640009e001f61a8698007f4000a0338cd000ec8008ac00410318c50000b8000186017c308bc1905d8008385c16c328b41a0598006c05815c358ad000640aa2a06e14e000bf0006d8006705013c2889d000548002884c12e0015c1284909a2405211c4a88d000a18002804410e0010d000e0082204001341f87c1083d800394001d2000860e8390761c03c0de0014b0003406a1a40010819865000bd0621840032e0009d00038800844000701585500100052144004141384c0b0258001802408c168440b82105e1040018e001530009803a0e01e06c0f8340d81980029c002f00b82d000338004f01404e000f6048118005a01003c0a81d000bf80055c00354058140300980059c003040380c0200501a0201800c2280430001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk0 : ClosedState 279 (0x808032000140010000000000000000000000000000, 0x2249789e04200000000000000000000000000000) :=
(br 115
(br 99
(br 84
(pk 2 2 0x1ac0ec7)
(br 174
(pk 5 13 0x3e95302df35c84bfecd218042635a754109e3c80884c72977c6db)
(pk 4 9 0x41015bad66b31c86b7d22253)))
(br 101
(pk 0 0 0x0)
(br 51
(pk 5 10 0x65639dded7adf029c997babb8e1a4bd74cbe9)
(br 43
(pk 5 16 0x146a37754130c6e5fd926857da4b31ca8f6c5d74c8e1be9)
(br 165
(pk 4 14 0x566884057b5dc568f15bf617c986cabd)
(br 116
(pk 2 1 0xfb65)
(br 45
(pk 1 0 0xab)
(br 48
(pk 4 14 0x3ed6e62b5b7d26bd88b14c366cd6aee3965)
(br 100
(pk 3 5 0x67ecac503b1d29)
(br 84
(pk 5 13 0xc4bd1dede9d727333feaa93559ad1ed772ea1ab2c7)
(br 66
(pk 5 10 0xe2fb1cb28cf857b2f77a1096f5742fb49be4e255ddd25864c366c737fae087d737)
(pk 5 13 0x11fc68d8e2bd4bca51dee6e4cfae2737db29d84f1ecaf6317318bff96dc01de39d73731d9))))))))))))
(br 143
(br 99
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 197
(pk 1 0 0x63)
(br 125
(pk 2 2 0x17bae4d)
(br 95
(pk 4 10 0x35deb7afbc6db20f2d8eb210e28a5d2e4d)
(pk 5 14 0x6326ff5ea02af628094c575c51eba69ba62d5de88c358835edcbedc5bc26deb5a99))))))
(br 125
(br 69
(pk 0 0 0x0)
(br 201
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 109
(pk 4 9 0x117baf39baf54194d16a90d)
(pk 5 19 0xcd3bac505276ecd62d3ca62733ffef659badfca2f1ba6472a90d)))))
(br 213
(br 81
(pk 0 0 0x0)
(br 113
(br 69
(pk 2 1 0x27a1)
(br 197
(pk 3 4 0x1f6277d202a9)
(pk 5 12 0xba4e55080694cb7b868db6be5270266e3ef5e266b90e491d56b13a85e402a1c7)))
(pk 0 0 0x0)))
(br 160
(pk 4 12 0xbdee4a62f496afca19417da4bd453bd)
(br 136
(br 106
(pk 0 0 0x0)
(br 101
(pk 1 0 0xfb)
(br 114
(pk 0 0 0x0)
(br 83
(pk 1 0 0x2f7)
(br 197
(pk 0 0 0x0)
(br 133
(pk 0 0 0x0)
(br 70
(pk 2 1 0x52ed7)
(br 90
(pk 3 3 0x8b5f2a485)
(pk 5 13 0xdd20eb9e905a3673011dd4b240390c7216dcd732f2e694bfd8de6e3a4a995ae9f)))))))))
(br 133
(pk 4 7 0x1b64eb718a0f7bbd542af05)
(br 197
(pk 1 0 0x71)
(br 174
(pk 4 7 0x41a2df77b67ecbb66b7)
(br 171
(br 146
(pk 0 0 0x0)
(br 176
(pk 1 0 0x1b9)
(br 219
(pk 3 5 0x196f50532e2a5)
(pk 5 14 0xbdebadc2786552eaa0a472fbb1462c96b4b7e214fffca2bef6e2b28ffb))))
(br 166
(pk 2 1 0x650d)
(br 43
(pk 1 0 0x1f7)
(br 94
(pk 3 3 0xc5f70d27)
(br 32
(pk 2 1 0x38af7)
(pk 5 14 0x157244e3922b1d6e8ff0dd109e4d5dd8cdb7aa3c8972e6c77bd46bb83be5415ef7b0dd7)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk1 : ClosedState 279 (0x808032000140000040000000000000000000000000, 0x2249789e04210000000000000000000000000000) :=
(br 133
(br 120
(pk 3 5 0xaeb58eb5aec8fdb)
(br 182
(pk 5 20 0x7bf6a163b1935b92e4547b89d770ba3cd69e4837b0d6f931f5ad7)
(br 184
(pk 5 15 0x75411e935c56fb5463b0bb5df27913af699)
(br 109
(pk 5 16 0xff4ba29aaa3b5fedea4fad60f6fef941da1730d08a8baf2c67da09e8c327)
(br 91
(pk 4 14 0x50d6153db966e25d8ad754eca1752e223b)
(pk 5 12 0x139b42f95d6ebb8bd4358ed6192f6ba410aab3f97b3715))))))
(br 121
(br 143
(br 180
(pk 1 0 0xfb)
(br 105
(pk 2 1 0x16efb)
(br 120
(pk 1 0 0x53)
(br 200
(pk 1 0 0x1fd)
(br 171
(pk 2 1 0x65c1)
(pk 5 16 0x6d7fe6e2a118528f162f3686ecc6af86fb8d5ca1df3f2e4cb9a0c938044f5e05cb))))))
(br 199
(pk 2 2 0x32af68a7)
(br 136
(pk 5 15 0x1b88c04c3559aa3b8fb37dafb837fb5d0deecf3a695fb62251c90f2bb0a1acadcb)
(br 100
(pk 5 13 0xf39ee9d7f56ea1638ac66fb1bb18438ac8a223313b4ffb3f04f5c3ddae8fcacb)
(br 171
(pk 4 7 0x15f24775d95f95f624ebc7782b7)
(br 67
(br 118
(pk 1 0 0xaf)
(br 120
(pk 0 0 0x0)
(br 178
(br 53
(pk 2 2 0x5dcbafb)
(br 155
(pk 4 8 0x877a6958c147bb35846efb)
(pk 5 19 0xa53fd4aad7711a74131c8f2bbd4edcbee5d089366dc110ec71fd072becfb37)))
(pk 2 1 0x4153))))
(br 80
(pk 4 7 0x49030585956e578ddabb)
(br 119
(pk 2 2 0xc76efb)
(pk 5 11 0x56ef5617fecb7b6b3bddfd3f8871b976f3d2b194aa5cdc9bfd833bdd0729f725ed)))))))))
(br 143
(pk 0 0 0x0)
(br 136
(pk 0 0 0x0)
(br 199
(pk 4 9 0xc29a7bb95ee1704c7699caa50d)
(br 119
(br 197
(pk 4 8 0xce0a43feab6551d528f01)
(br 155
(pk 4 12 0x147010d5bb5d9a0a8b5f889aea5bf5f67f)
(br 100
(pk 4 8 0x5ce1d765491ddf6cdda63f9)
(br 91
(pk 0 0 0x0)
(br 43
(pk 1 0 0x19)
(br 220
(pk 4 10 0x294ce2e1ff79d6eab6ba3c46cd71)
(pk 5 15 0x198b3cbfb5c2e21d7706fca48ffc48b8f559ea7ff3819da7fb70b77f19050d5fb9699)))))))
(br 88
(pk 2 1 0x296f7)
(br 187
(pk 2 2 0x8f50af7)
(br 223
(pk 4 9 0x2481bf0acee82a5d4221d1e3b11)
(br 43
(pk 3 3 0x14abfda8b)
(br 31
(pk 1 0 0x75)
(br 23
(pk 3 5 0x36db648eddd4c3)
(pk 5 13 0xa9c5d05c435953d09276997a77f4762e85f5ea1a52be6b05f5c796d17686f7)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk2 : ClosedState 279 (0x808032000140000000100000000000000000000000, 0x2249789e04210040000000000000000000000000) :=
(br 115
(br 174
(br 113
(br 155
(pk 1 0 0x65)
(br 179
(pk 1 0 0xc7)
(pk 5 17 0xf58ec4447bc9369992712e26d9f953ae43d3b32eba4b6d977c6ab3e955b6ce19255f9b)))
(br 105
(pk 5 13 0x3ad715fa845e22533e9b720aff86942dbcfd0caeebb)
(br 125
(pk 2 1 0xcb27ad)
(br 213
(pk 3 2 0xefe11ab)
(br 53
(pk 3 2 0x7aca01d7)
(br 179
(pk 4 13 0xa9e4868cc0b6d647ba3cfe223b713e93d)
(br 91
(pk 2 2 0x55bad65)
(br 75
(pk 4 5 0x38d1810cfb6bbb72ab)
(br 146
(pk 4 8 0x25817d23b7540395654233)
(br 83
(pk 1 0 0x65)
(br 101
(pk 2 1 0x7fc779)
(br 88
(pk 3 4 0x87153a565d5)
(pk 5 11 0x3f9e6f4798b6cd8412caa51df91e763a8f2fe04fa57eb71ee33153f8efad)))))))))))))
(br 165
(pk 5 10 0x45056e02616b43d277ce33164885b619c8ed08867071acc6073b1767622db7b)
(br 210
(br 84
(pk 1 0 0x19)
(br 182
(pk 2 1 0x19ee9)
(br 146
(pk 0 0 0x0)
(br 207
(pk 2 1 0x22bf)
(br 180
(pk 1 0 0xfb)
(pk 5 11 0x6741d8b0aee6734076befa8461c753fed133b766027b4febf03baadf0251a1907b9))))))
(br 95
(pk 2 1 0x63c9)
(br 84
(pk 4 7 0x20dee485d26bb8e5643ddb)
(br 74
(pk 2 2 0xaf1141)
(br 184
(pk 3 3 0x20a6486cd)
(br 180
(pk 2 1 0x1dd7c1)
(br 177
(pk 3 6 0x7013121abca6cb)
(br 116
(pk 5 17 0x3de0e3389d293d25d27ee8a529c14b72a16dabccdcfc5e33)
(br 176
(pk 4 10 0x35d04bac1da5319efc8327a84bf0a59633)
(br 201
(br 96
(pk 0 0 0x0)
(br 118
(pk 1 0 0x3d)
(br 171
(pk 3 3 0x2c8ce436d)
(pk 5 14 0x4985529fbd2917b3feb5278ed296b98806a72e99f9eb3657dedb704da14826d4de9))))
(pk 2 1 0x9353)))))))))))))
(br 119
(br 105
(pk 5 16 0x62933ff6786b039fcf27d244865320c2957aea322f28bd323b)
(br 114
(pk 4 7 0x2aaed23310d626c146dcd91)
(br 87
(pk 4 10 0x1e69f462a26d2591ff2cd9fd25b619)
(pk 5 10 0x79bbbed163d9b23ef4db32492acb01d7b53f6c22e58aa5293d8ae2bd497f))))
(br 83
(pk 5 13 0x1f4aae3c37549cafb634961953c72453f8abad)
(br 121
(br 113
(pk 5 13 0x55b6f1c9f3e9748ce6b55e7d2cf9292c834601bdc4e8f)
(br 84
(pk 0 0 0x0)
(br 118
(pk 2 1 0x275ddb)
(br 101
(pk 2 1 0xfb49)
(br 136
(pk 0 0 0x0)
(br 199
(pk 2 1 0x2f701)
(br 100
(pk 4 7 0x31d1e0a57bbe9016549)
(br 98
(pk 3 2 0x1b64807ad)
(br 165
(pk 1 0 0x65)
(pk 5 15 0x65178089b1563df6935d9f67b4a4024619eb4eb534d70d5d32a099996f73d5f6bbc9))))))))))
(br 100
(pk 4 12 0xcda4ed578bd29dae3390ca60a228f)
(br 136
(pk 0 0 0x0)
(br 98
(pk 1 0 0x1dd)
(br 165
(pk 3 4 0x45c91e9257467)
(br 193
(pk 5 13 0xf22ef9774bded0ca0867f0cbdcc9272c763922bad)
(br 133
(br 125
(pk 1 0 0x65)
(br 182
(pk 1 0 0x33f)
(br 176
(pk 3 5 0x8233bdaf775a8f)
(br 184
(pk 2 2 0x3ed32ab)
(br 96
(pk 2 1 0xd7bdd9)
(br 79
(pk 0 0 0x0)
(br 88
(pk 3 3 0x3a67faf5)
(pk 5 14 0xb2f536ccb3f51914c473f62f7f6e931a86f71b726639952e1963f5a59c520b2a7cdbd7))))))))
(br 116
(pk 3 2 0x7917dadbaf)
(br 143
(pk 4 7 0x5ca936d558445c9ad7)
(br 118
(pk 4 13 0x3162bfabb2f1186afef617496bdc3245)
(pk 5 17 0xb5c35ee232ef46330bb379483243d4f926fca16d0f728efed8b7b23fd5258641745))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk3 : ClosedState 279 (0x808032000140002000008000000000000000000000, 0x2249789e04210040100000000000000000000000) :=
(br 115
(br 182
(br 176
(pk 4 9 0x6aa42df7da85c4674797e8d11)
(br 96
(pk 2 1 0x7bd5)
(br 72
(pk 2 1 0xc62fa7)
(br 193
(pk 1 0 0xdf)
(br 99
(pk 4 12 0x1f39b19d295585c398e59455be8f11)
(pk 5 10 0xe2558c2722fb2ff09c77c2a4247b10685f36151bed))))))
(br 202
(br 72
(pk 4 7 0x2fc46cfd8ac2cdbe5a7)
(br 120
(pk 2 2 0x220aaf)
(br 52
(pk 2 1 0x1b858f)
(br 84
(pk 3 5 0xd99d237039559)
(pk 5 11 0x4799a36fc1a157b977279523d7502d1ac97ebda85291510c90298e5)))))
(br 180
(pk 2 1 0x1e96d)
(br 114
(pk 4 8 0xe59fa8db5ffb290bba82a103be49f89de9)
(br 184
(pk 4 9 0x1d76e13a54767e1199df6a7b4e07)
(br 146
(pk 2 1 0xda83)
(br 212
(pk 4 4 0x15edb9cf0e9faa05493a9e9)
(pk 5 10 0x19b175d429df605399b36c7d541336b917fc3371ead3c0a19d3de9))))))))
(br 119
(pk 4 7 0x646ed5ee79da17fb29fe736fcb36db)
(br 146
(pk 3 3 0xfb595ee17)
(br 83
(pk 3 5 0x65b6a78dde2765)
(br 199
(pk 5 17 0x66cc4455ebd942348a22ff5a71da970c9babf6faeca6bd)
(br 125
(br 75
(pk 0 0 0x0)
(br 95
(pk 1 0 0x5eb3)
(br 67
(pk 1 0 0x21)
(br 195
(pk 4 8 0x2eb24da664e682d3acbde17)
(pk 5 12 0x10525d7bb66172d735c1aedd5529628eaeaa8c54169e44ffaaf)))))
(br 94
(pk 2 1 0x3cefb)
(br 95
(pk 3 4 0x89a84dde9addd)
(br 114
(pk 4 7 0x3699b6cf9937b635ad4f)
(br 100
(pk 1 0 0x19)
(br 105
(pk 1 0 0x37)
(br 160
(pk 1 0 0x37)
(br 120
(pk 3 5 0x1461abb92bd01)
(br 101
(pk 2 1 0x6713)
(pk 5 15 0x11f42c55d8735194b97769f725a87ed8a098bdf23b5fdec0e197fe82bd1b9f719c9)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk4 : ClosedState 279 (0x808032000140000000008000000000000000000000, 0x2249789e04212040100000000000000000000000) :=
(br 179
(br 143
(br 114
(pk 0 0 0x0)
(br 99
(pk 1 0 0x45)
(br 94
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 136
(pk 5 15 0x17a554966abff1ed463d6298aed9adb057549f)
(br 200
(pk 2 1 0xbd63)
(br 101
(pk 2 1 0x52c87)
(br 176
(pk 0 0 0x0)
(pk 5 14 0x14f735e5f998ade927a68f6c51eb4e67f461b85064bdbf1d8098f1369c6886c6c4f5bb)))))))))
(br 101
(pk 2 2 0x11efb63)
(br 81
(pk 3 4 0x1257ae2478163)
(br 183
(pk 3 2 0x24fcdc963)
(br 63
(pk 0 0 0x0)
(br 136
(pk 4 9 0x3b7abf5fa4d7dbfa3d59336ad)
(br 125
(pk 4 7 0xbd85ef63765da2a7f497)
(br 59
(pk 0 0 0x0)
(br 53
(pk 5 16 0x55f2fb8ee195f99e63171980b149a4f974c354e15fb)
(br 114
(pk 2 1 0x1763)
(br 94
(pk 4 7 0x2f6a1222a7f30c324d)
(pk 5 12 0x7b5fd7be4766365478e8e1a4bdec3210ea30215abf497bdb4ecfdd52e8dcccfe0eb295))))))))))))
(br 120
(br 202
(pk 1 0 0x5)
(br 210
(pk 2 1 0xfe33)
(br 88
(br 125
(pk 1 0 0x37)
(br 110
(pk 1 0 0x53)
(br 143
(pk 2 1 0x8fbd)
(br 121
(pk 4 7 0x3a2a8f3f88bd58cdd)
(pk 5 13 0x479fcbd1ea63ee5e7f0700e3a67029c2826ea89d3fe10740a7ee8101c876d84f)))))
(pk 2 1 0x3f85))))
(br 95
(br 110
(pk 5 15 0x50de8ed7a86c55ec760556885b3711d073937a8eeffc8adb)
(br 214
(br 75
(pk 3 3 0x276dc7baf7)
(br 114
(pk 3 4 0xc3d122beedb)
(br 183
(pk 1 0 0xbd)
(br 199
(pk 1 0 0x17b)
(br 177
(pk 1 0 0x4d)
(br 105
(pk 1 0 0xdb)
(br 101
(pk 0 0 0x0)
(pk 5 17 0xda12d1ec7711b70a9601d997bdcc7b8e9f0cc22e3b23e9eeb4cdaf6427757b4d2f7fb89d45))))))))
(br 183
(pk 3 3 0x15966cb7bd)
(br 75
(pk 4 11 0x5bbbaa5cc33fbad66d4f0b8a8649d)
(br 200
(pk 5 12 0x13f7b3c8ce56bff55874c55333f66ca886cdd91d8a38f7743bd5)
(br 219
(pk 1 0 0x17b)
(br 105
(pk 2 1 0x1d6af7)
(br 82
(pk 4 13 0x11bbadb5e8cc673cbff496453fb362a0bd9)
(br 171
(pk 3 3 0x479c8ebad05)
(br 99
(pk 3 2 0x5cc3a6db7)
(br 101
(pk 1 0 0x21)
(br 237
(pk 1 0 0x53)
(br 114
(pk 1 0 0x1d)
(pk 5 9 0x11e5eef709ecd8659fbd2d9b36bdbaa861a4f037a170674617e88e8fe0a4ea4b518ce43c5))))))))))))))
(br 110
(br 105
(pk 1 0 0x93)
(br 99
(pk 2 1 0xa7bad)
(br 81
(pk 3 2 0xcd81fb71)
(br 86
(pk 0 0 0x0)
(br 66
(pk 0 0 0x0)
(pk 5 15 0x17abd8537c6b7f430af91dd76530215bdcbd875abc57f45682919d6fa97b9b3ef6cab93))))))
(br 125
(pk 5 24 0x14c54bd7b1109f56bd53c9f0bb356b11bfabdd471dd5e435bb682fbdc97abad)
(br 100
(br 202
(pk 0 0 0x0)
(br 101
(pk 1 0 0x71)
(br 96
(pk 1 0 0x1d)
(br 88
(pk 5 16 0xda78873fa4c7f4e8723d791d10bd474e30723b8eeb4bd6e8538fe247a28a60bdd13a9f)
(pk 0 0 0x0)))))
(br 101
(pk 3 3 0x124bd1e4781)
(br 207
(br 143
(pk 1 0 0x49)
(br 105
(pk 5 13 0x164ba0eddc32df374c7ee96766fbbe4775e93a43)
(br 67
(pk 5 15 0x1ac23b6f85c8a431ddfd1189c27beebf7fe3f81)
(br 200
(pk 2 1 0x92bd)
(br 155
(pk 2 2 0x156b11)
(br 219
(pk 0 0 0x0)
(pk 5 15 0x50d5815fd1edcc4f5647853a9eb2235d88f59abb5956216fc90c4154c89be863a4945)))))))
(br 133
(pk 5 16 0x17b0a47d594c4604748a272e6bddb542dccc7fd75af5)
(br 143
(pk 0 0 0x0)
(br 81
(pk 5 17 0x6deba58cdd5db3f44cc7fd23f88cc4e8575523e4f2eb1c26d25fdf627)
(br 98
(pk 5 13 0x2fca64fd118ee5fef984290c2726ca7c90cbd442376ea9d)
(br 67
(pk 1 0 0x63)
(br 136
(pk 2 1 0x559cc9)
(br 221
(pk 2 2 0x74e301)
(br 171
(pk 2 1 0xb217)
(pk 5 14 0xb9eb1bfb1f56f528c2b15ff984a321ccc0ed5c964795613c703b1f7a55e7e0740c9)))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk5 : ClosedState 279 (0x808032000140000000000000000000000000000000, 0x2249789e04210040108000000000000000000000) :=
(br 119
(br 136
(pk 3 2 0xe0259af)
(br 114
(pk 4 6 0x6d8e4cb451d9baaf49)
(br 106
(pk 4 9 0x491afb5ec3fecaf78cd4679)
(br 73
(pk 1 0 0x6d)
(br 99
(pk 2 1 0xdadb)
(br 59
(pk 1 0 0xcb)
(br 83
(pk 0 0 0x0)
(br 51
(pk 1 0 0xcb)
(br 69
(pk 0 0 0x0)
(br 43
(pk 2 1 0x7915)
(br 113
(pk 3 3 0x65177d2db)
(br 178
(pk 5 15 0x1b77666230cc290cc89b7f48dbae505faa7dbd274925e29957fc92fce6ea26b7)
(pk 5 11 0xf6f94cb35fd5baadf603867d56efbdb496ab4c9094add5eeaf)))))))))))))
(br 143
(br 83
(pk 0 0 0x0)
(br 120
(pk 1 0 0x53)
(br 165
(pk 0 0 0x0)
(br 180
(pk 1 0 0xdb)
(br 133
(pk 4 13 0x1f7651ecd157bc35466e9352794cba37)
(pk 5 17 0x6522a3d7f7adb2b4c58e2a17c91985d647a6d94f2d9a99))))))
(br 83
(pk 5 16 0x24d06f6fa42e7fe8fa520e594a4e21c2794bb67f070ef6db37268e4554f)
(br 199
(br 177
(pk 0 0 0x0)
(br 121
(pk 1 0 0xdd)
(br 51
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 63
(pk 4 9 0x6da15b8dc8bee8e4ffe4b84f5ee45)
(br 133
(pk 2 2 0x3d52af7)
(pk 5 21 0x8f6d3c97fd4f0b9fc546e997552854b3fb7b8a1a5178a85d4f5ee46f7784f0cadc72db49701)))))))
(br 95
(br 171
(pk 5 16 0x491b9fdb37bdff8f50532a50ddf8472db65d25dbe21)
(br 101
(pk 3 3 0x2f6feaf433c9)
(br 207
(pk 2 1 0x14f49)
(br 165
(pk 2 2 0x1b54a17)
(br 228
(pk 2 2 0x52af699)
(pk 5 14 0x3dc5cda0808e5539151e199bb7a20ef4dc37bb97b4f65977b249528ecf202837b))))))
(br 136
(pk 2 2 0x6dcdc9)
(br 73
(pk 3 6 0x2f6b2cb1ba8d42db)
(br 81
(pk 5 15 0xa5a979d463365b3f922117809bafa53292ddd)
(br 69
(pk 4 9 0x1a7016d9ba92c32ee85d3237)
(br 51
(pk 2 1 0x34e99)
(br 101
(pk 5 17 0x3ecf5e5e7c5d5ff638dd6e13d1392ab4c8e432ee97e7fa9dd5483fd)
(br 59
(pk 1 0 0x59)
(br 77
(pk 4 7 0x1ef754ba4d1ea31c349)
(br 116
(pk 2 1 0x6733)
(br 171
(br 94
(pk 2 1 0x54f7b)
(pk 5 17 0x104f2a56222bdc46af6d1dd6e2f7a7bd32e8c23643324fe52f7452a4829fb8f15))
(br 133
(pk 3 3 0x3745c3d79a5)
(pk 5 16 0x495286e97fd76946e3da4b54eeab1de47ab249047ec6ee9bdbfa54e92c54fe5d1e8bed)))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk6 : ClosedState 279 (0xa032800140000000000000000000000000000000, 0x249789e00000000000000000000000000000000) :=
(br 116
(pk 5 23 0x1fd1d0d22ed27caec2692dbd505a737a3e9dedf65894773e9969d01d459b)
(br 174
(br 123
(br 114
(pk 1 0 0x75)
(br 110
(pk 1 0 0xbd)
(br 85
(pk 4 10 0x1c49d3ece4c3128ee456292b49a19)
(br 67
(pk 1 0 0x1d)
(br 56
(pk 1 0 0x53)
(pk 5 10 0x2dc76838c6dc68f2a7db78c670ce42a897075a62995a726fdf056753edbc260e8ab691))))))
(br 179
(br 110
(pk 5 25 0x53cd99e3362acb1d3bdbe6f6e1bcdefd72d84f7149e8f458aac6a347c3afb)
(br 125
(pk 3 3 0xbd45a3e45)
(br 85
(pk 0 0 0x0)
(br 177
(pk 1 0 0x2b)
(br 185
(pk 2 1 0x6ffb1d)
(br 89
(pk 3 5 0x1a3a4d1dcde45)
(pk 5 12 0x1dc662952dae02d38576d1e92e1ae866f1eace3b71c634ea8c83b961ed9)))))))
(br 125
(pk 2 1 0xb7d7)
(br 197
(pk 4 11 0x1d5f8145fd865b369d65966cf18846e45)
(br 102
(br 110
(pk 0 0 0x0)
(br 207
(pk 2 1 0x9d63)
(br 193
(pk 2 2 0x45a6eb)
(br 120
(pk 4 7 0x3a29deb396c77459f49d)
(pk 5 19 0x1ced991886dc442eab67e8f89a9d13bc5f65e956d318d23eb645f9b7c77)))))
(br 176
(pk 0 0 0x0)
(br 105
(pk 1 0 0x7)
(br 110
(pk 3 4 0xebbd29becdb1d)
(br 118
(pk 2 1 0x1a61d)
(pk 5 11 0x39abfbabf36cc663a190776cad004e7ad7a36d4c3adf2e8ad2983af4b7a60ed9))))))))))
(br 119
(pk 5 18 0x11f21f16757acdaeda61d5944cfedb658ea7399e2f01)
(br 88
(br 123
(pk 1 0 0x77)
(br 177
(pk 1 0 0x19b)
(br 156
(pk 1 0 0x1d)
(br 206
(pk 3 4 0x67bedb6c6d3)
(br 207
(pk 2 1 0xebd7)
(br 193
(pk 2 1 0x36f1d3)
(br 163
(pk 1 0 0x41)
(br 102
(pk 3 3 0xdda6c63d)
(br 125
(pk 2 2 0x1fde61d)
(br 134
(pk 3 3 0x7f59a3bc1)
(pk 5 15 0x77accdfe838f5a733e296cf01efd8455334ee73acb662f7ac6e73afd8e3bb0ac88ed)))))))))))
(br 193
(pk 3 2 0x7d6d8b61d3)
(br 207
(pk 4 10 0x833eb36c2695b96c4a3bb7d47)
(br 163
(pk 4 7 0x9bcbbd66d7e7386b72d3)
(br 134
(pk 5 15 0x415ee6a0d465eabb4d7e3deb49b899edf5939c77)
(br 177
(pk 3 2 0x38743b9b51)
(br 181
(pk 5 15 0x335aadf7a25519734585d1f7123d44344576cb59)
(br 118
(pk 1 0 0x53)
(br 209
(pk 1 0 0x14f)
(br 74
(pk 2 2 0x41bdeb)
(br 76
(pk 2 2 0x5382d3)
(br 117
(pk 4 7 0x8a2b26b257199fc536f)
(br 102
(pk 3 6 0x18df7d62547de617)
(br 195
(pk 5 19 0x18d1e397dd76a3977a4b1377ac57173da74585c44aeb21d)
(pk 5 10 0x6d3d44734a6698263511d28a6a0a18ccfe196db5dcf1bf1))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk7 : ClosedState 279 (0xa032000148000000000000000000000000000000, 0x249f89e00000000000000000000000000000000) :=
(br 174
(br 117
(br 171
(pk 1 0 0x43)
(br 185
(pk 3 3 0x379b929559fb)
(br 121
(pk 3 3 0x43f7b71984f)
(br 125
(pk 1 0 0x15)
(br 176
(pk 2 2 0xb84d9d)
(br 209
(pk 3 6 0x3b1db506098bd97)
(pk 5 11 0x13bd3bc0adc538b5ade49de755d8aa10c1c94b76f8cc07a5832dc3b97)))))))
(br 112
(br 100
(pk 1 0 0xc7)
(br 114
(pk 2 1 0x2cefb)
(br 92
(pk 4 8 0x794d3b5bb1c1ff838cc63a63e2c5)
(br 90
(pk 4 9 0x1ddbb4be309e4d49747b14a5dbc8fdf)
(br 86
(pk 2 1 0xde67)
(br 110
(pk 3 5 0xab8f22a958a23)
(pk 5 15 0x4d57461dc7a4b31bca97226d682e8a3a904f65ae959b042de3c8ba94ce1e71a6867c5)))))))
(br 102
(br 119
(pk 4 5 0x2d7b7194a671d57b71)
(br 83
(pk 4 8 0x2951e225c9e58e63bd8ac8f3b)
(br 185
(pk 4 9 0x37fecba87fc897268ee3d5e973)
(br 69
(pk 2 2 0x3750e3)
(br 90
(pk 2 1 0x14be3)
(br 178
(pk 2 1 0x5b95)
(br 110
(pk 3 4 0xaeca63b43)
(br 100
(pk 1 0 0x2b)
(pk 5 11 0x19cea46b596b1717714bf3d1cbff3c8654c667962aadff804cea11e60906f6948ffb)))))))))
(br 67
(pk 5 20 0xee3dbc9723d2743d1754e5d2b22a3efb7fec519a4b36d294a7566d64cd37)
(br 92
(br 114
(pk 3 6 0x4ec7d8e56b7c3a45)
(br 177
(pk 1 0 0x8f)
(br 96
(pk 3 5 0x23e452b58c3a5d)
(br 84
(pk 0 0 0x0)
(br 90
(pk 3 3 0x2ec9a2aa3)
(br 121
(pk 4 8 0x4151e33c8ea5b2eaf65d95)
(pk 5 11 0x9d5edf73b153d7eea123edd0417bdbec2a2309e3b8cba09ea34145)))))))
(br 202
(pk 2 1 0x63dffb)
(br 91
(pk 3 4 0x538f5282911)
(br 62
(pk 4 7 0x113a56694d7a696b3bff)
(pk 5 14 0x33887268b88b68a3a505e3c9a21c8c0bd2b4b3ef7a3c9b8a63ac57fe05d1ea78e0bd9)))))))))
(br 163
(br 76
(pk 1 0 0x41)
(br 176
(br 171
(pk 1 0 0x67)
(br 179
(pk 1 0 0xf5)
(br 116
(pk 0 0 0x0)
(br 180
(pk 3 5 0x9c6bb77db1b2e6f)
(pk 5 12 0x1d8562bfa99c33a6b5b44d1e07277d58ed35ed972de6c5b7386721b376e13aed342325)))))
(pk 5 13 0x19bc51d33b7352a2d3588c33ade8435a999bfe8a6b666caabf)))
(br 171
(br 181
(pk 4 12 0x252e57b3788d058aa609aecda7b9672299)
(br 196
(pk 2 2 0x254ef41)
(br 207
(pk 2 1 0x23bb)
(br 64
(pk 3 6 0x14a2a176363b3f41)
(pk 5 10 0x152988906944a8f51aca188376de335911a398714da417b718e0e68f2ae67)))))
(br 176
(br 116
(pk 4 7 0x150767466a327cae17)
(br 146
(br 119
(pk 3 4 0x31a9427b3643)
(br 117
(pk 2 1 0xc6a5)
(br 125
(pk 4 13 0x6f89c86a39756ec75ec777aa0dd515bff)
(br 113
(pk 3 2 0x3a9d87677)
(pk 5 16 0x3ff2b830ffab96d258eaa9c7a3d93ec51bdbe09d294a2e63c70ace4c651e08e94733)))))
(br 160
(pk 5 17 0x1b5f7114a44eab47b3a69250f4551f9b3366e5be36399b3aace82a3)
(br 125
(br 81
(pk 4 7 0x1b7699adc77218db4a558e2b)
(br 117
(pk 0 0 0x0)
(br 90
(pk 1 0 0x6d)
(br 110
(pk 0 0 0x0)
(br 202
(pk 1 0 0x15)
(br 218
(pk 2 2 0xa62e57)
(pk 5 15 0x3699a08a82f4a721cc9a5d151d4571e1901d4a3b9347b62977aaffc2b1d2b91f7b)))))))
(br 182
(pk 4 9 0x10ef63b1466bb13ad66170edad10ecea5)
(pk 5 14 0x31e4bf5fbb7cd21d153c7b9c6e0e03d1cd6a2604cea7ab7d7b34887478251d9cfb6da5))))))
(br 116
(pk 1 0 0x1d)
(br 74
(pk 1 0 0x93)
(br 215
(pk 3 4 0x8f49a2d05f7)
(br 110
(pk 2 1 0x8f6d)
(br 114
(pk 0 0 0x0)
(br 100
(pk 1 0 0x6d)
(br 125
(pk 4 9 0xe4ceb759d0445163bb4c9f)
(pk 5 12 0x411b35ca2d4df6dec62321dfa13d06c71738a41c78f637ed))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk8 : ClosedState 279 (0xa032000140800000000000000000000000000000, 0x249f89e08000000000000000000000000000000) :=
(br 174
(br 109
(br 207
(pk 2 1 0xb6bb)
(br 185
(pk 1 0 0xfb)
(br 175
(pk 3 5 0x1d23d51db5b68b)
(br 77
(pk 4 8 0x1f4ce0db5ae6d8e83a321df599dc6fb)
(br 51
(pk 4 11 0x1e88b89ae3afb3ee326b99c1369b681d9b)
(br 25
(pk 2 1 0x3ee3d)
(br 115
(pk 3 4 0xbf53022abb11)
(br 246
(pk 2 2 0x11d701)
(br 117
(pk 2 1 0xabfb)
(br 178
(pk 1 0 0x7)
(br 184
(pk 1 0 0x7d)
(br 102
(pk 2 2 0x11bf56b)
(pk 5 16 0x3c58ebea532e62a66f3f21918655626da7155f95afa6963aa07665af3a755fdeb11)))))))))))))
(br 56
(pk 2 1 0xb95ab)
(br 45
(pk 0 0 0x0)
(br 91
(pk 5 12 0x1a6549b0b887150a9cb6a3dbcf2b21d47d7b)
(br 102
(br 207
(pk 1 0 0xb7)
(br 100
(pk 2 1 0xb7d7)
(br 86
(pk 1 0 0x1b3)
(br 242
(pk 5 12 0x758f57b15afd8d960f808ee3b710ec026717)
(br 163
(pk 4 7 0x18ce49b113c91f773faacb7bd)
(pk 5 10 0x23dae5ac5cb6027f0e512ed300add8ad7db23eac5fa3db7bd))))))
(pk 5 14 0xe865977bab3f8ff847d65b2690ca619020ffed83a7d2a14c0ba2e3a65be3))))))
(br 193
(br 180
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 185
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 194
(pk 5 15 0x7f73fad6e2f39c544acb0d6bb154d551bfa23)
(br 197
(pk 0 0 0x0)
(br 206
(pk 0 0 0x0)
(pk 5 15 0x67e94b7f533a5ebf36b545533fa396b549aa2abd56e863fc1a8c0eed75667ac99937dc13)))))))))
(br 207
(pk 3 5 0x5281c8a7796c77)
(br 88
(br 163
(pk 2 1 0x29467)
(br 116
(pk 3 4 0x15635ad64da67)
(br 203
(pk 5 16 0x3fa95e476cb83e75c196c557dc1312b36070d5da5b5fb269de69)
(br 109
(pk 4 8 0x66dd78a57b374f4b615e27dfaa2c1f)
(pk 5 12 0x23d4db57e9a7c466db08474dace81cc66747e683a132df36298cecd87cfb7f)))))
(br 181
(pk 5 12 0x7112aedb5b338decb98dd9909efb26932fb9ac1f)
(br 74
(br 106
(pk 1 0 0x17)
(br 96
(pk 2 2 0x1d679aa5)
(br 92
(pk 0 0 0x0)
(br 116
(pk 1 0 0x7)
(br 114
(pk 0 0 0x0)
(pk 5 22 0x1063fa96d64fb5c9fa12c43adc3b9a8f9eacd22a3a0c0e2533bff66da72972cd9a967794a1f))))))
(br 116
(pk 5 17 0x73b7ecdbb667aa72685719d63a692dbee8f8959b07d967d)
(br 109
(br 167
(br 197
(pk 4 7 0xc28b5da4bbd5528f63)
(br 233
(pk 1 0 0x7)
(br 180
(pk 2 1 0x3d5bbb3)
(pk 5 11 0x6d19bff796d5c8aaa3bc31afb73610bd4837fcd2a547bb1f642f78e5b61d1be8f6b))))
(br 178
(pk 2 2 0x21b365b)
(br 203
(pk 2 1 0x859b)
(br 160
(pk 2 2 0x7dca621)
(br 200
(pk 2 1 0x11e1d)
(pk 5 16 0x2d9c9d8e83bd551c664fbd44fd2e4189f438f3791df979a678459b0f99b0ecd641b0cef))))))
(br 175
(pk 2 1 0x672bdb)
(br 176
(pk 5 14 0x3eaf7aefb5d93ea38848676676d08d25928572c2b1e08c9b7f)
(br 185
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 206
(pk 0 0 0x0)
(pk 5 15 0xe326bd6d8777ea77a8e17067eb22cb119d6bd6db2f66fb1f6cede94cb7c6e23b7f7dc13))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk9 : ClosedState 279 (0xa032000140180000000000000000000000000000, 0x249f89e08800000000000000000000000000000) :=
(br 120
(pk 0 0 0x0)
(br 96
(pk 0 0 0x0)
(br 78
(pk 4 14 0x2ecd2b75fadb632da0b7c1cdd3e80a856b)
(pk 5 13 0xbb8ef6eb10857259e91d432374e56b368131ef9f42357))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk10 : ClosedState 279 (0xa032000140082000000000000000000000000000, 0x249f89e08900000000000000000000000000000) :=
(br 105
(br 114
(pk 1 0 0x11)
(pk 5 21 0xdf2b333efea4b9aab6b66a5c4a09bcc3504559ff8d0aec7671fb1797efa9ac67ef11d91))
(br 117
(pk 5 17 0x24be27dd09f525f0885d602eea13727bf8ccc3ae2f2e8a9f7e7ca1df1fea7)
(br 87
(br 43
(pk 2 1 0x6d05)
(br 94
(br 91
(pk 1 0 0xdf)
(pk 5 18 0x938f23cd2fd6da744c5e67869b7ac15c5bea115309f489d102613ea85bf9ff08b0c1))
(br 91
(pk 3 5 0x12588a3c39bff79f)
(br 114
(pk 4 7 0x1b4448607416fa856b)
(br 225
(pk 2 1 0x1571)
(br 51
(pk 3 3 0x14784cf33)
(br 201
(pk 5 14 0x1393dd61abb6f82e6c7666d7506affafd0ef89b408431e7d)
(pk 5 15 0xce46f375423cd99f840e4371105d727952857fc6699df4142aeb01b599bdf))))))))
(br 122
(br 163
(pk 2 1 0xa591)
(br 51
(pk 1 0 0xdf)
(br 101
(pk 2 2 0xf46701)
(pk 5 10 0x6e8b9ead6e23a9040492ed634be2fe5b2d7be508f4b63b03809c867f336bad2595))))
(br 67
(pk 4 8 0xf3df02a5d297fe5d1cb8afd)
(br 91
(pk 4 8 0x3acfa0bded134965edba49fbe49e6771)
(br 45
(pk 4 9 0xffe847affdbee282bf5fc3d172f7d1)
(br 39
(pk 2 1 0xe28f)
(br 89
(pk 4 7 0x24b411d96c35b6e21e81)
(br 96
(pk 3 3 0xcda527928fc3)
(br 86
(pk 2 1 0x3095)
(br 51
(pk 4 9 0x6dbaa2e67b4e5d1ba3d563b39)
(br 77
(pk 5 13 0x296e39a5d4a6eb79c0a0565b4cd6e9b686fc6eef87dbfdb)
(pk 4 12 0xe9a16682a8e0755e2b7d461ec7b4eb217))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk11 : ClosedState 279 (0xa032000140080000000000000000000000000000, 0x249f89e08902000000000000000000000000000) :=
(br 207
(br 177
(pk 3 4 0x1b70442cd9176b)
(br 200
(pk 3 3 0xaa853bd6b)
(br 156
(pk 3 4 0x82bd856101)
(br 185
(pk 1 0 0x1)
(br 160
(pk 2 2 0xab711)
(br 189
(pk 0 0 0x0)
(br 67
(pk 1 0 0x5)
(br 193
(pk 2 1 0xb761)
(br 210
(pk 0 0 0x0)
(br 191
(pk 2 1 0x7d7)
(pk 5 20 0xcba2c76c52ee8547a1bd8ef5d8a4d1e9ae5516db2bafd7558a5cf5dbad25c11f6fcab83)))))))))))
(br 101
(br 113
(pk 4 10 0x314e311badd104d538f4e76101)
(br 200
(pk 3 3 0x41fef17586b)
(br 65
(pk 2 1 0x3ec1)
(br 75
(pk 3 3 0x71374faf3)
(br 51
(pk 0 0 0x0)
(br 67
(pk 3 6 0xeac1158e59ff69cdd)
(pk 5 10 0xb5b689a15be9a0766acea3b7cfa59c2a6a8ef322f1b889b84a5acf546e95c1)))))))
(br 179
(br 120
(pk 3 3 0x558c057b)
(br 63
(br 67
(pk 0 0 0x0)
(br 53
(pk 0 0 0x0)
(pk 5 20 0x3ed1747a149ee7943beb23339e9a94b3fe4e6a9cc315629179b6131b9efa3d0a9f42efbcfd)))
(br 193
(pk 4 7 0x1e6573ef5c29a5bec2eb)
(br 67
(pk 4 11 0x9cd42df05261a8e9494b2ff8e1aa763)
(br 60
(br 163
(pk 4 11 0xbd5ef2e3b2b4b6bb299a4acae62e1755cf)
(br 84
(pk 3 4 0x35d7b35ca95d47)
(br 100
(pk 2 2 0x18d7be7)
(br 53
(pk 3 4 0x35fcd64ba57)
(br 33
(pk 1 0 0x17b)
(br 78
(pk 1 0 0x63)
(br 177
(pk 0 0 0x0)
(br 98
(pk 1 0 0x629)
(br 167
(pk 1 0 0x1b3)
(br 122
(pk 1 0 0x1fd)
(br 75
(pk 1 0 0x17b)
(pk 5 16 0xccdaa15e8d0ab739f61319d876a59a6f635de77b597497b1550663ff9fa4efbf4a1c524d))))))))))))
(br 84
(pk 2 2 0x558cd7b)
(br 74
(br 184
(pk 1 0 0x2b)
(br 177
(pk 1 0 0x5)
(br 122
(pk 2 1 0x1d67d)
(br 75
(pk 2 1 0xf356f1)
(pk 5 12 0x3cdc5b3a15e98619a4f22f1adef679e7e850e1e29336520dc2816f5f4d20527d854d)))))
(br 122
(pk 2 1 0x1e67b7b)
(br 177
(pk 1 0 0xfb)
(pk 5 11 0x1e55393bdd25ee85162efd833eaacf994256bc33ca2de656159515d34a131decf4c729))))))))))
(br 53
(br 112
(pk 0 0 0x0)
(br 176
(pk 1 0 0xfb)
(br 200
(pk 3 3 0x157581d7b)
(pk 5 15 0x1aa6b5884d2a38cde6fe96c4638bf90c5623150a75b4f7b4ef1568a70a44ab19))))
(br 63
(pk 3 3 0x3681fce21)
(br 100
(pk 3 3 0x317ed7a117d)
(br 110
(pk 4 8 0x21bfb69b6d60a4e9118167781)
(br 67
(pk 2 1 0x1ab)
(br 176
(pk 3 2 0x23f8dac67)
(br 171
(pk 2 2 0x28e3c67)
(br 105
(pk 1 0 0xeb)
(br 193
(br 117
(pk 2 2 0x9b2737f)
(br 96
(pk 4 8 0x2f614f27f6d3e96cbadf)
(br 167
(pk 2 1 0xbf39ab)
(pk 5 11 0x7384137feb25751ead77befeffbef311b6679b0ce27a558b8c3bdba255ad85))))
(pk 0 0 0x0)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem chunk12 : ClosedState 279 (0xa032000140000000000000000000000000000000, 0x249f89e08880000000000000000000000000000) :=
(br 106
(pk 5 14 0x26e8d42f3fb30a170cfcc148166d70b6b0599e9848cd73aad7b5d2b9eeb)
(br 121
(br 113
(pk 4 14 0xaeb5188c67218eec75b81caee7b6cd293)
(br 109
(br 171
(pk 3 6 0xa3aa4ba0b6c727d)
(br 203
(pk 5 11 0x62ed74472eb4a46b0d2ef53ac1d7e89505e65b)
(br 179
(pk 1 0 0x5)
(br 200
(pk 1 0 0xeb)
(pk 5 21 0x675d6e7bccacd35acec3ea67816d6bb113d76a972db6692e6dbf4673343a857d3adcf5d)))))
(br 171
(pk 2 1 0x75c16f)
(br 117
(pk 5 14 0x85ea32933eaa4baa5ccf15bac7f1d79e3867de5279)
(br 98
(pk 2 1 0x7acef6f)
(br 96
(pk 3 4 0x3cdbf693ea3)
(br 92
(pk 4 10 0x3ec15482aee3abcc54ba92c9f)
(br 53
(pk 4 10 0x4a4fa8de694e684215d66e8f567)
(br 76
(pk 2 2 0x2ae7e3)
(br 208
(pk 2 1 0xce57)
(br 43
(pk 3 3 0x1cf13de7ccd6f)
(br 105
(pk 4 11 0x8270d0525cfbaeda4509e4d2eaa577)
(pk 5 7 0x15637d76f24d346f451e8dedd20bccba6e8d737abdb)))))))))))))
(br 101
(pk 5 12 0x33e9dee6712ef30abf8a7b1f4f5c0a1f54e82a51eafd1f)
(br 94
(br 75
(pk 0 0 0x0)
(br 98
(pk 1 0 0x15)
(br 114
(pk 1 0 0x16b)
(br 105
(pk 3 4 0x2d77b0cb9ea5)
(br 79
(pk 2 2 0x3798741)
(br 102
(pk 1 0 0x19ff)
(br 74
(pk 1 0 0x87)
(pk 5 18 0x38af6231dce779b358e931510e99da3926914ae15b7067a56f82ba23ba64ae393a58f6b))))))))
(br 179
(pk 2 1 0x15cf)
(br 200
(pk 5 14 0x6795378de73e97ee4f894db322995af6a32941c1f53c5779ee477)
(br 194
(br 75
(pk 0 0 0x0)
(br 218
(pk 3 4 0x8e958d7ec5)
(br 136
(pk 1 0 0x63)
(br 114
(pk 1 0 0xa5)
(pk 5 22 0x6d2855b98621c148aa13cbabd86f8d8a5739db919f4d32154d0ae38ee1fe97acab2b)))))
(br 134
(pk 1 0 0x14f)
(br 105
(pk 4 9 0x132a51e914f2ab1c697ad65e63b)
(br 113
(pk 4 10 0x56aec23560a4f2a305a54cb4dcf)
(br 59
(pk 2 1 0x127ed)
(br 116
(pk 3 4 0x7b2a5b37ed)
(br 47
(pk 1 0 0x25)
(br 112
(pk 2 1 0x136f)
(br 83
(pk 3 3 0xa53f8f6c7)
(br 81
(pk 3 4 0x2b3fa8d659d)
(br 114
(pk 2 1 0x50ed)
(br 92
(pk 2 1 0x3795)
(br 136
(pk 2 1 0x3364b)
(pk 5 14 0x3781fe7c966793e3302d1b1cdaf26ed293ea30514a7b794ef378dd7733c7d2d8e4d7f))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x808032000140000000000000000000000000000000, 0x2249789e04200000000000000000000000000000) ∧
    ClosedState 279 (0xa032000140000000000000000000000000000000, 0x249789e00000000000000000000000000000000) :=
⟨(br 112
chunk0
(br 102
chunk1
(br 92
chunk2
(br 87
(br 109
chunk3
chunk4)
chunk5)))),
(br 143
chunk6
(br 123
chunk7
(br 119
chunk8
(br 115
(br 116
chunk9
(br 109
chunk10
chunk11))
chunk12))))⟩

theorem result : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4.result
