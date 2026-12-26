import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- Kernel-checked compact-trail `rejectCompact` certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`. -/
-- Credit: @bigdegenenergy
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
private lemma pow2_le_pow2 (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
private lemma pow2_lt_pow2 (a b : Nat) (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) h
private lemma one_lt_pow2 (n : Nat) (h : n ≠ 0) : 1 < 2 ^ n := Nat.one_lt_two_pow h
private lemma one_le_pow2 (n : Nat) : 1 ≤ 2 ^ n := Nat.one_le_two_pow
lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp only [Bit, Nat.testBit_lor, Bool.or_eq_true]
lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp only [Bit, Nat.testBit_land, Bool.and_eq_true]
lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp only [Bit, Nat.testBit_shiftRight, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp only [Bit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; rw [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp only [hi, hnot, and_true, false_and, or_false]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp only [hi, hnot, and_false, true_and, false_or]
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
  | zero => simpa only [tiles, Nat.pow_zero, Nat.mul_one] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by rw [Nat.pow_zero] at hj; omega
    subst this; simp only [tiles, Nat.mul_zero, Nat.zero_add]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp only [Nat.not_le_of_gt hlt, false_and, or_false, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp only [Bit, Nat.testBit_lt_two_pow hbound, Bool.false_eq_true, not_false_eq_true]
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
  have h1 : 2 ^ N ≤ 2 ^ 279 := pow2_le_pow2 N 279 hN
  have h2 : 2 ^ 279 < 2 ^ 560 := pow2_lt_pow2 279 560 (by decide)
  exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt h1 h2)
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
    simpa only [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa only [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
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
        · simpa only [ht0, Nat.zero_mul, Nat.add_zero] using hcx
        · simpa only [ht1, Nat.one_mul] using fr _ hx1 hr1
        · simpa only [ht2] using fr _ hx2 hr2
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
        · simpa only [ht0, Nat.zero_mul, Nat.add_zero] using fr _ (by omega) hr0
        · simpa only [ht1, Nat.one_mul, show x - d + d = x by omega] using hcx
        · simpa only [ht2] using fr _ hx2 hr2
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
      · simpa only [ht0, Nat.zero_mul, Nat.add_zero] using fr _ (by omega) hr0
      · simpa only [ht1, Nat.one_mul] using fr _ hx1 hr1
      · simpa only [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by omega, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa only [this, Nat.zero_mul, Nat.add_zero] using fb x hx hb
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
  apply hn
  refine ⟨false, x, d, hd, hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (fun hct => hno ⟨t.val, by omega, hct⟩)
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
    · simpa only [Nat.zero_mul, Nat.add_zero] using hct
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
  simpa only [ht0, Nat.zero_mul, Nat.add_zero] using hct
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
    simpa only [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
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
    · intro h; exact ⟨0, by decide, by simpa only [diffuse, Nat.add_zero] using h⟩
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
        have hdiv2 : 2 * (n / 2) / 2 = n / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hdiv2]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        rw [Nat.testBit_zero, decide_eq_true_eq] at hy; omega
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        have hdiv2 : 2 * (n / 2) / 2 = n / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hdiv2]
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
  rw [heq] at hxorz; cases h : n.testBit z <;> rw [h] at hxorz <;> exact Bool.noConfusion hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.add_mul_mod_self_left]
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
  by_cases hi : S ≤ i
  · simp only [hi, decide_true, Bool.true_and, Bool.or_assoc, Bool.or_left_comm]
  · simp only [hi, decide_false, Bool.false_and, Bool.or_false]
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
    simp only [hi, decide_true, Bool.true_and, h1, h2, Bool.false_or, Bool.false_and]
  · simp only [hi, decide_false, Bool.false_and, Bool.or_false]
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
    simp only [hi, decide_true, Bool.true_and, h1, h2, Bool.false_or, bne_self_eq_false]
  · simp only [hi, decide_false, Bool.false_and, Bool.or_false]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  have h1 : a1 = (a1 - b1) + b1 := (Nat.sub_add_cancel hle1).symm
  have h2 : a2 = (a2 - b2) + b2 := (Nat.sub_add_cancel hle2).symm
  conv_lhs => rw [h1, h2, Nat.add_mul]
  omega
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
        · have h0 : b.testBit 0 = true := by rw [Nat.testBit_zero, hbm]; rfl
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
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (one_lt_pow2 560 (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact pow2_lt_pow2 279 560 (by decide))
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
    tiles_bound n (by rw [shl_eq, one_mul]; exact pow2_lt_pow2 279 560 (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (one_lt_pow2 560 (by decide))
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
    have hj0 : j = 0 := by rw [Nat.pow_zero] at hj; omega
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact one_le_pow2 279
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
          simpa only [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa only [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact pow2_lt_pow2 279 560 (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (one_lt_pow2 560 (by decide))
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
      have hna : ¬ Bit a i := fun ha => by have hb0 := h i ha; rw [Bit, Nat.zero_testBit] at hb0; exact Bool.noConfusion hb0
      rw [Nat.zero_testBit]; cases ha : a.testBit i
      · rfl
      · exact False.elim (hna ha)
    rw [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by rw [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd <;> dsimp only [Nat.bit, cond] <;> omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · rw [ha0]; exact Nat.zero_le _
      · have hbit0 : Bit a 0 := by rw [Bit, Nat.testBit_zero]; exact decide_eq_true (by omega)
        have hb0 := h 0 hbit0
        cases odd
        · rw [Bit, Nat.bit, Nat.testBit_zero, decide_eq_true_eq] at hb0; dsimp only [cond] at hb0; change a % 2 ≤ 0; omega
        · change a % 2 ≤ 1; omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd
      · dsimp only [Nat.bit, cond]; change _ = 2 * b' + 0; omega
      · dsimp only [Nat.bit, cond]; change _ = 2 * b' + 1; omega
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by rw [Nat.pow_zero] at hj; omega
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · change (Nat.testBit 0 (560 * 0 + x) = true) ↔ (Nat.testBit 0 (560 * 0) = true); simp only [Nat.zero_testBit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by rw [Nat.mul_zero, Nat.zero_add]; exact hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (one_lt_pow2 560 (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (one_lt_pow2 560 (by decide))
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
        simpa only [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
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
        rw [bit_or, bit_up]; simp only [Nat.not_le_of_gt hltS, false_and, or_false]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp only [Nat.not_le_of_gt h0ltS, false_and, or_false]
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
    hu_sub k (gatherAcc_two15_sub (fun h0 => by rw [Bit, Nat.zero_testBit] at h0; exact Bool.noConfusion h0) hk)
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
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by rw [Bit, Nat.zero_testBit] at h0; exact Bool.noConfusion h0) h)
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
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by omega, hm2w⟩, ?_⟩
      exact (tile_bit g (one_lt_pow2 560 (by decide)) hj (by decide : 0 < 560)).mpr (rfl : Bit 1 0)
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
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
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
            have hb1' : Nat.testBit 1 (m + 1) = true := by rw [Bit, hd] at hb1; exact hb1
            rw [Nat.testBit_succ] at hb1'; change Nat.testBit 0 m = true at hb1'; rw [Nat.zero_testBit] at hb1'; exact Bool.noConfusion hb1'
        omega
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by rw [Nat.mul_zero, Nat.zero_add] at hb; exact hb)]; exact hcp)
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
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by rw [Nat.mul_zero, Nat.zero_add] at hb; exact hb)]; exact hcp)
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
        have hb1' : Nat.testBit 1 (m + 1) = true := by rw [Bit, hd] at hb1; exact hb1
        rw [Nat.testBit_succ] at hb1'; change Nat.testBit 0 m = true at hb1'; rw [Nat.zero_testBit] at hb1'; exact Bool.noConfusion hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by rw [Nat.mul_zero, Nat.zero_add] at hp; exact hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by rw [Nat.mul_zero, Nat.zero_add] at hp; exact hp)]; exact hcp))


lemma land_idem_right (a M : Nat) : Nat.land (Nat.land a M) M = Nat.land a M := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_land', testBit_land']
  cases a.testBit i <;> cases M.testBit i <;> rfl

lemma land_masked_left {M x : Nat} (hx : Nat.land x M = x) (y : Nat) :
    Nat.land (Nat.land x y) M = Nat.land x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  rw [testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hyb : y.testBit i <;> cases hmb : M.testBit i <;> rw [hxb, hmb] at hxi <;> first | rfl | exact Bool.noConfusion hxi

lemma lor_masked {M a b : Nat} (ha : Nat.land a M = a) (hb : Nat.land b M = b) :
    Nat.land (Nat.lor a b) M = Nat.lor a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hai : (a.testBit i && M.testBit i) = a.testBit i := by rw [← testBit_land', ha]
  have hbi : (b.testBit i && M.testBit i) = b.testBit i := by rw [← testBit_land', hb]
  rw [testBit_land', testBit_lor']
  cases hab : a.testBit i <;> cases hbb : b.testBit i <;> cases hmb : M.testBit i <;> rw [hab, hmb] at hai <;> rw [hbb, hmb] at hbi <;> first | rfl | exact Bool.noConfusion hai | exact Bool.noConfusion hbi

lemma land_shR1_of_masked {M x : Nat} (hx : Nat.land x M = x) (k y : Nat) :
    Nat.land x (shR1 M k y) = Nat.land x (Nat.shiftRight y k) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  dsimp only [shR1]
  rw [testBit_land', testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> rw [hxb, hmb] at hxi <;> cases (y.shiftRight k).testBit i <;> first | rfl | exact Bool.noConfusion hxi

lemma shR1_land_shR1 (M k1 k2 r : Nat) :
    Nat.land (shR1 M k1 r) (shR1 M k2 r) = Nat.land (Nat.land (Nat.shiftRight r k1) (Nat.shiftRight r k2)) M := by
  apply Nat.eq_of_testBit_eq; intro i
  dsimp only [shR1]
  simp only [testBit_land']
  cases (r.shiftRight k1).testBit i <;> cases (r.shiftRight k2).testBit i <;> cases M.testBit i <;> rfl

lemma lor_land_M (M a b : Nat) :
    Nat.lor (Nat.land a M) (Nat.land b M) = Nat.land (Nat.lor a b) M := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_lor', testBit_land']
  cases a.testBit i <;> cases b.testBit i <;> cases M.testBit i <;> rfl

lemma gatherAcc_land_M {f1 f2 : Nat → Nat} {M : Nat}
    (hf : ∀ d, Nat.land (f1 d) M = Nat.land (f2 d) M) :
    ∀ n acc1 acc2, Nat.land acc1 M = Nat.land acc2 M →
      Nat.land (gatherAcc f1 n acc1) M = Nat.land (gatherAcc f2 n acc2) M
  | 0, _, _, hacc => hacc
  | n + 1, acc1, acc2, hacc =>
    gatherAcc_land_M hf n _ _ (by
      rw [← lor_land_M, ← lor_land_M, hacc, hf (n + 1)])

def force3Raw (d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let rd := Nat.shiftRight r d
  let rd2 := Nat.shiftRight r d2
  Nat.lor (Nat.lor (Nat.land rd rd2)
                   (Nat.shiftLeft (Nat.land r rd2) d))
          (Nat.shiftLeft (Nat.land r rd) d2)

lemma force3_eq_land_raw {M r : Nat} (hr : Nat.land r M = r) (d : Nat) :
    force3 M d r = Nat.land (force3Raw d r) M := by
  unfold force3 force3Raw
  dsimp only
  have hd2 : 2 * d = Nat.add d d := Nat.two_mul d
  rw [hd2, shR1_land_shR1, land_shR1_of_masked hr (Nat.add d d) r, land_shR1_of_masked hr d r]
  dsimp only [shL1]
  rw [lor_land_M, lor_land_M]

def force15Raw (M d b : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let b16 := Nat.land b8 (Nat.shiftRight b8 d8)
  let st17 := Nat.land (Nat.shiftRight M d16) M
  let f1 := Nat.shiftLeft (Nat.land st17 b16) d16
  let st16 := Nat.land st17 (Nat.shiftRight b d16)
  let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) d8) M)
  let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) d4) M)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) d2) M)
  Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (Nat.shiftLeft (Nat.land st2 b) d))

lemma force15_land_eq_raw {M b : Nat} (hb : Nat.land b M = b) (d : Nat) :
    Nat.land (force15 M d b) M = Nat.land (force15Raw M d b) M := by
  unfold force15 force15Raw
  have hd2 : 2 * d = Nat.add d d := by change 2 * d = d + d; omega
  have hd4 : 4 * d = Nat.add (Nat.add d d) (Nat.add d d) := by change 4 * d = (d + d) + (d + d); omega
  have hd8 : 8 * d = Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) := by
    change 8 * d = ((d + d) + (d + d)) + ((d + d) + (d + d)); omega
  have hd16 : 16 * d = Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) := by
    change 16 * d = (((d + d) + (d + d)) + ((d + d) + (d + d))) + (((d + d) + (d + d)) + ((d + d) + (d + d))); omega
  dsimp only
  rw [hd2, hd4, hd8, hd16]
  set D2 := Nat.add d d
  set D4 := Nat.add D2 D2
  set D8 := Nat.add D4 D4
  set D16 := Nat.add D8 D8
  have hb2_eq : Nat.land b (shR1 M d b) = Nat.land b (Nat.shiftRight b d) := land_shR1_of_masked hb d b
  rw [hb2_eq]
  set b2 := Nat.land b (Nat.shiftRight b d)
  have hb2 : Nat.land b2 M = b2 := land_masked_left hb _
  have hb4_eq : Nat.land b2 (shR1 M D2 b2) = Nat.land b2 (Nat.shiftRight b2 D2) := land_shR1_of_masked hb2 D2 b2
  rw [hb4_eq]
  set b4 := Nat.land b2 (Nat.shiftRight b2 D2)
  have hb4 : Nat.land b4 M = b4 := land_masked_left hb2 _
  have hb8_eq : Nat.land b4 (shR1 M D4 b4) = Nat.land b4 (Nat.shiftRight b4 D4) := land_shR1_of_masked hb4 D4 b4
  rw [hb8_eq]
  set b8 := Nat.land b4 (Nat.shiftRight b4 D4)
  have hb8 : Nat.land b8 M = b8 := land_masked_left hb4 _
  have hb16_eq : Nat.land b8 (shR1 M D8 b8) = Nat.land b8 (Nat.shiftRight b8 D8) := land_shR1_of_masked hb8 D8 b8
  rw [hb16_eq]
  set b16 := Nat.land b8 (Nat.shiftRight b8 D8)
  have hst17_eq : shR1 M D16 M = Nat.land (Nat.shiftRight M D16) M := rfl
  rw [hst17_eq]
  set st17 := Nat.land (Nat.shiftRight M D16) M
  have hst17 : Nat.land st17 M = st17 := land_idem_right _ _
  have hst16_eq : Nat.land st17 (shR1 M D16 b) = Nat.land st17 (Nat.shiftRight b D16) := land_shR1_of_masked hst17 D16 b
  rw [hst16_eq]
  set st16 := Nat.land st17 (Nat.shiftRight b D16)
  have hst16 : Nat.land st16 M = st16 := land_masked_left hst17 _
  have hst8_eq : Nat.lor (Nat.land st16 (shR1 M D8 b8)) (shL1 M D8 (Nat.land st16 b8)) =
      Nat.lor (Nat.land st16 (Nat.shiftRight b8 D8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) D8) M) := by
    rw [land_shR1_of_masked hst16 D8 b8]; rfl
  rw [hst8_eq]
  set st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 D8)) (Nat.land (Nat.shiftLeft (Nat.land st16 b8) D8) M)
  have hst8 : Nat.land st8 M = st8 := lor_masked (land_masked_left hst16 _) (land_idem_right _ _)
  have hst4_eq : Nat.lor (Nat.land st8 (shR1 M D4 b4)) (shL1 M D4 (Nat.land st8 b4)) =
      Nat.lor (Nat.land st8 (Nat.shiftRight b4 D4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) D4) M) := by
    rw [land_shR1_of_masked hst8 D4 b4]; rfl
  rw [hst4_eq]
  set st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 D4)) (Nat.land (Nat.shiftLeft (Nat.land st8 b4) D4) M)
  have hst4 : Nat.land st4 M = st4 := lor_masked (land_masked_left hst8 _) (land_idem_right _ _)
  have hst2_eq : Nat.lor (Nat.land st4 (shR1 M D2 b2)) (shL1 M D2 (Nat.land st4 b2)) =
      Nat.lor (Nat.land st4 (Nat.shiftRight b2 D2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) D2) M) := by
    rw [land_shR1_of_masked hst4 D2 b2]; rfl
  rw [hst2_eq]
  set st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 D2)) (Nat.land (Nat.shiftLeft (Nat.land st4 b2) D2) M)
  have hst2 : Nat.land st2 M = st2 := lor_masked (land_masked_left hst4 _) (land_idem_right _ _)
  rw [land_shR1_of_masked hst2 d b]
  apply Nat.eq_of_testBit_eq; intro i
  dsimp only [shL1]
  simp only [testBit_land', testBit_lor']
  cases st2.testBit i <;> cases M.testBit i <;>
    cases ((st17.land b16).shiftLeft D16).testBit i <;>
    cases (b.shiftRight d).testBit i <;>
    cases ((st2.land b).shiftLeft d).testBit i <;> rfl

def stepFast (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3Raw d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15Raw M d b) 17 s.1) M
  (r, b)

lemma stepFast_eq {M : Nat} {s : Nat × Nat} (hr : Nat.land s.1 M = s.1) :
    stepFast M s = step M s := by
  unfold stepFast step
  dsimp only
  have hb_eq : Nat.land (gatherAcc (fun d => force3Raw d s.1) 139 s.2) M =
      Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M := by
    apply gatherAcc_land_M _ 139 s.2 s.2 rfl
    intro d
    rw [force3_eq_land_raw hr d, land_idem_right]
  rw [hb_eq]
  set b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have hb : Nat.land b M = b := land_idem_right _ _
  have hr_eq : Nat.land (gatherAcc (fun d => force15Raw M d b) 17 s.1) M =
      Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M := by
    apply gatherAcc_land_M _ 17 s.1 s.1 rfl
    intro d
    exact (force15_land_eq_raw hb d).symm
  rw [hr_eq]

def advanceFast (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advanceFast M n (stepFast M s)

lemma advanceFast_eq (M : Nat) : ∀ k (s : Nat × Nat), Nat.land s.1 M = s.1 →
    advanceFast M k s = advance M k s
  | 0, _, _ => rfl
  | k + 1, s, hr => by
    rw [advanceFast, advance, stepFast_eq hr]
    exact advanceFast_eq M k (step M s) (land_idem_right _ _)

lemma advance_masked (M : Nat) : ∀ k (s : Nat × Nat),
    Nat.land s.1 M = s.1 → Nat.land s.2 M = s.2 →
    Nat.land (advance M k s).1 M = (advance M k s).1 ∧ Nat.land (advance M k s).2 M = (advance M k s).2
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | k + 1, s, _, _ => advance_masked M k (step M s) (land_idem_right _ _) (land_idem_right _ _)

def two15AtFast (M u b d : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let bd := Nat.shiftRight b d
  let ud := Nat.shiftRight u d
  let b2 := Nat.land b bd
  let u2 := Nat.lor (Nat.land u bd) (Nat.land b ud)
  let t2 := Nat.land u ud
  let b2d := Nat.shiftRight b2 d2
  let u2d := Nat.shiftRight u2 d2
  let b4 := Nat.land b2 b2d
  let u4 := Nat.lor (Nat.land u2 b2d) (Nat.land b2 u2d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 b2d) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 u2d)
  let b4d := Nat.shiftRight b4 d4
  let u4d := Nat.shiftRight u4 d4
  let b8 := Nat.land b4 b4d
  let u8 := Nat.lor (Nat.land u4 b4d) (Nat.land b4 u4d)
  let t8 := Nat.lor (Nat.lor (Nat.land t4 b4d) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 u4d)
  let b8d := Nat.shiftRight b8 d8
  let u8d := Nat.shiftRight u8 d8
  let u16 := Nat.lor (Nat.land u8 b8d) (Nat.land b8 u8d)
  let t16 := Nat.lor (Nat.lor (Nat.land t8 b8d) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 u8d)
  let r := Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))

lemma two15AtFast_eq {M u b : Nat} (hu : Nat.land u M = u) (hb : Nat.land b M = b) (d : Nat) :
    two15AtFast M u b d = two15At M u b d := by
  unfold two15AtFast two15At
  have hd2 : 2 * d = Nat.add d d := by change 2 * d = d + d; omega
  have hd4 : 4 * d = Nat.add (Nat.add d d) (Nat.add d d) := by change 4 * d = (d + d) + (d + d); omega
  have hd8 : 8 * d = Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) := by
    change 8 * d = ((d + d) + (d + d)) + ((d + d) + (d + d)); omega
  have hd16 : 16 * d = Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) := by
    change 16 * d = (((d + d) + (d + d)) + ((d + d) + (d + d))) + (((d + d) + (d + d)) + ((d + d) + (d + d))); omega
  dsimp only
  rw [hd2, hd4, hd8, hd16]
  set D2 := Nat.add d d
  set D4 := Nat.add D2 D2
  set D8 := Nat.add D4 D4
  set D16 := Nat.add D8 D8
  rw [land_shR1_of_masked hb d b, land_shR1_of_masked hu d b, land_shR1_of_masked hb d u, land_shR1_of_masked hu d u]
  set b2 := Nat.land b (Nat.shiftRight b d)
  set u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  set t2 := Nat.land u (Nat.shiftRight u d)
  have hb2 : Nat.land b2 M = b2 := land_masked_left hb _
  have hu2 : Nat.land u2 M = u2 := lor_masked (land_masked_left hu _) (land_masked_left hb _)
  have ht2 : Nat.land t2 M = t2 := land_masked_left hu _
  rw [land_shR1_of_masked hb2 D2 b2, land_shR1_of_masked hu2 D2 b2, land_shR1_of_masked hb2 D2 u2,
      land_shR1_of_masked ht2 D2 b2, land_shR1_of_masked hb2 D2 t2, land_shR1_of_masked hu2 D2 u2]
  set b4 := Nat.land b2 (Nat.shiftRight b2 D2)
  set u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 D2)) (Nat.land b2 (Nat.shiftRight u2 D2))
  set t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 D2)) (Nat.land b2 (Nat.shiftRight t2 D2))) (Nat.land u2 (Nat.shiftRight u2 D2))
  have hb4 : Nat.land b4 M = b4 := land_masked_left hb2 _
  have hu4 : Nat.land u4 M = u4 := lor_masked (land_masked_left hu2 _) (land_masked_left hb2 _)
  have ht4 : Nat.land t4 M = t4 := lor_masked (lor_masked (land_masked_left ht2 _) (land_masked_left hb2 _)) (land_masked_left hu2 _)
  rw [land_shR1_of_masked hb4 D4 b4, land_shR1_of_masked hu4 D4 b4, land_shR1_of_masked hb4 D4 u4,
      land_shR1_of_masked ht4 D4 b4, land_shR1_of_masked hb4 D4 t4, land_shR1_of_masked hu4 D4 u4]
  set b8 := Nat.land b4 (Nat.shiftRight b4 D4)
  set u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 D4)) (Nat.land b4 (Nat.shiftRight u4 D4))
  set t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 D4)) (Nat.land b4 (Nat.shiftRight t4 D4))) (Nat.land u4 (Nat.shiftRight u4 D4))
  have hb8 : Nat.land b8 M = b8 := land_masked_left hb4 _
  have hu8 : Nat.land u8 M = u8 := lor_masked (land_masked_left hu4 _) (land_masked_left hb4 _)
  have ht8 : Nat.land t8 M = t8 := lor_masked (lor_masked (land_masked_left ht4 _) (land_masked_left hb4 _)) (land_masked_left hu4 _)
  rw [land_shR1_of_masked hu8 D8 b8, land_shR1_of_masked hb8 D8 u8,
      land_shR1_of_masked ht8 D8 b8, land_shR1_of_masked hb8 D8 t8, land_shR1_of_masked hu8 D8 u8]
  set u16 := Nat.lor (Nat.land u8 (Nat.shiftRight b8 D8)) (Nat.land b8 (Nat.shiftRight u8 D8))
  set t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 D8)) (Nat.land b8 (Nat.shiftRight t8 D8))) (Nat.land u8 (Nat.shiftRight u8 D8))
  have hu16 : Nat.land u16 M = u16 := lor_masked (land_masked_left hu8 _) (land_masked_left hb8 _)
  have ht16 : Nat.land t16 M = t16 := lor_masked (lor_masked (land_masked_left ht8 _) (land_masked_left hb8 _)) (land_masked_left hu8 _)
  rw [land_shR1_of_masked ht16 D16 b, land_shR1_of_masked hu16 D16 u]

def pickMaskFast (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15AtFast M u s.2 d) 17 0
  let guard := tiles g (Nat.shiftLeft 1 279)
  let t1 := tiles g 1
  let p2g := Nat.lor pool2 guard
  let m2 := Nat.land pool2 (Nat.xor p2g (Nat.sub p2g t1))
  let ug := Nat.lor u guard
  let mu := Nat.land u (Nat.xor ug (Nat.sub ug t1))
  let has2 := Nat.land (diffuse 9 m2) t1
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

lemma gatherAcc_ext {f1 f2 : Nat → Nat} (hf : ∀ d, f1 d = f2 d) :
    ∀ n acc, gatherAcc f1 n acc = gatherAcc f2 n acc
  | 0, _ => rfl
  | n + 1, acc => by rw [gatherAcc, gatherAcc, hf (n + 1)]; exact gatherAcc_ext hf n _

lemma pickMaskFast_eq (g M : Nat) (s : Nat × Nat) (hb : Nat.land s.2 M = s.2) :
    pickMaskFast g M s = pickMask g M s := by
  unfold pickMaskFast pickMask firstPerLane
  dsimp only
  set u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  have hu : Nat.land u M = u := by
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [u]
    simp only [testBit_land']
    cases M.testBit i <;> cases (Nat.xor M s.1).testBit i <;> cases (Nat.xor M s.2).testBit i <;> rfl
  rw [gatherAcc_ext (fun d => two15AtFast_eq hu hb d)]

def splitLanesFast (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMaskFast g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))

lemma splitLanesFast_eq (g M : Nat) (s : Nat × Nat) (hb : Nat.land s.2 M = s.2) :
    splitLanesFast g M s = splitLanes g M s := by
  unfold splitLanesFast splitLanes
  dsimp only
  rw [pickMaskFast_eq g M s hb]

lemma splitLanes_masked (N g : Nat) (s : Nat × Nat)
    (h1 : Nat.land s.1 (tiles g (low N)) = s.1) (h2 : Nat.land s.2 (tiles g (low N)) = s.2) :
    let M := tiles g (low N)
    let off := Nat.shiftLeft 560 g
    let M' := Nat.lor M (Nat.shiftLeft M off)
    Nat.land (splitLanes g M s).1 M' = (splitLanes g M s).1 ∧
    Nat.land (splitLanes g M s).2 M' = (splitLanes g M s).2 := by
  set M := tiles g (low N)
  dsimp only [splitLanes]
  set mask := pickMask g M s
  set off := Nat.shiftLeft 560 g
  set M' := Nat.lor M (Nat.shiftLeft M off)
  have hm : Nat.land mask M = mask := by
    apply Nat.eq_of_testBit_eq; intro i; rw [testBit_land']
    cases hmk : mask.testBit i
    · rfl
    · have hmi : M.testBit i = true := pickMask_sub_M (N := N) (g := g) s hmk
      rw [hmi]; rfl
  have hshl : ∀ x, Nat.land x M = x → Nat.land (Nat.shiftLeft x off) M' = Nat.shiftLeft x off := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [M']
    rw [testBit_land', testBit_lor', testBit_shl', testBit_shl']
    by_cases hi : off ≤ i
    · have hxi : (x.testBit (i - off) && M.testBit (i - off)) = x.testBit (i - off) := by
        rw [← testBit_land', hx]
      simp only [hi, decide_true, Bool.true_and]
      cases hxb : x.testBit (i - off) <;> cases hmb : M.testBit (i - off) <;> rw [hxb, hmb] at hxi <;> cases M.testBit i <;> first | rfl | exact Bool.noConfusion hxi
    · simp only [hi, decide_false, Bool.false_and]
  have hlo : ∀ x, Nat.land x M = x → Nat.land x M' = x := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
    dsimp only [M']
    rw [testBit_land', testBit_lor']
    cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> rw [hxb, hmb] at hxi <;> cases (Nat.shiftLeft M off).testBit i <;> first | rfl | exact Bool.noConfusion hxi
  constructor
  · exact lor_masked (lor_masked (hlo s.1 h1) (hlo mask hm)) (hshl s.1 h1)
  · exact lor_masked (hlo s.2 h2) (hshl _ (lor_masked h2 hm))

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
      have hb1' : Nat.testBit 1 (m + 1) = true := by rw [Bit, hd] at hb1; exact hb1
      rw [Nat.testBit_succ] at hb1'; change Nat.testBit 0 m = true at hb1'; rw [Nat.zero_testBit] at hb1'; exact Bool.noConfusion hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by rw [Nat.mul_zero, Nat.zero_add] at h; exact h)
    rw [hxp]; exact hp
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  rw [AtBit, Bit, Nat.zero_testBit] at h; exact Bool.noConfusion h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b
  · change t ≤ 16 at ht; omega
  · change t ≤ 2 at ht; omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150
  · rfl
  · exact False.elim (h hr.symm)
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
  cases e0 : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e0
    rw [Bit, hz, Nat.zero_testBit] at h; exact Bool.noConfusion h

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
    exact ⟨j, by rw [Nat.pow_zero] at hj; omega, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 560 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 560 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 279 c true k (joinBits (560 * l.count) l.red r.red) ∧
      Fact 279 c false k (joinBits (560 * l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (560 * j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k, hk, hfr, hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 560 * k + x < 560 * l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 560 * k + x < 560 * l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 560 * j' + x + off = 560 * j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (560 * j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 279 c v j m) :
          Fact 279 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (560 * j' + x + off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k, hk, hfr, hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count + k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 560 * l.count ≤ 560 * (l.count + k) + x)).mp h
        exact hfr x hx (by
          change Bit r.red (560 * (l.count + k) + x - 560 * l.count) at hc
          rwa [show 560 * (l.count + k) + x - 560 * l.count = 560 * k + x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 560 * l.count ≤ 560 * (l.count + k) + x)).mp h
        exact hfb x hx (by
          change Bit r.blue (560 * (l.count + k) + x - 560 * l.count) at hc
          rwa [show 560 * (l.count + k) + x - 560 * l.count = 560 * k + x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa only [width, Nat.ble_eq.mpr hn, Nat.pow_zero] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n - 1) (by omega)).mp (Nat.lt_succ_self (n - 1).log2)
    unfold width; rw [hn']; dsimp only; change n ≤ 2 ^ ((n - 1).log2 + 1); omega

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560 * j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 560))⟩
  exact (tile_bit g (one_lt_pow2 560 (by decide)) hj (by decide : 0 < 560)).mpr
    (rfl : Bit 1 0)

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
      by_cases h : x < 279
      · exact h
      · exact False.elim (hs.2.2.1 j x hj (Nat.le_of_not_lt h) (by omega) hr)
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

private lemma stateOk_land_fst {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.1 (tiles g (low 279)) = s.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.1 &&& tiles g (low 279)).testBit i = s.1.testBit i
  rw [Nat.testBit_and]
  cases h : s.1.testBit i with
  | false => rfl
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.1 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_cases hlt : i % 560 < 279
      · exact hlt
      · exact False.elim (hs.2.2.1 (i / 560) (i % 560) hq (Nat.le_of_not_lt hlt) hr (by rw [AtBit, Bit, heq]; exact h))
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    rw [Bit] at hM; rw [hM]; rfl

private lemma stateOk_land_snd {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.2 (tiles g (low 279)) = s.2 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.2 &&& tiles g (low 279)).testBit i = s.2.testBit i
  rw [Nat.testBit_and]
  cases h : s.2.testBit i with
  | false => rfl
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.2 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_cases hlt : i % 560 < 279
      · exact hlt
      · exact False.elim (hs.2.2.2.1 (i / 560) (i % 560) hq (Nat.le_of_not_lt hlt) hr (by rw [AtBit, Bit, heq]; exact h))
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    rw [Bit] at hM; rw [hM]; rfl

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advanceFast (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    rw [trail] at h; exact Bool.noConfusion h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let M := tiles g (low 279)
    have hadv_eq : advanceFast M fuel s = advance M fuel s :=
      advanceFast_eq M fuel s (stateOk_land_fst hs)
    let t := advanceFast M fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 279 g j c t := by
      dsimp only [t]; rw [hadv_eq]
      exact advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (560 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 279 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    have hsplit_eq : splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue) =
        splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue) :=
      splitLanesFast_eq g' (tiles g' (low 279)) (clipped g' z.red z.blue) (stateOk_land_snd hclip)
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    dsimp only at h
    change trail rounds (g' + 1) (u.lor (u.shiftLeft (Nat.shiftLeft 560 g')))
      (splitLanesFast g' (tiles g' (low 279)) (clipped g' z.red z.blue)) = true at h
    rw [hsplit_eq] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectCompact (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectCompact_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectCompact g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ 1 <<< g := Nat.ble_eq.mp hz
    rw [Nat.shiftLeft_eq, Nat.one_mul] at hshift
    exact hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h + 1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h code s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectCompact_sound hk

private lemma br2 {r b : Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor r (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState 279 (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState 279 (r, b) :=
  branch p h1 h2

private lemma pcast {s1 s2 : Nat × Nat}
    (hc : PLift (ClosedState 279 s2)) (h : s1 = s2 := by decide +kernel) : ClosedState 279 s1 := h ▸ hc.down

private def mask (b : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (p, v) :: rest => if v = b then Nat.lor (mask b rest) (Nat.shiftLeft 1 p) else mask b rest

private lemma fact_mask {c : Nat → Bool} {l : List (Nat × Bool)} (hl : ∀ q ∈ l, c q.1 = q.2) (b : Bool) :
    Fact 279 c b 0 (mask b l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    obtain ⟨p, v⟩ := head
    have hTail : ∀ q ∈ tail, c q.1 = q.2 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = b
    · have hp : c p = b := (hl (p, v) (List.mem_cons_self ..)).trans he
      simp only [mask, if_pos he]; exact fact_bit (ih hTail) hp
    · simp only [mask, if_neg he]; exact ih hTail

private lemma close_cube {l : List (Nat × Bool)} {r b : Nat}
    (hcl : ClosedState 279 (r, b)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hav : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b)
    (hbits : (mask true l, mask false l) = (r, b) := by decide +kernel) : False := by
  have f1 : Fact 279 c true 0 r := by
    have h1 := congrArg Prod.fst hbits
    dsimp only at h1
    rw [← h1]
    exact fact_mask hq true
  have f2 : Fact 279 c false 0 b := by
    have h2 := congrArg Prod.snd hbits
    dsimp only at h2
    rw [← h2]
    exact fact_mask hq false
  exact hcl c (not_goal hav) f1 f2

private def s3 : PLift (ClosedState 279 (0x200000030010160000000000000000000000000000000, 0x8a4bf89e00000000000000000000000000000000)) :=
⟨(br2 115
(br2 179
(pk 6 9 0x38cd998314f14d2bc534df0c7166a597214f29a1e49e95e52c1666f9aa708654e326a1ba52c7f18526a2d54f1892bcc3)
(br2 167
(pk 7 10 0x48971185524384ca8c51da0bb614c0982a6812a75a6a26a0856655d4c43aac38c160c4c4354b28ea96514c1c66384ec3895644b109a98630630c648b2982578df36c1c6638c79a70be3ac18db3075acac19762ca2d25d8eb30d4b)
(pk 7 12 0x26a34a5d8569da14215d27a50d992d2589aa17637c910c12bc4e43064a93518217f5d55d0bb5cd4d2862ee18e9885fd5d5354b2e4162408bd92a13521450c9508f52c52cdd0a59727698e12a2cc2c42198e6085a98533e5ccc93ac534694c91aa0a71022a4bb06fb0e59a96254e1)))
(br2 167
(br2 99
(pk 7 12 0x1671ba17a7186a8b28dd1be354a30eb2c4645670354b164438c5cacea986a830e44962c1abe5b8588e38af1920bb28c595a73746ab061916bc2c47754cc30ed1aa08608c3b9ab15369c9b17d29a2d660d8532a18960ca9a6a5946541785b4a10c12dc2482f73c2d22face6a98605e043254c31c60ee6dc1ed970c4c0e438d799736edfad61835955f2bcdb)
(pk 5 10 0xbe5187761cb383741f87721c4daa6075853146c3b060d6b382c4c52045496e1aa314db))
(pk 6 13 0x5b459591306a994d13b0b53841222e269d993629885990d384d515d3253d0639565c464862a9a54d750649c26d838cc71b6a584386a96e2d452ca716626a2baa694b2e45a42cd5d4ed67)))⟩
private def s2 : PLift (ClosedState 279 (0x200000030010160000000000000000000000000000000, 0xa4bf89e00000000000000000000000000000000)) :=
⟨(br2 159
(pk 7 15 0x2e4ab058b665c5a717115636c1925594ecb84ed69296b38c88d99712e46e85acc482490e2bd3136c1622bc52abe14a75d6b2acc70588d51921926f85895e5c84a8c93847580b121c08931c4590e26cb535460a620a6b26ba9672e470a160e13763d8bf8e629a5ccbca860735fca1bce14e30a57cd38531065c9311c2df82ce639723850b1fc31c4f46d95e2ce0f64c47598e36c7f6ace7)
(pcast s3))⟩
private def s1 : PLift (ClosedState 279 (0x200000030010160000000000000000000000000000000, 0x24bf89e00000000000000000000000000000000)) :=
⟨(br2 155
(pk 7 11 0x28c569ba644182c185a46e9c6af9b61b6254594c139c0b11823b5852ca644b729433e648db05e9b657836c7853d52436d4f0df176a996e15a3542acbb39ce10df3261be0a4409662c2bb8c10b7182a7853ce74fc1754fc609cea59720c29461029e837cd536d4902c46db0a4f4df54d3b)
(pcast s2))⟩
private def s5 : PLift (ClosedState 279 (0x200000030012140000000000000000000000000000000, 0x24bf89e20000000000000000000000000000000)) :=
⟨(br2 151
(pk 7 11 0x13d1ea3940f6538629762acdf13f1aa061ad2538b495e6d89f8c395f2764fd6937cc91a919a4f45193f0e109d12a6183359518a53ca327e5385b9c634a2ce4195f2764fc29cbe841b0e57c4c53f43414a20cbe8c4ad24ecc3394df0b48d1acae7832ac3adab38e50b8b9e59d3d06d89357d3f31cdd)
(br2 159
(pk 7 12 0x14f2f264c2ca6954f32a548312d88a92e47093137c9c829cdb0cd31c262418989566f8ca9790b290214e7093b2626f8c734c2ea177335651657846b1a567cc904e59f3d45c4ba98d4c430ab39c273ad218223c2749c8b793934c334dd1853256b0e113934c64af20d8a7a36ce10db3355d0d29395e416a6589115e3855d39c2ca9e866aea0c72de65d757d427a438e718f0586153d0cd5d57137d5f)
(br2 167
(pk 7 11 0x30c649690c319a1869a8645a526a98829c870b394a518cd20d87374324588db57c524ae8a69492ec7fc4c55d2720df5349c95f30ec18658c9644b11432d253473ccfa620a114e5d8b499207338c47982578989be6d82ba5c4c3a62534df59ce7)
(br2 115
(pk 7 17 0xba8ee0bab464991e1fcb51161965d8524d518a6982e29e949354629be1623045d4c52bc37c589832ea4885588f1f72fe50d870baa62bc9ea0df4f41626fa9a50cb906855d14d2ac29a6f8b52bac38954f4e118b18a2865a87184f458942314a716ac39790bca726344e5910c086094e2d5871be9e85cd952f2ba9720dd61c5a8df38557022c32c5b870916378ae91e63afe13d34d8f18729a4f44886c4c3991534b914d0a74f4e137d67)
(pk 7 11 0xd3534c315d4ec2ba31c86b2a668315b10cd574c6818a69986334dd15d4ed7d1851ba0e1614b69534ec2246ea9ab4819a26a368895344e56934c2d24d56727a3220a12da4d4c359c9ea7627a534cd375570cb0a734c334dd1f50dd1a610253b2e1314f4a48524a71963995331cab0dd183055b3e60ccd0c70ab08c9da7a36dcb61c16a988dd5c55f)))))⟩
private def s9 : PLift (ClosedState 279 (0x200000030010140200000000000000000000000000000, 0x2cbf8be20008000000000000000000000000000)) :=
⟨(br2 115
(br2 167
(pk 7 14 0x15f0ba2455d0c8a0f1bc585a7534224c3a924fc09d30c1713d457495154578618c08de2bc9d2ecdd063952768ae8571762ae09d15e5097615d8718156cc9083165284c136c214dd9830b4a62c88c18c1b0e286c88a9ad2c98cf98318361c6c4c4abeae9392c43a660c9515b31e60cb49393947a8ad9bf27232ec795f4d46fccb86e9a560c5e4729a557d5d0b527e31c338196e09790cef393f56cb885e4911a71dd875954b)
(br2 159
(pk 6 10 0x32c2ca6089529c624c79b356c6949c8658db29d950af96521aa59395e44e44e46d9755cc3aa12250aeaa59da0b75940ed770c7059b5e09509e4894e5b86bcb769c21a9e8244c12c4cb57c3066597f52d5d)
(br2 175
(pk 7 16 0x32e3045389c99714e4782c4dd054a7a70831cb12e41927849c99905ca62d8a7a524302cba96d982e4525af09eb629887a0beb626653135eba85b53d22cc10b91ca36c604bd9ba3849509896d4f4a5ae2ae8a1852d9f312c68baae6bc8ab823c3fa961826d8e12444357b61c254152598cb39436c2da448df96d5cd3d61435e9e94d5d4ed)
(pk 6 11 0xc731e54c4e4be9891755dca980a71ca53493694a913d4e59f17563c8f0cf9755f44f456cb8aee63d910a498f36c176605774f5871775e4af))))
(pk 7 12 0x50d8718760ca99ba0cd24c2ca668a19b66e8a1992af83d83c61bc2ba86d39b61cb50c171595af24d5f52c21a6bc8f0b2b5e272bdaf20dd192f186c4b16bc2d45d5745dced14b098aba3b5a71791daaf9b619216662c5a9a32f26989e8bcb2236c9dae63be27a5d55d1753b40e534c12a668c1244a70ed32cb5066833565162d7aba6e86655d0ae962d797b3255f2dd3f))⟩
private def s8 : PLift (ClosedState 279 (0x200000030010140200000000000000000000000000000, 0x2cbf8be20000000000000000000000000000000)) :=
⟨(br2 111
(pk 7 12 0x27e26c6589d8b708317232cc957c55cbe859881087162a98a9840962378c1a9ec38668658cd1162ccb1192af8833744fc7685d89aaae4fc5a4a793f56c29e23c53b3e60d870fe588b28539b30bb54d870599960a921c588b731c64abe1ab57d3f4f430c1fc9b0a79867a83a9da6d9ce1c617932c538539662b669c1d8c71929f8cb83dabe18d4f39c31c738c936c1ce3062b62ece769d4f30d4b)
(pcast s9))⟩
private def s7 : PLift (ClosedState 279 (0x200000030010140200000000000000000000000000000, 0x24bf8be20000000000000000000000000000000)) :=
⟨(br2 151
(br2 165
(pk 6 11 0x6392a3947a83246d8ee1b756cc58648c36441726f81fc8130da92f27382d4528644b512462433b020a1152e0962394f51ba63aca1ca2f2b29691b12ca5a4bf86b5312cabc98e5dd75)
(br2 100
(pk 6 11 0x1ce57c9d861cf550c30a2dcab9e11ba358d288f172374a1986b281baa79870c35e56506f89b1ac28d9f1864ec9fb0a5d5690df03f03d553286c398673820cdf57d3d)
(br2 110
(pk 7 12 0x53db735e3786bc6f5f4262262d7aa60de18662565306a7b0e29e2655f04e8988de1f457cb52ec27a4a8b290616a3b93930ce709c98612a1313944aa9e5d95e0de2d44c85789b0c36bc55cd79660f56b4b8a864c42d429eb696561cb485e2be16a4e44c89b594166c2ad224b9e2727298e2ca5b49d9311692764c4c315710657ccd039d5330c5d9660752cc2d4e716929e57dcf31cdf)
(pk 7 15 0x2ea478c293d0a11720b94c42a9062cccd1ca6382ccc737c60876a0316273c9f837c76a7a33e9caa617920c5989e9ab23d5709c9266bc16e708b9284bc93153c2623d9cb50c3525c8ed02ec830ee5c8b337c5b4e11ca0b52a45d8b69c20fe284599be395871811be394a19395f4b498618e1d44a8254c33d4729b617664c63836d310ad8c22a4c32cc2a4b9304e7))))
(pcast s8))⟩
private def s11 : PLift (ClosedState 279 (0x200000030010140000002000000000000000000000000, 0x24bf8be20200000000000000000000000000000)) :=
⟨(br2 167
(br2 180
(pk 6 8 0x2b6be9650954bca989c94b03b8f63052f2a62a856d7d2ca144594b6b1230e32a288d58d5bf6176e5b12fa8b29f52721b67d4bb54c6f)
(br2 165
(pk 6 9 0x1391a959437dcb0aa1875949a861d652ba4d4bb0be98325e1974d47b704594ae8dd69cdf56c34ed28395a55745c461c074d531)
(br2 200
(pk 5 8 0x4e427297b5222c60cd3854d8134a4a8ed5342bc50897b5e272bcab60bb0ee4a8e517d5c531)
(pk 7 14 0x695ad346182cf9670639572ec6f89cb5a67c3d453aced3856cc51810f630a608dd594875311bd4e52f1c716569ceb85889898e37cb919f0ce16a638df3b58312f09525ed28de8e12da9c9811be25eb28a9b2e34ec18ae98119f69c2c2d38d29651b46eb06a686152f306988c08719760ee1061eb861af2dac196722c69c308bb6a4c120f38215718da756d87))))
(br2 151
(pk 7 13 0x1691a337416532afa8cabb6b48ca9575cd5b0dd2ca0dd6bc4797f2e6ada7a27a2e25b5311ba0f50dd5953d0629ba9cb0e06fb0a98ad2a980c768c6fb4e5fd751751cab482cce516a9c8de86246c59169d5b2d2b2a960e617d604549262ca7181c21442d2d7bae21adeb2a1c26f5b137418abea6212a7dc395a9304bb1650c12a4654bc8b8a1a6a5bd071144af16552d43)
(br2 171
(pk 7 11 0xb48588c74e438c4d89e8db2ec4c4c707313931c8f1bf1790b11bcbb5dc2cec3aa6bf8cf94327227ac896913d2722cc60b0e272525790bca726440bb6bccfb0e9e84a93527abaaee57876d7d2ca1ba1ba4c5874d45953d1391a311e7654d13d11ec382b6b3a9abeb4e1310fed98ed2e20b38e270c2ca9e99f15c70c7f65c5db0e29a4c56954cdf)
(pk 7 12 0xe517cd318256cb4a964e46c4ad8c105aa6ac48ed17569ca983f95322c14b254459c660c182288ed306478bb9b305328635e47b561b622ce31fcc75fc2b665d4b27a0ed5341da1baada9abe865c5d476a9a3747f0c4b3eada96d38754c099f35ec38d7af21ba1876bc372c3a9a375971fd53076a9a4f58337c6449e89c85150c272699895dc274a693d60caf))))⟩
private def s13 : PLift (ClosedState 279 (0x200000030010140010000000000000000000000000000, 0x24bf8be20200002000000000000000000000000)) :=
⟨(br2 74
(pk 5 9 0xae95e598b90378be82f60c4fc0e8a124cb511611671860cb52acc7)
(br2 151
(pk 6 10 0x438a72ec7190d1ca2da4f42ecc28410f2b996616a1fc508bb05a85220498873421d5f2d472976598a79c663813a428d52ec10a354bb29c53c355652d4dd0b50ad2ccc9)
(br2 158
(pk 7 11 0xa95dc1669fb6627e5582cc6eb2a1523556109c956af83758f306b3b0e26a734604af316102615912e60af07d10e569732cc98b0e08f524afb465a834c9a8658d356d9f2626f85849ab2a52cb98b29734fc1773769a98568437438c459566cdb157d5d)
(br2 165
(pk 7 12 0xae9ca11e1966fa6a26e37d651b30fe71cbf862d350570da72ace4dc292658e353dad0ad1922fa2e4648ad8740ad4d4b2b623129c9696b44117d0b497757c63db7594a6b220d362ca18b4a6208b37cc3b2217d0769898d5e437c238658c929cbfa7e272342d889cb0e31abc86aabab387a9352ca9b857ccb53c790a916a2ba6a8c688918d82c575b30dd11e2ba59b0e21a3756726e302a7a6a17d4d437d4d3d45d)
(pk 7 10 0x1436cc5595b0a7b660fea998361c2b4535951b72624fd855a44fca194d64429d370394a72ba4486d1732ba30630629b0e1aaad96613963ca98c19aa31cab0ae9a6152639c613a2e42b86f84e88215da10c29be53c8332c79)))))⟩
private def s16 : PLift (ClosedState 279 (0x200000030010140000000100000000000000000000000, 0x24bf8be20210002000004000000000000000000)) :=
⟨(br2 84
(pk 7 12 0x538ca0b88ed5749884490239e6dcba98124cb5010a2e9664c4b51425d8e331c1066f8a7b225cc2beae8af9be53c0fa275351752d45d52c2be59cb50b511a6fa7a658b28be8250ab5d42cc558ba97827e4087b2625a8a121cc5)
(br2 64
(pk 7 12 0x988b28f254c9e84c49b86fa7ea585ba7a318c68c687f2b66f8d8b2a2fa27ed389faeeaeace13515a27e4c48529c2da429be5882841fd754fc54ca795f27e6f824c65c499a357c2b96a27e2d4df34c2449c94f2eccb032c8f1265a85a8620b54c4214b31e42cad483c8d30da214b306596a5753f4e4c7065aea59c978b10b51664fc98b62012614b697d4e4c5)
(br2 99
(pk 7 12 0x6d0f4c882cc851ea64897887099174b509d09d37c7684e8c91265a8621da2bc5755f0ed12f2beb995d2cc10a97842826c4510a5a90e2c5310a593d61c76a9ac08ae876b524343b4174614991dab995d2cc16ab295d4fc2bac38ed535390659be1a62cc648659265a8499da3c82742e2ba8af24c114992d4166285850da62824cb54d4c1)
(br2 89
(pk 7 13 0x354608c513226a5a86282b9c334c57b0e196162628d537c2d4ed13517530e6544fcca9872ea52cb513f3b4870174b53152f0509be58b120b508d35464a5e1daaf8628c93569f8af9a6b98c29351a714b6fc4f4a12fa5a88513d2ea5cc2d46f8d352d3f1850bea965ccb559d5d)
(pk 7 13 0x2e64c4ad8c51910b164cd489b9b13246297607914eaf85a86f1be9f8b288553427e5384f55f2d44fcdf22411e5a8df144d309884e95f18a9f96a27e6f99613f29a5389304283b37ca185691e24c8909314427e1ecb51be65834c6553f2d4ab12f14d53cbb1dc3526a8648873141766f8a718a559109572ce27ebc89f93d0f21b10f2a6b3e1aa9898937c59d5d34c6d)))))⟩
private def s15 : PLift (ClosedState 279 (0x200000030010140000000100000000000000000000000, 0x24bf8be20210002000000000000000000000000)) :=
⟨(br2 74
(pk 6 13 0xde30ac09a95ec488bb296286132608604991daa682040c454840b062b81758124cb505aabe4bc608a21e4b304c4b56043b4a92ecc71750614ec9662ecb529eb094d31415e2ed5d0de3b4d5)
(pcast s16))⟩
private def s21 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf8be24210002108021000000000000000000)) :=
⟨(br2 167
(pk 6 10 0x6a45482b95a29c2d2254b112f12f10c36c770dd0e65e4df29c0db1dd352b436cc197d29a629763065f437d350c714e2b4db2ce1aa314ad8c12c4cb0d506a9762e89a8d56bce3)
(br2 159
(pk 6 12 0xd29831795dd5d27a183574d19795d44f471c3b85dc699a332c6fb6269d5d18518325e2ad795d55f0285993626a8dd6443120d2634ad9be5e5751e761569)
(br2 151
(pk 5 7 0x5c57d0df2f2ba861c37d69614b6aa61da1a33626ab221aac3a7a09e98e5a8c516d35543)
(br2 171
(pk 5 7 0xd337c4f4ed1a52eabc8374df06e9bed19796442da9e8c6acec3969)
(pk 7 12 0x32c7f1d30ed38cc70d78fe14e61c5f2ec32ed7831cab1963d9be0cb3326855d14b27a768bf8c561c1ecdf0ed0ed6046ecba8614a496ad8865b42ae85d87b37e0f1542baa58951622b45482ea5596a2c44a9aa17f61c17d34cd1b62ae98218131c3554b1be769120be1fc22c6fccb1b638cc70ae9a352c29ca186736cba9a637da707f18e1566980d563cab0c634d4b0a931ea695337d67)))))⟩
private def s20 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf8be24210002108020000000000000000000)) :=
⟨(br2 72
(pk 7 14 0xe3194d515225e5d4a116d6e45d4b50d486abea508b6b722ea5a8aa1c60fe15cdf17534da706daba306162bcaea9f86357921a0d69dd4fcc6af26042ec9f9676855d15f25e25e63caf9be1aa684c0aba15f4fcc6af2ba8575812ea2eab3a9aa5863d7512f5e4768b3abab980b529cbb1be6a84bcbb31417952d5f2ce69b0e1351c612a3f8bb06da6a5d4b39a6608a682ccf094d37d753157d)
(pcast s21))⟩
private def s19 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf8be24210002108000000000000000000000)) :=
⟨(br2 77
(pk 7 10 0x5d44f59918f604549692e61a55e42acad9be2ee21a5c5735753f0284bb5e45f4df0c2af22ea5b44f5532e26f9aa0d537cdd0c2ada76a5e16218a644bea5e25e0b15f46952c26aad831c5e4aea923146952ccb029a5498a354df18315a2a4c736d4f)
(pcast s20))⟩
private def s18 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf8be20210002108000000000000000000000)) :=
⟨(br2 122
(br2 167
(pk 7 13 0x37c3064188f126152308479be6381942142e9066294e09d11e638989be09aa9645ab6152b899614b116374c738c1429a965050ad23741043d024dd32ca6e80f455535870dd0dd0cc5a59f30ab885e41d85730a4dc8312638d5b36c67ca596513160cbc850cdd06db0a4d5316cc2849897956cb10ed86a912988c28aa296262c18c71aa278534448b13740b14c5853543f254bb)
(br2 111
(br2 196
(pk 6 9 0x8118e2ea4d56718757c1672ae9884896662826e9a942244d536c26ab38eaabe26ea989aaae588d584e4b33152f)
(pk 7 15 0x5d8ad93f3145886e8b13944fcc71750e50a698a354db0991e54b14d10a588d2a7a1751355f4b8a961b169d4d2a6b38b88b88b8b465e59113d2cec396955c31ead9ab4fc0b352d7527a97a6215626e5d85d8cb0baabe5f5311a32aeb48588a71672ad4d1cc0a90ba9e8af9625d8cb14c3941425d9b669b3e02e96a10a5896636c5d49f95b17d2ccc50b8a7e59ccb04c44c45d52cb534c81))
(pk 7 13 0x31c24c9f9960ba4f4d30ab14e32cbf9761c61b69f82cdb32e2698bb0d30521562557353419634d3f17613d6cce58bb13d34d570c0a7a5f4b4a865ab2a0d1abe5d8649a60b72ec0b30be47a964f4d30478bb36c58aae0628fec798359c9794e19212617cc705985f31cab05dca98ab1dc5387f14317d5f2ec55cb39a65ab0e13f34c5d855d7f09898e97869a7e45857c979662ea988b886488d4bd3f2d417627ed18853142ecc9059abe4fcd326579)))
(pcast s19))⟩
private def s17 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf8be20210002100000000000000000000000)) :=
⟨(br2 87
(br2 167
(br2 113
(pk 5 9 0x12a4c8379620b0897912c18439b66e9760912ecd503061b9523665d95d6bc2844c87d116254911675ecc1)
(pk 7 13 0xc922c264e506f2041aadc8dd0d517c3120dd8329c4f0c48851cc374631b91ba4190e1953144492f254049a1a4c58937437c429421312ba6e8c920c2842558937a16d5a4d503e9bd074c926cb109104ab2a5847318335249849830e5db2a18248a5e0aec78de0bb324608c7264354df1e73561351f46f93a2dc10a6e8c931c9b15d0e624c24c991be4783746315d30e24cc929cdb))
(pk 7 11 0xb38c567c2c58910253424c628c915627a6996a0b311e648d3059922314a70c918a2ac6996ac385985893d2ec4f4d318a6f8ad93f139292148648c52b4c4af2143314224869321a626a4296a05f3262153f26a525790911623144d4bb17515661d5f02c4d54f52f37c1761442c4851a6af97d57531))
(pcast s18))⟩
private def s14 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf8be20210002000000000000000000000000)) :=
⟨(br2 92
(pcast s15)
(pcast s17))⟩
private def s12 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf8be20200002000000000000000000000000)) :=
⟨(br2 112
(pcast s13)
(pcast s14))⟩
private def s10 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf8be20200000000000000000000000000000)) :=
⟨(br2 97
(pcast s11)
(pcast s12))⟩
private def s6 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf8be20000000000000000000000000000000)) :=
⟨(br2 117
(pcast s7)
(pcast s10))⟩
private def s4 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf89e20000000000000000000000000000000)) :=
⟨(br2 133
(pcast s5)
(pcast s6))⟩
private def s0 : PLift (ClosedState 279 (0x200000030010140000000000000000000000000000000, 0x24bf89e00000000000000000000000000000000)) :=
⟨(br2 125
(pcast s1)
(pcast s4))⟩
private def s28 : PLift (ClosedState 279 (0x200030010140800000000000000000000000000000, 0x40020080024bf89e04200000000000000000000000000000)) :=
⟨(br2 174
(pk 7 12 0x5c59b13554c32c4f838c7297e56c65827cd326ce703941b13e32c9b30c79aee0e73c2468a10d51ca2ea7198369432c32d9f2ee196fa85d5a51423165fd69224284b497a4383548d0e717527da51a5284b957c32cc18c19ce0e760cb89b63cd3f)
(br2 158
(pk 5 7 0x1a61a626a7198629a29434d7537c294d88ba8796943ec8d3047682244a9715d4d5)
(br2 166
(pk 6 10 0x18a5d5cd3ea08130c76aee18f0d9986d18d98d9986c3aea0f3644c5834d913b57718d302734c8af2ab8c3862af2a98468510769cac89791775d42f2314d318112a315871831c6ba9721c62ec2eca115311a558fb2955f)
(br2 186
(pk 7 14 0x162c38698f30e6055b1211cdf2f24fdbd17732c2944bcc11c9394797345dcc3b2209f30c798bf18b34c1e61e462c9f0f3645cd0c3316deb0e0e730c39cd368c694c8af2ab8bb86a9971876ccbb90e2e4c186f97738d5f0588c31ad1426a8294a132662861b466c4df0d19ad3547946d8d32f43548b177346c99f63fa1c6774e510094238dad5e569)
(pk 6 9 0x34a5dc5bd8d1910c3b226c45dc1b6a1bb6d28c89816755f2b6bc8a3839cc314ac38644b937c17230e60b4a6055f1bd56d71)))))⟩
private def s27 : PLift (ClosedState 279 (0x200030010140800000000000000000000000000000, 0x20080024bf89e04200000000000000000000000000000)) :=
⟨(br2 190
(pk 6 11 0xf2879972061b2e6d8b79a65e829c8717a3a82f6618df5d4b894d09f1962445c8d88b9122a198357c2ee2f4b8986b498a08d30e5e460c910e71c632c4e9721b65eabe2ee7946755f5bd350afb2e1862ac6d8c539c95)
(pcast s28))⟩
private def s26 : PLift (ClosedState 279 (0x200030010140800000000000000000000000000000, 0x20080024bf89e04000000000000000000000000000000)) :=
⟨(br2 117
(br2 152
(pk 6 12 0x34c17a2057b322618db0538fb2f475187051c9f1b64c8c334c7d838cbf1a65c8468be8db2fcc14d44a86e4c30c334ce5)
(br2 187
(pk 6 10 0x34c32c27cd31f6608e50e50a15e41a6bc8a10d31424caba29c7d97a17d2e44781c6bcb3e6e4bf1752ca508b29f66181a64fa6a5941a650c9f25ec382ea4d48754ca392f3ec61c2e5752caae817e9ab3e0a1295b930cc9)
(br2 197
(pk 6 10 0x15327e57cb78b7b1e16c2a636d5f06499d5952f61c30c3955d1be1c636c1824f92f30c3e8ce1a61f46f88eab8618db29c26a468a107d9a65e86f8d31423ecc30ae9615d464d3532547)
(pk 7 10 0x37c294c30ab9751066f832d352ea6193a186186438528891366398211e1ac27c23cdb26436ca715328e619a612f61c4f428c770aea38cd9a537a5d41924f96509f2ca3582888ec384a8649d51d430ce30e51ac3044755d792fc2ea4d49d18228e698274c937cfb))))
(pcast s27))⟩
private def s25 : PLift (ClosedState 279 (0x200030010140800000000000000000000000000000, 0x20080024bf89e00000000000000000000000000000000)) :=
⟨(br2 122
(br2 111
(pk 7 11 0x57c1f4c31e4b486198a1714d4d505f4f3146628a39862ed8b09aafa2bea6b3e1860c34c4c715228e2be6384c49d32c5d96235432cb92ac2be56c9f97206aa62594a68da4fc4b98a394d30b90b126c36c36c9b67c3145d8b493f12c2ec9b62d37)
(br2 97
(pk 7 12 0x9cade56c2726994707543c9a6bbaaea68bd9911694c4c0aea1bd5a57d1775942b611631d9b39c26250aa62ca4e52f1bf5bc4f4f485a54d5ec65a8ed184d45e54d284534ab0ab8f35dc978a69350f334c5588e1a66bc55862c8839c813da2ee67d5b5ec2b6f698b2eeb289e94d4e58702c4e714734c64ab60e35dcb7ad20629a626d77595b1)
(pk 7 12 0x25c478ad9e62ac728bd06997a6d839c3ac8f34c116739762acc9036c872ee4b8a5314326558989e636c1c679aee29a4fc34c1026e4d31c67992f5dc4b15f21c7594e04e97a2ecdb0c73541aa2449d0f2394ab07998a1b65d9ce0db5345dc970e54c4759a627e1655dc970f6294c90bd1711563cc7286d97a6985098a19f09a56c5dc971d6698569f90929f84b8eb1e4c92642ca738d98f355c12a98869931316a693551c55d2f22d79)))
(pcast s26))⟩
private def s24 : PLift (ClosedState 279 (0x200030010140800000000000000000000000000000, 0x20000024bf89e00000000000000000000000000000000)) :=
⟨(br2 167
(br2 174
(pk 6 11 0xa1305350db3547287285184a982395a53025f4910e726c30e18ecd97738c1966093f3cc38d5f2e41ca324beaf20c117a9a8d51ca989690e5136bb98613f36ceb)
(br2 190
(pk 6 10 0x694ad9864c44c4f526a1860c55c5691b74c48b0e30d198625c44ab61f60c30f27a9927587d8e71c698b0e1c92e230ebca6a09b172568da8eab2832c5c8914c4c530439c3045f9863ace5)
(pk 7 10 0xf30f08a130d770e719238cc18bbb4a2ee6b56f18732231264464b62adaf21926c4c08c08c398208d304d51d613a30577694136bb8f3149316738a18f31ce61cdb6f5710c0ab6186b487d55b2d2de8645b117760456c8b0c51d633b0e01938c5a4bb9863526945097225e30c6d9d66084dc759b61962e4e74fc30c30ce739565)))
(pcast s25))⟩
private def s30 : PLift (ClosedState 279 (0x200030010160000000000000000000000000000000, 0x20000024bf89e00800000000000000000000000000000)) :=
⟨(br2 167
(br2 154
(pk 6 10 0x1b628619c4e97622c186c39d60c32be5d86db0615f39c6db560e35dc38ce71b63cc61c45acade98e262374af8db1ce6f937)
(br2 190
(pk 6 12 0x274e718131c302384dd0afaba4e4d486fa62da84c55d272e296a116385650dd3146d4e285513a22c62834855116b2b7a0db2545a8c5131073a623b9c906b0fe5a96518a638988eb2fcc1)
(pk 7 13 0x18222cbb075b0e304c31b60c498261c61c772c2618304c52c215a719721ce1cec393f3acc70db03ad8718221c3baee25d2f1691d673836cf34fcbf017e9794a2e439c8b6ac29457c739d6c3873a7e6f81c6989163261aa594e30eb30c79b0e1d622cc10c3079b76182bcb0e7841e66acb56043acd58c12e4c70e71161d6c39be31264cd99774fd5d)))
(br2 112
(pk 7 13 0xb2aee798db1810d9a7e06abd2d2aee6055d0955343acb995f13134cdea6aa38599ab14d61c38c5347f59c5354726e1aa3253f0b28eb4fc13aaf976bb82ce9a8952742cc5f8a697645b0205a9162fe3742d4d561d5f0d54fd3139c2ba5f40faaeb8a5a8534b3abab287394714726c4fc8735416a4e85389b22c2cc4597e2ca2d4d31b6c083d89a9a627a6a8db4c4df04586fb0e0d884919e0314ebb9815952f)
(br2 152
(pk 7 14 0x30627c3d86053d54c5fd6929a1da2d271828ce3354bf1690489160aa14303c3b94731c18e439aac385c89116a354c107197130422c488b93557557ce706daea0db0f331c73aeab482fe73b4e0c739d7718732eafaba9f8da87d1e639c34c738f337415321d5f16951cb79aa6f817710e30dad0bbbb63057135429cbd5d42d4baafa0e31b6baabe54d2f)
(pk 7 10 0xb932469a8e4fcbf18725e0d2608c313f17630c2ccb90aa649ce1ba17629454c9f324df0bf0bb31c6e82a64fafe1823246997e2a673a8e14339d3f0c94bd7704f9822ea304c709d32434c3745757f31c73a8e051a8e4e86737c182b29394bd81))))⟩
private def s33 : PLift (ClosedState 279 (0x200030010142008000000000000000000000000000, 0x20000024bf89e20800000000000000000000000000000)) :=
⟨(br2 167
(br2 159
(pk 6 9 0x2e2c38375895bc36c4f860cb5192638c8854b125fb621a90c76d4e596f1acc4b4a31eb48d38e72b61892846eb2e14665c2055b2d55d)
(pk 7 12 0x2b65c43843347096a0cd524f55f44dc5bc5bda730656c6b06e96a61aca262ae84c4c51ea0db5f4375b54d40c96c4eb2b6b285a965574550d39861a760cc79d63629895b19c5a45a4c50619ba5a56526a061aca4d433464b266bcdd1793921866e8e74c58722c2f2628b50ad98a3d587014a648b90c720c9cb7af18db4d49d))
(br2 152
(pk 7 14 0x5e5a530e3d407d07d2a5912b6b895d0211a62fcdd1c29a8c519b31e18a1a97f1911ef0b11cec7b9a5748105342a66cd3ba6ba8bc8d88db132be8c69b14f42ba5086195d2a41e45f49d1811f4b901d932284dd4d42f2d585e58d302c394a1712d2be98a36663c2b65a4c56c4bc8beababaace2ce30e2fcdd2f21815c53d29a34a734bc84345c4797355b2ce3625e5695d5471690d89875d4c695d058aea2fb663ad3f)
(br2 117
(pk 6 10 0x6d9cf30e0b30c910c5396f55c29a64d7551d8b09a9d309a26a5a89ab0eab947147064ba610d55ca396a4eaea19d81)
(pk 7 13 0xa690e30c9a8c49352ca528e696a3122ce5746199315d5a565055d5d5a4b562c2d4358b1175334698db0c72ae39c1b631d6706291631d476cc5d4628b498e36dc721c5a4a68dd30c2f2638bc94e0d634e6fcbc9a61bac3ace1795349aa8e1bab78b486689109a172d89cd1b46d89917c29ab38b4b6217955c36b9a26462986cf82c4598813746c46ace08a9634be8d8aea30eb297953406b31455cc32a56962cf5))))⟩
private def s34 : PLift (ClosedState 279 (0x200030010142000000000000000000000000000000, 0x20000024bf89e20808000000000000000000000000000)) :=
⟨(br2 115
(br2 167
(pk 6 12 0x1863242fc0d25393e32c649822740ee3153107a82d86b60c931867584c8629720379422e49317e7587198660860935274c704ead20d9b0e63a620c58c31229a8b4891315313048b0638cb2d418a638cb5953f)
(br2 97
(pk 6 11 0xf50a689aaf261cf559c17317c45b7e6a418a988de2621548f0e108b3529883153117529a5e5a92fa37aae14731c30e7a92e0c74c46f59d7f029d872ea0fe1ed473acbf)
(pk 7 11 0x13f0952445c8a494d2fa628604c914926a4583159f3662d4c70b5254f50ba89931c6984ca8e4fceb0d30c722c4d4a496a708cb94727e0b362ce11393d413e1c63f8bf55cb394e06b4c117d3157531a988598c51a67a93209fb3e4398b09f9b321cc5a620b3324639c245b0e13e14e5f82eac08912fd4709117f2e53f05a96560434d8b384304b897709155c1a767d732fe0bcafa3759f17eb3a6a067305754c55d)))
(br2 95
(br2 167
(pk 6 10 0x56c79182274254374791822747f09aa620e34c4758ce12a2d438c87172294c10c526a4e98e0dd1b6568549716241fc0c7152c187f694245b52d4312d28b38b566d655753f)
(pk 7 11 0x5342ba3ab6a18728486aea2f2c08648d362c1751824a8a9952c585288717330c146ae8aea7a5aaee668698b918a1a6c38991863b5310a69351611e5871a67085d4a49d639a4f45256538416a5d4cd1c259cb79da2640fe19cbaaba98a7e0dd14ac389a89ab0e5a8ed1870ba9a55dced33537))
(pk 7 11 0xb49311c238c3427083ad810e14c46f11ebf83acb4b025dd6f05243b5753ac7096a2641dab395d4c433e5a9ea9f82cc5a9da3847aa6e1ea3145f4315a51795a5650c10c12555d06f4691b6608e14d457415ceb0595873accd1c25a827e7a8a13ac4fce13254f)))⟩
private def s32 : PLift (ClosedState 279 (0x200030010142000000000000000000000000000000, 0x20000024bf89e20800000000000000000000000000000)) :=
⟨(br2 111
(pcast s33)
(pcast s34))⟩
private def s41 : PLift (ClosedState 279 (0x200030010140280000000000000000000000000000, 0x2008082cbf89e22808000000000000000000000000000)) :=
⟨(br2 163
(pk 6 12 0x2a614e2e62a69899f2845e4c3b526fc384435750a73d47f15312629c6593ebf853b1e17f60c3185d58f2fea981ec5f1426197e11234d5f)
(br2 175
(br2 118
(pk 5 7 0x5cb0e32c604ae93d34cb505a8a96046fca6a62728574bc99d60575)
(br2 188
(pk 5 7 0x5f9712b62a62b621bc65ec56ccb8761e35f45082d55d62c19669b3e6058d)
(pk 7 15 0x893b611c358c18bb29c304708be814c8165cdf9a631c8f1bf1764fa620c938ec1b1606750c8693113152460565059a6256c2a6638c925c306989260b88b31ca9890d286698c723c434d194327c54cbf2d4086182a1b6668cc1868ca19a636c910cfb16b094ec387250bb2e524306df97d5fc524bfaee1ba5a4488dfafec08d2a010b35f4f08a99a361c302be9ca32e29cd362d5d)))
(pk 6 12 0x499b305f14278d5d2f2366619a32a60699325a8539a32ba9a93e2ea1bc478b899737e64d9b19354d7f1530ed1535fccb8305431a65393e0c129cad91ec789a8539825d41323b5b32cc2e6ad8a730c67c4c4a154cbf)))⟩
private def s40 : PLift (ClosedState 279 (0x200030010140280000000000000000000000000000, 0x2008002cbf89e22808000000000000000000000000000)) :=
⟨(br2 159
(pk 7 12 0x346060da332cb556cb4aea6345ccaf85e4a137e6cd835740bf36a358c7ae6b28c196561c76832d833aa173594ba9421a7435bf57577034ef58a137e34e98aba37eb4b061d5352c18c48f568c9305099b32cd367c4343b54d05caf237e5a8ed5845e56917f5758b)
(pcast s41))⟩
private def s39 : PLift (ClosedState 279 (0x200030010140280000000000000000000000000000, 0x2000002cbf89e22808000000000000000000000000000)) :=
⟨(br2 167
(pk 7 14 0x5c9431862d2608374648afb4a71587048a925a4c12d436c6f46d95f50c6f4c9b165e41867048f2f2a48afa721a324c61ad2728479790bc9cab49313d455c61d7102ed87182b8939326498e197730d350bc9860253ce27cb50db55c2fc4f8ce1931dcc73045a53f18332630661b0eb28ad8588bb27e868cdb261f721ad289faf23242f2728bfa7e39b06064b06c38bc85f1815f4e530d5d)
(pcast s40))⟩
private def s42 : PLift (ClosedState 279 (0x200030010140200000000000000000000000000000, 0x2000002cbf89e22888000000000000000000000000000)) :=
⟨(br2 99
(pk 7 13 0xa183c6c1aee15d3c6589894c493057d5d1da989b616a070aba3b57f1695cc5a43955d26abcaee14d2c47081892d510962ba94d5e42eab78a6afe618ed4c41babf99315d0e35fcc98d28b2bc84f4ba96a374b4a62c0a8e14230ea18b08a1a6a30eae8b89492c2b2b062622ec608c91e92845f874da31b930d9b0f50a1ae29a89a8e557461d6560cdb0394c3b461ca61d8324c50cdb57d4f)
(br2 163
(br2 61
(pk 5 7 0x4c4bb8538c333430c3c992192608659bb4fc0aeb7e2f986374e5)
(br2 97
(pk 6 9 0x28c6d434d5d26abc8274cb132868a113519b33e19f55c518d60e51c2d097511d796041c69a8bf9ca1712fe5bd7526a5a8a6b729882e63caae0a755c9905a8bab8e08d5d072b8ebf85e8e555c671bb1753345d4a128d8b)
(pk 7 10 0xe532c648de196538830265e318c1c2ae987187184f3b067186c57526a09618ce534c2eac087095d2f21c2338cb2d44d498932a983357506518b34e2ae28de32d438d3534c78d730b51da1612d58b3420cd2d575064a6a4c49954c9f)))
(pk 1 1 0xdb)))⟩
private def s38 : PLift (ClosedState 279 (0x200030010140200000000000000000000000000000, 0x2000002cbf89e22808000000000000000000000000000)) :=
⟨(br2 115
(pcast s39)
(pcast s42))⟩
private def s37 : PLift (ClosedState 279 (0x200030010140200000000000000000000000000000, 0x2000002cbf89e22800000000000000000000000000000)) :=
⟨(br2 111
(br2 159
(pk 3 5 0x51b062cc9894f)
(br2 186
(pk 6 11 0x32e29c325571532be738648ed33a2a5470434b530c58851cafb3a2be6b579324768f527427ca988328e3382f97d32e29c63ce30bf99d54cb081923aabaa699351cb7b161862c41865a9ea1861945a8bf33531)
(br2 78
(pk 6 10 0x31636cb31b31b66189aaa6ab8b094d1a14d5470db0e72d49aa9e2fa7145e4385310c353d3503a93e30ca51490599ba9a86dafa7ab0e2c25bcaf8a78e72be9a857d35535cf)
(pk 7 12 0x15f28e32e38caf9472dec589e8a98bf16f30d350c31ce7aa621ce1ce7a88697d35a6bcc98448bcb5a5f5b10e76f5650c34d54f0db0a398639c14ab293e4346db161b615d21a25d8339d4f031cb527c73a622a828462cb31bf2fd5310630638d47039cffb066195f53c67))))
(pcast s38))⟩
private def s36 : PLift (ClosedState 279 (0x200030010140200000000000000000000000000000, 0x20000024bf89e22800000000000000000000000000000)) :=
⟨(br2 151
(br2 186
(pk 7 12 0x1915e41ca738bda071ca5f98614916939cc71ca5a82c4328b517e668b937c08728464aae51c59419aa98768dc8c673ce32deab8c48e351cbf1a32a60fa64d651a34c4b49cec5856e071361a919ce70e50c3346ab95f2d430ec59e52f2b2b0216a2cac38ed0c90c8acac38ed31d77)
(pk 7 14 0xad89119a17a2be5bd873d45bc19aaf96f304950a798e33a1a4bf3943d40c130c5e95f2b65a8f54c5710b51cab4859a720b8b5e74cbf0284529ea374c753c7858b0b56045e4fb85a97e2f20a53d46eb4a2e23627a8dd6f54f0ce97ec58f21c60c93d5bd3165dc550bb0e30c20a91ac9916a5f86e98e6087a8b314f31c1125a8dd33a5f9ca4fd65))
(pcast s37))⟩
private def s49 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20080024bf89e26a10002100020000000000000000000)) :=
⟨(br2 72
(pk 7 14 0x2b410e45833aba658db2ea13e3462eac39531121555f27e10e26a3988f1666596a25415f2d456af2043b46af9675746d8234a70bc85591eaf8a4a7e5a82d55d2b4d30b51962fcdf3941b534a698bc9965a89529a76815f4fcb9af217e2eda157415d1be3394217664c21ac388694232cd32e660cb55d4d5037cc3b4e2929f830eaf9a62cdc718f2cec5857d791cc56cc5aeeba857da517928461c2a86f9b559d7d534c5)
(br2 151
(pk 4 7 0x375872e256cb4afa1a361c6f8abb166cd75)
(br2 159
(pk 5 8 0xd998b15b61c6f9795d43546c4b8895182baa7a1b32ee57cb30cf9963165987360c2eedf95b34d5d)
(br2 175
(pk 7 15 0x30e2f977406a98c3a861da67ce3068ccb1765a8d515d2c4182538ad11e218588521a618b33add94d5745742b5bb29a76bc618709a2055d0d32d457427dbb29a768ee1b15f4ba98a18a1444b95337c5513d1b319714978cd317538c0e3604bf84f22d535746ccc5850c62bbe2863143b94e69822cd538d870c70e327cd998b68c16a2c4d337da718930e1b12d40c85ab662babbaea069b3eae8558b312a5a9821675746f9ca27a3544a8e53b489)
(pk 6 10 0x17f1c163cd385fd5315d69d9f06fa6a5742e2aead25d4312728ed5e5b314318f2fe598ba9c60932a6479a6bb8d98e3029db323c7195367c54d7f1790b31c6c3b1e1b615d77c2d45391ed995337d67)))))⟩
private def s48 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20080024bf89e26a10002000020000000000000000000)) :=
⟨(br2 92
(br2 111
(pk 6 11 0x6a8c50da1dc4b8a121c55808f2d4795c451c6c43284f06a358d898aba902698698d50d50dc31c6598b17cb3)
(br2 118
(pk 4 6 0x17d0ae6589518a09f574d5)
(pk 7 13 0x142869750f4942628e31aa2ea35462aae1a6b386286093e18a3550d5e417613f15c34aafa1a698d518ab889a8451aa0d3284af95b2ce358979a531f12aea2fa63421cbe9935d49eb46060821694c6a6a0be21cc5aeabc96a0a6afa284c51715e40508d6ba98a2e26996a4c85089f0e32fcbf8698cb10d17edf85d9e30c08652d4ba9a632d7d04cb42508ba9c6af80ca78cd31c6af8bf2feb383044b9aa2b6698c74fd5d)))
(pcast s49))⟩
private def s47 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20080024bf89e26a10002000000000000000000000000)) :=
⟨(br2 77
(pk 7 11 0x4fc56da30d199711e32667cdf55c9f9a650c302695570be916b485e5710bb55d5d069aae4bced047b362f256cb4a8e4fcdf1a43b42ea6f97955c18b2ccdf0bcb665ccbf0c197135417ebb9ca9fabad082e215ad597645824cb317f2ece50b89be6989ea8e4bd53)
(pcast s48))⟩
private def s46 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20080024bf89e26a10000000000000000000000000000)) :=
⟨(br2 97
(pk 7 12 0x68cbb822d9b6fc5d42d2b99531fc54c8f51c51ca69bb0d215b6ec348fe18ea195359c0c56fcbf81fcad96ab38a685d5db316bfa8e4597e31a18aa98ba8e56440971662a4a166ca996a69c2ea2b6728dfb4ee182d4a10729bf01dc117139ed3b660c539e65c7f54d670c50972d46583950d16a18ad19531bce0a8e6f80d2115c535a0e534e5c422b8aab8508e35a5750d18df5d45c5695f52f)
(pcast s47))⟩
private def s45 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20080024bf89e26a00000000000000000000000000000)) :=
⟨(br2 112
(br2 187
(pk 7 13 0x12a1ec59872b66262ce834d4931627a6a46a8e50e52ec3f85f922af96561c55c9f8e3039a7ec18728fa0e557c4089b0e31365f94eae85fc27449abe6380672cc98abec38569ca5d85755f19b2a663cb327e6996a29a56c1fc5dafe2fcc3)
(br2 192
(pk 6 10 0x30cbc855c37cbcabe5754d05f986574dd4d4194348890a71963466195215b30c65856cbf1865d8d32b4e515d2b631657cb31ba5a8b49933de73cc793725e59c34c5e59157d65)
(br2 152
(pk 7 13 0x30c638187575675f42f2af97d27ad296a1c632c618215672ae51c8b17906f9861864585559c574a4aae51d870f286527a5a83595a699bd4d410aae8a702ac73136ae99625e2ec6f9862f207d6355d2d42244bcbb1a62aca395a7285a4ceaba4f4d5)
(pk 7 13 0xbc9ca1925d8d310d1522ba2ba4d9aa6f854cb393715d1366a9be19297b260d52ec59cc315d057cab25e5a8d563434d732cc34cd19b10354e51a6af961574895a41864e8b39f515661d6505988f30c2cc61952728548c32554d15f13e1863f85fcaf92f61cbb0b50c30fe0c879274dd0b50df2fc24c0ab30e5a89b574d5192598574b31ca0df574b534d3f))))
(pcast s46))⟩
private def s44 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20080024bf89e22a00000000000000000000000000000)) :=
⟨(br2 122
(br2 97
(pk 7 13 0x16753409565cbda9ab48d19772a60b8aea3146f1792e654c7f51c2ea5c9890b9312d898759d7f0dfafe34c5fda31c369c07f0862622f8b37bd971352d247b661d565d530ed9c733e62cd3b8619f56c69d312d2d98cb97954d67035ae20de15575079412372ea98735a60d4d26aa39be0bc8559be17108ae2aae98aea5952f)
(br2 111
(pk 7 11 0xbb1560ad9124c4b518a7282d45097d26a989021691b44b8509766d84f5310b3b3e136c5a9a15f2ec659baa98ba84cace4bc61ca9a622b64bc989360f60d56cc699c305aaf23194e0070c63146a94e6ac6b039a319a664ca70ce1b89b62cb3)
(br2 195
(pk 7 10 0x2ce17d9f3160fe1661532ccd317643867cc91722f8648a3859859bee21c8f34c5daee4c86e440aee11e10cc19162ec2e4e31772ca22c930cf91e1ca3143b8628bb4c4a6abe4fcd329c21c458459922622bebb98e32667c988c599f314ab0508b313d4c4adabe1715f59f27e6982ee3b8a70672862f8a98d31fd5f2ecb5)
(pk 7 12 0x1ca9898b27e4bc4f0d31bc0e612d5f2a61a6b491e18a324588978c597706459cb4b727b4b30b98628b114d9d08f2ace512a0d30d376c9b36611e5fc97b022d21622acada9a4d59f12f27ec59161711ca698d28a13144fc5d8970b2b62a494d3249915b0699b9844912d25c41ca5c577302b28c5898a92255752d579))))
(pcast s45))⟩
private def s43 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20000024bf89e22a00000000000000000000000000000)) :=
⟨(br2 167
(br2 174
(pk 7 10 0x26c69c5f89b60c3043b89b64c4c4af85732c5f4c199317d2444d9b64982a89718e1ba3248b0dd1832f25a5313942b6d386e9316cc15b21c5848f69c69ce59bec1b0e2625a4378b491614210e9897956cc130c3de6085e4910c1254384d561ce3)
(br2 178
(pk 6 10 0x1871763665e447996498b892f50c31ce30cb15b38cb90e30b4976c59493843041be68d871821b611661cc52f2de861cc51b6c0ab61c23d43d47090230218edf96a26cdd06f5a4c3)
(br2 154
(pk 7 15 0x618c78dd054b7a4584986943a8457243b90e30cc1143186c3a620c134ae6871abe62d7701bf0959b2ee618609c121a71b7aadae207ab7aad95f04c47ab7aadb121874c45dcc306f487304e35c5490db1c62b6e08ad9671bd79)
(pk 7 11 0x5e4e68b51720dd30cb49ea0bf302154dd0551225a8a485a4c330662a6209898638d492d27a9161c957c3d55b0de8618e3605315c4186adac24e5870ad96925c2d22043c8aa6e865c62b9a5e46e8890bcab6375493d4224e139415b2e2658bb3145a8910b496a394c30952e4c1))))
(pcast s44))⟩
private def s35 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20000024bf89e22800000000000000000000000000000)) :=
⟨(br2 117
(pcast s36)
(pcast s43))⟩
private def s31 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20000024bf89e20800000000000000000000000000000)) :=
⟨(br2 121
(pcast s32)
(pcast s35))⟩
private def s29 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20000024bf89e00800000000000000000000000000000)) :=
⟨(br2 125
(pcast s30)
(pcast s31))⟩
private def s23 : PLift (ClosedState 279 (0x200030010140000000000000000000000000000000, 0x20000024bf89e00000000000000000000000000000000)) :=
⟨(br2 119
(pcast s24)
(pcast s29))⟩
private def s53 : PLift (ClosedState 279 (0x40000030010140800000000000000000000000000000, 0x20020224bf89e00000000000000000000000000000000)) :=
⟨(br2 167
(br2 175
(pk 5 10 0x75aa624c2daa99620eb15e648c28df1d62dac38758bb1bc3acbd2fc1ce2fcb72fe4ab062623acdb)
(pk 7 12 0x30cbf05b91a31c2a65f9926f86f93f1534c4619aa34e60c37c4fc9b32ecd97d04bb0e2dcaf1866d8bd93f04493f2fc6db4a1790f3187039ed19c2bc61823450b9a2a664962cf85d8f316e39a588bc931255830af36d8706d97631c654535812bc594b90c398e98afa738b68bfa620c995ecd8f32a63663cca997ecf84fc6ab2a1aa9896d36d69))
(br2 117
(pk 7 12 0x1532fa284095614c11be5b8bd1531826d8654989ca2625b4c15a41724989f0508bf0a15d55f2e617d17e5d55f28e3797a11e284a994730c1462646197a6d9a63ea16e30cbf0c333a9e8284bcaae4fcdb0b6b3a62cf68b686517939a6953567c2da694852eac2abe1812ea6154d292be851d952cab49921472f46182a4af8fa0c151c2da3aaea67cb10b708b23c604ca9129e85b97e64854cc937cfb)
(br2 152
(pk 7 15 0xd529a4d44f8ab2ea30a9e8db13f15636c5dcbc96ec18304a111aa982be6a8db60c798394df54d6906596b17a3b49313e2c426a2f4a10f2ba84d461dcd234d2a7a14d26a2c4a136c13637d9f1b60db35472a7eb48ba9495f4d31351355d457ca98afa7e4f4d50635492a6b78afa7e6d83e8a99a52d26a9be7d8ad82eaa693d29234ec39a6af81b6c18d357cc38f48cb5a53f0d38ce39a5b59f27a0b136c34cb915eaf96955ce7)
(pk 3 6 0x27a70cfb2b65a4d5))))⟩
private def s52 : PLift (ClosedState 279 (0x40000030010140800000000000000000000000000000, 0x20020024bf89e00000000000000000000000000000000)) :=
⟨(br2 157
(pk 7 12 0x36c6f89886591a0f2508bb86faaeb48c28df5f41a52e6d392e29c1be4b8a757c29d3f1692faab9b633a30a988e69a53ecb9a7a69825c14cd31be9a86fb0a1a654cd51692e6c187d85f59725c30ca717d55cdb03cd773ec2e55f4f4c9)
(pcast s53))⟩
private def s58 : PLift (ClosedState 279 (0x40000030010140090000000000000000000000000000, 0x420020424bf89e00800000000000000000000000000000)) :=
⟨(br2 179
(br2 74
(pk 6 9 0xa6bb62242f2142ca8e50dd6154d17732657d4731c0c367d4d55c30651c7315e1fc5dca798e1835a45099f3553f)
(pk 7 12 0x698648d5614325830e55340c967d4d4d41c6afa8e0e52166997330655c21472a9a9881cacfa9a0fb4342d4f34fcadaee15e64c2a40da5098e32cf30b930c71a9e3125dc9c94f29a31613f594c4b6629e858c0b06c389c8c1a9ebe8c59771830dd62cbba7e53d5f21c374b099d0df53c3746a9352e613e4d4f30ad30d9f07d86b14e798e32e61ba6a8e56143741e69f95761c3f81d4c28dd2bd5b2d4bf))
(br2 95
(br2 214
(pk 6 9 0x7986e8a9afe5d8d58638a99162bc72b0e75836657bc662d7b03537c2ca22d9b0b51260b5284f361c179347009423425bad20b522cd595b5cd3f)
(br2 193
(pk 7 11 0x62ca984a8e5534356758be95f5ec1caa68654c7176988dd61d4f0729d607315c30c1e7040d537c6387915ed586ab0e3948951c5e46cca6939117008208572dc6bcbf8b2aee1c52dca6b16655730953662ac65893166af81662d4a116e798df61d3f)
(pk 7 11 0x15b5dcc08a6af2262b482e54d1925e57307599b62cbc90d5f43ac336c389562c2546386cd872ae718a698657856cc30fb38d4953c55c724d98ab15724d730eab5642d530d59160bc916ab95e71abe05f1bc38c4991231657dab0a99d6cc8a99caa38659571b335624d730b98fb16a509d53cd3f)))
(pk 5 9 0xce2e45b97b2bc11e61cafa8e1ca14d32a71b0e57d4f0b532a5dca7a7e6386e85b87b3acbd8ada0f51cc3)))⟩
private def s57 : PLift (ClosedState 279 (0x40000030010140090000000000000000000000000000, 0x420020024bf89e00800000000000000000000000000000)) :=
⟨(br2 158
(pk 7 12 0x192bba7e51c152324b2a7ed28d08d0b161b558456d656043165f90d2b6bb93106eb4a30a2d4c90c19d66fa8e30662c98ace2ca60c2eed98bbb06598b29a69fb0e05a9a51925f97f61c69855cbf59c316d893918b6946485fd850b569464aee5953f5cc2ca0b4c69353ac6acc39ba3422aeb9a7e39213567cc2b421aac4aee30a30a26a12ad290b5cc376cf9855dda14c55f)
(pcast s58))⟩
private def s60 : PLift (ClosedState 279 (0x40000030010140080000000000000000000000000000, 0x4200a0024bf89e00810000000000000000000000000000)) :=
⟨(br2 152
(br2 179
(pk 6 11 0x10b1a6c38ca9be1ab1ab6cc70ccd86fb6642cd32e6af8d09872e63667e457ad230e2bcdd60d3f0dd1936c4bca9a30e53557)
(br2 171
(pk 7 11 0x5e424c719532fc342d197f4f42845c4d1b4a2e25aaea2f21c65f8408c0b92302cf9b62f21a31c6cba6a4fd7517f1d62bc5d5a14f55f0bf19569c868bcb3e0ca9d6f58b719534ed09810c11a7685a54f4366694bcabe1a53954d5d57313f15336d69)
(br2 159
(pk 7 10 0x1eb326c39692b61ad34acd9b35cc304d99cf18b366dd8c5afe0e531c6a85b96a2f265424c7457967ccb5cc5a4868b51a737467cd561d830d51ba66c326598c99a617e79b0e17e0b72fc9eb4a34abcae60f3162c18bf5a5771750db2ead98ba86db7e42cd30b72166ac0e521653aea69b462f267479d755cc1af3546d9cf1ec36c36d790912ccb7049b3e5dccb60d5f)
(pk 7 13 0x3acdd8b4871871b0a5ccbf0e336d9f17f30ec1821c8f1960b52e69a8d28b95d46745d599342db843b3e758d081ddcd1ba39acc9a15c58717f2ea6fa7a2ea60c34ac180a1106b9c0e33aead585d4bc9733064995367c302638dd61c5d4d317537d4d0c3b0617d2e6638dd36d49))))
(br2 192
(pk 6 11 0x67cba86f9bb0b9b166bd9f2ea9a85a86718b382618579a60ced186f977342a98a98c5992b9a7a1b655c7345d5855355f06f86fbfe09ebfec58324af1be3e8fb2d437c6999327d872be2f264c5f9835a547)
(br2 202
(pk 7 11 0x9c83953926a5f833ed39e94d49c9b612aba86fcc31a60bf4d5734f417524de718760c69cf2ab60d324c638c19775cc36d692dc60c60cc70c914d0fe29dcb04a97263ae61b6255696fc2448845abc22e2e48fb7553f0d30ba0dd584cc9621e630c9517e3ec306588bf5a547)
(pk 6 11 0x67cb986085a992af8afa8e37e9f86d86d9ca28e768a68284db1beaf8fb794910bf0b71422c4d31925c82cc4f9923747281caaf99634c34c2fc868869a6af8fb794910c914d1824e417e2c55f32c698c9284c997d2e577))))⟩
private def s59 : PLift (ClosedState 279 (0x40000030010140080000000000000000000000000000, 0x420020024bf89e00810000000000000000000000000000)) :=
⟨(br2 167
(br2 179
(pk 6 12 0x14d2d257cbe89f9220f329a51d950e34c4c08648608d538d9f0489e65a8812bc182c18730c397d31c649e632c784e32e46bc719c335629a6cc5357d0c4beab4aae18361cb49be5ecc3)
(br2 109
(pk 6 10 0x1be4fcab89f92227e3949b05f9ca14210654cbf3049f9d62d24e4c399b18727e1cd830c0b0e614409c657875957060b4e1545347d1351836ac75b2a1924d58161c182faad23ecc3)
(br2 193
(pk 7 13 0x1491be3ac37d9b0d509a2925a8a10a6a6274486b4a1613942e4d57342e4c9131375870729a53ac6047296561c2e57b5f45ecd98ed30e42d5f0690c73042d4508c91a33126e8729c53aae6b0e30a30a44898a16af85c8186ca9caa685aa62be9621d65ec3ad9b0b09ba2f2d28bc9322f24fc5e5317e434ae8981734a4b0e30e1d6f19cd31652431d315f430e4490b57c95)
(pk 7 15 0xe50eb1c61be798c306f9e630e070ad1baf68ce0c12445f4b92d5870e50ca8b51365789978c5f58b5ec2b679a7e1937343269a95e62c28e5798b0c304a9863cca10ea21671afe1c63cc64af2316bdb0e1be534ca9315a465cab97b18161c4c49cb321a330ce55f45eca98e357c1bf5a4be86389361cf310484c5872726e8d52bc1aa5789a98e5c9c61761e62e4df0bf8e63cceb54c2543954d26a16a265951222e4c32fd9f))))
(pcast s60))⟩
private def s56 : PLift (ClosedState 279 (0x40000030010140080000000000000000000000000000, 0x420020024bf89e00800000000000000000000000000000)) :=
⟨(br2 112
(pcast s57)
(pcast s59))⟩
private def s55 : PLift (ClosedState 279 (0x40000030010140080000000000000000000000000000, 0x20020024bf89e00800000000000000000000000000000)) :=
⟨(br2 182
(pk 6 10 0x6482d1da1745a4589672724f498b2a4289c864cb495f4e4a395e2922445c86ad4759c9e9c20cc9429e8332a9b3e4f5572ce989aa0a39d626cc9069cfb57c325472924c47514935575)
(pcast s56))⟩
private def s64 : PLift (ClosedState 279 (0x40008030010140000000000000000000000000000000, 0x20028024bf89e20880000000000000000000000000000)) :=
⟨(br2 121
(br2 185
(pk 6 10 0x4a8852cca68ba89dba22eebc94d34c16a26577276648ab826c6f1da988758698cd1d6db9490dd2624c8ed5dcbf02c5bf34c1ecc918529226476aee4c4c7)
(pk 7 11 0x13120c558408b56b456c4c4831772cd8314f36c1dc9d93159c2ce434e119a171655312fc17ea793b2626f861caf0648dd36cb3a9e4ec53c4ec35a57810cb095ed2aee5a8bc8cc8bcb5aa7aca668b08cfb0a2c23acc498553c1672bcb55dc058bae668db3746485a9be9db2a3061d45f86e830e3797e4ab2a1832fd854c569))
(br2 133
(pk 7 14 0x18e1b6a793b0df17e60c6686f8cd665311772d636c639c214f20c6d81316ecb52ca668e51b6698c90b58cd1c2698a79b65f84c419666a766998337c36c59cdd1a61a32fc698dd1cabb98eb489881fcc39a67083753136c0d368c1cd8338424c5f8d318337434cdb4c4c70a707305f90e29d8b15e98862ce9ace9d98337d5f)
(br2 157
(pk 4 7 0x6b40ae5985b192c18668508b896621cd336c57cdf)
(pk 7 12 0x3665f90d0598dd0b53253d5cc17e6b4cd5a415c498bb9660951025c4b329a2ee342ca992b98bb83357362c654c59870e132abb97e2ee64ad2c18142b994f31c6f8538c730e18b32e5ccc396e262639ba08f29e63992c18e198b29ed39b60d337e1825a4bc962638d9860c58b66df8c1ba25b8df16f1b61ca7240cd2cd9734ed78698c196a4896e37d8b03746499a4985997e1c2334335c90cb0cd1626982f5831a62ccbf244b75dd5f))))⟩
private def s63 : PLift (ClosedState 279 (0x40008030010140000000000000000000000000000000, 0x20028024bf89e00880000000000000000000000000000)) :=
⟨(br2 125
(pk 7 15 0x2d46e8374b4a62276434b51666a82bc75b2a0a759c9e9c264834d3b29e5d4b916b1a72d65350b9d51165380a378cd342cd596f59c1a72d700a172840ee79baa1a10c4b0af5a17284585d54f41a616679942d6885acebb8af9a70f5ad657d8712e0bf9e65cce10b794269aee98859c2163bb3679a9e1a67597e06e87f61d6b0f35dcaf8bb9361e6578b929e3acc7)
(pcast s64))⟩
private def s65 : PLift (ClosedState 279 (0x40000030010140000000000000000000000000000000, 0x20028824bf89e00880000000000000000000000000000)) :=
⟨(br2 111
(br2 125
(pk 7 12 0x13d05c59f54ca485a9a5244d51723060ea6d8185285a14c53d3842ec2ccb70e31664f9d614e1311ba6a8c94f4324db4ec1532ec3bb0e25c38cc702a4c91aa5b89718e0d561c408c715258b062a631c3cd9f0216c391631d4d1d6c197e192354db53c336614b2a9a1c20af9925f54d2e54f0224e15a4354355872cc324dd4ed67)
(br2 117
(pk 7 13 0x6543a8aa234648a133429cb10f32fd870e32a617e7997d55c2c419a598a99165b8db05f9872eaa98b32d43346049a8af19d6644d460d81312c39626e822c2aaa664abe29e306af8b284e56557c5955722c36c2254f19d69)
(br2 121
(pk 6 10 0x18529a4e4ab85f830c66a764c56705a99a10e334334772fd4f0334272b6b38524b299a132c0a9e1422fd315f4dd05ab3e0669316548504f95e5a85aa72535670b733228c6182d53b32437416aeb95e664bf53d69)
(pk 7 13 0x3694d2ae1d14ecb685f8cc8664b51aa61ace98829ecc9812d4b299a0cd59c0b1154c09863354f030cb553d315f4dd1871ca0e133a388cf916376684bd9ab74c1c2458e56ccd309f324a684d819cb52ca6686ccc319ab3853498b0e29ab397e30e64a9e066b3ec5871ace5349caaeb481aa3846ea7a525310d5ace29cab8538d592ee989898b70d3b05f9974c465ccd15762c25c3ba9e1969daa613129a668e517e374e314f60d5f))))
(pk 7 13 0x332508c1a62262c386d8bf192b48a98669266ec22c30ebd8731c65bb0619f60cdb57c2ca25458857ace5b860aa63024d4b298632430c3ac5bcc49864a82d4b7186b39ba35466c6ad832a664c654518d990d14661b0e6d9f61422d4668c1192172262608db3ecf3))⟩
private def s62 : PLift (ClosedState 279 (0x40000030010140000000000000000000000000000000, 0x20028024bf89e00880000000000000000000000000000)) :=
⟨(br2 159
(pcast s63)
(pcast s65))⟩
private def s61 : PLift (ClosedState 279 (0x40000030010140000000000000000000000000000000, 0x20020024bf89e00880000000000000000000000000000)) :=
⟨(br2 163
(br2 121
(pk 7 12 0xc11a5334334df07905a92a18d0d2fc3849d8a786f9c24eda53ec0c32fccd1ad3662aca787d9892aeb686692aca827617ca7aceda8abaf20a171453da513b385cd060a9e1d6c093b20c1beda97909523c5090d2bcb50df09f84110d2bd952a65f8b681c25a85f92a57b2ab398361569)
(br2 125
(pk 7 14 0x7081625b98226a66427c5b9167081cc8b182649d60d517abb94d1861532f457c9f1860b50b55d49eb0e5a4b795f2dc30cb7946759a629a1ba5a53b0a929a70805728c26d5322c4f992759be037a76698b38b38a217c2a4254510bebb8eb2fd3f0a70c910434869b2a0a21922c49e9831a1654855b43ac16a75b025b4c305a9be12a7596d2e4c7)
(pk 7 13 0x9360c30c1865a99a6f82d4cd16d4f4c708d19a18627c728385991356045962c3845b58319a8697e18e1be51816eed93f31c6f99a1be5886b4e50cd1822c438c2c5ad16d60c470b2bc854816abb96d60cb718686830c6095e5097e16a648674bf0a115713e30cbf67cd35a4324162658df18e2d25ab120a12fc5e8c966c5b4588c586b21a32c638df1ec830c927e498cd88507b31c5d4b126a17e2dc709ba71862c2dc6b1425f8c734d5f)))
(pcast s62))⟩
private def s54 : PLift (ClosedState 279 (0x40000030010140000000000000000000000000000000, 0x20020024bf89e00800000000000000000000000000000)) :=
⟨(br2 115
(pcast s55)
(pcast s61))⟩
private def s51 : PLift (ClosedState 279 (0x40000030010140000000000000000000000000000000, 0x20020024bf89e00000000000000000000000000000000)) :=
⟨(br2 119
(pcast s52)
(pcast s54))⟩
private def s68 : PLift (ClosedState 279 (0x400008030010140000000000000000000000000000000, 0x24020024bf89e00000000000000000000000000000000)) :=
⟨(br2 167
(br2 179
(pk 5 9 0x32e5bcfb05f8e11ea798859f639d870624f31cec381e6419bb30eca86ccdf29450ce13ed99)
(br2 193
(pk 6 9 0x16e42c2b45f9e60b717e6d8dd16f17e0c25bcb734e6f8468e512618a7bcd39e636cef03995e2fc79a169b83cd870f33824dcc887a9b6d283cd8764ce7)
(pk 7 14 0x16905bb66ed8b628c4dc6e9ea1f6374b595e3acf32860dd102384fb64c34a6d4bcad20bf9b5396358ad3cd373340c766cad9e650c18ac3b261711826a437db32b679870b465f850c6d4f30bf3ad6906f8db17f78431cad36a79a6e66b5a05f8c73ecf33261ce5854306e9920dd2945c97e4c86f8779e62ddb705e56934a2b70182dc21bb67042bcfb6ccf30fb64c39d4336d91)))
(br2 187
(br2 102
(pk 5 10 0xdd28cc98cb1a617957ca196a1f44bc524ba8c3a0757ca73ac0548b718e9b973524ab9432d4f3)
(pk 7 14 0x5199316a2d24dc55ca496e354d319625e7784e417c9f2d46e9e61874f4b38b11872f23145e4d326416c5787f16727a6994e738af9490bf34c6585f8784daabe524c72d43e8d998714316757ca496a73817e4f5492d4f304f8549612b457d732fc7392f3ece10a910a272bc87288515f5bc9c8a93c26d42a82cd8718734c6590234a17edb9395ccb5028cbf1823460e6b99a65b89e97517e7394e09339c3bd2f3eceb))
(br2 117
(pk 7 12 0x17f306d2854aea0bf6dc3cc979be3c2664cd2de3826947545d4f33066f840a172a4e761c196ad9570bf18339ca71ad30a5a97906f97956c4bd572dc6dc738ad8a360c6d92f6fc20c6d83599234c5f99ab485e4f305f94e6d836da519d27a9c9ceb98b98c717e4bcfb)
(pk 7 15 0x16a699beb4837cccaae56d372e60b39a63ccdf27264c3ccc98fe34637e5999329c6cc799930fed589b9c713926c6449b95e1a62d26fb661692bd7b56ca694339c6a4334d4b662ce3846e9e62e26999318715e09715a5a97939d5b06e9327845a42a46b6d415e5397925d4d286858354a10cb39c14e5acdb3244f4738db34cef))))⟩
private def s75 : PLift (ClosedState 279 (0x8030010140000000000000000000000000000000, 0x4074060524bf8de00000000000000000000000000000000)) :=
⟨(br2 164
(pk 7 13 0x1a51966997318b2f61d337ebdb662f25dda303d4e7694b7ae6978989791c933e66c3ed3b1b13321bee499f70cd99a61f6b99b618b3ac85862da55e44bc778e739a768df60c35235451cdf3ec3d4ef0bf12a42c7a853a7634e989b62624ed835ac16b724cf9b61893cc8586bd0b1e6b7b06a785ccc3a7653d5b)
(br2 180
(br2 167
(pk 5 9 0xe1b1e18f66c24d7b2b6c48ad88b16e4ed7f2d67984ec5fb3e645a3)
(br2 173
(pk 6 9 0x5e43bcce96b10b2dc2e251cdf2f2df85bdb12f237d670f516a5e41a6578db2dc5e5bf3ad950f31d64bc34c61c9731218959cc89e63ac779be5ad3b)
(pk 7 16 0x1a65f8578cb1a67386f9e617e4bcfb0215a52debc8979f637c15e5b9bf654eb0f309560c069b2a6f9e6b39ea1be3ecc199f4ec162fa9bf31242c7385a8bd3ec394b319f68c39d830e70df1f633ee19e334cc195e16a152214bd05496a729d60e54c4a50d31d6346e38d1b3e25e1b6ff9c77b46e4978db73416e22da508b10a68cdf0dd7344bd8d62c34c49a76708c396b0d29ce42ccf93b3fa7344ecfe9cd6c4b596a1a660cdf3d55f)))
(pk 4 7 0x67c644e69665cc1b669897ae6d2abe0f33ed4f)))⟩
private def s74 : PLift (ClosedState 279 (0x8030010140000000000000000000000000000000, 0x4064060524bf8de00000000000000000000000000000000)) :=
⟨(br2 176
(pk 7 12 0x37c1162d2b397e7d8b39ce17e59d770913ca0953cc499c21e63225c8a56f40fb2443cce136c1b6724fb645a501beb38fb384f33461951be79b1e5ad6953c1162c59f0b315f3ed910b4b2a53cdb3ac0b33ecaf8b91c2376caace0e13ec649b61923ac8595f2dc5a4c8869cc994e2dcdb3bd3b)
(pcast s75))⟩
private def s73 : PLift (ClosedState 279 (0x8030010140000000000000000000000000000000, 0x4064060424bf8de00000000000000000000000000000000)) :=
⟨(br2 156
(pk 5 9 0x738b737e0df2dcdf9d6ca83bcd34ed691a507085298a4ec2fd8f2d67986545fb3e645a35a54f)
(pcast s74))⟩
private def s72 : PLift (ClosedState 279 (0x8030010140000000000000000000000000000000, 0x4064060424bf89e00000000000000000000000000000000)) :=
⟨(br2 134
(br2 176
(pk 6 9 0x2a5910645d53525f83ad73335a50b3a9e17753c1e6bba166685f8c58830b52fc6999a75ad22ce5dc67cb3a9e19f28e5f8e49627593b614624738b38cd19f3acb5b164ed8d)
(pk 7 13 0x32a614eb0c18fb6554f0df8bf1a63cd31177334758798cd1a31963cc7da62179334df9d6a3860ce71e61ce75ab633e1773cc7599a16f3ccbbacea781e65f92f39c2fcfb0509952fceb1831834bcb389796718339a708eb62d5f2b631e142cf96753d850989ce3cc334eb0fb04f99a7587d9795dd5f63569))
(pcast s73))⟩
private def s71 : PLift (ClosedState 279 (0x8030010140000000000000000000000000000000, 0x4064060024bf89e00000000000000000000000000000000)) :=
⟨(br2 158
(br2 176
(pk 6 10 0x525373cc2d46a86ab9212ad28354154df3ec1525a8d539d8b3846445287db920cd0b97d4769ad2d452b4a0cd102768235871da4a82dc6fabe51ca562c422738fb10d0fb51c3745a8ed1f6bbb4a1ba5c58d654eb)
(pk 7 12 0x7e4bb86a9850674a133e6a8b5665311b5216668d896b13137cf557c37c654d89c95cc0ed6653157d5b05acd369472472485ad6c285a96f2e660d8d051cb7973614385890cd5c55f3ac2bec298d02d4a51dac29d631a66aee0df57c56d713d549))
(pcast s72))⟩
private def s70 : PLift (ClosedState 279 (0x8030010140000000000000000000000000000000, 0x4064020024bf89e00000000000000000000000000000000)) :=
⟨(br2 166
(br2 167
(pk 7 11 0x1911c2bd9776143cc8357b09b8bf64466aeed288586d9f617e36ce76f43924a82dc5f9e61e673b0e0f3286c38cbb267dace1913267990b0df1b659cfb5ac59cbcaae17e3343bca33661de07a92ee49a539d4306d42fc956541be6698a18a5e4e686d12a7ab5a1776542947ab227f4a9037d9559d0d3cd69)
(br2 122
(pk 7 12 0xab8b394e2e61a4c38955e43bd6b0c89795cc64461cc8b621a61f58d0dd2f279863460cd8b225397942d670e512a32259cdf2f2b4877863a16b5b2a35a37c34cef06996e858698db851cd337cc9b0e1522cec98fe254e762c0ef5cc69885b2eb4834cf5ad21d6afb0e30e255790ed97957cb393218731c778f35ad77)
(pk 7 13 0xbf1be1f414a6f8bf3ec34c2e6c297e3944a9ce0a48dd1a6638bf09539ca71da042b4a5f9f6bb837ce728e5ccbc83b4e530ab08bcaae1cab485e85e8e137ad28a91571524c89caf20bf27aaf9613b42c21a65f8a31ad215a53ed770c8ae65e421a1f63b5771a95fda50dd635610b9b5a5dc1e6c897931636ca1072962255bf5a5953ac34c34c6e87d0c68d33b4f35dc3b4336d29772946b43244094a255953accd)))
(pcast s71))⟩
private def s69 : PLift (ClosedState 279 (0x8030010140000000000000000000000000000000, 0x64020024bf89e00000000000000000000000000000000)) :=
⟨(br2 186
(br2 102
(pk 6 9 0x1b634cf5057abe6f829a4d9be34ccf8584ed5dc0b117e6fad2989e616a37c51c5a8c59be29cbf04096e6982cc5f8d34c461c76aeeaf82d4d68b134c648c70799ad1ec324af8f327cbf5cceb)
(br2 117
(pk 7 11 0x2f25bb2aa382d4bcad217951c6dae6ab83babc8fb4c434666486a7a5a57757c0bd12451cb75dd6105a96e28416e5a8fb32414e5f8c936c16aca996548c19912d23ec60d8b2626f8654d4ae60bf66c3ed73306306bbabe56d6f)
(br2 122
(pk 7 11 0x36c0af29cb59b66484597734c34c0be29a6385396e698db4dc1a6395a92ceafa161322925a8db1be798e78b1064b2a4c4f305b5dc2d261ca772455caf868d572be39b4a15b08ae28229dd19f132a6b0e1322845cd67654a91872621914c55b64c28e9e94d15f15f292538c9a8e9885999330651d8b37ce7)
(pk 7 16 0x1b6afb0617122c2f44585f7545dda90588c537c26c8b5a4d31a339e0b734c6d962346bb818a598ab61dc91470c72eeaf8caad22ae2d23542aecf98b304ceaf2654736941672d59530e548fb971043b46af94919b2be5c55b18b51c2c44d8a72ccdf0c3ab6c99ce1693065c4e70b796b2fc61c5487339c71c579beaf94942c0df2b659d873227380a256c8597e162274d337d693cc2e66a8bd0d30d539c2bcdb1beaf82de61cb99aa508b5524fb))))
(pcast s70))⟩
private def s67 : PLift (ClosedState 279 (0x8030010140000000000000000000000000000000, 0x24020024bf89e00000000000000000000000000000000)) :=
⟨(br2 178
(pcast s68)
(pcast s69))⟩
private def s78 : PLift (ClosedState 279 (0x8000030010140800000000000000000000000000000, 0x24020824bf89e00000000000000000000000000000000)) :=
⟨(br2 155
(pk 6 11 0x1c66d9932b62be4f456cdb25e6f8376ad89ab22704a118a6045bc36cbb62d6b0bb2d63cc3cc254ad9722bcbf0f367c2bcdb071aca97a9e2c25a53b)
(br2 115
(br2 167
(pk 6 11 0x9a96913926abe82ec379ea3944c4c31433246ab222625a4be8798c9186355912fc50c988619312ec31671943169182d986a94363caf36c5a430c7aaca09756c5c5695f52f)
(pk 7 13 0x3e97505792f1b63d98a09608d604991da2ea4d4910892bc6181324d44298e34cb91ca1726ab221a62ec314991da34ebcabe1822a4baad29883141baee1b65785f14d3163149884497709606b0721e63a88d67c4095ec394e0c52b65a47b2620d256c2e6ad9691ec98b4618a27a17d4d1914c58730c35428450cc91aa6d83954d12e5892f5e4f5))
(br2 105
(pk 7 13 0x62b0e1751ea2bca14c49d8539d627618629ceb5f43144c46d102262b8815ca12765ead20c33d430c539d6b9818a578b909b1862f4baad29885f425d8726427c6d94e30ceb0628e55f432ab6ad29d96217515e17a5c9694c436c394c33acbf0ba8811754d5310c35cd3d)
(pk 7 13 0x5e8578378bd30d4f04e454c6b30c594a9af2729d62fe5e430c2f5752a6b6a620e61be31c2a4b90df245a716930e448bd06f9c636d5315330e37ceb57c1765892f0deada5f49d17d1e425c6f8d51b436c9786d8da2a8286758db1bca91750aab885397a0f536c1422fcc3058aea5f5793ad7307a9b618b37ceb57cc9))))⟩
private def s83 : PLift (ClosedState 279 (0x8000030010140200000000000000000000000000000, 0x240a082cbf89e00808000000000000000000000000000)) :=
⟨(br2 115
(br2 118
(pk 5 8 0x17e1492542e459a7a15327c4397e6380d21f4790bf18650952316394c136c394d3)
(br2 188
(pk 6 9 0x39a9a4e429a798b69865f861d432720c3b02a69392fd911310e526cdd89cb3e1652bc5f9a72a66184e4e529cdb0604609ca4354d15f34a1cac0a8e52575)
(br2 202
(pk 7 13 0x2862d24d49c89cb3e34a15ec09654f41025c85ca6a51c08f25c54a6a51c2ed8b32469aea2ea1c27989e9392ccbf2d413d12e0d29c95e27cd30a127a6e84185782bc95374f32fca702a86f27ac88db0bb0973cc4f5431a6d785c59113d6fc4e57d5fc28451daf67c2e47284e4e52d451c2e4a9147604952fcc3)
(pk 7 12 0xc699f15f2929e83053d292316648d35d43ccb997e13928445969053ae6bf8709692e65f98626a67c1a55dd6108f0ae2bd8115f5953d0a90932ec1729e8b132469aea1820bb4f4e10f3374bf16533e2fc50cdb0db0f52a42fc36d492625daea4c82ecdd025cb91c2172384531829e97534c34c5f9b6538cf8971bf6045d8c081b0955ec2056504538414e1d8573be4b8a185731635ebb97657829c9723c38464867c648e214e5b8992a4bf30d87))))
(pk 7 11 0xa18ba9692be64815eba9622de57d3d34c5fcb78c08a10c350d87029c9f61ccd3743cec39952de6fc654524cd2deba8e997f2de4f4c918b18b16d16d62d3d376c39ba16d17f5359f16d19a72463d952f2baad22f216ed9862c989da3da2f57938c5e57357cbf))⟩
private def s82 : PLift (ClosedState 279 (0x8000030010140200000000000000000000000000000, 0x2402082cbf89e00808000000000000000000000000000)) :=
⟨(br2 167
(pk 7 10 0xe32fc50c6ad8710d66cbb9ba14d1ca6184a85a9ea394c714d0b561cad99233668c31c539e634e3ccd1986cf8304ad8a766c1652859b30c69c2c2e48c399b6448364c32edd8395a9644c385d8c163d4336c4e4708db33e74c14d34a4a8e129cad85395b644f32fce7)
(pcast s83))⟩
private def s81 : PLift (ClosedState 279 (0x8000030010140200000000000000000000000000000, 0x2402082cbf89e00800000000000000000000000000000)) :=
⟨(br2 111
(br2 175
(pk 5 6 0xbf39c6d8738c90bb2cc2dab78bb2fd530cc8bb2c40ed6e4b72fce3)
(br2 180
(pk 6 11 0x14a869991751650a521a31df50ec4e58d0a91424599a5f8b8861b3e2246646648b10d76ccd1626e86bcbc8de224c9)
(br2 110
(pk 6 12 0xb293d3921764f45fab65c4161734c59862eccf816a534b6a623c8c718b67cbf13b14f0c2664c090d2cadd85256d29acf99a18616130cc9a8e54c9da7ac384d5b30b356ccf8bf14909d8f25a9653357d)
(pk 7 15 0x26a16d6ccf597e19216a3b46497e2c57502fca933268c16622d656cc6cd4730c302ba96554d3d0a99423d4769b6175346624b2a7a4d49c83257572439a9a94d0595b330c65d534f410630ca99725f8db14d27a21aba8db14c5349e8db09d870b51722ca708b299926a2e4bf047952648c98f536d5b1753b41ea9aae2c88ad879b3e2e267cbf0caa6a5257519336d7d))))
(pcast s82))⟩
private def s80 : PLift (ClosedState 279 (0x8000030010140200000000000000000000000000000, 0x24020824bf89e00800000000000000000000000000000)) :=
⟨(br2 151
(br2 175
(pk 6 10 0xbc89d92606f8aef186f9022ea98b2e1314f49db7e0ed5b4baaa62ea6fcb799713d2ca65c9368c2925e46fb7213415e2c4df374e3)
(pk 7 13 0x5b4754ccaea3a662d654f49c8b2a9e06055332a2553d0f5525750c99ea5d56d1951752d42fca98b337c64d4f595870bcb165b462c5b49318b30d4f0e54e57d16503a6d28e996662ca51b3326caada1023225b54f595870589b30ca926c98e32840973d4728c59bea49392cd7d3743945a9b52f202a8e562db52f24e5651791022f466453cbf1bad28a78a5152caada06f9c654d475d569))
(pcast s81))⟩
private def s87 : PLift (ClosedState 279 (0x8000030010142000000000000000000000000000000, 0x240288a4bf89e00a00000000000000000000000000000)) :=
⟨(br2 115
(br2 158
(pk 5 9 0x5f8fe2545a85eccd8de5fc5f98668c21ad98868dd2623f834e61966ad9be2fe2fc67c4f8bf68d73)
(br2 186
(pk 4 6 0x4a9d52a4255493d45cc61d490c14d531)
(br2 179
(pk 7 12 0x1652724d44a8bf31629a26ac085ccbe98d2d2a693967c5358b3d42d2594708c89693d539286b685359518731a7a80c31e5c92e4608c3860b1aa6a6a988a6864c336c99fb22ca70a6b2a594e3216c384e4e59ba5357d0c52865f43fa7aa9a21a6656d5a54f)
(pk 6 12 0x1b4869432624e438218a86a9a0dd53d3967c4d4172c0812aca9c2324a953c9c84c4234af13a548b337c0992e53131c30c182cd9b31c656d4f30e1771ccd592a1326386acaf13a31cdf67cbf))))
(pk 7 13 0x538db18729a4c4bf14909a9493d54d18d1356e4535af0b114d13b34c5799ae586648114d2c4534cd65c594e09611e42cac589893b1e419ae69a165d9113510d31a5ad4d045a7253d6d2c2cf8a68b117e1ea272668bf6441e4704cd17e0e330c7a8a699a1397118156d675f4dd1313d2324324528b29c20cd97ea7a724c50d0314649915b53b6644ed715a4df))⟩
private def s86 : PLift (ClosedState 279 (0x8000030010142000000000000000000000000000000, 0x240208a4bf89e00a00000000000000000000000000000)) :=
⟨(br2 163
(pk 6 11 0x588bf0c30c32fce70cd0cd0cc8e1346538c32fd6d0708cd2fc58a9ab484a8578c32fc0b1182738d34c45fd771eab48bf96f5cd7506997e5bd3d)
(pcast s87))⟩
private def s85 : PLift (ClosedState 279 (0x8000030010142000000000000000000000000000000, 0x24020824bf89e00a00000000000000000000000000000)) :=
⟨(br2 155
(pk 7 13 0xdf0bf0dd2ce5e4a716a6986e8b51da2de6644e8d330e6fb1619a4f4ba87d0a6993285c10871890e6d9ace2ea294c506f9990da294c560429c14e6fd6718a17536a629c126c34c5f37c3145d4df16a1be2f88731d9f0e7069b6661cb4826ccd374529bec59ea19937c434c71e318e668bf0bc98e18e6686397ec882fca1192182639b6a7834d612d21a631a192315bd1a6b096937d3b)
(pcast s86))⟩
private def s92 : PLift (ClosedState 279 (0x8000130010140080000000000000000000000000000, 0x240a0824bf89e02a10000000000000000000000000000)) :=
⟨(br2 180
(pk 5 8 0x19538a628588694a11643690d3556d0229dd1bd1c6ca98634d75)
(br2 175
(pk 6 10 0x1a5392c88eaaf219f21a6d92f0599be29251da53556d0c09b69a8d296d4f42ee1d334db30bb68c5c49902e457b929e9472d5870c3a6a17167da30af2ccdf14d5e575)
(br2 185
(pk 6 10 0x2da1a55d4c0b2a5245b55328e0bb26cbb89e8b11762a66db3e4f91599121a2ea195644c31b63f85d8db27d7f04d43996a312549860932cc5c98e0e55e4768654d51b6488b92ecbf)
(br2 200
(pk 7 11 0x16d0699320d3654af0da0950fa5c82e50d12a6aaea1aab6a7a050b32b6aa630e14259c3e8950810c3176548b139461c4a9aaba82b47902d4d3186b38bf2e42d424879102cc86f8ba9022347a952b8a6a0de8f27289a96d17e5d4588dd6040b930c76aee5d5c908d1ea1862ece52a54d)
(pk 7 11 0x53454d2f0a99952eec096d4f462c73d9b06f8bf4d4a4b66ba8d18b6a7a27a97826a6fb6668d752ec1675b49e9aa1aaba9c626a3660f258aea086b5e6fd8105796a3d5750b95b53d0c995e62c2e2cfaa61bed9ace6986f812a9a9495d45d53d2d4c3)))))⟩
private def s93 : PLift (ClosedState 279 (0x8000030010140080000000000000000000000000000, 0x240a0834bf89e02a10000000000000000000000000000)) :=
⟨(br2 122
(br2 188
(pk 5 10 0x1490a4ada4e5a114956c5cc729490d2254525870629ca5255b5340c319f61ca19472c4e5332b4977)
(br2 111
(pk 7 14 0x167644be89a89a8b89d317ca110627ac897d37461c2c46db3651d4d1475a45a497b260b385f30c61cbb534106c396913d2ecdd54c1b6508c50b95345c56934c4f44f5cd03316ac389e94d063a5e193645c118ae685786e986c3ada0c315ea68c3a7aca8a494d62cb3)
(br2 209
(pk 5 8 0xd32a66cc872ee09738c23cd312f11e25ec58c5654a71431a65a8645771395a423d7f15b4bcc3)
(pk 7 12 0x59b861475a5b3326c784dafe2e223c172a68dd59c62b3e4bc6cc644d789c81d86f644beb3e204af0b989cb665dd912fabf8374bda7a4e43829eb225f52f30c2d2b28b49775d4be96a1cf08f33ebb9923146e8d98718d312f0cdd30dd204292394bb96934d9f29c0db19c408b48e98815dca3b5e0c54e59f2bc5ec1391fcdd2d2d986eaa651d7f1391393752f30c2b62b6b29494f4be86cca9aee5a5752d587))))
(pk 6 11 0x5343743c2a49997945c44114d286588a6897af61ba7053961c684ad97f0b31525fae6332b498a2ee2c21553d29a5f4534a185564565))⟩
private def s91 : PLift (ClosedState 279 (0x8000030010140080000000000000000000000000000, 0x240a0824bf89e02a10000000000000000000000000000)) :=
⟨(br2 152
(pcast s92)
(pcast s93))⟩
private def s90 : PLift (ClosedState 279 (0x8000030010140080000000000000000000000000000, 0x240a0824bf89e02a00000000000000000000000000000)) :=
⟨(br2 112
(br2 151
(pk 5 6 0xa398d1494f42b6374f509d0912ec719aab68b493d0f54dd65)
(br2 179
(pk 7 13 0x1662bc10a4393d34c15e598d32d429ae495b1696ccd389e8ad34ec09861662bc67cd30c5b924e4c098613162cb561c14e2745f15e21c6cd3d15b2cc56cc321614e0dad98af1660fe61b7e0c3534b688727a27ad988588764d9537c3324356d10d17e2558114d4c579)
(pk 7 12 0xc32a4c598115b595350df15e5dc1ca3289530d4d14d3169b84995314d0ca9792bc5d94e7184a8bb8f6374c367c724262698fe2549b9730cf8812ec5493961c2e6bb8c09393749889893731621657b2a26234da32d4724c09a317712a1b4308638e194331a5795209e5d93961c8b4a48bf5ccc30b29355346045b58726ead93137d3d)))
(pcast s91))⟩
private def s89 : PLift (ClosedState 279 (0x8000030010140080000000000000000000000000000, 0x24020824bf89e02a00000000000000000000000000000)) :=
⟨(br2 167
(br2 161
(pk 5 8 0xc99c930e25431c4c45a5b92ec07aafab8ad2e48c7969262c89b61b630c36c6195e19b38c64cdb31d67)
(br2 97
(pk 7 11 0x1350c59ba5f8d18bb36c5349c9991390aa705b359c5b52f0b39ba56c6ccbbae20bf5dd4d15b25e535650a6af259cb2adac8845853581272f98cd8c5a5e3e65ed6774c1ba56d9b0d7b1656d2f70c2ce6e95b2ee2ce56cbb8c115456cb68ad8cf87336c5fa924e5a70e48b756cbbb82d9afa2724c42da979391544e4979770db25e5ddf51bd69)
(pk 7 11 0x19f1b634e26ccf862caf26215e4da5e0c11262da102578b9262d9883c1ca6f912b493772d2f20c13629caf1c11792fa6450389a204989066db261821325d84a8b91ba12a6ab2212a2da6a93518b0d52bc224b9262c897e2d22d2b697d0c10c7375654bc15a2c48b1323b46049c97e3545a4c159c18e1e5870d997626a6086087aa6e2049914e5793136ce3)))
(pcast s90))⟩
private def s88 : PLift (ClosedState 279 (0x8000030010140000000000000000000000000000000, 0x24020824bf89e02a00000000000000000000000000000)) :=
⟨(br2 115
(pcast s89)
(br2 111
(pk 6 11 0x5c454d3b14929a1c22e25b53b5a4d30a49862da2dabe9694ec2da5343a659c62b3213672afa0be18a4b85b52f26a41b0e61a9e6e8a68a69c24ed5f)
(pk 7 13 0x61ce98618992ccb3ada6e81866eada284629795249c8182b6949374db064c599675b58729271812eb39c615e698b505f15e0b734c7194e2d5870c995e2cec098b5ac57c27a698c92bc9784bd6711e7a98b0c098e5a87d3842d25398715e0b4b6670cc394e71a769b819f15abc8bc92e0a733460942578b74dd4f)))⟩
private def s84 : PLift (ClosedState 279 (0x8000030010140000000000000000000000000000000, 0x24020824bf89e00a00000000000000000000000000000)) :=
⟨(br2 121
(pcast s85)
(pcast s88))⟩
private def s79 : PLift (ClosedState 279 (0x8000030010140000000000000000000000000000000, 0x24020824bf89e00800000000000000000000000000000)) :=
⟨(br2 117
(pcast s80)
(pcast s84))⟩
private def s77 : PLift (ClosedState 279 (0x8000030010140000000000000000000000000000000, 0x24020824bf89e00000000000000000000000000000000)) :=
⟨(br2 119
(pcast s78)
(pcast s79))⟩
private def s96 : PLift (ClosedState 279 (0x800030010140000000000000000000000000000000, 0x24822824bf89e00000000000000000000000000000000)) :=
⟨(br2 182
(br2 110
(pk 6 10 0x17621a26c628bb37c1bc30c871b60c335ac1946638bd86f9aa31470834e459be5ecc30db06198e37d673d4e7044867cc51ea38ccb93e18a3348b37cf30ad94a3d4eb)
(pk 7 12 0x868db61cdf1de21a75831c7795e274f30eb57c3547a84bc6d314186186f185898a57af630a5dc2bc890449a760cd1a9a2ce2c44c8ed64c25e78caf1c13157b31c6143985c82c4a1060c976157d2d26298618a3d4f337c3d4eb39c0c71be36cc505d97230cd501833cca1314df18731ca561436c30c6d8df25c528528c3354294e15a429439c6d98a38476a9a0979c65f8c33acfb))
(br2 190
(pk 7 14 0x19535a0e1615870eb12f18a186f198f39c64d3712f2761ba1044dca9735811c2728628dd19a1761ba10b37cc530c66b0e0dd1526542f46eb6e729d6de8758bd9351ca7182f4eb0a69ca6657b30ec1abe1ba1bac98e98e5332bdad61c6664728a69991cabd8a69853023840e309cdd18e79866d4d30a384c09cec3ace3121e69b8b48eb3ec37c19a19a3686693e6f9e637637ceb3756f)
(br2 180
(br2 166
(pk 5 9 0x1eac38df11a79861c4e9e60f32bcef0df3acbf0eb374384629f61c659c6d429b921ca30c7a8e161ce7)
(pk 7 12 0xc339d2f2d61b61ce224d50bf335d90cd0f63adcd2115e41bee482f5c90a96c4e11ea18b6c4c88c9a5eca836a639cd64d6b0e39d64dc6e8759932f6739ca0ef54c39c6e986216718774708f56249daf60fb2dc2bc6d9ce758b38ef26e1f63bc9bb5ab7b5631e71ccb9371ce1c63cc3eca30e742d9f0bd0df6ac2f5b70e732ead86e8bd4bceb0af1ca26eadadede8374f50519ba708858deb1652852b2a16f3ed3b0709dd2fc42cc51932ed8f61d85))
(pk 7 11 0x39a2944b8fb19530e59caf8759f69a867d872d6695850bb2ee5ec394588db6445ed370c8af66e81b657863af67dad610b3aa71506b060e572ca99bb73439c4dc6eb163ed910a989bb8a6d5915e55f05ecd4b0e3b4e71f61f618f61ce76143d57959d4d))))⟩
private def s95 : PLift (ClosedState 279 (0x30010140000000000000000000000000000000, 0x24822824bf89e00000000000000000000000000000000)) :=
⟨(br2 167
(pcast s96)
(br2 166
(pk 7 12 0x3ec4585b95e758395812da27a7086e93d3d4e7019a7ab0e6e886ad23ec0c354cdf0e531c5a4578d32ca1a6152c39793d45e4b29853856d0ed5dce759c3ac1f675abe7782e4fb0db1a67989e95b33e1a61f57360434c3e8f31cebb836c6290b14ec384f4ef0af1dec997b5ac4f40f2d58c8b0e798548db2ce739be7a834ca70fa187187302709be34cf333537)
(br2 169
(pk 7 12 0xc89773169a8979bb6141be1b4e686f9b625ec582a4db3220e337c73ace5bcf50c5a5e7581f66face3bd3b615690798ef4dc3ace71a67545ade50b99ea3adb5073b0e34c5bceb6153d0614df2fe4bce726e57cb481854dc832be5a866ad2374e115f3ac1be798ef12f1be64ce119719757ceb62d65)
(pk 7 12 0x72ceb0d496abb8664b28f53acbbada2da4f41162fc5a96e65ceb16d0bf1ad5b56959c5b43746188116d71ccbad242d2f0de9995b4435790ca9d65b5692e62f2604b684d4df16a7a89793d3855f18716527a38430cbd9875b427a4d4c367cdf058ada5dcd359ce7057d6d26a5884b9b64f45f84bcf539cef0f307996a1853ccdf0738f32d476aee708b399d07d4f4167604bd9be0ef5dd87594f54dd5b))))⟩
private def s94 : PLift (ClosedState 279 (0x30010140000000000000000000000000000000, 0x24820824bf89e00000000000000000000000000000000)) :=
⟨(br2 161
(pk 6 10 0xc08c9ada6e86d8e35a430c5b4db3ac798b289a98327a36cd584f4e161d5f075ada30ec8857c32a5dad2c39b632630e1e57b59d4f39c2cab4836cd33acef)
(pcast s95))⟩
private def s76 : PLift (ClosedState 279 (0x30010140000000000000000000000000000000, 0x24020824bf89e00000000000000000000000000000000)) :=
⟨(br2 171
(pcast s77)
(pcast s94))⟩
private def s66 : PLift (ClosedState 279 (0x30010140000000000000000000000000000000, 0x24020024bf89e00000000000000000000000000000000)) :=
⟨(br2 159
(pcast s67)
(pcast s76))⟩
private def s50 : PLift (ClosedState 279 (0x30010140000000000000000000000000000000, 0x20020024bf89e00000000000000000000000000000000)) :=
⟨(br2 174
(pcast s51)
(pcast s66))⟩
private def s22 : PLift (ClosedState 279 (0x30010140000000000000000000000000000000, 0x20000024bf89e00000000000000000000000000000000)) :=
⟨(br2 165
(pcast s23)
(pcast s50))⟩

private def cube0 : PLift (ClosedState 279 (0x30010140000000000000000000000000000000, 0x24bf89e00000000000000000000000000000000)) :=
⟨(br2 177
(pcast s0)
(pcast s22))⟩
private def cube1 : PLift (ClosedState 279 (0x30000140800000000000000000000000000000, 0x24bf99e00000000000000000000000000000000)) :=
⟨(pk 0 0 0x0)⟩

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro c hc hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_cube cube0.down hq hav
  · exact close_cube cube1.down hq hav
