import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/- Kernel-checked compact-trail `rejectCompact` certificate for `Green14.W_3_17.R3.H2.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3`. -/
-- Credit: @bigdegenenergy
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3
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
    trail [3, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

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
  exact trail_sound hn [3, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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

private def s3 : PLift (ClosedState 279 (0x8a032000148000000000000000000000000000000, 0x8000249789e00000000000000000000000000000000)) :=
⟨(br2 180
(pk 5 7 0x2ee3766a8b7b0a079b766958903792a1aac49855855d069b1220cb5)
(br2 174
(br2 205
(pk 2 3 0x5dcb38e7)
(br2 230
(pk 5 9 0x664b885b8c9c1e1a624a7d99d71cef8669debb86159307db92c5ade2ee61436cd39895b583)
(pk 6 8 0x6759304d8cd67428cfb5dc724dd99305bbee33a1ded6b26b78bb845897584ccadac58ce87d1a762d8305c96a6542dc6159318935a7258b5bc62cb8b0630a6245c8cd59daf)))
(pk 5 8 0xc58e32f65bc36c3b85f1f6e187d86558b1ad2e25dda50f31c2b7a4a09762cce830a6d9f66556f5b561)))⟩
private def s7 : PLift (ClosedState 279 (0x4000a032000148000000000000000000000000000000, 0x8080249789e00010040000000000000000000000000)) :=
⟨(br2 92
(br2 100
(pk 4 5 0x11a156c29650832d45a416e4589f2acd5)
(br2 106
(pk 6 11 0x718d318535a60ce490888b16f78c34d6b1853cda516b05aac2614b396b77479b762d82d6778c59c62ee5acd36942ac34c570b50b5654e8bba3cdbb1142f563)
(pk 5 7 0x5945a84d92a1852ce4a88b3cc1a928447b0a24a22d8b2f4d3)))
(br2 117
(pk 5 7 0x36c1b6b996d3045ccc285aada5e8c2821420b0a5b59d0dd584c9)
(pk 6 11 0x6bcd28518db0fa5b5632dc5b479862c6903bd732c2348a16a4b69b6608508552da33a22c389aa5e8c29630d233258c58ca088fb4ac98bb96b62cd9ada654d3)))⟩
private def s6 : PLift (ClosedState 279 (0x4000a032000148000000000000000000000000000000, 0x8080249789e00000040000000000000000000000000)) :=
⟨(br2 112
(pk 6 10 0x394b196e38cd51af0e8963614a10b71420b492a53aee34ab7b161022d2704712c6b39a61252c4504bd36c2d4c9)
(pcast s7))⟩
private def s5 : PLift (ClosedState 279 (0x4000a032000148000000000000000000000000000000, 0x8080249789e00000000000000000000000000000000)) :=
⟨(br2 102
(pk 6 11 0x5e8b498336c5584f88f34c704b394e23e6745dd6108b62c3cd730b91020db2ac608f21b63cde51c217b4a1d63cc60cdb21c22ca08139aa183674675675945a9922ce16e354284929b62b859cb69c1654d296550563)
(pcast s6))⟩
private def s4 : PLift (ClosedState 279 (0xa032000148000000000000000000000000000000, 0x8080249789e00000000000000000000000000000000)) :=
⟨(br2 174
(pcast s5)
(br2 176
(br2 146
(pk 6 9 0x3bcd3182b78d2af61b618236dad1f4356718669c239c6db1637658c4e8668e71c2538738cd1c25cace063ca35ccb38c136cfb)
(br2 194
(pk 6 9 0x2e46486a85ed6734c77834c6d0d31c92ce0a8b38dac594eb58528489aa12e28cb905c96515afb8559de649f60d56b4b386a8ae20cb5)
(pk 6 10 0x39abb8cea821ba335b506da8231e625ad3541f654b2a1061bb6958b2d464cc48c69fd18d3fa5e8634fb7542a45719331236b6e0eb3246a8b9855adedb8738d57e483026d933ec504136c99f6b996736d65)))
(pk 5 8 0x613345e96916b16b6d43bac99395cd6502c45cca11f6c986ab126d86a96736a2ce359732f56d)))⟩
private def s2 : PLift (ClosedState 279 (0xa032000148000000000000000000000000000000, 0x8000249789e00000000000000000000000000000000)) :=
⟨(br2 163
(pcast s3)
(pcast s4))⟩
private def s1 : PLift (ClosedState 279 (0xa032000148000000000000000000000000000000, 0x249789e00000000000000000000000000000000)) :=
⟨(br2 171
(pk 6 12 0x6db22b485c5675846743266db2217b2d66693959d650a10cd59cce8708594db0d39b6384a17042dc738bd67436d6749419a22cd316e1aae9838da1674b3ad62d56d06a8bbb2ace8354e0942694b4ada59d5d)
(pcast s2))⟩
private def s11 : PLift (ClosedState 279 (0xa032000140800040000000000000000000000000, 0x249789e08100000000000000000000000000000)) :=
⟨(br2 174
(br2 100
(pk 4 8 0x458eb60ccf8db16d2c2ca81e4c11da6a965)
(pk 6 10 0x31633832d831b64d8d3b3e1a774c3165e9361dac18bbb3e36c1a60cc3396b29c4943163394e32d476ec450a793619c3a65ad7728edd99f0a724a594bd05c88532ced16536c87))
(br2 178
(pk 5 7 0xb686d8b4afe5adc116919716e7998a11f16edb85ed4123e315775845a55f)
(br2 182
(pk 6 9 0x8b0d6afe654a70d319125c26cb594ebb8b79771925b83247aaee1713667a8c974c25c6985b9e636cc553c3161a56b56f2d2b0a8e0b75a46ec6a9da5ad5f)
(pk 6 9 0x19921ca10f3315971a55dc2d62ddb70a7322bb832d7757d691470db0db38c1da718d31b62c836d472ee47b161a56ec205ad31561))))⟩
private def s12 : PLift (ClosedState 279 (0xa032000140800000000000000000000000000000, 0x249789e08100040000000000000000000000000)) :=
⟨(br2 193
(br2 163
(pk 4 6 0x162162bb888ad21ab2bc45b162d226c5a4b15b55d)
(pk 6 9 0xa71d619643816e4d9ce3acc90e217a32a3125c9aa31415625c729aac2838ae64a84b8af0b4b165cdb716d69cdb03acb736c15d4947a9b6655c10eb12a12e3acdb31438c6d94162d4f))
(br2 109
(br2 175
(pk 5 9 0x1716acb48624b2b1a2c42d2a395e2e675aba3ec294ed)
(br2 163
(pk 5 8 0x2e662c18a92b260ed7256f0c4b5a161162b68d69362bd8b5745fd69)
(pk 6 13 0xf10d38b76ac5398a0976acfb06296e2bd6f1a931234a6456564c654b898562c5c45b5931a7052a4a5941696e34e3f8a71c6bf829da71a72dd6f1b73aeb9ac204396e69c0ce5b9a76b56f0b75cd5d)))
(pk 5 8 0x3c4c58fb053d8524adb98b5845ac7dabe29e1735dc5cce75759f)))⟩
private def s10 : PLift (ClosedState 279 (0xa032000140800000000000000000000000000000, 0x249789e08100000000000000000000000000000)) :=
⟨(br2 102
(pcast s11)
(pcast s12))⟩
private def s9 : PLift (ClosedState 279 (0xa032000140800000000000000000000000000000, 0x249789e08000000000000000000000000000000)) :=
⟨(br2 116
(pk 5 9 0x5bb4a0db19616e3988b1d61da69ac2c28645411f60a521c4d839c6b0ae5ba9e57d65)
(pcast s10))⟩
private def s15 : PLift (ClosedState 279 (0xa032800140000000000000000000000000000000, 0x249789e28800000000000000000000000000000)) :=
⟨(br2 117
(pk 6 11 0x7894729e6581baaeb4e5fcd997b076ada08a58d5d2ca2ba53d8315d2cadd99a0d353d9129c28eae85cd5d29ec185bc5889553d912bc392274539910b18876159f2c4e7)
(br2 115
(pk 6 11 0x1875744b8f11a721a272b68aeaca5c8f51c20bf91625ccb0a72e47a90e06ab1264d6d2ca51cb083e9830b50d53c4910d31ca5caba5882ccb399f5741c2b3ac24a87693914f594e9)
(br2 200
(pk 4 7 0x6f5a4584e58ca8d562435ada5954f)
(br2 207
(pk 4 8 0x649872d2b39735742ceaea9e17357497)
(pk 6 10 0x6647896f2ca3625b5690c49b361425c69acab0947064b0e5cc324d31aa0cab0e698cb2445ccd385b8c934c76972ae8b083e8b988a2cc43aba10ea7834d5d3b416e648b31eab38195584b3aee61d5d0af1a6375656eccd)))))⟩
private def s14 : PLift (ClosedState 279 (0xa032800140000000000000000000000000000000, 0x249789e08800000000000000000000000000000)) :=
⟨(br2 125
(pk 5 10 0xb089716d03764f98a325675747095e0e11ec59cb339c29ceb)
(pcast s15))⟩
private def s21 : PLift (ClosedState 279 (0xa032000140082000000000000000000000000000, 0x249f89e0cb00000000000000000000000000000)) :=
⟨(br2 72
(br2 178
(pk 5 9 0xcb0598308aa355411425e85042c23c86aca8504975fcc5141394574c1)
(pk 6 10 0xcfb2ab3864ca7306b983eda50790d39f635658d7f694c5058c7313a0fe39ad090212ee998a16e2bcd56556d0c4947584584b69a90bd284285cd57585))
(br2 87
(br2 91
(pk 3 5 0x1691ba2b44e963)
(br2 171
(pk 5 8 0x1670de15a64ca71610a629c3783c49ca4a53c095fc594b69955a451ce5)
(pk 6 9 0xa707d3ec1acc10d58fb2f4608a61473be2dac59921476e4cf98228e77c10c4b97a1b933e71982158b0947078c0e2cadc99f304598a6bf83e60fa7ddab28eb09635fc67)))
(pk 5 9 0x3061ad5854764c1a764c2dd5d15d58d8328e3985cdaf17f3bea38c996329c7f06294e51cd3)))⟩
private def s20 : PLift (ClosedState 279 (0xa032000140082000000000000000000000000000, 0x249f89e08b00000000000000000000000000000)) :=
⟨(br2 122
(pk 6 11 0x71a4a0555b45fd650c6b2a5fc811365386487196e1692e261cc52ce62c970c52ce69a9e17f326b683faaeb1947)
(pcast s21))⟩
private def s19 : PLift (ClosedState 279 (0xa032000140082000000000000000000000000000, 0x249f89e08900000000000000000000000000000)) :=
⟨(br2 117
(pk 5 9 0x4e8c109e1fc5789f0a119234c5f10614274c2dc2dc1f2d2055db37ec530b6bf98a34ca7)
(pcast s20))⟩
private def s26 : PLift (ClosedState 279 (0x80000a032000140080000000000000000000000000000, 0x249f89e08902000010004080000000000000000)) :=
⟨(br2 122
(pk 4 7 0x5ab2ab68dbaca0a972478a9e30ab1947)
(br2 112
(pk 5 6 0x2d21029c8599635742ccd505c8fe0f4c9072925684cb)
(br2 72
(pk 5 11 0x2c6172196538af038df54125a869a822d8b31bf306b1aba0c584cc692e1aa574f1)
(br2 92
(pk 6 9 0x3556d2ca53ca38648cb16367d5d0b4b6e30a584ababa0b3574b0a731586a8648fe0a71c651d5d2726985a1023245984295e27cb5)
(pk 6 11 0xd521a4943146901ecb31e6648599c913a6a8799a607d595c11655ed951610628dee084c9c1195325c931ad48ab87197b0f625859afe3ed6d)))))⟩
private def s25 : PLift (ClosedState 279 (0x80000a032000140080000000000000000000000000000, 0x249f89e08902000000004080000000000000000)) :=
⟨(br2 88
(br2 122
(pk 3 4 0x9753cb1947)
(br2 112
(pk 4 7 0xa0859963574394208af4e4166ae9aa2ba6e8cb)
(br2 92
(pk 5 9 0x18757459414e38ca39a63955d16313a9c85a2726de09)
(pk 6 11 0x28216cb189d0e31f431422860aca614614728d21f4b187d87d325a90799575a4bf8fb5b458c3f86928218a2cc3faca3b66cce7834cc51822d8b318558da90e31415fc354fb5b491))))
(pcast s26))⟩
private def s24 : PLift (ClosedState 279 (0x80000a032000140080000000000000000000000000000, 0x249f89e08902000000004000000000000000000)) :=
⟨(br2 67
(pk 4 9 0x2cc658ca8693661ac34c65b6a2b5d329c32d83)
(pcast s25))⟩
private def s23 : PLift (ClosedState 279 (0xa032000140080000000000000000000000000000, 0x249f89e08902000000004000000000000000000)) :=
⟨(br2 179
(pcast s24)
(br2 207
(pk 4 6 0xc290d1691772bc43853ccb2ae648d797358d5d)
(pk 6 13 0x5b461cb68cb64c5fcf10719cf3266ec6acb88c12cc29cc92dc53c6e8c119c29c45996ae86bce79930cb0e316dbb0eb19664abaa386357f2e2575631851a62f46a82ccd31ba4c8b99632ae2823ec7f30edb98b14f3c591)))⟩
private def s22 : PLift (ClosedState 279 (0xa032000140080000000000000000000000000000, 0x249f89e08902000000000000000000000000000)) :=
⟨(br2 74
(br2 193
(pk 5 8 0x14e2f458cd50e144e0ce589662e2718c29733ad5d092aba58d69)
(pk 6 11 0x29e4942ee578872c6ae94116930a3546eb2214e51c2d25845cb2a244c51c2076b92b0b0a43430a62c730e334c3ec3559506ab2a488b916c0f67eca71af0d361ce32ccb188757567))
(pcast s23))⟩
private def s18 : PLift (ClosedState 279 (0xa032000140080000000000000000000000000000, 0x249f89e08900000000000000000000000000000)) :=
⟨(br2 109
(pcast s19)
(pcast s22))⟩
private def s17 : PLift (ClosedState 279 (0xa032000140080000000000000000000000000000, 0x249f89e08800000000000000000000000000000)) :=
⟨(br2 116
(pk 5 8 0x2b98928e29e6982b8c52d5616141962ccc50ae1720ae719a630565)
(pcast s18))⟩
private def s28 : PLift (ClosedState 279 (0xa032000140000000000000000000000000000000, 0x249f89e088a0000000000000000000000000000)) :=
⟨(br2 121
(br2 179
(pk 5 7 0x1a70c9574b09732f6066a9e2bb2e1c32c2928b797757547)
(br2 200
(pk 5 7 0x31a4a8b99a72ee9285bda75ac5ad5716518911eb782c445aca2ca5bcdb6bd4f)
(br2 109
(pk 6 12 0x1970c5132152e299514a27c2de628aec484c96238a655410c9a9e1a510e2cd6f1d36ad5d28ed683345b47f3a6a785a58751dbb)
(pk 5 8 0x6285784f374698d78c528e7a86e966356356bf96b08734e1ac20d9753c19335647aee5ad5d16951dbb))))
(br2 116
(pk 5 10 0x18a1411876956f27221cb19b60b95bc66992b28d1892aca4e585)
(br2 109
(pk 6 9 0x7314117330a11d5d374282bf87a89d53ca11411a62f84a8a08c12846991e1420a90aeda8b114c3146985328ca7)
(pk 6 9 0x3742ca5784798a648e117f0e153c2f8a728c3149519d0bd434384504c92c44ab222ba2f46bce115f17215257c8f324cd))))⟩
private def s27 : PLift (ClosedState 279 (0xa032000140000000000000000000000000000000, 0x249f89e08880000000000000000000000000000)) :=
⟨(br2 113
(br2 122
(pk 2 3 0x17a354db)
(pk 6 11 0x18303e8e55fc14e6a8bd244709b63a44941b6afaca16ab085e8b92a43663ac9501e5951726a8bd59c1fc479951ca32a1fc57922384db575bb139041a8230429cd536c74b4a1821fc2e4970e106a9c2b38e934cb3))
(pcast s28))⟩
private def s16 : PLift (ClosedState 279 (0xa032000140000000000000000000000000000000, 0x249f89e08800000000000000000000000000000)) :=
⟨(br2 115
(pcast s17)
(pcast s27))⟩
private def s13 : PLift (ClosedState 279 (0xa032000140000000000000000000000000000000, 0x249789e08800000000000000000000000000000)) :=
⟨(br2 143
(pcast s14)
(pcast s16))⟩
private def s8 : PLift (ClosedState 279 (0xa032000140000000000000000000000000000000, 0x249789e08000000000000000000000000000000)) :=
⟨(br2 119
(pcast s9)
(pcast s13))⟩
private def s0 : PLift (ClosedState 279 (0xa032000140000000000000000000000000000000, 0x249789e00000000000000000000000000000000)) :=
⟨(br2 123
(pcast s1)
(pcast s8))⟩
private def s34 : PLift (ClosedState 279 (0x803200014c000000000000000000000000000000, 0x2249789e00000450000000000000000000000000)) :=
⟨(br2 110
(pk 3 3 0x14d14d0b7504db)
(br2 109
(pk 6 9 0x5b4b896555c63c699672c6a594717135e51c5c4c88a126453af212e34c34c25c612cea38599791731025085c4a32d269ac61a62cea38698e758d9f504bd)
(br2 112
(pk 5 8 0x16e2d44945dca096e2d49516b1394942f236a822d4bd14d04aa72da85b95a59881)
(br2 94
(pk 6 10 0x5345956d3161716945948d139284990b6aca2aeb8947494594c9939286392a6ad63a609b77cb8af22eeb38b4a8e2f22cd4d1792eea5a820892ea62c316b8ade308bb98b52cb5)
(pk 4 6 0x6cc2964bae224a4a8811252ca1572648514352cb5)))))⟩
private def s33 : PLift (ClosedState 279 (0x803200014c000000000000000000000000000000, 0x2249789e00000410000000000000000000000000)) :=
⟨(br2 102
(br2 109
(pk 6 9 0x4daca5343365c4644b4acaab8b38b2ac6a59474940b3205950bd5b41662f48f18f29c26c254dd1a65bac651c0b323c8152d41)
(pk 6 9 0x5996d0cf96334d570598d35a4b2a9651c51ccf96316313e2cca112e171234422448b75a4d35042ca284e302e93e2825b9a6b5827c538a088f89f16eb49d613e5a4d35d4b5))
(pcast s34))⟩
private def s32 : PLift (ClosedState 279 (0x803200014c000000000000000000000000000000, 0x2249789e00000400000000000000000000000000)) :=
⟨(br2 100
(br2 184
(pk 5 7 0x51cd30cf91e7596a2c62c6b296d504694b29855e455d6b)
(br2 206
(pk 5 7 0x16d5e45a4a5a8216d11629d790d3296a084e0a714b504d31b628c3d)
(pk 6 9 0xca94e16d2854134c37429d4136c07564c811521024dd5704098534c518c5b465a8214bfa9a1956457506d2ceb6a8214b50458d6d0b3b6e316c994b53414b5dcb19a636d655e47f)))
(pcast s33))⟩
private def s31 : PLift (ClosedState 279 (0x803200014c000000000000000000000000000000, 0x2249789e00000000000000000000000000000000)) :=
⟨(br2 106
(br2 181
(pk 4 8 0x284a19c912a29a254b919239255cb196e33a254e3)
(pk 6 11 0x2d24a9570b90da1462645b4cf9165e862d4d036e6989967cc5a9aef92a08b2843c9db32a5dc2d25eb3eceaf218359c59c59c3d6cc5a4a5b3a1635d45885cd632d2534bd254e084a96566541))
(pcast s32))⟩
private def s40 : PLift (ClosedState 279 (0x8032000144800000000000000000000000000000, 0x80282249f89e08000000000000000000000000000000)) :=
⟨(br2 167
(br2 178
(pk 6 9 0x92244c52f250c61c5e5936ec2dac38b886294336da5185171284a1adec18b89a31715b478c5a5ad306e08664b103e90e2dcf3314a199a0ee6541b6c39715e591)
(br2 166
(pk 5 9 0x5e4c8861dad322e487185e4db19adc8d68e7444322d985e59766d7f1b962d6918314e2dd6b)
(br2 160
(pk 5 10 0xe09991ad62c6accaad20cd724b48d6ba630e5c4ca8d59c15fcb58334a31b6d29693141b6d29695e56d)
(pk 6 9 0xb585e9915dc314c596b614654d69990a32f2c8818ac3af2c18cb8c88e4b5a78cb10971b6738d59ad1ab60cc8aeeb88bb8d55ad6d))))
(br2 166
(br2 181
(pk 5 8 0xc966c6a834e315d3286c3ada1a660c34cee9432546146c5fb31a5b4a1b0ec599f)
(br2 178
(pk 4 8 0x3940fe1a4a930a538d78c561cbc8c986d93d4e56d)
(pk 6 10 0x285c15ccdc98b32a18b5cc152c389522d791791e961c2e65ecf4952ca94e0e71aa1912e65fd8b18ac394e1bd272c58e998b3142d2346bfb162726297a17aea82bce70e75ec60cd0ad2e0a820fe183755875e56d)))
(pk 4 6 0x668b78cd324b59790578d3494e7)))⟩
private def s39 : PLift (ClosedState 279 (0x8032000144800000000000000000000000000000, 0x80082249f89e08000000000000000000000000000000)) :=
⟨(br2 165
(pk 6 11 0x53d97071878996325250a34f5770c5977494bc8bbb564458314f5c5691872f26ec5e4c8b26169705252861d617211e538ad34c29e264798539aa6994614f3145057532d7759418b6e505af25954d)
(pcast s40))⟩
private def s38 : PLift (ClosedState 279 (0x8032000144800000000000000000000000000000, 0x80002249f89e08000000000000000000000000000000)) :=
⟨(br2 163
(pk 5 10 0x13d062b5a60c1923686959d2f4e0a825e56d0b99795d444585655691730b498729c3c5795b54d)
(pcast s39))⟩
private def s37 : PLift (ClosedState 279 (0x8032000144800000000000000000000000000000, 0x2249f89e08000000000000000000000000000000)) :=
⟨(br2 175
(pk 6 10 0xa197534c69ca39b61925b821c6fd4334e698b29b61925bb0e0db34c7586d8ce12619da716e0589725a54d1690eeb6869aeebc94e16534c34cc909e96912e5896536d250cb0d534d6b)
(pcast s38))⟩
private def s44 : PLift (ClosedState 279 (0x808032000144080000000000000000000000000000, 0x200002249f89e08800000000000000000000000000000)) :=
⟨(br2 165
(pk 4 4 0x24a14e196628538cb36d65)
(br2 74
(pk 3 4 0x34d250bcb262a54d)
(br2 179
(pk 6 9 0x29a316538658db60c7186586594e196718c198518333e3064ba9ae49522ae50cf10af05a8b914c5b9a604f8711cd411e61c306291653b9265b061962c4654db38d93)
(br2 109
(pk 6 9 0x325c11a533262871a8618753462c29869b6661d8f5a41ab18ab696961d7900eb06286298628a9326c3aca30a504b68b68c38af2d2e49522fe17cc68dd69432c5b4b13c571)
(pk 5 7 0x2f2c998d5b4b2832cf1316c885342e56d24a578548eb32d9f)))))⟩
private def s47 : PLift (ClosedState 279 (0x8032000144080000000000000000000000000000, 0x200e02249f89e08800000000000000000000000000000)) :=
⟨(br2 171
(br2 179
(pk 4 6 0x858e35b45e45fc5cb0e644336db99365565)
(pk 6 10 0x5a4a73c56d018a65bbe24a5dd7f5b59f0da85495a538c397942c38ab69652c41cc6a92aba85fcbc8bf8c8b3664ca724ab285cca75a464c4957f062b0e5fc284b8843b76645932e653ada2722fe4dd2567cdb))
(br2 161
(pk 5 8 0x59d9d2e22ea34c5789e9a37d42cdb309e90e5e5712d432a5dd930db4e525)
(br2 180
(pk 5 7 0xbc96719d654654bfaee1672d46759561419f5d4ce96214e6dada0b561d3d)
(pk 6 12 0x15aca858b625e46ccdb86d5c918b36a74c79122316398bc8c2c98f29b52f278aea1b70b51525c5955d53d058af62feba8c5983494ca8659e22a56d))))⟩
private def s46 : PLift (ClosedState 279 (0x8032000144080000000000000000000000000000, 0x200a02249f89e08800000000000000000000000000000)) :=
⟨(br2 166
(br2 188
(pk 6 8 0x282152539b62da62cb102695e10e2bd9f59c2a42a44b9620a0996cface348c58853262a4950ab9e24e4754744c89396b454ada62d87)
(br2 160
(pk 6 11 0xc5864d8b0af67d9117f316655690196cf9671b6e498a324324e08da2ce0533146596217f72cdb2f56d061d395b565)
(pk 6 12 0x64d8b33eb381dcb398b6456d16d594634c2878b4266cb482d2588db74c64c43ace34ec5ada18a2ce5b4859f51fc7e4b6b0e0c542cbd84d92e51de90cb10e4f46db8239221c61c549b6c2895654a7)))
(pcast s47))⟩
private def s45 : PLift (ClosedState 279 (0x8032000144080000000000000000000000000000, 0x200802249f89e08800000000000000000000000000000)) :=
⟨(br2 165
(br2 178
(pk 5 9 0x29cd30c3b7685c674358b138c3c2c38ba15a13232c6abc248b6e0cb494c3aea2f630685cfdaf261cc5)
(pk 6 9 0x1793065fccb0b118f494db0dd8952e2598bf94e34d8b1252f2bb8c89790cb0fe92819225cdb1a65385c54130e59b161e636c3265c5472ee21ccb67d67))
(pcast s46))⟩
private def s43 : PLift (ClosedState 279 (0x8032000144080000000000000000000000000000, 0x200002249f89e08800000000000000000000000000000)) :=
⟨(br2 167
(pcast s44)
(pcast s45))⟩
private def s42 : PLift (ClosedState 279 (0x8032000144080000000000000000000000000000, 0x2249f89e08800000000000000000000000000000)) :=
⟨(br2 177
(br2 188
(pk 3 5 0x52cc685696530a58895)
(pk 6 11 0x2cc4a96716a2e62554d05fcdb162b68a5aca16252c5cc5fcb9b6a645750d316617f1bc2045e94e6d8c9962b6b66316322ba8b6962b883542dcd35d4955042da58829caf36c634c29a619f0b769c63d6530a6dae22554f))
(pcast s43))⟩
private def s51 : PLift (ClosedState 279 (0x8032000144000000080000000000000000000000, 0x2249f8be088a0000000000000000000000000000)) :=
⟨(br2 121
(br2 167
(pk 5 7 0x668cb60c594b38a13747081ad6734c0be3f9d337e0a930ab2835a9ac98668cb60cdb)
(pk 6 8 0xd993d1b35b4504b9aee12a5c4c2836d415b4bbad20cd1b6b285acb12cab68baaeeab83144a8ba902a096b031459c816b5415b54d))
(br2 109
(pk 5 7 0x59458d415bc9c8488505cf5bc5497a28229a3e85937462cd98d9aca27cd3)
(br2 94
(pk 5 7 0x2de2a453ca68e50b934ca312a08d1a61923f8a793e12a29d9d1accd)
(br2 100
(pk 6 10 0x2c453ca310eb78a693d162428184929362c45a99a16a4f4519a501ac1ac1161c3f90208f1f5713349f13d0ab9636dc8502e62bb2e4d88f3348b09911a72c1265890237453ca113d32ca9)
(pk 5 7 0x1472d53d1462d25dcca8b198b3825a94f33453cce8a791e5e4cb)))))⟩
private def s50 : PLift (ClosedState 279 (0x8032000144000000080000000000000000000000, 0x2249f89e088a0000000000000000000000000000)) :=
⟨(br2 133
(br2 101
(pk 5 7 0x2d4b594d09b15e6542eab38af1a6b1a821ca36c59c9715e34d4f)
(br2 109
(br2 171
(pk 4 6 0x5b45957914e2da5a4bc8ee9912ceb28e596d5c54f)
(pk 6 10 0x5fccb96d2ea1652846e9791672fe62c65d6d0c892a1fd6350410a34ca33fe18534c548b653a9a1bb594644b296d31a316b48c19f7416b1a9a36e2a46eafe2c607e78d6d69d4f))
(pk 6 10 0xba96518b15e3660e5b262db16b38daad618b2eaa08daad6b1a9a10e58cba8538b53355702f2a68976dcb7ace3354f)))
(pcast s51))⟩
private def s49 : PLift (ClosedState 279 (0x8032000144000000080000000000000000000000, 0x2249f89e08880000000000000000000000000000)) :=
⟨(br2 113
(pk 6 10 0xc693912ea68a38975d4d31470a6a824b9aa2d629c708cb1aa9e87584b9aa5880fe4ba9e12e6a8548a12f4db)
(pcast s50))⟩
private def s48 : PLift (ClosedState 279 (0x8032000144000000000000000000000000000000, 0x2249f89e08880000000000000000000000000000)) :=
⟨(br2 91
(pcast s49)
(pk 6 8 0xc68a713d2d429cb299d14f254534334a697555d8736c4942e4a6b2a5dc32a6bce9942a79c61b314f1fc55d873245bc698bd36ceb))⟩
private def s41 : PLift (ClosedState 279 (0x8032000144000000000000000000000000000000, 0x2249f89e08800000000000000000000000000000)) :=
⟨(br2 115
(pcast s42)
(pcast s48))⟩
private def s36 : PLift (ClosedState 279 (0x8032000144000000000000000000000000000000, 0x2249f89e08000000000000000000000000000000)) :=
⟨(br2 119
(pcast s37)
(pcast s41))⟩
private def s35 : PLift (ClosedState 279 (0x8032000144000000000000000000000000000000, 0x2249789e08000000000000000000000000000000)) :=
⟨(br2 143
(br2 119
(pk 5 9 0x32252cb281d634d6d534a58668b4a9aca94e16d2f429a67d4b3245bc52ca7355790df8b75356b)
(br2 117
(pk 5 10 0x518ba96a10e30e5a94f08728c728dd1a6578e70a907b07e34ce70c796f61ca78c52f4a7)
(br2 115
(pk 6 9 0x29a3260fcca8c90973549b0a69923544a96e16212a39461d6d2c6a694b2cc102538f302f25b8f359d4d25453cef98b1710fcd394352cd3)
(pk 6 11 0x28c594a695e19115ea794715729eb294d3342ca5e49909f16e51ca196a04ab265bd6719aa79a61a67084c8950668da72c26451ae60fc9f12e6a861cc594e22cb182eaa692a16a66aae04ba9ab385dd6529a69ccd53d0b))))
(pcast s36))⟩
private def s30 : PLift (ClosedState 279 (0x8032000144000000000000000000000000000000, 0x2249789e00000000000000000000000000000000)) :=
⟨(br2 123
(pcast s31)
(pcast s35))⟩
private def s56 : PLift (ClosedState 279 (0x4000008032000140010000040000000000000000000000, 0x80002249789e04000000000000000000000000000000)) :=
⟨(br2 87
(br2 85
(pk 3 5 0xb090b1f68f98f)
(br2 195
(pk 5 9 0x16910b1c6668a30a09791e465459d572c29c8d69951572e6ae8bd30ab489e8d52460f0e72c251d8b)
(br2 63
(pk 6 10 0xe717329e58467d575dc2fe73957624a382fcfb1615dcb389e842ccd6d43ecb10fb59de302fc6336abb94773459cb094762db302f2f1b3eab9671ab2e62eeab96139ddf)
(pk 5 8 0x28e3264e5e3147316c183c91f2aeb385b8d34f418e2ccf3334334574c70fb27a334811692f43d))))
(pk 6 10 0x14312530651cb1942b98858b097e3dd1f07b8bf0f451c7f16961ce70b38fe3b46485b8f71c6668b39792d21eeb097a1ee39cb30e716e4081167b8fb5cc58d1f0b31a617e1e85f8fe61ce715d8b))⟩
private def s55 : PLift (ClosedState 279 (0x4000008032000140010000040000000000000000000000, 0x2249789e04000000000000000000000000000000)) :=
⟨(br2 175
(pk 5 8 0x286cf99aab9730d598f1ecab8ab98f2163ec7f1610ae7697e1793acb7)
(pcast s56))⟩
private def s58 : PLift (ClosedState 279 (0x4000008032000140010400000000000000000000000000, 0x2249789e04000000040000000000000000000000)) :=
⟨(br2 195
(pk 5 9 0xae8ae96f59c38ccd27a1ce0a139c5b91618e47ca783c2ba9e87199ae682ce4f469aba73b1615731d5f)
(br2 85
(pk 5 9 0xa3434a18bf022c57284f70cf9462ccfb5cc1f6a383ecbc97a7bb1e14e3ed1f)
(br2 52
(br2 228
(pk 5 8 0x374af0820b250c53ad62be16943447838942458508dd29d5d05e946274fb)
(pk 6 11 0xc58b98ae1e65795f5743dc738da0b135a3685883c942ae98e0b131c798e302c59f574e74341a639d5d29e3161bcaf942194bd0a11ba0508c739c7b9361cd39cd308b0fa79aba15d5a4c4a9e3edb3))
(pk 6 10 0x10d28e16e2e653ad60e33c6579cd10d584a3a8217a31671c245ab39c39c7bae6ae8fb0cd1ee0cd2ce8687b97aa08734d2859b8e6ace70f75cd5d0588cd2bce6a9e3edb3))))⟩
private def s61 : PLift (ClosedState 279 (0x4000008032000140010000000000000000000000000000, 0x4000000002249789e04000400040400000000000000000000)) :=
⟨(br2 146
(br2 115
(pk 6 9 0xc185798b2c47b8730912ae2f217a7b90ad28664d282bcc76b45eaee1225ccbcb061c330e599796255d0d29572c25785dd5d73539)
(br2 123
(pk 5 8 0x15d18b1a13162c55d18958d730d99b61520db3ec5997ab0b1e32a36d57)
(br2 91
(pk 5 7 0x3f98930621a55c570a11635cc65a823326ac575733cc2f2658644b155ce3)
(pk 6 10 0xd58bd95e1cd7728e19f322bbaae28e1462bd8f15f28eb99f634a574a78aea8e59cf31ad0af3ec5082ba869795dca38fe15736ced3ac5cc5845799617eab8a39ab15d5ccf307f1da1622fdab0c8962ab8bd38cc7))))
(br2 208
(pk 5 9 0x34a0452fcc99677a40fa67d576642c2b9957574147196539797a41fcd9b322ceae9ce1575750b)
(br2 109
(pk 5 7 0x1731932f22f2659736243163ed730c916454a8215731d0b)
(pk 6 10 0xe493922c74c63aba19a3a63ed5d2046cc719672a42ae459ad15d4222dedc94159c28245881335e315d0e32a4575ad0b19ce5bd6715d10266c4a073b5a2c95d1472c65345b8739c659c13673941324a90e72058b))))⟩
private def s60 : PLift (ClosedState 279 (0x4000008032000140010000000000000000000000000000, 0x2249789e04000400040400000000000000000000)) :=
⟨(br2 194
(br2 146
(pk 5 8 0x1617249cb5a1477249cb2a32a272d695a272272508c92f417abb854b1231ced)
(br2 118
(pk 4 6 0x4225497e31d7703d8cb28589)
(pk 6 13 0x6b4dc86e4fe85ec2a755c9332f8864b421b623e2d2fb95a29ecf85dcfb51de90a935a174b48c388b32605054a9a19329cf18db53ccc8b0ad24e5951394222de36d911842d25e8c381bd831eed58d2baa738bb8b15cd5d)))
(pcast s61))⟩
private def s59 : PLift (ClosedState 279 (0x4000008032000140010000000000000000000000000000, 0x2249789e04000400040000000000000000000000)) :=
⟨(br2 82
(br2 123
(pk 5 8 0x23e22ac2bb8122ea97a285410a123e2b85cca3ac20fe5898962c504ab8a094219f28ec79732f4db)
(br2 143
(pk 5 8 0x31c3ec19a79ace1d6216538b39f7078588fb2cef195e2d6584c490b10b335cd029cbf3ad8b)
(br2 91
(pk 4 7 0xa08b1a4ab9858aae32c15665857aae718f3)
(pk 6 11 0x1b61e6558ed14f1dad599616b204c4857aee14258aae21a50c1f4928ed3cd7309297a29e54842cfb69451c1f6a382cccd152d9b1e0799b6a3ae63123cd571fc36c51d8f0fb5ccab15f3120db2f5413b4bf))))
(pcast s60))⟩
private def s57 : PLift (ClosedState 279 (0x4000008032000140010000000000000000000000000000, 0x2249789e04000000040000000000000000000000)) :=
⟨(br2 106
(pcast s58)
(pcast s59))⟩
private def s54 : PLift (ClosedState 279 (0x4000008032000140010000000000000000000000000000, 0x2249789e04000000000000000000000000000000)) :=
⟨(br2 90
(pcast s55)
(pcast s57))⟩
private def s64 : PLift (ClosedState 279 (0x40808032000140010000000000000000000000000000, 0x4000002249789e04000000000000000000000000000000)) :=
⟨(br2 171
(pk 5 9 0xb4a1abf97902bc6d9a95fcbcb3e10b66cc9acec4977)
(br2 115
(br2 193
(pk 5 7 0x754142638da2f22ce638bfbe236230e79d79754735ab2bc16e6ecaf0953ad8b)
(pk 6 9 0x1631ba5a442c7183ad7f2f2d697e2f262d4b07195e62d6707d95e356c58bc8a10d378cc5a960da2bc63acebb8b48dd0b4c1633ee497e0a72bc4458b59d4d))
(br2 136
(pk 6 12 0x1426d45e8e530652c2bc870ee19b42c2bcf359c18369c33450aee7594e05a9c71edbb34e32c36c734b91792ee1a4a11967998e0bf624192c18cd5dc24c2b9773ccb7)
(pk 5 7 0x8d14232418b6b4bf296bb8bcb0616e0c716e579d642ccb))))⟩
private def s66 : PLift (ClosedState 279 (0x808032000140010000000000000000000000000000, 0x404000224d789e04000000000000000000000000000000)) :=
⟨(br2 194
(br2 166
(pk 6 9 0x1ce322b396b0ed0e1b6661db106dace5adc908f8b1b6661db10fb0bf444bf96b725b706cdb158c6456b694850b71b628c161694c897e3246b167204a9)
(br2 180
(pk 6 9 0x62c850c752c6b4868e51a431c52ce70bf18e8f92a23e3f8b38b70b7445b30bf23e1ce6cda519f1b6548719b732ea5b1e23e63d6b)
(pk 5 10 0x392c48d29029e91221e476b921956d5b12141f6c88c38b5b62635672a41521ce47dc96254b)))
(br2 166
(br2 102
(pk 5 8 0x66c611da1d508d6d4651ba35a754956943aa42842c5851f31ed69d5255950b09955a4d5)
(br2 84
(pk 4 5 0x3946d8a305ba2247c6b05b94a39481)
(pk 6 10 0x11f2dc5cb1260d672f214eb58255b50fb3c636cc5bc216265472b621b678cb596172459c538b4a6e1e647cb719514a16747c6b2fdb710d10d5841ca1ca3597e36d691890d6c196b69485)))
(pk 6 10 0x548db96f6b414ada8cf9aa66967296b48d2ac21672de282222c58e787d7345ddb5079b766d4a50e3354cd5a435447d6715215a204504b394a354cd58595)))⟩
private def s65 : PLift (ClosedState 279 (0x808032000140010000000000000000000000000000, 0x4040002249789e04000000000000000000000000000000)) :=
⟨(br2 146
(pk 4 7 0x52d0d31635e62ce31e62ce69459d4b39d61)
(pcast s66))⟩
private def s63 : PLift (ClosedState 279 (0x808032000140010000000000000000000000000000, 0x4000002249789e04000000000000000000000000000000)) :=
⟨(br2 174
(pcast s64)
(pcast s65))⟩
private def s69 : PLift (ClosedState 279 (0x4080000008032000140010000000000000000000000000000, 0x4000802249789e04000000000000000000000000000000)) :=
⟨(br2 174
(br2 185
(pk 6 10 0x73459c5785729c3cc2b98b2d4704ee99573d3907996e3ac704c58e6b42655390bd0b397e3245ebea92b623a63ec724324a110a7bad621a3ed7f)
(br2 136
(pk 5 9 0x39a324a10ed1460b76946e92ac18336694d32de5a8254d5684c4a7a34270442cb508d3d2654dd19257d67)
(br2 213
(pk 6 10 0xe506332a174691950ba3422292a0952fc869aa3524945a98e3241b3694bf1253242965f8c915e5a82fda13525097a14b38292842b923b4cb)
(pk 6 9 0x34c59c9e95e0f714cb31610d51844892a0d314c684e492a31c4516724a584e487f30ef48a583f8e492a5f8d2b525e8dd8bd3926a459c59c50b923481c6d38858f633219d7f2fcd492a61dc7))))
(pk 6 11 0x3b5c96d4c49471c90a3bfa6b5b1215a507d9ce47c1c67d9256440a53ec76b9258d672a41c9625910b73a47bade0b510b7dcad4e561))⟩
private def s75 : PLift (ClosedState 279 (0x80040008032000140010000000000000000000000000000, 0x402400880624d789e04000000000000000000000000000000)) :=
⟨(br2 136
(br2 91
(pk 4 7 0x5a8649792fec18e099a1ad2fcb39ce0e72d4f3)
(br2 99
(pk 5 8 0x1a12beda8738eb0d6bbe3b4bf1e6435790d699a59d61)
(pk 6 10 0x955e42d4a59797541643b5ab21a704cd1421b334d0b0a117f67c28ecda0b3b6b39f60ed2541664982e4952bcb53cc3945a879ace1724a816a3abaa1aa509672fce7)))
(br2 213
(pk 6 13 0x15e324624bf05796a1426a8c95fc3ec2d4f7584bc8bc8e680de5784180c2d2e6a1573c7359b6942c2b4b6a4a85e49b97e31c7d4b506a5cd2fce51345697a2c25e4cb)
(pk 6 10 0xe32c262c5840f45fb167b8cd8e51950d662c719bf4dc5aace2fe16ae09a952c1395e4b083749b29ca08fb354254694c3ac2705950b086316e34c9517a0a2374af2d5d5)))⟩
private def s74 : PLift (ClosedState 279 (0x80040008032000140010000000000000000000000000000, 0x400400880624d789e04000000000000000000000000000000)) :=
⟨(br2 185
(br2 125
(pk 4 7 0xd599f09559cbf17f034a349465fad664cf7)
(br2 117
(pk 4 5 0x9b96e2725857917f306868a1)
(pk 6 12 0x60c2bcb3077cbf684cb0d519232a3943945684d1a410a2e43b254bf0a117e29cc7072ace5fc538c70bc8de18e5397e558724c1b1619f64d7926c3945a9667b8ca8355a51c16547d0bf0a17342842e4b32bcb50c73b4f3)))
(pcast s75))⟩
private def s73 : PLift (ClosedState 279 (0x80040008032000140010000000000000000000000000000, 0x400400080624d789e04000000000000000000000000000000)) :=
⟨(br2 171
(pk 4 6 0x17f1731df1a53b458af2cf81bb77d79684f7)
(pcast s74))⟩
private def s72 : PLift (ClosedState 279 (0x80000008032000140010000000000000000000000000000, 0x400400080624d789e04000000000000000000000000000000)) :=
⟨(br2 174
(pcast s73)
(pk 5 9 0x1632ae3aa51c55d695e45ccd68538ad102644d699a2d26c5675841912c657db5312538fb1635058d))⟩
private def s71 : PLift (ClosedState 279 (0x80000008032000140010000000000000000000000000000, 0x4004000806249789e04000000000000000000000000000000)) :=
⟨(br2 146
(br2 174
(br2 171
(pk 4 6 0x1d638cbf162cf8695f5161684f7)
(br2 185
(pk 6 11 0x3ecbc82c2e997e2f218e2f236956584f76b436a3423ecbcb56126e997e1993ecbc8c719a7b8b167c2d4b08685e116abcace3625fd83)
(pk 6 11 0x2c25e4658254f0b421b4c39610b559cc58f199931a324b0979316d58584b397e31c298bf96718e4a84d9371963498771ce7)))
(pk 6 11 0xc73c229657da506d2ce5ad411573624e4755dd3123163ac798c4b220a39732f4fb2f231c669eed283345e8b9c22488d58796f434a64c39ed29931cd736c42b5396b561))
(pcast s72))⟩
private def s70 : PLift (ClosedState 279 (0x80000008032000140010000000000000000000000000000, 0x4004000802249789e04000000000000000000000000000000)) :=
⟨(br2 158
(br2 180
(pk 5 9 0x735a1574951dd3946a83343ecaf5cc68ce7196dc85ad5d3ca1f6d286ac2ac7d5747d9ca348a1)
(br2 174
(br2 185
(pk 5 7 0x62c76c7b9059f6b58578f71f6c9b421663ec8686958b65469464b4272561)
(pk 6 9 0xe48ed0ee92a61c2a4638d224a50862d251ca1f6348c59951aa50b561a735431d250d495e5abaa7381cec58fb6947a4e083eda5624b505a98e21a738fb35511))
(pk 6 10 0x43412a86bf207d94a869220b524a66d8b0b997e7d83e8a5434a90769521525a8d51b9356658e76f43b41f6869b52943ecd572439c568d28a95cd39)))
(pcast s71))⟩
private def s68 : PLift (ClosedState 279 (0x80000008032000140010000000000000000000000000000, 0x4000802249789e04000000000000000000000000000000)) :=
⟨(br2 194
(pcast s69)
(pcast s70))⟩
private def s79 : PLift (ClosedState 279 (0x20000000008032000140090000000000000000000000000000, 0x84000802249f89e04000000000000000000000000000000)) :=
⟨(br2 177
(pk 6 9 0x14131e30676ca5b9e29666435469abac497b05855d2fc5e82baca9612fd8902297e5c8b49a60fb0fa428e516937a34d411ad0d0aced39cb1b534d891fdf5)
(br2 180
(pk 6 12 0x167655892820ca90adb8ca842bbed2a9a08b1ca2d459dbb1ec29ac19672dc1cae49615fc06a61cb505090a2e4af3543065b97f32469aba13a19c1166ec7b2fe5f85a99234d4b)
(br2 179
(pk 6 9 0x42c42cbf0b734c16e14cb3216c19470fb0d36cc2ba488a9625610c49872e6aea8232a1ca3f834c439df3eaae92a0d3192ee97b61d4d)
(br2 176
(pk 6 10 0xc694102f55d2d41eeae90d355a50dc97e192d49936549283dc74afe34a4954b14b61d790ad091152c4af62ba16e64da50b7141574c9b2a49573)
(pk 6 12 0xd489e9aa352c68d48d5192cc814e0d495366dd987326495c70599aa324c9a2229634aff85b9937542d5ab0b161d790cfa9a1835349296e64d73)))))⟩
private def s78 : PLift (ClosedState 279 (0x20000000008032000140010000000000000000000000000000, 0x84000802249f89e04000000000000000000000000000000)) :=
⟨(br2 115
(pcast s79)
(br2 123
(pk 6 10 0x7255d2860c957421cdf9f6a686da8e1b629c534b085e54d1b6c483988b16a0fc2d44d8be6a96e2f2a3ae63925ac28eb09791b35340f62c561494bd1692858f)
(br2 91
(pk 6 9 0x14d0a15045841caa69612c430eca98328ea0851c73ca12fd895cc2f2a69970691721df5e4bf6251106a96a494e3)
(br2 95
(pk 6 12 0x7bc5fda7057d5d79c8596f59c28c624a951cfb10b93d2c266d473ac5846a8fb97a34e42d376ac4f4a6886852222d38b19a72b42feb096f51c53485a6ec7863cb394e51c29c15f73c63db729c7b3ad73)
(pk 4 5 0x63c5a8b78c38ab324fb0afb1e5cceb)))))⟩
private def s77 : PLift (ClosedState 279 (0x20000000008032000140010000000000000000000000000000, 0x84000802249789e04000000000000000000000000000000)) :=
⟨(br2 143
(pk 6 14 0x5b85a49534c6ab12b09470644b09d530a4a8811695e439c75b0e538738b197328e5f9f65ac14e759daa68c38eb06985f1ba0b134c5739c32ab0866ad27594e5ad0d)
(pcast s78))⟩
private def s84 : PLift (ClosedState 279 (0x200008032000140010000000000000000000000000000, 0x2000020084000802249789e04400000002000000000000000000000)) :=
⟨(br2 239
(br2 52
(pk 6 11 0x5cd5d0b93eca08a085f8b70aedb87d95e36c3dc2b859d892f65795d215950468f7216ae96b1671b67d9ca08b0fa638b394e3dc22cfb3542e632d41189584ae8b99573dc2be2f4bf3ed25)
(br2 63
(pk 6 10 0xa5a4a5747bcc48cb17aa082ba7286db2a0b721464d67322c4ae62ae2e655cf716ebfa9a2163ed5f13d32a3ed6b)
(pk 5 8 0xa69251795742f2af8a68a6b127b81bcf73ed730b5a9a495570c713942c7da222c23ac5cc7d96b5351f)))
(br2 250
(br2 63
(pk 6 10 0x32ad298d2a4b4852d110e0b0ad5aba1ab2e6ae925504504ae85c85cafe1ce72cd3b12ca8aeb0a1695047d8505672e61babfb2a08f94eca8f79bf3ed8521435619629a823ece55345a55f)
(pk 6 10 0x17f17f5ccc2a9a1ee39d8316a183684b08b3b12ae88882fc5e90a2ce9c95d534af9f63220c49a76acdcafe2ba5a58339c32a6349ca9a5757350450525))
(pk 6 9 0xbc9891a10e781442aba2f27283ec5acd55349e8b98bd575b5169169272a693d0db5759514b1796344e4a5ad2664152508b51953755d61430a7346d1b631e75863cbf3ed25)))⟩
private def s83 : PLift (ClosedState 279 (0x200008032000140010000000000000000000000000000, 0x20084000802249789e04400000002000000000000000000000)) :=
⟨(br2 217
(br2 146
(pk 4 8 0x69c36a55cb99eec78b9b12b095d)
(br2 160
(pk 5 6 0xbf8caac22f61613dd8f0a71ee17e7dae6a685fcc19ce05b9cf36d955cd5d)
(pk 6 10 0x17363c4345790b1ee1d63dcdb5342ae2bd0d30ab48bf98531255cb513d05f8db615890759ee2e6694bf534af9f61671d62dd1117f2ce17e5fcb3b06738e795f5cd5d)))
(pcast s84))⟩
private def s82 : PLift (ClosedState 279 (0x200008032000140010000000000000000000000000000, 0x20084000802249789e04400000000000000000000000000000)) :=
⟨(br2 85
(pk 6 10 0xe6b2a5754107d085126a085b9c129d4d0a11416bc7483a4bd142d9b1e0a75351f3dc0c797a6d9ee1b363c8f96714e5f9f617e0c19612ceae8afaf28891f31d0b)
(pcast s83))⟩
private def s81 : PLift (ClosedState 279 (0x200008032000140010000000000000000000000000000, 0x20084000802249789e04000000000000000000000000000000)) :=
⟨(br2 118
(pk 4 6 0x9b957065a8263830a4f58f29cfb0694eb5351f)
(pcast s82))⟩
private def s80 : PLift (ClosedState 279 (0x8032000140010000000000000000000000000000, 0x20084000802249789e04000000000000000000000000000000)) :=
⟨(br2 177
(pcast s81)
(br2 109
(pk 4 5 0x15d14714d1ed9b0aeb5e5e58915d24a63d41)
(br2 208
(pk 5 7 0x648a715e0fa4945ccfb0bcac2574b48ae1d524a5f93d2bce7)
(pk 6 10 0xa695d60c2dc8fade55c312868c3a9a1393226b573584b7b9a17317355c38d5d0648b55843755d6b46dc5496f644bf021a538bca82a6ad22e6aeb0607d93930e5a8b992aae94d4f4af))))⟩
private def s76 : PLift (ClosedState 279 (0x8032000140010000000000000000000000000000, 0x84000802249789e04000000000000000000000000000000)) :=
⟨(br2 197
(pcast s77)
(pcast s80))⟩
private def s67 : PLift (ClosedState 279 (0x8032000140010000000000000000000000000000, 0x4000802249789e04000000000000000000000000000000)) :=
⟨(br2 187
(pcast s68)
(pcast s76))⟩
private def s62 : PLift (ClosedState 279 (0x8032000140010000000000000000000000000000, 0x4000002249789e04000000000000000000000000000000)) :=
⟨(br2 167
(pcast s63)
(pcast s67))⟩
private def s53 : PLift (ClosedState 279 (0x8032000140010000000000000000000000000000, 0x2249789e04000000000000000000000000000000)) :=
⟨(br2 182
(pcast s54)
(pcast s62))⟩
private def s91 : PLift (ClosedState 279 (0x808032000140000040000000000000000000000000, 0x224978be04832000000000000000000000000000)) :=
⟨(br2 117
(br2 91
(pk 4 7 0x4342bb6e14a14d234a082a1ad53486a22c58c5)
(br2 95
(pk 5 9 0xa0b4e27c1e69bb6a192f0855c9508892a768ab9bb1da5349f0a10b562cbd1573255d0b8aae4dd9f)
(pk 6 11 0xa6827c2baca2d4b10ab93673c3c49f2f4a719130632258c6fd376d46eca58196bbb7660d6d18331aa68418c55948101fd876ec59447d8d52cc1aba29a3826556d1ab222b885b5836fc60c9f67cc7)))
(br2 118
(pk 5 6 0x6b111574444ae9520a9584d492a5f8c18f105aaba888b896755cc7)
(br2 106
(pk 4 8 0xae9993222d4af0b52fc9b8ae8bf2ae32cc7)
(pk 6 12 0x3143387d1110c1977574b6b32644af0af0fe2ca5b51f0cab5a594b08dbb225054d08d1022bab29925b862a6e30647c8684189b1965a97e0c79e724cb797e47c3242d4af2dcd3))))⟩
private def s90 : PLift (ClosedState 279 (0x808032000140000040000000000000000000000000, 0x224978be04830000000000000000000000000000)) :=
⟨(br2 109
(pk 6 10 0x125574a10572b5650b796d64ca59960ad184df8cb55cc70d99d306b60d4d1834dcb70a718716f5a40f9bf5942c51117a1ab55c29d111112ae6e8d32dceb)
(pcast s91))⟩
private def s89 : PLift (ClosedState 279 (0x808032000140000040000000000000000000000000, 0x2249789e04830000000000000000000000000000)) :=
⟨(br2 133
(pk 5 8 0x47cc596e3c474834cb714a3a4354ae9e26585689b0d629c023196c1ace222c581cc518fa29cc52dcdb)
(pcast s90))⟩
private def s88 : PLift (ClosedState 279 (0x808032000140000040000000000000000000000000, 0x2249789e04810000000000000000000000000000)) :=
⟨(br2 113
(pk 6 11 0x60c6345891a039afe6d9422ae6bc2f50d1d262c25c56856832c784a85394a14e5ea160c89aaaba9a0af704534e94dcbf1651da2ae6d8bd1651da2f46d85e0b29cb27cd3b0e356c1a9a0bd1b6508e94dcc7)
(pcast s89))⟩
private def s87 : PLift (ClosedState 279 (0x808032000140000040000000000000000000000000, 0x2249789e04010000000000000000000000000000)) :=
⟨(br2 119
(br2 101
(pk 5 9 0x628bd1b65a4b0867c6d98a306a1ada57450c31c5b8db31474aca29a3a5b9)
(pk 6 10 0xb09431d21b90b2b0b5a286b684dcb898362d5d06d3461925356d064b26535a9054b2a31a6b4a5bc6e080e3105b70d53c6584af5dc5dcc750c2fc2fcc70bf4dc5b80f8539426d98a3a565))
(pcast s88))⟩
private def s95 : PLift (ClosedState 279 (0x40808032000140000000100000000000000000000000, 0x4000002249789e04010040000000000000000000000000)) :=
⟨(br2 193
(br2 202
(pk 3 4 0xe0bc26946cdb1)
(br2 262
(pk 5 7 0x3948729a14d735a5624312738c4b4e5fc17a92b16b88628d8bc2095296d78c56943bed28c959579)
(pk 6 9 0x392c2861492b4a0d5445cd3c2c4862dab23e595711cd192bc8a6818491392c48c59795c45340c2eaaf25c51f0d536a888146d298a24a61c91595f9)))
(br2 179
(pk 5 8 0x61cc9a3e6988f9aa08129c8f88f9e632ce7073b0e5a4b79f61935e4e3)
(br2 165
(pk 6 10 0xe38c29696ac285110c38ed5e4e485f841996d59111a52d28fb120889af23e4ab4a31571038da90c15e4c2b26193312fcb0e58d65)
(pk 6 9 0xd58d5afe5bc5e4b7bf26a45e59b0570ad36a5788365404592ae69b53542d4e31a6c58b48c2af21f52d2d591f6241c6bf963316b885c506ad21a6534c92c59f))))⟩
private def s97 : PLift (ClosedState 279 (0x808032000140000000100000000000000000000000, 0x4040402249789e04010040000000000000000000000000)) :=
⟨(br2 178
(br2 180
(pk 4 6 0x34a24a0e77048fb12a58ca8d99956dd91)
(br2 210
(pk 6 10 0xe50a73ac61cb884893230edbb2218739c798790d31ca39c5f0d522c71a9623e3ec5dcc19916d4352d98b71168697e0611224c82f48b085ade1fcb7314e9)
(br2 222
(pk 6 13 0x296284285b9072af2624ca8fe0b71cebc8c93de1cacd9830c49853143cc8fb6ea58e961c58416a3bdb961419737eb39837841d2c28a96e5896cc60c5fc7f0e50322458932afa80c96c54b7d571)
(pk 6 11 0x19359c354778e752cd6861ce3060af23a43154b152738d52d452c30a748eb1fc61459d9561c3ac6a54b5c4c910d312614615f90833262cedbb2adc8ef9b330e30a15a614611224c83960d3be32ad99876dd91))))
(br2 176
(pk 6 11 0xeec52488a90d30e929462b921de6d5b107186a8a55dc2feb897732dab0d6b923b46aceaae25dce7191445bd0cb3920e7624c7a9619339d677e459c4456f326ca817ec7a9659d25)
(pk 6 10 0xe4be2dab12b385b8f316f32c6b4529b32e232efcb1e2e263c1f667cbf0e752df95fcb5b0a1ce2c42f4c2a9659d25)))⟩
private def s96 : PLift (ClosedState 279 (0x808032000140000000100000000000000000000000, 0x4040002249789e04010040000000000000000000000000)) :=
⟨(br2 166
(br2 84
(pk 5 7 0x284459912fc1ce594b5b4a725830cb18218ec886dd955a567)
(br2 75
(pk 5 7 0x59c748b29613bc7d8b38912097e459cb0b62c986556919159dc91a31910c89d2c38dab06b28394bf5a5a5)
(br2 66
(pk 6 9 0x930c222c6a85885b9e632c649d6222778c89ca0c2b2235a614c96c4322738e34125acb0b92c984a98516512a0e3624bf9856cc615c92fc6c4b296b60da5)
(pk 6 10 0x18e1fce48e59c92ca18562477b22392cf97e0c51c6bf9853a40e9305652c6c18b09890b1b12c19910738930e7844916f428cb3b622d659dc9030469b4a594729d22c6c184a8c5b223256718593))))
(pcast s97))⟩
private def s94 : PLift (ClosedState 279 (0x808032000140000000100000000000000000000000, 0x4000002249789e04010040000000000000000000000000)) :=
⟨(br2 174
(pcast s95)
(pcast s96))⟩
private def s93 : PLift (ClosedState 279 (0x808032000140000000100000000000000000000000, 0x2249789e04010040000000000000000000000000)) :=
⟨(br2 182
(br2 88
(pk 5 8 0xb398a494e71c6179192644790e7122e4b263925a56f03c9925a55d)
(br2 179
(pk 5 10 0x6a8c18a721637e47c7d8cb2163c8ae97e73832ce73b4654fc90b15d2fce3)
(pk 6 12 0x758798aeb126a834c850e63924c9cd6440853246a95e20c694b7b0a1ab5bd8931e2fe1ce23e39897694548c4abacf8434b8860af2d28bc989574b7b060bd2146a85e5a5264355cd644bf)))
(pcast s94))⟩
private def s102 : PLift (ClosedState 279 (0x808032000140000000000400000000000000000000, 0x2249f89e04810040180000000000000000000000)) :=
⟨(br2 99
(br2 113
(pk 5 9 0x27cbb86d99637e1b64562fd6d21ac48394db2c42f57755c18715a4f9b63cd65)
(br2 125
(pk 5 10 0x16f021599182c98a90bf0dd2bc3364f9bf36d9103946ebc23cd9337e3ceb7aceb282fdcd2ce67d11)
(pk 6 9 0x7b0b28861fc9f34e6d814232c55594ab9aa3062ae7894b0dd17a222a5b6a1b6222a58f106daae444290f31b609b121ba34e6d90210a3c45494b67ceb)))
(br2 95
(br2 117
(pk 4 7 0x1b60cb29c9b9570a434e6d8e51c63599f)
(pk 6 12 0xc229cdb14b08f2e25b45fd6506adb735431ed59b6ab86d88332c970d51b65945e8e61371ab6dcd518f36c5e95e7185a9572221ba36c7f0304ed8291cd8915a578b28af1aa519e62221d2bb8b791159cfb))
(pk 4 8 0x1d492828c4f8cc87ac3992142609b6306644e3)))⟩
private def s101 : PLift (ClosedState 279 (0x808032000140000000000400000000000000000000, 0x2249f89e04810040100000000000000000000000)) :=
⟨(br2 91
(br2 121
(pk 4 5 0x1670e332c0a9594db3045bcc5)
(br2 117
(pk 4 7 0x3a46ec74ac62dec19570e59422fcbd0c716560d11)
(br2 113
(pk 6 11 0x31c279d1216a692536c36eb39aa1ba30659c504e52d26d84290d0e62d2579aab28728af18231cbd0c696959c748858bd0e914dc90bd5c4cb)
(pk 5 11 0x534a0825cd50c1b4a2a4b097f2f4508af5941ccd5854ac6ab82cee48d22bccb))))
(pcast s102))⟩
private def s100 : PLift (ClosedState 279 (0x808032000140000000000400000000000000000000, 0x2249f89e04010040100000000000000000000000)) :=
⟨(br2 119
(br2 136
(pk 4 6 0x191296192758c8943395650589963254d)
(br2 178
(br2 116
(pk 3 5 0x1426d8664db18a60891)
(pk 6 10 0x53b26199314a18d486db326359306d846c0220b4ac18588b797e1a52fc990c39aa32db71431952c26483989730e6a9b6c8831c3f9872e2de96909131a5a4a10718cb5dc63a861690ae6d8d53154b))
(pk 5 7 0x2fe60cdb1465dd6d02c48133eb68768a11d2c28a182dc9736c354af6e4cb)))
(pcast s101))⟩
private def s99 : PLift (ClosedState 279 (0x808032000140000000000400000000000000000000, 0x2249789e04010040100000000000000000000000)) :=
⟨(br2 143
(pk 6 11 0x18d34a6a8e50b39aa3a4bf0c70dd2c414652ccb3b41e2ab85b4dfb3e6399275828ca69651926e84a89f35415a6e8c49aa5f85f88732c314b73cc0fa314e91ba3ed0b)
(pcast s100))⟩
private def s105 : PLift (ClosedState 279 (0x808032000140000000808000000000000000000000, 0x2249789e04010040100400000000000000000000)) :=
⟨(br2 182
(pk 6 13 0x5dcbd177032648d6183314bc9de0db1ac39c7d9793bc730c48c15a41c61ced58739f61dc85099625c91773bc47cd28d6548739633120bd6acb3aee23ec1aba21636c7792e3565fd6f)
(br2 72
(br2 96
(pk 6 10 0x306284719250e72ee2780d6bf8f339cbb8561c636c12ac486d8d615836c719ce5dc4f79439c6d859ce72ee278255890d615b5210e75cbbade02b6ac97)
(pk 6 10 0xb38fb1a632c1264289703d36cbd0e501e67d8e55743cdb31a420c9539cc504191f32aae86d92e1891890accaaba25c690ca8ea29a1426cccaaba3788b254d5))
(br2 202
(pk 6 10 0x1bb10647c15a738c59b63946285bc99354950fe23e31459c92992b8859c99054aba2b4e71b62163cc3cc9331439ce509941634a575b335469)
(pk 6 9 0xca4942ce47d5d374234589ca0e52c417f1cacf967574e73142c40c8a0b925e8358a110a2ce2fe3cdb70a09252a5a56cc2c2929851cd1caa6b920c5189375655c5bd))))⟩
private def s110 : PLift (ClosedState 279 (0x808032000140002000008000000000000000000000, 0x800002249789e04010040980600000000000000000000)) :=
⟨(br2 99
(pk 6 12 0x1372ae079b0e55d9328678c0d238eb29f632d9b3064f8c98e4963356b78b696555dbf0fb21c14339583071cab8e6c998338ce7)
(br2 155
(pk 6 8 0x2c2d48b29221221d61cc532f461c30e1e8c10acc903050b21c14eb0b1e4782c6c1b763d85fcb49421cad78c89635e557)
(br2 115
(br2 96
(pk 5 7 0x5898762c284731ac0e635a161225844944b1f65a4e3)
(pk 6 10 0x29c379c61cc3ee2987b326c58ef90b039b26719f60f138cc5a8617f5942fe318735b42221baca96159460d250fb615711930c994e42c5714362d8732462c326c594e42cd3))
(pk 3 4 0x8703cdd721d87))))⟩
private def s109 : PLift (ClosedState 279 (0x808032000140002000008000000000000000000000, 0x800002249789e04010040900600000000000000000000)) :=
⟨(br2 91
(pk 6 10 0x1c9196196d589297955c2b41e6ae94d2846a4ca9321aa3ea220ab9415e4c59c60fa2b4e71a6026d656bc7d374e51612da65569)
(pcast s110))⟩
private def s108 : PLift (ClosedState 279 (0x808032000140000000008000000000000000000000, 0x800002249789e04010040900600000000000000000000)) :=
⟨(br2 109
(pcast s109)
(br2 88
(br2 200
(pk 6 8 0x728bd6dcc58f106a8cc8dd6a56524a3e87883e9aa32c910e33821ba3b86aad23ec3ed028664b4b0e6a9253c56d)
(br2 193
(pk 5 7 0x29a18218abb8c4b0e1d63cd6f5946bc628658f13c20e339de52455d0c738218a18ae49775fd6d)
(pk 6 11 0x30a5e4b5a9a3661d6724c39d71855e4b1b1224a1b53b2788dd6a571574494db87d5a442c7583589312572cd98d5b1e58cc99ce2d6282c998e07d9c67391f1de1d61b339d7f376d594361d6d)))
(pk 4 5 0x326b1a9a1ce44438c38de524431c629896555d)))⟩
private def s107 : PLift (ClosedState 279 (0x808032000140000000008000000000000000000000, 0x800002249789e04010040900400000000000000000000)) :=
⟨(br2 81
(br2 57
(pk 4 6 0x31c6a8799ba043a1615d370dd2dcdb)
(br2 174
(pk 6 8 0x9b8b790b10b534b88388bd196d58ca8910b71deddaca6d8c98c985f6941927596e1aa7785b4b71dec386d97731d83)
(br2 183
(pk 6 11 0x61cc29250dd5b60f07d3be61cc29256dcc58d48911775b4929850c3aca495b7316428595872e22544f061ceb1e642c61c4f187215650dd5b58310b9615fcd49830fb286c88568ef1692845bb0a0c716eb28cb5b4db)
(pk 6 9 0x2dc778fb1e662c3ac16e6a8cb3bc85b0617a16e6e8c936c08b354ef06ab0667cf305bb0e6db2617a196778fb1e60574dc5b9b667db7))))
(pcast s108))⟩
private def s106 : PLift (ClosedState 279 (0x808032000140000000008000000000000000000000, 0x2249789e04010040900400000000000000000000)) :=
⟨(br2 179
(br2 143
(pk 5 10 0x27c31a57589366073534aeb2a6f45356d04a9322d4d31bd1423144f895354f3)
(pk 6 10 0x444df9831110cd9b66fd6f3ec6fcbb82c44a93ea69e738c15c5944696b3062ae6e54d38cb70a19e20ea2745e8704b4b8662c55dbf34ca706b14e394444f360c5946a87d96936c64ce482525432a78cbbb2660d7938ce7))
(pcast s107))⟩
private def s104 : PLift (ClosedState 279 (0x808032000140000000008000000000000000000000, 0x2249789e04010040100400000000000000000000)) :=
⟨(br2 95
(pcast s105)
(pcast s106))⟩
private def s115 : PLift (ClosedState 279 (0x808032000140000000000001000000000000000000, 0x40000400004000002249789e04010040108400000000000000000000)) :=
⟨(br2 212
(pk 6 10 0x645251d511a3b43b46915723e3ec4b2eeae86b5252f2a08694850db162aea9a1d26eca58748d6ade1cea595d30565)
(br2 242
(br2 178
(pk 3 5 0x314748634fa989574c1)
(br2 160
(pk 4 8 0x52cbd1dad298d494a6979)
(pk 6 11 0x1c962477b0a296645250d383b46962cabaf224a29c71afe392b78222bc982222a5aee35629c0b76ac8f98a1e26d9ce1ab17a3b4c51c6bbb06ae8d59cd069478b0ac499158c1f6614508f157579034c956141e4c55854d)))
(pk 6 10 0x1cd69589614645250b117f52c3b4508f136c52d7712534e5dcd2876b12c1aba0bd694628575633954d18d2f229ab096f50452c34c60c7498ac38bc92530565)))⟩
private def s114 : PLift (ClosedState 279 (0x808032000140000000000001000000000000000000, 0x400004000002249789e04010040108400000000000000000000)) :=
⟨(br2 222
(pk 4 6 0x624c68c894b495610e55341a515252cc561d65)
(pcast s115))⟩
private def s116 : PLift (ClosedState 279 (0x808032000140000000000000000000000000000000, 0x400004000002249789e04010040108401000000000000000000)) :=
⟨(br2 62
(br2 222
(pk 5 10 0x35ab0818a20d4b0b498a324db1d2b882a4db18a16e64b0eb286fca92caa690d)
(br2 212
(pk 6 12 0x2c2b89ad031eeeae24354b09b9e58356f0c90795c41150690d305a5036d5769460d6f6656503bcc1594bcb1a0b55c4594648f352c55c3245bcc1594db57410ad281fcdb5754d)
(pk 6 13 0x18f191585250db1db2a46448f85517f322494ef312b78928d186b1dec69a552d650444bc9b52ca5a8c50f32224a8a360c182738c90be284928e352c182739111426daba1833042a8950b73154d)))
(br2 212
(br2 52
(pk 6 11 0x17a3152519f14e5e4c296f2ee0638313747898a495715741ce35a5ea4aa08694850bf9ad2fd5d5342ee58d4b0314db1d75bda505098e29d4b0bd574c106e86098ad295d5c565)
(pk 6 11 0x2ca2dc8f8444634c12e2b298552c0c90f264460bea1bd31571594c2ade3c4624315711d517147cb2a961bf39cab96536d5d))
(pk 6 8 0xb485c5892220ed6242f47698ab0b0a0e9694e28b49caa682f4c298d5a45dd6149431aa585bcd290a30654879a96c383a4314a12ae6d86d8c530a5e9115c565)))⟩
private def s113 : PLift (ClosedState 279 (0x808032000140000000000000000000000000000000, 0x400004000002249789e04010040108400000000000000000000)) :=
⟨(br2 72
(pcast s114)
(pcast s116))⟩
private def s112 : PLift (ClosedState 279 (0x808032000140000000000000000000000000000000, 0x4000002249789e04010040108400000000000000000000)) :=
⟨(br2 202
(br2 95
(pk 5 10 0x1da14e2847b1326d8b73142dc2dc469527284499f1af1a96955d3740b28d25b89931491)
(pk 6 10 0xc52dc778648cb644a30694a9091574a70a33bc50c594c50314a1574a931c35e34cdd0d58f20ba5a4519423561cc6ad5d39cab98a5b873855324db))
(pcast s113))⟩
private def s111 : PLift (ClosedState 279 (0x808032000140000000000000000000000000000000, 0x2249789e04010040108400000000000000000000)) :=
⟨(br2 182
(br2 109
(pk 6 9 0x58cc52860a916228cc5192b2858850cb18c95bd6531e508d38b72ae0c7694c6aca63cbd0e58b8ac6538c3839afec181f82f05baba3c46b6ace7)
(br2 81
(pk 4 5 0x3561ba325830c939ac899f)
(br2 95
(pk 6 9 0x831ac7782f43f8ed1ac68cb89de4280d4411c602ddab5c4bd3bca916332a6245fd9f1d31a75e4c4b06ae8608ed3066456f)
(pk 5 8 0x62465dab28617178db50a0c1a628658c398ec2816e628c29e218e25b562e2bfb0613259591))))
(pcast s112))⟩
private def s103 : PLift (ClosedState 279 (0x808032000140000000000000000000000000000000, 0x2249789e04010040100400000000000000000000)) :=
⟨(br2 87
(pcast s104)
(pcast s111))⟩
private def s98 : PLift (ClosedState 279 (0x808032000140000000000000000000000000000000, 0x2249789e04010040100000000000000000000000)) :=
⟨(br2 82
(pcast s99)
(pcast s103))⟩
private def s92 : PLift (ClosedState 279 (0x808032000140000000000000000000000000000000, 0x2249789e04010040000000000000000000000000)) :=
⟨(br2 92
(pcast s93)
(pcast s98))⟩
private def s86 : PLift (ClosedState 279 (0x808032000140000000000000000000000000000000, 0x2249789e04010000000000000000000000000000)) :=
⟨(br2 102
(pcast s87)
(pcast s92))⟩
private def s123 : PLift (ClosedState 279 (0x80000008032000140020040000000000000000000000000, 0x20080224978be0c010000000000000000000000000000)) :=
⟨(br2 119
(pk 5 8 0x3b4788bf31c5386a84794332c31c5397a5940d629453b3a50c2f6942bc3e87695f28537)
(br2 99
(pk 6 11 0x2d4cb09eabab283d8cb0239021a49308f29416a2e49314a17b4a1622aed594b2cc9b8498585431d21d2dd88a1265985c83c5750a56944532ced03f12616a2bad288a2d60ac3d8934dcbd)
(br2 95
(br2 94
(pk 6 10 0x9294b19c4ddb50b48a712619d62da5114142339664dd5d18f055bca3393767c122f28a718b05ed28578d363d47)
(pk 6 10 0x1522e4af1962ba1b8614940e6498cb0ae09306c6595e5a8658644578a12544f94e2d4d505d5610b35b557067141142ba95f32ced))
(pk 4 6 0x6755d2be34a5d4928b3aba57cbd))))⟩
private def s126 : PLift (ClosedState 279 (0x80000008032000140800040000000000000000000000000, 0x20080224978be0c430000000000000000000000000000)) :=
⟨(br2 83
(pk 5 8 0xbf8b91bb74c21ca304688a1d628c8726c1a6229aa03e86b2bc5eb3a47c06b24c50aca1435951f34cc9)
(br2 62
(pk 6 11 0x9711a0976746ad7f2da4382bc791622344505bae69baba52c574282579bb11457d3735424c8f8a395f1752beb298e07b5741c737eca875c4291f64d475749b2bcc9)
(br2 146
(br2 100
(pk 5 8 0x1b95e5cc57404564d472bc24c574af59428474ae64d8478bf0632dceb)
(pk 6 9 0xaf0bf79c2965fb76b282bcddb262baa5996438286578bf2345bb4a2d24f4b99614dc33a3a49b19610e2bc6591a1713a4bf0c70c718210caf98b18457537284bd))
(pk 5 8 0x16511e0b598e34cc91754dca11653a4162ae834d9d594654ba8d33143586986b1d25e81159d35453))))⟩
private def s125 : PLift (ClosedState 279 (0x80000008032000140800040000000000000000000000000, 0x20080224978be0c030000000000000000000000000000)) :=
⟨(br2 118
(pk 5 9 0xb08a35cc8f852c314b925c518508f317e2c2a087b11a4383144392e18a21cb9114cb)
(pcast s126))⟩
private def s127 : PLift (ClosedState 279 (0x80000008032000140000040000000000000000000000000, 0x20080224978be0c830000000000000000000000000000)) :=
⟨(br2 117
(br2 91
(pk 6 10 0x1266acc19652ae11a11e2fcb509529d110bf2f45944285f97a9b85cc9b17e02155d1f45752526c5fb3a22255c8f0b53a4c9)
(br2 95
(pk 6 10 0x2841fccb05c49f15c6296a17327d410ae92a2a455c928c50ae952f288a054adaab94b1e47046298e768504ed16935a3a43a5252ca0aeb16548e9794451411372842e4e931cbd0bd14213e1d25e8a1494142929753b4c9)
(br2 143
(pk 4 5 0xbd3b4cb15d0791265883c4452f4a7)
(pk 6 10 0x16a33aae8ae9920a12d51106485cac2d5aae16a37423ce68dd5b4b084f8a50a53b45e84f85ed2816a2f5251dacb83cc4b0f64790e658a19572ca11e8885094116a5e93617a5742d46e45a85e2f5a50bd4dca7))))
(br2 118
(pk 6 11 0x32cb9888ac22cea595715717226e63ca11124a8a587f146598508baaae548629471260bf2e66755d2ce52ccb0ba8c52d450c79444ab98e0408a9584b3ada1c10bed09a9069b26b08598975fcc39735751f)
(br2 105
(pk 4 6 0x15c27c4a97e1925b8aea6e16a3226ec6496e4dd41)
(br2 110
(pk 6 9 0xc89672ae47c9b8598c916b165744594429d16a51f0c510a9baba16e6dc2dc5f98a3c41468f8b72bcb516519636e6545a97e2bd41)
(pk 6 8 0x15e47cb78324af166166284c726eae8296598cb31c5cc6597ea0831d5d3460f42cc639372ac2cc6393761cb5)))))⟩
private def s124 : PLift (ClosedState 279 (0x80000008032000140000040000000000000000000000000, 0x20080224978be0c030000000000000000000000000000)) :=
⟨(br2 119
(pcast s125)
(pcast s127))⟩
private def s122 : PLift (ClosedState 279 (0x80000008032000140000040000000000000000000000000, 0x20080224978be0c010000000000000000000000000000)) :=
⟨(br2 113
(pcast s123)
(pcast s124))⟩
private def s121 : PLift (ClosedState 279 (0x80000008032000140000040000000000000000000000000, 0x20080224978be04010000000000000000000000000000)) :=
⟨(br2 123
(br2 106
(pk 6 8 0x19912a18e0c169445192ae82ad7336a65432432450aeaae94e2da2965756516914e59cbd0c928541023e29aea5e85e8c72acb5)
(br2 100
(pk 5 7 0xceaca5b43bd75022aba166166dbaca5d47d0b591f3bca711f1e63acb5)
(br2 94
(pk 6 10 0x2dc2cc5f8298372ace30bf3bc4e4e906d12a0eb5fd750b3a96585250b70b4a4a5946d05f97f2d2ce98f5d461504092975674b2aba3bce30c794212533a2291a7594e1d219732652d7f07b06a5b436ed19413ad695d4b5)
(pk 5 7 0x16138c2cc718eb574574b9a8216616d47c50b9a08a2cc2cca123eba96a16e0695d46dc8538d25))))
(pcast s122))⟩
private def s120 : PLift (ClosedState 279 (0x80000008032000140000040000000000000000000000000, 0x200802249789e04010000000000000000000000000000)) :=
⟨(br2 133
(pk 6 9 0x354c71c60c931c6a8e357432c14a1798e2fc0fe2bcc70488d5574bf38c2ae6391f3c42dce92d416e2fcd30ab1926382d46f4a517a638bf38c0855b55704a93734d5d3c4a7)
(pcast s121))⟩
private def s133 : PLift (ClosedState 279 (0x4000008032000140000040000000000000000000000000, 0x80200802249f89e0c810000080000000000000000000000)) :=
⟨(br2 95
(br2 133
(pk 3 5 0x67c5e98e59c32cdd)
(br2 117
(pk 6 10 0x1573b4648cb17a02282b51c6397a3245cc17a674509da3254727dad0ba95d0648feb4a8e17a63a8236a5cd65)
(pk 6 9 0x2d43db5a16118ea3a8259411e2cd5d0a129c59c55a822d4d506aaae32cc79da2e659434e71a4a0a55c4b502fb3e2ae438733b4f3)))
(br2 117
(pk 6 10 0xdb26c534a714d09632c18365c872f43b4928139711da5aba23565ecaf98329adf93e0745572e65ab0e17a21c64aba588a68b98ed32c24a5097aa084f8870c5087284db0a116a5e8a08b532565)
(br2 113
(br2 87
(pk 5 8 0xb51e217217217b4a5345982d4568cb2950b023cd288a5345313d1ccdb05aad22e4bd)
(pk 6 10 0xb288585097a2beb2ae22aebd820cbd2ca2be55c5e8bed9851d9d1836ac50c42d8319d5ac5f0af9876fc08b5aca51b685aae0d288a5348317216a5082849f35a2d6858e61062d45f2f59f))
(pk 6 10 0x628534b290a31541064ae6928a684b15e0855742c94d2842bcb335429a2ce5344b044a824399655ced1672be534b28cb15f372594ab16532414eab82d57532c26cbd3542e26589b0c5183534b0a8215e28ca736d0b))))⟩
private def s132 : PLift (ClosedState 279 (0x4000008032000140000040000000000000000000000000, 0x80200802249f89e0c810000000000000000000000000000)) :=
⟨(br2 91
(br2 133
(pk 4 7 0x1571962e203097aa68d5abaa08698a329cdb)
(pk 6 10 0x4d85954121ca68c185797f2ce45862a820873155d1652ae5a9ba2ca324a69a62ae5d4d08db086a82594bd1952ae59457c39ecab164285042cb165e9921c11522f541534eb))
(pcast s133))⟩
private def s131 : PLift (ClosedState 279 (0x4000008032000140000040000000000000000000000000, 0x80200802249789e0c810000000000000000000000000000)) :=
⟨(br2 143
(br2 133
(pk 5 6 0x18a664c8860cc532c574d30d50d560c1666a8cb55cf1)
(pk 6 11 0x29a5799f10d1f459cb50b513eae8a398f2ba69827d6b0519665a9aa0cb9ad38e4393e7682ba294ed15d2f575322322df8428c396ad6831e5a97a324b10b5594eb))
(pcast s132))⟩
private def s130 : PLift (ClosedState 279 (0x4000008032000140000040000000000000000000000000, 0x80200802249789e0c010000000000000000000000000000)) :=
⟨(br2 119
(br2 178
(pk 5 7 0x30e23c8f8c50c8b0e142315411c71a561d6b5344f492abe10e75d43)
(br2 160
(pk 6 12 0x33a1e6628ca8588a135462834acf8eb60cb59961aa5e86a8c51a72de33e3557f32c5eb5633a2857357449414a5eb3a17b6748f173315610e098b5cd4d)
(br2 106
(pk 5 9 0x60caf1615cc5851f161332ca847c31cb4961115a51832e647cc95742be538b75ac28c31d1f0c732ced)
(pk 6 8 0x192afa4a19617a306af969674b9aba2e628eb09da28e382538b48bd21c2d216e36c51c9b5cd2532447c2f56b534b1))))
(pcast s131))⟩
private def s129 : PLift (ClosedState 279 (0x4000008032000140000040000000000000000000000000, 0x80200802249789e04010000000000000000000000000000)) :=
⟨(br2 123
(br2 109
(pk 5 8 0xc4228a91611473a22c5570c8b2a55cb0aca928595710b32ce5e8b3942a08d583ccbf9920e659ae655d5d)
(br2 106
(pk 5 9 0x55cb29990a12f56b051cb917a2e65a4a385ed28b59473255d15d15d17a5596a2ba1752cece8a12f541)
(br2 94
(pk 6 8 0xb50f61421ec685c71cc494dfb3e0b56acc7b161690f65952505a93e2c55d0bab3aa09d616549415d5d59d504ef)
(pk 6 9 0x2cc758e30ab95d27ca0b9a16a294348b111f1a638dad282ba82149293e505a10b52ae5945951f0a532a594a11a1214c9))))
(pcast s130))⟩
private def s134 : PLift (ClosedState 279 (0x8032000140000040000000000000000000000000, 0x84200802249789e04010000000000000000000000000000)) :=
⟨(br2 197
(br2 143
(pk 5 10 0xa393e23415d6ec1f94327c5348d2f45745e962538146a393e66cbf)
(br2 136
(pk 5 8 0x670f6459db0ae87f39e3d8a30a11725e94e17553427d950952eaae8588c92d4b7)
(pk 6 11 0x2ba234bf8495412beb484344ab4a14238c5850d2d41922d4b7495ab0a38e597e518928928b51f439e928b52145e9370baa82a696e50d7314d16117328ea690d2fd8f)))
(br2 118
(pk 5 8 0x11a21c444a911627c5ccb0b5a11123c3e8b08d21611f4a193e6b4c702e6c1aba2eaa693e2351f)
(br2 109
(pk 6 8 0x6bcb70a3314648674b70a331464aca16e09b94e6384f96e34aae14109f12a548a731c14eb48ef314a10508b729d11)
(br2 100
(pk 6 8 0xce94319d382498198ef2ae51ca10852ea13e2a426c5496e3eaba14a2a46dc8504d8851f5730a9285410a19874f45d4b71a60855c4d98d32e4b5)
(pk 6 10 0xa10ae2e4147494a916a1432ba5c8498a12d49f0b5294c723e17112a5a9252fc2d4b288d1654dca68b294d444b7)))))⟩
private def s128 : PLift (ClosedState 279 (0x8032000140000040000000000000000000000000, 0x80200802249789e04010000000000000000000000000000)) :=
⟨(br2 182
(pcast s129)
(pcast s134))⟩
private def s119 : PLift (ClosedState 279 (0x8032000140000040000000000000000000000000, 0x200802249789e04010000000000000000000000000000)) :=
⟨(br2 187
(pcast s120)
(pcast s128))⟩
private def s118 : PLift (ClosedState 279 (0x8032000140000040000000000000000000000000, 0x802249789e04010000000000000000000000000000)) :=
⟨(br2 177
(br2 133
(pk 6 10 0x5488114616e2fcd303c8812ce584c515d57cc70d30ab15d354c73c459c1f54118b18a53859c5947d50418a4294e639b61a62fce9)
(br2 109
(pk 6 12 0xc1b7e1573145094e2ca494a08b29112ae6e8d32dc030b2a355411625b97f18f27a5fc3f82b5256bd6506fdcb504ae8538bfa82c78bfae65082cea08c22ce5a4a72f43545a4348c12e20a17045fdaf5952555cf7)
(br2 123
(pk 6 9 0x3e8a72e23042dcab1d216a1ac2ddbf3ac5945a829646b16928d7a8224a24a309391827497a2e605049b2dd7357411f26ca70ab2d4bd0a70832842849b31cd5)
(pk 6 10 0x175191494ae97a0932ba4448f2ae64865cd791e2ae629da10a0b8ac25a86dc47b5e1836dd8b5751111115d1647497a5b82babb9da2c463a3e2ba18e4dd411da1422143199211a21c63cc590d10e2dcbd29cbf))))
(pcast s119))⟩
private def s142 : PLift (ClosedState 279 (0x40000000400000000008032000140200000000000000000000000000000, 0x8000000000000080224d789e05030040000000000000000000000000)) :=
⟨(br2 174
(br2 100
(pk 5 7 0x185c916d1dd146ba8f71b62a828c79462862d884c8b5184b9)
(pk 6 11 0xea2340aa248d250839c491850bf10d17e2492a349320a117e698cb3b4124e4875036de1124690578b71267385b9b62823a8ed2443d25b8254e71ba5a8770db28c993144e4d88c505f15713d284e716e6985f8a332cb9))
(br2 156
(pk 4 6 0x2c26b44a972312614b29ca2ca614c5)
(br2 183
(pk 5 8 0x5c43126dac61921243246d8be16a282e796d2dc1b66292218a375f90b88b9324244db6c561)
(pk 6 11 0xd6ac22c655c614629221caf0b7a2c22458d3923065840f2528d698ab28e48b91220b9164e4ae22ae58d995b458450d9912a9e836c30849332434a6ada1576cc644abae2b284a9b31735c5611cda5))))⟩
private def s141 : PLift (ClosedState 279 (0x40000000400000000008032000140200000000000000000000000000000, 0x8000000000000080224d789e04030040000000000000000000000000)) :=
⟨(br2 120
(pk 4 6 0x18a2ea374a7064a7a1ba4a96aae94d)
(pcast s142))⟩
private def s144 : PLift (ClosedState 279 (0x100400000000008032000140200000000000000000000000000000, 0x4008000000000000080224d789e04030040000000000000000000000000)) :=
⟨(br2 120
(pk 4 7 0xe733a2546753d1b6ae86855d0dd36d57)
(br2 156
(pk 5 8 0xed03c8e539c3cc2149e9ce698294bf1466597213d34c6596a2ae0b9a82ae98572434aa694360cc5)
(br2 174
(br2 109
(pk 5 7 0x19d12a1f410a538990e4ae60b729ce7504c50d38b6aae63828c551226294218a2fcc9)
(pk 6 11 0x1ba1728f9470dd3cc768c902848f932684c718b34c15734cb93cc1543e8bf07d87d07a5c4852e45a9927b8d1865b56594cea7a1d3102628b293d1e641255cb99da5a81f45cbc22cad296d32575))
(pk 6 11 0x58448860cc8987615b1157664e4816a5c4e72ee5356d14314321a395b307ba86b8aca3221ba86ac21ba20458cb09655c44a8b29ca42b4a0c73ec798db0c958c3cc634d292221a7a5f90b527a435b15856f))))⟩
private def s146 : PLift (ClosedState 279 (0x400000000008032000140200000080000000000000000000000, 0x4008010000000000080224d789e04030040000000000000000000000000)) :=
⟨(br2 171
(pk 5 8 0x21c32c32ddb3925482d50d35eaeaea1af0955e4991795d4f715d35e794db)
(br2 178
(pk 6 11 0x14d0d79a3204b9a822eaae8634c4999574b097f057439b82bf9a36dccbb661525844f4baabac38b996317f57571)
(br2 220
(pk 4 6 0x14d18b21ab08a09ca2e45e4c9)
(br2 136
(pk 5 8 0x10a2943e84c9ca1965c8c90db0cb3745c83e8553257306496a5e4868c4977575e3)
(pk 6 9 0x13d1ee2fc0fe5dca397e628cb39c22c5744f457ac25fc8518a18b1f4518c51965a9921422fc35ea08d79ce2ba5098a0fa30e738af394db)))))⟩
private def s145 : PLift (ClosedState 279 (0x400000000008032000140200000000000000000000000000000, 0x4008010000000000080224d789e04030040000000000000000000000000)) :=
⟨(br2 91
(pcast s146)
(br2 118
(pk 4 6 0xba8ba89e99634c6d9ce36e5bc784b68b9574bf)
(br2 100
(pk 5 7 0x58c5a56f0c51f618450427ade9692147d2a40af154629857042ae428c55b55d)
(pk 6 12 0xc50bf32c3dcdd0298f3574698cb0cb3c42ba1e2574955d43ccab8992fcc50cb374e71a72860b18dd6ec55d691de31c5f94e2de14c2049b94ea0899314db))))⟩
private def s143 : PLift (ClosedState 279 (0x400000000008032000140200000000000000000000000000000, 0x4008000000000000080224d789e04030040000000000000000000000000)) :=
⟨(br2 212
(pcast s144)
(pcast s145))⟩
private def s140 : PLift (ClosedState 279 (0x400000000008032000140200000000000000000000000000000, 0x8000000000000080224d789e04030040000000000000000000000000)) :=
⟨(br2 234
(pcast s141)
(pcast s143))⟩
private def s139 : PLift (ClosedState 279 (0x400000000008032000140200000000000000000000000000000, 0x80224d789e04030040000000000000000000000000)) :=
⟨(br2 223
(br2 109
(br2 100
(pk 4 5 0x5b42ca578faae8ae82bc7d58541)
(pk 6 11 0x5056333a62c7282bace807d16c9b8be5b8b696555ca13747698e14e14eb2834aae2e655c50419ad25085083c8a1594ab96e1a70ea1ec5041f1cf2ae50d6929c57431635a6e10a4e4574130a65396e738285653bcc5))
(br2 123
(pk 6 10 0x2dc5a93220c26c4f82048313e508b72e42dc6e8b5394e709916e14e7385b9ba6986385096e0ea28c146284852e45ccd799711e5b8a51fc1f4b68a5674c9)
(pk 6 10 0x2ba67ce71da1892e6ae98e0c92dc7784dcc9196c89461611c727c5b9ce16a0b520c788ba1522d44f1466585b4dd0e708694e5b9726986748b0af0fa7d8ed1631da0b4534aeaca3a81f5870612e46596a0af2d4a53253d)))
(pcast s140))⟩
private def s138 : PLift (ClosedState 279 (0x400000000008032000140200000000000000000000000000000, 0x802249789e04030040000000000000000000000000)) :=
⟨(br2 146
(br2 114
(pk 3 6 0x1ee2146dad2ab947)
(br2 118
(pk 3 4 0xbf5b55708d0bf32561)
(br2 100
(pk 6 13 0xdb96f1fc2dd71173063db36b4b88b98e62e254b4a2ee5fdb717130eb7ac22ea1422eab798e39d43034ce713d17e42b4a5bc31e03952a385c4a917104e36e508c536c16151d712fd57)
(pk 6 10 0xf132c1e2ba8215a52725f9ce2d212a5087386b469102264856942ca1fd9912a9c82823490a2d23bca12a4db0cb0950c718a2d22348569455d3939cb9))))
(pcast s139))⟩
private def s137 : PLift (ClosedState 279 (0x400000000008032000140200000000000000000000000000000, 0x802249789e04010040000000000000000000000000)) :=
⟨(br2 113
(pk 3 4 0x13e6583c45ecbf55cc7)
(pcast s138))⟩
private def s153 : PLift (ClosedState 279 (0x4000008032000140280000000000000000000000000000, 0x400000000803249789e05412040000000000000000000000000)) :=
⟨(br2 174
(br2 158
(pk 4 7 0xc130a2d405f2dc5f99234d8b0638ce69cfb)
(br2 123
(pk 5 8 0x249690928b5284c10852e45d45a9920a75dcb19a60c12d4dd)
(br2 186
(pk 5 7 0xc19415fc2f4649f618a6d433a5e8b532cbf0b98a09737acd4afe2e4b1)
(pk 6 9 0xb518a31647de91476d4684cb08517a0a126cc509f0ba2f4b56b4624132629253043157117f675830853162642fec58997141245c8bd0b91f6ea80ac7d9a95fcb4b8a628c4983614b1))))
(br2 84
(pk 6 9 0x27a196ba85057530aa68274508b7172baaae173665651eb03a8b731c649ee1f61f6b997e1613ec5aa7ad284c862a823edc9)
(pk 6 10 0x3a9253dc3745e84e89f324bf1471f62d53d18315717222cc91ba29a29ad698351c28e928fb5cc3745c9991227b8116d995e2dc5f8cb0b50826e8b94f485)))⟩
private def s152 : PLift (ClosedState 279 (0x4000008032000140280000000000000000000000000000, 0x400000000802249789e05412040000000000000000000000000)) :=
⟨(br2 156
(pk 5 9 0x18524a638cb1b31f45a83dc7717234c6597a0fb5945a9ba23e5fc3563f97e30a2fe50d9d60cc5)
(pcast s153))⟩
private def s151 : PLift (ClosedState 279 (0x4000008032000140280000000000000000000000000000, 0x400000000802249789e04412040000000000000000000000000)) :=
⟨(br2 120
(pk 6 8 0x14d1426a492afe1424956906588f8cb31cb505498e1162f2154a15a422c60da95fcc52c418b574a694250d3d)
(pcast s152))⟩
private def s156 : PLift (ClosedState 279 (0x4000008032000140200010000000000000000000000000, 0x400000000802249789e06492040000000000000000000000000)) :=
⟨(br2 120
(pk 4 6 0xce9de14a27c294a39de31cb107793632d3d)
(br2 174
(pk 6 9 0x32d3d1ee71460c2a45dc4c8325f98a1962fe5f8ce97360d250d09411d4658bd1875cc2e4bfaaeba8196bb97a71585)
(br2 183
(pk 6 10 0x51c594fb1755040fb51cbbac257dc917f2ee65ddf063d752ca7d8a1a4a1965a9820b29ee17f51cbf15e7d92567427ab085eabe59587)
(br2 84
(pk 6 10 0x9eb0e55c615691a766463ccc9851f64f5750b724a1eedf82b82fd577d473c6597a0ae18e15dbf2957707b8a36fc5e4b759432cc78a6acaa0b4a1bf1420922289f1627d86297538aa0832c9f495c9)
(pk 6 10 0x32231660cb70a313e0c54947daee5946b4b8a825f8c59a13dc24a3f9872ca32d3d0a397e17557d9d12516ab98af8c559417e928b555c73)))))⟩
private def s155 : PLift (ClosedState 279 (0x4000008032000140200000000000000000000000000000, 0x400000000802249789e06492040000000000000000000000000)) :=
⟨(br2 100
(pcast s156)
(br2 101
(pk 6 13 0xcb8788b55fcb48b785dd6929c21cbb82f88b16ac199119112c2d4614410b515569172638428a3853504ef2c45d45743d06acc75dca38fe14247d712fc27c60cbb9973bc504539772fca3)
(pk 6 9 0x2d5a30a12dcf70b50b555cce9650bd9f6152509ee34e27c2ee7d90d1ecab97e63828cbf0913dc32e7b8bf1cc2fcce91f1871deb2ade3222f262cf74e428c8f8c6aaeae850cb13c4d3)))⟩
private def s154 : PLift (ClosedState 279 (0x4000008032000140200000000000000000000000000000, 0x400000000802249789e04492040000000000000000000000000)) :=
⟨(br2 121
(br2 101
(pk 6 12 0x2ba5bc2ba2cac1991096d5860c8b16ab48b91472ba2ba4fa3e15d152ba9912dcb115d0a12dd3d064a4a2d4bf)
(pk 6 11 0xce843b3e6445181f5ad13d5ccab88b1412a4b708f0b1284c704508f1426397e05b9621e24faae5bc574ab9876cc314399392de3c57b0929eea19a62ca29a594b13224f414657a3e1322dcf715d16a14a4f8a92fcdd))
(pcast s155))⟩
private def s150 : PLift (ClosedState 279 (0x4000008032000140200000000000000000000000000000, 0x400000000802249789e04412040000000000000000000000000)) :=
⟨(br2 115
(pcast s151)
(pcast s154))⟩
private def s149 : PLift (ClosedState 279 (0x4000008032000140200000000000000000000000000000, 0x400000000802249789e04410040000000000000000000000000)) :=
⟨(br2 109
(br2 174
(pk 6 10 0x17a17a324750ef17e2a46081427a46339cbd49449408a5f8b70b717a55de52c6bf8ab8c1b4a3241426390eb48a33143065cdc50b12f585)
(br2 146
(pk 6 11 0x5e8508ef1823147d15718c18dc91611bd1a65e8264e714317a1466285e8c50b4630fa4285f9e731e7144f952d2855ca10a739c1023bc295e918c39cb2b9e5ea720e7304f1)
(pk 6 9 0xf113e34a5bd651ce16f3141425496f2f4294329e2538518c514a0628d63bda5272b28294bd0a32d26294ebc85b9a50d997158cb0aca142754648a55d45fc518b194728421451cb1ade4e4b731541)))
(pcast s150))⟩
private def s148 : PLift (ClosedState 279 (0x4000008032000140200000000000000000000000000000, 0x400000000802249789e04010040000000000000000000000000)) :=
⟨(br2 118
(br2 143
(pk 5 7 0x18e62870d5d2de6583147b17532c648e09a65f82ea6593e1eca3)
(br2 115
(pk 6 13 0x15d15d32d7f0a918e7d8bf9751752c292813e3d9f6638ae9ad0fe51c2a450b567042857f17f55cc51965f875575050aba2eab096a4953d0608a92fc0d65e94e02858529d7f314db)
(pk 6 11 0x32c28665a7a36c1ec4f82d0be36c39ebb8c71b638c6997a14151cbb8b914a508ae8528b22ba47851cbb8b9574a132c1c6172baaee18a6758955cbf)))
(pcast s149))⟩
private def s161 : PLift (ClosedState 279 (0x20000000008032000140200000000000000000000000000000, 0x400004000802249789e04034050000000000000000000000000)) :=
⟨(br2 109
(br2 95
(pk 5 7 0x2821b8a0bb618a538769416f435276c9914e4882f4ed175504a5)
(br2 98
(pk 5 7 0x4c8a72e60b4ae65096e1250695a4a70538b4b4a42826d412d258d5d2dce7)
(pk 6 11 0x1d258863d252f258c51d6115d0f1142bf850b561d272853975083394556a43b49107b0af16ea094a5e81115d4728faae839e0b0e76a452a4a3b4c1)))
(br2 105
(pk 6 10 0x172538729433bc5f8574911752e47296e13712615e4389f28ca18504bf2225b97a02455d29c29cb92dc16ab0a867385d4a71ce2fced)
(pk 6 12 0x754bf16e5e8b48b10e499d24abf8c787d5a48714360c2045a8ae96918f1fd2501fca12e47b16950d4b1750aeaea929430f65785882d458ababa96e1325fc29cb70b76f41bb5747517a264bf8d58e52dc912fce7)))⟩
private def s160 : PLift (ClosedState 279 (0x20000000008032000140200000000000000000000000000000, 0x400004000802249789e04034040000000000000000000000000)) :=
⟨(br2 100
(br2 82
(pk 4 7 0x16228cc5047ade5095e1630ead48a1132504bf)
(br2 92
(pk 5 8 0xfe2743e82bad9916264850a387b22c2645e8e72dcc508b2d415e27ca59ce4dd25)
(pk 6 12 0x3366842dc1b4d098a285711755dcafaba0b716ae2a8215f2bac2a9a13e03d88f574b1a4a0851261eca19ce2ea9b91f6a424c3d88f6f4af08103ddef15ece9735744f492892aea315d10549ce445bd2dc7d)))
(pcast s161))⟩
private def s159 : PLift (ClosedState 279 (0x20000000008032000140200000000000000000000000000000, 0x400004000802249789e04030040000000000000000000000000)) :=
⟨(br2 110
(pk 6 11 0x47c16e629ce0c5504db07db0a64813216e628c15743156139c30a2bcb9aba4f4db1a4534534628c914d6fcb70af14b314314db1921613154d21ad48fa18518ab0b7a14d324a5)
(pcast s160))⟩
private def s158 : PLift (ClosedState 279 (0x20000000008032000140200000000000000000000000000000, 0x400004000802249789e04010040000000000000000000000000)) :=
⟨(br2 113
(pk 4 7 0x122584b48254b76acc78a198f34cbd)
(pcast s159))⟩
private def s166 : PLift (ClosedState 279 (0x200008032000140200000000000000000000000000000, 0x420004000802249789e04412050000000000000000000000000)) :=
⟨(br2 136
(pk 6 9 0x60b1267c4e4cb0952ea638304729961ce3945e839cc117af285e85ebca6992216a16a658589611b3614d32e55d02c4c739cfb)
(br2 115
(br2 188
(pk 5 8 0x5c8315d51cac48d291f3aac186b5895d4694a59575942eec49a72ca61571)
(br2 125
(pk 4 6 0x29d751bd173244bf97e6289c9bb19169cc7)
(pk 6 10 0x3dcb898d0c50d998e3386296e32d8518d196b982fc29c5fb522ea60cb73141eb14cd398265afe173594ba8ba96531421a284c70d497e52c5cd650915d4c51a6d98ba9655c541)))
(pk 6 11 0x244bf16e0bf39e69c7b2ae2dc594a58f11410f62dc5043d8b76f4691727498e19731c634cb94e2dc34ea095d09294214e5f85f96e47ddf1fc2caa09252bab88639826586d4cf9162ca244b516549463d41165574d3)))⟩
private def s165 : PLift (ClosedState 279 (0x200008032000140200000000000000000000000000000, 0x420004000802249789e04410050000000000000000000000000)) :=
⟨(br2 109
(br2 174
(pk 6 11 0x17f6bcb085098e314062acabf9a76cc2842f49924a609710b29421ba14e738c7314478aa162165284739823147d6a4314a085e8c52847882846996e1427387d14ef285fcd3b660fa694c16a491)
(pk 6 11 0xa92e2b28b09852ca53831d651895843049caae928644c496e3dc312bf9ce18331c628d30c69752d2bf9611a42ea7386acc51d2db8fed9835ae89895cddf1755c541))
(pcast s166))⟩
private def s164 : PLift (ClosedState 279 (0x200008032000140200000000000000000000000000000, 0x420004000802249789e04410040000000000000000000000000)) :=
⟨(br2 100
(br2 96
(pk 6 8 0x7ac5e47daca03a5a8574a58ee585251651e22ba6384783737e6db5219931c15d795650db495a915465c318b2af2494a5)
(pk 6 10 0x4798e0d63c4af1614945d4d48d494aa082e58518560d5d1250b98fa2ca69ca550430a5caba24a15e2ddb71b71b7294a92960d8972c297f575b30ae9f737ebb8aeabe32ea6bbe3f8ae87895d22c1e2b995d3ed71))
(pcast s165))⟩
private def s163 : PLift (ClosedState 279 (0x200008032000140200000000000000000000000000000, 0x420004000802249789e04010040000000000000000000000000)) :=
⟨(br2 118
(pk 6 10 0xa32ee55c6985c98309e8b9574b0aee14a2ea5ab122e6a098e06d9eb5fc5c98a172638d30f109314ea58e0a7a659ce0c5182538a108f8d6de8468c71925c8504db17924a284cb294bf)
(pcast s164))⟩
private def s170 : PLift (ClosedState 279 (0x40008032000140200000000000000000000000000000, 0x420004200802249789e04010040100001000000000000000000)) :=
⟨(br2 62
(br2 212
(pk 6 8 0xd692a1f62ae4d98e0fe27c182588de0e569c4f32c5d4a598a0c132c52cdd3cc1ee52d6516534661cbf94b49468cbf9875d4c9)
(pk 6 10 0xc52dc2845b91f32c0b526c7d98e0fe0ec638438b11bc2c44f32c12a2dd75162629ce0a132d1109eaca18a694ba96e2fe0bfbae5789f18e9e94b49415292975284c9))
(br2 52
(pk 6 9 0xd28f1624182628629e2285ad0a12342ca2349924a798284a08e531c336519a61e51bcaf96f0a731ccb2f46b412a78aea4f4ed)
(br2 118
(pk 3 5 0xc723e2545193d)
(br2 100
(pk 4 6 0xaf8b1146ba863a96141284f7)
(pk 6 10 0x608c50b532c6e86284509a24a469650658d3234b2832c6eafe585e721c1d43ec8d1855943747d8b618510aee8a0aca22b7618e1ba9e9754dce70d32820b531c699ee2fea58c39855d4bd)))))⟩
private def s169 : PLift (ClosedState 279 (0x40008032000140200000000000000000000000000000, 0x420004200802249789e04010040100000000000000000000000)) :=
⟨(br2 72
(br2 212
(pk 6 11 0x4c8408951f6538b715e34c1cad3996136504114d88fb0fb6b4bf0d998730a5089b97f3c5751792fea597a0b53c40bf5fcd59ce1626598a798e489523e4f4ed)
(br2 242
(pk 6 13 0x548e61ac7517a2c4bf14e1265b9ce17a18a69ce70a61625e47d1da3126fcbf85e9614942f4b76c44f439c8897927a3a85ea4a228a08e7162114bc9266582c57927a28417ad196e6985e4cb1a63b4e3)
(pk 5 8 0x24a38c1426985b99638c930bd18a0e71e6628d32dc5e4769c6d8817e509ce38cfb)))
(pcast s170))⟩
private def s168 : PLift (ClosedState 279 (0x40008032000140200000000000000000000000000000, 0x420004200802249789e04010040000000000000000000000000)) :=
⟨(br2 92
(pk 6 10 0xbf08119612a629ce21d3ca1e86511a5e82f5a503f97ed884c8c26486385199617a18e658b64dc724b4992508312f2ad2142e887bb4a14760c7baf217e9b84c87b93d1f4c92dc3bebc8fb1573b4e3)
(pcast s169))⟩
private def s173 : PLift (ClosedState 279 (0x8032000140200000000000000000000000000000, 0x4200042c8802249789e04010040000000000000000000000000)) :=
⟨(br2 180
(br2 92
(pk 4 6 0x2bcba85fd4b13d5852516e1a632ce3)
(pk 6 11 0x125282a59610b0a823ec9297a3cc888788928b7314888a59613247d1b51e632488832525282a589ea8e1c6b084a82f1821422d4cb1ca196888f30594bd332928a394264bca0cb18a5e8f317128e584c96f4a5))
(br2 176
(pk 6 9 0xbc8649d236e7b8c38504e8b6ed2b220c38a52d4b70468b52f4e36140af2d5a519d1876949caca9e85f93d0ed38c18ed29ce1bd6947baf243462a4a16e38c9282e4769c62dca90c3b521253bda35bd75)
(br2 165
(pk 6 12 0x31e1c631ce08a367431d971a94f432d8518d644844d88ef504704c7997185674b88ce9716957904998e192478639e628d87)
(pk 6 9 0xdcb6a3045cc314648638b939da50c515e28db71f75bcfb0f0b6e4e43ccc6ae60ee245914946443dc304e969579))))⟩
private def s172 : PLift (ClosedState 279 (0x8032000140200000000000000000000000000000, 0x420004248802249789e04010040000000000000000000000000)) :=
⟨(br2 175
(pk 6 12 0x5e47d97e1ca2e4c717530e674bc96e1fd16a284c70fb14ece831cdd9f661d750fb16ab085a872bca2e5692725e8658438b785731c5bcbf3ec2e42945cbd22963e9cf264c90659734f49c8b09392fced)
(pcast s173))⟩
private def s171 : PLift (ClosedState 279 (0x8032000140200000000000000000000000000000, 0x420004240802249789e04010040000000000000000000000000)) :=
⟨(br2 171
(pk 6 9 0x7ba4a346322ed9c934a3c5750c885b952baac217e18a2e65a59d2f476a7217930e205e10f71021911260fd7930ed29b76d565)
(pcast s172))⟩
private def s167 : PLift (ClosedState 279 (0x8032000140200000000000000000000000000000, 0x420004200802249789e04010040000000000000000000000000)) :=
⟨(br2 174
(pcast s168)
(pcast s171))⟩
private def s162 : PLift (ClosedState 279 (0x8032000140200000000000000000000000000000, 0x420004000802249789e04010040000000000000000000000000)) :=
⟨(br2 177
(pcast s163)
(pcast s167))⟩
private def s157 : PLift (ClosedState 279 (0x8032000140200000000000000000000000000000, 0x400004000802249789e04010040000000000000000000000000)) :=
⟨(br2 197
(pcast s158)
(pcast s162))⟩
private def s147 : PLift (ClosedState 279 (0x8032000140200000000000000000000000000000, 0x400000000802249789e04010040000000000000000000000000)) :=
⟨(br2 182
(pcast s148)
(pcast s157))⟩
private def s136 : PLift (ClosedState 279 (0x8032000140200000000000000000000000000000, 0x802249789e04010040000000000000000000000000)) :=
⟨(br2 202
(pcast s137)
(pcast s147))⟩
private def s176 : PLift (ClosedState 279 (0x8032000140000000000000000000000000000000, 0x80224978be24210040000000000000000000000000)) :=
⟨(br2 115
(br2 118
(pk 4 5 0xc517a13a7284e98e14223e13ae796731cb3)
(br2 188
(pk 5 9 0x6f41a731664d5d7e47915d2ca2dcb3b6216a5484a8ba9af0de1525082358959cb30a132cc1)
(br2 174
(pk 6 9 0x69447c5096a21a2844a9aa0992d4508b7314264638b532415c578c505bb4a638c90f73561aa4a85bae21296609b14e29614259cf714d930f70de2ce2cca72dcd31bf0728f22c47d16a0b10de2d4c71a6b8850967304cb)
(pk 5 7 0x1753dcd585d4a95c44a8ba9b727264c64d67584314624a69a621a2a46d4c7ac2d98d29575c4a7))))
(pk 5 9 0x1715acc91ca0624a3254a10a359c31e55c9917a6984125cc9517a1262ac728faae8a72dcd5))⟩
private def s175 : PLift (ClosedState 279 (0x8032000140000000000000000000000000000000, 0x80224978be04210040000000000000000000000000)) :=
⟨(br2 125
(br2 106
(pk 5 9 0x28c254339ee1da39c5e90d284574b98e759c4597e12a2c4b3)
(br2 114
(pk 4 6 0x3562cc6245a4b983c840936ae9ce2f4c7)
(pk 6 10 0xba95f29a3b45e98e028447d6721c7b29c47cb30850b564c9c810a3f9cf64c9ca9a1671ec338339930fe38e19c9b3dc1fc5f8b16ad5d31c5d42158f2e25341712bc638f60ad5d324e7)))
(pcast s176))⟩
private def s174 : PLift (ClosedState 279 (0x8032000140000000000000000000000000000000, 0x802249789e04210040000000000000000000000000)) :=
⟨(br2 133
(pk 5 8 0x2f9671622f4c716e0a72ea5a9790c8b2659c3041f86ab12a69f673839cafaca5841965bad63ece9)
(pcast s175))⟩
private def s135 : PLift (ClosedState 279 (0x8032000140000000000000000000000000000000, 0x802249789e04010040000000000000000000000000)) :=
⟨(br2 117
(pcast s136)
(pcast s174))⟩
private def s117 : PLift (ClosedState 279 (0x8032000140000000000000000000000000000000, 0x802249789e04010000000000000000000000000000)) :=
⟨(br2 102
(pcast s118)
(pcast s135))⟩
private def s85 : PLift (ClosedState 279 (0x8032000140000000000000000000000000000000, 0x2249789e04010000000000000000000000000000)) :=
⟨(br2 167
(pcast s86)
(pcast s117))⟩
private def s52 : PLift (ClosedState 279 (0x8032000140000000000000000000000000000000, 0x2249789e04000000000000000000000000000000)) :=
⟨(br2 112
(pcast s53)
(pcast s85))⟩
private def s29 : PLift (ClosedState 279 (0x8032000140000000000000000000000000000000, 0x2249789e00000000000000000000000000000000)) :=
⟨(br2 122
(pcast s30)
(pcast s52))⟩

private def cube0 : PLift (ClosedState 279 (0x8032000140000000000000000000000000000000, 0x249789e00000000000000000000000000000000)) :=
⟨(br2 157
(pcast s0)
(pcast s29))⟩

end OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3

open OMA.P_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro c hc hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact close_cube cube0.down hq hav
